"""Read one request in a disposable Linux container. No Docker or repository access."""
import json
import os
from pathlib import Path
import resource
import subprocess
import sys
import time

CG = Path('/sys/fs/cgroup')


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def inspect_boundary(role):
    """Fail closed on absent isolation rather than trusting a launch flag."""
    status = dict(line.split(':', 1) for line in Path('/proc/self/status').read_text().splitlines() if ':' in line)
    cpu, period = (CG / 'cpu.max').read_text().split()
    checks = {
        'nonroot': os.getuid() == 65534,
        'network': os.listdir('/sys/class/net') == ['lo'],
        'read_only': bool(os.statvfs('/').f_flag & os.ST_RDONLY),
        'dropped_caps': int(status['CapEff'], 16) == 0,
        'no_new_privileges': status['NoNewPrivs'].strip() == '1',
        'seccomp': status['Seccomp'].strip() == '2',
        'pids': int((CG / 'pids.max').read_text()) <= 128,
        'memory': int((CG / 'memory.max').read_text()) <= (4096 if role == 'lean' else 256) * 2**20,
        'cpu': int(cpu) <= 2 * int(period),
        'tmpfs': any(line.split()[1:3] == ['/tmp', 'tmpfs'] for line in Path('/proc/mounts').read_text().splitlines()),
        'no_host': not any(Path(p).exists() for p in [
            '/var/run/docker.sock', '/workspace', '/github', '/solution', '/tests', '/.git']),
        'separate_roles': Path('/lean').exists() == (role == 'lean') and
                          Path('/agent.py').exists() == (role == 'agent'),
    }
    require(all(checks.values()), 'boundary failure ' + str(checks))
    return checks


def main():
    role = sys.argv[1]
    checks = inspect_boundary(role)
    start = time.monotonic()
    resource.setrlimit(resource.RLIMIT_FSIZE, (131072, 131072))
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    data = sys.stdin.buffer.read(262145)
    require(len(data) <= 262144, 'tool input cap')
    if role == 'lean':
        Path('/tmp/Answer.lean').write_bytes(data)
        command = ['/lean/bin/lean', '-j2', '/tmp/Answer.lean']
        data = b''
    else:
        command = [sys.executable, '-I', '-B', '/agent.py']
    with open('/tmp/response', 'w+b') as out:
        proc = subprocess.run(command, input=data, stdout=out, stderr=subprocess.STDOUT,
                              cwd='/tmp', timeout=90 if role == 'lean' else 12)
        out.seek(0)
        output = out.read().decode('utf-8', 'replace')
    usage = resource.getrusage(resource.RUSAGE_CHILDREN)
    cpu = dict(line.split() for line in (CG / 'cpu.stat').read_text().splitlines())
    print(json.dumps(dict(exit_code=proc.returncode, output=output, boundary=checks,
        resources=dict(wall_seconds=time.monotonic()-start, cpu_usec=int(cpu['usage_usec']),
                       peak_bytes=int((CG/'memory.peak').read_text()), child_rss_kib=usage.ru_maxrss))))


if __name__ == '__main__':
    main()

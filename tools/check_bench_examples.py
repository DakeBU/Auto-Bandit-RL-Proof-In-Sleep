"""Compile reader-only proof experiments and verify their parent constants."""
from pathlib import Path
import argparse
import subprocess
import re
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
BENCH = ROOT / 'benchmarks/banditrlbench'
P = 'BanditRLProof.FiniteHorizonRL.MarkovPolicy.'
EXAMPLES = {
    'OptimismTransfer.lean': {
        'BenchTransfer.comparison': [],
        'BenchTransfer.scalar': ['BenchTransfer.comparison'],
        'BenchTransfer.linear': ['BenchTransfer.comparison',
            'BanditRLProof.OFUL.linearValue_le_optimisticScore_of_matrixNorm_sub_le',
            'BanditRLProof.OFUL.optimisticScore_le_linearValue_add_two_mul_bonus_of_matrixNorm_sub_le'],
        'BenchTransfer.toleranceNecessary': []},
    'BatchPAC.lean': {P + 'batchPolicyPAC': [
        P + 'iidEpisodeBatch_allCoordinate_optimism_and_expectedRegret',
        P + 'occupancySumRemaining_const']},
}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--lean', action='store_true', help='Use a prebuilt LEAN_PATH')
    command = ['lean'] if parser.parse_args().lean else ['lake', 'env', 'lean']
    with tempfile.TemporaryDirectory() as folder:
        for path, declarations in EXAMPLES.items():
            source = (BENCH / path).read_text(encoding='utf-8')
            probe = 'import Lean.Util.FoldConsts\n' + source + '\n'
            for name, parents in declarations.items():
                probe += f'''run_cmd do
  let info ← Lean.getConstInfo `{name}
  let some val := info.value? | throwError "Missing proof"
  let refs := val.getUsedConstantsAsSet.toList.map (·.toString)
  for requiredName in ({parents!r} : List String) do
    unless refs.contains requiredName do throwError "Missing direct proof reference"
'''.replace("'", '"')
            code = Path(folder) / path
            code.write_text(probe, encoding='utf-8')
            result = subprocess.run(command + [str(code)], cwd=ROOT, capture_output=True, encoding='utf-8')
            if result.returncode or 'warning:' in result.stdout:
                sys.exit(result.stdout + result.stderr)
            for name in declarations:
                hits = re.findall(re.escape("'" + name + "' depends on axioms: [") + r'([^\]]*)\]', result.stdout)
                if len(hits) != 1 or set(hits[0].split(', ')) - {'propext','Classical.choice','Quot.sound'}:
                    sys.exit('Invalid axiom receipt for ' + name)
            print(f'Checked {path} with {len(declarations)} theorem receipts.')


if __name__ == '__main__':
    main()

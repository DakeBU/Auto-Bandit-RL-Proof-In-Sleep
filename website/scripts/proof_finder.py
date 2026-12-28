"""Render small, inspectable subtrees of the library. No remote search service."""
from html import escape
import json
import re
from urllib.parse import quote

try:
    from .proof_paths import ROOT, ROUTES, STEPS
except ImportError:
    from proof_paths import ROOT, ROUTES, STEPS

PATH = 'proof-finder/index.html'


def practice_goal(text):
    """Typeset the numeric assumptions without modifying the sealed input bundle."""
    replacements = {
        'of length T.': r'of length \(T\).',
        'K positive and delta nonnegative': r'\(K>0\) and \(\delta\ge 0\)',
        'time n starting at zero': r'time \(n\ge 0\)',
        'delta divided by K times 2 to the power n+1, with both factors in the denominator':
            r'\(\frac{\delta}{K\,2^{n+1}}\)',
        'right side delta.': r'right side \(\delta\).',
        'K at least one and delta nonnegative': r'\(K\ge 1\) and \(\delta\ge 0\)',
        'at time n for each arm': r'at time \(n\) for each arm',
        'delta / (K * 2^(n+1)), for n starting at zero': r'\(\frac{\delta}{K\,2^{n+1}}\) for \(n\ge 0\)',
        'union by delta.': r'union by \(\delta\).',
    }
    for phrase, math in replacements.items():
        text = text.replace(phrase, math)
    return escape(text)


def diagnostic(bench):
    packages = sorted((bench / 'tasks').glob('BRB-FIND-*/task.json'))
    rows = ['<p class="bench-edition">Public dev · Draft references · No model scores</p>']
    inputs = {name: json.loads((bench / 'retrieval' / (name + '.json')).read_bytes())
              for name in ('catalog', 'edges')}
    payload = json.dumps(inputs, ensure_ascii=False).replace('<', r'\u003c')
    rows.append(f'<script type="application/json" id="practice-catalog">{payload}</script>')
    rows.append('''<p>Try a pair locally. Choose a theorem, then turn on the graph filter to see which
lemmas its proof uses. Your choices stay in this page. For scored retrieval, use the separate runs below.</p>''')
    for entry in packages:
        folder = entry.parent
        instruction = (folder / 'instruction.md').read_text(encoding='utf-8')
        answer = json.loads((folder / 'solution/reference.txt').read_text(encoding='utf-8'))
        links = []
        for role in ['goal', 'premise']:
            key = graph_index()['declaration:' + answer[role]]
            links.append(f'<p><a href="../../proof-finder/index.html#{key}">{role.title()} · {STEPS[key].title} →</a></p>')
        rows.append(f'''<details class="task-browser"><summary>{entry.parent.name} · {escape(instruction.splitlines()[0])}</summary>
<article class="bench-task" id="{folder.name}"><p>{practice_goal(instruction.splitlines()[2])}</p>
<p>{escape(instruction.splitlines()[4])}</p>
<div class="practice" hidden data-goal="{escape(answer['goal'])}" data-premise="{escape(answer['premise'])}">
<div class="practice-pair">
<button type="button" data-role="goal">1. Goal<span>Choose a theorem</span></button>
<button type="button" data-role="premise">2. Premise<span>Choose a lemma</span></button>
</div>
<label class="practice-filter"><input type="checkbox" disabled> Filter premises by direct references</label>
<label><span class="visually-hidden">Find a declaration by name or signature</span>
<input type="search" placeholder="Search declarations or hypotheses" autocomplete="off"></label>
<p data-count role="status"></p>
<div class="practice-options" role="group" aria-label="Matching declarations"></div>
<p class="practice-statement"></p>
<button type="button" class="button primary" data-check disabled>Check pair</button>
<output aria-live="polite"></output>
</div>
<details><summary>Read the solution and inspect the proof</summary>{''.join(links)}<p>{escape(answer['why'])}</p>
<p><strong>Near miss</strong> {escape(answer['contrast'])}</p></details></article></details>''')
    rows.append('''<details class="reader-depth"><summary>What did the graph change?</summary>
<p>We ranked 37 declarations for six questions. The second search uses the same word scores and limits pairs to the 29 direct references within the catalog.</p>
<table><caption>Correct first choices out of six · deterministic search</caption>
<thead><tr><th>Search</th><th>Goal</th><th>Lemma</th><th>Both</th></tr></thead>
<tbody><tr><th>Words</th><td>1</td><td>2</td><td>0</td></tr>
<tr><th>Words + graph</th><td>5</td><td>3</td><td>3</td></tr></tbody></table>
<p>On question 004 the graph found the right result but ranked the budget identity second. The graph tells us which lemmas occur. The reader must still identify which one discharges the remaining obligation.</p>
<p>The questions share three families and concern direct references by design. This measures a small retrieval exercise. User benefit, model reasoning and proof construction remain untested.</p></details>
<details class="reader-depth"><summary>Run the diagnostic</summary>
<pre><code>python tools/bench_retrieval.py prepare _out/find
python tools/bench_retrieval.py baseline _out/lexical.jsonl
python tools/bench_retrieval.py score _out/lexical.jsonl --system lexical
python tools/bench_retrieval.py baseline _out/graph.jsonl --access graph-retrieval
python tools/bench_retrieval.py score _out/graph.jsonl --access graph-retrieval --system graph</code></pre>
<p>Rank up to three catalog declarations for each role. The scorer measures retrieval against one selected proof. A correct pair alone cannot establish understanding or Lean proficiency.</p>
<a href="https://github.com/DakeBU/Auto-Bandit-RL-Proof-In-Sleep/blob/main/benchmarks/banditrlbench/RETRIEVAL.md">Protocol, controls and interpretation</a></details>''')
    return ''.join(rows)


def graph_index():
    return {'declaration:' + step.full_name: key for key, step in STEPS.items()}


def excerpt(decl):
    """The selected declarations have indented bodies and top-level theorem headers."""
    lines = (ROOT / decl['file']).read_text(encoding='utf-8').splitlines()
    start = decl['line'] - 1
    if not lines[start].startswith('theorem ' + decl['name']):
        raise ValueError('Check theorem boundary: ' + decl['full_name'])
    end = start + 1
    while end < len(lines) and (not lines[end] or lines[end][0].isspace()):
        end += 1
    code = '\n'.join(lines[start:end]).rstrip()
    if ':= by' not in code and ':=\n' not in code:
        raise ValueError('Check proof excerpt: ' + decl['full_name'])
    return code


def diagram(key):
    step = STEPS[key]
    children = ''.join(diagram(parent) for parent in step.uses)
    branches = f'<div class="pf-branches">{children}</div>' if children else ''
    return (f'<div class="pf-tree"><a class="pf-node" href="#{key}" data-uses="{" ".join(step.uses)}" '
            f'title="{escape(step.question)}">{escape(step.title)}</a>{branches}</div>')


def uses_in_source(key, decls, source_url):
    """Fail closed if a selected reference no longer has a unique visible call site."""
    name = STEPS[key].name.rsplit('.', 1)[-1]
    uses = []
    for parent, step in STEPS.items():
        if key not in step.uses:
            continue
        decl = decls[step.full_name]
        matches = [(decl['line'] + i, line.strip())
                   for i, line in enumerate(excerpt(decl).splitlines())
                   if re.search(r'\b' + re.escape(name) + r'\b', line)]
        if len(matches) != 1:
            raise ValueError('Review call site in ' + step.full_name + ' for ' + name)
        number, line = matches[0]
        link = escape(source_url(decl['file'], number))
        uses.append(f'<details class="pf-call"><summary>Where is this lemma used?</summary>'
                    f'<a href="#{parent}">{step.title}</a> · <a data-proof-call="{parent}/{key}" href="{link}">Source line {number}</a>'
                    f'<pre class="lean-code" tabindex="0"><code>{escape(line)}</code></pre></details>')
    return ''.join(uses)


def transfer(key, source_url):
    if key == 'matching':
        return '<p><a href="../functor-hypergraph/index.html#family-posterior-randomization">Compare posterior methods</a></p>'
    if key not in ('ucb-gap', 'linear-gap', 'pac-batch'):
        return ''
    if key == 'pac-batch':
        file = 'BatchPAC.lean'
        label = 'When does the guarantee reach ε?'
        note = ('A constant bonus b contributes twice b at each of H stages. '
                'Under the coverage and margin assumptions, 2Hb ≤ ε suffices for the recommended policy. '
                'This gives no online mistake count.')
    else:
        file = 'OptimismTransfer.lean'
        label = 'What if score maximization is approximate?'
        note = ('A score shortfall of at most τ adds at most τ to the gap. '
                'Compare <a href="#ucb-gap">scalar UCB</a> and <a href="#linear-gap">linear optimism</a>. '
                'The worked proof uses the same comparison in both cases and tests the sharp coefficient.')
    path = 'benchmarks/banditrlbench/' + file
    proof = (ROOT/path).read_text(encoding='utf-8')
    return f'''<details class="pf-transfer"><summary>{label}</summary>
<p>{note}</p><p>Separate Lean experiment outside the library graph.
<a href="{escape(source_url(path))}">Source</a> ·
<a href="../functor-hypergraph/index.html#family-optimism-confidence-regret">Compare mechanisms</a></p>
<pre class="lean-code" tabindex="0"><code>{escape(proof)}</code></pre></details>'''


def body(decls, source_url, declaration_href, render_math, verified):
    tabs, maps = [], []
    for route, (topic, question, setting, target) in ROUTES.items():
        tabs.append(f'<a href="#{target}" data-topic="{route}">{topic}</a>')
        maps.append(f'''<section data-map="{route}">
<h2>{escape(question)}</h2>
<p class="pf-setting">{escape(setting)}</p>
<div class="pf-layout">
<div class="pf-drawing">
<div class="pf-caption">Choose a step <span>↑ premise to result</span></div>
<div class="pf-canvas">{diagram(target)}<svg aria-hidden="true"></svg></div>
</div><div class="pf-cards">''')
        for key, step in STEPS.items():
            if step.route != route:
                continue
            decl = decls[step.full_name]
            if decl['placeholder'] or decl['private'] or decl['kind'] != 'theorem':
                raise ValueError('Invalid proof step: ' + key)
            graph = '../lean-graph/index.html?node=' + quote('declaration:' + step.full_name, safe='')
            module = declaration_href(PATH, decl)
            src = source_url(decl['file'], decl['line'])
            parents = ' · '.join(f'<a href="#{p}">{STEPS[p].title}</a>' for p in step.uses)
            uses = f'<p class="pf-used"><strong>Uses</strong> {parents}</p>' if parents else ''
            maps.append(f'''<article id="{key}" data-route="{route}" data-search="{escape(step.keywords)}" tabindex="-1">
<h3>{escape(step.question)}</h3>
{render_math('Claim', step.formula, step.fallback)}
<p>{escape(step.move)}</p>
<p class="pf-limit"><strong>Check the scope</strong> {escape(step.boundary)}</p>{uses}
{transfer(key, source_url)}
{uses_in_source(key, decls, source_url)}
<details class="pf-proof"><summary>Read the Lean proof</summary>
<p><code>{escape(step.full_name)}</code></p>
<pre class="lean-code" tabindex="0"><code>{escape(excerpt(decl))}</code></pre>
<a href="{escape(src)}">{escape(decl['file'])} · line {decl['line']}</a></details>
<div class="pf-links"><a href="{graph}" data-exact-node>Lean Graph ↗</a><a href="{module}">Declaration ↗</a>
<a href="#{key}" data-permalink>Step link</a></div>
</article>''')
        maps.append('</div></div></section>')
    evidence = ('Publication CI checks the indicated names in the compiled proof values and audits their axioms.'
                if verified else 'Preview only. Check the compiled values before relying on the arrows.')
    return f'''<div class="proof-finder">
<p class="eyebrow">BanditRLlib · Guided search</p>
<h1 class="page-title">Find a proof</h1>
<form role="search" hidden>
<label class="visually-hidden" for="pf-input">Search {len(STEPS)} guided steps</label>
<input id="pf-input" type="search" autocomplete="off" placeholder="Try expected regret, union bound or greedy policy">
<button class="button primary">Find</button>
</form>
<div id="pf-results" role="status"></div>
<nav aria-label="Proof topics">{''.join(tabs)}</nav>
{''.join(maps)}
<details class="pf-help"><summary>What do these arrows certify?</summary>
<p>Each arrow points from one lemma to a theorem whose proof mentions it directly. {evidence}
The selection omits other constants. The English explanations and search terms are editorial.</p>
<p>Search covers {len(STEPS)} steps in {len(ROUTES)} examples. For other topics use the <a href="../lean-graph/index.html">full Lean Graph</a>.
There, module imports, declarations and conceptual links have different meanings.</p>
<p><a href="../banditrlbench/retrieval/index.html">Try the proof retrieval diagnostic</a></p></details></div>'''

"""Selected proof-value references, in premise-first order. Recheck with tools/proof_paths.py."""
from dataclasses import dataclass
from pathlib import Path

try:
    from . import proof_extensions
except ImportError:
    import proof_extensions

ROOT = Path(__file__).resolve().parents[2]
MODULES = (
    'RealMeanRegretPullCount', 'MathlibWrappers', 'ExpectationBochnerSums',
    'ConcentrationFintypeGeometricAllTime', 'ConcentrationConfidenceSchedule',
    'RL.FiniteHorizonOptimality',
)
READER_MODULES = MODULES + proof_extensions.MODULES
ROUTES = {
    'regret': ('Regret', 'How do arm counts give expected regret?',
               r'Fix \(K>0\) arms with means \(\mu_i\). Write \(A_t\) for the choice at time \(t<T\), '
               r'\(\mu_*=\max_i\mu_i\), and \(\Delta_i=\mu_*-\mu_i\). Let \(N_i(T)\) count pulls of arm \(i\) and \(R_T\) denote pseudo-regret.',
               'expectation'),
    'confidence': ('Confidence', 'How do I control all arms at all times?',
                   r'On a measurable space with measure \(\nu\), let \(B_{ni}\) be the bad set at time '
                   r'\(n\ge0\) for arm \(i\) among \(K>0\) arms. Take \(\delta\ge0\).',
                   'all-time'),
    'optimality': ('Optimality', 'Why does a greedy Markov policy attain the optimum?',
                   r'Fix a known finite MDP with horizon \(H\), measurable singleton states, nonempty '
                   r'action set and zero terminal value. \(T_h^\pi\) averages one-step reward plus continuation '
                   r'under a Markov policy. \(T^*\) maximizes over actions. Inequalities hold state by state.',
                   'optimum'),
}


@dataclass(frozen=True)
class Step:
    route: str
    name: str
    title: str
    question: str
    keywords: str
    formula: str
    fallback: str
    move: str
    boundary: str
    uses: tuple = ()

    @property
    def full_name(self):
        return 'BanditRLProof.' + self.name


C = 'Concentration.'
P = 'FiniteHorizonRL.MarkovPolicy.'
M = 'FiniteHorizonRL.MDP.'
STEPS = {
    'gaps': Step('regret', 'realMeanRegret_eq_finset_sum_gap', 'Sum the gaps',
        'How do I turn the regret difference into a time sum?', 'pseudo regret subtract best mean loss',
        r'R_T=T\mu_*-\sum_{t<T}\mu_{A_t}=\sum_{t<T}\Delta_{A_t}',
        'Pseudo-regret equals the sum of chosen gaps.',
        r'Write \(T\mu_*\) as \(T\) copies of the best mean. Subtract the chosen mean in each round.',
        'The expression uses means. Realized rewards would introduce a separate noise term.'),
    'count': Step('regret', 'pullCount_eq_finset_filter_card', 'Count visits',
        'Which rounds belong to one arm?', 'pull count number plays frequency filter cardinality visits',
        r'N_i(T)=|\{t<T:A_t=i\}|', 'Count just the rounds that selected arm i.',
        r'At the next round the filtered set gains one element exactly when \(A_T=i\). This is the same recursion as the pull count.',
        'This is a statement about one trace. Randomizing the policy does not enter this step.'),
    'pathwise': Step('regret', 'realMeanRegret_eq_sum_gap_mul_pullCount', 'Group by arm',
        'How do pull counts give pathwise regret?', 'regret decomposition identity deterministic group pulls counts gaps finite horizon',
        r'R_T=\sum_{i=1}^K\Delta_i N_i(T)', 'Multiply each gap by its count and add.',
        r'Partition the time sum by the chosen arm. Each group contributes the same gap once per visit. For gaps \(0,0.3\) and choices \(2,1,2\), the loss is \(2(0.3)=0.6\).',
        'Ties contribute zero. This identity alone gives no control on how often a bad arm is selected.',
        ('gaps', 'count')),
    'integral': Step('regret', 'ExpectationBochnerSums.integral_univ_sum', 'Exchange sum and integral',
        'When may I move a finite sum outside an integral?', 'linearity expectation interchange bochner integrability integrable',
        r'\int\sum_i f_i\,d\nu=\sum_i\int f_i\,d\nu', 'Integrate a finite sum term by term.',
        r'Use the finite-index Bochner sum lemma. Here \(f_i(\omega)=\Delta_i N_i(T,\omega)\) is integrable by constant multiplication if each count is integrable.',
        'The declaration requires each summand to be integrable. A lemma proving only integrability would leave the equality open.'),
    'expectation': Step('regret', 'integral_realMeanRegret_eq_sum_gap_mul_integral_pullCount', 'Take expectations',
        'How do expected pull counts determine expected regret?', 'expected regret expectation stochastic random policy average pseudo pulls counts',
        r'\mathbb E_\nu R_T=\sum_i\Delta_i\,\mathbb E_\nu N_i(T)', 'Expected regret is the gap-weighted sum of expected counts.',
        r'Let \(\omega\) index traces on a probability space with law \(\nu\). First rewrite each trace. Integrate the finite sum and pull out the fixed gaps.',
        r'Lean allows a general measure and requires integrable counts. The expectation interpretation uses a probability law. Adaptive actions need no independence here.',
        ('pathwise', 'integral')),
    'union': Step('confidence', C+'measure_iUnion_iUnion_fintype_le_tsum_of_uniform', 'Union over arms and time',
        'Where does the union bound use individual failure bounds?', 'confidence dependent events uniform bad sets hbad countable',
        r'\nu(\bigcup_{n,i}B_{ni})\le\sum_{n\ge0}d_n', 'The mass of any failure is bounded by the sum of the time budgets.',
        r'For nonnegative budgets \(d_n\), supply \(\nu(B_{ni})\le d_n/K\) for every pair. Add the \(K\) bounds at each time, then use countable subadditivity.',
        'This works for dependent events and even outer measures of sets. A concentration argument must still supply the individual bounds.'),
    'schedule': Step('confidence', C+'tsum_ofReal_geometricConfidenceShare', 'Sum the budget',
        'How do I split delta over infinitely many rounds?', 'confidence geometric schedule allocation series summable delta spend time',
        r'd_n=\delta/2^{n+1},\qquad \sum_{n\ge0}d_n=\delta', 'Starting at half of delta, halve each share again.',
        r'Sum a geometric series of ratio \(1/2\). Nonnegativity lets Lean pass to extended nonnegative real masses.',
        'This step contains no random variable or event. A summable budget does not prove a tail bound.'),
    'all-time': Step('confidence', C+'measure_iUnion_iUnion_fintype_le_delta_of_geometricConfidenceShare', 'Control every round',
        'How do I bound any failure across all arms and all times?', 'simultaneous anytime confidence geometric union all time failure probability guarantee',
        r'\nu(\bigcup_{n,i} B_{ni})\le\delta', 'The entire union has outer mass at most delta.',
        r'Insert the geometric shares into the union lemma. For \(K=2\) each arm receives \(\delta/4\) at time zero, then \(\delta/8\), and so on.',
        r'Check \(\nu(B_{ni})\le\delta/(K2^{n+1})\) first. To speak of a success event of probability at least \(1-\delta\), use a probability law and measurable events.',
        ('union', 'schedule')),
    'monotone': Step('optimality', P+'bellman_mono', 'Order continuations',
        'Can I replace a future value by an upper bound?', 'bellman monotonicity continuation order fixed policy induction',
        r'v\le w\ \Longrightarrow\ T_h^\pi v\le T_h^\pi w', 'The same policy preserves pointwise order.',
        r'At \(h<H\), take the transition average of the two functions, add the same reward, then average over the same action law.',
        'Keep the policy fixed. Maximizing over actions is a separate comparison.'),
    'maximum': Step('optimality', P+'bellman_le_optimalBellman', 'Bound by the maximum',
        'Why is a randomized action no better than a maximum?', 'bellman average fixed same continuation inequality action max',
        r'T_h^\pi v\le T^*v', 'An average cannot exceed the largest action value.',
        r'At \(h<H\) every one-step action value with continuation \(v\) lies below the same maximum. Integrate this bound against the action distribution.',
        'Both sides must use the same continuation. This comparison alone does not prove multi-stage domination.'),
    'dominate': Step('optimality', P+'valueAt_le_optimalValueAt', 'Bound every policy',
        'How does backward induction bound every policy?', 'bellman inequality upper bound domination optimal value finite horizon dynamic programming',
        r'V_h^\pi\le V_h^*\quad (0\le h\le H)', 'Every Markov policy lies below the optimal value.',
        r'Both values vanish at \(H\). Replace \(V_{h+1}^\pi\) by \(V_{h+1}^*\) using monotonicity. Then bound the policy average by the maximum.',
        'An upper bound need not be attained. The other branch constructs a witness.',
        ('monotone', 'maximum')),
    'greedy': Step('optimality', M+'optimalPolicy_bellman_eq_optimalBellman', 'Choose a maximizer',
        'Which one-step action realizes the maximum?', 'greedy selector argmax policy bellman optimal action deterministic',
        r'T_h^{\pi^*}V_{h+1}^*=T^*V_{h+1}^*', 'The greedy action gives equality for the optimal continuation.',
        r'For \(h<H\), put all action mass on one maximizing action for the next optimal value. Evaluating this point mass gives the maximum.',
        'The choice depends on the stage and the optimal continuation. Maximizing immediate reward alone can fail.'),
    'attain': Step('optimality', M+'optimalPolicy_valueAt_eq_optimalValueAt', 'Prove attainment',
        'Does one greedy policy achieve the value at every stage?', 'optimality optimal policy equality witness greedy finite horizon',
        r'V_h^{\pi^*}=V_h^*\quad (0\le h\le H)', 'One policy attains every stage value.',
        'Work back from the common terminal value. Rewrite the next value by the induction hypothesis, then apply the one-step greedy equality.',
        'This is equality for a specific policy. To compare against all other policies, use the domination branch.',
        ('greedy',)),
    'optimum': Step('optimality', M+'optimalValueAt_dominates_and_is_attained', 'Combine the two claims',
        'How do I prove Markov policy optimality in a finite horizon?', 'bellman dynamic programming greedy optimal policy mdp optimality dominance attainment',
        r'(\forall\pi,\ V^\pi\le V^*)\ \land\ (\exists\pi^*,\ V^{\pi^*}=V^*)',
        'Every Markov policy is bounded above and a single policy attains the bound.',
        'Use the upper bound for arbitrary policies. Supply the greedy Markov policy as one witness valid for all states and stages.',
        'The MDP is given. Learning an unknown model from data would require additional arguments.',
        ('dominate', 'attain')),
}
ROUTES.update(proof_extensions.ROUTES)
STEPS.update(proof_extensions.steps(Step))

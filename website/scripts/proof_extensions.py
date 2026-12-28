"""Guided routes beyond the frozen retrieval catalog."""
MODULES = (
    'Algorithms.UCB', 'Algorithms.Thompson', 'PosteriorKernel', 'OFULFiniteActionOptimism',
    'RL.FiniteHorizonIIDAllCoordinateFiniteBatchConfidence', 'RL.FiniteHorizonEmpiricalModel',
)
ROUTES = {
    'ucb': ('UCB', 'Where does the factor of two in UCB come from?',
            r'Fix true means \(\mu_i\), estimates \(m_i\), radii \(r_i\), a comparator \(b\) and the chosen arm \(a\). '
            r'Scores are \(s_i=m_i+r_i\). A good round covers every arm.', 'ucb-gap'),
    'thompson': ('Thompson sampling', 'Why does posterior sampling match the best action in law?',
            r'Let \(E\) be a hidden environment, \(H\) the observed history and \(g\) a measurable best-action selector with fixed tie breaking. '
            r'The action \(A\) is compared with \(g(E)\) conditional on \(H\). Equalities of conditional laws hold almost everywhere under the history law.', 'matching'),
    'linear': ('Linear bandits', 'How does an ellipsoid turn into a regret bound?',
            r'Use real features, a positive definite matrix \(V\), a finite nonempty action set and '
            r'\(\|\hat\theta-\theta_*\|_V\le\beta\). Write \(v(x)=\theta_*^\top x\), '
            r'\(w(x)=\sqrt{x^\top V^{-1}x}\) and \(s(x)=\hat\theta^\top x+\beta w(x)\).', 'linear-gap'),
    'pac': ('PAC-MDP', 'When is an empirical policy accurate with high probability?',
            r'Consider a finite horizon \(H\), finite measurable states and actions with measurable singletons, bounded deterministic rewards, '
            r'and a fixed policy generating \(n>0\) independent episodes from one initial law. '
            r'Fix \(0<\delta\le1\) and a transition bonus \(b\ge0\). This route concerns one recommended policy.', 'pac-batch'),
}


def steps(Step):
    U = 'UCB.'
    T = 'Thompson.'
    L = 'OFUL.'
    P = 'FiniteHorizonRL.MarkovPolicy.'
    return {
        'ucb-lower': Step('ucb', U+'not_lowerConfidenceBad_of_not_confidenceBadEvent', 'Read the lower band',
            'Which side of the interval protects the chosen arm?', 'ucb confidence chosen lower failure',
            r'm_a-r_a\le\mu_a', 'The selected lower endpoint is at most the true mean.',
            'The bad event includes every strict lower-band failure. Excluding that union rules out this particular violation.',
            'Equality at an endpoint is allowed. The event probability is a separate question.'),
        'ucb-algebra': Step('ucb', U+'meanGap_le_two_radius_of_confidenceScore_max', 'Subtract the two endpoints',
            'Why is the gap at most twice the selected radius?', 'ucb factor two width optimism score comparator',
            r'\mu_b-\mu_a\le (m_a+r_a)-(m_a-r_a)=2r_a', 'The selected interval has length twice its radius.',
            r'Chain \(\mu_b\le s_b\le s_a\), then subtract the lower bound for the chosen mean. The comparison arm need not optimize the true means.',
            'This algebra needs the comparator upper band, the chosen lower band and the score comparison.'),
        'ucb-round': Step('ucb', U+'meanGap_le_two_radius_of_not_confidenceBadEvent', 'Use one good round',
            'How do simultaneous confidence bands yield a UCB gap bound?', 'ucb simultaneous good event one round',
            r'\mu_b-\mu_a\le 2r_a', 'A good round and a score comparison control the gap.',
            r'Extract both needed inequalities from the complement of the union over arms, then apply the interval calculation with \(s_b\le s_a\).',
            'Coverage alone does not tell us which action was chosen.', ('ucb-lower', 'ucb-algebra')),
        'ucb-gap': Step('ucb', U+'meanGap_le_two_radius_of_not_finiteHorizonConfidenceBadEvent', 'Choose a time',
            'How does UCB control regret through a finite horizon?', 'ucb confidence band regret round selection finite horizon',
            r'\mu_b-\mu_{a_t}\le2r_t(a_t)\quad (t<T)', 'Each covered round obeys its own gap bound.',
            r'Outside the joint failure event pick any \(t<T\) with a score at least that of \(b\). Localize to that round and apply the one-round theorem.',
            r'The displayed Lean result controls one round. Summing needs comparisons throughout the horizon. A statistical rate also needs a coverage probability and control of the radii.', ('ucb-round',)),
        'ts-posterior': Step('thompson', 'PosteriorKernel.canonicalPosterior_kernel_ae_eq_condDistrib_of_pair_map_eq',
            'Identify the posterior', 'How is the posterior tied to the observed history?', 'bayes posterior prior likelihood conditional distribution kernel',
            r'Q(H,\cdot)=\mathcal L(E\mid H)', 'The canonical posterior agrees with the conditional environment law.',
            r'The joint law must be the prior paired with the likelihood kernel. Disintegration identifies the canonical posterior \(Q\) with a version of the conditional law.',
            'The measurable maps and standard Borel assumptions in Lean matter. No claim is made for every null history.'),
        'ts-push': Step('thompson', T+'condDistrib_action_ae_eq_bestAction_of_posteriorMap',
            'Map environments to actions', 'Which distribution should the sampling rule implement?', 'thompson sampling action distribution pushforward',
            r'\mathcal L(A\mid H)=g_\# Q(H,\cdot)=\mathcal L(g(E)\mid H)',
            'Push the posterior through the same best-action rule.',
            r'Use the action-law hypothesis and the posterior identity. For an action set \(D\), the pushforward assigns it the posterior mass of \(g^{-1}(D)\).',
            'This requires a posterior action sampler. Measurability of a score alone does not supply one.'),
        'matching': Step('thompson', T+'condDistrib_action_ae_eq_bestAction_of_bayesianPairMap',
            'Match conditional laws', 'Why does Thompson sampling give probability matching?', 'thompson sampling posterior probability matching bayesian bandit',
            r'\mathcal L(A\mid H)=\mathcal L(g(E)\mid H)', 'The sampled action and the selected best action have the same conditional distribution.',
            r'First identify the true posterior from the joint law. Then use the implemented conditional action law. A measurable selector is required on the nonempty standard Borel action space.',
            r'Equal laws allow \(A\ne g(E)\) on a given outcome. A regret bound requires more work.', ('ts-posterior','ts-push')),
        'linear-upper': Step('linear', L+'linearValue_le_optimisticScore_of_matrixNorm_sub_le',
            'Certify optimism', 'Why is the linear score optimistic?', 'oful linear bandit ellipsoid dual norm upper confidence',
            r'v(x)\le s(x)', 'The score covers the true linear reward.',
            r'Apply dual Cauchy–Schwarz to the parameter error and the feature. Its absolute inner product is bounded by \(\beta w(x)\). Use the side that bounds underestimation.',
            'The confidence ellipsoid is an input. Positive definiteness supplies the inverse geometry.'),
        'linear-width': Step('linear', L+'optimisticScore_le_linearValue_add_two_mul_bonus_of_matrixNorm_sub_le',
            'Bound overestimation', 'Why is the optimistic score at most two bonuses too high?', 'oful linear bonus overestimate uncertainty',
            r's(y)\le v(y)+2\beta w(y)', 'One bonus covers estimation error and the other is added by the score.',
            r'The opposite side of the same absolute error bound controls \(\hat\theta^\top y-v(y)\). Add a bonus to obtain the score.',
            'The width depends on the chosen feature and the current design.'),
        'linear-gap': Step('linear', L+'linearValue_sub_finiteActionOptimisticChoice_le_two_mul_bonus',
            'Compare with the maximizer', 'How does OFUL bound linear bandit regret?', 'linear bandits linucb oful regret ellipsoid action maximization',
            r'v(x)-v(y)\le 2\beta w(y)', 'The chosen feature pays twice its confidence bonus.',
            r'For a comparator feature \(x\) and maximizing feature \(y\), use \(v(x)\le s(x)\le s(y)\). Subtract \(v(y)\) and bound the overestimate.',
            'The exact maximization certificate and the ellipsoid are essential here. An elliptical potential bound is needed for cumulative rates.', ('linear-upper','linear-width')),
        'pac-cover': Step('pac', P+'iidEpisodeBatch_allCoordinate_finiteBatchModel_confidence',
            'Control the empirical model', 'What coverage does the batch need?', 'pac mdp confidence batch coverage counts iid uniform transition',
            r'\mathbb P(\mathcal B)\le\delta', 'The simultaneous count failure set has probability at most delta.',
            r'Each expected visit count must strictly exceed the simultaneous count radius. The sum of transition coordinate radii times the value envelope must fit inside \(b\) at every coordinate. Off the failure set \(\mathcal B\), model confidence holds almost surely.',
            'Never-visited state-action pairs can invalidate the margin. The observations within one episode need not be independent.'),
        'pac-plan': Step('pac', 'FiniteHorizonRL.MDP.FiniteBatchModel.Confidence.optimism_and_expectedRegret_le_two_occupancySelectedRadiusRemaining',
            'Charge the selected radii', 'How does model confidence control policy loss?', 'pac mdp policy loss occupancy optimism bellman expected regret',
            r'J^*-J(\hat\pi)\le \mathbb E_{\hat\pi}\sum_{h<H}2r_h(S_h)',
            'Expected loss is bounded by twice the expected sum of selected radii.',
            r'For a fixed confident model, optimism upper bounds the optimal value. Bound the difference to the planned policy by propagating each selected radius through its state occupancy. Here \(J\) is the expected total return under the true dynamics.',
            'This expectation is over a fresh evaluation episode. Sampling a training batch is a different source of randomness.'),
        'pac-batch': Step('pac', P+'iidEpisodeBatch_allCoordinate_optimism_and_expectedRegret',
            'Separate the two laws', 'What is the PAC-MDP guarantee for this batch planner?', 'pac-mdp probably approximately correct batch policy finite horizon rl',
            r'J^*-J(\hat\pi)\le 2Hb\le\varepsilon',
            'Outside a set of mass at most delta, a bonus small enough gives an epsilon-accurate policy almost surely.',
            r'The library endpoint gives the occupancy bound outside the bad set, up to null batches. The linked corollary uses zero reward radius and constant transition bonus \(b\). Summing under a probability law costs \(2Hb\). Choose \(2Hb\le\varepsilon\).',
            'Conditional on the explicit coverage and size inequalities. This gives neither a solved sample-size formula nor an online PAC mistake count.', ('pac-cover','pac-plan')),
    }

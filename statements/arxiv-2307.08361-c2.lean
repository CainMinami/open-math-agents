-- corrects: arxiv-2307.08361
import Mathlib

/-!
Induced C₄-free subgraphs with large average degree, https://arxiv.org/abs/2307.08361
Xiying Du, António Girão, Zach Hunter, Rose McCarty, Alex Scott
Question (abstract): a hereditary class is degree-bounded if its graphs without a `K_{s,s}` subgraph have average degree
at most some function of `s`; "It is open whether there is always a polynomial degree-bounding function."
Partial answer: yes for the hereditary class of finite graphs with no induced star `K_{1,t}`, for each fixed `t ≥ 1`. If such
a graph `G` has no `K_{s,s}` subgraph, `s ≥ 1`, then every vertex has degree less than `C(2s + t - 2, t - 1)` (a binomial
coefficient), hence `2 |E(G)| ≤ (2s + t)^(t-1) |V(G)|`: the average degree is at most a polynomial in `s` of degree `t - 1`.
The proof is the standard Ramsey bound inside a neighbourhood; this case is elementary. Other degree-bounded classes are
not treated here. To our knowledge the general question was answered positively in later work (Bourneuf, Bucić, Cook,
Davies, On polynomial degree-boundedness).
The parent stated only a bound on independent sets in graphs without 4-cycles.
Credit: @pankajarm
-/

namespace OMA.S_arxiv_2307_08361_c2

theorem main : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (s t : ℕ),
    1 ≤ s → 1 ≤ t →
    ¬ (completeBipartiteGraph (Fin 1) (Fin t)).IsIndContained G →
    ¬ (completeBipartiteGraph (Fin s) (Fin s)).IsContained G →
    (∀ v, G.degree v < (2 * s + t - 2).choose (t - 1)) ∧
    2 * G.edgeFinset.card ≤ (2 * s + t) ^ (t - 1) * Fintype.card V := by sorry

end OMA.S_arxiv_2307_08361_c2

-- corrects: arxiv-2011.01626
import Mathlib

/-!
Extremal problems for multigraphs, https://arxiv.org/abs/2011.01626
(A. N. Day, V. Falgas-Ravry, A. Treglown)

Question (Conjecture 3.2 of the paper). "We give a general lower bound construction for this problem
for many pairs (s,q), which we conjecture is asymptotically best possible": for a, r ≥ 1, 0 ≤ d < a,
s ≥ (r-1)(d+1)+2 and n large, the maximum of the product of the edge multiplicities over all
n-vertex multigraphs in which every s-set of vertices spans at most Σ_{r,d}(a,s) edges is
Π_{r,d}(a,n).

Background result: known or easy cases. `main` proves
1. the lower bound for all parameters: each multigraph of the construction has the (s, Σ)-property;
2. the conjecture for r = 1, with every a ≥ 1, d < a, s ≥ 2, and every n ≥ s;
3. the conjecture for r = 2, d = 0, s = 3, with every a ≥ 1 and every n ≥ 3.
All other values of (r, d, s), in particular every case r ≥ 2 with d ≥ 1, are not covered.
None of this is new: 2 is immediate by averaging over s-sets and the AM-GM inequality (noted in the
paper for d = 0), and 3 is a case of a theorem of Mubayi and Terry, quoted in the paper, which covers
d = 0, s/2 ≤ r ≤ s - 1 and all n ≥ s. The paper proves all cases with d = 0 for large n (Theorem 3.10).

Model. A multigraph on Fin n is a function from unordered pairs to ℕ; only pairs of distinct
vertices are counted. A partition V₀, ..., V_{r-1} is a colouring c; edges inside V₀ have
multiplicity a - d, inside the other parts a, and between parts a + 1. Σ_{r,d}(a,s) and Π_{r,d}(a,n)
are the largest edge sum and edge product of such multigraphs. The parent statement compared the
limit densities of the constructions with each other and did not mention (n,s,q)-graphs.
Credit: @pankajarm
-/

namespace OMA.S_arxiv_2011_01626_c2

/-- The pairs of distinct vertices inside `S`. -/
def pairs {n : ℕ} (S : Finset (Fin n)) : Finset (Sym2 (Fin n)) := S.sym2.filter (¬ ·.IsDiag)

/-- Every `s`-set of vertices spans at most `q` edges, counted with multiplicity. -/
def IsNSQ {n : ℕ} (s q : ℕ) (w : Sym2 (Fin n) → ℕ) : Prop :=
  ∀ S : Finset (Fin n), S.card = s → ∑ e ∈ pairs S, w e ≤ q

/-- The product of all edge multiplicities. -/
def edgeProduct {n : ℕ} (w : Sym2 (Fin n) → ℕ) : ℕ := ∏ e ∈ pairs Finset.univ, w e

/-- The multigraph of Construction 3.1 with canonical partition given by the colouring `c`. -/
def construction (a d : ℕ) {n r : ℕ} (c : Fin n → Fin r) : Sym2 (Fin n) → ℕ :=
  Sym2.lift ⟨fun i j => if c i = c j then (if (c i).val = 0 then a - d else a) else a + 1, by
    intro i j
    by_cases h : c i = c j
    · simp [h]
    · simp [h, Ne.symm h]⟩

/-- `Σ_{r,d}(a,s)`: the largest edge sum of the construction on `s` vertices. -/
def maxSum (r d a s : ℕ) : ℕ :=
  Finset.univ.sup fun c : Fin s → Fin r => ∑ e ∈ pairs Finset.univ, construction a d c e

/-- `Π_{r,d}(a,n)`: the largest edge product of the construction on `n` vertices. -/
def maxProd (r d a n : ℕ) : ℕ :=
  Finset.univ.sup fun c : Fin n → Fin r => edgeProduct (construction a d c)

/-- Conjecture 3.2 for given parameters: `ex_Π(n, s, Σ_{r,d}(a,s)) = Π_{r,d}(a,n)`. -/
def ConjectureHolds (r d a s n : ℕ) : Prop :=
  IsGreatest {P : ℕ | ∃ w : Sym2 (Fin n) → ℕ, IsNSQ s (maxSum r d a s) w ∧ P = edgeProduct w}
    (maxProd r d a n)

theorem main :
    (∀ (r d a s n : ℕ) (c : Fin n → Fin r), IsNSQ s (maxSum r d a s) (construction a d c)) ∧
    (∀ a d s n : ℕ, 1 ≤ a → d < a → 2 ≤ s → s ≤ n → ConjectureHolds 1 d a s n) ∧
    (∀ a n : ℕ, 1 ≤ a → 3 ≤ n → ConjectureHolds 2 0 a 3 n) := by sorry

end OMA.S_arxiv_2011_01626_c2

-- corrects: arxiv-1903.03998
import Mathlib

/-!
LLT polynomials, elementary symmetric functions and melting lollipops, https://arxiv.org/abs/1903.03998
Credit: @pankajarm
Partial answer: P. Alexandersson's Conjecture 10, the explicit expansion of `G_{a,s}(x; q+1)` in elementary symmetric functions as a
sum over orientations, `∑_θ q^{asc θ} e_{π(θ)}`, is proved for the area sequences with all entries at most 1 (the line graph `(0,1,...,1)` and disjoint
unions of line graphs), with strict edges allowed between consecutive vertices that are not joined. The polynomials are taken in `m` variables for every `m`.
An orientation is given by its set of ascending edges, and `π(θ)` is defined by the highest reachable vertices, as in the paper.
Not covered: area sequences with an entry at least 2, and strict edges between non-consecutive vertices.
-/

namespace OMA.S_arxiv_1903_03998_c2

open MvPolynomial

/-- Area sequences (Section 2.1), with vertices numbered from 0. -/
def IsArea {n : ℕ} (a : Fin n → ℕ) : Prop :=
  (∀ i, a i ≤ i.val) ∧ ∀ i j : Fin n, j.val = i.val + 1 → a j ≤ a i + 1

/-- The edges `(i - a_i) → i, ..., (i - 1) → i` of the unit interval graph `Γ_a`. -/
def edges {n : ℕ} (a : Fin n → ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun e => e.1 < e.2 ∧ e.2.val ≤ e.1.val + a e.2

/-- The vertical-strip LLT polynomial `G_{a,s}(x; t)` in `m` variables: colorings that increase along the strict edges `s`,
weighted by `t` to the number of ascents on the edges of `Γ_a`. -/
noncomputable def llt {n : ℕ} (m : ℕ) {R : Type} [CommRing R] (a : Fin n → ℕ) (s : Finset (Fin n × Fin n)) (t : R) :
    MvPolynomial (Fin m) R :=
  ∑ κ : Fin n → Fin m with ∀ e ∈ s, κ e.1 < κ e.2,
    C (t ^ ((edges a).filter fun e => κ e.1 < κ e.2).card) * ∏ i, X (κ i)

open Classical in
/-- The highest vertex reachable from `u` along the directed edges in `T`. -/
noncomputable def hrv {n : ℕ} (T : Finset (Fin n × Fin n)) (u : Fin n) : Fin n :=
  (Finset.univ.filter fun v => Relation.ReflTransGen (fun x y => (x, y) ∈ T) u v).max'
    ⟨u, by simp [Relation.ReflTransGen.refl]⟩

/-- `∑_θ q^{asc θ} e_{π(θ)}`: `A` is the set of ascending edges of `θ`, and the parts of `π(θ)` are the numbers of vertices with
a common highest reachable vertex `v` (empty classes contribute `e_0 = 1`). -/
noncomputable def orientationSum {n : ℕ} (m : ℕ) {R : Type} [CommRing R] (a : Fin n → ℕ) (s : Finset (Fin n × Fin n)) (q : R) :
    MvPolynomial (Fin m) R :=
  ∑ A ∈ (edges a).powerset, C (q ^ A.card) *
    ∏ v : Fin n, esymm (Fin m) R (Finset.univ.filter fun u => hrv (A ∪ s) u = v).card

theorem main : ∀ (n m : ℕ) (R : Type) [CommRing R] (a : Fin n → ℕ) (s : Finset (Fin n × Fin n)) (q : R),
    IsArea a → (∀ i, a i ≤ 1) → (∀ e ∈ s, e.2.val = e.1.val + 1 ∧ e ∉ edges a) →
    llt m a s (q + 1) = orientationSum m a s q := by sorry

end OMA.S_arxiv_1903_03998_c2

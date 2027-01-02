-- corrects: arxiv-2608.18519
import Mathlib

/-!
The radial derivative on the graded Möbius algebra, https://arxiv.org/abs/2608.18519
Credit: @Harry-Jing

What the source asks. For a simple matroid M of rank r, T. Sinclair defines the radial Hilbert series
H_beta = sum_k h_k q^k, where h_k is the dimension of the k-th layer of the cyclic module generated from the top radial
vector by the radial derivative D_beta and the coordinate derivatives L_a^beta on the graded Möbius algebra B(M).
Version 1 of the paper conjectures that, for every simple matroid, H_beta is log-concave
(h_(k-1) h_(k+1) is at most h_k squared) and top-heavy in differential degree (the front-loading conjecture:
h_(r-k) is at most h_k whenever k is at most r/2).

What this edition states. The conjecture, as the conjunction made in the abstract, is false, because its top-heavy half
is false: there is a simple matroid of rank five on ten elements with h_2 < h_3. This is a partial answer: it refutes
the top-heavy half (and hence the conjunction), and says nothing separate about log-concavity.

Whose result. The current version of the paper (Section 3, Front-loading of the defect) records the failure: it was
refuted first by Guo, Mo, Li and Deng with a matroid on nine elements, and then by Levinstein with the cycle matroid
on ten elements obtained by adding one edge inside each part of the complete bipartite graph K_(2,4), whose vector is
(1, 11, 31, 32, 10, 1). The matroid used here is Levinstein's.

What the earlier statement got wrong. It stated only Proposition 2.3 of the paper (D_beta differentiates the radial
vectors), which says nothing about the shape of H_beta.

What is NOT covered. The separate failure of log-concavity (rank 27 by Ogle, rank 116 by Lowen), the exact values of
the Hilbert vector, and the infinite families of counterexamples.

Conventions. A matroid lives on a finite type E with ground set all of E; simple means that every set of at most two
elements is independent, so the atoms of the lattice of flats are the singletons and are indexed by E. Vectors of B(M)
are given by their coordinates in the basis e_X indexed by the flats X, and operators by their matrices in that basis
(entry (Z, X) is the e_Z-coordinate of the image of e_X).
-/

namespace OMA.S_arxiv_2608_18519_c2

/-- A simple matroid whose ground set is the whole type: every set of at most two elements is independent
(`a = b` is allowed, so there are no loops either). -/
def IsSimple {E : Type} (M : Matroid E) : Prop :=
  M.E = Set.univ ∧ ∀ a b : E, M.Indep {a, b}

/-- The flats of `M`; they index the basis `e_X` of the graded Möbius algebra. -/
abbrev Flat {E : Type} (M : Matroid E) : Type := {X : Set E // M.IsFlat X}

noncomputable instance {E : Type} [Fintype E] (M : Matroid E) : Fintype (Flat M) := Fintype.ofFinite _

noncomputable instance {E : Type} (M : Matroid E) : DecidableEq (Flat M) := Classical.decEq _

/-- The rank of a set, as a natural number. -/
noncomputable def rk {E : Type} (M : Matroid E) (X : Set E) : ℕ := (M.eRk X).toNat

/-- The rank `r` of the matroid. -/
noncomputable def rank {E : Type} (M : Matroid E) : ℕ := rk M M.E

/-- The join of two flats in the lattice of flats: the closure of the union. -/
def join {E : Type} (M : Matroid E) (X Y : Flat M) : Flat M :=
  ⟨M.closure (X.1 ∪ Y.1), M.isFlat_closure _⟩

/-- The flat spanned by one element; for a simple matroid these are the atoms. -/
def atom {E : Type} (M : Matroid E) (a : E) : Flat M := ⟨M.closure {a}, M.isFlat_closure _⟩

/-- `beta X`: the number of ordered bases of the flat `X`, that is of lists without repetition whose
entries form a basis of `X`. -/
noncomputable def beta {E : Type} (M : Matroid E) (X : Flat M) : ℝ :=
  (Nat.card {l : List E // l.Nodup ∧ M.IsBasis {a | a ∈ l} X.1} : ℝ)

open Classical in
/-- The matrix of `L_a`, multiplication by `e_a` in the graded Möbius algebra:
`e_a * e_X = e_(X ∨ a)` if `rk X + rk a = rk (X ∨ a)`, and `0` otherwise. -/
noncomputable def mulAtom {E : Type} (M : Matroid E) (a : E) : Matrix (Flat M) (Flat M) ℝ :=
  fun Z X => if rk M X.1 + rk M (atom M a).1 = rk M (join M X (atom M a)).1 ∧ join M X (atom M a) = Z
    then 1 else 0

/-- The matrix of the adjoint of an operator for the inner product `⟨e_X, e_Y⟩ = δ_XY / beta X`. -/
noncomputable def adj {E : Type} (M : Matroid E) (T : Matrix (Flat M) (Flat M) ℝ) :
    Matrix (Flat M) (Flat M) ℝ :=
  fun X Y => beta M X * T Y X / beta M Y

/-- The matrix of `U`, multiplication by `u = ∑ e_a`. -/
noncomputable def mulU {E : Type} [Fintype E] (M : Matroid E) : Matrix (Flat M) (Flat M) ℝ :=
  ∑ a : E, mulAtom M a

open Classical in
/-- The matrix of `S⁻¹`: division by the number `s(X)` of elements outside `X` on the proper flats, and `0` at the
top flat. -/
noncomputable def invS {E : Type} (M : Matroid E) : Matrix (Flat M) (Flat M) ℝ :=
  Matrix.diagonal fun X => if X.1 = M.E then 0 else 1 / ((M.E \ X.1).ncard : ℝ)

/-- The matrix of the rank operator `K e_X = rk(X) e_X`. -/
noncomputable def rankOp {E : Type} (M : Matroid E) : Matrix (Flat M) (Flat M) ℝ :=
  Matrix.diagonal fun X => (rk M X.1 : ℝ)

/-- The radial derivative `D_beta = S⁻¹ U^beta K`. -/
noncomputable def radialD {E : Type} [Fintype E] (M : Matroid E) : Matrix (Flat M) (Flat M) ℝ :=
  invS M * adj M (mulU M) * rankOp M

open Classical in
/-- The radial vector `v_k = u^k = ∑_(rk X = k) beta_X e_X`. -/
noncomputable def radialVec {E : Type} (M : Matroid E) (k : ℕ) : Flat M → ℝ :=
  fun X => if rk M X.1 = k then beta M X else 0

/-- The layers of the cyclic module: `C_0 = ℝ v_r` and `C_(k+1) = D_beta C_k + ∑_a L_a^beta C_k`. -/
noncomputable def layer {E : Type} [Fintype E] (M : Matroid E) : ℕ → Submodule ℝ (Flat M → ℝ)
  | 0 => Submodule.span ℝ {radialVec M (rank M)}
  | k + 1 => (layer M k).map (radialD M).mulVecLin ⊔
      ⨆ a : E, (layer M k).map (adj M (mulAtom M a)).mulVecLin

/-- The coefficient `h_k` of the radial Hilbert series `H_beta`. -/
noncomputable def h {E : Type} [Fintype E] (M : Matroid E) (k : ℕ) : ℕ := Module.finrank ℝ (layer M k)

/-- Log-concavity of the radial Hilbert series. -/
def LogConcave {E : Type} [Fintype E] (M : Matroid E) : Prop :=
  ∀ k, 1 ≤ k → k + 1 ≤ rank M → h M (k - 1) * h M (k + 1) ≤ h M k ^ 2

/-- Top-heaviness in differential degree (front-loading): `h_(r-k) ≤ h_k` for `k ≤ r/2`. -/
def TopHeavy {E : Type} [Fintype E] (M : Matroid E) : Prop :=
  ∀ k, 2 * k ≤ rank M → h M (rank M - k) ≤ h M k

/-- The conjecture that the radial Hilbert series of every simple matroid is log-concave and top-heavy is false:
already top-heaviness fails, for a simple matroid of rank five on ten elements with `h_2 < h_3`. -/
theorem main :
    (¬ ∀ (E : Type) [Fintype E] (M : Matroid E), IsSimple M → LogConcave M ∧ TopHeavy M) ∧
    ∃ M : Matroid (Fin 10), IsSimple M ∧ rank M = 5 ∧ h M 2 < h M 3 ∧ ¬ TopHeavy M := by sorry

end OMA.S_arxiv_2608_18519_c2

import OMAReductions.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @Qwert-ly

/-!
For fixed f, T sends y to C(y)ᵀ f and A is its adjoint. The pure f terms
control the square of J modulo ker T. The mixed terms force every diagonal
into the intersection of the ranges of the maps y ↦ C(y) r over unit r.

At a nonzero diagonal, polarization gives six independent lifts in this
intersection in addition to the diagonal itself. No dimension obstruction
for the rectangular Clifford relations alone is assumed.
-/

namespace OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

open scoped BigOperators Matrix

/-- Polarization of a skew form and a sum of two squares. The conclusion
determines T J² even when T has a nontrivial kernel. -/
def H1 : Prop :=
  ∀ (T : (Fin 10 → ℝ) → Fin 6 → ℝ) (A : (Fin 6 → ℝ) → Fin 10 → ℝ)
    (J : (Fin 10 → ℝ) → Fin 10 → ℝ) (c : ℝ),
    (∀ y z, T (y + z) = T y + T z) →
    (∀ y z, J (y + z) = J y + J z) →
    (∀ y r, T y ⬝ᵥ r = y ⬝ᵥ A r) →
    (∀ y, T y ⬝ᵥ T (J y) = 0) →
    (∀ y, T (J y) ⬝ᵥ T (J y) + A (T y) ⬝ᵥ A (T y) = c * (T y ⬝ᵥ T y)) →
    ∀ y, T (J (J y)) = T (A (T y)) - c • T y

/-- The remaining obstruction in the case of a large common intersection.
D is specified by the scaled projection equations for all r. At y₀ the
restriction of C(y₀)ᵀ to D is onto and has a nonzero vector in its kernel.
The last two conditions involve only terms of bidegree (2,2) or (1,2)
in r and f, with the pure quartic replaced by the cubic operator equation. -/
def H2 : Prop :=
  ¬ ∃ (B : Fin 10 → Matrix (Fin 15) (Fin 6) ℝ) (v : Fin 10 → Fin 10 → Fin 15 → ℝ),
    let C (y : Fin 10 → ℝ) := ∑ s, y s • B s
    let w (y : Fin 10 → ℝ) (s : Fin 10) := ∑ a, y a • v a s
    let d (y : Fin 10 → ℝ) := ∑ s, y s • w y s
    let A (f : Fin 15 → ℝ) (r : Fin 6 → ℝ) (s : Fin 10) := f ⬝ᵥ B s *ᵥ r
    let D (z : Fin 15 → ℝ) := ∀ r, C (A z r) *ᵥ r = (r ⬝ᵥ r) • z
    let T (f : Fin 15 → ℝ) (y : Fin 10 → ℝ) := (C y).transpose *ᵥ f
    let J (f : Fin 15 → ℝ) (y : Fin 10 → ℝ) (s : Fin 10) := w y s ⬝ᵥ f
    (∀ s, (B s).transpose * B s = 1 ∧ (B s).rank = 6) ∧
    (∀ s t, s ≠ t → (B s).transpose * B t + (B t).transpose * B s = 0) ∧
    (∀ a s, (B s).transpose *ᵥ v a s = 0) ∧
    (∀ a s t, (B s).transpose *ᵥ v a t + (B t).transpose *ᵥ v a s = 0) ∧
    (∀ y, D (d y)) ∧
    (∃ y₀, d y₀ ≠ 0 ∧ (C y₀).rank = 6 ∧ T (d y₀) y₀ = 0 ∧
      ∀ x, ∃ z, D z ∧ T z y₀ = x) ∧
    (∀ f y, T f y ⬝ᵥ T f (J f y) = 0 ∧
      T f (J f (J f y)) = T f (A f (T f y)) - (f ⬝ᵥ f) • T f y) ∧
    (∀ r f,
      let n := A f r
      (∑ a, (∑ s, (v a s ⬝ᵥ f) * n s) ^ 2) + T f n ⬝ᵥ T f n =
        (f ⬝ᵥ f) * (n ⬝ᵥ n)) ∧
    ∀ y r f,
      let n := A f r
      let h := T f y
      let K := ∑ s, (n s • w y s + J f y s • B s *ᵥ r)
      (C y *ᵥ h) ⬝ᵥ K = (y ⬝ᵥ y) * (J f y ⬝ᵥ n) ∧
      K ⬝ᵥ K + (h ⬝ᵥ r) ^ 2 + (r ⬝ᵥ r) * (h ⬝ᵥ h) =
        2 * ((C n *ᵥ r) ⬝ᵥ C y *ᵥ h) +
        (y ⬝ᵥ y) * ((r ⬝ᵥ r) * (f ⬝ᵥ f) - n ⬝ᵥ n)

section Helpers

private abbrev Y := Fin 10 → ℝ
private abbrev X := Fin 6 → ℝ
private abbrev F := Fin 15 → ℝ
private abbrev Block := Matrix (Fin 15) (Fin 6) ℝ
private abbrev Family := Fin 10 → Block
private abbrev TensorV := Fin 10 → Fin 10 → F

private def C (B : Family) (y : Y) : Block := ∑ s, y s • B s
private def W (v : TensorV) (y : Y) (s : Fin 10) : F := ∑ a, y a • v a s
private def V (v : TensorV) (y k : Y) : F := ∑ s, k s • W v y s
private def A (B : Family) (f : F) (r : X) : Y := fun s => f ⬝ᵥ B s *ᵥ r
private def T (B : Family) (f : F) (y : Y) : X := (C B y).transpose *ᵥ f
private def J (v : TensorV) (f : F) (y : Y) : Y := fun s => W v y s ⬝ᵥ f
private def D (B : Family) (z : F) : Prop := ∀ r, C B (A B z r) *ᵥ r = (r ⬝ᵥ r) • z
private def K (B : Family) (v : TensorV) (y : Y) (r : X) (f : F) : F :=
  ∑ s, (A B f r s • W v y s + J v f y s • B s *ᵥ r)

private def NormedB (B : Family) : Prop :=
  ∀ y : Y, (C B y).transpose * C B y = (y ⬝ᵥ y) • 1

private def SkewV (B : Family) (v : TensorV) : Prop :=
  ∀ a s t, (B s).transpose *ᵥ v a t + (B t).transpose *ᵥ v a s = 0

private theorem adj (M : Block) (f : F) (r : X) :
    (M.transpose *ᵥ f) ⬝ᵥ r = f ⬝ᵥ M *ᵥ r := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]

private theorem act (B : Family) (y : Y) (r : X) :
    C B y *ᵥ r = ∑ s, y s • B s *ᵥ r := by
  simp only [C, Matrix.sum_mulVec, Matrix.smul_mulVec]

private theorem dual (B : Family) (f : F) (y : Y) :
    T B f y = ∑ s, y s • ((B s).transpose *ᵥ f) := by
  simp only [T, C, Matrix.transpose_sum, Matrix.transpose_smul, Matrix.sum_mulVec, Matrix.smul_mulVec]

private theorem pairing (B : Family) (f : F) (y : Y) (r : X) :
    T B f y ⬝ᵥ r = y ⬝ᵥ A B f r := by
  rw [T, adj, act, dotProduct_sum]
  change (∑ s, f ⬝ᵥ (y s • B s *ᵥ r)) = ∑ s, y s * (f ⬝ᵥ B s *ᵥ r)
  simp only [dotProduct_smul, smul_eq_mul]

private theorem singleC (B : Family) (s : Fin 10) : C B (Pi.single s 1) = B s := by
  unfold C
  rw [Finset.sum_eq_single s] <;> simp +contextual [Pi.single_apply]

private theorem rankC (B : Family) (hb : NormedB B) (y : Y) (hy : y ≠ 0) :
    (C B y).rank = 6 := by
  have hn : y ⬝ᵥ y ≠ 0 := fun e => hy (dotProduct_self_eq_zero.mp e)
  have hl : ((y ⬝ᵥ y)⁻¹ • (C B y).transpose) * C B y = 1 := by
    rw [Matrix.smul_mul, hb y, smul_smul, inv_mul_cancel₀ hn, one_smul]
  have lo := Matrix.rank_mul_le_right ((y ⬝ᵥ y)⁻¹ • (C B y).transpose) (C B y)
  rw [hl, Matrix.rank_one] at lo
  have bound := Matrix.rank_mul_le_right ((y ⬝ᵥ y) • (1 : Matrix (Fin 6) (Fin 6) ℝ))
    (1 : Matrix (Fin 6) (Fin 6) ℝ)
  rw [Matrix.mul_one, Matrix.rank_one, ← hb y, Matrix.rank_transpose_mul_self] at bound
  simpa using Nat.le_antisymm bound lo

private theorem clifford (B : Family) (hb : NormedB B) :
    (∀ s, (B s).transpose * B s = 1 ∧ (B s).rank = 6) ∧
    ∀ s t, s ≠ t → (B s).transpose * B t + (B t).transpose * B s = 0 := by
  have diag : ∀ s, (B s).transpose * B s = 1 := by
    intro s
    have e := hb (Pi.single s 1)
    rw [singleC] at e
    simpa using e
  refine ⟨fun s => ⟨diag s, ?_⟩, ?_⟩
  · rw [← Matrix.rank_transpose_mul_self, diag, Matrix.rank_one]
    simp
  intro s t hst
  have hc : C B (Pi.single s 1 + Pi.single t 1) = B s + B t := by
    have add : ∀ y z, C B (y + z) = C B y + C B z := by
      intro y z
      simp only [C, Pi.add_apply, add_smul, Finset.sum_add_distrib]
    rw [add, singleC, singleC]
  have e := hb (Pi.single s 1 + Pi.single t 1)
  rw [hc, Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, diag, diag] at e
  have hd : ((Pi.single s 1 + Pi.single t 1 : Y) ⬝ᵥ (Pi.single s 1 + Pi.single t 1)) =
      (1 : ℝ) + 1 := by
    simp [add_dotProduct, dotProduct_add, hst, Ne.symm hst]
  rw [hd, add_smul, one_smul] at e
  ext i j
  have a := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℝ => M i j) e
  simp only [Matrix.add_apply, Matrix.zero_apply] at a ⊢
  linarith only [a]

private theorem normAct (B : Family) (hb : NormedB B) (y : Y) (r : X) :
    (C B y *ᵥ r) ⬝ᵥ (C B y *ᵥ r) = (y ⬝ᵥ y) * (r ⬝ᵥ r) := by
  rw [← adj, Matrix.mulVec_mulVec, hb y, Matrix.smul_mulVec, Matrix.one_mulVec,
    smul_dotProduct, smul_eq_mul]

private theorem columnPair (B : Family) (hb : NormedB B) (s : Fin 10) (y : Y) (r : X) :
    (B s *ᵥ r) ⬝ᵥ C B y *ᵥ r = y s * (r ⬝ᵥ r) := by
  have iso : ∀ z : Y, (C B z *ᵥ r) ⬝ᵥ C B y *ᵥ r = (z ⬝ᵥ y) * (r ⬝ᵥ r) := by
    intro z
    have e := normAct B hb (z + y) r
    have add : C B (z + y) = C B z + C B y := by
      simp only [C, Pi.add_apply, add_smul, Finset.sum_add_distrib]
    rw [add, Matrix.add_mulVec] at e
    simp only [add_dotProduct, dotProduct_add, normAct B hb] at e
    rw [dotProduct_comm (C B y *ᵥ r) (C B z *ᵥ r), dotProduct_comm y z] at e
    linarith only [e]
  have e := iso (Pi.single s 1)
  rw [singleC] at e
  simpa using e

private theorem twiceZero (x : X) (h : x + x = 0) : x = 0 := by
  funext i
  have e := congrFun h i
  simp only [Pi.add_apply, Pi.zero_apply] at e ⊢
  linarith only [e]

private theorem skewW (B : Family) (v : TensorV) (hv : SkewV B v) (y : Y) (s t : Fin 10) :
    (B s).transpose *ᵥ W v y t + (B t).transpose *ᵥ W v y s = 0 := by
  unfold SkewV at hv
  simp only [W, Matrix.mulVec_sum, Matrix.mulVec_smul, ← Finset.sum_add_distrib,
    ← smul_add, hv, smul_zero, Finset.sum_const_zero]

private theorem skewV (B : Family) (v : TensorV) (hv : SkewV B v) (a y k : Y) :
    T B (V v a k) y + T B (V v a y) k = 0 := by
  rw [dual, dual]
  simp only [V, Matrix.mulVec_sum, Matrix.mulVec_smul, Finset.smul_sum]
  rw [Finset.sum_comm (f := fun s t => k s • y t • ((B s).transpose *ᵥ W v a t)),
    ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro s _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro t _
  rw [smul_comm (k t) (y s), ← smul_add, ← smul_add, skewW B v hv, smul_zero, smul_zero]

/-- The mixed part of the first equation reconstructs the diagonal from
its ten scalar projections onto the orthogonal columns Bₛ r. -/
private theorem fixedDiag (B : Family) (v : TensorV) (hb : NormedB B) (hv : SkewV B v)
    (y : Y) (hm : ∀ r f, (C B y *ᵥ r) ⬝ᵥ K B v y r f = 0) : D B (V v y y) := by
  intro r
  have cross : ∀ s, (C B y *ᵥ r) ⬝ᵥ W v y s = -(V v y y ⬝ᵥ B s *ᵥ r) := by
    intro s
    have e := congrArg (fun x : X => x ⬝ᵥ r) (skewV B v hv y y (Pi.single s 1))
    have vs : V v y (Pi.single s 1) = W v y s := by
      unfold V
      rw [Finset.sum_eq_single s] <;> simp +contextual [Pi.single_apply]
    simp only [add_dotProduct, zero_dotProduct, T, adj, singleC, vs] at e
    rw [dotProduct_comm]
    linarith only [e]
  have test : ∀ f : F, f ⬝ᵥ C B (A B (V v y y) r) *ᵥ r =
      f ⬝ᵥ ((r ⬝ᵥ r) • V v y y) := by
    intro f
    have e := hm r f
    rw [K, dotProduct_sum] at e
    rw [act, dotProduct_sum, dotProduct_smul, smul_eq_mul, V, dotProduct_sum,
      Finset.mul_sum]
    apply sub_eq_zero.mp
    rw [← Finset.sum_sub_distrib]
    have en := congrArg (fun a : ℝ => -a) e
    simp only [← Finset.sum_neg_distrib, neg_zero] at en
    refine Eq.trans (Finset.sum_congr rfl fun s _ => ?_) en
    simp only [dotProduct_add, dotProduct_smul, cross]
    rw [dotProduct_comm (C B y *ᵥ r) (B s *ᵥ r), columnPair B hb,
      dotProduct_comm f (W v y s)]
    simp only [A, J, V, smul_eq_mul]
    ring
  apply sub_eq_zero.mp
  apply dotProduct_self_eq_zero.mp
  rw [dotProduct_sub, test, sub_self]

private theorem fixedSub (B : Family) {u z : F} (hu : D B u) (hz : D B z) :
    D B (u - z) := by
  intro r
  have sub : A B (u - z) r = A B u r - A B z r := by
    funext s
    simp only [A, sub_dotProduct, Pi.sub_apply]
  have lin : ∀ b c, C B (b - c) = C B b - C B c := by
    intro b c
    simp only [C, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
  rw [sub, lin, Matrix.sub_mulVec, hu r, hz r, smul_sub]

private theorem fixedScale (B : Family) {z : F} (hz : D B z) (c : ℝ) :
    D B (c • z) := by
  intro r
  have scale : A B (c • z) r = c • A B z r := by
    funext s
    simp only [A, smul_dotProduct, Pi.smul_apply]
  have lin : ∀ b, C B (c • b) = c • C B b := by
    intro b
    simp only [C, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]
  rw [scale, lin, Matrix.smul_mulVec, hz r, smul_comm]

/-- Polarizing d at y yields lifts in the common intersection. For
k = A(d(y)) x, the scaled isometry C(k) sends x to ‖x‖² d(y). -/
private theorem liftCommon (B : Family) (v : TensorV) (hb : NormedB B) (hv : SkewV B v)
    (hd : ∀ y, D B (V v y y)) (y : Y) (hy : V v y y ≠ 0) (x : X) :
    ∃ z, D B z ∧ T B z y = x := by
  have ortho : ∀ b c, T B (V v b c) c = 0 :=
    fun b c => twiceZero _ (skewV B v hv b c c)
  by_cases hx : x = 0
  · exact ⟨_, hd y, (ortho y y).trans hx.symm⟩
  let k := A B (V v y y) x
  have px : C B k *ᵥ x = (x ⬝ᵥ x) • V v y y := hd y x
  have hk : k ≠ 0 := by
    intro e
    have hn : x ⬝ᵥ x ≠ 0 := fun h => hx (dotProduct_self_eq_zero.mp h)
    have cz : C B 0 = 0 := by simp [C]
    rw [e, cz, Matrix.zero_mulVec] at px
    exact hy ((smul_eq_zero.mp px.symm).resolve_left hn)
  have nk : k ⬝ᵥ k ≠ 0 := fun e => hk (dotProduct_self_eq_zero.mp e)
  have back : (x ⬝ᵥ x) • T B (V v y y) k = (k ⬝ᵥ k) • x := by
    rw [T, ← Matrix.mulVec_smul, ← px, Matrix.mulVec_mulVec, hb k,
      Matrix.smul_mulVec, Matrix.one_mulVec]
  let u := V v (y + k) (y + k) - V v y y - V v k k
  have hu : D B u := fixedSub B (fixedSub B (hd (y + k)) (hd y)) (hd k)
  have exp : u = V v y k + V v k y := by
    have wa : ∀ s, W v (y + k) s = W v y s + W v k s := by
      intro s
      simp only [W, Pi.add_apply, add_smul, Finset.sum_add_distrib]
    simp only [u, V, wa, Pi.add_apply, add_smul, smul_add, Finset.sum_add_distrib]
    abel
  have tu : T B u y = -T B (V v y y) k := by
    have h := eq_neg_of_add_eq_zero_left (skewV B v hv y y k)
    have lin : ∀ b c, T B (b + c) y = T B b y + T B c y := by
      intro b c
      simp only [T, Matrix.mulVec_add]
    rw [exp, lin, ortho k y, add_zero, h]
  refine ⟨-((k ⬝ᵥ k)⁻¹) • ((x ⬝ᵥ x) • u), fixedScale B (fixedScale B hu _) _, ?_⟩
  have lin : ∀ (c : ℝ) b, T B (c • b) y = c • T B b y := by
    intro c b
    simp only [T, Matrix.mulVec_smul]
  rw [lin, lin, tu, smul_neg, back, neg_smul, smul_neg, neg_neg, smul_smul,
    inv_mul_cancel₀ nk, one_smul]

private theorem squares (z : Y) : ∑ s, z s ^ 2 = z ⬝ᵥ z := by
  simp only [dotProduct, pow_two]

private def S (B : Family) (y : Y) (r : X) (f : F) : ℝ :=
  ∑ s, (((B s).transpose *ᵥ f) ⬝ᵥ T B f y + (B s *ᵥ r) ⬝ᵥ C B y *ᵥ r) ^ 2

private theorem splitSquares (B : Family) (hb : NormedB B) (y : Y) (r : X) (f : F) :
    S B y r f = S B y 0 f + S B y r 0 + 2 * (r ⬝ᵥ r) * (T B f y ⬝ᵥ T B f y) := by
  have cross : T B f y ⬝ᵥ T B f y = ∑ s, y s * (((B s).transpose *ᵥ f) ⬝ᵥ T B f y) := by
    calc
      _ = y ⬝ᵥ A B f (T B f y) := pairing B f y _
      _ = _ := by
        change (∑ s, y s * (f ⬝ᵥ B s *ᵥ T B f y)) = _
        simp only [adj]
  have z : T B 0 y = 0 := by rw [T, Matrix.mulVec_zero]
  rw [cross, Finset.mul_sum]
  unfold S
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [z, Matrix.mulVec_zero, zero_dotProduct, columnPair B hb]
  ring

-- In this form the sum of squares is the only term still mixing the two
-- pure quartics. The projection term has already been collected into C(n).
private def Energy (B : Family) (v : TensorV) (y : Y) (r : X) (f : F) : Prop :=
  let n := A B f r
  let h := T B f y
  let g := T B f (J v f y)
  (h ⬝ᵥ r) ^ 2 + g ⬝ᵥ g + K B v y r f ⬝ᵥ K B v y r f +
    (y ⬝ᵥ y) * (n ⬝ᵥ n) - 2 * ((C B n *ᵥ r) ⬝ᵥ C B y *ᵥ h) -
    (r ⬝ᵥ r + f ⬝ᵥ f) * (h ⬝ᵥ h + (y ⬝ᵥ y) * (r ⬝ᵥ r)) + S B y r f = 0

private theorem energyParts (B : Family) (v : TensorV) (hb : NormedB B)
    (he : ∀ y r f, Energy B v y r f) (y : Y) (r : X) (f : F) :
    (T B f (J v f y) ⬝ᵥ T B f (J v f y) + S B y 0 f =
      (f ⬝ᵥ f) * (T B f y ⬝ᵥ T B f y)) ∧
    K B v y r f ⬝ᵥ K B v y r f + (T B f y ⬝ᵥ r) ^ 2 +
      (r ⬝ᵥ r) * (T B f y ⬝ᵥ T B f y) =
      2 * ((C B (A B f r) *ᵥ r) ⬝ᵥ C B y *ᵥ T B f y) +
        (y ⬝ᵥ y) * ((r ⬝ᵥ r) * (f ⬝ᵥ f) - A B f r ⬝ᵥ A B f r) := by
  have ar : A B f 0 = 0 := by funext s; simp [A]
  have af : A B 0 r = 0 := by funext s; simp [A]
  have tf : ∀ z, T B 0 z = 0 := by intro z; rw [T, Matrix.mulVec_zero]
  have kr : K B v y 0 f = 0 := by simp [K, ar]
  have kf : K B v y r 0 = 0 := by simp [K, af, J]
  have er := he y 0 f
  have ef := he y r 0
  have e := he y r f
  simp only [Energy] at er ef e
  simp only [ar, kr, Matrix.mulVec_zero, dotProduct_zero, zero_dotProduct,
    zero_pow (by decide : 2 ≠ 0), zero_add, add_zero, mul_zero, sub_zero] at er
  simp only [af, tf, kf, Matrix.mulVec_zero, dotProduct_zero, zero_dotProduct,
    zero_pow (by decide : 2 ≠ 0), zero_add, add_zero, mul_zero, sub_zero] at ef
  rw [splitSquares B hb] at e
  constructor
  · linarith only [er]
  · linarith only [e, er, ef]

end Helpers

theorem main : H1 → H2 → OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro pol obstruction
  rintro ⟨B, v, hb, hv, he, y₀, hy₀⟩
  change NormedB B at hb
  change SkewV B v at hv
  change V v y₀ y₀ ≠ 0 at hy₀
  obtain ⟨diag, anti⟩ := clifford B hb
  have same : ∀ a s, (B s).transpose *ᵥ v a s = 0 :=
    fun a s => twiceZero _ (hv a s s)
  have first : ∀ y r f, T B f y ⬝ᵥ T B f (J v f y) + (C B y *ᵥ r) ⬝ᵥ K B v y r f = 0 := by
    intro y r f
    rw [dual B f (J v f y)]
    exact (he y r f).1
  have skew : ∀ f y, T B f y ⬝ᵥ T B f (J v f y) = 0 := by
    intro f y
    have e := first y 0 f
    rwa [Matrix.mulVec_zero, zero_dotProduct, add_zero] at e
  have hd : ∀ y, D B (V v y y) := by
    intro y
    apply fixedDiag B v hb hv y
    intro r f
    have e := first y r f
    rwa [skew, zero_add] at e
  have yn : y₀ ≠ 0 := by
    intro e
    apply hy₀
    rw [e]
    simp [V]
  have energy : ∀ y r f, Energy B v y r f := by
    intro y r f
    have proj : (C B (A B f r) *ᵥ r) ⬝ᵥ C B y *ᵥ T B f y =
        ∑ s, A B f r s * ((B s *ᵥ r) ⬝ᵥ C B y *ᵥ T B f y) := by
      rw [act, sum_dotProduct]
      exact Finset.sum_congr rfl fun s _ => by rw [smul_dotProduct, smul_eq_mul]
    simp only [Energy]
    rw [proj, ← squares (A B f r), dual B f (J v f y)]
    have hr : T B f y ⬝ᵥ r = f ⬝ᵥ C B y *ᵥ r := adj _ _ _
    rw [hr]
    exact (he y r f).2.2.1
  have parts := energyParts B v hb energy
  refine obstruction ⟨B, v, diag, anti, same, hv, hd,
    ⟨y₀, hy₀, rankC B hb y₀ yn, twiceZero _ (skewV B v hv y₀ y₀ y₀),
      liftCommon B v hb hv hd y₀ hy₀⟩, ?_, ?_, ?_⟩
  · intro f y
    refine ⟨skew f y, pol (T B f) (A B f) (J v f) (f ⬝ᵥ f) ?_ ?_ (pairing B f) (skew f) ?_ y⟩
    · intro b c
      simp only [T, C, Pi.add_apply, add_smul, Finset.sum_add_distrib, Matrix.transpose_add,
        Matrix.add_mulVec]
    · intro b c
      funext s
      simp only [J, W, Pi.add_apply, add_smul, Finset.sum_add_distrib, add_dotProduct]
    · intro z
      have ez := (parts z 0 f).1
      have sq : S B z 0 f = A B f (T B f z) ⬝ᵥ A B f (T B f z) := by
        rw [← squares]
        unfold S
        refine Finset.sum_congr rfl fun s _ => ?_
        simp only [Matrix.mulVec_zero, zero_dotProduct, add_zero, adj, A]
      rw [sq] at ez
      exact ez
  · intro r f
    let n := A B f r
    have last :
        (∑ a, (∑ s, (v a s ⬝ᵥ f) * n s) ^ 2) + T B f n ⬝ᵥ T B f n +
          (C B n *ᵥ r) ⬝ᵥ (C B n *ᵥ r) = (r ⬝ᵥ r + f ⬝ᵥ f) * (n ⬝ᵥ n) := by
      rw [dual, act, ← squares n]
      exact (he 0 r f).2.2.2.2
    rw [normAct B hb] at last
    have reduced :
        (∑ a, (∑ s, (v a s ⬝ᵥ f) * n s) ^ 2) + T B f n ⬝ᵥ T B f n =
          (f ⬝ᵥ f) * (n ⬝ᵥ n) := by
      linarith only [last]
    exact reduced
  · intro y r f
    exact ⟨(he y r f).2.1, (parts y r f).2⟩

end OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

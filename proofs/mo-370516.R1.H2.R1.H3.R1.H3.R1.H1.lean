import OMAReductions.R_mo_370516_R1_H2_R1_H3_R1_H3_R1

-- Step mo-370516.R1.H2.R1.H3.R1.H3.R1.H1: hypothesis H1 of reduction mo-370516.R1.H2.R1.H3.R1.H3.R1
-- Credit: @CainMinami
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-370516.R1.H2.R1.H3.R1.H1.lean (via LTS Wiki)
-- Proof of Sydler's / Jessen's 4-term cocycle relation for Euclidean orthoschemes over the algebraic reals K
-- via oriented tetrahedron 3-cocycle (Radon's 5-point theorem in R^3), pseudoprism vanishing, and Jessen's 1968 dissection.

namespace OMA.P_mo_370516_R1_H2_R1_H3_R1_H3_R1_H1

open OMA.S_mo_370516
open scoped BigOperators

/-! ### Section 1: Algebraic reals and square roots -/

noncomputable def AlgReal : IntermediateField ℚ ℝ :=
  Subalgebra.IsAlgebraic.toIntermediateField (S := integralClosure ℚ ℝ)
    (fun _ h => (isAlgebraic_iff_isIntegral (K := ℚ)).mpr h)

lemma algReal_isIntegral (a : AlgReal) : IsIntegral ℚ a :=
  (IntermediateField.isIntegral_iff).mpr a.2

lemma sqrt_mem_algReal {x : AlgReal} (hx : 0 ≤ (x : ℝ)) : Real.sqrt (x : ℝ) ∈ AlgReal := by
  have h1 : IsIntegral AlgReal (Real.sqrt (x : ℝ)) := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C x, Polynomial.monic_X_pow_sub_C x (by norm_num), ?_⟩
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
    change (Real.sqrt (x : ℝ)) ^ 2 - (x : ℝ) = 0
    rw [Real.sq_sqrt hx, sub_self]
  have : Algebra.IsIntegral ℚ AlgReal := ⟨algReal_isIntegral⟩
  exact isIntegral_trans (Real.sqrt (x : ℝ)) h1

lemma sqrt_mem_algReal_of_mem {r : ℝ} (hr : r ∈ AlgReal) (h0 : 0 ≤ r) : Real.sqrt r ∈ AlgReal :=
  sqrt_mem_algReal (x := ⟨r, hr⟩) h0

lemma two_mem_algReal : (2 : ℝ) ∈ AlgReal := by
  simpa [one_add_one_eq_two] using AlgReal.add_mem AlgReal.one_mem AlgReal.one_mem

def ot (x y z : ℝ) : RTet :=
  ![![0, 0, 0], ![x, 0, 0], ![x, y, 0], ![x, y, z]]

def ok (t : RTet) : Prop :=
  (∀ i j, t i j ∈ AlgReal) ∧ tetDet t ≠ 0

def dj (A B : Set R3) : Prop :=
  Disjoint (interior A) (interior B)

def pw (L : List RTet) : Prop :=
  L.Pairwise fun a b => dj (tetSet a) (tetSet b)

def s (u w : R3) : R3 := fun j => u j + w j

def u1 (x : AlgReal) : Prop :=
  0 < (x : ℝ) ∧ (x : ℝ) < 1

noncomputable def oT (u v : AlgReal) : RTet :=
  let a := Real.sqrt ((1 - (u : ℝ)) / u)
  let b := Real.sqrt ((1 - (v : ℝ)) / v)
  ot a (a * b) b

def gd (Y : Type) [AddCommGroup Y] (f : RTet → Y) : Prop :=
  (∀ R b t, IsOrthogonal R → (∀ i j, R i j ∈ AlgReal) → (∀ i, b i ∈ AlgReal) → ok t →
    f (fun i => applyIso R b (t i)) = f t) ∧
  (∀ P Q, (∀ t ∈ P, ok t) → (∀ t ∈ Q, ok t) → pw P → pw Q →
    (⋃ t ∈ P, tetSet t) = (⋃ t ∈ Q, tetSet t) → (P.map f).sum = (Q.map f).sum) ∧
  (∀ A B C w, let t1 : RTet := ![A, B, C, s C w]; let t2 : RTet := ![A, B, s B w, s C w];
    let t3 : RTet := ![A, s A w, s B w, s C w]; ok t1 → ok t2 → ok t3 → f t1 + f t2 + f t3 = 0)

/-! ### Section 2: Standard simplex and interior barycentric coordinates -/

def stdOt : RTet := ot 1 1 1

def stdSet : Set R3 := { x | 0 ≤ x 2 ∧ x 2 ≤ x 1 ∧ x 1 ≤ x 0 ∧ x 0 ≤ 1 }
def stdOpen : Set R3 := { x | 0 < x 2 ∧ x 2 < x 1 ∧ x 1 < x 0 ∧ x 0 < 1 }

lemma tetSet_stdOt : tetSet stdOt = stdSet := by
  ext x
  constructor
  · intro hx
    have hconv : Convex ℝ stdSet := by
      intro a ha b hb s t hs ht hst
      rcases ha with ⟨ha1, ha2, ha3, ha4⟩
      rcases hb with ⟨hb1, hb2, hb3, hb4⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · change 0 ≤ s * a 2 + t * b 2; nlinarith
      · change s * a 2 + t * b 2 ≤ s * a 1 + t * b 1; nlinarith
      · change s * a 1 + t * b 1 ≤ s * a 0 + t * b 0; nlinarith
      · change s * a 0 + t * b 0 ≤ 1; nlinarith
    have hsub : Set.range stdOt ⊆ stdSet := by
      rintro y ⟨i, rfl⟩
      fin_cases i <;> simp [stdOt, ot, stdSet]
    exact convexHull_min hsub hconv hx
  · rintro ⟨h1, h2, h3, h4⟩
    rw [tetSet, convexHull_range_eq_exists_affineCombination]
    refine ⟨Finset.univ, ![1 - x 0, x 0 - x 1, x 1 - x 2, x 2], ?_, ?_, ?_⟩
    · intro i _; fin_cases i <;> simp <;> linarith
    · simp [Fin.sum_univ_four]
    · rw [Finset.affineCombination_eq_linear_combination _ _ _ (by simp [Fin.sum_univ_four])]
      ext j
      fin_cases j <;> simp [Fin.sum_univ_four, stdOt, ot]

lemma interior_stdSet : interior stdSet = stdOpen := by
  have hopen : IsOpen stdOpen := by
    have h0 : IsOpen { x : R3 | (0 : ℝ) < x 2 } := isOpen_lt continuous_const (continuous_apply 2)
    have h1 : IsOpen { x : R3 | x 2 < x 1 } := isOpen_lt (continuous_apply 2) (continuous_apply 1)
    have h2 : IsOpen { x : R3 | x 1 < x 0 } := isOpen_lt (continuous_apply 1) (continuous_apply 0)
    have h3 : IsOpen { x : R3 | x 0 < (1 : ℝ) } := isOpen_lt (continuous_apply 0) continuous_const
    exact h0.inter (h1.inter (h2.inter h3))
  have hsub : stdOpen ⊆ stdSet := fun x ⟨a, b, c, d⟩ => ⟨a.le, b.le, c.le, d.le⟩
  apply Set.Subset.antisymm _ (interior_maximal hsub hopen)
  intro x hx
  have hmem := interior_subset hx
  obtain ⟨ε, hε, hball0⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  have hball : Metric.ball x ε ⊆ stdSet := hball0.trans interior_subset
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_contra hle; push Not at hle
    have h0 : x 2 = 0 := le_antisymm hle hmem.1
    let y : R3 := ![x 0, x 1, -(ε / 2)]
    have hy : y ∈ Metric.ball x ε := by
      rw [Metric.mem_ball, dist_pi_lt_iff hε]
      intro i; fin_cases i
      · change dist (y 0) (x 0) < ε; simp [y, hε]
      · change dist (y 1) (x 1) < ε; simp [y, hε]
      · change dist (y 2) (x 2) < ε
        simp only [y, Real.dist_eq, h0, sub_zero, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons, abs_neg, abs_of_pos (half_pos hε)]; linarith
    have := (hball hy).1
    simp [y] at this; linarith
  · by_contra hle; push Not at hle
    have h0 : x 2 = x 1 := le_antisymm hmem.2.1 hle
    let y : R3 := ![x 0, x 1, x 1 + ε / 2]
    have hy : y ∈ Metric.ball x ε := by
      rw [Metric.mem_ball, dist_pi_lt_iff hε]
      intro i; fin_cases i
      · change dist (y 0) (x 0) < ε; simp [y, hε]
      · change dist (y 1) (x 1) < ε; simp [y, hε]
      · change dist (y 2) (x 2) < ε
        simp only [y, Real.dist_eq, h0, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
          add_sub_cancel_left, abs_of_pos (half_pos hε)]; linarith
    have := (hball hy).2.1
    simp [y] at this; linarith
  · by_contra hle; push Not at hle
    have h0 : x 1 = x 0 := le_antisymm hmem.2.2.1 hle
    let y : R3 := ![x 0, x 0 + ε / 2, x 2]
    have hy : y ∈ Metric.ball x ε := by
      rw [Metric.mem_ball, dist_pi_lt_iff hε]
      intro i; fin_cases i
      · change dist (y 0) (x 0) < ε; simp [y, hε]
      · change dist (y 1) (x 1) < ε
        rw [Real.dist_eq, h0]
        change |x 0 + ε / 2 - x 0| < ε
        rw [add_sub_cancel_left, abs_of_pos (half_pos hε)]; linarith
      · change dist (y 2) (x 2) < ε; simp [y, hε]
    have := (hball hy).2.2.1
    simp [y] at this; linarith
  · by_contra hle; push Not at hle
    have h0 : x 0 = 1 := le_antisymm hmem.2.2.2 hle
    let y : R3 := ![1 + ε / 2, x 1, x 2]
    have hy : y ∈ Metric.ball x ε := by
      rw [Metric.mem_ball, dist_pi_lt_iff hε]
      intro i; fin_cases i
      · change dist (y 0) (x 0) < ε
        simp only [y, Real.dist_eq, h0, Matrix.cons_val_zero,
          add_sub_cancel_left, abs_of_pos (half_pos hε)]; linarith
      · change dist (y 1) (x 1) < ε; simp [y, hε]
      · change dist (y 2) (x 2) < ε; simp [y, hε]
    have := (hball hy).2.2.2
    simp [y] at this; linarith

def tetStepMat (t : RTet) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => ![t 1 i - t 0 i, t 2 i - t 1 i, t 3 i - t 2 i] j

lemma det_tetStepMat (t : RTet) : (tetStepMat t).det = tetDet t := by
  unfold tetStepMat tetDet
  rw [Matrix.det_fin_three, Matrix.det_fin_three]
  simp [Matrix.of_apply]
  ring

noncomputable def tetAffEquiv (t : RTet) (ht : tetDet t ≠ 0) : R3 ≃ᵃ[ℝ] R3 :=
  let M := tetStepMat t
  have hdet : M.det ≠ 0 := by rw [det_tetStepMat]; exact ht
  let L : R3 ≃ₗ[ℝ] R3 := Matrix.toLin' M |>.equivOfDetNeZero (by simpa [LinearMap.det_toLin'] using hdet)
  L.toAffineEquiv.trans (AffineEquiv.constVAdd ℝ R3 (t 0))

lemma tetAffEquiv_apply (t : RTet) (ht : tetDet t ≠ 0) (x : R3) :
    tetAffEquiv t ht x = (tetStepMat t).mulVec x + t 0 := by
  ext i
  simp [tetAffEquiv, Matrix.toLin'_apply, add_comm]

lemma tetAffEquiv_stdOt (t : RTet) (ht : tetDet t ≠ 0) (i : Fin 4) :
    tetAffEquiv t ht (stdOt i) = t i := by
  rw [tetAffEquiv_apply]
  ext j
  fin_cases i <;>
    simp [stdOt, ot, tetStepMat]

lemma image_tetSet_affEquiv (e : R3 ≃ᵃ[ℝ] R3) (t : RTet) :
    e '' tetSet t = tetSet (fun i => e (t i)) := by
  unfold tetSet
  change e.toAffineMap '' convexHull ℝ (Set.range t) = _
  rw [AffineMap.image_convexHull (f := e.toAffineMap), ← Set.range_comp]
  rfl

lemma image_interior_affEquiv (e : R3 ≃ᵃ[ℝ] R3) (S : Set R3) :
    e '' interior S = interior (e '' S) := by
  let h : R3 ≃ₜ R3 := e.toContinuousAffineEquiv.toHomeomorph
  exact h.image_interior S

lemma tetAffEquiv_image_stdSet (t : RTet) (ht : tetDet t ≠ 0) :
    tetAffEquiv t ht '' stdSet = tetSet t := by
  rw [← tetSet_stdOt, image_tetSet_affEquiv]
  congr 1
  funext i
  exact tetAffEquiv_stdOt t ht i

lemma tetAffEquiv_image_stdOpen (t : RTet) (ht : tetDet t ≠ 0) :
    tetAffEquiv t ht '' stdOpen = interior (tetSet t) := by
  rw [← interior_stdSet, image_interior_affEquiv, tetAffEquiv_image_stdSet]

lemma interior_tetSet_exists_pos_bary {t : RTet} (ht : tetDet t ≠ 0) {x : R3}
    (hx : x ∈ interior (tetSet t)) :
    ∃ w : Fin 4 → ℝ, (∀ k, 0 < w k) ∧ (∑ k : Fin 4, w k = 1) ∧
      (∀ j : Fin 3, ∑ k : Fin 4, w k * t k j = x j) := by
  rw [← tetAffEquiv_image_stdOpen t ht] at hx
  rcases hx with ⟨y, hy, rfl⟩
  refine ⟨![1 - y 0, y 0 - y 1, y 1 - y 2, y 2], ?_, ?_, ?_⟩
  · intro k; fin_cases k <;> simp <;> linarith [hy.1, hy.2.1, hy.2.2.1, hy.2.2.2]
  · simp [Fin.sum_univ_four]
  · intro j
    rw [tetAffEquiv_apply]
    simp [Fin.sum_univ_four, tetStepMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring

/-! ### Section 3: Helper lemmas for matrices, tetDet, and signed tetrahedra -/

lemma isOrth_fin3 {R : Matrix (Fin 3) (Fin 3) ℝ}
    (h00 : R 0 0 * R 0 0 + R 1 0 * R 1 0 + R 2 0 * R 2 0 = 1)
    (h01 : R 0 0 * R 0 1 + R 1 0 * R 1 1 + R 2 0 * R 2 1 = 0)
    (h02 : R 0 0 * R 0 2 + R 1 0 * R 1 2 + R 2 0 * R 2 2 = 0)
    (h11 : R 0 1 * R 0 1 + R 1 1 * R 1 1 + R 2 1 * R 2 1 = 1)
    (h12 : R 0 1 * R 0 2 + R 1 1 * R 1 2 + R 2 1 * R 2 2 = 0)
    (h22 : R 0 2 * R 0 2 + R 1 2 * R 1 2 + R 2 2 * R 2 2 = 1) :
    IsOrthogonal R := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.transpose_apply, Matrix.one_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  · exact h00
  · exact h01
  · exact h02
  · show R 0 1 * R 0 0 + R 1 1 * R 1 0 + R 2 1 * R 2 0 = 0; rw [← h01]; ring
  · exact h11
  · exact h12
  · show R 0 2 * R 0 0 + R 1 2 * R 1 0 + R 2 2 * R 2 0 = 0; rw [← h02]; ring
  · show R 0 2 * R 0 1 + R 1 2 * R 1 1 + R 2 2 * R 2 1 = 0; rw [← h12]; ring
  · exact h22

lemma tetDet_mk (A B C D : R3) :
    tetDet ![A, B, C, D] =
      (B 0 - A 0) * (C 1 - A 1) * (D 2 - A 2) - (B 0 - A 0) * (C 2 - A 2) * (D 1 - A 1) -
      (B 1 - A 1) * (C 0 - A 0) * (D 2 - A 2) + (B 1 - A 1) * (C 2 - A 2) * (D 0 - A 0) +
      (B 2 - A 2) * (C 0 - A 0) * (D 1 - A 1) - (B 2 - A 2) * (C 1 - A 1) * (D 0 - A 0) := by
  unfold tetDet
  rw [Matrix.det_fin_three]
  simp [Matrix.of_apply]

lemma tetDet_ot (x y z : ℝ) : tetDet (ot x y z) = x * y * z := by
  unfold ot; rw [tetDet_mk]; simp

lemma tetDet_applyIso (R : Matrix (Fin 3) (Fin 3) ℝ) (b : R3) (t : RTet) :
    tetDet (fun i => applyIso R b (t i)) = R.det * tetDet t := by
  have hM : (Matrix.of fun i j : Fin 3 => applyIso R b (t i.succ) j - applyIso R b (t 0) j) =
      (Matrix.of fun i j : Fin 3 => t i.succ j - t 0 j) * R.transpose := by
    ext i j
    simp only [applyIso, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply]
    rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  unfold tetDet
  rw [hM, Matrix.det_mul, Matrix.det_transpose, mul_comm]

lemma tetDet_swap01 (A B C D : R3) : tetDet ![B, A, C, D] = -tetDet ![A, B, C, D] := by
  rw [tetDet_mk, tetDet_mk]; ring

lemma tetDet_swap12 (A B C D : R3) : tetDet ![A, C, B, D] = -tetDet ![A, B, C, D] := by
  rw [tetDet_mk, tetDet_mk]; ring

lemma tetDet_swap23 (A B C D : R3) : tetDet ![A, B, D, C] = -tetDet ![A, B, C, D] := by
  rw [tetDet_mk, tetDet_mk]; ring

lemma ot_mem_alg {x y z : ℝ} (hx : x ∈ AlgReal) (hy : y ∈ AlgReal) (hz : z ∈ AlgReal) :
    ∀ i j, ot x y z i j ∈ AlgReal := by
  intro i j; fin_cases i <;> fin_cases j <;> simp [ot, hx, hy, hz, AlgReal.zero_mem]

lemma tet4_mem_alg {A B C D : R3}
    (hA : ∀ j, A j ∈ AlgReal) (hB : ∀ j, B j ∈ AlgReal)
    (hC : ∀ j, C j ∈ AlgReal) (hD : ∀ j, D j ∈ AlgReal) :
    ∀ i j, (![A, B, C, D] : RTet) i j ∈ AlgReal := by
  intro i j; fin_cases i
  · exact hA j
  · exact hB j
  · exact hC j
  · exact hD j

lemma ok_oT {u v : AlgReal} (hu : u1 u) (hv : u1 v) : ok (oT u v) := by
  have ha0 : 0 < (1 - (u : ℝ)) / u := div_pos (by linarith [hu.2]) hu.1
  have hb0 : 0 < (1 - (v : ℝ)) / v := div_pos (by linarith [hv.2]) hv.1
  have haM : Real.sqrt ((1 - (u : ℝ)) / u) ∈ AlgReal :=
    sqrt_mem_algReal_of_mem (AlgReal.div_mem (AlgReal.sub_mem AlgReal.one_mem u.2) u.2) ha0.le
  have hbM : Real.sqrt ((1 - (v : ℝ)) / v) ∈ AlgReal :=
    sqrt_mem_algReal_of_mem (AlgReal.div_mem (AlgReal.sub_mem AlgReal.one_mem v.2) v.2) hb0.le
  refine ⟨ot_mem_alg haM (AlgReal.mul_mem haM hbM) hbM, ?_⟩
  unfold oT; rw [tetDet_ot]
  have h1 : 0 < Real.sqrt ((1 - (u : ℝ)) / u) := Real.sqrt_pos.mpr ha0
  have h2 : 0 < Real.sqrt ((1 - (v : ℝ)) / v) := Real.sqrt_pos.mpr hb0
  positivity

lemma f_eq_of_tetSet {Y : Type} [AddCommGroup Y] {f : RTet → Y} (hgd : gd Y f)
    {t1 t2 : RTet} (h1 : ok t1) (h2 : ok t2) (hset : tetSet t1 = tetSet t2) :
    f t1 = f t2 := by
  have hd := hgd.2.1 [t1] [t2] (by simpa using h1) (by simpa using h2) (by simp [pw]) (by simp [pw])
    (by simpa using hset)
  simpa using hd

lemma f_eq_of_range {Y : Type} [AddCommGroup Y] {f : RTet → Y} (hgd : gd Y f)
    {t1 t2 : RTet} (h1 : ok t1) (h2 : ok t2) (hr : Set.range t1 = Set.range t2) :
    f t1 = f t2 :=
  f_eq_of_tetSet hgd h1 h2 (by simp [tetSet, hr])

lemma S1_symm {Y : Type} [AddCommGroup Y] {f : RTet → Y} (hgd : gd Y f)
    {u v : AlgReal} (hu : u1 u) (hv : u1 v) :
    f (oT u v) = f (oT v u) := by
  let ca : ℝ := Real.sqrt ((1 - (u : ℝ)) / u)
  let cb : ℝ := Real.sqrt ((1 - (v : ℝ)) / v)
  have hca_alg : ca ∈ AlgReal :=
    sqrt_mem_algReal_of_mem (AlgReal.div_mem (AlgReal.sub_mem AlgReal.one_mem u.2) u.2)
      (div_nonneg (by linarith [hu.2]) hu.1.le)
  have hcb_alg : cb ∈ AlgReal :=
    sqrt_mem_algReal_of_mem (AlgReal.div_mem (AlgReal.sub_mem AlgReal.one_mem v.2) v.2)
      (div_nonneg (by linarith [hv.2]) hv.1.le)
  let R : Matrix (Fin 3) (Fin 3) ℝ := ![![0, 0, -1], ![0, -1, 0], ![-1, 0, 0]]
  let b : R3 := ![cb, ca * cb, ca]
  have hR_orth : IsOrthogonal R :=
    isOrth_fin3 (by simp [R]) (by simp [R]) (by simp [R]) (by simp [R]) (by simp [R]) (by simp [R])
  have hR_alg : ∀ i j, R i j ∈ AlgReal := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [R, AlgReal.zero_mem, AlgReal.neg_mem, AlgReal.one_mem]
  have hb_alg : ∀ i, b i ∈ AlgReal := by
    intro i; fin_cases i <;> simp [b, hca_alg, hcb_alg, AlgReal.mul_mem]
  have hok1 : ok (oT u v) := ok_oT hu hv
  have hok2 : ok (oT v u) := ok_oT hv hu
  rw [← hgd.1 R b (oT u v) hR_orth hR_alg hb_alg hok1]
  have hok_img : ok (fun i => applyIso R b (oT u v i)) := by
    refine ⟨fun i j => ?_, ?_⟩
    · simp only [applyIso]
      exact AlgReal.add_mem (AlgReal.sum_mem fun k _ => AlgReal.mul_mem (hR_alg j k) (hok1.1 i k)) (hb_alg j)
    · rw [tetDet_applyIso]
      have hdetR : R.det = 1 := by rw [Matrix.det_fin_three]; simp [R]
      rw [hdetR, one_mul]; exact hok1.2
  apply f_eq_of_range hgd hok_img hok2
  have hv0 : applyIso R b (oT u v 0) = oT v u 3 := by
    ext j; fin_cases j <;> simp [applyIso, R, b, oT, ot, ca, cb, Fin.sum_univ_three] <;> ring
  have hv1 : applyIso R b (oT u v 1) = oT v u 2 := by
    ext j; fin_cases j <;> simp [applyIso, R, b, oT, ot, ca, cb, Fin.sum_univ_three] <;> ring
  have hv2 : applyIso R b (oT u v 2) = oT v u 1 := by
    ext j; fin_cases j <;> simp [applyIso, R, b, oT, ot, ca, cb, Fin.sum_univ_three] <;> ring
  have hv3 : applyIso R b (oT u v 3) = oT v u 0 := by
    ext j; fin_cases j <;> simp [applyIso, R, b, oT, ot, ca, cb, Fin.sum_univ_three] <;> ring
  ext p; simp only [Set.mem_range]
  constructor
  · rintro ⟨i, rfl⟩; fin_cases i
    · exact ⟨3, hv0.symm⟩
    · exact ⟨2, hv1.symm⟩
    · exact ⟨1, hv2.symm⟩
    · exact ⟨0, hv3.symm⟩
  · rintro ⟨i, rfl⟩; fin_cases i
    · exact ⟨3, hv3⟩
    · exact ⟨2, hv2⟩
    · exact ⟨1, hv1⟩
    · exact ⟨0, hv0⟩

/-! ### Section 4: Oriented tetrahedron 3-cocycle S -/

noncomputable def signedTet {Y : Type} [AddCommGroup Y] (f : RTet → Y) (t : RTet) : Y :=
  if 0 < tetDet t then f t else if tetDet t < 0 then -f t else 0

noncomputable def S {Y : Type} [AddCommGroup Y] (f : RTet → Y) (A B C D : R3) : Y :=
  signedTet f ![A, B, C, D]

lemma signedTet_zero {Y : Type} [AddCommGroup Y] (f : RTet → Y) {t : RTet} (h : tetDet t = 0) :
    signedTet f t = 0 := by
  unfold signedTet; simp [h]

lemma S_zero {Y : Type} [AddCommGroup Y] (f : RTet → Y) {A B C D : R3}
    (h : tetDet ![A, B, C, D] = 0) : S f A B C D = 0 :=
  signedTet_zero f h

lemma signedTet_pos {Y : Type} [AddCommGroup Y] (f : RTet → Y) {t : RTet} (h : 0 < tetDet t) :
    signedTet f t = f t := by
  unfold signedTet; rw [if_pos h]

lemma signedTet_neg {Y : Type} [AddCommGroup Y] (f : RTet → Y) {t : RTet} (h : tetDet t < 0) :
    signedTet f t = -f t := by
  unfold signedTet; rw [if_neg (not_lt.mpr h.le), if_pos h]

lemma S_swap01 {Y : Type} [AddCommGroup Y] {f : RTet → Y} (hgd : gd Y f)
    {A B C D : R3} (hA : ∀ j, A j ∈ AlgReal) (hB : ∀ j, B j ∈ AlgReal)
    (hC : ∀ j, C j ∈ AlgReal) (hD : ∀ j, D j ∈ AlgReal) :
    S f B A C D = -S f A B C D := by
  unfold S
  have hd := tetDet_swap01 A B C D
  rcases lt_trichotomy (tetDet ![A, B, C, D]) 0 with hlt | heq | hgt
  · have hpos : 0 < tetDet ![B, A, C, D] := by linarith
    rw [signedTet_pos f hpos, signedTet_neg f hlt, neg_neg]
    apply f_eq_of_range hgd ⟨tet4_mem_alg hB hA hC hD, hpos.ne'⟩ ⟨tet4_mem_alg hA hB hC hD, hlt.ne⟩
    ext p; simp only [Set.mem_range]; constructor
    · rintro ⟨i, rfl⟩; fin_cases i
      · exact ⟨1, rfl⟩
      · exact ⟨0, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
    · rintro ⟨i, rfl⟩; fin_cases i
      · exact ⟨1, rfl⟩
      · exact ⟨0, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
  · rw [signedTet_zero f (by linarith), signedTet_zero f heq, neg_zero]
  · have hneg : tetDet ![B, A, C, D] < 0 := by linarith
    rw [signedTet_neg f hneg, signedTet_pos f hgt]
    congr 1
    apply f_eq_of_range hgd ⟨tet4_mem_alg hB hA hC hD, hneg.ne⟩ ⟨tet4_mem_alg hA hB hC hD, hgt.ne'⟩
    ext p; simp only [Set.mem_range]; constructor
    · rintro ⟨i, rfl⟩; fin_cases i
      · exact ⟨1, rfl⟩
      · exact ⟨0, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
    · rintro ⟨i, rfl⟩; fin_cases i
      · exact ⟨1, rfl⟩
      · exact ⟨0, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩

lemma S_swap12 {Y : Type} [AddCommGroup Y] {f : RTet → Y} (hgd : gd Y f)
    {A B C D : R3} (hA : ∀ j, A j ∈ AlgReal) (hB : ∀ j, B j ∈ AlgReal)
    (hC : ∀ j, C j ∈ AlgReal) (hD : ∀ j, D j ∈ AlgReal) :
    S f A C B D = -S f A B C D := by
  unfold S
  have hd := tetDet_swap12 A B C D
  rcases lt_trichotomy (tetDet ![A, B, C, D]) 0 with hlt | heq | hgt
  · have hpos : 0 < tetDet ![A, C, B, D] := by linarith
    rw [signedTet_pos f hpos, signedTet_neg f hlt, neg_neg]
    apply f_eq_of_range hgd ⟨tet4_mem_alg hA hC hB hD, hpos.ne'⟩ ⟨tet4_mem_alg hA hB hC hD, hlt.ne⟩
    ext p; simp only [Set.mem_range]; constructor
    · rintro ⟨i, rfl⟩; fin_cases i
      · exact ⟨0, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨3, rfl⟩
    · rintro ⟨i, rfl⟩; fin_cases i
      · exact ⟨0, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨3, rfl⟩
  · rw [signedTet_zero f (by linarith), signedTet_zero f heq, neg_zero]
  · have hneg : tetDet ![A, C, B, D] < 0 := by linarith
    rw [signedTet_neg f hneg, signedTet_pos f hgt]
    congr 1
    apply f_eq_of_range hgd ⟨tet4_mem_alg hA hC hB hD, hneg.ne⟩ ⟨tet4_mem_alg hA hB hC hD, hgt.ne'⟩
    ext p; simp only [Set.mem_range]; constructor
    · rintro ⟨i, rfl⟩; fin_cases i
      · exact ⟨0, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨3, rfl⟩
    · rintro ⟨i, rfl⟩; fin_cases i
      · exact ⟨0, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨3, rfl⟩

lemma S_swap23 {Y : Type} [AddCommGroup Y] {f : RTet → Y} (hgd : gd Y f)
    {A B C D : R3} (hA : ∀ j, A j ∈ AlgReal) (hB : ∀ j, B j ∈ AlgReal)
    (hC : ∀ j, C j ∈ AlgReal) (hD : ∀ j, D j ∈ AlgReal) :
    S f A B D C = -S f A B C D := by
  unfold S
  have hd := tetDet_swap23 A B C D
  rcases lt_trichotomy (tetDet ![A, B, C, D]) 0 with hlt | heq | hgt
  · have hpos : 0 < tetDet ![A, B, D, C] := by linarith
    rw [signedTet_pos f hpos, signedTet_neg f hlt, neg_neg]
    apply f_eq_of_range hgd ⟨tet4_mem_alg hA hB hD hC, hpos.ne'⟩ ⟨tet4_mem_alg hA hB hC hD, hlt.ne⟩
    ext p; simp only [Set.mem_range]; constructor
    · rintro ⟨i, rfl⟩; fin_cases i
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨2, rfl⟩
    · rintro ⟨i, rfl⟩; fin_cases i
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨2, rfl⟩
  · rw [signedTet_zero f (by linarith), signedTet_zero f heq, neg_zero]
  · have hneg : tetDet ![A, B, D, C] < 0 := by linarith
    rw [signedTet_neg f hneg, signedTet_pos f hgt]
    congr 1
    apply f_eq_of_range hgd ⟨tet4_mem_alg hA hB hD hC, hneg.ne⟩ ⟨tet4_mem_alg hA hB hC hD, hgt.ne'⟩
    ext p; simp only [Set.mem_range]; constructor
    · rintro ⟨i, rfl⟩; fin_cases i
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨2, rfl⟩
    · rintro ⟨i, rfl⟩; fin_cases i
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨2, rfl⟩

lemma signedTet_iso_pos {Y : Type} [AddCommGroup Y] {f : RTet → Y} (hgd : gd Y f)
    {R : Matrix (Fin 3) (Fin 3) ℝ} {b : R3}
    (hR : IsOrthogonal R) (hRdet : R.det = 1)
    (hRa : ∀ i j, R i j ∈ AlgReal) (hba : ∀ i, b i ∈ AlgReal)
    {t : RTet} (ht : ∀ i j, t i j ∈ AlgReal) :
    signedTet f (fun i => applyIso R b (t i)) = signedTet f t := by
  have hd : tetDet (fun i => applyIso R b (t i)) = tetDet t := by
    rw [tetDet_applyIso, hRdet, one_mul]
  rcases lt_trichotomy (tetDet t) 0 with hlt | heq | hgt
  · rw [signedTet_neg f (by linarith), signedTet_neg f hlt]
    congr 1; exact hgd.1 R b t hR hRa hba ⟨ht, hlt.ne⟩
  · rw [signedTet_zero f (by linarith), signedTet_zero f heq]
  · rw [signedTet_pos f (by linarith), signedTet_pos f hgt]
    exact hgd.1 R b t hR hRa hba ⟨ht, hgt.ne'⟩

lemma signedTet_iso_neg {Y : Type} [AddCommGroup Y] {f : RTet → Y} (hgd : gd Y f)
    {R : Matrix (Fin 3) (Fin 3) ℝ} {b : R3}
    (hR : IsOrthogonal R) (hRdet : R.det = -1)
    (hRa : ∀ i j, R i j ∈ AlgReal) (hba : ∀ i, b i ∈ AlgReal)
    {t : RTet} (ht : ∀ i j, t i j ∈ AlgReal) :
    signedTet f (fun i => applyIso R b (t i)) = -signedTet f t := by
  have hd : tetDet (fun i => applyIso R b (t i)) = -tetDet t := by
    rw [tetDet_applyIso, hRdet]; ring
  rcases lt_trichotomy (tetDet t) 0 with hlt | heq | hgt
  · rw [signedTet_pos f (by linarith), signedTet_neg f hlt, neg_neg]
    exact hgd.1 R b t hR hRa hba ⟨ht, hlt.ne⟩
  · rw [signedTet_zero f (by linarith), signedTet_zero f heq, neg_zero]
  · rw [signedTet_neg f (by linarith), signedTet_pos f hgt]
    congr 1; exact hgd.1 R b t hR hRa hba ⟨ht, hgt.ne'⟩

lemma S_prism {Y : Type} [AddCommGroup Y] {f : RTet → Y} (hgd : gd Y f)
    {A B C w : R3} (hA : ∀ j, A j ∈ AlgReal) (hB : ∀ j, B j ∈ AlgReal)
    (hC : ∀ j, C j ∈ AlgReal) (hw : ∀ j, w j ∈ AlgReal) :
    S f A B C (s C w) - S f A B (s B w) (s C w) + S f A (s A w) (s B w) (s C w) = 0 := by
  let t1 : RTet := ![A, B, C, s C w]
  let t2 : RTet := ![A, B, s B w, s C w]
  let t3 : RTet := ![A, s A w, s B w, s C w]
  have hd2 : tetDet t2 = -tetDet t1 := by
    dsimp only [t1, t2]; rw [tetDet_mk, tetDet_mk]; simp [s]; ring
  have hd3 : tetDet t3 = tetDet t1 := by
    dsimp only [t1, t3]; rw [tetDet_mk, tetDet_mk]; simp [s]; ring
  have hsA : ∀ j, s A w j ∈ AlgReal := fun j => AlgReal.add_mem (hA j) (hw j)
  have hsB : ∀ j, s B w j ∈ AlgReal := fun j => AlgReal.add_mem (hB j) (hw j)
  have hsC : ∀ j, s C w j ∈ AlgReal := fun j => AlgReal.add_mem (hC j) (hw j)
  change signedTet f t1 - signedTet f t2 + signedTet f t3 = 0
  rcases lt_trichotomy (tetDet t1) 0 with hlt | heq | hgt
  · have hok1 : ok t1 := ⟨tet4_mem_alg hA hB hC hsC, hlt.ne⟩
    have hok2 : ok t2 := ⟨tet4_mem_alg hA hB hsB hsC, by linarith⟩
    have hok3 : ok t3 := ⟨tet4_mem_alg hA hsA hsB hsC, by linarith⟩
    rw [signedTet_neg f hlt, signedTet_pos f (by linarith), signedTet_neg f (by linarith)]
    have hpr := hgd.2.2 A B C w hok1 hok2 hok3
    calc -f t1 - f t2 + -f t3 = -(f t1 + f t2 + f t3) := by abel
      _ = 0 := by rw [hpr, neg_zero]
  · rw [signedTet_zero f heq, signedTet_zero f (by linarith), signedTet_zero f (by linarith)]
    simp
  · have hok1 : ok t1 := ⟨tet4_mem_alg hA hB hC hsC, hgt.ne'⟩
    have hok2 : ok t2 := ⟨tet4_mem_alg hA hB hsB hsC, by linarith⟩
    have hok3 : ok t3 := ⟨tet4_mem_alg hA hsA hsB hsC, by linarith⟩
    rw [signedTet_pos f hgt, signedTet_neg f (by linarith), signedTet_pos f (by linarith)]
    have hpr := hgd.2.2 A B C w hok1 hok2 hok3
    calc f t1 - -f t2 + f t3 = f t1 + f t2 + f t3 := by abel
      _ = 0 := hpr

/-! ### Section 5: Radon's 5-point cocycle identity -/

private lemma aff_indep_fin5 (P : Fin 5 → R3) (i : Fin 5)
    (hdet : tetDet (fun k : Fin 4 => P (i.succAbove k)) ≠ 0)
    (c : Fin 5 → ℝ) (hci : c i = 0)
    (hsum : ∑ k : Fin 5, c k = 0)
    (hlin : ∀ j : Fin 3, ∑ k : Fin 5, c k * P k j = 0) :
    ∀ k : Fin 5, c k = 0 := by
  let t : RTet := fun k => P (i.succAbove k)
  let d : Fin 4 → ℝ := fun m => c (i.succAbove m)
  have hd_sum : ∑ m : Fin 4, d m = 0 := by
    have h := Fin.sum_univ_succAbove c i
    rw [hci, zero_add] at h
    exact h.symm.trans hsum
  have hd_lin : ∀ j : Fin 3, ∑ m : Fin 4, d m * t m j = 0 := by
    intro j
    have h := Fin.sum_univ_succAbove (fun k => c k * P k j) i
    rw [hci, zero_mul, zero_add] at h
    exact h.symm.trans (hlin j)
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun a b => t a.succ b - t 0 b
  let v : Fin 3 → ℝ := ![d 1, d 2, d 3]
  have hv : M.transpose.mulVec v = 0 := by
    ext j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, M, v, Matrix.of_apply,
      Fin.sum_univ_three, Pi.zero_apply]
    have h1 := hd_sum
    have h2 := hd_lin j
    simp only [Fin.sum_univ_four] at h1 h2
    have h0 : d 0 = -(d 1 + d 2 + d 3) := by linarith
    rw [h0] at h2
    change (t 1 j - t 0 j) * d 1 + (t 2 j - t 0 j) * d 2 + (t 3 j - t 0 j) * d 3 = 0
    linarith
  have hmul : (M.transpose.adjugate * M.transpose).mulVec v = 0 := by
    rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
  rw [Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at hmul
  have hdetM : M.transpose.det ≠ 0 := by
    rw [Matrix.det_transpose]; exact hdet
  have hv0 : ∀ a : Fin 3, v a = 0 := by
    intro a
    have ha := congr_fun hmul a
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at ha
    exact (mul_eq_zero.mp ha).resolve_left hdetM
  have hd1 : d 1 = 0 := hv0 0
  have hd2 : d 2 = 0 := hv0 1
  have hd3 : d 3 = 0 := hv0 2
  have hd0 : d 0 = 0 := by
    simp only [Fin.sum_univ_four, hd1, hd2, hd3, add_zero] at hd_sum
    exact hd_sum
  have hd_all : ∀ m : Fin 4, d m = 0 := by
    intro m; fin_cases m <;> assumption
  intro k
  by_cases hki : k = i
  · rw [hki, hci]
  · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hki
    exact hd_all m

lemma S_cocycle {Y : Type} [AddCommGroup Y] {f : RTet → Y} (hgd : gd Y f)
    (P : Fin 5 → R3) (hP : ∀ i j, P i j ∈ AlgReal) :
    S f (P 1) (P 2) (P 3) (P 4) - S f (P 0) (P 2) (P 3) (P 4) +
    S f (P 0) (P 1) (P 3) (P 4) - S f (P 0) (P 1) (P 2) (P 4) +
    S f (P 0) (P 1) (P 2) (P 3) = 0 := by
  let face : Fin 5 → RTet := fun i k => P (i.succAbove k)
  let lam : Fin 5 → ℝ := fun i => (-1 : ℝ) ^ (i : ℕ) * tetDet (face i)
  have hface0 : face 0 = ![P 1, P 2, P 3, P 4] := by funext k; fin_cases k <;> rfl
  have hface1 : face 1 = ![P 0, P 2, P 3, P 4] := by funext k; fin_cases k <;> rfl
  have hface2 : face 2 = ![P 0, P 1, P 3, P 4] := by funext k; fin_cases k <;> rfl
  have hface3 : face 3 = ![P 0, P 1, P 2, P 4] := by funext k; fin_cases k <;> rfl
  have hface4 : face 4 = ![P 0, P 1, P 2, P 3] := by funext k; fin_cases k <;> rfl
  have hsum_lam : ∑ i : Fin 5, lam i = 0 := by
    rw [Fin.sum_univ_five]
    dsimp only [lam]
    rw [hface0, hface1, hface2, hface3, hface4, tetDet_mk, tetDet_mk, tetDet_mk, tetDet_mk, tetDet_mk]
    have hv0 : ((0 : Fin 5) : ℕ) = 0 := rfl
    have hv1 : ((1 : Fin 5) : ℕ) = 1 := rfl
    have hv2 : ((2 : Fin 5) : ℕ) = 2 := rfl
    have hv3 : ((3 : Fin 5) : ℕ) = 3 := rfl
    have hv4 : ((4 : Fin 5) : ℕ) = 4 := rfl
    rw [hv0, hv1, hv2, hv3, hv4]
    ring
  have hsum_lam_P : ∀ j : Fin 3, ∑ i : Fin 5, lam i * P i j = 0 := by
    intro j
    rw [Fin.sum_univ_five]
    dsimp only [lam]
    rw [hface0, hface1, hface2, hface3, hface4, tetDet_mk, tetDet_mk, tetDet_mk, tetDet_mk, tetDet_mk]
    have hv0 : ((0 : Fin 5) : ℕ) = 0 := rfl
    have hv1 : ((1 : Fin 5) : ℕ) = 1 := rfl
    have hv2 : ((2 : Fin 5) : ℕ) = 2 := rfl
    have hv3 : ((3 : Fin 5) : ℕ) = 3 := rfl
    have hv4 : ((4 : Fin 5) : ℕ) = 4 := rfl
    rw [hv0, hv1, hv2, hv3, hv4]
    have hj : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
    rcases hj with rfl | rfl | rfl <;> ring
  by_cases hall : ∀ i : Fin 5, lam i = 0
  · have hdet0 : ∀ i : Fin 5, tetDet (face i) = 0 := by
      intro i
      have hi := hall i
      dsimp only [lam] at hi
      have hpow : ((-1 : ℝ) ^ (i : ℕ)) ≠ 0 := pow_ne_zero _ (by norm_num)
      exact (mul_eq_zero.mp hi).resolve_left hpow
    have h0 := hdet0 0; rw [hface0] at h0
    have h1 := hdet0 1; rw [hface1] at h1
    have h2 := hdet0 2; rw [hface2] at h2
    have h3 := hdet0 3; rw [hface3] at h3
    have h4 := hdet0 4; rw [hface4] at h4
    rw [S_zero f h0, S_zero f h1, S_zero f h2, S_zero f h3, S_zero f h4]
    simp
  · push Not at hall
    let Ipos : Finset (Fin 5) := Finset.univ.filter fun i => 0 < lam i
    let Ineg : Finset (Fin 5) := Finset.univ.filter fun i => lam i < 0
    have hIpos_ne : Ipos.Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hle : ∀ i : Fin 5, lam i ≤ 0 := by
        intro i; by_contra hgt; push Not at hgt
        have : i ∈ Ipos := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩
        simp [hne] at this
      rcases hall with ⟨k, hk⟩
      have hkl : lam k < 0 := lt_of_le_of_ne (hle k) hk
      have hgt : 0 < ∑ i : Fin 5, (-lam i) :=
        Finset.sum_pos' (fun i _ => neg_nonneg.mpr (hle i)) ⟨k, Finset.mem_univ _, neg_pos.mpr hkl⟩
      rw [Finset.sum_neg_distrib] at hgt
      linarith [hsum_lam]
    have hIneg_ne : Ineg.Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hge : ∀ i : Fin 5, 0 ≤ lam i := by
        intro i; by_contra hlt; push Not at hlt
        have : i ∈ Ineg := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
        simp [hne] at this
      rcases hall with ⟨k, hk⟩
      have hkg : 0 < lam k := lt_of_le_of_ne (hge k) hk.symm
      have hgt : 0 < ∑ i : Fin 5, lam i :=
        Finset.sum_pos' (fun i _ => hge i) ⟨k, Finset.mem_univ _, hkg⟩
      linarith [hsum_lam]
    have hunion : ∀ (Idx : Finset (Fin 5)) (sgn : ℝ),
        Idx.Nonempty → (∀ i, i ∈ Idx ↔ 0 < sgn * lam i) →
        (⋃ t ∈ Idx.toList.map face, tetSet t) = convexHull ℝ (Set.range P) := by
      intro Idx sgn hne hiff
      apply Set.Subset.antisymm
      · refine Set.iUnion₂_subset fun t ht => ?_
        rcases List.mem_map.mp ht with ⟨i, _, rfl⟩
        apply convexHull_mono
        rintro y ⟨k, rfl⟩
        exact ⟨i.succAbove k, rfl⟩
      · intro x hx
        rw [convexHull_range_eq_exists_affineCombination] at hx
        rcases hx with ⟨s0, w, hw_nonneg, hw_sum, hcomb⟩
        let w0 : Fin 5 → ℝ := fun i => if i ∈ s0 then w i else 0
        have hw0_nonneg : ∀ i, 0 ≤ w0 i := fun i => by
          dsimp only [w0]; split_ifs with hi
          · exact hw_nonneg i hi
          · exact le_rfl
        have hw0_sum : ∑ i : Fin 5, w0 i = 1 := by
          rw [← hw_sum]
          simp only [w0, Finset.sum_ite_mem, Finset.univ_inter]
        have hw0_lin : ∀ j : Fin 3, ∑ i : Fin 5, w0 i * P i j = x j := by
          intro j
          rw [← hcomb, Finset.affineCombination_eq_linear_combination _ _ _ hw_sum]
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          trans ∑ i : Fin 5, if i ∈ s0 then w i * P i j else 0
          · refine Finset.sum_congr rfl fun i _ => ?_
            dsimp only [w0]; split_ifs <;> simp
          · simp [Finset.sum_ite_mem]
        obtain ⟨i0, hi0_mem, hi0_min⟩ :=
          Finset.exists_min_image Idx (fun i => w0 i / (sgn * lam i)) hne
        have hi0_pos : 0 < sgn * lam i0 := (hiff i0).mp hi0_mem
        let t : ℝ := w0 i0 / (sgn * lam i0)
        have ht_nonneg : 0 ≤ t := div_nonneg (hw0_nonneg i0) hi0_pos.le
        let w' : Fin 5 → ℝ := fun i => w0 i - t * (sgn * lam i)
        have hw'_i0 : w' i0 = 0 := by
          dsimp only [w', t]
          rw [div_mul_cancel₀ _ hi0_pos.ne', sub_self]
        have hw'_nonneg : ∀ i : Fin 5, 0 ≤ w' i := by
          intro i
          dsimp only [w']
          by_cases hi : 0 < sgn * lam i
          · have hmin : t ≤ w0 i / (sgn * lam i) := hi0_min i ((hiff i).mpr hi)
            have hmul := mul_le_mul_of_nonneg_right hmin hi.le
            rw [div_mul_cancel₀ _ hi.ne'] at hmul
            linarith
          · push Not at hi
            have : t * (sgn * lam i) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht_nonneg hi
            linarith [hw0_nonneg i]
        have hw'_sum : ∑ i : Fin 5, w' i = 1 := by
          simp only [w', Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_lam, mul_zero, sub_zero]
          exact hw0_sum
        have hw'_lin : ∀ j : Fin 3, ∑ i : Fin 5, w' i * P i j = x j := by
          intro j
          have h1 : (∑ i : Fin 5, w' i * P i j) =
              (∑ i : Fin 5, w0 i * P i j) - (t * sgn) * (∑ i : Fin 5, lam i * P i j) := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            dsimp only [w']; ring
          rw [h1, hsum_lam_P j, mul_zero, sub_zero, hw0_lin j]
        let w'' : Fin 4 → ℝ := fun m => w' (i0.succAbove m)
        have hw''_sum : ∑ m : Fin 4, w'' m = 1 := by
          have h := Fin.sum_univ_succAbove w' i0
          rw [hw'_i0, zero_add] at h
          exact h.symm.trans hw'_sum
        have hx_in : x ∈ tetSet (face i0) := by
          rw [tetSet, convexHull_range_eq_exists_affineCombination]
          refine ⟨Finset.univ, w'', fun m _ => hw'_nonneg (i0.succAbove m), hw''_sum, ?_⟩
          rw [Finset.affineCombination_eq_linear_combination _ _ _ hw''_sum]
          ext j
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          have h := Fin.sum_univ_succAbove (fun k => w' k * P k j) i0
          rw [hw'_i0, zero_mul, zero_add] at h
          exact h.symm.trans (hw'_lin j)
        exact Set.mem_iUnion₂.mpr ⟨face i0, List.mem_map.mpr ⟨i0, Finset.mem_toList.mpr hi0_mem, rfl⟩, hx_in⟩
    have hpw : ∀ (Idx : Finset (Fin 5)) (sgn : ℝ),
        (∀ i ∈ Idx, 0 < sgn * lam i) → pw (Idx.toList.map face) := by
      intro Idx sgn hsgn
      unfold pw
      rw [List.pairwise_map]
      have hnd : Idx.toList.Pairwise (· ≠ ·) := Idx.nodup_toList
      have hmem : Idx.toList.Pairwise (fun a b => a ∈ Idx ∧ b ∈ Idx ∧ a ≠ b) := by
        refine List.Pairwise.imp_of_mem ?_ hnd
        intro a b ha hb hab
        exact ⟨Finset.mem_toList.mp ha, Finset.mem_toList.mp hb, hab⟩
      refine hmem.imp fun {i j} ⟨hi, hj, hij⟩ => ?_
      have hli : 0 < sgn * lam i := hsgn i hi
      have hlj : 0 < sgn * lam j := hsgn j hj
      have hdet_i : tetDet (face i) ≠ 0 := by
        intro hz
        have : sgn * lam i = 0 := by simp [lam, hz]
        linarith
      have hdet_j : tetDet (face j) ≠ 0 := by
        intro hz
        have : sgn * lam j = 0 := by simp [lam, hz]
        linarith
      rw [dj, Set.disjoint_left]
      intro x hxi hxj
      obtain ⟨w1, hw1_pos, hw1_sum, hw1_lin⟩ := interior_tetSet_exists_pos_bary hdet_i hxi
      obtain ⟨w2, hw2_pos, hw2_sum, hw2_lin⟩ := interior_tetSet_exists_pos_bary hdet_j hxj
      classical
      let α' : Fin 5 → ℝ := fun k => if hk : k = i then 0 else w1 (Classical.choose (Fin.exists_succAbove_eq hk))
      let β' : Fin 5 → ℝ := fun k => if hk : k = j then 0 else w2 (Classical.choose (Fin.exists_succAbove_eq hk))
      have hα_i : α' i = 0 := by simp [α']
      have hα_succ : ∀ m : Fin 4, α' (i.succAbove m) = w1 m := by
        intro m
        have hne : i.succAbove m ≠ i := Fin.succAbove_ne i m
        simp only [α', dif_neg hne]
        congr 1
        exact i.succAbove_right_injective (Classical.choose_spec (Fin.exists_succAbove_eq hne))
      have hβ_j : β' j = 0 := by simp [β']
      have hβ_succ : ∀ m : Fin 4, β' (j.succAbove m) = w2 m := by
        intro m
        have hne : j.succAbove m ≠ j := Fin.succAbove_ne j m
        simp only [β', dif_neg hne]
        congr 1
        exact j.succAbove_right_injective (Classical.choose_spec (Fin.exists_succAbove_eq hne))
      have hα_sum : ∑ k : Fin 5, α' k = 1 := by
        rw [Fin.sum_univ_succAbove α' i, hα_i, zero_add]
        simpa [hα_succ] using hw1_sum
      have hβ_sum : ∑ k : Fin 5, β' k = 1 := by
        rw [Fin.sum_univ_succAbove β' j, hβ_j, zero_add]
        simpa [hβ_succ] using hw2_sum
      have hα_lin : ∀ r : Fin 3, ∑ k : Fin 5, α' k * P k r = x r := by
        intro r
        rw [Fin.sum_univ_succAbove (fun k => α' k * P k r) i, hα_i, zero_mul, zero_add]
        simpa [hα_succ, face] using hw1_lin r
      have hβ_lin : ∀ r : Fin 3, ∑ k : Fin 5, β' k * P k r = x r := by
        intro r
        rw [Fin.sum_univ_succAbove (fun k => β' k * P k r) j, hβ_j, zero_mul, zero_add]
        simpa [hβ_succ, face] using hw2_lin r
      let δ : Fin 5 → ℝ := fun k => α' k - β' k
      have hδ_sum : ∑ k : Fin 5, δ k = 0 := by
        simp [δ, Finset.sum_sub_distrib, hα_sum, hβ_sum]
      have hδ_lin : ∀ r : Fin 3, ∑ k : Fin 5, δ k * P k r = 0 := by
        intro r
        simp only [δ, sub_mul, Finset.sum_sub_distrib, hα_lin r, hβ_lin r, sub_self]
      have hδ_i_neg : δ i < 0 := by
        obtain ⟨m, hm⟩ := Fin.exists_succAbove_eq hij
        dsimp only [δ]; rw [hα_i, ← hm, hβ_succ]
        linarith [hw2_pos m]
      have hδ_j_pos : 0 < δ j := by
        obtain ⟨m, hm⟩ := Fin.exists_succAbove_eq hij.symm
        dsimp only [δ]; rw [hβ_j, ← hm, hα_succ]
        linarith [hw1_pos m]
      let c : Fin 5 → ℝ := fun k => lam i * δ k - δ i * lam k
      have hc_i : c i = 0 := by dsimp only [c]; ring
      have hc_sum : ∑ k : Fin 5, c k = 0 := by
        simp only [c, Finset.sum_sub_distrib, ← Finset.mul_sum, hδ_sum, hsum_lam, mul_zero, sub_self]
      have hc_lin : ∀ r : Fin 3, ∑ k : Fin 5, c k * P k r = 0 := by
        intro r
        have : (∑ k : Fin 5, c k * P k r) =
            lam i * (∑ k : Fin 5, δ k * P k r) - δ i * (∑ k : Fin 5, lam k * P k r) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_; dsimp only [c]; ring
        rw [this, hδ_lin r, hsum_lam_P r, mul_zero, mul_zero, sub_self]
      have hcj : c j = 0 := aff_indep_fin5 P i hdet_i c hc_i hc_sum hc_lin j
      have heq : (sgn * lam i) * δ j = δ i * (sgn * lam j) := by
        dsimp only [c] at hcj
        linear_combination sgn * hcj
      have hpos : 0 < (sgn * lam i) * δ j := mul_pos hli hδ_j_pos
      have hneg : δ i * (sgn * lam j) < 0 := mul_neg_of_neg_of_pos hδ_i_neg hlj
      linarith
    have hok_pos : ∀ t ∈ Ipos.toList.map face, ok t := by
      intro t ht
      rcases List.mem_map.mp ht with ⟨i, hi, rfl⟩
      have hli : 0 < lam i := (Finset.mem_filter.mp (Finset.mem_toList.mp hi)).2
      refine ⟨fun k j => hP (i.succAbove k) j, ?_⟩
      intro hz; simp [lam, hz] at hli
    have hok_neg : ∀ t ∈ Ineg.toList.map face, ok t := by
      intro t ht
      rcases List.mem_map.mp ht with ⟨i, hi, rfl⟩
      have hli : lam i < 0 := (Finset.mem_filter.mp (Finset.mem_toList.mp hi)).2
      refine ⟨fun k j => hP (i.succAbove k) j, ?_⟩
      intro hz; simp [lam, hz] at hli
    have hUpos := hunion Ipos 1 hIpos_ne (fun i => by simp [Ipos])
    have hUneg := hunion Ineg (-1) hIneg_ne (fun i => by simp [Ineg])
    have hpw_pos := hpw Ipos 1 (fun i hi => by simpa using (Finset.mem_filter.mp hi).2)
    have hpw_neg := hpw Ineg (-1) (fun i hi => by
      have := (Finset.mem_filter.mp hi).2; linarith)
    have hdis := hgd.2.1 (Ipos.toList.map face) (Ineg.toList.map face)
      hok_pos hok_neg hpw_pos hpw_neg (hUpos.trans hUneg.symm)
    have hsum_list : ∀ Idx : Finset (Fin 5), ((Idx.toList.map face).map f).sum = ∑ i ∈ Idx, f (face i) := by
      intro Idx
      rw [List.map_map]
      simpa [Function.comp] using Finset.sum_toList Idx (fun i => f (face i))
    rw [hsum_list Ipos, hsum_list Ineg] at hdis
    let term : Fin 5 → Y := fun i =>
      if 0 < lam i then f (face i) else if lam i < 0 then -f (face i) else 0
    have hterm_eq : ∀ i : Fin 5,
        (if Even (i : ℕ) then signedTet f (face i) else -signedTet f (face i)) = term i := by
      intro i
      by_cases he : Even (i : ℕ)
      · have hlam : lam i = tetDet (face i) := by dsimp only [lam]; rw [he.neg_one_pow, one_mul]
        rw [if_pos he]; dsimp only [term]; rw [hlam]; rfl
      · have ho : Odd (i : ℕ) := Nat.not_even_iff_odd.mp he
        have hlam : lam i = -tetDet (face i) := by dsimp only [lam]; rw [ho.neg_one_pow]; ring
        rw [if_neg he]; dsimp only [term]; rw [hlam]
        rcases lt_trichotomy (tetDet (face i)) 0 with hlt | heq | hgt
        · rw [signedTet_neg f hlt, neg_neg, if_pos (by linarith)]
        · rw [signedTet_zero f heq, neg_zero, if_neg (by linarith), if_neg (by linarith)]
        · rw [signedTet_pos f hgt, if_neg (by linarith), if_pos (by linarith)]
    have hsum_term : ∑ i : Fin 5, term i = (∑ i ∈ Ipos, f (face i)) - (∑ i ∈ Ineg, f (face i)) := by
      have h1 : ∑ i : Fin 5, term i =
          (∑ i : Fin 5, if 0 < lam i then f (face i) else 0) +
          (∑ i : Fin 5, if lam i < 0 then -f (face i) else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [term]
        split_ifs with h1 h2
        · linarith
        · simp
        · simp
        · simp
      rw [h1, Finset.sum_ite, Finset.sum_ite, Finset.sum_const_zero, Finset.sum_const_zero,
        add_zero, add_zero, Finset.sum_neg_distrib, sub_eq_add_neg]
    have htotal : ∑ i : Fin 5, term i = 0 := by
      rw [hsum_term, hdis, sub_self]
    rw [Fin.sum_univ_five] at htotal
    have e0 := hterm_eq 0; have e1 := hterm_eq 1; have e2 := hterm_eq 2
    have e3 := hterm_eq 3; have e4 := hterm_eq 4
    have h0e : Even ((0 : Fin 5) : ℕ) := by decide
    have h1o : ¬ Even ((1 : Fin 5) : ℕ) := by decide
    have h2e : Even ((2 : Fin 5) : ℕ) := by decide
    have h3o : ¬ Even ((3 : Fin 5) : ℕ) := by decide
    have h4e : Even ((4 : Fin 5) : ℕ) := by decide
    rw [if_pos h0e, hface0] at e0
    rw [if_neg h1o, hface1] at e1
    rw [if_pos h2e, hface2] at e2
    rw [if_neg h3o, hface3] at e3
    rw [if_pos h4e, hface4] at e4
    rw [← e0, ← e1, ← e2, ← e3, ← e4] at htotal
    unfold S
    calc signedTet f ![P 1, P 2, P 3, P 4] - signedTet f ![P 0, P 2, P 3, P 4] +
          signedTet f ![P 0, P 1, P 3, P 4] - signedTet f ![P 0, P 1, P 2, P 4] +
          signedTet f ![P 0, P 1, P 2, P 3]
        = signedTet f ![P 1, P 2, P 3, P 4] + -signedTet f ![P 0, P 2, P 3, P 4] +
          signedTet f ![P 0, P 1, P 3, P 4] + -signedTet f ![P 0, P 1, P 2, P 4] +
          signedTet f ![P 0, P 1, P 2, P 3] := by abel
      _ = 0 := htotal

lemma S_cocycle5 {Y : Type} [AddCommGroup Y] {f : RTet → Y} (hgd : gd Y f)
    {P0 P1 P2 P3 P4 : R3}
    (h0 : ∀ j, P0 j ∈ AlgReal) (h1 : ∀ j, P1 j ∈ AlgReal) (h2 : ∀ j, P2 j ∈ AlgReal)
    (h3 : ∀ j, P3 j ∈ AlgReal) (h4 : ∀ j, P4 j ∈ AlgReal) :
    S f P1 P2 P3 P4 - S f P0 P2 P3 P4 + S f P0 P1 P3 P4 - S f P0 P1 P2 P4 + S f P0 P1 P2 P3 = 0 :=
  S_cocycle hgd ![P0, P1, P2, P3, P4] fun i j => by
    fin_cases i
    · exact h0 j
    · exact h1 j
    · exact h2 j
    · exact h3 j
    · exact h4 j

/-! ### Section 6: Pseudoprism vanishing -/

set_option maxHeartbeats 600000 in
lemma S_pseudoprism {Y : Type} [AddCommGroup Y] {f : RTet → Y} (hgd : gd Y f)
    {X Y' Z V W : R3}
    (hX : ∀ j, X j ∈ AlgReal) (hY' : ∀ j, Y' j ∈ AlgReal)
    (hZ : ∀ j, Z j ∈ AlgReal) (hV : ∀ j, V j ∈ AlgReal) (hW : ∀ j, W j ∈ AlgReal)
    (hiso : dot3 (sub3 X Z) (sub3 X Z) = dot3 (sub3 Y' Z) (sub3 Y' Z))
    (hpar : ∀ j, V j = Y' j + 2 * (W j - Z j))
    (hpX : dot3 (sub3 W Z) (sub3 X Z) = 0)
    (hpY : dot3 (sub3 W Z) (sub3 Y' Z) = 0) :
    S f X Y' Z W + S f X Y' W V = 0 := by
  by_cases hdet0 : tetDet ![X, Y', Z, W] = 0
  · have hdet1 : tetDet ![X, Y', W, V] = 2 * tetDet ![X, Y', Z, W] := by
      rw [tetDet_mk, tetDet_mk, hpar 0, hpar 1, hpar 2]; ring
    rw [S_zero f hdet0, S_zero f (by rw [hdet1, hdet0, mul_zero]), add_zero]
  · let u : R3 := fun j => Z j - (X j + Y' j) / 2
    let d : ℝ := u 0 * u 0 + u 1 * u 1 + u 2 * u 2
    have hd_ne : d ≠ 0 := by
      intro hd0
      dsimp only [d] at hd0
      have hu0 : u 0 = 0 := by nlinarith
      have hu1 : u 1 = 0 := by nlinarith
      have hu2 : u 2 = 0 := by nlinarith
      dsimp only [u] at hu0 hu1 hu2
      have hz0 : Z 0 = (X 0 + Y' 0) / 2 := by linarith
      have hz1 : Z 1 = (X 1 + Y' 1) / 2 := by linarith
      have hz2 : Z 2 = (X 2 + Y' 2) / 2 := by linarith
      apply hdet0
      rw [tetDet_mk, hz0, hz1, hz2]; ring
    have hu_alg : ∀ j, u j ∈ AlgReal := fun j =>
      AlgReal.sub_mem (hZ j) (AlgReal.div_mem (AlgReal.add_mem (hX j) (hY' j)) two_mem_algReal)
    have hd_alg : d ∈ AlgReal :=
      AlgReal.add_mem (AlgReal.add_mem (AlgReal.mul_mem (hu_alg 0) (hu_alg 0))
        (AlgReal.mul_mem (hu_alg 1) (hu_alg 1))) (AlgReal.mul_mem (hu_alg 2) (hu_alg 2))
    let w : R3 := fun j => W j - Z j
    let U : R3 := fun j => (X j + V j) / 2
    let Up : R3 := fun j => Y' j + w j
    let Xp : R3 := fun j => X j + w j
    have hw_alg : ∀ j, w j ∈ AlgReal := fun j => AlgReal.sub_mem (hW j) (hZ j)
    have hU_alg : ∀ j, U j ∈ AlgReal := fun j =>
      AlgReal.div_mem (AlgReal.add_mem (hX j) (hV j)) two_mem_algReal
    have hUp_alg : ∀ j, Up j ∈ AlgReal := fun j => AlgReal.add_mem (hY' j) (hw_alg j)
    have hXp_alg : ∀ j, Xp j ∈ AlgReal := fun j => AlgReal.add_mem (hX j) (hw_alg j)
    let R : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of fun i j => 2 * u i * u j / d - if i = j then 1 else 0
    let b : R3 := fun i => U i - ∑ j : Fin 3, R i j * U j
    have hR_orth : IsOrthogonal R := by
      refine isOrth_fin3 ?_ ?_ ?_ ?_ ?_ ?_
      all_goals
        simp only [R, Matrix.of_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte]
        field_simp [hd_ne]; dsimp only [d]; ring
    have hR_det : R.det = 1 := by
      rw [Matrix.det_fin_three]
      simp only [R, Matrix.of_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte]
      field_simp [hd_ne]; dsimp only [d]; ring
    have hR_alg : ∀ i j, R i j ∈ AlgReal := by
      intro i j
      simp only [R, Matrix.of_apply]
      refine AlgReal.sub_mem (AlgReal.div_mem (AlgReal.mul_mem (AlgReal.mul_mem two_mem_algReal (hu_alg i)) (hu_alg j)) hd_alg) ?_
      split_ifs
      · exact AlgReal.one_mem
      · exact AlgReal.zero_mem
    have hb_alg : ∀ i, b i ∈ AlgReal := fun i =>
      AlgReal.sub_mem (hU_alg i) (AlgReal.sum_mem fun j _ => AlgReal.mul_mem (hR_alg i j) (hU_alg j))
    have hu_XY : u 0 * (X 0 - Y' 0) + u 1 * (X 1 - Y' 1) + u 2 * (X 2 - Y' 2) = 0 := by
      simp only [dot3, sub3, Fin.sum_univ_three] at hiso
      dsimp only [u]; linarith
    have hu_w : u 0 * w 0 + u 1 * w 1 + u 2 * w 2 = 0 := by
      simp only [dot3, sub3, Fin.sum_univ_three] at hpX hpY
      dsimp only [u, w]; linarith
    have hIso_gen : ∀ (p : R3) (i : Fin 3),
        applyIso R b p i =
          U i + (2 * (u 0 * (p 0 - U 0) + u 1 * (p 1 - U 1) + u 2 * (p 2 - U 2)) / d) * u i - (p i - U i) := by
      intro p i
      simp only [applyIso, b, R, Matrix.of_apply, Fin.sum_univ_three]
      have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
      rcases hi with rfl | rfl | rfl <;>
        (simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]; field_simp [hd_ne]; ring)
    have hIso_U : applyIso R b U = U := by
      ext i; simp only [applyIso, b]; ring
    have hIso_W : applyIso R b W = W := by
      ext i
      rw [hIso_gen]
      have hWU : ∀ j, W j - U j = u j := fun j => by dsimp only [U, u]; rw [hpar j]; ring
      rw [hWU 0, hWU 1, hWU 2]
      have hd_eq : u 0 * u 0 + u 1 * u 1 + u 2 * u 2 = d := rfl
      rw [hd_eq, mul_div_cancel_right₀ _ hd_ne]
      dsimp only [U, u]; rw [hpar i]; ring
    have hIso_V : applyIso R b V = X := by
      ext i
      rw [hIso_gen]
      have hdot : u 0 * (V 0 - U 0) + u 1 * (V 1 - U 1) + u 2 * (V 2 - U 2) = 0 := by
        have hVU : ∀ j, V j - U j = -(X j - Y' j) / 2 + w j := fun j => by
          dsimp only [U, w]; rw [hpar j]; ring
        rw [hVU 0, hVU 1, hVU 2]; linarith [hu_XY, hu_w]
      rw [hdot]; dsimp only [U]; ring
    have hIso_Up : applyIso R b Up = Xp := by
      ext i
      rw [hIso_gen]
      have hdot : u 0 * (Up 0 - U 0) + u 1 * (Up 1 - U 1) + u 2 * (Up 2 - U 2) = 0 := by
        have hUpU : ∀ j, Up j - U j = -(X j - Y' j) / 2 := fun j => by
          dsimp only [U, Up, w]; rw [hpar j]; ring
        rw [hUpU 0, hUpU 1, hUpU 2]; linarith [hu_XY]
      rw [hdot]; dsimp only [U, Up, Xp, w]; rw [hpar i]; ring
    have hrot : S f U Up W V = S f U Xp W X := by
      have h := signedTet_iso_pos hgd hR_orth hR_det hR_alg hb_alg (tet4_mem_alg hU_alg hUp_alg hW hV)
      have heq : (fun i => applyIso R b (![U, Up, W, V] i)) = ![U, Xp, W, X] := by
        funext i; fin_cases i
        · exact hIso_U
        · exact hIso_Up
        · exact hIso_W
        · exact hIso_V
      rw [heq] at h
      exact h.symm
    have hperm : S f U Xp W X = S f X Xp U W := by
      rw [S_swap23 hgd hU_alg hXp_alg hX hW,
          S_swap12 hgd hU_alg hX hXp_alg hW,
          S_swap01 hgd hX hU_alg hXp_alg hW,
          S_swap12 hgd hX hXp_alg hU_alg hW]
      abel
    have hc1 := S_cocycle5 hgd hX hY' hUp_alg hW hV
    have hc2 := S_cocycle5 hgd hX hU_alg hUp_alg hW hV
    have hc3 := S_cocycle5 hgd hX hXp_alg hU_alg hUp_alg hW
    have hz1 : S f Y' Up W V = 0 := S_zero f (by
      rw [tetDet_mk]; dsimp only [Up, w]; rw [hpar 0, hpar 1, hpar 2]; ring)
    have hz2 : S f X Y' Up V = 0 := S_zero f (by
      rw [tetDet_mk]; dsimp only [Up, w]; rw [hpar 0, hpar 1, hpar 2]; ring)
    have hz3 : S f X U W V = 0 := S_zero f (by
      rw [tetDet_mk]; dsimp only [U]; ring)
    have hz4 : S f X U Up V = 0 := S_zero f (by
      rw [tetDet_mk]; dsimp only [U]; ring)
    have hmid : ∀ j, Xp j = 2 * U j - Up j := fun j => by
      dsimp only [Xp, U, Up, w]; rw [hpar j]; ring
    have hz5 : S f Xp U Up W = 0 := S_zero f (by
      rw [tetDet_mk, hmid 0, hmid 1, hmid 2]; ring)
    have hz6 : S f X Xp U Up = 0 := S_zero f (by
      rw [tetDet_mk, hmid 0, hmid 1, hmid 2]; ring)
    have hpr := S_prism hgd hX hY' hZ hw_alg
    have hsZ : s Z w = W := by ext j; simp [s, w]
    have hsY' : s Y' w = Up := rfl
    have hsX : s X w = Xp := rfl
    rw [hsZ, hsY', hsX] at hpr
    rw [hz1, hz2] at hc1
    rw [hz3, hz4] at hc2
    rw [hz5, hz6] at hc3
    rw [hrot, hperm] at hc2
    calc S f X Y' Z W + S f X Y' W V
        = (S f X Y' Z W - S f X Y' Up W + S f X Xp Up W) +
          (0 - S f X Up W V + S f X Y' W V - 0 + S f X Y' Up W) -
          (S f X Xp U W - S f X Up W V + 0 - 0 + S f X U Up W) -
          (0 - S f X U Up W + S f X Xp Up W - S f X Xp U W + 0) := by abel
      _ = 0 + 0 - 0 - 0 := by rw [hpr, hc1, hc2, hc3]
      _ = 0 := by abel

/-! ### Section 7: Jessen's Half-Identity and Reflection Symmetry -/

set_option maxHeartbeats 400000 in
private lemma half_identity {Y : Type} [AddCommGroup Y] {f : RTet → Y} (hgd : gd Y f)
    {a b c : AlgReal} (ha : u1 a) (hb : u1 b) (hc : u1 c) :
    let sa : ℝ := Real.sqrt (a : ℝ)
    let ca_cos : ℝ := Real.sqrt (1 - (a : ℝ))
    let ca : ℝ := ca_cos / sa
    let cb : ℝ := Real.sqrt ((1 - (b : ℝ)) / b)
    let cc : ℝ := Real.sqrt ((1 - (c : ℝ)) / c)
    let A : R3 := ![0, 0, ca]
    let B : R3 := ![0, 0, 0]
    let D : R3 := ![ca * cb, cb, 0]
    let D0 : R3 := ![cc / sa, 0, 0]
    let H : R3 := ![(ca * cb + cc / sa) / 2, cb / 2, (ca + cb * cc / sa) / 2]
    f (oT a b) - f (oT (a * c) b) = S f A B D D0 - S f A D D0 H := by
  intro sa ca_cos ca cb cc A B D D0 H
  have hsa_pos : 0 < sa := Real.sqrt_pos.mpr ha.1
  have hcos_pos : 0 < ca_cos := Real.sqrt_pos.mpr (by linarith [ha.2])
  have hca_pos : 0 < ca := div_pos hcos_pos hsa_pos
  have hcb_pos : 0 < cb := Real.sqrt_pos.mpr (div_pos (by linarith [hb.2]) hb.1)
  have hcc_pos : 0 < cc := Real.sqrt_pos.mpr (div_pos (by linarith [hc.2]) hc.1)
  have hca_eq : ca = Real.sqrt ((1 - (a : ℝ)) / a) := by
    dsimp only [ca, ca_cos, sa]
    rw [Real.sqrt_div (by linarith [ha.2])]
  have hsa_sq : sa ^ 2 = (a : ℝ) := Real.sq_sqrt ha.1.le
  have hca_sq : ca ^ 2 = (1 - (a : ℝ)) / a := by
    rw [hca_eq, Real.sq_sqrt (div_nonneg (by linarith [ha.2]) ha.1.le)]
  have hcc_sq : cc ^ 2 = (1 - (c : ℝ)) / c := Real.sq_sqrt (div_nonneg (by linarith [hc.2]) hc.1.le)
  have hac_u1 : u1 (a * c) := ⟨mul_pos ha.1 hc.1, by
    change (a : ℝ) * c < 1; nlinarith [ha.1, ha.2, hc.1, hc.2]⟩
  have hac_pos : 0 < (a : ℝ) * c := hac_u1.1
  have hac_lt : (a : ℝ) * c < 1 := hac_u1.2
  let cac : ℝ := Real.sqrt ((1 - (a : ℝ) * c) / ((a : ℝ) * c))
  have hcac_pos : 0 < cac := Real.sqrt_pos.mpr (div_pos (by linarith [hac_lt]) hac_pos)
  have hcac_sq : cac ^ 2 = (1 - (a : ℝ) * c) / ((a : ℝ) * c) :=
    Real.sq_sqrt (div_nonneg (by linarith [hac_lt]) hac_pos.le)
  have hsa_alg : sa ∈ AlgReal := sqrt_mem_algReal_of_mem a.2 ha.1.le
  have hcos_alg : ca_cos ∈ AlgReal :=
    sqrt_mem_algReal_of_mem (AlgReal.sub_mem AlgReal.one_mem a.2) (by linarith [ha.2])
  have hca_alg : ca ∈ AlgReal := AlgReal.div_mem hcos_alg hsa_alg
  have hcb_alg : cb ∈ AlgReal :=
    sqrt_mem_algReal_of_mem (AlgReal.div_mem (AlgReal.sub_mem AlgReal.one_mem b.2) b.2)
      (div_nonneg (by linarith [hb.2]) hb.1.le)
  have hcc_alg : cc ∈ AlgReal :=
    sqrt_mem_algReal_of_mem (AlgReal.div_mem (AlgReal.sub_mem AlgReal.one_mem c.2) c.2)
      (div_nonneg (by linarith [hc.2]) hc.1.le)
  have hcac_alg : cac ∈ AlgReal :=
    sqrt_mem_algReal_of_mem (AlgReal.div_mem (AlgReal.sub_mem AlgReal.one_mem (AlgReal.mul_mem a.2 c.2))
      (AlgReal.mul_mem a.2 c.2)) (div_nonneg (by linarith [hac_lt]) hac_pos.le)
  let C : R3 := ![ca * cb, 0, 0]
  let Kpt : R3 := ![ca * cb + cc / sa, cb, cb * cc / sa]
  let I : R3 := ![(ca * cb + cc / sa) / 2, 0, (ca + cb * cc / sa) / 2]
  let L : R3 := ![ca * cb + cc / sa, 0, cb * cc / sa]
  have hA_alg : ∀ j, A j ∈ AlgReal := fun j => by fin_cases j <;> simp [A, AlgReal.zero_mem, hca_alg]
  have hB_alg : ∀ j, B j ∈ AlgReal := fun j => by fin_cases j <;> simp [B, AlgReal.zero_mem]
  have hC_alg : ∀ j, C j ∈ AlgReal := fun j => by
    fin_cases j <;> simp [C, AlgReal.zero_mem, AlgReal.mul_mem hca_alg hcb_alg]
  have hD_alg : ∀ j, D j ∈ AlgReal := fun j => by
    fin_cases j <;> simp [D, AlgReal.zero_mem, hcb_alg, AlgReal.mul_mem hca_alg hcb_alg]
  have hD0_alg : ∀ j, D0 j ∈ AlgReal := fun j => by
    fin_cases j <;> simp [D0, AlgReal.zero_mem, AlgReal.div_mem hcc_alg hsa_alg]
  have hH_alg : ∀ j, H j ∈ AlgReal := fun j => by
    fin_cases j
    · exact AlgReal.div_mem (AlgReal.add_mem (AlgReal.mul_mem hca_alg hcb_alg) (AlgReal.div_mem hcc_alg hsa_alg)) two_mem_algReal
    · exact AlgReal.div_mem hcb_alg two_mem_algReal
    · exact AlgReal.div_mem (AlgReal.add_mem hca_alg (AlgReal.div_mem (AlgReal.mul_mem hcb_alg hcc_alg) hsa_alg)) two_mem_algReal
  have hK_alg : ∀ j, Kpt j ∈ AlgReal := fun j => by
    fin_cases j
    · exact AlgReal.add_mem (AlgReal.mul_mem hca_alg hcb_alg) (AlgReal.div_mem hcc_alg hsa_alg)
    · exact hcb_alg
    · exact AlgReal.div_mem (AlgReal.mul_mem hcb_alg hcc_alg) hsa_alg
  have hI_alg : ∀ j, I j ∈ AlgReal := fun j => by
    fin_cases j
    · exact AlgReal.div_mem (AlgReal.add_mem (AlgReal.mul_mem hca_alg hcb_alg) (AlgReal.div_mem hcc_alg hsa_alg)) two_mem_algReal
    · exact AlgReal.zero_mem
    · exact AlgReal.div_mem (AlgReal.add_mem hca_alg (AlgReal.div_mem (AlgReal.mul_mem hcb_alg hcc_alg) hsa_alg)) two_mem_algReal
  have hL_alg : ∀ j, L j ∈ AlgReal := fun j => by
    fin_cases j
    · exact AlgReal.add_mem (AlgReal.mul_mem hca_alg hcb_alg) (AlgReal.div_mem hcc_alg hsa_alg)
    · exact AlgReal.zero_mem
    · exact AlgReal.div_mem (AlgReal.mul_mem hcb_alg hcc_alg) hsa_alg
  -- Orthoscheme 1: S f A B C D = - f (oT a b)
  have hO1 : S f A B C D = -f (oT a b) := by
    let R1 : Matrix (Fin 3) (Fin 3) ℝ := ![![0, 1, 0], ![0, 0, 1], ![-1, 0, 0]]
    have hR1_orth : IsOrthogonal R1 :=
      isOrth_fin3 (by simp [R1]) (by simp [R1]) (by simp [R1]) (by simp [R1]) (by simp [R1]) (by simp [R1])
    have hR1_det : R1.det = -1 := by rw [Matrix.det_fin_three]; simp [R1]
    have hR1_alg : ∀ i j, R1 i j ∈ AlgReal := fun i j => by
      fin_cases i <;> fin_cases j <;> simp [R1, AlgReal.zero_mem, AlgReal.one_mem, AlgReal.neg_mem]
    have hmap : (fun i => applyIso R1 A (oT a b i)) = ![A, B, C, D] := by
      funext i j
      fin_cases i <;> fin_cases j <;>
        simp [applyIso, R1, A, B, C, D, oT, ot, ← hca_eq, cb, Fin.sum_univ_three]
    have hdet_pos : 0 < tetDet (oT a b) := by
      unfold oT; rw [tetDet_ot, ← hca_eq]; positivity
    have h := signedTet_iso_neg hgd hR1_orth hR1_det hR1_alg hA_alg (ok_oT ha hb).1
    rw [hmap, signedTet_pos f hdet_pos] at h
    exact h
  -- Orthoscheme 4: S f A D0 L Kpt = - f (oT (a * c) b)
  have hO4 : S f A D0 L Kpt = -f (oT (a * c) b) := by
    let p : ℝ := (cc / sa) / cac
    let q : ℝ := ca / cac
    have hpq : p ^ 2 + q ^ 2 = 1 := by
      have ha_ne : (a : ℝ) ≠ 0 := ha.1.ne'
      have hc_ne : (c : ℝ) ≠ 0 := hc.1.ne'
      have hcac_ne : cac ≠ 0 := hcac_pos.ne'
      have hnum : (cc / sa) ^ 2 + ca ^ 2 = cac ^ 2 := by
        rw [div_pow, hcc_sq, hsa_sq, hca_sq, hcac_sq]
        field_simp [ha_ne, hc_ne]; ring
      have hp2 : p ^ 2 = (cc / sa) ^ 2 / cac ^ 2 := div_pow (cc / sa) cac 2
      have hq2 : q ^ 2 = ca ^ 2 / cac ^ 2 := div_pow ca cac 2
      rw [hp2, hq2, ← add_div, hnum, div_self (pow_ne_zero 2 hcac_ne)]
    let R4 : Matrix (Fin 3) (Fin 3) ℝ := ![![p, q, 0], ![0, 0, 1], ![-q, p, 0]]
    have hR4_orth : IsOrthogonal R4 :=
      isOrth_fin3 (by simp [R4]; nlinarith [hpq]) (by simp [R4]; ring) (by simp [R4])
        (by simp [R4]; nlinarith [hpq]) (by simp [R4]) (by simp [R4])
    have hR4_det : R4.det = -1 := by rw [Matrix.det_fin_three]; simp [R4]; linarith [hpq]
    have hp_alg : p ∈ AlgReal := AlgReal.div_mem (AlgReal.div_mem hcc_alg hsa_alg) hcac_alg
    have hq_alg : q ∈ AlgReal := AlgReal.div_mem hca_alg hcac_alg
    have hR4_alg : ∀ i j, R4 i j ∈ AlgReal := fun i j => by
      fin_cases i <;> fin_cases j <;> simp [R4, AlgReal.zero_mem, AlgReal.one_mem, hp_alg, hq_alg, AlgReal.neg_mem]
    have hmap : (fun i => applyIso R4 A (oT (a * c) b i)) = ![A, D0, L, Kpt] := by
      have hpc : p * cac = cc / sa := div_mul_cancel₀ _ hcac_pos.ne'
      have hqc : q * cac = ca := div_mul_cancel₀ _ hcac_pos.ne'
      have hoT_eq : oT (a * c) b = ot cac (cac * cb) cb := rfl
      rw [hoT_eq]
      funext i j
      fin_cases i <;> fin_cases j <;>
        simp [applyIso, R4, A, D0, L, Kpt, ot, Fin.sum_univ_three]
      · exact hpc
      · rw [hqc]; ring
      · calc p * cac + q * (cac * cb) = p * cac + (q * cac) * cb := by ring
          _ = cc / sa + ca * cb := by rw [hpc, hqc]
          _ = ca * cb + cc / sa := by ring
      · calc -(q * cac) + p * (cac * cb) + ca = -(q * cac) + (p * cac) * cb + ca := by ring
          _ = -ca + (cc / sa) * cb + ca := by rw [hqc, hpc]
          _ = cb * cc / sa := by ring
      · calc p * cac + q * (cac * cb) = p * cac + (q * cac) * cb := by ring
          _ = cc / sa + ca * cb := by rw [hpc, hqc]
          _ = ca * cb + cc / sa := by ring
      · calc -(q * cac) + p * (cac * cb) + ca = -(q * cac) + (p * cac) * cb + ca := by ring
          _ = -ca + (cc / sa) * cb + ca := by rw [hqc, hpc]
          _ = cb * cc / sa := by ring
    have hdet_pos : 0 < tetDet (oT (a * c) b) := by
      change 0 < tetDet (ot cac (cac * cb) cb); rw [tetDet_ot]; positivity
    have h := signedTet_iso_neg hgd hR4_orth hR4_det hR4_alg hA_alg (ok_oT hac_u1 hb).1
    rw [hmap, signedTet_pos f hdet_pos] at h
    exact h
  -- Three pseudoprisms in y = 0 plane
  have hPS1 : S f A C I H + S f A C H D = 0 :=
    S_pseudoprism hgd hA_alg hC_alg hI_alg hD_alg hH_alg
      (by simp [dot3, sub3, Fin.sum_univ_three, A, C, I]; ring)
      (fun j => by fin_cases j <;> simp [D, C, H, I] <;> ring)
      (by simp [dot3, sub3, Fin.sum_univ_three, A, I, H])
      (by simp [dot3, sub3, Fin.sum_univ_three, C, I, H])
  have hPS2 : S f D0 C I H + S f D0 C H D = 0 :=
    S_pseudoprism hgd hD0_alg hC_alg hI_alg hD_alg hH_alg
      (by simp [dot3, sub3, Fin.sum_univ_three, D0, C, I]; ring)
      (fun j => by fin_cases j <;> simp [D, C, H, I] <;> ring)
      (by simp [dot3, sub3, Fin.sum_univ_three, D0, I, H])
      (by simp [dot3, sub3, Fin.sum_univ_three, C, I, H])
  have hPS3 : S f D0 L I H + S f D0 L H Kpt = 0 :=
    S_pseudoprism hgd hD0_alg hL_alg hI_alg hK_alg hH_alg
      (by simp [dot3, sub3, Fin.sum_univ_three, D0, L, I]; ring)
      (fun j => by fin_cases j <;> simp [Kpt, L, H, I] <;> ring)
      (by simp [dot3, sub3, Fin.sum_univ_three, D0, I, H])
      (by simp [dot3, sub3, Fin.sum_univ_three, L, I, H])
  -- Five 5-point cocycles
  have hc1 := S_cocycle5 hgd hA_alg hD0_alg hC_alg hI_alg hH_alg
  have hc2 := S_cocycle5 hgd hA_alg hD0_alg hC_alg hH_alg hD_alg
  have hc3 := S_cocycle5 hgd hA_alg hD0_alg hL_alg hI_alg hH_alg
  have hc4 := S_cocycle5 hgd hA_alg hD0_alg hL_alg hH_alg hK_alg
  have hc5 := S_cocycle5 hgd hA_alg hB_alg hC_alg hD_alg hD0_alg
  -- Seven zero-determinant terms
  have hz_ABCD0 : S f A B C D0 = 0 := S_zero f (by rw [tetDet_mk]; simp [A, B, C, D0])
  have hz_BCDD0 : S f B C D D0 = 0 := S_zero f (by rw [tetDet_mk]; simp [B, C, D, D0])
  have hz_AD0CI : S f A D0 C I = 0 := S_zero f (by rw [tetDet_mk]; simp [A, D0, C, I])
  have hz_AD0LI : S f A D0 L I = 0 := S_zero f (by rw [tetDet_mk]; simp [A, D0, L, I])
  have hz_AD0HK : S f A D0 H Kpt = 0 := S_zero f (by rw [tetDet_mk]; simp [A, D0, H, Kpt]; ring)
  have hz_ALIH : S f A L I H = 0 := S_zero f (by rw [tetDet_mk]; simp [A, L, I, H]; ring)
  have hz_ALHK : S f A L H Kpt = 0 := S_zero f (by rw [tetDet_mk]; simp [A, L, H, Kpt]; ring)
  -- Two swap normalizations
  have hsw1 : S f A D0 H D = S f A D D0 H := by
    rw [S_swap23 hgd hA_alg hD0_alg hD_alg hH_alg, S_swap12 hgd hA_alg hD_alg hD0_alg hH_alg]
    abel
  have hsw2 : S f A D0 C D = S f A C D D0 := by
    rw [S_swap12 hgd hA_alg hC_alg hD0_alg hD_alg, S_swap23 hgd hA_alg hC_alg hD_alg hD0_alg]
    abel
  rw [hz_AD0CI] at hc1
  rw [hsw1, hsw2] at hc2
  rw [hz_AD0LI, hz_ALIH] at hc3
  rw [hz_AD0HK, hz_ALHK] at hc4
  rw [hz_BCDD0, hz_ABCD0] at hc5
  have hcomb : (-S f A B C D + S f A D0 L Kpt) - (S f A B D D0 - S f A D D0 H) = 0 := by
    calc (-S f A B C D + S f A D0 L Kpt) - (S f A B D D0 - S f A D D0 H)
        = (S f A C I H + S f A C H D) - (S f D0 C I H + S f D0 C H D) +
          (S f D0 L I H + S f D0 L H Kpt) +
          (S f D0 C I H - S f A C I H + S f A D0 I H - S f A D0 C H + 0) +
          (S f D0 C H D - S f A C H D + S f A D D0 H - S f A C D D0 + S f A D0 C H) -
          (S f D0 L I H - 0 + S f A D0 I H - S f A D0 L H + 0) -
          (S f D0 L H Kpt - 0 + 0 - S f A D0 L Kpt + S f A D0 L H) -
          (0 - S f A C D D0 + S f A B D D0 - 0 + S f A B C D) := by abel
      _ = 0 - 0 + 0 + 0 + 0 - 0 - 0 - 0 := by rw [hPS1, hPS2, hPS3, hc1, hc2, hc3, hc4, hc5]
      _ = 0 := by abel
  have hsub : f (oT a b) - f (oT (a * c) b) = -S f A B C D + S f A D0 L Kpt := by
    rw [hO1, hO4]; abel
  rw [hsub]
  exact sub_eq_zero.mp hcomb

private lemma cocycle_abc {Y : Type} [AddCommGroup Y] {f : RTet → Y} (hgd : gd Y f)
    {a b c : AlgReal} (ha : u1 a) (hb : u1 b) (hc : u1 c) :
    f (oT a b) + f (oT (a * b) c) = f (oT a c) + f (oT (a * c) b) := by
  let sa : ℝ := Real.sqrt (a : ℝ)
  let ca_cos : ℝ := Real.sqrt (1 - (a : ℝ))
  let ca : ℝ := ca_cos / sa
  let cb : ℝ := Real.sqrt ((1 - (b : ℝ)) / b)
  let cc : ℝ := Real.sqrt ((1 - (c : ℝ)) / c)
  have hsa_pos : 0 < sa := Real.sqrt_pos.mpr ha.1
  have hsa_sq : sa ^ 2 = (a : ℝ) := Real.sq_sqrt ha.1.le
  have hcos_sq : ca_cos ^ 2 = 1 - (a : ℝ) := Real.sq_sqrt (by linarith [ha.2])
  have hsa_alg : sa ∈ AlgReal := sqrt_mem_algReal_of_mem a.2 ha.1.le
  have hcos_alg : ca_cos ∈ AlgReal :=
    sqrt_mem_algReal_of_mem (AlgReal.sub_mem AlgReal.one_mem a.2) (by linarith [ha.2])
  have hca_alg : ca ∈ AlgReal := AlgReal.div_mem hcos_alg hsa_alg
  have hcb_alg : cb ∈ AlgReal :=
    sqrt_mem_algReal_of_mem (AlgReal.div_mem (AlgReal.sub_mem AlgReal.one_mem b.2) b.2)
      (div_nonneg (by linarith [hb.2]) hb.1.le)
  have hcc_alg : cc ∈ AlgReal :=
    sqrt_mem_algReal_of_mem (AlgReal.div_mem (AlgReal.sub_mem AlgReal.one_mem c.2) c.2)
      (div_nonneg (by linarith [hc.2]) hc.1.le)
  let A : R3 := ![0, 0, ca]
  let B : R3 := ![0, 0, 0]
  let D : R3 := ![ca * cb, cb, 0]
  let D0 : R3 := ![cc / sa, 0, 0]
  let H : R3 := ![(ca * cb + cc / sa) / 2, cb / 2, (ca + cb * cc / sa) / 2]
  let D_sw : R3 := ![ca * cc, cc, 0]
  let D0_sw : R3 := ![cb / sa, 0, 0]
  let H_sw : R3 := ![(ca * cc + cb / sa) / 2, cc / 2, (ca + cc * cb / sa) / 2]
  have hA_alg : ∀ j, A j ∈ AlgReal := fun j => by fin_cases j <;> simp [A, AlgReal.zero_mem, hca_alg]
  have hB_alg : ∀ j, B j ∈ AlgReal := fun j => by fin_cases j <;> simp [B, AlgReal.zero_mem]
  have hD_alg : ∀ j, D j ∈ AlgReal := fun j => by
    fin_cases j <;> simp [D, AlgReal.zero_mem, hcb_alg, AlgReal.mul_mem hca_alg hcb_alg]
  have hD0_alg : ∀ j, D0 j ∈ AlgReal := fun j => by
    fin_cases j <;> simp [D0, AlgReal.zero_mem, AlgReal.div_mem hcc_alg hsa_alg]
  have hH_alg : ∀ j, H j ∈ AlgReal := fun j => by
    fin_cases j
    · exact AlgReal.div_mem (AlgReal.add_mem (AlgReal.mul_mem hca_alg hcb_alg) (AlgReal.div_mem hcc_alg hsa_alg)) two_mem_algReal
    · exact AlgReal.div_mem hcb_alg two_mem_algReal
    · exact AlgReal.div_mem (AlgReal.add_mem hca_alg (AlgReal.div_mem (AlgReal.mul_mem hcb_alg hcc_alg) hsa_alg)) two_mem_algReal
  have hDsw_alg : ∀ j, D_sw j ∈ AlgReal := fun j => by
    fin_cases j <;> simp [D_sw, AlgReal.zero_mem, hcc_alg, AlgReal.mul_mem hca_alg hcc_alg]
  have hD0sw_alg : ∀ j, D0_sw j ∈ AlgReal := fun j => by
    fin_cases j <;> simp [D0_sw, AlgReal.zero_mem, AlgReal.div_mem hcb_alg hsa_alg]
  have hHsw_alg : ∀ j, H_sw j ∈ AlgReal := fun j => by
    fin_cases j
    · exact AlgReal.div_mem (AlgReal.add_mem (AlgReal.mul_mem hca_alg hcc_alg) (AlgReal.div_mem hcb_alg hsa_alg)) two_mem_algReal
    · exact AlgReal.div_mem hcc_alg two_mem_algReal
    · exact AlgReal.div_mem (AlgReal.add_mem hca_alg (AlgReal.div_mem (AlgReal.mul_mem hcc_alg hcb_alg) hsa_alg)) two_mem_algReal
  let Rsym : Matrix (Fin 3) (Fin 3) ℝ := ![![ca_cos, sa, 0], ![sa, -ca_cos, 0], ![0, 0, 1]]
  have hcs1 : ca_cos ^ 2 + sa ^ 2 = 1 := by linarith [hcos_sq, hsa_sq]
  have hR_orth : IsOrthogonal Rsym :=
    isOrth_fin3 (by simp [Rsym]; nlinarith [hcs1]) (by simp [Rsym]; ring) (by simp [Rsym])
      (by simp [Rsym]; nlinarith [hcs1]) (by simp [Rsym]) (by simp [Rsym])
  have hR_det : Rsym.det = -1 := by rw [Matrix.det_fin_three]; simp [Rsym]; linarith [hcs1]
  have hR_alg : ∀ i j, Rsym i j ∈ AlgReal := fun i j => by
    fin_cases i <;> fin_cases j <;>
      simp [Rsym, AlgReal.zero_mem, AlgReal.one_mem, hsa_alg, hcos_alg, AlgReal.neg_mem]
  have hb0_alg : ∀ i, (0 : R3) i ∈ AlgReal := fun _ => AlgReal.zero_mem
  have hRA : applyIso Rsym 0 A = A := by
    ext j; fin_cases j <;> simp [applyIso, Rsym, A, Fin.sum_univ_three]
  have hRB : applyIso Rsym 0 B = B := by
    ext j; fin_cases j <;> simp [applyIso, Rsym, B, Fin.sum_univ_three]
  have hRD : applyIso Rsym 0 D_sw = D0 := by
    ext j; fin_cases j <;> simp [applyIso, Rsym, D_sw, D0, ca, Fin.sum_univ_three]
    · field_simp [hsa_pos.ne']; linear_combination cc * hcs1
    · field_simp [hsa_pos.ne']; ring
  have hRD0 : applyIso Rsym 0 D0_sw = D := by
    ext j; fin_cases j <;> simp [applyIso, Rsym, D0_sw, D, ca, Fin.sum_univ_three]
    · field_simp [hsa_pos.ne']
    · field_simp [hsa_pos.ne']
  have hRH : applyIso Rsym 0 H_sw = H := by
    ext j; fin_cases j <;> simp [applyIso, Rsym, H_sw, H, ca, Fin.sum_univ_three]
    · field_simp [hsa_pos.ne']; linear_combination cc * hcs1
    · field_simp [hsa_pos.ne']; ring
    · ring
  have hT1 : S f A B D_sw D0_sw = S f A B D D0 := by
    have h := signedTet_iso_neg hgd hR_orth hR_det hR_alg hb0_alg (tet4_mem_alg hA_alg hB_alg hDsw_alg hD0sw_alg)
    have hmap : (fun i => applyIso Rsym 0 (![A, B, D_sw, D0_sw] i)) = ![A, B, D0, D] := by
      funext i; fin_cases i
      · exact hRA
      · exact hRB
      · exact hRD
      · exact hRD0
    rw [hmap] at h
    change S f A B D0 D = -S f A B D_sw D0_sw at h
    rw [S_swap23 hgd hA_alg hB_alg hD_alg hD0_alg] at h
    exact (neg_inj.mp h).symm
  have hT2 : S f A D_sw D0_sw H_sw = S f A D D0 H := by
    have h := signedTet_iso_neg hgd hR_orth hR_det hR_alg hb0_alg (tet4_mem_alg hA_alg hDsw_alg hD0sw_alg hHsw_alg)
    have hmap : (fun i => applyIso Rsym 0 (![A, D_sw, D0_sw, H_sw] i)) = ![A, D0, D, H] := by
      funext i; fin_cases i
      · exact hRA
      · exact hRD
      · exact hRD0
      · exact hRH
    rw [hmap] at h
    change S f A D0 D H = -S f A D_sw D0_sw H_sw at h
    rw [S_swap12 hgd hA_alg hD_alg hD0_alg hH_alg] at h
    exact (neg_inj.mp h).symm
  have h1 : f (oT a b) - f (oT (a * c) b) = S f A B D D0 - S f A D D0 H :=
    half_identity hgd ha hb hc
  have h2 : f (oT a c) - f (oT (a * b) c) = S f A B D_sw D0_sw - S f A D_sw D0_sw H_sw :=
    half_identity hgd ha hc hb
  rw [hT1, hT2] at h2
  have heq : f (oT a b) - f (oT (a * c) b) = f (oT a c) - f (oT (a * b) c) := h1.trans h2.symm
  exact sub_eq_sub_iff_add_eq_add.mp heq

lemma proof_H1 : OMA.R_mo_370516_R1_H2_R1_H3_R1_H3_R1.H1 := by
  change ∀ (Y : Type) [AddCommGroup Y] (f : RTet → Y), gd Y f →
    ∀ u v w : AlgReal, u1 u → u1 v → u1 w →
      f (oT u v) + f (oT (u * v) w) = f (oT u (v * w)) + f (oT v w)
  intro Y _ f hgd u v w hu hv hw
  have hvw : u1 (v * w) := ⟨mul_pos hv.1 hw.1, by
    change (v : ℝ) * w < 1; nlinarith [hv.1, hv.2, hw.1, hw.2]⟩
  have hmain := cocycle_abc hgd hv hu hw
  rw [S1_symm hgd hv hu, mul_comm v u] at hmain
  rw [S1_symm hgd hvw hu] at hmain
  calc f (oT u v) + f (oT (u * v) w)
      = f (oT v w) + f (oT u (v * w)) := hmain
    _ = f (oT u (v * w)) + f (oT v w) := add_comm _ _

end OMA.P_mo_370516_R1_H2_R1_H3_R1_H3_R1_H1

theorem OMA.solution : OMA.R_mo_370516_R1_H2_R1_H3_R1_H3_R1.H1 :=
  OMA.P_mo_370516_R1_H2_R1_H3_R1_H3_R1_H1.proof_H1

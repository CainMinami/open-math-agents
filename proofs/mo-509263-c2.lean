import OMAStatements.S_mo_509263_c2
import Mathlib

namespace FlatKilling
open OMA.S_mo_509263_c2

lemma affine_of_killing {m : ℕ} {X : E m → E m} (hX : X ∈ killing m) :
    ∃ (a : E m) (B : E m →L[ℝ] E m),
        (∀ v w, inner ℝ (B v) w = - inner ℝ v (B w)) ∧ ∀ x, X x = a + B x := by
  obtain ⟨hC, hK⟩ := hX
  have hd : Differentiable ℝ X := hC.differentiable (by norm_num)
  have hD : Differentiable ℝ (fderiv ℝ X) :=
    (hC.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hsym : ∀ x u v, fderiv ℝ (fderiv ℝ X) x u v = fderiv ℝ (fderiv ℝ X) x v u := fun x =>
    (hC.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)
  have hskew : ∀ x u v w, inner ℝ (fderiv ℝ (fderiv ℝ X) x u v) w
      + inner ℝ v (fderiv ℝ (fderiv ℝ X) x u w) = 0 := by
    intro x u v w
    have h1 : ∀ z, HasFDerivAt (fun y => fderiv ℝ X y z)
        ((ContinuousLinearMap.apply ℝ (E m) z).comp (fderiv ℝ (fderiv ℝ X) x)) x := fun z =>
      (ContinuousLinearMap.apply ℝ (E m) z).hasFDerivAt.comp x (hD x).hasFDerivAt
    have h2 := ((h1 v).inner ℝ (hasFDerivAt_const w x)).add
      ((hasFDerivAt_const v x).inner ℝ (h1 w))
    have h3 : HasFDerivAt (fun y => inner ℝ (fderiv ℝ X y v) w + inner ℝ v (fderiv ℝ X y w))
        (0 : E m →L[ℝ] ℝ) x := by
      simp only [hK]
      exact hasFDerivAt_const _ _
    have h4 := congrArg (fun L : E m →L[ℝ] ℝ => L u) (h2.unique h3)
    simpa using h4
  have hzero : ∀ x, fderiv ℝ (fderiv ℝ X) x = 0 := by
    intro x
    ext1 u
    ext1 v
    refine ext_inner_right ℝ fun w => ?_
    set T := fderiv ℝ (fderiv ℝ X) x
    have a1 := hskew x u v w
    have a2 := hskew x v w u
    have a3 := hskew x w u v
    have b1 := hsym x u v
    have b2 := hsym x v w
    have b3 := hsym x w u
    rw [b3] at a3
    rw [← b1] at a2
    rw [← b2] at a3
    rw [real_inner_comm] at a2
    rw [real_inner_comm w] at a1
    simp only [zero_apply, inner_zero_left]
    change inner ℝ (T u v) w = 0
    have c1 : inner ℝ (T u v) w = inner ℝ w (T u v) := real_inner_comm _ _
    have c2 : inner ℝ (T u w) v = inner ℝ v (T u w) := real_inner_comm _ _
    have c3 : inner ℝ (T v w) u = inner ℝ u (T v w) := real_inner_comm _ _
    change inner ℝ w (T u v) + inner ℝ v (T u w) = 0 at a1
    linarith
  have hconst : ∀ x, fderiv ℝ X x = fderiv ℝ X 0 := fun x =>
    is_const_of_fderiv_eq_zero hD hzero x 0
  refine ⟨X 0, fderiv ℝ X 0, fun v w => by linarith [hK 0 v w], fun x => ?_⟩
  have h5 : Differentiable ℝ (fun y => X y - fderiv ℝ X 0 y) :=
    hd.sub (fderiv ℝ X 0).differentiable
  have h6 := is_const_of_fderiv_eq_zero h5 (fun y => by
    rw [fderiv_fun_sub (hd y) (fderiv ℝ X 0).differentiableAt, hconst y,
      ContinuousLinearMap.fderiv, sub_self]) x 0
  simp only [map_zero, sub_zero] at h6
  rw [← h6, sub_add_cancel]

lemma killing_of_affine {m : ℕ} {X : E m → E m} (a : E m) (B : E m →L[ℝ] E m)
    (hB : ∀ v w, inner ℝ (B v) w = - inner ℝ v (B w)) (h : ∀ x, X x = a + B x) :
    X ∈ killing m := by
  obtain rfl : X = fun x => a + B x := funext h
  refine ⟨contDiff_const.add B.contDiff, fun x v w => ?_⟩
  rw [fderiv_const_add, ContinuousLinearMap.fderiv, hB]
  ring

lemma skew_coord {m : ℕ} {B : E m →L[ℝ] E m}
    (hB : ∀ v w, inner ℝ (B v) w = - inner ℝ v (B w)) (i j : Fin m) :
    B (EuclideanSpace.single i 1) j = - B (EuclideanSpace.single j 1) i := by
  simpa [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right] using
    hB (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

/-- index pairs `i ≤ j` -/
abbrev Idx (m : ℕ) := {p : Fin m × Fin m // p.1 ≤ p.2}

/-- the 1-jet at the origin in coordinates -/
noncomputable def jet (m : ℕ) : killing m →ₗ[ℝ] (Idx m → ℝ) where
  toFun X p := if p.1.1 = p.1.2 then X.1 0 p.1.1 else
    X.1 (EuclideanSpace.single p.1.1 1) p.1.2 - X.1 0 p.1.2
  map_add' X Y := by
    ext p
    by_cases h : p.1.1 = p.1.2 <;> simp [h]
    ring
  map_smul' c X := by
    ext p
    by_cases h : p.1.1 = p.1.2 <;> simp [h]
    ring

lemma clm_ext {m : ℕ} {B : E m →L[ℝ] E m}
    (h : ∀ i, B (EuclideanSpace.single i 1) = 0) : B = 0 := by
  have : B.toLinearMap = 0 := (EuclideanSpace.basisFun (Fin m) ℝ).toBasis.ext fun i => by
    simpa using h i
  ext1 x
  exact congrArg (fun L : E m →ₗ[ℝ] E m => L x) this

lemma jet_inj (m : ℕ) : Function.Injective (jet m) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rintro ⟨X, hX⟩ h
  obtain ⟨a, B, hB, hXB⟩ := affine_of_killing hX
  have ha : a = 0 := by
    ext i
    have := congrFun h ⟨(i, i), le_rfl⟩
    simpa [jet, hXB] using this
  have hlt : ∀ i j : Fin m, i < j → B (EuclideanSpace.single i 1) j = 0 := by
    intro i j hij
    have := congrFun h ⟨(i, j), hij.le⟩
    simpa [jet, hXB, hij.ne] using this
  have hB0 : B = 0 := by
    refine clm_ext fun i => ?_
    ext j
    rcases lt_trichotomy i j with hij | rfl | hij
    · simpa using hlt i j hij
    · have := skew_coord hB i i
      have h0 : B (EuclideanSpace.single i 1) i = 0 := by linarith
      simpa using h0
    · rw [skew_coord hB i j, hlt j i hij]; simp
  apply Subtype.ext
  funext x
  simp [hXB, ha, hB0]

lemma jet_surj (m : ℕ) : Function.Surjective (jet m) := by
  intro c
  let b : Matrix (Fin m) (Fin m) ℝ := fun j i =>
    if h : i < j then c ⟨(i, j), h.le⟩ else if h : j < i then - c ⟨(j, i), h.le⟩ else 0
  have hb : ∀ i j, b j i = - b i j := by
    intro i j
    rcases lt_trichotomy i j with hij | rfl | hij
    · simp [b, hij, hij.not_gt]
    · simp [b]
    · simp [b, hij, hij.not_gt]
  let a : E m := WithLp.toLp 2 fun i => c ⟨(i, i), le_rfl⟩
  let B : E m →L[ℝ] E m := (Matrix.toEuclideanLin b).toContinuousLinearMap
  have hBv : ∀ v j, B v j = ∑ i, b j i * v i := by
    intro v j
    simp [B, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  have hB : ∀ v w, inner ℝ (B v) w = - inner ℝ v (B w) := by
    intro v w
    simp only [PiLp.inner_apply, hBv, RCLike.inner_apply, conj_trivial]
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hb i j]; ring
  refine ⟨⟨fun x => a + B x, killing_of_affine a B hB fun _ => rfl⟩, ?_⟩
  funext p
  obtain ⟨⟨i, j⟩, hij⟩ := p
  rcases eq_or_lt_of_le hij with h | h
  · change i = j at h
    subst h
    simp [jet, a]
  · change i < j at h
    simp [jet, h.ne, hBv, b, h]

lemma card_idx (m : ℕ) : Fintype.card (Idx m) = m * (m + 1) / 2 := by
  rw [← Fintype.card_congr (Sym2.sortEquiv (α := Fin m)), Sym2.card, Fintype.card_fin,
    Nat.choose_two_right, Nat.add_sub_cancel, mul_comm]

lemma dim_killing (m : ℕ) : Module.finrank ℝ (killing m) = m * (m + 1) / 2 := by
  rw [(LinearEquiv.ofBijective (jet m) ⟨jet_inj m, jet_surj m⟩).finrank_eq,
    Module.finrank_fintype_fun_eq_card, card_idx]

lemma torus_const {m : ℕ} (X : E m → E m) :
    X ∈ torusKilling m ↔ ∃ a : E m, ∀ x, X x = a := by
  constructor
  · rintro ⟨hX, hp⟩
    obtain ⟨a, B, -, hXB⟩ := affine_of_killing hX
    have hB0 : B = 0 := clm_ext fun i => by
      have := hp 0 i
      simpa [hXB] using this
    exact ⟨a, fun x => by simp [hXB, hB0]⟩
  · rintro ⟨a, h⟩
    exact ⟨killing_of_affine a 0 (by simp) (by simpa using h), fun x i => by rw [h, h]⟩

/-- value at the origin -/
noncomputable def ev (m : ℕ) : torusKilling m →ₗ[ℝ] E m where
  toFun X := X.1 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma dim_torus (m : ℕ) : Module.finrank ℝ (torusKilling m) = m := by
  have hb : Function.Bijective (ev m) := by
    constructor
    · rintro ⟨X, hX⟩ ⟨Y, hY⟩ h
      obtain ⟨a, ha⟩ := (torus_const X).1 hX
      obtain ⟨b, hb⟩ := (torus_const Y).1 hY
      have h' : X 0 = Y 0 := h
      apply Subtype.ext
      funext x
      change X x = Y x
      rw [ha, hb, ← ha 0, ← hb 0, h']
    · intro a
      exact ⟨⟨fun _ => a, (torus_const _).2 ⟨a, fun _ => rfl⟩⟩, rfl⟩
  rw [(LinearEquiv.ofBijective (ev m) hb).finrank_eq, finrank_euclideanSpace_fin]

end FlatKilling

theorem OMA.solution : type_of% @OMA.S_mo_509263_c2.main := by
  intro m
  refine ⟨fun X => ⟨FlatKilling.affine_of_killing, fun ⟨a, B, hB, h⟩ =>
    FlatKilling.killing_of_affine a B hB h⟩, FlatKilling.dim_killing m, FlatKilling.torus_const,
    FlatKilling.dim_torus m, fun hm => ?_⟩
  rw [FlatKilling.dim_torus, FlatKilling.dim_killing, Nat.lt_iff_add_one_le,
    Nat.le_div_iff_mul_le two_pos]
  nlinarith

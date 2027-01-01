import OMAReductions.R_knotted_polygon_growth_rate_equals_unknot_R2_H2_R1_H2_R1_H1_R1

-- Step knotted-polygon-growth-rate-equals-unknot.R2.H2.R1.H2.R1.H1.R1.H2: hypothesis H2 of reduction knotted-polygon-growth-rate-equals-unknot.R2.H2.R1.H2.R1.H1.R1
-- Credit: @csjune

namespace OMA.Sol_knotted_polygon_H2

open OMA.S_knotted_polygon_growth_rate_equals_unknot
open Set Filter Topology BigOperators

/-! ### Section 1: Basic 3D point helpers and `AmbientIsotopic` equivalence -/

private def mk3 (x y z : ℝ) : Fin 3 → ℝ := ![x, y, z]

private lemma mk3_zero (x y z : ℝ) : mk3 x y z 0 = x := rfl
private lemma mk3_one (x y z : ℝ) : mk3 x y z 1 = y := rfl
private lemma mk3_two (x y z : ℝ) : mk3 x y z 2 = z := rfl

private lemma mk3_eta (p : Fin 3 → ℝ) : mk3 (p 0) (p 1) (p 2) = p := by
  funext k
  fin_cases k <;> rfl

private lemma mk3_ext {p q : Fin 3 → ℝ} (h0 : p 0 = q 0) (h1 : p 1 = q 1) (h2 : p 2 = q 2) :
    p = q := by
  funext k
  fin_cases k
  · exact h0
  · exact h1
  · exact h2

private lemma continuous_mk3 {α : Type*} [TopologicalSpace α] {f g h : α → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    Continuous (fun a => mk3 (f a) (g a) (h a)) := by
  refine continuous_pi fun k => ?_
  fin_cases k
  · exact hf
  · exact hg
  · exact hh

private lemma ambient_refl (A : Set (Fin 3 → ℝ)) : AmbientIsotopic A A :=
  ⟨fun _ => Homeomorph.refl _, continuous_snd, rfl, Set.image_id _⟩

private lemma ambient_trans {A B C : Set (Fin 3 → ℝ)}
    (h₁ : AmbientIsotopic A B) (h₂ : AmbientIsotopic B C) : AmbientIsotopic A C := by
  rcases h₁ with ⟨f, hf, hf0, hf1⟩
  rcases h₂ with ⟨g, hg, hg0, hg1⟩
  refine ⟨fun t => (f t).trans (g t), ?_, ?_, ?_⟩
  · have hpair : Continuous (fun p : unitInterval × (Fin 3 → ℝ) => (p.1, f p.1 p.2)) :=
      continuous_fst.prodMk hf
    exact hg.comp hpair
  · ext x k
    simp [hf0, hg0]
  · change ((g 1) ∘ (f 1)) '' A = C
    rw [Set.image_comp, hf1, hg1]

private lemma ambient_symm {A B : Set (Fin 3 → ℝ)} (h : AmbientIsotopic A B) :
    AmbientIsotopic B A := by
  rcases h with ⟨f, hf, hf0, hf1⟩
  refine ⟨fun t => (f 1).symm.trans (f (unitInterval.symm t)), ?_, ?_, ?_⟩
  · have hpair : Continuous (fun p : unitInterval × (Fin 3 → ℝ) =>
        (unitInterval.symm p.1, (f 1).symm p.2)) :=
      (unitInterval.continuous_symm.comp continuous_fst).prodMk
        ((f 1).symm.continuous.comp continuous_snd)
    exact hf.comp hpair
  · ext x k
    simp [unitInterval.symm_zero]
  · change ((f (unitInterval.symm 1)) ∘ (f 1).symm) '' B = A
    rw [unitInterval.symm_one, hf0, Set.image_comp, ← hf1]
    ext x; simp only [Set.mem_image]
    constructor
    · rintro ⟨_, ⟨_, ⟨a, ha, rfl⟩, rfl⟩, rfl⟩; simpa using ha
    · intro hx; exact ⟨x, ⟨f 1 x, ⟨x, hx, rfl⟩, (f 1).symm_apply_apply x⟩, rfl⟩

private lemma ambient_of_family (A : Set (Fin 3 → ℝ))
    (F G : unitInterval → (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (hFG : ∀ t x, F t (G t x) = x)
    (hGF : ∀ t x, G t (F t x) = x)
    (hF : Continuous (fun p : unitInterval × (Fin 3 → ℝ) => F p.1 p.2))
    (hG : ∀ t, Continuous (G t))
    (h0 : ∀ x, F 0 x = x) :
    AmbientIsotopic A (F 1 '' A) := by
  refine ⟨fun t =>
    { toFun := F t
      invFun := G t
      left_inv := hGF t
      right_inv := hFG t
      continuous_toFun := hF.comp (continuous_const.prodMk continuous_id)
      continuous_invFun := hG t }, hF, ?_, rfl⟩
  ext x k
  exact congrFun (h0 x) k

/-! ### Section 2: Reusable explicit global isotopies of `ℝ³` -/

/-- Vertical shear `(x, y, z) ↦ (x, y, z + t · Δ(x, y))`. -/
private lemma iso_zShift (A : Set (Fin 3 → ℝ)) (Δ : (Fin 2 → ℝ) → ℝ) (hΔ : Continuous Δ) :
    AmbientIsotopic A ((fun p => mk3 (p 0) (p 1) (p 2 + Δ ![p 0, p 1])) '' A) := by
  let F : unitInterval → (Fin 3 → ℝ) → (Fin 3 → ℝ) :=
    fun t p => mk3 (p 0) (p 1) (p 2 + (t : ℝ) * Δ ![p 0, p 1])
  let G : unitInterval → (Fin 3 → ℝ) → (Fin 3 → ℝ) :=
    fun t p => mk3 (p 0) (p 1) (p 2 - (t : ℝ) * Δ ![p 0, p 1])
  have hpi : Continuous (fun p : Fin 3 → ℝ => (![p 0, p 1] : Fin 2 → ℝ)) := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_apply 0
    · exact continuous_apply 1
  have h1 := ambient_of_family A F G
    (fun t p => by simp [F, G, mk3_zero, mk3_one, mk3_two, mk3_eta])
    (fun t p => by simp [F, G, mk3_zero, mk3_one, mk3_two, mk3_eta])
    (continuous_mk3
      ((continuous_apply 0).comp continuous_snd)
      ((continuous_apply 1).comp continuous_snd)
      (((continuous_apply 2).comp continuous_snd).add
        ((continuous_subtype_val.comp continuous_fst).mul (hΔ.comp (hpi.comp continuous_snd)))))
    (fun t => continuous_mk3
      (continuous_apply 0) (continuous_apply 1)
      ((continuous_apply 2).sub (continuous_const.mul (hΔ.comp hpi))))
    (fun p => by simp [F, mk3_eta])
  simpa [F] using h1

/-- Slicewise horizontal translation `(x, y, z) ↦ (x - t · P₁(z).1, y - t · P₁(z).2, z)`. -/
private lemma iso_xyTrans (A : Set (Fin 3 → ℝ)) (P : ℝ → ℝ × ℝ) (hP : Continuous P) :
    AmbientIsotopic A ((fun p => mk3 (p 0 - (P (p 2)).1) (p 1 - (P (p 2)).2) (p 2)) '' A) := by
  let F : unitInterval → (Fin 3 → ℝ) → (Fin 3 → ℝ) :=
    fun t p => mk3 (p 0 - (t : ℝ) * (P (p 2)).1) (p 1 - (t : ℝ) * (P (p 2)).2) (p 2)
  let G : unitInterval → (Fin 3 → ℝ) → (Fin 3 → ℝ) :=
    fun t p => mk3 (p 0 + (t : ℝ) * (P (p 2)).1) (p 1 + (t : ℝ) * (P (p 2)).2) (p 2)
  have hP1 : Continuous (fun z => (P z).1) := continuous_fst.comp hP
  have hP2 : Continuous (fun z => (P z).2) := continuous_snd.comp hP
  have h1 := ambient_of_family A F G
    (fun t p => by simp [F, G, mk3_zero, mk3_one, mk3_two, mk3_eta])
    (fun t p => by simp [F, G, mk3_zero, mk3_one, mk3_two, mk3_eta])
    (continuous_mk3
      (((continuous_apply 0).comp continuous_snd).sub
        ((continuous_subtype_val.comp continuous_fst).mul (hP1.comp ((continuous_apply 2).comp continuous_snd))))
      (((continuous_apply 1).comp continuous_snd).sub
        ((continuous_subtype_val.comp continuous_fst).mul (hP2.comp ((continuous_apply 2).comp continuous_snd))))
      ((continuous_apply 2).comp continuous_snd))
    (fun t => continuous_mk3
      ((continuous_apply 0).add (continuous_const.mul (hP1.comp (continuous_apply 2))))
      ((continuous_apply 1).add (continuous_const.mul (hP2.comp (continuous_apply 2))))
      (continuous_apply 2))
    (fun p => by simp [F, mk3_eta])
  simpa [F] using h1

/-- Slicewise horizontal rotation by `-t · θ(z)`. -/
private lemma iso_xyRot (A : Set (Fin 3 → ℝ)) (θ : ℝ → ℝ) (hθ : Continuous θ) :
    AmbientIsotopic A ((fun p =>
      mk3 (Real.cos (θ (p 2)) * p 0 + Real.sin (θ (p 2)) * p 1)
          (-Real.sin (θ (p 2)) * p 0 + Real.cos (θ (p 2)) * p 1)
          (p 2)) '' A) := by
  let F : unitInterval → (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun t p =>
    let a := (t : ℝ) * θ (p 2)
    mk3 (Real.cos a * p 0 + Real.sin a * p 1)
        (-Real.sin a * p 0 + Real.cos a * p 1) (p 2)
  let G : unitInterval → (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun t p =>
    let a := (t : ℝ) * θ (p 2)
    mk3 (Real.cos a * p 0 - Real.sin a * p 1)
        (Real.sin a * p 0 + Real.cos a * p 1) (p 2)
  have ha : Continuous (fun q : unitInterval × (Fin 3 → ℝ) => (q.1 : ℝ) * θ (q.2 2)) :=
    (continuous_subtype_val.comp continuous_fst).mul (hθ.comp ((continuous_apply 2).comp continuous_snd))
  have h1 := ambient_of_family A F G
    (fun t p => by
      have hcs := Real.cos_sq_add_sin_sq ((t : ℝ) * θ (p 2))
      apply mk3_ext
      · simp only [F, G, mk3_zero, mk3_one, mk3_two]
        linear_combination p 0 * hcs
      · simp only [F, G, mk3_zero, mk3_one, mk3_two]
        linear_combination p 1 * hcs
      · rfl)
    (fun t p => by
      have hcs := Real.cos_sq_add_sin_sq ((t : ℝ) * θ (p 2))
      apply mk3_ext
      · simp only [F, G, mk3_zero, mk3_one, mk3_two]
        linear_combination p 0 * hcs
      · simp only [F, G, mk3_zero, mk3_one, mk3_two]
        linear_combination p 1 * hcs
      · rfl)
    (continuous_mk3
      (((Real.continuous_cos.comp ha).mul ((continuous_apply 0).comp continuous_snd)).add
        ((Real.continuous_sin.comp ha).mul ((continuous_apply 1).comp continuous_snd)))
      ((((Real.continuous_sin.comp ha).neg).mul ((continuous_apply 0).comp continuous_snd)).add
        ((Real.continuous_cos.comp ha).mul ((continuous_apply 1).comp continuous_snd)))
      ((continuous_apply 2).comp continuous_snd))
    (fun t =>
      have hat : Continuous (fun p : Fin 3 → ℝ => (t : ℝ) * θ (p 2)) :=
        continuous_const.mul (hθ.comp (continuous_apply 2))
      continuous_mk3
        (((Real.continuous_cos.comp hat).mul (continuous_apply 0)).sub
          ((Real.continuous_sin.comp hat).mul (continuous_apply 1)))
        (((Real.continuous_sin.comp hat).mul (continuous_apply 0)).add
          ((Real.continuous_cos.comp hat).mul (continuous_apply 1)))
        (continuous_apply 2))
    (fun p => by simp [F, mk3_eta])
  simpa [F] using h1

/-- Slicewise positive scaling of `x` by `s(z) > 0`. -/
private lemma iso_xScale (A : Set (Fin 3 → ℝ)) (s : ℝ → ℝ) (hs : Continuous s)
    (hpos : ∀ z, 0 < s z) :
    AmbientIsotopic A ((fun p => mk3 (s (p 2) * p 0) (p 1) (p 2)) '' A) := by
  let sc : unitInterval → ℝ → ℝ := fun t z => (1 - (t : ℝ)) + (t : ℝ) * s z
  have hsc_pos : ∀ t z, 0 < sc t z := fun t z => by
    have ht0 : (0 : ℝ) ≤ t := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    have hz : 0 < s z := hpos z
    rcases ht0.eq_or_lt with h | h
    · simp [sc, ← h]
    · have : 0 < (t : ℝ) * s z := mul_pos h hz
      linarith
  let F : unitInterval → (Fin 3 → ℝ) → (Fin 3 → ℝ) :=
    fun t p => mk3 (sc t (p 2) * p 0) (p 1) (p 2)
  let G : unitInterval → (Fin 3 → ℝ) → (Fin 3 → ℝ) :=
    fun t p => mk3 (p 0 / sc t (p 2)) (p 1) (p 2)
  have hsc_cont : Continuous (fun q : unitInterval × (Fin 3 → ℝ) => sc q.1 (q.2 2)) :=
    (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).add
      ((continuous_subtype_val.comp continuous_fst).mul (hs.comp ((continuous_apply 2).comp continuous_snd)))
  have h1 := ambient_of_family A F G
    (fun t p => by
      have hp := (hsc_pos t (p 2)).ne'
      apply mk3_ext
      · simp only [F, G, mk3_zero, mk3_two]; exact mul_div_cancel₀ _ hp
      · rfl
      · rfl)
    (fun t p => by
      have hp := (hsc_pos t (p 2)).ne'
      apply mk3_ext
      · simp only [F, G, mk3_zero, mk3_two]; exact mul_div_cancel_left₀ _ hp
      · rfl
      · rfl)
    (continuous_mk3
      (hsc_cont.mul ((continuous_apply 0).comp continuous_snd))
      ((continuous_apply 1).comp continuous_snd)
      ((continuous_apply 2).comp continuous_snd))
    (fun t =>
      have hsct : Continuous (fun p : Fin 3 → ℝ => sc t (p 2)) :=
        hsc_cont.comp (continuous_const.prodMk continuous_id)
      continuous_mk3
        ((continuous_apply 0).div hsct (fun p => (hsc_pos t (p 2)).ne'))
        (continuous_apply 1) (continuous_apply 2))
    (fun p => by simp [F, sc, mk3_eta])
  simpa [F, sc] using h1

/-- Positive affine normalization of `x` and `z`:
`(x, y, z) ↦ ((2 / M) * x, y, (z + M) / M)` for `M > 0`. -/
private lemma iso_normXZ (A : Set (Fin 3 → ℝ)) {M : ℝ} (hM : 0 < M) :
    AmbientIsotopic A ((fun p => mk3 ((2 / M) * p 0) (p 1) ((p 2 + M) / M)) '' A) := by
  let sx : unitInterval → ℝ := fun t => (1 - (t : ℝ)) + (t : ℝ) * (2 / M)
  let sz : unitInterval → ℝ := fun t => (1 - (t : ℝ)) + (t : ℝ) * (1 / M)
  have hsx_pos : ∀ t, 0 < sx t := fun t => by
    have ht0 : (0 : ℝ) ≤ t := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    have : 0 < 2 / M := by positivity
    rcases ht0.eq_or_lt with h | h
    · simp [sx, ← h]
    · nlinarith
  have hsz_pos : ∀ t, 0 < sz t := fun t => by
    have ht0 : (0 : ℝ) ≤ t := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    have : 0 < 1 / M := by positivity
    rcases ht0.eq_or_lt with h | h
    · simp [sz, ← h]
    · nlinarith
  let F : unitInterval → (Fin 3 → ℝ) → (Fin 3 → ℝ) :=
    fun t p => mk3 (sx t * p 0) (p 1) (sz t * p 2 + (t : ℝ))
  let G : unitInterval → (Fin 3 → ℝ) → (Fin 3 → ℝ) :=
    fun t p => mk3 (p 0 / sx t) (p 1) ((p 2 - (t : ℝ)) / sz t)
  have hsx_c : Continuous (fun q : unitInterval × (Fin 3 → ℝ) => sx q.1) :=
    (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).add
      ((continuous_subtype_val.comp continuous_fst).mul continuous_const)
  have hsz_c : Continuous (fun q : unitInterval × (Fin 3 → ℝ) => sz q.1) :=
    (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).add
      ((continuous_subtype_val.comp continuous_fst).mul continuous_const)
  have h1 := ambient_of_family A F G
    (fun t p => by
      have hx := (hsx_pos t).ne'
      have hz := (hsz_pos t).ne'
      apply mk3_ext
      · simp only [F, G, mk3_zero]; exact mul_div_cancel₀ _ hx
      · rfl
      · simp only [F, G, mk3_two]; rw [mul_div_cancel₀ _ hz]; ring)
    (fun t p => by
      have hx := (hsx_pos t).ne'
      have hz := (hsz_pos t).ne'
      apply mk3_ext
      · simp only [F, G, mk3_zero]; exact mul_div_cancel_left₀ _ hx
      · rfl
      · simp only [F, G, mk3_two]; rw [add_sub_cancel_right]; exact mul_div_cancel_left₀ _ hz)
    (continuous_mk3
      (hsx_c.mul ((continuous_apply 0).comp continuous_snd))
      ((continuous_apply 1).comp continuous_snd)
      ((hsz_c.mul ((continuous_apply 2).comp continuous_snd)).add
        (continuous_subtype_val.comp continuous_fst)))
    (fun t => continuous_mk3
      ((continuous_apply 0).div_const _)
      (continuous_apply 1)
      (((continuous_apply 2).sub continuous_const).div_const _))
    (fun p => by simp [F, sx, sz, mk3_eta])
  have heq : F 1 = fun p => mk3 ((2 / M) * p 0) (p 1) ((p 2 + M) / M) := by
    funext p
    apply mk3_ext
    · simp [F, sx, mk3_zero]
    · rfl
    · simp only [F, sz, mk3_two, Set.Icc.coe_one, sub_self, zero_add, one_mul]
      field_simp [hM.ne']
  rwa [heq] at h1

/-- 90-degree rotation around the `x`-axis: `(x, y, z) ↦ (x, z, -y)`. -/
private lemma iso_yzRot90 (A : Set (Fin 3 → ℝ)) :
    AmbientIsotopic A ((fun p => mk3 (p 0) (p 2) (-p 1)) '' A) := by
  let F : unitInterval → (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun t p =>
    let a := (t : ℝ) * (Real.pi / 2)
    mk3 (p 0) (Real.cos a * p 1 + Real.sin a * p 2)
              (-Real.sin a * p 1 + Real.cos a * p 2)
  let G : unitInterval → (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun t p =>
    let a := (t : ℝ) * (Real.pi / 2)
    mk3 (p 0) (Real.cos a * p 1 - Real.sin a * p 2)
              (Real.sin a * p 1 + Real.cos a * p 2)
  have ha : Continuous (fun q : unitInterval × (Fin 3 → ℝ) => (q.1 : ℝ) * (Real.pi / 2)) :=
    (continuous_subtype_val.comp continuous_fst).mul continuous_const
  have h1 := ambient_of_family A F G
    (fun t p => by
      have hcs := Real.cos_sq_add_sin_sq ((t : ℝ) * (Real.pi / 2))
      apply mk3_ext
      · rfl
      · simp only [F, G, mk3_one, mk3_two]; linear_combination p 1 * hcs
      · simp only [F, G, mk3_one, mk3_two]; linear_combination p 2 * hcs)
    (fun t p => by
      have hcs := Real.cos_sq_add_sin_sq ((t : ℝ) * (Real.pi / 2))
      apply mk3_ext
      · rfl
      · simp only [F, G, mk3_one, mk3_two]; linear_combination p 1 * hcs
      · simp only [F, G, mk3_one, mk3_two]; linear_combination p 2 * hcs)
    (continuous_mk3
      ((continuous_apply 0).comp continuous_snd)
      (((Real.continuous_cos.comp ha).mul ((continuous_apply 1).comp continuous_snd)).add
        ((Real.continuous_sin.comp ha).mul ((continuous_apply 2).comp continuous_snd)))
      ((((Real.continuous_sin.comp ha).neg).mul ((continuous_apply 1).comp continuous_snd)).add
        ((Real.continuous_cos.comp ha).mul ((continuous_apply 2).comp continuous_snd))))
    (fun t => continuous_mk3
      (continuous_apply 0)
      ((continuous_const.mul (continuous_apply 1)).sub (continuous_const.mul (continuous_apply 2)))
      ((continuous_const.mul (continuous_apply 1)).add (continuous_const.mul (continuous_apply 2))))
    (fun p => by simp [F, mk3_eta])
  have heq : F 1 = fun p => mk3 (p 0) (p 2) (-p 1) := by
    funext p
    apply mk3_ext
    · rfl
    · simp [F, mk3_one, Real.cos_pi_div_two, Real.sin_pi_div_two]
    · simp [F, mk3_two, Real.cos_pi_div_two, Real.sin_pi_div_two]
  rwa [heq] at h1

/-- Horizontal shear in `x` depending on `y`: `(x, y, z) ↦ (x - f(y), y, z)`. -/
private lemma iso_xShearY (A : Set (Fin 3 → ℝ)) (f : ℝ → ℝ) (hf : Continuous f) :
    AmbientIsotopic A ((fun p => mk3 (p 0 - f (p 1)) (p 1) (p 2)) '' A) := by
  let F : unitInterval → (Fin 3 → ℝ) → (Fin 3 → ℝ) :=
    fun t p => mk3 (p 0 - (t : ℝ) * f (p 1)) (p 1) (p 2)
  let G : unitInterval → (Fin 3 → ℝ) → (Fin 3 → ℝ) :=
    fun t p => mk3 (p 0 + (t : ℝ) * f (p 1)) (p 1) (p 2)
  have h1 := ambient_of_family A F G
    (fun t p => by simp [F, G, mk3_zero, mk3_one, mk3_two, mk3_eta])
    (fun t p => by simp [F, G, mk3_zero, mk3_one, mk3_two, mk3_eta])
    (continuous_mk3
      (((continuous_apply 0).comp continuous_snd).sub
        ((continuous_subtype_val.comp continuous_fst).mul (hf.comp ((continuous_apply 1).comp continuous_snd))))
      ((continuous_apply 1).comp continuous_snd)
      ((continuous_apply 2).comp continuous_snd))
    (fun t => continuous_mk3
      ((continuous_apply 0).add (continuous_const.mul (hf.comp (continuous_apply 1))))
      (continuous_apply 1) (continuous_apply 2))
    (fun p => by simp [F, mk3_eta])
  simpa [F] using h1

/-- Rotate by `-π/4` and scale `(x, y)` by `√2`: `(x, y, z) ↦ (x + y, y - x, z)`. -/
private lemma iso_diamondToSquare (A : Set (Fin 3 → ℝ)) :
    AmbientIsotopic A ((fun p => mk3 (p 0 + p 1) (p 1 - p 0) (p 2)) '' A) := by
  let s : unitInterval → ℝ := fun t => (1 - (t : ℝ)) + (t : ℝ) * Real.sqrt 2
  have hs_pos : ∀ t, 0 < s t := fun t => by
    have ht0 : (0 : ℝ) ≤ t := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    have hsq : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    rcases ht0.eq_or_lt with h | h
    · simp [s, ← h]
    · nlinarith
  let F : unitInterval → (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun t p =>
    let a := (t : ℝ) * (Real.pi / 4)
    mk3 (s t * (Real.cos a * p 0 + Real.sin a * p 1))
        (s t * (-Real.sin a * p 0 + Real.cos a * p 1)) (p 2)
  let G : unitInterval → (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun t p =>
    let a := (t : ℝ) * (Real.pi / 4)
    mk3 ((Real.cos a * p 0 - Real.sin a * p 1) / s t)
        ((Real.sin a * p 0 + Real.cos a * p 1) / s t) (p 2)
  have hs_c : Continuous (fun q : unitInterval × (Fin 3 → ℝ) => s q.1) :=
    (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).add
      ((continuous_subtype_val.comp continuous_fst).mul continuous_const)
  have ha : Continuous (fun q : unitInterval × (Fin 3 → ℝ) => (q.1 : ℝ) * (Real.pi / 4)) :=
    (continuous_subtype_val.comp continuous_fst).mul continuous_const
  have h1 := ambient_of_family A F G
    (fun t p => by
      have hcs := Real.cos_sq_add_sin_sq ((t : ℝ) * Real.pi / 4)
      have hsp := (hs_pos t).ne'
      apply mk3_ext
      · simp only [F, G, mk3_zero, mk3_one]
        field_simp [hsp]; linear_combination p 0 * hcs
      · simp only [F, G, mk3_zero, mk3_one]
        field_simp [hsp]; linear_combination p 1 * hcs
      · rfl)
    (fun t p => by
      have hcs := Real.cos_sq_add_sin_sq ((t : ℝ) * Real.pi / 4)
      have hsp := (hs_pos t).ne'
      apply mk3_ext
      · simp only [F, G, mk3_zero, mk3_one]
        field_simp [hsp]; linear_combination p 0 * hcs
      · simp only [F, G, mk3_zero, mk3_one]
        field_simp [hsp]; linear_combination p 1 * hcs
      · rfl)
    (continuous_mk3
      (hs_c.mul (((Real.continuous_cos.comp ha).mul ((continuous_apply 0).comp continuous_snd)).add
        ((Real.continuous_sin.comp ha).mul ((continuous_apply 1).comp continuous_snd))))
      (hs_c.mul ((((Real.continuous_sin.comp ha).neg).mul ((continuous_apply 0).comp continuous_snd)).add
        ((Real.continuous_cos.comp ha).mul ((continuous_apply 1).comp continuous_snd))))
      ((continuous_apply 2).comp continuous_snd))
    (fun t => continuous_mk3
      (((continuous_const.mul (continuous_apply 0)).sub (continuous_const.mul (continuous_apply 1))).div_const _)
      (((continuous_const.mul (continuous_apply 0)).add (continuous_const.mul (continuous_apply 1))).div_const _)
      (continuous_apply 2))
    (fun p => by simp [F, s, mk3_eta])
  have heq : F 1 = fun p => mk3 (p 0 + p 1) (p 1 - p 0) (p 2) := by
    have hsq : Real.sqrt 2 * (Real.sqrt 2 / 2) = 1 := by
      have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      linarith
    funext p
    apply mk3_ext
    · simp only [F, s, mk3_zero, Set.Icc.coe_one, sub_self, zero_add, one_mul,
        Real.cos_pi_div_four, Real.sin_pi_div_four]
      linear_combination (p 0 + p 1) * hsq
    · simp only [F, s, mk3_one, Set.Icc.coe_one, sub_self, zero_add, one_mul,
        Real.cos_pi_div_four, Real.sin_pi_div_four]
      linear_combination (p 1 - p 0) * hsq
    · rfl
  rwa [heq] at h1

/-- 1D tent bump supported on `[-1/4, 1/4]`. -/
private def tent (r : ℝ) : ℝ := max 0 (1 - 4 * |r|)

private lemma continuous_tent : Continuous tent :=
  continuous_const.max (continuous_const.sub (continuous_const.mul continuous_abs))

private lemma tent_nonneg (r : ℝ) : 0 ≤ tent r := le_max_left _ _

private lemma tent_le_one (r : ℝ) : tent r ≤ 1 := by
  unfold tent
  exact max_le (by norm_num) (by linarith [abs_nonneg r])

private lemma tent_zero : tent 0 = 1 := by
  simp [tent]

private lemma tent_eq_zero_of_abs_ge {r : ℝ} (h : 1 / 4 ≤ |r|) : tent r = 0 := by
  unfold tent
  exact max_eq_left (by linarith)

/-- Local vertical affine rescaling supported in `B_∞(q, 1/4) × ℝ`, moving
`(q, z_lo) ↦ (q, w_lo)` and `(q, z_hi) ↦ (q, w_hi)` when `z_lo < z_hi` and `w_lo < w_hi`. -/
private lemma iso_crossAffine (A : Set (Fin 3 → ℝ)) (q0 q1 z_lo z_hi w_lo w_hi : ℝ)
    (hz : z_lo < z_hi) (hw : w_lo < w_hi) :
    let k := (w_hi - w_lo) / (z_hi - z_lo)
    let φ : (Fin 3 → ℝ) → ℝ := fun p => tent (p 0 - q0) * tent (p 1 - q1)
    let ψ : ℝ → ℝ := fun z => w_lo + k * (z - z_lo)
    AmbientIsotopic A ((fun p => mk3 (p 0) (p 1) ((1 - φ p) * p 2 + φ p * ψ (p 2))) '' A) := by
  intro k φ ψ
  have hk : 0 < k := div_pos (sub_pos.mpr hw) (sub_pos.mpr hz)
  have hφ_c : Continuous φ :=
    (continuous_tent.comp ((continuous_apply 0).sub continuous_const)).mul
      (continuous_tent.comp ((continuous_apply 1).sub continuous_const))
  have hφ_bounds : ∀ p, 0 ≤ φ p ∧ φ p ≤ 1 := fun p =>
    ⟨mul_nonneg (tent_nonneg _) (tent_nonneg _),
      mul_le_one₀ (tent_le_one _) (tent_nonneg _) (tent_le_one _)⟩
  let α : unitInterval → (Fin 3 → ℝ) → ℝ := fun t p => (t : ℝ) * φ p
  let sl : unitInterval → (Fin 3 → ℝ) → ℝ := fun t p => (1 - α t p) + α t p * k
  have hsl_pos : ∀ t p, 0 < sl t p := fun t p => by
    have hα0 : 0 ≤ α t p := mul_nonneg t.2.1 (hφ_bounds p).1
    have hα1 : α t p ≤ 1 := mul_le_one₀ t.2.2 (hφ_bounds p).1 (hφ_bounds p).2
    rcases hα0.eq_or_lt with h | h
    · simp [sl, ← h]
    · have : 0 < α t p * k := mul_pos h hk
      linarith
  let F : unitInterval → (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun t p =>
    mk3 (p 0) (p 1) ((1 - α t p) * p 2 + α t p * ψ (p 2))
  let G : unitInterval → (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun t p =>
    mk3 (p 0) (p 1) ((p 2 - α t p * (w_lo - k * z_lo)) / sl t p)
  have hα_c : Continuous (fun q : unitInterval × (Fin 3 → ℝ) => α q.1 q.2) :=
    (continuous_subtype_val.comp continuous_fst).mul (hφ_c.comp continuous_snd)
  have hψ_c : Continuous ψ :=
    continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))
  have hα_mk : ∀ t p z, α t (mk3 (p 0) (p 1) z) = α t p := fun t p z => by
    simp [α, φ, mk3_zero, mk3_one]
  have hsl_mk : ∀ t p z, sl t (mk3 (p 0) (p 1) z) = sl t p := fun t p z => by
    simp [sl, hα_mk]
  have h1 := ambient_of_family A F G
    (fun t p => by
      have hsp := (hsl_pos t p).ne'
      apply mk3_ext
      · rfl
      · rfl
      · simp only [F, G, mk3_two, hα_mk, ψ]
        have hlin : (1 - α t p) * ((p 2 - α t p * (w_lo - k * z_lo)) / sl t p) +
            α t p * (w_lo + k * ((p 2 - α t p * (w_lo - k * z_lo)) / sl t p - z_lo)) =
            sl t p * ((p 2 - α t p * (w_lo - k * z_lo)) / sl t p) + α t p * (w_lo - k * z_lo) := by
          simp only [sl]; ring
        rw [hlin, mul_div_cancel₀ _ hsp]; ring)
    (fun t p => by
      have hsp := (hsl_pos t p).ne'
      apply mk3_ext
      · rfl
      · rfl
      · simp only [F, G, mk3_two, hα_mk, hsl_mk, ψ]
        have hlin : (1 - α t p) * p 2 + α t p * (w_lo + k * (p 2 - z_lo)) -
            α t p * (w_lo - k * z_lo) = sl t p * p 2 := by
          simp only [sl]; ring
        rw [hlin]; exact mul_div_cancel_left₀ _ hsp)
    (continuous_mk3
      ((continuous_apply 0).comp continuous_snd)
      ((continuous_apply 1).comp continuous_snd)
      (((continuous_const.sub hα_c).mul ((continuous_apply 2).comp continuous_snd)).add
        (hα_c.mul (hψ_c.comp ((continuous_apply 2).comp continuous_snd)))))
    (fun t =>
      have hαt : Continuous (α t) := continuous_const.mul hφ_c
      have hslt : Continuous (sl t) := (continuous_const.sub hαt).add (hαt.mul continuous_const)
      continuous_mk3
        (continuous_apply 0) (continuous_apply 1)
        (((continuous_apply 2).sub (hαt.mul continuous_const)).div hslt (fun p => (hsl_pos t p).ne')))
    (fun p => by simp [F, α, mk3_eta])
  simpa [F, α] using h1

/-- 1D piecewise-linear tent displacement `u ↦ u + α · tent u` and its explicit inverse for `|α| ≤ 1/8`. -/
private def tentFwd (α u : ℝ) : ℝ := u + α * tent u

private noncomputable def tentInv (α v : ℝ) : ℝ :=
  if v ≤ -1 / 4 then v
  else if v ≤ α then (v - α) / (1 + 4 * α)
  else if v ≤ 1 / 4 then (v - α) / (1 - 4 * α)
  else v

private lemma tentInv_tentFwd {α u : ℝ} (hα : |α| ≤ 1 / 8) : tentInv α (tentFwd α u) = u := by
  have h1 : 0 < 1 + 4 * α := by linarith [(abs_le.mp hα).1]
  have h2 : 0 < 1 - 4 * α := by linarith [(abs_le.mp hα).2]
  have hα1 : -1 / 4 < α := by linarith [(abs_le.mp hα).1]
  have hα2 : α < 1 / 4 := by linarith [(abs_le.mp hα).2]
  unfold tentFwd tentInv tent
  rcases le_or_gt u (-1 / 4) with hu1 | hu1
  · have habs : |u| = -u := abs_of_nonpos (by linarith)
    have hm : max (0 : ℝ) (1 - 4 * |u|) = 0 := max_eq_left (by linarith)
    rw [hm, mul_zero, add_zero, if_pos hu1]
  rcases le_or_gt u 0 with hu2 | hu2
  · have habs : |u| = -u := abs_of_nonpos hu2
    have hm : max (0 : ℝ) (1 - 4 * |u|) = 1 + 4 * u := by
      rw [habs, max_eq_right (by linarith)]; ring
    rw [hm]
    have hv1 : ¬ (u + α * (1 + 4 * u) ≤ -1 / 4) := by nlinarith
    have hv2 : u + α * (1 + 4 * u) ≤ α := by nlinarith
    rw [if_neg hv1, if_pos hv2]
    exact (div_eq_iff h1.ne').mpr (by ring)
  rcases le_or_gt u (1 / 4) with hu3 | hu3
  · have habs : |u| = u := abs_of_pos hu2
    have hm : max (0 : ℝ) (1 - 4 * |u|) = 1 - 4 * u := by
      rw [habs, max_eq_right (by linarith)]
    rw [hm]
    have hv1 : ¬ (u + α * (1 - 4 * u) ≤ -1 / 4) := by nlinarith
    have hv2 : ¬ (u + α * (1 - 4 * u) ≤ α) := by nlinarith
    have hv3 : u + α * (1 - 4 * u) ≤ 1 / 4 := by nlinarith
    rw [if_neg hv1, if_neg hv2, if_pos hv3]
    exact (div_eq_iff h2.ne').mpr (by ring)
  · have habs : |u| = u := abs_of_pos (by linarith)
    have hm : max (0 : ℝ) (1 - 4 * |u|) = 0 := max_eq_left (by linarith)
    rw [hm, mul_zero, add_zero]
    rw [if_neg (by linarith), if_neg (by linarith), if_neg (by linarith)]

private lemma tentFwd_tentInv {α v : ℝ} (hα : |α| ≤ 1 / 8) : tentFwd α (tentInv α v) = v := by
  have h1 : 0 < 1 + 4 * α := by linarith [(abs_le.mp hα).1]
  have h2 : 0 < 1 - 4 * α := by linarith [(abs_le.mp hα).2]
  have hα1 : -1 / 4 < α := by linarith [(abs_le.mp hα).1]
  have hα2 : α < 1 / 4 := by linarith [(abs_le.mp hα).2]
  unfold tentFwd tentInv tent
  split_ifs with hv1 hv2 hv3
  · have habs : |v| = -v := abs_of_nonpos (by linarith)
    rw [habs, max_eq_left (by linarith), mul_zero, add_zero]
  · set u := (v - α) / (1 + 4 * α)
    have hu_lo : -1 / 4 < u := by
      rw [lt_div_iff₀ h1]; linarith
    have hu_hi : u ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) h1.le
    have habs : |u| = -u := abs_of_nonpos hu_hi
    rw [habs, max_eq_right (by linarith)]
    have hmul : (1 + 4 * α) * u = v - α := mul_div_cancel₀ _ h1.ne'
    linarith
  · set u := (v - α) / (1 - 4 * α)
    have hu_lo : 0 < u := div_pos (by linarith) h2
    have hu_hi : u ≤ 1 / 4 := by
      rw [div_le_iff₀ h2]; linarith
    have habs : |u| = u := abs_of_pos hu_lo
    rw [habs, max_eq_right (by linarith)]
    have hmul : (1 - 4 * α) * u = v - α := mul_div_cancel₀ _ h2.ne'
    linarith
  · have habs : |v| = v := abs_of_pos (by linarith)
    rw [habs, max_eq_left (by linarith), mul_zero, add_zero]

private lemma continuous_tentInv_of_bound {α : (Fin 3 → ℝ) → ℝ} (hα_c : Continuous α)
    (hα : ∀ p, |α p| ≤ 1 / 8) (v : (Fin 3 → ℝ) → ℝ) (hv_c : Continuous v) :
    Continuous (fun p => tentInv (α p) (v p)) := by
  have h1 : ∀ p, 1 + 4 * α p ≠ 0 := fun p => by linarith [(abs_le.mp (hα p)).1]
  have h2 : ∀ p, 1 - 4 * α p ≠ 0 := fun p => by linarith [(abs_le.mp (hα p)).2]
  have hc1 : Continuous (fun p => (v p - α p) / (1 + 4 * α p)) :=
    (hv_c.sub hα_c).div (continuous_const.add (continuous_const.mul hα_c)) h1
  have hc2 : Continuous (fun p => (v p - α p) / (1 - 4 * α p)) :=
    (hv_c.sub hα_c).div (continuous_const.sub (continuous_const.mul hα_c)) h2
  have hb3 : Continuous (fun p => if v p ≤ 1 / 4 then (v p - α p) / (1 - 4 * α p) else v p) := by
    refine Continuous.if_le hc2 hv_c hv_c continuous_const fun p hp => ?_
    rw [hp]; exact (div_eq_iff (h2 p)).mpr (by ring)
  have hb2 : Continuous (fun p => if v p ≤ α p then (v p - α p) / (1 + 4 * α p)
      else if v p ≤ 1 / 4 then (v p - α p) / (1 - 4 * α p) else v p) := by
    refine Continuous.if_le hc1 hb3 hv_c hα_c fun p hp => ?_
    have hα2 : α p ≤ 1 / 4 := by linarith [(abs_le.mp (hα p)).2]
    rw [hp, if_pos hα2]; simp
  refine Continuous.if_le hv_c hb2 hv_c continuous_const fun p hp => ?_
  have hα1 : -1 / 4 < α p := by linarith [(abs_le.mp (hα p)).1]
  rw [hp, if_pos hα1.le]; exact (eq_div_iff (h1 p)).mpr (by ring)

/-- Local 1D tent tilt along axis `0` (`x`-direction) or axis `1` (`y`-direction). -/
private lemma iso_tentTiltX (A : Set (Fin 3 → ℝ)) (q0 q1 : ℝ) (c : ℝ → ℝ)
    (hc : Continuous c) (hcb : ∀ z, |c z| ≤ 1 / 8) :
    AmbientIsotopic A ((fun p =>
      mk3 (p 0 + c (p 2) * tent (p 1 - q1) * tent (p 0 - q0)) (p 1) (p 2)) '' A) := by
  let α : unitInterval → (Fin 3 → ℝ) → ℝ := fun t p => (t : ℝ) * c (p 2) * tent (p 1 - q1)
  have hα_b : ∀ t p, |α t p| ≤ 1 / 8 := fun t p => by
    have h1 : |(t : ℝ)| ≤ 1 := by rw [abs_of_nonneg t.2.1]; exact t.2.2
    have h2 : |c (p 2)| ≤ 1 / 8 := hcb (p 2)
    have h3 : |tent (p 1 - q1)| ≤ 1 := by rw [abs_of_nonneg (tent_nonneg _)]; exact tent_le_one _
    calc |α t p| = |(t : ℝ)| * |c (p 2)| * |tent (p 1 - q1)| := by simp [α, abs_mul]
      _ ≤ 1 * (1 / 8) * 1 := by
        apply mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one) h3 (abs_nonneg _) (by norm_num)
      _ = 1 / 8 := by norm_num
  have hα_mk : ∀ t p x, α t (mk3 x (p 1) (p 2)) = α t p := fun t p x => by
    simp [α, mk3_one, mk3_two]
  let F : unitInterval → (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun t p =>
    mk3 (q0 + tentFwd (α t p) (p 0 - q0)) (p 1) (p 2)
  let G : unitInterval → (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun t p =>
    mk3 (q0 + tentInv (α t p) (p 0 - q0)) (p 1) (p 2)
  have hα_c : Continuous (fun q : unitInterval × (Fin 3 → ℝ) => α q.1 q.2) :=
    ((continuous_subtype_val.comp continuous_fst).mul (hc.comp ((continuous_apply 2).comp continuous_snd))).mul
      (continuous_tent.comp (((continuous_apply 1).comp continuous_snd).sub continuous_const))
  have h1 := ambient_of_family A F G
    (fun t p => by
      apply mk3_ext
      · simp only [F, G, mk3_zero, hα_mk, add_sub_cancel_left]
        rw [tentFwd_tentInv (hα_b t p)]; ring
      · rfl
      · rfl)
    (fun t p => by
      apply mk3_ext
      · simp only [F, G, mk3_zero, hα_mk, add_sub_cancel_left]
        rw [tentInv_tentFwd (hα_b t p)]; ring
      · rfl
      · rfl)
    (continuous_mk3
      (continuous_const.add
        ((((continuous_apply 0).comp continuous_snd).sub continuous_const).add
          (hα_c.mul (continuous_tent.comp (((continuous_apply 0).comp continuous_snd).sub continuous_const)))))
      ((continuous_apply 1).comp continuous_snd)
      ((continuous_apply 2).comp continuous_snd))
    (fun t =>
      have hαt : Continuous (α t) := hα_c.comp (continuous_const.prodMk continuous_id)
      continuous_mk3
        (continuous_const.add
          (continuous_tentInv_of_bound hαt (hα_b t) (fun p => p 0 - q0)
            ((continuous_apply 0).sub continuous_const)))
        (continuous_apply 1) (continuous_apply 2))
    (fun p => by simp [F, tentFwd, α, mk3_eta])
  have heq : F 1 = fun p => mk3 (p 0 + c (p 2) * tent (p 1 - q1) * tent (p 0 - q0)) (p 1) (p 2) := by
    funext p
    apply mk3_ext
    · simp only [F, tentFwd, α, mk3_zero, Set.Icc.coe_one, one_mul]; ring
    · rfl
    · rfl
  rwa [heq] at h1

private lemma iso_tentTiltY (A : Set (Fin 3 → ℝ)) (q0 q1 : ℝ) (c : ℝ → ℝ)
    (hc : Continuous c) (hcb : ∀ z, |c z| ≤ 1 / 8) :
    AmbientIsotopic A ((fun p =>
      mk3 (p 0) (p 1 + c (p 2) * tent (p 0 - q0) * tent (p 1 - q1)) (p 2)) '' A) := by
  let α : unitInterval → (Fin 3 → ℝ) → ℝ := fun t p => (t : ℝ) * c (p 2) * tent (p 0 - q0)
  have hα_b : ∀ t p, |α t p| ≤ 1 / 8 := fun t p => by
    have h1 : |(t : ℝ)| ≤ 1 := by rw [abs_of_nonneg t.2.1]; exact t.2.2
    have h2 : |c (p 2)| ≤ 1 / 8 := hcb (p 2)
    have h3 : |tent (p 0 - q0)| ≤ 1 := by rw [abs_of_nonneg (tent_nonneg _)]; exact tent_le_one _
    calc |α t p| = |(t : ℝ)| * |c (p 2)| * |tent (p 0 - q0)| := by simp [α, abs_mul]
      _ ≤ 1 * (1 / 8) * 1 := by
        apply mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one) h3 (abs_nonneg _) (by norm_num)
      _ = 1 / 8 := by norm_num
  have hα_mk : ∀ t p y, α t (mk3 (p 0) y (p 2)) = α t p := fun t p y => by
    simp [α, mk3_zero, mk3_two]
  let F : unitInterval → (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun t p =>
    mk3 (p 0) (q1 + tentFwd (α t p) (p 1 - q1)) (p 2)
  let G : unitInterval → (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun t p =>
    mk3 (p 0) (q1 + tentInv (α t p) (p 1 - q1)) (p 2)
  have hα_c : Continuous (fun q : unitInterval × (Fin 3 → ℝ) => α q.1 q.2) :=
    ((continuous_subtype_val.comp continuous_fst).mul (hc.comp ((continuous_apply 2).comp continuous_snd))).mul
      (continuous_tent.comp (((continuous_apply 0).comp continuous_snd).sub continuous_const))
  have h1 := ambient_of_family A F G
    (fun t p => by
      apply mk3_ext
      · rfl
      · simp only [F, G, mk3_one, hα_mk, add_sub_cancel_left]
        rw [tentFwd_tentInv (hα_b t p)]; ring
      · rfl)
    (fun t p => by
      apply mk3_ext
      · rfl
      · simp only [F, G, mk3_one, hα_mk, add_sub_cancel_left]
        rw [tentInv_tentFwd (hα_b t p)]; ring
      · rfl)
    (continuous_mk3
      ((continuous_apply 0).comp continuous_snd)
      (continuous_const.add
        ((((continuous_apply 1).comp continuous_snd).sub continuous_const).add
          (hα_c.mul (continuous_tent.comp (((continuous_apply 1).comp continuous_snd).sub continuous_const)))))
      ((continuous_apply 2).comp continuous_snd))
    (fun t =>
      have hαt : Continuous (α t) := hα_c.comp (continuous_const.prodMk continuous_id)
      continuous_mk3
        (continuous_apply 0)
        (continuous_const.add
          (continuous_tentInv_of_bound hαt (hα_b t) (fun p => p 1 - q1)
            ((continuous_apply 1).sub continuous_const)))
        (continuous_apply 2))
    (fun p => by simp [F, tentFwd, α, mk3_eta])
  have heq : F 1 = fun p => mk3 (p 0) (p 1 + c (p 2) * tent (p 0 - q0) * tent (p 1 - q1)) (p 2) := by
    funext p
    apply mk3_ext
    · rfl
    · simp only [F, tentFwd, α, mk3_one, Set.Icc.coe_one, one_mul]; ring
    · rfl
  rwa [heq] at h1

/-! ### Section 3: Continuous angle lift and two-arc descending curve to `curve square` -/

private lemma exists_continuous_angle_lift {a b : ℝ} (hab : a < b) (u : ℝ → ℂ)
    (hu_c : ContinuousOn u (Icc a b)) (hu_n : ∀ z ∈ Icc a b, ‖u z‖ = 1) :
    ∃ θ : ℝ → ℝ, Continuous θ ∧
      ∀ z ∈ Icc a b, Complex.exp ((θ z : ℂ) * Complex.I) = u z := by
  have huc : UniformContinuousOn u (Icc a b) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hu_c
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hδu⟩ := huc 1 zero_lt_one
  obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / δ)
  have hNpos : 0 < N := by
    by_contra! h0
    have hN0 : N = 0 := by omega
    rw [hN0, Nat.cast_zero] at hN
    have : 0 < (b - a) / δ := div_pos (sub_pos.mpr hab) hδ
    linarith
  have hstep : (b - a) / (N : ℝ) < δ := by
    have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
    exact (div_lt_iff₀ hN').mpr ((div_lt_iff₀ hδ).mp hN |> fun h => by linarith)
  let pt : ℕ → ℝ := fun k => a + (k : ℝ) * ((b - a) / (N : ℝ))
  have hpt_mem : ∀ k ≤ N, pt k ∈ Icc a b := fun k hk => by
    have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
    have hk' : (k : ℝ) ≤ N := Nat.cast_le.mpr hk
    constructor
    · simp only [pt]; have : 0 ≤ (k : ℝ) * ((b - a) / N) := by positivity
      linarith
    · simp only [pt]
      have : (k : ℝ) * ((b - a) / N) ≤ (N : ℝ) * ((b - a) / N) :=
        mul_le_mul_of_nonneg_right hk' (by positivity)
      rw [mul_div_cancel₀ _ hN'.ne'] at this
      linarith
  have hpt0 : pt 0 = a := by simp [pt]
  have hptN : pt N = b := by
    have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
    simp [pt, mul_div_cancel₀ _ hN']
  have hstep_re : ∀ k < N, ∀ z ∈ Icc (pt k) (pt (k + 1)),
      0 < (u z / u (pt k)).re ∧ u z / u (pt k) ≠ 0 := fun k hk z hz => by
    have hzk : z ∈ Icc a b := ⟨(hpt_mem k (by omega)).1.trans hz.1, hz.2.trans (hpt_mem (k + 1) (by omega)).2⟩
    have hpk : pt k ∈ Icc a b := hpt_mem k (by omega)
    have hdist : dist z (pt k) < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hz.1)]
      have hdiff : pt (k + 1) - pt k = (b - a) / (N : ℝ) := by
        simp only [pt, Nat.cast_add, Nat.cast_one]; ring
      linarith [hz.2]
    have hdu : ‖u z - u (pt k)‖ < 1 := by
      simpa [dist_eq_norm] using hδu z hzk (pt k) hpk hdist
    have hnu : ‖u (pt k)‖ = 1 := hu_n (pt k) hpk
    have hunz : u (pt k) ≠ 0 := by intro h; rw [h, norm_zero] at hnu; norm_num at hnu
    have hdiv1 : ‖u z / u (pt k) - 1‖ < 1 := by
      rw [show u z / u (pt k) - 1 = (u z - u (pt k)) / u (pt k) by field_simp [hunz],
        norm_div, hnu, div_one]
      exact hdu
    have hre_sub : |(u z / u (pt k) - 1).re| < 1 :=
      (Complex.abs_re_le_norm _).trans_lt hdiv1
    have hre : 0 < (u z / u (pt k)).re := by
      simp only [Complex.sub_re, Complex.one_re] at hre_sub
      linarith [(abs_lt.mp hre_sub).1]
    exact ⟨hre, fun h => by rw [h, Complex.zero_re] at hre; exact lt_irrefl 0 hre⟩
  -- Build continuous lift inductively on `[a, pt k]` for `k ≤ N`
  have hbuild : ∀ k ≤ N, ∃ θ : ℝ → ℝ, ContinuousOn θ (Icc a (pt k)) ∧
      ∀ z ∈ Icc a (pt k), Complex.exp ((θ z : ℂ) * Complex.I) = u z := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨fun _ => Complex.arg (u a), continuousOn_const, fun z hz => ?_⟩
      rw [hpt0] at hz
      have hza : z = a := le_antisymm hz.2 hz.1
      rw [hza]
      have hna := hu_n a ⟨le_rfl, hab.le⟩
      have hexp := Complex.norm_mul_exp_arg_mul_I (u a)
      rw [hna, Complex.ofReal_one, one_mul] at hexp
      exact hexp
    | succ k ih =>
      obtain ⟨θ₀, hθ₀_c, hθ₀_e⟩ := ih (by omega)
      let θ₁ : ℝ → ℝ := fun z =>
        if z ≤ pt k then θ₀ z else θ₀ (pt k) + Complex.arg (u z / u (pt k))
      have hseg_c : ContinuousOn (fun z => θ₀ (pt k) + Complex.arg (u z / u (pt k)))
          (Icc (pt k) (pt (k + 1))) := by
        refine continuousOn_const.add ?_
        intro z hz
        have hre := (hstep_re k (by omega) z hz).1
        have hslit : u z / u (pt k) ∈ Complex.slitPlane :=
          Complex.mem_slitPlane_iff.mpr (.inl hre)
        have hzk : Icc (pt k) (pt (k + 1)) ⊆ Icc a b :=
          Icc_subset_Icc (hpt_mem k (by omega)).1 (hpt_mem (k + 1) (by omega)).2
        have hdiv_c : ContinuousWithinAt (fun w => u w / u (pt k)) (Icc (pt k) (pt (k + 1))) z :=
          (hu_c.mono hzk z hz).div_const _
        exact (Complex.continuousAt_arg hslit).comp_continuousWithinAt
          (f := fun w => u w / u (pt k)) hdiv_c
      have hpt_le : a ≤ pt k := (hpt_mem k (by omega)).1
      have hpt_step : pt k ≤ pt (k + 1) := by
        simp only [pt, Nat.cast_add, Nat.cast_one]
        have : 0 ≤ (b - a) / (N : ℝ) := by positivity
        linarith
      have hagree : θ₀ (pt k) = θ₀ (pt k) + Complex.arg (u (pt k) / u (pt k)) := by
        have hnu := hu_n (pt k) (hpt_mem k (by omega))
        have hunz : u (pt k) ≠ 0 := by intro h; rw [h, norm_zero] at hnu; norm_num at hnu
        rw [div_self hunz, Complex.arg_one, add_zero]
      have hθ₁_c : ContinuousOn θ₁ (Icc a (pt (k + 1))) := by
        have hsub : Icc a (pt (k + 1)) = Icc a (pt k) ∪ Icc (pt k) (pt (k + 1)) :=
          (Icc_union_Icc_eq_Icc hpt_le hpt_step).symm
        rw [hsub]
        refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
        · exact hθ₀_c.congr fun z hz => if_pos hz.2
        · refine hseg_c.congr fun z hz => ?_
          by_cases hle : z ≤ pt k
          · have hze : z = pt k := le_antisymm hle hz.1
            subst hze
            simp only [θ₁, if_pos le_rfl]
            exact hagree
          · exact if_neg hle
      refine ⟨θ₁, hθ₁_c, fun z hz => ?_⟩
      by_cases hle : z ≤ pt k
      · simp only [θ₁, if_pos hle]
        exact hθ₀_e z ⟨hz.1, hle⟩
      · simp only [θ₁, if_neg hle]
        have hzk : z ∈ Icc a b := ⟨hz.1, hz.2.trans (hpt_mem (k + 1) (by omega)).2⟩
        have hpk : pt k ∈ Icc a b := hpt_mem k (by omega)
        have hnu_k := hu_n (pt k) hpk
        have hunz : u (pt k) ≠ 0 := by intro h; rw [h, norm_zero] at hnu_k; norm_num at hnu_k
        have hndiv : ‖u z / u (pt k)‖ = 1 := by rw [norm_div, hu_n z hzk, hnu_k, div_one]
        have hexp_arg : Complex.exp ((Complex.arg (u z / u (pt k)) : ℂ) * Complex.I) =
            u z / u (pt k) := by
          have h := Complex.norm_mul_exp_arg_mul_I (u z / u (pt k))
          rw [hndiv, Complex.ofReal_one, one_mul] at h
          exact h
        rw [Complex.ofReal_add, add_mul, Complex.exp_add,
          hθ₀_e (pt k) ⟨hpt_le, le_rfl⟩, hexp_arg, mul_div_cancel₀ _ hunz]
  obtain ⟨θ₀, hθ₀_c, hθ₀_e⟩ := hbuild N le_rfl
  rw [hptN] at hθ₀_c hθ₀_e
  let cl : ℝ → ℝ := fun z => max a (min b z)
  have hcl_c : Continuous cl := continuous_const.max (continuous_const.min continuous_id)
  have hcl_mem : ∀ z, cl z ∈ Icc a b := fun z =>
    ⟨le_max_left _ _, max_le hab.le (min_le_left _ _)⟩
  have hcl_id : ∀ z ∈ Icc a b, cl z = z := fun z hz => by
    simp [cl, min_eq_right hz.2, max_eq_right hz.1]
  refine ⟨fun z => θ₀ (cl z), hθ₀_c.comp_continuous hcl_c hcl_mem, fun z hz => ?_⟩
  dsimp only
  rw [hcl_id z hz]
  exact hθ₀_e z hz

/-- The explicit set of `curve square` in `ℝ³`. -/
private lemma curve_square_eq :
    curve square =
      ({p : Fin 3 → ℝ | p 2 = 0 ∧
        ((p 0 ∈ Icc 0 1 ∧ (p 1 = 0 ∨ p 1 = 1)) ∨
         (p 1 ∈ Icc 0 1 ∧ (p 0 = 0 ∨ p 0 = 1)))}) := by
  have hsq : ∀ (i : Fin 4) (k : Fin 3), (square i k : ℝ) =
      match i, k with
      | 0, 0 => 0 | 0, 1 => 0 | 0, 2 => 0
      | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 0
      | 2, 0 => 1 | 2, 1 => 1 | 2, 2 => 0
      | 3, 0 => 0 | 3, 1 => 1 | 3, 2 => 0 := by
    intro i k; fin_cases i <;> fin_cases k <;> simp [square]
  have hrot : ∀ (i : Fin 4), finRotate 4 i =
      match i with
      | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 0 := by
    intro i; fin_cases i <;> decide
  ext p
  simp only [curve, Set.mem_iUnion, Set.mem_ofPred_eq, segment_eq_image, Set.mem_image]
  constructor
  · rintro ⟨i, t, ht, hp⟩
    have h0 := congrFun hp 0
    have h1 := congrFun hp 1
    have h2 := congrFun hp 2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h0 h1 h2
    fin_cases i
    · change (1 - t) * (square 0 0 : ℝ) + t * (square (finRotate 4 0) 0 : ℝ) = p 0 at h0
      change (1 - t) * (square 0 1 : ℝ) + t * (square (finRotate 4 0) 1 : ℝ) = p 1 at h1
      change (1 - t) * (square 0 2 : ℝ) + t * (square (finRotate 4 0) 2 : ℝ) = p 2 at h2
      simp only [hrot, hsq] at h0 h1 h2
      exact ⟨by linarith, .inl ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, .inl (by linarith)⟩⟩
    · change (1 - t) * (square 1 0 : ℝ) + t * (square (finRotate 4 1) 0 : ℝ) = p 0 at h0
      change (1 - t) * (square 1 1 : ℝ) + t * (square (finRotate 4 1) 1 : ℝ) = p 1 at h1
      change (1 - t) * (square 1 2 : ℝ) + t * (square (finRotate 4 1) 2 : ℝ) = p 2 at h2
      simp only [hrot, hsq] at h0 h1 h2
      exact ⟨by linarith, .inr ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, .inr (by linarith)⟩⟩
    · change (1 - t) * (square 2 0 : ℝ) + t * (square (finRotate 4 2) 0 : ℝ) = p 0 at h0
      change (1 - t) * (square 2 1 : ℝ) + t * (square (finRotate 4 2) 1 : ℝ) = p 1 at h1
      change (1 - t) * (square 2 2 : ℝ) + t * (square (finRotate 4 2) 2 : ℝ) = p 2 at h2
      simp only [hrot, hsq] at h0 h1 h2
      exact ⟨by linarith, .inl ⟨⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩, .inr (by linarith)⟩⟩
    · change (1 - t) * (square 3 0 : ℝ) + t * (square (finRotate 4 3) 0 : ℝ) = p 0 at h0
      change (1 - t) * (square 3 1 : ℝ) + t * (square (finRotate 4 3) 1 : ℝ) = p 1 at h1
      change (1 - t) * (square 3 2 : ℝ) + t * (square (finRotate 4 3) 2 : ℝ) = p 2 at h2
      simp only [hrot, hsq] at h0 h1 h2
      exact ⟨by linarith, .inr ⟨⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩, .inl (by linarith)⟩⟩
  · rintro ⟨hz, (⟨hx, hy | hy⟩ | ⟨hy, hx | hx⟩)⟩
    · refine ⟨0, p 0, hx, ?_⟩
      apply mk3_ext <;> simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hrot, hsq] <;> linarith
    · refine ⟨2, 1 - p 0, ⟨by linarith [hx.2], by linarith [hx.1]⟩, ?_⟩
      apply mk3_ext <;> simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hrot, hsq] <;> linarith
    · refine ⟨3, 1 - p 1, ⟨by linarith [hy.2], by linarith [hy.1]⟩, ?_⟩
      apply mk3_ext <;> simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hrot, hsq] <;> linarith
    · refine ⟨1, p 1, hy, ?_⟩
      apply mk3_ext <;> simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hrot, hsq] <;> linarith

/-- Any two-arc curve `{ (P₁ z, z) } ∪ { (P₂ z, z) }` for `z ∈ [-M, 0]` (`3 ≤ M`)
with non-colliding interior and linear endpoint separation is ambient isotopic to `curve square`. -/
private lemma iso_twoArc_square {M : ℝ} (hM : 3 ≤ M)
    (P₁ P₂ : ℝ → ℝ × ℝ) (hP₁ : Continuous P₁) (hP₂ : Continuous P₂)
    (v_top v_bot : ℝ × ℝ) (hv_top : v_top ≠ 0) (hv_bot : v_bot ≠ 0)
    (hne : ∀ z ∈ Ioo (-M) 0, P₂ z ≠ P₁ z)
    (htop : ∀ z ∈ Icc (-1) 0, P₂ z - P₁ z = (-z) • v_top)
    (hbot : ∀ z ∈ Icc (-M) (-(M - 1)), P₂ z - P₁ z = (z + M) • v_bot) :
    let Γ : Set (Fin 3 → ℝ) :=
      (fun z => mk3 (P₁ z).1 (P₁ z).2 z) '' Icc (-M) 0 ∪
      (fun z => mk3 (P₂ z).1 (P₂ z).2 z) '' Icc (-M) 0
    AmbientIsotopic Γ (curve square) := by
  intro Γ
  have hMpos : 0 < M := by linarith
  -- Step 1: Slicewise translation by `-P₁ z`
  let Q : ℝ → ℝ × ℝ := fun z => P₂ z - P₁ z
  have hQ_c : Continuous Q := hP₂.sub hP₁
  let Γ₁ : Set (Fin 3 → ℝ) :=
    (fun z => mk3 0 0 z) '' Icc (-M) 0 ∪
    (fun z => mk3 (Q z).1 (Q z).2 z) '' Icc (-M) 0
  have hiso1 : AmbientIsotopic Γ Γ₁ := by
    have h := iso_xyTrans Γ P₁ hP₁
    convert h using 1
    ext p
    simp only [Γ, Γ₁, Set.image_union, Set.mem_union, Set.mem_image]
    constructor
    · rintro (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
      · left; exact ⟨mk3 (P₁ z).1 (P₁ z).2 z, ⟨z, hz, rfl⟩, by simp [mk3_zero, mk3_one, mk3_two]⟩
      · right; exact ⟨mk3 (P₂ z).1 (P₂ z).2 z, ⟨z, hz, rfl⟩, by simp [Q, mk3_zero, mk3_one, mk3_two]⟩
    · rintro (⟨_, ⟨z, hz, rfl⟩, rfl⟩ | ⟨_, ⟨z, hz, rfl⟩, rfl⟩)
      · left; exact ⟨z, hz, by simp [mk3_zero, mk3_one, mk3_two]⟩
      · right; exact ⟨z, hz, by simp [Q, mk3_zero, mk3_one, mk3_two]⟩
  -- Step 2: Unit complex direction `u(z)` and positive scaling `ratio(z)` on `[-M, 0]`
  let toC : ℝ × ℝ → ℂ := fun w => ⟨w.1, w.2⟩
  have htoC_c : Continuous toC := by
    have h : Continuous (fun w : ℝ × ℝ => (w.1 : ℂ) + (w.2 : ℂ) * Complex.I) :=
      (Complex.continuous_ofReal.comp continuous_fst).add
        ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
    convert h using 1
    funext w
    apply Complex.ext <;> simp [toC]
  have htoC_ne : ∀ {w : ℝ × ℝ}, w ≠ 0 → toC w ≠ 0 := fun {w} hw h => by
    apply hw
    ext
    · exact congrArg Complex.re h
    · exact congrArg Complex.im h
  have htoC_smul : ∀ (c : ℝ) (w : ℝ × ℝ), toC (c • w) = (c : ℂ) * toC w := fun c w => by
    apply Complex.ext <;> simp [toC]
  have hntop : 0 < ‖toC v_top‖ := norm_pos_iff.mpr (htoC_ne hv_top)
  have hnbot : 0 < ‖toC v_bot‖ := norm_pos_iff.mpr (htoC_ne hv_bot)
  have hQ_ne : ∀ z ∈ Ioo (-M) 0, toC (Q z) ≠ 0 := fun z hz =>
    htoC_ne (sub_ne_zero.mpr (hne z hz))
  let u : ℝ → ℂ := fun z =>
    if z ≤ -(M - 1) then toC v_bot / (‖toC v_bot‖ : ℂ)
    else if z ≤ -1 then toC (Q z) / (‖toC (Q z)‖ : ℂ)
    else toC v_top / (‖toC v_top‖ : ℂ)
  have hu_c : ContinuousOn u (Icc (-M) 0) := by
    have hsplit : Icc (-M) 0 = Icc (-M) (-(M - 1)) ∪ (Icc (-(M - 1)) (-1) ∪ Icc (-1) 0) := by
      rw [Icc_union_Icc_eq_Icc (by linarith) (by norm_num),
        Icc_union_Icc_eq_Icc (by linarith) (by linarith)]
    rw [hsplit]
    have hmid_c : ContinuousOn (fun z => toC (Q z) / (‖toC (Q z)‖ : ℂ)) (Icc (-(M - 1)) (-1)) := by
      refine (htoC_c.comp hQ_c).continuousOn.div
        ((Complex.continuous_ofReal.comp (continuous_norm.comp (htoC_c.comp hQ_c))).continuousOn) ?_
      intro z hz
      exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hQ_ne z ⟨by linarith [hz.1], by linarith [hz.2]⟩))
    have htop_eq : ∀ z ∈ Icc (-1) 0, z < 0 → toC (Q z) / (‖toC (Q z)‖ : ℂ) =
        toC v_top / (‖toC v_top‖ : ℂ) := fun z hz hz0 => by
      have hq : Q z = (-z) • v_top := htop z hz
      have hpos : 0 < -z := neg_pos.mpr hz0
      rw [hq, htoC_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos.le,
        Complex.ofReal_mul]
      have hne1 : ((-z : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
      field_simp [hne1, Complex.ofReal_ne_zero.mpr hntop.ne']
    have hbot_eq : ∀ z ∈ Icc (-M) (-(M - 1)), -M < z → toC (Q z) / (‖toC (Q z)‖ : ℂ) =
        toC v_bot / (‖toC v_bot‖ : ℂ) := fun z hz hz0 => by
      have hq : Q z = (z + M) • v_bot := hbot z hz
      have hpos : 0 < z + M := by linarith
      rw [hq, htoC_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos.le,
        Complex.ofReal_mul]
      have hne1 : ((z + M : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
      field_simp [hne1, Complex.ofReal_ne_zero.mpr hnbot.ne']
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc (isClosed_Icc.union isClosed_Icc)
    · exact continuousOn_const.congr fun z hz => if_pos hz.2
    · refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
      · refine hmid_c.congr fun z hz => ?_
        by_cases h1 : z ≤ -(M - 1)
        · have heq : z = -(M - 1) := le_antisymm h1 hz.1
          simp only [u, heq, le_refl, ↓reduceIte]
          exact (hbot_eq (-(M - 1)) ⟨by linarith, le_rfl⟩ (by linarith)).symm
        · simp only [u, if_neg h1, if_pos hz.2]
      · refine (continuousOn_const (c := toC v_top / (‖toC v_top‖ : ℂ))).congr fun z hz => ?_
        have h1 : ¬ z ≤ -(M - 1) := by linarith [hz.1]
        by_cases h2 : z ≤ -1
        · have heq : z = -1 := le_antisymm h2 hz.1
          simp only [u, if_neg h1, if_pos h2]
          rw [heq]
          exact htop_eq (-1) ⟨le_rfl, by norm_num⟩ (by norm_num)
        · simp only [u, if_neg h1, if_neg h2]
  have hu_n : ∀ z ∈ Icc (-M) 0, ‖u z‖ = 1 := fun z hz => by
    unfold u
    split_ifs with h1 h2
    · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hnbot.le, div_self hnbot.ne']
    · have hne' := norm_ne_zero_iff.mpr (hQ_ne z ⟨by linarith, by linarith⟩)
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), div_self hne']
    · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hntop.le, div_self hntop.ne']
  have hu_Q : ∀ z ∈ Icc (-M) 0, toC (Q z) = (‖toC (Q z)‖ : ℂ) * u z := fun z hz => by
    unfold u
    split_ifs with h1 h2
    · have hq : Q z = (z + M) • v_bot := hbot z ⟨hz.1, h1⟩
      have hnn : 0 ≤ z + M := by linarith [hz.1]
      rw [hq, htoC_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hnn,
        Complex.ofReal_mul]
      field_simp [Complex.ofReal_ne_zero.mpr hnbot.ne']
    · have hne' : (‖toC (Q z)‖ : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hQ_ne z ⟨by linarith, by linarith⟩))
      exact (mul_div_cancel₀ _ hne').symm
    · have hq : Q z = (-z) • v_top := htop z ⟨by linarith, hz.2⟩
      have hnn : 0 ≤ -z := by linarith [hz.2]
      rw [hq, htoC_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hnn,
        Complex.ofReal_mul]
      field_simp [Complex.ofReal_ne_zero.mpr hntop.ne']
  -- Step 3: Lift continuous angle `θ` and rotate `Γ₁` into the `xz`-plane
  obtain ⟨θ, hθ_c, hθ_e⟩ := exists_continuous_angle_lift (by linarith : -M < 0) u hu_c hu_n
  let Γ₂ : Set (Fin 3 → ℝ) :=
    (fun z => mk3 0 0 z) '' Icc (-M) 0 ∪
    (fun z => mk3 ‖toC (Q z)‖ 0 z) '' Icc (-M) 0
  have hiso2 : AmbientIsotopic Γ₁ Γ₂ := by
    have h := iso_xyRot Γ₁ θ hθ_c
    convert h using 1
    have hrot_Q : ∀ z ∈ Icc (-M) 0,
        Real.cos (θ z) * (Q z).1 + Real.sin (θ z) * (Q z).2 = ‖toC (Q z)‖ ∧
        -Real.sin (θ z) * (Q z).1 + Real.cos (θ z) * (Q z).2 = 0 := fun z hz => by
      set R := ‖toC (Q z)‖
      have he : toC (Q z) = (R : ℂ) * u z := hu_Q z hz
      rw [← hθ_e z hz, Complex.exp_mul_I] at he
      have hre := congrArg Complex.re he
      have him := congrArg Complex.im he
      simp only [toC, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.cos_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im,
        mul_zero, zero_mul, sub_zero, add_zero, mul_one] at hre him
      have hcs := Real.cos_sq_add_sin_sq (θ z)
      constructor
      · rw [hre, him]; linear_combination R * hcs
      · rw [hre, him]; ring
    ext p
    simp only [Γ₁, Γ₂, Set.image_union, Set.mem_union, Set.mem_image]
    constructor
    · rintro (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
      · left; exact ⟨mk3 0 0 z, ⟨z, hz, rfl⟩, by simp [mk3_zero, mk3_one, mk3_two]⟩
      · right; refine ⟨mk3 (Q z).1 (Q z).2 z, ⟨z, hz, rfl⟩, ?_⟩
        obtain ⟨hx, hy⟩ := hrot_Q z hz
        apply mk3_ext <;> simp only [mk3_zero, mk3_one, mk3_two] <;> linarith
    · rintro (⟨_, ⟨z, hz, rfl⟩, rfl⟩ | ⟨_, ⟨z, hz, rfl⟩, rfl⟩)
      · left; exact ⟨z, hz, by simp [mk3_zero, mk3_one, mk3_two]⟩
      · right; refine ⟨z, hz, ?_⟩
        obtain ⟨hx, hy⟩ := hrot_Q z hz
        apply mk3_ext <;> simp only [mk3_zero, mk3_one, mk3_two] <;> linarith
  -- Step 4: Scale `x` by positive continuous `ratio(z)` so `‖Q z‖` becomes `min (-z) (z + M)`
  let r₀ : ℝ → ℝ := fun z => min (-z) (z + M)
  let ratio : ℝ → ℝ := fun z =>
    if z ≤ -(M - 1) then (‖toC v_bot‖)⁻¹
    else if z ≤ -1 then r₀ z / ‖toC (Q z)‖
    else (‖toC v_top‖)⁻¹
  have hratio_c : Continuous ratio := by
    have hr₀_c : Continuous r₀ := continuous_neg.min (continuous_id.add continuous_const)
    have hmid_c : ContinuousOn (fun z => r₀ z / ‖toC (Q z)‖) (Icc (-(M - 1)) (-1)) := by
      refine hr₀_c.continuousOn.div (continuous_norm.comp (htoC_c.comp hQ_c)).continuousOn ?_
      intro z hz
      exact norm_ne_zero_iff.mpr (hQ_ne z ⟨by linarith [hz.1], by linarith [hz.2]⟩)
    have hmid_lo : r₀ (-(M - 1)) / ‖toC (Q (-(M - 1)))‖ = (‖toC v_bot‖)⁻¹ := by
      have hr : r₀ (-(M - 1)) = 1 := by simp only [r₀]; rw [min_eq_right (by linarith)]; ring
      have hq : Q (-(M - 1)) = (1 : ℝ) • v_bot := by
        simpa using hbot (-(M - 1)) ⟨by linarith, le_rfl⟩
      rw [hr, hq, one_smul, one_div]
    have hmid_hi : r₀ (-1) / ‖toC (Q (-1))‖ = (‖toC v_top‖)⁻¹ := by
      have hr : r₀ (-1) = 1 := by simp only [r₀]; rw [min_eq_left (by linarith)]; ring
      have hq : Q (-1) = (1 : ℝ) • v_top := by
        simpa using htop (-1) ⟨le_rfl, by norm_num⟩
      rw [hr, hq, one_smul, one_div]
    have h1 : ContinuousOn ratio (Iic (-(M - 1))) :=
      continuousOn_const.congr fun z hz => if_pos hz
    have h2 : ContinuousOn ratio (Icc (-(M - 1)) (-1)) := by
      refine hmid_c.congr fun z hz => ?_
      by_cases hle : z ≤ -(M - 1)
      · have heq : z = -(M - 1) := le_antisymm hle hz.1
        simp only [ratio, heq, le_refl, ↓reduceIte, hmid_lo]
      · simp only [ratio, if_neg hle, if_pos hz.2]
    have h3 : ContinuousOn ratio (Ici (-1)) := by
      refine (continuousOn_const (c := (‖toC v_top‖)⁻¹)).congr fun z hz => ?_
      have hz' : -1 ≤ z := mem_Ici.mp hz
      have h1' : ¬ z ≤ -(M - 1) := by linarith
      by_cases hle : z ≤ -1
      · have heq : z = -1 := le_antisymm hle hz'
        simp only [ratio, if_neg h1', if_pos hle]
        rw [heq, hmid_hi]
      · simp only [ratio, if_neg h1', if_neg hle]
    have h12 : ContinuousOn ratio (Iic (-1)) := by
      have hu : Iic (-1 : ℝ) = Iic (-(M - 1)) ∪ Icc (-(M - 1)) (-1) := by
        ext z; simp only [mem_Iic, mem_union, mem_Icc]
        constructor
        · intro hz; rcases le_total z (-(M - 1)) with h | h; exact .inl h; exact .inr ⟨h, hz⟩
        · rintro (h | ⟨_, h⟩); linarith; exact h
      rw [hu]; exact h1.union_of_isClosed h2 isClosed_Iic isClosed_Icc
    have hall : ContinuousOn ratio univ := by
      have hu : (univ : Set ℝ) = Iic (-1) ∪ Ici (-1) := by
        ext z; simp only [mem_univ, mem_union, mem_Iic, mem_Ici, true_iff]; exact le_total z (-1)
      rw [hu]; exact h12.union_of_isClosed h3 isClosed_Iic isClosed_Ici
    exact continuousOn_univ.mp hall
  have hratio_pos : ∀ z, 0 < ratio z := fun z => by
    unfold ratio
    split_ifs with h1 h2
    · exact inv_pos.mpr hnbot
    · refine div_pos ?_ (norm_pos_iff.mpr (hQ_ne z ⟨by linarith, by linarith⟩))
      exact lt_min (by linarith) (by linarith)
    · exact inv_pos.mpr hntop
  have hratio_mul : ∀ z ∈ Icc (-M) 0, ratio z * ‖toC (Q z)‖ = r₀ z := fun z hz => by
    unfold ratio
    split_ifs with h1 h2
    · have hq : Q z = (z + M) • v_bot := hbot z ⟨hz.1, h1⟩
      have hnn : 0 ≤ z + M := by linarith [hz.1]
      rw [hq, htoC_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hnn]
      rw [← mul_assoc, mul_comm (‖toC v_bot‖)⁻¹, mul_assoc, inv_mul_cancel₀ hnbot.ne', mul_one]
      simp only [r₀]; exact (min_eq_right (by linarith)).symm
    · exact div_mul_cancel₀ _ (norm_ne_zero_iff.mpr (hQ_ne z ⟨by linarith, by linarith⟩))
    · have hq : Q z = (-z) • v_top := htop z ⟨by linarith, hz.2⟩
      have hnn : 0 ≤ -z := by linarith [hz.2]
      rw [hq, htoC_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hnn]
      rw [← mul_assoc, mul_comm (‖toC v_top‖)⁻¹, mul_assoc, inv_mul_cancel₀ hntop.ne', mul_one]
      simp only [r₀]; exact (min_eq_left (by linarith)).symm
  let Γ₃ : Set (Fin 3 → ℝ) :=
    (fun z => mk3 0 0 z) '' Icc (-M) 0 ∪
    (fun z => mk3 (r₀ z) 0 z) '' Icc (-M) 0
  have hiso3 : AmbientIsotopic Γ₂ Γ₃ := by
    have h := iso_xScale Γ₂ ratio hratio_c hratio_pos
    convert h using 1
    ext p
    simp only [Γ₂, Γ₃, Set.image_union, Set.mem_union, Set.mem_image]
    constructor
    · rintro (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
      · left; exact ⟨mk3 0 0 z, ⟨z, hz, rfl⟩, by simp [mk3_zero, mk3_one, mk3_two]⟩
      · right; exact ⟨mk3 ‖toC (Q z)‖ 0 z, ⟨z, hz, rfl⟩, by simp [mk3_zero, mk3_one, mk3_two, hratio_mul z hz]⟩
    · rintro (⟨_, ⟨z, hz, rfl⟩, rfl⟩ | ⟨_, ⟨z, hz, rfl⟩, rfl⟩)
      · left; exact ⟨z, hz, by simp [mk3_zero, mk3_one, mk3_two]⟩
      · right; exact ⟨z, hz, by simp [mk3_zero, mk3_one, mk3_two, hratio_mul z hz]⟩
  -- Step 5: Normalize `Γ₃` to unit triangle `Γ₄` in `xz`-plane (`z ∈ [0, 1]`)
  let Γ₄ : Set (Fin 3 → ℝ) :=
    (fun y => mk3 0 0 y) '' Icc 0 1 ∪
    (fun y => mk3 (2 * min (1 - y) y) 0 y) '' Icc 0 1
  have hiso4 : AmbientIsotopic Γ₃ Γ₄ := by
    have h := iso_normXZ Γ₃ hMpos
    convert h using 1
    have hmin_map : ∀ z ∈ Icc (-M) 0, (2 / M) * r₀ z = 2 * min (1 - (z + M) / M) ((z + M) / M) := by
      intro z _
      have h1 : 1 - (z + M) / M = -z / M := by field_simp [hMpos.ne']; ring
      rw [h1]
      dsimp only [r₀]
      rw [mul_min_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 2 / M),
        mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1 <;> ring
    ext p
    simp only [Γ₃, Γ₄, Set.image_union, Set.mem_union, Set.mem_image]
    constructor
    · rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
      · left
        refine ⟨mk3 0 0 (M * y - M), ⟨M * y - M, ⟨by nlinarith [hy.1], by nlinarith [hy.2]⟩, rfl⟩, ?_⟩
        simp only [mk3_zero, mk3_one, mk3_two, mul_zero]
        congr 1; field_simp [hMpos.ne']; ring
      · right
        set z := M * y - M
        have hz : z ∈ Icc (-M) 0 := ⟨by nlinarith [hy.1], by nlinarith [hy.2]⟩
        have hzy : (z + M) / M = y := by simp only [z]; field_simp [hMpos.ne']; ring
        refine ⟨mk3 (r₀ z) 0 z, ⟨z, hz, rfl⟩, ?_⟩
        simp only [mk3_zero, mk3_one, mk3_two]
        rw [hmin_map z hz, hzy]
    · rintro (⟨_, ⟨z, hz, rfl⟩, rfl⟩ | ⟨_, ⟨z, hz, rfl⟩, rfl⟩)
      · left
        refine ⟨(z + M) / M, ⟨div_nonneg (by linarith [hz.1]) hMpos.le,
          (div_le_one hMpos).mpr (by linarith [hz.2])⟩, ?_⟩
        simp [mk3_zero, mk3_one, mk3_two]
      · right
        refine ⟨(z + M) / M, ⟨div_nonneg (by linarith [hz.1]) hMpos.le,
          (div_le_one hMpos).mpr (by linarith [hz.2])⟩, ?_⟩
        simp only [mk3_zero, mk3_one, mk3_two]
        rw [hmin_map z hz]
  -- Step 6: Rotate 90° around `x`-axis into `xy`-plane
  let Γ₅ : Set (Fin 3 → ℝ) :=
    (fun y => mk3 0 y 0) '' Icc 0 1 ∪
    (fun y => mk3 (2 * min (1 - y) y) y 0) '' Icc 0 1
  have hiso5 : AmbientIsotopic Γ₄ Γ₅ := by
    have h := iso_yzRot90 Γ₄
    convert h using 1
    ext p
    simp only [Γ₄, Γ₅, Set.image_union, Set.mem_union, Set.mem_image]
    constructor
    · rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
      · left; exact ⟨mk3 0 0 y, ⟨y, hy, rfl⟩, by simp [mk3_zero, mk3_one, mk3_two]⟩
      · right; exact ⟨mk3 (2 * min (1 - y) y) 0 y, ⟨y, hy, rfl⟩, by simp [mk3_zero, mk3_one, mk3_two]⟩
    · rintro (⟨_, ⟨y, hy, rfl⟩, rfl⟩ | ⟨_, ⟨y, hy, rfl⟩, rfl⟩)
      · left; exact ⟨y, hy, by simp [mk3_zero, mk3_one, mk3_two]⟩
      · right; exact ⟨y, hy, by simp [mk3_zero, mk3_one, mk3_two]⟩
  -- Step 7: Shear in `x` to symmetric diamond
  let Γ₆ : Set (Fin 3 → ℝ) :=
    (fun y => mk3 (-min (1 - y) y) y 0) '' Icc 0 1 ∪
    (fun y => mk3 (min (1 - y) y) y 0) '' Icc 0 1
  have hiso6 : AmbientIsotopic Γ₅ Γ₆ := by
    have hf : Continuous (fun y : ℝ => min (1 - y) y) :=
      (continuous_const.sub continuous_id).min continuous_id
    have h := iso_xShearY Γ₅ (fun y => min (1 - y) y) hf
    convert h using 1
    ext p
    simp only [Γ₅, Γ₆, Set.image_union, Set.mem_union, Set.mem_image]
    constructor
    · rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
      · left; exact ⟨mk3 0 y 0, ⟨y, hy, rfl⟩, by simp [mk3_zero, mk3_one, mk3_two]⟩
      · right
        refine ⟨mk3 (2 * min (1 - y) y) y 0, ⟨y, hy, rfl⟩, ?_⟩
        simp only [mk3_zero, mk3_one, mk3_two]; congr 1; ring
    · rintro (⟨_, ⟨y, hy, rfl⟩, rfl⟩ | ⟨_, ⟨y, hy, rfl⟩, rfl⟩)
      · left; exact ⟨y, hy, by simp [mk3_zero, mk3_one, mk3_two]⟩
      · right; refine ⟨y, hy, ?_⟩; simp only [mk3_zero, mk3_one, mk3_two]; congr 1; ring
  -- Step 8: Rotate by -45° and scale by √2 to exact `curve square`
  have hiso7 : AmbientIsotopic Γ₆ (curve square) := by
    have h := iso_diamondToSquare Γ₆
    convert h using 1
    rw [curve_square_eq]
    ext p
    simp only [Γ₆, Set.image_union, Set.mem_union, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hz, (⟨hx, hy | hy⟩ | ⟨hy, hx | hx⟩)⟩
      · right
        refine ⟨mk3 (p 0 / 2) (p 0 / 2) 0, ⟨p 0 / 2, ⟨by linarith [hx.1], by linarith [hx.2]⟩, ?_⟩, ?_⟩
        · rw [min_eq_right (by linarith [hx.2])]
        · apply mk3_ext <;> simp only [mk3_zero, mk3_one, mk3_two] <;> linarith
      · left
        refine ⟨mk3 (-(1 - (1 + p 0) / 2)) ((1 + p 0) / 2) 0,
          ⟨(1 + p 0) / 2, ⟨by linarith [hx.1], by linarith [hx.2]⟩, ?_⟩, ?_⟩
        · rw [min_eq_left (by linarith [hx.1])]
        · apply mk3_ext <;> simp only [mk3_zero, mk3_one, mk3_two] <;> linarith
      · left
        refine ⟨mk3 (-(p 1 / 2)) (p 1 / 2) 0, ⟨p 1 / 2, ⟨by linarith [hy.1], by linarith [hy.2]⟩, ?_⟩, ?_⟩
        · rw [min_eq_right (by linarith [hy.2])]
        · apply mk3_ext <;> simp only [mk3_zero, mk3_one, mk3_two] <;> linarith
      · right
        refine ⟨mk3 (1 - (1 + p 1) / 2) ((1 + p 1) / 2) 0,
          ⟨(1 + p 1) / 2, ⟨by linarith [hy.1], by linarith [hy.2]⟩, ?_⟩, ?_⟩
        · rw [min_eq_left (by linarith [hy.1])]
        · apply mk3_ext <;> simp only [mk3_zero, mk3_one, mk3_two] <;> linarith
    · rintro (⟨_, ⟨y, hy, rfl⟩, rfl⟩ | ⟨_, ⟨y, hy, rfl⟩, rfl⟩)
      · rcases le_or_gt y (1 / 2) with hhalf | hhalf
        · rw [min_eq_right (by linarith)]
          refine ⟨rfl, .inr ⟨⟨by simp [mk3_zero, mk3_one]; linarith [hy.1],
            by simp [mk3_zero, mk3_one]; linarith⟩,
            .inl (by simp [mk3_zero, mk3_one])⟩⟩
        · rw [min_eq_left (by linarith)]
          refine ⟨rfl, .inl ⟨⟨by simp [mk3_zero, mk3_one]; linarith,
            by simp [mk3_zero, mk3_one]; linarith [hy.2]⟩,
            .inr (by simp [mk3_zero, mk3_one])⟩⟩
      · rcases le_or_gt y (1 / 2) with hhalf | hhalf
        · rw [min_eq_right (by linarith)]
          refine ⟨rfl, .inl ⟨⟨by simp [mk3_zero, mk3_one]; linarith [hy.1],
            by simp [mk3_zero, mk3_one]; linarith⟩,
            .inl (by simp [mk3_zero, mk3_one])⟩⟩
        · rw [min_eq_left (by linarith)]
          refine ⟨rfl, .inr ⟨⟨by simp [mk3_zero, mk3_one]; linarith,
            by simp [mk3_zero, mk3_one]; linarith [hy.2]⟩,
            .inr (by simp [mk3_zero, mk3_one])⟩⟩
  exact ambient_trans
    (ambient_trans (ambient_trans (ambient_trans (ambient_trans (ambient_trans hiso1 hiso2) hiso3) hiso4) hiso5) hiso6)
    hiso7

/-! ### Section 4: Lattice segment geometry in `ℝ²` -/

private def toR2 (a : ℤ × ℤ) : ℝ × ℝ := ((a.1 : ℝ), (a.2 : ℝ))

private def interp2 (a b : ℤ × ℤ) (t : ℝ) : ℝ × ℝ :=
  ((1 - t) * (a.1 : ℝ) + t * (b.1 : ℝ), (1 - t) * (a.2 : ℝ) + t * (b.2 : ℝ))

private lemma unit_step_cases {a b : ℤ × ℤ} (h : |a.1 - b.1| + |a.2 - b.2| = 1) :
    (a.2 = b.2 ∧ (b.1 = a.1 + 1 ∨ b.1 = a.1 - 1)) ∨
    (a.1 = b.1 ∧ (b.2 = a.2 + 1 ∨ b.2 = a.2 - 1)) := by
  rcases abs_cases (a.1 - b.1) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
  rcases abs_cases (a.2 - b.2) with ⟨h2, _⟩ | ⟨h2, _⟩ <;> omega

/-- Two distinct undirected unit lattice segments in `ℝ²` can only meet at integer endpoints. -/
private lemma unit_seg_disjoint {a b c d : ℤ × ℤ}
    (hab : |a.1 - b.1| + |a.2 - b.2| = 1) (hcd : |c.1 - d.1| + |c.2 - d.2| = 1)
    (hne : ¬ ((a = c ∧ b = d) ∨ (a = d ∧ b = c)))
    {t s : ℝ} (ht : t ∈ Icc 0 1) (hs : s ∈ Icc 0 1)
    (heq : interp2 a b t = interp2 c d s) :
    (t = 0 ∨ t = 1) ∧ (s = 0 ∨ s = 1) := by
  have h0 : (1 - t) * (a.1 : ℝ) + t * (b.1 : ℝ) = (1 - s) * (c.1 : ℝ) + s * (d.1 : ℝ) :=
    congrArg Prod.fst heq
  have h1 : (1 - t) * (a.2 : ℝ) + t * (b.2 : ℝ) = (1 - s) * (c.2 : ℝ) + s * (d.2 : ℝ) :=
    congrArg Prod.snd heq
  -- Helper: if a unit integer segment hits an integer point `k`, parameter is `0` or `1`
  have hit_int : ∀ (u v k : ℤ) (r : ℝ), (v = u + 1 ∨ v = u - 1) → r ∈ Icc 0 1 →
      (1 - r) * (u : ℝ) + r * (v : ℝ) = (k : ℝ) → r = 0 ∨ r = 1 := by
    intro u v k r huv hr hk
    rcases huv with rfl | rfl
    · have hkr : (u : ℝ) + r = (k : ℝ) := by push_cast at hk; linarith
      have hk_lo : u ≤ k := by
        have : (u : ℝ) ≤ (k : ℝ) := by linarith [hr.1]
        exact_mod_cast this
      have hk_hi : k ≤ u + 1 := by
        have : (k : ℝ) ≤ ((u + 1 : ℤ) : ℝ) := by push_cast; linarith [hr.2]
        exact_mod_cast this
      rcases (show k = u ∨ k = u + 1 by omega) with rfl | rfl
      · left; linarith
      · right; push_cast at hkr; linarith
    · have hkr : (u : ℝ) - r = (k : ℝ) := by push_cast at hk; linarith
      have hk_hi : k ≤ u := by
        have : (k : ℝ) ≤ (u : ℝ) := by linarith [hr.1]
        exact_mod_cast this
      have hk_lo : u - 1 ≤ k := by
        have : ((u - 1 : ℤ) : ℝ) ≤ (k : ℝ) := by push_cast; linarith [hr.2]
        exact_mod_cast this
      rcases (show k = u ∨ k = u - 1 by omega) with rfl | rfl
      · left; linarith
      · right; push_cast at hkr; linarith
  -- Helper: two parallel unit segments on the same line that don't share endpoints
  have par_case : ∀ (u v w z : ℤ) (r q : ℝ), (v = u + 1 ∨ v = u - 1) → (z = w + 1 ∨ z = w - 1) →
      ¬ ((u = w ∧ v = z) ∨ (u = z ∧ v = w)) → r ∈ Icc 0 1 → q ∈ Icc 0 1 →
      (1 - r) * (u : ℝ) + r * (v : ℝ) = (1 - q) * (w : ℝ) + q * (z : ℝ) →
      (r = 0 ∨ r = 1) ∧ (q = 0 ∨ q = 1) := by
    intro u v w z r q huv hwz hne' hr hq hlin
    have hdisj : max u v ≤ min w z ∨ max w z ≤ min u v := by omega
    have hru : (min u v : ℝ) ≤ (1 - r) * (u : ℝ) + r * (v : ℝ) ∧
        (1 - r) * (u : ℝ) + r * (v : ℝ) ≤ (max u v : ℝ) := by
      have h1' : (min u v : ℝ) ≤ (u : ℝ) := by exact_mod_cast min_le_left u v
      have h2' : (min u v : ℝ) ≤ (v : ℝ) := by exact_mod_cast min_le_right u v
      have h3' : (u : ℝ) ≤ (max u v : ℝ) := by exact_mod_cast le_max_left u v
      have h4' : (v : ℝ) ≤ (max u v : ℝ) := by exact_mod_cast le_max_right u v
      constructor <;> nlinarith [hr.1, hr.2]
    have hqw : (min w z : ℝ) ≤ (1 - q) * (w : ℝ) + q * (z : ℝ) ∧
        (1 - q) * (w : ℝ) + q * (z : ℝ) ≤ (max w z : ℝ) := by
      have h1' : (min w z : ℝ) ≤ (w : ℝ) := by exact_mod_cast min_le_left w z
      have h2' : (min w z : ℝ) ≤ (z : ℝ) := by exact_mod_cast min_le_right w z
      have h3' : (w : ℝ) ≤ (max w z : ℝ) := by exact_mod_cast le_max_left w z
      have h4' : (z : ℝ) ≤ (max w z : ℝ) := by exact_mod_cast le_max_right w z
      constructor <;> nlinarith [hq.1, hq.2]
    rcases hdisj with hd | hd
    · have hle : (max u v : ℝ) ≤ (min w z : ℝ) := by exact_mod_cast hd
      have hval : (1 - r) * (u : ℝ) + r * (v : ℝ) = ((max u v : ℤ) : ℝ) := by
        rw [Int.cast_max]; linarith
      have hval' : (1 - q) * (w : ℝ) + q * (z : ℝ) = ((max u v : ℤ) : ℝ) := by
        rw [Int.cast_max]; linarith
      exact ⟨hit_int u v (max u v) r huv hr hval, hit_int w z (max u v) q hwz hq hval'⟩
    · have hle : (max w z : ℝ) ≤ (min u v : ℝ) := by exact_mod_cast hd
      have hval : (1 - r) * (u : ℝ) + r * (v : ℝ) = ((min u v : ℤ) : ℝ) := by
        rw [Int.cast_min]; linarith
      have hval' : (1 - q) * (w : ℝ) + q * (z : ℝ) = ((min u v : ℤ) : ℝ) := by
        rw [Int.cast_min]; linarith
      exact ⟨hit_int u v (min u v) r huv hr hval, hit_int w z (min u v) q hwz hq hval'⟩
  rcases unit_step_cases hab with ⟨hab2, hab1⟩ | ⟨hab1, hab2⟩ <;>
  rcases unit_step_cases hcd with ⟨hcd2, hcd1⟩ | ⟨hcd1, hcd2⟩
  · -- Both horizontal
    have ha2c2 : a.2 = c.2 := by
      have : (a.2 : ℝ) = (c.2 : ℝ) := by rw [← hab2, ← hcd2] at h1; linarith
      exact_mod_cast this
    have hne1 : ¬ ((a.1 = c.1 ∧ b.1 = d.1) ∨ (a.1 = d.1 ∧ b.1 = c.1)) := by
      intro h; apply hne
      rcases h with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · left; exact ⟨Prod.ext h1' ha2c2, Prod.ext h2' (by omega)⟩
      · right; exact ⟨Prod.ext h1' (by omega), Prod.ext h2' (by omega)⟩
    exact par_case a.1 b.1 c.1 d.1 t s hab1 hcd1 hne1 ht hs h0
  · -- First horizontal, second vertical
    have h0' : (1 - t) * (a.1 : ℝ) + t * (b.1 : ℝ) = (c.1 : ℝ) := by rw [← hcd1] at h0; linarith
    have h1' : (1 - s) * (c.2 : ℝ) + s * (d.2 : ℝ) = (a.2 : ℝ) := by rw [← hab2] at h1; linarith
    exact ⟨hit_int a.1 b.1 c.1 t hab1 ht h0', hit_int c.2 d.2 a.2 s hcd2 hs h1'⟩
  · -- First vertical, second horizontal
    have h0' : (1 - s) * (c.1 : ℝ) + s * (d.1 : ℝ) = (a.1 : ℝ) := by rw [← hab1] at h0; linarith
    have h1' : (1 - t) * (a.2 : ℝ) + t * (b.2 : ℝ) = (c.2 : ℝ) := by rw [← hcd2] at h1; linarith
    exact ⟨hit_int a.2 b.2 c.2 t hab2 ht h1', hit_int c.1 d.1 a.1 s hcd1 hs h0'⟩
  · -- Both vertical
    have ha1c1 : a.1 = c.1 := by
      have : (a.1 : ℝ) = (c.1 : ℝ) := by rw [← hab1, ← hcd1] at h0; linarith
      exact_mod_cast this
    have hne2 : ¬ ((a.2 = c.2 ∧ b.2 = d.2) ∨ (a.2 = d.2 ∧ b.2 = c.2)) := by
      intro h; apply hne
      rcases h with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · left; exact ⟨Prod.ext ha1c1 h1', Prod.ext (by omega) h2'⟩
      · right; exact ⟨Prod.ext (by omega) h1', Prod.ext (by omega) h2'⟩
    exact par_case a.2 b.2 c.2 d.2 t s hab2 hcd2 hne2 ht hs h1

/-- Any unit lattice segment avoiding `q ∈ ℤ²` stays at `ℓ^∞` distance `≥ 1` from `q`. -/
private lemma seg_away_from_int {a b q : ℤ × ℤ}
    (hab : |a.1 - b.1| + |a.2 - b.2| = 1) (ha : a ≠ q) (hb : b ≠ q)
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    tent ((interp2 a b t).1 - (q.1 : ℝ)) * tent ((interp2 a b t).2 - (q.2 : ℝ)) = 0 := by
  rcases unit_step_cases hab with ⟨h2, h1⟩ | ⟨h1, h2⟩
  · by_cases hq2 : a.2 = q.2
    · have ha1 : a.1 ≠ q.1 := fun h => ha (Prod.ext h hq2)
      have hb1 : b.1 ≠ q.1 := fun h => hb (Prod.ext h (by omega))
      have hsep : 1 / 4 ≤ |(interp2 a b t).1 - (q.1 : ℝ)| := by
        simp only [interp2]
        have hcases : (q.1 + 1 ≤ a.1 ∧ q.1 + 1 ≤ b.1) ∨ (a.1 ≤ q.1 - 1 ∧ b.1 ≤ q.1 - 1) := by omega
        rcases hcases with ⟨hA, hB⟩ | ⟨hA, hB⟩
        · have hA' : (q.1 : ℝ) + 1 ≤ (a.1 : ℝ) := by exact_mod_cast hA
          have hB' : (q.1 : ℝ) + 1 ≤ (b.1 : ℝ) := by exact_mod_cast hB
          rw [abs_of_nonneg (by nlinarith [ht.1, ht.2])]; nlinarith [ht.1, ht.2]
        · have hA' : (a.1 : ℝ) ≤ (q.1 : ℝ) - 1 := by exact_mod_cast hA
          have hB' : (b.1 : ℝ) ≤ (q.1 : ℝ) - 1 := by exact_mod_cast hB
          rw [abs_of_nonpos (by nlinarith [ht.1, ht.2])]; nlinarith [ht.1, ht.2]
      rw [tent_eq_zero_of_abs_ge hsep, zero_mul]
    · have hsep : 1 / 4 ≤ |(interp2 a b t).2 - (q.2 : ℝ)| := by
        simp only [interp2, ← h2]
        have hne : (a.2 : ℝ) - (q.2 : ℝ) = ((a.2 - q.2 : ℤ) : ℝ) := by push_cast; ring
        have h1' : (1 : ℤ) ≤ |a.2 - q.2| := by
          rcases abs_cases (a.2 - q.2) with ⟨habs, _⟩ | ⟨habs, _⟩ <;> omega
        have h1r : (1 : ℝ) ≤ |(a.2 : ℝ) - (q.2 : ℝ)| := by
          rw [hne]; exact_mod_cast h1'
        have : (1 - t) * (a.2 : ℝ) + t * (a.2 : ℝ) - (q.2 : ℝ) = (a.2 : ℝ) - (q.2 : ℝ) := by ring
        rw [this]; linarith
      have ht0 : tent ((interp2 a b t).2 - (q.2 : ℝ)) = 0 := tent_eq_zero_of_abs_ge hsep
      rw [ht0, mul_zero]
  · by_cases hq1 : a.1 = q.1
    · have ha2 : a.2 ≠ q.2 := fun h => ha (Prod.ext hq1 h)
      have hb2 : b.2 ≠ q.2 := fun h => hb (Prod.ext (by omega) h)
      have hsep : 1 / 4 ≤ |(interp2 a b t).2 - (q.2 : ℝ)| := by
        simp only [interp2]
        have hcases : (q.2 + 1 ≤ a.2 ∧ q.2 + 1 ≤ b.2) ∨ (a.2 ≤ q.2 - 1 ∧ b.2 ≤ q.2 - 1) := by omega
        rcases hcases with ⟨hA, hB⟩ | ⟨hA, hB⟩
        · have hA' : (q.2 : ℝ) + 1 ≤ (a.2 : ℝ) := by exact_mod_cast hA
          have hB' : (q.2 : ℝ) + 1 ≤ (b.2 : ℝ) := by exact_mod_cast hB
          rw [abs_of_nonneg (by nlinarith [ht.1, ht.2])]; nlinarith [ht.1, ht.2]
        · have hA' : (a.2 : ℝ) ≤ (q.2 : ℝ) - 1 := by exact_mod_cast hA
          have hB' : (b.2 : ℝ) ≤ (q.2 : ℝ) - 1 := by exact_mod_cast hB
          rw [abs_of_nonpos (by nlinarith [ht.1, ht.2])]; nlinarith [ht.1, ht.2]
      have ht0 : tent ((interp2 a b t).2 - (q.2 : ℝ)) = 0 := tent_eq_zero_of_abs_ge hsep
      rw [ht0, mul_zero]
    · have hsep : 1 / 4 ≤ |(interp2 a b t).1 - (q.1 : ℝ)| := by
        simp only [interp2, ← h1]
        have hne : (a.1 : ℝ) - (q.1 : ℝ) = ((a.1 - q.1 : ℤ) : ℝ) := by push_cast; ring
        have h1' : (1 : ℤ) ≤ |a.1 - q.1| := by
          rcases abs_cases (a.1 - q.1) with ⟨habs, _⟩ | ⟨habs, _⟩ <;> omega
        have h1r : (1 : ℝ) ≤ |(a.1 : ℝ) - (q.1 : ℝ)| := by
          rw [hne]; exact_mod_cast h1'
        have : (1 - t) * (a.1 : ℝ) + t * (a.1 : ℝ) - (q.1 : ℝ) = (a.1 : ℝ) - (q.1 : ℝ) := by ring
        rw [this]; linarith
      have ht0 : tent ((interp2 a b t).1 - (q.1 : ℝ)) = 0 := tent_eq_zero_of_abs_ge hsep
      rw [ht0, zero_mul]

/-- Distinct integer points have `tent` product zero. -/
private lemma int_away_from_int {a q : ℤ × ℤ} (h : a ≠ q) :
    tent ((a.1 : ℝ) - (q.1 : ℝ)) * tent ((a.2 : ℝ) - (q.2 : ℝ)) = 0 := by
  by_cases h1 : a.1 = q.1
  · have h2 : a.2 ≠ q.2 := fun h2 => h (Prod.ext h1 h2)
    have hge : (1 : ℤ) ≤ |a.2 - q.2| := by
      rcases abs_cases (a.2 - q.2) with ⟨habs, _⟩ | ⟨habs, _⟩ <;> omega
    have hr : (1 : ℝ) ≤ |(a.2 : ℝ) - (q.2 : ℝ)| := by
      rw [show (a.2 : ℝ) - (q.2 : ℝ) = ((a.2 - q.2 : ℤ) : ℝ) by push_cast; ring]
      exact_mod_cast hge
    have ht0 : tent ((a.2 : ℝ) - (q.2 : ℝ)) = 0 := tent_eq_zero_of_abs_ge (by linarith)
    rw [ht0, mul_zero]
  · have hge : (1 : ℤ) ≤ |a.1 - q.1| := by
      rcases abs_cases (a.1 - q.1) with ⟨habs, _⟩ | ⟨habs, _⟩ <;> omega
    have hr : (1 : ℝ) ≤ |(a.1 : ℝ) - (q.1 : ℝ)| := by
      rw [show (a.1 : ℝ) - (q.1 : ℝ) = ((a.1 - q.1 : ℤ) : ℝ) by push_cast; ring]
      exact_mod_cast hge
    have ht0 : tent ((a.1 : ℝ) - (q.1 : ℝ)) = 0 := tent_eq_zero_of_abs_ge (by linarith)
    rw [ht0, zero_mul]

/-! ### Section 5: Stage 1 (vertical edge tilting) -/

private def yR {m : ℕ} (y : Fin m → Fin 3 → ℤ) (i : Fin m) : Fin 3 → ℝ :=
  fun k => (y i k : ℝ)

private def edgeSet {m : ℕ} (y : Fin m → Fin 3 → ℤ) (U : Finset (Fin m)) (i : Fin m) :
    Set (Fin 3 → ℝ) :=
  if i ∈ U then
    let w := finRotate m i
    let q0 : ℝ := (y i 0 : ℝ)
    let q1 : ℝ := (y i 1 : ℝ)
    let dx : ℝ := (y (finRotate m w) 0 : ℝ) - (y w 0 : ℝ)
    let dy : ℝ := (y (finRotate m w) 1 : ℝ) - (y w 1 : ℝ)
    segment ℝ (yR y i) (mk3 (q0 + dx / 8) (q1 + dy / 8) (y w 2 : ℝ))
  else if (finRotate m).symm i ∈ U then
    let q0 : ℝ := (y i 0 : ℝ)
    let q1 : ℝ := (y i 1 : ℝ)
    let dx : ℝ := (y (finRotate m i) 0 : ℝ) - (y i 0 : ℝ)
    let dy : ℝ := (y (finRotate m i) 1 : ℝ) - (y i 1 : ℝ)
    segment ℝ (mk3 (q0 + dx / 8) (q1 + dy / 8) (y i 2 : ℝ)) (yR y (finRotate m i))
  else
    segment ℝ (yR y i) (yR y (finRotate m i))

private def curveTilt {m : ℕ} (y : Fin m → Fin 3 → ℤ) (U : Finset (Fin m)) : Set (Fin 3 → ℝ) :=
  ⋃ i : Fin m, edgeSet y U i

private lemma stage1_tilt_step_x {m : ℕ} (y : Fin m → Fin 3 → ℤ)
    {U : Finset (Fin m)} {v : Fin m} (hvU : v ∉ U)
    (w : Fin m) (hw_def : w = finRotate m v) (hvw : v ≠ w)
    (hw_not_U : w ∉ U) (hsymm_v_not : (finRotate m).symm v ∉ U)
    (hsymm_w : (finRotate m).symm w = v)
    (hw_z : y w 2 = y (finRotate m w) 2)
    (z0 z1 q0 q1 : ℝ) (hz0 : z0 = (y v 2 : ℝ)) (hz1 : z1 = (y w 2 : ℝ))
    (hq0 : q0 = (y v 0 : ℝ)) (hq1 : q1 = (y v 1 : ℝ))
    (hq0w : (y w 0 : ℝ) = q0) (hq1w : (y w 1 : ℝ) = q1)
    (ramp : ℝ → ℝ) (hramp_c : Continuous ramp)
    (hramp_0 : ramp z0 = 0) (hramp_1 : ramp z1 = 1)
    (hramp_b : ∀ z, 0 ≤ ramp z ∧ ramp z ≤ 1)
    (hramp_lin : ∀ t ∈ Icc (0 : ℝ) 1, ramp ((1 - t) * z0 + t * z1) = t)
    (haway_edge : ∀ i : Fin m, i ≠ v → i ≠ w → finRotate m i ≠ v →
      ∀ x ∈ edgeSet y U i, tent (x 0 - q0) * tent (x 1 - q1) = 0)
    (hincoming_z : ∀ i : Fin m, finRotate m i = v → ∀ x ∈ edgeSet y U i, x 2 = z0)
    (htent_img : ∀ s ∈ Icc (1 / 8 : ℝ) 1, ∃ μ ∈ Icc (0 : ℝ) 1, μ + (1 / 8) * tent μ = s)
    (htent_mem : ∀ μ ∈ Icc (0 : ℝ) 1, μ + (1 / 8) * tent μ ∈ Icc (1 / 8 : ℝ) 1)
    (hdy0 : y w 1 = y (finRotate m w) 1)
    (hdx1 : y (finRotate m w) 0 = y w 0 + 1 ∨ y (finRotate m w) 0 = y w 0 - 1) :
    AmbientIsotopic (curveTilt y U) (curveTilt y (insert v U)) := by
  let dx : ℝ := (y (finRotate m w) 0 : ℝ) - (y w 0 : ℝ)
  have hdx_pm : dx = 1 ∨ dx = -1 := by
    rcases hdx1 with h | h
    · left; simp only [dx, h]; push_cast; ring
    · right; simp only [dx, h]; push_cast; ring
  have hdy_eq : (y (finRotate m w) 1 : ℝ) - (y w 1 : ℝ) = 0 := by
    have : (y (finRotate m w) 1 : ℝ) = (y w 1 : ℝ) := by exact_mod_cast hdy0.symm
    linarith
  let c : ℝ → ℝ := fun z => (dx / 8) * ramp z
  have hc_c : Continuous c := continuous_const.mul hramp_c
  have hc_b : ∀ z, |c z| ≤ 1 / 8 := fun z => by
    have hdx_abs : |dx| = 1 := by rcases hdx_pm with h | h <;> simp [h]
    simp only [c, abs_mul, abs_div, hdx_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 8),
      abs_of_nonneg (hramp_b z).1]
    linarith [(hramp_b z).2]
  have hiso := iso_tentTiltX (curveTilt y U) q0 q1 c hc_c hc_b
  convert hiso using 1
  let Φ : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun x =>
    mk3 (x 0 + c (x 2) * tent (x 1 - q1) * tent (x 0 - q0)) (x 1) (x 2)
  change (⋃ i, edgeSet y (insert v U) i) = Φ '' (⋃ i, edgeSet y U i)
  rw [Set.image_iUnion]
  refine Set.iUnion_congr fun i => ?_
  by_cases hiv : i = v
  · subst i
    simp only [edgeSet, Finset.mem_insert_self, if_true, if_neg hvU, if_neg hsymm_v_not, ← hw_def]
    ext x; simp only [segment_eq_image, Set.mem_image]
    constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨(1 - t) • yR y v + t • yR y w, ⟨t, ht, rfl⟩, ?_⟩
      have hx0 : ((1 - t) • yR y v + t • yR y w) 0 = q0 := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR, hq0w, hq0]; ring
      have hx1 : ((1 - t) • yR y v + t • yR y w) 1 = q1 := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR, hq1w, hq1]; ring
      have hx2 : ((1 - t) • yR y v + t • yR y w) 2 = (1 - t) * z0 + t * z1 := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR, hz0, hz1]
      apply mk3_ext
      · simp only [Φ, mk3_zero, hx0, hx1, hx2, sub_self, tent_zero, mul_one, c,
          hramp_lin t ht, Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR, dx, hq0]; ring
      · simp only [Φ, mk3_one, hx1, Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR,
          hdy_eq, hq1]; ring
      · simp only [Φ, mk3_two, hx2, Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR, hz0, hz1]
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      refine ⟨t, ht, ?_⟩
      have hx0 : ((1 - t) • yR y v + t • yR y w) 0 = q0 := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR, hq0w, hq0]; ring
      have hx1 : ((1 - t) • yR y v + t • yR y w) 1 = q1 := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR, hq1w, hq1]; ring
      have hx2 : ((1 - t) • yR y v + t • yR y w) 2 = (1 - t) * z0 + t * z1 := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR, hz0, hz1]
      apply mk3_ext
      · simp only [Φ, mk3_zero, hx0, hx1, hx2, sub_self, tent_zero, mul_one, c,
          hramp_lin t ht, Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR, dx, hq0]; ring
      · simp only [Φ, mk3_one, hx1, Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR,
          hdy_eq, hq1]; ring
      · simp only [Φ, mk3_two, hx2, Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR, hz0, hz1]
  by_cases hiw : i = w
  · subst i
    have hw_not_ins : w ∉ insert v U := by
      simp [Finset.mem_insert, hvw.symm, hw_not_U]
    simp only [edgeSet, if_neg hw_not_ins, if_neg hw_not_U, hsymm_w,
      Finset.mem_insert_self, if_true, if_neg hvU]
    have hwn1 : (y (finRotate m w) 1 : ℝ) = q1 := by
      have : (y (finRotate m w) 1 : ℝ) = (y w 1 : ℝ) := by exact_mod_cast hdy0.symm
      rw [this, hq1w]
    have hwn2 : (y (finRotate m w) 2 : ℝ) = z1 := by simp only [hz1, hw_z.symm]
    ext x; simp only [segment_eq_image, Set.mem_image]
    constructor
    · rintro ⟨t, ht, rfl⟩
      set s := (1 + 7 * t) / 8
      have hs : s ∈ Icc (1 / 8 : ℝ) 1 := ⟨by dsimp only [s]; linarith [ht.1], by dsimp only [s]; linarith [ht.2]⟩
      obtain ⟨μ, hμ, hμs⟩ := htent_img s hs
      refine ⟨(1 - μ) • yR y w + μ • yR y (finRotate m w), ⟨μ, hμ, rfl⟩, ?_⟩
      have hx0 : ((1 - μ) • yR y w + μ • yR y (finRotate m w)) 0 = q0 + μ * dx := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR, dx, hq0w]; ring
      have hx1 : ((1 - μ) • yR y w + μ • yR y (finRotate m w)) 1 = q1 := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR, hq1w, hwn1]; ring
      have hx2 : ((1 - μ) • yR y w + μ • yR y (finRotate m w)) 2 = z1 := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR, hwn2, hz1]; ring
      have htent_dx : tent (μ * dx) = tent μ := by
        unfold tent
        have hda : |dx| = 1 := by rcases hdx_pm with h | h <;> simp [h]
        rw [abs_mul, hda, mul_one]
      apply mk3_ext
      · simp only [Φ, mk3_zero, hx0, hx1, hx2, sub_self, tent_zero, mul_one,
          add_sub_cancel_left, htent_dx, c, hramp_1,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR, hq0w]
        have hcomb : q0 + μ * dx + dx / 8 * tent μ = q0 + (μ + 1 / 8 * tent μ) * dx := by ring
        rw [hcomb, hμs]; simp only [s, dx, hq0w]; ring
      · simp only [Φ, mk3_one, hx1, Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR,
          hq1w, hwn1]; ring
      · simp only [Φ, mk3_two, hx2, Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR, hwn2, hz1]; ring
    · rintro ⟨_, ⟨μ, hμ, rfl⟩, rfl⟩
      set s := μ + (1 / 8) * tent μ
      have hs : 1 / 8 ≤ s ∧ s ≤ 1 := htent_mem μ hμ
      refine ⟨(8 * s - 1) / 7, ⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩
      have hx0 : ((1 - μ) • yR y w + μ • yR y (finRotate m w)) 0 = q0 + μ * dx := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR, dx, hq0w]; ring
      have hx1 : ((1 - μ) • yR y w + μ • yR y (finRotate m w)) 1 = q1 := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR, hq1w, hwn1]; ring
      have hx2 : ((1 - μ) • yR y w + μ • yR y (finRotate m w)) 2 = z1 := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR, hwn2, hz1]; ring
      have htent_dx : tent (μ * dx) = tent μ := by
        unfold tent
        have hda : |dx| = 1 := by rcases hdx_pm with h | h <;> simp [h]
        rw [abs_mul, hda, mul_one]
      apply mk3_ext
      · simp only [Φ, mk3_zero, hx0, hx1, hx2, sub_self, tent_zero, mul_one,
          add_sub_cancel_left, htent_dx, c, hramp_1,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR, hq0w, s]; simp only [dx, hq0w]; ring
      · simp only [Φ, mk3_one, hx1, Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR,
          hq1w, hwn1]; ring
      · simp only [Φ, mk3_two, hx2, Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR, hwn2, hz1]; ring
  · -- All other edges `i ≠ v`, `i ≠ w`: `edgeSet y (insert v U) i = edgeSet y U i` and `Φ` is id on it
    have hsymm_ne : (finRotate m).symm i ≠ v := fun h =>
      hiw (by rw [hw_def, ← h, Equiv.apply_symm_apply])
    have heq_set : edgeSet y (insert v U) i = edgeSet y U i := by
      simp only [edgeSet, Finset.mem_insert, hiv, hsymm_ne, false_or]
    rw [heq_set]
    have hfix : ∀ x ∈ edgeSet y U i, Φ x = x := by
      intro x hx
      by_cases hniv : finRotate m i = v
      · have hz0 : x 2 = z0 := hincoming_z i hniv x hx
        apply mk3_ext
        · simp [Φ, mk3_zero, c, hz0, hramp_0]
        · rfl
        · rfl
      · have hzero := haway_edge i hiv hiw hniv x hx
        apply mk3_ext
        · simp only [Φ, mk3_zero]
          have : c (x 2) * tent (x 1 - q1) * tent (x 0 - q0) =
              c (x 2) * (tent (x 0 - q0) * tent (x 1 - q1)) := by ring
          rw [this, hzero, mul_zero, add_zero]
        · rfl
        · rfl
    exact ((Set.image_congr hfix).trans (Set.image_id' _)).symm

private lemma stage1_tilt_step_y {m : ℕ} (y : Fin m → Fin 3 → ℤ)
    {U : Finset (Fin m)} {v : Fin m} (hvU : v ∉ U)
    (w : Fin m) (hw_def : w = finRotate m v) (hvw : v ≠ w)
    (hw_not_U : w ∉ U) (hsymm_v_not : (finRotate m).symm v ∉ U)
    (hsymm_w : (finRotate m).symm w = v)
    (hw_z : y w 2 = y (finRotate m w) 2)
    (z0 z1 q0 q1 : ℝ) (hz0 : z0 = (y v 2 : ℝ)) (hz1 : z1 = (y w 2 : ℝ))
    (hq0 : q0 = (y v 0 : ℝ)) (hq1 : q1 = (y v 1 : ℝ))
    (hq0w : (y w 0 : ℝ) = q0) (hq1w : (y w 1 : ℝ) = q1)
    (ramp : ℝ → ℝ) (hramp_c : Continuous ramp)
    (hramp_0 : ramp z0 = 0) (hramp_1 : ramp z1 = 1)
    (hramp_b : ∀ z, 0 ≤ ramp z ∧ ramp z ≤ 1)
    (hramp_lin : ∀ t ∈ Icc (0 : ℝ) 1, ramp ((1 - t) * z0 + t * z1) = t)
    (haway_edge : ∀ i : Fin m, i ≠ v → i ≠ w → finRotate m i ≠ v →
      ∀ x ∈ edgeSet y U i, tent (x 0 - q0) * tent (x 1 - q1) = 0)
    (hincoming_z : ∀ i : Fin m, finRotate m i = v → ∀ x ∈ edgeSet y U i, x 2 = z0)
    (htent_img : ∀ s ∈ Icc (1 / 8 : ℝ) 1, ∃ μ ∈ Icc (0 : ℝ) 1, μ + (1 / 8) * tent μ = s)
    (htent_mem : ∀ μ ∈ Icc (0 : ℝ) 1, μ + (1 / 8) * tent μ ∈ Icc (1 / 8 : ℝ) 1)
    (hdx0 : y w 0 = y (finRotate m w) 0)
    (hdy1 : y (finRotate m w) 1 = y w 1 + 1 ∨ y (finRotate m w) 1 = y w 1 - 1) :
    AmbientIsotopic (curveTilt y U) (curveTilt y (insert v U)) := by
  let dy : ℝ := (y (finRotate m w) 1 : ℝ) - (y w 1 : ℝ)
  have hdy_pm : dy = 1 ∨ dy = -1 := by
    rcases hdy1 with h | h
    · left; simp only [dy, h]; push_cast; ring
    · right; simp only [dy, h]; push_cast; ring
  have hdx_eq : (y (finRotate m w) 0 : ℝ) - (y w 0 : ℝ) = 0 := by
    have : (y (finRotate m w) 0 : ℝ) = (y w 0 : ℝ) := by exact_mod_cast hdx0.symm
    linarith
  let c : ℝ → ℝ := fun z => (dy / 8) * ramp z
  have hc_c : Continuous c := continuous_const.mul hramp_c
  have hc_b : ∀ z, |c z| ≤ 1 / 8 := fun z => by
    have hdy_abs : |dy| = 1 := by rcases hdy_pm with h | h <;> simp [h]
    simp only [c, abs_mul, abs_div, hdy_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 8),
      abs_of_nonneg (hramp_b z).1]
    linarith [(hramp_b z).2]
  have hiso := iso_tentTiltY (curveTilt y U) q0 q1 c hc_c hc_b
  convert hiso using 1
  let Φ : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun x =>
    mk3 (x 0) (x 1 + c (x 2) * tent (x 0 - q0) * tent (x 1 - q1)) (x 2)
  change (⋃ i, edgeSet y (insert v U) i) = Φ '' (⋃ i, edgeSet y U i)
  rw [Set.image_iUnion]
  refine Set.iUnion_congr fun i => ?_
  by_cases hiv : i = v
  · subst i
    simp only [edgeSet, Finset.mem_insert_self, if_true, if_neg hvU, if_neg hsymm_v_not, ← hw_def]
    ext x; simp only [segment_eq_image, Set.mem_image]
    constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨(1 - t) • yR y v + t • yR y w, ⟨t, ht, rfl⟩, ?_⟩
      have hx0 : ((1 - t) • yR y v + t • yR y w) 0 = q0 := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR, hq0w, hq0]; ring
      have hx1 : ((1 - t) • yR y v + t • yR y w) 1 = q1 := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR, hq1w, hq1]; ring
      have hx2 : ((1 - t) • yR y v + t • yR y w) 2 = (1 - t) * z0 + t * z1 := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR, hz0, hz1]
      apply mk3_ext
      · simp only [Φ, mk3_zero, hx0, Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR,
          hdx_eq, hq0]; ring
      · simp only [Φ, mk3_one, hx0, hx1, hx2, sub_self, tent_zero, mul_one, c,
          hramp_lin t ht, Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR, dy, hq1]; ring
      · simp only [Φ, mk3_two, hx2, Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR, hz0, hz1]
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      refine ⟨t, ht, ?_⟩
      have hx0 : ((1 - t) • yR y v + t • yR y w) 0 = q0 := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR, hq0w, hq0]; ring
      have hx1 : ((1 - t) • yR y v + t • yR y w) 1 = q1 := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR, hq1w, hq1]; ring
      have hx2 : ((1 - t) • yR y v + t • yR y w) 2 = (1 - t) * z0 + t * z1 := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR, hz0, hz1]
      apply mk3_ext
      · simp only [Φ, mk3_zero, hx0, Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR,
          hdx_eq, hq0]; ring
      · simp only [Φ, mk3_one, hx0, hx1, hx2, sub_self, tent_zero, mul_one, c,
          hramp_lin t ht, Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR, dy, hq1]; ring
      · simp only [Φ, mk3_two, hx2, Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR, hz0, hz1]
  by_cases hiw : i = w
  · subst i
    have hw_not_ins : w ∉ insert v U := by
      simp [Finset.mem_insert, hvw.symm, hw_not_U]
    simp only [edgeSet, if_neg hw_not_ins, if_neg hw_not_U, hsymm_w,
      Finset.mem_insert_self, if_true, if_neg hvU]
    have hwn0 : (y (finRotate m w) 0 : ℝ) = q0 := by
      have : (y (finRotate m w) 0 : ℝ) = (y w 0 : ℝ) := by exact_mod_cast hdx0.symm
      rw [this, hq0w]
    have hwn2 : (y (finRotate m w) 2 : ℝ) = z1 := by simp only [hz1, hw_z.symm]
    ext x; simp only [segment_eq_image, Set.mem_image]
    constructor
    · rintro ⟨t, ht, rfl⟩
      set s := (1 + 7 * t) / 8
      have hs : s ∈ Icc (1 / 8 : ℝ) 1 := ⟨by dsimp only [s]; linarith [ht.1], by dsimp only [s]; linarith [ht.2]⟩
      obtain ⟨μ, hμ, hμs⟩ := htent_img s hs
      refine ⟨(1 - μ) • yR y w + μ • yR y (finRotate m w), ⟨μ, hμ, rfl⟩, ?_⟩
      have hx0 : ((1 - μ) • yR y w + μ • yR y (finRotate m w)) 0 = q0 := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR, hq0w, hwn0]; ring
      have hx1 : ((1 - μ) • yR y w + μ • yR y (finRotate m w)) 1 = q1 + μ * dy := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR, dy, hq1w]; ring
      have hx2 : ((1 - μ) • yR y w + μ • yR y (finRotate m w)) 2 = z1 := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR, hwn2, hz1]; ring
      have htent_dy : tent (μ * dy) = tent μ := by
        unfold tent
        have hda : |dy| = 1 := by rcases hdy_pm with h | h <;> simp [h]
        rw [abs_mul, hda, mul_one]
      apply mk3_ext
      · simp only [Φ, mk3_zero, hx0, Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR,
          hq0w, hwn0]; ring
      · simp only [Φ, mk3_one, hx0, hx1, hx2, sub_self, tent_zero, mul_one,
          add_sub_cancel_left, htent_dy, c, hramp_1,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR, hq1w]
        have hcomb : q1 + μ * dy + dy / 8 * tent μ = q1 + (μ + 1 / 8 * tent μ) * dy := by ring
        rw [hcomb, hμs]; simp only [s, dy, hq1w]; ring
      · simp only [Φ, mk3_two, hx2, Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR, hwn2, hz1]; ring
    · rintro ⟨_, ⟨μ, hμ, rfl⟩, rfl⟩
      set s := μ + (1 / 8) * tent μ
      have hs : 1 / 8 ≤ s ∧ s ≤ 1 := htent_mem μ hμ
      refine ⟨(8 * s - 1) / 7, ⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩
      have hx0 : ((1 - μ) • yR y w + μ • yR y (finRotate m w)) 0 = q0 := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR, hq0w, hwn0]; ring
      have hx1 : ((1 - μ) • yR y w + μ • yR y (finRotate m w)) 1 = q1 + μ * dy := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR, dy, hq1w]; ring
      have hx2 : ((1 - μ) • yR y w + μ • yR y (finRotate m w)) 2 = z1 := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR, hwn2, hz1]; ring
      have htent_dy : tent (μ * dy) = tent μ := by
        unfold tent
        have hda : |dy| = 1 := by rcases hdy_pm with h | h <;> simp [h]
        rw [abs_mul, hda, mul_one]
      apply mk3_ext
      · simp only [Φ, mk3_zero, hx0, Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR,
          hq0w, hwn0]; ring
      · simp only [Φ, mk3_one, hx0, hx1, hx2, sub_self, tent_zero, mul_one,
          add_sub_cancel_left, htent_dy, c, hramp_1,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR, hq1w, s]; simp only [dy, hq1w]; ring
      · simp only [Φ, mk3_two, hx2, Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR, hwn2, hz1]; ring
  · have hsymm_ne : (finRotate m).symm i ≠ v := fun h =>
      hiw (by rw [hw_def, ← h, Equiv.apply_symm_apply])
    have heq_set : edgeSet y (insert v U) i = edgeSet y U i := by
      simp only [edgeSet, Finset.mem_insert, hiv, hsymm_ne, false_or]
    rw [heq_set]
    have hfix : ∀ x ∈ edgeSet y U i, Φ x = x := by
      intro x hx
      by_cases hniv : finRotate m i = v
      · have hz0 : x 2 = z0 := hincoming_z i hniv x hx
        apply mk3_ext
        · rfl
        · simp [Φ, mk3_one, c, hz0, hramp_0]
        · rfl
      · have hzero := haway_edge i hiv hiw hniv x hx
        apply mk3_ext
        · rfl
        · simp only [Φ, mk3_one]
          have : c (x 2) * tent (x 0 - q0) * tent (x 1 - q1) =
              c (x 2) * (tent (x 0 - q0) * tent (x 1 - q1)) := by ring
          rw [this, hzero, mul_zero, add_zero]
        · rfl
    exact ((Set.image_congr hfix).trans (Set.image_id' _)).symm


private lemma stage1_tilt_step {m : ℕ} (y : Fin m → Fin 3 → ℤ)
    (hadj_dec : ∀ i : Fin m,
      (y i 2 = y (finRotate m i) 2 ∧
        |y i 0 - y (finRotate m i) 0| + |y i 1 - y (finRotate m i) 1| = 1 ∧
        (y i 0, y i 1) ≠ (y (finRotate m i) 0, y (finRotate m i) 1)) ∨
      ((y i 0, y i 1) = (y (finRotate m i) 0, y (finRotate m i) 1) ∧
        |y i 2 - y (finRotate m i) 2| = 1))
    (hvert_props : ∀ v : Fin m, (y v 0, y v 1) = (y (finRotate m v) 0, y (finRotate m v) 1) →
      0 < v.val ∧ v.val + 1 < m ∧ (finRotate m v).val = v.val + 1 ∧
      (∀ k : Fin m, (y k 0, y k 1) = (y v 0, y v 1) → k = v ∨ k = finRotate m v) ∧
      (y (finRotate m v) 0, y (finRotate m v) 1) ≠
        (y (finRotate m (finRotate m v)) 0, y (finRotate m (finRotate m v)) 1) ∧
      (y ⟨v.val - 1, by omega⟩ 0, y ⟨v.val - 1, by omega⟩ 1) ≠ (y v 0, y v 1))
    {U : Finset (Fin m)} {v : Fin m}
    (hUsub : U ⊆ Finset.univ.filter fun i =>
      (y i 0, y i 1) = (y (finRotate m i) 0, y (finRotate m i) 1))
    (hvV : v ∈ Finset.univ.filter fun i =>
      (y i 0, y i 1) = (y (finRotate m i) 0, y (finRotate m i) 1))
    (hvU : v ∉ U) :
    AmbientIsotopic (curveTilt y U) (curveTilt y (insert v U)) := by
  let p : Fin m → ℤ × ℤ := fun i => (y i 0, y i 1)
  let V_all : Finset (Fin m) := Finset.univ.filter fun i => p i = p (finRotate m i)
  have hcyc : ∀ i : Fin m, (finRotate m i).val = i.val + 1 ∨ (finRotate m i).val = 0 ∧ i.val + 1 = m :=
    OMA.R_knotted_polygon_growth_rate_equals_unknot_R2_H2_R1_H2_R1_H1_R1.cyclic_next
  have hv_eq : p v = p (finRotate m v) := (Finset.mem_filter.mp hvV).2
  obtain ⟨hv0, hvm, hnv, hv_only, hw_horiz, hpred_horiz⟩ := hvert_props v hv_eq
  set w := finRotate m v
  have hvw : v ≠ w := fun h => by have := congrArg Fin.val h; dsimp only [w] at this; omega
  have hv_z : |y v 2 - y w 2| = 1 := by
    rcases hadj_dec v with ⟨_, _, hne⟩ | ⟨_, hz⟩
    · exact (hne hv_eq).elim
    · exact hz
  have hw_dec : y w 2 = y (finRotate m w) 2 ∧ |y w 0 - y (finRotate m w) 0| + |y w 1 - y (finRotate m w) 1| = 1 := by
    rcases hadj_dec w with ⟨hz, h01, _⟩ | ⟨heq, _⟩
    · exact ⟨hz, h01⟩
    · exact (hw_horiz heq).elim
  let z0 : ℝ := (y v 2 : ℝ)
  let z1 : ℝ := (y w 2 : ℝ)
  have hz_diff_sq : (z1 - z0) * (z1 - z0) = 1 := by
    have : y w 2 - y v 2 = 1 ∨ y w 2 - y v 2 = -1 := by
      rcases abs_cases (y v 2 - y w 2) with ⟨habs, _⟩ | ⟨habs, _⟩ <;> omega
    rcases this with h | h <;>
      · have hr : z1 - z0 = ((y w 2 - y v 2 : ℤ) : ℝ) := by simp only [z0, z1]; push_cast; ring
        rw [hr, h]; norm_num
  let q0 : ℝ := (y v 0 : ℝ)
  let q1 : ℝ := (y v 1 : ℝ)
  have hq0w : (y w 0 : ℝ) = q0 := by
    have h0 : y w 0 = y v 0 := (congrArg Prod.fst hv_eq).symm
    simp only [q0, h0]
  have hq1w : (y w 1 : ℝ) = q1 := by
    have h1 : y w 1 = y v 1 := (congrArg Prod.snd hv_eq).symm
    simp only [q1, h1]
  let ramp : ℝ → ℝ := fun z => min 1 (max 0 ((z1 - z0) * (z - z0)))
  have hramp_c : Continuous ramp :=
    continuous_const.min (continuous_const.max (continuous_const.mul (continuous_id.sub continuous_const)))
  have hramp_0 : ramp z0 = 0 := by simp [ramp]
  have hramp_1 : ramp z1 = 1 := by simp [ramp, hz_diff_sq]
  have hramp_b : ∀ z, 0 ≤ ramp z ∧ ramp z ≤ 1 := fun z =>
    ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  have hramp_lin : ∀ t ∈ Icc (0 : ℝ) 1, ramp ((1 - t) * z0 + t * z1) = t := fun t ht => by
    have harg : (z1 - z0) * ((1 - t) * z0 + t * z1 - z0) = t := by
      have : (z1 - z0) * ((1 - t) * z0 + t * z1 - z0) = t * ((z1 - z0) * (z1 - z0)) := by ring
      rw [this, hz_diff_sq, mul_one]
    simp only [ramp, harg, max_eq_right ht.1, min_eq_right ht.2]
  -- Helper: for any `i`, `edgeSet y U i` stays away from `p v` unless `i ∈ {v, w, symm v}`
  have haway_edge : ∀ i : Fin m, i ≠ v → i ≠ w → finRotate m i ≠ v →
      ∀ x ∈ edgeSet y U i, tent (x 0 - q0) * tent (x 1 - q1) = 0 := by
    intro i hiv hiw hniv x hx
    have hpi : p i ≠ p v := fun h => by
      rcases hv_only i h with rfl | rfl
      · exact hiv rfl
      · exact hiw rfl
    have hpni : p (finRotate m i) ≠ p v := fun h => by
      rcases hv_only (finRotate m i) h with h' | h'
      · exact hniv h'
      · exact hiv ((finRotate m).injective h')
    by_cases hiU : i ∈ U
    · -- `i ∈ U`: vertical edge at `p i ≠ p v`, tilted by `1/8` along `finRotate m i`
      have hiV : i ∈ V_all := hUsub hiU
      have hi_eq : p i = p (finRotate m i) := (Finset.mem_filter.mp hiV).2
      obtain ⟨_, _, _, _, hni_horiz, _⟩ := hvert_props i hi_eq
      have hni_step : |y (finRotate m i) 0 - y (finRotate m (finRotate m i)) 0| + |y (finRotate m i) 1 - y (finRotate m (finRotate m i)) 1| = 1 := by
        rcases hadj_dec (finRotate m i) with ⟨_, h01, _⟩ | ⟨heq, _⟩
        · exact h01
        · exact (hni_horiz heq).elim
      simp only [edgeSet, if_pos hiU, segment_eq_image, Set.mem_image] at hx
      rcases hx with ⟨t, ht, rfl⟩
      have hx0 : ((1 - t) • yR y i + t • mk3 ((y i 0 : ℝ) + ((y (finRotate m (finRotate m i)) 0 : ℝ) - (y (finRotate m i) 0 : ℝ)) / 8)
          ((y i 1 : ℝ) + ((y (finRotate m (finRotate m i)) 1 : ℝ) - (y (finRotate m i) 1 : ℝ)) / 8) (y (finRotate m i) 2 : ℝ)) 0 =
          (y i 0 : ℝ) + (t / 8) * ((y (finRotate m (finRotate m i)) 0 : ℝ) - (y (finRotate m i) 0 : ℝ)) := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR, mk3_zero]; ring
      have hx1 : ((1 - t) • yR y i + t • mk3 ((y i 0 : ℝ) + ((y (finRotate m (finRotate m i)) 0 : ℝ) - (y (finRotate m i) 0 : ℝ)) / 8)
          ((y i 1 : ℝ) + ((y (finRotate m (finRotate m i)) 1 : ℝ) - (y (finRotate m i) 1 : ℝ)) / 8) (y (finRotate m i) 2 : ℝ)) 1 =
          (y i 1 : ℝ) + (t / 8) * ((y (finRotate m (finRotate m i)) 1 : ℝ) - (y (finRotate m i) 1 : ℝ)) := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR, mk3_one]; ring
      rw [hx0, hx1]
      have hstep_b0 : |(y (finRotate m (finRotate m i)) 0 : ℝ) - (y (finRotate m i) 0 : ℝ)| ≤ 1 := by
        have : |y (finRotate m (finRotate m i)) 0 - y (finRotate m i) 0| ≤ 1 := by
          rw [abs_sub_comm]; linarith [abs_nonneg (y (finRotate m i) 1 - y (finRotate m (finRotate m i)) 1)]
        rw [show (y (finRotate m (finRotate m i)) 0 : ℝ) - (y (finRotate m i) 0 : ℝ) = ((y (finRotate m (finRotate m i)) 0 - y (finRotate m i) 0 : ℤ) : ℝ) by push_cast; ring]
        exact_mod_cast this
      have hstep_b1 : |(y (finRotate m (finRotate m i)) 1 : ℝ) - (y (finRotate m i) 1 : ℝ)| ≤ 1 := by
        have : |y (finRotate m (finRotate m i)) 1 - y (finRotate m i) 1| ≤ 1 := by
          rw [abs_sub_comm]; linarith [abs_nonneg (y (finRotate m i) 0 - y (finRotate m (finRotate m i)) 0)]
        rw [show (y (finRotate m (finRotate m i)) 1 : ℝ) - (y (finRotate m i) 1 : ℝ) = ((y (finRotate m (finRotate m i)) 1 - y (finRotate m i) 1 : ℤ) : ℝ) by push_cast; ring]
        exact_mod_cast this
      by_cases hc0 : y i 0 = y v 0
      · have hc1 : y i 1 ≠ y v 1 := fun h => hpi (Prod.ext hc0 h)
        have hge : (1 : ℤ) ≤ |y i 1 - y v 1| := by
          rcases abs_cases (y i 1 - y v 1) with ⟨habs, _⟩ | ⟨habs, _⟩ <;> omega
        have hger : (1 : ℝ) ≤ |(y i 1 : ℝ) - q1| := by
          simp only [q1]; rw [show (y i 1 : ℝ) - (y v 1 : ℝ) = ((y i 1 - y v 1 : ℤ) : ℝ) by push_cast; ring]
          exact_mod_cast hge
        have hsmall : |(t / 8) * ((y (finRotate m (finRotate m i)) 1 : ℝ) - (y (finRotate m i) 1 : ℝ))| ≤ 1 / 8 := by
          rw [abs_mul, abs_of_nonneg (by linarith [ht.1])]
          nlinarith [ht.2, abs_nonneg ((y (finRotate m (finRotate m i)) 1 : ℝ) - (y (finRotate m i) 1 : ℝ))]
        have htri : 1 / 4 ≤ |(y i 1 : ℝ) + (t / 8) * ((y (finRotate m (finRotate m i)) 1 : ℝ) - (y (finRotate m i) 1 : ℝ)) - q1| := by
          have h1' := abs_sub_abs_le_abs_sub ((y i 1 : ℝ) - q1)
            (-((t / 8) * ((y (finRotate m (finRotate m i)) 1 : ℝ) - (y (finRotate m i) 1 : ℝ))))
          rw [abs_neg, sub_neg_eq_add] at h1'
          have : (y i 1 : ℝ) - q1 + (t / 8) * ((y (finRotate m (finRotate m i)) 1 : ℝ) - (y (finRotate m i) 1 : ℝ)) =
              (y i 1 : ℝ) + (t / 8) * ((y (finRotate m (finRotate m i)) 1 : ℝ) - (y (finRotate m i) 1 : ℝ)) - q1 := by ring
          rw [this] at h1'; linarith
        have ht0 := tent_eq_zero_of_abs_ge htri
        rw [ht0, mul_zero]
      · have hge : (1 : ℤ) ≤ |y i 0 - y v 0| := by
          rcases abs_cases (y i 0 - y v 0) with ⟨habs, _⟩ | ⟨habs, _⟩ <;> omega
        have hger : (1 : ℝ) ≤ |(y i 0 : ℝ) - q0| := by
          simp only [q0]; rw [show (y i 0 : ℝ) - (y v 0 : ℝ) = ((y i 0 - y v 0 : ℤ) : ℝ) by push_cast; ring]
          exact_mod_cast hge
        have hsmall : |(t / 8) * ((y (finRotate m (finRotate m i)) 0 : ℝ) - (y (finRotate m i) 0 : ℝ))| ≤ 1 / 8 := by
          rw [abs_mul, abs_of_nonneg (by linarith [ht.1])]
          nlinarith [ht.2, abs_nonneg ((y (finRotate m (finRotate m i)) 0 : ℝ) - (y (finRotate m i) 0 : ℝ))]
        have htri : 1 / 4 ≤ |(y i 0 : ℝ) + (t / 8) * ((y (finRotate m (finRotate m i)) 0 : ℝ) - (y (finRotate m i) 0 : ℝ)) - q0| := by
          have h1' := abs_sub_abs_le_abs_sub ((y i 0 : ℝ) - q0)
            (-((t / 8) * ((y (finRotate m (finRotate m i)) 0 : ℝ) - (y (finRotate m i) 0 : ℝ))))
          rw [abs_neg, sub_neg_eq_add] at h1'
          have : (y i 0 : ℝ) - q0 + (t / 8) * ((y (finRotate m (finRotate m i)) 0 : ℝ) - (y (finRotate m i) 0 : ℝ)) =
              (y i 0 : ℝ) + (t / 8) * ((y (finRotate m (finRotate m i)) 0 : ℝ) - (y (finRotate m i) 0 : ℝ)) - q0 := by ring
          rw [this] at h1'; linarith
        have ht0 := tent_eq_zero_of_abs_ge htri
        rw [ht0, zero_mul]
    · -- `i ∉ U`: point lies on `[p i, p (finRotate m i)]`
      rcases hadj_dec i with ⟨_, h01, _⟩ | ⟨heq, _⟩
      · -- Horizontal edge avoiding `p v`
        have hseg : ∃ s ∈ Icc (0 : ℝ) 1, (x 0, x 1) = interp2 (p i) (p (finRotate m i)) s := by
          by_cases hpre : (finRotate m).symm i ∈ U
          · simp only [edgeSet, if_neg hiU, if_pos hpre, segment_eq_image, Set.mem_image] at hx
            rcases hx with ⟨t, ht, rfl⟩
            refine ⟨(1 + 7 * t) / 8, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
            ext <;> simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR, mk3_zero, mk3_one,
              interp2, p] <;> ring
          · simp only [edgeSet, if_neg hiU, if_neg hpre, segment_eq_image, Set.mem_image] at hx
            rcases hx with ⟨t, ht, rfl⟩
            refine ⟨t, ht, ?_⟩
            ext <;> simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR, interp2, p]
        rcases hseg with ⟨s, hs, hxy⟩
        have hx0 : x 0 = (interp2 (p i) (p (finRotate m i)) s).1 := congrArg Prod.fst hxy
        have hx1 : x 1 = (interp2 (p i) (p (finRotate m i)) s).2 := congrArg Prod.snd hxy
        rw [hx0, hx1]
        exact seg_away_from_int h01 hpi hpni hs
      · -- Vertical edge not in `U`: fixed at `p i ≠ p v`
        have hpre : (finRotate m).symm i ∉ U := fun hmem => by
          have hvp := hUsub hmem
          have hpeq := (Finset.mem_filter.mp hvp).2
          have hprev_v := (hvert_props _ hpeq).2.2.2.2.1
          simp only [Equiv.apply_symm_apply] at hprev_v
          exact hprev_v heq
        simp only [edgeSet, if_neg hiU, if_neg hpre, segment_eq_image, Set.mem_image] at hx
        rcases hx with ⟨t, _, rfl⟩
        have hx0 : ((1 - t) • yR y i + t • yR y (finRotate m i)) 0 = (y i 0 : ℝ) := by
          have h0 : (y (finRotate m i) 0 : ℝ) = (y i 0 : ℝ) := by exact_mod_cast (congrArg Prod.fst heq).symm
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR, h0]; ring
        have hx1 : ((1 - t) • yR y i + t • yR y (finRotate m i)) 1 = (y i 1 : ℝ) := by
          have h1' : (y (finRotate m i) 1 : ℝ) = (y i 1 : ℝ) := by exact_mod_cast (congrArg Prod.snd heq).symm
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR, h1']; ring
        rw [hx0, hx1]
        exact int_away_from_int hpi
  -- Helper: on the incoming horizontal edge `i` with `finRotate m i = v`, every point has `z = z0`
  have hincoming_z : ∀ i : Fin m, finRotate m i = v → ∀ x ∈ edgeSet y U i, x 2 = z0 := by
    intro i hniv x hx
    have hi_horiz : p i ≠ p (finRotate m i) := by
      rw [hniv]
      have hiv_eq : i = ⟨v.val - 1, by omega⟩ := by
        apply Fin.ext
        dsimp only
        rcases hcyc i with h | ⟨h, _⟩
        · rw [hniv] at h; omega
        · rw [hniv] at h; omega
      rw [hiv_eq]; exact hpred_horiz
    have hiU : i ∉ U := fun h => hi_horiz (Finset.mem_filter.mp (hUsub h)).2
    have hiz : y i 2 = y v 2 := by
      rcases hadj_dec i with ⟨hz, _, _⟩ | ⟨heq, _⟩
      · rwa [hniv] at hz
      · exact (hi_horiz heq).elim
    by_cases hpre : (finRotate m).symm i ∈ U
    · simp only [edgeSet, if_neg hiU, if_pos hpre, segment_eq_image, Set.mem_image] at hx
      rcases hx with ⟨t, _, rfl⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mk3_two, yR, hniv, hiz, z0]; ring
    · simp only [edgeSet, if_neg hiU, if_neg hpre, segment_eq_image, Set.mem_image] at hx
      rcases hx with ⟨t, _, rfl⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR, hniv, hiz, z0]; ring
  -- Helper: `edgeSet y U v = segment ℝ (yR y v) (yR y w)` and `edgeSet y U w = segment ℝ (yR y w) (yR y (finRotate m w))`
  have hsymm_v_not : (finRotate m).symm v ∉ U := fun h => by
    have hpeq := (Finset.mem_filter.mp (hUsub h)).2
    have hnh := (hvert_props _ hpeq).2.2.2.2.1
    simp only [Equiv.apply_symm_apply] at hnh
    exact hnh hv_eq
  have hw_not_U : w ∉ U := fun h => hw_horiz (Finset.mem_filter.mp (hUsub h)).2
  have hsymm_w : (finRotate m).symm w = v := Equiv.symm_apply_apply (finRotate m) v
  -- Helper: 1D image of `[0, 1]` under `μ ↦ μ + (1/8) * tent μ` is `[1/8, 1]`
  have htent_img : ∀ s ∈ Icc (1 / 8 : ℝ) 1, ∃ μ ∈ Icc (0 : ℝ) 1, μ + (1 / 8) * tent μ = s := by
    intro s hs
    rcases le_or_gt s (1 / 4) with hle | hgt
    · refine ⟨2 * s - 1 / 4, ⟨by linarith [hs.1], by linarith⟩, ?_⟩
      unfold tent
      rw [abs_of_nonneg (by linarith [hs.1]), max_eq_right (by linarith)]; ring
    · refine ⟨s, ⟨by linarith, hs.2⟩, ?_⟩
      rw [tent_eq_zero_of_abs_ge (by rw [abs_of_nonneg (by linarith)]; linarith)]; ring
  have htent_mem : ∀ μ ∈ Icc (0 : ℝ) 1, μ + (1 / 8) * tent μ ∈ Icc (1 / 8 : ℝ) 1 := by
    intro μ hμ
    unfold tent
    rw [abs_of_nonneg hμ.1]
    rcases le_or_gt μ (1 / 4) with hle | hgt
    · rw [max_eq_right (by linarith)]; constructor <;> linarith [hμ.1]
    · rw [max_eq_left (by linarith)]; constructor <;> linarith [hμ.2]
  rcases unit_step_cases (a := p w) (b := p (finRotate m w)) hw_dec.2 with ⟨hdy0, hdx1⟩ | ⟨hdx0, hdy1⟩
  · exact stage1_tilt_step_x y hvU w rfl hvw hw_not_U hsymm_v_not hsymm_w hw_dec.1
      z0 z1 q0 q1 rfl rfl rfl rfl hq0w hq1w ramp hramp_c hramp_0 hramp_1 hramp_b hramp_lin
      haway_edge hincoming_z htent_img htent_mem hdy0 hdx1
  · exact stage1_tilt_step_y y hvU w rfl hvw hw_not_U hsymm_v_not hsymm_w hw_dec.1
      z0 z1 q0 q1 rfl rfl rfl rfl hq0w hq1w ramp hramp_c hramp_0 hramp_1 hramp_b hramp_lin
      haway_edge hincoming_z htent_img htent_mem hdx0 hdy1

private lemma stage1_tilt_all {m : ℕ} (y : Fin m → Fin 3 → ℤ)
    (hadj_dec : ∀ i : Fin m,
      (y i 2 = y (finRotate m i) 2 ∧
        |y i 0 - y (finRotate m i) 0| + |y i 1 - y (finRotate m i) 1| = 1 ∧
        (y i 0, y i 1) ≠ (y (finRotate m i) 0, y (finRotate m i) 1)) ∨
      ((y i 0, y i 1) = (y (finRotate m i) 0, y (finRotate m i) 1) ∧
        |y i 2 - y (finRotate m i) 2| = 1))
    (hvert_props : ∀ v : Fin m, (y v 0, y v 1) = (y (finRotate m v) 0, y (finRotate m v) 1) →
      0 < v.val ∧ v.val + 1 < m ∧ (finRotate m v).val = v.val + 1 ∧
      (∀ k : Fin m, (y k 0, y k 1) = (y v 0, y v 1) → k = v ∨ k = finRotate m v) ∧
      (y (finRotate m v) 0, y (finRotate m v) 1) ≠
        (y (finRotate m (finRotate m v)) 0, y (finRotate m (finRotate m v)) 1) ∧
      (y ⟨v.val - 1, by omega⟩ 0, y ⟨v.val - 1, by omega⟩ 1) ≠ (y v 0, y v 1)) :
    AmbientIsotopic (curve y)
      (curveTilt y (Finset.univ.filter fun i =>
        (y i 0, y i 1) = (y (finRotate m i) 0, y (finRotate m i) 1))) := by
  let V_all : Finset (Fin m) := Finset.univ.filter fun i =>
    (y i 0, y i 1) = (y (finRotate m i) 0, y (finRotate m i) 1)
  have hcurveTilt_empty : curveTilt y ∅ = curve y := by
    ext x
    simp only [curveTilt, edgeSet, curve, Set.mem_iUnion, Finset.notMem_empty, if_false]
    rfl
  have hrec : ∀ U : Finset (Fin m), U ⊆ V_all → AmbientIsotopic (curve y) (curveTilt y U) := by
    intro U
    induction U using Finset.induction_on with
    | empty => intro _; rw [hcurveTilt_empty]; exact ambient_refl _
    | @insert v U hvU ih =>
      intro hsub
      have hvV : v ∈ V_all := hsub (Finset.mem_insert_self v U)
      have hUsub : U ⊆ V_all := fun x hx => hsub (Finset.mem_insert_of_mem hx)
      exact ambient_trans (ih hUsub) (stage1_tilt_step y hadj_dec hvert_props hUsub hvV hvU)
  exact hrec V_all Subset.rfl

/-! ### Section 6: Stage 2 (crossing height alignment) and Stages 3-6 (shift + two-arc unknotting) -/

private lemma stage2_align_crossings {L : ℕ} (hL_pos : 0 < L) (q : Fin L → ℤ × ℤ)
    (hq_double : ∀ a b : Fin L, a.val < b.val → q a = q b →
      ∀ k : Fin L, q k = q a → k = a ∨ k = b)
    (piFn : ℝ → ℝ × ℝ) (hpi_cont : Continuous piFn)
    (hpi_nat : ∀ k : Fin L, piFn (k.val : ℝ) = toR2 (q k))
    (hpi_L : piFn (L : ℝ) = toR2 (q ⟨0, hL_pos⟩))
    (z1Fn : ℝ → ℝ) (hz1_contOn : ContinuousOn z1Fn (Icc 0 (L : ℝ)))
    (hz1_zero_L : z1Fn 0 = z1Fn (L : ℝ))
    (hz1_desc : ∀ a b : Fin L, a.val < b.val → q a = q b → z1Fn (b.val : ℝ) < z1Fn (a.val : ℝ)) :
    ∃ z2Fn : ℝ → ℝ, ContinuousOn z2Fn (Icc 0 (L : ℝ)) ∧
      AmbientIsotopic
        ((fun s => mk3 (piFn s).1 (piFn s).2 (z1Fn s)) '' Icc 0 (L : ℝ))
        ((fun s => mk3 (piFn s).1 (piFn s).2 (z2Fn s)) '' Icc 0 (L : ℝ)) ∧
      z2Fn 0 = z2Fn (L : ℝ) ∧
      (∀ a b : Fin L, a.val < b.val → q a = q b →
        z2Fn (a.val : ℝ) = -(a.val : ℝ) ∧ z2Fn (b.val : ℝ) = -(b.val : ℝ)) := by
  let Γ₁ : Set (Fin 3 → ℝ) := (fun s => mk3 (piFn s).1 (piFn s).2 (z1Fn s)) '' Icc 0 (L : ℝ)
  let Cross : Finset (Fin L × Fin L) := Finset.univ.filter fun e => e.1.val < e.2.val ∧ q e.1 = q e.2
  have hrec : ∀ U : Finset (Fin L × Fin L), U ⊆ Cross →
      ∃ zU : ℝ → ℝ, ContinuousOn zU (Icc 0 (L : ℝ)) ∧
        AmbientIsotopic Γ₁ ((fun s => mk3 (piFn s).1 (piFn s).2 (zU s)) '' Icc 0 (L : ℝ)) ∧
        zU 0 = zU (L : ℝ) ∧
        (∀ e ∈ U, zU (e.1.val : ℝ) = -(e.1.val : ℝ) ∧ zU (e.2.val : ℝ) = -(e.2.val : ℝ)) ∧
        (∀ e ∈ Cross \ U, zU (e.1.val : ℝ) = z1Fn (e.1.val : ℝ) ∧
          zU (e.2.val : ℝ) = z1Fn (e.2.val : ℝ)) := by
    intro U
    induction U using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨z1Fn, hz1_contOn, ambient_refl _, hz1_zero_L, fun _ h => (Finset.notMem_empty _ h).elim,
        fun _ _ => ⟨rfl, rfl⟩⟩
    | @insert e U heU ih =>
      intro hsub
      have heC : e ∈ Cross := hsub (Finset.mem_insert_self e U)
      have hUsub : U ⊆ Cross := fun x hx => hsub (Finset.mem_insert_of_mem hx)
      obtain ⟨zU, hzU_c, hisoU, h0L, hdone, htodo⟩ := ih hUsub
      obtain ⟨hlt, hqe⟩ := (Finset.mem_filter.mp heC).2
      have hall_e := hq_double e.1 e.2 hlt hqe
      have hcur := htodo e (Finset.mem_sdiff.mpr ⟨heC, heU⟩)
      have hz_lt : z1Fn (e.2.val : ℝ) < z1Fn (e.1.val : ℝ) := hz1_desc e.1 e.2 hlt hqe
      have hw_lt : -(e.2.val : ℝ) < -(e.1.val : ℝ) := by
        have : (e.1.val : ℝ) < (e.2.val : ℝ) := Nat.cast_lt.mpr hlt
        linarith
      let q0 : ℝ := ((q e.1).1 : ℝ)
      let q1 : ℝ := ((q e.1).2 : ℝ)
      let ΓU := (fun s => mk3 (piFn s).1 (piFn s).2 (zU s)) '' Icc 0 (L : ℝ)
      have hstep := iso_crossAffine ΓU q0 q1 (z1Fn (e.2.val : ℝ)) (z1Fn (e.1.val : ℝ))
        (-(e.2.val : ℝ)) (-(e.1.val : ℝ)) hz_lt hw_lt
      let kslope := (-(e.1.val : ℝ) - -(e.2.val : ℝ)) / (z1Fn (e.1.val : ℝ) - z1Fn (e.2.val : ℝ))
      let φ : (Fin 3 → ℝ) → ℝ := fun x => tent (x 0 - q0) * tent (x 1 - q1)
      let ψ : ℝ → ℝ := fun z => -(e.2.val : ℝ) + kslope * (z - z1Fn (e.2.val : ℝ))
      let zU' : ℝ → ℝ := fun s =>
        let x := mk3 (piFn s).1 (piFn s).2 (zU s)
        (1 - φ x) * zU s + φ x * ψ (zU s)
      have hφ_pi : ContinuousOn (fun s => φ (mk3 (piFn s).1 (piFn s).2 (zU s))) (Icc 0 (L : ℝ)) := by
        have h1' : Continuous (fun s => tent ((piFn s).1 - q0) * tent ((piFn s).2 - q1)) :=
          (continuous_tent.comp ((continuous_fst.comp hpi_cont).sub continuous_const)).mul
            (continuous_tent.comp ((continuous_snd.comp hpi_cont).sub continuous_const))
        exact h1'.continuousOn
      have hψ_c : Continuous ψ :=
        continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))
      have hzU'_c : ContinuousOn zU' (Icc 0 (L : ℝ)) :=
        ((continuousOn_const.sub hφ_pi).mul hzU_c).add (hφ_pi.mul (hψ_c.comp_continuousOn hzU_c))
      have himg_eq : ((fun x => mk3 (x 0) (x 1) ((1 - φ x) * x 2 + φ x * ψ (x 2))) '' ΓU) =
          (fun s => mk3 (piFn s).1 (piFn s).2 (zU' s)) '' Icc 0 (L : ℝ) := by
        ext x; simp only [ΓU, Set.mem_image]
        constructor
        · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
          exact ⟨s, hs, by simp [zU', mk3_zero, mk3_one, mk3_two]⟩
        · rintro ⟨s, hs, rfl⟩
          exact ⟨mk3 (piFn s).1 (piFn s).2 (zU s), ⟨s, hs, rfl⟩, by simp [zU', mk3_zero, mk3_one, mk3_two]⟩
      have hφ_at_e : φ (mk3 (piFn (e.1.val : ℝ)).1 (piFn (e.1.val : ℝ)).2 (zU (e.1.val : ℝ))) = 1 ∧
          φ (mk3 (piFn (e.2.val : ℝ)).1 (piFn (e.2.val : ℝ)).2 (zU (e.2.val : ℝ))) = 1 := by
        simp only [φ, mk3_zero, mk3_one, hpi_nat, ← hqe, toR2, q0, q1, sub_self, tent_zero, mul_one,
          and_self]
      have hφ_other : ∀ e' ∈ Cross, e' ≠ e → q e'.1 ≠ q e.1 := by
        intro e' he' hne hsame
        obtain ⟨hlt', hqe'⟩ := (Finset.mem_filter.mp he').2
        have h1' := hall_e e'.1 hsame
        have h2' := hall_e e'.2 (hqe'.symm.trans hsame)
        rcases h1' with h1' | h1' <;> rcases h2' with h2' | h2'
        · rw [h1', h2'] at hlt'; omega
        · exact hne (Prod.ext h1' h2')
        · rw [h1', h2'] at hlt'; omega
        · rw [h1', h2'] at hlt'; omega
      have hψ_lo : ψ (z1Fn (e.2.val : ℝ)) = -(e.2.val : ℝ) := by simp [ψ]
      have hψ_hi : ψ (z1Fn (e.1.val : ℝ)) = -(e.1.val : ℝ) := by
        simp only [ψ, kslope]
        rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hz_lt.ne')]; ring
      refine ⟨zU', hzU'_c, ambient_trans hisoU (himg_eq ▸ hstep), ?_, ?_, ?_⟩
      · have hpi0 : piFn 0 = toR2 (q ⟨0, hL_pos⟩) := by simpa using hpi_nat ⟨0, hL_pos⟩
        simp only [zU', hpi0, hpi_L, h0L]
      · intro e' he'
        rcases Finset.mem_insert.mp he' with rfl | he'U
        · constructor <;> dsimp only [zU']
          · rw [hφ_at_e.1, hcur.1, hψ_hi]; ring
          · rw [hφ_at_e.2, hcur.2, hψ_lo]; ring
        · have hne : e' ≠ e := fun h => heU (h ▸ he'U)
          have hqne := hφ_other e' (hUsub he'U) hne
          have hqe' := (Finset.mem_filter.mp (hUsub he'U)).2.2
          have hφ0 : φ (mk3 (piFn (e'.1.val : ℝ)).1 (piFn (e'.1.val : ℝ)).2 (zU (e'.1.val : ℝ))) = 0 := by
            simp only [φ, mk3_zero, mk3_one, hpi_nat, toR2, q0, q1]; exact int_away_from_int hqne
          have hφ0' : φ (mk3 (piFn (e'.2.val : ℝ)).1 (piFn (e'.2.val : ℝ)).2 (zU (e'.2.val : ℝ))) = 0 := by
            simp only [φ, mk3_zero, mk3_one, hpi_nat, ← hqe', toR2, q0, q1]; exact int_away_from_int hqne
          have hd := hdone e' he'U
          constructor <;> dsimp only [zU']
          · rw [hφ0, hd.1]; ring
          · rw [hφ0', hd.2]; ring
      · intro e' he'
        obtain ⟨he'C, he'not⟩ := Finset.mem_sdiff.mp he'
        have hne : e' ≠ e := fun h => he'not (Finset.mem_insert.mpr (.inl h))
        have hnotU : e' ∉ U := fun h => he'not (Finset.mem_insert.mpr (.inr h))
        have hqne := hφ_other e' he'C hne
        have hqe' := (Finset.mem_filter.mp he'C).2.2
        have hφ0 : φ (mk3 (piFn (e'.1.val : ℝ)).1 (piFn (e'.1.val : ℝ)).2 (zU (e'.1.val : ℝ))) = 0 := by
          simp only [φ, mk3_zero, mk3_one, hpi_nat, toR2, q0, q1]; exact int_away_from_int hqne
        have hφ0' : φ (mk3 (piFn (e'.2.val : ℝ)).1 (piFn (e'.2.val : ℝ)).2 (zU (e'.2.val : ℝ))) = 0 := by
          simp only [φ, mk3_zero, mk3_one, hpi_nat, ← hqe', toR2, q0, q1]; exact int_away_from_int hqne
        have ht' := htodo e' (Finset.mem_sdiff.mpr ⟨he'C, hnotU⟩)
        constructor <;> dsimp only [zU']
        · rw [hφ0, ht'.1]; ring
        · rw [hφ0', ht'.2]; ring
  obtain ⟨z2Fn, hz2_c, hiso, h0L, hcross, _⟩ := hrec Cross Subset.rfl
  exact ⟨z2Fn, hz2_c, hiso, h0L, fun a b hab hqab =>
    hcross (a, b) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab, hqab⟩)⟩

private lemma stage3456_to_square {L : ℕ} (hL_ge4 : 4 ≤ L) (q : Fin L → ℤ × ℤ)
    (hq_step : ∀ k : Fin L,
      |(q k).1 - (q (finRotate L k)).1| + |(q k).2 - (q (finRotate L k)).2| = 1)
    (hq_unique : ∀ a b : Fin L,
      ((q a = q b ∧ q (finRotate L a) = q (finRotate L b)) ∨
       (q a = q (finRotate L b) ∧ q (finRotate L a) = q b)) → a = b)
    (hq0_uniq : ∀ j : Fin L, q j = q ⟨0, by omega⟩ → j.val = 0)
    (piFn : ℝ → ℝ × ℝ) (hpi_cont : Continuous piFn)
    (hpi_seg : ∀ (k : ℕ) (hk : k < L) (s : ℝ), s ∈ Icc (k : ℝ) ((k : ℝ) + 1) →
      piFn s = interp2 (q ⟨k, hk⟩) (q (finRotate L ⟨k, hk⟩)) (s - (k : ℝ)))
    (hpi_nat : ∀ k : Fin L, piFn (k.val : ℝ) = toR2 (q k))
    (hpi_L : piFn (L : ℝ) = toR2 (q ⟨0, by omega⟩))
    (z2Fn : ℝ → ℝ) (hz2_c : ContinuousOn z2Fn (Icc 0 (L : ℝ)))
    (hz2_0L : z2Fn 0 = z2Fn (L : ℝ))
    (hz2_cross : ∀ a b : Fin L, a.val < b.val → q a = q b →
      z2Fn (a.val : ℝ) = -(a.val : ℝ) ∧ z2Fn (b.val : ℝ) = -(b.val : ℝ)) :
    AmbientIsotopic
      ((fun s => mk3 (piFn s).1 (piFn s).2 (z2Fn s)) '' Icc 0 (L : ℝ))
      (curve square) := by
  have hL_pos : 0 < L := by omega
  let M : ℝ := (L : ℝ) - 1
  have hM3 : 3 ≤ M := by
    have : (4 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_ge4
    linarith
  let zTarget : ℝ → ℝ := fun s => if s ≤ M then -s else -M + M * (s - M)
  have hzT_c : Continuous zTarget := by
    refine Continuous.if_le continuous_neg
      (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const)))
      continuous_id continuous_const fun s hs => ?_
    rw [hs]; ring
  let δ : ℝ → ℝ := fun s => zTarget s - z2Fn s
  have hδ_c : ContinuousOn δ (Icc 0 (L : ℝ)) := hzT_c.continuousOn.sub hz2_c
  -- `piFn s₁ = piFn s₂` on `[0, L]` implies `δ s₁ = δ s₂`
  have hδ_well : ∀ s₁ ∈ Icc (0 : ℝ) (L : ℝ), ∀ s₂ ∈ Icc (0 : ℝ) (L : ℝ),
      piFn s₁ = piFn s₂ → δ s₁ = δ s₂ := by
    intro s₁ hs₁ s₂ hs₂ hpeq
    -- Express `s₁ ∈ [k₁, k₁ + 1]` and `s₂ ∈ [k₂, k₂ + 1]`
    have hex : ∀ s ∈ Icc (0 : ℝ) (L : ℝ), ∃ k : Fin L, s ∈ Icc (k.val : ℝ) ((k.val : ℝ) + 1) := by
      intro s hs
      rcases hs.2.eq_or_lt with rfl | hlt
      · refine ⟨⟨L - 1, by omega⟩, ?_, ?_⟩ <;>
          · push_cast [show 1 ≤ L by omega]; linarith
      · exact ⟨⟨⌊s⌋₊, (Nat.floor_lt hs.1).mpr hlt⟩, Nat.floor_le hs.1, (Nat.lt_floor_add_one s).le⟩
    obtain ⟨k₁, hk₁⟩ := hex s₁ hs₁
    obtain ⟨k₂, hk₂⟩ := hex s₂ hs₂
    rw [hpi_seg k₁.val k₁.isLt s₁ hk₁, hpi_seg k₂.val k₂.isLt s₂ hk₂] at hpeq
    by_cases hk : k₁ = k₂
    · subst hk
      -- Same unit segment: `interp2` is injective since endpoints differ
      have hne_end : q k₁ ≠ q (finRotate L k₁) := fun h => by
        have hst := hq_step k₁
        rw [h, sub_self, sub_self, abs_zero, add_zero] at hst; omega
      have hs_eq : s₁ = s₂ := by
        have h0 := congrArg Prod.fst hpeq
        have h1' := congrArg Prod.snd hpeq
        simp only [interp2] at h0 h1'
        by_cases hx : (q k₁).1 = (q (finRotate L k₁)).1
        · have hy' : (q k₁).2 ≠ (q (finRotate L k₁)).2 := fun hy' => hne_end (Prod.ext hx hy')
          have hd : ((q (finRotate L k₁)).2 : ℝ) - ((q k₁).2 : ℝ) ≠ 0 := by
            intro h; apply hy'; exact_mod_cast (sub_eq_zero.mp h).symm
          have hmul : (s₁ - s₂) * (((q (finRotate L k₁)).2 : ℝ) - ((q k₁).2 : ℝ)) = 0 := by linarith
          rcases mul_eq_zero.mp hmul with h | h
          · linarith
          · exact (hd h).elim
        · have hd : ((q (finRotate L k₁)).1 : ℝ) - ((q k₁).1 : ℝ) ≠ 0 := by
            intro h; apply hx; exact_mod_cast (sub_eq_zero.mp h).symm
          have hmul : (s₁ - s₂) * (((q (finRotate L k₁)).1 : ℝ) - ((q k₁).1 : ℝ)) = 0 := by linarith
          rcases mul_eq_zero.mp hmul with h | h
          · linarith
          · exact (hd h).elim
      rw [hs_eq]
    · -- Different unit segments: by `unit_seg_disjoint`, both parameters are 0 or 1!
      have hne_seg : ¬ ((q k₁ = q k₂ ∧ q (finRotate L k₁) = q (finRotate L k₂)) ∨
          (q k₁ = q (finRotate L k₂) ∧ q (finRotate L k₁) = q k₂)) := fun h => hk (hq_unique k₁ k₂ h)
      obtain ⟨ht₁, ht₂⟩ := unit_seg_disjoint (hq_step k₁) (hq_step k₂) hne_seg
        ⟨by linarith [hk₁.1], by linarith [hk₁.2]⟩ ⟨by linarith [hk₂.1], by linarith [hk₂.2]⟩ hpeq
      -- So `s₁` and `s₂` are integers `n₁, n₂ ∈ {0, ..., L}`!
      have hisInt : ∀ (k : Fin L) (s : ℝ), (s - (k.val : ℝ) = 0 ∨ s - (k.val : ℝ) = 1) →
          ∃ n : ℕ, n ≤ L ∧ s = (n : ℝ) ∧
            ((hn : n < L) → piFn s = toR2 (q ⟨n, hn⟩)) ∧
            (n = L → piFn s = toR2 (q ⟨0, hL_pos⟩)) := by
        intro k s h01
        rcases h01 with h0 | h1'
        · refine ⟨k.val, k.isLt.le, by linarith, fun _ => by rw [show s = (k.val : ℝ) by linarith]; exact hpi_nat k,
            fun h => by omega⟩
        · refine ⟨k.val + 1, k.isLt, by push_cast; linarith, fun hlt => ?_, fun heq => ?_⟩
          · rw [show s = ((k.val + 1 : ℕ) : ℝ) by push_cast; linarith]
            exact hpi_nat ⟨k.val + 1, hlt⟩
          · rw [show s = (L : ℝ) by rw [← heq]; push_cast; linarith]; exact hpi_L
      obtain ⟨n₁, hn₁le, rfl, hpi₁_lt, hpi₁_L⟩ := hisInt k₁ s₁ ht₁
      obtain ⟨n₂, hn₂le, rfl, hpi₂_lt, hpi₂_L⟩ := hisInt k₂ s₂ ht₂
      have hpeq' : piFn (n₁ : ℝ) = piFn (n₂ : ℝ) := by
        rw [hpi_seg k₁.val k₁.isLt _ hk₁, hpi_seg k₂.val k₂.isLt _ hk₂]; exact hpeq
      have htoR2_inj : Function.Injective toR2 := fun a b h => by
        have h1' : (a.1 : ℝ) = (b.1 : ℝ) := congrArg Prod.fst h
        have h2' : (a.2 : ℝ) = (b.2 : ℝ) := congrArg Prod.snd h
        exact Prod.ext (by exact_mod_cast h1') (by exact_mod_cast h2')
      have hδ0L : δ 0 = δ (L : ℝ) := by
        simp only [δ, zTarget, if_pos (by linarith : (0 : ℝ) ≤ M),
          if_neg (by linarith : ¬ (L : ℝ) ≤ M), hz2_0L]
        have : (L : ℝ) - M = 1 := by simp [M]
        rw [this]; ring
      by_cases h1L : n₁ = L
      · subst n₁
        by_cases h2L : n₂ = L
        · subst n₂; rfl
        · have h2lt : n₂ < L := by omega
          have hq2 := htoR2_inj ((hpi₁_L rfl).symm.trans (hpeq'.trans (hpi₂_lt h2lt)))
          have hn20 : n₂ = 0 := hq0_uniq ⟨n₂, h2lt⟩ hq2.symm
          subst n₂; simpa using hδ0L.symm
      by_cases h2L : n₂ = L
      · subst n₂
        have h1lt : n₁ < L := by omega
        have hq1 := htoR2_inj ((hpi₁_lt h1lt).symm.trans (hpeq'.trans (hpi₂_L rfl)))
        have hn10 : n₁ = 0 := hq0_uniq ⟨n₁, h1lt⟩ hq1
        subst n₁; simpa using hδ0L
      · have h1lt : n₁ < L := by omega
        have h2lt : n₂ < L := by omega
        have hq12 := htoR2_inj ((hpi₁_lt h1lt).symm.trans (hpeq'.trans (hpi₂_lt h2lt)))
        rcases lt_trichotomy n₁ n₂ with hlt | rfl | hgt
        · have hz2 := hz2_cross ⟨n₁, h1lt⟩ ⟨n₂, h2lt⟩ hlt hq12
          have h1M : (n₁ : ℝ) ≤ M := by
            have : (n₁ : ℝ) ≤ (L : ℝ) - 1 := by
              have : n₁ + 1 ≤ L := by omega
              have hr : (n₁ : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast this
              linarith
            exact this
          have h2M : (n₂ : ℝ) ≤ M := by
            have : n₂ + 1 ≤ L := by omega
            have hr : (n₂ : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast this
            linarith
          simp only [δ, zTarget, if_pos h1M, if_pos h2M, hz2.1, hz2.2, sub_self]
        · rfl
        · have hz2 := hz2_cross ⟨n₂, h2lt⟩ ⟨n₁, h1lt⟩ hgt hq12.symm
          have h1M : (n₁ : ℝ) ≤ M := by
            have : n₁ + 1 ≤ L := by omega
            have hr : (n₁ : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast this
            linarith
          have h2M : (n₂ : ℝ) ≤ M := by
            have : n₂ + 1 ≤ L := by omega
            have hr : (n₂ : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast this
            linarith
          simp only [δ, zTarget, if_pos h1M, if_pos h2M, hz2.1, hz2.2, sub_self]
  -- Apply Tietze extension on the compact set `K = (fun s => ![(piFn s).1, (piFn s).2]) '' Icc 0 L`
  let pi2 : ℝ → Fin 2 → ℝ := fun s => ![(piFn s).1, (piFn s).2]
  have hpi2_c : Continuous pi2 := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_fst.comp hpi_cont
    · exact continuous_snd.comp hpi_cont
  let K : Set (Fin 2 → ℝ) := pi2 '' Icc 0 (L : ℝ)
  have hK_compact : IsCompact K := isCompact_Icc.image hpi2_c
  have hK_closed : IsClosed K := hK_compact.isClosed
  let fK : K → ℝ := fun x => δ (Classical.choose x.2)
  have hfK_eq : ∀ s (hs : s ∈ Icc (0 : ℝ) (L : ℝ)), fK ⟨pi2 s, ⟨s, hs, rfl⟩⟩ = δ s := by
    intro s hs
    have hch := Classical.choose_spec (show pi2 s ∈ K from ⟨s, hs, rfl⟩)
    apply hδ_well _ hch.1 _ hs
    ext
    · exact congrFun hch.2 0
    · exact congrFun hch.2 1
  have hfK_c : Continuous fK := by
    let g : Icc (0 : ℝ) (L : ℝ) → K := fun s => ⟨pi2 s.1, ⟨s.1, s.2, rfl⟩⟩
    have hg_c : Continuous g := (hpi2_c.comp continuous_subtype_val).subtype_mk _
    have hg_surj : Function.Surjective g := fun x => by
      rcases x.2 with ⟨s, hs, hse⟩
      exact ⟨⟨s, hs⟩, Subtype.ext hse⟩
    have : CompactSpace (Icc (0 : ℝ) (L : ℝ)) := isCompact_iff_compactSpace.mp isCompact_Icc
    have hg_quot : Topology.IsQuotientMap g := (hg_c.isClosedMap).isQuotientMap hg_c hg_surj
    rw [hg_quot.continuous_iff]
    have hcomp : fK ∘ g = fun s : Icc (0 : ℝ) (L : ℝ) => δ s.1 := by
      funext s; exact hfK_eq s.1 s.2
    rw [hcomp]
    exact hδ_c.comp_continuous continuous_subtype_val fun s => s.2
  obtain ⟨Δ, _, hΔ_eq⟩ := ContinuousMap.exists_restrict_eq_forall_mem_of_closed
    ⟨fK, hfK_c⟩ (t := univ) (fun _ => mem_univ _) univ_nonempty hK_closed
  have hΔ_on : ∀ s ∈ Icc (0 : ℝ) (L : ℝ), Δ ![(piFn s).1, (piFn s).2] = zTarget s - z2Fn s := by
    intro s hs
    have h1' := congrFun (congrArg DFunLike.coe hΔ_eq) ⟨pi2 s, ⟨s, hs, rfl⟩⟩
    exact h1'.trans (hfK_eq s hs)
  let Γ₂ : Set (Fin 3 → ℝ) := (fun s => mk3 (piFn s).1 (piFn s).2 (z2Fn s)) '' Icc 0 (L : ℝ)
  let Γ₃ : Set (Fin 3 → ℝ) := (fun s => mk3 (piFn s).1 (piFn s).2 (zTarget s)) '' Icc 0 (L : ℝ)
  have hiso_stage3 : AmbientIsotopic Γ₂ Γ₃ := by
    have h := iso_zShift Γ₂ Δ Δ.continuous
    convert h using 1
    ext x; simp only [Γ₂, Γ₃, Set.mem_image]
    constructor
    · rintro ⟨s, hs, rfl⟩
      refine ⟨mk3 (piFn s).1 (piFn s).2 (z2Fn s), ⟨s, hs, rfl⟩, ?_⟩
      apply mk3_ext
      · rfl
      · rfl
      · simp only [mk3_zero, mk3_one, mk3_two, hΔ_on s hs]; ring
    · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
      refine ⟨s, hs, ?_⟩
      apply mk3_ext
      · rfl
      · rfl
      · simp only [mk3_zero, mk3_one, mk3_two, hΔ_on s hs]; ring
  -- Stages 4-6: Express `Γ₃` as a two-arc descending curve on `[-M, 0]` and apply `iso_twoArc_square`
  let P₁ : ℝ → ℝ × ℝ := fun z => piFn (-z)
  let P₂ : ℝ → ℝ × ℝ := fun z =>
    interp2 (q ⟨L - 1, by omega⟩) (q ⟨0, hL_pos⟩) ((z + M) / M)
  have hP₁_c : Continuous P₁ := hpi_cont.comp continuous_neg
  have hP₂_c : Continuous P₂ := by
    unfold P₂ interp2
    have hfrac : Continuous (fun z : ℝ => (z + M) / M) :=
      (continuous_id.add continuous_const).div_const M
    refine Continuous.prodMk ?_ ?_ <;>
      exact ((continuous_const.sub hfrac).mul continuous_const).add (hfrac.mul continuous_const)
  have hMpos : 0 < M := by linarith
  have hΓ₃_eq : Γ₃ =
      (fun z => mk3 (P₁ z).1 (P₁ z).2 z) '' Icc (-M) 0 ∪
      (fun z => mk3 (P₂ z).1 (P₂ z).2 z) '' Icc (-M) 0 := by
    have hsplit : Icc (0 : ℝ) (L : ℝ) = Icc 0 M ∪ Icc M (L : ℝ) := by
      have : M ≤ (L : ℝ) := by simp [M]
      exact (Icc_union_Icc_eq_Icc (by linarith) this).symm
    have hML : M + 1 = (L : ℝ) := by simp [M]
    have hrot_last : finRotate L ⟨L - 1, by omega⟩ = ⟨0, hL_pos⟩ := by
      apply Fin.ext
      rcases OMA.R_knotted_polygon_growth_rate_equals_unknot_R2_H2_R1_H2_R1_H1_R1.cyclic_next
        (⟨L - 1, by omega⟩ : Fin L) with h | ⟨h, _⟩ <;> (dsimp only at *; omega)
    have hpi_last : ∀ s ∈ Icc M (L : ℝ),
        piFn s = interp2 (q ⟨L - 1, by omega⟩) (q ⟨0, hL_pos⟩) (s - M) := by
      intro s hs
      have hM_eq : ((L - 1 : ℕ) : ℝ) = M := by simp only [M]; push_cast [show 1 ≤ L by omega]; ring
      have hs' : s ∈ Icc ((L - 1 : ℕ) : ℝ) (((L - 1 : ℕ) : ℝ) + 1) := by
        rw [hM_eq]; exact ⟨hs.1, by linarith [hs.2]⟩
      rw [hpi_seg (L - 1) (by omega) s hs', hM_eq]
      simp only [hrot_last]
    dsimp only [Γ₃]
    rw [hsplit, Set.image_union]
    congr 1
    · ext x; simp only [Set.mem_image]
      constructor
      · rintro ⟨s, hs, rfl⟩
        exact ⟨-s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, by simp [P₁, zTarget, if_pos hs.2]⟩
      · rintro ⟨z, hz, rfl⟩
        have hzm : -z ≤ M := by linarith [hz.1]
        exact ⟨-z, ⟨by linarith [hz.2], hzm⟩, by simp [P₁, zTarget, if_pos hzm]⟩
    · ext x; simp only [Set.mem_image]
      constructor
      · rintro ⟨s, hs, rfl⟩
        refine ⟨-M + M * (s - M), ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩, ?_⟩
        have hfrac : (-M + M * (s - M) + M) / M = s - M := by field_simp [hMpos.ne']; ring
        have hzT : zTarget s = -M + M * (s - M) := by
          unfold zTarget; split_ifs with hle
          · have : s = M := le_antisymm hle hs.1; rw [this]; ring
          · rfl
        rw [hpi_last s hs, hzT]; simp only [P₂, hfrac]
      · rintro ⟨z, hz, rfl⟩
        set s := M + (z + M) / M
        have hs : s ∈ Icc M (L : ℝ) := by
          have h0 : 0 ≤ (z + M) / M := div_nonneg (by linarith [hz.1]) hMpos.le
          have h1' : (z + M) / M ≤ 1 := (div_le_one hMpos).mpr (by linarith [hz.2])
          exact ⟨by linarith, by linarith⟩
        refine ⟨s, hs, ?_⟩
        have hsM : s - M = (z + M) / M := by simp [s]
        have hzT : zTarget s = z := by
          unfold zTarget; split_ifs with hle
          · have hs_eq : s = M := le_antisymm hle hs.1
            have : (z + M) / M = 0 := by linarith
            have : z + M = 0 := (div_eq_zero_iff.mp this).resolve_right hMpos.ne'
            linarith
          · rw [hsM, mul_div_cancel₀ _ hMpos.ne']; ring
        rw [hpi_last s hs, hsM, hzT]
  -- Verify endpoint separation vectors `v_top`, `v_bot` and interior disjointness
  have hrot0 : finRotate L ⟨0, hL_pos⟩ = ⟨1, by omega⟩ := by
    apply Fin.ext
    rcases OMA.R_knotted_polygon_growth_rate_equals_unknot_R2_H2_R1_H2_R1_H1_R1.cyclic_next
      (⟨0, hL_pos⟩ : Fin L) with h | ⟨_, h⟩ <;> (dsimp only at *; omega)
  have hrot_last : finRotate L ⟨L - 1, by omega⟩ = ⟨0, hL_pos⟩ := by
    apply Fin.ext
    rcases OMA.R_knotted_polygon_growth_rate_equals_unknot_R2_H2_R1_H2_R1_H1_R1.cyclic_next
      (⟨L - 1, by omega⟩ : Fin L) with h | ⟨h, _⟩ <;> (dsimp only at *; omega)
  have hrot_prev : finRotate L ⟨L - 2, by omega⟩ = ⟨L - 1, by omega⟩ := by
    apply Fin.ext
    rcases OMA.R_knotted_polygon_growth_rate_equals_unknot_R2_H2_R1_H2_R1_H1_R1.cyclic_next
      (⟨L - 2, by omega⟩ : Fin L) with h | ⟨_, h⟩ <;> (dsimp only at *; omega)
  let d0 : ℝ × ℝ := toR2 (q ⟨1, by omega⟩) - toR2 (q ⟨0, hL_pos⟩)
  let dlast : ℝ × ℝ := toR2 (q ⟨L - 1, by omega⟩) - toR2 (q ⟨0, hL_pos⟩)
  let dprev : ℝ × ℝ := toR2 (q ⟨L - 1, by omega⟩) - toR2 (q ⟨L - 2, by omega⟩)
  have hl1_eq1 : ∀ a b : ℤ × ℤ, |a.1 - b.1| + |a.2 - b.2| = 1 →
      |(toR2 b - toR2 a).1| + |(toR2 b - toR2 a).2| = 1 := by
    intro a b h
    have hr1 : |(toR2 b - toR2 a).1| = |((a.1 - b.1 : ℤ) : ℝ)| := by
      simp only [toR2, Prod.fst_sub]; rw [← abs_neg]; push_cast; congr 1; ring
    have hr2 : |(toR2 b - toR2 a).2| = |((a.2 - b.2 : ℤ) : ℝ)| := by
      simp only [toR2, Prod.snd_sub]; rw [← abs_neg]; push_cast; congr 1; ring
    rw [hr1, hr2]; exact_mod_cast h
  have hd0_l1 : |d0.1| + |d0.2| = 1 := hl1_eq1 _ _ (hrot0 ▸ hq_step ⟨0, hL_pos⟩)
  have hdlast_l1 : |dlast.1| + |dlast.2| = 1 := by
    have h := hl1_eq1 (q ⟨L - 1, by omega⟩) (q ⟨0, hL_pos⟩) (hrot_last ▸ hq_step ⟨L - 1, by omega⟩)
    simpa [dlast, toR2, abs_sub_comm] using h
  have hdprev_l1 : |dprev.1| + |dprev.2| = 1 := hl1_eq1 _ _ (hrot_prev ▸ hq_step ⟨L - 2, by omega⟩)
  let v_top : ℝ × ℝ := (1 / M) • dlast - d0
  let v_bot : ℝ × ℝ := dprev - (1 / M) • dlast
  have hv_top_ne : v_top ≠ 0 := by
    intro h0
    have h1' : d0 = (1 / M) • dlast := (sub_eq_zero.mp h0).symm
    have hnorm : |d0.1| + |d0.2| = (1 / M) * (|dlast.1| + |dlast.2|) := by
      rw [h1']; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ 1 / M)]; ring
    rw [hd0_l1, hdlast_l1, mul_one] at hnorm
    have : 1 / M ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hM3
    linarith
  have hv_bot_ne : v_bot ≠ 0 := by
    intro h0
    have h1' : dprev = (1 / M) • dlast := sub_eq_zero.mp h0
    have hnorm : |dprev.1| + |dprev.2| = (1 / M) * (|dlast.1| + |dlast.2|) := by
      rw [h1']; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ 1 / M)]; ring
    rw [hdprev_l1, hdlast_l1, mul_one] at hnorm
    have : 1 / M ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hM3
    linarith
  have hne_int : ∀ z ∈ Ioo (-M) 0, P₂ z ≠ P₁ z := by
    intro z hz hpeq
    have hnz : -z ∈ Ioo 0 M := ⟨by linarith [hz.2], by linarith [hz.1]⟩
    have hfl_lt : ⌊-z⌋₊ < L - 1 := by
      have : ((L - 1 : ℕ) : ℝ) = M := by simp only [M]; push_cast [show 1 ≤ L by omega]; ring
      exact (Nat.floor_lt hnz.1.le).mpr (this.symm ▸ hnz.2)
    let k : Fin L := ⟨⌊-z⌋₊, by omega⟩
    have hne_last : k ≠ ⟨L - 1, by omega⟩ := fun h => by
      have := congrArg Fin.val h; dsimp only [k] at this; omega
    have hP1 : P₁ z = interp2 (q k) (q (finRotate L k)) (-z - (k.val : ℝ)) := by
      exact hpi_seg k.val k.isLt (-z) ⟨Nat.floor_le hnz.1.le, (Nat.lt_floor_add_one (-z)).le⟩
    have hne_seg : ¬ ((q ⟨L - 1, by omega⟩ = q k ∧ q ⟨0, hL_pos⟩ = q (finRotate L k)) ∨
        (q ⟨L - 1, by omega⟩ = q (finRotate L k) ∧ q ⟨0, hL_pos⟩ = q k)) := by
      intro h; apply hne_last
      rw [← hrot_last] at h
      exact (hq_unique ⟨L - 1, by omega⟩ k h).symm
    have hμ0 : 0 < (z + M) / M := div_pos (by linarith [hz.1]) hMpos
    have hμ1 : (z + M) / M < 1 := (div_lt_one hMpos).mpr (by linarith [hz.2])
    have hdisj := unit_seg_disjoint (hrot_last ▸ hq_step ⟨L - 1, by omega⟩) (hq_step k) hne_seg
      ⟨hμ0.le, hμ1.le⟩ ⟨by linarith [Nat.floor_le hnz.1.le], by linarith [Nat.lt_floor_add_one (-z)]⟩
      (hP1 ▸ hpeq)
    rcases hdisj.1 with h | h <;> linarith
  have htop_lin : ∀ z ∈ Icc (-1 : ℝ) 0, P₂ z - P₁ z = (-z) • v_top := by
    intro z hz
    have hP1 : P₁ z = interp2 (q ⟨0, hL_pos⟩) (q ⟨1, by omega⟩) (-z) := by
      have h := hpi_seg 0 hL_pos (-z) ⟨by simp; linarith [hz.2], by simp; linarith [hz.1]⟩
      simpa [P₁, hrot0] using h
    rw [hP1]
    ext
    · simp only [P₂, interp2, v_top, d0, dlast, toR2, Prod.fst_sub, Prod.smul_fst, smul_eq_mul]
      field_simp [hMpos.ne']; ring
    · simp only [P₂, interp2, v_top, d0, dlast, toR2, Prod.snd_sub, Prod.smul_snd, smul_eq_mul]
      field_simp [hMpos.ne']; ring
  have hbot_lin : ∀ z ∈ Icc (-M) (-(M - 1)), P₂ z - P₁ z = (z + M) • v_bot := by
    intro z hz
    have hM2 : ((L - 2 : ℕ) : ℝ) = M - 1 := by
      simp only [M]; push_cast [show 2 ≤ L by omega]; ring
    have hP1 : P₁ z = interp2 (q ⟨L - 2, by omega⟩) (q ⟨L - 1, by omega⟩) (-z - (M - 1)) := by
      have h := hpi_seg (L - 2) (by omega) (-z)
        ⟨by rw [hM2]; linarith [hz.2], by rw [hM2]; linarith [hz.1]⟩
      simpa [P₁, hrot_prev, hM2] using h
    rw [hP1]
    ext
    · simp only [P₂, interp2, v_bot, dprev, dlast, toR2, Prod.fst_sub, Prod.smul_fst, smul_eq_mul]
      field_simp [hMpos.ne']; ring
    · simp only [P₂, interp2, v_bot, dprev, dlast, toR2, Prod.snd_sub, Prod.smul_snd, smul_eq_mul]
      field_simp [hMpos.ne']; ring
  have hiso_stage46 : AmbientIsotopic Γ₃ (curve square) := by
    rw [hΓ₃_eq]
    exact iso_twoArc_square hM3 P₁ P₂ hP₁_c hP₂_c v_top v_bot hv_top_ne hv_bot_ne
      hne_int htop_lin hbot_lin
  exact ambient_trans hiso_stage3 hiso_stage46

/-! ### Section 7: Final assembly of `H2` -/

private lemma proof_H2 :
    OMA.R_knotted_polygon_growth_rate_equals_unknot_R2_H2_R1_H2_R1_H1_R1.H2 := by
  intro m y hy p ⟨h1, h2⟩ h3
  obtain ⟨hm3, hinj, hroot, hadj⟩ := hy
  have hcyc : ∀ i : Fin m, (finRotate m i).val = i.val + 1 ∨ (finRotate m i).val = 0 ∧ i.val + 1 = m :=
    OMA.R_knotted_polygon_growth_rate_equals_unknot_R2_H2_R1_H2_R1_H1_R1.cyclic_next
  -- Each edge is either horizontal or vertical
  have hadj_dec : ∀ i : Fin m,
      (y i 2 = y (finRotate m i) 2 ∧ |y i 0 - y (finRotate m i) 0| + |y i 1 - y (finRotate m i) 1| = 1 ∧ p i ≠ p (finRotate m i)) ∨
      (p i = p (finRotate m i) ∧ |y i 2 - y (finRotate m i) 2| = 1) := by
    intro i
    have ha := hadj i
    unfold Adjacent at ha
    rw [Fin.sum_univ_three] at ha
    have a0 := abs_nonneg (y i 0 - y (finRotate m i) 0)
    have a1 := abs_nonneg (y i 1 - y (finRotate m i) 1)
    have a2 := abs_nonneg (y i 2 - y (finRotate m i) 2)
    by_cases hz : y i 2 = y (finRotate m i) 2
    · left
      have h01 : |y i 0 - y (finRotate m i) 0| + |y i 1 - y (finRotate m i) 1| = 1 := by
        rw [hz, sub_self, abs_zero, add_zero] at ha; exact ha
      refine ⟨hz, h01, fun hp => ?_⟩
      have h0 : y i 0 = y (finRotate m i) 0 := congrArg Prod.fst hp
      have h1' : y i 1 = y (finRotate m i) 1 := congrArg Prod.snd hp
      rw [h0, h1', sub_self, sub_self, abs_zero, add_zero] at h01
      omega
    · right
      dsimp only [p]
      rcases abs_cases (y i 0 - y (finRotate m i) 0) with ⟨h0a, _⟩ | ⟨h0a, _⟩ <;>
      rcases abs_cases (y i 1 - y (finRotate m i) 1) with ⟨h1a, _⟩ | ⟨h1a, _⟩ <;>
      rcases abs_cases (y i 2 - y (finRotate m i) 2) with ⟨h2a, _⟩ | ⟨h2a, _⟩ <;>
      exact ⟨Prod.ext (by omega) (by omega), by omega⟩
  -- Neither edge 0 nor edge m-1 is vertical
  have hzero_horiz : p ⟨0, by omega⟩ ≠ p (finRotate m ⟨0, by omega⟩) := by
    intro heq
    have hn : (finRotate m ⟨0, by omega⟩).val = 1 := by
      rcases hcyc ⟨0, by omega⟩ with h | ⟨_, h⟩ <;> (dsimp only at *; omega)
    have hlt : (⟨0, by omega⟩ : Fin m).val < (finRotate m ⟨0, by omega⟩).val := by rw [hn]; dsimp only; omega
    have h0 := (h1 ⟨0, by omega⟩ (finRotate m ⟨0, by omega⟩) hlt heq).1
    dsimp only at h0; omega
  have hlast_horiz : p ⟨m - 1, by omega⟩ ≠ p (finRotate m ⟨m - 1, by omega⟩) := by
    intro heq
    have hn : finRotate m ⟨m - 1, by omega⟩ = ⟨0, by omega⟩ := by
      apply Fin.ext
      dsimp only
      rcases hcyc ⟨m - 1, by omega⟩ with h | ⟨h, _⟩
      · dsimp only at h; omega
      · exact h
    rw [hn] at heq
    have hlt : (⟨0, by omega⟩ : Fin m).val < (⟨m - 1, by omega⟩ : Fin m).val := by dsimp only; omega
    have h0 := (h1 ⟨0, by omega⟩ ⟨m - 1, by omega⟩ hlt heq.symm).1
    dsimp only at h0; omega
  -- Vertical edge isolation properties
  have hvert_props : ∀ v : Fin m, p v = p (finRotate m v) →
      0 < v.val ∧ v.val + 1 < m ∧ (finRotate m v).val = v.val + 1 ∧
      (∀ k : Fin m, p k = p v → k = v ∨ k = finRotate m v) ∧
      p (finRotate m v) ≠ p (finRotate m (finRotate m v)) ∧
      p ⟨v.val - 1, by omega⟩ ≠ p v := by
    intro v hv
    have hv0 : v.val ≠ 0 := fun h => hzero_horiz (by rwa [show v = ⟨0, by omega⟩ from Fin.ext h] at hv)
    have hvm : v.val + 1 ≠ m := fun h => hlast_horiz (by rwa [show v = ⟨m - 1, by omega⟩ from Fin.ext (by dsimp only; omega)] at hv)
    have hnv : (finRotate m v).val = v.val + 1 := by
      rcases hcyc v with h | ⟨_, h⟩
      · exact h
      · exact (hvm h).elim
    have hlt : v.val < (finRotate m v).val := by omega
    have hall := (h1 v (finRotate m v) hlt hv).2
    refine ⟨by omega, by omega, hnv, hall, ?_, ?_⟩
    · intro hnext
      have hmem := hall (finRotate m (finRotate m v)) (hv.trans hnext).symm
      rcases hmem with h | h
      · have hne : finRotate m (finRotate m v) ≠ v := by
          intro he
          have : (finRotate m (finRotate m v)).val = v.val := congrArg Fin.val he
          rcases hcyc (finRotate m v) with h' | ⟨h', _⟩ <;> omega
        exact hne h
      · exact (finRotate m).injective.ne (by intro he; have := congrArg Fin.val he; omega) h
    · intro hprev
      have hmem := hall ⟨v.val - 1, by omega⟩ hprev
      rcases hmem with h | h
      · have := congrArg Fin.val h; dsimp only at this; omega
      · have := congrArg Fin.val h; dsimp only at this; omega
  -- Stage 1: Tilt all vertical edges one by one
  let V_all : Finset (Fin m) := Finset.univ.filter fun i => p i = p (finRotate m i)
  have htilt_all : AmbientIsotopic (curve y) (curveTilt y V_all) :=
    stage1_tilt_all y hadj_dec hvert_props
  -- Extract ordered list of horizontal edge indices
  let Hlist : List (Fin m) := (List.finRange m).filter (fun i => decide (p i ≠ p (finRotate m i)))
  let L : ℕ := Hlist.length
  have hH_mem : ∀ i : Fin m, i ∈ Hlist ↔ p i ≠ p (finRotate m i) := fun i => by
    simp [Hlist]
  have hH_pw : Hlist.Pairwise (fun a b : Fin m => a.val < b.val) := by
    refine List.Pairwise.filter _ ?_
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp [List.getElem_finRange, hij]
  have hH_strict : ∀ a b : Fin L, a.val < b.val → (Hlist.get a).val < (Hlist.get b).val := by
    intro a b hab
    exact (List.pairwise_iff_get.mp hH_pw) a b hab
  have hH_inj : Function.Injective (fun k : Fin L => Hlist.get k) := by
    intro a b hab
    rcases lt_trichotomy a.val b.val with h | h | h
    · exact ((hH_strict a b h).ne (congrArg Fin.val hab)).elim
    · exact Fin.ext h
    · exact ((hH_strict b a h).ne (congrArg Fin.val hab).symm).elim
  have h0_mem : (⟨0, by omega⟩ : Fin m) ∈ Hlist := (hH_mem _).mpr hzero_horiz
  have hlast_mem : (⟨m - 1, by omega⟩ : Fin m) ∈ Hlist := (hH_mem _).mpr hlast_horiz
  have hL_pos : 0 < L := List.length_pos_of_mem h0_mem
  let idx : Fin L → Fin m := fun k => Hlist.get k
  have hidx_horiz : ∀ k : Fin L, p (idx k) ≠ p (finRotate m (idx k)) := fun k =>
    (hH_mem (idx k)).mp (List.get_mem Hlist k)
  have hidx_zero : idx ⟨0, hL_pos⟩ = ⟨0, by omega⟩ := by
    obtain ⟨k, hk⟩ := List.mem_iff_get.mp h0_mem
    have hk0 : k.val = 0 := by
      by_contra hne
      have := hH_strict ⟨0, hL_pos⟩ k (by dsimp only; omega)
      rw [hk] at this; dsimp only at this; omega
    have : k = ⟨0, hL_pos⟩ := Fin.ext hk0
    rw [← this]; exact hk
  have hidx_last : idx ⟨L - 1, by omega⟩ = ⟨m - 1, by omega⟩ := by
    obtain ⟨k, hk⟩ := List.mem_iff_get.mp hlast_mem
    have hkl : k.val = L - 1 := by
      by_contra hne
      have := hH_strict k ⟨L - 1, by omega⟩ (by dsimp only; omega)
      rw [hk] at this; dsimp only at this; have := (Hlist.get ⟨L - 1, by omega⟩).isLt; omega
    have : k = ⟨L - 1, by omega⟩ := Fin.ext hkl
    rw [← this]; exact hk
  -- Every horizontal edge's `nxt` is either the next horizontal edge, or a vertical edge leading to it
  have hidx_step : ∀ k : Fin L,
      finRotate m (idx k) = idx (finRotate L k) ∨
      (p (finRotate m (idx k)) = p (finRotate m (finRotate m (idx k))) ∧ finRotate m (finRotate m (idx k)) = idx (finRotate L k)) := by
    intro k
    have hcycL := OMA.R_knotted_polygon_growth_rate_equals_unknot_R2_H2_R1_H2_R1_H1_R1.cyclic_next k
    by_cases hklast : k.val + 1 = L
    · have hk_eq : k = ⟨L - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      have hrot : finRotate L k = ⟨0, hL_pos⟩ := by
        apply Fin.ext; dsimp only; rcases hcycL with h | ⟨h, _⟩ <;> omega
      rw [hrot, hk_eq, hidx_last, hidx_zero]
      left
      apply Fin.ext
      rcases hcyc ⟨m - 1, by omega⟩ with h | ⟨h, _⟩ <;> (dsimp only at *; omega)
    · have hrot : (finRotate L k).val = k.val + 1 := by
        rcases hcycL with h | ⟨_, h⟩
        · exact h
        · exact (hklast h).elim
      have hlt_m : (idx k).val + 1 < m := by
        have hlt := hH_strict k (finRotate L k) (by omega)
        have := (Hlist.get (finRotate L k)).isLt; dsimp only [idx]; omega
      have hni_val : (finRotate m (idx k)).val = (idx k).val + 1 := by
        rcases hcyc (idx k) with h | ⟨_, h⟩ <;> omega
      by_cases hnh : p (finRotate m (idx k)) ≠ p (finRotate m (finRotate m (idx k)))
      · left
        obtain ⟨j, hj⟩ := List.mem_iff_get.mp ((hH_mem _).mpr hnh)
        have hkj : k.val < j.val := by
          by_contra! hle
          rcases hle.eq_or_lt with he | hlt
          · have : j = k := Fin.ext he; rw [this] at hj; have := congrArg Fin.val hj; dsimp only [idx] at *; omega
          · have := hH_strict j k hlt; rw [hj] at this; dsimp only [idx] at *; omega
        have hjle : j.val ≤ (finRotate L k).val := by
          by_contra! hgt
          have := hH_strict (finRotate L k) j hgt
          have h1' := hH_strict k (finRotate L k) (by omega)
          rw [hj] at this; dsimp only [idx] at *; omega
        have hjeq : j = finRotate L k := Fin.ext (by omega)
        rw [← hjeq]; exact hj.symm
      · right
        push Not at hnh
        have hvp := hvert_props (finRotate m (idx k)) hnh
        have hnn_h : p (finRotate m (finRotate m (idx k))) ≠ p (finRotate m (finRotate m (finRotate m (idx k)))) := hvp.2.2.2.2.1
        obtain ⟨j, hj⟩ := List.mem_iff_get.mp ((hH_mem _).mpr hnn_h)
        have hkj : k.val < j.val := by
          by_contra! hle
          rcases hle.eq_or_lt with he | hlt
          · have : j = k := Fin.ext he; rw [this] at hj; have := congrArg Fin.val hj; dsimp only [idx] at *; omega
          · have := hH_strict j k hlt; rw [hj] at this; dsimp only [idx] at *; omega
        have hjle : j.val ≤ (finRotate L k).val := by
          by_contra! hgt
          have hlt2 := hH_strict (finRotate L k) j hgt
          have hlt1 := hH_strict k (finRotate L k) (by omega)
          rw [hj] at hlt2
          have : (idx (finRotate L k)).val = (finRotate m (idx k)).val := by dsimp only [idx] at *; omega
          have heq' : idx (finRotate L k) = finRotate m (idx k) := Fin.ext this
          exact hidx_horiz (finRotate L k) (heq' ▸ hnh)
        have hjeq : j = finRotate L k := Fin.ext (by omega)
        exact ⟨hnh, (hjeq ▸ hj).symm⟩
  -- Projected walk `q : Fin L → ℤ × ℤ`
  let q : Fin L → ℤ × ℤ := fun k => p (idx k)
  have hq_next : ∀ k : Fin L, q (finRotate L k) = p (finRotate m (idx k)) := fun k => by
    rcases hidx_step k with h | ⟨hv, hnn⟩
    · simp only [q, ← h]
    · simp only [q, ← hnn, ← hv]
  have hq_step : ∀ k : Fin L,
      |(q k).1 - (q (finRotate L k)).1| + |(q k).2 - (q (finRotate L k)).2| = 1 := fun k => by
    rw [hq_next k]
    rcases hadj_dec (idx k) with ⟨_, h01, _⟩ | ⟨heq, _⟩
    · exact h01
    · exact (hidx_horiz k heq).elim
  have hq_unique : ∀ a b : Fin L,
      ((q a = q b ∧ q (finRotate L a) = q (finRotate L b)) ∨
       (q a = q (finRotate L b) ∧ q (finRotate L a) = q b)) → a = b := fun a b h => by
    simp only [q, hq_next] at h
    exact hH_inj (h2 (idx a) (idx b) (hidx_horiz a) h)
  have hL_ge4 : 4 ≤ L := by
    have hL2 : 2 ≤ L := by
      have hlt : (idx ⟨0, hL_pos⟩).val < (idx ⟨L - 1, by omega⟩).val := by
        rw [hidx_zero, hidx_last]; dsimp only; omega
      by_contra! hle
      have : (⟨0, hL_pos⟩ : Fin L) = ⟨L - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [this] at hlt; omega
    have hne01 : finRotate L ⟨0, hL_pos⟩ = ⟨1, by omega⟩ := by
      apply Fin.ext
      rcases OMA.R_knotted_polygon_growth_rate_equals_unknot_R2_H2_R1_H2_R1_H1_R1.cyclic_next
        (⟨0, hL_pos⟩ : Fin L) with h | ⟨_, h⟩ <;> (dsimp only at *; omega)
    have hrot_last : finRotate L ⟨L - 1, by omega⟩ = ⟨0, hL_pos⟩ := by
      apply Fin.ext
      rcases OMA.R_knotted_polygon_growth_rate_equals_unknot_R2_H2_R1_H2_R1_H1_R1.cyclic_next
        (⟨L - 1, by omega⟩ : Fin L) with h | ⟨h, _⟩ <;> (dsimp only at *; omega)
    have h1_ne_last : q ⟨1, by omega⟩ ≠ q ⟨L - 1, by omega⟩ := by
      intro heq
      have hsame := hq_unique ⟨0, hL_pos⟩ ⟨L - 1, by omega⟩
        (.inr ⟨by rw [hrot_last], by rw [hne01]; exact heq⟩)
      have := congrArg Fin.val hsame; dsimp only at this; omega
    have hL_ne2 : L ≠ 2 := fun h2' => h1_ne_last (congrArg q (Fin.ext (by dsimp only; omega)))
    have hL_ne3 : L ≠ 3 := by
      intro h3'
      have hrot1 : finRotate L ⟨1, by omega⟩ = ⟨2, by omega⟩ := by
        apply Fin.ext
        rcases OMA.R_knotted_polygon_growth_rate_equals_unknot_R2_H2_R1_H2_R1_H1_R1.cyclic_next
          (⟨1, by omega⟩ : Fin L) with h | ⟨_, h⟩ <;> (dsimp only at *; omega)
      have hs0 := hq_step ⟨0, hL_pos⟩
      have hs1 := hq_step ⟨1, by omega⟩
      have hs2 := hq_step ⟨2, by omega⟩
      rw [hne01] at hs0
      rw [hrot1] at hs1
      have h2last : (⟨2, by omega⟩ : Fin L) = ⟨L - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [h2last, hrot_last] at hs2
      rw [← h2last] at hs2
      rcases unit_step_cases hs0 with ⟨_, _⟩ | ⟨_, _⟩ <;>
      rcases unit_step_cases hs1 with ⟨_, _⟩ | ⟨_, _⟩ <;>
      rcases unit_step_cases hs2 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    omega
  -- Double-visit properties on `q`
  have hq_double : ∀ a b : Fin L, a.val < b.val → q a = q b →
      0 < a.val ∧ (idx a).val + 1 < (idx b).val ∧
      (∀ k : Fin L, q k = q a → k = a ∨ k = b) ∧
      y (idx b) 2 < y (idx a) 2 ∧
      (finRotate m).symm (idx a) ∉ V_all ∧ (finRotate m).symm (idx b) ∉ V_all := by
    intro a b hab hqab
    have hlt_idx : (idx a).val < (idx b).val := hH_strict a b hab
    have h1ab := h1 (idx a) (idx b) hlt_idx hqab
    have ha0 : 0 < a.val := by
      by_contra! hle
      have : a = ⟨0, hL_pos⟩ := Fin.ext (by dsimp only; omega)
      rw [this, hidx_zero] at h1ab; dsimp only at h1ab; omega
    have hgap : (idx a).val + 1 < (idx b).val := by
      by_contra! hle
      have heq_nxt : finRotate m (idx a) = idx b := by
        apply Fin.ext
        rcases hcyc (idx a) with h | ⟨_, h⟩ <;> omega
      exact hidx_horiz a (heq_nxt.symm ▸ hqab)
    have hall : ∀ k : Fin L, q k = q a → k = a ∨ k = b := fun k hk => by
      rcases h1ab.2 (idx k) hk with h | h
      · exact .inl (hH_inj h)
      · exact .inr (hH_inj h)
    have hdesc : y (idx b) 2 < y (idx a) 2 := h3 (idx a) (idx b) hgap hqab
    have hno_vert : ∀ c : Fin L, c = a ∨ c = b → (finRotate m).symm (idx c) ∉ V_all := by
      intro c hc hmem
      have hpeq := (Finset.mem_filter.mp hmem).2
      simp only [Equiv.apply_symm_apply] at hpeq
      rcases hc with rfl | rfl
      · rcases h1ab.2 ((finRotate m).symm (idx c)) hpeq with h | h
        · have : idx c = finRotate m (idx c) := by simpa only [Equiv.apply_symm_apply] using congrArg (finRotate m) h
          exact hidx_horiz c (congrArg p this)
        · have : idx c = finRotate m (idx b) := by simpa only [Equiv.apply_symm_apply] using congrArg (finRotate m) h
          have := congrArg Fin.val this
          rcases hcyc (idx b) with hc' | ⟨hc', _⟩ <;> omega
      · rcases h1ab.2 ((finRotate m).symm (idx c)) (hpeq.trans hqab.symm) with h | h
        · have : idx c = finRotate m (idx a) := by simpa only [Equiv.apply_symm_apply] using congrArg (finRotate m) h
          have := congrArg Fin.val this
          rcases hcyc (idx a) with hc' | ⟨hc', _⟩ <;> omega
        · have : idx c = finRotate m (idx c) := by simpa only [Equiv.apply_symm_apply] using congrArg (finRotate m) h
          exact hidx_horiz c (congrArg p this)
    exact ⟨ha0, hgap, hall, hdesc, hno_vert a (.inl rfl), hno_vert b (.inr rfl)⟩
  -- Continuous piecewise-linear parametrization `π : ℝ → ℝ × ℝ` and height `z₁ : ℝ → ℝ` on `[0, L]`
  let segPi (k : ℕ) (hk : k < L) (t : ℝ) : ℝ × ℝ :=
    interp2 (q ⟨k, hk⟩) (q (finRotate L ⟨k, hk⟩)) t
  let segZ (k : ℕ) (hk : k < L) (t : ℝ) : ℝ :=
    let i := idx ⟨k, hk⟩
    if (finRotate m).symm i ∈ V_all then
      let v := (finRotate m).symm i
      if t ≤ 1 / 8 then (y v 2 : ℝ) + 8 * t * ((y i 2 : ℝ) - (y v 2 : ℝ))
      else (y i 2 : ℝ)
    else (y i 2 : ℝ)
  let piFn : ℝ → ℝ × ℝ := fun s =>
    if h0 : s ≤ 0 then toR2 (q ⟨0, hL_pos⟩)
    else if hL : (L : ℝ) ≤ s then toR2 (q ⟨0, hL_pos⟩)
    else
      let k := min (L - 1) ⌊s⌋₊
      segPi k (by omega) (s - (k : ℝ))
  let z1Fn : ℝ → ℝ := fun s =>
    if h0 : s ≤ 0 then (y (idx ⟨0, hL_pos⟩) 2 : ℝ)
    else if hL : (L : ℝ) ≤ s then (y (idx ⟨0, hL_pos⟩) 2 : ℝ)
    else
      let k := min (L - 1) ⌊s⌋₊
      segZ k (by omega) (s - (k : ℝ))
  -- Exact evaluation of `piFn` and `z1Fn` on each unit interval `[k, k + 1]`
  have hpi_seg : ∀ (k : ℕ) (hk : k < L) (s : ℝ), s ∈ Icc (k : ℝ) ((k : ℝ) + 1) →
      piFn s = segPi k hk (s - (k : ℝ)) := by
    intro k hk s hs
    have hseg0 : segPi k hk 0 = toR2 (q ⟨k, hk⟩) := by
      simp [segPi, interp2, toR2]
    have hseg1 : segPi k hk 1 = toR2 (q (finRotate L ⟨k, hk⟩)) := by
      simp [segPi, interp2, toR2]
    by_cases hs0 : s ≤ 0
    · have hk0 : k = 0 := by
        have : (k : ℝ) ≤ 0 := hs.1.trans hs0
        exact_mod_cast (le_antisymm this (Nat.cast_nonneg k))
      have hsz : s = 0 := le_antisymm hs0 (by rw [hk0, Nat.cast_zero] at hs; exact hs.1)
      subst hk0; rw [hsz]; simp [piFn, hseg0]
    by_cases hsL : (L : ℝ) ≤ s
    · have hkL : k = L - 1 := by
        have : (L : ℝ) ≤ (k : ℝ) + 1 := hsL.trans hs.2
        have : L ≤ k + 1 := by exact_mod_cast this
        omega
      have hs_eq : s = (L : ℝ) := le_antisymm (by
        have : (k : ℝ) + 1 = (L : ℝ) := by rw [hkL]; push_cast [show 1 ≤ L by omega]; ring
        linarith [hs.2]) hsL
      have hrotL : finRotate L ⟨k, hk⟩ = ⟨0, hL_pos⟩ := by
        apply Fin.ext
        rcases OMA.R_knotted_polygon_growth_rate_equals_unknot_R2_H2_R1_H2_R1_H1_R1.cyclic_next
          (⟨k, hk⟩ : Fin L) with h | ⟨h, _⟩ <;> (dsimp only at *; omega)
      have hsub : s - (k : ℝ) = 1 := by
        rw [hs_eq, hkL]; push_cast [show 1 ≤ L by omega]; ring
      simp only [piFn, dif_neg hs0, dif_pos hsL, hsub, hseg1, hrotL]
    · simp only [piFn, dif_neg hs0, dif_neg hsL]
      have hs_nn : 0 ≤ s := le_of_not_ge hs0
      rcases hs.2.eq_or_lt with htop | hlt
      · -- Right endpoint `s = k + 1 < L`
        have hk1 : k + 1 < L := by
          have : ((k + 1 : ℕ) : ℝ) < (L : ℝ) := by push_cast; linarith [lt_of_not_ge hsL]
          exact_mod_cast this
        have hfl : ⌊s⌋₊ = k + 1 := by
          rw [htop, show (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast]
        have hmin : min (L - 1) ⌊s⌋₊ = k + 1 := by rw [hfl]; omega
        have hrot_k : finRotate L ⟨k, hk⟩ = ⟨k + 1, hk1⟩ := by
          apply Fin.ext
          rcases OMA.R_knotted_polygon_growth_rate_equals_unknot_R2_H2_R1_H2_R1_H1_R1.cyclic_next
            (⟨k, hk⟩ : Fin L) with h | ⟨_, h⟩ <;> (dsimp only at *; omega)
        have hseg_eq : ∀ k₁ hk₁ k₂ hk₂ t₁ t₂, k₁ = k₂ → t₁ = t₂ → segPi k₁ hk₁ t₁ = segPi k₂ hk₂ t₂ := by
          rintro _ _ _ _ _ _ rfl rfl; rfl
        rw [hseg_eq _ _ (k + 1) hk1 _ 0 hmin (by rw [hmin, htop]; push_cast; ring)]
        simp only [htop, show (k : ℝ) + 1 - (k : ℝ) = 1 by ring, segPi, interp2, hrot_k]
        simp
      · -- Interior `k ≤ s < k + 1`
        have hfl : ⌊s⌋₊ = k := (Nat.floor_eq_iff hs_nn).mpr ⟨hs.1, hlt⟩
        have hmin : min (L - 1) ⌊s⌋₊ = k := by rw [hfl]; omega
        simp only [hmin]
  have hz1_seg : ∀ (k : ℕ) (hk : k < L) (s : ℝ), s ∈ Icc (k : ℝ) ((k : ℝ) + 1) →
      z1Fn s = segZ k hk (s - (k : ℝ)) := by
    intro k hk s hs
    have hz_end_match : ∀ j (hj : j < L),
        segZ (finRotate L ⟨j, hj⟩).val (finRotate L ⟨j, hj⟩).isLt 0 = (y (idx ⟨j, hj⟩) 2 : ℝ) := by
      intro j hj
      have hj_z : y (idx ⟨j, hj⟩) 2 = y (finRotate m (idx ⟨j, hj⟩)) 2 := by
        rcases hadj_dec (idx ⟨j, hj⟩) with ⟨hz, _, _⟩ | ⟨heq, _⟩
        · exact hz
        · exact (hidx_horiz ⟨j, hj⟩ heq).elim
      rcases hidx_step ⟨j, hj⟩ with hstep | ⟨hv, hnn⟩
      · have hsymm : (finRotate m).symm (idx (finRotate L ⟨j, hj⟩)) = idx ⟨j, hj⟩ := by
          rw [← hstep]; exact Equiv.symm_apply_apply (finRotate m) _
        have hnotV : (finRotate m).symm (idx (finRotate L ⟨j, hj⟩)) ∉ V_all := by
          rw [hsymm]; intro h; exact hidx_horiz ⟨j, hj⟩ (Finset.mem_filter.mp h).2
        simp only [segZ, Fin.eta, if_neg hnotV, ← hstep, ← hj_z]
      · have hsymm : (finRotate m).symm (idx (finRotate L ⟨j, hj⟩)) = finRotate m (idx ⟨j, hj⟩) := by
          rw [← hnn]; exact Equiv.symm_apply_apply (finRotate m) _
        have hinV : (finRotate m).symm (idx (finRotate L ⟨j, hj⟩)) ∈ V_all := by
          rw [hsymm]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
        simp only [segZ, Fin.eta, if_pos hinV, if_pos (by norm_num : (0 : ℝ) ≤ 1 / 8),
          mul_zero, zero_mul, add_zero, hsymm, ← hj_z]
    have hsegZ_1 : segZ k hk 1 = (y (idx ⟨k, hk⟩) 2 : ℝ) := by
      simp only [segZ]
      split_ifs with h1' h2'
      · norm_num at h2'
      · rfl
      · rfl
    by_cases hs0 : s ≤ 0
    · have hk0 : k = 0 := by
        have : (k : ℝ) ≤ 0 := hs.1.trans hs0
        exact_mod_cast (le_antisymm this (Nat.cast_nonneg k))
      have hsz : s = 0 := le_antisymm hs0 (by rw [hk0, Nat.cast_zero] at hs; exact hs.1)
      subst hk0; rw [hsz]
      have hnotV0 : (finRotate m).symm (idx ⟨0, hL_pos⟩) ∉ V_all := by
        have : (finRotate m).symm (idx ⟨0, hL_pos⟩) = idx ⟨L - 1, by omega⟩ := by
          rw [hidx_zero, hidx_last]
          apply (finRotate m).injective
          rw [Equiv.apply_symm_apply]
          apply Fin.ext
          dsimp only
          rcases hcyc ⟨m - 1, by omega⟩ with h | ⟨h, _⟩ <;> (dsimp only at *; omega)
        rw [this]; intro h; exact hidx_horiz ⟨L - 1, by omega⟩ (Finset.mem_filter.mp h).2
      simp only [z1Fn, dif_pos le_rfl, segZ, if_neg hnotV0]
    by_cases hsL : (L : ℝ) ≤ s
    · have hkL : k = L - 1 := by
        have : (L : ℝ) ≤ (k : ℝ) + 1 := hsL.trans hs.2
        have : L ≤ k + 1 := by exact_mod_cast this
        omega
      have hs_eq : s = (L : ℝ) := le_antisymm (by
        have : (k : ℝ) + 1 = (L : ℝ) := by rw [hkL]; push_cast [show 1 ≤ L by omega]; ring
        linarith [hs.2]) hsL
      have hsub : s - (k : ℝ) = 1 := by
        rw [hs_eq, hkL]; push_cast [show 1 ≤ L by omega]; ring
      have hrotL : finRotate L ⟨k, hk⟩ = ⟨0, hL_pos⟩ := by
        apply Fin.ext
        rcases OMA.R_knotted_polygon_growth_rate_equals_unknot_R2_H2_R1_H2_R1_H1_R1.cyclic_next
          (⟨k, hk⟩ : Fin L) with h | ⟨h, _⟩ <;> (dsimp only at *; omega)
      have hmatch := hz_end_match k hk
      rw [hrotL] at hmatch
      have hnotV0 : (finRotate m).symm (idx ⟨0, hL_pos⟩) ∉ V_all := by
        have : (finRotate m).symm (idx ⟨0, hL_pos⟩) = idx ⟨L - 1, by omega⟩ := by
          rw [hidx_zero, hidx_last]
          apply (finRotate m).injective
          rw [Equiv.apply_symm_apply]
          apply Fin.ext
          dsimp only
          rcases hcyc ⟨m - 1, by omega⟩ with h | ⟨h, _⟩ <;> (dsimp only at *; omega)
        rw [this]; intro h; exact hidx_horiz ⟨L - 1, by omega⟩ (Finset.mem_filter.mp h).2
      simp only [segZ, if_neg hnotV0] at hmatch
      simp only [z1Fn, dif_neg hs0, dif_pos hsL, hsub, hsegZ_1, hmatch]
    · simp only [z1Fn, dif_neg hs0, dif_neg hsL]
      have hs_nn : 0 ≤ s := le_of_not_ge hs0
      rcases hs.2.eq_or_lt with htop | hlt
      · have hk1 : k + 1 < L := by
          have : ((k + 1 : ℕ) : ℝ) < (L : ℝ) := by push_cast; linarith [lt_of_not_ge hsL]
          exact_mod_cast this
        have hfl : ⌊s⌋₊ = k + 1 := by
          rw [htop, show (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast]
        have hmin : min (L - 1) ⌊s⌋₊ = k + 1 := by rw [hfl]; omega
        have hrot_k : finRotate L ⟨k, hk⟩ = ⟨k + 1, hk1⟩ := by
          apply Fin.ext
          rcases OMA.R_knotted_polygon_growth_rate_equals_unknot_R2_H2_R1_H2_R1_H1_R1.cyclic_next
            (⟨k, hk⟩ : Fin L) with h | ⟨_, h⟩ <;> (dsimp only at *; omega)
        have hmatch := hz_end_match k hk
        simp only [hrot_k] at hmatch
        have hseg_eq : ∀ k₁ hk₁ k₂ hk₂ t₁ t₂, k₁ = k₂ → t₁ = t₂ → segZ k₁ hk₁ t₁ = segZ k₂ hk₂ t₂ := by
          rintro _ _ _ _ _ _ rfl rfl; rfl
        rw [hseg_eq _ _ (k + 1) hk1 _ 0 hmin (by rw [hmin, htop]; push_cast; ring)]
        simp only [htop, show (k : ℝ) + 1 - (k : ℝ) = 1 by ring, hsegZ_1, hmatch]
      · have hfl : ⌊s⌋₊ = k := (Nat.floor_eq_iff hs_nn).mpr ⟨hs.1, hlt⟩
        have hmin : min (L - 1) ⌊s⌋₊ = k := by rw [hfl]; omega
        simp only [hmin]
  -- Continuity of `piFn` on `ℝ` and `z1Fn` on `[0, L]`
  have hpi_contOn : ContinuousOn piFn (Icc 0 (L : ℝ)) := by
    have hrec : ∀ K ≤ L, ContinuousOn piFn (Icc 0 (K : ℝ)) := by
      intro K hK
      induction K with
      | zero =>
        refine (continuousOn_const (c := toR2 (q ⟨0, hL_pos⟩))).congr fun s hs => ?_
        simp only [Nat.cast_zero] at hs
        have : s = 0 := le_antisymm hs.2 hs.1
        rw [this]; simp [piFn]
      | succ K ih =>
        have hsub : Icc (0 : ℝ) ((K + 1 : ℕ) : ℝ) = Icc 0 (K : ℝ) ∪ Icc (K : ℝ) ((K : ℝ) + 1) := by
          push_cast; exact (Icc_union_Icc_eq_Icc (Nat.cast_nonneg K) (by linarith)).symm
        rw [hsub]
        refine ContinuousOn.union_of_isClosed (ih (by omega)) ?_ isClosed_Icc isClosed_Icc
        have hseg_c : Continuous (fun s : ℝ => segPi K (by omega) (s - (K : ℝ))) := by
          unfold segPi interp2
          refine Continuous.prodMk ?_ ?_ <;>
            exact ((continuous_const.sub (continuous_id.sub continuous_const)).mul continuous_const).add
              ((continuous_id.sub continuous_const).mul continuous_const)
        exact hseg_c.continuousOn.congr fun s hs => hpi_seg K (by omega) s hs
    exact hrec L le_rfl
  have hpi_cont : Continuous piFn := by
    have hleft : ContinuousOn piFn (Iic 0) :=
      continuousOn_const.congr fun s hs => dif_pos hs
    have hright : ContinuousOn piFn (Ici (L : ℝ)) :=
      continuousOn_const.congr fun s hs => by
        have hne : ¬ s ≤ 0 := by
          have : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
          linarith [mem_Ici.mp hs]
        exact (dif_neg hne).trans (dif_pos hs)
    have h12 : ContinuousOn piFn (Iic (L : ℝ)) := by
      have hu : Iic (L : ℝ) = Iic 0 ∪ Icc 0 (L : ℝ) := by
        ext s; simp only [mem_Iic, mem_union, mem_Icc]
        constructor
        · intro hs; rcases le_total s 0 with h | h; exact .inl h; exact .inr ⟨h, hs⟩
        · rintro (h | ⟨_, h⟩); linarith [Nat.cast_nonneg (α := ℝ) L]; exact h
      rw [hu]; exact hleft.union_of_isClosed hpi_contOn isClosed_Iic isClosed_Icc
    have hall : ContinuousOn piFn univ := by
      have hu : (univ : Set ℝ) = Iic (L : ℝ) ∪ Ici (L : ℝ) := by
        ext s; simp only [mem_univ, mem_union, mem_Iic, mem_Ici, true_iff]; exact le_total s (L : ℝ)
      rw [hu]; exact h12.union_of_isClosed hright isClosed_Iic isClosed_Ici
    exact continuousOn_univ.mp hall
  have hz1_contOn : ContinuousOn z1Fn (Icc 0 (L : ℝ)) := by
    have hrec : ∀ K ≤ L, ContinuousOn z1Fn (Icc 0 (K : ℝ)) := by
      intro K hK
      induction K with
      | zero =>
        refine (continuousOn_const (c := (y (idx ⟨0, hL_pos⟩) 2 : ℝ))).congr fun s hs => ?_
        simp only [Nat.cast_zero] at hs
        have : s = 0 := le_antisymm hs.2 hs.1
        rw [this]; simp [z1Fn]
      | succ K ih =>
        have hsub : Icc (0 : ℝ) ((K + 1 : ℕ) : ℝ) = Icc 0 (K : ℝ) ∪ Icc (K : ℝ) ((K : ℝ) + 1) := by
          push_cast; exact (Icc_union_Icc_eq_Icc (Nat.cast_nonneg K) (by linarith)).symm
        rw [hsub]
        refine ContinuousOn.union_of_isClosed (ih (by omega)) ?_ isClosed_Icc isClosed_Icc
        have hseg_c : Continuous (fun s : ℝ => segZ K (by omega) (s - (K : ℝ))) := by
          dsimp only [segZ]
          by_cases hpre : (finRotate m).symm (idx ⟨K, by omega⟩) ∈ V_all
          · simp only [if_pos hpre]
            refine Continuous.if_le
              (continuous_const.add ((continuous_const.mul (continuous_id.sub continuous_const)).mul continuous_const))
              continuous_const (continuous_id.sub continuous_const) continuous_const fun s hs => ?_
            rw [hs]; ring
          · simp only [if_neg hpre]; exact continuous_const
        exact hseg_c.continuousOn.congr fun s hs => hz1_seg K (by omega) s hs
    exact hrec L le_rfl
  -- Exact set equality: `curveTilt y V_all = (fun s => mk3 (piFn s).1 (piFn s).2 (z1Fn s)) '' Icc 0 L`
  let Γ₁ : Set (Fin 3 → ℝ) := (fun s => mk3 (piFn s).1 (piFn s).2 (z1Fn s)) '' Icc 0 (L : ℝ)
  have hcurveTilt_eq : curveTilt y V_all = Γ₁ := by
    -- Helper: for each `k : Fin L`, the image on `[k, k+1]` equals `edgeSet y V_all (idx k)` (plus preceding vertical edge if any)
    have hpiece : ∀ k : Fin L,
        (fun s => mk3 (piFn s).1 (piFn s).2 (z1Fn s)) '' Icc (k.val : ℝ) ((k.val : ℝ) + 1) =
        edgeSet y V_all (idx k) ∪
          (if (finRotate m).symm (idx k) ∈ V_all then edgeSet y V_all ((finRotate m).symm (idx k)) else ∅) := by
      intro k
      have hi_notV : idx k ∉ V_all := fun h => hidx_horiz k (Finset.mem_filter.mp h).2
      have hi_z : y (idx k) 2 = y (finRotate m (idx k)) 2 := by
        rcases hadj_dec (idx k) with ⟨hz, _, _⟩ | ⟨heq, _⟩
        · exact hz
        · exact (hidx_horiz k heq).elim
      have hqn0 : y (idx (finRotate L k)) 0 = y (finRotate m (idx k)) 0 := congrArg Prod.fst (hq_next k)
      have hqn1 : y (idx (finRotate L k)) 1 = y (finRotate m (idx k)) 1 := congrArg Prod.snd (hq_next k)
      by_cases hpre : (finRotate m).symm (idx k) ∈ V_all
      · let v := (finRotate m).symm (idx k)
        have hnv : finRotate m v = idx k := Equiv.apply_symm_apply (finRotate m) (idx k)
        have hv_eq : p v = p (idx k) := by rw [← hnv]; exact (Finset.mem_filter.mp hpre).2
        have hv0 : (y v 0 : ℝ) = (y (idx k) 0 : ℝ) := by
          have h0 : y v 0 = y (idx k) 0 := congrArg Prod.fst hv_eq; simp only [h0]
        have hv1 : (y v 1 : ℝ) = (y (idx k) 1 : ℝ) := by
          have h1' : y v 1 = y (idx k) 1 := congrArg Prod.snd hv_eq; simp only [h1']
        rw [if_pos hpre]
        ext x
        have hE1 : edgeSet y V_all (idx k) =
            segment ℝ (mk3 ((y (idx k) 0 : ℝ) + ((y (finRotate m (idx k)) 0 : ℝ) - (y (idx k) 0 : ℝ)) / 8)
              ((y (idx k) 1 : ℝ) + ((y (finRotate m (idx k)) 1 : ℝ) - (y (idx k) 1 : ℝ)) / 8) (y (idx k) 2 : ℝ))
              (yR y (finRotate m (idx k))) := by
          simp only [edgeSet, if_neg hi_notV, if_pos hpre]
        have hE2 : edgeSet y V_all v =
            segment ℝ (yR y v) (mk3 ((y v 0 : ℝ) + ((y (finRotate m (idx k)) 0 : ℝ) - (y (idx k) 0 : ℝ)) / 8)
              ((y v 1 : ℝ) + ((y (finRotate m (idx k)) 1 : ℝ) - (y (idx k) 1 : ℝ)) / 8) (y (idx k) 2 : ℝ)) := by
          have hv_mem : v ∈ V_all := hpre
          simp only [edgeSet, if_pos hv_mem, hnv]
        rw [show edgeSet y V_all ((finRotate m).symm (idx k)) = edgeSet y V_all v from rfl, hE1, hE2]
        simp only [Set.mem_image, Set.mem_union, segment_eq_image]
        constructor
        · rintro ⟨s, hs, rfl⟩
          rw [hpi_seg k.val k.isLt s hs, hz1_seg k.val k.isLt s hs]
          set t := s - (k.val : ℝ)
          have ht : 0 ≤ t ∧ t ≤ 1 := ⟨by dsimp only [t]; linarith [hs.1], by dsimp only [t]; linarith [hs.2]⟩
          rcases le_or_gt t (1 / 8) with hle | hgt
          · right
            refine ⟨8 * t, ⟨by linarith [ht.1], by linarith⟩, ?_⟩
            apply mk3_ext
            · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR, mk3_zero, segPi, interp2,
                Fin.eta, q, p, hqn0, hv0]; ring
            · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR, mk3_one, segPi, interp2,
                Fin.eta, q, p, hqn1, hv1]; ring
            · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR, mk3_two, segZ, Fin.eta,
                if_pos hpre, if_pos hle, v]; ring
          · left
            refine ⟨(8 * t - 1) / 7, ⟨by linarith, by linarith [ht.2]⟩, ?_⟩
            apply mk3_ext
            · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR, mk3_zero, segPi, interp2,
                Fin.eta, q, p, hqn0]; ring
            · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR, mk3_one, segPi, interp2,
                Fin.eta, q, p, hqn1]; ring
            · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR, mk3_two, segZ, Fin.eta,
                if_pos hpre, if_neg (not_le.mpr hgt), hi_z]; ring
        · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
          · set t := (1 + 7 * u) / 8
            have ht : 1 / 8 ≤ t ∧ t ≤ 1 := ⟨by dsimp only [t]; linarith [hu.1], by dsimp only [t]; linarith [hu.2]⟩
            refine ⟨(k.val : ℝ) + t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
            rw [hpi_seg k.val k.isLt _ ⟨by linarith [ht.1], by linarith [ht.2]⟩,
              hz1_seg k.val k.isLt _ ⟨by linarith [ht.1], by linarith [ht.2]⟩, add_sub_cancel_left]
            apply mk3_ext
            · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR, mk3_zero, segPi, interp2,
                Fin.eta, q, p, hqn0, t]; ring
            · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR, mk3_one, segPi, interp2,
                Fin.eta, q, p, hqn1, t]; ring
            · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR, mk3_two, segZ, Fin.eta, if_pos hpre, hi_z]
              split_ifs with hle
              · have ht18 : t = 1 / 8 := le_antisymm hle ht.1
                rw [ht18]; ring
              · ring
          · set t := u / 8
            have ht : 0 ≤ t ∧ t ≤ 1 / 8 := ⟨by dsimp only [t]; linarith [hu.1], by dsimp only [t]; linarith [hu.2]⟩
            refine ⟨(k.val : ℝ) + t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
            rw [hpi_seg k.val k.isLt _ ⟨by linarith [ht.1], by linarith [ht.2]⟩,
              hz1_seg k.val k.isLt _ ⟨by linarith [ht.1], by linarith [ht.2]⟩, add_sub_cancel_left]
            apply mk3_ext
            · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR, mk3_zero, segPi, interp2,
                Fin.eta, q, p, hqn0, hv0, t]; ring
            · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR, mk3_one, segPi, interp2,
                Fin.eta, q, p, hqn1, hv1, t]; ring
            · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR, mk3_two, segZ, Fin.eta,
                if_pos hpre, if_pos ht.2, v, t]; ring
      · rw [if_neg hpre, Set.union_empty]
        ext x
        simp only [Set.mem_image, edgeSet, if_neg hi_notV, if_neg hpre, segment_eq_image]
        constructor
        · rintro ⟨s, hs, rfl⟩
          rw [hpi_seg k.val k.isLt s hs, hz1_seg k.val k.isLt s hs]
          refine ⟨s - (k.val : ℝ), ⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩
          apply mk3_ext
          · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR, mk3_zero, segPi, interp2, Fin.eta, q, p, hqn0]
          · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR, mk3_one, segPi, interp2, Fin.eta, q, p, hqn1]
          · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR, mk3_two, segZ, Fin.eta, if_neg hpre, hi_z]; ring
        · rintro ⟨t, ht, rfl⟩
          refine ⟨(k.val : ℝ) + t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
          rw [hpi_seg k.val k.isLt _ ⟨by linarith [ht.1], by linarith [ht.2]⟩,
            hz1_seg k.val k.isLt _ ⟨by linarith [ht.1], by linarith [ht.2]⟩, add_sub_cancel_left]
          apply mk3_ext
          · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR, mk3_zero, segPi, interp2, Fin.eta, q, p, hqn0]
          · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR, mk3_one, segPi, interp2, Fin.eta, q, p, hqn1]
          · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, yR, mk3_two, segZ, Fin.eta, if_neg hpre, hi_z]; ring
    have hIcc_union : Icc (0 : ℝ) (L : ℝ) = ⋃ k : Fin L, Icc (k.val : ℝ) ((k.val : ℝ) + 1) := by
      ext s; simp only [mem_Icc, mem_iUnion]
      constructor
      · intro hs
        rcases hs.2.eq_or_lt with rfl | hlt
        · refine ⟨⟨L - 1, by omega⟩, ?_, ?_⟩ <;>
            · push_cast [show 1 ≤ L by omega]; linarith
        · have hfl_lt : ⌊s⌋₊ < L := (Nat.floor_lt hs.1).mpr hlt
          refine ⟨⟨⌊s⌋₊, hfl_lt⟩, Nat.floor_le hs.1, (Nat.lt_floor_add_one s).le⟩
      · rintro ⟨k, hk1, hk2⟩
        refine ⟨(Nat.cast_nonneg k.val).trans hk1, hk2.trans ?_⟩
        exact_mod_cast (show k.val + 1 ≤ L by omega)
    dsimp only [Γ₁]
    rw [hIcc_union, Set.image_iUnion]
    simp_rw [hpiece]
    ext x
    simp only [curveTilt, Set.mem_iUnion, Set.mem_union]
    constructor
    · rintro ⟨i, hi⟩
      by_cases hiV : i ∈ V_all
      · have hnh : p (finRotate m i) ≠ p (finRotate m (finRotate m i)) := (hvert_props i (Finset.mem_filter.mp hiV).2).2.2.2.2.1
        obtain ⟨k, hk⟩ := List.mem_iff_get.mp ((hH_mem _).mpr hnh)
        refine ⟨k, .inr ?_⟩
        have hsymm : (finRotate m).symm (idx k) = i := by
          change (finRotate m).symm (Hlist.get k) = i
          rw [hk]; exact Equiv.symm_apply_apply (finRotate m) i
        rw [hsymm, if_pos hiV]; exact hi
      · have hnh : p i ≠ p (finRotate m i) := fun h => hiV (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        obtain ⟨k, hk⟩ := List.mem_iff_get.mp ((hH_mem _).mpr hnh)
        exact ⟨k, .inl (by change x ∈ edgeSet y V_all (Hlist.get k); rw [hk]; exact hi)⟩
    · rintro ⟨k, hx | hx⟩
      · exact ⟨idx k, hx⟩
      · split_ifs at hx with hpre
        · exact ⟨(finRotate m).symm (idx k), hx⟩
        · exact hx.elim
  have hiso_stage1 : AmbientIsotopic (curve y) Γ₁ := hcurveTilt_eq ▸ htilt_all
  have hpi_nat : ∀ k : Fin L, piFn (k.val : ℝ) = toR2 (q k) := fun k => by
    rw [hpi_seg k.val k.isLt (k.val : ℝ) ⟨le_rfl, by linarith⟩, sub_self]
    simp [segPi, interp2, toR2]
  have hpi_L : piFn (L : ℝ) = toR2 (q ⟨0, hL_pos⟩) := by
    have hnot : ¬ (L : ℝ) ≤ 0 := not_le.mpr (Nat.cast_pos.mpr hL_pos)
    simp only [piFn, dif_neg hnot, dif_pos le_rfl]
  have hz1_zero_L : z1Fn 0 = z1Fn (L : ℝ) := by
    have hLposR : (0 : ℝ) < L := Nat.cast_pos.mpr hL_pos
    simp [z1Fn, not_le.mpr hLposR]
  have hz1_desc : ∀ a b : Fin L, a.val < b.val → q a = q b → z1Fn (b.val : ℝ) < z1Fn (a.val : ℝ) := by
    intro a b hlt hqab
    obtain ⟨_, _, _, hdesc, hnv1, hnv2⟩ := hq_double a b hlt hqab
    rw [hz1_seg a.val a.isLt _ ⟨le_rfl, by linarith⟩, sub_self,
      hz1_seg b.val b.isLt _ ⟨le_rfl, by linarith⟩, sub_self]
    simp only [segZ, if_neg hnv1, if_neg hnv2]
    exact_mod_cast hdesc
  obtain ⟨z2Fn, hz2_c, hiso_stage2, hz2_0L, hz2_cross⟩ :=
    stage2_align_crossings hL_pos q (fun a b hlt hqab => (hq_double a b hlt hqab).2.2.1)
      piFn hpi_cont hpi_nat hpi_L z1Fn hz1_contOn hz1_zero_L hz1_desc
  have hq0_uniq : ∀ j : Fin L, q j = q ⟨0, by omega⟩ → j.val = 0 := fun j hj => by
    by_contra hne0
    have := (hq_double ⟨0, hL_pos⟩ j (by dsimp only; omega) hj.symm).1
    dsimp only at this; omega
  have hiso_stage36 : AmbientIsotopic
      ((fun s => mk3 (piFn s).1 (piFn s).2 (z2Fn s)) '' Icc 0 (L : ℝ)) (curve square) :=
    stage3456_to_square hL_ge4 q hq_step hq_unique hq0_uniq piFn hpi_cont hpi_seg hpi_nat hpi_L
      z2Fn hz2_c hz2_0L hz2_cross
  exact ambient_trans (ambient_trans hiso_stage1 hiso_stage2) hiso_stage36

end OMA.Sol_knotted_polygon_H2

theorem OMA.solution : OMA.R_knotted_polygon_growth_rate_equals_unknot_R2_H2_R1_H2_R1_H1_R1.H2 :=
  OMA.Sol_knotted_polygon_H2.proof_H2

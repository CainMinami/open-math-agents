import OMAStatements.S_mo_77801_c2

open OMA.S_mo_77801_c2
open scoped Manifold ContDiff

namespace Constrained

section
variable {A Z : Type} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup Z] [Module ℝ Z]

private theorem affine (T : Submodule ℝ Z) (L : A →ₗ[ℝ] Z) (x : Z)
    (H : Submodule ℝ A) (a : A) :
    (∃! r, x + L r ∈ T ∧ r - a ∈ H) ↔
      x + L a ∈ T ⊔ H.map L ∧ Disjoint (T.comap L) H := by
  constructor
  · rintro ⟨r, ⟨ht, hh⟩, hu⟩
    constructor
    · refine Submodule.mem_sup.mpr ⟨x + L r, ht, L (-(r - a)),
        ⟨_, H.neg_mem hh, rfl⟩, ?_⟩
      rw [map_neg, map_sub]
      abel
    · apply Submodule.disjoint_def.mpr
      intro w hw hw'
      have h : r + w = r := hu _ ⟨by
        rw [map_add, ← add_assoc]
        exact T.add_mem ht hw, by
        rw [add_sub_right_comm]
        exact H.add_mem hh hw'⟩
      exact add_left_cancel (h.trans (add_zero r).symm)
  · rintro ⟨ht, hd⟩
    obtain ⟨t, htm, _, ⟨w, hw, rfl⟩, he⟩ := Submodule.mem_sup.mp ht
    have hr : x + L (a - w) ∈ T := by
      rw [map_sub, ← add_sub_assoc, ← he, add_sub_cancel_right]
      exact htm
    have ha : (a - w) - a ∈ H := by
      rw [show a - w - a = -w by abel]
      exact H.neg_mem hw
    refine ⟨_, ⟨hr, ha⟩, ?_⟩
    rintro s ⟨hs, hs'⟩
    apply sub_eq_zero.mp
    apply Submodule.disjoint_def.mp hd
    · change L (s - (a - w)) ∈ T
      rw [map_sub]
      simpa only [add_sub_add_left_eq_sub] using T.sub_mem hs hr
    · rw [← sub_sub_sub_cancel_right s (a - w) a]
      exact H.sub_mem hs' ha

variable [TopologicalSpace A] [FiniteDimensional ℝ A]

private theorem virtualWork (T : Submodule ℝ Z) (L : A →ₗ[ℝ] Z)
    (hL : Function.Injective L) (x : Z) (G : A →L[ℝ] A →L[ℝ] ℝ)
    (pos : ∀ v, v ≠ 0 → 0 < G v v) : ReactionLaws T L x G := by
  let D := T.comap L
  let W : A →ₗ[ℝ] Module.Dual ℝ D :=
    { toFun := fun v => (G v).toLinearMap.comp D.subtype
      map_add' := by intro v w; ext d; simp
      map_smul' := by intro c v; ext d; simp }
  have inj : Function.Injective (W.comp D.subtype) := by
    intro v w h
    apply sub_eq_zero.mp
    by_contra hne
    have hn : (↑(v - w) : A) ≠ 0 := fun hz => hne (Subtype.ext hz)
    have hh := pos _ hn
    have hz : W ↑(v - w) = 0 := by
      change (W.comp D.subtype) (v - w) = 0
      rw [map_sub, h, sub_self]
    exact hh.ne' (congrArg (fun l : Module.Dual ℝ D => l (v - w)) hz)
  have sur : Function.Surjective (W.comp D.subtype) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).mp inj
  refine ⟨affine T L x, ?_⟩
  rintro ⟨t, ht⟩
  have uniq (a : A) : ∃! r, x + L r ∈ T ∧ ∀ w ∈ D, G r w = G a w := by
    obtain ⟨d, hd⟩ := sur (W a - W t)
    have hm : x + L (t + ↑d) ∈ T := by
      rw [map_add, ← add_assoc]
      exact T.add_mem ht d.property
    have hwd : W (t + ↑d) = W a := by
      change W (↑d) = _ at hd
      rw [map_add, hd, add_sub_cancel]
    refine ⟨_, ⟨hm, fun w hw => congrArg (fun l : Module.Dual ℝ D => l ⟨w, hw⟩) hwd⟩, ?_⟩
    rintro r ⟨hr, hrw⟩
    have hmem : r - (t + ↑d) ∈ D := by
      change L (r - (t + ↑d)) ∈ T
      rw [map_sub]
      simpa only [add_sub_add_left_eq_sub] using T.sub_mem hr hm
    have hwr : W r = W a := by ext w; exact hrw w w.property
    have he : (⟨r - (t + ↑d), hmem⟩ : D) = 0 := by
      apply inj
      rw [map_zero]
      change W (r - (t + ↑d)) = 0
      rw [map_sub, hwr, hwd, sub_self]
    exact sub_eq_zero.mp (congrArg D.subtype he)
  refine ⟨uniq, ?_, ?_⟩
  · intro a r s hr hwr hs hws
    constructor
    · intro h w hw
      have he : r = s := hL (add_left_cancel h)
      rw [← hwr w hw, he, hws w hw, map_zero, zero_apply]
    · intro h
      have he : r = s := (uniq 0).unique
        ⟨hr, fun w hw => by rw [hwr w hw, h w hw, map_zero, zero_apply]⟩
        ⟨hs, hws⟩
      rw [he]
  · intro hD
    obtain ⟨a, ha, hn⟩ : ∃ a ∈ D, a ≠ 0 := by
      by_contra! hz
      exact hD (eq_bot_iff.mpr fun v hv => by simpa using hz v hv)
    obtain ⟨r, ⟨hr, hwr⟩, _⟩ := uniq a
    obtain ⟨s, ⟨hs, hws⟩, _⟩ := uniq 0
    have hno : ¬ ∀ w ∈ D, G r w = G 0 w := by
      intro hz
      have h := hz a ha
      rw [hwr a ha, map_zero, zero_apply] at h
      exact (pos a hn).ne' h
    refine ⟨a, r, s, hr, hwr, hs, hws, hno, ?_⟩
    intro h
    exact hno (by rw [hL (add_left_cancel h)]; exact hws)
end

private theorem split {A Z U : Type} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup Z] [Module ℝ Z] [AddCommGroup U] [Module ℝ U]
    (j : U →ₗ[ℝ] Z) (L : A →ₗ[ℝ] Z) (hL : Function.Injective L)
    (P : Z →ₗ[ℝ] U) (H : Submodule ℝ A)
    (left : ∀ u, P (j u) = u) (ker : LinearMap.ker P = H.map L)
    (x : Z) (a : A) :
    ∃ r, ∀ u s, (j u = x + L s ∧ s - a ∈ H) ↔
      u = P (x + L a) ∧ s = r := by
  let y := x + L a
  have hm : j (P y) - y ∈ H.map L := by
    rw [← ker, LinearMap.mem_ker, map_sub, left, sub_self]
  obtain ⟨w, hw, he⟩ := hm
  have hj : j (P y) = x + L (w + a) := by
    rw [map_add L w a, he]
    dsimp [y]
    abel
  refine ⟨w + a, fun u s => ⟨?_, ?_⟩⟩
  · rintro ⟨hu, hs⟩
    have hh : L (s - a) ∈ LinearMap.ker P := ker.symm ▸ (show L (s - a) ∈ H.map L from
      ⟨_, hs, rfl⟩)
    have hz := LinearMap.mem_ker.mp hh
    rw [map_sub, map_sub, sub_eq_zero] at hz
    have heq : u = P y := by
      rw [← left u, hu, map_add, hz, ← map_add]
    exact ⟨heq, hL (add_left_cancel (hu.symm.trans ((congrArg j heq).trans hj)))⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨hj, by rw [add_sub_cancel_right]; exact hw⟩

private theorem circleServo : Servo := by
  intro g b
  constructor
  · unfold servoField velocity rate
    fun_prop
  intro θ
  have ht := Real.sin_sq_add_cos_sq θ
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (add_comm _ _).trans ht
  · rintro ⟨x, y⟩
    simp only [velocity, turn, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
    constructor
    · intro h
      refine ⟨-x * Real.sin θ + y * Real.cos θ, ?_, ?_⟩
      · linear_combination -x * ht + Real.cos θ * h
      · linear_combination -y * ht + Real.sin θ * h
    · rintro ⟨u, rfl, rfl⟩
      ring
  · exact (Real.hasDerivAt_cos θ).prodMk (Real.hasDerivAt_sin θ)
  · intro c u
    simp only [turn, thrust, velocity, rate, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk,
      Prod.mk.injEq]
    constructor
    · rintro ⟨hx, hy⟩
      have hc : c = -g * Real.cos θ := by
        linear_combination -Real.cos θ * hx - Real.sin θ * hy - c * ht
      refine ⟨hc, ?_⟩
      linear_combination -Real.sin θ * hx + Real.cos θ * hy - (u - c * b) * ht + b * hc
    · rintro ⟨rfl, rfl⟩
      constructor
      · linear_combination g * ht
      · ring
  · rintro ⟨x, y⟩
    simp only [turn, thrust, velocity, zero_smul, add_zero, Prod.smul_mk, smul_eq_mul,
      Prod.mk.injEq]
    constructor
    · intro h
      refine ⟨x * Real.cos θ + y * Real.sin θ, ?_, ?_⟩
      · linear_combination -x * ht - Real.sin θ * h
      · linear_combination -y * ht + Real.cos θ * h
    · rintro ⟨c, rfl, rfl⟩
      ring
  · intro hg hb hc
    have hn := mul_ne_zero (mul_ne_zero hg hb) hc
    constructor
    · intro h
      unfold rate at h
      apply hn
      linear_combination -h
    · rintro ⟨c, h⟩
      simp only [turn, thrust, velocity, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk,
        Prod.mk.injEq] at h
      apply hn
      linear_combination Real.sin θ * h.1 - Real.cos θ * h.2 - g * b * Real.cos θ * ht

end Constrained

theorem OMA.solution : type_of% @OMA.S_mo_77801_c2.main := by
  refine ⟨?_, Constrained.circleServo⟩
  intro E F _ _ _ _ _ _ Q M _ _ _ _ _ _ i K L X _hi hL hX hsecond
  constructor
  · intro m
    let : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, E) (i m).1) :=
      inferInstanceAs (FiniteDimensional ℝ E)
    exact Constrained.virtualWork _ _ (hL m).1 _ _ (K.pos (i m).1)
  · unfold ProjectedDynamics
    intro j H P left ker smooth a ha U
    constructor
    · have hx := smooth X hX
      have hla := smooth _ ha
      unfold SmoothField at hx hla ⊢
      dsimp only [U]
      simp only [map_add]
      exact hx.add_section hla
    · intro m
      obtain ⟨r, hr⟩ := Constrained.split (j m) (L m) (hL m).1 (P m) (H m)
        (left m) (ker m) (X m) (a m)
      refine ⟨?_, r, hr⟩
      have hu := ((hr (U m) r).mpr ⟨rfl, rfl⟩).1
      rw [hu, map_add, hsecond m, (hL m).2.2, add_zero]


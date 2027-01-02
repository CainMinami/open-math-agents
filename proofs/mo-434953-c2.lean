import OMAStatements.S_mo_434953_c2
import Mathlib

namespace CT434953
open OMA.S_mo_434953_c2

variable {M₂ M₁ M₀ S₂ S₁ S₀ : Type} [AddCommGroup M₂] [AddCommGroup M₁] [AddCommGroup M₀]
    [AddCommGroup S₂] [AddCommGroup S₁] [AddCommGroup S₀] (D : SphereBundle M₂ M₁ M₀ S₂ S₁ S₀)

/-- The raw value vanishes up to the explicit integer `u y + e w`. -/
lemma key (y : S₁) (w : M₂) (hy : D.dS' y = 0) (h : D.π₁ y + D.dM w = 0) :
    D.Q y + D.P w = D.u y + D.e w := by
  obtain ⟨τ, rfl⟩ := D.onto w
  obtain ⟨m, κ, hκ, hv⟩ := D.vertical (y + D.dS τ) (by rw [map_add, hy, D.dS_sq, add_zero])
    (by rw [map_add, D.comm, h])
  have h1 := congrArg D.Q hv
  have h2 := congrArg D.u hv
  rw [map_add, map_add, map_zsmul, D.dQ, D.dQ, hκ, D.Q_fib] at h1
  rw [map_add, map_add, map_zsmul, D.du, D.du, hκ, D.u_fib] at h2
  simp at h1 h2
  rw [h1]; exact_mod_cast h2.symm

lemma int_map {A : Type} [AddCommGroup A] (g : A →ₗ[ℤ] ℝ) (h : ∀ a, ∃ n : ℤ, g a = n) :
    ∃ f : A →ₗ[ℤ] ℤ, ∀ a, g a = f a := by
  choose n hn using h
  refine ⟨(AddMonoidHom.mk' n fun a b => ?_).toIntLinearMap, hn⟩
  have : ((n (a + b) : ℤ) : ℝ) = ((n a + n b : ℤ) : ℝ) := by
    push_cast; rw [← hn, ← hn, ← hn, map_add]
  exact_mod_cast this

lemma circ {x y : ℝ} (h : (x : AddCircle (1 : ℝ)) = (y : AddCircle (1 : ℝ))) : ∃ n : ℤ, x - y = n := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff] at h
  obtain ⟨n, hn⟩ := h
  exact ⟨n, by rw [← hn]; simp⟩

lemma circ_int (x : ℝ) (n : ℤ) : ((x + n : ℝ) : AddCircle (1 : ℝ)) = x := by
  rw [AddCircle.coe_add, add_eq_left, AddCircle.coe_eq_zero_iff]
  exact ⟨n, by simp⟩

lemma retract : ∃ r : M₁ →ₗ[ℤ] LinearMap.ker D.dM', ∀ z : LinearMap.ker D.dM', r z = z := by
  have := D.free'
  obtain ⟨s, hs⟩ := Module.projective_lifting_property D.dM'.rangeRestrict LinearMap.id
    D.dM'.surjective_rangeRestrict
  have hs' : ∀ b, D.dM' (s b) = b := fun b => congrArg Subtype.val (LinearMap.congr_fun hs b)
  refine ⟨LinearMap.codRestrict _ (LinearMap.id - s ∘ₗ D.dM'.rangeRestrict) ?_, ?_⟩
  · intro x
    simp [LinearMap.mem_ker, hs']
  · intro z
    have h0 : D.dM'.rangeRestrict (z : M₁) = 0 := Subtype.ext z.2
    apply Subtype.ext
    simp [h0]

end CT434953

open OMA.S_mo_434953_c2 CT434953 in
theorem OMA.solution : type_of% @OMA.S_mo_434953_c2.main := by
  intro M₂ M₁ M₀ S₂ S₁ S₀ _ _ _ _ _ _ D
  choose Y W hY hZ using fun z : LinearMap.ker D.dM' => D.decomp z z.2
  obtain ⟨r, hr⟩ := retract D
  have add1 : ∀ a b, D.dS' (Y (a + b) - Y a - Y b) = 0 := by intro a b; simp [hY]
  have add2 : ∀ a b, D.π₁ (Y (a + b) - Y a - Y b) + D.dM (W (a + b) - W a - W b) = 0 := by
    intro a b
    have h := hZ (a + b)
    rw [Submodule.coe_add, hZ a, hZ b] at h
    simp only [map_sub]
    rw [← sub_eq_zero.2 h.symm]; abel
  have add3 := fun a b => key D _ _ (add1 a b) (add2 a b)
  let χ : LinearMap.ker D.dM' →+ AddCircle (1 : ℝ) :=
    AddMonoidHom.mk' (fun z => ((D.Q (Y z) + D.P (W z) : ℝ) : AddCircle (1 : ℝ))) (by
      intro a b
      have h := add3 a b
      simp only [map_sub] at h
      rw [← AddCircle.coe_add, ← circ_int (D.Q (Y a) + D.P (W a) + (D.Q (Y b) + D.P (W b)))
        (D.u (Y (a + b)) - D.u (Y a) - D.u (Y b) + (D.e (W (a + b)) - D.e (W a) - D.e (W b)))]
      congr 1
      push_cast at h ⊢
      linarith)
  have hχ : ∀ (z : LinearMap.ker D.dM') (y : S₁) (w : M₂), D.dS' y = 0 → (z : M₁) = D.π₁ y + D.dM w →
        χ z = ((D.Q y + D.P w : ℝ) : AddCircle (1 : ℝ)) := by
    intro z y w hy hz
    have h := key D (Y z - y) (W z - w) (by simp [hY, hy]) (by
      have := hZ z
      rw [hz] at this
      simp only [map_sub]
      rw [← sub_eq_zero.2 this.symm]; abel)
    change ((D.Q (Y z) + D.P (W z) : ℝ) : AddCircle (1 : ℝ)) = _
    rw [← circ_int (D.Q y + D.P w) (D.u (Y z) - D.u y + (D.e (W z) - D.e w))]
    congr 1
    simp only [map_sub] at h
    push_cast at h ⊢
    linarith
  refine ⟨χ, hχ, ?_, ?_⟩
  · have := D.free
    have : Module.Projective ℤ (LinearMap.ker D.dM') :=
      Module.Projective.of_split (LinearMap.ker D.dM').subtype r (by ext z; simp [hr])
    obtain ⟨t, ht⟩ := Module.projective_lifting_property
      (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))).toIntLinearMap χ.toIntLinearMap
      (QuotientAddGroup.mk'_surjective _)
    refine ⟨t ∘ₗ r, fun z => ?_⟩
    have := LinearMap.congr_fun ht z
    simp only [LinearMap.comp_apply, hr]
    exact this
  · intro T hT
    have hc : ∀ w, ∃ n : ℤ, (D.P - T ∘ₗ D.dM) w = n := by
      intro w
      have h1 := hχ ⟨D.dM w, D.dM_sq w⟩ 0 w (by simp) (by simp)
      have h2 := hT ⟨D.dM w, D.dM_sq w⟩
      rw [h1] at h2
      obtain ⟨n, hn⟩ := circ h2.symm
      exact ⟨n, by simpa using hn⟩
    obtain ⟨c, hc⟩ := int_map _ hc
    have hc' : ∀ w, T (D.dM w) = D.P w - c w := by
      intro w; rw [← hc w]; simp
    refine ⟨c, hc', ?_, ?_⟩
    · intro c' h'
      ext w
      have := (h' w).symm.trans (hc' w)
      have h2 : ((c' w : ℤ) : ℝ) = c w := by linarith
      exact_mod_cast h2
    · let g : LinearMap.ker D.dM' →ₗ[ℤ] ℝ := (AddMonoidHom.mk'
        (fun z => D.Q (Y z) + D.P (W z) - T z - D.u (Y z) - D.e (W z)) (by
          intro a b
          have h := add3 a b
          simp only [map_sub] at h
          push_cast at h
          simp only [Submodule.coe_add, map_add]
          linarith)).toIntLinearMap
      have hg : ∀ z, g z = D.Q (Y z) + D.P (W z) - T z - D.u (Y z) - D.e (W z) := fun _ => rfl
      obtain ⟨k, hk⟩ := int_map g (by
        intro z
        obtain ⟨n, hn⟩ := circ (hT z).symm
        exact ⟨n - D.u (Y z) - D.e (W z), by rw [hg, hn]; push_cast; ring⟩)
      refine ⟨k ∘ₗ r, fun w => ?_⟩
      have h1 := hk ⟨D.dM w, D.dM_sq w⟩
      have h2 := hZ ⟨D.dM w, D.dM_sq w⟩
      rw [hg] at h1
      have h3 := key D (Y ⟨D.dM w, D.dM_sq w⟩) (W ⟨D.dM w, D.dM_sq w⟩ - w) (hY _) (by
        simp only [map_sub]
        simp only at h2
        rw [← sub_eq_zero.2 h2.symm]; abel)
      have h4 := hr ⟨D.dM w, D.dM_sq w⟩
      simp only at h4 h1
      simp only [LinearMap.comp_apply, h4]
      have h5 := hc' w
      simp only [map_sub] at h3
      push_cast at h3
      have : ((c w - D.e w : ℤ) : ℝ) = k ⟨D.dM w, D.dM_sq w⟩ := by
        push_cast; linarith
      exact_mod_cast this

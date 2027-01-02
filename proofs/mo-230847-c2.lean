import OMAStatements.S_mo_230847_c2
import Mathlib

namespace C2_230847
open groupCohomology OMA.S_mo_230847_c2

variable {K L : Type} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
  {γ : (L ≃ₐ[K] L) × (L ≃ₐ[K] L) → Lˣ}

omit [FiniteDimensional K L] in
lemma coc (hγ : IsMulCocycle₂ γ) (g h j : L ≃ₐ[K] L) :
    (γ (g * h, j) : L) * γ (g, h) = g (γ (h, j) : L) * γ (g, h * j) := by
  have := congrArg Units.val (hγ g h j)
  simpa [AlgEquiv.smul_units_def] using this

omit [FiniteDimensional K L] in
lemma one_fst (hγ : IsMulCocycle₂ γ) (g : L ≃ₐ[K] L) : (γ (1, g) : L) = γ (1, 1) := by
  rw [map_one_fst_of_isMulCocycle₂ hγ]

omit [FiniteDimensional K L] in
lemma one_snd (hγ : IsMulCocycle₂ γ) (g : L ≃ₐ[K] L) : (γ (g, 1) : L) = g (γ (1, 1) : L) := by
  rw [map_one_snd_of_isMulCocycle₂ hγ]
  simp [AlgEquiv.smul_units_def]

lemma assoc (hγ : IsMulCocycle₂ γ) (a b c : (L ≃ₐ[K] L) → L) :
    cmul γ (cmul γ a b) c = cmul γ a (cmul γ b c) := by
  funext k
  simp only [cmul, Finset.sum_mul, map_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  refine Fintype.sum_equiv (Equiv.mulLeft h⁻¹) _ _ fun g => ?_
  simp only [Equiv.coe_mulLeft, map_mul]
  have e1 : (h⁻¹ * g)⁻¹ * (h⁻¹ * k) = g⁻¹ * k := by group
  have e2 : h ((h⁻¹ * g) (c (g⁻¹ * k))) = g (c (g⁻¹ * k)) := by
    rw [← AlgEquiv.mul_apply, mul_inv_cancel_left]
  have h1 := coc hγ h (h⁻¹ * g) (g⁻¹ * k)
  rw [mul_inv_cancel_left, show h⁻¹ * g * (g⁻¹ * k) = h⁻¹ * k by group] at h1
  rw [e1, e2]
  linear_combination (a h * h (b (h⁻¹ * g)) * g (c (g⁻¹ * k))) * h1

open Classical in
lemma unit_left (hγ : IsMulCocycle₂ γ) (a : (L ≃ₐ[K] L) → L) : cmul γ (cone γ) a = a := by
  funext k
  rw [cmul, Finset.sum_eq_single 1]
  · rw [cone, Pi.single_eq_same, inv_one, one_mul, one_fst hγ, AlgEquiv.one_apply]
    rw [mul_right_comm, Units.inv_mul, one_mul]
  · intro g _ hg
    rw [cone, Pi.single_eq_of_ne hg, zero_mul, zero_mul]
  · simp

open Classical in
lemma unit_right (hγ : IsMulCocycle₂ γ) (a : (L ≃ₐ[K] L) → L) : cmul γ a (cone γ) = a := by
  funext k
  rw [cmul, Finset.sum_eq_single k]
  · rw [inv_mul_cancel, cone, Pi.single_eq_same, one_snd hγ, mul_assoc, ← map_mul, Units.inv_mul,
      map_one, mul_one]
  · intro g _ hg
    have : g⁻¹ * k ≠ 1 := fun h => hg (inv_mul_eq_one.mp h)
    rw [cone, Pi.single_eq_of_ne this, map_zero, mul_zero, zero_mul]
  · simp

lemma cmul_zero (a : (L ≃ₐ[K] L) → L) : cmul γ a 0 = 0 := by
  funext k
  simp [cmul]

open Classical in
lemma necessary (hγ : IsMulCocycle₂ γ) (hdiv : IsDivision γ) : CondC γ := by
  rintro H hH ⟨β, hβ⟩
  obtain ⟨⟨s, hsH⟩, hs1'⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hH
  have hs1 : s ≠ 1 := fun h => hs1' (Subtype.ext h)
  have hβ' : ∀ g h : H, g.1 (β h : L) * β g = γ (g.1, h.1) * β (g * h) := by
    intro g h
    have h1 := hβ g h
    have h2 : (g • β h) * β g = γ (g.1, h.1) * β (g * h) := by
      have h1 : g • β h / β (g * h) * β g = γ (g.1, h.1) := h1
      rw [← h1, div_mul_eq_mul_div, div_mul_cancel]
    have := congrArg Units.val h2
    simpa [Subgroup.smul_def, AlgEquiv.smul_units_def] using this
  let w : (L ≃ₐ[K] L) → L := fun g => if h : g ∈ H then (β ⟨g, h⟩ : L)⁻¹ else 0
  let D : (L ≃ₐ[K] L) → L := fun m => (if m = 1 then 1 else 0) - (if m = s then 1 else 0)
  let y : (L ≃ₐ[K] L) → L := fun m => D m * w m
  have hx : w ≠ 0 := by
    intro h
    have := congrFun h 1
    simp [w, H.one_mem] at this
  have hy : y ≠ 0 := by
    intro h
    have := congrFun h 1
    simp [y, w, D, H.one_mem, hs1.symm] at this
  have hxy : cmul γ w y = 0 := by
    funext k
    have e : ∀ g, w g * g (y (g⁻¹ * k)) * (γ (g, g⁻¹ * k) : L) = D (g⁻¹ * k) * w k := by
      intro g
      have hD : g (D (g⁻¹ * k)) = D (g⁻¹ * k) := by
        simp only [D]
        split_ifs <;> simp
      simp only [y, map_mul, hD]
      by_cases hg : g ∈ H
      · by_cases hk : k ∈ H
        · have hm : g⁻¹ * k ∈ H := H.mul_mem (H.inv_mem hg) hk
          have h1 := hβ' ⟨g, hg⟩ ⟨g⁻¹ * k, hm⟩
          have h2 : (⟨g, hg⟩ * ⟨g⁻¹ * k, hm⟩ : H) = ⟨k, hk⟩ := Subtype.ext (by simp)
          rw [h2] at h1
          simp only [w, dif_pos hg, dif_pos hk, dif_pos hm, map_inv₀]
          have n1 : g (β ⟨g⁻¹ * k, hm⟩ : L) ≠ 0 := by simp
          have n2 : (β ⟨g, hg⟩ : L) ≠ 0 := Units.ne_zero _
          have n3 : (β ⟨k, hk⟩ : L) ≠ 0 := Units.ne_zero _
          simp only at h1
          field_simp
          linear_combination (-D (g⁻¹ * k)) * h1
        · have hm : g⁻¹ * k ∉ H := fun h => hk (by simpa using H.mul_mem hg h)
          simp [w, hk, hm]
      · by_cases hk : k ∈ H
        · have hm : g⁻¹ * k ∉ H := fun h => hg (by
            have := H.mul_mem hk (H.inv_mem h)
            simpa using this)
          have m1 : g⁻¹ * k ≠ 1 := fun h => hm (h ▸ H.one_mem)
          have m2 : g⁻¹ * k ≠ s := fun h => hm (h ▸ hsH)
          simp [w, hg, D, m1, m2]
        · simp [w, hg, hk]
    simp only [cmul, e, Pi.zero_apply]
    rw [← Finset.sum_mul]
    have : ∑ g, D (g⁻¹ * k) = 0 := by
      rw [Fintype.sum_equiv ((Equiv.inv _).trans (Equiv.mulRight k)) (fun g => D (g⁻¹ * k)) D
        (fun g => rfl)]
      simp [D]
    rw [this, zero_mul]
  obtain ⟨b, -, hb⟩ := hdiv w hx
  apply hy
  rw [← unit_left hγ y, ← hb, assoc hγ, hxy, cmul_zero]

lemma sufficient (hγ : IsMulCocycle₂ γ) (h2 : Nat.card (L ≃ₐ[K] L) = 2)
    (hnc : ¬ IsMulCoboundary₂ γ) : IsDivision γ := by
  classical
  obtain ⟨s, hs1, hs⟩ : ∃ s : L ≃ₐ[K] L, s ≠ 1 ∧ ∀ g, g = 1 ∨ g = s := by
    rw [Nat.card_eq_two_iff' 1] at h2
    obtain ⟨s, hs, hu⟩ := h2
    exact ⟨s, hs, fun g => or_iff_not_imp_left.mpr fun h => hu g h⟩
  have huniv : (Finset.univ : Finset (L ≃ₐ[K] L)) = {1, s} := by
    ext g; simpa using hs g
  have hss : s * s = 1 := (hs (s * s)).resolve_right fun h => hs1 (by simpa using h)
  have hinv : s⁻¹ = s := inv_eq_of_mul_eq_one_left hss
  have hss' : ∀ x, s (s x) = x := fun x => by rw [← AlgEquiv.mul_apply, hss]; rfl
  set c : L := (γ (1, 1) : L) with hc
  set d : L := (γ (s, s) : L) with hd
  have c0 : c ≠ 0 := Units.ne_zero _
  have d0 : d ≠ 0 := Units.ne_zero _
  have sc0 : s c ≠ 0 := by simpa using c0
  have hcd : c * d = s d * s c := by
    have := coc hγ s s s
    rwa [hss, one_fst hγ s, one_snd hγ s] at this
  have m1 : ∀ a b : (L ≃ₐ[K] L) → L, cmul γ a b 1 = a 1 * b 1 * c + a s * s (b s) * d := by
    intro a b
    rw [cmul, huniv, Finset.sum_pair hs1.symm]
    simp only [inv_one, mul_one, hinv, AlgEquiv.one_apply, hc, hd]
  have m2 : ∀ a b : (L ≃ₐ[K] L) → L, cmul γ a b s = a 1 * b s * c + a s * s (b 1) * s c := by
    intro a b
    rw [cmul, huniv, Finset.sum_pair hs1.symm]
    simp only [inv_one, one_mul, hinv, hss, AlgEquiv.one_apply, one_fst hγ s, one_snd hγ s, hc]
  have right : ∀ a : (L ≃ₐ[K] L) → L, a ≠ 0 → ∃ b, cmul γ a b = cone γ := by
    intro a ha
    have hE : a 1 * s (a 1) * s c - a s * s (a s) * d ≠ 0 := by
      intro hE
      by_cases has : a s = 0
      · rw [has] at hE
        have h1 : a 1 = 0 := by
          by_contra h
          have : s (a 1) ≠ 0 := by simpa using h
          simp [h, this, sc0] at hE
        apply ha
        funext g
        rcases hs g with hg | hg <;> simp [hg, h1, has]
      · apply hnc
        have hsas : s (a s) ≠ 0 := by simpa using has
        have ha1 : a 1 ≠ 0 := by
          intro h
          rw [h] at hE
          simp [has, d0] at hE
        have nz : c * (a 1 / a s) ≠ 0 := mul_ne_zero c0 (div_ne_zero ha1 has)
        refine ⟨fun g => if g = 1 then γ (1, 1) else Units.mk0 _ nz, fun g h => ?_⟩
        ext
        have gen : ∀ x y z : Lˣ, ((g • x / y * z : Lˣ) : L) = g (x : L) / y * z := by
          intro x y z
          simp [AlgEquiv.smul_units_def]
        rw [gen]
        rcases hs g with hg | hg <;> rcases hs h with hh | hh <;> rw [hg, hh]
        · simp only [if_true, mul_one, AlgEquiv.one_apply]
          field_simp
        · simp only [hs1, if_true, if_false, one_mul, AlgEquiv.one_apply, one_fst hγ s]
          rw [div_self (Units.ne_zero _), one_mul]
        · simp only [hs1, if_true, if_false, mul_one, one_snd hγ s]
          rw [div_mul_cancel₀ _ (Units.ne_zero _)]
        · simp only [hs1, hss, if_true, if_false, Units.val_mk0]
          rw [← hc, ← hd, map_mul, map_div₀]
          field_simp
          linear_combination hE
    set E := a 1 * s (a 1) * s c - a s * s (a s) * d with hEdef
    refine ⟨fun g => if g = 1 then s (a 1) * s c * (E⁻¹ * (c ^ 2)⁻¹) else
      -a s * s c * s (E⁻¹ * (c ^ 2)⁻¹), ?_⟩
    funext g
    rcases hs g with hg | hg <;> rw [hg]
    · rw [m1, cone, Pi.single_eq_same]
      simp only [hs1, if_true, if_false, map_mul, map_neg, hss']
      rw [Units.val_inv_eq_inv_val, ← hc]
      field_simp
      linear_combination hEdef.symm
    · rw [m2, cone, Pi.single_eq_of_ne hs1]
      simp only [hs1, if_true, if_false, map_mul, hss']
      ring
  have one0 : cone γ ≠ 0 := by
    intro h
    have := congrFun h 1
    simp [cone] at this
  intro a ha
  obtain ⟨b, hb⟩ := right a ha
  have hb0 : b ≠ 0 := by
    rintro rfl
    exact one0 (by rw [← hb, cmul_zero])
  obtain ⟨a', ha'⟩ := right b hb0
  have : a = a' := by
    rw [← unit_right hγ a, ← ha', ← assoc hγ, hb, unit_left hγ]
  subst this
  exact ⟨b, hb, ha'⟩

lemma top_case (h2 : Nat.card (L ≃ₐ[K] L) = 2) (hC : CondC γ) : ¬ IsMulCoboundary₂ γ := by
  rintro ⟨β, hβ⟩
  refine hC ⊤ ?_ ⟨fun g => β g.1, fun g h => hβ g.1 h.1⟩
  intro h
  have : Nontrivial (L ≃ₐ[K] L) := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  exact bot_ne_top h.symm

end C2_230847

open C2_230847 in
theorem OMA.solution : type_of% @OMA.S_mo_230847_c2.main := by
  intro K L _ _ _ _ _ γ hγ
  refine ⟨assoc hγ, fun a => ⟨unit_left hγ a, unit_right hγ a⟩, necessary hγ, fun h2 => ?_⟩
  exact ⟨⟨necessary hγ, fun hC => sufficient hγ h2 (top_case h2 hC)⟩,
    ⟨fun hd => top_case h2 (necessary hγ hd), sufficient hγ h2⟩⟩

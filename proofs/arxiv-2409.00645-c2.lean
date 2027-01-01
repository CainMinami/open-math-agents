import OMAStatements.S_arxiv_2409_00645_c2
import Mathlib

namespace DCI
open OMA.S_arxiv_2409_00645_c2

variable {G : Type} [Group G]

/-- Isomorphic Cayley digraphs of a subgroup give isomorphic Cayley digraphs of the group. -/
lemma lift (H : Subgroup G) (S T : Set H) (h : CayIso S T) :
    CayIso ((↑) '' S : Set G) ((↑) '' T : Set G) := by
  classical
  obtain ⟨f, hf⟩ := h
  let o : G → G := fun x => (QuotientGroup.mk x : G ⧸ H).out
  have ho : ∀ x, (o x)⁻¹ * x ∈ H := fun x => by
    rw [← QuotientGroup.eq]; exact Quotient.out_eq' _
  have hoo : ∀ x y, x⁻¹ * y ∈ H → o x = o y := fun x y h => by
    simp only [o]; rw [QuotientGroup.eq.2 h]
  have hoh : ∀ x (h : H), o (o x * h) = o x := fun x h => by
    have h1 : (o x)⁻¹ * (o x * h) ∈ H := by simp
    rw [← hoo _ _ h1, hoo _ _ (ho x)]
  let mk : (f : H → H) → G → G := fun f x => o x * f ⟨(o x)⁻¹ * x, ho x⟩
  have mkl : ∀ a b : H → H, (∀ z, a (b z) = z) → ∀ x, mk a (mk b x) = x := by
    intro a b hab x
    have e1 : o (mk b x) = o x := hoh _ _
    have e2 : (⟨(o (mk b x))⁻¹ * mk b x, ho _⟩ : H) = b ⟨(o x)⁻¹ * x, ho x⟩ := by
      apply Subtype.ext
      simp only [e1]
      simp [mk]
    change o (mk b x) * a ⟨(o (mk b x))⁻¹ * mk b x, ho _⟩ = x
    rw [e2, e1, hab]; simp
  refine ⟨⟨mk f, mk f.symm, mkl _ _ (by simp), mkl _ _ (by simp)⟩, fun x y => ?_⟩
  change x⁻¹ * y ∈ _ ↔ (mk f x)⁻¹ * mk f y ∈ _
  have hH : ∀ S : Set H, ∀ z ∈ ((↑) '' S : Set G), z ∈ H := by rintro S _ ⟨z, -, rfl⟩; exact z.2
  by_cases hxy : x⁻¹ * y ∈ H
  · have e := hoo _ _ hxy
    have h1 := hf ⟨(o x)⁻¹ * x, ho x⟩ ⟨(o y)⁻¹ * y, ho y⟩
    have a1 : x⁻¹ * y = (((⟨(o x)⁻¹ * x, ho x⟩ : H)⁻¹ * ⟨(o y)⁻¹ * y, ho y⟩ : H) : G) := by
      simp [e]
    have a2 : (mk f x)⁻¹ * mk f y = (((f ⟨(o x)⁻¹ * x, ho x⟩)⁻¹ * f ⟨(o y)⁻¹ * y, ho y⟩ : H) : G) := by
      simp [mk, e]
    rw [a1, a2, Subtype.val_injective.mem_set_image, Subtype.val_injective.mem_set_image]
    exact h1
  · refine iff_of_false (fun h => hxy (hH _ _ h)) (fun h => hxy ?_)
    have h := hH _ _ h
    have h2 := hoo _ _ h
    have e1 : o (mk f x) = o x := hoh _ _
    have e2 : o (mk f y) = o y := hoh _ _
    rw [e1, e2] at h2
    have := H.mul_mem (H.inv_mem (ho x)) (ho y)
    rw [h2] at this
    simpa using this

/-- The generating case of the subgroup statement. -/
lemma core [Finite G] (hG : IsDCI G) (H : Subgroup G) (S T : Set H) (hS : 1 ∉ S) (hT : 1 ∉ T)
    (h : CayIso S T) (hgen : Subgroup.closure S = ⊤) : ∃ σ : H ≃* H, σ '' S = T := by
  obtain ⟨σ, hσ⟩ := hG _ _ (by simpa using hS) (by simpa using hT) (lift H S T h)
  have hle : H.map (σ : G →* G) ≤ H := by
    have e : H = Subgroup.closure ((↑) '' S : Set G) := by
      have := congrArg (Subgroup.map H.subtype) hgen
      rw [MonoidHom.map_closure] at this
      rw [← MonoidHom.range_eq_map, Subgroup.range_subtype] at this
      exact this.symm
    nth_rw 1 [e]
    rw [MonoidHom.map_closure, Subgroup.closure_le]
    change σ '' _ ⊆ _
    rw [hσ]
    rintro _ ⟨z, -, rfl⟩; exact z.2
  have heq : H.map (σ : G →* G) = H := by
    refine Subgroup.eq_of_le_of_card_ge hle ?_
    exact (Nat.card_congr (σ.subgroupMap H).toEquiv).le
  let τ : H ≃* H := (σ.subgroupMap H).trans (MulEquiv.subgroupCongr heq)
  have hτ : ∀ x : H, ((τ x : H) : G) = σ x := fun x => rfl
  refine ⟨τ, ?_⟩
  apply Set.image_injective.2 Subtype.val_injective
  rw [← hσ, Set.image_image, Set.image_image]
  simp only [hτ]

lemma sub [Finite G] (hG : IsDCI G) (H : Subgroup G) : IsDCI H := by
  intro S T hS hT h
  by_cases h1 : Subgroup.closure S = ⊤
  · exact core hG H S T hS hT h h1
  let S' : Set H := {x | x ≠ 1 ∧ x ∉ S}
  let T' : Set H := {x | x ≠ 1 ∧ x ∉ T}
  have h2 : Subgroup.closure S' = ⊤ := by
    obtain ⟨a, ha⟩ : ∃ a, a ∉ Subgroup.closure S := by
      by_contra hc; push Not at hc; exact h1 (eq_top_iff.2 fun x _ => hc x)
    have hin : ∀ x, x ∉ Subgroup.closure S → x ∈ Subgroup.closure S' := fun x hx =>
      Subgroup.subset_closure ⟨fun h => hx (h ▸ one_mem _), fun h => hx (Subgroup.subset_closure h)⟩
    rw [eq_top_iff]
    intro x _
    by_cases hx : x ∈ Subgroup.closure S
    · have h3 : a * x ∉ Subgroup.closure S := fun h => ha ((Subgroup.mul_mem_cancel_right _ hx).1 h)
      exact (Subgroup.mul_mem_cancel_left _ (hin a ha)).1 (hin _ h3)
    · exact hin x hx
  have h3 : CayIso S' T' := by
    obtain ⟨f, hf⟩ := h
    refine ⟨f, fun x y => ?_⟩
    have := hf x y
    simp only [Arc, S', T', Set.mem_ofPred_eq, ne_eq, inv_mul_eq_one] at this ⊢
    rw [this, f.injective.eq_iff]
  obtain ⟨σ, hσ⟩ := core hG H S' T' (by simp [S']) (by simp [T']) h3 h2
  refine ⟨σ, ?_⟩
  ext y
  obtain ⟨x, rfl⟩ := σ.surjective y
  have h4 : σ x ∈ T' ↔ x ∈ S' := by rw [← hσ, σ.injective.mem_set_image]
  rw [σ.injective.mem_set_image]
  by_cases hx : x = 1
  · subst hx; simp [hS, hT]
  · simp only [S', T', Set.mem_ofPred_eq, ne_eq, EmbeddingLike.map_eq_one_iff, hx, not_false_eq_true,
      true_and] at h4
    exact (not_iff_not.1 h4).symm

/-- A DCI-group with an element of order `n` forces the additive version for `ZMod n`. -/
lemma zmod [Finite G] (hG : IsDCI G) (g : G) (n : ℕ) (hg : orderOf g = n) (S T : Set (ZMod n))
    (hS : 0 ∉ S) (hT : 0 ∉ T) (f : ZMod n ≃ ZMod n) (hf : ∀ x y, y - x ∈ S ↔ f y - f x ∈ T) :
    ∃ σ : ZMod n ≃+ ZMod n, ∀ x ∈ S, σ x ∈ T := by
  rw [← Nat.card_zpowers] at hg
  subst hg
  let e : Multiplicative (ZMod (Nat.card (Subgroup.zpowers g))) ≃* Subgroup.zpowers g :=
    zmodCyclicMulEquiv inferInstance
  obtain ⟨σ, hσ⟩ := sub hG (Subgroup.zpowers g) {x | (e.symm x).toAdd ∈ S} {x | (e.symm x).toAdd ∈ T}
    (by simpa using hS) (by simpa using hT)
    ⟨(e.symm.toEquiv.trans (Multiplicative.toAdd.trans (f.trans Multiplicative.ofAdd))).trans e.toEquiv, by
      intro x y
      have := hf (e.symm x).toAdd (e.symm y).toAdd
      simp only [Arc, Set.mem_ofPred_eq, map_mul, map_inv, toAdd_mul, toAdd_inv, Equiv.trans_apply,
        MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe, MulEquiv.symm_apply_apply, toAdd_ofAdd]
      rw [neg_add_eq_sub, neg_add_eq_sub]
      exact this⟩
  refine ⟨AddEquiv.toMultiplicative.symm ((e.trans σ).trans e.symm), fun x hx => ?_⟩
  have h1 : σ (e (Multiplicative.ofAdd x)) ∈ {x | (e.symm x).toAdd ∈ T} := by
    rw [← hσ]; exact Set.mem_image_of_mem _ (by simpa using hx)
  exact h1

lemma no8 [Finite G] (hG : IsDCI G) (g : G) : orderOf g ≠ 8 := by
  intro hg
  let F : ZMod 8 → ZMod 8 := ![0, 1, 6, 7, 4, 5, 2, 3]
  obtain ⟨σ, hσ⟩ := zmod hG g 8 hg {1, 2, 5} {1, 5, 6} (by decide) (by decide)
    ⟨F, F, fun x => by revert x; decide, fun x => by revert x; decide⟩ (by
      simp only [Equiv.coe_fn_mk, Set.mem_insert_iff, Set.mem_singleton_iff]
      decide)
  have h1 := hσ 1 (by simp)
  have h2 := hσ 2 (by simp)
  rw [show (2 : ZMod 8) = 1 + 1 by decide, map_add] at h2
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2
  revert h1 h2
  generalize σ 1 = u
  revert u
  decide

lemma nosq [Finite G] (hG : IsDCI G) (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (g : G) :
    orderOf g ≠ p ^ 2 := by
  intro hg
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let π : ZMod (p ^ 2) →+* ZMod p := ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p)
  let s : ZMod p → ZMod (p ^ 2) := fun a => (a.val : ZMod (p ^ 2))
  have hs : ∀ a, π (s a) = a := fun a => by simp [s]
  have hpp : ((p : ZMod (p ^ 2)) * p) = 0 := by
    have := ZMod.natCast_self (p ^ 2)
    rwa [pow_two, Nat.cast_mul, ← pow_two] at this
  have hπp : π (p : ZMod (p ^ 2)) = 0 := by simp
  have hker : ∀ z, π z = 0 → (p : ZMod (p ^ 2)) * z = 0 := by
    intro z hz
    have h1 : π ((z.val : ℕ) : ZMod (p ^ 2)) = 0 := by rw [ZMod.natCast_zmod_val]; exact hz
    rw [map_natCast] at h1
    obtain ⟨c, hc⟩ := (ZMod.natCast_eq_zero_iff _ _).1 h1
    rw [← ZMod.natCast_zmod_val z, hc, Nat.cast_mul, ← mul_assoc, hpp, zero_mul]
  have hp0 : (p : ZMod (p ^ 2)) ≠ 0 := by
    intro h
    have := Nat.le_of_dvd hp.pos ((ZMod.natCast_eq_zero_iff _ _).1 h)
    nlinarith [hp.two_le]
  have h2u : IsUnit (2 : ZMod (p ^ 2)) := by
    have : ((2 : ℕ) : ZMod (p ^ 2)) = 2 := by norm_num
    rw [← this, ZMod.isUnit_iff_coprime]
    exact Nat.Coprime.pow_right _ ((Nat.coprime_primes Nat.prime_two hp).2 h2.symm)
  let F : ZMod (p ^ 2) → ZMod (p ^ 2) := fun x => 2 * x - s (π x)
  have hF : ∀ x, π (F x) = π x := fun x => by
    simp only [F, map_sub, map_mul, hs, map_ofNat]; ring
  have hinj : Function.Injective F := by
    intro x y h
    have h1 : π x = π y := by rw [← hF x, ← hF y, h]
    simp only [F, h1, sub_left_inj] at h
    exact h2u.mul_left_cancel h
  have hbij := Finite.injective_iff_bijective.1 hinj
  have hdiff : ∀ x y, π (y - x) = 0 → F y - F x = 2 * (y - x) := by
    intro x y h
    have : π y = π x := by rwa [map_sub, sub_eq_zero] at h
    simp only [F, this]; ring
  have hπd : ∀ x y, π (F y - F x) = π (y - x) := fun x y => by rw [map_sub, hF, hF, map_sub]
  obtain ⟨σ, hσ⟩ := zmod hG g (p ^ 2) hg {x | π x = 1 ∨ x = p} {x | π x = 1 ∨ x = 2 * p}
    (by simp [hp0.symm]) (by
      simp only [Set.mem_ofPred_eq, map_zero, zero_ne_one, false_or]
      intro h
      exact hp0 (h2u.mul_left_cancel (by rw [← h, mul_zero])))
    (Equiv.ofBijective F hbij) (by
      intro x y
      simp only [Set.mem_ofPred_eq, Equiv.ofBijective_apply, hπd]
      refine or_congr Iff.rfl ⟨fun h => ?_, fun h => ?_⟩
      · rw [hdiff _ _ (by rw [h, hπp]), h]
      · have h0 : π (y - x) = 0 := by rw [← hπd, h, map_mul, hπp, mul_zero]
        rw [hdiff _ _ h0] at h
        exact h2u.mul_left_cancel h)
  have h1 := hσ 1 (Or.inl (map_one π))
  have h3 := hσ p (Or.inr rfl)
  have h4 : σ (p : ZMod (p ^ 2)) = p * σ 1 := by
    have : (p : ZMod (p ^ 2)) = p • 1 := by simp
    rw [this, map_nsmul, nsmul_eq_mul]; simp
  rcases h1 with h1 | h1
  · have h5 : (p : ZMod (p ^ 2)) * σ 1 = p := by
      have := hker (σ 1 - 1) (by rw [map_sub, h1, map_one, sub_self])
      rwa [mul_sub, mul_one, sub_eq_zero] at this
    rw [h4, h5] at h3
    rcases h3 with h3 | h3
    · rw [hπp] at h3; exact zero_ne_one h3
    · exact hp0 (by linear_combination h3 * (-1))
  · have h5 : σ (p : ZMod (p ^ 2)) = 0 := by rw [h4, h1]; linear_combination 2 * hpp
    exact hp0 ((map_eq_zero_iff σ σ.injective).1 h5)

end DCI

theorem OMA.solution : type_of% @OMA.S_arxiv_2409_00645_c2.main := by
  intro G _ _ hG
  exact ⟨DCI.sub hG, fun p hp h2 g => DCI.nosq hG p hp h2 g, DCI.no8 hG⟩

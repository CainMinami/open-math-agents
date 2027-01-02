import OMAStatements.S_mo_384298_c2
import Mathlib

open OMA.S_mo_384298_c2

namespace PrimeIdx

theorem exists_abelian (G : Type) [Group G] [Nontrivial G] (hs : Group.IsSolvable G) :
    ∃ A : Subgroup G, A.Normal ∧ A ≠ ⊥ ∧ ∀ a ∈ A, ∀ b ∈ A, a * b = b * a := by
  classical
  have hex : ∃ n, derivedSeries G n = ⊥ := hs.solvable
  have h0 : Nat.find hex ≠ 0 := by
    intro h
    have := Nat.find_spec hex
    rw [h, derivedSeries_zero] at this
    exact top_ne_bot this
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h0
  refine ⟨derivedSeries G m, derivedSeries_normal _ _, Nat.find_min hex (by omega), ?_⟩
  intro a ha b hb
  have h1 := Nat.find_spec hex
  rw [hm, Nat.succ_eq_add_one, derivedSeries_succ] at h1
  have h2 := Subgroup.commutator_mem_commutator ha hb
  rw [h1, Subgroup.mem_bot] at h2
  exact commutatorElement_eq_one_iff_mul_comm.mp h2

theorem coatom {G : Type} [Group G] [Finite G] (H : Subgroup G) {p : ℕ} (hp : p.Prime)
    (hi : H.index = p) {K : Subgroup G} (hK : H ≤ K) (hne : ¬ K ≤ H) : K = ⊤ := by
  have h := Subgroup.relIndex_mul_index hK
  rw [hi] at h
  rcases (Nat.dvd_prime hp).mp (Dvd.intro_left _ h) with h1 | h1
  · exact Subgroup.index_eq_one.mp h1
  · rw [h1] at h
    have : H.relIndex K = 1 := Nat.eq_of_mul_eq_mul_right hp.pos (by simpa using h)
    exact absurd (Subgroup.relIndex_eq_one.mp this) hne

theorem forward {p : ℕ} (hp : p.Prime) (G : Type) [Group G] [Finite G] (H : Subgroup G)
    (hs : Group.IsSolvable G) (hi : H.index = p) (hc : H.normalCore = ⊥) :
    (∃ N : Subgroup G, N.Normal ∧ Nat.card N = p ∧ N.IsComplement' H ∧
        ∀ h ∈ H, (∀ n ∈ N, h * n * h⁻¹ = n) → h = 1) ∧
      IsCyclic H ∧ Nat.card H ∣ p - 1 := by
  haveI : Nontrivial G := by
    by_contra hn
    rw [not_nontrivial_iff_subsingleton] at hn
    have : H = ⊤ := Subsingleton.elim _ _
    rw [this, Subgroup.index_top] at hi
    exact hp.one_lt.ne hi
  obtain ⟨A, hA, hA0, hcomm⟩ := exists_abelian G hs
  have core : ∀ K : Subgroup G, K.Normal → K ≤ H → K = ⊥ := fun K hK h => by
    have := (Subgroup.normal_le_normalCore (H := H) (N := K)).mpr h
    rwa [hc, le_bot_iff] at this
  have hAH : ¬ A ≤ H := fun h => hA0 (core A hA h)
  have hsup : H ⊔ A = ⊤ := coatom H hp hi le_sup_left (fun h => hAH (le_sup_right.trans h))
  have dec : ∀ g : G, ∃ h ∈ H, ∃ a ∈ A, h * a = g := fun g =>
    Subgroup.mem_sup_of_normal_right.mp (hsup ▸ Subgroup.mem_top g)
  have hinf : H ⊓ A = ⊥ := by
    refine core _ ⟨fun k hk g => ?_⟩ inf_le_left
    obtain ⟨h, hh, a, ha, rfl⟩ := dec g
    have hka : a * k * a⁻¹ = k := by rw [hcomm a ha k hk.2, mul_assoc, mul_inv_cancel, mul_one]
    have e : h * a * k * (h * a)⁻¹ = h * k * h⁻¹ := by
      rw [show h * a * k * (h * a)⁻¹ = h * (a * k * a⁻¹) * h⁻¹ by group, hka]
    rw [e]
    exact ⟨H.mul_mem (H.mul_mem hh hk.1) (H.inv_mem hh), hA.conj_mem k hk.2 h⟩
  have hcompl : A.IsComplement' H := by
    refine Subgroup.isComplement'_of_disjoint_and_mul_eq_univ ?_ ?_
    · rw [disjoint_iff, inf_comm, hinf]
    · rw [← Subgroup.normal_mul, sup_comm, hsup]; rfl
  have hcard : Nat.card A = p := by rw [← hcompl.index_eq_card, hi]
  have faith : ∀ h ∈ H, (∀ n ∈ A, h * n * h⁻¹ = n) → h = 1 := by
    have : H ⊓ Subgroup.centralizer (A : Set G) = ⊥ := by
      refine core _ ⟨fun k hk g => ?_⟩ inf_le_left
      obtain ⟨h, hh, a, ha, rfl⟩ := dec g
      have hka : a * k * a⁻¹ = k := by
        rw [Subgroup.mem_centralizer_iff.mp hk.2 a ha, mul_assoc, mul_inv_cancel, mul_one]
      have e : h * a * k * (h * a)⁻¹ = h * k * h⁻¹ := by
        rw [show h * a * k * (h * a)⁻¹ = h * (a * k * a⁻¹) * h⁻¹ by group, hka]
      rw [e]
      exact ⟨H.mul_mem (H.mul_mem hh hk.1) (H.inv_mem hh),
        (inferInstance : (Subgroup.centralizer (A : Set G)).Normal).conj_mem k hk.2 h⟩
    intro h hh hn
    have hm : h ∈ H ⊓ Subgroup.centralizer (A : Set G) :=
      ⟨hh, Subgroup.mem_centralizer_iff.mpr fun n hn' => by
        have := hn n hn'
        exact (mul_inv_eq_iff_eq_mul.mp this).symm⟩
    rwa [this, Subgroup.mem_bot] at hm
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : IsCyclic A := isCyclic_of_prime_card hcard
  let f : H →* MulAut A := (MulAut.conjNormal (H := A)).comp H.subtype
  have hf : Function.Injective f := by
    rw [injective_iff_map_eq_one]
    intro h hh
    refine Subtype.ext (faith h h.2 fun n hn => ?_)
    have := congrArg (fun φ : MulAut A => ((φ ⟨n, hn⟩ : A) : G)) hh
    simpa [f] using this
  let e : MulAut A ≃* (ZMod (Nat.card A))ˣ := IsCyclic.mulAutMulEquiv A
  haveI : Fact (Nat.card A).Prime := ⟨hcard ▸ hp⟩
  have hi2 : Function.Injective (e.toMonoidHom.comp f) := e.injective.comp hf
  refine ⟨⟨A, hA, hcard, hcompl, faith⟩, isCyclic_of_injective _ hi2, ?_⟩
  have := Subgroup.card_dvd_of_injective _ hi2
  rwa [Nat.card_eq_fintype_card (α := (ZMod (Nat.card A))ˣ), ZMod.card_units, hcard] at this

theorem backward {p : ℕ} (hp : p.Prime) (d : ℕ) (hd : d ∣ p - 1) :
    ∃ (G : Type) (_ : Group G) (_ : Finite G) (H : Subgroup G),
      Group.IsSolvable G ∧ CoreFreeOfIndex H p ∧ Nat.card H = d := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hu : Nat.card (ZMod p)ˣ = p - 1 := by rw [Nat.card_eq_fintype_card, ZMod.card_units]
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
  rw [hu] at hg
  obtain ⟨k, hk⟩ := hd
  have hk0 : k ≠ 0 := by rintro rfl; have := hp.one_lt; omega
  let U : Subgroup (ZMod p)ˣ := Subgroup.zpowers (g ^ k)
  have hU : Nat.card U = d := by
    rw [Nat.card_zpowers, orderOf_pow_of_dvd hk0 (hg ▸ Dvd.intro_left _ hk.symm), hg, hk,
      Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hk0)]
  let φ : U →* MulAut (Multiplicative (ZMod p)) :=
    ((MulAutMultiplicative (ZMod p)).symm.toMonoidHom.comp
      (DistribMulAction.toAddAut (ZMod p)ˣ (ZMod p))).comp U.subtype
  have hφ : ∀ (u : U) (x : ZMod p), φ u (Multiplicative.ofAdd x) =
      Multiplicative.ofAdd (((u : (ZMod p)ˣ) : ZMod p) * x) := fun u x => rfl
  haveI : Finite (Multiplicative (ZMod p) ⋊[φ] U) :=
    Finite.of_equiv _ SemidirectProduct.equivProd.symm
  have hcH : Nat.card (SemidirectProduct.inr : U →* Multiplicative (ZMod p) ⋊[φ] U).range = d := by
    rw [← hU]
    exact (Nat.card_congr (MonoidHom.ofInjective SemidirectProduct.inr_injective).toEquiv).symm
  have hd0 : 0 < d := hU ▸ Nat.card_pos
  refine ⟨Multiplicative (ZMod p) ⋊[φ] U, inferInstance, inferInstance,
    (SemidirectProduct.inr : U →* _).range, ?_, ⟨?_, ?_⟩, hcH⟩
  · exact Group.isSolvable_of_ker_le_range (SemidirectProduct.inl : _ →* Multiplicative (ZMod p) ⋊[φ] U)
      SemidirectProduct.rightHom SemidirectProduct.range_inl_eq_ker_rightHom.ge
  · have h := Subgroup.card_mul_index (SemidirectProduct.inr : U →* Multiplicative (ZMod p) ⋊[φ] U).range
    rw [hcH, Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod, hU, mul_comm] at h
    have h3 := Nat.eq_of_mul_eq_mul_right hd0 h
    rw [h3]; simp
  · rw [eq_bot_iff]
    intro x hx
    have h1 := Subgroup.normalCore_le _ hx
    obtain ⟨u, rfl⟩ := h1
    have h2 := Subgroup.normalCore_le _ ((Subgroup.normalCore_normal _).conj_mem _ hx
      (SemidirectProduct.inl (Multiplicative.ofAdd (1 : ZMod p))))
    obtain ⟨v, hv⟩ := h2
    have hl := congrArg SemidirectProduct.left hv
    simp only [SemidirectProduct.left_inr, SemidirectProduct.mul_left, SemidirectProduct.left_inl,
      SemidirectProduct.right_inl, map_one, MulAut.one_apply, mul_one, SemidirectProduct.mul_right,
      SemidirectProduct.right_inr, one_mul, SemidirectProduct.inv_left, inv_one,
      SemidirectProduct.right_inl] at hl
    rw [← ofAdd_neg, hφ, ← ofAdd_add] at hl
    have hl2 : (0 : ZMod p) = 1 + ((u : (ZMod p)ˣ) : ZMod p) * (-1) := hl
    have hu1 : ((u : (ZMod p)ˣ) : ZMod p) = 1 := by linear_combination hl2
    have : u = 1 := Subtype.ext (Units.ext (by simpa using hu1))
    rw [this, map_one]; exact Subgroup.one_mem _

end PrimeIdx

theorem OMA.solution : type_of% @OMA.S_mo_384298_c2.main := by
  intro p hp
  exact ⟨fun G _ _ H hs h => PrimeIdx.forward hp G H hs h.1 h.2, fun d hd => PrimeIdx.backward hp d hd⟩

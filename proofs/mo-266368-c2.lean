import OMAStatements.S_mo_266368_c2
import Mathlib

namespace W12f
open OMA.S_mo_266368_c2

lemma exists_max {G : Type} [Group G] [Finite G] (x : G) : ∃ H ∈ maxCyclic G, x ∈ H := by
  obtain ⟨H, hle, hH⟩ := Finite.exists_le_maximal (p := fun K : Subgroup G => IsCyclic K)
    (a := Subgroup.zpowers x) inferInstance
  exact ⟨H, hH, hle (Subgroup.mem_zpowers x)⟩

lemma mem_conjClass {G : Type} [Group G] (H : Subgroup G) : H ∈ conjClass H := by
  refine ⟨1, ?_⟩
  ext x; simp

lemma image_conjClass {G H : Type} [Group G] [Group H] {f : G →* H} (hf : Function.Surjective f) (K : Subgroup G) :
    (Subgroup.map f) '' conjClass K = conjClass (K.map f) := by
  have key : ∀ g : G, (K.map (MulAut.conj g).toMonoidHom).map f = (K.map f).map (MulAut.conj (f g)).toMonoidHom := by
    intro g
    rw [Subgroup.map_map, Subgroup.map_map]
    congr 1
    ext x; simp
  ext L
  constructor
  · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
    exact ⟨f g, (key g).symm⟩
  · rintro ⟨h, rfl⟩
    obtain ⟨g, rfl⟩ := hf h
    exact ⟨_, ⟨g, rfl⟩, key g⟩

lemma mono {G H : Type} [Group G] [Group H] [Finite G] (f : G →* H) (hf : Function.Surjective f) :
    gammaC H ≤ gammaC G := by
  have hsub : conjClass '' maxCyclic H ⊆ (fun S => (Subgroup.map f) '' S) '' (conjClass '' maxCyclic G) := by
    rintro _ ⟨K, hK, rfl⟩
    obtain ⟨hKc, hKm⟩ := hK
    obtain ⟨y, hy⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq_top K).1 hKc
    obtain ⟨x, rfl⟩ := hf y
    obtain ⟨L, hL, hxL⟩ := exists_max x
    have hLc : IsCyclic L := hL.1
    have hle : K ≤ L.map f := by
      rw [← hy, Subgroup.zpowers_le]; exact Subgroup.mem_map_of_mem f hxL
    have hcyc : IsCyclic (L.map f) := isCyclic_of_surjective _ (f.subgroupMap_surjective L)
    have heq : L.map f = K := le_antisymm (hKm hcyc hle) hle
    exact ⟨conjClass L, ⟨L, hL, rfl⟩, by simp only; rw [image_conjClass hf, heq]⟩
  exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_image_le (Set.toFinite _))

lemma lower {p : ℕ} {G : Type} [Group G] [Finite G] (hp : p.Prime) (hG : IsPGroup p G) (hnc : ¬ IsCyclic G) :
    p + 1 ≤ gammaC G := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have := Fintype.ofFinite G
  have hnil : Group.IsNilpotent G := hG.isNilpotent
  have hM : ∀ S ∈ conjClass '' maxCyclic G, ∃ M : Subgroup G, M ≠ ⊤ ∧ ∀ K ∈ S, K ≤ M := by
    rintro _ ⟨H, hH, rfl⟩
    have hHt : H ≠ ⊤ := by
      rintro rfl
      have h1 : IsCyclic (⊤ : Subgroup G) := hH.1
      exact hnc (isCyclic_of_surjective (Subgroup.topEquiv : (⊤ : Subgroup G) ≃* G) Subgroup.topEquiv.surjective)
    obtain ⟨M, hMc, hHM⟩ := (eq_top_or_exists_le_coatom H).resolve_left hHt
    have hMn : M.Normal := Subgroup.NormalizerCondition.normal_of_coatom M Group.normalizerCondition_of_isNilpotent hMc
    refine ⟨M, hMc.1, ?_⟩
    rintro _ ⟨g, rfl⟩ _ ⟨x, hx, rfl⟩
    exact hMn.conj_mem x (hHM hx) g
  choose! M hMt hMle using hM
  have hcard : ∀ S ∈ conjClass '' maxCyclic G, p * Nat.card (M S) ≤ Nat.card G := by
    intro S hS
    obtain ⟨k, hk⟩ := hG.index (M S)
    have hk0 : k ≠ 0 := by
      rintro rfl; exact hMt S hS (Subgroup.index_eq_one.1 (by simpa using hk))
    rw [← (M S).index_mul_card, hk]
    exact Nat.mul_le_mul_right _ (Nat.le_self_pow hk0 p)
  set T : Finset (Set (Subgroup G)) := (Set.toFinite (conjClass '' maxCyclic G)).toFinset with hT
  have hTm : ∀ S, S ∈ T ↔ S ∈ conjClass '' maxCyclic G := fun S => by simp [hT]
  have hTc : gammaC G = T.card := Set.ncard_eq_toFinset_card _ _
  rw [hTc]
  by_contra hlt
  have hlt : T.card ≤ p := by omega
  have hcov : (Finset.univ : Finset G).erase 1 ⊆
      T.biUnion fun S => (Finset.univ.filter fun x => x ∈ M S).erase 1 := by
    intro x hx
    obtain ⟨H, hH, hxH⟩ := exists_max x
    have hS : conjClass H ∈ conjClass '' maxCyclic G := ⟨H, hH, rfl⟩
    simp only [Finset.mem_biUnion, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨_, (hTm _).2 hS, (Finset.mem_erase.1 hx).1, hMle _ hS H (mem_conjClass H) hxH⟩
  have h1 := (Finset.card_le_card hcov).trans Finset.card_biUnion_le
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ← Nat.card_eq_fintype_card] at h1
  have h2 : ∀ S ∈ T, ((Finset.univ.filter fun x => x ∈ M S).erase 1).card * p + p ≤ Nat.card G := by
    intro S hS
    have h3 := hcard S ((hTm S).1 hS)
    have h4 : (Finset.univ.filter fun x => x ∈ M S).card = Nat.card (M S) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have h5 : 0 < Nat.card (M S) := Nat.card_pos
    rw [Finset.card_erase_of_mem (by simp [(M S).one_mem]), h4, ← Nat.succ_mul]
    rw [show (Nat.card (M S) - 1).succ = Nat.card (M S) by omega, mul_comm]; exact h3
  have hpos : 0 < Nat.card G := Nat.card_pos
  have h6 : (∑ S ∈ T, ((Finset.univ.filter fun x => x ∈ M S).erase 1).card) * p ≤ T.card * (Nat.card G - p) := by
    rw [Finset.sum_mul]
    exact (Finset.sum_le_card_nsmul T _ (Nat.card G - p) fun S hS => by have := h2 S hS; omega)
  have h7 : (Nat.card G - 1) * p ≤ (Nat.card G - p) * p :=
    ((Nat.mul_le_mul_right p h1).trans h6).trans (by rw [mul_comm]; exact Nat.mul_le_mul_left _ hlt)
  have h8 := Nat.le_of_mul_le_mul_right h7 hp.pos
  have h9 := hp.two_le
  by_cases hT0 : T.card = 0
  · rw [Finset.card_eq_zero] at hT0
    obtain ⟨H, hH, -⟩ := exists_max (1 : G)
    have := (hTm _).2 ⟨H, hH, rfl⟩
    simp [hT0] at this
  · obtain ⟨S, hS⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hT0)
    have := h2 S hS
    omega

lemma upper {p : ℕ} (hp : p.Prime) : gammaC (Multiplicative (ZMod p × ZMod p)) ≤ p + 1 := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let g : Option (ZMod p) → Subgroup (Multiplicative (ZMod p × ZMod p)) := fun o =>
    match o with
    | none => Subgroup.zpowers (Multiplicative.ofAdd ((0 : ZMod p), (1 : ZMod p)))
    | some c => Subgroup.zpowers (Multiplicative.ofAdd ((1 : ZMod p), c))
  have hsub : conjClass '' maxCyclic (Multiplicative (ZMod p × ZMod p)) ⊆ Set.range fun o => conjClass (g o) := by
    rintro _ ⟨K, ⟨hKc, hKm⟩, rfl⟩
    obtain ⟨y, hy⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq_top K).1 hKc
    have : ∃ o, K ≤ g o := by
      obtain ⟨⟨a, b⟩, rfl⟩ := Multiplicative.ofAdd.surjective y
      by_cases ha : a = 0
      · refine ⟨none, ?_⟩
        rw [← hy, Subgroup.zpowers_le, Subgroup.mem_zpowers_iff]
        refine ⟨(b.val : ℤ), ?_⟩
        rw [← ofAdd_zsmul]
        congr 1
        ext <;> simp [ha]
      · refine ⟨some (b / a), ?_⟩
        rw [← hy, Subgroup.zpowers_le, Subgroup.mem_zpowers_iff]
        refine ⟨(a.val : ℤ), ?_⟩
        rw [← ofAdd_zsmul]
        congr 1
        ext
        · simp
        · simp; field_simp
    obtain ⟨o, ho⟩ := this
    have hgc : IsCyclic (g o) := by cases o <;> exact Subgroup.isCyclic_zpowers _
    exact ⟨o, by simp only; rw [le_antisymm (hKm hgc ho) ho]⟩
  refine (Set.ncard_le_ncard hsub (Set.toFinite _)).trans ?_
  rw [← Set.image_univ]
  refine (Set.ncard_image_le (Set.toFinite _)).trans ?_
  rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_option, ZMod.card]

lemma not_cyc {p : ℕ} (hp : p.Prime) : ¬ IsCyclic (Multiplicative (ZMod p × ZMod p)) := by
  have : Fact p.Prime := ⟨hp⟩
  intro h
  have h1 := IsCyclic.exponent_eq_card (α := Multiplicative (ZMod p × ZMod p))
  have h2 : Monoid.exponent (Multiplicative (ZMod p × ZMod p)) ∣ p := by
    apply Monoid.exponent_dvd_of_forall_pow_eq_one
    intro x
    change Multiplicative.ofAdd (p • (Multiplicative.toAdd x)) = 1
    rw [ofAdd_eq_one]; ext <;> simp
  rw [h1, Nat.card_eq_fintype_card, Fintype.card_multiplicative, Fintype.card_prod, ZMod.card] at h2
  have := Nat.le_of_dvd hp.pos h2
  nlinarith [hp.two_le]

end W12f

open OMA.S_mo_266368_c2 W12f in
theorem OMA.solution : type_of% @OMA.S_mo_266368_c2.main := by
  refine ⟨fun G H _ _ _ f hf => mono f hf, fun p G _ _ hp hG hnc => lower hp hG hnc, fun p hp => ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  refine le_antisymm (upper hp) (lower hp ?_ (not_cyc hp))
  apply IsPGroup.of_card (n := 2)
  rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, Fintype.card_prod, ZMod.card, pow_two]

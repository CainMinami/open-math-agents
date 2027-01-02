import OMAStatements.S_mo_444294_c2
import Mathlib

namespace X5_444294
open OMA.S_mo_444294_c2 Pointwise

lemma part1 (G : Type) [Group G] (x y : NPair G) (h : rel x y) :
    ∃ (K : Subgroup (Inner y)) (f : K →* Inner x), Function.Surjective f := by
  let D : Subgroup G := x.H ⊓ y.H
  let α : D →* Inner y := (QuotientGroup.mk' _).comp (Subgroup.inclusion (inf_le_right : D ≤ y.H))
  let β : D →* Inner x := (QuotientGroup.mk' _).comp (Subgroup.inclusion (inf_le_left : D ≤ x.H))
  have hβ : Function.Surjective β := by
    intro q
    obtain ⟨⟨g, hg⟩, rfl⟩ := QuotientGroup.mk'_surjective _ q
    obtain ⟨n, hn, k, hk, e⟩ := h.2 g hg
    have hkx : k ∈ x.H := by
      have : k = n⁻¹ * g := by rw [e]; group
      rw [this]; exact x.H.mul_mem (x.H.inv_mem (x.le hn)) hg
    have hN : ((⟨k, hkx⟩ : x.H)⁻¹ * ⟨n, x.le hn⟩ * ⟨k, hkx⟩) ∈ x.N.subgroupOf x.H := by
      have := x.normal.conj_mem ⟨n, x.le hn⟩ (by simpa [Subgroup.mem_subgroupOf] using hn) (⟨k, hkx⟩ : x.H)⁻¹
      simpa using this
    refine ⟨⟨k, hkx, hk⟩, ?_⟩
    change (QuotientGroup.mk (⟨k, hkx⟩ : x.H) : Inner x) = QuotientGroup.mk (⟨g, hg⟩ : x.H)
    rw [QuotientGroup.eq]
    convert hN using 1
    apply Subtype.ext
    simp [e, mul_assoc]
  have hker : α.rangeRestrict.ker ≤ β.ker := by
    intro d hd
    rw [MonoidHom.ker_rangeRestrict, MonoidHom.mem_ker] at hd
    rw [MonoidHom.mem_ker]
    have h1 : (QuotientGroup.mk (⟨d.1, d.2.2⟩ : y.H) : Inner y) = 1 := hd
    rw [QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf] at h1
    change (QuotientGroup.mk (⟨d.1, d.2.1⟩ : x.H) : Inner x) = 1
    rw [QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
    exact h.1 h1
  have hs := α.rangeRestrict_surjective
  refine ⟨α.range, α.rangeRestrict.liftOfSurjective hs ⟨β, hker⟩, ?_⟩
  intro q
  obtain ⟨d, rfl⟩ := hβ q
  exact ⟨α.rangeRestrict d, MonoidHom.liftOfRightInverse_comp_apply _ _ _ ⟨β, hker⟩ d⟩

lemma part2 : ∃ x y : NPair (Multiplicative ℤ), rel x y ∧
    ¬ ∃ f : Inner x →* Inner y, Function.Injective f := by
  let N : Subgroup (Multiplicative ℤ) := Subgroup.zpowers (Multiplicative.ofAdd 2)
  let x : NPair (Multiplicative ℤ) := ⟨⊤, N, le_top, inferInstance⟩
  let y : NPair (Multiplicative ℤ) := ⟨⊤, ⊥, le_top, inferInstance⟩
  refine ⟨x, y, ⟨bot_le, fun h _ => ⟨1, N.one_mem, h, trivial, by simp⟩⟩, ?_⟩
  rintro ⟨f, hf⟩
  let u : x.H := ⟨Multiplicative.ofAdd 1, trivial⟩
  have hu2 : (QuotientGroup.mk u : Inner x) ^ 2 = 1 := by
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
    exact Subgroup.mem_zpowers_iff.2 ⟨1, rfl⟩
  have h2 : (f (QuotientGroup.mk u)) ^ 2 = 1 := by rw [← map_pow, hu2, map_one]
  have h1 : f (QuotientGroup.mk u) = 1 := by
    obtain ⟨z, hz⟩ := QuotientGroup.mk_surjective (f (QuotientGroup.mk u))
    rw [← hz] at h2 ⊢
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf] at h2
    rw [QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
    have h3 : (z.1) ^ 2 = 1 := Subgroup.mem_bot.1 h2
    have h4 : (2 : ℕ) • Multiplicative.toAdd z.1 = 0 := by
      have := congrArg Multiplicative.toAdd h3
      simpa using this
    have h5 : Multiplicative.toAdd z.1 = 0 := by
      simpa using h4
    exact Subgroup.mem_bot.2 (Multiplicative.toAdd.injective h5)
  have h0 : (QuotientGroup.mk u : Inner x) = 1 := hf (by rw [h1, map_one])
  rw [QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf] at h0
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 h0
  have : k * 2 = 1 := by
    have := congrArg Multiplicative.toAdd hk
    simpa [u] using this
  omega

variable {S : Type}

lemma mem_st {A : Set S} {σ : Equiv.Perm S} :
    σ ∈ MulAction.stabilizer (Equiv.Perm S) A ↔ ∀ s, σ s ∈ A ↔ s ∈ A := by
  rw [MulAction.mem_stabilizer_set]; rfl

lemma mem_fx {A : Set S} {σ : Equiv.Perm S} :
    σ ∈ fixingSubgroup (Equiv.Perm S) A ↔ ∀ s ∈ A, σ s = s := by
  rw [mem_fixingSubgroup_iff]; rfl

lemma part3 (A : Set S) : ∃ x, IsPairOf A x := by
  refine ⟨⟨MulAction.stabilizer (Equiv.Perm S) A, fixingSubgroup (Equiv.Perm S) A, ?_, ?_⟩, rfl, rfl⟩
  · intro σ h
    rw [mem_fx] at h
    rw [mem_st]
    intro s
    constructor
    · intro hs
      have := h _ hs
      rwa [σ.injective this] at hs
    · intro hs; rwa [h s hs]
  · constructor
    rintro ⟨n, hn'⟩ hn ⟨g, hg⟩
    rw [Subgroup.mem_subgroupOf] at hn ⊢
    have hn := mem_fx.1 hn
    refine mem_fx.2 fun s hs => ?_
    have hgi := mem_st.1 ((MulAction.stabilizer (Equiv.Perm S) A).inv_mem hg)
    change g (n (g⁻¹ s)) = s
    rw [hn _ ((hgi s).2 hs)]
    simp

lemma part4 (A B : Set S) (x y : NPair (Equiv.Perm S)) (hx : IsPairOf A x) (hy : IsPairOf B y) :
    rel x y ↔ A ⊆ B ∨ ∃ a, A = {a} ∧ B = {a}ᶜ := by
  classical
  unfold rel
  rw [hx.1, hx.2, hy.1, hy.2]
  constructor
  · rintro ⟨h1, h2⟩
    by_contra hc
    push Not at hc
    obtain ⟨hAB, hc⟩ := hc
    obtain ⟨a, ha, hb⟩ := Set.not_subset.1 hAB
    have hB : B = {a}ᶜ := by
      ext c
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      refine ⟨fun hcB e => hb (e ▸ hcB), fun hca => ?_⟩
      by_contra hcB
      have h3 : Equiv.swap a c ∈ fixingSubgroup (Equiv.Perm S) B := mem_fx.2 fun s hs =>
        Equiv.swap_apply_of_ne_of_ne (fun e => hb (e ▸ hs)) (fun e => hcB (e ▸ hs))
      have h4 := mem_fx.1 (h1 h3) a ha
      rw [Equiv.swap_apply_left] at h4
      exact hca h4
    have hA : A ≠ {a} := fun e => hc a e hB
    obtain ⟨c, hcA, hca⟩ : ∃ c ∈ A, c ≠ a := by
      by_contra hn
      push Not at hn
      exact hA (Set.eq_singleton_iff_unique_mem.2 ⟨ha, hn⟩)
    have h5 : Equiv.swap a c ∈ MulAction.stabilizer (Equiv.Perm S) A := mem_st.2 fun s => by
      by_cases e1 : s = a
      · subst e1; simp [ha, hcA]
      by_cases e2 : s = c
      · subst e2; simp [ha, hcA]
      rw [Equiv.swap_apply_of_ne_of_ne e1 e2]
    obtain ⟨n, hn, k, hk, e⟩ := h2 _ h5
    have h6 : k a = a := by
      have := (mem_st.1 hk a).not.2 hb
      rw [hB] at this
      simpa using this
    have h7 : Equiv.swap a c a = n (k a) := by rw [e]; rfl
    rw [h6, mem_fx.1 hn a ha, Equiv.swap_apply_left] at h7
    exact hca h7
  · rintro (hAB | ⟨a, rfl, rfl⟩)
    · refine ⟨fun σ hσ => mem_fx.2 fun s hs => mem_fx.1 hσ s (hAB hs), fun h hh => ?_⟩
      have hh' := mem_st.1 hh
      let k : Equiv.Perm S := Equiv.Perm.ofSubtype (h.subtypePerm (p := (· ∈ A)) hh')
      have k1 : ∀ s ∈ A, k s = h s := fun s hs => by
        simp only [k]
        rw [Equiv.Perm.ofSubtype_apply_of_mem _ hs]; rfl
      have k2 : ∀ s ∉ A, k s = s := fun s hs => Equiv.Perm.ofSubtype_apply_of_not_mem _ hs
      refine ⟨h * k⁻¹, mem_fx.2 fun s hs => ?_, k, mem_st.2 fun s => ?_, by group⟩
      · have h8 : h⁻¹ s ∈ A := by
          have := hh' (h⁻¹ s)
          rw [← this]; simpa using hs
        have h9 : k (h⁻¹ s) = s := by rw [k1 _ h8]; simp
        have h10 : k⁻¹ s = h⁻¹ s := by rw [Equiv.Perm.inv_eq_iff_eq]; exact h9.symm
        change h (k⁻¹ s) = s
        rw [h10]; simp
      · by_cases hs : s ∈ A
        · rw [k1 s hs]
          exact ⟨fun _ => hAB hs, fun _ => hAB ((hh' s).2 hs)⟩
        · rw [k2 s hs]
    · refine ⟨fun σ hσ => mem_fx.2 fun s hs => ?_, fun h hh => ⟨1, Subgroup.one_mem _, h, ?_, by simp⟩⟩
      · have hσ := mem_fx.1 hσ
        rw [Set.mem_singleton_iff] at hs
        subst hs
        by_contra hne
        exact hne (σ.injective (hσ (σ s) hne))
      · exact mem_st.2 fun s => (mem_st.1 hh s).not

end X5_444294

theorem OMA.solution : type_of% @OMA.S_mo_444294_c2.main :=
  ⟨X5_444294.part1, X5_444294.part2, fun _ => X5_444294.part3, fun _ => X5_444294.part4⟩

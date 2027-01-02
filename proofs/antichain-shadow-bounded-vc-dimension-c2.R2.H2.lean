import OMAReductions.R_antichain_shadow_bounded_vc_dimension_c2_R2

/-!
The lemmas of namespace ZShadow below are copied without change from
reductions/antichain-shadow-bounded-vc-dimension-c2.R1.lean (up to its theorem two_all):
mathematics and Lean formalization by Astra (OpenAI Codex), with computing resources from
@JohnnyHBomb; original problem proposed by @rpinho. A step proof may import only its own
reduction, which is why they are repeated here. The only new part is what follows the namespace
ZShadow: an extremal family is uniform and has its union inside Q, so it cannot satisfy the
hypotheses of this step.
-/

namespace OMA.R2Steps
open OMA.S_antichain_shadow_bounded_vc_dimension_c2
open Finset

namespace ZShadow


/-! Basic shadow identities and small VC bounds -/

theorem mem_sh {n d : ℕ} {𝒜 : Finset (Finset (Fin n))} {s : Finset (Fin n)} :
    s ∈ shadow n d 𝒜 ↔ s.card = d ∧ ∃ u ∈ 𝒜, s ⊆ u := by
  unfold OMA.S_antichain_shadow_bounded_vc_dimension_c2.shadow
  simp only [mem_biUnion, mem_powersetCard]
  grind

theorem sh_anti {n d : ℕ} (𝒜 : Finset (Finset (Fin n))) :
    IsAntichain (· ⊆ ·) (shadow n d 𝒜 : Set (Finset (Fin n))) := by
  intro s hs t ht hne hst
  exact hne (eq_of_subset_of_card_le hst (by
    rw [(mem_sh.mp ht).1,(mem_sh.mp hs).1]))

theorem support_iff {n : ℕ} {𝒜 : Finset (Finset (Fin n))} {x : Fin n} :
    x ∈ 𝒜.biUnion id ↔ ∃ u ∈ 𝒜, x ∈ u := mem_biUnion

theorem sub_support {n : ℕ} {𝒜 : Finset (Finset (Fin n))} {x : Finset (Fin n)}
    (h : x ∈ 𝒜) : x ⊆ 𝒜.biUnion id := fun _ hx => support_iff.mpr ⟨_,h,hx⟩

theorem full_layer_shadow {n d r : ℕ} (Q : Finset (Fin n)) (h : d ≤ r) (hr : r ≤ Q.card) :
    shadow n d (Q.powersetCard r) = Q.powersetCard d := by
  ext s
  rw [mem_sh,mem_powersetCard]
  constructor
  · rintro ⟨hs,t,ht,hst⟩
    exact ⟨hst.trans (mem_powersetCard.mp ht).1,hs⟩
  · rintro ⟨hst,hs⟩
    obtain ⟨u,hsu,hu,he⟩ := exists_subsuperset_card_eq hst (hs ▸ h) hr
    exact ⟨hs,u,mem_powersetCard.mpr ⟨hu,he⟩,hsu⟩

theorem equal_of_layer {n d : ℕ} {𝒜 : Finset (Finset (Fin n))}
    (h : ∃ (Q : Finset (Fin n)) (r : ℕ), 𝒜 = Q.powersetCard r ∧ d < r ∧ Q.card = r + d) : 𝒜.card = (shadow n d 𝒜).card := by
  obtain ⟨Q,r,rfl,hr,hQ⟩ := h
  rw [full_layer_shadow Q hr.le (by omega), card_powersetCard,card_powersetCard,hQ]
  simpa only [Nat.add_sub_cancel] using Nat.choose_symm (show d ≤ r+d by omega)

theorem sh_one_image {n : ℕ} (𝒜 : Finset (Finset (Fin n))) :
    shadow n 1 𝒜 = (𝒜.biUnion id).image fun x => {x} := by
  ext s
  rw [mem_sh,card_eq_one,mem_image]
  constructor
  · rintro ⟨⟨x,rfl⟩,u,hu,hs⟩
    exact ⟨x,support_iff.mpr ⟨u,hu,singleton_subset_iff.mp hs⟩, rfl⟩
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨u,hu,h⟩ := support_iff.mp hx
    exact ⟨⟨x,rfl⟩,u,hu,singleton_subset_iff.mpr h⟩

theorem one_card {n : ℕ} (𝒜 : Finset (Finset (Fin n))) : (shadow n 1 𝒜).card = (𝒜.biUnion id).card := by
  rw [sh_one_image]
  exact card_image_of_injective _ (fun x y h => singleton_injective h)

theorem one_vc_bound {n : ℕ} {𝒜 : Finset (Finset (Fin n))} (h : 𝒜.vcDim ≤ 1) :
    𝒜.card ≤ (𝒜.biUnion id).card + 1 := by
  rw [← one_card]
  apply (card_le_card_shatterer 𝒜).trans
  apply le_trans _ (card_insert_le ∅ (shadow n 1 𝒜))
  apply card_le_card
  intro s hs
  have hh := mem_shatterer.mp hs
  have hc := hh.card_le_vcDim.trans h
  by_cases h0 : s = ∅
  · exact mem_insert.mpr (Or.inl h0)
  · exact mem_insert.mpr (Or.inr (mem_sh.mpr
      ⟨by have := card_pos.mpr (nonempty_iff_ne_empty.mpr h0); omega,hh.exists_superset⟩))

theorem vc_mono' {n d : ℕ} {𝒜 : Finset (Finset (Fin n))}
    (h : ∀ s, 𝒜.Shatters s → s.card ≤ d) : 𝒜.vcDim ≤ d :=
  Finset.sup_le (fun _ hs => h _ (mem_shatterer.mp hs))

theorem vc_zero_card {n : ℕ} {𝒜 : Finset (Finset (Fin n))} (h : 𝒜.vcDim ≤ 0) : 𝒜.card ≤ 1 := by
  apply (card_le_card_shatterer 𝒜).trans
  apply card_le_one.mpr
  have hh : ∀ s ∈ 𝒜.shatterer, s = ∅ := fun s hs =>
    card_eq_zero.mp (Nat.eq_zero_of_le_zero ((mem_shatterer.mp hs).card_le_vcDim.trans h))
  exact fun s hs t ht => (hh s hs).trans (hh t ht).symm

/-! Traces and repeated rows -/

theorem mem_peeled {n : ℕ} {𝒜 : Finset (Finset (Fin n))} {a : Fin n} {t : Finset (Fin n)} :
    t ∈ (𝒜.image (fun u => u.erase a)) ↔ a ∉ t ∧ (t ∈ 𝒜 ∨ insert a t ∈ 𝒜) := by
  rw [mem_image]
  constructor
  · rintro ⟨u,hu,rfl⟩
    refine ⟨notMem_erase _ _,?_⟩
    by_cases h : a ∈ u
    · right
      rwa [insert_erase h]
    · left
      rwa [erase_eq_of_notMem h]
  · rintro ⟨ha,h|h⟩
    · exact ⟨t,h,erase_eq_of_notMem ha⟩
    · exact ⟨insert a t,h,erase_insert ha⟩

theorem peeled_vc {n : ℕ} (𝒜 : Finset (Finset (Fin n))) (a : Fin n) :
    (𝒜.image (fun u => u.erase a)).vcDim ≤ 𝒜.vcDim := by
  apply vc_mono'
  intro s hs
  obtain ⟨u,hu,hsub⟩ := hs.exists_superset
  have ha : a ∉ s := fun h => (mem_peeled.mp hu).1 (hsub h)
  apply Shatters.card_le_vcDim
  intro t ht
  obtain ⟨v,hv,hvt⟩ := hs ht
  rcases (mem_peeled.mp hv).2 with h|h
  · exact ⟨v,h,hvt⟩
  · refine ⟨insert a v,h,?_⟩
    rw [← hvt]
    ext x
    simp only [mem_inter,mem_insert]
    grind

theorem get_dups {n : ℕ} (𝒜 : Finset (Finset (Fin n))) (a : Fin n) :
    ∃ D : Finset (Finset (Fin n)), ∀ t, t ∈ D ↔ a ∉ t ∧ t ∈ 𝒜 ∧ insert a t ∈ 𝒜 :=
  ⟨𝒜.filter (fun t => a ∉ t ∧ insert a t ∈ 𝒜),fun t => by rw [mem_filter]; tauto⟩

theorem duplicates_vc {n d : ℕ} {𝒜 D : Finset (Finset (Fin n))} {a : Fin n}
    (hD : ∀ t, t ∈ D ↔ a ∉ t ∧ t ∈ 𝒜 ∧ insert a t ∈ 𝒜) (h : 𝒜.vcDim ≤ d+1) : D.vcDim ≤ d := by
  apply vc_mono'
  intro s hs
  obtain ⟨u,hu,hsub⟩ := hs.exists_superset
  have ha : a ∉ s := fun h => ((hD _).mp hu).1 (hsub h)
  have hh : 𝒜.Shatters (insert a s) := by
    intro t ht
    have ht' : t.erase a ⊆ s := subset_insert_iff.mp ht
    obtain ⟨v,hv,hv'⟩ := hs ht'
    obtain ⟨hn,hm,hi⟩ := (hD _).mp hv
    by_cases hat : a ∈ t
    · refine ⟨insert a v,hi,?_⟩
      rw [← insert_inter_distrib, hv', insert_erase hat]
    · refine ⟨v,hm,?_⟩
      rw [erase_eq_of_notMem hat] at hv'
      rw [← hv']
      ext x
      simp only [mem_inter,mem_insert]
      grind
  have ht := hh.card_le_vcDim.trans h
  rwa [card_insert_of_notMem ha,Nat.add_le_add_iff_right] at ht

theorem duplicates_count {n : ℕ} {𝒜 D : Finset (Finset (Fin n))} {a : Fin n}
    (hD : ∀ t, t ∈ D ↔ a ∉ t ∧ t ∈ 𝒜 ∧ insert a t ∈ 𝒜) : 𝒜.card = (𝒜.image (fun u => u.erase a)).card + D.card := by
  let X := 𝒜.filter (fun s => a ∉ s)
  let Y := 𝒜.filter (fun s => a ∈ s)
  let Z := (Y.image (fun u => u.erase a))
  have hx : ∀ s, s ∈ X ↔ s ∈ 𝒜 ∧ a ∉ s := fun _ => mem_filter
  have hz : ∀ s, s ∈ Z ↔ a ∉ s ∧ insert a s ∈ 𝒜 := by
    intro s
    change s ∈ (Y.image (fun u => u.erase a)) ↔ _
    rw [mem_peeled]
    simp only [Y,mem_filter,mem_insert_self,and_true]
    tauto
  have he : (𝒜.image (fun u => u.erase a)) = X ∪ Z := by
    ext s
    rw [mem_peeled,mem_union,hx,hz]
    tauto
  have hd : D = X ∩ Z := by
    ext s
    rw [hD,mem_inter,hx,hz]
    tauto
  have hi : Z.card = Y.card := by
    apply card_image_iff.mpr
    intro s hs t ht hst
    exact (insert_erase (mem_filter.mp hs).2).symm.trans
      ((congrArg (insert a) hst).trans (insert_erase (mem_filter.mp ht).2))
  have hxy : Y.card + X.card = 𝒜.card := card_filter_add_card_filter_not _
  rw [he,hd,card_union_add_card_inter,hi,add_comm,hxy]

theorem single_erase_size {n : ℕ} {𝒜 : Finset (Finset (Fin n))}
    (ha : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset (Fin n)))) (a : Fin n) : (𝒜.image (fun u => u.erase a)).card = 𝒜.card := by
  obtain ⟨D,hD⟩ := get_dups 𝒜 a
  have he := duplicates_count hD
  have hh : D = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro t ht
    obtain ⟨hn,hm,hi⟩ := (hD _).mp ht
    exact hn ((ha.eq hm hi (subset_insert _ _)).symm ▸ mem_insert_self _ _)
  rw [hh,card_empty,add_zero] at he
  exact he.symm

theorem exchange_as_duplicates {n : ℕ} {𝒜 D : Finset (Finset (Fin n))} {a b : Fin n}
    (ha : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset (Fin n)))) (hab : a ≠ b) (hD : ∀ t, t ∈ D ↔ b ∉ t ∧ t ∈ (𝒜.image (fun u => u.erase a)) ∧ insert b t ∈ (𝒜.image (fun u => u.erase a))) :
    ∀ T, T ∈ D ↔ a ∉ T ∧ b ∉ T ∧ insert a T ∈ 𝒜 ∧ insert b T ∈ 𝒜 := by
  intro t
  rw [hD,mem_peeled,mem_peeled]
  constructor
  · rintro ⟨hb,⟨hat,h|h⟩,_,h'|h'⟩
    · have hh := ha.eq h h' (subset_insert b t)
      exact False.elim (hb (hh.symm ▸ mem_insert_self b t))
    · have hh := ha.eq h h' ((subset_insert b t).trans (subset_insert a _))
      exact False.elim (hat (hh.symm ▸ mem_insert_self a _))
    · exact ⟨hat,hb,h,h'⟩
    · have hh := ha.eq h h' (insert_subset_insert _ (subset_insert b t))
      have hb' : b ∈ insert a t := hh.symm ▸ mem_insert_of_mem (mem_insert_self b t)
      simp only [mem_insert] at hb'
      grind
  · rintro ⟨hat,hbt,h,h'⟩
    exact ⟨hbt,⟨hat,Or.inr h⟩,by simp [hab, hat],Or.inl h'⟩

theorem swap_info {n : ℕ} {𝒜 : Finset (Finset (Fin n))} {a b : Fin n}
    (ha : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset (Fin n)))) (hab : a ≠ b) :
    ∃ D : Finset (Finset (Fin n)), (∀ T, T ∈ D ↔ a ∉ T ∧ b ∉ T ∧ insert a T ∈ 𝒜 ∧ insert b T ∈ 𝒜) ∧
      𝒜.card = (𝒜.image (fun u => (u.erase a).erase b)).card + D.card ∧
      (∀ d, 𝒜.vcDim ≤ d+1 → D.vcDim ≤ d) ∧ IsAntichain (· ⊆ ·) (D : Set (Finset (Fin n))) := by
  obtain ⟨D,hD⟩ := get_dups (𝒜.image (fun u => u.erase a)) b
  have hh := exchange_as_duplicates ha hab hD
  refine ⟨D,hh,?_,fun d h => duplicates_vc hD ((peeled_vc _ _).trans h),?_⟩
  · have hc := duplicates_count hD
    rwa [single_erase_size ha, image_image] at hc
  · intro s hs t ht hne hst
    obtain ⟨has,_,hs',_⟩ := (hh _).mp hs
    obtain ⟨hat,_,ht',_⟩ := (hh _).mp ht
    have he := congrArg (fun u : Finset (Fin n) => u.erase a)
      (ha.eq hs' ht' (insert_subset_insert _ hst))
    apply hne
    simpa only [erase_insert has,erase_insert hat] using he

theorem swap_min {n k : ℕ} {𝒜 D : Finset (Finset (Fin n))} {a b : Fin n}
    (hD : ∀ T, T ∈ D ↔ a ∉ T ∧ b ∉ T ∧ insert a T ∈ 𝒜 ∧ insert b T ∈ 𝒜) (hm : ∀ u ∈ 𝒜, k+1 ≤ u.card) :
    ∀ t ∈ D, k ≤ t.card := by
  intro t ht
  obtain ⟨hh,_,hi,_⟩ := (hD _).mp ht
  have := hm _ hi
  rwa [card_insert_of_notMem hh,Nat.add_le_add_iff_right] at this

theorem swap_sh_sub {n d : ℕ} {𝒜 D K : Finset (Finset (Fin n))} {a b : Fin n}
    (hD : ∀ T, T ∈ D ↔ a ∉ T ∧ b ∉ T ∧ insert a T ∈ 𝒜 ∧ insert b T ∈ 𝒜) (hK : ∀ T, T ∈ K ↔ a ∉ T ∧ b ∉ T ∧ insert a T ∈ shadow n (d+1) 𝒜 ∧ insert b T ∈ shadow n (d+1) 𝒜) :
    shadow n d D ⊆ K := by
  intro s hs
  obtain ⟨hc,t,ht,hst⟩ := mem_sh.mp hs
  obtain ⟨ha,hb,h,h'⟩ := (hD _).mp ht
  have ha' : a ∉ s := fun h => ha (hst h)
  have hb' : b ∉ s := fun h => hb (hst h)
  exact (hK _).mpr ⟨ha',hb',mem_sh.mpr ⟨by rw [card_insert_of_notMem ha',hc],
    _,h,insert_subset_insert _ hst⟩,mem_sh.mpr ⟨by rw [card_insert_of_notMem hb',hc],
    _,h',insert_subset_insert _ hst⟩⟩

theorem has_edge {n : ℕ} {𝒜 : Finset (Finset (Fin n))} (hne : 𝒜.Nonempty)
    (hm : ∀ u ∈ 𝒜, 2 ≤ u.card) : ∃ a b, a ≠ b ∧ ∃ u ∈ 𝒜, a ∈ u ∧ b ∈ u := by
  obtain ⟨u,hu⟩ := hne
  obtain ⟨a,ha,b,hb,hne⟩ := one_lt_card.mp (hm _ hu)
  exact ⟨a,b,hne,u,hu,ha,hb⟩

theorem swap_shadow_nonempty {n d : ℕ} {𝒜 K : Finset (Finset (Fin n))} {a b : Fin n}
    (hK : ∀ T, T ∈ K ↔ a ∉ T ∧ b ∉ T ∧ insert a T ∈ shadow n (d+1) 𝒜 ∧ insert b T ∈ shadow n (d+1) 𝒜)
    (he : a ≠ b ∧ ∃ u ∈ 𝒜, a ∈ u ∧ b ∈ u) (hm : ∀ u ∈ 𝒜, d+2 ≤ u.card) : K.Nonempty := by
  obtain ⟨hab,u,hu,ha,hb⟩ := he
  have hb' : b ∈ u.erase a := mem_erase.mpr ⟨hab.symm,hb⟩
  have hc : d ≤ ((u.erase a).erase b).card := by
    rw [card_erase_of_mem hb',card_erase_of_mem ha]
    have := hm _ hu
    omega
  obtain ⟨s,_,hs,hsc⟩ := exists_subsuperset_card_eq (empty_subset _) (by simp) hc
  have has : a ∉ s := fun h => notMem_erase _ _ (mem_erase.mp (hs h)).2
  have hbs : b ∉ s := fun h => notMem_erase _ _ (hs h)
  have hsu := hs.trans ((erase_subset _ _).trans (erase_subset _ _))
  exact ⟨s,(hK _).mpr ⟨has,hbs,mem_sh.mpr ⟨by rw [card_insert_of_notMem has,hsc],
    _,hu,insert_subset ha hsu⟩,mem_sh.mpr ⟨by rw [card_insert_of_notMem hbs,hsc],
    _,hu,insert_subset hb hsu⟩⟩⟩

/-! Dimension one by exchanges -/

theorem pair_vc {n : ℕ} (𝒜 : Finset (Finset (Fin n))) (a b : Fin n) :
    (𝒜.image (fun u => (u.erase a).erase b)).vcDim ≤ 𝒜.vcDim := by
  have h1 := peeled_vc 𝒜 a
  have h2 := peeled_vc (𝒜.image (fun u => u.erase a)) b
  rw [image_image] at h2
  exact Nat.le_trans h2 h1

theorem pair_one {n : ℕ} {𝒜 : Finset (Finset (Fin n))} {a b : Fin n}
    (ha : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset (Fin n)))) (hv : 𝒜.vcDim ≤ 1)
    (he : a ≠ b ∧ ∃ u ∈ 𝒜, a ∈ u ∧ b ∈ u) :
    𝒜.card ≤ (𝒜.biUnion id).card ∧
      (𝒜.card = (𝒜.biUnion id).card → ∃ t : Finset (Fin n),
        a ∉ t ∧ b ∉ t ∧ insert a t ∈ 𝒜 ∧ insert b t ∈ 𝒜) := by
  obtain ⟨D,hD,hc,hd,_⟩ := swap_info ha he.1
  have hdc := vc_zero_card (hd 0 hv)
  let P := (𝒜.image (fun u => (u.erase a).erase b))
  have hp : P.vcDim ≤ 1 := Nat.le_trans (pair_vc 𝒜 a b) hv
  have hs : P.biUnion id ⊆ ((𝒜.biUnion id).erase a).erase b := by
    intro x hx
    obtain ⟨u,hu,hxu⟩ := support_iff.mp hx
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hu
    simp only [mem_erase] at hxu ⊢
    exact ⟨hxu.1,hxu.2.1,sub_support ht hxu.2.2⟩
  obtain ⟨hab,u,hu,hau,hbu⟩ := he
  have hpc := (one_vc_bound hp).trans (Nat.add_le_add_right (card_le_card hs) 1)
  have ha' := sub_support hu hau
  have hb' := mem_erase.mpr ⟨hab.symm,sub_support hu hbu⟩
  have ht := card_erase_add_one ha'
  have ht' := card_erase_add_one hb'
  change 𝒜.card = P.card + D.card at hc
  refine ⟨by omega, fun h => ?_⟩
  obtain ⟨t,ht⟩ := card_pos.mp (show 0 < D.card by omega)
  exact ⟨t,(hD _).mp ht⟩

theorem one_bound {n : ℕ} {𝒜 : Finset (Finset (Fin n))}
    (ha : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset (Fin n)))) (hv : 𝒜.vcDim ≤ 1) (hm : ∀ u ∈ 𝒜, 1 ≤ u.card) :
    𝒜.card ≤ (𝒜.biUnion id).card := by
  by_cases h : ∃ u ∈ 𝒜, 2 ≤ u.card
  · obtain ⟨u,hu,h2⟩ := h
    obtain ⟨a,ha',b,hb,hab⟩ := one_lt_card.mp h2
    exact (pair_one ha hv ⟨hab,u,hu,ha',hb⟩).1
  · rw [← one_card]
    apply card_le_card
    intro u hu
    exact mem_sh.mpr ⟨by have := hm u hu; by_contra hh; exact h ⟨u,hu,by omega⟩,
      u,hu,Subset.rfl⟩

theorem one_distance {n : ℕ} {𝒜 : Finset (Finset (Fin n))}
    (hv : 𝒜.vcDim ≤ 1) (hex : ∀ a b, (a ≠ b ∧ ∃ u ∈ 𝒜, a ∈ u ∧ b ∈ u) → ∃ t : Finset (Fin n),
      a ∉ t ∧ b ∉ t ∧ insert a t ∈ 𝒜 ∧ insert b t ∈ 𝒜) :
    ∀ s ∈ 𝒜, ∀ t ∈ 𝒜, ∀ x ∈ s, x ∉ t → ∀ y ∈ s, y ∉ t → x = y := by
  intro s hs t ht x hx hxt y hy hyt
  by_contra hne
  obtain ⟨v,hxv,hyv,hv₁,hv₂⟩ := hex x y ⟨hne,s,hs,hx,hy⟩
  have hh : 𝒜.Shatters {x,y} := by
    intro u hu
    have hu' : ∀ z ∈ u, z = x ∨ z = y := fun z hz => by simpa using hu hz
    by_cases hxu : x ∈ u
    · by_cases hyu : y ∈ u
      · refine ⟨s,hs,?_⟩
        ext z
        simp only [mem_inter,mem_insert,mem_singleton]
        grind
      · refine ⟨insert x v,hv₁,?_⟩
        ext z
        simp only [mem_inter,mem_insert,mem_singleton]
        grind
    · by_cases hyu : y ∈ u
      · refine ⟨insert y v,hv₂,?_⟩
        ext z
        simp only [mem_inter,mem_insert,mem_singleton]
        grind
      · refine ⟨t,ht,?_⟩
        ext z
        simp only [mem_inter,mem_insert,mem_singleton]
        grind
  have := hh.card_le_vcDim.trans hv
  simp [hne] at this

theorem each_direction {n : ℕ} {𝒜 : Finset (Finset (Fin n))}
    (ha : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset (Fin n)))) (hd : ∀ s ∈ 𝒜, ∀ t ∈ 𝒜, ∀ x ∈ s, x ∉ t → ∀ y ∈ s, y ∉ t → x = y)
    {s t : Finset (Fin n)} (hs : s ∈ 𝒜) (ht : t ∈ 𝒜) : s.card ≤ t.card := by
  by_cases h : s = t
  · rw [h]
  obtain ⟨x,hx,hxt⟩ := not_subset.mp (ha hs ht h)
  obtain ⟨y,hy,hys⟩ := not_subset.mp (ha ht hs (Ne.symm h))
  have hh : s.erase x ⊆ t.erase y := by
    intro z hz
    obtain ⟨hzx,hzs⟩ := mem_erase.mp hz
    exact mem_erase.mpr ⟨by rintro rfl; contradiction,
      by by_contra hzt; exact hzx (hd _ hs _ ht _ hzs hzt _ hx hxt)⟩
  have := card_le_card hh
  have := card_erase_add_one hx
  have := card_erase_add_one hy
  omega

theorem outside_unique {n : ℕ} {𝒜 : Finset (Finset (Fin n))}
    (ha : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset (Fin n)))) (hd : ∀ s ∈ 𝒜, ∀ t ∈ 𝒜, ∀ x ∈ s, x ∉ t → ∀ y ∈ s, y ∉ t → x = y) (hex : ∀ a b, (a ≠ b ∧ ∃ u ∈ 𝒜, a ∈ u ∧ b ∈ u) → ∃ t : Finset (Fin n),
      a ∉ t ∧ b ∉ t ∧ insert a t ∈ 𝒜 ∧ insert b t ∈ 𝒜)
    {s : Finset (Fin n)} (hs : s ∈ 𝒜) (hm : 2 ≤ s.card) :
    ((𝒜.biUnion id) \ s).card ≤ 1 := by
  apply card_le_one.mpr
  intro z hz w hw
  obtain ⟨hz',hzs⟩ := mem_sdiff.mp hz
  obtain ⟨hw',hws⟩ := mem_sdiff.mp hw
  obtain ⟨B,hB,hzB⟩ := support_iff.mp hz'
  obtain ⟨C,hC,hwC⟩ := support_iff.mp hw'
  have hne : s ≠ B := by rintro rfl; contradiction
  obtain ⟨x,hxs,hxB⟩ := not_subset.mp (ha hs hB hne)
  by_contra hzw
  have hwB : w ∉ B := fun h => hzw (hd _ hB _ hs _ hzB hzs _ h hws)
  have hxC : x ∉ C := by
    intro h
    have hwx := hd _ hC _ hB _ hwC hwB _ h hxB
    exact hws (hwx.symm ▸ hxs)
  have hpos := card_erase_add_one hxs
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (s.erase x).card by omega)
  obtain ⟨hyx,hys⟩ := mem_erase.mp hy
  have hyB : y ∈ B := by by_contra h; exact hyx (hd _ hs _ hB _ hys h _ hxs hxB)
  have hyC : y ∈ C := by by_contra h; exact hyx (hd _ hs _ hC _ hys h _ hxs hxC)
  obtain ⟨t,ht,_,_,hD⟩ := hex _ _ ⟨hyx,s,hs,hys,hxs⟩
  have hyD : y ∉ insert x t := by simp [hyx,ht]
  have hzD : z ∈ insert x t := by
    by_contra h
    exact hzs ((hd _ hB _ hD _ hzB h _ hyB hyD).symm ▸ hys)
  have hwD : w ∈ insert x t := by
    by_contra h
    exact hws ((hd _ hC _ hD _ hwC h _ hyC hyD).symm ▸ hys)
  exact hzw (hd _ hD _ hs _ hzD hzs _ hwD hws)

theorem one_all {n : ℕ} {𝒜 : Finset (Finset (Fin n))}
    (hne : 𝒜.Nonempty) (ha : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset (Fin n)))) (hv : 𝒜.vcDim ≤ 1)
    (hm : ∀ u ∈ 𝒜, 2 ≤ u.card) : 𝒜.card ≤ (shadow n 1 𝒜).card ∧
      (𝒜.card = (shadow n 1 𝒜).card ↔ ∃ (Q : Finset (Fin n)) (r : ℕ), 𝒜 = Q.powersetCard r ∧ 1 < r ∧ Q.card = r + 1) := by
  refine ⟨by rw [one_card]; exact one_bound ha hv (fun u hu => le_trans (by decide : 1 ≤ 2) (hm u hu)),
    fun he => ?_,equal_of_layer⟩
  rw [one_card] at he
  have hex : ∀ a b, (a ≠ b ∧ ∃ u ∈ 𝒜, a ∈ u ∧ b ∈ u) → ∃ t : Finset (Fin n),
      a ∉ t ∧ b ∉ t ∧ insert a t ∈ 𝒜 ∧ insert b t ∈ 𝒜 :=
    fun _ _ e => (pair_one ha hv e).2 he
  have hd := one_distance hv hex
  obtain ⟨s,hs⟩ := hne
  have ht := hm s hs
  have hc : (𝒜.biUnion id).card = s.card + 1 := by
    have hh := outside_unique ha hd hex hs ht
    rw [card_sdiff_of_subset (sub_support hs)] at hh
    obtain ⟨a,h1,b,h2,hab⟩ := one_lt_card.mp ht
    obtain ⟨u,hau,_,_,hu⟩ := hex _ _ ⟨hab,s,hs,h1,h2⟩
    have hl := sub_support hu
    have he' := each_direction ha hd hs hu
    have hn : insert b u ≠ 𝒜.biUnion id := by
      intro h
      have ha' : a ∈ insert b u := h.symm ▸ sub_support hs h1
      simp [hab,hau] at ha'
    have := card_lt_card (ssubset_of_subset_of_ne hl hn)
    omega
  refine ⟨𝒜.biUnion id,s.card,?_,ht,hc⟩
  apply eq_of_subset_of_card_le
  · intro t ht
    exact mem_powersetCard.mpr ⟨sub_support ht,
      Nat.le_antisymm (each_direction ha hd ht hs) (each_direction ha hd hs ht)⟩
  · rw [card_powersetCard,he,hc]
    simp

/-! Marked vertices and the dimension-two estimate -/

theorem two_sauer {n : ℕ} {P : Finset (Finset (Fin n))} (hv : P.vcDim ≤ 2) :
    P.card ≤ 1 + (P.biUnion id).card + (shadow n 2 P).card := by
  have hs : P.shatterer ⊆ insert ∅ (shadow n 1 P ∪ shadow n 2 P) := by
    intro s hs
    have hh := mem_shatterer.mp hs
    have hc := hh.card_le_vcDim.trans hv
    rw [mem_insert,mem_union,mem_sh,mem_sh]
    rcases (show s.card = 0 ∨ s.card = 1 ∨ s.card = 2 by omega) with h|h|h
    · exact Or.inl (card_eq_zero.mp h)
    · exact Or.inr (Or.inl ⟨h,hh.exists_superset⟩)
    · exact Or.inr (Or.inr ⟨h,hh.exists_superset⟩)
  have h1 := card_le_card_shatterer P
  have h2 := card_le_card hs
  have h3 := card_insert_le ∅ (shadow n 1 P ∪ shadow n 2 P)
  have h4 := card_union_le (shadow n 1 P) (shadow n 2 P)
  rw [one_card] at h4
  omega

theorem neighbors {n : ℕ} (P : Finset (Finset (Fin n))) (z : Fin n) :
    ∃ N : Finset (Fin n), ∀ w, w ∈ N ↔ w ≠ z ∧ ∃ u ∈ P, z ∈ u ∧ w ∈ u := by
  refine ⟨univ.filter (fun w => w ≠ z ∧ ∃ u ∈ P, z ∈ u ∧ w ∈ u),?_⟩
  simp

theorem peel_counts {n : ℕ} {P : Finset (Finset (Fin n))} {N : Finset (Fin n)} {z : Fin n}
    (hz : z ∈ P.biUnion id) (hN : ∀ w, w ∈ N ↔ w ≠ z ∧ ∃ u ∈ P, z ∈ u ∧ w ∈ u) :
    ((P.image (fun u => u.erase z)).biUnion id).card + 1 ≤ (P.biUnion id).card ∧
    (shadow n 2 (P.image (fun u => u.erase z))).card + N.card ≤ (shadow n 2 P).card := by
  let Q := (P.image (fun u => u.erase z))
  have hs : Q.biUnion id ⊆ (P.biUnion id).erase z := by
    intro w hw
    obtain ⟨u,hu,hwu⟩ := support_iff.mp hw
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hu
    exact mem_erase.mpr ⟨(mem_erase.mp hwu).1,sub_support hs (mem_erase.mp hwu).2⟩
  have hq : shadow n 2 Q ⊆ shadow n 2 P := by
    intro s h
    obtain ⟨hc,t,ht,hst⟩ := mem_sh.mp h
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ht
    exact mem_sh.mpr ⟨hc,u,hu,hst.trans (erase_subset _ _)⟩
  let E := N.image (fun w => ({z,w} : Finset (Fin n)))
  have he : E ⊆ shadow n 2 P := by
    intro t ht
    obtain ⟨w,hw,rfl⟩ := mem_image.mp ht
    obtain ⟨hne,u,hu,hzu,hwu⟩ := (hN _).mp hw
    exact mem_sh.mpr ⟨by simp [hne.symm],u,hu,insert_subset hzu (singleton_subset_iff.mpr hwu)⟩
  have hd : Disjoint (shadow n 2 Q) E := by
    apply disjoint_left.mpr
    intro s h h'
    obtain ⟨w,_,rfl⟩ := mem_image.mp h'
    obtain ⟨_,t,ht,hst⟩ := mem_sh.mp h
    exact (mem_peeled.mp ht).1 (hst (mem_insert_self z _))
  have hh : E.card = N.card := by
    apply card_image_iff.mpr
    intro x hx y _ hxy
    change ({z,x} : Finset (Fin n)) = {z,y} at hxy
    have hx' : x ∈ ({z,y} : Finset (Fin n)) :=
      hxy ▸ (show x ∈ ({z,x} : Finset (Fin n)) by simp)
    simpa [(hN x).mp hx |>.1] using hx'
  have he' := card_le_card (union_subset hq he)
  rw [card_union_of_disjoint hd,hh] at he'
  refine ⟨?_,he'⟩
  exact (Nat.add_le_add_right (card_le_card hs) 1).trans_eq (card_erase_add_one hz)

theorem peeled_mark {n : ℕ} {P : Finset (Finset (Fin n))} {B N : Finset (Fin n)} {z : Fin n}
    (hb : B ⊆ P.biUnion id) (hN : ∀ w, w ∈ N ↔ w ≠ z ∧ ∃ u ∈ P, z ∈ u ∧ w ∈ u) (hm : ∀ w ∈ B, ∀ s ∈ P, w ∈ s → 2 ≤ s.card ∧ ∀ t ∈ P, s ⊆ t → s = t) :
    let C := (B \ N).erase z
    C ⊆ (P.image (fun u => u.erase z)).biUnion id ∧ (∀ w ∈ C, ∀ s ∈ (P.image (fun u => u.erase z)), w ∈ s → 2 ≤ s.card ∧ ∀ t ∈ (P.image (fun u => u.erase z)), s ⊆ t → s = t) := by
  intro C
  have move : ∀ w ∈ C, ∀ s ∈ (P.image (fun u => u.erase z)), w ∈ s → s ∈ P := by
    intro w hw s hs hws
    obtain ⟨hwz,h⟩ := mem_erase.mp hw
    rcases (mem_peeled.mp hs).2 with h'|h'
    · exact h'
    · exact False.elim ((mem_sdiff.mp h).2
        ((hN w).mpr ⟨hwz,_,h',mem_insert_self _ _,mem_insert_of_mem hws⟩))
  constructor
  · intro w hw
    obtain ⟨hwz,h⟩ := mem_erase.mp hw
    obtain ⟨u,hu,hwu⟩ := support_iff.mp (hb (mem_sdiff.mp h).1)
    exact support_iff.mpr ⟨u.erase z,mem_image_of_mem _ hu,mem_erase.mpr ⟨hwz,hwu⟩⟩
  · intro w hw s hs hws
    have h := hm w (mem_sdiff.mp (mem_erase.mp hw).2).1 s (move w hw s hs hws) hws
    exact ⟨h.1,fun t ht hst => h.2 t (move w hw t ht (hst hws)) hst⟩

theorem marked_duplicates {n : ℕ} {P D : Finset (Finset (Fin n))} {B N : Finset (Fin n)} {z : Fin n}
    (hv : P.vcDim ≤ 2) (hz : z ∈ B) (hN : ∀ w, w ∈ N ↔ w ≠ z ∧ ∃ u ∈ P, z ∈ u ∧ w ∈ u)
    (hm : ∀ w ∈ B, ∀ s ∈ P, w ∈ s → 2 ≤ s.card ∧ ∀ t ∈ P, s ⊆ t → s = t) (hD : ∀ t, t ∈ D ↔ z ∉ t ∧ t ∈ P ∧ insert z t ∈ P) :
    D.card ≤ (N \ B).card := by
  have hd : IsAntichain (· ⊆ ·) (D : Set (Finset (Fin n))) := by
    intro s hs t ht hne hst
    obtain ⟨hzs,_,his⟩ := (hD _).mp hs
    obtain ⟨hzt,_,hit⟩ := (hD _).mp ht
    have hh := (hm z hz _ his (mem_insert_self z s)).2 _ hit (insert_subset_insert z hst)
    apply hne
    simpa only [erase_insert hzs, erase_insert hzt] using congrArg (fun u : Finset (Fin n) => u.erase z) hh
  have hs : ∀ t ∈ D, 1 ≤ t.card := by
    intro t ht
    obtain ⟨hzt,_,hit⟩ := (hD _).mp ht
    have h := (hm z hz _ hit (mem_insert_self _ _)).1
    rw [card_insert_of_notMem hzt] at h
    omega
  apply (one_bound hd (duplicates_vc hD hv) hs).trans
  apply card_le_card
  intro w hw
  obtain ⟨t,ht,hwt⟩ := support_iff.mp hw
  obtain ⟨hzt,h,hi⟩ := (hD _).mp ht
  refine mem_sdiff.mpr ⟨(hN _).mpr ⟨by rintro rfl; contradiction,
    _,hi,mem_insert_self _ _,mem_insert_of_mem hwt⟩,?_⟩
  intro hwb
  have hh := (hm w hwb _ h hwt).2 _ hi (subset_insert _ _)
  exact hzt (hh.symm ▸ mem_insert_self _ _)

theorem marked_count {n : ℕ} {P : Finset (Finset (Fin n))} {B : Finset (Fin n)}
    (hv : P.vcDim ≤ 2) (hb : B ⊆ P.biUnion id) (hm : ∀ w ∈ B, ∀ s ∈ P, w ∈ s → 2 ≤ s.card ∧ ∀ t ∈ P, s ⊆ t → s = t) :
    P.card + B.card ≤ 1 + (P.biUnion id).card + (shadow n 2 P).card := by
  induction B using Finset.strongInductionOn generalizing P with
  | _ B ih =>
    rcases eq_empty_or_nonempty B with rfl|⟨z,hz⟩
    · simpa using two_sauer hv
    obtain ⟨N,hN⟩ := neighbors P z
    obtain ⟨D,hD⟩ := get_dups P z
    have hh := marked_duplicates hv hz hN hm hD
    have hdc := duplicates_count hD
    obtain ⟨h1,h2⟩ := peel_counts (hb hz) hN
    obtain ⟨h3,h4⟩ := peeled_mark hb hN hm
    have hlt : (B \ N).erase z ⊂ B := by
      refine ⟨(erase_subset _ _).trans sdiff_subset,?_⟩
      intro h
      exact notMem_erase _ _ (h hz)
    have hi := ih _ hlt (Nat.le_trans (peeled_vc P z) hv) h3 h4
    have h5 := card_erase_add_one (mem_sdiff.mpr
      ⟨hz,show z ∉ N from fun h => ((hN _).mp h).1 rfl⟩)
    have h6 := card_sdiff_add_card_inter B N
    have h7 := card_sdiff_add_card_inter N B
    rw [inter_comm N] at h7
    omega

theorem proj_sh_sub {n d : ℕ} (𝒜 : Finset (Finset (Fin n))) (a b : Fin n) :
    shadow n d (𝒜.image (fun u => (u.erase a).erase b)) ⊆ ((shadow n d 𝒜).image (fun u => (u.erase a).erase b)) := by
  intro s hs
  obtain ⟨hc,t,ht,hst⟩ := mem_sh.mp hs
  obtain ⟨u,hu,rfl⟩ := mem_image.mp ht
  have ha : a ∉ s := fun h => notMem_erase _ _ (mem_erase.mp (hst h)).2
  have hb : b ∉ s := fun h => notMem_erase _ _ (hst h)
  exact mem_image.mpr ⟨s,mem_sh.mpr
    ⟨hc,u,hu,hst.trans ((erase_subset _ _).trans (erase_subset _ _))⟩,
    by rw [erase_eq_of_notMem ha,erase_eq_of_notMem hb]⟩

theorem mark_of_missing {n : ℕ} {𝒜 : Finset (Finset (Fin n))} {a b : Fin n}
    (ha : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset (Fin n)))) (hm : ∀ u ∈ 𝒜, 3 ≤ u.card)
    {w : Fin n} (hw : ({w} : Finset (Fin n)) ∉ ((shadow n 2 𝒜).image (fun u => (u.erase a).erase b)))
    {s : Finset (Fin n)} (hs : s ∈ (𝒜.image (fun u => (u.erase a).erase b))) (hws : w ∈ s) :
    2 ≤ s.card ∧ ∀ t ∈ (𝒜.image (fun u => (u.erase a).erase b)), s ⊆ t → s = t := by
  have up : ∀ t ∈ (𝒜.image (fun u => (u.erase a).erase b)), w ∈ t → t ∈ 𝒜 := by
    intro t ht hwt
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ht
    obtain ⟨hwb,h'⟩ := mem_erase.mp hwt
    obtain ⟨hwa,hwu⟩ := mem_erase.mp h'
    by_cases hau : a ∈ u
    · exfalso
      apply hw
      exact mem_image.mpr ⟨{a,w},mem_sh.mpr ⟨by simp [hwa.symm],u,hu,
        insert_subset hau (singleton_subset_iff.mpr hwu)⟩,by
          rw [erase_insert (by simpa using hwa.symm : a ∉ ({w} : Finset (Fin n)))]
          exact erase_eq_of_notMem (by simpa using hwb.symm)⟩
    rw [erase_eq_of_notMem hau]
    by_cases hbu : b ∈ u
    · exfalso
      apply hw
      exact mem_image.mpr ⟨{b,w},mem_sh.mpr ⟨by simp [hwb.symm],u,hu,
        insert_subset hbu (singleton_subset_iff.mpr hwu)⟩,by
          have hne : a ≠ b := by rintro rfl; contradiction
          rw [erase_eq_of_notMem (by simp [hne,hwa.symm] : a ∉ ({b,w} : Finset (Fin n)))]
          exact erase_insert (by simpa using hwb.symm)⟩
    rwa [erase_eq_of_notMem hbu]
  exact ⟨Nat.le_trans (by decide) (hm s (up _ hs hws)),fun t ht hst =>
    ha.eq (up _ hs hws) (up _ ht (hst hws)) hst⟩

theorem pair_two {n : ℕ} {𝒜 : Finset (Finset (Fin n))} {a b : Fin n}
    (ha : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset (Fin n)))) (hv : 𝒜.vcDim ≤ 2)
    (hm : ∀ u ∈ 𝒜, 3 ≤ u.card) (he : a ≠ b ∧ ∃ u ∈ 𝒜, a ∈ u ∧ b ∈ u) :
    (𝒜.image (fun u => (u.erase a).erase b)).card ≤ ((shadow n 2 𝒜).image (fun u => (u.erase a).erase b)).card := by
  let P := (𝒜.image (fun u => (u.erase a).erase b))
  let C := ((shadow n 2 𝒜).image (fun u => (u.erase a).erase b))
  let X := (P.biUnion id).filter (fun w => ({w} : Finset (Fin n)) ∈ C)
  let B := P.biUnion id \ X
  have hb : B ⊆ P.biUnion id := sdiff_subset
  have hb' : ∀ w ∈ B, ∀ s ∈ P, w ∈ s → 2 ≤ s.card ∧ ∀ t ∈ P, s ⊆ t → s = t := by
    intro w hw s hs hws
    have hw' := mem_sdiff.mp hw
    exact mark_of_missing ha hm (fun h => hw'.2 (mem_filter.mpr ⟨hw'.1,h⟩)) hs hws
  have hpc := marked_count (Nat.le_trans (pair_vc 𝒜 a b) hv) hb hb'
  have hx : X ⊆ P.biUnion id := filter_subset _ _
  have hbc : B.card = (P.biUnion id).card - X.card := card_sdiff_of_subset hx
  let E := X.image (fun w => ({w} : Finset (Fin n)))
  have hEc : E.card = X.card := card_image_of_injective _ (fun _ _ h => singleton_injective h)
  have hE : E ⊆ C := by
    intro s hs
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hs
    exact (mem_filter.mp hw).2
  have hEc' : ∀ u ∈ E, u.card = 1 := by
    intro u hu
    obtain ⟨w,_,rfl⟩ := mem_image.mp hu
    exact card_singleton _
  have hd : Disjoint E (shadow n 2 P) := by
    apply disjoint_left.mpr
    intro s hs hs'
    have := hEc' s hs
    have := (mem_sh.mp hs').1
    omega
  have hem : ∅ ∈ C := by
    obtain ⟨hab,u,hu,hau,hbu⟩ := he
    exact mem_image.mpr ⟨{a,b},mem_sh.mpr ⟨by simp [hab],u,hu,
      insert_subset hau (singleton_subset_iff.mpr hbu)⟩,by simp [hab]⟩
  have h0 : ∅ ∉ E ∪ shadow n 2 P := by
    rw [mem_union,mem_sh]
    simp only [card_empty]
    have h : ∅ ∉ E := by intro h; simpa using hEc' _ h
    simp [h]
  have hl := card_le_card (insert_subset hem (union_subset hE (proj_sh_sub 𝒜 a b)))
  rw [card_insert_of_notMem h0,card_union_of_disjoint hd,hEc] at hl
  change P.card + B.card ≤ 1 + (P.biUnion id).card + (shadow n 2 P).card at hpc
  change P.card ≤ C.card
  omega

/-! Complete layers and propagation of exchanges -/

theorem layer_trace {n r d : ℕ} {Q T Y : Finset (Fin n)}
    (hr : d < r) (hq : Q.card = r+d) (ht : T ⊆ Q) (hc : T.card = d+1)
    (hy : Y ⊆ T) (hne : Y.Nonempty) :
    ∃ u ∈ Q.powersetCard r, T ∩ u = Y := by
  have h1 : Y.card ≤ r := by have := card_le_card hy; omega
  have h2 : r ≤ (Y ∪ (Q \ T)).card := by
    have hd : Disjoint Y (Q \ T) := disjoint_left.mpr
      (fun _ hx hx' => (mem_sdiff.mp hx').2 (hy hx))
    rw [card_union_of_disjoint hd,card_sdiff_of_subset ht]
    have := card_pos.mpr hne
    omega
  obtain ⟨u,hyu,hu,huc⟩ := exists_subsuperset_card_eq subset_union_left h1 h2
  refine ⟨u,mem_powersetCard.mpr ⟨hu.trans (union_subset (hy.trans ht) sdiff_subset),huc⟩,?_⟩
  apply Subset.antisymm _ (subset_inter hy hyu)
  intro z hz
  rcases mem_union.mp (hu (mem_inter.mp hz).2) with h|h
  · exact h
  · exact False.elim ((mem_sdiff.mp h).2 (mem_inter.mp hz).1)

theorem close_layer {n r d : ℕ} {𝒜 : Finset (Finset (Fin n))} {Q : Finset (Fin n)}
    (ha : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset (Fin n)))) (hv : 𝒜.vcDim ≤ d)
    (hr : d < r) (hq : Q.card = r+d) (hin : Q.powersetCard r ⊆ 𝒜) :
    𝒜 = Q.powersetCard r := by
  apply Subset.antisymm _ hin
  intro u hu
  by_cases h : r ≤ (Q ∩ u).card
  · obtain ⟨s,_,hs,hsc⟩ := exists_subsuperset_card_eq (empty_subset _) (by simp) h
    have hs' := mem_powersetCard.mpr ⟨hs.trans inter_subset_left,hsc⟩
    exact (ha.eq (hin hs') hu (hs.trans inter_subset_right)) ▸ hs'
  have hq' : d+1 ≤ (Q \ u).card := by
    have := card_sdiff_add_card_inter Q u
    omega
  obtain ⟨T,_,ht,htc⟩ := exists_subsuperset_card_eq (empty_subset _) (by simp) hq'
  have hs : 𝒜.Shatters T := by
    intro Y hy
    rcases eq_empty_or_nonempty Y with rfl|hne
    · refine ⟨u,hu,eq_empty_iff_forall_notMem.mpr ?_⟩
      intro x hx
      exact (mem_sdiff.mp (ht (mem_inter.mp hx).1)).2 (mem_inter.mp hx).2
    · obtain ⟨v,hv',he⟩ := layer_trace hr hq (ht.trans sdiff_subset) htc hy hne
      exact ⟨v,hin hv',he⟩
  have := hs.card_le_vcDim.trans hv
  omega

theorem grow_point {n r : ℕ} {Q : Finset (Fin n)} {z : Fin n}
    (hz : z ∈ Q) (hr : 1 ≤ r) (hq : r ≤ Q.card) :
    ∃ s ∈ Q.powersetCard r, z ∈ s := by
  obtain ⟨s,hzs,hs,hsc⟩ := exists_subsuperset_card_eq (singleton_subset_iff.mpr hz)
    (by rwa [card_singleton]) hq
  exact ⟨s,mem_powersetCard.mpr ⟨hs,hsc⟩,singleton_subset_iff.mp hzs⟩

theorem lift_side {n r d : ℕ} {𝒜 : Finset (Finset (Fin n))} {Q t : Finset (Fin n)} {a : Fin n}
    (hs : ∀ u ∈ Q.powersetCard r, insert a u ∈ 𝒜) (ha : a ∉ Q)
    (hr : d ≤ r) (hq : r ≤ Q.card) (ht : t ⊆ Q) (hc : t.card = d) :
    insert a t ∈ shadow n (d+1) 𝒜 := by
  obtain ⟨u,htu,hu,huc⟩ := exists_subsuperset_card_eq ht (hc ▸ hr) hq
  have hat : a ∉ t := fun h => ha (ht h)
  exact mem_sh.mpr ⟨by rw [card_insert_of_notMem hat,hc],_,
    hs _ (mem_powersetCard.mpr ⟨hu,huc⟩),insert_subset_insert _ htu⟩

theorem common_sample {n d : ℕ} {𝒜 : Finset (Finset (Fin n))} {Q : Finset (Fin n)} {a b : Fin n}
    (he : a ≠ b ∧ ∃ u ∈ 𝒜, a ∈ u ∧ b ∈ u) (hm : ∀ u ∈ 𝒜, d+2 ≤ u.card)
    (hk : ∀ t, a ∉ t → b ∉ t → insert a t ∈ shadow n (d+1) 𝒜 →
      insert b t ∈ shadow n (d+1) 𝒜 → t ⊆ Q) :
    ∃ u ∈ 𝒜, a ∈ u ∧ b ∈ u ∧ ∃ t ∈ Q.powersetCard d, t ⊆ u := by
  obtain ⟨hab,u,hu,hau,hbu⟩ := he
  have h1 : b ∈ u.erase a := mem_erase.mpr ⟨hab.symm,hbu⟩
  have h2 : d ≤ ((u.erase a).erase b).card := by
    rw [card_erase_of_mem h1,card_erase_of_mem hau]
    have := hm _ hu
    omega
  obtain ⟨t,_,ht,htc⟩ := exists_subsuperset_card_eq (empty_subset _) (by simp) h2
  have htu := ht.trans ((erase_subset _ _).trans (erase_subset _ _))
  have ha : a ∉ t := fun h => notMem_erase _ _ (mem_erase.mp (ht h)).2
  have hb : b ∉ t := fun h => notMem_erase _ _ (ht h)
  refine ⟨u,hu,hau,hbu,t,mem_powersetCard.mpr ⟨hk t ha hb ?_ ?_,htc⟩,htu⟩
  · exact mem_sh.mpr ⟨by rw [card_insert_of_notMem ha,htc],u,hu,insert_subset hau htu⟩
  · exact mem_sh.mpr ⟨by rw [card_insert_of_notMem hb,htc],u,hu,insert_subset hbu htu⟩

theorem core_inclusion {n r d : ℕ} {𝒜 : Finset (Finset (Fin n))} {Q R : Finset (Fin n)} {a b c : Fin n}
    (hd : 1 ≤ d) (hr : d < r) (hq : Q.card = r + d) (ha : a ∉ Q) (hc : c ∈ Q)
    (hs : ∀ t ∈ Q.powersetCard r, insert a t ∈ 𝒜 ∧ insert b t ∈ 𝒜)
    (hk' : ∀ t, a ∉ t → c ∉ t → insert a t ∈ shadow n (d+1) 𝒜 →
      insert c t ∈ shadow n (d+1) 𝒜 → t ⊆ R) : Q.erase c ⊆ R := by
  intro z hz
  obtain ⟨s,hss,hzs⟩ := grow_point hz hd (by rw [card_erase_of_mem hc]; omega)
  obtain ⟨hsq,hsc⟩ := mem_powersetCard.mp hss
  have hsub := hsq.trans (erase_subset _ _)
  have hcs : c ∉ s := fun h => notMem_erase _ _ (hsq h)
  have has : a ∉ s := fun h => ha (hsub h)
  apply hk' s has hcs _ _ hzs
  · exact lift_side (fun u hu => (hs u hu).1) ha hr.le (by omega) hsub hsc
  · have hcc : (insert c s).card = d+1 := by rw [card_insert_of_notMem hcs,hsc]
    obtain ⟨t,hst,ht,htc⟩ := exists_subsuperset_card_eq (insert_subset hc hsub)
      (show (insert c s).card ≤ r by omega) (by omega)
    exact mem_sh.mpr ⟨hcc,_,(hs _ (mem_powersetCard.mpr ⟨ht,htc⟩)).2,
      hst.trans (subset_insert _ _)⟩

theorem other_point {n r d : ℕ} {𝒜 : Finset (Finset (Fin n))} {Q R : Finset (Fin n)} {a b c : Fin n}
    (hd : 1 ≤ d) (hr : d < r) (hq : Q.card = r + d)
    (ha : a ∉ Q) (hb : b ∉ Q) (hc : c ∈ Q)
    (he : a ≠ b ∧ ∃ u ∈ 𝒜, a ∈ u ∧ b ∈ u) (hm : ∀ u ∈ 𝒜, d+2 ≤ u.card)
    (hs : ∀ t ∈ Q.powersetCard r, insert a t ∈ 𝒜 ∧ insert b t ∈ 𝒜)
    (hk : ∀ t, a ∉ t → b ∉ t → insert a t ∈ shadow n (d+1) 𝒜 →
      insert b t ∈ shadow n (d+1) 𝒜 → t ⊆ Q)
    (hk' : ∀ t, a ∉ t → c ∉ t → insert a t ∈ shadow n (d+1) 𝒜 →
      insert c t ∈ shadow n (d+1) 𝒜 → t ⊆ R) : b ∈ R := by
  have hab := he.1
  obtain ⟨u,hu,hau,hbu,t,ht,htu⟩ := common_sample he hm hk
  obtain ⟨htq,htc⟩ := mem_powersetCard.mp ht
  have hl : d-1 ≤ (t.erase c).card := by
    by_cases h : c ∈ t
    · rw [card_erase_of_mem h,htc]
    · rw [erase_eq_of_notMem h,htc]
      omega
  obtain ⟨s,_,hss,hsc⟩ := exists_subsuperset_card_eq (empty_subset _) (by simp) hl
  have hst := hss.trans (erase_subset _ _)
  have hsq := hst.trans htq
  have hcs : c ∉ s := fun h => notMem_erase _ _ (hss h)
  have has : a ∉ s := fun h => ha (hsq h)
  have hbs : b ∉ s := fun h => hb (hsq h)
  have hcb : c ≠ b := by rintro rfl; contradiction
  have h1 : a ∉ insert b s := by simp [hab,has]
  have h2 : c ∉ insert b s := by simp [hcb,hcs]
  have h3 : (insert b s).card = d := by rw [card_insert_of_notMem hbs]; omega
  apply hk' _ h1 h2 _ _ (mem_insert_self _ _)
  · exact mem_sh.mpr ⟨by rw [card_insert_of_notMem h1,h3],u,hu,
      insert_subset hau (insert_subset hbu (hst.trans htu))⟩
  · rw [insert_comm]
    exact lift_side (fun u hu' => (hs u hu').2) hb hr.le (by omega)
      (insert_subset hc hsq) (by rw [card_insert_of_notMem hcs]; omega)

theorem transfer_link {n r d : ℕ} {𝒜 : Finset (Finset (Fin n))} {Q : Finset (Fin n)} {a b c : Fin n}
    (hd : 1 ≤ d) (hr : d < r) (hq : Q.card = r + d)
    (ha : a ∉ Q) (hb : b ∉ Q) (hc : c ∈ Q) (hA : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset (Fin n))))
    (he : a ≠ b ∧ ∃ u ∈ 𝒜, a ∈ u ∧ b ∈ u) (hm : ∀ u ∈ 𝒜, d+2 ≤ u.card)
    (hs : ∀ t ∈ Q.powersetCard r, insert a t ∈ 𝒜 ∧ insert b t ∈ 𝒜)
    (hk : ∀ t, a ∉ t → b ∉ t → insert a t ∈ shadow n (d+1) 𝒜 →
      insert b t ∈ shadow n (d+1) 𝒜 → t ⊆ Q)
    (hl : (a ≠ c ∧ ∃ u ∈ 𝒜, a ∈ u ∧ c ∈ u) →
      ∃ (R : Finset (Fin n)) (k : ℕ), d < k ∧ R.card = k + d ∧ a ∉ R ∧ c ∉ R ∧
    (∀ t ∈ R.powersetCard k, insert a t ∈ 𝒜 ∧ insert c t ∈ 𝒜) ∧
    (∀ t, a ∉ t → c ∉ t → insert a t ∈ shadow n (d+1) 𝒜 →
      insert c t ∈ shadow n (d+1) 𝒜 → t ⊆ R)) :
    ∀ t ∈ (insert b (Q.erase c)).powersetCard r, insert a t ∈ 𝒜 ∧ insert c t ∈ 𝒜 := by
  obtain ⟨s,hss,hcs⟩ := grow_point hc (show 1 ≤ r by omega) (by omega)
  have hac : a ≠ c := by rintro rfl; contradiction
  obtain ⟨R,k,_,hR,haR,_,hs',hk'⟩ := hl
    ⟨hac,_,(hs _ hss).1,mem_insert_self _ _,mem_insert_of_mem hcs⟩
  have hsub := core_inclusion hd hr hq ha hc hs hk'
  have hbR := other_point hd hr hq ha hb hc he hm hs hk hk'
  have hfull := insert_subset hbR hsub
  have hq' := card_erase_add_one hc
  have hnb : b ∉ Q.erase c := fun h => hb (mem_erase.mp h).2
  have hsize := card_insert_of_notMem hnb
  have hlr := card_le_card hfull
  have hkr : r = k := by
    obtain ⟨t,_,ht,htc⟩ := exists_subsuperset_card_eq (empty_subset _) (by simp)
      (show r ≤ (Q.erase c).card by omega)
    obtain ⟨u,htu,hu,huc⟩ := exists_subsuperset_card_eq (ht.trans hsub)
      (show t.card ≤ k by omega) (by omega)
    have heq := hA.eq (hs t (mem_powersetCard.mpr ⟨ht.trans (erase_subset _ _),htc⟩)).1
      (hs' u (mem_powersetCard.mpr ⟨hu,huc⟩)).1 (insert_subset_insert a htu)
    have hh := congrArg Finset.card heq
    rw [card_insert_of_notMem (fun h => haR (hsub (ht h))),
      card_insert_of_notMem (fun h => haR (hu h))] at hh
    omega
  have hh := eq_of_subset_of_card_le hfull (by omega)
  rw [hh,hkr]
  exact hs'

theorem cover_from_links {n r d : ℕ} {𝒜 : Finset (Finset (Fin n))} {Q : Finset (Fin n)} {a b : Fin n}
    (hd : 1 ≤ d) (hr : d < r) (hq : Q.card = r + d) (ha : a ∉ Q)
    (hl : ∀ c ∈ Q, ∀ t ∈ (insert b (Q.erase c)).powersetCard r, insert a t ∈ 𝒜 ∧ insert c t ∈ 𝒜) :
    (insert a (insert b Q)).powersetCard (r+1) ⊆ 𝒜 := by
  intro s hs
  obtain ⟨hsu,hsc⟩ := mem_powersetCard.mp hs
  by_cases has : a ∈ s
  · have hx : ¬ Q ⊆ s := by
      intro h
      have h1 := card_le_card (insert_subset has h)
      rw [card_insert_of_notMem ha] at h1
      omega
    obtain ⟨c,hc,hcs⟩ := not_subset.mp hx
    have hsub : s.erase a ⊆ insert b (Q.erase c) := by
      intro z hz
      obtain ⟨hza,hzs⟩ := mem_erase.mp hz
      have h := hsu hzs
      simp only [mem_insert,mem_erase] at h ⊢
      grind
    have hcard : (s.erase a).card = r := by rw [card_erase_of_mem has,hsc]; omega
    have := (hl _ hc _ (mem_powersetCard.mpr ⟨hsub,hcard⟩)).1
    rwa [insert_erase has] at this
  · have hx : ∃ c ∈ Q, c ∈ s := by
      by_contra! h
      have hsub : s ⊆ {b} := by
        intro z hz
        have hh := hsu hz
        simp only [mem_insert,mem_singleton] at hh ⊢
        grind
      have hh := card_le_card hsub
      rw [card_singleton] at hh
      omega
    obtain ⟨c,hc,hcs⟩ := hx
    have hsub : s.erase c ⊆ insert b (Q.erase c) := by
      intro z hz
      obtain ⟨hzc,hzs⟩ := mem_erase.mp hz
      have h := hsu hzs
      simp only [mem_insert,mem_erase] at h ⊢
      grind
    have hcard : (s.erase c).card = r := by rw [card_erase_of_mem hcs,hsc]; omega
    have := (hl _ hc _ (mem_powersetCard.mpr ⟨hsub,hcard⟩)).2
    rwa [insert_erase hcs] at this

theorem star_layer {n d : ℕ} {𝒜 : Finset (Finset (Fin n))} {a b : Fin n}
    (hd : 1 ≤ d) (ha : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset (Fin n)))) (hv : 𝒜.vcDim ≤ d+1)
    (hm : ∀ u ∈ 𝒜, d+2 ≤ u.card) (he : a ≠ b ∧ ∃ u ∈ 𝒜, a ∈ u ∧ b ∈ u)
    (hl : ∀ b, (a ≠ b ∧ ∃ u ∈ 𝒜, a ∈ u ∧ b ∈ u) →
      ∃ (Q : Finset (Fin n)) (r : ℕ), d < r ∧ Q.card = r + d ∧ a ∉ Q ∧ b ∉ Q ∧
    (∀ t ∈ Q.powersetCard r, insert a t ∈ 𝒜 ∧ insert b t ∈ 𝒜) ∧
    (∀ t, a ∉ t → b ∉ t → insert a t ∈ shadow n (d+1) 𝒜 →
      insert b t ∈ shadow n (d+1) 𝒜 → t ⊆ Q)) : ∃ (Q : Finset (Fin n)) (r : ℕ), 𝒜 = Q.powersetCard r ∧ (d+1) < r ∧ Q.card = r + (d+1) := by
  obtain ⟨Q,r,hr,hq,haQ,hbQ,hs,hk⟩ := hl b he
  have habe : a ∉ insert b Q := by simp [he.1,haQ]
  have hsize : (insert a (insert b Q)).card = r+1+(d+1) := by
    rw [card_insert_of_notMem habe,card_insert_of_notMem hbQ,hq]
    omega
  refine ⟨insert a (insert b Q),r+1,?_,by omega,hsize⟩
  exact close_layer ha hv (by omega) hsize (cover_from_links hd hr hq haQ
    (fun c hc => transfer_link hd hr hq haQ hbQ hc ha he hm hs hk (hl c)))

/-! A one-vertex average suffices under dimension induction -/

theorem saturated_link {n d : ℕ} {𝒜 D K : Finset (Finset (Fin n))} {a b : Fin n}
    (hd : 1 ≤ d) (hA : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset (Fin n)))) (hv : 𝒜.vcDim ≤ d+1)
    (hm : ∀ u ∈ 𝒜, d+2 ≤ u.card) (he : a ≠ b ∧ ∃ u ∈ 𝒜, a ∈ u ∧ b ∈ u)
    (ih : ∀ D : Finset (Finset (Fin n)), ∀ a b, a ≠ b → (∀ T, T ∈ D ↔ a ∉ T ∧ b ∉ T ∧ insert a T ∈ 𝒜 ∧ insert b T ∈ 𝒜) →
      D.Nonempty → IsAntichain (· ⊆ ·) (D : Set (Finset (Fin n))) →
      D.vcDim ≤ d → (∀ u ∈ D, d + 1 ≤ u.card) →
      D.card ≤ (shadow n d D).card ∧
      (D.card = (shadow n d D).card ↔ ∃ (Q : Finset (Fin n)) (r : ℕ), D = Q.powersetCard r ∧ d < r ∧ Q.card = r + d))
    (hD : ∀ T, T ∈ D ↔ a ∉ T ∧ b ∉ T ∧ insert a T ∈ 𝒜 ∧ insert b T ∈ 𝒜) (hK : ∀ T, T ∈ K ↔ a ∉ T ∧ b ∉ T ∧ insert a T ∈ shadow n (d+1) 𝒜 ∧ insert b T ∈ shadow n (d+1) 𝒜) :
    D.card ≤ K.card ∧ (K.card ≤ D.card →
      ∃ (Q : Finset (Fin n)) (r : ℕ), d < r ∧ Q.card = r + d ∧ a ∉ Q ∧ b ∉ Q ∧
    (∀ t ∈ Q.powersetCard r, insert a t ∈ 𝒜 ∧ insert b t ∈ 𝒜) ∧
    (∀ t, a ∉ t → b ∉ t → insert a t ∈ shadow n (d+1) 𝒜 →
      insert b t ∈ shadow n (d+1) 𝒜 → t ⊆ Q)) := by
  obtain ⟨E,hE,_,hEv,hEa⟩ := swap_info hA he.1
  have heq : E = D := by ext t; rw [hE,hD]
  subst E
  have hkn := swap_shadow_nonempty hK he hm
  rcases eq_empty_or_nonempty D with h|hne
  · have h1 := card_pos.mpr hkn
    have h0 : D.card = 0 := by simp [h]
    exact ⟨by omega,fun h' => False.elim (by omega)⟩
  have hmin := swap_min hD hm
  obtain ⟨hle,hiff⟩ := ih D a b he.1 hD hne hEa (hEv d hv) hmin
  have hs := swap_sh_sub hD hK
  have hsk := card_le_card hs
  refine ⟨hle.trans hsk,fun hkd => ?_⟩
  have hKe := eq_of_subset_of_card_le hs (hkd.trans hle)
  obtain ⟨Q,r,hDQ,hr,hq⟩ := hiff.mp (Nat.le_antisymm hle (hsk.trans hkd))
  have hKQ : K = Q.powersetCard d := by
    rw [← hKe,hDQ,full_layer_shadow Q hr.le (by omega)]
  have hav : ∀ z ∈ Q, z ≠ a ∧ z ≠ b := by
    intro z hz
    obtain ⟨s,hs,hzs⟩ := grow_point hz hd (by omega)
    rw [← hKQ] at hs
    obtain ⟨ha,hb,_⟩ := (hK _).mp hs
    exact ⟨by rintro rfl; contradiction,by rintro rfl; contradiction⟩
  refine ⟨Q,r,hr,hq,fun h => (hav a h).1 rfl,fun h => (hav b h).2 rfl,?_,?_⟩
  · intro t ht
    rw [← hDQ] at ht
    exact ((hD _).mp ht).2.2
  · intro t hat hbt ht ht'
    have hk := (hK _).mpr ⟨hat,hbt,ht,ht'⟩
    rw [hKQ] at hk
    exact (mem_powersetCard.mp hk).1

theorem pair_comparison {n d : ℕ} {𝒜 : Finset (Finset (Fin n))} {a b : Fin n}
    (hd : 1 ≤ d) (ha : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset (Fin n)))) (hv : 𝒜.vcDim ≤ d+1)
    (hm : ∀ u ∈ 𝒜, d+2 ≤ u.card) (he : a ≠ b ∧ ∃ u ∈ 𝒜, a ∈ u ∧ b ∈ u)
    (ih : ∀ D : Finset (Finset (Fin n)), ∀ a b, a ≠ b → (∀ T, T ∈ D ↔ a ∉ T ∧ b ∉ T ∧ insert a T ∈ 𝒜 ∧ insert b T ∈ 𝒜) →
      D.Nonempty → IsAntichain (· ⊆ ·) (D : Set (Finset (Fin n))) →
      D.vcDim ≤ d → (∀ u ∈ D, d + 1 ≤ u.card) →
      D.card ≤ (shadow n d D).card ∧
      (D.card = (shadow n d D).card ↔ ∃ (Q : Finset (Fin n)) (r : ℕ), D = Q.powersetCard r ∧ d < r ∧ Q.card = r + d))
    (hl : (shadow n (d+1) 𝒜).card ≤ 𝒜.card) :
    ((shadow n (d+1) 𝒜).image (fun u => (u.erase a).erase b)).card ≤ (𝒜.image (fun u => (u.erase a).erase b)).card ∧
    ((𝒜.image (fun u => (u.erase a).erase b)).card ≤ ((shadow n (d+1) 𝒜).image (fun u => (u.erase a).erase b)).card →
      ∃ (Q : Finset (Fin n)) (r : ℕ), d < r ∧ Q.card = r + d ∧ a ∉ Q ∧ b ∉ Q ∧
    (∀ t ∈ Q.powersetCard r, insert a t ∈ 𝒜 ∧ insert b t ∈ 𝒜) ∧
    (∀ t, a ∉ t → b ∉ t → insert a t ∈ shadow n (d+1) 𝒜 →
      insert b t ∈ shadow n (d+1) 𝒜 → t ⊆ Q)) := by
  obtain ⟨D,hD,h1,_⟩ := swap_info ha he.1
  obtain ⟨K,hK,h2,_⟩ := swap_info (sh_anti (d := d+1) 𝒜) he.1
  obtain ⟨h3,h4⟩ := saturated_link hd ha hv hm he ih hD hK
  exact ⟨by omega,fun h => h4 (by omega)⟩

theorem star_bound {n d : ℕ} {𝒜 : Finset (Finset (Fin n))}
    (hd : 1 ≤ d) (ha : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset (Fin n)))) (hv : 𝒜.vcDim ≤ d+1)
    (hm : ∀ u ∈ 𝒜, d+2 ≤ u.card) (ih : ∀ D : Finset (Finset (Fin n)), ∀ a b, a ≠ b → (∀ T, T ∈ D ↔ a ∉ T ∧ b ∉ T ∧ insert a T ∈ 𝒜 ∧ insert b T ∈ 𝒜) →
      D.Nonempty → IsAntichain (· ⊆ ·) (D : Set (Finset (Fin n))) →
      D.vcDim ≤ d → (∀ u ∈ D, d + 1 ≤ u.card) →
      D.card ≤ (shadow n d D).card ∧
      (D.card = (shadow n d D).card ↔ ∃ (Q : Finset (Fin n)) (r : ℕ), D = Q.powersetCard r ∧ d < r ∧ Q.card = r + d))
    (havg : ∃ (a : Fin n) (B : Finset (Fin n)), B.Nonempty ∧
    (∀ b, b ∈ B ↔ a ≠ b ∧ ∃ u ∈ 𝒜, a ∈ u ∧ b ∈ u) ∧
    (∑ b ∈ B, (𝒜.image (fun u => (u.erase a).erase b)).card) ≤
      ∑ b ∈ B, ((shadow n (d+1) 𝒜).image (fun u => (u.erase a).erase b)).card) :
    𝒜.card ≤ (shadow n (d+1) 𝒜).card ∧
      (𝒜.card = (shadow n (d+1) 𝒜).card ↔ ∃ (Q : Finset (Fin n)) (r : ℕ), 𝒜 = Q.powersetCard r ∧ (d+1) < r ∧ Q.card = r + (d+1)) := by
  rcases lt_or_ge 𝒜.card (shadow n (d+1) 𝒜).card with h|h
  · exact ⟨h.le,fun he => False.elim (h.ne he),equal_of_layer⟩
  obtain ⟨a,B,⟨b,hb⟩,he,havg⟩ := havg
  have hh := star_layer hd ha hv hm ((he _).mp hb) (by
    intro c hc
    apply (pair_comparison hd ha hv hm hc ih h).2
    by_contra! hlt
    exact havg.not_gt (sum_lt_sum
      (fun u hu => (pair_comparison hd ha hv hm ((he u).mp hu) ih h).1)
      ⟨c,(he _).mpr hc,hlt⟩))
  exact ⟨(equal_of_layer hh).le,fun _ => hh,equal_of_layer⟩

theorem pointwise_to_star {n d : ℕ} {𝒜 : Finset (Finset (Fin n))}
    (hne : 𝒜.Nonempty) (hm : ∀ u ∈ 𝒜, 2 ≤ u.card)
    (hb : ∀ a b, (a ≠ b ∧ ∃ u ∈ 𝒜, a ∈ u ∧ b ∈ u) →
      (𝒜.image (fun u => (u.erase a).erase b)).card ≤ ((shadow n d 𝒜).image (fun u => (u.erase a).erase b)).card) :
    ∃ (a : Fin n) (B : Finset (Fin n)), B.Nonempty ∧
    (∀ b, b ∈ B ↔ a ≠ b ∧ ∃ u ∈ 𝒜, a ∈ u ∧ b ∈ u) ∧
    (∑ b ∈ B, (𝒜.image (fun u => (u.erase a).erase b)).card) ≤
      ∑ b ∈ B, ((shadow n d 𝒜).image (fun u => (u.erase a).erase b)).card := by
  obtain ⟨a,b,he⟩ := has_edge hne hm
  obtain ⟨B,hB⟩ := neighbors 𝒜 a
  have hB' : ∀ c, c ∈ B ↔ a ≠ c ∧ ∃ u ∈ 𝒜, a ∈ u ∧ c ∈ u := by
    intro c
    rw [hB,ne_comm]
  exact ⟨a,B,⟨b,(hB' _).mpr he⟩,hB',sum_le_sum (fun c hc => hb _ _ ((hB' _).mp hc))⟩

theorem two_all {n : ℕ} {𝒜 : Finset (Finset (Fin n))}
    (hne : 𝒜.Nonempty) (ha : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset (Fin n)))) (hv : 𝒜.vcDim ≤ 2)
    (hm : ∀ u ∈ 𝒜, 3 ≤ u.card) : 𝒜.card ≤ (shadow n 2 𝒜).card ∧
      (𝒜.card = (shadow n 2 𝒜).card ↔ ∃ (Q : Finset (Fin n)) (r : ℕ), 𝒜 = Q.powersetCard r ∧ 2 < r ∧ Q.card = r + 2) := by
  exact star_bound (d := 1) (by decide) ha hv hm (fun _ _ _ _ _ => one_all)
    (pointwise_to_star hne (fun u hu => Nat.le_trans (by decide) (hm u hu))
      (fun _ _ he => pair_two ha hv hm he))

end ZShadow

theorem step_two_sizes : OMA.R_antichain_shadow_bounded_vc_dimension_c2_R2.H2 := by
  intro n d hd hd2 𝒜 hne hanti hvc hsize _ hnon
  have hfull : 𝒜.card ≤ (shadow n d 𝒜).card ∧
      (𝒜.card = (shadow n d 𝒜).card ↔
        ∃ (Q : Finset (Fin n)) (r : ℕ), 𝒜 = Q.powersetCard r ∧ d < r ∧ Q.card = r + d) := by
    have hcase : d = 1 ∨ d = 2 := by omega
    rcases hcase with rfl | rfl
    · exact ZShadow.one_all hne hanti hvc hsize
    · exact ZShadow.two_all hne hanti hvc hsize
  obtain ⟨hle, hiff⟩ := hfull
  refine lt_of_le_of_ne hle (fun heq => ?_)
  obtain ⟨Q, r, hQ, _, _⟩ := hiff.mp heq
  obtain ⟨A, hA, B, hB, hAB⟩ := hnon
  rw [hQ] at hA hB
  exact hAB (((Finset.mem_powersetCard.mp hA).2).trans ((Finset.mem_powersetCard.mp hB).2).symm)

end OMA.R2Steps

theorem OMA.solution : OMA.R_antichain_shadow_bounded_vc_dimension_c2_R2.H2 := OMA.R2Steps.step_two_sizes

import OMAStatements.S_mo_437709_c2

open Finset
open scoped Classical
namespace PairCount
variable {α : Type} (F : Finset (Set α))

noncomputable def hits := F.offDiag.filter (fun p => (p.1 ∩ p.2).Nonempty)
noncomputable def misses := F.offDiag.filter (fun p => ¬ (p.1 ∩ p.2).Nonempty)
noncomputable def up := (hits F).filter (fun p => p.1 ⊆ p.2)
noncomputable def rest := (hits F).filter (fun p => ¬ p.1 ⊆ p.2)
noncomputable def cross := (rest F).filter (fun p => ¬ p.2 ⊆ p.1)

lemma splitCount :
    (hits F).card + (misses F).card = F.offDiag.card ∧
    (up F).card + (rest F).card = (hits F).card ∧
    (rest F).card = (up F).card + (cross F).card := by
  refine ⟨card_filter_add_card_filter_not _, card_filter_add_card_filter_not _, ?_⟩
  have e : ((rest F).filter (fun p => p.2 ⊆ p.1)).card = (up F).card := by
    apply card_bij (fun p _ => p.swap)
    · rintro ⟨a,b⟩ h
      simp only [rest, up, hits, mem_filter, mem_offDiag, Prod.swap_prod_mk] at *
      exact ⟨⟨⟨h.1.1.1.2.1,h.1.1.1.1,h.1.1.1.2.2.symm⟩,
        by rw [Set.inter_comm]; exact h.1.1.2⟩,h.2⟩
    · exact fun _ _ _ _ h => Prod.swap_injective h
    · rintro ⟨a,b⟩ h
      refine ⟨(b,a), ?_, rfl⟩
      simp only [rest, up, hits, mem_filter, mem_offDiag] at *
      exact ⟨⟨⟨⟨h.1.1.2.1,h.1.1.1,h.1.1.2.2.symm⟩,
        by rw [Set.inter_comm]; exact h.1.2⟩,
        fun t => h.1.1.2.2 (Set.Subset.antisymm h.2 t)⟩,h.2⟩
  rw [← e]
  exact (card_filter_add_card_filter_not _).symm

lemma cancelUnion {a b c : Set α} (hb : ¬ (a ∩ b).Nonempty)
    (hc : ¬ (a ∩ c).Nonempty) (e : a ∪ b = a ∪ c) : b = c := by
  ext x
  have h := Set.ext_iff.mp e x
  simp only [Set.mem_union] at h
  exact ⟨fun t => (h.mp (.inr t)).resolve_left (fun u => hb ⟨x,u,t⟩),
    fun t => (h.mpr (.inr t)).resolve_left (fun u => hc ⟨x,u,t⟩)⟩

lemma base (hu : ∀ a ∈ F, ∀ b ∈ F, a ∪ b ∈ F) (hn : ∅ ∉ F) :
    (misses F).card ≤ (up F).card := by
  apply card_le_card_of_injOn (fun p => (p.1, p.1 ∪ p.2))
  · rintro ⟨a,b⟩ h
    simp only [Finset.mem_coe, misses, up, hits, mem_filter, mem_offDiag] at *
    obtain ⟨⟨ha,hb,_⟩,hd⟩ := h
    obtain ⟨x,hx⟩ := Set.nonempty_iff_ne_empty.mpr (show a ≠ ∅ by rintro rfl; contradiction)
    obtain ⟨y,hy⟩ := Set.nonempty_iff_ne_empty.mpr (show b ≠ ∅ by rintro rfl; contradiction)
    refine ⟨⟨⟨ha,hu a ha b hb,fun e => hd ⟨y,?_,hy⟩⟩,⟨x,hx,Or.inl hx⟩⟩,Set.subset_union_left⟩
    exact Set.ext_iff.mp e y |>.mpr (Or.inr hy)
  · rintro ⟨a,b⟩ h ⟨c,d⟩ k e
    simp only [Finset.mem_coe, misses, mem_filter, Prod.mk.injEq] at h k e
    obtain ⟨rfl,e⟩ := e
    rw [cancelUnion h.2 k.2 e]

noncomputable def neighbors (a : Set α) := F.filter (fun b => ¬ (a ∩ b).Nonempty)

lemma extra (hu : ∀ a ∈ F, ∀ b ∈ F, a ∪ b ∈ F) (hn : ∅ ∉ F)
    (a : Set α) (ha : a ∈ F) :
    (neighbors F a).offDiag.card ≤ 3 * (cross F).card := by
  let G := neighbors F a
  have gu : ∀ b ∈ G, ∀ c ∈ G, b ∪ c ∈ G := by
    intro b hb c hc
    obtain ⟨hb,db⟩ := mem_filter.mp hb
    obtain ⟨hc,dc⟩ := mem_filter.mp hc
    refine mem_filter.mpr ⟨hu b hb c hc, ?_⟩
    rintro ⟨x,hx,hbc⟩
    exact Or.elim hbc (fun h => db ⟨x,hx,h⟩) (fun h => dc ⟨x,hx,h⟩)
  have gn : ∅ ∉ G := fun h => hn (mem_filter.mp h).1
  have inj : (rest G).card ≤ (cross F).card := by
    apply card_le_card_of_injOn (fun p => (p.1, a ∪ p.2))
    · rintro ⟨b,c⟩ h
      simp only [Finset.mem_coe, cross, rest, hits, mem_filter, mem_offDiag, G, neighbors] at h ⊢
      obtain ⟨⟨⟨⟨hb,db⟩,⟨hc,_⟩,_⟩,⟨x,xb,xc⟩⟩,ns⟩ := h
      obtain ⟨y,ya⟩ := Set.nonempty_iff_ne_empty.mpr (show a ≠ ∅ by rintro rfl; contradiction)
      have nr : ¬ a ∪ c ⊆ b := fun s => db ⟨y,ya,s (Or.inl ya)⟩
      refine ⟨⟨⟨⟨hb,hu a ha c hc,fun e => nr (le_of_eq e.symm)⟩,
        ⟨x,xb,Or.inr xc⟩⟩,fun s => ns ?_⟩,nr⟩
      intro z zb
      exact Or.resolve_left (s zb) (fun za => db ⟨z,za,zb⟩)
    · rintro ⟨b,c⟩ h ⟨d,e⟩ k eq
      simp only [Finset.mem_coe, rest, hits, mem_filter, mem_offDiag, G, neighbors, Prod.mk.injEq] at h k eq
      obtain ⟨rfl,eq⟩ := eq
      rw [cancelUnion h.1.1.2.1.2 k.1.1.2.1.2 eq]
  have := base G gu gn
  obtain ⟨s1,s2,s3⟩ := splitCount G
  change G.offDiag.card ≤ _
  omega

lemma total : F.offDiag.card + F.card = F.card * F.card := by
  have e : F.offDiag ∪ F.diag = F ×ˢ F := by
    ext ⟨a,b⟩
    simp only [mem_union, mem_offDiag, mem_diag, mem_product]
    grind
  have d : Disjoint F.offDiag F.diag := by
    rw [disjoint_left]
    simp only [mem_offDiag, mem_diag]
    grind
  have t := card_union_of_disjoint d
  rw [e, card_product] at t
  simpa using t.symm

lemma small (h : ∀ a ∈ F, 4 * (neighbors F a).card < F.card) :
    4 * (misses F).card ≤ F.offDiag.card := by
  let T := fun a => (neighbors F a).image (fun b => (a,b))
  have sub : misses F ⊆ F.biUnion T := by
    rintro ⟨a,b⟩ p
    simp only [misses, mem_filter, mem_offDiag] at p
    exact mem_biUnion.mpr ⟨a,p.1.1,mem_image.mpr ⟨b,mem_filter.mpr ⟨p.1.2.1,p.2⟩,rfl⟩⟩
  have bound := (card_le_card sub).trans card_biUnion_le
  have s : 4 * (∑ a ∈ F, (T a).card) + F.card ≤ F.card * F.card := by
    calc
      _ = ∑ a ∈ F, (4 * (T a).card + 1) := by simp [sum_add_distrib, mul_sum]
      _ ≤ ∑ _a ∈ F, F.card := by
        apply sum_le_sum
        intro a ha
        have t : (T a).card ≤ (neighbors F a).card := card_image_le
        specialize h a ha
        omega
      _ = _ := by simp
  have := total F
  omega
end PairCount

open PairCount
theorem OMA.solution : type_of% @OMA.S_mo_437709_c2.main := by
  intro α F hu hn hn8
  change 193 * F.offDiag.card ≤ 288 * (hits F).card
  obtain ⟨s1,s2,s3⟩ := splitCount F
  have b := base F hu hn
  by_cases h : ∀ a ∈ F, 4 * (neighbors F a).card < F.card
  · have := small F h
    omega
  push Not at h
  obtain ⟨a,ha,h⟩ := h
  have t := extra F hu hn a ha
  have tf := total F
  have tg := total (neighbors F a)
  have m : 2 ≤ (neighbors F a).card := by omega
  have sq := Nat.mul_le_mul h h
  have mm := Nat.mul_le_mul_right (neighbors F a).card m
  nlinarith

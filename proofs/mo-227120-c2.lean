import OMAStatements.S_mo_227120_c2

open OMA.S_mo_227120_c2 Finset

variable {A B : Type} [DecidableEq A] [DecidableEq B]
  {p : Finset (A × B)} {s : Finset (Finset (A × B))}

private theorem inBlock (f : ↥p → ↥p) (i : ↥p) (z : A × B) :
    z ∈ block p f i ↔ ∃ j : ↥p, f j = f i ∧ j.val = z := by
  simp only [block, mem_image, mem_filter, mem_attach, true_and]

private theorem sound (f : ↥p → ↥p) (hf : passes p f) :
    isPartition p (parts p f) := by
  refine ⟨?_, ?_, ?_⟩
  · ext z
    rw [mem_biUnion]
    constructor
    · rintro ⟨r, hr, hz⟩
      obtain ⟨i, _, rfl⟩ := mem_image.mp hr
      obtain ⟨j, _, rfl⟩ := (inBlock f i z).mp hz
      exact j.property
    · intro hz
      let i : ↥p := ⟨z, hz⟩
      exact ⟨block p f i, mem_image_of_mem _ (mem_attach p i),
        (inBlock f i z).mpr ⟨i, rfl, rfl⟩⟩
  · intro r hr
    refine ⟨?_, _, _, hf r hr⟩
    obtain ⟨i, _, rfl⟩ := mem_image.mp hr
    exact ⟨i.val, (inBlock f i _).mpr ⟨i, rfl, rfl⟩⟩
  · intro r hr t ht hne
    obtain ⟨i, _, rfl⟩ := mem_image.mp hr
    obtain ⟨k, _, rfl⟩ := mem_image.mp ht
    apply disjoint_left.mpr
    intro z hi hk
    obtain ⟨j, hj, rfl⟩ := (inBlock f i z).mp hi
    obtain ⟨l, hl, he⟩ := (inBlock f k _).mp hk
    have : l = j := Subtype.ext he
    subst l
    apply hne
    unfold block
    rw [← hj, ← hl]

private theorem complete (hs : isPartition p s) : s ∈ candidates p := by
  -- Pick a containing part and a point in it as the label of each point.
  have cover (i : ↥p) : ∃ r ∈ s, i.val ∈ r := by
    have hi : i.val ∈ s.biUnion id := by rw [hs.1]; exact i.property
    exact mem_biUnion.mp hi
  choose g hg using cover
  have uniq {r t : Finset (A × B)} (hr : r ∈ s) (ht : t ∈ s)
      {z : A × B} (h : z ∈ r) (k : z ∈ t) : r = t := by
    by_contra ne
    exact disjoint_left.mp (hs.2.2 r hr t ht ne) h k
  have inside {r : Finset (A × B)} (hr : r ∈ s) {z : A × B} (hz : z ∈ r) :
      z ∈ p := by
    rw [← hs.1]
    exact mem_biUnion.mpr ⟨r, hr, hz⟩
  have reps (r : ↥s) : ∃ i : ↥p, i.val ∈ r.val := by
    obtain ⟨z, hz⟩ := (hs.2.1 _ r.property).1
    exact ⟨⟨z, inside r.property hz⟩, hz⟩
  choose rep hrep using reps
  let f (i : ↥p) := rep ⟨g i, (hg i).1⟩
  have hit (i : ↥p) : (f i).val ∈ g i := hrep ⟨_, (hg i).1⟩
  have fiber (i : ↥p) : block p f i = g i := by
    ext z
    rw [inBlock]
    constructor
    · rintro ⟨j, hj, rfl⟩
      have h := hit j
      rw [hj] at h
      rw [← uniq (hg j).1 (hg i).1 h (hit i)]
      exact (hg j).2
    · intro hz
      let j : ↥p := ⟨z, inside (hg i).1 hz⟩
      refine ⟨j, congrArg rep (Subtype.ext ?_), rfl⟩
      exact uniq (hg j).1 (hg i).1 (hg j).2 hz
  have eq : parts p f = s := by
    ext r
    rw [parts, mem_image]
    constructor
    · rintro ⟨i, _, rfl⟩
      rw [fiber]
      exact (hg i).1
    · intro hr
      let i := rep ⟨r, hr⟩
      exact ⟨i, mem_attach _ _, (fiber i).trans
        (uniq (hg i).1 hr (hg i).2 (hrep ⟨r, hr⟩))⟩
  refine mem_image.mpr ⟨f, mem_filter.mpr ⟨mem_univ _, ?_⟩, eq⟩
  unfold passes
  rw [eq]
  intro r hr
  obtain ⟨_, x, y, rfl⟩ := hs.2.1 r hr
  ext z
  constructor
  · intro hz
    exact mem_product.mpr ⟨mem_image_of_mem _ hz, mem_image_of_mem _ hz⟩
  · intro hz
    obtain ⟨h₁, h₂⟩ := mem_product.mp hz
    obtain ⟨u, hu, eu⟩ := mem_image.mp h₁
    obtain ⟨v, hv, ev⟩ := mem_image.mp h₂
    exact mem_product.mpr ⟨eu ▸ (mem_product.mp hu).1, ev ▸ (mem_product.mp hv).2⟩

private theorem good : s ∈ candidates p ↔ isPartition p s := by
  refine ⟨?_, complete⟩
  intro hs
  obtain ⟨f, hf, rfl⟩ := mem_image.mp hs
  exact sound f (mem_filter.mp hf).2

theorem OMA.solution : type_of% @OMA.S_mo_227120_c2.main := by
  intro X Y _ _ p
  have h : (candidates p).Nonempty := by
    refine ⟨parts p id, mem_image.mpr ⟨id, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩⟩
    intro r hr
    obtain ⟨i, _, rfl⟩ := mem_image.mp hr
    have hi : block p id i = {i.val} := by
      ext z
      simp [inBlock, eq_comm]
    rw [hi]
    simp
  refine ⟨by simp [labels], ?_⟩
  unfold solve
  dsimp only
  rw [dif_pos h]
  obtain ⟨u, hu, he⟩ := mem_image.mp (min'_mem _ (h.image Finset.card))
  refine ⟨⟨u, mem_filter.mpr ⟨hu, he⟩⟩, ?_⟩
  intro s
  rw [mem_filter, good]
  refine and_congr_right fun hs => ⟨?_, ?_⟩
  · intro e t ht
    rw [e]
    exact min'_le _ _ (mem_image_of_mem Finset.card (good.mpr ht))
  · intro best
    exact le_antisymm ((best u (good.mp hu)).trans_eq he)
      (min'_le _ _ (mem_image_of_mem Finset.card (good.mpr hs)))

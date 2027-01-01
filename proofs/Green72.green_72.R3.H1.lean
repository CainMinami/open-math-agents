import OMAReductions.R_Green72_green_72_R3

-- Step Green72.green_72.R3.H1 (two-factor decomposition of a 2-regular bipartite set, via Hall)
-- Credit: @marcellantal

theorem OMA.solution : OMA.R_Green72_green_72_R3.H1 := by
  classical
  intro N s hrow hcol
  let t : Fin N → Finset (Fin N) := fun x => Finset.univ.filter (fun y => (x, y) ∈ s)
  have hmt : ∀ x y, y ∈ t x ↔ (x, y) ∈ s := by intro x y; simp [t]
  have ht : ∀ x, (t x).card = 2 := by
    intro x
    rw [← hrow x]
    refine Finset.card_bij (fun y _ => (x, y)) ?_ ?_ ?_
    · intro y hy
      exact Finset.mem_filter.mpr ⟨(hmt x y).mp hy, rfl⟩
    · intro a _ b _ h
      exact (Prod.mk.inj h).2
    · rintro ⟨a, b⟩ h
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp h
      have h2' : a = x := h2
      subst h2'
      exact ⟨b, (hmt _ b).mpr h1, rfl⟩
  have hu : ∀ y, (Finset.univ.filter (fun x => (x, y) ∈ s)).card = 2 := by
    intro y
    rw [← hcol y]
    refine Finset.card_bij (fun x _ => (x, y)) ?_ ?_ ?_
    · intro x hx
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).2, rfl⟩
    · intro a _ b _ h
      exact (Prod.mk.inj h).1
    · rintro ⟨a, b⟩ h
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp h
      have h2' : b = y := h2
      subst h2'
      exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, rfl⟩
  have hall : ∀ A : Finset (Fin N), A.card ≤ (A.biUnion t).card := by
    intro A
    have h := Finset.card_mul_le_card_mul (s := A) (t := A.biUnion t)
      (fun x y => (x, y) ∈ s) (m := 2) (n := 2)
      (by
        intro x hx
        rw [← ht x]
        apply Finset.card_le_card
        intro y hy
        exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨x, hx, hy⟩, (hmt x y).mp hy⟩)
      (by
        intro y _
        rw [← hu y]
        apply Finset.card_le_card
        intro x hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩)
    omega
  obtain ⟨f, hf, hft⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hall
  have hex : ∀ x, ∃ y, f x ≠ y ∧ t x = {f x, y} := by
    intro x
    obtain ⟨a, b, hab, htab⟩ := Finset.card_eq_two.mp (ht x)
    have hm := hft x
    rw [htab] at hm
    rcases Finset.mem_insert.mp hm with h | h
    · exact ⟨b, by rw [h]; exact hab, by rw [htab, h]⟩
    · have h' := Finset.mem_singleton.mp h
      exact ⟨a, by rw [h']; exact hab.symm, by rw [htab, h', Finset.pair_comm]⟩
  choose g hfg htg using hex
  have hsurj : Function.Surjective f := Finite.injective_iff_surjective.mp hf
  have hg : Function.Injective g := by
    intro x x' hxx
    by_contra hne
    obtain ⟨z, hz⟩ := hsurj (g x)
    have hzx : z ≠ x := by rintro rfl; exact hfg _ hz
    have hzx' : z ≠ x' := by rintro rfl; exact hfg _ (hz.trans hxx)
    have hsub : ({z, x, x'} : Finset (Fin N)) ⊆
        Finset.univ.filter (fun w => (w, g x) ∈ s) := by
      intro w hw
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · rw [← hz]; exact (hmt _ _).mp (hft _)
      · exact (hmt _ _).mp (by rw [htg]; simp)
      · rw [hxx]; exact (hmt _ _).mp (by rw [htg]; simp)
    have hc := Finset.card_le_card hsub
    rw [hu, Finset.card_eq_three.mpr ⟨z, x, x', hzx, hzx', hne, rfl⟩] at hc
    omega
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf),
    Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg), ?_, ?_⟩
  · intro x; exact hfg x
  · intro x y
    rw [← hmt, htg]
    simp

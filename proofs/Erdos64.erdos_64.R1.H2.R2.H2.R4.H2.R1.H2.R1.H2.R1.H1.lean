import OMAReductions.R_Erdos64_erdos_64_R1_H2_R2_H2_R4_H2_R1_H2_R1_H2_R1

open SimpleGraph

private theorem card_ge_thirteen_of_four_reg_two_tri
    {W : Type} (H : SimpleGraph W) [Fintype W] [DecidableRel H.Adj]
    (hdeg : ∀ v, H.degree v = 4)
    (hc4 : ∀ a x b y, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y)
    (htwo : ∃ v a b c d, H.Adj v a ∧ H.Adj v b ∧ H.Adj a b ∧ H.Adj v c ∧ H.Adj v d ∧ H.Adj c d ∧
      c ≠ a ∧ c ≠ b) :
    13 ≤ Fintype.card W := by
  classical
  rcases htwo with ⟨x, a, b, c, d, hxa, hxb, hab, hxc, hxd, hcd, hca, hcb⟩
  have hax : a ≠ x := hxa.ne'
  have hbx : b ≠ x := hxb.ne'
  have hcx : c ≠ x := hxc.ne'
  have hdx : d ≠ x := hxd.ne'
  have hab' : a ≠ b := hab.ne
  have hcd' : c ≠ d := hcd.ne
  have hda : d ≠ a := by
    rintro rfl
    rcases hc4 x b d c hxb hab.symm hcd.symm hxc.symm with h | h
    · exact hdx.symm h
    · exact hcb h.symm
  have hdb : d ≠ b := by
    rintro rfl
    rcases hc4 x a d c hxa hab hcd.symm hxc.symm with h | h
    · exact hdx.symm h
    · exact hca h.symm
  have hnac : ¬ H.Adj a c := fun h => by
    rcases hc4 x b a c hxb hab.symm h hxc.symm with rfl | rfl
    · exact hax rfl
    · exact hcb rfl
  have hnad : ¬ H.Adj a d := fun h => by
    rcases hc4 x b a d hxb hab.symm h hxd.symm with rfl | rfl
    · exact hax rfl
    · exact hdb rfl
  have hnbc : ¬ H.Adj b c := fun h => by
    rcases hc4 x a b c hxa hab h hxc.symm with rfl | rfl
    · exact hbx rfl
    · exact hca rfl
  have hnbd : ¬ H.Adj b d := fun h => by
    rcases hc4 x a b d hxa hab h hxd.symm with rfl | rfl
    · exact hbx rfl
    · exact hda rfl
  let S0 : Finset W := {x, a, b, c, d}
  have hS0 : S0.card = 5 := by
    simp only [S0]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hcd']
    · simp [hcb.symm, hdb.symm]
    · simp [hab', hca.symm, hda.symm]
    · simp [hax.symm, hbx.symm, hcx.symm, hdx.symm]
  let Ea : Finset W := H.neighborFinset a \ S0
  let Eb : Finset W := H.neighborFinset b \ S0
  let Ec : Finset W := H.neighborFinset c \ S0
  let Ed : Finset W := H.neighborFinset d \ S0
  have hEa : Ea.card = 2 := by
    have hinter : S0 ∩ H.neighborFinset a = {x, b} := by
      ext w
      simp only [Finset.mem_inter, S0, Finset.mem_insert, Finset.mem_singleton,
        SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl | rfl, hwa⟩
        · exact Or.inl rfl
        · exact absurd hwa (H.loopless.irrefl _)
        · exact Or.inr rfl
        · exact absurd hwa hnac
        · exact absurd hwa hnad
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, hxa.symm⟩
        · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hab⟩
    change (H.neighborFinset a \ S0).card = 2
    rw [Finset.card_sdiff, hinter, Finset.card_pair hbx.symm,
      H.card_neighborFinset_eq_degree, hdeg a]
  have hEb : Eb.card = 2 := by
    have hinter : S0 ∩ H.neighborFinset b = {x, a} := by
      ext w
      simp only [Finset.mem_inter, S0, Finset.mem_insert, Finset.mem_singleton,
        SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl | rfl, hwb⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd hwb (H.loopless.irrefl _)
        · exact absurd hwb hnbc
        · exact absurd hwb hnbd
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, hxb.symm⟩
        · exact ⟨Or.inr (Or.inl rfl), hab.symm⟩
    change (H.neighborFinset b \ S0).card = 2
    rw [Finset.card_sdiff, hinter, Finset.card_pair hax.symm,
      H.card_neighborFinset_eq_degree, hdeg b]
  have hEc : Ec.card = 2 := by
    have hinter : S0 ∩ H.neighborFinset c = {x, d} := by
      ext w
      simp only [Finset.mem_inter, S0, Finset.mem_insert, Finset.mem_singleton,
        SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl | rfl, hwc⟩
        · exact Or.inl rfl
        · exact absurd hwc.symm hnac
        · exact absurd hwc.symm hnbc
        · exact absurd hwc (H.loopless.irrefl _)
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, hxc.symm⟩
        · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr rfl))), hcd⟩
    change (H.neighborFinset c \ S0).card = 2
    rw [Finset.card_sdiff, hinter, Finset.card_pair hdx.symm,
      H.card_neighborFinset_eq_degree, hdeg c]
  have hEd : Ed.card = 2 := by
    have hinter : S0 ∩ H.neighborFinset d = {x, c} := by
      ext w
      simp only [Finset.mem_inter, S0, Finset.mem_insert, Finset.mem_singleton,
        SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl | rfl, hwd⟩
        · exact Or.inl rfl
        · exact absurd hwd.symm hnad
        · exact absurd hwd.symm hnbd
        · exact Or.inr rfl
        · exact absurd hwd (H.loopless.irrefl _)
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, hxd.symm⟩
        · exact ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), hcd.symm⟩
    change (H.neighborFinset d \ S0).card = 2
    rw [Finset.card_sdiff, hinter, Finset.card_pair hcx.symm,
      H.card_neighborFinset_eq_degree, hdeg d]
  have hdisj : ∀ {u v : W}, H.Adj x u → H.Adj x v → u ≠ v →
      Disjoint (H.neighborFinset u \ S0) (H.neighborFinset v \ S0) := by
    intro u v hxu hxv huv
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    simp only [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset] at hw1 hw2
    rcases hc4 x u w v hxu hw1.1 hw2.1.symm hxv.symm with rfl | rfl
    · exact hw1.2 (by simp [S0])
    · exact huv rfl
  have h1 : Disjoint S0 Ea := Finset.disjoint_sdiff
  have h2 : Disjoint (S0 ∪ Ea) Eb :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_sdiff, hdisj hxa hxb hab'⟩
  have h3 : Disjoint (S0 ∪ Ea ∪ Eb) Ec :=
    Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr ⟨Finset.disjoint_sdiff, hdisj hxa hxc hca.symm⟩,
       hdisj hxb hxc hcb.symm⟩
  have h4 : Disjoint (S0 ∪ Ea ∪ Eb ∪ Ec) Ed :=
    Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr ⟨Finset.disjoint_sdiff, hdisj hxa hxd hda.symm⟩,
         hdisj hxb hxd hdb.symm⟩,
       hdisj hxc hxd hcd'⟩
  have hcard : (S0 ∪ Ea ∪ Eb ∪ Ec ∪ Ed).card = 13 := by
    rw [Finset.card_union_of_disjoint h4, Finset.card_union_of_disjoint h3,
        Finset.card_union_of_disjoint h2, Finset.card_union_of_disjoint h1,
        hS0, hEa, hEb, hEc, hEd]
  have hle : (S0 ∪ Ea ∪ Eb ∪ Ec ∪ Ed).card ≤ Fintype.card W := Finset.card_le_univ _
  omega

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R1_H2_R2_H2_R4_H2_R1_H2_R1_H2_R1.H1 := by
  intro W H _ _ _ hle12 _ hdeg hc4 _ _ htwo
  have h13 := card_ge_thirteen_of_four_reg_two_tri H hdeg hc4 htwo
  omega

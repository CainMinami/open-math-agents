import OMAReductions.R_Erdos64_erdos_64_R1_H2_R1_H2_R1_H2_R1_H2_R1

open SimpleGraph
open scoped Classical

private theorem hc4_no_common_pair
    {V : Type} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (hc4 : ∀ a b, a ≠ b → (G.neighborFinset a ∩ G.neighborFinset b).card ≤ 1)
    {u v x y : V} (huv : u ≠ v) (hxy : x ≠ y)
    (hux : G.Adj u x) (hvx : G.Adj v x) (huy : G.Adj u y) (hvy : G.Adj v y) : False := by
  have hsub : ({x, y} : Finset V) ⊆ G.neighborFinset u ∩ G.neighborFinset v := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset]
    rcases hw with rfl | rfl
    · exact ⟨hux, hvx⟩
    · exact ⟨huy, hvy⟩
  have h2 : 2 ≤ (G.neighborFinset u ∩ G.neighborFinset v).card := by
    simpa [Finset.card_pair hxy] using Finset.card_le_card hsub
  have h1 := hc4 u v huv
  omega

private theorem outer_four_c4_contradiction
    {V : Type} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (hminDeg : 3 ≤ G.minDegree)
    (hc4 : ∀ a b, a ≠ b → (G.neighborFinset a ∩ G.neighborFinset b).card ≤ 1)
    {b c wb wc wd we : V}
    (hwb_wc : wb ≠ wc) (hwd_we : wd ≠ we)
    (hwb_sub : G.neighborFinset wb ⊆ {b, wd, we})
    (hwc_sub : G.neighborFinset wc ⊆ {c, wd, we}) : False := by
  have hwb_eq : G.neighborFinset wb = {b, wd, we} := by
    apply Finset.eq_of_subset_of_card_le hwb_sub
    have h3wb : 3 ≤ (G.neighborFinset wb).card := by
      rw [G.card_neighborFinset_eq_degree]
      exact le_trans hminDeg (G.minDegree_le_degree wb)
    have hle3 : ({b, wd, we} : Finset V).card ≤ 3 :=
      le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (by simp)))
    omega
  have hwc_eq : G.neighborFinset wc = {c, wd, we} := by
    apply Finset.eq_of_subset_of_card_le hwc_sub
    have h3wc : 3 ≤ (G.neighborFinset wc).card := by
      rw [G.card_neighborFinset_eq_degree]
      exact le_trans hminDeg (G.minDegree_le_degree wc)
    have hle3 : ({c, wd, we} : Finset V).card ≤ 3 :=
      le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (by simp)))
    omega
  have hwb_wd : G.Adj wb wd := (SimpleGraph.mem_neighborFinset _ _ _).mp (by rw [hwb_eq]; simp)
  have hwb_we : G.Adj wb we := (SimpleGraph.mem_neighborFinset _ _ _).mp (by rw [hwb_eq]; simp)
  have hwc_wd : G.Adj wc wd := (SimpleGraph.mem_neighborFinset _ _ _).mp (by rw [hwc_eq]; simp)
  have hwc_we : G.Adj wc we := (SimpleGraph.mem_neighborFinset _ _ _).mp (by rw [hwc_eq]; simp)
  exact hc4_no_common_pair G hc4 hwd_we hwb_wc hwb_wd.symm hwb_we.symm hwc_wd.symm hwc_we.symm

private theorem card_ne_nine_of_heavy_tri_c4_free
    {V : Type} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (hcard : Fintype.card V = 9)
    (hminDeg : 3 ≤ G.minDegree)
    (hbound : ∀ v, 1 + 2 * G.degree v ≤ Fintype.card V)
    (hind : ∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3)
    (hc4 : ∀ a b, a ≠ b → (G.neighborFinset a ∩ G.neighborFinset b).card ≤ 1)
    (hheavy : ∃ a b c, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a ∧
      3 < G.degree a ∧ G.degree b = 3 ∧ G.degree c = 3) :
    False := by
  rcases hheavy with ⟨a, b, c, hab, hbc, hca, hda_gt, hdb, hdc⟩
  have hda : G.degree a = 4 := by have := hbound a; omega
  have hab_ne : a ≠ b := hab.ne
  have hac_ne : a ≠ c := hca.ne'
  have hbc_ne : b ≠ c := hbc.ne
  have hsub_bc : ({b, c} : Finset V) ⊆ G.neighborFinset a := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    simp only [SimpleGraph.mem_neighborFinset]
    rcases hw with rfl | rfl
    · exact hab
    · exact hca.symm
  have hrem_card : (G.neighborFinset a \ ({b, c} : Finset V)).card = 2 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub_bc, Finset.card_pair hbc_ne,
        G.card_neighborFinset_eq_degree, hda]
  rcases Finset.card_eq_two.mp hrem_card with ⟨d, e, hde_ne, hrem_eq⟩
  have hd_mem : d ∈ G.neighborFinset a \ ({b, c} : Finset V) := by rw [hrem_eq]; simp
  have he_mem : e ∈ G.neighborFinset a \ ({b, c} : Finset V) := by rw [hrem_eq]; simp
  simp only [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
    Finset.mem_singleton, not_or] at hd_mem he_mem
  obtain ⟨had, hdb_ne', hdc_ne'⟩ := hd_mem
  obtain ⟨hae, heb_ne', hec_ne'⟩ := he_mem
  have hdb_ne : d ≠ b := hdb_ne'
  have hdc_ne : d ≠ c := hdc_ne'
  have heb_ne : e ≠ b := heb_ne'
  have hec_ne : e ≠ c := hec_ne'
  have had_ne : a ≠ d := had.ne
  have hae_ne : a ≠ e := hae.ne
  have hdd : G.degree d = 3 := by rcases hind had with h | h <;> omega
  have hde : G.degree e = 3 := by rcases hind hae with h | h <;> omega
  have hnbd : ¬ G.Adj b d := fun h => hc4_no_common_pair G hc4 hab_ne hdc_ne.symm hca.symm hbc had h
  have hnbe : ¬ G.Adj b e := fun h => hc4_no_common_pair G hc4 hab_ne hec_ne.symm hca.symm hbc hae h
  have hncd : ¬ G.Adj c d := fun h => hc4_no_common_pair G hc4 hac_ne hdb_ne.symm hab hbc.symm had h
  have hnce : ¬ G.Adj c e := fun h => hc4_no_common_pair G hc4 hac_ne heb_ne.symm hab hbc.symm hae h
  have hNa_sub : ∀ u, G.Adj a u → u ∈ ({a, b, c, d, e} : Finset V) := by
    intro u hu
    by_cases hbc_u : u ∈ ({b, c} : Finset V)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hbc_u ⊢; tauto
    · have : u ∈ G.neighborFinset a \ ({b, c} : Finset V) :=
        Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hu, hbc_u⟩
      rw [hrem_eq] at this
      simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢; tauto
  have hS0 : ({a, b, c, d, e} : Finset V).card = 5 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hde_ne]
    · simp [hdc_ne.symm, hec_ne.symm]
    · simp [hbc_ne, hdb_ne.symm, heb_ne.symm]
    · simp [hab_ne, hac_ne, had_ne, hae_ne]
  let S0 : Finset V := {a, b, c, d, e}
  let Eb : Finset V := G.neighborFinset b \ S0
  let Ec : Finset V := G.neighborFinset c \ S0
  let Ed : Finset V := G.neighborFinset d \ S0
  let Ee : Finset V := G.neighborFinset e \ S0
  have hEb : Eb.card = 1 := by
    have hinter : S0 ∩ G.neighborFinset b = {a, c} := by
      ext w
      simp only [Finset.mem_inter, S0, Finset.mem_insert, Finset.mem_singleton,
        SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl | rfl, hwb⟩
        · exact Or.inl rfl
        · exact absurd hwb (G.loopless.irrefl _)
        · exact Or.inr rfl
        · exact absurd hwb hnbd
        · exact absurd hwb hnbe
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, hab.symm⟩
        · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hbc⟩
    change (G.neighborFinset b \ S0).card = 1
    rw [Finset.card_sdiff, hinter, Finset.card_pair hac_ne, G.card_neighborFinset_eq_degree, hdb]
  have hEc : Ec.card = 1 := by
    have hinter : S0 ∩ G.neighborFinset c = {a, b} := by
      ext w
      simp only [Finset.mem_inter, S0, Finset.mem_insert, Finset.mem_singleton,
        SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl | rfl, hwc⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd hwc (G.loopless.irrefl _)
        · exact absurd hwc hncd
        · exact absurd hwc hnce
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, hca⟩
        · exact ⟨Or.inr (Or.inl rfl), hbc.symm⟩
    change (G.neighborFinset c \ S0).card = 1
    rw [Finset.card_sdiff, hinter, Finset.card_pair hab_ne, G.card_neighborFinset_eq_degree, hdc]
  have hdisj : ∀ {u v : V}, G.Adj a u → G.Adj a v → u ≠ v →
      Disjoint (G.neighborFinset u \ S0) (G.neighborFinset v \ S0) := by
    intro u v hau hav huv
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    simp only [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset] at hw1 hw2
    have hwa : a ≠ w := fun h => hw1.2 (by simp [S0, h])
    exact hc4_no_common_pair G hc4 huv hwa hau.symm hav.symm hw1.1 hw2.1
  have h1 : Disjoint S0 Eb := Finset.disjoint_sdiff
  have h2 : Disjoint (S0 ∪ Eb) Ec :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_sdiff, hdisj hab hca.symm hbc_ne⟩
  have h3 : Disjoint (S0 ∪ Eb ∪ Ec) Ed :=
    Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr ⟨Finset.disjoint_sdiff, hdisj hab had hdb_ne.symm⟩,
       hdisj hca.symm had hdc_ne.symm⟩
  have h4 : Disjoint (S0 ∪ Eb ∪ Ec ∪ Ed) Ee :=
    Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr ⟨Finset.disjoint_sdiff, hdisj hab hae heb_ne.symm⟩,
         hdisj hca.symm hae hec_ne.symm⟩,
       hdisj had hae hde_ne⟩
  have hEd_ge : 1 ≤ Ed.card := by
    have hsub : S0 ∩ G.neighborFinset d ⊆ {a, e} := by
      intro w hw
      simp only [Finset.mem_inter, S0, Finset.mem_insert, Finset.mem_singleton,
        SimpleGraph.mem_neighborFinset] at hw ⊢
      rcases hw with ⟨rfl | rfl | rfl | rfl | rfl, hwd⟩
      · exact Or.inl rfl
      · exact absurd hwd.symm hnbd
      · exact absurd hwd.symm hncd
      · exact absurd hwd (G.loopless.irrefl _)
      · exact Or.inr rfl
    have hle2 : (S0 ∩ G.neighborFinset d).card ≤ 2 := by
      simpa [Finset.card_pair hae_ne] using Finset.card_le_card hsub
    have hsd : Ed.card = (G.neighborFinset d).card - (S0 ∩ G.neighborFinset d).card := Finset.card_sdiff
    rw [G.card_neighborFinset_eq_degree, hdd] at hsd
    omega
  have hEe_ge : 1 ≤ Ee.card := by
    have hsub : S0 ∩ G.neighborFinset e ⊆ {a, d} := by
      intro w hw
      simp only [Finset.mem_inter, S0, Finset.mem_insert, Finset.mem_singleton,
        SimpleGraph.mem_neighborFinset] at hw ⊢
      rcases hw with ⟨rfl | rfl | rfl | rfl | rfl, hwe⟩
      · exact Or.inl rfl
      · exact absurd hwe.symm hnbe
      · exact absurd hwe.symm hnce
      · exact Or.inr rfl
      · exact absurd hwe (G.loopless.irrefl _)
    have hle2 : (S0 ∩ G.neighborFinset e).card ≤ 2 := by
      simpa [Finset.card_pair had_ne] using Finset.card_le_card hsub
    have hsd : Ee.card = (G.neighborFinset e).card - (S0 ∩ G.neighborFinset e).card := Finset.card_sdiff
    rw [G.card_neighborFinset_eq_degree, hde] at hsd
    omega
  have hunion_le : (S0 ∪ Eb ∪ Ec ∪ Ed ∪ Ee).card ≤ 9 := by
    rw [← hcard]; exact Finset.card_le_univ _
  have hunion_eq_sum : (S0 ∪ Eb ∪ Ec ∪ Ed ∪ Ee).card = 5 + 1 + 1 + Ed.card + Ee.card := by
    rw [Finset.card_union_of_disjoint h4, Finset.card_union_of_disjoint h3,
        Finset.card_union_of_disjoint h2, Finset.card_union_of_disjoint h1, hS0, hEb, hEc]
  have hEd : Ed.card = 1 := by omega
  have hEe : Ee.card = 1 := by omega
  have hunion_univ : S0 ∪ Eb ∪ Ec ∪ Ed ∪ Ee = Finset.univ := by
    apply Finset.eq_univ_of_card; omega
  rcases Finset.card_eq_one.mp hEb with ⟨wb, hEb_eq⟩
  rcases Finset.card_eq_one.mp hEc with ⟨wc, hEc_eq⟩
  rcases Finset.card_eq_one.mp hEd with ⟨wd, hEd_eq⟩
  rcases Finset.card_eq_one.mp hEe with ⟨we, hEe_eq⟩
  have hwb_mem : wb ∈ Eb := by rw [hEb_eq]; simp
  have hwc_mem : wc ∈ Ec := by rw [hEc_eq]; simp
  have hwd_mem : wd ∈ Ed := by rw [hEd_eq]; simp
  have hwe_mem : we ∈ Ee := by rw [hEe_eq]; simp
  have hwb_adj : G.Adj b wb := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_sdiff.mp hwb_mem).1
  have hwb_notS : wb ∉ S0 := (Finset.mem_sdiff.mp hwb_mem).2
  have hwc_adj : G.Adj c wc := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_sdiff.mp hwc_mem).1
  have hwc_notS : wc ∉ S0 := (Finset.mem_sdiff.mp hwc_mem).2
  have hwb_wc : wb ≠ wc := fun h =>
    Finset.disjoint_left.mp (hdisj hab hca.symm hbc_ne) hwb_mem (h ▸ hwc_mem)
  have hwd_we : wd ≠ we := fun h =>
    Finset.disjoint_left.mp (hdisj had hae hde_ne) hwd_mem (h ▸ hwe_mem)
  have hwb_not_wc : ¬ G.Adj wb wc := fun h => by
    have hbwc : b ≠ wc := fun heq => hwc_notS (by simp [S0, ← heq])
    have hcwb : c ≠ wb := fun heq => hwb_notS (by simp [S0, ← heq])
    exact hc4_no_common_pair G hc4 hbwc hcwb hbc hwc_adj.symm hwb_adj h.symm
  have hmem_all : ∀ w : V,
      w = a ∨ w = b ∨ w = c ∨ w = d ∨ w = e ∨ w = wb ∨ w = wc ∨ w = wd ∨ w = we := by
    intro w
    have hw : w ∈ S0 ∪ Eb ∪ Ec ∪ Ed ∪ Ee := by rw [hunion_univ]; exact Finset.mem_univ w
    simp only [Finset.mem_union, hEb_eq, hEc_eq, hEd_eq, hEe_eq, S0,
      Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with ((((h | h | h | h | h) | h) | h) | h) | h <;> simp [h]
  have hwb_sub : G.neighborFinset wb ⊆ {b, wd, we} := by
    intro w hw
    have hwadj : G.Adj wb w := (SimpleGraph.mem_neighborFinset _ _ _).mp hw
    rcases hmem_all w with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd (hNa_sub wb hwadj.symm) hwb_notS
    · simp
    · exfalso
      have : wb ∈ Ec := Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hwadj.symm, hwb_notS⟩
      rw [hEc_eq, Finset.mem_singleton] at this; exact hwb_wc this
    · exfalso
      have : wb ∈ Ed := Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hwadj.symm, hwb_notS⟩
      exact Finset.disjoint_left.mp (hdisj hab had hdb_ne.symm) hwb_mem this
    · exfalso
      have : wb ∈ Ee := Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hwadj.symm, hwb_notS⟩
      exact Finset.disjoint_left.mp (hdisj hab hae heb_ne.symm) hwb_mem this
    · exact absurd hwadj (G.loopless.irrefl _)
    · exact absurd hwadj hwb_not_wc
    · simp
    · simp
  have hwc_sub : G.neighborFinset wc ⊆ {c, wd, we} := by
    intro w hw
    have hwadj : G.Adj wc w := (SimpleGraph.mem_neighborFinset _ _ _).mp hw
    rcases hmem_all w with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd (hNa_sub wc hwadj.symm) hwc_notS
    · exfalso
      have : wc ∈ Eb := Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hwadj.symm, hwc_notS⟩
      rw [hEb_eq, Finset.mem_singleton] at this; exact hwb_wc this.symm
    · simp
    · exfalso
      have : wc ∈ Ed := Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hwadj.symm, hwc_notS⟩
      exact Finset.disjoint_left.mp (hdisj hca.symm had hdc_ne.symm) hwc_mem this
    · exfalso
      have : wc ∈ Ee := Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hwadj.symm, hwc_notS⟩
      exact Finset.disjoint_left.mp (hdisj hca.symm hae hec_ne.symm) hwc_mem this
    · exact absurd hwadj.symm hwb_not_wc
    · exact absurd hwadj (G.loopless.irrefl _)
    · simp
    · simp
  exact outer_four_c4_contradiction G hminDeg hc4 hwb_wc hwd_we hwb_sub hwc_sub

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro V G _ _ _ hge9 hle9 hminDeg hbound _ hind _ _ _ _ hc4 _ _ _ _ hheavy
  exact False.elim (card_ne_nine_of_heavy_tri_c4_free G (by omega) hminDeg hbound hind hc4 hheavy)

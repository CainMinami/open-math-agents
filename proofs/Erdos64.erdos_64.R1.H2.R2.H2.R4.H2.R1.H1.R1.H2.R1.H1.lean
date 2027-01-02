import OMAReductions.R_Erdos64_erdos_64_R1_H2_R2_H2_R4_H2_R1_H1_R1_H2_R1
import Mathlib

/-
Proof of Erdos64.erdos_64.R1.H2.R2.H2.R4.H2.R1.H1.R1.H2.R1.H1:
Every nonempty 4-regular C4-free graph in which every vertex lies in a unique triangle
has at least 1 + 4 + 2 + 2 + 3 + 3 = 15 vertices, contradicting Fintype.card W ≤ 14.
-/

open SimpleGraph Finset

/-- Every nonempty 4-regular C4-free graph in which every vertex lies in a unique triangle
has at least 1 + 4 + 2 + 2 + 3 + 3 = 15 vertices. -/
private lemma card_ge_fifteen_of_four_reg_unique_tri {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hne : Nonempty W)
    (hdeg : ∀ v, H.degree v = 4)
    (hnoC4 : ∀ a x b y, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y)
    (htri : ∀ v, ∃ a b, H.Adj v a ∧ H.Adj v b ∧ H.Adj a b)
    (huniq : ∀ v a b c d, H.Adj v a → H.Adj v b → H.Adj a b → H.Adj v c → H.Adj v d → H.Adj c d →
      c = a ∨ c = b) :
    15 ≤ Fintype.card W := by
  obtain ⟨v⟩ := hne
  rcases htri v with ⟨a, b, hva, hvb, hab⟩
  have hne_ab : a ≠ b := hab.ne
  -- N(v) has card 4 and contains a, b, so N(v)  {a, b} has card 2: call its elements c, d
  have hNv4 : (H.neighborFinset v).card = 4 := by
    rw [H.card_neighborFinset_eq_degree, hdeg v]
  have hab_sub : ({a, b} : Finset W) ⊆ H.neighborFinset v := by
    intro x hx; simp at hx; rcases hx with rfl | rfl <;> simp [H.mem_neighborFinset, hva, hvb]
  have hrem2 : (H.neighborFinset v \ {a, b}).card = 2 := by
    rw [Finset.card_sdiff_of_subset hab_sub, hNv4, Finset.card_pair hne_ab]
  rcases Finset.card_eq_two.mp hrem2 with ⟨c, d, hcd, hcd_eq⟩
  have hc_mem : c ∈ H.neighborFinset v \ {a, b} := by rw [hcd_eq]; simp
  have hd_mem : d ∈ H.neighborFinset v \ {a, b} := by rw [hcd_eq]; simp
  have hvc : H.Adj v c := (H.mem_neighborFinset v c).mp (Finset.mem_sdiff.mp hc_mem).1
  have hvd : H.Adj v d := (H.mem_neighborFinset v d).mp (Finset.mem_sdiff.mp hd_mem).1
  have hca : c ≠ a := by intro h; exact (Finset.mem_sdiff.mp hc_mem).2 (by simp [h])
  have hcb : c ≠ b := by intro h; exact (Finset.mem_sdiff.mp hc_mem).2 (by simp [h])
  have hda : d ≠ a := by intro h; exact (Finset.mem_sdiff.mp hd_mem).2 (by simp [h])
  have hdb : d ≠ b := by intro h; exact (Finset.mem_sdiff.mp hd_mem).2 (by simp [h])
  have hNv_eq : H.neighborFinset v = {a, b, c, d} := by
    ext x
    constructor
    · intro hx
      by_cases hxab : x ∈ ({a, b} : Finset W)
      · simp at hxab ⊢; tauto
      · have hxcd : x ∈ ({c, d} : Finset W) := by rw [← hcd_eq]; exact Finset.mem_sdiff.mpr ⟨hx, hxab⟩
        simp at hxcd ⊢; tauto
    · intro hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> simp [H.mem_neighborFinset, hva, hvb, hvc, hvd]
  -- By unique triangle at v: c and d are not adjacent to a, b, or each other!
  have nac : ¬ H.Adj c a := fun h => by
    rcases huniq v a b c a hva hvb hab hvc hva h with rfl | rfl
    · exact hca rfl
    · exact hcb rfl
  have nbc : ¬ H.Adj c b := fun h => by
    rcases huniq v a b c b hva hvb hab hvc hvb h with rfl | rfl
    · exact hca rfl
    · exact hcb rfl
  have nad : ¬ H.Adj d a := fun h => by
    rcases huniq v a b d a hva hvb hab hvd hva h with rfl | rfl
    · exact hda rfl
    · exact hdb rfl
  have nbd : ¬ H.Adj d b := fun h => by
    rcases huniq v a b d b hva hvb hab hvd hvb h with rfl | rfl
    · exact hda rfl
    · exact hdb rfl
  have ncd : ¬ H.Adj c d := fun h => by
    rcases huniq v a b c d hva hvb hab hvc hvd h with rfl | rfl
    · exact hca rfl
    · exact hcb rfl
  let S0 : Finset W := {v, a, b, c, d}
  have hS0card : S0.card = 5 := by
    simp [S0, Finset.card_insert_of_notMem, hva.ne, hvb.ne, hvc.ne, hvd.ne,
      hne_ab, hca.symm, hda.symm, hcb.symm, hdb.symm, hcd]
  -- Define private outside neighborhoods E x = (N(x)  S0) for x ∈ {a, b, c, d}
  let E : W → Finset W := fun x => H.neighborFinset x \ S0
  have hEa : (E a).card = 2 := by
    have hinter : H.neighborFinset a ∩ S0 = {v, b} := by
      ext x
      simp only [S0, Finset.mem_inter, H.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hax, rfl | rfl | rfl | rfl | rfl⟩
        · exact Or.inl rfl
        · exact absurd rfl hax.ne
        · exact Or.inr rfl
        · exact absurd hax.symm nac
        · exact absurd hax.symm nad
      · rintro (rfl | rfl)
        · exact ⟨hva.symm, Or.inl rfl⟩
        · exact ⟨hab, Or.inr (Or.inr (Or.inl rfl))⟩
    rw [Finset.card_sdiff, Finset.inter_comm, hinter, H.card_neighborFinset_eq_degree, hdeg a,
      Finset.card_pair hvb.ne]
  have hEb : (E b).card = 2 := by
    have hinter : H.neighborFinset b ∩ S0 = {v, a} := by
      ext x
      simp only [S0, Finset.mem_inter, H.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hbx, rfl | rfl | rfl | rfl | rfl⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd rfl hbx.ne
        · exact absurd hbx.symm nbc
        · exact absurd hbx.symm nbd
      · rintro (rfl | rfl)
        · exact ⟨hvb.symm, Or.inl rfl⟩
        · exact ⟨hab.symm, Or.inr (Or.inl rfl)⟩
    rw [Finset.card_sdiff, Finset.inter_comm, hinter, H.card_neighborFinset_eq_degree, hdeg b,
      Finset.card_pair hva.ne]
  have hEc : (E c).card = 3 := by
    have hinter : H.neighborFinset c ∩ S0 = {v} := by
      ext x
      simp only [S0, Finset.mem_inter, H.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hcx, rfl | rfl | rfl | rfl | rfl⟩
        · rfl
        · exact absurd hcx nac
        · exact absurd hcx nbc
        · exact absurd rfl hcx.ne
        · exact absurd hcx ncd
      · rintro rfl
        exact ⟨hvc.symm, Or.inl rfl⟩
    rw [Finset.card_sdiff, Finset.inter_comm, hinter, H.card_neighborFinset_eq_degree, hdeg c, Finset.card_singleton]
  have hEd : (E d).card = 3 := by
    have hinter : H.neighborFinset d ∩ S0 = {v} := by
      ext x
      simp only [S0, Finset.mem_inter, H.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hdx, rfl | rfl | rfl | rfl | rfl⟩
        · rfl
        · exact absurd hdx nad
        · exact absurd hdx nbd
        · exact absurd hdx.symm ncd
        · exact absurd rfl hdx.ne
      · rintro rfl
        exact ⟨hvd.symm, Or.inl rfl⟩
    rw [Finset.card_sdiff, Finset.inter_comm, hinter, H.card_neighborFinset_eq_degree, hdeg d, Finset.card_singleton]
  -- Pairwise disjointness of E x for distinct x ∈ N(v) (else C4 with v)
  have hE_disj : Set.PairwiseDisjoint (H.neighborFinset v : Set W) E := by
    intro x1 hx1 x2 hx2 hne
    change Disjoint (E x1) (E x2)
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    have hvx1 : H.Adj v x1 := (H.mem_neighborFinset v x1).mp hx1
    have hvx2 : H.Adj v x2 := (H.mem_neighborFinset v x2).mp hx2
    have hx1w : H.Adj x1 w := (H.mem_neighborFinset x1 w).mp (Finset.mem_sdiff.mp hw1).1
    have hx2w : H.Adj x2 w := (H.mem_neighborFinset x2 w).mp (Finset.mem_sdiff.mp hw2).1
    have hvw : v ≠ w := fun h => (Finset.mem_sdiff.mp hw1).2 (by rw [← h]; simp [S0])
    rcases hnoC4 v x1 w x2 hvx1 hx1w hx2w.symm hvx2.symm with h | h
    · exact hvw h
    · exact hne h
  have hS0_disj : Disjoint S0 ((H.neighborFinset v).biUnion E) := by
    rw [Finset.disjoint_left]
    intro w hwS hwU
    rcases Finset.mem_biUnion.mp hwU with ⟨x, _, hwx⟩
    exact (Finset.mem_sdiff.mp hwx).2 hwS
  have hle := Finset.card_le_univ (S0 ∪ (H.neighborFinset v).biUnion E)
  rw [Finset.card_union_of_disjoint hS0_disj, Finset.card_biUnion hE_disj, hS0card, hNv_eq] at hle
  simp only [Finset.sum_insert (by simp [hne_ab, hca.symm, hda.symm] : a ∉ ({b, c, d} : Finset W)),
    Finset.sum_insert (by simp [hcb.symm, hdb.symm] : b ∉ ({c, d} : Finset W)),
    Finset.sum_insert (by simp [hcd] : c ∉ ({d} : Finset W)),
    Finset.sum_singleton, hEa, hEb, hEc, hEd] at hle
  omega


theorem OMA.solution : OMA.R_Erdos64_erdos_64_R1_H2_R2_H2_R4_H2_R1_H1_R1_H2_R1.H1 := by
  intro W H _ _ _ hle hne hdeg hnoC4 htri _ huniq
  classical
  have h15 := card_ge_fifteen_of_four_reg_unique_tri H hne hdeg hnoC4 htri huniq
  omega

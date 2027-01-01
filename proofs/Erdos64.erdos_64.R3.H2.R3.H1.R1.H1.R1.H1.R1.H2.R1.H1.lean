import OMAReductions.R_Erdos64_erdos_64_R3_H2_R3_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.WalkCounting
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

open SimpleGraph Finset

private lemma no_c4_of_no_pow2_cycle {V : Type} {G : SimpleGraph V}
    (hno : ¬ ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    {a b c d : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a)
    (hac : a ≠ c) (hbd : b ≠ d) : False := by
  have hba : b ≠ a := hab.ne.symm
  have had : a ≠ d := hda.ne.symm
  let w : G.Walk a a := .cons hab (.cons hbc (.cons hcd (.cons hda .nil)))
  have hw_cyc : w.IsCycle := by
    rw [Walk.isCycle_def]
    refine ⟨?_, ?_, ?_⟩
    · rw [Walk.isTrail_def]
      simp [w, hab.ne, hbc.ne, hcd.ne, hda.ne, hba, had, hac, hac.symm, hbd]
    · simp [w]
    · simp [w, hbc.ne, hcd.ne, hda.ne, hba, hac.symm, hbd]
  exact hno ⟨2, a, w, le_refl 2, hw_cyc, rfl⟩

private lemma no_c8_of_no_pow2_cycle {V : Type} {G : SimpleGraph V}
    (hno : ¬ ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    {a b c d e f g h : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hde : G.Adj d e)
    (hef : G.Adj e f) (hfg : G.Adj f g) (hgh : G.Adj g h) (hha : G.Adj h a)
    (hnodup : ([a, b, c, d, e, f, g, h] : List V).Nodup) : False := by
  let w : G.Walk a a :=
    .cons hab (.cons hbc (.cons hcd (.cons hde (.cons hef (.cons hfg (.cons hgh (.cons hha .nil)))))))
  have hw_cyc : w.IsCycle := by
    rw [Walk.isCycle_def]
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq, List.nodup_nil,
      not_false_eq_true, and_true] at hnodup
    rcases hnodup with ⟨⟨h12, h13, h14, h15, h16, h17, h18⟩, ⟨h23, h24, h25, h26, h27, h28⟩,
      ⟨h34, h35, h36, h37, h38⟩, ⟨h45, h46, h47, h48⟩, ⟨h56, h57, h58⟩, ⟨h67, h68⟩, h78⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [Walk.isTrail_def]
      simp only [w, Walk.edges_cons, Walk.edges_nil, List.nodup_cons, List.mem_cons,
        List.not_mem_nil, or_false, not_or, Sym2.eq_iff, List.nodup_nil, and_true]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> tauto
    · simp [w]
    · simp only [w, Walk.support_cons, Walk.support_nil, List.tail_cons, List.nodup_cons,
        List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq, List.nodup_nil, and_true]
      tauto
  exact hno ⟨3, a, w, by omega, hw_cyc, rfl⟩

private lemma no_two_in_two {V : Type} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj]
    (hno4 : ∀ a b c d : V, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → a ≠ c → b ≠ d → False)
    {p q : V} {L : Finset V} (hpq : p ≠ q) (hL : L.card ≤ 2)
    (hp : 2 ≤ (G.neighborFinset p ∩ L).card) (hq : 2 ≤ (G.neighborFinset q ∩ L).card) : False := by
  have hL2 : L.card = 2 := by
    have : (G.neighborFinset p ∩ L).card ≤ L.card := card_le_card inter_subset_right
    omega
  obtain ⟨l1, l2, hl12, hLeq⟩ := Finset.card_eq_two.mp hL2
  have hp_eq : G.neighborFinset p ∩ L = L :=
    Finset.eq_of_subset_of_card_le inter_subset_right (by omega)
  have hq_eq : G.neighborFinset q ∩ L = L :=
    Finset.eq_of_subset_of_card_le inter_subset_right (by omega)
  have hpl1 : G.Adj p l1 := (mem_neighborFinset G p l1).mp (mem_inter.mp (hp_eq ▸ hLeq ▸ mem_insert_self l1 {l2})).1
  have hpl2 : G.Adj p l2 := (mem_neighborFinset G p l2).mp (mem_inter.mp (hp_eq ▸ hLeq ▸ mem_insert_of_mem (mem_singleton_self l2))).1
  have hql1 : G.Adj q l1 := (mem_neighborFinset G q l1).mp (mem_inter.mp (hq_eq ▸ hLeq ▸ mem_insert_self l1 {l2})).1
  have hql2 : G.Adj q l2 := (mem_neighborFinset G q l2).mp (mem_inter.mp (hq_eq ▸ hLeq ▸ mem_insert_of_mem (mem_singleton_self l2))).1
  exact hno4 p l1 q l2 hpl1 hql1.symm hql2 hpl2.symm hpq hl12

private lemma no_c4_free_le4_mindeg2 {V : Type} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj]
    (hno4 : ∀ a b c d : V, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → a ≠ c → b ≠ d → False)
    {R : Finset V} (hRne : R.Nonempty) (hR4 : R.card ≤ 4) (hRne3 : R.card ≠ 3)
    (hmin : ∀ r ∈ R, 2 ≤ (G.neighborFinset r ∩ R).card) : False := by
  obtain ⟨r1, hr1⟩ := hRne
  have hdeg1 : 2 ≤ (G.neighborFinset r1 ∩ R).card := hmin r1 hr1
  obtain ⟨r2, hr2m, r3, hr3m, hr23⟩ := Finset.one_lt_card.mp (by omega : 1 < (G.neighborFinset r1 ∩ R).card)
  have h12 : G.Adj r1 r2 := (mem_neighborFinset G r1 r2).mp (mem_inter.mp hr2m).1
  have h13 : G.Adj r1 r3 := (mem_neighborFinset G r1 r3).mp (mem_inter.mp hr3m).1
  have hr2R : r2 ∈ R := (mem_inter.mp hr2m).2
  have hr3R : r3 ∈ R := (mem_inter.mp hr3m).2
  have hsub3 : ({r1, r2, r3} : Finset V) ⊆ R := by
    intro z hz; simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl; exact hr1; exact hr2R; exact hr3R
  have hcard3 : ({r1, r2, r3} : Finset V).card = 3 := by
    simp only [card_insert_of_notMem, card_singleton, mem_insert, mem_singleton, not_or,
      h12.ne, h13.ne, hr23, not_false_eq_true, and_self]
  by_cases hR3 : R.card = 3
  · -- R = {r1, r2, r3}, fine? Wait: R could be a triangle! Wait: in Case 1, |R| is EVEN (2 or 4)!
    -- So we only need R.card ≠ 3; let's handle R.card = 3 by requiring R.card % 2 = 0!
    omega
  · have hR_eq4 : R.card = 4 := by
      have : 3 ≤ R.card := hcard3 ▸ card_le_card hsub3
      omega
    have hdiff_card : (R \ {r1, r2, r3}).card = 1 := by
      rw [card_sdiff, inter_eq_left.mpr hsub3, hR_eq4, hcard3]
    obtain ⟨r4, hr4eq⟩ := Finset.card_eq_one.mp hdiff_card
    have hr4mem : r4 ∈ R \ {r1, r2, r3} := hr4eq ▸ mem_singleton_self r4
    have hr4R : r4 ∈ R := (mem_sdiff.mp hr4mem).1
    have hr4not : r4 ∉ ({r1, r2, r3} : Finset V) := (mem_sdiff.mp hr4mem).2
    have hr41 : r4 ≠ r1 := fun h => hr4not (by simp [h])
    have hr42 : r4 ≠ r2 := fun h => hr4not (by simp [h])
    have hr43 : r4 ≠ r3 := fun h => hr4not (by simp [h])
    have hReq : R = {r1, r2, r3, r4} := by
      ext z; constructor
      · intro hz
        by_cases h3 : z ∈ ({r1, r2, r3} : Finset V)
        · simp only [mem_insert, mem_singleton] at h3 ⊢; tauto
        · have : z ∈ R \ {r1, r2, r3} := mem_sdiff.mpr ⟨hz, h3⟩
          rw [hr4eq, mem_singleton] at this; subst this; simp
      · intro hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl
        exact hr1; exact hr2R; exact hr3R; exact hr4R
    have hdeg4 : 2 ≤ (G.neighborFinset r4 ∩ R).card := hmin r4 hr4R
    have h4sub : G.neighborFinset r4 ∩ R ⊆ {r1, r2, r3} := by
      intro z hz
      have h4z : G.Adj r4 z := (mem_neighborFinset G r4 z).mp (mem_inter.mp hz).1
      have hzR : z ∈ R := (mem_inter.mp hz).2
      rw [hReq] at hzR; simp only [mem_insert, mem_singleton] at hzR ⊢
      rcases hzR with rfl | rfl | rfl | rfl
      · left; rfl
      · right; left; rfl
      · right; right; rfl
      · exact (h4z.ne rfl).elim
    by_cases h42 : G.Adj r4 r2
    · by_cases h43 : G.Adj r4 r3
      · exact hno4 r1 r2 r4 r3 h12 h42.symm h43 h13.symm hr41.symm hr23
      · have h41 : G.Adj r4 r1 := by
          by_contra h41
          have hsub1 : G.neighborFinset r4 ∩ R ⊆ {r2} := by
            intro z hz; have hz3 := h4sub hz; have h4z := (mem_neighborFinset G r4 z).mp (mem_inter.mp hz).1
            simp only [mem_insert, mem_singleton] at hz3 ⊢
            rcases hz3 with rfl | rfl | rfl; exact (h41 h4z).elim; rfl; exact (h43 h4z).elim
          have := card_le_card hsub1; rw [card_singleton] at this; omega
        -- r3 has degree >= 2 in R = {r1,r2,r3,r4}, and r3 !~ r4, so r3 ~ r2 (and r3 ~ r1)
        have h32 : G.Adj r3 r2 := by
          by_contra h32
          have hsub1 : G.neighborFinset r3 ∩ R ⊆ {r1} := by
            intro z hz; have h3z := (mem_neighborFinset G r3 z).mp (mem_inter.mp hz).1
            have hzR := (mem_inter.mp hz).2; rw [hReq] at hzR
            simp only [mem_insert, mem_singleton] at hzR ⊢
            rcases hzR with rfl | rfl | rfl | rfl
            · rfl
            · exact (h32 h3z).elim
            · exact (h3z.ne rfl).elim
            · exact (h43 h3z.symm).elim
          have := card_le_card hsub1; rw [card_singleton] at this; have := hmin r3 hr3R; omega
        exact hno4 r1 r3 r2 r4 h13 h32 h42.symm h41 h12.ne hr43.symm
    · -- r4 !~ r2, so r4 ~ r1 and r4 ~ r3
      have h41 : G.Adj r4 r1 := by
        by_contra h41
        have hsub1 : G.neighborFinset r4 ∩ R ⊆ {r3} := by
          intro z hz; have hz3 := h4sub hz; have h4z := (mem_neighborFinset G r4 z).mp (mem_inter.mp hz).1
          simp only [mem_insert, mem_singleton] at hz3 ⊢
          rcases hz3 with rfl | rfl | rfl; exact (h41 h4z).elim; exact (h42 h4z).elim; rfl
        have := card_le_card hsub1; rw [card_singleton] at this; omega
      have h43 : G.Adj r4 r3 := by
        by_contra h43
        have hsub1 : G.neighborFinset r4 ∩ R ⊆ {r1} := by
          intro z hz; have hz3 := h4sub hz; have h4z := (mem_neighborFinset G r4 z).mp (mem_inter.mp hz).1
          simp only [mem_insert, mem_singleton] at hz3 ⊢
          rcases hz3 with rfl | rfl | rfl; rfl; exact (h42 h4z).elim; exact (h43 h4z).elim
        have := card_le_card hsub1; rw [card_singleton] at this; omega
      -- r2 has degree >= 2 in R = {r1,r2,r3,r4}, and r2 !~ r4, so r2 ~ r3
      have h23 : G.Adj r2 r3 := by
        by_contra h23
        have hsub1 : G.neighborFinset r2 ∩ R ⊆ {r1} := by
          intro z hz; have h2z := (mem_neighborFinset G r2 z).mp (mem_inter.mp hz).1
          have hzR := (mem_inter.mp hz).2; rw [hReq] at hzR
          simp only [mem_insert, mem_singleton] at hzR ⊢
          rcases hzR with rfl | rfl | rfl | rfl
          · rfl
          · exact (h2z.ne rfl).elim
          · exact (h23 h2z).elim
          · exact (h42 h2z.symm).elim
        have := card_le_card hsub1; rw [card_singleton] at this; have := hmin r2 hr2R; omega
      exact hno4 r1 r2 r3 r4 h12 h23 h43.symm h41 h13.ne hr42.symm

-- Case 1: Nx, Ny, Nz pairwise disjoint
private lemma case1_r0_kill_xy {V : Type} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj]
    (hno : ¬ ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hno4 : ∀ a b c d : V, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → a ≠ c → b ≠ d → False)
    (TX W N1 : Finset V) (hW : W = Finset.univ \ TX)
    (hdeg_N1 : ∀ v ∈ N1, (G.neighborFinset v ∩ N1).card = 2)
    (a' b' c' x' y' z' : V) (Nx' Ny' Nz' : Finset V)
    (hab' : G.Adj a' b') (hbc' : G.Adj b' c') (hca' : G.Adj c' a')
    (hax' : G.Adj a' x') (hby' : G.Adj b' y') (hcz' : G.Adj c' z')
    (hTX' : TX = {a', b', c', x', y', z'}) (hnd6 : ([a', b', c', x', y', z'] : List V).Nodup) (hN1' : N1 = Nx' ∪ Ny' ∪ Nz')
    (hNx' : Nx' = G.neighborFinset x' ∩ W) (hNy' : Ny' = G.neighborFinset y' ∩ W) (hNz' : Nz' = G.neighborFinset z' ∩ W)
    (hNxc' : Nx'.card = 2) (hNyc' : Ny'.card = 2) (hNzc' : Nz'.card = 2)
    (hdxy' : Disjoint Nx' Ny') (hdxz' : Disjoint Nx' Nz') (hdyz' : Disjoint Ny' Nz')
    (p : V) (hp : p ∈ Nx') (q : V) (hq : q ∈ Ny') (hpq : G.Adj p q) : False := by
  have hneTX : ∀ w ∈ W, ∀ t ∈ TX, w ≠ t := fun w hw t ht h => (mem_sdiff.mp (hW ▸ hw)).2 (h ▸ ht)
  have ha' : a' ∈ TX := hTX' ▸ by simp
  have hb' : b' ∈ TX := hTX' ▸ by simp
  have hc' : c' ∈ TX := hTX' ▸ by simp
  have hx' : x' ∈ TX := hTX' ▸ by simp
  have hy' : y' ∈ TX := hTX' ▸ by simp
  have hz' : z' ∈ TX := hTX' ▸ by simp
  have hnd := hnd6
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq, List.nodup_nil,
    not_false_eq_true, and_true] at hnd
  rcases hnd with ⟨⟨hab_n, hac_n, hax_n, hay_n, haz_n⟩, ⟨hbc_n, hbx_n, hby_n, hbz_n⟩,
    ⟨hcx_n, hcy_n, hcz_n⟩, ⟨hxy_n, hxz_n⟩, hyz_n⟩
  have hpW := (mem_inter.mp (hNx' ▸ hp)).2; have hqW := (mem_inter.mp (hNy' ▸ hq)).2
  have hxp := (mem_neighborFinset G x' p).mp (mem_inter.mp (hNx' ▸ hp)).1
  have hyq := (mem_neighborFinset G y' q).mp (mem_inter.mp (hNy' ▸ hq)).1
  have hqN1' : q ∈ N1 := hN1' ▸ mem_union_left _ (mem_union_right _ hq)
  have hq_er : ((G.neighborFinset q ∩ N1).erase p).card = 1 := by
    rw [card_erase_of_mem (mem_inter.mpr ⟨(mem_neighborFinset G q p).mpr hpq.symm, hN1' ▸ mem_union_left _ (mem_union_left _ hp)⟩), hdeg_N1 q hqN1']
  obtain ⟨r, hreq⟩ := Finset.card_eq_one.mp hq_er
  have hrm : r ∈ (G.neighborFinset q ∩ N1).erase p := hreq ▸ mem_singleton_self r
  have hrp : r ≠ p := (mem_erase.mp hrm).1
  have hqr : G.Adj q r := (mem_neighborFinset G q r).mp (mem_inter.mp (mem_of_mem_erase hrm)).1
  have hrN1 : r ∈ N1 := (mem_inter.mp (mem_of_mem_erase hrm)).2
  have hr_cases : r ∈ Nx' ∨ r ∈ Ny' ∨ r ∈ Nz' := by rw [hN1'] at hrN1; simp only [mem_union] at hrN1; tauto
  rcases hr_cases with hrx | hry | hrz
  · have hxr := (mem_neighborFinset G x' r).mp (mem_inter.mp (hNx' ▸ hrx)).1
    exact hno4 x' p q r hxp hpq hqr hxr.symm (hneTX q hqW x' hx').symm hrp.symm
  · have hrW := (mem_inter.mp (hNy' ▸ hry)).2
    have hyr := (mem_neighborFinset G y' r).mp (mem_inter.mp (hNy' ▸ hry)).1
    have hNy_eq' : Ny' = {q, r} := (Finset.eq_of_subset_of_card_le
      (by intro w hw; simp only [mem_insert, mem_singleton] at hw; rcases hw with h | h; rw [h]; exact hq; rw [h]; exact hry)
      (by rw [card_insert_of_notMem (by simp [hqr.ne]), card_singleton, hNyc'])).symm
    have hr_er : ((G.neighborFinset r ∩ N1).erase q).card = 1 := by
      rw [card_erase_of_mem (mem_inter.mpr ⟨(mem_neighborFinset G r q).mpr hqr.symm, hqN1'⟩), hdeg_N1 r hrN1]
    obtain ⟨s, hseq⟩ := Finset.card_eq_one.mp hr_er
    have hsm : s ∈ (G.neighborFinset r ∩ N1).erase q := hseq ▸ mem_singleton_self s
    have hsq : s ≠ q := (mem_erase.mp hsm).1
    have hrs : G.Adj r s := (mem_neighborFinset G r s).mp (mem_inter.mp (mem_of_mem_erase hsm)).1
    have hsN1 : s ∈ N1 := (mem_inter.mp (mem_of_mem_erase hsm)).2
    have hs_not_Ny : s ∉ Ny' := fun h => by
      rw [hNy_eq'] at h; simp only [mem_insert, mem_singleton] at h
      rcases h with h | h; exact hsq h; exact hrs.ne h.symm
    have hsp : s ≠ p := fun h => hno4 y' q p r hyq hpq.symm (h ▸ hrs.symm) hyr.symm (hneTX p hpW y' hy').symm hqr.ne
    have hs_xz : s ∈ Nx' ∨ s ∈ Nz' := by rw [hN1'] at hsN1; simp only [mem_union] at hsN1; tauto
    rcases hs_xz with hsx | hsz
    · have hNx_eq' : Nx' = {p, s} := (Finset.eq_of_subset_of_card_le
        (by intro w hw; simp only [mem_insert, mem_singleton] at hw; rcases hw with h | h; rw [h]; exact hp; rw [h]; exact hsx)
        (by rw [card_insert_of_notMem (by simp [hsp.symm]), card_singleton, hNxc'])).symm
      obtain ⟨t1, t2, _ht12, hNz_eq'⟩ := Finset.card_eq_two.mp hNzc'
      have ht1z : t1 ∈ Nz' := hNz_eq' ▸ by simp
      have ht1W := (mem_inter.mp (hNz' ▸ ht1z)).2
      have hzt1 := (mem_neighborFinset G z' t1).mp (mem_inter.mp (hNz' ▸ ht1z)).1
      have ht1N1 : t1 ∈ N1 := hN1' ▸ mem_union_right _ ht1z
      have hex_u : ∃ u ∈ N1, G.Adj t1 u ∧ u ∉ Nz' := by
        by_contra hall; push_neg at hall
        have hsub : G.neighborFinset t1 ∩ N1 ⊆ {t2} := by
          intro w hw
          have htw := (mem_neighborFinset G t1 w).mp (mem_inter.mp hw).1
          have hwz := hall w (mem_inter.mp hw).2 htw
          rw [hNz_eq'] at hwz; simp only [mem_insert, mem_singleton] at hwz ⊢
          rcases hwz with h | h; exact (htw.ne h.symm).elim; exact h
        have := card_le_card hsub; rw [hdeg_N1 t1 ht1N1, card_singleton] at this; omega
      obtain ⟨u, huN1, ht1u, hu_not_Nz⟩ := hex_u
      have hu_not_q : u ≠ q := fun h => by
        rw [h] at ht1u
        have : t1 ∈ (G.neighborFinset q ∩ N1).erase p :=
          mem_erase.mpr ⟨fun h' => Finset.disjoint_left.mp hdxz' (h' ▸ hp) ht1z,
            mem_inter.mpr ⟨(mem_neighborFinset G q t1).mpr ht1u.symm, ht1N1⟩⟩
        rw [hreq, mem_singleton] at this; exact Finset.disjoint_left.mp hdyz' hry (this ▸ ht1z)
      have hu_not_r : u ≠ r := fun h => by
        rw [h] at ht1u
        have : t1 ∈ (G.neighborFinset r ∩ N1).erase q :=
          mem_erase.mpr ⟨fun h' => Finset.disjoint_left.mp hdyz' (h' ▸ hq) ht1z,
            mem_inter.mpr ⟨(mem_neighborFinset G r t1).mpr ht1u.symm, ht1N1⟩⟩
        rw [hseq, mem_singleton] at this; exact Finset.disjoint_left.mp hdxz' hsx (this ▸ ht1z)
      have hu_Nx : u ∈ Nx' := by
        rw [hN1'] at huN1; simp only [mem_union] at huN1
        rcases huN1 with (h | h) | h
        · exact h
        · rw [hNy_eq'] at h; simp only [mem_insert, mem_singleton] at h; rcases h with h | h; exact (hu_not_q h).elim; exact (hu_not_r h).elim
        · exact (hu_not_Nz h).elim
      rw [hNx_eq'] at hu_Nx; simp only [mem_insert, mem_singleton] at hu_Nx
      rcases hu_Nx with hup | hus
      · rw [hup] at ht1u
        exact no_c8_of_no_pow2_cycle hno hca' hab' hby' hyq hpq.symm ht1u.symm hzt1.symm hcz'.symm
          (by
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq, List.nodup_nil,
              not_false_eq_true, and_true]
            refine ⟨⟨hac_n.symm, hbc_n.symm, hcy_n, (hneTX q hqW c' hc').symm, (hneTX p hpW c' hc').symm, (hneTX t1 ht1W c' hc').symm, hcz_n⟩,
                    ⟨hab_n, hay_n, (hneTX q hqW a' ha').symm, (hneTX p hpW a' ha').symm, (hneTX t1 ht1W a' ha').symm, haz_n⟩,
                    ⟨hby_n, (hneTX q hqW b' hb').symm, (hneTX p hpW b' hb').symm, (hneTX t1 ht1W b' hb').symm, hbz_n⟩,
                    ⟨(hneTX q hqW y' hy').symm, (hneTX p hpW y' hy').symm, (hneTX t1 ht1W y' hy').symm, hyz_n⟩,
                    ⟨hpq.ne.symm, fun h => Finset.disjoint_left.mp hdyz' hq (h ▸ ht1z), hneTX q hqW z' hz'⟩,
                    ⟨ht1u.ne.symm, hneTX p hpW z' hz'⟩, hneTX t1 ht1W z' hz'⟩)
      · rw [hus] at ht1u
        have hsW := (mem_inter.mp (hNx' ▸ hsx)).2
        exact no_c8_of_no_pow2_cycle hno hca' hab' hby' hyr hrs ht1u.symm hzt1.symm hcz'.symm
          (by
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq, List.nodup_nil,
              not_false_eq_true, and_true]
            refine ⟨⟨hac_n.symm, hbc_n.symm, hcy_n, (hneTX r hrW c' hc').symm, (hneTX s hsW c' hc').symm, (hneTX t1 ht1W c' hc').symm, hcz_n⟩,
                    ⟨hab_n, hay_n, (hneTX r hrW a' ha').symm, (hneTX s hsW a' ha').symm, (hneTX t1 ht1W a' ha').symm, haz_n⟩,
                    ⟨hby_n, (hneTX r hrW b' hb').symm, (hneTX s hsW b' hb').symm, (hneTX t1 ht1W b' hb').symm, hbz_n⟩,
                    ⟨(hneTX r hrW y' hy').symm, (hneTX s hsW y' hy').symm, (hneTX t1 ht1W y' hy').symm, hyz_n⟩,
                    ⟨hrs.ne, fun h => Finset.disjoint_left.mp hdyz' hry (h ▸ ht1z), hneTX r hrW z' hz'⟩,
                    ⟨ht1u.ne.symm, hneTX s hsW z' hz'⟩, hneTX t1 ht1W z' hz'⟩)
    · have hsW := (mem_inter.mp (hNz' ▸ hsz)).2
      have hzs := (mem_neighborFinset G z' s).mp (mem_inter.mp (hNz' ▸ hsz)).1
      exact no_c8_of_no_pow2_cycle hno hax' hxp hpq hqr hrs hzs.symm hcz'.symm hca'
        (by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq, List.nodup_nil,
            not_false_eq_true, and_true]
          refine ⟨⟨hax_n, (hneTX p hpW a' ha').symm, (hneTX q hqW a' ha').symm, (hneTX r hrW a' ha').symm, (hneTX s hsW a' ha').symm, haz_n, hac_n⟩,
                  ⟨(hneTX p hpW x' hx').symm, (hneTX q hqW x' hx').symm, (hneTX r hrW x' hx').symm, (hneTX s hsW x' hx').symm, hxz_n, hcx_n.symm⟩,
                  ⟨hpq.ne, fun h => Finset.disjoint_left.mp hdxy' hp (h ▸ hry), hsp.symm, hneTX p hpW z' hz', hneTX p hpW c' hc'⟩,
                  ⟨hqr.ne, hsq.symm, hneTX q hqW z' hz', hneTX q hqW c' hc'⟩,
                  ⟨hrs.ne, hneTX r hrW z' hz', hneTX r hrW c' hc'⟩,
                  ⟨hneTX s hsW z' hz', hneTX s hsW c' hc'⟩, hcz_n.symm⟩)
  · have hrW := (mem_inter.mp (hNz' ▸ hrz)).2
    have hzr := (mem_neighborFinset G z' r).mp (mem_inter.mp (hNz' ▸ hrz)).1
    exact no_c8_of_no_pow2_cycle hno hab' hbc' hcz' hzr hqr.symm hpq.symm hxp.symm hax'.symm
      (by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq, List.nodup_nil,
          not_false_eq_true, and_true]
        refine ⟨⟨hab_n, hac_n, haz_n, (hneTX r hrW a' ha').symm, (hneTX q hqW a' ha').symm, (hneTX p hpW a' ha').symm, hax_n⟩,
                ⟨hbc_n, hbz_n, (hneTX r hrW b' hb').symm, (hneTX q hqW b' hb').symm, (hneTX p hpW b' hb').symm, hbx_n⟩,
                ⟨hcz_n, (hneTX r hrW c' hc').symm, (hneTX q hqW c' hc').symm, (hneTX p hpW c' hc').symm, hcx_n⟩,
                ⟨(hneTX r hrW z' hz').symm, (hneTX q hqW z' hz').symm, (hneTX p hpW z' hz').symm, hxz_n.symm⟩,
                ⟨hqr.ne.symm, fun h => Finset.disjoint_left.mp hdxz' hp (h ▸ hrz), hneTX r hrW x' hx'⟩,
                ⟨hpq.ne.symm, hneTX q hqW x' hx'⟩, hneTX p hpW x' hx'⟩)

private lemma case1_disjoint {V : Type} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj]
    (hcard10 : 10 < Fintype.card V) (hcard16 : Fintype.card V ≤ 16) (heven : Fintype.card V % 2 = 0)
    (hdeg : ∀ x, G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hno4 : ∀ a b c d : V, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → a ≠ c → b ≠ d → False)
    (a b c x y z : V) (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a)
    (hax : G.Adj a x) (hby : G.Adj b y) (hcz : G.Adj c z)
    (TX W Nx Ny Nz : Finset V)
    (hTX : TX = {a, b, c, x, y, z}) (hTX_card : TX.card = 6) (hTX_nodup : ([a, b, c, x, y, z] : List V).Nodup)
    (hW : W = Finset.univ \ TX)
    (hNx : Nx = G.neighborFinset x ∩ W) (hNy : Ny = G.neighborFinset y ∩ W) (hNz : Nz = G.neighborFinset z ∩ W)
    (hNx_c : Nx.card = 2) (hNy_c : Ny.card = 2) (hNz_c : Nz.card = 2)
    (hxy_d : Disjoint Nx Ny) (hxz_d : Disjoint Nx Nz) (hyz_d : Disjoint Ny Nz)
    (hT_nbrs : G.neighborFinset a = {b, c, x} ∧ G.neighborFinset b = {a, c, y} ∧ G.neighborFinset c = {a, b, z})
    (hno_tri_p4 : ∀ u v p q r : V,
      ((u = x ∧ v = y ∧ p ∈ Nx ∧ q ∈ Ny) ∨ (u = x ∧ v = z ∧ p ∈ Nx ∧ q ∈ Nz) ∨
       (u = y ∧ v = z ∧ p ∈ Ny ∧ q ∈ Nz)) →
      r ∈ W → r ∉ Nx → r ∉ Ny → r ∉ Nz → G.Adj p r → G.Adj r q → False) : False := by
  obtain ⟨N1, hN1⟩ : ∃ s, s = Nx ∪ Ny ∪ Nz := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ s, s = W \ N1 := ⟨_, rfl⟩
  have hN1_sub_W : N1 ⊆ W := by
    rw [hN1]; refine union_subset (union_subset ?_ ?_) ?_
    · rw [hNx]; exact inter_subset_right
    · rw [hNy]; exact inter_subset_right
    · rw [hNz]; exact inter_subset_right
  have hN1_card : N1.card = 6 := by
    rw [hN1, card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hxz_d, hyz_d⟩),
      card_union_of_disjoint hxy_d, hNx_c, hNy_c, hNz_c]
  have hW_card : W.card = Fintype.card V - 6 := by
    rw [hW, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hTX_card]
  have hR_card : R.card = Fintype.card V - 12 := by
    rw [hR, Finset.card_sdiff, inter_eq_left.mpr hN1_sub_W, hW_card, hN1_card]; omega
  by_cases hR0 : R.card = 0
  · have hW_eq_N1 : W = N1 := (Finset.eq_of_subset_of_card_le hN1_sub_W (by
      have h1 : W.card = 6 := by rw [hW, card_sdiff, inter_univ, card_univ, hTX_card]; omega
      omega)).symm
    have hxTX : x ∈ TX := hTX ▸ by simp
    have hyTX : y ∈ TX := hTX ▸ by simp
    have hzTX : z ∈ TX := hTX ▸ by simp
    have hdeg_N1 : ∀ v ∈ N1, (G.neighborFinset v ∩ N1).card = 2 := by
      intro v hv
      have hvW : v ∈ W := hW_eq_N1 ▸ hv
      have hsub_u : G.neighborFinset v = (G.neighborFinset v ∩ TX) ∪ (G.neighborFinset v ∩ N1) := by
        ext w; simp only [mem_union, mem_inter]
        constructor
        · intro hw; by_cases h : w ∈ TX; exact Or.inl ⟨hw, h⟩
          exact Or.inr ⟨hw, hW_eq_N1 ▸ hW ▸ mem_sdiff.mpr ⟨mem_univ w, h⟩⟩
        · rintro (⟨hw, _⟩ | ⟨hw, _⟩) <;> exact hw
      have hd_u : Disjoint (G.neighborFinset v ∩ TX) (G.neighborFinset v ∩ N1) :=
        Finset.disjoint_left.mpr fun w h1 h2 => (mem_sdiff.mp (hW ▸ hW_eq_N1 ▸ (mem_inter.mp h2).2)).2 (mem_inter.mp h1).2
      have hTX1 : (G.neighborFinset v ∩ TX).card = 1 := by
        have hv_cases : v ∈ Nx ∨ v ∈ Ny ∨ v ∈ Nz := by rw [hN1] at hv; simp only [mem_union] at hv; tauto
        have hno_abc : ∀ t ∈ ({a, b, c} : Finset V), ¬ G.Adj v t := by
          intro t ht hvt; simp only [mem_insert, mem_singleton] at ht
          rcases ht with h | h | h
          · rw [h] at hvt; have hm : v ∈ ({b, c, x} : Finset V) := hT_nbrs.1 ▸ (mem_neighborFinset G a v).mpr hvt.symm
            exact (mem_sdiff.mp (hW ▸ hvW)).2 (hTX ▸ by simp only [mem_insert, mem_singleton] at hm ⊢; rcases hm with h' | h' | h' <;> simp [h'])
          · rw [h] at hvt; have hm : v ∈ ({a, c, y} : Finset V) := hT_nbrs.2.1 ▸ (mem_neighborFinset G b v).mpr hvt.symm
            exact (mem_sdiff.mp (hW ▸ hvW)).2 (hTX ▸ by simp only [mem_insert, mem_singleton] at hm ⊢; rcases hm with h' | h' | h' <;> simp [h'])
          · rw [h] at hvt; have hm : v ∈ ({a, b, z} : Finset V) := hT_nbrs.2.2 ▸ (mem_neighborFinset G c v).mpr hvt.symm
            exact (mem_sdiff.mp (hW ▸ hvW)).2 (hTX ▸ by simp only [mem_insert, mem_singleton] at hm ⊢; rcases hm with h' | h' | h' <;> simp [h'])
        rcases hv_cases with hvx | hvy | hvz
        · have heq : G.neighborFinset v ∩ TX = {x} := by
            ext t; simp only [mem_inter, mem_neighborFinset, mem_singleton]; constructor
            · rintro ⟨hvt, ht⟩; rw [hTX] at ht; simp only [mem_insert, mem_singleton] at ht
              rcases ht with h | h | h | h | h | h
              · exact (hno_abc t (by simp [h]) hvt).elim
              · exact (hno_abc t (by simp [h]) hvt).elim
              · exact (hno_abc t (by simp [h]) hvt).elim
              · exact h
              · rw [h] at hvt; exact (Finset.disjoint_left.mp hxy_d hvx (hNy ▸ mem_inter.mpr ⟨(mem_neighborFinset G y v).mpr hvt.symm, hvW⟩)).elim
              · rw [h] at hvt; exact (Finset.disjoint_left.mp hxz_d hvx (hNz ▸ mem_inter.mpr ⟨(mem_neighborFinset G z v).mpr hvt.symm, hvW⟩)).elim
            · rintro h; rw [h]; exact ⟨((mem_neighborFinset G x v).mp (mem_inter.mp (hNx ▸ hvx)).1).symm, hxTX⟩
          rw [heq, card_singleton]
        · have heq : G.neighborFinset v ∩ TX = {y} := by
            ext t; simp only [mem_inter, mem_neighborFinset, mem_singleton]; constructor
            · rintro ⟨hvt, ht⟩; rw [hTX] at ht; simp only [mem_insert, mem_singleton] at ht
              rcases ht with h | h | h | h | h | h
              · exact (hno_abc t (by simp [h]) hvt).elim
              · exact (hno_abc t (by simp [h]) hvt).elim
              · exact (hno_abc t (by simp [h]) hvt).elim
              · rw [h] at hvt; exact (Finset.disjoint_right.mp hxy_d hvy (hNx ▸ mem_inter.mpr ⟨(mem_neighborFinset G x v).mpr hvt.symm, hvW⟩)).elim
              · exact h
              · rw [h] at hvt; exact (Finset.disjoint_left.mp hyz_d hvy (hNz ▸ mem_inter.mpr ⟨(mem_neighborFinset G z v).mpr hvt.symm, hvW⟩)).elim
            · rintro h; rw [h]; exact ⟨((mem_neighborFinset G y v).mp (mem_inter.mp (hNy ▸ hvy)).1).symm, hyTX⟩
          rw [heq, card_singleton]
        · have heq : G.neighborFinset v ∩ TX = {z} := by
            ext t; simp only [mem_inter, mem_neighborFinset, mem_singleton]; constructor
            · rintro ⟨hvt, ht⟩; rw [hTX] at ht; simp only [mem_insert, mem_singleton] at ht
              rcases ht with h | h | h | h | h | h
              · exact (hno_abc t (by simp [h]) hvt).elim
              · exact (hno_abc t (by simp [h]) hvt).elim
              · exact (hno_abc t (by simp [h]) hvt).elim
              · rw [h] at hvt; exact (Finset.disjoint_right.mp hxz_d hvz (hNx ▸ mem_inter.mpr ⟨(mem_neighborFinset G x v).mpr hvt.symm, hvW⟩)).elim
              · rw [h] at hvt; exact (Finset.disjoint_right.mp hyz_d hvz (hNy ▸ mem_inter.mpr ⟨(mem_neighborFinset G y v).mpr hvt.symm, hvW⟩)).elim
              · exact h
            · rintro h; rw [h]; exact ⟨((mem_neighborFinset G z v).mp (mem_inter.mp (hNz ▸ hvz)).1).symm, hzTX⟩
          rw [heq, card_singleton]
      have h3 : (G.neighborFinset v).card = 3 := by rw [card_neighborFinset_eq_degree, hdeg v]
      rw [hsub_u, card_union_of_disjoint hd_u, hTX1] at h3; omega
    obtain ⟨p1, p2, _hp12, hNx_eq⟩ := Finset.card_eq_two.mp hNx_c
    have hp1x : p1 ∈ Nx := hNx_eq ▸ by simp
    have hp1N1 : p1 ∈ N1 := hN1 ▸ mem_union_left _ (mem_union_left _ hp1x)
    have hex_out : ∃ w ∈ N1, G.Adj p1 w ∧ w ∉ Nx := by
      by_contra hall; push_neg at hall
      have hsub : G.neighborFinset p1 ∩ N1 ⊆ {p2} := by
        intro w hw
        have hpw := (mem_neighborFinset G p1 w).mp (mem_inter.mp hw).1
        have hwx := hall w (mem_inter.mp hw).2 hpw
        rw [hNx_eq] at hwx; simp only [mem_insert, mem_singleton] at hwx ⊢
        rcases hwx with h | h; exact (hpw.ne h.symm).elim; exact h
      have := card_le_card hsub; rw [hdeg_N1 p1 hp1N1, card_singleton] at this; omega
    obtain ⟨q, hqN1, hp1q, hq_not_Nx⟩ := hex_out
    have hq_yz : q ∈ Ny ∨ q ∈ Nz := by rw [hN1] at hqN1; simp only [mem_union] at hqN1; tauto
    rcases hq_yz with hqNy | hqNz
    · exact case1_r0_kill_xy G hno hno4 TX W N1 hW hdeg_N1 a b c x y z Nx Ny Nz hab hbc hca hax hby hcz hTX hTX_nodup hN1 hNx hNy hNz hNx_c hNy_c hNz_c hxy_d hxz_d hyz_d p1 hp1x q hqNy hp1q
    · have hnd_swap : ([a, c, b, x, z, y] : List V).Nodup := by
        have h := hTX_nodup
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq, List.nodup_nil, not_false_eq_true, and_true] at h ⊢
        rcases h with ⟨⟨a1, a2, a3, a4, a5⟩, ⟨b1, b2, b3, b4⟩, ⟨c1, c2, c3⟩, ⟨d1, d2⟩, e1⟩
        exact ⟨⟨a2, a1, a3, a5, a4⟩, ⟨b1.symm, c1, c3, c2⟩, ⟨b2, b4, b3⟩, ⟨d2, d1⟩, e1.symm⟩
      exact case1_r0_kill_xy G hno hno4 TX W N1 hW hdeg_N1 a c b x z y Nx Nz Ny hca.symm hbc.symm hab.symm hax hcz hby
        (by rw [hTX]; ext w; simp only [mem_insert, mem_singleton]; constructor <;> (rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp))
        hnd_swap
        (by rw [hN1]; ext w; simp only [mem_union]; tauto)
        hNx hNz hNy hNx_c hNz_c hNy_c hxz_d hxy_d hyz_d.symm p1 hp1x q hqNz hp1q
  · have hR_ne : R.Nonempty := Finset.card_pos.mp (by omega)
    have hR_le4 : R.card ≤ 4 := by omega
    have hR_ne3 : R.card ≠ 3 := by omega
    -- Every r ∈ R has <= 1 neighbor in N1 and 0 neighbors in TX
    have hmin : ∀ r ∈ R, 2 ≤ (G.neighborFinset r ∩ R).card := by
      intro r hr
      have hrW : r ∈ W := (mem_sdiff.mp (hR ▸ hr)).1
      have hr_not_N1 : r ∉ N1 := (mem_sdiff.mp (hR ▸ hr)).2
      have hr_not_TX : r ∉ TX := (mem_sdiff.mp (hW ▸ hrW)).2
      have hr_not_Nx : r ∉ Nx := fun h => hr_not_N1 (hN1 ▸ mem_union_left Nz (mem_union_left Ny h))
      have hr_not_Ny : r ∉ Ny := fun h => hr_not_N1 (hN1 ▸ mem_union_left Nz (mem_union_right Nx h))
      have hr_not_Nz : r ∉ Nz := fun h => hr_not_N1 (hN1 ▸ mem_union_right (Nx ∪ Ny) h)
      have hno_TX : Disjoint (G.neighborFinset r) TX := by
        rw [Finset.disjoint_right]; intro t ht hrt
        have htr : G.Adj t r := ((mem_neighborFinset G r t).mp hrt).symm
        rw [hTX] at ht; simp only [mem_insert, mem_singleton] at ht
        rcases ht with h | h | h | h | h | h
        · rw [h] at htr; have hr_in : r ∈ ({b, c, x} : Finset V) := hT_nbrs.1 ▸ (mem_neighborFinset G a r).mpr htr
          exact hr_not_TX (hTX ▸ by simp only [mem_insert, mem_singleton] at hr_in ⊢; rcases hr_in with h' | h' | h' <;> simp [h'])
        · rw [h] at htr; have hr_in : r ∈ ({a, c, y} : Finset V) := hT_nbrs.2.1 ▸ (mem_neighborFinset G b r).mpr htr
          exact hr_not_TX (hTX ▸ by simp only [mem_insert, mem_singleton] at hr_in ⊢; rcases hr_in with h' | h' | h' <;> simp [h'])
        · rw [h] at htr; have hr_in : r ∈ ({a, b, z} : Finset V) := hT_nbrs.2.2 ▸ (mem_neighborFinset G c r).mpr htr
          exact hr_not_TX (hTX ▸ by simp only [mem_insert, mem_singleton] at hr_in ⊢; rcases hr_in with h' | h' | h' <;> simp [h'])
        · rw [h] at htr; exact hr_not_Nx (hNx ▸ mem_inter.mpr ⟨(mem_neighborFinset G x r).mpr htr, hrW⟩)
        · rw [h] at htr; exact hr_not_Ny (hNy ▸ mem_inter.mpr ⟨(mem_neighborFinset G y r).mpr htr, hrW⟩)
        · rw [h] at htr; exact hr_not_Nz (hNz ▸ mem_inter.mpr ⟨(mem_neighborFinset G z r).mpr htr, hrW⟩)
      have hle1 : (G.neighborFinset r ∩ N1).card ≤ 1 := by
        by_contra hgt1
        obtain ⟨p, hpm, q, hqm, hpq⟩ := Finset.one_lt_card.mp (by omega : 1 < (G.neighborFinset r ∩ N1).card)
        have hpr : G.Adj p r := ((mem_neighborFinset G r p).mp (mem_inter.mp hpm).1).symm
        have hrq : G.Adj r q := (mem_neighborFinset G r q).mp (mem_inter.mp hqm).1
        have hpN1 : p ∈ N1 := (mem_inter.mp hpm).2
        have hqN1 : q ∈ N1 := (mem_inter.mp hqm).2
        rw [hN1] at hpN1 hqN1; simp only [mem_union] at hpN1 hqN1
        rcases hpN1 with (hp | hp) | hp <;> rcases hqN1 with (hq | hq) | hq
        · exact hno4 x p r q ((mem_neighborFinset G x p).mp (mem_inter.mp (hNx ▸ hp)).1) hpr hrq
            ((mem_neighborFinset G x q).mp (mem_inter.mp (hNx ▸ hq)).1).symm
            (fun h => hr_not_TX (hTX ▸ by simp [h])) hpq
        · exact hno_tri_p4 x y p q r (Or.inl ⟨rfl, rfl, hp, hq⟩) hrW hr_not_Nx hr_not_Ny hr_not_Nz hpr hrq
        · exact hno_tri_p4 x z p q r (Or.inr (Or.inl ⟨rfl, rfl, hp, hq⟩)) hrW hr_not_Nx hr_not_Ny hr_not_Nz hpr hrq
        · exact hno_tri_p4 x y q p r (Or.inl ⟨rfl, rfl, hq, hp⟩) hrW hr_not_Nx hr_not_Ny hr_not_Nz hrq.symm hpr.symm
        · exact hno4 y p r q ((mem_neighborFinset G y p).mp (mem_inter.mp (hNy ▸ hp)).1) hpr hrq
            ((mem_neighborFinset G y q).mp (mem_inter.mp (hNy ▸ hq)).1).symm
            (fun h => hr_not_TX (hTX ▸ by simp [h])) hpq
        · exact hno_tri_p4 y z p q r (Or.inr (Or.inr ⟨rfl, rfl, hp, hq⟩)) hrW hr_not_Nx hr_not_Ny hr_not_Nz hpr hrq
        · exact hno_tri_p4 x z q p r (Or.inr (Or.inl ⟨rfl, rfl, hq, hp⟩)) hrW hr_not_Nx hr_not_Ny hr_not_Nz hrq.symm hpr.symm
        · exact hno_tri_p4 y z q p r (Or.inr (Or.inr ⟨rfl, rfl, hq, hp⟩)) hrW hr_not_Nx hr_not_Ny hr_not_Nz hrq.symm hpr.symm
        · exact hno4 z p r q ((mem_neighborFinset G z p).mp (mem_inter.mp (hNz ▸ hp)).1) hpr hrq
            ((mem_neighborFinset G z q).mp (mem_inter.mp (hNz ▸ hq)).1).symm
            (fun h => hr_not_TX (hTX ▸ by simp [h])) hpq
      have hpart : G.neighborFinset r ⊆ (G.neighborFinset r ∩ N1) ∪ (G.neighborFinset r ∩ R) := by
        intro w hw
        have hw_not_TX : w ∉ TX := Finset.disjoint_left.mp hno_TX hw
        have hwW : w ∈ W := hW ▸ mem_sdiff.mpr ⟨mem_univ w, hw_not_TX⟩
        by_cases hwN1 : w ∈ N1
        · exact mem_union_left _ (mem_inter.mpr ⟨hw, hwN1⟩)
        · exact mem_union_right _ (mem_inter.mpr ⟨hw, hR ▸ mem_sdiff.mpr ⟨hwW, hwN1⟩⟩)
      have h3 : 3 ≤ (G.neighborFinset r ∩ N1).card + (G.neighborFinset r ∩ R).card := by
        calc 3 = (G.neighborFinset r).card := by rw [card_neighborFinset_eq_degree, hdeg r]
          _ ≤ ((G.neighborFinset r ∩ N1) ∪ (G.neighborFinset r ∩ R)).card := card_le_card hpart
          _ ≤ (G.neighborFinset r ∩ N1).card + (G.neighborFinset r ∩ R).card := card_union_le _ _
      omega
    -- Now |R| ∈ {2, 4} and min deg >= 2 in R!
    have hno3 : R.card ≠ 3 := hR_ne3
    -- Call no_c4_free_le4_mindeg2 (note R.card = 3 is excluded; let's check R.card = 2 directly too)
    by_cases hR2 : R.card ≤ 2
    · obtain ⟨r1, hr1⟩ := hR_ne
      have hsub : G.neighborFinset r1 ∩ R ⊆ R.erase r1 := by
        intro w hw; exact mem_erase.mpr ⟨((mem_neighborFinset G r1 w).mp (mem_inter.mp hw).1).ne.symm, (mem_inter.mp hw).2⟩
      have := card_le_card hsub; rw [card_erase_of_mem hr1] at this; have := hmin r1 hr1; omega
    · have hR4 : R.card = 4 := by omega
      exact no_c4_free_le4_mindeg2 G hno4 hR_ne (by omega) hR_ne3 hmin


  -- Case 2a: u ∈ Nx ∩ Ny ∩ Nz
private lemma case2a_all_share {V : Type} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj]
    (hcard16 : Fintype.card V ≤ 16) (hdeg : ∀ x, G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hno4 : ∀ a b c d : V, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → a ≠ c → b ≠ d → False)
    (a b c x y z u : V) (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a)
    (hax : G.Adj a x) (hby : G.Adj b y) (hcz : G.Adj c z)
    (hux : G.Adj u x) (huy : G.Adj u y) (huz : G.Adj u z)
    (S : Finset V) (hS : S = {a, b, c, x, y, z, u}) (hS_card : S.card = 7)
    (hS_nodup : ([a, b, c, x, y, z, u] : List V).Nodup)
    (x1 y1 z1 : V) (hx1S : x1 ∉ S) (hy1S : y1 ∉ S) (hz1S : z1 ∉ S)
    (hxx1 : G.Adj x x1) (hyy1 : G.Adj y y1) (hzz1 : G.Adj z z1)
    (hno_S_R : ∀ r : V, r ∉ S → ∀ s ∈ S, G.Adj r s → (r = x1 ∧ s = x) ∨ (r = y1 ∧ s = y) ∨ (r = z1 ∧ s = z)) :
    False := by
  have hx1_ne_y1 : x1 ≠ y1 := fun h => by
    subst h; exact hno4 x u y x1 hux.symm huy hyy1 hxx1.symm
      (by simp only [List.nodup_cons, List.mem_cons, not_or, ← ne_eq] at hS_nodup; exact hS_nodup.2.2.2.1.1)
      (fun h' => hx1S (hS ▸ by simp [h']))
  have hx1_ne_z1 : x1 ≠ z1 := fun h => by
    subst h; exact hno4 x u z x1 hux.symm huz hzz1 hxx1.symm
      (by simp only [List.nodup_cons, List.mem_cons, not_or, ← ne_eq] at hS_nodup; exact hS_nodup.2.2.2.1.2.1)
      (fun h' => hx1S (hS ▸ by simp [h']))
  have hy1_ne_z1 : y1 ≠ z1 := fun h => by
    subst h; exact hno4 y u z y1 huy.symm huz hzz1 hyy1.symm
      (by simp only [List.nodup_cons, List.mem_cons, not_or, ← ne_eq] at hS_nodup; exact hS_nodup.2.2.2.2.1.1)
      (fun h' => hy1S (hS ▸ by simp [h']))
  obtain ⟨X1, hX1⟩ : ∃ s : Finset V, s = {x1, y1, z1} := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ s : Finset V, s = Finset.univ \ (S ∪ X1) := ⟨_, rfl⟩
  have hX1_card : X1.card = 3 := by
    rw [hX1]; simp [hx1_ne_y1, hx1_ne_z1, hy1_ne_z1]
  have hS_disj_X1 : Disjoint S X1 := by
    rw [hX1, Finset.disjoint_right]; intro w hw
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl; exact hx1S; exact hy1S; exact hz1S
  have hR_card : R.card ≤ 6 := by
    have : R.card = Fintype.card V - (S ∪ X1).card := by
      rw [hR, card_sdiff, inter_univ, card_univ]
    rw [card_union_of_disjoint hS_disj_X1, hS_card, hX1_card] at this; omega
  have hnotS : ∀ r ∈ R, r ∉ S := fun r hr h => (mem_sdiff.mp (hR ▸ hr)).2 (mem_union_left X1 h)
  have hnotX1 : ∀ r ∈ R, r ∉ X1 := fun r hr h => (mem_sdiff.mp (hR ▸ hr)).2 (mem_union_right S h)
  have hR_no_S : ∀ r ∈ R, ∀ s ∈ S, ¬ G.Adj r s := by
    intro r hr s hs hrs
    rcases hno_S_R r (hnotS r hr) s hs hrs with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · exact hnotX1 r hr (hX1 ▸ by simp [h])
    · exact hnotX1 r hr (hX1 ▸ by simp [h])
    · exact hnotX1 r hr (hX1 ▸ by simp [h])
  -- Concrete C8 helper for len-2 path in R between x1,y1 / x1,z1 / y1,z1
  have hdisj_xy : Disjoint (G.neighborFinset x1 ∩ R) (G.neighborFinset y1 ∩ R) := by
    rw [Finset.disjoint_left]; intro r hrx hry
    have hrR : r ∈ R := (mem_inter.mp hrx).2
    have hrS : r ∉ S := hnotS r hrR
    have hrX : r ∉ X1 := hnotX1 r hrR
    have h1 : G.Adj x1 r := (mem_neighborFinset G x1 r).mp (mem_inter.mp hrx).1
    have h2 : G.Adj r y1 := ((mem_neighborFinset G y1 r).mp (mem_inter.mp hry).1).symm
    exact no_c8_of_no_pow2_cycle hno hxx1 h1 h2 hyy1.symm hby.symm hbc hca hax
      (by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq, List.nodup_nil,
          not_false_eq_true, and_true] at hS_nodup ⊢
        have hr_ne : ∀ w ∈ S, r ≠ w := fun w hw h => hrS (h ▸ hw)
        have hx1_ne : ∀ w ∈ S, x1 ≠ w := fun w hw h => hx1S (h ▸ hw)
        have hy1_ne : ∀ w ∈ S, y1 ≠ w := fun w hw h => hy1S (h ▸ hw)
        have hrx1 : r ≠ x1 := fun h => hrX (hX1 ▸ by simp [h])
        have hry1 : r ≠ y1 := fun h => hrX (hX1 ▸ by simp [h])
        have haS : a ∈ S := hS ▸ by simp
        have hbS : b ∈ S := hS ▸ by simp
        have hcS : c ∈ S := hS ▸ by simp
        have hxS : x ∈ S := hS ▸ by simp
        have hyS : y ∈ S := hS ▸ by simp
        refine ⟨⟨(hx1_ne x hxS).symm, (hr_ne x hxS).symm, (hy1_ne x hxS).symm, hS_nodup.2.2.2.1.1,
                 hS_nodup.2.1.2.1.symm, hS_nodup.2.2.1.1.symm, hS_nodup.1.2.2.1.symm⟩,
                ⟨hrx1.symm, hx1_ne_y1, hx1_ne y hyS, hx1_ne b hbS, hx1_ne c hcS, hx1_ne a haS⟩,
                ⟨hry1, hr_ne y hyS, hr_ne b hbS, hr_ne c hcS, hr_ne a haS⟩,
                ⟨hy1_ne y hyS, hy1_ne b hbS, hy1_ne c hcS, hy1_ne a haS⟩,
                ⟨hS_nodup.2.1.2.2.1.symm, hS_nodup.2.2.1.2.1.symm, hS_nodup.1.2.2.2.1.symm⟩,
                ⟨hS_nodup.2.1.1, hS_nodup.1.1.symm⟩, hS_nodup.1.2.1.symm⟩)
  have hdisj_xz : Disjoint (G.neighborFinset x1 ∩ R) (G.neighborFinset z1 ∩ R) := by
    rw [Finset.disjoint_left]; intro r hrx hrz
    have hrR : r ∈ R := (mem_inter.mp hrx).2
    have hrS : r ∉ S := hnotS r hrR
    have hrX : r ∉ X1 := hnotX1 r hrR
    have h1 : G.Adj x1 r := (mem_neighborFinset G x1 r).mp (mem_inter.mp hrx).1
    have h2 : G.Adj r z1 := ((mem_neighborFinset G z1 r).mp (mem_inter.mp hrz).1).symm
    exact no_c8_of_no_pow2_cycle hno hxx1 h1 h2 hzz1.symm hcz.symm hbc.symm hab.symm hax
      (by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq, List.nodup_nil,
          not_false_eq_true, and_true] at hS_nodup ⊢
        have hr_ne : ∀ w ∈ S, r ≠ w := fun w hw h => hrS (h ▸ hw)
        have hx1_ne : ∀ w ∈ S, x1 ≠ w := fun w hw h => hx1S (h ▸ hw)
        have hz1_ne : ∀ w ∈ S, z1 ≠ w := fun w hw h => hz1S (h ▸ hw)
        have hrx1 : r ≠ x1 := fun h => hrX (hX1 ▸ by simp [h])
        have hrz1 : r ≠ z1 := fun h => hrX (hX1 ▸ by simp [h])
        have haS : a ∈ S := hS ▸ by simp
        have hbS : b ∈ S := hS ▸ by simp
        have hcS : c ∈ S := hS ▸ by simp
        have hxS : x ∈ S := hS ▸ by simp
        have hzS : z ∈ S := hS ▸ by simp
        refine ⟨⟨(hx1_ne x hxS).symm, (hr_ne x hxS).symm, (hz1_ne x hxS).symm, hS_nodup.2.2.2.1.2.1,
                 hS_nodup.2.2.1.1.symm, hS_nodup.2.1.2.1.symm, hS_nodup.1.2.2.1.symm⟩,
                ⟨hrx1.symm, hx1_ne_z1, hx1_ne z hzS, hx1_ne c hcS, hx1_ne b hbS, hx1_ne a haS⟩,
                ⟨hrz1, hr_ne z hzS, hr_ne c hcS, hr_ne b hbS, hr_ne a haS⟩,
                ⟨hz1_ne z hzS, hz1_ne c hcS, hz1_ne b hbS, hz1_ne a haS⟩,
                ⟨hS_nodup.2.2.1.2.2.1.symm, hS_nodup.2.1.2.2.2.1.symm, hS_nodup.1.2.2.2.2.1.symm⟩,
                ⟨hS_nodup.2.1.1.symm, hS_nodup.1.2.1.symm⟩, hS_nodup.1.1.symm⟩)
  have hdisj_yz : Disjoint (G.neighborFinset y1 ∩ R) (G.neighborFinset z1 ∩ R) := by
    rw [Finset.disjoint_left]; intro r hry hrz
    have hrR : r ∈ R := (mem_inter.mp hry).2
    have hrS : r ∉ S := hnotS r hrR
    have hrX : r ∉ X1 := hnotX1 r hrR
    have h1 : G.Adj y1 r := (mem_neighborFinset G y1 r).mp (mem_inter.mp hry).1
    have h2 : G.Adj r z1 := ((mem_neighborFinset G z1 r).mp (mem_inter.mp hrz).1).symm
    exact no_c8_of_no_pow2_cycle hno hyy1 h1 h2 hzz1.symm hcz.symm hca hab hby
      (by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq, List.nodup_nil,
          not_false_eq_true, and_true] at hS_nodup ⊢
        have hr_ne : ∀ w ∈ S, r ≠ w := fun w hw h => hrS (h ▸ hw)
        have hy1_ne : ∀ w ∈ S, y1 ≠ w := fun w hw h => hy1S (h ▸ hw)
        have hz1_ne : ∀ w ∈ S, z1 ≠ w := fun w hw h => hz1S (h ▸ hw)
        have hry1 : r ≠ y1 := fun h => hrX (hX1 ▸ by simp [h])
        have hrz1 : r ≠ z1 := fun h => hrX (hX1 ▸ by simp [h])
        have haS : a ∈ S := hS ▸ by simp
        have hbS : b ∈ S := hS ▸ by simp
        have hcS : c ∈ S := hS ▸ by simp
        have hyS : y ∈ S := hS ▸ by simp
        have hzS : z ∈ S := hS ▸ by simp
        refine ⟨⟨(hy1_ne y hyS).symm, (hr_ne y hyS).symm, (hz1_ne y hyS).symm, hS_nodup.2.2.2.2.1.1,
                 hS_nodup.2.2.1.2.1.symm, hS_nodup.1.2.2.2.1.symm, hS_nodup.2.1.2.2.1.symm⟩,
                ⟨hry1.symm, hy1_ne_z1, hy1_ne z hzS, hy1_ne c hcS, hy1_ne a haS, hy1_ne b hbS⟩,
                ⟨hrz1, hr_ne z hzS, hr_ne c hcS, hr_ne a haS, hr_ne b hbS⟩,
                ⟨hz1_ne z hzS, hz1_ne c hcS, hz1_ne a haS, hz1_ne b hbS⟩,
                ⟨hS_nodup.2.2.1.2.2.1.symm, hS_nodup.1.2.2.2.2.1.symm, hS_nodup.2.1.2.2.2.1.symm⟩,
                ⟨hS_nodup.1.2.1.symm, hS_nodup.2.1.1.symm⟩, hS_nodup.1.1⟩)
  -- No edge between N_R(x1) and N_R(y1), etc.
  have hno_e_xy : ∀ r1 ∈ G.neighborFinset x1 ∩ R, ∀ r2 ∈ G.neighborFinset y1 ∩ R, ¬ G.Adj r1 r2 := by
    intro r1 hr1 r2 hr2 h12
    have hr1R := (mem_inter.mp hr1).2; have hr2R := (mem_inter.mp hr2).2
    have hr12 : r1 ≠ r2 := h12.ne
    exact no_c8_of_no_pow2_cycle hno hxx1 ((mem_neighborFinset G x1 r1).mp (mem_inter.mp hr1).1) h12
      ((mem_neighborFinset G y1 r2).mp (mem_inter.mp hr2).1).symm hyy1.symm hby.symm hab.symm hax
      (by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq, List.nodup_nil,
          not_false_eq_true, and_true] at hS_nodup ⊢
        have hns : ∀ r ∈ R, ∀ w ∈ S, r ≠ w := fun r hr w hw h => hnotS r hr (h ▸ hw)
        have hnx : ∀ r ∈ R, ∀ w ∈ X1, r ≠ w := fun r hr w hw h => hnotX1 r hr (h ▸ hw)
        have haS : a ∈ S := hS ▸ by simp
        have hbS : b ∈ S := hS ▸ by simp
        have hxS : x ∈ S := hS ▸ by simp
        have hyS : y ∈ S := hS ▸ by simp
        have hx1X : x1 ∈ X1 := hX1 ▸ by simp
        have hy1X : y1 ∈ X1 := hX1 ▸ by simp
        refine ⟨⟨fun h => hx1S (h ▸ hxS), (hns r1 hr1R x hxS).symm, (hns r2 hr2R x hxS).symm,
                 fun h => hy1S (h ▸ hxS), hS_nodup.2.2.2.1.1, hS_nodup.2.1.2.1.symm, hS_nodup.1.2.2.1.symm⟩,
                ⟨(hnx r1 hr1R x1 hx1X).symm, (hnx r2 hr2R x1 hx1X).symm, hx1_ne_y1,
                 fun h => hx1S (h ▸ hyS), fun h => hx1S (h ▸ hbS), fun h => hx1S (h ▸ haS)⟩,
                ⟨hr12, hnx r1 hr1R y1 hy1X, hns r1 hr1R y hyS, hns r1 hr1R b hbS, hns r1 hr1R a haS⟩,
                ⟨hnx r2 hr2R y1 hy1X, hns r2 hr2R y hyS, hns r2 hr2R b hbS, hns r2 hr2R a haS⟩,
                ⟨fun h => hy1S (h ▸ hyS), fun h => hy1S (h ▸ hbS), fun h => hy1S (h ▸ haS)⟩,
                ⟨hS_nodup.2.1.2.2.1.symm, hS_nodup.1.2.2.2.1.symm⟩, hS_nodup.1.1.symm⟩)
  have hno_e_xz : ∀ r1 ∈ G.neighborFinset x1 ∩ R, ∀ r2 ∈ G.neighborFinset z1 ∩ R, ¬ G.Adj r1 r2 := by
    intro r1 hr1 r2 hr2 h12
    have hr1R := (mem_inter.mp hr1).2; have hr2R := (mem_inter.mp hr2).2
    exact no_c8_of_no_pow2_cycle hno hxx1 ((mem_neighborFinset G x1 r1).mp (mem_inter.mp hr1).1) h12
      ((mem_neighborFinset G z1 r2).mp (mem_inter.mp hr2).1).symm hzz1.symm hcz.symm hca hax
      (by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq, List.nodup_nil,
          not_false_eq_true, and_true] at hS_nodup ⊢
        have hns : ∀ r ∈ R, ∀ w ∈ S, r ≠ w := fun r hr w hw h => hnotS r hr (h ▸ hw)
        have hnx : ∀ r ∈ R, ∀ w ∈ X1, r ≠ w := fun r hr w hw h => hnotX1 r hr (h ▸ hw)
        have haS : a ∈ S := hS ▸ by simp
        have hcS : c ∈ S := hS ▸ by simp
        have hxS : x ∈ S := hS ▸ by simp
        have hzS : z ∈ S := hS ▸ by simp
        have hx1X : x1 ∈ X1 := hX1 ▸ by simp
        have hz1X : z1 ∈ X1 := hX1 ▸ by simp
        refine ⟨⟨fun h => hx1S (h ▸ hxS), (hns r1 hr1R x hxS).symm, (hns r2 hr2R x hxS).symm,
                 fun h => hz1S (h ▸ hxS), hS_nodup.2.2.2.1.2.1, hS_nodup.2.2.1.1.symm, hS_nodup.1.2.2.1.symm⟩,
                ⟨(hnx r1 hr1R x1 hx1X).symm, (hnx r2 hr2R x1 hx1X).symm, hx1_ne_z1,
                 fun h => hx1S (h ▸ hzS), fun h => hx1S (h ▸ hcS), fun h => hx1S (h ▸ haS)⟩,
                ⟨h12.ne, hnx r1 hr1R z1 hz1X, hns r1 hr1R z hzS, hns r1 hr1R c hcS, hns r1 hr1R a haS⟩,
                ⟨hnx r2 hr2R z1 hz1X, hns r2 hr2R z hzS, hns r2 hr2R c hcS, hns r2 hr2R a haS⟩,
                ⟨fun h => hz1S (h ▸ hzS), fun h => hz1S (h ▸ hcS), fun h => hz1S (h ▸ haS)⟩,
                ⟨hS_nodup.2.2.1.2.2.1.symm, hS_nodup.1.2.2.2.2.1.symm⟩, hS_nodup.1.2.1.symm⟩)
  have hno_e_yz : ∀ r1 ∈ G.neighborFinset y1 ∩ R, ∀ r2 ∈ G.neighborFinset z1 ∩ R, ¬ G.Adj r1 r2 := by
    intro r1 hr1 r2 hr2 h12
    have hr1R := (mem_inter.mp hr1).2; have hr2R := (mem_inter.mp hr2).2
    exact no_c8_of_no_pow2_cycle hno hyy1 ((mem_neighborFinset G y1 r1).mp (mem_inter.mp hr1).1) h12
      ((mem_neighborFinset G z1 r2).mp (mem_inter.mp hr2).1).symm hzz1.symm hcz.symm hbc.symm hby
      (by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq, List.nodup_nil,
          not_false_eq_true, and_true] at hS_nodup ⊢
        have hns : ∀ r ∈ R, ∀ w ∈ S, r ≠ w := fun r hr w hw h => hnotS r hr (h ▸ hw)
        have hnx : ∀ r ∈ R, ∀ w ∈ X1, r ≠ w := fun r hr w hw h => hnotX1 r hr (h ▸ hw)
        have hbS : b ∈ S := hS ▸ by simp
        have hcS : c ∈ S := hS ▸ by simp
        have hyS : y ∈ S := hS ▸ by simp
        have hzS : z ∈ S := hS ▸ by simp
        have hy1X : y1 ∈ X1 := hX1 ▸ by simp
        have hz1X : z1 ∈ X1 := hX1 ▸ by simp
        refine ⟨⟨fun h => hy1S (h ▸ hyS), (hns r1 hr1R y hyS).symm, (hns r2 hr2R y hyS).symm,
                 fun h => hz1S (h ▸ hyS), hS_nodup.2.2.2.2.1.1, hS_nodup.2.2.1.2.1.symm, hS_nodup.2.1.2.2.1.symm⟩,
                ⟨(hnx r1 hr1R y1 hy1X).symm, (hnx r2 hr2R y1 hy1X).symm, hy1_ne_z1,
                 fun h => hy1S (h ▸ hzS), fun h => hy1S (h ▸ hcS), fun h => hy1S (h ▸ hbS)⟩,
                ⟨h12.ne, hnx r1 hr1R z1 hz1X, hns r1 hr1R z hzS, hns r1 hr1R c hcS, hns r1 hr1R b hbS⟩,
                ⟨hnx r2 hr2R z1 hz1X, hns r2 hr2R z hzS, hns r2 hr2R c hcS, hns r2 hr2R b hbS⟩,
                ⟨fun h => hz1S (h ▸ hzS), fun h => hz1S (h ▸ hcS), fun h => hz1S (h ▸ hbS)⟩,
                ⟨hS_nodup.2.2.1.2.2.1.symm, hS_nodup.2.1.2.2.2.1.symm⟩, hS_nodup.2.1.1.symm⟩)
  -- At most 1 edge inside X1 = {x1, y1, z1}: no two adjacent edges in X1
  have hno_2e_x : ¬ (G.Adj x1 y1 ∧ G.Adj y1 z1) := by
    rintro ⟨h1, h2⟩
    exact no_c8_of_no_pow2_cycle hno hxx1 h1 h2 hzz1.symm hcz.symm hbc.symm hab.symm hax
      (by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq, List.nodup_nil,
          not_false_eq_true, and_true] at hS_nodup ⊢
        have haS : a ∈ S := hS ▸ by simp
        have hbS : b ∈ S := hS ▸ by simp
        have hcS : c ∈ S := hS ▸ by simp
        have hxS : x ∈ S := hS ▸ by simp
        have hzS : z ∈ S := hS ▸ by simp
        refine ⟨⟨fun h => hx1S (h ▸ hxS), fun h => hy1S (h ▸ hxS), fun h => hz1S (h ▸ hxS),
                 hS_nodup.2.2.2.1.2.1, hS_nodup.2.2.1.1.symm, hS_nodup.2.1.2.1.symm, hS_nodup.1.2.2.1.symm⟩,
                ⟨hx1_ne_y1, hx1_ne_z1, fun h => hx1S (h ▸ hzS), fun h => hx1S (h ▸ hcS), fun h => hx1S (h ▸ hbS), fun h => hx1S (h ▸ haS)⟩,
                ⟨hy1_ne_z1, fun h => hy1S (h ▸ hzS), fun h => hy1S (h ▸ hcS), fun h => hy1S (h ▸ hbS), fun h => hy1S (h ▸ haS)⟩,
                ⟨fun h => hz1S (h ▸ hzS), fun h => hz1S (h ▸ hcS), fun h => hz1S (h ▸ hbS), fun h => hz1S (h ▸ haS)⟩,
                ⟨hS_nodup.2.2.1.2.2.1.symm, hS_nodup.2.1.2.2.2.1.symm, hS_nodup.1.2.2.2.2.1.symm⟩,
                ⟨hS_nodup.2.1.1.symm, hS_nodup.1.2.1.symm⟩, hS_nodup.1.1.symm⟩)
  have hno_2e_y : ¬ (G.Adj y1 x1 ∧ G.Adj x1 z1) := by
    rintro ⟨h1, h2⟩
    exact no_c8_of_no_pow2_cycle hno hyy1 h1 h2 hzz1.symm hcz.symm hca hab hby
      (by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq, List.nodup_nil,
          not_false_eq_true, and_true] at hS_nodup ⊢
        have haS : a ∈ S := hS ▸ by simp
        have hbS : b ∈ S := hS ▸ by simp
        have hcS : c ∈ S := hS ▸ by simp
        have hyS : y ∈ S := hS ▸ by simp
        have hzS : z ∈ S := hS ▸ by simp
        refine ⟨⟨fun h => hy1S (h ▸ hyS), fun h => hx1S (h ▸ hyS), fun h => hz1S (h ▸ hyS),
                 hS_nodup.2.2.2.2.1.1, hS_nodup.2.2.1.2.1.symm, hS_nodup.1.2.2.2.1.symm, hS_nodup.2.1.2.2.1.symm⟩,
                ⟨hx1_ne_y1.symm, hy1_ne_z1, fun h => hy1S (h ▸ hzS), fun h => hy1S (h ▸ hcS), fun h => hy1S (h ▸ haS), fun h => hy1S (h ▸ hbS)⟩,
                ⟨hx1_ne_z1, fun h => hx1S (h ▸ hzS), fun h => hx1S (h ▸ hcS), fun h => hx1S (h ▸ haS), fun h => hx1S (h ▸ hbS)⟩,
                ⟨fun h => hz1S (h ▸ hzS), fun h => hz1S (h ▸ hcS), fun h => hz1S (h ▸ haS), fun h => hz1S (h ▸ hbS)⟩,
                ⟨hS_nodup.2.2.1.2.2.1.symm, hS_nodup.1.2.2.2.2.1.symm, hS_nodup.2.1.2.2.2.1.symm⟩,
                ⟨hS_nodup.1.2.1.symm, hS_nodup.2.1.1.symm⟩, hS_nodup.1.1⟩)
  have hno_2e_z : ¬ (G.Adj x1 z1 ∧ G.Adj z1 y1) := by
    rintro ⟨h1, h2⟩
    exact no_c8_of_no_pow2_cycle hno hxx1 h1 h2 hyy1.symm hby.symm hbc hca hax
      (by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq, List.nodup_nil,
          not_false_eq_true, and_true] at hS_nodup ⊢
        have haS : a ∈ S := hS ▸ by simp
        have hbS : b ∈ S := hS ▸ by simp
        have hcS : c ∈ S := hS ▸ by simp
        have hxS : x ∈ S := hS ▸ by simp
        have hyS : y ∈ S := hS ▸ by simp
        refine ⟨⟨fun h => hx1S (h ▸ hxS), fun h => hz1S (h ▸ hxS), fun h => hy1S (h ▸ hxS),
                 hS_nodup.2.2.2.1.1, hS_nodup.2.1.2.1.symm, hS_nodup.2.2.1.1.symm, hS_nodup.1.2.2.1.symm⟩,
                ⟨hx1_ne_z1, hx1_ne_y1, fun h => hx1S (h ▸ hyS), fun h => hx1S (h ▸ hbS), fun h => hx1S (h ▸ hcS), fun h => hx1S (h ▸ haS)⟩,
                ⟨hy1_ne_z1.symm, fun h => hz1S (h ▸ hyS), fun h => hz1S (h ▸ hbS), fun h => hz1S (h ▸ hcS), fun h => hz1S (h ▸ haS)⟩,
                ⟨fun h => hy1S (h ▸ hyS), fun h => hy1S (h ▸ hbS), fun h => hy1S (h ▸ hcS), fun h => hy1S (h ▸ haS)⟩,
                ⟨hS_nodup.2.1.2.2.1.symm, hS_nodup.2.2.1.2.1.symm, hS_nodup.1.2.2.2.1.symm⟩,
                ⟨hS_nodup.2.1.1, hS_nodup.1.1.symm⟩, hS_nodup.1.2.1.symm⟩)
  -- Helper: deg_R of w ∈ {x1,y1,z1}
  have hdeg_X1 : ∀ (w s : V), w ∈ X1 → s ∈ S → G.Adj w s →
      (∀ t ∈ S, G.Adj w t → t = s) →
      (G.neighborFinset w ∩ R).card + (G.neighborFinset w ∩ X1).card = 2 := by
    intro w s hwX hsS hws huniq
    have hsub : (G.neighborFinset w).erase s ⊆ (G.neighborFinset w ∩ R) ∪ (G.neighborFinset w ∩ X1) := by
      intro t ht
      have hts : t ≠ s := (mem_erase.mp ht).1
      have hwt : G.Adj w t := (mem_neighborFinset G w t).mp (mem_of_mem_erase ht)
      have ht_not_S : t ∉ S := fun htS => hts (huniq t htS hwt)
      by_cases htX : t ∈ X1
      · exact mem_union_right _ (mem_inter.mpr ⟨mem_of_mem_erase ht, htX⟩)
      · exact mem_union_left _ (mem_inter.mpr ⟨mem_of_mem_erase ht, hR ▸ mem_sdiff.mpr ⟨mem_univ t, by simp [ht_not_S, htX]⟩⟩)
    have hsup : (G.neighborFinset w ∩ R) ∪ (G.neighborFinset w ∩ X1) ⊆ (G.neighborFinset w).erase s := by
      intro t ht; rcases mem_union.mp ht with h | h
      · exact mem_erase.mpr ⟨fun hEq => hnotS t (mem_inter.mp h).2 (hEq ▸ hsS), (mem_inter.mp h).1⟩
      · exact mem_erase.mpr ⟨fun hEq => Finset.disjoint_right.mp hS_disj_X1 (mem_inter.mp h).2 (hEq ▸ hsS), (mem_inter.mp h).1⟩
    have heq : (G.neighborFinset w).erase s = (G.neighborFinset w ∩ R) ∪ (G.neighborFinset w ∩ X1) :=
      Finset.Subset.antisymm hsub hsup
    have hdisj_RX : Disjoint (G.neighborFinset w ∩ R) (G.neighborFinset w ∩ X1) := by
      rw [Finset.disjoint_left]; intro t htR htX; exact hnotX1 t (mem_inter.mp htR).2 (mem_inter.mp htX).2
    have h2 : ((G.neighborFinset w).erase s).card = 2 := by
      rw [card_erase_of_mem ((mem_neighborFinset G w s).mpr hws), card_neighborFinset_eq_degree, hdeg w]
    rw [heq, card_union_of_disjoint hdisj_RX] at h2; exact h2
  have huniq_x1 : ∀ t ∈ S, G.Adj x1 t → t = x := fun t ht h => by
    rcases hno_S_R x1 hx1S t ht h with ⟨_, rfl⟩ | ⟨h', _⟩ | ⟨h', _⟩; rfl; exact (hx1_ne_y1 h').elim; exact (hx1_ne_z1 h').elim
  have huniq_y1 : ∀ t ∈ S, G.Adj y1 t → t = y := fun t ht h => by
    rcases hno_S_R y1 hy1S t ht h with ⟨h', _⟩ | ⟨_, rfl⟩ | ⟨h', _⟩; exact (hx1_ne_y1 h'.symm).elim; rfl; exact (hy1_ne_z1 h').elim
  have huniq_z1 : ∀ t ∈ S, G.Adj z1 t → t = z := fun t ht h => by
    rcases hno_S_R z1 hz1S t ht h with ⟨h', _⟩ | ⟨h', _⟩ | ⟨_, rfl⟩; exact (hx1_ne_z1 h'.symm).elim; exact (hy1_ne_z1 h'.symm).elim; rfl
  -- Helper to kill the 1-edge case: w1 ~ w2, w3 isolated in X1
  have hkill_one_edge : ∀ (w1 w2 w3 : V) (N1 N2 N3 : Finset V),
      N1 = G.neighborFinset w1 ∩ R → N2 = G.neighborFinset w2 ∩ R → N3 = G.neighborFinset w3 ∩ R →
      N1.card = 1 → N2.card = 1 → N3.card = 2 →
      Disjoint N1 N2 → Disjoint N1 N3 → Disjoint N2 N3 →
      (∀ r1 ∈ N1, ∀ r2 ∈ N2, ¬ G.Adj r1 r2) →
      (∀ r1 ∈ N1, ∀ r3 ∈ N3, ¬ G.Adj r1 r3) →
      (∀ r2 ∈ N2, ∀ r3 ∈ N3, ¬ G.Adj r2 r3) →
      X1 = {w1, w2, w3} → False := by
    intro w1 w2 w3 N1 N2 N3 hN1 hN2 hN3 hc1 hc2 hc3 hd12 hd13 hd23 he12 he13 he23 hXeq
    obtain ⟨p, hpEq⟩ := Finset.card_eq_one.mp hc1
    obtain ⟨q, hqEq⟩ := Finset.card_eq_one.mp hc2
    have hpN1 : p ∈ N1 := hpEq ▸ mem_singleton_self p
    have hqN2 : q ∈ N2 := hqEq ▸ mem_singleton_self q
    have hpq : p ≠ q := fun h => Finset.disjoint_left.mp hd12 hpN1 (h ▸ hqN2)
    obtain ⟨L, hL⟩ : ∃ s, s = R \ (N1 ∪ N2 ∪ N3) := ⟨_, rfl⟩
    have hU_sub : N1 ∪ N2 ∪ N3 ⊆ R := by
      refine union_subset (union_subset ?_ ?_) ?_
      · rw [hN1]; exact inter_subset_right
      · rw [hN2]; exact inter_subset_right
      · rw [hN3]; exact inter_subset_right
    have hU_card : (N1 ∪ N2 ∪ N3).card = 4 := by
      rw [card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩),
        card_union_of_disjoint hd12, hc1, hc2, hc3]
    have hL_card : L.card ≤ 2 := by
      rw [hL, card_sdiff, inter_eq_left.mpr hU_sub, hU_card]; omega
    have hpR : p ∈ R := hU_sub (mem_union_left N3 (mem_union_left N2 hpN1))
    have hqR : q ∈ R := hU_sub (mem_union_left N3 (mem_union_right N1 hqN2))
    have hpw1 : G.Adj p w1 := ((mem_neighborFinset G w1 p).mp (mem_inter.mp (hN1 ▸ hpN1)).1).symm
    have hqw2 : G.Adj q w2 := ((mem_neighborFinset G w2 q).mp (mem_inter.mp (hN2 ▸ hqN2)).1).symm
    have hp_sub : (G.neighborFinset p).erase w1 ⊆ G.neighborFinset p ∩ L := by
      intro t ht
      have htw1 : t ≠ w1 := (mem_erase.mp ht).1
      have hpt : G.Adj p t := (mem_neighborFinset G p t).mp (mem_of_mem_erase ht)
      have ht_not_S : t ∉ S := fun htS => hR_no_S p hpR t htS hpt
      have ht_not_X1 : t ∉ X1 := by
        rw [hXeq]; intro htX; simp only [mem_insert, mem_singleton] at htX
        rcases htX with h | h | h
        · exact htw1 h
        · rw [h] at hpt; exact Finset.disjoint_left.mp hd12 hpN1 (hN2 ▸ mem_inter.mpr ⟨(mem_neighborFinset G w2 p).mpr hpt.symm, hpR⟩)
        · rw [h] at hpt; exact Finset.disjoint_left.mp hd13 hpN1 (hN3 ▸ mem_inter.mpr ⟨(mem_neighborFinset G w3 p).mpr hpt.symm, hpR⟩)
      have htR : t ∈ R := hR ▸ mem_sdiff.mpr ⟨mem_univ t, by simp [ht_not_S, ht_not_X1]⟩
      have ht_not_U : t ∉ N1 ∪ N2 ∪ N3 := by
        intro htU; simp only [mem_union] at htU
        rcases htU with (ht1 | ht2) | ht3
        · rw [hpEq, mem_singleton] at ht1; exact hpt.ne ht1.symm
        · exact he12 p hpN1 t ht2 hpt
        · exact he13 p hpN1 t ht3 hpt
      exact mem_inter.mpr ⟨mem_of_mem_erase ht, hL ▸ mem_sdiff.mpr ⟨htR, ht_not_U⟩⟩
    have hq_sub : (G.neighborFinset q).erase w2 ⊆ G.neighborFinset q ∩ L := by
      intro t ht
      have htw2 : t ≠ w2 := (mem_erase.mp ht).1
      have hqt : G.Adj q t := (mem_neighborFinset G q t).mp (mem_of_mem_erase ht)
      have ht_not_S : t ∉ S := fun htS => hR_no_S q hqR t htS hqt
      have ht_not_X1 : t ∉ X1 := by
        rw [hXeq]; intro htX; simp only [mem_insert, mem_singleton] at htX
        rcases htX with h | h | h
        · rw [h] at hqt; exact Finset.disjoint_right.mp hd12 hqN2 (hN1 ▸ mem_inter.mpr ⟨(mem_neighborFinset G w1 q).mpr hqt.symm, hqR⟩)
        · exact htw2 h
        · rw [h] at hqt; exact Finset.disjoint_left.mp hd23 hqN2 (hN3 ▸ mem_inter.mpr ⟨(mem_neighborFinset G w3 q).mpr hqt.symm, hqR⟩)
      have htR : t ∈ R := hR ▸ mem_sdiff.mpr ⟨mem_univ t, by simp [ht_not_S, ht_not_X1]⟩
      have ht_not_U : t ∉ N1 ∪ N2 ∪ N3 := by
        intro htU; simp only [mem_union] at htU
        rcases htU with (ht1 | ht2) | ht3
        · exact he12 t ht1 q hqN2 hqt.symm
        · rw [hqEq, mem_singleton] at ht2; exact hqt.ne ht2.symm
        · exact he23 q hqN2 t ht3 hqt
      exact mem_inter.mpr ⟨mem_of_mem_erase ht, hL ▸ mem_sdiff.mpr ⟨htR, ht_not_U⟩⟩
    have hp2 : 2 ≤ (G.neighborFinset p ∩ L).card := by
      calc 2 = ((G.neighborFinset p).erase w1).card := by rw [card_erase_of_mem ((mem_neighborFinset G p w1).mpr hpw1), card_neighborFinset_eq_degree, hdeg p]
        _ ≤ (G.neighborFinset p ∩ L).card := card_le_card hp_sub
    have hq2 : 2 ≤ (G.neighborFinset q ∩ L).card := by
      calc 2 = ((G.neighborFinset q).erase w2).card := by rw [card_erase_of_mem ((mem_neighborFinset G q w2).mpr hqw2), card_neighborFinset_eq_degree, hdeg q]
        _ ≤ (G.neighborFinset q ∩ L).card := card_le_card hq_sub
    exact no_two_in_two G hno4 hpq hL_card hp2 hq2
  -- Now split on edges in X1 = {x1, y1, z1}
  by_cases hxy : G.Adj x1 y1
  · have hxz : ¬ G.Adj x1 z1 := fun h => hno_2e_y ⟨hxy.symm, h⟩
    have hyz : ¬ G.Adj y1 z1 := fun h => hno_2e_x ⟨hxy, h⟩
    have hx_in : (G.neighborFinset x1 ∩ X1).card = 1 := by
      have : G.neighborFinset x1 ∩ X1 = {y1} := by
        ext w; rw [hX1]; simp only [mem_inter, mem_neighborFinset, mem_insert, mem_singleton]
        constructor
        · rintro ⟨hw, rfl | rfl | rfl⟩; exact (hw.ne rfl).elim; rfl; exact (hxz hw).elim
        · rintro rfl; exact ⟨hxy, Or.inr (Or.inl rfl)⟩
      rw [this, card_singleton]
    have hy_in : (G.neighborFinset y1 ∩ X1).card = 1 := by
      have : G.neighborFinset y1 ∩ X1 = {x1} := by
        ext w; rw [hX1]; simp only [mem_inter, mem_neighborFinset, mem_insert, mem_singleton]
        constructor
        · rintro ⟨hw, rfl | rfl | rfl⟩; rfl; exact (hw.ne rfl).elim; exact (hyz hw).elim
        · rintro rfl; exact ⟨hxy.symm, Or.inl rfl⟩
      rw [this, card_singleton]
    have hz_in : (G.neighborFinset z1 ∩ X1).card = 0 := by
      rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro w hw
      have hzw := (mem_neighborFinset G z1 w).mp (mem_inter.mp hw).1
      have hwX := (mem_inter.mp hw).2; rw [hX1] at hwX; simp only [mem_insert, mem_singleton] at hwX
      rcases hwX with rfl | rfl | rfl; exact hxz hzw.symm; exact hyz hzw.symm; exact hzw.ne rfl
    have hcx := hdeg_X1 x1 x (hX1 ▸ by simp) (hS ▸ by simp) hxx1.symm huniq_x1
    have hcy := hdeg_X1 y1 y (hX1 ▸ by simp) (hS ▸ by simp) hyy1.symm huniq_y1
    have hcz' := hdeg_X1 z1 z (hX1 ▸ by simp) (hS ▸ by simp) hzz1.symm huniq_z1
    exact hkill_one_edge x1 y1 z1 _ _ _ rfl rfl rfl (by omega) (by omega) (by omega)
      hdisj_xy hdisj_xz hdisj_yz hno_e_xy hno_e_xz hno_e_yz hX1
  · by_cases hxz : G.Adj x1 z1
    · have hyz : ¬ G.Adj y1 z1 := fun h => hno_2e_z ⟨hxz, h.symm⟩
      have hx_in : (G.neighborFinset x1 ∩ X1).card = 1 := by
        have : G.neighborFinset x1 ∩ X1 = {z1} := by
          ext w; rw [hX1]; simp only [mem_inter, mem_neighborFinset, mem_insert, mem_singleton]
          constructor
          · rintro ⟨hw, rfl | rfl | rfl⟩; exact (hw.ne rfl).elim; exact (hxy hw).elim; rfl
          · rintro rfl; exact ⟨hxz, Or.inr (Or.inr rfl)⟩
        rw [this, card_singleton]
      have hz_in : (G.neighborFinset z1 ∩ X1).card = 1 := by
        have : G.neighborFinset z1 ∩ X1 = {x1} := by
          ext w; rw [hX1]; simp only [mem_inter, mem_neighborFinset, mem_insert, mem_singleton]
          constructor
          · rintro ⟨hw, rfl | rfl | rfl⟩; rfl; exact (hyz hw.symm).elim; exact (hw.ne rfl).elim
          · rintro rfl; exact ⟨hxz.symm, Or.inl rfl⟩
        rw [this, card_singleton]
      have hy_in : (G.neighborFinset y1 ∩ X1).card = 0 := by
        rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro w hw
        have hyw := (mem_neighborFinset G y1 w).mp (mem_inter.mp hw).1
        have hwX := (mem_inter.mp hw).2; rw [hX1] at hwX; simp only [mem_insert, mem_singleton] at hwX
        rcases hwX with rfl | rfl | rfl; exact hxy hyw.symm; exact hyw.ne rfl; exact hyz hyw
      have hcx := hdeg_X1 x1 x (hX1 ▸ by simp) (hS ▸ by simp) hxx1.symm huniq_x1
      have hcy := hdeg_X1 y1 y (hX1 ▸ by simp) (hS ▸ by simp) hyy1.symm huniq_y1
      have hcz' := hdeg_X1 z1 z (hX1 ▸ by simp) (hS ▸ by simp) hzz1.symm huniq_z1
      exact hkill_one_edge x1 z1 y1 _ _ _ rfl rfl rfl (by omega) (by omega) (by omega)
        hdisj_xz hdisj_xy hdisj_yz.symm hno_e_xz hno_e_xy (fun r1 h1 r2 h2 h => hno_e_yz r2 h2 r1 h1 h.symm)
        (by rw [hX1]; ext w; simp only [mem_insert, mem_singleton]; constructor <;> (rintro (rfl | rfl | rfl) <;> simp))
    · by_cases hyz : G.Adj y1 z1
      · have hy_in : (G.neighborFinset y1 ∩ X1).card = 1 := by
          have : G.neighborFinset y1 ∩ X1 = {z1} := by
            ext w; rw [hX1]; simp only [mem_inter, mem_neighborFinset, mem_insert, mem_singleton]
            constructor
            · rintro ⟨hw, rfl | rfl | rfl⟩; exact (hxy hw.symm).elim; exact (hw.ne rfl).elim; rfl
            · rintro rfl; exact ⟨hyz, Or.inr (Or.inr rfl)⟩
          rw [this, card_singleton]
        have hz_in : (G.neighborFinset z1 ∩ X1).card = 1 := by
          have : G.neighborFinset z1 ∩ X1 = {y1} := by
            ext w; rw [hX1]; simp only [mem_inter, mem_neighborFinset, mem_insert, mem_singleton]
            constructor
            · rintro ⟨hw, rfl | rfl | rfl⟩; exact (hxz hw.symm).elim; rfl; exact (hw.ne rfl).elim
            · rintro rfl; exact ⟨hyz.symm, Or.inr (Or.inl rfl)⟩
          rw [this, card_singleton]
        have hx_in : (G.neighborFinset x1 ∩ X1).card = 0 := by
          rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro w hw
          have hxw := (mem_neighborFinset G x1 w).mp (mem_inter.mp hw).1
          have hwX := (mem_inter.mp hw).2; rw [hX1] at hwX; simp only [mem_insert, mem_singleton] at hwX
          rcases hwX with rfl | rfl | rfl; exact hxw.ne rfl; exact hxy hxw; exact hxz hxw
        have hcx := hdeg_X1 x1 x (hX1 ▸ by simp) (hS ▸ by simp) hxx1.symm huniq_x1
        have hcy := hdeg_X1 y1 y (hX1 ▸ by simp) (hS ▸ by simp) hyy1.symm huniq_y1
        have hcz' := hdeg_X1 z1 z (hX1 ▸ by simp) (hS ▸ by simp) hzz1.symm huniq_z1
        exact hkill_one_edge y1 z1 x1 _ _ _ rfl rfl rfl (by omega) (by omega) (by omega)
          hdisj_yz hdisj_xy.symm hdisj_xz.symm hno_e_yz
          (fun r1 h1 r2 h2 h => hno_e_xy r2 h2 r1 h1 h.symm)
          (fun r1 h1 r2 h2 h => hno_e_xz r2 h2 r1 h1 h.symm)
          (by rw [hX1]; ext w; simp only [mem_insert, mem_singleton]; constructor <;> (rintro (rfl | rfl | rfl) <;> simp))
      · -- 0 edges in X1: |N_R(x1)| = |N_R(y1)| = |N_R(z1)| = 2, pairwise disjoint -> R = N1 ∪ N2 ∪ N3
        have hx_in : (G.neighborFinset x1 ∩ X1).card = 0 := by
          rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro w hw
          have hxw := (mem_neighborFinset G x1 w).mp (mem_inter.mp hw).1
          have hwX := (mem_inter.mp hw).2; rw [hX1] at hwX; simp only [mem_insert, mem_singleton] at hwX
          rcases hwX with rfl | rfl | rfl; exact hxw.ne rfl; exact hxy hxw; exact hxz hxw
        have hy_in : (G.neighborFinset y1 ∩ X1).card = 0 := by
          rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro w hw
          have hyw := (mem_neighborFinset G y1 w).mp (mem_inter.mp hw).1
          have hwX := (mem_inter.mp hw).2; rw [hX1] at hwX; simp only [mem_insert, mem_singleton] at hwX
          rcases hwX with rfl | rfl | rfl; exact hxy hyw.symm; exact hyw.ne rfl; exact hyz hyw
        have hz_in : (G.neighborFinset z1 ∩ X1).card = 0 := by
          rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro w hw
          have hzw := (mem_neighborFinset G z1 w).mp (mem_inter.mp hw).1
          have hwX := (mem_inter.mp hw).2; rw [hX1] at hwX; simp only [mem_insert, mem_singleton] at hwX
          rcases hwX with rfl | rfl | rfl; exact hxz hzw.symm; exact hyz hzw.symm; exact hzw.ne rfl
        have hcx := hdeg_X1 x1 x (hX1 ▸ by simp) (hS ▸ by simp) hxx1.symm huniq_x1
        have hcy := hdeg_X1 y1 y (hX1 ▸ by simp) (hS ▸ by simp) hyy1.symm huniq_y1
        have hcz' := hdeg_X1 z1 z (hX1 ▸ by simp) (hS ▸ by simp) hzz1.symm huniq_z1
        have hU_sub : (G.neighborFinset x1 ∩ R) ∪ (G.neighborFinset y1 ∩ R) ∪ (G.neighborFinset z1 ∩ R) ⊆ R :=
          union_subset (union_subset inter_subset_right inter_subset_right) inter_subset_right
        have hU_card : ((G.neighborFinset x1 ∩ R) ∪ (G.neighborFinset y1 ∩ R) ∪ (G.neighborFinset z1 ∩ R)).card = 6 := by
          rw [card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj_xz, hdisj_yz⟩),
            card_union_of_disjoint hdisj_xy]; omega
        have hReq : R = (G.neighborFinset x1 ∩ R) ∪ (G.neighborFinset y1 ∩ R) ∪ (G.neighborFinset z1 ∩ R) :=
          (Finset.eq_of_subset_of_card_le hU_sub (by omega)).symm
        obtain ⟨p, q, hpq, hNx1⟩ := Finset.card_eq_two.mp (by omega : (G.neighborFinset x1 ∩ R).card = 2)
        have hpN : p ∈ G.neighborFinset x1 ∩ R := hNx1 ▸ mem_insert_self p {q}
        have hpR : p ∈ R := (mem_inter.mp hpN).2
        have hpsub : G.neighborFinset p ⊆ {x1, q} := by
          intro t ht
          have hpt : G.Adj p t := (mem_neighborFinset G p t).mp ht
          have ht_not_S : t ∉ S := fun htS => hR_no_S p hpR t htS hpt
          by_cases htX : t ∈ X1
          · rw [hX1] at htX; simp only [mem_insert, mem_singleton] at htX
            rcases htX with h | h | h
            · rw [h]; exact mem_insert_self x1 {q}
            · rw [h] at hpt; exact (Finset.disjoint_left.mp hdisj_xy hpN (mem_inter.mpr ⟨(mem_neighborFinset G y1 p).mpr hpt.symm, hpR⟩)).elim
            · rw [h] at hpt; exact (Finset.disjoint_left.mp hdisj_xz hpN (mem_inter.mpr ⟨(mem_neighborFinset G z1 p).mpr hpt.symm, hpR⟩)).elim
          · have htR : t ∈ R := hR ▸ mem_sdiff.mpr ⟨mem_univ t, by simp [ht_not_S, htX]⟩
            rw [hReq] at htR; simp only [mem_union] at htR
            rcases htR with (ht1 | ht2) | ht3
            · rw [hNx1] at ht1; simp only [mem_insert, mem_singleton] at ht1
              rcases ht1 with h | h
              · rw [h] at hpt; exact (hpt.ne rfl).elim
              · rw [h]; exact mem_insert_of_mem (mem_singleton_self q)
            · exact (hno_e_xy p hpN t ht2 hpt).elim
            · exact (hno_e_xz p hpN t ht3 hpt).elim
        have h3 : 3 ≤ ({x1, q} : Finset V).card := by
          calc 3 = (G.neighborFinset p).card := by rw [card_neighborFinset_eq_degree, hdeg p]
            _ ≤ ({x1, q} : Finset V).card := card_le_card hpsub
        have h2 : ({x1, q} : Finset V).card ≤ 2 := (card_insert_le _ _).trans (by simp)
        omega


-- Context for Case 2b: S = {a,b,c,x,y,z,u}, R = univ  S, |R| <= 9, boundary x1,y1,u1,z1,z2 in R
private structure Case2bCtx {V : Type} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] where
  hcard10 : 10 < Fintype.card V
  hdeg : ∀ v, G.degree v = 3
  h2conn : ∀ (a : V) (A : Set V), a ∈ A → (∃ w ∈ A, w ≠ a) → (∃ w : V, w ∉ A) →
    ∃ w ∈ A, w ≠ a ∧ ∃ w' ∉ A, G.Adj w w'
  hno : ¬ ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k
  hno4 : ∀ a b c d : V, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → a ≠ c → b ≠ d → False
  a : V
  b : V
  c : V
  x : V
  y : V
  z : V
  u : V
  hab : G.Adj a b
  hbc : G.Adj b c
  hca : G.Adj c a
  hax : G.Adj a x
  hby : G.Adj b y
  hcz : G.Adj c z
  hux : G.Adj u x
  huy : G.Adj u y
  S : Finset V
  R : Finset V
  hS : S = {a, b, c, x, y, z, u}
  hS_card : S.card = 7
  hS_nodup : ([a, b, c, x, y, z, u] : List V).Nodup
  hR : R = Finset.univ \ S
  hR_card : R.card ≤ 7
  x1 : V
  y1 : V
  u1 : V
  z1 : V
  z2 : V
  hx1R : x1 ∈ R
  hy1R : y1 ∈ R
  hu1R : u1 ∈ R
  hz1R : z1 ∈ R
  hz2R : z2 ∈ R
  hxx1 : G.Adj x x1
  hyy1 : G.Adj y y1
  huu1 : G.Adj u u1
  hzz1 : G.Adj z z1
  hzz2 : G.Adj z z2
  hx1y1 : x1 ≠ y1
  hz1z2 : z1 ≠ z2
  hS_to_R : ∀ r ∈ R, ∀ s ∈ S, G.Adj r s →
    (r = x1 ∧ s = x) ∨ (r = y1 ∧ s = y) ∨ (r = u1 ∧ s = u) ∨ (r = z1 ∧ s = z) ∨ (r = z2 ∧ s = z)
  -- Forbidden short-path rules in R
  hxy2 : ∀ r ∈ R, G.Adj x1 r → G.Adj r y1 → False
  hxy3 : ∀ r1 ∈ R, ∀ r2 ∈ R, G.Adj x1 r1 → G.Adj r1 r2 → G.Adj r2 y1 → r1 ≠ y1 → r2 ≠ x1 → False
  hxy4 : ∀ r1 ∈ R, ∀ r2 ∈ R, ∀ r3 ∈ R, G.Adj x1 r1 → G.Adj r1 r2 → G.Adj r2 r3 → G.Adj r3 y1 →
    ([x1, r1, r2, r3, y1] : List V).Nodup → False
  hxz1 : ∀ zi, (zi = z1 ∨ zi = z2) → x1 ≠ zi → ¬ G.Adj x1 zi
  hxz2 : ∀ zi, (zi = z1 ∨ zi = z2) → ∀ r ∈ R, G.Adj x1 r → G.Adj r zi → r ≠ x1 → r ≠ zi → x1 ≠ zi → False
  hxz3 : ∀ zi, (zi = z1 ∨ zi = z2) → ∀ r1 ∈ R, ∀ r2 ∈ R, G.Adj x1 r1 → G.Adj r1 r2 → G.Adj r2 zi →
    ([x1, r1, r2, zi] : List V).Nodup → False
  hyz1 : ∀ zi, (zi = z1 ∨ zi = z2) → y1 ≠ zi → ¬ G.Adj y1 zi
  hyz2 : ∀ zi, (zi = z1 ∨ zi = z2) → ∀ r ∈ R, G.Adj y1 r → G.Adj r zi → r ≠ y1 → r ≠ zi → y1 ≠ zi → False
  hyz3 : ∀ zi, (zi = z1 ∨ zi = z2) → ∀ r1 ∈ R, ∀ r2 ∈ R, G.Adj y1 r1 → G.Adj r1 r2 → G.Adj r2 zi →
    ([y1, r1, r2, zi] : List V).Nodup → False
  huz1 : ∀ zi, (zi = z1 ∨ zi = z2) → u1 ≠ zi → ¬ G.Adj u1 zi
  huz2 : ∀ zi, (zi = z1 ∨ zi = z2) → ∀ r ∈ R, G.Adj u1 r → G.Adj r zi → r ≠ u1 → r ≠ zi → u1 ≠ zi → False
  hux1 : u1 ≠ x1 → ¬ G.Adj u1 x1
  hux2 : ∀ r ∈ R, G.Adj u1 r → G.Adj r x1 → r ≠ u1 → r ≠ x1 → u1 ≠ x1 → False
  huy1 : u1 ≠ y1 → ¬ G.Adj u1 y1
  huy2 : ∀ r ∈ R, G.Adj u1 r → G.Adj r y1 → r ≠ u1 → r ≠ y1 → u1 ≠ y1 → False

private lemma Case2bCtx.notS {V : Type} {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (C : Case2bCtx G) {r : V} (hr : r ∈ C.R) : r ∉ C.S :=
  (mem_sdiff.mp (C.hR ▸ hr)).2

private lemma Case2bCtx.deg_R_of_S {V : Type} {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (C : Case2bCtx G) {r : V} (hr : r ∈ C.R) {T : Finset V}
    (hT_eq : G.neighborFinset r ∩ C.S = T) :
    (G.neighborFinset r ∩ C.R).card + T.card = 3 := by
  have hpart : G.neighborFinset r = (G.neighborFinset r ∩ C.R) ∪ (G.neighborFinset r ∩ C.S) := by
    ext w; simp only [mem_union, mem_inter]
    constructor
    · intro hw
      by_cases hwS : w ∈ C.S
      · exact Or.inr ⟨hw, hwS⟩
      · exact Or.inl ⟨hw, C.hR ▸ mem_sdiff.mpr ⟨mem_univ w, hwS⟩⟩
    · rintro (⟨hw, _⟩ | ⟨hw, _⟩) <;> exact hw
  have hdisj : Disjoint (G.neighborFinset r ∩ C.R) (G.neighborFinset r ∩ C.S) := by
    rw [Finset.disjoint_left]; intro w hwR hwS; exact C.notS (mem_inter.mp hwR).2 (mem_inter.mp hwS).2
  have h3 : (G.neighborFinset r).card = 3 := by rw [card_neighborFinset_eq_degree, C.hdeg r]
  rw [hpart, card_union_of_disjoint hdisj, hT_eq] at h3; exact h3

private lemma Case2bCtx.z_disj_R {V : Type} {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (C : Case2bCtx G) :
    Disjoint (G.neighborFinset C.z1 ∩ C.R) (G.neighborFinset C.z2 ∩ C.R) := by
  rw [Finset.disjoint_left]; intro r hr1 hr2
  exact C.hno4 C.z C.z1 r C.z2 C.hzz1
    ((mem_neighborFinset G C.z1 r).mp (mem_inter.mp hr1).1)
    ((mem_neighborFinset G C.z2 r).mp (mem_inter.mp hr2).1).symm C.hzz2.symm
    (fun h => C.notS (mem_inter.mp hr1).2 (h ▸ C.hS ▸ by simp)) C.hz1z2

private lemma Case2bCtx.xy_disj_R {V : Type} {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (C : Case2bCtx G) :
    Disjoint (G.neighborFinset C.x1 ∩ C.R) (G.neighborFinset C.y1 ∩ C.R) := by
  rw [Finset.disjoint_left]; intro r hrx hry
  exact C.hxy2 r (mem_inter.mp hrx).2
    ((mem_neighborFinset G C.x1 r).mp (mem_inter.mp hrx).1)
    ((mem_neighborFinset G C.y1 r).mp (mem_inter.mp hry).1).symm

-- Helper: neighborFinset r ∩ S for interior R-vertex (not in {x1,y1,u1,z1,z2})
private lemma Case2bCtx.deg_R_int {V : Type} {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (C : Case2bCtx G) {r : V} (hr : r ∈ C.R)
    (hx : r ≠ C.x1) (hy : r ≠ C.y1) (hu : r ≠ C.u1) (hz1 : r ≠ C.z1) (hz2 : r ≠ C.z2) :
    (G.neighborFinset r ∩ C.R).card = 3 := by
  have h0 : G.neighborFinset r ∩ C.S = ∅ := by
    rw [eq_empty_iff_forall_notMem]; intro s hs
    rcases C.hS_to_R r hr s (mem_inter.mp hs).2 ((mem_neighborFinset G r s).mp (mem_inter.mp hs).1) with
      ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · exact hx h
    · exact hy h
    · exact hu h
    · exact hz1 h
    · exact hz2 h
  have := C.deg_R_of_S hr h0; rw [card_empty] at this; omega

-- Helper: deg_R when r = exactly one of {x1,y1,u1,z1,z2}
private lemma Case2bCtx.deg_R_single {V : Type} {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (C : Case2bCtx G) {r s : V} (hr : r ∈ C.R) (hs : s ∈ C.S) (hrs : G.Adj r s)
    (huniq : ∀ t ∈ C.S, G.Adj r t → t = s) :
    (G.neighborFinset r ∩ C.R).card = 2 := by
  have h1 : G.neighborFinset r ∩ C.S = {s} := by
    ext t; simp only [mem_inter, mem_neighborFinset, mem_singleton]
    constructor
    · rintro ⟨hrt, htS⟩; exact huniq t htS hrt
    · rintro rfl; exact ⟨hrs, hs⟩
  have := C.deg_R_of_S hr h1; rw [card_singleton] at this; omega

-- Helper: deg_R when r = two distinct S-neighbors {s1, s2}
private lemma Case2bCtx.deg_R_double {V : Type} {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (C : Case2bCtx G) {r s1 s2 : V} (hr : r ∈ C.R)
    (hs1 : s1 ∈ C.S) (hs2 : s2 ∈ C.S) (hs12 : s1 ≠ s2) (h1 : G.Adj r s1) (h2 : G.Adj r s2)
    (huniq : ∀ t ∈ C.S, G.Adj r t → t = s1 ∨ t = s2) :
    (G.neighborFinset r ∩ C.R).card = 1 := by
  have heq : G.neighborFinset r ∩ C.S = {s1, s2} := by
    ext t; simp only [mem_inter, mem_neighborFinset, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hrt, htS⟩; exact huniq t htS hrt
    · rintro (rfl | rfl); exact ⟨h1, hs1⟩; exact ⟨h2, hs2⟩
  have := C.deg_R_of_S hr heq
  rw [card_insert_of_notMem (by simp [hs12]), card_singleton] at this; omega

-- Pattern 1: {x1, y1, u1} ∩ {z1, z2} = ∅
private lemma case2b_pattern1 {V : Type} {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (C : Case2bCtx G)
    (hx1z1 : C.x1 ≠ C.z1) (hx1z2 : C.x1 ≠ C.z2)
    (hy1z1 : C.y1 ≠ C.z1) (hy1z2 : C.y1 ≠ C.z2)
    (hu1z1 : C.u1 ≠ C.z1) (hu1z2 : C.u1 ≠ C.z2) : False := by
  have hz1_deg : (G.neighborFinset C.z1 ∩ C.R).card = 2 :=
    C.deg_R_single C.hz1R (C.hS ▸ by simp) C.hzz1.symm fun t ht h => by
      rcases C.hS_to_R C.z1 C.hz1R t ht h with ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
      exact (hx1z1 h'.symm).elim; exact (hy1z1 h'.symm).elim; exact (hu1z1 h'.symm).elim; rfl; rfl
  have hz2_deg : (G.neighborFinset C.z2 ∩ C.R).card = 2 :=
    C.deg_R_single C.hz2R (C.hS ▸ by simp) C.hzz2.symm fun t ht h => by
      rcases C.hS_to_R C.z2 C.hz2R t ht h with ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
      exact (hx1z2 h'.symm).elim; exact (hy1z2 h'.symm).elim; exact (hu1z2 h'.symm).elim; rfl; rfl
  obtain ⟨Zcl, hZcl⟩ : ∃ s : Finset V, s = ({C.z1, C.z2} ∪ (G.neighborFinset C.z1 ∩ C.R) ∪ (G.neighborFinset C.z2 ∩ C.R)) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ s : Finset V, s = ({C.x1, C.y1, C.u1} ∪ (G.neighborFinset C.x1 ∩ C.R) ∪ (G.neighborFinset C.y1 ∩ C.R)) := ⟨_, rfl⟩
  have hZcl_sub : Zcl ⊆ C.R := by
    rw [hZcl]; refine union_subset (union_subset ?_ inter_subset_right) inter_subset_right
    intro w hw; simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl; exact C.hz1R; exact C.hz2R
  have hM_sub : M ⊆ C.R := by
    rw [hM]; refine union_subset (union_subset ?_ inter_subset_right) inter_subset_right
    intro w hw; simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl | rfl; exact C.hx1R; exact C.hy1R; exact C.hu1R
  -- Zcl and M are disjoint!
  have hZcl_disj_M : Disjoint Zcl M := by
    rw [Finset.disjoint_left]; intro w hwZ hwM
    rw [hZcl] at hwZ; rw [hM] at hwM
    simp only [mem_union, mem_insert, mem_singleton, mem_inter, mem_neighborFinset] at hwZ hwM
    rcases hwZ with ((rfl | rfl) | ⟨hz1w, hwR⟩) | ⟨hz2w, hwR⟩
    · rcases hwM with ((h | h | h) | ⟨h, _⟩) | ⟨h, _⟩
      · exact hx1z1 h.symm
      · exact hy1z1 h.symm
      · exact hu1z1 h.symm
      · exact C.hxz1 C.z1 (Or.inl rfl) hx1z1 h
      · exact C.hyz1 C.z1 (Or.inl rfl) hy1z1 h
    · rcases hwM with ((h | h | h) | ⟨h, _⟩) | ⟨h, _⟩
      · exact hx1z2 h.symm
      · exact hy1z2 h.symm
      · exact hu1z2 h.symm
      · exact C.hxz1 C.z2 (Or.inr rfl) hx1z2 h
      · exact C.hyz1 C.z2 (Or.inr rfl) hy1z2 h
    · rcases hwM with ((rfl | rfl | rfl) | ⟨hx1w, _⟩) | ⟨hy1w, _⟩
      · exact C.hxz1 C.z1 (Or.inl rfl) hx1z1 hz1w.symm
      · exact C.hyz1 C.z1 (Or.inl rfl) hy1z1 hz1w.symm
      · exact C.huz1 C.z1 (Or.inl rfl) hu1z1 hz1w.symm
      · exact C.hxz2 C.z1 (Or.inl rfl) w hwR hx1w hz1w.symm hx1w.ne.symm hz1w.ne.symm hx1z1
      · exact C.hyz2 C.z1 (Or.inl rfl) w hwR hy1w hz1w.symm hy1w.ne.symm hz1w.ne.symm hy1z1
    · rcases hwM with ((rfl | rfl | rfl) | ⟨hx1w, _⟩) | ⟨hy1w, _⟩
      · exact C.hxz1 C.z2 (Or.inr rfl) hx1z2 hz2w.symm
      · exact C.hyz1 C.z2 (Or.inr rfl) hy1z2 hz2w.symm
      · exact C.huz1 C.z2 (Or.inr rfl) hu1z2 hz2w.symm
      · exact C.hxz2 C.z2 (Or.inr rfl) w hwR hx1w hz2w.symm hx1w.ne.symm hz2w.ne.symm hx1z2
      · exact C.hyz2 C.z2 (Or.inr rfl) w hwR hy1w hz2w.symm hy1w.ne.symm hz2w.ne.symm hy1z2
  -- Key lower bound: 5 <= M.card!
  have hM_ge5 : 5 ≤ M.card := by
    have hxy_d := C.xy_disj_R
    by_cases hux : C.u1 = C.x1
    · -- u1 = x1 -> x1 !~ y1 (else C4 u-x1-y1-y-u!), deg_R(x1) = 1, deg_R(y1) = 2 -> |M| = 2 + 1 + 2 = 5
      have hxy_n : ¬ G.Adj C.x1 C.y1 := fun h =>
        C.hno4 C.u C.x1 C.y1 C.y (hux ▸ C.huu1) h C.hyy1.symm C.huy.symm
          (fun h' => C.notS C.hy1R (h' ▸ C.hS ▸ by simp)) (fun h' => C.notS C.hx1R (h' ▸ C.hS ▸ by simp))
      have hux_ne : C.x ≠ C.u := by
        have := C.hS_nodup; simp only [List.nodup_cons, List.mem_cons, not_or, ← ne_eq] at this; exact this.2.2.2.1.2.2.1
      have hdx1 : (G.neighborFinset C.x1 ∩ C.R).card = 1 :=
        C.deg_R_double C.hx1R (C.hS ▸ by simp) (C.hS ▸ by simp) hux_ne C.hxx1.symm (hux ▸ C.huu1.symm)
          fun t ht h => by
            rcases C.hS_to_R C.x1 C.hx1R t ht h with ⟨_, rfl⟩ | ⟨h', _⟩ | ⟨_, rfl⟩ | ⟨h', _⟩ | ⟨h', _⟩
            exact Or.inl rfl; exact (C.hx1y1 h').elim; exact Or.inr rfl; exact (hx1z1 h').elim; exact (hx1z2 h').elim
      have hdy1 : (G.neighborFinset C.y1 ∩ C.R).card = 2 :=
        C.deg_R_single C.hy1R (C.hS ▸ by simp) C.hyy1.symm fun t ht h => by
          rcases C.hS_to_R C.y1 C.hy1R t ht h with ⟨h', _⟩ | ⟨_, rfl⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩
          exact (C.hx1y1 h'.symm).elim; rfl; exact (C.hx1y1 (hux.symm.trans h'.symm)).elim
          exact (hy1z1 h').elim; exact (hy1z2 h').elim
      have hMeq : M = {C.x1, C.y1} ∪ (G.neighborFinset C.x1 ∩ C.R) ∪ (G.neighborFinset C.y1 ∩ C.R) := by
        rw [hM, hux]; congr 2; ext w; simp only [mem_insert, mem_singleton]; constructor <;> (rintro (rfl | rfl | rfl) <;> simp)
      have hd1 : Disjoint ({C.x1, C.y1} : Finset V) (G.neighborFinset C.x1 ∩ C.R) := by
        rw [Finset.disjoint_left]; intro w hw1 hw2
        have hxw := (mem_neighborFinset G C.x1 w).mp (mem_inter.mp hw2).1
        simp only [mem_insert, mem_singleton] at hw1; rcases hw1 with rfl | rfl; exact hxw.ne rfl; exact hxy_n hxw
      have hd2 : Disjoint ({C.x1, C.y1} : Finset V) (G.neighborFinset C.y1 ∩ C.R) := by
        rw [Finset.disjoint_left]; intro w hw1 hw2
        have hyw := (mem_neighborFinset G C.y1 w).mp (mem_inter.mp hw2).1
        simp only [mem_insert, mem_singleton] at hw1; rcases hw1 with rfl | rfl; exact hxy_n hyw.symm; exact hyw.ne rfl
      rw [hMeq, card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd2, hxy_d⟩),
        card_union_of_disjoint hd1, card_insert_of_notMem (by simp [C.hx1y1]), card_singleton, hdx1, hdy1]
    · by_cases huy : C.u1 = C.y1
      · -- symmetric: u1 = y1 -> x1 !~ y1 (C4 u-y1-x1-x-u), deg_R(x1)=2, deg_R(y1)=1 -> |M|=5
        have hxy_n : ¬ G.Adj C.x1 C.y1 := fun h =>
          C.hno4 C.u C.y1 C.x1 C.x (huy ▸ C.huu1) h.symm C.hxx1.symm C.hux.symm
            (fun h' => C.notS C.hx1R (h' ▸ C.hS ▸ by simp)) (fun h' => C.notS C.hy1R (h' ▸ C.hS ▸ by simp))
        have huy_ne : C.y ≠ C.u := by
          have := C.hS_nodup; simp only [List.nodup_cons, List.mem_cons, not_or, ← ne_eq] at this; exact this.2.2.2.2.1.2.1
        have hdy1 : (G.neighborFinset C.y1 ∩ C.R).card = 1 :=
          C.deg_R_double C.hy1R (C.hS ▸ by simp) (C.hS ▸ by simp) huy_ne C.hyy1.symm (huy ▸ C.huu1.symm)
            fun t ht h => by
              rcases C.hS_to_R C.y1 C.hy1R t ht h with ⟨h', _⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨h', _⟩ | ⟨h', _⟩
              exact (C.hx1y1 h'.symm).elim; exact Or.inl rfl; exact Or.inr rfl; exact (hy1z1 h').elim; exact (hy1z2 h').elim
        have hdx1 : (G.neighborFinset C.x1 ∩ C.R).card = 2 :=
          C.deg_R_single C.hx1R (C.hS ▸ by simp) C.hxx1.symm fun t ht h => by
            rcases C.hS_to_R C.x1 C.hx1R t ht h with ⟨_, rfl⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩
            rfl; exact (C.hx1y1 h').elim; exact (C.hx1y1 (h'.trans huy)).elim
            exact (hx1z1 h').elim; exact (hx1z2 h').elim
        have hMeq : M = {C.x1, C.y1} ∪ (G.neighborFinset C.x1 ∩ C.R) ∪ (G.neighborFinset C.y1 ∩ C.R) := by
          rw [hM, huy]; congr 2; ext w; simp only [mem_insert, mem_singleton]; constructor <;> (rintro (rfl | rfl | rfl) <;> simp)
        have hd1 : Disjoint ({C.x1, C.y1} : Finset V) (G.neighborFinset C.x1 ∩ C.R) := by
          rw [Finset.disjoint_left]; intro w hw1 hw2
          have hxw := (mem_neighborFinset G C.x1 w).mp (mem_inter.mp hw2).1
          simp only [mem_insert, mem_singleton] at hw1; rcases hw1 with rfl | rfl; exact hxw.ne rfl; exact hxy_n hxw
        have hd2 : Disjoint ({C.x1, C.y1} : Finset V) (G.neighborFinset C.y1 ∩ C.R) := by
          rw [Finset.disjoint_left]; intro w hw1 hw2
          have hyw := (mem_neighborFinset G C.y1 w).mp (mem_inter.mp hw2).1
          simp only [mem_insert, mem_singleton] at hw1; rcases hw1 with rfl | rfl; exact hxy_n hyw.symm; exact hyw.ne rfl
        rw [hMeq, card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd2, hxy_d⟩),
          card_union_of_disjoint hd1, card_insert_of_notMem (by simp [C.hx1y1]), card_singleton, hdx1, hdy1]
      · -- u1 ∉ {x1, y1}: deg_R(x1)=2, deg_R(y1)=2, u1 !~ x1, u1 !~ y1
        have hdx1 : (G.neighborFinset C.x1 ∩ C.R).card = 2 :=
          C.deg_R_single C.hx1R (C.hS ▸ by simp) C.hxx1.symm fun t ht h => by
            rcases C.hS_to_R C.x1 C.hx1R t ht h with ⟨_, rfl⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩
            rfl; exact (C.hx1y1 h').elim; exact (hux h'.symm).elim; exact (hx1z1 h').elim; exact (hx1z2 h').elim
        have hdy1 : (G.neighborFinset C.y1 ∩ C.R).card = 2 :=
          C.deg_R_single C.hy1R (C.hS ▸ by simp) C.hyy1.symm fun t ht h => by
            rcases C.hS_to_R C.y1 C.hy1R t ht h with ⟨h', _⟩ | ⟨_, rfl⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩
            exact (C.hx1y1 h'.symm).elim; rfl; exact (huy h'.symm).elim; exact (hy1z1 h').elim; exact (hy1z2 h').elim
        have h3_card : ({C.x1, C.y1, C.u1} : Finset V).card = 3 := by
          simp [C.hx1y1, Ne.symm hux, Ne.symm huy]
        have hsub : {C.x1, C.y1, C.u1} ∪ ((G.neighborFinset C.x1 ∩ C.R).erase C.y1) ∪
            ((G.neighborFinset C.y1 ∩ C.R).erase C.x1) ⊆ M := by
          rw [hM]; refine union_subset (union_subset (subset_union_left.trans subset_union_left)
            ((erase_subset _ _).trans (subset_union_right.trans subset_union_left)))
            ((erase_subset _ _).trans subset_union_right)
        have hd1 : Disjoint ({C.x1, C.y1, C.u1} : Finset V) ((G.neighborFinset C.x1 ∩ C.R).erase C.y1) := by
          rw [Finset.disjoint_left]; intro w hw1 hw2
          have hwy : w ≠ C.y1 := (mem_erase.mp hw2).1
          have hxw := (mem_neighborFinset G C.x1 w).mp (mem_inter.mp (mem_of_mem_erase hw2)).1
          simp only [mem_insert, mem_singleton] at hw1
          rcases hw1 with rfl | rfl | rfl; exact hxw.ne rfl; exact hwy rfl; exact C.hux1 hux hxw.symm
        have hd2 : Disjoint ({C.x1, C.y1, C.u1} : Finset V) ((G.neighborFinset C.y1 ∩ C.R).erase C.x1) := by
          rw [Finset.disjoint_left]; intro w hw1 hw2
          have hwx : w ≠ C.x1 := (mem_erase.mp hw2).1
          have hyw := (mem_neighborFinset G C.y1 w).mp (mem_inter.mp (mem_of_mem_erase hw2)).1
          simp only [mem_insert, mem_singleton] at hw1
          rcases hw1 with rfl | rfl | rfl; exact hwx rfl; exact hyw.ne rfl; exact C.huy1 huy hyw.symm
        have hd12 : Disjoint ((G.neighborFinset C.x1 ∩ C.R).erase C.y1) ((G.neighborFinset C.y1 ∩ C.R).erase C.x1) :=
          hxy_d.mono (erase_subset _ _) (erase_subset _ _)
        have hge1 : 1 ≤ ((G.neighborFinset C.x1 ∩ C.R).erase C.y1).card := by
          have := Finset.pred_card_le_card_erase (s := G.neighborFinset C.x1 ∩ C.R) (a := C.y1); omega
        have hge2 : 1 ≤ ((G.neighborFinset C.y1 ∩ C.R).erase C.x1).card := by
          have := Finset.pred_card_le_card_erase (s := G.neighborFinset C.y1 ∩ C.R) (a := C.x1); omega
        have := card_le_card hsub
        rw [card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd2, hd12⟩),
          card_union_of_disjoint hd1, h3_card] at this; omega
  -- Now split on G.Adj z1 z2!
  by_cases hz12 : G.Adj C.z1 C.z2
  · -- |Zcl| = 4, |M| >= 5, |R| <= 9 -> |R| = 9, R = Zcl ∪ M, and p1 ∈ N_R(z1){z2} has 0 nbrs in M!
    have hz1_er : ((G.neighborFinset C.z1 ∩ C.R).erase C.z2).card = 1 := by
      rw [card_erase_of_mem (mem_inter.mpr ⟨(mem_neighborFinset G C.z1 C.z2).mpr hz12, C.hz2R⟩), hz1_deg]
    have hz2_er : ((G.neighborFinset C.z2 ∩ C.R).erase C.z1).card = 1 := by
      rw [card_erase_of_mem (mem_inter.mpr ⟨(mem_neighborFinset G C.z2 C.z1).mpr hz12.symm, C.hz1R⟩), hz2_deg]
    obtain ⟨p1, hp1eq⟩ := Finset.card_eq_one.mp hz1_er
    obtain ⟨p2, hp2eq⟩ := Finset.card_eq_one.mp hz2_er
    have hp1m : p1 ∈ (G.neighborFinset C.z1 ∩ C.R).erase C.z2 := hp1eq ▸ mem_singleton_self p1
    have hp2m : p2 ∈ (G.neighborFinset C.z2 ∩ C.R).erase C.z1 := hp2eq ▸ mem_singleton_self p2
    have hp1R : p1 ∈ C.R := (mem_inter.mp (mem_of_mem_erase hp1m)).2
    have hz1p1 : G.Adj C.z1 p1 := (mem_neighborFinset G C.z1 p1).mp (mem_inter.mp (mem_of_mem_erase hp1m)).1
    have hp1z2 : p1 ≠ C.z2 := (mem_erase.mp hp1m).1
    have hz2p2 : G.Adj C.z2 p2 := (mem_neighborFinset G C.z2 p2).mp (mem_inter.mp (mem_of_mem_erase hp2m)).1
    have hp1_ne_p2 : p1 ≠ p2 := fun h =>
      Finset.disjoint_left.mp C.z_disj_R (mem_of_mem_erase hp1m) (h ▸ mem_of_mem_erase hp2m)
    have hZcl_eq : Zcl = {C.z1, C.z2, p1, p2} := by
      rw [hZcl]; ext w; simp only [mem_union, mem_insert, mem_singleton]
      constructor
      · rintro (((rfl | rfl) | hw1) | hw2)
        · simp
        · simp
        · by_cases hw : w = C.z2
          · subst hw; simp
          · have : w ∈ (G.neighborFinset C.z1 ∩ C.R).erase C.z2 := mem_erase.mpr ⟨hw, hw1⟩
            rw [hp1eq, mem_singleton] at this; subst this; simp
        · by_cases hw : w = C.z1
          · subst hw; simp
          · have : w ∈ (G.neighborFinset C.z2 ∩ C.R).erase C.z1 := mem_erase.mpr ⟨hw, hw2⟩
            rw [hp2eq, mem_singleton] at this; subst this; simp
      · rintro (rfl | rfl | rfl | rfl)
        · left; left; left; rfl
        · left; left; right; rfl
        · left; right; exact mem_of_mem_erase hp1m
        · right; exact mem_of_mem_erase hp2m
    have hZcl_card : Zcl.card = 4 := by
      rw [hZcl_eq]
      have hp2z1 : p2 ≠ C.z1 := (mem_erase.mp hp2m).1
      simp [C.hz1z2, hz1p1.ne, hp2z1.symm, hp1z2.symm, hz2p2.ne, hp1_ne_p2]
    have hU_card : (Zcl ∪ M).card = Zcl.card + M.card := card_union_of_disjoint hZcl_disj_M
    have hU_sub : Zcl ∪ M ⊆ C.R := union_subset hZcl_sub hM_sub
    have hle7 : (Zcl ∪ M).card ≤ 7 := (card_le_card hU_sub).trans C.hR_card; omega
  · -- z1 !~ z2 -> |Zcl| = 6, |M| >= 5 -> 6 + 5 = 11 > 9!
    have hd1 : Disjoint ({C.z1, C.z2} : Finset V) (G.neighborFinset C.z1 ∩ C.R) := by
      rw [Finset.disjoint_left]; intro w hw1 hw2
      have hzw := (mem_neighborFinset G C.z1 w).mp (mem_inter.mp hw2).1
      simp only [mem_insert, mem_singleton] at hw1; rcases hw1 with rfl | rfl; exact hzw.ne rfl; exact hz12 hzw
    have hd2 : Disjoint ({C.z1, C.z2} : Finset V) (G.neighborFinset C.z2 ∩ C.R) := by
      rw [Finset.disjoint_left]; intro w hw1 hw2
      have hzw := (mem_neighborFinset G C.z2 w).mp (mem_inter.mp hw2).1
      simp only [mem_insert, mem_singleton] at hw1; rcases hw1 with rfl | rfl; exact hz12 hzw.symm; exact hzw.ne rfl
    have hZcl_card : Zcl.card = 6 := by
      rw [hZcl, card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd2, C.z_disj_R⟩),
        card_union_of_disjoint hd1, card_insert_of_notMem (by simp [C.hz1z2]), card_singleton, hz1_deg, hz2_deg]
    have hle9 : (Zcl ∪ M).card ≤ 7 := (card_le_card (union_subset hZcl_sub hM_sub)).trans C.hR_card
    rw [card_union_of_disjoint hZcl_disj_M] at hle9; omega

-- Pattern 2: u1 = z1, x1 ∉ {z1, z2}, y1 ∉ {z1, z2}
private lemma case2b_pattern2 {V : Type} {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (C : Case2bCtx G)
    (hu1z1 : C.u1 = C.z1)
    (hx1z1 : C.x1 ≠ C.z1) (hx1z2 : C.x1 ≠ C.z2)
    (hy1z1 : C.y1 ≠ C.z1) (hy1z2 : C.y1 ≠ C.z2) : False := by
  have huz_ne : C.u ≠ C.z := by
    have := C.hS_nodup; simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq] at this; exact this.2.2.2.2.2.1.symm
  have hdx1 : (G.neighborFinset C.x1 ∩ C.R).card = 2 :=
    C.deg_R_single C.hx1R (C.hS ▸ by simp) C.hxx1.symm fun t ht h => by
      rcases C.hS_to_R C.x1 C.hx1R t ht h with ⟨_, rfl⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩
      rfl; exact (C.hx1y1 h').elim; exact (hx1z1 (h'.trans hu1z1)).elim; exact (hx1z1 h').elim; exact (hx1z2 h').elim
  have hdy1 : (G.neighborFinset C.y1 ∩ C.R).card = 2 :=
    C.deg_R_single C.hy1R (C.hS ▸ by simp) C.hyy1.symm fun t ht h => by
      rcases C.hS_to_R C.y1 C.hy1R t ht h with ⟨h', _⟩ | ⟨_, rfl⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩
      exact (C.hx1y1 h'.symm).elim; rfl; exact (hy1z1 (h'.trans hu1z1)).elim; exact (hy1z1 h').elim; exact (hy1z2 h').elim
  have hdz1 : (G.neighborFinset C.z1 ∩ C.R).card = 1 :=
    C.deg_R_double C.hz1R (C.hS ▸ by simp) (C.hS ▸ by simp) huz_ne (hu1z1 ▸ C.huu1.symm) C.hzz1.symm
      fun t ht h => by
        rcases C.hS_to_R C.z1 C.hz1R t ht h with ⟨h', _⟩ | ⟨h', _⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
        exact (hx1z1 h'.symm).elim; exact (hy1z1 h'.symm).elim; exact Or.inl rfl; exact Or.inr rfl; exact Or.inr rfl
  have hdz2 : (G.neighborFinset C.z2 ∩ C.R).card = 2 :=
    C.deg_R_single C.hz2R (C.hS ▸ by simp) C.hzz2.symm fun t ht h => by
      rcases C.hS_to_R C.z2 C.hz2R t ht h with ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
      exact (hx1z2 h'.symm).elim; exact (hy1z2 h'.symm).elim; exact (C.hz1z2 (h'.trans hu1z1).symm).elim; rfl; rfl
  obtain ⟨M, hM⟩ : ∃ s : Finset V, s = ({C.x1, C.y1} ∪ (G.neighborFinset C.x1 ∩ C.R) ∪ (G.neighborFinset C.y1 ∩ C.R)) := ⟨_, rfl⟩
  obtain ⟨Zcl, hZcl⟩ : ∃ s : Finset V, s = ({C.z1, C.z2} ∪ (G.neighborFinset C.z1 ∩ C.R) ∪ (G.neighborFinset C.z2 ∩ C.R)) := ⟨_, rfl⟩
  have hM_sub : M ⊆ C.R := by
    rw [hM]; refine union_subset (union_subset ?_ inter_subset_right) inter_subset_right
    intro w hw; simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl; exact C.hx1R; exact C.hy1R
  have hZcl_sub : Zcl ⊆ C.R := by
    rw [hZcl]; refine union_subset (union_subset ?_ inter_subset_right) inter_subset_right
    intro w hw; simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl; exact C.hz1R; exact C.hz2R
  have hdisj : Disjoint M Zcl := by
    rw [Finset.disjoint_left]; intro w hwM hwZ
    rw [hM] at hwM; rw [hZcl] at hwZ
    simp only [mem_union, mem_insert, mem_singleton, mem_inter, mem_neighborFinset] at hwM hwZ
    rcases hwM with ((rfl | rfl) | ⟨hx1w, hwR⟩) | ⟨hy1w, hwR⟩
    · rcases hwZ with ((h | h) | ⟨h, _⟩) | ⟨h, _⟩
      exact hx1z1 h; exact hx1z2 h; exact C.hxz1 C.z1 (Or.inl rfl) hx1z1 h.symm; exact C.hxz1 C.z2 (Or.inr rfl) hx1z2 h.symm
    · rcases hwZ with ((h | h) | ⟨h, _⟩) | ⟨h, _⟩
      exact hy1z1 h; exact hy1z2 h; exact C.hyz1 C.z1 (Or.inl rfl) hy1z1 h.symm; exact C.hyz1 C.z2 (Or.inr rfl) hy1z2 h.symm
    · rcases hwZ with ((rfl | rfl) | ⟨hz1w, _⟩) | ⟨hz2w, _⟩
      exact C.hxz1 C.z1 (Or.inl rfl) hx1z1 hx1w; exact C.hxz1 C.z2 (Or.inr rfl) hx1z2 hx1w
      exact C.hxz2 C.z1 (Or.inl rfl) w hwR hx1w hz1w.symm hx1w.ne.symm hz1w.ne.symm hx1z1
      exact C.hxz2 C.z2 (Or.inr rfl) w hwR hx1w hz2w.symm hx1w.ne.symm hz2w.ne.symm hx1z2
    · rcases hwZ with ((rfl | rfl) | ⟨hz1w, _⟩) | ⟨hz2w, _⟩
      exact C.hyz1 C.z1 (Or.inl rfl) hy1z1 hy1w; exact C.hyz1 C.z2 (Or.inr rfl) hy1z2 hy1w
      exact C.hyz2 C.z1 (Or.inl rfl) w hwR hy1w hz1w.symm hy1w.ne.symm hz1w.ne.symm hy1z1
      exact C.hyz2 C.z2 (Or.inr rfl) w hwR hy1w hz2w.symm hy1w.ne.symm hz2w.ne.symm hy1z2
  have hno_edge : ∀ m ∈ M, ∀ q ∈ Zcl, ¬ G.Adj m q := by
    intro m hm q hq hmq
    have hmR : m ∈ C.R := hM_sub hm; have hqR : q ∈ C.R := hZcl_sub hq
    have hm_ne_q : m ≠ q := hmq.ne
    have hnotZ : m ∉ Zcl := Finset.disjoint_left.mp hdisj hm
    have hnotM : q ∉ M := Finset.disjoint_right.mp hdisj hq
    have hx1_ne_q : C.x1 ≠ q := fun h => hnotM (hM ▸ by simp [h])
    have hy1_ne_q : C.y1 ≠ q := fun h => hnotM (hM ▸ by simp [h])
    have hm_ne_z1 : m ≠ C.z1 := fun h => hnotZ (hZcl ▸ by simp [h])
    have hm_ne_z2 : m ≠ C.z2 := fun h => hnotZ (hZcl ▸ by simp [h])
    rw [hM] at hm; rw [hZcl] at hq
    simp only [mem_union, mem_insert, mem_singleton, mem_inter, mem_neighborFinset] at hm hq
    rcases hm with ((rfl | rfl) | ⟨hx1m, _⟩) | ⟨hy1m, _⟩
    · rcases hq with ((rfl | rfl) | ⟨hz1q, _⟩) | ⟨hz2q, _⟩
      exact C.hxz1 C.z1 (Or.inl rfl) hx1z1 hmq; exact C.hxz1 C.z2 (Or.inr rfl) hx1z2 hmq
      exact C.hxz2 C.z1 (Or.inl rfl) q hqR hmq hz1q.symm hmq.ne.symm hz1q.ne.symm hx1z1
      exact C.hxz2 C.z2 (Or.inr rfl) q hqR hmq hz2q.symm hmq.ne.symm hz2q.ne.symm hx1z2
    · rcases hq with ((rfl | rfl) | ⟨hz1q, _⟩) | ⟨hz2q, _⟩
      exact C.hyz1 C.z1 (Or.inl rfl) hy1z1 hmq; exact C.hyz1 C.z2 (Or.inr rfl) hy1z2 hmq
      exact C.hyz2 C.z1 (Or.inl rfl) q hqR hmq hz1q.symm hmq.ne.symm hz1q.ne.symm hy1z1
      exact C.hyz2 C.z2 (Or.inr rfl) q hqR hmq hz2q.symm hmq.ne.symm hz2q.ne.symm hy1z2
    · rcases hq with ((rfl | rfl) | ⟨hz1q, _⟩) | ⟨hz2q, _⟩
      exact C.hxz2 C.z1 (Or.inl rfl) m hmR hx1m hmq hx1m.ne.symm hmq.ne hx1z1
      exact C.hxz2 C.z2 (Or.inr rfl) m hmR hx1m hmq hx1m.ne.symm hmq.ne hx1z2
      exact C.hxz3 C.z1 (Or.inl rfl) m hmR q hqR hx1m hmq hz1q.symm
        (by simp [hx1m.ne, hx1_ne_q, hx1z1, hm_ne_q, hm_ne_z1, hz1q.ne.symm])
      exact C.hxz3 C.z2 (Or.inr rfl) m hmR q hqR hx1m hmq hz2q.symm
        (by simp [hx1m.ne, hx1_ne_q, hx1z2, hm_ne_q, hm_ne_z2, hz2q.ne.symm])
    · rcases hq with ((rfl | rfl) | ⟨hz1q, _⟩) | ⟨hz2q, _⟩
      exact C.hyz2 C.z1 (Or.inl rfl) m hmR hy1m hmq hy1m.ne.symm hmq.ne hy1z1
      exact C.hyz2 C.z2 (Or.inr rfl) m hmR hy1m hmq hy1m.ne.symm hmq.ne hy1z2
      exact C.hyz3 C.z1 (Or.inl rfl) m hmR q hqR hy1m hmq hz1q.symm
        (by simp [hy1m.ne, hy1_ne_q, hy1z1, hm_ne_q, hm_ne_z1, hz1q.ne.symm])
      exact C.hyz3 C.z2 (Or.inr rfl) m hmR q hqR hy1m hmq hz2q.symm
        (by simp [hy1m.ne, hy1_ne_q, hy1z2, hm_ne_q, hm_ne_z2, hz2q.ne.symm])
  -- Compute |Zcl| (5 if z1 !~ z2, 3 if z1 ~ z2) and |M| (6 if x1 !~ y1, 4 if x1 ~ y1)
  by_cases hxy : G.Adj C.x1 C.y1
  · -- |M| = 4: x1, y1, a', b' with a' !~ b' (Rule xy len 3)
    have hax_er : ((G.neighborFinset C.x1 ∩ C.R).erase C.y1).card = 1 := by
      rw [card_erase_of_mem (mem_inter.mpr ⟨(mem_neighborFinset G C.x1 C.y1).mpr hxy, C.hy1R⟩), hdx1]
    have hby_er : ((G.neighborFinset C.y1 ∩ C.R).erase C.x1).card = 1 := by
      rw [card_erase_of_mem (mem_inter.mpr ⟨(mem_neighborFinset G C.y1 C.x1).mpr hxy.symm, C.hx1R⟩), hdy1]
    obtain ⟨a', ha'eq⟩ := Finset.card_eq_one.mp hax_er
    obtain ⟨b', hb'eq⟩ := Finset.card_eq_one.mp hby_er
    have ha'm : a' ∈ (G.neighborFinset C.x1 ∩ C.R).erase C.y1 := ha'eq ▸ mem_singleton_self a'
    have hb'm : b' ∈ (G.neighborFinset C.y1 ∩ C.R).erase C.x1 := hb'eq ▸ mem_singleton_self b'
    have ha'R : a' ∈ C.R := (mem_inter.mp (mem_of_mem_erase ha'm)).2
    have hb'R : b' ∈ C.R := (mem_inter.mp (mem_of_mem_erase hb'm)).2
    have hx1a' : G.Adj C.x1 a' := (mem_neighborFinset G C.x1 a').mp (mem_inter.mp (mem_of_mem_erase ha'm)).1
    have hy1b' : G.Adj C.y1 b' := (mem_neighborFinset G C.y1 b').mp (mem_inter.mp (mem_of_mem_erase hb'm)).1
    have ha'y1 : a' ≠ C.y1 := (mem_erase.mp ha'm).1
    have hb'x1 : b' ≠ C.x1 := (mem_erase.mp hb'm).1
    have ha'b' : a' ≠ b' := fun h => Finset.disjoint_left.mp C.xy_disj_R (mem_of_mem_erase ha'm) (h ▸ mem_of_mem_erase hb'm)
    have hM_eq : M = {C.x1, C.y1, a', b'} := by
      rw [hM]; ext w; simp only [mem_union, mem_insert, mem_singleton]
      constructor
      · rintro (((rfl | rfl) | hw1) | hw2)
        · simp
        · simp
        · by_cases hw : w = C.y1
          · subst hw; simp
          · have : w ∈ (G.neighborFinset C.x1 ∩ C.R).erase C.y1 := mem_erase.mpr ⟨hw, hw1⟩
            rw [ha'eq, mem_singleton] at this; subst this; simp
        · by_cases hw : w = C.x1
          · subst hw; simp
          · have : w ∈ (G.neighborFinset C.y1 ∩ C.R).erase C.x1 := mem_erase.mpr ⟨hw, hw2⟩
            rw [hb'eq, mem_singleton] at this; subst this; simp
      · rintro (rfl | rfl | rfl | rfl)
        · left; left; left; rfl
        · left; left; right; rfl
        · left; right; exact mem_of_mem_erase ha'm
        · right; exact mem_of_mem_erase hb'm
    have hM_card : M.card = 4 := by
      rw [hM_eq]; simp [C.hx1y1, hx1a'.ne, hb'x1.symm, ha'y1.symm, hy1b'.ne, ha'b']
    have hZcl_ge3 : 3 ≤ Zcl.card := by
      have hsub : {C.z1, C.z2} ∪ ((G.neighborFinset C.z2 ∩ C.R).erase C.z1) ⊆ Zcl := by
        rw [hZcl]; exact union_subset (subset_union_left.trans subset_union_left) ((erase_subset _ _).trans subset_union_right)
      have hd : Disjoint ({C.z1, C.z2} : Finset V) ((G.neighborFinset C.z2 ∩ C.R).erase C.z1) := by
        rw [Finset.disjoint_left]; intro w hw1 hw2
        have hwz1 := (mem_erase.mp hw2).1
        have hz2w := (mem_neighborFinset G C.z2 w).mp (mem_inter.mp (mem_of_mem_erase hw2)).1
        simp only [mem_insert, mem_singleton] at hw1; rcases hw1 with rfl | rfl; exact hwz1 rfl; exact hz2w.ne rfl
      have hge1 : 1 ≤ ((G.neighborFinset C.z2 ∩ C.R).erase C.z1).card := by
        have := Finset.pred_card_le_card_erase (s := G.neighborFinset C.z2 ∩ C.R) (a := C.z1); omega
      have := card_le_card hsub; rw [card_union_of_disjoint hd, card_insert_of_notMem (by simp [C.hz1z2]), card_singleton] at this; omega
    obtain ⟨L, hL⟩ : ∃ s, s = C.R \ (M ∪ Zcl) := ⟨_, rfl⟩
    have hL_card : L.card ≤ 2 := by
      rw [hL, card_sdiff, inter_eq_left.mpr (union_subset hM_sub hZcl_sub), card_union_of_disjoint hdisj, hM_card]
      have := C.hR_card; omega
    have ha'_notZ : a' ∉ Zcl := Finset.disjoint_left.mp hdisj (hM_eq ▸ by simp)
    have hb'_notZ : b' ∉ Zcl := Finset.disjoint_left.mp hdisj (hM_eq ▸ by simp)
    have ha'_deg : (G.neighborFinset a' ∩ C.R).card = 3 :=
      C.deg_R_int ha'R hx1a'.ne.symm ha'y1 (fun h => ha'_notZ (hZcl ▸ by simp [h, hu1z1]))
        (fun h => ha'_notZ (hZcl ▸ by simp [h])) (fun h => ha'_notZ (hZcl ▸ by simp [h]))
    have hb'_deg : (G.neighborFinset b' ∩ C.R).card = 3 :=
      C.deg_R_int hb'R hb'x1 hy1b'.ne.symm (fun h => hb'_notZ (hZcl ▸ by simp [h, hu1z1]))
        (fun h => hb'_notZ (hZcl ▸ by simp [h])) (fun h => hb'_notZ (hZcl ▸ by simp [h]))
    have ha'_sub : (G.neighborFinset a' ∩ C.R).erase C.x1 ⊆ G.neighborFinset a' ∩ L := by
      intro w hw
      have hwx1 := (mem_erase.mp hw).1
      have ha'w := (mem_neighborFinset G a' w).mp (mem_inter.mp (mem_of_mem_erase hw)).1
      have hwR := (mem_inter.mp (mem_of_mem_erase hw)).2
      have hw_notM : w ∉ M := by
        rw [hM_eq]; intro hwM; simp only [mem_insert, mem_singleton] at hwM
        rcases hwM with h | h | h | h
        · exact hwx1 h
        · rw [h] at ha'w; exact C.hxy2 a' ha'R hx1a' ha'w
        · rw [h] at ha'w; exact ha'w.ne rfl
        · rw [h] at ha'w; exact C.hxy3 a' ha'R b' hb'R hx1a' ha'w hy1b'.symm ha'y1 hb'x1
      have hw_notZ : w ∉ Zcl := fun hwZ => hno_edge a' (hM_eq ▸ by simp) w hwZ ha'w
      exact mem_inter.mpr ⟨(mem_inter.mp (mem_of_mem_erase hw)).1, hL ▸ mem_sdiff.mpr ⟨hwR, by simp [hw_notM, hw_notZ]⟩⟩
    have hb'_sub : (G.neighborFinset b' ∩ C.R).erase C.y1 ⊆ G.neighborFinset b' ∩ L := by
      intro w hw
      have hwy1 := (mem_erase.mp hw).1
      have hb'w := (mem_neighborFinset G b' w).mp (mem_inter.mp (mem_of_mem_erase hw)).1
      have hwR := (mem_inter.mp (mem_of_mem_erase hw)).2
      have hw_notM : w ∉ M := by
        rw [hM_eq]; intro hwM; simp only [mem_insert, mem_singleton] at hwM
        rcases hwM with h | h | h | h
        · rw [h] at hb'w; exact C.hxy2 b' hb'R hb'w.symm hy1b'.symm
        · exact hwy1 h
        · rw [h] at hb'w; exact C.hxy3 a' ha'R b' hb'R hx1a' hb'w.symm hy1b'.symm ha'y1 hb'x1
        · rw [h] at hb'w; exact hb'w.ne rfl
      have hw_notZ : w ∉ Zcl := fun hwZ => hno_edge b' (hM_eq ▸ by simp) w hwZ hb'w
      exact mem_inter.mpr ⟨(mem_inter.mp (mem_of_mem_erase hw)).1, hL ▸ mem_sdiff.mpr ⟨hwR, by simp [hw_notM, hw_notZ]⟩⟩
    have ha'2 : 2 ≤ (G.neighborFinset a' ∩ L).card := by
      have := card_le_card ha'_sub
      rw [card_erase_of_mem (mem_inter.mpr ⟨(mem_neighborFinset G a' C.x1).mpr hx1a'.symm, C.hx1R⟩), ha'_deg] at this; exact this
    have hb'2 : 2 ≤ (G.neighborFinset b' ∩ L).card := by
      have := card_le_card hb'_sub
      rw [card_erase_of_mem (mem_inter.mpr ⟨(mem_neighborFinset G b' C.y1).mpr hy1b'.symm, C.hy1R⟩), hb'_deg] at this; exact this
    exact no_two_in_two G C.hno4 ha'b' hL_card ha'2 hb'2
  · -- x1 !~ y1 -> |M| = 6!
    have hd1 : Disjoint ({C.x1, C.y1} : Finset V) (G.neighborFinset C.x1 ∩ C.R) := by
      rw [Finset.disjoint_left]; intro w hw1 hw2
      have hxw := (mem_neighborFinset G C.x1 w).mp (mem_inter.mp hw2).1
      simp only [mem_insert, mem_singleton] at hw1; rcases hw1 with rfl | rfl; exact hxw.ne rfl; exact hxy hxw
    have hd2 : Disjoint ({C.x1, C.y1} : Finset V) (G.neighborFinset C.y1 ∩ C.R) := by
      rw [Finset.disjoint_left]; intro w hw1 hw2
      have hyw := (mem_neighborFinset G C.y1 w).mp (mem_inter.mp hw2).1
      simp only [mem_insert, mem_singleton] at hw1; rcases hw1 with rfl | rfl; exact hxy hyw.symm; exact hyw.ne rfl
    have hM_card : M.card = 6 := by
      rw [hM, card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd2, C.xy_disj_R⟩),
        card_union_of_disjoint hd1, card_insert_of_notMem (by simp [C.hx1y1]), card_singleton, hdx1, hdy1]
    by_cases hz12 : G.Adj C.z1 C.z2
    · -- |Zcl| = 3 -> R = M ∪ Zcl, p ∈ N_R(z2){z1} has deg_R(p) <= 1!
      have hz2_er : ((G.neighborFinset C.z2 ∩ C.R).erase C.z1).card = 1 := by
        rw [card_erase_of_mem (mem_inter.mpr ⟨(mem_neighborFinset G C.z2 C.z1).mpr hz12.symm, C.hz1R⟩), hdz2]
      obtain ⟨p, hpEq⟩ := Finset.card_eq_one.mp hz2_er
      have hpm : p ∈ (G.neighborFinset C.z2 ∩ C.R).erase C.z1 := hpEq ▸ mem_singleton_self p
      have hpR : p ∈ C.R := (mem_inter.mp (mem_of_mem_erase hpm)).2
      have hz2p : G.Adj C.z2 p := (mem_neighborFinset G C.z2 p).mp (mem_inter.mp (mem_of_mem_erase hpm)).1
      have hpz1 : p ≠ C.z1 := (mem_erase.mp hpm).1
      have hz1_only : G.neighborFinset C.z1 ∩ C.R = {C.z2} :=
        (Finset.eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_neighborFinset G C.z1 C.z2).mpr hz12, C.hz2R⟩)) (by rw [card_singleton, hdz1])).symm
      have hZcl_eq : Zcl = {C.z1, C.z2, p} := by
        rw [hZcl, hz1_only]; ext w; simp only [mem_union, mem_insert, mem_singleton]
        constructor
        · rintro (((rfl | rfl) | rfl) | hw2)
          · simp
          · simp
          · simp
          · by_cases hw : w = C.z1
            · subst hw; simp
            · have : w ∈ (G.neighborFinset C.z2 ∩ C.R).erase C.z1 := mem_erase.mpr ⟨hw, hw2⟩
              rw [hpEq, mem_singleton] at this; subst this; simp
        · rintro (rfl | rfl | rfl)
          · left; left; left; rfl
          · left; left; right; rfl
          · right; exact mem_of_mem_erase hpm
      have hZcl_card : Zcl.card = 3 := by rw [hZcl_eq]; simp [C.hz1z2, hpz1.symm, hz2p.ne]
      have hle7 : (M ∪ Zcl).card ≤ 7 := (card_le_card (union_subset hM_sub hZcl_sub)).trans C.hR_card
      rw [card_union_of_disjoint hdisj, hM_card, hZcl_card] at hle7; omega
    · -- z1 !~ z2 -> |Zcl| = 5, 6 + 5 = 11 > 9!
      have hd1 : Disjoint ({C.z1, C.z2} : Finset V) (G.neighborFinset C.z1 ∩ C.R) := by
        rw [Finset.disjoint_left]; intro w hw1 hw2
        have hzw := (mem_neighborFinset G C.z1 w).mp (mem_inter.mp hw2).1
        simp only [mem_insert, mem_singleton] at hw1; rcases hw1 with rfl | rfl; exact hzw.ne rfl; exact hz12 hzw
      have hd2 : Disjoint ({C.z1, C.z2} : Finset V) (G.neighborFinset C.z2 ∩ C.R) := by
        rw [Finset.disjoint_left]; intro w hw1 hw2
        have hzw := (mem_neighborFinset G C.z2 w).mp (mem_inter.mp hw2).1
        simp only [mem_insert, mem_singleton] at hw1; rcases hw1 with rfl | rfl; exact hz12 hzw.symm; exact hzw.ne rfl
      have hZcl_card : Zcl.card = 5 := by
        rw [hZcl, card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd2, C.z_disj_R⟩),
          card_union_of_disjoint hd1, card_insert_of_notMem (by simp [C.hz1z2]), card_singleton, hdz1, hdz2]
      have hle9 : (M ∪ Zcl).card ≤ 7 := (card_le_card (union_subset hM_sub hZcl_sub)).trans C.hR_card
      rw [card_union_of_disjoint hdisj, hM_card, hZcl_card] at hle9; omega


-- Pattern 3a: x1 = z1, u1 = z1, y1 ∉ {z1, z2}
private lemma case2b_pattern3a {V : Type} {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (C : Case2bCtx G)
    (hx1z1 : C.x1 = C.z1) (hu1z1 : C.u1 = C.z1)
    (hy1z1 : C.y1 ≠ C.z1) (hy1z2 : C.y1 ≠ C.z2) : False := by
  have hxuz_card : ({C.x, C.u, C.z} : Finset V).card = 3 := by
    have h := C.hS_nodup; simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq, List.nodup_nil, not_false_eq_true, and_true] at h
    simp [h.2.2.2.1.2.2, h.2.2.2.1.2.1, h.2.2.2.2.2.symm]
  have hdx1_0 : (G.neighborFinset C.z1 ∩ C.R).card = 0 := by
    have h3 : G.neighborFinset C.z1 ∩ C.S = {C.x, C.u, C.z} := by
      ext t; simp only [mem_inter, mem_neighborFinset, mem_insert, mem_singleton]
      constructor
      · rintro ⟨ht, htS⟩
        rcases C.hS_to_R C.z1 C.hz1R t htS ht with ⟨_, rfl⟩ | ⟨h', _⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
        exact Or.inl rfl; exact (hy1z1 h'.symm).elim; exact Or.inr (Or.inl rfl)
        exact Or.inr (Or.inr rfl); exact Or.inr (Or.inr rfl)
      · rintro (rfl | rfl | rfl)
        exact ⟨hx1z1 ▸ C.hxx1.symm, C.hS ▸ by simp⟩
        exact ⟨hu1z1 ▸ C.huu1.symm, C.hS ▸ by simp⟩
        exact ⟨C.hzz1.symm, C.hS ▸ by simp⟩
    have := C.deg_R_of_S C.hz1R h3; rw [hxuz_card] at this; omega
  have hdy1 : (G.neighborFinset C.y1 ∩ C.R).card = 2 :=
    C.deg_R_single C.hy1R (C.hS ▸ by simp) C.hyy1.symm fun t ht h => by
      rcases C.hS_to_R C.y1 C.hy1R t ht h with ⟨h', _⟩ | ⟨_, rfl⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩
      exact (hy1z1 (h'.trans hx1z1)).elim; rfl; exact (hy1z1 (h'.trans hu1z1)).elim
      exact (hy1z1 h').elim; exact (hy1z2 h').elim
  have hdz2 : (G.neighborFinset C.z2 ∩ C.R).card = 2 :=
    C.deg_R_single C.hz2R (C.hS ▸ by simp) C.hzz2.symm fun t ht h => by
      rcases C.hS_to_R C.z2 C.hz2R t ht h with ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
      exact (C.hz1z2 (h'.trans hx1z1).symm).elim; exact (hy1z2 h'.symm).elim
      exact (C.hz1z2 (h'.trans hu1z1).symm).elim; rfl; rfl
  obtain ⟨q1, q2, hq12, hNy1⟩ := Finset.card_eq_two.mp hdy1
  obtain ⟨p1, p2, hp12, hNz2⟩ := Finset.card_eq_two.mp hdz2
  have hq1m : q1 ∈ G.neighborFinset C.y1 ∩ C.R := hNy1 ▸ mem_insert_self q1 {q2}
  have hq2m : q2 ∈ G.neighborFinset C.y1 ∩ C.R := hNy1 ▸ mem_insert_of_mem (mem_singleton_self q2)
  have hp1m : p1 ∈ G.neighborFinset C.z2 ∩ C.R := hNz2 ▸ mem_insert_self p1 {p2}
  have hp2m : p2 ∈ G.neighborFinset C.z2 ∩ C.R := hNz2 ▸ mem_insert_of_mem (mem_singleton_self p2)
  have hq1R := (mem_inter.mp hq1m).2; have hq2R := (mem_inter.mp hq2m).2
  have hp1R := (mem_inter.mp hp1m).2; have hp2R := (mem_inter.mp hp2m).2
  have hyq1 : G.Adj C.y1 q1 := (mem_neighborFinset G C.y1 q1).mp (mem_inter.mp hq1m).1
  have hyq2 : G.Adj C.y1 q2 := (mem_neighborFinset G C.y1 q2).mp (mem_inter.mp hq2m).1
  have hzp1 : G.Adj C.z2 p1 := (mem_neighborFinset G C.z2 p1).mp (mem_inter.mp hp1m).1
  have hzp2 : G.Adj C.z2 p2 := (mem_neighborFinset G C.z2 p2).mp (mem_inter.mp hp2m).1
  -- z1 has 0 neighbors in R!
  have hz1_noR : ∀ w ∈ C.R, ¬ G.Adj C.z1 w := fun w hw h => by
    have hmem : w ∈ G.neighborFinset C.z1 ∩ C.R := mem_inter.mpr ⟨(mem_neighborFinset G C.z1 w).mpr h, hw⟩
    rw [card_eq_zero.mp hdx1_0] at hmem; exact notMem_empty w hmem
  have hq1z1 : q1 ≠ C.z1 := fun h => hz1_noR C.y1 C.hy1R (h ▸ hyq1.symm)
  have hq2z1 : q2 ≠ C.z1 := fun h => hz1_noR C.y1 C.hy1R (h ▸ hyq2.symm)
  have hp1z1 : p1 ≠ C.z1 := fun h => hz1_noR C.z2 C.hz2R (h ▸ hzp1.symm)
  have hp2z1 : p2 ≠ C.z1 := fun h => hz1_noR C.z2 C.hz2R (h ▸ hzp2.symm)
  have hq1z2 : q1 ≠ C.z2 := fun h => C.hyz1 C.z2 (Or.inr rfl) hy1z2 (h ▸ hyq1)
  have hq2z2 : q2 ≠ C.z2 := fun h => C.hyz1 C.z2 (Or.inr rfl) hy1z2 (h ▸ hyq2)
  have hp1y1 : p1 ≠ C.y1 := fun h => C.hyz1 C.z2 (Or.inr rfl) hy1z2 (h ▸ hzp1.symm)
  have hp2y1 : p2 ≠ C.y1 := fun h => C.hyz1 C.z2 (Or.inr rfl) hy1z2 (h ▸ hzp2.symm)
  have hqp_ne : ∀ q ∈ ({q1, q2} : Finset V), ∀ p ∈ ({p1, p2} : Finset V), q ≠ p := by
    intro q hq p hp hqp; subst hqp
    have hqm : q ∈ G.neighborFinset C.y1 ∩ C.R := hNy1 ▸ hq
    have hpm : q ∈ G.neighborFinset C.z2 ∩ C.R := hNz2 ▸ hp
    have hyq := (mem_neighborFinset G C.y1 q).mp (mem_inter.mp hqm).1
    have hzq := (mem_neighborFinset G C.z2 q).mp (mem_inter.mp hpm).1
    exact C.hyz2 C.z2 (Or.inr rfl) q (mem_inter.mp hqm).2 hyq hzq.symm hyq.ne.symm hzq.ne.symm hy1z2
  have hqp_nadj : ∀ q ∈ ({q1, q2} : Finset V), ∀ p ∈ ({p1, p2} : Finset V), ¬ G.Adj q p := by
    intro q hq p hp hqp
    have hqm : q ∈ G.neighborFinset C.y1 ∩ C.R := hNy1 ▸ hq
    have hpm : p ∈ G.neighborFinset C.z2 ∩ C.R := hNz2 ▸ hp
    have hyq := (mem_neighborFinset G C.y1 q).mp (mem_inter.mp hqm).1
    have hzp := (mem_neighborFinset G C.z2 p).mp (mem_inter.mp hpm).1
    have hqy1 : q ≠ C.y1 := hyq.ne.symm; have hpz2 : p ≠ C.z2 := hzp.ne.symm
    have hqz2 : q ≠ C.z2 := fun h => C.hyz1 C.z2 (Or.inr rfl) hy1z2 (h ▸ hyq)
    have hpy1 : p ≠ C.y1 := fun h => C.hyz1 C.z2 (Or.inr rfl) hy1z2 (h ▸ hzp.symm)
    exact C.hyz3 C.z2 (Or.inr rfl) q (mem_inter.mp hqm).2 p (mem_inter.mp hpm).2 hyq hqp hzp.symm
      (by simp [hyq.ne, hpy1.symm, hy1z2, hqp.ne, hqz2, hpz2])
  obtain ⟨U, hU⟩ : ∃ s : Finset V, s = {C.z1, C.y1, q1, q2, C.z2, p1, p2} := ⟨_, rfl⟩
  have hU_sub : U ⊆ C.R := by
    rw [hU]; intro w hw; simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exact C.hz1R; exact C.hy1R; exact hq1R; exact hq2R; exact C.hz2R; exact hp1R; exact hp2R
  have hU_card : U.card = 7 := by
    rw [hU]
    have hq1p1 := hqp_ne q1 (by simp) p1 (by simp); have hq1p2 := hqp_ne q1 (by simp) p2 (by simp)
    have hq2p1 := hqp_ne q2 (by simp) p1 (by simp); have hq2p2 := hqp_ne q2 (by simp) p2 (by simp)
    simp [hy1z1.symm, hq1z1.symm, hq2z1.symm, C.hz1z2, hp1z1.symm, hp2z1.symm,
      hyq1.ne, hyq2.ne, hy1z2, hp1y1.symm, hp2y1.symm,
      hq12, hq1z2, hq1p1, hq1p2, hq2z2, hq2p1, hq2p2, hzp1.ne, hzp2.ne, hp12]
  obtain ⟨L, hL⟩ : ∃ s, s = C.R \ U := ⟨_, rfl⟩
  have hL_card : L.card ≤ 2 := by
    rw [hL, card_sdiff, inter_eq_left.mpr hU_sub, hU_card]; have := C.hR_card; omega
  have hq_deg : ∀ q ∈ ({q1, q2} : Finset V), (G.neighborFinset q ∩ C.R).card = 3 := fun q hq => by
    simp only [mem_insert, mem_singleton] at hq
    rcases hq with rfl | rfl
    · exact C.deg_R_int hq1R (hx1z1 ▸ hq1z1) hyq1.ne.symm (hu1z1 ▸ hq1z1) hq1z1 hq1z2
    · exact C.deg_R_int hq2R (hx1z1 ▸ hq2z1) hyq2.ne.symm (hu1z1 ▸ hq2z1) hq2z1 hq2z2
  have hp_deg : ∀ p ∈ ({p1, p2} : Finset V), (G.neighborFinset p ∩ C.R).card = 3 := fun p hp => by
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact C.deg_R_int hp1R (hx1z1 ▸ hp1z1) hp1y1 (hu1z1 ▸ hp1z1) hp1z1 hzp1.ne.symm
    · exact C.deg_R_int hp2R (hx1z1 ▸ hp2z1) hp2y1 (hu1z1 ▸ hp2z1) hp2z1 hzp2.ne.symm
  -- Any neighbor of q1 in R outside {y1, q2} must be in L!
  have hq1_sub : ∀ w, w ∈ G.neighborFinset q1 ∩ C.R → w ≠ C.y1 → w ≠ q2 → w ∈ G.neighborFinset q1 ∩ L := by
    intro w hw hwy hwq2
    have hqw := (mem_neighborFinset G q1 w).mp (mem_inter.mp hw).1
    have hwR := (mem_inter.mp hw).2
    have hw_notU : w ∉ U := by
      rw [hU]; intro hmem; simp only [mem_insert, mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | h | h
      · exact hz1_noR q1 hq1R hqw.symm
      · exact hwy rfl
      · exact hqw.ne rfl
      · exact hwq2 rfl
      · exact C.hyz2 C.z2 (Or.inr rfl) q1 hq1R hyq1 hqw hyq1.ne.symm hq1z2 hy1z2
      · rw [h] at hqw; exact hqp_nadj q1 (by simp) p1 (by simp) hqw
      · rw [h] at hqw; exact hqp_nadj q1 (by simp) p2 (by simp) hqw
    exact mem_inter.mpr ⟨(mem_inter.mp hw).1, hL ▸ mem_sdiff.mpr ⟨hwR, hw_notU⟩⟩
  have hq2_sub : ∀ w, w ∈ G.neighborFinset q2 ∩ C.R → w ≠ C.y1 → w ≠ q1 → w ∈ G.neighborFinset q2 ∩ L := by
    intro w hw hwy hwq1
    have hqw := (mem_neighborFinset G q2 w).mp (mem_inter.mp hw).1
    have hwR := (mem_inter.mp hw).2
    have hw_notU : w ∉ U := by
      rw [hU]; intro hmem; simp only [mem_insert, mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | h | h
      · exact hz1_noR q2 hq2R hqw.symm
      · exact hwy rfl
      · exact hwq1 rfl
      · exact hqw.ne rfl
      · exact C.hyz2 C.z2 (Or.inr rfl) q2 hq2R hyq2 hqw hyq2.ne.symm hq2z2 hy1z2
      · rw [h] at hqw; exact hqp_nadj q2 (by simp) p1 (by simp) hqw
      · rw [h] at hqw; exact hqp_nadj q2 (by simp) p2 (by simp) hqw
    exact mem_inter.mpr ⟨(mem_inter.mp hw).1, hL ▸ mem_sdiff.mpr ⟨hwR, hw_notU⟩⟩
  have hp1_sub : ∀ w, w ∈ G.neighborFinset p1 ∩ C.R → w ≠ C.z2 → w ≠ p2 → w ∈ G.neighborFinset p1 ∩ L := by
    intro w hw hwz hwp2
    have hpw := (mem_neighborFinset G p1 w).mp (mem_inter.mp hw).1
    have hwR := (mem_inter.mp hw).2
    have hw_notU : w ∉ U := by
      rw [hU]; intro hmem; simp only [mem_insert, mem_singleton] at hmem
      rcases hmem with rfl | rfl | h | h | rfl | rfl | rfl
      · exact hz1_noR p1 hp1R hpw.symm
      · exact C.hyz2 C.z2 (Or.inr rfl) p1 hp1R hpw.symm hzp1.symm hp1y1 hzp1.ne.symm hy1z2
      · rw [h] at hpw; exact hqp_nadj q1 (by simp) p1 (by simp) hpw.symm
      · rw [h] at hpw; exact hqp_nadj q2 (by simp) p1 (by simp) hpw.symm
      · exact hwz rfl
      · exact hpw.ne rfl
      · exact hwp2 rfl
    exact mem_inter.mpr ⟨(mem_inter.mp hw).1, hL ▸ mem_sdiff.mpr ⟨hwR, hw_notU⟩⟩
  have hp2_sub : ∀ w, w ∈ G.neighborFinset p2 ∩ C.R → w ≠ C.z2 → w ≠ p1 → w ∈ G.neighborFinset p2 ∩ L := by
    intro w hw hwz hwp1
    have hpw := (mem_neighborFinset G p2 w).mp (mem_inter.mp hw).1
    have hwR := (mem_inter.mp hw).2
    have hw_notU : w ∉ U := by
      rw [hU]; intro hmem; simp only [mem_insert, mem_singleton] at hmem
      rcases hmem with rfl | rfl | h | h | rfl | rfl | rfl
      · exact hz1_noR p2 hp2R hpw.symm
      · exact C.hyz2 C.z2 (Or.inr rfl) p2 hp2R hpw.symm hzp2.symm hp2y1 hzp2.ne.symm hy1z2
      · rw [h] at hpw; exact hqp_nadj q1 (by simp) p2 (by simp) hpw.symm
      · rw [h] at hpw; exact hqp_nadj q2 (by simp) p2 (by simp) hpw.symm
      · exact hwz rfl
      · exact hwp1 rfl
      · exact hpw.ne rfl
    exact mem_inter.mpr ⟨(mem_inter.mp hw).1, hL ▸ mem_sdiff.mpr ⟨hwR, hw_notU⟩⟩
  by_cases hq_adj : G.Adj q1 q2
  · by_cases hp_adj : G.Adj p1 p2
    · -- Both q1~q2 and p1~p2: each of q1,q2 has >=1 nbr in L (distinct by C4 with y1),
      -- each of p1,p2 has >=1 nbr in L (distinct by C4 with z2) -> L = {l1,l2} -> explicit C8!
      have hq1L : 1 ≤ (G.neighborFinset q1 ∩ L).card := by
        have hsub : ((G.neighborFinset q1 ∩ C.R).erase C.y1).erase q2 ⊆ G.neighborFinset q1 ∩ L := by
          intro w hw; exact hq1_sub w (mem_of_mem_erase (mem_of_mem_erase hw)) (mem_erase.mp (mem_of_mem_erase hw)).1 (mem_erase.mp hw).1
        have h1 : (((G.neighborFinset q1 ∩ C.R).erase C.y1).erase q2).card = 1 := by
          rw [card_erase_of_mem (mem_erase.mpr ⟨hyq2.ne.symm, mem_inter.mpr ⟨(mem_neighborFinset G q1 q2).mpr hq_adj, hq2R⟩⟩),
              card_erase_of_mem (mem_inter.mpr ⟨(mem_neighborFinset G q1 C.y1).mpr hyq1.symm, C.hy1R⟩), hq_deg q1 (by simp)]
        have := card_le_card hsub; omega
      have hq2L : 1 ≤ (G.neighborFinset q2 ∩ L).card := by
        have hsub : ((G.neighborFinset q2 ∩ C.R).erase C.y1).erase q1 ⊆ G.neighborFinset q2 ∩ L := by
          intro w hw; exact hq2_sub w (mem_of_mem_erase (mem_of_mem_erase hw)) (mem_erase.mp (mem_of_mem_erase hw)).1 (mem_erase.mp hw).1
        have h1 : (((G.neighborFinset q2 ∩ C.R).erase C.y1).erase q1).card = 1 := by
          rw [card_erase_of_mem (mem_erase.mpr ⟨hyq1.ne.symm, mem_inter.mpr ⟨(mem_neighborFinset G q2 q1).mpr hq_adj.symm, hq1R⟩⟩),
              card_erase_of_mem (mem_inter.mpr ⟨(mem_neighborFinset G q2 C.y1).mpr hyq2.symm, C.hy1R⟩), hq_deg q2 (by simp)]
        have := card_le_card hsub; omega
      have hp1L : 1 ≤ (G.neighborFinset p1 ∩ L).card := by
        have hsub : ((G.neighborFinset p1 ∩ C.R).erase C.z2).erase p2 ⊆ G.neighborFinset p1 ∩ L := by
          intro w hw; exact hp1_sub w (mem_of_mem_erase (mem_of_mem_erase hw)) (mem_erase.mp (mem_of_mem_erase hw)).1 (mem_erase.mp hw).1
        have h1 : (((G.neighborFinset p1 ∩ C.R).erase C.z2).erase p2).card = 1 := by
          rw [card_erase_of_mem (mem_erase.mpr ⟨hzp2.ne.symm, mem_inter.mpr ⟨(mem_neighborFinset G p1 p2).mpr hp_adj, hp2R⟩⟩),
              card_erase_of_mem (mem_inter.mpr ⟨(mem_neighborFinset G p1 C.z2).mpr hzp1.symm, C.hz2R⟩), hp_deg p1 (by simp)]
        have := card_le_card hsub; omega
      have hp2L : 1 ≤ (G.neighborFinset p2 ∩ L).card := by
        have hsub : ((G.neighborFinset p2 ∩ C.R).erase C.z2).erase p1 ⊆ G.neighborFinset p2 ∩ L := by
          intro w hw; exact hp2_sub w (mem_of_mem_erase (mem_of_mem_erase hw)) (mem_erase.mp (mem_of_mem_erase hw)).1 (mem_erase.mp hw).1
        have h1 : (((G.neighborFinset p2 ∩ C.R).erase C.z2).erase p1).card = 1 := by
          rw [card_erase_of_mem (mem_erase.mpr ⟨hzp1.ne.symm, mem_inter.mpr ⟨(mem_neighborFinset G p2 p1).mpr hp_adj.symm, hp1R⟩⟩),
              card_erase_of_mem (mem_inter.mpr ⟨(mem_neighborFinset G p2 C.z2).mpr hzp2.symm, C.hz2R⟩), hp_deg p2 (by simp)]
        have := card_le_card hsub; omega
      obtain ⟨l1, hl1m⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset q1 ∩ L).card)
      obtain ⟨l2, hl2m⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset q2 ∩ L).card)
      obtain ⟨k1, hk1m⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset p1 ∩ L).card)
      obtain ⟨k2, hk2m⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset p2 ∩ L).card)
      have hq1l1 : G.Adj q1 l1 := (mem_neighborFinset G q1 l1).mp (mem_inter.mp hl1m).1
      have hq2l2 : G.Adj q2 l2 := (mem_neighborFinset G q2 l2).mp (mem_inter.mp hl2m).1
      have hp1k1 : G.Adj p1 k1 := (mem_neighborFinset G p1 k1).mp (mem_inter.mp hk1m).1
      have hp2k2 : G.Adj p2 k2 := (mem_neighborFinset G p2 k2).mp (mem_inter.mp hk2m).1
      have hl1L := (mem_inter.mp hl1m).2; have hl2L := (mem_inter.mp hl2m).2
      have hk1L := (mem_inter.mp hk1m).2; have hk2L := (mem_inter.mp hk2m).2
      have hl12 : l1 ≠ l2 := fun h => C.hno4 C.y1 q1 l1 q2 hyq1 hq1l1 (h ▸ hq2l2.symm) hyq2.symm
        (fun h' => (mem_sdiff.mp (hL ▸ hl1L)).2 (hU ▸ by simp [h'])) hq12
      have hk12 : k1 ≠ k2 := fun h => C.hno4 C.z2 p1 k1 p2 hzp1 hp1k1 (h ▸ hp2k2.symm) hzp2.symm
        (fun h' => (mem_sdiff.mp (hL ▸ hk1L)).2 (hU ▸ by simp [h'])) hp12
      have hLeq : L = {l1, l2} :=
        (Finset.eq_of_subset_of_card_le (by intro w hw; simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl; exact hl1L; exact hl2L)
          (by rw [card_insert_of_notMem (by simp [hl12]), card_singleton]; exact hL_card)).symm
      have hl1_notU : l1 ∉ U := (mem_sdiff.mp (hL ▸ hl1L)).2
      have hl2_notU : l2 ∉ U := (mem_sdiff.mp (hL ▸ hl2L)).2
      have hneU : ∀ l, l ∉ U → ∀ w ∈ U, l ≠ w := fun l hl w hw h => hl (h ▸ hw)
      have hq1p1 := hqp_ne q1 (by simp) p1 (by simp); have hq1p2 := hqp_ne q1 (by simp) p2 (by simp)
      have hq2p1 := hqp_ne q2 (by simp) p1 (by simp); have hq2p2 := hqp_ne q2 (by simp) p2 (by simp)
      rw [hLeq] at hk1L hk2L; simp only [mem_insert, mem_singleton] at hk1L hk2L
      rcases hk1L with hk1 | hk1
      · rw [hk1] at hp1k1 hk12
        rcases hk2L with hk2 | hk2
        · exact hk12 hk2.symm
        · rw [hk2] at hp2k2
          -- C8: y1 - q1 - l1 - p1 - z2 - p2 - l2 - q2 - y1
          exact no_c8_of_no_pow2_cycle C.hno hyq1 hq1l1 hp1k1.symm hzp1.symm hzp2 hp2k2 hq2l2.symm hyq2.symm
            (by
              simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq, List.nodup_nil,
                not_false_eq_true, and_true]
              refine ⟨⟨hyq1.ne, (hneU l1 hl1_notU C.y1 (hU ▸ by simp)).symm, hp1y1.symm, hy1z2, hp2y1.symm,
                       (hneU l2 hl2_notU C.y1 (hU ▸ by simp)).symm, hyq2.ne⟩,
                      ⟨(hneU l1 hl1_notU q1 (hU ▸ by simp)).symm, hq1p1, hq1z2, hq1p2,
                       (hneU l2 hl2_notU q1 (hU ▸ by simp)).symm, hq12⟩,
                      ⟨hneU l1 hl1_notU p1 (hU ▸ by simp), hneU l1 hl1_notU C.z2 (hU ▸ by simp),
                       hneU l1 hl1_notU p2 (hU ▸ by simp), hl12, hneU l1 hl1_notU q2 (hU ▸ by simp)⟩,
                      ⟨hzp1.ne.symm, hp12, (hneU l2 hl2_notU p1 (hU ▸ by simp)).symm, hq2p1.symm⟩,
                      ⟨hzp2.ne, (hneU l2 hl2_notU C.z2 (hU ▸ by simp)).symm, hq2z2.symm⟩,
                      ⟨(hneU l2 hl2_notU p2 (hU ▸ by simp)).symm, hq2p2.symm⟩,
                      hneU l2 hl2_notU q2 (hU ▸ by simp)⟩)
      · rw [hk1] at hp1k1 hk12
        rcases hk2L with hk2 | hk2
        · rw [hk2] at hp2k2
          -- C8: y1 - q1 - l1 - p2 - z2 - p1 - l2 - q2 - y1
          exact no_c8_of_no_pow2_cycle C.hno hyq1 hq1l1 hp2k2.symm hzp2.symm hzp1 hp1k1 hq2l2.symm hyq2.symm
            (by
              simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq, List.nodup_nil,
                not_false_eq_true, and_true]
              refine ⟨⟨hyq1.ne, (hneU l1 hl1_notU C.y1 (hU ▸ by simp)).symm, hp2y1.symm, hy1z2, hp1y1.symm,
                       (hneU l2 hl2_notU C.y1 (hU ▸ by simp)).symm, hyq2.ne⟩,
                      ⟨(hneU l1 hl1_notU q1 (hU ▸ by simp)).symm, hq1p2, hq1z2, hq1p1,
                       (hneU l2 hl2_notU q1 (hU ▸ by simp)).symm, hq12⟩,
                      ⟨hneU l1 hl1_notU p2 (hU ▸ by simp), hneU l1 hl1_notU C.z2 (hU ▸ by simp),
                       hneU l1 hl1_notU p1 (hU ▸ by simp), hl12, hneU l1 hl1_notU q2 (hU ▸ by simp)⟩,
                      ⟨hzp2.ne.symm, hp12.symm, (hneU l2 hl2_notU p2 (hU ▸ by simp)).symm, hq2p2.symm⟩,
                      ⟨hzp1.ne, (hneU l2 hl2_notU C.z2 (hU ▸ by simp)).symm, hq2z2.symm⟩,
                      ⟨(hneU l2 hl2_notU p1 (hU ▸ by simp)).symm, hq2p1.symm⟩,
                      hneU l2 hl2_notU q2 (hU ▸ by simp)⟩)
        · exact hk12 hk2.symm
    · -- p1 !~ p2 -> both p1, p2 send >= 2 edges to L -> C4!
      have hp12_ge : 2 ≤ (G.neighborFinset p1 ∩ L).card := by
        have hsub : (G.neighborFinset p1 ∩ C.R).erase C.z2 ⊆ G.neighborFinset p1 ∩ L := by
          intro w hw; exact hp1_sub w (mem_of_mem_erase hw) (mem_erase.mp hw).1
            (fun h => hp_adj (h ▸ (mem_neighborFinset G p1 w).mp (mem_inter.mp (mem_of_mem_erase hw)).1))
        have := card_le_card hsub
        rw [card_erase_of_mem (mem_inter.mpr ⟨(mem_neighborFinset G p1 C.z2).mpr hzp1.symm, C.hz2R⟩), hp_deg p1 (by simp)] at this; exact this
      have hp22_ge : 2 ≤ (G.neighborFinset p2 ∩ L).card := by
        have hsub : (G.neighborFinset p2 ∩ C.R).erase C.z2 ⊆ G.neighborFinset p2 ∩ L := by
          intro w hw; exact hp2_sub w (mem_of_mem_erase hw) (mem_erase.mp hw).1
            (fun h => hp_adj (h ▸ (mem_neighborFinset G p2 w).mp (mem_inter.mp (mem_of_mem_erase hw)).1).symm)
        have := card_le_card hsub
        rw [card_erase_of_mem (mem_inter.mpr ⟨(mem_neighborFinset G p2 C.z2).mpr hzp2.symm, C.hz2R⟩), hp_deg p2 (by simp)] at this; exact this
      exact no_two_in_two G C.hno4 hp12 hL_card hp12_ge hp22_ge
  · -- q1 !~ q2 -> both q1, q2 send >= 2 edges to L -> C4!
    have hq12_ge : 2 ≤ (G.neighborFinset q1 ∩ L).card := by
      have hsub : (G.neighborFinset q1 ∩ C.R).erase C.y1 ⊆ G.neighborFinset q1 ∩ L := by
        intro w hw; exact hq1_sub w (mem_of_mem_erase hw) (mem_erase.mp hw).1
          (fun h => hq_adj (h ▸ (mem_neighborFinset G q1 w).mp (mem_inter.mp (mem_of_mem_erase hw)).1))
      have := card_le_card hsub
      rw [card_erase_of_mem (mem_inter.mpr ⟨(mem_neighborFinset G q1 C.y1).mpr hyq1.symm, C.hy1R⟩), hq_deg q1 (by simp)] at this; exact this
    have hq22_ge : 2 ≤ (G.neighborFinset q2 ∩ L).card := by
      have hsub : (G.neighborFinset q2 ∩ C.R).erase C.y1 ⊆ G.neighborFinset q2 ∩ L := by
        intro w hw; exact hq2_sub w (mem_of_mem_erase hw) (mem_erase.mp hw).1
          (fun h => hq_adj (h ▸ (mem_neighborFinset G q2 w).mp (mem_inter.mp (mem_of_mem_erase hw)).1).symm)
      have := card_le_card hsub
      rw [card_erase_of_mem (mem_inter.mpr ⟨(mem_neighborFinset G q2 C.y1).mpr hyq2.symm, C.hy1R⟩), hq_deg q2 (by simp)] at this; exact this
    exact no_two_in_two G C.hno4 hq12 hL_card hq12_ge hq22_ge

-- Pattern 3b: x1 = z1, u1 ≠ z1, y1 ∉ {z1, z2}
private lemma case2b_pattern3b {V : Type} {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (C : Case2bCtx G)
    (hx1z1 : C.x1 = C.z1) (hu1z1 : C.u1 ≠ C.z1)
    (hy1z1 : C.y1 ≠ C.z1) (hy1z2 : C.y1 ≠ C.z2) : False := by
  have hxz_ne : C.x ≠ C.z := by
    have h := C.hS_nodup; simp only [List.nodup_cons, List.mem_cons, not_or, ← ne_eq] at h; exact h.2.2.2.1.2.1
  have hx1z2 : C.x1 ≠ C.z2 := hx1z1 ▸ C.hz1z2
  have hz1_nadj_z2 : ¬ G.Adj C.z1 C.z2 := hx1z1 ▸ C.hxz1 C.z2 (Or.inr rfl) hx1z2
  have hy1_nadj_z1 : ¬ G.Adj C.y1 C.z1 := C.hyz1 C.z1 (Or.inl rfl) hy1z1
  have hy1_nadj_z2 : ¬ G.Adj C.y1 C.z2 := C.hyz1 C.z2 (Or.inr rfl) hy1z2
  have hdz1 : (G.neighborFinset C.z1 ∩ C.R).card = 1 :=
    C.deg_R_double C.hz1R (C.hS ▸ by simp) (C.hS ▸ by simp) hxz_ne (hx1z1 ▸ C.hxx1.symm) C.hzz1.symm
      fun t ht h => by
        rcases C.hS_to_R C.z1 C.hz1R t ht h with ⟨_, rfl⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
        exact Or.inl rfl; exact (hy1z1 h'.symm).elim; exact (hu1z1 h'.symm).elim; exact Or.inr rfl; exact Or.inr rfl
  obtain ⟨r, hrEq⟩ := Finset.card_eq_one.mp hdz1
  have hrm : r ∈ G.neighborFinset C.z1 ∩ C.R := hrEq ▸ mem_singleton_self r
  have hrR : r ∈ C.R := (mem_inter.mp hrm).2
  have hz1r : G.Adj C.z1 r := (mem_neighborFinset G C.z1 r).mp (mem_inter.mp hrm).1
  have hrz2 : r ≠ C.z2 := fun h => hz1_nadj_z2 (h ▸ hz1r)
  have hry1 : r ≠ C.y1 := fun h => hy1_nadj_z1 (h ▸ hz1r.symm)
  have hru1 : r ≠ C.u1 := fun h => C.huz1 C.z1 (Or.inl rfl) hu1z1 (h ▸ hz1r.symm)
  have hr_deg : (G.neighborFinset r ∩ C.R).card = 3 :=
    C.deg_R_int hrR (hx1z1 ▸ hz1r.ne.symm) hry1 hru1 hz1r.ne.symm hrz2
  -- Split on u1 = y1, u1 = z2, or u1 ∉ {x1, y1, z2}
  by_cases hu1y1 : C.u1 = C.y1
  · -- Subcase 3b-i: u1 = y1 -> deg_R(y1)=1 (q), q has 2 more nbrs s1,s2; deg_R(z2)=2 (p1,p2) -> |R|=9 -> r hits both p1,p2 -> C4!
    have huy_ne : C.y ≠ C.u := by
      have h := C.hS_nodup; simp only [List.nodup_cons, List.mem_cons, not_or, ← ne_eq] at h; exact h.2.2.2.2.1.2.1
    have hdy1 : (G.neighborFinset C.y1 ∩ C.R).card = 1 :=
      C.deg_R_double C.hy1R (C.hS ▸ by simp) (C.hS ▸ by simp) huy_ne C.hyy1.symm (hu1y1 ▸ C.huu1.symm)
        fun t ht h => by
          rcases C.hS_to_R C.y1 C.hy1R t ht h with ⟨h', _⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨h', _⟩ | ⟨h', _⟩
          exact (hy1z1 (h'.trans hx1z1)).elim; exact Or.inl rfl; exact Or.inr rfl
          exact (hy1z1 h').elim; exact (hy1z2 h').elim
    have hdz2 : (G.neighborFinset C.z2 ∩ C.R).card = 2 :=
      C.deg_R_single C.hz2R (C.hS ▸ by simp) C.hzz2.symm fun t ht h => by
        rcases C.hS_to_R C.z2 C.hz2R t ht h with ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
        exact (hx1z2 h'.symm).elim; exact (hy1z2 h'.symm).elim
        exact (hy1z2 (h'.trans hu1y1).symm).elim; rfl; rfl
    obtain ⟨q, hqEq⟩ := Finset.card_eq_one.mp hdy1
    obtain ⟨p1, p2, hp12, hNz2⟩ := Finset.card_eq_two.mp hdz2
    have hqm : q ∈ G.neighborFinset C.y1 ∩ C.R := hqEq ▸ mem_singleton_self q
    have hqR := (mem_inter.mp hqm).2
    have hyq : G.Adj C.y1 q := (mem_neighborFinset G C.y1 q).mp (mem_inter.mp hqm).1
    have hp1m : p1 ∈ G.neighborFinset C.z2 ∩ C.R := hNz2 ▸ mem_insert_self p1 {p2}
    have hp2m : p2 ∈ G.neighborFinset C.z2 ∩ C.R := hNz2 ▸ mem_insert_of_mem (mem_singleton_self p2)
    have hp1R := (mem_inter.mp hp1m).2; have hp2R := (mem_inter.mp hp2m).2
    have hzp1 : G.Adj C.z2 p1 := (mem_neighborFinset G C.z2 p1).mp (mem_inter.mp hp1m).1
    have hzp2 : G.Adj C.z2 p2 := (mem_neighborFinset G C.z2 p2).mp (mem_inter.mp hp2m).1
    have hqz1 : q ≠ C.z1 := fun h => hy1_nadj_z1 (h ▸ hyq)
    have hqz2 : q ≠ C.z2 := fun h => hy1_nadj_z2 (h ▸ hyq)
    have hqr : q ≠ r := fun h => C.hyz2 C.z1 (Or.inl rfl) r hrR (h ▸ hyq) hz1r.symm hry1 hz1r.ne.symm hy1z1
    have hqp1 : q ≠ p1 := fun h => C.hyz2 C.z2 (Or.inr rfl) p1 hp1R (h ▸ hyq) hzp1.symm (fun h' => hy1_nadj_z2 (h' ▸ hzp1.symm)) hzp1.ne.symm hy1z2
    have hqp2 : q ≠ p2 := fun h => C.hyz2 C.z2 (Or.inr rfl) p2 hp2R (h ▸ hyq) hzp2.symm (fun h' => hy1_nadj_z2 (h' ▸ hzp2.symm)) hzp2.ne.symm hy1z2
    have hrp1 : r ≠ p1 := fun h => Finset.disjoint_left.mp C.z_disj_R hrm (h ▸ hp1m)
    have hrp2 : r ≠ p2 := fun h => Finset.disjoint_left.mp C.z_disj_R hrm (h ▸ hp2m)
    have hp1z1 : p1 ≠ C.z1 := fun h => hz1_nadj_z2 (h ▸ hzp1.symm)
    have hp2z1 : p2 ≠ C.z1 := fun h => hz1_nadj_z2 (h ▸ hzp2.symm)
    have hp1y1 : p1 ≠ C.y1 := fun h => hy1_nadj_z2 (h ▸ hzp1.symm)
    have hp2y1 : p2 ≠ C.y1 := fun h => hy1_nadj_z2 (h ▸ hzp2.symm)
    have hq_deg : (G.neighborFinset q ∩ C.R).card = 3 :=
      C.deg_R_int hqR (hx1z1 ▸ hqz1) hyq.ne.symm (hu1y1 ▸ hyq.ne.symm) hqz1 hqz2
    have hq_er : ((G.neighborFinset q ∩ C.R).erase C.y1).card = 2 := by
      rw [card_erase_of_mem (mem_inter.mpr ⟨(mem_neighborFinset G q C.y1).mpr hyq.symm, C.hy1R⟩), hq_deg]
    obtain ⟨s1, s2, hs12, hNq⟩ := Finset.card_eq_two.mp hq_er
    have hs_mem : ∀ s ∈ ({s1, s2} : Finset V), s ∈ C.R ∧ G.Adj q s ∧ s ≠ C.y1 := fun s hs => by
      have hm := hNq ▸ hs; exact ⟨(mem_inter.mp (mem_of_mem_erase hm)).2,
        (mem_neighborFinset G q s).mp (mem_inter.mp (mem_of_mem_erase hm)).1, (mem_erase.mp hm).1⟩
    have hs_disj : ∀ s ∈ ({s1, s2} : Finset V), s ∉ ({C.y1, q, C.z1, r, C.z2, p1, p2} : Finset V) := by
      intro s hs hmem
      obtain ⟨hsR, hqs, hsy1⟩ := hs_mem s hs
      simp only [mem_insert, mem_singleton] at hmem
      rcases hmem with h | h | h | h | h | h | h
      · exact hsy1 h
      · rw [h] at hqs; exact hqs.ne rfl
      · rw [h] at hqs; exact C.hyz2 C.z1 (Or.inl rfl) q hqR hyq hqs hyq.ne.symm hqz1 hy1z1
      · rw [h] at hqs; exact C.hyz3 C.z1 (Or.inl rfl) q hqR r hrR hyq hqs hz1r.symm
          (by simp [hyq.ne, hry1.symm, hy1z1, hqr, hqz1, hz1r.ne.symm])
      · rw [h] at hqs; exact C.hyz2 C.z2 (Or.inr rfl) q hqR hyq hqs hyq.ne.symm hqz2 hy1z2
      · rw [h] at hqs; exact C.hyz3 C.z2 (Or.inr rfl) q hqR p1 hp1R hyq hqs hzp1.symm
          (by simp [hyq.ne, hp1y1.symm, hy1z2, hqp1, hqz2, hzp1.ne.symm])
      · rw [h] at hqs; exact C.hyz3 C.z2 (Or.inr rfl) q hqR p2 hp2R hyq hqs hzp2.symm
          (by simp [hyq.ne, hp2y1.symm, hy1z2, hqp2, hqz2, hzp2.ne.symm])
    obtain ⟨U9, hU9⟩ : ∃ s : Finset V, s = {C.y1, q, s1, s2, C.z1, r, C.z2, p1, p2} := ⟨_, rfl⟩
    have hU9_sub : U9 ⊆ C.R := by
      rw [hU9]; intro w hw; simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | h | h | rfl | rfl | rfl | rfl | rfl
      · exact C.hy1R
      · exact hqR
      · rw [h]; exact (hs_mem s1 (by simp)).1
      · rw [h]; exact (hs_mem s2 (by simp)).1
      · exact C.hz1R
      · exact hrR
      · exact C.hz2R
      · exact hp1R
      · exact hp2R
    have hU7_card : ({C.y1, q, C.z1, r, C.z2, p1, p2} : Finset V).card = 7 := by
      simp [hyq.ne, hy1z1, hry1.symm, hy1z2, hp1y1.symm, hp2y1.symm,
        hqz1, hqr, hqz2, hqp1, hqp2, hz1r.ne, C.hz1z2, hp1z1.symm, hp2z1.symm,
        hrz2, hrp1, hrp2, hzp1.ne, hzp2.ne, hp12]
    have hU9_card : U9.card = 9 := by
      have heq : U9 = insert s1 (insert s2 {C.y1, q, C.z1, r, C.z2, p1, p2}) := by
        rw [hU9]; ext w; simp only [mem_insert, mem_singleton]
        constructor <;> (rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp)
      rw [heq, card_insert_of_notMem (by simp [hs12, hs_disj s1 (by simp)]),
          card_insert_of_notMem (hs_disj s2 (by simp)), hU7_card]
    have := card_le_card hU9_sub; have := C.hR_card; omega
  · by_cases hu1z2 : C.u1 = C.z2
    · -- Subcase 3b-ii: u1 = z2 -> deg_R(z2)=1 (p), deg_R(y1)=2 (q1,q2) -> |L|<=2 -> q1~q2, r~p -> C8!
      have huz_ne : C.u ≠ C.z := by
        have h := C.hS_nodup; simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq] at h; exact h.2.2.2.2.2.1.symm
      have hdz2 : (G.neighborFinset C.z2 ∩ C.R).card = 1 :=
        C.deg_R_double C.hz2R (C.hS ▸ by simp) (C.hS ▸ by simp) huz_ne (hu1z2 ▸ C.huu1.symm) C.hzz2.symm
          fun t ht h => by
            rcases C.hS_to_R C.z2 C.hz2R t ht h with ⟨h', _⟩ | ⟨h', _⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
            exact (hx1z2 h'.symm).elim; exact (hy1z2 h'.symm).elim; exact Or.inl rfl; exact Or.inr rfl; exact Or.inr rfl
      have hdy1 : (G.neighborFinset C.y1 ∩ C.R).card = 2 :=
        C.deg_R_single C.hy1R (C.hS ▸ by simp) C.hyy1.symm fun t ht h => by
          rcases C.hS_to_R C.y1 C.hy1R t ht h with ⟨h', _⟩ | ⟨_, rfl⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩
          exact (hy1z1 (h'.trans hx1z1)).elim; rfl; exact (hy1z2 (h'.trans hu1z2)).elim
          exact (hy1z1 h').elim; exact (hy1z2 h').elim
      obtain ⟨p, hpEq⟩ := Finset.card_eq_one.mp hdz2
      obtain ⟨q1, q2, hq12, hNy1⟩ := Finset.card_eq_two.mp hdy1
      have hpm : p ∈ G.neighborFinset C.z2 ∩ C.R := hpEq ▸ mem_singleton_self p
      have hpR := (mem_inter.mp hpm).2
      have hzp : G.Adj C.z2 p := (mem_neighborFinset G C.z2 p).mp (mem_inter.mp hpm).1
      have hq1m : q1 ∈ G.neighborFinset C.y1 ∩ C.R := hNy1 ▸ mem_insert_self q1 {q2}
      have hq2m : q2 ∈ G.neighborFinset C.y1 ∩ C.R := hNy1 ▸ mem_insert_of_mem (mem_singleton_self q2)
      have hq1R := (mem_inter.mp hq1m).2; have hq2R := (mem_inter.mp hq2m).2
      have hyq1 : G.Adj C.y1 q1 := (mem_neighborFinset G C.y1 q1).mp (mem_inter.mp hq1m).1
      have hyq2 : G.Adj C.y1 q2 := (mem_neighborFinset G C.y1 q2).mp (mem_inter.mp hq2m).1
      have hpz1 : p ≠ C.z1 := fun h => hz1_nadj_z2 (h ▸ hzp.symm)
      have hpy1 : p ≠ C.y1 := fun h => hy1_nadj_z2 (h ▸ hzp.symm)
      have hrp : r ≠ p := fun h => Finset.disjoint_left.mp C.z_disj_R hrm (h ▸ hpm)
      have hq1z1 : q1 ≠ C.z1 := fun h => hy1_nadj_z1 (h ▸ hyq1)
      have hq2z1 : q2 ≠ C.z1 := fun h => hy1_nadj_z1 (h ▸ hyq2)
      have hq1z2 : q1 ≠ C.z2 := fun h => hy1_nadj_z2 (h ▸ hyq1)
      have hq2z2 : q2 ≠ C.z2 := fun h => hy1_nadj_z2 (h ▸ hyq2)
      have hq1r : q1 ≠ r := fun h => C.hyz2 C.z1 (Or.inl rfl) r hrR (h ▸ hyq1) hz1r.symm hry1 hz1r.ne.symm hy1z1
      have hq2r : q2 ≠ r := fun h => C.hyz2 C.z1 (Or.inl rfl) r hrR (h ▸ hyq2) hz1r.symm hry1 hz1r.ne.symm hy1z1
      have hq1p : q1 ≠ p := fun h => C.hyz2 C.z2 (Or.inr rfl) p hpR (h ▸ hyq1) hzp.symm hpy1 hzp.ne.symm hy1z2
      have hq2p : q2 ≠ p := fun h => C.hyz2 C.z2 (Or.inr rfl) p hpR (h ▸ hyq2) hzp.symm hpy1 hzp.ne.symm hy1z2
      obtain ⟨U, hU⟩ : ∃ s : Finset V, s = {C.y1, q1, q2, C.z1, r, C.z2, p} := ⟨_, rfl⟩
      have hU_sub : U ⊆ C.R := by
        rw [hU]; intro w hw; simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        exact C.hy1R; exact hq1R; exact hq2R; exact C.hz1R; exact hrR; exact C.hz2R; exact hpR
      have hU_card : U.card = 7 := by
        rw [hU]; simp [hyq1.ne, hyq2.ne, hy1z1, hry1.symm, hy1z2, hpy1.symm,
          hq12, hq1z1, hq1r, hq1z2, hq1p, hq2z1, hq2r, hq2z2, hq2p, hz1r.ne, C.hz1z2, hpz1.symm, hrz2, hrp, hzp.ne]
      obtain ⟨L, hL⟩ : ∃ s, s = C.R \ U := ⟨_, rfl⟩
      have hL_card : L.card ≤ 2 := by
        rw [hL, card_sdiff, inter_eq_left.mpr hU_sub, hU_card]; have := C.hR_card; omega
      have hq1_deg : (G.neighborFinset q1 ∩ C.R).card = 3 :=
        C.deg_R_int hq1R (hx1z1 ▸ hq1z1) hyq1.ne.symm (hu1z2 ▸ hq1z2) hq1z1 hq1z2
      have hq2_deg : (G.neighborFinset q2 ∩ C.R).card = 3 :=
        C.deg_R_int hq2R (hx1z1 ▸ hq2z1) hyq2.ne.symm (hu1z2 ▸ hq2z2) hq2z1 hq2z2
      have hp_deg : (G.neighborFinset p ∩ C.R).card = 3 :=
        C.deg_R_int hpR (hx1z1 ▸ hpz1) hpy1 (hu1z2 ▸ hzp.ne.symm) hpz1 hzp.ne.symm
      -- No edges between {q1,q2} and {z1,r,z2,p}
      have hqr_nadj : ∀ q ∈ ({q1, q2} : Finset V), ¬ G.Adj q r := fun q hq hqr' => by
        have hqm : q ∈ G.neighborFinset C.y1 ∩ C.R := hNy1 ▸ hq
        have hyq := (mem_neighborFinset G C.y1 q).mp (mem_inter.mp hqm).1
        have hqz1 : q ≠ C.z1 := fun h => hy1_nadj_z1 (h ▸ hyq)
        exact C.hyz3 C.z1 (Or.inl rfl) q (mem_inter.mp hqm).2 r hrR hyq hqr' hz1r.symm
          (by simp [hyq.ne, hry1.symm, hy1z1, hqr'.ne, hqz1, hz1r.ne.symm])
      have hqp_nadj : ∀ q ∈ ({q1, q2} : Finset V), ¬ G.Adj q p := fun q hq hqp' => by
        have hqm : q ∈ G.neighborFinset C.y1 ∩ C.R := hNy1 ▸ hq
        have hyq := (mem_neighborFinset G C.y1 q).mp (mem_inter.mp hqm).1
        have hqz2 : q ≠ C.z2 := fun h => hy1_nadj_z2 (h ▸ hyq)
        exact C.hyz3 C.z2 (Or.inr rfl) q (mem_inter.mp hqm).2 p hpR hyq hqp' hzp.symm
          (by simp [hyq.ne, hpy1.symm, hy1z2, hqp'.ne, hqz2, hzp.ne.symm])
      have hq1_sub : ∀ w, w ∈ G.neighborFinset q1 ∩ C.R → w ≠ C.y1 → w ≠ q2 → w ∈ G.neighborFinset q1 ∩ L := by
        intro w hw hwy hwq2
        have hqw := (mem_neighborFinset G q1 w).mp (mem_inter.mp hw).1
        have hwR := (mem_inter.mp hw).2
        have hw_notU : w ∉ U := by
          rw [hU]; intro hmem; simp only [mem_insert, mem_singleton] at hmem
          rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact hwy rfl
          · exact hqw.ne rfl
          · exact hwq2 rfl
          · exact C.hyz2 C.z1 (Or.inl rfl) q1 hq1R hyq1 hqw hyq1.ne.symm hq1z1 hy1z1
          · exact hqr_nadj q1 (by simp) hqw
          · exact C.hyz2 C.z2 (Or.inr rfl) q1 hq1R hyq1 hqw hyq1.ne.symm hq1z2 hy1z2
          · exact hqp_nadj q1 (by simp) hqw
        exact mem_inter.mpr ⟨(mem_inter.mp hw).1, hL ▸ mem_sdiff.mpr ⟨hwR, hw_notU⟩⟩
      have hq2_sub : ∀ w, w ∈ G.neighborFinset q2 ∩ C.R → w ≠ C.y1 → w ≠ q1 → w ∈ G.neighborFinset q2 ∩ L := by
        intro w hw hwy hwq1
        have hqw := (mem_neighborFinset G q2 w).mp (mem_inter.mp hw).1
        have hwR := (mem_inter.mp hw).2
        have hw_notU : w ∉ U := by
          rw [hU]; intro hmem; simp only [mem_insert, mem_singleton] at hmem
          rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact hwy rfl
          · exact hwq1 rfl
          · exact hqw.ne rfl
          · exact C.hyz2 C.z1 (Or.inl rfl) q2 hq2R hyq2 hqw hyq2.ne.symm hq2z1 hy1z1
          · exact hqr_nadj q2 (by simp) hqw
          · exact C.hyz2 C.z2 (Or.inr rfl) q2 hq2R hyq2 hqw hyq2.ne.symm hq2z2 hy1z2
          · exact hqp_nadj q2 (by simp) hqw
        exact mem_inter.mpr ⟨(mem_inter.mp hw).1, hL ▸ mem_sdiff.mpr ⟨hwR, hw_notU⟩⟩
      have hr_sub : ∀ w, w ∈ G.neighborFinset r ∩ C.R → w ≠ C.z1 → w ≠ p → w ∈ G.neighborFinset r ∩ L := by
        intro w hw hwz hwp
        have hrw := (mem_neighborFinset G r w).mp (mem_inter.mp hw).1
        have hwR := (mem_inter.mp hw).2
        have hw_notU : w ∉ U := by
          rw [hU]; intro hmem; simp only [mem_insert, mem_singleton] at hmem
          rcases hmem with rfl | h | h | rfl | rfl | rfl | rfl
          · exact C.hyz2 C.z1 (Or.inl rfl) r hrR hrw.symm hz1r.symm hry1 hz1r.ne.symm hy1z1
          · rw [h] at hrw; exact hqr_nadj q1 (by simp) hrw.symm
          · rw [h] at hrw; exact hqr_nadj q2 (by simp) hrw.symm
          · exact hwz rfl
          · exact hrw.ne rfl
          · exact C.hno4 C.z C.z1 r C.z2 C.hzz1 hz1r hrw C.hzz2.symm
              (fun h => C.notS hrR (h ▸ C.hS ▸ by simp)) C.hz1z2
          · exact hwp rfl
        exact mem_inter.mpr ⟨(mem_inter.mp hw).1, hL ▸ mem_sdiff.mpr ⟨hwR, hw_notU⟩⟩
      have hp_sub : ∀ w, w ∈ G.neighborFinset p ∩ C.R → w ≠ C.z2 → w ≠ r → w ∈ G.neighborFinset p ∩ L := by
        intro w hw hwz hwr
        have hpw := (mem_neighborFinset G p w).mp (mem_inter.mp hw).1
        have hwR := (mem_inter.mp hw).2
        have hw_notU : w ∉ U := by
          rw [hU]; intro hmem; simp only [mem_insert, mem_singleton] at hmem
          rcases hmem with rfl | h | h | rfl | rfl | rfl | rfl
          · exact C.hyz2 C.z2 (Or.inr rfl) p hpR hpw.symm hzp.symm hpy1 hzp.ne.symm hy1z2
          · rw [h] at hpw; exact hqp_nadj q1 (by simp) hpw.symm
          · rw [h] at hpw; exact hqp_nadj q2 (by simp) hpw.symm
          · exact C.hno4 C.z C.z1 p C.z2 C.hzz1 hpw.symm hzp.symm C.hzz2.symm
              (fun h => C.notS hpR (h ▸ C.hS ▸ by simp)) C.hz1z2
          · exact hwr rfl
          · exact hwz rfl
          · exact hpw.ne rfl
        exact mem_inter.mpr ⟨(mem_inter.mp hw).1, hL ▸ mem_sdiff.mpr ⟨hwR, hw_notU⟩⟩
      by_cases hq_adj : G.Adj q1 q2
      · by_cases hrp_adj : G.Adj r p
        · -- Both q1~q2 and r~p: L = {l1, l2} with q1~l1, q2~l2; r has a nbr l in L -> C8 u-u1-p-r-l-q_i-y1-y-u!
          have hq1L : 1 ≤ (G.neighborFinset q1 ∩ L).card := by
            have hsub : ((G.neighborFinset q1 ∩ C.R).erase C.y1).erase q2 ⊆ G.neighborFinset q1 ∩ L := by
              intro w hw; exact hq1_sub w (mem_of_mem_erase (mem_of_mem_erase hw)) (mem_erase.mp (mem_of_mem_erase hw)).1 (mem_erase.mp hw).1
            have h1 : (((G.neighborFinset q1 ∩ C.R).erase C.y1).erase q2).card = 1 := by
              rw [card_erase_of_mem (mem_erase.mpr ⟨hyq2.ne.symm, mem_inter.mpr ⟨(mem_neighborFinset G q1 q2).mpr hq_adj, hq2R⟩⟩),
                  card_erase_of_mem (mem_inter.mpr ⟨(mem_neighborFinset G q1 C.y1).mpr hyq1.symm, C.hy1R⟩), hq1_deg]
            have := card_le_card hsub; omega
          have hq2L : 1 ≤ (G.neighborFinset q2 ∩ L).card := by
            have hsub : ((G.neighborFinset q2 ∩ C.R).erase C.y1).erase q1 ⊆ G.neighborFinset q2 ∩ L := by
              intro w hw; exact hq2_sub w (mem_of_mem_erase (mem_of_mem_erase hw)) (mem_erase.mp (mem_of_mem_erase hw)).1 (mem_erase.mp hw).1
            have h1 : (((G.neighborFinset q2 ∩ C.R).erase C.y1).erase q1).card = 1 := by
              rw [card_erase_of_mem (mem_erase.mpr ⟨hyq1.ne.symm, mem_inter.mpr ⟨(mem_neighborFinset G q2 q1).mpr hq_adj.symm, hq1R⟩⟩),
                  card_erase_of_mem (mem_inter.mpr ⟨(mem_neighborFinset G q2 C.y1).mpr hyq2.symm, C.hy1R⟩), hq2_deg]
            have := card_le_card hsub; omega
          have hrL : 1 ≤ (G.neighborFinset r ∩ L).card := by
            have hsub : ((G.neighborFinset r ∩ C.R).erase C.z1).erase p ⊆ G.neighborFinset r ∩ L := by
              intro w hw; exact hr_sub w (mem_of_mem_erase (mem_of_mem_erase hw)) (mem_erase.mp (mem_of_mem_erase hw)).1 (mem_erase.mp hw).1
            have h1 : (((G.neighborFinset r ∩ C.R).erase C.z1).erase p).card = 1 := by
              rw [card_erase_of_mem (mem_erase.mpr ⟨hpz1, mem_inter.mpr ⟨(mem_neighborFinset G r p).mpr hrp_adj, hpR⟩⟩),
                  card_erase_of_mem (mem_inter.mpr ⟨(mem_neighborFinset G r C.z1).mpr hz1r.symm, C.hz1R⟩), hr_deg]
            have := card_le_card hsub; omega
          obtain ⟨l1, hl1m⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset q1 ∩ L).card)
          obtain ⟨l2, hl2m⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset q2 ∩ L).card)
          obtain ⟨lr, hlrm⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset r ∩ L).card)
          have hq1l1 : G.Adj q1 l1 := (mem_neighborFinset G q1 l1).mp (mem_inter.mp hl1m).1
          have hq2l2 : G.Adj q2 l2 := (mem_neighborFinset G q2 l2).mp (mem_inter.mp hl2m).1
          have hrlr : G.Adj r lr := (mem_neighborFinset G r lr).mp (mem_inter.mp hlrm).1
          have hl1L := (mem_inter.mp hl1m).2; have hl2L := (mem_inter.mp hl2m).2; have hlrL := (mem_inter.mp hlrm).2
          have hl12 : l1 ≠ l2 := fun h => C.hno4 C.y1 q1 l1 q2 hyq1 hq1l1 (h ▸ hq2l2.symm) hyq2.symm
            (fun h' => (mem_sdiff.mp (hL ▸ hl1L)).2 (hU ▸ by simp [h'])) hq12
          have hLeq : L = {l1, l2} :=
            (Finset.eq_of_subset_of_card_le (by intro w hw; simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl; exact hl1L; exact hl2L)
              (by rw [card_insert_of_notMem (by simp [hl12]), card_singleton]; exact hL_card)).symm
          have hlr_notU : lr ∉ U := (mem_sdiff.mp (hL ▸ hlrL)).2
          have hlrR : lr ∈ C.R := (mem_sdiff.mp (hL ▸ hlrL)).1
          have hneS : ∀ w ∈ C.R, ∀ s ∈ C.S, w ≠ s := fun w hw s hs h => C.notS hw (h ▸ hs)
          have hneU : ∀ w ∈ U, lr ≠ w := fun w hw h => hlr_notU (h ▸ hw)
          have huS : C.u ∈ C.S := C.hS ▸ by simp
          have hyS : C.y ∈ C.S := C.hS ▸ by simp
          have huy_ne : C.u ≠ C.y := by
            have h := C.hS_nodup; simp only [List.nodup_cons, List.mem_cons, not_or, ← ne_eq] at h; exact h.2.2.2.2.1.2.1.symm
          rw [hLeq] at hlrL; simp only [mem_insert, mem_singleton] at hlrL
          rcases hlrL with hlr | hlr
          · rw [← hlr] at hq1l1
            -- C8: u - z2 - p - r - l1 - q1 - y1 - y - u
            exact no_c8_of_no_pow2_cycle C.hno (hu1z2 ▸ C.huu1) hzp hrp_adj.symm hrlr hq1l1.symm hyq1.symm C.hyy1.symm C.huy.symm
              (by
                simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq, List.nodup_nil,
                  not_false_eq_true, and_true]
                refine ⟨⟨(hneS C.z2 C.hz2R C.u huS).symm, (hneS p hpR C.u huS).symm, (hneS r hrR C.u huS).symm,
                         (hneS lr hlrR C.u huS).symm, (hneS q1 hq1R C.u huS).symm, (hneS C.y1 C.hy1R C.u huS).symm, huy_ne⟩,
                        ⟨hzp.ne, hrz2.symm, (hneU C.z2 (hU ▸ by simp)).symm, hq1z2.symm, hy1z2.symm, hneS C.z2 C.hz2R C.y hyS⟩,
                        ⟨hrp.symm, (hneU p (hU ▸ by simp)).symm, hq1p.symm, hpy1, hneS p hpR C.y hyS⟩,
                        ⟨(hneU r (hU ▸ by simp)).symm, hq1r.symm, hry1, hneS r hrR C.y hyS⟩,
                        ⟨hneU q1 (hU ▸ by simp), hneU C.y1 (hU ▸ by simp), hneS lr hlrR C.y hyS⟩,
                        ⟨hyq1.ne.symm, hneS q1 hq1R C.y hyS⟩, hneS C.y1 C.hy1R C.y hyS⟩)
          · rw [← hlr] at hq2l2
            -- C8: u - z2 - p - r - l2 - q2 - y1 - y - u
            exact no_c8_of_no_pow2_cycle C.hno (hu1z2 ▸ C.huu1) hzp hrp_adj.symm hrlr hq2l2.symm hyq2.symm C.hyy1.symm C.huy.symm
              (by
                simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq, List.nodup_nil,
                  not_false_eq_true, and_true]
                refine ⟨⟨(hneS C.z2 C.hz2R C.u huS).symm, (hneS p hpR C.u huS).symm, (hneS r hrR C.u huS).symm,
                         (hneS lr hlrR C.u huS).symm, (hneS q2 hq2R C.u huS).symm, (hneS C.y1 C.hy1R C.u huS).symm, huy_ne⟩,
                        ⟨hzp.ne, hrz2.symm, (hneU C.z2 (hU ▸ by simp)).symm, hq2z2.symm, hy1z2.symm, hneS C.z2 C.hz2R C.y hyS⟩,
                        ⟨hrp.symm, (hneU p (hU ▸ by simp)).symm, hq2p.symm, hpy1, hneS p hpR C.y hyS⟩,
                        ⟨(hneU r (hU ▸ by simp)).symm, hq2r.symm, hry1, hneS r hrR C.y hyS⟩,
                        ⟨hneU q2 (hU ▸ by simp), hneU C.y1 (hU ▸ by simp), hneS lr hlrR C.y hyS⟩,
                        ⟨hyq2.ne.symm, hneS q2 hq2R C.y hyS⟩, hneS C.y1 C.hy1R C.y hyS⟩)
        · -- r !~ p -> both r, p send >= 2 edges to L -> C4!
          have hr2 : 2 ≤ (G.neighborFinset r ∩ L).card := by
            have hsub : (G.neighborFinset r ∩ C.R).erase C.z1 ⊆ G.neighborFinset r ∩ L := by
              intro w hw; exact hr_sub w (mem_of_mem_erase hw) (mem_erase.mp hw).1
                (fun h => hrp_adj (h ▸ (mem_neighborFinset G r w).mp (mem_inter.mp (mem_of_mem_erase hw)).1))
            have := card_le_card hsub
            rw [card_erase_of_mem (mem_inter.mpr ⟨(mem_neighborFinset G r C.z1).mpr hz1r.symm, C.hz1R⟩), hr_deg] at this; exact this
          have hp2 : 2 ≤ (G.neighborFinset p ∩ L).card := by
            have hsub : (G.neighborFinset p ∩ C.R).erase C.z2 ⊆ G.neighborFinset p ∩ L := by
              intro w hw; exact hp_sub w (mem_of_mem_erase hw) (mem_erase.mp hw).1
                (fun h => hrp_adj (h ▸ (mem_neighborFinset G p w).mp (mem_inter.mp (mem_of_mem_erase hw)).1).symm)
            have := card_le_card hsub
            rw [card_erase_of_mem (mem_inter.mpr ⟨(mem_neighborFinset G p C.z2).mpr hzp.symm, C.hz2R⟩), hp_deg] at this; exact this
          exact no_two_in_two G C.hno4 hrp hL_card hr2 hp2
      · -- q1 !~ q2 -> both q1, q2 send >= 2 edges to L -> C4!
        have hq12_ge : 2 ≤ (G.neighborFinset q1 ∩ L).card := by
          have hsub : (G.neighborFinset q1 ∩ C.R).erase C.y1 ⊆ G.neighborFinset q1 ∩ L := by
            intro w hw; exact hq1_sub w (mem_of_mem_erase hw) (mem_erase.mp hw).1
              (fun h => hq_adj (h ▸ (mem_neighborFinset G q1 w).mp (mem_inter.mp (mem_of_mem_erase hw)).1))
          have := card_le_card hsub
          rw [card_erase_of_mem (mem_inter.mpr ⟨(mem_neighborFinset G q1 C.y1).mpr hyq1.symm, C.hy1R⟩), hq1_deg] at this; exact this
        have hq22_ge : 2 ≤ (G.neighborFinset q2 ∩ L).card := by
          have hsub : (G.neighborFinset q2 ∩ C.R).erase C.y1 ⊆ G.neighborFinset q2 ∩ L := by
            intro w hw; exact hq2_sub w (mem_of_mem_erase hw) (mem_erase.mp hw).1
              (fun h => hq_adj (h ▸ (mem_neighborFinset G q2 w).mp (mem_inter.mp (mem_of_mem_erase hw)).1).symm)
          have := card_le_card hsub
          rw [card_erase_of_mem (mem_inter.mpr ⟨(mem_neighborFinset G q2 C.y1).mpr hyq2.symm, C.hy1R⟩), hq2_deg] at this; exact this
        exact no_two_in_two G C.hno4 hq12 hL_card hq12_ge hq22_ge
    · -- Subcase 3b-iii: u1 ∉ {x1=z1, y1, z2} -> |M|+|Z2|+|X1|+|{u1}| = 3+3+2+1 = 9 -> u1 has 0 legal nbrs in R!
      have hdy1 : (G.neighborFinset C.y1 ∩ C.R).card = 2 :=
        C.deg_R_single C.hy1R (C.hS ▸ by simp) C.hyy1.symm fun t ht h => by
          rcases C.hS_to_R C.y1 C.hy1R t ht h with ⟨h', _⟩ | ⟨_, rfl⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩
          exact (hy1z1 (h'.trans hx1z1)).elim; rfl; exact (hu1y1 h'.symm).elim; exact (hy1z1 h').elim; exact (hy1z2 h').elim
      have hdz2 : (G.neighborFinset C.z2 ∩ C.R).card = 2 :=
        C.deg_R_single C.hz2R (C.hS ▸ by simp) C.hzz2.symm fun t ht h => by
          rcases C.hS_to_R C.z2 C.hz2R t ht h with ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
          exact (hx1z2 h'.symm).elim; exact (hy1z2 h'.symm).elim; exact (hu1z2 h'.symm).elim; rfl; rfl
      have hdu1 : (G.neighborFinset C.u1 ∩ C.R).card = 2 :=
        C.deg_R_single C.hu1R (C.hS ▸ by simp) C.huu1.symm fun t ht h => by
          rcases C.hS_to_R C.u1 C.hu1R t ht h with ⟨h', _⟩ | ⟨h', _⟩ | ⟨_, rfl⟩ | ⟨h', _⟩ | ⟨h', _⟩
          exact (hu1z1 (h'.trans hx1z1)).elim; exact (hu1y1 h').elim; rfl; exact (hu1z1 h').elim; exact (hu1z2 h').elim
      obtain ⟨q1, q2, hq12, hNy1⟩ := Finset.card_eq_two.mp hdy1
      obtain ⟨p1, p2, hp12, hNz2⟩ := Finset.card_eq_two.mp hdz2
      have hq1m : q1 ∈ G.neighborFinset C.y1 ∩ C.R := hNy1 ▸ mem_insert_self q1 {q2}
      have hq2m : q2 ∈ G.neighborFinset C.y1 ∩ C.R := hNy1 ▸ mem_insert_of_mem (mem_singleton_self q2)
      have hp1m : p1 ∈ G.neighborFinset C.z2 ∩ C.R := hNz2 ▸ mem_insert_self p1 {p2}
      have hp2m : p2 ∈ G.neighborFinset C.z2 ∩ C.R := hNz2 ▸ mem_insert_of_mem (mem_singleton_self p2)
      have hyq1 := (mem_neighborFinset G C.y1 q1).mp (mem_inter.mp hq1m).1
      have hyq2 := (mem_neighborFinset G C.y1 q2).mp (mem_inter.mp hq2m).1
      have hzp1 := (mem_neighborFinset G C.z2 p1).mp (mem_inter.mp hp1m).1
      have hzp2 := (mem_neighborFinset G C.z2 p2).mp (mem_inter.mp hp2m).1
      have hq1R := (mem_inter.mp hq1m).2; have hq2R := (mem_inter.mp hq2m).2
      have hp1R := (mem_inter.mp hp1m).2; have hp2R := (mem_inter.mp hp2m).2
      have hq1z1 : q1 ≠ C.z1 := fun h => hy1_nadj_z1 (h ▸ hyq1)
      have hq2z1 : q2 ≠ C.z1 := fun h => hy1_nadj_z1 (h ▸ hyq2)
      have hq1z2 : q1 ≠ C.z2 := fun h => hy1_nadj_z2 (h ▸ hyq1)
      have hq2z2 : q2 ≠ C.z2 := fun h => hy1_nadj_z2 (h ▸ hyq2)
      have hp1z1 : p1 ≠ C.z1 := fun h => hz1_nadj_z2 (h ▸ hzp1.symm)
      have hp2z1 : p2 ≠ C.z1 := fun h => hz1_nadj_z2 (h ▸ hzp2.symm)
      have hp1y1 : p1 ≠ C.y1 := fun h => hy1_nadj_z2 (h ▸ hzp1.symm)
      have hp2y1 : p2 ≠ C.y1 := fun h => hy1_nadj_z2 (h ▸ hzp2.symm)
      have hrp1 : r ≠ p1 := fun h => Finset.disjoint_left.mp C.z_disj_R hrm (h ▸ hp1m)
      have hrp2 : r ≠ p2 := fun h => Finset.disjoint_left.mp C.z_disj_R hrm (h ▸ hp2m)
      have hq1r : q1 ≠ r := fun h => C.hyz2 C.z1 (Or.inl rfl) r hrR (h ▸ hyq1) hz1r.symm hry1 hz1r.ne.symm hy1z1
      have hq2r : q2 ≠ r := fun h => C.hyz2 C.z1 (Or.inl rfl) r hrR (h ▸ hyq2) hz1r.symm hry1 hz1r.ne.symm hy1z1
      have hq1p1 : q1 ≠ p1 := fun h => C.hyz2 C.z2 (Or.inr rfl) p1 hp1R (h ▸ hyq1) hzp1.symm hp1y1 hzp1.ne.symm hy1z2
      have hq1p2 : q1 ≠ p2 := fun h => C.hyz2 C.z2 (Or.inr rfl) p2 hp2R (h ▸ hyq1) hzp2.symm hp2y1 hzp2.ne.symm hy1z2
      have hq2p1 : q2 ≠ p1 := fun h => C.hyz2 C.z2 (Or.inr rfl) p1 hp1R (h ▸ hyq2) hzp1.symm hp1y1 hzp1.ne.symm hy1z2
      have hq2p2 : q2 ≠ p2 := fun h => C.hyz2 C.z2 (Or.inr rfl) p2 hp2R (h ▸ hyq2) hzp2.symm hp2y1 hzp2.ne.symm hy1z2
      have hu1q1 : C.u1 ≠ q1 := fun h => C.huy1 hu1y1 (h ▸ hyq1.symm)
      have hu1q2 : C.u1 ≠ q2 := fun h => C.huy1 hu1y1 (h ▸ hyq2.symm)
      have hu1p1 : C.u1 ≠ p1 := fun h => C.huz1 C.z2 (Or.inr rfl) hu1z2 (h ▸ hzp1.symm)
      have hu1p2 : C.u1 ≠ p2 := fun h => C.huz1 C.z2 (Or.inr rfl) hu1z2 (h ▸ hzp2.symm)
      obtain ⟨U9, hU9⟩ : ∃ s : Finset V, s = {C.u1, C.y1, q1, q2, C.z1, r, C.z2, p1, p2} := ⟨_, rfl⟩
      have hU9_sub : U9 ⊆ C.R := by
        rw [hU9]; intro w hw; simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        exact C.hu1R; exact C.hy1R; exact hq1R; exact hq2R; exact C.hz1R; exact hrR; exact C.hz2R; exact hp1R; exact hp2R
      have hU9_card : U9.card = 9 := by
        rw [hU9]; simp [hu1y1, hu1q1, hu1q2, hu1z1, hru1.symm, hu1z2, hu1p1, hu1p2,
          hyq1.ne, hyq2.ne, hy1z1, hry1.symm, hy1z2, hp1y1.symm, hp2y1.symm,
          hq12, hq1z1, hq1r, hq1z2, hq1p1, hq1p2, hq2z1, hq2r, hq2z2, hq2p1, hq2p2,
          hz1r.ne, C.hz1z2, hp1z1.symm, hp2z1.symm, hrz2, hrp1, hrp2, hzp1.ne, hzp2.ne, hp12]
      have := card_le_card hU9_sub; have := C.hR_card; omega

private lemma case2b_pattern4_u1_ne {V : Type} {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (C : Case2bCtx G) (hx1z1 : C.x1 = C.z1) (hy1z2 : C.y1 = C.z2) :
    C.u1 ≠ C.x1 ∧ C.u1 ≠ C.y1 := by
  obtain ⟨S', hS'⟩ : ∃ s : Finset V, s = C.S ∪ {C.x1, C.y1} := ⟨_, rfl⟩
  have hS'_card : S'.card = 9 := by
    have hd : Disjoint C.S ({C.x1, C.y1} : Finset V) := by
      rw [Finset.disjoint_right]; intro w hw; simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl; exact C.notS C.hx1R; exact C.notS C.hy1R
    rw [hS', card_union_of_disjoint hd, C.hS_card, card_insert_of_notMem (by simp [C.hx1y1]), card_singleton]
  have hex_out : ∃ w : V, w ∉ (S' : Set V) := by
    have hlt : S'.card < (Finset.univ : Finset V).card := by rw [card_univ, hS'_card]; have := C.hcard10; omega
    obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨w, by simpa using hw⟩
  -- u1 ≠ x1 (else y1 is a cut-vertex of S')
  have hu1x1 : C.u1 ≠ C.x1 := by
    intro h
    have hxuz_card : ({C.x, C.u, C.z} : Finset V).card = 3 := by
      have hn := C.hS_nodup; simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq, List.nodup_nil, not_false_eq_true, and_true] at hn
      simp [hn.2.2.2.1.2.2, hn.2.2.2.1.2.1, hn.2.2.2.2.2.symm]
    have hx1_sub_S : G.neighborFinset C.x1 ⊆ C.S := by
      have h3 : ({C.x, C.u, C.z} : Finset V) ⊆ G.neighborFinset C.x1 := by
        intro w hw; simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl | rfl
        exact (mem_neighborFinset G C.x1 C.x).mpr C.hxx1.symm
        exact (mem_neighborFinset G C.x1 C.u).mpr (h ▸ C.huu1.symm)
        exact (mem_neighborFinset G C.x1 C.z).mpr (hx1z1 ▸ C.hzz1.symm)
      have heq : G.neighborFinset C.x1 = {C.x, C.u, C.z} :=
        (Finset.eq_of_subset_of_card_le h3 (by rw [card_neighborFinset_eq_degree, C.hdeg C.x1, hxuz_card])).symm
      rw [heq]; intro w hw; rw [C.hS]; simp only [mem_insert, mem_singleton] at hw ⊢
      rcases hw with rfl | rfl | rfl <;> simp
    have hcut := C.h2conn C.y1 (S' : Set V) (by rw [hS']; simp)
      ⟨C.a, by rw [hS', C.hS]; simp, fun h' => C.notS C.hy1R (h' ▸ C.hS ▸ by simp)⟩ hex_out
    obtain ⟨w, hwS', hwy1, w', hw'not, hww'⟩ := hcut
    have hw'_notS : w' ∉ C.S := fun hs => hw'not (by rw [hS']; exact Finset.mem_coe.mpr (mem_union_left _ hs))
    have hw'R : w' ∈ C.R := C.hR ▸ mem_sdiff.mpr ⟨mem_univ w', hw'_notS⟩
    have hw'_ne_x1 : w' ≠ C.x1 := fun heq => hw'not (by rw [hS', heq]; simp)
    have hw'_ne_y1 : w' ≠ C.y1 := fun heq => hw'not (by rw [hS', heq]; simp)
    rw [Finset.mem_coe, hS'] at hwS'; rcases mem_union.mp hwS' with hwS | hwXY
    · rcases C.hS_to_R w' hw'R w hwS hww'.symm with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact hw'_ne_x1 rfl
      · exact hw'_ne_y1 rfl
      · exact hw'_ne_x1 h
      · exact hw'_ne_x1 hx1z1.symm
      · exact hw'_ne_y1 hy1z2.symm
    · simp only [mem_insert, mem_singleton] at hwXY
      rcases hwXY with rfl | rfl
      · exact hw'_notS (hx1_sub_S ((mem_neighborFinset G C.x1 w').mpr hww'))
      · exact hwy1 rfl
  -- u1 ≠ y1 (symmetric: x1 would be a cut-vertex of S')
  have hu1y1 : C.u1 ≠ C.y1 := by
    intro h
    have hyuz_card : ({C.y, C.u, C.z} : Finset V).card = 3 := by
      have hn := C.hS_nodup; simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq, List.nodup_nil, not_false_eq_true, and_true] at hn
      simp [hn.2.2.2.2.1.2, hn.2.2.2.2.1.1, hn.2.2.2.2.2.symm]
    have hy1_sub_S : G.neighborFinset C.y1 ⊆ C.S := by
      have h3 : ({C.y, C.u, C.z} : Finset V) ⊆ G.neighborFinset C.y1 := by
        intro w hw; simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl | rfl
        exact (mem_neighborFinset G C.y1 C.y).mpr C.hyy1.symm
        exact (mem_neighborFinset G C.y1 C.u).mpr (h ▸ C.huu1.symm)
        exact (mem_neighborFinset G C.y1 C.z).mpr (hy1z2 ▸ C.hzz2.symm)
      have heq : G.neighborFinset C.y1 = {C.y, C.u, C.z} :=
        (Finset.eq_of_subset_of_card_le h3 (by rw [card_neighborFinset_eq_degree, C.hdeg C.y1, hyuz_card])).symm
      rw [heq]; intro w hw; rw [C.hS]; simp only [mem_insert, mem_singleton] at hw ⊢
      rcases hw with rfl | rfl | rfl <;> simp
    have hcut := C.h2conn C.x1 (S' : Set V) (by rw [hS']; simp)
      ⟨C.a, by rw [hS', C.hS]; simp, fun h' => C.notS C.hx1R (h' ▸ C.hS ▸ by simp)⟩ hex_out
    obtain ⟨w, hwS', hwx1, w', hw'not, hww'⟩ := hcut
    have hw'_notS : w' ∉ C.S := fun hs => hw'not (by rw [hS']; exact Finset.mem_coe.mpr (mem_union_left _ hs))
    have hw'R : w' ∈ C.R := C.hR ▸ mem_sdiff.mpr ⟨mem_univ w', hw'_notS⟩
    have hw'_ne_x1 : w' ≠ C.x1 := fun heq => hw'not (by rw [hS', heq]; simp)
    have hw'_ne_y1 : w' ≠ C.y1 := fun heq => hw'not (by rw [hS', heq]; simp)
    rw [Finset.mem_coe, hS'] at hwS'; rcases mem_union.mp hwS' with hwS | hwXY
    · rcases C.hS_to_R w' hw'R w hwS hww'.symm with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact hw'_ne_x1 rfl
      · exact hw'_ne_y1 rfl
      · exact hw'_ne_y1 h
      · exact hw'_ne_x1 hx1z1.symm
      · exact hw'_ne_y1 hy1z2.symm
    · simp only [mem_insert, mem_singleton] at hwXY
      rcases hwXY with rfl | rfl
      · exact hwx1 rfl
      · exact hw'_notS (hy1_sub_S ((mem_neighborFinset G C.y1 w').mpr hww'))
  -- Now u1 ∉ {x1, y1} and x1 !~ y1!
  exact ⟨hu1x1, hu1y1⟩

private lemma case2b_pattern4 {V : Type} {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (C : Case2bCtx G)
    (hx1z1 : C.x1 = C.z1) (hy1z2 : C.y1 = C.z2) : False := by
  have hxz_ne : C.x ≠ C.z := by
    have h := C.hS_nodup; simp only [List.nodup_cons, List.mem_cons, not_or, ← ne_eq] at h; exact h.2.2.2.1.2.1
  have hyz_ne : C.y ≠ C.z := by
    have h := C.hS_nodup; simp only [List.nodup_cons, List.mem_cons, not_or, ← ne_eq] at h; exact h.2.2.2.2.1.1
  have hx1_not_y1_adj : ¬ G.Adj C.x1 C.y1 := hx1z1 ▸ hy1z2 ▸ (hx1z1 ▸ C.hxz1 C.z2 (Or.inr rfl) (hx1z1 ▸ C.hz1z2))
  -- Helper: S' = S ∪ {x1, y1} has card 9 < |V|
  obtain ⟨hu1x1, hu1y1⟩ := case2b_pattern4_u1_ne C hx1z1 hy1z2
  have hdx1 : (G.neighborFinset C.x1 ∩ C.R).card = 1 :=
    C.deg_R_double C.hx1R (C.hS ▸ by simp) (C.hS ▸ by simp) hxz_ne C.hxx1.symm (hx1z1 ▸ C.hzz1.symm)
      fun t ht h => by
        rcases C.hS_to_R C.x1 C.hx1R t ht h with ⟨_, rfl⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
        exact Or.inl rfl; exact (C.hx1y1 h').elim; exact (hu1x1 h'.symm).elim; exact Or.inr rfl; exact Or.inr rfl
  have hdy1 : (G.neighborFinset C.y1 ∩ C.R).card = 1 :=
    C.deg_R_double C.hy1R (C.hS ▸ by simp) (C.hS ▸ by simp) hyz_ne C.hyy1.symm (hy1z2 ▸ C.hzz2.symm)
      fun t ht h => by
        rcases C.hS_to_R C.y1 C.hy1R t ht h with ⟨h', _⟩ | ⟨_, rfl⟩ | ⟨h', _⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
        exact (C.hx1y1 h'.symm).elim; exact Or.inl rfl; exact (hu1y1 h'.symm).elim; exact Or.inr rfl; exact Or.inr rfl
  have hdu1 : (G.neighborFinset C.u1 ∩ C.R).card = 2 :=
    C.deg_R_single C.hu1R (C.hS ▸ by simp) C.huu1.symm fun t ht h => by
      rcases C.hS_to_R C.u1 C.hu1R t ht h with ⟨h', _⟩ | ⟨h', _⟩ | ⟨_, rfl⟩ | ⟨h', _⟩ | ⟨h', _⟩
      exact (hu1x1 h').elim; exact (hu1y1 h').elim; rfl; exact (hu1x1 (h'.trans hx1z1.symm)).elim
      exact (hu1y1 (h'.trans hy1z2.symm)).elim
  obtain ⟨p, hpEq⟩ := Finset.card_eq_one.mp hdx1
  obtain ⟨q, hqEq⟩ := Finset.card_eq_one.mp hdy1
  have hpm : p ∈ G.neighborFinset C.x1 ∩ C.R := hpEq ▸ mem_singleton_self p
  have hqm : q ∈ G.neighborFinset C.y1 ∩ C.R := hqEq ▸ mem_singleton_self q
  have hpR := (mem_inter.mp hpm).2; have hqR := (mem_inter.mp hqm).2
  have hx1p : G.Adj C.x1 p := (mem_neighborFinset G C.x1 p).mp (mem_inter.mp hpm).1
  have hy1q : G.Adj C.y1 q := (mem_neighborFinset G C.y1 q).mp (mem_inter.mp hqm).1
  have hpq : p ≠ q := fun h => C.hxy2 p hpR hx1p (h ▸ hy1q.symm)
  have hpy1 : p ≠ C.y1 := fun h => hx1_not_y1_adj (h ▸ hx1p)
  have hqx1 : q ≠ C.x1 := fun h => hx1_not_y1_adj (h ▸ hy1q.symm)
  have hpu1 : p ≠ C.u1 := fun h => C.hux1 hu1x1 (h ▸ hx1p.symm)
  have hqu1 : q ≠ C.u1 := fun h => C.huy1 hu1y1 (h ▸ hy1q.symm)
  have hpq_nadj : ¬ G.Adj p q := fun h => C.hxy3 p hpR q hqR hx1p h hy1q.symm hpy1 hqx1
  have hpu1_nadj : ¬ G.Adj p C.u1 := fun h => C.hux2 p hpR h.symm hx1p.symm hpu1 hx1p.ne.symm hu1x1
  have hqu1_nadj : ¬ G.Adj q C.u1 := fun h => C.huy2 q hqR h.symm hy1q.symm hqu1 hy1q.ne.symm hu1y1
  have hp_deg : (G.neighborFinset p ∩ C.R).card = 3 :=
    C.deg_R_int hpR hx1p.ne.symm hpy1 hpu1 (hx1z1 ▸ hx1p.ne.symm) (hy1z2 ▸ hpy1)
  have hq_deg : (G.neighborFinset q ∩ C.R).card = 3 :=
    C.deg_R_int hqR hqx1 hy1q.ne.symm hqu1 (hx1z1 ▸ hqx1) (hy1z2 ▸ hy1q.ne.symm)
  have hp_er : ((G.neighborFinset p ∩ C.R).erase C.x1).card = 2 := by
    rw [card_erase_of_mem (mem_inter.mpr ⟨(mem_neighborFinset G p C.x1).mpr hx1p.symm, C.hx1R⟩), hp_deg]
  have hq_er : ((G.neighborFinset q ∩ C.R).erase C.y1).card = 2 := by
    rw [card_erase_of_mem (mem_inter.mpr ⟨(mem_neighborFinset G q C.y1).mpr hy1q.symm, C.hy1R⟩), hq_deg]
  obtain ⟨r1, r2, hr12, hNp⟩ := Finset.card_eq_two.mp hp_er
  obtain ⟨s1, s2, hs12, hNq⟩ := Finset.card_eq_two.mp hq_er
  have hr_mem : ∀ r ∈ ({r1, r2} : Finset V), r ∈ C.R ∧ G.Adj p r ∧ r ≠ C.x1 := fun r hr => by
    have hm := hNp ▸ hr; exact ⟨(mem_inter.mp (mem_of_mem_erase hm)).2,
      (mem_neighborFinset G p r).mp (mem_inter.mp (mem_of_mem_erase hm)).1, (mem_erase.mp hm).1⟩
  have hs_mem : ∀ s ∈ ({s1, s2} : Finset V), s ∈ C.R ∧ G.Adj q s ∧ s ≠ C.y1 := fun s hs => by
    have hm := hNq ▸ hs; exact ⟨(mem_inter.mp (mem_of_mem_erase hm)).2,
      (mem_neighborFinset G q s).mp (mem_inter.mp (mem_of_mem_erase hm)).1, (mem_erase.mp hm).1⟩
  have hr_not5 : ∀ r ∈ ({r1, r2} : Finset V), r ∉ ({C.x1, C.y1, p, q, C.u1} : Finset V) := by
    intro r hr hmem; obtain ⟨hrR, hpr, hrx1⟩ := hr_mem r hr
    simp only [mem_insert, mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl
    · exact hrx1 rfl
    · exact C.hxy2 p hpR hx1p hpr
    · exact hpr.ne rfl
    · exact hpq_nadj hpr
    · exact hpu1_nadj hpr
  have hs_not5 : ∀ s ∈ ({s1, s2} : Finset V), s ∉ ({C.x1, C.y1, p, q, C.u1} : Finset V) := by
    intro s hs hmem; obtain ⟨hsR, hqs, hsy1⟩ := hs_mem s hs
    simp only [mem_insert, mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl
    · exact C.hxy2 q hqR hqs.symm hy1q.symm
    · exact hsy1 rfl
    · exact hpq_nadj hqs.symm
    · exact hqs.ne rfl
    · exact hqu1_nadj hqs
  have hrs_ne : ∀ r ∈ ({r1, r2} : Finset V), ∀ s ∈ ({s1, s2} : Finset V), r ≠ s := by
    intro r hr s hs hrs; subst hrs
    obtain ⟨hrR, hpr, hrx1⟩ := hr_mem r hr; obtain ⟨_, hqr, hry1⟩ := hs_mem r hs
    have hnot5 := hr_not5 r hr
    exact C.hxy4 p hpR r hrR q hqR hx1p hpr hqr.symm hy1q.symm
      (by simp [hx1p.ne, hrx1.symm, hqx1.symm, C.hx1y1, hpr.ne, hpq, hpy1, hqr.ne.symm, hry1, hy1q.ne.symm])
  -- All 9 vertices {x1, y1, p, q, u1, r1, r2, s1, s2} are distinct and in R -> R = U9!
  obtain ⟨U9, hU9⟩ : ∃ s : Finset V, s = {C.x1, C.y1, p, q, C.u1, r1, r2, s1, s2} := ⟨_, rfl⟩
  have hU9_sub : U9 ⊆ C.R := by
    rw [hU9]; intro w hw; simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | h | h | h | h
    · exact C.hx1R
    · exact C.hy1R
    · exact hpR
    · exact hqR
    · exact C.hu1R
    · rw [h]; exact (hr_mem r1 (by simp)).1
    · rw [h]; exact (hr_mem r2 (by simp)).1
    · rw [h]; exact (hs_mem s1 (by simp)).1
    · rw [h]; exact (hs_mem s2 (by simp)).1
  have hU5_card : ({C.x1, C.y1, p, q, C.u1} : Finset V).card = 5 := by
    simp [C.hx1y1, hx1p.ne, hqx1.symm, hu1x1.symm, hpy1.symm, hy1q.ne, hu1y1.symm, hpq, hpu1, hqu1]
  have hU9_card : U9.card = 9 := by
    have heq : U9 = insert r1 (insert r2 (insert s1 (insert s2 {C.x1, C.y1, p, q, C.u1}))) := by
      rw [hU9]; ext w; simp only [mem_insert, mem_singleton]
      constructor <;> (rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp)
    rw [heq,
        card_insert_of_notMem (by simp [hr12, hrs_ne r1 (by simp) s1 (by simp), hrs_ne r1 (by simp) s2 (by simp), hr_not5 r1 (by simp)]),
        card_insert_of_notMem (by simp [hrs_ne r2 (by simp) s1 (by simp), hrs_ne r2 (by simp) s2 (by simp), hr_not5 r2 (by simp)]),
        card_insert_of_notMem (by simp [hs12, hs_not5 s1 (by simp)]),
        card_insert_of_notMem (hs_not5 s2 (by simp)), hU5_card]
  have := card_le_card hU9_sub; have := C.hR_card; omega

-- Swap z1 <-> z2 in Case2bCtx
private def Case2bCtx.swap_z {V : Type} {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (C : Case2bCtx G) : Case2bCtx G where
  hcard10 := C.hcard10
  hdeg := C.hdeg
  h2conn := C.h2conn
  hno := C.hno
  hno4 := C.hno4
  a := C.a; b := C.b; c := C.c; x := C.x; y := C.y; z := C.z; u := C.u
  hab := C.hab; hbc := C.hbc; hca := C.hca; hax := C.hax; hby := C.hby; hcz := C.hcz
  hux := C.hux; huy := C.huy
  S := C.S; R := C.R; hS := C.hS; hS_card := C.hS_card; hS_nodup := C.hS_nodup
  hR := C.hR; hR_card := C.hR_card
  x1 := C.x1; y1 := C.y1; u1 := C.u1; z1 := C.z2; z2 := C.z1
  hx1R := C.hx1R; hy1R := C.hy1R; hu1R := C.hu1R; hz1R := C.hz2R; hz2R := C.hz1R
  hxx1 := C.hxx1; hyy1 := C.hyy1; huu1 := C.huu1; hzz1 := C.hzz2; hzz2 := C.hzz1
  hx1y1 := C.hx1y1; hz1z2 := C.hz1z2.symm
  hS_to_R := fun r hr s hs h => by
    rcases C.hS_to_R r hr s hs h with h1 | h2 | h3 | h4 | h5
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h4)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h5)))
  hxy2 := C.hxy2; hxy3 := C.hxy3; hxy4 := C.hxy4
  hxz1 := fun zi h => C.hxz1 zi h.symm
  hxz2 := fun zi h => C.hxz2 zi h.symm
  hxz3 := fun zi h => C.hxz3 zi h.symm
  hyz1 := fun zi h => C.hyz1 zi h.symm
  hyz2 := fun zi h => C.hyz2 zi h.symm
  hyz3 := fun zi h => C.hyz3 zi h.symm
  huz1 := fun zi h => C.huz1 zi h.symm
  huz2 := fun zi h => C.huz2 zi h.symm
  hux1 := C.hux1; hux2 := C.hux2; huy1 := C.huy1; huy2 := C.huy2

-- Swap (a, x, x1) <-> (b, y, y1) in Case2bCtx
private def Case2bCtx.swap_xy {V : Type} {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (C : Case2bCtx G) : Case2bCtx G where
  hcard10 := C.hcard10
  hdeg := C.hdeg
  h2conn := C.h2conn
  hno := C.hno
  hno4 := C.hno4
  a := C.b; b := C.a; c := C.c; x := C.y; y := C.x; z := C.z; u := C.u
  hab := C.hab.symm; hbc := C.hca.symm; hca := C.hbc.symm
  hax := C.hby; hby := C.hax; hcz := C.hcz; hux := C.huy; huy := C.hux
  S := C.S; R := C.R
  hS := by
    rw [C.hS]; ext w; simp only [mem_insert, mem_singleton]
    constructor <;> (rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp)
  hS_card := C.hS_card
  hS_nodup := by
    have h := C.hS_nodup
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq, List.nodup_nil,
      not_false_eq_true, and_true] at h ⊢
    rcases h with ⟨⟨h12, h13, h14, h15, h16, h17⟩, ⟨h23, h24, h25, h26, h27⟩,
      ⟨h34, h35, h36, h37⟩, ⟨h45, h46, h47⟩, ⟨h56, h57⟩, h67⟩
    exact ⟨⟨h12.symm, h23, h25, h24, h26, h27⟩, ⟨h13, h15, h14, h16, h17⟩,
      ⟨h35, h34, h36, h37⟩, ⟨h45.symm, h56, h57⟩, ⟨h46, h47⟩, h67⟩
  hR := C.hR; hR_card := C.hR_card
  x1 := C.y1; y1 := C.x1; u1 := C.u1; z1 := C.z1; z2 := C.z2
  hx1R := C.hy1R; hy1R := C.hx1R; hu1R := C.hu1R; hz1R := C.hz1R; hz2R := C.hz2R
  hxx1 := C.hyy1; hyy1 := C.hxx1; huu1 := C.huu1; hzz1 := C.hzz1; hzz2 := C.hzz2
  hx1y1 := C.hx1y1.symm; hz1z2 := C.hz1z2
  hS_to_R := fun r hr s hs h => by
    rcases C.hS_to_R r hr s hs h with h1 | h2 | h3 | h4 | h5
    · exact Or.inr (Or.inl h1)
    · exact Or.inl h2
    · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))
  hxy2 := fun r hr h1 h2 => C.hxy2 r hr h2.symm h1.symm
  hxy3 := fun r1 hr1 r2 hr2 h1 h2 h3 hne1 hne2 => C.hxy3 r2 hr2 r1 hr1 h3.symm h2.symm h1.symm hne2 hne1
  hxy4 := fun r1 hr1 r2 hr2 r3 hr3 h1 h2 h3 h4 hnd =>
    C.hxy4 r3 hr3 r2 hr2 r1 hr1 h4.symm h3.symm h2.symm h1.symm
      (by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq, List.nodup_nil,
          not_false_eq_true, and_true] at hnd ⊢
        rcases hnd with ⟨⟨a1, a2, a3, a4⟩, ⟨b1, b2, b3⟩, ⟨c1, c2⟩, d1⟩
        exact ⟨⟨d1.symm, c2.symm, b3.symm, a4.symm⟩, ⟨c1.symm, b2.symm, a3.symm⟩, ⟨b1.symm, a2.symm⟩, a1.symm⟩)
  hxz1 := C.hyz1; hxz2 := C.hyz2; hxz3 := C.hyz3
  hyz1 := C.hxz1; hyz2 := C.hxz2; hyz3 := C.hxz3
  huz1 := C.huz1; huz2 := C.huz2
  hux1 := C.huy1; hux2 := C.huy2; huy1 := C.hux1; huy2 := C.hux2

-- Dispatch all Case 2b overlap patterns using symmetry swaps
private lemma case2b_dispatch {V : Type} {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (C : Case2bCtx G) : False := by
  by_cases hx1z1 : C.x1 = C.z1
  · by_cases hy1z2 : C.y1 = C.z2
    · exact case2b_pattern4 C hx1z1 hy1z2
    · have hy1z1 : C.y1 ≠ C.z1 := fun h => C.hx1y1 (hx1z1.trans h.symm)
      by_cases hu1z1 : C.u1 = C.z1
      · exact case2b_pattern3a C hx1z1 hu1z1 hy1z1 hy1z2
      · exact case2b_pattern3b C hx1z1 hu1z1 hy1z1 hy1z2
  · by_cases hx1z2 : C.x1 = C.z2
    · -- Swap z1 <-> z2 so x1 = z1
      let C' := C.swap_z
      by_cases hy1z1 : C.y1 = C.z1
      · exact case2b_pattern4 C' hx1z2 hy1z1
      · have hy1z2 : C.y1 ≠ C.z2 := fun h => C.hx1y1 (hx1z2.trans h.symm)
        by_cases hu1z2 : C.u1 = C.z2
        · exact case2b_pattern3a C' hx1z2 hu1z2 hy1z2 hy1z1
        · exact case2b_pattern3b C' hx1z2 hu1z2 hy1z2 hy1z1
    · -- x1 ∉ {z1, z2}
      by_cases hy1z1 : C.y1 = C.z1
      · -- Swap x <-> y so x1 = z1, y1 ∉ {z1, z2}
        let C' := C.swap_xy
        by_cases hu1z1 : C.u1 = C.z1
        · exact case2b_pattern3a C' hy1z1 hu1z1 hx1z1 hx1z2
        · exact case2b_pattern3b C' hy1z1 hu1z1 hx1z1 hx1z2
      · by_cases hy1z2 : C.y1 = C.z2
        · -- Swap x <-> y and z1 <-> z2
          let C' := C.swap_xy.swap_z
          by_cases hu1z2 : C.u1 = C.z2
          · exact case2b_pattern3a C' hy1z2 hu1z2 hx1z2 hx1z1
          · exact case2b_pattern3b C' hy1z2 hu1z2 hx1z2 hx1z1
        · -- x1, y1 ∉ {z1, z2}
          by_cases hu1z1 : C.u1 = C.z1
          · exact case2b_pattern2 C hu1z1 hx1z1 hx1z2 hy1z1 hy1z2
          · by_cases hu1z2 : C.u1 = C.z2
            · exact case2b_pattern2 C.swap_z hu1z2 hx1z2 hx1z1 hy1z2 hy1z1
            · exact case2b_pattern1 C hx1z1 hx1z2 hy1z1 hy1z2 hu1z1 hu1z2

-- Build Case2bCtx and prove the forbidden short-path C8 rules
private lemma case2b_main {V : Type} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj]
    (hcard10 : 10 < Fintype.card V) (hcard14 : Fintype.card V ≤ 14)
    (hdeg : ∀ x, G.degree x = 3)
    (h2conn : ∀ (a : V) (S : Set V), a ∈ S → (∃ x ∈ S, x ≠ a) → (∃ y : V, y ∉ S) →
      ∃ x ∈ S, x ≠ a ∧ ∃ y ∉ S, G.Adj x y)
    (hno : ¬ ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hno4 : ∀ a b c d : V, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → a ≠ c → b ≠ d → False)
    (a b c x y z u : V) (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a)
    (hax : G.Adj a x) (hby : G.Adj b y) (hcz : G.Adj c z)
    (hux : G.Adj u x) (huy : G.Adj u y) (huz_n : ¬ G.Adj u z)
    (S : Finset V) (hS : S = {a, b, c, x, y, z, u}) (hS_card : S.card = 7)
    (hS_nodup : ([a, b, c, x, y, z, u] : List V).Nodup)
    (x1 y1 u1 z1 z2 : V) (hx1S : x1 ∉ S) (hy1S : y1 ∉ S) (hu1S : u1 ∉ S) (hz1S : z1 ∉ S) (hz2S : z2 ∉ S)
    (hxx1 : G.Adj x x1) (hyy1 : G.Adj y y1) (huu1 : G.Adj u u1) (hzz1 : G.Adj z z1) (hzz2 : G.Adj z z2)
    (hz1z2 : z1 ≠ z2)
    (hS_to_R : ∀ r : V, r ∉ S → ∀ s ∈ S, G.Adj r s →
      (r = x1 ∧ s = x) ∨ (r = y1 ∧ s = y) ∨ (r = u1 ∧ s = u) ∨ (r = z1 ∧ s = z) ∨ (r = z2 ∧ s = z)) :
    False := by
  obtain ⟨R, hR⟩ : ∃ s, s = Finset.univ \ S := ⟨_, rfl⟩
  have hR_card : R.card ≤ 7 := by
    have : R.card = Fintype.card V - S.card := by rw [hR, card_sdiff, inter_univ, card_univ]
    omega
  have hx1R : x1 ∈ R := hR ▸ mem_sdiff.mpr ⟨mem_univ x1, hx1S⟩
  have hy1R : y1 ∈ R := hR ▸ mem_sdiff.mpr ⟨mem_univ y1, hy1S⟩
  have hu1R : u1 ∈ R := hR ▸ mem_sdiff.mpr ⟨mem_univ u1, hu1S⟩
  have hz1R : z1 ∈ R := hR ▸ mem_sdiff.mpr ⟨mem_univ z1, hz1S⟩
  have hz2R : z2 ∈ R := hR ▸ mem_sdiff.mpr ⟨mem_univ z2, hz2S⟩
  have hnd := hS_nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq, List.nodup_nil,
    not_false_eq_true, and_true] at hnd
  rcases hnd with ⟨⟨hab_n, hac_n, hax_n, hay_n, haz_n, hau_n⟩, ⟨hbc_n, hbx_n, hby_n, hbz_n, hbu_n⟩,
    ⟨hcx_n, hcy_n, hcz_n, hcu_n⟩, ⟨hxy_n, hxz_n, hxu_n⟩, ⟨hyz_n, hyu_n⟩, hzu_n⟩
  have hx1y1 : x1 ≠ y1 := fun h => hno4 x u y x1 hux.symm huy (h ▸ hyy1) hxx1.symm hxy_n (fun h' => hx1S (hS ▸ by simp [h']))
  have hneS : ∀ r ∈ R, ∀ s ∈ S, r ≠ s := fun r hr s hs h => (mem_sdiff.mp (hR ▸ hr)).2 (h ▸ hs)
  have haS : a ∈ S := hS ▸ by simp
  have hbS : b ∈ S := hS ▸ by simp
  have hcS : c ∈ S := hS ▸ by simp
  have hxS : x ∈ S := hS ▸ by simp
  have hyS : y ∈ S := hS ▸ by simp
  have hzS : z ∈ S := hS ▸ by simp
  have huS : u ∈ S := hS ▸ by simp
  let ctx : Case2bCtx G := {
    hcard10 := hcard10, hdeg := hdeg, h2conn := h2conn, hno := hno, hno4 := hno4
    a := a, b := b, c := c, x := x, y := y, z := z, u := u
    hab := hab, hbc := hbc, hca := hca, hax := hax, hby := hby, hcz := hcz, hux := hux, huy := huy
    S := S, R := R, hS := hS, hS_card := hS_card, hS_nodup := hS_nodup, hR := hR, hR_card := hR_card
    x1 := x1, y1 := y1, u1 := u1, z1 := z1, z2 := z2
    hx1R := hx1R, hy1R := hy1R, hu1R := hu1R, hz1R := hz1R, hz2R := hz2R
    hxx1 := hxx1, hyy1 := hyy1, huu1 := huu1, hzz1 := hzz1, hzz2 := hzz2
    hx1y1 := hx1y1, hz1z2 := hz1z2
    hS_to_R := fun r hr s hs h => hS_to_R r (mem_sdiff.mp (hR ▸ hr)).2 s hs h
    hxy2 := fun r hr h1 h2 =>
      no_c8_of_no_pow2_cycle hno hxx1 h1 h2 hyy1.symm hby.symm hbc hca hax
        (by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq, List.nodup_nil,
            not_false_eq_true, and_true]
          refine ⟨⟨(hneS x1 hx1R x hxS).symm, (hneS r hr x hxS).symm, (hneS y1 hy1R x hxS).symm,
                   hxy_n, hbx_n.symm, hcx_n.symm, hax_n.symm⟩,
                  ⟨h1.ne, hx1y1, hneS x1 hx1R y hyS, hneS x1 hx1R b hbS, hneS x1 hx1R c hcS, hneS x1 hx1R a haS⟩,
                  ⟨h2.ne, hneS r hr y hyS, hneS r hr b hbS, hneS r hr c hcS, hneS r hr a haS⟩,
                  ⟨hneS y1 hy1R y hyS, hneS y1 hy1R b hbS, hneS y1 hy1R c hcS, hneS y1 hy1R a haS⟩,
                  ⟨hby_n.symm, hcy_n.symm, hay_n.symm⟩, ⟨hbc_n, hab_n.symm⟩, hac_n.symm⟩)
    hxy3 := fun r1 hr1 r2 hr2 h1 h2 h3 hne1 hne2 =>
      no_c8_of_no_pow2_cycle hno hxx1 h1 h2 h3 hyy1.symm hby.symm hab.symm hax
        (by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq, List.nodup_nil,
            not_false_eq_true, and_true]
          refine ⟨⟨(hneS x1 hx1R x hxS).symm, (hneS r1 hr1 x hxS).symm, (hneS r2 hr2 x hxS).symm,
                   (hneS y1 hy1R x hxS).symm, hxy_n, hbx_n.symm, hax_n.symm⟩,
                  ⟨h1.ne, hne2.symm, hx1y1, hneS x1 hx1R y hyS, hneS x1 hx1R b hbS, hneS x1 hx1R a haS⟩,
                  ⟨h2.ne, hne1, hneS r1 hr1 y hyS, hneS r1 hr1 b hbS, hneS r1 hr1 a haS⟩,
                  ⟨h3.ne, hneS r2 hr2 y hyS, hneS r2 hr2 b hbS, hneS r2 hr2 a haS⟩,
                  ⟨hneS y1 hy1R y hyS, hneS y1 hy1R b hbS, hneS y1 hy1R a haS⟩,
                  ⟨hby_n.symm, hay_n.symm⟩, hab_n.symm⟩)
    hxy4 := fun r1 hr1 r2 hr2 r3 hr3 h1 h2 h3 h4 hnd5 =>
      no_c8_of_no_pow2_cycle hno hxx1 h1 h2 h3 h4 hyy1.symm huy.symm hux
        (by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq, List.nodup_nil,
            not_false_eq_true, and_true] at hnd5 ⊢
          rcases hnd5 with ⟨⟨a1, a2, a3, a4⟩, ⟨b1, b2, b3⟩, ⟨c1, c2⟩, d1⟩
          refine ⟨⟨(hneS x1 hx1R x hxS).symm, (hneS r1 hr1 x hxS).symm, (hneS r2 hr2 x hxS).symm,
                   (hneS r3 hr3 x hxS).symm, (hneS y1 hy1R x hxS).symm, hxy_n, hxu_n⟩,
                  ⟨a1, a2, a3, a4, hneS x1 hx1R y hyS, hneS x1 hx1R u huS⟩,
                  ⟨b1, b2, b3, hneS r1 hr1 y hyS, hneS r1 hr1 u huS⟩,
                  ⟨c1, c2, hneS r2 hr2 y hyS, hneS r2 hr2 u huS⟩,
                  ⟨d1, hneS r3 hr3 y hyS, hneS r3 hr3 u huS⟩,
                  ⟨hneS y1 hy1R y hyS, hneS y1 hy1R u huS⟩, hyu_n⟩)
    hxz1 := fun zi hzi hxzi h =>
      have hzzi : G.Adj z zi := hzi.elim (fun e => e ▸ hzz1) (fun e => e ▸ hzz2)
      have hziR : zi ∈ R := hzi.elim (fun e => e ▸ hz1R) (fun e => e ▸ hz2R)
      no_c8_of_no_pow2_cycle hno hxx1 h hzzi.symm hcz.symm hbc.symm hby huy.symm hux
        (by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq, List.nodup_nil,
            not_false_eq_true, and_true]
          refine ⟨⟨(hneS x1 hx1R x hxS).symm, (hneS zi hziR x hxS).symm, hxz_n, hcx_n.symm, hbx_n.symm, hxy_n, hxu_n⟩,
                  ⟨hxzi, hneS x1 hx1R z hzS, hneS x1 hx1R c hcS, hneS x1 hx1R b hbS, hneS x1 hx1R y hyS, hneS x1 hx1R u huS⟩,
                  ⟨hneS zi hziR z hzS, hneS zi hziR c hcS, hneS zi hziR b hbS, hneS zi hziR y hyS, hneS zi hziR u huS⟩,
                  ⟨hcz_n.symm, hbz_n.symm, hyz_n.symm, hzu_n⟩,
                  ⟨hbc_n.symm, hcy_n, hcu_n⟩, ⟨hby_n, hbu_n⟩, hyu_n⟩)
    hxz2 := fun zi hzi r hr h1 h2 hrx1 hrzi hxzi =>
      have hzzi : G.Adj z zi := hzi.elim (fun e => e ▸ hzz1) (fun e => e ▸ hzz2)
      have hziR : zi ∈ R := hzi.elim (fun e => e ▸ hz1R) (fun e => e ▸ hz2R)
      no_c8_of_no_pow2_cycle hno hxx1 h1 h2 hzzi.symm hcz.symm hbc.symm hab.symm hax
        (by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq, List.nodup_nil,
            not_false_eq_true, and_true]
          refine ⟨⟨(hneS x1 hx1R x hxS).symm, (hneS r hr x hxS).symm, (hneS zi hziR x hxS).symm,
                   hxz_n, hcx_n.symm, hbx_n.symm, hax_n.symm⟩,
                  ⟨hrx1.symm, hxzi, hneS x1 hx1R z hzS, hneS x1 hx1R c hcS, hneS x1 hx1R b hbS, hneS x1 hx1R a haS⟩,
                  ⟨hrzi, hneS r hr z hzS, hneS r hr c hcS, hneS r hr b hbS, hneS r hr a haS⟩,
                  ⟨hneS zi hziR z hzS, hneS zi hziR c hcS, hneS zi hziR b hbS, hneS zi hziR a haS⟩,
                  ⟨hcz_n.symm, hbz_n.symm, haz_n.symm⟩, ⟨hbc_n.symm, hac_n.symm⟩, hab_n.symm⟩)
    hxz3 := fun zi hzi r1 hr1 r2 hr2 h1 h2 h3 hnd4 =>
      have hzzi : G.Adj z zi := hzi.elim (fun e => e ▸ hzz1) (fun e => e ▸ hzz2)
      have hziR : zi ∈ R := hzi.elim (fun e => e ▸ hz1R) (fun e => e ▸ hz2R)
      no_c8_of_no_pow2_cycle hno hxx1 h1 h2 h3 hzzi.symm hcz.symm hca hax
        (by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq, List.nodup_nil,
            not_false_eq_true, and_true] at hnd4 ⊢
          rcases hnd4 with ⟨⟨a1, a2, a3⟩, ⟨b1, b2⟩, c1⟩
          refine ⟨⟨(hneS x1 hx1R x hxS).symm, (hneS r1 hr1 x hxS).symm, (hneS r2 hr2 x hxS).symm,
                   (hneS zi hziR x hxS).symm, hxz_n, hcx_n.symm, hax_n.symm⟩,
                  ⟨a1, a2, a3, hneS x1 hx1R z hzS, hneS x1 hx1R c hcS, hneS x1 hx1R a haS⟩,
                  ⟨b1, b2, hneS r1 hr1 z hzS, hneS r1 hr1 c hcS, hneS r1 hr1 a haS⟩,
                  ⟨c1, hneS r2 hr2 z hzS, hneS r2 hr2 c hcS, hneS r2 hr2 a haS⟩,
                  ⟨hneS zi hziR z hzS, hneS zi hziR c hcS, hneS zi hziR a haS⟩,
                  ⟨hcz_n.symm, haz_n.symm⟩, hac_n.symm⟩)
    hyz1 := fun zi hzi hyzi h =>
      have hzzi : G.Adj z zi := hzi.elim (fun e => e ▸ hzz1) (fun e => e ▸ hzz2)
      have hziR : zi ∈ R := hzi.elim (fun e => e ▸ hz1R) (fun e => e ▸ hz2R)
      no_c8_of_no_pow2_cycle hno hyy1 h hzzi.symm hcz.symm hca hax hux.symm huy
        (by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq, List.nodup_nil,
            not_false_eq_true, and_true]
          refine ⟨⟨(hneS y1 hy1R y hyS).symm, (hneS zi hziR y hyS).symm, hyz_n, hcy_n.symm, hay_n.symm, hxy_n.symm, hyu_n⟩,
                  ⟨hyzi, hneS y1 hy1R z hzS, hneS y1 hy1R c hcS, hneS y1 hy1R a haS, hneS y1 hy1R x hxS, hneS y1 hy1R u huS⟩,
                  ⟨hneS zi hziR z hzS, hneS zi hziR c hcS, hneS zi hziR a haS, hneS zi hziR x hxS, hneS zi hziR u huS⟩,
                  ⟨hcz_n.symm, haz_n.symm, hxz_n.symm, hzu_n⟩,
                  ⟨hac_n.symm, hcx_n, hcu_n⟩, ⟨hax_n, hau_n⟩, hxu_n⟩)
    hyz2 := fun zi hzi r hr h1 h2 hry1 hrzi hyzi =>
      have hzzi : G.Adj z zi := hzi.elim (fun e => e ▸ hzz1) (fun e => e ▸ hzz2)
      have hziR : zi ∈ R := hzi.elim (fun e => e ▸ hz1R) (fun e => e ▸ hz2R)
      no_c8_of_no_pow2_cycle hno hyy1 h1 h2 hzzi.symm hcz.symm hca hab hby
        (by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq, List.nodup_nil,
            not_false_eq_true, and_true]
          refine ⟨⟨(hneS y1 hy1R y hyS).symm, (hneS r hr y hyS).symm, (hneS zi hziR y hyS).symm,
                   hyz_n, hcy_n.symm, hay_n.symm, hby_n.symm⟩,
                  ⟨hry1.symm, hyzi, hneS y1 hy1R z hzS, hneS y1 hy1R c hcS, hneS y1 hy1R a haS, hneS y1 hy1R b hbS⟩,
                  ⟨hrzi, hneS r hr z hzS, hneS r hr c hcS, hneS r hr a haS, hneS r hr b hbS⟩,
                  ⟨hneS zi hziR z hzS, hneS zi hziR c hcS, hneS zi hziR a haS, hneS zi hziR b hbS⟩,
                  ⟨hcz_n.symm, haz_n.symm, hbz_n.symm⟩, ⟨hac_n.symm, hbc_n.symm⟩, hab_n⟩)
    hyz3 := fun zi hzi r1 hr1 r2 hr2 h1 h2 h3 hnd4 =>
      have hzzi : G.Adj z zi := hzi.elim (fun e => e ▸ hzz1) (fun e => e ▸ hzz2)
      have hziR : zi ∈ R := hzi.elim (fun e => e ▸ hz1R) (fun e => e ▸ hz2R)
      no_c8_of_no_pow2_cycle hno hyy1 h1 h2 h3 hzzi.symm hcz.symm hbc.symm hby
        (by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq, List.nodup_nil,
            not_false_eq_true, and_true] at hnd4 ⊢
          rcases hnd4 with ⟨⟨a1, a2, a3⟩, ⟨b1, b2⟩, c1⟩
          refine ⟨⟨(hneS y1 hy1R y hyS).symm, (hneS r1 hr1 y hyS).symm, (hneS r2 hr2 y hyS).symm,
                   (hneS zi hziR y hyS).symm, hyz_n, hcy_n.symm, hby_n.symm⟩,
                  ⟨a1, a2, a3, hneS y1 hy1R z hzS, hneS y1 hy1R c hcS, hneS y1 hy1R b hbS⟩,
                  ⟨b1, b2, hneS r1 hr1 z hzS, hneS r1 hr1 c hcS, hneS r1 hr1 b hbS⟩,
                  ⟨c1, hneS r2 hr2 z hzS, hneS r2 hr2 c hcS, hneS r2 hr2 b hbS⟩,
                  ⟨hneS zi hziR z hzS, hneS zi hziR c hcS, hneS zi hziR b hbS⟩,
                  ⟨hcz_n.symm, hbz_n.symm⟩, hbc_n.symm⟩)
    huz1 := fun zi hzi huzi h =>
      have hzzi : G.Adj z zi := hzi.elim (fun e => e ▸ hzz1) (fun e => e ▸ hzz2)
      have hziR : zi ∈ R := hzi.elim (fun e => e ▸ hz1R) (fun e => e ▸ hz2R)
      no_c8_of_no_pow2_cycle hno huu1 h hzzi.symm hcz.symm hbc.symm hab.symm hax hux.symm
        (by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq, List.nodup_nil,
            not_false_eq_true, and_true]
          refine ⟨⟨(hneS u1 hu1R u huS).symm, (hneS zi hziR u huS).symm, hzu_n.symm, hcu_n.symm, hbu_n.symm, hau_n.symm, hxu_n.symm⟩,
                  ⟨huzi, hneS u1 hu1R z hzS, hneS u1 hu1R c hcS, hneS u1 hu1R b hbS, hneS u1 hu1R a haS, hneS u1 hu1R x hxS⟩,
                  ⟨hneS zi hziR z hzS, hneS zi hziR c hcS, hneS zi hziR b hbS, hneS zi hziR a haS, hneS zi hziR x hxS⟩,
                  ⟨hcz_n.symm, hbz_n.symm, haz_n.symm, hxz_n.symm⟩,
                  ⟨hbc_n.symm, hac_n.symm, hcx_n⟩, ⟨hab_n.symm, hbx_n⟩, hax_n⟩)
    huz2 := fun zi hzi r hr h1 h2 hru1 hrzi huzi =>
      have hzzi : G.Adj z zi := hzi.elim (fun e => e ▸ hzz1) (fun e => e ▸ hzz2)
      have hziR : zi ∈ R := hzi.elim (fun e => e ▸ hz1R) (fun e => e ▸ hz2R)
      no_c8_of_no_pow2_cycle hno huu1 h1 h2 hzzi.symm hcz.symm hca hax hux.symm
        (by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq, List.nodup_nil,
            not_false_eq_true, and_true]
          refine ⟨⟨(hneS u1 hu1R u huS).symm, (hneS r hr u huS).symm, (hneS zi hziR u huS).symm,
                   hzu_n.symm, hcu_n.symm, hau_n.symm, hxu_n.symm⟩,
                  ⟨hru1.symm, huzi, hneS u1 hu1R z hzS, hneS u1 hu1R c hcS, hneS u1 hu1R a haS, hneS u1 hu1R x hxS⟩,
                  ⟨hrzi, hneS r hr z hzS, hneS r hr c hcS, hneS r hr a haS, hneS r hr x hxS⟩,
                  ⟨hneS zi hziR z hzS, hneS zi hziR c hcS, hneS zi hziR a haS, hneS zi hziR x hxS⟩,
                  ⟨hcz_n.symm, haz_n.symm, hxz_n.symm⟩, ⟨hac_n.symm, hcx_n⟩, hax_n⟩)
    hux1 := fun hux' h =>
      no_c8_of_no_pow2_cycle hno huu1 h hxx1.symm hax.symm hca.symm hbc.symm hby huy.symm
        (by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq, List.nodup_nil,
            not_false_eq_true, and_true]
          refine ⟨⟨(hneS u1 hu1R u huS).symm, (hneS x1 hx1R u huS).symm, hxu_n.symm, hau_n.symm, hcu_n.symm, hbu_n.symm, hyu_n.symm⟩,
                  ⟨hux', hneS u1 hu1R x hxS, hneS u1 hu1R a haS, hneS u1 hu1R c hcS, hneS u1 hu1R b hbS, hneS u1 hu1R y hyS⟩,
                  ⟨hneS x1 hx1R x hxS, hneS x1 hx1R a haS, hneS x1 hx1R c hcS, hneS x1 hx1R b hbS, hneS x1 hx1R y hyS⟩,
                  ⟨hax_n.symm, hcx_n.symm, hbx_n.symm, hxy_n⟩,
                  ⟨hac_n, hab_n, hay_n⟩, ⟨hbc_n.symm, hcy_n⟩, hby_n⟩)
    hux2 := fun r hr h1 h2 hru1 hrx1 hux' =>
      no_c8_of_no_pow2_cycle hno huu1 h1 h2 hxx1.symm hax.symm hab hby huy.symm
        (by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq, List.nodup_nil,
            not_false_eq_true, and_true]
          refine ⟨⟨(hneS u1 hu1R u huS).symm, (hneS r hr u huS).symm, (hneS x1 hx1R u huS).symm,
                   hxu_n.symm, hau_n.symm, hbu_n.symm, hyu_n.symm⟩,
                  ⟨hru1.symm, hux', hneS u1 hu1R x hxS, hneS u1 hu1R a haS, hneS u1 hu1R b hbS, hneS u1 hu1R y hyS⟩,
                  ⟨hrx1, hneS r hr x hxS, hneS r hr a haS, hneS r hr b hbS, hneS r hr y hyS⟩,
                  ⟨hneS x1 hx1R x hxS, hneS x1 hx1R a haS, hneS x1 hx1R b hbS, hneS x1 hx1R y hyS⟩,
                  ⟨hax_n.symm, hbx_n.symm, hxy_n⟩, ⟨hab_n, hay_n⟩, hby_n⟩)
    huy1 := fun huy' h =>
      no_c8_of_no_pow2_cycle hno huu1 h hyy1.symm hby.symm hbc hca hax hux.symm
        (by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq, List.nodup_nil,
            not_false_eq_true, and_true]
          refine ⟨⟨(hneS u1 hu1R u huS).symm, (hneS y1 hy1R u huS).symm, hyu_n.symm, hbu_n.symm, hcu_n.symm, hau_n.symm, hxu_n.symm⟩,
                  ⟨huy', hneS u1 hu1R y hyS, hneS u1 hu1R b hbS, hneS u1 hu1R c hcS, hneS u1 hu1R a haS, hneS u1 hu1R x hxS⟩,
                  ⟨hneS y1 hy1R y hyS, hneS y1 hy1R b hbS, hneS y1 hy1R c hcS, hneS y1 hy1R a haS, hneS y1 hy1R x hxS⟩,
                  ⟨hby_n.symm, hcy_n.symm, hay_n.symm, hxy_n.symm⟩,
                  ⟨hbc_n, hab_n.symm, hbx_n⟩, ⟨hac_n.symm, hcx_n⟩, hax_n⟩)
    huy2 := fun r hr h1 h2 hru1 hry1 huy' =>
      no_c8_of_no_pow2_cycle hno huu1 h1 h2 hyy1.symm hby.symm hab.symm hax hux.symm
        (by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq, List.nodup_nil,
            not_false_eq_true, and_true]
          refine ⟨⟨(hneS u1 hu1R u huS).symm, (hneS r hr u huS).symm, (hneS y1 hy1R u huS).symm,
                   hyu_n.symm, hbu_n.symm, hau_n.symm, hxu_n.symm⟩,
                  ⟨hru1.symm, huy', hneS u1 hu1R y hyS, hneS u1 hu1R b hbS, hneS u1 hu1R a haS, hneS u1 hu1R x hxS⟩,
                  ⟨hry1, hneS r hr y hyS, hneS r hr b hbS, hneS r hr a haS, hneS r hr x hxS⟩,
                  ⟨hneS y1 hy1R y hyS, hneS y1 hy1R b hbS, hneS y1 hy1R a haS, hneS y1 hy1R x hxS⟩,
                  ⟨hby_n.symm, hay_n.symm, hxy_n.symm⟩, ⟨hab_n.symm, hbx_n⟩, hax_n⟩)
  }
  exact case2b_dispatch ctx

-- Helper: shared neighbor u ∈ Nx ∩ Ny -> dispatch to Case 2a or Case 2b
private lemma case2_shared {V : Type} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj]
    (hcard10 : 10 < Fintype.card V) (hcard14 : Fintype.card V ≤ 14)
    (hdeg : ∀ x, G.degree x = 3)
    (h2conn : ∀ (a : V) (S : Set V), a ∈ S → (∃ x ∈ S, x ≠ a) → (∃ y : V, y ∉ S) →
      ∃ x ∈ S, x ≠ a ∧ ∃ y ∉ S, G.Adj x y)
    (hno : ¬ ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hno4 : ∀ a b c d : V, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → a ≠ c → b ≠ d → False)
    (a b c x y z u : V) (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a)
    (hax : G.Adj a x) (hby : G.Adj b y) (hcz : G.Adj c z)
    (hux : G.Adj u x) (huy : G.Adj u y)
    (TX W : Finset V) (hTX : TX = {a, b, c, x, y, z}) (hTX_card : TX.card = 6)
    (hTX_nodup : ([a, b, c, x, y, z] : List V).Nodup)
    (hW : W = Finset.univ \ TX) (huW : u ∈ W)
    (hno_X_edge : ¬ G.Adj x y ∧ ¬ G.Adj x z ∧ ¬ G.Adj y z)
    (hT_nbrs : G.neighborFinset a = {b, c, x} ∧ G.neighborFinset b = {a, c, y} ∧ G.neighborFinset c = {a, b, z}) :
    False := by
  have hu_not_TX : u ∉ TX := (mem_sdiff.mp (hW ▸ huW)).2
  obtain ⟨S, hS⟩ : ∃ s : Finset V, s = {a, b, c, x, y, z, u} := ⟨_, rfl⟩
  have hS_eq_ins : S = insert u TX := by
    rw [hS, hTX]; ext w; simp only [mem_insert, mem_singleton]
    constructor <;> (rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp)
  have hS_card : S.card = 7 := by rw [hS_eq_ins, card_insert_of_notMem hu_not_TX, hTX_card]
  have hS_nodup : ([a, b, c, x, y, z, u] : List V).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq, List.nodup_nil,
      not_false_eq_true, and_true] at hTX_nodup ⊢
    have hne : ∀ w ∈ TX, w ≠ u := fun w hw h => hu_not_TX (h ▸ hw)
    rcases hTX_nodup with ⟨⟨a1, a2, a3, a4, a5⟩, ⟨b1, b2, b3, b4⟩, ⟨c1, c2, c3⟩, ⟨d1, d2⟩, e1⟩
    exact ⟨⟨a1, a2, a3, a4, a5, hne a (hTX ▸ by simp)⟩, ⟨b1, b2, b3, b4, hne b (hTX ▸ by simp)⟩,
      ⟨c1, c2, c3, hne c (hTX ▸ by simp)⟩, ⟨d1, d2, hne x (hTX ▸ by simp)⟩,
      ⟨e1, hne y (hTX ▸ by simp)⟩, hne z (hTX ▸ by simp)⟩
  have htx := hTX_nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq, List.nodup_nil,
    not_false_eq_true, and_true] at htx
  rcases htx with ⟨⟨hab_n, hac_n, hax_n, hay_n, haz_n⟩, ⟨hbc_n, hbx_n, hby_n, hbz_n⟩,
    ⟨hcx_n, hcy_n, hcz_n⟩, ⟨hxy_n, hxz_n⟩, hyz_n⟩
  -- x has 2 neighbors in S (a and u), so 1 neighbor x1 outside S; same for y (b, u -> y1)
  have hx_S : G.neighborFinset x ∩ S = {a, u} := by
    ext w; rw [hS]; simp only [mem_inter, mem_neighborFinset, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hxw, h | h | h | h | h | h | h⟩
      · exact Or.inl h
      · rw [h] at hxw; exact (hno4 a x b c hax hxw hbc hca hab_n hcx_n.symm).elim
      · rw [h] at hxw; exact (hno4 a x c b hax hxw hbc.symm hab.symm hac_n hbx_n.symm).elim
      · rw [h] at hxw; exact (hxw.ne rfl).elim
      · rw [h] at hxw; exact (hno_X_edge.1 hxw).elim
      · rw [h] at hxw; exact (hno_X_edge.2.1 hxw).elim
      · exact Or.inr h
    · rintro (h | h)
      · rw [h]; exact ⟨hax.symm, Or.inl rfl⟩
      · rw [h]; exact ⟨hux.symm, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))⟩
  have hy_S : G.neighborFinset y ∩ S = {b, u} := by
    ext w; rw [hS]; simp only [mem_inter, mem_neighborFinset, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hyw, h | h | h | h | h | h | h⟩
      · rw [h] at hyw; exact (hno4 b y a c hby hyw hca.symm hbc.symm hab_n.symm hcy_n.symm).elim
      · exact Or.inl h
      · rw [h] at hyw; exact (hno4 b y c a hby hyw hca hab hbc_n hay_n.symm).elim
      · rw [h] at hyw; exact (hno_X_edge.1 hyw.symm).elim
      · rw [h] at hyw; exact (hyw.ne rfl).elim
      · rw [h] at hyw; exact (hno_X_edge.2.2 hyw).elim
      · exact Or.inr h
    · rintro (h | h)
      · rw [h]; exact ⟨hby.symm, Or.inr (Or.inl rfl)⟩
      · rw [h]; exact ⟨huy.symm, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))⟩
  have hau_ne : a ≠ u := fun h => hu_not_TX (h ▸ hTX ▸ by simp)
  have hbu_ne : b ≠ u := fun h => hu_not_TX (h ▸ hTX ▸ by simp)
  have hcu_ne : c ≠ u := fun h => hu_not_TX (h ▸ hTX ▸ by simp)
  have hx_out : (G.neighborFinset x \ S).card = 1 := by
    rw [card_sdiff, inter_comm, hx_S, card_neighborFinset_eq_degree, hdeg x,
        card_insert_of_notMem (by simp [hau_ne]), card_singleton]
  have hy_out : (G.neighborFinset y \ S).card = 1 := by
    rw [card_sdiff, inter_comm, hy_S, card_neighborFinset_eq_degree, hdeg y,
        card_insert_of_notMem (by simp [hbu_ne]), card_singleton]
  obtain ⟨x1, hx1eq⟩ := Finset.card_eq_one.mp hx_out
  obtain ⟨y1, hy1eq⟩ := Finset.card_eq_one.mp hy_out
  have hx1m : x1 ∈ G.neighborFinset x \ S := hx1eq ▸ mem_singleton_self x1
  have hy1m : y1 ∈ G.neighborFinset y \ S := hy1eq ▸ mem_singleton_self y1
  have hxx1 : G.Adj x x1 := (mem_neighborFinset G x x1).mp (mem_sdiff.mp hx1m).1
  have hyy1 : G.Adj y y1 := (mem_neighborFinset G y y1).mp (mem_sdiff.mp hy1m).1
  have hx1S : x1 ∉ S := (mem_sdiff.mp hx1m).2
  have hy1S : y1 ∉ S := (mem_sdiff.mp hy1m).2
  by_cases huz : G.Adj u z
  · -- Case 2a!
    have hz_S : G.neighborFinset z ∩ S = {c, u} := by
      ext w; rw [hS]; simp only [mem_inter, mem_neighborFinset, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hzw, h | h | h | h | h | h | h⟩
        · rw [h] at hzw; exact (hno4 c z a b hcz hzw hab hbc hac_n.symm hbz_n.symm).elim
        · rw [h] at hzw; exact (hno4 c z b a hcz hzw hab.symm hca.symm hbc_n.symm haz_n.symm).elim
        · exact Or.inl h
        · rw [h] at hzw; exact (hno_X_edge.2.1 hzw.symm).elim
        · rw [h] at hzw; exact (hno_X_edge.2.2 hzw.symm).elim
        · rw [h] at hzw; exact (hzw.ne rfl).elim
        · exact Or.inr h
      · rintro (h | h)
        · rw [h]; exact ⟨hcz.symm, Or.inr (Or.inr (Or.inl rfl))⟩
        · rw [h]; exact ⟨huz.symm, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))⟩
    have hz_out : (G.neighborFinset z \ S).card = 1 := by
      rw [card_sdiff, inter_comm, hz_S, card_neighborFinset_eq_degree, hdeg z,
          card_insert_of_notMem (by simp [hcu_ne]), card_singleton]
    obtain ⟨z1, hz1eq⟩ := Finset.card_eq_one.mp hz_out
    have hz1m : z1 ∈ G.neighborFinset z \ S := hz1eq ▸ mem_singleton_self z1
    have hzz1 : G.Adj z z1 := (mem_neighborFinset G z z1).mp (mem_sdiff.mp hz1m).1
    have hz1S : z1 ∉ S := (mem_sdiff.mp hz1m).2
    have hu_eq : G.neighborFinset u = {x, y, z} := by
      have h3 : ({x, y, z} : Finset V) ⊆ G.neighborFinset u := by
        intro w hw; simp only [mem_insert, mem_singleton] at hw
        rcases hw with h | h | h
        · rw [h]; exact (mem_neighborFinset G u x).mpr hux
        · rw [h]; exact (mem_neighborFinset G u y).mpr huy
        · rw [h]; exact (mem_neighborFinset G u z).mpr huz
      have hc3 : ({x, y, z} : Finset V).card = 3 := by simp [hxy_n, hxz_n, hyz_n]
      exact (Finset.eq_of_subset_of_card_le h3 (by rw [card_neighborFinset_eq_degree, hdeg u, hc3])).symm
    have hno_S_R : ∀ r : V, r ∉ S → ∀ s ∈ S, G.Adj r s → (r = x1 ∧ s = x) ∨ (r = y1 ∧ s = y) ∨ (r = z1 ∧ s = z) := by
      intro r hrS s hsS hrs
      rw [hS] at hsS; simp only [mem_insert, mem_singleton] at hsS
      rcases hsS with h | h | h | h | h | h | h
      · rw [h] at hrs; have : r ∈ ({b, c, x} : Finset V) := hT_nbrs.1 ▸ (mem_neighborFinset G a r).mpr hrs.symm
        exact (hrS (hS ▸ by simp only [mem_insert, mem_singleton] at this ⊢; rcases this with h' | h' | h' <;> simp [h'])).elim
      · rw [h] at hrs; have : r ∈ ({a, c, y} : Finset V) := hT_nbrs.2.1 ▸ (mem_neighborFinset G b r).mpr hrs.symm
        exact (hrS (hS ▸ by simp only [mem_insert, mem_singleton] at this ⊢; rcases this with h' | h' | h' <;> simp [h'])).elim
      · rw [h] at hrs; have : r ∈ ({a, b, z} : Finset V) := hT_nbrs.2.2 ▸ (mem_neighborFinset G c r).mpr hrs.symm
        exact (hrS (hS ▸ by simp only [mem_insert, mem_singleton] at this ⊢; rcases this with h' | h' | h' <;> simp [h'])).elim
      · rw [h] at hrs; have : r ∈ G.neighborFinset x \ S := mem_sdiff.mpr ⟨(mem_neighborFinset G x r).mpr hrs.symm, hrS⟩
        rw [hx1eq, mem_singleton] at this; exact Or.inl ⟨this, h⟩
      · rw [h] at hrs; have : r ∈ G.neighborFinset y \ S := mem_sdiff.mpr ⟨(mem_neighborFinset G y r).mpr hrs.symm, hrS⟩
        rw [hy1eq, mem_singleton] at this; exact Or.inr (Or.inl ⟨this, h⟩)
      · rw [h] at hrs; have : r ∈ G.neighborFinset z \ S := mem_sdiff.mpr ⟨(mem_neighborFinset G z r).mpr hrs.symm, hrS⟩
        rw [hz1eq, mem_singleton] at this; exact Or.inr (Or.inr ⟨this, h⟩)
      · rw [h] at hrs; have : r ∈ ({x, y, z} : Finset V) := hu_eq ▸ (mem_neighborFinset G u r).mpr hrs.symm
        exact (hrS (hS ▸ by simp only [mem_insert, mem_singleton] at this ⊢; rcases this with h' | h' | h' <;> simp [h'])).elim
    exact case2a_all_share G (by omega : Fintype.card V ≤ 16) hdeg hno hno4 a b c x y z u hab hbc hca hax hby hcz hux huy huz
      S hS hS_card hS_nodup x1 y1 z1 hx1S hy1S hz1S hxx1 hyy1 hzz1 hno_S_R
  · -- Case 2b!
    have hu_S : G.neighborFinset u ∩ S = {x, y} := by
      ext w; rw [hS]; simp only [mem_inter, mem_neighborFinset, mem_insert, mem_singleton]
      constructor
      · rintro ⟨huw, h | h | h | h | h | h | h⟩
        · rw [h] at huw; have : u ∈ ({b, c, x} : Finset V) := hT_nbrs.1 ▸ (mem_neighborFinset G a u).mpr huw.symm
          exact (hu_not_TX (hTX ▸ by simp only [mem_insert, mem_singleton] at this ⊢; rcases this with h' | h' | h' <;> simp [h'])).elim
        · rw [h] at huw; have : u ∈ ({a, c, y} : Finset V) := hT_nbrs.2.1 ▸ (mem_neighborFinset G b u).mpr huw.symm
          exact (hu_not_TX (hTX ▸ by simp only [mem_insert, mem_singleton] at this ⊢; rcases this with h' | h' | h' <;> simp [h'])).elim
        · rw [h] at huw; have : u ∈ ({a, b, z} : Finset V) := hT_nbrs.2.2 ▸ (mem_neighborFinset G c u).mpr huw.symm
          exact (hu_not_TX (hTX ▸ by simp only [mem_insert, mem_singleton] at this ⊢; rcases this with h' | h' | h' <;> simp [h'])).elim
        · exact Or.inl h
        · exact Or.inr h
        · rw [h] at huw; exact (huz huw).elim
        · rw [h] at huw; exact (huw.ne rfl).elim
      · rintro (h | h)
        · rw [h]; exact ⟨hux, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
        · rw [h]; exact ⟨huy, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩
    have hz_S : G.neighborFinset z ∩ S = {c} := by
      ext w; rw [hS]; simp only [mem_inter, mem_neighborFinset, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hzw, h | h | h | h | h | h | h⟩
        · rw [h] at hzw; exact (hno4 c z a b hcz hzw hab hbc hac_n.symm hbz_n.symm).elim
        · rw [h] at hzw; exact (hno4 c z b a hcz hzw hab.symm hca.symm hbc_n.symm haz_n.symm).elim
        · exact h
        · rw [h] at hzw; exact (hno_X_edge.2.1 hzw.symm).elim
        · rw [h] at hzw; exact (hno_X_edge.2.2 hzw.symm).elim
        · rw [h] at hzw; exact (hzw.ne rfl).elim
        · rw [h] at hzw; exact (huz hzw.symm).elim
      · rintro h; rw [h]; exact ⟨hcz.symm, Or.inr (Or.inr (Or.inl rfl))⟩
    have hu_out : (G.neighborFinset u \ S).card = 1 := by
      rw [card_sdiff, inter_comm, hu_S, card_neighborFinset_eq_degree, hdeg u,
          card_insert_of_notMem (by simp [hxy_n]), card_singleton]
    have hz_out : (G.neighborFinset z \ S).card = 2 := by
      rw [card_sdiff, inter_comm, hz_S, card_neighborFinset_eq_degree, hdeg z, card_singleton]
    obtain ⟨u1, hu1eq⟩ := Finset.card_eq_one.mp hu_out
    obtain ⟨z1, z2, hz1z2, hz_eq⟩ := Finset.card_eq_two.mp hz_out
    have hu1m : u1 ∈ G.neighborFinset u \ S := hu1eq ▸ mem_singleton_self u1
    have hz1m : z1 ∈ G.neighborFinset z \ S := hz_eq ▸ mem_insert_self z1 {z2}
    have hz2m : z2 ∈ G.neighborFinset z \ S := hz_eq ▸ mem_insert_of_mem (mem_singleton_self z2)
    have huu1 : G.Adj u u1 := (mem_neighborFinset G u u1).mp (mem_sdiff.mp hu1m).1
    have hzz1 : G.Adj z z1 := (mem_neighborFinset G z z1).mp (mem_sdiff.mp hz1m).1
    have hzz2 : G.Adj z z2 := (mem_neighborFinset G z z2).mp (mem_sdiff.mp hz2m).1
    have hu1S : u1 ∉ S := (mem_sdiff.mp hu1m).2
    have hz1S : z1 ∉ S := (mem_sdiff.mp hz1m).2
    have hz2S : z2 ∉ S := (mem_sdiff.mp hz2m).2
    have hS_to_R : ∀ r : V, r ∉ S → ∀ s ∈ S, G.Adj r s →
        (r = x1 ∧ s = x) ∨ (r = y1 ∧ s = y) ∨ (r = u1 ∧ s = u) ∨ (r = z1 ∧ s = z) ∨ (r = z2 ∧ s = z) := by
      intro r hrS s hsS hrs
      rw [hS] at hsS; simp only [mem_insert, mem_singleton] at hsS
      rcases hsS with h | h | h | h | h | h | h
      · rw [h] at hrs; have : r ∈ ({b, c, x} : Finset V) := hT_nbrs.1 ▸ (mem_neighborFinset G a r).mpr hrs.symm
        exact (hrS (hS ▸ by simp only [mem_insert, mem_singleton] at this ⊢; rcases this with h' | h' | h' <;> simp [h'])).elim
      · rw [h] at hrs; have : r ∈ ({a, c, y} : Finset V) := hT_nbrs.2.1 ▸ (mem_neighborFinset G b r).mpr hrs.symm
        exact (hrS (hS ▸ by simp only [mem_insert, mem_singleton] at this ⊢; rcases this with h' | h' | h' <;> simp [h'])).elim
      · rw [h] at hrs; have : r ∈ ({a, b, z} : Finset V) := hT_nbrs.2.2 ▸ (mem_neighborFinset G c r).mpr hrs.symm
        exact (hrS (hS ▸ by simp only [mem_insert, mem_singleton] at this ⊢; rcases this with h' | h' | h' <;> simp [h'])).elim
      · rw [h] at hrs; have : r ∈ G.neighborFinset x \ S := mem_sdiff.mpr ⟨(mem_neighborFinset G x r).mpr hrs.symm, hrS⟩
        rw [hx1eq, mem_singleton] at this; exact Or.inl ⟨this, h⟩
      · rw [h] at hrs; have : r ∈ G.neighborFinset y \ S := mem_sdiff.mpr ⟨(mem_neighborFinset G y r).mpr hrs.symm, hrS⟩
        rw [hy1eq, mem_singleton] at this; exact Or.inr (Or.inl ⟨this, h⟩)
      · rw [h] at hrs; have : r ∈ G.neighborFinset z \ S := mem_sdiff.mpr ⟨(mem_neighborFinset G z r).mpr hrs.symm, hrS⟩
        rw [hz_eq] at this; simp only [mem_insert, mem_singleton] at this
        rcases this with h' | h'
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h', h⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h', h⟩)))
      · rw [h] at hrs; have : r ∈ G.neighborFinset u \ S := mem_sdiff.mpr ⟨(mem_neighborFinset G u r).mpr hrs.symm, hrS⟩
        rw [hu1eq, mem_singleton] at this; exact Or.inr (Or.inr (Or.inl ⟨this, h⟩))
    exact case2b_main G hcard10 hcard14 hdeg h2conn hno hno4 a b c x y z u hab hbc hca hax hby hcz hux huy huz
      S hS hS_card hS_nodup x1 y1 u1 z1 z2 hx1S hy1S hu1S hz1S hz2S hxx1 hyy1 huu1 hzz1 hzz2 hz1z2 hS_to_R


-- === Triangle-free branch (Leaf A) ===

private lemma sum_inter_comm {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) :
    ∑ x ∈ S, (G.neighborFinset x ∩ T).card = ∑ y ∈ T, (G.neighborFinset y ∩ S).card := by
  calc ∑ x ∈ S, (G.neighborFinset x ∩ T).card
      = ∑ x ∈ S, ∑ y ∈ T, if G.Adj x y then 1 else 0 := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext y; simp [mem_neighborFinset, and_comm]
    _ = ∑ y ∈ T, ∑ x ∈ S, if G.Adj x y then 1 else 0 := Finset.sum_comm
    _ = ∑ y ∈ T, (G.neighborFinset y ∩ S).card := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext x; simp [mem_neighborFinset, adj_comm, and_comm]

-- Helper: extract 2 elements from a Finset of card 2
private lemma extract_two {V : Type} [DecidableEq V] {S : Finset V} (hS : S.card = 2) :
    ∃ a b : V, a ≠ b ∧ S = {a, b} :=
  Finset.card_eq_two.mp hS

-- Helper: Fin 5 distinctness / adjacency facts
private lemma fin5_adj_or_nonadj (i j : Fin 5) (hij : i ≠ j) :
    (j = i + 1 ∨ j = i + 4) ∨ (j = i + 2 ∨ j = i + 3) := by
  fin_cases i <;> fin_cases j <;> simp_all

-- Helper: two distinct non-adjacent pairs in Fin 5 always have a non-adjacent cross pair
private lemma fin5_two_pairs_nonadj (i j : Fin 5) (hij : ({i, i + 2} : Finset (Fin 5)) ≠ {j, j + 2}) :
    ∃ a ∈ ({i, i + 2} : Finset (Fin 5)), ∃ b ∈ ({j, j + 2} : Finset (Fin 5)),
      b = a + 2 ∨ b = a + 3 := by
  revert hij; fin_cases i <;> fin_cases j <;> decide

-- Helper: two distinct non-adjacent pairs in Fin 5 always have an adjacent cross pair
private lemma fin5_two_pairs_adj (i j : Fin 5) (hij : ({i, i + 2} : Finset (Fin 5)) ≠ {j, j + 2}) :
    ∃ a ∈ ({i, i + 2} : Finset (Fin 5)), ∃ b ∈ ({j, j + 2} : Finset (Fin 5)),
      b = a + 1 ∨ b = a + 4 := by
  revert hij; fin_cases i <;> fin_cases j <;> decide

-- Helper: no 3 vertices in Fin 5 are pairwise adjacent
private lemma fin5_no_triangle (i j k : Fin 5)
    (hij : j = i + 1 ∨ j = i + 4)
    (hjk : k = j + 1 ∨ k = j + 4)
    (hik : k = i + 1 ∨ k = i + 4) : False := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all


private lemma no_c5_of_no_fin5 {V : Type} {G : SimpleGraph V}
    (hno5 : ¬ ∃ v : Fin 5 → V, Function.Injective v ∧ ∀ i : Fin 5, G.Adj (v i) (v (i + 1)))
    {a b c d e : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hde : G.Adj d e) (hea : G.Adj e a)
    (hnd : ([a, b, c, d, e] : List V).Nodup) : False := by
  apply hno5
  let f : Fin 5 → V := fun i => match i with | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e
  refine ⟨f, ?_, ?_⟩
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true] at hnd
    rcases hnd with ⟨⟨h12, h13, h14, h15⟩, ⟨h23, h24, h25⟩, ⟨h34, h35⟩, h45⟩
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [f] at hij <;>
      first | rfl | exact (h12 hij).elim | exact (h12 hij.symm).elim | exact (h13 hij).elim | exact (h13 hij.symm).elim
            | exact (h14 hij).elim | exact (h14 hij.symm).elim | exact (h15 hij).elim | exact (h15 hij.symm).elim
            | exact (h23 hij).elim | exact (h23 hij.symm).elim | exact (h24 hij).elim | exact (h24 hij.symm).elim
            | exact (h25 hij).elim | exact (h25 hij.symm).elim | exact (h34 hij).elim | exact (h34 hij.symm).elim
            | exact (h35 hij).elim | exact (h35 hij.symm).elim | exact (h45 hij).elim | exact (h45 hij.symm).elim
  · intro i; fin_cases i <;> simp [f, hab, hbc, hcd, hde, hea]

private lemma girth6_pair_ge2 {V : Type} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj]
    (hdeg : ∀ x, G.degree x = 3)
    (hno : ¬ ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (R : Finset V)
    (root r0 r1 q : V) (Q0 Q1 P : Finset V)
    (hrr0 : G.Adj root r0) (hrr1 : G.Adj root r1) (hr01 : r0 ≠ r1)
    (hPcard : P.card = 2)
    (hqP : ∀ p ∈ P, G.Adj q p)
    (hr0Q0 : ∀ c ∈ Q0, G.Adj r0 c) (hr1Q1 : ∀ c ∈ Q1, G.Adj r1 c)
    (hQ01 : Disjoint Q0 Q1)
    (hsub : ∀ p ∈ P, (G.neighborFinset p).erase q ⊆ Q0 ∪ Q1 ∪ R)
    (hPnb : ∀ p ∈ P, p ∉ ({root, r0, r1, q} : Finset V))
    (hQnb : ∀ c ∈ Q0 ∪ Q1, c ∉ ({root, r0, r1, q} : Finset V))
    (hPQ : Disjoint P (Q0 ∪ Q1))
    (hne' : root ≠ q ∧ r0 ≠ q ∧ r1 ≠ q ∧ r0 ≠ root ∧ r1 ≠ root) :
    2 ≤ ∑ p ∈ P, (G.neighborFinset p ∩ R).card := by
  have hno4 : ∀ a b c d : V, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → a ≠ c → b ≠ d → False :=
    fun _ _ _ _ => no_c4_of_no_pow2_cycle hno
  obtain ⟨p1, p2, hp12, hPeq⟩ := extract_two hPcard
  have hp1P : p1 ∈ P := hPeq ▸ mem_insert_self p1 {p2}
  have hp2P : p2 ∈ P := hPeq ▸ mem_insert_of_mem (mem_singleton_self p2)
  have hle1_Q0 : ∀ p ∈ P, (G.neighborFinset p ∩ Q0).card ≤ 1 := by
    intro p hp; rw [Finset.card_le_one]; intro x hx y hy; by_contra hxy
    exact hno4 p x r0 y ((mem_neighborFinset G p x).mp (mem_inter.mp hx).1)
      (hr0Q0 x (mem_inter.mp hx).2).symm (hr0Q0 y (mem_inter.mp hy).2)
      ((mem_neighborFinset G p y).mp (mem_inter.mp hy).1).symm
      (fun h => hPnb p hp (by simp [h])) hxy
  have hle1_Q1 : ∀ p ∈ P, (G.neighborFinset p ∩ Q1).card ≤ 1 := by
    intro p hp; rw [Finset.card_le_one]; intro x hx y hy; by_contra hxy
    exact hno4 p x r1 y ((mem_neighborFinset G p x).mp (mem_inter.mp hx).1)
      (hr1Q1 x (mem_inter.mp hx).2).symm (hr1Q1 y (mem_inter.mp hy).2)
      ((mem_neighborFinset G p y).mp (mem_inter.mp hy).1).symm
      (fun h => hPnb p hp (by simp [h])) hxy
  have hno_cross : ∀ (pa pb : V), pa ∈ P → pb ∈ P → pa ≠ pb →
      ¬ ((G.neighborFinset pa ∩ Q0).Nonempty ∧ (G.neighborFinset pb ∩ Q1).Nonempty) := by
    intro pa pb hpa hpb hpab ⟨⟨c0, hc0⟩, ⟨c1, hc1⟩⟩
    have hc0Q : c0 ∈ Q0 ∪ Q1 := mem_union_left Q1 (mem_inter.mp hc0).2
    have hc1Q : c1 ∈ Q0 ∪ Q1 := mem_union_right Q0 (mem_inter.mp hc1).2
    have hc01 : c0 ≠ c1 := fun h => Finset.disjoint_left.mp hQ01 (mem_inter.mp hc0).2 (h ▸ (mem_inter.mp hc1).2)
    have hpanb := hPnb pa hpa; have hpbnb := hPnb pb hpb
    have hc0nb := hQnb c0 hc0Q; have hc1nb := hQnb c1 hc1Q
    simp only [mem_insert, mem_singleton, not_or] at hpanb hpbnb hc0nb hc1nb
    have hpa_c0 : pa ≠ c0 := fun h => Finset.disjoint_left.mp hPQ hpa (h ▸ hc0Q)
    have hpa_c1 : pa ≠ c1 := fun h => Finset.disjoint_left.mp hPQ hpa (h ▸ hc1Q)
    have hpb_c0 : pb ≠ c0 := fun h => Finset.disjoint_left.mp hPQ hpb (h ▸ hc0Q)
    have hpb_c1 : pb ≠ c1 := fun h => Finset.disjoint_left.mp hPQ hpb (h ▸ hc1Q)
    exact no_c8_of_no_pow2_cycle hno
      hrr0 (hr0Q0 c0 (mem_inter.mp hc0).2)
      ((mem_neighborFinset G pa c0).mp (mem_inter.mp hc0).1).symm
      (hqP pa hpa).symm (hqP pb hpb)
      ((mem_neighborFinset G pb c1).mp (mem_inter.mp hc1).1)
      (hr1Q1 c1 (mem_inter.mp hc1).2).symm hrr1.symm
      (by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
        refine ⟨⟨hne'.2.2.2.1.symm, Ne.symm hc0nb.1, Ne.symm hpanb.1, hne'.1, Ne.symm hpbnb.1, Ne.symm hc1nb.1, hne'.2.2.2.2.symm⟩,
          ⟨Ne.symm hc0nb.2.1, Ne.symm hpanb.2.1, hne'.2.1, Ne.symm hpbnb.2.1, Ne.symm hc1nb.2.1, hr01⟩,
          ⟨hpa_c0.symm, hc0nb.2.2.2, hpb_c0.symm, hc01, hc0nb.2.2.1⟩,
          ⟨hpanb.2.2.2, hpab, hpa_c1, hpanb.2.2.1⟩,
          ⟨Ne.symm hpbnb.2.2.2, Ne.symm hc1nb.2.2.2, hne'.2.2.1.symm⟩,
          ⟨hpb_c1, hpbnb.2.2.1⟩, hc1nb.2.2.1⟩)
  have hsplit : ∀ p ∈ P,
      2 ≤ (G.neighborFinset p ∩ Q0).card + (G.neighborFinset p ∩ Q1).card +
          (G.neighborFinset p ∩ R).card := by
    intro p hp
    have hcard2 : ((G.neighborFinset p).erase q).card = 2 := by
      rw [card_erase_of_mem ((mem_neighborFinset G p q).mpr (hqP p hp).symm),
        card_neighborFinset_eq_degree, hdeg p]
    have hsub' : (G.neighborFinset p).erase q ⊆
        (G.neighborFinset p ∩ Q0) ∪ (G.neighborFinset p ∩ Q1) ∪ (G.neighborFinset p ∩ R) := by
      intro z hz
      have hzN : z ∈ G.neighborFinset p := mem_of_mem_erase hz
      have hzU := hsub p hp hz
      simp only [mem_union, mem_inter] at hzU ⊢
      tauto
    have hle := Finset.card_le_card hsub'
    have h1 := Finset.card_union_le ((G.neighborFinset p ∩ Q0) ∪ (G.neighborFinset p ∩ Q1)) (G.neighborFinset p ∩ R)
    have h2 := Finset.card_union_le (G.neighborFinset p ∩ Q0) (G.neighborFinset p ∩ Q1)
    omega
  rw [hPeq, Finset.sum_pair hp12]
  have hs1 := hsplit p1 hp1P; have hs2 := hsplit p2 hp2P
  have h10 := hle1_Q0 p1 hp1P; have h11 := hle1_Q1 p1 hp1P
  have h20 := hle1_Q0 p2 hp2P; have h21 := hle1_Q1 p2 hp2P
  have hnc1 := hno_cross p1 p2 hp1P hp2P hp12
  have hnc2 := hno_cross p2 p1 hp2P hp1P hp12.symm
  have hne_iff : ∀ S : Finset V, S.Nonempty ↔ 0 < S.card := fun S => Finset.card_pos.symm
  rw [hne_iff, hne_iff] at hnc1 hnc2
  omega

-- Case 1: Girth >= 6 (no 5-cycle) on <= 16 vertices
private lemma girth6_no_edge_side {V : Type} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj]
    (htri : ¬ ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a)
    (hno5' : ∀ a b c d e : V, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d e → G.Adj e a →
      ([a, b, c, d, e] : List V).Nodup → False)
    (u a1 a2 : V) (Base C0 C1 : Finset V)
    (hC0 : C0 = (G.neighborFinset a1).erase u) (hC1 : C1 = (G.neighborFinset a2).erase u)
    (hua1 : G.Adj u a1) (hua2 : G.Adj u a2) (ha12 : a1 ≠ a2)
    (hBase_sub : ({u, a1, a2} : Finset V) ⊆ Base)
    (hBase_disj : Disjoint Base (C0 ∪ C1)) :
    ∀ x ∈ C0 ∪ C1, ∀ y ∈ C0 ∪ C1, ¬ G.Adj x y := by
  intro x hx y hy hxy
  have ha1u : a1 ≠ u := hua1.ne.symm
  have ha2u : a2 ≠ u := hua2.ne.symm
  rcases mem_union.mp hx with hx0 | hx1 <;> rcases mem_union.mp hy with hy0 | hy1
  · rw [hC0] at hx0 hy0
    exact htri ⟨a1, x, y, (mem_neighborFinset G a1 x).mp (mem_of_mem_erase hx0), hxy,
      ((mem_neighborFinset G a1 y).mp (mem_of_mem_erase hy0)).symm⟩
  · have hxn : x ∉ Base := Finset.disjoint_right.mp hBase_disj hx
    have hyn : y ∉ Base := Finset.disjoint_right.mp hBase_disj hy
    rw [hC0] at hx0; rw [hC1] at hy1
    exact hno5' u a1 x y a2 hua1 ((mem_neighborFinset G a1 x).mp (mem_of_mem_erase hx0))
      hxy ((mem_neighborFinset G a2 y).mp (mem_of_mem_erase hy1)).symm hua2.symm
      (by simp [ha1u.symm, ha2u.symm, ha12, hxy.ne,
        (show u ≠ x from fun h => hxn (hBase_sub (by simp [h]))),
        (show u ≠ y from fun h => hyn (hBase_sub (by simp [h]))),
        (show a1 ≠ x from fun h => hxn (hBase_sub (by simp [h]))),
        (show a1 ≠ y from fun h => hyn (hBase_sub (by simp [h]))),
        (show x ≠ a2 from fun h => hxn (hBase_sub (by simp [h]))),
        (show y ≠ a2 from fun h => hyn (hBase_sub (by simp [h])))])
  · have hxn : x ∉ Base := Finset.disjoint_right.mp hBase_disj hx
    have hyn : y ∉ Base := Finset.disjoint_right.mp hBase_disj hy
    rw [hC1] at hx1; rw [hC0] at hy0
    exact hno5' u a2 x y a1 hua2 ((mem_neighborFinset G a2 x).mp (mem_of_mem_erase hx1))
      hxy ((mem_neighborFinset G a1 y).mp (mem_of_mem_erase hy0)).symm hua1.symm
      (by simp [ha1u.symm, ha2u.symm, ha12.symm, hxy.ne,
        (show u ≠ x from fun h => hxn (hBase_sub (by simp [h]))),
        (show u ≠ y from fun h => hyn (hBase_sub (by simp [h]))),
        (show a2 ≠ x from fun h => hxn (hBase_sub (by simp [h]))),
        (show a2 ≠ y from fun h => hyn (hBase_sub (by simp [h]))),
        (show x ≠ a1 from fun h => hxn (hBase_sub (by simp [h]))),
        (show y ≠ a1 from fun h => hyn (hBase_sub (by simp [h])))])
  · rw [hC1] at hx1 hy1
    exact htri ⟨a2, x, y, (mem_neighborFinset G a2 x).mp (mem_of_mem_erase hx1), hxy,
      ((mem_neighborFinset G a2 y).mp (mem_of_mem_erase hy1)).symm⟩

private lemma girth6_nbr_sub {V : Type} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj]
    (htri : ¬ ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a)
    (hno4 : ∀ a b c d : V, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → a ≠ c → b ≠ d → False)
    (hno5' : ∀ a b c d e : V, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d e → G.Adj e a →
      ([a, b, c, d, e] : List V).Nodup → False)
    (u v a1 a2 b1 b2 : V) (Base C0 C1 D0 D1 B14 R : Finset V)
    (huv : G.Adj u v) (hua1 : G.Adj u a1) (hua2 : G.Adj u a2)
    (hvb1 : G.Adj v b1) (hvb2 : G.Adj v b2)
    (hb12 : b1 ≠ b2) (hb1u : b1 ≠ u) (hb2u : b2 ≠ u)
    (ha1v : a1 ≠ v) (ha2v : a2 ≠ v) (ha1u : a1 ≠ u) (ha2u : a2 ≠ u)
    (hA_disj_B : ∀ a ∈ ({a1, a2} : Finset V), ∀ b ∈ ({b1, b2} : Finset V), a ≠ b)
    (hBase_eq : Base = {u, v, a1, a2, b1, b2})
    (hD0 : D0 = (G.neighborFinset b1).erase v) (hD1 : D1 = (G.neighborFinset b2).erase v)
    (hB14_eq : B14 = Base ∪ (C0 ∪ C1) ∪ (D0 ∪ D1))
    (hR_eq : R = Finset.univ \ B14)
    (hBase_disj_D : Disjoint Base (D0 ∪ D1))
    (hno_edge_D : ∀ x ∈ D0 ∪ D1, ∀ y ∈ D0 ∪ D1, ¬ G.Adj x y) :
    ∀ b ∈ ({b1, b2} : Finset V), ∀ d ∈ (G.neighborFinset b).erase v,
      (G.neighborFinset d).erase b ⊆ C0 ∪ C1 ∪ R := by
  intro b hb d hd z hz
  have hdz : G.Adj d z := (mem_neighborFinset G d z).mp (mem_of_mem_erase hz)
  have hzb : z ≠ b := (mem_erase.mp hz).1
  have hdD : d ∈ D0 ∪ D1 := by
    rcases mem_insert.mp hb with hbEq | h
    · rw [hbEq] at hd; exact mem_union_left D1 (hD0 ▸ hd)
    · rw [mem_singleton.mp h] at hd; exact mem_union_right D0 (hD1 ▸ hd)
  by_cases hzB14 : z ∈ B14
  · have hz_not_D : z ∉ D0 ∪ D1 := fun hzD => hno_edge_D d hdD z hzD hdz
    have hz_not_Base : z ∉ Base := by
      intro hzBase
      have hvb : G.Adj v b := by rcases mem_insert.mp hb with hbEq | h; rw [hbEq]; exact hvb1; rw [mem_singleton.mp h]; exact hvb2
      have hbd : G.Adj b d := (mem_neighborFinset G b d).mp (mem_of_mem_erase hd)
      have hdn : d ∉ Base := Finset.disjoint_right.mp hBase_disj_D hdD
      have hbu : b ≠ u := by rcases mem_insert.mp hb with hbEq | h; rw [hbEq]; exact hb1u; rw [mem_singleton.mp h]; exact hb2u
      rw [hBase_eq] at hzBase
      simp only [mem_insert, mem_singleton] at hzBase
      rcases hzBase with hzEq | hzEq | hzEq | hzEq | hzEq | hzEq <;> rw [hzEq] at hdz hzb
      · exact hno4 v b d u hvb hbd hdz huv (fun h => hdn (hBase_eq ▸ by simp [h])) hbu
      · exact htri ⟨v, b, d, hvb, hbd, hdz⟩
      · exact hno5' v b d a1 u hvb hbd hdz hua1.symm huv
          (by simp [hvb.ne, ha1v.symm, huv.ne.symm, hbd.ne, hbu, ha1u,
            (show v ≠ d from fun h => hdn (hBase_eq ▸ by simp [h])),
            (show b ≠ a1 from (hA_disj_B a1 (by simp) b hb).symm),
            (show d ≠ a1 from fun h => hdn (hBase_eq ▸ by simp [h])),
            (show d ≠ u from fun h => hdn (hBase_eq ▸ by simp [h]))])
      · exact hno5' v b d a2 u hvb hbd hdz hua2.symm huv
          (by simp [hvb.ne, ha2v.symm, huv.ne.symm, hbd.ne, hbu, ha2u,
            (show v ≠ d from fun h => hdn (hBase_eq ▸ by simp [h])),
            (show b ≠ a2 from (hA_disj_B a2 (by simp) b hb).symm),
            (show d ≠ a2 from fun h => hdn (hBase_eq ▸ by simp [h])),
            (show d ≠ u from fun h => hdn (hBase_eq ▸ by simp [h]))])
      · rcases mem_insert.mp hb with hbEq | h
        · exact hzb hbEq.symm
        · rw [mem_singleton.mp h] at hvb hbd
          exact hno4 v b2 d b1 hvb hbd hdz hvb1.symm (fun h => hdn (hBase_eq ▸ by simp [h])) hb12.symm
      · rcases mem_insert.mp hb with hbEq | h
        · rw [hbEq] at hvb hbd
          exact hno4 v b1 d b2 hvb hbd hdz hvb2.symm (fun h => hdn (hBase_eq ▸ by simp [h])) hb12
        · exact hzb (mem_singleton.mp h).symm
    have hzC : z ∈ C0 ∪ C1 := by
      rw [hB14_eq] at hzB14; simp only [mem_union] at hzB14 hz_not_D ⊢; tauto
    exact mem_union_left R hzC
  · exact mem_union_right (C0 ∪ C1) (hR_eq ▸ mem_sdiff.mpr ⟨mem_univ z, hzB14⟩)

private lemma girth6_finish {V : Type} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj]
    (hdeg : ∀ x, G.degree x = 3)
    (htri : ¬ ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a)
    (hno : ¬ ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hno4 : ∀ a b c d : V, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → a ≠ c → b ≠ d → False)
    (hno5' : ∀ a b c d e : V, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d e → G.Adj e a →
      ([a, b, c, d, e] : List V).Nodup → False)
    (u v a1 a2 b1 b2 : V) (Base C0 C1 D0 D1 B14 R : Finset V)
    (huv : G.Adj u v) (hua1 : G.Adj u a1) (hua2 : G.Adj u a2)
    (hvb1 : G.Adj v b1) (hvb2 : G.Adj v b2)
    (ha12 : a1 ≠ a2) (hb12 : b1 ≠ b2)
    (ha1_ne_u : a1 ≠ u) (ha2_ne_u : a2 ≠ u) (ha1_ne_v : a1 ≠ v) (ha2_ne_v : a2 ≠ v)
    (hb1_ne_v : b1 ≠ v) (hb2_ne_v : b2 ≠ v) (hb1_ne_u : b1 ≠ u) (hb2_ne_u : b2 ≠ u)
    (hA_disj_B : ∀ a ∈ ({a1, a2} : Finset V), ∀ b ∈ ({b1, b2} : Finset V), a ≠ b)
    (ha1_ne_b1 : a1 ≠ b1) (ha1_ne_b2 : a1 ≠ b2) (ha2_ne_b1 : a2 ≠ b1) (ha2_ne_b2 : a2 ≠ b2)
    (hBase_def : Base = {u, v, a1, a2, b1, b2})
    (hC0_def : C0 = (G.neighborFinset a1).erase u) (hC1_def : C1 = (G.neighborFinset a2).erase u)
    (hD0_def : D0 = (G.neighborFinset b1).erase v) (hD1_def : D1 = (G.neighborFinset b2).erase v)
    (hB14_def : B14 = Base ∪ (C0 ∪ C1) ∪ (D0 ∪ D1)) (hR_def : R = Finset.univ \ B14)
    (hC0_card : C0.card = 2) (hC1_card : C1.card = 2) (hD0_card : D0.card = 2) (hD1_card : D1.card = 2)
    (hC0_disj_C1 : Disjoint C0 C1) (hD0_disj_D1 : Disjoint D0 D1)
    (hBase_disj_C : Disjoint Base (C0 ∪ C1)) (hBase_disj_D : Disjoint Base (D0 ∪ D1))
    (hCset_disj_Dset : Disjoint (C0 ∪ C1) (D0 ∪ D1))
    (hR_card : R.card ≤ 2) : False := by
  have huB : u ∈ Base := by rw [hBase_def]; simp
  have hvB : v ∈ Base := by rw [hBase_def]; simp
  have ha1B : a1 ∈ Base := by rw [hBase_def]; simp
  have ha2B : a2 ∈ Base := by rw [hBase_def]; simp
  have hb1B : b1 ∈ Base := by rw [hBase_def]; simp
  have hb2B : b2 ∈ Base := by rw [hBase_def]; simp
  have hno_edge_C : ∀ x ∈ C0 ∪ C1, ∀ y ∈ C0 ∪ C1, ¬ G.Adj x y :=
    girth6_no_edge_side G htri hno5' u a1 a2 Base C0 C1 hC0_def hC1_def hua1 hua2 ha12
      (by intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl; exact huB; exact ha1B; exact ha2B)
      hBase_disj_C
  have hno_edge_D : ∀ x ∈ D0 ∪ D1, ∀ y ∈ D0 ∪ D1, ¬ G.Adj x y :=
    girth6_no_edge_side G htri hno5' v b1 b2 Base D0 D1 hD0_def hD1_def hvb1 hvb2 hb12
      (by intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl; exact hvB; exact hb1B; exact hb2B)
      hBase_disj_D
  have hBase_swap : Base = {v, u, b1, b2, a1, a2} := by
    rw [hBase_def]; ext z; simp only [mem_insert, mem_singleton]
    constructor <;> (rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp)
  have hB14_swap : B14 = Base ∪ (D0 ∪ D1) ∪ (C0 ∪ C1) := by
    rw [hB14_def, union_assoc, union_comm (C0 ∪ C1) (D0 ∪ D1), ← union_assoc]
  have hD_nbr_sub : ∀ b ∈ ({b1, b2} : Finset V), ∀ d ∈ (G.neighborFinset b).erase v,
      (G.neighborFinset d).erase b ⊆ (C0 ∪ C1) ∪ R :=
    girth6_nbr_sub G htri hno4 hno5' u v a1 a2 b1 b2 Base C0 C1 D0 D1 B14 R
    huv hua1 hua2 hvb1 hvb2 hb12 hb1_ne_u hb2_ne_u ha1_ne_v ha2_ne_v ha1_ne_u ha2_ne_u
    hA_disj_B hBase_def hD0_def hD1_def hB14_def hR_def hBase_disj_D hno_edge_D
  have hC_nbr_sub : ∀ a ∈ ({a1, a2} : Finset V), ∀ c ∈ (G.neighborFinset a).erase u,
      (G.neighborFinset c).erase a ⊆ (D0 ∪ D1) ∪ R :=
    girth6_nbr_sub G htri hno4 hno5' v u b1 b2 a1 a2 Base D0 D1 C0 C1 B14 R
    huv.symm hvb1 hvb2 hua1 hua2 ha12 ha1_ne_v ha2_ne_v hb1_ne_u hb2_ne_u hb1_ne_v hb2_ne_v
    (fun b hb a ha => (hA_disj_B a ha b hb).symm) hBase_swap hC0_def hC1_def hB14_swap
    hR_def hBase_disj_C hno_edge_C
  have hmem4_D0 : ∀ z ∈ ({u, a1, a2, b1} : Finset V), z ∈ Base := by
    intro z hz; simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl; exact huB; exact ha1B; exact ha2B; exact hb1B
  have hmem4_D1 : ∀ z ∈ ({u, a1, a2, b2} : Finset V), z ∈ Base := by
    intro z hz; simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl; exact huB; exact ha1B; exact ha2B; exact hb2B
  have hmem4_C0 : ∀ z ∈ ({v, b1, b2, a1} : Finset V), z ∈ Base := by
    intro z hz; simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl; exact hvB; exact hb1B; exact hb2B; exact ha1B
  have hmem4_C1 : ∀ z ∈ ({v, b1, b2, a2} : Finset V), z ∈ Base := by
    intro z hz; simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl; exact hvB; exact hb1B; exact hb2B; exact ha2B
  have hD0_ge2 : 2 ≤ ∑ p ∈ D0, (G.neighborFinset p ∩ R).card :=
    girth6_pair_ge2 G hdeg hno R u a1 a2 b1 C0 C1 D0 hua1 hua2 ha12 hD0_card
      (fun p hp => (mem_neighborFinset G b1 p).mp (mem_of_mem_erase (hD0_def ▸ hp)))
      (fun c hc => (mem_neighborFinset G a1 c).mp (mem_of_mem_erase (hC0_def ▸ hc)))
      (fun c hc => (mem_neighborFinset G a2 c).mp (mem_of_mem_erase (hC1_def ▸ hc)))
      hC0_disj_C1 (fun p hp => hD_nbr_sub b1 (mem_insert_self b1 {b2}) p (hD0_def ▸ hp))
      (fun p hp hmem => Finset.disjoint_right.mp hBase_disj_D (mem_union_left D1 hp) (hmem4_D0 p hmem))
      (fun c hc hmem => Finset.disjoint_right.mp hBase_disj_C hc (hmem4_D0 c hmem))
      (hCset_disj_Dset.symm.mono_left (subset_union_left (s₂ := D1)))
      ⟨hb1_ne_u.symm, ha1_ne_b1, ha2_ne_b1, ha1_ne_u, ha2_ne_u⟩
  have hD1_ge2 : 2 ≤ ∑ p ∈ D1, (G.neighborFinset p ∩ R).card :=
    girth6_pair_ge2 G hdeg hno R u a1 a2 b2 C0 C1 D1 hua1 hua2 ha12 hD1_card
      (fun p hp => (mem_neighborFinset G b2 p).mp (mem_of_mem_erase (hD1_def ▸ hp)))
      (fun c hc => (mem_neighborFinset G a1 c).mp (mem_of_mem_erase (hC0_def ▸ hc)))
      (fun c hc => (mem_neighborFinset G a2 c).mp (mem_of_mem_erase (hC1_def ▸ hc)))
      hC0_disj_C1 (fun p hp => hD_nbr_sub b2 (mem_insert_of_mem (mem_singleton_self b2)) p (hD1_def ▸ hp))
      (fun p hp hmem => Finset.disjoint_right.mp hBase_disj_D (mem_union_right D0 hp) (hmem4_D1 p hmem))
      (fun c hc hmem => Finset.disjoint_right.mp hBase_disj_C hc (hmem4_D1 c hmem))
      (hCset_disj_Dset.symm.mono_left (subset_union_right (s₁ := D0)))
      ⟨hb2_ne_u.symm, ha1_ne_b2, ha2_ne_b2, ha1_ne_u, ha2_ne_u⟩
  have hC0_ge2 : 2 ≤ ∑ p ∈ C0, (G.neighborFinset p ∩ R).card :=
    girth6_pair_ge2 G hdeg hno R v b1 b2 a1 D0 D1 C0 hvb1 hvb2 hb12 hC0_card
      (fun p hp => (mem_neighborFinset G a1 p).mp (mem_of_mem_erase (hC0_def ▸ hp)))
      (fun c hc => (mem_neighborFinset G b1 c).mp (mem_of_mem_erase (hD0_def ▸ hc)))
      (fun c hc => (mem_neighborFinset G b2 c).mp (mem_of_mem_erase (hD1_def ▸ hc)))
      hD0_disj_D1 (fun p hp => hC_nbr_sub a1 (mem_insert_self a1 {a2}) p (hC0_def ▸ hp))
      (fun p hp hmem => Finset.disjoint_right.mp hBase_disj_C (mem_union_left C1 hp) (hmem4_C0 p hmem))
      (fun c hc hmem => Finset.disjoint_right.mp hBase_disj_D hc (hmem4_C0 c hmem))
      (hCset_disj_Dset.mono_left (subset_union_left (s₂ := C1)))
      ⟨ha1_ne_v.symm, ha1_ne_b1.symm, ha1_ne_b2.symm, hb1_ne_v, hb2_ne_v⟩
  have hC1_ge2 : 2 ≤ ∑ p ∈ C1, (G.neighborFinset p ∩ R).card :=
    girth6_pair_ge2 G hdeg hno R v b1 b2 a2 D0 D1 C1 hvb1 hvb2 hb12 hC1_card
      (fun p hp => (mem_neighborFinset G a2 p).mp (mem_of_mem_erase (hC1_def ▸ hp)))
      (fun c hc => (mem_neighborFinset G b1 c).mp (mem_of_mem_erase (hD0_def ▸ hc)))
      (fun c hc => (mem_neighborFinset G b2 c).mp (mem_of_mem_erase (hD1_def ▸ hc)))
      hD0_disj_D1 (fun p hp => hC_nbr_sub a2 (mem_insert_of_mem (mem_singleton_self a2)) p (hC1_def ▸ hp))
      (fun p hp hmem => Finset.disjoint_right.mp hBase_disj_C (mem_union_right C0 hp) (hmem4_C1 p hmem))
      (fun c hc hmem => Finset.disjoint_right.mp hBase_disj_D hc (hmem4_C1 c hmem))
      (hCset_disj_Dset.mono_left (subset_union_right (s₁ := C0)))
      ⟨ha2_ne_v.symm, ha2_ne_b1.symm, ha2_ne_b2.symm, hb1_ne_v, hb2_ne_v⟩
  have hge8 : 8 ≤ ∑ z ∈ (C0 ∪ C1) ∪ (D0 ∪ D1), (G.neighborFinset z ∩ R).card := by
    rw [Finset.sum_union hCset_disj_Dset, Finset.sum_union hC0_disj_C1, Finset.sum_union hD0_disj_D1]
    omega
  have hle6 : ∑ z ∈ (C0 ∪ C1) ∪ (D0 ∪ D1), (G.neighborFinset z ∩ R).card ≤ 6 := by
    rw [sum_inter_comm G ((C0 ∪ C1) ∪ (D0 ∪ D1)) R]
    calc ∑ r ∈ R, (G.neighborFinset r ∩ ((C0 ∪ C1) ∪ (D0 ∪ D1))).card
        ≤ ∑ r ∈ R, (G.neighborFinset r).card := Finset.sum_le_sum fun r _ => Finset.card_le_card inter_subset_left
      _ = ∑ _r ∈ R, 3 := Finset.sum_congr rfl fun r _ => by rw [card_neighborFinset_eq_degree, hdeg r]
      _ = 3 * R.card := by simp only [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ 6 := by omega
  omega

private lemma girth6_impossible {V : Type} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj]
    (hcard16 : Fintype.card V ≤ 16) (hne : Nonempty V) (hdeg : ∀ x, G.degree x = 3)
    (htri : ¬ ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a)
    (hno : ¬ ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hno5 : ¬ ∃ v : Fin 5 → V, Function.Injective v ∧ ∀ i : Fin 5, G.Adj (v i) (v (i + 1))) :
    False := by
  have hno4 : ∀ a b c d : V, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → a ≠ c → b ≠ d → False :=
    fun _ _ _ _ => no_c4_of_no_pow2_cycle hno
  have hno5' : ∀ a b c d e : V, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d e → G.Adj e a →
      ([a, b, c, d, e] : List V).Nodup → False :=
    fun _ _ _ _ _ => no_c5_of_no_fin5 hno5
  obtain ⟨u⟩ := hne
  have hu_pos : 0 < (G.neighborFinset u).card := by rw [card_neighborFinset_eq_degree, hdeg u]; omega
  obtain ⟨v, hvNu⟩ := Finset.card_pos.mp hu_pos
  have huv : G.Adj u v := (mem_neighborFinset G u v).mp hvNu
  have hAu_card : ((G.neighborFinset u).erase v).card = 2 := by
    rw [card_erase_of_mem hvNu, card_neighborFinset_eq_degree, hdeg u]
  have hBv_card : ((G.neighborFinset v).erase u).card = 2 := by
    rw [card_erase_of_mem ((mem_neighborFinset G v u).mpr huv.symm), card_neighborFinset_eq_degree, hdeg v]
  obtain ⟨a1, a2, ha12, hAeq⟩ := extract_two hAu_card
  obtain ⟨b1, b2, hb12, hBeq⟩ := extract_two hBv_card
  have ha1_mem : a1 ∈ (G.neighborFinset u).erase v := hAeq ▸ mem_insert_self a1 {a2}
  have ha2_mem : a2 ∈ (G.neighborFinset u).erase v := hAeq ▸ mem_insert_of_mem (mem_singleton_self a2)
  have hb1_mem : b1 ∈ (G.neighborFinset v).erase u := hBeq ▸ mem_insert_self b1 {b2}
  have hb2_mem : b2 ∈ (G.neighborFinset v).erase u := hBeq ▸ mem_insert_of_mem (mem_singleton_self b2)
  have hua1 : G.Adj u a1 := (mem_neighborFinset G u a1).mp (mem_of_mem_erase ha1_mem)
  have hua2 : G.Adj u a2 := (mem_neighborFinset G u a2).mp (mem_of_mem_erase ha2_mem)
  have hvb1 : G.Adj v b1 := (mem_neighborFinset G v b1).mp (mem_of_mem_erase hb1_mem)
  have hvb2 : G.Adj v b2 := (mem_neighborFinset G v b2).mp (mem_of_mem_erase hb2_mem)
  obtain ⟨C0, hC0_def⟩ : ∃ s, s = (G.neighborFinset a1).erase u := ⟨_, rfl⟩
  obtain ⟨C1, hC1_def⟩ : ∃ s, s = (G.neighborFinset a2).erase u := ⟨_, rfl⟩
  obtain ⟨D0, hD0_def⟩ : ∃ s, s = (G.neighborFinset b1).erase v := ⟨_, rfl⟩
  obtain ⟨D1, hD1_def⟩ : ∃ s, s = (G.neighborFinset b2).erase v := ⟨_, rfl⟩
  have hC0_card : C0.card = 2 := by
    rw [hC0_def, card_erase_of_mem ((mem_neighborFinset G a1 u).mpr hua1.symm), card_neighborFinset_eq_degree, hdeg a1]
  have hC1_card : C1.card = 2 := by
    rw [hC1_def, card_erase_of_mem ((mem_neighborFinset G a2 u).mpr hua2.symm), card_neighborFinset_eq_degree, hdeg a2]
  have hD0_card : D0.card = 2 := by
    rw [hD0_def, card_erase_of_mem ((mem_neighborFinset G b1 v).mpr hvb1.symm), card_neighborFinset_eq_degree, hdeg b1]
  have hD1_card : D1.card = 2 := by
    rw [hD1_def, card_erase_of_mem ((mem_neighborFinset G b2 v).mpr hvb2.symm), card_neighborFinset_eq_degree, hdeg b2]
  have ha1_ne_u : a1 ≠ u := hua1.ne.symm
  have ha2_ne_u : a2 ≠ u := hua2.ne.symm
  have ha1_ne_v : a1 ≠ v := (mem_erase.mp ha1_mem).1
  have ha2_ne_v : a2 ≠ v := (mem_erase.mp ha2_mem).1
  have hb1_ne_v : b1 ≠ v := hvb1.ne.symm
  have hb2_ne_v : b2 ≠ v := hvb2.ne.symm
  have hb1_ne_u : b1 ≠ u := (mem_erase.mp hb1_mem).1
  have hb2_ne_u : b2 ≠ u := (mem_erase.mp hb2_mem).1
  have hA_disj_B : ∀ a ∈ ({a1, a2} : Finset V), ∀ b ∈ ({b1, b2} : Finset V), a ≠ b := by
    intro a ha b hb hab; subst hab
    have hua : G.Adj u a := by rcases mem_insert.mp ha with h | h; rw [h]; exact hua1; rw [mem_singleton.mp h]; exact hua2
    have hva : G.Adj v a := by rcases mem_insert.mp hb with h | h; rw [h]; exact hvb1; rw [mem_singleton.mp h]; exact hvb2
    exact htri ⟨u, v, a, huv, hva, hua.symm⟩
  have ha1_ne_b1 : a1 ≠ b1 := hA_disj_B a1 (by simp) b1 (by simp)
  have ha1_ne_b2 : a1 ≠ b2 := hA_disj_B a1 (by simp) b2 (by simp)
  have ha2_ne_b1 : a2 ≠ b1 := hA_disj_B a2 (by simp) b1 (by simp)
  have ha2_ne_b2 : a2 ≠ b2 := hA_disj_B a2 (by simp) b2 (by simp)
  have hC_not_base : ∀ a ∈ ({a1, a2} : Finset V), ∀ c ∈ (G.neighborFinset a).erase u,
      c ∉ ({u, v, a1, a2, b1, b2} : Finset V) := by
    intro a ha c hc hmem
    have hua : G.Adj u a := by rcases mem_insert.mp ha with h | h; rw [h]; exact hua1; rw [mem_singleton.mp h]; exact hua2
    have hac : G.Adj a c := (mem_neighborFinset G a c).mp (mem_of_mem_erase hc)
    have hcu : c ≠ u := (mem_erase.mp hc).1
    simp only [mem_insert, mem_singleton] at hmem
    rcases hmem with hcEq | hcEq | hcEq | hcEq | hcEq | hcEq <;> rw [hcEq] at hac hcu
    · exact hcu rfl
    · exact htri ⟨u, a, v, hua, hac, huv.symm⟩
    · rcases mem_insert.mp ha with haEq | h
      · rw [haEq] at hac; exact hac.ne rfl
      · rw [mem_singleton.mp h] at hac; exact htri ⟨u, a2, a1, hua2, hac, hua1.symm⟩
    · rcases mem_insert.mp ha with haEq | h
      · rw [haEq] at hac; exact htri ⟨u, a1, a2, hua1, hac, hua2.symm⟩
      · rw [mem_singleton.mp h] at hac; exact hac.ne rfl
    · have hav : a ≠ v := by rcases mem_insert.mp ha with haEq | h; rw [haEq]; exact ha1_ne_v; rw [mem_singleton.mp h]; exact ha2_ne_v
      exact hno4 u a b1 v hua hac hvb1.symm huv.symm hb1_ne_u.symm hav
    · have hav : a ≠ v := by rcases mem_insert.mp ha with haEq | h; rw [haEq]; exact ha1_ne_v; rw [mem_singleton.mp h]; exact ha2_ne_v
      exact hno4 u a b2 v hua hac hvb2.symm huv.symm hb2_ne_u.symm hav
  have hD_not_base : ∀ b ∈ ({b1, b2} : Finset V), ∀ d ∈ (G.neighborFinset b).erase v,
      d ∉ ({u, v, a1, a2, b1, b2} : Finset V) := by
    intro b hb d hd hmem
    have hvb : G.Adj v b := by rcases mem_insert.mp hb with h | h; rw [h]; exact hvb1; rw [mem_singleton.mp h]; exact hvb2
    have hbd : G.Adj b d := (mem_neighborFinset G b d).mp (mem_of_mem_erase hd)
    have hdv : d ≠ v := (mem_erase.mp hd).1
    simp only [mem_insert, mem_singleton] at hmem
    rcases hmem with hdEq | hdEq | hdEq | hdEq | hdEq | hdEq <;> rw [hdEq] at hbd hdv
    · exact htri ⟨v, b, u, hvb, hbd, huv⟩
    · exact hdv rfl
    · have hbu : b ≠ u := by rcases mem_insert.mp hb with hbEq | h; rw [hbEq]; exact hb1_ne_u; rw [mem_singleton.mp h]; exact hb2_ne_u
      exact hno4 v b a1 u hvb hbd hua1.symm huv ha1_ne_v.symm hbu
    · have hbu : b ≠ u := by rcases mem_insert.mp hb with hbEq | h; rw [hbEq]; exact hb1_ne_u; rw [mem_singleton.mp h]; exact hb2_ne_u
      exact hno4 v b a2 u hvb hbd hua2.symm huv ha2_ne_v.symm hbu
    · rcases mem_insert.mp hb with hbEq | h
      · rw [hbEq] at hbd; exact hbd.ne rfl
      · rw [mem_singleton.mp h] at hbd; exact htri ⟨v, b2, b1, hvb2, hbd, hvb1.symm⟩
    · rcases mem_insert.mp hb with hbEq | h
      · rw [hbEq] at hbd; exact htri ⟨v, b1, b2, hvb1, hbd, hvb2.symm⟩
      · rw [mem_singleton.mp h] at hbd; exact hbd.ne rfl
  have hC0_disj_C1 : Disjoint C0 C1 := by
    rw [hC0_def, hC1_def, Finset.disjoint_left]; intro z hz0 hz1
    exact hno4 u a1 z a2 hua1 ((mem_neighborFinset G a1 z).mp (mem_of_mem_erase hz0))
      ((mem_neighborFinset G a2 z).mp (mem_of_mem_erase hz1)).symm hua2.symm
      (mem_erase.mp hz0).1.symm ha12
  have hD0_disj_D1 : Disjoint D0 D1 := by
    rw [hD0_def, hD1_def, Finset.disjoint_left]; intro z hz0 hz1
    exact hno4 v b1 z b2 hvb1 ((mem_neighborFinset G b1 z).mp (mem_of_mem_erase hz0))
      ((mem_neighborFinset G b2 z).mp (mem_of_mem_erase hz1)).symm hvb2.symm
      (mem_erase.mp hz0).1.symm hb12
  have hC_disj_D : ∀ a ∈ ({a1, a2} : Finset V), ∀ b ∈ ({b1, b2} : Finset V),
      Disjoint ((G.neighborFinset a).erase u) ((G.neighborFinset b).erase v) := by
    intro a ha b hb; rw [Finset.disjoint_left]; intro z hza hzb
    have hua : G.Adj u a := by rcases mem_insert.mp ha with h | h; rw [h]; exact hua1; rw [mem_singleton.mp h]; exact hua2
    have hvb : G.Adj v b := by rcases mem_insert.mp hb with h | h; rw [h]; exact hvb1; rw [mem_singleton.mp h]; exact hvb2
    have haz : G.Adj a z := (mem_neighborFinset G a z).mp (mem_of_mem_erase hza)
    have hbz : G.Adj b z := (mem_neighborFinset G b z).mp (mem_of_mem_erase hzb)
    have hzn : z ∉ ({u, v, a1, a2, b1, b2} : Finset V) := hC_not_base a ha z hza
    have hab : a ≠ b := hA_disj_B a ha b hb
    have hau : a ≠ u := hua.ne.symm
    have hbu : b ≠ u := by rcases mem_insert.mp hb with h | h; rw [h]; exact hb1_ne_u; rw [mem_singleton.mp h]; exact hb2_ne_u
    have hav : a ≠ v := by rcases mem_insert.mp ha with h | h; rw [h]; exact ha1_ne_v; rw [mem_singleton.mp h]; exact ha2_ne_v
    have hbv : b ≠ v := hvb.ne.symm
    have hza' : z ≠ a := haz.ne.symm
    have hzb' : z ≠ b := hbz.ne.symm
    have hzu : z ≠ u := fun h => hzn (by simp [h])
    have hzv : z ≠ v := fun h => hzn (by simp [h])
    exact hno5' u a z b v hua haz hbz.symm hvb.symm huv.symm
      (by simp [hau.symm, hzu.symm, hbu.symm, huv.ne, hza'.symm, hab, hav, hzb', hzv, hbv])
  obtain ⟨Base, hBase_def⟩ : ∃ s : Finset V, s = {u, v, a1, a2, b1, b2} := ⟨_, rfl⟩
  obtain ⟨B14, hB14_def⟩ : ∃ s : Finset V, s = Base ∪ (C0 ∪ C1) ∪ (D0 ∪ D1) := ⟨_, rfl⟩
  obtain ⟨R, hR_def⟩ : ∃ s : Finset V, s = Finset.univ \ B14 := ⟨_, rfl⟩
  have hBase_card : Base.card = 6 := by
    rw [hBase_def]
    simp only [card_insert_of_notMem, card_singleton, mem_insert, mem_singleton, not_or,
      huv.ne, ha1_ne_u.symm, ha2_ne_u.symm, hb1_ne_u.symm, hb2_ne_u.symm,
      ha1_ne_v.symm, ha2_ne_v.symm, hb1_ne_v.symm, hb2_ne_v.symm,
      ha12, ha1_ne_b1, ha1_ne_b2, ha2_ne_b1, ha2_ne_b2, hb12, not_false_eq_true, and_self]
  have hBase_disj_C : Disjoint Base (C0 ∪ C1) := by
    rw [hBase_def, Finset.disjoint_right]; intro z hz
    rcases mem_union.mp hz with hz0 | hz1
    · exact hC_not_base a1 (by simp) z (hC0_def ▸ hz0)
    · exact hC_not_base a2 (by simp) z (hC1_def ▸ hz1)
  have hBase_disj_D : Disjoint Base (D0 ∪ D1) := by
    rw [hBase_def, Finset.disjoint_right]; intro z hz
    rcases mem_union.mp hz with hz0 | hz1
    · exact hD_not_base b1 (by simp) z (hD0_def ▸ hz0)
    · exact hD_not_base b2 (by simp) z (hD1_def ▸ hz1)
  have hCset_disj_Dset : Disjoint (C0 ∪ C1) (D0 ∪ D1) := by
    rw [hC0_def, hC1_def, hD0_def, hD1_def,
      Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
    exact ⟨⟨hC_disj_D a1 (by simp) b1 (by simp), hC_disj_D a1 (by simp) b2 (by simp)⟩,
           ⟨hC_disj_D a2 (by simp) b1 (by simp), hC_disj_D a2 (by simp) b2 (by simp)⟩⟩
  have hB14_card : B14.card = 14 := by
    rw [hB14_def]
    have hd1 : Disjoint (Base ∪ (C0 ∪ C1)) (D0 ∪ D1) :=
      Finset.disjoint_union_left.mpr ⟨hBase_disj_D, hCset_disj_Dset⟩
    rw [card_union_of_disjoint hd1, card_union_of_disjoint hBase_disj_C,
      card_union_of_disjoint hC0_disj_C1, card_union_of_disjoint hD0_disj_D1,
      hBase_card, hC0_card, hC1_card, hD0_card, hD1_card]
  have hR_card : R.card ≤ 2 := by
    have hcard : R.card = Fintype.card V - B14.card := by
      rw [hR_def, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
    omega
  exact girth6_finish G hdeg htri hno hno4 hno5' u v a1 a2 b1 b2 Base C0 C1 D0 D1 B14 R
    huv hua1 hua2 hvb1 hvb2 ha12 hb12
    ha1_ne_u ha2_ne_u ha1_ne_v ha2_ne_v hb1_ne_v hb2_ne_v hb1_ne_u hb2_ne_u
    hA_disj_B ha1_ne_b1 ha1_ne_b2 ha2_ne_b1 ha2_ne_b2
    hBase_def hC0_def hC1_def hD0_def hD1_def hB14_def hR_def
    hC0_card hC1_card hD0_card hD1_card
    hC0_disj_C1 hD0_disj_D1 hBase_disj_C hBase_disj_D hCset_disj_Dset hR_card

-- Case 2: Has a 5-cycle on <= 16 vertices
private lemma c5_impossible {V : Type} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj]
    (hcard16 : Fintype.card V ≤ 16) (heven : Fintype.card V % 2 = 0) (hdeg : ∀ x, G.degree x = 3)
    (htri : ¬ ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a)
    (hno : ¬ ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (v : Fin 5 → V) (hv_inj : Function.Injective v) (hv_adj : ∀ i : Fin 5, G.Adj (v i) (v (i + 1))) :
    False := by
  have hno4 : ∀ a b c d : V, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → a ≠ c → b ≠ d → False :=
    fun _ _ _ _ => no_c4_of_no_pow2_cycle hno
  let C : Finset V := Finset.univ.image v
  have hC_card : C.card = 5 := by
    rw [Finset.card_image_of_injective _ hv_inj, Finset.card_univ, Fintype.card_fin]
  -- Each v i has neighbors v (i+1) and v (i+4), so exactly 1 external neighbor w i
  have hv_adj_prev : ∀ i : Fin 5, G.Adj (v i) (v (i + 4)) := by
    intro i; have := hv_adj (i + 4); simp only [show (i + 4 : Fin 5) + 1 = i by fin_cases i <;> decide] at this; exact this.symm
  have hex_w : ∀ i : Fin 5, ∃ x : V, G.Adj (v i) x ∧ x ∉ C := by
    intro i
    have hsub : ({v (i + 1), v (i + 4)} : Finset V) ⊆ G.neighborFinset (v i) := by
      intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact (mem_neighborFinset G _ _).mpr (hv_adj i)
      · exact (mem_neighborFinset G _ _).mpr (hv_adj_prev i)
    have hne14 : v (i + 1) ≠ v (i + 4) := fun h => by
      have := hv_inj h; revert this; fin_cases i <;> decide
    have hpair_card : ({v (i + 1), v (i + 4)} : Finset V).card = 2 := Finset.card_pair hne14
    have hlt : ({v (i + 1), v (i + 4)} : Finset V).card < (G.neighborFinset (v i)).card := by
      rw [hpair_card, card_neighborFinset_eq_degree, hdeg]; omega
    obtain ⟨x, hxN, hxnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    refine ⟨x, (mem_neighborFinset G _ _).mp hxN, ?_⟩
    intro hxC
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hxC
    have hji : j ≠ i := fun h => (mem_neighborFinset G _ _).mp hxN |>.ne (congrArg v h.symm)
    have hj1 : j ≠ i + 1 := fun h => hxnot (by simp [h])
    have hj4 : j ≠ i + 4 := fun h => hxnot (by simp [h])
    have hj23 : j = i + 2 ∨ j = i + 3 := by
      rcases fin5_adj_or_nonadj i j hji.symm with h | h
      · rcases h with rfl | rfl; exact (hj1 rfl).elim; exact (hj4 rfl).elim
      · exact h
    rcases hj23 with rfl | rfl
    · exact htri ⟨v i, v (i + 1), v (i + 2), hv_adj i,
        by simpa [add_assoc] using hv_adj (i + 1), ((mem_neighborFinset G _ _).mp hxN).symm⟩
    · have h34 : G.Adj (v (i + 3)) (v (i + 4)) := by simpa [add_assoc] using hv_adj (i + 3)
      exact htri ⟨v i, v (i + 3), v (i + 4), (mem_neighborFinset G _ _).mp hxN, h34, (hv_adj_prev i).symm⟩
  choose w hw_adj hw_notC using hex_w
  -- Every neighbor of v i is in {v (i+1), v (i+4), w i}
  have hv_nbrs : ∀ i : Fin 5, G.neighborFinset (v i) = {v (i + 1), v (i + 4), w i} := by
    intro i
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact (mem_neighborFinset G _ _).mpr (hv_adj i)
      · exact (mem_neighborFinset G _ _).mpr (hv_adj_prev i)
      · exact (mem_neighborFinset G _ _).mpr (hw_adj i)
    · have hne14 : v (i + 1) ≠ v (i + 4) := fun h => by
        have := hv_inj h; revert this; fin_cases i <;> decide
      have hw1 : w i ≠ v (i + 1) := fun h => hw_notC i (h ▸ mem_image_of_mem v (mem_univ _))
      have hw4 : w i ≠ v (i + 4) := fun h => hw_notC i (h ▸ mem_image_of_mem v (mem_univ _))
      rw [card_neighborFinset_eq_degree, hdeg,
        card_insert_of_notMem (by simp [hne14, hw1.symm]),
        card_insert_of_notMem (by simp [hw4.symm]), card_singleton]
  -- w is injective (else C3 or C4)
  have hw_inj : Function.Injective w := by
    intro i j hij
    by_contra hne
    rcases fin5_adj_or_nonadj i j hne with (rfl | rfl) | (rfl | rfl)
    · exact htri ⟨v i, v (i + 1), w i, hv_adj i, hij ▸ hw_adj (i + 1), (hw_adj i).symm⟩
    · exact htri ⟨v i, v (i + 4), w i, hv_adj_prev i, hij ▸ hw_adj (i + 4), (hw_adj i).symm⟩
    · exact hno4 (v i) (v (i + 1)) (v (i + 2)) (w i) (hv_adj i)
        (by simpa [add_assoc] using hv_adj (i + 1)) (hij ▸ hw_adj (i + 2)) (hw_adj i).symm
        (fun h => by have := hv_inj h; revert this; fin_cases i <;> decide)
        (fun h => hw_notC i (h ▸ mem_image_of_mem v (mem_univ _)))
    · have h34 : G.Adj (v (i + 3)) (v (i + 4)) := by simpa [add_assoc] using hv_adj (i + 3)
      exact hno4 (v i) (v (i + 4)) (v (i + 3)) (w i) (hv_adj_prev i) h34.symm
        (hij ▸ hw_adj (i + 3)) (hw_adj i).symm
        (fun h => by have := hv_inj h; revert this; fin_cases i <;> decide)
        (fun h => hw_notC i (h ▸ mem_image_of_mem v (mem_univ _)))
  let W : Finset V := Finset.univ.image w
  let R : Finset V := Finset.univ \ (C ∪ W)
  have hW_card : W.card = 5 := by
    rw [Finset.card_image_of_injective _ hw_inj, Finset.card_univ, Fintype.card_fin]
  have hC_disj_W : Disjoint C W := by
    rw [Finset.disjoint_right]; intro x hxW
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxW
    exact hw_notC i
  have hCW_card : (C ∪ W).card = 10 := by rw [card_union_of_disjoint hC_disj_W, hC_card, hW_card]
  have hR_card : R.card ≤ 6 := by
    have : R.card = Fintype.card V - (C ∪ W).card := by rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
    omega
  have hR_even : R.card % 2 = 0 := by
    have h10 : 10 ≤ Fintype.card V := by
      calc 10 = (C ∪ W).card := hCW_card.symm
        _ ≤ (Finset.univ : Finset V).card := Finset.card_le_card (subset_univ _)
        _ = Fintype.card V := Finset.card_univ
    have : R.card = Fintype.card V - 10 := by rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hCW_card]
    omega
  -- No vertex of R is adjacent to any vertex of C; each w i has unique neighbor v i in C
  have hR_no_C : ∀ r ∈ R, ∀ i : Fin 5, ¬ G.Adj r (v i) := by
    intro r hr i hadj
    have hmem : r ∈ G.neighborFinset (v i) := (mem_neighborFinset G _ _).mpr hadj.symm
    rw [hv_nbrs i] at hmem
    have hrnot : r ∉ C ∪ W := (mem_sdiff.mp hr).2
    simp only [mem_insert, mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact hrnot (mem_union_left W (mem_image_of_mem v (mem_univ _)))
    · exact hrnot (mem_union_left W (mem_image_of_mem v (mem_univ _)))
    · exact hrnot (mem_union_right C (mem_image_of_mem w (mem_univ _)))
  have hW_only_vi : ∀ i j : Fin 5, G.Adj (w i) (v j) → j = i := by
    intro i j hadj
    have hmem : w i ∈ G.neighborFinset (v j) := (mem_neighborFinset G _ _).mpr hadj.symm
    rw [hv_nbrs j] at hmem
    simp only [mem_insert, mem_singleton] at hmem
    rcases hmem with h | h | h
    · exact (hw_notC i (h ▸ mem_image_of_mem v (mem_univ _))).elim
    · exact (hw_notC i (h ▸ mem_image_of_mem v (mem_univ _))).elim
    · exact (hw_inj h).symm
  -- No edge between w i and w (i+1) (else C4)
  have hW_no_adj : ∀ i : Fin 5, ¬ G.Adj (w i) (w (i + 1)) := by
    intro i hadj
    exact hno4 (v i) (v (i + 1)) (w (i + 1)) (w i) (hv_adj i) (hw_adj (i + 1)) hadj.symm (hw_adj i).symm
      (fun h => hw_notC (i + 1) (h ▸ mem_image_of_mem v (mem_univ _)))
      (fun h => hw_notC i (h ▸ mem_image_of_mem v (mem_univ _)))
  -- Helper: distinctness of v i, v (i+1), v (i+2), v (i+3), v (i+4)
  have hv_ne : ∀ i j : Fin 5, i ≠ j → v i ≠ v j := fun _ _ h heq => h (hv_inj heq)
  have hw_ne : ∀ i j : Fin 5, i ≠ j → w i ≠ w j := fun _ _ h heq => h (hw_inj heq)
  have hnotC_ne_v : ∀ x : V, x ∉ C → ∀ j : Fin 5, x ≠ v j := fun x hx j h => hx (h ▸ mem_image_of_mem v (mem_univ _))
  -- RULE 1: No x ∉ C is adjacent to both w i and w (i+1)
  have hrule1 : ∀ (i : Fin 5) (x : V), x ∉ C → G.Adj (w i) x → G.Adj x (w (i + 1)) → False := by
    intro i x hxC h1 h2
    have h4 : G.Adj (v (i + 1)) (v (i + 2)) := by simpa [add_assoc] using hv_adj (i + 1)
    have h5 : G.Adj (v (i + 2)) (v (i + 3)) := by simpa [add_assoc] using hv_adj (i + 2)
    have h6 : G.Adj (v (i + 3)) (v (i + 4)) := by simpa [add_assoc] using hv_adj (i + 3)
    have h7 : G.Adj (v (i + 4)) (v i) := (hv_adj_prev i).symm
    exact no_c8_of_no_pow2_cycle hno
      h1 h2 (hw_adj (i + 1)).symm h4 h5 h6 h7 (hw_adj i)
      (by
        have hwi1 : w i ≠ w (i + 1) := hw_ne i (i + 1) (by fin_cases i <;> decide)
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, not_false_eq_true, and_true]
        refine ⟨⟨h1.ne, hwi1, hnotC_ne_v _ (hw_notC i) _, hnotC_ne_v _ (hw_notC i) _,
            hnotC_ne_v _ (hw_notC i) _, hnotC_ne_v _ (hw_notC i) _, hnotC_ne_v _ (hw_notC i) _⟩,
          ⟨h2.ne, hnotC_ne_v _ hxC _, hnotC_ne_v _ hxC _, hnotC_ne_v _ hxC _,
            hnotC_ne_v _ hxC _, hnotC_ne_v _ hxC _⟩,
          ⟨hnotC_ne_v _ (hw_notC (i + 1)) _, hnotC_ne_v _ (hw_notC (i + 1)) _,
            hnotC_ne_v _ (hw_notC (i + 1)) _, hnotC_ne_v _ (hw_notC (i + 1)) _,
            hnotC_ne_v _ (hw_notC (i + 1)) _⟩,
          ⟨hv_ne _ _ (by fin_cases i <;> decide), hv_ne _ _ (by fin_cases i <;> decide),
            hv_ne _ _ (by fin_cases i <;> decide), hv_ne _ _ (by fin_cases i <;> decide)⟩,
          ⟨hv_ne _ _ (by fin_cases i <;> decide), hv_ne _ _ (by fin_cases i <;> decide),
            hv_ne _ _ (by fin_cases i <;> decide)⟩,
          ⟨hv_ne _ _ (by fin_cases i <;> decide), hv_ne _ _ (by fin_cases i <;> decide)⟩,
          hv_ne _ _ (by fin_cases i <;> decide)⟩)
  -- RULE 2: No path w i - x - y - w (i+2) with x, y ∉ C, x ≠ w (i+2), y ≠ w i
  have hrule2 : ∀ (i : Fin 5) (x y : V), x ∉ C → y ∉ C → x ≠ w (i + 2) → y ≠ w i →
      G.Adj (w i) x → G.Adj x y → G.Adj y (w (i + 2)) → False := by
    intro i x y hxC hyC hx2 hy0 h1 h2 h3
    have h5 : G.Adj (v (i + 2)) (v (i + 3)) := by simpa [add_assoc] using hv_adj (i + 2)
    have h6 : G.Adj (v (i + 3)) (v (i + 4)) := by simpa [add_assoc] using hv_adj (i + 3)
    have h7 : G.Adj (v (i + 4)) (v i) := (hv_adj_prev i).symm
    exact no_c8_of_no_pow2_cycle hno
      h1 h2 h3 (hw_adj (i + 2)).symm h5 h6 h7 (hw_adj i)
      (by
        have hwi2 : w i ≠ w (i + 2) := hw_ne i (i + 2) (by fin_cases i <;> decide)
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, not_false_eq_true, and_true]
        refine ⟨⟨h1.ne, hy0.symm, hwi2, hnotC_ne_v _ (hw_notC i) _, hnotC_ne_v _ (hw_notC i) _,
            hnotC_ne_v _ (hw_notC i) _, hnotC_ne_v _ (hw_notC i) _⟩,
          ⟨h2.ne, hx2, hnotC_ne_v _ hxC _, hnotC_ne_v _ hxC _, hnotC_ne_v _ hxC _, hnotC_ne_v _ hxC _⟩,
          ⟨h3.ne, hnotC_ne_v _ hyC _, hnotC_ne_v _ hyC _, hnotC_ne_v _ hyC _, hnotC_ne_v _ hyC _⟩,
          ⟨hnotC_ne_v _ (hw_notC (i + 2)) _, hnotC_ne_v _ (hw_notC (i + 2)) _,
            hnotC_ne_v _ (hw_notC (i + 2)) _, hnotC_ne_v _ (hw_notC (i + 2)) _⟩,
          ⟨hv_ne _ _ (by fin_cases i <;> decide), hv_ne _ _ (by fin_cases i <;> decide),
            hv_ne _ _ (by fin_cases i <;> decide)⟩,
          ⟨hv_ne _ _ (by fin_cases i <;> decide), hv_ne _ _ (by fin_cases i <;> decide)⟩,
          hv_ne _ _ (by fin_cases i <;> decide)⟩)
  -- RULE 3: No path w i - x - y - z - w (i+2) with x, y, z ∈ R pairwise distinct
  have hrule3 : ∀ (i : Fin 5) (x y z : V), x ∈ R → y ∈ R → z ∈ R → x ≠ z →
      G.Adj (w i) x → G.Adj x y → G.Adj y z → G.Adj z (w (i + 2)) → False := by
    intro i x y z hxR hyR hzR hxz h1 h2 h3 h4
    have hxC : x ∉ C := fun h => (mem_sdiff.mp hxR).2 (mem_union_left W h)
    have hyC : y ∉ C := fun h => (mem_sdiff.mp hyR).2 (mem_union_left W h)
    have hzC : z ∉ C := fun h => (mem_sdiff.mp hzR).2 (mem_union_left W h)
    have hxW : ∀ j, x ≠ w j := fun j h => (mem_sdiff.mp hxR).2 (mem_union_right C (h ▸ mem_image_of_mem w (mem_univ _)))
    have hyW : ∀ j, y ≠ w j := fun j h => (mem_sdiff.mp hyR).2 (mem_union_right C (h ▸ mem_image_of_mem w (mem_univ _)))
    have hzW : ∀ j, z ≠ w j := fun j h => (mem_sdiff.mp hzR).2 (mem_union_right C (h ▸ mem_image_of_mem w (mem_univ _)))
    have h6 : G.Adj (v (i + 2)) (v (i + 1)) := (by simpa [add_assoc] using hv_adj (i + 1) : G.Adj (v (i + 1)) (v (i + 2))).symm
    exact no_c8_of_no_pow2_cycle hno
      h1 h2 h3 h4 (hw_adj (i + 2)).symm h6 (hv_adj i).symm (hw_adj i)
      (by
        have hwi2 : w i ≠ w (i + 2) := hw_ne i (i + 2) (by fin_cases i <;> decide)
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, not_false_eq_true, and_true]
        refine ⟨⟨h1.ne, (hyW i).symm, (hzW i).symm, hwi2,
            hnotC_ne_v _ (hw_notC i) _, hnotC_ne_v _ (hw_notC i) _, hnotC_ne_v _ (hw_notC i) _⟩,
          ⟨h2.ne, hxz, hxW _, hnotC_ne_v _ hxC _, hnotC_ne_v _ hxC _, hnotC_ne_v _ hxC _⟩,
          ⟨h3.ne, hyW _, hnotC_ne_v _ hyC _, hnotC_ne_v _ hyC _, hnotC_ne_v _ hyC _⟩,
          ⟨hzW _, hnotC_ne_v _ hzC _, hnotC_ne_v _ hzC _, hnotC_ne_v _ hzC _⟩,
          ⟨hnotC_ne_v _ (hw_notC (i + 2)) _, hnotC_ne_v _ (hw_notC (i + 2)) _,
            hnotC_ne_v _ (hw_notC (i + 2)) _⟩,
          ⟨hv_ne _ _ (by fin_cases i <;> decide), hv_ne _ _ (by fin_cases i <;> decide)⟩,
          hv_ne _ _ (by fin_cases i <;> decide)⟩)
  -- RULE 4: No path w i - x - y - z - t - w (i+1) with x, y, z, t ∈ R pairwise distinct
  have hrule4 : ∀ (i : Fin 5) (x y z t : V), x ∈ R → y ∈ R → z ∈ R → t ∈ R →
      x ≠ z → x ≠ t → y ≠ t →
      G.Adj (w i) x → G.Adj x y → G.Adj y z → G.Adj z t → G.Adj t (w (i + 1)) → False := by
    intro i x y z t hxR hyR hzR htR hxz hxt hyt h1 h2 h3 h4 h5
    have hxC : x ∉ C := fun h => (mem_sdiff.mp hxR).2 (mem_union_left W h)
    have hyC : y ∉ C := fun h => (mem_sdiff.mp hyR).2 (mem_union_left W h)
    have hzC : z ∉ C := fun h => (mem_sdiff.mp hzR).2 (mem_union_left W h)
    have htC : t ∉ C := fun h => (mem_sdiff.mp htR).2 (mem_union_left W h)
    have hxW : ∀ j, x ≠ w j := fun j h => (mem_sdiff.mp hxR).2 (mem_union_right C (h ▸ mem_image_of_mem w (mem_univ _)))
    have hyW : ∀ j, y ≠ w j := fun j h => (mem_sdiff.mp hyR).2 (mem_union_right C (h ▸ mem_image_of_mem w (mem_univ _)))
    have hzW : ∀ j, z ≠ w j := fun j h => (mem_sdiff.mp hzR).2 (mem_union_right C (h ▸ mem_image_of_mem w (mem_univ _)))
    have htW : ∀ j, t ≠ w j := fun j h => (mem_sdiff.mp htR).2 (mem_union_right C (h ▸ mem_image_of_mem w (mem_univ _)))
    exact no_c8_of_no_pow2_cycle hno
      h1 h2 h3 h4 h5 (hw_adj (i + 1)).symm (hv_adj i).symm (hw_adj i)
      (by
        have hwi1 : w i ≠ w (i + 1) := hw_ne i (i + 1) (by fin_cases i <;> decide)
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, not_false_eq_true, and_true]
        refine ⟨⟨h1.ne, (hyW i).symm, (hzW i).symm, (htW i).symm, hwi1,
            hnotC_ne_v _ (hw_notC i) _, hnotC_ne_v _ (hw_notC i) _⟩,
          ⟨h2.ne, hxz, hxt, hxW _, hnotC_ne_v _ hxC _, hnotC_ne_v _ hxC _⟩,
          ⟨h3.ne, hyt, hyW _, hnotC_ne_v _ hyC _, hnotC_ne_v _ hyC _⟩,
          ⟨h4.ne, hzW _, hnotC_ne_v _ hzC _, hnotC_ne_v _ hzC _⟩,
          ⟨htW _, hnotC_ne_v _ htC _, hnotC_ne_v _ htC _⟩,
          ⟨hnotC_ne_v _ (hw_notC (i + 1)) _, hnotC_ne_v _ (hw_notC (i + 1)) _⟩,
          hv_ne _ _ (by fin_cases i <;> decide)⟩)
  -- Symmetric versions of rules 1-4 for j = i+4 / i+3
  have hrule1_sym : ∀ (i j : Fin 5) (x : V), x ∉ C → (j = i + 1 ∨ j = i + 4) →
      G.Adj (w i) x → G.Adj x (w j) → False := by
    intro i j x hxC hij h1 h2
    rcases hij with rfl | rfl
    · exact hrule1 i x hxC h1 h2
    · exact hrule1 (i + 4) x hxC h2.symm (by simpa [show (i + 4 : Fin 5) + 1 = i by fin_cases i <;> decide] using h1.symm)
  have hrule2_sym : ∀ (i j : Fin 5) (x y : V), x ∉ C → y ∉ C → (j = i + 2 ∨ j = i + 3) →
      x ≠ w j → y ≠ w i → G.Adj (w i) x → G.Adj x y → G.Adj y (w j) → False := by
    intro i j x y hxC hyC hij hxj hyi h1 h2 h3
    rcases hij with rfl | rfl
    · exact hrule2 i x y hxC hyC hxj hyi h1 h2 h3
    · exact hrule2 (i + 3) y x hyC hxC (by simpa [show (i + 3 : Fin 5) + 2 = i by fin_cases i <;> decide] using hyi)
        hxj h3.symm h2.symm (by simpa [show (i + 3 : Fin 5) + 2 = i by fin_cases i <;> decide] using h1.symm)
  have hrule3_sym : ∀ (i j : Fin 5) (x y z : V), x ∈ R → y ∈ R → z ∈ R → x ≠ z →
      (j = i + 2 ∨ j = i + 3) → G.Adj (w i) x → G.Adj x y → G.Adj y z → G.Adj z (w j) → False := by
    intro i j x y z hx hy hz hxz hij h1 h2 h3 h4
    rcases hij with rfl | rfl
    · exact hrule3 i x y z hx hy hz hxz h1 h2 h3 h4
    · exact hrule3 (i + 3) z y x hz hy hx hxz.symm h4.symm h3.symm h2.symm
        (by simpa [show (i + 3 : Fin 5) + 2 = i by fin_cases i <;> decide] using h1.symm)
  have hrule4_sym : ∀ (i j : Fin 5) (x y z t : V), x ∈ R → y ∈ R → z ∈ R → t ∈ R →
      x ≠ z → x ≠ t → y ≠ t → (j = i + 1 ∨ j = i + 4) →
      G.Adj (w i) x → G.Adj x y → G.Adj y z → G.Adj z t → G.Adj t (w j) → False := by
    intro i j x y z t hx hy hz ht hxz hxt hyt hij h1 h2 h3 h4 h5
    rcases hij with rfl | rfl
    · exact hrule4 i x y z t hx hy hz ht hxz hxt hyt h1 h2 h3 h4 h5
    · exact hrule4 (i + 4) t z y x ht hz hy hx hyt.symm hxt.symm hxz.symm h5.symm h4.symm h3.symm h2.symm
        (by simpa [show (i + 4 : Fin 5) + 1 = i by fin_cases i <;> decide] using h1.symm)
  -- Edges inside W form a matching: every w i has <= 1 neighbor in W
  have hW_deg_le1 : ∀ i : Fin 5, (G.neighborFinset (w i) ∩ W).card ≤ 1 := by
    intro i; rw [Finset.card_le_one]; intro x hx y hy; by_contra hxy
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp (mem_inter.mp hx).2
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp (mem_inter.mp hy).2
    have hia : G.Adj (w i) (w a) := (mem_neighborFinset G _ _).mp (mem_inter.mp hx).1
    have hib : G.Adj (w i) (w b) := (mem_neighborFinset G _ _).mp (mem_inter.mp hy).1
    have ha_ne_i : a ≠ i := fun h => hia.ne (congrArg w h.symm)
    have hb_ne_i : b ≠ i := fun h => hib.ne (congrArg w h.symm)
    have hab : a ≠ b := fun h => hxy (congrArg w h)
    have ha23 : a = i + 2 ∨ a = i + 3 := by
      rcases fin5_adj_or_nonadj i a ha_ne_i.symm with (rfl | rfl) | h
      · exact (hW_no_adj i hia).elim
      · exact (hW_no_adj (i + 4) (by simpa [show (i + 4 : Fin 5) + 1 = i by fin_cases i <;> decide] using hia.symm)).elim
      · exact h
    have hb23 : b = i + 2 ∨ b = i + 3 := by
      rcases fin5_adj_or_nonadj i b hb_ne_i.symm with (rfl | rfl) | h
      · exact (hW_no_adj i hib).elim
      · exact (hW_no_adj (i + 4) (by simpa [show (i + 4 : Fin 5) + 1 = i by fin_cases i <;> decide] using hib.symm)).elim
      · exact h
    rcases ha23 with rfl | rfl <;> rcases hb23 with rfl | rfl
    · exact hab rfl
    · exact hrule1 (i + 2) (w i) (hw_notC i) hia.symm (by simpa [add_assoc] using hib)
    · exact hrule1 (i + 2) (w i) (hw_notC i) hib.symm (by simpa [add_assoc] using hia)
    · exact hab rfl
  -- Total edges inside W: sum_{x ∈ W} deg_W(x) is even and <= 5, so <= 4!
  have hW_inner_le4 : ∑ x ∈ W, (G.neighborFinset x ∩ W).card ≤ 4 := by
    have hle5 : ∑ x ∈ W, (G.neighborFinset x ∩ W).card ≤ 5 := by
      calc ∑ x ∈ W, (G.neighborFinset x ∩ W).card
          ≤ ∑ _x ∈ W, 1 := Finset.sum_le_sum fun x hx => by
              obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact hW_deg_le1 i
        _ = W.card := by simp
        _ = 5 := hW_card
    have hevenW : Even (∑ x ∈ W, (G.neighborFinset x ∩ W).card) := by
      have hG := (G.induce (W : Set V)).sum_degrees_eq_twice_card_edges
      have hsum_eq : ∑ x : W, (G.induce (W : Set V)).degree x = ∑ x ∈ W, (G.neighborFinset x ∩ W).card := by
        rw [← Finset.sum_attach W (fun x => (G.neighborFinset x ∩ W).card)]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← card_neighborFinset_eq_degree]
        refine Finset.card_bij (fun y _ => (y : V)) ?_ ?_ ?_
        · intro y hy; simp only [mem_neighborFinset, induce_adj, mem_inter] at hy ⊢; exact ⟨hy, y.2⟩
        · intro y1 _ y2 _ h; exact Subtype.ext h
        · intro y hy; simp only [mem_inter, mem_neighborFinset] at hy
          exact ⟨⟨y, hy.2⟩, by simp [mem_neighborFinset, hy.1], rfl⟩
      rw [← hsum_eq]
      have hG' : ∑ x : W, (G.induce (W : Set V)).degree x = 2 * (G.induce (W : Set V)).edgeFinset.card := by
        convert hG using 2
      rw [hG']
      exact even_two_mul _
    rcases hevenW with ⟨k, hk⟩; omega
  -- Hence e(W, R) ≥ 6
  have heWR_ge6 : 6 ≤ ∑ r ∈ R, (G.neighborFinset r ∩ W).card := by
    rw [← sum_inter_comm G W R]
    have hW_deg : ∀ x ∈ W, (G.neighborFinset x ∩ W).card + (G.neighborFinset x ∩ R).card = 2 := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      have hdisj : Disjoint (G.neighborFinset (w i) ∩ W) (G.neighborFinset (w i) ∩ R) :=
        Disjoint.mono inter_subset_right inter_subset_right (Finset.disjoint_left.mpr fun _ hW hR => (mem_sdiff.mp hR).2 (mem_union_right C hW))
      rw [← card_union_of_disjoint hdisj]
      have heq : (G.neighborFinset (w i) ∩ W) ∪ (G.neighborFinset (w i) ∩ R) = (G.neighborFinset (w i)).erase (v i) := by
        ext z; simp only [mem_union, mem_inter, mem_erase, mem_neighborFinset]
        constructor
        · rintro (⟨hadj, hzW⟩ | ⟨hadj, hzR⟩)
          · exact ⟨fun h => Finset.disjoint_left.mp hC_disj_W (h ▸ mem_image_of_mem v (mem_univ _)) hzW, hadj⟩
          · exact ⟨fun h => (mem_sdiff.mp hzR).2 (mem_union_left W (h ▸ mem_image_of_mem v (mem_univ _))), hadj⟩
        · rintro ⟨hzne, hadj⟩
          by_cases hzW : z ∈ W
          · exact Or.inl ⟨hadj, hzW⟩
          · right; refine ⟨hadj, mem_sdiff.mpr ⟨mem_univ z, ?_⟩⟩
            intro hzCW; rcases mem_union.mp hzCW with hzC | hzW'
            · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hzC
              exact hzne (congrArg v (hW_only_vi i j hadj))
            · exact hzW hzW'
      rw [heq, card_erase_of_mem ((mem_neighborFinset G _ _).mpr (hw_adj i).symm),
        card_neighborFinset_eq_degree, hdeg]
    have hsum10 : ∑ x ∈ W, (G.neighborFinset x ∩ W).card + ∑ x ∈ W, (G.neighborFinset x ∩ R).card = 10 := by
      rw [← Finset.sum_add_distrib]
      calc ∑ x ∈ W, ((G.neighborFinset x ∩ W).card + (G.neighborFinset x ∩ R).card)
          = ∑ _x ∈ W, 2 := Finset.sum_congr rfl hW_deg
        _ = 2 * W.card := by simp [mul_comm]
        _ = 10 := by rw [hW_card]
    omega
  -- Every r ∈ R has deg_W(r) + deg_R(r) = 3 and deg_W(r) ≤ 2
  have hR_deg_sum : ∀ r ∈ R, (G.neighborFinset r ∩ W).card + (G.neighborFinset r ∩ R).card = 3 := by
    intro r hr
    have hdisj : Disjoint (G.neighborFinset r ∩ W) (G.neighborFinset r ∩ R) :=
      Disjoint.mono inter_subset_right inter_subset_right (Finset.disjoint_left.mpr fun _ hW hR => (mem_sdiff.mp hR).2 (mem_union_right C hW))
    rw [← card_union_of_disjoint hdisj]
    have heq : (G.neighborFinset r ∩ W) ∪ (G.neighborFinset r ∩ R) = G.neighborFinset r := by
      ext z; simp only [mem_union, mem_inter, mem_neighborFinset]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hadj
        by_cases hzW : z ∈ W
        · exact Or.inl ⟨hadj, hzW⟩
        · right; refine ⟨hadj, mem_sdiff.mpr ⟨mem_univ z, ?_⟩⟩
          intro hzCW; rcases mem_union.mp hzCW with hzC | hzW'
          · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hzC
            exact hR_no_C r hr i hadj
          · exact hzW hzW'
    rw [heq, card_neighborFinset_eq_degree, hdeg r]
  have hR_degW_le2 : ∀ r ∈ R, (G.neighborFinset r ∩ W).card ≤ 2 := by
    intro r hr
    by_contra hgt
    have hge3 : 3 ≤ (G.neighborFinset r ∩ W).card := by omega
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hge3
    obtain ⟨x, hxS⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    obtain ⟨y, z, hyz, hyzeq⟩ := extract_two (by rw [card_erase_of_mem hxS, hScard] : (S.erase x).card = 2)
    have hyS : y ∈ S := mem_of_mem_erase (hyzeq ▸ mem_insert_self y {z})
    have hzS : z ∈ S := mem_of_mem_erase (hyzeq ▸ mem_insert_of_mem (mem_singleton_self z))
    have hxy : x ≠ y := (mem_erase.mp (hyzeq ▸ mem_insert_self y {z})).1.symm
    have hxz : x ≠ z := (mem_erase.mp (hyzeq ▸ mem_insert_of_mem (mem_singleton_self z))).1.symm
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (mem_inter.mp (hSsub hxS)).2
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (mem_inter.mp (hSsub hyS)).2
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (mem_inter.mp (hSsub hzS)).2
    have hri : G.Adj (w i) r := ((mem_neighborFinset G _ _).mp (mem_inter.mp (hSsub hxS)).1).symm
    have hrj : G.Adj (w j) r := ((mem_neighborFinset G _ _).mp (mem_inter.mp (hSsub hyS)).1).symm
    have hrk : G.Adj (w k) r := ((mem_neighborFinset G _ _).mp (mem_inter.mp (hSsub hzS)).1).symm
    have hrC : r ∉ C := fun h => (mem_sdiff.mp hr).2 (mem_union_left W h)
    have hij : i ≠ j := fun h => hxy (congrArg w h)
    have hik : i ≠ k := fun h => hxz (congrArg w h)
    have hjk : j ≠ k := fun h => hyz (congrArg w h)
    have hno_adj_pair : ∀ a b : Fin 5, G.Adj (w a) r → G.Adj (w b) r → ¬ (b = a + 1 ∨ b = a + 4) :=
      fun a b ha hb hab => hrule1_sym a b r hrC hab ha hb.symm
    have h1 := hno_adj_pair i j hri hrj
    have h2 := hno_adj_pair i k hri hrk
    have h3 := hno_adj_pair j k hrj hrk
    revert hij hik hjk h1 h2 h3; fin_cases i <;> fin_cases j <;> fin_cases k <;> decide
  -- Partition R = R2 ⊔ R1 ⊔ R0
  let R2 : Finset V := R.filter (fun r => (G.neighborFinset r ∩ W).card = 2)
  let R1 : Finset V := R.filter (fun r => (G.neighborFinset r ∩ W).card = 1)
  let R0 : Finset V := R.filter (fun r => (G.neighborFinset r ∩ W).card = 0)
  let R12 : Finset V := R1 ∪ R2
  have hR_part : R.card = R2.card + R1.card + R0.card := by
    have hd21 : Disjoint R2 R1 := Finset.disjoint_filter.mpr fun _ _ h2 h1 => by omega
    have hd20 : Disjoint R2 R0 := Finset.disjoint_filter.mpr fun _ _ h2 h0 => by omega
    have hd10 : Disjoint R1 R0 := Finset.disjoint_filter.mpr fun _ _ h1 h0 => by omega
    have hunion : R2 ∪ R1 ∪ R0 = R := by
      ext r; simp only [R2, R1, R0, mem_union, mem_filter]
      constructor
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      · intro hr; have hle := hR_degW_le2 r hr
        rcases (by omega : (G.neighborFinset r ∩ W).card = 2 ∨ (G.neighborFinset r ∩ W).card = 1 ∨ (G.neighborFinset r ∩ W).card = 0) with h | h | h
        · exact Or.inl (Or.inl ⟨hr, h⟩)
        · exact Or.inl (Or.inr ⟨hr, h⟩)
        · exact Or.inr ⟨hr, h⟩
    rw [← hunion, card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd20, hd10⟩),
      card_union_of_disjoint hd21]
  have heWR_eq : ∑ r ∈ R, (G.neighborFinset r ∩ W).card = 2 * R2.card + R1.card := by
    have hd21 : Disjoint R2 R1 := Finset.disjoint_filter.mpr fun _ _ h2 h1 => by omega
    have hd20 : Disjoint R2 R0 := Finset.disjoint_filter.mpr fun _ _ h2 h0 => by omega
    have hd10 : Disjoint R1 R0 := Finset.disjoint_filter.mpr fun _ _ h1 h0 => by omega
    have hunion : R2 ∪ R1 ∪ R0 = R := by
      ext r; simp only [R2, R1, R0, mem_union, mem_filter]
      constructor
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      · intro hr; have hle := hR_degW_le2 r hr
        rcases (by omega : (G.neighborFinset r ∩ W).card = 2 ∨ (G.neighborFinset r ∩ W).card = 1 ∨ (G.neighborFinset r ∩ W).card = 0) with h | h | h
        · exact Or.inl (Or.inl ⟨hr, h⟩)
        · exact Or.inl (Or.inr ⟨hr, h⟩)
        · exact Or.inr ⟨hr, h⟩
    rw [← hunion, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hd20, hd10⟩),
      Finset.sum_union hd21]
    have s2 : ∑ r ∈ R2, (G.neighborFinset r ∩ W).card = 2 * R2.card := by
      rw [Finset.sum_congr rfl (fun r hr => (mem_filter.mp hr).2), Finset.sum_const, smul_eq_mul, mul_comm]
    have s1 : ∑ r ∈ R1, (G.neighborFinset r ∩ W).card = R1.card := by
      rw [Finset.sum_congr rfl (fun r hr => (mem_filter.mp hr).2), Finset.sum_const, smul_eq_mul, mul_one]
    have s0 : ∑ r ∈ R0, (G.neighborFinset r ∩ W).card = 0 := by
      rw [Finset.sum_congr rfl (fun r hr => (mem_filter.mp hr).2)]; simp only [Finset.sum_const_zero]
    omega
  -- Key Lemma 1: For any edge x ~ y in R, if x ~ w i and y ~ w j, then i and j are adjacent in Fin 5!
  have hedge_R_adj_W : ∀ (x y : V) (i j : Fin 5), x ∈ R → y ∈ R → G.Adj x y →
      G.Adj x (w i) → G.Adj y (w j) → j = i + 1 ∨ j = i + 4 := by
    intro x y i j hxR hyR hxy hxi hyj
    have hij : i ≠ j := fun h => htri ⟨x, y, w i, hxy, h ▸ hyj, hxi.symm⟩
    rcases fin5_adj_or_nonadj i j hij with h | h
    · exact h
    · have hxC : x ∉ C := fun hc => (mem_sdiff.mp hxR).2 (mem_union_left W hc)
      have hyC : y ∉ C := fun hc => (mem_sdiff.mp hyR).2 (mem_union_left W hc)
      have hxj : x ≠ w j := fun h' => (mem_sdiff.mp hxR).2 (mem_union_right C (h' ▸ mem_image_of_mem w (mem_univ _)))
      have hyi : y ≠ w i := fun h' => (mem_sdiff.mp hyR).2 (mem_union_right C (h' ▸ mem_image_of_mem w (mem_univ _)))
      exact (hrule2_sym i j x y hxC hyC h hxj hyi hxi.symm hxy hyj).elim
  -- Key Lemma 2: For any path x - z - y in R (x ≠ y), if x ~ w i and y ~ w j, then i and j are adjacent in Fin 5!
  have hpath2_R_adj_W : ∀ (x z y : V) (i j : Fin 5), x ∈ R → z ∈ R → y ∈ R → x ≠ y →
      G.Adj x z → G.Adj z y → G.Adj x (w i) → G.Adj y (w j) → j = i + 1 ∨ j = i + 4 := by
    intro x z y i j hxR hzR hyR hxy hxz hzy hxi hyj
    have hij : i ≠ j := fun h => hno4 x z y (w i) hxz hzy (h ▸ hyj) hxi.symm hxy
      (fun h' => (mem_sdiff.mp hzR).2 (mem_union_right C (h' ▸ mem_image_of_mem w (mem_univ _))))
    rcases fin5_adj_or_nonadj i j hij with h | h
    · exact h
    · exact (hrule3_sym i j x z y hxR hzR hyR hxy h hxi.symm hxz hzy hyj).elim
  -- Corollary A: No vertex in R12 has 2 neighbors in R12!
  have hR12_deg_le1 : ∀ y ∈ R12, (G.neighborFinset y ∩ R12).card ≤ 1 := by
    intro y hy; rw [Finset.card_le_one]; intro x hx z hz; by_contra hxz
    have hyR : y ∈ R := by rcases mem_union.mp hy with h | h <;> exact (mem_filter.mp h).1
    have hxR : x ∈ R := by rcases mem_union.mp (mem_inter.mp hx).2 with h | h <;> exact (mem_filter.mp h).1
    have hzR : z ∈ R := by rcases mem_union.mp (mem_inter.mp hz).2 with h | h <;> exact (mem_filter.mp h).1
    have hpos : ∀ u ∈ R12, ∃ i : Fin 5, G.Adj u (w i) := by
      intro u hu
      have hcard : 0 < (G.neighborFinset u ∩ W).card := by
        rcases mem_union.mp hu with h | h
        · rw [(mem_filter.mp h).2]; omega
        · rw [(mem_filter.mp h).2]; omega
      obtain ⟨t, ht⟩ := Finset.card_pos.mp hcard
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (mem_inter.mp ht).2
      exact ⟨i, (mem_neighborFinset G _ _).mp (mem_inter.mp ht).1⟩
    obtain ⟨i, hxi⟩ := hpos x (mem_inter.mp hx).2
    obtain ⟨j, hyj⟩ := hpos y hy
    obtain ⟨k, hzk⟩ := hpos z (mem_inter.mp hz).2
    have hxy : G.Adj x y := ((mem_neighborFinset G _ _).mp (mem_inter.mp hx).1).symm
    have hyz : G.Adj y z := (mem_neighborFinset G _ _).mp (mem_inter.mp hz).1
    have h1 := hedge_R_adj_W x y i j hxR hyR hxy hxi hyj
    have h2 := hedge_R_adj_W y z j k hyR hzR hyz hyj hzk
    have h3 := hpath2_R_adj_W x y z i k hxR hyR hzR hxz hxy hyz hxi hzk
    exact fin5_no_triangle i j k h1 h2 h3
  -- Corollary B: Every y ∈ R1 has at least 1 neighbor in R0
  have hR1_to_R0 : ∀ y ∈ R1, 1 ≤ (G.neighborFinset y ∩ R0).card := by
    intro y hy
    have hyR : y ∈ R := (mem_filter.mp hy).1
    have hdegR : (G.neighborFinset y ∩ R).card = 2 := by
      have := hR_deg_sum y hyR; have := (mem_filter.mp hy).2; omega
    have hdisj : Disjoint (G.neighborFinset y ∩ R12) (G.neighborFinset y ∩ R0) :=
      Disjoint.mono inter_subset_right inter_subset_right
        (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_filter.mpr fun _ _ h1 h0 => by omega,
          Finset.disjoint_filter.mpr fun _ _ h2 h0 => by omega⟩)
    have hunion : (G.neighborFinset y ∩ R12) ∪ (G.neighborFinset y ∩ R0) = G.neighborFinset y ∩ R := by
      ext z; simp only [mem_union, mem_inter, R12, R1, R2, R0, mem_filter]
      constructor
      · rintro (⟨hN, (⟨hR, _⟩ | ⟨hR, _⟩)⟩ | ⟨hN, hR, _⟩) <;> exact ⟨hN, hR⟩
      · rintro ⟨hN, hR⟩; have hle := hR_degW_le2 z hR
        rcases (by omega : (G.neighborFinset z ∩ W).card = 1 ∨ (G.neighborFinset z ∩ W).card = 2 ∨ (G.neighborFinset z ∩ W).card = 0) with h | h | h
        · exact Or.inl ⟨hN, Or.inl ⟨hR, h⟩⟩
        · exact Or.inl ⟨hN, Or.inr ⟨hR, h⟩⟩
        · exact Or.inr ⟨hN, hR, h⟩
    have hsum : (G.neighborFinset y ∩ R12).card + (G.neighborFinset y ∩ R0).card = 2 := by
      rw [← card_union_of_disjoint hdisj, hunion, hdegR]
    have hle1 := hR12_deg_le1 y (mem_union_left R2 hy)
    omega
  -- Corollary C: Every z ∈ R0 has at most 2 neighbors in R1 (else triangle in C5), so R1.card ≤ 2 * R0.card
  have hR0_degR1_le2 : ∀ z ∈ R0, (G.neighborFinset z ∩ R1).card ≤ 2 := by
    intro z hz; by_contra hgt
    have hzR : z ∈ R := (mem_filter.mp hz).1
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq (by omega : 3 ≤ (G.neighborFinset z ∩ R1).card)
    obtain ⟨x, hxS⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    obtain ⟨y, t, hyt, hyteq⟩ := extract_two (by rw [card_erase_of_mem hxS, hScard] : (S.erase x).card = 2)
    have hyS : y ∈ S := mem_of_mem_erase (hyteq ▸ mem_insert_self y {t})
    have htS : t ∈ S := mem_of_mem_erase (hyteq ▸ mem_insert_of_mem (mem_singleton_self t))
    have hxy : x ≠ y := (mem_erase.mp (hyteq ▸ mem_insert_self y {t})).1.symm
    have hxt : x ≠ t := (mem_erase.mp (hyteq ▸ mem_insert_of_mem (mem_singleton_self t))).1.symm
    have getW : ∀ u ∈ R1, ∃ i : Fin 5, G.Adj u (w i) := by
      intro u hu
      obtain ⟨q, hq⟩ := Finset.card_pos.mp (by rw [(mem_filter.mp hu).2]; omega : 0 < (G.neighborFinset u ∩ W).card)
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (mem_inter.mp hq).2
      exact ⟨i, (mem_neighborFinset G _ _).mp (mem_inter.mp hq).1⟩
    obtain ⟨i, hxi⟩ := getW x (mem_inter.mp (hSsub hxS)).2
    obtain ⟨j, hyj⟩ := getW y (mem_inter.mp (hSsub hyS)).2
    obtain ⟨k, htk⟩ := getW t (mem_inter.mp (hSsub htS)).2
    have hzx : G.Adj z x := (mem_neighborFinset G _ _).mp (mem_inter.mp (hSsub hxS)).1
    have hzy : G.Adj z y := (mem_neighborFinset G _ _).mp (mem_inter.mp (hSsub hyS)).1
    have hzt : G.Adj z t := (mem_neighborFinset G _ _).mp (mem_inter.mp (hSsub htS)).1
    have hxR : x ∈ R := (mem_filter.mp (mem_inter.mp (hSsub hxS)).2).1
    have hyR : y ∈ R := (mem_filter.mp (mem_inter.mp (hSsub hyS)).2).1
    have htR : t ∈ R := (mem_filter.mp (mem_inter.mp (hSsub htS)).2).1
    exact fin5_no_triangle i j k
      (hpath2_R_adj_W x z y i j hxR hzR hyR hxy hzx.symm hzy hxi hyj)
      (hpath2_R_adj_W y z t j k hyR hzR htR hyt hzy.symm hzt hyj htk)
      (hpath2_R_adj_W x z t i k hxR hzR htR hxt hzx.symm hzt hxi htk)
  have hR1_le_2R0 : R1.card ≤ 2 * R0.card := by
    calc R1.card = ∑ _y ∈ R1, 1 := by simp
      _ ≤ ∑ y ∈ R1, (G.neighborFinset y ∩ R0).card := Finset.sum_le_sum hR1_to_R0
      _ = ∑ z ∈ R0, (G.neighborFinset z ∩ R1).card := sum_inter_comm G R1 R0
      _ ≤ ∑ _z ∈ R0, 2 := Finset.sum_le_sum hR0_degR1_le2
      _ = 2 * R0.card := by simp [mul_comm]
  -- Properties of R2: each a ∈ R2 has W-neighbors {w i, w (i+2)} and unique R-neighbor f(a) ∈ R1 ∪ R0
  have hR2_pair : ∀ a ∈ R2, ∃ i : Fin 5, G.Adj a (w i) ∧ G.Adj a (w (i + 2)) := by
    intro a ha
    have haR : a ∈ R := (mem_filter.mp ha).1
    obtain ⟨x, y, hxy, hxyeq⟩ := extract_two (mem_filter.mp ha).2
    have hx := hxyeq ▸ mem_insert_self x {y}
    have hy := hxyeq ▸ mem_insert_of_mem (mem_singleton_self y)
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (mem_inter.mp hx).2
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (mem_inter.mp hy).2
    have hai : G.Adj a (w i) := (mem_neighborFinset G _ _).mp (mem_inter.mp hx).1
    have haj : G.Adj a (w j) := (mem_neighborFinset G _ _).mp (mem_inter.mp hy).1
    have hij : i ≠ j := fun h => hxy (congrArg w h)
    have haC : a ∉ C := fun hc => (mem_sdiff.mp haR).2 (mem_union_left W hc)
    rcases fin5_adj_or_nonadj i j hij with h | (rfl | rfl)
    · exact (hrule1_sym i j a haC h hai.symm haj).elim
    · exact ⟨i, hai, haj⟩
    · exact ⟨i + 3, haj, by simpa [show (i + 3 : Fin 5) + 2 = i by fin_cases i <;> decide] using hai⟩
  have hR2_uniq : ∀ a ∈ R2, ∃ b ∈ R1 ∪ R0, G.Adj a b ∧ (G.neighborFinset a ∩ R) = {b} := by
    intro a ha
    have haR : a ∈ R := (mem_filter.mp ha).1
    have hdeg1 : (G.neighborFinset a ∩ R).card = 1 := by
      have := hR_deg_sum a haR; have := (mem_filter.mp ha).2; omega
    obtain ⟨b, hbeq⟩ := Finset.card_eq_one.mp hdeg1
    have hbmem : b ∈ G.neighborFinset a ∩ R := hbeq ▸ mem_singleton_self b
    have hab : G.Adj a b := (mem_neighborFinset G _ _).mp (mem_inter.mp hbmem).1
    have hbR : b ∈ R := (mem_inter.mp hbmem).2
    have hb_not_R2 : b ∉ R2 := by
      intro hb2
      obtain ⟨i, hai, hai2⟩ := hR2_pair a ha
      obtain ⟨j, hbj, hbj2⟩ := hR2_pair b hb2
      have h1 := hedge_R_adj_W a b i j haR hbR hab hai hbj
      have h2 := hedge_R_adj_W a b (i + 2) j haR hbR hab hai2 hbj
      have h3 := hedge_R_adj_W a b i (j + 2) haR hbR hab hai hbj2
      have h4 := hedge_R_adj_W a b (i + 2) (j + 2) haR hbR hab hai2 hbj2
      revert h1 h2 h3 h4; fin_cases i <;> fin_cases j <;> decide
    have hb10 : b ∈ R1 ∪ R0 := by
      have hle := hR_degW_le2 b hbR
      have hne2 : (G.neighborFinset b ∩ W).card ≠ 2 := fun h => hb_not_R2 (mem_filter.mpr ⟨hbR, h⟩)
      rcases (by omega : (G.neighborFinset b ∩ W).card = 1 ∨ (G.neighborFinset b ∩ W).card = 0) with h | h
      · exact mem_union_left R0 (mem_filter.mpr ⟨hbR, h⟩)
      · exact mem_union_right R1 (mem_filter.mpr ⟨hbR, h⟩)
    exact ⟨b, hb10, hab, hbeq⟩
  -- Two distinct a1, a2 ∈ R2 have distinct pairs, hence distinct R-neighbors, and their R-neighbors are non-adjacent!
  have hR2_distinct_pairs : ∀ a1 ∈ R2, ∀ a2 ∈ R2, a1 ≠ a2 → ∀ i j : Fin 5,
      G.Adj a1 (w i) → G.Adj a1 (w (i + 2)) → G.Adj a2 (w j) → G.Adj a2 (w (j + 2)) →
      ({i, i + 2} : Finset (Fin 5)) ≠ {j, j + 2} := by
    intro a1 _ a2 _ h12 i j h1i h1i2 h2j h2j2 heq
    have h2i : G.Adj a2 (w i) := by
      have : i ∈ ({j, j + 2} : Finset (Fin 5)) := heq ▸ mem_insert_self i {i + 2}
      simp only [mem_insert, mem_singleton] at this
      rcases this with rfl | rfl; exact h2j; exact h2j2
    have h2i2 : G.Adj a2 (w (i + 2)) := by
      have : i + 2 ∈ ({j, j + 2} : Finset (Fin 5)) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
      simp only [mem_insert, mem_singleton] at this
      rcases this with h | h; exact h ▸ h2j; exact h ▸ h2j2
    exact hno4 a1 (w i) a2 (w (i + 2)) h1i h2i.symm h2i2 h1i2.symm h12
      (hw_ne i (i + 2) (by fin_cases i <;> decide))
  have hR2_no_common_nbr : ∀ a1 ∈ R2, ∀ a2 ∈ R2, a1 ≠ a2 → ∀ b ∈ R, ¬ (G.Adj a1 b ∧ G.Adj a2 b) := by
    intro a1 ha1 a2 ha2 h12 b hbR ⟨h1b, h2b⟩
    obtain ⟨i, h1i, h1i2⟩ := hR2_pair a1 ha1
    obtain ⟨j, h2j, h2j2⟩ := hR2_pair a2 ha2
    have hne_p := hR2_distinct_pairs a1 ha1 a2 ha2 h12 i j h1i h1i2 h2j h2j2
    obtain ⟨p, hp, q, hq, hpq⟩ := fin5_two_pairs_nonadj i j hne_p
    have h1p : G.Adj a1 (w p) := by simp only [mem_insert, mem_singleton] at hp; rcases hp with rfl | rfl; exact h1i; exact h1i2
    have h2q : G.Adj a2 (w q) := by simp only [mem_insert, mem_singleton] at hq; rcases hq with rfl | rfl; exact h2j; exact h2j2
    exact hrule3_sym p q a1 b a2 (mem_filter.mp ha1).1 hbR (mem_filter.mp ha2).1 h12 hpq h1p.symm h1b h2b.symm h2q
  have hR2_nbrs_nonadj : ∀ a1 ∈ R2, ∀ a2 ∈ R2, a1 ≠ a2 → ∀ b1 ∈ R, ∀ b2 ∈ R,
      G.Adj a1 b1 → G.Adj a2 b2 → ¬ G.Adj b1 b2 := by
    intro a1 ha1 a2 ha2 h12 b1 hb1R b2 hb2R h1b1 h2b2 hb12
    have hb1_ne_a2 : b1 ≠ a2 := fun h => by
      have ha12 : G.Adj a1 a2 := h ▸ h1b1
      obtain ⟨b, hb10, _, hbeq⟩ := hR2_uniq a1 ha1
      have : a2 ∈ G.neighborFinset a1 ∩ R := mem_inter.mpr ⟨(mem_neighborFinset G _ _).mpr ha12, (mem_filter.mp ha2).1⟩
      rw [hbeq, mem_singleton] at this
      have ha2_not : a2 ∉ R1 ∪ R0 := by
        simp only [R1, R0, R2, mem_union, mem_filter] at ha2 ⊢; omega
      exact ha2_not (this ▸ hb10)
    have hb2_ne_a1 : b2 ≠ a1 := fun h => by
      have ha21 : G.Adj a2 a1 := h ▸ h2b2
      obtain ⟨b, hb10, _, hbeq⟩ := hR2_uniq a2 ha2
      have : a1 ∈ G.neighborFinset a2 ∩ R := mem_inter.mpr ⟨(mem_neighborFinset G _ _).mpr ha21, (mem_filter.mp ha1).1⟩
      rw [hbeq, mem_singleton] at this
      have ha1_not : a1 ∉ R1 ∪ R0 := by
        simp only [R1, R0, R2, mem_union, mem_filter] at ha1 ⊢; omega
      exact ha1_not (this ▸ hb10)
    obtain ⟨i, h1i, h1i2⟩ := hR2_pair a1 ha1
    obtain ⟨j, h2j, h2j2⟩ := hR2_pair a2 ha2
    have hne_p := hR2_distinct_pairs a1 ha1 a2 ha2 h12 i j h1i h1i2 h2j h2j2
    obtain ⟨p, hp, q, hq, hpq⟩ := fin5_two_pairs_adj i j hne_p
    have h1p : G.Adj a1 (w p) := by simp only [mem_insert, mem_singleton] at hp; rcases hp with rfl | rfl; exact h1i; exact h1i2
    have h2q : G.Adj a2 (w q) := by simp only [mem_insert, mem_singleton] at hq; rcases hq with rfl | rfl; exact h2j; exact h2j2
    exact hrule4_sym p q a1 b1 b2 a2 (mem_filter.mp ha1).1 hb1R hb2R (mem_filter.mp ha2).1
      hb2_ne_a1.symm h12 hb1_ne_a2 hpq h1p.symm h1b1 hb12 h2b2.symm h2q
  -- Hence |R2| ≤ 2!
  have hR2_le_R10 : R2.card ≤ (R1 ∪ R0).card := by
    have hf : ∀ a : V, a ∈ R2 → ∃ b ∈ R1 ∪ R0, G.Adj a b := fun a ha => by
      obtain ⟨b, hb, hab, _⟩ := hR2_uniq a ha; exact ⟨b, hb, hab⟩
    choose f hf_mem hf_adj using hf
    have hcard : R2.card ≤ (R1 ∪ R0).card :=
      Finset.card_le_card_of_injOn (fun a => if h : a ∈ R2 then f a h else a)
        (fun a ha => by simp only [Finset.mem_coe] at ha ⊢; simpa [ha] using hf_mem a ha)
        (fun a1 ha1 a2 ha2 heq => by
          simp only [Finset.mem_coe] at ha1 ha2
          simp only [ha1, ha2, dite_true] at heq
          by_contra h12
          have hbR : f a1 ha1 ∈ R := by
            rcases mem_union.mp (hf_mem a1 ha1) with h | h <;> exact (mem_filter.mp h).1
          exact hR2_no_common_nbr a1 ha1 a2 ha2 h12 (f a1 ha1) hbR ⟨hf_adj a1 ha1, by rw [heq]; exact hf_adj a2 ha2⟩)
    exact hcard
  have hd10 : Disjoint R1 R0 := Finset.disjoint_filter.mpr fun _ _ h1 h0 => by omega
  have hR2_le3 : R2.card ≤ 3 := by
    rw [card_union_of_disjoint hd10] at hR2_le_R10; omega
  have hR2_le2 : R2.card ≤ 2 := by
    by_contra hgt
    have hR2_eq3 : R2.card = 3 := by omega
    have hR10_eq3 : (R1 ∪ R0).card = 3 := by rw [card_union_of_disjoint hd10] at hR2_le_R10 ⊢; omega
    -- Then f : R2 → R1 ∪ R0 is a bijection, so R1 ∪ R0 is an independent set
    have hf' : ∀ a : V, a ∈ R2 → ∃ b ∈ R1 ∪ R0, G.Adj a b := fun a ha => by
      obtain ⟨b, hb, hab, _⟩ := hR2_uniq a ha; exact ⟨b, hb, hab⟩
    choose f hf_mem hf_adj using hf'
    have hbij : (R1 ∪ R0).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨b0, hb0⟩ := hbij
    -- Since f is injective from R2 (card 3) to R1 ∪ R0 (card 3), it is surjective
    let f' : V → V := fun a => if h : a ∈ R2 then f a h else a
    have himg_sub : R2.image f' ⊆ R1 ∪ R0 := by
      intro b hb; obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb; simpa [f', ha] using hf_mem a ha
    have himg_card : (R2.image f').card = 3 := by
      rw [Finset.card_image_of_injOn]
      · exact hR2_eq3
      · intro a1 ha1 a2 ha2 heq
        simp only [Finset.mem_coe] at ha1 ha2
        simp only [f', ha1, ha2, dite_true] at heq
        by_contra h12
        have hbR : f a1 ha1 ∈ R := by rcases mem_union.mp (hf_mem a1 ha1) with h | h <;> exact (mem_filter.mp h).1
        exact hR2_no_common_nbr a1 ha1 a2 ha2 h12 (f a1 ha1) hbR ⟨hf_adj a1 ha1, by rw [heq]; exact hf_adj a2 ha2⟩
    have himg_eq : R2.image f' = R1 ∪ R0 := Finset.eq_of_subset_of_card_le himg_sub (by omega)
    -- b0 ∈ R1 ∪ R0 has deg_R(b0) ≥ 2, so it has a neighbor z ∈ R other than its unique R2-preimage a0
    obtain ⟨a0, ha0, ha0eq⟩ := Finset.mem_image.mp (himg_eq.symm ▸ hb0)
    have ha0b0 : G.Adj a0 b0 := by simp only [f', ha0, dite_true] at ha0eq; exact ha0eq ▸ hf_adj a0 ha0
    have hb0R : b0 ∈ R := by rcases mem_union.mp hb0 with h | h <;> exact (mem_filter.mp h).1
    have hdegR_b0 : 2 ≤ (G.neighborFinset b0 ∩ R).card := by
      have := hR_deg_sum b0 hb0R
      rcases mem_union.mp hb0 with h | h
      · have := (mem_filter.mp h).2; omega
      · have := (mem_filter.mp h).2; omega
    have hex_z : ((G.neighborFinset b0 ∩ R).erase a0).Nonempty :=
      Finset.card_pos.mp (by rw [card_erase_of_mem (mem_inter.mpr ⟨(mem_neighborFinset G _ _).mpr ha0b0.symm, (mem_filter.mp ha0).1⟩)]; omega)
    obtain ⟨z, hz⟩ := hex_z
    have hza0 : z ≠ a0 := (mem_erase.mp hz).1
    have hb0z : G.Adj b0 z := (mem_neighborFinset G _ _).mp (mem_inter.mp (mem_of_mem_erase hz)).1
    have hzR : z ∈ R := (mem_inter.mp (mem_of_mem_erase hz)).2
    by_cases hz2 : z ∈ R2
    · exact hR2_no_common_nbr a0 ha0 z hz2 hza0.symm b0 hb0R ⟨ha0b0, hb0z.symm⟩
    · have hz10 : z ∈ R1 ∪ R0 := by
        have hle := hR_degW_le2 z hzR
        have hne2 : (G.neighborFinset z ∩ W).card ≠ 2 := fun h => hz2 (mem_filter.mpr ⟨hzR, h⟩)
        rcases (by omega : (G.neighborFinset z ∩ W).card = 1 ∨ (G.neighborFinset z ∩ W).card = 0) with h | h
        · exact mem_union_left R0 (mem_filter.mpr ⟨hzR, h⟩)
        · exact mem_union_right R1 (mem_filter.mpr ⟨hzR, h⟩)
      obtain ⟨a1, ha1, ha1eq⟩ := Finset.mem_image.mp (himg_eq.symm ▸ hz10)
      have ha1z : G.Adj a1 z := by simp only [f', ha1, dite_true] at ha1eq; exact ha1eq ▸ hf_adj a1 ha1
      have ha01 : a0 ≠ a1 := fun h => by
        subst h; simp only [f', ha0, dite_true] at ha0eq ha1eq
        exact hb0z.ne (ha0eq.symm.trans ha1eq)
      exact hR2_nbrs_nonadj a0 ha0 a1 ha1 ha01 b0 hb0R z hzR ha0b0 ha1z hb0z
  -- Arithmetic forces R2.card = 2, R1.card = 2, R0.card = 2!
  have h6 : 6 ≤ 2 * R2.card + R1.card := by rw [← heWR_eq]; exact heWR_ge6
  have h222 : R2.card = 2 ∧ R1.card = 2 ∧ R0.card = 2 := by omega
  -- Final kill of (2, 2, 2): let R0 = {z1, z2}
  obtain ⟨z1, z2, hz12, hR0eq⟩ := extract_two h222.2.2
  have hz1R0 : z1 ∈ R0 := hR0eq ▸ mem_insert_self z1 {z2}
  have hz2R0 : z2 ∈ R0 := hR0eq ▸ mem_insert_of_mem (mem_singleton_self z2)
  have hz1R : z1 ∈ R := (mem_filter.mp hz1R0).1
  have hz2R : z2 ∈ R := (mem_filter.mp hz2R0).1
  have hR12_card : R12.card = 4 := by
    have hd : Disjoint R1 R2 := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
    rw [card_union_of_disjoint hd]; omega
  have hR12_disj_R0 : Disjoint R12 R0 :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_filter.mpr fun _ _ h1 h0 => by omega,
      Finset.disjoint_filter.mpr fun _ _ h2 h0 => by omega⟩
  have hR_eq_12_0 : R12 ∪ R0 = R := by
    ext r; simp only [R12, R1, R2, R0, mem_union, mem_filter]
    constructor
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    · intro hr; have hle := hR_degW_le2 r hr
      rcases (by omega : (G.neighborFinset r ∩ W).card = 1 ∨ (G.neighborFinset r ∩ W).card = 2 ∨ (G.neighborFinset r ∩ W).card = 0) with h | h | h
      · exact Or.inl (Or.inl ⟨hr, h⟩)
      · exact Or.inl (Or.inr ⟨hr, h⟩)
      · exact Or.inr ⟨hr, h⟩
  have hz_degR : ∀ z ∈ R0, (G.neighborFinset z ∩ R).card = 3 := by
    intro z hz; have := hR_deg_sum z (mem_filter.mp hz).1; have := (mem_filter.mp hz).2; omega
  by_cases hadj12 : G.Adj z1 z2
  · -- z1 ~ z2: each has 2 neighbors in R12, disjoint (else C3), so together they cover all 4 of R12!
    have h1 : (G.neighborFinset z1 ∩ R12).card = 2 := by
      have heq : G.neighborFinset z1 ∩ R = insert z2 (G.neighborFinset z1 ∩ R12) := by
        ext x; simp only [mem_inter, mem_insert, mem_neighborFinset]
        constructor
        · rintro ⟨hxN, hxR⟩
          rw [← hR_eq_12_0, mem_union] at hxR
          rcases hxR with hx12 | hx0
          · exact Or.inr ⟨hxN, hx12⟩
          · rw [hR0eq, mem_insert, mem_singleton] at hx0
            rcases hx0 with rfl | rfl; exact (hxN.ne rfl).elim; exact Or.inl rfl
        · rintro (rfl | ⟨hxN, hx12⟩)
          · exact ⟨hadj12, hz2R⟩
          · exact ⟨hxN, hR_eq_12_0 ▸ mem_union_left R0 hx12⟩
      have hnot : z2 ∉ G.neighborFinset z1 ∩ R12 := fun h => Finset.disjoint_right.mp hR12_disj_R0 hz2R0 (mem_inter.mp h).2
      have h3 := hz_degR z1 hz1R0; rw [heq, card_insert_of_notMem hnot] at h3; omega
    have h2 : (G.neighborFinset z2 ∩ R12).card = 2 := by
      have heq : G.neighborFinset z2 ∩ R = insert z1 (G.neighborFinset z2 ∩ R12) := by
        ext x; simp only [mem_inter, mem_insert, mem_neighborFinset]
        constructor
        · rintro ⟨hxN, hxR⟩
          rw [← hR_eq_12_0, mem_union] at hxR
          rcases hxR with hx12 | hx0
          · exact Or.inr ⟨hxN, hx12⟩
          · rw [hR0eq, mem_insert, mem_singleton] at hx0
            rcases hx0 with rfl | rfl; exact Or.inl rfl; exact (hxN.ne rfl).elim
        · rintro (rfl | ⟨hxN, hx12⟩)
          · exact ⟨hadj12.symm, hz1R⟩
          · exact ⟨hxN, hR_eq_12_0 ▸ mem_union_left R0 hx12⟩
      have hnot : z1 ∉ G.neighborFinset z2 ∩ R12 := fun h => Finset.disjoint_right.mp hR12_disj_R0 hz1R0 (mem_inter.mp h).2
      have h3 := hz_degR z2 hz2R0; rw [heq, card_insert_of_notMem hnot] at h3; omega
    have hdisj12 : Disjoint (G.neighborFinset z1 ∩ R12) (G.neighborFinset z2 ∩ R12) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      exact htri ⟨z1, z2, x, hadj12, (mem_neighborFinset G _ _).mp (mem_inter.mp hx2).1,
        ((mem_neighborFinset G _ _).mp (mem_inter.mp hx1).1).symm⟩
    have hcov : (G.neighborFinset z1 ∩ R12) ∪ (G.neighborFinset z2 ∩ R12) = R12 := by
      apply Finset.eq_of_subset_of_card_le
      · exact Finset.union_subset inter_subset_right inter_subset_right
      · rw [card_union_of_disjoint hdisj12, h1, h2, hR12_card]
    obtain ⟨a1, a2, ha12, hR2eq⟩ := extract_two h222.1
    have ha1R2 : a1 ∈ R2 := hR2eq ▸ mem_insert_self a1 {a2}
    have ha2R2 : a2 ∈ R2 := hR2eq ▸ mem_insert_of_mem (mem_singleton_self a2)
    have ha1_cov : a1 ∈ (G.neighborFinset z1 ∩ R12) ∪ (G.neighborFinset z2 ∩ R12) := hcov.symm ▸ mem_union_right R1 ha1R2
    have ha2_cov : a2 ∈ (G.neighborFinset z1 ∩ R12) ∪ (G.neighborFinset z2 ∩ R12) := hcov.symm ▸ mem_union_right R1 ha2R2
    rcases mem_union.mp ha1_cov with h1a | h2a <;> rcases mem_union.mp ha2_cov with h1b | h2b
    · exact hR2_no_common_nbr a1 ha1R2 a2 ha2R2 ha12 z1 hz1R
        ⟨((mem_neighborFinset G _ _).mp (mem_inter.mp h1a).1).symm,
         ((mem_neighborFinset G _ _).mp (mem_inter.mp h1b).1).symm⟩
    · exact hR2_nbrs_nonadj a1 ha1R2 a2 ha2R2 ha12 z1 hz1R z2 hz2R
        ((mem_neighborFinset G _ _).mp (mem_inter.mp h1a).1).symm
        ((mem_neighborFinset G _ _).mp (mem_inter.mp h2b).1).symm hadj12
    · exact hR2_nbrs_nonadj a1 ha1R2 a2 ha2R2 ha12 z2 hz2R z1 hz1R
        ((mem_neighborFinset G _ _).mp (mem_inter.mp h2a).1).symm
        ((mem_neighborFinset G _ _).mp (mem_inter.mp h1b).1).symm hadj12.symm
    · exact hR2_no_common_nbr a1 ha1R2 a2 ha2R2 ha12 z2 hz2R
        ⟨((mem_neighborFinset G _ _).mp (mem_inter.mp h2a).1).symm,
         ((mem_neighborFinset G _ _).mp (mem_inter.mp h2b).1).symm⟩
  · -- z1 ≁ z2: each has 3 neighbors in R12 (card 4), so they share ≥ 2 neighbors → C4!
    have h1 : (G.neighborFinset z1 ∩ R12).card = 3 := by
      have heq : G.neighborFinset z1 ∩ R12 = G.neighborFinset z1 ∩ R := by
        ext x; simp only [mem_inter, mem_neighborFinset]
        constructor
        · rintro ⟨hxN, hx12⟩; exact ⟨hxN, hR_eq_12_0 ▸ mem_union_left R0 hx12⟩
        · rintro ⟨hxN, hxR⟩
          rw [← hR_eq_12_0, mem_union] at hxR
          rcases hxR with hx12 | hx0
          · exact ⟨hxN, hx12⟩
          · rw [hR0eq, mem_insert, mem_singleton] at hx0
            rcases hx0 with rfl | rfl; exact (hxN.ne rfl).elim; exact (hadj12 hxN).elim
      rw [heq, hz_degR z1 hz1R0]
    have h2 : (G.neighborFinset z2 ∩ R12).card = 3 := by
      have heq : G.neighborFinset z2 ∩ R12 = G.neighborFinset z2 ∩ R := by
        ext x; simp only [mem_inter, mem_neighborFinset]
        constructor
        · rintro ⟨hxN, hx12⟩; exact ⟨hxN, hR_eq_12_0 ▸ mem_union_left R0 hx12⟩
        · rintro ⟨hxN, hxR⟩
          rw [← hR_eq_12_0, mem_union] at hxR
          rcases hxR with hx12 | hx0
          · exact ⟨hxN, hx12⟩
          · rw [hR0eq, mem_insert, mem_singleton] at hx0
            rcases hx0 with rfl | rfl; exact (hadj12 hxN.symm).elim; exact (hxN.ne rfl).elim
      rw [heq, hz_degR z2 hz2R0]
    have hinter_ge2 : 2 ≤ ((G.neighborFinset z1 ∩ R12) ∩ (G.neighborFinset z2 ∩ R12)).card := by
      have hu := Finset.card_union_add_card_inter (G.neighborFinset z1 ∩ R12) (G.neighborFinset z2 ∩ R12)
      have hsub : (G.neighborFinset z1 ∩ R12) ∪ (G.neighborFinset z2 ∩ R12) ⊆ R12 :=
        Finset.union_subset inter_subset_right inter_subset_right
      have hle := Finset.card_le_card hsub
      omega
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hinter_ge2
    obtain ⟨x, y, hxy, hxyeq⟩ := extract_two hScard
    have hx := hSsub (hxyeq ▸ mem_insert_self x {y})
    have hy := hSsub (hxyeq ▸ mem_insert_of_mem (mem_singleton_self y))
    exact hno4 z1 x z2 y
      ((mem_neighborFinset G _ _).mp (mem_inter.mp (mem_inter.mp hx).1).1)
      ((mem_neighborFinset G _ _).mp (mem_inter.mp (mem_inter.mp hx).2).1).symm
      ((mem_neighborFinset G _ _).mp (mem_inter.mp (mem_inter.mp hy).2).1)
      ((mem_neighborFinset G _ _).mp (mem_inter.mp (mem_inter.mp hy).1).1).symm
      hz12 hxy

set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_Erdos64_erdos_64_R3_H2_R3_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro V G _ _ hcard10 hcard14 _hmin h2conn _hab3 hdeg heven_div
  classical
  by_contra hno
  have hno4 : ∀ a b c d : V, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → a ≠ c → b ≠ d → False :=
    fun _ _ _ _ => no_c4_of_no_pow2_cycle hno
  have heven : Fintype.card V % 2 = 0 := Nat.mod_eq_zero_of_dvd heven_div
  by_cases htri : ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a
  · -- Has a triangle: Leaf B proof for 10 < |V| ≤ 14
    obtain ⟨a, b, c, hab, hbc, hca⟩ := htri
    -- Extract external neighbors x ~ a, y ~ b, z ~ c
    have ha_er : ((G.neighborFinset a).erase b |>.erase c).card = 1 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hbc.ne.symm, (mem_neighborFinset G a c).mpr hca.symm⟩),
          card_erase_of_mem ((mem_neighborFinset G a b).mpr hab), card_neighborFinset_eq_degree, hdeg a]
    have hb_er : ((G.neighborFinset b).erase a |>.erase c).card = 1 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hca.ne, (mem_neighborFinset G b c).mpr hbc⟩),
          card_erase_of_mem ((mem_neighborFinset G b a).mpr hab.symm), card_neighborFinset_eq_degree, hdeg b]
    have hc_er : ((G.neighborFinset c).erase a |>.erase b).card = 1 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hab.ne.symm, (mem_neighborFinset G c b).mpr hbc.symm⟩),
          card_erase_of_mem ((mem_neighborFinset G c a).mpr hca), card_neighborFinset_eq_degree, hdeg c]
    obtain ⟨x, hxeq⟩ := Finset.card_eq_one.mp ha_er
    obtain ⟨y, hyeq⟩ := Finset.card_eq_one.mp hb_er
    obtain ⟨z, hzeq⟩ := Finset.card_eq_one.mp hc_er
    have hxm : x ∈ ((G.neighborFinset a).erase b).erase c := hxeq ▸ mem_singleton_self x
    have hym : y ∈ ((G.neighborFinset b).erase a).erase c := hyeq ▸ mem_singleton_self y
    have hzm : z ∈ ((G.neighborFinset c).erase a).erase b := hzeq ▸ mem_singleton_self z
    have hax : G.Adj a x := (mem_neighborFinset G a x).mp (mem_of_mem_erase (mem_of_mem_erase hxm))
    have hby : G.Adj b y := (mem_neighborFinset G b y).mp (mem_of_mem_erase (mem_of_mem_erase hym))
    have hcz : G.Adj c z := (mem_neighborFinset G c z).mp (mem_of_mem_erase (mem_of_mem_erase hzm))
    have hxb : x ≠ b := (mem_erase.mp (mem_of_mem_erase hxm)).1
    have hxc : x ≠ c := (mem_erase.mp hxm).1
    have hya : y ≠ a := (mem_erase.mp (mem_of_mem_erase hym)).1
    have hyc : y ≠ c := (mem_erase.mp hym).1
    have hza : z ≠ a := (mem_erase.mp (mem_of_mem_erase hzm)).1
    have hzb : z ≠ b := (mem_erase.mp hzm).1
    have hxy_ne : x ≠ y := fun h => hno4 a x b c hax (h ▸ hby.symm) hbc hca hab.ne hxc
    have hxz_ne : x ≠ z := fun h => hno4 a x c b hax (h ▸ hcz.symm) hbc.symm hab.symm hca.ne.symm hxb
    have hyz_ne : y ≠ z := fun h => hno4 b y c a hby (h ▸ hcz.symm) hca hab hbc.ne hya
    have hno_xy : ¬ G.Adj x y := fun h => hno4 a x y b hax h hby.symm hab.symm hya.symm hxb
    have hno_xz : ¬ G.Adj x z := fun h => hno4 a x z c hax h hcz.symm hca hza.symm hxc
    have hno_yz : ¬ G.Adj y z := fun h => hno4 b y z c hby h hcz.symm hbc.symm hzb.symm hyc
    have hTX_nodup : ([a, b, c, x, y, z] : List V).Nodup := by
      simp [hab.ne, hca.ne.symm, hax.ne, hya.symm, hza.symm, hbc.ne, hxb.symm, hby.ne, hzb.symm,
        hxc.symm, hyc.symm, hcz.ne, hxy_ne, hxz_ne, hyz_ne]
    obtain ⟨TX, hTX⟩ : ∃ s : Finset V, s = {a, b, c, x, y, z} := ⟨_, rfl⟩
    have hTX_card : TX.card = 6 := by
      rw [hTX]; simp [hab.ne, hca.ne.symm, hax.ne, hya.symm, hza.symm, hbc.ne, hxb.symm, hby.ne, hzb.symm,
        hxc.symm, hyc.symm, hcz.ne, hxy_ne, hxz_ne, hyz_ne]
    have hT_nbrs : G.neighborFinset a = {b, c, x} ∧ G.neighborFinset b = {a, c, y} ∧ G.neighborFinset c = {a, b, z} := by
      refine ⟨?_, ?_, ?_⟩
      · refine (Finset.eq_of_subset_of_card_le ?_ (by rw [card_neighborFinset_eq_degree, hdeg a]; simp [hbc.ne, hxb.symm, hxc.symm])).symm
        intro w hw; simp only [mem_insert, mem_singleton] at hw
        rcases hw with h | h | h
        · rw [h]; exact (mem_neighborFinset G a b).mpr hab
        · rw [h]; exact (mem_neighborFinset G a c).mpr hca.symm
        · rw [h]; exact (mem_neighborFinset G a x).mpr hax
      · refine (Finset.eq_of_subset_of_card_le ?_ (by rw [card_neighborFinset_eq_degree, hdeg b]; simp [hca.ne.symm, hya.symm, hyc.symm])).symm
        intro w hw; simp only [mem_insert, mem_singleton] at hw
        rcases hw with h | h | h
        · rw [h]; exact (mem_neighborFinset G b a).mpr hab.symm
        · rw [h]; exact (mem_neighborFinset G b c).mpr hbc
        · rw [h]; exact (mem_neighborFinset G b y).mpr hby
      · refine (Finset.eq_of_subset_of_card_le ?_ (by rw [card_neighborFinset_eq_degree, hdeg c]; simp [hab.ne, hza.symm, hzb.symm])).symm
        intro w hw; simp only [mem_insert, mem_singleton] at hw
        rcases hw with h | h | h
        · rw [h]; exact (mem_neighborFinset G c a).mpr hca
        · rw [h]; exact (mem_neighborFinset G c b).mpr hbc.symm
        · rw [h]; exact (mem_neighborFinset G c z).mpr hcz
    obtain ⟨W, hW⟩ : ∃ s, s = Finset.univ \ TX := ⟨_, rfl⟩
    obtain ⟨Nx, hNx⟩ : ∃ s, s = G.neighborFinset x ∩ W := ⟨_, rfl⟩
    obtain ⟨Ny, hNy⟩ : ∃ s, s = G.neighborFinset y ∩ W := ⟨_, rfl⟩
    obtain ⟨Nz, hNz⟩ : ∃ s, s = G.neighborFinset z ∩ W := ⟨_, rfl⟩
    have hNx_c : Nx.card = 2 := by
      have hxTX : G.neighborFinset x ∩ TX = {a} := by
        ext w; rw [hTX]; simp only [mem_inter, mem_neighborFinset, mem_insert, mem_singleton]
        constructor
        · rintro ⟨hxw, h | h | h | h | h | h⟩
          · exact h
          · rw [h] at hxw; exact (hno4 a x b c hax hxw hbc hca hab.ne hxc).elim
          · rw [h] at hxw; exact (hno4 a x c b hax hxw hbc.symm hab.symm hca.ne.symm hxb).elim
          · rw [h] at hxw; exact (hxw.ne rfl).elim
          · rw [h] at hxw; exact (hno_xy hxw).elim
          · rw [h] at hxw; exact (hno_xz hxw).elim
        · rintro h; rw [h]; exact ⟨hax.symm, Or.inl rfl⟩
      have : Nx = G.neighborFinset x \ TX := by rw [hNx, hW]; ext w; simp [and_comm]
      rw [this, card_sdiff, inter_comm, hxTX, card_neighborFinset_eq_degree, hdeg x, card_singleton]
    have hNy_c : Ny.card = 2 := by
      have hyTX : G.neighborFinset y ∩ TX = {b} := by
        ext w; rw [hTX]; simp only [mem_inter, mem_neighborFinset, mem_insert, mem_singleton]
        constructor
        · rintro ⟨hyw, h | h | h | h | h | h⟩
          · rw [h] at hyw; exact (hno4 b y a c hby hyw hca.symm hbc.symm hab.ne.symm hyc).elim
          · exact h
          · rw [h] at hyw; exact (hno4 b y c a hby hyw hca hab hbc.ne hya).elim
          · rw [h] at hyw; exact (hno_xy hyw.symm).elim
          · rw [h] at hyw; exact (hyw.ne rfl).elim
          · rw [h] at hyw; exact (hno_yz hyw).elim
        · rintro h; rw [h]; exact ⟨hby.symm, Or.inr (Or.inl rfl)⟩
      have : Ny = G.neighborFinset y \ TX := by rw [hNy, hW]; ext w; simp [and_comm]
      rw [this, card_sdiff, inter_comm, hyTX, card_neighborFinset_eq_degree, hdeg y, card_singleton]
    have hNz_c : Nz.card = 2 := by
      have hzTX : G.neighborFinset z ∩ TX = {c} := by
        ext w; rw [hTX]; simp only [mem_inter, mem_neighborFinset, mem_insert, mem_singleton]
        constructor
        · rintro ⟨hzw, h | h | h | h | h | h⟩
          · rw [h] at hzw; exact (hno4 c z a b hcz hzw hab hbc hca.ne hzb).elim
          · rw [h] at hzw; exact (hno4 c z b a hcz hzw hab.symm hca.symm hbc.ne.symm hza).elim
          · exact h
          · rw [h] at hzw; exact (hno_xz hzw.symm).elim
          · rw [h] at hzw; exact (hno_yz hzw.symm).elim
          · rw [h] at hzw; exact (hzw.ne rfl).elim
        · rintro h; rw [h]; exact ⟨hcz.symm, Or.inr (Or.inr (Or.inl rfl))⟩
      have : Nz = G.neighborFinset z \ TX := by rw [hNz, hW]; ext w; simp [and_comm]
      rw [this, card_sdiff, inter_comm, hzTX, card_neighborFinset_eq_degree, hdeg z, card_singleton]
    -- Split on whether Nx, Ny, Nz are pairwise disjoint!
    by_cases hxy_d : Disjoint Nx Ny
    · by_cases hxz_d : Disjoint Nx Nz
      · by_cases hyz_d : Disjoint Ny Nz
        · -- Case 1: pairwise disjoint!
          exact case1_disjoint G hcard10 (by omega) heven hdeg hno hno4 a b c x y z hab hbc hca hax hby hcz
            TX W Nx Ny Nz hTX hTX_card hTX_nodup hW hNx hNy hNz hNx_c hNy_c hNz_c hxy_d hxz_d hyz_d hT_nbrs
            (fun u' v' p q r hcases hrW hrNx hrNy hrNz hpr hrq => by
              have hneTX : ∀ w ∈ W, ∀ t ∈ TX, w ≠ t := fun w hw t ht h => (mem_sdiff.mp (hW ▸ hw)).2 (h ▸ ht)
              have haTX : a ∈ TX := hTX ▸ by simp
              have hbTX : b ∈ TX := hTX ▸ by simp
              have hcTX : c ∈ TX := hTX ▸ by simp
              have hxTX : x ∈ TX := hTX ▸ by simp
              have hyTX : y ∈ TX := hTX ▸ by simp
              have hzTX : z ∈ TX := hTX ▸ by simp
              rcases hcases with ⟨_, _, hp, hq⟩ | ⟨_, _, hp, hq⟩ | ⟨_, _, hp, hq⟩
              · have hpW := (mem_inter.mp (hNx ▸ hp)).2; have hqW := (mem_inter.mp (hNy ▸ hq)).2
                have hxp := (mem_neighborFinset G x p).mp (mem_inter.mp (hNx ▸ hp)).1
                have hyq := (mem_neighborFinset G y q).mp (mem_inter.mp (hNy ▸ hq)).1
                have hpq : p ≠ q := fun h => Finset.disjoint_left.mp hxy_d hp (h ▸ hq)
                exact no_c8_of_no_pow2_cycle hno hxp hpr hrq hyq.symm hby.symm hbc hca hax
                  (by
                    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq, List.nodup_nil,
                      not_false_eq_true, and_true]
                    refine ⟨⟨(hneTX p hpW x hxTX).symm, (hneTX r hrW x hxTX).symm, (hneTX q hqW x hxTX).symm,
                             hxy_ne, hxb, hxc, hax.ne.symm⟩,
                            ⟨hpr.ne, hpq, hneTX p hpW y hyTX, hneTX p hpW b hbTX, hneTX p hpW c hcTX, hneTX p hpW a haTX⟩,
                            ⟨hrq.ne, hneTX r hrW y hyTX, hneTX r hrW b hbTX, hneTX r hrW c hcTX, hneTX r hrW a haTX⟩,
                            ⟨hneTX q hqW y hyTX, hneTX q hqW b hbTX, hneTX q hqW c hcTX, hneTX q hqW a haTX⟩,
                            ⟨hby.ne.symm, hyc, hya⟩, ⟨hbc.ne, hab.ne.symm⟩, hca.ne⟩)
              · have hpW := (mem_inter.mp (hNx ▸ hp)).2; have hqW := (mem_inter.mp (hNz ▸ hq)).2
                have hxp := (mem_neighborFinset G x p).mp (mem_inter.mp (hNx ▸ hp)).1
                have hzq := (mem_neighborFinset G z q).mp (mem_inter.mp (hNz ▸ hq)).1
                have hpq : p ≠ q := fun h => Finset.disjoint_left.mp hxz_d hp (h ▸ hq)
                exact no_c8_of_no_pow2_cycle hno hxp hpr hrq hzq.symm hcz.symm hbc.symm hab.symm hax
                  (by
                    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq, List.nodup_nil,
                      not_false_eq_true, and_true]
                    refine ⟨⟨(hneTX p hpW x hxTX).symm, (hneTX r hrW x hxTX).symm, (hneTX q hqW x hxTX).symm,
                             hxz_ne, hxc, hxb, hax.ne.symm⟩,
                            ⟨hpr.ne, hpq, hneTX p hpW z hzTX, hneTX p hpW c hcTX, hneTX p hpW b hbTX, hneTX p hpW a haTX⟩,
                            ⟨hrq.ne, hneTX r hrW z hzTX, hneTX r hrW c hcTX, hneTX r hrW b hbTX, hneTX r hrW a haTX⟩,
                            ⟨hneTX q hqW z hzTX, hneTX q hqW c hcTX, hneTX q hqW b hbTX, hneTX q hqW a haTX⟩,
                            ⟨hcz.ne.symm, hzb, hza⟩, ⟨hbc.ne.symm, hca.ne⟩, hab.ne.symm⟩)
              · have hpW := (mem_inter.mp (hNy ▸ hp)).2; have hqW := (mem_inter.mp (hNz ▸ hq)).2
                have hyp := (mem_neighborFinset G y p).mp (mem_inter.mp (hNy ▸ hp)).1
                have hzq := (mem_neighborFinset G z q).mp (mem_inter.mp (hNz ▸ hq)).1
                have hpq : p ≠ q := fun h => Finset.disjoint_left.mp hyz_d hp (h ▸ hq)
                exact no_c8_of_no_pow2_cycle hno hyp hpr hrq hzq.symm hcz.symm hca hab hby
                  (by
                    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq, List.nodup_nil,
                      not_false_eq_true, and_true]
                    refine ⟨⟨(hneTX p hpW y hyTX).symm, (hneTX r hrW y hyTX).symm, (hneTX q hqW y hyTX).symm,
                             hyz_ne, hyc, hya, hby.ne.symm⟩,
                            ⟨hpr.ne, hpq, hneTX p hpW z hzTX, hneTX p hpW c hcTX, hneTX p hpW a haTX, hneTX p hpW b hbTX⟩,
                            ⟨hrq.ne, hneTX r hrW z hzTX, hneTX r hrW c hcTX, hneTX r hrW a haTX, hneTX r hrW b hbTX⟩,
                            ⟨hneTX q hqW z hzTX, hneTX q hqW c hcTX, hneTX q hqW a haTX, hneTX q hqW b hbTX⟩,
                            ⟨hcz.ne.symm, hza, hzb⟩, ⟨hca.ne, hbc.ne.symm⟩, hab.ne⟩))
        · -- u ∈ Ny ∩ Nz: swap (a, x) <-> (c, z) so u ∈ Nx' ∩ Ny'!
          rw [Finset.not_disjoint_iff] at hyz_d; obtain ⟨u, huy_m, huz_m⟩ := hyz_d
          have huW := (mem_inter.mp (hNy ▸ huy_m)).2
          have huy := ((mem_neighborFinset G y u).mp (mem_inter.mp (hNy ▸ huy_m)).1).symm
          have huz := ((mem_neighborFinset G z u).mp (mem_inter.mp (hNz ▸ huz_m)).1).symm
          have hTX' : TX = {c, b, a, z, y, x} := by
            rw [hTX]; ext w; simp only [mem_insert, mem_singleton]; constructor <;> (rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp)
          have hnd' : ([c, b, a, z, y, x] : List V).Nodup := by
            simp [hbc.ne.symm, hca.ne, hcz.ne, hyc.symm, hxc.symm, hab.ne.symm, hzb.symm, hby.ne, hxb.symm,
              hza.symm, hya.symm, hax.ne, hyz_ne.symm, hxz_ne.symm, hxy_ne.symm]
          exact case2_shared G hcard10 hcard14 hdeg h2conn hno hno4 c b a z y x u hbc.symm hab.symm hca.symm
            hcz hby hax huz huy TX W hTX' hTX_card hnd' hW huW ⟨fun h => hno_yz h.symm, fun h => hno_xz h.symm, fun h => hno_xy h.symm⟩
            ⟨by rw [hT_nbrs.2.2]; ext w; simp only [mem_insert, mem_singleton]; constructor <;> (rintro (rfl | rfl | rfl) <;> simp),
             by rw [hT_nbrs.2.1]; ext w; simp only [mem_insert, mem_singleton]; constructor <;> (rintro (rfl | rfl | rfl) <;> simp),
             by rw [hT_nbrs.1]; ext w; simp only [mem_insert, mem_singleton]; constructor <;> (rintro (rfl | rfl | rfl) <;> simp)⟩
      · -- u ∈ Nx ∩ Nz: swap (b, y) <-> (c, z) so u ∈ Nx ∩ Ny'!
        rw [Finset.not_disjoint_iff] at hxz_d; obtain ⟨u, hux_m, huz_m⟩ := hxz_d
        have huW := (mem_inter.mp (hNx ▸ hux_m)).2
        have hux := ((mem_neighborFinset G x u).mp (mem_inter.mp (hNx ▸ hux_m)).1).symm
        have huz := ((mem_neighborFinset G z u).mp (mem_inter.mp (hNz ▸ huz_m)).1).symm
        have hTX' : TX = {a, c, b, x, z, y} := by
          rw [hTX]; ext w; simp only [mem_insert, mem_singleton]; constructor <;> (rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp)
        have hnd' : ([a, c, b, x, z, y] : List V).Nodup := by
          simp [hca.ne.symm, hab.ne, hax.ne, hza.symm, hya.symm, hbc.ne.symm, hxc.symm, hcz.ne, hyc.symm,
            hxb.symm, hzb.symm, hby.ne, hxz_ne, hxy_ne, hyz_ne.symm]
        exact case2_shared G hcard10 hcard14 hdeg h2conn hno hno4 a c b x z y u hca.symm hbc.symm hab.symm
          hax hcz hby hux huz TX W hTX' hTX_card hnd' hW huW ⟨hno_xz, hno_xy, fun h => hno_yz h.symm⟩
          ⟨by rw [hT_nbrs.1]; ext w; simp only [mem_insert, mem_singleton]; constructor <;> (rintro (rfl | rfl | rfl) <;> simp),
           hT_nbrs.2.2, hT_nbrs.2.1⟩
    · -- u ∈ Nx ∩ Ny directly!
      rw [Finset.not_disjoint_iff] at hxy_d; obtain ⟨u, hux_m, huy_m⟩ := hxy_d
      have huW := (mem_inter.mp (hNx ▸ hux_m)).2
      have hux := ((mem_neighborFinset G x u).mp (mem_inter.mp (hNx ▸ hux_m)).1).symm
      have huy := ((mem_neighborFinset G y u).mp (mem_inter.mp (hNy ▸ huy_m)).1).symm
      exact case2_shared G hcard10 hcard14 hdeg h2conn hno hno4 a b c x y z u hab hbc hca hax hby hcz hux huy
        TX W hTX hTX_card hTX_nodup hW huW ⟨hno_xy, hno_xz, hno_yz⟩ hT_nbrs
  
  · -- Triangle-free: Leaf A proof (works for all |V| ≤ 16!)
    have hcard16 : Fintype.card V ≤ 16 := by omega
    have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    by_cases hc5 : ∃ v : Fin 5 → V, Function.Injective v ∧ ∀ i : Fin 5, G.Adj (v i) (v (i + 1))
    · obtain ⟨v, hv_inj, hv_adj⟩ := hc5
      exact c5_impossible G hcard16 heven hdeg htri hno v hv_inj hv_adj
    · exact girth6_impossible G hcard16 hne hdeg htri hno hc5

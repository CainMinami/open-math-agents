import OMAReductions.R_OeisA261627_conjecture_2_R1_H2_R1_H2_R1

-- Source: https://oeis.org/A261627, Zhi-Wei Sun, second conjecture.
-- Credit: @ihateSAS for R1 and @walterreade for the interval splits.
-- Each row gives two distinct prime parameters, in increasing order.
private def witnesses : List (ℕ × ℕ) :=
  [(31,73), (5,23), (11,47), (17,47), (13,43), (13,37), (31,67), (23,41), (3,29), (2,107),
   (43,73), (3,31), (37,151), (2,17), (3,23), (17,47), (37,67), (31,61), (13,79), (41,71),
   (11,29), (5,23), (31,61), (7,37), (13,43), (17,29), (11,47), (11,23), (19,61), (19,67),
   (19,103), (11,113), (17,41), (2,53), (19,67), (37,43), (31,61), (11,23), (29,59), (5,17),
   (61,79), (3,13), (7,31), (53,59), (29,53), (17,59), (37,97), (43,163), (19,73), (2,17),
   (3,59), (11,23), (7,37), (3,43), (19,43), (2,23), (11,41), (5,11), (43,103), (7,127),
   (13,79), (41,53), (5,11), (17,29), (19,97), (7,37), (31,97), (11,71), (11,53), (2,47),
   (13,19), (13,31), (7,37), (29,47), (23,59), (2,23), (67,127), (3,31), (31,43), (11,71),
   (3,29), (53,71), (37,67), (3,13), (13,37), (2,17), (71,137), (5,11), (31,43), (37,67),
   (19,43), (5,83), (5,41), (23,107), (7,37), (7,19), (61,67), (23,41), (3,11), (11,17),
   (19,43), (43,61), (7,31), (23,29), (5,17), (17,29), (61,97), (13,151), (13,31), (5,11),
   (11,23), (23,101), (31,67), (3,13), (7,19), (17,53), (17,71), (11,23), (31,61), (19,79),
   (13,43), (11,71), (41,191), (59,173), (7,37), (3,19), (7,31), (41,83), (11,29), (5,17),
   (13,31), (151,163), (67,211), (17,23), (5,53), (2,53), (7,127), (3,43), (19,61), (5,11),
   (3,23), (11,23), (61,127), (3,7), (13,79), (2,23), (17,101), (5,83), (19,31), (79,97),
   (13,73), (5,53), (5,11), (17,23), (7,13), (73,103), (151,277), (5,53), (3,29), (2,41),
   (19,31), (3,31), (151,157), (2,23), (3,23), (17,29), (37,151), (103,151), (31,73), (5,11),
   (29,53), (53,71), (7,31), (7,13), (13,67), (17,23), (11,47), (11,23), (13,31), (31,61),
   (19,43), (11,41), (5,17), (59,89), (7,19), (19,43), (157,337), (11,53), (3,11), (17,29),
   (13,31), (181,193), (7,31), (47,53), (5,29), (59,83), (7,67), (73,163), (43,79), (5,11),
   (3,23), (23,53), (61,151), (3,19), (19,43), (2,29), (17,41), (101,113), (61,79), (31,61),
   (13,103), (5,23), (11,131), (29,47), (7,73), (13,43), (31,61), (83,101), (29,53), (11,29),
   (43,73), (61,103), (151,211), (17,23), (17,23), (47,53), (37,61), (43,73), (43,73), (107,149),
   (11,41), (5,23), (31,67), (7,37), (13,37), (17,29), (71,107), (41,53), (19,31), (19,31),
   (79,103), (11,71), (101,191), (2,29), (43,97), (13,43), (61,127), (23,53), (29,59), (47,71),
   (43,103), (3,31), (67,157), (17,23), (47,53), (29,59), (37,97), (151,163), (13,19), (2,29),
   (41,53), (83,113), (7,97), (73,103), (43,67), (2,59), (5,11), (23,53), (79,109), (31,61),
   (31,73), (41,53), (5,71), (2,17), (13,19), (43,67), (31,37), (5,11), (23,113), (17,41),
   (13,19), (3,13), (37,61), (47,59), (17,23), (23,83), (31,67), (13,43), (13,19), (2,137),
   (23,29), (11,131), (7,127), (13,19), (19,97), (2,53), (5,11), (11,71), (43,79), (7,67)]

private abbrev hit (n p : ℕ) : Prop :=
  p.Prime ∧
  let k := p * (if n % 2 = 1 then 1 else 2) - 1
  k < n ∧ Nat.Prime (n - k) ∧ Nat.Prime (n + k)

private abbrev valid (n : ℕ) (w : ℕ × ℕ) : Prop :=
  w.1 < w.2 ∧ w.2 ≤ n ∧ hit n w.1 ∧ hit n w.2

private def block (b : ℕ) : Bool :=
  (List.range 20).all fun j =>
    decide (valid (301 + (20*b+j)) (witnesses.getD (20*b+j) (0,0)))

set_option maxRecDepth 4096 in
private theorem cert0 : block 0 = true := by decide +kernel
set_option maxRecDepth 4096 in
private theorem cert1 : block 1 = true := by decide +kernel
set_option maxRecDepth 4096 in
private theorem cert2 : block 2 = true := by decide +kernel
set_option maxRecDepth 4096 in
private theorem cert3 : block 3 = true := by decide +kernel
set_option maxRecDepth 4096 in
private theorem cert4 : block 4 = true := by decide +kernel
set_option maxRecDepth 4096 in
private theorem cert5 : block 5 = true := by decide +kernel
set_option maxRecDepth 4096 in
private theorem cert6 : block 6 = true := by decide +kernel
set_option maxRecDepth 4096 in
private theorem cert7 : block 7 = true := by decide +kernel
set_option maxRecDepth 4096 in
private theorem cert8 : block 8 = true := by decide +kernel
set_option maxRecDepth 4096 in
private theorem cert9 : block 9 = true := by decide +kernel
set_option maxRecDepth 4096 in
private theorem cert10 : block 10 = true := by decide +kernel
set_option maxRecDepth 4096 in
private theorem cert11 : block 11 = true := by decide +kernel
set_option maxRecDepth 4096 in
private theorem cert12 : block 12 = true := by decide +kernel
set_option maxRecDepth 4096 in
private theorem cert13 : block 13 = true := by decide +kernel
set_option maxRecDepth 4096 in
private theorem cert14 : block 14 = true := by decide +kernel

private theorem has_pair (n : ℕ) (lo : 300 < n) (hi : n ≤ 600) :
    ∃ w, valid n w := by
  have cert : ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14] : List ℕ).all block = true := by
    simp only [List.all_cons, cert0, cert1, cert2, cert3, cert4, cert5, cert6, cert7, cert8, cert9, cert10, cert11, cert12, cert13, cert14,
      Bool.true_and, List.all_nil]
  rw [← show List.range 15 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14] by decide] at cert
  let i := n - 301
  have hi' : i < 300 := by dsimp [i]; omega
  have row := List.all_eq_true.1 cert (i / 20) (List.mem_range.2 (by omega))
  unfold block at row
  have h := of_decide_eq_true (List.all_eq_true.1 row (i % 20) (List.mem_range.2 (by omega)))
  rw [Nat.div_add_mod i 20, show 301 + i = n by dsimp [i]; omega] at h
  exact ⟨_, h⟩

theorem OMA.solution : OMA.R_OeisA261627_conjecture_2_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi h
  obtain ⟨⟨u,v⟩, hw⟩ := has_pair n lo hi
  obtain ⟨huv, hv, pu, pv⟩ := hw
  change u < v at huv
  change v ≤ n at hv
  have hpu : hit n u := pu
  have hpv : hit n v := pv
  have sub : ({u,v} : Finset ℕ) ⊆ (Finset.range (n + 1)).filter (hit n) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpu⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpv⟩
  have two : 2 ≤ OeisA261627.a n := by
    have hc := Finset.card_le_card sub
    rw [Finset.card_pair huv.ne] at hc
    exact hc
  omega

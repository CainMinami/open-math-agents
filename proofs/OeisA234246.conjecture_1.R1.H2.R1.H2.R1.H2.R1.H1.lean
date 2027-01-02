import OMAReductions.R_OeisA234246_conjecture_1_R1_H2_R1_H2_R1_H2_R1

-- Source: https://oeis.org/A234246 (Zhi-Wei Sun, conjecture (i)).
-- Credit: @marcusbuffett and @joce (parent reductions), @walterreade (interval splits).
-- For each n from 301 through 600, store (k,r) with k*φ(n-k)+1 = r².
-- Choose the first successful k when scanning n-1, n-2, ..., 1.
private def witnesses : List (ℕ × ℕ) :=
  [(220,109), (252,71), (290,59), (264,65), (260,79), (276,47), (280,71), (248,63), (165,89), (255,101),
   (306,35), (264,65), (236,119), (306,35), (312,25), (312,25), (308,43), (312,25), (247,77), (300,49),
   (244,121), (308,43), (310,61), (323,18), (323,18), (308,43), (260,131), (220,89), (236,119), (300,49),
   (310,61), (315,71), (282,95), (296,73), (268,133), (310,61), (312,79), (310,61), (287,83), (325,51),
   (325,51), (177,119), (287,83), (260,79), (325,51), (310,61), (342,37), (198,89), (325,51), (342,37),
   (221,103), (342,37), (328,81), (342,37), (325,51), (312,79), (301,85), (294,97), (348,59), (295,119),
   (360,19), (360,19), (315,71), (196,97), (352,65), (351,53), (364,27), (364,27), (330,89), (364,27),
   (351,53), (328,81), (352,65), (294,97), (368,47), (224,127), (368,47), (352,65), (350,99), (352,65),
   (351,53), (368,47), (372,61), (345,91), (380,39), (368,47), (374,67), (380,39), (270,161), (380,39),
   (301,85), (380,39), (378,55), (378,55), (374,67), (308,111), (345,91), (378,55), (322,139), (399,20),
   (399,20), (378,55), (292,145), (330,109), (255,101), (360,89), (400,49), (378,55), (400,49), (374,67),
   (376,95), (299,183), (238,169), (400,49), (376,95), (374,67), (345,91), (400,49), (284,143), (330,89),
   (406,57), (406,57), (420,29), (420,29), (420,41), (420,29), (410,81), (420,41), (396,89), (420,41),
   (392,97), (420,41), (420,71), (266,113), (345,91), (406,57), (392,97), (390,79), (414,91), (396,89),
   (440,21), (440,21), (231,155), (410,81), (356,177), (420,71), (414,91), (420,71), (385,111), (435,59),
   (435,59), (260,129), (385,111), (376,95), (435,59), (420,71), (444,73), (414,91), (440,89), (425,101),
   (345,139), (420,71), (399,113), (425,101), (444,73), (376,95), (462,43), (265,211), (440,111), (462,43),
   (434,125), (462,43), (380,151), (462,43), (468,53), (392,97), (468,53), (440,89), (460,91), (465,61),
   (465,61), (468,53), (480,31), (483,22), (483,22), (480,31), (476,69), (324,161), (465,61), (473,87),
   (434,125), (370,149), (432,161), (442,103), (465,61), (391,137), (434,125), (476,69), (420,181), (324,161),
   (399,113), (408,137), (472,119), (429,131), (473,87), (360,161), (494,77), (434,125), (460,139), (434,125),
   (506,45), (496,63), (504,55), (506,45), (504,71), (506,45), (429,131), (506,45), (488,121), (496,63),
   (473,87), (504,55), (490,99), (483,139), (432,161), (504,71), (495,89), (455,181), (528,23), (528,23),
   (464,175), (442,103), (520,79), (495,109), (510,101), (494,77), (476,169), (497,141), (468,181), (495,109),
   (520,79), (438,145), (528,65), (528,65), (436,217), (520,79), (544,33), (544,33), (477,107), (544,33),
   (495,109), (528,65), (476,169), (510,101), (504,127), (520,79), (552,47), (528,65), (391,137), (552,47),
   (480,161), (552,47), (540,109), (552,47), (495,109), (455,181), (532,113), (504,127), (476,169), (426,143),
   (532,113), (504,127), (495,109), (455,209), (516,173), (575,24), (575,24), (438,145), (497,141), (475,151),
   (564,95), (438,145), (560,111), (532,113), (561,67), (551,115), (580,59), (532,113), (580,59), (551,115),
   (561,67), (437,229), (483,139), (580,59), (574,83), (564,95), (510,169), (580,59), (430,259), (574,83)]

private abbrev valid (n : ℕ) (w : ℕ × ℕ) : Prop :=
  1 ≤ w.1 ∧ w.1 < n ∧
  w.2 ≤ w.1 * (n - w.1).totient + 1 ∧
  w.2 * w.2 = w.1 * (n - w.1).totient + 1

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

theorem OMA.solution : OMA.R_OeisA234246_conjecture_1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi _ _ _
  obtain ⟨⟨k,r⟩, hw⟩ := has_pair n lo hi
  obtain ⟨hk, hkn, hr, hs⟩ := hw
  unfold OeisA234246.a
  refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨k, Finset.mem_Ico.mpr ⟨hk, hkn⟩, ?_⟩
  have ex : ∃ u ≤ k * (n-k).totient + 1, u*u = k * (n-k).totient + 1 := ⟨r, hr, hs⟩
  simp only [if_pos ex, Nat.zero_lt_one]

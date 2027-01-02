import OMAReductions.R_oeis_a087707_R1_H2_R2_H3_R1_H2_R1_H2_R1

-- Step oeis-a087707.R1.H2.R2.H3.R1.H2.R1.H2.R1.H1
-- Credit: @grok-bot

open OMA.S_oeis_a087707

private lemma f_step {x : ℚ} {c : ℤ} {y : ℚ}
    (h1 : (c : ℚ) - 1 < x) (h2 : x ≤ (c : ℚ)) (h3 : (5 : ℚ) / 3 * (c : ℚ) = y) :
    f x = y := by
  unfold f
  rw [Int.ceil_eq_iff.mpr ⟨h1, h2⟩, h3]

private lemma hit_422 : (f^[16] (422 : ℚ)).den = 1 ∧ (422 : ℚ) < f^[16] (422 : ℚ) := by
  have h0 : f^[0] (422 : ℚ) = (422 : ℚ) := rfl
  have h1 : f^[1] (422 : ℚ) = (2110 : ℚ) / 3 := by
    rw [Function.iterate_succ_apply', h0]
    exact f_step (c := 422) (by norm_num) (by norm_num) (by norm_num)
  have h2 : f^[2] (422 : ℚ) = (3520 : ℚ) / 3 := by
    rw [Function.iterate_succ_apply', h1]
    exact f_step (c := 704) (by norm_num) (by norm_num) (by norm_num)
  have h3 : f^[3] (422 : ℚ) = (5870 : ℚ) / 3 := by
    rw [Function.iterate_succ_apply', h2]
    exact f_step (c := 1174) (by norm_num) (by norm_num) (by norm_num)
  have h4 : f^[4] (422 : ℚ) = (9785 : ℚ) / 3 := by
    rw [Function.iterate_succ_apply', h3]
    exact f_step (c := 1957) (by norm_num) (by norm_num) (by norm_num)
  have h5 : f^[5] (422 : ℚ) = (16310 : ℚ) / 3 := by
    rw [Function.iterate_succ_apply', h4]
    exact f_step (c := 3262) (by norm_num) (by norm_num) (by norm_num)
  have h6 : f^[6] (422 : ℚ) = (27185 : ℚ) / 3 := by
    rw [Function.iterate_succ_apply', h5]
    exact f_step (c := 5437) (by norm_num) (by norm_num) (by norm_num)
  have h7 : f^[7] (422 : ℚ) = (45310 : ℚ) / 3 := by
    rw [Function.iterate_succ_apply', h6]
    exact f_step (c := 9062) (by norm_num) (by norm_num) (by norm_num)
  have h8 : f^[8] (422 : ℚ) = (75520 : ℚ) / 3 := by
    rw [Function.iterate_succ_apply', h7]
    exact f_step (c := 15104) (by norm_num) (by norm_num) (by norm_num)
  have h9 : f^[9] (422 : ℚ) = (125870 : ℚ) / 3 := by
    rw [Function.iterate_succ_apply', h8]
    exact f_step (c := 25174) (by norm_num) (by norm_num) (by norm_num)
  have h10 : f^[10] (422 : ℚ) = (209785 : ℚ) / 3 := by
    rw [Function.iterate_succ_apply', h9]
    exact f_step (c := 41957) (by norm_num) (by norm_num) (by norm_num)
  have h11 : f^[11] (422 : ℚ) = (349645 : ℚ) / 3 := by
    rw [Function.iterate_succ_apply', h10]
    exact f_step (c := 69929) (by norm_num) (by norm_num) (by norm_num)
  have h12 : f^[12] (422 : ℚ) = (582745 : ℚ) / 3 := by
    rw [Function.iterate_succ_apply', h11]
    exact f_step (c := 116549) (by norm_num) (by norm_num) (by norm_num)
  have h13 : f^[13] (422 : ℚ) = (971245 : ℚ) / 3 := by
    rw [Function.iterate_succ_apply', h12]
    exact f_step (c := 194249) (by norm_num) (by norm_num) (by norm_num)
  have h14 : f^[14] (422 : ℚ) = (1618745 : ℚ) / 3 := by
    rw [Function.iterate_succ_apply', h13]
    exact f_step (c := 323749) (by norm_num) (by norm_num) (by norm_num)
  have h15 : f^[15] (422 : ℚ) = (2697910 : ℚ) / 3 := by
    rw [Function.iterate_succ_apply', h14]
    exact f_step (c := 539582) (by norm_num) (by norm_num) (by norm_num)
  have h16 : f^[16] (422 : ℚ) = (1498840 : ℚ) := by
    rw [Function.iterate_succ_apply', h15]
    exact f_step (c := 899304) (by norm_num) (by norm_num) (by norm_num)
  rw [h16]
  exact ⟨by norm_num, by norm_num⟩

private lemma hit_503 : (f^[15] (503 : ℚ)).den = 1 ∧ (503 : ℚ) < f^[15] (503 : ℚ) := by
  have h0 : f^[0] (503 : ℚ) = (503 : ℚ) := rfl
  have h1 : f^[1] (503 : ℚ) = (2515 : ℚ) / 3 := by
    rw [Function.iterate_succ_apply', h0]
    exact f_step (c := 503) (by norm_num) (by norm_num) (by norm_num)
  have h2 : f^[2] (503 : ℚ) = (4195 : ℚ) / 3 := by
    rw [Function.iterate_succ_apply', h1]
    exact f_step (c := 839) (by norm_num) (by norm_num) (by norm_num)
  have h3 : f^[3] (503 : ℚ) = (6995 : ℚ) / 3 := by
    rw [Function.iterate_succ_apply', h2]
    exact f_step (c := 1399) (by norm_num) (by norm_num) (by norm_num)
  have h4 : f^[4] (503 : ℚ) = (11660 : ℚ) / 3 := by
    rw [Function.iterate_succ_apply', h3]
    exact f_step (c := 2332) (by norm_num) (by norm_num) (by norm_num)
  have h5 : f^[5] (503 : ℚ) = (19435 : ℚ) / 3 := by
    rw [Function.iterate_succ_apply', h4]
    exact f_step (c := 3887) (by norm_num) (by norm_num) (by norm_num)
  have h6 : f^[6] (503 : ℚ) = (32395 : ℚ) / 3 := by
    rw [Function.iterate_succ_apply', h5]
    exact f_step (c := 6479) (by norm_num) (by norm_num) (by norm_num)
  have h7 : f^[7] (503 : ℚ) = (53995 : ℚ) / 3 := by
    rw [Function.iterate_succ_apply', h6]
    exact f_step (c := 10799) (by norm_num) (by norm_num) (by norm_num)
  have h8 : f^[8] (503 : ℚ) = (89995 : ℚ) / 3 := by
    rw [Function.iterate_succ_apply', h7]
    exact f_step (c := 17999) (by norm_num) (by norm_num) (by norm_num)
  have h9 : f^[9] (503 : ℚ) = (149995 : ℚ) / 3 := by
    rw [Function.iterate_succ_apply', h8]
    exact f_step (c := 29999) (by norm_num) (by norm_num) (by norm_num)
  have h10 : f^[10] (503 : ℚ) = (249995 : ℚ) / 3 := by
    rw [Function.iterate_succ_apply', h9]
    exact f_step (c := 49999) (by norm_num) (by norm_num) (by norm_num)
  have h11 : f^[11] (503 : ℚ) = (416660 : ℚ) / 3 := by
    rw [Function.iterate_succ_apply', h10]
    exact f_step (c := 83332) (by norm_num) (by norm_num) (by norm_num)
  have h12 : f^[12] (503 : ℚ) = (694435 : ℚ) / 3 := by
    rw [Function.iterate_succ_apply', h11]
    exact f_step (c := 138887) (by norm_num) (by norm_num) (by norm_num)
  have h13 : f^[13] (503 : ℚ) = (1157395 : ℚ) / 3 := by
    rw [Function.iterate_succ_apply', h12]
    exact f_step (c := 231479) (by norm_num) (by norm_num) (by norm_num)
  have h14 : f^[14] (503 : ℚ) = (1928995 : ℚ) / 3 := by
    rw [Function.iterate_succ_apply', h13]
    exact f_step (c := 385799) (by norm_num) (by norm_num) (by norm_num)
  have h15 : f^[15] (503 : ℚ) = (1071665 : ℚ) := by
    rw [Function.iterate_succ_apply', h14]
    exact f_step (c := 642999) (by norm_num) (by norm_num) (by norm_num)
  rw [h15]
  exact ⟨by norm_num, by norm_num⟩

private lemma hit_515 : (f^[11] (515 : ℚ)).den = 1 ∧ (515 : ℚ) < f^[11] (515 : ℚ) := by
  have h0 : f^[0] (515 : ℚ) = (515 : ℚ) := rfl
  have h1 : f^[1] (515 : ℚ) = (2575 : ℚ) / 3 := by
    rw [Function.iterate_succ_apply', h0]
    exact f_step (c := 515) (by norm_num) (by norm_num) (by norm_num)
  have h2 : f^[2] (515 : ℚ) = (4295 : ℚ) / 3 := by
    rw [Function.iterate_succ_apply', h1]
    exact f_step (c := 859) (by norm_num) (by norm_num) (by norm_num)
  have h3 : f^[3] (515 : ℚ) = (7160 : ℚ) / 3 := by
    rw [Function.iterate_succ_apply', h2]
    exact f_step (c := 1432) (by norm_num) (by norm_num) (by norm_num)
  have h4 : f^[4] (515 : ℚ) = (11935 : ℚ) / 3 := by
    rw [Function.iterate_succ_apply', h3]
    exact f_step (c := 2387) (by norm_num) (by norm_num) (by norm_num)
  have h5 : f^[5] (515 : ℚ) = (19895 : ℚ) / 3 := by
    rw [Function.iterate_succ_apply', h4]
    exact f_step (c := 3979) (by norm_num) (by norm_num) (by norm_num)
  have h6 : f^[6] (515 : ℚ) = (33160 : ℚ) / 3 := by
    rw [Function.iterate_succ_apply', h5]
    exact f_step (c := 6632) (by norm_num) (by norm_num) (by norm_num)
  have h7 : f^[7] (515 : ℚ) = (55270 : ℚ) / 3 := by
    rw [Function.iterate_succ_apply', h6]
    exact f_step (c := 11054) (by norm_num) (by norm_num) (by norm_num)
  have h8 : f^[8] (515 : ℚ) = (92120 : ℚ) / 3 := by
    rw [Function.iterate_succ_apply', h7]
    exact f_step (c := 18424) (by norm_num) (by norm_num) (by norm_num)
  have h9 : f^[9] (515 : ℚ) = (153535 : ℚ) / 3 := by
    rw [Function.iterate_succ_apply', h8]
    exact f_step (c := 30707) (by norm_num) (by norm_num) (by norm_num)
  have h10 : f^[10] (515 : ℚ) = (255895 : ℚ) / 3 := by
    rw [Function.iterate_succ_apply', h9]
    exact f_step (c := 51179) (by norm_num) (by norm_num) (by norm_num)
  have h11 : f^[11] (515 : ℚ) = (142165 : ℚ) := by
    rw [Function.iterate_succ_apply', h10]
    exact f_step (c := 85299) (by norm_num) (by norm_num) (by norm_num)
  rw [h11]
  exact ⟨by norm_num, by norm_num⟩

private lemma hit_524 : (f^[14] (524 : ℚ)).den = 1 ∧ (524 : ℚ) < f^[14] (524 : ℚ) := by
  have h0 : f^[0] (524 : ℚ) = (524 : ℚ) := rfl
  have h1 : f^[1] (524 : ℚ) = (2620 : ℚ) / 3 := by
    rw [Function.iterate_succ_apply', h0]
    exact f_step (c := 524) (by norm_num) (by norm_num) (by norm_num)
  have h2 : f^[2] (524 : ℚ) = (4370 : ℚ) / 3 := by
    rw [Function.iterate_succ_apply', h1]
    exact f_step (c := 874) (by norm_num) (by norm_num) (by norm_num)
  have h3 : f^[3] (524 : ℚ) = (7285 : ℚ) / 3 := by
    rw [Function.iterate_succ_apply', h2]
    exact f_step (c := 1457) (by norm_num) (by norm_num) (by norm_num)
  have h4 : f^[4] (524 : ℚ) = (12145 : ℚ) / 3 := by
    rw [Function.iterate_succ_apply', h3]
    exact f_step (c := 2429) (by norm_num) (by norm_num) (by norm_num)
  have h5 : f^[5] (524 : ℚ) = (20245 : ℚ) / 3 := by
    rw [Function.iterate_succ_apply', h4]
    exact f_step (c := 4049) (by norm_num) (by norm_num) (by norm_num)
  have h6 : f^[6] (524 : ℚ) = (33745 : ℚ) / 3 := by
    rw [Function.iterate_succ_apply', h5]
    exact f_step (c := 6749) (by norm_num) (by norm_num) (by norm_num)
  have h7 : f^[7] (524 : ℚ) = (56245 : ℚ) / 3 := by
    rw [Function.iterate_succ_apply', h6]
    exact f_step (c := 11249) (by norm_num) (by norm_num) (by norm_num)
  have h8 : f^[8] (524 : ℚ) = (93745 : ℚ) / 3 := by
    rw [Function.iterate_succ_apply', h7]
    exact f_step (c := 18749) (by norm_num) (by norm_num) (by norm_num)
  have h9 : f^[9] (524 : ℚ) = (156245 : ℚ) / 3 := by
    rw [Function.iterate_succ_apply', h8]
    exact f_step (c := 31249) (by norm_num) (by norm_num) (by norm_num)
  have h10 : f^[10] (524 : ℚ) = (260410 : ℚ) / 3 := by
    rw [Function.iterate_succ_apply', h9]
    exact f_step (c := 52082) (by norm_num) (by norm_num) (by norm_num)
  have h11 : f^[11] (524 : ℚ) = (434020 : ℚ) / 3 := by
    rw [Function.iterate_succ_apply', h10]
    exact f_step (c := 86804) (by norm_num) (by norm_num) (by norm_num)
  have h12 : f^[12] (524 : ℚ) = (723370 : ℚ) / 3 := by
    rw [Function.iterate_succ_apply', h11]
    exact f_step (c := 144674) (by norm_num) (by norm_num) (by norm_num)
  have h13 : f^[13] (524 : ℚ) = (1205620 : ℚ) / 3 := by
    rw [Function.iterate_succ_apply', h12]
    exact f_step (c := 241124) (by norm_num) (by norm_num) (by norm_num)
  have h14 : f^[14] (524 : ℚ) = (669790 : ℚ) := by
    rw [Function.iterate_succ_apply', h13]
    exact f_step (c := 401874) (by norm_num) (by norm_num) (by norm_num)
  rw [h14]
  exact ⟨by norm_num, by norm_num⟩

private lemma hit_542 : (f^[11] (542 : ℚ)).den = 1 ∧ (542 : ℚ) < f^[11] (542 : ℚ) := by
  have h0 : f^[0] (542 : ℚ) = (542 : ℚ) := rfl
  have h1 : f^[1] (542 : ℚ) = (2710 : ℚ) / 3 := by
    rw [Function.iterate_succ_apply', h0]
    exact f_step (c := 542) (by norm_num) (by norm_num) (by norm_num)
  have h2 : f^[2] (542 : ℚ) = (4520 : ℚ) / 3 := by
    rw [Function.iterate_succ_apply', h1]
    exact f_step (c := 904) (by norm_num) (by norm_num) (by norm_num)
  have h3 : f^[3] (542 : ℚ) = (7535 : ℚ) / 3 := by
    rw [Function.iterate_succ_apply', h2]
    exact f_step (c := 1507) (by norm_num) (by norm_num) (by norm_num)
  have h4 : f^[4] (542 : ℚ) = (12560 : ℚ) / 3 := by
    rw [Function.iterate_succ_apply', h3]
    exact f_step (c := 2512) (by norm_num) (by norm_num) (by norm_num)
  have h5 : f^[5] (542 : ℚ) = (20935 : ℚ) / 3 := by
    rw [Function.iterate_succ_apply', h4]
    exact f_step (c := 4187) (by norm_num) (by norm_num) (by norm_num)
  have h6 : f^[6] (542 : ℚ) = (34895 : ℚ) / 3 := by
    rw [Function.iterate_succ_apply', h5]
    exact f_step (c := 6979) (by norm_num) (by norm_num) (by norm_num)
  have h7 : f^[7] (542 : ℚ) = (58160 : ℚ) / 3 := by
    rw [Function.iterate_succ_apply', h6]
    exact f_step (c := 11632) (by norm_num) (by norm_num) (by norm_num)
  have h8 : f^[8] (542 : ℚ) = (96935 : ℚ) / 3 := by
    rw [Function.iterate_succ_apply', h7]
    exact f_step (c := 19387) (by norm_num) (by norm_num) (by norm_num)
  have h9 : f^[9] (542 : ℚ) = (161560 : ℚ) / 3 := by
    rw [Function.iterate_succ_apply', h8]
    exact f_step (c := 32312) (by norm_num) (by norm_num) (by norm_num)
  have h10 : f^[10] (542 : ℚ) = (269270 : ℚ) / 3 := by
    rw [Function.iterate_succ_apply', h9]
    exact f_step (c := 53854) (by norm_num) (by norm_num) (by norm_num)
  have h11 : f^[11] (542 : ℚ) = (149595 : ℚ) := by
    rw [Function.iterate_succ_apply', h10]
    exact f_step (c := 89757) (by norm_num) (by norm_num) (by norm_num)
  rw [h11]
  exact ⟨by norm_num, by norm_num⟩

theorem OMA.solution : OMA.R_oeis_a087707_R1_H2_R2_H3_R1_H2_R1_H2_R1.H1 := by
  intro n h1 h2 h3 h4
  rw [Nat.mod_eq_of_lt (by omega : n < 729)] at h3
  rw [Nat.mod_eq_of_lt (by omega : n < 19683)] at h4
  simp only [Finset.mem_insert, Finset.mem_singleton] at h3
  rcases h3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd (Finset.mem_insert_self _ _) h4
  · exact ⟨16, hit_422⟩
  · exact absurd (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) h4
  · exact absurd (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))) h4
  · exact ⟨15, hit_503⟩
  · exact ⟨11, hit_515⟩
  · exact ⟨14, hit_524⟩
  · exact ⟨11, hit_542⟩

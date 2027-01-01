import OMAReductions.R_mse_5135958_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

set_option maxRecDepth 4096 in
private theorem prime_dvd_factors (q : ℕ) (hq : q.Prime) (fs : List (ℕ × ℕ))
    (hfs : ∀ f ∈ fs, f.1.Prime) (hd : q ∣ (fs.map fun f => f.1 ^ f.2).prod) :
    ∃ f ∈ fs, q = f.1 := by
  induction fs with
  | nil =>
    have hq1 : q ∣ 1 := by simpa using hd
    exact (hq.ne_one (Nat.dvd_one.mp hq1)).elim
  | cons f fs ih =>
    rw [List.map_cons, List.prod_cons] at hd
    rcases hq.dvd_mul.mp hd with hf | hh
    · exact ⟨f, List.mem_cons_self, (Nat.prime_dvd_prime_iff_eq hq
        (hfs f List.mem_cons_self)).mp (hq.dvd_of_dvd_pow hf)⟩
    · obtain ⟨g, hg, he⟩ := ih (fun _ h => hfs _ (List.mem_cons_of_mem _ h)) hh
      exact ⟨g, List.mem_cons_of_mem _ hg, he⟩

private theorem lucasFromFactors (n base : ℕ) (factors : List (ℕ × ℕ))
    (hprod : (factors.map fun f => f.1 ^ f.2).prod = n - 1)
    (hpow : (base : ZMod n) ^ (n - 1) = 1)
    (hcheck : ∀ f ∈ factors, f.1.Prime ∧ (base : ZMod n) ^ ((n - 1) / f.1) ≠ 1) :
    n.Prime := by
  apply lucas_primality n (base : ZMod n) hpow
  intro q hq hqd
  rw [← hprod] at hqd
  obtain ⟨f, hf, rfl⟩ := prime_dvd_factors q hq factors (fun f h => (hcheck f h).1) hqd
  exact (hcheck f hf).2

set_option maxRecDepth 4096 in
private theorem prime_2 : Nat.Prime 2 := by decide
set_option maxRecDepth 4096 in
private theorem prime_5 : Nat.Prime 5 := by decide
set_option maxRecDepth 4096 in
private theorem prime_23 : Nat.Prime 23 := by decide
set_option maxRecDepth 4096 in
private theorem prime_313 : Nat.Prime 313 := by decide
set_option maxRecDepth 4096 in
private theorem prime_57593 : Nat.Prime 57593 := by
  apply lucasFromFactors 57593 3 [(2, 3), (23, 1), (313, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_23
    · exact prime_313
set_option maxRecDepth 4096 in
private theorem prime_2879651 : Nat.Prime 2879651 := by
  apply lucasFromFactors 2879651 2 [(2, 1), (5, 2), (57593, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_5
    · exact prime_57593
set_option maxRecDepth 4096 in
private theorem prime_57593021 : Nat.Prime 57593021 := by
  apply lucasFromFactors 57593021 2 [(2, 2), (5, 1), (2879651, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_5
    · exact prime_2879651
set_option maxRecDepth 4096 in
private theorem prime_3 : Nat.Prime 3 := by decide
set_option maxRecDepth 4096 in
private theorem prime_13 : Nat.Prime 13 := by decide
set_option maxRecDepth 4096 in
private theorem prime_37 : Nat.Prime 37 := by decide
set_option maxRecDepth 4096 in
private theorem prime_277 : Nat.Prime 277 := by decide
set_option maxRecDepth 4096 in
private theorem prime_1663 : Nat.Prime 1663 := by
  apply lucasFromFactors 1663 3 [(2, 1), (3, 1), (277, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_277
set_option maxRecDepth 4096 in
private theorem prime_9598837 : Nat.Prime 9598837 := by
  apply lucasFromFactors 9598837 2 [(2, 2), (3, 1), (13, 1), (37, 1), (1663, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_13
    · exact prime_37
    · exact prime_1663
set_option maxRecDepth 4096 in
private theorem prime_57593023 : Nat.Prime 57593023 := by
  apply lucasFromFactors 57593023 3 [(2, 1), (3, 1), (9598837, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_9598837
set_option maxRecDepth 4096 in
private theorem prime_53 : Nat.Prime 53 := by decide
set_option maxRecDepth 4096 in
private theorem prime_331 : Nat.Prime 331 := by decide
set_option maxRecDepth 4096 in
private theorem prime_1987 : Nat.Prime 1987 := by
  apply lucasFromFactors 1987 2 [(2, 1), (3, 1), (331, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_331
set_option maxRecDepth 4096 in
private theorem prime_631867 : Nat.Prime 631867 := by
  apply lucasFromFactors 631867 2 [(2, 1), (3, 1), (53, 1), (1987, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_53
    · exact prime_1987
set_option maxRecDepth 4096 in
private theorem prime_63186701 : Nat.Prime 63186701 := by
  apply lucasFromFactors 63186701 2 [(2, 2), (5, 2), (631867, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_5
    · exact prime_631867
set_option maxRecDepth 4096 in
private theorem prime_179 : Nat.Prime 179 := by decide
set_option maxRecDepth 4096 in
private theorem prime_1433 : Nat.Prime 1433 := by
  apply lucasFromFactors 1433 3 [(2, 3), (179, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_179
set_option maxRecDepth 4096 in
private theorem prime_11 : Nat.Prime 11 := by decide
set_option maxRecDepth 4096 in
private theorem prime_167 : Nat.Prime 167 := by decide
set_option maxRecDepth 4096 in
private theorem prime_7349 : Nat.Prime 7349 := by
  apply lucasFromFactors 7349 2 [(2, 2), (11, 1), (167, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_11
    · exact prime_167
set_option maxRecDepth 4096 in
private theorem prime_63186703 : Nat.Prime 63186703 := by
  apply lucasFromFactors 63186703 3 [(2, 1), (3, 1), (1433, 1), (7349, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_1433
    · exact prime_7349
set_option maxRecDepth 4096 in
private theorem prime_193 : Nat.Prime 193 := by decide
set_option maxRecDepth 4096 in
private theorem prime_577 : Nat.Prime 577 := by decide
set_option maxRecDepth 4096 in
private theorem prime_83089 : Nat.Prime 83089 := by
  apply lucasFromFactors 83089 7 [(2, 4), (3, 2), (577, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_577
set_option maxRecDepth 4096 in
private theorem prime_64144709 : Nat.Prime 64144709 := by
  apply lucasFromFactors 64144709 2 [(2, 2), (193, 1), (83089, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_193
    · exact prime_83089
set_option maxRecDepth 4096 in
private theorem prime_7 : Nat.Prime 7 := by decide
set_option maxRecDepth 4096 in
private theorem prime_419 : Nat.Prime 419 := by decide
set_option maxRecDepth 4096 in
private theorem prime_64144711 : Nat.Prime 64144711 := by
  apply lucasFromFactors 64144711 3 [(2, 1), (3, 7), (5, 1), (7, 1), (419, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_419
set_option maxRecDepth 4096 in
private theorem prime_103 : Nat.Prime 103 := by decide
set_option maxRecDepth 4096 in
private theorem prime_59 : Nat.Prime 59 := by decide
set_option maxRecDepth 4096 in
private theorem prime_397 : Nat.Prime 397 := by decide
set_option maxRecDepth 4096 in
private theorem prime_327923 : Nat.Prime 327923 := by
  apply lucasFromFactors 327923 2 [(2, 1), (7, 1), (59, 1), (397, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_7
    · exact prime_59
    · exact prime_397
set_option maxRecDepth 4096 in
private theorem prime_67552139 : Nat.Prime 67552139 := by
  apply lucasFromFactors 67552139 2 [(2, 1), (103, 1), (327923, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_103
    · exact prime_327923
set_option maxRecDepth 4096 in
private theorem prime_43 : Nat.Prime 43 := by decide
set_option maxRecDepth 4096 in
private theorem prime_19 : Nat.Prime 19 := by decide
set_option maxRecDepth 4096 in
private theorem prime_26183 : Nat.Prime 26183 := by
  apply lucasFromFactors 26183 5 [(2, 1), (13, 1), (19, 1), (53, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_13
    · exact prime_19
    · exact prime_53
set_option maxRecDepth 4096 in
private theorem prime_67552141 : Nat.Prime 67552141 := by
  apply lucasFromFactors 67552141 10 [(2, 2), (3, 1), (5, 1), (43, 1), (26183, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_43
    · exact prime_26183
set_option maxRecDepth 4096 in
private theorem prime_107 : Nat.Prime 107 := by decide
set_option maxRecDepth 4096 in
private theorem prime_10273 : Nat.Prime 10273 := by
  apply lucasFromFactors 10273 10 [(2, 5), (3, 1), (107, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_107
set_option maxRecDepth 4096 in
private theorem prime_71048069 : Nat.Prime 71048069 := by
  apply lucasFromFactors 71048069 2 [(2, 2), (7, 1), (13, 1), (19, 1), (10273, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_7
    · exact prime_13
    · exact prime_19
    · exact prime_10273
set_option maxRecDepth 4096 in
private theorem prime_271 : Nat.Prime 271 := by decide
set_option maxRecDepth 4096 in
private theorem prime_971 : Nat.Prime 971 := by decide
set_option maxRecDepth 4096 in
private theorem prime_71048071 : Nat.Prime 71048071 := by
  apply lucasFromFactors 71048071 3 [(2, 1), (3, 3), (5, 1), (271, 1), (971, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_271
    · exact prime_971
set_option maxRecDepth 4096 in
private theorem prime_509 : Nat.Prime 509 := by decide
set_option maxRecDepth 4096 in
private theorem prime_4159 : Nat.Prime 4159 := by
  apply lucasFromFactors 4159 3 [(2, 1), (3, 3), (7, 1), (11, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_11
set_option maxRecDepth 4096 in
private theorem prime_80443379 : Nat.Prime 80443379 := by
  apply lucasFromFactors 80443379 2 [(2, 1), (19, 1), (509, 1), (4159, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_19
    · exact prime_509
    · exact prime_4159
set_option maxRecDepth 4096 in
private theorem prime_17 : Nat.Prime 17 := by decide
set_option maxRecDepth 4096 in
private theorem prime_47 : Nat.Prime 47 := by decide
set_option maxRecDepth 4096 in
private theorem prime_839 : Nat.Prime 839 := by decide
set_option maxRecDepth 4096 in
private theorem prime_1340723 : Nat.Prime 1340723 := by
  apply lucasFromFactors 1340723 2 [(2, 1), (17, 1), (47, 1), (839, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_17
    · exact prime_47
    · exact prime_839
set_option maxRecDepth 4096 in
private theorem prime_80443381 : Nat.Prime 80443381 := by
  apply lucasFromFactors 80443381 13 [(2, 2), (3, 1), (5, 1), (1340723, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_1340723
set_option maxRecDepth 4096 in
private theorem prime_137 : Nat.Prime 137 := by decide
set_option maxRecDepth 4096 in
private theorem prime_71 : Nat.Prime 71 := by decide
set_option maxRecDepth 4096 in
private theorem prime_2273 : Nat.Prime 2273 := by
  apply lucasFromFactors 2273 3 [(2, 5), (71, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_71
set_option maxRecDepth 4096 in
private theorem prime_4547 : Nat.Prime 4547 := by
  apply lucasFromFactors 4547 2 [(2, 1), (2273, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_2273
set_option maxRecDepth 4096 in
private theorem prime_80982071 : Nat.Prime 80982071 := by
  apply lucasFromFactors 80982071 7 [(2, 1), (5, 1), (13, 1), (137, 1), (4547, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_5
    · exact prime_13
    · exact prime_137
    · exact prime_4547
set_option maxRecDepth 4096 in
private theorem prime_1453 : Nat.Prime 1453 := by
  apply lucasFromFactors 1453 2 [(2, 2), (3, 1), (11, 2)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_11
set_option maxRecDepth 4096 in
private theorem prime_8719 : Nat.Prime 8719 := by
  apply lucasFromFactors 8719 3 [(2, 1), (3, 1), (1453, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_1453
set_option maxRecDepth 4096 in
private theorem prime_80982073 : Nat.Prime 80982073 := by
  apply lucasFromFactors 80982073 11 [(2, 3), (3, 3), (43, 1), (8719, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_43
    · exact prime_8719
set_option maxRecDepth 4096 in
private theorem prime_379 : Nat.Prime 379 := by decide
set_option maxRecDepth 4096 in
private theorem prime_58367 : Nat.Prime 58367 := by
  apply lucasFromFactors 58367 7 [(2, 1), (7, 1), (11, 1), (379, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_7
    · exact prime_11
    · exact prime_379
set_option maxRecDepth 4096 in
private theorem prime_88717841 : Nat.Prime 88717841 := by
  apply lucasFromFactors 88717841 3 [(2, 4), (5, 1), (19, 1), (58367, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_5
    · exact prime_19
    · exact prime_58367
set_option maxRecDepth 4096 in
private theorem prime_6761 : Nat.Prime 6761 := by
  apply lucasFromFactors 6761 3 [(2, 3), (5, 1), (13, 2)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_5
    · exact prime_13
set_option maxRecDepth 4096 in
private theorem prime_88717843 : Nat.Prime 88717843 := by
  apply lucasFromFactors 88717843 2 [(2, 1), (3, 8), (6761, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_6761
set_option maxRecDepth 4096 in
private theorem prime_1289 : Nat.Prime 1289 := by
  apply lucasFromFactors 1289 6 [(2, 3), (7, 1), (23, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_7
    · exact prime_23
set_option maxRecDepth 4096 in
private theorem prime_29 : Nat.Prime 29 := by decide
set_option maxRecDepth 4096 in
private theorem prime_31 : Nat.Prime 31 := by decide
set_option maxRecDepth 4096 in
private theorem prime_7193 : Nat.Prime 7193 := by
  apply lucasFromFactors 7193 3 [(2, 3), (29, 1), (31, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_29
    · exact prime_31
set_option maxRecDepth 4096 in
private theorem prime_92717771 : Nat.Prime 92717771 := by
  apply lucasFromFactors 92717771 2 [(2, 1), (5, 1), (1289, 1), (7193, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_5
    · exact prime_1289
    · exact prime_7193
set_option maxRecDepth 4096 in
private theorem prime_4073 : Nat.Prime 4073 := by
  apply lucasFromFactors 4073 3 [(2, 3), (509, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_509
set_option maxRecDepth 4096 in
private theorem prime_92717773 : Nat.Prime 92717773 := by
  apply lucasFromFactors 92717773 2 [(2, 2), (3, 1), (7, 1), (271, 1), (4073, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_271
    · exact prime_4073
set_option maxRecDepth 4096 in
private theorem prime_257 : Nat.Prime 257 := by decide
set_option maxRecDepth 4096 in
private theorem prime_40093 : Nat.Prime 40093 := by
  apply lucasFromFactors 40093 2 [(2, 2), (3, 1), (13, 1), (257, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_13
    · exact prime_257
set_option maxRecDepth 4096 in
private theorem prime_94459109 : Nat.Prime 94459109 := by
  apply lucasFromFactors 94459109 2 [(2, 2), (19, 1), (31, 1), (40093, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_19
    · exact prime_31
    · exact prime_40093
set_option maxRecDepth 4096 in
private theorem prime_61 : Nat.Prime 61 := by decide
set_option maxRecDepth 4096 in
private theorem prime_727 : Nat.Prime 727 := by decide
set_option maxRecDepth 4096 in
private theorem prime_94459111 : Nat.Prime 94459111 := by
  apply lucasFromFactors 94459111 12 [(2, 1), (3, 1), (5, 1), (61, 1), (71, 1), (727, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_61
    · exact prime_71
    · exact prime_727
set_option maxRecDepth 4096 in
private theorem prime_173 : Nat.Prime 173 := by decide
set_option maxRecDepth 4096 in
private theorem prime_3520897 : Nat.Prime 3520897 := by
  apply lucasFromFactors 3520897 10 [(2, 7), (3, 1), (53, 1), (173, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_53
    · exact prime_173
set_option maxRecDepth 4096 in
private theorem prime_98585117 : Nat.Prime 98585117 := by
  apply lucasFromFactors 98585117 2 [(2, 2), (7, 1), (3520897, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_7
    · exact prime_3520897
set_option maxRecDepth 4096 in
private theorem prime_4057 : Nat.Prime 4057 := by
  apply lucasFromFactors 4057 5 [(2, 3), (3, 1), (13, 2)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_13
set_option maxRecDepth 4096 in
private theorem prime_5476951 : Nat.Prime 5476951 := by
  apply lucasFromFactors 5476951 7 [(2, 1), (3, 3), (5, 2), (4057, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_4057
set_option maxRecDepth 4096 in
private theorem prime_98585119 : Nat.Prime 98585119 := by
  apply lucasFromFactors 98585119 3 [(2, 1), (3, 2), (5476951, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_5476951
set_option maxRecDepth 4096 in
private theorem prime_54973 : Nat.Prime 54973 := by
  apply lucasFromFactors 54973 14 [(2, 2), (3, 3), (509, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_509
set_option maxRecDepth 4096 in
private theorem prime_102799511 : Nat.Prime 102799511 := by
  apply lucasFromFactors 102799511 11 [(2, 1), (5, 1), (11, 1), (17, 1), (54973, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_5
    · exact prime_11
    · exact prime_17
    · exact prime_54973
set_option maxRecDepth 4096 in
private theorem prime_2699 : Nat.Prime 2699 := by
  apply lucasFromFactors 2699 2 [(2, 1), (19, 1), (71, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_19
    · exact prime_71
set_option maxRecDepth 4096 in
private theorem prime_102799513 : Nat.Prime 102799513 := by
  apply lucasFromFactors 102799513 5 [(2, 3), (3, 2), (23, 2), (2699, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_23
    · exact prime_2699
set_option maxRecDepth 4096 in
private theorem prime_157 : Nat.Prime 157 := by decide
set_option maxRecDepth 4096 in
private theorem prime_353057 : Nat.Prime 353057 := by
  apply lucasFromFactors 353057 3 [(2, 5), (11, 1), (17, 1), (59, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_11
    · exact prime_17
    · exact prime_59
set_option maxRecDepth 4096 in
private theorem prime_110859899 : Nat.Prime 110859899 := by
  apply lucasFromFactors 110859899 2 [(2, 1), (157, 1), (353057, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_157
    · exact prime_353057
set_option maxRecDepth 4096 in
private theorem prime_41 : Nat.Prime 41 := by decide
set_option maxRecDepth 4096 in
private theorem prime_751 : Nat.Prime 751 := by decide
set_option maxRecDepth 4096 in
private theorem prime_9013 : Nat.Prime 9013 := by
  apply lucasFromFactors 9013 5 [(2, 2), (3, 1), (751, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_751
set_option maxRecDepth 4096 in
private theorem prime_110859901 : Nat.Prime 110859901 := by
  apply lucasFromFactors 110859901 2 [(2, 2), (3, 1), (5, 2), (41, 1), (9013, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_41
    · exact prime_9013
set_option maxRecDepth 4096 in
private theorem prime_22817 : Nat.Prime 22817 := by
  apply lucasFromFactors 22817 3 [(2, 5), (23, 1), (31, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_23
    · exact prime_31
set_option maxRecDepth 4096 in
private theorem prime_117918257 : Nat.Prime 117918257 := by
  apply lucasFromFactors 117918257 5 [(2, 4), (17, 1), (19, 1), (22817, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_17
    · exact prime_19
    · exact prime_22817
set_option maxRecDepth 4096 in
private theorem prime_67 : Nat.Prime 67 := by decide
set_option maxRecDepth 4096 in
private theorem prime_97 : Nat.Prime 97 := by decide
set_option maxRecDepth 4096 in
private theorem prime_293329 : Nat.Prime 293329 := by
  apply lucasFromFactors 293329 17 [(2, 4), (3, 3), (7, 1), (97, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_97
set_option maxRecDepth 4096 in
private theorem prime_117918259 : Nat.Prime 117918259 := by
  apply lucasFromFactors 117918259 2 [(2, 1), (3, 1), (67, 1), (293329, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_67
    · exact prime_293329
set_option maxRecDepth 4096 in
private theorem prime_181 : Nat.Prime 181 := by decide
set_option maxRecDepth 4096 in
private theorem prime_115117 : Nat.Prime 115117 := by
  apply lucasFromFactors 115117 2 [(2, 2), (3, 1), (53, 1), (181, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_53
    · exact prime_181
set_option maxRecDepth 4096 in
private theorem prime_118570511 : Nat.Prime 118570511 := by
  apply lucasFromFactors 118570511 11 [(2, 1), (5, 1), (103, 1), (115117, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_5
    · exact prime_103
    · exact prime_115117
set_option maxRecDepth 4096 in
private theorem prime_145307 : Nat.Prime 145307 := by
  apply lucasFromFactors 145307 2 [(2, 1), (7, 1), (97, 1), (107, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_7
    · exact prime_97
    · exact prime_107
set_option maxRecDepth 4096 in
private theorem prime_118570513 : Nat.Prime 118570513 := by
  apply lucasFromFactors 118570513 5 [(2, 4), (3, 1), (17, 1), (145307, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_17
    · exact prime_145307
set_option maxRecDepth 4096 in
private theorem prime_479 : Nat.Prime 479 := by decide
set_option maxRecDepth 4096 in
private theorem prime_5749 : Nat.Prime 5749 := by
  apply lucasFromFactors 5749 2 [(2, 2), (3, 1), (479, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_479
set_option maxRecDepth 4096 in
private theorem prime_827857 : Nat.Prime 827857 := by
  apply lucasFromFactors 827857 5 [(2, 4), (3, 2), (5749, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_5749
set_option maxRecDepth 4096 in
private theorem prime_122522837 : Nat.Prime 122522837 := by
  apply lucasFromFactors 122522837 2 [(2, 2), (37, 1), (827857, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_37
    · exact prime_827857
set_option maxRecDepth 4096 in
private theorem prime_79 : Nat.Prime 79 := by decide
set_option maxRecDepth 4096 in
private theorem prime_643 : Nat.Prime 643 := by decide
set_option maxRecDepth 4096 in
private theorem prime_258487 : Nat.Prime 258487 := by
  apply lucasFromFactors 258487 5 [(2, 1), (3, 1), (67, 1), (643, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_67
    · exact prime_643
set_option maxRecDepth 4096 in
private theorem prime_122522839 : Nat.Prime 122522839 := by
  apply lucasFromFactors 122522839 3 [(2, 1), (3, 1), (79, 1), (258487, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_79
    · exact prime_258487
set_option maxRecDepth 4096 in
private theorem prime_797 : Nat.Prime 797 := by decide
set_option maxRecDepth 4096 in
private theorem prime_12452329 : Nat.Prime 12452329 := by
  apply lucasFromFactors 12452329 11 [(2, 3), (3, 2), (7, 1), (31, 1), (797, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_31
    · exact prime_797
set_option maxRecDepth 4096 in
private theorem prime_124523291 : Nat.Prime 124523291 := by
  apply lucasFromFactors 124523291 7 [(2, 1), (5, 1), (12452329, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_5
    · exact prime_12452329
set_option maxRecDepth 4096 in
private theorem prime_100747 : Nat.Prime 100747 := by
  apply lucasFromFactors 100747 2 [(2, 1), (3, 2), (29, 1), (193, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_29
    · exact prime_193
set_option maxRecDepth 4096 in
private theorem prime_124523293 : Nat.Prime 124523293 := by
  apply lucasFromFactors 124523293 2 [(2, 2), (3, 1), (103, 1), (100747, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_103
    · exact prime_100747
set_option maxRecDepth 4096 in
private theorem prime_18803 : Nat.Prime 18803 := by
  apply lucasFromFactors 18803 5 [(2, 1), (7, 1), (17, 1), (79, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_7
    · exact prime_17
    · exact prime_79
set_option maxRecDepth 4096 in
private theorem prime_1015363 : Nat.Prime 1015363 := by
  apply lucasFromFactors 1015363 2 [(2, 1), (3, 3), (18803, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_18803
set_option maxRecDepth 4096 in
private theorem prime_131997191 : Nat.Prime 131997191 := by
  apply lucasFromFactors 131997191 17 [(2, 1), (5, 1), (13, 1), (1015363, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_5
    · exact prime_13
    · exact prime_1015363
set_option maxRecDepth 4096 in
private theorem prime_1051 : Nat.Prime 1051 := by
  apply lucasFromFactors 1051 7 [(2, 1), (3, 1), (5, 2), (7, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
set_option maxRecDepth 4096 in
private theorem prime_109 : Nat.Prime 109 := by decide
set_option maxRecDepth 4096 in
private theorem prime_5233 : Nat.Prime 5233 := by
  apply lucasFromFactors 5233 10 [(2, 4), (3, 1), (109, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_109
set_option maxRecDepth 4096 in
private theorem prime_131997193 : Nat.Prime 131997193 := by
  apply lucasFromFactors 131997193 10 [(2, 3), (3, 1), (1051, 1), (5233, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_1051
    · exact prime_5233
set_option maxRecDepth 4096 in
private theorem prime_2731 : Nat.Prime 2731 := by
  apply lucasFromFactors 2731 3 [(2, 1), (3, 1), (5, 1), (7, 1), (13, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_13
set_option maxRecDepth 4096 in
private theorem prime_136866797 : Nat.Prime 136866797 := by
  apply lucasFromFactors 136866797 2 [(2, 2), (11, 1), (17, 1), (67, 1), (2731, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_11
    · exact prime_17
    · exact prime_67
    · exact prime_2731
set_option maxRecDepth 4096 in
private theorem prime_4021 : Nat.Prime 4021 := by
  apply lucasFromFactors 4021 2 [(2, 2), (3, 1), (5, 1), (67, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_67
set_option maxRecDepth 4096 in
private theorem prime_136866799 : Nat.Prime 136866799 := by
  apply lucasFromFactors 136866799 3 [(2, 1), (3, 2), (31, 1), (61, 1), (4021, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_31
    · exact prime_61
    · exact prime_4021
set_option maxRecDepth 4096 in
private theorem prime_349 : Nat.Prime 349 := by decide
set_option maxRecDepth 4096 in
private theorem prime_2687 : Nat.Prime 2687 := by
  apply lucasFromFactors 2687 5 [(2, 1), (17, 1), (79, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_17
    · exact prime_79
set_option maxRecDepth 4096 in
private theorem prime_142539977 : Nat.Prime 142539977 := by
  apply lucasFromFactors 142539977 3 [(2, 3), (19, 1), (349, 1), (2687, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_19
    · exact prime_349
    · exact prime_2687
set_option maxRecDepth 4096 in
private theorem prime_73 : Nat.Prime 73 := by decide
set_option maxRecDepth 4096 in
private theorem prime_1753 : Nat.Prime 1753 := by
  apply lucasFromFactors 1753 7 [(2, 3), (3, 1), (73, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_73
set_option maxRecDepth 4096 in
private theorem prime_3393809 : Nat.Prime 3393809 := by
  apply lucasFromFactors 3393809 3 [(2, 4), (11, 2), (1753, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_11
    · exact prime_1753
set_option maxRecDepth 4096 in
private theorem prime_142539979 : Nat.Prime 142539979 := by
  apply lucasFromFactors 142539979 2 [(2, 1), (3, 1), (7, 1), (3393809, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_3393809
set_option maxRecDepth 4096 in
private theorem prime_359 : Nat.Prime 359 := by decide
set_option maxRecDepth 4096 in
private theorem prime_40927 : Nat.Prime 40927 := by
  apply lucasFromFactors 40927 3 [(2, 1), (3, 1), (19, 1), (359, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_19
    · exact prime_359
set_option maxRecDepth 4096 in
private theorem prime_245563 : Nat.Prime 245563 := by
  apply lucasFromFactors 245563 2 [(2, 1), (3, 1), (40927, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_40927
set_option maxRecDepth 4096 in
private theorem prime_149793431 : Nat.Prime 149793431 := by
  apply lucasFromFactors 149793431 7 [(2, 1), (5, 1), (61, 1), (245563, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_5
    · exact prime_61
    · exact prime_245563
set_option maxRecDepth 4096 in
private theorem prime_353 : Nat.Prime 353 := by decide
set_option maxRecDepth 4096 in
private theorem prime_17681 : Nat.Prime 17681 := by
  apply lucasFromFactors 17681 3 [(2, 4), (5, 1), (13, 1), (17, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_5
    · exact prime_13
    · exact prime_17
set_option maxRecDepth 4096 in
private theorem prime_149793433 : Nat.Prime 149793433 := by
  apply lucasFromFactors 149793433 5 [(2, 3), (3, 1), (353, 1), (17681, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_353
    · exact prime_17681
set_option maxRecDepth 4096 in
private theorem prime_229 : Nat.Prime 229 := by decide
set_option maxRecDepth 4096 in
private theorem prime_953 : Nat.Prime 953 := by decide
set_option maxRecDepth 4096 in
private theorem prime_1907 : Nat.Prime 1907 := by
  apply lucasFromFactors 1907 2 [(2, 1), (953, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_953
set_option maxRecDepth 4096 in
private theorem prime_11443 : Nat.Prime 11443 := by
  apply lucasFromFactors 11443 2 [(2, 1), (3, 1), (1907, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_1907
set_option maxRecDepth 4096 in
private theorem prime_15722683 : Nat.Prime 15722683 := by
  apply lucasFromFactors 15722683 5 [(2, 1), (3, 1), (229, 1), (11443, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_229
    · exact prime_11443
set_option maxRecDepth 4096 in
private theorem prime_157226831 : Nat.Prime 157226831 := by
  apply lucasFromFactors 157226831 11 [(2, 1), (5, 1), (15722683, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_5
    · exact prime_15722683
set_option maxRecDepth 4096 in
private theorem prime_157226833 : Nat.Prime 157226833 := by
  apply lucasFromFactors 157226833 5 [(2, 4), (3, 5), (7, 1), (53, 1), (109, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_53
    · exact prime_109
set_option maxRecDepth 4096 in
private theorem prime_691 : Nat.Prime 691 := by decide
set_option maxRecDepth 4096 in
private theorem prime_347 : Nat.Prime 347 := by decide
set_option maxRecDepth 4096 in
private theorem prime_2083 : Nat.Prime 2083 := by
  apply lucasFromFactors 2083 2 [(2, 1), (3, 1), (347, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_347
set_option maxRecDepth 4096 in
private theorem prime_187115891 : Nat.Prime 187115891 := by
  apply lucasFromFactors 187115891 2 [(2, 1), (5, 1), (13, 1), (691, 1), (2083, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_5
    · exact prime_13
    · exact prime_691
    · exact prime_2083
set_option maxRecDepth 4096 in
private theorem prime_337 : Nat.Prime 337 := by decide
set_option maxRecDepth 4096 in
private theorem prime_661 : Nat.Prime 661 := by decide
set_option maxRecDepth 4096 in
private theorem prime_15592991 : Nat.Prime 15592991 := by
  apply lucasFromFactors 15592991 7 [(2, 1), (5, 1), (7, 1), (337, 1), (661, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_5
    · exact prime_7
    · exact prime_337
    · exact prime_661
set_option maxRecDepth 4096 in
private theorem prime_187115893 : Nat.Prime 187115893 := by
  apply lucasFromFactors 187115893 5 [(2, 2), (3, 1), (15592991, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_15592991
set_option maxRecDepth 4096 in
private theorem prime_187937051 : Nat.Prime 187937051 := by
  apply lucasFromFactors 187937051 2 [(2, 1), (5, 2), (7, 2), (79, 1), (971, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_5
    · exact prime_7
    · exact prime_79
    · exact prime_971
set_option maxRecDepth 4096 in
private theorem prime_1061 : Nat.Prime 1061 := by
  apply lucasFromFactors 1061 2 [(2, 2), (5, 1), (53, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_5
    · exact prime_53
set_option maxRecDepth 4096 in
private theorem prime_187937053 : Nat.Prime 187937053 := by
  apply lucasFromFactors 187937053 2 [(2, 2), (3, 1), (29, 1), (509, 1), (1061, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_29
    · exact prime_509
    · exact prime_1061
set_option maxRecDepth 4096 in
private theorem prime_809 : Nat.Prime 809 := by decide
set_option maxRecDepth 4096 in
private theorem prime_14563 : Nat.Prime 14563 := by
  apply lucasFromFactors 14563 3 [(2, 1), (3, 2), (809, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_809
set_option maxRecDepth 4096 in
private theorem prime_191241317 : Nat.Prime 191241317 := by
  apply lucasFromFactors 191241317 2 [(2, 2), (7, 2), (67, 1), (14563, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_7
    · exact prime_67
    · exact prime_14563
set_option maxRecDepth 4096 in
private theorem prime_2339 : Nat.Prime 2339 := by
  apply lucasFromFactors 2339 2 [(2, 1), (7, 1), (167, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_7
    · exact prime_167
set_option maxRecDepth 4096 in
private theorem prime_757 : Nat.Prime 757 := by decide
set_option maxRecDepth 4096 in
private theorem prime_13627 : Nat.Prime 13627 := by
  apply lucasFromFactors 13627 2 [(2, 1), (3, 2), (757, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_757
set_option maxRecDepth 4096 in
private theorem prime_191241319 : Nat.Prime 191241319 := by
  apply lucasFromFactors 191241319 3 [(2, 1), (3, 1), (2339, 1), (13627, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_2339
    · exact prime_13627
set_option maxRecDepth 4096 in
private theorem prime_467 : Nat.Prime 467 := by decide
set_option maxRecDepth 4096 in
private theorem prime_26153 : Nat.Prime 26153 := by
  apply lucasFromFactors 26153 3 [(2, 3), (7, 1), (467, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_7
    · exact prime_467
set_option maxRecDepth 4096 in
private theorem prime_1464569 : Nat.Prime 1464569 := by
  apply lucasFromFactors 1464569 3 [(2, 3), (7, 1), (26153, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_7
    · exact prime_26153
set_option maxRecDepth 4096 in
private theorem prime_196252247 : Nat.Prime 196252247 := by
  apply lucasFromFactors 196252247 5 [(2, 1), (67, 1), (1464569, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_67
    · exact prime_1464569
set_option maxRecDepth 4096 in
private theorem prime_149 : Nat.Prime 149 := by decide
set_option maxRecDepth 4096 in
private theorem prime_146021 : Nat.Prime 146021 := by
  apply lucasFromFactors 146021 2 [(2, 2), (5, 1), (7, 2), (149, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_5
    · exact prime_7
    · exact prime_149
set_option maxRecDepth 4096 in
private theorem prime_8177177 : Nat.Prime 8177177 := by
  apply lucasFromFactors 8177177 3 [(2, 3), (7, 1), (146021, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_7
    · exact prime_146021
set_option maxRecDepth 4096 in
private theorem prime_196252249 : Nat.Prime 196252249 := by
  apply lucasFromFactors 196252249 11 [(2, 3), (3, 1), (8177177, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_8177177
set_option maxRecDepth 4096 in
private theorem prime_487 : Nat.Prime 487 := by decide
set_option maxRecDepth 4096 in
private theorem prime_613 : Nat.Prime 613 := by decide
set_option maxRecDepth 4096 in
private theorem prime_6131 : Nat.Prime 6131 := by
  apply lucasFromFactors 6131 2 [(2, 1), (5, 1), (613, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_5
    · exact prime_613
set_option maxRecDepth 4096 in
private theorem prime_203034197 : Nat.Prime 203034197 := by
  apply lucasFromFactors 203034197 2 [(2, 2), (17, 1), (487, 1), (6131, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_17
    · exact prime_487
    · exact prime_6131
set_option maxRecDepth 4096 in
private theorem prime_991 : Nat.Prime 991 := by decide
set_option maxRecDepth 4096 in
private theorem prime_21803 : Nat.Prime 21803 := by
  apply lucasFromFactors 21803 2 [(2, 1), (11, 1), (991, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_11
    · exact prime_991
set_option maxRecDepth 4096 in
private theorem prime_43607 : Nat.Prime 43607 := by
  apply lucasFromFactors 43607 5 [(2, 1), (21803, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_21803
set_option maxRecDepth 4096 in
private theorem prime_33839033 : Nat.Prime 33839033 := by
  apply lucasFromFactors 33839033 3 [(2, 3), (97, 1), (43607, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_97
    · exact prime_43607
set_option maxRecDepth 4096 in
private theorem prime_203034199 : Nat.Prime 203034199 := by
  apply lucasFromFactors 203034199 3 [(2, 1), (3, 1), (33839033, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_33839033

private def validKs : List ℕ := [1265, 1325, 1335, 1370, 1405, 1495, 1500, 1570, 1605, 1620, 1655, 1690, 1755, 1810, 1815, 1845, 1860, 1915, 1950, 1990, 2040, 2090, 2280, 2285, 2305, 2335, 2375]

private theorem not_prime_of_mod (m d : ℕ) (hd1 : 1 < d) (hd2 : d < m) (h : m % d = 0) : ¬ m.Prime := by
  intro hp
  rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h) with rfl | rfl <;> omega

private def checkComposite (m : ℕ) : Bool :=
  (List.range 125).any fun i => let d := i + 2; d < m && m % d == 0

private theorem not_prime_of_checkComposite (m : ℕ) (h : checkComposite m = true) : ¬ m.Prime := by
  unfold checkComposite at h
  rw [List.any_eq_true] at h
  obtain ⟨i, _, hi⟩ := h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hi
  exact not_prime_of_mod m (i + 2) (by omega) hi.1 hi.2

private theorem valid_or_composite :
    ∀ j : Fin 240, let k := 1205 + 5 * j.val
      k % 7 ≠ 0 → k ∈ validKs ∨ checkComposite (6 * k - 1) = true ∨ checkComposite (6 * k + 1) = true := by
  decide +kernel

private theorem no_small_prime_dvd {k n : ℕ} (h1 : (6 * n - 1).Prime) (h2 : (6 * n + 1).Prime)
    (hlt : 6 * k < 6 * n - 1) :
    ∀ p : ℕ, p.Prime → 11 ≤ p → p ≤ 6 * k → ¬ p ∣ (6 * n - 1) * (6 * n + 1) := by
  intro p hp _ hpk hdvd
  rcases hp.dvd_mul.mp hdvd with h | h
  · have := (Nat.prime_dvd_prime_iff_eq hp h1).mp h; omega
  · have := (Nat.prime_dvd_prime_iff_eq hp h2).mp h; omega

theorem OMA.solution : OMA.R_mse_5135958_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro k hlo hhi h5 h7 hp1 hp2
  have hmem : k ∈ validKs := by
    have hj : (k - 1205) / 5 < 240 := by omega
    have hkeq : 1205 + 5 * ((k - 1205) / 5) = k := by omega
    have hvc := valid_or_composite ⟨(k - 1205) / 5, hj⟩
    dsimp only at hvc
    rw [hkeq] at hvc
    rcases hvc h7 with hk | hc1 | hc2
    · exact hk
    · exact absurd hp1 (not_prime_of_checkComposite _ hc1)
    · exact absurd hp2 (not_prime_of_checkComposite _ hc2)
  simp only [validKs, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨9598837, by omega, by omega, by omega, by omega, no_small_prime_dvd prime_57593021 prime_57593023 (by omega)⟩
  · exact ⟨10531117, by omega, by omega, by omega, by omega, no_small_prime_dvd prime_63186701 prime_63186703 (by omega)⟩
  · exact ⟨10690785, by omega, by omega, by omega, by omega, no_small_prime_dvd prime_64144709 prime_64144711 (by omega)⟩
  · exact ⟨11258690, by omega, by omega, by omega, by omega, no_small_prime_dvd prime_67552139 prime_67552141 (by omega)⟩
  · exact ⟨11841345, by omega, by omega, by omega, by omega, no_small_prime_dvd prime_71048069 prime_71048071 (by omega)⟩
  · exact ⟨13407230, by omega, by omega, by omega, by omega, no_small_prime_dvd prime_80443379 prime_80443381 (by omega)⟩
  · exact ⟨13497012, by omega, by omega, by omega, by omega, no_small_prime_dvd prime_80982071 prime_80982073 (by omega)⟩
  · exact ⟨14786307, by omega, by omega, by omega, by omega, no_small_prime_dvd prime_88717841 prime_88717843 (by omega)⟩
  · exact ⟨15452962, by omega, by omega, by omega, by omega, no_small_prime_dvd prime_92717771 prime_92717773 (by omega)⟩
  · exact ⟨15743185, by omega, by omega, by omega, by omega, no_small_prime_dvd prime_94459109 prime_94459111 (by omega)⟩
  · exact ⟨16430853, by omega, by omega, by omega, by omega, no_small_prime_dvd prime_98585117 prime_98585119 (by omega)⟩
  · exact ⟨17133252, by omega, by omega, by omega, by omega, no_small_prime_dvd prime_102799511 prime_102799513 (by omega)⟩
  · exact ⟨18476650, by omega, by omega, by omega, by omega, no_small_prime_dvd prime_110859899 prime_110859901 (by omega)⟩
  · exact ⟨19653043, by omega, by omega, by omega, by omega, no_small_prime_dvd prime_117918257 prime_117918259 (by omega)⟩
  · exact ⟨19761752, by omega, by omega, by omega, by omega, no_small_prime_dvd prime_118570511 prime_118570513 (by omega)⟩
  · exact ⟨20420473, by omega, by omega, by omega, by omega, no_small_prime_dvd prime_122522837 prime_122522839 (by omega)⟩
  · exact ⟨20753882, by omega, by omega, by omega, by omega, no_small_prime_dvd prime_124523291 prime_124523293 (by omega)⟩
  · exact ⟨21999532, by omega, by omega, by omega, by omega, no_small_prime_dvd prime_131997191 prime_131997193 (by omega)⟩
  · exact ⟨22811133, by omega, by omega, by omega, by omega, no_small_prime_dvd prime_136866797 prime_136866799 (by omega)⟩
  · exact ⟨23756663, by omega, by omega, by omega, by omega, no_small_prime_dvd prime_142539977 prime_142539979 (by omega)⟩
  · exact ⟨24965572, by omega, by omega, by omega, by omega, no_small_prime_dvd prime_149793431 prime_149793433 (by omega)⟩
  · exact ⟨26204472, by omega, by omega, by omega, by omega, no_small_prime_dvd prime_157226831 prime_157226833 (by omega)⟩
  · exact ⟨31185982, by omega, by omega, by omega, by omega, no_small_prime_dvd prime_187115891 prime_187115893 (by omega)⟩
  · exact ⟨31322842, by omega, by omega, by omega, by omega, no_small_prime_dvd prime_187937051 prime_187937053 (by omega)⟩
  · exact ⟨31873553, by omega, by omega, by omega, by omega, no_small_prime_dvd prime_191241317 prime_191241319 (by omega)⟩
  · exact ⟨32708708, by omega, by omega, by omega, by omega, no_small_prime_dvd prime_196252247 prime_196252249 (by omega)⟩
  · exact ⟨33839033, by omega, by omega, by omega, by omega, no_small_prime_dvd prime_203034197 prime_203034199 (by omega)⟩

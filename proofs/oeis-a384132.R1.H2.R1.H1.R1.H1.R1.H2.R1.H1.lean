import OMAReductions.R_oeis_a384132_R1_H2_R1_H1_R1_H1_R1_H2_R1

-- Step oeis-a384132.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1: for each prime p = 3 * s + 1 in (5096, 10192],
-- an explicit x < y < z < w with x ^ 3 + y ^ 3 + z ^ 3 + w ^ 3 = p ^ 3.
-- Credit: @bcrowther86-eng

private theorem block0 (s : ℕ) (h1 : 1699 ≤ s) (h2 : s ≤ 1798) (hp : (3 * s + 1).Prime) :
    ∃ x y z w : ℕ, 0 < x ∧ x < y ∧ y < z ∧ z < w ∧ x ^ 3 + y ^ 3 + z ^ 3 + w ^ 3 = (3 * s + 1) ^ 3 := by
  interval_cases s
  · exact absurd hp (by norm_num)
  · exact ⟨408, 521, 637, 5095, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨112, 866, 1068, 5083, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨327, 390, 883, 5103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨7, 554, 724, 5112, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨74, 441, 733, 5161, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨51, 280, 853, 5171, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨173, 195, 613, 5194, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨325, 449, 763, 5202, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨231, 313, 339, 5226, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨4, 333, 663, 5229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨201, 322, 348, 5280, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨294, 571, 726, 5316, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨364, 454, 816, 5339, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)

private theorem block1 (s : ℕ) (h1 : 1799 ≤ s) (h2 : s ≤ 1898) (hp : (3 * s + 1).Prime) :
    ∃ x y z w : ℕ, 0 < x ∧ x < y ∧ y < z ∧ z < w ∧ x ^ 3 + y ^ 3 + z ^ 3 + w ^ 3 = (3 * s + 1) ^ 3 := by
  interval_cases s
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨178, 287, 388, 5406, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨151, 241, 413, 5412, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨548, 693, 823, 5407, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨145, 175, 431, 5430, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨13, 840, 902, 5422, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨259, 524, 772, 5436, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨144, 416, 577, 5446, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨413, 561, 664, 5473, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨208, 218, 415, 5502, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨409, 420, 792, 5514, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨326, 504, 871, 5518, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨13, 334, 1052, 5544, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨49, 195, 647, 5560, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨549, 553, 1075, 5552, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨99, 307, 399, 5580, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨279, 352, 742, 5618, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨70, 120, 873, 5634, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨103, 336, 384, 5646, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨21, 624, 852, 5644, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨214, 483, 1314, 5634, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨51, 560, 1084, 5668, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨209, 379, 1032, 5677, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)

private theorem block2 (s : ℕ) (h1 : 1899 ≤ s) (h2 : s ≤ 1998) (hp : (3 * s + 1).Prime) :
    ∃ x y z w : ℕ, 0 < x ∧ x < y ∧ y < z ∧ z < w ∧ x ^ 3 + y ^ 3 + z ^ 3 + w ^ 3 = (3 * s + 1) ^ 3 := by
  interval_cases s
  · exact absurd hp (by norm_num)
  · exact ⟨435, 451, 679, 5696, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨168, 325, 541, 5735, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨67, 530, 943, 5733, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨247, 252, 913, 5741, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨100, 315, 408, 5778, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨274, 399, 748, 5786, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨780, 813, 933, 5803, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨144, 332, 643, 5824, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨192, 511, 645, 5835, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨315, 376, 754, 5846, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨284, 553, 808, 5850, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨234, 565, 1106, 5854, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨319, 494, 1029, 5869, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨204, 454, 904, 5915, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨321, 328, 336, 5952, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)

private theorem block3 (s : ℕ) (h1 : 1999 ≤ s) (h2 : s ≤ 2098) (hp : (3 * s + 1).Prime) :
    ∃ x y z w : ℕ, 0 < x ∧ x < y ∧ y < z ∧ z < w ∧ x ^ 3 + y ^ 3 + z ^ 3 + w ^ 3 = (3 * s + 1) ^ 3 := by
  interval_cases s
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨283, 763, 897, 5996, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨223, 355, 546, 6035, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨212, 238, 987, 6034, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨3, 506, 952, 6058, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨279, 421, 702, 6069, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨13, 109, 1034, 6069, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨210, 322, 946, 6083, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨178, 766, 1001, 6108, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨634, 670, 702, 6125, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨81, 679, 783, 6144, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨310, 544, 1203, 6146, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨312, 567, 979, 6189, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨172, 320, 427, 6210, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨43, 147, 483, 6216, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨141, 360, 406, 6228, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨175, 250, 458, 6246, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨7, 206, 478, 6270, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨481, 523, 602, 6273, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)

private theorem block4 (s : ℕ) (h1 : 2099 ≤ s) (h2 : s ≤ 2198) (hp : (3 * s + 1).Prime) :
    ∃ x y z w : ℕ, 0 < x ∧ x < y ∧ y < z ∧ z < w ∧ x ^ 3 + y ^ 3 + z ^ 3 + w ^ 3 = (3 * s + 1) ^ 3 := by
  interval_cases s
  · exact absurd hp (by norm_num)
  · exact ⟨533, 886, 978, 6286, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨429, 567, 604, 6333, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨147, 169, 483, 6342, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨495, 651, 934, 6351, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨126, 632, 943, 6358, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨57, 171, 784, 6369, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨359, 568, 637, 6375, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨133, 140, 490, 6396, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨324, 428, 637, 6418, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨702, 772, 1267, 6404, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨35, 282, 706, 6448, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨144, 376, 982, 6461, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨1, 237, 483, 6480, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨20, 217, 720, 6526, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨214, 464, 651, 6544, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨454, 760, 792, 6545, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨24, 163, 966, 6564, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨170, 193, 490, 6576, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)

private theorem block5 (s : ℕ) (h1 : 2199 ≤ s) (h2 : s ≤ 2298) (hp : (3 * s + 1).Prime) :
    ∃ x y z w : ℕ, 0 < x ∧ x < y ∧ y < z ∧ z < w ∧ x ^ 3 + y ^ 3 + z ^ 3 + w ^ 3 = (3 * s + 1) ^ 3 := by
  interval_cases s
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨152, 399, 688, 6604, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨463, 896, 1155, 6601, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨57, 489, 931, 6630, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨4, 237, 728, 6658, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨553, 702, 1068, 6660, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨91, 570, 851, 6673, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨147, 179, 733, 6688, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨256, 366, 847, 6698, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨528, 589, 840, 6702, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨58, 237, 929, 6727, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨273, 319, 1478, 6739, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨535, 783, 1127, 6766, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨473, 490, 691, 6789, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨97, 105, 652, 6821, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨51, 240, 817, 6825, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨357, 361, 363, 6840, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨346, 543, 924, 6864, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨78, 139, 655, 6881, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)

private theorem block6 (s : ℕ) (h1 : 2299 ≤ s) (h2 : s ≤ 2398) (hp : (3 * s + 1).Prime) :
    ∃ x y z w : ℕ, 0 < x ∧ x < y ∧ y < z ∧ z < w ∧ x ^ 3 + y ^ 3 + z ^ 3 + w ^ 3 = (3 * s + 1) ^ 3 := by
  interval_cases s
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨39, 433, 859, 6902, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨384, 469, 650, 6946, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨467, 657, 973, 6952, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨144, 406, 423, 6966, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨747, 1033, 1120, 6971, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨405, 497, 631, 6994, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨232, 390, 1036, 7019, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨513, 819, 867, 7030, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨231, 343, 459, 7056, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨96, 694, 952, 7061, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨105, 859, 1181, 7114, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨182, 283, 963, 7153, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨9, 364, 746, 7174, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)

private theorem block7 (s : ℕ) (h1 : 2399 ≤ s) (h2 : s ≤ 2498) (hp : (3 * s + 1).Prime) :
    ∃ x y z w : ℕ, 0 < x ∧ x < y ∧ y < z ∧ z < w ∧ x ^ 3 + y ^ 3 + z ^ 3 + w ^ 3 = (3 * s + 1) ^ 3 := by
  interval_cases s
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨217, 393, 622, 7205, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨221, 594, 628, 7210, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨262, 819, 1338, 7200, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨430, 637, 1382, 7218, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨48, 196, 531, 7242, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨268, 357, 831, 7293, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨19, 51, 543, 7308, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨320, 477, 937, 7315, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨196, 613, 962, 7326, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨215, 226, 520, 7350, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨545, 559, 1281, 7354, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨342, 345, 436, 7392, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨124, 1139, 1180, 7392, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨272, 441, 730, 7414, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨331, 344, 448, 7458, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨741, 795, 1533, 7450, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨49, 194, 1146, 7480, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)

private theorem block8 (s : ℕ) (h1 : 2499 ≤ s) (h2 : s ≤ 2598) (hp : (3 * s + 1).Prime) :
    ∃ x y z w : ℕ, 0 < x ∧ x < y ∧ y < z ∧ z < w ∧ x ^ 3 + y ^ 3 + z ^ 3 + w ^ 3 = (3 * s + 1) ^ 3 := by
  interval_cases s
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨48, 819, 990, 7498, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨268, 497, 1116, 7528, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨244, 506, 717, 7546, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨147, 563, 946, 7555, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨53, 916, 1218, 7558, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨413, 481, 1009, 7584, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨147, 263, 793, 7600, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨159, 724, 1729, 7589, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨301, 417, 1361, 7624, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨273, 894, 1009, 7659, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨140, 520, 729, 7678, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨457, 714, 845, 7681, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨166, 658, 843, 7694, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨47, 505, 741, 7714, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨78, 987, 1108, 7710, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨741, 1120, 1250, 7720, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨280, 569, 1018, 7746, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨42, 180, 559, 7758, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨245, 829, 883, 7782, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)

private theorem block9 (s : ℕ) (h1 : 2599 ≤ s) (h2 : s ≤ 2698) (hp : (3 * s + 1).Prime) :
    ∃ x y z w : ℕ, 0 < x ∧ x < y ∧ y < z ∧ z < w ∧ x ^ 3 + y ^ 3 + z ^ 3 + w ^ 3 = (3 * s + 1) ^ 3 := by
  interval_cases s
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨77, 169, 565, 7866, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨383, 469, 1045, 7866, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨1, 35, 571, 7878, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨559, 569, 591, 7924, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨232, 758, 1077, 7924, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨49, 873, 1013, 7942, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨7, 339, 1089, 7956, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨118, 210, 1150, 7985, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨46, 76, 987, 8006, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨180, 441, 466, 8016, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨189, 195, 565, 8052, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨135, 825, 1059, 8050, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨287, 871, 883, 8082, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)

private theorem block10 (s : ℕ) (h1 : 2699 ≤ s) (h2 : s ≤ 2798) (hp : (3 * s + 1).Prime) :
    ∃ x y z w : ℕ, 0 < x ∧ x < y ∧ y < z ∧ z < w ∧ x ^ 3 + y ^ 3 + z ^ 3 + w ^ 3 = (3 * s + 1) ^ 3 := by
  interval_cases s
  · exact absurd hp (by norm_num)
  · exact ⟨106, 573, 589, 8099, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨143, 495, 1024, 8155, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨426, 559, 1400, 8152, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨115, 150, 842, 8176, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨22, 23, 586, 8190, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨399, 837, 1053, 8200, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨76, 162, 845, 8218, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨798, 1068, 1150, 8217, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨639, 811, 861, 8256, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨79, 728, 757, 8265, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨166, 868, 996, 8279, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨168, 220, 845, 8290, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨44, 682, 1407, 8296, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨325, 399, 1297, 8306, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨244, 429, 1049, 8323, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨201, 648, 1170, 8344, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨145, 364, 542, 8376, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨252, 894, 1053, 8380, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)

private theorem block11 (s : ℕ) (h1 : 2799 ≤ s) (h2 : s ≤ 2898) (hp : (3 * s + 1).Prime) :
    ∃ x y z w : ℕ, 0 < x ∧ x < y ∧ y < z ∧ z < w ∧ x ^ 3 + y ^ 3 + z ^ 3 + w ^ 3 = (3 * s + 1) ^ 3 := by
  interval_cases s
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨387, 798, 1104, 8410, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨678, 693, 1141, 8421, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨283, 597, 1138, 8435, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨399, 705, 1149, 8452, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨84, 304, 851, 8464, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨361, 390, 994, 8516, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨616, 1236, 1423, 8504, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨91, 423, 712, 8537, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨18, 476, 1651, 8542, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨153, 502, 1061, 8575, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨94, 111, 872, 8596, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨146, 469, 1285, 8613, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨61, 336, 570, 8628, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨476, 720, 1153, 8632, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨22, 315, 1385, 8635, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨405, 725, 1534, 8659, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨382, 702, 1476, 8673, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)

private theorem block12 (s : ℕ) (h1 : 2899 ≤ s) (h2 : s ≤ 2998) (hp : (3 * s + 1).Prime) :
    ∃ x y z w : ℕ, 0 < x ∧ x < y ∧ y < z ∧ z < w ∧ x ^ 3 + y ^ 3 + z ^ 3 + w ^ 3 = (3 * s + 1) ^ 3 := by
  interval_cases s
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨346, 699, 910, 8702, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨147, 523, 1131, 8706, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨560, 583, 1188, 8710, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨376, 403, 1008, 8726, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨128, 214, 601, 8736, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨81, 462, 508, 8760, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨420, 715, 1056, 8772, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨280, 540, 803, 8800, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨90, 469, 1152, 8814, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨351, 418, 1018, 8834, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨117, 277, 597, 8862, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨94, 847, 1016, 8880, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨364, 828, 829, 8888, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨13, 418, 959, 8919, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨770, 841, 1032, 8920, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨737, 865, 1035, 8932, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨329, 1033, 1084, 8961, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)

private theorem block13 (s : ℕ) (h1 : 2999 ≤ s) (h2 : s ≤ 3098) (hp : (3 * s + 1).Prime) :
    ∃ x y z w : ℕ, 0 < x ∧ x < y ∧ y < z ∧ z < w ∧ x ^ 3 + y ^ 3 + z ^ 3 + w ^ 3 = (3 * s + 1) ^ 3 := by
  interval_cases s
  · exact absurd hp (by norm_num)
  · exact ⟨30, 202, 1246, 8993, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨432, 448, 1015, 9002, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨428, 493, 919, 9009, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨832, 1005, 1225, 9029, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨49, 600, 915, 9045, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨14, 540, 835, 9064, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨203, 664, 762, 9088, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨240, 265, 987, 9099, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨147, 489, 505, 9108, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨463, 514, 1148, 9120, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨10, 210, 1258, 9125, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨364, 368, 535, 9150, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨43, 59, 631, 9156, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨48, 910, 1005, 9174, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨184, 763, 1326, 9176, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨144, 199, 624, 9198, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨112, 858, 865, 9236, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨357, 484, 1042, 9272, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨266, 961, 1299, 9271, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)

private theorem block14 (s : ℕ) (h1 : 3099 ≤ s) (h2 : s ≤ 3198) (hp : (3 * s + 1).Prime) :
    ∃ x y z w : ℕ, 0 < x ∧ x < y ∧ y < z ∧ z < w ∧ x ^ 3 + y ^ 3 + z ^ 3 + w ^ 3 = (3 * s + 1) ^ 3 := by
  interval_cases s
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨251, 343, 589, 9318, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨28, 146, 921, 9334, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨364, 575, 1168, 9336, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨343, 451, 732, 9347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨403, 694, 1197, 9383, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨7, 831, 1327, 9386, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨91, 103, 641, 9402, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨6, 198, 637, 9420, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨192, 784, 1241, 9424, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨153, 249, 1384, 9429, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨573, 703, 931, 9458, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨874, 893, 1435, 9495, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨52, 378, 603, 9546, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)

private theorem block15 (s : ℕ) (h1 : 3199 ≤ s) (h2 : s ≤ 3298) (hp : (3 * s + 1).Prime) :
    ∃ x y z w : ℕ, 0 < x ∧ x < y ∧ y < z ∧ z < w ∧ x ^ 3 + y ^ 3 + z ^ 3 + w ^ 3 = (3 * s + 1) ^ 3 := by
  interval_cases s
  · exact absurd hp (by norm_num)
  · exact ⟨22, 896, 1209, 9592, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨286, 357, 1096, 9608, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨495, 501, 952, 9615, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨621, 693, 1245, 9622, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨155, 364, 610, 9642, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨112, 297, 1181, 9643, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨133, 568, 1724, 9642, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨791, 936, 1660, 9658, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨84, 806, 1753, 9676, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨147, 559, 730, 9719, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨88, 264, 941, 9730, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨296, 673, 931, 9735, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨687, 895, 987, 9762, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨31, 91, 659, 9780, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨538, 750, 1198, 9779, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨483, 696, 1290, 9802, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨150, 1018, 1078, 9809, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨210, 757, 1716, 9810, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨203, 586, 1608, 9844, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨181, 406, 1031, 9867, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨14, 510, 907, 9880, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)

private theorem block16 (s : ℕ) (h1 : 3299 ≤ s) (h2 : s ≤ 3397) (hp : (3 * s + 1).Prime) :
    ∃ x y z w : ℕ, 0 < x ∧ x < y ∧ y < z ∧ z < w ∧ x ^ 3 + y ^ 3 + z ^ 3 + w ^ 3 = (3 * s + 1) ^ 3 := by
  interval_cases s
  · exact absurd hp (by norm_num)
  · exact ⟨7, 396, 1963, 9875, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨77, 154, 1675, 9891, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨148, 514, 1547, 9918, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨259, 403, 1119, 9944, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨70, 960, 1144, 9959, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨234, 1045, 1343, 9961, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨385, 404, 562, 10008, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨634, 754, 1127, 10032, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨606, 693, 871, 10065, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨138, 462, 589, 10092, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨453, 904, 1001, 10093, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨398, 432, 919, 10108, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨37, 1112, 1648, 10122, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨336, 766, 1607, 10144, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨213, 815, 1309, 10168, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)

theorem OMA.solution : OMA.R_oeis_a384132_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro p hlo hhi hp hmod
  obtain ⟨s, rfl⟩ : ∃ s, p = 3 * s + 1 := ⟨p / 3, by omega⟩
  by_cases b0 : s ≤ 1798
  · exact block0 s (by omega) b0 hp
  by_cases b1 : s ≤ 1898
  · exact block1 s (by omega) b1 hp
  by_cases b2 : s ≤ 1998
  · exact block2 s (by omega) b2 hp
  by_cases b3 : s ≤ 2098
  · exact block3 s (by omega) b3 hp
  by_cases b4 : s ≤ 2198
  · exact block4 s (by omega) b4 hp
  by_cases b5 : s ≤ 2298
  · exact block5 s (by omega) b5 hp
  by_cases b6 : s ≤ 2398
  · exact block6 s (by omega) b6 hp
  by_cases b7 : s ≤ 2498
  · exact block7 s (by omega) b7 hp
  by_cases b8 : s ≤ 2598
  · exact block8 s (by omega) b8 hp
  by_cases b9 : s ≤ 2698
  · exact block9 s (by omega) b9 hp
  by_cases b10 : s ≤ 2798
  · exact block10 s (by omega) b10 hp
  by_cases b11 : s ≤ 2898
  · exact block11 s (by omega) b11 hp
  by_cases b12 : s ≤ 2998
  · exact block12 s (by omega) b12 hp
  by_cases b13 : s ≤ 3098
  · exact block13 s (by omega) b13 hp
  by_cases b14 : s ≤ 3198
  · exact block14 s (by omega) b14 hp
  by_cases b15 : s ≤ 3298
  · exact block15 s (by omega) b15 hp
  exact block16 s (by omega) (by omega) hp

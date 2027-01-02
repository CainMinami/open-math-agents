import OMAStatements.S_oeis_a280417_c2

open OMA.S_oeis_a280417_c2

namespace PrimeBlocks

/- 前五种偏移量分别保留，其余偏移量只记录模 30 的余数。
   在第 i 位取值 b 后，保留所有仍有可能的代表元。 -/
def step (rs : List ℕ) (i : ℕ) (b : Bool) : List ℕ :=
  rs.filter fun r =>
    if r < 5 then b == decide (Nat.Prime (r + i + 1))
    else !b || Nat.gcd (r + i + 1) 30 == 1

/- 每步按当前位分成两支。代表元列表为空时，整支都被排除。 -/
def words : ℕ → ℕ → List ℕ → List (List Bool)
  | 0, _, rs => if rs.isEmpty then [] else [[]]
  | n + 1, i, rs =>
    if rs.isEmpty then [] else
      (words n (i + 1) (step rs i false)).map (List.cons false) ++
      (words n (i + 1) (step rs i true)).map (List.cons true)

/- 用相同的分支递归直接计数，避免在每个长度都构建完整的块列表。 -/
def count : ℕ → ℕ → List ℕ → ℕ
  | 0, _, rs => if rs.isEmpty then 0 else 1
  | n + 1, i, rs =>
    if rs.isEmpty then 0 else
      count n (i + 1) (step rs i false) + count n (i + 1) (step rs i true)

def quick (m : ℕ) : Bool :=
  if m ≤ 172 then decide (Nat.Prime m) else Nat.gcd m (Nat.factorial 172) == 1

def sample : ℕ → ℕ → List Bool
  | 0, _ => []
  | n + 1, s => quick (s + 1) :: sample n (s + 1)

/- 按字典序为每个长度 22 的候选块给出一个实际偏移量。 -/
def starts : List ℕ :=
  [1327, 1129, 1130, 887, 1131, 888, 1132, 523, 889, 1133, 524, 890, 1134, 1383,
   525, 891, 1071, 1135, 1261, 1384, 526, 892, 1072, 1136, 1262, 773, 2595, 317,
   2319, 113, 293, 1137, 2115, 1263, 3237, 774, 2596, 318, 2320, 114, 294, 1138,
   2116, 1264, 3238, 199, 619, 467, 319, 1531, 2321, 895, 115, 1681, 211, 509,
   1307, 1265, 2069, 200, 620, 468, 320, 1532, 2322, 896, 116, 1682, 212, 510,
   1308, 1266, 2070, 283, 201, 777, 621, 691, 469, 321, 241, 1533, 1647, 2323,
   5461, 3333, 897, 663, 117, 1683, 5727, 213, 15717, 511, 409, 139, 421, 2227,
   337, 181, 1471, 284, 202, 778, 622, 692, 470, 322, 242, 1534, 1648, 2324,
   5462, 3334, 898, 664, 118, 1684, 5728, 214, 15718, 512, 410, 140, 422, 2228,
   338, 182, 1472, 1251, 285, 203, 789, 683, 401, 693, 711, 471, 3441, 323,
   1965, 243, 549, 743, 1649, 3753, 2325, 5463, 761, 389, 491, 119, 1685, 1439,
   215, 89, 513, 3549, 1143, 411, 1023, 141, 423, 2121, 3663, 2229, 339, 1269,
   183, 1473, 1252, 286, 204, 790, 684, 402, 694, 712, 472, 3442, 324, 1966,
   244, 550, 744, 1650, 3754, 2326, 5464, 762, 390, 492, 120, 1686, 1440, 216,
   90, 514, 3550, 1144, 412, 1024, 142, 424, 2122, 3664, 2230, 340, 1270, 184,
   1474, 1063, 1825, 287, 1231, 205, 503, 685, 541, 403, 331, 677, 353, 383,
   83, 941, 325, 971, 245, 361, 251, 727, 151, 601, 1855, 167, 47, 5465,
   763, 2287, 391, 481, 73, 157, 121, 1591, 607, 271, 1441, 61, 301, 31,
   1861, 91, 515, 653, 233, 131, 563, 143, 425, 23, 3665, 2231, 341, 1271,
   185, 1475, 1064, 1826, 288, 1232, 206, 504, 686, 542, 404, 332, 678, 354,
   384, 84, 942, 326, 972, 246, 362, 252, 728, 152, 602, 1856, 168, 48,
   5466, 764, 2288, 392, 482, 74, 158, 122, 1592, 608, 272, 1442, 62, 302,
   32, 1862, 92, 516, 654, 234, 132, 564, 144, 426, 24, 3666, 2232, 342,
   1272, 186, 1476, 883, 1065, 1827, 2217, 313, 109, 463, 1527, 993, 207, 505,
   2065, 783, 687, 543, 4197, 405, 12597, 333, 1467, 1189, 397, 355, 739, 385,
   487, 1435, 85, 943, 499, 537, 327, 349, 79, 937, 247, 363, 2667, 43,
   2283, 729, 153, 3309, 603, 2367, 1983, 1857, 649, 127, 559, 19, 5467, 1597,
   2469, 765, 2613, 2289, 393, 735, 483, 495, 75, 933, 159, 123, 2535, 1593,
   1659, 609, 273, 29379, 1443, 63, 303, 1989, 33, 219, 1863, 93, 517, 1927,
   193, 655, 277, 235, 133, 175, 1057, 565, 3295, 145, 4717, 67, 55, 25,
   103, 457, 1993, 343, 37, 13, 187, 817, 97, 7, 884, 1066, 1828, 2218,
   314, 110, 464, 1528, 994, 208, 506, 2066, 784, 688, 544, 4198, 406, 12598,
   334, 1468, 1190, 398, 356, 740, 386, 488, 1436, 86, 944, 500, 538, 328,
   350, 80, 938, 248, 364, 2668, 44, 2284, 730, 154, 3310, 604, 2368, 1984,
   1858, 650, 128, 560, 20, 5468, 1598, 2470, 766, 2614, 2290, 394, 736, 484,
   496, 76, 934, 160, 124, 2536, 1594, 1660, 610, 274, 29380, 1444, 64, 304,
   1990, 34, 220, 1864, 94, 518, 1928, 194, 656, 278, 236, 134, 176, 1058,
   566, 3296, 146, 4718, 68, 56, 26, 104, 458, 1994, 344, 38, 14, 188,
   818, 98, 8, 1127, 885, 521, 1257, 1829, 1931, 771, 315, 111, 291, 197,
   465, 1529, 5259, 659, 209, 507, 1305, 3657, 2067, 281, 689, 239, 4199, 407,
   137, 335, 179, 1371, 1191, 681, 399, 981, 357, 741, 1977, 759, 387, 489,
   2529, 10257, 1437, 447, 87, 1061, 945, 989, 501, 539, 329, 675, 351, 381,
   81, 939, 969, 1739, 249, 149, 599, 165, 45, 2285, 731, 71, 3311, 269,
   59, 29, 1859, 2961, 651, 231, 129, 561, 591, 2331, 21, 5469, 8079, 12099,
   1599, 881, 107, 461, 1301, 395, 737, 485, 497, 77, 935, 41, 125, 17,
   1595, 1661, 191, 275, 18041, 1445, 65, 101, 1991, 35, 11, 1865, 5, 1665,
   519, 2589, 1929, 195, 3165, 657, 17187, 279, 1149, 237, 4239, 3357, 135, 8217,
   177, 1059, 1227, 567, 1029, 4647, 3297, 147, 597, 4719, 10089, 69, 5847, 267,
   57, 27, 5637, 879, 105, 459, 1299, 2235, 1995, 1485, 345, 1089, 39, 225,
   15, 3459, 189, 819, 18039, 99, 19419, 1479, 9, 3, 0, 1128, 886, 522,
   1258, 1830, 1932, 772, 316, 112, 292, 198, 466, 1530, 5260, 660, 210, 508,
   1306, 3658, 2068, 282, 690, 240, 4200, 408, 138, 336, 180, 1372, 1192, 682,
   400, 982, 358, 742, 1978, 760, 388, 490, 2530, 10258, 1438, 448, 88, 1062,
   946, 990, 502, 540, 330, 676, 352, 382, 82, 940, 970, 1740, 250, 150,
   600, 166, 46, 2286, 732, 72, 3312, 270, 60, 30, 1860, 2962, 652, 232,
   130, 562, 592, 2332, 22, 5470, 8080, 12100, 1600, 882, 108, 462, 1302, 396,
   738, 486, 498, 78, 936, 42, 126, 18, 1596, 1662, 192, 276, 18042, 1446,
   66, 102, 1992, 36, 12, 1866, 6, 1666, 520, 2590, 1930, 196, 3166, 658,
   17188, 280, 1150, 238, 4240, 3358, 136, 8218, 178, 1060, 1228, 568, 1030, 4648,
   3298, 148, 598, 4720, 10090, 70, 5848, 268, 58, 28, 5638, 880, 106, 460,
   1300, 2236, 1996, 1486, 346, 1090, 40, 226, 16, 3460, 190, 820, 18040, 100,
   19420, 1480, 10, 4, 2, 1]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem certificate :
    (words 22 0 (List.range 35) == starts.map (sample 22)) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem totals :
    (List.range 23).map (fun n => count n 0 (List.range 35)) =
      [1, 2, 4, 7, 9, 13, 16, 22, 28, 38, 48, 62, 76, 104, 132, 174,
       216, 273, 330, 435, 540, 700, 860] := by
  decide +kernel


theorem words_empty (n i : ℕ) : words n i [] = [] := by
  cases n <;> simp [words]

theorem cons_mem {n i : ℕ} {rs : List ℕ} {b : Bool} {w : List Bool} :
    b :: w ∈ words (n + 1) i rs ↔ w ∈ words n (i + 1) (step rs i b) := by
  cases rs with
  | nil => simp [step, words_empty]
  | cons r rs => cases b <;> simp [words]

theorem words_nodup (n i : ℕ) (rs : List ℕ) : (words n i rs).Nodup := by
  induction n generalizing i rs with
  | zero => cases rs <;> simp [words]
  | succ n ih =>
    rw [words]
    split
    · exact List.nodup_nil
    refine List.Nodup.append ((ih _ _).map (by intro x y h; exact (List.cons.inj h).2))
      ((ih _ _).map (by intro x y h; exact (List.cons.inj h).2)) ?_
    intro w h₀ h₁
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp h₀
    obtain ⟨y, _, e⟩ := List.mem_map.mp h₁
    cases e

theorem words_length (n i : ℕ) (rs : List ℕ) :
    (words n i rs).length = count n i rs := by
  induction n generalizing i rs with
  | zero => cases rs <;> simp [words, count]
  | succ n ih => cases rs <;> simp [words, count, ih]

/- 若代表元 r 表示实际偏移量 s，读到真实的下一位后它仍会保留。 -/
def Represents (r s : ℕ) : Prop :=
  (r < 5 ∧ r = s) ∨ (5 ≤ r ∧ 5 ≤ s ∧ r ≡ s [MOD 30])

theorem survives {r s : ℕ} (h : Represents r s) (i : ℕ) {rs : List ℕ}
    (hr : r ∈ rs) : r ∈ step rs i (decide (Nat.Prime (s + i + 1))) := by
  refine List.mem_filter.mpr ⟨hr, ?_⟩
  rcases h with ⟨h, rfl⟩ | ⟨hr5, hs5, hm⟩
  · simp [h]
  · rw [if_neg (by omega : ¬r < 5)]
    by_cases hp : Nat.Prime (s + i + 1)
    · have hc := hp.coprime_factorial_of_lt (by omega : 5 < s + i + 1)
      have hg := (hc.of_dvd_right (by decide : 30 ∣ Nat.factorial 5)).gcd_eq_one
      simp [hp, ((hm.add_right i).add_right 1).gcd_eq, hg]
    · simp [hp]

theorem covered (n i : ℕ) {r s : ℕ} (h : Represents r s) {rs : List ℕ}
    (hr : r ∈ rs) : block n (s + i) ∈ words n i rs := by
  induction n generalizing i rs with
  | zero => cases rs <;> simp_all [block, words]
  | succ n ih =>
    rw [block, cons_mem, Nat.add_assoc s i 1]
    exact ih (i + 1) (survives h i hr)

theorem all_covered (n s : ℕ) : block n s ∈ words n 0 (List.range 35) := by
  by_cases hs : s < 5
  · exact covered n 0 (r := s) (s := s) (Or.inl ⟨hs, rfl⟩)
      (List.mem_range.mpr (by omega))
  · have hm := (Nat.mod_modEq (s - 5) 30).add_right 5
    rw [Nat.sub_add_cancel (by omega : 5 ≤ s)] at hm
    exact covered n 0 (r := (s - 5) % 30 + 5) (s := s)
      (Or.inr ⟨by omega, by omega, hm⟩) (List.mem_range.mpr (by omega))

/- 每个较短候选都能延长。只需为最长一层逐一核实出现位置。 -/
theorem extend_word {n m i : ℕ} {rs : List ℕ} {w : List Bool}
    (h : w ∈ words n i rs) (hn : n ≤ m) :
    ∃ v ∈ words m i rs, v.take n = w := by
  induction n generalizing m i rs w with
  | zero =>
    cases rs with
    | nil => simp [words_empty] at h
    | cons r rs =>
      simp [words] at h
      have hr : Represents r r := by
        rcases lt_or_ge r 5 with hl | hl
        · exact Or.inl ⟨hl, rfl⟩
        · exact Or.inr ⟨hl, hl, Nat.ModEq.rfl⟩
      exact ⟨_, covered m i hr List.mem_cons_self, by simp [h]⟩
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      cases w with
      | nil => cases rs <;> simp [words] at h
      | cons b w =>
        obtain ⟨v, hv, he⟩ := ih (cons_mem.mp h) (Nat.le_of_succ_le_succ hn)
        exact ⟨b :: v, cons_mem.mpr hv, by simp [he]⟩

theorem take_block (s n m : ℕ) (h : n ≤ m) : (block m s).take n = block n s := by
  induction n generalizing s m with
  | zero => simp [block]
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m => simp [block, ih (s + 1) m (by omega)]


/- 29402 < 172²，故大于 172 的见证位置只需检查与 172! 互素。 -/
theorem quick_correct (m : ℕ) (hm : m ≤ 29402) :
    quick m = decide (Nat.Prime m) := by
  unfold quick
  split
  · rfl
  · rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← Nat.coprime_iff_gcd_eq_one]
    constructor
    · intro hc
      have hf := (Nat.coprime_factorial_iff (by omega : m ≠ 1)).mp hc
      by_contra h
      have hsq : 172 ^ 2 ≤ m :=
        (Nat.pow_le_pow_left (Nat.le_of_lt hf) 2).trans (Nat.minFac_sq_le_self (by omega) h)
      omega
    · intro hp
      exact hp.coprime_factorial_of_lt (by omega)

theorem sample_correct (n s : ℕ) (hs : s + n ≤ 29402) :
    sample n s = block n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [sample, block, quick_correct (s + 1) (by omega), ih (s + 1) (by omega)]

set_option maxRecDepth 8192 in
theorem bounded : (starts.all fun s => decide (s + 22 ≤ 29402)) = true := by
  decide +kernel

theorem realized {w : List Bool} (hw : w ∈ words 22 0 (List.range 35)) :
    ∃ s, block 22 s = w := by
  rw [eq_of_beq certificate] at hw
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hw
  have hb : s + 22 ≤ 29402 := of_decide_eq_true (List.all_eq_true.mp bounded s hs)
  exact ⟨s, (sample_correct 22 s hb).symm⟩

/- 上界对所有正整数起点成立。下界取长度 22 的见证块的前 n 位。 -/
theorem exact_count (n : ℕ) (hn : n ≤ 22) :
    complexity n = count n 0 (List.range 35) := by
  have h : Set.range (block n) = ((words n 0 (List.range 35)).toFinset : Set (List Bool)) := by
    ext w
    rw [Finset.mem_coe, List.mem_toFinset]
    constructor
    · rintro ⟨s, rfl⟩
      exact all_covered n s
    · intro hw
      obtain ⟨v, hv, he⟩ := extend_word hw hn
      obtain ⟨s, rfl⟩ := realized hv
      exact ⟨s, (take_block s n 22 hn).symm.trans he⟩
  rw [complexity, h, Set.ncard_coe_finset,
    List.toFinset_card_of_nodup (words_nodup _ _ _), words_length]

end PrimeBlocks

theorem OMA.solution : type_of% @OMA.S_oeis_a280417_c2.main := by
  refine Eq.trans (List.map_congr_left ?_) PrimeBlocks.totals
  intro n hn
  exact PrimeBlocks.exact_count n (Nat.le_of_lt_succ (List.mem_range.mp hn))

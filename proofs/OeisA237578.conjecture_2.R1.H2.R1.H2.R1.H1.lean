import OMAReductions.R_OeisA237578_conjecture_2_R1_H2_R1_H2_R1

-- Source: https://oeis.org/A237578, Zhi-Wei Sun, second conjecture.
-- Credit: @ihateSAS (R1), @walterreade (splits at 300 and 600).
-- Adapted from @emirhanbakir's sorted-query checker and two-witness lemma
-- for the preceding interval, https://github.com/lefttosolve2/open-math-agents/pull/367244.
-- Chain twelve bounded scans at shared checkpoints. All query and witness
-- data are generated independently for the new interval.
namespace PrimeCounts301

private def noDivFrom (m d : ℕ) : ℕ → Bool
  | 0 => true
  | fuel + 1 =>
    if d * d > m then true
    else (m % d != 0) && noDivFrom m (d + 1) fuel

private def isPrimeLt24000 (m : ℕ) : Bool :=
  decide (2 ≤ m) && noDivFrom m 2 154

private lemma noDivFrom_iff (m d fuel : ℕ) (hfuel : ∀ k, k * k ≤ m → k < d + fuel) :
    noDivFrom m d fuel = true ↔ ∀ k, d ≤ k → k * k ≤ m → m % k ≠ 0 := by
  induction fuel generalizing d with
  | zero =>
    simp only [noDivFrom, true_iff]
    intro k hdk hsq
    have := hfuel k hsq
    omega
  | succ fuel ih =>
    simp only [noDivFrom]
    split_ifs with hgt
    · simp only [true_iff]
      intro k hdk hsq
      have : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
      omega
    · have hfuel' : ∀ k, k * k ≤ m → k < d + 1 + fuel := fun k hsq => by
        have := hfuel k hsq
        omega
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, ih (d + 1) hfuel']
      constructor
      · rintro ⟨hd, hrest⟩ k hdk hsq
        rcases eq_or_lt_of_le hdk with rfl | hlt
        · exact hd
        · exact hrest k (by omega) hsq
      · intro h
        exact ⟨h d le_rfl (by omega), fun k hdk hsq => h k (by omega) hsq⟩

private lemma isPrimeLt24000_iff {m : ℕ} (hm : m < 24000) :
    isPrimeLt24000 m = true ↔ m.Prime := by
  have hfuel : ∀ k, k * k ≤ m → k < 2 + 154 := fun k hsq => by
    by_contra h
    have hk : 156 ≤ k := by omega
    have : 156 * 156 ≤ k * k := Nat.mul_le_mul hk hk
    omega
  simp only [isPrimeLt24000, Bool.and_eq_true, decide_eq_true_eq, noDivFrom_iff m 2 154 hfuel]
  constructor
  · rintro ⟨hm2, hnd⟩
    by_contra hnp
    have hmf_ge : 2 ≤ m.minFac := (Nat.minFac_prime (by omega)).two_le
    have hmf_sq : m.minFac * m.minFac ≤ m := by
      have := Nat.minFac_sq_le_self (by omega) hnp
      simpa [sq] using this
    exact hnd m.minFac hmf_ge hmf_sq (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd m))
  · intro hp
    refine ⟨hp.two_le, fun k hk2 hsq hmod => ?_⟩
    have hdvd : k ∣ m := Nat.dvd_of_mod_eq_zero hmod
    have hlt : k < m := by
      have : k * 2 ≤ k * k := Nat.mul_le_mul_left k hk2
      omega
    rcases hp.eq_one_or_self_of_dvd k hdvd with h1 | hself <;> omega

private lemma primeCounting_succ (m : ℕ) :
    Nat.primeCounting (m + 1) =
      Nat.primeCounting m + if (m + 1).Prime then 1 else 0 := by
  simp only [Nat.primeCounting, Nat.primeCounting', Nat.count_succ]

private def checkQueries : ℕ → ℕ → ℕ → List (ℕ × ℕ) → Bool
  | _, _, _, [] => true
  | 0, _, _, _ :: _ => false
  | fuel + 1, m, cnt, (q, p) :: qs =>
    if m < q then
      decide (m + 1 < 24000) &&
      checkQueries fuel (m + 1) (cnt + if isPrimeLt24000 (m + 1) then 1 else 0) ((q, p) :: qs)
    else if m == q then
      (cnt == p) && checkQueries fuel m cnt qs
    else
      false

private lemma checkQueries_sound (fuel m cnt : ℕ) (qs : List (ℕ × ℕ))
    (hcnt : cnt = Nat.primeCounting m)
    (hchk : checkQueries fuel m cnt qs = true) :
    ∀ qp ∈ qs, qp.2 = Nat.primeCounting qp.1 := by
  induction fuel generalizing m cnt qs with
  | zero =>
    cases qs with
    | nil => simp
    | cons _ _ => simp [checkQueries] at hchk
  | succ fuel ih =>
    cases qs with
    | nil => simp
    | cons qp qs =>
      rcases qp with ⟨q, p⟩
      simp only [checkQueries] at hchk
      by_cases hlt : m < q
      · rw [if_pos hlt] at hchk
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
        rcases hchk with ⟨hm1, hrec⟩
        have hcnt' : cnt + (if isPrimeLt24000 (m + 1) then 1 else 0) =
            Nat.primeCounting (m + 1) := by
          rw [hcnt, primeCounting_succ]
          congr 1
          by_cases hp : (m + 1).Prime
          · simp [hp, (isPrimeLt24000_iff hm1).mpr hp]
          · have hf : isPrimeLt24000 (m + 1) = false := by
              cases h : isPrimeLt24000 (m + 1) with
              | false => rfl
              | true => exact absurd ((isPrimeLt24000_iff hm1).mp h) hp
            simp [hp, hf]
        exact ih (m + 1) _ ((q, p) :: qs) hcnt' hrec
      · rw [if_neg hlt] at hchk
        by_cases heq : m = q
        · have hbeq : (m == q) = true := beq_iff_eq.mpr heq
          rw [if_pos hbeq] at hchk
          simp only [Bool.and_eq_true, beq_iff_eq] at hchk
          rcases hchk with ⟨hcp, hrec⟩
          intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx'
          · simp [← hcp, hcnt, heq]
          · exact ih m cnt qs hcnt hrec x hx'
        · have hbeq : (m == q) = false := beq_false_of_ne heq
          rw [if_neg (by simp [hbeq])] at hchk
          simp at hchk

private def q0 : List (ℕ × ℕ) :=
  [(331,67), (332,67), (333,67), (334,67), (335,67), (336,67), (353,71), (354,71),
   (355,71), (356,71), (357,71), (358,71), (367,73), (368,73), (369,73), (370,73),
   (371,73), (372,73), (401,79), (402,79), (403,79), (404,79), (405,79), (406,79),
   (407,79), (408,79), (431,83), (432,83), (461,89), (462,89), (509,97), (510,97),
   (511,97), (512,97), (513,97), (514,97), (515,97), (516,97), (517,97), (518,97),
   (519,97), (520,97), (547,101), (548,101), (549,101), (550,101), (551,101), (552,101),
   (553,101), (554,101), (555,101), (556,101), (563,103), (564,103), (565,103), (566,103),
   (567,103), (568,103), (587,107), (588,107), (589,107), (590,107), (591,107), (592,107),
   (599,109), (600,109), (618,113), (710,127), (712,127), (714,127), (716,127), (718,127),
   (740,131), (742,131), (774,137), (776,137), (778,137), (780,137), (782,137), (784,137),
   (786,137), (798,139), (800,139), (802,139), (804,139), (806,139), (808,139), (860,149),
   (862,149), (878,151), (880,151), (920,157), (921,157), (922,157), (924,157), (926,157),
   (927,157), (928,157), (968,163), (969,163), (970,163), (992,167), (993,167), (994,167),
   (996,167), (1032,173), (1064,179), (1066,179), (1068,179), (1088,181), (1089,181), (1090,181),
   (1154,191), (1155,191), (1156,191), (1158,191), (1160,191), (1161,191), (1162,191), (1172,193),
   (1173,193), (1174,193), (1176,193), (1178,193), (1179,193), (1180,193), (1204,197), (1208,197),
   (1212,197), (1218,199), (1220,199), (1221,199), (1299,211), (1300,211), (1410,223), (1412,223),
   (1413,223), (1416,223), (1419,223), (1422,223), (1434,227), (1436,227), (1437,227), (1448,229),
   (1449,229), (1472,233), (1473,233), (1476,233), (1479,233), (1500,239), (1503,239), (1504,239),
   (1505,239), (1506,239), (1508,239), (1509,239), (1510,239), (1524,241), (1525,241), (1527,241),
   (1528,241), (1530,241), (1599,251), (1600,251), (1623,257), (1625,257), (1626,257), (1670,263),
   (1671,263), (1672,263), (1674,263), (1675,263), (1676,263), (1677,263), (1680,263), (1683,263),
   (1684,263), (1685,263), (1686,263), (1688,263), (1689,263), (1690,263), (1692,263), (1725,269),
   (1728,269), (1730,269), (1731,269), (1732,269), (1743,271), (1744,271), (1745,271), (1746,271),
   (1788,277), (1824,281), (1825,281), (1828,281), (1830,281), (1848,283), (1852,283), (1856,283),
   (1860,283), (1914,293), (1915,293), (1916,293), (1920,293), (1924,293), (1925,293), (1926,293),
   (1928,293), (1930,293), (2000,303)]

set_option maxRecDepth 4096 in
private lemma sound0 : ∀ qp ∈ q0, qp.2 = Nat.primeCounting qp.1 := by
  apply checkQueries_sound 2300 0 0 q0
  · decide
  · decide +kernel

private def q1 : List (ℕ × ℕ) :=
  [(2028,307), (2064,311), (2065,311), (2068,311), (2082,313), (2100,317), (2104,317), (2105,317),
   (2106,317), (2108,317), (2110,317), (2224,331), (2225,331), (2226,331), (2228,331), (2230,331),
   (2232,331), (2233,331), (2235,331), (2236,331), (2270,337), (2272,337), (2344,347), (2345,347),
   (2355,349), (2382,353), (2420,359), (2422,359), (2478,367), (2480,367), (2484,367), (2485,367),
   (2488,367), (2490,367), (2495,367), (2496,367), (2500,367), (2502,367), (2550,373), (2610,379),
   (2611,379), (2615,379), (2616,379), (2650,383), (2652,383), (2653,383), (2655,383), (2685,389),
   (2720,397), (2723,397), (2724,397), (2725,397), (2727,397), (2728,397), (2750,401), (2805,409),
   (2808,409), (2810,409), (2814,409), (2816,409), (2817,409), (2898,419), (2900,419), (2910,421),
   (2912,421), (2915,421), (2916,421), (3003,431), (3006,431), (3008,431), (3010,431), (3069,439),
   (3070,439), (3072,439), (3073,439), (3078,439), (3110,443), (3114,443), (3115,443), (3170,449),
   (3171,449), (3174,449), (3176,449), (3180,449), (3230,457), (3234,457), (3240,457), (3246,457),
   (3249,457), (3260,461), (3262,461), (3264,461), (3267,461), (3269,461), (3270,461), (3300,463),
   (3320,467), (3408,479), (3409,479), (3411,479), (3470,487), (3472,487), (3474,487), (3476,487),
   (3480,487), (3487,487), (3490,487), (3520,491), (3521,491), (3564,499), (3568,499), (3570,499),
   (3594,503), (3598,503), (3600,503), (3605,503), (3640,509), (3736,521), (3738,521), (3762,523),
   (3766,523), (3912,541), (3944,547), (4000,550)]

set_option maxRecDepth 4096 in
private lemma sound1 : ∀ qp ∈ q1, qp.2 = Nat.primeCounting qp.1 := by
  apply checkQueries_sound 2300 2000 303 q1
  · exact sound0 (2000, 303) (by decide +kernel)
  · decide +kernel

private def q2 : List (ℕ × ℕ) :=
  [(4032,557), (4037,557), (4040,557), (4041,557), (4044,557), (4046,557), (4048,557), (4137,569),
   (4275,587), (4277,587), (4280,587), (4340,593), (4344,593), (4345,593), (4401,599), (4407,599),
   (4408,599), (4476,607), (4480,607), (4518,613), (4550,617), (4552,617), (4554,617), (4560,617),
   (4568,619), (4570,619), (4572,619), (4576,619), (4580,619), (4664,631), (4672,631), (4760,641),
   (4761,641), (4768,641), (4770,641), (4776,641), (4779,641), (4780,641), (4788,643), (4802,647),
   (4807,647), (4810,647), (4878,653), (4880,653), (4884,653), (4887,653), (4935,659), (4944,661),
   (4950,661), (5060,677), (5070,677), (5076,677), (5110,683), (5112,683), (5192,691), (5292,701),
   (5382,709), (5625,739), (5634,739), (5652,743), (5710,751), (5750,757), (5753,757), (5754,757),
   (5759,757), (5760,757), (5763,757), (5764,757), (5768,757), (5772,757), (5775,757), (5776,757),
   (5778,757), (5856,769), (5876,773), (6000,783)]

set_option maxRecDepth 4096 in
private lemma sound2 : ∀ qp ∈ q2, qp.2 = Nat.primeCounting qp.1 := by
  apply checkQueries_sound 2300 4000 550 q2
  · exact sound1 (4000, 550) (by decide +kernel)
  · decide +kernel

private def q3 : List (ℕ × ℕ) :=
  [(6039,787), (6118,797), (6120,797), (6232,811), (6237,811), (6312,821), (6314,821), (6324,823),
   (6327,823), (6328,823), (6358,827), (6664,859), (6672,859), (6698,863), (6848,881), (6864,883),
   (6900,887), (7110,911), (7111,911), (7116,911), (7202,919), (7203,919), (7290,929), (7294,929),
   (7358,937), (7362,937), (7365,937), (7425,941), (7485,947), (7486,947), (7524,953), (7650,971),
   (7656,971), (7660,971), (7667,971), (7701,977), (7850,991), (7884,997), (7900,997), (8000,1007)]

set_option maxRecDepth 4096 in
private lemma sound3 : ∀ qp ∈ q3, qp.2 = Nat.primeCounting qp.1 := by
  apply checkQueries_sound 2300 6000 783 q3
  · exact sound2 (6000, 783) (by decide +kernel)
  · decide +kernel

private def q4 : List (ℕ × ℕ) :=
  [(8064,1013), (8109,1019), (8228,1031), (8288,1039), (8379,1049), (8380,1049), (8384,1049), (8398,1051),
   (8404,1051), (8417,1051), (8514,1061), (8528,1063), (8531,1063), (8535,1063), (8536,1063), (8585,1069),
   (8589,1069), (8592,1069), (8595,1069), (8721,1087), (8766,1093), (8768,1093), (8775,1093), (8854,1103),
   (8856,1103), (8857,1103), (9042,1123), (9300,1151), (9310,1151), (9741,1201), (9870,1217), (9928,1223),
   (9975,1229), (9990,1229), (10000,1229)]

set_option maxRecDepth 4096 in
private lemma sound4 : ∀ qp ∈ q4, qp.2 = Nat.primeCounting qp.1 := by
  apply checkQueries_sound 2300 8000 1007 q4
  · exact sound3 (8000, 1007) (by decide +kernel)
  · decide +kernel

private def q5 : List (ℕ × ℕ) :=
  [(10032,1231), (10080,1237), (10081,1237), (10170,1249), (10176,1249), (10440,1277), (10488,1283), (10920,1327),
   (10933,1327), (11450,1381), (11466,1381), (11655,1399), (11760,1409), (11770,1409), (11880,1423), (11956,1433),
   (12000,1438)]

set_option maxRecDepth 4096 in
private lemma sound5 : ∀ qp ∈ q5, qp.2 = Nat.primeCounting qp.1 := by
  apply checkQueries_sound 2300 10000 1229 q5
  · exact sound4 (10000, 1229) (by decide +kernel)
  · decide +kernel

private def q6 : List (ℕ × ℕ) :=
  [(12844,1531), (12852,1531), (13104,1559), (13300,1579), (13475,1597), (13664,1613), (14000,1652)]

set_option maxRecDepth 4096 in
private lemma sound6 : ∀ qp ∈ q6, qp.2 = Nat.primeCounting qp.1 := by
  apply checkQueries_sound 2300 12000 1438 q6
  · exact sound5 (12000, 1438) (by decide +kernel)
  · decide +kernel

private def q7 : List (ℕ × ℕ) :=
  [(14726,1723), (14924,1747), (14925,1747), (15064,1759), (15424,1801), (15990,1861), (16000,1862)]

set_option maxRecDepth 4096 in
private lemma sound7 : ∀ qp ∈ q7, qp.2 = Nat.primeCounting qp.1 := by
  apply checkQueries_sound 2300 14000 1652 q7
  · exact sound6 (14000, 1652) (by decide +kernel)
  · decide +kernel

private def q8 : List (ℕ × ℕ) :=
  [(16080,1871), (16146,1879), (17550,2017), (17630,2027), (18000,2064)]

set_option maxRecDepth 4096 in
private lemma sound8 : ∀ qp ∈ q8, qp.2 = Nat.primeCounting qp.1 := by
  apply checkQueries_sound 2300 16000 1862 q8
  · exact sound7 (16000, 1862) (by decide +kernel)
  · decide +kernel

private def q9 : List (ℕ × ℕ) :=
  [(18760,2141), (20000,2262)]

set_option maxRecDepth 4096 in
private lemma sound9 : ∀ qp ∈ q9, qp.2 = Nat.primeCounting qp.1 := by
  apply checkQueries_sound 2300 18000 2064 q9
  · exact sound8 (18000, 2064) (by decide +kernel)
  · decide +kernel

private def q10 : List (ℕ × ℕ) :=
  [(21090,2371), (22000,2464)]

set_option maxRecDepth 4096 in
private lemma sound10 : ∀ qp ∈ q10, qp.2 = Nat.primeCounting qp.1 := by
  apply checkQueries_sound 2300 20000 2262 q10
  · exact sound9 (20000, 2262) (by decide +kernel)
  · decide +kernel

private def q11 : List (ℕ × ℕ) :=
  [(23214,2591), (23226,2591)]

set_option maxRecDepth 4096 in
private lemma sound11 : ∀ qp ∈ q11, qp.2 = Nat.primeCounting qp.1 := by
  exact checkQueries_sound 2300 22000 2464 q11 (by
    have hq : (22000, 2464) ∈ q10 := by decide +kernel
    exact sound10 _ hq) (by decide +kernel)

private def queries := q0 ++ q1 ++ q2 ++ q3 ++ q4 ++ q5 ++ q6 ++ q7 ++ q8 ++ q9 ++ q10 ++ q11

private lemma queries_sound : ∀ qp ∈ queries, qp.2 = Nat.primeCounting qp.1 := by
  intro qp h
  simp only [queries, List.mem_append] at h
  rcases h with ((((((((((h0 | h1) | h2) | h3) | h4) | h5) | h6) | h7) | h8) | h9) | h10) | h11
  · exact sound0 qp h0
  · exact sound1 qp h1
  · exact sound2 qp h2
  · exact sound3 qp h3
  · exact sound4 qp h4
  · exact sound5 qp h5
  · exact sound6 qp h6
  · exact sound7 qp h7
  · exact sound8 qp h8
  · exact sound9 qp h9
  · exact sound10 qp h10
  · exact sound11 qp h11

private def witnessTable : List (ℕ × ℕ × ℕ × ℕ) :=
  [(4,197,5,239), (4,197,5,239), (4,197,9,397), (6,281,15,617), (4,199,5,241),
   (5,241,20,797), (3,157,10,439), (3,157,6,283), (2,113,3,157), (6,283,8,367),
   (8,367,10,443), (8,367,9,409), (9,409,18,739), (18,743,25,991), (32,1237,37,1399),
   (11,487,25,997), (10,449,11,487), (7,331,10,449), (6,293,7,331), (5,251,6,293),
   (6,293,18,757), (9,419,19,797), (3,163,10,457), (9,421,10,457), (4,211,5,257),
   (10,461,12,541), (8,379,10,461), (19,811,26,1063), (13,587,15,659), (10,463,15,661),
   (1,67,3,167), (1,67,3,167), (1,67,19,823), (1,67,5,263), (1,67,5,263),
   (1,67,5,263), (5,263,12,557), (5,263,6,307), (13,599,17,757), (8,397,14,641),
   (8,397,9,439), (9,439,11,523), (14,647,21,919), (3,173,6,311), (5,269,20,887),
   (5,269,7,359), (6,313,10,487), (10,487,22,971), (5,271,10,487), (6,317,13,617),
   (6,317,8,409), (8,409,10,491), (1,71,4,223), (1,71,4,223), (1,71,2,127),
   (1,71,2,127), (1,71,2,127), (1,71,2,127), (2,127,4,227), (9,457,10,503),
   (9,457,16,757), (4,229,12,593), (3,181,9,461), (8,421,10,509), (5,281,14,683),
   (5,281,16,769), (1,73,11,557), (1,73,4,233), (1,73,4,233), (1,73,2,131),
   (1,73,2,131), (1,73,5,283), (7,379,12,607), (17,827,22,1031), (4,239,15,739),
   (4,239,8,431), (4,239,29,1327), (14,701,34,1531), (7,383,9,479), (12,617,35,1579),
   (4,241,12,619), (4,241,22,1051), (5,293,20,971), (5,293,8,439), (3,191,5,293),
   (3,191,5,293), (2,137,3,191), (2,137,22,1063), (2,137,7,397), (2,137,13,677),
   (2,137,3,193), (2,137,3,193), (2,137,3,193), (17,863,19,947), (11,593,18,911),
   (9,499,19,953), (6,353,8,449), (12,641,37,1723), (2,139,12,643), (2,139,4,251),
   (1,79,2,139), (1,79,2,139), (1,79,2,139), (1,79,2,139), (1,79,8,457),
   (1,79,3,199), (1,79,3,199), (1,79,8,461), (18,937,21,1069), (39,1861,43,2027),
   (14,757,22,1123), (12,661,14,757), (5,311,6,367), (6,367,7,419), (6,367,8,467),
   (6,367,7,421), (6,367,16,859), (4,263,9,523), (4,263,20,1049), (4,263,5,317),
   (4,263,5,317), (4,263,5,317), (4,263,12,677), (11,631,24,1249), (6,373,18,971),
   (8,479,12,683), (28,1433,32,1613), (10,587,16,881), (7,431,16,883), (2,149,7,431),
   (1,83,2,149), (1,83,4,269), (3,211,4,269), (8,487,10,593), (6,379,8,487),
   (4,271,6,379), (11,647,14,797), (18,997,53,2591), (2,151,7,439), (2,151,8,491),
   (12,701,19,1049), (6,383,19,1051), (13,757,19,1051), (11,653,13,757), (5,331,7,443),
   (5,331,8,499), (4,277,5,331), (9,557,10,607), (9,557,19,1063), (8,503,11,661),
   (14,821,17,971), (13,773,14,823), (7,449,17,977), (5,337,6,397), (8,509,10,617),
   (4,281,10,617), (4,281,10,619), (10,619,25,1381), (19,1087,28,1531), (2,157,11,677),
   (1,89,2,157), (1,89,2,157), (2,157,4,283), (2,157,4,283), (4,283,20,1151),
   (7,461,19,1103), (7,461,8,521), (6,409,28,1559), (5,347,6,409), (3,223,21,1217),
   (3,223,5,349), (3,223,11,691), (3,223,18,1061), (3,223,15,911), (9,587,21,1229),
   (10,641,14,859), (10,641,17,1019), (3,227,10,641), (3,227,4,293), (4,293,12,757),
   (4,293,10,647), (4,293,32,1801), (3,229,6,419), (2,163,5,359), (2,163,6,421),
   (6,421,15,929), (7,479,18,1093), (10,653,12,769), (8,541,9,599), (19,1151,24,1409),
   (3,233,15,937), (3,233,18,1103), (3,233,8,547), (17,1051,26,1531), (10,661,15,941),
   (2,167,5,367), (2,167,5,367), (2,167,5,367), (5,367,15,947), (3,239,5,367),
   (3,239,6,431), (3,239,9,613), (3,239,7,491), (8,557,16,1013), (8,557,17,1069),
   (8,557,9,617), (4,307,10,677), (3,241,9,619), (1,97,3,241), (1,97,3,241),
   (1,97,10,683), (1,97,6,439), (1,97,6,439), (1,97,7,503), (1,97,7,503),
   (1,97,2,173), (1,97,4,311), (1,97,16,1039), (1,97,6,443), (1,97,7,509),
   (14,929,17,1103), (5,379,20,1277), (5,379,11,757), (11,757,16,1049), (4,317,11,757),
   (4,317,12,821), (4,317,12,823), (13,883,19,1231), (6,449,9,641), (5,383,6,449),
   (5,383,9,641), (2,179,9,643), (2,179,3,251), (2,179,7,521), (8,587,22,1409),
   (30,1871,35,2141), (5,389,16,1069), (7,523,28,1759), (6,457,25,1597), (6,457,22,1423),
   (3,257,6,457), (3,257,9,653), (8,593,9,653), (2,181,5,397), (2,181,5,397),
   (20,1327,21,1381), (1,101,13,911), (1,101,16,1093), (1,101,11,787), (1,101,5,401),
   (1,101,8,599), (1,101,19,1283), (1,101,42,2591), (1,101,13,919), (1,101,18,1229),
   (1,101,4,331), (3,263,4,331), (3,263,4,331), (3,263,4,331), (3,263,8,607),
   (3,263,5,409), (3,263,5,409), (1,103,3,263), (1,103,3,263), (1,103,18,1249),
   (1,103,13,937), (1,103,11,811), (1,103,4,337), (8,617,15,1063), (8,617,37,2371),
   (8,619,10,751), (8,619,12,883), (15,1069,17,1201), (11,821,26,1747), (3,269,10,757),
   (3,269,7,557), (2,191,3,269), (2,191,7,557), (2,191,6,487), (2,191,5,419),
   (2,191,3,271), (3,271,5,421), (5,421,8,631), (8,631,17,1223), (15,1093,30,2017),
   (2,193,4,347), (1,107,2,193), (1,107,2,193), (1,107,2,193), (1,107,2,193),
   (1,107,7,569), (1,107,14,1039), (12,911,17,1237), (6,499,20,1423), (6,499,8,641),
   (3,277,8,641), (8,641,25,1747), (9,709,27,1879), (1,109,6,503), (1,109,6,503)]

private def checkWitnesses : Bool :=
  (List.range 300).all fun i =>
    let n := 301 + i
    let (k1, p1, k2, p2) := witnessTable.getD i (0, 0, 0, 0)
    decide (1 ≤ k1) && decide (k1 < k2) && decide (k2 < n) &&
    decide (p1 < 24000) && decide (p2 < 24000) &&
    isPrimeLt24000 p1 && isPrimeLt24000 p2 &&
    queries.contains (k1 * n, p1) && queries.contains (k2 * n, p2)

set_option maxRecDepth 4096 in
private lemma witnesses_ok : checkWitnesses = true := by
  decide +kernel

private lemma two_le_a_of_witnesses {n k1 k2 : ℕ}
    (hk1 : 1 ≤ k1) (hk12 : k1 < k2) (hk2 : k2 < n)
    (hp1 : (Nat.primeCounting (k1 * n)).Prime)
    (hp2 : (Nat.primeCounting (k2 * n)).Prime) :
    2 ≤ OeisA237578.a n := by
  unfold OeisA237578.a
  have hsub : ({k1, k2} : Finset ℕ) ⊆ Finset.Ico 1 n := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    simp only [Finset.mem_Ico]
    rcases hk with rfl | rfl <;> omega
  have hle := Finset.sum_le_sum_of_subset (f := fun k => if (Nat.primeCounting (k * n)).Prime then 1 else 0) hsub
  have hne : k1 ≠ k2 := by omega
  rw [Finset.sum_pair hne, if_pos hp1, if_pos hp2] at hle
  exact hle

end PrimeCounts301

open PrimeCounts301 in
theorem OMA.solution : OMA.R_OeisA237578_conjecture_2_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi ha
  exfalso
  let i := n - 301
  have hmem : i ∈ List.range 300 := List.mem_range.mpr (by dsimp [i]; omega)
  have hall := List.all_eq_true.mp witnesses_ok i hmem
  have he : 301 + i = n := by dsimp [i]; omega
  simp only [he] at hall
  rcases hget : witnessTable.getD i (0, 0, 0, 0) with ⟨k1, p1, k2, p2⟩
  rw [hget] at hall
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_eq_mem, decide_eq_true_eq] at hall
  rcases hall with ⟨⟨⟨⟨⟨⟨⟨⟨hk1, hk12⟩, hk2⟩, hp1_lt⟩, hp2_lt⟩, hp1_b⟩, hp2_b⟩, hq1⟩, hq2⟩
  have hp1_eq : p1 = Nat.primeCounting (k1 * n) := queries_sound (k1 * n, p1) hq1
  have hp2_eq : p2 = Nat.primeCounting (k2 * n) := queries_sound (k2 * n, p2) hq2
  have hp1 : (Nat.primeCounting (k1 * n)).Prime := hp1_eq ▸ (isPrimeLt24000_iff hp1_lt).mp hp1_b
  have hp2 : (Nat.primeCounting (k2 * n)).Prime := hp2_eq ▸ (isPrimeLt24000_iff hp2_lt).mp hp2_b
  have h2 := two_le_a_of_witnesses hk1 hk12 hk2 hp1 hp2
  omega


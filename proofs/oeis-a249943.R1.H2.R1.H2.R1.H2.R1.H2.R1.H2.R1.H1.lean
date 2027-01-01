import OMAReductions.R_oeis_a249943_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @sashaMSU (extension to 2552 and independent prefix computation)
-- Replay checker adapted from the preceding interval.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/38a537ddccf96c1bb3d4b0752ce2cd28913ab381/proofs/oeis-a249943.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.lean
-- Credit: @charlesbreeze
-- Credit: GPT-6 (previous interval proof and verification)
-- Credit: @walterreade (interval split)
-- Credit: Sudharsan Rajendiran (statement of A249943)
-- Source: https://oeis.org/A249943
-- Source: https://oeis.org/A098550
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf483a8c38888a8f7b83790e86d1f8250849bc9a/statements/oeis-a249943.lean
-- Credit: @dysfunctionalsapien (first-appearance reduction)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf483a8c38888a8f7b83790e86d1f8250849bc9a/reductions/oeis-a249943.R2.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/276931
-- Credit: @Pampasgras (split at 300)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/412792
-- Credit: @charlesbreeze (Yellowstone replay and prefix), @max-otc (A253609 formalization)
-- Source: https://oeis.org/A253609
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/409486
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/412096
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/412129
-- Credit: Gemini Neon (earlier first-multiple checker and induction), GPT-6 (prior design and verification)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/413931
-- Credit: @ptc-prover-bot (R1 and list index bridge following @xor2k)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/97465
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/43400cf6384258b151cf7366d9c9b1bd7d384c81/proofs/oeis-a249943.R1.H1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/81857
-- Credit: @chrisneeley with QED (Grok Bot), odd composite checker through 319
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/385812
-- Source: https://lefttosolve.com/r/176685
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/43400cf6384258b151cf7366d9c9b1bd7d384c81/reductions/oeis-a249943.R1.H2.R1.H2.R1.H2.R1.H2.R1.lean

/-!
Reconstruct 2171 terms by checking the least eligible choice at each step.
The final mask contains every odd composite in [1277, 2552].
This one deadline implies the requested pointwise upper bounds.
-/

open OMA.S_oeis_a249943

-- A geometric progression whose set bits are 0, p, ..., (n-1)p.
private def periodic (p n : ℕ) : ℕ := (2^(p*n)-1)/(2^p-1)

private def marked (u x : ℕ) : ℕ :=
  u.primeFactorsList.foldr (fun p b => periodic p (x / p + 1) ||| b) 0

-- The bits of s encode terms strictly older than u (in the newest-first list v :: u :: l).
-- A smaller positive choice for x must either be used already or share a factor with v.
private def valid (u v s x : ℕ) : Bool :=
  let used := s ||| 2^u ||| 2^v
  let bad := used ||| marked v x
  let h := u.gcd x
  0 < u && 0 < v && 0 < x && !(used.testBit x) && 1 < h && v.gcd x == 1 &&
    ((marked u x &&& (2^x - 1)) ||| bad == bad)

private lemma period_eq {p : ℕ} (hp : 0 < p) (n : ℕ) :
    (2^p - 1) * periodic p n = 2^(p*n) - 1 := by
  have h : 1 < 2^p := Nat.one_lt_two_pow hp.ne'
  induction n with
  | zero => simp [periodic]
  | succ n ih =>
    have aux : 2^(p*(n+1)) - 1 = (2^p - 1) * (2^p * periodic p n + 1) := by
      rw [Nat.mul_succ, pow_add, mul_add, mul_one, mul_left_comm, ih]
      have h' : 0 < 2^(p*n) := Nat.two_pow_pos _
      have hx := Nat.sub_add_cancel (show 1 ≤ 2^(p*n) by omega)
      have hxx := congrArg (fun z : ℕ => 2^p * z) hx
      simp only [mul_add, mul_one] at hxx
      rw [mul_comm (2^(p*n))]
      omega
    unfold periodic at *
    rw [aux, Nat.mul_div_cancel_left _ (by omega)]

private lemma period_bit {p : ℕ} (hp : 0 < p) (n i : ℕ) (hi : i < p*n) :
    (periodic p n).testBit i = true ↔ p ∣ i := by
  induction n generalizing i with
  | zero => simp at hi
  | succ n ih =>
    have h : 1 < 2^p := Nat.one_lt_two_pow hp.ne'
    have step : periodic p (n+1) = 2^p * periodic p n + 1 := by
      apply Nat.eq_of_mul_eq_mul_left (show 0 < 2^p-1 by omega)
      rw [period_eq hp, Nat.mul_succ, pow_add, mul_add, mul_one, mul_left_comm, period_eq hp]
      have h' : 0 < 2^(p*n) := Nat.two_pow_pos _
      have hx := Nat.sub_add_cancel (show 1 ≤ 2^(p*n) by omega)
      have hxx := congrArg (fun z : ℕ => 2^p * z) hx
      simp only [mul_add, mul_one] at hxx
      rw [mul_comm (2^(p*n))]
      omega
    rw [step, Nat.testBit_two_pow_mul_add _ h i]
    split
    next hl =>
      rw [Nat.testBit_one_eq_true_iff_self_eq_zero]
      exact ⟨fun e => e ▸ dvd_zero _, fun hd => by
        by_contra hn
        exact (Nat.not_le_of_gt hl) (Nat.le_of_dvd (by omega) hd)⟩
    next hn =>
      rw [Nat.mul_succ] at hi
      rw [ih (i-p) (by omega)]
      exact (Nat.dvd_sub_iff_left (show p ≤ i by omega) (dvd_refl p))

private lemma fold_bit (l : List ℕ) (pos : ∀ p ∈ l, 0 < p)
    (i x : ℕ) (hx : i < x) :
    (l.foldr (fun p b => periodic p (x/p+1) ||| b) 0).testBit i = true ↔
    ∃ p ∈ l, p ∣ i := by
  induction l with
  | nil => simp
  | cons p l ih =>
    have hp := pos p (by simp)
    simp only [List.foldr_cons, Nat.testBit_or, Bool.or_eq_true,
      period_bit hp _ _ (hx.trans (Nat.lt_mul_div_succ x hp)),
      ih (fun q h => pos q (by simp [h])), List.mem_cons]
    constructor
    · rintro (e|⟨q,h,d⟩)
      · exact ⟨p, Or.inl rfl, e⟩
      · exact ⟨q, Or.inr h, d⟩
    · rintro ⟨q,rfl|h,d⟩
      · exact Or.inl d
      · exact Or.inr ⟨q,h,d⟩

private lemma marked_bit {u i x : ℕ} (hu : 0 < u) (hi : i < x) :
    (marked u x).testBit i = true ↔ 1 < u.gcd i := by
  unfold marked
  rw [fold_bit _ (fun _ h => Nat.pos_of_mem_primeFactorsList h) _ _ hi]
  constructor
  · rintro ⟨q,h,d⟩
    have ⟨hq,hd⟩ := (Nat.mem_primeFactorsList hu.ne').mp h
    exact hq.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left i hu) (Nat.dvd_gcd hd d))
  · intro h
    obtain ⟨q,hq,d⟩ := Nat.exists_prime_and_dvd (show u.gcd i ≠ 1 by omega)
    exact ⟨q,(Nat.mem_primeFactorsList hu.ne').mpr ⟨hq, dvd_trans d (Nat.gcd_dvd_left u i)⟩,
      dvd_trans d (Nat.gcd_dvd_right u i)⟩

private lemma bit_cons (s u : ℕ) (l : List ℕ)
    (correct : ∀ z, s.testBit z = true ↔ z ∈ l) :
    ∀ z, (s ||| 2^u).testBit z = true ↔ z ∈ u :: l := by
  intro z
  rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq,
      correct, List.mem_cons, eq_comm (a := u), or_comm]

private lemma step_min {u v s x : ℕ} {l : List ℕ}
    (correct : ∀ z, s.testBit z = true ↔ z ∈ l)
    (h : valid u v s x = true) : OMA.S_oeis_a249943.next (v :: u :: l) = x := by
  simp only [valid, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨hu, hv⟩, hxpos⟩, fresh⟩, hx⟩, hc⟩, mask⟩
  have good := bit_cons _ v _ (bit_cons _ u _ correct)
  let A := {m : ℕ | 0 < m ∧ m ∉ v :: u :: l ∧ Nat.gcd m v = 1 ∧ 1 < Nat.gcd m u}
  have here : x ∈ A := by
    refine ⟨hxpos, fun hx' => ?_, (Nat.gcd_comm v x) ▸ hc, (Nat.gcd_comm u x) ▸ hx⟩
    have := (good x).mpr hx'
    simp [fresh] at this
  have least : sInf A = x := by
    apply le_antisymm (Nat.sInf_le here)
    by_contra! hlt
    obtain ⟨_, unused, copr, divs⟩ := Nat.sInf_mem (show A.Nonempty from ⟨x, here⟩)
    rw [Nat.gcd_comm] at divs copr
    have bit := congrArg (fun z : ℕ => z.testBit (sInf A)) mask
    have one := (marked_bit hu hlt).mpr divs
    have no : ¬(marked v x).testBit (sInf A) = true :=
      fun e => Nat.ne_of_gt ((marked_bit hv hlt).mp e) copr
    have no' : ¬(s ||| 2^u ||| 2^v).testBit (sInf A) = true := fun e => unused ((good _).mp e)
    have bad : (s ||| 2^u ||| 2^v ||| marked v x).testBit (sInf A) = false := by
      rw [Nat.testBit_or, Bool.or_eq_false_iff]
      exact ⟨Bool.eq_false_iff.mpr no', Bool.eq_false_iff.mpr no⟩
    rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_two_pow_sub_one, one, bad,
        decide_eq_true hlt] at bit
    contradiction
  unfold OMA.S_oeis_a249943.next
  simpa [A] using least


-- Pass from the newest-first lists to the official one-based indexing.
private theorem terms_length (j : ℕ) : (terms j).length = j + 3 := by
  induction j with
  | zero => rfl
  | succ j ih => simp [terms, ih]

private theorem terms_rev_succ (j : ℕ) : (terms (j + 1)).reverse = (terms j).reverse ++ [next (terms j)] := by
  simp [terms]

private theorem terms_rev_getD (j k i : ℕ) (hi : i < j + 3) :
    (terms (j + k)).reverse.getD i 0 = (terms j).reverse.getD i 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc, terms_rev_succ, List.getD_append _ _ _ _ (by
      rw [List.length_reverse, terms_length]; omega), ih]

private theorem y_eq (j i : ℕ) (hi1 : 1 ≤ i) (hi : i ≤ j + 3) : y i = (terms j).reverse.getD (i - 1) 0 := by
  rw [y, if_neg (by omega)]
  rcases Nat.le_total i j with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    exact (terms_rev_getD i k (i - 1) (by omega)).symm
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    exact terms_rev_getD j k (j + k - 1) (by omega)

private theorem y_next (j : ℕ) : y (j + 4) = next (terms j) := by
  rw [y_eq (j + 1) (j + 4) (by omega) (by omega), terms_rev_succ,
    show j + 4 - 1 = (terms j).reverse.length by rw [List.length_reverse, terms_length]; omega]
  simp

private lemma occurred {m j : ℕ} (hm : 3 < m) (h : m ∈ terms j) :
    ∃ i, 1 ≤ i ∧ i ≤ j + 3 ∧ y i = m := by
  induction j with
  | zero =>
    simp only [terms, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> omega
  | succ j ih =>
    rw [terms, List.mem_cons] at h
    rcases h with h|h
    · exact ⟨j + 4, by omega, by omega, (y_next j).trans h.symm⟩
    · obtain ⟨i, hi, hu, ey⟩ := ih h
      exact ⟨i, hi, by omega, ey⟩

private def smallPrime (p : ℕ) : Bool :=
  2 ≤ p && p < 51^2 && (List.range 51).all fun d => d < 2 || d == p || p % d != 0

private lemma smallPrime_sound {p : ℕ} (h : smallPrime p = true) : p.Prime := by
  simp only [smallPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  by_contra hp
  have hlt : p.minFac < 51 := by
    by_contra! hm
    exact h.1.2.not_ge ((Nat.pow_le_pow_left hm 2).trans
      (Nat.minFac_sq_le_self (by omega) hp))
  have h2 := (Nat.minFac_prime (show p ≠ 1 by omega)).two_le
  have hw := h.2 _ (List.mem_range.mpr hlt)
  have hn : p.minFac ≠ p := by
    intro e
    have hpr := Nat.minFac_prime (show p ≠ 1 by omega)
    rw [e] at hpr
    exact hp hpr
  simp [Nat.not_lt.mpr h2, hn, Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd p)] at hw


private def replay : List ℕ → ℕ → ℕ → ℕ → Bool
  | [], u, v, s =>
    let used := s ||| 2^u ||| 2^v
    (List.range 1276).all fun t =>
      let m := t + 1277
      m % 2 == 0 || used.testBit m || smallPrime m
  | x :: xs, u, v, s => valid u v s x && replay xs v x (s ||| 2^u)

private theorem replay_sound {xs : List ℕ} {j u v s : ℕ} {l : List ℕ}
    (ht : terms j = v :: u :: l) (correct : ∀ z, s.testBit z = true ↔ z ∈ l)
    (ok : replay xs u v s = true) {m : ℕ} (lo : 1276 < m) (hi : m ≤ 2552)
    (odd : Odd m) (composite : ¬ m.Prime) :
    ∃ i, 1 ≤ i ∧ i ≤ j + xs.length + 3 ∧ y i = m := by
  induction xs generalizing j u v s l with
  | nil =>
    simp only [replay, List.all_eq_true] at ok
    have h := ok (m - 1277) (List.mem_range.mpr (by omega))
    rw [Nat.sub_add_cancel (by omega : 1277 ≤ m)] at h
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with (e|mem)|prime
    · obtain ⟨r,hr⟩ := odd
      omega
    · have hbit := (bit_cons _ v _ (bit_cons _ u _ correct) m).mp mem
      rw [← ht] at hbit
      exact occurred (by omega) hbit
    · exact (composite (smallPrime_sound prime)).elim
  | cons x xs ih =>
    rw [replay, Bool.and_eq_true] at ok
    have ht' : terms (j+1) = x :: v :: u :: l := by
      rw [terms, ht, step_min correct ok.1]
    obtain ⟨i,hi',hb,he⟩ := ih ht' (bit_cons s u l correct) ok.2
    exact ⟨i,hi',by rw [List.length_cons]; omega,he⟩

private def part0 : List ℕ := [
    4,9,8,15,14,5,6,25,12,35,16,7,10,21,20,27,22,39,11,13,33,26,
    45,28,51,32,17,18,85,24,55,34,65,36,91,30,49,38,63,19,42,95,44,57,
    40,69,50,23,48,115,52,75,46,81,56,87,62,29,31,58,93,64,99,68,77,54,
    119,60,133,66,161,72,175,74,105,37,70,111,76,117,80,123,86,41,43,82,129,88,
    135,92,125,78,145,84,155,94,165,47,90,329,96,203,100,147,104,141,98,153,106,171,
    53,102,265,108,185,112,195,116,143,114,121,118,187,59,110,177,122,159,61,120,427,124,
    183,128,189,130,201,136,67,126,335,132,205,134,215,138,235,142,225,71,140,213,146,207,
    73,144,365,148,219,152,231,158,209,79,154,237,160,243,164,249,170,83,150,581,156,217,
    162,245,166,255,172,221,168,169,174,247,176,273,178,259,89,182,267,184,261,188,279,190,
    291,196,97,180,679,186,287,192,301,194,315,202,275,101,198,505,204,295,206,285,103,200,
    309,208,297,212,253,210,299,214,325,107,220,321,218,303,109,216,545,222,305,224,345,226,
    327,113,228,565,232,339,230,333,236,351,238,363,244,319,234,341,240,403,242,377,246,455,
    248,343,250,357,254,289,127]

private def part1 : List ℕ := [
    272,381,256,369,260,387,262,375,131,252,655,258,355,264,395,266,405,268,385,274,371,137,
    280,411,278,393,139,270,973,276,413,282,469,284,399,286,323,288,361,290,437,292,391,294,
    425,296,415,298,435,149,300,1043,302,441,151,306,755,304,445,308,465,314,417,157,312,785,
    316,471,310,423,320,429,322,407,318,451,324,473,326,495,163,330,1141,328,483,332,447,334,
    453,167,336,835,338,475,344,485,342,515,346,525,173,340,519,350,459,352,477,356,489,358,
    501,179,348,895,354,535,362,555,181,360,1267,366,497,368,511,370,539,372,517,364,561,376,
    493,378,527,380,629,382,481,191,390,1337,374,553,384,595,386,567,193,392,579,388,507,394,
    513,197,396,985,398,575,199,400,597,404,531,406,537,410,543,412,549,416,573,418,585,422,
    533,211,442,633,424,591,428,603,430,609,436,551,402,589,408,665,414,605,426,583,420,649,
    432,671,434,627,446,615,223,438,1115,444,625,448,635,452,645,454,559,227,468,1135,456,685,
    458,675,229,440,687,460,639,464,621,466,529,233,506,699,470,651,472,623,450,637,474,611,
    462,689,476,715,478,663,239,480,1673,482,693,241,484,723,488,657,490,669,494,681,496,705,
    502,695,251,500,753,508,711]

private def part2 : List ℕ := [
    512,717,514,729,257,486,1285,492,725,498,667,504,713,510,851,516,703,520,777,524,707,522,
    721,526,735,263,518,789,530,741,536,747,532,759,538,737,269,528,1345,534,745,542,765,271,
    540,1897,544,749,548,763,550,791,552,833,554,697,277,574,831,556,771,560,783,562,795,281,
    546,1405,558,805,564,775,566,815,283,570,1981,568,819,578,767,576,793,580,871,582,845,584,
    825,586,781,293,572,879,590,801,592,807,596,813,598,837,602,843,604,849,608,861,610,779,
    588,817,594,731,600,799,606,893,612,931,614,847,307,616,921,620,867,622,855,311,618,1555,
    624,865,626,875,313,630,3443,628,803,632,891,634,869,317,638,951,640,873,644,885,646,897,
    652,903,650,889,636,917,642,959,648,1001,654,913,656,935,658,901,660,1003,662,969,331,666,
    1655,664,905,668,915,674,909,337,672,1685,676,925,678,955,682,945,688,927,670,933,680,939,
    686,957,692,841,684,899,690,961,694,1023,347,696,1735,698,965,349,700,1047,704,963,706,975,
    353,702,1765,708,995,712,1005,716,981,710,987,718,993,359,714,1795,722,1015,724,1025,726,943,
    720,989,728,1035,734,999,367,732,1835,736,1045,738,979,730,1067,740,1089,742,1011,746,1017,373,
    744,1865,748,1055,752,1065,754]

private def part3 : List ℕ := [
    1029,758,1041,379,750,2653,760,1057,762,1085,764,1071,766,1037,383,782,1149,770,1053,772,923,756,
    949,768,1027,774,1079,776,1105,778,1075,389,780,2723,786,1099,788,1113,790,1007,784,1083,794,1059,
    397,792,1985,796,1095,802,1077,401,798,2005,804,1145,806,1125,808,1101,800,1107,812,1119,814,1131,
    818,1073,409,870,2863,810,1127,816,1081,820,1173,824,1137,826,1143,830,1161,832,1155,838,1111,419,
    836,1257,842,1167,421,822,2105,828,1165,834,1175,844,1185,848,1179,850,1191,854,1203,856,1197,860,
    1121,840,1159,846,1235,852,1157,862,1183,431,858,2155,864,1195,866,1205,433,880,1299,868,1215,872,
    1209,874,1147,876,1271,878,1189,439,902,1317,884,1221,886,1133,443,924,2215,882,1255,888,1225,892,
    1169,890,1211,894,1253,898,1239,449,896,1347,904,1227,908,1233,910,1251,914,1245,457,900,3199,906,
    1295,912,1265,916,1177,918,1199,920,1243,922,1287,461,930,3227,926,1281,463,936,2315,928,1275,932,
    1139,934,1207,467,952,1401,938,1263,940,1293,944,1269,946,1305,956,1247,942,1333,948,1457,950,1363,
    954,1421,958,1309,479,966,2395,962,1315,964,1325,968,1219,960,1357,970,1311,974,1273,487,988,1461,
    976,1323,982,1329,491,972,2455,978,1355,984,1375,986,1331,980,1353,992,1335,994,1341,998,1359,499,
    990,3493,996,1351,1000,1379,1002]

private def part4 : List ℕ := [
    1393,1004,1365,1006,1261,503,1014,2515,1008,1385,1012,1395,1016,1371,1010,1377,1018,1241,509,1020,3563,1024,
    1407,1028,1383,1022,1389,1030,1413,1034,1425,1036,1349,1032,1387,1038,1463,1040,1397,1026,1441,1042,1419,521,
    1044,2605,1046,1415,523,1050,5753,1048,1485,1052,1431,1054,1437,1058,1443,1060,1313,1056,1339,1062,1391,1064,
    1417,1068,1469,1070,1521,1072,1449,1066,1403,1074,1495,1076,1435,1082,1445,541,1080,3787,1084,1477,1086,1505,
    1088,1455,1078,1465,1092,1475,1094,1515,547,1090,1641,1096,1467,1100,1473,1102,1491,1108,1479,1106,1411,1098,
    1343,1104,1501,1110,1577,1112,1539,1114,1497,557,1116,2785,1118,1525,1122,1535,1124,1545,1126,1503,563,1128,
    2815,1132,1565,1134,1585,1136,1575,1138,1509,569,1140,3983,1130,1519,1142,1533,571,1120,1713,1144,1527,1148,
    1551,1150,1507,1146,1529,1152,1573,1154,1547,577,1156,1731,1160,1557,1162,1563,1166,1569,1168,1581,1172,1513,
    1158,1615,1164,1595,1174,1537,587,1218,2935,1176,1625,1178,1599,1180,1517,1170,1369,1182,1591,1186,1665,593,
    1184,1779,1190,1587,1192,1541,1188,1633,1194,1679,1198,1725,599,1196,1797,1202,1593,601,1200,4207,1206,1561,
    1208,1589,1210,1603,1212,1631,1214,1617,607,1204,1821,1216,1605,1222,1611,1220,1623,1226,1629,613,1224,3065,
    1228,1635,1232,1647,1234,1653,617,1230,4319,1236,1645,1238,1659,619,1242,3095,1244,1675,1246,1695,1252,1671,
    1240,1677,1250,1651,1254,1703,1256]

private def part5 : List ℕ := [
    1729,1258,1687,1248,1715,1262,1701,631,1260,6941,1264,1639,1266,1661,1268,1683,1270,1649,1272,1717,1274,1751,
    1276,1785,1282,1689,641,1278,3205,1284,1705,1286,1643,643,1302,3215,1288,1745,1292,1755,1294,1707,647,1290,
    4529,1280,1743,1298,1719,1300,1737,1304,1749,1306,1727,653,1320,4571,1296,1757,1308,1771,1310,1793,1312,1815,
    1316,1761,1318,1767,659,1314,3295,1322,1775,661,1330,1983,1324,1773,1328,1791,1334,1803,1336,1809,1342,1827,
    1340,1711,1326,1769,1332,1885,1338,1781,1344,1807,1346,1833,673,1350,4711,1348,1799,1352,1813,1354,1739,677,
    1406,2031,1358,1839,1360,1851,1364,1845,1366,1681,683,1394,2049,1370,1857,1372,1863,1376,1817,1356,1909,1362,
    1955,1368,1819,1374,1853,1378,1887,1382,1869,691,1380,4837,1384,1841,1388,1855,1392,1805,1386,1691,1390,1843,
    1396,1881,1400,1837,1398,1859,1402,1903,701,1408,2103,1412,1875,1414,1825,1404,1895,1416,1915,1418,1905,709,
    1410,4963,1420,1883,1422,1925,1424,1911,1426,1893,1430,1899,1432,1917,1436,1923,1438,1929,719,1428,3595,1434,
    1945,1442,1935,1444,1763,1440,1849,1446,2021,1448,1927,1450,2009,1452,1939,1454,1953,727,1456,2181,1460,1941,
    1462,1947,1466,1829,733,1488,3665,1458,1975,1464,2015,1468,1891,1470,2077,1472,1943,1476,2059,1474,2001,1478,
    1959,739,1482,3695,1484,1965,1486,1971,743,1494,3715,1492,1995,1496,1919,1480,1957,1490,2033,1500,2071,1498,
    2109,1502,1961,751,1554,3755,1504]

private def part6 : List ℕ := [
    2025,1508,1977,1510,1989,1514,1921,757,1530,5299,1506,1967,1516,2023,1518,2051,1520,2037,1522,2007,761,1512,
    3805,1524,2035,1526,1969,1528,1991,1532,2013,1534,2019,1538,2043,769,1536,3845,1542,2045,1544,2055,1546,2061,
    773,1548,3865,1552,2065,1556,2075,1558,2085,1562,2067,1540,1937,1550,1963,1564,2041,1566,2093,1570,2047,1560,
    2231,1568,2139,1574,2073,787,1572,3935,1576,2095,1578,2125,1582,2057,1580,2079,1586,2091,1588,2097,1592,2115,
    1594,2121,797,1584,3985,1596,2165,1598,2135,1602,2107,1590,2149,1600,2163,1604,2127,1606,2133,1610,2151,1612,
    2157,1616,2145,1618,2101,809,1628,2427,1622,2169,811,1608,4055,1614,2185,1624,2147,1620,2261,1626,2159,1630,
    2193,1636,2175,1634,2117,1632,2233,1640,2123,1638,2167,1642,2189,821,1650,5747,1644,2177,1646,2191,823,1652,
    2469,1648,2187,1654,2199,827,1656,4135,1658,2195,829,1660,2487,1664,2205,1672,2217,1666,2211,1670,2223,1676,
    2119,1662,2171,1668,2197,1674,2249,1678,2275,839,1680,9229,1682,2255,1684,2173,1686,2279,1688,2365,1692,2225,
    1694,2235,1696,2229,1690,2241,1700,2247,1702,2219,1698,2303,1704,2209,1706,2397,853,1710,5971,1712,2289,1714,
    2253,857,1716,4285,1708,2245,1718,2265,859,1720,2577,1724,2259,1726,2271,863,1722,4315,1728,2285,1732,2295,
    1736,2227,1730,2329,1738,2363,1740,2431,1744,2277,1742,2283,1748,2301,1750,2183,1734,2257,1746,2405,1752,2305,
    1754,2325,877,1758,4385,1756,2335]

private def part7 : List ℕ := [
    1762,2345,881,1760,2643,1766,2307,883,1764,4415,1768,2355,1772,2313,1774,2319,887,1770,6209,1776,2317,1780,
    2331,1784,2337,1778,2299,1788,2321,1786,2343,1790,2201,1782,2263,1792,2409,1796,2349,1802,2291,1794,2407,1800,
    2573,1804,2449,1806,2635,1808,2375,1798,2385,1814,2361,907,1812,4535,1816,2415,1822,2323,911,1818,4555,1824,
    2425,1826,2435,1828,2445,1832,2367,1810,2373,1838,2359,919,1820,2757,1834,2379,1840,2327,1830,2353,1836,2483,
    1842,2509,1844,2457,1850,2387,1846,2401,1852,2429,1854,2443,1856,2471,1858,2485,929,1848,4645,1862,2465,1864,
    2475,1868,2391,1870,2403,1874,2421,937,1860,6559,1866,2513,1872,2527,1878,2413,1876,2451,1880,2433,1882,2439,
    941,1884,4705,1886,2495,1888,2505,1892,2463,1894,2481,947,1890,10417,1896,2453,1898,2497,1900,2519,1902,2563,
    1904,2585,1906,2491,953,1908,4765,1912,2525,1914,2545,1916,2535,1918,2493,1910,2499,1922,2517,1924,2511,1928,
    2523,1930,2529,1934,2541,967,1920,6769,1926,2555,1936,2565,1942,2489,971,1938,4855,1932,2575,1944,2369,1940,
    2461,1946,2507,1948,2553,1952,2479,1950,2627,1954,2701,977,1998,4885,1956,2615,1958,2595,1964,2547,1960,2559,
    1966,2571,983,1962,4915,1968,2645,1972,2599,1970,2691,1982,2561,991,1976,2973,1978,2583,1984,2419,1974,2501,
    1980,2623,1986,2537,1988,2655,1994,2589,997,1992,4985,1996,2625,2006,2569,1990,2597,2000,2611,2004,2639,2008,
    2581,2002,2697,2012,2601,2014,2533]

private def steps : List ℕ :=
  (part0 ++ part1) ++ (part2 ++ part3) ++ (part4 ++ part5) ++ (part6 ++ part7)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private lemma checked : steps.length = 2168 ∧ replay steps 2 3 2 = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a249943_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro m lo hi odd composite
  have start : ∀ z : ℕ, Nat.testBit 2 z = true ↔ z ∈ [1] := by
    intro z
    rw [show 2 = (2:ℕ)^1 by rfl, Nat.testBit_two_pow, decide_eq_true_eq,
      List.mem_singleton, eq_comm]
  obtain ⟨i,hi',hb,he⟩ := replay_sound (j := 0) (l := [1]) rfl start checked.2 lo hi odd composite
  rw [checked.1] at hb
  exact ⟨i,hi',by omega,he⟩


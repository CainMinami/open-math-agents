import OMAReductions.R_oeis_a283875_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2
import Mathlib

private def bitsD : List ℕ → ℕ
  | [] => 0
  | x :: s => 2^x ||| bitsD s

private def addD (v : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: s => (v <<< x) ||| addD v s

private theorem bitMemD {s : List ℕ} {i : ℕ} (h : (bitsD s).testBit i = true) : i ∈ s := by
  induction s with
  | nil => simp [bitsD] at h
  | cons x s ih =>
    rw [bitsD, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · simp [Nat.testBit_two_pow] at h
      simp [h]
    · exact List.mem_cons_of_mem _ (ih h)

private theorem pairMemD (s : List ℕ) {t : List ℕ} {i : ℕ}
    (h : (addD (bitsD s) t).testBit i = true) :
    ∃ x ∈ t, ∃ y ∈ s, i = x+y := by
  induction t with
  | nil => simp [addD] at h
  | cons x t ih =>
    rw [addD, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · rw [Nat.testBit_shiftLeft] at h
      by_cases hle : x ≤ i
      · have hm : (bitsD s).testBit (i-x) = true := by simpa [hle] using h
        exact ⟨x, by simp, i-x, bitMemD hm, by omega⟩
      · simp [hle] at h
    · obtain ⟨a,ha,b,hb,e⟩ := ih h
      exact ⟨a,List.mem_cons_of_mem _ ha,b,hb,e⟩

private def fullD (w a l : ℕ) : Prop :=
  ((w >>> a) &&& (2^l-1)) = 2^l-1

private theorem rangeD {a l w i : ℕ} (hf : fullD w a l) (ha : a ≤ i) (hi : i < a+l) :
    w.testBit i = true := by
  unfold fullD at hf
  have e := congrArg (fun z => Nat.testBit z (i-a)) hf
  have h : i-a < l := by omega
  simp [Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one, h,
    show a+(i-a) = i by omega] at e
  exact e

private def trialD (n : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => (n == (k+2) || n % (k+2) != 0) && trialD n k

private theorem trialOK {n k : ℕ} (h : trialD n k = true) (d : ℕ) (hd : 2 ≤ d) (hl : d ≤ k+1) (hdn : d < n) :
    ¬d ∣ n := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [trialD, Bool.and_eq_true] at h
    by_cases he : d = k+2
    · subst d
      have hh : n % (k+2) ≠ 0 := by
        have hn : n ≠ k+2 := by omega
        simpa [hn] using h.1
      exact mt Nat.dvd_iff_mod_eq_zero.mp hh
    exact ih h.2 (by omega)

private def primeD (n : ℕ) : Bool :=
  decide (2 ≤ n ∧ n < 140^2) && trialD n 138

private theorem primeOK {n : ℕ} (h : primeD n = true) : n.Prime := by
  simp only [primeD,Bool.and_eq_true,decide_eq_true_eq] at h
  by_contra hn
  have h2 := h.1.1
  have hlt := h.1.2
  have hsq := Nat.minFac_sq_le_self (by omega : 0 < n) hn
  have hd := (Nat.minFac_prime (by omega : n ≠ 1)).two_le
  exact trialOK h.2 n.minFac hd (by nlinarith) (by nlinarith) (Nat.minFac_dvd n)

private def validD (x : ℕ) := primeD (6*x-1) && primeD (6*x+1)

private def indicesD : List ℕ :=
  [1, 2, 3, 5, 7, 10, 12, 17, 18, 23, 25, 30, 32, 33, 38, 40,
   45, 47, 52, 58, 70, 72, 77, 87, 95, 100, 103, 107, 110, 135, 137, 138,
   143, 147, 170, 172, 175, 177, 182, 192, 205, 213, 215, 217, 220, 238, 242, 247,
   248, 268, 270, 278, 283, 287, 298, 312, 313, 322, 325, 333, 338, 347, 348, 352,
   355, 357, 373, 378, 385, 390, 397, 425, 432, 443, 448, 452, 455, 465, 467, 495,
   500, 520, 528, 542, 543, 550, 555, 560, 562, 565, 577, 578, 588, 590, 593, 597,
   612, 628, 637, 642, 653, 655, 667, 670, 675, 682, 688, 693, 703, 705, 707, 710,
   712, 723, 737, 747, 753, 758, 773, 775, 787, 798, 800, 822, 828, 835, 837, 850,
   872, 880, 903, 907, 913, 917, 920, 940, 942, 943, 957, 975, 978, 980, 1015, 1022,
   1033, 1045, 1050, 1060, 1075, 1092, 1095, 1110, 1115, 1117, 1127, 1130, 1132, 1138, 1145, 1158,
   1160, 1188, 1202, 1218, 1222, 1225, 1243, 1248, 1258, 1260, 1265, 1293, 1313, 1325, 1335, 1348,
   1370, 1372, 1382, 1398, 1405, 1423, 1433, 1438, 1470, 1473, 1477, 1495, 1500, 1502, 1507, 1540,
   1547, 1557, 1570, 1572, 1573, 1577, 1605, 1613, 1620, 1628, 1643, 1655, 1668, 1673, 1678, 1682,
   1690, 1712, 1717, 1722, 1738, 1743, 1750, 1755, 1785, 1810, 1815, 1823, 1843, 1845, 1853, 1860,
   1862, 1892, 1915, 1925, 1950, 1953, 1963, 1972, 1990, 1995, 2007, 2012, 2018, 2027, 2040, 2042,
   2063, 2090, 2102, 2137, 2153, 2167, 2168, 2203, 2223, 2233, 2280, 2282, 2285, 2287, 2293, 2305,
   2313, 2317, 2322, 2333, 2335, 2347, 2375, 2387, 2398, 2408, 2425, 2427, 2432, 2438, 2478, 2523,
   2545, 2548, 2555, 2560, 2597, 2607, 2608, 2622, 2623, 2648, 2662, 2677, 2678, 2690, 2698, 2705,
   2727, 2742, 2772, 2775, 2782, 2805, 2817, 2830, 2838, 2865, 2868, 2882, 2898, 2903, 2915, 2930,
   2933, 2943, 2947, 2958, 2965, 2973, 2985, 2987, 2993, 2998, 3007, 3008, 3010, 3020, 3022, 3042]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem certD : indicesD.all validD = true := by decide +kernel

private theorem memberD {x : ℕ} (hx : x ∈ indicesD) :
    (6*x-1).Prime ∧ (6*x+1).Prime := by
  have h := List.all_eq_true.mp certD x hx
  rw [validD, Bool.and_eq_true] at h
  exact ⟨primeOK h.1,primeOK h.2⟩

private def maskD := addD (bitsD indicesD) indicesD

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem bandsD : fullD maskD 17 50 ∧ fullD maskD 227 314 ∧ fullD maskD 702 3252 := by
  unfold fullD
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a283875_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2.H2 := by
  intro d hd
  have h : maskD.testBit d = true := by
    rcases hd with a|a|a
    · exact rangeD bandsD.1 a.1 (by omega)
    · exact rangeD bandsD.2.1 a.1 (by omega)
    · exact rangeD bandsD.2.2 a.1 (by omega)
  obtain ⟨x,hx,y,hy,e⟩ := pairMemD indicesD (t := indicesD) h
  exact ⟨x,y,e,memberD hx,memberD hy⟩

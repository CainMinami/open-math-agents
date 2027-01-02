import OMAReductions.R_Grimm_grimm_conjecture_weak_R3

-- Credit: @Qwert-ly

namespace OMA.R_Grimm_grimm_conjecture_weak_R3

private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43]

private def isPrimeLt2209 (n : ℕ) : Bool :=
  2 ≤ n && smallPrimes.all (fun q => q == n || n % q != 0)

private theorem mem_smallPrimes {q : ℕ} (hlt : q < 47) (hp : q.Prime) : q ∈ smallPrimes := by
  revert hp
  interval_cases q <;> decide

-- A composite below 47² has a proper prime divisor among the fourteen trial divisors.
private theorem isPrimeLt2209_sound {n : ℕ} (h : n < 2209)
    (hc : isPrimeLt2209 n = true) : n.Prime := by
  simp only [isPrimeLt2209, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
  obtain ⟨hn, hall⟩ := hc
  by_contra hnp
  have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
  have hlt : n.minFac < 47 := by
    by_contra! hge
    have hle : 47 ^ 2 ≤ n.minFac ^ 2 := Nat.pow_le_pow_left hge 2
    exact (not_le_of_gt h) (hle.trans hsq)
  have hne : n.minFac ≠ n := by
    intro heq
    rw [heq] at hp
    exact hnp hp
  have htest := hall n.minFac (mem_smallPrimes hlt hp)
  simp [hne, Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n)] at htest

private theorem not_composite_of_prime {n : ℕ} (hp : n.Prime) : ¬ n.Composite := by
  have hd : ∀ d : ℕ, d ∣ n → d = 1 ∨ d = n := fun _ h => (Nat.dvd_prime hp).mp h
  simp [Nat.Composite]
  grind

/- A list assigns a different prime divisor to each successive integer starting at a.
Restricting this assignment gives witnesses for every subinterval at once. -/
private def valid : ℕ → List ℕ → Bool
  | _, [] => true
  | a, p :: ps =>
    (p < 2209 && isPrimeLt2209 p) &&
      ((a % p == 0) && (!(ps.elem p) && valid (a + 1) ps))

private theorem valid_sound {a : ℕ} {ps : List ℕ} (hv : valid a ps = true) :
    Function.Injective ps.get ∧
      ∀ i : Fin ps.length, (ps.get i).Prime ∧ ps.get i ∣ a + i.val := by
  induction ps generalizing a with
  | nil =>
    constructor
    · intro i
      exact Fin.elim0 i
    · intro i
      exact Fin.elim0 i
  | cons p ps ih =>
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
    obtain ⟨⟨hlt, hp⟩, hd, hne, ht⟩ := hv
    have hnot : p ∉ ps := by
      intro hm
      have he : ps.elem p = true := List.contains_iff_mem.mpr hm
      rw [he] at hne
      exact absurd hne (by decide)
    obtain ⟨hinj, hget⟩ := ih (a := a + 1) ht
    constructor
    · rintro ⟨_ | i, hi⟩ ⟨_ | j, hj⟩ heq
      · rfl
      · change p = ps.get ⟨j, Nat.lt_of_succ_lt_succ hj⟩ at heq
        apply False.elim
        apply hnot
        rw [heq]
        apply List.get_mem
      · change ps.get ⟨i, Nat.lt_of_succ_lt_succ hi⟩ = p at heq
        apply False.elim
        apply hnot
        rw [← heq]
        apply List.get_mem
      · have hij : (⟨i, Nat.lt_of_succ_lt_succ hi⟩ : Fin ps.length) =
            ⟨j, Nat.lt_of_succ_lt_succ hj⟩ := hinj heq
        exact Fin.ext (congrArg Nat.succ (congrArg Fin.val hij))
    · rintro ⟨_ | i, hi⟩
      · exact ⟨isPrimeLt2209_sound hlt hp, Nat.dvd_of_mod_eq_zero hd⟩
      · have hi' : i < ps.length := Nat.lt_of_succ_lt_succ hi
        change (ps.get ⟨i, hi'⟩).Prime ∧ ps.get ⟨i, hi'⟩ ∣ a + (i + 1)
        rw [show a + (i + 1) = a + 1 + i by omega]
        exact hget ⟨i, hi'⟩

private theorem subinterval {a n k : ℕ} {ps : List ℕ} (hv : valid a ps = true)
    (hn : 1 ≤ n) (ha : a ≤ n) (he : n + k ≤ a + ps.length) :
    k ≤ ((Finset.univ : Finset (Fin k)).biUnion (fun i : Fin k => (n + i).primeFactors)).card := by
  obtain ⟨hinj, hget⟩ := valid_sound hv
  let shift : Fin k → Fin ps.length := fun i => ⟨n + i.val - a, by omega⟩
  let P := (Finset.univ : Finset (Fin k)).biUnion (fun i : Fin k => (n + i).primeFactors)
  have hmem (i : Fin k) : ps.get (shift i) ∈ P := by
    obtain ⟨hp, hd⟩ := hget (shift i)
    have heq : a + (shift i).val = n + i.val :=
      Nat.add_sub_of_le (show a ≤ n + i.val by omega)
    rw [heq] at hd
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
      Nat.mem_primeFactors.mpr ⟨hp, hd, by omega⟩⟩
  let f : Fin k → ↥P := fun i => ⟨ps.get (shift i), hmem i⟩
  have hf : Function.Injective f := by
    intro i j hij
    have heq : ps.get (shift i) = ps.get (shift j) := congrArg Subtype.val hij
    have hval := congrArg Fin.val (hinj heq)
    change n + i.val - a = n + j.val - a at hval
    apply Fin.ext
    omega
  have hcard := Fintype.card_le_of_injective f hf
  rw [Fintype.card_fin, Fintype.card_coe] at hcard
  exact hcard

/- Each row ends at a noncomposite barrier b. A run starting on its left must
end strictly before b. Gaps with fewer than six places need no assignment. -/
private def check (hi : ℕ) : ℕ → List (ℕ × List ℕ) → Bool
  | a, [] => decide (hi ≤ a)
  | a, (b, ps) :: rows =>
    (b == 1 || (b < 2209 && isPrimeLt2209 b)) &&
      ((decide (b < a + 6) || (decide (b ≤ a + ps.length) && valid a ps)) &&
        check hi (b + 1) rows)

private def Band (lo hi : ℕ) : Prop :=
  ∀ n k : ℕ, 1 ≤ n → lo ≤ n → n < hi → 6 ≤ k →
    (∀ i : Fin k, (n + i).Composite) →
    k ≤ ((Finset.univ : Finset (Fin k)).biUnion (fun i : Fin k => (n + i).primeFactors)).card

private theorem check_sound {lo hi : ℕ} {rows : List (ℕ × List ℕ)}
    (hc : check hi lo rows = true) : Band lo hi := by
  induction rows generalizing lo with
  | nil =>
    simp only [check, decide_eq_true_eq] at hc
    intro n k hn hlo hhi
    omega
  | cons row rows ih =>
    obtain ⟨b, ps⟩ := row
    simp only [check, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    obtain ⟨hbarrier, hgap, hrest⟩ := hc
    have hb : ¬ b.Composite := by
      rcases hbarrier with rfl | ⟨hlt, hp⟩
      · decide
      · exact not_composite_of_prime (isPrimeLt2209_sound hlt hp)
    intro n k hn hlo hhi hk h
    by_cases hbn : b < n
    · exact ih (lo := b + 1) hrest n k hn hbn hhi hk h
    have hend : n + k ≤ b := by
      by_contra hlt
      have hm : (n + (b - n)).Composite := h ⟨b - n, by omega⟩
      rw [Nat.add_sub_of_le (show n ≤ b by omega)] at hm
      exact hb hm
    rcases hgap with hs | ⟨hlen, hv⟩
    · omega
    · exact subinterval hv hn hlo (hend.trans hlen)

private theorem joinBands {lo mid hi : ℕ} (hl : Band lo mid) (hr : Band mid hi) :
    Band lo hi := by
  intro n k hn hlo hhi hk h
  rcases lt_or_ge n mid with hlt | hge
  · exact hl n k hn hlo hlt hk h
  · exact hr n k hn hge hhi hk h

-- Small independent checks keep each kernel computation local to eighteen barriers.
private theorem band1 : Band 1 98 :=
  check_sound (rows :=
    [(5, []), (11, []), (17, []), (23, []), (29, []), (31, []), (37, []), (43, []), (47, []),
     (53, []), (59, []), (61, []), (67, []), (73, []), (79, []), (83, []), (89, []),
     (97, [3, 7, 23, 31, 47, 5, 2])])
    (by decide +kernel)

private theorem band98 : Band 98 200 :=
  check_sound (rows :=
    [(103, []), (109, []), (113, []), (127, [19, 23, 29, 13, 59, 7, 3, 11, 61, 41, 31, 5, 2]),
     (131, []), (137, []), (139, []), (149, [5, 47, 71, 11, 3, 29, 73, 7, 2]), (151, []),
     (157, []), (163, []), (167, []), (173, []), (179, []), (181, []),
     (191, [13, 61, 23, 5, 3, 11, 47, 7, 2]), (197, []), (199, [])])
    (by decide +kernel)

private theorem band200 : Band 200 332 :=
  check_sound (rows :=
    [(211, [5, 67, 101, 7, 3, 41, 103, 23, 13, 11, 2]),
     (223, [53, 71, 107, 43, 3, 7, 109, 73, 5, 13, 2]), (229, []), (233, []), (239, []),
     (241, []), (251, [11, 3, 61, 5, 41, 13, 31, 83, 2]), (257, []), (263, []), (269, []),
     (271, []), (277, []), (283, []), (293, [71, 19, 11, 7, 3, 17, 5, 97, 2]),
     (307, [7, 59, 37, 11, 149, 13, 3, 43, 151, 101, 19, 5, 2]), (313, []), (317, []),
     (331, [53, 11, 5, 107, 7, 17, 3, 13, 163, 109, 41, 47, 2])])
    (by decide +kernel)

private theorem band332 : Band 332 444 :=
  check_sound (rows :=
    [(337, []), (347, [13, 113, 17, 11, 3, 7, 43, 5, 2]), (353, []), (359, []),
     (367, [3, 19, 181, 11, 7, 5, 2]), (373, []), (379, []), (383, []), (389, []),
     (397, [3, 17, 7, 131, 197, 5, 2]), (401, []), (409, [3, 13, 101, 5, 7, 11, 2]),
     (419, [5, 137, 103, 7, 3, 83, 13, 139, 2]), (421, []),
     (431, [211, 47, 53, 5, 3, 7, 107, 11, 2]), (433, []), (439, []), (443, [])])
    (by decide +kernel)

private theorem band444 : Band 444 572 :=
  check_sound (rows :=
    [(449, []), (457, [3, 11, 113, 151, 227, 5, 2]), (463, []), (467, []),
     (479, [13, 67, 5, 157, 59, 11, 3, 19, 7, 53, 2]), (487, [3, 13, 241, 7, 11, 5, 2]),
     (491, []), (499, [3, 17, 13, 5, 31, 7, 2]), (503, []), (509, []),
     (521, [3, 73, 2, 19, 257, 103, 43, 11, 7, 173, 5]), (523, []),
     (541, [131, 5, 263, 17, 11, 23, 53, 59, 19, 13, 3, 107, 67, 179, 269, 7, 2]), (547, []),
     (557, [137, 61, 11, 19, 3, 7, 277, 5, 2]), (563, []), (569, []), (571, [])])
    (by decide +kernel)

private theorem band572 : Band 572 692 :=
  check_sound (rows :=
    [(577, []), (587, [17, 193, 29, 7, 3, 11, 73, 5, 2]), (593, []), (599, []), (601, []),
     (607, []), (613, []), (619, []), (631, [31, 23, 311, 7, 3, 5, 313, 11, 157, 17, 2]),
     (641, [79, 211, 317, 5, 3, 7, 11, 71, 2]), (647, []), (653, []), (659, []), (661, []),
     (673, [331, 13, 83, 7, 3, 23, 167, 223, 5, 11, 2]), (677, []), (683, []),
     (691, [3, 5, 7, 229, 43, 13, 2])])
    (by decide +kernel)

private theorem band692 : Band 692 828 :=
  check_sound (rows :=
    [(701, [173, 7, 347, 5, 3, 17, 349, 233, 2]), (709, [3, 19, 11, 5, 353, 7, 2]),
     (719, [5, 79, 89, 23, 3, 11, 179, 239, 2]), (727, [3, 7, 19, 241, 181, 5, 2]), (733, []),
     (739, []), (743, []), (751, [3, 5, 373, 83, 11, 7, 2]), (757, []), (761, []),
     (769, [3, 7, 191, 5, 383, 13, 2]), (773, []),
     (787, [43, 31, 97, 3, 389, 19, 5, 11, 17, 29, 7, 157, 2]),
     (797, [197, 263, 79, 7, 3, 13, 397, 5, 2]),
     (809, [3, 17, 5, 89, 401, 11, 67, 7, 13, 269, 2]), (811, []),
     (821, [29, 271, 11, 5, 3, 19, 409, 7, 2]), (827, [])])
    (by decide +kernel)

private theorem band828 : Band 828 972 :=
  check_sound (rows :=
    [(829, []), (839, [5, 277, 13, 7, 3, 167, 11, 31, 2]),
     (853, [3, 29, 421, 281, 211, 13, 47, 7, 53, 283, 5, 23, 2]), (859, []), (863, []),
     (877, [3, 173, 433, 17, 31, 11, 5, 13, 109, 97, 19, 7, 2]), (883, []), (887, []),
     (907, [37, 127, 5, 11, 223, 19, 149, 179, 7, 13, 449, 29, 3, 17, 41, 43, 113, 181, 2]),
     (911, []), (919, [3, 11, 457, 5, 229, 7, 2]), (929, [5, 307, 461, 13, 3, 37, 463, 103, 2]),
     (937, [3, 7, 233, 311, 467, 5, 2]), (941, []), (947, []), (953, []),
     (967, [53, 191, 239, 11, 479, 7, 3, 31, 13, 107, 241, 5, 2]), (971, [])])
    (by decide +kernel)

private theorem band972 : Band 972 1094 :=
  check_sound (rows :=
    [(977, []), (983, []), (991, [3, 5, 17, 7, 13, 23, 2]), (997, []),
     (1009, [499, 37, 5, 7, 3, 17, 251, 67, 503, 19, 2]), (1013, []), (1019, []), (1021, []),
     (1031, [7, 11, 2, 41, 19, 13, 257, 3, 5]), (1033, []), (1039, []),
     (1049, [5, 347, 521, 7, 3, 11, 523, 349, 2]), (1051, []),
     (1061, [263, 13, 17, 5, 3, 7, 23, 353, 2]), (1063, []), (1069, []),
     (1087, [5, 17, 67, 29, 179, 43, 269, 359, 11, 13, 3, 23, 541, 19, 271, 7, 2]), (1093, [])])
    (by decide +kernel)

private theorem band1094 : Band 1094 1230 :=
  check_sound (rows :=
    [(1097, []), (1103, []), (1109, []), (1117, [3, 11, 139, 7, 557, 5, 2]), (1123, []),
     (1129, []),
     (1151,
       [113, 13, 283, 103, 7, 227, 71, 379, 569, 17, 5, 163, 571, 127, 11, 229,
        3, 31, 41, 383, 2]),
     (1153, []), (1163, [577, 7, 17, 13, 3, 19, 5, 43, 2]), (1171, [3, 5, 11, 389, 73, 7, 2]),
     (1181, [293, 17, 587, 5, 3, 11, 19, 131, 2]), (1187, []), (1193, []),
     (1201, [3, 5, 13, 7, 599, 11, 2]), (1213, [601, 401, 7, 241, 3, 17, 151, 13, 5, 173, 2]),
     (1217, []), (1223, []), (1229, [])])
    (by decide +kernel)

private theorem band1230 : Band 1230 1382 :=
  check_sound (rows :=
    [(1231, []), (1237, []), (1249, [619, 3, 31, 17, 23, 11, 311, 5, 7, 29, 2]),
     (1259, [5, 139, 313, 7, 3, 251, 157, 419, 2]),
     (1277, [7, 97, 631, 421, 79, 11, 211, 181, 317, 47, 127, 31, 3, 19, 13, 5, 2]), (1283, []),
     (1289, []), (1291, []), (1297, []), (1303, []), (1307, []),
     (1319, [109, 11, 5, 19, 41, 13, 3, 263, 7, 439, 2]), (1321, []), (1327, []),
     (1361,
       [83, 443, 19, 11, 37, 31, 23, 89, 167, 191, 223, 103, 67, 149, 61, 17,
        7, 269, 673, 449, 337, 71, 5, 193, 13, 41, 677, 271, 3, 59, 97, 151, 2]),
     (1367, []), (1373, []), (1381, [3, 5, 43, 17, 13, 7, 2])])
    (by decide +kernel)

private theorem band1382 : Band 1382 1544 :=
  check_sound (rows :=
    [(1399, [691, 461, 173, 277, 7, 19, 347, 463, 139, 13, 3, 199, 17, 5, 349, 11, 2]),
     (1409, [5, 467, 701, 23, 3, 281, 19, 7, 2]),
     (1423, [3, 17, 353, 157, 7, 283, 59, 13, 709, 11, 5, 29, 2]), (1429, []), (1433, []),
     (1439, []), (1447, [3, 11, 7, 13, 19, 5, 2]), (1453, []), (1459, []),
     (1471, [5, 487, 17, 7, 3, 293, 733, 163, 367, 13, 2]),
     (1481, [23, 491, 11, 5, 3, 7, 739, 17, 2]), (1487, []), (1493, []), (1499, []),
     (1511, [5, 19, 751, 167, 47, 7, 3, 11, 13, 503, 2]),
     (1523, [7, 17, 757, 101, 379, 37, 3, 31, 5, 13, 2]), (1531, [3, 5, 7, 509, 191, 11, 2]),
     (1543, [383, 7, 13, 307, 3, 29, 769, 19, 5, 23, 2])])
    (by decide +kernel)

private theorem band1544 : Band 1544 1670 :=
  check_sound (rows :=
    [(1549, []), (1553, []), (1559, []), (1567, [3, 7, 11, 521, 17, 5, 2]), (1571, []),
     (1579, [3, 11, 787, 5, 197, 19, 2]), (1583, []),
     (1597, [11, 317, 13, 23, 397, 7, 3, 37, 199, 59, 797, 5, 2]), (1601, []), (1607, []),
     (1613, []), (1619, []), (1621, []), (1627, []), (1637, [11, 181, 163, 7, 3, 23, 19, 5, 2]),
     (1657, [13, 11, 41, 547, 821, 31, 137, 5, 823, 61, 103, 17, 3, 127, 7, 19, 827, 331, 2]),
     (1663, []), (1669, [])])
    (by decide +kernel)

private theorem band1670 : Band 1670 1848 :=
  check_sound (rows :=
    [(1693,
       [167, 557, 11, 239, 31, 67, 419, 43, 839, 23, 5, 41, 29, 3, 421, 337,
        281, 7, 211, 563, 13, 19, 2]),
     (1699, []), (1709, [5, 7, 23, 13, 3, 11, 853, 569, 2]),
     (1721, [5, 29, 107, 571, 857, 7, 3, 17, 859, 191, 2]), (1723, []),
     (1733, [431, 23, 863, 11, 3, 7, 5, 577, 2]), (1741, [3, 5, 7, 193, 11, 37, 2]), (1747, []),
     (1753, []), (1759, []),
     (1777, [5, 587, 881, 41, 7, 353, 883, 19, 13, 29, 3, 11, 443, 197, 887, 71, 2]), (1783, []),
     (1789, []), (1801, [5, 199, 7, 11, 3, 359, 449, 599, 29, 257, 2]),
     (1811, [17, 601, 11, 5, 3, 13, 113, 67, 2]),
     (1823, [151, 7, 907, 11, 227, 23, 3, 17, 5, 607, 2]), (1831, [3, 5, 11, 7, 457, 31, 2]),
     (1847, [229, 13, 7, 367, 17, 11, 919, 613, 23, 263, 3, 19, 461, 5, 2])])
    (by decide +kernel)

private theorem band1848 : Band 1848 2004 :=
  check_sound (rows :=
    [(1861, [3, 43, 5, 617, 463, 17, 103, 7, 29, 619, 929, 11, 2]), (1867, []), (1873, []),
     (1879, []), (1889, [5, 11, 941, 7, 3, 13, 23, 17, 2]),
     (1901, [5, 31, 11, 631, 947, 379, 3, 7, 13, 211, 2]), (1907, []), (1913, []),
     (1931, [11, 383, 479, 71, 137, 19, 5, 17, 31, 641, 13, 7, 3, 41, 241, 643, 2]), (1933, []),
     (1949, [967, 43, 11, 13, 17, 277, 5, 647, 971, 29, 3, 389, 7, 59, 2]), (1951, []),
     (1973,
       [61, 31, 977, 17, 163, 19, 11, 653, 7, 37, 109, 13, 491, 131, 983, 281,
        3, 179, 5, 73, 2]),
     (1979, []), (1987, [3, 7, 991, 661, 31, 5, 2]), (1993, []), (1999, []), (2003, [])])
    (by decide +kernel)

private theorem fullBand : Band 1 2004 :=
  joinBands
    (joinBands
      (joinBands (joinBands band1 band98) (joinBands band200 band332))
      (joinBands (joinBands band444 band572) (joinBands band692 band828)))
    (joinBands
      (joinBands (joinBands band972 band1094) (joinBands band1230 band1382))
      (joinBands band1544 (joinBands band1670 band1848)))

end OMA.R_Grimm_grimm_conjecture_weak_R3

open OMA.R_Grimm_grimm_conjecture_weak_R3

theorem OMA.solution : OMA.R_Grimm_grimm_conjecture_weak_R3.H1 := by
  intro n k hk hn h
  have hn1 : 1 ≤ n := by
    have hm : n.Composite := by simpa using h ⟨0, by omega⟩
    by_contra hlt
    have heq : n = 0 := by omega
    rw [heq] at hm
    exact absurd hm (by decide)
  exact fullBand n k hn1 hn1 (by omega) hk h

import OMAReductions.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Discharge the finite range 1200 < q <= 2400 for Collatz residue class 27 by checking
all 550 admissible values of q (q % 3 != 2 and q % 16 not in [4, 5, 9, 11, 13]).
For each admissible q, the 2-adic factorizations 138 + 19683 * q = 2^k * u (u odd) and
3^k * u - 1 = 2^e * v (v odd) are unique, and either 17 * e >= 39 + 10 * k holds directly
or an explicit trajectory length m <= 304 achieves the 27-to-44 even-step bound.
The range is verified in 24 kernel-decidable blocks of 50 values each.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/402004
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/CollatzConjecture.collatz_conjecture.R2.H2.R1.H3.R2.H2.R1.H2.R3.H2.R1.H2.R1.H2.R1.H1.lean
-- Credit: @chelindos-eng, @ilakkmanoharan

open CollatzConjecture

private def OMA_fastStep (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

private theorem OMA_fastStep_eq (n : ℕ) : OMA_fastStep n = collatzStep n := by
  unfold OMA_fastStep collatzStep
  by_cases h : n % 2 = 0
  · have he : Even n := Nat.even_iff.mpr h
    simp [h, he]
  · have he : ¬ Even n := by rw [Nat.even_iff]; exact h
    simp [h, he]

private def OMA_evAcc : ℕ → ℕ → ℕ → ℕ
  | _, 0, acc => acc
  | x, m + 1, acc => OMA_evAcc (OMA_fastStep x) m (if x % 2 = 0 then acc + 1 else acc)

private theorem OMA_evAcc_add (x m acc : ℕ) :
    OMA_evAcc x m acc = OMA_evAcc x m 0 + acc := by
  induction m generalizing x acc with
  | zero => simp [OMA_evAcc]
  | succ m ih =>
    simp only [OMA_evAcc]
    rw [ih (OMA_fastStep x) (if x % 2 = 0 then acc + 1 else acc),
        ih (OMA_fastStep x) (if x % 2 = 0 then 1 else 0)]
    split_ifs <;> omega

private theorem OMA_evAcc_eq_sum (x m : ℕ) :
    OMA_evAcc x m 0 = ∑ i ∈ Finset.range m, (1 - collatzStep^[i] x % 2) := by
  induction m generalizing x with
  | zero => simp [OMA_evAcc]
  | succ m ih =>
    rw [Finset.sum_range_succ']
    simp only [Function.iterate_succ_apply, Function.iterate_zero, id_eq]
    rw [← ih (collatzStep x), ← OMA_fastStep_eq x, OMA_evAcc]
    rw [OMA_evAcc_add (OMA_fastStep x) m (if x % 2 = 0 then 1 else 0)]
    split_ifs <;> omega

private theorem OMA_evAcc_eq_card (x m : ℕ) :
    ((Finset.range m).filter (fun i => collatzStep^[i] x % 2 = 0)).card = OMA_evAcc x m 0 := by
  rw [Finset.card_filter, OMA_evAcc_eq_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  split_ifs <;> omega

private theorem OMA_pow2_mul_odd_eq {a b x y : ℕ}
    (hx : x % 2 = 1) (hy : y % 2 = 1) (h : 2 ^ a * x = 2 ^ b * y) : a = b ∧ x = y := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => simp at h; exact ⟨rfl, h⟩
    | succ b =>
      rw [pow_zero, one_mul, pow_succ', mul_assoc] at h
      omega
  | succ a ih =>
    cases b with
    | zero =>
      rw [pow_zero, one_mul, pow_succ', mul_assoc] at h
      omega
    | succ b =>
      rw [pow_succ', pow_succ', mul_assoc, mul_assoc] at h
      have h' : 2 ^ a * x = 2 ^ b * y := by omega
      obtain ⟨hab, hxy⟩ := ih h'
      exact ⟨congrArg Nat.succ hab, hxy⟩

private def OMA_isAdm (q : ℕ) : Bool :=
  decide (q % 3 ≠ 2) &&
    !(decide (q % 16 = 4) || decide (q % 16 = 5) || decide (q % 16 = 9) ||
      decide (q % 16 = 11) || decide (q % 16 = 13))

private def OMA_checkRow (q k u e v m : ℕ) : Bool :=
  (138 + 19683 * q == 2 ^ k * u) &&
  (u % 2 == 1) &&
  (3 ^ k * u == 2 ^ e * v + 1) &&
  (v % 2 == 1) &&
  (decide (39 + 10 * k ≤ 17 * e) ||
    decide (27 * m + 39 + 10 * k ≤ 44 * OMA_evAcc v m 0 + 17 * e))

private def OMA_checkRange : ℕ → ℕ → List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) → Bool
  | _, 0, _ => true
  | q, n + 1, rows =>
    if OMA_isAdm q then
      match rows with
      | [] => false
      | (q', k, u, e, v, m) :: rest =>
        (q == q') && OMA_checkRow q k u e v m && OMA_checkRange (q + 1) n rest
    else
      OMA_checkRange (q + 1) n rows

private theorem OMA_checkRange_sound :
    ∀ (n q : ℕ) (rows : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)),
      OMA_checkRange q n rows = true →
      ∀ t, q ≤ t → t < q + n → OMA_isAdm t = true →
        ∃ k u e v m, OMA_checkRow t k u e v m = true := by
  intro n
  induction n with
  | zero =>
    intro q rows _ t h1 h2
    omega
  | succ n ih =>
    intro q rows hchk t h1 h2 hadm
    simp only [OMA_checkRange] at hchk
    by_cases hq : OMA_isAdm q = true
    · simp only [hq, ↓reduceIte] at hchk
      cases rows with
      | nil => simp at hchk
      | cons r rest =>
        rcases r with ⟨q', k, u, e, v, m⟩
        simp only [Bool.and_eq_true, beq_iff_eq] at hchk
        obtain ⟨⟨rfl, hrow⟩, hrest⟩ := hchk
        by_cases ht : t = q
        · subst ht; exact ⟨k, u, e, v, m, hrow⟩
        · exact ih (q + 1) rest hrest t (by omega) (by omega) hadm
    · have hqf : OMA_isAdm q = false := Bool.eq_false_iff.mpr hq
      simp only [hqf, Bool.false_eq_true, ↓reduceIte] at hchk
      by_cases ht : t = q
      · subst ht; simp [hqf] at hadm
      · exact ih (q + 1) rows hchk t (by omega) (by omega) hadm

private def mkRow (q k e m : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  let u := (138 + 19683 * q) / 2 ^ k
  let v := (3 ^ k * u - 1) / 2 ^ e
  (q, k, u, e, v, m)

private def OMA_rows_0 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
  mkRow 1201 0 2 14, mkRow 1203 0 1 15, mkRow 1206 2 1 47,
  mkRow 1207 0 1 25, mkRow 1210 3 2 28, mkRow 1212 1 2 19,
  mkRow 1215 0 1 17, mkRow 1216 1 1 10, mkRow 1218 4 3 23,
  mkRow 1219 0 1 12, mkRow 1222 2 1 174, mkRow 1224 1 1 28,
  mkRow 1228 1 2 76, mkRow 1230 2 2 7, mkRow 1231 0 1 12,
  mkRow 1233 0 2 11, mkRow 1234 6 1 23, mkRow 1239 0 1 10,
  mkRow 1240 1 1 8, mkRow 1242 3 3 12, mkRow 1246 2 5 0,
  mkRow 1248 1 1 18, mkRow 1249 0 2 6
]

private theorem OMA_table_ok_0 : OMA_checkRange 1201 50 OMA_rows_0 = true := by
  decide +kernel

private def OMA_rows_1 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
  mkRow 1251 0 1 17, mkRow 1254 2 1 21, mkRow 1255 0 1 136,
  mkRow 1258 3 1 11, mkRow 1260 1 2 4, mkRow 1263 0 1 12,
  mkRow 1264 1 1 10, mkRow 1266 5 1 82, mkRow 1267 0 1 12,
  mkRow 1270 2 1 24, mkRow 1272 1 1 5, mkRow 1276 1 2 32,
  mkRow 1278 2 3 37, mkRow 1279 0 1 35, mkRow 1281 0 2 29,
  mkRow 1282 4 2 37, mkRow 1287 0 1 22, mkRow 1288 1 1 54,
  mkRow 1290 3 1 32, mkRow 1294 2 2 15, mkRow 1296 1 1 10,
  mkRow 1297 0 2 21, mkRow 1299 0 1 7
]

private theorem OMA_table_ok_1 : OMA_checkRange 1251 50 OMA_rows_1 = true := by
  decide +kernel

private def OMA_rows_2 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
  mkRow 1302 2 1 37, mkRow 1303 0 1 17, mkRow 1306 3 6 0,
  mkRow 1308 1 2 7, mkRow 1311 0 1 7, mkRow 1312 1 1 217,
  mkRow 1314 4 1 12, mkRow 1315 0 1 17, mkRow 1318 2 1 8,
  mkRow 1320 1 1 10, mkRow 1324 1 2 4, mkRow 1326 2 2 61,
  mkRow 1327 0 1 61, mkRow 1329 0 2 47, mkRow 1330 5 2 172,
  mkRow 1335 0 1 15, mkRow 1336 1 1 5, mkRow 1338 3 2 10,
  mkRow 1342 2 3 4, mkRow 1344 1 1 33, mkRow 1345 0 2 9,
  mkRow 1347 0 1 22, mkRow 1350 2 1 16
]

private theorem OMA_table_ok_2 : OMA_checkRange 1301 50 OMA_rows_2 = true := by
  decide +kernel

private def OMA_rows_3 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
  mkRow 1351 0 1 54, mkRow 1354 3 1 16, mkRow 1356 1 2 9,
  mkRow 1359 0 1 10, mkRow 1360 1 1 23, mkRow 1362 6 3 8,
  mkRow 1363 0 1 7, mkRow 1366 2 1 8, mkRow 1368 1 1 10,
  mkRow 1372 1 2 22, mkRow 1374 2 7 0, mkRow 1375 0 1 7,
  mkRow 1377 0 2 6, mkRow 1378 4 1 27, mkRow 1383 0 1 25,
  mkRow 1384 1 1 18, mkRow 1386 3 1 6, mkRow 1390 2 2 168,
  mkRow 1392 1 1 8, mkRow 1393 0 2 19, mkRow 1395 0 1 10,
  mkRow 1398 2 1 8, mkRow 1399 0 1 12
]

private theorem OMA_table_ok_3 : OMA_checkRange 1351 50 OMA_rows_3 = true := by
  decide +kernel

private def OMA_rows_4 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
  mkRow 1402 3 2 8, mkRow 1404 1 2 12, mkRow 1407 0 1 17,
  mkRow 1408 1 1 33, mkRow 1410 4 2 42, mkRow 1411 0 1 10,
  mkRow 1414 2 1 26, mkRow 1416 1 1 15, mkRow 1420 1 2 14,
  mkRow 1422 2 2 7, mkRow 1423 0 1 12, mkRow 1425 0 2 11,
  mkRow 1426 8 3 56, mkRow 1431 0 1 48, mkRow 1432 1 1 20,
  mkRow 1434 3 4 3, mkRow 1438 2 4 0, mkRow 1440 1 1 18,
  mkRow 1441 0 2 6, mkRow 1443 0 1 15, mkRow 1446 2 1 16,
  mkRow 1447 0 1 30, mkRow 1450 3 1 63
]

private theorem OMA_table_ok_4 : OMA_checkRange 1401 50 OMA_rows_4 = true := by
  decide +kernel

private def OMA_rows_5 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
  mkRow 1452 1 2 4, mkRow 1455 0 1 28, mkRow 1456 1 1 10,
  mkRow 1458 5 4 4, mkRow 1459 0 1 12, mkRow 1462 2 1 88,
  mkRow 1464 1 1 5, mkRow 1468 1 2 9, mkRow 1470 2 3 6,
  mkRow 1471 0 1 12, mkRow 1473 0 2 11, mkRow 1474 4 3 18,
  mkRow 1479 0 1 35, mkRow 1480 1 1 46, mkRow 1482 3 1 40,
  mkRow 1486 2 2 33, mkRow 1488 1 1 20, mkRow 1489 0 2 21,
  mkRow 1491 0 1 7, mkRow 1494 2 1 6, mkRow 1495 0 1 10,
  mkRow 1498 3 3 12, mkRow 1500 1 2 40
]

private theorem OMA_table_ok_5 : OMA_checkRange 1451 50 OMA_rows_5 = true := by
  decide +kernel

private def OMA_rows_6 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
  mkRow 1503 0 1 7, mkRow 1504 1 1 72, mkRow 1506 4 1 58,
  mkRow 1507 0 1 66, mkRow 1510 2 1 29, mkRow 1512 1 1 8,
  mkRow 1516 1 2 4, mkRow 1518 2 2 17, mkRow 1519 0 1 15,
  mkRow 1521 0 2 14, mkRow 1522 5 1 31, mkRow 1527 0 1 22,
  mkRow 1528 1 1 5, mkRow 1530 3 2 34, mkRow 1534 2 3 11,
  mkRow 1536 1 1 20, mkRow 1537 0 2 14, mkRow 1539 0 1 12,
  mkRow 1542 2 1 42, mkRow 1543 0 1 17, mkRow 1546 3 1 35,
  mkRow 1548 1 2 7
]

private theorem OMA_table_ok_6 : OMA_checkRange 1501 50 OMA_rows_6 = true := by
  decide +kernel

private def OMA_rows_7 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
  mkRow 1551 0 1 22, mkRow 1552 1 1 31, mkRow 1554 7 1 24,
  mkRow 1555 0 1 7, mkRow 1558 2 1 8, mkRow 1560 1 1 10,
  mkRow 1564 1 2 7, mkRow 1566 2 4 0, mkRow 1567 0 1 7,
  mkRow 1569 0 2 6, mkRow 1570 4 1 51, mkRow 1575 0 1 17,
  mkRow 1576 1 1 28, mkRow 1578 3 1 58, mkRow 1582 2 2 41,
  mkRow 1584 1 1 44, mkRow 1585 0 2 304, mkRow 1587 0 1 17,
  mkRow 1590 2 1 13, mkRow 1591 0 1 59, mkRow 1594 3 2 23,
  mkRow 1596 1 2 19, mkRow 1599 0 1 10, mkRow 1600 1 1 13
]

private theorem OMA_table_ok_7 : OMA_checkRange 1551 50 OMA_rows_7 = true := by
  decide +kernel

private def OMA_rows_8 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
  mkRow 1602 4 5 0, mkRow 1603 0 1 22, mkRow 1606 2 1 16,
  mkRow 1608 1 1 15, mkRow 1612 1 2 14, mkRow 1614 2 2 5,
  mkRow 1615 0 1 10, mkRow 1617 0 2 9, mkRow 1618 6 2 12,
  mkRow 1623 0 1 28, mkRow 1624 1 1 31, mkRow 1626 3 3 4,
  mkRow 1630 2 6 0, mkRow 1632 1 1 72, mkRow 1633 0 2 6,
  mkRow 1635 0 1 17, mkRow 1638 2 1 78, mkRow 1639 0 1 28,
  mkRow 1642 3 1 11, mkRow 1644 1 2 4, mkRow 1647 0 1 17,
  mkRow 1648 1 1 8, mkRow 1650 5 1 41
]

private theorem OMA_table_ok_8 : OMA_checkRange 1601 50 OMA_rows_8 = true := by
  decide +kernel

private def OMA_rows_9 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
  mkRow 1651 0 1 10, mkRow 1654 2 1 13, mkRow 1656 1 1 5,
  mkRow 1660 1 2 27, mkRow 1662 2 3 6, mkRow 1663 0 1 12,
  mkRow 1665 0 2 11, mkRow 1666 4 2 34, mkRow 1671 0 1 66,
  mkRow 1672 1 1 10, mkRow 1674 3 1 37, mkRow 1678 2 2 10,
  mkRow 1680 1 1 49, mkRow 1681 0 2 19, mkRow 1683 0 1 7,
  mkRow 1686 2 1 18, mkRow 1687 0 1 30, mkRow 1690 3 4 11,
  mkRow 1692 1 2 14, mkRow 1695 0 1 7, mkRow 1696 1 1 15,
  mkRow 1698 4 1 30, mkRow 1699 0 1 118
]

private theorem OMA_table_ok_9 : OMA_checkRange 1651 50 OMA_rows_9 = true := by
  decide +kernel

private def OMA_rows_10 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
  mkRow 1702 2 1 13, mkRow 1704 1 1 18, mkRow 1708 1 2 4,
  mkRow 1710 2 2 15, mkRow 1711 0 1 48, mkRow 1713 0 2 16,
  mkRow 1714 5 3 10, mkRow 1719 0 1 28, mkRow 1720 1 1 5,
  mkRow 1722 3 2 8, mkRow 1726 2 3 9, mkRow 1728 1 1 10,
  mkRow 1729 0 2 16, mkRow 1731 0 1 12, mkRow 1734 2 1 18,
  mkRow 1735 0 1 123, mkRow 1738 3 1 14, mkRow 1740 1 2 12,
  mkRow 1743 0 1 12, mkRow 1744 1 1 20, mkRow 1746 6 1 18,
  mkRow 1747 0 1 7, mkRow 1750 2 1 6
]

private theorem OMA_table_ok_10 : OMA_checkRange 1701 50 OMA_rows_10 = true := by
  decide +kernel

private def OMA_rows_11 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
  mkRow 1752 1 1 8, mkRow 1756 1 2 27, mkRow 1758 2 5 0,
  mkRow 1759 0 1 7, mkRow 1761 0 2 6, mkRow 1762 4 1 178,
  mkRow 1767 0 1 17, mkRow 1768 1 1 8, mkRow 1770 3 1 42,
  mkRow 1774 2 2 7, mkRow 1776 1 1 10, mkRow 1777 0 2 11,
  mkRow 1779 0 1 12, mkRow 1782 2 1 11, mkRow 1783 0 1 59,
  mkRow 1786 3 2 21, mkRow 1788 1 2 25, mkRow 1791 0 1 22,
  mkRow 1792 1 1 28, mkRow 1794 4 2 16, mkRow 1795 0 1 15,
  mkRow 1798 2 1 31, mkRow 1800 1 1 59
]

private theorem OMA_table_ok_11 : OMA_checkRange 1751 50 OMA_rows_11 = true := by
  decide +kernel

private def OMA_rows_12 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
  mkRow 1804 1 2 7, mkRow 1806 2 2 12, mkRow 1807 0 1 15,
  mkRow 1809 0 2 14, mkRow 1810 7 3 25, mkRow 1815 0 1 28,
  mkRow 1816 1 1 13, mkRow 1818 3 7 0, mkRow 1822 2 4 0,
  mkRow 1824 1 1 20, mkRow 1825 0 2 6, mkRow 1827 0 1 35,
  mkRow 1830 2 1 8, mkRow 1831 0 1 12, mkRow 1834 3 1 11,
  mkRow 1836 1 2 4, mkRow 1839 0 1 48, mkRow 1840 1 1 15,
  mkRow 1842 5 2 50, mkRow 1843 0 1 25, mkRow 1846 2 1 125,
  mkRow 1848 1 1 5
]

private theorem OMA_table_ok_12 : OMA_checkRange 1801 50 OMA_rows_12 = true := by
  decide +kernel

private def OMA_rows_13 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
  mkRow 1852 1 2 14, mkRow 1854 2 3 4, mkRow 1855 0 1 10,
  mkRow 1857 0 2 9, mkRow 1858 4 4 4, mkRow 1863 0 1 22,
  mkRow 1864 1 1 18, mkRow 1866 3 1 16, mkRow 1870 2 2 5,
  mkRow 1872 1 1 33, mkRow 1873 0 2 9, mkRow 1875 0 1 7,
  mkRow 1878 2 1 8, mkRow 1879 0 1 12, mkRow 1882 3 3 20,
  mkRow 1884 1 2 14, mkRow 1887 0 1 7, mkRow 1888 1 1 85,
  mkRow 1890 4 1 51, mkRow 1891 0 1 35, mkRow 1894 2 1 26,
  mkRow 1896 1 1 59, mkRow 1900 1 2 4
]

private theorem OMA_table_ok_13 : OMA_checkRange 1851 50 OMA_rows_13 = true := by
  decide +kernel

private def OMA_rows_14 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
  mkRow 1902 2 2 30, mkRow 1903 0 1 22, mkRow 1905 0 2 16,
  mkRow 1906 5 1 134, mkRow 1911 0 1 12, mkRow 1912 1 1 5,
  mkRow 1914 3 2 10, mkRow 1918 2 3 11, mkRow 1920 1 1 72,
  mkRow 1921 0 2 40, mkRow 1923 0 1 10, mkRow 1926 2 1 62,
  mkRow 1927 0 1 33, mkRow 1930 3 1 27, mkRow 1932 1 2 19,
  mkRow 1935 0 1 12, mkRow 1936 1 1 33, mkRow 1938 8 1 48,
  mkRow 1939 0 1 7, mkRow 1942 2 1 18, mkRow 1944 1 1 15,
  mkRow 1948 1 2 9, mkRow 1950 2 4 0
]

private theorem OMA_table_ok_14 : OMA_checkRange 1901 50 OMA_rows_14 = true := by
  decide +kernel

private def OMA_rows_15 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
  mkRow 1951 0 1 7, mkRow 1953 0 2 6, mkRow 1954 4 1 27,
  mkRow 1959 0 1 35, mkRow 1960 1 1 26, mkRow 1962 3 1 29,
  mkRow 1966 2 2 54, mkRow 1968 1 1 10, mkRow 1969 0 2 21,
  mkRow 1971 0 1 12, mkRow 1974 2 1 13, mkRow 1975 0 1 22,
  mkRow 1978 3 2 5, mkRow 1980 1 2 9, mkRow 1983 0 1 12,
  mkRow 1984 1 1 46, mkRow 1986 4 3 7, mkRow 1987 0 1 20,
  mkRow 1990 2 1 47, mkRow 1992 1 1 54, mkRow 1996 1 2 40,
  mkRow 1998 2 2 10, mkRow 1999 0 1 22
]

private theorem OMA_table_ok_15 : OMA_checkRange 1951 50 OMA_rows_15 = true := by
  decide +kernel

private def OMA_rows_16 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
  mkRow 2001 0 2 16, mkRow 2002 6 1 83, mkRow 2007 0 1 10,
  mkRow 2008 1 1 8, mkRow 2010 3 3 7, mkRow 2014 2 5 0,
  mkRow 2016 1 1 18, mkRow 2017 0 2 6, mkRow 2019 0 1 15,
  mkRow 2022 2 1 18, mkRow 2023 0 1 59, mkRow 2026 3 1 35,
  mkRow 2028 1 2 4, mkRow 2031 0 1 17, mkRow 2032 1 1 20,
  mkRow 2034 5 1 25, mkRow 2035 0 1 17, mkRow 2038 2 1 26,
  mkRow 2040 1 1 5, mkRow 2044 1 2 32, mkRow 2046 2 3 19,
  mkRow 2047 0 1 35, mkRow 2049 0 2 16, mkRow 2050 4 2 16
]

private theorem OMA_table_ok_16 : OMA_checkRange 2001 50 OMA_rows_16 = true := by
  decide +kernel

private def OMA_rows_17 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
  mkRow 2055 0 1 22, mkRow 2056 1 1 13, mkRow 2058 3 1 63,
  mkRow 2062 2 2 15, mkRow 2064 1 1 15, mkRow 2065 0 2 24,
  mkRow 2067 0 1 7, mkRow 2070 2 1 8, mkRow 2071 0 1 12,
  mkRow 2074 3 5 0, mkRow 2076 1 2 7, mkRow 2079 0 1 7,
  mkRow 2080 1 1 15, mkRow 2082 4 1 12, mkRow 2083 0 1 12,
  mkRow 2086 2 1 11, mkRow 2088 1 1 13, mkRow 2092 1 2 4,
  mkRow 2094 2 2 46, mkRow 2095 0 1 66, mkRow 2097 0 2 45,
  mkRow 2098 5 2 35
]

private theorem OMA_table_ok_17 : OMA_checkRange 2051 50 OMA_rows_17 = true := by
  decide +kernel

private def OMA_rows_18 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
  mkRow 2103 0 1 43, mkRow 2104 1 1 5, mkRow 2106 3 2 10,
  mkRow 2110 2 3 4, mkRow 2112 1 1 15, mkRow 2113 0 2 9,
  mkRow 2115 0 1 25, mkRow 2118 2 1 29, mkRow 2119 0 1 66,
  mkRow 2122 3 1 55, mkRow 2124 1 2 40, mkRow 2127 0 1 10,
  mkRow 2128 1 1 59, mkRow 2130 6 2 22, mkRow 2131 0 1 7,
  mkRow 2134 2 1 11, mkRow 2136 1 1 13, mkRow 2140 1 2 9,
  mkRow 2142 2 6 0, mkRow 2143 0 1 7, mkRow 2145 0 2 6,
  mkRow 2146 4 1 27
]

private theorem OMA_table_ok_18 : OMA_checkRange 2101 50 OMA_rows_18 = true := by
  decide +kernel

private def OMA_rows_19 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
  mkRow 2151 0 1 82, mkRow 2152 1 1 10, mkRow 2154 3 1 94,
  mkRow 2158 2 2 12, mkRow 2160 1 1 8, mkRow 2161 0 2 29,
  mkRow 2163 0 1 10, mkRow 2166 2 1 44, mkRow 2167 0 1 22,
  mkRow 2170 3 2 13, mkRow 2172 1 2 40, mkRow 2175 0 1 12,
  mkRow 2176 1 1 13, mkRow 2178 4 2 32, mkRow 2179 0 1 10,
  mkRow 2182 2 1 18, mkRow 2184 1 1 10, mkRow 2188 1 2 9,
  mkRow 2190 2 2 12, mkRow 2191 0 1 20, mkRow 2193 0 2 34,
  mkRow 2194 9 1 74, mkRow 2199 0 1 41, mkRow 2200 1 1 72
]

private theorem OMA_table_ok_19 : OMA_checkRange 2151 50 OMA_rows_19 = true := by
  decide +kernel

private def OMA_rows_20 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
  mkRow 2202 3 4 8, mkRow 2206 2 4 0, mkRow 2208 1 1 46,
  mkRow 2209 0 2 6, mkRow 2211 0 1 33, mkRow 2214 2 1 18,
  mkRow 2215 0 1 15, mkRow 2218 3 1 22, mkRow 2220 1 2 4,
  mkRow 2223 0 1 17, mkRow 2224 1 1 13, mkRow 2226 5 3 5,
  mkRow 2227 0 1 17, mkRow 2230 2 1 24, mkRow 2232 1 1 5,
  mkRow 2236 1 2 14, mkRow 2238 2 3 45, mkRow 2239 0 1 33,
  mkRow 2241 0 2 21, mkRow 2242 4 3 12, mkRow 2247 0 1 87,
  mkRow 2248 1 1 33, mkRow 2250 3 1 14
]

private theorem OMA_table_ok_20 : OMA_checkRange 2201 50 OMA_rows_20 = true := by
  decide +kernel

private def OMA_rows_21 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
  mkRow 2254 2 2 7, mkRow 2256 1 1 26, mkRow 2257 0 2 11,
  mkRow 2259 0 1 7, mkRow 2262 2 1 6, mkRow 2263 0 1 10,
  mkRow 2266 3 3 12, mkRow 2268 1 2 43, mkRow 2271 0 1 7,
  mkRow 2272 1 1 15, mkRow 2274 4 1 35, mkRow 2275 0 1 28,
  mkRow 2278 2 1 13, mkRow 2280 1 1 8, mkRow 2284 1 2 4,
  mkRow 2286 2 2 7, mkRow 2287 0 1 12, mkRow 2289 0 2 11,
  mkRow 2290 5 1 12, mkRow 2295 0 1 25, mkRow 2296 1 1 5,
  mkRow 2298 3 2 41
]

private theorem OMA_table_ok_21 : OMA_checkRange 2251 50 OMA_rows_21 = true := by
  decide +kernel

private def OMA_rows_22 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
  mkRow 2302 2 3 63, mkRow 2304 1 1 33, mkRow 2305 0 2 37,
  mkRow 2307 0 1 17, mkRow 2310 2 1 29, mkRow 2311 0 1 17,
  mkRow 2314 3 1 60, mkRow 2316 1 2 7, mkRow 2319 0 1 22,
  mkRow 2320 1 1 10, mkRow 2322 7 2 13, mkRow 2323 0 1 7,
  mkRow 2326 2 1 16, mkRow 2328 1 1 15, mkRow 2332 1 2 7,
  mkRow 2334 2 4 0, mkRow 2335 0 1 7, mkRow 2337 0 2 6,
  mkRow 2338 4 1 9, mkRow 2343 0 1 12, mkRow 2344 1 1 10,
  mkRow 2346 3 1 14, mkRow 2350 2 2 72
]

private theorem OMA_table_ok_22 : OMA_checkRange 2301 50 OMA_rows_22 = true := by
  decide +kernel

private def OMA_rows_23 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
  mkRow 2352 1 1 23, mkRow 2353 0 2 34, mkRow 2355 0 1 15,
  mkRow 2358 2 1 11, mkRow 2359 0 1 20, mkRow 2362 3 2 34,
  mkRow 2364 1 2 27, mkRow 2367 0 1 10, mkRow 2368 1 1 18,
  mkRow 2370 4 4 6, mkRow 2371 0 1 22, mkRow 2374 2 1 50,
  mkRow 2376 1 1 111, mkRow 2380 1 2 9, mkRow 2382 2 2 5,
  mkRow 2383 0 1 10, mkRow 2385 0 2 9, mkRow 2386 6 3 63,
  mkRow 2391 0 1 12, mkRow 2392 1 1 10, mkRow 2394 3 3 14,
  mkRow 2398 2 7 0, mkRow 2400 1 1 49
]

private theorem OMA_table_ok_23 : OMA_checkRange 2351 50 OMA_rows_23 = true := by
  decide +kernel

private theorem OMA_all_ok (q : ℕ) (hlo : 1200 < q) (hhi : q ≤ 2400) (hadm : OMA_isAdm q = true) :
    ∃ k u e v m, OMA_checkRow q k u e v m = true := by
  by_cases h11 : q ≤ 1800
  ·
    by_cases h5 : q ≤ 1500
    ·
      by_cases h2 : q ≤ 1350
      ·
        by_cases h0 : q ≤ 1250
        ·
          exact OMA_checkRange_sound 50 1201 OMA_rows_0 OMA_table_ok_0 q (by omega) (by omega) hadm
        ·
          by_cases h1 : q ≤ 1300
          ·
            exact OMA_checkRange_sound 50 1251 OMA_rows_1 OMA_table_ok_1 q (by omega) (by omega) hadm
          ·
            exact OMA_checkRange_sound 50 1301 OMA_rows_2 OMA_table_ok_2 q (by omega) (by omega) hadm
      ·
        by_cases h3 : q ≤ 1400
        ·
          exact OMA_checkRange_sound 50 1351 OMA_rows_3 OMA_table_ok_3 q (by omega) (by omega) hadm
        ·
          by_cases h4 : q ≤ 1450
          ·
            exact OMA_checkRange_sound 50 1401 OMA_rows_4 OMA_table_ok_4 q (by omega) (by omega) hadm
          ·
            exact OMA_checkRange_sound 50 1451 OMA_rows_5 OMA_table_ok_5 q (by omega) (by omega) hadm
    ·
      by_cases h8 : q ≤ 1650
      ·
        by_cases h6 : q ≤ 1550
        ·
          exact OMA_checkRange_sound 50 1501 OMA_rows_6 OMA_table_ok_6 q (by omega) (by omega) hadm
        ·
          by_cases h7 : q ≤ 1600
          ·
            exact OMA_checkRange_sound 50 1551 OMA_rows_7 OMA_table_ok_7 q (by omega) (by omega) hadm
          ·
            exact OMA_checkRange_sound 50 1601 OMA_rows_8 OMA_table_ok_8 q (by omega) (by omega) hadm
      ·
        by_cases h9 : q ≤ 1700
        ·
          exact OMA_checkRange_sound 50 1651 OMA_rows_9 OMA_table_ok_9 q (by omega) (by omega) hadm
        ·
          by_cases h10 : q ≤ 1750
          ·
            exact OMA_checkRange_sound 50 1701 OMA_rows_10 OMA_table_ok_10 q (by omega) (by omega) hadm
          ·
            exact OMA_checkRange_sound 50 1751 OMA_rows_11 OMA_table_ok_11 q (by omega) (by omega) hadm
  ·
    by_cases h17 : q ≤ 2100
    ·
      by_cases h14 : q ≤ 1950
      ·
        by_cases h12 : q ≤ 1850
        ·
          exact OMA_checkRange_sound 50 1801 OMA_rows_12 OMA_table_ok_12 q (by omega) (by omega) hadm
        ·
          by_cases h13 : q ≤ 1900
          ·
            exact OMA_checkRange_sound 50 1851 OMA_rows_13 OMA_table_ok_13 q (by omega) (by omega) hadm
          ·
            exact OMA_checkRange_sound 50 1901 OMA_rows_14 OMA_table_ok_14 q (by omega) (by omega) hadm
      ·
        by_cases h15 : q ≤ 2000
        ·
          exact OMA_checkRange_sound 50 1951 OMA_rows_15 OMA_table_ok_15 q (by omega) (by omega) hadm
        ·
          by_cases h16 : q ≤ 2050
          ·
            exact OMA_checkRange_sound 50 2001 OMA_rows_16 OMA_table_ok_16 q (by omega) (by omega) hadm
          ·
            exact OMA_checkRange_sound 50 2051 OMA_rows_17 OMA_table_ok_17 q (by omega) (by omega) hadm
    ·
      by_cases h20 : q ≤ 2250
      ·
        by_cases h18 : q ≤ 2150
        ·
          exact OMA_checkRange_sound 50 2101 OMA_rows_18 OMA_table_ok_18 q (by omega) (by omega) hadm
        ·
          by_cases h19 : q ≤ 2200
          ·
            exact OMA_checkRange_sound 50 2151 OMA_rows_19 OMA_table_ok_19 q (by omega) (by omega) hadm
          ·
            exact OMA_checkRange_sound 50 2201 OMA_rows_20 OMA_table_ok_20 q (by omega) (by omega) hadm
      ·
        by_cases h21 : q ≤ 2300
        ·
          exact OMA_checkRange_sound 50 2251 OMA_rows_21 OMA_table_ok_21 q (by omega) (by omega) hadm
        ·
          by_cases h22 : q ≤ 2350
          ·
            exact OMA_checkRange_sound 50 2301 OMA_rows_22 OMA_table_ok_22 q (by omega) (by omega) hadm
          ·
            exact OMA_checkRange_sound 50 2351 OMA_rows_23 OMA_table_ok_23 q (by omega) (by omega) hadm

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro q k u e v hlo hhi _ h3 h16 hN hu hM hv he
  have hadm : OMA_isAdm q = true := by
    simp only [OMA_isAdm, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff,
      decide_eq_true_eq, decide_eq_false_iff_not]
    refine ⟨h3, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h16
    exact ⟨⟨⟨⟨h16.1, h16.2.1⟩, h16.2.2.1⟩, h16.2.2.2.1⟩, h16.2.2.2.2⟩
  obtain ⟨k', u', e', v', m, hrow⟩ := OMA_all_ok q hlo hhi hadm
  simp only [OMA_checkRow, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    decide_eq_true_eq] at hrow
  obtain ⟨⟨⟨⟨hN', hu'⟩, hM'⟩, hv'⟩, hineq⟩ := hrow
  have ⟨hk_eq, hu_eq⟩ := OMA_pow2_mul_odd_eq hu hu' (hN.symm.trans hN')
  subst hk_eq
  subst hu_eq
  have hpow : 2 ^ e * v = 2 ^ e' * v' := by omega
  have ⟨he_eq, hv_eq⟩ := OMA_pow2_mul_odd_eq hv hv' hpow
  subst he_eq
  subst hv_eq
  rcases hineq with hvac | hok
  · omega
  · refine ⟨m, ?_⟩
    rw [OMA_evAcc_eq_card]
    exact hok

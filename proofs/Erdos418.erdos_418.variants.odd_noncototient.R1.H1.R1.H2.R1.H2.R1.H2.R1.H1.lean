import OMAReductions.R_Erdos418_erdos_418_variants_odd_noncototient_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib
-- Credit: @Qwert-ly

/-!
# Erdos 418 odd noncototient H1

Certified prime-pair check closing the stated reduction branch.
-/

namespace Erdos418PrimePairs

private theorem inRange {n s len : ℕ} (lo : s ≤ n) (hi : n < s + len) :
    n ∈ List.range' s len := by
  exact List.mem_range'.mpr ⟨n - s, by omega, by omega⟩

-- Below 49² every composite has a divisor in [2, 48] smaller than itself.
private def isPrimeBool (n : ℕ) : Bool :=
  decide (2 ≤ n ∧ n < 49 * 49) &&
    (List.range' 2 47).all (fun d => n % d != 0 || d == n)

private theorem isPrimeBool_spec (n : ℕ) :
    isPrimeBool n = true ↔ (2 ≤ n ∧ n < 49 * 49) ∧
      ∀ d ∈ List.range' 2 47, n % d ≠ 0 ∨ d = n := by
  simp only [isPrimeBool, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, bne_iff_ne, beq_iff_eq]

private theorem isPrimeBool_sound {n : ℕ} (h : isPrimeBool n = true) : Nat.Prime n := by
  obtain ⟨⟨h2, hbound⟩, test⟩ := (isPrimeBool_spec n).mp h
  have hs : n.sqrt < 49 := Nat.sqrt_lt.mpr hbound
  refine Nat.prime_def_le_sqrt.mpr ⟨h2, ?_⟩
  intro d hd hds hdvd
  have hlt : d < n := lt_of_le_of_lt hds (Nat.sqrt_lt_self h2)
  exact ((test d (inRange hd (by omega))).resolve_right hlt.ne) (Nat.mod_eq_zero_of_dvd hdvd)

private theorem isPrimeBool_complete {n : ℕ} (hn : n.Prime) (hb : n < 49 * 49) :
    isPrimeBool n = true := by
  refine (isPrimeBool_spec n).mpr ⟨⟨hn.two_le, hb⟩, ?_⟩
  intro d hd
  obtain ⟨i, _, hi⟩ := List.mem_range'.mp hd
  by_cases h : n % d = 0
  · exact Or.inr ((hn.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h)).resolve_left (by omega))
  · exact Or.inl h

private def triples : List (ℕ × ℕ × ℕ) :=
  [(601, 31, 1171), (607, 13, 1201), (613, 3, 1223), (617, 3, 1231),
   (619, 7, 1231), (631, 3, 1259), (641, 3, 1279), (643, 3, 1283),
   (647, 3, 1291), (653, 3, 1303), (659, 11, 1307), (661, 3, 1319),
   (673, 19, 1327), (677, 47, 1307), (683, 5, 1361), (691, 61, 1321),
   (701, 3, 1399), (709, 19, 1399), (719, 5, 1433), (727, 3, 1451),
   (733, 7, 1459), (739, 7, 1471), (743, 3, 1483), (751, 3, 1499),
   (757, 3, 1511), (761, 11, 1511), (769, 7, 1531), (773, 3, 1543),
   (787, 3, 1571), (797, 11, 1583), (809, 5, 1613), (811, 3, 1619),
   (821, 5, 1637), (823, 19, 1627), (827, 17, 1637), (829, 31, 1627),
   (839, 11, 1667), (853, 7, 1699), (857, 5, 1709), (859, 19, 1699),
   (863, 3, 1723), (877, 7, 1747), (881, 3, 1759), (883, 7, 1759),
   (887, 41, 1733), (907, 3, 1811), (911, 11, 1811), (919, 7, 1831),
   (929, 11, 1847), (937, 3, 1871), (941, 3, 1879), (947, 5, 1889),
   (953, 5, 1901), (967, 3, 1931), (971, 11, 1931), (977, 3, 1951),
   (983, 17, 1949), (991, 3, 1979), (997, 7, 1987), (1009, 7, 2011),
   (1013, 23, 2003), (1019, 11, 2027), (1021, 3, 2039), (1031, 23, 2039),
   (1033, 3, 2063), (1039, 61, 2017), (1049, 11, 2087), (1051, 3, 2099),
   (1061, 11, 2111), (1063, 13, 2113), (1069, 7, 2131), (1087, 13, 2161),
   (1091, 3, 2179), (1093, 7, 2179), (1097, 41, 2153), (1103, 3, 2203),
   (1109, 5, 2213), (1117, 13, 2221), (1123, 3, 2243), (1129, 7, 2251),
   (1151, 5, 2297), (1153, 13, 2293), (1163, 17, 2309), (1171, 3, 2339),
   (1181, 5, 2357), (1187, 3, 2371), (1193, 3, 2383)]

private def valid (t : ℕ × ℕ × ℕ) : Bool :=
  isPrimeBool t.2.1 && (isPrimeBool t.2.2 &&
    (t.2.1 != t.2.2 && (t.2.1 + t.2.2 == 2 * t.1)))

-- Filtering once checks all gaps between successive entries as well as both endpoints.
private theorem coverage :
    (List.range' 601 600).filter isPrimeBool = triples.map Prod.fst := by
  decide +kernel

private theorem checked : triples.all valid = true := by
  decide +kernel

private theorem primePair {p : ℕ} (hp : p.Prime) (lo : 601 ≤ p) (hi : p ≤ 1200) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * p := by
  have hm : p ∈ triples.map Prod.fst := by
    rw [← coverage]
    exact List.mem_filter.mpr ⟨inRange lo (by omega), isPrimeBool_complete hp (by omega)⟩
  obtain ⟨⟨a, q, r⟩, hmem, heq⟩ := List.mem_map.mp hm
  change a = p at heq
  subst a
  have ht := List.all_eq_true.mp checked (p, q, r) hmem
  simp only [valid, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at ht
  exact ⟨q, r, isPrimeBool_sound ht.1, isPrimeBool_sound ht.2.1, ht.2.2⟩

end Erdos418PrimePairs

open Erdos418PrimePairs in
theorem OMA.solution : OMA.R_Erdos418_erdos_418_variants_odd_noncototient_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro k p hlo hhi _ _ hp hkp _ excludeTwo _
  obtain ⟨q, r, hq, hr, hne, hsum⟩ := primePair hp (by omega) (by omega)
  exfalso
  apply excludeTwo q r 0 0 hq hr hne
  rw [pow_zero, pow_zero, one_mul, one_mul]
  omega

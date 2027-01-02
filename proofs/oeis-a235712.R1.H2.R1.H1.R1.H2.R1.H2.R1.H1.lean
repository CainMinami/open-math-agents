import OMAReductions.R_oeis_a235712_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-!
Only the primes q in (600, 1200] with q ≡ 4 (mod 5) can meet the hypotheses. For each
of these 19 primes we give an odd prime a ≤ q / 2 with jacobiSym (2^a + 1) q = -1.
Euler's criterion in the form `legendreSym.eq_pow` turns that into the finite kernel
check (2^a + 1)^((q - 1) / 2) % q = q - 1, which costs only Nat.pow and Nat.mod on
literals. For the other 101 numbers n ≡ 4 (mod 5) in [601, 1200] a proper divisor of n
is given, so none of them is a prime. Table and witnesses verified on paper by python.
-/

namespace Aux

/-- Pairs (q, a): prime q in (600, 1200] with q ≡ 4 (mod 5), a odd prime ≤ q / 2. -/
private def jrows : List (ℕ × ℕ) := [
  (619, 11), (659, 7), (709, 17), (719, 5), (739, 5),
  (769, 5), (809, 7), (829, 7), (839, 5), (859, 7),
  (919, 5), (929, 5), (1009, 5), (1019, 13), (1039, 7),
  (1049, 5), (1069, 5), (1109, 5), (1129, 5)
]

/-- Proper divisors of the composite numbers n ≡ 4 (mod 5) in [601, 1200]. -/
private def jwits : List (ℕ × ℕ) := [
  (604, 2), (609, 3), (614, 2), (624, 2), (629, 17), (634, 2),
  (639, 3), (644, 2), (649, 11), (654, 2), (664, 2), (669, 3),
  (674, 2), (679, 7), (684, 2), (689, 13), (694, 2), (699, 3),
  (704, 2), (714, 2), (724, 2), (729, 3), (734, 2), (744, 2),
  (749, 7), (754, 2), (759, 3), (764, 2), (774, 2), (779, 19),
  (784, 2), (789, 3), (794, 2), (799, 17), (804, 2), (814, 2),
  (819, 3), (824, 2), (834, 2), (844, 2), (849, 3), (854, 2),
  (864, 2), (869, 11), (874, 2), (879, 3), (884, 2), (889, 7),
  (894, 2), (899, 29), (904, 2), (909, 3), (914, 2), (924, 2),
  (934, 2), (939, 3), (944, 2), (949, 13), (954, 2), (959, 7),
  (964, 2), (969, 3), (974, 2), (979, 11), (984, 2), (989, 23),
  (994, 2), (999, 3), (1004, 2), (1014, 2), (1024, 2), (1029, 3),
  (1034, 2), (1044, 2), (1054, 2), (1059, 3), (1064, 2), (1074, 2),
  (1079, 13), (1084, 2), (1089, 3), (1094, 2), (1099, 7), (1104, 2),
  (1114, 2), (1119, 3), (1124, 2), (1134, 2), (1139, 17), (1144, 2),
  (1149, 3), (1154, 2), (1159, 19), (1164, 2), (1169, 7), (1174, 2),
  (1179, 3), (1184, 2), (1189, 29), (1194, 2), (1199, 11)
]

private def jwitsN : List ℕ := [
  604, 609, 614, 624, 629, 634, 639, 644, 649, 654,
  664, 669, 674, 679, 684, 689, 694, 699, 704, 714,
  724, 729, 734, 744, 749, 754, 759, 764, 774, 779,
  784, 789, 794, 799, 804, 814, 819, 824, 834, 844,
  849, 854, 864, 869, 874, 879, 884, 889, 894, 899,
  904, 909, 914, 924, 934, 939, 944, 949, 954, 959,
  964, 969, 974, 979, 984, 989, 994, 999, 1004, 1014,
  1024, 1029, 1034, 1044, 1054, 1059, 1064, 1074, 1079, 1084,
  1089, 1094, 1099, 1104, 1114, 1119, 1124, 1134, 1139, 1144,
  1149, 1154, 1159, 1164, 1169, 1174, 1179, 1184, 1189, 1194,
  1199
]

private def jwitOk (p : ℕ × ℕ) : Bool :=
  decide (2 ≤ p.2 ∧ p.2 < p.1) && decide (p.2 ∣ p.1)

private lemma not_prime_of_wit {n d : ℕ} (h2 : 2 ≤ d) (hlt : d < n) (h : d ∣ n) :
    ¬ n.Prime := by
  intro hp
  rcases hp.eq_one_or_self_of_dvd d h with h1 | h1 <;> omega

private def jrowOk (p : ℕ × ℕ) : Bool :=
  decide (0 < p.2 ∧ p.2 % 2 = 1 ∧ p.2 ≤ p.1 / 2 ∧ p.2.Prime ∧
    (2 ^ p.2 + 1) ^ ((p.1 - 1) / 2) % p.1 = p.1 - 1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem jrows_ok : jrows.all jrowOk = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem jwits_ok : jwits.all jwitOk = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem jwitsN_eq : jwitsN = jwits.map Prod.fst := by decide +kernel

private def coverB (k : ℕ) : Bool :=
  decide ((604 + 5 * k) ∈ jrows.map Prod.fst) || decide ((604 + 5 * k) ∈ jwitsN)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem cover : (List.range 120).all coverB = true := by
  decide +kernel

/-- In `ZMod q` with `q > 1`, `-1` is the cast of `q - 1`. -/
private lemma neg_one_eq_natCast {q : ℕ} (hq : 1 < q) :
    (-1 : ZMod q) = ((q - 1 : ℕ) : ZMod q) := by
  rw [Nat.cast_sub (by omega : 1 ≤ q), ZMod.natCast_self, zero_sub, Nat.cast_one]

/-- A natural number below `q - 1` is not `-1` in `ZMod q` (for `q > 2`). -/
private lemma natCast_ne_neg_one {q : ℕ} (hq2 : 2 < q) {v : ℕ} (hv : v < q - 1) :
    ((v : ℕ) : ZMod q) ≠ -1 := by
  intro h
  rw [neg_one_eq_natCast (by omega : 1 < q), ZMod.natCast_eq_natCast_iff'] at h
  rw [Nat.mod_eq_of_lt (by omega : v < q), Nat.mod_eq_of_lt (by omega : q - 1 < q)] at h
  omega

/-- Euler's criterion: if `x ^ ((q - 1) / 2) ≡ -1 (mod q)` for an odd prime `q`, then
`jacobiSym x q = -1`. -/
private lemma jacobiSym_eq_neg_one_of_pow_mod {q x : ℕ} (hq : q.Prime) (hq2 : 2 < q)
    (h : x ^ ((q - 1) / 2) % q = q - 1) : jacobiSym (x : ℤ) q = -1 := by
  have : Fact q.Prime := ⟨hq⟩
  have hexp : q / 2 = (q - 1) / 2 := by
    obtain ⟨k, hk⟩ := hq.odd_of_ne_two (by omega : q ≠ 2)
    omega
  have hpow : (x : ZMod q) ^ (q / 2) = (-1 : ZMod q) := by
    rw [hexp, ← Nat.cast_pow, neg_one_eq_natCast (by omega : 1 < q),
      ZMod.natCast_eq_natCast_iff']
    rw [h, Nat.mod_eq_of_lt (by omega : q - 1 < q)]
  have hleg : (legendreSym q (x : ℤ) : ZMod q) = -1 := by
    rw [legendreSym.eq_pow, Int.cast_natCast]
    exact hpow
  rcases jacobiSym.trichotomy (x : ℤ) q with h0 | h1 | hm
  · exfalso
    rw [← jacobiSym.legendreSym.to_jacobiSym] at h0
    rw [h0, Int.cast_zero] at hleg
    exact natCast_ne_neg_one hq2 (v := 0) (by omega) (by simpa using hleg)
  · exfalso
    rw [← jacobiSym.legendreSym.to_jacobiSym] at h1
    rw [h1, Int.cast_one] at hleg
    exact natCast_ne_neg_one hq2 (v := 1) (by omega) (by simpa using hleg)
  · exact hm

/-- The same for `x = 2 ^ a + 1`, in the exact shape the statement uses. -/
private lemma jacobiSym_two_pow_add_one {q a : ℕ} (hq : q.Prime) (hq2 : 2 < q)
    (h : (2 ^ a + 1) ^ ((q - 1) / 2) % q = q - 1) :
    jacobiSym ((2 : ℤ) ^ a + 1) q = -1 := by
  have h1 := jacobiSym_eq_neg_one_of_pow_mod hq hq2 h
  have hcast : ((2 ^ a + 1 : ℕ) : ℤ) = (2 : ℤ) ^ a + 1 := by
    push_cast
    ring
  rwa [hcast] at h1

end Aux

theorem OMA.solution :
    OMA.R_oeis_a235712_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro q hlo hle hq h7 h5 hsq2 hsq33 hsq129 hq6
  have hq2 : 2 < q := by omega
  have hq5 : q = 5 * (q / 5) + 4 := by
    have h := Nat.div_add_mod q 5
    rw [h5] at h
    omega
  have hk : q / 5 - 120 ∈ List.range 120 := List.mem_range.mpr (by omega)
  have hcov : Aux.coverB (q / 5 - 120) = true :=
    List.all_eq_true.mp Aux.cover (q / 5 - 120) hk
  unfold Aux.coverB at hcov
  have hqeq : 604 + 5 * (q / 5 - 120) = q := by omega
  rw [hqeq] at hcov
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hcov
  rcases hcov with hmem | hw
  · obtain ⟨p, hp, hp'⟩ := List.mem_map.mp hmem
    have hq1 : p.1 = q := hp'
    have hok := List.all_eq_true.mp Aux.jrows_ok p hp
    unfold Aux.jrowOk at hok
    simp only [decide_eq_true_eq] at hok
    obtain ⟨hp2pos, hp2odd, hp2le, hp2prime, hpmod⟩ := hok
    rw [hq1] at hp2le hpmod
    refine ⟨p.2, Nat.odd_iff.mpr hp2odd, hp2le, Or.inl ⟨hp2prime, ?_⟩⟩
    exact Aux.jacobiSym_two_pow_add_one hq hq2 hpmod
  · have hw' : q ∈ Aux.jwits.map Prod.fst := by
      rw [← Aux.jwitsN_eq]
      exact hw
    obtain ⟨w, hw1, hw2⟩ := List.mem_map.mp hw'
    have hok := List.all_eq_true.mp Aux.jwits_ok w hw1
    unfold Aux.jwitOk at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨hd2, hdlt⟩, hdvd0⟩ := hok
    have hdlt' : w.2 < q := by rw [← hw2]; exact hdlt
    have hdvd : w.2 ∣ q := by rw [← hw2]; exact hdvd0
    exact absurd hq (Aux.not_prime_of_wit hd2 hdlt' hdvd)

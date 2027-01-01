import OMAReductions.R_oeis_a235709_R1_H2_R1_H4_R1_H2_R1_H2_R1

/-!
Exactly 29 primes p in (2000, 4000] satisfy the given congruences. For each of them the table
lists a prime q <= 19 and a square root x of 2^q - 1 modulo p. One kernel check verifies the
table; a second one shows that every number in the band which satisfies the congruences and has
no prime factor up to 61 is in the table.
-/

namespace AuxN235709

/-- Triples (p, q, x) with x^2 = 2^q - 1 modulo p. -/
def tab : List (ℕ × ℕ × ℕ) :=
  [(2143, 7, 409), (2179, 7, 977), (2251, 7, 707), (2309, 11, 66), (2393, 7, 772),
   (2441, 13, 387), (2621, 7, 154), (2671, 13, 789), (2693, 7, 1009), (2767, 11, 546),
   (2789, 7, 54), (2957, 7, 1142), (3041, 7, 1042), (3187, 7, 415), (3259, 19, 507),
   (3271, 7, 624), (3319, 13, 1020), (3511, 11, 835), (3533, 7, 938), (3617, 7, 366),
   (3691, 11, 765), (3701, 7, 426), (3739, 7, 825), (3797, 17, 131), (3823, 11, 210),
   (3881, 7, 793), (3907, 7, 1758), (3931, 17, 499), (3989, 7, 228)]

theorem tab_ok : ∀ t ∈ tab, t.2.1 ∈ [7, 11, 13, 17, 19] ∧ (2 ^ t.2.1 - 1) % t.1 ≠ 0 ∧
    t.2.2 ^ 2 % t.1 = (2 ^ t.2.1 - 1) % t.1 := by
  decide +kernel

def small : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61]

theorem check : ∀ p ∈ List.range' 2001 2000, (∀ d ∈ small, p % d ≠ 0) →
    (p % 12 = 5 ∨ p % 12 = 7) →
    ((p % 4 = 1 ∧ p % 7 ∈ ({3, 5, 6} : Finset ℕ)) ∨
      (p % 4 = 3 ∧ p % 7 ∈ ({1, 2, 4} : Finset ℕ))) →
    ((p % 4 = 1 ∧ p % 31 ∈ ({3, 6, 11, 12, 13, 15, 17, 21, 22, 23, 24, 26, 27, 29, 30} :
        Finset ℕ)) ∨
      (p % 4 = 3 ∧ p % 31 ∈ ({1, 2, 4, 5, 7, 8, 9, 10, 14, 16, 18, 19, 20, 25, 28} :
        Finset ℕ))) →
    p ∈ tab.map Prod.fst := by
  decide +kernel

theorem solve (p : ℕ) (h2000 : 2000 < p) (h4000 : p ≤ 4000) (hp : p.Prime)
    (h12 : p % 12 = 5 ∨ p % 12 = 7)
    (h7 : ((p % 4 = 1 ∧ p % 7 ∈ ({3, 5, 6} : Finset ℕ)) ∨
      (p % 4 = 3 ∧ p % 7 ∈ ({1, 2, 4} : Finset ℕ))))
    (h31 : ((p % 4 = 1 ∧ p % 31 ∈ ({3, 6, 11, 12, 13, 15, 17, 21, 22, 23, 24, 26, 27, 29, 30} :
        Finset ℕ)) ∨
      (p % 4 = 3 ∧ p % 31 ∈ ({1, 2, 4, 5, 7, 8, 9, 10, 14, 16, 18, 19, 20, 25, 28} :
        Finset ℕ)))) :
    ∃ q : ℕ, Nat.Prime q ∧ q < p ∧
      OMA.S_oeis_a235709.IsQuadraticResidue (2 ^ q - 1) p := by
  have hm : p ∈ List.range' 2001 2000 := List.mem_range'_1.mpr (by omega)
  have hs : ∀ d ∈ small, p % d ≠ 0 := by
    intro d hd h0
    have hb : ∀ d ∈ small, 2 ≤ d ∧ d ≤ 61 := by decide
    have := hb d hd
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
  obtain ⟨⟨a, q, x⟩, ht, rfl⟩ := List.mem_map.mp (check p hm hs h12 h7 h31)
  obtain ⟨hq, hnz, hmod⟩ := tab_ok _ ht
  have hq' : ∀ q ∈ [7, 11, 13, 17, 19], Nat.Prime q ∧ q < 2000 := by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num
  refine ⟨q, (hq' q hq).1, lt_trans (hq' q hq).2 h2000, ?_, x, hmod⟩
  intro hdvd
  exact hnz (Nat.dvd_iff_mod_eq_zero.mp hdvd)

end AuxN235709

theorem OMA.solution : OMA.R_oeis_a235709_R1_H2_R1_H4_R1_H2_R1_H2_R1.H1 := by
  intro p h2000 h4000 hp h12 h7 h31
  exact AuxN235709.solve p h2000 h4000 hp h12 h7 h31

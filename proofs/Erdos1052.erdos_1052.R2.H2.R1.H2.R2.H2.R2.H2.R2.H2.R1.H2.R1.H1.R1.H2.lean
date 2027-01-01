import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R2_H2_R2_H2_R1_H2_R1_H1_R1
import Mathlib

/- Nothing meets all the conditions for 450 < q ≤ 600 with q ≡ 5 (mod 12): such a prime q is
one of 461, 509, 521, 557, 569, 593. For q = 557, 9 ∣ 558 = q + 1 ∣ q^e + 1 (e odd); but
comparing the power of 3 in the product equation gives 1 + q^e has 3-adic valuation exactly 1:
3 ∤ 1 + 2^a (a even), 3 ∤ 1 + p and 3 ∤ p for p ∈ S, p ≠ 3 (p % 3 ≠ 2), 3 ∤ q^e (q prime,
q > 450), and ∏_{p∈S} p has valuation 1 because 3 ∈ S. For each other q an odd prime
r ≡ 2 (mod 3) divides q + 1 (11, 5, 29, 5, 11), hence q^e + 1, hence the right side of the
product equation; as r ∤ 2^a q^e, r divides ∏_{p∈S} p, so r ∈ S, against p % 3 ≠ 2. Thus no
(a, S) exists and V = 0 works. -/

namespace ErdosAux

private theorem dvd_pow_add_one_of_dvd_add {q e r : ℕ} (he : Odd e) (h : r ∣ q + 1) :
    r ∣ q ^ e + 1 :=
  dvd_trans h (by simpa using Odd.nat_add_dvd_pow_add_pow q 1 he)

private theorem mem_S_of_dvd {a q e r : ℕ} {S : Finset ℕ}
    (hrp : r.Prime) (hr2 : r ≠ 2) (hqr : ¬ r ∣ q)
    (hprime : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * q ^ e)
    (hprod : (1 + 2 ^ a) * (1 + q ^ e) * (∏ p ∈ S, (1 + p)) =
      (2 ^ (a + 1) * q ^ e) * (∏ p ∈ S, p))
    (hr : r ∣ q ^ e + 1) : r ∈ S := by
  have h1 : r ∣ (1 + q ^ e) * ((1 + 2 ^ a) * ∏ p ∈ S, (1 + p)) :=
    Dvd.dvd.mul_right (by rw [Nat.add_comm]; exact hr) _
  have h2 : (1 + q ^ e) * ((1 + 2 ^ a) * ∏ p ∈ S, (1 + p)) =
      (2 ^ (a + 1) * q ^ e) * (∏ p ∈ S, p) := by rw [← hprod]; ring
  have h3 : r ∣ (2 ^ (a + 1) * q ^ e) * (∏ p ∈ S, p) := h2 ▸ h1
  rcases hrp.dvd_mul.mp h3 with h4 | h4
  · rcases hrp.dvd_mul.mp h4 with h5 | h5
    · have hd : r ∣ 2 := hrp.dvd_of_dvd_pow h5
      have hle : r ≤ 2 := Nat.le_of_dvd (by norm_num) hd
      exact absurd (by have := hrp.two_le; omega) hr2
    · exact absurd (hrp.dvd_of_dvd_pow h5) hqr
  · have h4' : r ∣ S.prod id := h4
    obtain ⟨p, hpS, hpr⟩ := (hrp.prime.dvd_finsetProd_iff id).mp h4'
    have hpe : p.Prime := (hprime p hpS).1
    have hpr' : r = p := (Nat.prime_dvd_prime_iff_eq hrp hpe).mp hpr
    exact hpr' ▸ hpS

private theorem no_S {a q e : ℕ} {S : Finset ℕ}
    (haeven : Even a)
    (h3 : 3 ∈ S) (hprime : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * q ^ e)
    (hnot2 : ∀ p ∈ S, p % 3 ≠ 2)
    (hprod : (1 + 2 ^ a) * (1 + q ^ e) * (∏ p ∈ S, (1 + p)) =
      (2 ^ (a + 1) * q ^ e) * (∏ p ∈ S, p))
    (hq6 : q = 461 ∨ q = 509 ∨ q = 521 ∨ q = 557 ∨ q = 569 ∨ q = 593)
    (he : Odd e) : False := by
  rcases hq6 with rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd (hnot2 11 (mem_S_of_dvd (a := a) (q := 461) (e := e)
      (r := 11) (S := S) (by norm_num) (by norm_num) (by norm_num) hprime hprod
      (dvd_pow_add_one_of_dvd_add he (by norm_num)))) (by decide)
  · exact absurd (hnot2 5 (mem_S_of_dvd (a := a) (q := 509) (e := e)
      (r := 5) (S := S) (by norm_num) (by norm_num) (by norm_num) hprime hprod
      (dvd_pow_add_one_of_dvd_add he (by norm_num)))) (by decide)
  · exact absurd (hnot2 29 (mem_S_of_dvd (a := a) (q := 521) (e := e)
      (r := 29) (S := S) (by norm_num) (by norm_num) (by norm_num) hprime hprod
      (dvd_pow_add_one_of_dvd_add he (by norm_num)))) (by decide)
  · -- q = 557: 9 ∣ 558 ∣ 557^e + 1, but the power of 3 in 1 + 557^e is 1
    have h9 : (9 : ℕ) ∣ 1 + 557 ^ e := by
      have h := dvd_pow_add_one_of_dvd_add (q := 557) (e := e) (r := 9) he
        (by norm_num : (9 : ℕ) ∣ 557 + 1)
      simpa [Nat.add_comm] using h
    have hP3 : (∏ p ∈ S, p) = 3 * (S.erase 3).prod id := by
      have := Finset.mul_prod_erase S (id : ℕ → ℕ) h3
      simpa using this.symm
    have h3P' : ¬ (3 : ℕ) ∣ (S.erase 3).prod id := by
      intro hd
      obtain ⟨p, hpS, hpd⟩ := (Nat.prime_three.prime.dvd_finsetProd_iff id).mp hd
      have hpe : p.Prime := (hprime p (Finset.mem_of_mem_erase hpS)).1
      have hpeq : p = 3 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hpe).mp hpd).symm
      exact (Finset.mem_erase.mp hpS).1 hpeq
    have hLHS : (9 : ℕ) ∣ (1 + 2 ^ a) * (1 + 557 ^ e) * (∏ p ∈ S, (1 + p)) := by
      have h' : (9 : ℕ) ∣ (1 + 557 ^ e) * ((1 + 2 ^ a) * ∏ p ∈ S, (1 + p)) :=
        Dvd.dvd.mul_right h9 _
      have heq : (1 + 557 ^ e) * ((1 + 2 ^ a) * ∏ p ∈ S, (1 + p)) =
          (1 + 2 ^ a) * (1 + 557 ^ e) * (∏ p ∈ S, (1 + p)) := by ring
      rwa [heq] at h'
    rw [hprod, hP3] at hLHS
    have hW : (3 : ℕ) ∣ 2 ^ (a + 1) * 557 ^ e * (S.erase 3).prod id := by
      have hrw : 2 ^ (a + 1) * 557 ^ e * (3 * (S.erase 3).prod id) =
          3 * (2 ^ (a + 1) * 557 ^ e * (S.erase 3).prod id) := by ring
      rw [hrw] at hLHS
      have h9' : (3 * 3) ∣ 3 * (2 ^ (a + 1) * 557 ^ e * (S.erase 3).prod id) := by
        simpa using hLHS
      exact (mul_dvd_mul_iff_left (by norm_num : (3 : ℕ) ≠ 0)).mp h9'
    have h1 : ¬ (3 : ℕ) ∣ 2 ^ (a + 1) := by
      intro hd
      have hd2 : (3 : ℕ) ∣ 2 := Nat.prime_three.dvd_of_dvd_pow hd
      norm_num at hd2
    have h2 : ¬ (3 : ℕ) ∣ 557 ^ e := by
      intro hd
      have hd2 : (3 : ℕ) ∣ 557 := Nat.prime_three.dvd_of_dvd_pow hd
      norm_num at hd2
    rcases Nat.prime_three.dvd_mul.mp hW with h | h
    · rcases Nat.prime_three.dvd_mul.mp h with h' | h'
      · exact h1 h'
      · exact h2 h'
    · exact h3P' h
  · exact absurd (hnot2 5 (mem_S_of_dvd (a := a) (q := 569) (e := e)
      (r := 5) (S := S) (by norm_num) (by norm_num) (by norm_num) hprime hprod
      (dvd_pow_add_one_of_dvd_add he (by norm_num)))) (by decide)
  · exact absurd (hnot2 11 (mem_S_of_dvd (a := a) (q := 593) (e := e)
      (r := 11) (S := S) (by norm_num) (by norm_num) (by norm_num) hprime hprod
      (dvd_pow_add_one_of_dvd_add he (by norm_num)))) (by decide)

end ErdosAux

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R2_H2_R2_H2_R1_H2_R1_H1_R1.H2 := by
  intro q e hlo hhi hq hq12 he2 heodd
  refine ⟨0, ?_⟩
  intro a S ha hcard haeven hdvdq hsub h3 hprime hnot2 hprod hv3 p hpS hp12
  exfalso
  have hq6 : q = 461 ∨ q = 509 ∨ q = 521 ∨ q = 557 ∨ q = 569 ∨ q = 593 := by
    obtain ⟨k, hqk⟩ : ∃ k, q = 12 * k + 5 := ⟨q / 12, by omega⟩
    subst hqk
    have hk1 : 38 ≤ k := by omega
    have hk2 : k ≤ 49 := by omega
    interval_cases k
    · left; rfl
    · exact absurd hq (by norm_num)
    · exact absurd hq (by norm_num)
    · exact absurd hq (by norm_num)
    · right; left; rfl
    · right; right; left; rfl
    · exact absurd hq (by norm_num)
    · exact absurd hq (by norm_num)
    · right; right; right; left; rfl
    · right; right; right; right; left; rfl
    · exact absurd hq (by norm_num)
    · right; right; right; right; right; rfl
  exact ErdosAux.no_S (a := a) (q := q) (e := e) (S := S) haeven h3
    hprime hnot2 hprod hq6 heodd

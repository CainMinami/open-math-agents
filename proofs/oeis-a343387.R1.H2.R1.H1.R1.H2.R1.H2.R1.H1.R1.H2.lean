import OMAReductions.R_oeis_a343387_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-! A343387. Propagation of the odd residue condition. -/

namespace NormResidueB

def good (n : ℕ) := n%8 = 1 ∨ n%8 = 3

lemma odd {n : ℕ} (h : good n) : n % 2 = 1 := by unfold good at h; omega

lemma cancel {a b : ℕ} (h : good (a*b)) (ha : good a) : good b := by
  unfold good at *
  rw [Nat.mul_mod] at h
  rcases ha with e|e <;> rw [e] at h <;> omega

lemma factors (N : ℕ) (h : good N)
    (cut : ∀ p : ℕ, p.Prime → p ∣ N → p^2 ≤ N → good p) :
    ∀ p : ℕ, p.Prime → p ∣ N → good p := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro p hp hd
    have hN := odd h
    by_cases big : p^2 ≤ N
    · exact cut p hp hd big
    obtain ⟨d,rfl⟩ := hd
    have dp : d < p := by
      by_contra! hd
      exact big (by nlinarith)
    by_cases ed : d = 1
    · simpa [ed] using h
    have hpos : 0 < d := Nat.pos_of_mul_pos_left (show 0 < p*d by omega)
    obtain ⟨q,hq,eq⟩ := Nat.exists_prime_and_dvd ed
    have small := Nat.le_of_dvd hpos eq
    have hdq : q ∣ p*d := dvd_mul_of_dvd_right eq _
    have hqg := cut q hq hdq (by nlinarith)
    obtain ⟨e,ee⟩ := eq
    have ne : p*d = q*(p*e) := by rw [ee]; ring
    have below : p*e < p*d := by
      have m := Nat.mul_le_mul_right (p*e) hq.two_le
      rw [← ne] at m
      omega
    rw [ne] at h
    apply ih (p*e) below (cancel h hqg) _ p hp (dvd_mul_right _ _)
    intro l hl hle hsq
    exact cut l hl (by rw [ne]; exact dvd_mul_of_dvd_right hle _) (by omega)

theorem cutoff : OMA.R_oeis_a343387_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro N h hn
  apply factors N h
  intro p hp hd hs
  have hpodd : p % 2 = 1 := by
    by_contra! he
    have h2 : 2 ∣ p := by omega
    have := h2.trans hd
    have ho := odd (n:=N) h
    omega
  have e : ¬(p%8=5 ∨ p%8=7) := fun bad => hn p hp hs bad hd
  unfold good
  omega

end NormResidueB

theorem OMA.solution : OMA.R_oeis_a343387_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := NormResidueB.cutoff

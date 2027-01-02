import OMAReductions.R_oeis_a069748_R1_H1_R1_H3_R2_H2_R1_H2_R1
import Mathlib

open OMA.R_oeis_a069748_R1_H1_R1_H3_R2
open OMA.R_oeis_a069748_R1_H1_R1_H3_R2_H2_R1

private theorem lead {R : ℕ → ℕ → ℕ} (rz : ∀ n, R n 0 = 0)
    (rs : ∀ n i, R n (i+1) = 10 * R n i + n / 10^i % 10)
    {n d : ℕ} (h : n%10000 = 7) (hd : 4 ≤ d) :
    7*10^(d+1) ≤ 10*(10*R n d) ∧
    10000*(10*R n d+10) ≤ 7001*10^(d+1) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hd
  have hf : R n 4 = 7000 := by
    rw [← reader_mod rz rs n 4, show n%10^4 = 7 from h]
    norm_num [rs,rz]
  rw [reader_split rz rs,hf,pow_succ,pow_add]
  have := reader_bound rz rs (n/10^4) k
  norm_num at *
  omega

private theorem advance {x w i : ℕ} (hw : 0 < w) (hw' : w%10 = 0) (hx : x%10 = 7) :
    (x + w*i)^3 / w % 10 = (x^3 / w + 7*i)%10 := by
  rw [show (x+w*i)^3 = x^3 + w*(3*x^2*i+w*(3*x*i^2+w*i^3)) by ring,
    Nat.add_mul_div_left _ _ hw]
  simp only [Nat.add_mod,Nat.mul_mod,Nat.pow_mod,Nat.mod_mod,hx,hw',zero_mul,
    Nat.zero_mod,add_zero]

private theorem low {n d : ℕ} (hn : n%10 = 7) (hd : 4 ≤ d) :
    n^3/10^d%10 = ((n%10^d)^3/10^d+7*(n/10^d%10))%10 := by
  have hw : 10 ∣ (10:ℕ)^d := dvd_pow_self _ (by omega)
  have hr : n%10^d%10=7 := (Nat.mod_mod_of_dvd _ hw).trans hn
  have eq : (n%10^(d+1))^3/10^d%10 = n^3/10^d%10 := by
    rw [← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self (n^3),← pow_succ,
      ← Nat.pow_mod]
  rw [← eq,pow_succ 10 d,Nat.mod_mul]
  exact advance (by positivity) (Nat.mod_eq_zero_of_dvd hw) hr

theorem OMA.solution : OMA.R_oeis_a069748_R1_H1_R1_H3_R2_H2_R1_H2_R1.H2 := by
  intro R rz rs n N hn len pal cp test d hd hN
  have hn' : n%10 = 7 := by omega
  have cl := width hn' pal
  rw [len] at cl
  have w := reader_window rz rs pal cp len cl (show d+1 ≤ N by omega)
  rw [rs n d,rs (n^3) d,low hn' hd] at w
  have he : R ((n%10^d)^3) d = R (n^3) d := by
    rw [← reader_mod rz rs ((n%10^d)^3),← Nat.pow_mod,reader_mod rz rs]
  dsimp only [test]
  rw [reader_mod rz rs n d,he]
  exact ⟨(lead rz rs hn hd).1,(lead rz rs hn hd).2,Nat.mod_lt _ (by decide),w⟩


import OMAReductions.R_OeisA1157_conjecture_R1_H1_R1_H2_R1_H1_R1
import Mathlib
open Finset
namespace OddRatio1157

lemma cancel (a b m n : ℕ) (ha : 0 < a) (cop : a.Coprime b)
    (e : m*b = n*a) : ∃ c : ℕ, m = a*c ∧ n = b*c := by
  have dv : a ∣ m*b := by rw [e]; exact dvd_mul_left a n
  obtain ⟨c,rfl⟩ := cop.dvd_of_dvd_mul_right dv
  refine ⟨c,rfl,?_⟩
  apply Nat.mul_left_cancel ha
  rw [mul_comm a n, ← e]
  ring

lemma scale (r p m n d : ℕ) (hp : p.Prime) (dv : d ∣ (p^r)^m - 1) :
    (1 - 1 / (p:ℚ)^(r*m)) * ((p:ℚ)^r)^(max m n) =
      (d:ℚ)*((((p^r)^m - 1)/d:ℕ):ℚ)*((p:ℚ)^r)^(n-m) := by
  have h : 1 ≤ (p^r)^m := Nat.one_le_pow m _ (pow_pos hp.pos _)
  have pp := hp.pos
  rw [show max m n = m + (n-m) by omega, pow_add, pow_mul, ← mul_assoc,
    ← Nat.cast_mul,Nat.mul_div_cancel' dv, Nat.cast_sub h]
  push_cast
  have nz : ((p:ℚ)^r)^m ≠ 0 := by positivity
  rw [sub_mul,one_mul,div_mul_cancel₀ _ nz]

lemma cofactor : OMA.R_OeisA1157_conjecture_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro r hr s hs u v hu hv e
  let D := fun p : ℕ => Nat.gcd ((p^r)^(u p)-1) ((p^r)^(v p)-1)
  let P := fun w : ℕ → ℕ => ∏ p ∈ s, (((p^r)^(w p)-1) / D p)
  let A := fun w z : ℕ → ℕ => ∏ p ∈ s, (p^r)^(w p-z p)
  have pos (w z) : 0 < A w z :=
    prod_pos fun p h => pow_pos (pow_pos (hs p h).pos _) _
  have cop : (A u v).Coprime (A v u) := by
    refine Nat.coprime_prod_left_iff.mpr ?_
    intro p mp
    refine Nat.coprime_prod_right_iff.mpr ?_
    intro q mq
    by_cases h : p = q
    · subst q
      rcases le_total (u p) (v p) with l|l <;> simp [Nat.sub_eq_zero_of_le l]
    · exact (((Nat.coprime_primes (hs p mp) (hs q mq)).mpr h).pow _ _).pow _ _
  let K := ∏ p ∈ s, ((p:ℚ)^r)^(max (u p) (v p))
  have aux (w z : ℕ → ℕ) (dv : ∀ p ∈ s, D p ∣ (p^r)^(w p)-1)
      (mm : ∀ p, max (u p) (v p) = max (w p) (z p)) :
      (∏ p ∈ s, (1 - 1 / (p : ℚ) ^ (r * w p))) * K =
        ((∏ p ∈ s, D p : ℕ):ℚ) * (P w * A z w : ℕ) := by
    unfold K P A
    simp only [Nat.cast_mul, Nat.cast_prod]
    rw [← prod_mul_distrib, ← prod_mul_distrib, ← prod_mul_distrib]
    apply prod_congr rfl
    intro p m
    rw [mm, ← mul_assoc, Nat.cast_pow, Nat.cast_pow]
    exact scale r p (w p) (z p) (D p) (hs p m) (dv p m)
  have e' := (aux u v (fun _ _ => Nat.gcd_dvd_left _ _) (fun _ => rfl)).symm.trans
    ((congrArg (· * K) e).trans (aux v u (fun _ _ => Nat.gcd_dvd_right _ _) (fun _ => max_comm _ _)))
  have pd : 0 < ∏ p ∈ s, D p := by
    apply prod_pos
    intro p m
    have h := one_lt_pow₀ (one_lt_pow₀ (hs p m).one_lt (by omega : r ≠ 0))
      (by have := hu p m; omega : u p ≠ 0)
    exact Nat.gcd_pos_of_pos_left _ (by omega)
  have eq : P u*A v u = P v*A u v := by
    exact_mod_cast mul_left_cancel₀ (show (↑(∏ p ∈ s, D p):ℚ) ≠ 0 by positivity) e'
  exact cancel _ _ _ _ (pos u v) cop eq

end OddRatio1157

theorem OMA.solution : OMA.R_OeisA1157_conjecture_R1_H1_R1_H2_R1_H1_R1.H3 := OddRatio1157.cofactor

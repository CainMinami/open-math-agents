import OMAReductions.R_oeis_a257938_R1_H1_R1

/-!
Write the first two primes as a+d and a+e with a the negative of the
shift. Avoid all small prime obstructions simultaneously. In a box of
side lengths X and X^3 the composite prime powers among a+d*e cost
at most sqrt(M) times a logarithmic factor per row, where M is of
order X^4 for fixed a. Thus a sublinear average per row can suffice.
-/

namespace OMA.R_oeis_a257938_R1_H1_R1_H1_R1

open Finset ArithmeticFunction

def H1 : Prop :=
  ∀ a : ℕ, ∀ z : ℕ, ∃ t : ℕ, ∀ p : ℕ, p.Prime → p ≤ z →
      ¬p ∣ (a+t)*(a+t*t)

def H2 : Prop :=
  ∀ m : ℕ, ((Icc 1 m).filter (fun x => IsPrimePow x ∧ ¬ x.Prime)).card ≤
    Nat.sqrt m * Nat.log 2 m

def H3 : Prop :=
  ∀ (a d M : ℕ) (E : Finset ℕ), 0 < a → 0 < d →
    (∀ e ∈ E, a+d*e ≤ M) → (∀ e ∈ E, ¬ (a+d*e).Prime) →
    (∑ e ∈ E, vonMangoldt (a+d*e)) ≤
      (((Icc 1 M).filter fun x => IsPrimePow x ∧ ¬ x.Prime).card : ℝ) * Real.log M

def H4 : Prop :=
  ∀ a : ℕ, 0 < a → (∀ z : ℕ, ∃ t : ℕ, ∀ p : ℕ, p.Prime → p ≤ z →
      ¬p ∣ (a+t)*(a+t*t)) →
  ∀ B : ℕ, ∃ X : ℕ, B < X ∧
  let D := (Ioc X (2*X)).filter fun d => (a+d).Prime
  let E := (Ioc (X^3) (2*X^3)).filter fun e => (a+e).Prime
  let M := a + (2*X)*(2*X^3)
  (X : ℝ) * ((M.sqrt * Nat.log 2 M : ℕ) : ℝ) * Real.log M <
    ∑ d ∈ D, ∑ e ∈ E, vonMangoldt (a+d*e)

set_option maxHeartbeats 900000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a257938_R1_H1_R1.H1 := by
  intro wheel powers row grow m hm hn B
  let a := (-m).toNat
  have ha : 0 < a := by omega
  obtain ⟨X,hX,hg⟩ := grow a ha (wheel a) (B+2)
  let D := (Ioc X (2*X)).filter fun d => (a+d).Prime
  let E := (Ioc (X^3) (2*X^3)).filter fun e => (a+e).Prime
  let M := a + (2*X)*(2*X^3)
  have hgap : 2*X < X^3 := by
    have hsq : 2 < X^2 := by nlinarith
    rw [pow_succ]
    exact Nat.mul_lt_mul_of_pos_right hsq (by omega)
  have hd (d) (h : d ∈ D) := mem_Ioc.mp (mem_filter.mp h).1
  have he (e) (h : e ∈ E) := mem_Ioc.mp (mem_filter.mp h).1
  have hb (d) (h : d ∈ D) (e) (g : e ∈ E) : a+d*e ≤ M :=
    Nat.add_le_add_left (Nat.mul_le_mul (hd d h).2 (he e g).2) _
  have good : ∃ d ∈ D, ∃ e ∈ E, (a+d*e).Prime := by
    by_contra! bad
    have hc : D.card ≤ X := by
      have c := card_filter_le (Ioc X (2*X)) fun d => (a+d).Prime
      rw [Nat.card_Ioc] at c
      unfold D
      omega
    have hl : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast (show 1 ≤ M by unfold M; omega))
    apply hg.not_ge
    change (∑ d ∈ D, ∑ e ∈ E, vonMangoldt (a+d*e)) ≤
      (X : ℝ) * ((M.sqrt * Nat.log 2 M : ℕ) : ℝ) * Real.log M
    let V := ((Icc 1 M).filter fun x => IsPrimePow x ∧ ¬ x.Prime).card
    calc
      _ ≤ ∑ _d ∈ D, (V : ℝ) * Real.log M := by
        apply sum_le_sum
        intro d h
        exact row a d M E ha (by have := hd d h; omega) (hb d h) (bad d h)
      _ = (D.card : ℝ) * V * Real.log M := by rw [sum_const,nsmul_eq_mul,mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by
        have hp : V ≤ M.sqrt * Nat.log 2 M := powers M
        exact mul_le_mul (Nat.cast_le.mpr hc) (Nat.cast_le.mpr hp) (by positivity) (by positivity)) hl
  obtain ⟨d,h,e,g,r⟩ := good
  have dd := hd d h
  have ee := he e g
  refine ⟨a+d,a+e,by omega,by omega,(mem_filter.mp h).2,(mem_filter.mp g).2,?_⟩
  have eq : m = -(a:ℤ) := by omega
  rw [eq,show (((a+d:ℕ):ℤ) + -(a:ℤ)) * (((a+e:ℕ):ℤ) + -(a:ℤ)) - -(a:ℤ) =
    ((a+d*e:ℕ):ℤ) by push_cast; ring,Int.toNat_natCast]
  exact r

end OMA.R_oeis_a257938_R1_H1_R1_H1_R1

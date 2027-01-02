import OMAStatements.S_oeis_a103769_c2
open Polynomial OMA.S_oeis_a103769_c2
noncomputable section
namespace Trinomial

def M (k : ℕ) : ℤ := k.choose (k / 2)

lemma evenStep (r : ℕ) : M (2*r+2) = 2 * M (2*r+1) := by
  unfold M
  rw [show (2*r+2)/2 = r+1 by omega, show (2*r+1)/2 = r by omega,
    Nat.choose_succ_succ, ← Nat.choose_symm (show r ≤ 2*r+1 by omega),
    show 2*r+1-r = r+1 by omega]
  push_cast
  ring

lemma oddStep (r : ℕ) :
    ((r : ℤ)+1) * M (2*r+1) = (2*r+1 : ℤ) * M (2*r) := by
  unfold M
  rw [show (2*r+1)/2 = r by omega, show (2*r)/2 = r by omega]
  have h := Nat.choose_mul_succ_eq (2*r) r
  rw [show 2*r+1-r = r+1 by omega, mul_comm, mul_comm _ (r+1)] at h
  exact_mod_cast h.symm

lemma moment (k : ℕ) :
    ((k : ℤ)+3)*M (k+2) = 4*(k+1 : ℤ)*M k + 2*M (k+1) := by
  obtain ⟨r, hr⟩ : ∃ r, k = 2*r ∨ k = 2*r+1 := ⟨k/2, by omega⟩
  rcases hr with rfl | rfl
  · rw [evenStep]
    push_cast
    linear_combination 4 * oddStep r
  · rw [show 2*r+1+2 = 2*(r+1)+1 by omega, show 2*r+1+1 = 2*r+2 by omega]
    have h := oddStep (r+1)
    rw [show 2*(r+1) = 2*r+2 by omega, evenStep] at h
    rw [show 2*(r+1)+1 = 2*r+2+1 by omega, evenStep]
    push_cast at *
    linear_combination 2 * h

def L : ℤ[X] →+ ℤ where
  toFun p := p.sum fun k c => c * M k
  map_zero' := by simp
  map_add' p q := sum_add_index p q _ (by simp) (by simp [add_mul])

lemma scale (c : ℤ) (p : ℤ[X]) : L (C c * p) = c * L p := by
  rw [show C c = (c : ℤ[X]) by simp, ← zsmul_eq_mul, map_zsmul, zsmul_eq_mul, Int.cast_id]

lemma power (n : ℕ) : L (X^n) = M n := by
  conv_lhs => rw [show (X^n : ℤ[X]) = monomial n 1 by rw [← C_mul_X_pow_eq_monomial, C_1, one_mul]]
  change (monomial n (1 : ℤ)).sum (fun k c => c * M k) = _
  rw [sum_monomial_index _ _ (by simp), one_mul]

lemma vanish (p : ℤ[X]) :
    L ((4-X^2)*derivative p + (2-2*X)*p) = 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add derivative, mul_add, mul_add, add_add_add_comm, map_add, hp, hq, add_zero]
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial, derivative_C_mul,
      show (4-X^2)*(C c * derivative (X^n)) + (2-2*X)*(C c * X^n) =
        C c * ((4-X^2)*derivative (X^n)+(2-2*X)*X^n) by ring, scale]
    suffices L ((4-X^2)*derivative (X^n)+(2-2*X)*X^n) = 0 by rw [this, mul_zero]
    cases n with
    | zero =>
      rw [pow_zero, derivative_one, mul_zero, zero_add, mul_one,
        show (2-2*X : ℤ[X]) = (X^0+X^0)-(X^1+X^1) by ring, map_sub, map_add, map_add,
        power, power]
      rfl
    | succ k =>
      rw [derivative_pow, Nat.add_sub_cancel,
        show (4-X^2)*(C (↑(k+1) : ℤ)*X^k*derivative X)+(2-2*X)*X^(k+1) =
          C (4*((k : ℤ)+1))*X^k + C (2 : ℤ)*X^(k+1) -
            C ((k : ℤ)+3)*X^(k+2) by
              rw [derivative_X]; push_cast; simp only [map_mul, map_add, map_ofNat, map_one]; ring,
        map_sub, map_add, scale, scale, scale, power, power, power, moment, sub_self]

def Q : ℤ[X] := 1 + X + X^2

def B (m : ℕ) : ℤ[X] :=
  C (-21*(m : ℤ)-16) + C (-22*(m : ℤ)-6)*X + C (49*(m : ℤ)+112)*X^2 +
  C (12*(m : ℤ)+4)*X^3 + C (-14*(m : ℤ)-60)*X^4 + C (-4*(m : ℤ)-16)*X^5

set_option maxHeartbeats 2000000 in
lemma certificate (m : ℕ) (n : ℤ) (hn : n = m + (4 : ℤ)) :
    C (4*n*(2*n+1))*Q^(m+4) + C (2*(-61*n^2+57*n-20))*Q^(m+3)
    + C (3*(205*n^2-523*n+346))*Q^(m+2)
    - C (72*(n-2)*(16*n-33))*Q^(m+1) + C (567*(n-2)*(n-3))*Q^m =
    (4-X^2)*derivative (Q^(m+1)*B m) + (2-2*X)*(Q^(m+1)*B m) := by
  subst n
  rw [derivative_mul, derivative_pow, Nat.add_sub_cancel,
    pow_add Q m 4, pow_add Q m 3, pow_add Q m 2, pow_add Q m 1]
  generalize Q^m = t
  unfold Q B
  simp only [derivative_C_mul, map_add derivative, derivative_C, derivative_one, derivative_pow,
    derivative_X]
  simp only [map_add, map_mul, map_neg, map_sub, map_ofNat, map_one, map_pow, Nat.cast_add,
    Nat.cast_one, Nat.cast_ofNat, C_eq_natCast]
  ring

lemma fourth : a 4 = 757 := by
  change L (Q^4) = _
  rw [show Q^4 = X^0 + C (4 : ℤ)*X^1 + C (10 : ℤ)*X^2 + C (16 : ℤ)*X^3 +
      C (19 : ℤ)*X^4 + C (16 : ℤ)*X^5 + C (10 : ℤ)*X^6 + C (4 : ℤ)*X^7 + X^8 by
        unfold Q; simp only [map_ofNat]; ring]
  simp only [map_add, scale, power]
  decide

end Trinomial
open Trinomial

theorem OMA.solution : type_of% @OMA.S_oeis_a103769_c2.main := by
  intro d
  constructor
  · intro h
    have e := h 4 (by decide)
    have f := certificate 0 4 (by norm_num)
    have g := congrArg L f
    rw [vanish] at g
    simp only [map_add, map_sub, scale] at g
    change 4 * (4 : ℤ) * (2*4+1) * a 4 + 2*(-61*4^2+57*4-20)*a 3 +
      3*(205*4^2-523*4+346)*a 2 - 72*(4-2)*(16*4-33)*a 1 + 567*(4-2)*(4-3)*a 0 = 0 at g
    norm_num [fourth] at e g
    linarith
  · rintro rfl n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have g := congrArg L (certificate m (↑(m+4 : ℕ)) (by simp))
    rw [vanish] at g
    simp only [map_add, map_sub, scale] at g
    rw [show m+4-1 = m+3 by omega, show m+4-2 = m+2 by omega,
      show m+4-3 = m+1 by omega, show m+4-4 = m by omega]
    exact g

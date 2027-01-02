import OMAStatements.S_oeis_a142243_c2

namespace OMA.S_oeis_a142243_c2
open Finset

private def b (n k : ℕ) : ℤ := n.choose k

private lemma down (n k : ℕ) :
    b n k * (n+1 : ℤ) = b (n+1) k * ((n : ℤ)+1-k) := by
  unfold b
  by_cases h : k ≤ n+1
  · have e := congrArg (Nat.cast : ℕ → ℤ) (Nat.choose_mul_succ_eq n k)
    push_cast [Nat.cast_sub h] at e
    exact e
  · rw [Nat.choose_eq_zero_of_lt (show n < k by omega),
        Nat.choose_eq_zero_of_lt (show n+1 < k by omega)]
    simp

private lemma horiz (n k : ℕ) :
    b n (k+1) * (k+1 : ℤ) = b n k * ((n : ℤ)-k) := by
  unfold b
  by_cases h : k ≤ n
  · have e := congrArg (Nat.cast : ℕ → ℤ) (Nat.choose_succ_right_eq n k)
    push_cast [Nat.cast_sub h] at e
    exact e
  · rw [Nat.choose_eq_zero_of_lt (show n < k+1 by omega),
        Nat.choose_eq_zero_of_lt (show n < k by omega)]
    simp

private lemma vert (m j : ℕ) :
    (2*(m : ℤ)+2)*(2*m+1)*b (2*m) (m+j) =
    (((m : ℤ)+1)^2-(j : ℤ)^2)*b (2*(m+1)) (m+1+j) := by
  have h := down (2*m) (m+j)
  have g := down (2*m+1) (m+j)
  have t := horiz (2*m+1+1) (m+j)
  rw [show 2*(m+1) = 2*m+1+1 by omega, show m+1+j=m+j+1 by omega]
  push_cast at h g t
  linear_combination (2*(m : ℤ)+2)*h + ((m : ℤ)+1-j)*g - ((m : ℤ)+1-j)*t

private lemma shift (m j : ℕ) :
    ((j : ℤ)+1)*(m+j+1)*term m (j+1) =
    2*(2*(j : ℤ)+1)*((m : ℤ)-j)*term m j := by
  have c : ((j : ℤ)+1)*b (2*(j+1)) (j+1) = 2*(2*(j : ℤ)+1)*b (2*j) j := by
    apply mul_left_cancel₀ (show (j : ℤ)+1 ≠ 0 by omega)
    have v := vert j 0
    simp only [Nat.add_zero, Nat.cast_zero] at v
    linear_combination -v
  have t := horiz (2*m) (m+j)
  push_cast at t
  change _ * (b (2*m) (m+(j+1)) * b (2*(j+1)) (j+1)) =
    _ * (b (2*m) (m+j) * b (2*j) j)
  rw [← Nat.add_assoc]
  linear_combination ((m : ℤ)+j+1)*b (2*m) (m+j+1)*c + 2*(2*(j : ℤ)+1)*b (2*j) j*t

private def d (x : ℤ) := 2*x*(2*x-1)
private def q (x y : ℤ) := x^2-y^2
private lemma row (m j : ℕ) :
    d (m+1) * term m j = q (m+1) j * term (m+1) j := by
  unfold d q term
  have v := vert m j
  unfold b at v
  linear_combination ((2*j).choose j : ℤ)*v

private def p (x y : ℤ) := (x-2)*(2*x-5)*(
    -8*(x-1)*(9*x^2-19*x-3) + 4*(9*x^3-51*x^2+x+66)*y
    + 20*(3*x^2+7*x-25)*y^2 - 60*(x-6)*y^3 - 100*y^4)

private def scale (x : ℤ) := d x*d (x-1)*d (x-2)
private def recSum (x a b' c e : ℤ) :=
  d x*a + (-81*(x-1)^2+19*(x-1)-8)*b' +
  10*(51*(x-1)^2-77*(x-1)+30)*c - 500*(x-2)*(2*x-5)*e

set_option maxHeartbeats 4000000 in
private lemma cert (x y a u v w z : ℤ)
    (h : d x*u = q x y*a) (i : d (x-1)*v = q (x-1) y*u)
    (k : d (x-2)*w = q (x-2) y*v)
    (l : (y+1)*(x+y+1)*z = 2*(2*y+1)*(x-y)*a) :
    scale x * recSum x a u v w =
    p x (y+1)*((y+1)*(x+y+1)*z) - p x y*(y*(x+y)*a) := by
  rw [l]
  unfold scale recSum
  linear_combination (norm := (unfold d q p; ring))
    ((-81*(x-1)^2+19*(x-1)-8)*d (x-1)*d (x-2) +
      10*(51*(x-1)^2-77*(x-1)+30)*d (x-2)*q (x-1) y -
      500*(x-2)*(2*x-5)*q (x-2) y*q (x-1) y)*h +
    (10*(51*(x-1)^2-77*(x-1)+30)*d x*d (x-2) -
      500*(x-2)*(2*x-5)*d x*q (x-2) y)*i -
    500*(x-2)*(2*x-5)*d x*d (x-1)*k

private lemma outside {m j : ℕ} (h : m < j) : term m j = 0 := by
  unfold term
  rw [Nat.choose_eq_zero_of_lt (show 2*m < m+j by omega)]
  simp

private lemma pad (m r : ℕ) (h : m < r) :
    s m = ∑ j ∈ range r, term m j := by
  apply sum_subset (range_mono h)
  intro j _ hj
  apply outside
  simp only [mem_range] at hj
  omega

private def boundary (m j : ℕ) : ℤ :=
  p m j * ((j : ℤ)*(m+j)*term m j)

private lemma point (m j : ℕ) :
    scale ((m : ℤ)+3) * recSum ((m : ℤ)+3) (term (m+3) j)
      (term (m+2) j) (term (m+1) j) (term m j) =
    boundary (m+3) (j+1) - boundary (m+3) j := by
  unfold boundary
  push_cast
  rw [← add_assoc (m+3 : ℤ) (j : ℤ) 1]
  apply cert
  · convert row (m+2) j using 1 <;> push_cast <;> ring_nf
  · convert row (m+1) j using 1 <;> push_cast <;> ring_nf
  · convert row m j using 1 <;> ring_nf
  · simpa only [Nat.cast_add, Nat.cast_ofNat] using shift (m+3) j

private lemma result (m : ℕ) :
    recSum ((m : ℤ)+3) (s (m+3)) (s (m+2)) (s (m+1)) (s m) = 0 := by
  have hs : scale ((m : ℤ)+3) ≠ 0 := by
    unfold scale d
    repeat' first | apply mul_ne_zero | omega
  apply mul_left_cancel₀ hs
  rw [mul_zero, pad (m+3) (m+4) (by omega), pad (m+2) (m+4) (by omega),
    pad (m+1) (m+4) (by omega), pad m (m+4) (by omega)]
  unfold recSum
  simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  have t := Finset.sum_congr (show range (m+4) = range (m+4) from rfl) (fun j _ => point m j)
  rw [sum_range_sub] at t
  simp only [boundary, outside (show m+3 < m+4 by omega), Nat.cast_zero,
    mul_zero, zero_mul, sub_zero] at t
  exact t

end OMA.S_oeis_a142243_c2

open OMA.S_oeis_a142243_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a142243_c2.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m+2 := ⟨n-2, by omega⟩
  rw [show m+2-1 = m+1 by omega, show m+2-2 = m by omega]
  push_cast
  have h := result m
  unfold recSum d at h
  linear_combination h

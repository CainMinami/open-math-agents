import OMAStatements.S_mo_140378_c2
open PowerSeries Finset
namespace OMA.S_mo_140378_c2
noncomputable section

private theorem eb (n : ℕ) : E n * B n = 1 := by
  apply mul_invOfUnit
  simp [E, map_prod]

private theorem step (n : ℕ) : B (n+1) - X^(n+1) * B (n+1) = B n := by
  have h := eb (n+1)
  rw [show E (n+1) = E n * (1 - X^(n+1)) by simp [E, prod_range_succ]] at h
  linear_combination B n * h - ((1 - X^(n+1)) * B (n+1)) * eb n

/- T k n counts pairs with first length i+k and second length at most i,
for i ≤ n. Combining successive thresholds telescopes to a rectangle. -/
private def T (k n : ℕ) : PS :=
  ∑ i ∈ range (n+1), X^(i+k) * B (i+k) * B i

private theorem tel (k n : ℕ) :
    T k n + X^k * T (k+1) n = X^k * B (n+k+1) * B n := by
  induction n with
  | zero =>
    simp only [T, range_one, sum_singleton, zero_add]
    linear_combination -(X^k * B 0) * step k
  | succ n ih =>
    unfold T at ih ⊢
    rw [sum_range_succ, sum_range_succ (f := fun i => X^(i+(k+1)) * B (i+(k+1)) * B i) (n := n+1)]
    rw [show n+1+k = n+k+1 by omega, show n+1+(k+1) = n+k+1+1 by omega,
      show (X : PS)^(n+k+1) = X^k * X^(n+1) by rw [← pow_add]; congr 1; omega]
    linear_combination ih - X^k * B (n+1) * step (n+k+1) -
      X^k * B (n+k+1) * step n

private theorem diag (m : ℕ) : F m = 2 * T 0 m - B m ^ 2 := by
  induction m with
  | zero => simp [F, T]; ring
  | succ m ih =>
    rw [show F (m+1) = F m + (X^(m+1) * B (m+1))^2 by
          unfold F; rw [sum_range_succ],
        show T 0 (m+1) = T 0 m + X^(m+1) * B (m+1) * B (m+1) by
          unfold T; rw [sum_range_succ], ih]
    rw [← step m]
    ring

private def w (k : ℕ) : PS := (-1)^k * X^(k*(k+1)/2)

private theorem ws (k : ℕ) : w (k+1) = -w k * X^(k+1) := by
  have e : (k+1)*(k+1+1)/2 = k*(k+1)/2 + (k+1) := by
    rw [show (k+1)*(k+1+1) = k*(k+1) + (k+1)*2 by ring]
    omega
  unfold w
  rw [e, pow_add, pow_succ]
  ring

private def I (m : ℕ) : Ideal PS := Ideal.span {X^(m+1)}
private def Q (m : ℕ) := Ideal.Quotient.mk (I m)

private theorem vanish (m k : ℕ) (h : m < k) : Q m (X^k) = 0 := by
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  exact Ideal.mem_span_singleton.mpr (pow_dvd_pow X h)

private theorem stable (m j : ℕ) : Q m (B (m+j)) = Q m (B m) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have a := congrArg (Q m) (step (m+j))
    rw [map_sub, map_mul, vanish m _ (by omega), zero_mul, sub_zero, ih] at a
    exact a

/- Modulo X^(m+1) the rectangle has stabilized. Each successive substitution
adds k to the exponent and reverses the sign, giving triangular weights. -/
private theorem expandT (m r : ℕ) :
    Q m (T 0 m) = Q m ((1 + ∑ j ∈ range r, w (j+1)) * B m ^ 2 -
      w r * T (r+1) m) := by
  induction r with
  | zero =>
    have h := congrArg (Q m) (tel 0 m)
    simp only [Nat.add_zero, pow_zero, one_mul, map_add, map_mul, stable m 1] at h
    simp only [range_zero, sum_empty, add_zero, w, pow_zero, zero_mul, Nat.zero_div,
      one_mul, map_sub, map_pow]
    linear_combination h
  | succ r ih =>
    have h := congrArg (Q m) (tel (r+1) m)
    rw [show m+(r+1)+1 = m+(r+2) by omega, map_add, map_mul, map_mul,
      map_mul, stable m (r+2)] at h
    rw [ih, sum_range_succ, ws]
    simp only [map_sub, map_add, map_mul, map_neg, map_pow] at h ⊢
    linear_combination -Q m (w r) * h

private theorem identity (m : ℕ) : Q m (E m * F m) = Q m (theta m * B m) := by
  have z : Q m (T (m+1) m) = 0 := by
    unfold T
    rw [map_sum]
    apply sum_eq_zero
    intro i _
    rw [map_mul, map_mul, vanish m _ (by omega), zero_mul, zero_mul]
  have h := expandT m m
  rw [map_sub, map_mul _ (w m), z, mul_zero, sub_zero] at h
  have t : theta m = 1 + 2 * ∑ j ∈ range m, w (j+1) := rfl
  have e := congrArg (Q m) (eb m)
  rw [map_mul, map_one] at e
  rw [diag, t, map_mul, map_sub, map_mul, h]
  simp only [map_mul, map_add, map_pow, map_one, map_ofNat]
  linear_combination (1 + 2 * Q m (∑ j ∈ range m, w (j+1))) * Q m (B m) * e

end
end OMA.S_mo_140378_c2

open OMA.S_mo_140378_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_140378_c2.main := by
  intro m
  have h : E m * F m - theta m * B m ∈ I m :=
    Ideal.Quotient.eq_zero_iff_mem.mp (by
      change Q m _ = 0
      rw [map_sub, identity, sub_self])
  have a := X_pow_dvd_iff.mp (Ideal.mem_span_singleton.mp h) m (Nat.lt_succ_self m)
  rw [map_sub] at a
  rw [sub_mul, one_mul, map_sub]
  omega

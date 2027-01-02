import OMAStatements.S_oeis_a107886_c2

open Polynomial Finset OMA.S_oeis_a107886_c2

private def shift (d k : ℕ) := k * d + k * (k - 1) / 2

private lemma step (d k : ℕ) : shift d (k+1) = d + shift (d+1) k := by
  unfold shift
  cases k with
  | zero => simp
  | succ k =>
    simp only [Nat.add_sub_cancel]
    have h : (k+1+1)*(k+1) = (k+1)*k + 2*(k+1) := by ring
    rw [h, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
    ring

private noncomputable def term (u d k : ℕ) : ℤ[X] :=
  C (nested k u d : ℤ) * X ^ k * (1-X) ^ (u + shift d k)

private noncomputable def F (n u d : ℕ) := ∑ k ∈ range (n+1), term u d k

private lemma recF (n u d : ℕ) :
    F (n+1) (u+1) d = (1-X) * F (n+1) u d + X * F n (u+1+d) (d+1) := by
  unfold F
  rw [sum_range_succ', sum_range_succ' (term u d), mul_add, mul_sum, mul_sum]
  have h : term (u+1) d 0 = (1-X) * term u d 0 := by
    simp [term, nested, shift, pow_succ, mul_comm]
  rw [h, add_right_comm ((∑ i ∈ range (n+1), (1-X) * term u d (i+1))), ← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro k _
  have e : nested (k+1) (u+1) d = nested (k+1) u d + nested k (u+1+d) (d+1) := by
    rw [nested, sum_range_succ, nested]
  unfold term
  rw [e, Nat.cast_add, map_add, step, show u+1+(d+shift (d+1) k) =
    u+(d+shift (d+1) k)+1 by omega, pow_succ (1-X : ℤ[X]),
    show u+1+d+shift (d+1) k = u+(d+shift (d+1) k)+1 by omega,
    pow_succ X]
  ring

private lemma valid (n u d : ℕ) : X ^ (n+1) ∣ F n u d - 1 := by
  induction n generalizing u d with
  | zero =>
    simp [F, term, nested, shift]
    induction u with
    | zero => simp
    | succ u ih =>
      rw [pow_succ, show (1-X : ℤ[X])^u * (1-X) - 1 =
        ((1-X)^u - 1) - X * (1-X)^u by ring]
      exact dvd_sub ih (dvd_mul_right _ _)
  | succ n ih =>
    induction u with
    | zero =>
      unfold F
      rw [sum_range_succ']
      simp [term, nested, shift]
    | succ u hu =>
      obtain ⟨p,hp⟩ := hu
      obtain ⟨q,hq⟩ := ih (u+1+d) (d+1)
      refine ⟨(1-X)*p + q, ?_⟩
      rw [recF, sub_eq_iff_eq_add.mp hp, sub_eq_iff_eq_add.mp hq, pow_succ X (n+1)]
      ring

private lemma good : HasGF (fun n => (nested n 3 1 : ℤ)) := by
  intro n
  have h (k : ℕ) : k * (k+1) / 2 = shift 1 k := by
    unfold shift
    have e : k*(k+1) = k*(k-1) + 2*k := by
      cases k with
      | zero => simp
      | succ k => simp only [Nat.add_sub_cancel]; ring
    rw [e, Nat.add_mul_div_left _ _ (by decide : 0 < 2), mul_one, add_comm]
  simp_rw [h]
  exact valid n 3 1

private lemma uniqueGF {a b : ℕ → ℤ} (ha : HasGF a) (hb : HasGF b) (n : ℕ) :
    a n = b n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have h := dvd_sub (ha n) (hb n)
    rw [sub_sub_sub_cancel_right, sum_range_succ, sum_range_succ] at h
    have e : (∑ k ∈ range n, C (a k) * X ^ k * (1-X) ^ (3+k*(k+1)/2)) =
        ∑ k ∈ range n, C (b k) * X ^ k * (1-X) ^ (3+k*(k+1)/2) := by
      apply sum_congr rfl
      intro k hk
      rw [ih k (mem_range.mp hk)]
    rw [e, add_sub_add_left_eq_sub, ← sub_mul, ← sub_mul, mul_comm _ (X^n),
      mul_assoc] at h
    have z := X_pow_dvd_iff.mp h (0+n) (by omega)
    rw [coeff_X_pow_mul, ← constantCoeff_apply] at z
    rw [map_mul, map_pow, map_sub, map_sub, map_one] at z
    simpa [sub_eq_zero] using z

theorem OMA.solution : type_of% @OMA.S_oeis_a107886_c2.main := by
  intro a
  constructor
  · exact fun ha => uniqueGF ha good
  · intro h
    rw [funext h]
    exact good

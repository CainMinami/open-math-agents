import OMAStatements.S_mo_303514_c2
open Finset
namespace OMA.S_mo_303514_c2
noncomputable section
private def A (q X : ℂ) (y m : ℕ) : ℂ :=
  ∑ i ∈ Finset.range (m+1), (-1 : ℂ)^i * D q i y * F q X (y+i) (m-i)

variable (q X : ℂ)

private lemma F_zero (r : ℕ) : F q X r 0 = 1 := by
  cases r <;> simp [F, G]

private lemma stepD (i y : ℕ) : D q (i+1) (y+1) = D q (i+1) y + D q i (y+2) := by
  simp [D, sum_range_succ, add_assoc]

private def W (z : ℂ) (w : ℕ → ℂ) (r m : ℕ) : ℂ :=
  ∑ i ∈ range (m+1), w i * z^(m-i) * F q X (r+i) (m-i)

private lemma shift (z : ℂ) (w : ℕ → ℂ) (r m : ℕ) :
    W q X z w (r+1) (m+1) = W q X z w r (m+1) + z * W q X z w r m := by
  unfold W
  rw [sum_range_succ, sum_range_succ (n := m+1) (f := fun i =>
    w i * z^(m+1-i) * F q X (r+i) (m+1-i))]
  simp only [Nat.sub_self, F_zero, pow_zero, mul_one, mul_sum]
  rw [add_right_comm _ (w (m+1)), ← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro i hi
  have he : m+1-i = m-i+1 := by simp at hi; omega
  rw [he, show r+1+i = r+i+1 by omega, F, pow_succ]
  ring

private lemma tailW (z c : ℂ) (w v : ℕ → ℂ) (r m : ℕ)
    (h : ∀ i, w (i+1) = c * v i) :
    W q X z w r (m+1) = w 0 * z^(m+1) * F q X r (m+1) +
      c * W q X z v (r+1) m := by
  unfold W
  rw [sum_range_succ', add_comm, mul_sum]
  simp only [Nat.sub_zero, Nat.add_zero]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [h, Nat.succ_sub_succ_eq_sub, show r+(i+1) = r+1+i by omega]
  ring

private def wt (y i : ℕ) : ℂ := (-1 : ℂ)^i * D q i y

private lemma diag (m y r : ℕ) :
    W q X 1 (wt q (y+1)) (r+1) m = W q X 1 (wt q y) r m := by
  induction m generalizing y r with
  | zero => simp [W, wt, D, F_zero]
  | succ m ih =>
    have hd := tailW q X 1 (-1) (fun i => wt q (y+1) i - wt q y i)
      (wt q (y+2)) r m (by
        intro i
        unfold wt
        rw [stepD, pow_succ]
        ring)
    have hz : wt q (y+1) 0 - wt q y 0 = 0 := by simp [wt, D]
    rw [hz, zero_mul, zero_mul, zero_add, ih (y+1) r] at hd
    have he : W q X 1 (fun i => wt q (y+1) i - wt q y i) r (m+1) =
        W q X 1 (wt q (y+1)) r (m+1) - W q X 1 (wt q y) r (m+1) := by
      simp [W, sub_mul, sum_sub_distrib]
    rw [he] at hd
    rw [shift]
    linear_combination hd

private lemma asW (y m : ℕ) : A q X y m = W q X 1 (wt q 0) 0 m := by
  have h : A q X y m = W q X 1 (wt q y) y m := by simp [A, W, wt]
  rw [h]
  clear h
  induction y with
  | zero => rfl
  | succ y ih => rw [diag, ih]

private lemma recA (y m : ℕ) : A q X y (m+1) =
    G q X (m+1) - (1+q) * A q X y m := by
  rw [asW, asW, tailW q X 1 (-(1+q)) (wt q 0) (wt q 1) 0 m (by
    intro i
    simp [wt, D, pow_succ]
    ring), diag q X m 0 0]
  simp [wt, D, F, sub_eq_add_neg]
  ring

private def U (r m : ℕ) := W q X q (fun i => (-((1+q)^2))^i) r m

private lemma recB (m : ℕ) :
    B q X (m+1) = q^(m+1) * G q X (m+1) - (1+q)^2 * U q X 1 m := by
  have h : B q X (m+1) = U q X 0 (m+1) := by simp [B, U, W]
  rw [h]
  unfold U
  rw [tailW q X q (-((1+q)^2)) _ (fun i => (-((1+q)^2))^i) 0 m (by
    intro i
    rw [pow_succ, mul_comm])]
  simp [F, sub_eq_add_neg]

private lemma link (y m : ℕ) :
    (1+q) * U q X 1 m = B q X m + q^(m+1) * A q X y m := by
  induction m with
  | zero => simp [U, W, B, A, F_zero, D, add_comm]
  | succ m ih =>
    have hs : U q X 1 (m+1) = B q X (m+1) + q * B q X m := by
      unfold U
      rw [shift q X q _ 0 m]
      simp [W, B]
    rw [hs, recB, recA, pow_succ q (m+1)]
    linear_combination -q * (1+q) * ih

private lemma recAB (y m : ℕ) :
    B q X (m+1) = q^(m+1) * A q X y (m+1) - (1+q) * B q X m := by
  rw [recB, recA]
  linear_combination -(1+q) * link q X y m

private lemma sun (h : ∀ k : ℕ, bracket q (k+1) ≠ 0) (y m : ℕ) :
    (X + q * bracket q m + q^(m+1)) * A q X y m - q * B q X m =
      (X - bracket q m) * G q X m := by
  induction m with
  | zero => simp [bracket, A, B, F_zero, D, G]
  | succ m ih =>
    have hg : bracket q (m+1) * G q X (m+1) = (X - bracket q m) * G q X m := by
      rw [G, mul_div_cancel₀ _ (h m)]
    have hb : bracket q (m+1) = bracket q m + q^m := sum_range_succ _ _
    rw [recAB, recA, pow_succ q (m+1)]
    rw [hb] at hg ⊢
    rw [pow_succ] at ih ⊢
    linear_combination (1+q) * hg - (1+q) * ih

private lemma bracket_one (k : ℕ) : bracket 1 k = (k : ℂ) := by simp [bracket]

private lemma G_one (x k : ℕ) : G 1 x k = (x.choose k : ℂ) := by
  induction k with
  | zero => simp [G]
  | succ k ih =>
    rw [G, ih, bracket_one, bracket_one, div_eq_iff (by exact_mod_cast Nat.succ_ne_zero k)]
    by_cases hk : k ≤ x
    · rw [mul_comm, ← Nat.cast_sub hk, ← Nat.cast_mul, ← Nat.cast_mul,
        Nat.choose_succ_right_eq]
    · rw [Nat.choose_eq_zero_of_lt (by omega : x < k),
        Nat.choose_eq_zero_of_lt (by omega : x < k+1)]
      simp

private lemma D_one (i y : ℕ) : D 1 i y = ((y+2*i).choose i : ℂ) := by
  induction i generalizing y with
  | zero => simp [D]
  | succ i ih =>
    induction y with
    | zero =>
      have hs : (1+2*i).choose (i+1) = (1+2*i).choose i := by
        convert Nat.choose_symm (show i ≤ 1+2*i by omega) using 2
        omega
      rw [D, sum_range_zero, add_zero, ih, show 0+2*(i+1) = (1+2*i)+1 by omega,
        Nat.choose_succ_succ, hs, Nat.cast_add]
      ring
    | succ y hy =>
      rw [stepD, hy, ih, show y+1+2*(i+1) = y+2*(i+1)+1 by omega,
        Nat.choose_succ_succ, Nat.cast_add, show y+2+2*i = y+2*(i+1) by omega, add_comm]

open Polynomial

private lemma extNat {p r : Polynomial ℂ}
    (h : ∀ n : ℕ, p.eval (n : ℂ) = r.eval (n : ℂ)) : p = r := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective (Nat.cast_injective (R := ℂ))).mono
  rintro _ ⟨n, rfl⟩
  exact h n

private lemma evalBin (z : ℂ) (k : ℕ) : (binPoly k).eval z = G 1 z k := by
  induction k with
  | zero => simp [binPoly, G]
  | succ k ih => simp [binPoly, ih, G, bracket_one, div_eq_mul_inv]

private lemma newtonNat (a : ℕ → ℂ) (k n : ℕ) :
    (newton a k).eval (n : ℂ) = ∑ j ∈ range (k+1), (n.choose j : ℂ) * a j := by
  simp [newton, eval_finsetSum, evalBin, G_one]

private lemma newtonZero (a : ℕ → ℂ) (k : ℕ) :
    (newton a k).eval (0 : ℂ) = a 0 := by
  have h := newtonNat a k 0
  rw [sum_range_succ'] at h
  simpa using h

private lemma newtonStep (a : ℕ → ℂ) (k n : ℕ) :
    (newton a (k+1)).eval (↑(n+1 : ℕ) : ℂ) = (newton a (k+1)).eval (n : ℂ) +
      (newton (fun j => a (j+1)) k).eval (n : ℂ) := by
  rw [newtonNat, newtonNat, newtonNat, sum_range_succ', sum_range_succ'
    (fun j => (n.choose j : ℂ) * a j)]
  simp only [Nat.choose_succ_succ, Nat.cast_add, add_mul, sum_add_distrib,
    Nat.choose_zero_right]
  ring

private lemma fpNat (k n : ℕ) : (FP q X k).eval (n : ℂ) = F q X n k := by
  induction k generalizing n with
  | zero => simp [FP, newton, binPoly, F_zero, G]
  | succ k ih =>
    induction n with
    | zero => rw [Nat.cast_zero, FP, newtonZero, Nat.sub_zero, F]
    | succ n hn =>
      unfold FP at *
      rw [newtonStep, hn, F]
      simp only [Nat.succ_sub_succ_eq_sub, ih]

private lemma dpAux (k r n : ℕ) :
    (newton (fun j => D q (k-j) (r+2*j)) k).eval (n : ℂ) = D q k (r+n) := by
  induction k generalizing n r with
  | zero => simp [newton, binPoly, D]
  | succ k ih =>
    induction n with
    | zero => simp [newtonZero]
    | succ n hn =>
      rw [newtonStep, hn, ← Nat.add_assoc, stepD]
      simp only [Nat.succ_sub_succ_eq_sub, show ∀ j : ℕ, r+2*(j+1) = r+2+2*j by
        intro j; omega, ih, show r+n+2 = r+2+n by omega]

private lemma dpNat (k n : ℕ) : (DP q k).eval (n : ℂ) = D q k n := by
  simpa [DP] using dpAux q k 0 n

private lemma F_complex (x : ℂ) (r k : ℕ) : F 1 x r k = G 1 (x+r) k := by
  induction r generalizing k with
  | zero => simp [F]
  | succ r ih =>
    cases k with
    | zero => simp [F_zero, G]
    | succ k =>
      have hp : (binPoly (k+1)).comp (Polynomial.X + 1) =
          binPoly (k+1) + binPoly k := by
        apply extNat
        intro n
        simp only [eval_comp, eval_add, eval_X, eval_one, evalBin, ← Nat.cast_succ,
          G_one, Nat.choose_succ_succ, Nat.cast_add, add_comm]
      have h := congrArg (Polynomial.eval (x+r)) hp
      rw [F, ih, ih, Nat.cast_succ, ← add_assoc]
      simpa only [eval_comp, eval_add, eval_X, eval_one, evalBin] using h.symm

private lemma fpOne (x r : ℂ) (k : ℕ) : (FP 1 x k).eval r = G 1 (x+r) k := by
  have hp : FP 1 x k = (binPoly k).comp (C x + Polynomial.X) := by
    apply extNat
    intro n
    simp [fpNat, F_complex, eval_comp, evalBin]
  rw [hp, eval_comp, eval_add, eval_C, eval_X, evalBin]

private lemma dpOne (i : ℕ) (y : ℂ) : (DP 1 i).eval y = G 1 (y+2*i) i := by
  have hp : DP 1 i = (binPoly i).comp (Polynomial.X + C (↑(2*i : ℕ) : ℂ)) := by
    apply extNat
    intro n
    rw [dpNat, D_one, eval_comp, eval_add, eval_X, eval_C, ← Nat.cast_add, evalBin,
      G_one]
  rw [hp, eval_comp, eval_add, eval_X, eval_C, evalBin]
  norm_num

private lemma sunComplex (h : ∀ k : ℕ, bracket q (k+1) ≠ 0) (Y : ℂ) (m : ℕ) :
    (X + q * bracket q m + q^(m+1)) * sunSum q X Y m - q * B q X m =
      (X - bracket q m) * G q X m := by
  let p : Polynomial ℂ := ∑ i ∈ range (m+1), C ((-1 : ℂ)^i) * DP q i *
    (FP q X (m-i)).comp (Polynomial.X + C (i : ℂ))
  have he (z : ℂ) : p.eval z = sunSum q X z m := by
    simp [p, eval_finsetSum, eval_comp, sunSum]
  have hp : p = C (A q X 0 m) := by
    apply extNat
    intro n
    rw [he, eval_C, asW, ← asW q X n m]
    unfold sunSum A
    apply sum_congr rfl
    intro i _
    rw [dpNat, ← Nat.cast_add, fpNat]
  rw [← he, hp, eval_C]
  exact sun q X h 0 m

end
end OMA.S_mo_303514_c2

open OMA.S_mo_303514_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_303514_c2.main :=
  ⟨sunComplex, bracket_one, G_one, F_complex, fpOne, dpOne⟩

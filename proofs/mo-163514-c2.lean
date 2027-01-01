import OMAStatements.S_mo_163514_c2

open Polynomial OMA.S_mo_163514_c2
noncomputable section

private def blockM (T P n : ℕ) :=
  transfer T false ^ (n-P) * transfer T true ^ (min n P)

private lemma stepM (T P n : ℕ) :
    blockM T P (n+1) = transfer T (decide (n < P)) * blockM T P n := by
  unfold blockM
  by_cases h : n < P
  · simp [h, Nat.sub_eq_zero_of_le (show n+1 ≤ P by omega),
      Nat.sub_eq_zero_of_le h.le, min_eq_left h.le,
      pow_succ']
  · simp [h, show n+1-P = n-P+1 by omega, min_eq_right (show P ≤ n by omega),
      min_eq_right (show P ≤ n+1 by omega), pow_succ', mul_assoc]

private lemma rowM (T : ℕ) (b : Bool) (y : ℤ)
    (hl : -(T : ℤ) < y) (hu : y < T)
    (A : Matrix (State T) (State T) (Polynomial ℚ)) (j : State T) :
    (transfer T b * A) (index T y) j =
    (if b = true ∧ 0 < y then X else 1) *
      (A (index T (y+1)) j + A (index T (y-1)) j) := by
  let z : Polynomial ℚ := if b = true ∧ 0 < y then X else 1
  have e (i : State T) : transfer T b (index T y) i * A i j =
      (if index T (y+1) = i then z * A i j else 0) +
      (if index T (y-1) = i then z * A i j else 0) := by
    have hm : T < (index T y).val ↔ 0 < y := by
      unfold index
      dsimp
      omega
    have ha : (index T y).val + 1 = i.val ↔ index T (y+1) = i := by
      simp only [Fin.ext_iff, index]
      omega
    have hb : i.val + 1 = (index T y).val ↔ index T (y-1) = i := by
      simp only [Fin.ext_iff, index]
      omega
    have hd : index T (y+1) ≠ index T (y-1) := by
      simp only [Ne, Fin.ext_iff, index]
      omega
    simp only [transfer, Matrix.of_apply, hm, ha, hb, z]
    by_cases h : index T (y+1) = i
    · subst i
      simp [Ne.symm hd]
    · by_cases k : index T (y-1) = i <;> simp [h, k]
  rw [Matrix.mul_apply]
  simp_rw [e]
  simp [Finset.sum_add_distrib, mul_add, z]

private lemma splitSum (n : ℕ) (f : (Fin (n+1) → Bool) → Polynomial ℚ) :
    ∑ s, f s = (∑ s : Fin n → Bool, f (Fin.cons true s)) +
      ∑ s : Fin n → Bool, f (Fin.cons false s) := by
  rw [← (Fin.consEquiv (n := n) (fun _ => Bool)).sum_comp f,
    Fintype.sum_prod_type, Fintype.sum_bool]
  rfl

private def ups : (n : ℕ) → (Fin n → Bool) → ℕ
  | 0, _ => 0
  | n+1, s => (if s 0 then 1 else 0) + ups n (Fin.tail s)

private lemma endpoint (P n : ℕ) (s : Fin n → Bool) (y : ℤ) :
    (walk P n s y).1 = y + 2 * (ups n s : ℤ) - n := by
  induction n generalizing y with
  | zero => simp [walk, ups]
  | succ n ih =>
    simp only [walk, ups, ih]
    split <;> omega

private lemma binomial (n : ℕ) :
    (∑ s : Fin n → Bool, (X : Polynomial ℚ) ^ ups n s) = (X+1)^n := by
  induction n with
  | zero => simp [ups]
  | succ n ih =>
    rw [splitSum, pow_succ', add_mul, one_mul, ← ih, Finset.mul_sum]
    simp [ups, pow_add, Fin.tail_cons]

private lemma expandM (T P : ℕ) (x : ℤ) (hx : 0 < x) (ht : x ≤ T)
    (n : ℕ) (y : ℤ) (hl : -(T : ℤ) + n ≤ y) (hu : y + n ≤ T) :
    blockM T P n (index T y) (index T x) =
      ∑ s : Fin n → Bool, if (walk P n s y).1 = x then
        (X : Polynomial ℚ) ^ (walk P n s y).2 else 0 := by
  induction n generalizing y with
  | zero =>
    have he : index T y = index T x ↔ y = x := by
      simp only [Fin.ext_iff, index]
      omega
    simp [blockM, Matrix.one_apply, he, walk]
  | succ n ih =>
    rw [stepM, rowM T _ y (by omega) (by omega),
      ih (y+1) (by omega) (by omega), ih (y-1) (by omega) (by omega),
      splitSum n, mul_add, Finset.mul_sum, Finset.mul_sum]
    simp [walk, Fin.tail_cons, pow_add, mul_ite, apply_ite (fun k : ℕ => (X : Polynomial ℚ)^k)]

private lemma coeffSum {ι : Type} [Fintype ι] (f : ι → Polynomial ℚ) (k : ℕ) :
    (∑ i, f i).coeff k = ∑ i, (f i).coeff k :=
  map_sum (Polynomial.lcoeff ℚ k) f Finset.univ

theorem OMA.solution : type_of% @OMA.S_mo_163514_c2.main := by
  intro T P Q x r hp hx hr he
  have hm := expandM T P x hx (by omega) T 0 (by omega) (by omega)
  rw [blockM, min_eq_right hp] at hm
  unfold probability
  rw [hm, coeffSum, ← Polynomial.coeff_X_add_one_pow ℚ T r,
    ← binomial, coeffSum]
  congr 1
  · apply Finset.sum_congr rfl
    intro s _
    by_cases h : (walk P T s 0).1 = x <;>
      simp [Prod.ext_iff, h, Polynomial.coeff_X_pow, eq_comm (a := Q)]
  · apply Finset.sum_congr rfl
    intro s _
    rw [endpoint, Polynomial.coeff_X_pow]
    split_ifs <;> first | rfl | omega

end

import OMAStatements.S_oeis_a179269_c2
open PowerSeries OMA.S_oeis_a179269_c2
namespace A179269

def T : ℕ → ℕ
  | 0 => 0
  | k+1 => T k + (k+1)

def D : ℕ → ℕ
  | 0 => 0
  | k+1 => D k + T (k+1)

lemma triangular (k : ℕ) : T k * 2 = k*(k+1) := by
  induction k with
  | zero => simp [T]
  | succ k ih => rw [T]; nlinarith

lemma tetra (k : ℕ) : D k * 6 = k*(k+1)*(k+2) := by
  induction k with
  | zero => simp [D]
  | succ k ih => rw [D]; nlinarith [triangular (k+1)]

noncomputable def B (k : ℕ) : PowerSeries ℚ :=
  ∏ i ∈ Finset.range k, ((1 : PowerSeries ℚ) - X ^ T (i+1))

lemma unitB (k : ℕ) : constantCoeff (B k) ≠ 0 := by
  have h : constantCoeff (B k) = 1 := by
    unfold B
    rw [map_prod]
    apply Finset.prod_eq_one
    intro i _
    simp [T, zero_pow (show T i + (i+1) ≠ 0 by omega)]
  rw [h]
  exact one_ne_zero

def P (p g k n : ℕ) : Set (List ℕ) :=
  {l | valid p g l ∧ l.length = k ∧ l.sum = n}

noncomputable def F (p g k : ℕ) : PowerSeries ℚ :=
  (B k)⁻¹ * X ^ (D k + k*p + T k*g)

lemma splitP (p g k n : ℕ) (h : p+g+1 ≤ n) :
    P p g (k+1) n =
      List.cons (p+g+1) '' P (p+g+1) (g+1) k (n-(p+g+1)) ∪
      P p (g+1) (k+1) n := by
  ext l
  cases l with
  | nil => simp [P]
  | cons a l =>
    by_cases ha : a = p+g+1
    · subst a
      have e : p+g+1-p = g+1 := by omega
      simp [P, valid, e, show ¬ p+(g+1) < p+g+1 by omega,
        show (p+g+1+l.sum = n) ↔ l.sum = n-(p+g+1) by omega]
    · simp [P, valid, Ne.symm ha, show (p+g<a) ↔ p+(g+1)<a by omega]

lemma splitF (p g k : ℕ) :
    F p g (k+1) = F (p+g+1) (g+1) k * X^(p+g+1) + F p (g+1) (k+1) := by
  have hb : B (k+1) = B k * (1 - X ^ T (k+1)) := by
    unfold B
    rw [Finset.prod_range_succ]
  have hi : (B (k+1))⁻¹ * (1 - X ^ T (k+1)) = (B k)⁻¹ := by
    calc
      _ = (B (k+1))⁻¹ * (B k * (1 - X ^ T (k+1))) * (B k)⁻¹ := by
        rw [← mul_assoc, mul_right_comm _ (B k), mul_assoc, PowerSeries.mul_inv_cancel (B k) (unitB k), mul_one]
      _ = _ := by rw [← hb, PowerSeries.inv_mul_cancel (B (k+1)) (unitB _), one_mul]
  unfold F
  rw [mul_assoc, ← pow_add,
    show D k + k*(p+g+1) + T k*(g+1) + (p+g+1) =
      D (k+1) + (k+1)*p + T (k+1)*g by rw [D, T]; ring,
    show D (k+1) + (k+1)*p + T (k+1)*(g+1) =
      D (k+1) + (k+1)*p + T (k+1)*g + T (k+1) by ring,
    pow_add _ _ (T (k+1)), ← hi]
  ring

lemma count (k p g n : ℕ) :
    (P p g k n).Finite ∧ ((P p g k n).ncard : ℚ) = coeff n (F p g k) := by
  induction k generalizing p g n with
  | zero =>
    cases n with
    | zero =>
      have e : P p g 0 0 = {[]} := by ext l; cases l <;> simp [P, valid]
      simp [e, F, B, D, T]
    | succ n =>
      have e : P p g 0 (n+1) = ∅ := by ext l; cases l <;> simp [P]
      simp [e, F, B, D, T]
  | succ k ih =>
    induction m : n-g using Nat.strong_induction_on generalizing g with
    | h m rec =>
      by_cases h : p+g+1 ≤ n
      · obtain ⟨ha, ea⟩ := ih (p+g+1) (g+1) (n-(p+g+1))
        obtain ⟨hb, eb⟩ := rec (n-(g+1)) (by omega) (g+1) rfl
        have hd : Disjoint (List.cons (p+g+1) '' P (p+g+1) (g+1) k (n-(p+g+1)))
            (P p (g+1) (k+1) n) := by
          rw [Set.disjoint_left]
          rintro _ ⟨l, _, rfl⟩ hl
          have hh : p+(g+1) < p+g+1 := hl.1.1
          omega
        rw [splitP p g k n h]
        refine ⟨(ha.image _).union hb, ?_⟩
        rw [Set.ncard_union_eq hd (ha.image _) hb, Set.ncard_image_of_injective _ (by
          intro a b e
          exact (List.cons.inj e).2), Nat.cast_add, ea, eb, splitF p g k, map_add,
          coeff_mul_X_pow', if_pos h]
      · have e : P p g (k+1) n = ∅ := by
          ext l
          cases l with
          | nil => simp [P]
          | cons a l => simp [P, valid]; omega
        have ht : 1 ≤ T (k+1) := by rw [T]; omega
        have hn : ¬ D (k+1) + (k+1)*p + T (k+1)*g ≤ n := by
          have hp := Nat.mul_le_mul_right p (show 1 ≤ k+1 by omega)
          have hg := Nat.mul_le_mul_right g ht
          rw [D]
          omega
        simp [e, F, coeff_mul_X_pow', hn]

lemma length_bound {p g : ℕ} {l : List ℕ} (h : valid p g l) : l.length ≤ l.sum := by
  induction l generalizing p g with
  | nil => simp
  | cons a l ih =>
    rw [valid] at h
    have := ih h.2
    simp only [List.length_cons, List.sum_cons]
    omega

lemma identify (k : ℕ) : F 0 0 k = term k := by
  have ht (i : ℕ) : (i+1)*(i+2)/2 = T (i+1) := by
    rw [← triangular (i+1), Nat.mul_div_cancel _ (by decide : 0 < 2)]
  simp only [F, B, term, Nat.mul_zero, Nat.add_zero, ht, ← tetra k,
    Nat.mul_div_cancel _ (by decide : 0 < 6)]
  rw [mul_comm]

end A179269

open A179269 in
theorem OMA.solution : type_of% @OMA.S_oeis_a179269_c2.main := by
  intro n
  have hk (k : ℕ) : ((P 0 0 k n).ncard : ℚ) = coeff n (term k) := by
    rw [← identify, (count k 0 0 n).2]
  refine ⟨hk, ?_⟩
  let S (m : ℕ) := {l : List ℕ | valid 0 0 l ∧ l.sum = n ∧ l.length < m}
  have aux (m : ℕ) : (S m).Finite ∧
      ((S m).ncard : ℚ) = ∑ k ∈ Finset.range m, coeff n (term k) := by
    induction m with
    | zero => simp [S]
    | succ m ih =>
      have e : S (m+1) = S m ∪ P 0 0 m n := by
        ext l
        simp only [S, P, Set.mem_ofPred_eq, Set.mem_union, Nat.lt_succ_iff, le_iff_lt_or_eq]
        tauto
      have hd : Disjoint (S m) (P 0 0 m n) := by
        rw [Set.disjoint_left]
        exact fun l a b => (Nat.ne_of_lt a.2.2) b.2.1
      have hf := (count m 0 0 n).1
      rw [e, Set.ncard_union_eq hd ih.1 hf, Nat.cast_add, ih.2, hk, Finset.sum_range_succ]
      exact ⟨ih.1.union hf, rfl⟩
  have e : {l : List ℕ | valid 0 0 l ∧ l.sum = n} = S (n+1) := by
    ext l
    exact ⟨fun h => ⟨h.1, h.2, Nat.lt_succ_of_le (h.2 ▸ length_bound h.1)⟩,
      fun h => ⟨h.1, h.2.1⟩⟩
  rw [e]
  exact (aux _).2

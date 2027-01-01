import OMAStatements.S_oeis_a051159_c2
open OMA.S_oeis_a051159_c2 Finset
namespace Beck

def B (n k : ℕ) : ℤ := n.choose k * (-1 : ℤ)^k

lemma step (n k : ℕ) : U (n+1) (k+1) = U n (k+1) + (-1 : ℤ)^(n+1) * U n k := by
  unfold U
  rw [elementary]

@[simp] lemma zeroCol (n : ℕ) : U n 0 = 1 := by
  cases n <;> simp [U, elementary]

lemma pairStep (n k : ℕ) : U (2*n+2) (k+2) = U (2*n) (k+2) - U (2*n) k := by
  rw [step, step, step, pow_succ _ (2*n+1), pow_succ _ (2*n), pow_mul]
  norm_num
  ring

lemma evenRow (n k : ℕ) : U (2*n) (2*k) = B n k ∧ U (2*n) (2*k+1) = 0 := by
  induction n generalizing k with
  | zero =>
    cases k <;> simp [U, elementary, B, Nat.mul_succ]
  | succ n ih =>
    rw [Nat.mul_succ]
    cases k with
    | zero =>
      constructor
      · simp [B]
      · change U (2*n+2) (0+1) = 0
        rw [step, step, zeroCol, zeroCol, pow_succ _ (2*n+1), pow_succ _ (2*n), pow_mul]
        have h : U (2*n) 1 = 0 := (ih 0).2
        norm_num [h]
    | succ k =>
      rw [Nat.mul_succ, pairStep, show 2*k+2+1 = 2*k+1+2 by omega, pairStep]
      have he : U (2*n) (2*k+2) = B n (k+1) := by simpa [Nat.mul_succ] using (ih (k+1)).1
      have ho : U (2*n) (2*k+1+2) = 0 := by simpa [Nat.mul_succ] using (ih (k+1)).2
      rw [he, ho, (ih k).1, (ih k).2]
      simp [B, Nat.choose_succ_succ, pow_succ]
      ring

@[simp] lemma ee (n k : ℕ) : U (2*n) (2*k) = B n k := (evenRow n k).1
@[simp] lemma eo (n k : ℕ) : U (2*n) (2*k+1) = 0 := (evenRow n k).2
@[simp] lemma oe (n k : ℕ) : U (2*n+1) (2*k) = B n k := by
  cases k with
  | zero => simp [B]
  | succ k =>
    rw [Nat.mul_succ, step, eo, mul_zero, add_zero, show 2*k+1+1 = 2*(k+1) by omega, ee]
@[simp] lemma oo (n k : ℕ) : U (2*n+1) (2*k+1) = -B n k := by
  rw [step, eo, ee, pow_succ, pow_mul]
  simp

lemma invB (n k : ℕ) : ∑ j ∈ range (n+1), B n j * B j k = identityEntry n k := by
  by_cases h : k ≤ n
  · rw [show n+1 = k+(n-k+1) by omega, sum_range_add]
    have hz : ∑ j ∈ range k, B n j * B j k = 0 := by
      apply sum_eq_zero
      intro j hj
      simp [B, Nat.choose_eq_zero_of_lt (mem_range.mp hj)]
    rw [hz, zero_add]
    calc
      _ = (n.choose k : ℤ) * ((-1 : ℤ)+1)^(n-k) := by
        rw [add_pow, mul_sum]
        apply sum_congr rfl
        intro j _
        have hc : (n.choose (k+j) : ℤ) * (k+j).choose k =
            (n.choose k : ℤ) * (n-k).choose j := by
          exact_mod_cast (show n.choose (k+j) * (k+j).choose k = n.choose k * (n-k).choose j by
            rw [Nat.choose_mul (Nat.le_add_right k j), Nat.add_sub_cancel_left])
        have hs : ((-1 : ℤ)^k)^2 = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul]; simp
        unfold B
        rw [pow_add, one_pow]
        linear_combination ((-1 : ℤ)^j * ((-1 : ℤ)^k)^2) * hc +
          ((n.choose k : ℤ) * (n-k).choose j * (-1 : ℤ)^j) * hs
      _ = _ := by
        by_cases e : n = k
        · subst n; simp [identityEntry]
        · simp [identityEntry, e, zero_pow (show n-k ≠ 0 by omega)]
  · rw [identityEntry, if_neg (by omega)]
    apply sum_eq_zero
    intro j hj
    have := mem_range.mp hj
    simp [B, Nat.choose_eq_zero_of_lt (show j < k by omega)]

lemma pairs (f : ℕ → ℤ) (n : ℕ) :
    ∑ j ∈ range (2*n), f j = ∑ j ∈ range n, (f (2*j) + f (2*j+1)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ, add_assoc]

lemma parity (n : ℕ) : ∃ m, n = 2*m ∨ n = 2*m+1 := ⟨n/2, by omega⟩

lemma invU (n k : ℕ) : triangularProduct U U n k = identityEntry n k := by
  unfold triangularProduct
  obtain ⟨m, rfl | rfl⟩ := parity n
  · have h := sum_range_succ (fun j => U (2*m) j * U j k) (2*m+1)
    rw [eo, zero_mul, add_zero] at h
    rw [← h, show 2*m+1+1 = 2*(m+1) by omega, pairs]
    obtain ⟨l, rfl | rfl⟩ := parity k
    · simp only [ee, eo, zero_mul, add_zero, invB]
      simp [identityEntry]
    · simp [identityEntry, show 2*m ≠ 2*l+1 by omega]
  · rw [show 2*m+1+1 = 2*(m+1) by omega, pairs]
    obtain ⟨l, rfl | rfl⟩ := parity k
    · simp [identityEntry, show 2*m+1 ≠ 2*l by omega]
    · simp only [oe, eo, oo, mul_zero, zero_add, neg_mul_neg, invB]
      simp [identityEntry]

def d (k : ℕ) : ℤ := (-1 : ℤ)^((k+1)/2)

lemma ds (k : ℕ) : d k * d k = 1 := by
  unfold d
  rw [← sq, ← pow_mul, Nat.mul_comm, pow_mul]
  simp

lemma formula (n k : ℕ) : T n k = U n k * d k := by
  obtain ⟨m, rfl | rfl⟩ := parity n <;> obtain ⟨l, rfl | rfl⟩ := parity k <;>
    simp only [ee, eo, oe, oo, T, B, d, show (2*m+1)%2 = 1 by omega,
      show (2*l+1)%2 = 1 by omega, show (2*m+1)/2 = m by omega,
      show (2*l+1)/2 = l by omega, show (2*l+1+1)/2 = l+1 by omega] <;>
    simp [pow_succ] <;>
    have hs : ((-1 : ℤ)^l)^2 = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul]; simp
  all_goals linear_combination - (m.choose l : ℤ) * hs

lemma vu (n k : ℕ) : triangularProduct V U n k = d n * U n k := by
  simp [triangularProduct, V, ite_mul, d]

lemma uv (n k : ℕ) : T n k = triangularProduct U V n k := by
  simp [triangularProduct, V, mul_ite]
  split
  · exact formula n k
  · have h : n < k := by omega
    by_cases e : n/2 < k/2
    · simp [T, Nat.choose_eq_zero_of_lt e]
    · simp [T, Nat.choose_eq_zero_of_lt (show n%2 < k%2 by omega)]

end Beck

open Beck in
theorem OMA.solution : type_of% @OMA.S_oeis_a051159_c2.main := by
  refine ⟨invU, uv, ?_, ?_⟩
  · intro n k
    constructor
    · rw [← invU]
      unfold triangularProduct
      apply sum_congr rfl
      intro j _
      change T n j * triangularProduct V U j k = _
      rw [formula, vu, mul_assoc, ← mul_assoc (d j), ds, one_mul]
    · calc
        _ = d n * triangularProduct U U n k * d k := by
          unfold triangularProduct
          rw [mul_sum, sum_mul]
          apply sum_congr rfl
          intro j _
          change triangularProduct V U n j * T j k = _
          rw [vu, formula]
          ring
        _ = _ := by
          rw [invU, identityEntry]
          split
          · subst k; rw [mul_one, ds]
          · simp
  · intro n k
    rw [formula, abs_mul]
    simp [d]


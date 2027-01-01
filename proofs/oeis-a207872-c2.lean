import OMAStatements.S_oeis_a207872_c2
/-
# Proof: the numerator of Z(n,1/2) is the reversed Zeckendorf word read in binary

Write the digits units-first, bs = [c(0), c(1), ..., c(m)], weight of c(j) being F(j+2).
1. Numerator. For any digit list, atHalf bs * 2^len = 2 * reversedBinary bs (induction on bs:
   reversedBinary (b :: bs) = b * 2^len(bs) + reversedBinary bs, because the foldl accumulator
   is shifted by 2^len). If the leading digit is 1, bs = bs' ++ [true] and
   reversedBinary bs = 2 r + 1 with r = reversedBinary bs', so
   Z(n,1/2) = atHalf bs = (2r + 1) / 2^len(bs'). The numerator 2r + 1 is odd, hence coprime to
   the power of two, so this fraction is already in lowest terms and its numerator is
   2r + 1 = reversedBinary bs (Rat.num_div_eq_of_coprime). This step uses only that the
   leading digit is 1.
2. Existence (Zeckendorf's theorem, greedy form). For n >= 1 let k = Nat.greatestFib n, so
   F(k) <= n < F(k+1) and k >= 2. If n = F(k) take k-2 zeros followed by a one. Otherwise
   r = n - F(k) satisfies 1 <= r < F(k-1); by strong induction r has a digit list bs' with
   leading one, so F(len(bs') + 1) <= r < F(k-1), which gives len(bs') <= k - 3. Pad bs' with
   k - 2 - len(bs') >= 1 zeros and put a one at position k - 2: the value is r + F(k) = n and
   no two ones are adjacent. The sums use fibValue (l1 ++ l2) = fibValue l1 + fibValue l2
   with the weights shifted by len(l1) (Nat.fib_add_two).
Prior work: Clark Kimberling (A207813, A207872, A207873); George Beck (the conjecture, 2020);
the community review note on PR 32378 (numerator reading). Step 1 follows a screening draft from
the same pipeline. Mathlib's Nat.greatestFib is used for step 2.
Statement and proof: @mjkang-estrella with Claude Opus 5.5.
-/
namespace OMA_oeis_a207872_c2_aux
open OMA.S_oeis_a207872_c2

/-! ## The numerator identity -/

lemma foldl_shift (bs : List Bool) (a : ℕ) :
    bs.foldl (fun acc b => 2 * acc + (if b then 1 else 0)) a
      = a * 2 ^ bs.length + bs.foldl (fun acc b => 2 * acc + (if b then 1 else 0)) 0 := by
  induction bs generalizing a with
  | nil => simp
  | cons b bs ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih, ih (2 * 0 + _)]
    ring

lemma rb_cons (b : Bool) (bs : List Bool) :
    reversedBinary (b :: bs) = (if b then 1 else 0) * 2 ^ bs.length + reversedBinary bs := by
  unfold reversedBinary
  rw [List.foldl_cons, foldl_shift]
  simp

lemma atHalf_mul (bs : List Bool) :
    atHalf bs * 2 ^ bs.length = 2 * (reversedBinary bs : ℚ) := by
  induction bs with
  | nil => simp [atHalf, reversedBinary]
  | cons b bs ih =>
    rw [atHalf, rb_cons, List.length_cons, pow_succ]
    push_cast
    linear_combination ih

lemma rb_append_true (bs : List Bool) :
    reversedBinary (bs ++ [true]) = 2 * reversedBinary bs + 1 := by
  simp [reversedBinary, List.foldl_append]

lemma num_eq (bs : List Bool) (hlast : bs.getLast? = some true) :
    (atHalf bs).num = reversedBinary bs := by
  obtain ⟨bs', rfl⟩ := List.getLast?_eq_some_iff.mp hlast
  have h := atHalf_mul (bs' ++ [true])
  rw [rb_append_true, List.length_append, List.length_singleton, pow_succ] at h
  have hq : atHalf (bs' ++ [true])
      = ((2 * reversedBinary bs' + 1 : ℕ) : ℤ) / ((2 ^ bs'.length : ℕ) : ℤ) := by
    have hpos : (2 : ℚ) ^ bs'.length ≠ 0 := by positivity
    push_cast
    field_simp
    push_cast at h
    linarith
  rw [hq, rb_append_true]
  rw [Rat.num_div_eq_of_coprime]
  · positivity
  · simp only [Int.natAbs_natCast]
    exact Nat.Coprime.pow_right _ (Odd.coprime_two_right (by simp))

/-! ## Existence of the Zeckendorf digit list -/

lemma fv_append (l₁ l₂ : List Bool) (a : ℕ) :
    fibValue (l₁ ++ l₂) (Nat.fib a) (Nat.fib (a + 1))
      = fibValue l₁ (Nat.fib a) (Nat.fib (a + 1))
        + fibValue l₂ (Nat.fib (a + l₁.length)) (Nat.fib (a + l₁.length + 1)) := by
  induction l₁ generalizing a with
  | nil => simp [fibValue]
  | cons b l ih =>
    simp only [List.cons_append, fibValue, List.length_cons]
    rw [← Nat.fib_add_two, ih (a + 1)]
    have e1 : a + 1 + l.length = a + (l.length + 1) := by omega
    have e2 : a + 1 + 1 = a + 2 := rfl
    rw [e1, e2]
    omega

lemma fv_replicate_false (p f g : ℕ) : fibValue (List.replicate p false) f g = 0 := by
  induction p generalizing f g with
  | zero => simp [fibValue]
  | succ p ih => simp [List.replicate_succ, fibValue, ih]

lemma fv_pad_true (p a : ℕ) :
    fibValue (List.replicate p false ++ [true]) (Nat.fib a) (Nat.fib (a + 1))
      = Nat.fib (a + p) := by
  rw [fv_append, fv_replicate_false, List.length_replicate]
  simp [fibValue]

lemma fv_lower (bs : List Bool) (h : bs.getLast? = some true) (a : ℕ) :
    Nat.fib (a + bs.length - 1) ≤ fibValue bs (Nat.fib a) (Nat.fib (a + 1)) := by
  obtain ⟨bs', rfl⟩ := List.getLast?_eq_some_iff.mp h
  rw [fv_append]
  simp only [List.length_append, List.length_singleton, fibValue, if_true, add_zero]
  have : a + (bs'.length + 1) - 1 = a + bs'.length := by omega
  rw [this]
  omega

lemma noAdj_false_cons (l : List Bool) : noAdjacent (false :: l) = noAdjacent l := by
  cases l with
  | nil => rfl
  | cons c l => simp [noAdjacent]

lemma noAdj_append_false (l r : List Bool) :
    noAdjacent (l ++ false :: r) = (noAdjacent l && noAdjacent r) := by
  induction l with
  | nil => simp [noAdj_false_cons, noAdjacent]
  | cons x l ih =>
    cases l with
    | nil => simp [noAdjacent, noAdj_false_cons]
    | cons y l' =>
      simp only [List.cons_append, noAdjacent] at ih ⊢
      rw [ih, Bool.and_assoc]

lemma noAdj_pad_true (p : ℕ) : noAdjacent (List.replicate p false ++ [true]) = true := by
  induction p with
  | zero => rfl
  | succ p ih => rw [List.replicate_succ, List.cons_append, noAdj_false_cons, ih]

lemma fib3 : Nat.fib 3 = 2 := by decide

lemma exists_rep : ∀ n : ℕ, 1 ≤ n →
    ∃ bs : List Bool, bs.getLast? = some true ∧ noAdjacent bs = true ∧ fibValue bs 1 2 = n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn
  set k := Nat.greatestFib n with hk
  have hfk : Nat.fib k ≤ n := Nat.fib_greatestFib_le n
  have hlt : n < Nat.fib (k + 1) := Nat.lt_fib_greatestFib_add_one n
  have hk2 : 2 ≤ k := by
    by_contra hcon
    interval_cases k <;> simp_all
  have hrec : Nat.fib (k + 1) = Nat.fib (k - 1) + Nat.fib k := by
    have := Nat.fib_add_two (n := k - 1)
    rw [show k - 1 + 2 = k + 1 by omega, show k - 1 + 1 = k by omega] at this
    exact this
  have hfkpos : 0 < Nat.fib k := Nat.fib_pos.mpr (by omega)
  rcases Nat.eq_zero_or_pos (n - Nat.fib k) with h0 | hpos
  · refine ⟨List.replicate (k - 2) false ++ [true], by simp, noAdj_pad_true _, ?_⟩
    have := fv_pad_true (k - 2) 2
    rw [Nat.fib_two, fib3, show 2 + (k - 2) = k by omega] at this
    rw [this]; omega
  · obtain ⟨bs', hl, hna, hfv⟩ := ih (n - Nat.fib k) (by omega) hpos
    have hlow := fv_lower bs' hl 2
    rw [Nat.fib_two, fib3, hfv] at hlow
    have hlen : bs'.length + 3 ≤ k := by
      by_contra hcon
      have : Nat.fib (k - 1) ≤ Nat.fib (2 + bs'.length - 1) := Nat.fib_mono (by omega)
      omega
    refine ⟨bs' ++ (List.replicate (k - 2 - bs'.length) false ++ [true]), by simp, ?_, ?_⟩
    · obtain ⟨q, hq⟩ : ∃ q, k - 2 - bs'.length = q + 1 := ⟨k - 3 - bs'.length, by omega⟩
      rw [hq, List.replicate_succ, List.cons_append, noAdj_append_false, hna, noAdj_pad_true]
      rfl
    · have h1 := fv_append bs' (List.replicate (k - 2 - bs'.length) false ++ [true]) 2
      rw [fv_pad_true, show 2 + bs'.length + (k - 2 - bs'.length) = k by omega] at h1
      rw [Nat.fib_two, fib3] at h1
      rw [h1, hfv]; omega

end OMA_oeis_a207872_c2_aux

theorem OMA.solution : type_of% @OMA.S_oeis_a207872_c2.main := by
  intro n hn
  exact ⟨OMA_oeis_a207872_c2_aux.exists_rep n hn,
    fun bs hl _ _ => OMA_oeis_a207872_c2_aux.num_eq bs hl⟩

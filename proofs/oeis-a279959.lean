import OMAStatements.S_oeis_a279959
-- oeis-a279959: shorter proof (unused auxiliary lemmas removed)
-- Credit: @yongukpark

namespace OMA.S_oeis_a279959

-- Outside the central 5×5 square the configuration is uniform.
-- Only this square and its immediate neighbours need a local transition check.
def W : ℕ := 2

def decode (s : Bool × List ℕ) (p : ℤ × ℤ) : Bool :=
  if -(W : ℤ) ≤ p.1 ∧ p.1 ≤ W ∧ -(W : ℤ) ≤ p.2 ∧ p.2 ≤ W then
    (s.2.getD (p.2 + W).toNat 0).testBit (p.1 + W).toNat
  else s.1

lemma dout (s : Bool × List ℕ) (x y : ℤ) (h : x < -W ∨ W < x ∨ y < -W ∨ W < y) :
    decode s (x, y) = s.1 := if_neg (by dsimp only; omega)

def ok (s s' : Bool × List ℕ) : Bool :=
  (s'.1 == rule s.1 (cond s.1 4 0)) && (List.range (2 * W + 3)).all fun i => (List.range (2 * W + 3)).all fun j =>
    let p : ℤ × ℤ := (i - W - 1, j - W - 1)
    decode s' p == rule (decode s p) ((nbrs p).countP (decode s))

lemma stp {s s' : Bool × List ℕ} (h : ok s s' = true) (x y : ℤ) :
    rule (decode s (x, y)) ((nbrs (x, y)).countP (decode s)) = decode s' (x, y) := by
  simp only [ok, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  by_cases hw : -(W : ℤ) - 1 ≤ x ∧ x ≤ W + 1 ∧ -(W : ℤ) - 1 ≤ y ∧ y ≤ W + 1
  · have := h.2 (x + W + 1).toNat (by omega) (y + W + 1).toNat (by omega)
    rwa [show ((x + W + 1).toNat : ℤ) - W - 1 = x by omega,
      show ((y + W + 1).toNat : ℤ) - W - 1 = y by omega, eq_comm] at this
  · simp (disch := omega) only [nbrs, List.countP_cons, List.countP_nil, dout, h.1]
    cases s.1 <;> rfl

def stages : List (Bool × List ℕ) :=
  [(false, [0, 0, 4, 0, 0]),
    (true, [31, 31, 27, 31, 31]),
    (false, [0, 4, 10, 4, 0]),
    (true, [31, 27, 17, 27, 31]),
    (false, [4, 4, 31, 4, 4])]

def ix (t : ℕ) : ℕ := if t < 3 then t else 3 + (t - 3) % 2

lemma hok : ((List.range (2 * W + 1)).all fun i => (List.range (2 * W + 1)).all fun j =>
    decode (stages.getD 0 default) (i - W, j - W) == decide (((i : ℤ) - W, (j : ℤ) - W) = (0, 0))) ∧
    ∀ i < 5, ok (stages.getD i default) (stages.getD (ix (i + 1)) default) := by
  decide +kernel

lemma key (t : ℕ) : state t = decode (stages.getD (ix t) default) := by
  induction t with
  | zero =>
    funext ⟨x, y⟩
    have h := hok.1
    simp only [beq_iff_eq, List.all_eq_true, List.mem_range] at h
    by_cases hw : -(W : ℤ) ≤ x ∧ x ≤ W ∧ -(W : ℤ) ≤ y ∧ y ≤ W
    · have := h (x + W).toNat (by omega) (y + W).toNat (by omega)
      rwa [show ((x + W).toNat : ℤ) - W = x by omega, show ((y + W).toNat : ℤ) - W = y by omega, eq_comm] at this
    · rw [dout _ _ _ (by omega)]
      simp [state, ix, stages]
      omega
  | succ t ih =>
    funext ⟨x, y⟩
    have := stp (hok.2 (ix t) (by unfold ix; split_ifs <;> omega)) x y
    rwa [show ix (ix t + 1) = ix (t + 1) by unfold ix; split_ifs <;> omega, ← ih] at this

lemma period (t : ℕ) (ht : 3 ≤ t) : state (t + 2) = state t := by
  rw [key, key, show ix (t + 2) = ix t by unfold ix; split_ifs <;> omega]

def bgOf (t : ℕ) : Bool := decide (t % 2 = 1)

lemma outside (t : ℕ) (ht : 3 ≤ t) (p : ℤ × ℤ)
    (hp : ¬ (-(W : ℤ) ≤ p.1 ∧ p.1 ≤ W ∧ -(W : ℤ) ≤ p.2 ∧ p.2 ≤ W)) : state t p = bgOf t := by
  rw [key, decode, if_neg hp, ix, if_neg (by omega), bgOf]
  rcases Nat.mod_two_eq_zero_or_one (t - 3) with e | e
  · rw [e, show t % 2 = 1 by omega]
    rfl
  · rw [e, show t % 2 = 0 by omega]
    rfl

lemma vals : a 0 = 1 ∧ a 1 = 10 ∧ a 2 = 10 ∧ a 3 = 1100 ∧ a 4 = 111 ∧ a 5 = 111100 ∧ a 6 = 111 := by
  simp only [a, key]
  decide +kernel

lemma low_form (n : ℕ) :
    a n = ∑ d ∈ Finset.range (n + 1), if state n (-(d : ℤ), 0) then 10 ^ d else 0 := by
  unfold a
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd' : d < n + 1 := Finset.mem_range.mp hd
  rw [show n + 1 - 1 - d = n - d by omega, show n - (n - d) = d by omega]
  congr 2
  push_cast [show d ≤ n by omega]
  ring

lemma rel (n : ℕ) (hn : 3 ≤ n) :
    a (n + 2) = a n + (if bgOf n then ∑ j ∈ Finset.range 2, 10 ^ (n + 1 + j) else 0) := by
  rw [low_form, low_form, show n + 2 + 1 = (n + 1) + 2 by ring, Finset.sum_range_add,
    period n (by omega)]
  congr 1
  have h : ∀ j ∈ Finset.range 2,
      (if state n (-((n + 1 + j : ℕ) : ℤ), 0) then 10 ^ (n + 1 + j) else 0) =
      if bgOf n then 10 ^ (n + 1 + j) else 0 := by
    intro j _
    rw [outside n (by omega) _ (by unfold W; push_cast; omega)]
  rw [Finset.sum_congr rfl h]
  cases bgOf n <;> simp

-- Advancing by two leaves the same inner pattern. The two new
-- background digits are both zero on even rows and both one on odd rows.
lemma closed (n : ℕ) (hn : 3 ≤ n) :
    (a n : ℚ) = if n % 2 = 0 then 111 else 10 * (10 ^ n - 10) / 9 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < 5
    · interval_cases n <;> norm_num [vals]
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    rw [rel k (by omega)]
    simp only [bgOf, decide_eq_true_eq, Finset.sum_range_succ, Finset.sum_range_zero]
    push_cast
    rw [ih k (by omega) (by omega)]
    rcases Nat.mod_two_eq_zero_or_one k with e | e <;>
      simp (disch := omega) only [if_pos, if_neg, pow_add] <;> ring

lemma recQ (n : ℕ) (hn : 7 ≤ n) :
    (a n : ℚ) = 101 * a (n - 2) - 100 * a (n - 4) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 7 := ⟨n - 7, by omega⟩
  rcases Nat.mod_two_eq_zero_or_one k with e | e <;>
    simp (disch := omega) only [closed, Nat.reduceSubDiff, if_pos, if_neg, pow_add] <;> ring

end OMA.S_oeis_a279959

open OMA.S_oeis_a279959 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a279959.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n hn he
    rw [closed n (by omega), if_pos (Nat.even_iff.mp he)]
  · intro n hn ho
    have := Nat.odd_iff.mp ho
    rw [closed n (by omega), if_neg (by omega)]
  · intro n hn
    qify
    exact recQ n hn
  · rw [A, eq_mul_inv_iff_mul_eq (by simp),
      show ((1-X)*(1+X)*(1-10*X)*(1+10*X) : ℚ⟦X⟧) = 1-101*X^2+100*X^4 by ring]
    ext (_|_|_|_|_|_|_|k) <;>
      simp [vals, mul_add, mul_sub, ← mul_assoc, coeff_mul_X_pow', coeff_one, ← map_ofNat C] <;> norm_num
    have h := recQ (k+7) (by omega)
    simp [Nat.add_assoc] at h ⊢
    linarith only [h]

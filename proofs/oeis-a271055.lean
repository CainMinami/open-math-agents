import OMAStatements.S_oeis_a271055

namespace OMA.S_oeis_a271055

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
  · simp only [nbrs, List.countP_cons, List.countP_nil, dout s x y (by omega), dout s' x y (by omega),
      dout s (x + 1) y (by omega), dout s (x - 1) y (by omega), dout s x (y + 1) (by omega),
      dout s x (y - 1) (by omega), h.1]
    cases s.1 <;> rfl

def stages : List (Bool × List ℕ) :=
  [(false, [0, 0, 4, 0, 0]),
    (true, [31, 27, 21, 27, 31]),
    (false, [0, 4, 14, 4, 0]),
    (true, [27, 17, 0, 17, 27])]

def ix (t : ℕ) : ℕ := if t < 2 then t else 2 + (t - 2) % 2

lemma hok : ((List.range (2 * W + 1)).all fun i => (List.range (2 * W + 1)).all fun j =>
    decode (stages.getD 0 default) (i - W, j - W) == decide (((i : ℤ) - W, (j : ℤ) - W) = (0, 0))) ∧
    ∀ i < 4, ok (stages.getD i default) (stages.getD (ix (i + 1)) default) := by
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

lemma vals : ∀ n ≤ 2, a n = ([1, 5, 36] : List ℕ).getD n 0 := by
  intro n hn
  simp only [a, key]
  revert n
  decide +kernel

lemma v0 : a 0 = 1 := vals 0 (by norm_num)
lemma v1 : a 1 = 5 := vals 1 (by norm_num)
lemma v2 : a 2 = 36 := vals 2 (by norm_num)

/-! ## Counting ON cells: outside the window every cell shows the background -/

/-- The number of ON cells of stage `n` in the square `[-n, n]²`. -/
def cnt (n : ℕ) : ℕ :=
  ∑ x ∈ Finset.range (2 * n + 1), ∑ y ∈ Finset.range (2 * n + 1),
    if state n ((x : ℤ) - n, (y : ℤ) - n) then 1 else 0

lemma sum_window (g : ℤ → ℤ) (hg : ∀ z : ℤ, (W : ℤ) < z ∨ z < -(W : ℤ) → g z = 0) (n : ℕ)
    (hn : W ≤ n) :
    ∑ x ∈ Finset.range (2 * n + 1), g ((x : ℤ) - n) =
      ∑ i ∈ Finset.range (2 * W + 1), g ((i : ℤ) - W) := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ', hg _ (by push_cast; omega), hg _ (by push_cast; omega), add_zero,
      add_zero, ← ih]
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 1
    push_cast
    ring

lemma sum_window2 (g : ℤ → ℤ → ℤ)
    (hg : ∀ x y : ℤ, (W : ℤ) < x ∨ x < -(W : ℤ) ∨ (W : ℤ) < y ∨ y < -(W : ℤ) → g x y = 0) (n : ℕ)
    (hn : W ≤ n) :
    ∑ x ∈ Finset.range (2 * n + 1), ∑ y ∈ Finset.range (2 * n + 1), g ((x : ℤ) - n) ((y : ℤ) - n) =
      ∑ i ∈ Finset.range (2 * W + 1), ∑ j ∈ Finset.range (2 * W + 1), g ((i : ℤ) - W) ((j : ℤ) - W) := by
  have h1 : ∀ x ∈ Finset.range (2 * n + 1),
      ∑ y ∈ Finset.range (2 * n + 1), g ((x : ℤ) - n) ((y : ℤ) - n) =
        ∑ j ∈ Finset.range (2 * W + 1), g ((x : ℤ) - n) ((j : ℤ) - W) :=
    fun x _ => sum_window (g ((x : ℤ) - n)) (fun z hz => hg _ _ (by omega)) n hn
  rw [Finset.sum_congr rfl h1]
  exact sum_window (fun z => ∑ j ∈ Finset.range (2 * W + 1), g z ((j : ℤ) - W))
    (fun z hz => Finset.sum_eq_zero fun j _ => hg _ _ (by omega)) n hn

/-- A cell minus the background, as an integer. -/
def dl (x y : ℤ) : ℤ := (if decode (stages.getD 3 default) (x, y) then 1 else 0) - 1

lemma cntn1 (n : ℕ) (h1 : 2 ≤ n) (h2 : n % 2 = 1) :
    (cnt n : ℚ) = (2 * (n : ℚ) + 1) ^ 2 - 13 := by
  have hk : ix n = 3 := by unfold ix; split_ifs <;> omega
  have hd : ∑ i ∈ Finset.range (2 * W + 1), ∑ j ∈ Finset.range (2 * W + 1),
      dl ((i : ℤ) - W) ((j : ℤ) - W) = -13 := by decide +kernel
  have far (x y : ℤ) (h : (W : ℤ) < x ∨ x < -(W : ℤ) ∨ (W : ℤ) < y ∨ y < -(W : ℤ)) :
      dl x y = 0 := by
    unfold dl
    exact sub_eq_zero.mpr (if_pos ((dout (stages.getD 3 default) x y (by omega)).trans rfl))
  have e (x y : ℤ) : (if state n (x, y) then (1 : ℤ) else 0) = 1 + dl x y := by
    rw [key, hk, dl]
    ring
  have h : (cnt n : ℤ) = (2 * (n : ℤ) + 1) ^ 2 - 13 := by
    unfold cnt
    push_cast
    simp only [e]
    rw [Finset.sum_congr rfl (fun x _ => Finset.sum_add_distrib), Finset.sum_add_distrib,
      sum_window2 dl far n h1, hd]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    ring
  qify at h
  exact h

lemma cfn0 (n : ℕ) (h1 : 2 ≤ n) :
    (a n : ℚ) = 1 * (2 * (2 : ℚ) ^ n - 1) ^ 2 + (-13 : ℚ) := by
  have hp : 2 ^ 2 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) h1
  have hs : 2 ≤ 2 ^ n - 1 := by norm_num at hp; omega
  have hr : (2 ^ n - 1) % 2 = 1 := by
    obtain ⟨k, hk⟩ : ∃ k, 2 ^ n = 2 * k := ⟨2 ^ (n - 1), by
      rw [← pow_succ']; congr 1; omega⟩
    omega
  have h := cntn1 (2 ^ n - 1) hs hr
  have hc : ((2 ^ n - 1 : ℕ) : ℚ) = (2 : ℚ) ^ n - 1 := by
    rw [Nat.cast_sub Nat.one_le_two_pow]; push_cast; ring
  show (cnt (2 ^ n - 1) : ℚ) = _
  rw [h, hc]
  ring

/-- a(n) = 4*4^n - 4*2^n - 12, n>1 -/
theorem closed0 (n : ℕ) (hn : 2 ≤ n) : (a n : ℚ) = ((((4 : ℚ) * ((4 : ℚ) ^ n)) - ((4 : ℚ) * ((2 : ℚ) ^ n))) - (12 : ℚ)) := by
  rw [cfn0 n hn, show (4 : ℚ) ^ n = (2 ^ n) ^ 2 by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num]
  ring

/-- a(n) = 7*a(n-1) - 14*a(n-2) + 8*a(n-3) for n>4 -/
theorem recurrence1 (n : ℕ) (hn : 5 ≤ n) : (a n : ℤ) = ((((7 : ℤ) * (a (n - 1) : ℤ)) - ((14 : ℤ) * (a (n - 2) : ℤ))) + ((8 : ℤ) * (a (n - 3) : ℤ))) := by
  qify
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp (disch := decide) only [Nat.add_sub_assoc, Nat.reduceSub]
  simp (disch := omega) only [closed0, pow_add]
  ring

lemma v3 : a 3 = 212 := by
  have h : (a 3 : ℚ) = 212 := by rw [closed0 3 (by decide)]; norm_num
  exact_mod_cast h

lemma v4 : a 4 = 948 := by
  have h : (a 4 : ℚ) = 948 := by rw [closed0 4 (by decide)]; norm_num
  exact_mod_cast h

open PowerSeries in
/-- G.f.: (1 - 2*x + 15*x^2 + 22*x^3 - 72*x^4) / ((1 - x)*(1 - 2*x)*(1 - 4*x)) -/
theorem gf2 : PowerSeries.mk (fun n => (a n : ℚ)) = ((1 - 2*X + 15*X ^ 2 + 22*X ^ 3 - 72*X ^ 4)) * (((1 - X)*(1 - 2*X)*(1 - 4*X)))⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq (by simp), show (((1 - X)*(1 - 2*X)*(1 - 4*X)) : ℚ⟦X⟧) = 1 - 7 * X ^ 1 + 14 * X ^ 2 - 8 * X ^ 3 by ring]
  ext n
  simp only [mul_sub, mul_add, mul_one, ← map_ofNat (C (R := ℚ)), map_add, map_sub, coeff_C_mul,
    mul_left_comm _ (C _), coeff_mul_X_pow', coeff_X, coeff_C, coeff_one, coeff_mk]
  rcases Nat.lt_or_ge n 5 with hn | hn
  · interval_cases n <;> norm_num [v0, v1, v2, v3, v4]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
    have hr := recurrence1 _ hn
    qify at hr
    simp at hr ⊢
    linear_combination hr

/-! ## The statement's definitions and the bridge -/

open PowerSeries

/-- The site's problem, as stated in `main`. -/
theorem conj : type_of% @main := by
  exact ⟨closed0, recurrence1, gf2⟩

end OMA.S_oeis_a271055

theorem OMA.solution : type_of% @OMA.S_oeis_a271055.main :=
  OMA.S_oeis_a271055.conj

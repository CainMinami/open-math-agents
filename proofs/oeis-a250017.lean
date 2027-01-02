import OMAStatements.S_oeis_a250017

/-!
# Proof of OEIS A250017

The transition operator `advance` on the 80-state DAG is nilpotent of index 9,
since every valid strict transition increases the number of occupied positions
among the 8 total positions. Expressing `ways q s` in the binomial basis
`∑ k < 9, q.choose k * P k s` reduces `total n` to an explicit degree-8
polynomial in `n`, from which the 9th-order difference recurrence and the
rational generating function follow directly.
-/

namespace OMA.A250017Proof

open OMA.S_oeis_a250017 PowerSeries

private def edges' (s : State) : List (State × ℕ) :=
  (List.finRange 80).filterMap fun t =>
    let w := OMA.S_oeis_a250017.multiplicity s t
    if w = 0 then none else some (t, w)

private def weighted' : List (State × ℕ) → (State → ℕ) → ℕ
  | [], _ => 0
  | (t, w) :: rest, f => w * f t + weighted' rest f

private def advance' (f : State → ℕ) (s : State) : ℕ :=
  weighted' (edges' s) f

private lemma ways_succ_eq_aux
    (e : State → List (State × ℕ))
    (w : List (State × ℕ) → (State → ℕ) → ℕ)
    (hw_nil : ∀ f, w [] f = 0)
    (hw_cons : ∀ t m rest f, w ((t, m) :: rest) f = m * f t + w rest f)
    (he : ∀ s, e s = edges' s)
    (hstep : ∀ q s, ways (q + 1) s = ways q s + w (e s) (ways q))
    (q : ℕ) (s : State) :
    ways (q + 1) s = ways q s + advance' (ways q) s := by
  have hw : ∀ l f, w l f = weighted' l f := by
    intro l f
    induction l with
    | nil => exact hw_nil f
    | cons p rest ih =>
      rcases p with ⟨t, m⟩
      rw [hw_cons, weighted', ih]
  rw [hstep, he, hw]
  rfl

private lemma ways_succ_eq (q : ℕ) (s : State) :
    ways (q + 1) s = ways q s + advance' (ways q) s :=
  ways_succ_eq_aux _ _ (fun _ => rfl) (fun _ _ _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) q s

private lemma weighted'_add (l : List (State × ℕ)) (f g : State → ℕ) :
    weighted' l (fun t => f t + g t) = weighted' l f + weighted' l g := by
  induction l with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨t, w⟩
    simp only [weighted', ih]
    ring

private lemma weighted'_mul (l : List (State × ℕ)) (c : ℕ) (f : State → ℕ) :
    weighted' l (fun t => c * f t) = c * weighted' l f := by
  induction l with
  | nil => simp [weighted']
  | cons p rest ih =>
    rcases p with ⟨t, w⟩
    simp only [weighted', ih]
    ring

private lemma weighted'_zero (l : List (State × ℕ)) :
    weighted' l (fun _ => 0) = 0 := by
  induction l with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨t, w⟩
    simp [weighted', ih]

private lemma advance'_sum (n : ℕ) (c : ℕ → ℕ) (F : ℕ → State → ℕ) (s : State) :
    advance' (fun t => ∑ k ∈ Finset.range n, c k * F k t) s =
      ∑ k ∈ Finset.range n, c k * advance' (F k) s := by
  induction n with
  | zero =>
    simp [advance', weighted'_zero]
  | succ n ih =>
    simp_rw [Finset.sum_range_succ]
    rw [advance', weighted'_add, weighted'_mul, ← advance', ← advance', ih]

private def pRows : List (List ℕ) := [
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0],
  [20, 10, 10, 4, 10, 10, 4, 4, 10, 4, 10, 4, 4, 4, 4, 4, 10, 4, 4, 4, 4, 4, 4, 4, 4, 1, 4, 4, 4, 4, 4, 6, 4, 4, 8, 4, 8, 14, 14, 6, 4, 4, 14, 6, 4, 6, 6, 2, 30, 14, 14, 6, 14, 6, 6, 2, 14, 6, 6, 2, 6, 2, 2, 0, 14, 6, 6, 2, 6, 2, 2, 0, 6, 2, 2, 0, 2, 0, 0, 0],
  [852, 290, 302, 84, 302, 168, 84, 44, 290, 96, 168, 44, 84, 44, 44, 24, 329, 93, 96, 44, 96, 56, 56, 24, 93, 26, 56, 24, 44, 24, 24, 6, 116, 56, 84, 24, 84, 36, 36, 6, 56, 24, 36, 6, 24, 6, 6, 0, 150, 36, 36, 6, 36, 6, 6, 0, 36, 6, 6, 0, 6, 0, 0, 0, 36, 6, 6, 0, 6, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0],
  [9984, 2388, 2532, 504, 2532, 768, 552, 144, 2388, 576, 768, 144, 504, 144, 144, 24, 2688, 552, 594, 144, 594, 162, 162, 24, 552, 126, 162, 24, 144, 24, 24, 0, 676, 162, 192, 24, 192, 24, 24, 0, 162, 24, 24, 0, 24, 0, 0, 0, 240, 24, 24, 0, 24, 0, 0, 0, 24, 0, 0, 0, 0, 0, 0, 0, 24, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [47712, 7788, 8112, 1080, 8112, 1296, 1152, 120, 7788, 1152, 1296, 120, 1080, 120, 120, 0, 8376, 1134, 1188, 120, 1188, 120, 120, 0, 1134, 120, 120, 0, 120, 0, 0, 0, 1260, 120, 120, 0, 120, 0, 0, 0, 120, 0, 0, 0, 0, 0, 0, 0, 120, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [105216, 10584, 10800, 720, 10800, 720, 720, 0, 10584, 720, 720, 0, 720, 0, 0, 0, 10944, 720, 720, 0, 720, 0, 0, 0, 720, 0, 0, 0, 0, 0, 0, 0, 720, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [106704, 5040, 5040, 0, 5040, 0, 0, 0, 5040, 0, 0, 0, 0, 0, 0, 0, 5040, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [40320, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
]

private def pVal (k : ℕ) (s : State) : ℕ :=
  (pRows.getD k []).getD s.val 0

private lemma pVal_zero : ∀ s : State, pVal 0 s = ways 0 s := by decide

private lemma pVal_step :
    ∀ k : Fin 9, ∀ s : State, advance' (pVal k.val) s = pVal (k.val + 1) s := by decide +kernel

private lemma pVal_nine (s : State) : pVal 9 s = 0 := rfl

private lemma ways_eq (q : ℕ) (s : State) :
    ways q s = ∑ k ∈ Finset.range 9, q.choose k * pVal k s := by
  induction q generalizing s with
  | zero =>
    rw [Finset.sum_range_succ', Nat.choose_zero_right, one_mul]
    have hrest : ∑ k ∈ Finset.range 8, Nat.choose 0 (k + 1) * pVal (k + 1) s = 0 := by
      apply Finset.sum_eq_zero
      intro k _
      simp
    rw [hrest, zero_add, pVal_zero]
  | succ q ih =>
    rw [ways_succ_eq]
    have hfun : ways q = fun t => ∑ k ∈ Finset.range 9, q.choose k * pVal k t := funext ih
    rw [hfun, advance'_sum]
    dsimp only
    have hadv : ∀ k ∈ Finset.range 9,
        q.choose k * advance' (pVal k) s = q.choose k * pVal (k + 1) s := by
      intro k hk
      rw [Finset.mem_range] at hk
      rw [pVal_step ⟨k, hk⟩ s]
    rw [Finset.sum_congr rfl hadv]
    rw [Finset.sum_range_succ' (fun k => q.choose k * pVal k s) 8]
    rw [Finset.sum_range_succ (fun k => q.choose k * pVal (k + 1) s) 8]
    rw [pVal_nine, mul_zero, add_zero]
    rw [Finset.sum_range_succ' (fun k => (q + 1).choose k * pVal k s) 8]
    simp only [Nat.choose_zero_right, one_mul]
    rw [add_right_comm, ← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    rw [Nat.choose_succ_succ]
    ring

private lemma cast_descFactorial (m k : ℕ) :
    (m.descFactorial k : ℚ) = ∏ i ∈ Finset.range k, ((m : ℚ) - i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, Finset.prod_range_succ, Nat.cast_mul, ih]
    by_cases h : k ≤ m
    · rw [Nat.cast_sub h]
      ring
    · have hlt : m < k := by omega
      have hz : m.descFactorial k = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr hlt
      have hp : ∏ i ∈ Finset.range k, ((m : ℚ) - i) = 0 := by
        rw [← ih, hz, Nat.cast_zero]
      rw [hp, mul_zero, zero_mul]

private lemma cast_choose (m k : ℕ) :
    (m.choose k : ℚ) = (∏ i ∈ Finset.range k, ((m : ℚ) - i)) / (k.factorial : ℚ) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose m k
  have hq : (m.descFactorial k : ℚ) = (k.factorial : ℚ) * (m.choose k : ℚ) := by
    exact_mod_cast h
  have hf : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [← cast_descFactorial, hq, mul_div_cancel_left₀ _ hf]

private lemma total_poly (n : ℕ) :
    total n = (n : ℚ) ^ 8 + 41 / 35 * (n : ℚ) ^ 7 + 56 / 15 * (n : ℚ) ^ 6 +
      22 / 5 * (n : ℚ) ^ 5 + 19 / 3 * (n : ℚ) ^ 4 + 17 / 5 * (n : ℚ) ^ 3 -
      16 / 15 * (n : ℚ) ^ 2 + 36 / 35 * (n : ℚ) := by
  unfold total
  rw [ways_eq]
  push_cast
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have hp : pVal 0 0 = 0 ∧ pVal 1 0 = 0 ∧ pVal 2 0 = 20 ∧ pVal 3 0 = 852 ∧
      pVal 4 0 = 9984 ∧ pVal 5 0 = 47712 ∧ pVal 6 0 = 105216 ∧ pVal 7 0 = 106704 ∧
      pVal 8 0 = 40320 := by decide
  rw [hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1,
    hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2]
  simp only [cast_choose, Finset.prod_range_succ, Finset.prod_range_zero, Nat.factorial]
  push_cast
  ring

private lemma total_rec (n : ℕ) :
    total (n + 9) = 9 * total (n + 8) - 36 * total (n + 7) + 84 * total (n + 6) -
      126 * total (n + 5) + 126 * total (n + 4) - 84 * total (n + 3) +
      36 * total (n + 2) - 9 * total (n + 1) + total n := by
  simp only [total_poly]
  push_cast
  ring

set_option maxHeartbeats 1200000 in
private lemma total_gf :
    (1 - X) ^ 9 * mk total =
      (4 * X * (5 + 183 * X + 1506 * X ^ 2 + 3974 * X ^ 3 + 3441 * X ^ 4 +
        903 * X ^ 5 + 68 * X ^ 6) : PowerSeries ℚ) := by
  have t := total_poly
  generalize total = f at t ⊢
  ring_nf
  ext (_|_|_|_|_|_|_|_|_|n) <;>
    simp [coeff_X_pow_mul',coeff_mul_C,coeff_X,← map_ofNat C] <;>
    norm_num [t]
  ring

end OMA.A250017Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a250017.main :=
  ⟨OMA.A250017Proof.total_poly, OMA.A250017Proof.total_rec, OMA.A250017Proof.total_gf⟩

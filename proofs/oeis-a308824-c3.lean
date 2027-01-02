import OMAStatements.S_oeis_a308824_c3

/-!
Proof for OEIS A308824: generating function and order-21 linear recurrence for the sum of the
fourth largest parts in the partitions of n into 5 parts.

Source URL: https://oeis.org/A308824

Reuse: the partition re-indexing (`fwd5`, `bwd5`, `sum_parts5`, `formula`), the weighted
partition generating-function machinery (`N`, `shift`, `F`, `splitF`, `linearF`, `P`, `start`,
`parts`, `lastPart`, `nextPart`, `minW`, `nextW`, `firstPart`, `second`, `weightCoeff`), the
linear-combination elimination identity (`gf_expanded`), and the coefficient extraction for `n > 20`
(`recurrence`) are adapted from `oeis-a308824-c2`.

New here: we identify `F 5 nextW` with `PowerSeries.mk (fun n => (a n : ℤ))` via `weightCoeff`
and factor the denominator and numerator polynomials in `PowerSeries ℤ` to obtain the full
generating function identity in `gf`, which determines all values `a n` for `n ≥ 0` together with
the recurrence for `n > 20`.
-/

namespace OMA.P_oeis_a308824_c3

open Finset PowerSeries OMA.S_oeis_a308824_c3

def fwd5 : ℕ × ℕ × ℕ × ℕ × ℕ → (Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, ℕ)
  | (x, y, z, w, _) => ⟨x, y, z, w⟩

def bwd5 (m : ℕ) : (Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, ℕ) → ℕ × ℕ × ℕ × ℕ × ℕ
  | ⟨l, k, j, i⟩ => (l, k, j, i, m - i - j - k - l)

lemma sum_parts5 {M : Type*} [AddCommMonoid M] (m : ℕ) (g : ℕ × ℕ × ℕ × ℕ × ℕ → M) :
    ∑ t ∈ parts5 m, g t = ∑ l ∈ Icc 1 (m / 5), ∑ k ∈ Icc l ((m - l) / 4),
      ∑ j ∈ Icc k ((m - k - l) / 3), ∑ i ∈ Icc j ((m - j - k - l) / 2),
        g (l, k, j, i, m - i - j - k - l) := by
  have e1 : ∀ l ∈ Icc 1 (m / 5), ∀ k ∈ Icc l ((m - l) / 4), ∑ j ∈ Icc k ((m - k - l) / 3),
      ∑ i ∈ Icc j ((m - j - k - l) / 2), g (l, k, j, i, m - i - j - k - l) =
      ∑ p ∈ (Icc k ((m - k - l) / 3)).sigma (fun j => Icc j ((m - j - k - l) / 2)),
        g (l, k, p.1, p.2, m - p.2 - p.1 - k - l) := fun l _ k _ => Finset.sum_sigma' _ _ _
  have e2 : ∀ l ∈ Icc 1 (m / 5), ∑ k ∈ Icc l ((m - l) / 4), ∑ j ∈ Icc k ((m - k - l) / 3),
      ∑ i ∈ Icc j ((m - j - k - l) / 2), g (l, k, j, i, m - i - j - k - l) =
      ∑ q ∈ (Icc l ((m - l) / 4)).sigma
          (fun k => (Icc k ((m - k - l) / 3)).sigma (fun j => Icc j ((m - j - k - l) / 2))),
        g (l, q.1, q.2.1, q.2.2, m - q.2.2 - q.2.1 - q.1 - l) := by
    intro l hl
    rw [Finset.sum_congr rfl (e1 l hl), Finset.sum_sigma']
  rw [Finset.sum_congr rfl e2, Finset.sum_sigma']
  refine Finset.sum_bij' (fun t _ => fwd5 t) (fun p _ => bwd5 m p) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨x, y, z, w, v⟩ h
    simp only [parts5, IsPart5, mem_filter, mem_product, mem_Icc] at h
    simp only [fwd5, mem_sigma, mem_Icc]
    omega
  · rintro ⟨l, k, j, i⟩ h
    simp only [mem_sigma, mem_Icc] at h
    simp only [bwd5, parts5, IsPart5, mem_filter, mem_product, mem_Icc]
    omega
  · rintro ⟨x, y, z, w, v⟩ h
    simp only [parts5, IsPart5, mem_filter, mem_product, mem_Icc] at h
    simp only [fwd5, bwd5, Prod.mk.injEq, true_and]
    omega
  · rintro ⟨l, k, j, i⟩ _
    rfl
  · rintro ⟨x, y, z, w, v⟩ h
    simp only [parts5, IsPart5, mem_filter, mem_product, mem_Icc] at h
    have : v = m - w - z - y - x := by omega
    subst this
    rfl

lemma formula (n : ℕ) :
    a n = ∑ l ∈ Finset.Icc 1 (n / 5), ∑ k ∈ Finset.Icc l ((n - l) / 4),
      ∑ j ∈ Finset.Icc k ((n - k - l) / 3), ∑ _ ∈ Finset.Icc j ((n - j - k - l) / 2), k := by
  unfold a
  rw [sum_parts5]
  rfl

/-- Weighted partitions with `m` parts, lower bound `c`, and total `n`. -/
def N : ℕ → ℕ → ℕ → (List ℕ → ℤ) → ℤ
  | 0, n, _, w => if n = 0 then w [] else 0
  | m + 1, n, c, w => ∑ j ∈ Icc c (n / (m + 1)), N m (n - j) j (fun l => w (j :: l))

/-- Adding a column of height `m` to the diagram. -/
lemma shift (m n c : ℕ) (w : List ℕ → ℤ) :
    N m (n + m) (c + 1) w = N m n c (fun l => w (l.map Nat.succ)) := by
  induction m generalizing n c w with
  | zero => simp [N]
  | succ m ih =>
    rw [N, N, Nat.add_div_right _ (by omega)]
    apply sum_nbij' (fun j => j - 1) (fun j => j + 1)
    · intro j h; simp only [mem_Icc] at *; omega
    · intro j h; simp only [mem_Icc] at *; omega
    · intro j h; simp only [mem_Icc] at *; omega
    · simp
    · intro j h
      rw [mem_Icc] at h
      have := Nat.div_le_self n (m + 1)
      rw [show n + (m + 1) - j = n - (j - 1) + m by omega,
        ← Nat.sub_add_cancel (show 1 ≤ j by omega)]
      simp only [Nat.add_sub_cancel]
      rw [ih]
      rfl

noncomputable def F (m : ℕ) (w : List ℕ → ℤ) : PowerSeries ℤ :=
  PowerSeries.mk fun n => N m n 1 w

lemma splitF (m : ℕ) (w : List ℕ → ℤ) :
    F (m + 1) w = X ^ (m + 1) * F (m + 1) (fun l => w (l.map Nat.succ)) +
                  X * F m (fun l => w (1 :: l)) := by
  ext n
  unfold F
  rw [coeff_mk, map_add, coeff_X_pow_mul', coeff_mk]
  cases n with
  | zero => simp [N]
  | succ n =>
    rw [coeff_succ_X_mul, coeff_mk]
    by_cases h : m ≤ n
    · rw [if_pos (by omega), ← shift, Nat.sub_add_cancel (by omega)]
      have e : Icc 1 ((n + 1) / (m + 1)) = insert 1 (Icc 2 ((n + 1) / (m + 1))) := by
        have g : 1 ≤ (n + 1) / (m + 1) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
        ext; simp; omega
      rw [N, N, e, sum_insert (by simp), add_comm]
      rfl
    · rw [if_neg (by omega), zero_add]
      have van (k j : ℕ) (v : List ℕ → ℤ) (hj : j < k) : N k j 1 v = 0 := by
        cases k with
        | zero => omega
        | succ k => simp [N, Nat.div_eq_of_lt hj]
      rw [van _ _ _ (by omega), van _ _ _ (by omega)]

lemma linearF (m : ℕ) (w u v : List ℕ → ℤ) (c1 c2 : ℤ)
    (h : ∀ l, l.length = m → w l = c1 * u l + c2 * v l) :
    F m w = C c1 * F m u + C c2 * F m v := by
  ext n
  simp only [F, map_add, coeff_C_mul, coeff_mk]
  generalize (1 : ℕ) = c
  induction m generalizing n c w u v with
  | zero => simp [N]; split <;> simp [h [] rfl]
  | succ m ih =>
    simp only [N, Finset.mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    apply ih
    intro l hl
    exact h (j :: l) (by simp [hl])

noncomputable def P (m : ℕ) : PowerSeries ℤ := F m (fun _ => 1)

lemma start : P 0 = 1 := by
  ext n; simp only [P, F, coeff_mk, N, coeff_one]

lemma parts (m : ℕ) : P (m + 1) = X ^ (m + 1) * P (m + 1) + X * P m := splitF m _

lemma lastPart (n c : ℕ) (w : List ℕ → ℤ) :
    N 1 n c w = if c ≤ n then w [n] else 0 := by
  simp only [N]
  by_cases h : c ≤ n
  · rw [sum_eq_single n]
    · simp [h]
    · intro b hb hne
      simp only [mem_Icc] at hb
      simp [show n - b ≠ 0 by omega]
    · simp [h]
  · simp [Icc_eq_empty_of_lt (by omega : n < c), h]

lemma nextPart (m n c : ℕ) (w : List ℕ → ℤ) :
    N (m + 2) n c w = ∑ j ∈ Icc c (n / (m + 2)), N (m + 1) (n - j) j (fun l => w (j :: l)) := rfl

def minW (l : List ℕ) : ℤ := ((l.headD 0 : ℕ) : ℤ)
def nextW (l : List ℕ) : ℤ := ((l.getD 1 0 : ℕ) : ℤ)

lemma firstPart :
    F 4 minW = X ^ 4 * (P 4 + F 4 minW) + X * P 3 := by
  have u := linearF 4 (fun l => minW (l.map Nat.succ)) (fun _ => 1) minW 1 1 (by
    intro l hl
    match l, hl with
    | x :: l, _ => simp [minW]; omega)
  unfold P
  conv_lhs => rw [splitF 3 minW, u]
  simp [minW, add_comm]

lemma second :
    F 5 nextW = X ^ 5 * (P 5 + F 5 nextW) + X * F 4 minW := by
  have u := linearF 5 (fun l => nextW (l.map Nat.succ)) (fun _ => 1) nextW 1 1 (by
    intro l hl
    match l, hl with
    | x :: y :: l, _ => simp [nextW]; omega)
  have v : (fun l => nextW (1 :: l)) = minW := by funext l; cases l <;> simp [nextW, minW]
  unfold P
  conv_lhs => rw [splitF 4 nextW, u, v]
  simp only [map_one]
  ring

lemma weightCoeff (n : ℕ) : coeff n (F 5 nextW) = (a n : ℤ) := by
  rw [formula]
  simp only [F, coeff_mk, nextPart, lastPart, Nat.cast_sum, Nat.reduceAdd]
  iterate 4
    refine sum_congr (by ext; simp only [mem_Icc] <;> omega) (fun j hj => ?_)
  simp only [mem_Icc] at *
  rw [if_pos (by omega)]
  simp [nextW]

lemma F_eq : F 5 nextW = PowerSeries.mk (fun n => (a n : ℤ)) := by
  ext n
  rw [weightCoeff, coeff_mk]

set_option maxHeartbeats 2000000 in
lemma gf_expanded :
    (1 - X - X ^ 2 + X ^ 3 - 2 * X ^ 4 + 4 * X ^ 6 - X ^ 8 + 3 * X ^ 9 - 4 * X ^ 10 -
      4 * X ^ 11 + 3 * X ^ 12 - X ^ 13 + 4 * X ^ 15 - 2 * X ^ 17 + X ^ 18 - X ^ 19 -
      X ^ 20 + X ^ 21) * (F 5 nextW) = X ^ 5 + X ^ 8 + X ^ 11 := by
  linear_combination
    (-(X - 1) ^ 5 * (X + 1) ^ 3 * (X ^ 2 + 1) ^ 2 * (X ^ 4 + X ^ 3 + X ^ 2 + X + 1)) * second +
    (X ^ 5 * (X - 1) ^ 4 * (X + 1) ^ 3 * (X ^ 2 + 1) ^ 2) * parts 4 +
    (X * (X - 1) ^ 4 * (X + 1) ^ 2 * (X ^ 2 + 1) * (X ^ 4 + X ^ 3 + X ^ 2 + X + 1)) * firstPart +
    (X ^ 5 - 2 * X ^ 7 + X ^ 9 - 2 * X ^ 10 + 2 * X ^ 11 + 2 * X ^ 12 - 2 * X ^ 13) * parts 3 +
    (X ^ 2 * (X - 1) ^ 2 * (X + 1) * (X ^ 6 + X ^ 3 + 1)) * parts 2 +
    (-X ^ 3 * (X - 1) * (X ^ 6 + X ^ 3 + 1)) * parts 1 +
    (X ^ 4 + X ^ 7 + X ^ 10) * parts 0 +
    (X ^ 5 + X ^ 8 + X ^ 11) * start

theorem gf :
    PowerSeries.mk (fun n => (a n : ℤ)) *
        ((1 - X) ^ 6 * (1 + X) ^ 3 * (1 + X ^ 2) ^ 2 *
          (1 + X + X ^ 2 + X ^ 3 + X ^ 4) ^ 2) =
      (X ^ 5 * (1 + X ^ 3 + X ^ 6) : PowerSeries ℤ) := by
  have hden : ((1 - X) ^ 6 * (1 + X) ^ 3 * (1 + X ^ 2) ^ 2 *
      (1 + X + X ^ 2 + X ^ 3 + X ^ 4) ^ 2 : PowerSeries ℤ) =
      1 - X - X ^ 2 + X ^ 3 - 2 * X ^ 4 + 4 * X ^ 6 - X ^ 8 + 3 * X ^ 9 - 4 * X ^ 10 -
      4 * X ^ 11 + 3 * X ^ 12 - X ^ 13 + 4 * X ^ 15 - 2 * X ^ 17 + X ^ 18 - X ^ 19 -
      X ^ 20 + X ^ 21 := by
    ring
  have hnum : (X ^ 5 * (1 + X ^ 3 + X ^ 6) : PowerSeries ℤ) = X ^ 5 + X ^ 8 + X ^ 11 := by
    ring
  rw [← F_eq, hden, hnum, mul_comm]
  exact gf_expanded

theorem recurrence : ∀ n : ℕ, 20 < n →
    (a n : ℤ) = (a (n - 1) : ℤ) + (a (n - 2) : ℤ) - (a (n - 3) : ℤ) +
      2 * (a (n - 4) : ℤ) - 4 * (a (n - 6) : ℤ) + (a (n - 8) : ℤ) -
      3 * (a (n - 9) : ℤ) + 4 * (a (n - 10) : ℤ) + 4 * (a (n - 11) : ℤ) -
      3 * (a (n - 12) : ℤ) + (a (n - 13) : ℤ) - 4 * (a (n - 15) : ℤ) +
      2 * (a (n - 17) : ℤ) - (a (n - 18) : ℤ) + (a (n - 19) : ℤ) +
      (a (n - 20) : ℤ) - (a (n - 21) : ℤ) := by
  intro n hn
  have h := congrArg (coeff n) gf_expanded
  have nc (k : ℕ) [k.AtLeastTwo] : (OfNat.ofNat k : PowerSeries ℤ) = C (OfNat.ofNat k : ℤ) :=
    (map_ofNat C k).symm
  have xCoeff (G : PowerSeries ℤ) : coeff n (X * G) = coeff (n - 1) G := by
    simpa only [pow_one, if_pos (show 1 ≤ n by omega)] using coeff_X_pow_mul' G 1 n
  simp (disch := omega) only [add_mul, sub_mul, mul_assoc, one_mul, nc, map_add, map_sub,
    coeff_C_mul, coeff_X_pow_mul', xCoeff, coeff_X_pow,
    if_neg, if_pos, weightCoeff] at h
  linarith

end OMA.P_oeis_a308824_c3

theorem OMA.solution : type_of% @OMA.S_oeis_a308824_c3.main :=
  ⟨OMA.P_oeis_a308824_c3.gf, OMA.P_oeis_a308824_c3.recurrence⟩

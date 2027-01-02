import OMAStatements.S_oeis_a309518_c3

/-!
Proof for OEIS A309518: triple-sum formula, rational generating function, order-15 linear
recurrence, and initial values `a(0), ..., a(14)` for the number of even parts in the partitions
of `n` into 4 parts.

Proof outline:
1. Re-indexing `parts4 n` as a triple sum (`sum_parts4`, `formula`) establishes the triple-sum
   identity directly on the partition definition `a`.
2. Introducing weighted partition counts `N m n c w` and their generating series `F m w`, `P m`,
   and `W m` gives the shift recurrence `splitF`, the unweighted partition relations `parts`, and
   the odd-part weighted relations `weighted`, with `4 * P 4 - W 4 = PowerSeries.mk (fun n => a n)`.
3. Eliminating `P 0..4` and `W 0..4` via the linear combination in `ℤ⟦X⟧` yields the exact
   cleared-denominator generating function identity (`gf_expanded`, `gf_factored`).
4. Extracting the `n`-th coefficient (`coeff_gf`) yields both the order-15 linear recurrence for
   `n > 14` (`recurrence`) and the 15 initial values `a(0), ..., a(14)` (`init_vals`).

The partition re-indexing lemmas (`sum_parts4`, `formula`) and the weighted power-series
elimination lemmas (`N`, `shift`, `F`, `splitF`, `linearF`, `P`, `start`, `parts`, `lastPart`,
`nextPart`, `wt`, `W`, `emptyWeight`, `weighted`, `weightCoeff`, and the elimination identity)
are reused from `oeis-a309518-c2`.
-/

namespace OMA.P_oeis_a309518_c3

open Finset PowerSeries OMA.S_oeis_a309518_c3

lemma sum_parts4 {M : Type*} [AddCommMonoid M] (m : ℕ) (g : ℕ × ℕ × ℕ × ℕ → M) :
    ∑ t ∈ parts4 m, g t = ∑ k ∈ Icc 1 (m / 4), ∑ j ∈ Icc k ((m - k) / 3),
      ∑ i ∈ Icc j ((m - j - k) / 2), g (k, j, i, m - i - j - k) := by
  have e : ∀ k ∈ Icc 1 (m / 4), ∑ j ∈ Icc k ((m - k) / 3),
      ∑ i ∈ Icc j ((m - j - k) / 2), g (k, j, i, m - i - j - k) =
      ∑ p ∈ (Icc k ((m - k) / 3)).sigma (fun j => Icc j ((m - j - k) / 2)),
        g (k, p.1, p.2, m - p.2 - p.1 - k) := fun k _ => Finset.sum_sigma' _ _ _
  rw [Finset.sum_congr rfl e, Finset.sum_sigma']
  refine Finset.sum_bij' (fun t _ => ⟨t.1, ⟨t.2.1, t.2.2.1⟩⟩)
    (fun p _ => (p.1, p.2.1, p.2.2, m - p.2.2 - p.2.1 - p.1)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨x, y, z, w⟩ h
    simp only [parts4, mem_filter, mem_product, mem_Icc] at h
    simp only [mem_sigma, mem_Icc]
    omega
  · rintro ⟨k, j, i⟩ h
    simp only [mem_sigma, mem_Icc] at h
    simp only [parts4, mem_filter, mem_product, mem_Icc]
    omega
  · rintro ⟨x, y, z, w⟩ h
    simp only [parts4, mem_filter, mem_product, mem_Icc] at h
    simp only [Prod.mk.injEq, true_and]
    omega
  · rintro ⟨k, j, i⟩ h
    rfl
  · rintro ⟨x, y, z, w⟩ h
    simp only [parts4, mem_filter, mem_product, mem_Icc] at h
    have : w = m - z - y - x := by omega
    subst this
    rfl

lemma formula (n : ℕ) : a n = ∑ k ∈ Finset.Icc 1 (n / 4), ∑ j ∈ Finset.Icc k ((n - k) / 3),
      ∑ i ∈ Finset.Icc j ((n - j - k) / 2),
        ((i - 1) % 2 + (j - 1) % 2 + (k - 1) % 2 + (n - i - j - k - 1) % 2) := by
  unfold a
  rw [sum_parts4]
  refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun j hj =>
    Finset.sum_congr rfl fun i hi => ?_
  simp only [Finset.mem_Icc] at hk hj hi
  simp only [evenParts, List.countP_cons, List.countP_nil, decide_eq_true_eq]
  split_ifs <;> omega

-- Weighted partitions with m parts, lower bound c, and total n.
def N : ℕ → ℕ → ℕ → (List ℕ → ℤ) → ℤ
  | 0, n, _, w => if n = 0 then w [] else 0
  | m + 1, n, c, w => ∑ j ∈ Icc c (n / (m + 1)), N m (n - j) j (fun l => w (j :: l))

-- Add a column of height m to the diagram.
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

noncomputable def F (m : ℕ) (w : List ℕ → ℤ) : ℤ⟦X⟧ :=
  mk fun n => N m n 1 w

-- Separate the diagrams beginning with a one from those with all parts at least 2.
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

noncomputable def P (m : ℕ) := F m (fun _ => 1)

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

def wt (l : List ℕ) : ℤ := (l.map (fun x => ((x % 2 : ℕ) : ℤ))).sum
noncomputable def W (m : ℕ) := F m wt

lemma emptyWeight : W 0 = 0 := by
  ext n; simp [W, F, N, wt]

lemma weighted (m : ℕ) :
    W (m + 1) = X ^ (m + 1) * ((m + 1 : ℤ⟦X⟧) * P (m + 1) - W (m + 1)) + X * (P m + W m) := by
  have hw (l : List ℕ) : wt (l.map Nat.succ) = (l.length : ℤ) - wt l := by
    induction l with
    | nil => simp [wt]
    | cons x l ih =>
      simp only [wt, List.map_cons, List.sum_cons, List.length_cons] at *
      omega
  have u := linearF (m + 1) (fun l => wt (l.map Nat.succ)) (fun _ => 1) wt (m + 1) (-1)
    (by intro l h; rw [hw, h]; push_cast; ring)
  have v := linearF m (fun l => wt (1 :: l)) (fun _ => 1) wt 1 1 (by intro l _; simp [wt])
  unfold W P
  conv_lhs => rw [splitF m wt, u, v]
  simp only [map_one, map_neg, map_add, map_natCast]
  ring

set_option maxHeartbeats 1500000 in
lemma weightCoeff (n : ℕ) : coeff n (4 * P 4 - W 4) = (a n : ℤ) := by
  rw [formula n]
  have h := linearF 4 (fun l => 4 - wt l) (fun _ => 1) wt 4 (-1)
    (by intro l _; ring)
  unfold P W
  simp only [map_ofNat, map_neg, map_one, neg_one_mul, ← sub_eq_add_neg] at h
  rw [← h]
  simp only [F, coeff_mk, nextPart, lastPart, Nat.cast_sum, Nat.reduceAdd]
  iterate 3
    refine sum_congr (by ext; simp only [mem_Icc] <;> omega) (fun j hj => ?_)
  simp only [mem_Icc] at *
  rw [if_pos (by omega)]
  have cp (j : ℕ) (hj : 0 < j) : (((j - 1) % 2 : ℕ) : ℤ) = 1 - ((j % 2 : ℕ) : ℤ) := by omega
  simp (disch := omega) only [Nat.cast_add, cp, wt, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil]
  omega

lemma gf_series : 4 * P 4 - W 4 = PowerSeries.mk (fun n => (a n : ℤ)) := by
  ext n
  rw [coeff_mk, weightCoeff]

set_option maxHeartbeats 2000000 in
lemma gf_expanded :
    (1 - 3 * X + 4 * X ^ 2 - 4 * X ^ 3 + 4 * X ^ 4 - 4 * X ^ 5 + 3 * X ^ 6 - X ^ 7 - X ^ 8 +
      3 * X ^ 9 - 4 * X ^ 10 + 4 * X ^ 11 - 4 * X ^ 12 + 4 * X ^ 13 - 3 * X ^ 14 + X ^ 15) *
    PowerSeries.mk (fun n => (a n : ℤ)) =
    X ^ 5 - X ^ 6 + 3 * X ^ 7 - 3 * X ^ 8 + 2 * X ^ 9 := by
  rw [← gf_series]
  apply mul_left_cancel₀ (show (X + 1 : ℤ⟦X⟧) ≠ 0 by
    intro h; simpa using congrArg constantCoeff h)
  linear_combination
    (-(X - 1) ^ 4 * (X + 1) ^ 2 * (X ^ 2 + 1) * (X ^ 2 - X + 1) * (X ^ 2 + X + 1)) * weighted 3 +
    (4 - 8 * X + 4 * X ^ 2 - 4 * X ^ 6 + 8 * X ^ 7 - 4 * X ^ 8) * parts 3 +
    (-X * (X - 1) ^ 4 * (X + 1) * (X ^ 2 + 1) * (X ^ 2 + X + 1)) * weighted 2 +
    (3 * X - 6 * X ^ 2 + 3 * X ^ 3 + X ^ 5 - 2 * X ^ 6 + X ^ 7 + 4 * X ^ 8 - 8 * X ^ 9 +
      4 * X ^ 10) * parts 2 +
    (-X ^ 2 * (X - 1) ^ 4 * (X + 1) * (X ^ 2 + X + 1)) * weighted 1 +
    (-X ^ 2 * (X - 1) * (X ^ 6 - X ^ 5 + 3 * X ^ 4 + X ^ 3 - 2 * X + 2)) * parts 1 +
    (-X ^ 3 * (X - 1) ^ 4 * (X ^ 2 + X + 1)) * weighted 0 +
    (X ^ 3 - 2 * X ^ 4 + 3 * X ^ 5 + 3 * X ^ 7 - 4 * X ^ 8 + 3 * X ^ 9) * parts 0 +
    (X ^ 5 + 2 * X ^ 7 - X ^ 9 + 2 * X ^ 10) * start +
    (-X ^ 4 * (X - 1) ^ 4 * (X ^ 2 + X + 1)) * emptyWeight

lemma gf_factored :
    PowerSeries.mk (fun n => (a n : ℤ)) *
      ((1 - X) ^ 4 * (1 + X) * (1 - X + X ^ 2) * (1 + X ^ 2) * (1 + X + X ^ 2) * (1 + X ^ 4)) =
    (X ^ 5 * (1 - X + 3 * X ^ 2 - 3 * X ^ 3 + 2 * X ^ 4) : PowerSeries ℤ) := by
  have hden :
      ((1 - X) ^ 4 * (1 + X) * (1 - X + X ^ 2) * (1 + X ^ 2) * (1 + X + X ^ 2) * (1 + X ^ 4) :
        ℤ⟦X⟧) =
      1 - 3 * X + 4 * X ^ 2 - 4 * X ^ 3 + 4 * X ^ 4 - 4 * X ^ 5 + 3 * X ^ 6 - X ^ 7 - X ^ 8 +
        3 * X ^ 9 - 4 * X ^ 10 + 4 * X ^ 11 - 4 * X ^ 12 + 4 * X ^ 13 - 3 * X ^ 14 + X ^ 15 := by
    ring
  have hnum :
      (X ^ 5 * (1 - X + 3 * X ^ 2 - 3 * X ^ 3 + 2 * X ^ 4) : ℤ⟦X⟧) =
      X ^ 5 - X ^ 6 + 3 * X ^ 7 - 3 * X ^ 8 + 2 * X ^ 9 := by
    ring
  rw [hden, hnum, mul_comm]
  exact gf_expanded

lemma coeff_gf (n : ℕ) :
    (a n : ℤ) - 3 * (if 1 ≤ n then (a (n - 1) : ℤ) else 0) +
      4 * (if 2 ≤ n then (a (n - 2) : ℤ) else 0) -
      4 * (if 3 ≤ n then (a (n - 3) : ℤ) else 0) +
      4 * (if 4 ≤ n then (a (n - 4) : ℤ) else 0) -
      4 * (if 5 ≤ n then (a (n - 5) : ℤ) else 0) +
      3 * (if 6 ≤ n then (a (n - 6) : ℤ) else 0) -
      (if 7 ≤ n then (a (n - 7) : ℤ) else 0) -
      (if 8 ≤ n then (a (n - 8) : ℤ) else 0) +
      3 * (if 9 ≤ n then (a (n - 9) : ℤ) else 0) -
      4 * (if 10 ≤ n then (a (n - 10) : ℤ) else 0) +
      4 * (if 11 ≤ n then (a (n - 11) : ℤ) else 0) -
      4 * (if 12 ≤ n then (a (n - 12) : ℤ) else 0) +
      4 * (if 13 ≤ n then (a (n - 13) : ℤ) else 0) -
      3 * (if 14 ≤ n then (a (n - 14) : ℤ) else 0) +
      (if 15 ≤ n then (a (n - 15) : ℤ) else 0) =
    (if n = 5 then 1 else 0) - (if n = 6 then 1 else 0) +
      3 * (if n = 7 then 1 else 0) - 3 * (if n = 8 then 1 else 0) +
      2 * (if n = 9 then 1 else 0) := by
  have h := congrArg (coeff n) gf_expanded
  have nc (k : ℕ) [k.AtLeastTwo] : (OfNat.ofNat k : ℤ⟦X⟧) = C (OfNat.ofNat k : ℤ) :=
    (map_ofNat C k).symm
  have xCoeff (G : ℤ⟦X⟧) : coeff n (X * G) = if 1 ≤ n then coeff (n - 1) G else 0 := by
    simpa only [pow_one] using coeff_X_pow_mul' G 1 n
  simp only [add_mul, sub_mul, mul_assoc, one_mul, nc, map_add, map_sub,
    coeff_C_mul, coeff_X_pow_mul', xCoeff, coeff_X_pow, coeff_mk] at h
  exact h

lemma recurrence (n : ℕ) (hn : 14 < n) :
    (a n : ℤ) = 3 * a (n - 1) - 4 * a (n - 2) + 4 * a (n - 3) - 4 * a (n - 4) + 4 * a (n - 5) -
      3 * a (n - 6) + a (n - 7) + a (n - 8) - 3 * a (n - 9) + 4 * a (n - 10) - 4 * a (n - 11) +
      4 * a (n - 12) - 4 * a (n - 13) + 3 * a (n - 14) - a (n - 15) := by
  have h := coeff_gf n
  simp (disch := omega) only [if_pos, if_neg] at h
  linarith

lemma init_vals :
    (List.range 15).map a = [0, 0, 0, 0, 0, 1, 2, 5, 8, 10, 14, 19, 24, 32, 40] := by
  have e0 : a 0 = 0 := by
    have h := coeff_gf 0
    simp (disch := decide) only [if_neg, Nat.reduceSub] at h; omega
  have e1 : a 1 = 0 := by
    have h := coeff_gf 1
    simp (disch := decide) only [if_pos, if_neg, Nat.reduceSub] at h; omega
  have e2 : a 2 = 0 := by
    have h := coeff_gf 2
    simp (disch := decide) only [if_pos, if_neg, Nat.reduceSub] at h; omega
  have e3 : a 3 = 0 := by
    have h := coeff_gf 3
    simp (disch := decide) only [if_pos, if_neg, Nat.reduceSub] at h; omega
  have e4 : a 4 = 0 := by
    have h := coeff_gf 4
    simp (disch := decide) only [if_pos, if_neg, Nat.reduceSub] at h; omega
  have e5 : a 5 = 1 := by
    have h := coeff_gf 5
    simp (disch := decide) only [if_pos, if_neg, Nat.reduceSub] at h; omega
  have e6 : a 6 = 2 := by
    have h := coeff_gf 6
    simp (disch := decide) only [if_pos, if_neg, Nat.reduceSub] at h; omega
  have e7 : a 7 = 5 := by
    have h := coeff_gf 7
    simp (disch := decide) only [if_pos, if_neg, Nat.reduceSub] at h; omega
  have e8 : a 8 = 8 := by
    have h := coeff_gf 8
    simp (disch := decide) only [if_pos, if_neg, Nat.reduceSub] at h; omega
  have e9 : a 9 = 10 := by
    have h := coeff_gf 9
    simp (disch := decide) only [if_pos, if_neg, Nat.reduceSub] at h; omega
  have e10 : a 10 = 14 := by
    have h := coeff_gf 10
    simp (disch := decide) only [if_pos, if_neg, Nat.reduceSub] at h; omega
  have e11 : a 11 = 19 := by
    have h := coeff_gf 11
    simp (disch := decide) only [if_pos, if_neg, Nat.reduceSub] at h; omega
  have e12 : a 12 = 24 := by
    have h := coeff_gf 12
    simp (disch := decide) only [if_pos, if_neg, Nat.reduceSub] at h; omega
  have e13 : a 13 = 32 := by
    have h := coeff_gf 13
    simp (disch := decide) only [if_pos, if_neg, Nat.reduceSub] at h; omega
  have e14 : a 14 = 40 := by
    have h := coeff_gf 14
    simp (disch := decide) only [if_pos, if_neg, Nat.reduceSub] at h; omega
  change [a 0, a 1, a 2, a 3, a 4, a 5, a 6, a 7, a 8, a 9, a 10, a 11, a 12, a 13, a 14] = _
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14]

end OMA.P_oeis_a309518_c3

theorem OMA.solution : type_of% @OMA.S_oeis_a309518_c3.main :=
  ⟨OMA.P_oeis_a309518_c3.formula,
   OMA.P_oeis_a309518_c3.gf_factored,
   OMA.P_oeis_a309518_c3.recurrence,
   OMA.P_oeis_a309518_c3.init_vals⟩

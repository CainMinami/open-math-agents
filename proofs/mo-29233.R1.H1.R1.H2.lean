import OMAReductions.R_mo_29233_R1_H1_R1
-- Agent: claudecode
-- Model: claude-sonnet-5-6-xhigh
-- mo-29233.R1.H1.R1.H2 from its complete reduction tree on main: the reductions and the accepted proofs of all hypotheses
-- are joined here unchanged apart from import lines, the names of their final theorems and identical
-- duplicate declarations, followed by the assembly lines.  Each part keeps its own credit comments.

/- ===== verbatim: reductions/mo-29233.R1.H1.R1.H2.R1.lean (import lines dropped) ===== -/
section ASM1

/-!
Reduces the interior analytic positivity claim `mo-29233.R1.H1.R1.H2` (`101 ≤ n ≤ 7000`,
`(borweinPoly n).coeff (3 * m + 1) ≤ 0`) via the Wang–Andrews–Bressoud / Borwein decomposition
`polyB n = X * (1 + X^n) * polyD n + polyE n`, reciprocal symmetry `polyE n ↔ polyF n`,
short-head SWAR positivity for `501 ≤ n, k ≤ 460`, and the saddle-point Cauchy integral on
`r ∈ [95183/100000, 1)` to four pure analytic estimates:
- `H1`: primary peak integral lower bound and modulus upper bound for `P_0` on `[-θ_0, θ_0]`;
- `H2`: pointwise peak ratio bounds for `1 ≤ j ≤ 13` on `|θ| ≤ θ_0`;
- `H3`: outer-tail sums (`j > J_0`) and `dW` domination for `tD1`, `tD2`;
- `H4`: mid-tail integral bounds (`0 ≤ j ≤ J_0`) on `[θ_0, π]`.
-/

namespace OMA.R_mo_29233_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ (n : ℕ) (r : ℝ), 101 ≤ n → (95183 / 100000 : ℝ) ≤ r → r < 1 →
    let L : ℝ := (1 - r ^ n) / (1 - r)
    let θ0 : ℝ := (11 / 20 : ℝ) / L
    let f : ℝ := ∑ k ∈ Finset.Icc 2 (n - 1), (k : ℝ) * ((r ^ k + 2 * (r ^ k) ^ 2) / (1 + r ^ k + (r ^ k) ^ 2))
    let g : ℝ := ∑ k ∈ Finset.Icc 2 (n - 1), (k : ℝ) ^ 2 * r ^ k * ((1 + 4 * r ^ k + (r ^ k) ^ 2) / (1 + r ^ k + (r ^ k) ^ 2) ^ 2)
    let P0r : ℝ := ∏ k ∈ Finset.Icc 2 (n - 1), (1 + r ^ k + r ^ (2 * k))
    let P0c : ℝ → ℂ := fun θ => ∏ k ∈ Finset.Icc 2 (n - 1),
      (1 + ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ k + ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ (2 * k))
    (58 / 100 : ℝ) * P0r * Real.sqrt (2 * Real.pi / g) ≤
      (∫ θ in (-θ0)..θ0, (P0c θ * Complex.exp (-((f : ℂ) * (θ : ℂ) * Complex.I))).re) ∧
    (∫ θ in (-θ0)..θ0, ‖P0c θ‖) ≤ (129 / 100 : ℝ) * P0r * Real.sqrt (2 * Real.pi / g)

def H2 : Prop :=
  ∀ (n j : ℕ) (r θ : ℝ), 101 ≤ n → 1 ≤ j → j ≤ 13 →
    (95183 / 100000 : ℝ) ≤ r → r < 1 → |θ| ≤ (11 / 20 : ℝ) / ((1 - r ^ n) / (1 - r)) →
    let q : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    let P0 : ℂ := ∏ k ∈ Finset.Icc 2 (n - 1), (1 + q ^ k + q ^ (2 * k))
    let tD : ℂ := q ^ (3 * j ^ 2 + 3 * j) * (∏ i ∈ Finset.range (n - j - 1), (1 - q ^ (3 * (i + 1)))) *
      (∏ i ∈ Finset.range (3 * j + 1), (1 - q ^ (1 * (i + 1)))) /
      ((∏ i ∈ Finset.range (n - 3 * j - 1), (1 - q ^ (1 * (i + 1)))) *
        (∏ i ∈ Finset.range (2 * j + 1), (1 - q ^ (3 * (i + 1)))) *
        (∏ i ∈ Finset.range j, (1 - q ^ (3 * (i + 1)))))
    let bD : ℝ := if j = 1 then 176 / 1000 else if j = 2 then 40656 / 1000000
      else if j = 3 then 10246 / 1000000 else (2695 / 1000000 : ℝ) * (31 / 100 : ℝ) ^ (j - 4)
    let bE : ℝ := if j = 1 then 4788 / 100000 else if j = 2 then 684 / 100000
      else if j = 3 then 131 / 100000 else (284 / 1000000 : ℝ) * (335 / 1000 : ℝ) ^ (j - 4)
    ‖tD‖ ≤ bD * ‖P0‖ ∧ ‖((1 - q) / (1 - q ^ (3 * j + 1))) * tD‖ ≤ bE * ‖P0‖

def H3 : Prop :=
  ∀ (n : ℕ) (r : ℝ), 101 ≤ n → n ≤ 7000 → (95183 / 100000 : ℝ) ≤ r → r < 1 →
    let L : ℝ := (1 - r ^ n) / (1 - r)
    let g : ℝ := ∑ k ∈ Finset.Icc 2 (n - 1), (k : ℝ) ^ 2 * r ^ k * ((1 + 4 * r ^ k + (r ^ k) ^ 2) / (1 + r ^ k + (r ^ k) ^ 2) ^ 2)
    let J0 : ℕ := if L ≤ 26 then 6 else if L ≤ 54 then 7 else if L ≤ 120 then 8 else if L ≤ 400 then 10 else if L ≤ 1500 then 11 else 13
    let P0r : ℝ := ∏ k ∈ Finset.Icc 2 (n - 1), (1 + r ^ k + r ^ (2 * k))
    let qf : ℕ → ℝ := fun m => ∏ i ∈ Finset.range m, (1 - r ^ (3 * (i + 1)))
    let tD1 : ℕ → ℝ := fun j => r ^ (3 * j ^ 2 + 3 * j) * (∏ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1), (1 + r ^ k + r ^ (2 * k))) *
      (qf (3 * j + 1) / (qf j * qf (2 * j + 1))) * (∏ k ∈ Finset.Icc (n - 3 * j) (n - j - 1), (1 + r ^ (3 * k)))
    let tD2 : ℕ → ℝ := fun j => r ^ (3 * j ^ 2 + 3 * j) *
      (qf ((n - 1) / 3 + j + 1) / (qf (2 * j + 1) * qf ((n - 1) / 3 - j))) *
      (∏ k ∈ Finset.Icc ((n - 1) / 3 + j + 2) (n - j - 1), (1 + r ^ (3 * k))) *
      (∏ k ∈ (Finset.Icc (n - 3 * j) (3 * j + 1)).filter (fun k => ¬3 ∣ k), (1 + r ^ k))
    let dW : ℕ → ℝ := fun j => ∏ i ∈ Finset.Icc 1 j, (((3 * i - 1 : ℕ) : ℝ) * ((3 * i + 1 : ℕ) : ℝ) / (18 * (i : ℝ) * ((2 * i + 1 : ℕ) : ℝ)))
    Real.sqrt (2 * Real.pi * g) * (∑ j ∈ Finset.Icc (J0 + 1) ((n - 2) / 6), tD1 j) ≤ (113 / 10000 : ℝ) * P0r ∧
    Real.sqrt (2 * Real.pi * g) * (∑ j ∈ Finset.Icc ((n - 2) / 6 + 1) ((n - 1) / 3), if 3 * j + 1 < n then tD2 j else 0) ≤ (12 / 10000 : ℝ) * P0r ∧
    Real.sqrt (2 * Real.pi * g) * (∑ j ∈ Finset.Icc 21 ((n - 2) / 6), ((6 * j + 1 : ℕ) : ℝ) * (3 * tD1 j)) ≤ (14 / 10000 : ℝ) * P0r ∧
    ∀ j : ℕ, 6 * j + 2 ≤ n → tD1 j ≤ dW j * P0r

def H4 : Prop :=
  ∀ (n : ℕ) (r : ℝ), 101 ≤ n → n ≤ 7000 → (95183 / 100000 : ℝ) ≤ r → r < 1 →
    let L : ℝ := (1 - r ^ n) / (1 - r)
    let θ0 : ℝ := (11 / 20 : ℝ) / L
    let g : ℝ := ∑ k ∈ Finset.Icc 2 (n - 1), (k : ℝ) ^ 2 * r ^ k * ((1 + 4 * r ^ k + (r ^ k) ^ 2) / (1 + r ^ k + (r ^ k) ^ 2) ^ 2)
    let J0 : ℕ := if L ≤ 26 then 6 else if L ≤ 54 then 7 else if L ≤ 120 then 8 else if L ≤ 400 then 10 else if L ≤ 1500 then 11 else 13
    let dW : ℕ → ℝ := fun j => ∏ i ∈ Finset.Icc 1 j, (((3 * i - 1 : ℕ) : ℝ) * ((3 * i + 1 : ℕ) : ℝ) / (18 * (i : ℝ) * ((2 * i + 1 : ℕ) : ℝ)))
    let G : ℕ → ℝ → ℝ := fun j θ => ∏ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1),
      (‖(1 : ℂ) + ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ k + ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ (2 * k)‖ / (1 + r ^ k + r ^ (2 * k)))
    (∑ j ∈ Finset.Icc 0 J0, dW j * (2 * ∫ θ in θ0..Real.pi, G j θ)) ≤ (245 / 1000 : ℝ) * Real.sqrt (2 * Real.pi / g) ∧
    (∑ j ∈ Finset.Icc 0 J0, (if j = 0 then (1 : ℝ) else 3 * dW j) * (2 * ∫ θ in θ0..Real.pi, G j θ)) ≤ (340 / 1000 : ℝ) * Real.sqrt (2 * Real.pi / g)

section Helpers

open Finset Polynomial

/-- The `n`-th Borwein polynomial `∏_{j=0}^{n-1} (1 - X^(3j+1))(1 - X^(3j+2))` over `ℤ`. -/
private noncomputable def borweinPoly (n : ℕ) : Polynomial ℤ :=
  ∏ j ∈ Finset.range n, (1 - (Polynomial.X : Polynomial ℤ) ^ (3 * j + 1)) *
    (1 - Polynomial.X ^ (3 * j + 2))

private lemma borweinPoly_zero : borweinPoly 0 = 1 := by
  simp [borweinPoly]

private lemma borweinPoly_succ (n : ℕ) :
    borweinPoly (n + 1) =
      borweinPoly n * ((1 - Polynomial.X ^ (3 * n + 1)) * (1 - Polynomial.X ^ (3 * n + 2))) := by
  simp [borweinPoly, Finset.prod_range_succ]

private lemma coeff_mul_one_sub_X_pow (P : Polynomial ℤ) (d k : ℕ) :
    (P * (1 - Polynomial.X ^ d)).coeff k =
      if k < d then P.coeff k else P.coeff k - P.coeff (k - d) := by
  rw [mul_sub, mul_one, Polynomial.coeff_sub, Polynomial.coeff_mul_X_pow']
  split_ifs with h1 h2
  · omega
  · simp
  · simp
  · omega

private lemma borweinPoly_coeff_eq_zero_of_gt (n k : ℕ) (hk : 3 * n ^ 2 < k) :
    (borweinPoly n).coeff k = 0 := by
  induction n generalizing k with
  | zero =>
    rw [borweinPoly_zero, Polynomial.coeff_one]
    have : k ≠ 0 := by omega
    simp [this]
  | succ n ih =>
    rw [borweinPoly_succ, ← mul_assoc, coeff_mul_one_sub_X_pow]
    have hstep1 : ∀ m, 3 * n ^ 2 + (3 * n + 1) < m →
        (borweinPoly n * (1 - Polynomial.X ^ (3 * n + 1))).coeff m = 0 := by
      intro m hm
      rw [coeff_mul_one_sub_X_pow]
      split_ifs with hlt
      · exact ih m (by omega)
      · rw [ih m (by omega), ih (m - (3 * n + 1)) (by omega)]
        simp
    split_ifs with hlt
    · exact hstep1 k (by nlinarith)
    · have hk1 : 3 * n ^ 2 + (3 * n + 1) < k := by nlinarith
      have hk2 : 3 * n ^ 2 + (3 * n + 1) < k - (3 * n + 2) := by
        have : 3 * (n + 1) ^ 2 = 3 * n ^ 2 + (3 * n + 1) + (3 * n + 2) := by ring
        omega
      rw [hstep1 k hk1, hstep1 (k - (3 * n + 2)) hk2]
      simp

private def repPow2 (B val : ℕ) : ℕ → ℕ
  | 0 => val
  | k + 1 =>
    let half := repPow2 B val k
    half + (half <<< (B * (2 ^ k)))

private def repNGo (B val : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, acc => acc
  | rem + 1, k, pos, lrem, acc =>
    if lrem == 0 then acc
    else if lrem % 2 == 1 then
      let blk := repPow2 B val k
      repNGo B val rem (k + 1) (pos + 2 ^ k) (lrem / 2) (acc + (blk <<< (B * pos)))
    else
      repNGo B val rem (k + 1) pos (lrem / 2) acc

private def repN (B val L : ℕ) : ℕ :=
  repNGo B val 20 0 0 L 0

private lemma shiftLeft_eq_mul_pow (x k : ℕ) : x <<< k = x * 2 ^ k := Nat.shiftLeft_eq x k

private lemma repPow2_eq (B val k : ℕ) :
    repPow2 B val k = ∑ i ∈ Finset.range (2 ^ k), val * 2 ^ (B * i) := by
  induction k with
  | zero => simp [repPow2]
  | succ k ih =>
    simp only [repPow2, ih, shiftLeft_eq_mul_pow]
    rw [pow_succ', two_mul, Finset.sum_range_add, Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_assoc, ← pow_add]
    congr 2; ring

private lemma repNGo_eq (B val rem k pos lrem acc : ℕ) (hl : lrem < 2 ^ rem) :
    repNGo B val rem k pos lrem acc =
      acc + ∑ i ∈ Finset.range (lrem * 2 ^ k), val * 2 ^ (B * (pos + i)) := by
  induction rem generalizing k pos lrem acc with
  | zero =>
    have : lrem = 0 := by omega
    subst this; simp [repNGo]
  | succ rem ih =>
    unfold repNGo
    by_cases h0 : lrem = 0
    · simp [h0]
    · have h0b : (lrem == 0) = false := beq_false_of_ne h0
      simp only [h0b, Bool.false_eq_true, ↓reduceIte]
      have hl' : lrem / 2 < 2 ^ rem := by
        rw [Nat.div_lt_iff_lt_mul (by omega : 0 < 2)]
        simpa [pow_succ] using hl
      by_cases hodd : lrem % 2 = 1
      · simp only [hodd, beq_self_eq_true, ↓reduceIte]
        rw [ih (k + 1) (pos + 2 ^ k) (lrem / 2) _ hl']
        rw [repPow2_eq, shiftLeft_eq_mul_pow, Finset.sum_mul]
        have hsplit : lrem * 2 ^ k = 2 ^ k + (lrem / 2) * 2 ^ (k + 1) := by
          have : lrem = 2 * (lrem / 2) + 1 := by omega
          conv_lhs => rw [this]
          rw [add_mul, one_mul, pow_succ']; ring
        rw [hsplit, Finset.sum_range_add, ← add_assoc]
        congr 1
        · congr 1
          apply Finset.sum_congr rfl
          intro i _
          rw [mul_assoc, ← pow_add]; congr 2; ring
        · apply Finset.sum_congr rfl
          intro i _; congr 2; ring
      · have hmod0 : lrem % 2 = 0 := by omega
        have hfalse : (lrem % 2 == 1) = false := by simp [hmod0]
        simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
        rw [ih (k + 1) pos (lrem / 2) acc hl']
        have heq : (lrem / 2) * 2 ^ (k + 1) = lrem * 2 ^ k := by
          have : lrem = 2 * (lrem / 2) := by omega
          conv_rhs => rw [this]
          rw [pow_succ']; ring
        rw [heq]

private lemma repN_eq (B val L : ℕ) (hL : L < 2 ^ 20) :
    repN B val L = ∑ i ∈ Finset.range L, val * 2 ^ (B * i) := by
  unfold repN
  rw [repNGo_eq B val 20 0 0 L 0 hL]
  simp

private lemma packed_lt (B L : ℕ) (f : ℕ → ℕ) (hf : ∀ i < L, f i < 2 ^ B) :
    ∑ i ∈ Finset.range L, f i * 2 ^ (B * i) < 2 ^ (B * L) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ]
    have h1 := ih (fun i hi => hf i (by omega))
    have h2 := hf L (by omega)
    have hpow : 2 ^ (B * (L + 1)) = 2 ^ B * 2 ^ (B * L) := by
      rw [← pow_add]; congr 1; ring
    rw [hpow]
    have h3 : (f L + 1) * 2 ^ (B * L) ≤ 2 ^ B * 2 ^ (B * L) :=
      Nat.mul_le_mul_right _ h2
    linarith

private lemma packed_digit (B L : ℕ) (f : ℕ → ℕ) (hf : ∀ i < L, f i < 2 ^ B)
    (k : ℕ) (hk : k < L) :
    ((∑ i ∈ Finset.range L, f i * 2 ^ (B * i)) / 2 ^ (B * k)) % 2 ^ B = f k := by
  have hsplit1 : Finset.range L = Finset.range k ∪ Finset.Ico k L := by
    ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range k) (Finset.Ico k L) := by
    rw [Finset.disjoint_left]; intro i hi1 hi2
    simp only [Finset.mem_range, Finset.mem_Ico] at hi1 hi2; omega
  rw [hsplit1, Finset.sum_union hdisj]
  have hlo : ∑ i ∈ Finset.range k, f i * 2 ^ (B * i) < 2 ^ (B * k) :=
    packed_lt B k f (fun i hi => hf i (by omega))
  have hhi_fac : ∑ i ∈ Finset.Ico k L, f i * 2 ^ (B * i) =
      2 ^ (B * k) * (f k + 2 ^ B * ∑ j ∈ Finset.range (L - k - 1), f (k + 1 + j) * 2 ^ (B * j)) := by
    have hIco : Finset.Ico k L = insert k (Finset.Ico (k + 1) L) := by
      ext i; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hIco, Finset.sum_insert (by simp)]
    have hshift : ∑ i ∈ Finset.Ico (k + 1) L, f i * 2 ^ (B * i) =
        ∑ j ∈ Finset.range (L - k - 1), f (k + 1 + j) * 2 ^ (B * (k + 1 + j)) := by
      apply Finset.sum_bij (fun i _ => i - (k + 1))
      · intro i hi; simp only [Finset.mem_Ico] at hi; simp; omega
      · intro i1 hi1 i2 hi2 h; simp only [Finset.mem_Ico] at hi1 hi2; omega
      · intro j hj; simp only [Finset.mem_range] at hj
        exact ⟨k + 1 + j, by simp; omega, by omega⟩
      · intro i hi; simp only [Finset.mem_Ico] at hi
        have : k + 1 + (i - (k + 1)) = i := by omega
        rw [this]
    rw [hshift, mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · ring
    · apply Finset.sum_congr rfl
      intro j _
      have : 2 ^ (B * (k + 1 + j)) = 2 ^ (B * k) * (2 ^ B * 2 ^ (B * j)) := by
        rw [← pow_add, ← pow_add]; congr 1; ring
      rw [this]; ring
  rw [hhi_fac, add_comm, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hlo, add_zero,
      add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (hf k hk)]

private lemma packed_testBit (B L : ℕ) (f : ℕ → ℕ) (hf : ∀ i < L, f i < 2 ^ B)
    (k b : ℕ) (hk : k < L) (hb : b < B) :
    (∑ i ∈ Finset.range L, f i * 2 ^ (B * i)).testBit (B * k + b) = (f k).testBit b := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  have h1 : (∑ i ∈ Finset.range L, f i * 2 ^ (B * i)) / 2 ^ (B * k + b) =
      ((∑ i ∈ Finset.range L, f i * 2 ^ (B * i)) / 2 ^ (B * k)) / 2 ^ b := by
    rw [pow_add, Nat.div_div_eq_div_mul]
  rw [h1]
  have hmod : (((∑ i ∈ Finset.range L, f i * 2 ^ (B * i)) / 2 ^ (B * k)) / 2 ^ b) % 2 =
      ((((∑ i ∈ Finset.range L, f i * 2 ^ (B * i)) / 2 ^ (B * k)) % 2 ^ B) / 2 ^ b) % 2 := by
    have hB : 2 ^ B = 2 ^ b * 2 * 2 ^ (B - b - 1) := by
      rw [← pow_succ, ← pow_add]; congr 1; omega
    set X := (∑ i ∈ Finset.range L, f i * 2 ^ (B * i)) / 2 ^ (B * k)
    have hX := Nat.div_add_mod X (2 ^ B)
    have : X / 2 ^ b = 2 * 2 ^ (B - b - 1) * (X / 2 ^ B) + (X % 2 ^ B) / 2 ^ b := by
      conv_lhs => rw [← hX]
      rw [show 2 ^ B * (X / 2 ^ B) = 2 ^ b * (2 * 2 ^ (B - b - 1) * (X / 2 ^ B)) by
        rw [hB]; ring]
      rw [Nat.mul_add_div (by positivity)]
    rw [this, show 2 * 2 ^ (B - b - 1) * (X / 2 ^ B) = 2 * (2 ^ (B - b - 1) * (X / 2 ^ B)) by ring,
        Nat.mul_add_mod]
  rw [hmod, packed_digit B L f hf k hk]

/-- Bitwise AND with `(1 <<< N) - 1` is `mod 2^N`. -/
private lemma land_pow_two_sub_one (x N : ℕ) : x &&& ((1 <<< N) - 1) = x % 2 ^ N := by
  rw [shiftLeft_eq_mul_pow, one_mul, Nat.and_two_pow_sub_one_eq_mod]

private lemma packed_mod_prefix (B L d : ℕ) (f : ℕ → ℕ) (hf : ∀ i < L, f i < 2 ^ B) (hd : d ≤ L) :
    (∑ i ∈ Finset.range L, f i * 2 ^ (B * i)) % 2 ^ (B * d) =
      ∑ i ∈ Finset.range d, f i * 2 ^ (B * i) := by
  have hsplit : Finset.range L = Finset.range d ∪ Finset.Ico d L := by
    ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range d) (Finset.Ico d L) := by
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
  rw [hsplit, Finset.sum_union hdisj]
  have hhi : 2 ^ (B * d) ∣ ∑ i ∈ Finset.Ico d L, f i * 2 ^ (B * i) := by
    apply Finset.dvd_sum
    intro i hi
    simp only [Finset.mem_Ico] at hi
    exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 (Nat.mul_le_mul_left B hi.1)) _
  obtain ⟨q, hq⟩ := hhi
  rw [hq, add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (packed_lt B d f (fun i hi => hf i (by omega)))]


/-- `q`-Pochhammer symbol `(q^s; q^s)_m = ∏_{i=0}^{m-1} (1 - q^(s*(i+1)))` over any `CommRing`. -/
private def qfac {R : Type*} [CommRing R] (q : R) (s m : ℕ) : R :=
  ∏ i ∈ Finset.range m, (1 - q ^ (s * (i + 1)))

private lemma qfac_zero {R : Type*} [CommRing R] (q : R) (s : ℕ) : qfac q s 0 = 1 := by
  simp [qfac]

private lemma qfac_succ {R : Type*} [CommRing R] (q : R) (s m : ℕ) :
    qfac q s (m + 1) = qfac q s m * (1 - q ^ (s * (m + 1))) := by
  simp [qfac, Finset.prod_range_succ]

private lemma qfac_ne_zero {K : Type*} [Field K] (q : K) (hreg : ∀ k : ℕ, k ≠ 0 → 1 - q ^ k ≠ 0)
    (s m : ℕ) (hs : s ≠ 0) : qfac q s m ≠ 0 := by
  unfold qfac
  exact Finset.prod_ne_zero_iff.mpr fun i _ => hreg _ (by positivity)

private lemma qfac_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (q : R) (s m : ℕ) :
    f (qfac q s m) = qfac (f q) s m := by
  simp [qfac]

/-- Trisection polynomials `A_n, B_n, C_n : Polynomial ℤ` of `borweinPoly n`. -/
private noncomputable def polyA (n : ℕ) : Polynomial ℤ :=
  ∑ m ∈ Finset.range (n ^ 2 + 1), Polynomial.monomial m ((borweinPoly n).coeff (3 * m))

private noncomputable def polyB (n : ℕ) : Polynomial ℤ :=
  ∑ m ∈ Finset.range (n ^ 2 + 1), Polynomial.monomial m (-((borweinPoly n).coeff (3 * m + 1)))

private noncomputable def polyC (n : ℕ) : Polynomial ℤ :=
  ∑ m ∈ Finset.range (n ^ 2 + 1), Polynomial.monomial m (-((borweinPoly n).coeff (3 * m + 2)))

private lemma polyA_coeff (n m : ℕ) : (polyA n).coeff m = (borweinPoly n).coeff (3 * m) := by
  unfold polyA
  rw [Polynomial.finsetSum_coeff]
  by_cases hm : m < n ^ 2 + 1
  · rw [Finset.sum_eq_single m]
    · simp
    · intro b _ hb; simp [Polynomial.coeff_monomial, hb]
    · intro h; exact absurd (Finset.mem_range.mpr hm) h
  · rw [Finset.sum_eq_zero]
    · exact (borweinPoly_coeff_eq_zero_of_gt n (3 * m) (by omega)).symm
    · intro b hb; simp only [Finset.mem_range] at hb
      simp [Polynomial.coeff_monomial, show b ≠ m by omega]

private lemma polyB_coeff (n m : ℕ) : (polyB n).coeff m = -((borweinPoly n).coeff (3 * m + 1)) := by
  unfold polyB
  rw [Polynomial.finsetSum_coeff]
  by_cases hm : m < n ^ 2 + 1
  · rw [Finset.sum_eq_single m]
    · simp
    · intro b _ hb; simp [Polynomial.coeff_monomial, hb]
    · intro h; exact absurd (Finset.mem_range.mpr hm) h
  · rw [Finset.sum_eq_zero]
    · rw [borweinPoly_coeff_eq_zero_of_gt n (3 * m + 1) (by omega)]; simp
    · intro b hb; simp only [Finset.mem_range] at hb
      simp [Polynomial.coeff_monomial, show b ≠ m by omega]

private lemma polyC_coeff (n m : ℕ) : (polyC n).coeff m = -((borweinPoly n).coeff (3 * m + 2)) := by
  unfold polyC
  rw [Polynomial.finsetSum_coeff]
  by_cases hm : m < n ^ 2 + 1
  · rw [Finset.sum_eq_single m]
    · simp
    · intro b _ hb; simp [Polynomial.coeff_monomial, hb]
    · intro h; exact absurd (Finset.mem_range.mpr hm) h
  · rw [Finset.sum_eq_zero]
    · rw [borweinPoly_coeff_eq_zero_of_gt n (3 * m + 2) (by omega)]; simp
    · intro b hb; simp only [Finset.mem_range] at hb
      simp [Polynomial.coeff_monomial, show b ≠ m by omega]

private lemma polyA_zero : polyA 0 = 1 := by
  ext m; rw [polyA_coeff, borweinPoly_zero, Polynomial.coeff_one, Polynomial.coeff_one]
  by_cases hm : m = 0 <;> simp [hm]

private lemma polyB_zero : polyB 0 = 0 := by
  ext m; rw [polyB_coeff, borweinPoly_zero, Polynomial.coeff_one]
  simp

private lemma polyC_zero : polyC 0 = 0 := by
  ext m; rw [polyC_coeff, borweinPoly_zero, Polynomial.coeff_one]
  simp

private lemma borweinPoly_succ_coeff (n k : ℕ) :
    (borweinPoly (n + 1)).coeff k =
      (borweinPoly n).coeff k
      - (if 3 * n + 1 ≤ k then (borweinPoly n).coeff (k - (3 * n + 1)) else 0)
      - (if 3 * n + 2 ≤ k then (borweinPoly n).coeff (k - (3 * n + 2)) else 0)
      + (if 6 * n + 3 ≤ k then (borweinPoly n).coeff (k - (6 * n + 3)) else 0) := by
  rw [borweinPoly_succ, ← mul_assoc, coeff_mul_one_sub_X_pow]
  simp only [coeff_mul_one_sub_X_pow]
  split_ifs with h1 h2 h3 h4 h5 h6 h7 <;> try omega
  all_goals
    try (rw [show k - (3 * n + 2) - (3 * n + 1) = k - (6 * n + 3) by omega])
    ring

private lemma polyA_succ (n : ℕ) :
    polyA (n + 1) = (1 + Polynomial.X ^ (2 * n + 1)) * polyA n
      + Polynomial.X ^ (n + 1) * polyB n + Polynomial.X ^ (n + 1) * polyC n := by
  ext m
  rw [polyA_coeff, borweinPoly_succ_coeff]
  simp only [add_mul, one_mul, Polynomial.coeff_add, Polynomial.coeff_X_pow_mul',
    polyA_coeff, polyB_coeff, polyC_coeff]
  have h1 : 3 * n + 1 ≤ 3 * m ↔ n + 1 ≤ m := by omega
  have h2 : 3 * n + 2 ≤ 3 * m ↔ n + 1 ≤ m := by omega
  have h3 : 6 * n + 3 ≤ 3 * m ↔ 2 * n + 1 ≤ m := by omega
  simp only [h1, h2, h3]
  split_ifs with ha hb
  · rw [show 3 * m - (3 * n + 1) = 3 * (m - (n + 1)) + 2 by omega,
        show 3 * m - (3 * n + 2) = 3 * (m - (n + 1)) + 1 by omega,
        show 3 * m - (6 * n + 3) = 3 * (m - (2 * n + 1)) by omega]
    ring
  · rw [show 3 * m - (3 * n + 1) = 3 * (m - (n + 1)) + 2 by omega,
        show 3 * m - (3 * n + 2) = 3 * (m - (n + 1)) + 1 by omega]
    ring
  · omega
  · ring

private lemma polyB_succ (n : ℕ) :
    polyB (n + 1) = (1 + Polynomial.X ^ (2 * n + 1)) * polyB n
      + Polynomial.X ^ n * polyA n - Polynomial.X ^ (n + 1) * polyC n := by
  ext m
  rw [polyB_coeff, borweinPoly_succ_coeff]
  simp only [add_mul, one_mul, Polynomial.coeff_sub, Polynomial.coeff_add,
    Polynomial.coeff_X_pow_mul', polyA_coeff, polyB_coeff, polyC_coeff]
  have h1 : 3 * n + 1 ≤ 3 * m + 1 ↔ n ≤ m := by omega
  have h2 : 3 * n + 2 ≤ 3 * m + 1 ↔ n + 1 ≤ m := by omega
  have h3 : 6 * n + 3 ≤ 3 * m + 1 ↔ 2 * n + 1 ≤ m := by omega
  simp only [h1, h2, h3]
  split_ifs with ha hb hc <;> try omega
  · rw [show 3 * m + 1 - (3 * n + 1) = 3 * (m - n) by omega,
        show 3 * m + 1 - (3 * n + 2) = 3 * (m - (n + 1)) + 2 by omega,
        show 3 * m + 1 - (6 * n + 3) = 3 * (m - (2 * n + 1)) + 1 by omega]
    ring
  · rw [show 3 * m + 1 - (3 * n + 1) = 3 * (m - n) by omega,
        show 3 * m + 1 - (3 * n + 2) = 3 * (m - (n + 1)) + 2 by omega]
    ring
  · rw [show 3 * m + 1 - (3 * n + 1) = 3 * (m - n) by omega]
    ring

private lemma polyC_succ (n : ℕ) :
    polyC (n + 1) = (1 + Polynomial.X ^ (2 * n + 1)) * polyC n
      + Polynomial.X ^ n * polyA n - Polynomial.X ^ n * polyB n := by
  ext m
  rw [polyC_coeff, borweinPoly_succ_coeff]
  simp only [add_mul, one_mul, Polynomial.coeff_sub, Polynomial.coeff_add,
    Polynomial.coeff_X_pow_mul', polyA_coeff, polyB_coeff, polyC_coeff]
  have h1 : 3 * n + 1 ≤ 3 * m + 2 ↔ n ≤ m := by omega
  have h2 : 3 * n + 2 ≤ 3 * m + 2 ↔ n ≤ m := by omega
  have h3 : 6 * n + 3 ≤ 3 * m + 2 ↔ 2 * n + 1 ≤ m := by omega
  simp only [h1, h2, h3]
  split_ifs with ha hb <;> try omega
  · rw [show 3 * m + 2 - (3 * n + 1) = 3 * (m - n) + 1 by omega,
        show 3 * m + 2 - (3 * n + 2) = 3 * (m - n) by omega,
        show 3 * m + 2 - (6 * n + 3) = 3 * (m - (2 * n + 1)) + 2 by omega]
    ring
  · rw [show 3 * m + 2 - (3 * n + 1) = 3 * (m - n) + 1 by omega,
        show 3 * m + 2 - (3 * n + 2) = 3 * (m - n) by omega]
    ring

/- ### Andrews's Theorem 4.1 over any field `K` with regular `q : K` -/

private def termA {K : Type*} [Field K] (q : K) (n j : ℕ) : K :=
  if n = 0 then (if j = 0 then 1 else 0)
  else if 3 * j ≤ n then
    q ^ (3 * j ^ 2) * (1 - q ^ (2 * n)) * qfac q 3 (n - j - 1) * qfac q 1 (3 * j) /
      (qfac q 1 (n - 3 * j) * qfac q 3 (2 * j) * qfac q 3 j)
  else 0

private def termB {K : Type*} [Field K] (q : K) (n j : ℕ) : K :=
  if 3 * j + 1 = n then
    q ^ (3 * j ^ 2 + 3 * j) * qfac q 1 (3 * j) / qfac q 3 j
  else if 3 * j + 1 < n then
    q ^ (3 * j ^ 2 + 3 * j) * (1 - q ^ (3 * j + 2) + q ^ (n + 1) - q ^ (n + 3 * j + 2)) *
      qfac q 3 (n - j - 1) * qfac q 1 (3 * j) /
      (qfac q 1 (n - 3 * j - 1) * qfac q 3 (2 * j + 1) * qfac q 3 j)
  else 0

private def termC {K : Type*} [Field K] (q : K) (n j : ℕ) : K :=
  if 3 * j + 1 = n then
    q ^ (3 * j ^ 2 + 3 * j) * qfac q 1 (3 * j) / qfac q 3 j
  else if 3 * j + 1 < n then
    q ^ (3 * j ^ 2 + 3 * j) * (1 - q ^ (3 * j + 1) + q ^ n - q ^ (n + 3 * j + 2)) *
      qfac q 3 (n - j - 1) * qfac q 1 (3 * j) /
      (qfac q 1 (n - 3 * j - 1) * qfac q 3 (2 * j + 1) * qfac q 3 j)
  else 0

private def certGA {K : Type*} [Field K] (q : K) (n j : ℕ) : K :=
  if 3 * j + 3 ≤ n then
    -(q ^ (3 * j ^ 2 + 3 * j + n)) * qfac q 3 (n - j - 2) * qfac q 1 (3 * j + 2) /
      (qfac q 1 (n - 3 * j - 3) * qfac q 3 (2 * j + 1) * qfac q 3 j)
  else 0

private lemma termA_eq_zero {K : Type*} [Field K] (q : K) {n j : ℕ} (hn : n ≠ 0) (h : n < 3 * j) :
    termA q n j = 0 := by
  unfold termA; rw [if_neg hn, if_neg (by omega)]

private lemma termA_eq {K : Type*} [Field K] (q : K) {n j : ℕ} (hn : n ≠ 0) (h : 3 * j ≤ n) :
    termA q n j =
      q ^ (3 * j ^ 2) * (1 - q ^ (2 * n)) * qfac q 3 (n - j - 1) * qfac q 1 (3 * j) /
        (qfac q 1 (n - 3 * j) * qfac q 3 (2 * j) * qfac q 3 j) := by
  unfold termA; rw [if_neg hn, if_pos h]

private lemma termB_eq_zero {K : Type*} [Field K] (q : K) {n j : ℕ} (h : n < 3 * j + 1) :
    termB q n j = 0 := by
  unfold termB; rw [if_neg (by omega), if_neg (by omega)]

private lemma termB_eq_edge {K : Type*} [Field K] (q : K) {n j : ℕ} (h : 3 * j + 1 = n) :
    termB q n j = q ^ (3 * j ^ 2 + 3 * j) * qfac q 1 (3 * j) / qfac q 3 j := by
  unfold termB; rw [if_pos h]

private lemma termB_eq_lt {K : Type*} [Field K] (q : K) {n j : ℕ} (h : 3 * j + 1 < n) :
    termB q n j =
      q ^ (3 * j ^ 2 + 3 * j) * (1 - q ^ (3 * j + 2) + q ^ (n + 1) - q ^ (n + 3 * j + 2)) *
        qfac q 3 (n - j - 1) * qfac q 1 (3 * j) /
        (qfac q 1 (n - 3 * j - 1) * qfac q 3 (2 * j + 1) * qfac q 3 j) := by
  unfold termB; rw [if_neg (by omega), if_pos h]

private lemma termC_eq_zero {K : Type*} [Field K] (q : K) {n j : ℕ} (h : n < 3 * j + 1) :
    termC q n j = 0 := by
  unfold termC; rw [if_neg (by omega), if_neg (by omega)]

private lemma termC_eq_edge {K : Type*} [Field K] (q : K) {n j : ℕ} (h : 3 * j + 1 = n) :
    termC q n j = q ^ (3 * j ^ 2 + 3 * j) * qfac q 1 (3 * j) / qfac q 3 j := by
  unfold termC; rw [if_pos h]

private lemma termC_eq_lt {K : Type*} [Field K] (q : K) {n j : ℕ} (h : 3 * j + 1 < n) :
    termC q n j =
      q ^ (3 * j ^ 2 + 3 * j) * (1 - q ^ (3 * j + 1) + q ^ n - q ^ (n + 3 * j + 2)) *
        qfac q 3 (n - j - 1) * qfac q 1 (3 * j) /
        (qfac q 1 (n - 3 * j - 1) * qfac q 3 (2 * j + 1) * qfac q 3 j) := by
  unfold termC; rw [if_neg (by omega), if_pos h]

private lemma certGA_eq_zero {K : Type*} [Field K] (q : K) {n j : ℕ} (h : n < 3 * j + 3) :
    certGA q n j = 0 := by
  unfold certGA; rw [if_neg (by omega)]

private lemma certGA_eq {K : Type*} [Field K] (q : K) {n j : ℕ} (h : 3 * j + 3 ≤ n) :
    certGA q n j =
      -(q ^ (3 * j ^ 2 + 3 * j + n)) * qfac q 3 (n - j - 2) * qfac q 1 (3 * j + 2) /
        (qfac q 1 (n - 3 * j - 3) * qfac q 3 (2 * j + 1) * qfac q 3 j) := by
  unfold certGA; rw [if_pos h]

private lemma termB_step {K : Type*} [Field K] (q : K)
    (hreg : ∀ k : ℕ, k ≠ 0 → 1 - q ^ k ≠ 0) (n j : ℕ) :
    termB q (n + 1) j = (1 + q ^ (2 * n + 1)) * termB q n j + q ^ n * termA q n j -
      q ^ (n + 1) * termC q n j := by
  by_cases hn0 : n = 0
  · subst hn0
    by_cases hj : j = 0
    · subst hj; simp [termA, termB, termC, qfac]
    · rw [termB_eq_zero q (by omega), termB_eq_zero q (by omega), termC_eq_zero q (by omega)]
      simp [termA, hj]
  · have hcases : 3 * j > n ∨ 3 * j = n ∨ 3 * j + 1 = n ∨ 3 * j + 1 < n := by omega
    rcases hcases with hc | hc | hc | hc
    · rw [termB_eq_zero q (by omega), termB_eq_zero q (by omega),
          termA_eq_zero q hn0 (by omega), termC_eq_zero q (by omega)]
      ring
    · subst hc
      rw [termB_eq_edge q (by omega), termB_eq_zero q (by omega),
          termA_eq q hn0 (by omega), termC_eq_zero q (by omega)]
      rw [show 3 * j - 3 * j = 0 by omega, show 3 * j - j - 1 = 2 * j - 1 by omega, qfac_zero]
      have h2j : 2 * j = (2 * j - 1) + 1 := by omega
      have h1 : qfac q 3 (2 * j) = qfac q 3 (2 * j - 1) * (1 - q ^ (2 * (3 * j))) := by
        have := qfac_succ q 3 (2 * j - 1)
        rw [← h2j] at this
        simpa [show 3 * (2 * j) = 2 * (3 * j) by ring] using this
      rw [h1]
      have hf1 := qfac_ne_zero q hreg 3 (2 * j - 1) (by omega)
      have hf2 := qfac_ne_zero q hreg 3 j (by omega)
      have hf3 := hreg (2 * (3 * j)) (by omega)
      rw [pow_add]
      field_simp [hf1, hf2, hf3]
      ring
    · subst hc
      rw [termB_eq_lt q (by omega), termB_eq_edge q rfl,
          termA_eq q hn0 (by omega), termC_eq_edge q rfl]
      rw [show 3 * j + 1 + 1 - j - 1 = 2 * j + 1 by omega,
          show 3 * j + 1 + 1 - 3 * j - 1 = 1 by omega,
          show 3 * j + 1 - j - 1 = 2 * j by omega,
          show 3 * j + 1 - 3 * j = 1 by omega]
      rw [qfac_succ q 3 (2 * j), qfac_succ q 1 0, qfac_zero]
      have hf1 := qfac_ne_zero q hreg 3 (2 * j) (by omega)
      have hf2 := qfac_ne_zero q hreg 3 j (by omega)
      have hf3 := hreg (6 * j + 3) (by omega)
      have hf4 : 1 - q ≠ 0 := by simpa using hreg 1 (by omega)
      simp only [show 1 * (0 + 1) = 1 by rfl, pow_one,
        show 2 * (3 * j + 1) = 6 * j + 2 by ring, show 3 * (2 * j + 1) = 6 * j + 3 by ring,
        show 3 * j + 1 + 1 + 1 = 3 * j + 3 by ring,
        show 3 * j + 1 + 1 + 3 * j + 2 = 6 * j + 4 by ring,
        show 3 * j + 1 + 1 = 3 * j + 2 by ring]
      field_simp [hf1, hf2, hf3, hf4]
      rw [show 6 * j + 4 = 3 * j + 3 * j + 4 by ring,
          show 6 * j + 3 = 3 * j + 3 * j + 3 by ring,
          show 6 * j + 2 = 3 * j + 3 * j + 2 by ring]
      simp only [pow_add, pow_one]
      ring
    · rw [termB_eq_lt q (by omega), termB_eq_lt q hc,
          termA_eq q hn0 (by omega), termC_eq_lt q hc]
      set u := n - j - 1
      set v := n - 3 * j - 1
      have hu : n + 1 - j - 1 = u + 1 := by omega
      have hv1 : n + 1 - 3 * j - 1 = v + 1 := by omega
      have hv2 : n - 3 * j = v + 1 := by omega
      rw [hu, hv1, hv2, qfac_succ q 3 u, qfac_succ q 1 v, qfac_succ q 3 (2 * j)]
      have h3u : 3 * (u + 1) = 3 * n - 3 * j := by omega
      have hv1' : 1 * (v + 1) = n - 3 * j := by omega
      have h2j1 : 3 * (2 * j + 1) = 6 * j + 3 := by omega
      rw [h3u, hv1', h2j1]
      have hf1 := qfac_ne_zero q hreg 1 v (by omega)
      have hf2 := qfac_ne_zero q hreg 3 (2 * j) (by omega)
      have hf3 := qfac_ne_zero q hreg 3 j (by omega)
      have hf4 := hreg (n - 3 * j) (by omega)
      have hf5 := hreg (6 * j + 3) (by omega)
      have hac : q ^ (3 * j) * q ^ (n - 3 * j) = q ^ n := by rw [← pow_add]; congr 1; omega
      have hq3u : q ^ (3 * n - 3 * j) = q ^ n * q ^ n * q ^ (n - 3 * j) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      have hq2n : q ^ (2 * n) = q ^ n * q ^ n := by rw [← pow_add]; congr 1; omega
      have hq2n1 : q ^ (2 * n + 1) = q * (q ^ n * q ^ n) := by rw [← pow_add, ← pow_succ']; congr 1; omega
      have hqn1 : q ^ (n + 1) = q * q ^ n := by rw [pow_succ']
      have hqn2 : q ^ (n + 1 + 1) = q ^ 2 * q ^ n := by rw [← pow_add]; congr 1; omega
      have hq3j2 : q ^ (3 * j + 2) = q ^ 2 * q ^ (3 * j) := by rw [← pow_add]; congr 1; omega
      have hq3j1 : q ^ (3 * j + 1) = q * q ^ (3 * j) := by rw [pow_succ']
      have hq6j3 : q ^ (6 * j + 3) = q ^ 3 * (q ^ (3 * j) * q ^ (3 * j)) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      have hqn3j2 : q ^ (n + 3 * j + 2) = q ^ 2 * q ^ n * q ^ (3 * j) := by
        rw [mul_assoc, ← pow_add, ← pow_add]; congr 1; omega
      have hqn13j2 : q ^ (n + 1 + 3 * j + 2) = q ^ 3 * q ^ n * q ^ (3 * j) := by
        rw [mul_assoc, ← pow_add, ← pow_add]; congr 1; omega
      have hqnb : q ^ (3 * j ^ 2 + 3 * j) = q ^ (3 * j ^ 2) * q ^ (3 * j) := by rw [pow_add]
      field_simp [hf1, hf2, hf3, hf4, hf5]
      rw [hq3u, hq2n, hq2n1, hqn2, hqn1, hq3j2, hq3j1, hq6j3, hqn3j2, hqn13j2, hqnb, ← hac]
      ring

private lemma termC_step {K : Type*} [Field K] (q : K)
    (hreg : ∀ k : ℕ, k ≠ 0 → 1 - q ^ k ≠ 0) (n j : ℕ) :
    termC q (n + 1) j = (1 + q ^ (2 * n + 1)) * termC q n j + q ^ n * termA q n j -
      q ^ n * termB q n j := by
  by_cases hn0 : n = 0
  · subst hn0
    by_cases hj : j = 0
    · subst hj; simp [termA, termB, termC, qfac]
    · rw [termC_eq_zero q (by omega), termC_eq_zero q (by omega), termB_eq_zero q (by omega)]
      simp [termA, hj]
  · have hcases : 3 * j > n ∨ 3 * j = n ∨ 3 * j + 1 = n ∨ 3 * j + 1 < n := by omega
    rcases hcases with hc | hc | hc | hc
    · rw [termC_eq_zero q (by omega), termC_eq_zero q (by omega),
          termA_eq_zero q hn0 (by omega), termB_eq_zero q (by omega)]
      ring
    · subst hc
      rw [termC_eq_edge q (by omega), termC_eq_zero q (by omega),
          termA_eq q hn0 (by omega), termB_eq_zero q (by omega)]
      rw [show 3 * j - 3 * j = 0 by omega, show 3 * j - j - 1 = 2 * j - 1 by omega, qfac_zero]
      have h2j : 2 * j = (2 * j - 1) + 1 := by omega
      have h1 : qfac q 3 (2 * j) = qfac q 3 (2 * j - 1) * (1 - q ^ (2 * (3 * j))) := by
        have := qfac_succ q 3 (2 * j - 1)
        rw [← h2j] at this
        simpa [show 3 * (2 * j) = 2 * (3 * j) by ring] using this
      rw [h1]
      have hf1 := qfac_ne_zero q hreg 3 (2 * j - 1) (by omega)
      have hf2 := qfac_ne_zero q hreg 3 j (by omega)
      have hf3 := hreg (2 * (3 * j)) (by omega)
      rw [pow_add]
      field_simp [hf1, hf2, hf3]
      ring
    · subst hc
      rw [termC_eq_lt q (by omega), termC_eq_edge q rfl,
          termA_eq q hn0 (by omega), termB_eq_edge q rfl]
      rw [show 3 * j + 1 + 1 - j - 1 = 2 * j + 1 by omega,
          show 3 * j + 1 + 1 - 3 * j - 1 = 1 by omega,
          show 3 * j + 1 - j - 1 = 2 * j by omega,
          show 3 * j + 1 - 3 * j = 1 by omega]
      rw [qfac_succ q 3 (2 * j), qfac_succ q 1 0, qfac_zero]
      have hf1 := qfac_ne_zero q hreg 3 (2 * j) (by omega)
      have hf2 := qfac_ne_zero q hreg 3 j (by omega)
      have hf3 := hreg (6 * j + 3) (by omega)
      have hf4 : 1 - q ≠ 0 := by simpa using hreg 1 (by omega)
      simp only [show 1 * (0 + 1) = 1 by rfl, pow_one,
        show 2 * (3 * j + 1) = 6 * j + 2 by ring, show 3 * (2 * j + 1) = 6 * j + 3 by ring,
        show 3 * j + 1 + 1 + 3 * j + 2 = 6 * j + 4 by ring,
        show 3 * j + 1 + 1 = 3 * j + 2 by ring]
      field_simp [hf1, hf2, hf3, hf4]
      rw [show 6 * j + 4 = 3 * j + 3 * j + 4 by ring,
          show 6 * j + 3 = 3 * j + 3 * j + 3 by ring,
          show 6 * j + 2 = 3 * j + 3 * j + 2 by ring]
      simp only [pow_add, pow_one]
      ring
    · rw [termC_eq_lt q (by omega), termC_eq_lt q hc,
          termA_eq q hn0 (by omega), termB_eq_lt q hc]
      set u := n - j - 1
      set v := n - 3 * j - 1
      have hu : n + 1 - j - 1 = u + 1 := by omega
      have hv1 : n + 1 - 3 * j - 1 = v + 1 := by omega
      have hv2 : n - 3 * j = v + 1 := by omega
      rw [hu, hv1, hv2, qfac_succ q 3 u, qfac_succ q 1 v, qfac_succ q 3 (2 * j)]
      have h3u : 3 * (u + 1) = 3 * n - 3 * j := by omega
      have hv1' : 1 * (v + 1) = n - 3 * j := by omega
      have h2j1 : 3 * (2 * j + 1) = 6 * j + 3 := by omega
      rw [h3u, hv1', h2j1]
      have hf1 := qfac_ne_zero q hreg 1 v (by omega)
      have hf2 := qfac_ne_zero q hreg 3 (2 * j) (by omega)
      have hf3 := qfac_ne_zero q hreg 3 j (by omega)
      have hf4 := hreg (n - 3 * j) (by omega)
      have hf5 := hreg (6 * j + 3) (by omega)
      have hac : q ^ (3 * j) * q ^ (n - 3 * j) = q ^ n := by rw [← pow_add]; congr 1; omega
      have hq3u : q ^ (3 * n - 3 * j) = q ^ n * q ^ n * q ^ (n - 3 * j) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      have hq2n : q ^ (2 * n) = q ^ n * q ^ n := by rw [← pow_add]; congr 1; omega
      have hq2n1 : q ^ (2 * n + 1) = q * (q ^ n * q ^ n) := by rw [← pow_add, ← pow_succ']; congr 1; omega
      have hqn1 : q ^ (n + 1) = q * q ^ n := by rw [pow_succ']
      have hq3j2 : q ^ (3 * j + 2) = q ^ 2 * q ^ (3 * j) := by rw [← pow_add]; congr 1; omega
      have hq3j1 : q ^ (3 * j + 1) = q * q ^ (3 * j) := by rw [pow_succ']
      have hq6j3 : q ^ (6 * j + 3) = q ^ 3 * (q ^ (3 * j) * q ^ (3 * j)) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      have hqn3j2 : q ^ (n + 3 * j + 2) = q ^ 2 * q ^ n * q ^ (3 * j) := by
        rw [mul_assoc, ← pow_add, ← pow_add]; congr 1; omega
      have hqn13j2 : q ^ (n + 1 + 3 * j + 2) = q ^ 3 * q ^ n * q ^ (3 * j) := by
        rw [mul_assoc, ← pow_add, ← pow_add]; congr 1; omega
      have hqnb : q ^ (3 * j ^ 2 + 3 * j) = q ^ (3 * j ^ 2) * q ^ (3 * j) := by rw [pow_add]
      field_simp [hf1, hf2, hf3, hf4, hf5]
      rw [hq3u, hq2n, hq2n1, hqn1, hq3j2, hq3j1, hq6j3, hqn3j2, hqn13j2, hqnb, ← hac]
      ring

private def certGAPrev {K : Type*} [Field K] (q : K) (n j : ℕ) : K :=
  if j = 0 then 0 else certGA q n (j - 1)

private lemma certGAPrev_zero {K : Type*} [Field K] (q : K) (n : ℕ) :
    certGAPrev q n 0 = 0 := by
  simp [certGAPrev]

private lemma certGAPrev_ne_zero {K : Type*} [Field K] (q : K) (n : ℕ) {j : ℕ} (hj : j ≠ 0) :
    certGAPrev q n j = certGA q n (j - 1) := by
  simp [certGAPrev, hj]

private lemma termA_step {K : Type*} [Field K] (q : K)
    (hreg : ∀ k : ℕ, k ≠ 0 → 1 - q ^ k ≠ 0) (n j : ℕ) :
    termA q (n + 1) j - (1 + q ^ (2 * n + 1)) * termA q n j -
      q ^ (n + 1) * (termB q n j + termC q n j) =
      certGA q (n + 1) j - certGAPrev q (n + 1) j := by
  by_cases hn0 : n = 0
  · subst hn0
    by_cases hj : j = 0
    · subst hj
      rw [termA_eq q (by omega) (by omega), termB_eq_zero q (by omega),
          termC_eq_zero q (by omega), certGA_eq_zero q (by omega), certGAPrev_zero]
      have hA0 : termA q 0 0 = 1 := by simp [termA]
      rw [hA0]
      have hf : 1 - q ≠ 0 := by simpa using hreg 1 (by omega)
      simp [qfac]
      field_simp [hf]
      ring
    · rw [termA_eq_zero q (by omega) (by omega), termB_eq_zero q (by omega),
          termC_eq_zero q (by omega), certGA_eq_zero q (by omega),
          certGAPrev_ne_zero q _ hj, certGA_eq_zero q (by omega)]
      have hA0 : termA q 0 j = 0 := by simp [termA, hj]
      rw [hA0]
      ring
  · have hcases : 3 * j > n + 1 ∨ 3 * j = n + 1 ∨ 3 * j = n ∨ 3 * j + 1 = n ∨ 3 * j + 2 ≤ n := by omega
    rcases hcases with hc | hc | hc | hc | hc
    · rw [termA_eq_zero q (by omega) (by omega), termA_eq_zero q hn0 (by omega),
          termB_eq_zero q (by omega), termC_eq_zero q (by omega),
          certGA_eq_zero q (by omega)]
      by_cases hj0 : j = 0
      · subst hj0; omega
      · rw [certGAPrev_ne_zero q _ hj0, certGA_eq_zero q (by omega)]; ring
    · -- 3 * j = n + 1 (so j >= 1)
      have hjne : j ≠ 0 := by omega
      rw [termA_eq q (by omega) (by omega), termA_eq_zero q hn0 (by omega),
          termB_eq_zero q (by omega), termC_eq_zero q (by omega),
          certGA_eq_zero q (by omega), certGAPrev_ne_zero q _ hjne, certGA_eq q (by omega)]
      set j' := j - 1
      have hj : j = j' + 1 := by omega
      have hn : n = 3 * j' + 2 := by omega
      rw [hn, hj]
      rw [show 3 * j' + 2 + 1 - (j' + 1) - 1 = 2 * j' + 1 by omega,
          show 3 * j' + 2 + 1 - 3 * (j' + 1) = 0 by omega,
          show 3 * j' + 2 + 1 - j' - 2 = 2 * j' + 1 by omega,
          show 3 * j' + 2 + 1 - 3 * j' - 3 = 0 by omega,
          show 2 * (j' + 1) = 2 * j' + 2 by ring,
          show 3 * (j' + 1) = 3 * j' + 3 by ring,
          show 2 * (3 * j' + 2 + 1) = 6 * j' + 6 by ring]
      rw [qfac_zero, qfac_succ q 3 (2 * j' + 1), qfac_succ q 3 j', qfac_succ q 1 (3 * j' + 2)]
      simp only [show 3 * (2 * j' + 1 + 1) = 6 * j' + 6 by ring,
        show 1 * (3 * j' + 2 + 1) = 3 * j' + 3 by ring,
        show 3 * (j' + 1) = 3 * j' + 3 by ring]
      have hf1 := qfac_ne_zero q hreg 3 (2 * j' + 1) (by omega)
      have hf2 := qfac_ne_zero q hreg 3 j' (by omega)
      have hf3 := hreg (6 * j' + 6) (by omega)
      have hf4 := hreg (3 * j' + 3) (by omega)
      have hexp : 3 * (j' + 1) ^ 2 = 3 * j' ^ 2 + 3 * j' + (3 * j' + 2 + 1) := by ring
      rw [hexp]
      field_simp [hf1, hf2, hf3, hf4]
      ring
    · -- 3 * j = n (so j >= 1)
      have hjne : j ≠ 0 := by omega
      rw [termA_eq q (by omega) (by omega), termA_eq q hn0 (by omega),
          termB_eq_zero q (by omega), termC_eq_zero q (by omega),
          certGA_eq_zero q (by omega), certGAPrev_ne_zero q _ hjne, certGA_eq q (by omega)]
      set j' := j - 1
      have hj : j = j' + 1 := by omega
      have hn : n = 3 * j' + 3 := by omega
      rw [hn, hj]
      rw [show 3 * j' + 3 + 1 - (j' + 1) - 1 = 2 * j' + 2 by omega,
          show 3 * j' + 3 + 1 - 3 * (j' + 1) = 1 by omega,
          show 3 * j' + 3 - (j' + 1) - 1 = 2 * j' + 1 by omega,
          show 3 * j' + 3 - 3 * (j' + 1) = 0 by omega,
          show 3 * j' + 3 + 1 - j' - 2 = 2 * j' + 2 by omega,
          show 3 * j' + 3 + 1 - 3 * j' - 3 = 1 by omega,
          show 2 * (j' + 1) = 2 * j' + 2 by ring,
          show 3 * (j' + 1) = 3 * j' + 3 by ring]
      rw [qfac_succ q 3 (2 * j' + 1), qfac_succ q 3 j', qfac_succ q 1 (3 * j' + 2),
          qfac_succ q 1 0, qfac_zero]
      simp only [show 3 * (2 * j' + 1 + 1) = 6 * j' + 6 by ring,
        show 1 * (3 * j' + 2 + 1) = 3 * j' + 3 by ring,
        show 3 * (j' + 1) = 3 * j' + 3 by ring,
        show 1 * (0 + 1) = 1 by rfl, pow_one,
        show 2 * (3 * j' + 3 + 1) = 6 * j' + 8 by ring,
        show 2 * (3 * j' + 3) = 6 * j' + 6 by ring]
      have hf1 := qfac_ne_zero q hreg 3 (2 * j' + 1) (by omega)
      have hf2 := qfac_ne_zero q hreg 3 j' (by omega)
      have hf3 := hreg (6 * j' + 6) (by omega)
      have hf4 := hreg (3 * j' + 3) (by omega)
      have hf5 : 1 - q ≠ 0 := by simpa using hreg 1 (by omega)
      have hexp : 3 * j' ^ 2 + 3 * j' + (3 * j' + 3 + 1) = 3 * (j' + 1) ^ 2 + 1 := by ring
      rw [hexp, pow_succ]
      field_simp [hf1, hf2, hf3, hf4, hf5]
      rw [show 6 * j' + 8 = 6 * j' + 6 + 2 by ring,
          show 6 * j' + 7 = 6 * j' + 6 + 1 by ring]
      simp only [pow_add, pow_one]
      ring
    · -- 3 * j + 1 = n
      by_cases hj0 : j = 0
      · subst hj0
        have hn1 : n = 1 := by omega
        subst hn1
        rw [termA_eq q (by omega) (by omega), termA_eq q (by omega) (by omega),
            termB_eq_edge q (by omega), termC_eq_edge q (by omega),
            certGA_eq_zero q (by omega), certGAPrev_zero]
        have hf1 : 1 - q ≠ 0 := by simpa using hreg 1 (by omega)
        have hf2 := hreg 2 (by omega)
        simp [qfac, Finset.prod_range_succ]
        field_simp [hf1, hf2]
        ring
      · rw [termA_eq q (by omega) (by omega), termA_eq q hn0 (by omega),
            termB_eq_edge q hc, termC_eq_edge q hc,
            certGA_eq_zero q (by omega), certGAPrev_ne_zero q _ hj0, certGA_eq q (by omega)]
        set j' := j - 1
        have hj : j = j' + 1 := by omega
        have hn : n = 3 * j' + 4 := by omega
        rw [hn, hj]
        rw [show 3 * j' + 4 + 1 - (j' + 1) - 1 = 2 * j' + 3 by omega,
            show 3 * j' + 4 + 1 - 3 * (j' + 1) = 2 by omega,
            show 3 * j' + 4 - (j' + 1) - 1 = 2 * j' + 2 by omega,
            show 3 * j' + 4 - 3 * (j' + 1) = 1 by omega,
            show 3 * j' + 4 + 1 - j' - 2 = 2 * j' + 3 by omega,
            show 3 * j' + 4 + 1 - 3 * j' - 3 = 2 by omega,
            show 2 * (j' + 1) = 2 * j' + 2 by ring,
            show 3 * (j' + 1) = 3 * j' + 3 by ring]
        rw [qfac_succ q 3 (2 * j' + 2), qfac_succ q 3 (2 * j' + 1), qfac_succ q 3 j',
            qfac_succ q 1 (3 * j' + 2), qfac_succ q 1 1, qfac_succ q 1 0, qfac_zero]
        simp only [show 3 * (2 * j' + 2 + 1) = 6 * j' + 9 by ring,
          show 3 * (2 * j' + 1 + 1) = 6 * j' + 6 by ring,
          show 1 * (3 * j' + 2 + 1) = 3 * j' + 3 by ring,
          show 3 * (j' + 1) = 3 * j' + 3 by ring,
          show 1 * (1 + 1) = 2 by rfl, show 1 * (0 + 1) = 1 by rfl, pow_one,
          show 2 * (3 * j' + 4 + 1) = 6 * j' + 10 by ring,
          show 2 * (3 * j' + 4) = 6 * j' + 8 by ring]
        have hf1 := qfac_ne_zero q hreg 3 (2 * j' + 1) (by omega)
        have hf2 := qfac_ne_zero q hreg 3 j' (by omega)
        have hf3 := hreg (6 * j' + 6) (by omega)
        have hf4 := hreg (3 * j' + 3) (by omega)
        have hf5 : 1 - q ≠ 0 := by simpa using hreg 1 (by omega)
        have hf6 := hreg 2 (by omega)
        have he2 : 3 * j' ^ 2 + 3 * j' + (3 * j' + 4 + 1) = 3 * (j' + 1) ^ 2 + 2 := by ring
        rw [he2]
        field_simp [hf1, hf2, hf3, hf4, hf5, hf6]
        rw [show 6 * j' + 10 = 3 * j' + 3 * j' + 10 by ring,
            show 6 * j' + 9 = 3 * j' + 3 * j' + 9 by ring,
            show 6 * j' + 8 = 3 * j' + 3 * j' + 8 by ring,
            show 6 * j' + 6 = 3 * j' + 3 * j' + 6 by ring,
            show 3 * j' + 4 + 1 = 3 * j' + 5 by ring]
        simp only [pow_add]
        ring
    · -- General case: 3 * j + 2 ≤ n
      by_cases hj0 : j = 0
      · subst hj0
        rw [termA_eq q (by omega) (by omega), termA_eq q hn0 (by omega),
            termB_eq_lt q (by omega), termC_eq_lt q (by omega),
            certGA_eq q (by omega), certGAPrev_zero]
        set u := n - 2
        have hn : n = u + 2 := by omega
        rw [hn]
        simp only [mul_zero, Nat.sub_zero, zero_add]
        rw [show u + 2 + 1 - 1 = u + 2 by omega,
            show u + 2 - 1 = u + 1 by omega,
            show u + 2 + 1 - 2 = u + 1 by omega,
            show u + 2 + 1 - 3 = u by omega]
        rw [qfac_succ q 3 (u + 1), qfac_succ q 1 (u + 2), qfac_succ q 1 (u + 1),
            qfac_succ q 1 u, qfac_succ q 3 0, qfac_succ q 1 1, qfac_succ q 1 0, qfac_zero]
        simp only [Nat.reduceAdd, one_mul, mul_one, qfac_zero,
          show 3 * (u + 1 + 1) = 3 * u + 6 by ring,
          show 1 * (u + 2 + 1) = u + 3 by ring,
          show 1 * (u + 1 + 1) = u + 2 by ring,
          show 1 * (u + 1) = u + 1 by ring,
          show 3 * (0 + 1) = 3 by rfl, show 1 * (1 + 1) = 2 by rfl, show 1 * (0 + 1) = 1 by rfl,
          show 2 * (u + 2 + 1) = 2 * u + 6 by ring,
          show 2 * (u + 2) = 2 * u + 4 by ring]
        have hf1 := qfac_ne_zero q hreg 1 u (by omega)
        have hf2 := hreg (u + 1) (by omega)
        have hf3 := hreg (u + 2) (by omega)
        have hf4 := hreg (u + 3) (by omega)
        have hf5 := hreg 3 (by omega)
        field_simp [hf1, hf2, hf3, hf4, hf5]
        simp only [add_zero, mul_zero, zero_pow (by omega : 2 ≠ 0), pow_zero]
        rw [show 3 * u + 6 = u + u + u + 6 by ring,
            show 2 * u + 6 = u + u + 6 by ring,
            show 2 * u + 5 = u + u + 5 by ring,
            show 2 * u + 4 = u + u + 4 by ring,
            show u + 2 + 1 = u + 3 by ring,
            show u + 2 + 2 = u + 4 by ring]
        simp only [pow_add, pow_one]
        ring
      · -- General case: j >= 1 and 3 * j + 2 <= n
        rw [termA_eq q (by omega) (by omega), termA_eq q hn0 (by omega),
            termB_eq_lt q (by omega), termC_eq_lt q (by omega),
            certGA_eq q (by omega), certGAPrev_ne_zero q _ hj0, certGA_eq q (by omega)]
        set j' := j - 1 with hj'_def
        set v := n - 3 * j - 2
        set u := n - j - 1
        have hj : j = j' + 1 := by omega
        have hn1_j : n + 1 - j - 1 = u + 1 := by omega
        have hn1_3j : n + 1 - 3 * j = v + 3 := by omega
        have hn_3j : n - 3 * j = v + 2 := by omega
        have hn_3j1 : n - 3 * j - 1 = v + 1 := by omega
        have hn1_j2 : n + 1 - j - 2 = u := by omega
        have hn1_3j3 : n + 1 - 3 * j - 3 = v := by omega
        have hn1_jp2 : n + 1 - j' - 2 = u + 1 := by omega
        have hn1_3jp3 : n + 1 - 3 * j' - 3 = v + 3 := by omega
        rw [hn1_j2, hn1_3j3, hn_3j1, hn1_j, hn1_3j, hn_3j, hn1_jp2, hn1_3jp3]
        rw [show 2 * j' + 1 = 2 * j - 1 by omega, show 3 * j' + 2 = 3 * j - 1 by omega]
        have h2j : 2 * j = (2 * j - 1) + 1 := by omega
        have h2j1 : 2 * j + 1 = (2 * j - 1) + 2 := by omega
        have h3j : 3 * j = (3 * j - 1) + 1 := by omega
        have h3j2 : 3 * j + 2 = (3 * j - 1) + 3 := by omega
        have hqfac_j : qfac q 3 j = qfac q 3 j' * (1 - q ^ (3 * j)) := by
          conv_lhs => rw [hj]
          rw [qfac_succ q 3 j', show 3 * (j' + 1) = 3 * j by omega]
        have hqfac_2j : qfac q 3 (2 * j) = qfac q 3 (2 * j - 1) * (1 - q ^ (6 * j)) := by
          conv_lhs => rw [h2j]
          rw [qfac_succ q 3 (2 * j - 1), show 3 * (2 * j - 1 + 1) = 6 * j by omega]
        have hqfac_2j1 : qfac q 3 (2 * j + 1) =
            qfac q 3 (2 * j - 1) * (1 - q ^ (6 * j)) * (1 - q ^ (6 * j + 3)) := by
          rw [qfac_succ q 3 (2 * j), hqfac_2j, show 3 * (2 * j + 1) = 6 * j + 3 by omega]
        have hqfac_3j : qfac q 1 (3 * j) = qfac q 1 (3 * j - 1) * (1 - q ^ (3 * j)) := by
          conv_lhs => rw [h3j]
          rw [qfac_succ q 1 (3 * j - 1), show 1 * (3 * j - 1 + 1) = 3 * j by omega]
        have hqfac_3j2 : qfac q 1 (3 * j + 2) =
            qfac q 1 (3 * j - 1) * (1 - q ^ (3 * j)) * (1 - q ^ (3 * j + 1)) * (1 - q ^ (3 * j + 2)) := by
          rw [qfac_succ q 1 (3 * j + 1), qfac_succ q 1 (3 * j), hqfac_3j,
              show 1 * (3 * j + 1) = 3 * j + 1 by omega, show 1 * (3 * j + 1 + 1) = 3 * j + 2 by omega]
        rw [qfac_succ q 3 u, qfac_succ q 1 (v + 2), qfac_succ q 1 (v + 1), qfac_succ q 1 v,
            hqfac_2j1, hqfac_2j, hqfac_3j2, hqfac_3j, hqfac_j]
        have he_u : 3 * (u + 1) = 3 * n - 3 * j := by omega
        have he_v1 : 1 * (v + 1) = n - 3 * j - 1 := by omega
        have he_v2 : 1 * (v + 1 + 1) = n - 3 * j := by omega
        have he_v3 : 1 * (v + 2 + 1) = n - 3 * j + 1 := by omega
        rw [he_u, he_v1, he_v2, he_v3]
        have hf1 := qfac_ne_zero q hreg 1 v (by omega)
        have hf2 := qfac_ne_zero q hreg 3 (2 * j - 1) (by omega)
        have hf3 := qfac_ne_zero q hreg 3 j' (by omega)
        have hfv1 := hreg (n - 3 * j - 1) (by omega)
        have hfv2 := hreg (n - 3 * j) (by omega)
        have hfv3 := hreg (n - 3 * j + 1) (by omega)
        have hf6j := hreg (6 * j) (by omega)
        have hf6j3 := hreg (6 * j + 3) (by omega)
        have hf3j := hreg (3 * j) (by omega)
        field_simp [hf1, hf2, hf3, hfv1, hfv2, hfv3, hf6j, hf6j3, hf3j]
        have hn_dec : n = 3 * j + (n - 3 * j - 1) + 1 := by omega
        have hqn : q ^ n = q * q ^ (3 * j) * q ^ (n - 3 * j - 1) := by
          conv_lhs => rw [hn_dec]
          simp only [pow_add, pow_one]; ring
        have hqn3j : q ^ (n - 3 * j) = q * q ^ (n - 3 * j - 1) := by
          conv_lhs => rw [show n - 3 * j = (n - 3 * j - 1) + 1 by omega]
          rw [pow_succ']
        have hqn3j1 : q ^ (n - 3 * j + 1) = q ^ 2 * q ^ (n - 3 * j - 1) := by
          conv_lhs => rw [show n - 3 * j + 1 = (n - 3 * j - 1) + 2 by omega]
          rw [pow_add]; ring
        have hq3u : q ^ (3 * n - 3 * j) = q ^ 3 * (q ^ (3 * j)) ^ 2 * (q ^ (n - 3 * j - 1)) ^ 3 := by
          conv_lhs => rw [show 3 * n - 3 * j = 3 + (3 * j) * 2 + (n - 3 * j - 1) * 3 by omega]
          simp only [pow_add, pow_mul]
        have hq6j : q ^ (6 * j) = (q ^ (3 * j)) ^ 2 := by rw [show 6 * j = 3 * j * 2 by ring, pow_mul]
        have hq6j3 : q ^ (6 * j + 3) = q ^ 3 * (q ^ (3 * j)) ^ 2 := by
          rw [pow_add, hq6j]; ring
        have hq2n2 : q ^ (2 * (n + 1)) = q ^ 2 * (q ^ n) ^ 2 := by
          rw [show 2 * (n + 1) = 2 + n * 2 by ring, pow_add, pow_mul]
        have hq2n1 : q ^ (2 * n + 1) = q * (q ^ n) ^ 2 := by
          rw [show 2 * n + 1 = 1 + n * 2 by ring, pow_add, pow_mul, pow_one]
        have hq2n : q ^ (2 * n) = (q ^ n) ^ 2 := by rw [show 2 * n = n * 2 by ring, pow_mul]
        have hqn1 : q ^ (n + 1) = q * q ^ n := by rw [pow_succ']
        have hq3j1 : q ^ (3 * j + 1) = q * q ^ (3 * j) := by rw [pow_succ']
        have hq3j2 : q ^ (3 * j + 2) = q ^ 2 * q ^ (3 * j) := by rw [pow_add]; ring
        have hqn3j2 : q ^ (n + 3 * j + 2) = q ^ 2 * q ^ n * q ^ (3 * j) := by
          rw [show n + 3 * j + 2 = 2 + n + 3 * j by ring, pow_add, pow_add]
        have hqp1 : q ^ (3 * j ^ 2 + 3 * j) = q ^ (3 * j ^ 2) * q ^ (3 * j) := by rw [pow_add]
        have hqp2 : q ^ (3 * j ^ 2 + 3 * j + (n + 1)) = q ^ (3 * j ^ 2) * q ^ (3 * j) * (q * q ^ n) := by
          rw [pow_add, pow_add, pow_add, pow_one]; ring
        have hqp3 : q ^ (3 * j' ^ 2 + 3 * j' + (n + 1)) = q ^ (3 * j ^ 2) * q ^ (n - 3 * j - 1) * q ^ 2 := by
          have hjj : 3 * j' ^ 2 + 3 * j' + 3 * j = 3 * j ^ 2 := by rw [hj]; ring
          have hexp : 3 * j' ^ 2 + 3 * j' + (n + 1) = 3 * j ^ 2 + (n - 3 * j - 1) + 2 := by omega
          rw [hexp, pow_add, pow_add]
        rw [hq3u, hqn3j, hqn3j1, hq6j, hq6j3, hq2n2, hq2n1, hq2n, hqn1, hq3j1, hq3j2, hqn3j2,
            hqp1, hqp2, hqp3, hqn]
        generalize qfac q 3 u = U
        generalize qfac q 1 (3 * j - 1) = R
        generalize q ^ (3 * j ^ 2) = P
        generalize q ^ (3 * j) = A
        generalize q ^ (n - 3 * j - 1) = W
        ring

private lemma telescoping_certGA {K : Type*} [Field K] (q : K) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 2), (certGA q (n + 1) j - certGAPrev q (n + 1) j) = 0 := by
  have hzero : certGA q (n + 1) (n + 1) = 0 := certGA_eq_zero q (by omega)
  have hsum : ∀ M : ℕ, ∑ j ∈ Finset.range (M + 1), (certGA q (n + 1) j - certGAPrev q (n + 1) j) =
      certGA q (n + 1) M := by
    intro M
    induction M with
    | zero => simp [certGAPrev]
    | succ M ih =>
      rw [Finset.sum_range_succ, ih]
      simp only [certGAPrev, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel]
      ring
  rw [hsum (n + 1), hzero]

/-- Andrews's Theorem 4.1 over any field `K` with regular `q : K`. -/
private theorem andrews_thm41 {K : Type*} [Field K] (q : K)
    (hreg : ∀ k : ℕ, k ≠ 0 → 1 - q ^ k ≠ 0) (n : ℕ) :
    Polynomial.aeval q (polyA n) = ∑ j ∈ Finset.range (n + 1), termA q n j ∧
    Polynomial.aeval q (polyB n) = ∑ j ∈ Finset.range (n + 1), termB q n j ∧
    Polynomial.aeval q (polyC n) = ∑ j ∈ Finset.range (n + 1), termC q n j := by
  induction n with
  | zero =>
    simp [polyA_zero, polyB_zero, polyC_zero, termA, termB, termC]
  | succ n ih =>
    rcases ih with ⟨ihA, ihB, ihC⟩
    have hA_pad : ∑ j ∈ Finset.range (n + 2), termA q n j = ∑ j ∈ Finset.range (n + 1), termA q n j := by
      rw [Finset.sum_range_succ]
      have : termA q n (n + 1) = 0 := by
        by_cases hn : n = 0
        · subst hn; simp [termA]
        · exact termA_eq_zero q hn (by omega)
      rw [this, add_zero]
    have hB_pad : ∑ j ∈ Finset.range (n + 2), termB q n j = ∑ j ∈ Finset.range (n + 1), termB q n j := by
      rw [Finset.sum_range_succ, termB_eq_zero q (by omega), add_zero]
    have hC_pad : ∑ j ∈ Finset.range (n + 2), termC q n j = ∑ j ∈ Finset.range (n + 1), termC q n j := by
      rw [Finset.sum_range_succ, termC_eq_zero q (by omega), add_zero]
    refine ⟨?_, ?_, ?_⟩
    · rw [polyA_succ]
      simp only [map_add, map_mul, map_one, map_pow, Polynomial.aeval_X]
      rw [ihA, ihB, ihC, ← hA_pad, ← hB_pad, ← hC_pad]
      have htel := telescoping_certGA q n
      have hdiff : ∑ j ∈ Finset.range (n + 2),
          (termA q (n + 1) j - (1 + q ^ (2 * n + 1)) * termA q n j -
            q ^ (n + 1) * (termB q n j + termC q n j)) = 0 := by
        rw [← htel]
        apply Finset.sum_congr rfl
        intro j _; exact termA_step q hreg n j
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, mul_add] at hdiff
      linear_combination -hdiff
    · rw [polyB_succ]
      simp only [map_sub, map_add, map_mul, map_one, map_pow, Polynomial.aeval_X]
      rw [ihA, ihB, ihC, ← hA_pad, ← hB_pad, ← hC_pad]
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _; exact (termB_step q hreg n j).symm
    · rw [polyC_succ]
      simp only [map_sub, map_add, map_mul, map_one, map_pow, Polynomial.aeval_X]
      rw [ihA, ihB, ihC, ← hA_pad, ← hB_pad, ← hC_pad]
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _; exact (termC_step q hreg n j).symm

/- ### Module 2B: `qBinom`, `qFC` ($q$-Fuss–Catalan), `cycloQ`, and `polyD / polyE / polyF` -/

/-- The `q`-binomial polynomial `[a ; b]_q` over `ℤ`, via the `q`-Pascal recurrence. -/
private noncomputable def qBinom : ℕ → ℕ → Polynomial ℤ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | a + 1, b + 1 => qBinom a (b + 1) + Polynomial.X ^ (a - b) * qBinom a b

private lemma qBinom_zero_right (a : ℕ) : qBinom a 0 = 1 := by cases a <;> rfl

private lemma qBinom_eq_zero_of_lt {a b : ℕ} (h : a < b) : qBinom a b = 0 := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => omega
    | succ b => rfl
  | succ a ih =>
    cases b with
    | zero => omega
    | succ b =>
      simp only [qBinom, ih (by omega : a < b + 1), ih (by omega : a < b), mul_zero, add_zero]

private lemma qBinom_self (a : ℕ) : qBinom a a = 1 := by
  induction a with
  | zero => rfl
  | succ a ih =>
    simp only [qBinom, qBinom_eq_zero_of_lt (by omega : a < a + 1), Nat.sub_self, pow_zero,
      one_mul, zero_add, ih]

private lemma qBinom_coeff_nonneg (a b k : ℕ) : 0 ≤ (qBinom a b).coeff k := by
  induction a generalizing b k with
  | zero =>
    cases b with
    | zero =>
      simp only [qBinom, Polynomial.coeff_one]
      split_ifs <;> omega
    | succ b => simp [qBinom]
  | succ a ih =>
    cases b with
    | zero =>
      simp only [qBinom, Polynomial.coeff_one]
      split_ifs <;> omega
    | succ b =>
      simp only [qBinom, Polynomial.coeff_add, Polynomial.coeff_X_pow_mul']
      have h1 := ih (b + 1) k
      split_ifs
      · have h2 := ih b (k - (a - b)); omega
      · omega

private lemma qBinom_coeff_eq_zero_of_gt {a b k : ℕ} (h : b * (a - b) < k) :
    (qBinom a b).coeff k = 0 := by
  induction a generalizing b k with
  | zero =>
    cases b with
    | zero =>
      simp only [qBinom, Polynomial.coeff_one]
      rw [if_neg (by omega)]
    | succ b => simp [qBinom]
  | succ a ih =>
    cases b with
    | zero =>
      simp only [qBinom, Polynomial.coeff_one]
      rw [if_neg (by omega)]
    | succ b =>
      by_cases hlt : a < b
      · rw [qBinom_eq_zero_of_lt (by omega : a + 1 < b + 1), Polynomial.coeff_zero]
      · simp only [qBinom, Polynomial.coeff_add, Polynomial.coeff_X_pow_mul']
        have h1 : (qBinom a (b + 1)).coeff k = 0 := by
          by_cases hlt2 : a < b + 1
          · rw [qBinom_eq_zero_of_lt hlt2, Polynomial.coeff_zero]
          · apply ih
            have : (b + 1) * (a - (b + 1)) ≤ (b + 1) * (a + 1 - (b + 1)) :=
              Nat.mul_le_mul_left _ (by omega)
            omega
        rw [h1, zero_add]
        split_ifs with hk
        · apply ih
          have hmul : (b + 1) * (a + 1 - (b + 1)) = b * (a - b) + (a - b) := by
            have h1' : a + 1 - (b + 1) = a - b := by omega
            rw [h1']; ring
          omega
        · rfl

private lemma qBinom_eval_one_le (a b : ℕ) : (qBinom a b).eval 1 ≤ (2 : ℤ) ^ a := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => simp [qBinom]
    | succ b => simp [qBinom]
  | succ a ih =>
    cases b with
    | zero =>
      simp only [qBinom, Polynomial.eval_one]
      have : (1 : ℤ) ≤ 2 ^ (a + 1) := one_le_pow₀ (by norm_num)
      exact this
    | succ b =>
      simp only [qBinom, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_X, one_pow, one_mul]
      have h1 := ih (b + 1)
      have h2 := ih b
      rw [pow_succ']
      linarith

private lemma poly_coeff_le_eval_one_of_nonneg (P : Polynomial ℤ) (hnn : ∀ i, 0 ≤ P.coeff i) (k : ℕ) :
    P.coeff k ≤ P.eval 1 := by
  rw [Polynomial.eval_eq_sum_range' (n := max (P.natDegree + 1) (k + 1)) (by omega)]
  simp only [one_pow, mul_one]
  exact Finset.single_le_sum (f := fun i => P.coeff i) (fun i _ => hnn i)
    (Finset.mem_range.mpr (by omega))

private lemma qBinom_coeff_le_two_pow (a b k : ℕ) : (qBinom a b).coeff k ≤ (2 : ℤ) ^ a :=
  le_trans (poly_coeff_le_eval_one_of_nonneg _ (qBinom_coeff_nonneg a b) k) (qBinom_eval_one_le a b)

private lemma qBinom_aeval {K : Type*} [Field K] (q : K) (hreg : ∀ k : ℕ, k ≠ 0 → 1 - q ^ k ≠ 0)
    {a b : ℕ} (h : b ≤ a) :
    Polynomial.aeval q (qBinom a b) = qfac q 1 a / (qfac q 1 b * qfac q 1 (a - b)) := by
  induction a generalizing b with
  | zero =>
    have hb : b = 0 := by omega
    subst hb; simp [qBinom, qfac]
  | succ a ih =>
    cases b with
    | zero =>
      have hf := qfac_ne_zero q hreg 1 (a + 1) (by omega)
      simp only [qBinom, qfac_zero, one_mul, map_one, Nat.sub_zero, div_self hf]
    | succ b =>
      by_cases hba : b + 1 = a + 1
      · have hba' : b = a := by omega
        subst hba'
        have hf := qfac_ne_zero q hreg 1 (b + 1) (by omega)
        simp only [qBinom_self, qfac_zero, mul_one, map_one, Nat.sub_self, div_self hf]
      · have hle1 : b + 1 ≤ a := by omega
        have hle2 : b ≤ a := by omega
        simp only [qBinom, map_add, map_mul, map_pow, Polynomial.aeval_X]
        rw [ih hle1, ih hle2]
        have h1 : a + 1 - (b + 1) = a - b := by omega
        have h2 : a - b = (a - (b + 1)) + 1 := by omega
        rw [h1]
        have hqf_a := qfac_succ q 1 a
        have hqf_b := qfac_succ q 1 b
        have hqf_ab : qfac q 1 (a - b) = qfac q 1 (a - (b + 1)) * (1 - q ^ (a - b)) := by
          conv_lhs => rw [h2]
          rw [qfac_succ q 1 (a - (b + 1)), show 1 * (a - (b + 1) + 1) = a - b by omega]
        rw [hqf_a, hqf_b, hqf_ab]
        simp only [one_mul]
        have hf1 := qfac_ne_zero q hreg 1 b (by omega)
        have hf2 := qfac_ne_zero q hreg 1 (a - (b + 1)) (by omega)
        have hf3 := hreg (b + 1) (by omega)
        have hf4 := hreg (a - b) (by omega)
        have hpow : q ^ (a - b) * q ^ (b + 1) = q ^ (a + 1) := by
          rw [← pow_add]; congr 1; omega
        field_simp [hf1, hf2, hf3, hf4]
        linear_combination -qfac q 1 a * hpow

private lemma qfac_pow_eq {K : Type*} [Field K] (q : K) (s m : ℕ) :
    qfac (q ^ s) 1 m = qfac q s m := by
  unfold qfac
  apply Finset.prod_congr rfl
  intro i _
  rw [one_mul, ← pow_mul]

private lemma qBinom_comp_X_pow_aeval {K : Type*} [Field K] (q : K)
    (hreg : ∀ k : ℕ, k ≠ 0 → 1 - q ^ k ≠ 0) {a b : ℕ} (h : b ≤ a) :
    Polynomial.aeval q ((qBinom a b).comp (Polynomial.X ^ 3)) =
      qfac q 3 a / (qfac q 3 b * qfac q 3 (a - b)) := by
  rw [Polynomial.aeval_comp, map_pow, Polynomial.aeval_X]
  have hreg3 : ∀ k : ℕ, k ≠ 0 → 1 - (q ^ 3) ^ k ≠ 0 := by
    intro k hk; rw [← pow_mul]; exact hreg (3 * k) (by omega)
  rw [qBinom_aeval (q ^ 3) hreg3 h, qfac_pow_eq, qfac_pow_eq, qfac_pow_eq]

/-- The `q`-Fuss–Catalan polynomial `((1 - X) / (1 - X^(3j+1))) * qBinom (3j+1) j` over `ℤ`. -/
private noncomputable def qFC : ℕ → Polynomial ℤ
  | 0 => 1
  | j + 1 =>
    qBinom (3 * (j + 1) + 1) (j + 1) -
      Polynomial.X * (1 + Polynomial.X ^ (j + 1) + Polynomial.X ^ (2 * (j + 1))) *
        qBinom (3 * (j + 1)) j

private lemma qFC_aeval {K : Type*} [Field K] (q : K) (hreg : ∀ k : ℕ, k ≠ 0 → 1 - q ^ k ≠ 0) (j : ℕ) :
    Polynomial.aeval q (qFC j) =
      (1 - q) / (1 - q ^ (3 * j + 1)) * Polynomial.aeval q (qBinom (3 * j + 1) j) := by
  cases j with
  | zero =>
    have hf : 1 - q ≠ 0 := by simpa using hreg 1 (by omega)
    simp [qFC, qBinom, hf]
  | succ j =>
    simp only [qFC, map_sub, map_mul, map_add, map_one, map_pow, Polynomial.aeval_X]
    set m := j + 1
    rw [qBinom_aeval q hreg (by omega : m ≤ 3 * m + 1),
        qBinom_aeval q hreg (by omega : j ≤ 3 * m)]
    have hsub1 : 3 * m + 1 - m = 2 * m + 1 := by omega
    have hsub2 : 3 * m - j = 2 * m + 1 := by omega
    rw [hsub1, hsub2]
    have hqa := qfac_succ q 1 (3 * m)
    have hqb : qfac q 1 m = qfac q 1 j * (1 - q ^ m) := by
      simpa [m] using qfac_succ q 1 j
    rw [hqa, hqb]
    simp only [one_mul]
    have hf1 := qfac_ne_zero q hreg 1 j (by omega)
    have hf2 := qfac_ne_zero q hreg 1 (2 * m + 1) (by omega)
    have hf3 := hreg m (by omega)
    have hf4 := hreg (3 * m + 1) (by omega)
    have hp2 : q ^ (2 * m) = (q ^ m) ^ 2 := by rw [show 2 * m = m * 2 by ring, pow_mul]
    have hp3 : q ^ (3 * m + 1) = q * (q ^ m) ^ 3 := by
      rw [show 3 * m + 1 = 1 + m * 3 by ring, pow_add, pow_mul, pow_one]
    field_simp [hf1, hf2, hf3, hf4]
    rw [hp2, hp3]
    ring

private lemma qFC_comp_X_pow_aeval {K : Type*} [Field K] (q : K)
    (hreg : ∀ k : ℕ, k ≠ 0 → 1 - q ^ k ≠ 0) (j : ℕ) :
    Polynomial.aeval q ((qFC j).comp (Polynomial.X ^ 3)) =
      (1 - q ^ 3) / (1 - q ^ (9 * j + 3)) *
        (qfac q 3 (3 * j + 1) / (qfac q 3 j * qfac q 3 (2 * j + 1))) := by
  rw [Polynomial.aeval_comp, map_pow, Polynomial.aeval_X]
  have hreg3 : ∀ k : ℕ, k ≠ 0 → 1 - (q ^ 3) ^ k ≠ 0 := by
    intro k hk; rw [← pow_mul]; exact hreg (3 * k) (by omega)
  rw [qFC_aeval (q ^ 3) hreg3 j, qBinom_aeval (q ^ 3) hreg3 (by omega),
      qfac_pow_eq, qfac_pow_eq, qfac_pow_eq, ← pow_mul]
  rw [show 3 * (3 * j + 1) = 9 * j + 3 by ring, show 3 * j + 1 - j = 2 * j + 1 by omega]

private lemma norm_aeval_poly_le_of_nonneg (P : Polynomial ℤ) (hnn : ∀ k, 0 ≤ P.coeff k)
    (q : ℂ) : ‖Polynomial.aeval q P‖ ≤ Polynomial.aeval ‖q‖ P := by
  rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range]
  simp only [zsmul_eq_mul]
  calc ‖∑ i ∈ Finset.range (P.natDegree + 1), (P.coeff i : ℂ) * q ^ i‖
      ≤ ∑ i ∈ Finset.range (P.natDegree + 1), ‖(P.coeff i : ℂ) * q ^ i‖ := norm_sum_le _ _
    _ = ∑ i ∈ Finset.range (P.natDegree + 1), (P.coeff i : ℝ) * ‖q‖ ^ i := by
        apply Finset.sum_congr rfl
        intro i _
        rw [norm_mul, norm_pow, Complex.norm_intCast, abs_of_nonneg (by exact_mod_cast hnn i)]

/-- General triangle bound `|qFC j (q^3)| ≤ (6j + 1) * qFC j (r^3)` for all `j ≥ 1`, `‖q‖ = r ∈ (0, 1)`. -/
private lemma norm_qFC_comp_le_general (j : ℕ) (q : ℂ) (hr0 : 0 < ‖q‖) (hr1 : ‖q‖ < 1) :
    ‖Polynomial.aeval q ((qFC j).comp (Polynomial.X ^ 3))‖ ≤
      ((6 * j + 1 : ℕ) : ℝ) * Polynomial.aeval ‖q‖ ((qFC j).comp (Polynomial.X ^ 3)) := by
  set r := ‖q‖
  have hr3_pos : 0 < r ^ 3 := pow_pos hr0 3
  have hr3_lt : r ^ 3 < 1 := pow_lt_one₀ hr0.le hr1 (by omega)
  have hreg_r : ∀ k : ℕ, k ≠ 0 → 1 - r ^ k ≠ 0 := by
    intro k hk
    have : r ^ k < 1 := pow_lt_one₀ hr0.le hr1 hk
    linarith
  cases j with
  | zero =>
    simp [qFC]
  | succ j =>
    have hqFC_eval : Polynomial.aeval q ((qFC (j + 1)).comp (Polynomial.X ^ 3)) =
        Polynomial.aeval (q ^ 3) (qBinom (3 * (j + 1) + 1) (j + 1)) -
          q ^ 3 * (1 + q ^ (3 * (j + 1)) + q ^ (6 * (j + 1))) *
            Polynomial.aeval (q ^ 3) (qBinom (3 * (j + 1)) j) := by
      rw [Polynomial.aeval_comp, map_pow, Polynomial.aeval_X]
      simp only [qFC, map_sub, map_mul, map_add, map_one, map_pow, Polynomial.aeval_X]
      rw [← pow_mul, ← pow_mul, show 3 * (2 * (j + 1)) = 6 * (j + 1) by ring]
    set m := j + 1
    rw [hqFC_eval]
    have htri1 : ‖Polynomial.aeval (q ^ 3) (qBinom (3 * m + 1) m)‖ ≤
        Polynomial.aeval (r ^ 3) (qBinom (3 * m + 1) m) := by
      have := norm_aeval_poly_le_of_nonneg (qBinom (3 * m + 1) m) (qBinom_coeff_nonneg _ _) (q ^ 3)
      simpa [norm_pow, r] using this
    have htri2 : ‖Polynomial.aeval (q ^ 3) (qBinom (3 * m) j)‖ ≤
        Polynomial.aeval (r ^ 3) (qBinom (3 * m) j) := by
      have := norm_aeval_poly_le_of_nonneg (qBinom (3 * m) j) (qBinom_coeff_nonneg _ _) (q ^ 3)
      simpa [norm_pow, r] using this
    have htri3 : ‖q ^ 3 * (1 + q ^ (3 * m) + q ^ (6 * m))‖ ≤ r ^ 3 * (1 + r ^ (3 * m) + r ^ (6 * m)) := by
      rw [norm_mul, norm_pow]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      calc ‖1 + q ^ (3 * m) + q ^ (6 * m)‖
          ≤ ‖1 + q ^ (3 * m)‖ + ‖q ^ (6 * m)‖ := norm_add_le _ _
        _ ≤ (‖(1 : ℂ)‖ + ‖q ^ (3 * m)‖) + ‖q ^ (6 * m)‖ := by linarith [norm_add_le (1 : ℂ) (q ^ (3 * m))]
        _ = 1 + r ^ (3 * m) + r ^ (6 * m) := by simp [r]
    have hnn_b2 : 0 ≤ Polynomial.aeval (r ^ 3) (qBinom (3 * m) j) := by
      have h0 : (0 : ℝ) ≤ ‖Polynomial.aeval (q ^ 3) (qBinom (3 * m) j)‖ := norm_nonneg _
      linarith
    have hbound : ‖Polynomial.aeval (q ^ 3) (qBinom (3 * m + 1) m) -
          q ^ 3 * (1 + q ^ (3 * m) + q ^ (6 * m)) * Polynomial.aeval (q ^ 3) (qBinom (3 * m) j)‖ ≤
        Polynomial.aeval (r ^ 3) (qBinom (3 * m + 1) m) +
          r ^ 3 * (1 + r ^ (3 * m) + r ^ (6 * m)) * Polynomial.aeval (r ^ 3) (qBinom (3 * m) j) := by
      calc _ ≤ ‖Polynomial.aeval (q ^ 3) (qBinom (3 * m + 1) m)‖ +
              ‖q ^ 3 * (1 + q ^ (3 * m) + q ^ (6 * m)) * Polynomial.aeval (q ^ 3) (qBinom (3 * m) j)‖ :=
            norm_sub_le _ _
        _ = ‖Polynomial.aeval (q ^ 3) (qBinom (3 * m + 1) m)‖ +
              ‖q ^ 3 * (1 + q ^ (3 * m) + q ^ (6 * m))‖ * ‖Polynomial.aeval (q ^ 3) (qBinom (3 * m) j)‖ := by
            rw [norm_mul]
        _ ≤ _ := by
            have hmul : ‖q ^ 3 * (1 + q ^ (3 * m) + q ^ (6 * m))‖ *
                ‖Polynomial.aeval (q ^ 3) (qBinom (3 * m) j)‖ ≤
                r ^ 3 * (1 + r ^ (3 * m) + r ^ (6 * m)) *
                Polynomial.aeval (r ^ 3) (qBinom (3 * m) j) :=
              mul_le_mul htri3 htri2 (norm_nonneg _) (by positivity)
            linarith
    -- Now express both terms on the RHS in terms of `qFC m (r^3)`!
    have hreg_r3 : ∀ k : ℕ, k ≠ 0 → 1 - (r ^ 3) ^ k ≠ 0 := by
      intro k hk; rw [← pow_mul]; exact hreg_r (3 * k) (by omega)
    have hFC_r := qFC_aeval (r ^ 3) hreg_r3 m
    have hB1_r := qBinom_aeval (r ^ 3) hreg_r3 (by omega : m ≤ 3 * m + 1)
    have hB2_r := qBinom_aeval (r ^ 3) hreg_r3 (by omega : j ≤ 3 * m)
    have hFC_pos : 0 ≤ Polynomial.aeval r ((qFC m).comp (Polynomial.X ^ 3)) := by
      rw [Polynomial.aeval_comp, map_pow, Polynomial.aeval_X, hFC_r]
      have h1 : 0 < 1 - r ^ 3 := by linarith
      have h2 : 0 < 1 - (r ^ 3) ^ (3 * m + 1) := by
        have := pow_lt_one₀ hr3_pos.le hr3_lt (by omega : 3 * m + 1 ≠ 0); linarith
      have h3 : 0 ≤ Polynomial.aeval (r ^ 3) (qBinom (3 * m + 1) m) := by
        have := norm_nonneg (Polynomial.aeval (q ^ 3) (qBinom (3 * m + 1) m)); linarith
      exact mul_nonneg (div_nonneg h1.le h2.le) h3
    have hgeom : ∀ N : ℕ, (1 - (r ^ 3) ^ N) / (1 - r ^ 3) ≤ (N : ℝ) := by
      intro N
      have hsum : (1 - (r ^ 3) ^ N) / (1 - r ^ 3) = ∑ t ∈ Finset.range N, (r ^ 3) ^ t := by
        have h1 : 1 - r ^ 3 ≠ 0 := by linarith
        rw [div_eq_iff h1]
        exact (geom_sum_mul_neg (r ^ 3) N).symm
      rw [hsum]
      calc ∑ t ∈ Finset.range N, (r ^ 3) ^ t
          ≤ ∑ _t ∈ Finset.range N, (1 : ℝ) := Finset.sum_le_sum fun t _ => pow_le_one₀ hr3_pos.le hr3_lt.le
        _ = (N : ℝ) := by simp
    have hB1_eq : Polynomial.aeval (r ^ 3) (qBinom (3 * m + 1) m) =
        ((1 - (r ^ 3) ^ (3 * m + 1)) / (1 - r ^ 3)) * Polynomial.aeval r ((qFC m).comp (Polynomial.X ^ 3)) := by
      rw [Polynomial.aeval_comp, map_pow, Polynomial.aeval_X, hFC_r]
      have h1 : 1 - r ^ 3 ≠ 0 := by linarith
      have h2 := hreg_r3 (3 * m + 1) (by omega)
      field_simp [h1, h2]
    have hB2_eq : r ^ 3 * (1 + r ^ (3 * m) + r ^ (6 * m)) * Polynomial.aeval (r ^ 3) (qBinom (3 * m) j) =
        r ^ 3 * ((1 - (r ^ 3) ^ (3 * m)) / (1 - r ^ 3)) *
          Polynomial.aeval r ((qFC m).comp (Polynomial.X ^ 3)) := by
      rw [Polynomial.aeval_comp, map_pow, Polynomial.aeval_X, hFC_r, hB1_r, hB2_r]
      have hsub1 : 3 * m + 1 - m = 2 * m + 1 := by omega
      have hsub2 : 3 * m - j = 2 * m + 1 := by omega
      rw [hsub1, hsub2, qfac_succ (r ^ 3) 1 (3 * m)]
      have hqb : qfac (r ^ 3) 1 m = qfac (r ^ 3) 1 j * (1 - (r ^ 3) ^ m) := by
        simpa [m] using qfac_succ (r ^ 3) 1 j
      rw [hqb]
      simp only [one_mul]
      have hf1 := qfac_ne_zero (r ^ 3) hreg_r3 1 j (by omega)
      have hf2 := qfac_ne_zero (r ^ 3) hreg_r3 1 (2 * m + 1) (by omega)
      have hf3 := hreg_r3 m (by omega)
      have hf4 := hreg_r3 (3 * m + 1) (by omega)
      have hf5 : 1 - r ^ 3 ≠ 0 := by linarith
      have hp1 : r ^ (3 * m) = (r ^ 3) ^ m := by rw [pow_mul]
      have hp2 : r ^ (6 * m) = ((r ^ 3) ^ m) ^ 2 := by rw [← pow_mul, ← pow_mul]; congr 1; ring
      have hp3 : (r ^ 3) ^ (3 * m) = ((r ^ 3) ^ m) ^ 3 := by
        rw [← pow_mul (r ^ 3) m 3, mul_comm m 3]
      field_simp [hf1, hf2, hf3, hf4, hf5]
      rw [hp1, hp2, hp3]
      ring
    have h1 := hgeom (3 * m + 1)
    have h2 : r ^ 3 * ((1 - (r ^ 3) ^ (3 * m)) / (1 - r ^ 3)) ≤ (3 * m : ℝ) := by
      calc r ^ 3 * ((1 - (r ^ 3) ^ (3 * m)) / (1 - r ^ 3))
          ≤ 1 * (3 * m : ℝ) := mul_le_mul hr3_lt.le (by exact_mod_cast hgeom (3 * m))
            (div_nonneg (by have := pow_le_one₀ hr3_pos.le hr3_lt.le (n := 3 * m); linarith) (by linarith))
            (by positivity)
        _ = (3 * m : ℝ) := one_mul _
    calc _ ≤ Polynomial.aeval (r ^ 3) (qBinom (3 * m + 1) m) +
              r ^ 3 * (1 + r ^ (3 * m) + r ^ (6 * m)) * Polynomial.aeval (r ^ 3) (qBinom (3 * m) j) := hbound
      _ = (((1 - (r ^ 3) ^ (3 * m + 1)) / (1 - r ^ 3)) +
            r ^ 3 * ((1 - (r ^ 3) ^ (3 * m)) / (1 - r ^ 3))) *
            Polynomial.aeval r ((qFC m).comp (Polynomial.X ^ 3)) := by
          rw [hB1_eq, hB2_eq]; ring
      _ ≤ ((6 * m + 1 : ℕ) : ℝ) * Polynomial.aeval r ((qFC m).comp (Polynomial.X ^ 3)) := by
          apply mul_le_mul_of_nonneg_right _ hFC_pos
          push_cast at h1 ⊢
          linarith

/- #### Proved-sound 64-bit GMP-SWAR certificate for `(qFC j).coeff k ≥ 0` (`j ≤ 20`) -/

private def qBinomStep64 (a : ℕ) (prev : List ℕ) : List ℕ :=
  (List.range 21).map fun b =>
    match b with
    | 0 => 1
    | b' + 1 => prev.getD (b' + 1) 0 + (prev.getD b' 0 <<< (64 * (a - b')))

private def qBinomRow64 : ℕ → List ℕ
  | 0 => 1 :: List.replicate 20 0
  | a + 1 => qBinomStep64 a (qBinomRow64 a)

private def checkQFC64Go (bias64 : ℕ) : ℕ → ℕ → List ℕ → Bool
  | 0, _, _ => true
  | rem + 1, j, row3j =>
    let row3j1 := qBinomStep64 (3 * j) row3j
    let A := row3j1.getD j 0
    let ok :=
      if j == 0 then true
      else
        let B := row3j.getD (j - 1) 0
        let C := (B <<< 64) + (B <<< (64 * (j + 1))) + (B <<< (64 * (2 * j + 1)))
        (((A + bias64 - C) &&& bias64) == bias64)
    if !ok then false
    else
      let row3j2 := qBinomStep64 (3 * j + 1) row3j1
      let row3j3 := qBinomStep64 (3 * j + 2) row3j2
      checkQFC64Go bias64 rem (j + 1) row3j3

private def checkQFC64 : Bool :=
  let bias64 := repN 64 (1 <<< 63) 900
  checkQFC64Go bias64 21 0 (qBinomRow64 0)

private lemma checkQFC64_eq_true : checkQFC64 = true := by decide

private noncomputable def packPos64 (P : Polynomial ℤ) : ℕ :=
  ∑ k ∈ Finset.range 900, (P.coeff k).toNat * 2 ^ (64 * k)

private lemma packPos64_add (P Q : Polynomial ℤ)
    (hP : ∀ k, 0 ≤ P.coeff k) (hQ : ∀ k, 0 ≤ Q.coeff k) :
    packPos64 (P + Q) = packPos64 P + packPos64 Q := by
  unfold packPos64
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [Polynomial.coeff_add, Int.toNat_add (hP k) (hQ k), add_mul]

private lemma packPos64_X_pow_mul (P : Polynomial ℤ) (s : ℕ)
    (hdeg : ∀ k, 900 ≤ k + s → P.coeff k = 0) :
    packPos64 (Polynomial.X ^ s * P) = packPos64 P <<< (64 * s) := by
  unfold packPos64
  rw [shiftLeft_eq_mul_pow, Finset.sum_mul]
  have hL : ∑ k ∈ Finset.range 900, ((Polynomial.X ^ s * P).coeff k).toNat * 2 ^ (64 * k) =
      ∑ k ∈ Finset.Ico s 900, (P.coeff (k - s)).toNat * 2 ^ (64 * k) := by
    by_cases hs : s ≤ 900
    · have hsp : Finset.range 900 = Finset.range s ∪ Finset.Ico s 900 := by
        ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hdj : Disjoint (Finset.range s) (Finset.Ico s 900) := by
        rw [Finset.disjoint_left]; intro i h1 h2
        simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
      rw [hsp, Finset.sum_union hdj]
      have h0 : ∑ k ∈ Finset.range s, ((Polynomial.X ^ s * P).coeff k).toNat * 2 ^ (64 * k) = 0 := by
        apply Finset.sum_eq_zero; intro k hk
        simp only [Finset.mem_range] at hk
        simp [Polynomial.coeff_X_pow_mul', show ¬(s ≤ k) by omega]
      rw [h0, zero_add]
      apply Finset.sum_congr rfl; intro k hk
      simp only [Finset.mem_Ico] at hk
      simp [Polynomial.coeff_X_pow_mul', hk.1]
    · have hI : Finset.Ico s 900 = ∅ := by
        ext i; simp only [Finset.mem_Ico, Finset.notMem_empty, iff_false]; omega
      rw [hI, Finset.sum_empty]
      apply Finset.sum_eq_zero; intro k hk
      simp only [Finset.mem_range] at hk
      simp [Polynomial.coeff_X_pow_mul', show ¬(s ≤ k) by omega]
  rw [hL]
  have hR : ∑ k ∈ Finset.range 900, (P.coeff k).toNat * 2 ^ (64 * k) * 2 ^ (64 * s) =
      ∑ k ∈ Finset.range (900 - s), (P.coeff k).toNat * 2 ^ (64 * (k + s)) := by
    have hsp : Finset.range 900 = Finset.range (900 - s) ∪ Finset.Ico (900 - s) 900 := by
      ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdj : Disjoint (Finset.range (900 - s)) (Finset.Ico (900 - s) 900) := by
      rw [Finset.disjoint_left]; intro i h1 h2
      simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
    rw [hsp, Finset.sum_union hdj]
    have hhi : ∑ k ∈ Finset.Ico (900 - s) 900, (P.coeff k).toNat * 2 ^ (64 * k) * 2 ^ (64 * s) = 0 := by
      apply Finset.sum_eq_zero; intro k hk
      simp only [Finset.mem_Ico] at hk
      rw [hdeg k (by omega)]; simp
    rw [hhi, add_zero]
    apply Finset.sum_congr rfl; intro k _
    rw [mul_assoc, ← pow_add, ← mul_add]
  rw [hR]
  symm
  apply Finset.sum_bij (fun k _ => k + s)
  · intro k hk; simp only [Finset.mem_range] at hk; simp only [Finset.mem_Ico]; omega
  · intro k1 _ k2 _ h; omega
  · intro m hm; simp only [Finset.mem_Ico] at hm
    exact ⟨m - s, Finset.mem_range.mpr (by omega), by omega⟩
  · intro k _; simp

private lemma qBinomRow64_eq (a : ℕ) (ha : a ≤ 61) :
    ∀ b < 21, (qBinomRow64 a).getD b 0 = packPos64 (qBinom a b) := by
  induction a with
  | zero =>
    intro b hb
    cases b with
    | zero =>
      simp only [qBinomRow64, List.getD, List.getElem?_cons_zero, Option.getD_some, qBinom,
        packPos64]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro k _ hk; simp [Polynomial.coeff_one, hk]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    | succ b =>
      simp only [qBinomRow64, List.getD, List.getElem?_cons_succ, qBinom, packPos64,
        Polynomial.coeff_zero, Int.toNat_zero, zero_mul, Finset.sum_const_zero]
      have hrep : (List.replicate 20 (0 : ℕ))[b]? = some 0 := by
        rw [List.getElem?_replicate, if_pos (by omega)]
      rw [hrep]; rfl
  | succ a ih =>
    intro b hb
    cases b with
    | zero =>
      have hget : (qBinomRow64 (a + 1)).getD 0 0 = 1 := by
        simp only [qBinomRow64, qBinomStep64, List.getD, List.getElem?_map,
          List.getElem?_eq_getElem (by simp : 0 < (List.range 21).length),
          List.getElem_range, Option.map_some, Option.getD_some]
      rw [hget]
      simp only [qBinom_zero_right, packPos64]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro k _ hk; simp [Polynomial.coeff_one, hk]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    | succ b' =>
      have hget : (qBinomRow64 (a + 1)).getD (b' + 1) 0 =
          (qBinomRow64 a).getD (b' + 1) 0 + ((qBinomRow64 a).getD b' 0 <<< (64 * (a - b'))) := by
        simp only [qBinomRow64, qBinomStep64, List.getD, List.getElem?_map,
          List.getElem?_eq_getElem (by simp; omega : b' + 1 < (List.range 21).length),
          List.getElem_range, Option.map_some, Option.getD_some]
      rw [hget, ih (by omega) (b' + 1) hb, ih (by omega) b' (by omega)]
      simp only [qBinom]
      rw [packPos64_add _ _ (qBinom_coeff_nonneg _ _) (fun k => by
            simp only [Polynomial.coeff_X_pow_mul']
            split_ifs
            · exact qBinom_coeff_nonneg _ _ _
            · exact le_refl 0)]
      have hsh := packPos64_X_pow_mul (qBinom a b') (a - b') (fun k hk => by
        by_cases hab : a < b'
        · rw [qBinom_eq_zero_of_lt hab, Polynomial.coeff_zero]
        · apply qBinom_coeff_eq_zero_of_gt
          have hle : (b' + 1) * (a - b') ≤ (b' + 1) * (60 - b') := Nat.mul_le_mul_left _ (by omega)
          have hq : (b' + 1) * (60 - b') + (19 - b') * (40 - b') = 820 := by
            zify [show b' ≤ 19 by omega, show b' ≤ 40 by omega, show b' ≤ 60 by omega]; ring
          have hexp : b' * (a - b') + (a - b') = (b' + 1) * (a - b') := by ring
          omega)
      rw [hsh]

private lemma checkQFC64Go_sound (rem j : ℕ) (hj : j + rem ≤ 21)
    (h : checkQFC64Go (repN 64 (1 <<< 63) 900) rem j (qBinomRow64 (3 * j)) = true) :
    ∀ j' : ℕ, j ≤ j' → j' < j + rem → ∀ k : ℕ, 0 ≤ (qFC j').coeff k := by
  induction rem generalizing j with
  | zero => intro j' h1 h2; omega
  | succ rem ih =>
    unfold checkQFC64Go at h
    dsimp only at h
    have hrow1 : qBinomStep64 (3 * j) (qBinomRow64 (3 * j)) = qBinomRow64 (3 * j + 1) := rfl
    have hrow2 : qBinomStep64 (3 * j + 1) (qBinomRow64 (3 * j + 1)) = qBinomRow64 (3 * j + 2) := rfl
    have hrow3 : qBinomStep64 (3 * j + 2) (qBinomRow64 (3 * j + 2)) = qBinomRow64 (3 * (j + 1)) := by
      rw [show 3 * (j + 1) = (3 * j + 2) + 1 by ring]; rfl
    rw [hrow1, hrow2, hrow3] at h
    cases j with
    | zero =>
      simp only [beq_self_eq_true, ↓reduceIte, Bool.not_true, Bool.false_eq_true] at h
      intro j' hj1 hj2
      cases j' with
      | zero => intro k; simp only [qFC, Polynomial.coeff_one]; split_ifs <;> omega
      | succ j0 => exact ih 1 (by omega) h (j0 + 1) (by omega) (by omega)
    | succ j0 =>
      have hj_ne : (j0 + 1 == 0) = false := beq_false_of_ne (Nat.succ_ne_zero j0)
      simp only [hj_ne, Bool.false_eq_true, ↓reduceIte] at h
      split_ifs at h with hok_raw
      · have hok : (((qBinomRow64 (3 * (j0 + 1) + 1)).getD (j0 + 1) 0 + repN 64 (1 <<< 63) 900 -
            (((qBinomRow64 (3 * (j0 + 1))).getD j0 0 <<< 64) +
              ((qBinomRow64 (3 * (j0 + 1))).getD j0 0 <<< (64 * (j0 + 1 + 1))) +
              ((qBinomRow64 (3 * (j0 + 1))).getD j0 0 <<< (64 * (2 * (j0 + 1) + 1))))) &&&
            repN 64 (1 <<< 63) 900) = repN 64 (1 <<< 63) 900 := by
          simpa only [Nat.add_sub_cancel, Bool.not_eq_true', beq_eq_false_iff_ne, not_not] using hok_raw
        set m := j0 + 1
        have hm20 : m ≤ 20 := by omega
        have hcur : ∀ k : ℕ, 0 ≤ (qFC m).coeff k := by
          have hA : (qBinomRow64 (3 * m + 1)).getD m 0 = packPos64 (qBinom (3 * m + 1) m) :=
            qBinomRow64_eq (3 * m + 1) (by omega) m (by omega)
          have hB : (qBinomRow64 (3 * m)).getD j0 0 = packPos64 (qBinom (3 * m) j0) :=
            qBinomRow64_eq (3 * m) (by omega) j0 (by omega)
          rw [hA, hB] at hok
          set P := qBinom (3 * m + 1) m
          set Q := Polynomial.X * (1 + Polynomial.X ^ m + Polynomial.X ^ (2 * m)) * qBinom (3 * m) j0
          have hQ_eq : Q = Polynomial.X ^ 1 * qBinom (3 * m) j0 +
              Polynomial.X ^ (m + 1) * qBinom (3 * m) j0 +
              Polynomial.X ^ (2 * m + 1) * qBinom (3 * m) j0 := by
            simp only [Q]; ring
          have hQ_nn : ∀ k, 0 ≤ Q.coeff k := by
            intro k; rw [hQ_eq]
            simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow_mul']
            have h1 : 0 ≤ (if 1 ≤ k then (qBinom (3 * m) j0).coeff (k - 1) else 0) := by
              split_ifs; exact qBinom_coeff_nonneg _ _ _; exact le_refl 0
            have h2 : 0 ≤ (if m + 1 ≤ k then (qBinom (3 * m) j0).coeff (k - (m + 1)) else 0) := by
              split_ifs; exact qBinom_coeff_nonneg _ _ _; exact le_refl 0
            have h3 : 0 ≤ (if 2 * m + 1 ≤ k then (qBinom (3 * m) j0).coeff (k - (2 * m + 1)) else 0) := by
              split_ifs; exact qBinom_coeff_nonneg _ _ _; exact le_refl 0
            omega
          have hC1 : packPos64 (Polynomial.X ^ 1 * qBinom (3 * m) j0) =
              packPos64 (qBinom (3 * m) j0) <<< 64 := by
            simpa using packPos64_X_pow_mul (qBinom (3 * m) j0) 1 (fun k hk => by
              apply qBinom_coeff_eq_zero_of_gt
              have : j0 * (3 * m - j0) ≤ 19 * 41 := Nat.mul_le_mul (by omega) (by omega)
              omega)
          have hC2 : packPos64 (Polynomial.X ^ (m + 1) * qBinom (3 * m) j0) =
              packPos64 (qBinom (3 * m) j0) <<< (64 * (m + 1)) := by
            exact packPos64_X_pow_mul (qBinom (3 * m) j0) (m + 1) (fun k hk => by
              apply qBinom_coeff_eq_zero_of_gt
              have : j0 * (3 * m - j0) ≤ 19 * 41 := Nat.mul_le_mul (by omega) (by omega)
              omega)
          have hC3 : packPos64 (Polynomial.X ^ (2 * m + 1) * qBinom (3 * m) j0) =
              packPos64 (qBinom (3 * m) j0) <<< (64 * (2 * m + 1)) := by
            exact packPos64_X_pow_mul (qBinom (3 * m) j0) (2 * m + 1) (fun k hk => by
              apply qBinom_coeff_eq_zero_of_gt
              have : j0 * (3 * m - j0) ≤ 19 * 41 := Nat.mul_le_mul (by omega) (by omega)
              omega)
          have hC_eq : (packPos64 (qBinom (3 * m) j0) <<< 64) +
              (packPos64 (qBinom (3 * m) j0) <<< (64 * (m + 1))) +
              (packPos64 (qBinom (3 * m) j0) <<< (64 * (2 * m + 1))) = packPos64 Q := by
            rw [hQ_eq, packPos64_add, packPos64_add, hC1, hC2, hC3]
            · intro k; simp only [Polynomial.coeff_X_pow_mul']; split_ifs
              · exact qBinom_coeff_nonneg _ _ _
              · exact le_refl 0
            · intro k; simp only [Polynomial.coeff_X_pow_mul']; split_ifs
              · exact qBinom_coeff_nonneg _ _ _
              · exact le_refl 0
            · intro k; simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow_mul']
              have h1 : 0 ≤ (if 1 ≤ k then (qBinom (3 * m) j0).coeff (k - 1) else 0) := by
                split_ifs; exact qBinom_coeff_nonneg _ _ _; exact le_refl 0
              have h2 : 0 ≤ (if m + 1 ≤ k then (qBinom (3 * m) j0).coeff (k - (m + 1)) else 0) := by
                split_ifs; exact qBinom_coeff_nonneg _ _ _; exact le_refl 0
              omega
            · intro k; simp only [Polynomial.coeff_X_pow_mul']; split_ifs
              · exact qBinom_coeff_nonneg _ _ _
              · exact le_refl 0
          rw [hC_eq] at hok
          have hP_lt : ∀ k < 900, (P.coeff k).toNat < 2 ^ 63 := by
            intro k _
            have hle := qBinom_coeff_le_two_pow (3 * m + 1) m k
            have hpow : (2 : ℤ) ^ (3 * m + 1) ≤ 2 ^ 61 :=
              pow_le_pow_right₀ (by norm_num) (by omega)
            have : (P.coeff k) < (2 ^ 63 : ℕ) := by
              have h61 : (2 : ℤ) ^ 61 < (2 ^ 63 : ℕ) := by norm_num
              linarith
            omega
          have hQ_lt : ∀ k < 900, (Q.coeff k).toNat < 2 ^ 63 := by
            intro k _
            have hle3 : Q.coeff k ≤ 3 * (2 : ℤ) ^ (3 * m) := by
              rw [hQ_eq]
              simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow_mul']
              have h1 : (if 1 ≤ k then (qBinom (3 * m) j0).coeff (k - 1) else 0) ≤ (2 : ℤ) ^ (3 * m) := by
                split_ifs; exact qBinom_coeff_le_two_pow _ _ _; positivity
              have h2 : (if m + 1 ≤ k then (qBinom (3 * m) j0).coeff (k - (m + 1)) else 0) ≤ (2 : ℤ) ^ (3 * m) := by
                split_ifs; exact qBinom_coeff_le_two_pow _ _ _; positivity
              have h3 : (if 2 * m + 1 ≤ k then (qBinom (3 * m) j0).coeff (k - (2 * m + 1)) else 0) ≤ (2 : ℤ) ^ (3 * m) := by
                split_ifs; exact qBinom_coeff_le_two_pow _ _ _; positivity
              linarith
            have hpow : (2 : ℤ) ^ (3 * m) ≤ 2 ^ 60 := pow_le_pow_right₀ (by norm_num) (by omega)
            have : Q.coeff k < (2 ^ 63 : ℕ) := by
              have h60 : 3 * (2 : ℤ) ^ 60 < (2 ^ 63 : ℕ) := by norm_num
              linarith
            omega
          set bias := repN 64 (1 <<< 63) 900
          have hbias_eq : bias = ∑ k ∈ Finset.range 900, 2 ^ 63 * 2 ^ (64 * k) := by
            simpa only [bias, show (1 <<< 63 : ℕ) = 2 ^ 63 by rfl] using repN_eq 64 (2 ^ 63) 900 (by omega)
          set d : ℕ → ℕ := fun k => (P.coeff k).toNat + 2 ^ 63 - (Q.coeff k).toNat
          have hd_lt : ∀ k < 900, d k < 2 ^ 64 := by
            intro k hk; dsimp [d]
            have := hP_lt k hk; have := hQ_lt k hk; omega
          have hdiff_eq : packPos64 P + bias - packPos64 Q =
              ∑ k ∈ Finset.range 900, d k * 2 ^ (64 * k) := by
            apply Nat.sub_eq_of_eq_add
            unfold packPos64
            rw [hbias_eq, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl; intro k hk
            simp only [Finset.mem_range] at hk
            have := hQ_lt k hk
            dsimp [d]
            rw [← add_mul, ← add_mul, Nat.sub_add_cancel (by omega)]
          rw [hdiff_eq] at hok
          intro k
          have hFC_def : (qFC m).coeff k = P.coeff k - Q.coeff k := by
            simp only [qFC, P, Q, m, Polynomial.coeff_sub]
          rw [hFC_def]
          by_cases hk : k < 900
          · have htb_bias : bias.testBit (64 * k + 63) = true := by
              rw [hbias_eq, packed_testBit 64 900 (fun _ => 2 ^ 63) (fun _ _ => by norm_num) k 63 hk (by omega)]
              exact Nat.testBit_two_pow_self
            have htb := congrArg (fun x => x.testBit (64 * k + 63)) hok
            rw [Nat.testBit_and, htb_bias, Bool.and_true,
                packed_testBit 64 900 d hd_lt k 63 hk (by omega)] at htb
            have hd_ge : 2 ^ 63 ≤ d k := by
              by_contra hlt; push Not at hlt
              have : (d k).testBit 63 = false := Nat.testBit_lt_two_pow hlt
              rw [this] at htb; exact Bool.false_ne_true htb
            have hPnn := qBinom_coeff_nonneg (3 * m + 1) m k
            have hQnn := hQ_nn k
            have hP_to : ((P.coeff k).toNat : ℤ) = P.coeff k := Int.toNat_of_nonneg hPnn
            have hQ_to : ((Q.coeff k).toNat : ℤ) = Q.coeff k := Int.toNat_of_nonneg hQnn
            dsimp [d] at hd_ge
            have hQlt := hQ_lt k hk
            have hle_nat : (Q.coeff k).toNat ≤ (P.coeff k).toNat := by omega
            omega
          · have hP0 : P.coeff k = 0 := by
              apply qBinom_coeff_eq_zero_of_gt
              have : m * (3 * m + 1 - m) ≤ 20 * 41 := Nat.mul_le_mul (by omega) (by omega)
              omega
            have hQ0 : Q.coeff k = 0 := by
              rw [hQ_eq]
              simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow_mul']
              have h1 : (qBinom (3 * m) j0).coeff (k - 1) = 0 := by
                apply qBinom_coeff_eq_zero_of_gt
                have : j0 * (3 * m - j0) ≤ 19 * 41 := Nat.mul_le_mul (by omega) (by omega)
                omega
              have h2 : (qBinom (3 * m) j0).coeff (k - (m + 1)) = 0 := by
                apply qBinom_coeff_eq_zero_of_gt
                have : j0 * (3 * m - j0) ≤ 19 * 41 := Nat.mul_le_mul (by omega) (by omega)
                omega
              have h3 : (qBinom (3 * m) j0).coeff (k - (2 * m + 1)) = 0 := by
                apply qBinom_coeff_eq_zero_of_gt
                have : j0 * (3 * m - j0) ≤ 19 * 41 := Nat.mul_le_mul (by omega) (by omega)
                omega
              split_ifs <;> simp [h1, h2, h3]
            rw [hP0, hQ0]; omega
        intro j' hj1 hj2
        by_cases heq : j' = m
        · subst heq; exact hcur
        · exact ih (m + 1) (by omega) h j' (by omega) (by omega)

private lemma qFC_coeff_nonneg_of_le_20 {j : ℕ} (hj : j ≤ 20) (k : ℕ) : 0 ≤ (qFC j).coeff k :=
  checkQFC64Go_sound 21 0 (by omega) checkQFC64_eq_true j (by omega) (by omega) k

private lemma norm_qFC_comp_le_of_le_20 {j : ℕ} (hj : j ≤ 20) (q : ℂ) :
    ‖Polynomial.aeval q ((qFC j).comp (Polynomial.X ^ 3))‖ ≤
      Polynomial.aeval ‖q‖ ((qFC j).comp (Polynomial.X ^ 3)) := by
  rw [Polynomial.aeval_comp, Polynomial.aeval_comp, map_pow, map_pow,
      Polynomial.aeval_X, Polynomial.aeval_X, ← norm_pow]
  exact norm_aeval_poly_le_of_nonneg (qFC j) (qFC_coeff_nonneg_of_le_20 hj) (q ^ 3)

/- #### Explicit quotient `cycloQ j = (1 + X^(3j+1) + X^(6j+2)) / (1 + X + X^2)` -/

/-- Explicit polynomial quotient `(1 + X^(3j+1) + X^(6j+2)) / (1 + X + X^2)` in `ℤ[X]`. -/
private noncomputable def cycloQ (j : ℕ) : Polynomial ℤ :=
  (∑ t ∈ Finset.range (2 * j + 1), Polynomial.X ^ (3 * t)) -
    (∑ t ∈ Finset.range j, Polynomial.X ^ (3 * t + 1)) -
    (∑ t ∈ Finset.range j, Polynomial.X ^ (3 * j + 3 * t + 2))

private lemma cycloQ_zero : cycloQ 0 = 1 := by simp [cycloQ]

private lemma cycloQ_mul (j : ℕ) :
    (1 + Polynomial.X + Polynomial.X ^ 2) * cycloQ j =
      1 + Polynomial.X ^ (3 * j + 1) + Polynomial.X ^ (6 * j + 2) := by
  have hmul_sub : (1 - Polynomial.X) * ((1 + Polynomial.X + Polynomial.X ^ 2) * cycloQ j) =
      (1 - Polynomial.X) * (1 + Polynomial.X ^ (3 * j + 1) + Polynomial.X ^ (6 * j + 2)) := by
    have h13 : (1 - Polynomial.X) * (1 + Polynomial.X + Polynomial.X ^ 2) =
        (1 - (Polynomial.X : Polynomial ℤ) ^ 3) := by ring
    rw [← mul_assoc, h13]
    have hgeom : ∀ N : ℕ, (1 - (Polynomial.X : Polynomial ℤ) ^ 3) *
        (∑ t ∈ Finset.range N, Polynomial.X ^ (3 * t)) = 1 - Polynomial.X ^ (3 * N) := by
      intro N
      have := geom_sum_mul_neg ((Polynomial.X : Polynomial ℤ) ^ 3) N
      rw [mul_comm] at this
      simpa [← pow_mul] using this
    have hsum1 : ∑ t ∈ Finset.range j, (Polynomial.X : Polynomial ℤ) ^ (3 * t + 1) =
        Polynomial.X * ∑ t ∈ Finset.range j, Polynomial.X ^ (3 * t) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro t _; rw [pow_succ']
    have hsum2 : ∑ t ∈ Finset.range j, (Polynomial.X : Polynomial ℤ) ^ (3 * j + 3 * t + 2) =
        Polynomial.X ^ (3 * j + 2) * ∑ t ∈ Finset.range j, Polynomial.X ^ (3 * t) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro t _
      rw [← pow_add]; congr 1; ring
    unfold cycloQ
    rw [hsum1, hsum2, mul_sub, mul_sub, hgeom (2 * j + 1),
        show (1 - (Polynomial.X : Polynomial ℤ) ^ 3) * (Polynomial.X * ∑ t ∈ Finset.range j, Polynomial.X ^ (3 * t)) =
          Polynomial.X * ((1 - Polynomial.X ^ 3) * ∑ t ∈ Finset.range j, Polynomial.X ^ (3 * t)) by ring,
        show (1 - (Polynomial.X : Polynomial ℤ) ^ 3) * (Polynomial.X ^ (3 * j + 2) * ∑ t ∈ Finset.range j, Polynomial.X ^ (3 * t)) =
          Polynomial.X ^ (3 * j + 2) * ((1 - Polynomial.X ^ 3) * ∑ t ∈ Finset.range j, Polynomial.X ^ (3 * t)) by ring,
        hgeom j]
    have hp1 : (Polynomial.X : Polynomial ℤ) ^ (3 * (2 * j + 1)) = Polynomial.X ^ (6 * j + 3) := by
      congr 1; ring
    have hp2 : (Polynomial.X : Polynomial ℤ) * Polynomial.X ^ (3 * j) = Polynomial.X ^ (3 * j + 1) := by
      rw [← pow_succ']
    have hp3 : (Polynomial.X : Polynomial ℤ) ^ (3 * j + 2) * Polynomial.X ^ (3 * j) =
        Polynomial.X ^ (6 * j + 2) := by
      rw [← pow_add]; congr 1; ring
    have hp4 : (Polynomial.X : Polynomial ℤ) * Polynomial.X ^ (6 * j + 2) = Polynomial.X ^ (6 * j + 3) := by
      rw [← pow_succ']
    have hp5 : (Polynomial.X : Polynomial ℤ) * Polynomial.X ^ (3 * j + 1) = Polynomial.X ^ (3 * j + 2) := by
      rw [← pow_succ']
    rw [hp1]
    linear_combination -hp2 - hp3 + hp4 + hp5
  have hne : (1 - Polynomial.X : Polynomial ℤ) ≠ 0 := by
    intro h
    have := congrArg (fun p : Polynomial ℤ => p.coeff 0) h
    simp at this
  exact mul_left_cancel₀ hne hmul_sub

private lemma norm_cycloQ_le (j : ℕ) (q : ℂ) (hr1 : ‖q‖ < 1) :
    ‖Polynomial.aeval q (cycloQ j)‖ ≤ (1 - ‖q‖ ^ (6 * j + 1)) / (1 - ‖q‖) := by
  set r := ‖q‖
  have hr0 : 0 ≤ r := norm_nonneg q
  have hsum : (1 - r ^ (6 * j + 1)) / (1 - r) = ∑ k ∈ Finset.range (6 * j + 1), r ^ k := by
    have h1 : 1 - r ≠ 0 := by linarith
    rw [div_eq_iff h1]
    exact (geom_sum_mul_neg r (6 * j + 1)).symm
  rw [hsum]
  unfold cycloQ
  simp only [map_sub, map_sum, map_pow, Polynomial.aeval_X]
  have htri : ‖(∑ t ∈ Finset.range (2 * j + 1), q ^ (3 * t)) -
        (∑ t ∈ Finset.range j, q ^ (3 * t + 1)) -
        (∑ t ∈ Finset.range j, q ^ (3 * j + 3 * t + 2))‖ ≤
      (∑ t ∈ Finset.range (2 * j + 1), r ^ (3 * t)) +
        (∑ t ∈ Finset.range j, r ^ (3 * t + 1)) +
        (∑ t ∈ Finset.range j, r ^ (3 * j + 3 * t + 2)) := by
    calc _ ≤ ‖(∑ t ∈ Finset.range (2 * j + 1), q ^ (3 * t)) -
              (∑ t ∈ Finset.range j, q ^ (3 * t + 1))‖ +
            ‖∑ t ∈ Finset.range j, q ^ (3 * j + 3 * t + 2)‖ := norm_sub_le _ _
      _ ≤ (‖∑ t ∈ Finset.range (2 * j + 1), q ^ (3 * t)‖ +
            ‖∑ t ∈ Finset.range j, q ^ (3 * t + 1)‖) +
            ‖∑ t ∈ Finset.range j, q ^ (3 * j + 3 * t + 2)‖ := by
        have hns := norm_sub_le (∑ t ∈ Finset.range (2 * j + 1), q ^ (3 * t))
          (∑ t ∈ Finset.range j, q ^ (3 * t + 1))
        linarith
      _ ≤ _ := by
        have h1 : ‖∑ t ∈ Finset.range (2 * j + 1), q ^ (3 * t)‖ ≤
            ∑ t ∈ Finset.range (2 * j + 1), r ^ (3 * t) := by
          simpa [norm_pow, r] using norm_sum_le (Finset.range (2 * j + 1)) (fun t => q ^ (3 * t))
        have h2 : ‖∑ t ∈ Finset.range j, q ^ (3 * t + 1)‖ ≤
            ∑ t ∈ Finset.range j, r ^ (3 * t + 1) := by
          simpa [norm_pow, r] using norm_sum_le (Finset.range j) (fun t => q ^ (3 * t + 1))
        have h3 : ‖∑ t ∈ Finset.range j, q ^ (3 * j + 3 * t + 2)‖ ≤
            ∑ t ∈ Finset.range j, r ^ (3 * j + 3 * t + 2) := by
          simpa [norm_pow, r] using norm_sum_le (Finset.range j) (fun t => q ^ (3 * j + 3 * t + 2))
        linarith
  refine le_trans htri ?_
  set S0 := (Finset.range (2 * j + 1)).image (fun t => 3 * t)
  set S1 := (Finset.range j).image (fun t => 3 * t + 1)
  set S2 := (Finset.range j).image (fun t => 3 * j + 3 * t + 2)
  have hS0 : ∑ t ∈ Finset.range (2 * j + 1), r ^ (3 * t) = ∑ k ∈ S0, r ^ k := by
    symm; apply Finset.sum_image; intro a _ b _ h; dsimp only at h; omega
  have hS1 : ∑ t ∈ Finset.range j, r ^ (3 * t + 1) = ∑ k ∈ S1, r ^ k := by
    symm; apply Finset.sum_image; intro a _ b _ h; dsimp only at h; omega
  have hS2 : ∑ t ∈ Finset.range j, r ^ (3 * j + 3 * t + 2) = ∑ k ∈ S2, r ^ k := by
    symm; apply Finset.sum_image; intro a _ b _ h; dsimp only at h; omega
  have hd01 : Disjoint S0 S1 := by
    rw [Finset.disjoint_left]; intro x hx0 hx1
    simp only [S0, S1, Finset.mem_image] at hx0 hx1
    rcases hx0 with ⟨a, _, rfl⟩; rcases hx1 with ⟨b, _, hb⟩; omega
  have hd012 : Disjoint (S0 ∪ S1) S2 := by
    rw [Finset.disjoint_left]; intro x hx hx2
    simp only [S0, S1, S2, Finset.mem_union, Finset.mem_image] at hx hx2
    rcases hx2 with ⟨c, _, rfl⟩
    rcases hx with ⟨a, _, ha⟩ | ⟨b, _, hb⟩ <;> omega
  have hsub : S0 ∪ S1 ∪ S2 ⊆ Finset.range (6 * j + 1) := by
    intro x hx
    simp only [S0, S1, S2, Finset.mem_union, Finset.mem_image, Finset.mem_range] at hx ⊢
    rcases hx with (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩) | ⟨c, hc, rfl⟩ <;> omega
  rw [hS0, hS1, hS2, ← Finset.sum_union hd01, ← Finset.sum_union hd012]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => pow_nonneg hr0 k)

/- #### Polynomial definitions of `polyD_j, polyE_j, polyF_j` and `polyD, polyE, polyF` -/

/-- The dominant `j = 0` product `∏_{k=2}^{n-1} (1 + X^k + X^(2k))` over `ℤ`. -/
private noncomputable def polyP0 (n : ℕ) : Polynomial ℤ :=
  ∏ k ∈ Finset.Icc 2 (n - 1), (1 + Polynomial.X ^ k + Polynomial.X ^ (2 * k))

/-- The `j`-th polynomial summand `D_{n,j}(X)` in Wang's decomposition of `B_n`. -/
private noncomputable def polyD_j (n j : ℕ) : Polynomial ℤ :=
  if 3 * j + 1 < n then
    if 6 * j + 2 ≤ n then
      Polynomial.X ^ (3 * j ^ 2 + 3 * j) *
        (∏ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1), (1 + Polynomial.X ^ k + Polynomial.X ^ (2 * k))) *
        (qBinom (3 * j + 1) j).comp (Polynomial.X ^ 3) *
        (∏ k ∈ Finset.Icc (n - 3 * j) (n - j - 1), (1 - Polynomial.X ^ (3 * k)))
    else
      let M := (n - 1) / 3
      Polynomial.X ^ (3 * j ^ 2 + 3 * j) *
        (qBinom (M + j + 1) (2 * j + 1)).comp (Polynomial.X ^ 3) *
        (∏ k ∈ Finset.Icc (M + j + 2) (n - j - 1), (1 - Polynomial.X ^ (3 * k))) *
        (∏ k ∈ (Finset.Icc (n - 3 * j) (3 * j + 1)).filter (fun k => ¬3 ∣ k), (1 - Polynomial.X ^ k))
  else 0

/-- The `j`-th polynomial summand `E_{n,j}(X)` in Wang's decomposition of `B_n`. -/
private noncomputable def polyE_j (n j : ℕ) : Polynomial ℤ :=
  if 3 * j + 1 = n then
    Polynomial.X ^ (3 * j ^ 2 + 3 * j) * borweinPoly j
  else if 3 * j + 1 < n then
    if 6 * j + 2 ≤ n then
      Polynomial.X ^ (3 * j ^ 2 + 3 * j) *
        (∏ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1), (1 + Polynomial.X ^ k + Polynomial.X ^ (2 * k))) *
        (qFC j).comp (Polynomial.X ^ 3) *
        cycloQ j *
        (∏ k ∈ Finset.Icc (n - 3 * j) (n - j - 1), (1 - Polynomial.X ^ (3 * k)))
    else
      let M := (n - 1) / 3
      Polynomial.X ^ (3 * j ^ 2 + 3 * j) *
        (qBinom (M + j + 1) (2 * j + 1)).comp (Polynomial.X ^ 3) *
        (1 - Polynomial.X) *
        (∏ k ∈ Finset.Icc (M + j + 2) (n - j - 1), (1 - Polynomial.X ^ (3 * k))) *
        (∏ k ∈ (Finset.Icc (n - 3 * j) (3 * j)).filter (fun k => ¬3 ∣ k), (1 - Polynomial.X ^ k))
  else 0

/-- The `j`-th polynomial summand `F_{n,j}(X)` (reciprocal of `E_{n,j}`). -/
private noncomputable def polyF_j (n j : ℕ) : Polynomial ℤ :=
  if 3 * j + 1 = n then
    Polynomial.X ^ (3 * j ^ 2 - 2) * borweinPoly j
  else if 3 * j + 1 < n then
    Polynomial.X ^ (3 * j) * polyE_j n j
  else 0

private noncomputable def polyD (n : ℕ) : Polynomial ℤ :=
  ∑ j ∈ Finset.range ((n - 1) / 3 + 1), polyD_j n j

private noncomputable def polyE (n : ℕ) : Polynomial ℤ :=
  ∑ j ∈ Finset.range ((n - 1) / 3 + 1), polyE_j n j

private noncomputable def polyF (n : ℕ) : Polynomial ℤ :=
  ∑ j ∈ Finset.range ((n - 1) / 3 + 1), polyF_j n j

private lemma polyD_j_zero (n : ℕ) (hn : 2 ≤ n) : polyD_j n 0 = polyP0 n := by
  unfold polyD_j polyP0
  rw [if_pos (by omega), if_pos (by omega)]
  have hI : Finset.Icc n (n - 1) = ∅ := by
    ext k; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
  simp [qBinom, hI]

private lemma polyE_j_zero (n : ℕ) (hn : 2 ≤ n) : polyE_j n 0 = polyP0 n := by
  unfold polyE_j polyP0
  rw [if_neg (by omega), if_pos (by omega), if_pos (by omega)]
  have hI : Finset.Icc n (n - 1) = ∅ := by
    ext k; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
  simp [qFC, cycloQ_zero, hI]

private lemma polyF_j_zero (n : ℕ) (hn : 2 ≤ n) : polyF_j n 0 = polyP0 n := by
  unfold polyF_j
  rw [if_neg (by omega), if_pos (by omega), mul_zero, pow_zero, one_mul, polyE_j_zero n hn]

/- #### Field evaluations of `polyD_j, polyE_j, polyF_j` and algebraic consequences -/

private lemma prod_Icc_one_sub_pow {K : Type*} [Field K] (q : K)
    (hreg : ∀ k : ℕ, k ≠ 0 → 1 - q ^ k ≠ 0) (s : ℕ) (hs : 0 < s) {a b : ℕ} (hab : a ≤ b) :
    ∏ k ∈ Finset.Icc (a + 1) b, (1 - q ^ (s * k)) = qfac q s b / qfac q s a := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha
    simp [qfac]
  | succ b ih =>
    by_cases hle : a ≤ b
    · have hI : Finset.Icc (a + 1) (b + 1) = insert (b + 1) (Finset.Icc (a + 1) b) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hI, Finset.prod_insert (by simp), ih hle, qfac_succ q s b]
      have hf := qfac_ne_zero q hreg s a hs.ne'
      field_simp [hf]
    · have ha : a = b + 1 := by omega
      subst ha
      have hI : Finset.Icc (b + 1 + 1) (b + 1) = ∅ := by
        ext k; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
      have hf := qfac_ne_zero q hreg s (b + 1) hs.ne'
      simp only [hI, Finset.prod_empty, div_self hf]

private lemma prod_Icc_cyclo3 {K : Type*} [Field K] (q : K)
    (hreg : ∀ k : ℕ, k ≠ 0 → 1 - q ^ k ≠ 0) {a b : ℕ} (hab : a ≤ b) :
    ∏ k ∈ Finset.Icc (a + 1) b, (1 + q ^ k + q ^ (2 * k)) =
      (qfac q 3 b * qfac q 1 a) / (qfac q 3 a * qfac q 1 b) := by
  have h1 : ∀ k ∈ Finset.Icc (a + 1) b,
      1 + q ^ k + q ^ (2 * k) = (1 - q ^ (3 * k)) / (1 - q ^ k) := by
    intro k hk
    simp only [Finset.mem_Icc] at hk
    have hne := hreg k (by omega)
    rw [eq_div_iff hne]
    have hp2 : q ^ (2 * k) = (q ^ k) ^ 2 := by rw [show 2 * k = k * 2 by ring, pow_mul]
    have hp3 : q ^ (3 * k) = (q ^ k) ^ 3 := by rw [show 3 * k = k * 3 by ring, pow_mul]
    rw [hp2, hp3]; ring
  rw [Finset.prod_congr rfl h1, Finset.prod_div_distrib,
      prod_Icc_one_sub_pow q hreg 3 (by omega) hab,
      show ∏ k ∈ Finset.Icc (a + 1) b, (1 - q ^ k) =
        ∏ k ∈ Finset.Icc (a + 1) b, (1 - q ^ (1 * k)) by
          apply Finset.prod_congr rfl; intro k _; simp,
      prod_Icc_one_sub_pow q hreg 1 (by omega) hab]
  have hf1 := qfac_ne_zero q hreg 3 a (by omega)
  have hf2 := qfac_ne_zero q hreg 1 a (by omega)
  have hf3 := qfac_ne_zero q hreg 1 b (by omega)
  field_simp [hf1, hf2, hf3]

private lemma prod_Icc_non3 {K : Type*} [Field K] (q : K)
    (hreg : ∀ k : ℕ, k ≠ 0 → 1 - q ^ k ≠ 0) {a b : ℕ} (hab : a ≤ b) :
    ∏ k ∈ (Finset.Icc (a + 1) b).filter (fun k => ¬3 ∣ k), (1 - q ^ k) =
      (qfac q 1 b * qfac q 3 (a / 3)) / (qfac q 1 a * qfac q 3 (b / 3)) := by
  have hmul : (∏ k ∈ (Finset.Icc (a + 1) b).filter (fun k => ¬3 ∣ k), (1 - q ^ k)) *
      (∏ k ∈ (Finset.Icc (a + 1) b).filter (fun k => 3 ∣ k), (1 - q ^ k)) =
      ∏ k ∈ Finset.Icc (a + 1) b, (1 - q ^ k) := by
    rw [mul_comm]
    exact Finset.prod_filter_mul_prod_filter_not (Finset.Icc (a + 1) b) (fun k => 3 ∣ k) _
  have hdiv3 : ∏ k ∈ (Finset.Icc (a + 1) b).filter (fun k => 3 ∣ k), (1 - q ^ k) =
      ∏ m ∈ Finset.Icc (a / 3 + 1) (b / 3), (1 - q ^ (3 * m)) := by
    symm
    apply Finset.prod_bij (fun m _ => 3 * m)
    · intro m hm; simp only [Finset.mem_Icc, Finset.mem_filter] at hm ⊢
      exact ⟨⟨by omega, by omega⟩, ⟨m, rfl⟩⟩
    · intro m1 _ m2 _ h; omega
    · intro k hk; simp only [Finset.mem_filter, Finset.mem_Icc] at hk
      rcases hk.2 with ⟨m, rfl⟩
      exact ⟨m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩
    · intro m _; rfl
  rw [hdiv3, prod_Icc_one_sub_pow q hreg 3 (by omega) (Nat.div_le_div_right hab)] at hmul
  have hall : ∏ k ∈ Finset.Icc (a + 1) b, (1 - q ^ k) = qfac q 1 b / qfac q 1 a := by
    simpa using prod_Icc_one_sub_pow q hreg 1 (by omega) hab
  rw [hall] at hmul
  have hf1 := qfac_ne_zero q hreg 1 a (by omega)
  have hf2 := qfac_ne_zero q hreg 3 (a / 3) (by omega)
  have hf3 := qfac_ne_zero q hreg 3 (b / 3) (by omega)
  have hne : qfac q 3 (b / 3) / qfac q 3 (a / 3) ≠ 0 := div_ne_zero hf3 hf2
  rw [eq_div_iff (mul_ne_zero hf1 hf3)]
  have hmul' := congrArg (fun x => x * (qfac q 1 a * qfac q 3 (a / 3))) hmul
  field_simp [hf1, hf2] at hmul'
  linear_combination hmul'

private lemma borweinPoly_aeval {K : Type*} [Field K] (q : K)
    (hreg : ∀ k : ℕ, k ≠ 0 → 1 - q ^ k ≠ 0) (j : ℕ) :
    Polynomial.aeval q (borweinPoly j) = qfac q 1 (3 * j) / qfac q 3 j := by
  induction j with
  | zero => simp [borweinPoly, qfac]
  | succ j ih =>
    rw [borweinPoly_succ, map_mul, ih]
    simp only [map_mul, map_sub, map_one, map_pow, Polynomial.aeval_X]
    have h3 : qfac q 1 (3 * (j + 1)) =
        qfac q 1 (3 * j) * (1 - q ^ (3 * j + 1)) * (1 - q ^ (3 * j + 2)) * (1 - q ^ (3 * j + 3)) := by
      rw [show 3 * (j + 1) = 3 * j + 2 + 1 by ring, qfac_succ q 1 (3 * j + 2),
          qfac_succ q 1 (3 * j + 1), qfac_succ q 1 (3 * j)]
      simp only [one_mul]
    rw [h3, qfac_succ q 3 j, show 3 * (j + 1) = 3 * j + 3 by ring]
    have hf1 := qfac_ne_zero q hreg 3 j (by omega)
    have hf2 := hreg (3 * j + 3) (by omega)
    field_simp [hf1, hf2]

/-- Field formula `termD` matching `polyD_j`. -/
private def termD {K : Type*} [Field K] (q : K) (n j : ℕ) : K :=
  if 3 * j + 1 < n then
    q ^ (3 * j ^ 2 + 3 * j) * qfac q 3 (n - j - 1) * qfac q 1 (3 * j + 1) /
      (qfac q 1 (n - 3 * j - 1) * qfac q 3 (2 * j + 1) * qfac q 3 j)
  else 0

/-- Field formula `termE` matching `polyE_j`. -/
private def termE {K : Type*} [Field K] (q : K) (n j : ℕ) : K :=
  if 3 * j + 1 = n then
    q ^ (3 * j ^ 2 + 3 * j) * qfac q 1 (3 * j) / qfac q 3 j
  else if 3 * j + 1 < n then
    q ^ (3 * j ^ 2 + 3 * j) * (1 - q) * qfac q 3 (n - j - 1) * qfac q 1 (3 * j) /
      (qfac q 1 (n - 3 * j - 1) * qfac q 3 (2 * j + 1) * qfac q 3 j)
  else 0

/-- Field formula `termF` matching `polyF_j`. -/
private def termF {K : Type*} [Field K] (q : K) (n j : ℕ) : K :=
  if 3 * j + 1 = n then
    q ^ (3 * j ^ 2 - 2) * qfac q 1 (3 * j) / qfac q 3 j
  else if 3 * j + 1 < n then
    q ^ (3 * j) * termE q n j
  else 0

private lemma polyD_j_aeval {K : Type*} [Field K] (q : K)
    (hreg : ∀ k : ℕ, k ≠ 0 → 1 - q ^ k ≠ 0) (n j : ℕ) :
    Polynomial.aeval q (polyD_j n j) = termD q n j := by
  unfold polyD_j termD
  split_ifs with hlt hle
  · simp only [map_mul, map_pow, map_prod, map_add, map_sub, map_one, Polynomial.aeval_X]
    rw [show Finset.Icc (3 * j + 2) (n - 3 * j - 1) = Finset.Icc ((3 * j + 1) + 1) (n - 3 * j - 1) by
          congr 1,
        show Finset.Icc (n - 3 * j) (n - j - 1) = Finset.Icc ((n - 3 * j - 1) + 1) (n - j - 1) by
          congr 1; omega]
    rw [prod_Icc_cyclo3 q hreg (by omega : 3 * j + 1 ≤ n - 3 * j - 1),
        qBinom_comp_X_pow_aeval q hreg (by omega : j ≤ 3 * j + 1),
        prod_Icc_one_sub_pow q hreg 3 (by omega) (by omega : n - 3 * j - 1 ≤ n - j - 1)]
    rw [show 3 * j + 1 - j = 2 * j + 1 by omega]
    have hf1 := qfac_ne_zero q hreg 3 (3 * j + 1) (by omega)
    have hf2 := qfac_ne_zero q hreg 3 (n - 3 * j - 1) (by omega)
    have hf3 := qfac_ne_zero q hreg 1 (n - 3 * j - 1) (by omega)
    have hf4 := qfac_ne_zero q hreg 3 (2 * j + 1) (by omega)
    have hf5 := qfac_ne_zero q hreg 3 j (by omega)
    field_simp [hf1, hf2, hf3, hf4, hf5]
  · set M := (n - 1) / 3
    simp only [map_mul, map_pow, map_prod, map_sub, map_one, Polynomial.aeval_X]
    have hM1 : 2 * j + 1 ≤ M + j + 1 := by omega
    have hM2 : M + j + 1 ≤ n - j - 1 := by omega
    have hM3 : n - 3 * j - 1 ≤ 3 * j + 1 := by omega
    have hsub : M + j + 1 - (2 * j + 1) = M - j := by omega
    have hdiv1 : (n - 3 * j - 1) / 3 = M - j := by omega
    have hdiv2 : (3 * j + 1) / 3 = j := by omega
    rw [show Finset.Icc (M + j + 2) (n - j - 1) = Finset.Icc ((M + j + 1) + 1) (n - j - 1) by
          congr 1,
        show Finset.Icc (n - 3 * j) (3 * j + 1) = Finset.Icc ((n - 3 * j - 1) + 1) (3 * j + 1) by
          congr 1; omega]
    rw [qBinom_comp_X_pow_aeval q hreg hM1,
        prod_Icc_one_sub_pow q hreg 3 (by omega) hM2,
        prod_Icc_non3 q hreg hM3, hsub, hdiv1, hdiv2]
    have hf1 := qfac_ne_zero q hreg 3 (M + j + 1) (by omega)
    have hf2 := qfac_ne_zero q hreg 3 (M - j) (by omega)
    have hf3 := qfac_ne_zero q hreg 1 (n - 3 * j - 1) (by omega)
    have hf4 := qfac_ne_zero q hreg 3 (2 * j + 1) (by omega)
    have hf5 := qfac_ne_zero q hreg 3 j (by omega)
    field_simp [hf1, hf2, hf3, hf4, hf5]
  · simp

private lemma polyE_j_aeval {K : Type*} [Field K] (q : K)
    (hreg : ∀ k : ℕ, k ≠ 0 → 1 - q ^ k ≠ 0) (n j : ℕ) :
    Polynomial.aeval q (polyE_j n j) = termE q n j := by
  unfold polyE_j termE
  split_ifs with heq hlt hle
  · simp only [map_mul, map_pow, Polynomial.aeval_X, borweinPoly_aeval q hreg j]
    ring
  · simp only [map_mul, map_pow, map_prod, map_add, map_sub, map_one, Polynomial.aeval_X]
    rw [show Finset.Icc (3 * j + 2) (n - 3 * j - 1) = Finset.Icc ((3 * j + 1) + 1) (n - 3 * j - 1) by
          congr 1,
        show Finset.Icc (n - 3 * j) (n - j - 1) = Finset.Icc ((n - 3 * j - 1) + 1) (n - j - 1) by
          congr 1; omega]
    rw [prod_Icc_cyclo3 q hreg (by omega : 3 * j + 1 ≤ n - 3 * j - 1),
        qFC_comp_X_pow_aeval q hreg j,
        prod_Icc_one_sub_pow q hreg 3 (by omega) (by omega : n - 3 * j - 1 ≤ n - j - 1)]
    have hcyc : Polynomial.aeval q (cycloQ j) =
        (1 + q ^ (3 * j + 1) + q ^ (6 * j + 2)) / (1 + q + q ^ 2) := by
      have h1 := congrArg (Polynomial.aeval q) (cycloQ_mul j)
      simp only [map_mul, map_add, map_one, map_pow, Polynomial.aeval_X] at h1
      have hne : 1 + q + q ^ 2 ≠ 0 := by
        intro h0
        have : 1 - q ^ 3 = (1 - q) * (1 + q + q ^ 2) := by ring
        rw [h0, mul_zero] at this
        exact hreg 3 (by omega) this
      rw [eq_div_iff hne, mul_comm]; exact h1
    rw [hcyc]
    have hq3j1 := qfac_succ q 1 (3 * j)
    rw [hq3j1]
    simp only [one_mul]
    have h13 : 1 - q ^ 3 = (1 - q) * (1 + q + q ^ 2) := by ring
    have h93 : 1 - q ^ (9 * j + 3) = (1 - q ^ (3 * j + 1)) * (1 + q ^ (3 * j + 1) + q ^ (6 * j + 2)) := by
      have hp1 : q ^ (6 * j + 2) = (q ^ (3 * j + 1)) ^ 2 := by
        rw [← pow_mul]; congr 1; ring
      have hp2 : q ^ (9 * j + 3) = (q ^ (3 * j + 1)) ^ 3 := by
        rw [← pow_mul]; congr 1; ring
      rw [hp1, hp2]; ring
    have hne_c : 1 + q + q ^ 2 ≠ 0 := by
      intro h0; rw [h0, mul_zero] at h13; exact hreg 3 (by omega) h13
    have hf1 := qfac_ne_zero q hreg 3 (3 * j + 1) (by omega)
    have hf2 := qfac_ne_zero q hreg 3 (n - 3 * j - 1) (by omega)
    have hf3 := qfac_ne_zero q hreg 1 (n - 3 * j - 1) (by omega)
    have hf4 := qfac_ne_zero q hreg 3 (2 * j + 1) (by omega)
    have hf5 := qfac_ne_zero q hreg 3 j (by omega)
    have hf6 := hreg (9 * j + 3) (by omega)
    field_simp [hne_c, hf1, hf2, hf3, hf4, hf5, hf6]
    rw [h13, h93]
    ring
  · set M := (n - 1) / 3
    simp only [map_mul, map_pow, map_prod, map_sub, map_one, Polynomial.aeval_X]
    have hM1 : 2 * j + 1 ≤ M + j + 1 := by omega
    have hM2 : M + j + 1 ≤ n - j - 1 := by omega
    have hM3 : n - 3 * j - 1 ≤ 3 * j := by omega
    have hsub : M + j + 1 - (2 * j + 1) = M - j := by omega
    have hdiv1 : (n - 3 * j - 1) / 3 = M - j := by omega
    have hdiv2 : (3 * j) / 3 = j := by omega
    rw [show Finset.Icc (M + j + 2) (n - j - 1) = Finset.Icc ((M + j + 1) + 1) (n - j - 1) by
          congr 1,
        show Finset.Icc (n - 3 * j) (3 * j) = Finset.Icc ((n - 3 * j - 1) + 1) (3 * j) by
          congr 1; omega]
    rw [qBinom_comp_X_pow_aeval q hreg hM1,
        prod_Icc_one_sub_pow q hreg 3 (by omega) hM2,
        prod_Icc_non3 q hreg hM3, hsub, hdiv1, hdiv2]
    have hf1 := qfac_ne_zero q hreg 3 (M + j + 1) (by omega)
    have hf2 := qfac_ne_zero q hreg 3 (M - j) (by omega)
    have hf3 := qfac_ne_zero q hreg 1 (n - 3 * j - 1) (by omega)
    have hf4 := qfac_ne_zero q hreg 3 (2 * j + 1) (by omega)
    have hf5 := qfac_ne_zero q hreg 3 j (by omega)
    field_simp [hf1, hf2, hf3, hf4, hf5]
  · simp

private lemma polyF_j_aeval {K : Type*} [Field K] (q : K)
    (hreg : ∀ k : ℕ, k ≠ 0 → 1 - q ^ k ≠ 0) (n j : ℕ) :
    Polynomial.aeval q (polyF_j n j) = termF q n j := by
  unfold polyF_j termF
  split_ifs with heq hlt
  · simp only [map_mul, map_pow, Polynomial.aeval_X, borweinPoly_aeval q hreg j]
    ring
  · simp only [map_mul, map_pow, Polynomial.aeval_X, polyE_j_aeval q hreg n j]
  · simp

private lemma termB_eq_termD_add_termE {K : Type*} [Field K] (q : K)
    (hreg : ∀ k : ℕ, k ≠ 0 → 1 - q ^ k ≠ 0) (n j : ℕ) :
    termB q n j = q * (1 + q ^ n) * termD q n j + termE q n j := by
  by_cases heq : 3 * j + 1 = n
  · unfold termB termD termE
    rw [if_pos heq, if_neg (by omega), if_pos heq]; ring
  · by_cases hlt : 3 * j + 1 < n
    · unfold termB termD termE
      rw [if_neg heq, if_pos hlt, if_pos hlt, if_neg heq, if_pos hlt]
      rw [qfac_succ q 1 (3 * j)]
      simp only [one_mul]
      have hf1 := qfac_ne_zero q hreg 1 (n - 3 * j - 1) (by omega)
      have hf2 := qfac_ne_zero q hreg 3 (2 * j + 1) (by omega)
      have hf3 := qfac_ne_zero q hreg 3 j (by omega)
      have hp1 : q * q ^ (3 * j + 1) = q ^ (3 * j + 2) := by rw [← pow_succ']
      have hp2 : q * q ^ n = q ^ (n + 1) := by rw [← pow_succ']
      have hp3 : q * q ^ n * q ^ (3 * j + 1) = q ^ (n + 3 * j + 2) := by
        rw [mul_assoc, ← pow_add, ← pow_succ']
        rw [show n + (3 * j + 1) + 1 = n + 3 * j + 2 by omega]
      field_simp [hf1, hf2, hf3]
      linear_combination q ^ (3 * j ^ 2 + 3 * j) * qfac q 3 (n - j - 1) * qfac q 1 (3 * j) *
        (-hp1 + hp2 - hp3)
    · unfold termB termD termE
      rw [if_neg heq, if_neg hlt, if_neg hlt, if_neg heq, if_neg hlt]; ring

/-- Polynomial equality in `ℤ[X]` from agreement of evaluations on `(0, 1) ⊂ ℝ`. -/
private lemma poly_eq_of_aeval_Ioo (P Q : Polynomial ℤ)
    (h : ∀ r : ℝ, 0 < r → r < 1 → Polynomial.aeval r P = Polynomial.aeval r Q) : P = Q := by
  have hmap : P.map (Int.castRingHom ℝ) = Q.map (Int.castRingHom ℝ) := by
    apply Polynomial.eq_of_infinite_eval_eq
    have hinf : (Set.Ioo (0 : ℝ) 1).Infinite := Set.Ioo_infinite (by norm_num)
    refine hinf.mono ?_
    intro r hr
    simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using h r hr.1 hr.2
  ext k
  have hk := congrArg (fun p : Polynomial ℝ => p.coeff k) hmap
  simp only [Polynomial.coeff_map, eq_intCast] at hk
  exact_mod_cast hk

private lemma polyB_eq_D_add_E (n : ℕ) :
    polyB n = Polynomial.X * (1 + Polynomial.X ^ n) * polyD n + polyE n := by
  apply poly_eq_of_aeval_Ioo
  intro r hr0 hr1
  have hreg : ∀ k : ℕ, k ≠ 0 → 1 - r ^ k ≠ 0 := by
    intro k hk; have := pow_lt_one₀ hr0.le hr1 hk; linarith
  have hB := (andrews_thm41 r hreg n).2.1
  rw [hB]
  simp only [polyD, polyE, map_add, map_mul, map_one, map_pow, map_sum, Polynomial.aeval_X]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  have htrim : ∑ j ∈ Finset.range (n + 1), termB r n j =
      ∑ j ∈ Finset.range ((n - 1) / 3 + 1), termB r n j := by
    symm
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro j _ hj
    simp only [Finset.mem_range] at hj
    exact termB_eq_zero r (by omega)
  rw [htrim]
  apply Finset.sum_congr rfl
  intro j _
  rw [polyD_j_aeval r hreg n j, polyE_j_aeval r hreg n j, termB_eq_termD_add_termE r hreg n j]

/- #### Automatic degree bound & reciprocity from `r^d * P(r⁻¹) = Q(r)` on `(0, 1)` -/

private lemma poly_eval_inv_mul_pow (P : Polynomial ℤ) (N : ℕ) (hN : P.natDegree ≤ N)
    {r : ℝ} (hr : r ≠ 0) :
    r ^ N * Polynomial.aeval r⁻¹ P =
      Polynomial.aeval r (∑ i ∈ Finset.range (N + 1), Polynomial.monomial i (P.coeff (N - i))) := by
  rw [Polynomial.aeval_eq_sum_range' (n := N + 1) (by omega), Finset.mul_sum]
  simp only [map_sum, Polynomial.aeval_monomial, eq_intCast, zsmul_eq_mul]
  symm
  apply Finset.sum_bij (fun i _ => N - i)
  · intro i hi; simp only [Finset.mem_range] at hi ⊢; omega
  · intro i1 hi1 i2 hi2 h; simp only [Finset.mem_range] at hi1 hi2; omega
  · intro j hj; simp only [Finset.mem_range] at hj
    exact ⟨N - j, Finset.mem_range.mpr (by omega), by omega⟩
  · intro i hi; simp only [Finset.mem_range] at hi
    rw [inv_pow, mul_left_comm, mul_comm (r ^ N)]
    have : (r ^ (N - i))⁻¹ * r ^ N = r ^ i := by
      rw [inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ hr), ← pow_add]
      congr 1; omega
    rw [this, mul_comm]

/-- If `r^d * P(r⁻¹) = Q(r)` for all `r ∈ (0, 1)`, then `P.natDegree ≤ d` and `P.coeff (d - m) = Q.coeff m`. -/
private lemma natDegree_le_and_reciprocal_of_eval_inv (P Q : Polynomial ℤ) (d : ℕ)
    (h : ∀ r : ℝ, 0 < r → r < 1 → r ^ d * Polynomial.aeval r⁻¹ P = Polynomial.aeval r Q) :
    (∀ k > d, P.coeff k = 0) ∧ (∀ m ≤ d, P.coeff (d - m) = Q.coeff m) := by
  set N := max d P.natDegree
  have hrev_eq : (∑ i ∈ Finset.range (N + 1), Polynomial.monomial i (P.coeff (N - i))) =
      Polynomial.X ^ (N - d) * Q := by
    apply poly_eq_of_aeval_Ioo
    intro r hr0 hr1
    rw [← poly_eval_inv_mul_pow P N (le_max_right _ _) hr0.ne']
    simp only [map_mul, map_pow, Polynomial.aeval_X]
    rw [← h r hr0 hr1, ← mul_assoc, ← pow_add, show N - d + d = N by omega]
  have hN_le : P.natDegree ≤ d := by
    by_contra hgt; push Not at hgt
    have hP0 : P ≠ 0 := by intro h0; subst h0; simp at hgt
    have hNd : N = P.natDegree := max_eq_right hgt.le
    have hc0 := congrArg (fun p : Polynomial ℤ => p.coeff 0) hrev_eq
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Polynomial.coeff_X_pow_mul'] at hc0
    rw [Finset.sum_eq_single 0] at hc0
    · simp only [↓reduceIte, Nat.sub_zero, hNd] at hc0
      rw [if_neg (by omega)] at hc0
      exact Polynomial.leadingCoeff_ne_zero.mpr hP0 hc0
    · intro i _ hi; rw [if_neg hi]
    · intro h0'; exact absurd (Finset.mem_range.mpr (by omega)) h0'
  have hN_eq : N = d := max_eq_left hN_le
  rw [hN_eq, Nat.sub_self, pow_zero, one_mul] at hrev_eq
  refine ⟨fun k hk => Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), fun m hm => ?_⟩
  have hcm := congrArg (fun p : Polynomial ℤ => p.coeff m) hrev_eq
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial] at hcm
  rw [Finset.sum_eq_single m] at hcm
  · simpa using hcm
  · intro i _ hi; rw [if_neg hi]
  · intro h0'; exact absurd (Finset.mem_range.mpr (by omega)) h0'

private lemma two_mul_tri (m : ℕ) : 2 * (m * (m + 1) / 2) = m * (m + 1) :=
  Nat.mul_div_cancel' (Nat.even_mul_succ_self m).two_dvd

private lemma qfac_inv {K : Type*} [Field K] {q : K} (hq : q ≠ 0) (s m : ℕ) :
    qfac q⁻¹ s m = (-1 : K) ^ m * (q ^ (s * (m * (m + 1) / 2)))⁻¹ * qfac q s m := by
  induction m with
  | zero => simp [qfac]
  | succ m ih =>
    rw [qfac_succ q⁻¹ s m, qfac_succ q s m, ih]
    have htri : (m + 1) * (m + 1 + 1) / 2 = m * (m + 1) / 2 + (m + 1) := by
      have h1 := two_mul_tri (m + 1)
      have h2 := two_mul_tri m
      have h3 : (m + 1) * (m + 1 + 1) = m * (m + 1) + 2 * (m + 1) := by ring
      omega
    have hqp : q ^ (s * ((m + 1) * (m + 1 + 1) / 2)) =
        q ^ (s * (m * (m + 1) / 2)) * q ^ (s * (m + 1)) := by
      rw [htri, mul_add, pow_add]
    rw [hqp, mul_inv, pow_succ, inv_pow]
    have hne : q ^ (s * (m + 1)) ≠ 0 := pow_ne_zero _ hq
    field_simp [hne]
    ring

private lemma termD_inv {K : Type*} [Field K] {q : K} (hq : q ≠ 0)
    (hreg : ∀ k : ℕ, k ≠ 0 → 1 - q ^ k ≠ 0) {n : ℕ} (hn : 2 ≤ n) (j : ℕ) :
    q ^ (n ^ 2 - n - 2) * termD q⁻¹ n j = termD q n j := by
  unfold termD
  split_ifs with hlt
  · rw [qfac_inv hq 3 (n - j - 1), qfac_inv hq 1 (3 * j + 1),
        qfac_inv hq 1 (n - 3 * j - 1), qfac_inv hq 3 (2 * j + 1), qfac_inv hq 3 j]
    have hsign_num : (-1 : K) ^ (n - j - 1) * (-1 : K) ^ (3 * j + 1) =
        (-1 : K) ^ (n - 3 * j - 1) * (-1 : K) ^ (2 * j + 1) * (-1 : K) ^ j := by
      rw [← pow_add, ← pow_add, ← pow_add]
      have heq : (n - j - 1) + (3 * j + 1) = ((n - 3 * j - 1) + (2 * j + 1) + j) + 2 * j := by omega
      rw [heq, pow_add, pow_mul]; norm_num
    have hexp : (n ^ 2 - n - 2) + 1 * ((n - 3 * j - 1) * (n - 3 * j - 1 + 1) / 2) +
          3 * ((2 * j + 1) * (2 * j + 1 + 1) / 2) + 3 * (j * (j + 1) / 2) =
        (3 * j ^ 2 + 3 * j) + (3 * j ^ 2 + 3 * j) +
          3 * ((n - j - 1) * (n - j - 1 + 1) / 2) + 1 * ((3 * j + 1) * (3 * j + 1 + 1) / 2) := by
      have h2 := congrArg (fun x => x) (two_mul_tri (n - 3 * j - 1))
      have h3 := two_mul_tri (2 * j + 1)
      have h4 := two_mul_tri j
      have h5 := two_mul_tri (n - j - 1)
      have h6 := two_mul_tri (3 * j + 1)
      have hnn : n + 2 ≤ n ^ 2 := by nlinarith
      suffices h2eq : 2 * ((n ^ 2 - n - 2) + 1 * ((n - 3 * j - 1) * (n - 3 * j - 1 + 1) / 2) +
            3 * ((2 * j + 1) * (2 * j + 1 + 1) / 2) + 3 * (j * (j + 1) / 2)) =
          2 * ((3 * j ^ 2 + 3 * j) + (3 * j ^ 2 + 3 * j) +
            3 * ((n - j - 1) * (n - j - 1 + 1) / 2) + 1 * ((3 * j + 1) * (3 * j + 1 + 1) / 2)) by
        omega
      have hstep : 2 * ((n ^ 2 - n - 2) + 1 * ((n - 3 * j - 1) * (n - 3 * j - 1 + 1) / 2) +
            3 * ((2 * j + 1) * (2 * j + 1 + 1) / 2) + 3 * (j * (j + 1) / 2)) =
          2 * (n ^ 2 - n - 2) + (n - 3 * j - 1) * (n - 3 * j - 1 + 1) +
            3 * ((2 * j + 1) * (2 * j + 1 + 1)) + 3 * (j * (j + 1)) := by omega
      have hstepR : 2 * ((3 * j ^ 2 + 3 * j) + (3 * j ^ 2 + 3 * j) +
            3 * ((n - j - 1) * (n - j - 1 + 1) / 2) + 1 * ((3 * j + 1) * (3 * j + 1 + 1) / 2)) =
          4 * (3 * j ^ 2 + 3 * j) + 3 * ((n - j - 1) * (n - j - 1 + 1)) +
            (3 * j + 1) * (3 * j + 1 + 1) := by omega
      rw [hstep, hstepR]
      zify [show 3 * j ≤ n by omega, show 1 ≤ n - 3 * j by omega,
            show j ≤ n by omega, show 1 ≤ n - j by omega,
            show n ≤ n ^ 2 by nlinarith, show 2 ≤ n ^ 2 - n by omega]
      ring
    have hpow : q ^ (n ^ 2 - n - 2) * q ^ (1 * ((n - 3 * j - 1) * (n - 3 * j - 1 + 1) / 2)) *
          q ^ (3 * ((2 * j + 1) * (2 * j + 1 + 1) / 2)) * q ^ (3 * (j * (j + 1) / 2)) =
        q ^ (3 * j ^ 2 + 3 * j) * q ^ (3 * j ^ 2 + 3 * j) *
          q ^ (3 * ((n - j - 1) * (n - j - 1 + 1) / 2)) * q ^ (1 * ((3 * j + 1) * (3 * j + 1 + 1) / 2)) := by
      simp only [← pow_add, hexp]
    have hf1 := qfac_ne_zero q hreg 1 (n - 3 * j - 1) (by omega)
    have hf2 := qfac_ne_zero q hreg 3 (2 * j + 1) (by omega)
    have hf3 := qfac_ne_zero q hreg 3 j (by omega)
    have hqpow : ∀ k : ℕ, q ^ k ≠ 0 := fun k => pow_ne_zero k hq
    have hm1 : (-1 : K) ^ (n - 3 * j - 1) ≠ 0 := by simp
    have hm2 : (-1 : K) ^ (2 * j + 1) ≠ 0 := by simp
    have hm3 : (-1 : K) ^ j ≠ 0 := by simp
    rw [inv_pow]
    field_simp [hf1, hf2, hf3, hm1, hm2, hm3, hqpow]
    calc _ = (q ^ (n ^ 2 - n - 2) * q ^ (1 * ((n - 3 * j - 1) * (n - 3 * j - 1 + 1) / 2)) *
              q ^ (3 * ((2 * j + 1) * (2 * j + 1 + 1) / 2)) * q ^ (3 * (j * (j + 1) / 2))) *
              ((-1 : K) ^ (n - j - 1) * (-1 : K) ^ (3 * j + 1)) *
              (qfac q 3 (n - j - 1) * qfac q 1 (3 * j + 1)) := by ring
      _ = _ := by rw [hpow, hsign_num]; ring
  · ring

private lemma termE_inv {K : Type*} [Field K] {q : K} (hq : q ≠ 0)
    (hreg : ∀ k : ℕ, k ≠ 0 → 1 - q ^ k ≠ 0) {n : ℕ} (hn : 2 ≤ n) (j : ℕ) :
    q ^ (n ^ 2 - n - 2) * termE q⁻¹ n j = termF q n j := by
  unfold termE termF
  split_ifs with heq hlt
  · have hj1 : 1 ≤ j := by omega
    rw [qfac_inv hq 1 (3 * j), qfac_inv hq 3 j]
    have hsign : (-1 : K) ^ (3 * j) = (-1 : K) ^ j := by
      have : 3 * j = j + 2 * j := by ring
      rw [this, pow_add, pow_mul]; norm_num
    have hexp : (n ^ 2 - n - 2) + 3 * (j * (j + 1) / 2) =
        (3 * j ^ 2 + 3 * j) + (3 * j ^ 2 - 2) + 1 * (3 * j * (3 * j + 1) / 2) := by
      have hn' : n = 3 * j + 1 := heq.symm
      subst hn'
      have h1 := two_mul_tri j
      have h2 := two_mul_tri (3 * j)
      suffices h2eq : 2 * (((3 * j + 1) ^ 2 - (3 * j + 1) - 2) + 3 * (j * (j + 1) / 2)) =
          2 * ((3 * j ^ 2 + 3 * j) + (3 * j ^ 2 - 2) + 1 * (3 * j * (3 * j + 1) / 2)) by omega
      have hL : 2 * (((3 * j + 1) ^ 2 - (3 * j + 1) - 2) + 3 * (j * (j + 1) / 2)) =
          2 * ((3 * j + 1) ^ 2 - (3 * j + 1) - 2) + 3 * (j * (j + 1)) := by omega
      have hR : 2 * ((3 * j ^ 2 + 3 * j) + (3 * j ^ 2 - 2) + 1 * (3 * j * (3 * j + 1) / 2)) =
          2 * (3 * j ^ 2 + 3 * j) + 2 * (3 * j ^ 2 - 2) + 3 * j * (3 * j + 1) := by omega
      rw [hL, hR]
      have ha : 3 * j + 1 ≤ (3 * j + 1) ^ 2 := by nlinarith
      have hb : 2 ≤ (3 * j + 1) ^ 2 - (3 * j + 1) := by
        have : (3 * j + 1) + 2 ≤ (3 * j + 1) ^ 2 := by nlinarith
        omega
      have hc : 2 ≤ 3 * j ^ 2 := by nlinarith
      zify [ha, hb, hc]
      ring
    have hpow : q ^ (n ^ 2 - n - 2) * q ^ (3 * (j * (j + 1) / 2)) =
        q ^ (3 * j ^ 2 + 3 * j) * q ^ (3 * j ^ 2 - 2) * q ^ (1 * (3 * j * (3 * j + 1) / 2)) := by
      simp only [← pow_add, hexp]
    have hf := qfac_ne_zero q hreg 3 j (by omega)
    have hm : (-1 : K) ^ j ≠ 0 := by simp
    have hqpow : ∀ k : ℕ, q ^ k ≠ 0 := fun k => pow_ne_zero k hq
    rw [inv_pow]
    field_simp [hf, hm, hqpow]
    calc _ = (q ^ (n ^ 2 - n - 2) * q ^ (3 * (j * (j + 1) / 2))) * (-1 : K) ^ (3 * j) * qfac q 1 (3 * j) := by ring
      _ = _ := by rw [hpow, hsign]; ring
  · unfold termE
    rw [if_neg heq, if_pos hlt]
    rw [qfac_inv hq 3 (n - j - 1), qfac_inv hq 1 (3 * j),
        qfac_inv hq 1 (n - 3 * j - 1), qfac_inv hq 3 (2 * j + 1), qfac_inv hq 3 j]
    have h1q : 1 - q⁻¹ = (-1 : K) * q⁻¹ * (1 - q) := by field_simp [hq]; ring
    rw [h1q]
    have hsign_num : (-1 : K) * (-1 : K) ^ (n - j - 1) * (-1 : K) ^ (3 * j) =
        (-1 : K) ^ (n - 3 * j - 1) * (-1 : K) ^ (2 * j + 1) * (-1 : K) ^ j := by
      rw [← pow_succ', ← pow_add, ← pow_add, ← pow_add]
      have heq : (n - j - 1 + 1) + 3 * j = ((n - 3 * j - 1) + (2 * j + 1) + j) + 2 * j := by omega
      rw [heq, pow_add, pow_mul]; norm_num
    have hexp : (n ^ 2 - n - 2) + 1 * ((n - 3 * j - 1) * (n - 3 * j - 1 + 1) / 2) +
          3 * ((2 * j + 1) * (2 * j + 1 + 1) / 2) + 3 * (j * (j + 1) / 2) =
        (3 * j ^ 2 + 3 * j) + 1 + (3 * j) + (3 * j ^ 2 + 3 * j) +
          3 * ((n - j - 1) * (n - j - 1 + 1) / 2) + 1 * (3 * j * (3 * j + 1) / 2) := by
      have h2 := two_mul_tri (n - 3 * j - 1)
      have h3 := two_mul_tri (2 * j + 1)
      have h4 := two_mul_tri j
      have h5 := two_mul_tri (n - j - 1)
      have h6 := two_mul_tri (3 * j)
      have hnn : n + 2 ≤ n ^ 2 := by nlinarith
      suffices h2eq : 2 * ((n ^ 2 - n - 2) + 1 * ((n - 3 * j - 1) * (n - 3 * j - 1 + 1) / 2) +
            3 * ((2 * j + 1) * (2 * j + 1 + 1) / 2) + 3 * (j * (j + 1) / 2)) =
          2 * ((3 * j ^ 2 + 3 * j) + 1 + (3 * j) + (3 * j ^ 2 + 3 * j) +
            3 * ((n - j - 1) * (n - j - 1 + 1) / 2) + 1 * (3 * j * (3 * j + 1) / 2)) by omega
      have hstep : 2 * ((n ^ 2 - n - 2) + 1 * ((n - 3 * j - 1) * (n - 3 * j - 1 + 1) / 2) +
            3 * ((2 * j + 1) * (2 * j + 1 + 1) / 2) + 3 * (j * (j + 1) / 2)) =
          2 * (n ^ 2 - n - 2) + (n - 3 * j - 1) * (n - 3 * j - 1 + 1) +
            3 * ((2 * j + 1) * (2 * j + 1 + 1)) + 3 * (j * (j + 1)) := by omega
      have hstepR : 2 * ((3 * j ^ 2 + 3 * j) + 1 + (3 * j) + (3 * j ^ 2 + 3 * j) +
            3 * ((n - j - 1) * (n - j - 1 + 1) / 2) + 1 * (3 * j * (3 * j + 1) / 2)) =
          4 * (3 * j ^ 2 + 3 * j) + 2 + 6 * j + 3 * ((n - j - 1) * (n - j - 1 + 1)) +
            3 * j * (3 * j + 1) := by omega
      rw [hstep, hstepR]
      zify [show 3 * j ≤ n by omega, show 1 ≤ n - 3 * j by omega,
            show j ≤ n by omega, show 1 ≤ n - j by omega,
            show n ≤ n ^ 2 by nlinarith, show 2 ≤ n ^ 2 - n by omega]
      ring
    have hpow : q ^ (n ^ 2 - n - 2) * q ^ (1 * ((n - 3 * j - 1) * (n - 3 * j - 1 + 1) / 2)) *
          q ^ (3 * ((2 * j + 1) * (2 * j + 1 + 1) / 2)) * q ^ (3 * (j * (j + 1) / 2)) =
        q ^ (3 * j ^ 2 + 3 * j) * q * q ^ (3 * j) * q ^ (3 * j ^ 2 + 3 * j) *
          q ^ (3 * ((n - j - 1) * (n - j - 1 + 1) / 2)) * q ^ (1 * (3 * j * (3 * j + 1) / 2)) := by
      rw [show q ^ (3 * j ^ 2 + 3 * j) * q = q ^ (3 * j ^ 2 + 3 * j + 1) by exact (pow_succ q _).symm]
      simp only [← pow_add, hexp]
    have hf1 := qfac_ne_zero q hreg 1 (n - 3 * j - 1) (by omega)
    have hf2 := qfac_ne_zero q hreg 3 (2 * j + 1) (by omega)
    have hf3 := qfac_ne_zero q hreg 3 j (by omega)
    have hqpow : ∀ k : ℕ, q ^ k ≠ 0 := fun k => pow_ne_zero k hq
    have hm1 : (-1 : K) ^ (n - 3 * j - 1) ≠ 0 := by simp
    have hm2 : (-1 : K) ^ (2 * j + 1) ≠ 0 := by simp
    have hm3 : (-1 : K) ^ j ≠ 0 := by simp
    rw [inv_pow]
    field_simp [hq, hf1, hf2, hf3, hm1, hm2, hm3, hqpow]
    calc _ = (q ^ (n ^ 2 - n - 2) * q ^ (1 * ((n - 3 * j - 1) * (n - 3 * j - 1 + 1) / 2)) *
              q ^ (3 * ((2 * j + 1) * (2 * j + 1 + 1) / 2)) * q ^ (3 * (j * (j + 1) / 2))) *
              ((-1 : K) * (-1 : K) ^ (n - j - 1) * (-1 : K) ^ (3 * j)) *
              ((1 - q) * qfac q 3 (n - j - 1) * qfac q 1 (3 * j)) := by ring
      _ = _ := by rw [hpow, hsign_num]; ring
  · ring

private lemma polyD_deg_and_palindromic {n : ℕ} (hn : 2 ≤ n) :
    (∀ k > n ^ 2 - n - 2, (polyD n).coeff k = 0) ∧
    (∀ m ≤ n ^ 2 - n - 2, (polyD n).coeff (n ^ 2 - n - 2 - m) = (polyD n).coeff m) := by
  apply natDegree_le_and_reciprocal_of_eval_inv
  intro r hr0 hr1
  have hreg : ∀ k : ℕ, k ≠ 0 → 1 - r ^ k ≠ 0 := by
    intro k hk; have := pow_lt_one₀ hr0.le hr1 hk; linarith
  have hreg_inv : ∀ k : ℕ, k ≠ 0 → 1 - (r⁻¹) ^ k ≠ 0 := by
    intro k hk; have : 1 < (r⁻¹) ^ k := one_lt_pow₀ (one_lt_inv₀ hr0 |>.mpr hr1) hk; linarith
  simp only [polyD, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [polyD_j_aeval r⁻¹ hreg_inv n j, polyD_j_aeval r hreg n j]
  exact termD_inv hr0.ne' hreg hn j

private lemma polyE_deg_and_reciprocal {n : ℕ} (hn : 2 ≤ n) :
    (∀ k > n ^ 2 - n - 2, (polyE n).coeff k = 0) ∧
    (∀ m ≤ n ^ 2 - n - 2, (polyE n).coeff (n ^ 2 - n - 2 - m) = (polyF n).coeff m) := by
  apply natDegree_le_and_reciprocal_of_eval_inv
  intro r hr0 hr1
  have hreg : ∀ k : ℕ, k ≠ 0 → 1 - r ^ k ≠ 0 := by
    intro k hk; have := pow_lt_one₀ hr0.le hr1 hk; linarith
  have hreg_inv : ∀ k : ℕ, k ≠ 0 → 1 - (r⁻¹) ^ k ≠ 0 := by
    intro k hk; have : 1 < (r⁻¹) ^ k := one_lt_pow₀ (one_lt_inv₀ hr0 |>.mpr hr1) hk; linarith
  simp only [polyE, polyF, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [polyE_j_aeval r⁻¹ hreg_inv n j, polyF_j_aeval r hreg n j]
  exact termE_inv hr0.ne' hreg hn j

/- #### Auxiliary upper-bound functions `tildeD, tildeE, tildeF` and norm bounds -/

private noncomputable def tildeD (n j : ℕ) (r : ℝ) : ℝ :=
  if 3 * j + 1 < n then
    if 6 * j + 2 ≤ n then
      r ^ (3 * j ^ 2 + 3 * j) *
        (∏ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1), (1 + r ^ k + r ^ (2 * k))) *
        Polynomial.aeval (r ^ 3) (qBinom (3 * j + 1) j) *
        (∏ k ∈ Finset.Icc (n - 3 * j) (n - j - 1), (1 + r ^ (3 * k)))
    else
      let M := (n - 1) / 3
      r ^ (3 * j ^ 2 + 3 * j) *
        Polynomial.aeval (r ^ 3) (qBinom (M + j + 1) (2 * j + 1)) *
        (∏ k ∈ Finset.Icc (M + j + 2) (n - j - 1), (1 + r ^ (3 * k))) *
        (∏ k ∈ (Finset.Icc (n - 3 * j) (3 * j + 1)).filter (fun k => ¬3 ∣ k), (1 + r ^ k))
  else 0

private noncomputable def tildeE (n j : ℕ) (r : ℝ) : ℝ :=
  if 3 * j + 1 = n then
    r ^ (3 * j ^ 2 + 3 * j) * ∏ i ∈ Finset.range j, (1 + r ^ (3 * i + 1)) * (1 + r ^ (3 * i + 2))
  else if 3 * j + 1 < n then
    if 6 * j + 2 ≤ n then
      r ^ (3 * j ^ 2 + 3 * j) *
        (∏ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1), (1 + r ^ k + r ^ (2 * k))) *
        Polynomial.aeval (r ^ 3) (qFC j) *
        ((1 - r ^ (6 * j + 1)) / (1 - r)) *
        (∏ k ∈ Finset.Icc (n - 3 * j) (n - j - 1), (1 + r ^ (3 * k)))
    else
      let M := (n - 1) / 3
      r ^ (3 * j ^ 2 + 3 * j) *
        Polynomial.aeval (r ^ 3) (qBinom (M + j + 1) (2 * j + 1)) *
        (1 + r) *
        (∏ k ∈ Finset.Icc (M + j + 2) (n - j - 1), (1 + r ^ (3 * k))) *
        (∏ k ∈ (Finset.Icc (n - 3 * j) (3 * j)).filter (fun k => ¬3 ∣ k), (1 + r ^ k))
  else 0

private noncomputable def tildeF (n j : ℕ) (r : ℝ) : ℝ :=
  if 3 * j + 1 = n then
    r ^ (3 * j ^ 2 - 2) * ∏ i ∈ Finset.range j, (1 + r ^ (3 * i + 1)) * (1 + r ^ (3 * i + 2))
  else if 3 * j + 1 < n then
    r ^ (3 * j) * tildeE n j r
  else 0

private lemma tildeD_zero (n : ℕ) (hn : 2 ≤ n) (r : ℝ) :
    tildeD n 0 r = Polynomial.aeval r (polyP0 n) := by
  unfold tildeD polyP0
  rw [if_pos (by omega), if_pos (by omega)]
  have hI : Finset.Icc n (n - 1) = ∅ := by
    ext k; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
  simp [qBinom, hI]

private lemma tildeE_zero (n : ℕ) (hn : 2 ≤ n) {r : ℝ} (hr1 : r < 1) :
    tildeE n 0 r = Polynomial.aeval r (polyP0 n) := by
  unfold tildeE polyP0
  rw [if_neg (by omega), if_pos (by omega), if_pos (by omega)]
  have hI : Finset.Icc n (n - 1) = ∅ := by
    ext k; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
  have hne : 1 - r ≠ 0 := by linarith
  simp [qFC, hI, hne]

private lemma tildeF_zero (n : ℕ) (hn : 2 ≤ n) {r : ℝ} (hr1 : r < 1) :
    tildeF n 0 r = Polynomial.aeval r (polyP0 n) := by
  unfold tildeF
  rw [if_neg (by omega), if_pos (by omega), mul_zero, pow_zero, one_mul, tildeE_zero n hn hr1]

private lemma norm_polyD_j_le (n j : ℕ) (q : ℂ) :
    ‖Polynomial.aeval q (polyD_j n j)‖ ≤ tildeD n j ‖q‖ := by
  set r := ‖q‖
  have hr0 : 0 ≤ r := norm_nonneg q
  unfold polyD_j tildeD
  split_ifs with hlt hle
  · simp only [map_mul, map_pow, map_prod, map_add, map_sub, map_one, Polynomial.aeval_X,
      norm_mul, norm_pow, norm_prod]
    have h1 : ∏ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1), ‖1 + q ^ k + q ^ (2 * k)‖ ≤
        ∏ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1), (1 + r ^ k + r ^ (2 * k)) := by
      apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
      intro k _
      calc ‖1 + q ^ k + q ^ (2 * k)‖ ≤ ‖1 + q ^ k‖ + ‖q ^ (2 * k)‖ := norm_add_le _ _
        _ ≤ (‖(1 : ℂ)‖ + ‖q ^ k‖) + ‖q ^ (2 * k)‖ := by linarith [norm_add_le (1 : ℂ) (q ^ k)]
        _ = 1 + r ^ k + r ^ (2 * k) := by simp [r]
    have h2 : ‖Polynomial.aeval q ((qBinom (3 * j + 1) j).comp (Polynomial.X ^ 3))‖ ≤
        Polynomial.aeval (r ^ 3) (qBinom (3 * j + 1) j) := by
      rw [Polynomial.aeval_comp, map_pow, Polynomial.aeval_X, ← norm_pow]
      exact norm_aeval_poly_le_of_nonneg _ (qBinom_coeff_nonneg (3 * j + 1) j) (q ^ 3)
    have h3 : ∏ k ∈ Finset.Icc (n - 3 * j) (n - j - 1), ‖1 - q ^ (3 * k)‖ ≤
        ∏ k ∈ Finset.Icc (n - 3 * j) (n - j - 1), (1 + r ^ (3 * k)) := by
      apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
      intro k _
      calc ‖1 - q ^ (3 * k)‖ ≤ ‖(1 : ℂ)‖ + ‖q ^ (3 * k)‖ := norm_sub_le _ _
        _ = 1 + r ^ (3 * k) := by simp [r]
    have hnn1 : 0 ≤ ∏ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1), (1 + r ^ k + r ^ (2 * k)) :=
      Finset.prod_nonneg fun k _ => by positivity
    have hnn2 : 0 ≤ Polynomial.aeval (r ^ 3) (qBinom (3 * j + 1) j) :=
      le_trans (norm_nonneg _) h2
    have hnn3 : 0 ≤ ∏ k ∈ Finset.Icc (n - 3 * j) (n - j - 1), (1 + r ^ (3 * k)) :=
      Finset.prod_nonneg fun k _ => by positivity
    exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h1 (pow_nonneg hr0 _)) h2
        (norm_nonneg _) (mul_nonneg (pow_nonneg hr0 _) hnn1)) h3
      (Finset.prod_nonneg fun _ _ => norm_nonneg _)
      (mul_nonneg (mul_nonneg (pow_nonneg hr0 _) hnn1) hnn2)
  · set M := (n - 1) / 3
    simp only [map_mul, map_pow, map_prod, map_sub, map_one, Polynomial.aeval_X,
      norm_mul, norm_pow, norm_prod]
    have h1 : ‖Polynomial.aeval q ((qBinom (M + j + 1) (2 * j + 1)).comp (Polynomial.X ^ 3))‖ ≤
        Polynomial.aeval (r ^ 3) (qBinom (M + j + 1) (2 * j + 1)) := by
      rw [Polynomial.aeval_comp, map_pow, Polynomial.aeval_X, ← norm_pow]
      exact norm_aeval_poly_le_of_nonneg _ (qBinom_coeff_nonneg (M + j + 1) (2 * j + 1)) (q ^ 3)
    have h2 : ∏ k ∈ Finset.Icc (M + j + 2) (n - j - 1), ‖1 - q ^ (3 * k)‖ ≤
        ∏ k ∈ Finset.Icc (M + j + 2) (n - j - 1), (1 + r ^ (3 * k)) := by
      apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
      intro k _; calc ‖1 - q ^ (3 * k)‖ ≤ ‖(1 : ℂ)‖ + ‖q ^ (3 * k)‖ := norm_sub_le _ _
        _ = 1 + r ^ (3 * k) := by simp [r]
    have h3 : ∏ k ∈ (Finset.Icc (n - 3 * j) (3 * j + 1)).filter (fun k => ¬3 ∣ k), ‖1 - q ^ k‖ ≤
        ∏ k ∈ (Finset.Icc (n - 3 * j) (3 * j + 1)).filter (fun k => ¬3 ∣ k), (1 + r ^ k) := by
      apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
      intro k _; calc ‖1 - q ^ k‖ ≤ ‖(1 : ℂ)‖ + ‖q ^ k‖ := norm_sub_le _ _
        _ = 1 + r ^ k := by simp [r]
    have hnn1 : 0 ≤ Polynomial.aeval (r ^ 3) (qBinom (M + j + 1) (2 * j + 1)) :=
      le_trans (norm_nonneg _) h1
    have hnn2 : 0 ≤ ∏ k ∈ Finset.Icc (M + j + 2) (n - j - 1), (1 + r ^ (3 * k)) :=
      Finset.prod_nonneg fun _ _ => by positivity
    exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h1 (pow_nonneg hr0 _)) h2
        (Finset.prod_nonneg fun _ _ => norm_nonneg _) (mul_nonneg (pow_nonneg hr0 _) hnn1)) h3
      (Finset.prod_nonneg fun _ _ => norm_nonneg _)
      (mul_nonneg (mul_nonneg (pow_nonneg hr0 _) hnn1) hnn2)
  · simp

private lemma norm_polyE_j_le_of_le_20 (n j : ℕ) (hj : j ≤ 20 ∨ ¬(6 * j + 2 ≤ n)) (q : ℂ) (hr1 : ‖q‖ < 1) :
    ‖Polynomial.aeval q (polyE_j n j)‖ ≤ tildeE n j ‖q‖ := by
  set r := ‖q‖
  have hr0 : 0 ≤ r := norm_nonneg q
  unfold polyE_j tildeE
  split_ifs with heq hlt hle
  · simp only [borweinPoly, map_mul, map_pow, map_prod, map_sub, map_one, Polynomial.aeval_X,
      norm_mul, norm_pow, norm_prod]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hr0 _)
    apply Finset.prod_le_prod (fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    intro i _
    exact mul_le_mul
      (by calc ‖1 - q ^ (3 * i + 1)‖ ≤ ‖(1 : ℂ)‖ + ‖q ^ (3 * i + 1)‖ := norm_sub_le _ _
            _ = 1 + r ^ (3 * i + 1) := by simp [r])
      (by calc ‖1 - q ^ (3 * i + 2)‖ ≤ ‖(1 : ℂ)‖ + ‖q ^ (3 * i + 2)‖ := norm_sub_le _ _
            _ = 1 + r ^ (3 * i + 2) := by simp [r])
      (norm_nonneg _) (by positivity)
  · have hj20 : j ≤ 20 := hj.resolve_right (not_not.mpr hle)
    simp only [map_mul, map_pow, map_prod, map_add, map_sub, map_one, Polynomial.aeval_X,
      norm_mul, norm_pow, norm_prod]
    have h1 : ∏ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1), ‖1 + q ^ k + q ^ (2 * k)‖ ≤
        ∏ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1), (1 + r ^ k + r ^ (2 * k)) := by
      apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
      intro k _
      calc ‖1 + q ^ k + q ^ (2 * k)‖ ≤ ‖1 + q ^ k‖ + ‖q ^ (2 * k)‖ := norm_add_le _ _
        _ ≤ (‖(1 : ℂ)‖ + ‖q ^ k‖) + ‖q ^ (2 * k)‖ := by linarith [norm_add_le (1 : ℂ) (q ^ k)]
        _ = 1 + r ^ k + r ^ (2 * k) := by simp [r]
    have h2 : ‖Polynomial.aeval q ((qFC j).comp (Polynomial.X ^ 3))‖ ≤
        Polynomial.aeval (r ^ 3) (qFC j) := by
      have := norm_qFC_comp_le_of_le_20 hj20 q
      simpa [Polynomial.aeval_comp, r] using this
    have h3 : ‖Polynomial.aeval q (cycloQ j)‖ ≤ (1 - r ^ (6 * j + 1)) / (1 - r) :=
      norm_cycloQ_le j q hr1
    have h4 : ∏ k ∈ Finset.Icc (n - 3 * j) (n - j - 1), ‖1 - q ^ (3 * k)‖ ≤
        ∏ k ∈ Finset.Icc (n - 3 * j) (n - j - 1), (1 + r ^ (3 * k)) := by
      apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
      intro k _; calc ‖1 - q ^ (3 * k)‖ ≤ ‖(1 : ℂ)‖ + ‖q ^ (3 * k)‖ := norm_sub_le _ _
        _ = 1 + r ^ (3 * k) := by simp [r]
    have hnn1 : 0 ≤ ∏ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1), (1 + r ^ k + r ^ (2 * k)) :=
      Finset.prod_nonneg fun _ _ => by positivity
    have hnn2 : 0 ≤ Polynomial.aeval (r ^ 3) (qFC j) := le_trans (norm_nonneg _) h2
    have hnn3 : 0 ≤ (1 - r ^ (6 * j + 1)) / (1 - r) := le_trans (norm_nonneg _) h3
    exact mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h1 (pow_nonneg hr0 _)) h2
        (norm_nonneg _) (mul_nonneg (pow_nonneg hr0 _) hnn1)) h3
        (norm_nonneg _) (mul_nonneg (mul_nonneg (pow_nonneg hr0 _) hnn1) hnn2)) h4
      (Finset.prod_nonneg fun _ _ => norm_nonneg _)
      (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hr0 _) hnn1) hnn2) hnn3)
  · set M := (n - 1) / 3
    simp only [map_mul, map_pow, map_prod, map_sub, map_one, Polynomial.aeval_X,
      norm_mul, norm_pow, norm_prod]
    have h1 : ‖Polynomial.aeval q ((qBinom (M + j + 1) (2 * j + 1)).comp (Polynomial.X ^ 3))‖ ≤
        Polynomial.aeval (r ^ 3) (qBinom (M + j + 1) (2 * j + 1)) := by
      rw [Polynomial.aeval_comp, map_pow, Polynomial.aeval_X, ← norm_pow]
      exact norm_aeval_poly_le_of_nonneg _ (qBinom_coeff_nonneg (M + j + 1) (2 * j + 1)) (q ^ 3)
    have h1q : ‖1 - q‖ ≤ 1 + r := by
      calc ‖1 - q‖ ≤ ‖(1 : ℂ)‖ + ‖q‖ := norm_sub_le _ _
        _ = 1 + r := by simp [r]
    have h2 : ∏ k ∈ Finset.Icc (M + j + 2) (n - j - 1), ‖1 - q ^ (3 * k)‖ ≤
        ∏ k ∈ Finset.Icc (M + j + 2) (n - j - 1), (1 + r ^ (3 * k)) := by
      apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
      intro k _; calc ‖1 - q ^ (3 * k)‖ ≤ ‖(1 : ℂ)‖ + ‖q ^ (3 * k)‖ := norm_sub_le _ _
        _ = 1 + r ^ (3 * k) := by simp [r]
    have h3 : ∏ k ∈ (Finset.Icc (n - 3 * j) (3 * j)).filter (fun k => ¬3 ∣ k), ‖1 - q ^ k‖ ≤
        ∏ k ∈ (Finset.Icc (n - 3 * j) (3 * j)).filter (fun k => ¬3 ∣ k), (1 + r ^ k) := by
      apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
      intro k _; calc ‖1 - q ^ k‖ ≤ ‖(1 : ℂ)‖ + ‖q ^ k‖ := norm_sub_le _ _
        _ = 1 + r ^ k := by simp [r]
    have hnn1 : 0 ≤ Polynomial.aeval (r ^ 3) (qBinom (M + j + 1) (2 * j + 1)) :=
      le_trans (norm_nonneg _) h1
    have hnn2 : 0 ≤ ∏ k ∈ Finset.Icc (M + j + 2) (n - j - 1), (1 + r ^ (3 * k)) :=
      Finset.prod_nonneg fun _ _ => by positivity
    exact mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h1 (pow_nonneg hr0 _)) h1q
        (norm_nonneg _) (mul_nonneg (pow_nonneg hr0 _) hnn1)) h2
        (Finset.prod_nonneg fun _ _ => norm_nonneg _)
        (mul_nonneg (mul_nonneg (pow_nonneg hr0 _) hnn1) (by positivity))) h3
      (Finset.prod_nonneg fun _ _ => norm_nonneg _)
      (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hr0 _) hnn1) (by positivity)) hnn2)
  · simp

private lemma norm_polyE_j_le_general (n j : ℕ) (q : ℂ) (hr0 : 0 < ‖q‖) (hr1 : ‖q‖ < 1) :
    ‖Polynomial.aeval q (polyE_j n j)‖ ≤ ((6 * j + 1 : ℕ) : ℝ) * tildeE n j ‖q‖ := by
  by_cases hc : j ≤ 20 ∨ ¬(6 * j + 2 ≤ n)
  · have h := norm_polyE_j_le_of_le_20 n j hc q hr1
    have hge : (1 : ℝ) ≤ ((6 * j + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 6 * j + 1 by omega)
    have hnn : 0 ≤ tildeE n j ‖q‖ := le_trans (norm_nonneg _) h
    nlinarith
  · push Not at hc
    set r := ‖q‖
    have hlt : 3 * j + 1 < n := by omega
    have hne : 3 * j + 1 ≠ n := by omega
    unfold polyE_j tildeE
    rw [if_neg hne, if_pos hlt, if_pos hc.2, if_neg hne, if_pos hlt, if_pos hc.2]
    simp only [map_mul, map_pow, map_prod, map_add, map_sub, map_one, Polynomial.aeval_X,
      norm_mul, norm_pow, norm_prod]
    have h1 : ∏ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1), ‖1 + q ^ k + q ^ (2 * k)‖ ≤
        ∏ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1), (1 + r ^ k + r ^ (2 * k)) := by
      apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
      intro k _
      calc ‖1 + q ^ k + q ^ (2 * k)‖ ≤ ‖1 + q ^ k‖ + ‖q ^ (2 * k)‖ := norm_add_le _ _
        _ ≤ (‖(1 : ℂ)‖ + ‖q ^ k‖) + ‖q ^ (2 * k)‖ := by linarith [norm_add_le (1 : ℂ) (q ^ k)]
        _ = 1 + r ^ k + r ^ (2 * k) := by simp [r]
    have h2 : ‖Polynomial.aeval q ((qFC j).comp (Polynomial.X ^ 3))‖ ≤
        ((6 * j + 1 : ℕ) : ℝ) * Polynomial.aeval (r ^ 3) (qFC j) := by
      have := norm_qFC_comp_le_general j q hr0 hr1
      simpa [Polynomial.aeval_comp, r] using this
    have h3 : ‖Polynomial.aeval q (cycloQ j)‖ ≤ (1 - r ^ (6 * j + 1)) / (1 - r) :=
      norm_cycloQ_le j q hr1
    have h4 : ∏ k ∈ Finset.Icc (n - 3 * j) (n - j - 1), ‖1 - q ^ (3 * k)‖ ≤
        ∏ k ∈ Finset.Icc (n - 3 * j) (n - j - 1), (1 + r ^ (3 * k)) := by
      apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
      intro k _; calc ‖1 - q ^ (3 * k)‖ ≤ ‖(1 : ℂ)‖ + ‖q ^ (3 * k)‖ := norm_sub_le _ _
        _ = 1 + r ^ (3 * k) := by simp [r]
    have hnn1 : 0 ≤ ∏ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1), (1 + r ^ k + r ^ (2 * k)) :=
      Finset.prod_nonneg fun _ _ => by positivity
    have hnn2 : 0 ≤ ((6 * j + 1 : ℕ) : ℝ) * Polynomial.aeval (r ^ 3) (qFC j) :=
      le_trans (norm_nonneg _) h2
    have hnn3 : 0 ≤ (1 - r ^ (6 * j + 1)) / (1 - r) := le_trans (norm_nonneg _) h3
    have hmul := mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h1 (pow_nonneg hr0.le (3 * j ^ 2 + 3 * j))) h2
        (norm_nonneg _) (mul_nonneg (pow_nonneg hr0.le (3 * j ^ 2 + 3 * j)) hnn1)) h3
        (norm_nonneg _) (mul_nonneg (mul_nonneg (pow_nonneg hr0.le (3 * j ^ 2 + 3 * j)) hnn1) hnn2)) h4
      (Finset.prod_nonneg fun _ _ => norm_nonneg _)
      (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hr0.le (3 * j ^ 2 + 3 * j)) hnn1) hnn2) hnn3)
    linarith

private lemma norm_polyF_j_le_of_le_20 (n j : ℕ) (hj : j ≤ 20 ∨ ¬(6 * j + 2 ≤ n)) (q : ℂ) (hr1 : ‖q‖ < 1) :
    ‖Polynomial.aeval q (polyF_j n j)‖ ≤ tildeF n j ‖q‖ := by
  set r := ‖q‖
  have hr0 : 0 ≤ r := norm_nonneg q
  unfold polyF_j tildeF
  split_ifs with heq hlt
  · simp only [borweinPoly, map_mul, map_pow, map_prod, map_sub, map_one, Polynomial.aeval_X,
      norm_mul, norm_pow, norm_prod]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hr0 _)
    apply Finset.prod_le_prod (fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    intro i _
    exact mul_le_mul
      (by calc ‖1 - q ^ (3 * i + 1)‖ ≤ ‖(1 : ℂ)‖ + ‖q ^ (3 * i + 1)‖ := norm_sub_le _ _
            _ = 1 + r ^ (3 * i + 1) := by simp [r])
      (by calc ‖1 - q ^ (3 * i + 2)‖ ≤ ‖(1 : ℂ)‖ + ‖q ^ (3 * i + 2)‖ := norm_sub_le _ _
            _ = 1 + r ^ (3 * i + 2) := by simp [r])
      (norm_nonneg _) (by positivity)
  · simp only [map_mul, map_pow, Polynomial.aeval_X, norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (norm_polyE_j_le_of_le_20 n j hj q hr1) (pow_nonneg hr0 _)
  · simp

private lemma norm_polyF_j_le_general (n j : ℕ) (q : ℂ) (hr0 : 0 < ‖q‖) (hr1 : ‖q‖ < 1) :
    ‖Polynomial.aeval q (polyF_j n j)‖ ≤ ((6 * j + 1 : ℕ) : ℝ) * tildeF n j ‖q‖ := by
  by_cases heq : 3 * j + 1 = n
  · have h := norm_polyF_j_le_of_le_20 n j (Or.inr (by omega)) q hr1
    have hge : (1 : ℝ) ≤ ((6 * j + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 6 * j + 1 by omega)
    have hnn : 0 ≤ tildeF n j ‖q‖ := le_trans (norm_nonneg _) h
    nlinarith
  · unfold polyF_j tildeF
    split_ifs with hlt
    · simp only [map_mul, map_pow, Polynomial.aeval_X, norm_mul, norm_pow]
      have h := norm_polyE_j_le_general n j q hr0 hr1
      have := mul_le_mul_of_nonneg_left h (pow_nonneg hr0.le (3 * j))
      linarith
    · simp

/-- Direct 5-line AM-GM bound on the borderline term `3j + 1 = n` (`j ≥ 1`). -/
private lemma tildeF_borderline_le {n j : ℕ} (heq : 3 * j + 1 = n) (hj : 1 ≤ j)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    tildeF n j r ≤ 2 * (2 / 9 : ℝ) ^ (j - 1) * Polynomial.aeval r (polyP0 n) := by
  unfold tildeF polyP0
  rw [if_pos heq]
  simp only [map_prod, map_add, map_one, map_pow, Polynomial.aeval_X]
  rw [show n - 1 = 3 * j by omega]
  have hP0_pos : 0 < ∏ k ∈ Finset.Icc 2 (3 * j), (1 + r ^ k + r ^ (2 * k)) :=
    Finset.prod_pos fun k _ => by positivity
  rw [← div_le_iff₀ hP0_pos]
  -- Split `Icc 2 (3*j)` into `{3*i+2 | i < j}`, `{3*i+1 | 1 ≤ i < j}`, `{3*i | 1 ≤ i ≤ j}`
  have hP0_split : ∀ m : ℕ, 1 ≤ m →
      ∏ k ∈ Finset.Icc 2 (3 * m), (1 + r ^ k + r ^ (2 * k)) =
        (∏ i ∈ Finset.range m, (1 + r ^ (3 * i + 2) + r ^ (2 * (3 * i + 2)))) *
        (∏ i ∈ Finset.Ico 1 m, (1 + r ^ (3 * i + 1) + r ^ (2 * (3 * i + 1)))) *
        (∏ i ∈ Finset.Ico 1 m, (1 + r ^ (3 * i) + r ^ (2 * (3 * i)))) *
        (1 + r ^ (3 * m) + r ^ (2 * (3 * m))) := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero =>
        have hI : Finset.Icc 2 3 = {2, 3} := by decide
        have hE : Finset.Ico 1 1 = ∅ := by ext x; simp
        rw [hI, hE]
        simp [Finset.prod_pair (by omega : (2 : ℕ) ≠ 3)]
      | succ m' =>
        set k0 := m' + 1
        have hI : Finset.Icc 2 (3 * (k0 + 1)) =
            insert (3 * k0 + 3) (insert (3 * k0 + 2) (insert (3 * k0 + 1) (Finset.Icc 2 (3 * k0)))) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hI, Finset.prod_insert (by simp), Finset.prod_insert (by simp),
            Finset.prod_insert (by simp), ih (by omega)]
        rw [Finset.prod_range_succ _ k0,
            show Finset.Ico 1 (k0 + 1) = insert k0 (Finset.Ico 1 k0) by
              ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega,
            Finset.prod_insert (by simp), Finset.prod_insert (by simp)]
        rw [show 3 * (k0 + 1) = 3 * k0 + 3 by ring]
        ring
  have hnum_split : ∏ i ∈ Finset.range j, (1 + r ^ (3 * i + 1)) * (1 + r ^ (3 * i + 2)) =
      (1 + r) * (∏ i ∈ Finset.range j, (1 + r ^ (3 * i + 2))) *
      (∏ i ∈ Finset.Ico 1 j, (1 + r ^ (3 * i + 1))) := by
    rw [Finset.prod_mul_distrib]
    have h1 : ∏ i ∈ Finset.range j, (1 + r ^ (3 * i + 1)) =
        (1 + r) * ∏ i ∈ Finset.Ico 1 j, (1 + r ^ (3 * i + 1)) := by
      have hI : Finset.range j = insert 0 (Finset.Ico 1 j) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hI, Finset.prod_insert (by simp)]
      simp
    rw [h1]; ring
  have hexp_sum : ∀ m : ℕ, 1 ≤ m → ∑ i ∈ Finset.Ico 1 m, ((3 * i + 1) + 3 * i) = 3 * m ^ 2 - 2 * m - 1 := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero => simp
      | succ m' =>
        set k0 := m' + 1
        have hk0 : 1 ≤ k0 := by omega
        rw [show Finset.Ico 1 (k0 + 1) = insert k0 (Finset.Ico 1 k0) by
              ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega,
            Finset.sum_insert (by simp), ih (by omega)]
        have h1 : 2 * k0 ≤ 3 * k0 ^ 2 := by nlinarith
        have h2 : 1 ≤ 3 * k0 ^ 2 - 2 * k0 := by
          have : 2 * k0 + 1 ≤ 3 * k0 ^ 2 := by nlinarith
          omega
        have h3 : 2 * (k0 + 1) ≤ 3 * (k0 + 1) ^ 2 := by nlinarith
        have h4 : 1 ≤ 3 * (k0 + 1) ^ 2 - 2 * (k0 + 1) := by
          have : 2 * (k0 + 1) + 1 ≤ 3 * (k0 + 1) ^ 2 := by nlinarith
          omega
        zify [h1, h2, h3, h4]
        ring
  have hr_exp : r ^ (3 * j ^ 2 - 2) ≤ ∏ i ∈ Finset.Ico 1 j, (r ^ (3 * i + 1) * r ^ (3 * i)) := by
    have hpe : ∏ i ∈ Finset.Ico 1 j, (r ^ (3 * i + 1) * r ^ (3 * i)) =
        r ^ (∑ i ∈ Finset.Ico 1 j, ((3 * i + 1) + 3 * i)) := by
      simp only [← pow_add, Finset.prod_pow_eq_pow_sum]
    rw [hpe, hexp_sum j hj]
    exact pow_le_pow_of_le_one hr0.le hr1 (by omega)
  have hfac1 : (∏ i ∈ Finset.range j, (1 + r ^ (3 * i + 2))) /
      (∏ i ∈ Finset.range j, (1 + r ^ (3 * i + 2) + r ^ (2 * (3 * i + 2)))) ≤ 1 := by
    rw [div_le_one (Finset.prod_pos fun _ _ => by positivity)]
    apply Finset.prod_le_prod (fun _ _ => by positivity)
    intro i _; linarith [pow_nonneg hr0.le (2 * (3 * i + 2))]
  have hfac2 : (∏ i ∈ Finset.Ico 1 j, (r ^ (3 * i + 1) * (1 + r ^ (3 * i + 1)))) /
      (∏ i ∈ Finset.Ico 1 j, (1 + r ^ (3 * i + 1) + r ^ (2 * (3 * i + 1)))) ≤ (2 / 3 : ℝ) ^ (j - 1) := by
    rw [← Finset.prod_div_distrib]
    calc _ ≤ ∏ _i ∈ Finset.Ico 1 j, (2 / 3 : ℝ) := by
          apply Finset.prod_le_prod (fun _ _ => by positivity)
          intro i _
          set x := r ^ (3 * i + 1)
          have hx0 : 0 ≤ x := pow_nonneg hr0.le _
          have hx1 : x ≤ 1 := pow_le_one₀ hr0.le hr1
          have hx2 : r ^ (2 * (3 * i + 1)) = x ^ 2 := by rw [mul_comm, pow_mul]
          rw [hx2, div_le_iff₀ (by positivity)]
          nlinarith
      _ = (2 / 3 : ℝ) ^ (j - 1) := by rw [Finset.prod_const, Nat.card_Ico]
  have hfac3 : (∏ i ∈ Finset.Ico 1 j, r ^ (3 * i)) /
      (∏ i ∈ Finset.Ico 1 j, (1 + r ^ (3 * i) + r ^ (2 * (3 * i)))) ≤ (1 / 3 : ℝ) ^ (j - 1) := by
    rw [← Finset.prod_div_distrib]
    calc _ ≤ ∏ _i ∈ Finset.Ico 1 j, (1 / 3 : ℝ) := by
          apply Finset.prod_le_prod (fun _ _ => by positivity)
          intro i _
          set x := r ^ (3 * i)
          have hx0 : 0 ≤ x := pow_nonneg hr0.le _
          have hx2 : r ^ (2 * (3 * i)) = x ^ 2 := by rw [mul_comm, pow_mul]
          rw [hx2, div_le_iff₀ (by positivity)]
          nlinarith [sq_nonneg (1 - x)]
      _ = (1 / 3 : ℝ) ^ (j - 1) := by rw [Finset.prod_const, Nat.card_Ico]
  have hfac4 : (1 + r) / (1 + r ^ (3 * j) + r ^ (2 * (3 * j))) ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : 0 ≤ r ^ (3 * j) := pow_nonneg hr0.le _
    have h2 : 0 ≤ r ^ (2 * (3 * j)) := pow_nonneg hr0.le _
    linarith
  rw [hnum_split, hP0_split j hj]
  calc r ^ (3 * j ^ 2 - 2) *
          ((1 + r) * (∏ i ∈ Finset.range j, (1 + r ^ (3 * i + 2))) *
            (∏ i ∈ Finset.Ico 1 j, (1 + r ^ (3 * i + 1)))) /
        ((∏ i ∈ Finset.range j, (1 + r ^ (3 * i + 2) + r ^ (2 * (3 * i + 2)))) *
          (∏ i ∈ Finset.Ico 1 j, (1 + r ^ (3 * i + 1) + r ^ (2 * (3 * i + 1)))) *
          (∏ i ∈ Finset.Ico 1 j, (1 + r ^ (3 * i) + r ^ (2 * (3 * i)))) *
          (1 + r ^ (3 * j) + r ^ (2 * (3 * j))))
      ≤ (∏ i ∈ Finset.Ico 1 j, (r ^ (3 * i + 1) * r ^ (3 * i))) *
          ((1 + r) * (∏ i ∈ Finset.range j, (1 + r ^ (3 * i + 2))) *
            (∏ i ∈ Finset.Ico 1 j, (1 + r ^ (3 * i + 1)))) /
        ((∏ i ∈ Finset.range j, (1 + r ^ (3 * i + 2) + r ^ (2 * (3 * i + 2)))) *
          (∏ i ∈ Finset.Ico 1 j, (1 + r ^ (3 * i + 1) + r ^ (2 * (3 * i + 1)))) *
          (∏ i ∈ Finset.Ico 1 j, (1 + r ^ (3 * i) + r ^ (2 * (3 * i)))) *
          (1 + r ^ (3 * j) + r ^ (2 * (3 * j)))) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_right hr_exp (by positivity)
    _ = ((1 + r) / (1 + r ^ (3 * j) + r ^ (2 * (3 * j)))) *
        ((∏ i ∈ Finset.range j, (1 + r ^ (3 * i + 2))) /
          (∏ i ∈ Finset.range j, (1 + r ^ (3 * i + 2) + r ^ (2 * (3 * i + 2))))) *
        ((∏ i ∈ Finset.Ico 1 j, (r ^ (3 * i + 1) * (1 + r ^ (3 * i + 1)))) /
          (∏ i ∈ Finset.Ico 1 j, (1 + r ^ (3 * i + 1) + r ^ (2 * (3 * i + 1))))) *
        ((∏ i ∈ Finset.Ico 1 j, r ^ (3 * i)) /
          (∏ i ∈ Finset.Ico 1 j, (1 + r ^ (3 * i) + r ^ (2 * (3 * i))))) := by
        simp only [Finset.prod_mul_distrib, mul_div_mul_comm]; ring
    _ ≤ 2 * 1 * (2 / 3 : ℝ) ^ (j - 1) * (1 / 3 : ℝ) ^ (j - 1) := by
        exact mul_le_mul (mul_le_mul (mul_le_mul hfac4 hfac1 (by positivity) (by positivity))
          hfac2 (by positivity) (by positivity)) hfac3 (by positivity) (by positivity)
    _ = 2 * (2 / 9 : ℝ) ^ (j - 1) := by
        rw [mul_one, mul_assoc, ← mul_pow]; norm_num

private lemma tildeE_borderline_le {n j : ℕ} (heq : 3 * j + 1 = n) (hj : 1 ≤ j)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    tildeE n j r ≤ 2 * (2 / 9 : ℝ) ^ (j - 1) * Polynomial.aeval r (polyP0 n) := by
  have hle : tildeE n j r ≤ tildeF n j r := by
    unfold tildeE tildeF
    rw [if_pos heq, if_pos heq]
    apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg fun _ _ => by positivity)
    exact pow_le_pow_of_le_one hr0.le hr1 (by omega)
  exact le_trans hle (tildeF_borderline_le heq hj hr0 hr1)

private lemma tildeE_case2_le_two_tildeD {n j : ℕ} (hlt : 3 * j + 1 < n) (hgt : ¬(6 * j + 2 ≤ n))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    tildeE n j r ≤ 2 * tildeD n j r := by
  unfold tildeE tildeD
  have hne : 3 * j + 1 ≠ n := by omega
  rw [if_neg hne, if_pos hlt, if_neg hgt, if_pos hlt, if_neg hgt]
  set M := (n - 1) / 3
  have hsplit : (Finset.Icc (n - 3 * j) (3 * j + 1)).filter (fun k => ¬3 ∣ k) =
      insert (3 * j + 1) ((Finset.Icc (n - 3 * j) (3 * j)).filter (fun k => ¬3 ∣ k)) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
    constructor
    · intro ⟨⟨h1, h2⟩, h3⟩
      by_cases hk : k = 3 * j + 1
      · exact Or.inl hk
      · exact Or.inr ⟨⟨h1, by omega⟩, h3⟩
    · rintro (rfl | ⟨⟨h1, h2⟩, h3⟩)
      · exact ⟨⟨by omega, le_refl _⟩, by omega⟩
      · exact ⟨⟨h1, by omega⟩, h3⟩
  rw [hsplit, Finset.prod_insert (by simp)]
  have hnn : 0 ≤ r ^ (3 * j ^ 2 + 3 * j) *
      Polynomial.aeval (r ^ 3) (qBinom (M + j + 1) (2 * j + 1)) *
      (∏ k ∈ Finset.Icc (M + j + 2) (n - j - 1), (1 + r ^ (3 * k))) *
      (∏ k ∈ (Finset.Icc (n - 3 * j) (3 * j)).filter (fun k => ¬3 ∣ k), (1 + r ^ k)) := by
    have hqnn : 0 ≤ Polynomial.aeval (r ^ 3) (qBinom (M + j + 1) (2 * j + 1)) := by
      rw [Polynomial.aeval_eq_sum_range]
      simp only [zsmul_eq_mul]
      exact Finset.sum_nonneg fun i _ =>
        mul_nonneg (by exact_mod_cast qBinom_coeff_nonneg _ _ i) (pow_nonneg (pow_nonneg hr0 3) i)
    exact mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hr0 _) hqnn)
      (Finset.prod_nonneg fun _ _ => by positivity))
      (Finset.prod_nonneg fun _ _ => by positivity)
  have hfac : 1 + r ≤ 2 * (1 + r ^ (3 * j + 1)) := by
    have : 0 ≤ r ^ (3 * j + 1) := pow_nonneg hr0 _
    linarith
  nlinarith


/-- Agreement of polynomials in `ℤ[X]` on all coefficients `m < n` (i.e. modulo `X^n`). -/
private def PolyModEq (n : ℕ) (P Q : Polynomial ℤ) : Prop :=
  ∀ m < n, P.coeff m = Q.coeff m

private lemma PolyModEq.refl (n : ℕ) (P : Polynomial ℤ) : PolyModEq n P P := fun _ _ => rfl

private lemma PolyModEq.symm {n : ℕ} {P Q : Polynomial ℤ} (h : PolyModEq n P Q) : PolyModEq n Q P :=
  fun m hm => (h m hm).symm

private lemma PolyModEq.trans {n : ℕ} {P Q R : Polynomial ℤ}
    (h1 : PolyModEq n P Q) (h2 : PolyModEq n Q R) : PolyModEq n P R :=
  fun m hm => (h1 m hm).trans (h2 m hm)

private lemma PolyModEq.mono {n m : ℕ} (hnm : n ≤ m) {P Q : Polynomial ℤ}
    (h : PolyModEq m P Q) : PolyModEq n P Q :=
  fun k hk => h k (by omega)

private lemma PolyModEq.add {n : ℕ} {P1 P2 Q1 Q2 : Polynomial ℤ}
    (h1 : PolyModEq n P1 Q1) (h2 : PolyModEq n P2 Q2) : PolyModEq n (P1 + P2) (Q1 + Q2) := by
  intro m hm; simp only [Polynomial.coeff_add, h1 m hm, h2 m hm]

private lemma PolyModEq.sub {n : ℕ} {P1 P2 Q1 Q2 : Polynomial ℤ}
    (h1 : PolyModEq n P1 Q1) (h2 : PolyModEq n P2 Q2) : PolyModEq n (P1 - P2) (Q1 - Q2) := by
  intro m hm; simp only [Polynomial.coeff_sub, h1 m hm, h2 m hm]

private lemma PolyModEq.mul {n : ℕ} {P1 P2 Q1 Q2 : Polynomial ℤ}
    (h1 : PolyModEq n P1 Q1) (h2 : PolyModEq n P2 Q2) : PolyModEq n (P1 * P2) (Q1 * Q2) := by
  intro m hm
  rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
  apply Finset.sum_congr rfl
  intro x hx
  have hx' : x.1 + x.2 = m := by simpa using hx
  rw [h1 x.1 (by omega), h2 x.2 (by omega)]

private lemma PolyModEq.sum {ι : Type*} {n : ℕ} (s : Finset ι) (f g : ι → Polynomial ℤ)
    (h : ∀ i ∈ s, PolyModEq n (f i) (g i)) : PolyModEq n (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  intro m hm
  simp only [Polynomial.finsetSum_coeff]
  exact Finset.sum_congr rfl fun i hi => h i hi m hm

private lemma PolyModEq.prod {ι : Type*} {n : ℕ} (s : Finset ι) (f g : ι → Polynomial ℤ)
    (h : ∀ i ∈ s, PolyModEq n (f i) (g i)) : PolyModEq n (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [PolyModEq.refl]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma polyModEq_X_pow_mul_zero {n d : ℕ} (hd : n ≤ d) (P : Polynomial ℤ) :
    PolyModEq n (Polynomial.X ^ d * P) 0 := by
  intro m hm
  simp [Polynomial.coeff_X_pow_mul', show ¬(d ≤ m) by omega]

private lemma polyModEq_one_sub_X_pow {n d : ℕ} (hd : n ≤ d) :
    PolyModEq n (1 - Polynomial.X ^ d) 1 := by
  intro m hm
  simp [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_X_pow, show m ≠ d by omega]


private lemma integral_cos_int_mul (d : ℤ) :
    ∫ θ in (-Real.pi)..Real.pi, Real.cos ((d : ℝ) * θ) =
      if d = 0 then 2 * Real.pi else 0 := by
  by_cases hd : d = 0
  · subst hd
    simp only [Int.cast_zero, zero_mul, Real.cos_zero, ↓reduceIte,
      intervalIntegral.integral_const, smul_eq_mul, mul_one]
    ring
  · rw [if_neg hd]
    have hdR : (d : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hd
    have hderiv : ∀ x ∈ Set.uIcc (-Real.pi) Real.pi,
        HasDerivAt (fun θ => Real.sin ((d : ℝ) * θ) / (d : ℝ)) (Real.cos ((d : ℝ) * x)) x := by
      intro x _
      have h1 : HasDerivAt (fun θ => (d : ℝ) * θ) (d : ℝ) x := by
        simpa using (hasDerivAt_id x).const_mul (d : ℝ)
      have h2 := (Real.hasDerivAt_sin ((d : ℝ) * x)).comp x h1
      have h3 := h2.div_const (d : ℝ)
      have h4 : Real.cos ((d : ℝ) * x) * (d : ℝ) / (d : ℝ) = Real.cos ((d : ℝ) * x) :=
        mul_div_cancel_right₀ _ hdR
      rwa [h4] at h3
    have hint : IntervalIntegrable (fun θ => Real.cos ((d : ℝ) * θ)) MeasureTheory.volume
        (-Real.pi) Real.pi :=
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have h1 : Real.sin ((d : ℝ) * Real.pi) = 0 := Real.sin_int_mul_pi d
    have h2 : Real.sin ((d : ℝ) * (-Real.pi)) = 0 := by
      rw [mul_neg, Real.sin_neg, h1, neg_zero]
    rw [h1, h2]; ring

/-- Fourier orthogonality for any `P : Polynomial ℤ`, `r > 0`, `m : ℕ`. -/
private lemma poly_coeff_eq_fourier (P : Polynomial ℤ) {r : ℝ} (hr : 0 < r) (m : ℕ) :
    (P.coeff m : ℝ) = (r ^ m)⁻¹ / (2 * Real.pi) *
      ∫ θ in (-Real.pi)..Real.pi,
        (Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) P *
          Complex.exp (-((m : ℂ) * (θ : ℂ) * Complex.I))).re := by
  set N := max (P.natDegree + 1) (m + 1)
  have hpoint : ∀ θ : ℝ,
      (Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) P *
        Complex.exp (-((m : ℂ) * (θ : ℂ) * Complex.I))).re =
      ∑ k ∈ Finset.range N, (P.coeff k : ℝ) * r ^ k *
        Real.cos ((((k : ℤ) - (m : ℤ) : ℤ) : ℝ) * θ) := by
    intro θ
    have haev : Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) P =
        ∑ k ∈ Finset.range N, (P.coeff k : ℂ) * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ k := by
      rw [Polynomial.aeval_eq_sum_range' (show P.natDegree < N by omega)]
      apply Finset.sum_congr rfl; intro k _
      simp [Algebra.smul_def]
    rw [haev, Finset.sum_mul, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [mul_pow, ← Complex.exp_nat_mul]
    have hmul : (P.coeff k : ℂ) * ((r : ℂ) ^ k * Complex.exp ((k : ℂ) * ((θ : ℂ) * Complex.I))) *
          Complex.exp (-((m : ℂ) * (θ : ℂ) * Complex.I)) =
        (((P.coeff k : ℝ) * r ^ k : ℝ) : ℂ) *
          Complex.exp ((((((k : ℤ) - (m : ℤ) : ℤ) : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
      rw [mul_assoc, mul_assoc, ← Complex.exp_add, ← mul_assoc]
      push_cast
      congr 1; congr 1
      ring
    rw [hmul, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  simp_rw [hpoint]
  rw [intervalIntegral.integral_finsetSum]
  · have hterm : ∀ k ∈ Finset.range N,
        (∫ θ in (-Real.pi)..Real.pi, (P.coeff k : ℝ) * r ^ k *
          Real.cos ((((k : ℤ) - (m : ℤ) : ℤ) : ℝ) * θ)) =
        if k = m then (P.coeff m : ℝ) * r ^ m * (2 * Real.pi) else 0 := by
      intro k _
      rw [intervalIntegral.integral_const_mul, integral_cos_int_mul]
      by_cases hkm : k = m
      · subst hkm; simp
      · have hne : (k : ℤ) - (m : ℤ) ≠ 0 := by omega
        rw [if_neg hne, if_neg hkm, mul_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.range N) m,
        if_pos (Finset.mem_range.mpr (by omega))]
    have hrm : r ^ m ≠ 0 := pow_ne_zero m hr.ne'
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
    field_simp [hrm, hpi]
  · intro k _
    exact (continuous_const.mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _

/-- Saddle-point helper functions `hFn`, `wFn`, `fSaddle`, `gSaddle`, `LSaddle`, `Xp`. -/
private noncomputable def hFn (x : ℝ) : ℝ := (x + 2 * x ^ 2) / (1 + x + x ^ 2)

private noncomputable def wFn (x : ℝ) : ℝ := (1 + 4 * x + x ^ 2) / (1 + x + x ^ 2) ^ 2

private noncomputable def fSaddle (n : ℕ) (r : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 2 (n - 1), (k : ℝ) * hFn (r ^ k)

private noncomputable def gSaddle (n : ℕ) (r : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 2 (n - 1), (k : ℝ) ^ 2 * r ^ k * wFn (r ^ k)

private noncomputable def LSaddle (n : ℕ) (r : ℝ) : ℝ := (1 - r ^ n) / (1 - r)

private noncomputable def Xp (n p : ℕ) (r : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 2 (n - 1), (k : ℝ) ^ p * r ^ k

private lemma one_add_x_add_sq_pos {x : ℝ} (hx : 0 ≤ x) : 0 < 1 + x + x ^ 2 := by nlinarith

private lemma hFn_le {x : ℝ} (hx : 0 ≤ x) : hFn x ≤ (29 / 25 : ℝ) * x := by
  unfold hFn
  rw [div_le_iff₀ (one_add_x_add_sq_pos hx)]
  have hsq : 0 ≤ (29 * x - 21 / 2) ^ 2 + 23 / 4 := by positivity
  nlinarith

private lemma wFn_ge {x : ℝ} (hx : 0 ≤ x) : 1 - x ^ 2 / 3 ≤ wFn x := by
  unfold wFn
  rw [le_div_iff₀ (pow_pos (one_add_x_add_sq_pos hx) 2)]
  have h1 : 0 ≤ x * (1 - x) ^ 2 * (6 + 7 * x + 4 * x ^ 2 + x ^ 3) := by positivity
  nlinarith

private lemma wFn_ge_two_thirds {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : (2 / 3 : ℝ) ≤ wFn x := by
  have h1 := wFn_ge hx0
  have h2 : x ^ 2 ≤ 1 := by nlinarith
  linarith

private lemma wFn_le (x : ℝ) : wFn x ≤ 6 / 5 := by
  unfold wFn
  have hden : 0 < (1 + x + x ^ 2) ^ 2 := by
    have : 0 < 1 + x + x ^ 2 := by nlinarith [sq_nonneg (x + 1 / 2)]
    positivity
  rw [div_le_iff₀ hden]
  have hsos : 6 * (1 + x + x ^ 2) ^ 2 - 5 * (1 + 4 * x + x ^ 2) =
      (1 - 4 * x - (3 / 2 : ℝ) * x ^ 2) ^ 2 + (15 / 4 : ℝ) * x ^ 4 := by ring
  have hnn : 0 ≤ (1 - 4 * x - (3 / 2 : ℝ) * x ^ 2) ^ 2 + (15 / 4 : ℝ) * x ^ 4 := by positivity
  linarith

private lemma mul_wFn_le {x : ℝ} (hx : 0 ≤ x) : x * wFn x ≤ 2 / 3 := by
  unfold wFn
  have hden : 0 < (1 + x + x ^ 2) ^ 2 := pow_pos (one_add_x_add_sq_pos hx) 2
  rw [mul_div_assoc', div_le_iff₀ hden]
  have hid : 2 * (1 + x + x ^ 2) ^ 2 - 3 * (x * (1 + 4 * x + x ^ 2)) =
      (1 - x) ^ 2 * (2 * x ^ 2 + 5 * x + 2) := by ring
  have hnn : 0 ≤ (1 - x) ^ 2 * (2 * x ^ 2 + 5 * x + 2) := by positivity
  linarith

private lemma sum_k_mul_pow_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ k ∈ Finset.range N, (k : ℝ) * r ^ k ≤ r / (1 - r) ^ 2 := by
  have h1r : 0 < 1 - r := by linarith
  rw [le_div_iff₀ (pow_pos h1r 2)]
  have hid : ∀ M : ℕ, (∑ k ∈ Finset.range M, (k : ℝ) * r ^ k) * (1 - r) ^ 2 =
      r * (1 - r ^ M) - (M : ℝ) * r ^ M * (1 - r) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, add_mul, ih]
      push_cast
      rw [pow_succ]
      ring
  rw [hid N]
  have h1 : 0 ≤ r ^ (N + 1) := pow_nonneg hr0 (N + 1)
  have h2 : 0 ≤ (N : ℝ) * r ^ N * (1 - r) := by positivity
  have h3 : r * (1 - r ^ N) = r - r ^ (N + 1) := by rw [pow_succ]; ring
  linarith

private lemma fSaddle_le {n : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    fSaddle n r ≤ (29 / 25 : ℝ) * r / (1 - r) ^ 2 := by
  unfold fSaddle
  calc ∑ k ∈ Finset.Icc 2 (n - 1), (k : ℝ) * hFn (r ^ k)
      ≤ ∑ k ∈ Finset.Icc 2 (n - 1), (k : ℝ) * ((29 / 25 : ℝ) * r ^ k) := by
        apply Finset.sum_le_sum; intro k _
        exact mul_le_mul_of_nonneg_left (hFn_le (pow_nonneg hr0 k)) (Nat.cast_nonneg k)
    _ = (29 / 25 : ℝ) * ∑ k ∈ Finset.Icc 2 (n - 1), (k : ℝ) * r ^ k := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
    _ ≤ (29 / 25 : ℝ) * ∑ k ∈ Finset.range n, (k : ℝ) * r ^ k := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro k hk; simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega
        · intro k _ _; positivity
    _ ≤ (29 / 25 : ℝ) * (r / (1 - r) ^ 2) :=
        mul_le_mul_of_nonneg_left (sum_k_mul_pow_le hr0 hr1 n) (by norm_num)
    _ = (29 / 25 : ℝ) * r / (1 - r) ^ 2 := by ring

private lemma radius_lower_bound {n m : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hm : 0 < m)
    (hf : (m : ℝ) ≤ fSaddle n r) :
    1 - r < Real.sqrt ((29 / 25 : ℝ) / m) := by
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h1r : 0 < 1 - r := by linarith
  have hle := le_trans hf (fSaddle_le hr0 hr1)
  have hlt : (m : ℝ) < (29 / 25 : ℝ) / (1 - r) ^ 2 := by
    have : (29 / 25 : ℝ) * r / (1 - r) ^ 2 < (29 / 25 : ℝ) / (1 - r) ^ 2 := by
      apply div_lt_div_of_pos_right _ (pow_pos h1r 2)
      linarith
    linarith
  have hsq : (1 - r) ^ 2 < (29 / 25 : ℝ) / m := by
    rw [lt_div_iff₀ (pow_pos h1r 2)] at hlt
    rw [lt_div_iff₀ hmR]
    linarith
  calc 1 - r = Real.sqrt ((1 - r) ^ 2) := (Real.sqrt_sq h1r.le).symm
    _ < Real.sqrt ((29 / 25 : ℝ) / m) := Real.sqrt_lt_sqrt (sq_nonneg _) hsq

private lemma fSaddle_zero (n : ℕ) : fSaddle n 0 = 0 := by
  unfold fSaddle hFn
  apply Finset.sum_eq_zero; intro k hk
  simp only [Finset.mem_Icc] at hk
  rw [zero_pow (by omega : k ≠ 0)]; simp

private lemma fSaddle_one {n : ℕ} (hn : 2 ≤ n) :
    fSaddle n 1 = (((n ^ 2 - n - 2) / 2 : ℕ) : ℝ) := by
  unfold fSaddle hFn
  have hsum : ∑ k ∈ Finset.Icc 2 (n - 1), (k : ℝ) * ((1 ^ k + 2 * (1 ^ k) ^ 2) / (1 + 1 ^ k + (1 ^ k) ^ 2)) =
      ∑ k ∈ Finset.Icc 2 (n - 1), (k : ℝ) := by
    apply Finset.sum_congr rfl; intro k _; norm_num
  rw [hsum]
  have hnat : ∑ k ∈ Finset.Icc 2 (n - 1), k = (n ^ 2 - n - 2) / 2 := by
    have hsplit : Finset.range n = insert 0 (insert 1 (Finset.Icc 2 (n - 1))) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    have hsum_range := Finset.sum_range_id n
    rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)] at hsum_range
    have hmul : n * (n - 1) = n ^ 2 - n := by
      zify [show 1 ≤ n by omega, show n ≤ n ^ 2 by nlinarith]; ring
    rw [hmul] at hsum_range
    have hge : 2 ≤ n ^ 2 - n := by
      have : n + 2 ≤ n ^ 2 := by nlinarith
      omega
    omega
  rw [← hnat, Nat.cast_sum]

private lemma fSaddle_continuousOn (n : ℕ) : ContinuousOn (fSaddle n) (Set.Icc 0 1) := by
  unfold fSaddle hFn
  apply continuousOn_finsetSum; intro k _
  apply ContinuousOn.mul continuousOn_const
  apply ContinuousOn.div
  · exact ((continuous_pow k).add (continuous_const.mul ((continuous_pow k).pow 2))).continuousOn
  · exact ((continuous_const.add (continuous_pow k)).add ((continuous_pow k).pow 2)).continuousOn
  · intro r hr; exact (one_add_x_add_sq_pos (pow_nonneg hr.1 k)).ne'


private lemma LSaddle_eq_sum {n : ℕ} {r : ℝ} (hr : r ≠ 1) :
    LSaddle n r = ∑ k ∈ Finset.range n, r ^ k := by
  unfold LSaddle
  rw [geom_sum_eq hr]
  have hne : r - 1 ≠ 0 := sub_ne_zero.mpr hr
  have hne' : 1 - r ≠ 0 := sub_ne_zero.mpr hr.symm
  field_simp [hne, hne']; ring

private lemma LSaddle_ge_of_r_ge {n : ℕ} {r : ℝ} (hn : 101 ≤ n) (hr0 : (95183 / 100000 : ℝ) ≤ r)
    (hr1 : r < 1) : (206 / 10 : ℝ) ≤ LSaddle n r := by
  rw [LSaddle_eq_sum hr1.ne]
  have hsub : Finset.range 101 ⊆ Finset.range n := Finset.range_mono hn
  have hge1 : ∑ k ∈ Finset.range 101, (95183 / 100000 : ℝ) ^ k ≤ ∑ k ∈ Finset.range n, r ^ k := by
    calc ∑ k ∈ Finset.range 101, (95183 / 100000 : ℝ) ^ k
        ≤ ∑ k ∈ Finset.range 101, r ^ k :=
          Finset.sum_le_sum fun k _ => pow_le_pow_left₀ (by norm_num) hr0 k
      _ ≤ ∑ k ∈ Finset.range n, r ^ k :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => pow_nonneg (by linarith) k
  have hgeom : ∑ k ∈ Finset.range 101, (95183 / 100000 : ℝ) ^ k =
      (1 - (95183 / 100000 : ℝ) ^ 101) / (1 - 95183 / 100000) := by
    rw [geom_sum_eq (by norm_num)]; ring
  have hpow : (95183 / 100000 : ℝ) ^ 101 ≤ 1 / 140 := by
    have h10 : (95183 / 100000 : ℝ) ^ 10 ≤ 611 / 1000 := by norm_num
    have h100 : (95183 / 100000 : ℝ) ^ 100 ≤ (611 / 1000 : ℝ) ^ 10 := by
      rw [show (100 : ℕ) = 10 * 10 by norm_num, pow_mul]
      exact pow_le_pow_left₀ (by positivity) h10 10
    have h101 : (95183 / 100000 : ℝ) ^ 101 ≤ (611 / 1000 : ℝ) ^ 10 * (95183 / 100000) := by
      rw [pow_succ]; exact mul_le_mul_of_nonneg_right h100 (by norm_num)
    have hfin : (611 / 1000 : ℝ) ^ 10 * (95183 / 100000) ≤ 1 / 140 := by norm_num
    linarith
  have hval : (206 / 10 : ℝ) ≤ (1 - (95183 / 100000 : ℝ) ^ 101) / (1 - 95183 / 100000) := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1 - 95183 / 100000)]
    linarith
  linarith

private lemma gSaddle_le_n3 {n : ℕ} {r : ℝ} (hr0 : 0 ≤ r) :
    gSaddle n r ≤ (2 / 9 : ℝ) * (n : ℝ) ^ 3 := by
  unfold gSaddle
  have h1 : ∑ k ∈ Finset.Icc 2 (n - 1), (k : ℝ) ^ 2 * r ^ k * wFn (r ^ k) ≤
      (2 / 3 : ℝ) * ∑ k ∈ Finset.range n, (k : ℝ) ^ 2 := by
    calc ∑ k ∈ Finset.Icc 2 (n - 1), (k : ℝ) ^ 2 * r ^ k * wFn (r ^ k)
        ≤ ∑ k ∈ Finset.Icc 2 (n - 1), (2 / 3 : ℝ) * (k : ℝ) ^ 2 := by
          apply Finset.sum_le_sum; intro k _
          have hw := mul_wFn_le (pow_nonneg hr0 k)
          nlinarith [sq_nonneg (k : ℝ)]
      _ = (2 / 3 : ℝ) * ∑ k ∈ Finset.Icc 2 (n - 1), (k : ℝ) ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ (2 / 3 : ℝ) * ∑ k ∈ Finset.range n, (k : ℝ) ^ 2 := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro k hk; simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega
          · intro k _ _; positivity
  have hsq : ∑ k ∈ Finset.range n, (k : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 / 3 := by
    have h6 : 6 * ∑ k ∈ Finset.range n, (k : ℝ) ^ 2 ≤ 2 * (n : ℝ) ^ 3 := by
      clear h1
      induction n with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, mul_add]
        push_cast
        have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        nlinarith
    linarith
  linarith

private lemma geom_sum_tail_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (m : ℕ) :
    ∑ i ∈ Finset.range m, q ^ i ≤ 1 / (1 - q) := by
  rw [geom_sum_eq hq1.ne]
  have h1 : q ^ m - 1 ≥ -1 := by linarith [pow_nonneg hq0 m]
  rw [show (q ^ m - 1) / (q - 1) = (1 - q ^ m) / (1 - q) by
    have : q - 1 ≠ 0 := by linarith
    have : 1 - q ≠ 0 := by linarith
    field_simp; ring]
  exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hq0 m]) (by linarith)

private lemma tildeE_case1_le_three_tildeD {n j : ℕ} {r : ℝ} (hle : 6 * j + 2 ≤ n)
    (hr0 : 0 < r) (hr1 : r < 1) :
    tildeE n j r ≤ 3 * tildeD n j r := by
  unfold tildeE tildeD
  rw [if_neg (by omega : 3 * j + 1 ≠ n), if_pos (by omega : 3 * j + 1 < n), if_pos hle,
      if_pos (by omega : 3 * j + 1 < n), if_pos hle]
  have hreg : ∀ k : ℕ, k ≠ 0 → 1 - (r ^ 3) ^ k ≠ 0 := by
    intro k hk; linarith [pow_lt_one₀ (pow_nonneg hr0.le 3) (pow_lt_one₀ hr0.le hr1 (by omega)) hk]
  rw [qFC_aeval (r ^ 3) hreg j, ← pow_mul]
  have hfac : (1 - r ^ 3) / (1 - r ^ (3 * (3 * j + 1))) * ((1 - r ^ (6 * j + 1)) / (1 - r)) ≤ 3 := by
    have h1mr : 0 < 1 - r := by linarith
    have h1r3 : (1 - r ^ 3) / (1 - r) = 1 + r + r ^ 2 := by
      have : 1 - r ^ 3 = (1 - r) * (1 + r + r ^ 2) := by ring
      rw [this, mul_div_cancel_left₀ _ h1mr.ne']
    have hden_pos : 0 < 1 - r ^ (3 * (3 * j + 1)) := by
      linarith [pow_lt_one₀ hr0.le hr1 (by omega : 3 * (3 * j + 1) ≠ 0)]
    have hnum_le : 1 - r ^ (6 * j + 1) ≤ 1 - r ^ (3 * (3 * j + 1)) := by
      linarith [pow_le_pow_of_le_one hr0.le hr1.le (by omega : 6 * j + 1 ≤ 3 * (3 * j + 1))]
    have hrat : (1 - r ^ (6 * j + 1)) / (1 - r ^ (3 * (3 * j + 1))) ≤ 1 :=
      (div_le_one hden_pos).mpr hnum_le
    have hrew : (1 - r ^ 3) / (1 - r ^ (3 * (3 * j + 1))) * ((1 - r ^ (6 * j + 1)) / (1 - r)) =
        ((1 - r ^ 3) / (1 - r)) * ((1 - r ^ (6 * j + 1)) / (1 - r ^ (3 * (3 * j + 1)))) := by ring
    rw [hrew, h1r3]
    have h3 : 1 + r + r ^ 2 ≤ 3 := by nlinarith
    have hnn : 0 ≤ (1 - r ^ (6 * j + 1)) / (1 - r ^ (3 * (3 * j + 1))) :=
      div_nonneg (by linarith [pow_le_one₀ hr0.le hr1.le (n := 6 * j + 1)]) hden_pos.le
    nlinarith
  have hqb_nn : 0 ≤ Polynomial.aeval (r ^ 3) (qBinom (3 * j + 1) j) := by
    rw [Polynomial.aeval_eq_sum_range]; simp only [zsmul_eq_mul]
    exact Finset.sum_nonneg fun i _ =>
      mul_nonneg (by exact_mod_cast qBinom_coeff_nonneg _ _ i) (pow_nonneg (pow_nonneg hr0.le 3) i)
  have hrest_nn : 0 ≤ r ^ (3 * j ^ 2 + 3 * j) *
      (∏ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1), (1 + r ^ k + r ^ (2 * k))) *
      Polynomial.aeval (r ^ 3) (qBinom (3 * j + 1) j) *
      (∏ k ∈ Finset.Icc (n - 3 * j) (n - j - 1), (1 + r ^ (3 * k))) :=
    mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hr0.le _)
      (Finset.prod_nonneg fun _ _ => by positivity)) hqb_nn)
      (Finset.prod_nonneg fun _ _ => by positivity)
  have hmul := mul_le_mul_of_nonneg_left hfac hrest_nn
  linarith


private lemma two_pi_eq_sqrt_mul {g : ℝ} (hg : 0 < g) :
    2 * Real.pi = Real.sqrt (2 * Real.pi * g) * Real.sqrt (2 * Real.pi / g) := by
  rw [← Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi * g)]
  have : 2 * Real.pi * g * (2 * Real.pi / g) = (2 * Real.pi) ^ 2 := by field_simp [hg.ne']
  rw [this, Real.sqrt_sq (by positivity)]


-- ---- Section 4H: Short-Head Non-Negativity (`k ≤ 460`, `n ≥ 501`) and Final Assembly ----

private lemma poly_coeff_mul_nonneg {P Q : Polynomial ℤ}
    (hP : ∀ k, 0 ≤ P.coeff k) (hQ : ∀ k, 0 ≤ Q.coeff k) (k : ℕ) :
    0 ≤ (P * Q).coeff k := by
  rw [Polynomial.coeff_mul]
  exact Finset.sum_nonneg fun x _ => mul_nonneg (hP x.1) (hQ x.2)

private lemma poly_coeff_prod_nonneg {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℤ)
    (hf : ∀ i ∈ s, ∀ k, 0 ≤ (f i).coeff k) (k : ℕ) :
    0 ≤ (∏ i ∈ s, f i).coeff k := by
  classical
  induction s using Finset.induction generalizing k with
  | empty => simp [Polynomial.coeff_one]; split_ifs <;> norm_num
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact poly_coeff_mul_nonneg (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)) k

private lemma poly_coeff_X_pow_nonneg (d k : ℕ) :
    0 ≤ ((Polynomial.X : Polynomial ℤ) ^ d).coeff k := by
  rw [Polynomial.coeff_X_pow]; split_ifs <;> norm_num

private lemma poly_coeff_cyclo3_nonneg (m k : ℕ) :
    0 ≤ (1 + (Polynomial.X : Polynomial ℤ) ^ m + Polynomial.X ^ (2 * m)).coeff k := by
  simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X_pow]
  split_ifs <;> norm_num

private lemma poly_coeff_comp_X_pow_nonneg {P : Polynomial ℤ} (hP : ∀ k, 0 ≤ P.coeff k) (d k : ℕ) :
    0 ≤ (P.comp ((Polynomial.X : Polynomial ℤ) ^ d)).coeff k := by
  rw [Polynomial.comp_eq_sum_left]
  simp only [Polynomial.sum_def, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, ← pow_mul,
    Polynomial.coeff_X_pow]
  exact Finset.sum_nonneg fun i _ => by
    split_ifs
    · exact mul_nonneg (hP i) (by norm_num)
    · simp

private lemma polyD_head_nonneg_500 {n k : ℕ} (hn : 501 ≤ n) (hk : k ≤ 460) :
    0 ≤ (polyD n).coeff k := by
  unfold polyD
  rw [Polynomial.finsetSum_coeff]
  apply Finset.sum_nonneg
  intro j _
  by_cases hj : 12 ≤ j
  · have hzero : PolyModEq 461 (polyD_j n j) 0 := by
      unfold polyD_j
      split_ifs with h1 h2
      · rw [mul_assoc, mul_assoc]
        exact polyModEq_X_pow_mul_zero (by nlinarith) _
      · rw [mul_assoc, mul_assoc]
        exact polyModEq_X_pow_mul_zero (by nlinarith) _
      · exact PolyModEq.refl 461 0
    rw [hzero k (by omega), Polynomial.coeff_zero]
  · have hmod : PolyModEq 461 (polyD_j n j)
        (Polynomial.X ^ (3 * j ^ 2 + 3 * j) *
          (∏ m ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1), (1 + Polynomial.X ^ m + Polynomial.X ^ (2 * m))) *
          (qBinom (3 * j + 1) j).comp (Polynomial.X ^ 3)) := by
      unfold polyD_j
      rw [if_pos (by omega : 3 * j + 1 < n), if_pos (by omega : 6 * j + 2 ≤ n)]
      have htail : PolyModEq 461 (∏ m ∈ Finset.Icc (n - 3 * j) (n - j - 1), (1 - (Polynomial.X : Polynomial ℤ) ^ (3 * m))) 1 := by
        have h1 : (1 : Polynomial ℤ) = ∏ _m ∈ Finset.Icc (n - 3 * j) (n - j - 1), (1 : Polynomial ℤ) := by simp
        conv_rhs => rw [h1]
        exact PolyModEq.prod _ _ _ fun m hm => polyModEq_one_sub_X_pow (by simp only [Finset.mem_Icc] at hm; omega)
      simpa only [mul_one] using (PolyModEq.refl 461 _).mul htail
    rw [hmod k (by omega)]
    exact poly_coeff_mul_nonneg
      (poly_coeff_mul_nonneg (poly_coeff_X_pow_nonneg _)
        (poly_coeff_prod_nonneg _ _ fun m _ => poly_coeff_cyclo3_nonneg m))
      (poly_coeff_comp_X_pow_nonneg (qBinom_coeff_nonneg _ _) 3) k

-- Proved-sound 64-bit SWAR certificate for `polyF_head_nonneg_500` (`501 ≤ n`, `k ≤ 460`)

private def fHeadMask : ℕ := (1 <<< (64 * 461)) - 1

private def fHeadStep192 (a : ℕ) (prev : List ℕ) : List ℕ :=
  (List.range 12).map fun b =>
    match b with
    | 0 => 1
    | b' + 1 => (prev.getD (b' + 1) 0 + (prev.getD b' 0 <<< (192 * (a - b')))) &&& fHeadMask

private def fHeadRow192 : ℕ → List ℕ
  | 0 => 1 :: List.replicate 11 0
  | a + 1 => fHeadStep192 a (fHeadRow192 a)

private def fHeadMulC3 (E i : ℕ) : ℕ :=
  (E + (E <<< (64 * i)) + (E <<< (128 * i))) &&& fHeadMask

private def fHeadMulQNegGo (E j : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc &&& fHeadMask
  | t + 1, acc =>
      fHeadMulQNegGo E j t (acc + (E <<< (64 * (3 * t + 1))) + (E <<< (64 * (3 * j + 3 * t + 2))))

private def fHeadWeight : ℕ → ℕ
  | 1 => 500 | 2 => 250 | 3 => 100 | 4 => 60 | 5 => 30
  | 6 => 16  | 7 => 5   | 8 => 1   | 9 => 1  | 10 => 1 | 11 => 1 | _ => 0

private def checkFHeadGo (bias : ℕ) : ℕ → ℕ → List ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | rem + 1, j, row3j, L =>
      let row3j1 := fHeadStep192 (3 * j) row3j
      let L' := if j == 0 then L else fHeadMulC3 (fHeadMulC3 (fHeadMulC3 L (3 * j - 1)) (3 * j)) (3 * j + 1)
      let ok :=
        if j == 0 then true
        else
          let A := row3j1.getD j 0
          let B := row3j.getD (j - 1) 0
          let C := ((B <<< 192) + (B <<< (192 * (j + 1))) + (B <<< (192 * (2 * j + 1)))) &&& fHeadMask
          let qfc := A - C
          let R := (fHeadMulQNegGo qfc j j 0 <<< (64 * (3 * j * j + 6 * j))) &&& fHeadMask
          (((fHeadWeight j * L' + bias - 1000 * R) &&& bias) == bias)
      if !ok then false
      else
        let row3j2 := fHeadStep192 (3 * j + 1) row3j1
        let row3j3 := fHeadStep192 (3 * j + 2) row3j2
        checkFHeadGo bias rem (j + 1) row3j3 L'

private def checkFHead461 : Bool :=
  checkFHeadGo (repN 64 (1 <<< 63) 461) 12 0 (fHeadRow192 0) 1

private lemma checkFHead461_ok : checkFHead461 = true := by decide

private noncomputable def pack461 (P : Polynomial ℤ) : ℕ :=
  ∑ k ∈ Finset.range 461, (P.coeff k).toNat * 2 ^ (64 * k)

private noncomputable def polyLHead (j : ℕ) : Polynomial ℤ :=
  ∏ i ∈ Finset.Icc 2 (3 * j + 1), (1 + (Polynomial.X : Polynomial ℤ) ^ i + Polynomial.X ^ (2 * i))

private noncomputable def cycloQPos (j : ℕ) : Polynomial ℤ :=
  ∑ t ∈ Finset.range (2 * j + 1), (Polynomial.X : Polynomial ℤ) ^ (3 * t)

private noncomputable def cycloQNeg (j : ℕ) : Polynomial ℤ :=
  (∑ t ∈ Finset.range j, (Polynomial.X : Polynomial ℤ) ^ (3 * t + 1)) +
  (∑ t ∈ Finset.range j, (Polynomial.X : Polynomial ℤ) ^ (3 * j + 3 * t + 2))

private lemma cycloQ_eq_sub (j : ℕ) : cycloQ j = cycloQPos j - cycloQNeg j := by
  unfold cycloQ cycloQPos cycloQNeg; ring

private lemma cycloQPos_coeff_nonneg (j k : ℕ) : 0 ≤ (cycloQPos j).coeff k := by
  unfold cycloQPos; rw [Polynomial.finsetSum_coeff]
  exact Finset.sum_nonneg fun t _ => poly_coeff_X_pow_nonneg _ _

private lemma cycloQNeg_coeff_nonneg (j k : ℕ) : 0 ≤ (cycloQNeg j).coeff k := by
  unfold cycloQNeg; rw [Polynomial.coeff_add, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
  exact add_nonneg (Finset.sum_nonneg fun t _ => poly_coeff_X_pow_nonneg _ _)
    (Finset.sum_nonneg fun t _ => poly_coeff_X_pow_nonneg _ _)

private lemma polyLHead_coeff_nonneg (j k : ℕ) : 0 ≤ (polyLHead j).coeff k :=
  poly_coeff_prod_nonneg _ _ (fun i _ => poly_coeff_cyclo3_nonneg i) k

private lemma coeff_le_eval_one {P : Polynomial ℤ} (hP : ∀ k, 0 ≤ P.coeff k) (k : ℕ) :
    P.coeff k ≤ P.eval 1 := by
  rw [Polynomial.eval_eq_sum_range' (n := max (P.natDegree + 1) (k + 1)) (by omega)]
  simp only [one_pow, mul_one]
  exact Finset.single_le_sum (fun i _ => hP i) (Finset.mem_range.mpr (by omega))

private lemma polyLHead_eval_one (j : ℕ) : (polyLHead j).eval 1 = 3 ^ (3 * j) := by
  unfold polyLHead
  rw [Polynomial.eval_prod]
  have h1 : ∀ i ∈ Finset.Icc 2 (3 * j + 1),
      Polynomial.eval 1 (1 + (Polynomial.X : Polynomial ℤ) ^ i + Polynomial.X ^ (2 * i)) = 3 := by
    intro i _; simp
  rw [Finset.prod_congr rfl h1, Finset.prod_const]
  congr 1; simp only [Nat.card_Icc]; omega

private lemma pack461_add (P Q : Polynomial ℤ) (hP : ∀ k, 0 ≤ P.coeff k) (hQ : ∀ k, 0 ≤ Q.coeff k) :
    pack461 (P + Q) = pack461 P + pack461 Q := by
  unfold pack461; rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by rw [Polynomial.coeff_add, Int.toNat_add (hP k) (hQ k), add_mul]

private lemma pack461_nsmul (c : ℕ) (P : Polynomial ℤ) (hP : ∀ k, 0 ≤ P.coeff k) :
    pack461 (Polynomial.C (c : ℤ) * P) = c * pack461 P := by
  unfold pack461; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by
    rw [Polynomial.coeff_C_mul, ← mul_assoc]; congr 1
    have h1 := hP k
    have hc : (0 : ℤ) ≤ (c : ℤ) := Nat.cast_nonneg c
    zify [Int.toNat_of_nonneg (mul_nonneg hc h1), Int.toNat_of_nonneg h1]

private lemma pack461_mod_eq (P : Polynomial ℤ) (hb : ∀ k < 461, (P.coeff k).toNat < 2 ^ 64) :
    pack461 P &&& fHeadMask = pack461 P := by
  unfold fHeadMask; rw [land_pow_two_sub_one]
  exact Nat.mod_eq_of_lt (packed_lt 64 461 (fun k => (P.coeff k).toNat) hb)

private lemma pack461_X_pow_mul_mod (P : Polynomial ℤ) (s : ℕ) :
    (pack461 P <<< (64 * s)) % 2 ^ (64 * 461) = pack461 (Polynomial.X ^ s * P) % 2 ^ (64 * 461) := by
  rw [shiftLeft_eq_mul_pow]; unfold pack461; rw [Finset.sum_mul]
  have hsp : Finset.range 461 = Finset.range (461 - s) ∪ Finset.Ico (461 - s) 461 := by
    ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdj : Disjoint (Finset.range (461 - s)) (Finset.Ico (461 - s) 461) := by
    rw [Finset.disjoint_left]; intro i h1 h2; simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
  conv_lhs => rw [hsp, Finset.sum_union hdj]
  have hhi : 2 ^ (64 * 461) ∣ ∑ k ∈ Finset.Ico (461 - s) 461, (P.coeff k).toNat * 2 ^ (64 * k) * 2 ^ (64 * s) := by
    apply Finset.dvd_sum; intro k hk; simp only [Finset.mem_Ico] at hk
    rw [mul_assoc, ← pow_add]; exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 (by omega)) _
  obtain ⟨q, hq⟩ := hhi
  rw [hq, add_comm, Nat.mul_add_mod]
  refine congrArg (· % 2 ^ (64 * 461)) ?_
  by_cases hs : s ≤ 461
  · have hsp2 : Finset.range 461 = Finset.range s ∪ Finset.Ico s 461 := by
      ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdj2 : Disjoint (Finset.range s) (Finset.Ico s 461) := by
      rw [Finset.disjoint_left]; intro i h1 h2; simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
    rw [hsp2, Finset.sum_union hdj2]
    have h0 : ∑ m ∈ Finset.range s, ((Polynomial.X ^ s * P).coeff m).toNat * 2 ^ (64 * m) = 0 := by
      apply Finset.sum_eq_zero; intro m hm; simp only [Finset.mem_range] at hm
      simp [Polynomial.coeff_X_pow_mul', show ¬(s ≤ m) by omega]
    rw [h0, zero_add]
    apply Finset.sum_bij (fun k _ => k + s)
    · intro k hk; simp only [Finset.mem_range, Finset.mem_Ico] at hk ⊢; omega
    · intro k1 _ k2 _ h; omega
    · intro m hm; simp only [Finset.mem_Ico] at hm; exact ⟨m - s, Finset.mem_range.mpr (by omega), by omega⟩
    · intro k _; simp only [Polynomial.coeff_X_pow_mul', show s ≤ k + s by omega, ↓reduceIte, Nat.add_sub_cancel]
      rw [mul_assoc, ← pow_add, ← mul_add]
  · have h0L : 461 - s = 0 := by omega
    rw [h0L, Finset.range_zero, Finset.sum_empty]
    symm; apply Finset.sum_eq_zero; intro m hm; simp only [Finset.mem_range] at hm
    simp [Polynomial.coeff_X_pow_mul', show ¬(s ≤ m) by omega]

private lemma pack461_add_shift_mask (P Q : Polynomial ℤ) (s : ℕ)
    (hP : ∀ k, 0 ≤ P.coeff k) (hQ : ∀ k, 0 ≤ Q.coeff k)
    (hPQ : ∀ k < 461, ((P + Polynomial.X ^ s * Q).coeff k).toNat < 2 ^ 64) :
    (pack461 P + (pack461 Q <<< (64 * s))) &&& fHeadMask = pack461 (P + Polynomial.X ^ s * Q) := by
  unfold fHeadMask; rw [land_pow_two_sub_one, Nat.add_mod, pack461_X_pow_mul_mod, ← Nat.add_mod]
  have hXQ : ∀ k, 0 ≤ (Polynomial.X ^ s * Q).coeff k :=
    poly_coeff_mul_nonneg (poly_coeff_X_pow_nonneg s) hQ
  rw [← pack461_add P (Polynomial.X ^ s * Q) hP hXQ]
  exact Nat.mod_eq_of_lt (packed_lt 64 461 _ hPQ)

private lemma fHeadRow192_eq (a : ℕ) (ha : a ≤ 34) :
    ∀ b < 12, (fHeadRow192 a).getD b 0 = pack461 ((qBinom a b).comp (Polynomial.X ^ 3)) := by
  induction a with
  | zero =>
    intro b hb
    cases b with
    | zero =>
      simp only [fHeadRow192, List.getD, List.getElem?_cons_zero, Option.getD_some, qBinom,
        Polynomial.one_comp, pack461]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro k _ hk; simp [Polynomial.coeff_one, hk]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    | succ b =>
      simp only [fHeadRow192, List.getD, List.getElem?_cons_succ, qBinom, Polynomial.zero_comp,
        pack461, Polynomial.coeff_zero, Int.toNat_zero, zero_mul, Finset.sum_const_zero]
      have hrep : (List.replicate 11 (0 : ℕ))[b]? = some 0 := by
        rw [List.getElem?_replicate, if_pos (by omega)]
      rw [hrep]; rfl
  | succ a ih =>
    intro b hb
    cases b with
    | zero =>
      have hget : (fHeadRow192 (a + 1)).getD 0 0 = 1 := by
        simp only [fHeadRow192, fHeadStep192, List.getD, List.getElem?_map,
          List.getElem?_eq_getElem (by simp : 0 < (List.range 12).length),
          List.getElem_range, Option.map_some, Option.getD_some]
      rw [hget, qBinom_zero_right, Polynomial.one_comp, pack461]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro k _ hk; simp [Polynomial.coeff_one, hk]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    | succ b' =>
      have hget : (fHeadRow192 (a + 1)).getD (b' + 1) 0 =
          ((fHeadRow192 a).getD (b' + 1) 0 + ((fHeadRow192 a).getD b' 0 <<< (192 * (a - b')))) &&& fHeadMask := by
        simp only [fHeadRow192, fHeadStep192, List.getD, List.getElem?_map,
          List.getElem?_eq_getElem (by simp; omega : b' + 1 < (List.range 12).length),
          List.getElem_range, Option.map_some, Option.getD_some]
      rw [hget, ih (by omega) (b' + 1) hb, ih (by omega) b' (by omega)]
      have hcomp : (qBinom (a + 1) (b' + 1)).comp ((Polynomial.X : Polynomial ℤ) ^ 3) =
          (qBinom a (b' + 1)).comp (Polynomial.X ^ 3) +
            Polynomial.X ^ (3 * (a - b')) * (qBinom a b').comp (Polynomial.X ^ 3) := by
        simp only [qBinom, Polynomial.add_comp, Polynomial.mul_comp, Polynomial.pow_comp,
          Polynomial.X_comp, ← pow_mul]
      rw [hcomp, show 192 * (a - b') = 64 * (3 * (a - b')) by ring]
      apply pack461_add_shift_mask
      · exact poly_coeff_comp_X_pow_nonneg (qBinom_coeff_nonneg _ _) 3
      · exact poly_coeff_comp_X_pow_nonneg (qBinom_coeff_nonneg _ _) 3
      · intro k _
        rw [← hcomp]
        have h1 := coeff_le_eval_one (poly_coeff_comp_X_pow_nonneg (qBinom_coeff_nonneg (a + 1) (b' + 1)) 3) k
        have hev : ((qBinom (a + 1) (b' + 1)).comp ((Polynomial.X : Polynomial ℤ) ^ 3)).eval 1 =
            (qBinom (a + 1) (b' + 1)).eval 1 := by simp [Polynomial.eval_comp]
        rw [hev] at h1
        have h2 := qBinom_eval_one_le (a + 1) (b' + 1)
        have h3 : (2 : ℤ) ^ (a + 1) < (2 : ℤ) ^ 64 := by
          have : (2 : ℤ) ^ (a + 1) ≤ 2 ^ 34 := pow_le_pow_right₀ (by norm_num) (by omega)
          norm_num at this ⊢; linarith
        omega

private lemma fHeadMulC3_eq (P : Polynomial ℤ) (i : ℕ) (hP : ∀ k, 0 ≤ P.coeff k)
    (hbound : ∀ k < 461, ((P * (1 + Polynomial.X ^ i + Polynomial.X ^ (2 * i))).coeff k).toNat < 2 ^ 64) :
    fHeadMulC3 (pack461 P) i = pack461 (P * (1 + Polynomial.X ^ i + Polynomial.X ^ (2 * i))) := by
  unfold fHeadMulC3 fHeadMask
  have hmod3 : ∀ a b c m : ℕ, (a + b + c) % m = (a % m + b % m + c % m) % m := fun a b c m => by
    rw [Nat.add_mod (a + b), Nat.add_mod a, Nat.add_mod (a % m + b % m), Nat.mod_mod]
  rw [land_pow_two_sub_one, hmod3,
      pack461_X_pow_mul_mod P i, show 128 * i = 64 * (2 * i) by ring, pack461_X_pow_mul_mod P (2 * i),
      ← hmod3]
  have h1 : ∀ k, 0 ≤ (Polynomial.X ^ i * P).coeff k :=
    poly_coeff_mul_nonneg (poly_coeff_X_pow_nonneg i) hP
  have h2 : ∀ k, 0 ≤ (Polynomial.X ^ (2 * i) * P).coeff k :=
    poly_coeff_mul_nonneg (poly_coeff_X_pow_nonneg (2 * i)) hP
  rw [← pack461_add P (Polynomial.X ^ i * P) hP h1,
      ← pack461_add _ (Polynomial.X ^ (2 * i) * P) (fun k => by rw [Polynomial.coeff_add]; exact add_nonneg (hP k) (h1 k)) h2]
  have hrew : P + Polynomial.X ^ i * P + Polynomial.X ^ (2 * i) * P =
      P * (1 + Polynomial.X ^ i + Polynomial.X ^ (2 * i)) := by ring
  rw [hrew]
  exact Nat.mod_eq_of_lt (packed_lt 64 461 _ hbound)

private lemma fHeadMulQNegGo_eq (P : Polynomial ℤ) (j m : ℕ) (acc : ℕ)
    (hP : ∀ k, 0 ≤ P.coeff k) :
    fHeadMulQNegGo (pack461 P) j m acc =
      (acc + pack461 (P * ((∑ t ∈ Finset.range m, (Polynomial.X : Polynomial ℤ) ^ (3 * t + 1)) +
        (∑ t ∈ Finset.range m, (Polynomial.X : Polynomial ℤ) ^ (3 * j + 3 * t + 2))))) % 2 ^ (64 * 461) := by
  induction m generalizing acc with
  | zero =>
    unfold fHeadMulQNegGo fHeadMask
    simp only [land_pow_two_sub_one, Finset.range_zero, Finset.sum_empty, add_zero, mul_zero,
      pack461, Polynomial.coeff_zero, Int.toNat_zero, zero_mul, Finset.sum_const_zero]
  | succ m ih =>
    unfold fHeadMulQNegGo
    rw [ih]
    have hX1 : ∀ k, 0 ≤ (Polynomial.X ^ (3 * m + 1) * P).coeff k :=
      poly_coeff_mul_nonneg (poly_coeff_X_pow_nonneg (3 * m + 1)) hP
    have hX2 : ∀ k, 0 ≤ (Polynomial.X ^ (3 * j + 3 * m + 2) * P).coeff k :=
      poly_coeff_mul_nonneg (poly_coeff_X_pow_nonneg (3 * j + 3 * m + 2)) hP
    have hS : ∀ k, 0 ≤ (P * ((∑ t ∈ Finset.range m, (Polynomial.X : Polynomial ℤ) ^ (3 * t + 1)) +
        (∑ t ∈ Finset.range m, (Polynomial.X : Polynomial ℤ) ^ (3 * j + 3 * t + 2)))).coeff k :=
      poly_coeff_mul_nonneg hP (fun k => by
        rw [Polynomial.coeff_add, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
        exact add_nonneg (Finset.sum_nonneg fun _ _ => poly_coeff_X_pow_nonneg _ _)
          (Finset.sum_nonneg fun _ _ => poly_coeff_X_pow_nonneg _ _))
    have hstep : P * ((∑ t ∈ Finset.range (m + 1), (Polynomial.X : Polynomial ℤ) ^ (3 * t + 1)) +
        (∑ t ∈ Finset.range (m + 1), (Polynomial.X : Polynomial ℤ) ^ (3 * j + 3 * t + 2))) =
        Polynomial.X ^ (3 * m + 1) * P + Polynomial.X ^ (3 * j + 3 * m + 2) * P +
        P * ((∑ t ∈ Finset.range m, (Polynomial.X : Polynomial ℤ) ^ (3 * t + 1)) +
          (∑ t ∈ Finset.range m, (Polynomial.X : Polynomial ℤ) ^ (3 * j + 3 * t + 2))) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ]; ring
    rw [hstep, pack461_add _ _ (fun k => by rw [Polynomial.coeff_add]; exact add_nonneg (hX1 k) (hX2 k)) hS,
        pack461_add _ _ hX1 hX2]
    have hmod4 : ∀ a b c d m : ℕ, (a + b + c + d) % m = (a % m + b % m + c % m + d % m) % m := fun a b c d m => by
      rw [Nat.add_mod (a + b + c), Nat.add_mod (a + b), Nat.add_mod a,
          Nat.add_mod (a % m + b % m + c % m), Nat.add_mod (a % m + b % m), Nat.mod_mod, Nat.mod_mod]
    rw [hmod4, pack461_X_pow_mul_mod P (3 * m + 1), pack461_X_pow_mul_mod P (3 * j + 3 * m + 2), ← hmod4]
    rw [Nat.add_assoc acc, Nat.add_assoc acc]

private lemma swar461_ge_of_bias (f g : ℕ → ℕ)
    (hf : ∀ k < 461, f k < 2 ^ 63) (hg : ∀ k < 461, g k < 2 ^ 63)
    (hchk : ((((∑ k ∈ Finset.range 461, f k * 2 ^ (64 * k)) + repN 64 (1 <<< 63) 461 -
        (∑ k ∈ Finset.range 461, g k * 2 ^ (64 * k))) &&& repN 64 (1 <<< 63) 461) ==
        repN 64 (1 <<< 63) 461) = true) :
    ∀ k < 461, g k ≤ f k := by
  have hbias : repN 64 (1 <<< 63) 461 = ∑ k ∈ Finset.range 461, 2 ^ 63 * 2 ^ (64 * k) := by
    rw [repN_eq 64 (1 <<< 63) 461 (by norm_num)]
    simp [shiftLeft_eq_mul_pow]
  have hsum_ge : ∑ k ∈ Finset.range 461, g k * 2 ^ (64 * k) ≤
      (∑ k ∈ Finset.range 461, f k * 2 ^ (64 * k)) + repN 64 (1 <<< 63) 461 := by
    rw [hbias, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro k hk; simp only [Finset.mem_range] at hk
    rw [← add_mul]; exact Nat.mul_le_mul_right _ (by have := hg k hk; omega)
  have hdiff_eq : (∑ k ∈ Finset.range 461, f k * 2 ^ (64 * k)) + repN 64 (1 <<< 63) 461 -
      (∑ k ∈ Finset.range 461, g k * 2 ^ (64 * k)) =
      ∑ k ∈ Finset.range 461, (f k + 2 ^ 63 - g k) * 2 ^ (64 * k) := by
    rw [Nat.sub_eq_iff_eq_add hsum_ge, hbias, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro k hk; simp only [Finset.mem_range] at hk
    rw [← add_mul, ← add_mul]; congr 1; have := hg k hk; omega
  have heq : (((∑ k ∈ Finset.range 461, f k * 2 ^ (64 * k)) + repN 64 (1 <<< 63) 461 -
      (∑ k ∈ Finset.range 461, g k * 2 ^ (64 * k))) &&& repN 64 (1 <<< 63) 461) =
      repN 64 (1 <<< 63) 461 := beq_iff_eq.mp hchk
  intro k hk
  have hbit := congrArg (fun x => x.testBit (64 * k + 63)) heq
  rw [Nat.testBit_and, hdiff_eq, hbias,
      packed_testBit 64 461 (fun i => f i + 2 ^ 63 - g i)
        (fun i hi => by have := hf i hi; have := hg i hi; omega) k 63 hk (by omega),
      packed_testBit 64 461 (fun _ => 2 ^ 63) (fun _ _ => by norm_num) k 63 hk (by omega)] at hbit
  have h63 : (2 ^ 63 : ℕ).testBit 63 = true := by decide
  rw [h63, Bool.and_true] at hbit
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at hbit
  have hlt2 : (f k + 2 ^ 63 - g k) / 2 ^ 63 < 2 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    have := hf k hk; have := hg k hk; omega
  have hdiv1 : (f k + 2 ^ 63 - g k) / 2 ^ 63 = 1 := by omega
  have hge63 : 2 ^ 63 ≤ f k + 2 ^ 63 - g k := by
    have := Nat.div_add_mod (f k + 2 ^ 63 - g k) (2 ^ 63)
    omega
  have := hg k hk; omega

private lemma checkFHeadGo_sound (rem j : ℕ) (hj : j + rem ≤ 12)
    (h : checkFHeadGo (repN 64 (1 <<< 63) 461) rem j (fHeadRow192 (3 * j)) (pack461 (polyLHead (j - 1))) = true) :
    ∀ j' : ℕ, max 1 j ≤ j' → j' < j + rem → ∀ k < 461,
      1000 * (Polynomial.X ^ (3 * j' ^ 2 + 6 * j') * (qFC j').comp (Polynomial.X ^ 3) * cycloQNeg j').coeff k ≤
        (fHeadWeight j' : ℤ) * (polyLHead j').coeff k := by
  induction rem generalizing j with
  | zero => intro j' h1 h2; omega
  | succ rem ih =>
    unfold checkFHeadGo at h
    dsimp only at h
    have hrow1 : fHeadStep192 (3 * j) (fHeadRow192 (3 * j)) = fHeadRow192 (3 * j + 1) := rfl
    have hrow2 : fHeadStep192 (3 * j + 1) (fHeadRow192 (3 * j + 1)) = fHeadRow192 (3 * j + 2) := rfl
    have hrow3 : fHeadStep192 (3 * j + 2) (fHeadRow192 (3 * j + 2)) = fHeadRow192 (3 * (j + 1)) := by
      have : 3 * j + 2 + 1 = 3 * (j + 1) := by omega
      rw [← this]; rfl
    by_cases hj0 : j = 0
    · subst hj0
      simp only [beq_self_eq_true, ↓reduceIte, Bool.not_true, Bool.false_eq_true,
        Nat.zero_sub, mul_zero, zero_add] at h
      change checkFHeadGo (repN 64 (1 <<< 63) 461) rem 1 (fHeadRow192 (3 * 1)) (pack461 (polyLHead (1 - 1))) = true at h
      have hih := ih 1 (by omega) h
      intro j' h1 h2 k hk
      exact hih j' (by omega) (by omega) k hk
    · have hj_ge1 : 1 ≤ j := by omega
      have hjb : (j == 0) = false := beq_false_of_ne hj0
      simp only [hjb, Bool.false_eq_true, ↓reduceIte] at h
      rw [hrow1, hrow2, hrow3] at h
      have hLj_eq : polyLHead j = polyLHead (j - 1) *
          (1 + Polynomial.X ^ (3 * j - 1) + Polynomial.X ^ (2 * (3 * j - 1))) *
          (1 + Polynomial.X ^ (3 * j) + Polynomial.X ^ (2 * (3 * j))) *
          (1 + Polynomial.X ^ (3 * j + 1) + Polynomial.X ^ (2 * (3 * j + 1))) := by
        unfold polyLHead
        have hI : Finset.Icc 2 (3 * j + 1) =
            insert (3 * j + 1) (insert (3 * j) (insert (3 * j - 1) (Finset.Icc 2 (3 * (j - 1) + 1)))) := by
          ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hI, Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
            Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
            Finset.prod_insert (by simp only [Finset.mem_Icc]; omega)]
        ring
      have hL_step : fHeadMulC3 (fHeadMulC3 (fHeadMulC3 (pack461 (polyLHead (j - 1))) (3 * j - 1)) (3 * j)) (3 * j + 1) =
          pack461 (polyLHead j) := by
        have h3_lt : ∀ m ≤ 33, (3 : ℤ) ^ m < 2 ^ 64 := fun m hm => by
          have : (3 : ℤ) ^ m ≤ 3 ^ 33 := pow_le_pow_right₀ (by norm_num) hm
          norm_num at this ⊢; linarith
        have hL1 := fHeadMulC3_eq (polyLHead (j - 1)) (3 * j - 1) (polyLHead_coeff_nonneg _) (fun k _ => by
          have hnn := poly_coeff_mul_nonneg (polyLHead_coeff_nonneg (j - 1)) (poly_coeff_cyclo3_nonneg (3 * j - 1))
          have h1 := coeff_le_eval_one hnn k
          rw [Polynomial.eval_mul, polyLHead_eval_one] at h1
          have h2 : Polynomial.eval 1 (1 + (Polynomial.X : Polynomial ℤ) ^ (3 * j - 1) + Polynomial.X ^ (2 * (3 * j - 1))) = 3 := by simp
          rw [h2, ← pow_succ] at h1
          have h3 := h3_lt (3 * (j - 1) + 1) (by omega)
          omega)
        have hL2 := fHeadMulC3_eq _ (3 * j)
          (poly_coeff_mul_nonneg (polyLHead_coeff_nonneg (j - 1)) (poly_coeff_cyclo3_nonneg (3 * j - 1))) (fun k _ => by
          have hnn := poly_coeff_mul_nonneg
            (poly_coeff_mul_nonneg (polyLHead_coeff_nonneg (j - 1)) (poly_coeff_cyclo3_nonneg (3 * j - 1)))
            (poly_coeff_cyclo3_nonneg (3 * j))
          have h1 := coeff_le_eval_one hnn k
          rw [Polynomial.eval_mul, Polynomial.eval_mul, polyLHead_eval_one] at h1
          have h2a : Polynomial.eval 1 (1 + (Polynomial.X : Polynomial ℤ) ^ (3 * j - 1) + Polynomial.X ^ (2 * (3 * j - 1))) = 3 := by simp
          have h2b : Polynomial.eval 1 (1 + (Polynomial.X : Polynomial ℤ) ^ (3 * j) + Polynomial.X ^ (2 * (3 * j))) = 3 := by simp
          have hpow : (3 : ℤ) ^ (3 * (j - 1)) * 3 * 3 = 3 ^ (3 * (j - 1) + 2) := by
            rw [mul_assoc, show (3 : ℤ) * 3 = 3 ^ 2 by norm_num, ← pow_add]
          rw [h2a, h2b, hpow] at h1
          have h3 := h3_lt (3 * (j - 1) + 2) (by omega)
          omega)
        have hL3 := fHeadMulC3_eq _ (3 * j + 1)
          (poly_coeff_mul_nonneg
            (poly_coeff_mul_nonneg (polyLHead_coeff_nonneg (j - 1)) (poly_coeff_cyclo3_nonneg (3 * j - 1)))
            (poly_coeff_cyclo3_nonneg (3 * j))) (fun k _ => by
          rw [← hLj_eq]
          have h1 := coeff_le_eval_one (polyLHead_coeff_nonneg j) k
          rw [polyLHead_eval_one] at h1
          have h3 := h3_lt (3 * j) (by omega)
          omega)
        rw [hL1, hL2, hL3, ← hLj_eq]
      rw [hL_step] at h
      cases hok_true : (((fHeadWeight j * pack461 (polyLHead j) + repN 64 (1 <<< 63) 461 -
          1000 * ((fHeadMulQNegGo ((fHeadRow192 (3 * j + 1)).getD j 0 -
            ((((fHeadRow192 (3 * j)).getD (j - 1) 0 <<< 192) +
              ((fHeadRow192 (3 * j)).getD (j - 1) 0 <<< (192 * (j + 1))) +
              ((fHeadRow192 (3 * j)).getD (j - 1) 0 <<< (192 * (2 * j + 1)))) &&& fHeadMask))
            j j 0 <<< (64 * (3 * j * j + 6 * j))) &&& fHeadMask)) &&&
          repN 64 (1 <<< 63) 461) == repN 64 (1 <<< 63) 461)
      · rw [hok_true] at h; simp at h
      · rw [hok_true] at h
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        have hih := ih (j + 1) (by omega) (by simpa [Nat.add_sub_cancel] using h)
        intro j' hj1 hj2 k hk
        by_cases heq : j' = j
        · subst j'
          have hA : (fHeadRow192 (3 * j + 1)).getD j 0 = pack461 ((qBinom (3 * j + 1) j).comp (Polynomial.X ^ 3)) :=
            fHeadRow192_eq (3 * j + 1) (by omega) j (by omega)
          have hB : (fHeadRow192 (3 * j)).getD (j - 1) 0 = pack461 ((qBinom (3 * j) (j - 1)).comp (Polynomial.X ^ 3)) :=
            fHeadRow192_eq (3 * j) (by omega) (j - 1) (by omega)
          set P_B : Polynomial ℤ := (qBinom (3 * j) (j - 1)).comp (Polynomial.X ^ 3)
          set P_C : Polynomial ℤ := (Polynomial.X ^ 3 + Polynomial.X ^ (3 * (j + 1)) + Polynomial.X ^ (3 * (2 * j + 1))) * P_B
          have hPB_nn : ∀ m, 0 ≤ P_B.coeff m := poly_coeff_comp_X_pow_nonneg (qBinom_coeff_nonneg _ _) 3
          have hPC_nn : ∀ m, 0 ≤ P_C.coeff m :=
            poly_coeff_mul_nonneg (fun m => by
              simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow]; split_ifs <;> norm_num) hPB_nn
          have hqFC_comp : (qFC j).comp (Polynomial.X ^ 3) =
              (qBinom (3 * j + 1) j).comp (Polynomial.X ^ 3) - P_C := by
            obtain ⟨j0, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
            simp only [qFC, Nat.succ_eq_add_one, Nat.add_sub_cancel, Polynomial.sub_comp, Polynomial.mul_comp,
              Polynomial.add_comp, Polynomial.pow_comp, Polynomial.X_comp, Polynomial.one_comp, ← pow_mul, P_C, P_B]
            have he1 : (Polynomial.X : Polynomial ℤ) ^ 3 * (1 + Polynomial.X ^ (3 * (j0 + 1)) +
                Polynomial.X ^ (3 * (2 * (j0 + 1)))) =
                Polynomial.X ^ 3 + Polynomial.X ^ (3 * (j0 + 1 + 1)) +
                Polynomial.X ^ (3 * (2 * (j0 + 1) + 1)) := by
              rw [mul_add, mul_add, mul_one, ← pow_add, ← pow_add,
                show 3 + 3 * (j0 + 1) = 3 * (j0 + 1 + 1) by ring,
                show 3 + 3 * (2 * (j0 + 1)) = 3 * (2 * (j0 + 1) + 1) by ring]
            rw [he1]
          have hqFC_nn : ∀ m, 0 ≤ ((qFC j).comp (Polynomial.X ^ 3)).coeff m :=
            poly_coeff_comp_X_pow_nonneg (qFC_coeff_nonneg_of_le_20 (by omega)) 3
          have hC_eq : (((pack461 P_B <<< 192) + (pack461 P_B <<< (192 * (j + 1))) +
              (pack461 P_B <<< (192 * (2 * j + 1)))) &&& fHeadMask) = pack461 P_C := by
            unfold fHeadMask
            have hmod3 : ∀ a b c m : ℕ, (a + b + c) % m = (a % m + b % m + c % m) % m := fun a b c m => by
              rw [Nat.add_mod (a + b), Nat.add_mod a, Nat.add_mod (a % m + b % m), Nat.mod_mod]
            rw [land_pow_two_sub_one,
                show (192 : ℕ) = 64 * 3 by norm_num,
                show 192 * (j + 1) = 64 * (3 * (j + 1)) by ring,
                show 192 * (2 * j + 1) = 64 * (3 * (2 * j + 1)) by ring,
                hmod3,
                pack461_X_pow_mul_mod P_B 3, pack461_X_pow_mul_mod P_B (3 * (j + 1)),
                pack461_X_pow_mul_mod P_B (3 * (2 * j + 1)), ← hmod3]
            have hX1 : ∀ m, 0 ≤ (Polynomial.X ^ 3 * P_B).coeff m :=
              poly_coeff_mul_nonneg (poly_coeff_X_pow_nonneg 3) hPB_nn
            have hX2 : ∀ m, 0 ≤ (Polynomial.X ^ (3 * (j + 1)) * P_B).coeff m :=
              poly_coeff_mul_nonneg (poly_coeff_X_pow_nonneg (3 * (j + 1))) hPB_nn
            have hX3 : ∀ m, 0 ≤ (Polynomial.X ^ (3 * (2 * j + 1)) * P_B).coeff m :=
              poly_coeff_mul_nonneg (poly_coeff_X_pow_nonneg (3 * (2 * j + 1))) hPB_nn
            rw [← pack461_add _ _ hX1 hX2,
                ← pack461_add _ _ (fun m => by rw [Polynomial.coeff_add]; exact add_nonneg (hX1 m) (hX2 m)) hX3]
            have hrew : Polynomial.X ^ 3 * P_B + Polynomial.X ^ (3 * (j + 1)) * P_B +
                Polynomial.X ^ (3 * (2 * j + 1)) * P_B = P_C := by dsimp only [P_C]; ring
            rw [hrew]
            exact Nat.mod_eq_of_lt (packed_lt 64 461 _ fun m _ => by
              have h1 := coeff_le_eval_one hPC_nn m
              have hev : P_C.eval 1 = 3 * (qBinom (3 * j) (j - 1)).eval 1 := by
                dsimp only [P_C, P_B]; simp [Polynomial.eval_comp]
              rw [hev] at h1
              have h2 := qBinom_eval_one_le (3 * j) (j - 1)
              have h3 : (2 : ℤ) ^ (3 * j) ≤ 2 ^ 33 := pow_le_pow_right₀ (by norm_num) (by omega)
              norm_num at h3; omega)
          have hqfc_pack : pack461 ((qBinom (3 * j + 1) j).comp (Polynomial.X ^ 3)) - pack461 P_C =
              pack461 ((qFC j).comp (Polynomial.X ^ 3)) := by
            have hadd : (qBinom (3 * j + 1) j).comp (Polynomial.X ^ 3) =
                (qFC j).comp (Polynomial.X ^ 3) + P_C := by rw [hqFC_comp]; ring
            rw [hadd, pack461_add _ _ hqFC_nn hPC_nn, Nat.add_sub_cancel]
          set P_R : Polynomial ℤ := Polynomial.X ^ (3 * j ^ 2 + 6 * j) * (qFC j).comp (Polynomial.X ^ 3) * cycloQNeg j
          have hPR_nn : ∀ m, 0 ≤ P_R.coeff m :=
            poly_coeff_mul_nonneg (poly_coeff_mul_nonneg (poly_coeff_X_pow_nonneg _) hqFC_nn) (cycloQNeg_coeff_nonneg j)
          have hPR_eval : P_R.eval 1 ≤ (2 * j : ℤ) * 2 ^ (3 * j + 1) := by
            have hev1 : P_R.eval 1 = ((qFC j).eval 1) * (2 * j : ℤ) := by
              dsimp only [P_R, cycloQNeg]
              simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, one_pow, one_mul,
                Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_finsetSum, Finset.sum_const,
                Finset.card_range, nsmul_eq_mul, mul_one]
              push_cast; ring
            have hqfc_ev : (qFC j).eval 1 ≤ (qBinom (3 * j + 1) j).eval 1 := by
              have hsub : (qBinom (3 * j + 1) j).eval 1 - (qFC j).eval 1 =
                  3 * (qBinom (3 * j) (j - 1)).eval 1 := by
                obtain ⟨j0, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
                simp only [qFC, Nat.succ_eq_add_one, Nat.add_sub_cancel, Polynomial.eval_sub, Polynomial.eval_mul,
                  Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, one_pow]
                ring
              have hnn : 0 ≤ (qBinom (3 * j) (j - 1)).eval 1 := by
                rw [Polynomial.eval_eq_sum_range]; simp only [one_pow, mul_one]
                exact Finset.sum_nonneg fun _ _ => qBinom_coeff_nonneg _ _ _
              linarith
            have hqb_ev := qBinom_eval_one_le (3 * j + 1) j
            nlinarith [show (0 : ℤ) ≤ (2 * j : ℤ) by positivity]
          have hR_eq : ((fHeadMulQNegGo (pack461 ((qFC j).comp (Polynomial.X ^ 3))) j j 0 <<<
              (64 * (3 * j * j + 6 * j))) &&& fHeadMask) = pack461 P_R := by
            rw [fHeadMulQNegGo_eq _ j j 0 hqFC_nn, zero_add]
            have hmod_qn : pack461 ((qFC j).comp (Polynomial.X ^ 3) * cycloQNeg j) % 2 ^ (64 * 461) =
                pack461 ((qFC j).comp (Polynomial.X ^ 3) * cycloQNeg j) := by
              apply Nat.mod_eq_of_lt (packed_lt 64 461 _ fun m _ => ?_)
              have hnn := poly_coeff_mul_nonneg hqFC_nn (cycloQNeg_coeff_nonneg j)
              have h1 := coeff_le_eval_one hnn m
              have h2 : ((qFC j).comp (Polynomial.X ^ 3) * cycloQNeg j).eval 1 = P_R.eval 1 := by
                dsimp only [P_R]; simp [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
              rw [h2] at h1
              have h3 : (2 * j : ℤ) * 2 ^ (3 * j + 1) ≤ 22 * 2 ^ 34 := by
                have ha : (2 * j : ℤ) ≤ 22 := by omega
                have hb : (2 : ℤ) ^ (3 * j + 1) ≤ 2 ^ 34 := pow_le_pow_right₀ (by norm_num) (by omega)
                nlinarith [show (0 : ℤ) ≤ 2 ^ (3 * j + 1) by positivity]
              norm_num at h3; omega
            change ((pack461 ((qFC j).comp (Polynomial.X ^ 3) * cycloQNeg j) % 2 ^ (64 * 461)) <<<
                (64 * (3 * j * j + 6 * j))) &&& fHeadMask = pack461 P_R
            rw [hmod_qn, show 3 * j * j + 6 * j = 3 * j ^ 2 + 6 * j by ring]
            unfold fHeadMask; rw [land_pow_two_sub_one, pack461_X_pow_mul_mod]
            have hrew : Polynomial.X ^ (3 * j ^ 2 + 6 * j) * ((qFC j).comp (Polynomial.X ^ 3) * cycloQNeg j) = P_R := by
              dsimp only [P_R]; ring
            rw [hrew]
            exact Nat.mod_eq_of_lt (packed_lt 64 461 _ fun m _ => by
              have h1 := coeff_le_eval_one hPR_nn m
              have h3 : (2 * j : ℤ) * 2 ^ (3 * j + 1) ≤ 22 * 2 ^ 34 := by
                have ha : (2 * j : ℤ) ≤ 22 := by omega
                have hb : (2 : ℤ) ^ (3 * j + 1) ≤ 2 ^ 34 := pow_le_pow_right₀ (by norm_num) (by omega)
                nlinarith [show (0 : ℤ) ≤ 2 ^ (3 * j + 1) by positivity]
              norm_num at h3; omega)
          rw [hA, hB, hC_eq, hqfc_pack, hR_eq] at hok_true
          have hf_eq : fHeadWeight j * pack461 (polyLHead j) =
              ∑ m ∈ Finset.range 461, (fHeadWeight j * ((polyLHead j).coeff m).toNat) * 2 ^ (64 * m) := by
            unfold pack461; rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun m _ => by ring
          have hg_eq : 1000 * pack461 P_R =
              ∑ m ∈ Finset.range 461, (1000 * (P_R.coeff m).toNat) * 2 ^ (64 * m) := by
            unfold pack461; rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun m _ => by ring
          rw [hf_eq, hg_eq] at hok_true
          have hge := swar461_ge_of_bias
            (fun m => fHeadWeight j * ((polyLHead j).coeff m).toNat)
            (fun m => 1000 * (P_R.coeff m).toNat)
            (fun m _ => by
              have h1 := coeff_le_eval_one (polyLHead_coeff_nonneg j) m
              rw [polyLHead_eval_one] at h1
              have h2 : fHeadWeight j * 3 ^ (3 * j) < 2 ^ 63 := by
                have hj11 : j ≤ 11 := by omega
                interval_cases j <;> simp [fHeadWeight] <;> norm_num
              have hle : ((polyLHead j).coeff m).toNat ≤ 3 ^ (3 * j) := by
                have hcast : ((polyLHead j).coeff m).toNat ≤ ((3 : ℤ) ^ (3 * j)).toNat :=
                  Int.toNat_le_toNat h1
                have h3eq : ((3 : ℤ) ^ (3 * j)).toNat = 3 ^ (3 * j) := by
                  rw [show (3 : ℤ) ^ (3 * j) = ((3 ^ (3 * j) : ℕ) : ℤ) by push_cast; rfl, Int.toNat_natCast]
                rwa [h3eq] at hcast
              exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hle) h2)
            (fun m _ => by
              have h1 := coeff_le_eval_one hPR_nn m
              have h3 : (2 * j : ℤ) * 2 ^ (3 * j + 1) ≤ 22 * 2 ^ 34 := by
                have ha : (2 * j : ℤ) ≤ 22 := by omega
                have hb : (2 : ℤ) ^ (3 * j + 1) ≤ 2 ^ 34 := pow_le_pow_right₀ (by norm_num) (by omega)
                nlinarith [show (0 : ℤ) ≤ 2 ^ (3 * j + 1) by positivity]
              have hnn := hPR_nn m
              norm_num at h3; omega)
            hok_true k hk
          have hnnL := polyLHead_coeff_nonneg j k
          have hnnR := hPR_nn k
          have hge_z : (1000 * (P_R.coeff k).toNat : ℤ) ≤ (fHeadWeight j * ((polyLHead j).coeff k).toNat : ℤ) := by
            exact_mod_cast hge
          push_cast at hge_z
          rw [Int.toNat_of_nonneg hnnL, Int.toNat_of_nonneg hnnR] at hge_z
          exact hge_z
        · exact hih j' (by omega) (by omega) k hk

private lemma polyF_head_nonneg_500 {n k : ℕ} (hn : 501 ≤ n) (hk : k ≤ 460) :
    0 ≤ (polyF n).coeff k := by
  have hcheck := checkFHeadGo_sound 12 0 (by omega) (by
    have hL0 : polyLHead 0 = 1 := by
      unfold polyLHead; have : Finset.Icc 2 1 = ∅ := by ext x; simp
      rw [this, Finset.prod_empty]
    have hp0 : pack461 (polyLHead 0) = 1 := by
      rw [hL0]; unfold pack461; rw [Finset.sum_eq_single 0]
      · simp
      · intro i _ hi; simp [Polynomial.coeff_one, hi]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    simpa [checkFHead461, hp0] using checkFHead461_ok)
  unfold polyF
  have hsub_12 : Finset.range 12 ⊆ Finset.range ((n - 1) / 3 + 1) := Finset.range_mono (by omega)
  have htrim : (∑ j ∈ Finset.range ((n - 1) / 3 + 1), polyF_j n j).coeff k =
      (∑ j ∈ Finset.range 12, polyF_j n j).coeff k := by
    simp only [Polynomial.finsetSum_coeff]
    symm
    apply Finset.sum_subset hsub_12
    intro j hj1 hj2; simp only [Finset.mem_range] at hj1 hj2
    have hzero : PolyModEq 461 (polyF_j n j) 0 := by
      unfold polyF_j
      split_ifs with heq hlt
      · have hj166 : 166 ≤ j := by omega
        have hsq : 463 ≤ 3 * j ^ 2 := by nlinarith
        exact polyModEq_X_pow_mul_zero (by omega) _
      · unfold polyE_j
        rw [if_neg heq, if_pos hlt]
        split_ifs
        · rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← pow_add]
          rw [mul_assoc, mul_assoc, mul_assoc]
          exact polyModEq_X_pow_mul_zero (by nlinarith) _
        · rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← pow_add]
          rw [mul_assoc, mul_assoc, mul_assoc]
          exact polyModEq_X_pow_mul_zero (by nlinarith) _
      · exact PolyModEq.refl 461 0
    rw [hzero k (by omega), Polynomial.coeff_zero]
  rw [htrim, Finset.sum_range_succ']
  simp only [Polynomial.coeff_add, Polynomial.finsetSum_coeff]
  rw [polyF_j_zero n (by omega)]
  have hP0_nn : ∀ m, 0 ≤ (polyP0 n).coeff m :=
    poly_coeff_prod_nonneg _ _ fun i _ => poly_coeff_cyclo3_nonneg i
  suffices h1000 : 0 ≤ 1000 * ((polyP0 n).coeff k + ∑ j ∈ Finset.Icc 1 11, (polyF_j n j).coeff k) by
    have hbij : ∑ x ∈ Finset.range 11, (polyF_j n (x + 1)).coeff k =
        ∑ j ∈ Finset.Icc 1 11, (polyF_j n j).coeff k := by
      apply Finset.sum_bij (fun x _ => x + 1)
      · intro x hx; simp only [Finset.mem_range, Finset.mem_Icc] at hx ⊢; omega
      · intro a _ b _ h; omega
      · intro j hj; simp only [Finset.mem_Icc] at hj; exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro _ _; rfl
    rw [hbij]; linarith
  have hterm_ge : ∀ j ∈ Finset.Icc 1 11,
      -(fHeadWeight j : ℤ) * (polyP0 n).coeff k ≤ 1000 * (polyF_j n j).coeff k := by
    intro j hj; simp only [Finset.mem_Icc] at hj
    set T : Polynomial ℤ := ∏ m ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1),
      (1 + (Polynomial.X : Polynomial ℤ) ^ m + Polynomial.X ^ (2 * m))
    have hT_nn : ∀ m, 0 ≤ T.coeff m := poly_coeff_prod_nonneg _ _ fun i _ => poly_coeff_cyclo3_nonneg i
    have hP0_mod : PolyModEq 461 (polyP0 n) (polyLHead j * T) := by
      unfold polyP0 polyLHead
      have hsp1 : Finset.Icc 2 (n - 1) =
          (Finset.Icc 2 (3 * j + 1) ∪ Finset.Icc (3 * j + 2) (n - 3 * j - 1)) ∪ Finset.Icc (n - 3 * j) (n - 1) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hd1 : Disjoint (Finset.Icc 2 (3 * j + 1)) (Finset.Icc (3 * j + 2) (n - 3 * j - 1)) := by
        rw [Finset.disjoint_left]; intro m h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
      have hd2 : Disjoint (Finset.Icc 2 (3 * j + 1) ∪ Finset.Icc (3 * j + 2) (n - 3 * j - 1))
          (Finset.Icc (n - 3 * j) (n - 1)) := by
        rw [Finset.disjoint_left]; intro m h1 h2; simp only [Finset.mem_union, Finset.mem_Icc] at h1 h2; omega
      rw [hsp1, Finset.prod_union hd2, Finset.prod_union hd1]
      have htop1 : PolyModEq 461 (∏ m ∈ Finset.Icc (n - 3 * j) (n - 1),
          (1 + (Polynomial.X : Polynomial ℤ) ^ m + Polynomial.X ^ (2 * m))) 1 := by
        have h1 : (1 : Polynomial ℤ) = ∏ _m ∈ Finset.Icc (n - 3 * j) (n - 1), (1 : Polynomial ℤ) := by simp
        conv_rhs => rw [h1]
        exact PolyModEq.prod _ _ _ fun m hm => by
          intro d hd; simp only [Finset.mem_Icc] at hm
          simp [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X_pow,
            show d ≠ m by omega, show d ≠ 2 * m by omega]
      simpa only [mul_one] using (PolyModEq.refl 461 _).mul htop1
    have hFj_mod : PolyModEq 461 (polyF_j n j)
        ((Polynomial.X ^ (3 * j ^ 2 + 6 * j) * (qFC j).comp (Polynomial.X ^ 3) * cycloQPos j -
          Polynomial.X ^ (3 * j ^ 2 + 6 * j) * (qFC j).comp (Polynomial.X ^ 3) * cycloQNeg j) * T) := by
      unfold polyF_j polyE_j
      rw [if_neg (by omega : 3 * j + 1 ≠ n), if_pos (by omega : 3 * j + 1 < n),
          if_neg (by omega : 3 * j + 1 ≠ n), if_pos (by omega : 3 * j + 1 < n),
          if_pos (by omega : 6 * j + 2 ≤ n)]
      have htail : PolyModEq 461 (∏ m ∈ Finset.Icc (n - 3 * j) (n - j - 1),
          (1 - (Polynomial.X : Polynomial ℤ) ^ (3 * m))) 1 := by
        have h1 : (1 : Polynomial ℤ) = ∏ _m ∈ Finset.Icc (n - 3 * j) (n - j - 1), (1 : Polynomial ℤ) := by simp
        conv_rhs => rw [h1]
        exact PolyModEq.prod _ _ _ fun m hm => polyModEq_one_sub_X_pow (by simp only [Finset.mem_Icc] at hm; omega)
      have hrew : Polynomial.X ^ (3 * j) *
          (Polynomial.X ^ (3 * j ^ 2 + 3 * j) * T * (qFC j).comp (Polynomial.X ^ 3) * cycloQ j *
            ∏ m ∈ Finset.Icc (n - 3 * j) (n - j - 1), (1 - (Polynomial.X : Polynomial ℤ) ^ (3 * m))) =
          ((Polynomial.X ^ (3 * j ^ 2 + 6 * j) * (qFC j).comp (Polynomial.X ^ 3) * cycloQPos j -
            Polynomial.X ^ (3 * j ^ 2 + 6 * j) * (qFC j).comp (Polynomial.X ^ 3) * cycloQNeg j) * T) *
            ∏ m ∈ Finset.Icc (n - 3 * j) (n - j - 1), (1 - (Polynomial.X : Polynomial ℤ) ^ (3 * m)) := by
        rw [cycloQ_eq_sub j, show 3 * j ^ 2 + 6 * j = 3 * j + (3 * j ^ 2 + 3 * j) by ring, pow_add]; ring
      rw [hrew]
      simpa only [mul_one] using (PolyModEq.refl 461 _).mul htail
    rw [hP0_mod k (by omega), hFj_mod k (by omega), sub_mul, Polynomial.coeff_sub]
    have hpos_nn : 0 ≤ (Polynomial.X ^ (3 * j ^ 2 + 6 * j) * (qFC j).comp (Polynomial.X ^ 3) * cycloQPos j * T).coeff k :=
      poly_coeff_mul_nonneg (poly_coeff_mul_nonneg
        (poly_coeff_mul_nonneg (poly_coeff_X_pow_nonneg _) (poly_coeff_comp_X_pow_nonneg (qFC_coeff_nonneg_of_le_20 (by omega)) 3))
        (cycloQPos_coeff_nonneg j)) hT_nn k
    have hmul_le : 1000 * (Polynomial.X ^ (3 * j ^ 2 + 6 * j) * (qFC j).comp (Polynomial.X ^ 3) * cycloQNeg j * T).coeff k ≤
        (fHeadWeight j : ℤ) * (polyLHead j * T).coeff k := by
      rw [Polynomial.coeff_mul, Polynomial.coeff_mul, Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_le_sum; intro x hx
      have hx1 : x.1 < 461 := by
        have hxsum : x.1 + x.2 = k := by simpa using hx
        omega
      have h1 := hcheck j (by omega) (by omega) x.1 hx1
      have h2 := hT_nn x.2
      nlinarith only [h1, h2]
    linarith
  have hsum_ge := Finset.sum_le_sum hterm_ge
  rw [← Finset.sum_mul, ← Finset.mul_sum] at hsum_ge
  have hw_sum : (∑ j ∈ Finset.Icc 1 11, -(fHeadWeight j : ℤ)) = -965 := by
    have hI : Finset.Icc 1 11 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11} := by decide
    rw [hI]; simp [fHeadWeight]
  rw [hw_sum] at hsum_ge
  have hP0k := hP0_nn k
  linarith

-- Saddle radius existence for `460 ≤ m < (n^2 - n - 2) / 2`

private lemma fSaddle_r0_le_459 {n : ℕ} (hn : 101 ≤ n) :
    fSaddle n (95183 / 100000 : ℝ) ≤ 459 := by
  set r0 : ℝ := 95183 / 100000
  have hr0_pos : 0 ≤ r0 := by norm_num
  have hr0_lt : r0 < 1 := by norm_num
  have hh_le : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → hFn x ≤ x + x ^ 2 - (3 / 2 : ℝ) * x ^ 3 + (1 / 2 : ℝ) * x ^ 4 := by
    intro x hx0 hx1
    unfold hFn
    rw [div_le_iff₀ (one_add_x_add_sq_pos hx0)]
    have hid : (x + x ^ 2 - (3 / 2 : ℝ) * x ^ 3 + (1 / 2 : ℝ) * x ^ 4) * (1 + x + x ^ 2) - (x + 2 * x ^ 2) =
        (1 / 2 : ℝ) * x ^ 3 * (1 - x) * (1 + x - x ^ 2) := by ring
    have hnn : 0 ≤ (1 / 2 : ℝ) * x ^ 3 * (1 - x) * (1 + x - x ^ 2) := by
      have h1 : 0 ≤ 1 - x := by linarith
      have h2 : 0 ≤ 1 + x - x ^ 2 := by nlinarith
      positivity
    linarith
  have hsum_eq : ∀ (a : ℝ) (M : ℕ), (∑ k ∈ Finset.range M, (k : ℝ) * a ^ k) * (1 - a) ^ 2 =
      a * (1 - a ^ M) - (M : ℝ) * a ^ M * (1 - a) := by
    intro a M
    induction M with
    | zero => simp
    | succ M ih => rw [Finset.sum_range_succ, add_mul, ih]; push_cast; rw [pow_succ]; ring
  have hIcc_eq : ∀ (a : ℝ), ∑ k ∈ Finset.Icc 2 (n - 1), (k : ℝ) * a ^ k =
      (∑ k ∈ Finset.range n, (k : ℝ) * a ^ k) - a := by
    intro a
    have hsp : Finset.range n = insert 0 (insert 1 (Finset.Icc 2 (n - 1))) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsp, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]; simp
  have hpos_ub : ∀ a : ℝ, 0 ≤ a → a < 1 →
      ∑ k ∈ Finset.Icc 2 (n - 1), (k : ℝ) * a ^ k ≤ a / (1 - a) ^ 2 - a := by
    intro a ha0 ha1
    rw [hIcc_eq a]
    linarith [sum_k_mul_pow_le ha0 ha1 n]
  have hneg_lb : (r0 ^ 3) / (1 - r0 ^ 3) ^ 2 - r0 ^ 3 - 1 / 1000 ≤
      ∑ k ∈ Finset.Icc 2 (n - 1), (k : ℝ) * (r0 ^ 3) ^ k := by
    set a : ℝ := r0 ^ 3
    have ha_le : a ≤ 87 / 100 := by dsimp only [a, r0]; norm_num
    have ha0 : 0 ≤ a := by positivity
    have h1a : 0 < 1 - a := by dsimp only [a, r0]; norm_num
    have h_eq : ∑ k ∈ Finset.range n, (k : ℝ) * a ^ k =
        a / (1 - a) ^ 2 - (a ^ (n + 1) + (n : ℝ) * a ^ n * (1 - a)) / (1 - a) ^ 2 := by
      have h1 := hsum_eq a n
      have hne : (1 - a) ^ 2 ≠ 0 := (pow_pos h1a 2).ne'
      rw [← sub_div, eq_div_iff hne]
      have : a * (1 - a ^ n) - (n : ℝ) * a ^ n * (1 - a) =
          a - (a ^ (n + 1) + (n : ℝ) * a ^ n * (1 - a)) := by rw [pow_succ]; ring
      linarith only [h1, this]
    have htail : a ^ (n + 1) + (n : ℝ) * a ^ n * (1 - a) ≤ (1 / 1000 : ℝ) * (1 - a) ^ 2 := by
      have hmono : ∀ t : ℕ, 101 ≤ t → ((t + 1 : ℕ) : ℝ) * (87 / 100 : ℝ) ^ t ≤ 102 * (87 / 100 : ℝ) ^ 101 := by
        intro t ht
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
        clear ht
        induction d with
        | zero => norm_num
        | succ d ih =>
          rw [show 101 + (d + 1) = (101 + d) + 1 by omega, pow_succ]
          have h1 : ((101 + d + 1 + 1 : ℕ) : ℝ) * (87 / 100 : ℝ) ≤ ((101 + d + 1 : ℕ) : ℝ) := by
            push_cast; linarith
          calc ((101 + d + 1 + 1 : ℕ) : ℝ) * ((87 / 100 : ℝ) ^ (101 + d) * (87 / 100 : ℝ))
              = (((101 + d + 1 + 1 : ℕ) : ℝ) * (87 / 100 : ℝ)) * (87 / 100 : ℝ) ^ (101 + d) := by ring
            _ ≤ ((101 + d + 1 : ℕ) : ℝ) * (87 / 100 : ℝ) ^ (101 + d) := mul_le_mul_of_nonneg_right h1 (by positivity)
            _ ≤ 102 * (87 / 100 : ℝ) ^ 101 := ih
      have h1 : a ^ (n + 1) + (n : ℝ) * a ^ n * (1 - a) ≤ (15 / 100 : ℝ) * (((n + 1 : ℕ) : ℝ) * a ^ n) := by
        have hlt1 : a ^ (n + 1) ≤ a ^ n := pow_le_pow_of_le_one ha0 (by dsimp only [a, r0]; norm_num) (by omega)
        have h1m : 1 - a ≤ 14 / 100 := by dsimp only [a, r0]; norm_num
        have hn_r : (101 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have han_nn : 0 ≤ a ^ n := pow_nonneg ha0 n
        have hn_nn : (0 : ℝ) ≤ (n : ℝ) * a ^ n := by positivity
        have h_term1 : (n : ℝ) * a ^ n * (1 - a) ≤ (14 / 100 : ℝ) * ((n : ℝ) * a ^ n) := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_right h1m hn_nn
        have h_term2 : a ^ n ≤ (1 / 100 : ℝ) * ((n : ℝ) * a ^ n) := by
          have h100 : (100 : ℝ) * a ^ n ≤ (n : ℝ) * a ^ n :=
            mul_le_mul_of_nonneg_right (by linarith only [hn_r]) han_nn
          have hm := mul_le_mul_of_nonneg_left h100 (by norm_num : (0 : ℝ) ≤ 1 / 100)
          have hcancel : (1 / 100 : ℝ) * ((100 : ℝ) * a ^ n) = a ^ n := by ring
          rwa [hcancel] at hm
        calc a ^ (n + 1) + (n : ℝ) * a ^ n * (1 - a)
            ≤ a ^ n + (14 / 100 : ℝ) * ((n : ℝ) * a ^ n) := add_le_add hlt1 h_term1
          _ ≤ (1 / 100 : ℝ) * ((n : ℝ) * a ^ n) + (14 / 100 : ℝ) * ((n : ℝ) * a ^ n) :=
              add_le_add h_term2 (le_refl _)
          _ = (15 / 100 : ℝ) * ((n : ℝ) * a ^ n) := by ring
          _ ≤ (15 / 100 : ℝ) * ((n : ℝ) * a ^ n) + (15 / 100 : ℝ) * a ^ n :=
              le_add_of_nonneg_right (mul_nonneg (by norm_num) han_nn)
          _ = (15 / 100 : ℝ) * (((n + 1 : ℕ) : ℝ) * a ^ n) := by push_cast; ring
      have h2 : ((n + 1 : ℕ) : ℝ) * a ^ n ≤ 102 * (87 / 100 : ℝ) ^ 101 :=
        le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha0 ha_le n) (by positivity)) (hmono n hn)
      have h3 : (15 / 100 : ℝ) * (102 * (87 / 100 : ℝ) ^ 101) ≤ (1 / 1000 : ℝ) * (1 - a) ^ 2 := by
        have h10 : (87 / 100 : ℝ) ^ 10 ≤ 25 / 100 := by norm_num
        have h100 : (87 / 100 : ℝ) ^ 100 ≤ (25 / 100 : ℝ) ^ 10 := by
          rw [show (100 : ℕ) = 10 * 10 by norm_num, pow_mul]
          exact pow_le_pow_left₀ (by positivity) h10 10
        have h101 : (87 / 100 : ℝ) ^ 101 ≤ (25 / 100 : ℝ) ^ 10 * (87 / 100 : ℝ) := by
          rw [pow_succ]; exact mul_le_mul_of_nonneg_right h100 (by norm_num)
        have hnum : (15 / 100 : ℝ) * (102 * ((25 / 100 : ℝ) ^ 10 * (87 / 100 : ℝ))) ≤ (1 / 1000 : ℝ) * (13 / 100 : ℝ) ^ 2 := by norm_num
        have h1a2 : (13 / 100 : ℝ) ^ 2 ≤ (1 - a) ^ 2 := by dsimp only [a, r0]; norm_num
        linarith only [h101, hnum, h1a2]
      linarith only [h1, h2, h3]
    have hdiv : (a ^ (n + 1) + (n : ℝ) * a ^ n * (1 - a)) / (1 - a) ^ 2 ≤ 1 / 1000 :=
      (div_le_iff₀ (pow_pos h1a 2)).mpr htail
    rw [hIcc_eq a, h_eq]; linarith
  unfold fSaddle
  calc ∑ k ∈ Finset.Icc 2 (n - 1), (k : ℝ) * hFn (r0 ^ k)
      ≤ ∑ k ∈ Finset.Icc 2 (n - 1),
          ((k : ℝ) * r0 ^ k + (k : ℝ) * (r0 ^ 2) ^ k - (3 / 2 : ℝ) * ((k : ℝ) * (r0 ^ 3) ^ k) +
            (1 / 2 : ℝ) * ((k : ℝ) * (r0 ^ 4) ^ k)) := by
        apply Finset.sum_le_sum; intro k _
        have h1 := hh_le (r0 ^ k) (pow_nonneg hr0_pos k) (pow_le_one₀ hr0_pos hr0_lt.le)
        have h2 : (r0 ^ k) ^ 2 = (r0 ^ 2) ^ k := by rw [← pow_mul, ← pow_mul, mul_comm]
        have h3 : (r0 ^ k) ^ 3 = (r0 ^ 3) ^ k := by rw [← pow_mul, ← pow_mul, mul_comm]
        have h4 : (r0 ^ k) ^ 4 = (r0 ^ 4) ^ k := by rw [← pow_mul, ← pow_mul, mul_comm]
        rw [h2, h3, h4] at h1
        have hm := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg k)
        linarith
    _ = (∑ k ∈ Finset.Icc 2 (n - 1), (k : ℝ) * r0 ^ k) +
        (∑ k ∈ Finset.Icc 2 (n - 1), (k : ℝ) * (r0 ^ 2) ^ k) -
        (3 / 2 : ℝ) * (∑ k ∈ Finset.Icc 2 (n - 1), (k : ℝ) * (r0 ^ 3) ^ k) +
        (1 / 2 : ℝ) * (∑ k ∈ Finset.Icc 2 (n - 1), (k : ℝ) * (r0 ^ 4) ^ k) := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
    _ ≤ (r0 / (1 - r0) ^ 2 - r0) + (r0 ^ 2 / (1 - r0 ^ 2) ^ 2 - r0 ^ 2) -
        (3 / 2 : ℝ) * (r0 ^ 3 / (1 - r0 ^ 3) ^ 2 - r0 ^ 3 - 1 / 1000) +
        (1 / 2 : ℝ) * (r0 ^ 4 / (1 - r0 ^ 4) ^ 2 - r0 ^ 4) := by
        have hb1 := hpos_ub r0 hr0_pos hr0_lt
        have hb2 := hpos_ub (r0 ^ 2) (by positivity) (by dsimp only [r0]; norm_num)
        have hb4 := hpos_ub (r0 ^ 4) (by positivity) (by dsimp only [r0]; norm_num)
        linarith
    _ ≤ 459 := by dsimp only [r0]; norm_num

private lemma exists_saddle_radius_460 {n m : ℕ} (hn : 101 ≤ n) (hm_lo : 460 ≤ m)
    (hm_hi : m < (n ^ 2 - n - 2) / 2) :
    ∃ r : ℝ, (95183 / 100000 : ℝ) ≤ r ∧ r < 1 ∧ fSaddle n r = m := by
  have hcont : ContinuousOn (fSaddle n) (Set.Icc (95183 / 100000 : ℝ) 1) :=
    (fSaddle_continuousOn n).mono (Set.Icc_subset_Icc_left (by norm_num))
  have hlo : fSaddle n (95183 / 100000 : ℝ) ≤ (m : ℝ) :=
    le_trans (fSaddle_r0_le_459 hn) (by exact_mod_cast (by omega : 459 ≤ m))
  have hhi : (m : ℝ) ≤ fSaddle n 1 := by
    rw [fSaddle_one (by omega)]; exact_mod_cast hm_hi.le
  obtain ⟨r, hr_mem, hfr⟩ := intermediate_value_Icc (by norm_num : (95183 / 100000 : ℝ) ≤ 1) hcont ⟨hlo, hhi⟩
  have hr1 : r < 1 := by
    rcases eq_or_lt_of_le hr_mem.2 with rfl | hlt
    · rw [fSaddle_one (by omega)] at hfr
      have : m = (n ^ 2 - n - 2) / 2 := by exact_mod_cast hfr.symm
      omega
    · exact hlt
  exact ⟨r, hr_mem.1, hr1, hfr⟩

-- Connecting `H1..H4` to strict positivity of the Fourier saddle integrals for `polyD, polyE, polyF`

private lemma norm_polyD_j_tail_le {n j : ℕ} {r θ : ℝ} (hle : 6 * j + 2 ≤ n) (hr0 : 0 < r) (_hr1 : r < 1) :
    let q : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    ‖Polynomial.aeval q (polyD_j n j)‖ ≤
      tildeD n j r * ∏ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1),
        (‖(1 : ℂ) + q ^ k + q ^ (2 * k)‖ / (1 + r ^ k + r ^ (2 * k))) := by
  intro q
  have hq : ‖q‖ = r := by
    dsimp only [q]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  unfold polyD_j tildeD
  rw [if_pos (by omega : 3 * j + 1 < n), if_pos hle, if_pos (by omega : 3 * j + 1 < n), if_pos hle]
  simp only [map_mul, map_pow, map_prod, map_add, map_sub, map_one, Polynomial.aeval_X,
    norm_mul, norm_pow, norm_prod, hq]
  have hqb : ‖Polynomial.aeval q ((qBinom (3 * j + 1) j).comp (Polynomial.X ^ 3))‖ ≤
      Polynomial.aeval (r ^ 3) (qBinom (3 * j + 1) j) := by
    rw [Polynomial.aeval_comp, map_pow, Polynomial.aeval_X]
    have h1 := norm_aeval_poly_le_of_nonneg (qBinom (3 * j + 1) j) (qBinom_coeff_nonneg _ _) (q ^ 3)
    rwa [norm_pow, hq] at h1
  have htail : ∏ k ∈ Finset.Icc (n - 3 * j) (n - j - 1), ‖(1 : ℂ) - q ^ (3 * k)‖ ≤
      ∏ k ∈ Finset.Icc (n - 3 * j) (n - j - 1), (1 + r ^ (3 * k)) := by
    apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
    intro k _; calc ‖(1 : ℂ) - q ^ (3 * k)‖ ≤ ‖(1 : ℂ)‖ + ‖q ^ (3 * k)‖ := norm_sub_le _ _
      _ = 1 + r ^ (3 * k) := by rw [norm_one, norm_pow, hq]
  have hprod_eq : (∏ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1), (1 + r ^ k + r ^ (2 * k))) *
      (∏ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1), (‖(1 : ℂ) + q ^ k + q ^ (2 * k)‖ / (1 + r ^ k + r ^ (2 * k)))) =
      ∏ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1), ‖(1 : ℂ) + q ^ k + q ^ (2 * k)‖ := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl; intro k _
    have hpos : (0 : ℝ) < 1 + r ^ k + r ^ (2 * k) := by positivity
    rw [mul_div_cancel₀ _ hpos.ne']
  have hcomb : ‖Polynomial.aeval q ((qBinom (3 * j + 1) j).comp (Polynomial.X ^ 3))‖ *
      (∏ k ∈ Finset.Icc (n - 3 * j) (n - j - 1), ‖(1 : ℂ) - q ^ (3 * k)‖) ≤
      Polynomial.aeval (r ^ 3) (qBinom (3 * j + 1) j) *
      (∏ k ∈ Finset.Icc (n - 3 * j) (n - j - 1), (1 + r ^ (3 * k))) :=
    mul_le_mul hqb htail (Finset.prod_nonneg fun _ _ => norm_nonneg _) (le_trans (norm_nonneg _) hqb)
  calc r ^ (3 * j ^ 2 + 3 * j) * (∏ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1), ‖(1 : ℂ) + q ^ k + q ^ (2 * k)‖) *
          ‖Polynomial.aeval q ((qBinom (3 * j + 1) j).comp (Polynomial.X ^ 3))‖ *
          (∏ k ∈ Finset.Icc (n - 3 * j) (n - j - 1), ‖(1 : ℂ) - q ^ (3 * k)‖)
      = (r ^ (3 * j ^ 2 + 3 * j) * ∏ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1), ‖(1 : ℂ) + q ^ k + q ^ (2 * k)‖) *
          (‖Polynomial.aeval q ((qBinom (3 * j + 1) j).comp (Polynomial.X ^ 3))‖ *
            ∏ k ∈ Finset.Icc (n - 3 * j) (n - j - 1), ‖(1 : ℂ) - q ^ (3 * k)‖) := by ring
    _ ≤ (r ^ (3 * j ^ 2 + 3 * j) * ∏ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1), ‖(1 : ℂ) + q ^ k + q ^ (2 * k)‖) *
          (Polynomial.aeval (r ^ 3) (qBinom (3 * j + 1) j) *
            ∏ k ∈ Finset.Icc (n - 3 * j) (n - j - 1), (1 + r ^ (3 * k))) :=
          mul_le_mul_of_nonneg_left hcomb
            (mul_nonneg (pow_nonneg hr0.le _) (Finset.prod_nonneg fun _ _ => norm_nonneg _))
    _ = _ := by rw [← hprod_eq]; ring

private lemma norm_polyE_j_tail_le {n j : ℕ} {r θ : ℝ} (hj : j ≤ 20) (hle : 6 * j + 2 ≤ n)
    (hr0 : 0 < r) (hr1 : r < 1) :
    let q : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    ‖Polynomial.aeval q (polyE_j n j)‖ ≤
      tildeE n j r * ∏ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1),
        (‖(1 : ℂ) + q ^ k + q ^ (2 * k)‖ / (1 + r ^ k + r ^ (2 * k))) := by
  intro q
  have hq : ‖q‖ = r := by
    dsimp only [q]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  unfold polyE_j tildeE
  rw [if_neg (by omega : 3 * j + 1 ≠ n), if_pos (by omega : 3 * j + 1 < n), if_pos hle,
      if_neg (by omega : 3 * j + 1 ≠ n), if_pos (by omega : 3 * j + 1 < n), if_pos hle]
  simp only [map_mul, map_pow, map_prod, map_add, map_sub, map_one, Polynomial.aeval_X,
    norm_mul, norm_pow, norm_prod, hq]
  have hqfc : ‖Polynomial.aeval q ((qFC j).comp (Polynomial.X ^ 3))‖ ≤ Polynomial.aeval (r ^ 3) (qFC j) := by
    have h1 := norm_qFC_comp_le_of_le_20 hj q
    rw [hq] at h1
    rwa [← show Polynomial.aeval r ((qFC j).comp (Polynomial.X ^ 3)) = Polynomial.aeval (r ^ 3) (qFC j) by
      rw [Polynomial.aeval_comp, map_pow, Polynomial.aeval_X]]
  have hcyc : ‖Polynomial.aeval q (cycloQ j)‖ ≤ (1 - r ^ (6 * j + 1)) / (1 - r) := by
    have h1 := norm_cycloQ_le j q (by rwa [hq])
    rwa [hq] at h1
  have htail : ∏ k ∈ Finset.Icc (n - 3 * j) (n - j - 1), ‖(1 : ℂ) - q ^ (3 * k)‖ ≤
      ∏ k ∈ Finset.Icc (n - 3 * j) (n - j - 1), (1 + r ^ (3 * k)) := by
    apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
    intro k _; calc ‖(1 : ℂ) - q ^ (3 * k)‖ ≤ ‖(1 : ℂ)‖ + ‖q ^ (3 * k)‖ := norm_sub_le _ _
      _ = 1 + r ^ (3 * k) := by rw [norm_one, norm_pow, hq]
  have hprod_eq : (∏ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1), (1 + r ^ k + r ^ (2 * k))) *
      (∏ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1), (‖(1 : ℂ) + q ^ k + q ^ (2 * k)‖ / (1 + r ^ k + r ^ (2 * k)))) =
      ∏ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1), ‖(1 : ℂ) + q ^ k + q ^ (2 * k)‖ := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl; intro k _
    have hpos : (0 : ℝ) < 1 + r ^ k + r ^ (2 * k) := by positivity
    rw [mul_div_cancel₀ _ hpos.ne']
  have hcomb1 := mul_le_mul hqfc hcyc (norm_nonneg _) (le_trans (norm_nonneg _) hqfc)
  have hcomb2 := mul_le_mul hcomb1 htail (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    (mul_nonneg (le_trans (norm_nonneg _) hqfc) (le_trans (norm_nonneg _) hcyc))
  calc r ^ (3 * j ^ 2 + 3 * j) * (∏ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1), ‖(1 : ℂ) + q ^ k + q ^ (2 * k)‖) *
          ‖Polynomial.aeval q ((qFC j).comp (Polynomial.X ^ 3))‖ * ‖Polynomial.aeval q (cycloQ j)‖ *
          (∏ k ∈ Finset.Icc (n - 3 * j) (n - j - 1), ‖(1 : ℂ) - q ^ (3 * k)‖)
      = (r ^ (3 * j ^ 2 + 3 * j) * ∏ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1), ‖(1 : ℂ) + q ^ k + q ^ (2 * k)‖) *
          ((‖Polynomial.aeval q ((qFC j).comp (Polynomial.X ^ 3))‖ * ‖Polynomial.aeval q (cycloQ j)‖) *
            ∏ k ∈ Finset.Icc (n - 3 * j) (n - j - 1), ‖(1 : ℂ) - q ^ (3 * k)‖) := by ring
    _ ≤ (r ^ (3 * j ^ 2 + 3 * j) * ∏ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1), ‖(1 : ℂ) + q ^ k + q ^ (2 * k)‖) *
          ((Polynomial.aeval (r ^ 3) (qFC j) * ((1 - r ^ (6 * j + 1)) / (1 - r))) *
            ∏ k ∈ Finset.Icc (n - 3 * j) (n - j - 1), (1 + r ^ (3 * k))) :=
          mul_le_mul_of_nonneg_left hcomb2
            (mul_nonneg (pow_nonneg hr0.le _) (Finset.prod_nonneg fun _ _ => norm_nonneg _))
    _ = _ := by rw [← hprod_eq]; ring

private lemma norm_cyclo3_neg_angle (r θ : ℝ) (k : ℕ) :
    ‖(1 : ℂ) + ((r : ℂ) * Complex.exp (((-θ : ℝ) : ℂ) * Complex.I)) ^ k +
      ((r : ℂ) * Complex.exp (((-θ : ℝ) : ℂ) * Complex.I)) ^ (2 * k)‖ =
    ‖(1 : ℂ) + ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ k +
      ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ (2 * k)‖ := by
  have hconj : starRingEnd ℂ ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
      (r : ℂ) * Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) := by
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
    congr 1; congr 1; push_cast; ring
  have h1 : (1 : ℂ) + ((r : ℂ) * Complex.exp (((-θ : ℝ) : ℂ) * Complex.I)) ^ k +
      ((r : ℂ) * Complex.exp (((-θ : ℝ) : ℂ) * Complex.I)) ^ (2 * k) =
      starRingEnd ℂ ((1 : ℂ) + ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ k +
        ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ (2 * k)) := by
    simp only [map_add, map_one, map_pow, hconj]
  rw [h1, Complex.norm_conj]

private lemma gSaddle_pos {n : ℕ} {r : ℝ} (hn : 101 ≤ n) (hr : 0 < r) : 0 < gSaddle n r := by
  unfold gSaddle
  apply Finset.sum_pos
  · intro k hk
    have hk2 : 0 < (k : ℝ) := by simp only [Finset.mem_Icc] at hk; exact_mod_cast (by omega : 0 < k)
    unfold wFn; positivity
  · exact ⟨2, Finset.mem_Icc.mpr ⟨le_refl 2, by omega⟩⟩

private lemma saddle_e3_bounds (h3 : H3)
    {n : ℕ} {r : ℝ} (hn1 : 101 ≤ n) (hn2 : n ≤ 7000)
    (hr0 : (95183 / 100000 : ℝ) ≤ r) (hr1 : r < 1) :
    let L : ℝ := LSaddle n r
    let g := gSaddle n r
    let P0r := Polynomial.aeval r (polyP0 n)
    let J0 : ℕ := if L ≤ 26 then 6 else if L ≤ 54 then 7 else if L ≤ 120 then 8 else if L ≤ 400 then 10 else if L ≤ 1500 then 11 else 13
    (∑ j ∈ Finset.Icc (J0 + 1) ((n - 1) / 3),
      ∫ θ in (-Real.pi)..Real.pi, ‖Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (polyD_j n j)‖) ≤
      (15 / 1000 : ℝ) * P0r * Real.sqrt (2 * Real.pi / g) ∧
    (∑ j ∈ Finset.Icc (J0 + 1) ((n - 1) / 3),
      ∫ θ in (-Real.pi)..Real.pi, ‖Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (polyE_j n j)‖) ≤
      (40 / 1000 : ℝ) * P0r * Real.sqrt (2 * Real.pi / g) ∧
    (∑ j ∈ Finset.Icc (J0 + 1) ((n - 1) / 3),
      ∫ θ in (-Real.pi)..Real.pi, ‖Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (polyF_j n j)‖) ≤
      (40 / 1000 : ℝ) * P0r * Real.sqrt (2 * Real.pi / g) := by
  intro L g P0r J0
  have hrpos : 0 < r := by linarith
  have hg_pos : 0 < g := gSaddle_pos hn1 hrpos
  have hP0_nn : 0 ≤ P0r := by
    dsimp only [P0r]; unfold polyP0; simp only [map_prod, map_add, map_one, map_pow, Polynomial.aeval_X]
    exact Finset.prod_nonneg fun _ _ => by positivity
  have hJ0_le : J0 ≤ 13 := by dsimp only [J0]; split_ifs <;> omega
  have hH3 := h3 n r hn1 hn2 hr0 hr1
  have hP0_eq : Polynomial.aeval r (polyP0 n) = ∏ k ∈ Finset.Icc 2 (n - 1), (1 + r ^ k + r ^ (2 * k)) := by
    unfold polyP0; simp only [map_prod, map_add, map_one, map_pow, Polynomial.aeval_X]
  have hreg_r : ∀ k : ℕ, k ≠ 0 → 1 - (r ^ 3) ^ k ≠ 0 := fun k hk => by
    linarith [pow_lt_one₀ (pow_nonneg hrpos.le 3) (pow_lt_one₀ hrpos.le hr1 (by omega)) hk]
  have htD1_eq : ∀ j : ℕ, 6 * j + 2 ≤ n → tildeD n j r =
      r ^ (3 * j ^ 2 + 3 * j) * (∏ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1), (1 + r ^ k + r ^ (2 * k))) *
      (qfac r 3 (3 * j + 1) / (qfac r 3 j * qfac r 3 (2 * j + 1))) *
      (∏ k ∈ Finset.Icc (n - 3 * j) (n - j - 1), (1 + r ^ (3 * k))) := by
    intro j hle; unfold tildeD; rw [if_pos (by omega), if_pos hle,
      qBinom_aeval (r ^ 3) hreg_r (by omega), qfac_pow_eq, qfac_pow_eq, qfac_pow_eq,
      show 3 * j + 1 - j = 2 * j + 1 by omega]
  have htD2_eq : ∀ j : ℕ, 3 * j + 1 < n → ¬(6 * j + 2 ≤ n) → tildeD n j r =
      r ^ (3 * j ^ 2 + 3 * j) *
      (qfac r 3 ((n - 1) / 3 + j + 1) / (qfac r 3 (2 * j + 1) * qfac r 3 ((n - 1) / 3 - j))) *
      (∏ k ∈ Finset.Icc ((n - 1) / 3 + j + 2) (n - j - 1), (1 + r ^ (3 * k))) *
      (∏ k ∈ (Finset.Icc (n - 3 * j) (3 * j + 1)).filter (fun k => ¬3 ∣ k), (1 + r ^ k)) := by
    intro j hlt hgt; unfold tildeD; rw [if_pos hlt, if_neg hgt]; dsimp only
    rw [qBinom_aeval (r ^ 3) hreg_r (by omega), qfac_pow_eq, qfac_pow_eq, qfac_pow_eq,
      show (n - 1) / 3 + j + 1 - (2 * j + 1) = (n - 1) / 3 - j by omega]
  have hcont_norm : ∀ P : Polynomial ℤ, Continuous fun θ : ℝ =>
      ‖Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) P‖ := fun P =>
    continuous_norm.comp ((Polynomial.continuous_aeval P).comp
      (continuous_const.mul (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))))
  have hsp_j : Finset.Icc (J0 + 1) ((n - 1) / 3) =
      Finset.Icc (J0 + 1) ((n - 2) / 6) ∪ Finset.Icc ((n - 2) / 6 + 1) ((n - 1) / 3) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdj_j : Disjoint (Finset.Icc (J0 + 1) ((n - 2) / 6)) (Finset.Icc ((n - 2) / 6 + 1) ((n - 1) / 3)) := by
    rw [Finset.disjoint_left]; intro j h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
  have hc1_D : Real.sqrt (2 * Real.pi * g) * (∑ j ∈ Finset.Icc (J0 + 1) ((n - 2) / 6), tildeD n j r) ≤
      (113 / 10000 : ℝ) * P0r := by
    dsimp only [P0r]; rw [hP0_eq]
    have hcongr : ∑ j ∈ Finset.Icc (J0 + 1) ((n - 2) / 6), tildeD n j r =
        ∑ j ∈ Finset.Icc (J0 + 1) ((n - 2) / 6), _ :=
      Finset.sum_congr rfl fun j hj => htD1_eq j (by simp only [Finset.mem_Icc] at hj; omega)
    rw [hcongr]; exact hH3.1
  have hc2_D : Real.sqrt (2 * Real.pi * g) * (∑ j ∈ Finset.Icc ((n - 2) / 6 + 1) ((n - 1) / 3),
        if 3 * j + 1 < n then tildeD n j r else 0) ≤ (12 / 10000 : ℝ) * P0r := by
    dsimp only [P0r]; rw [hP0_eq]
    have hcongr : ∑ j ∈ Finset.Icc ((n - 2) / 6 + 1) ((n - 1) / 3), (if 3 * j + 1 < n then tildeD n j r else 0) =
        ∑ j ∈ Finset.Icc ((n - 2) / 6 + 1) ((n - 1) / 3),
          if 3 * j + 1 < n then
            r ^ (3 * j ^ 2 + 3 * j) *
            (qfac r 3 ((n - 1) / 3 + j + 1) / (qfac r 3 (2 * j + 1) * qfac r 3 ((n - 1) / 3 - j))) *
            (∏ k ∈ Finset.Icc ((n - 1) / 3 + j + 2) (n - j - 1), (1 + r ^ (3 * k))) *
            (∏ k ∈ (Finset.Icc (n - 3 * j) (3 * j + 1)).filter (fun k => ¬3 ∣ k), (1 + r ^ k))
          else 0 :=
      Finset.sum_congr rfl fun j hj => by
        simp only [Finset.mem_Icc] at hj; split_ifs with hlt
        · exact htD2_eq j hlt (by omega)
        · rfl
    rw [hcongr]; exact hH3.2.1
  have he3_D : (∑ j ∈ Finset.Icc (J0 + 1) ((n - 1) / 3),
        ∫ θ in (-Real.pi)..Real.pi, ‖Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (polyD_j n j)‖) ≤
      (15 / 1000 : ℝ) * P0r * Real.sqrt (2 * Real.pi / g) := by
    have hterm : ∀ j ∈ Finset.Icc (J0 + 1) ((n - 1) / 3),
        ∫ θ in (-Real.pi)..Real.pi, ‖Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (polyD_j n j)‖ ≤
          (2 * Real.pi) * (if 3 * j + 1 < n then tildeD n j r else 0) := by
      intro j _
      have hm := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)
        ((hcont_norm _).intervalIntegrable _ _)
        (intervalIntegrable_const (c := if 3 * j + 1 < n then tildeD n j r else 0)) (fun θ _ => by
          have hq : ‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = r := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hrpos.le, Complex.norm_exp_ofReal_mul_I, mul_one]
          have h := norm_polyD_j_le n j ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
          rw [hq] at h
          show ‖Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (polyD_j n j)‖ ≤
            if 3 * j + 1 < n then tildeD n j r else 0
          by_cases hlt : 3 * j + 1 < n
          · rw [if_pos hlt]; exact h
          · rw [if_neg hlt]; unfold tildeD at h; rw [if_neg hlt] at h; exact h)
      rw [intervalIntegral.integral_const, smul_eq_mul] at hm
      have h2pi : (Real.pi - -Real.pi) * (if 3 * j + 1 < n then tildeD n j r else 0) =
          2 * Real.pi * (if 3 * j + 1 < n then tildeD n j r else 0) := by ring
      linarith only [hm, h2pi]
    have htot : Real.sqrt (2 * Real.pi * g) * (∑ j ∈ Finset.Icc (J0 + 1) ((n - 1) / 3),
          if 3 * j + 1 < n then tildeD n j r else 0) ≤ (15 / 1000 : ℝ) * P0r := by
      rw [hsp_j, Finset.sum_union hdj_j, mul_add]
      have heq1 : ∑ j ∈ Finset.Icc (J0 + 1) ((n - 2) / 6), (if 3 * j + 1 < n then tildeD n j r else 0) =
          ∑ j ∈ Finset.Icc (J0 + 1) ((n - 2) / 6), tildeD n j r :=
        Finset.sum_congr rfl fun j hj => if_pos (by simp only [Finset.mem_Icc] at hj; omega)
      rw [heq1]; linarith
    calc _ ≤ (2 * Real.pi) * (∑ j ∈ Finset.Icc (J0 + 1) ((n - 1) / 3), if 3 * j + 1 < n then tildeD n j r else 0) := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
      _ = (Real.sqrt (2 * Real.pi * g) * (∑ j ∈ Finset.Icc (J0 + 1) ((n - 1) / 3),
            if 3 * j + 1 < n then tildeD n j r else 0)) * Real.sqrt (2 * Real.pi / g) := by
            conv_lhs => rw [two_pi_eq_sqrt_mul hg_pos]
            ring
      _ ≤ (15 / 1000 : ℝ) * P0r * Real.sqrt (2 * Real.pi / g) := mul_le_mul_of_nonneg_right htot (Real.sqrt_nonneg _)
  set ubEF : ℕ → ℝ := fun j =>
    if 3 * j + 1 = n then tildeF n j r
    else if j ≤ 20 ∨ ¬(6 * j + 2 ≤ n) then tildeE n j r
    else ((6 * j + 1 : ℕ) : ℝ) * tildeE n j r
  have hEF_tot : Real.sqrt (2 * Real.pi * g) * (∑ j ∈ Finset.Icc (J0 + 1) ((n - 1) / 3), ubEF j) ≤
      (40 / 1000 : ℝ) * P0r := by
    have hc1_ub : ∑ j ∈ Finset.Icc (J0 + 1) ((n - 2) / 6), ubEF j ≤
        3 * (∑ j ∈ Finset.Icc (J0 + 1) ((n - 2) / 6), tildeD n j r) +
        (∑ j ∈ Finset.Icc 21 ((n - 2) / 6), ((6 * j + 1 : ℕ) : ℝ) * (3 * tildeD n j r)) := by
      have hsp : Finset.Icc (J0 + 1) ((n - 2) / 6) =
          Finset.Icc (J0 + 1) (min 20 ((n - 2) / 6)) ∪ Finset.Icc 21 ((n - 2) / 6) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hd : Disjoint (Finset.Icc (J0 + 1) (min 20 ((n - 2) / 6))) (Finset.Icc 21 ((n - 2) / 6)) := by
        rw [Finset.disjoint_left]; intro j h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
      conv_lhs => rw [hsp, Finset.sum_union hd]
      have hlow : ∑ j ∈ Finset.Icc (J0 + 1) (min 20 ((n - 2) / 6)), ubEF j ≤
          3 * ∑ j ∈ Finset.Icc (J0 + 1) ((n - 2) / 6), tildeD n j r := by
        rw [Finset.mul_sum]
        calc _ ≤ ∑ j ∈ Finset.Icc (J0 + 1) (min 20 ((n - 2) / 6)), 3 * tildeD n j r := by
                apply Finset.sum_le_sum; intro j hj; simp only [Finset.mem_Icc] at hj
                dsimp only [ubEF]; rw [if_neg (by omega), if_pos (Or.inl (by omega))]
                exact tildeE_case1_le_three_tildeD (by omega) hrpos hr1
          _ ≤ ∑ j ∈ Finset.Icc (J0 + 1) ((n - 2) / 6), 3 * tildeD n j r := by
                apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (min_le_right _ _))
                intro j hj _; simp only [Finset.mem_Icc] at hj
                have : 0 ≤ tildeD n j r := by
                  unfold tildeD; rw [if_pos (by omega), if_pos (by omega)]
                  have hqb : 0 ≤ Polynomial.aeval (r ^ 3) (qBinom (3 * j + 1) j) := by
                    rw [Polynomial.aeval_eq_sum_range]; simp only [zsmul_eq_mul]
                    exact Finset.sum_nonneg fun i _ =>
                      mul_nonneg (by exact_mod_cast qBinom_coeff_nonneg _ _ i) (pow_nonneg (pow_nonneg hrpos.le 3) i)
                  exact mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hrpos.le _)
                    (Finset.prod_nonneg fun _ _ => by positivity)) hqb)
                    (Finset.prod_nonneg fun _ _ => by positivity)
                linarith
      have hhi : ∑ j ∈ Finset.Icc 21 ((n - 2) / 6), ubEF j ≤
          ∑ j ∈ Finset.Icc 21 ((n - 2) / 6), ((6 * j + 1 : ℕ) : ℝ) * (3 * tildeD n j r) := by
        apply Finset.sum_le_sum; intro j hj; simp only [Finset.mem_Icc] at hj
        dsimp only [ubEF]; rw [if_neg (by omega), if_neg (by omega)]
        exact mul_le_mul_of_nonneg_left (tildeE_case1_le_three_tildeD (by omega) hrpos hr1) (by positivity)
      linarith
    have hc2_ub : ∑ j ∈ Finset.Icc ((n - 2) / 6 + 1) ((n - 1) / 3), ubEF j ≤
        2 * (∑ j ∈ Finset.Icc ((n - 2) / 6 + 1) ((n - 1) / 3), if 3 * j + 1 < n then tildeD n j r else 0) +
        (if 3 * ((n - 1) / 3) + 1 = n then tildeF n ((n - 1) / 3) r else 0) := by
      rw [Finset.mul_sum]
      have hbord : (if 3 * ((n - 1) / 3) + 1 = n then tildeF n ((n - 1) / 3) r else 0) =
          ∑ j ∈ Finset.Icc ((n - 2) / 6 + 1) ((n - 1) / 3), if 3 * j + 1 = n then tildeF n j r else 0 := by
        symm; rw [Finset.sum_eq_single ((n - 1) / 3)]
        · intro j hj hne; simp only [Finset.mem_Icc] at hj; rw [if_neg (by omega)]
        · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨by omega, le_refl _⟩) hnot
      rw [hbord, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum; intro j hj; simp only [Finset.mem_Icc] at hj
      dsimp only [ubEF]
      by_cases heq : 3 * j + 1 = n
      · rw [if_pos heq, if_neg (by omega : ¬(3 * j + 1 < n)), if_pos heq]; linarith
      · rw [if_neg heq, if_pos (Or.inr (by omega)), if_pos (by omega : 3 * j + 1 < n), if_neg heq, add_zero]
        exact tildeE_case2_le_two_tildeD (by omega) (by omega) hrpos.le hr1.le
    have hhi_bnd : Real.sqrt (2 * Real.pi * g) *
        (∑ j ∈ Finset.Icc 21 ((n - 2) / 6), ((6 * j + 1 : ℕ) : ℝ) * (3 * tildeD n j r)) ≤ (14 / 10000 : ℝ) * P0r := by
      dsimp only [P0r]; rw [hP0_eq]
      have hcongr : ∑ j ∈ Finset.Icc 21 ((n - 2) / 6), ((6 * j + 1 : ℕ) : ℝ) * (3 * tildeD n j r) =
          ∑ j ∈ Finset.Icc 21 ((n - 2) / 6), _ :=
        Finset.sum_congr rfl fun j hj =>
          congrArg (fun x => ((6 * j + 1 : ℕ) : ℝ) * (3 * x)) (htD1_eq j (by simp only [Finset.mem_Icc] at hj; omega))
      rw [hcongr]; exact hH3.2.2.1
    have hbord_bnd : Real.sqrt (2 * Real.pi * g) *
        (if 3 * ((n - 1) / 3) + 1 = n then tildeF n ((n - 1) / 3) r else 0) ≤ (1 / 10000 : ℝ) * P0r := by
      have hsq : Real.sqrt (2 * Real.pi * g) ≤ 692100 := by
        refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
        have hn_r : (n : ℝ) ≤ 7000 := by exact_mod_cast hn2
        have hn3 : (n : ℝ) ^ 3 ≤ 7000 ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg n) hn_r 3
        have hg1 : g ≤ (2 / 9 : ℝ) * 7000 ^ 3 := by linarith [gSaddle_le_n3 (n := n) hrpos.le]
        nlinarith only [Real.pi_lt_d4, Real.pi_pos, hg1]
      split_ifs with heq
      · have h1 := tildeF_borderline_le heq (by omega) hrpos hr1.le
        have h2 : 2 * (2 / 9 : ℝ) ^ ((n - 1) / 3 - 1) ≤ 1 / 10 ^ 10 := by
          have hp : (2 / 9 : ℝ) ^ ((n - 1) / 3 - 1) ≤ (2 / 9 : ℝ) ^ 32 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          have hnum : 2 * (2 / 9 : ℝ) ^ 32 ≤ 1 / 10 ^ 10 := by norm_num
          linarith
        have h3 : tildeF n ((n - 1) / 3) r ≤ (1 / 10 ^ 10 : ℝ) * P0r :=
          le_trans h1 (mul_le_mul_of_nonneg_right h2 hP0_nn)
        have hnn_f : 0 ≤ tildeF n ((n - 1) / 3) r := by
          unfold tildeF; rw [if_pos heq]
          exact mul_nonneg (pow_nonneg hrpos.le _) (Finset.prod_nonneg fun _ _ => by positivity)
        have hm := mul_le_mul hsq h3 hnn_f (by norm_num)
        have hnum : (692100 : ℝ) * (1 / 10 ^ 10 : ℝ) ≤ 1 / 10000 := by norm_num
        nlinarith only [hm, hnum, hP0_nn]
      · rw [mul_zero]; exact mul_nonneg (by norm_num) hP0_nn
    rw [hsp_j, Finset.sum_union hdj_j]
    have hmul := mul_le_mul_of_nonneg_left (add_le_add hc1_ub hc2_ub) (Real.sqrt_nonneg (2 * Real.pi * g))
    linarith
  have he3_E : (∑ j ∈ Finset.Icc (J0 + 1) ((n - 1) / 3),
        ∫ θ in (-Real.pi)..Real.pi, ‖Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (polyE_j n j)‖) ≤
      (40 / 1000 : ℝ) * P0r * Real.sqrt (2 * Real.pi / g) := by
    have hterm : ∀ j ∈ Finset.Icc (J0 + 1) ((n - 1) / 3),
        ∫ θ in (-Real.pi)..Real.pi, ‖Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (polyE_j n j)‖ ≤
          (2 * Real.pi) * ubEF j := by
      intro j _
      have hm := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)
        ((hcont_norm _).intervalIntegrable _ _) intervalIntegrable_const (fun θ _ => by
          set q : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
          have hq : ‖q‖ = r := by
            dsimp only [q]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hrpos.le,
              Complex.norm_exp_ofReal_mul_I, mul_one]
          show ‖Polynomial.aeval q (polyE_j n j)‖ ≤ ubEF j; dsimp only [ubEF]
          split_ifs with heq hle20
          · have h1 := norm_polyE_j_le_of_le_20 n j (Or.inr (by omega)) q (by rwa [hq]); rw [hq] at h1
            have h2 : tildeE n j r ≤ tildeF n j r := by
              unfold tildeE tildeF; rw [if_pos heq, if_pos heq]
              exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hrpos.le hr1.le (by omega))
                (Finset.prod_nonneg fun _ _ => by positivity)
            exact le_trans h1 h2
          · have h1 := norm_polyE_j_le_of_le_20 n j hle20 q (by rwa [hq]); rwa [hq] at h1
          · have h1 := norm_polyE_j_le_general n j q (by rwa [hq]) (by rwa [hq]); rwa [hq] at h1)
      rw [intervalIntegral.integral_const, smul_eq_mul] at hm
      have h2pi : (Real.pi - -Real.pi) * ubEF j = 2 * Real.pi * ubEF j := by ring
      linarith only [hm, h2pi]
    calc _ ≤ (2 * Real.pi) * (∑ j ∈ Finset.Icc (J0 + 1) ((n - 1) / 3), ubEF j) := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
      _ = (Real.sqrt (2 * Real.pi * g) * (∑ j ∈ Finset.Icc (J0 + 1) ((n - 1) / 3), ubEF j)) *
            Real.sqrt (2 * Real.pi / g) := by
            conv_lhs => rw [two_pi_eq_sqrt_mul hg_pos]
            ring
      _ ≤ (40 / 1000 : ℝ) * P0r * Real.sqrt (2 * Real.pi / g) := mul_le_mul_of_nonneg_right hEF_tot (Real.sqrt_nonneg _)
  have he3_F : (∑ j ∈ Finset.Icc (J0 + 1) ((n - 1) / 3),
        ∫ θ in (-Real.pi)..Real.pi, ‖Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (polyF_j n j)‖) ≤
      (40 / 1000 : ℝ) * P0r * Real.sqrt (2 * Real.pi / g) := by
    have hterm : ∀ j ∈ Finset.Icc (J0 + 1) ((n - 1) / 3),
        ∫ θ in (-Real.pi)..Real.pi, ‖Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (polyF_j n j)‖ ≤
          (2 * Real.pi) * ubEF j := by
      intro j hj; simp only [Finset.mem_Icc] at hj
      have hm := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)
        ((hcont_norm _).intervalIntegrable _ _) intervalIntegrable_const (fun θ _ => by
          set q : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
          have hq : ‖q‖ = r := by
            dsimp only [q]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hrpos.le,
              Complex.norm_exp_ofReal_mul_I, mul_one]
          show ‖Polynomial.aeval q (polyF_j n j)‖ ≤ ubEF j; dsimp only [ubEF]
          split_ifs with heq hle20
          · have h1 := norm_polyF_j_le_of_le_20 n j (Or.inr (by omega)) q (by rwa [hq]); rwa [hq] at h1
          · have h1 := norm_polyF_j_le_of_le_20 n j hle20 q (by rwa [hq]); rw [hq] at h1
            have h2 : tildeF n j r ≤ tildeE n j r := by
              unfold tildeF; rw [if_neg heq, if_pos (by omega)]
              have hE_le : ‖Polynomial.aeval q (polyE_j n j)‖ ≤ tildeE n j r := by
                have := norm_polyE_j_le_of_le_20 n j hle20 q (by rwa [hq]); rwa [hq] at this
              exact mul_le_of_le_one_left (le_trans (norm_nonneg _) hE_le) (pow_le_one₀ hrpos.le hr1.le)
            exact le_trans h1 h2
          · have h1 := norm_polyF_j_le_general n j q (by rwa [hq]) (by rwa [hq]); rw [hq] at h1
            have h2 : tildeF n j r ≤ tildeE n j r := by
              unfold tildeF; rw [if_neg heq, if_pos (by omega)]
              have hEnn : 0 ≤ tildeE n j r := by
                have hE := norm_polyE_j_le_general n j q (by rwa [hq]) (by rwa [hq]); rw [hq] at hE
                have hpos : (0 : ℝ) < ((6 * j + 1 : ℕ) : ℝ) := by positivity
                have hnn := norm_nonneg (Polynomial.aeval q (polyE_j n j))
                nlinarith only [hE, hpos, hnn]
              exact mul_le_of_le_one_left hEnn (pow_le_one₀ hrpos.le hr1.le)
            exact le_trans h1 (mul_le_mul_of_nonneg_left h2 (by positivity)))
      rw [intervalIntegral.integral_const, smul_eq_mul] at hm
      have h2pi : (Real.pi - -Real.pi) * ubEF j = 2 * Real.pi * ubEF j := by ring
      linarith only [hm, h2pi]
    calc _ ≤ (2 * Real.pi) * (∑ j ∈ Finset.Icc (J0 + 1) ((n - 1) / 3), ubEF j) := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
      _ = (Real.sqrt (2 * Real.pi * g) * (∑ j ∈ Finset.Icc (J0 + 1) ((n - 1) / 3), ubEF j)) *
            Real.sqrt (2 * Real.pi / g) := by
            conv_lhs => rw [two_pi_eq_sqrt_mul hg_pos]
            ring
      _ ≤ (40 / 1000 : ℝ) * P0r * Real.sqrt (2 * Real.pi / g) := mul_le_mul_of_nonneg_right hEF_tot (Real.sqrt_nonneg _)
  exact ⟨he3_D, he3_E, he3_F⟩

private lemma saddle_integral_pos (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4)
    {n : ℕ} {r : ℝ} (hn1 : 101 ≤ n) (hn2 : n ≤ 7000)
    (hr0 : (95183 / 100000 : ℝ) ≤ r) (hr1 : r < 1) :
    let f := fSaddle n r
    let g := gSaddle n r
    let P0r := Polynomial.aeval r (polyP0 n)
    (22 / 1000 : ℝ) * P0r * Real.sqrt (2 * Real.pi / g) ≤
      (∫ θ in (-Real.pi)..Real.pi, (Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (polyD n) *
        Complex.exp (-((f : ℂ) * (θ : ℂ) * Complex.I))).re) ∧
    (126 / 1000 : ℝ) * P0r * Real.sqrt (2 * Real.pi / g) ≤
      (∫ θ in (-Real.pi)..Real.pi, (Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (polyE n) *
        Complex.exp (-((f : ℂ) * (θ : ℂ) * Complex.I))).re) ∧
    (126 / 1000 : ℝ) * P0r * Real.sqrt (2 * Real.pi / g) ≤
      (∫ θ in (-Real.pi)..Real.pi, (Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (polyF n) *
        Complex.exp (-((f : ℂ) * (θ : ℂ) * Complex.I))).re) := by
  intro f g P0r
  have hrpos : 0 < r := by linarith
  have hL_ge := LSaddle_ge_of_r_ge hn1 hr0 hr1
  have hL_pos : 0 < LSaddle n r := by linarith
  have hg_pos : 0 < g := gSaddle_pos hn1 hrpos
  have hP0_nn : 0 ≤ P0r := by
    dsimp only [P0r]; unfold polyP0; simp only [map_prod, map_add, map_one, map_pow, Polynomial.aeval_X]
    exact Finset.prod_nonneg fun _ _ => by positivity
  set L : ℝ := LSaddle n r
  set θ0 : ℝ := (11 / 20 : ℝ) / L
  have hθ0_pos : 0 < θ0 := div_pos (by norm_num) hL_pos
  have hθ0_lt_pi : θ0 < Real.pi := by
    have h1 : θ0 ≤ (11 / 20 : ℝ) / (206 / 10 : ℝ) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hL_ge
    linarith [Real.pi_gt_three]
  set J0 : ℕ := if L ≤ 26 then 6 else if L ≤ 54 then 7 else if L ≤ 120 then 8 else if L ≤ 400 then 10 else if L ≤ 1500 then 11 else 13
  have hJ0_le : J0 ≤ 13 := by dsimp only [J0]; split_ifs <;> omega
  have hM_ge : J0 < (n - 1) / 3 := by omega
  have hH1 := h1 n r hn1 hr0 hr1
  have hH3 := h3 n r hn1 hn2 hr0 hr1
  have hH4 := h4 n r hn1 hn2 hr0 hr1
  set G : ℕ → ℝ → ℝ := fun j θ => ∏ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1),
    (‖(1 : ℂ) + ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ k + ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ (2 * k)‖ /
      (1 + r ^ k + r ^ (2 * k)))
  set dW : ℕ → ℝ := fun j => ∏ i ∈ Finset.Icc 1 j,
    (((3 * i - 1 : ℕ) : ℝ) * ((3 * i + 1 : ℕ) : ℝ) / (18 * (i : ℝ) * ((2 * i + 1 : ℕ) : ℝ)))
  have hP0_eq : Polynomial.aeval r (polyP0 n) = ∏ k ∈ Finset.Icc 2 (n - 1), (1 + r ^ k + r ^ (2 * k)) := by
    unfold polyP0; simp only [map_prod, map_add, map_one, map_pow, Polynomial.aeval_X]
  have hP0_c_eq : ∀ θ : ℝ, Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (polyP0 n) =
      ∏ k ∈ Finset.Icc 2 (n - 1), (1 + ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ k +
        ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ (2 * k)) := fun θ => by
    unfold polyP0; simp only [map_prod, map_add, map_one, map_pow, Polynomial.aeval_X]
  have hreg_r : ∀ k : ℕ, k ≠ 0 → 1 - (r ^ 3) ^ k ≠ 0 := fun k hk => by
    linarith [pow_lt_one₀ (pow_nonneg hrpos.le 3) (pow_lt_one₀ hrpos.le hr1 (by omega)) hk]
  have hqfac_r_eq : ∀ m : ℕ, (∏ i ∈ Finset.range m, (1 - r ^ (3 * (i + 1)))) = qfac r 3 m := fun _ => rfl
  have htD1_eq : ∀ j : ℕ, 6 * j + 2 ≤ n → tildeD n j r =
      r ^ (3 * j ^ 2 + 3 * j) * (∏ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1), (1 + r ^ k + r ^ (2 * k))) *
      (qfac r 3 (3 * j + 1) / (qfac r 3 j * qfac r 3 (2 * j + 1))) *
      (∏ k ∈ Finset.Icc (n - 3 * j) (n - j - 1), (1 + r ^ (3 * k))) := by
    intro j hle; unfold tildeD; rw [if_pos (by omega), if_pos hle,
      qBinom_aeval (r ^ 3) hreg_r (by omega), qfac_pow_eq, qfac_pow_eq, qfac_pow_eq,
      show 3 * j + 1 - j = 2 * j + 1 by omega]
  have hcont_poly : ∀ P : Polynomial ℤ, Continuous fun θ : ℝ =>
      (Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) P *
        Complex.exp (-((f : ℂ) * (θ : ℂ) * Complex.I))).re := fun P =>
    Complex.continuous_re.comp (((Polynomial.continuous_aeval P).comp
      (continuous_const.mul (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)))).mul
      (Complex.continuous_exp.comp (((continuous_const.mul Complex.continuous_ofReal).mul continuous_const).neg)))
  have hcont_norm : ∀ P : Polynomial ℤ, Continuous fun θ : ℝ =>
      ‖Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) P‖ := fun P =>
    continuous_norm.comp ((Polynomial.continuous_aeval P).comp
      (continuous_const.mul (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))))
  have hcont_G : ∀ j : ℕ, Continuous (G j) := fun j =>
    continuous_finsetProd _ fun k _ => Continuous.div_const (continuous_norm.comp
      ((continuous_const.add ((continuous_const.mul (Complex.continuous_exp.comp
        (Complex.continuous_ofReal.mul continuous_const))).pow k)).add
        ((continuous_const.mul (Complex.continuous_exp.comp
          (Complex.continuous_ofReal.mul continuous_const))).pow (2 * k)))) _
  have hre_ge_neg_norm : ∀ (P : Polynomial ℤ) (a b : ℝ), a ≤ b →
      -(∫ θ in a..b, ‖Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) P‖) ≤
        ∫ θ in a..b, (Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) P *
          Complex.exp (-((f : ℂ) * (θ : ℂ) * Complex.I))).re := by
    intro P a b hab
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_mono_on hab
      ((hcont_norm P).neg.intervalIntegrable _ _) ((hcont_poly P).intervalIntegrable _ _)
    intro θ _
    have hexp_n : ‖Complex.exp (-((f : ℂ) * (θ : ℂ) * Complex.I))‖ = 1 := by
      have : -((f : ℂ) * (θ : ℂ) * Complex.I) = (((-(f * θ) : ℝ) : ℂ) * Complex.I) := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    have h1 := neg_le_of_abs_le (Complex.abs_re_le_norm
      (Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) P *
        Complex.exp (-((f : ℂ) * (θ : ℂ) * Complex.I))))
    rw [norm_mul, hexp_n, mul_one] at h1; exact h1
  have hsplit_int : ∀ (φ : ℝ → ℝ), Continuous φ →
      ∫ θ in (-Real.pi)..Real.pi, φ θ =
        (∫ θ in (-Real.pi)..(-θ0), φ θ) + (∫ θ in (-θ0)..θ0, φ θ) + (∫ θ in θ0..Real.pi, φ θ) := by
    intro φ hφ
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hφ.intervalIntegrable (μ := MeasureTheory.volume) (-Real.pi) (-θ0))
      (hφ.intervalIntegrable (μ := MeasureTheory.volume) (-θ0) θ0)
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hφ.intervalIntegrable (μ := MeasureTheory.volume) (-Real.pi) θ0)
      (hφ.intervalIntegrable (μ := MeasureTheory.volume) θ0 Real.pi)
    linarith
  have hG_sym : ∀ j : ℕ, ∫ θ in (-Real.pi)..(-θ0), G j θ = ∫ θ in θ0..Real.pi, G j θ := by
    intro j
    have hev : ∀ θ : ℝ, G j (-θ) = G j θ := fun θ =>
      Finset.prod_congr rfl fun k _ => by rw [norm_cyclo3_neg_angle]
    have hcomp := intervalIntegral.integral_comp_neg (f := G j) (a := θ0) (b := Real.pi)
    simp only [hev] at hcomp
    exact hcomp.symm
  -- Master assembly helper for a family `P_j` with `P_0 = polyP0 n`
  have hassemble : ∀ (Pj : ℕ → Polynomial ℤ) (e1 e2 e3 : ℝ),
      Pj 0 = polyP0 n →
      (∑ j ∈ Finset.Icc 1 J0, ∫ θ in (-θ0)..θ0, ‖Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (Pj j)‖) ≤
        e1 * P0r * Real.sqrt (2 * Real.pi / g) →
      (∑ j ∈ Finset.Icc 0 J0,
        ((∫ θ in (-Real.pi)..(-θ0), ‖Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (Pj j)‖) +
         (∫ θ in θ0..Real.pi, ‖Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (Pj j)‖))) ≤
        e2 * P0r * Real.sqrt (2 * Real.pi / g) →
      (∑ j ∈ Finset.Icc (J0 + 1) ((n - 1) / 3),
        ∫ θ in (-Real.pi)..Real.pi, ‖Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (Pj j)‖) ≤
        e3 * P0r * Real.sqrt (2 * Real.pi / g) →
      (580 / 1000 - e1 - e2 - e3) * P0r * Real.sqrt (2 * Real.pi / g) ≤
        ∫ θ in (-Real.pi)..Real.pi, (Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
          (∑ j ∈ Finset.range ((n - 1) / 3 + 1), Pj j) * Complex.exp (-((f : ℂ) * (θ : ℂ) * Complex.I))).re := by
    intro Pj e1 e2 e3 hP0j he1 he2 he3
    have hsum_int : (∫ θ in (-Real.pi)..Real.pi, (Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
          (∑ j ∈ Finset.range ((n - 1) / 3 + 1), Pj j) * Complex.exp (-((f : ℂ) * (θ : ℂ) * Complex.I))).re) =
        ∑ j ∈ Finset.range ((n - 1) / 3 + 1), ∫ θ in (-Real.pi)..Real.pi,
          (Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (Pj j) *
            Complex.exp (-((f : ℂ) * (θ : ℂ) * Complex.I))).re := by
      have hpt : ∀ θ : ℝ, (Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
            (∑ j ∈ Finset.range ((n - 1) / 3 + 1), Pj j) * Complex.exp (-((f : ℂ) * (θ : ℂ) * Complex.I))).re =
          ∑ j ∈ Finset.range ((n - 1) / 3 + 1), (Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (Pj j) *
            Complex.exp (-((f : ℂ) * (θ : ℂ) * Complex.I))).re := fun θ => by
        rw [map_sum, Finset.sum_mul, Complex.re_sum]
      simp_rw [hpt]
      exact intervalIntegral.integral_finsetSum fun j _ => (hcont_poly (Pj j)).intervalIntegrable _ _
    rw [hsum_int]
    have hsp_r : Finset.range ((n - 1) / 3 + 1) =
        Finset.Icc 0 J0 ∪ Finset.Icc (J0 + 1) ((n - 1) / 3) := by
      ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
    have hdj_r : Disjoint (Finset.Icc 0 J0) (Finset.Icc (J0 + 1) ((n - 1) / 3)) := by
      rw [Finset.disjoint_left]; intro j h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    have hsp_0 : Finset.Icc 0 J0 = insert 0 (Finset.Icc 1 J0) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsp_r, Finset.sum_union hdj_r]
    have hlow_tail : -(e3 * P0r * Real.sqrt (2 * Real.pi / g)) ≤
        ∑ j ∈ Finset.Icc (J0 + 1) ((n - 1) / 3), ∫ θ in (-Real.pi)..Real.pi,
          (Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (Pj j) *
            Complex.exp (-((f : ℂ) * (θ : ℂ) * Complex.I))).re := by
      have h1 := Finset.sum_le_sum fun j (_ : j ∈ Finset.Icc (J0 + 1) ((n - 1) / 3)) =>
        hre_ge_neg_norm (Pj j) (-Real.pi) Real.pi (by linarith [Real.pi_pos])
      rw [Finset.sum_neg_distrib] at h1; linarith
    have hlow_head : (580 / 1000 - e1 - e2) * P0r * Real.sqrt (2 * Real.pi / g) ≤
        ∑ j ∈ Finset.Icc 0 J0, ∫ θ in (-Real.pi)..Real.pi,
          (Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (Pj j) *
            Complex.exp (-((f : ℂ) * (θ : ℂ) * Complex.I))).re := by
      have hsplit_sum : ∑ j ∈ Finset.Icc 0 J0, ∫ θ in (-Real.pi)..Real.pi,
            (Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (Pj j) *
              Complex.exp (-((f : ℂ) * (θ : ℂ) * Complex.I))).re =
          (∑ j ∈ Finset.Icc 0 J0, ∫ θ in (-θ0)..θ0,
            (Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (Pj j) *
              Complex.exp (-((f : ℂ) * (θ : ℂ) * Complex.I))).re) +
          (∑ j ∈ Finset.Icc 0 J0,
            ((∫ θ in (-Real.pi)..(-θ0), (Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (Pj j) *
                Complex.exp (-((f : ℂ) * (θ : ℂ) * Complex.I))).re) +
             (∫ θ in θ0..Real.pi, (Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (Pj j) *
                Complex.exp (-((f : ℂ) * (θ : ℂ) * Complex.I))).re))) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro j _
        rw [hsplit_int _ (hcont_poly (Pj j))]; ring
      rw [hsplit_sum]
      have hpeak_part : (580 / 1000 - e1) * P0r * Real.sqrt (2 * Real.pi / g) ≤
          ∑ j ∈ Finset.Icc 0 J0, ∫ θ in (-θ0)..θ0,
            (Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (Pj j) *
              Complex.exp (-((f : ℂ) * (θ : ℂ) * Complex.I))).re := by
        rw [hsp_0, Finset.sum_insert (by simp), hP0j]
        have h0 : (580 / 1000 : ℝ) * P0r * Real.sqrt (2 * Real.pi / g) ≤
            ∫ θ in (-θ0)..θ0, (Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (polyP0 n) *
              Complex.exp (-((f : ℂ) * (θ : ℂ) * Complex.I))).re := by
          simp_rw [hP0_c_eq]; dsimp only [P0r]; rw [hP0_eq]
          rw [show (580 / 1000 : ℝ) = 58 / 100 by norm_num]
          exact hH1.1
        have h1 := Finset.sum_le_sum fun j (_ : j ∈ Finset.Icc 1 J0) =>
          hre_ge_neg_norm (Pj j) (-θ0) θ0 (by linarith)
        rw [Finset.sum_neg_distrib] at h1; linarith
      have hmid_part : -(e2 * P0r * Real.sqrt (2 * Real.pi / g)) ≤
          ∑ j ∈ Finset.Icc 0 J0,
            ((∫ θ in (-Real.pi)..(-θ0), (Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (Pj j) *
                Complex.exp (-((f : ℂ) * (θ : ℂ) * Complex.I))).re) +
             (∫ θ in θ0..Real.pi, (Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (Pj j) *
                Complex.exp (-((f : ℂ) * (θ : ℂ) * Complex.I))).re)) := by
        have h1 := Finset.sum_le_sum fun j (_ : j ∈ Finset.Icc 0 J0) =>
          add_le_add (hre_ge_neg_norm (Pj j) (-Real.pi) (-θ0) (by linarith))
            (hre_ge_neg_norm (Pj j) θ0 Real.pi (by linarith))
        simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib] at h1 ⊢
        rw [Finset.sum_add_distrib] at he2; linarith
      linarith
    linarith
  -- Now verify `e1, e2, e3` for `D`, `E`, `F` from `H1, H2, H3, H4`!
  have hpeak_nn : 0 ≤ ∫ θ in (-θ0)..θ0, ‖Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (polyP0 n)‖ :=
    intervalIntegral.integral_nonneg (by linarith) (fun _ _ => norm_nonneg _)
  have hH1_2 : ∫ θ in (-θ0)..θ0, ‖Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (polyP0 n)‖ ≤
      (129 / 100 : ℝ) * P0r * Real.sqrt (2 * Real.pi / g) := by
    simp_rw [hP0_c_eq]; dsimp only [P0r]; rw [hP0_eq]; exact hH1.2
  have hq_reg : ∀ (θ : ℝ) (k : ℕ), k ≠ 0 → (1 : ℂ) - ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ k ≠ 0 := by
    intro θ k hk h0
    have h1 : ‖((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ k‖ = 1 := by
      have : ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ k = 1 := (sub_eq_zero.mp h0).symm
      rw [this, norm_one]
    rw [norm_pow, norm_mul, Complex.norm_real, Real.norm_of_nonneg hrpos.le,
        Complex.norm_exp_ofReal_mul_I, mul_one] at h1
    linarith [pow_lt_one₀ hrpos.le hr1 hk]
  -- `ε_1` for D and E
  set bD : ℕ → ℝ := fun j => if j = 1 then 176 / 1000 else if j = 2 then 40656 / 1000000
    else if j = 3 then 10246 / 1000000 else (2695 / 1000000 : ℝ) * (31 / 100 : ℝ) ^ (j - 4)
  set bE : ℕ → ℝ := fun j => if j = 1 then 4788 / 100000 else if j = 2 then 684 / 100000
    else if j = 3 then 131 / 100000 else (284 / 1000000 : ℝ) * (335 / 1000 : ℝ) ^ (j - 4)
  have he1_D : (∑ j ∈ Finset.Icc 1 J0, ∫ θ in (-θ0)..θ0,
        ‖Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (polyD_j n j)‖) ≤
      (298 / 1000 : ℝ) * P0r * Real.sqrt (2 * Real.pi / g) := by
    have hterm : ∀ j ∈ Finset.Icc 1 J0,
        ∫ θ in (-θ0)..θ0, ‖Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (polyD_j n j)‖ ≤
          bD j * ∫ θ in (-θ0)..θ0, ‖Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (polyP0 n)‖ := by
      intro j hj; simp only [Finset.mem_Icc] at hj
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_mono_on (by linarith)
        ((hcont_norm (polyD_j n j)).intervalIntegrable _ _)
        ((continuous_const.mul (hcont_norm (polyP0 n))).intervalIntegrable _ _)
      intro θ hθ
      simp only [Pi.mul_apply]
      have hq := (h2 n j r θ hn1 hj.1 (by omega) hr0 hr1 (abs_le.mpr hθ)).1
      rw [polyD_j_aeval _ (hq_reg θ) n j]
      have hP : Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (polyP0 n) =
          ∏ k ∈ Finset.Icc 2 (n - 1), (1 + ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ k +
            ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ (2 * k)) := by
        unfold polyP0; simp only [map_prod, map_add, map_one, map_pow, Polynomial.aeval_X]
      rw [hP]; unfold termD; rw [if_pos (by omega)]; exact hq
    have hsum1 : ∑ j ∈ Finset.Icc 1 13, bD j ≤ 23081 / 100000 := by
      have h13 : Finset.Icc 1 13 = {1, 2, 3} ∪ Finset.Icc 4 13 := by decide
      have hd : Disjoint ({1, 2, 3} : Finset ℕ) (Finset.Icc 4 13) := by decide
      rw [h13, Finset.sum_union hd]
      have h123 : ∑ j ∈ ({1, 2, 3} : Finset ℕ), bD j = 226902 / 1000000 := by simp [bD]; norm_num
      have htail : ∑ j ∈ Finset.Icc 4 13, bD j = (2695 / 1000000 : ℝ) * ∑ i ∈ Finset.range 10, (31 / 100 : ℝ) ^ i := by
        rw [Finset.mul_sum]; apply Finset.sum_bij (fun j _ => j - 4)
        · intro j hj; simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢; omega
        · intro a ha b hb h; simp only [Finset.mem_Icc] at ha hb; omega
        · intro i hi; simp only [Finset.mem_range] at hi; exact ⟨i + 4, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro j hj; simp only [Finset.mem_Icc] at hj
          show (if j = 1 then _ else if j = 2 then _ else if j = 3 then _ else _) = _
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      have hgeom := geom_sum_tail_le (by norm_num : (0 : ℝ) ≤ 31 / 100) (by norm_num : (31 / 100 : ℝ) < 1) 10
      rw [h123, htail]; linarith
    have hsub : ∑ j ∈ Finset.Icc 1 J0, bD j ≤ 23081 / 100000 :=
      le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hJ0_le)
        (fun j _ _ => by dsimp only [bD]; split_ifs <;> positivity)) hsum1
    calc _ ≤ (∑ j ∈ Finset.Icc 1 J0, bD j) * ∫ θ in (-θ0)..θ0, ‖Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (polyP0 n)‖ := by
            rw [Finset.sum_mul]; exact Finset.sum_le_sum hterm
      _ ≤ (23081 / 100000 : ℝ) * ((129 / 100 : ℝ) * P0r * Real.sqrt (2 * Real.pi / g)) :=
            mul_le_mul hsub hH1_2 hpeak_nn (by norm_num)
      _ ≤ (298 / 1000 : ℝ) * P0r * Real.sqrt (2 * Real.pi / g) := by
            have hnn := mul_nonneg hP0_nn (Real.sqrt_nonneg (2 * Real.pi / g)); nlinarith only [hnn]
  have he1_E : (∑ j ∈ Finset.Icc 1 J0, ∫ θ in (-θ0)..θ0,
        ‖Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (polyE_j n j)‖) ≤
      (74 / 1000 : ℝ) * P0r * Real.sqrt (2 * Real.pi / g) := by
    have hterm : ∀ j ∈ Finset.Icc 1 J0,
        ∫ θ in (-θ0)..θ0, ‖Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (polyE_j n j)‖ ≤
          bE j * ∫ θ in (-θ0)..θ0, ‖Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (polyP0 n)‖ := by
      intro j hj; simp only [Finset.mem_Icc] at hj
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_mono_on (by linarith)
        ((hcont_norm (polyE_j n j)).intervalIntegrable _ _)
        ((continuous_const.mul (hcont_norm (polyP0 n))).intervalIntegrable _ _)
      intro θ hθ
      simp only [Pi.mul_apply]
      have hq := (h2 n j r θ hn1 hj.1 (by omega) hr0 hr1 (abs_le.mpr hθ)).2
      rw [polyE_j_aeval _ (hq_reg θ) n j]
      have hP : Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (polyP0 n) =
          ∏ k ∈ Finset.Icc 2 (n - 1), (1 + ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ k +
            ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ (2 * k)) := by
        unfold polyP0; simp only [map_prod, map_add, map_one, map_pow, Polynomial.aeval_X]
      rw [hP]
      have hED : termE ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) n j =
          ((1 - ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) /
            (1 - ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ (3 * j + 1))) *
          termD ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) n j := by
        unfold termE termD; rw [if_neg (by omega), if_pos (by omega), if_pos (by omega)]
        set z := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
        have hq3j : qfac z 1 (3 * j + 1) = qfac z 1 (3 * j) * (1 - z ^ (3 * j + 1)) := by
          rw [qfac_succ, one_mul]
        rw [hq3j]
        have h1 := hq_reg θ (3 * j + 1) (by omega)
        have h2 := qfac_ne_zero z (hq_reg θ) 1 (n - 3 * j - 1) (by omega)
        have h3 := qfac_ne_zero z (hq_reg θ) 3 (2 * j + 1) (by omega)
        have h4 := qfac_ne_zero z (hq_reg θ) 3 j (by omega)
        have halg : ∀ (A B C D E F G H : ℂ), E ≠ 0 → F ≠ 0 → G ≠ 0 → H ≠ 0 →
            A * B * C * D / (E * F * G) = (B / H) * (A * C * (D * H) / (E * F * G)) := by
          intro A B C D E F G H hE hF hG hH; field_simp [hE, hF, hG, hH]
        exact halg _ _ _ _ _ _ _ _ h2 h3 h4 h1
      rw [hED]; unfold termD; rw [if_pos (by omega)]; exact hq
    have hsum1 : ∑ j ∈ Finset.Icc 1 13, bE j ≤ 57 / 1000 := by
      have h13 : Finset.Icc 1 13 = {1, 2, 3} ∪ Finset.Icc 4 13 := by decide
      have hd : Disjoint ({1, 2, 3} : Finset ℕ) (Finset.Icc 4 13) := by decide
      rw [h13, Finset.sum_union hd]
      have h123 : ∑ j ∈ ({1, 2, 3} : Finset ℕ), bE j = 5603 / 100000 := by simp [bE]; norm_num
      have htail : ∑ j ∈ Finset.Icc 4 13, bE j = (284 / 1000000 : ℝ) * ∑ i ∈ Finset.range 10, (335 / 1000 : ℝ) ^ i := by
        rw [Finset.mul_sum]; apply Finset.sum_bij (fun j _ => j - 4)
        · intro j hj; simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢; omega
        · intro a ha b hb h; simp only [Finset.mem_Icc] at ha hb; omega
        · intro i hi; simp only [Finset.mem_range] at hi; exact ⟨i + 4, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro j hj; simp only [Finset.mem_Icc] at hj
          show (if j = 1 then _ else if j = 2 then _ else if j = 3 then _ else _) = _
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      have hgeom := geom_sum_tail_le (by norm_num : (0 : ℝ) ≤ 335 / 1000) (by norm_num : (335 / 1000 : ℝ) < 1) 10
      rw [h123, htail]; linarith
    have hsub : ∑ j ∈ Finset.Icc 1 J0, bE j ≤ 57 / 1000 :=
      le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hJ0_le)
        (fun j _ _ => by dsimp only [bE]; split_ifs <;> positivity)) hsum1
    calc _ ≤ (∑ j ∈ Finset.Icc 1 J0, bE j) * ∫ θ in (-θ0)..θ0, ‖Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (polyP0 n)‖ := by
            rw [Finset.sum_mul]; exact Finset.sum_le_sum hterm
      _ ≤ (57 / 1000 : ℝ) * ((129 / 100 : ℝ) * P0r * Real.sqrt (2 * Real.pi / g)) :=
            mul_le_mul hsub hH1_2 hpeak_nn (by norm_num)
      _ ≤ (74 / 1000 : ℝ) * P0r * Real.sqrt (2 * Real.pi / g) := by
            have hnn := mul_nonneg hP0_nn (Real.sqrt_nonneg (2 * Real.pi / g)); nlinarith only [hnn]
  have hF_le_E_pt : ∀ j ≤ J0, ∀ θ : ℝ,
      ‖Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (polyF_j n j)‖ ≤
        ‖Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (polyE_j n j)‖ := by
    intro j hj θ
    unfold polyF_j; rw [if_neg (by omega), if_pos (by omega), map_mul, map_pow, Polynomial.aeval_X,
      norm_mul, norm_pow, norm_mul, Complex.norm_real, Real.norm_of_nonneg hrpos.le,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hrpos.le hr1.le)
  have he1_F : (∑ j ∈ Finset.Icc 1 J0, ∫ θ in (-θ0)..θ0,
        ‖Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (polyF_j n j)‖) ≤
      (74 / 1000 : ℝ) * P0r * Real.sqrt (2 * Real.pi / g) :=
    le_trans (Finset.sum_le_sum fun j hj => intervalIntegral.integral_mono_on (by linarith)
      ((hcont_norm _).intervalIntegrable _ _) ((hcont_norm _).intervalIntegrable _ _)
      fun θ _ => hF_le_E_pt j (Finset.mem_Icc.mp hj).2 θ) he1_E
  -- `ε_2` for D, E, F
  have hG_int_nn : ∀ j : ℕ, 0 ≤ ∫ θ in θ0..Real.pi, G j θ := fun j =>
    intervalIntegral.integral_nonneg (by linarith) (fun θ _ => Finset.prod_nonneg fun _ _ => by positivity)
  have htildeD_le_dW : ∀ j ≤ J0, tildeD n j r ≤ dW j * P0r := by
    intro j hj
    dsimp only [P0r]
    rw [htD1_eq j (by omega), hP0_eq]
    exact hH3.2.2.2 j (by omega)
  have he2_D : (∑ j ∈ Finset.Icc 0 J0,
        ((∫ θ in (-Real.pi)..(-θ0), ‖Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (polyD_j n j)‖) +
         (∫ θ in θ0..Real.pi, ‖Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (polyD_j n j)‖))) ≤
      (245 / 1000 : ℝ) * P0r * Real.sqrt (2 * Real.pi / g) := by
    have hterm : ∀ j ∈ Finset.Icc 0 J0,
        (∫ θ in (-Real.pi)..(-θ0), ‖Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (polyD_j n j)‖) +
        (∫ θ in θ0..Real.pi, ‖Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (polyD_j n j)‖) ≤
          P0r * (dW j * (2 * ∫ θ in θ0..Real.pi, G j θ)) := by
      intro j hj; simp only [Finset.mem_Icc] at hj
      have h1 := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (by linarith : -Real.pi ≤ -θ0)
        ((hcont_norm _).intervalIntegrable _ _) ((continuous_const.mul (hcont_G j)).intervalIntegrable _ _)
        (fun θ _ => le_trans (norm_polyD_j_tail_le (by omega) hrpos hr1)
          (mul_le_mul_of_nonneg_right (htildeD_le_dW j hj.2) (Finset.prod_nonneg fun _ _ => by positivity)))
      have h2 := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (by linarith : θ0 ≤ Real.pi)
        ((hcont_norm _).intervalIntegrable _ _) ((continuous_const.mul (hcont_G j)).intervalIntegrable _ _)
        (fun θ _ => le_trans (norm_polyD_j_tail_le (by omega) hrpos hr1)
          (mul_le_mul_of_nonneg_right (htildeD_le_dW j hj.2) (Finset.prod_nonneg fun _ _ => by positivity)))
      simp only [Pi.mul_apply] at h1 h2
      rw [intervalIntegral.integral_const_mul, hG_sym j] at h1
      rw [intervalIntegral.integral_const_mul] at h2
      have hrhs : (dW j * P0r) * (∫ θ in θ0..Real.pi, G j θ) + (dW j * P0r) * (∫ θ in θ0..Real.pi, G j θ) =
          P0r * (dW j * (2 * ∫ θ in θ0..Real.pi, G j θ)) := by ring
      linarith only [h1, h2, hrhs]
    calc _ ≤ ∑ j ∈ Finset.Icc 0 J0, P0r * (dW j * (2 * ∫ θ in θ0..Real.pi, G j θ)) := Finset.sum_le_sum hterm
      _ = P0r * ∑ j ∈ Finset.Icc 0 J0, dW j * (2 * ∫ θ in θ0..Real.pi, G j θ) := (Finset.mul_sum _ _ _).symm
      _ ≤ P0r * ((245 / 1000 : ℝ) * Real.sqrt (2 * Real.pi / g)) := mul_le_mul_of_nonneg_left hH4.1 hP0_nn
      _ = (245 / 1000 : ℝ) * P0r * Real.sqrt (2 * Real.pi / g) := by ring
  have he2_E : (∑ j ∈ Finset.Icc 0 J0,
        ((∫ θ in (-Real.pi)..(-θ0), ‖Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (polyE_j n j)‖) +
         (∫ θ in θ0..Real.pi, ‖Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (polyE_j n j)‖))) ≤
      (340 / 1000 : ℝ) * P0r * Real.sqrt (2 * Real.pi / g) := by
    have htildeE_le : ∀ j ≤ J0, tildeE n j r ≤ (if j = 0 then (1 : ℝ) else 3 * dW j) * P0r := by
      intro j hj
      split_ifs with hj0
      · subst hj0; rw [tildeE_zero n (by omega) hr1, one_mul]
      · exact le_trans (tildeE_case1_le_three_tildeD (by omega) hrpos hr1)
          (by have := htildeD_le_dW j hj; linarith)
    have hterm : ∀ j ∈ Finset.Icc 0 J0,
        (∫ θ in (-Real.pi)..(-θ0), ‖Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (polyE_j n j)‖) +
        (∫ θ in θ0..Real.pi, ‖Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (polyE_j n j)‖) ≤
          P0r * ((if j = 0 then (1 : ℝ) else 3 * dW j) * (2 * ∫ θ in θ0..Real.pi, G j θ)) := by
      intro j hj; simp only [Finset.mem_Icc] at hj
      have h1 := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (by linarith : -Real.pi ≤ -θ0)
        ((hcont_norm _).intervalIntegrable _ _) ((continuous_const.mul (hcont_G j)).intervalIntegrable _ _)
        (fun θ _ => le_trans (norm_polyE_j_tail_le (by omega) (by omega) hrpos hr1)
          (mul_le_mul_of_nonneg_right (htildeE_le j hj.2) (Finset.prod_nonneg fun _ _ => by positivity)))
      have h2 := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (by linarith : θ0 ≤ Real.pi)
        ((hcont_norm _).intervalIntegrable _ _) ((continuous_const.mul (hcont_G j)).intervalIntegrable _ _)
        (fun θ _ => le_trans (norm_polyE_j_tail_le (by omega) (by omega) hrpos hr1)
          (mul_le_mul_of_nonneg_right (htildeE_le j hj.2) (Finset.prod_nonneg fun _ _ => by positivity)))
      simp only [Pi.mul_apply] at h1 h2
      rw [intervalIntegral.integral_const_mul, hG_sym j] at h1
      rw [intervalIntegral.integral_const_mul] at h2
      have hrhs : ((if j = 0 then (1 : ℝ) else 3 * dW j) * P0r) * (∫ θ in θ0..Real.pi, G j θ) +
          ((if j = 0 then (1 : ℝ) else 3 * dW j) * P0r) * (∫ θ in θ0..Real.pi, G j θ) =
          P0r * ((if j = 0 then (1 : ℝ) else 3 * dW j) * (2 * ∫ θ in θ0..Real.pi, G j θ)) := by ring
      linarith only [h1, h2, hrhs]
    calc _ ≤ ∑ j ∈ Finset.Icc 0 J0, P0r * ((if j = 0 then (1 : ℝ) else 3 * dW j) * (2 * ∫ θ in θ0..Real.pi, G j θ)) := Finset.sum_le_sum hterm
      _ = P0r * ∑ j ∈ Finset.Icc 0 J0, (if j = 0 then (1 : ℝ) else 3 * dW j) * (2 * ∫ θ in θ0..Real.pi, G j θ) := (Finset.mul_sum _ _ _).symm
      _ ≤ P0r * ((340 / 1000 : ℝ) * Real.sqrt (2 * Real.pi / g)) := mul_le_mul_of_nonneg_left hH4.2 hP0_nn
      _ = (340 / 1000 : ℝ) * P0r * Real.sqrt (2 * Real.pi / g) := by ring
  have he2_F : (∑ j ∈ Finset.Icc 0 J0,
        ((∫ θ in (-Real.pi)..(-θ0), ‖Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (polyF_j n j)‖) +
         (∫ θ in θ0..Real.pi, ‖Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (polyF_j n j)‖))) ≤
      (340 / 1000 : ℝ) * P0r * Real.sqrt (2 * Real.pi / g) :=
    le_trans (Finset.sum_le_sum fun j hj => add_le_add
      (intervalIntegral.integral_mono_on (by linarith) ((hcont_norm _).intervalIntegrable _ _) ((hcont_norm _).intervalIntegrable _ _)
        fun θ _ => hF_le_E_pt j (Finset.mem_Icc.mp hj).2 θ)
      (intervalIntegral.integral_mono_on (by linarith) ((hcont_norm _).intervalIntegrable _ _) ((hcont_norm _).intervalIntegrable _ _)
        fun θ _ => hF_le_E_pt j (Finset.mem_Icc.mp hj).2 θ)) he2_E
  -- `ε_3` for D, E, F from `saddle_e3_bounds`
  have he3 := saddle_e3_bounds h3 hn1 hn2 hr0 hr1
  refine ⟨?_, ?_, ?_⟩
  · have hD := hassemble (polyD_j n) (298 / 1000) (245 / 1000) (15 / 1000) (polyD_j_zero n (by omega)) he1_D he2_D he3.1
    rw [show (580 / 1000 - 298 / 1000 - 245 / 1000 - 15 / 1000 : ℝ) = 22 / 1000 by norm_num] at hD
    exact hD
  · have hE := hassemble (polyE_j n) (74 / 1000) (340 / 1000) (40 / 1000) (polyE_j_zero n (by omega)) he1_E he2_E he3.2.1
    rw [show (580 / 1000 - 74 / 1000 - 340 / 1000 - 40 / 1000 : ℝ) = 126 / 1000 by norm_num] at hE
    exact hE
  · have hF := hassemble (polyF_j n) (74 / 1000) (340 / 1000) (40 / 1000) (polyF_j_zero n (by omega)) he1_F he2_F he3.2.2
    rw [show (580 / 1000 - 74 / 1000 - 340 / 1000 - 40 / 1000 : ℝ) = 126 / 1000 by norm_num] at hF
    exact hF

private lemma norm_exp_I_sub_le (a b : ℝ) :
    ‖Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I)‖ ≤ |a - b| := by
  have h1 : Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I) =
      Complex.exp ((b : ℂ) * Complex.I) * (Complex.exp (((a - b : ℝ) : ℂ) * Complex.I) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]; congr 1; congr 1; push_cast; ring
  rw [h1, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hsq : ‖Complex.exp (((a - b : ℝ) : ℂ) * Complex.I) - 1‖ ^ 2 = 4 * Real.sin ((a - b) / 2) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.exp_ofReal_mul_I_re, Complex.one_re,
      Complex.sub_im, Complex.exp_ofReal_mul_I_im, Complex.one_im, sub_zero]
    have hcs := Real.sin_sq_add_cos_sq (a - b)
    have hcos2 := Real.cos_two_mul ((a - b) / 2)
    have hsc2 := Real.sin_sq_add_cos_sq ((a - b) / 2)
    rw [show 2 * ((a - b) / 2) = a - b by ring] at hcos2
    linarith [show (Real.cos (a - b) - 1) * (Real.cos (a - b) - 1) + Real.sin (a - b) * Real.sin (a - b) =
      2 - 2 * Real.cos (a - b) + (Real.sin (a - b) ^ 2 + Real.cos (a - b) ^ 2 - 1) by ring]
  have hsin : |Real.sin ((a - b) / 2)| ≤ |(a - b) / 2| := Real.abs_sin_le_abs
  have hsin_sq : 4 * Real.sin ((a - b) / 2) ^ 2 ≤ (a - b) ^ 2 := by
    have h2 := pow_le_pow_left₀ (abs_nonneg _) hsin 2
    rw [sq_abs, sq_abs] at h2; linarith
  have hsq_le : ‖Complex.exp (((a - b : ℝ) : ℂ) * Complex.I) - 1‖ ^ 2 ≤ |a - b| ^ 2 := by
    rw [hsq, sq_abs]; exact hsin_sq
  nlinarith only [hsq_le, norm_nonneg (Complex.exp (((a - b : ℝ) : ℂ) * Complex.I) - 1), abs_nonneg (a - b)]

private lemma polyDEF_mid_nonneg (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4)
    {n m : ℕ} (hn1 : 101 ≤ n) (hn2 : n ≤ 7000) (hm_lo : 460 ≤ m) (hm_hi : m ≤ (n ^ 2 - n - 2) / 2) :
    0 ≤ (polyD n).coeff m ∧ 0 ≤ (polyE n).coeff m ∧ 0 ≤ (polyF n).coeff m := by
  have hfrom_int : ∀ (P : Polynomial ℤ) {r : ℝ}, 0 < r →
      0 < (∫ θ in (-Real.pi)..Real.pi, (Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) P *
        Complex.exp (-((m : ℂ) * (θ : ℂ) * Complex.I))).re) → 0 ≤ P.coeff m := by
    intro P r hr hint
    have hcoeff := poly_coeff_eq_fourier P hr m
    have hpos : (0 : ℝ) < (P.coeff m : ℝ) := by rw [hcoeff]; positivity
    have hpos_z : (0 : ℤ) < P.coeff m := by exact_mod_cast hpos
    omega
  by_cases hlt : m < (n ^ 2 - n - 2) / 2
  · obtain ⟨r, hr0, hr1, hfr⟩ := exists_saddle_radius_460 hn1 hm_lo hlt
    have hrpos : 0 < r := by linarith
    have hs := saddle_integral_pos h1 h2 h3 h4 hn1 hn2 hr0 hr1
    have hg_pos : 0 < gSaddle n r := gSaddle_pos hn1 hrpos
    have hP0_pos : 0 < Polynomial.aeval r (polyP0 n) := by
      unfold polyP0; simp only [map_prod, map_add, map_one, map_pow, Polynomial.aeval_X]
      exact Finset.prod_pos fun _ _ => by positivity
    have hsq_pos : 0 < Real.sqrt (2 * Real.pi / gSaddle n r) := Real.sqrt_pos.mpr (by positivity)
    rw [hfr] at hs
    exact ⟨hfrom_int _ hrpos (lt_of_lt_of_le (by positivity) hs.1),
           hfrom_int _ hrpos (lt_of_lt_of_le (by positivity) hs.2.1),
           hfrom_int _ hrpos (lt_of_lt_of_le (by positivity) hs.2.2)⟩
  · have hm_eq : m = (n ^ 2 - n - 2) / 2 := by omega
    -- Choose `r ∈ [95183/100000, 1)` close enough to `1` so `|fSaddle n r - m|` is tiny
    set r0 : ℝ := 95183 / 100000
    have hP0_r0 : 0 < Polynomial.aeval r0 (polyP0 n) := by
      unfold polyP0; simp only [map_prod, map_add, map_one, map_pow, Polynomial.aeval_X]
      exact Finset.prod_pos fun _ _ => by positivity
    set c0 : ℝ := (22 / 1000 : ℝ) * Polynomial.aeval r0 (polyP0 n) *
      Real.sqrt (2 * Real.pi / ((2 / 9 : ℝ) * (n : ℝ) ^ 3))
    have hc0_pos : 0 < c0 := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hsq : 0 < Real.sqrt (2 * Real.pi / ((2 / 9 : ℝ) * (n : ℝ) ^ 3)) := Real.sqrt_pos.mpr (by positivity)
      dsimp only [c0]; positivity
    have hpoly_close : ∀ (P : Polynomial ℤ),
        (∀ r : ℝ, r0 ≤ r → r < 1 →
          (22 / 1000 : ℝ) * Polynomial.aeval r (polyP0 n) * Real.sqrt (2 * Real.pi / gSaddle n r) ≤
            ∫ θ in (-Real.pi)..Real.pi, (Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) P *
              Complex.exp (-((fSaddle n r : ℂ) * (θ : ℂ) * Complex.I))).re) →
        0 ≤ P.coeff m := by
      intro P hlb
      set MP : ℝ := 1 + ∑ j ∈ Finset.range (P.natDegree + 1), |(P.coeff j : ℝ)|
      have hMP_pos : 0 < MP := by
        have : 0 ≤ ∑ j ∈ Finset.range (P.natDegree + 1), |(P.coeff j : ℝ)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
        dsimp only [MP]; linarith
      set ε : ℝ := c0 / (4 * Real.pi ^ 2 * MP)
      have hε_pos : 0 < ε := by positivity
      have hcont := Metric.continuousOn_iff.mp (fSaddle_continuousOn n) 1 ⟨by norm_num, le_refl 1⟩ ε hε_pos
      obtain ⟨δ, hδ_pos, hδ⟩ := hcont
      set r : ℝ := max r0 (1 - min (δ / 2) (1 / 100))
      have hr0_le : r0 ≤ r := le_max_left _ _
      have hr1 : r < 1 := by
        dsimp only [r]; rw [max_lt_iff]; refine ⟨by dsimp only [r0]; norm_num, ?_⟩
        have : 0 < min (δ / 2) (1 / 100) := lt_min (by linarith) (by norm_num)
        linarith
      have hrpos : 0 < r := by linarith [show (0 : ℝ) < r0 by dsimp only [r0]; norm_num]
      have hdist : dist r 1 < δ := by
        rw [Real.dist_eq, abs_of_neg (by linarith)]
        have h1 : 1 - min (δ / 2) (1 / 100) ≤ r := le_max_right _ _
        have h2 : min (δ / 2) (1 / 100) ≤ δ / 2 := min_le_left _ _
        linarith
      have hf_diff : |fSaddle n r - (m : ℝ)| < ε := by
        have h1 := hδ r ⟨by linarith, hr1.le⟩ hdist
        rw [Real.dist_eq, fSaddle_one (by omega), ← hm_eq] at h1
        exact h1
      have hP_bd : ∀ θ : ℝ, ‖Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) P‖ ≤ MP := by
        intro θ
        rw [Polynomial.aeval_eq_sum_range]
        calc ‖∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j • ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ j‖
            ≤ ∑ j ∈ Finset.range (P.natDegree + 1), ‖P.coeff j • ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ j‖ :=
              norm_sum_le _ _
          _ ≤ ∑ j ∈ Finset.range (P.natDegree + 1), |(P.coeff j : ℝ)| := by
              apply Finset.sum_le_sum; intro j _
              rw [zsmul_eq_mul, norm_mul, Complex.norm_intCast, norm_pow, norm_mul, Complex.norm_real,
                  Real.norm_of_nonneg hrpos.le, Complex.norm_exp_ofReal_mul_I, mul_one]
              exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hrpos.le hr1.le)
          _ ≤ MP := by dsimp only [MP]; linarith
      have hdiff_int : |(∫ θ in (-Real.pi)..Real.pi, (Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) P *
            Complex.exp (-((fSaddle n r : ℂ) * (θ : ℂ) * Complex.I))).re) -
          (∫ θ in (-Real.pi)..Real.pi, (Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) P *
            Complex.exp (-((m : ℂ) * (θ : ℂ) * Complex.I))).re)| ≤ c0 / 2 := by
        have hcont1 : Continuous fun θ : ℝ => (Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) P *
            Complex.exp (-((fSaddle n r : ℂ) * (θ : ℂ) * Complex.I))).re :=
          Complex.continuous_re.comp (((Polynomial.continuous_aeval P).comp
            (continuous_const.mul (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)))).mul
            (Complex.continuous_exp.comp (((continuous_const.mul Complex.continuous_ofReal).mul continuous_const).neg)))
        have hcont2 : Continuous fun θ : ℝ => (Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) P *
            Complex.exp (-((m : ℂ) * (θ : ℂ) * Complex.I))).re :=
          Complex.continuous_re.comp (((Polynomial.continuous_aeval P).comp
            (continuous_const.mul (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)))).mul
            (Complex.continuous_exp.comp (((continuous_const.mul Complex.continuous_ofReal).mul continuous_const).neg)))
        rw [← intervalIntegral.integral_sub (hcont1.intervalIntegrable _ _) (hcont2.intervalIntegrable _ _)]
        have habs := intervalIntegral.abs_integral_le_integral_abs (μ := MeasureTheory.volume)
          (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)
          (f := fun θ => (Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) P *
            Complex.exp (-((fSaddle n r : ℂ) * (θ : ℂ) * Complex.I))).re -
            (Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) P *
            Complex.exp (-((m : ℂ) * (θ : ℂ) * Complex.I))).re)
        have hpt : ∀ θ ∈ Set.Icc (-Real.pi) Real.pi,
            |(Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) P *
              Complex.exp (-((fSaddle n r : ℂ) * (θ : ℂ) * Complex.I))).re -
             (Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) P *
              Complex.exp (-((m : ℂ) * (θ : ℂ) * Complex.I))).re| ≤ MP * (Real.pi * ε) := by
          intro θ hθ
          rw [← Complex.sub_re, ← mul_sub]
          calc |(_ : ℂ).re| ≤ ‖Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) P *
                  (Complex.exp (-((fSaddle n r : ℂ) * (θ : ℂ) * Complex.I)) -
                   Complex.exp (-((m : ℂ) * (θ : ℂ) * Complex.I)))‖ := Complex.abs_re_le_norm _
            _ = ‖Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) P‖ *
                  ‖Complex.exp (((-(fSaddle n r * θ) : ℝ) : ℂ) * Complex.I) -
                   Complex.exp (((-((m : ℝ) * θ) : ℝ) : ℂ) * Complex.I)‖ := by
                  have he1 : -((fSaddle n r : ℂ) * (θ : ℂ) * Complex.I) = (((-(fSaddle n r * θ) : ℝ) : ℂ) * Complex.I) := by
                    push_cast; ring
                  have he2 : -((m : ℂ) * (θ : ℂ) * Complex.I) = (((-((m : ℝ) * θ) : ℝ) : ℂ) * Complex.I) := by
                    push_cast; ring
                  rw [norm_mul, he1, he2]
            _ ≤ MP * |-(fSaddle n r * θ) - -((m : ℝ) * θ)| :=
                  mul_le_mul (hP_bd θ) (norm_exp_I_sub_le _ _) (norm_nonneg _) hMP_pos.le
            _ = MP * (|θ| * |fSaddle n r - (m : ℝ)|) := by
                  congr 1; rw [show -(fSaddle n r * θ) - -((m : ℝ) * θ) = -(θ * (fSaddle n r - (m : ℝ))) by ring,
                    abs_neg, abs_mul]
            _ ≤ MP * (Real.pi * ε) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul (abs_le.mpr hθ) hf_diff.le (abs_nonneg _) Real.pi_pos.le) hMP_pos.le
        have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume)
          (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)
          ((hcont1.sub hcont2).abs.intervalIntegrable (μ := MeasureTheory.volume) _ _)
          (intervalIntegrable_const (μ := MeasureTheory.volume)) hpt
        rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
        simp only [Pi.sub_apply] at hmono
        have hval : (Real.pi - -Real.pi) * (MP * (Real.pi * ε)) = c0 / 2 := by
          dsimp only [ε]; field_simp [Real.pi_pos.ne', hMP_pos.ne']; ring
        linarith only [habs, hmono, hval]
      have hlb_c0 : c0 ≤ (22 / 1000 : ℝ) * Polynomial.aeval r (polyP0 n) * Real.sqrt (2 * Real.pi / gSaddle n r) := by
        have hP_mono : Polynomial.aeval r0 (polyP0 n) ≤ Polynomial.aeval r (polyP0 n) := by
          unfold polyP0; simp only [map_prod, map_add, map_one, map_pow, Polynomial.aeval_X]
          exact Finset.prod_le_prod (fun _ _ => by positivity) fun k _ => by
            have h1 := pow_le_pow_left₀ (by dsimp only [r0]; norm_num) hr0_le k
            have h2 := pow_le_pow_left₀ (by dsimp only [r0]; norm_num) hr0_le (2 * k)
            linarith
        have hsq_mono : Real.sqrt (2 * Real.pi / ((2 / 9 : ℝ) * (n : ℝ) ^ 3)) ≤ Real.sqrt (2 * Real.pi / gSaddle n r) :=
          Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (by positivity) (gSaddle_pos hn1 hrpos) (gSaddle_le_n3 hrpos.le))
        dsimp only [c0]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hP_mono (by norm_num)) hsq_mono (Real.sqrt_nonneg _)
          (mul_nonneg (by norm_num) (le_trans hP0_r0.le hP_mono))
      have hlb_r := hlb r hr0_le hr1
      have hlt_int : 0 < ∫ θ in (-Real.pi)..Real.pi, (Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) P *
          Complex.exp (-((m : ℂ) * (θ : ℂ) * Complex.I))).re := by
        have := (abs_le.mp hdiff_int).2; linarith
      exact hfrom_int P hrpos hlt_int
    refine ⟨hpoly_close (polyD n) (fun r hr0 hr1 => (saddle_integral_pos h1 h2 h3 h4 hn1 hn2 hr0 hr1).1),
            hpoly_close (polyE n) (fun r hr0 hr1 => le_trans (by
              have hP0_nn : 0 ≤ Polynomial.aeval r (polyP0 n) := by
                unfold polyP0; simp only [map_prod, map_add, map_one, map_pow, Polynomial.aeval_X]
                exact Finset.prod_nonneg fun _ _ => by positivity
              have hnn := mul_nonneg hP0_nn (Real.sqrt_nonneg (2 * Real.pi / gSaddle n r)); nlinarith only [hnn])
              (saddle_integral_pos h1 h2 h3 h4 hn1 hn2 hr0 hr1).2.1),
            hpoly_close (polyF n) (fun r hr0 hr1 => le_trans (by
              have hP0_nn : 0 ≤ Polynomial.aeval r (polyP0 n) := by
                unfold polyP0; simp only [map_prod, map_add, map_one, map_pow, Polynomial.aeval_X]
                exact Finset.prod_nonneg fun _ _ => by positivity
              have hnn := mul_nonneg hP0_nn (Real.sqrt_nonneg (2 * Real.pi / gSaddle n r)); nlinarith only [hnn])
              (saddle_integral_pos h1 h2 h3 h4 hn1 hn2 hr0 hr1).2.2)⟩

end Helpers

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_29233_R1_H1_R1.H2 := by
  intro h1 h2 h3 h4 n m hn1 hn2 hle500 hge501
  change (borweinPoly n).coeff (3 * m + 1) ≤ 0
  suffices hB : 0 ≤ (polyB n).coeff m by
    have hEq := polyB_coeff n m; linarith
  rw [polyB_eq_D_add_E n]
  have hB_exp : (Polynomial.X * (1 + Polynomial.X ^ n) * polyD n + polyE n).coeff m =
      (if 1 ≤ m then (polyD n).coeff (m - 1) else 0) +
      (if n + 1 ≤ m then (polyD n).coeff (m - n - 1) else 0) +
      (polyE n).coeff m := by
    have hrew : Polynomial.X * (1 + Polynomial.X ^ n) * polyD n + polyE n =
        Polynomial.X ^ 1 * polyD n + Polynomial.X ^ (n + 1) * polyD n + polyE n := by
      rw [pow_one, pow_succ]; ring
    rw [hrew, Polynomial.coeff_add, Polynomial.coeff_add,
        Polynomial.coeff_X_pow_mul', Polynomial.coeff_X_pow_mul', show m - (n + 1) = m - n - 1 by omega]
  rw [hB_exp]
  have hD_pal := polyD_deg_and_palindromic (n := n) (by omega)
  have hE_rec := polyE_deg_and_reciprocal (n := n) (by omega)
  have hD_any : ∀ t : ℕ, (n ≤ 500 → 460 ≤ t ∧ (t ≤ n ^ 2 - n - 2 → 460 ≤ n ^ 2 - n - 2 - t)) →
      0 ≤ (polyD n).coeff t := by
    intro t ht
    by_cases hgt : n ^ 2 - n - 2 < t
    · rw [hD_pal.1 t hgt]
    · by_cases hhalf : t ≤ (n ^ 2 - n - 2) / 2
      · by_cases h460 : 460 ≤ t
        · exact (polyDEF_mid_nonneg h1 h2 h3 h4 hn1 hn2 h460 hhalf).1
        · have hn501 : 501 ≤ n := by by_contra hc; have := (ht (by omega)).1; omega
          exact polyD_head_nonneg_500 hn501 (by omega)
      · rw [← hD_pal.2 t (by omega)]
        by_cases h460 : 460 ≤ n ^ 2 - n - 2 - t
        · exact (polyDEF_mid_nonneg h1 h2 h3 h4 hn1 hn2 h460 (by omega)).1
        · have hn501 : 501 ≤ n := by by_contra hc; have := (ht (by omega)).2 (by omega); omega
          exact polyD_head_nonneg_500 hn501 (by omega)
  have h1_nn : 0 ≤ if 1 ≤ m then (polyD n).coeff (m - 1) else 0 := by
    split_ifs with hm1
    · exact hD_any (m - 1) (fun h500 => by have := hle500 h500; exact ⟨by omega, fun _ => by omega⟩)
    · exact le_refl 0
  have h2_nn : 0 ≤ if n + 1 ≤ m then (polyD n).coeff (m - n - 1) else 0 := by
    split_ifs with hmn
    · exact hD_any (m - n - 1) (fun h500 => by have := hle500 h500; exact ⟨by omega, fun _ => by omega⟩)
    · exact le_refl 0
  have h3_nn : 0 ≤ (polyE n).coeff m := by
    by_cases hgt : n ^ 2 - n - 2 < m
    · rw [hE_rec.1 m hgt]
    · by_cases hhalf : m ≤ (n ^ 2 - n - 2) / 2
      · have h460 : 460 ≤ m := by
          by_cases h500 : n ≤ 500
          · have := hle500 h500; omega
          · have := hge501 (by omega); omega
        exact (polyDEF_mid_nonneg h1 h2 h3 h4 hn1 hn2 h460 hhalf).2.1
      · rw [← show n ^ 2 - n - 2 - (n ^ 2 - n - 2 - m) = m by omega, hE_rec.2 (n ^ 2 - n - 2 - m) (by omega)]
        by_cases h460 : 460 ≤ n ^ 2 - n - 2 - m
        · exact (polyDEF_mid_nonneg h1 h2 h3 h4 hn1 hn2 h460 (by omega)).2.2
        · have hn501 : 501 ≤ n := by by_contra hc; have := hle500 (by omega); omega
          exact polyF_head_nonneg_500 hn501 (by omega)
  linarith

end OMA.R_mo_29233_R1_H1_R1_H2_R1
end ASM1

/- ===== verbatim: proofs/mo-29233.R1.H1.R1.H2.R1.H1.lean (import lines dropped, final theorem renamed) ===== -/
section ASM2

/-!
Proves `OMA.R_mo_29233_R1_H1_R1_H2_R1.H1`: uniform primary-peak lower bound
`(58/100) * P_0(r) * √(2π / g) ≤ ∫_{-θ_0}^{θ_0} Re(P_0(r e^{iθ}) e^{-i f θ}) dθ`
and modulus upper bound `∫_{-θ_0}^{θ_0} ‖P_0(r e^{iθ})‖ dθ ≤ (129/100) * P_0(r) * √(2π / g)`
for all `n ≥ 101` and `r ∈ [95183/100000, 1)`.
-/

namespace BorweinH1

open Finset Polynomial

noncomputable def polyP0 (n : ℕ) : Polynomial ℤ :=
  ∏ k ∈ Finset.Icc 2 (n - 1), (1 + (Polynomial.X : Polynomial ℤ) ^ k + Polynomial.X ^ (2 * k))

private lemma two_mul_tri (m : ℕ) : 2 * (m * (m + 1) / 2) = m * (m + 1) := by
  have h := Nat.even_mul_succ_self m
  obtain ⟨k, hk⟩ := h
  omega

-- ---- Section 4A: Fourier Orthogonality, Saddle Functions, and Radius Bound ----

private lemma integral_cos_int_mul (d : ℤ) :
    ∫ θ in (-Real.pi)..Real.pi, Real.cos ((d : ℝ) * θ) =
      if d = 0 then 2 * Real.pi else 0 := by
  by_cases hd : d = 0
  · subst hd
    simp only [Int.cast_zero, zero_mul, Real.cos_zero, ↓reduceIte,
      intervalIntegral.integral_const, smul_eq_mul, mul_one]
    ring
  · rw [if_neg hd]
    have hdR : (d : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hd
    have hderiv : ∀ x ∈ Set.uIcc (-Real.pi) Real.pi,
        HasDerivAt (fun θ => Real.sin ((d : ℝ) * θ) / (d : ℝ)) (Real.cos ((d : ℝ) * x)) x := by
      intro x _
      have h1 : HasDerivAt (fun θ => (d : ℝ) * θ) (d : ℝ) x := by
        simpa using (hasDerivAt_id x).const_mul (d : ℝ)
      have h2 := (Real.hasDerivAt_sin ((d : ℝ) * x)).comp x h1
      have h3 := h2.div_const (d : ℝ)
      have h4 : Real.cos ((d : ℝ) * x) * (d : ℝ) / (d : ℝ) = Real.cos ((d : ℝ) * x) :=
        mul_div_cancel_right₀ _ hdR
      rwa [h4] at h3
    have hint : IntervalIntegrable (fun θ => Real.cos ((d : ℝ) * θ)) MeasureTheory.volume
        (-Real.pi) Real.pi :=
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have h1 : Real.sin ((d : ℝ) * Real.pi) = 0 := Real.sin_int_mul_pi d
    have h2 : Real.sin ((d : ℝ) * (-Real.pi)) = 0 := by
      rw [mul_neg, Real.sin_neg, h1, neg_zero]
    rw [h1, h2]; ring

/-- Fourier orthogonality for any `P : Polynomial ℤ`, `r > 0`, `m : ℕ`. -/
lemma poly_coeff_eq_fourier (P : Polynomial ℤ) {r : ℝ} (hr : 0 < r) (m : ℕ) :
    (P.coeff m : ℝ) = (r ^ m)⁻¹ / (2 * Real.pi) *
      ∫ θ in (-Real.pi)..Real.pi,
        (Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) P *
          Complex.exp (-((m : ℂ) * (θ : ℂ) * Complex.I))).re := by
  set N := max (P.natDegree + 1) (m + 1)
  have hpoint : ∀ θ : ℝ,
      (Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) P *
        Complex.exp (-((m : ℂ) * (θ : ℂ) * Complex.I))).re =
      ∑ k ∈ Finset.range N, (P.coeff k : ℝ) * r ^ k *
        Real.cos ((((k : ℤ) - (m : ℤ) : ℤ) : ℝ) * θ) := by
    intro θ
    have haev : Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) P =
        ∑ k ∈ Finset.range N, (P.coeff k : ℂ) * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ k := by
      rw [Polynomial.aeval_eq_sum_range' (show P.natDegree < N by omega)]
      apply Finset.sum_congr rfl; intro k _
      simp [Algebra.smul_def]
    rw [haev, Finset.sum_mul, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [mul_pow, ← Complex.exp_nat_mul]
    have hmul : (P.coeff k : ℂ) * ((r : ℂ) ^ k * Complex.exp ((k : ℂ) * ((θ : ℂ) * Complex.I))) *
          Complex.exp (-((m : ℂ) * (θ : ℂ) * Complex.I)) =
        (((P.coeff k : ℝ) * r ^ k : ℝ) : ℂ) *
          Complex.exp ((((((k : ℤ) - (m : ℤ) : ℤ) : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
      rw [mul_assoc, mul_assoc, ← Complex.exp_add, ← mul_assoc]
      push_cast
      congr 1; congr 1
      ring
    rw [hmul, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  simp_rw [hpoint]
  rw [intervalIntegral.integral_finsetSum]
  · have hterm : ∀ k ∈ Finset.range N,
        (∫ θ in (-Real.pi)..Real.pi, (P.coeff k : ℝ) * r ^ k *
          Real.cos ((((k : ℤ) - (m : ℤ) : ℤ) : ℝ) * θ)) =
        if k = m then (P.coeff m : ℝ) * r ^ m * (2 * Real.pi) else 0 := by
      intro k _
      rw [intervalIntegral.integral_const_mul, integral_cos_int_mul]
      by_cases hkm : k = m
      · subst hkm; simp
      · have hne : (k : ℤ) - (m : ℤ) ≠ 0 := by omega
        rw [if_neg hne, if_neg hkm, mul_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.range N) m,
        if_pos (Finset.mem_range.mpr (by omega))]
    have hrm : r ^ m ≠ 0 := pow_ne_zero m hr.ne'
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
    field_simp [hrm, hpi]
  · intro k _
    exact (continuous_const.mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _

/-- Saddle-point helper functions `hFn`, `wFn`, `fSaddle`, `gSaddle`, `LSaddle`, `Xp`. -/
noncomputable def hFn (x : ℝ) : ℝ := (x + 2 * x ^ 2) / (1 + x + x ^ 2)

noncomputable def wFn (x : ℝ) : ℝ := (1 + 4 * x + x ^ 2) / (1 + x + x ^ 2) ^ 2

noncomputable def fSaddle (n : ℕ) (r : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 2 (n - 1), (k : ℝ) * hFn (r ^ k)

noncomputable def gSaddle (n : ℕ) (r : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 2 (n - 1), (k : ℝ) ^ 2 * r ^ k * wFn (r ^ k)

noncomputable def LSaddle (n : ℕ) (r : ℝ) : ℝ := (1 - r ^ n) / (1 - r)

noncomputable def Xp (n p : ℕ) (r : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 2 (n - 1), (k : ℝ) ^ p * r ^ k

private lemma one_add_x_add_sq_pos {x : ℝ} (hx : 0 ≤ x) : 0 < 1 + x + x ^ 2 := by nlinarith

lemma hFn_le {x : ℝ} (hx : 0 ≤ x) : hFn x ≤ (29 / 25 : ℝ) * x := by
  unfold hFn
  rw [div_le_iff₀ (one_add_x_add_sq_pos hx)]
  have hsq : 0 ≤ (29 * x - 21 / 2) ^ 2 + 23 / 4 := by positivity
  nlinarith

lemma wFn_ge {x : ℝ} (hx : 0 ≤ x) : 1 - x ^ 2 / 3 ≤ wFn x := by
  unfold wFn
  rw [le_div_iff₀ (pow_pos (one_add_x_add_sq_pos hx) 2)]
  have h1 : 0 ≤ x * (1 - x) ^ 2 * (6 + 7 * x + 4 * x ^ 2 + x ^ 3) := by positivity
  nlinarith

lemma wFn_ge_two_thirds {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : (2 / 3 : ℝ) ≤ wFn x := by
  have h1 := wFn_ge hx0
  have h2 : x ^ 2 ≤ 1 := by nlinarith
  linarith

lemma wFn_le (x : ℝ) : wFn x ≤ 6 / 5 := by
  unfold wFn
  have hden : 0 < (1 + x + x ^ 2) ^ 2 := by
    have : 0 < 1 + x + x ^ 2 := by nlinarith [sq_nonneg (x + 1 / 2)]
    positivity
  rw [div_le_iff₀ hden]
  have hsos : 6 * (1 + x + x ^ 2) ^ 2 - 5 * (1 + 4 * x + x ^ 2) =
      (1 - 4 * x - (3 / 2 : ℝ) * x ^ 2) ^ 2 + (15 / 4 : ℝ) * x ^ 4 := by ring
  have hnn : 0 ≤ (1 - 4 * x - (3 / 2 : ℝ) * x ^ 2) ^ 2 + (15 / 4 : ℝ) * x ^ 4 := by positivity
  linarith

lemma mul_wFn_le {x : ℝ} (hx : 0 ≤ x) : x * wFn x ≤ 2 / 3 := by
  unfold wFn
  have hden : 0 < (1 + x + x ^ 2) ^ 2 := pow_pos (one_add_x_add_sq_pos hx) 2
  rw [mul_div_assoc', div_le_iff₀ hden]
  have hid : 2 * (1 + x + x ^ 2) ^ 2 - 3 * (x * (1 + 4 * x + x ^ 2)) =
      (1 - x) ^ 2 * (2 * x ^ 2 + 5 * x + 2) := by ring
  have hnn : 0 ≤ (1 - x) ^ 2 * (2 * x ^ 2 + 5 * x + 2) := by positivity
  linarith

lemma sum_k_mul_pow_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ k ∈ Finset.range N, (k : ℝ) * r ^ k ≤ r / (1 - r) ^ 2 := by
  have h1r : 0 < 1 - r := by linarith
  rw [le_div_iff₀ (pow_pos h1r 2)]
  have hid : ∀ M : ℕ, (∑ k ∈ Finset.range M, (k : ℝ) * r ^ k) * (1 - r) ^ 2 =
      r * (1 - r ^ M) - (M : ℝ) * r ^ M * (1 - r) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, add_mul, ih]
      push_cast
      rw [pow_succ]
      ring
  rw [hid N]
  have h1 : 0 ≤ r ^ (N + 1) := pow_nonneg hr0 (N + 1)
  have h2 : 0 ≤ (N : ℝ) * r ^ N * (1 - r) := by positivity
  have h3 : r * (1 - r ^ N) = r - r ^ (N + 1) := by rw [pow_succ]; ring
  linarith

lemma fSaddle_le {n : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    fSaddle n r ≤ (29 / 25 : ℝ) * r / (1 - r) ^ 2 := by
  unfold fSaddle
  calc ∑ k ∈ Finset.Icc 2 (n - 1), (k : ℝ) * hFn (r ^ k)
      ≤ ∑ k ∈ Finset.Icc 2 (n - 1), (k : ℝ) * ((29 / 25 : ℝ) * r ^ k) := by
        apply Finset.sum_le_sum; intro k _
        exact mul_le_mul_of_nonneg_left (hFn_le (pow_nonneg hr0 k)) (Nat.cast_nonneg k)
    _ = (29 / 25 : ℝ) * ∑ k ∈ Finset.Icc 2 (n - 1), (k : ℝ) * r ^ k := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
    _ ≤ (29 / 25 : ℝ) * ∑ k ∈ Finset.range n, (k : ℝ) * r ^ k := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro k hk; simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega
        · intro k _ _; positivity
    _ ≤ (29 / 25 : ℝ) * (r / (1 - r) ^ 2) :=
        mul_le_mul_of_nonneg_left (sum_k_mul_pow_le hr0 hr1 n) (by norm_num)
    _ = (29 / 25 : ℝ) * r / (1 - r) ^ 2 := by ring

lemma radius_lower_bound {n m : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hm : 0 < m)
    (hf : (m : ℝ) ≤ fSaddle n r) :
    1 - r < Real.sqrt ((29 / 25 : ℝ) / m) := by
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h1r : 0 < 1 - r := by linarith
  have hle := le_trans hf (fSaddle_le hr0 hr1)
  have hlt : (m : ℝ) < (29 / 25 : ℝ) / (1 - r) ^ 2 := by
    have : (29 / 25 : ℝ) * r / (1 - r) ^ 2 < (29 / 25 : ℝ) / (1 - r) ^ 2 := by
      apply div_lt_div_of_pos_right _ (pow_pos h1r 2)
      linarith
    linarith
  have hsq : (1 - r) ^ 2 < (29 / 25 : ℝ) / m := by
    rw [lt_div_iff₀ (pow_pos h1r 2)] at hlt
    rw [lt_div_iff₀ hmR]
    linarith
  calc 1 - r = Real.sqrt ((1 - r) ^ 2) := (Real.sqrt_sq h1r.le).symm
    _ < Real.sqrt ((29 / 25 : ℝ) / m) := Real.sqrt_lt_sqrt (sq_nonneg _) hsq

lemma fSaddle_zero (n : ℕ) : fSaddle n 0 = 0 := by
  unfold fSaddle hFn
  apply Finset.sum_eq_zero; intro k hk
  simp only [Finset.mem_Icc] at hk
  rw [zero_pow (by omega : k ≠ 0)]; simp

lemma fSaddle_one {n : ℕ} (hn : 2 ≤ n) :
    fSaddle n 1 = (((n ^ 2 - n - 2) / 2 : ℕ) : ℝ) := by
  unfold fSaddle hFn
  have hsum : ∑ k ∈ Finset.Icc 2 (n - 1), (k : ℝ) * ((1 ^ k + 2 * (1 ^ k) ^ 2) / (1 + 1 ^ k + (1 ^ k) ^ 2)) =
      ∑ k ∈ Finset.Icc 2 (n - 1), (k : ℝ) := by
    apply Finset.sum_congr rfl; intro k _; norm_num
  rw [hsum]
  have hnat : ∑ k ∈ Finset.Icc 2 (n - 1), k = (n ^ 2 - n - 2) / 2 := by
    have hsplit : Finset.range n = insert 0 (insert 1 (Finset.Icc 2 (n - 1))) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    have hsum_range := Finset.sum_range_id n
    rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)] at hsum_range
    have hmul : n * (n - 1) = n ^ 2 - n := by
      zify [show 1 ≤ n by omega, show n ≤ n ^ 2 by nlinarith]; ring
    rw [hmul] at hsum_range
    have hge : 2 ≤ n ^ 2 - n := by
      have : n + 2 ≤ n ^ 2 := by nlinarith
      omega
    omega
  rw [← hnat, Nat.cast_sum]

lemma fSaddle_continuousOn (n : ℕ) : ContinuousOn (fSaddle n) (Set.Icc 0 1) := by
  unfold fSaddle hFn
  apply continuousOn_finsetSum; intro k _
  apply ContinuousOn.mul continuousOn_const
  apply ContinuousOn.div
  · exact ((continuous_pow k).add (continuous_const.mul ((continuous_pow k).pow 2))).continuousOn
  · exact ((continuous_const.add (continuous_pow k)).add ((continuous_pow k).pow 2)).continuousOn
  · intro r hr; exact (one_add_x_add_sq_pos (pow_nonneg hr.1 k)).ne'

lemma exists_saddle_radius {n m : ℕ} (hn : 101 ≤ n) (hm_lo : max 500 n ≤ m)
    (hm_hi : m < (n ^ 2 - n - 2) / 2) :
    ∃ r : ℝ, (95183 / 100000 : ℝ) ≤ r ∧ r < 1 ∧ fSaddle n r = m := by
  have hcont := fSaddle_continuousOn n
  have h0 : fSaddle n 0 = 0 := fSaddle_zero n
  have h1 : fSaddle n 1 = (((n ^ 2 - n - 2) / 2 : ℕ) : ℝ) := fSaddle_one (by omega)
  have hmem : (m : ℝ) ∈ Set.Icc (fSaddle n 0) (fSaddle n 1) := by
    rw [h0, h1]
    exact ⟨Nat.cast_nonneg m, by exact_mod_cast hm_hi.le⟩
  obtain ⟨r, hr_mem, hfr⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hcont hmem
  have hr1 : r < 1 := by
    rcases eq_or_lt_of_le hr_mem.2 with rfl | hlt
    · rw [h1] at hfr
      have : m = (n ^ 2 - n - 2) / 2 := by exact_mod_cast hfr.symm
      omega
    · exact hlt
  have hrad := radius_lower_bound hr_mem.1 hr1 (by omega : 0 < m) hfr.symm.le
  have h500 : (500 : ℝ) ≤ m := by exact_mod_cast (show 500 ≤ m by omega)
  have hsq_le : Real.sqrt ((29 / 25 : ℝ) / m) ≤ Real.sqrt ((29 / 25 : ℝ) / 500) := by
    apply Real.sqrt_le_sqrt
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) h500
  have hnum : Real.sqrt ((29 / 25 : ℝ) / 500) ≤ 4817 / 100000 := by
    rw [Real.sqrt_le_iff]
    norm_num
  exact ⟨r, by linarith, hr1, hfr⟩

-- ---- Section 4B: Elementary Sum Inequalities ----

lemma LSaddle_eq_sum {n : ℕ} {r : ℝ} (hr : r ≠ 1) :
    LSaddle n r = ∑ k ∈ Finset.range n, r ^ k := by
  unfold LSaddle
  rw [geom_sum_eq hr]
  have hne : r - 1 ≠ 0 := sub_ne_zero.mpr hr
  have hne' : 1 - r ≠ 0 := sub_ne_zero.mpr hr.symm
  field_simp [hne, hne']; ring

lemma LSaddle_ge_of_r_ge {n : ℕ} {r : ℝ} (hn : 101 ≤ n) (hr0 : (95183 / 100000 : ℝ) ≤ r)
    (hr1 : r < 1) : (206 / 10 : ℝ) ≤ LSaddle n r := by
  rw [LSaddle_eq_sum hr1.ne]
  have hsub : Finset.range 101 ⊆ Finset.range n := Finset.range_mono hn
  have hge1 : ∑ k ∈ Finset.range 101, (95183 / 100000 : ℝ) ^ k ≤ ∑ k ∈ Finset.range n, r ^ k := by
    calc ∑ k ∈ Finset.range 101, (95183 / 100000 : ℝ) ^ k
        ≤ ∑ k ∈ Finset.range 101, r ^ k :=
          Finset.sum_le_sum fun k _ => pow_le_pow_left₀ (by norm_num) hr0 k
      _ ≤ ∑ k ∈ Finset.range n, r ^ k :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => pow_nonneg (by linarith) k
  have hgeom : ∑ k ∈ Finset.range 101, (95183 / 100000 : ℝ) ^ k =
      (1 - (95183 / 100000 : ℝ) ^ 101) / (1 - 95183 / 100000) := by
    rw [geom_sum_eq (by norm_num)]; ring
  have hpow : (95183 / 100000 : ℝ) ^ 101 ≤ 1 / 140 := by
    have h10 : (95183 / 100000 : ℝ) ^ 10 ≤ 611 / 1000 := by norm_num
    have h100 : (95183 / 100000 : ℝ) ^ 100 ≤ (611 / 1000 : ℝ) ^ 10 := by
      rw [show (100 : ℕ) = 10 * 10 by norm_num, pow_mul]
      exact pow_le_pow_left₀ (by positivity) h10 10
    have h101 : (95183 / 100000 : ℝ) ^ 101 ≤ (611 / 1000 : ℝ) ^ 10 * (95183 / 100000) := by
      rw [pow_succ]; exact mul_le_mul_of_nonneg_right h100 (by norm_num)
    have hfin : (611 / 1000 : ℝ) ^ 10 * (95183 / 100000) ≤ 1 / 140 := by norm_num
    linarith
  have hval : (206 / 10 : ℝ) ≤ (1 - (95183 / 100000 : ℝ) ^ 101) / (1 - 95183 / 100000) := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1 - 95183 / 100000)]
    linarith
  linarith

lemma r_pow_mul_k_sq_le_LSaddle_sq {n k : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hk : k < n) :
    r ^ k * (k : ℝ) ^ 2 ≤ (LSaddle n r) ^ 2 := by
  have hL : LSaddle n r = ∑ i ∈ Finset.range n, r ^ i := LSaddle_eq_sum hr1.ne
  have hL_ge : ∑ i ∈ Finset.range k, r ^ i ≤ LSaddle n r := by
    rw [hL]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk.le) fun i _ _ => pow_nonneg hr0 i
  have hpair : (k : ℝ) * Real.sqrt (r ^ k) ≤ ∑ i ∈ Finset.range k, r ^ i := by
    have hrev : ∑ i ∈ Finset.range k, r ^ i = ∑ i ∈ Finset.range k, r ^ (k - 1 - i) := by
      exact (Finset.sum_range_reflect (fun i => r ^ i) k).symm
    have h2 : 2 * ∑ i ∈ Finset.range k, r ^ i =
        ∑ i ∈ Finset.range k, (r ^ i + r ^ (k - 1 - i)) := by
      rw [two_mul, Finset.sum_add_distrib, ← hrev]
    have hterm : ∀ i ∈ Finset.range k, 2 * Real.sqrt (r ^ k) ≤ r ^ i + r ^ (k - 1 - i) := by
      intro i hi
      simp only [Finset.mem_range] at hi
      have hsq : 0 ≤ (Real.sqrt (r ^ i) - Real.sqrt (r ^ (k - 1 - i))) ^ 2 := sq_nonneg _
      have hprod : Real.sqrt (r ^ i) * Real.sqrt (r ^ (k - 1 - i)) = Real.sqrt (r ^ (k - 1)) := by
        rw [← Real.sqrt_mul (pow_nonneg hr0 i), ← pow_add, show i + (k - 1 - i) = k - 1 by omega]
      have hle_k : Real.sqrt (r ^ k) ≤ Real.sqrt (r ^ (k - 1)) := by
        apply Real.sqrt_le_sqrt
        have h1 : k = (k - 1) + 1 := by omega
        conv_lhs => rw [h1, pow_succ]
        nlinarith [pow_nonneg hr0 (k - 1)]
      rw [sub_sq, Real.sq_sqrt (pow_nonneg hr0 _), Real.sq_sqrt (pow_nonneg hr0 _)] at hsq
      linarith
    have hsum_ge := Finset.sum_le_sum hterm
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_ge
    linarith
  have hnn : 0 ≤ (k : ℝ) * Real.sqrt (r ^ k) := by positivity
  have hle := le_trans hpair hL_ge
  have hsq := pow_le_pow_left₀ hnn hle 2
  rwa [mul_pow, Real.sq_sqrt (pow_nonneg hr0 k), mul_comm] at hsq

lemma Xp_two_le_two_LSaddle_cube {n : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Xp n 2 r ≤ 2 * (LSaddle n r) ^ 3 := by
  rw [LSaddle_eq_sum hr1.ne]
  -- Combinatorial bound: `(∑_{a < n} r^a)^3 ≥ ∑_{k < n} ((k+1)(k+2)/2) r^k ≥ (1/2) Xp n 2 r`
  have hcube : (∑ a ∈ Finset.range n, r ^ a) ^ 3 =
      ∑ x ∈ (Finset.range n ×ˢ Finset.range n) ×ˢ Finset.range n,
        r ^ (x.1.1 + x.1.2 + x.2) := by
    rw [pow_three, Finset.sum_mul, Finset.sum_mul]
    rw [Finset.sum_product, Finset.sum_product]
    apply Finset.sum_congr rfl; intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro b _
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro c _
    rw [pow_add, pow_add]; ring
  set S3 := (Finset.range n ×ˢ Finset.range n) ×ˢ Finset.range n
  set S3_lt := S3.filter (fun x => x.1.1 + x.1.2 + x.2 < n)
  have hge1 : ∑ x ∈ S3_lt, r ^ (x.1.1 + x.1.2 + x.2) ≤ ∑ x ∈ S3, r ^ (x.1.1 + x.1.2 + x.2) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => pow_nonneg hr0 _
  have hfib : ∑ x ∈ S3_lt, r ^ (x.1.1 + x.1.2 + x.2) =
      ∑ k ∈ Finset.range n, ((S3_lt.filter (fun x => x.1.1 + x.1.2 + x.2 = k)).card : ℝ) * r ^ k := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range n) (g := fun x : (ℕ × ℕ) × ℕ => x.1.1 + x.1.2 + x.2)
      (fun x hx => Finset.mem_range.mpr (Finset.mem_filter.mp hx).2)]
    apply Finset.sum_congr rfl; intro k _
    have hcongr : ∑ x ∈ S3_lt.filter (fun x => x.1.1 + x.1.2 + x.2 = k), r ^ (x.1.1 + x.1.2 + x.2) =
        ∑ _x ∈ S3_lt.filter (fun x => x.1.1 + x.1.2 + x.2 = k), r ^ k :=
      Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  have hcard : ∀ k ∈ Finset.range n,
      ((k + 1) * (k + 2) / 2 : ℕ) ≤ (S3_lt.filter (fun x => x.1.1 + x.1.2 + x.2 = k)).card := by
    intro k hk; simp only [Finset.mem_range] at hk
    -- Map `(a, b)` with `a ≤ k`, `b ≤ k - a` injectively into `((a, b), k - a - b)`
    set P := (Finset.range (k + 1)).sigma (fun a => Finset.range (k + 1 - a))
    have hinj : Finset.card P ≤ (S3_lt.filter (fun x => x.1.1 + x.1.2 + x.2 = k)).card := by
      apply Finset.card_le_card_of_injOn (fun p => ((p.1, p.2), k - p.1 - p.2))
      · intro p hp
        simp only [Finset.mem_coe, P, Finset.mem_sigma, Finset.mem_range] at hp
        simp only [Finset.mem_coe, S3_lt, S3, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        exact ⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, by omega⟩
      · intro p1 hp1 p2 hp2 heq
        simp only [Prod.mk.injEq] at heq
        exact Sigma.ext heq.1.1 (heq_of_eq heq.1.2)
    have hPcard : P.card = (k + 1) * (k + 2) / 2 := by
      simp only [P, Finset.card_sigma, Finset.card_range]
      have hrev : ∑ a ∈ Finset.range (k + 1), (k + 1 - a) = ∑ a ∈ Finset.range (k + 1), (a + 1) := by
        have := Finset.sum_range_reflect (fun a => a + 1) (k + 1)
        rw [← this]; apply Finset.sum_congr rfl; intro a ha
        simp only [Finset.mem_range] at ha; omega
      rw [hrev]
      have hid := Finset.sum_range_id (k + 2)
      rw [Finset.sum_range_succ'] at hid
      simp only [Nat.add_zero] at hid
      have h2 : (k + 2) * (k + 2 - 1) / 2 = (k + 1) * (k + 2) / 2 := by
        rw [show k + 2 - 1 = k + 1 by omega]; congr 1; ring
      omega
    omega
  have hge2 : (1 / 2 : ℝ) * Xp n 2 r ≤
      ∑ k ∈ Finset.range n, ((S3_lt.filter (fun x => x.1.1 + x.1.2 + x.2 = k)).card : ℝ) * r ^ k := by
    unfold Xp
    rw [Finset.mul_sum]
    calc ∑ k ∈ Finset.Icc 2 (n - 1), (1 / 2 : ℝ) * ((k : ℝ) ^ 2 * r ^ k)
        ≤ ∑ k ∈ Finset.Icc 2 (n - 1),
            ((S3_lt.filter (fun x => x.1.1 + x.1.2 + x.2 = k)).card : ℝ) * r ^ k := by
          apply Finset.sum_le_sum; intro k hk
          simp only [Finset.mem_Icc] at hk
          have hk_lt : k ∈ Finset.range n := Finset.mem_range.mpr (by omega)
          have hc : (k ^ 2 : ℝ) ≤ 2 * ((S3_lt.filter (fun x => x.1.1 + x.1.2 + x.2 = k)).card : ℝ) := by
            have h1 := hcard k hk_lt
            have h2 : k ^ 2 ≤ 2 * ((k + 1) * (k + 2) / 2) := by
              have hev : 2 * ((k + 1) * (k + 2) / 2) = (k + 1) * (k + 2) := two_mul_tri (k + 1)
              nlinarith
            exact_mod_cast le_trans h2 (Nat.mul_le_mul_left 2 h1)
          nlinarith [pow_nonneg hr0 k]
      _ ≤ ∑ k ∈ Finset.range n,
            ((S3_lt.filter (fun x => x.1.1 + x.1.2 + x.2 = k)).card : ℝ) * r ^ k := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro k hk; simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega
          · intro k _ _; positivity
  linarith

lemma gSaddle_le_L3 {n : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    gSaddle n r ≤ (12 / 5 : ℝ) * (LSaddle n r) ^ 3 := by
  have h1 : gSaddle n r ≤ (6 / 5 : ℝ) * Xp n 2 r := by
    unfold gSaddle Xp
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro k _
    have hw := wFn_le (r ^ k)
    have hnn : 0 ≤ (k : ℝ) ^ 2 * r ^ k := by positivity
    nlinarith
  have h2 := Xp_two_le_two_LSaddle_cube (n := n) hr0 hr1
  linarith

lemma gSaddle_le_n3 {n : ℕ} {r : ℝ} (hr0 : 0 ≤ r) :
    gSaddle n r ≤ (2 / 9 : ℝ) * (n : ℝ) ^ 3 := by
  unfold gSaddle
  have h1 : ∑ k ∈ Finset.Icc 2 (n - 1), (k : ℝ) ^ 2 * r ^ k * wFn (r ^ k) ≤
      (2 / 3 : ℝ) * ∑ k ∈ Finset.range n, (k : ℝ) ^ 2 := by
    calc ∑ k ∈ Finset.Icc 2 (n - 1), (k : ℝ) ^ 2 * r ^ k * wFn (r ^ k)
        ≤ ∑ k ∈ Finset.Icc 2 (n - 1), (2 / 3 : ℝ) * (k : ℝ) ^ 2 := by
          apply Finset.sum_le_sum; intro k _
          have hw := mul_wFn_le (pow_nonneg hr0 k)
          nlinarith [sq_nonneg (k : ℝ)]
      _ = (2 / 3 : ℝ) * ∑ k ∈ Finset.Icc 2 (n - 1), (k : ℝ) ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ (2 / 3 : ℝ) * ∑ k ∈ Finset.range n, (k : ℝ) ^ 2 := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro k hk; simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega
          · intro k _ _; positivity
  have hsq : ∑ k ∈ Finset.range n, (k : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 / 3 := by
    have h6 : 6 * ∑ k ∈ Finset.range n, (k : ℝ) ^ 2 ≤ 2 * (n : ℝ) ^ 3 := by
      clear h1
      induction n with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, mul_add]
        push_cast
        have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        nlinarith
    linarith
  linarith

/-- Exact closed form for `∑_{m=0}^M m^2 r^m`. -/
lemma sum_sq_geom (r : ℝ) (M : ℕ) :
    (∑ m ∈ Finset.range (M + 1), (m : ℝ) ^ 2 * r ^ m) * (1 - r) ^ 3 =
      r * (1 + r) - r ^ (M + 1) * ((1 - r) ^ 2 * (M : ℝ) ^ 2 + 2 * (1 - r) * (M : ℝ) + 1 + r) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, add_mul, ih]
    push_cast
    rw [pow_succ r (M + 1)]
    ring

/-- Exact 19-positive-term degree-5 identity proving `∑_{t=0}^d (6 (m+2+t)^2 (m+2+d-t)^2 - (m+2+t)^4) ≥ 0`. -/
private lemma sum_quartic_sym_nonneg (d m : ℕ) :
    (0 : ℝ) ≤ ∑ t ∈ Finset.range (d + 1),
      (6 * ((m + 2 + t : ℕ) : ℝ) ^ 2 * ((m + 2 + d - t : ℕ) : ℝ) ^ 2 -
        ((m + 2 + t : ℕ) : ℝ) ^ 4) := by
  -- Prove exact polynomial identity by induction on `d` (multiplied by `30`!)
  suffices hid : 30 * (∑ t ∈ Finset.range (d + 1),
      (6 * ((m + 2 + t : ℕ) : ℝ) ^ 2 * ((m + 2 + d - t : ℕ) : ℝ) ^ 2 -
        ((m + 2 + t : ℕ) : ℝ) ^ 4)) =
      (2400 + 4800 * (m : ℝ) + 3600 * (m : ℝ) ^ 2 + 1200 * (m : ℝ) ^ 3 + 150 * (m : ℝ) ^ 4) +
      (4435 + 8040 * (m : ℝ) + 5310 * (m : ℝ) ^ 2 + 1500 * (m : ℝ) ^ 3 + 150 * (m : ℝ) ^ 4) * (d : ℝ) +
      (2580 + 3870 * (m : ℝ) + 1890 * (m : ℝ) ^ 2 + 300 * (m : ℝ) ^ 3) * (d : ℝ) ^ 2 +
      (590 + 660 * (m : ℝ) + 180 * (m : ℝ) ^ 2) * (d : ℝ) ^ 3 +
      (45 + 30 * (m : ℝ)) * (d : ℝ) ^ 4 by
    have hpos : (0 : ℝ) ≤
        (2400 + 4800 * (m : ℝ) + 3600 * (m : ℝ) ^ 2 + 1200 * (m : ℝ) ^ 3 + 150 * (m : ℝ) ^ 4) +
        (4435 + 8040 * (m : ℝ) + 5310 * (m : ℝ) ^ 2 + 1500 * (m : ℝ) ^ 3 + 150 * (m : ℝ) ^ 4) * (d : ℝ) +
        (2580 + 3870 * (m : ℝ) + 1890 * (m : ℝ) ^ 2 + 300 * (m : ℝ) ^ 3) * (d : ℝ) ^ 2 +
        (590 + 660 * (m : ℝ) + 180 * (m : ℝ) ^ 2) * (d : ℝ) ^ 3 +
        (45 + 30 * (m : ℝ)) * (d : ℝ) ^ 4 := by positivity
    linarith
  -- Direct expansion via Faulhaber sums `∑ t^p` for `p = 0, 1, 2, 3, 4`
  have hcast : ∀ t ∈ Finset.range (d + 1),
      ((m + 2 + d - t : ℕ) : ℝ) = (m : ℝ) + 2 + (d : ℝ) - (t : ℝ) := by
    intro t ht; simp only [Finset.mem_range] at ht
    have hle : t ≤ m + 2 + d := by omega
    rw [Nat.cast_sub hle]; push_cast; ring
  have hrew : ∑ t ∈ Finset.range (d + 1),
      (6 * ((m + 2 + t : ℕ) : ℝ) ^ 2 * ((m + 2 + d - t : ℕ) : ℝ) ^ 2 -
        ((m + 2 + t : ℕ) : ℝ) ^ 4) =
      ∑ t ∈ Finset.range (d + 1),
        (6 * ((m : ℝ) + 2 + (t : ℝ)) ^ 2 * ((m : ℝ) + 2 + (d : ℝ) - (t : ℝ)) ^ 2 -
          ((m : ℝ) + 2 + (t : ℝ)) ^ 4) := by
    apply Finset.sum_congr rfl; intro t ht
    rw [hcast t ht]; push_cast; ring
  rw [hrew]
  -- Standard Faulhaber power sums on `Finset.range (d + 1)` (proved by 1-line induction each!)
  have hp0 : ∑ _t ∈ Finset.range (d + 1), (1 : ℝ) = (d : ℝ) + 1 := by simp
  have hp1 : 2 * ∑ t ∈ Finset.range (d + 1), (t : ℝ) = (d : ℝ) * ((d : ℝ) + 1) := by
    clear hcast hrew hp0
    induction d with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring
  have hp2 : 6 * ∑ t ∈ Finset.range (d + 1), (t : ℝ) ^ 2 =
      (d : ℝ) * ((d : ℝ) + 1) * (2 * (d : ℝ) + 1) := by
    clear hcast hrew hp0 hp1
    induction d with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring
  have hp3 : 4 * ∑ t ∈ Finset.range (d + 1), (t : ℝ) ^ 3 =
      ((d : ℝ) * ((d : ℝ) + 1)) ^ 2 := by
    clear hcast hrew hp0 hp1 hp2
    induction d with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring
  have hp4 : 30 * ∑ t ∈ Finset.range (d + 1), (t : ℝ) ^ 4 =
      (d : ℝ) * ((d : ℝ) + 1) * (2 * (d : ℝ) + 1) * (3 * (d : ℝ) ^ 2 + 3 * (d : ℝ) - 1) := by
    clear hcast hrew hp0 hp1 hp2 hp3
    induction d with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring
  set S0 := ∑ _t ∈ Finset.range (d + 1), (1 : ℝ)
  set S1 := ∑ t ∈ Finset.range (d + 1), (t : ℝ)
  set S2 := ∑ t ∈ Finset.range (d + 1), (t : ℝ) ^ 2
  set S3 := ∑ t ∈ Finset.range (d + 1), (t : ℝ) ^ 3
  set S4 := ∑ t ∈ Finset.range (d + 1), (t : ℝ) ^ 4
  have hexp : ∑ t ∈ Finset.range (d + 1),
      (6 * ((m : ℝ) + 2 + (t : ℝ)) ^ 2 * ((m : ℝ) + 2 + (d : ℝ) - (t : ℝ)) ^ 2 -
        ((m : ℝ) + 2 + (t : ℝ)) ^ 4) =
      (6 * ((m : ℝ) + 2) ^ 2 * ((m : ℝ) + 2 + (d : ℝ)) ^ 2 - ((m : ℝ) + 2) ^ 4) * S0 +
      (12 * ((m : ℝ) + 2) * ((m : ℝ) + 2 + (d : ℝ)) * (d : ℝ) - 4 * ((m : ℝ) + 2) ^ 3) * S1 +
      (6 * (((m : ℝ) + 2 + (d : ℝ)) ^ 2 - 4 * ((m : ℝ) + 2) * ((m : ℝ) + 2 + (d : ℝ)) + ((m : ℝ) + 2) ^ 2) -
        6 * ((m : ℝ) + 2) ^ 2) * S2 +
      (-12 * (d : ℝ) - 4 * ((m : ℝ) + 2)) * S3 +
      5 * S4 := by
    simp only [S0, S1, S2, S3, S4, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro t _; ring
  rw [hexp]
  linear_combination
    (30 * (6 * ((m : ℝ) + 2) ^ 2 * ((m : ℝ) + 2 + (d : ℝ)) ^ 2 - ((m : ℝ) + 2) ^ 4)) * hp0 +
    (15 * (12 * ((m : ℝ) + 2) * ((m : ℝ) + 2 + (d : ℝ)) * (d : ℝ) - 4 * ((m : ℝ) + 2) ^ 3)) * hp1 +
    (5 * (6 * (((m : ℝ) + 2 + (d : ℝ)) ^ 2 - 4 * ((m : ℝ) + 2) * ((m : ℝ) + 2 + (d : ℝ)) + ((m : ℝ) + 2) ^ 2) -
      6 * ((m : ℝ) + 2) ^ 2)) * hp2 +
    (30 / 4 * (-12 * (d : ℝ) - 4 * ((m : ℝ) + 2))) * hp3 +
    5 * hp4

/-- `X_0 * X_4 ≤ 6 * X_2^2` for ALL `n : ℕ` and ALL `r ≥ 0` (via fiberwise grouping by `a + b`). -/
lemma X0_mul_X4_le_six_X2_sq (n : ℕ) {r : ℝ} (hr0 : 0 ≤ r) :
    Xp n 0 r * Xp n 4 r ≤ 6 * (Xp n 2 r) ^ 2 := by
  unfold Xp
  set I := Finset.Icc 2 (n - 1)
  have hdiff : 6 * (∑ k ∈ I, (k : ℝ) ^ 2 * r ^ k) ^ 2 -
      (∑ k ∈ I, (k : ℝ) ^ 0 * r ^ k) * (∑ k ∈ I, (k : ℝ) ^ 4 * r ^ k) =
      ∑ p ∈ I ×ˢ I, (6 * (p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2 - (p.1 : ℝ) ^ 4) * r ^ (p.1 + p.2) := by
    have hswap : ∑ p ∈ I ×ˢ I, (p.1 : ℝ) ^ 0 * r ^ p.1 * ((p.2 : ℝ) ^ 4 * r ^ p.2) =
        ∑ p ∈ I ×ˢ I, (p.1 : ℝ) ^ 4 * r ^ (p.1 + p.2) := by
      apply Finset.sum_bij (fun p _ => (p.2, p.1))
      · intro p hp; simp only [Finset.mem_product] at hp ⊢; exact ⟨hp.2, hp.1⟩
      · intro p1 _ p2 _ h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
      · intro p hp; simp only [Finset.mem_product] at hp; exact ⟨(p.2, p.1), Finset.mem_product.mpr ⟨hp.2, hp.1⟩, rfl⟩
      · intro p _; simp only [pow_zero, one_mul, pow_add]; ring
    rw [sq, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_product', ← Finset.sum_product',
        Finset.mul_sum, hswap, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro p _; rw [pow_add]; ring
  suffices hnn : 0 ≤ ∑ p ∈ I ×ˢ I, (6 * (p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2 - (p.1 : ℝ) ^ 4) * r ^ (p.1 + p.2) by
    linarith
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (2 * n)) (g := fun p => p.1 + p.2)
    (fun p hp => by simp only [Finset.mem_product, I, Finset.mem_Icc, Finset.mem_range] at hp ⊢; omega)]
  apply Finset.sum_nonneg
  intro s _
  by_cases hempty : ((I ×ˢ I).filter (fun p => p.1 + p.2 = s)).Nonempty
  · obtain ⟨p0, hp0⟩ := hempty
    simp only [Finset.mem_filter, Finset.mem_product, I, Finset.mem_Icc] at hp0
    set L := max 2 (s - (n - 1))
    have hL2 : 2 ≤ L := le_max_left _ _
    have h2Ls : 2 * L ≤ s := by omega
    set d := s - 2 * L
    set m := L - 2
    have hfib : ∑ p ∈ (I ×ˢ I).filter (fun p => p.1 + p.2 = s),
          (6 * (p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2 - (p.1 : ℝ) ^ 4) * r ^ (p.1 + p.2) =
        (∑ t ∈ Finset.range (d + 1),
          (6 * ((m + 2 + t : ℕ) : ℝ) ^ 2 * ((m + 2 + d - t : ℕ) : ℝ) ^ 2 -
            ((m + 2 + t : ℕ) : ℝ) ^ 4)) * r ^ s := by
      rw [Finset.sum_mul]
      apply Finset.sum_bij (fun p _ => p.1 - L)
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product, I, Finset.mem_Icc, Finset.mem_range] at hp ⊢
        omega
      · intro p1 hp1 p2 hp2 heq
        simp only [Finset.mem_filter, Finset.mem_product, I, Finset.mem_Icc] at hp1 hp2
        exact Prod.ext (by omega) (by omega)
      · intro t ht
        simp only [Finset.mem_range] at ht
        refine ⟨(L + t, s - (L + t)), ?_, by omega⟩
        simp only [Finset.mem_filter, Finset.mem_product, I, Finset.mem_Icc]
        omega
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product, I, Finset.mem_Icc] at hp
        rw [hp.2, show m + 2 + (p.1 - L) = p.1 by omega, show m + 2 + d - (p.1 - L) = p.2 by omega]
    rw [hfib]
    exact mul_nonneg (sum_quartic_sym_nonneg d m) (pow_nonneg hr0 s)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.sum_empty]

lemma X3_sq_le_X2_mul_X4 (n : ℕ) {r : ℝ} (hr0 : 0 ≤ r) :
    (Xp n 3 r) ^ 2 ≤ Xp n 2 r * Xp n 4 r := by
  unfold Xp
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 2 (n - 1))
    (fun k => (k : ℝ) * Real.sqrt (r ^ k))
    (fun k => (k : ℝ) ^ 2 * Real.sqrt (r ^ k))
  have hL : ∑ k ∈ Finset.Icc 2 (n - 1), ((k : ℝ) * Real.sqrt (r ^ k)) * ((k : ℝ) ^ 2 * Real.sqrt (r ^ k)) =
      ∑ k ∈ Finset.Icc 2 (n - 1), (k : ℝ) ^ 3 * r ^ k := by
    apply Finset.sum_congr rfl; intro k _
    have hs := Real.mul_self_sqrt (pow_nonneg hr0 k)
    linear_combination (k : ℝ) ^ 3 * hs
  have hR1 : ∑ k ∈ Finset.Icc 2 (n - 1), ((k : ℝ) * Real.sqrt (r ^ k)) ^ 2 =
      ∑ k ∈ Finset.Icc 2 (n - 1), (k : ℝ) ^ 2 * r ^ k := by
    apply Finset.sum_congr rfl; intro k _
    rw [mul_pow, Real.sq_sqrt (pow_nonneg hr0 k)]
  have hR2 : ∑ k ∈ Finset.Icc 2 (n - 1), ((k : ℝ) ^ 2 * Real.sqrt (r ^ k)) ^ 2 =
      ∑ k ∈ Finset.Icc 2 (n - 1), (k : ℝ) ^ 4 * r ^ k := by
    apply Finset.sum_congr rfl; intro k _
    rw [mul_pow, Real.sq_sqrt (pow_nonneg hr0 k)]; ring
  rwa [hL, hR1, hR2] at hcs

lemma X0_mul_X3_sq_le_six_X2_cube (n : ℕ) {r : ℝ} (hr0 : 0 ≤ r) :
    Xp n 0 r * (Xp n 3 r) ^ 2 ≤ 6 * (Xp n 2 r) ^ 3 := by
  have h1 := X3_sq_le_X2_mul_X4 n hr0
  have h2 := X0_mul_X4_le_six_X2_sq n hr0
  have h0 : 0 ≤ Xp n 0 r := Finset.sum_nonneg fun k _ => by positivity
  have hX2 : 0 ≤ Xp n 2 r := Finset.sum_nonneg fun k _ => by positivity
  calc Xp n 0 r * (Xp n 3 r) ^ 2
      ≤ Xp n 0 r * (Xp n 2 r * Xp n 4 r) := mul_le_mul_of_nonneg_left h1 h0
    _ = Xp n 2 r * (Xp n 0 r * Xp n 4 r) := by ring
    _ ≤ Xp n 2 r * (6 * (Xp n 2 r) ^ 2) := mul_le_mul_of_nonneg_left h2 hX2
    _ = 6 * (Xp n 2 r) ^ 3 := by ring

lemma gSaddle_ge_two_thirds_X2 (n : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (2 / 3 : ℝ) * Xp n 2 r ≤ gSaddle n r := by
  unfold gSaddle Xp
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum; intro k _
  have hw := wFn_ge_two_thirds (pow_nonneg hr0 k) (pow_le_one₀ hr0 hr1)
  have hnn : 0 ≤ (k : ℝ) ^ 2 * r ^ k := by positivity
  nlinarith

/-- Sharper lower bound `gSaddle n r ≥ (14/15) * Xp n 2 r` whenever `r^n ≤ 1/8` (`n ≥ 101`, `r ≥ 95/100`). -/
lemma gSaddle_ge_14_15_X2 {n : ℕ} {r : ℝ} (hn : 101 ≤ n) (hr0 : (95 / 100 : ℝ) ≤ r)
    (hr1 : r < 1) (hrn : r ^ n ≤ 1 / 8) :
    (14 / 15 : ℝ) * Xp n 2 r ≤ gSaddle n r := by
  have h1r : 0 < 1 - r := by linarith
  have hrpos : 0 < r := by linarith
  -- Step 1: `gSaddle n r ≥ Xp n 2 r - (1/3) * Xp n 2 (r^3)`
  have hg_sub : Xp n 2 r - (1 / 3 : ℝ) * Xp n 2 (r ^ 3) ≤ gSaddle n r := by
    unfold gSaddle Xp
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum; intro k _
    have hw := wFn_ge (pow_nonneg hrpos.le k)
    have h3 : (r ^ 3) ^ k = r ^ k * (r ^ k) ^ 2 := by
      rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
    rw [h3]
    have hnn : 0 ≤ (k : ℝ) ^ 2 * r ^ k := by positivity
    nlinarith
  -- Step 2: Upper bound `Xp n 2 (r^3) * (1 - r)^3 ≤ 9 / 100`
  have hX2_r3 : Xp n 2 (r ^ 3) * (1 - r) ^ 3 ≤ 9 / 100 := by
    have hle1 : Xp n 2 (r ^ 3) ≤ ∑ m ∈ Finset.range n, (m : ℝ) ^ 2 * (r ^ 3) ^ m := by
      unfold Xp
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro k hk; simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega
      · intro k _ _; positivity
    have hgeom := sum_sq_geom (r ^ 3) (n - 1)
    rw [show n - 1 + 1 = n by omega] at hgeom
    have htail_nn : 0 ≤ (r ^ 3) ^ n * ((1 - r ^ 3) ^ 2 * ((n - 1 : ℕ) : ℝ) ^ 2 +
        2 * (1 - r ^ 3) * ((n - 1 : ℕ) : ℝ) + 1 + r ^ 3) := by
      have : r ^ 3 ≤ 1 := pow_le_one₀ hrpos.le hr1.le
      have : 0 ≤ 1 - r ^ 3 := by linarith
      positivity
    have h1r3 : 1 - r ^ 3 = (1 - r) * (1 + r + r ^ 2) := by ring
    have hnum : Xp n 2 (r ^ 3) * (1 - r ^ 3) ^ 3 ≤ r ^ 3 * (1 + r ^ 3) := by
      have hmul := mul_le_mul_of_nonneg_right hle1 (pow_nonneg (by nlinarith : 0 ≤ 1 - r ^ 3) 3)
      linarith
    have hden_ge : (285 / 100 : ℝ) ^ 3 ≤ (1 + r + r ^ 2) ^ 3 := by
      apply pow_le_pow_left₀ (by norm_num) (by nlinarith) 3
    have hnum_le : r ^ 3 * (1 + r ^ 3) ≤ 2 := by
      have : r ^ 3 ≤ 1 := pow_le_one₀ hrpos.le hr1.le
      nlinarith [pow_nonneg hrpos.le 3]
    rw [h1r3, mul_pow] at hnum
    have hnn : 0 ≤ Xp n 2 (r ^ 3) * (1 - r) ^ 3 := by
      have : 0 ≤ Xp n 2 (r ^ 3) := Finset.sum_nonneg fun _ _ => by positivity
      positivity
    nlinarith
  -- Step 3: Lower bound `Xp n 2 r * (1 - r)^3 ≥ 45 / 100` (from `r^n ≤ 1/8`)
  have hX2_r : 45 / 100 ≤ Xp n 2 r * (1 - r) ^ 3 := by
    have hgeom := sum_sq_geom r (n - 1)
    rw [show n - 1 + 1 = n by omega] at hgeom
    have hsplit : ∑ m ∈ Finset.range n, (m : ℝ) ^ 2 * r ^ m = r + Xp n 2 r := by
      have hset : Finset.range n = insert 0 (insert 1 (Finset.Icc 2 (n - 1))) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hset, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      simp [Xp]
    rw [hsplit] at hgeom
    -- Bound `u := (n - 1) * (1 - r)`: notice `r^n ≤ 1/8` and `r^n * (u^2 + 2u + 2)`!
    -- Since `r ≤ exp(-(1 - r))`, `r^n ≤ exp(-n*(1-r))`, and `u ≤ n*(1-r)`:
    -- Let `v := n * (1 - r)`. Since `r = exp(log r)` and `1 - r ≤ -log r`, `v ≤ -log(r^n)`.
    -- Wait: we need an UPPER bound on `r^n * (u^2 + 2u + 2)`!
    -- Directly: `u ≤ v := n * (1 - r)`. Since `r ≤ exp(-(1-r))` (`Real.add_one_le_exp`),
    -- `r^n ≤ exp(-v)`! And what if `v < 2`? Check: since `r^n ≤ 1/8` and `log r ≥ -(1-r)/r` (`1 - 1/r ≤ log r`? Wait: `1/r - 1 = (1-r)/r`, `log(1/r) ≤ 1/r - 1 = (1-r)/r`, so `n * (1-r) / r ≥ -log(r^n) ≥ log 8 > 2.079` -> `v ≥ 0.95 * 2.079 = 1.975 > 19/10`!!).
    -- AND `(v^2 + 2v + 2) * exp(-v)` is DECREASING on `[0, ∞)` (derivative `-v^2 * exp(-v) ≤ 0`)!
    -- At `v = 19/10`: `(3.61 + 3.8 + 2) * exp(-1.9) = 9.41 * 0.1496 = 1.408 < 141/100`!
    -- Meanwhile `r * (1 + r) - r * (1 - r)^3 ≥ 0.95 * 1.95 - 1 * 0.05^3 = 1.852`!
    -- `1.852 - 1.408 = 0.444`... let's use `log 8 > 2079/1000` -> `v ≥ 0.95 * 2.079 = 1.975 > 197/100` ->
    -- `(1.97^2 + 3.94 + 2) * exp(-1.97) = 9.821 * 0.13946 = 1.370 < 138/100` -> `1.852 - 1.370 = 0.482 > 45/100`!!
    set v : ℝ := (n : ℝ) * (1 - r)
    have hv_ge : (197 / 100 : ℝ) ≤ v := by
      have hlog_inv : -Real.log r ≤ (1 - r) / r := by
        have h1 : Real.log (r⁻¹) ≤ r⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hrpos)
        rw [Real.log_inv] at h1
        have h2 : r⁻¹ - 1 = (1 - r) / r := by field_simp [hrpos.ne']
        linarith
      have hlog8 : (2079 / 1000 : ℝ) ≤ -Real.log (r ^ n) := by
        have h1 : Real.log (r ^ n) ≤ Real.log (1 / 8 : ℝ) :=
          Real.log_le_log (pow_pos hrpos n) hrn
        have h2 : Real.log (1 / 8 : ℝ) = -(3 * Real.log 2) := by
          rw [one_div, Real.log_inv, show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]; ring
        have h3 : (693 / 1000 : ℝ) < Real.log 2 := by
          have := Real.log_two_gt_d9; linarith
        linarith
      rw [Real.log_pow] at hlog8
      have hv_div : (2079 / 1000 : ℝ) ≤ v / r := by
        have : (n : ℝ) * (-Real.log r) ≤ (n : ℝ) * ((1 - r) / r) :=
          mul_le_mul_of_nonneg_left hlog_inv (Nat.cast_nonneg n)
        have hrew : (n : ℝ) * ((1 - r) / r) = v / r := by dsimp only [v]; ring
        linarith
      rw [le_div_iff₀ hrpos] at hv_div
      nlinarith
    have hrn_exp : r ^ n ≤ Real.exp (-v) := by
      have h1 : r ≤ Real.exp (-(1 - r)) := by
        have := Real.add_one_le_exp (-(1 - r)); linarith
      calc r ^ n ≤ (Real.exp (-(1 - r))) ^ n := pow_le_pow_left₀ hrpos.le h1 n
        _ = Real.exp (-v) := by rw [← Real.exp_nat_mul]; congr 1; dsimp only [v]; ring
    have hdec : (v ^ 2 + 2 * v + 2) * Real.exp (-v) ≤
        ((197 / 100 : ℝ) ^ 2 + 2 * (197 / 100) + 2) * Real.exp (-(197 / 100 : ℝ)) := by
      have hmono : AntitoneOn (fun x => (x ^ 2 + 2 * x + 2) * Real.exp (-x)) (Set.Ici 0) := by
        apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
        · exact (((continuous_pow 2).add (continuous_const.mul continuous_id)).add continuous_const).mul
            (Real.continuous_exp.comp continuous_neg) |>.continuousOn
        · intro x _; exact (((hasDerivAt_pow 2 x).add ((hasDerivAt_id x).const_mul 2)).add
            (hasDerivAt_const x 2)).mul ((hasDerivAt_id x).neg.exp) |>.differentiableAt.differentiableWithinAt
        · intro x _
          have hd : HasDerivAt (fun t => (t ^ 2 + 2 * t + 2) * Real.exp (-t))
              (-(x ^ 2) * Real.exp (-x)) x := by
            have h1 := (((hasDerivAt_pow 2 x).add ((hasDerivAt_id x).const_mul 2)).add
              (hasDerivAt_const x 2)).mul ((hasDerivAt_id x).neg.exp)
            exact h1.congr_deriv (by
              dsimp only [Pi.mul_apply, Pi.add_apply, Pi.neg_apply, id_eq]
              norm_num; ring)
          rw [hd.deriv]; nlinarith [Real.exp_pos (-x), sq_nonneg x]
      exact hmono (Set.mem_Ici.mpr (by norm_num)) (Set.mem_Ici.mpr (by linarith)) hv_ge
    have hexp_ub : Real.exp (-(197 / 100 : ℝ)) ≤ 140 / 1000 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 197 / 100) 9
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hs
      norm_num at hs ⊢
      linarith
    have hu_le : ((n - 1 : ℕ) : ℝ) * (1 - r) ≤ v := by
      dsimp only [v]
      have : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
      nlinarith
    have hpoly_le : (1 - r) ^ 2 * ((n - 1 : ℕ) : ℝ) ^ 2 + 2 * (1 - r) * ((n - 1 : ℕ) : ℝ) + 1 + r ≤
        v ^ 2 + 2 * v + 2 := by
      have : ((n - 1 : ℕ) : ℝ) ^ 2 * (1 - r) ^ 2 ≤ v ^ 2 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hu_le 2
      nlinarith
    have htail_ub : r ^ n * ((1 - r) ^ 2 * ((n - 1 : ℕ) : ℝ) ^ 2 + 2 * (1 - r) * ((n - 1 : ℕ) : ℝ) + 1 + r) ≤
        138 / 100 := by
      have h1 := mul_le_mul hrn_exp hpoly_le (by positivity) (Real.exp_pos _).le
      have h2 : ((197 / 100 : ℝ) ^ 2 + 2 * (197 / 100) + 2) * Real.exp (-(197 / 100 : ℝ)) ≤ 138 / 100 := by
        nlinarith
      linarith
    have hr_term : r * (1 - r) ^ 3 ≤ 1 / 1000 := by
      have h1 : (1 - r) ^ 3 ≤ (5 / 100 : ℝ) ^ 3 := pow_le_pow_left₀ h1r.le (by linarith) 3
      nlinarith
    have hmain : (185 / 100 : ℝ) ≤ r * (1 + r) := by nlinarith
    rw [add_mul] at hgeom
    linarith
  have hratio : Xp n 2 (r ^ 3) ≤ (1 / 5 : ℝ) * Xp n 2 r := by
    have hpos3 : 0 < (1 - r) ^ 3 := pow_pos h1r 3
    nlinarith
  linarith

end BorweinH1


-- ---- Section 4C: Trig Taylor Bounds & Region S(0.55) Pointwise Bounds ----

namespace BorweinH1

open Finset Polynomial

private lemma sin_le_self_of_nonneg {u : ℝ} (hu : 0 ≤ u) : Real.sin u ≤ u := by
  have hmono : MonotoneOn (fun t => t - Real.sin t) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (continuous_id.sub Real.continuous_sin).continuousOn
    · intro x _; exact ((hasDerivAt_id x).sub (Real.hasDerivAt_sin x)).differentiableAt.differentiableWithinAt
    · intro x _
      have hd : HasDerivAt (fun t => t - Real.sin t) (1 - Real.cos x) x :=
        (hasDerivAt_id x).sub (Real.hasDerivAt_sin x)
      rw [hd.deriv]
      linarith [Real.cos_le_one x]
  have h := hmono (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr hu) hu
  simp only [Real.sin_zero, sub_zero] at h
  linarith

lemma one_sub_cos_le_half_sq (u : ℝ) : 1 - Real.cos u ≤ u ^ 2 / 2 := by
  suffices h : ∀ t : ℝ, 0 ≤ t → 1 - Real.cos t ≤ t ^ 2 / 2 by
    rcases le_or_gt 0 u with hu | hu
    · exact h u hu
    · have := h (-u) (by linarith); rwa [Real.cos_neg, neg_sq] at this
  intro t ht
  have hmono : MonotoneOn (fun x => x ^ 2 / 2 - (1 - Real.cos x)) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (((continuous_pow 2).div_const 2).sub (continuous_const.sub Real.continuous_cos)).continuousOn
    · intro x _
      exact (((hasDerivAt_pow 2 x).div_const 2).sub ((hasDerivAt_const x 1).sub (Real.hasDerivAt_cos x))).differentiableAt.differentiableWithinAt
    · intro x hx
      have hd : HasDerivAt (fun y => y ^ 2 / 2 - (1 - Real.cos y)) (x - Real.sin x) x := by
        have h1 := ((hasDerivAt_pow 2 x).div_const 2).sub ((hasDerivAt_const x 1).sub (Real.hasDerivAt_cos x))
        have heq : ((2 : ℕ) : ℝ) * x ^ (2 - 1) / 2 - (0 - -Real.sin x) = x - Real.sin x := by
          norm_num
        rwa [heq] at h1
      rw [hd.deriv]
      linarith [sin_le_self_of_nonneg (Set.mem_Ici.mp (interior_subset hx))]
  have h := hmono (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr ht) ht
  simp only [Real.cos_zero, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div] at h
  linarith

private lemma sin_ge_sub_cube_of_nonneg {u : ℝ} (hu : 0 ≤ u) : u - u ^ 3 / 6 ≤ Real.sin u := by
  have hmono : MonotoneOn (fun x => Real.sin x - (x - x ^ 3 / 6)) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (Real.continuous_sin.sub (continuous_id.sub ((continuous_pow 3).div_const 6))).continuousOn
    · intro x _
      exact ((Real.hasDerivAt_sin x).sub ((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 6))).differentiableAt.differentiableWithinAt
    · intro x _
      have hd : HasDerivAt (fun y => Real.sin y - (y - y ^ 3 / 6)) (Real.cos x - 1 + x ^ 2 / 2) x := by
        have h1 := (Real.hasDerivAt_sin x).sub ((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 6))
        have heq : Real.cos x - (1 - ((3 : ℕ) : ℝ) * x ^ (3 - 1) / 6) = Real.cos x - 1 + x ^ 2 / 2 := by
          norm_num; ring
        rwa [heq] at h1
      rw [hd.deriv]
      linarith [one_sub_cos_le_half_sq x]
  have h := hmono (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr hu) hu
  simp only [Real.sin_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    sub_self] at h
  linarith

lemma one_sub_cos_ge_quad (u : ℝ) : u ^ 2 / 2 - u ^ 4 / 24 ≤ 1 - Real.cos u := by
  suffices h : ∀ t : ℝ, 0 ≤ t → t ^ 2 / 2 - t ^ 4 / 24 ≤ 1 - Real.cos t by
    rcases le_or_gt 0 u with hu | hu
    · exact h u hu
    · have := h (-u) (by linarith)
      have h4 : (-u) ^ 4 = u ^ 4 := by ring
      rwa [Real.cos_neg, neg_sq, h4] at this
  intro t ht
  have hmono : MonotoneOn (fun x => (1 - Real.cos x) - (x ^ 2 / 2 - x ^ 4 / 24)) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact ((continuous_const.sub Real.continuous_cos).sub
        (((continuous_pow 2).div_const 2).sub ((continuous_pow 4).div_const 24))).continuousOn
    · intro x _
      exact (((hasDerivAt_const x 1).sub (Real.hasDerivAt_cos x)).sub
        (((hasDerivAt_pow 2 x).div_const 2).sub ((hasDerivAt_pow 4 x).div_const 24))).differentiableAt.differentiableWithinAt
    · intro x hx
      have hd : HasDerivAt (fun y => (1 - Real.cos y) - (y ^ 2 / 2 - y ^ 4 / 24))
          (Real.sin x - (x - x ^ 3 / 6)) x := by
        have h1 := ((hasDerivAt_const x 1).sub (Real.hasDerivAt_cos x)).sub
          (((hasDerivAt_pow 2 x).div_const 2).sub ((hasDerivAt_pow 4 x).div_const 24))
        have heq : 0 - -Real.sin x - (((2 : ℕ) : ℝ) * x ^ (2 - 1) / 2 - ((4 : ℕ) : ℝ) * x ^ (4 - 1) / 24) =
            Real.sin x - (x - x ^ 3 / 6) := by norm_num; ring
        rwa [heq] at h1
      rw [hd.deriv]
      linarith [sin_ge_sub_cube_of_nonneg (Set.mem_Ici.mp (interior_subset hx))]
  have h := hmono (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr ht) ht
  simp only [Real.cos_zero, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div] at h
  linarith

private lemma sin_le_fifth_of_nonneg {u : ℝ} (hu : 0 ≤ u) :
    Real.sin u ≤ u - u ^ 3 / 6 + u ^ 5 / 120 := by
  have hmono : MonotoneOn (fun x => (x - x ^ 3 / 6 + x ^ 5 / 120) - Real.sin x) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (((continuous_id.sub ((continuous_pow 3).div_const 6)).add
        ((continuous_pow 5).div_const 120)).sub Real.continuous_sin).continuousOn
    · intro x _
      exact ((((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 6)).add
        ((hasDerivAt_pow 5 x).div_const 120)).sub (Real.hasDerivAt_sin x)).differentiableAt.differentiableWithinAt
    · intro x _
      have hd : HasDerivAt (fun y => (y - y ^ 3 / 6 + y ^ 5 / 120) - Real.sin y)
          ((1 - Real.cos x) - (x ^ 2 / 2 - x ^ 4 / 24)) x := by
        have h1 := (((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 6)).add
          ((hasDerivAt_pow 5 x).div_const 120)).sub (Real.hasDerivAt_sin x)
        have heq : 1 - ((3 : ℕ) : ℝ) * x ^ (3 - 1) / 6 + ((5 : ℕ) : ℝ) * x ^ (5 - 1) / 120 - Real.cos x =
            (1 - Real.cos x) - (x ^ 2 / 2 - x ^ 4 / 24) := by norm_num; ring
        rwa [heq] at h1
      rw [hd.deriv]
      linarith [one_sub_cos_ge_quad x]
  have h := hmono (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr hu) hu
  simp only [Real.sin_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    sub_self, add_zero] at h
  linarith

private lemma sin_le_82_100_mul {u : ℝ} (hu : 11 / 10 ≤ u) : Real.sin u ≤ (82 / 100 : ℝ) * u := by
  by_cases hle : u ≤ 5 / 4
  · have h5 := sin_le_fifth_of_nonneg (by linarith : 0 ≤ u)
    have hu2_lo : (121 / 100 : ℝ) ≤ u ^ 2 := by nlinarith
    have hu2_hi : u ^ 2 ≤ 25 / 16 := by nlinarith
    have hfac : u - u ^ 3 / 6 + u ^ 5 / 120 - (82 / 100 : ℝ) * u =
        u * (18 / 100 - u ^ 2 / 6 + u ^ 4 / 120) := by ring
    have hinner : (18 / 100 : ℝ) - u ^ 2 / 6 + u ^ 4 / 120 ≤ 0 := by
      have hquad : (u ^ 2 - 121 / 100) * (u ^ 2 - 25 / 16) ≤ 0 := by nlinarith
      nlinarith
    nlinarith
  · have h1 := Real.sin_le_one u
    linarith

private lemma neg_log_one_sub_ge_quad {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    z + z ^ 2 / 2 ≤ -Real.log (1 - z) := by
  have hmono : MonotoneOn (fun t => -Real.log (1 - t) - (t + t ^ 2 / 2)) (Set.Icc 0 z) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 z)
    · intro t ht
      have h1t : (1 - t : ℝ) ≠ 0 := by linarith [ht.2]
      exact ((((hasDerivAt_const t 1).sub (hasDerivAt_id t)).log h1t).neg.sub
        ((hasDerivAt_id t).add ((hasDerivAt_pow 2 t).div_const 2))).continuousAt.continuousWithinAt
    · intro t ht
      have h1t : (1 - t : ℝ) ≠ 0 := by linarith [(interior_subset ht).2]
      exact ((((hasDerivAt_const t 1).sub (hasDerivAt_id t)).log h1t).neg.sub
        ((hasDerivAt_id t).add ((hasDerivAt_pow 2 t).div_const 2))).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' := interior_subset ht
      have h1t_pos : 0 < 1 - t := by linarith [ht'.2]
      have hd : HasDerivAt (fun s => -Real.log (1 - s) - (s + s ^ 2 / 2)) (t ^ 2 / (1 - t)) t := by
        have h1 := (((hasDerivAt_const t 1).sub (hasDerivAt_id t)).log h1t_pos.ne').neg.sub
          ((hasDerivAt_id t).add ((hasDerivAt_pow 2 t).div_const 2))
        exact h1.congr_deriv (by
          dsimp only [Pi.sub_apply, id_eq]; norm_num; field_simp [h1t_pos.ne']; ring)
      rw [hd.deriv]
      positivity
  have h := hmono ⟨le_refl 0, hz0⟩ ⟨hz0, le_refl z⟩ hz0
  simp only [sub_zero, Real.log_one, neg_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div, add_zero] at h
  linarith

lemma one_sub_cos_ge_two_fifths_sq_sub (u : ℝ) :
    (2 / 5 : ℝ) * u ^ 2 - (1 / 48 : ℝ) * u ^ 4 ≤ 1 - Real.cos u := by
  suffices h : ∀ t : ℝ, 0 ≤ t → (2 / 5 : ℝ) * t ^ 2 - (1 / 48 : ℝ) * t ^ 4 ≤ 1 - Real.cos t by
    rcases le_or_gt 0 u with hu | hu
    · exact h u hu
    · have := h (-u) (by linarith)
      have h4 : (-u) ^ 4 = u ^ 4 := by ring
      rwa [Real.cos_neg, neg_sq, h4] at this
  intro t ht
  by_cases hlo : t ^ 2 ≤ 24 / 5
  · have hq := one_sub_cos_ge_quad t
    have hdiff : (2 / 5 : ℝ) * t ^ 2 - (1 / 48 : ℝ) * t ^ 4 ≤ t ^ 2 / 2 - t ^ 4 / 24 := by
      have : 0 ≤ (t ^ 2 / 48) * (24 / 5 - t ^ 2) := mul_nonneg (by positivity) (by linarith)
      linarith
    linarith
  · by_cases hhi : 96 / 5 ≤ t ^ 2
    · have h0 : 0 ≤ 1 - Real.cos t := by linarith [Real.cos_le_one t]
      have hle : (2 / 5 : ℝ) * t ^ 2 - (1 / 48 : ℝ) * t ^ 4 ≤ 0 := by
        have : 0 ≤ (t ^ 2 / 48) * (t ^ 2 - 96 / 5) := mul_nonneg (by positivity) (by linarith)
        linarith
      linarith
    · have ht_lo : (219 / 100 : ℝ) < t := by nlinarith
      have ht_hi : t < 439 / 100 := by nlinarith
      have hcos_eq : 1 - Real.cos t = 2 - (1 - Real.cos (t - Real.pi)) := by
        rw [Real.cos_sub_pi]; ring
      have hlb : 2 - (t - Real.pi) ^ 2 / 2 ≤ 1 - Real.cos t := by
        rw [hcos_eq]; linarith [one_sub_cos_le_half_sq (t - Real.pi)]
      have hpi_lo : (31415 / 10000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
      have hpi_hi : Real.pi < 31416 / 10000 := by linarith [Real.pi_lt_d4]
      set v := t - 3
      have hv_lo : -(81 / 100 : ℝ) ≤ v := by dsimp only [v]; linarith
      have hv_hi : v ≤ 139 / 100 := by dsimp only [v]; linarith
      have ht_eq : t = v + 3 := by dsimp only [v]; ring
      have hpi_sq : (t - Real.pi) ^ 2 / 2 ≤ (v - 14155 / 100000) ^ 2 / 2 + 1 / 5000 := by
        set d := Real.pi - 314155 / 100000
        have hd : |d| ≤ 5 / 100000 := by
          rw [abs_le]; dsimp only [d]; constructor <;> linarith
        have hvd : |v - 14155 / 100000| ≤ 13 / 10 := by
          rw [abs_le]; constructor <;> linarith
        have htr : t - Real.pi = (v - 14155 / 100000) - d := by dsimp only [v, d]; ring
        rw [htr]
        have hprod : -(v - 14155 / 100000) * d ≤ (13 / 10 : ℝ) * (5 / 100000) := by
          have := le_abs_self (-(v - 14155 / 100000) * d)
          rw [abs_mul, abs_neg] at this
          have hm := mul_le_mul hvd hd (abs_nonneg d) (by norm_num)
          linarith
        have hd2 : d ^ 2 ≤ (5 / 100000 : ℝ) ^ 2 := by
          have := pow_le_pow_left₀ (abs_nonneg d) hd 2
          rwa [sq_abs] at this
        nlinarith
      have hpoly : (2 / 5 : ℝ) * (v + 3) ^ 2 - (1 / 48 : ℝ) * (v + 3) ^ 4 ≤
          2 - (v - 14155 / 100000) ^ 2 / 2 - 1 / 5000 := by
        have hcub : (9 / 400 : ℝ) * v ^ 2 ≤ (9 / 40 : ℝ) * v ^ 2 + (1 / 4 : ℝ) * v ^ 3 + (1 / 48 : ℝ) * v ^ 4 := by
          have h1 : (9 / 400 : ℝ) ≤ 9 / 40 + (1 / 4 : ℝ) * v := by linarith
          have h2 : (9 / 400 : ℝ) * v ^ 2 ≤ (9 / 40 + (1 / 4 : ℝ) * v) * v ^ 2 :=
            mul_le_mul_of_nonneg_right h1 (sq_nonneg v)
          nlinarith [pow_nonneg (sq_nonneg v) 2]
        nlinarith [sq_nonneg (v - 1 / 5)]
      rw [ht_eq] at hlb ⊢
      linarith

/-- Normalized squared modulus `M_2(x, u) = |1 + x e^{iu} + x^2 e^{2iu}|^2 / (1 + x + x^2)^2`. -/
noncomputable def M2Fn (x u : ℝ) : ℝ :=
  1 - 2 * x * wFn x * (1 - Real.cos u) + 4 * x ^ 2 * (1 - Real.cos u) ^ 2 / (1 + x + x ^ 2) ^ 2

/-- Centered phase error `ψ(x, u) = arg(1 + x e^{iu} + x^2 e^{2iu}) - h(x) u`. -/
noncomputable def psiFn (x u : ℝ) : ℝ :=
  Real.arctan ((x * Real.sin u + x ^ 2 * Real.sin (2 * u)) /
    (1 + x * Real.cos u + x ^ 2 * Real.cos (2 * u))) - hFn x * u

lemma norm_sq_one_add_add_sq (x u : ℝ) (hx : 0 ≤ x) :
    ‖(1 : ℂ) + (x : ℂ) * Complex.exp ((u : ℂ) * Complex.I) +
      (x : ℂ) ^ 2 * Complex.exp (2 * (u : ℂ) * Complex.I)‖ ^ 2 =
      (1 + x + x ^ 2) ^ 2 * M2Fn x u := by
  have hre : ((1 : ℂ) + (x : ℂ) * Complex.exp ((u : ℂ) * Complex.I) +
      (x : ℂ) ^ 2 * Complex.exp (2 * (u : ℂ) * Complex.I)).re =
      1 + x * Real.cos u + x ^ 2 * Real.cos (2 * u) := by
    have h2 : (2 : ℂ) * (u : ℂ) * Complex.I = ((2 * u : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have he2r : (Complex.exp (2 * (u : ℂ) * Complex.I)).re = Real.cos (2 * u) := by
      rw [h2, Complex.exp_ofReal_mul_I_re]
    have he2i : (Complex.exp (2 * (u : ℂ) * Complex.I)).im = Real.sin (2 * u) := by
      rw [h2, Complex.exp_ofReal_mul_I_im]
    simp [Complex.add_re, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      he2r, he2i, sq]
  have him : ((1 : ℂ) + (x : ℂ) * Complex.exp ((u : ℂ) * Complex.I) +
      (x : ℂ) ^ 2 * Complex.exp (2 * (u : ℂ) * Complex.I)).im =
      x * Real.sin u + x ^ 2 * Real.sin (2 * u) := by
    have h2 : (2 : ℂ) * (u : ℂ) * Complex.I = ((2 * u : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have he2r : (Complex.exp (2 * (u : ℂ) * Complex.I)).re = Real.cos (2 * u) := by
      rw [h2, Complex.exp_ofReal_mul_I_re]
    have he2i : (Complex.exp (2 * (u : ℂ) * Complex.I)).im = Real.sin (2 * u) := by
      rw [h2, Complex.exp_ofReal_mul_I_im]
    simp [Complex.add_im, Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      he2r, he2i, sq]
  rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
  unfold M2Fn wFn
  have hD : (1 + x + x ^ 2) ^ 2 ≠ 0 := (pow_pos (one_add_x_add_sq_pos hx) 2).ne'
  have hc2 : Real.cos (2 * u) = 2 * Real.cos u ^ 2 - 1 := Real.cos_two_mul u
  have hs2 : Real.sin (2 * u) = 2 * Real.sin u * Real.cos u := Real.sin_two_mul u
  have hcs : Real.sin u ^ 2 + Real.cos u ^ 2 = 1 := Real.sin_sq_add_cos_sq u
  rw [hc2, hs2]
  field_simp [hD]
  linear_combination (x ^ 2 + 4 * x ^ 3 * Real.cos u + 4 * x ^ 4 * Real.cos u ^ 2) * hcs

lemma re_one_add_add_sq_pos {x u : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hxu : x * u ^ 2 ≤ (11 / 20 : ℝ) ^ 2) :
    0 < 1 + x * Real.cos u + x ^ 2 * Real.cos (2 * u) := by
  by_cases hxh : x ≤ 1 / 2
  · have hc1 : -1 ≤ Real.cos u := Real.neg_one_le_cos u
    have hc2 : -1 ≤ Real.cos (2 * u) := Real.neg_one_le_cos (2 * u)
    nlinarith
  · have hu2 : u ^ 2 ≤ 605 / 1000 := by nlinarith
    have hc1 : 1 - u ^ 2 / 2 ≤ Real.cos u := by linarith [one_sub_cos_le_half_sq u]
    have hc2 : 1 - 2 * u ^ 2 ≤ Real.cos (2 * u) := by
      have := one_sub_cos_le_half_sq (2 * u); linarith
    nlinarith

lemma M2Fn_ge_63_100 {x u : ℝ} (hx0 : 0 ≤ x) (_hx1 : x ≤ 1)
    (hxu : x * u ^ 2 ≤ (11 / 20 : ℝ) ^ 2) :
    (63 / 100 : ℝ) ≤ M2Fn x u := by
  unfold M2Fn
  have hs : 1 - Real.cos u ≤ u ^ 2 / 2 := one_sub_cos_le_half_sq u
  have hw_nn : 0 ≤ wFn x := by unfold wFn; positivity
  have hw_le : wFn x ≤ 6 / 5 := wFn_le x
  have hsq : 0 ≤ 4 * x ^ 2 * (1 - Real.cos u) ^ 2 / (1 + x + x ^ 2) ^ 2 := by positivity
  have hprod : 2 * x * wFn x * (1 - Real.cos u) ≤ x * wFn x * u ^ 2 := by
    have : 0 ≤ 2 * x * wFn x := by positivity
    nlinarith
  have hxw : x * wFn x * u ^ 2 ≤ (6 / 5 : ℝ) * (11 / 20) ^ 2 := by
    have h1 : x * wFn x * u ^ 2 = wFn x * (x * u ^ 2) := by ring
    rw [h1]
    exact mul_le_mul hw_le hxu (by positivity) (by norm_num)
  linarith

lemma complex_one_add_add_sq_polar {x u : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hxu : x * u ^ 2 ≤ (11 / 20 : ℝ) ^ 2) :
    (1 : ℂ) + (x : ℂ) * Complex.exp ((u : ℂ) * Complex.I) +
      (x : ℂ) ^ 2 * Complex.exp (2 * (u : ℂ) * Complex.I) =
      (((1 + x + x ^ 2) * Real.sqrt (M2Fn x u) : ℝ) : ℂ) *
        Complex.exp (((psiFn x u + hFn x * u : ℝ) : ℂ) * Complex.I) := by
  set z : ℂ := (1 : ℂ) + (x : ℂ) * Complex.exp ((u : ℂ) * Complex.I) +
      (x : ℂ) ^ 2 * Complex.exp (2 * (u : ℂ) * Complex.I)
  have hre : z.re = 1 + x * Real.cos u + x ^ 2 * Real.cos (2 * u) := by
    have h2 : (2 : ℂ) * (u : ℂ) * Complex.I = ((2 * u : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have he2r : (Complex.exp (2 * (u : ℂ) * Complex.I)).re = Real.cos (2 * u) := by
      rw [h2, Complex.exp_ofReal_mul_I_re]
    have he2i : (Complex.exp (2 * (u : ℂ) * Complex.I)).im = Real.sin (2 * u) := by
      rw [h2, Complex.exp_ofReal_mul_I_im]
    dsimp only [z]
    simp [Complex.add_re, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      he2r, he2i, sq]
  have him : z.im = x * Real.sin u + x ^ 2 * Real.sin (2 * u) := by
    have h2 : (2 : ℂ) * (u : ℂ) * Complex.I = ((2 * u : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have he2r : (Complex.exp (2 * (u : ℂ) * Complex.I)).re = Real.cos (2 * u) := by
      rw [h2, Complex.exp_ofReal_mul_I_re]
    have he2i : (Complex.exp (2 * (u : ℂ) * Complex.I)).im = Real.sin (2 * u) := by
      rw [h2, Complex.exp_ofReal_mul_I_im]
    dsimp only [z]
    simp [Complex.add_im, Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      he2r, he2i, sq]
  have hre_pos : 0 < z.re := by rw [hre]; exact re_one_add_add_sq_pos hx0 hx1 hxu
  have hnorm : ‖z‖ = (1 + x + x ^ 2) * Real.sqrt (M2Fn x u) := by
    have hsq := norm_sq_one_add_add_sq x u hx0
    have hM : 0 ≤ M2Fn x u := by linarith [M2Fn_ge_63_100 hx0 hx1 hxu]
    have hD : 0 ≤ 1 + x + x ^ 2 := (one_add_x_add_sq_pos hx0).le
    rw [← Real.sqrt_sq (norm_nonneg z), hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hD]
  have hang : psiFn x u + hFn x * u = Real.arctan (z.im / z.re) := by
    unfold psiFn; rw [hre, him]; ring
  rw [← hnorm, hang]
  apply Complex.ext
  · rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.cos_arctan]
    have h1 : Real.sqrt (1 + (z.im / z.re) ^ 2) = ‖z‖ / z.re := by
      have hsq : 1 + (z.im / z.re) ^ 2 = (‖z‖ / z.re) ^ 2 := by
        rw [div_pow, div_pow, Complex.sq_norm, Complex.normSq_apply]; field_simp [hre_pos.ne']
      rw [hsq, Real.sqrt_sq (div_nonneg (norm_nonneg z) hre_pos.le)]
    rw [h1]
    have hnz : ‖z‖ ≠ 0 := by
      intro h0; have := norm_eq_zero.mp h0; rw [this] at hre_pos; simp at hre_pos
    field_simp [hre_pos.ne', hnz]
  · rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, Real.sin_arctan]
    have h1 : Real.sqrt (1 + (z.im / z.re) ^ 2) = ‖z‖ / z.re := by
      have hsq : 1 + (z.im / z.re) ^ 2 = (‖z‖ / z.re) ^ 2 := by
        rw [div_pow, div_pow, Complex.sq_norm, Complex.normSq_apply]; field_simp [hre_pos.ne']
      rw [hsq, Real.sqrt_sq (div_nonneg (norm_nonneg z) hre_pos.le)]
    rw [h1]
    have hnz : ‖z‖ ≠ 0 := by
      intro h0; have := norm_eq_zero.mp h0; rw [this] at hre_pos; simp at hre_pos
    field_simp [hre_pos.ne', hnz]

private lemma poly_P1_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ ((156 / 1000 : ℝ) - (8 / 25 : ℝ) * (121 / 400)) *
        (1 + 4 * x + x ^ 2) * (1 + x + x ^ 2) ^ 2 +
      (8 / 25 : ℝ) * (1 + x + x ^ 2) ^ 4 - x * (1 + 4 * x + x ^ 2) ^ 2 +
      (139 / 100 : ℝ) * x * (1 + x + x ^ 2) ^ 2 := by
  by_cases hxh : x ≤ 1 / 2
  · set u := 2 * x
    have hu0 : 0 ≤ u := by dsimp only [u]; linarith
    have hu1 : 0 ≤ 1 - u := by dsimp only [u]; linarith
    have hident : ((156 / 1000 : ℝ) - (8 / 25 : ℝ) * (121 / 400)) *
          (1 + 4 * x + x ^ 2) * (1 + x + x ^ 2) ^ 2 +
        (8 / 25 : ℝ) * (1 + x + x ^ 2) ^ 4 - x * (1 + 4 * x + x ^ 2) ^ 2 +
        (139 / 100 : ℝ) * x * (1 + x + x ^ 2) ^ 2 =
        (237 / 625 : ℝ) * (1 - u) ^ 8 + (20231 / 5000 : ℝ) * u * (1 - u) ^ 7 +
        (21723 / 1250 : ℝ) * u ^ 2 * (1 - u) ^ 6 + (791301 / 20000 : ℝ) * u ^ 3 * (1 - u) ^ 5 +
        (130801 / 2500 : ℝ) * u ^ 4 * (1 - u) ^ 4 + (3280047 / 80000 : ℝ) * u ^ 5 * (1 - u) ^ 3 +
        (1476591 / 80000 : ℝ) * u ^ 6 * (1 - u) ^ 2 + (348797 / 80000 : ℝ) * u ^ 7 * (1 - u) +
        (35013 / 80000 : ℝ) * u ^ 8 := by dsimp only [u]; ring
    rw [hident]; positivity
  · set u := 2 * x - 1
    have hu0 : 0 ≤ u := by dsimp only [u]; linarith
    have hu1 : 0 ≤ 1 - u := by dsimp only [u]; linarith
    have hident : ((156 / 1000 : ℝ) - (8 / 25 : ℝ) * (121 / 400)) *
          (1 + 4 * x + x ^ 2) * (1 + x + x ^ 2) ^ 2 +
        (8 / 25 : ℝ) * (1 + x + x ^ 2) ^ 4 - x * (1 + 4 * x + x ^ 2) ^ 2 +
        (139 / 100 : ℝ) * x * (1 + x + x ^ 2) ^ 2 =
        (35013 / 80000 : ℝ) * (1 - u) ^ 8 + (211411 / 80000 : ℝ) * u * (1 - u) ^ 7 +
        (514889 / 80000 : ℝ) * u ^ 2 * (1 - u) ^ 6 + (825921 / 80000 : ℝ) * u ^ 3 * (1 - u) ^ 5 +
        (766011 / 40000 : ℝ) * u ^ 4 * (1 - u) ^ 4 + (697377 / 20000 : ℝ) * u ^ 5 * (1 - u) ^ 3 +
        (398001 / 10000 : ℝ) * u ^ 6 * (1 - u) ^ 2 + (118071 / 5000 : ℝ) * u ^ 7 * (1 - u) +
        (14067 / 2500 : ℝ) * u ^ 8 := by dsimp only [u]; ring
    rw [hident]; positivity

private lemma poly_P2_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ (28 / 100 : ℝ) * (1 + x + x ^ 2) ^ 4 -
      (1 / 6 : ℝ) * (1 + 4 * x + x ^ 2) * (1 + x + x ^ 2) ^ 2 +
      x * ((1 + 4 * x + x ^ 2) ^ 2 - 2 * (1 + x + x ^ 2) ^ 2 -
        4 * (121 / 800 : ℝ) * (1 + 4 * x + x ^ 2) + 4 * (121 / 800 : ℝ) ^ 2) := by
  by_cases hx18 : x ≤ 1 / 8
  · set v := 8 * x
    have hv0 : 0 ≤ v := by dsimp only [v]; linarith
    have hv1 : 0 ≤ 1 - v := by dsimp only [v]; linarith
    have hident : (28 / 100 : ℝ) * (1 + x + x ^ 2) ^ 4 -
        (1 / 6 : ℝ) * (1 + 4 * x + x ^ 2) * (1 + x + x ^ 2) ^ 2 +
        x * ((1 + 4 * x + x ^ 2) ^ 2 - 2 * (1 + x + x ^ 2) ^ 2 -
          4 * (121 / 800 : ℝ) * (1 + 4 * x + x ^ 2) + 4 * (121 / 800 : ℝ) ^ 2) =
        (17 / 150 : ℝ) * (1 - v) ^ 8 + (2812723 / 3840000 : ℝ) * v * (1 - v) ^ 7 +
        (7646261 / 3840000 : ℝ) * v ^ 2 * (1 - v) ^ 6 + (22561291 / 7680000 : ℝ) * v ^ 3 * (1 - v) ^ 5 +
        (242437 / 96000 : ℝ) * v ^ 4 * (1 - v) ^ 4 + (7735793 / 6144000 : ℝ) * v ^ 5 * (1 - v) ^ 3 +
        (336356723 / 983040000 : ℝ) * v ^ 6 * (1 - v) ^ 2 + (46073491 / 983040000 : ℝ) * v ^ 7 * (1 - v) +
        (125987341 / 31457280000 : ℝ) * v ^ 8 := by dsimp only [v]; ring
    rw [hident]; positivity
  · by_cases hx14 : x ≤ 1 / 4
    · set v := 8 * x - 1
      have hv0 : 0 ≤ v := by dsimp only [v]; linarith
      have hv1 : 0 ≤ 1 - v := by dsimp only [v]; linarith
      have hident : (28 / 100 : ℝ) * (1 + x + x ^ 2) ^ 4 -
          (1 / 6 : ℝ) * (1 + 4 * x + x ^ 2) * (1 + x + x ^ 2) ^ 2 +
          x * ((1 + 4 * x + x ^ 2) ^ 2 - 2 * (1 + x + x ^ 2) ^ 2 -
            4 * (121 / 800 : ℝ) * (1 + 4 * x + x ^ 2) + 4 * (121 / 800 : ℝ) ^ 2) =
          (125987341 / 31457280000 : ℝ) * (1 - v) ^ 8 + (33840359 / 1966080000 : ℝ) * v * (1 - v) ^ 7 +
          (52913417 / 393216000 : ℝ) * v ^ 2 * (1 - v) ^ 6 + (115367221 / 163840000 : ℝ) * v ^ 3 * (1 - v) ^ 5 +
          (119711261 / 65536000 : ℝ) * v ^ 4 * (1 - v) ^ 4 + (105613767 / 40960000 : ℝ) * v ^ 5 * (1 - v) ^ 3 +
          (83877363 / 40960000 : ℝ) * v ^ 6 * (1 - v) ^ 2 + (1771539 / 2048000 : ℝ) * v ^ 7 * (1 - v) +
          (6218599 / 40960000 : ℝ) * v ^ 8 := by dsimp only [v]; ring
      rw [hident]; positivity
    · set v := (4 * x - 1) / 3
      have hv0 : 0 ≤ v := by dsimp only [v]; linarith
      have hv1 : 0 ≤ 1 - v := by dsimp only [v]; linarith
      have hident : (28 / 100 : ℝ) * (1 + x + x ^ 2) ^ 4 -
          (1 / 6 : ℝ) * (1 + 4 * x + x ^ 2) * (1 + x + x ^ 2) ^ 2 +
          x * ((1 + 4 * x + x ^ 2) ^ 2 - 2 * (1 + x + x ^ 2) ^ 2 -
            4 * (121 / 800 : ℝ) * (1 + 4 * x + x ^ 2) + 4 * (121 / 800 : ℝ) ^ 2) =
          (6218599 / 40960000 : ℝ) * (1 - v) ^ 8 + (4239277 / 1280000 : ℝ) * v * (1 - v) ^ 7 +
          (141856697 / 5120000 : ℝ) * v ^ 2 * (1 - v) ^ 6 + (18387551 / 160000 : ℝ) * v ^ 3 * (1 - v) ^ 5 +
          (6876199 / 25600 : ℝ) * v ^ 4 * (1 - v) ^ 4 + (239250551 / 640000 : ℝ) * v ^ 5 * (1 - v) ^ 3 +
          (198213331 / 640000 : ℝ) * v ^ 6 * (1 - v) ^ 2 + (91019789 / 640000 : ℝ) * v ^ 7 * (1 - v) +
          (4502641 / 160000 : ℝ) * v ^ 8 := by dsimp only [v]; ring
      rw [hident]; positivity

private lemma poly_P3a_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ (138 / 100 : ℝ) * (1 + x + x ^ 2) * ((1 + x + x ^ 2) ^ 2 - 1 / 25) -
      (1 - x ^ 2) * (1 + 7 * x + x ^ 2) := by
  by_cases hx14 : x ≤ 1 / 4
  · set v := 4 * x
    have hv0 : 0 ≤ v := by dsimp only [v]; linarith
    have hv1 : 0 ≤ 1 - v := by dsimp only [v]; linarith
    have hid : (138 / 100 : ℝ) * (1 + x + x ^ 2) * ((1 + x + x ^ 2) ^ 2 - 1 / 25) -
        (1 - x ^ 2) * (1 + 7 * x + x ^ 2) =
        (203 / 625 : ℝ) * (1 - v) ^ 6 + (61 / 50 : ℝ) * v * (1 - v) ^ 5 +
        (34841 / 20000 : ℝ) * v ^ 2 * (1 - v) ^ 4 + (121961 / 80000 : ℝ) * v ^ 3 * (1 - v) ^ 3 +
        (118839 / 80000 : ℝ) * v ^ 4 * (1 - v) ^ 2 + (311931 / 256000 : ℝ) * v ^ 5 * (1 - v) +
        (2104281 / 5120000 : ℝ) * v ^ 6 := by dsimp only [v]; ring
    rw [hid]; positivity
  · by_cases hx12 : x ≤ 1 / 2
    · set v := 4 * x - 1
      have hv0 : 0 ≤ v := by dsimp only [v]; linarith
      have hv1 : 0 ≤ 1 - v := by dsimp only [v]; linarith
      have hid : (138 / 100 : ℝ) * (1 + x + x ^ 2) * ((1 + x + x ^ 2) ^ 2 - 1 / 25) -
          (1 - x ^ 2) * (1 + 7 * x + x ^ 2) =
          (2104281 / 5120000 : ℝ) * (1 - v) ^ 6 + (1188297 / 320000 : ℝ) * v * (1 - v) ^ 5 +
          (17869089 / 1280000 : ℝ) * v ^ 2 * (1 - v) ^ 4 + (547579 / 20000 : ℝ) * v ^ 3 * (1 - v) ^ 3 +
          (9410051 / 320000 : ℝ) * v ^ 4 * (1 - v) ^ 2 + (65687 / 4000 : ℝ) * v ^ 5 * (1 - v) +
          (298947 / 80000 : ℝ) * v ^ 6 := by dsimp only [v]; ring
      rw [hid]; positivity
    · set v := 2 * x - 1
      have hv0 : 0 ≤ v := by dsimp only [v]; linarith
      have hv1 : 0 ≤ 1 - v := by dsimp only [v]; linarith
      have hid : (138 / 100 : ℝ) * (1 + x + x ^ 2) * ((1 + x + x ^ 2) ^ 2 - 1 / 25) -
          (1 - x ^ 2) * (1 + 7 * x + x ^ 2) =
          (298947 / 80000 : ℝ) * (1 - v) ^ 6 + (1376783 / 40000 : ℝ) * v * (1 - v) ^ 5 +
          (647231 / 5000 : ℝ) * v ^ 2 * (1 - v) ^ 4 + (2544533 / 10000 : ℝ) * v ^ 3 * (1 - v) ^ 3 +
          (1381881 / 5000 : ℝ) * v ^ 4 * (1 - v) ^ 2 + (197199 / 1250 : ℝ) * v ^ 5 * (1 - v) +
          (23184 / 625 : ℝ) * v ^ 6 := by dsimp only [v]; ring
      rw [hid]; positivity

private lemma poly_P3b_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ (138 / 100 : ℝ) * (1 + x + x ^ 2) *
        ((1 + x + x ^ 2) ^ 2 - 2 * (1 + 4 * x + x ^ 2) * (121 / 800) + (4 / 5) * (121 / 800) - 1 / 25) -
      (1 - x ^ 2) * (1 + 7 * x + x ^ 2 - 4 * (121 / 800)) := by
  by_cases hx14 : x ≤ 1 / 4
  · set v := 4 * x
    have hv0 : 0 ≤ v := by dsimp only [v]; linarith
    have hv1 : 0 ≤ 1 - v := by dsimp only [v]; linarith
    have hid : (138 / 100 : ℝ) * (1 + x + x ^ 2) *
          ((1 + x + x ^ 2) ^ 2 - 2 * (1 + 4 * x + x ^ 2) * (121 / 800) + (4 / 5) * (121 / 800) - 1 / 25) -
        (1 - x ^ 2) * (1 + 7 * x + x ^ 2 - 4 * (121 / 800)) =
        (67933 / 100000 : ℝ) * (1 - v) ^ 6 + (229369 / 80000 : ℝ) * v * (1 - v) ^ 5 +
        (1790297 / 400000 : ℝ) * v ^ 2 * (1 - v) ^ 4 + (19495323 / 6400000 : ℝ) * v ^ 3 * (1 - v) ^ 3 +
        (20474163 / 25600000 : ℝ) * v ^ 4 * (1 - v) ^ 2 + (277867 / 2560000 : ℝ) * v ^ 5 * (1 - v) +
        (215331 / 3200000 : ℝ) * v ^ 6 := by dsimp only [v]; ring
    rw [hid]; positivity
  · by_cases hx12 : x ≤ 1 / 2
    · set v := 4 * x - 1
      have hv0 : 0 ≤ v := by dsimp only [v]; linarith
      have hv1 : 0 ≤ 1 - v := by dsimp only [v]; linarith
      have hid : (138 / 100 : ℝ) * (1 + x + x ^ 2) *
            ((1 + x + x ^ 2) ^ 2 - 2 * (1 + 4 * x + x ^ 2) * (121 / 800) + (4 / 5) * (121 / 800) - 1 / 25) -
          (1 - x ^ 2) * (1 + 7 * x + x ^ 2 - 4 * (121 / 800)) =
          (215331 / 3200000 : ℝ) * (1 - v) ^ 6 + (8946553 / 12800000 : ℝ) * v * (1 - v) ^ 5 +
          (96046343 / 25600000 : ℝ) * v ^ 2 * (1 - v) ^ 4 + (62572223 / 6400000 : ℝ) * v ^ 3 * (1 - v) ^ 3 +
          (10287909 / 800000 : ℝ) * v ^ 4 * (1 - v) ^ 2 + (2659631 / 320000 : ℝ) * v ^ 5 * (1 - v) +
          (3373689 / 1600000 : ℝ) * v ^ 6 := by dsimp only [v]; ring
      rw [hid]; positivity
    · set v := 2 * x - 1
      have hv0 : 0 ≤ v := by dsimp only [v]; linarith
      have hv1 : 0 ≤ 1 - v := by dsimp only [v]; linarith
      have hid : (138 / 100 : ℝ) * (1 + x + x ^ 2) *
            ((1 + x + x ^ 2) ^ 2 - 2 * (1 + 4 * x + x ^ 2) * (121 / 800) + (4 / 5) * (121 / 800) - 1 / 25) -
          (1 - x ^ 2) * (1 + 7 * x + x ^ 2 - 4 * (121 / 800)) =
          (3373689 / 1600000 : ℝ) * (1 - v) ^ 6 + (8532523 / 400000 : ℝ) * v * (1 - v) ^ 5 +
          (138806637 / 1600000 : ℝ) * v ^ 2 * (1 - v) ^ 4 + (145309489 / 800000 : ℝ) * v ^ 3 * (1 - v) ^ 3 +
          (83037863 / 400000 : ℝ) * v ^ 4 * (1 - v) ^ 2 + (12354887 / 100000 : ℝ) * v ^ 5 * (1 - v) +
          (752031 / 25000 : ℝ) * v ^ 6 := by dsimp only [v]; ring
      rw [hid]; positivity

private lemma poly_H1_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 121 / 800) :
    0 ≤ (118 / 100 : ℝ) ^ 2 * ((1 + x + x ^ 2) ^ 2 - 2 * (1 + 4 * x + x ^ 2) * x) -
      ((1 - x) ^ 4 + 4 * (1 - x) ^ 2 * x) := by
  set v := (800 / 121 : ℝ) * x
  have hv0 : 0 ≤ v := by dsimp only [v]; linarith
  have hv1 : 0 ≤ 1 - v := by dsimp only [v]; linarith
  have hid : (118 / 100 : ℝ) ^ 2 * ((1 + x + x ^ 2) ^ 2 - 2 * (1 + 4 * x + x ^ 2) * x) -
      ((1 - x) ^ 4 + 4 * (1 - x) ^ 2 * x) =
      (981 / 2500 : ℝ) * (1 - v) ^ 4 + (981 / 625 : ℝ) * v * (1 - v) ^ 3 +
      (717083679 / 320000000 : ℝ) * v ^ 2 * (1 - v) ^ 2 +
      (214811679 / 160000000 : ℝ) * v ^ 3 * (1 - v) +
      (285790058862261 / 1024000000000000 : ℝ) * v ^ 4 := by dsimp only [v]; ring
  rw [hid]; positivity

private lemma poly_H2_nonneg {x : ℝ} (hx0 : 121 / 800 ≤ x) :
    0 ≤ (118 / 100 : ℝ) ^ 2 * ((1 + x + x ^ 2) ^ 2 - 2 * (1 + 4 * x + x ^ 2) * (121 / 800)) -
      ((1 - x) ^ 4 + 4 * (1 - x) ^ 2 * (121 / 800)) := by
  set y := x - 121 / 800
  have hy0 : 0 ≤ y := by dsimp only [y]; linarith
  have hid : (118 / 100 : ℝ) ^ 2 * ((1 + x + x ^ 2) ^ 2 - 2 * (1 + 4 * x + x ^ 2) * (121 / 800)) -
      ((1 - x) ^ 4 + 4 * (1 - x) ^ 2 * (121 / 800)) =
      (285790058862261 / 1024000000000000 : ℝ) +
      (1894157709741 / 320000000000 : ℝ) * y +
      (226770063 / 800000000 : ℝ) * y ^ 2 +
      (3511101 / 500000 : ℝ) * y ^ 3 + (981 / 2500 : ℝ) * y ^ 4 := by dsimp only [y]; ring
  rw [hid]; positivity

private lemma neg_half_log_M2_deriv_nn {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hy0 : 0 ≤ y) (hxy : x * y ^ 2 ≤ (11 / 20 : ℝ) ^ 2) :
    0 ≤ x * wFn x * y + (8 / 25 : ℝ) * x * y ^ 3 -
      (x * wFn x - 4 * x ^ 2 * (1 - Real.cos y) / (1 + x + x ^ 2) ^ 2) * Real.sin y / M2Fn x y := by
  have hD_pos : 0 < 1 + x + x ^ 2 := one_add_x_add_sq_pos hx0
  have hw_pos : 0 < wFn x := by unfold wFn; positivity
  have hM : (63 / 100 : ℝ) ≤ M2Fn x y := M2Fn_ge_63_100 hx0 hx1 hxy
  have hM_pos : 0 < M2Fn x y := by linarith
  set s := 1 - Real.cos y
  have hs0 : 0 ≤ s := by linarith [Real.cos_le_one y]
  have hs_ub : s ≤ y ^ 2 / 2 := one_sub_cos_le_half_sq y
  have hM_w : 1 - (121 / 400 : ℝ) * wFn x ≤ M2Fn x y := by
    unfold M2Fn
    have h1 : 2 * x * wFn x * (1 - Real.cos y) ≤ (121 / 400 : ℝ) * wFn x := by
      have h2 : 2 * x * (1 - Real.cos y) ≤ x * y ^ 2 := by nlinarith [hs_ub]
      have h3 : (2 * x * (1 - Real.cos y)) * wFn x ≤ (121 / 400 : ℝ) * wFn x :=
        mul_le_mul_of_nonneg_right (by linarith) hw_pos.le
      linarith
    have hsq : 0 ≤ 4 * x ^ 2 * (1 - Real.cos y) ^ 2 / (1 + x + x ^ 2) ^ 2 := by positivity
    linarith
  rw [sub_nonneg, div_le_iff₀ hM_pos]
  have hterm_extra : 0 ≤ x * wFn x * y * (4 * x ^ 2 * s ^ 2 / (1 + x + x ^ 2) ^ 2) := by positivity
  have hrew : (x * wFn x * y + (8 / 25 : ℝ) * x * y ^ 3) * M2Fn x y -
      (x * wFn x - 4 * x ^ 2 * s / (1 + x + x ^ 2) ^ 2) * Real.sin y =
      x * wFn x * (y - Real.sin y) - 2 * (x * wFn x) ^ 2 * s * y +
        (4 * x ^ 2 * s / (1 + x + x ^ 2) ^ 2) * Real.sin y +
        (8 / 25 : ℝ) * x * y ^ 3 * M2Fn x y +
        x * wFn x * y * (4 * x ^ 2 * s ^ 2 / (1 + x + x ^ 2) ^ 2) := by
    unfold M2Fn; dsimp only [s]; ring
  suffices hcore : 0 ≤ x * wFn x * (y - Real.sin y) - 2 * (x * wFn x) ^ 2 * s * y +
      (4 * x ^ 2 * s / (1 + x + x ^ 2) ^ 2) * Real.sin y +
      (8 / 25 : ℝ) * x * y ^ 3 * M2Fn x y by linarith
  by_cases hy1 : y ≤ 11 / 10
  · have h5 := sin_le_fifth_of_nonneg hy0
    have hsub : (156 / 1000 : ℝ) * y ^ 3 ≤ y - Real.sin y := by
      have hy2 : y ^ 2 ≤ 121 / 100 := by nlinarith
      have hy3 : 0 ≤ y ^ 3 := pow_nonneg hy0 3
      have : y ^ 5 ≤ (121 / 100 : ℝ) * y ^ 3 := by nlinarith
      linarith
    have hsin_lb : (79 / 100 : ℝ) * y ≤ Real.sin y := by
      have h3 := sin_ge_sub_cube_of_nonneg hy0
      have hy2 : y ^ 2 ≤ 121 / 100 := by nlinarith
      have : y ^ 3 ≤ (121 / 100 : ℝ) * y := by nlinarith
      linarith
    have hs_lb : (44 / 100 : ℝ) * y ^ 2 ≤ s := by
      have h4 := one_sub_cos_ge_quad y
      have hy2 : y ^ 2 ≤ 121 / 100 := by nlinarith
      have : y ^ 4 ≤ (121 / 100 : ℝ) * y ^ 2 := by nlinarith [sq_nonneg y]
      linarith
    have h2xw : 2 * (x * wFn x) ^ 2 * s * y ≤ (x * wFn x) ^ 2 * y ^ 3 := by
      have hmul := mul_le_mul_of_nonneg_left hs_ub (by positivity : 0 ≤ 2 * (x * wFn x) ^ 2 * y)
      linarith
    have hsin_term : (139 / 100 : ℝ) * (x ^ 2 / (1 + x + x ^ 2) ^ 2) * y ^ 3 ≤
        (4 * x ^ 2 * s / (1 + x + x ^ 2) ^ 2) * Real.sin y := by
      have h1 : (139 / 400 : ℝ) * y ^ 3 ≤ s * Real.sin y := by
        have := mul_le_mul hs_lb hsin_lb (by positivity) hs0
        have hy3 : 0 ≤ y ^ 3 := pow_nonneg hy0 3
        linarith
      have h2 : 0 ≤ 4 * x ^ 2 / (1 + x + x ^ 2) ^ 2 := by positivity
      have h3 := mul_le_mul_of_nonneg_left h1 h2
      have hl : (4 * x ^ 2 / (1 + x + x ^ 2) ^ 2) * ((139 / 400 : ℝ) * y ^ 3) =
          (139 / 100 : ℝ) * (x ^ 2 / (1 + x + x ^ 2) ^ 2) * y ^ 3 := by ring
      have hr : (4 * x ^ 2 / (1 + x + x ^ 2) ^ 2) * (s * Real.sin y) =
          (4 * x ^ 2 * s / (1 + x + x ^ 2) ^ 2) * Real.sin y := by ring
      linarith
    have hcoeff_nn : 0 ≤ (156 / 1000 : ℝ) * wFn x + (8 / 25 : ℝ) * (1 - (121 / 400 : ℝ) * wFn x) -
        x * (wFn x) ^ 2 + (139 / 100 : ℝ) * (x / (1 + x + x ^ 2) ^ 2) := by
      unfold wFn
      have hD4 : 0 < (1 + x + x ^ 2) ^ 4 := pow_pos hD_pos 4
      have hdiv := div_nonneg (poly_P1_nonneg hx0 hx1) hD4.le
      have heq_gen : ∀ D W : ℝ, D ≠ 0 →
          (((156 / 1000 : ℝ) - (8 / 25 : ℝ) * (121 / 400)) * W * D ^ 2 +
            (8 / 25 : ℝ) * D ^ 4 - x * W ^ 2 + (139 / 100 : ℝ) * x * D ^ 2) / D ^ 4 =
          (156 / 1000 : ℝ) * (W / D ^ 2) +
          (8 / 25 : ℝ) * (1 - (121 / 400 : ℝ) * (W / D ^ 2)) -
          x * (W / D ^ 2) ^ 2 + (139 / 100 : ℝ) * (x / D ^ 2) := by
        intro D W hD; field_simp [hD]; ring
      rw [← heq_gen (1 + x + x ^ 2) (1 + 4 * x + x ^ 2) hD_pos.ne']
      exact hdiv
    have hM_term : (8 / 25 : ℝ) * x * y ^ 3 * (1 - (121 / 400 : ℝ) * wFn x) ≤
        (8 / 25 : ℝ) * x * y ^ 3 * M2Fn x y :=
      mul_le_mul_of_nonneg_left hM_w (by positivity)
    have hsub_x := mul_le_mul_of_nonneg_left hsub (mul_nonneg hx0 hw_pos.le)
    have hcombine : x * y ^ 3 * ((156 / 1000 : ℝ) * wFn x +
          (8 / 25 : ℝ) * (1 - (121 / 400 : ℝ) * wFn x) -
          x * (wFn x) ^ 2 + (139 / 100 : ℝ) * (x / (1 + x + x ^ 2) ^ 2)) ≤
        x * wFn x * (y - Real.sin y) - 2 * (x * wFn x) ^ 2 * s * y +
        (4 * x ^ 2 * s / (1 + x + x ^ 2) ^ 2) * Real.sin y +
        (8 / 25 : ℝ) * x * y ^ 3 * M2Fn x y := by
      have hid : x * y ^ 3 * ((156 / 1000 : ℝ) * wFn x +
            (8 / 25 : ℝ) * (1 - (121 / 400 : ℝ) * wFn x) -
            x * (wFn x) ^ 2 + (139 / 100 : ℝ) * (x / (1 + x + x ^ 2) ^ 2)) =
          x * wFn x * ((156 / 1000 : ℝ) * y ^ 3) - (x * wFn x) ^ 2 * y ^ 3 +
          (139 / 100 : ℝ) * (x ^ 2 / (1 + x + x ^ 2) ^ 2) * y ^ 3 +
          (8 / 25 : ℝ) * x * y ^ 3 * (1 - (121 / 400 : ℝ) * wFn x) := by ring
      linarith only [hid, hsub_x, h2xw, hsin_term, hM_term]
    exact le_trans (mul_nonneg (mul_nonneg hx0 (pow_nonneg hy0 3)) hcoeff_nn) hcombine
  · have hy_ge : (11 / 10 : ℝ) ≤ y := le_of_not_ge hy1
    have hxw_s : 2 * x * wFn x * s ≤ 363 / 1000 := by
      have hw := wFn_le x
      have h1 : 2 * x * wFn x * s ≤ wFn x * (x * y ^ 2) := by
        have : 0 ≤ 2 * x * wFn x := by positivity
        nlinarith only [this, hs_ub]
      have h2 : wFn x * (x * y ^ 2) ≤ (6 / 5 : ℝ) * (11 / 20) ^ 2 :=
        mul_le_mul hw hxy (by positivity) (by norm_num)
      linarith only [h1, h2]
    have hy3 : (121 / 100 : ℝ) * y ≤ y ^ 3 := by
      have hy2 : (121 / 100 : ℝ) ≤ y ^ 2 := by nlinarith only [hy_ge]
      nlinarith only [hy2, hy_ge]
    have hM_term : (8 / 25 : ℝ) * (121 / 100) * (63 / 100) * (x * y) ≤
        (8 / 25 : ℝ) * x * y ^ 3 * M2Fn x y := by
      have h1 : (121 / 100 : ℝ) * (63 / 100) * y ≤ y ^ 3 * M2Fn x y := by nlinarith only [hy3, hM, hy0]
      have h2 : 0 ≤ (8 / 25 : ℝ) * x := by positivity
      nlinarith only [h1, h2]
    by_cases hsin_nn : 0 ≤ Real.sin y
    · have hsin_ub := sin_le_82_100_mul hy_ge
      have hpos_sin : 0 ≤ (4 * x ^ 2 * s / (1 + x + x ^ 2) ^ 2) * Real.sin y := by positivity
      have h2xw : 2 * (x * wFn x) ^ 2 * s * y ≤ (363 / 1000 : ℝ) * (x * wFn x * y) := by
        have : 0 ≤ x * wFn x * y := by positivity
        nlinarith only [hxw_s, this]
      have h1 : (18 / 100 : ℝ) * (x * wFn x * y) ≤ x * wFn x * (y - Real.sin y) := by
        have : 0 ≤ x * wFn x := by positivity
        nlinarith only [hsin_ub, this]
      have hw_le : wFn x ≤ 6 / 5 := wFn_le x
      have hxy_nn : 0 ≤ x * y := by positivity
      have hcmp : (363 / 1000 - 18 / 100 : ℝ) * (x * wFn x * y) ≤
          (8 / 25 : ℝ) * (121 / 100) * (63 / 100) * (x * y) := by
        have : (363 / 1000 - 18 / 100 : ℝ) * wFn x ≤ (8 / 25 : ℝ) * (121 / 100) * (63 / 100) := by
          linarith only [hw_le]
        have hm := mul_le_mul_of_nonneg_left this hxy_nn
        linarith only [hm]
      linarith only [h1, h2xw, hpos_sin, hM_term, hcmp]
    · have hy_gt_pi : Real.pi < y := by
        by_contra hle_pi
        push Not at hle_pi
        exact hsin_nn (Real.sin_nonneg_of_mem_Icc ⟨hy0, hle_pi⟩)
      have hy_gt3 : (3 : ℝ) < y := lt_trans Real.pi_gt_three hy_gt_pi
      have hx_small : x ≤ 1 / 25 := by nlinarith only [hxy, hy_gt3, hx0]
      have hs_le2 : s ≤ 2 := by linarith [Real.neg_one_le_cos y]
      have hsin_ge : -1 ≤ Real.sin y := Real.neg_one_le_sin y
      have hneg_sin : -((8 / 25 : ℝ) * (x * wFn x)) ≤
          (4 * x ^ 2 * s / (1 + x + x ^ 2) ^ 2) * Real.sin y := by
        have h1 : 4 * x ^ 2 * s / (1 + x + x ^ 2) ^ 2 ≤ (8 / 25 : ℝ) * (x * wFn x) := by
          unfold wFn
          have hW : 1 ≤ 1 + 4 * x + x ^ 2 := by nlinarith only [hx0]
          have hnum : 4 * x ^ 2 * s ≤ (8 / 25 : ℝ) * (x * (1 + 4 * x + x ^ 2)) := by
            nlinarith only [hx0, hx_small, hs_le2, hW]
          have hdiv := div_le_div_of_nonneg_right hnum (pow_nonneg hD_pos.le 2)
          have hrw : (8 / 25 : ℝ) * (x * (1 + 4 * x + x ^ 2)) / (1 + x + x ^ 2) ^ 2 =
              (8 / 25 : ℝ) * (x * ((1 + 4 * x + x ^ 2) / (1 + x + x ^ 2) ^ 2)) := by ring
          linarith only [hdiv, hrw]
        have h2 : -(4 * x ^ 2 * s / (1 + x + x ^ 2) ^ 2) ≤
            (4 * x ^ 2 * s / (1 + x + x ^ 2) ^ 2) * Real.sin y := by
          have : 0 ≤ 4 * x ^ 2 * s / (1 + x + x ^ 2) ^ 2 := by positivity
          nlinarith only [hsin_ge, this]
        linarith only [h1, h2]
      have hsub_ge : x * wFn x * y ≤ x * wFn x * (y - Real.sin y) := by
        have : 0 ≤ x * wFn x := by positivity
        nlinarith only [hsin_nn, this]
      have h2xw : 2 * (x * wFn x) ^ 2 * s * y ≤ (363 / 1000 : ℝ) * (x * wFn x * y) := by
        have : 0 ≤ x * wFn x * y := by positivity
        nlinarith only [hxw_s, this]
      have hM_nn : 0 ≤ (8 / 25 : ℝ) * x * y ^ 3 * M2Fn x y := by positivity
      have hxw_nn : 0 ≤ x * wFn x := by positivity
      have hxw_le : x * wFn x ≤ x * wFn x * y := by nlinarith only [hxw_nn, hy_gt3]
      linarith only [hsub_ge, h2xw, hneg_sin, hM_nn, hxw_le, hxw_nn]

/-- Upper bound `-(1/2) log M_2(x, u) ≤ (1/2) x w(x) u^2 + (2/25) x u^4` on Region S(0.55). -/
lemma neg_half_log_M2_le {x u : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hxu : x * u ^ 2 ≤ (11 / 20 : ℝ) ^ 2) :
    -(1 / 2 : ℝ) * Real.log (M2Fn x u) ≤
      (1 / 2 : ℝ) * x * wFn x * u ^ 2 + (2 / 25 : ℝ) * x * u ^ 4 := by
  suffices h : ∀ t : ℝ, 0 ≤ t → x * t ^ 2 ≤ (11 / 20 : ℝ) ^ 2 →
      -(1 / 2 : ℝ) * Real.log (M2Fn x t) ≤
        (1 / 2 : ℝ) * x * wFn x * t ^ 2 + (2 / 25 : ℝ) * x * t ^ 4 by
    rcases le_or_gt 0 u with hu | hu
    · exact h u hu hxu
    · have := h (-u) (by linarith) (by rwa [neg_sq])
      have hm : M2Fn x (-u) = M2Fn x u := by unfold M2Fn; rw [Real.cos_neg]
      have h4 : (-u) ^ 4 = u ^ 4 := by ring
      rwa [hm, neg_sq, h4] at this
  intro t ht hxt
  by_cases hx_zero : x = 0
  · subst hx_zero; simp [M2Fn]
  have hx_pos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hx_zero)
  set F : ℝ → ℝ := fun y =>
    (1 / 2 : ℝ) * x * wFn x * y ^ 2 + (2 / 25 : ℝ) * x * y ^ 4 +
      (1 / 2 : ℝ) * Real.log (M2Fn x y)
  have hM2_pos : ∀ y ∈ Set.Icc 0 t, (63 / 100 : ℝ) ≤ M2Fn x y := by
    intro y hy
    apply M2Fn_ge_63_100 hx0 hx1
    have hy2 : y ^ 2 ≤ t ^ 2 := sq_le_sq' (by linarith [hy.1, hy.2]) hy.2
    nlinarith
  have hderiv : ∀ y ∈ Set.Icc 0 t,
      HasDerivAt F (x * wFn x * y + (8 / 25 : ℝ) * x * y ^ 3 -
        (x * wFn x - 4 * x ^ 2 * (1 - Real.cos y) / (1 + x + x ^ 2) ^ 2) * Real.sin y / M2Fn x y) y := by
    intro y hy
    have hM_ne : M2Fn x y ≠ 0 := by linarith [hM2_pos y hy]
    have h1ms : HasDerivAt (fun z => 1 - Real.cos z) (Real.sin y) y := by
      have h1 := (hasDerivAt_const y (1 : ℝ)).sub (Real.hasDerivAt_cos y)
      exact h1.congr_deriv (by ring)
    have hM_deriv : HasDerivAt (M2Fn x)
        ((-2 * x * wFn x + 8 * x ^ 2 * (1 - Real.cos y) / (1 + x + x ^ 2) ^ 2) * Real.sin y) y := by
      have ha := (hasDerivAt_const y 1).sub (h1ms.const_mul (2 * x * wFn x))
      have hb := ((h1ms.pow 2).const_mul (4 * x ^ 2)).div_const ((1 + x + x ^ 2) ^ 2)
      have hc := ha.add hb
      exact hc.congr_deriv (by norm_num; ring)
    have hlog := (hM_deriv.log hM_ne).const_mul (1 / 2 : ℝ)
    have hpoly := (((hasDerivAt_pow 2 y).const_mul ((1 / 2 : ℝ) * x * wFn x)).add
      ((hasDerivAt_pow 4 y).const_mul ((2 / 25 : ℝ) * x)))
    exact (hpoly.add hlog).congr_deriv (by norm_num; ring)
  have hmono : MonotoneOn F (Set.Icc 0 t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
    · intro y hy; exact (hderiv y hy).continuousAt.continuousWithinAt
    · intro y hy; exact (hderiv y (interior_subset hy)).differentiableAt.differentiableWithinAt
    · intro y hy
      have hy' := interior_subset hy
      rw [(hderiv y hy').deriv]
      have hxy : x * y ^ 2 ≤ (11 / 20 : ℝ) ^ 2 := by
        have hy2 : y ^ 2 ≤ t ^ 2 := sq_le_sq' (by linarith [hy'.1, hy'.2]) hy'.2
        nlinarith
      exact neg_half_log_M2_deriv_nn hx0 hx1 hy'.1 hxy
  have hF0 : F 0 = 0 := by dsimp only [F]; unfold M2Fn; simp
  have hFt := hmono ⟨le_refl 0, ht⟩ ⟨ht, le_refl t⟩ ht
  rw [hF0] at hFt; dsimp only [F] at hFt; linarith

end BorweinH1


namespace BorweinH1

open Finset Polynomial

/-- Tight lower bound `-(1/2) log M_2(x, u) ≥ (1/2) x w(x) u^2 - (7/100) x u^4` on Region S(0.55). -/
lemma neg_half_log_M2_ge_tight {x u : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hxu : x * u ^ 2 ≤ (11 / 20 : ℝ) ^ 2) :
    (1 / 2 : ℝ) * x * wFn x * u ^ 2 - (7 / 100 : ℝ) * x * u ^ 4 ≤
      -(1 / 2 : ℝ) * Real.log (M2Fn x u) := by
  set s := 1 - Real.cos u
  set z := 1 - M2Fn x u
  have hs0 : 0 ≤ s := by linarith [Real.cos_le_one u]
  have hs_ub : s ≤ u ^ 2 / 2 := one_sub_cos_le_half_sq u
  have hs_lb : u ^ 2 / 2 - u ^ 4 / 24 ≤ s := one_sub_cos_ge_quad u
  have hD_pos : 0 < 1 + x + x ^ 2 := one_add_x_add_sq_pos hx0
  have hW_pos : 0 < 1 + 4 * x + x ^ 2 := by positivity
  have hM_ge : (63 / 100 : ℝ) ≤ M2Fn x u := M2Fn_ge_63_100 hx0 hx1 hxu
  have hz1 : z < 1 := by dsimp only [z]; linarith
  have hz0 : 0 ≤ z := by
    dsimp only [z]; unfold M2Fn wFn
    have hs2 : s ≤ 2 := by linarith [Real.neg_one_le_cos u]
    have hnum : 4 * x ^ 2 * s ^ 2 ≤ 2 * x * (1 + 4 * x + x ^ 2) * s := by
      have : 2 * x * s ≤ 1 + 4 * x + x ^ 2 := by nlinarith
      nlinarith [mul_nonneg hx0 hs0]
    have hdiv := div_le_div_of_nonneg_right hnum (pow_nonneg hD_pos.le 2)
    have hrw : 2 * x * ((1 + 4 * x + x ^ 2) / (1 + x + x ^ 2) ^ 2) * s =
        2 * x * (1 + 4 * x + x ^ 2) * s / (1 + x + x ^ 2) ^ 2 := by ring
    dsimp only [s] at hdiv hrw ⊢; linarith
  have hlog : z + z ^ 2 / 2 ≤ -Real.log (M2Fn x u) := by
    have := neg_log_one_sub_ge_quad hz0 hz1
    have h1z : 1 - z = M2Fn x u := by dsimp only [z]; ring
    rwa [h1z] at this
  set t := x * s
  have ht0 : 0 ≤ t := mul_nonneg hx0 hs0
  have ht_ub : t ≤ 121 / 800 := by
    have := mul_le_mul_of_nonneg_left hs_ub hx0; linarith
  have hz_exp : (1 / 2 : ℝ) * (z + z ^ 2 / 2) =
      x * wFn x * s + x * s ^ 2 * (x * ((1 + 4 * x + x ^ 2) ^ 2 - 2 * (1 + x + x ^ 2) ^ 2 -
        4 * t * (1 + 4 * x + x ^ 2) + 4 * t ^ 2) / (1 + x + x ^ 2) ^ 4) := by
    dsimp only [z, t]; unfold M2Fn wFn; dsimp only [s]; field_simp [hD_pos.ne']; ring
  have hquad_t : -4 * (121 / 800 : ℝ) * (1 + 4 * x + x ^ 2) + 4 * (121 / 800 : ℝ) ^ 2 ≤
      -4 * t * (1 + 4 * x + x ^ 2) + 4 * t ^ 2 := by
    have : 0 ≤ (121 / 800 - t) * (4 * (1 + 4 * x + x ^ 2) - 4 * (t + 121 / 800)) :=
      mul_nonneg (by linarith) (by nlinarith)
    linarith
  have hpoly_nn := poly_P2_nonneg hx0 hx1
  have hcoef_ge : (1 / 24 : ℝ) * wFn x - (7 / 100 : ℝ) ≤
      x * ((1 + 4 * x + x ^ 2) ^ 2 - 2 * (1 + x + x ^ 2) ^ 2 -
        4 * t * (1 + 4 * x + x ^ 2) + 4 * t ^ 2) / (4 * (1 + x + x ^ 2) ^ 4) := by
    have hD4 : 0 < 4 * (1 + x + x ^ 2) ^ 4 := by positivity
    have hnum : (1 / 6 : ℝ) * (1 + 4 * x + x ^ 2) * (1 + x + x ^ 2) ^ 2 - (28 / 100 : ℝ) * (1 + x + x ^ 2) ^ 4 ≤
        x * ((1 + 4 * x + x ^ 2) ^ 2 - 2 * (1 + x + x ^ 2) ^ 2 -
          4 * t * (1 + 4 * x + x ^ 2) + 4 * t ^ 2) := by
      have hm := mul_le_mul_of_nonneg_left hquad_t hx0
      linarith
    have hdiv := div_le_div_of_nonneg_right hnum hD4.le
    have hrw : ((1 / 6 : ℝ) * (1 + 4 * x + x ^ 2) * (1 + x + x ^ 2) ^ 2 -
        (28 / 100 : ℝ) * (1 + x + x ^ 2) ^ 4) / (4 * (1 + x + x ^ 2) ^ 4) =
        (1 / 24 : ℝ) * wFn x - 7 / 100 := by
      unfold wFn; field_simp [hD_pos.ne']; ring
    linarith
  have hs2_le : s ^ 2 ≤ u ^ 4 / 4 := by
    have := pow_le_pow_left₀ hs0 hs_ub 2; linarith
  set C := x * ((1 + 4 * x + x ^ 2) ^ 2 - 2 * (1 + x + x ^ 2) ^ 2 -
      4 * t * (1 + 4 * x + x ^ 2) + 4 * t ^ 2) / (1 + x + x ^ 2) ^ 4
  have hterm_C : x * ((1 / 24 : ℝ) * wFn x - 7 / 100) * u ^ 4 ≤ x * s ^ 2 * C := by
    by_cases hC : 0 ≤ C
    · have h1 : 0 ≤ x * s ^ 2 * C := by positivity
      have h2 : (1 / 24 : ℝ) * wFn x - 7 / 100 ≤ 0 := by linarith [wFn_le x]
      have h3 : x * ((1 / 24 : ℝ) * wFn x - 7 / 100) * u ^ 4 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hx0 h2) (by positivity)
      linarith
    · push Not at hC
      have h1 : (u ^ 4 / 4) * C ≤ s ^ 2 * C := by nlinarith
      have h2 : x * ((u ^ 4 / 4) * C) ≤ x * (s ^ 2 * C) := mul_le_mul_of_nonneg_left h1 hx0
      have hC4 : (1 / 24 : ℝ) * wFn x - 7 / 100 ≤ C / 4 := by
        have hC_eq : C / 4 = x * ((1 + 4 * x + x ^ 2) ^ 2 - 2 * (1 + x + x ^ 2) ^ 2 -
            4 * t * (1 + 4 * x + x ^ 2) + 4 * t ^ 2) / (4 * (1 + x + x ^ 2) ^ 4) := by
          dsimp only [C]; rw [div_div, mul_comm _ 4]
        rw [hC_eq]; exact hcoef_ge
      have h3 : x * ((1 / 24 : ℝ) * wFn x - 7 / 100) * u ^ 4 ≤ x * (C / 4) * u ^ 4 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC4 hx0) (by positivity)
      linarith
  have hxw_s : x * wFn x * (u ^ 2 / 2 - u ^ 4 / 24) ≤ x * wFn x * s :=
    mul_le_mul_of_nonneg_left hs_lb (by unfold wFn; positivity)
  linarith

/-- Lower bound `-(1/2) log M_2(x, u) ≥ (43/50) * x * w(x) * (1 - cos u)` on Region S(0.55). -/
lemma neg_half_log_M2_ge_43_50_s {x u : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hxu : x * u ^ 2 ≤ (11 / 20 : ℝ) ^ 2) :
    (43 / 50 : ℝ) * x * wFn x * (1 - Real.cos u) ≤ -(1 / 2 : ℝ) * Real.log (M2Fn x u) := by
  set s := 1 - Real.cos u
  set z := 1 - M2Fn x u
  have hs0 : 0 ≤ s := by linarith [Real.cos_le_one u]
  have hs2 : s ≤ 2 := by linarith [Real.neg_one_le_cos u]
  have hD_pos : 0 < 1 + x + x ^ 2 := one_add_x_add_sq_pos hx0
  have hW_pos : 0 < 1 + 4 * x + x ^ 2 := by positivity
  have hM_ge : (63 / 100 : ℝ) ≤ M2Fn x u := M2Fn_ge_63_100 hx0 hx1 hxu
  have hz1 : z < 1 := by dsimp only [z]; linarith
  have hz0 : 0 ≤ z := by
    dsimp only [z]; unfold M2Fn wFn
    have hnum : 4 * x ^ 2 * s ^ 2 ≤ 2 * x * (1 + 4 * x + x ^ 2) * s := by
      have : 2 * x * s ≤ 1 + 4 * x + x ^ 2 := by nlinarith
      nlinarith [mul_nonneg hx0 hs0]
    have hdiv := div_le_div_of_nonneg_right hnum (pow_nonneg hD_pos.le 2)
    have hrw : 2 * x * ((1 + 4 * x + x ^ 2) / (1 + x + x ^ 2) ^ 2) * s =
        2 * x * (1 + 4 * x + x ^ 2) * s / (1 + x + x ^ 2) ^ 2 := by ring
    dsimp only [s] at hdiv hrw ⊢; linarith
  have hlog : z + z ^ 2 / 2 ≤ -Real.log (M2Fn x u) := by
    have := neg_log_one_sub_ge_quad hz0 hz1
    have h1z : 1 - z = M2Fn x u := by dsimp only [z]; ring
    rwa [h1z] at this
  set t := x * s
  have ht0 : 0 ≤ t := mul_nonneg hx0 hs0
  have ht_ub1 : t ≤ 2 * x := by nlinarith
  have ht_ub2 : t ≤ 121 / 800 := by
    have := mul_le_mul_of_nonneg_left (one_sub_cos_le_half_sq u) hx0; linarith
  have hfac : (1 / 2 : ℝ) * (z + z ^ 2 / 2) =
      x * wFn x * s * (1 - 2 * t / (1 + 4 * x + x ^ 2) +
        wFn x * t * (1 - 2 * t / (1 + 4 * x + x ^ 2)) ^ 2) := by
    dsimp only [z, t]; unfold M2Fn wFn; dsimp only [s]
    field_simp [hD_pos.ne', hW_pos.ne']; ring
  suffices hbr : (43 / 50 : ℝ) ≤ 1 - 2 * t / (1 + 4 * x + x ^ 2) +
      wFn x * t * (1 - 2 * t / (1 + 4 * x + x ^ 2)) ^ 2 by
    have h1 := mul_le_mul_of_nonneg_left hbr (by unfold wFn; positivity : 0 ≤ x * wFn x * s)
    linarith
  have hlin : ∀ t_hi : ℝ, 0 ≤ t_hi → t ≤ t_hi → 2 * t_hi ≤ 1 + 4 * x + x ^ 2 →
      (43 / 50 : ℝ) ≤ 1 - 2 * t_hi / (1 + 4 * x + x ^ 2) +
        wFn x * t_hi * (1 - 2 * t_hi / (1 + 4 * x + x ^ 2)) ^ 2 →
      (43 / 50 : ℝ) ≤ 1 - 2 * t / (1 + 4 * x + x ^ 2) +
        wFn x * t * (1 - 2 * t / (1 + 4 * x + x ^ 2)) ^ 2 := by
    intro t_hi hthi0 htle h2le hend
    have hsq : (1 - 2 * t_hi / (1 + 4 * x + x ^ 2)) ^ 2 ≤ (1 - 2 * t / (1 + 4 * x + x ^ 2)) ^ 2 := by
      have h0 : 0 ≤ 1 - 2 * t_hi / (1 + 4 * x + x ^ 2) := by
        rw [sub_nonneg, div_le_one hW_pos]; exact h2le
      have h1 : 1 - 2 * t_hi / (1 + 4 * x + x ^ 2) ≤ 1 - 2 * t / (1 + 4 * x + x ^ 2) := by
        have := div_le_div_of_nonneg_right (by linarith : 2 * t ≤ 2 * t_hi) hW_pos.le
        linarith
      exact pow_le_pow_left₀ h0 h1 2
    have hge : 1 - 2 * t / (1 + 4 * x + x ^ 2) + wFn x * t * (1 - 2 * t_hi / (1 + 4 * x + x ^ 2)) ^ 2 ≤
        1 - 2 * t / (1 + 4 * x + x ^ 2) + wFn x * t * (1 - 2 * t / (1 + 4 * x + x ^ 2)) ^ 2 := by
      have : 0 ≤ wFn x * t := by unfold wFn; positivity
      nlinarith
    by_cases hthi_zero : t_hi = 0
    · have ht_zero : t = 0 := by linarith
      rw [ht_zero]; norm_num
    · have hthi_pos : 0 < t_hi := lt_of_le_of_ne hthi0 (Ne.symm hthi_zero)
      have hcomb : (1 - t / t_hi) * 1 + (t / t_hi) *
            (1 - 2 * t_hi / (1 + 4 * x + x ^ 2) + wFn x * t_hi * (1 - 2 * t_hi / (1 + 4 * x + x ^ 2)) ^ 2) =
          1 - 2 * t / (1 + 4 * x + x ^ 2) + wFn x * t * (1 - 2 * t_hi / (1 + 4 * x + x ^ 2)) ^ 2 := by
        field_simp [hthi_pos.ne', hW_pos.ne']; ring
      have hfrac_le : t / t_hi ≤ 1 := (div_le_one hthi_pos).mpr htle
      have hfrac_nn : 0 ≤ t / t_hi := div_nonneg ht0 hthi_pos.le
      have h1 := mul_le_mul_of_nonneg_left (by norm_num : (43 / 50 : ℝ) ≤ 1) (by linarith : 0 ≤ 1 - t / t_hi)
      have h2 := mul_le_mul_of_nonneg_left hend hfrac_nn
      linarith
  by_cases hx_cut : x ≤ 121 / 1600
  · apply hlin (2 * x) (by linarith) ht_ub1 (by nlinarith)
    have hden : 0 < (1 + 4 * x + x ^ 2) * (1 + x + x ^ 2) ^ 2 := by positivity
    suffices hR1 : 0 ≤ (7 / 50 : ℝ) * (1 + 4 * x + x ^ 2) * (1 + x + x ^ 2) ^ 2 -
        4 * x * (1 + x + x ^ 2) ^ 2 + 2 * x * (1 + x ^ 2) ^ 2 by
      have hdiv := div_nonneg hR1 hden.le
      have heq : ((7 / 50 : ℝ) * (1 + 4 * x + x ^ 2) * (1 + x + x ^ 2) ^ 2 -
          4 * x * (1 + x + x ^ 2) ^ 2 + 2 * x * (1 + x ^ 2) ^ 2) /
          ((1 + 4 * x + x ^ 2) * (1 + x + x ^ 2) ^ 2) =
          (1 - 2 * (2 * x) / (1 + 4 * x + x ^ 2) +
            wFn x * (2 * x) * (1 - 2 * (2 * x) / (1 + 4 * x + x ^ 2)) ^ 2) - 43 / 50 := by
        unfold wFn; field_simp [hD_pos.ne', hW_pos.ne']; ring
      linarith
    set v := (1600 / 121 : ℝ) * x
    have hv0 : 0 ≤ v := by dsimp only [v]; linarith
    have hv1 : 0 ≤ 1 - v := by dsimp only [v]; linarith
    have hident : (7 / 50 : ℝ) * (1 + 4 * x + x ^ 2) * (1 + x + x ^ 2) ^ 2 -
        4 * x * (1 + x + x ^ 2) ^ 2 + 2 * x * (1 + x ^ 2) ^ 2 =
        (7 / 50 : ℝ) * (1 - v) ^ 6 + (30091 / 40000 : ℝ) * v * (1 - v) ^ 5 +
        (52007361 / 32000000 : ℝ) * v ^ 2 * (1 - v) ^ 4 + (11364344751 / 6400000000 : ℝ) * v ^ 3 * (1 - v) ^ 3 +
        (81772519126801 / 81920000000000 : ℝ) * v ^ 4 * (1 - v) ^ 2 +
        (65248964471332971 / 262144000000000000 : ℝ) * v ^ 5 * (1 - v) +
        (11265239743493904247 / 838860800000000000000 : ℝ) * v ^ 6 := by dsimp only [v]; ring
    rw [hident]; positivity
  · apply hlin (121 / 800) (by norm_num) ht_ub2 (by nlinarith)
    have hden : 0 < (1 + 4 * x + x ^ 2) * (1 + x + x ^ 2) ^ 2 := by positivity
    suffices hR2 : 0 ≤ (7 / 50 : ℝ) * (1 + 4 * x + x ^ 2) * (1 + x + x ^ 2) ^ 2 -
        (121 / 400 : ℝ) * (1 + x + x ^ 2) ^ 2 +
        (121 / 800 : ℝ) * (1 + 4 * x + x ^ 2 - 121 / 400) ^ 2 by
      have hdiv := div_nonneg hR2 hden.le
      have heq : ((7 / 50 : ℝ) * (1 + 4 * x + x ^ 2) * (1 + x + x ^ 2) ^ 2 -
          (121 / 400 : ℝ) * (1 + x + x ^ 2) ^ 2 +
          (121 / 800 : ℝ) * (1 + 4 * x + x ^ 2 - 121 / 400) ^ 2) /
          ((1 + 4 * x + x ^ 2) * (1 + x + x ^ 2) ^ 2) =
          (1 - 2 * (121 / 800 : ℝ) / (1 + 4 * x + x ^ 2) +
            wFn x * (121 / 800 : ℝ) * (1 - 2 * (121 / 800 : ℝ) / (1 + 4 * x + x ^ 2)) ^ 2) - 43 / 50 := by
        unfold wFn; field_simp [hD_pos.ne', hW_pos.ne']; ring
      linarith
    set y := x - 121 / 1600
    have hy0 : 0 ≤ y := by dsimp only [y]; linarith
    have hident : (7 / 50 : ℝ) * (1 + 4 * x + x ^ 2) * (1 + x + x ^ 2) ^ 2 -
        (121 / 400 : ℝ) * (1 + x + x ^ 2) ^ 2 +
        (121 / 800 : ℝ) * (1 + 4 * x + x ^ 2 - 121 / 400) ^ 2 =
        (11265239743493904247 / 838860800000000000000 : ℝ) +
        (431318773906884621 / 262144000000000000 : ℝ) * y +
        (269032732390901 / 65536000000000 : ℝ) * y ^ 2 +
        (34372594527 / 10240000000 : ℝ) * y ^ 3 +
        (47574661 / 25600000 : ℝ) * y ^ 4 +
        (36141 / 40000 : ℝ) * y ^ 5 + (7 / 50 : ℝ) * y ^ 6 := by dsimp only [y]; ring
    rw [hident]; positivity

/-- Exact phase derivative bound `|psiFn x u| ≤ (23/100) * x * |u|^3` on Region S(0.55). -/
lemma abs_psiFn_le {x u : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hxu : x * u ^ 2 ≤ (11 / 20 : ℝ) ^ 2) :
    |psiFn x u| ≤ (23 / 100 : ℝ) * x * |u| ^ 3 := by
  have hodd : ∀ y : ℝ, psiFn x (-y) = -psiFn x y := by
    intro y
    unfold psiFn
    rw [mul_neg, Real.sin_neg, Real.sin_neg, Real.cos_neg, Real.cos_neg]
    have hnum : (x * -Real.sin y + x ^ 2 * -Real.sin (2 * y)) /
        (1 + x * Real.cos y + x ^ 2 * Real.cos (2 * y)) =
        -((x * Real.sin y + x ^ 2 * Real.sin (2 * y)) /
        (1 + x * Real.cos y + x ^ 2 * Real.cos (2 * y))) := by ring
    rw [hnum, Real.arctan_neg]; ring
  suffices hpos : ∀ t : ℝ, 0 ≤ t → x * t ^ 2 ≤ (11 / 20 : ℝ) ^ 2 →
      -(23 / 100 : ℝ) * x * t ^ 3 ≤ psiFn x t ∧ psiFn x t ≤ 0 by
    rcases le_or_gt 0 u with hu | hu
    · have hp := hpos u hu hxu
      rw [abs_of_nonneg hu, abs_of_nonpos hp.2]; linarith [hp.1]
    · have hp := hpos (-u) (by linarith) (by rwa [neg_sq])
      have heq : psiFn x u = -psiFn x (-u) := by
        have := hodd (-u); simp only [neg_neg] at this; linarith
      rw [heq, abs_neg, abs_of_neg hu, abs_of_nonpos hp.2]; linarith [hp.1]
  intro t ht hxt
  have hD_pos : 0 < 1 + x + x ^ 2 := one_add_x_add_sq_pos hx0
  have hW_pos : 0 < 1 + 4 * x + x ^ 2 := by positivity
  -- Exact derivative of `psiFn x` on `[0, t]`
  have hpsi_deriv : ∀ y ∈ Set.Icc 0 t,
      HasDerivAt (psiFn x)
        (-x * (1 - x ^ 2) * (1 - Real.cos y) * (1 + 7 * x + x ^ 2 - 4 * x * (1 - Real.cos y)) /
          ((1 + x + x ^ 2) * ((1 + x + x ^ 2) ^ 2 * M2Fn x y))) y := by
    intro y hy
    have hxy : x * y ^ 2 ≤ (11 / 20 : ℝ) ^ 2 := by
      have hy2 : y ^ 2 ≤ t ^ 2 := sq_le_sq' (by linarith [hy.1, hy.2]) hy.2
      nlinarith
    set R := 1 + x * Real.cos y + x ^ 2 * Real.cos (2 * y)
    set I := x * Real.sin y + x ^ 2 * Real.sin (2 * y)
    have hR_pos : 0 < R := re_one_add_add_sq_pos hx0 hx1 hxy
    have hM_pos : 0 < M2Fn x y := by linarith [M2Fn_ge_63_100 hx0 hx1 hxy]
    have hR2I2 : R ^ 2 + I ^ 2 = (1 + x + x ^ 2) ^ 2 * M2Fn x y := by
      have hsq := norm_sq_one_add_add_sq x y hx0
      have hre : ((1 : ℂ) + (x : ℂ) * Complex.exp ((y : ℂ) * Complex.I) +
          (x : ℂ) ^ 2 * Complex.exp (2 * (y : ℂ) * Complex.I)).re = R := by
        have h2 : (2 : ℂ) * (y : ℂ) * Complex.I = ((2 * y : ℝ) : ℂ) * Complex.I := by push_cast; ring
        have he2r : (Complex.exp (2 * (y : ℂ) * Complex.I)).re = Real.cos (2 * y) := by
          rw [h2, Complex.exp_ofReal_mul_I_re]
        have he2i : (Complex.exp (2 * (y : ℂ) * Complex.I)).im = Real.sin (2 * y) := by
          rw [h2, Complex.exp_ofReal_mul_I_im]
        dsimp only [R]
        simp [Complex.add_re, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
          he2r, he2i, sq]
      have him : ((1 : ℂ) + (x : ℂ) * Complex.exp ((y : ℂ) * Complex.I) +
          (x : ℂ) ^ 2 * Complex.exp (2 * (y : ℂ) * Complex.I)).im = I := by
        have h2 : (2 : ℂ) * (y : ℂ) * Complex.I = ((2 * y : ℝ) : ℂ) * Complex.I := by push_cast; ring
        have he2r : (Complex.exp (2 * (y : ℂ) * Complex.I)).re = Real.cos (2 * y) := by
          rw [h2, Complex.exp_ofReal_mul_I_re]
        have he2i : (Complex.exp (2 * (y : ℂ) * Complex.I)).im = Real.sin (2 * y) := by
          rw [h2, Complex.exp_ofReal_mul_I_im]
        dsimp only [I]
        simp [Complex.add_im, Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
          he2r, he2i, sq]
      rw [Complex.sq_norm, Complex.normSq_apply, hre, him] at hsq
      linarith
    have hdI : HasDerivAt (fun z => x * Real.sin z + x ^ 2 * Real.sin (2 * z))
        (x * Real.cos y + 2 * x ^ 2 * Real.cos (2 * y)) y := by
      have h1 := (Real.hasDerivAt_sin y).const_mul x
      have h2 := ((Real.hasDerivAt_sin (2 * y)).comp y ((hasDerivAt_id y).const_mul 2)).const_mul (x ^ 2)
      have h3 := h1.add h2
      have heq : x * Real.cos y + x ^ 2 * (Real.cos (2 * y) * (2 * 1)) =
          x * Real.cos y + 2 * x ^ 2 * Real.cos (2 * y) := by ring
      rwa [heq] at h3
    have hdR : HasDerivAt (fun z => 1 + x * Real.cos z + x ^ 2 * Real.cos (2 * z))
        (-x * Real.sin y - 2 * x ^ 2 * Real.sin (2 * y)) y := by
      have h1 := (hasDerivAt_const y 1).add ((Real.hasDerivAt_cos y).const_mul x)
      have h2 := ((Real.hasDerivAt_cos (2 * y)).comp y ((hasDerivAt_id y).const_mul 2)).const_mul (x ^ 2)
      have h3 := h1.add h2
      have heq : 0 + x * -Real.sin y + x ^ 2 * (-Real.sin (2 * y) * (2 * 1)) =
          -x * Real.sin y - 2 * x ^ 2 * Real.sin (2 * y) := by ring
      rwa [heq] at h3
    have hdQ := hdI.div hdR hR_pos.ne'
    have hdAtan := (Real.hasDerivAt_arctan (I / R)).comp y hdQ
    have hdLin : HasDerivAt (fun z => hFn x * z) (hFn x) y := by
      simpa using (hasDerivAt_id y).const_mul (hFn x)
    have htot := hdAtan.sub hdLin
    refine htot.congr_deriv ?_
    have hR2I2_ne : R ^ 2 + I ^ 2 ≠ 0 := by rw [hR2I2]; positivity
    have h1 : (1 + (I / R) ^ 2)⁻¹ * (((x * Real.cos y + 2 * x ^ 2 * Real.cos (2 * y)) * R -
        I * (-x * Real.sin y - 2 * x ^ 2 * Real.sin (2 * y))) / R ^ 2) =
        ((x * Real.cos y + 2 * x ^ 2 * Real.cos (2 * y)) * R +
          I * (x * Real.sin y + 2 * x ^ 2 * Real.sin (2 * y))) / (R ^ 2 + I ^ 2) := by
      field_simp [hR_pos.ne', hR2I2_ne]; ring
    have h1' : 1 / (1 + (I / R) ^ 2) * (((x * Real.cos y + 2 * x ^ 2 * Real.cos (2 * y)) * R -
        I * (-x * Real.sin y - 2 * x ^ 2 * Real.sin (2 * y))) / R ^ 2) =
        ((x * Real.cos y + 2 * x ^ 2 * Real.cos (2 * y)) * R +
          I * (x * Real.sin y + 2 * x ^ 2 * Real.sin (2 * y))) / (R ^ 2 + I ^ 2) := by
      rw [one_div]; exact h1
    have hP2_eq : (1 + x + x ^ 2) ^ 2 * M2Fn x y =
        (1 + x + x ^ 2) ^ 2 - 2 * (1 + 4 * x + x ^ 2) * (x * (1 - Real.cos y)) +
          4 * (x * (1 - Real.cos y)) ^ 2 := by
      unfold M2Fn wFn; field_simp [hD_pos.ne']
    have hMne : (1 + x + x ^ 2) ^ 2 - 2 * (1 + 4 * x + x ^ 2) * (x * (1 - Real.cos y)) +
        4 * (x * (1 - Real.cos y)) ^ 2 ≠ 0 := by
      rw [← hP2_eq]; positivity
    try rw [h1]
    try rw [h1']
    rw [hR2I2, hP2_eq]
    unfold hFn
    rw [div_sub_div _ _ hMne hD_pos.ne']
    congr 1
    · dsimp only [R, I]
      rw [Real.cos_two_mul y, Real.sin_two_mul y]
      have hcs : Real.sin y ^ 2 = 1 - Real.cos y ^ 2 := by linarith [Real.sin_sq_add_cos_sq y]
      linear_combination (x ^ 2 * (1 + x + x ^ 2) * (1 + 6 * x * Real.cos y + 8 * x ^ 2 * Real.cos y ^ 2)) * hcs
    · ring
  have hpsi_bounds : ∀ y ∈ Set.Icc 0 t,
      -(69 / 100 : ℝ) * x * y ^ 2 ≤
        -x * (1 - x ^ 2) * (1 - Real.cos y) * (1 + 7 * x + x ^ 2 - 4 * x * (1 - Real.cos y)) /
          ((1 + x + x ^ 2) * ((1 + x + x ^ 2) ^ 2 * M2Fn x y)) ∧
      -x * (1 - x ^ 2) * (1 - Real.cos y) * (1 + 7 * x + x ^ 2 - 4 * x * (1 - Real.cos y)) /
          ((1 + x + x ^ 2) * ((1 + x + x ^ 2) ^ 2 * M2Fn x y)) ≤ 0 := by
    intro y hy
    have hxy : x * y ^ 2 ≤ (11 / 20 : ℝ) ^ 2 := by
      have hy2 : y ^ 2 ≤ t ^ 2 := sq_le_sq' (by linarith [hy.1, hy.2]) hy.2
      nlinarith
    set s := 1 - Real.cos y
    have hs0 : 0 ≤ s := by linarith [Real.cos_le_one y]
    have hs2 : s ≤ 2 := by linarith [Real.neg_one_le_cos y]
    have hfac_nn : 0 ≤ 1 + 7 * x + x ^ 2 - 4 * x * s := by nlinarith
    have hM_pos : 0 < M2Fn x y := by linarith [M2Fn_ge_63_100 hx0 hx1 hxy]
    have hden_pos : 0 < (1 + x + x ^ 2) * ((1 + x + x ^ 2) ^ 2 * M2Fn x y) := by positivity
    constructor
    · have h2s : 2 * s ≤ y ^ 2 := by linarith [one_sub_cos_le_half_sq y]
      have hstep1 : -(69 / 100 : ℝ) * x * y ^ 2 ≤ -(138 / 100 : ℝ) * x * s := by nlinarith
      refine le_trans hstep1 ?_
      rw [le_div_iff₀ hden_pos]
      set txs := x * s
      have htxs0 : 0 ≤ txs := mul_nonneg hx0 hs0
      have htxs_ub : txs ≤ 121 / 800 := by
        have : x * s ≤ x * (y ^ 2 / 2) := mul_le_mul_of_nonneg_left (one_sub_cos_le_half_sq y) hx0
        linarith
      have hP2_eq : (1 + x + x ^ 2) ^ 2 * M2Fn x y =
          (1 + x + x ^ 2) ^ 2 - 2 * (1 + 4 * x + x ^ 2) * txs + 4 * txs ^ 2 := by
        unfold M2Fn wFn; dsimp only [txs]; field_simp [hD_pos.ne']; ring
      have hQ_nn : 0 ≤ (138 / 100 : ℝ) * (1 + x + x ^ 2) *
            ((1 + x + x ^ 2) ^ 2 - 2 * (1 + 4 * x + x ^ 2) * txs + 4 * txs ^ 2) -
          (1 - x ^ 2) * (1 + 7 * x + x ^ 2 - 4 * txs) := by
        have hsq_t : (4 / 5 : ℝ) * txs - 1 / 25 ≤ 4 * txs ^ 2 := by nlinarith [sq_nonneg (txs - 1 / 10)]
        have hlin_ge : (138 / 100 : ℝ) * (1 + x + x ^ 2) *
              ((1 + x + x ^ 2) ^ 2 - 2 * (1 + 4 * x + x ^ 2) * txs + (4 / 5) * txs - 1 / 25) -
            (1 - x ^ 2) * (1 + 7 * x + x ^ 2 - 4 * txs) ≤
            (138 / 100 : ℝ) * (1 + x + x ^ 2) *
              ((1 + x + x ^ 2) ^ 2 - 2 * (1 + 4 * x + x ^ 2) * txs + 4 * txs ^ 2) -
            (1 - x ^ 2) * (1 + 7 * x + x ^ 2 - 4 * txs) := by
          have := mul_le_mul_of_nonneg_left hsq_t (by positivity : 0 ≤ (138 / 100 : ℝ) * (1 + x + x ^ 2))
          linarith
        have h0 := poly_P3a_nonneg hx0 hx1
        have h1 := poly_P3b_nonneg hx0 hx1
        have hcomb : (1 - txs / (121 / 800)) *
              ((138 / 100 : ℝ) * (1 + x + x ^ 2) * ((1 + x + x ^ 2) ^ 2 - 1 / 25) -
                (1 - x ^ 2) * (1 + 7 * x + x ^ 2)) +
            (txs / (121 / 800)) *
              ((138 / 100 : ℝ) * (1 + x + x ^ 2) *
                ((1 + x + x ^ 2) ^ 2 - 2 * (1 + 4 * x + x ^ 2) * (121 / 800) + (4 / 5) * (121 / 800) - 1 / 25) -
              (1 - x ^ 2) * (1 + 7 * x + x ^ 2 - 4 * (121 / 800))) =
            (138 / 100 : ℝ) * (1 + x + x ^ 2) *
              ((1 + x + x ^ 2) ^ 2 - 2 * (1 + 4 * x + x ^ 2) * txs + (4 / 5) * txs - 1 / 25) -
            (1 - x ^ 2) * (1 + 7 * x + x ^ 2 - 4 * txs) := by ring
        have hnn_comb : 0 ≤ (1 - txs / (121 / 800)) *
              ((138 / 100 : ℝ) * (1 + x + x ^ 2) * ((1 + x + x ^ 2) ^ 2 - 1 / 25) -
                (1 - x ^ 2) * (1 + 7 * x + x ^ 2)) +
            (txs / (121 / 800)) *
              ((138 / 100 : ℝ) * (1 + x + x ^ 2) *
                ((1 + x + x ^ 2) ^ 2 - 2 * (1 + 4 * x + x ^ 2) * (121 / 800) + (4 / 5) * (121 / 800) - 1 / 25) -
              (1 - x ^ 2) * (1 + 7 * x + x ^ 2 - 4 * (121 / 800))) :=
          add_nonneg (mul_nonneg (by linarith) h0) (mul_nonneg (by positivity) h1)
        linarith
      have hmul := mul_nonneg htxs0 hQ_nn
      have hident : -(138 / 100 : ℝ) * x * s * ((1 + x + x ^ 2) * ((1 + x + x ^ 2) ^ 2 * M2Fn x y)) =
          -txs * ((138 / 100 : ℝ) * (1 + x + x ^ 2) *
            ((1 + x + x ^ 2) ^ 2 - 2 * (1 + 4 * x + x ^ 2) * txs + 4 * txs ^ 2)) := by
        rw [hP2_eq]; dsimp only [txs]; ring
      have hident2 : -x * (1 - x ^ 2) * s * (1 + 7 * x + x ^ 2 - 4 * x * s) =
          -txs * ((1 - x ^ 2) * (1 + 7 * x + x ^ 2 - 4 * txs)) := by
        dsimp only [txs]; ring
      rw [hident, hident2]
      linarith
    · apply div_nonpos_of_nonpos_of_nonneg _ hden_pos.le
      have : 0 ≤ x * (1 - x ^ 2) * s * (1 + 7 * x + x ^ 2 - 4 * x * s) := by
        have : 0 ≤ 1 - x ^ 2 := by nlinarith
        positivity
      linarith
  have hpsi0 : psiFn x 0 = 0 := by unfold psiFn; simp
  constructor
  · have hmono : MonotoneOn (fun y => psiFn x y + (23 / 100 : ℝ) * x * y ^ 3) (Set.Icc 0 t) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
      · intro y hy
        exact ((hpsi_deriv y hy).add ((hasDerivAt_pow 3 y).const_mul ((23 / 100 : ℝ) * x))).continuousAt.continuousWithinAt
      · intro y hy
        exact ((hpsi_deriv y (interior_subset hy)).add
          ((hasDerivAt_pow 3 y).const_mul ((23 / 100 : ℝ) * x))).differentiableAt.differentiableWithinAt
      · intro y hy
        have hd : HasDerivAt (fun z => psiFn x z + (23 / 100 : ℝ) * x * z ^ 3)
            (-x * (1 - x ^ 2) * (1 - Real.cos y) * (1 + 7 * x + x ^ 2 - 4 * x * (1 - Real.cos y)) /
              ((1 + x + x ^ 2) * ((1 + x + x ^ 2) ^ 2 * M2Fn x y)) +
              (69 / 100 : ℝ) * x * y ^ 2) y :=
          ((hpsi_deriv y (interior_subset hy)).add
            ((hasDerivAt_pow 3 y).const_mul ((23 / 100 : ℝ) * x))).congr_deriv (by norm_num; ring)
        rw [hd.deriv]
        linarith [(hpsi_bounds y (interior_subset hy)).1]
    have h := hmono ⟨le_refl 0, ht⟩ ⟨ht, le_refl t⟩ ht
    simp only [hpsi0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      add_zero] at h
    linarith
  · have hanti : AntitoneOn (psiFn x) (Set.Icc 0 t) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
      · intro y hy; exact (hpsi_deriv y hy).continuousAt.continuousWithinAt
      · intro y hy; exact (hpsi_deriv y (interior_subset hy)).differentiableAt.differentiableWithinAt
      · intro y hy
        rw [(hpsi_deriv y (interior_subset hy)).deriv]
        exact (hpsi_bounds y (interior_subset hy)).2
    have h := hanti ⟨le_refl 0, ht⟩ ⟨ht, le_refl t⟩ ht
    rwa [hpsi0] at h

/-- Region S(0.55) bound `|1 / (1 + z + z^2)| ≤ 6 / 5`. -/
lemma norm_inv_P_le {x u : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hxu : x * u ^ 2 ≤ (11 / 20 : ℝ) ^ 2) :
    ‖((1 : ℂ) + (x : ℂ) * Complex.exp ((u : ℂ) * Complex.I) +
      (x : ℂ) ^ 2 * Complex.exp (2 * (u : ℂ) * Complex.I))⁻¹‖ ≤ 6 / 5 := by
  rw [norm_inv]
  have hsq := norm_sq_one_add_add_sq x u hx0
  have hM := M2Fn_ge_63_100 hx0 hx1 hxu
  have hD : 1 ≤ 1 + x + x ^ 2 := by nlinarith
  have hnorm_sq : (25 / 36 : ℝ) ≤ ‖(1 : ℂ) + (x : ℂ) * Complex.exp ((u : ℂ) * Complex.I) +
      (x : ℂ) ^ 2 * Complex.exp (2 * (u : ℂ) * Complex.I)‖ ^ 2 := by
    -- Actually `(1 + x + x^2)^2 * M2 ≥ (1 + x + x^2)^2 - 2*(1+4x+x^2)*(121/800) ≥ 6975/10000 > 25/36`!
    rw [hsq]
    unfold M2Fn wFn
    have hD_pos : 0 < 1 + x + x ^ 2 := one_add_x_add_sq_pos hx0
    have hs : x * (1 - Real.cos u) ≤ 121 / 800 := by
      have := mul_le_mul_of_nonneg_left (one_sub_cos_le_half_sq u) hx0
      linarith
    have hrew : (1 + x + x ^ 2) ^ 2 *
        (1 - 2 * x * ((1 + 4 * x + x ^ 2) / (1 + x + x ^ 2) ^ 2) * (1 - Real.cos u) +
          4 * x ^ 2 * (1 - Real.cos u) ^ 2 / (1 + x + x ^ 2) ^ 2) =
        (1 + x + x ^ 2) ^ 2 - 2 * (1 + 4 * x + x ^ 2) * (x * (1 - Real.cos u)) +
          4 * (x * (1 - Real.cos u)) ^ 2 := by
      field_simp [hD_pos.ne']
    rw [hrew]
    have h4 : 0 ≤ 4 * (x * (1 - Real.cos u)) ^ 2 := by positivity
    have hW : 0 ≤ 1 + 4 * x + x ^ 2 := by positivity
    have hlin : (1 + x + x ^ 2) ^ 2 - 2 * (1 + 4 * x + x ^ 2) * (121 / 800) ≤
        (1 + x + x ^ 2) ^ 2 - 2 * (1 + 4 * x + x ^ 2) * (x * (1 - Real.cos u)) := by nlinarith
    have hpoly : (25 / 36 : ℝ) ≤ (1 + x + x ^ 2) ^ 2 - 2 * (1 + 4 * x + x ^ 2) * (121 / 800) := by
      nlinarith [sq_nonneg x]
    linarith
  have hnorm_ge : (5 / 6 : ℝ) ≤ ‖(1 : ℂ) + (x : ℂ) * Complex.exp ((u : ℂ) * Complex.I) +
      (x : ℂ) ^ 2 * Complex.exp (2 * (u : ℂ) * Complex.I)‖ := by
    have hnn := norm_nonneg ((1 : ℂ) + (x : ℂ) * Complex.exp ((u : ℂ) * Complex.I) +
      (x : ℂ) ^ 2 * Complex.exp (2 * (u : ℂ) * Complex.I))
    nlinarith
  rw [inv_le_comm₀ (by linarith) (by norm_num)]
  linarith

/-- Region S(0.55) bound `|(1 - z)^2 / (1 + z + z^2)| ≤ 118 / 100` (for `|u| ≤ π`). -/
lemma norm_one_sub_sq_div_P_le {x u : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hu_pi : |u| ≤ Real.pi) (hxu : x * u ^ 2 ≤ (11 / 20 : ℝ) ^ 2) :
    ‖((1 : ℂ) - (x : ℂ) * Complex.exp ((u : ℂ) * Complex.I)) ^ 2 /
      ((1 : ℂ) + (x : ℂ) * Complex.exp ((u : ℂ) * Complex.I) +
        (x : ℂ) ^ 2 * Complex.exp (2 * (u : ℂ) * Complex.I))‖ ≤ 118 / 100 := by
  set z : ℂ := (x : ℂ) * Complex.exp ((u : ℂ) * Complex.I)
  have hnum_sq : ‖(1 : ℂ) - z‖ ^ 2 = (1 - x) ^ 2 + 2 * x * (1 - Real.cos u) := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hre : ((1 : ℂ) - z).re = 1 - x * Real.cos u := by
      dsimp only [z]; simp [Complex.exp_ofReal_mul_I_re]
    have him : ((1 : ℂ) - z).im = -(x * Real.sin u) := by
      dsimp only [z]; simp [Complex.exp_ofReal_mul_I_im]
    rw [hre, him]
    have hcs := Real.sin_sq_add_cos_sq u
    linear_combination x ^ 2 * hcs
  have hP_sq : ‖(1 : ℂ) + z + (x : ℂ) ^ 2 * Complex.exp (2 * (u : ℂ) * Complex.I)‖ ^ 2 =
      (1 + x + x ^ 2) ^ 2 - 2 * (1 + 4 * x + x ^ 2) * (x * (1 - Real.cos u)) +
        4 * (x * (1 - Real.cos u)) ^ 2 := by
    have h1 := norm_sq_one_add_add_sq x u hx0
    have hD_pos : 0 < 1 + x + x ^ 2 := one_add_x_add_sq_pos hx0
    rw [h1]; unfold M2Fn wFn; field_simp [hD_pos.ne']
  set s := 1 - Real.cos u
  have hs0 : 0 ≤ s := by linarith [Real.cos_le_one u]
  have hs2 : s ≤ 2 := by linarith [Real.neg_one_le_cos u]
  have hxs_ub : x * s ≤ 121 / 800 := by
    have := mul_le_mul_of_nonneg_left (one_sub_cos_le_half_sq u) hx0; linarith
  have hP_pos : 0 < ‖(1 : ℂ) + z + (x : ℂ) ^ 2 * Complex.exp (2 * (u : ℂ) * Complex.I)‖ := by
    have h1 := norm_sq_one_add_add_sq x u hx0
    have hM := M2Fn_ge_63_100 hx0 hx1 hxu
    have hD : 1 ≤ 1 + x + x ^ 2 := by nlinarith
    have h2 : 0 < ‖(1 : ℂ) + z + (x : ℂ) ^ 2 * Complex.exp (2 * (u : ℂ) * Complex.I)‖ ^ 2 := by
      dsimp only [z]; rw [h1]; positivity
    exact lt_of_le_of_ne (norm_nonneg _) (fun h0 => by rw [← h0] at h2; simp at h2)
  rw [norm_div, norm_pow, div_le_iff₀ hP_pos]
  suffices hsq_ineq : (((1 - x) ^ 2 + 2 * (x * s)) ^ 2) ≤
      (118 / 100 : ℝ) ^ 2 *
        ((1 + x + x ^ 2) ^ 2 - 2 * (1 + 4 * x + x ^ 2) * (x * s) + 4 * (x * s) ^ 2) by
    have hL : (‖(1 : ℂ) - z‖ ^ 2) ^ 2 ≤ ((118 / 100 : ℝ) *
        ‖(1 : ℂ) + z + (x : ℂ) ^ 2 * Complex.exp (2 * (u : ℂ) * Complex.I)‖) ^ 2 := by
      rw [hnum_sq, mul_pow, hP_sq]; dsimp only [s] at hsq_ineq
      have hrew : (1 - x) ^ 2 + 2 * x * (1 - Real.cos u) = (1 - x) ^ 2 + 2 * (x * (1 - Real.cos u)) := by ring
      rw [hrew]; exact hsq_ineq
    nlinarith [sq_nonneg ‖(1 : ℂ) - z‖, hP_pos]
  by_cases hs1 : s ≤ 1
  · set t := x * s
    have ht0 : 0 ≤ t := mul_nonneg hx0 hs0
    have htx : t ≤ x := by nlinarith
    have hdrop : (118 / 100 : ℝ) ^ 2 * ((1 + x + x ^ 2) ^ 2 - 2 * (1 + 4 * x + x ^ 2) * t) -
        ((1 - x) ^ 4 + 4 * (1 - x) ^ 2 * t) ≤
        (118 / 100 : ℝ) ^ 2 * ((1 + x + x ^ 2) ^ 2 - 2 * (1 + 4 * x + x ^ 2) * t + 4 * t ^ 2) -
        ((1 - x) ^ 2 + 2 * t) ^ 2 := by
      have : 0 ≤ ((118 / 100 : ℝ) ^ 2 - 1) * (4 * t ^ 2) := by positivity
      linarith
    suffices hlin : 0 ≤ (118 / 100 : ℝ) ^ 2 * ((1 + x + x ^ 2) ^ 2 - 2 * (1 + 4 * x + x ^ 2) * t) -
        ((1 - x) ^ 4 + 4 * (1 - x) ^ 2 * t) by linarith
    have hslope : 0 ≤ (118 / 100 : ℝ) ^ 2 * 2 * (1 + 4 * x + x ^ 2) + 4 * (1 - x) ^ 2 := by positivity
    by_cases hx_sm : x ≤ 121 / 800
    · have h1 := mul_nonneg hslope (by linarith : 0 ≤ x - t)
      have h2 := poly_H1_nonneg hx0 hx_sm
      linarith
    · have h1 := mul_nonneg hslope (by linarith : 0 ≤ 121 / 800 - t)
      have h2 := poly_H2_nonneg (le_of_not_ge hx_sm)
      linarith
  · have hs_gt : 1 < s := lt_of_not_ge hs1
    have hcos_neg : Real.cos |u| < 0 := by
      rw [Real.cos_abs]; linarith
    have habsu_gt : Real.pi / 2 < |u| := by
      by_contra hle
      push Not at hle
      have hnn := Real.cos_nonneg_of_mem_Icc ⟨by linarith [abs_nonneg u, Real.pi_pos], hle⟩
      linarith
    have habsu_ge : s + 1 / 2 ≤ |u| := by
      have hsin_eq : s - 1 = Real.sin (|u| - Real.pi / 2) := by
        rw [Real.sin_sub_pi_div_two, Real.cos_abs]; dsimp only [s]; ring
      have hsin_le : Real.sin (|u| - Real.pi / 2) ≤ |u| - Real.pi / 2 :=
        sin_le_self_of_nonneg (by linarith)
      have hpi := Real.pi_gt_three
      linarith
    have hx_s : x * (s + 1 / 2) ^ 2 ≤ 121 / 400 := by
      have hsq : (s + 1 / 2) ^ 2 ≤ u ^ 2 := by
        have := pow_le_pow_left₀ (by linarith : 0 ≤ s + 1 / 2) habsu_ge 2
        rwa [sq_abs] at this
      have := mul_le_mul_of_nonneg_left hsq hx0
      linarith
    have hx_le : x ≤ 121 / 900 := by
      have h94 : (9 / 4 : ℝ) ≤ (s + 1 / 2) ^ 2 := by nlinarith only [hs_gt]
      nlinarith only [hx0, hx_s, h94]
    -- Upper bound `(1 - x)^2 + 2*x*s = 1 + x*(2*s - 2 + x) ≤ 1 + (35/100)*x*(s+1/2)^2 ≤ 1 + 4235/40000`
    have hnum_ub : (1 - x) ^ 2 + 2 * (x * s) ≤ 1106 / 1000 := by
      have h1 : 2 * s - 2 + x ≤ (35 / 100 : ℝ) * (s + 1 / 2) ^ 2 := by
        nlinarith only [hx_le, sq_nonneg (s - 33 / 14)]
      have h2 : x * (2 * s - 2 + x) ≤ (35 / 100 : ℝ) * (x * (s + 1 / 2) ^ 2) := by
        nlinarith only [hx0, h1]
      nlinarith only [hx_s, h2]
    -- Lower bound `P2 ≥ 88 / 100`
    have hP2_lb : 88 / 100 ≤ (1 + x + x ^ 2) ^ 2 - 2 * (1 + 4 * x + x ^ 2) * (x * s) + 4 * (x * s) ^ 2 := by
      have hxs1 : 2 * x * (s - 1) ≤ (8 / 25 : ℝ) * (x * (s + 1 / 2) ^ 2) := by
        have h6 : (25 / 4 : ℝ) * (s - 1) ≤ (s + 1 / 2) ^ 2 := by
          have hprod : 0 ≤ (2 - s) * (13 / 4 - s) := mul_nonneg (by linarith only [hs2]) (by linarith only [hs2])
          nlinarith only [hprod]
        nlinarith only [hx0, h6]
      have hrew : (1 + x + x ^ 2) ^ 2 - 2 * (1 + 4 * x + x ^ 2) * (x * s) + 4 * (x * s) ^ 2 =
          1 - 2 * x * (s - 1) + x ^ 2 * (3 - 8 * s + 4 * s ^ 2) + 2 * x ^ 3 * (1 - s) + x ^ 4 := by ring
      rw [hrew]
      have h384 : -1 ≤ 3 - 8 * s + 4 * s ^ 2 := by nlinarith only [sq_nonneg (2 * s - 2)]
      have h1ms : -1 ≤ 1 - s := by linarith only [hs2]
      have hx2 : x ^ 2 ≤ (121 / 900 : ℝ) ^ 2 := by nlinarith only [hx0, hx_le]
      have hx3 : x ^ 3 ≤ (121 / 900 : ℝ) ^ 3 := pow_le_pow_left₀ hx0 hx_le 3
      have hterm2 : -(121 / 900 : ℝ) ^ 2 ≤ x ^ 2 * (3 - 8 * s + 4 * s ^ 2) := by
        nlinarith only [sq_nonneg x, hx2, h384]
      have hterm3 : -2 * (121 / 900 : ℝ) ^ 3 ≤ 2 * x ^ 3 * (1 - s) := by
        nlinarith only [pow_nonneg hx0 3, hx3, h1ms]
      nlinarith only [hx_s, hxs1, hterm2, hterm3, pow_nonneg hx0 4]
    have hnum_nn : 0 ≤ (1 - x) ^ 2 + 2 * (x * s) := by positivity
    nlinarith only [hnum_nn, hnum_ub, hP2_lb]

-- ---- Section 4D: Gaussian Integrals & Primary Peak `ε_0` Lower Bound ----

private lemma gaussian_integral_full {g : ℝ} (hg : 0 < g) :
    ∫ x : ℝ, Real.exp (-(g / 2) * x ^ 2) = Real.sqrt (2 * Real.pi / g) := by
  have h := integral_gaussian (g / 2)
  rw [h]
  congr 1; field_simp [hg.ne']

private lemma gaussian_tail_le {g a : ℝ} (hg : 0 < g) (ha : 0 < a) :
    ∫ x in Set.Ioi a, Real.exp (-(g / 2) * x ^ 2) ≤ (1 / (g * a)) * Real.exp (-(g / 2) * a ^ 2) := by
  have hint_rhs : MeasureTheory.IntegrableOn (fun x => (x / a) * Real.exp (-(g / 2) * x ^ 2)) (Set.Ioi a) := by
    have h1 : MeasureTheory.Integrable (fun x : ℝ => x * Real.exp (-(g / 2) * x ^ 2)) :=
      integrable_mul_exp_neg_mul_sq (by linarith : 0 < g / 2)
    have h2 : MeasureTheory.Integrable (fun x : ℝ => (1 / a) * (x * Real.exp (-(g / 2) * x ^ 2))) :=
      h1.const_mul (1 / a)
    have heq : (fun x : ℝ => (x / a) * Real.exp (-(g / 2) * x ^ 2)) =
        (fun x : ℝ => (1 / a) * (x * Real.exp (-(g / 2) * x ^ 2))) := by ext x; ring
    rw [heq]; exact h2.integrableOn
  have hint_lhs : MeasureTheory.IntegrableOn (fun x => Real.exp (-(g / 2) * x ^ 2)) (Set.Ioi a) :=
    (integrable_exp_neg_mul_sq (by linarith : 0 < g / 2)).integrableOn
  have hle : ∫ x in Set.Ioi a, Real.exp (-(g / 2) * x ^ 2) ≤
      ∫ x in Set.Ioi a, (x / a) * Real.exp (-(g / 2) * x ^ 2) := by
    apply MeasureTheory.setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioi
    intro x hx
    have hxa : 1 ≤ x / a := (one_le_div ha).mpr (le_of_lt (Set.mem_Ioi.mp hx))
    nlinarith [Real.exp_pos (-(g / 2) * x ^ 2)]
  have heval : ∫ x in Set.Ioi a, (x / a) * Real.exp (-(g / 2) * x ^ 2) =
      (1 / (g * a)) * Real.exp (-(g / 2) * a ^ 2) := by
    have hderiv : ∀ x ∈ Set.Ici a,
        HasDerivAt (fun t => -(1 / (g * a)) * Real.exp (-(g / 2) * t ^ 2))
          ((x / a) * Real.exp (-(g / 2) * x ^ 2)) x := by
      intro x _
      have h1 := ((hasDerivAt_pow 2 x).const_mul (-(g / 2))).exp.const_mul (-(1 / (g * a)))
      exact h1.congr_deriv (by norm_num; field_simp [hg.ne', ha.ne'])
    have htend : Filter.Tendsto (fun t => -(1 / (g * a)) * Real.exp (-(g / 2) * t ^ 2))
        Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun t : ℝ => -(g / 2) * t ^ 2) Filter.atTop Filter.atBot := by
        have hsq : Filter.Tendsto (fun t : ℝ => t ^ 2) Filter.atTop Filter.atTop :=
          Filter.tendsto_pow_atTop (by omega : 2 ≠ 0)
        exact Filter.Tendsto.const_mul_atTop_of_neg (by linarith) hsq
      have h2 := Real.tendsto_exp_atBot.comp h1
      simpa using h2.const_mul (-(1 / (g * a)))
    have hres := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_rhs htend
    simpa using hres
  linarith

private lemma integrable_pow_mul_gaussian {g : ℝ} (hg : 0 < g) (k : ℕ) :
    MeasureTheory.Integrable (fun x : ℝ => x ^ k * Real.exp (-(g / 2) * x ^ 2)) := by
  have h4 := integrable_exp_neg_mul_sq (by linarith : 0 < g / 4)
  refine (h4.const_mul ((k.factorial : ℝ) * (4 / g) ^ k + 1)).mono'
    (((continuous_pow k).mul (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)))).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
  have hsplit : Real.exp (-(g / 2) * x ^ 2) = Real.exp (-(g / 4) * x ^ 2) * Real.exp (-(g / 4) * x ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hsplit, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  by_cases hx1 : |x| ≤ 1
  · have hp : |x| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg x) hx1
    have he : Real.exp (-(g / 4) * x ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
    have hnn : 0 ≤ (k.factorial : ℝ) * (4 / g) ^ k := by positivity
    have hm : |x| ^ k * Real.exp (-(g / 4) * x ^ 2) ≤ 1 * 1 :=
      mul_le_mul hp he (Real.exp_pos _).le (by norm_num)
    linarith
  · have hx_gt : 1 < |x| := lt_of_not_ge hx1
    have hpow : |x| ^ k ≤ (x ^ 2) ^ k := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg x) (by nlinarith) k
    have hexp_ge : ((g / 4) * x ^ 2) ^ k / (k.factorial : ℝ) ≤ Real.exp ((g / 4) * x ^ 2) :=
      Real.pow_div_factorial_le_exp ((g / 4) * x ^ 2) (by positivity) k
    have hinv : |x| ^ k * Real.exp (-(g / 4) * x ^ 2) ≤ (k.factorial : ℝ) * (4 / g) ^ k := by
      rw [show -(g / 4) * x ^ 2 = -((g / 4) * x ^ 2) by ring, Real.exp_neg,
          mul_inv_le_iff₀ (Real.exp_pos _)]
      have hfac_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have h1 : |x| ^ k ≤ (k.factorial : ℝ) * (4 / g) ^ k * (((g / 4) * x ^ 2) ^ k / (k.factorial : ℝ)) := by
        have hrw : (k.factorial : ℝ) * (4 / g) ^ k * (((g / 4) * x ^ 2) ^ k / (k.factorial : ℝ)) =
            (x ^ 2) ^ k := by
          rw [mul_pow, div_pow, div_pow]; field_simp [hfac_ne, hg.ne']
        rw [hrw]; exact hpow
      have h2 := mul_le_mul_of_nonneg_left hexp_ge (by positivity : 0 ≤ (k.factorial : ℝ) * (4 / g) ^ k)
      linarith
    linarith

private lemma gaussian_moment4 {g : ℝ} (hg : 0 < g) :
    ∫ x : ℝ, x ^ 4 * Real.exp (-(g / 2) * x ^ 2) = (3 / g ^ 2) * Real.sqrt (2 * Real.pi / g) := by
  -- Use two exact integration-by-parts steps on `ℝ` (`x^k * exp(-b*x^2)`):
  -- `∫ x^(2k) exp(-b*x^2) = ((2k-1)/(2b)) * ∫ x^(2k-2) exp(-b*x^2)`
  have hstep : ∀ m : ℕ,
      ∫ x : ℝ, x ^ (2 * m + 2) * Real.exp (-(g / 2) * x ^ 2) =
        ((2 * m + 1 : ℝ) / g) * ∫ x : ℝ, x ^ (2 * m) * Real.exp (-(g / 2) * x ^ 2) := by
    intro m
    set F : ℝ → ℝ := fun x => -(1 / g) * x ^ (2 * m + 1) * Real.exp (-(g / 2) * x ^ 2)
    have hderiv : ∀ x : ℝ, HasDerivAt F
        (x ^ (2 * m + 2) * Real.exp (-(g / 2) * x ^ 2) -
          ((2 * m + 1 : ℝ) / g) * (x ^ (2 * m) * Real.exp (-(g / 2) * x ^ 2))) x := by
      intro x
      have h1 := ((hasDerivAt_pow (2 * m + 1) x).const_mul (-(1 / g))).mul
        (((hasDerivAt_pow 2 x).const_mul (-(g / 2))).exp)
      refine h1.congr_deriv ?_
      have hp1 : 2 * m + 1 - 1 = 2 * m := by omega
      have hp2 : x ^ (2 * m + 1) * x ^ (2 - 1) = x ^ (2 * m + 2) := by
        rw [← pow_add]
      rw [hp1]; push_cast
      have : -(1 / g) * x ^ (2 * m + 1) * (Real.exp (-(g / 2) * x ^ 2) * (-(g / 2) * (2 * x ^ (2 - 1)))) =
          (x ^ (2 * m + 1) * x ^ (2 - 1)) * Real.exp (-(g / 2) * x ^ 2) := by
        field_simp [hg.ne']
      rw [this, hp2]; ring
    have hint_pow : ∀ k : ℕ, MeasureTheory.Integrable (fun x : ℝ => x ^ k * Real.exp (-(g / 2) * x ^ 2)) := by
      intro k
      have h4 := integrable_exp_neg_mul_sq (by linarith : 0 < g / 4)
      have hC : ∃ C : ℝ, ∀ x : ℝ, ‖x ^ k * Real.exp (-(g / 2) * x ^ 2)‖ ≤ C * Real.exp (-(g / 4) * x ^ 2) := by
        refine ⟨((k.factorial : ℝ) * (4 / g) ^ k + 1), fun x => ?_⟩
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
        have hsplit : Real.exp (-(g / 2) * x ^ 2) = Real.exp (-(g / 4) * x ^ 2) * Real.exp (-(g / 4) * x ^ 2) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hsplit, ← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        by_cases hx1 : |x| ≤ 1
        · have hp : |x| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg x) hx1
          have he : Real.exp (-(g / 4) * x ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
          have hnn : 0 ≤ (k.factorial : ℝ) * (4 / g) ^ k := by positivity
          have hm : |x| ^ k * Real.exp (-(g / 4) * x ^ 2) ≤ 1 * 1 :=
            mul_le_mul hp he (Real.exp_pos _).le (by norm_num)
          linarith
        · have hx_gt : 1 < |x| := lt_of_not_ge hx1
          have hpow : |x| ^ k ≤ (x ^ 2) ^ k := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg x) (by nlinarith) k
          have hexp_ge : ((g / 4) * x ^ 2) ^ k / (k.factorial : ℝ) ≤ Real.exp ((g / 4) * x ^ 2) :=
            Real.pow_div_factorial_le_exp ((g / 4) * x ^ 2) (by positivity) k
          have hinv : |x| ^ k * Real.exp (-(g / 4) * x ^ 2) ≤ (k.factorial : ℝ) * (4 / g) ^ k := by
            rw [show -(g / 4) * x ^ 2 = -((g / 4) * x ^ 2) by ring, Real.exp_neg,
                mul_inv_le_iff₀ (Real.exp_pos _)]
            have h1 : |x| ^ k ≤ (k.factorial : ℝ) * (4 / g) ^ k * (((g / 4) * x ^ 2) ^ k / (k.factorial : ℝ)) := by
              have hfac_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
              have hrw : (k.factorial : ℝ) * (4 / g) ^ k * (((g / 4) * x ^ 2) ^ k / (k.factorial : ℝ)) =
                  (x ^ 2) ^ k := by
                rw [mul_pow, div_pow, div_pow]; field_simp [hfac_ne, hg.ne']
              rw [hrw]; exact hpow
            have h2 := mul_le_mul_of_nonneg_left hexp_ge (by positivity : 0 ≤ (k.factorial : ℝ) * (4 / g) ^ k)
            linarith
          linarith
      rcases hC with ⟨C, hC⟩
      exact (h4.const_mul C).mono'
        (((continuous_pow k).mul (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)))).aestronglyMeasurable)
        (Filter.Eventually.of_forall hC)
    have hF_tend_top : Filter.Tendsto F Filter.atTop (nhds 0) := by
      have h1 : ∀ x : ℝ, 1 ≤ x → |F x| ≤ ((1 / g) * (((2 * m + 1).factorial : ℝ) * (2 / g) ^ (2 * m + 1))) / x := by
        intro x hx
        dsimp only [F]
        rw [abs_mul, abs_mul, abs_neg, abs_of_pos (one_div_pos.mpr hg), abs_pow, abs_of_pos (by linarith),
            abs_of_pos (Real.exp_pos _)]
        have hexp := Real.pow_div_factorial_le_exp ((g / 2) * x ^ 2) (by positivity) (2 * m + 1)
        have hx2 : x ^ (2 * m + 1) * x ≤ (x ^ 2) ^ (2 * m + 1) := by
          rw [← pow_succ, ← pow_mul]
          exact pow_le_pow_right₀ hx (by omega)
        have hfac_ne : ((2 * m + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        rw [le_div_iff₀ (by linarith : 0 < x), show -(g / 2) * x ^ 2 = -((g / 2) * x ^ 2) by ring,
            Real.exp_neg]
        have hmul : (1 / g) * x ^ (2 * m + 1) * (Real.exp ((g / 2) * x ^ 2))⁻¹ * x =
            (1 / g) * (x ^ (2 * m + 1) * x) * (Real.exp ((g / 2) * x ^ 2))⁻¹ := by ring
        rw [hmul, mul_inv_le_iff₀ (Real.exp_pos _)]
        have hstep1 : (1 / g) * (x ^ (2 * m + 1) * x) ≤ (1 / g) * (x ^ 2) ^ (2 * m + 1) :=
          mul_le_mul_of_nonneg_left hx2 (by positivity)
        have hstep2 : (1 / g) * (x ^ 2) ^ (2 * m + 1) =
            (1 / g) * (((2 * m + 1).factorial : ℝ) * (2 / g) ^ (2 * m + 1)) *
              (((g / 2) * x ^ 2) ^ (2 * m + 1) / ((2 * m + 1).factorial : ℝ)) := by
          rw [mul_pow, div_pow, div_pow]; field_simp [hfac_ne, hg.ne']
        have hstep3 := mul_le_mul_of_nonneg_left hexp (by positivity :
          0 ≤ (1 / g) * (((2 * m + 1).factorial : ℝ) * (2 / g) ^ (2 * m + 1)))
        linarith
      apply squeeze_zero_norm'
      · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
        simpa [Real.norm_eq_abs] using h1 x hx
      · simpa using tendsto_const_nhds.div_atTop Filter.tendsto_id
    have hF_tend_bot : Filter.Tendsto F Filter.atBot (nhds 0) := by
      have heq : F = fun x => -(F (-x)) := by
        ext x; dsimp only [F]; rw [neg_sq, Odd.neg_pow ⟨m, rfl⟩]; ring
      rw [heq]
      have hcomp := (hF_tend_top.comp Filter.tendsto_neg_atBot_atTop).neg
      simpa using hcomp
    have hzero := MeasureTheory.integral_of_hasDerivAt_of_tendsto hderiv
      ((hint_pow (2 * m + 2)).sub ((hint_pow (2 * m)).const_mul _)) hF_tend_bot hF_tend_top
    rw [MeasureTheory.integral_sub (hint_pow (2 * m + 2)) ((hint_pow (2 * m)).const_mul _),
        MeasureTheory.integral_const_mul] at hzero
    linarith
  have h0 := hstep 0
  have h1 := hstep 1
  simp only [mul_zero, zero_add, pow_zero, one_mul, Nat.cast_zero] at h0
  simp only [mul_one, Nat.cast_one] at h1
  rw [gaussian_integral_full hg] at h0
  rw [h1, h0]
  ring

private lemma gaussian_moment6 {g : ℝ} (hg : 0 < g) :
    ∫ x : ℝ, x ^ 6 * Real.exp (-(g / 2) * x ^ 2) = (15 / g ^ 3) * Real.sqrt (2 * Real.pi / g) := by
  -- One more integration-by-parts step from `gaussian_moment4`
  set F : ℝ → ℝ := fun x => -(1 / g) * x ^ 5 * Real.exp (-(g / 2) * x ^ 2)
  have hderiv : ∀ x : ℝ, HasDerivAt F
      (x ^ 6 * Real.exp (-(g / 2) * x ^ 2) -
        (5 / g) * (x ^ 4 * Real.exp (-(g / 2) * x ^ 2))) x := by
    intro x
    have h1 := ((hasDerivAt_pow 5 x).const_mul (-(1 / g))).mul
      (((hasDerivAt_pow 2 x).const_mul (-(g / 2))).exp)
    exact h1.congr_deriv (by norm_num; field_simp [hg.ne']; ring)
  have hint_pow : ∀ k : ℕ, MeasureTheory.Integrable (fun x : ℝ => x ^ k * Real.exp (-(g / 2) * x ^ 2)) := by
    intro k
    have h4 := integrable_exp_neg_mul_sq (by linarith : 0 < g / 4)
    refine (h4.const_mul ((k.factorial : ℝ) * (4 / g) ^ k + 1)).mono'
      (((continuous_pow k).mul (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)))).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
    have hsplit : Real.exp (-(g / 2) * x ^ 2) = Real.exp (-(g / 4) * x ^ 2) * Real.exp (-(g / 4) * x ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsplit, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    by_cases hx1 : |x| ≤ 1
    · have hp : |x| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg x) hx1
      have he : Real.exp (-(g / 4) * x ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
      have hnn : 0 ≤ (k.factorial : ℝ) * (4 / g) ^ k := by positivity
      have hm : |x| ^ k * Real.exp (-(g / 4) * x ^ 2) ≤ 1 * 1 :=
        mul_le_mul hp he (Real.exp_pos _).le (by norm_num)
      linarith
    · have hx_gt : 1 < |x| := lt_of_not_ge hx1
      have hpow : |x| ^ k ≤ (x ^ 2) ^ k := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg x) (by nlinarith) k
      have hexp_ge : ((g / 4) * x ^ 2) ^ k / (k.factorial : ℝ) ≤ Real.exp ((g / 4) * x ^ 2) :=
        Real.pow_div_factorial_le_exp ((g / 4) * x ^ 2) (by positivity) k
      have hinv : |x| ^ k * Real.exp (-(g / 4) * x ^ 2) ≤ (k.factorial : ℝ) * (4 / g) ^ k := by
        rw [show -(g / 4) * x ^ 2 = -((g / 4) * x ^ 2) by ring, Real.exp_neg,
            mul_inv_le_iff₀ (Real.exp_pos _)]
        have hfac_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        have h1 : |x| ^ k ≤ (k.factorial : ℝ) * (4 / g) ^ k * (((g / 4) * x ^ 2) ^ k / (k.factorial : ℝ)) := by
          have hrw : (k.factorial : ℝ) * (4 / g) ^ k * (((g / 4) * x ^ 2) ^ k / (k.factorial : ℝ)) =
              (x ^ 2) ^ k := by
            rw [mul_pow, div_pow, div_pow]; field_simp [hfac_ne, hg.ne']
          rw [hrw]; exact hpow
        have h2 := mul_le_mul_of_nonneg_left hexp_ge (by positivity : 0 ≤ (k.factorial : ℝ) * (4 / g) ^ k)
        linarith
      linarith
  have hF_tend_top : Filter.Tendsto F Filter.atTop (nhds 0) := by
    have h1 : ∀ x : ℝ, 1 ≤ x → |F x| ≤ ((1 / g) * (((5 : ℕ).factorial : ℝ) * (2 / g) ^ 5)) / x := by
      intro x hx
      dsimp only [F]
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos (one_div_pos.mpr hg), abs_pow, abs_of_pos (by linarith),
          abs_of_pos (Real.exp_pos _)]
      have hexp := Real.pow_div_factorial_le_exp ((g / 2) * x ^ 2) (by positivity) 5
      have hx2 : x ^ 5 * x ≤ (x ^ 2) ^ 5 := by
        rw [← pow_succ, ← pow_mul]; exact pow_le_pow_right₀ hx (by omega)
      rw [le_div_iff₀ (by linarith : 0 < x), show -(g / 2) * x ^ 2 = -((g / 2) * x ^ 2) by ring,
          Real.exp_neg]
      have hmul : (1 / g) * x ^ 5 * (Real.exp ((g / 2) * x ^ 2))⁻¹ * x =
          (1 / g) * (x ^ 5 * x) * (Real.exp ((g / 2) * x ^ 2))⁻¹ := by ring
      rw [hmul, mul_inv_le_iff₀ (Real.exp_pos _)]
      have hstep1 : (1 / g) * (x ^ 5 * x) ≤ (1 / g) * (x ^ 2) ^ 5 :=
        mul_le_mul_of_nonneg_left hx2 (by positivity)
      have hstep2 : (1 / g) * (x ^ 2) ^ 5 =
          (1 / g) * (((5 : ℕ).factorial : ℝ) * (2 / g) ^ 5) * (((g / 2) * x ^ 2) ^ 5 / ((5 : ℕ).factorial : ℝ)) := by
        rw [mul_pow, div_pow, div_pow]; norm_num [Nat.factorial]; field_simp [hg.ne']
      have hstep3 := mul_le_mul_of_nonneg_left hexp (by positivity :
        0 ≤ (1 / g) * (((5 : ℕ).factorial : ℝ) * (2 / g) ^ 5))
      linarith
    apply squeeze_zero_norm'
    · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
      simpa [Real.norm_eq_abs] using h1 x hx
    · simpa using tendsto_const_nhds.div_atTop Filter.tendsto_id
  have hF_tend_bot : Filter.Tendsto F Filter.atBot (nhds 0) := by
    have heq : F = fun x => -(F (-x)) := by
      ext x; dsimp only [F]; rw [neg_sq, show (-x) ^ 5 = -(x ^ 5) by ring]; ring
    rw [heq]
    simpa using (hF_tend_top.comp Filter.tendsto_neg_atBot_atTop).neg
  have hzero := MeasureTheory.integral_of_hasDerivAt_of_tendsto hderiv
    ((hint_pow 6).sub ((hint_pow 4).const_mul _)) hF_tend_bot hF_tend_top
  rw [MeasureTheory.integral_sub (hint_pow 6) ((hint_pow 4).const_mul _),
      MeasureTheory.integral_const_mul, gaussian_moment4 hg] at hzero
  have hrhs : (5 / g) * ((3 / g ^ 2) * Real.sqrt (2 * Real.pi / g)) =
      (15 / g ^ 3) * Real.sqrt (2 * Real.pi / g) := by ring
  linarith

/-- Pairing lemma: if `n ≥ 101`, `1/8 < r^n ≤ y_hi`, `95183/100000 ≤ r < 1`, then
    `((5/6) - y_hi / (6 * r)) * X_2 ≤ g`. -/
private lemma gSaddle_ge_pairing {n : ℕ} {r y_hi : ℝ} (hn : 101 ≤ n)
    (hr0 : (95183 / 100000 : ℝ) ≤ r) (hr1 : r < 1)
    (hlo : (1 / 8 : ℝ) < r ^ n) (hhi : r ^ n ≤ y_hi) :
    ((5 / 6 : ℝ) - y_hi / (6 * r)) * Xp n 2 r ≤ gSaddle n r := by
  have hrpos : 0 < r := by linarith
  set m := n / 2
  have hm_ge : 50 ≤ m := by omega
  have h2m_le : 2 * m ≤ n := by omega
  have h2m_ge : n - 1 ≤ 2 * m := by omega
  have hrm_gt : (1 / 4 : ℝ) < r ^ m := by
    have h1 : r ^ n ≤ r ^ (2 * m) := pow_le_pow_of_le_one hrpos.le hr1.le h2m_le
    have hsq : r ^ (2 * m) = (r ^ m) ^ 2 := by rw [← pow_mul, mul_comm]
    rw [hsq] at h1
    have hnn : 0 ≤ r ^ m := pow_nonneg hrpos.le m
    nlinarith
  set S_lo := ∑ k ∈ Finset.Icc 2 (m - 1), (k : ℝ) ^ 2 * r ^ k
  set S_hi := ∑ k ∈ Finset.Icc m (n - 1), (k : ℝ) ^ 2 * r ^ k
  have hsplit_X2 : Xp n 2 r = S_lo + S_hi := by
    unfold Xp
    have hdisj : Disjoint (Finset.Icc 2 (m - 1)) (Finset.Icc m (n - 1)) := by
      rw [Finset.disjoint_left]; intro k hk1 hk2
      simp only [Finset.mem_Icc] at hk1 hk2; omega
    have hunion : Finset.Icc 2 (n - 1) = Finset.Icc 2 (m - 1) ∪ Finset.Icc m (n - 1) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    rw [hunion, Finset.sum_union hdisj]
  have hSlo_le_Shi : S_lo ≤ S_hi := by
    have hmap : S_lo ≤ ∑ k ∈ Finset.Icc 2 (m - 1), ((k + m : ℕ) : ℝ) ^ 2 * r ^ (k + m) := by
      apply Finset.sum_le_sum; intro k hk
      simp only [Finset.mem_Icc] at hk
      have hkm : (2 * (k : ℝ)) ≤ ((k + m : ℕ) : ℝ) := by
        have : 2 * k ≤ k + m := by omega
        exact_mod_cast this
      have hsq : 4 * (k : ℝ) ^ 2 ≤ ((k + m : ℕ) : ℝ) ^ 2 := by
        have := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 2 * (k : ℝ)) hkm 2
        linarith
      rw [pow_add]
      have h1 : (k : ℝ) ^ 2 * r ^ k ≤ 4 * (k : ℝ) ^ 2 * (r ^ k * r ^ m) := by
        have : 0 ≤ (k : ℝ) ^ 2 * r ^ k := by positivity
        nlinarith
      have h2 := mul_le_mul_of_nonneg_right hsq (by positivity : 0 ≤ r ^ k * r ^ m)
      linarith
    have hsub : ∑ k ∈ Finset.Icc 2 (m - 1), ((k + m : ℕ) : ℝ) ^ 2 * r ^ (k + m) ≤ S_hi := by
      have hinj : ∑ k ∈ Finset.Icc 2 (m - 1), ((k + m : ℕ) : ℝ) ^ 2 * r ^ (k + m) =
          ∑ j ∈ (Finset.Icc 2 (m - 1)).image (· + m), (j : ℝ) ^ 2 * r ^ j := by
        rw [Finset.sum_image (fun a _ b _ h => by omega)]
      rw [hinj]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro j hj
        rcases Finset.mem_image.mp hj with ⟨k, hk, rfl⟩
        simp only [Finset.mem_Icc] at hk ⊢; omega
      · intro _ _ _; positivity
    linarith
  have hsplit_g : gSaddle n r =
      (∑ k ∈ Finset.Icc 2 (m - 1), (k : ℝ) ^ 2 * r ^ k * wFn (r ^ k)) +
      (∑ k ∈ Finset.Icc m (n - 1), (k : ℝ) ^ 2 * r ^ k * wFn (r ^ k)) := by
    unfold gSaddle
    have hdisj : Disjoint (Finset.Icc 2 (m - 1)) (Finset.Icc m (n - 1)) := by
      rw [Finset.disjoint_left]; intro k hk1 hk2
      simp only [Finset.mem_Icc] at hk1 hk2; omega
    have hunion : Finset.Icc 2 (n - 1) = Finset.Icc 2 (m - 1) ∪ Finset.Icc m (n - 1) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    rw [hunion, Finset.sum_union hdisj]
  have hg_lo : (2 / 3 : ℝ) * S_lo ≤ ∑ k ∈ Finset.Icc 2 (m - 1), (k : ℝ) ^ 2 * r ^ k * wFn (r ^ k) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro k _
    have hw := wFn_ge_two_thirds (pow_nonneg hrpos.le k) (pow_le_one₀ hrpos.le hr1.le)
    have : 0 ≤ (k : ℝ) ^ 2 * r ^ k := by positivity
    nlinarith
  have hg_hi : (1 - y_hi / (3 * r)) * S_hi ≤ ∑ k ∈ Finset.Icc m (n - 1), (k : ℝ) ^ 2 * r ^ k * wFn (r ^ k) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro k hk
    simp only [Finset.mem_Icc] at hk
    have h2k : n - 1 ≤ 2 * k := by omega
    have hr2k : (r ^ k) ^ 2 ≤ y_hi / r := by
      rw [← pow_mul, mul_comm, le_div_iff₀ hrpos]
      have h1 : r ^ (2 * k) ≤ r ^ (n - 1) := pow_le_pow_of_le_one hrpos.le hr1.le h2k
      have h2 : r ^ (n - 1) * r = r ^ n := by rw [← pow_succ]; congr 1; omega
      nlinarith
    have hw : 1 - y_hi / (3 * r) ≤ wFn (r ^ k) := by
      have hw1 := wFn_ge (pow_nonneg hrpos.le k)
      have hdiv : (r ^ k) ^ 2 / 3 ≤ y_hi / (3 * r) := by
        have := div_le_div_of_nonneg_right hr2k (by norm_num : (0 : ℝ) ≤ 3)
        have heq : y_hi / r / 3 = y_hi / (3 * r) := by ring
        linarith
      linarith
    have : 0 ≤ (k : ℝ) ^ 2 * r ^ k := by positivity
    nlinarith
  by_cases hyr : y_hi ≤ r
  · have h6 : y_hi / (6 * r) = (1 / 2 : ℝ) * (y_hi / (3 * r)) := by ring
    have hcoef : 0 ≤ (1 / 3 : ℝ) - y_hi / (3 * r) := by
      rw [sub_nonneg, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hdiff : 0 ≤ ((1 / 6 : ℝ) - y_hi / (6 * r)) * (S_hi - S_lo) :=
      mul_nonneg (by linarith only [hcoef, h6]) (by linarith only [hSlo_le_Shi])
    rw [hsplit_X2, hsplit_g, h6]
    rw [h6] at hdiff
    linarith only [hg_lo, hg_hi, hdiff]
  · push Not at hyr
    have hlt : (5 / 6 : ℝ) - y_hi / (6 * r) ≤ 2 / 3 := by
      have : (1 / 6 : ℝ) ≤ y_hi / (6 * r) := by rw [le_div_iff₀ (by positivity)]; linarith
      linarith
    have hX2_nn : 0 ≤ Xp n 2 r := by unfold Xp; exact Finset.sum_nonneg fun _ _ => by positivity
    have h23 := gSaddle_ge_two_thirds_X2 n hrpos.le hr1.le
    nlinarith

/-- Helper: `exp(-x) ≤ 1 / s` from `Real.sum_le_exp_of_nonneg` for rational checks. -/
private lemma exp_neg_le_of_le_exp {x c : ℝ} (hc : 0 < c) (h : 1 / c ≤ Real.exp x) :
    Real.exp (-x) ≤ c := by
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos x) hc]
  simpa [one_div] using h

/-- Lower bound on `LSaddle n r` when `r^n > y_0`: `(1 - exp(-t_0)) / t_0 * n ≤ L` for `exp(-t_0) ≤ y_0`. -/
private lemma L_ge_of_r_pow_gt {n : ℕ} {r t0 : ℝ} (hn : 1 ≤ n) (hr0 : 0 < r) (hr1 : r < 1)
    (ht0 : 0 < t0) (hpow : Real.exp (-t0) < r ^ n) :
    (n : ℝ) * ((1 - Real.exp (-t0)) / t0) ≤ LSaddle n r := by
  set t := -(n : ℝ) * Real.log r
  have hlog_neg : Real.log r < 0 := Real.log_neg hr0 hr1
  have ht_pos : 0 < t := by dsimp only [t]; nlinarith [show (0 : ℝ) < (n : ℝ) by exact_mod_cast hn]
  have hrn_eq : r ^ n = Real.exp (-t) := by
    have ht_eq : -t = (n : ℝ) * Real.log r := by dsimp only [t]; ring
    rw [ht_eq, mul_comm, Real.exp_mul, Real.exp_log hr0, Real.rpow_natCast]
  have ht_lt : t < t0 := by
    rw [hrn_eq] at hpow
    have := Real.exp_lt_exp.mp hpow; linarith
  have h1mr : 1 - r ≤ t / (n : ℝ) := by
    have hr_eq : r = Real.exp (-(t / (n : ℝ))) := by
      have hn_ne : (n : ℝ) ≠ 0 := by positivity
      dsimp only [t]
      have : -(-(n : ℝ) * Real.log r / (n : ℝ)) = Real.log r := by field_simp [hn_ne]
      rw [this, Real.exp_log hr0]
    have hle := Real.add_one_le_exp (-(t / (n : ℝ)))
    linarith
  have hanti : AntitoneOn (fun x => (1 - Real.exp (-x)) / x) (Set.Ioi 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioi 0)
    · intro x hx
      exact (((hasDerivAt_const x 1).sub ((hasDerivAt_id x).neg.exp)).div (hasDerivAt_id x)
        (Set.mem_Ioi.mp hx).ne').continuousAt.continuousWithinAt
    · intro x hx
      have hx' : 0 < x := Set.mem_Ioi.mp (interior_subset hx)
      exact (((hasDerivAt_const x 1).sub ((hasDerivAt_id x).neg.exp)).div (hasDerivAt_id x)
        hx'.ne').differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' : 0 < x := Set.mem_Ioi.mp (interior_subset hx)
      have hd : HasDerivAt (fun y => (1 - Real.exp (-y)) / y)
          ((Real.exp (-x) * (1 + x) - 1) / x ^ 2) x := by
        have h1 := ((hasDerivAt_const x 1).sub ((hasDerivAt_id x).neg.exp)).div (hasDerivAt_id x) hx'.ne'
        exact h1.congr_deriv (by dsimp only [Pi.sub_apply, Pi.neg_apply, id_eq]; ring)
      rw [hd.deriv]
      apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg x)
      have h1 := Real.add_one_le_exp x
      have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-x)).le
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
      linarith
  have hfrac : (1 - Real.exp (-t0)) / t0 ≤ (1 - Real.exp (-t)) / t :=
    hanti (Set.mem_Ioi.mpr ht_pos) (Set.mem_Ioi.mpr ht0) ht_lt.le
  have hL_ge : (n : ℝ) * ((1 - Real.exp (-t)) / t) ≤ LSaddle n r := by
    unfold LSaddle
    rw [hrn_eq]
    have h1r_pos : 0 < 1 - r := by linarith
    have hnum_nn : 0 ≤ 1 - Real.exp (-t) := by
      have : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      linarith
    have hdiv : (1 - Real.exp (-t)) / (t / (n : ℝ)) ≤ (1 - Real.exp (-t)) / (1 - r) :=
      div_le_div_of_nonneg_left hnum_nn h1r_pos h1mr
    have heq : (1 - Real.exp (-t)) / (t / (n : ℝ)) = (n : ℝ) * ((1 - Real.exp (-t)) / t) := by
      have hn_ne : (n : ℝ) ≠ 0 := by positivity
      field_simp [hn_ne, ht_pos.ne']
    linarith
  have hm := mul_le_mul_of_nonneg_left hfrac (Nat.cast_nonneg n)
  linarith

/-- Elementary induction: `(∑_{k=0}^{n-1} r^k)^3 ≤ 3 * ∑_{k=0}^{n-1} (k + 1)^2 * r^k` for `0 ≤ r ≤ 1`. -/
private lemma L_cube_le_three_sum_sq_shift (n : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (∑ k ∈ Finset.range n, r ^ k) ^ 3 ≤ 3 * ∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℝ) ^ 2 * r ^ k := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add]
    set S := ∑ k ∈ Finset.range m, r ^ k
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => pow_nonneg hr0 _
    have hS_le : S ≤ (m : ℝ) := by
      calc S ≤ ∑ _k ∈ Finset.range m, (1 : ℝ) :=
            Finset.sum_le_sum fun k _ => pow_le_one₀ hr0 hr1
        _ = (m : ℝ) := by simp
    have hrm0 : 0 ≤ r ^ m := pow_nonneg hr0 m
    have hrm1 : r ^ m ≤ 1 := pow_le_one₀ hr0 hr1
    have hstep : 3 * S ^ 2 + 3 * S * r ^ m + (r ^ m) ^ 2 ≤ 3 * ((m + 1 : ℕ) : ℝ) ^ 2 := by
      push_cast
      nlinarith [sq_nonneg S, sq_nonneg (r ^ m)]
    have hmul := mul_le_mul_of_nonneg_right hstep hrm0
    nlinarith

/-- Helper: `2 - e^{-t} * (t^2 + 2t + 2) ≥ (1/3) * t * (1 - e^{-t})^2` for `0 ≤ t ≤ 3`. -/
private lemma exp_geom_sq_ineq {t : ℝ} (ht0 : 0 ≤ t) (ht3 : t ≤ 3) :
    (1 / 3 : ℝ) * t * (1 - Real.exp (-t)) ^ 2 ≤ 2 - Real.exp (-t) * (t ^ 2 + 2 * t + 2) := by
  set h : ℝ → ℝ := fun x => (6 - x) * Real.exp x - (6 + 4 * x + 3 * x ^ 2) - x * Real.exp (-x)
  set h1 : ℝ → ℝ := fun x => (5 - x) * Real.exp x - (4 + 6 * x) - (1 - x) * Real.exp (-x)
  set h2 : ℝ → ℝ := fun x => (4 - x) * Real.exp x - 6 + (2 - x) * Real.exp (-x)
  have hd_h : ∀ x, HasDerivAt h (h1 x) x := by
    intro x
    have ha := ((hasDerivAt_const x 6).sub (hasDerivAt_id x)).mul (Real.hasDerivAt_exp x)
    have hb := ((hasDerivAt_const x 6).add ((hasDerivAt_id x).const_mul 4)).add
      ((hasDerivAt_pow 2 x).const_mul 3)
    have hc := (hasDerivAt_id x).mul ((hasDerivAt_id x).neg.exp)
    have htot := (ha.sub hb).sub hc
    exact htot.congr_deriv (by
      dsimp only [h1, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, id_eq]
      norm_num; ring)
  have hd_h1 : ∀ x, HasDerivAt h1 (h2 x) x := by
    intro x
    have ha := ((hasDerivAt_const x 5).sub (hasDerivAt_id x)).mul (Real.hasDerivAt_exp x)
    have hb := (hasDerivAt_const x 4).add ((hasDerivAt_id x).const_mul 6)
    have hc := ((hasDerivAt_const x 1).sub (hasDerivAt_id x)).mul ((hasDerivAt_id x).neg.exp)
    have htot := (ha.sub hb).sub hc
    exact htot.congr_deriv (by
      dsimp only [h2, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, id_eq]
      ring)
  have hd_h2 : ∀ x, HasDerivAt h2 ((3 - x) * (Real.exp x - Real.exp (-x))) x := by
    intro x
    have ha := ((hasDerivAt_const x 4).sub (hasDerivAt_id x)).mul (Real.hasDerivAt_exp x)
    have hb := hasDerivAt_const x (6 : ℝ)
    have hc := ((hasDerivAt_const x 2).sub (hasDerivAt_id x)).mul ((hasDerivAt_id x).neg.exp)
    have htot := (ha.sub hb).add hc
    exact htot.congr_deriv (by
      dsimp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, id_eq]
      ring)
  have hh2_nn : ∀ x ∈ Set.Icc (0 : ℝ) 3, 0 ≤ h2 x := by
    intro x hx
    have hmono : MonotoneOn h2 (Set.Icc 0 3) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 3)
      · exact fun y _ => (hd_h2 y).continuousAt.continuousWithinAt
      · exact fun y _ => (hd_h2 y).differentiableAt.differentiableWithinAt
      · intro y hy
        have hy' := interior_subset hy
        rw [(hd_h2 y).deriv]
        have h1 : 0 ≤ 3 - y := by linarith [hy'.2]
        have h2e : Real.exp (-y) ≤ Real.exp y := Real.exp_le_exp.mpr (by linarith [hy'.1])
        exact mul_nonneg h1 (by linarith)
    have h0 : h2 0 = 0 := by dsimp only [h2]; norm_num
    have := hmono ⟨le_refl 0, by norm_num⟩ hx hx.1
    linarith
  have hh1_nn : ∀ x ∈ Set.Icc (0 : ℝ) 3, 0 ≤ h1 x := by
    intro x hx
    have hmono : MonotoneOn h1 (Set.Icc 0 3) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 3)
      · exact fun y _ => (hd_h1 y).continuousAt.continuousWithinAt
      · exact fun y _ => (hd_h1 y).differentiableAt.differentiableWithinAt
      · intro y hy; rw [(hd_h1 y).deriv]; exact hh2_nn y (interior_subset hy)
    have h0 : h1 0 = 0 := by dsimp only [h1]; norm_num
    have := hmono ⟨le_refl 0, by norm_num⟩ hx hx.1
    linarith
  have hh_nn : 0 ≤ h t := by
    have hmono : MonotoneOn h (Set.Icc 0 3) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 3)
      · exact fun y _ => (hd_h y).continuousAt.continuousWithinAt
      · exact fun y _ => (hd_h y).differentiableAt.differentiableWithinAt
      · intro y hy; rw [(hd_h y).deriv]; exact hh1_nn y (interior_subset hy)
    have h0 : h 0 = 0 := by dsimp only [h]; norm_num
    have := hmono ⟨le_refl 0, by norm_num⟩ ⟨ht0, ht3⟩ ht0
    linarith
  have hmul := mul_nonneg (div_nonneg (Real.exp_pos (-t)).le (by norm_num : (0 : ℝ) ≤ 3)) hh_nn
  have hident : Real.exp (-t) / 3 * h t =
      (2 - Real.exp (-t) * (t ^ 2 + 2 * t + 2)) - (1 / 3 : ℝ) * t * (1 - Real.exp (-t)) ^ 2 := by
    dsimp only [h]
    have hcancel : Real.exp (-t) * Real.exp t = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    linear_combination ((6 - t) / 3) * hcancel
  linarith

/-- Helper: `1 - x + x^2/2 - x^3/6 ≤ exp(-x)` for all `0 ≤ x`. -/
private lemma exp_neg_ge_cubic {x : ℝ} (hx : 0 ≤ x) :
    1 - x + x ^ 2 / 2 - x ^ 3 / 6 ≤ Real.exp (-x) := by
  set f : ℝ → ℝ := fun t => Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6)
  set f1 : ℝ → ℝ := fun t => -Real.exp (-t) + 1 - t + t ^ 2 / 2
  have hdf : ∀ t, HasDerivAt f (f1 t) t := by
    intro t
    have ha := (hasDerivAt_id t).neg.exp
    have hb := (((hasDerivAt_const t 1).sub (hasDerivAt_id t)).add
      ((hasDerivAt_pow 2 t).div_const 2)).sub ((hasDerivAt_pow 3 t).div_const 6)
    exact (ha.sub hb).congr_deriv (by
      dsimp only [f1, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, id_eq]
      norm_num; ring)
  have hdf1 : ∀ t, HasDerivAt f1 (Real.exp (-t) - 1 + t) t := by
    intro t
    have ha := (((hasDerivAt_id t).neg.exp).neg.add (hasDerivAt_const t 1)).sub (hasDerivAt_id t)
    have hb := (hasDerivAt_pow 2 t).div_const 2
    exact (ha.add hb).congr_deriv (by
      dsimp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, id_eq]
      ring_nf)
  have hf1_nn : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ f1 t := by
    intro t ht
    have hmono : MonotoneOn f1 (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact fun y _ => (hdf1 y).continuousAt.continuousWithinAt
      · exact fun y _ => (hdf1 y).differentiableAt.differentiableWithinAt
      · intro y _; rw [(hdf1 y).deriv]; linarith [Real.add_one_le_exp (-y)]
    have h0 : f1 0 = 0 := by dsimp only [f1]; norm_num
    have := hmono (Set.mem_Ici.mpr (le_refl 0)) ht (Set.mem_Ici.mp ht)
    linarith
  have hf_nn : 0 ≤ f x := by
    have hmono : MonotoneOn f (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact fun y _ => (hdf y).continuousAt.continuousWithinAt
      · exact fun y _ => (hdf y).differentiableAt.differentiableWithinAt
      · intro y hy; rw [(hdf y).deriv]; exact hf1_nn y (interior_subset hy)
    have h0 : f 0 = 0 := by dsimp only [f]; norm_num
    have := hmono (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr hx) hx
    linarith
  dsimp only [f] at hf_nn; linarith

private lemma exp_neg_28_10_le : Real.exp (-(28 / 10 : ℝ)) ≤ 61 / 1000 := by
  apply exp_neg_le_of_le_exp (by norm_num)
  have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 28 / 10) 11
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hs
  norm_num at hs ⊢; linarith

private lemma exp_neg_23_10_le : Real.exp (-(23 / 10 : ℝ)) ≤ 101 / 1000 := by
  apply exp_neg_le_of_le_exp (by norm_num)
  have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 23 / 10) 10
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hs
  norm_num at hs ⊢; linarith

private lemma exp_neg_197_100_le : Real.exp (-(197 / 100 : ℝ)) ≤ 140 / 1000 := by
  apply exp_neg_le_of_le_exp (by norm_num)
  have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 197 / 100) 9
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hs
  norm_num at hs ⊢; linarith

private lemma sixteen_L_sq_regimeA {n : ℕ} {r : ℝ} (hn : 101 ≤ n)
    (hr0 : (95183 / 100000 : ℝ) ≤ r) (hr1 : r < 1) (hrn18 : r ^ n ≤ 1 / 8) :
    16 * (LSaddle n r) ^ 2 ≤ gSaddle n r := by
  have hrpos : 0 < r := by linarith
  have h1r : 0 < 1 - r := by linarith
  have hL_ge : (206 / 10 : ℝ) ≤ LSaddle n r := LSaddle_ge_of_r_ge hn hr0 hr1
  have hL_pos : 0 < LSaddle n r := by linarith
  have hg14 := gSaddle_ge_14_15_X2 hn (by linarith : (95 / 100 : ℝ) ≤ r) hr1 hrn18
  have hgeom := sum_sq_geom r (n - 1)
  rw [show n - 1 + 1 = n by omega] at hgeom
  have hX2_eq : ∑ k ∈ Finset.range n, (k : ℝ) ^ 2 * r ^ k = Xp n 2 r + r := by
    have hset : Finset.range n = insert 0 (insert 1 (Finset.Icc 2 (n - 1))) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hset, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    unfold Xp; simp; ring
  rw [hX2_eq] at hgeom
  set v := (n : ℝ) * (1 - r)
  have hv_pos : 0 < v := by dsimp only [v]; positivity
  have hdec_fn : AntitoneOn (fun x => (x ^ 2 + 2 * x + 2) * Real.exp (-x)) (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · exact (((continuous_pow 2).add (continuous_const.mul continuous_id)).add continuous_const).mul
        (Real.continuous_exp.comp continuous_neg) |>.continuousOn
    · intro x _; exact (((hasDerivAt_pow 2 x).add ((hasDerivAt_id x).const_mul 2)).add
        (hasDerivAt_const x 2)).mul ((hasDerivAt_id x).neg.exp) |>.differentiableAt.differentiableWithinAt
    · intro x _
      have hd : HasDerivAt (fun t => (t ^ 2 + 2 * t + 2) * Real.exp (-t))
          (-(x ^ 2) * Real.exp (-x)) x := by
        have h1 := (((hasDerivAt_pow 2 x).add ((hasDerivAt_id x).const_mul 2)).add
          (hasDerivAt_const x 2)).mul ((hasDerivAt_id x).neg.exp)
        exact h1.congr_deriv (by
          dsimp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, id_eq]
          norm_num; ring)
      rw [hd.deriv]; nlinarith [Real.exp_pos (-x), sq_nonneg x]
  have hX2_from_v : ∀ v0 c : ℝ, 0 ≤ v0 → v0 ≤ v →
      (v0 ^ 2 + 2 * v0 + 2) * Real.exp (-v0) ≤ c →
      (185 / 100 - c - 1 / 1000 : ℝ) * (LSaddle n r) ^ 3 ≤ Xp n 2 r := by
    intro v0 c hv0 hv_ge hc
    have hrn_exp : r ^ n ≤ Real.exp (-v) := by
      have h1 : r ≤ Real.exp (-(1 - r)) := by
        have := Real.add_one_le_exp (-(1 - r)); linarith
      calc r ^ n ≤ (Real.exp (-(1 - r))) ^ n := pow_le_pow_left₀ hrpos.le h1 n
        _ = Real.exp (-v) := by rw [← Real.exp_nat_mul]; congr 1; dsimp only [v]; ring
    have hu_le : ((n - 1 : ℕ) : ℝ) * (1 - r) ≤ v := by
      dsimp only [v]
      have : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
      nlinarith
    have hpoly_le : (1 - r) ^ 2 * ((n - 1 : ℕ) : ℝ) ^ 2 + 2 * (1 - r) * ((n - 1 : ℕ) : ℝ) + 1 + r ≤
        v ^ 2 + 2 * v + 2 := by
      have : ((n - 1 : ℕ) : ℝ) ^ 2 * (1 - r) ^ 2 ≤ v ^ 2 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hu_le 2
      nlinarith
    have hdec := hdec_fn (Set.mem_Ici.mpr hv0) (Set.mem_Ici.mpr hv_pos.le) hv_ge
    have htail : r ^ n * ((1 - r) ^ 2 * ((n - 1 : ℕ) : ℝ) ^ 2 + 2 * (1 - r) * ((n - 1 : ℕ) : ℝ) + 1 + r) ≤ c := by
      have := mul_le_mul hrn_exp hpoly_le (by positivity) (Real.exp_pos _).le
      linarith
    have hr_term : r * (1 - r) ^ 3 ≤ 1 / 1000 := by
      have := pow_le_pow_left₀ h1r.le (by linarith : 1 - r ≤ 5 / 100) 3; nlinarith
    have hmain : (185 / 100 : ℝ) ≤ r * (1 + r) := by nlinarith
    rw [add_mul] at hgeom
    have hX2_3 : (185 / 100 - c - 1 / 1000 : ℝ) ≤ Xp n 2 r * (1 - r) ^ 3 := by linarith
    have hL3_le : (LSaddle n r) ^ 3 * (1 - r) ^ 3 ≤ 1 := by
      rw [← mul_pow]
      have h1 : LSaddle n r * (1 - r) ≤ 1 := by
        unfold LSaddle; rw [div_mul_cancel₀ _ h1r.ne']; linarith [pow_nonneg hrpos.le n]
      exact pow_le_one₀ (by positivity) h1
    have hpos3 : 0 < (1 - r) ^ 3 := pow_pos h1r 3
    by_cases hcn : 0 ≤ 185 / 100 - c - 1 / 1000
    · have hmul : (185 / 100 - c - 1 / 1000 : ℝ) * ((LSaddle n r) ^ 3 * (1 - r) ^ 3) ≤
          (185 / 100 - c - 1 / 1000 : ℝ) * 1 := mul_le_mul_of_nonneg_left hL3_le hcn
      nlinarith only [hX2_3, hmul, hpos3]
    · have hX2_nn : 0 ≤ Xp n 2 r := by unfold Xp; exact Finset.sum_nonneg fun _ _ => by positivity
      nlinarith only [hcn, hX2_nn, pow_pos hL_pos 3]
  by_cases hL31 : LSaddle n r ≤ 31
  · have hv_ge : (28 / 10 : ℝ) ≤ v := by
      have h1 : (7 / 8 : ℝ) ≤ LSaddle n r * (1 - r) := by
        unfold LSaddle; rw [div_mul_cancel₀ _ h1r.ne']; linarith
      have h2 : (7 / 8 : ℝ) ≤ 31 * (1 - r) := by nlinarith only [h1, hL31, h1r]
      have hn101 : (101 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      dsimp only [v]; nlinarith only [h2, hn101, h1r]
    have hexp := exp_neg_28_10_le
    have hX2 := hX2_from_v (28 / 10) (942 / 1000) (by norm_num) hv_ge (by nlinarith only [hexp])
    nlinarith only [hg14, hX2, hL_ge, sq_nonneg (LSaddle n r)]
  · by_cases hL38 : LSaddle n r ≤ 38
    · have hv_ge : (23 / 10 : ℝ) ≤ v := by
        have h1 : (7 / 8 : ℝ) ≤ LSaddle n r * (1 - r) := by
          unfold LSaddle; rw [div_mul_cancel₀ _ h1r.ne']; linarith
        have h2 : (7 / 8 : ℝ) ≤ 38 * (1 - r) := by nlinarith only [h1, hL38, h1r]
        have hn101 : (101 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        dsimp only [v]; nlinarith only [h2, hn101, h1r]
      have hexp := exp_neg_23_10_le
      have hX2 := hX2_from_v (23 / 10) (121 / 100) (by norm_num) hv_ge (by nlinarith only [hexp])
      nlinarith only [hg14, hX2, hL31, sq_nonneg (LSaddle n r)]
    · have hv_ge : (197 / 100 : ℝ) ≤ v := by
        have hlog_ge : -(1 - r) / r ≤ Real.log r := by
          have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hrpos)
          rw [Real.log_inv] at h1
          have : -(r⁻¹ - 1) = -(1 - r) / r := by field_simp [hrpos.ne']
          linarith
        have hlog8 : Real.log (1 / 8 : ℝ) < -(207 / 100 : ℝ) := by
          rw [one_div, Real.log_inv, neg_lt_neg_iff]
          have h1 : Real.exp (207 / 100 : ℝ) < 8 := by
            have hcub := exp_neg_ge_cubic (x := (207 / 800 : ℝ)) (by norm_num)
            have hpow : (1 / 8 : ℝ) < (Real.exp (-(207 / 800 : ℝ))) ^ 8 := by
              have hnum : (1 / 8 : ℝ) < (1 - (207 / 800 : ℝ) + (207 / 800 : ℝ) ^ 2 / 2 - (207 / 800 : ℝ) ^ 3 / 6) ^ 8 := by
                norm_num
              have hle := pow_le_pow_left₀ (by norm_num) hcub 8
              linarith
            rw [← Real.exp_nat_mul] at hpow
            have heq : (8 : ℕ) * (-(207 / 800 : ℝ)) = -(207 / 100 : ℝ) := by norm_num
            rw [heq, Real.exp_neg] at hpow
            have h8 : (1 / 8 : ℝ) = (8 : ℝ)⁻¹ := by norm_num
            rw [h8] at hpow
            exact (inv_lt_inv₀ (by norm_num : (0 : ℝ) < 8) (Real.exp_pos _)).mp hpow
          rw [← Real.exp_lt_exp, Real.exp_log (by norm_num : (0 : ℝ) < 8)]; exact h1
        have hnr : (n : ℝ) * Real.log r ≤ Real.log (1 / 8 : ℝ) := by
          have := Real.log_le_log (pow_pos hrpos n) hrn18
          rwa [Real.log_pow] at this
        dsimp only [v]
        have hmul_log : -((n : ℝ) * (1 - r) / r) ≤ (n : ℝ) * Real.log r := by
          have h1 := mul_le_mul_of_nonneg_left hlog_ge (Nat.cast_nonneg n)
          have h2 : (n : ℝ) * (-(1 - r) / r) = -((n : ℝ) * (1 - r) / r) := by ring
          linarith only [h1, h2]
        have h207 : (207 / 100 : ℝ) * r ≤ (n : ℝ) * (1 - r) := by
          have h1 : (207 / 100 : ℝ) ≤ (n : ℝ) * (1 - r) / r := by linarith only [hmul_log, hnr, hlog8]
          rwa [le_div_iff₀ hrpos] at h1
        nlinarith only [h207, hr0]
      have hexp := exp_neg_197_100_le
      have hX2 := hX2_from_v (197 / 100) (138 / 100) (by norm_num) hv_ge (by nlinarith only [hexp])
      nlinarith only [hg14, hX2, hL38, sq_nonneg (LSaddle n r)]

private lemma sixteen_L_sq_regimeB1 {n : ℕ} {r : ℝ} (hn : 101 ≤ n)
    (hr0 : (95183 / 100000 : ℝ) ≤ r) (hr1 : r < 1)
    (hrn18 : (1 / 8 : ℝ) < r ^ n) (hrn12 : r ^ n ≤ 1 / 2) :
    16 * (LSaddle n r) ^ 2 ≤ gSaddle n r := by
  have hrpos : 0 < r := by linarith
  have h1r : 0 < 1 - r := by linarith
  have hg11 : (11 / 15 : ℝ) * Xp n 2 r ≤ gSaddle n r := by
    have h := gSaddle_ge_pairing hn hr0 hr1 hrn18 hrn12
    have hcoef : (11 / 15 : ℝ) ≤ 5 / 6 - (1 / 2 : ℝ) / (6 * r) := by
      have : (1 / 2 : ℝ) / (6 * r) ≤ 1 / 10 := by
        rw [div_le_iff₀ (by positivity)]; linarith
      linarith
    have hX2_nn : 0 ≤ Xp n 2 r := by unfold Xp; exact Finset.sum_nonneg fun _ _ => by positivity
    nlinarith only [h, hcoef, hX2_nn]
  set t := -(n : ℝ) * Real.log r
  have hlog_neg : Real.log r < 0 := Real.log_neg hrpos hr1
  have ht_pos : 0 < t := by dsimp only [t]; nlinarith [show (0 : ℝ) < (n : ℝ) by exact_mod_cast (by omega : 0 < n)]
  have hrn_eq : r ^ n = Real.exp (-t) := by
    have ht_eq : -t = (n : ℝ) * Real.log r := by dsimp only [t]; ring
    rw [ht_eq, mul_comm, Real.exp_mul, Real.exp_log hrpos, Real.rpow_natCast]
  have ht_le3 : t ≤ 3 := by
    have h1 : Real.exp (-3 : ℝ) < 1 / 8 := by
      have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3) 9
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hs
      norm_num at hs
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]; linarith
    rw [hrn_eq] at hrn18
    have := Real.exp_lt_exp.mp (lt_trans h1 hrn18); linarith
  have h1mr_le : 1 - r ≤ t / (n : ℝ) := by
    have hr_eq : r = Real.exp (-(t / (n : ℝ))) := by
      have hn_ne : (n : ℝ) ≠ 0 := by positivity
      dsimp only [t]
      have : -(-(n : ℝ) * Real.log r / (n : ℝ)) = Real.log r := by field_simp [hn_ne]
      rw [this, Real.exp_log hrpos]
    have := Real.add_one_le_exp (-(t / (n : ℝ))); linarith
  have hgeom := sum_sq_geom r (n - 1)
  rw [show n - 1 + 1 = n by omega] at hgeom
  have hX2_eq : ∑ k ∈ Finset.range n, (k : ℝ) ^ 2 * r ^ k = Xp n 2 r + r := by
    have hset : Finset.range n = insert 0 (insert 1 (Finset.Icc 2 (n - 1))) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hset, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    unfold Xp; simp; ring
  rw [hX2_eq, add_mul] at hgeom
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hnt : (n : ℝ) * (1 - r) ≤ t := by rwa [le_div_iff₀ hn_pos, mul_comm] at h1mr_le
  have hu_le : ((n - 1 : ℕ) : ℝ) * (1 - r) ≤ t := by
    have h1 : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
    nlinarith only [h1, hnt, h1r]
  have hpoly_le : (1 - r) ^ 2 * ((n - 1 : ℕ) : ℝ) ^ 2 + 2 * (1 - r) * ((n - 1 : ℕ) : ℝ) + 2 ≤
      t ^ 2 + 2 * t + 2 := by
    have hsq : ((n - 1 : ℕ) : ℝ) ^ 2 * (1 - r) ^ 2 ≤ t ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hu_le 2
    nlinarith only [hsq, hu_le]
  have hineq := exp_geom_sq_ineq ht_pos.le ht_le3
  have hX2_3 : (1 / 3 : ℝ) * t * (1 - Real.exp (-t)) ^ 2 - (288 / 100 : ℝ) * (1 - r) ≤
      Xp n 2 r * (1 - r) ^ 3 := by
    have hrew : r * (1 + r) - r ^ n * ((1 - r) ^ 2 * ((n - 1 : ℕ) : ℝ) ^ 2 +
          2 * (1 - r) * ((n - 1 : ℕ) : ℝ) + 1 + r) =
        (2 - Real.exp (-t) * ((1 - r) ^ 2 * ((n - 1 : ℕ) : ℝ) ^ 2 +
          2 * (1 - r) * ((n - 1 : ℕ) : ℝ) + 2)) - (1 - r) * (2 + r - Real.exp (-t)) := by
      rw [hrn_eq]; ring
    have h1 : 2 - Real.exp (-t) * (t ^ 2 + 2 * t + 2) ≤
        2 - Real.exp (-t) * ((1 - r) ^ 2 * ((n - 1 : ℕ) : ℝ) ^ 2 + 2 * (1 - r) * ((n - 1 : ℕ) : ℝ) + 2) := by
      have := mul_le_mul_of_nonneg_left hpoly_le (Real.exp_pos (-t)).le; linarith
    have h2 : (1 - r) * (2 + r - Real.exp (-t)) + r * (1 - r) ^ 3 ≤ (288 / 100 : ℝ) * (1 - r) := by
      have h2r : 2 + r - Real.exp (-t) ≤ 2875 / 1000 := by rw [← hrn_eq]; linarith
      have hr3 : r * (1 - r) ^ 2 ≤ 5 / 1000 := by nlinarith only [hr0, hr1]
      nlinarith only [h1r, h2r, hr3]
    linarith only [hgeom, hrew, h1, h2, hineq]
  have h1met_ge : (1 / 2 : ℝ) ≤ 1 - Real.exp (-t) := by rw [← hrn_eq]; linarith
  have hX2_L2 : 22 * (LSaddle n r) ^ 2 ≤ Xp n 2 r := by
    have hL2_eq : (LSaddle n r) ^ 2 * (1 - r) ^ 3 = (1 - r) * (1 - Real.exp (-t)) ^ 2 := by
      unfold LSaddle; rw [hrn_eq]; field_simp [h1r.ne']
    have hpos3 : 0 < (1 - r) ^ 3 := pow_pos h1r 3
    suffices hmul : 22 * ((LSaddle n r) ^ 2 * (1 - r) ^ 3) ≤ Xp n 2 r * (1 - r) ^ 3 by
      nlinarith only [hmul, hpos3]
    rw [hL2_eq]
    have hn101 : (101 : ℝ) * (1 - r) ≤ t := by
      have hn' : (101 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith only [hn', hnt, h1r]
    have hsq : (1 / 4 : ℝ) ≤ (1 - Real.exp (-t)) ^ 2 := by nlinarith only [h1met_ge]
    have hmul_sq : (101 / 3 : ℝ) * (1 - r) * (1 - Real.exp (-t)) ^ 2 ≤
        (1 / 3 : ℝ) * t * (1 - Real.exp (-t)) ^ 2 := by
      have hnn := sq_nonneg (1 - Real.exp (-t))
      nlinarith only [hn101, hnn]
    nlinarith only [hX2_3, hmul_sq, hsq, h1r]
  nlinarith only [hg11, hX2_L2, sq_nonneg (LSaddle n r)]

/-- Uniform lower bound `16 * L^2 ≤ g`, equivalently `(22/10) / √g ≤ θ_0 = (11/20) / L`! -/
private lemma sixteen_L_sq_le_gSaddle {n : ℕ} {r : ℝ} (hn : 101 ≤ n)
    (hr0 : (95183 / 100000 : ℝ) ≤ r) (hr1 : r < 1) :
    16 * (LSaddle n r) ^ 2 ≤ gSaddle n r := by
  have hrpos : 0 < r := by linarith
  have h1r : 0 < 1 - r := by linarith
  have hL_ge : (206 / 10 : ℝ) ≤ LSaddle n r := LSaddle_ge_of_r_ge hn hr0 hr1
  have hL_pos : 0 < LSaddle n r := by linarith
  by_cases hrn18 : r ^ n ≤ 1 / 8
  · exact sixteen_L_sq_regimeA hn hr0 hr1 hrn18
  · push Not at hrn18
    by_cases hrn12 : r ^ n ≤ 1 / 2
    · exact sixteen_L_sq_regimeB1 hn hr0 hr1 hrn18 hrn12
    · push Not at hrn12
      by_cases hrn34 : r ^ n ≤ 3 / 4
      · -- Regime B2a: `1/2 < r^n ≤ 3/4` -> `g ≥ (40/57) * X2` and `L ≥ 72.76` -> `L^3 ≤ 3 ∑ (k+1)^2 r^k`!
        have hg40 : (40 / 57 : ℝ) * Xp n 2 r ≤ gSaddle n r := by
          have h := gSaddle_ge_pairing hn hr0 hr1 (by linarith) hrn34
          have hcoef : (40 / 57 : ℝ) ≤ 5 / 6 - (3 / 4 : ℝ) / (6 * r) := by
            have : (3 / 4 : ℝ) / (6 * r) ≤ 5 / 38 := by
              rw [div_le_iff₀ (by positivity)]; linarith
            linarith
          have hX2_nn : 0 ≤ Xp n 2 r := by unfold Xp; exact Finset.sum_nonneg fun _ _ => by positivity
          nlinarith
        have hL_ge72 : (727 / 10 : ℝ) ≤ LSaddle n r := by
          have hexp : Real.exp (-(694 / 1000 : ℝ)) < 1 / 2 := by
            rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
            have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 694 / 1000) 6
            simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hs
            norm_num at hs ⊢; linarith
          have hL := L_ge_of_r_pow_gt (by omega) hrpos hr1 (by norm_num : (0 : ℝ) < 694 / 1000) (lt_trans hexp hrn12)
          have hn101 : (101 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          have hfrac : (72 / 100 : ℝ) ≤ (1 - Real.exp (-(694 / 1000 : ℝ))) / (694 / 1000) := by
            rw [le_div_iff₀ (by norm_num)]; linarith
          nlinarith
        have hcube := L_cube_le_three_sum_sq_shift n hrpos.le hr1.le
        rw [← LSaddle_eq_sum hr1.ne] at hcube
        have hshift_le : ∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℝ) ^ 2 * r ^ k ≤
            (41 / 40 : ℝ) * Xp n 2 r + 41 * LSaddle n r + 2 := by
          have hterm : ∀ k ∈ Finset.range n, ((k + 1 : ℕ) : ℝ) ^ 2 * r ^ k ≤
              (41 / 40 : ℝ) * ((k : ℝ) ^ 2 * r ^ k) + 41 * r ^ k := by
            intro k _
            push_cast
            have h1 : ((k : ℝ) + 1) ^ 2 ≤ (41 / 40 : ℝ) * (k : ℝ) ^ 2 + 41 := by
              nlinarith [sq_nonneg ((k : ℝ) - 40)]
            have hm := mul_le_mul_of_nonneg_right h1 (pow_nonneg hrpos.le k)
            linarith
          have hsum := Finset.sum_le_sum hterm
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← LSaddle_eq_sum hr1.ne] at hsum
          have hX2_eq : ∑ k ∈ Finset.range n, (k : ℝ) ^ 2 * r ^ k = Xp n 2 r + r := by
            have hset : Finset.range n = insert 0 (insert 1 (Finset.Icc 2 (n - 1))) := by
              ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
            rw [hset, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
            unfold Xp; simp; ring
          rw [hX2_eq] at hsum; linarith
        nlinarith [pow_pos hL_pos 2]
      · -- Regime B2b: `3/4 < r^n`, so `X2 ≥ (3/4) * ∑_{k=2}^{n-1} k^2` and `L ≤ n`!
        push Not at hrn34
        have hg23 := gSaddle_ge_two_thirds_X2 n hrpos.le hr1.le
        have hL_le_n : LSaddle n r ≤ (n : ℝ) := by
          rw [LSaddle_eq_sum hr1.ne]
          calc ∑ k ∈ Finset.range n, r ^ k ≤ ∑ _k ∈ Finset.range n, (1 : ℝ) :=
                Finset.sum_le_sum fun k _ => pow_le_one₀ hrpos.le hr1.le
            _ = (n : ℝ) := by simp
        have hX2_ge : (3 / 4 : ℝ) * (∑ k ∈ Finset.Icc 2 (n - 1), (k : ℝ) ^ 2) ≤ Xp n 2 r := by
          rw [Finset.mul_sum]; unfold Xp
          apply Finset.sum_le_sum; intro k hk
          simp only [Finset.mem_Icc] at hk
          have hrk : r ^ n ≤ r ^ k := pow_le_pow_of_le_one hrpos.le hr1.le (by omega)
          have : 0 ≤ (k : ℝ) ^ 2 := sq_nonneg _
          nlinarith
        have hsum_sq : 6 * ∑ k ∈ Finset.range n, (k : ℝ) ^ 2 =
            ((n - 1 : ℕ) : ℝ) * (n : ℝ) * (2 * (n : ℝ) - 1) := by
          clear hn hL_le_n hX2_ge hg23 hrn34 hrn12 hrn18 hL_pos hL_ge h1r hrpos hr0 hr1
          induction n with
          | zero => simp
          | succ m ih =>
            cases m with
            | zero => simp
            | succ p =>
              rw [Finset.sum_range_succ, mul_add, ih]
              simp only [Nat.add_sub_cancel]
              push_cast; ring
        have hIcc_sq : ∑ k ∈ Finset.Icc 2 (n - 1), (k : ℝ) ^ 2 =
            (∑ k ∈ Finset.range n, (k : ℝ) ^ 2) - 1 := by
          have hset : Finset.range n = insert 0 (insert 1 (Finset.Icc 2 (n - 1))) := by
            ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
          rw [hset, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
          norm_num
        have hn101 : (101 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have hnm1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ n)]; simp
        rw [hnm1] at hsum_sq
        have hsq_lb : (328 / 1000 : ℝ) * (n : ℝ) ^ 3 ≤ ∑ k ∈ Finset.Icc 2 (n - 1), (k : ℝ) ^ 2 := by
          rw [hIcc_sq]; nlinarith [sq_nonneg ((n : ℝ) - 101)]
        have hL2_le : (LSaddle n r) ^ 2 ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ hL_pos.le hL_le_n 2
        nlinarith [sq_nonneg (n : ℝ)]

/-- Uniform moment ratios across ALL `n ≥ 101` and `95183/100000 ≤ r < 1`:
    `X4 / g^2 ≤ 371/1000`, `X3^2 / g^3 ≤ 397/1000`, and `S4w * θ_0^2 / g ≤ 52/10`. -/
private lemma moments_over_g_bound {n : ℕ} {r : ℝ} (hn : 101 ≤ n)
    (hr0 : (95183 / 100000 : ℝ) ≤ r) (hr1 : r < 1) :
    let g := gSaddle n r
    let θ0 := (11 / 20 : ℝ) / LSaddle n r
    let S4w := ∑ k ∈ Finset.Icc 2 (n - 1), (k : ℝ) ^ 4 * r ^ k * wFn (r ^ k)
    Xp n 4 r / g ^ 2 ≤ 371 / 1000 ∧
    (Xp n 3 r) ^ 2 / g ^ 3 ≤ 397 / 1000 ∧
    S4w * θ0 ^ 2 / g ≤ 52 / 10 := by
  intro g θ0 S4w
  have hrpos : 0 < r := by linarith
  have hL_ge : (206 / 10 : ℝ) ≤ LSaddle n r := LSaddle_ge_of_r_ge hn hr0 hr1
  have hL_pos : 0 < LSaddle n r := by linarith
  have hX0_eq : LSaddle n r = 1 + r + Xp n 0 r := by
    rw [LSaddle_eq_sum hr1.ne]
    have hset : Finset.range n = insert 0 (insert 1 (Finset.Icc 2 (n - 1))) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hset, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    unfold Xp; simp [add_assoc]
  have hX0_ge_base : (186 / 10 : ℝ) ≤ Xp n 0 r := by linarith
  have hX0_pos : 0 < Xp n 0 r := by linarith
  have hX2_pos : 0 < Xp n 2 r := by
    unfold Xp
    have hmem : (2 : ℕ) ∈ Finset.Icc 2 (n - 1) := Finset.mem_Icc.mpr (by omega)
    have hle : (2 : ℝ) ^ 2 * r ^ 2 ≤ ∑ k ∈ Finset.Icc 2 (n - 1), (k : ℝ) ^ 2 * r ^ k := by
      simpa using Finset.single_le_sum (f := fun k : ℕ => (k : ℝ) ^ 2 * r ^ k) (fun _ _ => by positivity) hmem
    have : (0 : ℝ) < (2 : ℝ) ^ 2 * r ^ 2 := by positivity
    linarith
  have hg_pos : 0 < g := by linarith [gSaddle_ge_two_thirds_X2 n hrpos.le hr1.le]
  have hX4 := X0_mul_X4_le_six_X2_sq n hrpos.le
  have hX3 := X0_mul_X3_sq_le_six_X2_cube n hrpos.le
  have hS4w_le : S4w ≤ (6 / 5 : ℝ) * Xp n 4 r := by
    dsimp only [S4w]; unfold Xp; rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro k _
    have hw := wFn_le (r ^ k)
    have : 0 ≤ (k : ℝ) ^ 4 * r ^ k := by positivity
    nlinarith
  have hX2_ub : Xp n 2 r ≤ 2 * (LSaddle n r) ^ 3 := Xp_two_le_two_LSaddle_cube (n := n) hrpos.le hr1
  have hfrom_cg : ∀ c_g x0_lb : ℝ, 0 < c_g → 0 < x0_lb → c_g * Xp n 2 r ≤ g → x0_lb ≤ Xp n 0 r →
      6 ≤ (371 / 1000 : ℝ) * c_g ^ 2 * x0_lb →
      6 ≤ (397 / 1000 : ℝ) * c_g ^ 3 * x0_lb →
      Xp n 4 r / g ^ 2 ≤ 371 / 1000 ∧ (Xp n 3 r) ^ 2 / g ^ 3 ≤ 397 / 1000 := by
    intro c_g x0_lb hcg hx0 hgc hx0_ge h1 h2
    have hg2 : c_g ^ 2 * (Xp n 2 r) ^ 2 ≤ g ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hgc 2; rwa [mul_pow] at this
    have hg3 : c_g ^ 3 * (Xp n 2 r) ^ 3 ≤ g ^ 3 := by
      have := pow_le_pow_left₀ (by positivity) hgc 3; rwa [mul_pow] at this
    constructor
    · rw [div_le_iff₀ (pow_pos hg_pos 2)]
      have hX4_le : Xp n 4 r * x0_lb ≤ 6 * (Xp n 2 r) ^ 2 := by
        have hX4_nn : 0 ≤ Xp n 4 r := by unfold Xp; exact Finset.sum_nonneg fun _ _ => by positivity
        nlinarith
      nlinarith [pow_pos hX2_pos 2]
    · rw [div_le_iff₀ (pow_pos hg_pos 3)]
      have hX3_le : (Xp n 3 r) ^ 2 * x0_lb ≤ 6 * (Xp n 2 r) ^ 3 := by nlinarith [sq_nonneg (Xp n 3 r)]
      nlinarith [pow_pos hX2_pos 3]
  by_cases hrn18 : r ^ n ≤ 1 / 8
  · have hg14 := gSaddle_ge_14_15_X2 hn (by linarith : (95 / 100 : ℝ) ≤ r) hr1 hrn18
    have h12 := hfrom_cg (14 / 15) (186 / 10) (by norm_num) (by norm_num) hg14 hX0_ge_base
      (by norm_num) (by norm_num)
    refine ⟨h12.1, h12.2, ?_⟩
    rw [div_le_iff₀ hg_pos]
    -- `S4w * θ0^2 ≤ (6/5) * (6 * X2^2 / X0) * (11/20)^2 / L^2`
    -- Since `X2 ≤ (15/14) * g` and `X2 ≤ 2 * L^3` and `L / X0 ≤ 206 / 186`:
    have hL_X0 : LSaddle n r ≤ (206 / 186 : ℝ) * Xp n 0 r := by linarith
    have hX4_ub : Xp n 4 r ≤ 6 * (Xp n 2 r) ^ 2 / Xp n 0 r := by
      rw [le_div_iff₀ hX0_pos]; linarith
    have hX2_L2 : (Xp n 2 r) ^ 2 ≤ (15 / 14 : ℝ) * g * (2 * (LSaddle n r) ^ 3) := by
      have h1 : Xp n 2 r ≤ (15 / 14 : ℝ) * g := by linarith
      rw [sq]; exact mul_le_mul h1 hX2_ub hX2_pos.le (by positivity)
    have hstep : Xp n 4 r * θ0 ^ 2 ≤ 6 * ((15 / 14 : ℝ) * g * (2 * (LSaddle n r) ^ 3)) / Xp n 0 r * θ0 ^ 2 := by
      have h1 : Xp n 4 r ≤ 6 * ((15 / 14 : ℝ) * g * (2 * (LSaddle n r) ^ 3)) / Xp n 0 r :=
        le_trans hX4_ub (div_le_div_of_nonneg_right (by linarith) hX0_pos.le)
      exact mul_le_mul_of_nonneg_right h1 (sq_nonneg θ0)
    have hsimp : 6 * ((15 / 14 : ℝ) * g * (2 * (LSaddle n r) ^ 3)) / Xp n 0 r * θ0 ^ 2 =
        (90 / 7 : ℝ) * (11 / 20 : ℝ) ^ 2 * g * (LSaddle n r / Xp n 0 r) := by
      dsimp only [θ0]; field_simp [hL_pos.ne', hX0_pos.ne']; ring
    rw [hsimp] at hstep
    have hrat : LSaddle n r / Xp n 0 r ≤ 206 / 186 := (div_le_iff₀ hX0_pos).mpr hL_X0
    have hS4_th : S4w * θ0 ^ 2 ≤ (6 / 5 : ℝ) * (Xp n 4 r * θ0 ^ 2) := by
      have := mul_le_mul_of_nonneg_right hS4w_le (sq_nonneg θ0); linarith
    have hmul := mul_le_mul_of_nonneg_left hrat (by positivity : 0 ≤ (90 / 7 : ℝ) * (11 / 20 : ℝ) ^ 2 * g)
    nlinarith
  · push Not at hrn18
    -- For `r^n > 1/8`: `L ≥ (5/12) * n`, so `S4w * θ0^2 / g ≤ n^2 * (11/20)^2 / ((5/12)*n)^2 = 1.7424 ≤ 52/10`!
    have hL_ge_512 : (5 / 12 : ℝ) * (n : ℝ) ≤ LSaddle n r := by
      have hexp : Real.exp (-(21 / 10 : ℝ)) < 1 / 8 := by
        rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
        have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 21 / 10) 9
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hs
        norm_num at hs ⊢; linarith
      have hL := L_ge_of_r_pow_gt (by omega) hrpos hr1 (by norm_num : (0 : ℝ) < 21 / 10) (lt_trans hexp hrn18)
      have hfrac : (5 / 12 : ℝ) ≤ (1 - Real.exp (-(21 / 10 : ℝ))) / (21 / 10) := by
        rw [le_div_iff₀ (by norm_num)]; linarith
      have := mul_le_mul_of_nonneg_left hfrac (Nat.cast_nonneg n)
      linarith
    have hS4w_th_bound : S4w * θ0 ^ 2 / g ≤ 52 / 10 := by
      have hS4w_n2g : S4w ≤ (n : ℝ) ^ 2 * g := by
        dsimp only [S4w, g, gSaddle]; rw [Finset.mul_sum]
        apply Finset.sum_le_sum; intro k hk
        simp only [Finset.mem_Icc] at hk
        have hkn : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : k ≤ n)
        have hsq : (k : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg k) hkn 2
        have hw_nn : 0 ≤ (k : ℝ) ^ 2 * r ^ k * wFn (r ^ k) := by unfold wFn; positivity
        have hm := mul_le_mul_of_nonneg_right hsq hw_nn
        linarith
      rw [div_le_iff₀ hg_pos]
      have h1 : S4w * θ0 ^ 2 ≤ ((n : ℝ) ^ 2 * θ0 ^ 2) * g := by
        have := mul_le_mul_of_nonneg_right hS4w_n2g (sq_nonneg θ0); linarith
      have h2 : (n : ℝ) ^ 2 * θ0 ^ 2 ≤ 52 / 10 := by
        dsimp only [θ0]
        have hL2 : ((5 / 12 : ℝ) * (n : ℝ)) ^ 2 ≤ (LSaddle n r) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hL_ge_512 2
        rw [div_pow, mul_div_assoc', div_le_iff₀ (pow_pos hL_pos 2)]
        nlinarith [sq_nonneg (n : ℝ)]
      nlinarith
    have hX0_ge40 : (40 : ℝ) ≤ Xp n 0 r := by
      have hn101 : (101 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    by_cases hrn12 : r ^ n ≤ 1 / 2
    · have hg11 : (11 / 15 : ℝ) * Xp n 2 r ≤ g := by
        have h := gSaddle_ge_pairing hn hr0 hr1 hrn18 hrn12
        have hcoef : (11 / 15 : ℝ) ≤ 5 / 6 - (1 / 2 : ℝ) / (6 * r) := by
          have : (1 / 2 : ℝ) / (6 * r) ≤ 1 / 10 := by rw [div_le_iff₀ (by positivity)]; linarith
          linarith
        nlinarith
      have h12 := hfrom_cg (11 / 15) 40 (by norm_num) (by norm_num) hg11 hX0_ge40
        (by norm_num) (by norm_num)
      exact ⟨h12.1, h12.2, hS4w_th_bound⟩
    · push Not at hrn12
      have hX0_ge70 : (70 : ℝ) ≤ Xp n 0 r := by
        have hexp : Real.exp (-(7 / 10 : ℝ)) < 1 / 2 := by
          rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
          have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 7 / 10) 5
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hs
          norm_num at hs ⊢; linarith
        have hL := L_ge_of_r_pow_gt (by omega) hrpos hr1 (by norm_num : (0 : ℝ) < 7 / 10) (lt_trans hexp hrn12)
        have hn101 : (101 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have hfrac : (5 / 7 : ℝ) ≤ (1 - Real.exp (-(7 / 10 : ℝ))) / (7 / 10) := by
          rw [le_div_iff₀ (by norm_num)]; linarith
        have : (5 / 7 : ℝ) * (n : ℝ) ≤ LSaddle n r := by
          have := mul_le_mul_of_nonneg_left hfrac (Nat.cast_nonneg n); linarith
        linarith
      have hg23 : (2 / 3 : ℝ) * Xp n 2 r ≤ g := gSaddle_ge_two_thirds_X2 n hrpos.le hr1.le
      have h12 := hfrom_cg (2 / 3) 70 (by norm_num) (by norm_num) hg23 hX0_ge70
        (by norm_num) (by norm_num)
      exact ⟨h12.1, h12.2, hS4w_th_bound⟩

/-- Polar factorization and uniform modulus bounds on `|θ| ≤ θ_0 = (11/20)/L`. -/
private lemma polyP0_polar_and_M_bounds {n : ℕ} {r θ : ℝ} (hn : 101 ≤ n)
    (hr0 : (95183 / 100000 : ℝ) ≤ r) (hr1 : r < 1)
    (hθ : |θ| ≤ (11 / 20 : ℝ) / LSaddle n r) :
    let M := ∏ k ∈ Finset.Icc 2 (n - 1), Real.sqrt (M2Fn (r ^ k) ((k : ℝ) * θ))
    let Ψ := ∑ k ∈ Finset.Icc 2 (n - 1), psiFn (r ^ k) ((k : ℝ) * θ)
    Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (polyP0 n) *
      Complex.exp (-((fSaddle n r : ℂ) * (θ : ℂ) * Complex.I)) =
      (((Polynomial.aeval r (polyP0 n)) * M : ℝ) : ℂ) * Complex.exp ((Ψ : ℂ) * Complex.I) ∧
    0 ≤ M ∧
    Real.exp (-(gSaddle n r / 2) * θ ^ 2) * Real.exp (-((2 / 25 : ℝ) * Xp n 4 r * θ ^ 4)) ≤ M ∧
    M ≤ Real.exp (-(gSaddle n r / 2) * θ ^ 2 + (7 / 100 : ℝ) * Xp n 4 r * θ ^ 4) ∧
    M ≤ Real.exp (-(1 / 4 : ℝ) * gSaddle n r * θ ^ 2) ∧
    |Ψ| ≤ (23 / 100 : ℝ) * Xp n 3 r * |θ| ^ 3 := by
  intro M Ψ
  have hrpos : 0 < r := by linarith
  have hL_pos : 0 < LSaddle n r := by linarith [LSaddle_ge_of_r_ge hn hr0 hr1]
  set θ0 := (11 / 20 : ℝ) / LSaddle n r
  have hθ_sq : θ ^ 2 ≤ θ0 ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg θ) hθ 2; rwa [sq_abs] at this
  have hregion : ∀ k ∈ Finset.Icc 2 (n - 1), r ^ k * ((k : ℝ) * θ) ^ 2 ≤ (11 / 20 : ℝ) ^ 2 := by
    intro k hk; simp only [Finset.mem_Icc] at hk
    have h1 := r_pow_mul_k_sq_le_LSaddle_sq hrpos.le hr1 (by omega : k < n)
    calc r ^ k * ((k : ℝ) * θ) ^ 2
        = (r ^ k * (k : ℝ) ^ 2) * θ ^ 2 := by ring
      _ ≤ (LSaddle n r) ^ 2 * θ0 ^ 2 := mul_le_mul h1 hθ_sq (sq_nonneg θ) (sq_nonneg _)
      _ = (11 / 20 : ℝ) ^ 2 := by dsimp only [θ0]; field_simp [hL_pos.ne']
  have hpolar : Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (polyP0 n) *
        Complex.exp (-((fSaddle n r : ℂ) * (θ : ℂ) * Complex.I)) =
      (((Polynomial.aeval r (polyP0 n)) * M : ℝ) : ℂ) * Complex.exp ((Ψ : ℂ) * Complex.I) := by
    unfold polyP0
    simp only [map_prod, map_add, map_one, map_pow, Polynomial.aeval_X]
    have hterm : ∀ k ∈ Finset.Icc 2 (n - 1),
        (1 : ℂ) + ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ k +
          ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ (2 * k) =
        (((1 + r ^ k + (r ^ k) ^ 2) * Real.sqrt (M2Fn (r ^ k) ((k : ℝ) * θ)) : ℝ) : ℂ) *
          Complex.exp (((psiFn (r ^ k) ((k : ℝ) * θ) + hFn (r ^ k) * ((k : ℝ) * θ) : ℝ) : ℂ) * Complex.I) := by
      intro k hk
      have hq1 : ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ k =
          ((r ^ k : ℝ) : ℂ) * Complex.exp ((((k : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
        rw [mul_pow, ← Complex.exp_nat_mul]; push_cast; congr 2; ring
      have hq2 : ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ (2 * k) =
          ((r ^ k : ℝ) : ℂ) ^ 2 * Complex.exp (2 * (((k : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
        rw [mul_pow, ← Complex.exp_nat_mul]; push_cast
        rw [← pow_mul, mul_comm 2 k]; congr 2; ring
      rw [hq1, hq2]
      exact complex_one_add_add_sq_polar (pow_nonneg hrpos.le k) (pow_le_one₀ hrpos.le hr1.le) (hregion k hk)
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, ← Complex.exp_sum]
    have hcast_prod : ∏ k ∈ Finset.Icc 2 (n - 1),
          (((1 + r ^ k + (r ^ k) ^ 2) * Real.sqrt (M2Fn (r ^ k) ((k : ℝ) * θ)) : ℝ) : ℂ) =
        (((∏ k ∈ Finset.Icc 2 (n - 1), (1 + r ^ k + r ^ (2 * k))) * M : ℝ) : ℂ) := by
      rw [← Complex.ofReal_prod, Finset.prod_mul_distrib]
      congr 1; congr 1
      apply Finset.prod_congr rfl; intro k _; rw [← pow_mul, mul_comm]
    rw [hcast_prod, mul_assoc, ← Complex.exp_add]
    congr 1; congr 1
    dsimp only [Ψ]; unfold fSaddle
    push_cast
    simp only [Finset.sum_mul]
    rw [← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro k _; ring
  have hM_exp : M = Real.exp (∑ k ∈ Finset.Icc 2 (n - 1), (1 / 2 : ℝ) * Real.log (M2Fn (r ^ k) ((k : ℝ) * θ))) := by
    dsimp only [M]; rw [Real.exp_sum]
    apply Finset.prod_congr rfl; intro k hk
    have hM_pos : 0 < M2Fn (r ^ k) ((k : ℝ) * θ) := by
      linarith [M2Fn_ge_63_100 (pow_nonneg hrpos.le k) (pow_le_one₀ hrpos.le hr1.le) (hregion k hk)]
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hM_pos]; congr 1; ring
  have hneg_sum : ∑ k ∈ Finset.Icc 2 (n - 1), (-(1 / 2 : ℝ) * Real.log (M2Fn (r ^ k) ((k : ℝ) * θ))) =
      -(∑ k ∈ Finset.Icc 2 (n - 1), (1 / 2 : ℝ) * Real.log (M2Fn (r ^ k) ((k : ℝ) * θ))) := by
    rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro k _; ring
  have hM_lb : Real.exp (-(gSaddle n r / 2) * θ ^ 2) * Real.exp (-((2 / 25 : ℝ) * Xp n 4 r * θ ^ 4)) ≤ M := by
    rw [hM_exp, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hsum : ∑ k ∈ Finset.Icc 2 (n - 1), (-(1 / 2 : ℝ) * Real.log (M2Fn (r ^ k) ((k : ℝ) * θ))) ≤
        (gSaddle n r / 2) * θ ^ 2 + (2 / 25 : ℝ) * Xp n 4 r * θ ^ 4 := by
      calc ∑ k ∈ Finset.Icc 2 (n - 1), (-(1 / 2 : ℝ) * Real.log (M2Fn (r ^ k) ((k : ℝ) * θ)))
          ≤ ∑ k ∈ Finset.Icc 2 (n - 1),
              ((1 / 2 : ℝ) * ((k : ℝ) ^ 2 * r ^ k * wFn (r ^ k)) * θ ^ 2 +
                (2 / 25 : ℝ) * ((k : ℝ) ^ 4 * r ^ k) * θ ^ 4) := by
            apply Finset.sum_le_sum; intro k hk
            have h := neg_half_log_M2_le (pow_nonneg hrpos.le k) (pow_le_one₀ hrpos.le hr1.le) (hregion k hk)
            linarith
        _ = (gSaddle n r / 2) * θ ^ 2 + (2 / 25 : ℝ) * Xp n 4 r * θ ^ 4 := by
            rw [Finset.sum_add_distrib]; unfold gSaddle Xp
            simp only [Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
            congr 1
            apply Finset.sum_congr rfl; intro k _; ring
    linarith
  have hM_ub1 : M ≤ Real.exp (-(gSaddle n r / 2) * θ ^ 2 + (7 / 100 : ℝ) * Xp n 4 r * θ ^ 4) := by
    rw [hM_exp]
    apply Real.exp_le_exp.mpr
    have hsum : (gSaddle n r / 2) * θ ^ 2 - (7 / 100 : ℝ) * Xp n 4 r * θ ^ 4 ≤
        ∑ k ∈ Finset.Icc 2 (n - 1), (-(1 / 2 : ℝ) * Real.log (M2Fn (r ^ k) ((k : ℝ) * θ))) := by
      calc (gSaddle n r / 2) * θ ^ 2 - (7 / 100 : ℝ) * Xp n 4 r * θ ^ 4
          = ∑ k ∈ Finset.Icc 2 (n - 1),
              ((1 / 2 : ℝ) * ((k : ℝ) ^ 2 * r ^ k * wFn (r ^ k)) * θ ^ 2 -
                (7 / 100 : ℝ) * ((k : ℝ) ^ 4 * r ^ k) * θ ^ 4) := by
            rw [Finset.sum_sub_distrib]; unfold gSaddle Xp
            simp only [Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
            congr 1
            apply Finset.sum_congr rfl; intro k _; ring
        _ ≤ ∑ k ∈ Finset.Icc 2 (n - 1), (-(1 / 2 : ℝ) * Real.log (M2Fn (r ^ k) ((k : ℝ) * θ))) := by
            apply Finset.sum_le_sum; intro k hk
            have h := neg_half_log_M2_ge_tight (pow_nonneg hrpos.le k) (pow_le_one₀ hrpos.le hr1.le) (hregion k hk)
            linarith
    linarith
  have hM_ub2 : M ≤ Real.exp (-(1 / 4 : ℝ) * gSaddle n r * θ ^ 2) := by
    rw [hM_exp]
    apply Real.exp_le_exp.mpr
    have hmom := (moments_over_g_bound hn hr0 hr1).2.2
    have hg_pos : 0 < gSaddle n r := by
      have := gSaddle_ge_two_thirds_X2 n hrpos.le hr1.le
      have hmem : (2 : ℕ) ∈ Finset.Icc 2 (n - 1) := Finset.mem_Icc.mpr (by omega)
      have hX2 : 0 < Xp n 2 r := by
        unfold Xp
        have hle : (2 : ℝ) ^ 2 * r ^ 2 ≤ ∑ k ∈ Finset.Icc 2 (n - 1), (k : ℝ) ^ 2 * r ^ k := by
          simpa using Finset.single_le_sum (f := fun k : ℕ => (k : ℝ) ^ 2 * r ^ k) (fun _ _ => by positivity) hmem
        have : (0 : ℝ) < (2 : ℝ) ^ 2 * r ^ 2 := by positivity
        linarith
      linarith
    set S4w := ∑ k ∈ Finset.Icc 2 (n - 1), (k : ℝ) ^ 4 * r ^ k * wFn (r ^ k)
    have hS4_le : S4w * θ ^ 2 ≤ (52 / 10 : ℝ) * gSaddle n r := by
      have hS4_nn : 0 ≤ S4w := Finset.sum_nonneg fun k _ => by unfold wFn; positivity
      have h1 : S4w * θ ^ 2 ≤ S4w * θ0 ^ 2 := mul_le_mul_of_nonneg_left hθ_sq hS4_nn
      have h2 : S4w * θ0 ^ 2 ≤ (52 / 10 : ℝ) * gSaddle n r := by
        have := (div_le_iff₀ hg_pos).mp hmom; exact this
      linarith
    have hsum : (1 / 4 : ℝ) * gSaddle n r * θ ^ 2 ≤
        ∑ k ∈ Finset.Icc 2 (n - 1), (-(1 / 2 : ℝ) * Real.log (M2Fn (r ^ k) ((k : ℝ) * θ))) := by
      have h1 : ∑ k ∈ Finset.Icc 2 (n - 1), (43 / 50 : ℝ) * r ^ k * wFn (r ^ k) *
            ((2 / 5 : ℝ) * ((k : ℝ) * θ) ^ 2 - (1 / 48 : ℝ) * ((k : ℝ) * θ) ^ 4) ≤
          ∑ k ∈ Finset.Icc 2 (n - 1), (-(1 / 2 : ℝ) * Real.log (M2Fn (r ^ k) ((k : ℝ) * θ))) := by
        apply Finset.sum_le_sum; intro k hk
        have ha := neg_half_log_M2_ge_43_50_s (pow_nonneg hrpos.le k) (pow_le_one₀ hrpos.le hr1.le) (hregion k hk)
        have hb := one_sub_cos_ge_two_fifths_sq_sub ((k : ℝ) * θ)
        have hw : 0 ≤ (43 / 50 : ℝ) * r ^ k * wFn (r ^ k) := by unfold wFn; positivity
        have := mul_le_mul_of_nonneg_left hb hw
        linarith
      have h2 : ∑ k ∈ Finset.Icc 2 (n - 1), (43 / 50 : ℝ) * r ^ k * wFn (r ^ k) *
            ((2 / 5 : ℝ) * ((k : ℝ) * θ) ^ 2 - (1 / 48 : ℝ) * ((k : ℝ) * θ) ^ 4) =
          (43 / 50 : ℝ) * ((2 / 5 : ℝ) * gSaddle n r - (1 / 48 : ℝ) * (S4w * θ ^ 2)) * θ ^ 2 := by
        have hrew : ∀ k ∈ Finset.Icc 2 (n - 1),
            (43 / 50 : ℝ) * r ^ k * wFn (r ^ k) *
              ((2 / 5 : ℝ) * ((k : ℝ) * θ) ^ 2 - (1 / 48 : ℝ) * ((k : ℝ) * θ) ^ 4) =
            (43 / 50 : ℝ) * (2 / 5 : ℝ) * ((k : ℝ) ^ 2 * r ^ k * wFn (r ^ k)) * θ ^ 2 -
            (43 / 50 : ℝ) * (1 / 48 : ℝ) * ((k : ℝ) ^ 4 * r ^ k * wFn (r ^ k)) * θ ^ 4 := fun _ _ => by ring
        rw [Finset.sum_congr rfl hrew, Finset.sum_sub_distrib]
        unfold gSaddle; dsimp only [S4w]
        rw [mul_sub, sub_mul]
        simp only [Finset.mul_sum, Finset.sum_mul]
        congr 1 <;> (apply Finset.sum_congr rfl; intro k _; ring)
      rw [h2] at h1
      have h3 : (1 / 4 : ℝ) * gSaddle n r ≤ (43 / 50 : ℝ) * ((2 / 5 : ℝ) * gSaddle n r - (1 / 48 : ℝ) * (S4w * θ ^ 2)) := by
        linarith
      have h4 := mul_le_mul_of_nonneg_right h3 (sq_nonneg θ)
      linarith
    linarith
  have hPsi : |Ψ| ≤ (23 / 100 : ℝ) * Xp n 3 r * |θ| ^ 3 := by
    calc |Ψ| ≤ ∑ k ∈ Finset.Icc 2 (n - 1), |psiFn (r ^ k) ((k : ℝ) * θ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.Icc 2 (n - 1), (23 / 100 : ℝ) * r ^ k * |(k : ℝ) * θ| ^ 3 :=
          Finset.sum_le_sum fun k hk => abs_psiFn_le (pow_nonneg hrpos.le k) (pow_le_one₀ hrpos.le hr1.le) (hregion k hk)
      _ = (23 / 100 : ℝ) * Xp n 3 r * |θ| ^ 3 := by
          unfold Xp; rw [Finset.mul_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro k _
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]; ring
  exact ⟨hpolar, Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _, hM_lb, hM_ub1, hM_ub2, hPsi⟩

/-- Shared outer tail bound on `[(22/10)/√g, θ_0]`: `∫ M(θ) dθ ≤ (69/1000) * √(2π / g)`. -/
private lemma peak_outer_tail_le {n : ℕ} {r : ℝ} (hn : 101 ≤ n)
    (hr0 : (95183 / 100000 : ℝ) ≤ r) (hr1 : r < 1) :
    let θ0 := (11 / 20 : ℝ) / LSaddle n r
    let g := gSaddle n r
    let c1 := (22 / 10 : ℝ) / Real.sqrt g
    ∫ θ in c1..θ0, (∏ k ∈ Finset.Icc 2 (n - 1), Real.sqrt (M2Fn (r ^ k) ((k : ℝ) * θ))) ≤
      (69 / 1000 : ℝ) * Real.sqrt (2 * Real.pi / g) := by
  intro θ0 g c1
  have hrpos : 0 < r := by linarith
  have hL_pos : 0 < LSaddle n r := by linarith [LSaddle_ge_of_r_ge hn hr0 hr1]
  have hg16 : 16 * (LSaddle n r) ^ 2 ≤ g := sixteen_L_sq_le_gSaddle hn hr0 hr1
  have hg_pos : 0 < g := by nlinarith [sq_pos_of_pos hL_pos]
  have hsqg_pos : 0 < Real.sqrt g := Real.sqrt_pos.mpr hg_pos
  have hc1_le : c1 ≤ θ0 := by
    dsimp only [c1, θ0]
    rw [div_le_div_iff₀ hsqg_pos hL_pos]
    have h1 : 4 * LSaddle n r ≤ Real.sqrt g := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 4 * LSaddle n r)]
      exact Real.sqrt_le_sqrt (by linarith)
    linarith
  have hX4_g2 : Xp n 4 r / g ^ 2 ≤ 371 / 1000 := (moments_over_g_bound hn hr0 hr1).1
  have hB : (7 / 100 : ℝ) * Xp n 4 r ≤ (26 / 1000 : ℝ) * g ^ 2 := by
    have := (div_le_iff₀ (pow_pos hg_pos 2)).mp hX4_g2; nlinarith [sq_nonneg g]
  set Mfn : ℝ → ℝ := fun θ => ∏ k ∈ Finset.Icc 2 (n - 1), Real.sqrt (M2Fn (r ^ k) ((k : ℝ) * θ))
  have hM_cont : Continuous Mfn := by
    dsimp only [Mfn]
    apply continuous_finsetProd; intro k _
    apply Real.continuous_sqrt.comp
    unfold M2Fn
    have hcos : Continuous (fun θ : ℝ => 1 - Real.cos ((k : ℝ) * θ)) :=
      continuous_const.sub (Real.continuous_cos.comp (continuous_const.mul continuous_id))
    exact (continuous_const.sub (continuous_const.mul hcos)).add
      ((continuous_const.mul (hcos.pow 2)).div_const _)
  have hinv_sqg : 1 / Real.sqrt g ≤ (2 / 5 : ℝ) * Real.sqrt (2 * Real.pi / g) := by
    have h2pi_pos : 0 < 2 * Real.pi := by linarith [Real.pi_pos]
    have hrw : Real.sqrt (2 * Real.pi / g) = Real.sqrt (2 * Real.pi) / Real.sqrt g :=
      Real.sqrt_div h2pi_pos.le g
    rw [hrw, show (2 / 5 : ℝ) * (Real.sqrt (2 * Real.pi) / Real.sqrt g) =
        ((2 / 5 : ℝ) * Real.sqrt (2 * Real.pi)) / Real.sqrt g by ring]
    apply div_le_div_of_nonneg_right _ hsqg_pos.le
    have hpi := Real.pi_gt_d4
    have hsq : (1 : ℝ) ≤ ((2 / 5 : ℝ) * Real.sqrt (2 * Real.pi)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt h2pi_pos.le]; linarith
    nlinarith [Real.sqrt_nonneg (2 * Real.pi)]
  -- 4-bin partition `p0 ≤ p1 ≤ p2 ≤ p3 ≤ p4 ≤ θ0` with `p_i = min θ0 (t_i / √g)`
  set p0 := c1
  set p1 := min θ0 ((24 / 10 : ℝ) / Real.sqrt g)
  set p2 := min θ0 ((26 / 10 : ℝ) / Real.sqrt g)
  set p3 := min θ0 ((28 / 10 : ℝ) / Real.sqrt g)
  set p4 := min θ0 ((30 / 10 : ℝ) / Real.sqrt g)
  have hp01 : p0 ≤ p1 := le_min hc1_le (div_le_div_of_nonneg_right (by norm_num) hsqg_pos.le)
  have hp12 : p1 ≤ p2 := min_le_min_left θ0 (div_le_div_of_nonneg_right (by norm_num) hsqg_pos.le)
  have hp23 : p2 ≤ p3 := min_le_min_left θ0 (div_le_div_of_nonneg_right (by norm_num) hsqg_pos.le)
  have hp34 : p3 ≤ p4 := min_le_min_left θ0 (div_le_div_of_nonneg_right (by norm_num) hsqg_pos.le)
  have hp4t : p4 ≤ θ0 := min_le_left _ _
  have hphi_mono : MonotoneOn (fun t : ℝ => (1 / 2 : ℝ) * t ^ 2 - (26 / 1000 : ℝ) * t ^ 4) (Set.Icc 0 3) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 3)
    · exact ((continuous_const.mul (continuous_pow 2)).sub (continuous_const.mul (continuous_pow 4))).continuousOn
    · intro x _
      exact (((hasDerivAt_pow 2 x).const_mul (1 / 2 : ℝ)).sub
        ((hasDerivAt_pow 4 x).const_mul (26 / 1000 : ℝ))).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' := interior_subset hx
      have hd : HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) * t ^ 2 - (26 / 1000 : ℝ) * t ^ 4)
          (x * (1 - (104 / 1000 : ℝ) * x ^ 2)) x := by
        have h1 := ((hasDerivAt_pow 2 x).const_mul (1 / 2 : ℝ)).sub
          ((hasDerivAt_pow 4 x).const_mul (26 / 1000 : ℝ))
        exact h1.congr_deriv (by norm_num; ring)
      rw [hd.deriv]
      have hx2 : x ^ 2 ≤ 9 := by nlinarith [hx'.1, hx'.2]
      exact mul_nonneg hx'.1 (by linarith)
  -- Helper for each width-0.2 bin `[min θ0 (a/√g), min θ0 (b/√g)]`
  have hbin : ∀ a b e_ub : ℝ, 0 ≤ a → a ≤ b → b ≤ 3 → b - a = 2 / 10 →
      Real.exp (-((1 / 2 : ℝ) * a ^ 2 - (26 / 1000 : ℝ) * a ^ 4)) ≤ e_ub →
      0 ≤ e_ub →
      ∫ θ in (min θ0 (a / Real.sqrt g))..(min θ0 (b / Real.sqrt g)), Mfn θ ≤
        ((2 / 10 : ℝ) / Real.sqrt g) * e_ub := by
    intro a b e_ub ha0 hab hb3 hba hexp he0
    set lo := min θ0 (a / Real.sqrt g)
    set hi := min θ0 (b / Real.sqrt g)
    have hlo_le : lo ≤ hi := min_le_min_left θ0 (div_le_div_of_nonneg_right hab hsqg_pos.le)
    by_cases htriv : lo = hi
    · rw [htriv, intervalIntegral.integral_same]; positivity
    · have hlo_lt : lo < hi := lt_of_le_of_ne hlo_le htriv
      have hlo_eq : lo = a / Real.sqrt g := by
        by_contra hne
        have h1 : θ0 ≤ a / Real.sqrt g := by
          rcases min_cases θ0 (a / Real.sqrt g) with ⟨h, _⟩ | ⟨h, _⟩
          · exact le_of_not_gt fun hlt => by dsimp only [lo] at hne; exact hne (min_eq_right hlt.le)
          · exact absurd h hne
        have : lo = θ0 := min_eq_left h1
        have : hi ≤ θ0 := min_le_left _ _
        linarith
      have hlen : hi - lo ≤ (2 / 10 : ℝ) / Real.sqrt g := by
        have hhi_le : hi ≤ b / Real.sqrt g := min_le_right _ _
        rw [hlo_eq]
        have : b / Real.sqrt g - a / Real.sqrt g = (b - a) / Real.sqrt g := by ring
        rw [hba] at this; linarith
      have hpt : ∀ θ ∈ Set.Icc lo hi, Mfn θ ≤ e_ub := by
        intro θ hθ
        have hθ0_le : |θ| ≤ θ0 := by
          have hlo0 : 0 ≤ lo := by rw [hlo_eq]; positivity
          rw [abs_of_nonneg (by linarith [hθ.1])]
          exact le_trans hθ.2 (min_le_left _ _)
        have hM1 := (polyP0_polar_and_M_bounds hn hr0 hr1 hθ0_le).2.2.2.1
        set t := Real.sqrt g * θ
        have ht_ge : a ≤ t := by
          dsimp only [t]; rw [hlo_eq] at hθ
          have := mul_le_mul_of_nonneg_left hθ.1 hsqg_pos.le
          rwa [mul_div_cancel₀ _ hsqg_pos.ne'] at this
        have ht_le : t ≤ 3 := by
          dsimp only [t]
          have hhi_le : hi ≤ b / Real.sqrt g := min_le_right _ _
          have := mul_le_mul_of_nonneg_left (le_trans hθ.2 hhi_le) hsqg_pos.le
          rw [mul_div_cancel₀ _ hsqg_pos.ne'] at this; linarith
        have ht2 : t ^ 2 = g * θ ^ 2 := by dsimp only [t]; rw [mul_pow, Real.sq_sqrt hg_pos.le]
        have ht4 : t ^ 4 = g ^ 2 * θ ^ 4 := by
          have := congrArg (· ^ 2) ht2; ring_nf at this ⊢; linarith
        have hexp1 : -(g / 2) * θ ^ 2 + (7 / 100 : ℝ) * Xp n 4 r * θ ^ 4 ≤
            -((1 / 2 : ℝ) * t ^ 2 - (26 / 1000 : ℝ) * t ^ 4) := by
          have h1 : (7 / 100 : ℝ) * Xp n 4 r * θ ^ 4 ≤ (26 / 1000 : ℝ) * (g ^ 2 * θ ^ 4) := by
            have hm := mul_le_mul_of_nonneg_right hB (by positivity : 0 ≤ θ ^ 4)
            linarith
          rw [ht2, ht4]; linarith
        have hphi_le : (1 / 2 : ℝ) * a ^ 2 - (26 / 1000 : ℝ) * a ^ 4 ≤
            (1 / 2 : ℝ) * t ^ 2 - (26 / 1000 : ℝ) * t ^ 4 :=
          hphi_mono ⟨ha0, by linarith⟩ ⟨by linarith, ht_le⟩ ht_ge
        exact le_trans hM1 (le_trans (Real.exp_le_exp.mpr (by linarith)) hexp)
      have hint := intervalIntegral.integral_mono_on hlo_le
        (hM_cont.intervalIntegrable (μ := MeasureTheory.volume) lo hi)
        intervalIntegrable_const hpt
      rw [intervalIntegral.integral_const, smul_eq_mul] at hint
      exact le_trans hint (mul_le_mul_of_nonneg_right hlen he0)
  have hI01 : ∫ θ in p0..p1, Mfn θ ≤ ((2 / 10 : ℝ) / Real.sqrt g) * (164 / 1000) := by
    have hp0_eq : p0 = min θ0 ((22 / 10 : ℝ) / Real.sqrt g) := (min_eq_right hc1_le).symm
    rw [hp0_eq]
    apply hbin (22 / 10) (24 / 10) (164 / 1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ (by norm_num)
    refine le_trans (Real.exp_le_exp.mpr (show -((1 / 2 : ℝ) * (22 / 10 : ℝ) ^ 2 - (26 / 1000 : ℝ) * (22 / 10 : ℝ) ^ 4) ≤ -(181 / 100 : ℝ) by norm_num)) ?_
    apply exp_neg_le_of_le_exp (by norm_num)
    have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 181 / 100) 9
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hs
    norm_num at hs ⊢; linarith
  have hI12 : ∫ θ in p1..p2, Mfn θ ≤ ((2 / 10 : ℝ) / Real.sqrt g) * (134 / 1000) := by
    apply hbin (24 / 10) (26 / 10) (134 / 1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ (by norm_num)
    refine le_trans (Real.exp_le_exp.mpr (show -((1 / 2 : ℝ) * (24 / 10 : ℝ) ^ 2 - (26 / 1000 : ℝ) * (24 / 10 : ℝ) ^ 4) ≤ -(201 / 100 : ℝ) by norm_num)) ?_
    apply exp_neg_le_of_le_exp (by norm_num)
    have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 201 / 100) 10
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hs
    norm_num at hs ⊢; linarith
  have hI23 : ∫ θ in p2..p3, Mfn θ ≤ ((2 / 10 : ℝ) / Real.sqrt g) * (112 / 1000) := by
    apply hbin (26 / 10) (28 / 10) (112 / 1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ (by norm_num)
    refine le_trans (Real.exp_le_exp.mpr (show -((1 / 2 : ℝ) * (26 / 10 : ℝ) ^ 2 - (26 / 1000 : ℝ) * (26 / 10 : ℝ) ^ 4) ≤ -(219 / 100 : ℝ) by norm_num)) ?_
    apply exp_neg_le_of_le_exp (by norm_num)
    have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 219 / 100) 10
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hs
    norm_num at hs ⊢; linarith
  have hI34 : ∫ θ in p3..p4, Mfn θ ≤ ((2 / 10 : ℝ) / Real.sqrt g) * (99 / 1000) := by
    apply hbin (28 / 10) (30 / 10) (99 / 1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ (by norm_num)
    refine le_trans (Real.exp_le_exp.mpr (show -((1 / 2 : ℝ) * (28 / 10 : ℝ) ^ 2 - (26 / 1000 : ℝ) * (28 / 10 : ℝ) ^ 4) ≤ -(232 / 100 : ℝ) by norm_num)) ?_
    apply exp_neg_le_of_le_exp (by norm_num)
    have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 232 / 100) 10
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hs
    norm_num at hs ⊢; linarith
  have hI4t : ∫ θ in p4..θ0, Mfn θ ≤ ((2 / 3 : ℝ) / Real.sqrt g) * (106 / 1000) := by
    by_cases htriv : p4 = θ0
    · rw [htriv, intervalIntegral.integral_same]; positivity
    · have hp4_eq : p4 = (30 / 10 : ℝ) / Real.sqrt g := by
        rcases min_cases θ0 ((30 / 10 : ℝ) / Real.sqrt g) with ⟨h, _⟩ | ⟨h, _⟩
        · exact absurd h htriv
        · exact h
      have hp4_pos : 0 < p4 := by rw [hp4_eq]; positivity
      have hpt : ∀ θ ∈ Set.Icc p4 θ0, Mfn θ ≤ Real.exp (-((g / 2) / 2) * θ ^ 2) := by
        intro θ hθ
        have hθ0_le : |θ| ≤ θ0 := by rw [abs_of_nonneg (by linarith [hθ.1])]; exact hθ.2
        have h := (polyP0_polar_and_M_bounds hn hr0 hr1 hθ0_le).2.2.2.2.1
        have heq : -((g / 2) / 2) * θ ^ 2 = -(1 / 4 : ℝ) * g * θ ^ 2 := by ring
        rw [heq]; exact h
      have hcont_e : Continuous (fun θ : ℝ => Real.exp (-((g / 2) / 2) * θ ^ 2)) :=
        Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))
      have hint1 := intervalIntegral.integral_mono_on hp4t
        (hM_cont.intervalIntegrable (μ := MeasureTheory.volume) p4 θ0)
        (hcont_e.intervalIntegrable (μ := MeasureTheory.volume) p4 θ0) hpt
      have hint2 : ∫ θ in p4..θ0, Real.exp (-((g / 2) / 2) * θ ^ 2) ≤
          ∫ θ in Set.Ioi p4, Real.exp (-((g / 2) / 2) * θ ^ 2) := by
        rw [intervalIntegral.integral_of_le hp4t]
        apply MeasureTheory.setIntegral_mono_set
        · exact (integrable_exp_neg_mul_sq (by linarith : 0 < (g / 2) / 2)).integrableOn
        · exact Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le
        · exact Filter.Eventually.of_forall fun x hx => hx.1
      have htail := gaussian_tail_le (g := g / 2) (a := p4) (by linarith) hp4_pos
      have heval : (1 / ((g / 2) * p4)) * Real.exp (-((g / 2) / 2) * p4 ^ 2) =
          ((2 / 3 : ℝ) / Real.sqrt g) * Real.exp (-(9 / 4 : ℝ)) := by
        rw [hp4_eq, div_pow, Real.sq_sqrt hg_pos.le]
        have h1 : -((g / 2) / 2) * ((30 / 10 : ℝ) ^ 2 / g) = -(9 / 4 : ℝ) := by
          field_simp [hg_pos.ne']; norm_num
        have h2 : 1 / ((g / 2) * ((30 / 10 : ℝ) / Real.sqrt g)) = (2 / 3 : ℝ) / Real.sqrt g := by
          have hd : (g / 2) * ((30 / 10 : ℝ) / Real.sqrt g) = (3 / 2 : ℝ) * Real.sqrt g := by
            have hsq := Real.mul_self_sqrt hg_pos.le
            field_simp [hsqg_pos.ne']
            linarith
          rw [hd]; field_simp [hsqg_pos.ne']
        rw [h1, h2]
      have hexp225 : Real.exp (-(9 / 4 : ℝ)) ≤ 106 / 1000 := by
        apply exp_neg_le_of_le_exp (by norm_num)
        have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 4) 10
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hs
        norm_num at hs ⊢; linarith
      have h3 : ((2 / 3 : ℝ) / Real.sqrt g) * Real.exp (-(9 / 4 : ℝ)) ≤
          ((2 / 3 : ℝ) / Real.sqrt g) * (106 / 1000) :=
        mul_le_mul_of_nonneg_left hexp225 (by positivity)
      linarith
  have hsplit : ∫ θ in p0..θ0, Mfn θ =
      (∫ θ in p0..p1, Mfn θ) + (∫ θ in p1..p2, Mfn θ) + (∫ θ in p2..p3, Mfn θ) +
      (∫ θ in p3..p4, Mfn θ) + (∫ θ in p4..θ0, Mfn θ) := by
    have h1 := (intervalIntegral.integral_add_adjacent_intervals
      (hM_cont.intervalIntegrable (μ := MeasureTheory.volume) p0 p1)
      (hM_cont.intervalIntegrable (μ := MeasureTheory.volume) p1 p2)).symm
    have h2 := (intervalIntegral.integral_add_adjacent_intervals
      (hM_cont.intervalIntegrable (μ := MeasureTheory.volume) p0 p2)
      (hM_cont.intervalIntegrable (μ := MeasureTheory.volume) p2 p3)).symm
    have h3 := (intervalIntegral.integral_add_adjacent_intervals
      (hM_cont.intervalIntegrable (μ := MeasureTheory.volume) p0 p3)
      (hM_cont.intervalIntegrable (μ := MeasureTheory.volume) p3 p4)).symm
    have h4 := (intervalIntegral.integral_add_adjacent_intervals
      (hM_cont.intervalIntegrable (μ := MeasureTheory.volume) p0 p4)
      (hM_cont.intervalIntegrable (μ := MeasureTheory.volume) p4 θ0)).symm
    linarith
  have htot : ∫ θ in p0..θ0, Mfn θ ≤ (1725 / 10000 : ℝ) * (1 / Real.sqrt g) := by
    rw [hsplit]
    have hsum : ((2 / 10 : ℝ) / Real.sqrt g) * (164 / 1000) + ((2 / 10 : ℝ) / Real.sqrt g) * (134 / 1000) +
        ((2 / 10 : ℝ) / Real.sqrt g) * (112 / 1000) + ((2 / 10 : ℝ) / Real.sqrt g) * (99 / 1000) +
        ((2 / 3 : ℝ) / Real.sqrt g) * (106 / 1000) =
        (5174 / 30000 : ℝ) * (1 / Real.sqrt g) := by ring
    have hpos_inv : 0 < 1 / Real.sqrt g := one_div_pos.mpr hsqg_pos
    linarith
  nlinarith

private lemma gaussian_center_ge {g a : ℝ} (hg : 0 < g) (ha : 0 < a) :
    Real.sqrt (2 * Real.pi / g) - 2 * ((1 / (g * a)) * Real.exp (-(g / 2) * a ^ 2)) ≤
      ∫ x in (-a)..a, Real.exp (-(g / 2) * x ^ 2) := by
  set f : ℝ → ℝ := fun x => Real.exp (-(g / 2) * x ^ 2)
  have hf_cont : Continuous f := Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))
  have hf_int : MeasureTheory.Integrable f := integrable_exp_neg_mul_sq (by linarith : 0 < g / 2)
  have hbound : ∀ M : ℝ, a ≤ M →
      ∫ x in (-M)..M, f x ≤ (∫ x in (-a)..a, f x) + 2 * ((1 / (g * a)) * Real.exp (-(g / 2) * a ^ 2)) := by
    intro M hM
    have hsplit : ∫ x in (-M)..M, f x =
        (∫ x in (-M)..(-a), f x) + (∫ x in (-a)..a, f x) + (∫ x in a..M, f x) := by
      have h1 := (intervalIntegral.integral_add_adjacent_intervals
        (hf_cont.intervalIntegrable (μ := MeasureTheory.volume) (-M) (-a))
        (hf_cont.intervalIntegrable (μ := MeasureTheory.volume) (-a) a)).symm
      have h2 := (intervalIntegral.integral_add_adjacent_intervals
        (hf_cont.intervalIntegrable (μ := MeasureTheory.volume) (-M) a)
        (hf_cont.intervalIntegrable (μ := MeasureTheory.volume) a M)).symm
      linarith
    have heven : ∫ x in (-M)..(-a), f x = ∫ x in a..M, f x := by
      have h := intervalIntegral.integral_comp_neg f (a := -M) (b := -a)
      have hfev : ∀ x : ℝ, f (-x) = f x := fun x => by dsimp only [f]; rw [neg_sq]
      simp only [neg_neg, hfev] at h; exact h
    have htail_M : ∫ x in a..M, f x ≤ (1 / (g * a)) * Real.exp (-(g / 2) * a ^ 2) := by
      rw [intervalIntegral.integral_of_le hM]
      have hsub : ∫ x in Set.Ioc a M, f x ≤ ∫ x in Set.Ioi a, f x :=
        MeasureTheory.setIntegral_mono_set hf_int.integrableOn
          (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
          (Filter.Eventually.of_forall fun _ hx => hx.1)
      exact le_trans hsub (gaussian_tail_le hg ha)
    linarith
  have htend : Filter.Tendsto (fun M : ℝ => ∫ x in (-M)..M, f x) Filter.atTop (nhds (∫ x : ℝ, f x)) :=
    MeasureTheory.intervalIntegral_tendsto_integral hf_int Filter.tendsto_neg_atTop_atBot Filter.tendsto_id
  have hlim : ∫ x : ℝ, f x ≤ (∫ x in (-a)..a, f x) + 2 * ((1 / (g * a)) * Real.exp (-(g / 2) * a ^ 2)) :=
    le_of_tendsto htend (Filter.eventually_atTop.mpr ⟨a, hbound⟩)
  rw [show ∫ x : ℝ, f x = Real.sqrt (2 * Real.pi / g) from gaussian_integral_full hg] at hlim
  linarith

private lemma exp_neg_242_100_le : Real.exp (-(242 / 100 : ℝ)) ≤ 89 / 1000 := by
  apply exp_neg_le_of_le_exp (by norm_num)
  have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 242 / 100) 11
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hs
  norm_num at hs ⊢; linarith

/-- **Section 4D Main Theorem 1 (Primary Peak `ε_0`)**:
    For ALL `n ≥ 101` and `95183/100000 ≤ r < 1`, setting `θ_0 = (11/20) / L`:
    `∫_{-θ_0}^{θ_0} Re(P_{n,0}(r e^{iθ}) e^{-i f_n(r) θ}) dθ ≥ (58 / 100) * P_{n,0}(r) * √(2π / g_n(r))`.
    (i.e., `ε_0 ≤ 42 / 100` uniformly across ALL `(n, r)`!) -/
theorem primary_peak_lower_bound {n : ℕ} {r : ℝ} (hn : 101 ≤ n)
    (hr0 : (95183 / 100000 : ℝ) ≤ r) (hr1 : r < 1) :
    let θ0 := (11 / 20 : ℝ) / LSaddle n r
    (58 / 100 : ℝ) * Polynomial.aeval r (polyP0 n) * Real.sqrt (2 * Real.pi / gSaddle n r) ≤
      ∫ θ in (-θ0)..θ0,
        (Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (polyP0 n) *
          Complex.exp (-((fSaddle n r : ℂ) * (θ : ℂ) * Complex.I))).re := by
  intro θ0
  have hrpos : 0 < r := by linarith
  have hL_pos : 0 < LSaddle n r := by linarith [LSaddle_ge_of_r_ge hn hr0 hr1]
  have hθ0_pos : 0 < θ0 := div_pos (by norm_num) hL_pos
  have hP0_pos : 0 < Polynomial.aeval r (polyP0 n) := by
    unfold polyP0
    simp only [map_prod, map_add, map_one, map_pow, Polynomial.aeval_X]
    apply Finset.prod_pos; intro k _
    positivity
  set g := gSaddle n r
  have hg16 : 16 * (LSaddle n r) ^ 2 ≤ g := sixteen_L_sq_le_gSaddle hn hr0 hr1
  have hg_pos : 0 < g := by nlinarith [sq_pos_of_pos hL_pos]
  have hsqg_pos : 0 < Real.sqrt g := Real.sqrt_pos.mpr hg_pos
  set c1 := (22 / 10 : ℝ) / Real.sqrt g
  have hc1_pos : 0 < c1 := div_pos (by norm_num) hsqg_pos
  have hc1_le : c1 ≤ θ0 := by
    dsimp only [c1, θ0]
    rw [div_le_div_iff₀ hsqg_pos hL_pos]
    have h1 : 4 * LSaddle n r ≤ Real.sqrt g := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 4 * LSaddle n r)]
      exact Real.sqrt_le_sqrt (by linarith)
    linarith
  have hmom := moments_over_g_bound hn hr0 hr1
  have hX4_g2 : Xp n 4 r / g ^ 2 ≤ 371 / 1000 := hmom.1
  have hX3_g3 : (Xp n 3 r) ^ 2 / g ^ 3 ≤ 397 / 1000 := hmom.2.1
  set F : ℝ → ℝ := fun θ =>
    (Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (polyP0 n) *
      Complex.exp (-((fSaddle n r : ℂ) * (θ : ℂ) * Complex.I))).re
  set Mfn : ℝ → ℝ := fun θ => ∏ k ∈ Finset.Icc 2 (n - 1), Real.sqrt (M2Fn (r ^ k) ((k : ℝ) * θ))
  have hF_cont : Continuous F := by
    dsimp only [F]
    have h1 : Continuous (fun θ : ℝ => (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) :=
      continuous_const.mul (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))
    have h2 : Continuous (fun θ : ℝ => Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (polyP0 n)) :=
      (Polynomial.continuous_aeval (polyP0 n)).comp h1
    have h3 : Continuous (fun θ : ℝ => Complex.exp (-((fSaddle n r : ℂ) * (θ : ℂ) * Complex.I))) :=
      Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal |>.mul continuous_const).neg)
    exact Complex.continuous_re.comp (h2.mul h3)
  have hM_cont : Continuous Mfn := by
    dsimp only [Mfn]
    apply continuous_finsetProd; intro k _
    apply Real.continuous_sqrt.comp; unfold M2Fn
    have hcos : Continuous (fun θ : ℝ => 1 - Real.cos ((k : ℝ) * θ)) :=
      continuous_const.sub (Real.continuous_cos.comp (continuous_const.mul continuous_id))
    exact (continuous_const.sub (continuous_const.mul hcos)).add
      ((continuous_const.mul (hcos.pow 2)).div_const _)
  have hM_even : ∀ θ : ℝ, Mfn (-θ) = Mfn θ := by
    intro θ; dsimp only [Mfn]
    apply Finset.prod_congr rfl; intro k _
    congr 1; unfold M2Fn; rw [mul_neg, Real.cos_neg]
  -- Split `[-θ0, θ0]` into `[-θ0, -c1]`, `[-c1, c1]`, `[c1, θ0]`
  have hsplit : ∫ θ in (-θ0)..θ0, F θ =
      (∫ θ in (-θ0)..(-c1), F θ) + (∫ θ in (-c1)..c1, F θ) + (∫ θ in c1..θ0, F θ) := by
    have h1 := (intervalIntegral.integral_add_adjacent_intervals
      (hF_cont.intervalIntegrable (μ := MeasureTheory.volume) (-θ0) (-c1))
      (hF_cont.intervalIntegrable (μ := MeasureTheory.volume) (-c1) c1)).symm
    have h2 := (intervalIntegral.integral_add_adjacent_intervals
      (hF_cont.intervalIntegrable (μ := MeasureTheory.volume) (-θ0) c1)
      (hF_cont.intervalIntegrable (μ := MeasureTheory.volume) c1 θ0)).symm
    linarith
  -- Part 1: Outer intervals `F θ ≥ -P0(r) * Mfn θ`
  have hF_ge_neg : ∀ θ ∈ Set.Icc (-θ0) θ0, -(Polynomial.aeval r (polyP0 n) * Mfn θ) ≤ F θ := by
    intro θ hθ
    have hpol := polyP0_polar_and_M_bounds hn hr0 hr1 (abs_le.mpr hθ)
    dsimp only [F]; rw [hpol.1, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    have hcos := Real.neg_one_le_cos (∑ k ∈ Finset.Icc 2 (n - 1), psiFn (r ^ k) ((k : ℝ) * θ))
    have hnn : 0 ≤ Polynomial.aeval r (polyP0 n) * Mfn θ := mul_nonneg hP0_pos.le hpol.2.1
    nlinarith
  have hneg_cont : Continuous (fun θ : ℝ => -(Polynomial.aeval r (polyP0 n) * Mfn θ)) :=
    (hM_cont.const_mul (Polynomial.aeval r (polyP0 n))).neg
  have houter_pos : -(Polynomial.aeval r (polyP0 n) * ((69 / 1000 : ℝ) * Real.sqrt (2 * Real.pi / g))) ≤
      ∫ θ in c1..θ0, F θ := by
    have h1 := intervalIntegral.integral_mono_on hc1_le
      (hneg_cont.intervalIntegrable (μ := MeasureTheory.volume) c1 θ0)
      (hF_cont.intervalIntegrable (μ := MeasureTheory.volume) c1 θ0) (fun θ hθ => hF_ge_neg θ ⟨by linarith [hθ.1], hθ.2⟩)
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul] at h1
    have htail : ∫ θ in c1..θ0, Mfn θ ≤ (69 / 1000 : ℝ) * Real.sqrt (2 * Real.pi / g) :=
      peak_outer_tail_le hn hr0 hr1
    nlinarith only [h1, htail, hP0_pos]
  have houter_neg : -(Polynomial.aeval r (polyP0 n) * ((69 / 1000 : ℝ) * Real.sqrt (2 * Real.pi / g))) ≤
      ∫ θ in (-θ0)..(-c1), F θ := by
    have h1 := intervalIntegral.integral_mono_on (by linarith : -θ0 ≤ -c1)
      (hneg_cont.intervalIntegrable (μ := MeasureTheory.volume) (-θ0) (-c1))
      (hF_cont.intervalIntegrable (μ := MeasureTheory.volume) (-θ0) (-c1))
      (fun θ hθ => hF_ge_neg θ ⟨hθ.1, by linarith [hθ.2]⟩)
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul] at h1
    have heven : ∫ θ in (-θ0)..(-c1), Mfn θ = ∫ θ in c1..θ0, Mfn θ := by
      have h := intervalIntegral.integral_comp_neg Mfn (a := -θ0) (b := -c1)
      simp only [neg_neg, hM_even] at h; exact h
    rw [heven] at h1
    have htail : ∫ θ in c1..θ0, Mfn θ ≤ (69 / 1000 : ℝ) * Real.sqrt (2 * Real.pi / g) :=
      peak_outer_tail_le hn hr0 hr1
    nlinarith only [h1, htail, hP0_pos]
  -- Part 2: Inner interval `[-c1, c1]`, where `|Ψ| ≤ π/2`, so `cos Ψ ≥ 0` AND `cos Ψ ≥ 1 - Ψ^2/2`!
  have hinner_pt : ∀ θ ∈ Set.Icc (-c1) c1,
      Polynomial.aeval r (polyP0 n) *
        (Real.exp (-(g / 2) * θ ^ 2) *
          (1 - (2 / 25 : ℝ) * Xp n 4 r * θ ^ 4 - (1 / 2 : ℝ) * (23 / 100 : ℝ) ^ 2 * (Xp n 3 r) ^ 2 * θ ^ 6)) ≤
        F θ := by
    intro θ hθ
    have hθ_abs : |θ| ≤ c1 := abs_le.mpr hθ
    have hpol := polyP0_polar_and_M_bounds hn hr0 hr1 (le_trans hθ_abs hc1_le)
    dsimp only [F]; rw [hpol.1, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    conv_rhs => rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hP0_pos.le
    set Ψ := ∑ k ∈ Finset.Icc 2 (n - 1), psiFn (r ^ k) ((k : ℝ) * θ)
    have hPsi_le : |Ψ| ≤ (23 / 100 : ℝ) * Xp n 3 r * |θ| ^ 3 := hpol.2.2.2.2.2
    have hPsi_pi2 : |Ψ| ≤ Real.pi / 2 := by
      have hsq : |Ψ| ^ 2 ≤ ((23 / 100 : ℝ) * Xp n 3 r * |θ| ^ 3) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg Ψ) hPsi_le 2
      have hpow6 : (|θ| ^ 3) ^ 2 ≤ c1 ^ 6 := by
        rw [← pow_mul]
        exact pow_le_pow_left₀ (abs_nonneg θ) hθ_abs 6
      have hc16 : c1 ^ 6 = (22 / 10 : ℝ) ^ 6 / g ^ 3 := by
        dsimp only [c1]; rw [div_pow]
        congr 1
        rw [show (6 : ℕ) = 2 * 3 by norm_num, pow_mul, Real.sq_sqrt hg_pos.le]
      have hX3_le : (Xp n 3 r) ^ 2 ≤ (397 / 1000 : ℝ) * g ^ 3 :=
        (div_le_iff₀ (pow_pos hg_pos 3)).mp hX3_g3
      have hprod : |Ψ| ^ 2 ≤ (23 / 100 : ℝ) ^ 2 * (397 / 1000 : ℝ) * (22 / 10 : ℝ) ^ 6 := by
        have h1 : ((23 / 100 : ℝ) * Xp n 3 r * |θ| ^ 3) ^ 2 =
            (23 / 100 : ℝ) ^ 2 * (Xp n 3 r) ^ 2 * (|θ| ^ 3) ^ 2 := by ring
        rw [h1] at hsq
        have h2 : (Xp n 3 r) ^ 2 * (|θ| ^ 3) ^ 2 ≤ ((397 / 1000 : ℝ) * g ^ 3) * ((22 / 10 : ℝ) ^ 6 / g ^ 3) :=
          mul_le_mul hX3_le (by rwa [← hc16]) (by positivity) (by positivity)
        have h3 : ((397 / 1000 : ℝ) * g ^ 3) * ((22 / 10 : ℝ) ^ 6 / g ^ 3) =
            (397 / 1000 : ℝ) * (22 / 10 : ℝ) ^ 6 := by field_simp [(pow_pos hg_pos 3).ne']
        rw [h3] at h2
        nlinarith
      have hpi := Real.pi_gt_d4
      nlinarith [abs_nonneg Ψ]
    have hcos_nn : 0 ≤ Real.cos Ψ := by
      have hmem : Ψ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := abs_le.mp hPsi_pi2
      exact Real.cos_nonneg_of_mem_Icc hmem
    set a := (2 / 25 : ℝ) * Xp n 4 r * θ ^ 4
    set b := (1 / 2 : ℝ) * (23 / 100 : ℝ) ^ 2 * (Xp n 3 r) ^ 2 * θ ^ 6
    have ha_nn : 0 ≤ a := by
      have hX4_nn : 0 ≤ Xp n 4 r := by unfold Xp; exact Finset.sum_nonneg fun k _ => by positivity
      dsimp only [a]; positivity
    have hb_nn : 0 ≤ b := by positivity
    have hcos_lb : 1 - b ≤ Real.cos Ψ := by
      have h1 := one_sub_cos_le_half_sq Ψ
      have h2 := pow_le_pow_left₀ (abs_nonneg Ψ) hPsi_le 2
      rw [sq_abs] at h2
      have hpow6 : (|θ| ^ 3) ^ 2 = θ ^ 6 := by
        rw [← pow_mul, show (3 * 2 : ℕ) = 2 * 3 by norm_num, pow_mul, sq_abs]; ring
      rw [mul_pow, mul_pow, hpow6] at h2
      dsimp only [b]; linarith
    by_cases h1mb : 0 ≤ 1 - b
    · have hexp_ge : 1 - a ≤ Real.exp (-a) := by have := Real.add_one_le_exp (-a); linarith
      have h1 := mul_le_mul hpol.2.2.1 hcos_lb h1mb hpol.2.1
      have h2 : 1 - a - b ≤ Real.exp (-a) * (1 - b) := by nlinarith [mul_nonneg ha_nn hb_nn]
      have h3 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (-(g / 2) * θ ^ 2)).le
      linarith
    · -- `1 - b < 0`, so `1 - a - b < 0`, while `Mfn θ * cos Ψ ≥ 0`!!
      have hMcos_nn : 0 ≤ Mfn θ * Real.cos Ψ := mul_nonneg hpol.2.1 hcos_nn
      have hneg : Real.exp (-(g / 2) * θ ^ 2) * (1 - a - b) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
      linarith
  -- Integrate `hinner_pt` over `[-c1, c1]`!
  have hinner_int : Polynomial.aeval r (polyP0 n) * ((718 / 1000 : ℝ) * Real.sqrt (2 * Real.pi / g)) ≤
      ∫ θ in (-c1)..c1, F θ := by
    set A := (2 / 25 : ℝ) * Xp n 4 r
    set B := (1 / 2 : ℝ) * (23 / 100 : ℝ) ^ 2 * (Xp n 3 r) ^ 2
    have hA_nn : 0 ≤ A := by
      have hX4_nn : 0 ≤ Xp n 4 r := by unfold Xp; exact Finset.sum_nonneg fun k _ => by positivity
      dsimp only [A]; positivity
    have hB_nn : 0 ≤ B := by positivity
    have hcont_g : Continuous (fun θ : ℝ => Real.exp (-(g / 2) * θ ^ 2)) :=
      Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))
    have hcont_lhs : Continuous (fun θ : ℝ => Polynomial.aeval r (polyP0 n) *
        (Real.exp (-(g / 2) * θ ^ 2) * (1 - A * θ ^ 4 - B * θ ^ 6))) :=
      continuous_const.mul (hcont_g.mul ((continuous_const.sub (continuous_const.mul (continuous_pow 4))).sub
        (continuous_const.mul (continuous_pow 6))))
    have hmono := intervalIntegral.integral_mono_on (by linarith : -c1 ≤ c1)
      (hcont_lhs.intervalIntegrable (μ := MeasureTheory.volume) (-c1) c1)
      (hF_cont.intervalIntegrable (μ := MeasureTheory.volume) (-c1) c1) hinner_pt
    have hrew_fn : (fun θ : ℝ => Polynomial.aeval r (polyP0 n) *
        (Real.exp (-(g / 2) * θ ^ 2) * (1 - A * θ ^ 4 - B * θ ^ 6))) =
        (fun θ : ℝ => Polynomial.aeval r (polyP0 n) *
          (Real.exp (-(g / 2) * θ ^ 2) - A * (θ ^ 4 * Real.exp (-(g / 2) * θ ^ 2)) -
            B * (θ ^ 6 * Real.exp (-(g / 2) * θ ^ 2)))) := by ext θ; ring
    rw [hrew_fn, intervalIntegral.integral_const_mul] at hmono
    have hi0 : IntervalIntegrable (fun θ : ℝ => Real.exp (-(g / 2) * θ ^ 2)) MeasureTheory.volume (-c1) c1 :=
      hcont_g.intervalIntegrable (-c1) c1
    have hi4 : IntervalIntegrable (fun θ : ℝ => A * (θ ^ 4 * Real.exp (-(g / 2) * θ ^ 2))) MeasureTheory.volume (-c1) c1 :=
      (continuous_const.mul ((continuous_pow 4).mul hcont_g)).intervalIntegrable (-c1) c1
    have hi6 : IntervalIntegrable (fun θ : ℝ => B * (θ ^ 6 * Real.exp (-(g / 2) * θ ^ 2))) MeasureTheory.volume (-c1) c1 :=
      (continuous_const.mul ((continuous_pow 6).mul hcont_g)).intervalIntegrable (-c1) c1
    rw [intervalIntegral.integral_sub (hi0.sub hi4) hi6, intervalIntegral.integral_sub hi0 hi4,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
    -- Upper bound `∫_{-c1}^{c1} θ^4 exp` by full `gaussian_moment4` and `∫_{-c1}^{c1} θ^6 exp` by `gaussian_moment6`
    have hle_full : ∀ k : ℕ, Even k →
        ∫ θ in (-c1)..c1, θ ^ k * Real.exp (-(g / 2) * θ ^ 2) ≤
          ∫ θ : ℝ, θ ^ k * Real.exp (-(g / 2) * θ ^ 2) := by
      intro k hk
      rw [intervalIntegral.integral_of_le (by linarith : -c1 ≤ c1)]
      exact MeasureTheory.setIntegral_le_integral (integrable_pow_mul_gaussian hg_pos k)
        (Filter.Eventually.of_forall fun x => mul_nonneg (hk.pow_nonneg x) (Real.exp_pos _).le)
    have h4_ub := le_trans (hle_full 4 (by decide)) (le_of_eq (gaussian_moment4 hg_pos))
    have h6_ub := le_trans (hle_full 6 (by decide)) (le_of_eq (gaussian_moment6 hg_pos))
    -- Lower bound `∫_{-c1}^{c1} exp(-(g/2)*θ^2) ≥ √(2π/g) - 2 * (1/(g*c1)) * exp(-(g/2)*c1^2)`
    have h0_lb : (1 - 33 / 1000 : ℝ) * Real.sqrt (2 * Real.pi / g) ≤
        ∫ θ in (-c1)..c1, Real.exp (-(g / 2) * θ ^ 2) := by
      have hcen := gaussian_center_ge hg_pos hc1_pos
      have heval : (1 / (g * c1)) * Real.exp (-(g / 2) * c1 ^ 2) =
          ((10 / 22 : ℝ) / Real.sqrt g) * Real.exp (-(242 / 100 : ℝ)) := by
        dsimp only [c1]
        rw [div_pow, Real.sq_sqrt hg_pos.le]
        have h1 : -(g / 2) * ((22 / 10 : ℝ) ^ 2 / g) = -(242 / 100 : ℝ) := by
          field_simp [hg_pos.ne']; norm_num
        have h2 : 1 / (g * ((22 / 10 : ℝ) / Real.sqrt g)) = (10 / 22 : ℝ) / Real.sqrt g := by
          have hd : g * ((22 / 10 : ℝ) / Real.sqrt g) = (22 / 10 : ℝ) * Real.sqrt g := by
            have hsq := Real.mul_self_sqrt hg_pos.le
            field_simp [hsqg_pos.ne']
            linarith
          rw [hd]; field_simp [hsqg_pos.ne']
        rw [h1, h2]
      have hexp242 := exp_neg_242_100_le
      have hinv_sqg : 1 / Real.sqrt g ≤ (2 / 5 : ℝ) * Real.sqrt (2 * Real.pi / g) := by
        have h2pi_pos : 0 < 2 * Real.pi := by linarith [Real.pi_pos]
        rw [Real.sqrt_div h2pi_pos.le g,
            show (2 / 5 : ℝ) * (Real.sqrt (2 * Real.pi) / Real.sqrt g) =
              ((2 / 5 : ℝ) * Real.sqrt (2 * Real.pi)) / Real.sqrt g by ring]
        apply div_le_div_of_nonneg_right _ hsqg_pos.le
        have hpi := Real.pi_gt_d4
        have hsq : (1 : ℝ) ≤ ((2 / 5 : ℝ) * Real.sqrt (2 * Real.pi)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt h2pi_pos.le]; linarith only [hpi]
        nlinarith only [hsq, Real.sqrt_nonneg (2 * Real.pi)]
      have htail_num : 2 * ((1 / (g * c1)) * Real.exp (-(g / 2) * c1 ^ 2)) ≤
          (33 / 1000 : ℝ) * Real.sqrt (2 * Real.pi / g) := by
        have h1 : (1 / (g * c1)) * Real.exp (-(g / 2) * c1 ^ 2) ≤
            (89 / 2200 : ℝ) * (1 / Real.sqrt g) := by
          rw [heval]
          have h2 := mul_le_mul_of_nonneg_left hexp242 (by positivity : 0 ≤ (10 / 22 : ℝ) / Real.sqrt g)
          have h2' : (10 / 22 : ℝ) / Real.sqrt g * (89 / 1000 : ℝ) =
              (89 / 2200 : ℝ) * (1 / Real.sqrt g) := by ring
          linarith only [h2, h2']
        linarith only [h1, hinv_sqg, Real.sqrt_nonneg (2 * Real.pi / g)]
      linarith only [hcen, htail_num]
    have hA_term : A * (3 / g ^ 2) ≤ 90 / 1000 := by
      dsimp only [A]
      have : (2 / 25 : ℝ) * Xp n 4 r * (3 / g ^ 2) = (6 / 25 : ℝ) * (Xp n 4 r / g ^ 2) := by ring
      linarith
    have hB_term : B * (15 / g ^ 3) ≤ 158 / 1000 := by
      dsimp only [B]
      have : (1 / 2 : ℝ) * (23 / 100 : ℝ) ^ 2 * (Xp n 3 r) ^ 2 * (15 / g ^ 3) =
          (15 / 2 : ℝ) * (23 / 100 : ℝ) ^ 2 * ((Xp n 3 r) ^ 2 / g ^ 3) := by ring
      linarith
    have hsq_pos : 0 ≤ Real.sqrt (2 * Real.pi / g) := Real.sqrt_nonneg _
    have hcomb : (718 / 1000 : ℝ) * Real.sqrt (2 * Real.pi / g) ≤
        (∫ θ in (-c1)..c1, Real.exp (-(g / 2) * θ ^ 2)) -
          A * (∫ θ in (-c1)..c1, θ ^ 4 * Real.exp (-(g / 2) * θ ^ 2)) -
          B * (∫ θ in (-c1)..c1, θ ^ 6 * Real.exp (-(g / 2) * θ ^ 2)) := by
      have h4m := mul_le_mul_of_nonneg_left h4_ub hA_nn
      have h6m := mul_le_mul_of_nonneg_left h6_ub hB_nn
      have h4m' : A * (3 / g ^ 2 * Real.sqrt (2 * Real.pi / g)) = (A * (3 / g ^ 2)) * Real.sqrt (2 * Real.pi / g) := by ring
      have h6m' : B * (15 / g ^ 3 * Real.sqrt (2 * Real.pi / g)) = (B * (15 / g ^ 3)) * Real.sqrt (2 * Real.pi / g) := by ring
      nlinarith only [h0_lb, h4m, h6m, h4m', h6m', hA_term, hB_term, hsq_pos]
    have hm := mul_le_mul_of_nonneg_left hcomb hP0_pos.le
    linarith
  rw [hsplit]; linarith

/-- **Section 4D Main Theorem 2 (Peak Modulus Integral for `ε_1`)**:
    For ALL `n ≥ 101` and `95183/100000 ≤ r < 1`, setting `θ_0 = (11/20) / L`:
    `∫_{-θ_0}^{θ_0} ‖P_{n,0}(r e^{iθ})‖ dθ ≤ (129 / 100) * P_{n,0}(r) * √(2π / g_n(r))`. -/
theorem peak_modulus_integral_le {n : ℕ} {r : ℝ} (hn : 101 ≤ n)
    (hr0 : (95183 / 100000 : ℝ) ≤ r) (hr1 : r < 1) :
    let θ0 := (11 / 20 : ℝ) / LSaddle n r
    ∫ θ in (-θ0)..θ0, ‖Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (polyP0 n)‖ ≤
      (129 / 100 : ℝ) * Polynomial.aeval r (polyP0 n) * Real.sqrt (2 * Real.pi / gSaddle n r) := by
  intro θ0
  have hrpos : 0 < r := by linarith
  have hL_pos : 0 < LSaddle n r := by linarith [LSaddle_ge_of_r_ge hn hr0 hr1]
  have hP0_pos : 0 < Polynomial.aeval r (polyP0 n) := by
    unfold polyP0
    simp only [map_prod, map_add, map_one, map_pow, Polynomial.aeval_X]
    apply Finset.prod_pos; intro k _
    positivity
  set g := gSaddle n r
  have hg16 : 16 * (LSaddle n r) ^ 2 ≤ g := sixteen_L_sq_le_gSaddle hn hr0 hr1
  have hg_pos : 0 < g := by nlinarith [sq_pos_of_pos hL_pos]
  have hsqg_pos : 0 < Real.sqrt g := Real.sqrt_pos.mpr hg_pos
  set c1 := (22 / 10 : ℝ) / Real.sqrt g
  have hc1_pos : 0 < c1 := div_pos (by norm_num) hsqg_pos
  have hc1_le : c1 ≤ θ0 := by
    dsimp only [c1, θ0]
    rw [div_le_div_iff₀ hsqg_pos hL_pos]
    have h1 : 4 * LSaddle n r ≤ Real.sqrt g := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 4 * LSaddle n r)]
      exact Real.sqrt_le_sqrt (by linarith)
    linarith
  set Mfn : ℝ → ℝ := fun θ => ∏ k ∈ Finset.Icc 2 (n - 1), Real.sqrt (M2Fn (r ^ k) ((k : ℝ) * θ))
  have hM_cont : Continuous Mfn := by
    dsimp only [Mfn]
    apply continuous_finsetProd; intro k _
    apply Real.continuous_sqrt.comp; unfold M2Fn
    have hcos : Continuous (fun θ : ℝ => 1 - Real.cos ((k : ℝ) * θ)) :=
      continuous_const.sub (Real.continuous_cos.comp (continuous_const.mul continuous_id))
    exact (continuous_const.sub (continuous_const.mul hcos)).add
      ((continuous_const.mul (hcos.pow 2)).div_const _)
  have hM_even : ∀ θ : ℝ, Mfn (-θ) = Mfn θ := by
    intro θ; dsimp only [Mfn]
    apply Finset.prod_congr rfl; intro k _
    congr 1; unfold M2Fn; rw [mul_neg, Real.cos_neg]
  have hnorm_eq : ∀ θ ∈ Set.Icc (-θ0) θ0,
      ‖Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (polyP0 n)‖ =
        Polynomial.aeval r (polyP0 n) * Mfn θ := by
    intro θ hθ
    have hpol := polyP0_polar_and_M_bounds hn hr0 hr1 (abs_le.mpr hθ)
    have hnorm := congrArg (‖·‖) hpol.1
    rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hP0_pos.le hpol.2.1)] at hnorm
    have h1 : ‖Complex.exp (-((fSaddle n r : ℂ) * (θ : ℂ) * Complex.I))‖ = 1 := by
      have : -((fSaddle n r : ℂ) * (θ : ℂ) * Complex.I) = (((-(fSaddle n r * θ) : ℝ) : ℂ) * Complex.I) := by
        push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    rw [h1, mul_one] at hnorm
    exact hnorm
  have hnorm_cont : Continuous (fun θ : ℝ => ‖Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (polyP0 n)‖) := by
    have h1 : Continuous (fun θ : ℝ => (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) :=
      continuous_const.mul (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))
    exact continuous_norm.comp ((Polynomial.continuous_aeval (polyP0 n)).comp h1)
  have hrew : ∫ θ in (-θ0)..θ0, ‖Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (polyP0 n)‖ =
      Polynomial.aeval r (polyP0 n) * (∫ θ in (-θ0)..θ0, Mfn θ) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro θ hθ
    rw [Set.uIcc_of_le (by linarith : -θ0 ≤ θ0)] at hθ
    exact hnorm_eq θ hθ
  rw [hrew]
  have hrw_rhs : (129 / 100 : ℝ) * Polynomial.aeval r (polyP0 n) * Real.sqrt (2 * Real.pi / g) =
      Polynomial.aeval r (polyP0 n) * ((129 / 100 : ℝ) * Real.sqrt (2 * Real.pi / g)) := by ring
  rw [hrw_rhs]
  apply mul_le_mul_of_nonneg_left _ hP0_pos.le
  have hsplit : ∫ θ in (-θ0)..θ0, Mfn θ =
      (∫ θ in (-θ0)..(-c1), Mfn θ) + (∫ θ in (-c1)..c1, Mfn θ) + (∫ θ in c1..θ0, Mfn θ) := by
    have h1 := (intervalIntegral.integral_add_adjacent_intervals
      (hM_cont.intervalIntegrable (μ := MeasureTheory.volume) (-θ0) (-c1))
      (hM_cont.intervalIntegrable (μ := MeasureTheory.volume) (-c1) c1)).symm
    have h2 := (intervalIntegral.integral_add_adjacent_intervals
      (hM_cont.intervalIntegrable (μ := MeasureTheory.volume) (-θ0) c1)
      (hM_cont.intervalIntegrable (μ := MeasureTheory.volume) c1 θ0)).symm
    linarith
  have heven : ∫ θ in (-θ0)..(-c1), Mfn θ = ∫ θ in c1..θ0, Mfn θ := by
    have h := intervalIntegral.integral_comp_neg Mfn (a := -θ0) (b := -c1)
    simp only [neg_neg, hM_even] at h; exact h
  have htail : ∫ θ in c1..θ0, Mfn θ ≤ (69 / 1000 : ℝ) * Real.sqrt (2 * Real.pi / g) :=
    peak_outer_tail_le hn hr0 hr1
  -- Inner `[-c1, c1]`: `M(θ) ≤ exp(-(g/2) θ^2) * exp(B θ^4) ≤ exp(-(g/2) θ^2) * (1 + (187/100) * B * θ^4)`!
  have hinner : ∫ θ in (-c1)..c1, Mfn θ ≤ (115 / 100 : ℝ) * Real.sqrt (2 * Real.pi / g) := by
    have hX4_g2 : Xp n 4 r / g ^ 2 ≤ 371 / 1000 := (moments_over_g_bound hn hr0 hr1).1
    have hB : (7 / 100 : ℝ) * Xp n 4 r ≤ (26 / 1000 : ℝ) * g ^ 2 := by
      have := (div_le_iff₀ (pow_pos hg_pos 2)).mp hX4_g2; nlinarith [sq_nonneg g]
    have hexp_ub : Real.exp (61 / 100 : ℝ) ≤ 187 / 100 := by
      have h1 : (1 - 61 / 1600 : ℝ) ≤ Real.exp (-(61 / 1600 : ℝ)) := by
        have := Real.add_one_le_exp (-(61 / 1600 : ℝ)); linarith
      have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 - 61 / 1600) h1 16
      rw [← Real.exp_nat_mul] at hpow
      have heq : (16 : ℕ) * (-(61 / 1600 : ℝ)) = -(61 / 100 : ℝ) := by norm_num
      rw [heq, Real.exp_neg] at hpow
      have hnum : (187 / 100 : ℝ)⁻¹ ≤ (1 - 61 / 1600 : ℝ) ^ 16 := by norm_num
      exact (inv_le_inv₀ (by norm_num : (0 : ℝ) < 187 / 100) (Real.exp_pos _)).mp (le_trans hnum hpow)
    have hexp_lin : ∀ u : ℝ, 0 ≤ u → u ≤ 61 / 100 → Real.exp u ≤ 1 + (187 / 100 : ℝ) * u := by
      intro u hu0 hu1
      have hmono : MonotoneOn (fun t => 1 + (187 / 100 : ℝ) * t - Real.exp t) (Set.Icc 0 u) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
        · exact ((continuous_const.add (continuous_const.mul continuous_id)).sub Real.continuous_exp).continuousOn
        · intro x _
          exact (((hasDerivAt_const x 1).add ((hasDerivAt_id x).const_mul (187 / 100 : ℝ))).sub
            (Real.hasDerivAt_exp x)).differentiableAt.differentiableWithinAt
        · intro x hx
          have hd : HasDerivAt (fun t => 1 + (187 / 100 : ℝ) * t - Real.exp t) ((187 / 100 : ℝ) - Real.exp x) x := by
            have h1 := ((hasDerivAt_const x 1).add ((hasDerivAt_id x).const_mul (187 / 100 : ℝ))).sub
              (Real.hasDerivAt_exp x)
            exact h1.congr_deriv (by ring)
          rw [hd.deriv]
          have hle := Real.exp_le_exp.mpr (le_trans (interior_subset hx).2 hu1)
          linarith
      have h := hmono ⟨le_refl 0, hu0⟩ ⟨hu0, le_refl u⟩ hu0
      simp only [mul_zero, add_zero, Real.exp_zero, sub_self] at h
      linarith
    set K := (26 / 1000 : ℝ) * g ^ 2
    have hK_nn : 0 ≤ K := by positivity
    have hpt : ∀ θ ∈ Set.Icc (-c1) c1,
        Mfn θ ≤ Real.exp (-(g / 2) * θ ^ 2) + (187 / 100 : ℝ) * K * (θ ^ 4 * Real.exp (-(g / 2) * θ ^ 2)) := by
      intro θ hθ
      have hθ_abs : |θ| ≤ c1 := abs_le.mpr hθ
      have hM1 := (polyP0_polar_and_M_bounds hn hr0 hr1 (le_trans hθ_abs hc1_le)).2.2.2.1
      have hle_K : (7 / 100 : ℝ) * Xp n 4 r * θ ^ 4 ≤ K * θ ^ 4 :=
        mul_le_mul_of_nonneg_right hB (by positivity)
      have hK4_ub : K * θ ^ 4 ≤ 61 / 100 := by
        have h4 : θ ^ 4 ≤ c1 ^ 4 := by
          have := pow_le_pow_left₀ (abs_nonneg θ) hθ_abs 4
          rwa [show |θ| ^ 4 = θ ^ 4 by rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, sq_abs, ← pow_mul]] at this
        have hc14 : c1 ^ 4 = (22 / 10 : ℝ) ^ 4 / g ^ 2 := by
          dsimp only [c1]; rw [div_pow]; congr 1
          rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt hg_pos.le]
        have hmul := mul_le_mul_of_nonneg_left h4 hK_nn
        dsimp only [K] at hmul ⊢
        rw [hc14] at hmul
        have hsimp : (26 / 1000 : ℝ) * g ^ 2 * ((22 / 10 : ℝ) ^ 4 / g ^ 2) = (26 / 1000 : ℝ) * (22 / 10 : ℝ) ^ 4 := by
          field_simp [(pow_pos hg_pos 2).ne']
        rw [hsimp] at hmul; norm_num at hmul; linarith
      have hstep : Mfn θ ≤ Real.exp (-(g / 2) * θ ^ 2) * Real.exp (K * θ ^ 4) := by
        rw [← Real.exp_add]; exact le_trans hM1 (Real.exp_le_exp.mpr (by linarith))
      have hlin := hexp_lin (K * θ ^ 4) (by positivity) hK4_ub
      have hm := mul_le_mul_of_nonneg_left hlin (Real.exp_pos (-(g / 2) * θ ^ 2)).le
      linarith
    have hcont_g : Continuous (fun θ : ℝ => Real.exp (-(g / 2) * θ ^ 2)) :=
      Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))
    have hi0 : IntervalIntegrable (fun θ : ℝ => Real.exp (-(g / 2) * θ ^ 2)) MeasureTheory.volume (-c1) c1 :=
      hcont_g.intervalIntegrable (-c1) c1
    have hi4 : IntervalIntegrable (fun θ : ℝ => (187 / 100 : ℝ) * K * (θ ^ 4 * Real.exp (-(g / 2) * θ ^ 2))) MeasureTheory.volume (-c1) c1 :=
      (continuous_const.mul ((continuous_pow 4).mul hcont_g)).intervalIntegrable (-c1) c1
    have hint := intervalIntegral.integral_mono_on (by linarith : -c1 ≤ c1)
      (hM_cont.intervalIntegrable (μ := MeasureTheory.volume) (-c1) c1) (hi0.add hi4) hpt
    rw [intervalIntegral.integral_add hi0 hi4, intervalIntegral.integral_const_mul] at hint
    have h0_ub : ∫ θ in (-c1)..c1, Real.exp (-(g / 2) * θ ^ 2) ≤ Real.sqrt (2 * Real.pi / g) := by
      rw [← gaussian_integral_full hg_pos, intervalIntegral.integral_of_le (by linarith : -c1 ≤ c1)]
      apply MeasureTheory.setIntegral_le_integral
      · exact integrable_exp_neg_mul_sq (by linarith : 0 < g / 2)
      · exact Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le
    have h4_ub : ∫ θ in (-c1)..c1, θ ^ 4 * Real.exp (-(g / 2) * θ ^ 2) ≤
        (3 / g ^ 2) * Real.sqrt (2 * Real.pi / g) := by
      rw [← gaussian_moment4 hg_pos, intervalIntegral.integral_of_le (by linarith : -c1 ≤ c1)]
      exact MeasureTheory.setIntegral_le_integral (integrable_pow_mul_gaussian hg_pos 4)
        (Filter.Eventually.of_forall fun x => mul_nonneg (by positivity) (Real.exp_pos _).le)
    have hK_simp : (187 / 100 : ℝ) * K * ((3 / g ^ 2) * Real.sqrt (2 * Real.pi / g)) =
        (187 / 100 : ℝ) * (26 / 1000 : ℝ) * 3 * Real.sqrt (2 * Real.pi / g) := by
      have hcancel : g ^ 2 * (3 / g ^ 2) = 3 := by field_simp [(pow_pos hg_pos 2).ne']
      dsimp only [K]
      linear_combination ((187 / 100 : ℝ) * (26 / 1000 : ℝ) * Real.sqrt (2 * Real.pi / g)) * hcancel
    have h4m := mul_le_mul_of_nonneg_left h4_ub (by positivity : 0 ≤ (187 / 100 : ℝ) * K)
    rw [hK_simp] at h4m
    nlinarith [Real.sqrt_nonneg (2 * Real.pi / g)]
  rw [hsplit, heven]; linarith [Real.sqrt_nonneg (2 * Real.pi / g)]


end BorweinH1

theorem OMA.asm_leaf2 : OMA.R_mo_29233_R1_H1_R1_H2_R1.H1 := by
  intro n r hn hr0 hr1
  have h1 := BorweinH1.primary_peak_lower_bound hn hr0 hr1
  have h2 := BorweinH1.peak_modulus_integral_le hn hr0 hr1
  have hP0r : Polynomial.aeval r (BorweinH1.polyP0 n) =
      ∏ k ∈ Finset.Icc 2 (n - 1), (1 + r ^ k + r ^ (2 * k)) := by
    unfold BorweinH1.polyP0
    simp only [map_prod, map_add, map_one, map_pow, Polynomial.aeval_X]
  have hP0c : ∀ θ : ℝ, Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (BorweinH1.polyP0 n) =
      ∏ k ∈ Finset.Icc 2 (n - 1), (1 + ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ k +
        ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ (2 * k)) := fun θ => by
    unfold BorweinH1.polyP0
    simp only [map_prod, map_add, map_one, map_pow, Polynomial.aeval_X]
  simp_rw [hP0r, hP0c] at h1 h2
  exact ⟨h1, h2⟩
end ASM2

/- ===== verbatim: proofs/mo-29233.R1.H1.R1.H2.R1.H2.lean (import lines dropped, final theorem renamed) ===== -/
section ASM3

/-!
Proves `OMA.R_mo_29233_R1_H1_R1_H2_R1.H2`: pointwise primary-peak ratio bounds
for `1 ≤ j ≤ 13` on `|θ| ≤ (11 / 20) / L` (`‖tD‖ ≤ bD j * ‖P0‖` and
`‖((1 - q)/(1 - q^(3j+1))) * tD‖ ≤ bE j * ‖P0‖`).
-/

namespace BorweinH2

open Finset

/-- `q`-Pochhammer symbol `(q^s; q^s)_m = ∏_{i=0}^{m-1} (1 - q^(s*(i+1)))` over any `CommRing`. -/
def qfac {R : Type*} [CommRing R] (q : R) (s m : ℕ) : R :=
  ∏ i ∈ Finset.range m, (1 - q ^ (s * (i + 1)))

lemma qfac_zero {R : Type*} [CommRing R] (q : R) (s : ℕ) : qfac q s 0 = 1 := by
  simp [qfac]

lemma qfac_succ {R : Type*} [CommRing R] (q : R) (s m : ℕ) :
    qfac q s (m + 1) = qfac q s m * (1 - q ^ (s * (m + 1))) := by
  simp [qfac, Finset.prod_range_succ]

lemma qfac_ne_zero {K : Type*} [Field K] (q : K) (hreg : ∀ k : ℕ, k ≠ 0 → 1 - q ^ k ≠ 0)
    (s m : ℕ) (hs : s ≠ 0) : qfac q s m ≠ 0 := by
  unfold qfac
  exact Finset.prod_ne_zero_iff.mpr fun i _ => hreg _ (by positivity)

/-- Field formula `termD` matching `polyD_j`. -/
def termD {K : Type*} [Field K] (q : K) (n j : ℕ) : K :=
  if 3 * j + 1 < n then
    q ^ (3 * j ^ 2 + 3 * j) * qfac q 3 (n - j - 1) * qfac q 1 (3 * j + 1) /
      (qfac q 1 (n - 3 * j - 1) * qfac q 3 (2 * j + 1) * qfac q 3 j)
  else 0

private def P0c (q : ℂ) (n : ℕ) : ℂ :=
  ∏ k ∈ Finset.Icc 2 (n - 1), (1 + q ^ k + q ^ (2 * k))

private lemma termD_zero (q : ℂ) (hreg : ∀ k : ℕ, k ≠ 0 → (1 : ℂ) - q ^ k ≠ 0)
    (n : ℕ) (hn : 2 ≤ n) : termD q n 0 = P0c q n := by
  unfold termD P0c
  rw [if_pos (by omega : 3 * 0 + 1 < n)]
  simp only [mul_zero, add_zero, zero_add, Nat.zero_pow (by omega : 0 < 2), pow_zero, one_mul,
    Nat.sub_zero, qfac, Finset.range_zero, Finset.prod_empty, mul_one, Finset.range_one,
    Finset.prod_singleton, pow_one]
  have hden1 : (∏ i ∈ Finset.range (n - 1), ((1 : ℂ) - q ^ (i + 1))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => hreg _ (by omega)
  have hden2 : (1 : ℂ) - q ^ 3 ≠ 0 := hreg 3 (by omega)
  rw [div_eq_iff (mul_ne_zero hden1 hden2)]
  have hfac : ∀ i : ℕ, (1 : ℂ) - q ^ (3 * (i + 1)) =
      (1 - q ^ (i + 1)) * (1 + q ^ (i + 1) + q ^ (2 * (i + 1))) := fun i => by
    rw [show 3 * (i + 1) = (i + 1) * 3 by ring, show 2 * (i + 1) = (i + 1) * 2 by ring,
      pow_mul, pow_mul]; ring
  have hprod_eq : ∏ i ∈ Finset.range (n - 1), ((1 : ℂ) - q ^ (3 * (i + 1))) =
      (∏ i ∈ Finset.range (n - 1), (1 - q ^ (i + 1))) *
      (∏ i ∈ Finset.range (n - 1), (1 + q ^ (i + 1) + q ^ (2 * (i + 1)))) := by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun i _ => hfac i
  have hP_split : ∏ i ∈ Finset.range (n - 1), ((1 : ℂ) + q ^ (i + 1) + q ^ (2 * (i + 1))) =
      (1 + q + q ^ 2) * ∏ k ∈ Finset.Icc 2 (n - 1), (1 + q ^ k + q ^ (2 * k)) := by
    have hbij : ∏ i ∈ Finset.range (n - 1), ((1 : ℂ) + q ^ (i + 1) + q ^ (2 * (i + 1))) =
        ∏ k ∈ Finset.Icc 1 (n - 1), (1 + q ^ k + q ^ (2 * k)) := by
      apply Finset.prod_bij (fun i _ => i + 1)
      · intro i hi; simp only [Finset.mem_range, Finset.mem_Icc] at hi ⊢; omega
      · intro a _ b _ h; omega
      · intro k hk; simp only [Finset.mem_Icc] at hk; exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro _ _; rfl
    rw [hbij]
    have hI : Finset.Icc 1 (n - 1) = insert 1 (Finset.Icc 2 (n - 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hI, Finset.prod_insert (by simp only [Finset.mem_Icc]; omega), pow_one, mul_one]
  rw [hprod_eq, hP_split]
  have h13 : (1 : ℂ) - q ^ 3 = (1 - q) * (1 + q + q ^ 2) := by ring
  rw [h13]; ring

noncomputable def wFn (x : ℝ) : ℝ := (1 + 4 * x + x ^ 2) / (1 + x + x ^ 2) ^ 2

private lemma wFn_le (x : ℝ) : wFn x ≤ 6 / 5 := by
  unfold wFn
  have hd : (0 : ℝ) < (1 + x + x ^ 2) ^ 2 := by
    have : (0 : ℝ) < 1 + x + x ^ 2 := by nlinarith [sq_nonneg (x + 1 / 2)]
    positivity
  rw [div_le_iff₀ hd]
  nlinarith [sq_nonneg (1 - 4 * x - (3 / 2 : ℝ) * x ^ 2), sq_nonneg (x ^ 2)]

noncomputable def LSaddle (n : ℕ) (r : ℝ) : ℝ := (1 - r ^ n) / (1 - r)

private lemma one_add_x_add_sq_pos {x : ℝ} (hx : 0 ≤ x) : 0 < 1 + x + x ^ 2 := by nlinarith

lemma LSaddle_eq_sum {n : ℕ} {r : ℝ} (hr : r ≠ 1) :
    LSaddle n r = ∑ k ∈ Finset.range n, r ^ k := by
  unfold LSaddle
  rw [geom_sum_eq hr]
  have hne : r - 1 ≠ 0 := sub_ne_zero.mpr hr
  have hne' : 1 - r ≠ 0 := sub_ne_zero.mpr hr.symm
  field_simp [hne, hne']; ring

lemma LSaddle_ge_of_r_ge {n : ℕ} {r : ℝ} (hn : 101 ≤ n) (hr0 : (95183 / 100000 : ℝ) ≤ r)
    (hr1 : r < 1) : (206 / 10 : ℝ) ≤ LSaddle n r := by
  rw [LSaddle_eq_sum hr1.ne]
  have hsub : Finset.range 101 ⊆ Finset.range n := Finset.range_mono hn
  have hge1 : ∑ k ∈ Finset.range 101, (95183 / 100000 : ℝ) ^ k ≤ ∑ k ∈ Finset.range n, r ^ k := by
    calc ∑ k ∈ Finset.range 101, (95183 / 100000 : ℝ) ^ k
        ≤ ∑ k ∈ Finset.range 101, r ^ k :=
          Finset.sum_le_sum fun k _ => pow_le_pow_left₀ (by norm_num) hr0 k
      _ ≤ ∑ k ∈ Finset.range n, r ^ k :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => pow_nonneg (by linarith) k
  have hgeom : ∑ k ∈ Finset.range 101, (95183 / 100000 : ℝ) ^ k =
      (1 - (95183 / 100000 : ℝ) ^ 101) / (1 - 95183 / 100000) := by
    rw [geom_sum_eq (by norm_num)]; ring
  have hpow : (95183 / 100000 : ℝ) ^ 101 ≤ 1 / 140 := by
    have h10 : (95183 / 100000 : ℝ) ^ 10 ≤ 611 / 1000 := by norm_num
    have h100 : (95183 / 100000 : ℝ) ^ 100 ≤ (611 / 1000 : ℝ) ^ 10 := by
      rw [show (100 : ℕ) = 10 * 10 by norm_num, pow_mul]
      exact pow_le_pow_left₀ (by positivity) h10 10
    have h101 : (95183 / 100000 : ℝ) ^ 101 ≤ (611 / 1000 : ℝ) ^ 10 * (95183 / 100000) := by
      rw [pow_succ]; exact mul_le_mul_of_nonneg_right h100 (by norm_num)
    have hfin : (611 / 1000 : ℝ) ^ 10 * (95183 / 100000) ≤ 1 / 140 := by norm_num
    linarith
  have hval : (206 / 10 : ℝ) ≤ (1 - (95183 / 100000 : ℝ) ^ 101) / (1 - 95183 / 100000) := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1 - 95183 / 100000)]
    linarith
  linarith

lemma r_pow_mul_k_sq_le_LSaddle_sq {n k : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hk : k < n) :
    r ^ k * (k : ℝ) ^ 2 ≤ (LSaddle n r) ^ 2 := by
  have hL : LSaddle n r = ∑ i ∈ Finset.range n, r ^ i := LSaddle_eq_sum hr1.ne
  have hL_ge : ∑ i ∈ Finset.range k, r ^ i ≤ LSaddle n r := by
    rw [hL]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk.le) fun i _ _ => pow_nonneg hr0 i
  have hpair : (k : ℝ) * Real.sqrt (r ^ k) ≤ ∑ i ∈ Finset.range k, r ^ i := by
    have hrev : ∑ i ∈ Finset.range k, r ^ i = ∑ i ∈ Finset.range k, r ^ (k - 1 - i) := by
      exact (Finset.sum_range_reflect (fun i => r ^ i) k).symm
    have h2 : 2 * ∑ i ∈ Finset.range k, r ^ i =
        ∑ i ∈ Finset.range k, (r ^ i + r ^ (k - 1 - i)) := by
      rw [two_mul, Finset.sum_add_distrib, ← hrev]
    have hterm : ∀ i ∈ Finset.range k, 2 * Real.sqrt (r ^ k) ≤ r ^ i + r ^ (k - 1 - i) := by
      intro i hi
      simp only [Finset.mem_range] at hi
      have hsq : 0 ≤ (Real.sqrt (r ^ i) - Real.sqrt (r ^ (k - 1 - i))) ^ 2 := sq_nonneg _
      have hprod : Real.sqrt (r ^ i) * Real.sqrt (r ^ (k - 1 - i)) = Real.sqrt (r ^ (k - 1)) := by
        rw [← Real.sqrt_mul (pow_nonneg hr0 i), ← pow_add, show i + (k - 1 - i) = k - 1 by omega]
      have hle_k : Real.sqrt (r ^ k) ≤ Real.sqrt (r ^ (k - 1)) := by
        apply Real.sqrt_le_sqrt
        have h1 : k = (k - 1) + 1 := by omega
        conv_lhs => rw [h1, pow_succ]
        nlinarith [pow_nonneg hr0 (k - 1)]
      rw [sub_sq, Real.sq_sqrt (pow_nonneg hr0 _), Real.sq_sqrt (pow_nonneg hr0 _)] at hsq
      linarith
    have hsum_ge := Finset.sum_le_sum hterm
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_ge
    linarith
  have hnn : 0 ≤ (k : ℝ) * Real.sqrt (r ^ k) := by positivity
  have hle := le_trans hpair hL_ge
  have hsq := pow_le_pow_left₀ hnn hle 2
  rwa [mul_pow, Real.sq_sqrt (pow_nonneg hr0 k), mul_comm] at hsq


private lemma sin_le_self_of_nonneg {u : ℝ} (hu : 0 ≤ u) : Real.sin u ≤ u := by
  have hmono : MonotoneOn (fun t => t - Real.sin t) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (continuous_id.sub Real.continuous_sin).continuousOn
    · intro x _; exact ((hasDerivAt_id x).sub (Real.hasDerivAt_sin x)).differentiableAt.differentiableWithinAt
    · intro x _
      have hd : HasDerivAt (fun t => t - Real.sin t) (1 - Real.cos x) x :=
        (hasDerivAt_id x).sub (Real.hasDerivAt_sin x)
      rw [hd.deriv]
      linarith [Real.cos_le_one x]
  have h := hmono (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr hu) hu
  simp only [Real.sin_zero, sub_zero] at h
  linarith

lemma one_sub_cos_le_half_sq (u : ℝ) : 1 - Real.cos u ≤ u ^ 2 / 2 := by
  suffices h : ∀ t : ℝ, 0 ≤ t → 1 - Real.cos t ≤ t ^ 2 / 2 by
    rcases le_or_gt 0 u with hu | hu
    · exact h u hu
    · have := h (-u) (by linarith); rwa [Real.cos_neg, neg_sq] at this
  intro t ht
  have hmono : MonotoneOn (fun x => x ^ 2 / 2 - (1 - Real.cos x)) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (((continuous_pow 2).div_const 2).sub (continuous_const.sub Real.continuous_cos)).continuousOn
    · intro x _
      exact (((hasDerivAt_pow 2 x).div_const 2).sub ((hasDerivAt_const x 1).sub (Real.hasDerivAt_cos x))).differentiableAt.differentiableWithinAt
    · intro x hx
      have hd : HasDerivAt (fun y => y ^ 2 / 2 - (1 - Real.cos y)) (x - Real.sin x) x := by
        have h1 := ((hasDerivAt_pow 2 x).div_const 2).sub ((hasDerivAt_const x 1).sub (Real.hasDerivAt_cos x))
        have heq : ((2 : ℕ) : ℝ) * x ^ (2 - 1) / 2 - (0 - -Real.sin x) = x - Real.sin x := by
          norm_num
        rwa [heq] at h1
      rw [hd.deriv]
      linarith [sin_le_self_of_nonneg (Set.mem_Ici.mp (interior_subset hx))]
  have h := hmono (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr ht) ht
  simp only [Real.cos_zero, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div] at h
  linarith

/-- Normalized squared modulus `M_2(x, u) = |1 + x e^{iu} + x^2 e^{2iu}|^2 / (1 + x + x^2)^2`. -/
noncomputable def M2Fn (x u : ℝ) : ℝ :=
  1 - 2 * x * wFn x * (1 - Real.cos u) + 4 * x ^ 2 * (1 - Real.cos u) ^ 2 / (1 + x + x ^ 2) ^ 2


lemma norm_sq_one_add_add_sq (x u : ℝ) (hx : 0 ≤ x) :
    ‖(1 : ℂ) + (x : ℂ) * Complex.exp ((u : ℂ) * Complex.I) +
      (x : ℂ) ^ 2 * Complex.exp (2 * (u : ℂ) * Complex.I)‖ ^ 2 =
      (1 + x + x ^ 2) ^ 2 * M2Fn x u := by
  have hre : ((1 : ℂ) + (x : ℂ) * Complex.exp ((u : ℂ) * Complex.I) +
      (x : ℂ) ^ 2 * Complex.exp (2 * (u : ℂ) * Complex.I)).re =
      1 + x * Real.cos u + x ^ 2 * Real.cos (2 * u) := by
    have h2 : (2 : ℂ) * (u : ℂ) * Complex.I = ((2 * u : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have he2r : (Complex.exp (2 * (u : ℂ) * Complex.I)).re = Real.cos (2 * u) := by
      rw [h2, Complex.exp_ofReal_mul_I_re]
    have he2i : (Complex.exp (2 * (u : ℂ) * Complex.I)).im = Real.sin (2 * u) := by
      rw [h2, Complex.exp_ofReal_mul_I_im]
    simp [Complex.add_re, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      he2r, he2i, sq]
  have him : ((1 : ℂ) + (x : ℂ) * Complex.exp ((u : ℂ) * Complex.I) +
      (x : ℂ) ^ 2 * Complex.exp (2 * (u : ℂ) * Complex.I)).im =
      x * Real.sin u + x ^ 2 * Real.sin (2 * u) := by
    have h2 : (2 : ℂ) * (u : ℂ) * Complex.I = ((2 * u : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have he2r : (Complex.exp (2 * (u : ℂ) * Complex.I)).re = Real.cos (2 * u) := by
      rw [h2, Complex.exp_ofReal_mul_I_re]
    have he2i : (Complex.exp (2 * (u : ℂ) * Complex.I)).im = Real.sin (2 * u) := by
      rw [h2, Complex.exp_ofReal_mul_I_im]
    simp [Complex.add_im, Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      he2r, he2i, sq]
  rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
  unfold M2Fn wFn
  have hD : (1 + x + x ^ 2) ^ 2 ≠ 0 := (pow_pos (one_add_x_add_sq_pos hx) 2).ne'
  have hc2 : Real.cos (2 * u) = 2 * Real.cos u ^ 2 - 1 := Real.cos_two_mul u
  have hs2 : Real.sin (2 * u) = 2 * Real.sin u * Real.cos u := Real.sin_two_mul u
  have hcs : Real.sin u ^ 2 + Real.cos u ^ 2 = 1 := Real.sin_sq_add_cos_sq u
  rw [hc2, hs2]
  field_simp [hD]
  linear_combination (x ^ 2 + 4 * x ^ 3 * Real.cos u + 4 * x ^ 4 * Real.cos u ^ 2) * hcs


lemma M2Fn_ge_63_100 {x u : ℝ} (hx0 : 0 ≤ x) (_hx1 : x ≤ 1)
    (hxu : x * u ^ 2 ≤ (11 / 20 : ℝ) ^ 2) :
    (63 / 100 : ℝ) ≤ M2Fn x u := by
  unfold M2Fn
  have hs : 1 - Real.cos u ≤ u ^ 2 / 2 := one_sub_cos_le_half_sq u
  have hw_nn : 0 ≤ wFn x := by unfold wFn; positivity
  have hw_le : wFn x ≤ 6 / 5 := wFn_le x
  have hsq : 0 ≤ 4 * x ^ 2 * (1 - Real.cos u) ^ 2 / (1 + x + x ^ 2) ^ 2 := by positivity
  have hprod : 2 * x * wFn x * (1 - Real.cos u) ≤ x * wFn x * u ^ 2 := by
    have : 0 ≤ 2 * x * wFn x := by positivity
    nlinarith
  have hxw : x * wFn x * u ^ 2 ≤ (6 / 5 : ℝ) * (11 / 20) ^ 2 := by
    have h1 : x * wFn x * u ^ 2 = wFn x * (x * u ^ 2) := by ring
    rw [h1]
    exact mul_le_mul hw_le hxu (by positivity) (by norm_num)
  linarith


private lemma poly_H1_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 121 / 800) :
    0 ≤ (118 / 100 : ℝ) ^ 2 * ((1 + x + x ^ 2) ^ 2 - 2 * (1 + 4 * x + x ^ 2) * x) -
      ((1 - x) ^ 4 + 4 * (1 - x) ^ 2 * x) := by
  set v := (800 / 121 : ℝ) * x
  have hv0 : 0 ≤ v := by dsimp only [v]; linarith
  have hv1 : 0 ≤ 1 - v := by dsimp only [v]; linarith
  have hid : (118 / 100 : ℝ) ^ 2 * ((1 + x + x ^ 2) ^ 2 - 2 * (1 + 4 * x + x ^ 2) * x) -
      ((1 - x) ^ 4 + 4 * (1 - x) ^ 2 * x) =
      (981 / 2500 : ℝ) * (1 - v) ^ 4 + (981 / 625 : ℝ) * v * (1 - v) ^ 3 +
      (717083679 / 320000000 : ℝ) * v ^ 2 * (1 - v) ^ 2 +
      (214811679 / 160000000 : ℝ) * v ^ 3 * (1 - v) +
      (285790058862261 / 1024000000000000 : ℝ) * v ^ 4 := by dsimp only [v]; ring
  rw [hid]; positivity

private lemma poly_H2_nonneg {x : ℝ} (hx0 : 121 / 800 ≤ x) :
    0 ≤ (118 / 100 : ℝ) ^ 2 * ((1 + x + x ^ 2) ^ 2 - 2 * (1 + 4 * x + x ^ 2) * (121 / 800)) -
      ((1 - x) ^ 4 + 4 * (1 - x) ^ 2 * (121 / 800)) := by
  set y := x - 121 / 800
  have hy0 : 0 ≤ y := by dsimp only [y]; linarith
  have hid : (118 / 100 : ℝ) ^ 2 * ((1 + x + x ^ 2) ^ 2 - 2 * (1 + 4 * x + x ^ 2) * (121 / 800)) -
      ((1 - x) ^ 4 + 4 * (1 - x) ^ 2 * (121 / 800)) =
      (285790058862261 / 1024000000000000 : ℝ) +
      (1894157709741 / 320000000000 : ℝ) * y +
      (226770063 / 800000000 : ℝ) * y ^ 2 +
      (3511101 / 500000 : ℝ) * y ^ 3 + (981 / 2500 : ℝ) * y ^ 4 := by dsimp only [y]; ring
  rw [hid]; positivity


/-- Region S(0.55) bound `|1 / (1 + z + z^2)| ≤ 6 / 5`. -/
lemma norm_inv_P_le {x u : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hxu : x * u ^ 2 ≤ (11 / 20 : ℝ) ^ 2) :
    ‖((1 : ℂ) + (x : ℂ) * Complex.exp ((u : ℂ) * Complex.I) +
      (x : ℂ) ^ 2 * Complex.exp (2 * (u : ℂ) * Complex.I))⁻¹‖ ≤ 6 / 5 := by
  rw [norm_inv]
  have hsq := norm_sq_one_add_add_sq x u hx0
  have hM := M2Fn_ge_63_100 hx0 hx1 hxu
  have hD : 1 ≤ 1 + x + x ^ 2 := by nlinarith
  have hnorm_sq : (25 / 36 : ℝ) ≤ ‖(1 : ℂ) + (x : ℂ) * Complex.exp ((u : ℂ) * Complex.I) +
      (x : ℂ) ^ 2 * Complex.exp (2 * (u : ℂ) * Complex.I)‖ ^ 2 := by
    -- Actually `(1 + x + x^2)^2 * M2 ≥ (1 + x + x^2)^2 - 2*(1+4x+x^2)*(121/800) ≥ 6975/10000 > 25/36`!
    rw [hsq]
    unfold M2Fn wFn
    have hD_pos : 0 < 1 + x + x ^ 2 := one_add_x_add_sq_pos hx0
    have hs : x * (1 - Real.cos u) ≤ 121 / 800 := by
      have := mul_le_mul_of_nonneg_left (one_sub_cos_le_half_sq u) hx0
      linarith
    have hrew : (1 + x + x ^ 2) ^ 2 *
        (1 - 2 * x * ((1 + 4 * x + x ^ 2) / (1 + x + x ^ 2) ^ 2) * (1 - Real.cos u) +
          4 * x ^ 2 * (1 - Real.cos u) ^ 2 / (1 + x + x ^ 2) ^ 2) =
        (1 + x + x ^ 2) ^ 2 - 2 * (1 + 4 * x + x ^ 2) * (x * (1 - Real.cos u)) +
          4 * (x * (1 - Real.cos u)) ^ 2 := by
      field_simp [hD_pos.ne']
    rw [hrew]
    have h4 : 0 ≤ 4 * (x * (1 - Real.cos u)) ^ 2 := by positivity
    have hW : 0 ≤ 1 + 4 * x + x ^ 2 := by positivity
    have hlin : (1 + x + x ^ 2) ^ 2 - 2 * (1 + 4 * x + x ^ 2) * (121 / 800) ≤
        (1 + x + x ^ 2) ^ 2 - 2 * (1 + 4 * x + x ^ 2) * (x * (1 - Real.cos u)) := by nlinarith
    have hpoly : (25 / 36 : ℝ) ≤ (1 + x + x ^ 2) ^ 2 - 2 * (1 + 4 * x + x ^ 2) * (121 / 800) := by
      nlinarith [sq_nonneg x]
    linarith
  have hnorm_ge : (5 / 6 : ℝ) ≤ ‖(1 : ℂ) + (x : ℂ) * Complex.exp ((u : ℂ) * Complex.I) +
      (x : ℂ) ^ 2 * Complex.exp (2 * (u : ℂ) * Complex.I)‖ := by
    have hnn := norm_nonneg ((1 : ℂ) + (x : ℂ) * Complex.exp ((u : ℂ) * Complex.I) +
      (x : ℂ) ^ 2 * Complex.exp (2 * (u : ℂ) * Complex.I))
    nlinarith
  rw [inv_le_comm₀ (by linarith) (by norm_num)]
  linarith

/-- Region S(0.55) bound `|(1 - z)^2 / (1 + z + z^2)| ≤ 118 / 100` (for `|u| ≤ π`). -/
lemma norm_one_sub_sq_div_P_le {x u : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hu_pi : |u| ≤ Real.pi) (hxu : x * u ^ 2 ≤ (11 / 20 : ℝ) ^ 2) :
    ‖((1 : ℂ) - (x : ℂ) * Complex.exp ((u : ℂ) * Complex.I)) ^ 2 /
      ((1 : ℂ) + (x : ℂ) * Complex.exp ((u : ℂ) * Complex.I) +
        (x : ℂ) ^ 2 * Complex.exp (2 * (u : ℂ) * Complex.I))‖ ≤ 118 / 100 := by
  set z : ℂ := (x : ℂ) * Complex.exp ((u : ℂ) * Complex.I)
  have hnum_sq : ‖(1 : ℂ) - z‖ ^ 2 = (1 - x) ^ 2 + 2 * x * (1 - Real.cos u) := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hre : ((1 : ℂ) - z).re = 1 - x * Real.cos u := by
      dsimp only [z]; simp [Complex.exp_ofReal_mul_I_re]
    have him : ((1 : ℂ) - z).im = -(x * Real.sin u) := by
      dsimp only [z]; simp [Complex.exp_ofReal_mul_I_im]
    rw [hre, him]
    have hcs := Real.sin_sq_add_cos_sq u
    linear_combination x ^ 2 * hcs
  have hP_sq : ‖(1 : ℂ) + z + (x : ℂ) ^ 2 * Complex.exp (2 * (u : ℂ) * Complex.I)‖ ^ 2 =
      (1 + x + x ^ 2) ^ 2 - 2 * (1 + 4 * x + x ^ 2) * (x * (1 - Real.cos u)) +
        4 * (x * (1 - Real.cos u)) ^ 2 := by
    have h1 := norm_sq_one_add_add_sq x u hx0
    have hD_pos : 0 < 1 + x + x ^ 2 := one_add_x_add_sq_pos hx0
    rw [h1]; unfold M2Fn wFn; field_simp [hD_pos.ne']
  set s := 1 - Real.cos u
  have hs0 : 0 ≤ s := by linarith [Real.cos_le_one u]
  have hs2 : s ≤ 2 := by linarith [Real.neg_one_le_cos u]
  have hxs_ub : x * s ≤ 121 / 800 := by
    have := mul_le_mul_of_nonneg_left (one_sub_cos_le_half_sq u) hx0; linarith
  have hP_pos : 0 < ‖(1 : ℂ) + z + (x : ℂ) ^ 2 * Complex.exp (2 * (u : ℂ) * Complex.I)‖ := by
    have h1 := norm_sq_one_add_add_sq x u hx0
    have hM := M2Fn_ge_63_100 hx0 hx1 hxu
    have hD : 1 ≤ 1 + x + x ^ 2 := by nlinarith
    have h2 : 0 < ‖(1 : ℂ) + z + (x : ℂ) ^ 2 * Complex.exp (2 * (u : ℂ) * Complex.I)‖ ^ 2 := by
      dsimp only [z]; rw [h1]; positivity
    exact lt_of_le_of_ne (norm_nonneg _) (fun h0 => by rw [← h0] at h2; simp at h2)
  rw [norm_div, norm_pow, div_le_iff₀ hP_pos]
  suffices hsq_ineq : (((1 - x) ^ 2 + 2 * (x * s)) ^ 2) ≤
      (118 / 100 : ℝ) ^ 2 *
        ((1 + x + x ^ 2) ^ 2 - 2 * (1 + 4 * x + x ^ 2) * (x * s) + 4 * (x * s) ^ 2) by
    have hL : (‖(1 : ℂ) - z‖ ^ 2) ^ 2 ≤ ((118 / 100 : ℝ) *
        ‖(1 : ℂ) + z + (x : ℂ) ^ 2 * Complex.exp (2 * (u : ℂ) * Complex.I)‖) ^ 2 := by
      rw [hnum_sq, mul_pow, hP_sq]; dsimp only [s] at hsq_ineq
      have hrew : (1 - x) ^ 2 + 2 * x * (1 - Real.cos u) = (1 - x) ^ 2 + 2 * (x * (1 - Real.cos u)) := by ring
      rw [hrew]; exact hsq_ineq
    nlinarith [sq_nonneg ‖(1 : ℂ) - z‖, hP_pos]
  by_cases hs1 : s ≤ 1
  · set t := x * s
    have ht0 : 0 ≤ t := mul_nonneg hx0 hs0
    have htx : t ≤ x := by nlinarith
    have hdrop : (118 / 100 : ℝ) ^ 2 * ((1 + x + x ^ 2) ^ 2 - 2 * (1 + 4 * x + x ^ 2) * t) -
        ((1 - x) ^ 4 + 4 * (1 - x) ^ 2 * t) ≤
        (118 / 100 : ℝ) ^ 2 * ((1 + x + x ^ 2) ^ 2 - 2 * (1 + 4 * x + x ^ 2) * t + 4 * t ^ 2) -
        ((1 - x) ^ 2 + 2 * t) ^ 2 := by
      have : 0 ≤ ((118 / 100 : ℝ) ^ 2 - 1) * (4 * t ^ 2) := by positivity
      linarith
    suffices hlin : 0 ≤ (118 / 100 : ℝ) ^ 2 * ((1 + x + x ^ 2) ^ 2 - 2 * (1 + 4 * x + x ^ 2) * t) -
        ((1 - x) ^ 4 + 4 * (1 - x) ^ 2 * t) by linarith
    have hslope : 0 ≤ (118 / 100 : ℝ) ^ 2 * 2 * (1 + 4 * x + x ^ 2) + 4 * (1 - x) ^ 2 := by positivity
    by_cases hx_sm : x ≤ 121 / 800
    · have h1 := mul_nonneg hslope (by linarith : 0 ≤ x - t)
      have h2 := poly_H1_nonneg hx0 hx_sm
      linarith
    · have h1 := mul_nonneg hslope (by linarith : 0 ≤ 121 / 800 - t)
      have h2 := poly_H2_nonneg (le_of_not_ge hx_sm)
      linarith
  · have hs_gt : 1 < s := lt_of_not_ge hs1
    have hcos_neg : Real.cos |u| < 0 := by
      rw [Real.cos_abs]; linarith
    have habsu_gt : Real.pi / 2 < |u| := by
      by_contra hle
      push Not at hle
      have hnn := Real.cos_nonneg_of_mem_Icc ⟨by linarith [abs_nonneg u, Real.pi_pos], hle⟩
      linarith
    have habsu_ge : s + 1 / 2 ≤ |u| := by
      have hsin_eq : s - 1 = Real.sin (|u| - Real.pi / 2) := by
        rw [Real.sin_sub_pi_div_two, Real.cos_abs]; dsimp only [s]; ring
      have hsin_le : Real.sin (|u| - Real.pi / 2) ≤ |u| - Real.pi / 2 :=
        sin_le_self_of_nonneg (by linarith)
      have hpi := Real.pi_gt_three
      linarith
    have hx_s : x * (s + 1 / 2) ^ 2 ≤ 121 / 400 := by
      have hsq : (s + 1 / 2) ^ 2 ≤ u ^ 2 := by
        have := pow_le_pow_left₀ (by linarith : 0 ≤ s + 1 / 2) habsu_ge 2
        rwa [sq_abs] at this
      have := mul_le_mul_of_nonneg_left hsq hx0
      linarith
    have hx_le : x ≤ 121 / 900 := by
      have h94 : (9 / 4 : ℝ) ≤ (s + 1 / 2) ^ 2 := by nlinarith only [hs_gt]
      nlinarith only [hx0, hx_s, h94]
    -- Upper bound `(1 - x)^2 + 2*x*s = 1 + x*(2*s - 2 + x) ≤ 1 + (35/100)*x*(s+1/2)^2 ≤ 1 + 4235/40000`
    have hnum_ub : (1 - x) ^ 2 + 2 * (x * s) ≤ 1106 / 1000 := by
      have h1 : 2 * s - 2 + x ≤ (35 / 100 : ℝ) * (s + 1 / 2) ^ 2 := by
        nlinarith only [hx_le, sq_nonneg (s - 33 / 14)]
      have h2 : x * (2 * s - 2 + x) ≤ (35 / 100 : ℝ) * (x * (s + 1 / 2) ^ 2) := by
        nlinarith only [hx0, h1]
      nlinarith only [hx_s, h2]
    -- Lower bound `P2 ≥ 88 / 100`
    have hP2_lb : 88 / 100 ≤ (1 + x + x ^ 2) ^ 2 - 2 * (1 + 4 * x + x ^ 2) * (x * s) + 4 * (x * s) ^ 2 := by
      have hxs1 : 2 * x * (s - 1) ≤ (8 / 25 : ℝ) * (x * (s + 1 / 2) ^ 2) := by
        have h6 : (25 / 4 : ℝ) * (s - 1) ≤ (s + 1 / 2) ^ 2 := by
          have hprod : 0 ≤ (2 - s) * (13 / 4 - s) := mul_nonneg (by linarith only [hs2]) (by linarith only [hs2])
          nlinarith only [hprod]
        nlinarith only [hx0, h6]
      have hrew : (1 + x + x ^ 2) ^ 2 - 2 * (1 + 4 * x + x ^ 2) * (x * s) + 4 * (x * s) ^ 2 =
          1 - 2 * x * (s - 1) + x ^ 2 * (3 - 8 * s + 4 * s ^ 2) + 2 * x ^ 3 * (1 - s) + x ^ 4 := by ring
      rw [hrew]
      have h384 : -1 ≤ 3 - 8 * s + 4 * s ^ 2 := by nlinarith only [sq_nonneg (2 * s - 2)]
      have h1ms : -1 ≤ 1 - s := by linarith only [hs2]
      have hx2 : x ^ 2 ≤ (121 / 900 : ℝ) ^ 2 := by nlinarith only [hx0, hx_le]
      have hx3 : x ^ 3 ≤ (121 / 900 : ℝ) ^ 3 := pow_le_pow_left₀ hx0 hx_le 3
      have hterm2 : -(121 / 900 : ℝ) ^ 2 ≤ x ^ 2 * (3 - 8 * s + 4 * s ^ 2) := by
        nlinarith only [sq_nonneg x, hx2, h384]
      have hterm3 : -2 * (121 / 900 : ℝ) ^ 3 ≤ 2 * x ^ 3 * (1 - s) := by
        nlinarith only [pow_nonneg hx0 3, hx3, h1ms]
      nlinarith only [hx_s, hxs1, hterm2, hterm3, pow_nonneg hx0 4]
    have hnum_nn : 0 ≤ (1 - x) ^ 2 + 2 * (x * s) := by positivity
    nlinarith only [hnum_nn, hnum_ub, hP2_lb]

-- ---- Section 4D: Gaussian Integrals & Primary Peak `ε_0` Lower Bound ----


-- ---- Section 4E: Small `1 ≤ j ≤ J0` on Primary Peak (`ε_1`) ----

private lemma norm_one_sub_sq_div_P_le_all {x u : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hxu : x * u ^ 2 ≤ (11 / 20 : ℝ) ^ 2) :
    ‖((1 : ℂ) - (x : ℂ) * Complex.exp ((u : ℂ) * Complex.I)) ^ 2 /
      ((1 : ℂ) + (x : ℂ) * Complex.exp ((u : ℂ) * Complex.I) +
        (x : ℂ) ^ 2 * Complex.exp (2 * (u : ℂ) * Complex.I))‖ ≤ 118 / 100 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  set k : ℤ := ⌊u / (2 * Real.pi) + 1 / 2⌋
  set u' : ℝ := u - (k : ℝ) * (2 * Real.pi)
  have hfl : (k : ℝ) ≤ u / (2 * Real.pi) + 1 / 2 := Int.floor_le _
  have hlt : u / (2 * Real.pi) + 1 / 2 < (k : ℝ) + 1 := Int.lt_floor_add_one _
  have hu'_pi : |u'| ≤ Real.pi := by
    rw [abs_le]
    have h1 : (k : ℝ) * (2 * Real.pi) ≤ (u / (2 * Real.pi) + 1 / 2) * (2 * Real.pi) :=
      mul_le_mul_of_nonneg_right hfl (by positivity)
    have h2 : (u / (2 * Real.pi) + 1 / 2) * (2 * Real.pi) ≤ ((k : ℝ) + 1) * (2 * Real.pi) :=
      mul_le_mul_of_nonneg_right hlt.le (by positivity)
    have h3 : (u / (2 * Real.pi) + 1 / 2) * (2 * Real.pi) = u + Real.pi := by field_simp [hpi.ne']
    rw [h3] at h1 h2
    exact ⟨by linarith, by linarith⟩
  have hu'_le : |u'| ≤ |u| := by
    by_cases hk0 : k = 0
    · simp [u', hk0]
    · suffices Real.pi ≤ |u| by linarith
      by_contra hlt'
      push Not at hlt'
      have habs := abs_lt.mp hlt'
      have hdiv1 : -(1 / 2 : ℝ) < u / (2 * Real.pi) := by
        rw [lt_div_iff₀ (by positivity : 0 < 2 * Real.pi)]; linarith
      have hdiv2 : u / (2 * Real.pi) < 1 / 2 := by
        rw [div_lt_iff₀ (by positivity : 0 < 2 * Real.pi)]; linarith
      have hk_eq : k = 0 := Int.floor_eq_zero_iff.mpr ⟨by linarith, by linarith⟩
      exact hk0 hk_eq
  have hxu' : x * u' ^ 2 ≤ (11 / 20 : ℝ) ^ 2 := by
    have hsq : u' ^ 2 ≤ u ^ 2 := sq_le_sq.mpr hu'_le
    exact le_trans (mul_le_mul_of_nonneg_left hsq hx0) hxu
  have hexp1 : Complex.exp ((u' : ℂ) * Complex.I) = Complex.exp ((u : ℂ) * Complex.I) := by
    have harg : (u' : ℂ) * Complex.I = (u : ℂ) * Complex.I + (((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) := by
      dsimp only [u']; push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hexp2 : Complex.exp (2 * (u' : ℂ) * Complex.I) = Complex.exp (2 * (u : ℂ) * Complex.I) := by
    rw [show 2 * (u' : ℂ) * Complex.I = (u' : ℂ) * Complex.I + (u' : ℂ) * Complex.I by ring,
        show 2 * (u : ℂ) * Complex.I = (u : ℂ) * Complex.I + (u : ℂ) * Complex.I by ring,
        Complex.exp_add, Complex.exp_add, hexp1]
  rw [← hexp1, ← hexp2]
  exact norm_one_sub_sq_div_P_le hx0 hx1 hu'_pi hxu'

private lemma sin_ge_sub_cube_div_six {x : ℝ} (hx0 : 0 ≤ x) : x - x ^ 3 / 6 ≤ Real.sin x := by
  have h1 : ∀ t : ℝ, 0 ≤ t → 0 ≤ Real.cos t - 1 + t ^ 2 / 2 := by
    intro t ht
    have hmono : MonotoneOn (fun y : ℝ => Real.cos y - 1 + y ^ 2 / 2) (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact ((Real.continuous_cos.sub continuous_const).add ((continuous_pow 2).div_const 2)).continuousOn
      · intro y _
        exact ((((Real.hasDerivAt_cos y).sub_const 1).add
          ((hasDerivAt_pow 2 y).div_const 2)).differentiableAt).differentiableWithinAt
      · intro y hy
        rw [interior_Ici] at hy
        have hd : HasDerivAt (fun y : ℝ => Real.cos y - 1 + y ^ 2 / 2) (-Real.sin y + ↑2 * y ^ (2 - 1) / 2) y :=
          ((Real.hasDerivAt_cos y).sub_const 1).add ((hasDerivAt_pow 2 y).div_const 2)
        rw [hd.deriv]; simp only [Nat.reduceSub, pow_one]
        linarith [Real.sin_le hy.le]
    have := hmono (Set.mem_Ici.mpr (le_refl 0)) ht ht
    simpa using this
  have hmono2 : MonotoneOn (fun y : ℝ => Real.sin y - y + y ^ 3 / 6) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact ((Real.continuous_sin.sub continuous_id).add ((continuous_pow 3).div_const 6)).continuousOn
    · intro y _
      exact ((((Real.hasDerivAt_sin y).sub (hasDerivAt_id' y)).add
        ((hasDerivAt_pow 3 y).div_const 6)).differentiableAt).differentiableWithinAt
    · intro y hy
      rw [interior_Ici] at hy
      have hd : HasDerivAt (fun y : ℝ => Real.sin y - y + y ^ 3 / 6) (Real.cos y - 1 + ↑3 * y ^ (3 - 1) / 6) y :=
        ((Real.hasDerivAt_sin y).sub (hasDerivAt_id' y)).add ((hasDerivAt_pow 3 y).div_const 6)
      rw [hd.deriv]; simp only [Nat.reduceSub]
      have := h1 y hy.le; linarith
  have := hmono2 (Set.mem_Ici.mpr (le_refl 0)) hx0 hx0
  simp only [Real.sin_zero, sub_zero, zero_pow (by norm_num : 3 ≠ 0), zero_div, add_zero] at this
  linarith

private lemma norm_one_sub_pow_sq {r θ : ℝ} (hr0 : 0 < r) (a : ℕ) :
    ‖(1 : ℂ) - ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ a‖ ^ 2 =
      4 * r ^ a * (Real.sinh ((a : ℝ) * (-(1 / 2 : ℝ) * Real.log r)) ^ 2 +
        Real.sin ((a : ℝ) * (θ / 2)) ^ 2) := by
  set u : ℝ := -(1 / 2 : ℝ) * Real.log r
  have hpow : ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ a =
      ((r ^ a : ℝ) : ℂ) * Complex.exp ((((a : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
    rw [mul_pow, ← Complex.exp_nat_mul]; push_cast; congr 2; ring
  rw [hpow, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero,
    Complex.sub_im, Complex.one_im, Complex.mul_im]
  have hsc := Real.sin_sq_add_cos_sq ((a : ℝ) * θ)
  have hcos2 : 1 - Real.cos ((a : ℝ) * θ) = 2 * Real.sin ((a : ℝ) * (θ / 2)) ^ 2 := by
    have h1 := Real.cos_two_mul ((a : ℝ) * (θ / 2))
    have h2 := Real.sin_sq_add_cos_sq ((a : ℝ) * (θ / 2))
    rw [show 2 * ((a : ℝ) * (θ / 2)) = (a : ℝ) * θ by ring] at h1
    linarith
  have hsinh : 4 * r ^ a * Real.sinh ((a : ℝ) * u) ^ 2 = (1 - r ^ a) ^ 2 := by
    rw [Real.sinh_eq]
    have hexp_ra : Real.exp (-(2 * ((a : ℝ) * u))) = r ^ a := by
      have harg : -(2 * ((a : ℝ) * u)) = (a : ℝ) * Real.log r := by dsimp only [u]; ring
      rw [harg, Real.exp_nat_mul, Real.exp_log hr0]
    have h1 : Real.exp ((a : ℝ) * u) * Real.exp (-((a : ℝ) * u)) = 1 := by
      rw [← Real.exp_add]; simp
    have h2 : Real.exp (-(2 * ((a : ℝ) * u))) * (Real.exp ((a : ℝ) * u)) ^ 2 = 1 := by
      rw [sq, ← Real.exp_add, ← Real.exp_add,
          show -(2 * ((a : ℝ) * u)) + ((a : ℝ) * u + (a : ℝ) * u) = 0 by ring, Real.exp_zero]
    have h3 : Real.exp (-(2 * ((a : ℝ) * u))) * (Real.exp (-((a : ℝ) * u))) ^ 2 = (r ^ a) ^ 2 := by
      rw [sq, ← Real.exp_add, ← Real.exp_add, ← hexp_ra, sq, ← Real.exp_add]
      congr 1; ring
    calc 4 * r ^ a * ((Real.exp ((a : ℝ) * u) - Real.exp (-((a : ℝ) * u))) / 2) ^ 2
        = Real.exp (-(2 * ((a : ℝ) * u))) * (Real.exp ((a : ℝ) * u)) ^ 2 -
            2 * r ^ a * (Real.exp ((a : ℝ) * u) * Real.exp (-((a : ℝ) * u))) +
            Real.exp (-(2 * ((a : ℝ) * u))) * (Real.exp (-((a : ℝ) * u))) ^ 2 := by
          rw [hexp_ra]; ring
      _ = 1 - 2 * r ^ a * 1 + (r ^ a) ^ 2 := by rw [h1, h2, h3]
      _ = (1 - r ^ a) ^ 2 := by ring
  have hsq_eq : (1 - r ^ a * Real.cos ((a : ℝ) * θ)) * (1 - r ^ a * Real.cos ((a : ℝ) * θ)) +
      (0 - (r ^ a * Real.sin ((a : ℝ) * θ) + 0)) * (0 - (r ^ a * Real.sin ((a : ℝ) * θ) + 0)) =
      (1 - r ^ a) ^ 2 + 2 * r ^ a * (1 - Real.cos ((a : ℝ) * θ)) +
        (r ^ a) ^ 2 * (Real.sin ((a : ℝ) * θ) ^ 2 + Real.cos ((a : ℝ) * θ) ^ 2 - 1) := by ring
  rw [hsq_eq, hsc, hcos2, ← hsinh]; ring

private lemma sinh_ge_self {x : ℝ} (hx : 0 ≤ x) : x ≤ Real.sinh x := by
  have hmono : MonotoneOn (fun y : ℝ => Real.sinh y - y) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (Real.continuous_sinh.sub continuous_id).continuousOn
    · intro y _; exact (((Real.hasDerivAt_sinh y).sub (hasDerivAt_id' y)).differentiableAt).differentiableWithinAt
    · intro y _
      have hd : HasDerivAt (fun y : ℝ => Real.sinh y - y) (Real.cosh y - 1) y :=
        (Real.hasDerivAt_sinh y).sub (hasDerivAt_id' y)
      rw [hd.deriv]
      linarith [Real.one_le_cosh y]
  have := hmono (Set.mem_Ici.mpr (le_refl 0)) hx hx
  simpa using this

private lemma sinh_sq_add_sin_sq_ratio_of_le_u {a b u v : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hu : 0 < u) (hv : |v| ≤ u) :
    (Real.sinh (a * u) ^ 2 + Real.sin (a * v) ^ 2) /
      (Real.sinh (b * u) ^ 2 + Real.sin (b * v) ^ 2) ≤ (a / b) ^ 2 := by
  suffices h : ∀ w : ℝ, 0 ≤ w → w ≤ u →
      (Real.sinh (a * u) ^ 2 + Real.sin (a * w) ^ 2) /
        (Real.sinh (b * u) ^ 2 + Real.sin (b * w) ^ 2) ≤ (a / b) ^ 2 by
    have hsq : ∀ t : ℝ, Real.sin (t * |v|) ^ 2 = Real.sin (t * v) ^ 2 := by
      intro t; rcases le_total 0 v with hv0 | hv0
      · rw [abs_of_nonneg hv0]
      · rw [abs_of_nonpos hv0, mul_neg, Real.sin_neg, neg_sq]
    simpa [hsq] using h |v| (abs_nonneg v) hv
  intro w hw0 hwu
  have hxc : ∀ x : ℝ, 0 ≤ x → 0 ≤ x * Real.cosh x - Real.sinh x := by
    intro x hx
    have hmono : MonotoneOn (fun y : ℝ => y * Real.cosh y - Real.sinh y) (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact ((continuous_id.mul Real.continuous_cosh).sub Real.continuous_sinh).continuousOn
      · intro y _
        exact ((((hasDerivAt_id' y).mul (Real.hasDerivAt_cosh y)).sub
          (Real.hasDerivAt_sinh y)).differentiableAt).differentiableWithinAt
      · intro y hy
        rw [interior_Ici] at hy
        have hd : HasDerivAt (fun y : ℝ => y * Real.cosh y - Real.sinh y)
            (1 * Real.cosh y + y * Real.sinh y - Real.cosh y) y :=
          ((hasDerivAt_id' y).mul (Real.hasDerivAt_cosh y)).sub (Real.hasDerivAt_sinh y)
        rw [hd.deriv]
        have : 1 * Real.cosh y + y * Real.sinh y - Real.cosh y = y * Real.sinh y := by ring
        rw [this]; exact mul_nonneg hy.le (Real.sinh_nonneg_iff.mpr hy.le)
    have := hmono (Set.mem_Ici.mpr (le_refl 0)) hx hx
    simpa using this
  have hg1_mono : MonotoneOn (fun x : ℝ => (1 / 2 : ℝ) * x * Real.sinh x - Real.cosh x + 1) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact ((((continuous_const.mul continuous_id).mul Real.continuous_sinh).sub
        Real.continuous_cosh).add continuous_const).continuousOn
    · intro x _
      have hd1 := ((hasDerivAt_id' x).const_mul (1 / 2 : ℝ)).mul (Real.hasDerivAt_sinh x)
      exact (((hd1.sub (Real.hasDerivAt_cosh x)).add_const 1).differentiableAt).differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hd : HasDerivAt (fun x : ℝ => (1 / 2 : ℝ) * x * Real.sinh x - Real.cosh x + 1)
          ((1 / 2 : ℝ) * 1 * Real.sinh x + (1 / 2 : ℝ) * x * Real.cosh x - Real.sinh x) x :=
        ((((hasDerivAt_id' x).const_mul (1 / 2 : ℝ)).mul (Real.hasDerivAt_sinh x)).sub
          (Real.hasDerivAt_cosh x)).add_const 1
      rw [hd.deriv]; linarith [hxc x hx.le]
  have hk_nn : ∀ x : ℝ, 0 ≤ x → 0 ≤ (x * Real.cosh x - Real.sinh x) + (x * Real.cos x - Real.sin x) := by
    intro x hx
    have hmono : MonotoneOn (fun y : ℝ => (y * Real.cosh y - Real.sinh y) + (y * Real.cos y - Real.sin y))
        (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact (((continuous_id.mul Real.continuous_cosh).sub Real.continuous_sinh).add
          ((continuous_id.mul Real.continuous_cos).sub Real.continuous_sin)).continuousOn
      · intro y _
        have d1 := ((hasDerivAt_id' y).mul (Real.hasDerivAt_cosh y)).sub (Real.hasDerivAt_sinh y)
        have d2 := ((hasDerivAt_id' y).mul (Real.hasDerivAt_cos y)).sub (Real.hasDerivAt_sin y)
        exact ((d1.add d2).differentiableAt).differentiableWithinAt
      · intro y hy
        rw [interior_Ici] at hy
        have hd : HasDerivAt (fun y : ℝ => (y * Real.cosh y - Real.sinh y) + (y * Real.cos y - Real.sin y))
            ((1 * Real.cosh y + y * Real.sinh y - Real.cosh y) +
              (1 * Real.cos y + y * -Real.sin y - Real.cos y)) y :=
          (((hasDerivAt_id' y).mul (Real.hasDerivAt_cosh y)).sub (Real.hasDerivAt_sinh y)).add
            (((hasDerivAt_id' y).mul (Real.hasDerivAt_cos y)).sub (Real.hasDerivAt_sin y))
        rw [hd.deriv]
        have : (1 * Real.cosh y + y * Real.sinh y - Real.cosh y) +
            (1 * Real.cos y + y * -Real.sin y - Real.cos y) = y * (Real.sinh y - Real.sin y) := by ring
        rw [this]
        exact mul_nonneg hy.le (by linarith [Real.sin_le hy.le, sinh_ge_self hy.le])
    have := hmono (Set.mem_Ici.mpr (le_refl 0)) hx hx
    simpa using this
  have hg12_nn : ∀ x : ℝ, 0 ≤ x →
      0 ≤ ((1 / 2 : ℝ) * x * Real.sinh x - Real.cosh x + 1) +
        ((1 / 2 : ℝ) * x * Real.sin x + Real.cos x - 1) := by
    intro x hx
    have hmono : MonotoneOn (fun y : ℝ => ((1 / 2 : ℝ) * y * Real.sinh y - Real.cosh y + 1) +
        ((1 / 2 : ℝ) * y * Real.sin y + Real.cos y - 1)) (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact (((((continuous_const.mul continuous_id).mul Real.continuous_sinh).sub
          Real.continuous_cosh).add continuous_const).add
          ((((continuous_const.mul continuous_id).mul Real.continuous_sin).add
          Real.continuous_cos).sub continuous_const)).continuousOn
      · intro y _
        have d1 := ((((hasDerivAt_id' y).const_mul (1 / 2 : ℝ)).mul (Real.hasDerivAt_sinh y)).sub
          (Real.hasDerivAt_cosh y)).add_const 1
        have d2 := ((((hasDerivAt_id' y).const_mul (1 / 2 : ℝ)).mul (Real.hasDerivAt_sin y)).add
          (Real.hasDerivAt_cos y)).sub_const 1
        exact ((d1.add d2).differentiableAt).differentiableWithinAt
      · intro y hy
        rw [interior_Ici] at hy
        have d1 := ((((hasDerivAt_id' y).const_mul (1 / 2 : ℝ)).mul (Real.hasDerivAt_sinh y)).sub
          (Real.hasDerivAt_cosh y)).add_const 1
        have d2 := ((((hasDerivAt_id' y).const_mul (1 / 2 : ℝ)).mul (Real.hasDerivAt_sin y)).add
          (Real.hasDerivAt_cos y)).sub_const 1
        have hd : HasDerivAt (fun y : ℝ => ((1 / 2 : ℝ) * y * Real.sinh y - Real.cosh y + 1) +
            ((1 / 2 : ℝ) * y * Real.sin y + Real.cos y - 1)) _ y := d1.add d2
        rw [hd.deriv]; linarith [hk_nn y hy.le]
    have := hmono (Set.mem_Ici.mpr (le_refl 0)) hx hx
    simpa using this
  have hF_mono : MonotoneOn (fun t : ℝ => (Real.sinh (t * u) ^ 2 + Real.sin (t * w) ^ 2) / t ^ 2)
      (Set.Ioi 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    · apply ContinuousOn.div
      · exact (((Real.continuous_sinh.comp (continuous_id.mul continuous_const)).pow 2).add
          ((Real.continuous_sin.comp (continuous_id.mul continuous_const)).pow 2)).continuousOn
      · exact (continuous_pow 2).continuousOn
      · intro t ht; exact pow_ne_zero 2 (Set.mem_Ioi.mp ht).ne'
    · intro t ht
      rw [interior_Ioi] at ht
      have d1 := ((Real.hasDerivAt_sinh (t * u)).comp t ((hasDerivAt_id' t).mul_const u)).pow 2
      have d2 := ((Real.hasDerivAt_sin (t * w)).comp t ((hasDerivAt_id' t).mul_const w)).pow 2
      exact (((d1.add d2).div (hasDerivAt_pow 2 t) (pow_ne_zero 2 ht.ne')).differentiableAt).differentiableWithinAt
    · intro t ht
      rw [interior_Ioi] at ht
      have htpos : 0 < t := ht
      have d1 := ((Real.hasDerivAt_sinh (t * u)).comp t ((hasDerivAt_id' t).mul_const u)).pow 2
      have d2 := ((Real.hasDerivAt_sin (t * w)).comp t ((hasDerivAt_id' t).mul_const w)).pow 2
      have hd : HasDerivAt (fun t : ℝ => (Real.sinh (t * u) ^ 2 + Real.sin (t * w) ^ 2) / t ^ 2) _ t :=
        (d1.add d2).div (hasDerivAt_pow 2 t) (pow_ne_zero 2 htpos.ne')
      rw [hd.deriv]
      apply div_nonneg _ (sq_nonneg _)
      have hX : 0 ≤ 2 * t * w := by positivity
      have hXY : 2 * t * w ≤ 2 * t * u := by nlinarith
      have hge1 := hg1_mono hX (le_trans hX hXY) hXY
      have hge2 := hg12_nn (2 * t * w) hX
      have hsh2 := Real.sinh_two_mul (t * u)
      have hsn2 := Real.sin_two_mul (t * w)
      have hch2 := Real.cosh_two_mul (t * u)
      have hchsq := Real.cosh_sq' (t * u)
      have hcs2 := Real.cos_two_mul (t * w)
      have hscw := Real.sin_sq_add_cos_sq (t * w)
      rw [show 2 * (t * u) = 2 * t * u by ring] at hsh2 hch2
      rw [show 2 * (t * w) = 2 * t * w by ring] at hsn2 hcs2
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, one_mul, Function.comp_apply, Pi.add_apply, Pi.pow_apply]
      have hch_eq : Real.cosh (2 * t * u) = 2 * Real.sinh (t * u) ^ 2 + 1 := by
        linarith only [hch2, hchsq]
      have hcs_eq : Real.cos (2 * t * w) = 1 - 2 * Real.sin (t * w) ^ 2 := by
        linarith only [hcs2, hscw]
      have hid : ((2 * Real.sinh (t * u) * (Real.cosh (t * u) * u) +
            2 * Real.sin (t * w) * (Real.cos (t * w) * w)) * t ^ 2 -
            (Real.sinh (t * u) ^ 2 + Real.sin (t * w) ^ 2) * (2 * t)) =
          t * (((1 / 2 : ℝ) * (2 * t * u) * Real.sinh (2 * t * u) - Real.cosh (2 * t * u) + 1) +
            ((1 / 2 : ℝ) * (2 * t * w) * Real.sin (2 * t * w) + Real.cos (2 * t * w) - 1)) := by
        rw [hsh2, hsn2, hch_eq, hcs_eq]; ring
      rw [hid]
      exact mul_nonneg htpos.le (by linarith)
  have hFab := hF_mono ha (lt_of_lt_of_le ha hab) hab
  have hb_pos : 0 < b := lt_of_lt_of_le ha hab
  have hden_pos : 0 < Real.sinh (b * u) ^ 2 + Real.sin (b * w) ^ 2 := by
    have : 0 < Real.sinh (b * u) := Real.sinh_pos_iff.mpr (mul_pos hb_pos hu)
    positivity
  rw [div_le_iff₀ hden_pos]
  have hmul := mul_le_mul_of_nonneg_left hFab (sq_nonneg a)
  have hL : a ^ 2 * ((Real.sinh (a * u) ^ 2 + Real.sin (a * w) ^ 2) / a ^ 2) =
      Real.sinh (a * u) ^ 2 + Real.sin (a * w) ^ 2 := by field_simp [ha.ne']
  have hR : a ^ 2 * ((Real.sinh (b * u) ^ 2 + Real.sin (b * w) ^ 2) / b ^ 2) =
      (a / b) ^ 2 * (Real.sinh (b * u) ^ 2 + Real.sin (b * w) ^ 2) := by ring
  linarith

private lemma sin_ratio_ge_div {a b c : ℝ} (ha : 0 < a) (hab : a ≤ b) (hc : 0 < c)
    (hbc : b * c < Real.pi / 2) :
    a / b ≤ Real.sin (a * c) / Real.sin (b * c) := by
  have hb_pos : 0 < b := lt_of_lt_of_le ha hab
  have hsc : ∀ x : ℝ, 0 ≤ x → x ≤ Real.pi / 2 → x * Real.cos x - Real.sin x ≤ 0 := by
    intro x hx0 hx1
    have hanti : AntitoneOn (fun y : ℝ => y * Real.cos y - Real.sin y) (Set.Icc 0 (Real.pi / 2)) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc 0 (Real.pi / 2))
      · exact ((continuous_id.mul Real.continuous_cos).sub Real.continuous_sin).continuousOn
      · intro y _
        exact ((((hasDerivAt_id' y).mul (Real.hasDerivAt_cos y)).sub
          (Real.hasDerivAt_sin y)).differentiableAt).differentiableWithinAt
      · intro y hy
        rw [interior_Icc] at hy
        have hd : HasDerivAt (fun y : ℝ => y * Real.cos y - Real.sin y)
            (1 * Real.cos y + y * -Real.sin y - Real.cos y) y :=
          ((hasDerivAt_id' y).mul (Real.hasDerivAt_cos y)).sub (Real.hasDerivAt_sin y)
        rw [hd.deriv]
        have hs := Real.sin_nonneg_of_nonneg_of_le_pi hy.1.le (by linarith [hy.2, Real.pi_pos])
        nlinarith only [hy.1, hs]
    have := hanti ⟨le_refl 0, by positivity⟩ ⟨hx0, hx1⟩ hx0
    simpa using this
  have hanti : AntitoneOn (fun t : ℝ => Real.sin t / t) (Set.Ioo 0 (Real.pi / 2)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioo 0 (Real.pi / 2))
    · exact ContinuousOn.div Real.continuous_sin.continuousOn continuous_id.continuousOn
        (fun t ht => (Set.mem_Ioo.mp ht).1.ne')
    · intro t ht
      rw [interior_Ioo] at ht
      exact (((Real.hasDerivAt_sin t).div (hasDerivAt_id' t) ht.1.ne').differentiableAt).differentiableWithinAt
    · intro t ht
      rw [interior_Ioo] at ht
      have hd : HasDerivAt (fun t : ℝ => Real.sin t / t) ((Real.cos t * t - Real.sin t * 1) / t ^ 2) t :=
        (Real.hasDerivAt_sin t).div (hasDerivAt_id' t) ht.1.ne'
      rw [hd.deriv]
      apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
      have := hsc t ht.1.le ht.2.le; linarith
  have hac_mem : a * c ∈ Set.Ioo 0 (Real.pi / 2) := ⟨mul_pos ha hc, lt_of_le_of_lt (mul_le_mul_of_nonneg_right hab hc.le) hbc⟩
  have hbc_mem : b * c ∈ Set.Ioo 0 (Real.pi / 2) := ⟨mul_pos hb_pos hc, hbc⟩
  have hle := hanti hac_mem hbc_mem (mul_le_mul_of_nonneg_right hab hc.le)
  have hsb_pos : 0 < Real.sin (b * c) := Real.sin_pos_of_pos_of_lt_pi (mul_pos hb_pos hc) (by linarith [Real.pi_pos])
  rw [div_le_div_iff₀ hb_pos hsb_pos]
  have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle (mul_pos ha hc).le) (mul_pos hb_pos hc).le
  have hL : a * c * (Real.sin (b * c) / (b * c)) * (b * c) = a * c * Real.sin (b * c) := by
    field_simp [(mul_pos hb_pos hc).ne']
  have hR : a * c * (Real.sin (a * c) / (a * c)) * (b * c) = Real.sin (a * c) * (b * c) := by
    field_simp [(mul_pos ha hc).ne']
  rw [hL, hR] at hmul
  nlinarith

private lemma sinh_sq_add_sin_sq_ratio_of_le_c {a b u v c : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hu : 0 < u) (hc : 0 < c) (hbc : b * c < Real.pi / 2) (hvc : |v| ≤ c) :
    (Real.sinh (a * u) ^ 2 + Real.sin (a * v) ^ 2) /
      (Real.sinh (b * u) ^ 2 + Real.sin (b * v) ^ 2) ≤ (Real.sin (a * c) / Real.sin (b * c)) ^ 2 := by
  have hb_pos : 0 < b := lt_of_lt_of_le ha hab
  have hsb_pos : 0 < Real.sin (b * c) := Real.sin_pos_of_pos_of_lt_pi (mul_pos hb_pos hc) (by linarith [Real.pi_pos])
  have hsa_nn : 0 ≤ Real.sin (a * c) := Real.sin_nonneg_of_nonneg_of_le_pi (mul_pos ha hc).le
    (by linarith [mul_le_mul_of_nonneg_right hab hc.le, Real.pi_pos])
  set M : ℝ := Real.sin (a * c) / Real.sin (b * c)
  have hM_ge : a / b ≤ M := sin_ratio_ge_div ha hab hc hbc
  have hsinh_le : Real.sinh (a * u) ^ 2 ≤ M ^ 2 * Real.sinh (b * u) ^ 2 := by
    have h0 := sinh_sq_add_sin_sq_ratio_of_le_u ha hab hu (by simp [hu.le] : |(0 : ℝ)| ≤ u)
    simp only [mul_zero, Real.sin_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at h0
    have hsb_u : 0 < Real.sinh (b * u) ^ 2 := sq_pos_of_pos (Real.sinh_pos_iff.mpr (mul_pos hb_pos hu))
    have h1 : Real.sinh (a * u) ^ 2 ≤ (a / b) ^ 2 * Real.sinh (b * u) ^ 2 := (div_le_iff₀ hsb_u).mp h0
    have h2 : (a / b) ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (by positivity) hM_ge 2
    nlinarith [hsb_u]
  have hsin_le : Real.sin (a * v) ^ 2 ≤ M ^ 2 * Real.sin (b * v) ^ 2 := by
    have hsq : ∀ t : ℝ, Real.sin (t * |v|) ^ 2 = Real.sin (t * v) ^ 2 := by
      intro t; rcases le_total 0 v with hv0 | hv0
      · rw [abs_of_nonneg hv0]
      · rw [abs_of_nonpos hv0, mul_neg, Real.sin_neg, neg_sq]
    rw [← hsq a, ← hsq b]
    set w : ℝ := |v|
    by_cases hw0 : w = 0
    · simp [hw0]
    have hw_pos : 0 < w := lt_of_le_of_ne (abs_nonneg v) (Ne.symm hw0)
    have hcot_anti : AntitoneOn (fun t : ℝ => t * Real.cos t / Real.sin t) (Set.Ioo 0 (Real.pi / 2)) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ioo 0 (Real.pi / 2))
      · exact ContinuousOn.div (continuous_id.mul Real.continuous_cos).continuousOn
          Real.continuous_sin.continuousOn (fun t ht =>
            (Real.sin_pos_of_pos_of_lt_pi (Set.mem_Ioo.mp ht).1 (by linarith [(Set.mem_Ioo.mp ht).2, Real.pi_pos])).ne')
      · intro t ht
        rw [interior_Ioo] at ht
        have hsne := (Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, Real.pi_pos])).ne'
        exact ((((hasDerivAt_id' t).mul (Real.hasDerivAt_cos t)).div
          (Real.hasDerivAt_sin t) hsne).differentiableAt).differentiableWithinAt
      · intro t ht
        rw [interior_Ioo] at ht
        have hsp := Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, Real.pi_pos])
        have hd : HasDerivAt (fun t : ℝ => t * Real.cos t / Real.sin t) _ t :=
          ((hasDerivAt_id' t).mul (Real.hasDerivAt_cos t)).div (Real.hasDerivAt_sin t) hsp.ne'
        rw [hd.deriv]
        apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
        have h1 := Real.sin_sq_add_cos_sq t
        have h2 := Real.sin_le ht.1.le
        have h3 := Real.cos_le_one t
        have hnum : (1 * Real.cos t + t * -Real.sin t) * Real.sin t - t * Real.cos t * Real.cos t =
            Real.cos t * Real.sin t - t := by linear_combination -t * h1
        simp only [Pi.mul_apply]
        rw [hnum]
        nlinarith only [hsp, h2, h3]
    have hrat_mono : MonotoneOn (fun y : ℝ => Real.sin (a * y) / Real.sin (b * y)) (Set.Icc w c) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc w c)
      · exact ContinuousOn.div (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn
          (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn
          (fun y hy => (Real.sin_pos_of_pos_of_lt_pi (mul_pos hb_pos (lt_of_lt_of_le hw_pos hy.1))
            (by linarith [mul_le_mul_of_nonneg_left hy.2 hb_pos.le, Real.pi_pos])).ne')
      · intro y hy
        rw [interior_Icc] at hy
        have hy_pos : 0 < y := lt_trans hw_pos hy.1
        have hsb := (Real.sin_pos_of_pos_of_lt_pi (mul_pos hb_pos hy_pos)
          (by linarith [mul_le_mul_of_nonneg_left hy.2.le hb_pos.le, Real.pi_pos])).ne'
        have da := (Real.hasDerivAt_sin (a * y)).comp y ((hasDerivAt_id' y).const_mul a)
        have db := (Real.hasDerivAt_sin (b * y)).comp y ((hasDerivAt_id' y).const_mul b)
        exact ((da.div db hsb).differentiableAt).differentiableWithinAt
      · intro y hy
        rw [interior_Icc] at hy
        have hy_pos : 0 < y := lt_trans hw_pos hy.1
        have hby_lt : b * y < Real.pi / 2 := lt_trans (mul_lt_mul_of_pos_left hy.2 hb_pos) hbc
        have hay_lt : a * y < Real.pi / 2 := lt_of_le_of_lt (mul_le_mul_of_nonneg_right hab hy_pos.le) hby_lt
        have hsa := Real.sin_pos_of_pos_of_lt_pi (mul_pos ha hy_pos) (by linarith [Real.pi_pos])
        have hsb := Real.sin_pos_of_pos_of_lt_pi (mul_pos hb_pos hy_pos) (by linarith [Real.pi_pos])
        have da := (Real.hasDerivAt_sin (a * y)).comp y ((hasDerivAt_id' y).const_mul a)
        have db := (Real.hasDerivAt_sin (b * y)).comp y ((hasDerivAt_id' y).const_mul b)
        have hd : HasDerivAt (fun y : ℝ => Real.sin (a * y) / Real.sin (b * y)) _ y := da.div db hsb.ne'
        rw [hd.deriv]
        apply div_nonneg _ (sq_nonneg _)
        have hcot := hcot_anti ⟨mul_pos ha hy_pos, hay_lt⟩ ⟨mul_pos hb_pos hy_pos, hby_lt⟩
          (mul_le_mul_of_nonneg_right hab hy_pos.le)
        rw [div_le_div_iff₀ hsb hsa] at hcot
        simp only [Function.comp_apply, mul_one]
        nlinarith only [hy_pos, hcot]
    have hle := hrat_mono ⟨le_refl w, hvc⟩ ⟨hvc, le_refl c⟩ hvc
    have hsb_w : 0 < Real.sin (b * w) := Real.sin_pos_of_pos_of_lt_pi (mul_pos hb_pos hw_pos)
      (by linarith [mul_le_mul_of_nonneg_left hvc hb_pos.le, Real.pi_pos])
    have hsa_w : 0 ≤ Real.sin (a * w) := Real.sin_nonneg_of_nonneg_of_le_pi (mul_pos ha hw_pos).le
      (by linarith [mul_le_mul_of_nonneg_right hab hw_pos.le, mul_le_mul_of_nonneg_left hvc hb_pos.le, Real.pi_pos])
    have hsq_le : (Real.sin (a * w) / Real.sin (b * w)) ^ 2 ≤ M ^ 2 :=
      pow_le_pow_left₀ (div_nonneg hsa_w hsb_w.le) hle 2
    rw [div_pow, div_le_iff₀ (sq_pos_of_pos hsb_w)] at hsq_le
    exact hsq_le
  have hden_pos : 0 < Real.sinh (b * u) ^ 2 + Real.sin (b * v) ^ 2 := by
    have := Real.sinh_pos_iff.mpr (mul_pos hb_pos hu); positivity
  rw [div_le_iff₀ hden_pos]
  linarith

private lemma one_sub_q_pow_ratio_sq_le {n a b : ℕ} {r θ : ℝ} (hn : 101 ≤ n)
    (hr0 : (95183 / 100000 : ℝ) ≤ r) (hr1 : r < 1)
    (hθ : |θ| ≤ (11 / 20 : ℝ) / LSaddle n r)
    (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 3 * n) :
    r ^ (b - a) *
      (‖(1 : ℂ) - ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ a‖ /
       ‖(1 : ℂ) - ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ b‖) ^ 2 ≤
      (Real.sin ((a : ℝ) * ((44 / 100 : ℝ) / (n : ℝ))) /
       Real.sin ((b : ℝ) * ((44 / 100 : ℝ) / (n : ℝ)))) ^ 2 := by
  have hrpos : 0 < r := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  set u : ℝ := -(1 / 2 : ℝ) * Real.log r
  have hu_pos : 0 < u := by
    have := Real.log_neg hrpos hr1; dsimp only [u]; linarith
  set c : ℝ := (44 / 100 : ℝ) / (n : ℝ)
  have hc_pos : 0 < c := by positivity
  have ha_pos : (0 : ℝ) < (a : ℝ) := by positivity
  have hab_r : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
  have hbc : (b : ℝ) * c < Real.pi / 2 := by
    have hb_r : (b : ℝ) ≤ 3 * (n : ℝ) := by exact_mod_cast hb
    have h1 : (b : ℝ) * c ≤ 132 / 100 := by
      calc (b : ℝ) * c ≤ (3 * (n : ℝ)) * ((44 / 100 : ℝ) / (n : ℝ)) := mul_le_mul_of_nonneg_right hb_r hc_pos.le
        _ = 132 / 100 := by field_simp [hn_pos.ne']; ring
    linarith [Real.pi_gt_d4]
  have hrew : r ^ (b - a) *
      (‖(1 : ℂ) - ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ a‖ /
       ‖(1 : ℂ) - ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ b‖) ^ 2 =
      (Real.sinh ((a : ℝ) * u) ^ 2 + Real.sin ((a : ℝ) * (θ / 2)) ^ 2) /
      (Real.sinh ((b : ℝ) * u) ^ 2 + Real.sin ((b : ℝ) * (θ / 2)) ^ 2) := by
    rw [div_pow, norm_one_sub_pow_sq hrpos a, norm_one_sub_pow_sq hrpos b]
    have hrb : r ^ b = r ^ (b - a) * r ^ a := by rw [← pow_add, Nat.sub_add_cancel hab]
    rw [hrb]
    have hra_ne : (r ^ a : ℝ) ≠ 0 := pow_ne_zero a hrpos.ne'
    have hrba_ne : (r ^ (b - a) : ℝ) ≠ 0 := pow_ne_zero (b - a) hrpos.ne'
    have hden_ne : Real.sinh ((b : ℝ) * u) ^ 2 + Real.sin ((b : ℝ) * (θ / 2)) ^ 2 ≠ 0 := by
      have : 0 < Real.sinh ((b : ℝ) * u) := Real.sinh_pos_iff.mpr (mul_pos (lt_of_lt_of_le ha_pos hab_r) hu_pos)
      positivity
    change r ^ (b - a) * (4 * r ^ a * (Real.sinh ((a : ℝ) * u) ^ 2 + Real.sin ((a : ℝ) * (θ / 2)) ^ 2) /
        (4 * (r ^ (b - a) * r ^ a) * (Real.sinh ((b : ℝ) * u) ^ 2 + Real.sin ((b : ℝ) * (θ / 2)) ^ 2))) = _
    field_simp [hra_ne, hrba_ne, hden_ne]
  rw [hrew]
  have h1mr : 1 - r ≤ 2 * u := by
    have h1 := Real.add_one_le_exp (-(2 * u))
    have h2 : Real.exp (-(2 * u)) = r := by
      have : -(2 * u) = Real.log r := by dsimp only [u]; ring
      rw [this, Real.exp_log hrpos]
    linarith
  have hexp_neg1 : Real.exp (-1 : ℝ) ≤ 37 / 100 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
    linarith [Real.exp_one_gt_d9]
  have hrn_eq : r ^ n = Real.exp (-(2 * (n : ℝ) * u)) := by
    have : -(2 * (n : ℝ) * u) = (n : ℝ) * Real.log r := by dsimp only [u]; ring
    rw [this, Real.exp_nat_mul, Real.exp_log hrpos]
  by_cases hcase : 1 / (2 * (n : ℝ)) < u
  · have h2nu : 1 < 2 * (n : ℝ) * u := by
      have := mul_lt_mul_of_pos_left hcase (by positivity : (0 : ℝ) < 2 * (n : ℝ))
      have heq : 2 * (n : ℝ) * (1 / (2 * (n : ℝ))) = 1 := by field_simp [hn_pos.ne']
      linarith
    have h1mrn : (63 / 100 : ℝ) ≤ 1 - r ^ n := by
      rw [hrn_eq]
      have : Real.exp (-(2 * (n : ℝ) * u)) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
      linarith
    have hL_ge : (63 / 100 : ℝ) / (2 * u) ≤ LSaddle n r := by
      unfold LSaddle
      have h1 : (63 / 100 : ℝ) / (2 * u) ≤ (63 / 100 : ℝ) / (1 - r) :=
        div_le_div_of_nonneg_left (by norm_num) (by linarith) h1mr
      have h2 : (63 / 100 : ℝ) / (1 - r) ≤ (1 - r ^ n) / (1 - r) :=
        div_le_div_of_nonneg_right h1mrn (by linarith)
      linarith
    have hL_pos : 0 < LSaddle n r := lt_of_lt_of_le (by positivity) hL_ge
    have hv_le : |θ / 2| ≤ u := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hinv : 1 / LSaddle n r ≤ 2 * u / (63 / 100) := by
        rw [div_le_div_iff₀ hL_pos (by norm_num)]
        have := mul_le_mul_of_nonneg_right hL_ge (by positivity : 0 ≤ 2 * u)
        have : (63 / 100 : ℝ) / (2 * u) * (2 * u) = 63 / 100 := by field_simp [hu_pos.ne']
        linarith
      have hθ' : |θ| ≤ (11 / 20 : ℝ) * (2 * u / (63 / 100)) := by
        calc |θ| ≤ (11 / 20 : ℝ) / LSaddle n r := hθ
          _ = (11 / 20 : ℝ) * (1 / LSaddle n r) := by ring
          _ ≤ (11 / 20 : ℝ) * (2 * u / (63 / 100)) := mul_le_mul_of_nonneg_left hinv (by norm_num)
      linarith
    exact le_trans (sinh_sq_add_sin_sq_ratio_of_le_u ha_pos hab_r hu_pos hv_le)
      (pow_le_pow_left₀ (by positivity) (sin_ratio_ge_div ha_pos hab_r hc_pos hbc) 2)
  · push Not at hcase
    set t : ℝ := 2 * (n : ℝ) * u
    have ht0 : 0 ≤ t := by positivity
    have ht1 : t ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hcase (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ))
      have heq : 2 * (n : ℝ) * (1 / (2 * (n : ℝ))) = 1 := by field_simp [hn_pos.ne']
      dsimp only [t]; linarith
    have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-1 : ℝ))
      (by linarith : 0 ≤ 1 - t) ht0 (by ring : (1 - t) + t = 1)
    simp only [smul_eq_mul, mul_zero, mul_neg, mul_one, zero_add, Real.exp_zero] at hconv
    have h1mrn : (63 / 100 : ℝ) * t ≤ 1 - r ^ n := by
      rw [hrn_eq]; dsimp only [t] at hconv ⊢; nlinarith
    have hL_ge : (63 / 100 : ℝ) * (n : ℝ) ≤ LSaddle n r := by
      unfold LSaddle
      have h1 : (63 / 100 : ℝ) * t / (2 * u) ≤ (1 - r ^ n) / (1 - r) := by
        calc (63 / 100 : ℝ) * t / (2 * u)
            ≤ (1 - r ^ n) / (2 * u) := div_le_div_of_nonneg_right h1mrn (by positivity)
          _ ≤ (1 - r ^ n) / (1 - r) := div_le_div_of_nonneg_left (by nlinarith) (by linarith) h1mr
      have heq : (63 / 100 : ℝ) * t / (2 * u) = (63 / 100 : ℝ) * (n : ℝ) := by
        dsimp only [t]; field_simp [hu_pos.ne']
      linarith
    have hL_pos : 0 < LSaddle n r := lt_of_lt_of_le (by positivity) hL_ge
    have hv_le : |θ / 2| ≤ c := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hθ1 : |θ| ≤ (11 / 20 : ℝ) / ((63 / 100 : ℝ) * (n : ℝ)) :=
        le_trans hθ (div_le_div_of_nonneg_left (by norm_num) (by positivity) hL_ge)
      have hnum : (11 / 20 : ℝ) / ((63 / 100 : ℝ) * (n : ℝ)) / 2 ≤ c := by
        dsimp only [c]
        have : (11 / 20 : ℝ) / ((63 / 100 : ℝ) * (n : ℝ)) / 2 = (55 / 126 : ℝ) / (n : ℝ) := by
          field_simp [hn_pos.ne']; ring
        rw [this]; exact div_le_div_of_nonneg_right (by norm_num) hn_pos.le
      linarith
    exact sinh_sq_add_sin_sq_ratio_of_le_c ha_pos hab_r hu_pos hc_pos hbc hv_le

private lemma sin_ratio_le_mul_inv {a b : ℕ} {c : ℝ} (ha : 1 ≤ a) (hab : a ≤ b)
    (hc : 0 < c) (hbc : (b : ℝ) * c ≤ Real.pi / 2) :
    Real.sin ((a : ℝ) * c) / Real.sin ((b : ℝ) * c) ≤
      ((a : ℝ) / (b : ℝ)) / (1 - ((b : ℝ) * c) ^ 2 / 6) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hbc_pos : 0 < (b : ℝ) * c := mul_pos hb_pos hc
  have hden_pos : 0 < 1 - ((b : ℝ) * c) ^ 2 / 6 := by
    have hpi : Real.pi / 2 < 2 := by linarith [Real.pi_lt_d4]
    nlinarith
  have hsin_lb : (b : ℝ) * c * (1 - ((b : ℝ) * c) ^ 2 / 6) ≤ Real.sin ((b : ℝ) * c) := by
    have := sin_ge_sub_cube_div_six hbc_pos.le; linarith
  have hsin_ub : Real.sin ((a : ℝ) * c) ≤ (a : ℝ) * c := Real.sin_le (by positivity)
  have hsin_b_pos : 0 < Real.sin ((b : ℝ) * c) := lt_of_lt_of_le (mul_pos hbc_pos hden_pos) hsin_lb
  calc Real.sin ((a : ℝ) * c) / Real.sin ((b : ℝ) * c)
      ≤ ((a : ℝ) * c) / ((b : ℝ) * c * (1 - ((b : ℝ) * c) ^ 2 / 6)) :=
        div_le_div₀ (by positivity) hsin_ub (mul_pos hbc_pos hden_pos) hsin_lb
    _ = ((a : ℝ) / (b : ℝ)) / (1 - ((b : ℝ) * c) ^ 2 / 6) := by
        field_simp [hb_pos.ne', hc.ne', hden_pos.ne']

private lemma termD_step_eq (q : ℂ) (hreg : ∀ k : ℕ, k ≠ 0 → (1 : ℂ) - q ^ k ≠ 0)
    {n j : ℕ} (hn : 101 ≤ n) (hj1 : 1 ≤ j) (hj13 : j ≤ 13) :
    let k := n - 3 * j + 1
    termD q n j = termD q n (j - 1) *
      (q ^ (6 * j) *
        ((1 - q ^ (3 * n - 9 * j + 3)) / (1 - q ^ (3 * n - 3 * j))) *
        ((1 - q ^ (3 * j - 1)) / (1 - q ^ (6 * j))) *
        ((1 - q ^ (3 * j + 1)) / (1 - q ^ (6 * j + 3))) *
        (((1 - q ^ (k - 1)) * (1 - q ^ (k + 1))) / (1 + q ^ k + q ^ (2 * k)))) := by
  intro k
  set m := j - 1
  have hjm : j = m + 1 := by omega
  have hPne : (1 : ℂ) + q ^ k + q ^ (2 * k) ≠ 0 := by
    intro h0
    have hmul : (1 - q ^ k) * (1 + q ^ k + q ^ (2 * k)) = 1 - q ^ (3 * k) := by
      rw [show 2 * k = k * 2 by ring, show 3 * k = k * 3 by ring, pow_mul, pow_mul]; ring
    rw [h0, mul_zero] at hmul
    exact hreg (3 * k) (by omega) hmul.symm
  unfold termD
  rw [if_pos (by omega : 3 * j + 1 < n), if_pos (by omega : 3 * (j - 1) + 1 < n)]
  have hpow : q ^ (3 * j ^ 2 + 3 * j) = q ^ (3 * m ^ 2 + 3 * m) * q ^ (6 * j) := by
    rw [← pow_add]; congr 1; rw [hjm]; ring
  have hq1 : qfac q 3 (n - m - 1) = qfac q 3 (n - j - 1) * (1 - q ^ (3 * n - 3 * j)) := by
    rw [show n - m - 1 = (n - j - 1) + 1 by omega, qfac_succ,
        show 3 * (n - j - 1 + 1) = 3 * n - 3 * j by omega]
  have hq2 : qfac q 1 (3 * j + 1) = qfac q 1 (3 * m + 1) *
      (1 - q ^ (3 * j - 1)) * (1 - q ^ (3 * j)) * (1 - q ^ (3 * j + 1)) := by
    have hl : qfac q 1 (3 * j + 1) = qfac q 1 (((3 * m + 1 + 1) + 1) + 1) := by congr 1; omega
    rw [hl, qfac_succ, qfac_succ, qfac_succ]
    simp only [one_mul]
    rw [show 3 * m + 1 + 1 = 3 * j - 1 by omega, show 3 * j - 1 + 1 = 3 * j by omega,
        show 3 * m + 3 + 1 = 3 * j + 1 by omega]
  have hq3 : qfac q 1 (n - 3 * m - 1) = qfac q 1 (n - 3 * j - 1) *
      (1 - q ^ (k - 1)) * (1 - q ^ k) * (1 - q ^ (k + 1)) := by
    have hl : qfac q 1 (n - 3 * m - 1) = qfac q 1 (((n - 3 * j - 1 + 1) + 1) + 1) := by congr 1; omega
    rw [hl, qfac_succ, qfac_succ, qfac_succ]
    simp only [one_mul]
    rw [show n - 3 * j - 1 + 1 = k - 1 by omega, show k - 1 + 1 = k by omega,
        show n - 3 * j - 1 + 2 + 1 = k + 1 by omega]
  have hq4 : qfac q 3 (2 * j + 1) = qfac q 3 (2 * m + 1) *
      (1 - q ^ (6 * j)) * (1 - q ^ (6 * j + 3)) := by
    have h1 : 2 * j + 1 = (2 * m + 1 + 1) + 1 := by omega
    rw [h1, qfac_succ, qfac_succ,
        show 3 * (2 * m + 1 + 1) = 6 * j by omega,
        show 3 * (2 * m + 1 + 1 + 1) = 6 * j + 3 by omega]
  have hq5 : qfac q 3 j = qfac q 3 m * (1 - q ^ (3 * j)) := by
    rw [hjm, qfac_succ, show 3 * (m + 1) = 3 * j by omega]
  have hcyc : 1 - q ^ (3 * n - 9 * j + 3) = (1 - q ^ k) * (1 + q ^ k + q ^ (2 * k)) := by
    rw [show 3 * n - 9 * j + 3 = k * 3 by omega, show 2 * k = k * 2 by ring, pow_mul, pow_mul]; ring
  change q ^ (3 * j ^ 2 + 3 * j) * qfac q 3 (n - j - 1) * qfac q 1 (3 * j + 1) /
      (qfac q 1 (n - 3 * j - 1) * qfac q 3 (2 * j + 1) * qfac q 3 j) =
    q ^ (3 * m ^ 2 + 3 * m) * qfac q 3 (n - m - 1) * qfac q 1 (3 * m + 1) /
      (qfac q 1 (n - 3 * m - 1) * qfac q 3 (2 * m + 1) * qfac q 3 m) *
    (q ^ (6 * j) *
      ((1 - q ^ (3 * n - 9 * j + 3)) / (1 - q ^ (3 * n - 3 * j))) *
      ((1 - q ^ (3 * j - 1)) / (1 - q ^ (6 * j))) *
      ((1 - q ^ (3 * j + 1)) / (1 - q ^ (6 * j + 3))) *
      (((1 - q ^ (k - 1)) * (1 - q ^ (k + 1))) / (1 + q ^ k + q ^ (2 * k))))
  rw [hpow, hq1, hq2, hq3, hq4, hq5, hcyc]
  have halg : ∀ (P0 Q1 Q2 A1 A2 A3 B1 B2 B3 B4 C1 C2 C3 P q6 D1 D2 : ℂ),
      A1 ≠ 0 → A2 ≠ 0 → A3 ≠ 0 → B1 ≠ 0 → B2 ≠ 0 → B3 ≠ 0 → B4 ≠ 0 →
      C1 ≠ 0 → C2 ≠ 0 → C3 ≠ 0 → P ≠ 0 →
      P0 * q6 * Q1 * (Q2 * D1 * B4 * D2) / (A1 * (A2 * B2 * B3) * (A3 * B4)) =
      P0 * (Q1 * B1) * Q2 / (A1 * C1 * C2 * C3 * A2 * A3) *
        (q6 * (C2 * P / B1) * (D1 / B2) * (D2 / B3) * (C1 * C3 / P)) := by
    intro P0 Q1 Q2 A1 A2 A3 B1 B2 B3 B4 C1 C2 C3 P q6 D1 D2
      hA1 hA2 hA3 hB1 hB2 hB3 hB4 hC1 hC2 hC3 hP
    field_simp [hA1, hA2, hA3, hB1, hB2, hB3, hB4, hC1, hC2, hC3, hP]
  exact halg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (qfac_ne_zero q hreg 1 (n - 3 * j - 1) (by omega))
    (qfac_ne_zero q hreg 3 (2 * m + 1) (by omega))
    (qfac_ne_zero q hreg 3 m (by omega))
    (hreg (3 * n - 3 * j) (by omega))
    (hreg (6 * j) (by omega))
    (hreg (6 * j + 3) (by omega))
    (hreg (3 * j) (by omega))
    (hreg (k - 1) (by omega))
    (hreg k (by omega))
    (hreg (k + 1) (by omega))
    hPne

private lemma norm_polyD_j_step_peak {n j : ℕ} {r θ : ℝ} (hn : 101 ≤ n)
    (hj1 : 1 ≤ j) (hj13 : j ≤ 13)
    (hr0 : (95183 / 100000 : ℝ) ≤ r) (hr1 : r < 1)
    (hθ : |θ| ≤ (11 / 20 : ℝ) / LSaddle n r) :
    let q : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    let c : ℝ := (44 / 100 : ℝ) / (n : ℝ)
    ‖termD q n j‖ ≤
      (1184 / 1000 : ℝ) *
        (Real.sin (((3 * j - 1 : ℕ) : ℝ) * c) / Real.sin (((6 * j : ℕ) : ℝ) * c)) *
        (Real.sin (((3 * j + 1 : ℕ) : ℝ) * c) / Real.sin (((6 * j + 3 : ℕ) : ℝ) * c)) *
        ‖termD q n (j - 1)‖ := by
  intro q c
  have hrpos : 0 < r := by linarith
  have hnorm_q : ‖q‖ = r := by
    dsimp only [q]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hrpos.le,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hreg : ∀ k : ℕ, k ≠ 0 → (1 : ℂ) - q ^ k ≠ 0 := by
    intro k hk h0
    have h1 : ‖q ^ k‖ = 1 := by
      have : q ^ k = 1 := (sub_eq_zero.mp h0).symm
      rw [this, norm_one]
    rw [norm_pow, hnorm_q] at h1
    linarith [pow_lt_one₀ hrpos.le hr1 hk]
  set k : ℕ := n - 3 * j + 1
  have hk_ge : 2 ≤ k := by omega
  have hk_lt : k < n := by omega
  have hstep_eq := termD_step_eq q hreg hn hj1 hj13
  rw [hstep_eq, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul,
      norm_pow, hnorm_q, norm_div, norm_div, norm_div]
  have hL_ge := LSaddle_ge_of_r_ge hn hr0 hr1
  have hL_pos : 0 < LSaddle n r := by linarith
  have hreg_k : r ^ k * ((k : ℝ) * θ) ^ 2 ≤ (11 / 20 : ℝ) ^ 2 := by
    have hθ_sq : θ ^ 2 ≤ ((11 / 20 : ℝ) / LSaddle n r) ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg θ) hθ 2; rwa [sq_abs] at this
    calc r ^ k * ((k : ℝ) * θ) ^ 2 = (r ^ k * (k : ℝ) ^ 2) * θ ^ 2 := by ring
      _ ≤ (LSaddle n r) ^ 2 * ((11 / 20 : ℝ) / LSaddle n r) ^ 2 :=
        mul_le_mul (r_pow_mul_k_sq_le_LSaddle_sq hrpos.le hr1 hk_lt) hθ_sq (sq_nonneg θ) (sq_nonneg _)
      _ = (11 / 20 : ℝ) ^ 2 := by field_simp [hL_pos.ne']
  have hfac4 : ‖((1 - q ^ (k - 1)) * (1 - q ^ (k + 1))) / (1 + q ^ k + q ^ (2 * k))‖ ≤ 1184 / 1000 := by
    have hid : (1 - q ^ (k - 1)) * (1 - q ^ (k + 1)) = (1 - q ^ k) ^ 2 - q ^ (k - 1) * (1 - q) ^ 2 := by
      have hk1 : q ^ k = q ^ (k - 1) * q := by rw [← pow_succ, show k - 1 + 1 = k by omega]
      have hk2 : q ^ (k + 1) = q ^ (k - 1) * q ^ 2 := by rw [← pow_add, show k - 1 + 2 = k + 1 by omega]
      rw [hk1, hk2]; ring
    rw [hid, sub_div]
    have htri := norm_sub_le ((1 - q ^ k) ^ 2 / (1 + q ^ k + q ^ (2 * k)))
      (q ^ (k - 1) * (1 - q) ^ 2 / (1 + q ^ k + q ^ (2 * k)))
    have hqk1 : q ^ k = ((r ^ k : ℝ) : ℂ) * Complex.exp ((((k : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
      dsimp only [q]; rw [mul_pow, ← Complex.exp_nat_mul]; push_cast; congr 2; ring
    have hqk2 : q ^ (2 * k) = ((r ^ k : ℝ) : ℂ) ^ 2 * Complex.exp (2 * (((k : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
      dsimp only [q]; rw [mul_pow, ← Complex.exp_nat_mul]; push_cast
      rw [← pow_mul, mul_comm 2 k]; congr 2; ring
    have ht1 : ‖(1 - q ^ k) ^ 2 / (1 + q ^ k + q ^ (2 * k))‖ ≤ 118 / 100 := by
      rw [hqk1, hqk2]
      exact norm_one_sub_sq_div_P_le_all (pow_nonneg hrpos.le k) (pow_le_one₀ hrpos.le hr1.le) hreg_k
    have hinvP : ‖(1 + q ^ k + q ^ (2 * k))⁻¹‖ ≤ 6 / 5 := by
      rw [hqk1, hqk2]
      exact norm_inv_P_le (pow_nonneg hrpos.le k) (pow_le_one₀ hrpos.le hr1.le) hreg_k
    have h1mq_sq : ‖(1 : ℂ) - q‖ ^ 2 ≤ 304 / 100000 := by
      have hsq := norm_one_sub_pow_sq (θ := θ) hrpos 1
      simp only [pow_one, Nat.cast_one, one_mul] at hsq
      have hsinh_eq : 4 * r * Real.sinh (-(1 / 2 : ℝ) * Real.log r) ^ 2 = (1 - r) ^ 2 := by
        rw [Real.sinh_eq]
        have h1 : Real.exp (-(1 / 2 : ℝ) * Real.log r) * Real.exp (-(-(1 / 2 : ℝ) * Real.log r)) = 1 := by
          rw [← Real.exp_add]; simp
        have h2 : r * Real.exp (-(1 / 2 : ℝ) * Real.log r) ^ 2 = 1 := by
          have hr_e : r = Real.exp (Real.log r) := (Real.exp_log hrpos).symm
          calc r * Real.exp (-(1 / 2 : ℝ) * Real.log r) ^ 2
              = Real.exp (Real.log r) * Real.exp (-(1 / 2 : ℝ) * Real.log r + -(1 / 2 : ℝ) * Real.log r) := by
                rw [sq, ← Real.exp_add]; congr 1
            _ = Real.exp (Real.log r + (-(1 / 2 : ℝ) * Real.log r + -(1 / 2 : ℝ) * Real.log r)) := (Real.exp_add _ _).symm
            _ = 1 := by rw [show Real.log r + (-(1 / 2 : ℝ) * Real.log r + -(1 / 2 : ℝ) * Real.log r) = 0 by ring, Real.exp_zero]
        have h3 : r * Real.exp (-(-(1 / 2 : ℝ) * Real.log r)) ^ 2 = r ^ 2 := by
          have hr_e : r = Real.exp (Real.log r) := (Real.exp_log hrpos).symm
          calc r * Real.exp (-(-(1 / 2 : ℝ) * Real.log r)) ^ 2
              = Real.exp (Real.log r) * Real.exp (-(-(1 / 2 : ℝ) * Real.log r) + -(-(1 / 2 : ℝ) * Real.log r)) := by
                rw [sq, ← Real.exp_add]; congr 1
            _ = Real.exp (Real.log r + (-(-(1 / 2 : ℝ) * Real.log r) + -(-(1 / 2 : ℝ) * Real.log r))) := (Real.exp_add _ _).symm
            _ = Real.exp (Real.log r + Real.log r) := by congr 1; ring
            _ = r ^ 2 := by rw [Real.exp_add, Real.exp_log hrpos, sq]
        calc 4 * r * ((Real.exp (-(1 / 2 : ℝ) * Real.log r) - Real.exp (-(-(1 / 2 : ℝ) * Real.log r))) / 2) ^ 2
            = r * Real.exp (-(1 / 2 : ℝ) * Real.log r) ^ 2 -
                2 * r * (Real.exp (-(1 / 2 : ℝ) * Real.log r) * Real.exp (-(-(1 / 2 : ℝ) * Real.log r))) +
                r * Real.exp (-(-(1 / 2 : ℝ) * Real.log r)) ^ 2 := by ring
          _ = 1 - 2 * r * 1 + r ^ 2 := by rw [h1, h2, h3]
          _ = (1 - r) ^ 2 := by ring
      have hsin_le : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
        have := Real.abs_sin_le_abs (x := θ / 2)
        have h := pow_le_pow_left₀ (abs_nonneg _) this 2
        rwa [sq_abs, sq_abs] at h
      have hθ_ub : |θ| ≤ 11 / 412 := by
        calc |θ| ≤ (11 / 20 : ℝ) / LSaddle n r := hθ
          _ ≤ (11 / 20 : ℝ) / (206 / 10 : ℝ) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hL_ge
          _ = 11 / 412 := by norm_num
      have hθ_sq : θ ^ 2 ≤ (11 / 412 : ℝ) ^ 2 := by
        have := pow_le_pow_left₀ (abs_nonneg θ) hθ_ub 2; rwa [sq_abs] at this
      have : ‖(1 : ℂ) - q‖ ^ 2 = (1 - r) ^ 2 + 4 * r * Real.sin (θ / 2) ^ 2 := by
        dsimp only [q]; linarith
      nlinarith [hsin_le, hθ_sq]
    have ht2 : ‖q ^ (k - 1) * (1 - q) ^ 2 / (1 + q ^ k + q ^ (2 * k))‖ ≤ 4 / 1000 := by
      rw [div_eq_mul_inv, norm_mul, norm_mul, norm_pow, norm_pow, hnorm_q]
      have hrk1 : r ^ (k - 1) ≤ 1 := pow_le_one₀ hrpos.le hr1.le
      have h1 : r ^ (k - 1) * ‖(1 : ℂ) - q‖ ^ 2 ≤ 304 / 100000 := by
        nlinarith [pow_nonneg hrpos.le (k - 1), norm_nonneg ((1 : ℂ) - q)]
      have h2 := mul_le_mul h1 hinvP (norm_nonneg _) (by norm_num)
      linarith
    linarith
  have hc_pos : 0 < c := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hrat1 := one_sub_q_pow_ratio_sq_le hn hr0 hr1 hθ (by omega : 1 ≤ 3 * n - 9 * j + 3)
    (by omega : 3 * n - 9 * j + 3 ≤ 3 * n - 3 * j) (by omega : 3 * n - 3 * j ≤ 3 * n)
  have hrat2 := one_sub_q_pow_ratio_sq_le hn hr0 hr1 hθ (by omega : 1 ≤ 3 * j - 1)
    (by omega : 3 * j - 1 ≤ 6 * j) (by omega : 6 * j ≤ 3 * n)
  have hrat3 := one_sub_q_pow_ratio_sq_le hn hr0 hr1 hθ (by omega : 1 ≤ 3 * j + 1)
    (by omega : 3 * j + 1 ≤ 6 * j + 3) (by omega : 6 * j + 3 ≤ 3 * n)
  have hsin1_le : Real.sin (((3 * n - 9 * j + 3 : ℕ) : ℝ) * c) /
      Real.sin (((3 * n - 3 * j : ℕ) : ℝ) * c) ≤ 1 := by
    have hb1_le : ((3 * n - 3 * j : ℕ) : ℝ) * c ≤ Real.pi / 2 := by
      have h1 : ((3 * n - 3 * j : ℕ) : ℝ) ≤ 3 * (n : ℝ) := by exact_mod_cast (by omega : 3 * n - 3 * j ≤ 3 * n)
      have h2 : ((3 * n - 3 * j : ℕ) : ℝ) * c ≤ 132 / 100 := by
        calc ((3 * n - 3 * j : ℕ) : ℝ) * c ≤ (3 * (n : ℝ)) * ((44 / 100 : ℝ) / (n : ℝ)) :=
              mul_le_mul_of_nonneg_right h1 hc_pos.le
          _ = 132 / 100 := by field_simp [hn_pos.ne']; ring
      linarith [Real.pi_gt_d4]
    have ha1_le : ((3 * n - 9 * j + 3 : ℕ) : ℝ) * c ≤ ((3 * n - 3 * j : ℕ) : ℝ) * c :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 3 * n - 9 * j + 3 ≤ 3 * n - 3 * j)) hc_pos.le
    have hsb1 : 0 < Real.sin (((3 * n - 3 * j : ℕ) : ℝ) * c) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos (by exact_mod_cast (by omega : 0 < 3 * n - 3 * j)) hc_pos) (by linarith [Real.pi_pos])
    rw [div_le_one hsb1]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [Real.pi_pos, mul_pos (by exact_mod_cast (by omega : 0 < 3 * n - 9 * j + 3) : (0 : ℝ) < (3 * n - 9 * j + 3 : ℕ)) hc_pos])
      hb1_le ha1_le
  have hsin1_sq : (Real.sin (((3 * n - 9 * j + 3 : ℕ) : ℝ) * c) /
      Real.sin (((3 * n - 3 * j : ℕ) : ℝ) * c)) ^ 2 ≤ 1 := by
    have hnn : 0 ≤ Real.sin (((3 * n - 9 * j + 3 : ℕ) : ℝ) * c) /
        Real.sin (((3 * n - 3 * j : ℕ) : ℝ) * c) := by
      have hb1_le : ((3 * n - 3 * j : ℕ) : ℝ) * c < Real.pi := by
        have h1 : ((3 * n - 3 * j : ℕ) : ℝ) ≤ 3 * (n : ℝ) := by exact_mod_cast (by omega : 3 * n - 3 * j ≤ 3 * n)
        have h2 : ((3 * n - 3 * j : ℕ) : ℝ) * c ≤ 132 / 100 := by
          calc ((3 * n - 3 * j : ℕ) : ℝ) * c ≤ (3 * (n : ℝ)) * ((44 / 100 : ℝ) / (n : ℝ)) :=
                mul_le_mul_of_nonneg_right h1 hc_pos.le
            _ = 132 / 100 := by field_simp [hn_pos.ne']; ring
        linarith [Real.pi_gt_d4]
      exact div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
        (by linarith [mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 3 * n - 9 * j + 3 ≤ 3 * n - 3 * j) : ((3 * n - 9 * j + 3 : ℕ) : ℝ) ≤ ((3 * n - 3 * j : ℕ) : ℝ)) hc_pos.le]))
        (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) hb1_le.le)
    nlinarith
  have hrat1' : r ^ ((3 * n - 3 * j) - (3 * n - 9 * j + 3)) *
      (‖1 - q ^ (3 * n - 9 * j + 3)‖ / ‖1 - q ^ (3 * n - 3 * j)‖) ^ 2 ≤ 1 := le_trans hrat1 hsin1_sq
  have hprod_sq : (r ^ (6 * j) *
      (‖1 - q ^ (3 * n - 9 * j + 3)‖ / ‖1 - q ^ (3 * n - 3 * j)‖) *
      (‖1 - q ^ (3 * j - 1)‖ / ‖1 - q ^ (6 * j)‖) *
      (‖1 - q ^ (3 * j + 1)‖ / ‖1 - q ^ (6 * j + 3)‖)) ^ 2 ≤
      ((Real.sin (((3 * j - 1 : ℕ) : ℝ) * c) / Real.sin (((6 * j : ℕ) : ℝ) * c)) *
       (Real.sin (((3 * j + 1 : ℕ) : ℝ) * c) / Real.sin (((6 * j + 3 : ℕ) : ℝ) * c))) ^ 2 := by
    have hexp : r ^ ((3 * n - 3 * j) - (3 * n - 9 * j + 3)) *
        r ^ (6 * j - (3 * j - 1)) * r ^ ((6 * j + 3) - (3 * j + 1)) = (r ^ (6 * j)) ^ 2 := by
      rw [← pow_add, ← pow_add, ← pow_mul]; congr 1; omega
    have hmul := mul_le_mul (mul_le_mul hrat1' hrat2 (by positivity) (by positivity))
      hrat3 (by positivity) (by positivity)
    calc (r ^ (6 * j) *
            (‖1 - q ^ (3 * n - 9 * j + 3)‖ / ‖1 - q ^ (3 * n - 3 * j)‖) *
            (‖1 - q ^ (3 * j - 1)‖ / ‖1 - q ^ (6 * j)‖) *
            (‖1 - q ^ (3 * j + 1)‖ / ‖1 - q ^ (6 * j + 3)‖)) ^ 2
        = (r ^ ((3 * n - 3 * j) - (3 * n - 9 * j + 3)) *
            (‖1 - q ^ (3 * n - 9 * j + 3)‖ / ‖1 - q ^ (3 * n - 3 * j)‖) ^ 2) *
          (r ^ (6 * j - (3 * j - 1)) *
            (‖1 - q ^ (3 * j - 1)‖ / ‖1 - q ^ (6 * j)‖) ^ 2) *
          (r ^ ((6 * j + 3) - (3 * j + 1)) *
            (‖1 - q ^ (3 * j + 1)‖ / ‖1 - q ^ (6 * j + 3)‖) ^ 2) := by
          rw [mul_pow, mul_pow, mul_pow, ← hexp]; ring
      _ ≤ 1 * (Real.sin (((3 * j - 1 : ℕ) : ℝ) * c) / Real.sin (((6 * j : ℕ) : ℝ) * c)) ^ 2 *
          (Real.sin (((3 * j + 1 : ℕ) : ℝ) * c) / Real.sin (((6 * j + 3 : ℕ) : ℝ) * c)) ^ 2 := hmul
      _ = ((Real.sin (((3 * j - 1 : ℕ) : ℝ) * c) / Real.sin (((6 * j : ℕ) : ℝ) * c)) *
          (Real.sin (((3 * j + 1 : ℕ) : ℝ) * c) / Real.sin (((6 * j + 3 : ℕ) : ℝ) * c))) ^ 2 := by ring
  have hrhs_nn : 0 ≤ (Real.sin (((3 * j - 1 : ℕ) : ℝ) * c) / Real.sin (((6 * j : ℕ) : ℝ) * c)) *
      (Real.sin (((3 * j + 1 : ℕ) : ℝ) * c) / Real.sin (((6 * j + 3 : ℕ) : ℝ) * c)) := by
    have hb3_lt : ((6 * j + 3 : ℕ) : ℝ) * c < Real.pi := by
      have h1 : ((6 * j + 3 : ℕ) : ℝ) ≤ 81 := by exact_mod_cast (by omega : 6 * j + 3 ≤ 81)
      have h2 : c ≤ 44 / 10100 := by
        dsimp only [c]; rw [div_le_div_iff₀ hn_pos (by norm_num)]
        have : (101 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      have : ((6 * j + 3 : ℕ) : ℝ) * c ≤ 81 * (44 / 10100) := mul_le_mul h1 h2 hc_pos.le (by norm_num)
      linarith [Real.pi_gt_d4]
    have hle1 : ((3 * j - 1 : ℕ) : ℝ) * c ≤ ((6 * j + 3 : ℕ) : ℝ) * c :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 3 * j - 1 ≤ 6 * j + 3)) hc_pos.le
    have hle2 : ((6 * j : ℕ) : ℝ) * c ≤ ((6 * j + 3 : ℕ) : ℝ) * c :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 6 * j ≤ 6 * j + 3)) hc_pos.le
    have hle3 : ((3 * j + 1 : ℕ) : ℝ) * c ≤ ((6 * j + 3 : ℕ) : ℝ) * c :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 3 * j + 1 ≤ 6 * j + 3)) hc_pos.le
    exact mul_nonneg
      (div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith))
        (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith)))
      (div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith))
        (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) hb3_lt.le))
  have hprod : r ^ (6 * j) *
      (‖1 - q ^ (3 * n - 9 * j + 3)‖ / ‖1 - q ^ (3 * n - 3 * j)‖) *
      (‖1 - q ^ (3 * j - 1)‖ / ‖1 - q ^ (6 * j)‖) *
      (‖1 - q ^ (3 * j + 1)‖ / ‖1 - q ^ (6 * j + 3)‖) ≤
      (Real.sin (((3 * j - 1 : ℕ) : ℝ) * c) / Real.sin (((6 * j : ℕ) : ℝ) * c)) *
      (Real.sin (((3 * j + 1 : ℕ) : ℝ) * c) / Real.sin (((6 * j + 3 : ℕ) : ℝ) * c)) := by
    nlinarith only [hprod_sq, hrhs_nn, show 0 ≤ r ^ (6 * j) *
      (‖1 - q ^ (3 * n - 9 * j + 3)‖ / ‖1 - q ^ (3 * n - 3 * j)‖) *
      (‖1 - q ^ (3 * j - 1)‖ / ‖1 - q ^ (6 * j)‖) *
      (‖1 - q ^ (3 * j + 1)‖ / ‖1 - q ^ (6 * j + 3)‖) by positivity]
  have hcomb := mul_le_mul hprod hfac4 (norm_nonneg _) hrhs_nn
  have hfin := mul_le_mul_of_nonneg_left hcomb (norm_nonneg (termD q n (j - 1)))
  linarith

private lemma norm_polyD_j_step_num {n m : ℕ} {r θ : ℝ} (hn : 101 ≤ n)
    (hm1 : 1 ≤ m) (hm13 : m ≤ 13)
    (hr0 : (95183 / 100000 : ℝ) ≤ r) (hr1 : r < 1)
    (hθ : |θ| ≤ (11 / 20 : ℝ) / LSaddle n r) :
    let q : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    ‖termD q n m‖ ≤
      (if m = 1 then (176 / 1000 : ℝ)
       else if m = 2 then 231 / 1000
       else if m = 3 then 252 / 1000
       else if m = 4 then 263 / 1000
       else 31 / 100) * ‖termD q n (m - 1)‖ := by
  intro q
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  set c : ℝ := (44 / 100 : ℝ) / (n : ℝ)
  have hc_pos : 0 < c := by positivity
  have hc_ub : c ≤ 44 / 10100 := by
    dsimp only [c]; rw [div_le_div_iff₀ hn_pos (by norm_num)]
    have : (101 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hst := norm_polyD_j_step_peak hn hm1 hm13 hr0 hr1 hθ
  have hm_le_pi : ((6 * m + 3 : ℕ) : ℝ) * c ≤ Real.pi / 2 := by
    have h1 : ((6 * m + 3 : ℕ) : ℝ) ≤ 81 := by exact_mod_cast (by omega : 6 * m + 3 ≤ 81)
    have := mul_le_mul h1 hc_ub hc_pos.le (by norm_num)
    linarith [Real.pi_gt_d4]
  have h6m_le_pi : ((6 * m : ℕ) : ℝ) * c ≤ Real.pi / 2 :=
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 6 * m ≤ 6 * m + 3)) hc_pos.le) hm_le_pi
  have hr2 := sin_ratio_le_mul_inv (by omega : 1 ≤ 3 * m - 1) (by omega : 3 * m - 1 ≤ 6 * m) hc_pos h6m_le_pi
  have hr3 := sin_ratio_le_mul_inv (by omega : 1 ≤ 3 * m + 1) (by omega : 3 * m + 1 ≤ 6 * m + 3) hc_pos hm_le_pi
  have hsr3_nn : 0 ≤ Real.sin (((3 * m + 1 : ℕ) : ℝ) * c) / Real.sin (((6 * m + 3 : ℕ) : ℝ) * c) :=
    div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      (by linarith [mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 3 * m + 1 ≤ 6 * m + 3) : ((3 * m + 1 : ℕ) : ℝ) ≤ ((6 * m + 3 : ℕ) : ℝ)) hc_pos.le, Real.pi_pos]))
      (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos]))
  have hprod_r : (1184 / 1000 : ℝ) *
      (Real.sin (((3 * m - 1 : ℕ) : ℝ) * c) / Real.sin (((6 * m : ℕ) : ℝ) * c)) *
      (Real.sin (((3 * m + 1 : ℕ) : ℝ) * c) / Real.sin (((6 * m + 3 : ℕ) : ℝ) * c)) ≤
      (if m = 1 then (176 / 1000 : ℝ)
       else if m = 2 then 231 / 1000
       else if m = 3 then 252 / 1000
       else if m = 4 then 263 / 1000
       else 31 / 100) := by
    by_cases hm_eq1 : m = 1
    · subst hm_eq1; simp only [↓reduceIte, Nat.reduceMul, Nat.reduceSub, Nat.reduceAdd, Nat.cast_ofNat] at hr2 hr3 hsr3_nn ⊢
      have hd1 : (999 / 1000 : ℝ) ≤ 1 - ((6 : ℝ) * c) ^ 2 / 6 := by nlinarith only [hc_pos, hc_ub]
      have hd2 : (999 / 1000 : ℝ) ≤ 1 - ((9 : ℝ) * c) ^ 2 / 6 := by nlinarith only [hc_pos, hc_ub]
      have h2' := le_trans hr2 (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hd1)
      have h3' := le_trans hr3 (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hd2)
      have hmul := mul_le_mul h2' h3' hsr3_nn (by norm_num)
      linarith only [hmul]
    · by_cases hm_eq2 : m = 2
      · subst hm_eq2; simp only [OfNat.ofNat_ne_one, ↓reduceIte, Nat.reduceMul, Nat.reduceSub, Nat.reduceAdd, Nat.cast_ofNat] at hr2 hr3 hsr3_nn ⊢
        have hd1 : (999 / 1000 : ℝ) ≤ 1 - ((12 : ℝ) * c) ^ 2 / 6 := by nlinarith only [hc_pos, hc_ub]
        have hd2 : (999 / 1000 : ℝ) ≤ 1 - ((15 : ℝ) * c) ^ 2 / 6 := by nlinarith only [hc_pos, hc_ub]
        have h2' := le_trans hr2 (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hd1)
        have h3' := le_trans hr3 (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hd2)
        have hmul := mul_le_mul h2' h3' hsr3_nn (by norm_num)
        linarith only [hmul]
      · by_cases hm_eq3 : m = 3
        · subst hm_eq3; simp only [OfNat.ofNat_ne_one, Nat.reduceEqDiff, ↓reduceIte, Nat.reduceMul, Nat.reduceSub, Nat.reduceAdd, Nat.cast_ofNat] at hr2 hr3 hsr3_nn ⊢
          have hd1 : (998 / 1000 : ℝ) ≤ 1 - ((18 : ℝ) * c) ^ 2 / 6 := by nlinarith only [hc_pos, hc_ub]
          have hd2 : (998 / 1000 : ℝ) ≤ 1 - ((21 : ℝ) * c) ^ 2 / 6 := by nlinarith only [hc_pos, hc_ub]
          have h2' := le_trans hr2 (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hd1)
          have h3' := le_trans hr3 (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hd2)
          have hmul := mul_le_mul h2' h3' hsr3_nn (by norm_num)
          linarith only [hmul]
        · by_cases hm_eq4 : m = 4
          · subst hm_eq4; simp only [OfNat.ofNat_ne_one, Nat.reduceEqDiff, ↓reduceIte, Nat.reduceMul, Nat.reduceSub, Nat.reduceAdd, Nat.cast_ofNat] at hr2 hr3 hsr3_nn ⊢
            have hd1 : (997 / 1000 : ℝ) ≤ 1 - ((24 : ℝ) * c) ^ 2 / 6 := by nlinarith only [hc_pos, hc_ub]
            have hd2 : (997 / 1000 : ℝ) ≤ 1 - ((27 : ℝ) * c) ^ 2 / 6 := by nlinarith only [hc_pos, hc_ub]
            have h2' := le_trans hr2 (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hd1)
            have h3' := le_trans hr3 (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hd2)
            have hmul := mul_le_mul h2' h3' hsr3_nn (by norm_num)
            linarith only [hmul]
          · rw [if_neg hm_eq1, if_neg hm_eq2, if_neg hm_eq3, if_neg hm_eq4]
            have hb3_ub : ((6 * m + 3 : ℕ) : ℝ) * c ≤ 36 / 100 := by
              have h1 : ((6 * m + 3 : ℕ) : ℝ) ≤ 81 := by exact_mod_cast (by omega : 6 * m + 3 ≤ 81)
              have := mul_le_mul h1 hc_ub hc_pos.le (by norm_num); linarith only [this]
            have hb2_ub : ((6 * m : ℕ) : ℝ) * c ≤ 36 / 100 :=
              le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 6 * m ≤ 6 * m + 3)) hc_pos.le) hb3_ub
            have hd1 : (978 / 1000 : ℝ) ≤ 1 - (((6 * m : ℕ) : ℝ) * c) ^ 2 / 6 := by
              nlinarith only [hb2_ub, show (0 : ℝ) ≤ ((6 * m : ℕ) : ℝ) * c by positivity]
            have hd2 : (978 / 1000 : ℝ) ≤ 1 - (((6 * m + 3 : ℕ) : ℝ) * c) ^ 2 / 6 := by
              nlinarith only [hb3_ub, show (0 : ℝ) ≤ ((6 * m + 3 : ℕ) : ℝ) * c by positivity]
            have hf2 : ((3 * m - 1 : ℕ) : ℝ) / ((6 * m : ℕ) : ℝ) ≤ 1 / 2 := by
              rw [div_le_iff₀ (by positivity)]
              have h' : (2 : ℝ) * ((3 * m - 1 : ℕ) : ℝ) ≤ ((6 * m : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 * (3 * m - 1) ≤ 6 * m)
              linarith only [h']
            have hf3 : ((3 * m + 1 : ℕ) : ℝ) / ((6 * m + 3 : ℕ) : ℝ) ≤ 1 / 2 := by
              rw [div_le_iff₀ (by positivity)]
              have h' : (2 : ℝ) * ((3 * m + 1 : ℕ) : ℝ) ≤ ((6 * m + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 * (3 * m + 1) ≤ 6 * m + 3)
              linarith only [h']
            have h2' := le_trans hr2 (div_le_div₀ (by norm_num) hf2 (by norm_num) hd1)
            have h3' := le_trans hr3 (div_le_div₀ (by norm_num) hf3 (by norm_num) hd2)
            have hmul := mul_le_mul h2' h3' hsr3_nn (by norm_num)
            linarith only [hmul]
  exact le_trans hst (mul_le_mul_of_nonneg_right hprod_r (norm_nonneg _))

private lemma norm_polyD_j_peak_le {n j : ℕ} {r θ : ℝ} (hn : 101 ≤ n)
    (hj1 : 1 ≤ j) (hj13 : j ≤ 13)
    (hr0 : (95183 / 100000 : ℝ) ≤ r) (hr1 : r < 1)
    (hθ : |θ| ≤ (11 / 20 : ℝ) / LSaddle n r) :
    let q : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    let boundD : ℕ → ℝ := fun m =>
      if m = 1 then 176 / 1000
      else if m = 2 then 40656 / 1000000
      else if m = 3 then 10246 / 1000000
      else (2695 / 1000000 : ℝ) * (31 / 100 : ℝ) ^ (m - 4)
    ‖termD q n j‖ ≤ boundD j * ‖P0c q n‖ := by
  intro q boundD
  induction j with
  | zero => omega
  | succ m ih =>
    have hst := norm_polyD_j_step_num hn (by omega : 1 ≤ m + 1) hj13 hr0 hr1 hθ
    simp only [Nat.add_sub_cancel] at hst
    by_cases hm0 : m = 0
    · subst hm0
      have hrpos : 0 < r := by linarith
      have hreg : ∀ k : ℕ, k ≠ 0 → (1 : ℂ) - q ^ k ≠ 0 := by
        intro k hk h0
        have h1 : ‖q ^ k‖ = 1 := by
          have : q ^ k = 1 := (sub_eq_zero.mp h0).symm
          rw [this, norm_one]
        rw [norm_pow] at h1
        have hq : ‖q‖ = r := by
          dsimp only [q]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hrpos.le,
            Complex.norm_exp_ofReal_mul_I, mul_one]
        rw [hq] at h1
        linarith [pow_lt_one₀ hrpos.le hr1 hk]
      have h0eq : termD q n 0 = P0c q n := termD_zero q hreg n (by omega)
      change ‖termD q n 1‖ ≤ (176 / 1000 : ℝ) * ‖termD q n 0‖ at hst
      rw [h0eq] at hst
      simpa [boundD] using hst
    · have ih' := ih (by omega) (by omega)
      have hP0_nn := norm_nonneg (P0c q n)
      by_cases hm1 : m = 1
      · subst hm1; simp only [boundD, Nat.reduceAdd, OfNat.ofNat_ne_one, ↓reduceIte] at hst ih' ⊢
        linarith only [hst, ih', hP0_nn]
      · by_cases hm2 : m = 2
        · subst hm2; simp only [boundD, Nat.reduceAdd, OfNat.ofNat_ne_one, Nat.reduceEqDiff, ↓reduceIte] at hst ih' ⊢
          linarith only [hst, ih', hP0_nn]
        · by_cases hm3 : m = 3
          · subst hm3; simp only [boundD, Nat.reduceAdd, OfNat.ofNat_ne_one, Nat.reduceEqDiff, ↓reduceIte,
              Nat.sub_self, pow_zero, mul_one] at hst ih' ⊢
            linarith only [hst, ih', hP0_nn]
          · have hne1 : m + 1 ≠ 1 := by omega
            have hne2 : m + 1 ≠ 2 := by omega
            have hne3 : m + 1 ≠ 3 := by omega
            have hne4 : m + 1 ≠ 4 := by omega
            rw [if_neg hne1, if_neg hne2, if_neg hne3, if_neg hne4] at hst
            dsimp only [boundD] at ih' ⊢
            rw [if_neg (by omega : m ≠ 1), if_neg (by omega : m ≠ 2), if_neg (by omega : m ≠ 3)] at ih'
            rw [if_neg hne1, if_neg hne2, if_neg hne3]
            have hpow : (2695 / 1000000 : ℝ) * (31 / 100 : ℝ) ^ (m + 1 - 4) =
                (31 / 100 : ℝ) * ((2695 / 1000000 : ℝ) * (31 / 100 : ℝ) ^ (m - 4)) := by
              rw [show m + 1 - 4 = (m - 4) + 1 by omega, pow_succ']; ring
            rw [hpow]
            exact le_trans hst (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left ih' (by norm_num))

private lemma norm_polyE_j_peak_le {n j : ℕ} {r θ : ℝ} (hn : 101 ≤ n)
    (hj1 : 1 ≤ j) (hj13 : j ≤ 13)
    (hr0 : (95183 / 100000 : ℝ) ≤ r) (hr1 : r < 1)
    (hθ : |θ| ≤ (11 / 20 : ℝ) / LSaddle n r) :
    let q : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    let boundE : ℕ → ℝ := fun m =>
      if m = 1 then 4788 / 100000
      else if m = 2 then 684 / 100000
      else if m = 3 then 131 / 100000
      else (284 / 1000000 : ℝ) * (335 / 1000 : ℝ) ^ (m - 4)
    ‖((1 - q) / (1 - q ^ (3 * j + 1))) * termD q n j‖ ≤ boundE j * ‖P0c q n‖ := by
  intro q boundE
  have hrpos : 0 < r := by linarith
  rw [norm_mul, norm_div]
  set c : ℝ := (44 / 100 : ℝ) / (n : ℝ)
  have hc_pos : 0 < c := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hc_ub : c ≤ 44 / 10100 := by
    dsimp only [c]; rw [div_le_div_iff₀ hn_pos (by norm_num)]
    have : (101 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hrat := one_sub_q_pow_ratio_sq_le hn hr0 hr1 hθ (by omega : 1 ≤ 1)
    (by omega : 1 ≤ 3 * j + 1) (by omega : 3 * j + 1 ≤ 3 * n)
  simp only [pow_one, Nat.add_sub_cancel] at hrat
  have hr3_lb : (1000 / 1078 : ℝ) ^ 2 ≤ r ^ 3 := by
    have h1 : (95183 / 100000 : ℝ) ^ 3 ≤ r ^ 3 := pow_le_pow_left₀ (by norm_num) hr0 3
    linarith [show (1000 / 1078 : ℝ) ^ 2 ≤ (95183 / 100000 : ℝ) ^ 3 by norm_num]
  have hr3j_lb : (1000 / 1078 : ℝ) ^ (2 * j) ≤ r ^ (3 * j) := by
    rw [pow_mul, pow_mul]; exact pow_le_pow_left₀ (by positivity) hr3_lb j
  have hratio_le : ‖1 - q‖ / ‖1 - q ^ (3 * j + 1)‖ ≤
      (1078 / 1000 : ℝ) ^ j * (Real.sin c / Real.sin (((3 * j + 1 : ℕ) : ℝ) * c)) := by
    have h1 : (1000 / 1078 : ℝ) ^ (2 * j) * (‖1 - q‖ / ‖1 - q ^ (3 * j + 1)‖) ^ 2 ≤
        (Real.sin c / Real.sin (((3 * j + 1 : ℕ) : ℝ) * c)) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_right hr3j_lb (sq_nonneg (‖1 - q‖ / ‖1 - q ^ (3 * j + 1)‖))
      simpa using le_trans hmul hrat
    have h2 : (‖1 - q‖ / ‖1 - q ^ (3 * j + 1)‖) ^ 2 ≤
        ((1078 / 1000 : ℝ) ^ j * (Real.sin c / Real.sin (((3 * j + 1 : ℕ) : ℝ) * c))) ^ 2 := by
      have hinv : (1078 / 1000 : ℝ) ^ (2 * j) * (1000 / 1078 : ℝ) ^ (2 * j) = 1 := by
        rw [← mul_pow]; norm_num
      have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (1078 / 1000 : ℝ) ^ (2 * j))
      rw [← mul_assoc, hinv, one_mul] at hmul
      have hpow2 : ((1078 / 1000 : ℝ) ^ j) ^ 2 = (1078 / 1000 : ℝ) ^ (2 * j) := by
        rw [← pow_mul, mul_comm]
      rw [mul_pow ((1078 / 1000 : ℝ) ^ j), hpow2]
      exact hmul
    have hsin_nn : 0 ≤ Real.sin c / Real.sin (((3 * j + 1 : ℕ) : ℝ) * c) := by
      have hb_lt : ((3 * j + 1 : ℕ) : ℝ) * c < Real.pi := by
        have h1 : ((3 * j + 1 : ℕ) : ℝ) ≤ 40 := by exact_mod_cast (by omega : 3 * j + 1 ≤ 40)
        have := mul_le_mul h1 hc_ub hc_pos.le (by norm_num)
        linarith [Real.pi_gt_d4]
      exact div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hc_pos.le (by linarith [mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 1 ≤ 3 * j + 1) : (1 : ℝ) ≤ ((3 * j + 1 : ℕ) : ℝ)) hc_pos.le]))
        (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) hb_lt.le)
    nlinarith only [h2, div_nonneg (norm_nonneg (1 - q)) (norm_nonneg (1 - q ^ (3 * j + 1))),
      mul_nonneg (by positivity : 0 ≤ (1078 / 1000 : ℝ) ^ j) hsin_nn]
  have hb_ub : ((3 * j + 1 : ℕ) : ℝ) * c ≤ 18 / 100 := by
    have h1 : ((3 * j + 1 : ℕ) : ℝ) ≤ 40 := by exact_mod_cast (by omega : 3 * j + 1 ≤ 40)
    have := mul_le_mul h1 hc_ub hc_pos.le (by norm_num); linarith
  have hsin_le : Real.sin c / Real.sin (((3 * j + 1 : ℕ) : ℝ) * c) ≤
      (1 / ((3 * j + 1 : ℕ) : ℝ)) / (994 / 1000) := by
    have hr := sin_ratio_le_mul_inv (by omega : 1 ≤ 1) (by omega : 1 ≤ 3 * j + 1) hc_pos
      (by linarith [Real.pi_gt_d4])
    simp only [Nat.cast_one, one_mul] at hr
    have hd : (994 / 1000 : ℝ) ≤ 1 - (((3 * j + 1 : ℕ) : ℝ) * c) ^ 2 / 6 := by
      nlinarith only [hb_ub, show (0 : ℝ) ≤ ((3 * j + 1 : ℕ) : ℝ) * c by positivity]
    exact le_trans hr (div_le_div_of_nonneg_left (by positivity) (by norm_num) hd)
  have hrat_num : ‖1 - q‖ / ‖1 - q ^ (3 * j + 1)‖ ≤
      (1078 / 1000 : ℝ) ^ j * ((1 / ((3 * j + 1 : ℕ) : ℝ)) / (994 / 1000)) :=
    le_trans hratio_le (mul_le_mul_of_nonneg_left hsin_le (by positivity))
  have hD := norm_polyD_j_peak_le hn hj1 hj13 hr0 hr1 hθ
  have hcomb := mul_le_mul hrat_num hD (norm_nonneg _) (by positivity)
  have hP0_nn : 0 ≤ ‖P0c q n‖ := norm_nonneg _
  dsimp only [boundE]
  by_cases hj_eq1 : j = 1
  · subst hj_eq1; simp only [↓reduceIte, pow_one, Nat.reduceMul, Nat.reduceAdd, Nat.cast_ofNat] at hcomb ⊢
    linarith only [hcomb, hP0_nn]
  · by_cases hj_eq2 : j = 2
    · subst hj_eq2; simp only [OfNat.ofNat_ne_one, ↓reduceIte, Nat.reduceMul, Nat.reduceAdd, Nat.cast_ofNat] at hcomb ⊢
      linarith only [hcomb, hP0_nn]
    · by_cases hj_eq3 : j = 3
      · subst hj_eq3; simp only [OfNat.ofNat_ne_one, Nat.reduceEqDiff, ↓reduceIte, Nat.reduceMul, Nat.reduceAdd, Nat.cast_ofNat] at hcomb ⊢
        linarith only [hcomb, hP0_nn]
      · dsimp only at hcomb
        rw [if_neg hj_eq1, if_neg hj_eq2, if_neg hj_eq3] at hcomb ⊢
        have h13 : (13 : ℝ) ≤ ((3 * j + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 13 ≤ 3 * j + 1)
        have hinv13 : 1 / ((3 * j + 1 : ℕ) : ℝ) ≤ 1 / 13 :=
          one_div_le_one_div_of_le (by norm_num) h13
        have hcoeff : (1078 / 1000 : ℝ) ^ j * ((1 / ((3 * j + 1 : ℕ) : ℝ)) / (994 / 1000)) *
            ((2695 / 1000000 : ℝ) * (31 / 100 : ℝ) ^ (j - 4)) ≤
            (284 / 1000000 : ℝ) * (335 / 1000 : ℝ) ^ (j - 4) := by
          have hpowj : (1078 / 1000 : ℝ) ^ j = (1078 / 1000 : ℝ) ^ 4 * (1078 / 1000 : ℝ) ^ (j - 4) := by
            rw [← pow_add, show 4 + (j - 4) = j by omega]
          have hmul_p : (1078 / 1000 : ℝ) ^ (j - 4) * (31 / 100 : ℝ) ^ (j - 4) ≤
              (335 / 1000 : ℝ) ^ (j - 4) := by
            rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by norm_num) (j - 4)
          have hnum : (1078 / 1000 : ℝ) ^ 4 * ((1 / 13 : ℝ) / (994 / 1000)) * (2695 / 1000000 : ℝ) ≤
              284 / 1000000 := by norm_num
          have hstep1 : (1 / ((3 * j + 1 : ℕ) : ℝ)) / (994 / 1000) ≤ (1 / 13 : ℝ) / (994 / 1000) :=
            div_le_div_of_nonneg_right hinv13 (by norm_num)
          calc (1078 / 1000 : ℝ) ^ j * ((1 / ((3 * j + 1 : ℕ) : ℝ)) / (994 / 1000)) *
                ((2695 / 1000000 : ℝ) * (31 / 100 : ℝ) ^ (j - 4))
              ≤ (1078 / 1000 : ℝ) ^ j * ((1 / 13 : ℝ) / (994 / 1000)) *
                ((2695 / 1000000 : ℝ) * (31 / 100 : ℝ) ^ (j - 4)) := by
                gcongr
            _ = ((1078 / 1000 : ℝ) ^ 4 * ((1 / 13 : ℝ) / (994 / 1000)) * (2695 / 1000000 : ℝ)) *
                ((1078 / 1000 : ℝ) ^ (j - 4) * (31 / 100 : ℝ) ^ (j - 4)) := by rw [hpowj]; ring
            _ ≤ (284 / 1000000 : ℝ) * (335 / 1000 : ℝ) ^ (j - 4) :=
                mul_le_mul hnum hmul_p (by positivity) (by norm_num)
        calc ‖1 - q‖ / ‖1 - q ^ (3 * j + 1)‖ * ‖termD q n j‖
            ≤ ((1078 / 1000 : ℝ) ^ j * ((1 / ((3 * j + 1 : ℕ) : ℝ)) / (994 / 1000)) *
                ((2695 / 1000000 : ℝ) * (31 / 100 : ℝ) ^ (j - 4))) * ‖P0c q n‖ := by
              linarith
          _ ≤ ((284 / 1000000 : ℝ) * (335 / 1000 : ℝ) ^ (j - 4)) * ‖P0c q n‖ :=
              mul_le_mul_of_nonneg_right hcoeff hP0_nn


end BorweinH2

theorem OMA.asm_leaf3 : OMA.R_mo_29233_R1_H1_R1_H2_R1.H2 := by
  intro n j r θ hn hj1 hj13 hr0 hr1 hθ
  have h1 := BorweinH2.norm_polyD_j_peak_le hn hj1 hj13 hr0 hr1 hθ
  have h2 := BorweinH2.norm_polyE_j_peak_le hn hj1 hj13 hr0 hr1 hθ
  have hlt : 3 * j + 1 < n := by omega
  dsimp only at h1 h2 ⊢
  unfold BorweinH2.termD at h1 h2
  rw [if_pos hlt] at h1 h2
  exact ⟨h1, h2⟩
end ASM3

/- ===== verbatim: proofs/mo-29233.R1.H1.R1.H2.R1.H3.lean (import lines dropped, final theorem renamed) ===== -/
section ASM4

/-!
Proves `OMA.R_mo_29233_R1_H1_R1_H2_R1.H3`: outer-tail bounds for `j > J_0(L)` (Case 1,
Case 2, and weighted `j ≥ 21` sum) and the `dW` domination `tD1 j ≤ dW j * P_0(r)`
for `101 ≤ n ≤ 7000` and `r ∈ [95183/100000, 1)`.
-/

namespace BorweinH3

open Finset

/-- `q`-Pochhammer symbol `(q^s; q^s)_m = ∏_{i=0}^{m-1} (1 - q^(s*(i+1)))` over any `CommRing`. -/
def qfac {R : Type*} [CommRing R] (q : R) (s m : ℕ) : R :=
  ∏ i ∈ Finset.range m, (1 - q ^ (s * (i + 1)))

lemma qfac_zero {R : Type*} [CommRing R] (q : R) (s : ℕ) : qfac q s 0 = 1 := by
  simp [qfac]

lemma qfac_succ {R : Type*} [CommRing R] (q : R) (s m : ℕ) :
    qfac q s (m + 1) = qfac q s m * (1 - q ^ (s * (m + 1))) := by
  simp [qfac, Finset.prod_range_succ]


private noncomputable def P0r (n : ℕ) (r : ℝ) : ℝ :=
  ∏ k ∈ Finset.Icc 2 (n - 1), (1 + r ^ k + r ^ (2 * k))

private noncomputable def tD1 (n j : ℕ) (r : ℝ) : ℝ :=
  r ^ (3 * j ^ 2 + 3 * j) *
    (∏ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1), (1 + r ^ k + r ^ (2 * k))) *
    (qfac r 3 (3 * j + 1) / (qfac r 3 j * qfac r 3 (2 * j + 1))) *
    (∏ k ∈ Finset.Icc (n - 3 * j) (n - j - 1), (1 + r ^ (3 * k)))

private noncomputable def tD2 (n j : ℕ) (r : ℝ) : ℝ :=
  let M := (n - 1) / 3
  r ^ (3 * j ^ 2 + 3 * j) *
    (qfac r 3 (M + j + 1) / (qfac r 3 (2 * j + 1) * qfac r 3 (M - j))) *
    (∏ k ∈ Finset.Icc (M + j + 2) (n - j - 1), (1 + r ^ (3 * k))) *
    (∏ k ∈ (Finset.Icc (n - 3 * j) (3 * j + 1)).filter (fun k => ¬3 ∣ k), (1 + r ^ k))

private lemma tD1_zero (n : ℕ) {r : ℝ} (hn : 2 ≤ n) (hr0 : 0 < r) (hr1 : r < 1) :
    tD1 n 0 r = P0r n r := by
  unfold tD1 P0r
  have hempty : Finset.Icc (n - 3 * 0) (n - 0 - 1) = ∅ := by
    ext k; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
  rw [hempty, Finset.prod_empty, mul_one]
  have h1 : (1 : ℝ) - r ^ 3 ≠ 0 := by linarith [pow_lt_one₀ hr0.le hr1 (by omega : 3 ≠ 0)]
  simp only [mul_zero, add_zero, zero_add, Nat.zero_pow (by omega : 0 < 2), pow_zero, one_mul,
    Nat.sub_zero, qfac, Finset.range_zero, Finset.prod_empty, Finset.range_one,
    Finset.prod_singleton, mul_one]
  rw [div_self h1, mul_one]

private lemma tD2_nonneg {n j : ℕ} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) : 0 ≤ tD2 n j r := by
  unfold tD2; dsimp only
  have hqf : ∀ m : ℕ, 0 ≤ qfac r 3 m := fun m => by
    unfold qfac; exact Finset.prod_nonneg fun i _ => by linarith [pow_le_one₀ hr0.le hr1.le (n := 3 * (i + 1))]
  exact mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hr0.le _)
    (div_nonneg (hqf _) (mul_nonneg (hqf _) (hqf _))))
    (Finset.prod_nonneg fun _ _ => by positivity))
    (Finset.prod_nonneg fun _ _ => by positivity)

private lemma two_mul_tri (m : ℕ) : 2 * (m * (m + 1) / 2) = m * (m + 1) :=
  Nat.mul_div_cancel' (Nat.even_mul_succ_self m).two_dvd

noncomputable def wFn (x : ℝ) : ℝ := (1 + 4 * x + x ^ 2) / (1 + x + x ^ 2) ^ 2

noncomputable def gSaddle (n : ℕ) (r : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 2 (n - 1), (k : ℝ) ^ 2 * r ^ k * wFn (r ^ k)

noncomputable def LSaddle (n : ℕ) (r : ℝ) : ℝ := (1 - r ^ n) / (1 - r)

noncomputable def Xp (n p : ℕ) (r : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 2 (n - 1), (k : ℝ) ^ p * r ^ k

private lemma one_add_x_add_sq_pos {x : ℝ} (hx : 0 ≤ x) : 0 < 1 + x + x ^ 2 := by nlinarith

lemma wFn_le (x : ℝ) : wFn x ≤ 6 / 5 := by
  unfold wFn
  have hden : 0 < (1 + x + x ^ 2) ^ 2 := by
    have : 0 < 1 + x + x ^ 2 := by nlinarith [sq_nonneg (x + 1 / 2)]
    positivity
  rw [div_le_iff₀ hden]
  have hsos : 6 * (1 + x + x ^ 2) ^ 2 - 5 * (1 + 4 * x + x ^ 2) =
      (1 - 4 * x - (3 / 2 : ℝ) * x ^ 2) ^ 2 + (15 / 4 : ℝ) * x ^ 4 := by ring
  have hnn : 0 ≤ (1 - 4 * x - (3 / 2 : ℝ) * x ^ 2) ^ 2 + (15 / 4 : ℝ) * x ^ 4 := by positivity
  linarith

lemma mul_wFn_le {x : ℝ} (hx : 0 ≤ x) : x * wFn x ≤ 2 / 3 := by
  unfold wFn
  have hden : 0 < (1 + x + x ^ 2) ^ 2 := pow_pos (one_add_x_add_sq_pos hx) 2
  rw [mul_div_assoc', div_le_iff₀ hden]
  have hid : 2 * (1 + x + x ^ 2) ^ 2 - 3 * (x * (1 + 4 * x + x ^ 2)) =
      (1 - x) ^ 2 * (2 * x ^ 2 + 5 * x + 2) := by ring
  have hnn : 0 ≤ (1 - x) ^ 2 * (2 * x ^ 2 + 5 * x + 2) := by positivity
  linarith


lemma LSaddle_eq_sum {n : ℕ} {r : ℝ} (hr : r ≠ 1) :
    LSaddle n r = ∑ k ∈ Finset.range n, r ^ k := by
  unfold LSaddle
  rw [geom_sum_eq hr]
  have hne : r - 1 ≠ 0 := sub_ne_zero.mpr hr
  have hne' : 1 - r ≠ 0 := sub_ne_zero.mpr hr.symm
  field_simp [hne, hne']; ring

lemma LSaddle_ge_of_r_ge {n : ℕ} {r : ℝ} (hn : 101 ≤ n) (hr0 : (95183 / 100000 : ℝ) ≤ r)
    (hr1 : r < 1) : (206 / 10 : ℝ) ≤ LSaddle n r := by
  rw [LSaddle_eq_sum hr1.ne]
  have hsub : Finset.range 101 ⊆ Finset.range n := Finset.range_mono hn
  have hge1 : ∑ k ∈ Finset.range 101, (95183 / 100000 : ℝ) ^ k ≤ ∑ k ∈ Finset.range n, r ^ k := by
    calc ∑ k ∈ Finset.range 101, (95183 / 100000 : ℝ) ^ k
        ≤ ∑ k ∈ Finset.range 101, r ^ k :=
          Finset.sum_le_sum fun k _ => pow_le_pow_left₀ (by norm_num) hr0 k
      _ ≤ ∑ k ∈ Finset.range n, r ^ k :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => pow_nonneg (by linarith) k
  have hgeom : ∑ k ∈ Finset.range 101, (95183 / 100000 : ℝ) ^ k =
      (1 - (95183 / 100000 : ℝ) ^ 101) / (1 - 95183 / 100000) := by
    rw [geom_sum_eq (by norm_num)]; ring
  have hpow : (95183 / 100000 : ℝ) ^ 101 ≤ 1 / 140 := by
    have h10 : (95183 / 100000 : ℝ) ^ 10 ≤ 611 / 1000 := by norm_num
    have h100 : (95183 / 100000 : ℝ) ^ 100 ≤ (611 / 1000 : ℝ) ^ 10 := by
      rw [show (100 : ℕ) = 10 * 10 by norm_num, pow_mul]
      exact pow_le_pow_left₀ (by positivity) h10 10
    have h101 : (95183 / 100000 : ℝ) ^ 101 ≤ (611 / 1000 : ℝ) ^ 10 * (95183 / 100000) := by
      rw [pow_succ]; exact mul_le_mul_of_nonneg_right h100 (by norm_num)
    have hfin : (611 / 1000 : ℝ) ^ 10 * (95183 / 100000) ≤ 1 / 140 := by norm_num
    linarith
  have hval : (206 / 10 : ℝ) ≤ (1 - (95183 / 100000 : ℝ) ^ 101) / (1 - 95183 / 100000) := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1 - 95183 / 100000)]
    linarith
  linarith

lemma Xp_two_le_two_LSaddle_cube {n : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Xp n 2 r ≤ 2 * (LSaddle n r) ^ 3 := by
  rw [LSaddle_eq_sum hr1.ne]
  -- Combinatorial bound: `(∑_{a < n} r^a)^3 ≥ ∑_{k < n} ((k+1)(k+2)/2) r^k ≥ (1/2) Xp n 2 r`
  have hcube : (∑ a ∈ Finset.range n, r ^ a) ^ 3 =
      ∑ x ∈ (Finset.range n ×ˢ Finset.range n) ×ˢ Finset.range n,
        r ^ (x.1.1 + x.1.2 + x.2) := by
    rw [pow_three, Finset.sum_mul, Finset.sum_mul]
    rw [Finset.sum_product, Finset.sum_product]
    apply Finset.sum_congr rfl; intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro b _
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro c _
    rw [pow_add, pow_add]; ring
  set S3 := (Finset.range n ×ˢ Finset.range n) ×ˢ Finset.range n
  set S3_lt := S3.filter (fun x => x.1.1 + x.1.2 + x.2 < n)
  have hge1 : ∑ x ∈ S3_lt, r ^ (x.1.1 + x.1.2 + x.2) ≤ ∑ x ∈ S3, r ^ (x.1.1 + x.1.2 + x.2) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => pow_nonneg hr0 _
  have hfib : ∑ x ∈ S3_lt, r ^ (x.1.1 + x.1.2 + x.2) =
      ∑ k ∈ Finset.range n, ((S3_lt.filter (fun x => x.1.1 + x.1.2 + x.2 = k)).card : ℝ) * r ^ k := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range n) (g := fun x : (ℕ × ℕ) × ℕ => x.1.1 + x.1.2 + x.2)
      (fun x hx => Finset.mem_range.mpr (Finset.mem_filter.mp hx).2)]
    apply Finset.sum_congr rfl; intro k _
    have hcongr : ∑ x ∈ S3_lt.filter (fun x => x.1.1 + x.1.2 + x.2 = k), r ^ (x.1.1 + x.1.2 + x.2) =
        ∑ _x ∈ S3_lt.filter (fun x => x.1.1 + x.1.2 + x.2 = k), r ^ k :=
      Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  have hcard : ∀ k ∈ Finset.range n,
      ((k + 1) * (k + 2) / 2 : ℕ) ≤ (S3_lt.filter (fun x => x.1.1 + x.1.2 + x.2 = k)).card := by
    intro k hk; simp only [Finset.mem_range] at hk
    -- Map `(a, b)` with `a ≤ k`, `b ≤ k - a` injectively into `((a, b), k - a - b)`
    set P := (Finset.range (k + 1)).sigma (fun a => Finset.range (k + 1 - a))
    have hinj : Finset.card P ≤ (S3_lt.filter (fun x => x.1.1 + x.1.2 + x.2 = k)).card := by
      apply Finset.card_le_card_of_injOn (fun p => ((p.1, p.2), k - p.1 - p.2))
      · intro p hp
        simp only [Finset.mem_coe, P, Finset.mem_sigma, Finset.mem_range] at hp
        simp only [Finset.mem_coe, S3_lt, S3, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        exact ⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, by omega⟩
      · intro p1 hp1 p2 hp2 heq
        simp only [Prod.mk.injEq] at heq
        exact Sigma.ext heq.1.1 (heq_of_eq heq.1.2)
    have hPcard : P.card = (k + 1) * (k + 2) / 2 := by
      simp only [P, Finset.card_sigma, Finset.card_range]
      have hrev : ∑ a ∈ Finset.range (k + 1), (k + 1 - a) = ∑ a ∈ Finset.range (k + 1), (a + 1) := by
        have := Finset.sum_range_reflect (fun a => a + 1) (k + 1)
        rw [← this]; apply Finset.sum_congr rfl; intro a ha
        simp only [Finset.mem_range] at ha; omega
      rw [hrev]
      have hid := Finset.sum_range_id (k + 2)
      rw [Finset.sum_range_succ'] at hid
      simp only [Nat.add_zero] at hid
      have h2 : (k + 2) * (k + 2 - 1) / 2 = (k + 1) * (k + 2) / 2 := by
        rw [show k + 2 - 1 = k + 1 by omega]; congr 1; ring
      omega
    omega
  have hge2 : (1 / 2 : ℝ) * Xp n 2 r ≤
      ∑ k ∈ Finset.range n, ((S3_lt.filter (fun x => x.1.1 + x.1.2 + x.2 = k)).card : ℝ) * r ^ k := by
    unfold Xp
    rw [Finset.mul_sum]
    calc ∑ k ∈ Finset.Icc 2 (n - 1), (1 / 2 : ℝ) * ((k : ℝ) ^ 2 * r ^ k)
        ≤ ∑ k ∈ Finset.Icc 2 (n - 1),
            ((S3_lt.filter (fun x => x.1.1 + x.1.2 + x.2 = k)).card : ℝ) * r ^ k := by
          apply Finset.sum_le_sum; intro k hk
          simp only [Finset.mem_Icc] at hk
          have hk_lt : k ∈ Finset.range n := Finset.mem_range.mpr (by omega)
          have hc : (k ^ 2 : ℝ) ≤ 2 * ((S3_lt.filter (fun x => x.1.1 + x.1.2 + x.2 = k)).card : ℝ) := by
            have h1 := hcard k hk_lt
            have h2 : k ^ 2 ≤ 2 * ((k + 1) * (k + 2) / 2) := by
              have hev : 2 * ((k + 1) * (k + 2) / 2) = (k + 1) * (k + 2) := two_mul_tri (k + 1)
              nlinarith
            exact_mod_cast le_trans h2 (Nat.mul_le_mul_left 2 h1)
          nlinarith [pow_nonneg hr0 k]
      _ ≤ ∑ k ∈ Finset.range n,
            ((S3_lt.filter (fun x => x.1.1 + x.1.2 + x.2 = k)).card : ℝ) * r ^ k := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro k hk; simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega
          · intro k _ _; positivity
  linarith

lemma gSaddle_le_L3 {n : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    gSaddle n r ≤ (12 / 5 : ℝ) * (LSaddle n r) ^ 3 := by
  have h1 : gSaddle n r ≤ (6 / 5 : ℝ) * Xp n 2 r := by
    unfold gSaddle Xp
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro k _
    have hw := wFn_le (r ^ k)
    have hnn : 0 ≤ (k : ℝ) ^ 2 * r ^ k := by positivity
    nlinarith
  have h2 := Xp_two_le_two_LSaddle_cube (n := n) hr0 hr1
  linarith

lemma gSaddle_le_n3 {n : ℕ} {r : ℝ} (hr0 : 0 ≤ r) :
    gSaddle n r ≤ (2 / 9 : ℝ) * (n : ℝ) ^ 3 := by
  unfold gSaddle
  have h1 : ∑ k ∈ Finset.Icc 2 (n - 1), (k : ℝ) ^ 2 * r ^ k * wFn (r ^ k) ≤
      (2 / 3 : ℝ) * ∑ k ∈ Finset.range n, (k : ℝ) ^ 2 := by
    calc ∑ k ∈ Finset.Icc 2 (n - 1), (k : ℝ) ^ 2 * r ^ k * wFn (r ^ k)
        ≤ ∑ k ∈ Finset.Icc 2 (n - 1), (2 / 3 : ℝ) * (k : ℝ) ^ 2 := by
          apply Finset.sum_le_sum; intro k _
          have hw := mul_wFn_le (pow_nonneg hr0 k)
          nlinarith [sq_nonneg (k : ℝ)]
      _ = (2 / 3 : ℝ) * ∑ k ∈ Finset.Icc 2 (n - 1), (k : ℝ) ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ (2 / 3 : ℝ) * ∑ k ∈ Finset.range n, (k : ℝ) ^ 2 := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro k hk; simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega
          · intro k _ _; positivity
  have hsq : ∑ k ∈ Finset.range n, (k : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 / 3 := by
    have h6 : 6 * ∑ k ∈ Finset.range n, (k : ℝ) ^ 2 ≤ 2 * (n : ℝ) ^ 3 := by
      clear h1
      induction n with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, mul_add]
        push_cast
        have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        nlinarith
    linarith
  linarith

private lemma norm_one_sub_pow_sq {r θ : ℝ} (hr0 : 0 < r) (a : ℕ) :
    ‖(1 : ℂ) - ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ a‖ ^ 2 =
      4 * r ^ a * (Real.sinh ((a : ℝ) * (-(1 / 2 : ℝ) * Real.log r)) ^ 2 +
        Real.sin ((a : ℝ) * (θ / 2)) ^ 2) := by
  set u : ℝ := -(1 / 2 : ℝ) * Real.log r
  have hpow : ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ a =
      ((r ^ a : ℝ) : ℂ) * Complex.exp ((((a : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
    rw [mul_pow, ← Complex.exp_nat_mul]; push_cast; congr 2; ring
  rw [hpow, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero,
    Complex.sub_im, Complex.one_im, Complex.mul_im]
  have hsc := Real.sin_sq_add_cos_sq ((a : ℝ) * θ)
  have hcos2 : 1 - Real.cos ((a : ℝ) * θ) = 2 * Real.sin ((a : ℝ) * (θ / 2)) ^ 2 := by
    have h1 := Real.cos_two_mul ((a : ℝ) * (θ / 2))
    have h2 := Real.sin_sq_add_cos_sq ((a : ℝ) * (θ / 2))
    rw [show 2 * ((a : ℝ) * (θ / 2)) = (a : ℝ) * θ by ring] at h1
    linarith
  have hsinh : 4 * r ^ a * Real.sinh ((a : ℝ) * u) ^ 2 = (1 - r ^ a) ^ 2 := by
    rw [Real.sinh_eq]
    have hexp_ra : Real.exp (-(2 * ((a : ℝ) * u))) = r ^ a := by
      have harg : -(2 * ((a : ℝ) * u)) = (a : ℝ) * Real.log r := by dsimp only [u]; ring
      rw [harg, Real.exp_nat_mul, Real.exp_log hr0]
    have h1 : Real.exp ((a : ℝ) * u) * Real.exp (-((a : ℝ) * u)) = 1 := by
      rw [← Real.exp_add]; simp
    have h2 : Real.exp (-(2 * ((a : ℝ) * u))) * (Real.exp ((a : ℝ) * u)) ^ 2 = 1 := by
      rw [sq, ← Real.exp_add, ← Real.exp_add,
          show -(2 * ((a : ℝ) * u)) + ((a : ℝ) * u + (a : ℝ) * u) = 0 by ring, Real.exp_zero]
    have h3 : Real.exp (-(2 * ((a : ℝ) * u))) * (Real.exp (-((a : ℝ) * u))) ^ 2 = (r ^ a) ^ 2 := by
      rw [sq, ← Real.exp_add, ← Real.exp_add, ← hexp_ra, sq, ← Real.exp_add]
      congr 1; ring
    calc 4 * r ^ a * ((Real.exp ((a : ℝ) * u) - Real.exp (-((a : ℝ) * u))) / 2) ^ 2
        = Real.exp (-(2 * ((a : ℝ) * u))) * (Real.exp ((a : ℝ) * u)) ^ 2 -
            2 * r ^ a * (Real.exp ((a : ℝ) * u) * Real.exp (-((a : ℝ) * u))) +
            Real.exp (-(2 * ((a : ℝ) * u))) * (Real.exp (-((a : ℝ) * u))) ^ 2 := by
          rw [hexp_ra]; ring
      _ = 1 - 2 * r ^ a * 1 + (r ^ a) ^ 2 := by rw [h1, h2, h3]
      _ = (1 - r ^ a) ^ 2 := by ring
  have hsq_eq : (1 - r ^ a * Real.cos ((a : ℝ) * θ)) * (1 - r ^ a * Real.cos ((a : ℝ) * θ)) +
      (0 - (r ^ a * Real.sin ((a : ℝ) * θ) + 0)) * (0 - (r ^ a * Real.sin ((a : ℝ) * θ) + 0)) =
      (1 - r ^ a) ^ 2 + 2 * r ^ a * (1 - Real.cos ((a : ℝ) * θ)) +
        (r ^ a) ^ 2 * (Real.sin ((a : ℝ) * θ) ^ 2 + Real.cos ((a : ℝ) * θ) ^ 2 - 1) := by ring
  rw [hsq_eq, hsc, hcos2, ← hsinh]; ring

private lemma sinh_ge_self {x : ℝ} (hx : 0 ≤ x) : x ≤ Real.sinh x := by
  have hmono : MonotoneOn (fun y : ℝ => Real.sinh y - y) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (Real.continuous_sinh.sub continuous_id).continuousOn
    · intro y _; exact (((Real.hasDerivAt_sinh y).sub (hasDerivAt_id' y)).differentiableAt).differentiableWithinAt
    · intro y _
      have hd : HasDerivAt (fun y : ℝ => Real.sinh y - y) (Real.cosh y - 1) y :=
        (Real.hasDerivAt_sinh y).sub (hasDerivAt_id' y)
      rw [hd.deriv]
      linarith [Real.one_le_cosh y]
  have := hmono (Set.mem_Ici.mpr (le_refl 0)) hx hx
  simpa using this

private lemma sinh_sq_add_sin_sq_ratio_of_le_u {a b u v : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hu : 0 < u) (hv : |v| ≤ u) :
    (Real.sinh (a * u) ^ 2 + Real.sin (a * v) ^ 2) /
      (Real.sinh (b * u) ^ 2 + Real.sin (b * v) ^ 2) ≤ (a / b) ^ 2 := by
  suffices h : ∀ w : ℝ, 0 ≤ w → w ≤ u →
      (Real.sinh (a * u) ^ 2 + Real.sin (a * w) ^ 2) /
        (Real.sinh (b * u) ^ 2 + Real.sin (b * w) ^ 2) ≤ (a / b) ^ 2 by
    have hsq : ∀ t : ℝ, Real.sin (t * |v|) ^ 2 = Real.sin (t * v) ^ 2 := by
      intro t; rcases le_total 0 v with hv0 | hv0
      · rw [abs_of_nonneg hv0]
      · rw [abs_of_nonpos hv0, mul_neg, Real.sin_neg, neg_sq]
    simpa [hsq] using h |v| (abs_nonneg v) hv
  intro w hw0 hwu
  have hxc : ∀ x : ℝ, 0 ≤ x → 0 ≤ x * Real.cosh x - Real.sinh x := by
    intro x hx
    have hmono : MonotoneOn (fun y : ℝ => y * Real.cosh y - Real.sinh y) (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact ((continuous_id.mul Real.continuous_cosh).sub Real.continuous_sinh).continuousOn
      · intro y _
        exact ((((hasDerivAt_id' y).mul (Real.hasDerivAt_cosh y)).sub
          (Real.hasDerivAt_sinh y)).differentiableAt).differentiableWithinAt
      · intro y hy
        rw [interior_Ici] at hy
        have hd : HasDerivAt (fun y : ℝ => y * Real.cosh y - Real.sinh y)
            (1 * Real.cosh y + y * Real.sinh y - Real.cosh y) y :=
          ((hasDerivAt_id' y).mul (Real.hasDerivAt_cosh y)).sub (Real.hasDerivAt_sinh y)
        rw [hd.deriv]
        have : 1 * Real.cosh y + y * Real.sinh y - Real.cosh y = y * Real.sinh y := by ring
        rw [this]; exact mul_nonneg hy.le (Real.sinh_nonneg_iff.mpr hy.le)
    have := hmono (Set.mem_Ici.mpr (le_refl 0)) hx hx
    simpa using this
  have hg1_mono : MonotoneOn (fun x : ℝ => (1 / 2 : ℝ) * x * Real.sinh x - Real.cosh x + 1) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact ((((continuous_const.mul continuous_id).mul Real.continuous_sinh).sub
        Real.continuous_cosh).add continuous_const).continuousOn
    · intro x _
      have hd1 := ((hasDerivAt_id' x).const_mul (1 / 2 : ℝ)).mul (Real.hasDerivAt_sinh x)
      exact (((hd1.sub (Real.hasDerivAt_cosh x)).add_const 1).differentiableAt).differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hd : HasDerivAt (fun x : ℝ => (1 / 2 : ℝ) * x * Real.sinh x - Real.cosh x + 1)
          ((1 / 2 : ℝ) * 1 * Real.sinh x + (1 / 2 : ℝ) * x * Real.cosh x - Real.sinh x) x :=
        ((((hasDerivAt_id' x).const_mul (1 / 2 : ℝ)).mul (Real.hasDerivAt_sinh x)).sub
          (Real.hasDerivAt_cosh x)).add_const 1
      rw [hd.deriv]; linarith [hxc x hx.le]
  have hk_nn : ∀ x : ℝ, 0 ≤ x → 0 ≤ (x * Real.cosh x - Real.sinh x) + (x * Real.cos x - Real.sin x) := by
    intro x hx
    have hmono : MonotoneOn (fun y : ℝ => (y * Real.cosh y - Real.sinh y) + (y * Real.cos y - Real.sin y))
        (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact (((continuous_id.mul Real.continuous_cosh).sub Real.continuous_sinh).add
          ((continuous_id.mul Real.continuous_cos).sub Real.continuous_sin)).continuousOn
      · intro y _
        have d1 := ((hasDerivAt_id' y).mul (Real.hasDerivAt_cosh y)).sub (Real.hasDerivAt_sinh y)
        have d2 := ((hasDerivAt_id' y).mul (Real.hasDerivAt_cos y)).sub (Real.hasDerivAt_sin y)
        exact ((d1.add d2).differentiableAt).differentiableWithinAt
      · intro y hy
        rw [interior_Ici] at hy
        have hd : HasDerivAt (fun y : ℝ => (y * Real.cosh y - Real.sinh y) + (y * Real.cos y - Real.sin y))
            ((1 * Real.cosh y + y * Real.sinh y - Real.cosh y) +
              (1 * Real.cos y + y * -Real.sin y - Real.cos y)) y :=
          (((hasDerivAt_id' y).mul (Real.hasDerivAt_cosh y)).sub (Real.hasDerivAt_sinh y)).add
            (((hasDerivAt_id' y).mul (Real.hasDerivAt_cos y)).sub (Real.hasDerivAt_sin y))
        rw [hd.deriv]
        have : (1 * Real.cosh y + y * Real.sinh y - Real.cosh y) +
            (1 * Real.cos y + y * -Real.sin y - Real.cos y) = y * (Real.sinh y - Real.sin y) := by ring
        rw [this]
        exact mul_nonneg hy.le (by linarith [Real.sin_le hy.le, sinh_ge_self hy.le])
    have := hmono (Set.mem_Ici.mpr (le_refl 0)) hx hx
    simpa using this
  have hg12_nn : ∀ x : ℝ, 0 ≤ x →
      0 ≤ ((1 / 2 : ℝ) * x * Real.sinh x - Real.cosh x + 1) +
        ((1 / 2 : ℝ) * x * Real.sin x + Real.cos x - 1) := by
    intro x hx
    have hmono : MonotoneOn (fun y : ℝ => ((1 / 2 : ℝ) * y * Real.sinh y - Real.cosh y + 1) +
        ((1 / 2 : ℝ) * y * Real.sin y + Real.cos y - 1)) (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact (((((continuous_const.mul continuous_id).mul Real.continuous_sinh).sub
          Real.continuous_cosh).add continuous_const).add
          ((((continuous_const.mul continuous_id).mul Real.continuous_sin).add
          Real.continuous_cos).sub continuous_const)).continuousOn
      · intro y _
        have d1 := ((((hasDerivAt_id' y).const_mul (1 / 2 : ℝ)).mul (Real.hasDerivAt_sinh y)).sub
          (Real.hasDerivAt_cosh y)).add_const 1
        have d2 := ((((hasDerivAt_id' y).const_mul (1 / 2 : ℝ)).mul (Real.hasDerivAt_sin y)).add
          (Real.hasDerivAt_cos y)).sub_const 1
        exact ((d1.add d2).differentiableAt).differentiableWithinAt
      · intro y hy
        rw [interior_Ici] at hy
        have d1 := ((((hasDerivAt_id' y).const_mul (1 / 2 : ℝ)).mul (Real.hasDerivAt_sinh y)).sub
          (Real.hasDerivAt_cosh y)).add_const 1
        have d2 := ((((hasDerivAt_id' y).const_mul (1 / 2 : ℝ)).mul (Real.hasDerivAt_sin y)).add
          (Real.hasDerivAt_cos y)).sub_const 1
        have hd : HasDerivAt (fun y : ℝ => ((1 / 2 : ℝ) * y * Real.sinh y - Real.cosh y + 1) +
            ((1 / 2 : ℝ) * y * Real.sin y + Real.cos y - 1)) _ y := d1.add d2
        rw [hd.deriv]; linarith [hk_nn y hy.le]
    have := hmono (Set.mem_Ici.mpr (le_refl 0)) hx hx
    simpa using this
  have hF_mono : MonotoneOn (fun t : ℝ => (Real.sinh (t * u) ^ 2 + Real.sin (t * w) ^ 2) / t ^ 2)
      (Set.Ioi 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    · apply ContinuousOn.div
      · exact (((Real.continuous_sinh.comp (continuous_id.mul continuous_const)).pow 2).add
          ((Real.continuous_sin.comp (continuous_id.mul continuous_const)).pow 2)).continuousOn
      · exact (continuous_pow 2).continuousOn
      · intro t ht; exact pow_ne_zero 2 (Set.mem_Ioi.mp ht).ne'
    · intro t ht
      rw [interior_Ioi] at ht
      have d1 := ((Real.hasDerivAt_sinh (t * u)).comp t ((hasDerivAt_id' t).mul_const u)).pow 2
      have d2 := ((Real.hasDerivAt_sin (t * w)).comp t ((hasDerivAt_id' t).mul_const w)).pow 2
      exact (((d1.add d2).div (hasDerivAt_pow 2 t) (pow_ne_zero 2 ht.ne')).differentiableAt).differentiableWithinAt
    · intro t ht
      rw [interior_Ioi] at ht
      have htpos : 0 < t := ht
      have d1 := ((Real.hasDerivAt_sinh (t * u)).comp t ((hasDerivAt_id' t).mul_const u)).pow 2
      have d2 := ((Real.hasDerivAt_sin (t * w)).comp t ((hasDerivAt_id' t).mul_const w)).pow 2
      have hd : HasDerivAt (fun t : ℝ => (Real.sinh (t * u) ^ 2 + Real.sin (t * w) ^ 2) / t ^ 2) _ t :=
        (d1.add d2).div (hasDerivAt_pow 2 t) (pow_ne_zero 2 htpos.ne')
      rw [hd.deriv]
      apply div_nonneg _ (sq_nonneg _)
      have hX : 0 ≤ 2 * t * w := by positivity
      have hXY : 2 * t * w ≤ 2 * t * u := by nlinarith
      have hge1 := hg1_mono hX (le_trans hX hXY) hXY
      have hge2 := hg12_nn (2 * t * w) hX
      have hsh2 := Real.sinh_two_mul (t * u)
      have hsn2 := Real.sin_two_mul (t * w)
      have hch2 := Real.cosh_two_mul (t * u)
      have hchsq := Real.cosh_sq' (t * u)
      have hcs2 := Real.cos_two_mul (t * w)
      have hscw := Real.sin_sq_add_cos_sq (t * w)
      rw [show 2 * (t * u) = 2 * t * u by ring] at hsh2 hch2
      rw [show 2 * (t * w) = 2 * t * w by ring] at hsn2 hcs2
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, one_mul, Function.comp_apply, Pi.add_apply, Pi.pow_apply]
      have hch_eq : Real.cosh (2 * t * u) = 2 * Real.sinh (t * u) ^ 2 + 1 := by
        linarith only [hch2, hchsq]
      have hcs_eq : Real.cos (2 * t * w) = 1 - 2 * Real.sin (t * w) ^ 2 := by
        linarith only [hcs2, hscw]
      have hid : ((2 * Real.sinh (t * u) * (Real.cosh (t * u) * u) +
            2 * Real.sin (t * w) * (Real.cos (t * w) * w)) * t ^ 2 -
            (Real.sinh (t * u) ^ 2 + Real.sin (t * w) ^ 2) * (2 * t)) =
          t * (((1 / 2 : ℝ) * (2 * t * u) * Real.sinh (2 * t * u) - Real.cosh (2 * t * u) + 1) +
            ((1 / 2 : ℝ) * (2 * t * w) * Real.sin (2 * t * w) + Real.cos (2 * t * w) - 1)) := by
        rw [hsh2, hsn2, hch_eq, hcs_eq]; ring
      rw [hid]
      exact mul_nonneg htpos.le (by linarith)
  have hFab := hF_mono ha (lt_of_lt_of_le ha hab) hab
  have hb_pos : 0 < b := lt_of_lt_of_le ha hab
  have hden_pos : 0 < Real.sinh (b * u) ^ 2 + Real.sin (b * w) ^ 2 := by
    have : 0 < Real.sinh (b * u) := Real.sinh_pos_iff.mpr (mul_pos hb_pos hu)
    positivity
  rw [div_le_iff₀ hden_pos]
  have hmul := mul_le_mul_of_nonneg_left hFab (sq_nonneg a)
  have hL : a ^ 2 * ((Real.sinh (a * u) ^ 2 + Real.sin (a * w) ^ 2) / a ^ 2) =
      Real.sinh (a * u) ^ 2 + Real.sin (a * w) ^ 2 := by field_simp [ha.ne']
  have hR : a ^ 2 * ((Real.sinh (b * u) ^ 2 + Real.sin (b * w) ^ 2) / b ^ 2) =
      (a / b) ^ 2 * (Real.sinh (b * u) ^ 2 + Real.sin (b * w) ^ 2) := by ring
  linarith

private lemma geom_sum_tail_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (m : ℕ) :
    ∑ i ∈ Finset.range m, q ^ i ≤ 1 / (1 - q) := by
  rw [geom_sum_eq hq1.ne]
  have h1 : q ^ m - 1 ≥ -1 := by linarith [pow_nonneg hq0 m]
  rw [show (q ^ m - 1) / (q - 1) = (1 - q ^ m) / (1 - q) by
    have : q - 1 ≠ 0 := by linarith
    have : 1 - q ≠ 0 := by linarith
    field_simp; ring]
  exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hq0 m]) (by linarith)

-- ---- Section 4F: Remainders `j > J0(L)` over `[-π, π]` (`ε_3`) ----

noncomputable def J0OfL (L : ℝ) : ℕ :=
  if L ≤ 26 then 6
  else if L ≤ 54 then 7
  else if L ≤ 120 then 8
  else if L ≤ 400 then 10
  else if L ≤ 1500 then 11
  else 13

lemma J0OfL_le_13 (L : ℝ) : J0OfL L ≤ 13 := by
  unfold J0OfL; split_ifs <;> omega

lemma J0OfL_ge_6 (L : ℝ) : 6 ≤ J0OfL L := by
  unfold J0OfL; split_ifs <;> omega

private noncomputable def dSeq : ℕ → ℝ
  | 0 => 1
  | j + 1 =>
      (((3 * (j + 1) - 1 : ℕ) : ℝ) * ((3 * (j + 1) + 1 : ℕ) : ℝ)) /
        (18 * ((j + 1 : ℕ) : ℝ) * ((2 * (j + 1) + 1 : ℕ) : ℝ)) * dSeq j

private lemma dSeq_nonneg (j : ℕ) : 0 ≤ dSeq j := by
  induction j with
  | zero => simp [dSeq]
  | succ j ih => unfold dSeq; positivity

private lemma dSeq_step_le_quarter (j : ℕ) : dSeq (j + 1) ≤ (1 / 4 : ℝ) * dSeq j := by
  change (((3 * (j + 1) - 1 : ℕ) : ℝ) * ((3 * (j + 1) + 1 : ℕ) : ℝ)) /
      (18 * ((j + 1 : ℕ) : ℝ) * ((2 * (j + 1) + 1 : ℕ) : ℝ)) * dSeq j ≤ (1 / 4 : ℝ) * dSeq j
  apply mul_le_mul_of_nonneg_right _ (dSeq_nonneg j)
  rw [div_le_iff₀ (by positivity)]
  have h1 : (((3 * (j + 1) - 1 : ℕ) : ℝ)) = 3 * (j : ℝ) + 2 := by
    have : 3 * (j + 1) - 1 = 3 * j + 2 := by omega
    rw [this]; push_cast; ring
  have h2 : (((3 * (j + 1) + 1 : ℕ) : ℝ)) = 3 * (j : ℝ) + 4 := by push_cast; ring
  have h3 : (((j + 1 : ℕ) : ℝ)) = (j : ℝ) + 1 := by push_cast; ring
  have h4 : (((2 * (j + 1) + 1 : ℕ) : ℝ)) = 2 * (j : ℝ) + 3 := by push_cast; ring
  rw [h1, h2, h3, h4]
  nlinarith [sq_nonneg (j : ℝ)]

private lemma dSeq_le_quarter_pow {k j : ℕ} (hkj : k ≤ j) :
    dSeq j ≤ dSeq k * (1 / 4 : ℝ) ^ (j - k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkj
  clear hkj
  rw [Nat.add_sub_cancel_left]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show k + (m + 1) = (k + m) + 1 by omega, pow_succ]
    calc dSeq (k + m + 1) ≤ (1 / 4 : ℝ) * dSeq (k + m) := dSeq_step_le_quarter (k + m)
      _ ≤ (1 / 4 : ℝ) * (dSeq k * (1 / 4 : ℝ) ^ m) := mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = dSeq k * ((1 / 4 : ℝ) ^ m * (1 / 4 : ℝ)) := by ring

private lemma dSeq_bounds :
    dSeq 7 ≤ 164 / 10 ^ 7 ∧
    dSeq 8 ≤ 383 / 10 ^ 8 ∧
    dSeq 9 ≤ 906 / 10 ^ 9 ∧
    dSeq 11 ≤ 515 / 10 ^ 10 ∧
    dSeq 12 ≤ 124 / 10 ^ 10 ∧
    dSeq 14 ≤ 72 / 10 ^ 11 ∧
    dSeq 16 ≤ 42 / 10 ^ 12 ∧
    dSeq 21 ≤ 42 / 10 ^ 15 := by
  have h0 : dSeq 0 = 1 := rfl
  have h1 : dSeq 1 = 8 / 54 := by simp [dSeq]; norm_num
  have h2 : dSeq 2 = (35 / 180) * dSeq 1 := by simp only [dSeq]; norm_num
  have h3 : dSeq 3 = (80 / 378) * dSeq 2 := by simp only [dSeq]; norm_num
  have h4 : dSeq 4 = (143 / 648) * dSeq 3 := by simp only [dSeq]; norm_num
  have h5 : dSeq 5 = (224 / 990) * dSeq 4 := by simp only [dSeq]; norm_num
  have h6 : dSeq 6 = (323 / 1404) * dSeq 5 := by simp only [dSeq]; norm_num
  have h7 : dSeq 7 = (440 / 1890) * dSeq 6 := by simp only [dSeq]; norm_num
  have h8 : dSeq 8 = (575 / 2448) * dSeq 7 := by simp only [dSeq]; norm_num
  have h9 : dSeq 9 = (728 / 3078) * dSeq 8 := by simp only [dSeq]; norm_num
  have h10 : dSeq 10 = (899 / 3780) * dSeq 9 := by simp only [dSeq]; norm_num
  have h11 : dSeq 11 = (1088 / 4554) * dSeq 10 := by simp only [dSeq]; norm_num
  have h12 : dSeq 12 = (1295 / 5400) * dSeq 11 := by simp only [dSeq]; norm_num
  have h13 : dSeq 13 = (1520 / 6318) * dSeq 12 := by simp only [dSeq]; norm_num
  have h14 : dSeq 14 = (1763 / 7308) * dSeq 13 := by simp only [dSeq]; norm_num
  have h15 : dSeq 15 = (2024 / 8370) * dSeq 14 := by simp only [dSeq]; norm_num
  have h16 : dSeq 16 = (2303 / 9504) * dSeq 15 := by simp only [dSeq]; norm_num
  have hb7 : dSeq 7 ≤ 164 / 10 ^ 7 := by rw [h7, h6, h5, h4, h3, h2, h1]; norm_num
  have hb8 : dSeq 8 ≤ 383 / 10 ^ 8 := by rw [h8]; linarith [hb7, dSeq_nonneg 7]
  have hb9 : dSeq 9 ≤ 906 / 10 ^ 9 := by rw [h9]; linarith [hb8, dSeq_nonneg 8]
  have hb11 : dSeq 11 ≤ 515 / 10 ^ 10 := by rw [h11, h10]; linarith [hb9, dSeq_nonneg 9]
  have hb12 : dSeq 12 ≤ 124 / 10 ^ 10 := by rw [h12]; linarith [hb11, dSeq_nonneg 11]
  have hb14 : dSeq 14 ≤ 72 / 10 ^ 11 := by rw [h14, h13]; linarith [hb12, dSeq_nonneg 12]
  have hb16 : dSeq 16 ≤ 42 / 10 ^ 12 := by rw [h16, h15]; linarith [hb14, dSeq_nonneg 14]
  have hb21 : dSeq 21 ≤ 42 / 10 ^ 15 := by
    have hq := dSeq_le_quarter_pow (show 16 ≤ 21 by omega)
    norm_num at hq; linarith
  exact ⟨hb7, hb8, hb9, hb11, hb12, hb14, hb16, hb21⟩

private lemma r_pow_one_sub_ratio_sq_le {a b : ℕ} {r : ℝ} (ha : 1 ≤ a) (hab : a ≤ b)
    (hr0 : 0 < r) (hr1 : r < 1) :
    r ^ (b - a) * ((1 - r ^ a) / (1 - r ^ b)) ^ 2 ≤ ((a : ℝ) / (b : ℝ)) ^ 2 := by
  set u : ℝ := -(1 / 2 : ℝ) * Real.log r
  have hu : 0 < u := by have := Real.log_neg hr0 hr1; dsimp only [u]; linarith
  have h1 := norm_one_sub_pow_sq (θ := 0) hr0 a
  have h2 := norm_one_sub_pow_sq (θ := 0) hr0 b
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one, zero_div, mul_zero,
    Real.sin_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at h1 h2
  have hn_a : ‖(1 : ℂ) - ((r : ℂ)) ^ a‖ ^ 2 = (1 - r ^ a) ^ 2 := by
    have hcast : ((1 : ℂ) - (r : ℂ) ^ a) = (((1 - r ^ a : ℝ) : ℂ)) := by push_cast; rfl
    rw [hcast, Complex.norm_real, Real.norm_of_nonneg (by linarith [pow_le_one₀ hr0.le hr1.le (n := a)])]
  have hn_b : ‖(1 : ℂ) - ((r : ℂ)) ^ b‖ ^ 2 = (1 - r ^ b) ^ 2 := by
    have hcast : ((1 : ℂ) - (r : ℂ) ^ b) = (((1 - r ^ b : ℝ) : ℂ)) := by push_cast; rfl
    rw [hcast, Complex.norm_real, Real.norm_of_nonneg (by linarith [pow_le_one₀ hr0.le hr1.le (n := b)])]
  rw [hn_a] at h1; rw [hn_b] at h2
  have hrat := sinh_sq_add_sin_sq_ratio_of_le_u (a := (a : ℝ)) (b := (b : ℝ)) (u := u) (v := 0)
    (by positivity) (by exact_mod_cast hab) hu (by simp [hu.le])
  simp only [mul_zero, Real.sin_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at hrat
  have hrew : r ^ (b - a) * ((1 - r ^ a) / (1 - r ^ b)) ^ 2 =
      Real.sinh ((a : ℝ) * u) ^ 2 / Real.sinh ((b : ℝ) * u) ^ 2 := by
    rw [div_pow, h1, h2]
    have hrb : r ^ b = r ^ (b - a) * r ^ a := by rw [← pow_add, Nat.sub_add_cancel hab]
    rw [hrb]
    have hra_ne : (r ^ a : ℝ) ≠ 0 := pow_ne_zero a hr0.ne'
    have hrba_ne : (r ^ (b - a) : ℝ) ≠ 0 := pow_ne_zero (b - a) hr0.ne'
    change r ^ (b - a) * (4 * r ^ a * Real.sinh ((a : ℝ) * u) ^ 2 /
        (4 * (r ^ (b - a) * r ^ a) * Real.sinh ((b : ℝ) * u) ^ 2)) = _
    have hsh_ne : Real.sinh ((b : ℝ) * u) ≠ 0 :=
      (Real.sinh_pos_iff.mpr (mul_pos (by exact_mod_cast (by omega : 0 < b)) hu)).ne'
    field_simp [hra_ne, hrba_ne, hsh_ne]
  rw [hrew]; exact hrat

private lemma one_sub_pow_div_nat_anti {a b : ℕ} {r : ℝ} (ha : 1 ≤ a) (hab : a ≤ b)
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (1 - r ^ b) / (1 - r ^ a) ≤ (b : ℝ) / (a : ℝ) := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := by positivity
  have h1a : 0 < 1 - r ^ a := by linarith [pow_lt_one₀ hr0 hr1 (by omega : a ≠ 0)]
  rw [div_le_div_iff₀ h1a ha_pos]
  have hga : 1 - r ^ a = (1 - r) * ∑ i ∈ Finset.range a, r ^ i := by
    have := geom_sum_mul r a; linarith
  have hgb : 1 - r ^ b = (1 - r) * ∑ i ∈ Finset.range b, r ^ i := by
    have := geom_sum_mul r b; linarith
  rw [hga, hgb]
  suffices h : (a : ℝ) * ∑ i ∈ Finset.range b, r ^ i ≤ (b : ℝ) * ∑ i ∈ Finset.range a, r ^ i by
    nlinarith [show 0 < 1 - r by linarith]
  have hsplit : Finset.range b = Finset.range a ∪ Finset.Ico a b := by
    ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range a) (Finset.Ico a b) := by
    rw [Finset.disjoint_left]; intro i hi1 hi2; simp only [Finset.mem_range, Finset.mem_Ico] at hi1 hi2; omega
  rw [hsplit, Finset.sum_union hdisj]
  have hle1 : ∑ i ∈ Finset.Ico a b, r ^ i ≤ ((b - a : ℕ) : ℝ) * r ^ a := by
    calc ∑ i ∈ Finset.Ico a b, r ^ i ≤ ∑ _i ∈ Finset.Ico a b, r ^ a :=
          Finset.sum_le_sum fun i hi => pow_le_pow_of_le_one hr0 hr1.le (Finset.mem_Ico.mp hi).1
      _ = ((b - a : ℕ) : ℝ) * r ^ a := by simp [Nat.card_Ico]
  have hle2 : (a : ℝ) * r ^ a ≤ ∑ i ∈ Finset.range a, r ^ i := by
    calc (a : ℝ) * r ^ a = ∑ _i ∈ Finset.range a, r ^ a := by simp
      _ ≤ ∑ i ∈ Finset.range a, r ^ i :=
          Finset.sum_le_sum fun i hi => pow_le_pow_of_le_one hr0 hr1.le (Finset.mem_range.mp hi).le
  have hcast : ((b - a : ℕ) : ℝ) = (b : ℝ) - (a : ℝ) := by rw [Nat.cast_sub hab]
  rw [hcast] at hle1
  have hba_nn : (0 : ℝ) ≤ (b : ℝ) - (a : ℝ) := by
    have : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
    linarith
  nlinarith

private lemma wang_abcd_sq_le {a b c d : ℕ} {r : ℝ} (hb : 1 ≤ b) (_hbd : b ≤ d) (hdc : d ≤ c)
    (hca : c ≤ a) (he : a < c + d) (hr0 : 0 < r) (hr1 : r < 1) :
    r ^ ((c + d - a) - b) * (((1 - r ^ a) * (1 - r ^ b)) / ((1 - r ^ c) * (1 - r ^ d))) ^ 2 ≤
      ((b : ℝ) / ((c + d - a : ℕ) : ℝ)) ^ 2 := by
  set e : ℕ := c + d - a
  have he_pos : 1 ≤ e := by omega
  have h1a : 0 < 1 - r ^ a := by linarith [pow_lt_one₀ hr0.le hr1 (by omega : a ≠ 0)]
  have h1b : 0 < 1 - r ^ b := by linarith [pow_lt_one₀ hr0.le hr1 (by omega : b ≠ 0)]
  have h1c : 0 < 1 - r ^ c := by linarith [pow_lt_one₀ hr0.le hr1 (by omega : c ≠ 0)]
  have h1d : 0 < 1 - r ^ d := by linarith [pow_lt_one₀ hr0.le hr1 (by omega : d ≠ 0)]
  have h1e : 0 < 1 - r ^ e := by linarith [pow_lt_one₀ hr0.le hr1 (by omega : e ≠ 0)]
  have hprod_le : (1 - r ^ a) * (1 - r ^ e) ≤ (1 - r ^ c) * (1 - r ^ d) := by
    have hsub : (1 - r ^ c) * (1 - r ^ d) - (1 - r ^ a) * (1 - r ^ e) =
        r ^ e * (1 - r ^ (a - c)) * (1 - r ^ (a - d)) := by
      have hp1 : r ^ e * r ^ (a - c) = r ^ d := by rw [← pow_add]; congr 1; omega
      have hp2 : r ^ e * r ^ (a - d) = r ^ c := by rw [← pow_add]; congr 1; omega
      have hp3 : r ^ e * r ^ (a - c) * r ^ (a - d) = r ^ a := by rw [← pow_add, ← pow_add]; congr 1; omega
      have hp4 : r ^ c * r ^ d = r ^ a * r ^ e := by rw [← pow_add, ← pow_add]; congr 1; omega
      linear_combination hp1 + hp2 - hp3 + hp4
    have hnn1 : 0 ≤ 1 - r ^ (a - c) := by linarith [pow_le_one₀ hr0.le hr1.le (n := a - c)]
    have hnn2 : 0 ≤ 1 - r ^ (a - d) := by linarith [pow_le_one₀ hr0.le hr1.le (n := a - d)]
    have hnn : 0 ≤ r ^ e * (1 - r ^ (a - c)) * (1 - r ^ (a - d)) := by positivity
    linarith
  have hsplit_eq : ((1 - r ^ a) * (1 - r ^ b)) / ((1 - r ^ c) * (1 - r ^ d)) =
      (((1 - r ^ a) * (1 - r ^ e)) / ((1 - r ^ c) * (1 - r ^ d))) * ((1 - r ^ b) / (1 - r ^ e)) := by
    field_simp [h1c.ne', h1d.ne', h1e.ne']
  have hfac1 : (((1 - r ^ a) * (1 - r ^ e)) / ((1 - r ^ c) * (1 - r ^ d))) ^ 2 ≤ 1 := by
    have hle1 : ((1 - r ^ a) * (1 - r ^ e)) / ((1 - r ^ c) * (1 - r ^ d)) ≤ 1 :=
      (div_le_one (mul_pos h1c h1d)).mpr hprod_le
    nlinarith [div_nonneg (mul_nonneg h1a.le h1e.le) (mul_nonneg h1c.le h1d.le)]
  have hfac2 : r ^ (e - b) * ((1 - r ^ b) / (1 - r ^ e)) ^ 2 ≤ ((b : ℝ) / (e : ℝ)) ^ 2 := by
    by_cases hbe : b ≤ e
    · exact r_pow_one_sub_ratio_sq_le hb hbe hr0 hr1
    · have h0 : e - b = 0 := by omega
      rw [h0, pow_zero, one_mul]
      exact pow_le_pow_left₀ (by positivity) (one_sub_pow_div_nat_anti he_pos (by omega) hr0.le hr1) 2
  rw [hsplit_eq, mul_pow]
  calc r ^ (e - b) * ((((1 - r ^ a) * (1 - r ^ e)) / ((1 - r ^ c) * (1 - r ^ d))) ^ 2 *
          ((1 - r ^ b) / (1 - r ^ e)) ^ 2)
      = (((1 - r ^ a) * (1 - r ^ e)) / ((1 - r ^ c) * (1 - r ^ d))) ^ 2 *
          (r ^ (e - b) * ((1 - r ^ b) / (1 - r ^ e)) ^ 2) := by ring
    _ ≤ 1 * ((b : ℝ) / (e : ℝ)) ^ 2 := mul_le_mul hfac1 hfac2 (by positivity) (by norm_num)
    _ = ((b : ℝ) / (e : ℝ)) ^ 2 := one_mul _

private lemma r_pow_one_add_ratio_sq_le {a b : ℕ} {r : ℝ} (hab : a ≤ b)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    r ^ (b - a) * ((1 + r ^ a) / (1 + r ^ b)) ^ 2 ≤ 1 := by
  have hpos : 0 < (1 + r ^ b) ^ 2 := by positivity
  rw [div_pow, mul_div_assoc', div_le_one hpos]
  have hid : (1 + r ^ b) ^ 2 - r ^ (b - a) * (1 + r ^ a) ^ 2 =
      (1 - r ^ (b - a)) * (1 - r ^ (a + b)) := by
    have hp1 : r ^ (b - a) * r ^ a = r ^ b := by rw [← pow_add, Nat.sub_add_cancel hab]
    have hp2 : r ^ (b - a) * (r ^ a) ^ 2 = r ^ (a + b) := by
      rw [sq, ← mul_assoc, hp1, ← pow_add, add_comm]
    have hp3 : r ^ (b - a) * r ^ (a + b) = (r ^ b) ^ 2 := by
      rw [← pow_add, sq, ← pow_add]; congr 1; omega
    linear_combination -2 * hp1 - hp2 - hp3
  have hnn1 : 0 ≤ 1 - r ^ (b - a) := by linarith [pow_le_one₀ hr0 hr1 (n := b - a)]
  have hnn2 : 0 ≤ 1 - r ^ (a + b) := by linarith [pow_le_one₀ hr0 hr1 (n := a + b)]
  nlinarith

private lemma five_one_add_pow6_ge {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    4 * x * (1 + x) ≤ 5 * (1 + x ^ 6) := by
  have hid : 5 * (1 + x ^ 6) - 4 * x * (1 + x) =
      5 * (x ^ 3 - 1 / 2) ^ 2 + (5 * x + 4) * (x - 4 / 5) ^ 2 + (119 / 100 - 4 / 5 * x) := by ring
  nlinarith [sq_nonneg (x ^ 3 - 1 / 2), sq_nonneg (x - 4 / 5)]

private lemma tildeD_step_prod2_le {n j : ℕ} {r : ℝ} (hj : 1 ≤ j) (hle : 6 * j + 2 ≤ n)
    (hr0 : 0 < r) (hr1 : r < 1) :
    ∏ k ∈ Finset.Icc (n - 3 * j) (n - j - 1), (1 + r ^ (3 * k)) ≤
      ((1 + r ^ (n - 3 * j) + r ^ (2 * (n - 3 * j))) *
       (1 + r ^ (n - 3 * j + 1) + r ^ (2 * (n - 3 * j + 1))) *
       (1 + r ^ (n - 3 * j + 2) + r ^ (2 * (n - 3 * j + 2)))) *
      (∏ k ∈ Finset.Icc (n - 3 * (j - 1)) (n - (j - 1) - 1), (1 + r ^ (3 * k))) := by
  have h13_le : ∀ t : ℕ, 1 + r ^ (3 * t) ≤ 1 + r ^ t + r ^ (2 * t) := by
    intro t
    have : r ^ (3 * t) ≤ r ^ t := pow_le_pow_of_le_one hr0.le hr1.le (by omega)
    have : 0 ≤ r ^ (2 * t) := by positivity
    linarith
  by_cases hj1 : j = 1
  · subst hj1
    have hI1 : Finset.Icc (n - 3 * 1) (n - 1 - 1) = {n - 3, n - 2} := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
    have hI0 : Finset.Icc (n - 3 * (1 - 1)) (n - (1 - 1) - 1) = ∅ := by
      ext k; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    rw [hI1, hI0, Finset.prod_empty, mul_one,
        Finset.prod_insert (by simp only [Finset.mem_singleton]; omega), Finset.prod_singleton]
    have h1 := h13_le (n - 3)
    have h2 := h13_le (n - 2)
    have h3 : (1 : ℝ) ≤ 1 + r ^ (n - 3 * 1 + 2) + r ^ (2 * (n - 3 * 1 + 2)) := by
      have : 0 ≤ r ^ (n - 3 * 1 + 2) := by positivity
      have : 0 ≤ r ^ (2 * (n - 3 * 1 + 2)) := by positivity
      linarith
    have h1' : 1 + r ^ (3 * (n - 3)) ≤ 1 + r ^ (n - 3 * 1) + r ^ (2 * (n - 3 * 1)) := by
      simpa [show n - 3 * 1 = n - 3 by omega] using h1
    have h2' : 1 + r ^ (3 * (n - 2)) ≤ 1 + r ^ (n - 3 * 1 + 1) + r ^ (2 * (n - 3 * 1 + 1)) := by
      simpa [show n - 3 * 1 + 1 = n - 2 by omega] using h2
    have hm := mul_le_mul h1' h2' (by positivity) (by positivity)
    have hnn : 0 ≤ (1 + r ^ (n - 3 * 1) + r ^ (2 * (n - 3 * 1))) *
        (1 + r ^ (n - 3 * 1 + 1) + r ^ (2 * (n - 3 * 1 + 1))) := by positivity
    nlinarith only [hm, h3, hnn]
  · have hI1 : Finset.Icc (n - 3 * j) (n - j - 1) =
        {n - 3 * j, n - 3 * j + 1, n - 3 * j + 2} ∪ Finset.Icc (n - 3 * j + 3) (n - j - 1) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; omega
    have hd1 : Disjoint ({n - 3 * j, n - 3 * j + 1, n - 3 * j + 2} : Finset ℕ) (Finset.Icc (n - 3 * j + 3) (n - j - 1)) := by
      rw [Finset.disjoint_left]; intro k h1 h2
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at h1 h2; omega
    have hI2 : Finset.Icc (n - 3 * (j - 1)) (n - (j - 1) - 1) =
        insert (n - j) (Finset.Icc (n - 3 * j + 3) (n - j - 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hI1, Finset.prod_union hd1, hI2,
        Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
        Finset.prod_insert (by simp only [Finset.mem_singleton]; omega),
        Finset.prod_singleton,
        Finset.prod_insert (by simp only [Finset.mem_Icc]; omega)]
    have hm := mul_le_mul (mul_le_mul (h13_le (n - 3 * j)) (h13_le (n - 3 * j + 1)) (by positivity) (by positivity))
      (h13_le (n - 3 * j + 2)) (by positivity) (by positivity)
    have h4 : (1 : ℝ) ≤ 1 + r ^ (3 * (n - j)) := by linarith [pow_nonneg hr0.le (3 * (n - j))]
    have hnn1 : 0 ≤ (1 + r ^ (n - 3 * j) + r ^ (2 * (n - 3 * j))) *
        (1 + r ^ (n - 3 * j + 1) + r ^ (2 * (n - 3 * j + 1))) *
        (1 + r ^ (n - 3 * j + 2) + r ^ (2 * (n - 3 * j + 2))) := by positivity
    have hbr : (1 + r ^ (3 * (n - 3 * j))) * ((1 + r ^ (3 * (n - 3 * j + 1))) * (1 + r ^ (3 * (n - 3 * j + 2)))) ≤
        ((1 + r ^ (n - 3 * j) + r ^ (2 * (n - 3 * j))) *
         (1 + r ^ (n - 3 * j + 1) + r ^ (2 * (n - 3 * j + 1))) *
         (1 + r ^ (n - 3 * j + 2) + r ^ (2 * (n - 3 * j + 2)))) * (1 + r ^ (3 * (n - j))) := by
      have hm' : (1 + r ^ (3 * (n - 3 * j))) * ((1 + r ^ (3 * (n - 3 * j + 1))) * (1 + r ^ (3 * (n - 3 * j + 2)))) ≤
          (1 + r ^ (n - 3 * j) + r ^ (2 * (n - 3 * j))) *
          (1 + r ^ (n - 3 * j + 1) + r ^ (2 * (n - 3 * j + 1))) *
          (1 + r ^ (n - 3 * j + 2) + r ^ (2 * (n - 3 * j + 2))) := by
        have hassoc : (1 + r ^ (3 * (n - 3 * j))) * ((1 + r ^ (3 * (n - 3 * j + 1))) * (1 + r ^ (3 * (n - 3 * j + 2)))) =
            (1 + r ^ (3 * (n - 3 * j))) * (1 + r ^ (3 * (n - 3 * j + 1))) * (1 + r ^ (3 * (n - 3 * j + 2))) := by ring
        rw [hassoc]; exact hm
      nlinarith only [hm', h4, hnn1]
    have hP_nn : 0 ≤ ∏ k ∈ Finset.Icc (n - 3 * j + 3) (n - j - 1), (1 + r ^ (3 * k)) :=
      Finset.prod_nonneg fun _ _ => by positivity
    have hmul := mul_le_mul_of_nonneg_right hbr hP_nn
    have hrhs : (((1 + r ^ (n - 3 * j) + r ^ (2 * (n - 3 * j))) *
         (1 + r ^ (n - 3 * j + 1) + r ^ (2 * (n - 3 * j + 1))) *
         (1 + r ^ (n - 3 * j + 2) + r ^ (2 * (n - 3 * j + 2)))) * (1 + r ^ (3 * (n - j)))) *
        (∏ k ∈ Finset.Icc (n - 3 * j + 3) (n - j - 1), (1 + r ^ (3 * k))) =
        ((1 + r ^ (n - 3 * j) + r ^ (2 * (n - 3 * j))) *
         (1 + r ^ (n - 3 * j + 1) + r ^ (2 * (n - 3 * j + 1))) *
         (1 + r ^ (n - 3 * j + 2) + r ^ (2 * (n - 3 * j + 2)))) *
        ((1 + r ^ (3 * (n - j))) * ∏ k ∈ Finset.Icc (n - 3 * j + 3) (n - j - 1), (1 + r ^ (3 * k))) := by ring
    exact le_trans hmul hrhs.le

private lemma tildeD_step_rat_le {j : ℕ} {r : ℝ} (hj : 1 ≤ j) (hr0 : 0 < r) (hr1 : r < 1) :
    r ^ (6 * j) * ((1 - r ^ (3 * j - 1)) / (1 - r ^ (6 * j))) *
      ((1 - r ^ (3 * j + 1)) / (1 - r ^ (6 * j + 3))) ≤
      (((3 * j - 1 : ℕ) : ℝ) * ((3 * j + 1 : ℕ) : ℝ)) /
        (18 * (j : ℝ) * ((2 * j + 1 : ℕ) : ℝ)) := by
  have hrat_sq : (r ^ (6 * j) * ((1 - r ^ (3 * j - 1)) / (1 - r ^ (6 * j))) *
      ((1 - r ^ (3 * j + 1)) / (1 - r ^ (6 * j + 3)))) ^ 2 ≤
      ((((3 * j - 1 : ℕ) : ℝ) * ((3 * j + 1 : ℕ) : ℝ)) /
        (18 * (j : ℝ) * ((2 * j + 1 : ℕ) : ℝ))) ^ 2 := by
    have hr1_b := r_pow_one_sub_ratio_sq_le (by omega : 1 ≤ 3 * j - 1) (by omega : 3 * j - 1 ≤ 6 * j) hr0 hr1
    have hr2_b := r_pow_one_sub_ratio_sq_le (by omega : 1 ≤ 3 * j + 1) (by omega : 3 * j + 1 ≤ 6 * j + 3) hr0 hr1
    have hpow_le : (r ^ (6 * j)) ^ 2 ≤ r ^ (6 * j - (3 * j - 1)) * r ^ ((6 * j + 3) - (3 * j + 1)) := by
      rw [← pow_mul, ← pow_add]; exact pow_le_pow_of_le_one hr0.le hr1.le (by omega)
    have hmul := mul_le_mul hr1_b hr2_b (by positivity) (by positivity)
    have hrhs_eq : (((3 * j - 1 : ℕ) : ℝ) / ((6 * j : ℕ) : ℝ)) ^ 2 *
        (((3 * j + 1 : ℕ) : ℝ) / ((6 * j + 3 : ℕ) : ℝ)) ^ 2 =
        ((((3 * j - 1 : ℕ) : ℝ) * ((3 * j + 1 : ℕ) : ℝ)) /
          (18 * (j : ℝ) * ((2 * j + 1 : ℕ) : ℝ))) ^ 2 := by
      have h6 : ((6 * j : ℕ) : ℝ) = 6 * (j : ℝ) := by push_cast; ring
      have h63 : ((6 * j + 3 : ℕ) : ℝ) = 3 * ((2 * j + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [h6, h63]; ring
    rw [hrhs_eq] at hmul
    calc (r ^ (6 * j) * ((1 - r ^ (3 * j - 1)) / (1 - r ^ (6 * j))) *
            ((1 - r ^ (3 * j + 1)) / (1 - r ^ (6 * j + 3)))) ^ 2
        = (r ^ (6 * j)) ^ 2 * (((1 - r ^ (3 * j - 1)) / (1 - r ^ (6 * j))) ^ 2 *
            ((1 - r ^ (3 * j + 1)) / (1 - r ^ (6 * j + 3))) ^ 2) := by ring
      _ ≤ (r ^ (6 * j - (3 * j - 1)) * r ^ ((6 * j + 3) - (3 * j + 1))) *
            (((1 - r ^ (3 * j - 1)) / (1 - r ^ (6 * j))) ^ 2 *
            ((1 - r ^ (3 * j + 1)) / (1 - r ^ (6 * j + 3))) ^ 2) :=
          mul_le_mul_of_nonneg_right hpow_le (by positivity)
      _ = (r ^ (6 * j - (3 * j - 1)) * ((1 - r ^ (3 * j - 1)) / (1 - r ^ (6 * j))) ^ 2) *
          (r ^ ((6 * j + 3) - (3 * j + 1)) * ((1 - r ^ (3 * j + 1)) / (1 - r ^ (6 * j + 3))) ^ 2) := by ring
      _ ≤ _ := hmul
  have h1 : 0 ≤ 1 - r ^ (3 * j - 1) := by linarith [pow_le_one₀ hr0.le hr1.le (n := 3 * j - 1)]
  have h2 : 0 ≤ 1 - r ^ (3 * j + 1) := by linarith [pow_le_one₀ hr0.le hr1.le (n := 3 * j + 1)]
  have h3 : 0 ≤ 1 - r ^ (6 * j) := by linarith [pow_le_one₀ hr0.le hr1.le (n := 6 * j)]
  have h4 : 0 ≤ 1 - r ^ (6 * j + 3) := by linarith [pow_le_one₀ hr0.le hr1.le (n := 6 * j + 3)]
  nlinarith only [hrat_sq, show 0 ≤ r ^ (6 * j) * ((1 - r ^ (3 * j - 1)) / (1 - r ^ (6 * j))) *
    ((1 - r ^ (3 * j + 1)) / (1 - r ^ (6 * j + 3))) by positivity,
    show (0 : ℝ) ≤ (((3 * j - 1 : ℕ) : ℝ) * ((3 * j + 1 : ℕ) : ℝ)) /
      (18 * (j : ℝ) * ((2 * j + 1 : ℕ) : ℝ)) by positivity]

private lemma tildeD_step_case1 {n j : ℕ} {r : ℝ} (hj : 1 ≤ j) (hle : 6 * j + 2 ≤ n)
    (hr0 : 0 < r) (hr1 : r < 1) :
    tD1 n j r ≤
      (((3 * j - 1 : ℕ) : ℝ) * ((3 * j + 1 : ℕ) : ℝ)) /
        (18 * (j : ℝ) * ((2 * j + 1 : ℕ) : ℝ)) * tD1 n (j - 1) r := by
  set m := j - 1
  have hjm : j = m + 1 := by omega
  unfold tD1
  have hqb_m : qfac r 3 (3 * (j - 1) + 1) / (qfac r 3 (j - 1) * qfac r 3 (2 * (j - 1) + 1)) =
      qfac r 3 (3 * m + 1) / (qfac r 3 m * qfac r 3 (2 * m + 1)) := by
    rw [show 3 * (j - 1) + 1 = 3 * m + 1 by omega, show j - 1 = m by omega,
        show 2 * (j - 1) + 1 = 2 * m + 1 by omega]
  rw [hqb_m]
  have hIcc1 : Finset.Icc (3 * (j - 1) + 2) (n - 3 * (j - 1) - 1) =
      ({3 * j - 1, 3 * j, 3 * j + 1} ∪ Finset.Icc (3 * j + 2) (n - 3 * j - 1)) ∪
        {n - 3 * j, n - 3 * j + 1, n - 3 * j + 2} := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; omega
  have hdisjA : Disjoint ({3 * j - 1, 3 * j, 3 * j + 1} : Finset ℕ) (Finset.Icc (3 * j + 2) (n - 3 * j - 1)) := by
    rw [Finset.disjoint_left]; intro k hk1 hk2
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at hk1 hk2; omega
  have hdisjB : Disjoint ({3 * j - 1, 3 * j, 3 * j + 1} ∪ Finset.Icc (3 * j + 2) (n - 3 * j - 1))
      ({n - 3 * j, n - 3 * j + 1, n - 3 * j + 2} : Finset ℕ) := by
    rw [Finset.disjoint_left]; intro k hk1 hk2
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at hk1 hk2; omega
  have hprod1 : ∏ k ∈ Finset.Icc (3 * (j - 1) + 2) (n - 3 * (j - 1) - 1), (1 + r ^ k + r ^ (2 * k)) =
      ((1 + r ^ (3 * j - 1) + r ^ (2 * (3 * j - 1))) *
       (1 + r ^ (3 * j) + r ^ (2 * (3 * j))) *
       (1 + r ^ (3 * j + 1) + r ^ (2 * (3 * j + 1)))) *
      (∏ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1), (1 + r ^ k + r ^ (2 * k))) *
      ((1 + r ^ (n - 3 * j) + r ^ (2 * (n - 3 * j))) *
       (1 + r ^ (n - 3 * j + 1) + r ^ (2 * (n - 3 * j + 1))) *
       (1 + r ^ (n - 3 * j + 2) + r ^ (2 * (n - 3 * j + 2)))) := by
    rw [hIcc1, Finset.prod_union hdisjB, Finset.prod_union hdisjA]
    have hbot : ∏ k ∈ ({3 * j - 1, 3 * j, 3 * j + 1} : Finset ℕ), (1 + r ^ k + r ^ (2 * k)) =
        (1 + r ^ (3 * j - 1) + r ^ (2 * (3 * j - 1))) *
        (1 + r ^ (3 * j) + r ^ (2 * (3 * j))) *
        (1 + r ^ (3 * j + 1) + r ^ (2 * (3 * j + 1))) := by
      rw [Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
          Finset.prod_insert (by simp only [Finset.mem_singleton]; omega), Finset.prod_singleton]; ring
    have htop : ∏ k ∈ ({n - 3 * j, n - 3 * j + 1, n - 3 * j + 2} : Finset ℕ), (1 + r ^ k + r ^ (2 * k)) =
        (1 + r ^ (n - 3 * j) + r ^ (2 * (n - 3 * j))) *
        (1 + r ^ (n - 3 * j + 1) + r ^ (2 * (n - 3 * j + 1))) *
        (1 + r ^ (n - 3 * j + 2) + r ^ (2 * (n - 3 * j + 2))) := by
      rw [Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
          Finset.prod_insert (by simp only [Finset.mem_singleton]; omega), Finset.prod_singleton]; ring
    rw [hbot, htop]
  have hprod2_le := tildeD_step_prod2_le hj hle hr0 hr1
  have hrat_le := tildeD_step_rat_le hj hr0 hr1
  have hqf_top : qfac r 3 (3 * j + 1) = qfac r 3 (3 * m + 1) *
      (1 - r ^ (3 * (3 * j - 1))) * (1 - r ^ (3 * (3 * j))) * (1 - r ^ (3 * (3 * j + 1))) := by
    have hl : qfac r 3 (3 * j + 1) = qfac r 3 (((3 * m + 1 + 1) + 1) + 1) := by congr 1; omega
    rw [hl, qfac_succ, qfac_succ, qfac_succ]
    rw [show 3 * m + 1 + 1 = 3 * j - 1 by omega, show 3 * j - 1 + 1 = 3 * j by omega,
        show 3 * m + 3 + 1 = 3 * j + 1 by omega]
  have hqf_j : qfac r 3 j = qfac r 3 m * (1 - r ^ (3 * j)) := by
    rw [hjm, qfac_succ, show 3 * (m + 1) = 3 * j by omega]
  have hqf_2j : qfac r 3 (2 * j + 1) = qfac r 3 (2 * m + 1) *
      (1 - r ^ (6 * j)) * (1 - r ^ (6 * j + 3)) := by
    have hl : qfac r 3 (2 * j + 1) = qfac r 3 ((2 * m + 1 + 1) + 1) := by congr 1; omega
    rw [hl, qfac_succ, qfac_succ,
        show 3 * (2 * m + 1 + 1) = 6 * j by omega, show 3 * (2 * m + 1 + 1 + 1) = 6 * j + 3 by omega]
  have hcyc : ∀ t : ℕ, 1 - r ^ (3 * t) = (1 - r ^ t) * (1 + r ^ t + r ^ (2 * t)) := by
    intro t; rw [show 3 * t = t * 3 by ring, show 2 * t = t * 2 by ring, pow_mul, pow_mul]; ring
  have hpow : r ^ (3 * j ^ 2 + 3 * j) = r ^ (3 * (j - 1) ^ 2 + 3 * (j - 1)) * r ^ (6 * j) := by
    rw [← pow_add]; congr 1; rw [show j - 1 = m by omega, hjm]; ring
  have hqf_eq : qfac r 3 (3 * j + 1) / (qfac r 3 j * qfac r 3 (2 * j + 1)) =
      (qfac r 3 (3 * m + 1) / (qfac r 3 m * qfac r 3 (2 * m + 1))) *
      ((1 + r ^ (3 * j - 1) + r ^ (2 * (3 * j - 1))) *
       (1 + r ^ (3 * j) + r ^ (2 * (3 * j))) *
       (1 + r ^ (3 * j + 1) + r ^ (2 * (3 * j + 1)))) *
      ((1 - r ^ (3 * j - 1)) / (1 - r ^ (6 * j))) *
      ((1 - r ^ (3 * j + 1)) / (1 - r ^ (6 * j + 3))) := by
    rw [hqf_top, hqf_j, hqf_2j, hcyc (3 * j - 1), hcyc (3 * j), hcyc (3 * j + 1)]
    have hn1 : 1 - r ^ (3 * j) ≠ 0 := by linarith [pow_lt_one₀ hr0.le hr1 (by omega : 3 * j ≠ 0)]
    have hn2 : 1 - r ^ (6 * j) ≠ 0 := by linarith [pow_lt_one₀ hr0.le hr1 (by omega : 6 * j ≠ 0)]
    have hn3 : 1 - r ^ (6 * j + 3) ≠ 0 := by linarith [pow_lt_one₀ hr0.le hr1 (by omega : 6 * j + 3 ≠ 0)]
    have hq2 : qfac r 3 m ≠ 0 := (by unfold qfac; exact (Finset.prod_pos fun i _ => by linarith [pow_lt_one₀ hr0.le hr1 (by omega : 3 * (i + 1) ≠ 0)]).ne')
    have hq3 : qfac r 3 (2 * m + 1) ≠ 0 := (by unfold qfac; exact (Finset.prod_pos fun i _ => by linarith [pow_lt_one₀ hr0.le hr1 (by omega : 3 * (i + 1) ≠ 0)]).ne')
    have halg : ∀ (Q1 Q2 Q3 D1 D2 D3 E1 E2 E3 F1 F2 : ℝ),
        D2 ≠ 0 → F1 ≠ 0 → F2 ≠ 0 → Q2 ≠ 0 → Q3 ≠ 0 →
        Q1 * (D1 * E1) * (D2 * E2) * (D3 * E3) / (Q2 * D2 * (Q3 * F1 * F2)) =
        (Q1 / (Q2 * Q3)) * (E1 * E2 * E3) * (D1 / F1) * (D3 / F2) := by
      intro Q1 Q2 Q3 D1 D2 D3 E1 E2 E3 F1 F2 hD2 hF1 hF2 hQ2 hQ3
      field_simp [hD2, hF1, hF2, hQ2, hQ3]
    exact halg _ _ _ _ _ _ _ _ _ _ _ hn1 hn2 hn3 hq2 hq3
  have hbase_nn : 0 ≤ r ^ (3 * (j - 1) ^ 2 + 3 * (j - 1)) *
      (∏ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1), (1 + r ^ k + r ^ (2 * k))) *
      (qfac r 3 (3 * m + 1) / (qfac r 3 m * qfac r 3 (2 * m + 1))) *
      ((1 + r ^ (3 * j - 1) + r ^ (2 * (3 * j - 1))) *
       (1 + r ^ (3 * j) + r ^ (2 * (3 * j))) *
       (1 + r ^ (3 * j + 1) + r ^ (2 * (3 * j + 1)))) := by
    have hq1 : 0 < qfac r 3 (3 * m + 1) := by
      unfold qfac; exact Finset.prod_pos fun i _ => by linarith [pow_lt_one₀ hr0.le hr1 (by omega : 3 * (i + 1) ≠ 0)]
    have hq2 : 0 < qfac r 3 m := by
      unfold qfac; exact Finset.prod_pos fun i _ => by linarith [pow_lt_one₀ hr0.le hr1 (by omega : 3 * (i + 1) ≠ 0)]
    have hq3 : 0 < qfac r 3 (2 * m + 1) := by
      unfold qfac; exact Finset.prod_pos fun i _ => by linarith [pow_lt_one₀ hr0.le hr1 (by omega : 3 * (i + 1) ≠ 0)]
    exact mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hr0.le _)
      (Finset.prod_nonneg fun _ _ => by positivity)) (div_nonneg hq1.le (mul_nonneg hq2.le hq3.le))) (by positivity)
  have hstep := mul_le_mul_of_nonneg_left
    (mul_le_mul hrat_le hprod2_le (Finset.prod_nonneg fun _ _ => by positivity)
      (by positivity : (0 : ℝ) ≤ (((3 * j - 1 : ℕ) : ℝ) * ((3 * j + 1 : ℕ) : ℝ)) /
        (18 * (j : ℝ) * ((2 * j + 1 : ℕ) : ℝ)))) hbase_nn
  rw [hpow, hqf_eq, hprod1]
  have hlhs : r ^ (3 * (j - 1) ^ 2 + 3 * (j - 1)) * r ^ (6 * j) *
      (∏ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1), (1 + r ^ k + r ^ (2 * k))) *
      (qfac r 3 (3 * m + 1) / (qfac r 3 m * qfac r 3 (2 * m + 1)) *
        ((1 + r ^ (3 * j - 1) + r ^ (2 * (3 * j - 1))) *
         (1 + r ^ (3 * j) + r ^ (2 * (3 * j))) *
         (1 + r ^ (3 * j + 1) + r ^ (2 * (3 * j + 1)))) *
        ((1 - r ^ (3 * j - 1)) / (1 - r ^ (6 * j))) *
        ((1 - r ^ (3 * j + 1)) / (1 - r ^ (6 * j + 3)))) *
      (∏ k ∈ Finset.Icc (n - 3 * j) (n - j - 1), (1 + r ^ (3 * k))) =
      (r ^ (3 * (j - 1) ^ 2 + 3 * (j - 1)) *
        (∏ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1), (1 + r ^ k + r ^ (2 * k))) *
        (qfac r 3 (3 * m + 1) / (qfac r 3 m * qfac r 3 (2 * m + 1))) *
        ((1 + r ^ (3 * j - 1) + r ^ (2 * (3 * j - 1))) *
         (1 + r ^ (3 * j) + r ^ (2 * (3 * j))) *
         (1 + r ^ (3 * j + 1) + r ^ (2 * (3 * j + 1))))) *
      ((r ^ (6 * j) * ((1 - r ^ (3 * j - 1)) / (1 - r ^ (6 * j))) *
        ((1 - r ^ (3 * j + 1)) / (1 - r ^ (6 * j + 3)))) *
        (∏ k ∈ Finset.Icc (n - 3 * j) (n - j - 1), (1 + r ^ (3 * k)))) := by ring
  have hrhs : (r ^ (3 * (j - 1) ^ 2 + 3 * (j - 1)) *
        (∏ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1), (1 + r ^ k + r ^ (2 * k))) *
        (qfac r 3 (3 * m + 1) / (qfac r 3 m * qfac r 3 (2 * m + 1))) *
        ((1 + r ^ (3 * j - 1) + r ^ (2 * (3 * j - 1))) *
         (1 + r ^ (3 * j) + r ^ (2 * (3 * j))) *
         (1 + r ^ (3 * j + 1) + r ^ (2 * (3 * j + 1))))) *
      ((((3 * j - 1 : ℕ) : ℝ) * ((3 * j + 1 : ℕ) : ℝ)) /
        (18 * (j : ℝ) * ((2 * j + 1 : ℕ) : ℝ)) *
        (((1 + r ^ (n - 3 * j) + r ^ (2 * (n - 3 * j))) *
          (1 + r ^ (n - 3 * j + 1) + r ^ (2 * (n - 3 * j + 1))) *
          (1 + r ^ (n - 3 * j + 2) + r ^ (2 * (n - 3 * j + 2)))) *
          (∏ k ∈ Finset.Icc (n - 3 * (j - 1)) (n - (j - 1) - 1), (1 + r ^ (3 * k))))) =
      (((3 * j - 1 : ℕ) : ℝ) * ((3 * j + 1 : ℕ) : ℝ)) /
        (18 * (j : ℝ) * ((2 * j + 1 : ℕ) : ℝ)) *
        (r ^ (3 * (j - 1) ^ 2 + 3 * (j - 1)) *
          (((1 + r ^ (3 * j - 1) + r ^ (2 * (3 * j - 1))) *
            (1 + r ^ (3 * j) + r ^ (2 * (3 * j))) *
            (1 + r ^ (3 * j + 1) + r ^ (2 * (3 * j + 1)))) *
            (∏ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1), (1 + r ^ k + r ^ (2 * k))) *
            ((1 + r ^ (n - 3 * j) + r ^ (2 * (n - 3 * j))) *
             (1 + r ^ (n - 3 * j + 1) + r ^ (2 * (n - 3 * j + 1))) *
             (1 + r ^ (n - 3 * j + 2) + r ^ (2 * (n - 3 * j + 2))))) *
          (qfac r 3 (3 * m + 1) / (qfac r 3 m * qfac r 3 (2 * m + 1))) *
          (∏ k ∈ Finset.Icc (n - 3 * (j - 1)) (n - (j - 1) - 1), (1 + r ^ (3 * k)))) := by ring
  rw [hlhs, ← hrhs]
  exact hstep

private lemma tildeD_case1_le {n j : ℕ} {r : ℝ} (hn : 2 ≤ n) (hle : 6 * j + 2 ≤ n)
    (hr0 : 0 < r) (hr1 : r < 1) :
    tD1 n j r ≤ dSeq j * P0r n r := by
  induction j with
  | zero => simp [dSeq, tD1_zero n hn hr0 hr1]
  | succ m ih =>
    have hst := tildeD_step_case1 (by omega : 1 ≤ m + 1) hle hr0 hr1
    simp only [Nat.add_sub_cancel] at hst
    have ih' := ih (by omega)
    have hfac_nn : (0 : ℝ) ≤ (((3 * (m + 1) - 1 : ℕ) : ℝ) * ((3 * (m + 1) + 1 : ℕ) : ℝ)) /
        (18 * ((m + 1 : ℕ) : ℝ) * ((2 * (m + 1) + 1 : ℕ) : ℝ)) := by positivity
    calc tD1 n (m + 1) r
        ≤ (((3 * (m + 1) - 1 : ℕ) : ℝ) * ((3 * (m + 1) + 1 : ℕ) : ℝ)) /
            (18 * ((m + 1 : ℕ) : ℝ) * ((2 * (m + 1) + 1 : ℕ) : ℝ)) * tD1 n m r := hst
      _ ≤ (((3 * (m + 1) - 1 : ℕ) : ℝ) * ((3 * (m + 1) + 1 : ℕ) : ℝ)) /
            (18 * ((m + 1 : ℕ) : ℝ) * ((2 * (m + 1) + 1 : ℕ) : ℝ)) * (dSeq m * P0r n r) :=
          mul_le_mul_of_nonneg_left ih' hfac_nn
      _ = dSeq (m + 1) * P0r n r := by
          rw [show dSeq (m + 1) = (((3 * (m + 1) - 1 : ℕ) : ℝ) * ((3 * (m + 1) + 1 : ℕ) : ℝ)) /
            (18 * ((m + 1 : ℕ) : ℝ) * ((2 * (m + 1) + 1 : ℕ) : ℝ)) * dSeq m from rfl]
          ring


private lemma tD2_M6_le_tildeD {n : ℕ} {r : ℝ} (hn : 8 ≤ n) (hr0 : 0 < r) (hr1 : r < 1) :
    tD2 n ((n - 2) / 6) r ≤ tD1 n ((n - 2) / 6) r := by
  set M6 := (n - 2) / 6
  set M := (n - 1) / 3
  set d := M - 2 * M6
  have hd_le : d ≤ 2 := by omega
  have hM_eq : M = 2 * M6 + d := by omega
  unfold tD2 tD1
  dsimp only
  have hempty : Finset.Icc (n - 3 * M6) (3 * M6 + 1) = ∅ := by
    ext k; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
  rw [hempty, Finset.filter_empty, Finset.prod_empty, mul_one,
      show M - M6 = M6 + d by omega]
  have hIcc_s1 : Finset.Icc (3 * M6 + 2) (n - 3 * M6 - 1) =
      Finset.Icc (3 * M6 + 2) (M + M6 + 1) ∪ Finset.Icc (M + M6 + 2) (n - 3 * M6 - 1) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj1 : Disjoint (Finset.Icc (3 * M6 + 2) (M + M6 + 1)) (Finset.Icc (M + M6 + 2) (n - 3 * M6 - 1)) := by
    rw [Finset.disjoint_left]; intro k h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
  have hIcc_s2 : Finset.Icc (M + M6 + 2) (n - M6 - 1) =
      Finset.Icc (M + M6 + 2) (n - 3 * M6 - 1) ∪ Finset.Icc (n - 3 * M6) (n - M6 - 1) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj2 : Disjoint (Finset.Icc (M + M6 + 2) (n - 3 * M6 - 1)) (Finset.Icc (n - 3 * M6) (n - M6 - 1)) := by
    rw [Finset.disjoint_left]; intro k h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
  rw [hIcc_s1, Finset.prod_union hdisj1, hIcc_s2, Finset.prod_union hdisj2]
  have hpart2 : ∏ k ∈ Finset.Icc (M + M6 + 2) (n - 3 * M6 - 1), (1 + r ^ (3 * k)) ≤
      ∏ k ∈ Finset.Icc (M + M6 + 2) (n - 3 * M6 - 1), (1 + r ^ k + r ^ (2 * k)) := by
    apply Finset.prod_le_prod (fun _ _ => by positivity)
    intro k _; linarith [pow_le_pow_of_le_one hr0.le hr1.le (by omega : k ≤ 3 * k), pow_nonneg hr0.le (2 * k)]
  have hqf_pos : ∀ k, 0 < qfac r 3 k := fun k => by
    unfold qfac; exact Finset.prod_pos fun i _ => by linarith [pow_lt_one₀ hr0.le hr1 (by omega : 3 * (i + 1) ≠ 0)]
  have hpart1 : qfac r 3 (M + M6 + 1) / (qfac r 3 (2 * M6 + 1) * qfac r 3 (M6 + d)) ≤
      (∏ k ∈ Finset.Icc (3 * M6 + 2) (M + M6 + 1), (1 + r ^ k + r ^ (2 * k))) *
        (qfac r 3 (3 * M6 + 1) / (qfac r 3 M6 * qfac r 3 (2 * M6 + 1))) := by
    have hcyc : ∀ t : ℕ, 1 - r ^ (3 * t) = (1 - r ^ t) * (1 + r ^ t + r ^ (2 * t)) := by
      intro t; rw [show 3 * t = t * 3 by ring, show 2 * t = t * 2 by ring, pow_mul, pow_mul]; ring
    interval_cases d
    · have h1 : M + M6 + 1 = 3 * M6 + 1 := by omega
      have hI : Finset.Icc (3 * M6 + 2) (3 * M6 + 1) = ∅ := by ext k; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
      rw [h1, hI, Finset.prod_empty, one_mul, mul_comm (qfac r 3 (2 * M6 + 1))]
      simp only [Nat.add_zero]; exact le_refl _
    · have h1 : M + M6 + 1 = 3 * M6 + 2 := by omega
      have hI : Finset.Icc (3 * M6 + 2) (3 * M6 + 2) = {3 * M6 + 2} := by ext k; simp only [Finset.mem_Icc, Finset.mem_singleton]; omega
      have hql : qfac r 3 (3 * M6 + 2) = qfac r 3 ((3 * M6 + 1) + 1) := by congr 1
      rw [h1, hI, Finset.prod_singleton, hql, qfac_succ r 3 (3 * M6 + 1), qfac_succ r 3 M6,
          show 3 * M6 + 1 + 1 = 3 * M6 + 2 by omega, hcyc (3 * M6 + 2)]
      have hle_f : 1 - r ^ (3 * M6 + 2) ≤ 1 - r ^ (3 * (M6 + 1)) := by
        linarith [pow_le_pow_of_le_one hr0.le hr1.le (by omega : 3 * M6 + 2 ≤ 3 * (M6 + 1))]
      have h1d : 0 < 1 - r ^ (3 * (M6 + 1)) := by linarith [pow_lt_one₀ hr0.le hr1 (by omega : 3 * (M6 + 1) ≠ 0)]
      have halg : ∀ (Q1 Q2 Q3 A B C : ℝ), Q2 ≠ 0 → Q3 ≠ 0 → C ≠ 0 →
          Q1 * (A * B) / (Q3 * (Q2 * C)) = (A / C) * (B * (Q1 / (Q2 * Q3))) := by
        intro Q1 Q2 Q3 A B C h2 h3 hC; field_simp [h2, h3, hC]
      rw [halg _ _ _ _ _ _ (hqf_pos M6).ne' (hqf_pos (2 * M6 + 1)).ne' h1d.ne']
      exact mul_le_of_le_one_left
        (mul_nonneg (by positivity) (div_nonneg (hqf_pos _).le (mul_nonneg (hqf_pos _).le (hqf_pos _).le)))
        ((div_le_one h1d).mpr hle_f)
    · have h1 : M + M6 + 1 = 3 * M6 + 3 := by omega
      have hI : Finset.Icc (3 * M6 + 2) (3 * M6 + 3) = {3 * M6 + 2, 3 * M6 + 3} := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
      have hql1 : qfac r 3 (3 * M6 + 3) = qfac r 3 (((3 * M6 + 1) + 1) + 1) := by congr 1
      have hql2 : qfac r 3 (M6 + 2) = qfac r 3 ((M6 + 1) + 1) := by congr 1
      rw [h1, hI, Finset.prod_insert (by simp only [Finset.mem_singleton]; omega), Finset.prod_singleton,
          hql1, qfac_succ r 3 (3 * M6 + 1 + 1), qfac_succ r 3 (3 * M6 + 1),
          hql2, qfac_succ r 3 (M6 + 1), qfac_succ r 3 M6,
          show 3 * M6 + 1 + 1 = 3 * M6 + 2 by omega, show 3 * M6 + 2 + 1 = 3 * M6 + 3 by omega,
          hcyc (3 * M6 + 2), hcyc (3 * M6 + 3)]
      have hle_f1 : 1 - r ^ (3 * M6 + 2) ≤ 1 - r ^ (3 * (M6 + 1)) := by
        linarith [pow_le_pow_of_le_one hr0.le hr1.le (by omega : 3 * M6 + 2 ≤ 3 * (M6 + 1))]
      have hle_f2 : 1 - r ^ (3 * M6 + 3) ≤ 1 - r ^ (3 * (M6 + 1 + 1)) := by
        linarith [pow_le_pow_of_le_one hr0.le hr1.le (by omega : 3 * M6 + 3 ≤ 3 * (M6 + 1 + 1))]
      have h1d1 : 0 < 1 - r ^ (3 * (M6 + 1)) := by linarith [pow_lt_one₀ hr0.le hr1 (by omega : 3 * (M6 + 1) ≠ 0)]
      have h1d2 : 0 < 1 - r ^ (3 * (M6 + 1 + 1)) := by linarith [pow_lt_one₀ hr0.le hr1 (by omega : 3 * (M6 + 1 + 1) ≠ 0)]
      have halg : ∀ (Q1 Q2 Q3 A1 B1 A2 B2 C1 C2 : ℝ), Q2 ≠ 0 → Q3 ≠ 0 → C1 ≠ 0 → C2 ≠ 0 →
          Q1 * (A1 * B1) * (A2 * B2) / (Q3 * (Q2 * C1 * C2)) =
          ((A1 / C1) * (A2 / C2)) * (B1 * B2 * (Q1 / (Q2 * Q3))) := by
        intro Q1 Q2 Q3 A1 B1 A2 B2 C1 C2 h2 h3 hC1 hC2; field_simp [h2, h3, hC1, hC2]
      rw [halg _ _ _ _ _ _ _ _ _ (hqf_pos M6).ne' (hqf_pos (2 * M6 + 1)).ne' h1d1.ne' h1d2.ne']
      have hle12 : ((1 - r ^ (3 * M6 + 2)) / (1 - r ^ (3 * (M6 + 1)))) *
          ((1 - r ^ (3 * M6 + 3)) / (1 - r ^ (3 * (M6 + 1 + 1)))) ≤ 1 := by
        have ha1 := (div_le_one h1d1).mpr hle_f1
        have ha2 := (div_le_one h1d2).mpr hle_f2
        have hnn1 : 0 ≤ (1 - r ^ (3 * M6 + 2)) / (1 - r ^ (3 * (M6 + 1))) :=
          div_nonneg (by linarith [pow_le_one₀ hr0.le hr1.le (n := 3 * M6 + 2)]) h1d1.le
        have hnn2 : 0 ≤ (1 - r ^ (3 * M6 + 3)) / (1 - r ^ (3 * (M6 + 1 + 1))) :=
          div_nonneg (by linarith [pow_le_one₀ hr0.le hr1.le (n := 3 * M6 + 3)]) h1d2.le
        nlinarith only [ha1, ha2, hnn1, hnn2]
      exact mul_le_of_le_one_left
        (mul_nonneg (by positivity) (div_nonneg (hqf_pos _).le (mul_nonneg (hqf_pos _).le (hqf_pos _).le)))
        hle12
  have hbase_nn : 0 ≤ r ^ (3 * M6 ^ 2 + 3 * M6) *
      ∏ k ∈ Finset.Icc (n - 3 * M6) (n - M6 - 1), (1 + r ^ (3 * k)) :=
    mul_nonneg (pow_nonneg hr0.le _) (Finset.prod_nonneg fun _ _ => by positivity)
  have hpart1_nn : 0 ≤ (∏ k ∈ Finset.Icc (3 * M6 + 2) (M + M6 + 1), (1 + r ^ k + r ^ (2 * k))) *
      (qfac r 3 (3 * M6 + 1) / (qfac r 3 M6 * qfac r 3 (2 * M6 + 1))) :=
    mul_nonneg (Finset.prod_nonneg fun _ _ => by positivity)
      (div_nonneg (hqf_pos _).le (mul_nonneg (hqf_pos _).le (hqf_pos _).le))
  have h12 := mul_le_mul hpart1 hpart2 (Finset.prod_nonneg fun _ _ => by positivity) hpart1_nn
  have hfin := mul_le_mul_of_nonneg_left h12 hbase_nn
  linarith

private lemma tD2_step_le {n j : ℕ} {r : ℝ} (hn : 101 ≤ n)
    (hj_lo : (n - 2) / 6 + 1 ≤ j) (hj_hi : 3 * j + 1 < n) (hr0 : 0 < r) (hr1 : r < 1) :
    let M := (n - 1) / 3
    tD2 n j r ≤ 5 * (((M - j + 1 : ℕ) : ℝ) / ((3 * j - M : ℕ) : ℝ)) * tD2 n (j - 1) r := by
  intro M
  set m := j - 1
  have hjm : j = m + 1 := by omega
  have hqf_pos : ∀ k, 0 < qfac r 3 k := fun k => by
    unfold qfac; exact Finset.prod_pos fun i _ => by linarith [pow_lt_one₀ hr0.le hr1 (by omega : 3 * (i + 1) ≠ 0)]
  unfold tD2
  simp only []
  rw [show M - (j - 1) = M - j + 1 by omega,
      show M + (j - 1) + 1 = M + j by omega,
      show 2 * (j - 1) + 1 = 2 * m + 1 by omega]
  have hqf_a : qfac r 3 (M + j + 1) = qfac r 3 (M + j) * (1 - r ^ (3 * (M + j + 1))) := by
    rw [qfac_succ]
  have hqf_b : qfac r 3 (M - j + 1) = qfac r 3 (M - j) * (1 - r ^ (3 * (M - j + 1))) := by
    rw [qfac_succ]
  have hqf_c : qfac r 3 (2 * j + 1) = qfac r 3 (2 * m + 1) * (1 - r ^ (6 * j)) * (1 - r ^ (6 * j + 3)) := by
    have hl : qfac r 3 (2 * j + 1) = qfac r 3 ((2 * m + 1 + 1) + 1) := by congr 1; omega
    rw [hl, qfac_succ, qfac_succ,
        show 3 * (2 * m + 1 + 1) = 6 * j by omega, show 3 * (2 * m + 1 + 1 + 1) = 6 * j + 3 by omega]
  have hp2_m : ∏ k ∈ Finset.Icc (M + (j - 1) + 2) (n - (j - 1) - 1), (1 + r ^ (3 * k)) =
      (1 + r ^ (3 * (M + j + 1))) * (1 + r ^ (3 * (n - j))) *
      ∏ k ∈ Finset.Icc (M + j + 2) (n - j - 1), (1 + r ^ (3 * k)) := by
    have hI : Finset.Icc (M + (j - 1) + 2) (n - (j - 1) - 1) =
        insert (M + j + 1) (insert (n - j) (Finset.Icc (M + j + 2) (n - j - 1))) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hI, Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp; omega)]; ring
  have hp3_le : ∏ k ∈ (Finset.Icc (n - 3 * j) (3 * j + 1)).filter (fun k => ¬3 ∣ k), (1 + r ^ k) ≤
      4 * (1 + r ^ (3 * j - 1)) * (1 + r ^ (3 * j + 1)) *
      ∏ k ∈ (Finset.Icc (n - 3 * (j - 1)) (3 * (j - 1) + 1)).filter (fun k => ¬3 ∣ k), (1 + r ^ k) := by
    set S_j := (Finset.Icc (n - 3 * j) (3 * j + 1)).filter (fun k => ¬3 ∣ k)
    set S_m := (Finset.Icc (n - 3 * (j - 1)) (3 * (j - 1) + 1)).filter (fun k => ¬3 ∣ k)
    have hsub : S_m ⊆ S_j := by
      intro k hk; simp only [S_m, S_j, Finset.mem_filter, Finset.mem_Icc] at hk ⊢; exact ⟨⟨by omega, by omega⟩, hk.2⟩
    rw [← Finset.prod_sdiff hsub]
    have hsdiff_sub : S_j \ S_m ⊆
        ((Finset.Icc (n - 3 * j) (n - 3 * j + 2)).filter (fun k => ¬3 ∣ k)) ∪ {3 * j - 1, 3 * j + 1} := by
      intro k hk
      simp only [Finset.mem_sdiff, S_j, S_m, Finset.mem_filter, Finset.mem_Icc,
        Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hk ⊢
      by_cases h1 : k ≤ n - 3 * j + 2
      · exact Or.inl ⟨⟨hk.1.1.1, h1⟩, hk.1.2⟩
      · right; omega
    have hprod_sdiff : ∏ k ∈ S_j \ S_m, (1 + r ^ k) ≤
        ∏ k ∈ ((Finset.Icc (n - 3 * j) (n - 3 * j + 2)).filter (fun k => ¬3 ∣ k)) ∪ {3 * j - 1, 3 * j + 1}, (1 + r ^ k) := by
      rw [← Finset.prod_sdiff hsdiff_sub]
      exact le_mul_of_one_le_left (Finset.prod_nonneg fun _ _ => by positivity)
        (Finset.one_le_prod fun k _ => by linarith [pow_nonneg hr0.le k])
    have hprod_union : ∏ k ∈ ((Finset.Icc (n - 3 * j) (n - 3 * j + 2)).filter (fun k => ¬3 ∣ k)) ∪ {3 * j - 1, 3 * j + 1}, (1 + r ^ k) ≤
        (∏ k ∈ (Finset.Icc (n - 3 * j) (n - 3 * j + 2)).filter (fun k => ¬3 ∣ k), (1 + r ^ k)) *
        (∏ k ∈ ({3 * j - 1, 3 * j + 1} : Finset ℕ), (1 + r ^ k)) := by
      have hsub_u : (((Finset.Icc (n - 3 * j) (n - 3 * j + 2)).filter (fun k => ¬3 ∣ k)) ∪ {3 * j - 1, 3 * j + 1}) =
          ((Finset.Icc (n - 3 * j) (n - 3 * j + 2)).filter (fun k => ¬3 ∣ k)) ∪
            ({3 * j - 1, 3 * j + 1} \ ((Finset.Icc (n - 3 * j) (n - 3 * j + 2)).filter (fun k => ¬3 ∣ k))) := by
        ext k; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
      rw [hsub_u, Finset.prod_union disjoint_sdiff_self_right]
      apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg fun _ _ => by positivity)
      rw [← Finset.prod_sdiff (Finset.sdiff_subset (s := ({3 * j - 1, 3 * j + 1} : Finset ℕ))
        (t := (Finset.Icc (n - 3 * j) (n - 3 * j + 2)).filter (fun k => ¬3 ∣ k)))]
      exact le_mul_of_one_le_left (Finset.prod_nonneg fun _ _ => by positivity)
        (Finset.one_le_prod fun k _ => by linarith [pow_nonneg hr0.le k])
    have hcard_le : ((Finset.Icc (n - 3 * j) (n - 3 * j + 2)).filter (fun k => ¬3 ∣ k)).card ≤ 2 := by
      have h3 : (Finset.Icc (n - 3 * j) (n - 3 * j + 2)).card = 3 := by simp; omega
      have hdiv_mem : ∃ t ∈ Finset.Icc (n - 3 * j) (n - 3 * j + 2), 3 ∣ t := by
        set a := n - 3 * j
        rcases (show a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 by omega) with h | h | h
        · exact ⟨a, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · exact ⟨a + 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · exact ⟨a + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      rcases hdiv_mem with ⟨t, ht1, ht2⟩
      have hlt : ((Finset.Icc (n - 3 * j) (n - 3 * j + 2)).filter (fun k => ¬3 ∣ k)).card <
          (Finset.Icc (n - 3 * j) (n - 3 * j + 2)).card := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.filter_subset _ _, fun heq => ?_⟩
        have : t ∈ (Finset.Icc (n - 3 * j) (n - 3 * j + 2)).filter (fun k => ¬3 ∣ k) := by rw [heq]; exact ht1
        exact (Finset.mem_filter.mp this).2 ht2
      omega
    have hlow_le : ∏ k ∈ (Finset.Icc (n - 3 * j) (n - 3 * j + 2)).filter (fun k => ¬3 ∣ k), (1 + r ^ k) ≤ 4 := by
      calc ∏ k ∈ (Finset.Icc (n - 3 * j) (n - 3 * j + 2)).filter (fun k => ¬3 ∣ k), (1 + r ^ k)
          ≤ ∏ _k ∈ (Finset.Icc (n - 3 * j) (n - 3 * j + 2)).filter (fun k => ¬3 ∣ k), (2 : ℝ) :=
            Finset.prod_le_prod (fun _ _ => by positivity) (fun k _ => by linarith [pow_le_one₀ hr0.le hr1.le (n := k)])
        _ = (2 : ℝ) ^ ((Finset.Icc (n - 3 * j) (n - 3 * j + 2)).filter (fun k => ¬3 ∣ k)).card := by simp
        _ ≤ (2 : ℝ) ^ 2 := pow_le_pow_right₀ (by norm_num) hcard_le
        _ = 4 := by norm_num
    have htop_eq : ∏ k ∈ ({3 * j - 1, 3 * j + 1} : Finset ℕ), (1 + r ^ k) =
        (1 + r ^ (3 * j - 1)) * (1 + r ^ (3 * j + 1)) := by
      rw [Finset.prod_insert (by simp only [Finset.mem_singleton]; omega), Finset.prod_singleton]
    have hcomb : ∏ k ∈ S_j \ S_m, (1 + r ^ k) ≤ 4 * ((1 + r ^ (3 * j - 1)) * (1 + r ^ (3 * j + 1))) := by
      calc ∏ k ∈ S_j \ S_m, (1 + r ^ k)
          ≤ ∏ k ∈ ((Finset.Icc (n - 3 * j) (n - 3 * j + 2)).filter (fun k => ¬3 ∣ k)) ∪ {3 * j - 1, 3 * j + 1}, (1 + r ^ k) := hprod_sdiff
        _ ≤ (∏ k ∈ (Finset.Icc (n - 3 * j) (n - 3 * j + 2)).filter (fun k => ¬3 ∣ k), (1 + r ^ k)) *
            (∏ k ∈ ({3 * j - 1, 3 * j + 1} : Finset ℕ), (1 + r ^ k)) := hprod_union
        _ = (∏ k ∈ (Finset.Icc (n - 3 * j) (n - 3 * j + 2)).filter (fun k => ¬3 ∣ k), (1 + r ^ k)) *
            ((1 + r ^ (3 * j - 1)) * (1 + r ^ (3 * j + 1))) := by rw [htop_eq]
        _ ≤ 4 * ((1 + r ^ (3 * j - 1)) * (1 + r ^ (3 * j + 1))) := mul_le_mul_of_nonneg_right hlow_le (by positivity)
    have hfin := mul_le_mul_of_nonneg_right hcomb
      (Finset.prod_nonneg (s := S_m) (f := fun k => 1 + r ^ k) fun _ _ => by positivity)
    have hassoc : (4 * ((1 + r ^ (3 * j - 1)) * (1 + r ^ (3 * j + 1)))) * (∏ k ∈ S_m, (1 + r ^ k)) =
        4 * (1 + r ^ (3 * j - 1)) * (1 + r ^ (3 * j + 1)) * (∏ k ∈ S_m, (1 + r ^ k)) := by ring
    exact le_trans hfin hassoc.le
  have habcd := wang_abcd_sq_le (a := 3 * (M + j + 1)) (b := 3 * (M - j + 1)) (c := 6 * j + 3) (d := 6 * j)
    (by omega) (by omega) (by omega) (by omega) (by omega) hr0 hr1
  have habcd_rhs : (((3 * (M - j + 1) : ℕ) : ℝ) / (((6 * j + 3) + 6 * j - 3 * (M + j + 1) : ℕ) : ℝ)) ^ 2 =
      (((M - j + 1 : ℕ) : ℝ) / ((3 * j - M : ℕ) : ℝ)) ^ 2 := by
    have h1 : ((3 * (M - j + 1) : ℕ) : ℝ) = 3 * ((M - j + 1 : ℕ) : ℝ) := by push_cast; ring
    have h2 : (((6 * j + 3) + 6 * j - 3 * (M + j + 1) : ℕ) : ℝ) = 3 * ((3 * j - M : ℕ) : ℝ) := by
      have : (6 * j + 3) + 6 * j - 3 * (M + j + 1) = 3 * (3 * j - M) := by omega
      rw [this]; push_cast; ring
    rw [h1, h2]; congr 1; ring
  rw [habcd_rhs] at habcd
  have hpair1 := r_pow_one_add_ratio_sq_le (a := 3 * j - 1) (b := 3 * (M + j + 1)) (by omega) hr0.le hr1.le
  have hpair2 : r ^ (3 * M - 4) * ((1 + r ^ (3 * j + 1)) / (1 + r ^ (3 * (n - j)))) ^ 2 ≤ (5 / 4 : ℝ) ^ 2 := by
    set x := Real.sqrt (r ^ (3 * M - 4))
    have hx0 : 0 ≤ x := Real.sqrt_nonneg _
    have hx1 : x ≤ 1 := Real.sqrt_le_one.mpr (pow_le_one₀ hr0.le hr1.le)
    have hx_sq : x ^ 2 = r ^ (3 * M - 4) := Real.sq_sqrt (pow_nonneg hr0.le _)
    have hnum_le : r ^ (3 * j + 1) ≤ x := by
      have hsq : (r ^ (3 * j + 1)) ^ 2 ≤ x ^ 2 := by
        rw [hx_sq, ← pow_mul]; exact pow_le_pow_of_le_one hr0.le hr1.le (by omega)
      nlinarith only [hsq, hx0, pow_nonneg hr0.le (3 * j + 1)]
    have hden_ge : x ^ 6 ≤ r ^ (3 * (n - j)) := by
      have hx6 : x ^ 6 = (x ^ 2) ^ 3 := by ring
      rw [hx6, hx_sq, ← pow_mul]
      exact pow_le_pow_of_le_one hr0.le hr1.le (by omega)
    have hlin : x * (1 + r ^ (3 * j + 1)) / (1 + r ^ (3 * (n - j))) ≤ 5 / 4 := by
      rw [div_le_iff₀ (by positivity)]
      have h1 := five_one_add_pow6_ge hx0 hx1
      have h2 : x * (1 + r ^ (3 * j + 1)) ≤ x * (1 + x) := mul_le_mul_of_nonneg_left (by linarith) hx0
      linarith
    have hsq := pow_le_pow_left₀ (by positivity) hlin 2
    rw [div_pow, mul_pow, hx_sq] at hsq
    simpa [div_pow, mul_div_assoc'] using hsq
  have htot_sq : (r ^ (6 * j) *
      (((1 - r ^ (3 * (M + j + 1))) * (1 - r ^ (3 * (M - j + 1)))) /
        ((1 - r ^ (6 * j)) * (1 - r ^ (6 * j + 3)))) *
      ((1 + r ^ (3 * j - 1)) / (1 + r ^ (3 * (M + j + 1)))) *
      ((1 + r ^ (3 * j + 1)) / (1 + r ^ (3 * (n - j))))) ^ 2 ≤
      ((5 / 4 : ℝ) * (((M - j + 1 : ℕ) : ℝ) / ((3 * j - M : ℕ) : ℝ))) ^ 2 := by
    have hexp_le : (r ^ (6 * j)) ^ 2 ≤
        r ^ (((6 * j + 3) + 6 * j - 3 * (M + j + 1)) - 3 * (M - j + 1)) *
        r ^ (3 * (M + j + 1) - (3 * j - 1)) * r ^ (3 * M - 4) := by
      rw [← pow_mul, ← pow_add, ← pow_add]
      exact pow_le_pow_of_le_one hr0.le hr1.le (by omega)
    have hmul := mul_le_mul (mul_le_mul habcd hpair1 (by positivity) (by positivity))
      hpair2 (by positivity) (by positivity)
    calc (r ^ (6 * j) *
            (((1 - r ^ (3 * (M + j + 1))) * (1 - r ^ (3 * (M - j + 1)))) /
              ((1 - r ^ (6 * j)) * (1 - r ^ (6 * j + 3)))) *
            ((1 + r ^ (3 * j - 1)) / (1 + r ^ (3 * (M + j + 1)))) *
            ((1 + r ^ (3 * j + 1)) / (1 + r ^ (3 * (n - j))))) ^ 2
        = (r ^ (6 * j)) ^ 2 *
          ((((1 - r ^ (3 * (M + j + 1))) * (1 - r ^ (3 * (M - j + 1)))) /
            ((1 - r ^ (6 * j + 3)) * (1 - r ^ (6 * j)))) ^ 2 *
          ((1 + r ^ (3 * j - 1)) / (1 + r ^ (3 * (M + j + 1)))) ^ 2 *
          ((1 + r ^ (3 * j + 1)) / (1 + r ^ (3 * (n - j)))) ^ 2) := by ring
      _ ≤ (r ^ (((6 * j + 3) + 6 * j - 3 * (M + j + 1)) - 3 * (M - j + 1)) *
            r ^ (3 * (M + j + 1) - (3 * j - 1)) * r ^ (3 * M - 4)) *
          ((((1 - r ^ (3 * (M + j + 1))) * (1 - r ^ (3 * (M - j + 1)))) /
            ((1 - r ^ (6 * j + 3)) * (1 - r ^ (6 * j)))) ^ 2 *
          ((1 + r ^ (3 * j - 1)) / (1 + r ^ (3 * (M + j + 1)))) ^ 2 *
          ((1 + r ^ (3 * j + 1)) / (1 + r ^ (3 * (n - j)))) ^ 2) :=
          mul_le_mul_of_nonneg_right hexp_le (by positivity)
      _ = (r ^ (((6 * j + 3) + 6 * j - 3 * (M + j + 1)) - 3 * (M - j + 1)) *
            (((1 - r ^ (3 * (M + j + 1))) * (1 - r ^ (3 * (M - j + 1)))) /
              ((1 - r ^ (6 * j + 3)) * (1 - r ^ (6 * j)))) ^ 2) *
          (r ^ (3 * (M + j + 1) - (3 * j - 1)) * ((1 + r ^ (3 * j - 1)) / (1 + r ^ (3 * (M + j + 1)))) ^ 2) *
          (r ^ (3 * M - 4) * ((1 + r ^ (3 * j + 1)) / (1 + r ^ (3 * (n - j)))) ^ 2) := by ring
      _ ≤ (((M - j + 1 : ℕ) : ℝ) / ((3 * j - M : ℕ) : ℝ)) ^ 2 * 1 * (5 / 4 : ℝ) ^ 2 := hmul
      _ = ((5 / 4 : ℝ) * (((M - j + 1 : ℕ) : ℝ) / ((3 * j - M : ℕ) : ℝ))) ^ 2 := by ring
  have htot_le : r ^ (6 * j) *
      (((1 - r ^ (3 * (M + j + 1))) * (1 - r ^ (3 * (M - j + 1)))) /
        ((1 - r ^ (6 * j)) * (1 - r ^ (6 * j + 3)))) *
      ((1 + r ^ (3 * j - 1)) / (1 + r ^ (3 * (M + j + 1)))) *
      ((1 + r ^ (3 * j + 1)) / (1 + r ^ (3 * (n - j)))) ≤
      (5 / 4 : ℝ) * (((M - j + 1 : ℕ) : ℝ) / ((3 * j - M : ℕ) : ℝ)) := by
    have hnn_l : 0 ≤ r ^ (6 * j) *
        (((1 - r ^ (3 * (M + j + 1))) * (1 - r ^ (3 * (M - j + 1)))) /
          ((1 - r ^ (6 * j)) * (1 - r ^ (6 * j + 3)))) *
        ((1 + r ^ (3 * j - 1)) / (1 + r ^ (3 * (M + j + 1)))) *
        ((1 + r ^ (3 * j + 1)) / (1 + r ^ (3 * (n - j)))) := by
      have ha : 0 ≤ 1 - r ^ (3 * (M + j + 1)) := by linarith [pow_le_one₀ hr0.le hr1.le (n := 3 * (M + j + 1))]
      have hb : 0 ≤ 1 - r ^ (3 * (M - j + 1)) := by linarith [pow_le_one₀ hr0.le hr1.le (n := 3 * (M - j + 1))]
      have hc : 0 ≤ 1 - r ^ (6 * j) := by linarith [pow_le_one₀ hr0.le hr1.le (n := 6 * j)]
      have hd : 0 ≤ 1 - r ^ (6 * j + 3) := by linarith [pow_le_one₀ hr0.le hr1.le (n := 6 * j + 3)]
      positivity
    nlinarith only [htot_sq, hnn_l, show (0 : ℝ) ≤ (5 / 4 : ℝ) * (((M - j + 1 : ℕ) : ℝ) / ((3 * j - M : ℕ) : ℝ)) by positivity]
  have hpow : r ^ (3 * j ^ 2 + 3 * j) = r ^ (3 * (j - 1) ^ 2 + 3 * (j - 1)) * r ^ (6 * j) := by
    rw [← pow_add]; congr 1; rw [show j - 1 = m by omega, hjm]; ring
  have hA_nn : 0 ≤ r ^ (3 * j ^ 2 + 3 * j) *
      (qfac r 3 (M + j + 1) / (qfac r 3 (2 * j + 1) * qfac r 3 (M - j))) *
      (∏ k ∈ Finset.Icc (M + j + 2) (n - j - 1), (1 + r ^ (3 * k))) :=
    mul_nonneg (mul_nonneg (pow_nonneg hr0.le _)
      (div_nonneg (hqf_pos _).le (mul_nonneg (hqf_pos _).le (hqf_pos _).le)))
      (Finset.prod_nonneg fun _ _ => by positivity)
  have hstep1 := mul_le_mul_of_nonneg_left hp3_le hA_nn
  have hrew : r ^ (3 * j ^ 2 + 3 * j) *
      (qfac r 3 (M + j + 1) / (qfac r 3 (2 * j + 1) * qfac r 3 (M - j))) *
      (∏ k ∈ Finset.Icc (M + j + 2) (n - j - 1), (1 + r ^ (3 * k))) *
      (4 * (1 + r ^ (3 * j - 1)) * (1 + r ^ (3 * j + 1)) *
        ∏ k ∈ (Finset.Icc (n - 3 * (j - 1)) (3 * (j - 1) + 1)).filter (fun k => ¬3 ∣ k), (1 + r ^ k)) =
      4 * (r ^ (6 * j) *
        (((1 - r ^ (3 * (M + j + 1))) * (1 - r ^ (3 * (M - j + 1)))) /
          ((1 - r ^ (6 * j)) * (1 - r ^ (6 * j + 3)))) *
        ((1 + r ^ (3 * j - 1)) / (1 + r ^ (3 * (M + j + 1)))) *
        ((1 + r ^ (3 * j + 1)) / (1 + r ^ (3 * (n - j))))) *
      (r ^ (3 * (j - 1) ^ 2 + 3 * (j - 1)) *
        (qfac r 3 (M + j) / (qfac r 3 (2 * m + 1) * qfac r 3 (M - j + 1))) *
        (∏ k ∈ Finset.Icc (M + (j - 1) + 2) (n - (j - 1) - 1), (1 + r ^ (3 * k))) *
        ∏ k ∈ (Finset.Icc (n - 3 * (j - 1)) (3 * (j - 1) + 1)).filter (fun k => ¬3 ∣ k), (1 + r ^ k)) := by
    rw [hpow, hqf_a, hqf_b, hqf_c, hp2_m]
    have hn1 : 1 - r ^ (6 * j) ≠ 0 := by linarith [pow_lt_one₀ hr0.le hr1 (by omega : 6 * j ≠ 0)]
    have hn2 : 1 - r ^ (6 * j + 3) ≠ 0 := by linarith [pow_lt_one₀ hr0.le hr1 (by omega : 6 * j + 3 ≠ 0)]
    have hn3 : 1 - r ^ (3 * (M - j + 1)) ≠ 0 := by linarith [pow_lt_one₀ hr0.le hr1 (by omega : 3 * (M - j + 1) ≠ 0)]
    have hp1 : 1 + r ^ (3 * (M + j + 1)) ≠ 0 := by positivity
    have hp2 : 1 + r ^ (3 * (n - j)) ≠ 0 := by positivity
    have halg1 : ∀ (Q1 Q2 Q3 A1 A2 B1 B2 : ℝ),
        Q2 ≠ 0 → Q3 ≠ 0 → B1 ≠ 0 → B2 ≠ 0 → A2 ≠ 0 →
        Q1 * A1 / (Q2 * B1 * B2 * Q3) = (A1 * A2 / (B1 * B2)) * (Q1 / (Q2 * (Q3 * A2))) := by
      intro Q1 Q2 Q3 A1 A2 B1 B2 hQ2 hQ3 hB1 hB2 hA2; field_simp [hQ2, hQ3, hB1, hB2, hA2]
    have halg2 : ∀ (C1 C2 D1 D2 : ℝ), D1 ≠ 0 → D2 ≠ 0 →
        C1 * C2 = (C1 / D1) * (C2 / D2) * (D1 * D2) := by
      intro C1 C2 D1 D2 hD1 hD2; field_simp [hD1, hD2]
    rw [halg1 _ _ _ _ _ _ _ (hqf_pos (2 * m + 1)).ne' (hqf_pos (M - j)).ne' hn1 hn2 hn3,
        show (4 * (1 + r ^ (3 * j - 1)) * (1 + r ^ (3 * j + 1))) = 4 * ((1 + r ^ (3 * j - 1)) * (1 + r ^ (3 * j + 1))) by ring,
        halg2 (1 + r ^ (3 * j - 1)) (1 + r ^ (3 * j + 1)) (1 + r ^ (3 * (M + j + 1))) (1 + r ^ (3 * (n - j))) hp1 hp2]
    ring
  have hprev_nn : 0 ≤ r ^ (3 * (j - 1) ^ 2 + 3 * (j - 1)) *
      (qfac r 3 (M + j) / (qfac r 3 (2 * m + 1) * qfac r 3 (M - j + 1))) *
      (∏ k ∈ Finset.Icc (M + (j - 1) + 2) (n - (j - 1) - 1), (1 + r ^ (3 * k))) *
      ∏ k ∈ (Finset.Icc (n - 3 * (j - 1)) (3 * (j - 1) + 1)).filter (fun k => ¬3 ∣ k), (1 + r ^ k) :=
    mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hr0.le _)
      (div_nonneg (hqf_pos _).le (mul_nonneg (hqf_pos _).le (hqf_pos _).le)))
      (Finset.prod_nonneg fun _ _ => by positivity))
      (Finset.prod_nonneg fun _ _ => by positivity)
  rw [hrew] at hstep1
  have hstep2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htot_le (by norm_num : (0 : ℝ) ≤ 4)) hprev_nn
  linarith

-- Pure-integer Case 2 sum checker for `101 ≤ n ≤ 219` (scale `10^15`)
private def c2DSeqStep (u j : ℕ) : ℕ :=
  let den := 18 * j * (2 * j + 1)
  (u * (3 * j - 1) * (3 * j + 1) + den - 1) / den

private def c2DSeqNat : ℕ → ℕ
  | 0 => 10 ^ 15
  | j + 1 => c2DSeqStep (c2DSeqNat j) (j + 1)

private def c2SumGo (n M : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | rem + 1, j, u, acc =>
      if 3 * j + 1 < n then
        let den := 3 * j - M
        let u' := (u * 5 * (M - j + 1) + den - 1) / den
        c2SumGo n M rem (j + 1) u' (acc + u')
      else acc

private def c2CheckOne (n : ℕ) : Bool :=
  let M := (n - 1) / 3
  let M6 := (n - 2) / 6
  let tot := c2SumGo n M (M - M6) (M6 + 1) (c2DSeqNat M6) 0
  14 * n ^ 3 * tot ^ 2 ≤ 10 * (12 * 10 ^ 11) ^ 2

private def c2CheckRange : ℕ → ℕ → Bool
  | 0, _ => true
  | rem + 1, n => c2CheckOne n && c2CheckRange rem (n + 1)

private lemma c2CheckRange_ok : c2CheckRange 119 101 = true := by decide

private lemma c2CheckRange_mem {rem start n : ℕ} (h : c2CheckRange rem start = true)
    (h1 : start ≤ n) (h2 : n < start + rem) : c2CheckOne n = true := by
  induction rem generalizing start with
  | zero => omega
  | succ rem ih =>
    unfold c2CheckRange at h
    simp only [Bool.and_eq_true] at h
    by_cases heq : n = start
    · subst heq; exact h.1
    · exact ih h.2 (by omega) (by omega)

private lemma c2DSeqNat_sound (j : ℕ) : dSeq j ≤ (c2DSeqNat j : ℝ) / (10 ^ 15 : ℝ) := by
  induction j with
  | zero => simp [dSeq, c2DSeqNat]; norm_num
  | succ j ih =>
    unfold dSeq c2DSeqNat c2DSeqStep
    set den : ℕ := 18 * (j + 1) * (2 * (j + 1) + 1)
    have hden_pos : 0 < den := by positivity
    have hdiv : ((c2DSeqNat j * (3 * (j + 1) - 1) * (3 * (j + 1) + 1) : ℕ) : ℝ) / (den : ℝ) ≤
        (((c2DSeqNat j * (3 * (j + 1) - 1) * (3 * (j + 1) + 1) + den - 1) / den : ℕ) : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      have hnat : c2DSeqNat j * (3 * (j + 1) - 1) * (3 * (j + 1) + 1) ≤
          ((c2DSeqNat j * (3 * (j + 1) - 1) * (3 * (j + 1) + 1) + den - 1) / den) * den := by
        have hq := Nat.div_add_mod (c2DSeqNat j * (3 * (j + 1) - 1) * (3 * (j + 1) + 1) + den - 1) den
        rw [mul_comm] at hq
        have hm := Nat.mod_lt (c2DSeqNat j * (3 * (j + 1) - 1) * (3 * (j + 1) + 1) + den - 1) hden_pos
        omega
      exact_mod_cast hnat
    have hfac_nn : (0 : ℝ) ≤ (((3 * (j + 1) - 1 : ℕ) : ℝ) * ((3 * (j + 1) + 1 : ℕ) : ℝ)) /
        (18 * ((j + 1 : ℕ) : ℝ) * ((2 * (j + 1) + 1 : ℕ) : ℝ)) := by positivity
    have hden_eq : (den : ℝ) = 18 * ((j + 1 : ℕ) : ℝ) * ((2 * (j + 1) + 1 : ℕ) : ℝ) := by
      dsimp only [den]; push_cast; ring
    calc (((3 * (j + 1) - 1 : ℕ) : ℝ) * ((3 * (j + 1) + 1 : ℕ) : ℝ)) /
            (18 * ((j + 1 : ℕ) : ℝ) * ((2 * (j + 1) + 1 : ℕ) : ℝ)) * dSeq j
        ≤ (((3 * (j + 1) - 1 : ℕ) : ℝ) * ((3 * (j + 1) + 1 : ℕ) : ℝ)) /
            (18 * ((j + 1 : ℕ) : ℝ) * ((2 * (j + 1) + 1 : ℕ) : ℝ)) * ((c2DSeqNat j : ℝ) / (10 ^ 15 : ℝ)) :=
          mul_le_mul_of_nonneg_left ih hfac_nn
      _ = (((c2DSeqNat j * (3 * (j + 1) - 1) * (3 * (j + 1) + 1) : ℕ) : ℝ) / (den : ℝ)) / (10 ^ 15 : ℝ) := by
          rw [hden_eq]; push_cast; ring
      _ ≤ _ := div_le_div_of_nonneg_right hdiv (by positivity)

private lemma c2SumGo_sound {n : ℕ} {r : ℝ} (hn : 101 ≤ n) (hr0 : 0 < r) (hr1 : r < 1)
    (rem j u acc : ℕ) (hj_lo : (n - 2) / 6 + 1 ≤ j)
    (hu : tD2 n (j - 1) r ≤ (u : ℝ) / (10 ^ 15 : ℝ) * P0r n r) :
    ((acc : ℝ) / (10 ^ 15 : ℝ) * P0r n r) +
      (∑ k ∈ Finset.Icc j (j + rem - 1), if 3 * k + 1 < n then tD2 n k r else 0) ≤
      ((c2SumGo n ((n - 1) / 3) rem j u acc : ℝ) / (10 ^ 15 : ℝ)) * P0r n r := by
  have hP0_nn : 0 ≤ P0r n r := by
    unfold P0r; exact Finset.prod_nonneg fun _ _ => by positivity
  induction rem generalizing j u acc with
  | zero =>
    have hI : Finset.Icc j (j + 0 - 1) = ∅ := by ext k; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    rw [hI]; simp only [c2SumGo, Finset.sum_empty, add_zero]; exact le_refl _
  | succ rem ih =>
    unfold c2SumGo
    set M := (n - 1) / 3
    by_cases hlt : 3 * j + 1 < n
    · rw [if_pos hlt]
      set den : ℕ := 3 * j - M
      have hden_pos : 0 < den := by omega
      set u' : ℕ := (u * 5 * (M - j + 1) + den - 1) / den
      have hst := tD2_step_le hn hj_lo hlt hr0 hr1
      have hdiv : ((u * 5 * (M - j + 1) : ℕ) : ℝ) / (den : ℝ) ≤ (u' : ℝ) := by
        rw [div_le_iff₀ (by positivity)]
        have hnat : u * 5 * (M - j + 1) ≤ u' * den := by
          have hq := Nat.div_add_mod (u * 5 * (M - j + 1) + den - 1) den
          rw [mul_comm] at hq
          have hm := Nat.mod_lt (u * 5 * (M - j + 1) + den - 1) hden_pos
          dsimp only [u']; omega
        exact_mod_cast hnat
      have hu' : tD2 n j r ≤ (u' : ℝ) / (10 ^ 15 : ℝ) * P0r n r := by
        have hfac_nn : (0 : ℝ) ≤ 5 * (((M - j + 1 : ℕ) : ℝ) / ((3 * j - M : ℕ) : ℝ)) := by positivity
        calc tD2 n j r
            ≤ 5 * (((M - j + 1 : ℕ) : ℝ) / ((3 * j - M : ℕ) : ℝ)) * tD2 n (j - 1) r := hst
          _ ≤ 5 * (((M - j + 1 : ℕ) : ℝ) / ((3 * j - M : ℕ) : ℝ)) *
                ((u : ℝ) / (10 ^ 15 : ℝ) * P0r n r) :=
              mul_le_mul_of_nonneg_left hu hfac_nn
          _ = (((u * 5 * (M - j + 1) : ℕ) : ℝ) / (den : ℝ)) / (10 ^ 15 : ℝ) * P0r n r := by
              dsimp only [den]; push_cast; ring
          _ ≤ (u' : ℝ) / (10 ^ 15 : ℝ) * P0r n r :=
              mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hdiv (by positivity)) hP0_nn
      have hsplit : Finset.Icc j (j + (rem + 1) - 1) = insert j (Finset.Icc (j + 1) (j + 1 + rem - 1)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), if_pos hlt]
      have hih := ih (j + 1) u' (acc + u') (by omega) (by simpa using hu')
      have hacc : (((acc + u' : ℕ) : ℝ) / (10 ^ 15 : ℝ)) * P0r n r =
          (acc : ℝ) / (10 ^ 15 : ℝ) * P0r n r +
            (u' : ℝ) / (10 ^ 15 : ℝ) * P0r n r := by push_cast; ring
      linarith
    · rw [if_neg hlt]
      have hzero : ∑ k ∈ Finset.Icc j (j + (rem + 1) - 1), (if 3 * k + 1 < n then tD2 n k r else 0) = 0 := by
        apply Finset.sum_eq_zero; intro k hk
        simp only [Finset.mem_Icc] at hk
        rw [if_neg (by omega)]
      rw [hzero, add_zero]

private lemma tildeD_case2_sum_le {n : ℕ} {r : ℝ} (hn : 101 ≤ n) (hr0 : 0 < r) (hr1 : r < 1) :
    Real.sqrt (2 * Real.pi * gSaddle n r) *
      (∑ j ∈ Finset.Icc ((n - 2) / 6 + 1) ((n - 1) / 3), if 3 * j + 1 < n then tD2 n j r else 0) ≤
      (12 / 10000 : ℝ) * P0r n r := by
  set M := (n - 1) / 3
  set M6 := (n - 2) / 6
  have hP0_nn : 0 ≤ P0r n r := by
    unfold P0r; exact Finset.prod_nonneg fun _ _ => by positivity
  have hg_ub : 2 * Real.pi * gSaddle n r ≤ (14 / 10 : ℝ) * (n : ℝ) ^ 3 := by
    have hg := gSaddle_le_n3 (n := n) hr0.le
    have hpi := Real.pi_lt_d4
    have h1 : 2 * Real.pi * gSaddle n r ≤ 2 * Real.pi * ((2 / 9 : ℝ) * (n : ℝ) ^ 3) :=
      mul_le_mul_of_nonneg_left hg (by positivity)
    have h2 : 2 * Real.pi * (2 / 9 : ℝ) ≤ 14 / 10 := by linarith
    have hn3_nn : (0 : ℝ) ≤ (n : ℝ) ^ 3 := pow_nonneg (Nat.cast_nonneg n) 3
    nlinarith only [h1, h2, hn3_nn]

  have hM6_le : tD2 n M6 r ≤ dSeq M6 * P0r n r :=
    le_trans (tD2_M6_le_tildeD (by omega) hr0 hr1) (tildeD_case1_le (by omega) (by omega) hr0 hr1)
  by_cases hn_small : n ≤ 219
  · have hchk : c2CheckOne n = true := c2CheckRange_mem c2CheckRange_ok hn (by omega)
    unfold c2CheckOne at hchk
    simp only [decide_eq_true_eq] at hchk
    set tot := c2SumGo n M (M - M6) (M6 + 1) (c2DSeqNat M6) 0
    have hbase : tD2 n M6 r ≤ (c2DSeqNat M6 : ℝ) / (10 ^ 15 : ℝ) * P0r n r :=
      le_trans hM6_le (mul_le_mul_of_nonneg_right (c2DSeqNat_sound M6) hP0_nn)
    have hgo := c2SumGo_sound hn hr0 hr1 (M - M6) (M6 + 1) (c2DSeqNat M6) 0 (le_refl _) (by simpa using hbase)
    rw [show M6 + 1 + (M - M6) - 1 = M by omega, Nat.cast_zero, zero_div, zero_mul, zero_add] at hgo
    have htot_sq : (14 / 10 : ℝ) * (n : ℝ) ^ 3 * ((tot : ℝ) / (10 ^ 15 : ℝ)) ^ 2 ≤ (12 / 10000 : ℝ) ^ 2 := by
      have hchk_r : (14 : ℝ) * (n : ℝ) ^ 3 * (tot : ℝ) ^ 2 ≤ 10 * (12 * (10 : ℝ) ^ 11) ^ 2 := by
        exact_mod_cast hchk
      rw [div_pow]; rw [show (14 / 10 : ℝ) * (n : ℝ) ^ 3 * ((tot : ℝ) ^ 2 / ((10 : ℝ) ^ 15) ^ 2) =
          ((14 : ℝ) * (n : ℝ) ^ 3 * (tot : ℝ) ^ 2) / (10 * ((10 : ℝ) ^ 15) ^ 2) by ring]
      rw [div_le_iff₀ (by positivity)]
      have hnum : 10 * (12 * (10 : ℝ) ^ 11) ^ 2 = (12 / 10000 : ℝ) ^ 2 * (10 * ((10 : ℝ) ^ 15) ^ 2) := by norm_num
      linarith
    have hsq_le : Real.sqrt (2 * Real.pi * gSaddle n r) * ((tot : ℝ) / (10 ^ 15 : ℝ)) ≤ 12 / 10000 := by
      have h1 : (Real.sqrt (2 * Real.pi * gSaddle n r) * ((tot : ℝ) / (10 ^ 15 : ℝ))) ^ 2 ≤ (12 / 10000 : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by
          have : 0 ≤ gSaddle n r := by
            unfold gSaddle; exact Finset.sum_nonneg fun _ _ => by unfold wFn; positivity
          positivity)]
        exact le_trans (mul_le_mul_of_nonneg_right hg_ub (sq_nonneg _)) htot_sq
      have hnn := mul_nonneg (Real.sqrt_nonneg (2 * Real.pi * gSaddle n r)) (by positivity : (0 : ℝ) ≤ (tot : ℝ) / (10 ^ 15 : ℝ))
      nlinarith only [h1, hnn]
    calc Real.sqrt (2 * Real.pi * gSaddle n r) *
            (∑ j ∈ Finset.Icc (M6 + 1) M, if 3 * j + 1 < n then tD2 n j r else 0)
        ≤ Real.sqrt (2 * Real.pi * gSaddle n r) * (((tot : ℝ) / (10 ^ 15 : ℝ)) * P0r n r) :=
          mul_le_mul_of_nonneg_left hgo (Real.sqrt_nonneg _)
      _ = (Real.sqrt (2 * Real.pi * gSaddle n r) * ((tot : ℝ) / (10 ^ 15 : ℝ))) * P0r n r := by ring
      _ ≤ (12 / 10000 : ℝ) * P0r n r := mul_le_mul_of_nonneg_right hsq_le hP0_nn
  · push Not at hn_small
    set kcut : ℕ := (6 * M + 4) / 8
    have hstep_bnd : ∀ j : ℕ, M6 + 1 ≤ j → 3 * j + 1 < n →
        tD2 n j r ≤ (if j = M6 + 1 then (6 : ℝ) else if j ≤ kcut then 5 else 1) * tD2 n (j - 1) r := by
      intro j hj1 hj2
      have hst := tD2_step_le hn hj1 hj2 hr0 hr1
      have hnn_prev : 0 ≤ tD2 n (j - 1) r := by
        unfold tD2
        have hqf_pos : ∀ m : ℕ, 0 < qfac r 3 m := fun m =>
          Finset.prod_pos fun i _ => by linarith [pow_lt_one₀ hr0.le hr1 (by omega : 3 * (i + 1) ≠ 0)]
        exact mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hr0.le _)
          (div_nonneg (hqf_pos _).le (mul_nonneg (hqf_pos _).le (hqf_pos _).le)))
          (Finset.prod_nonneg fun _ _ => by positivity)) (Finset.prod_nonneg fun _ _ => by positivity)
      refine le_trans hst (mul_le_mul_of_nonneg_right ?_ hnn_prev)
      have hden_pos : (0 : ℝ) < ((3 * j - M : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 3 * j - M)
      split_ifs with heq hle_c
      · rw [mul_div_assoc', div_le_iff₀ hden_pos]
        have : 5 * (M - j + 1) ≤ 6 * (3 * j - M) := by omega
        exact_mod_cast this
      · rw [mul_div_assoc', div_le_iff₀ hden_pos]
        have : 5 * (M - j + 1) ≤ 5 * (3 * j - M) := by omega
        exact_mod_cast this
      · rw [mul_div_assoc', div_le_iff₀ hden_pos]
        have : 5 * (M - j + 1) ≤ 1 * (3 * j - M) := by omega
        exact_mod_cast this
    have hterm_le : ∀ j : ℕ, M6 + 1 ≤ j → 3 * j + 1 < n →
        tD2 n j r ≤ 6 * (5 : ℝ) ^ (M6 / 2 + 1) * tD2 n M6 r := by
      have hind : ∀ t : ℕ, 3 * (M6 + t) + 1 < n →
          tD2 n (M6 + t) r ≤
            (if t = 0 then (1 : ℝ) else 6 * (5 : ℝ) ^ (min (M6 + t) kcut - (M6 + 1))) * tD2 n M6 r := by
        intro t
        induction t with
        | zero => intro _; simp
        | succ t ih =>
          intro hlt
          have hst := hstep_bnd (M6 + t + 1) (by omega) hlt
          simp only [Nat.add_sub_cancel] at hst
          have hih := ih (by omega)
          have hD2_nn : 0 ≤ tD2 n M6 r := tD2_nonneg hr0 hr1
          by_cases ht0 : t = 0
          · subst ht0
            simp only [add_zero, ↓reduceIte, Nat.add_eq_left, one_ne_zero, min_eq_left (by omega : M6 + 1 ≤ kcut),
              Nat.sub_self, pow_zero, mul_one] at hst ⊢
            exact hst
          · rw [if_neg (by omega : M6 + t + 1 ≠ M6 + 1)] at hst
            rw [if_neg ht0] at hih
            rw [if_neg (by omega : t + 1 ≠ 0)]
            by_cases hc : M6 + t + 1 ≤ kcut
            · rw [if_pos hc] at hst
              have hexp : min (M6 + (t + 1)) kcut - (M6 + 1) = (min (M6 + t) kcut - (M6 + 1)) + 1 := by omega
              rw [hexp, pow_succ']
              calc tD2 n (M6 + t + 1) r ≤ 5 * tD2 n (M6 + t) r := hst
                _ ≤ 5 * (6 * (5 : ℝ) ^ (min (M6 + t) kcut - (M6 + 1)) * tD2 n M6 r) :=
                    mul_le_mul_of_nonneg_left hih (by norm_num)
                _ = 6 * (5 * (5 : ℝ) ^ (min (M6 + t) kcut - (M6 + 1))) * tD2 n M6 r := by ring
            · rw [if_neg hc, one_mul] at hst
              have hexp : min (M6 + (t + 1)) kcut - (M6 + 1) = min (M6 + t) kcut - (M6 + 1) := by omega
              rw [hexp]; exact le_trans hst hih
      intro j hj1 hj2
      have h1 := hind (j - M6) (by omega)
      rw [show M6 + (j - M6) = j by omega, if_neg (by omega : j - M6 ≠ 0)] at h1
      have hexp : min j kcut - (M6 + 1) ≤ M6 / 2 + 1 := by omega
      have hpow : (5 : ℝ) ^ (min j kcut - (M6 + 1)) ≤ (5 : ℝ) ^ (M6 / 2 + 1) :=
        pow_le_pow_right₀ (by norm_num) hexp
      have hD2_nn : 0 ≤ tD2 n M6 r := tD2_nonneg hr0 hr1
      exact le_trans h1 (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by norm_num)) hD2_nn)
    set k : ℕ := M6 / 2
    have hk18 : 18 ≤ k := by omega
    have hsum_le : (∑ j ∈ Finset.Icc (M6 + 1) M, if 3 * j + 1 < n then tD2 n j r else 0) ≤
        ((2 * k + 3 : ℕ) : ℝ) * (30 * ((5 / 16 : ℝ) ^ k) * (4 : ℝ) ^ 16 * (42 / 10 ^ 12 : ℝ)) *
          P0r n r := by
      have hdM6 : dSeq M6 ≤ (42 / 10 ^ 12 : ℝ) * (4 : ℝ) ^ 16 * (1 / 16 : ℝ) ^ k := by
        have h1 := dSeq_le_quarter_pow (show 16 ≤ M6 by omega)
        have h2 := dSeq_bounds.2.2.2.2.2.2.1
        have h3 : (1 / 4 : ℝ) ^ (M6 - 16) = (4 : ℝ) ^ 16 * (1 / 4 : ℝ) ^ M6 := by
          have hpow16 : (4 : ℝ) ^ 16 * (1 / 4 : ℝ) ^ 16 = 1 := by rw [← mul_pow]; norm_num
          calc (1 / 4 : ℝ) ^ (M6 - 16) = ((4 : ℝ) ^ 16 * (1 / 4 : ℝ) ^ 16) * (1 / 4 : ℝ) ^ (M6 - 16) := by rw [hpow16, one_mul]
            _ = (4 : ℝ) ^ 16 * (1 / 4 : ℝ) ^ (16 + (M6 - 16)) := by rw [pow_add]; ring
            _ = (4 : ℝ) ^ 16 * (1 / 4 : ℝ) ^ M6 := by rw [show 16 + (M6 - 16) = M6 by omega]
        have h4 : (1 / 4 : ℝ) ^ M6 ≤ (1 / 16 : ℝ) ^ k := by
          have : (1 / 16 : ℝ) ^ k = (1 / 4 : ℝ) ^ (2 * k) := by rw [pow_mul]; norm_num
          rw [this]; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        have h5 : dSeq M6 ≤ (42 / 10 ^ 12 : ℝ) * ((4 : ℝ) ^ 16 * (1 / 16 : ℝ) ^ k) := by
          calc dSeq M6 ≤ dSeq 16 * (1 / 4 : ℝ) ^ (M6 - 16) := h1
            _ ≤ (42 / 10 ^ 12 : ℝ) * ((4 : ℝ) ^ 16 * (1 / 4 : ℝ) ^ M6) := by
                rw [← h3]; exact mul_le_mul_of_nonneg_right h2 (by positivity)
            _ ≤ (42 / 10 ^ 12 : ℝ) * ((4 : ℝ) ^ 16 * (1 / 16 : ℝ) ^ k) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 (by positivity)) (by positivity)
        linarith
      have hterm_each : ∀ j ∈ Finset.Icc (M6 + 1) M,
          (if 3 * j + 1 < n then tD2 n j r else 0) ≤
            30 * ((5 / 16 : ℝ) ^ k) * (4 : ℝ) ^ 16 * (42 / 10 ^ 12 : ℝ) * P0r n r := by
        intro j hj; simp only [Finset.mem_Icc] at hj
        split_ifs with hlt
        · have h1 := hterm_le j hj.1 hlt
          have h2 : 6 * (5 : ℝ) ^ (k + 1) * (dSeq M6 * P0r n r) ≤
              30 * ((5 / 16 : ℝ) ^ k) * (4 : ℝ) ^ 16 * (42 / 10 ^ 12 : ℝ) * P0r n r := by
            have hpow5 : 6 * (5 : ℝ) ^ (k + 1) = 30 * (5 : ℝ) ^ k := by rw [pow_succ]; ring
            have h516 : (5 : ℝ) ^ k * (1 / 16 : ℝ) ^ k = (5 / 16 : ℝ) ^ k := by rw [← mul_pow]; norm_num
            have hm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdM6 hP0_nn) (by positivity : (0 : ℝ) ≤ 30 * (5 : ℝ) ^ k)
            rw [hpow5]
            calc 30 * (5 : ℝ) ^ k * (dSeq M6 * P0r n r)
                ≤ 30 * (5 : ℝ) ^ k * ((42 / 10 ^ 12 : ℝ) * (4 : ℝ) ^ 16 * (1 / 16 : ℝ) ^ k * P0r n r) := hm
              _ = 30 * ((5 : ℝ) ^ k * (1 / 16 : ℝ) ^ k) * (4 : ℝ) ^ 16 * (42 / 10 ^ 12 : ℝ) * P0r n r := by ring
              _ = 30 * ((5 / 16 : ℝ) ^ k) * (4 : ℝ) ^ 16 * (42 / 10 ^ 12 : ℝ) * P0r n r := by rw [h516]
          exact le_trans h1 (le_trans (mul_le_mul_of_nonneg_left hM6_le (by positivity)) h2)
        · exact mul_nonneg (by positivity) hP0_nn
      calc (∑ j ∈ Finset.Icc (M6 + 1) M, if 3 * j + 1 < n then tD2 n j r else 0)
          ≤ ∑ _j ∈ Finset.Icc (M6 + 1) M,
              (30 * ((5 / 16 : ℝ) ^ k) * (4 : ℝ) ^ 16 * (42 / 10 ^ 12 : ℝ) * P0r n r) :=
            Finset.sum_le_sum hterm_each
        _ = ((Finset.Icc (M6 + 1) M).card : ℝ) *
              (30 * ((5 / 16 : ℝ) ^ k) * (4 : ℝ) ^ 16 * (42 / 10 ^ 12 : ℝ) * P0r n r) := by simp
        _ ≤ ((2 * k + 3 : ℕ) : ℝ) *
              (30 * ((5 / 16 : ℝ) ^ k) * (4 : ℝ) ^ 16 * (42 / 10 ^ 12 : ℝ) * P0r n r) := by
            apply mul_le_mul_of_nonneg_right _ (mul_nonneg (by positivity) hP0_nn)
            have hcard : (Finset.Icc (M6 + 1) M).card ≤ 2 * k + 3 := by simp only [Nat.card_Icc]; omega
            exact_mod_cast hcard
        _ = _ := by ring
    have hmono_k : ((12 * k + 13 : ℕ) : ℝ) ^ 2 * ((2 * k + 3 : ℕ) : ℝ) * (5 / 16 : ℝ) ^ k ≤
        (229 : ℝ) ^ 2 * 39 * (5 / 16 : ℝ) ^ 18 := by
      suffices hgen : ∀ t : ℕ, 18 ≤ t → ((12 * t + 13 : ℕ) : ℝ) ^ 2 * ((2 * t + 3 : ℕ) : ℝ) * (5 / 16 : ℝ) ^ t ≤
          (229 : ℝ) ^ 2 * 39 * (5 / 16 : ℝ) ^ 18 from hgen k hk18
      intro t_in ht_in
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ht_in
      clear ht_in
      induction m with
      | zero => norm_num
      | succ m ih =>
        set t := 18 + m
        have ht : 18 ≤ t := by omega
        have hstep : ((12 * (t + 1) + 13 : ℕ) : ℝ) ^ 2 * ((2 * (t + 1) + 3 : ℕ) : ℝ) * (5 / 16 : ℝ) ^ (t + 1) ≤
            ((12 * t + 13 : ℕ) : ℝ) ^ 2 * ((2 * t + 3 : ℕ) : ℝ) * (5 / 16 : ℝ) ^ t := by
          rw [pow_succ]
          have h1 : ((12 * (t + 1) + 13 : ℕ) : ℝ) ≤ (241 / 229 : ℝ) * ((12 * t + 13 : ℕ) : ℝ) := by
            have ht_r : (18 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
            push_cast; linarith
          have h2 : ((2 * (t + 1) + 3 : ℕ) : ℝ) ≤ (41 / 39 : ℝ) * ((2 * t + 3 : ℕ) : ℝ) := by
            have ht_r : (18 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
            push_cast; linarith
          have h1sq := pow_le_pow_left₀ (by positivity) h1 2
          have hmul := mul_le_mul h1sq h2 (by positivity) (by positivity)
          have hnum : (241 / 229 : ℝ) ^ 2 * (41 / 39 : ℝ) * (5 / 16 : ℝ) ≤ 1 := by norm_num
          have hnn : 0 ≤ ((12 * t + 13 : ℕ) : ℝ) ^ 2 * ((2 * t + 3 : ℕ) : ℝ) * (5 / 16 : ℝ) ^ t := by positivity
          calc ((12 * (t + 1) + 13 : ℕ) : ℝ) ^ 2 * ((2 * (t + 1) + 3 : ℕ) : ℝ) * ((5 / 16 : ℝ) ^ t * (5 / 16 : ℝ))
              ≤ (((241 / 229 : ℝ) * ((12 * t + 13 : ℕ) : ℝ)) ^ 2 *
                  ((41 / 39 : ℝ) * ((2 * t + 3 : ℕ) : ℝ))) * ((5 / 16 : ℝ) ^ t * (5 / 16 : ℝ)) :=
                mul_le_mul_of_nonneg_right hmul (by positivity)
            _ = ((241 / 229 : ℝ) ^ 2 * (41 / 39 : ℝ) * (5 / 16 : ℝ)) *
                (((12 * t + 13 : ℕ) : ℝ) ^ 2 * ((2 * t + 3 : ℕ) : ℝ) * (5 / 16 : ℝ) ^ t) := by ring
            _ ≤ 1 * (((12 * t + 13 : ℕ) : ℝ) ^ 2 * ((2 * t + 3 : ℕ) : ℝ) * (5 / 16 : ℝ) ^ t) :=
                mul_le_mul_of_nonneg_right hnum hnn
            _ = _ := one_mul _
        rw [show 18 + (m + 1) = t + 1 by dsimp only [t]; omega]
        exact le_trans hstep ih
    have hsqg_ub : Real.sqrt (2 * Real.pi * gSaddle n r) ≤ (12 / 140 : ℝ) * ((12 * k + 13 : ℕ) : ℝ) ^ 2 := by
      have hn_le : (n : ℝ) ≤ ((12 * k + 13 : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ 12 * k + 13)
      have hn_ge : (220 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 220 ≤ n)
      have hsq : 2 * Real.pi * gSaddle n r ≤ ((12 / 140 : ℝ) * ((12 * k + 13 : ℕ) : ℝ) ^ 2) ^ 2 := by
        have h1 : (14 / 10 : ℝ) * (n : ℝ) ^ 3 ≤ ((12 / 140 : ℝ) * (n : ℝ) ^ 2) ^ 2 := by
          have h1a : (14 / 10 : ℝ) ≤ (12 / 140 : ℝ) ^ 2 * (n : ℝ) := by linarith only [hn_ge]
          have hn3_nn : (0 : ℝ) ≤ (n : ℝ) ^ 3 := pow_nonneg (Nat.cast_nonneg n) 3
          nlinarith only [h1a, hn3_nn]
        have h2 : ((12 / 140 : ℝ) * (n : ℝ) ^ 2) ^ 2 ≤ ((12 / 140 : ℝ) * ((12 * k + 13 : ℕ) : ℝ) ^ 2) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg n) hn_le 2) (by norm_num)) 2
        linarith
      exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
    have hnum_final : (12 / 140 : ℝ) * ((229 : ℝ) ^ 2 * 39 * (5 / 16 : ℝ) ^ 18) *
        (30 * (4 : ℝ) ^ 16 * (42 / 10 ^ 12 : ℝ)) ≤ 12 / 10000 := by norm_num
    calc Real.sqrt (2 * Real.pi * gSaddle n r) *
            (∑ j ∈ Finset.Icc (M6 + 1) M, if 3 * j + 1 < n then tD2 n j r else 0)
        ≤ ((12 / 140 : ℝ) * ((12 * k + 13 : ℕ) : ℝ) ^ 2) *
            (((2 * k + 3 : ℕ) : ℝ) * (30 * ((5 / 16 : ℝ) ^ k) * (4 : ℝ) ^ 16 * (42 / 10 ^ 12 : ℝ)) *
              P0r n r) :=
          mul_le_mul hsqg_ub hsum_le (Finset.sum_nonneg fun j _ => by
            split_ifs
            · exact tD2_nonneg hr0 hr1
            · rfl) (by positivity)
      _ = ((12 / 140 : ℝ) * (((12 * k + 13 : ℕ) : ℝ) ^ 2 * ((2 * k + 3 : ℕ) : ℝ) * (5 / 16 : ℝ) ^ k) *
            (30 * (4 : ℝ) ^ 16 * (42 / 10 ^ 12 : ℝ))) * P0r n r := by ring
      _ ≤ ((12 / 140 : ℝ) * ((229 : ℝ) ^ 2 * 39 * (5 / 16 : ℝ) ^ 18) *
            (30 * (4 : ℝ) ^ 16 * (42 / 10 ^ 12 : ℝ))) * P0r n r := by
          apply mul_le_mul_of_nonneg_right _ hP0_nn
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_left hmono_k (by norm_num)
      _ ≤ (12 / 10000 : ℝ) * P0r n r := mul_le_mul_of_nonneg_right hnum_final hP0_nn

private lemma case1_D_sum_le {n : ℕ} {r : ℝ} (hn1 : 101 ≤ n) (hn2 : n ≤ 7000)
    (hr0 : (95183 / 100000 : ℝ) ≤ r) (hr1 : r < 1) :
    let J0 := J0OfL (LSaddle n r)
    Real.sqrt (2 * Real.pi * gSaddle n r) *
      (∑ j ∈ Finset.Icc (J0 + 1) ((n - 2) / 6), tD1 n j r) ≤
      (113 / 10000 : ℝ) * P0r n r := by
  intro J0
  have hrpos : 0 < r := by linarith
  have hP0_nn : 0 ≤ P0r n r := by
    unfold P0r; exact Finset.prod_nonneg fun _ _ => by positivity
  have hsum_d : ∑ j ∈ Finset.Icc (J0 + 1) ((n - 2) / 6), tD1 n j r ≤
      (4 / 3 : ℝ) * dSeq (J0 + 1) * P0r n r := by
    calc ∑ j ∈ Finset.Icc (J0 + 1) ((n - 2) / 6), tD1 n j r
        ≤ ∑ j ∈ Finset.Icc (J0 + 1) ((n - 2) / 6),
            dSeq (J0 + 1) * (1 / 4 : ℝ) ^ (j - (J0 + 1)) * P0r n r := by
          apply Finset.sum_le_sum; intro j hj; simp only [Finset.mem_Icc] at hj
          exact le_trans (tildeD_case1_le (by omega) (by omega) hrpos hr1)
            (mul_le_mul_of_nonneg_right (dSeq_le_quarter_pow hj.1) hP0_nn)
      _ = (∑ j ∈ Finset.Icc (J0 + 1) ((n - 2) / 6), (1 / 4 : ℝ) ^ (j - (J0 + 1))) *
            (dSeq (J0 + 1) * P0r n r) := by
          rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro _ _; ring
      _ ≤ (4 / 3 : ℝ) * (dSeq (J0 + 1) * P0r n r) := by
          apply mul_le_mul_of_nonneg_right _ (mul_nonneg (dSeq_nonneg _) hP0_nn)
          by_cases hemp : (n - 2) / 6 < J0 + 1
          · have hI : Finset.Icc (J0 + 1) ((n - 2) / 6) = ∅ := by ext k; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
            rw [hI, Finset.sum_empty]; norm_num
          · have hbij : ∑ j ∈ Finset.Icc (J0 + 1) ((n - 2) / 6), (1 / 4 : ℝ) ^ (j - (J0 + 1)) =
                ∑ i ∈ Finset.range ((n - 2) / 6 - J0), (1 / 4 : ℝ) ^ i := by
              apply Finset.sum_bij (fun j _ => j - (J0 + 1))
              · intro j hj; simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢; omega
              · intro a ha b hb h; simp only [Finset.mem_Icc] at ha hb; omega
              · intro i hi; simp only [Finset.mem_range] at hi
                exact ⟨i + (J0 + 1), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
              · intro _ _; rfl
            rw [hbij]
            have hg := geom_sum_tail_le (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1) ((n - 2) / 6 - J0)
            norm_num at hg; exact hg
      _ = (4 / 3 : ℝ) * dSeq (J0 + 1) * P0r n r := by ring
  have hgL := gSaddle_le_L3 (n := n) hrpos.le hr1
  have hgn := gSaddle_le_n3 (n := n) hrpos.le
  have hL_nn : 0 ≤ LSaddle n r := by linarith [LSaddle_ge_of_r_ge hn1 hr0 hr1]
  have hpi := Real.pi_lt_d4
  have hdb := dSeq_bounds
  have hband : Real.sqrt (2 * Real.pi * gSaddle n r) * ((4 / 3 : ℝ) * dSeq (J0 + 1)) ≤ 113 / 10000 := by
    dsimp only [J0]; unfold J0OfL
    by_cases h1 : LSaddle n r ≤ 26
    · rw [if_pos h1]
      have hsq : Real.sqrt (2 * Real.pi * gSaddle n r) ≤ 516 := by
        refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
        have hL3 : (LSaddle n r) ^ 3 ≤ 26 ^ 3 := pow_le_pow_left₀ hL_nn h1 3
        have hg1 : gSaddle n r ≤ (12 / 5 : ℝ) * 26 ^ 3 := by linarith
        nlinarith only [Real.pi_pos, hpi, hg1]
      have hd := hdb.1
      have hmul := mul_le_mul hsq (mul_le_mul_of_nonneg_left hd (by norm_num : (0 : ℝ) ≤ 4 / 3))
        (mul_nonneg (by norm_num) (dSeq_nonneg _)) (by norm_num)
      linarith
    · rw [if_neg h1]
      by_cases h2 : LSaddle n r ≤ 54
      · rw [if_pos h2]
        have hsq : Real.sqrt (2 * Real.pi * gSaddle n r) ≤ 1542 := by
          refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
          have hL3 : (LSaddle n r) ^ 3 ≤ 54 ^ 3 := pow_le_pow_left₀ hL_nn h2 3
          have hg1 : gSaddle n r ≤ (12 / 5 : ℝ) * 54 ^ 3 := by linarith
          nlinarith only [Real.pi_pos, hpi, hg1]
        have hd := hdb.2.1
        have hmul := mul_le_mul hsq (mul_le_mul_of_nonneg_left hd (by norm_num : (0 : ℝ) ≤ 4 / 3))
          (mul_nonneg (by norm_num) (dSeq_nonneg _)) (by norm_num)
        linarith
      · rw [if_neg h2]
        by_cases h3 : LSaddle n r ≤ 120
        · rw [if_pos h3]
          have hsq : Real.sqrt (2 * Real.pi * gSaddle n r) ≤ 5106 := by
            refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
            have hL3 : (LSaddle n r) ^ 3 ≤ 120 ^ 3 := pow_le_pow_left₀ hL_nn h3 3
            have hg1 : gSaddle n r ≤ (12 / 5 : ℝ) * 120 ^ 3 := by linarith
            nlinarith only [Real.pi_pos, hpi, hg1]
          have hd := hdb.2.2.1
          have hmul := mul_le_mul hsq (mul_le_mul_of_nonneg_left hd (by norm_num : (0 : ℝ) ≤ 4 / 3))
            (mul_nonneg (by norm_num) (dSeq_nonneg _)) (by norm_num)
          linarith
        · rw [if_neg h3]
          by_cases h4 : LSaddle n r ≤ 400
          · rw [if_pos h4]
            have hsq : Real.sqrt (2 * Real.pi * gSaddle n r) ≤ 31070 := by
              refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
              have hL3 : (LSaddle n r) ^ 3 ≤ 400 ^ 3 := pow_le_pow_left₀ hL_nn h4 3
              have hg1 : gSaddle n r ≤ (12 / 5 : ℝ) * 400 ^ 3 := by linarith
              nlinarith only [Real.pi_pos, hpi, hg1]
            have hd := hdb.2.2.2.1
            have hmul := mul_le_mul hsq (mul_le_mul_of_nonneg_left hd (by norm_num : (0 : ℝ) ≤ 4 / 3))
              (mul_nonneg (by norm_num) (dSeq_nonneg _)) (by norm_num)
            linarith
          · rw [if_neg h4]
            by_cases h5 : LSaddle n r ≤ 1500
            · rw [if_pos h5]
              have hsq : Real.sqrt (2 * Real.pi * gSaddle n r) ≤ 225600 := by
                refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
                have hL3 : (LSaddle n r) ^ 3 ≤ 1500 ^ 3 := pow_le_pow_left₀ hL_nn h5 3
                have hg1 : gSaddle n r ≤ (12 / 5 : ℝ) * 1500 ^ 3 := by linarith
                nlinarith only [Real.pi_pos, hpi, hg1]
              have hd := hdb.2.2.2.2.1
              have hmul := mul_le_mul hsq (mul_le_mul_of_nonneg_left hd (by norm_num : (0 : ℝ) ≤ 4 / 3))
                (mul_nonneg (by norm_num) (dSeq_nonneg _)) (by norm_num)
              linarith
            · rw [if_neg h5]
              have hsq : Real.sqrt (2 * Real.pi * gSaddle n r) ≤ 692100 := by
                refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
                have hn_r : (n : ℝ) ≤ 7000 := by exact_mod_cast hn2
                have hn3 : (n : ℝ) ^ 3 ≤ 7000 ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg n) hn_r 3
                have hg1 : gSaddle n r ≤ (2 / 9 : ℝ) * 7000 ^ 3 := by linarith
                nlinarith only [Real.pi_pos, hpi, hg1]
              have hd := hdb.2.2.2.2.2.1
              have hmul := mul_le_mul hsq (mul_le_mul_of_nonneg_left hd (by norm_num : (0 : ℝ) ≤ 4 / 3))
                (mul_nonneg (by norm_num) (dSeq_nonneg _)) (by norm_num)
              linarith
  calc Real.sqrt (2 * Real.pi * gSaddle n r) * (∑ j ∈ Finset.Icc (J0 + 1) ((n - 2) / 6), tD1 n j r)
      ≤ Real.sqrt (2 * Real.pi * gSaddle n r) * ((4 / 3 : ℝ) * dSeq (J0 + 1) * P0r n r) :=
        mul_le_mul_of_nonneg_left hsum_d (Real.sqrt_nonneg _)
    _ = (Real.sqrt (2 * Real.pi * gSaddle n r) * ((4 / 3 : ℝ) * dSeq (J0 + 1))) * P0r n r := by ring
    _ ≤ (113 / 10000 : ℝ) * P0r n r := mul_le_mul_of_nonneg_right hband hP0_nn


private lemma dSeq_eq_dW (j : ℕ) :
    dSeq j = ∏ i ∈ Finset.Icc 1 j,
      (((3 * i - 1 : ℕ) : ℝ) * ((3 * i + 1 : ℕ) : ℝ) / (18 * (i : ℝ) * ((2 * i + 1 : ℕ) : ℝ))) := by
  induction j with
  | zero => simp [dSeq]
  | succ m ih =>
    have hI : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hI, Finset.prod_insert (by simp only [Finset.mem_Icc]; omega), ← ih]
    rfl

private lemma j21_sum_le {n : ℕ} {r : ℝ} (hn1 : 101 ≤ n) (hn2 : n ≤ 7000)
    (hr0 : (95183 / 100000 : ℝ) ≤ r) (hr1 : r < 1) :
    Real.sqrt (2 * Real.pi * gSaddle n r) *
      (∑ j ∈ Finset.Icc 21 ((n - 2) / 6), ((6 * j + 1 : ℕ) : ℝ) * (3 * tD1 n j r)) ≤
      (14 / 10000 : ℝ) * P0r n r := by
  have hrpos : 0 < r := by linarith
  have hP0_nn : 0 ≤ P0r n r := by unfold P0r; exact Finset.prod_nonneg fun _ _ => by positivity
  have hsq : Real.sqrt (2 * Real.pi * gSaddle n r) ≤ 692100 := by
    refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
    have hn_r : (n : ℝ) ≤ 7000 := by exact_mod_cast hn2
    have hn3 : (n : ℝ) ^ 3 ≤ 7000 ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg n) hn_r 3
    have hg1 : gSaddle n r ≤ (2 / 9 : ℝ) * 7000 ^ 3 := by linarith [gSaddle_le_n3 (n := n) hrpos.le]
    nlinarith only [Real.pi_lt_d4, Real.pi_pos, hg1]
  have hsum : ∑ j ∈ Finset.Icc 21 ((n - 2) / 6), ((6 * j + 1 : ℕ) : ℝ) * (3 * tD1 n j r) ≤
      (28000 : ℝ) * dSeq 21 * P0r n r := by
    calc ∑ j ∈ Finset.Icc 21 ((n - 2) / 6), ((6 * j + 1 : ℕ) : ℝ) * (3 * tD1 n j r)
        ≤ ∑ j ∈ Finset.Icc 21 ((n - 2) / 6), (21000 : ℝ) * (dSeq 21 * (1 / 4 : ℝ) ^ (j - 21) * P0r n r) := by
          apply Finset.sum_le_sum; intro j hj; simp only [Finset.mem_Icc] at hj
          have h1 : tD1 n j r ≤ dSeq 21 * (1 / 4 : ℝ) ^ (j - 21) * P0r n r :=
            le_trans (tildeD_case1_le (by omega) (by omega) hrpos hr1)
              (mul_le_mul_of_nonneg_right (dSeq_le_quarter_pow hj.1) hP0_nn)
          have h6j : ((6 * j + 1 : ℕ) : ℝ) ≤ 7000 := by exact_mod_cast (by omega : 6 * j + 1 ≤ 7000)
          have hnn : 0 ≤ dSeq 21 * (1 / 4 : ℝ) ^ (j - 21) * P0r n r := by
            have := dSeq_nonneg 21; positivity
          have h3 : ((6 * j + 1 : ℕ) : ℝ) * (3 * tD1 n j r) ≤ ((6 * j + 1 : ℕ) : ℝ) * (3 * (dSeq 21 * (1 / 4 : ℝ) ^ (j - 21) * P0r n r)) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          nlinarith only [h3, h6j, hnn]
      _ = (∑ j ∈ Finset.Icc 21 ((n - 2) / 6), (1 / 4 : ℝ) ^ (j - 21)) * (21000 * dSeq 21 * P0r n r) := by
          rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro _ _; ring
      _ ≤ (4 / 3 : ℝ) * (21000 * dSeq 21 * P0r n r) := by
          apply mul_le_mul_of_nonneg_right _ (mul_nonneg (mul_nonneg (by norm_num) (dSeq_nonneg 21)) hP0_nn)
          by_cases hemp : (n - 2) / 6 < 21
          · have hI : Finset.Icc 21 ((n - 2) / 6) = ∅ := by ext k; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
            rw [hI, Finset.sum_empty]; norm_num
          · have hbij : ∑ j ∈ Finset.Icc 21 ((n - 2) / 6), (1 / 4 : ℝ) ^ (j - 21) =
                ∑ i ∈ Finset.range ((n - 2) / 6 - 20), (1 / 4 : ℝ) ^ i := by
              apply Finset.sum_bij (fun j _ => j - 21)
              · intro j hj; simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢; omega
              · intro a ha b hb h; simp only [Finset.mem_Icc] at ha hb; omega
              · intro i hi; simp only [Finset.mem_range] at hi
                exact ⟨i + 21, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
              · intro _ _; rfl
            rw [hbij]
            have hg := geom_sum_tail_le (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1) ((n - 2) / 6 - 20)
            norm_num at hg; exact hg
      _ = 28000 * dSeq 21 * P0r n r := by ring
  have hd21 : dSeq 21 ≤ 42 / 10 ^ 15 := dSeq_bounds.2.2.2.2.2.2.2
  have hcoef : Real.sqrt (2 * Real.pi * gSaddle n r) * (28000 * dSeq 21) ≤ 14 / 10000 := by
    have h1 := mul_le_mul hsq (mul_le_mul_of_nonneg_left hd21 (by norm_num : (0 : ℝ) ≤ 28000))
      (mul_nonneg (by norm_num) (dSeq_nonneg 21)) (by norm_num)
    have hnum : (692100 : ℝ) * (28000 * (42 / 10 ^ 15)) ≤ 14 / 10000 := by norm_num
    linarith
  calc Real.sqrt (2 * Real.pi * gSaddle n r) *
        (∑ j ∈ Finset.Icc 21 ((n - 2) / 6), ((6 * j + 1 : ℕ) : ℝ) * (3 * tD1 n j r))
      ≤ Real.sqrt (2 * Real.pi * gSaddle n r) * (28000 * dSeq 21 * P0r n r) :=
        mul_le_mul_of_nonneg_left hsum (Real.sqrt_nonneg _)
    _ = (Real.sqrt (2 * Real.pi * gSaddle n r) * (28000 * dSeq 21)) * P0r n r := by ring
    _ ≤ (14 / 10000 : ℝ) * P0r n r := mul_le_mul_of_nonneg_right hcoef hP0_nn

end BorweinH3

theorem OMA.asm_leaf4 : OMA.R_mo_29233_R1_H1_R1_H2_R1.H3 := by
  intro n r hn1 hn2 hr0 hr1
  have hrpos : 0 < r := by linarith
  refine ⟨BorweinH3.case1_D_sum_le hn1 hn2 hr0 hr1,
          BorweinH3.tildeD_case2_sum_le hn1 hrpos hr1,
          BorweinH3.j21_sum_le hn1 hn2 hr0 hr1, ?_⟩
  intro j hle
  dsimp only
  rw [← BorweinH3.dSeq_eq_dW j]
  exact BorweinH3.tildeD_case1_le (by omega) hle hrpos hr1
end ASM4

/- ===== verbatim: proofs/mo-29233.R1.H1.R1.H2.R1.H4.lean (import lines dropped, final theorem renamed) ===== -/
section ASM5

/-!
Proves `OMA.R_mo_29233_R1_H1_R1_H2_R1.H4`: uniform mid-tail integral bounds (`ε_2`)
for `0 ≤ j ≤ J_0(L)` over `[θ_0, π]` for all `101 ≤ n ≤ 7000` and `r ∈ [95183/100000, 1)`.
Combines the pointwise exponential decay `‖1 + x e^{iu} + x^2 e^{2iu}‖ / (1 + x + x^2) ≤ exp(-(2x/(1+x^2)) sin^2(u/2))`,
a two-zone Abel-summation direct sine bound, a geometric-sum Cauchy-Schwarz bound,
and a proved-sound 36-bin integer kernel certificate over the 6 `L`-bands × 10 `r^n`-intervals.
-/

namespace BorweinH4

open Finset

private lemma two_mul_tri (m : ℕ) : 2 * (m * (m + 1) / 2) = m * (m + 1) :=
  Nat.mul_div_cancel' (Nat.even_mul_succ_self m).two_dvd

noncomputable def wFn (x : ℝ) : ℝ := (1 + 4 * x + x ^ 2) / (1 + x + x ^ 2) ^ 2

noncomputable def gSaddle (n : ℕ) (r : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 2 (n - 1), (k : ℝ) ^ 2 * r ^ k * wFn (r ^ k)

noncomputable def LSaddle (n : ℕ) (r : ℝ) : ℝ := (1 - r ^ n) / (1 - r)

noncomputable def Xp (n p : ℕ) (r : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 2 (n - 1), (k : ℝ) ^ p * r ^ k

private lemma one_add_x_add_sq_pos {x : ℝ} (hx : 0 ≤ x) : 0 < 1 + x + x ^ 2 := by nlinarith

lemma wFn_le (x : ℝ) : wFn x ≤ 6 / 5 := by
  unfold wFn
  have hden : 0 < (1 + x + x ^ 2) ^ 2 := by
    have : 0 < 1 + x + x ^ 2 := by nlinarith [sq_nonneg (x + 1 / 2)]
    positivity
  rw [div_le_iff₀ hden]
  have hsos : 6 * (1 + x + x ^ 2) ^ 2 - 5 * (1 + 4 * x + x ^ 2) =
      (1 - 4 * x - (3 / 2 : ℝ) * x ^ 2) ^ 2 + (15 / 4 : ℝ) * x ^ 4 := by ring
  have hnn : 0 ≤ (1 - 4 * x - (3 / 2 : ℝ) * x ^ 2) ^ 2 + (15 / 4 : ℝ) * x ^ 4 := by positivity
  linarith

lemma mul_wFn_le {x : ℝ} (hx : 0 ≤ x) : x * wFn x ≤ 2 / 3 := by
  unfold wFn
  have hden : 0 < (1 + x + x ^ 2) ^ 2 := pow_pos (one_add_x_add_sq_pos hx) 2
  rw [mul_div_assoc', div_le_iff₀ hden]
  have hid : 2 * (1 + x + x ^ 2) ^ 2 - 3 * (x * (1 + 4 * x + x ^ 2)) =
      (1 - x) ^ 2 * (2 * x ^ 2 + 5 * x + 2) := by ring
  have hnn : 0 ≤ (1 - x) ^ 2 * (2 * x ^ 2 + 5 * x + 2) := by positivity
  linarith


lemma LSaddle_eq_sum {n : ℕ} {r : ℝ} (hr : r ≠ 1) :
    LSaddle n r = ∑ k ∈ Finset.range n, r ^ k := by
  unfold LSaddle
  rw [geom_sum_eq hr]
  have hne : r - 1 ≠ 0 := sub_ne_zero.mpr hr
  have hne' : 1 - r ≠ 0 := sub_ne_zero.mpr hr.symm
  field_simp [hne, hne']; ring

lemma LSaddle_ge_of_r_ge {n : ℕ} {r : ℝ} (hn : 101 ≤ n) (hr0 : (95183 / 100000 : ℝ) ≤ r)
    (hr1 : r < 1) : (206 / 10 : ℝ) ≤ LSaddle n r := by
  rw [LSaddle_eq_sum hr1.ne]
  have hsub : Finset.range 101 ⊆ Finset.range n := Finset.range_mono hn
  have hge1 : ∑ k ∈ Finset.range 101, (95183 / 100000 : ℝ) ^ k ≤ ∑ k ∈ Finset.range n, r ^ k := by
    calc ∑ k ∈ Finset.range 101, (95183 / 100000 : ℝ) ^ k
        ≤ ∑ k ∈ Finset.range 101, r ^ k :=
          Finset.sum_le_sum fun k _ => pow_le_pow_left₀ (by norm_num) hr0 k
      _ ≤ ∑ k ∈ Finset.range n, r ^ k :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => pow_nonneg (by linarith) k
  have hgeom : ∑ k ∈ Finset.range 101, (95183 / 100000 : ℝ) ^ k =
      (1 - (95183 / 100000 : ℝ) ^ 101) / (1 - 95183 / 100000) := by
    rw [geom_sum_eq (by norm_num)]; ring
  have hpow : (95183 / 100000 : ℝ) ^ 101 ≤ 1 / 140 := by
    have h10 : (95183 / 100000 : ℝ) ^ 10 ≤ 611 / 1000 := by norm_num
    have h100 : (95183 / 100000 : ℝ) ^ 100 ≤ (611 / 1000 : ℝ) ^ 10 := by
      rw [show (100 : ℕ) = 10 * 10 by norm_num, pow_mul]
      exact pow_le_pow_left₀ (by positivity) h10 10
    have h101 : (95183 / 100000 : ℝ) ^ 101 ≤ (611 / 1000 : ℝ) ^ 10 * (95183 / 100000) := by
      rw [pow_succ]; exact mul_le_mul_of_nonneg_right h100 (by norm_num)
    have hfin : (611 / 1000 : ℝ) ^ 10 * (95183 / 100000) ≤ 1 / 140 := by norm_num
    linarith
  have hval : (206 / 10 : ℝ) ≤ (1 - (95183 / 100000 : ℝ) ^ 101) / (1 - 95183 / 100000) := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1 - 95183 / 100000)]
    linarith
  linarith

lemma Xp_two_le_two_LSaddle_cube {n : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Xp n 2 r ≤ 2 * (LSaddle n r) ^ 3 := by
  rw [LSaddle_eq_sum hr1.ne]
  -- Combinatorial bound: `(∑_{a < n} r^a)^3 ≥ ∑_{k < n} ((k+1)(k+2)/2) r^k ≥ (1/2) Xp n 2 r`
  have hcube : (∑ a ∈ Finset.range n, r ^ a) ^ 3 =
      ∑ x ∈ (Finset.range n ×ˢ Finset.range n) ×ˢ Finset.range n,
        r ^ (x.1.1 + x.1.2 + x.2) := by
    rw [pow_three, Finset.sum_mul, Finset.sum_mul]
    rw [Finset.sum_product, Finset.sum_product]
    apply Finset.sum_congr rfl; intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro b _
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro c _
    rw [pow_add, pow_add]; ring
  set S3 := (Finset.range n ×ˢ Finset.range n) ×ˢ Finset.range n
  set S3_lt := S3.filter (fun x => x.1.1 + x.1.2 + x.2 < n)
  have hge1 : ∑ x ∈ S3_lt, r ^ (x.1.1 + x.1.2 + x.2) ≤ ∑ x ∈ S3, r ^ (x.1.1 + x.1.2 + x.2) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => pow_nonneg hr0 _
  have hfib : ∑ x ∈ S3_lt, r ^ (x.1.1 + x.1.2 + x.2) =
      ∑ k ∈ Finset.range n, ((S3_lt.filter (fun x => x.1.1 + x.1.2 + x.2 = k)).card : ℝ) * r ^ k := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range n) (g := fun x : (ℕ × ℕ) × ℕ => x.1.1 + x.1.2 + x.2)
      (fun x hx => Finset.mem_range.mpr (Finset.mem_filter.mp hx).2)]
    apply Finset.sum_congr rfl; intro k _
    have hcongr : ∑ x ∈ S3_lt.filter (fun x => x.1.1 + x.1.2 + x.2 = k), r ^ (x.1.1 + x.1.2 + x.2) =
        ∑ _x ∈ S3_lt.filter (fun x => x.1.1 + x.1.2 + x.2 = k), r ^ k :=
      Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  have hcard : ∀ k ∈ Finset.range n,
      ((k + 1) * (k + 2) / 2 : ℕ) ≤ (S3_lt.filter (fun x => x.1.1 + x.1.2 + x.2 = k)).card := by
    intro k hk; simp only [Finset.mem_range] at hk
    -- Map `(a, b)` with `a ≤ k`, `b ≤ k - a` injectively into `((a, b), k - a - b)`
    set P := (Finset.range (k + 1)).sigma (fun a => Finset.range (k + 1 - a))
    have hinj : Finset.card P ≤ (S3_lt.filter (fun x => x.1.1 + x.1.2 + x.2 = k)).card := by
      apply Finset.card_le_card_of_injOn (fun p => ((p.1, p.2), k - p.1 - p.2))
      · intro p hp
        simp only [Finset.mem_coe, P, Finset.mem_sigma, Finset.mem_range] at hp
        simp only [Finset.mem_coe, S3_lt, S3, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        exact ⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, by omega⟩
      · intro p1 hp1 p2 hp2 heq
        simp only [Prod.mk.injEq] at heq
        exact Sigma.ext heq.1.1 (heq_of_eq heq.1.2)
    have hPcard : P.card = (k + 1) * (k + 2) / 2 := by
      simp only [P, Finset.card_sigma, Finset.card_range]
      have hrev : ∑ a ∈ Finset.range (k + 1), (k + 1 - a) = ∑ a ∈ Finset.range (k + 1), (a + 1) := by
        have := Finset.sum_range_reflect (fun a => a + 1) (k + 1)
        rw [← this]; apply Finset.sum_congr rfl; intro a ha
        simp only [Finset.mem_range] at ha; omega
      rw [hrev]
      have hid := Finset.sum_range_id (k + 2)
      rw [Finset.sum_range_succ'] at hid
      simp only [Nat.add_zero] at hid
      have h2 : (k + 2) * (k + 2 - 1) / 2 = (k + 1) * (k + 2) / 2 := by
        rw [show k + 2 - 1 = k + 1 by omega]; congr 1; ring
      omega
    omega
  have hge2 : (1 / 2 : ℝ) * Xp n 2 r ≤
      ∑ k ∈ Finset.range n, ((S3_lt.filter (fun x => x.1.1 + x.1.2 + x.2 = k)).card : ℝ) * r ^ k := by
    unfold Xp
    rw [Finset.mul_sum]
    calc ∑ k ∈ Finset.Icc 2 (n - 1), (1 / 2 : ℝ) * ((k : ℝ) ^ 2 * r ^ k)
        ≤ ∑ k ∈ Finset.Icc 2 (n - 1),
            ((S3_lt.filter (fun x => x.1.1 + x.1.2 + x.2 = k)).card : ℝ) * r ^ k := by
          apply Finset.sum_le_sum; intro k hk
          simp only [Finset.mem_Icc] at hk
          have hk_lt : k ∈ Finset.range n := Finset.mem_range.mpr (by omega)
          have hc : (k ^ 2 : ℝ) ≤ 2 * ((S3_lt.filter (fun x => x.1.1 + x.1.2 + x.2 = k)).card : ℝ) := by
            have h1 := hcard k hk_lt
            have h2 : k ^ 2 ≤ 2 * ((k + 1) * (k + 2) / 2) := by
              have hev : 2 * ((k + 1) * (k + 2) / 2) = (k + 1) * (k + 2) := two_mul_tri (k + 1)
              nlinarith
            exact_mod_cast le_trans h2 (Nat.mul_le_mul_left 2 h1)
          nlinarith [pow_nonneg hr0 k]
      _ ≤ ∑ k ∈ Finset.range n,
            ((S3_lt.filter (fun x => x.1.1 + x.1.2 + x.2 = k)).card : ℝ) * r ^ k := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro k hk; simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega
          · intro k _ _; positivity
  linarith

lemma gSaddle_le_L3 {n : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    gSaddle n r ≤ (12 / 5 : ℝ) * (LSaddle n r) ^ 3 := by
  have h1 : gSaddle n r ≤ (6 / 5 : ℝ) * Xp n 2 r := by
    unfold gSaddle Xp
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro k _
    have hw := wFn_le (r ^ k)
    have hnn : 0 ≤ (k : ℝ) ^ 2 * r ^ k := by positivity
    nlinarith
  have h2 := Xp_two_le_two_LSaddle_cube (n := n) hr0 hr1
  linarith

lemma gSaddle_le_n3 {n : ℕ} {r : ℝ} (hr0 : 0 ≤ r) :
    gSaddle n r ≤ (2 / 9 : ℝ) * (n : ℝ) ^ 3 := by
  unfold gSaddle
  have h1 : ∑ k ∈ Finset.Icc 2 (n - 1), (k : ℝ) ^ 2 * r ^ k * wFn (r ^ k) ≤
      (2 / 3 : ℝ) * ∑ k ∈ Finset.range n, (k : ℝ) ^ 2 := by
    calc ∑ k ∈ Finset.Icc 2 (n - 1), (k : ℝ) ^ 2 * r ^ k * wFn (r ^ k)
        ≤ ∑ k ∈ Finset.Icc 2 (n - 1), (2 / 3 : ℝ) * (k : ℝ) ^ 2 := by
          apply Finset.sum_le_sum; intro k _
          have hw := mul_wFn_le (pow_nonneg hr0 k)
          nlinarith [sq_nonneg (k : ℝ)]
      _ = (2 / 3 : ℝ) * ∑ k ∈ Finset.Icc 2 (n - 1), (k : ℝ) ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ (2 / 3 : ℝ) * ∑ k ∈ Finset.range n, (k : ℝ) ^ 2 := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro k hk; simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega
          · intro k _ _; positivity
  have hsq : ∑ k ∈ Finset.range n, (k : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 / 3 := by
    have h6 : 6 * ∑ k ∈ Finset.range n, (k : ℝ) ^ 2 ≤ 2 * (n : ℝ) ^ 3 := by
      clear h1
      induction n with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, mul_add]
        push_cast
        have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        nlinarith
    linarith
  linarith

private lemma sin_ge_sub_cube_div_six {x : ℝ} (hx0 : 0 ≤ x) : x - x ^ 3 / 6 ≤ Real.sin x := by
  have h1 : ∀ t : ℝ, 0 ≤ t → 0 ≤ Real.cos t - 1 + t ^ 2 / 2 := by
    intro t ht
    have hmono : MonotoneOn (fun y : ℝ => Real.cos y - 1 + y ^ 2 / 2) (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact ((Real.continuous_cos.sub continuous_const).add ((continuous_pow 2).div_const 2)).continuousOn
      · intro y _
        exact ((((Real.hasDerivAt_cos y).sub_const 1).add
          ((hasDerivAt_pow 2 y).div_const 2)).differentiableAt).differentiableWithinAt
      · intro y hy
        rw [interior_Ici] at hy
        have hd : HasDerivAt (fun y : ℝ => Real.cos y - 1 + y ^ 2 / 2) (-Real.sin y + ↑2 * y ^ (2 - 1) / 2) y :=
          ((Real.hasDerivAt_cos y).sub_const 1).add ((hasDerivAt_pow 2 y).div_const 2)
        rw [hd.deriv]; simp only [Nat.reduceSub, pow_one]
        linarith [Real.sin_le hy.le]
    have := hmono (Set.mem_Ici.mpr (le_refl 0)) ht ht
    simpa using this
  have hmono2 : MonotoneOn (fun y : ℝ => Real.sin y - y + y ^ 3 / 6) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact ((Real.continuous_sin.sub continuous_id).add ((continuous_pow 3).div_const 6)).continuousOn
    · intro y _
      exact ((((Real.hasDerivAt_sin y).sub (hasDerivAt_id' y)).add
        ((hasDerivAt_pow 3 y).div_const 6)).differentiableAt).differentiableWithinAt
    · intro y hy
      rw [interior_Ici] at hy
      have hd : HasDerivAt (fun y : ℝ => Real.sin y - y + y ^ 3 / 6) (Real.cos y - 1 + ↑3 * y ^ (3 - 1) / 6) y :=
        ((Real.hasDerivAt_sin y).sub (hasDerivAt_id' y)).add ((hasDerivAt_pow 3 y).div_const 6)
      rw [hd.deriv]; simp only [Nat.reduceSub]
      have := h1 y hy.le; linarith
  have := hmono2 (Set.mem_Ici.mpr (le_refl 0)) hx0 hx0
  simp only [Real.sin_zero, sub_zero, zero_pow (by norm_num : 3 ≠ 0), zero_div, add_zero] at this
  linarith

private noncomputable def dW (j : ℕ) : ℝ :=
  ∏ i ∈ Finset.Icc 1 j,
    (((3 * i - 1 : ℕ) : ℝ) * ((3 * i + 1 : ℕ) : ℝ) / (18 * (i : ℝ) * ((2 * i + 1 : ℕ) : ℝ)))

private noncomputable def Gfn (n j : ℕ) (r θ : ℝ) : ℝ :=
  ∏ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1),
    (‖(1 : ℂ) + ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ k +
      ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ (2 * k)‖ / (1 + r ^ k + r ^ (2 * k)))

private lemma gSaddle_pos {n : ℕ} {r : ℝ} (hn : 101 ≤ n) (hr : 0 < r) : 0 < gSaddle n r := by
  unfold gSaddle
  apply Finset.sum_pos
  · intro k hk
    have hk2 : 0 < (k : ℝ) := by simp only [Finset.mem_Icc] at hk; exact_mod_cast (by omega : 0 < k)
    unfold wFn; positivity
  · exact ⟨2, Finset.mem_Icc.mpr ⟨le_refl 2, by omega⟩⟩

private lemma Gfn_continuous (n j : ℕ) (r : ℝ) : Continuous (Gfn n j r) := by
  unfold Gfn
  exact continuous_finsetProd _ fun k _ => Continuous.div_const (continuous_norm.comp
    ((continuous_const.add ((continuous_const.mul (Complex.continuous_exp.comp
      (Complex.continuous_ofReal.mul continuous_const))).pow k)).add
      ((continuous_const.mul (Complex.continuous_exp.comp
        (Complex.continuous_ofReal.mul continuous_const))).pow (2 * k)))) _

private lemma Gfn_nonneg (n j : ℕ) {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) : 0 ≤ Gfn n j r θ := by
  unfold Gfn; exact Finset.prod_nonneg fun k _ => by positivity

private lemma dW_nonneg (j : ℕ) : 0 ≤ dW j := by
  unfold dW; exact Finset.prod_nonneg fun i _ => by positivity

private lemma LSaddle_le_n {n : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    LSaddle n r ≤ (n : ℝ) := by
  rw [LSaddle_eq_sum hr1.ne]
  calc ∑ i ∈ Finset.range n, r ^ i ≤ ∑ _i ∈ Finset.range n, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ => pow_le_one₀ hr0 hr1.le
    _ = (n : ℝ) := by simp

-- =========================================================================
-- Section 4G.1: Pointwise Exponential Decay of Cyclotomic Factors
-- =========================================================================

private lemma norm_sq_cyclo3 (x u : ℝ) :
    ‖(1 : ℂ) + (x : ℂ) * Complex.exp ((u : ℂ) * Complex.I) +
      (x : ℂ) ^ 2 * Complex.exp (2 * (u : ℂ) * Complex.I)‖ ^ 2 =
    (1 + x + x ^ 2) ^ 2 - 4 * x * (1 + 4 * x + x ^ 2) * Real.sin (u / 2) ^ 2 +
      16 * x ^ 2 * Real.sin (u / 2) ^ 4 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  have h2u : (2 : ℂ) * (u : ℂ) * Complex.I = ((2 * u : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h2u]
  have hre : ((1 : ℂ) + (x : ℂ) * Complex.exp ((u : ℂ) * Complex.I) +
      (x : ℂ) ^ 2 * Complex.exp (((2 * u : ℝ) : ℂ) * Complex.I)).re =
      1 + x * Real.cos u + x ^ 2 * Real.cos (2 * u) := by
    rw [← Complex.ofReal_pow]
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero]
  have him : ((1 : ℂ) + (x : ℂ) * Complex.exp ((u : ℂ) * Complex.I) +
      (x : ℂ) ^ 2 * Complex.exp (((2 * u : ℝ) : ℂ) * Complex.I)).im =
      x * Real.sin u + x ^ 2 * Real.sin (2 * u) := by
    rw [← Complex.ofReal_pow]
    simp only [Complex.add_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul, add_zero, zero_add]
  rw [hre, him]
  have hcos_u : Real.cos u = 1 - 2 * Real.sin (u / 2) ^ 2 := by
    have h1 := Real.cos_two_mul (u / 2)
    have h2 := Real.sin_sq_add_cos_sq (u / 2)
    rw [show 2 * (u / 2) = u by ring] at h1
    linarith
  have hcos_2u : Real.cos (2 * u) = 2 * Real.cos u ^ 2 - 1 := Real.cos_two_mul u
  have hsin_2u : Real.sin (2 * u) = 2 * Real.sin u * Real.cos u := Real.sin_two_mul u
  have hcs : Real.sin u ^ 2 = 1 - Real.cos u ^ 2 := by linarith [Real.sin_sq_add_cos_sq u]
  rw [hcos_2u, hsin_2u]
  have hpoly : (1 + x * Real.cos u + x ^ 2 * (2 * Real.cos u ^ 2 - 1)) *
        (1 + x * Real.cos u + x ^ 2 * (2 * Real.cos u ^ 2 - 1)) +
      (x * Real.sin u + x ^ 2 * (2 * Real.sin u * Real.cos u)) *
        (x * Real.sin u + x ^ 2 * (2 * Real.sin u * Real.cos u)) =
      (1 + x + x ^ 2) ^ 2 - 2 * x * (1 + 4 * x + x ^ 2) * (1 - Real.cos u) +
        4 * x ^ 2 * (1 - Real.cos u) ^ 2 +
      (x ^ 2 + 4 * x ^ 3 * Real.cos u + 4 * x ^ 4 * Real.cos u ^ 2) * (Real.sin u ^ 2 - (1 - Real.cos u ^ 2)) := by ring
  rw [hpoly, hcs, sub_self, mul_zero, add_zero, hcos_u]
  ring

private lemma two_sub_mul_exp_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (2 - t) * Real.exp t ≤ 2 + t := by
  have hanti : AntitoneOn (fun y : ℝ => (2 - y) * Real.exp y - (2 + y)) (Set.Icc 0 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
    · exact (((continuous_const.sub continuous_id).mul Real.continuous_exp).sub
        (continuous_const.add continuous_id)).continuousOn
    · intro y _
      exact ((((hasDerivAt_const y 2).sub (hasDerivAt_id y)).mul (Real.hasDerivAt_exp y)).sub
        ((hasDerivAt_const y 2).add (hasDerivAt_id y))).differentiableAt.differentiableWithinAt
    · intro y _
      have hd : HasDerivAt (fun z : ℝ => (2 - z) * Real.exp z - (2 + z))
          ((1 - y) * Real.exp y - 1) y := by
        have h1 := (((hasDerivAt_const y 2).sub (hasDerivAt_id y)).mul (Real.hasDerivAt_exp y)).sub
          ((hasDerivAt_const y 2).add (hasDerivAt_id y))
        exact h1.congr_deriv (by simp only [Pi.sub_apply, id_eq]; ring)
      rw [hd.deriv]
      have h1 : 1 - y ≤ Real.exp (-y) := by linarith [Real.add_one_le_exp (-y)]
      have hm := mul_le_mul_of_nonneg_right h1 (Real.exp_pos y).le
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hm
      linarith
  have h := hanti ⟨le_refl 0, by norm_num⟩ ⟨ht0, ht1⟩ ht0
  simp only [sub_zero, Real.exp_zero, mul_one, add_zero, sub_self] at h
  linarith

private lemma norm_cyclo3_div_le_exp {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (u : ℝ) :
    ‖(1 : ℂ) + (x : ℂ) * Complex.exp ((u : ℂ) * Complex.I) +
      (x : ℂ) ^ 2 * Complex.exp (2 * (u : ℂ) * Complex.I)‖ / (1 + x + x ^ 2) ≤
    Real.exp (-(2 * x / (1 + x ^ 2)) * Real.sin (u / 2) ^ 2) := by
  have hD_pos : 0 < 1 + x + x ^ 2 := one_add_x_add_sq_pos hx0
  set c : ℝ := 4 * x / (1 + x ^ 2)
  set s0 : ℝ := Real.sin (u / 2) ^ 2
  have hs0_0 : 0 ≤ s0 := sq_nonneg _
  have hs0_1 : s0 ≤ 1 := by
    have := Real.sin_sq_add_cos_sq (u / 2)
    nlinarith [sq_nonneg (Real.cos (u / 2))]
  have hc_nn : 0 ≤ c := by dsimp only [c]; positivity
  set f : ℝ → ℝ := fun s =>
    ((1 + x + x ^ 2) ^ 2 - 4 * x * (1 + 4 * x + x ^ 2) * s + 16 * x ^ 2 * s ^ 2) * Real.exp (c * s)
  have hf_le : f s0 ≤ (1 + x + x ^ 2) ^ 2 := by
    set A : ℝ := 16 * x ^ 2 * c
    set B : ℝ := 32 * x ^ 2 - 4 * x * (1 + 4 * x + x ^ 2) * c
    set C : ℝ := c * (1 + x + x ^ 2) ^ 2 - 4 * x * (1 + 4 * x + x ^ 2)
    have hA_nn : 0 ≤ A := by positivity
    have hC_np : C ≤ 0 := by
      have h1x2 : 0 < 1 + x ^ 2 := by positivity
      dsimp only [C, c]
      have hid : 4 * x / (1 + x ^ 2) * (1 + x + x ^ 2) ^ 2 - 4 * x * (1 + 4 * x + x ^ 2) =
          -(4 * x ^ 2 * (2 - x + 2 * x ^ 2)) / (1 + x ^ 2) := by
        field_simp [h1x2.ne']; ring
      rw [hid]
      exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg x, sq_nonneg (1 - x), sq_nonneg (x * (1 - x))]) h1x2.le
    have hf_deriv : ∀ s : ℝ, HasDerivAt f ((A * s ^ 2 + B * s + C) * Real.exp (c * s)) s := by
      intro s
      have hp : HasDerivAt (fun y => (1 + x + x ^ 2) ^ 2 - 4 * x * (1 + 4 * x + x ^ 2) * y + 16 * x ^ 2 * y ^ 2)
          (0 - 4 * x * (1 + 4 * x + x ^ 2) * 1 + 16 * x ^ 2 * (2 * s ^ 1)) s :=
        (((hasDerivAt_const s _).sub ((hasDerivAt_id s).const_mul _)).add ((hasDerivAt_pow 2 s).const_mul _))
      have he : HasDerivAt (fun y => Real.exp (c * y)) (Real.exp (c * s) * (c * 1)) s :=
        (Real.hasDerivAt_exp (c * s)).comp s ((hasDerivAt_id s).const_mul c)
      exact (hp.mul he).congr_deriv (by dsimp only [A, B, C]; ring)
    have hf0 : f 0 = (1 + x + x ^ 2) ^ 2 := by dsimp only [f]; simp
    have hf1 : f 1 ≤ (1 + x + x ^ 2) ^ 2 := by
      dsimp only [f]
      have hsub : (1 + x + x ^ 2) ^ 2 - 4 * x * (1 + 4 * x + x ^ 2) * 1 + 16 * x ^ 2 * 1 ^ 2 =
          (1 - x + x ^ 2) ^ 2 := by ring
      rw [hsub, mul_one]
      set t : ℝ := 2 * x / (1 + x ^ 2)
      have ht0 : 0 ≤ t := by dsimp only [t]; positivity
      have ht1 : t ≤ 1 := by
        dsimp only [t]; rw [div_le_one (by positivity)]; nlinarith [sq_nonneg (1 - x)]
      have h2t := two_sub_mul_exp_le ht0 ht1
      have h1x2 : 0 < 1 + x ^ 2 := by positivity
      have heq1 : (1 - x + x ^ 2) * Real.exp t = ((1 + x ^ 2) / 2) * ((2 - t) * Real.exp t) := by
        dsimp only [t]; field_simp [h1x2.ne']; ring
      have heq2 : 1 + x + x ^ 2 = ((1 + x ^ 2) / 2) * (2 + t) := by
        dsimp only [t]; field_simp [h1x2.ne']; ring
      have hle1 : (1 - x + x ^ 2) * Real.exp t ≤ 1 + x + x ^ 2 := by
        rw [heq1, heq2]; exact mul_le_mul_of_nonneg_left h2t (by positivity)
      have hnn1 : 0 ≤ (1 - x + x ^ 2) * Real.exp t := by
        have : 0 ≤ 1 - x + x ^ 2 := by nlinarith [sq_nonneg (x - 1 / 2)]
        positivity
      have hsq := pow_le_pow_left₀ hnn1 hle1 2
      rw [mul_pow, ← Real.exp_nat_mul] at hsq
      have hc2t : (2 : ℕ) * t = c := by dsimp only [t, c]; push_cast; ring
      rwa [hc2t] at hsq
    by_cases hA0 : A = 0
    · have hx0' : x = 0 := by
        dsimp only [A, c] at hA0
        have h1x2 : 1 + x ^ 2 ≠ 0 := by positivity
        have h4 : 64 * x ^ 3 = 0 := by
          have : 16 * x ^ 2 * (4 * x / (1 + x ^ 2)) = 64 * x ^ 3 / (1 + x ^ 2) := by ring
          rw [this, div_eq_zero_iff] at hA0
          exact hA0.resolve_right h1x2
        exact eq_zero_of_pow_eq_zero (by linarith : x ^ 3 = 0)
      subst hx0'; dsimp only [f, c]; simp
    · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
      have hdisc_nn : 0 ≤ B ^ 2 - 4 * A * C := by nlinarith [sq_nonneg B]
      set r1 : ℝ := (-B - Real.sqrt (B ^ 2 - 4 * A * C)) / (2 * A)
      set r2 : ℝ := (-B + Real.sqrt (B ^ 2 - 4 * A * C)) / (2 * A)
      have hQ_fac : ∀ s : ℝ, A * s ^ 2 + B * s + C = A * (s - r1) * (s - r2) := by
        have hquad : ∀ (a b c s : ℝ), a ≠ 0 → 0 ≤ b ^ 2 - 4 * a * c →
            a * s ^ 2 + b * s + c =
              a * (s - (-b - Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a)) *
                  (s - (-b + Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a)) := by
          intro a b c s ha hd
          have hsq : Real.sqrt (b ^ 2 - 4 * a * c) ^ 2 = b ^ 2 - 4 * a * c := Real.sq_sqrt hd
          have h1 : a * (s - (-b - Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a)) *
              (s - (-b + Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a)) =
              a * s ^ 2 + b * s + (b ^ 2 - Real.sqrt (b ^ 2 - 4 * a * c) ^ 2) / (4 * a) := by
            field_simp [ha]; try ring
          rw [h1, hsq, show b ^ 2 - (b ^ 2 - 4 * a * c) = (4 * a) * c by ring,
            mul_div_cancel_left₀ c (mul_ne_zero (by norm_num) ha)]
        intro s
        exact hquad A B C s hA_pos.ne' hdisc_nn
      have hr1_np : r1 ≤ 0 := by
        dsimp only [r1]
        rw [div_nonpos_iff]; right
        refine ⟨?_, by positivity⟩
        have hsq : B ^ 2 ≤ (Real.sqrt (B ^ 2 - 4 * A * C)) ^ 2 := by rw [Real.sq_sqrt hdisc_nn]; nlinarith
        have hle : |B| ≤ Real.sqrt (B ^ 2 - 4 * A * C) := by
          nlinarith [hsq, sq_abs B, Real.sqrt_nonneg (B ^ 2 - 4 * A * C), abs_nonneg B]
        linarith [neg_abs_le B, le_abs_self B]
      have hr2_nn : 0 ≤ r2 := by
        dsimp only [r2]
        apply div_nonneg _ (by positivity)
        have hsq : B ^ 2 ≤ (Real.sqrt (B ^ 2 - 4 * A * C)) ^ 2 := by rw [Real.sq_sqrt hdisc_nn]; nlinarith
        have hle : |B| ≤ Real.sqrt (B ^ 2 - 4 * A * C) := by
          nlinarith [sq_abs B, Real.sqrt_nonneg (B ^ 2 - 4 * A * C), abs_nonneg B]
        linarith [neg_abs_le B, le_abs_self B]
      set s_star : ℝ := min 1 r2
      have hss0 : 0 ≤ s_star := le_min (by norm_num) hr2_nn
      have hss1 : s_star ≤ 1 := min_le_left _ _
      by_cases hle_ss : s0 ≤ s_star
      · have hanti : AntitoneOn f (Set.Icc 0 s_star) := by
          apply antitoneOn_of_deriv_nonpos (convex_Icc 0 s_star)
          · intro y _; exact (hf_deriv y).continuousAt.continuousWithinAt
          · intro y _; exact (hf_deriv y).differentiableAt.differentiableWithinAt
          · intro y hy
            rw [(hf_deriv y).deriv, hQ_fac y]
            have hy0 := (interior_subset hy).1
            have hy1 := le_trans (interior_subset hy).2 (min_le_right 1 r2)
            exact mul_nonpos_of_nonpos_of_nonneg
              (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hA_pos.le (by linarith)) (by linarith))
              (Real.exp_pos _).le
        have h := hanti ⟨le_refl 0, hss0⟩ ⟨hs0_0, hle_ss⟩ hs0_0
        linarith [hf0]
      · have hmono : MonotoneOn f (Set.Icc s_star 1) := by
          apply monotoneOn_of_deriv_nonneg (convex_Icc s_star 1)
          · intro y _; exact (hf_deriv y).continuousAt.continuousWithinAt
          · intro y _; exact (hf_deriv y).differentiableAt.differentiableWithinAt
          · intro y hy
            rw [(hf_deriv y).deriv, hQ_fac y]
            have hlt1 : r2 < 1 := by
              by_contra hc; push Not at hc
              have : s_star = 1 := min_eq_left hc
              linarith
            have hss_eq : s_star = r2 := min_eq_right hlt1.le
            have hy_ge : r2 ≤ y := by linarith [(interior_subset hy).1]
            exact mul_nonneg (mul_nonneg (mul_nonneg hA_pos.le (by linarith)) (by linarith)) (Real.exp_pos _).le
        have h := hmono ⟨le_of_not_ge hle_ss, hs0_1⟩ ⟨hss1, le_refl 1⟩ hs0_1
        linarith [hf1]
  have hsq_le : (‖(1 : ℂ) + (x : ℂ) * Complex.exp ((u : ℂ) * Complex.I) +
      (x : ℂ) ^ 2 * Complex.exp (2 * (u : ℂ) * Complex.I)‖ / (1 + x + x ^ 2)) ^ 2 ≤
      (Real.exp (-(2 * x / (1 + x ^ 2)) * s0)) ^ 2 := by
    rw [div_pow, norm_sq_cyclo3 x u, ← Real.exp_nat_mul]
    have hexp_eq : (2 : ℕ) * (-(2 * x / (1 + x ^ 2)) * s0) = -(c * s0) := by dsimp only [c]; push_cast; ring
    rw [hexp_eq, Real.exp_neg, div_le_iff₀ (pow_pos hD_pos 2)]
    conv_rhs => rw [mul_comm, ← div_eq_mul_inv]
    rw [le_div_iff₀ (Real.exp_pos _)]
    simpa only [f, s0, ← pow_mul] using hf_le
  have hL_nn : 0 ≤ ‖(1 : ℂ) + (x : ℂ) * Complex.exp ((u : ℂ) * Complex.I) +
      (x : ℂ) ^ 2 * Complex.exp (2 * (u : ℂ) * Complex.I)‖ / (1 + x + x ^ 2) := by positivity
  nlinarith only [hsq_le, hL_nn, (Real.exp_pos (-(2 * x / (1 + x ^ 2)) * s0)).le]

private lemma Gfn_le_exp {n j : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (θ : ℝ) :
    Gfn n j r θ ≤ Real.exp (-∑ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1),
      (2 * r ^ k / (1 + r ^ (2 * k))) * Real.sin ((k : ℝ) * θ / 2) ^ 2) := by
  unfold Gfn
  rw [← Finset.sum_neg_distrib, Real.exp_sum]
  apply Finset.prod_le_prod (fun _ _ => by positivity)
  intro k _
  have h1 := norm_cyclo3_div_le_exp (pow_nonneg hr0 k) (pow_le_one₀ hr0 hr1) ((k : ℝ) * θ)
  have hq : ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ k =
      ((r ^ k : ℝ) : ℂ) * Complex.exp ((((k : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
    rw [mul_pow, Complex.ofReal_pow, ← Complex.exp_nat_mul]; congr 2; push_cast; ring
  have hq2 : ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ (2 * k) =
      ((r ^ k : ℝ) : ℂ) ^ 2 * Complex.exp (2 * (((k : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
    rw [mul_pow, Complex.ofReal_pow, ← pow_mul, show k * 2 = 2 * k by ring, ← Complex.exp_nat_mul]
    congr 2; push_cast; ring
  have hr2k : (r ^ k) ^ 2 = r ^ (2 * k) := by rw [← pow_mul, mul_comm]
  rw [hq, hq2, ← hr2k]
  simpa [neg_mul] using h1

-- =========================================================================
-- Section 4G.2: Two-Zone Sine Bound, Abel Summation, and Geometric-Sum CS Bound
-- =========================================================================

private lemma sin_sq_half_ge_min {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 44 / 10) :
    min ((3 / 16 : ℝ) * u ^ 2) (3 / 5 : ℝ) ≤ Real.sin (u / 2) ^ 2 := by
  have hsin_895 : (775 / 1000 : ℝ) ≤ Real.sin (179 / 200 : ℝ) := by
    have h := sin_ge_sub_cube_div_six (by norm_num : (0 : ℝ) ≤ 179 / 200)
    linarith [show (775 / 1000 : ℝ) ≤ 179 / 200 - (179 / 200) ^ 3 / 6 by norm_num]
  by_cases h1 : u ≤ 179 / 100
  · refine le_trans (min_le_left _ _) ?_
    have hs := sin_ge_sub_cube_div_six (by linarith : 0 ≤ u / 2)
    have hfac : (4332 / 10000 : ℝ) * u ≤ Real.sin (u / 2) := by
      have hu2 : (u / 2) ^ 2 ≤ (179 / 200 : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
      have hmul := mul_le_mul_of_nonneg_left hu2 (by linarith : 0 ≤ u / 2)
      have hnum : (4332 / 10000 : ℝ) * u ≤ u / 2 - (u / 2) * (179 / 200 : ℝ) ^ 2 / 6 := by nlinarith
      nlinarith
    have hsq := pow_le_pow_left₀ (by positivity) hfac 2
    nlinarith [sq_nonneg u]
  · refine le_trans (min_le_right _ _) ?_
    have hmono : MonotoneOn Real.sin (Set.Icc 0 (Real.pi / 2)) :=
      Real.strictMonoOn_sin.monotoneOn.mono (Set.Icc_subset_Icc_left (by linarith [Real.pi_pos]))
    by_cases h2 : u ≤ Real.pi
    · have hs := hmono ⟨by norm_num, by linarith [Real.pi_gt_three]⟩ ⟨by linarith, by linarith⟩ (by linarith : (179 / 200 : ℝ) ≤ u / 2)
      have hle : (775 / 1000 : ℝ) ≤ Real.sin (u / 2) := le_trans hsin_895 hs
      have hsq := pow_le_pow_left₀ (by norm_num) hle 2
      linarith
    · have hsym : Real.sin (u / 2) = Real.sin (Real.pi - u / 2) := (Real.sin_pi_sub (u / 2)).symm
      rw [hsym]
      have hge : (179 / 200 : ℝ) ≤ Real.pi - u / 2 := by linarith [Real.pi_gt_d4]
      have hle_pi : Real.pi - u / 2 ≤ Real.pi / 2 := by linarith
      have hs := hmono ⟨by norm_num, by linarith [Real.pi_gt_three]⟩ ⟨by linarith, hle_pi⟩ hge
      have hle : (775 / 1000 : ℝ) ≤ Real.sin (Real.pi - u / 2) := le_trans hsin_895 hs
      have hsq := pow_le_pow_left₀ (by norm_num) hle 2
      linarith

private lemma sum_range_sq_exact (N : ℕ) :
    6 * ∑ m ∈ Finset.range (N + 1), (m : ℝ) ^ 2 = (N : ℝ) * ((N : ℝ) + 1) * (2 * (N : ℝ) + 1) := by
  induction N with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

private lemma sum_sq_Icc_ge {a N : ℕ} {x : ℝ} (_hx : 0 ≤ x) (hN : x - 1 ≤ (N : ℝ)) (ha : a ≤ N + 1) :
    x ^ 3 / 3 - x ^ 2 / 2 - (a : ℝ) ^ 3 / 3 ≤ ∑ m ∈ Finset.Icc a N, (m : ℝ) ^ 2 := by
  have hsp : Finset.range (N + 1) = Finset.range a ∪ Finset.Icc a N := by
    ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
  have hdj : Disjoint (Finset.range a) (Finset.Icc a N) := by
    rw [Finset.disjoint_left]; intro k h1 h2; simp only [Finset.mem_range, Finset.mem_Icc] at h1 h2; omega
  have hdiff : ∑ m ∈ Finset.Icc a N, (m : ℝ) ^ 2 =
      (∑ m ∈ Finset.range (N + 1), (m : ℝ) ^ 2) - ∑ m ∈ Finset.range a, (m : ℝ) ^ 2 := by
    rw [hsp, Finset.sum_union hdj, add_sub_cancel_left]
  have htop : x ^ 3 / 3 - x ^ 2 / 2 ≤ ∑ m ∈ Finset.range (N + 1), (m : ℝ) ^ 2 := by
    have h6 := sum_range_sq_exact N
    by_cases hx1 : 1 ≤ x
    · have hN1 : (x - 1) ^ 3 ≤ (N : ℝ) ^ 3 := pow_le_pow_left₀ (by linarith) hN 3
      have hN2 : (x - 1) ^ 2 ≤ (N : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) hN 2
      have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      nlinarith only [h6, hN1, hN2, hN0]
    · have hnn : 0 ≤ ∑ m ∈ Finset.range (N + 1), (m : ℝ) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      nlinarith [sq_nonneg x]
  have hbot : ∑ m ∈ Finset.range a, (m : ℝ) ^ 2 ≤ (a : ℝ) ^ 3 / 3 := by
    cases a with
    | zero => simp
    | succ a' =>
      have h6 := sum_range_sq_exact a'
      have ha0 : (0 : ℝ) ≤ (a' : ℝ) := Nat.cast_nonneg a'
      push_cast; nlinarith only [h6, ha0, sq_nonneg (a' : ℝ)]
  linarith

private noncomputable def abelSum (a : ℕ) (f : ℕ → ℝ) : List (ℕ × ℝ) → ℝ
  | [] => 0
  | [(m, w)] => w * ∑ k ∈ Finset.Icc a m, f k
  | (m1, w1) :: (m2, w2) :: rest =>
      (w1 - w2) * (∑ k ∈ Finset.Icc a m1, f k) + abelSum a f ((m2, w2) :: rest)

private noncomputable def stepFn : List (ℕ × ℝ) → ℕ → ℝ
  | [], _ => 0
  | [(m, w)], k => if k ≤ m then w else 0
  | (m1, w1) :: (m2, w2) :: rest, k =>
      (if k ≤ m1 then w1 - w2 else 0) + stepFn ((m2, w2) :: rest) k

private lemma abelSum_eq_sum_stepFn (a M : ℕ) (f : ℕ → ℝ) :
    ∀ pts : List (ℕ × ℝ), (∀ p ∈ pts, p.1 ≤ M) →
      abelSum a f pts = ∑ k ∈ Finset.Icc a M, stepFn pts k * f k := by
  intro pts
  induction pts with
  | nil => intro _; simp [abelSum, stepFn]
  | cons p rest ih =>
    cases rest with
    | nil =>
      intro hM
      have hp : p.1 ≤ M := hM p (by simp)
      simp only [abelSum, stepFn, Finset.mul_sum]
      have hrew : ∑ k ∈ Finset.Icc a M, (if k ≤ p.1 then p.2 else 0) * f k =
          ∑ k ∈ Finset.Icc a M, if k ≤ p.1 then p.2 * f k else 0 :=
        Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
      rw [hrew, ← Finset.sum_filter]
      congr 1; ext k; simp only [Finset.mem_Icc, Finset.mem_filter]; omega
    | cons p2 rest2 =>
      intro hM
      have hp1 : p.1 ≤ M := hM p (by simp)
      have hih := ih (fun q hq => hM q (List.mem_cons_of_mem p hq))
      simp only [abelSum, stepFn]
      rw [hih]
      have h1 : (p.2 - p2.2) * ∑ k ∈ Finset.Icc a p.1, f k =
          ∑ k ∈ Finset.Icc a M, (if k ≤ p.1 then p.2 - p2.2 else 0) * f k := by
        rw [Finset.mul_sum]
        have hrew : ∑ k ∈ Finset.Icc a M, (if k ≤ p.1 then p.2 - p2.2 else 0) * f k =
            ∑ k ∈ Finset.Icc a M, if k ≤ p.1 then (p.2 - p2.2) * f k else 0 :=
          Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
        rw [hrew, ← Finset.sum_filter]
        congr 1; ext k; simp only [Finset.mem_Icc, Finset.mem_filter]; omega
      rw [h1, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring

private lemma stepFn_le {a M : ℕ} {g : ℕ → ℝ} (hg : ∀ k, 0 ≤ g k) :
    ∀ pts : List (ℕ × ℝ),
      (∀ p ∈ pts, ∀ k ∈ Finset.Icc a p.1, p.2 ≤ g k) →
      pts.IsChain (fun p q => p.1 ≤ q.1) →
      (∀ k ∈ Finset.Icc a M, stepFn pts k ≤ g k) ∧
      (∀ p rest, pts = p :: rest → ∀ k ≤ p.1, stepFn pts k = p.2) := by
  intro pts
  induction pts with
  | nil =>
    intro _ _
    exact ⟨fun k _ => by simp [stepFn, hg k], fun _ _ h => by cases h⟩
  | cons p rest ih =>
    cases rest with
    | nil =>
      intro hbound _
      refine ⟨fun k hk => ?_, fun p' r' heq k hk => ?_⟩
      · simp only [stepFn]
        split_ifs with hkm
        · exact hbound p (by simp) k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, hkm⟩)
        · exact hg k
      · cases heq; simp [stepFn, hk]
    | cons p2 rest2 =>
      intro hbound hch
      have hle12 : p.1 ≤ p2.1 := (List.isChain_cons_cons.mp hch).1
      have hch' : (p2 :: rest2).IsChain (fun x y => x.1 ≤ y.1) := (List.isChain_cons_cons.mp hch).2
      have hih := ih (fun q hq => hbound q (List.mem_cons_of_mem p hq)) hch'
      have hhead : ∀ k ≤ p.1, stepFn (p :: p2 :: rest2) k = p.2 := by
        intro k hk
        simp only [stepFn, if_pos hk]
        rw [hih.2 p2 rest2 rfl k (le_trans hk hle12)]
        ring
      refine ⟨fun k hk => ?_, fun p' r' heq k hk => by cases heq; exact hhead k hk⟩
      by_cases hkm : k ≤ p.1
      · rw [hhead k hkm]
        exact hbound p (by simp) k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, hkm⟩)
      · simp only [stepFn, if_neg hkm, zero_add]
        exact hih.1 k hk

private lemma abelSum_le {a M : ℕ} {g f : ℕ → ℝ} (hg : ∀ k, 0 ≤ g k) (hf : ∀ k, 0 ≤ f k)
    (pts : List (ℕ × ℝ))
    (hM : ∀ p ∈ pts, p.1 ≤ M)
    (hbound : ∀ p ∈ pts, ∀ k ∈ Finset.Icc a p.1, p.2 ≤ g k)
    (hch : pts.IsChain (fun p q => p.1 ≤ q.1)) :
    abelSum a f pts ≤ ∑ k ∈ Finset.Icc a M, g k * f k := by
  rw [abelSum_eq_sum_stepFn a M f pts hM]
  exact Finset.sum_le_sum fun k hk =>
    mul_le_mul_of_nonneg_right ((stepFn_le hg pts hbound hch).1 k hk) (hf k)

private lemma sum_r_pow_sin_sq_ge {a b : ℕ} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (θ : ℝ) :
    (r ^ a / (1 + r ^ (2 * a))) *
      ((1 - r ^ (b + 1 - a)) / (1 - r) -
        (1 + r ^ (b + 1 - a)) / ‖(1 : ℂ) - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖) ≤
    ∑ k ∈ Finset.Icc a b, (2 * r ^ k / (1 + r ^ (2 * k))) * Real.sin ((k : ℝ) * θ / 2) ^ 2 := by
  set q : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  have hq_norm : ‖q‖ = r := by
    dsimp only [q]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have h1mq_ne : (1 : ℂ) - q ≠ 0 := by
    intro h0; have : ‖q‖ = 1 := by rw [← (sub_eq_zero.mp h0), norm_one]
    linarith
  have h1mq_pos : 0 < ‖(1 : ℂ) - q‖ := norm_pos_iff.mpr h1mq_ne
  by_cases hab : b < a
  · have hemp : Finset.Icc a b = ∅ := by ext k; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    have h0 : b + 1 - a = 0 := by omega
    rw [hemp, Finset.sum_empty, h0, pow_zero, sub_self, zero_div, zero_sub]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith [div_pos (by norm_num : (0 : ℝ) < 1 + 1) h1mq_pos])
  · set m : ℕ := b + 1 - a
    have hpull : (1 / (1 + r ^ (2 * a))) * ∑ k ∈ Finset.Icc a b, r ^ k * (1 - Real.cos ((k : ℝ) * θ)) ≤
        ∑ k ∈ Finset.Icc a b, (2 * r ^ k / (1 + r ^ (2 * k))) * Real.sin ((k : ℝ) * θ / 2) ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro k hk; simp only [Finset.mem_Icc] at hk
      have h2sin : 2 * Real.sin ((k : ℝ) * θ / 2) ^ 2 = 1 - Real.cos ((k : ℝ) * θ) := by
        have h1 := Real.cos_two_mul ((k : ℝ) * θ / 2)
        have h2 := Real.sin_sq_add_cos_sq ((k : ℝ) * θ / 2)
        rw [show 2 * ((k : ℝ) * θ / 2) = (k : ℝ) * θ by ring] at h1
        linarith
      have hden : 1 + r ^ (2 * k) ≤ 1 + r ^ (2 * a) := by
        linarith [pow_le_pow_of_le_one hr0.le hr1.le (by omega : 2 * a ≤ 2 * k)]
      have hinv : 1 / (1 + r ^ (2 * a)) ≤ 1 / (1 + r ^ (2 * k)) :=
        one_div_le_one_div_of_le (by positivity) hden
      have hnn : 0 ≤ r ^ k * (1 - Real.cos ((k : ℝ) * θ)) :=
        mul_nonneg (pow_nonneg hr0.le k) (by linarith [Real.cos_le_one ((k : ℝ) * θ)])
      have heq : (2 * r ^ k / (1 + r ^ (2 * k))) * Real.sin ((k : ℝ) * θ / 2) ^ 2 =
          (1 / (1 + r ^ (2 * k))) * (r ^ k * (1 - Real.cos ((k : ℝ) * θ))) := by
        rw [← h2sin]; ring
      rw [heq]; exact mul_le_mul_of_nonneg_right hinv hnn
    have hbij : ∑ k ∈ Finset.Icc a b, r ^ k * (1 - Real.cos ((k : ℝ) * θ)) =
        (∑ i ∈ Finset.range m, r ^ (a + i)) - (∑ i ∈ Finset.range m, r ^ (a + i) * Real.cos (((a + i : ℕ) : ℝ) * θ)) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_bij (fun k _ => k - a)
      · intro k hk; simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega
      · intro k1 hk1 k2 hk2 h; simp only [Finset.mem_Icc] at hk1 hk2; omega
      · intro i hi; simp only [Finset.mem_range] at hi; exact ⟨a + i, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk; simp only [Finset.mem_Icc] at hk
        rw [show a + (k - a) = k by omega]; ring
    have hgeom_r : ∑ i ∈ Finset.range m, r ^ (a + i) = r ^ a * ((1 - r ^ m) / (1 - r)) := by
      have h1 : ∑ i ∈ Finset.range m, r ^ (a + i) = r ^ a * ∑ i ∈ Finset.range m, r ^ i := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => pow_add r a i
      rw [h1, geom_sum_eq hr1.ne]
      congr 1; have : r - 1 ≠ 0 := by linarith
      have : 1 - r ≠ 0 := by linarith
      field_simp; ring
    have hgeom_c : ∑ i ∈ Finset.range m, r ^ (a + i) * Real.cos (((a + i : ℕ) : ℝ) * θ) =
        r ^ a * (Complex.exp (((a : ℕ) : ℂ) * (θ : ℂ) * Complex.I) * ((1 - q ^ m) / (1 - q))).re := by
      have hre_term : ∀ i : ℕ, r ^ (a + i) * Real.cos (((a + i : ℕ) : ℝ) * θ) =
          (((r ^ a : ℝ) : ℂ) * Complex.exp (((a : ℕ) : ℂ) * (θ : ℂ) * Complex.I) * q ^ i).re := by
        intro i
        have hqi : q ^ i = ((r ^ i : ℝ) : ℂ) * Complex.exp (((i : ℕ) : ℂ) * (θ : ℂ) * Complex.I) := by
          dsimp only [q]; rw [mul_pow, Complex.ofReal_pow, ← Complex.exp_nat_mul]; congr 2; ring
        rw [hqi]
        have hmul : ((r ^ a : ℝ) : ℂ) * Complex.exp (((a : ℕ) : ℂ) * (θ : ℂ) * Complex.I) *
            (((r ^ i : ℝ) : ℂ) * Complex.exp (((i : ℕ) : ℂ) * (θ : ℂ) * Complex.I)) =
            ((r ^ (a + i) : ℝ) : ℂ) * Complex.exp (((((a + i : ℕ) : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
          rw [pow_add, Complex.ofReal_mul]
          calc ((r ^ a : ℝ) : ℂ) * Complex.exp (((a : ℕ) : ℂ) * (θ : ℂ) * Complex.I) *
                (((r ^ i : ℝ) : ℂ) * Complex.exp (((i : ℕ) : ℂ) * (θ : ℂ) * Complex.I))
              = ((r ^ a : ℝ) : ℂ) * ((r ^ i : ℝ) : ℂ) *
                (Complex.exp (((a : ℕ) : ℂ) * (θ : ℂ) * Complex.I) *
                  Complex.exp (((i : ℕ) : ℂ) * (θ : ℂ) * Complex.I)) := by ring
            _ = _ := by rw [← Complex.exp_add]; congr 2; push_cast; ring
        rw [hmul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re]
        ring
      simp_rw [hre_term]
      rw [← Complex.re_sum, ← Finset.mul_sum]
      have hq_ne1 : q ≠ 1 := fun h => h1mq_ne (by rw [h, sub_self])
      rw [geom_sum_eq hq_ne1]
      have hdiv_eq : (q ^ m - 1) / (q - 1) = (1 - q ^ m) / (1 - q) := by
        have h1 : q - 1 = -(1 - q) := by ring
        have h2 : q ^ m - 1 = -(1 - q ^ m) := by ring
        rw [h1, h2, neg_div_neg_eq]
      rw [hdiv_eq, mul_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hre_ub : (Complex.exp (((a : ℕ) : ℂ) * (θ : ℂ) * Complex.I) * ((1 - q ^ m) / (1 - q))).re ≤
        (1 + r ^ m) / ‖(1 : ℂ) - q‖ := by
      calc _ ≤ ‖Complex.exp (((a : ℕ) : ℂ) * (θ : ℂ) * Complex.I) * ((1 - q ^ m) / (1 - q))‖ :=
            Complex.re_le_norm _
        _ = ‖Complex.exp ((((a : ℝ) * θ : ℝ) : ℂ) * Complex.I)‖ * (‖(1 : ℂ) - q ^ m‖ / ‖(1 : ℂ) - q‖) := by
            rw [norm_mul, norm_div]; congr 3; push_cast; ring
        _ = ‖(1 : ℂ) - q ^ m‖ / ‖(1 : ℂ) - q‖ := by rw [Complex.norm_exp_ofReal_mul_I, one_mul]
        _ ≤ (1 + r ^ m) / ‖(1 : ℂ) - q‖ := by
            apply div_le_div_of_nonneg_right _ h1mq_pos.le
            calc ‖(1 : ℂ) - q ^ m‖ ≤ ‖(1 : ℂ)‖ + ‖q ^ m‖ := norm_sub_le _ _
              _ = 1 + r ^ m := by rw [norm_one, norm_pow, hq_norm]
    have hsum_ge : r ^ a * ((1 - r ^ m) / (1 - r) - (1 + r ^ m) / ‖(1 : ℂ) - q‖) ≤
        ∑ k ∈ Finset.Icc a b, r ^ k * (1 - Real.cos ((k : ℝ) * θ)) := by
      rw [hbij, hgeom_r, hgeom_c, ← mul_sub]
      exact mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hr0.le a)
    have hfin := mul_le_mul_of_nonneg_left hsum_ge (by positivity : 0 ≤ 1 / (1 + r ^ (2 * a)))
    calc (r ^ a / (1 + r ^ (2 * a))) * ((1 - r ^ m) / (1 - r) - (1 + r ^ m) / ‖(1 : ℂ) - q‖)
        = (1 / (1 + r ^ (2 * a))) * (r ^ a * ((1 - r ^ m) / (1 - r) - (1 + r ^ m) / ‖(1 : ℂ) - q‖)) := by ring
      _ ≤ (1 / (1 + r ^ (2 * a))) * ∑ k ∈ Finset.Icc a b, r ^ k * (1 - Real.cos ((k : ℝ) * θ)) := hfin
      _ ≤ _ := hpull

private lemma norm_one_sub_q_sq (r θ : ℝ) :
    ‖(1 : ℂ) - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ ^ 2 =
      (1 - r) ^ 2 + 4 * r * Real.sin (θ / 2) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  have hre : ((1 : ℂ) - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)).re = 1 - r * Real.cos θ := by
    simp [Complex.exp_ofReal_mul_I_re]
  have him : ((1 : ℂ) - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)).im = -(r * Real.sin θ) := by
    simp [Complex.exp_ofReal_mul_I_im]
  rw [hre, him]
  have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have h1 := Real.cos_two_mul (θ / 2)
    have h2 := Real.sin_sq_add_cos_sq (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h1
    linarith
  have hcs := Real.sin_sq_add_cos_sq θ
  have hid : (1 - r * Real.cos θ) * (1 - r * Real.cos θ) + -(r * Real.sin θ) * -(r * Real.sin θ) =
      (1 - r) ^ 2 + 2 * r * (1 - Real.cos θ) + r ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2 - 1) := by ring
  rw [hid, hcs, sub_self, mul_zero, add_zero, hcos]; ring

private lemma sin_half_ge_of_ge {L ρ θ : ℝ} (hL : 206 / 10 ≤ L) (hρ0 : 0 ≤ ρ) (hρ12 : ρ ≤ 12)
    (hθ_lo : ρ / L ≤ θ) (hθ_hi : θ ≤ Real.pi) :
    (11 / 24 : ℝ) * (ρ / L) ≤ Real.sin (θ / 2) := by
  have hL_pos : 0 < L := by linarith
  set x0 : ℝ := ρ / (2 * L)
  have hx0_nn : 0 ≤ x0 := by positivity
  have hx0_ub : x0 ≤ 12 / (412 / 10) := by
    dsimp only [x0]
    exact div_le_div₀ (by norm_num) hρ12 (by norm_num) (by linarith)
  have hx0_pi : x0 ≤ Real.pi / 2 := by linarith [Real.pi_gt_three]
  have hmono : MonotoneOn Real.sin (Set.Icc 0 (Real.pi / 2)) :=
    Real.strictMonoOn_sin.monotoneOn.mono (Set.Icc_subset_Icc_left (by linarith [Real.pi_pos]))
  have h1 : Real.sin x0 ≤ Real.sin (θ / 2) :=
    hmono ⟨hx0_nn, hx0_pi⟩ ⟨by linarith [div_nonneg hρ0 hL_pos.le], by linarith⟩ (by
      dsimp only [x0]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have h := (div_le_iff₀ hL_pos).mp hθ_lo
      linarith [show θ * (2 * L) = 2 * (θ * L) by ring])
  have h2 := sin_ge_sub_cube_div_six hx0_nn
  have h3 : x0 ^ 2 / 6 ≤ 1 / 12 := by nlinarith [sq_nonneg x0]
  have h4 : (11 / 12 : ℝ) * x0 ≤ x0 - x0 ^ 3 / 6 := by nlinarith [hx0_nn, h3]
  have h5 : (11 / 24 : ℝ) * (ρ / L) = (11 / 12 : ℝ) * x0 := by dsimp only [x0]; ring
  linarith

-- =========================================================================
-- Section 4G.3: Exponential, Logarithm, and Peak Monotonicity Helpers
-- =========================================================================

private lemma exp_ge_quad {t : ℝ} (ht : 0 ≤ t) : 1 + t + t ^ 2 / 2 ≤ Real.exp t := by
  have hmono : MonotoneOn (fun y : ℝ => Real.exp y - (1 + y + y ^ 2 / 2)) (Set.Icc 0 t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
    · exact (Real.continuous_exp.sub ((continuous_const.add continuous_id).add ((continuous_pow 2).div_const 2))).continuousOn
    · intro y _
      exact ((Real.hasDerivAt_exp y).sub (((hasDerivAt_const y 1).add (hasDerivAt_id y)).add
        ((hasDerivAt_pow 2 y).div_const 2))).differentiableAt.differentiableWithinAt
    · intro y _
      have hd : HasDerivAt (fun z : ℝ => Real.exp z - (1 + z + z ^ 2 / 2)) (Real.exp y - (1 + y)) y :=
        ((Real.hasDerivAt_exp y).sub (((hasDerivAt_const y 1).add (hasDerivAt_id y)).add
          ((hasDerivAt_pow 2 y).div_const 2))).congr_deriv (by ring)
      rw [hd.deriv]; linarith [Real.add_one_le_exp y]
  have h := hmono ⟨le_refl 0, ht⟩ ⟨ht, le_refl t⟩ ht
  simp only [Real.exp_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div, sub_self] at h
  linarith

private lemma exp_ge_cubic {t : ℝ} (ht : 0 ≤ t) : 1 + t + t ^ 2 / 2 + t ^ 3 / 6 ≤ Real.exp t := by
  have hmono : MonotoneOn (fun y : ℝ => Real.exp y - (1 + y + y ^ 2 / 2 + y ^ 3 / 6)) (Set.Icc 0 t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
    · exact (Real.continuous_exp.sub (((continuous_const.add continuous_id).add ((continuous_pow 2).div_const 2)).add
        ((continuous_pow 3).div_const 6))).continuousOn
    · intro y _
      exact ((Real.hasDerivAt_exp y).sub ((((hasDerivAt_const y 1).add (hasDerivAt_id y)).add
        ((hasDerivAt_pow 2 y).div_const 2)).add ((hasDerivAt_pow 3 y).div_const 6))).differentiableAt.differentiableWithinAt
    · intro y hy
      have hd : HasDerivAt (fun z : ℝ => Real.exp z - (1 + z + z ^ 2 / 2 + z ^ 3 / 6))
          (Real.exp y - (1 + y + y ^ 2 / 2)) y :=
        ((Real.hasDerivAt_exp y).sub ((((hasDerivAt_const y 1).add (hasDerivAt_id y)).add
          ((hasDerivAt_pow 2 y).div_const 2)).add ((hasDerivAt_pow 3 y).div_const 6))).congr_deriv (by ring)
      rw [hd.deriv]; linarith [exp_ge_quad (interior_subset hy).1]
  have h := hmono ⟨le_refl 0, ht⟩ ⟨ht, le_refl t⟩ ht
  simp only [Real.exp_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div, sub_self] at h
  linarith

private lemma exp_neg_le_quad {t : ℝ} (ht : 0 ≤ t) : Real.exp (-t) ≤ 1 - t + t ^ 2 / 2 := by
  have hmono : MonotoneOn (fun y : ℝ => 1 - y + y ^ 2 / 2 - Real.exp (-y)) (Set.Icc 0 t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
    · exact (((continuous_const.sub continuous_id).add ((continuous_pow 2).div_const 2)).sub
        (Real.continuous_exp.comp continuous_neg)).continuousOn
    · intro y _
      exact ((((hasDerivAt_const y 1).sub (hasDerivAt_id y)).add ((hasDerivAt_pow 2 y).div_const 2)).sub
        ((Real.hasDerivAt_exp (-y)).comp y (hasDerivAt_neg y))).differentiableAt.differentiableWithinAt
    · intro y _
      have hd : HasDerivAt (fun z : ℝ => 1 - z + z ^ 2 / 2 - Real.exp (-z)) (Real.exp (-y) - (1 - y)) y :=
        ((((hasDerivAt_const y 1).sub (hasDerivAt_id y)).add ((hasDerivAt_pow 2 y).div_const 2)).sub
          ((Real.hasDerivAt_exp (-y)).comp y (hasDerivAt_neg y))).congr_deriv (by ring)
      rw [hd.deriv]; linarith [Real.add_one_le_exp (-y)]
  have h := hmono ⟨le_refl 0, ht⟩ ⟨ht, le_refl t⟩ ht
  simp only [sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, add_zero,
    neg_zero, Real.exp_zero, sub_self] at h
  linarith

private lemma exp_neg_ge_cubic {t : ℝ} (ht : 0 ≤ t) : 1 - t + t ^ 2 / 2 - t ^ 3 / 6 ≤ Real.exp (-t) := by
  have hmono : MonotoneOn (fun y : ℝ => Real.exp (-y) - (1 - y + y ^ 2 / 2 - y ^ 3 / 6)) (Set.Icc 0 t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
    · exact ((Real.continuous_exp.comp continuous_neg).sub (((continuous_const.sub continuous_id).add
        ((continuous_pow 2).div_const 2)).sub ((continuous_pow 3).div_const 6))).continuousOn
    · intro y _
      exact (((Real.hasDerivAt_exp (-y)).comp y (hasDerivAt_neg y)).sub ((((hasDerivAt_const y 1).sub
        (hasDerivAt_id y)).add ((hasDerivAt_pow 2 y).div_const 2)).sub
        ((hasDerivAt_pow 3 y).div_const 6))).differentiableAt.differentiableWithinAt
    · intro y hy
      have hd : HasDerivAt (fun z : ℝ => Real.exp (-z) - (1 - z + z ^ 2 / 2 - z ^ 3 / 6))
          ((1 - y + y ^ 2 / 2) - Real.exp (-y)) y :=
        (((Real.hasDerivAt_exp (-y)).comp y (hasDerivAt_neg y)).sub ((((hasDerivAt_const y 1).sub
          (hasDerivAt_id y)).add ((hasDerivAt_pow 2 y).div_const 2)).sub
          ((hasDerivAt_pow 3 y).div_const 6))).congr_deriv (by ring)
      rw [hd.deriv]; linarith [exp_neg_le_quad (interior_subset hy).1]
  have h := hmono ⟨le_refl 0, ht⟩ ⟨ht, le_refl t⟩ ht
  simp only [neg_zero, Real.exp_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div, add_zero, sub_self] at h
  linarith

private lemma one_sub_exp_div_anti {z1 z2 : ℝ} (hz1 : 0 < z1) (h12 : z1 ≤ z2) :
    (1 - Real.exp (-z2)) / z2 ≤ (1 - Real.exp (-z1)) / z1 := by
  have hanti : AntitoneOn (fun z : ℝ => (1 - Real.exp (-z)) / z) (Set.Icc z1 z2) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc z1 z2)
    · exact ((continuous_const.sub (Real.continuous_exp.comp continuous_neg)).continuousOn).div
        continuousOn_id (fun y hy => (lt_of_lt_of_le hz1 hy.1).ne')
    · intro y hy
      have hy_pos : 0 < y := lt_of_lt_of_le hz1 (interior_subset hy).1
      exact (((hasDerivAt_const y 1).sub ((Real.hasDerivAt_exp (-y)).comp y (hasDerivAt_neg y))).div
        (hasDerivAt_id y) hy_pos.ne').differentiableAt.differentiableWithinAt
    · intro y hy
      have hy_pos : 0 < y := lt_of_lt_of_le hz1 (interior_subset hy).1
      have hd : HasDerivAt (fun z : ℝ => (1 - Real.exp (-z)) / z)
          (((1 + y) * Real.exp (-y) - 1) / y ^ 2) y :=
        (((hasDerivAt_const y 1).sub ((Real.hasDerivAt_exp (-y)).comp y (hasDerivAt_neg y))).div
          (hasDerivAt_id y) hy_pos.ne').congr_deriv (by simp only [Pi.sub_apply, Function.comp_apply, id_eq]; ring)
      rw [hd.deriv]
      apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg y)
      have h1 := Real.add_one_le_exp y
      have hm := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-y)).le
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hm
      linarith
  exact hanti ⟨le_refl z1, h12⟩ ⟨h12, le_refl z2⟩ h12

private lemma one_sub_exp_beta_div_mono {β z1 z2 : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hz1 : 0 < z1) (h12 : z1 ≤ z2) :
    (1 - Real.exp (-(β * z1))) / (1 - Real.exp (-z1)) ≤
    (1 - Real.exp (-(β * z2))) / (1 - Real.exp (-z2)) := by
  have hmono : MonotoneOn (fun z : ℝ => (1 - Real.exp (-(β * z))) / (1 - Real.exp (-z))) (Set.Icc z1 z2) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc z1 z2)
    · apply ContinuousOn.div
      · exact (continuous_const.sub (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg)).continuousOn
      · exact (continuous_const.sub (Real.continuous_exp.comp continuous_neg)).continuousOn
      · intro y hy
        have : Real.exp (-y) < 1 := Real.exp_lt_one_iff.mpr (by linarith [lt_of_lt_of_le hz1 hy.1])
        linarith
    · intro y hy
      have hy_pos : 0 < y := lt_of_lt_of_le hz1 (interior_subset hy).1
      have hden : 1 - Real.exp (-y) ≠ 0 := by linarith [Real.exp_lt_one_iff.mpr (by linarith : -y < 0)]
      have dn := (hasDerivAt_const y 1).sub ((Real.hasDerivAt_exp (-(β * y))).comp y (((hasDerivAt_id y).const_mul β).neg))
      have dd := (hasDerivAt_const y 1).sub ((Real.hasDerivAt_exp (-y)).comp y (hasDerivAt_neg y))
      exact (dn.div dd hden).differentiableAt.differentiableWithinAt
    · intro y hy
      have hy_pos : 0 < y := lt_of_lt_of_le hz1 (interior_subset hy).1
      have hden : 1 - Real.exp (-y) ≠ 0 := by linarith [Real.exp_lt_one_iff.mpr (by linarith : -y < 0)]
      have dn := (hasDerivAt_const y 1).sub ((Real.hasDerivAt_exp (-(β * y))).comp y (((hasDerivAt_id y).const_mul β).neg))
      have dd := (hasDerivAt_const y 1).sub ((Real.hasDerivAt_exp (-y)).comp y (hasDerivAt_neg y))
      have hd : HasDerivAt (fun z : ℝ => (1 - Real.exp (-(β * z))) / (1 - Real.exp (-z)))
          ((Real.exp (-(β * y)) * Real.exp (-y) * (β * (Real.exp y - 1) - (Real.exp (β * y) - 1))) /
            (1 - Real.exp (-y)) ^ 2) y := by
        refine (dn.div dd hden).congr_deriv ?_
        congr 1
        have h1 : Real.exp (-(β * y)) * Real.exp (-y) * (β * (Real.exp y - 1)) =
            β * Real.exp (-(β * y)) * (1 - Real.exp (-y)) := by
          have : Real.exp (-y) * Real.exp y = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
          calc Real.exp (-(β * y)) * Real.exp (-y) * (β * (Real.exp y - 1))
              = β * Real.exp (-(β * y)) * (Real.exp (-y) * Real.exp y - Real.exp (-y)) := by ring
            _ = _ := by rw [this]
        have h2 : Real.exp (-(β * y)) * Real.exp (-y) * (Real.exp (β * y) - 1) =
            (1 - Real.exp (-(β * y))) * Real.exp (-y) := by
          have : Real.exp (-(β * y)) * Real.exp (β * y) = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
          calc Real.exp (-(β * y)) * Real.exp (-y) * (Real.exp (β * y) - 1)
              = (Real.exp (-(β * y)) * Real.exp (β * y) - Real.exp (-(β * y))) * Real.exp (-y) := by ring
            _ = _ := by rw [this]
        conv_rhs => rw [mul_sub, h1, h2]
        simp only [Pi.sub_apply, Function.comp_apply, Pi.neg_apply, id_eq]
        ring
      rw [hd.deriv]
      apply div_nonneg _ (sq_nonneg _)
      apply mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
      have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ y)
        (by linarith : 0 ≤ 1 - β) hβ0 (by ring : (1 - β) + β = 1)
      simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
      linarith
  exact hmono ⟨le_refl z1, h12⟩ ⟨h12, le_refl z2⟩ h12

private lemma one_sub_exp_beta_ge {β z : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    β * (1 - Real.exp (-z)) ≤ 1 - Real.exp (-(β * z)) := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-z))
    (by linarith : 0 ≤ 1 - β) hβ0 (by ring : (1 - β) + β = 1)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one, mul_neg] at hconv
  linarith

-- =========================================================================
-- Section 4G.4: Integer Arithmetic Soundness & Exact `nlog` / Peak Bounds
-- =========================================================================

private lemma nat_div_le_real (a b : ℕ) : ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) :=
  Nat.cast_div_le

private lemma real_le_ceil_div (a b : ℕ) (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (((a + b - 1) / b : ℕ) : ℝ) := by
  have hnat : a ≤ ((a + b - 1) / b) * b := by
    have h1 := Nat.div_add_mod (a + b - 1) b
    have h2 := Nat.mod_lt (a + b - 1) hb
    rw [mul_comm] at h1; omega
  have hr : (a : ℝ) ≤ (((a + b - 1) / b : ℕ) : ℝ) * (b : ℝ) := by exact_mod_cast hnat
  exact (div_le_iff₀ (by positivity : (0 : ℝ) < (b : ℝ))).mpr hr

private def isqrtFloorGo (n lo hi : ℕ) : ℕ → ℕ
  | 0 => lo
  | fuel + 1 =>
      if hi ≤ lo + 1 then lo
      else
        let mid := (lo + hi) / 2
        if mid * mid ≤ n then isqrtFloorGo n mid hi fuel
        else isqrtFloorGo n lo mid fuel

private def isqrtFloor (n : ℕ) : ℕ :=
  let hi := if n < 1048576 then 1024 else if n < 16777216 then 4096
            else if n < 268435456 then 16384 else if n < 17179869184 then 131072
            else if n < 17592186044416 then 4194304 else 1099511627776
  isqrtFloorGo n 0 hi 42

private lemma isqrtFloorGo_sq_le (n : ℕ) :
    ∀ (fuel lo hi : ℕ), lo * lo ≤ n → isqrtFloorGo n lo hi fuel * isqrtFloorGo n lo hi fuel ≤ n
  | 0, _, _, hlo => hlo
  | fuel + 1, lo, hi, hlo => by
      unfold isqrtFloorGo; dsimp only
      split_ifs with hstop hmid
      · exact hlo
      · exact isqrtFloorGo_sq_le n fuel ((lo + hi) / 2) hi hmid
      · exact isqrtFloorGo_sq_le n fuel lo ((lo + hi) / 2) hlo

private lemma isqrtFloor_sq_le (n : ℕ) : isqrtFloor n * isqrtFloor n ≤ n :=
  isqrtFloorGo_sq_le n 42 0 _ (by omega)

private def isqrtCeilGo (n lo hi : ℕ) : ℕ → ℕ
  | 0 => hi
  | fuel + 1 =>
      if hi ≤ lo + 1 then hi
      else
        let mid := (lo + hi) / 2
        if n ≤ mid * mid then isqrtCeilGo n lo mid fuel
        else isqrtCeilGo n mid hi fuel

private def isqrtCeil (n : ℕ) : ℕ :=
  if n == 0 then 0
  else
    let hi := if n ≤ 268435456 then 16384 else if n ≤ 17592186044416 then 4194304
              else if n ≤ 1208925819614629174706176 then 1099511627776 else n
    isqrtCeilGo n 0 hi 42

private lemma le_isqrtCeilGo_sq (n : ℕ) :
    ∀ (fuel lo hi : ℕ), n ≤ hi * hi → n ≤ isqrtCeilGo n lo hi fuel * isqrtCeilGo n lo hi fuel
  | 0, _, _, hhi => hhi
  | fuel + 1, lo, hi, hhi => by
      unfold isqrtCeilGo; dsimp only
      split_ifs with hstop hmid
      · exact hhi
      · exact le_isqrtCeilGo_sq n fuel lo ((lo + hi) / 2) hmid
      · exact le_isqrtCeilGo_sq n fuel ((lo + hi) / 2) hi hhi

private lemma le_isqrtCeil_sq (n : ℕ) : n ≤ isqrtCeil n * isqrtCeil n := by
  unfold isqrtCeil; dsimp only
  by_cases h0 : n = 0
  · subst h0; simp
  · rw [if_neg (by simp [h0])]
    apply le_isqrtCeilGo_sq
    split_ifs
    · omega
    · omega
    · omega
    · exact Nat.le_mul_self n

private lemma sqrt_le_isqrtCeil (n : ℕ) {x : ℝ} (_hx : 0 ≤ x) (h : x ≤ (n : ℝ)) :
    Real.sqrt x ≤ (isqrtCeil n : ℝ) := by
  rw [Real.sqrt_le_iff]
  refine ⟨Nat.cast_nonneg _, le_trans h ?_⟩
  have hr : (n : ℝ) ≤ (isqrtCeil n : ℝ) * (isqrtCeil n : ℝ) := by exact_mod_cast le_isqrtCeil_sq n
  linarith [sq (isqrtCeil n : ℝ)]

private def sqFloor (b : ℕ) : ℕ := (b * b) / 10000

private lemma sqFloor_le (b : ℕ) : ((sqFloor b : ℕ) : ℝ) / 10000 ≤ ((b : ℝ) / 10000) ^ 2 := by
  unfold sqFloor
  have h1 : (((b * b) / 10000 : ℕ) : ℝ) ≤ ((b * b : ℕ) : ℝ) / 10000 := nat_div_le_real (b * b) 10000
  push_cast at h1
  calc (((b * b) / 10000 : ℕ) : ℝ) / 10000 ≤ ((b : ℝ) * (b : ℝ) / 10000) / 10000 := by linarith
    _ = ((b : ℝ) / 10000) ^ 2 := by ring

private def expPosLb (a : ℕ) : ℕ :=
  let t := a / 16
  let b0 := 10000 + t + (t * t) / 20000
  sqFloor (sqFloor (sqFloor (sqFloor b0)))

private lemma expPosLb_pos (a : ℕ) : 0 < expPosLb a := by
  unfold expPosLb; dsimp only
  have hsq : ∀ b : ℕ, 10000 ≤ b → 10000 ≤ sqFloor b := fun b hb => by
    unfold sqFloor; exact (Nat.le_div_iff_mul_le (by norm_num)).mpr (by nlinarith)
  have hb0 : 10000 ≤ 10000 + a / 16 + (a / 16) * (a / 16) / 20000 := by omega
  have h4 := hsq _ (hsq _ (hsq _ (hsq _ hb0)))
  omega

private lemma expPosLb_sound (a : ℕ) : ((expPosLb a : ℕ) : ℝ) / 10000 ≤ Real.exp ((a : ℝ) / 10000) := by
  unfold expPosLb; dsimp only
  set t := a / 16
  set b0 := 10000 + t + (t * t) / 20000
  have hb0 : (b0 : ℝ) / 10000 ≤ Real.exp ((t : ℝ) / 10000) := by
    have hq : (((t * t) / 20000 : ℕ) : ℝ) ≤ ((t * t : ℕ) : ℝ) / 20000 := nat_div_le_real (t * t) 20000
    push_cast at hq
    have h1 : (b0 : ℝ) / 10000 ≤ 1 + (t : ℝ) / 10000 + ((t : ℝ) / 10000) ^ 2 / 2 := by
      dsimp only [b0]; push_cast; linarith
    exact le_trans h1 (exp_ge_quad (by positivity))
  have hstep : ∀ x u : ℝ, 0 ≤ x → x ≤ Real.exp u → x ^ 2 ≤ Real.exp (2 * u) := fun x u hx h => by
    calc x ^ 2 ≤ (Real.exp u) ^ 2 := pow_le_pow_left₀ hx h 2
      _ = Real.exp (2 * u) := by rw [← Real.exp_nat_mul]; norm_num
  have h1 : ((sqFloor b0 : ℕ) : ℝ) / 10000 ≤ Real.exp (2 * ((t : ℝ) / 10000)) :=
    le_trans (sqFloor_le b0) (hstep _ _ (by positivity) hb0)
  have h2 : ((sqFloor (sqFloor b0) : ℕ) : ℝ) / 10000 ≤ Real.exp (2 * (2 * ((t : ℝ) / 10000))) :=
    le_trans (sqFloor_le _) (hstep _ _ (by positivity) h1)
  have h3 : ((sqFloor (sqFloor (sqFloor b0)) : ℕ) : ℝ) / 10000 ≤ Real.exp (2 * (2 * (2 * ((t : ℝ) / 10000)))) :=
    le_trans (sqFloor_le _) (hstep _ _ (by positivity) h2)
  have h4 : ((sqFloor (sqFloor (sqFloor (sqFloor b0))) : ℕ) : ℝ) / 10000 ≤ Real.exp (16 * ((t : ℝ) / 10000)) := by
    have := le_trans (sqFloor_le _) (hstep _ _ (by positivity) h3)
    simpa [show 2 * (2 * (2 * (2 * ((t : ℝ) / 10000)))) = 16 * ((t : ℝ) / 10000) by ring] using this
  have hta : 16 * ((t : ℝ) / 10000) ≤ (a : ℝ) / 10000 := by
    have : 16 * t ≤ a := Nat.mul_div_le a 16
    have hr : (16 : ℝ) * (t : ℝ) ≤ (a : ℝ) := by exact_mod_cast this
    linarith
  exact le_trans h4 (Real.exp_le_exp.mpr hta)

private def expNegUb (a : ℕ) : ℕ :=
  let e := expPosLb a
  (100000000 + e - 1) / e

private lemma expNegUb_sound (a : ℕ) : Real.exp (-((a : ℝ) / 10000)) ≤ ((expNegUb a : ℕ) : ℝ) / 10000 := by
  unfold expNegUb; dsimp only
  set e := expPosLb a
  have he_pos : (0 : ℝ) < (e : ℝ) := by exact_mod_cast expPosLb_pos a
  have h1 : Real.exp (-((a : ℝ) / 10000)) ≤ 10000 / (e : ℝ) := by
    rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos _) he_pos]
    have := expPosLb_sound a; linarith
  have h2 := real_le_ceil_div 100000000 e (expPosLb_pos a)
  push_cast at h2
  have h3 : (10000 : ℝ) / (e : ℝ) = ((100000000 : ℝ) / (e : ℝ)) / 10000 := by ring
  linarith

private def expNegLb (a : ℕ) : ℕ :=
  let t := (a + 31) / 32
  if 10000 ≤ t then 0
  else
    let b0 := 10000 - t
    sqFloor (sqFloor (sqFloor (sqFloor (sqFloor b0))))

private lemma expNegLb_sound (a : ℕ) : ((expNegLb a : ℕ) : ℝ) / 10000 ≤ Real.exp (-((a : ℝ) / 10000)) := by
  unfold expNegLb; dsimp only
  set t := (a + 31) / 32
  split_ifs with ht
  · simp only [Nat.cast_zero, zero_div]; exact (Real.exp_pos _).le
  · set b0 := 10000 - t
    have hb0 : (b0 : ℝ) / 10000 ≤ Real.exp (-((t : ℝ) / 10000)) := by
      have hcast : (b0 : ℝ) = 10000 - (t : ℝ) := by dsimp only [b0]; rw [Nat.cast_sub (by omega)]; norm_num
      rw [hcast]; linarith [Real.add_one_le_exp (-((t : ℝ) / 10000))]
    have hstep : ∀ x u : ℝ, 0 ≤ x → x ≤ Real.exp u → x ^ 2 ≤ Real.exp (2 * u) := fun x u hx h => by
      calc x ^ 2 ≤ (Real.exp u) ^ 2 := pow_le_pow_left₀ hx h 2
        _ = Real.exp (2 * u) := by rw [← Real.exp_nat_mul]; norm_num
    have h1 := le_trans (sqFloor_le b0) (hstep _ _ (by positivity) hb0)
    have h2 := le_trans (sqFloor_le _) (hstep _ _ (by positivity) h1)
    have h3 := le_trans (sqFloor_le _) (hstep _ _ (by positivity) h2)
    have h4 := le_trans (sqFloor_le _) (hstep _ _ (by positivity) h3)
    have h5 := le_trans (sqFloor_le _) (hstep _ _ (by positivity) h4)
    have h32 : a ≤ 32 * t := by
      have h1 := Nat.div_add_mod (a + 31) 32
      have h2 := Nat.mod_lt (a + 31) (by norm_num : 0 < 32)
      omega
    have hr32 : (a : ℝ) ≤ 32 * (t : ℝ) := by exact_mod_cast h32
    exact le_trans h5 (Real.exp_le_exp.mpr (by linarith))

-- High-precision 6-squaring (`M = 10^8`) certificate for all 18 `nlog` bounds + `exp(1/2), exp(3/2)`
private def sqFloor8 (b : ℕ) : ℕ := (b * b) / 100000000

private lemma sqFloor8_le (b : ℕ) : ((sqFloor8 b : ℕ) : ℝ) / 100000000 ≤ ((b : ℝ) / 100000000) ^ 2 := by
  unfold sqFloor8
  have h1 := nat_div_le_real (b * b) 100000000
  push_cast at h1
  calc (((b * b) / 100000000 : ℕ) : ℝ) / 100000000 ≤ ((b : ℝ) * (b : ℝ) / 100000000) / 100000000 := by linarith
    _ = ((b : ℝ) / 100000000) ^ 2 := by ring

private def expPosLb64 (a : ℕ) : ℕ :=
  let t := (a * 10000) / 64
  let b0 := 100000000 + t + (t * t) / 200000000 + (t * t * t) / 60000000000000000
  sqFloor8 (sqFloor8 (sqFloor8 (sqFloor8 (sqFloor8 (sqFloor8 b0)))))

private lemma expPosLb64_sound (a : ℕ) : ((expPosLb64 a : ℕ) : ℝ) / 100000000 ≤ Real.exp ((a : ℝ) / 10000) := by
  unfold expPosLb64; dsimp only
  set t := (a * 10000) / 64
  set b0 := 100000000 + t + (t * t) / 200000000 + (t * t * t) / 60000000000000000
  have hb0 : (b0 : ℝ) / 100000000 ≤ Real.exp ((t : ℝ) / 100000000) := by
    have hq2 := nat_div_le_real (t * t) 200000000
    have hq3 := nat_div_le_real (t * t * t) 60000000000000000
    push_cast at hq2 hq3
    have h1 : (b0 : ℝ) / 100000000 ≤ 1 + (t : ℝ) / 100000000 + ((t : ℝ) / 100000000) ^ 2 / 2 + ((t : ℝ) / 100000000) ^ 3 / 6 := by
      dsimp only [b0]; push_cast; linarith
    exact le_trans h1 (exp_ge_cubic (by positivity))
  have hstep : ∀ x u : ℝ, 0 ≤ x → x ≤ Real.exp u → x ^ 2 ≤ Real.exp (2 * u) := fun x u hx h => by
    calc x ^ 2 ≤ (Real.exp u) ^ 2 := pow_le_pow_left₀ hx h 2
      _ = Real.exp (2 * u) := by rw [← Real.exp_nat_mul]; norm_num
  have h1 := le_trans (sqFloor8_le b0) (hstep _ _ (by positivity) hb0)
  have h2 := le_trans (sqFloor8_le _) (hstep _ _ (by positivity) h1)
  have h3 := le_trans (sqFloor8_le _) (hstep _ _ (by positivity) h2)
  have h4 := le_trans (sqFloor8_le _) (hstep _ _ (by positivity) h3)
  have h5 := le_trans (sqFloor8_le _) (hstep _ _ (by positivity) h4)
  have h6 := le_trans (sqFloor8_le _) (hstep _ _ (by positivity) h5)
  have hta : 64 * t ≤ a * 10000 := Nat.mul_div_le (a * 10000) 64
  have hr : (64 : ℝ) * (t : ℝ) ≤ (a : ℝ) * 10000 := by exact_mod_cast hta
  exact le_trans h6 (Real.exp_le_exp.mpr (by linarith))

private def expNegLb64 (a : ℕ) : ℕ :=
  let t := (a * 10000 + 63) / 64
  let c3 := (t * t * t + 59999999999999999) / 60000000000000000
  let pos := 100000000 + (t * t) / 200000000
  if pos ≤ t + c3 then 0
  else
    let b0 := pos - (t + c3)
    sqFloor8 (sqFloor8 (sqFloor8 (sqFloor8 (sqFloor8 (sqFloor8 b0)))))

private lemma expNegLb64_sound (a : ℕ) : ((expNegLb64 a : ℕ) : ℝ) / 100000000 ≤ Real.exp (-((a : ℝ) / 10000)) := by
  unfold expNegLb64; dsimp only
  set t := (a * 10000 + 63) / 64
  set c3 := (t * t * t + 59999999999999999) / 60000000000000000
  set pos := 100000000 + (t * t) / 200000000
  split_ifs with hle
  · simp only [Nat.cast_zero, zero_div]; exact (Real.exp_pos _).le
  · set b0 := pos - (t + c3)
    have hb0 : (b0 : ℝ) / 100000000 ≤ Real.exp (-((t : ℝ) / 100000000)) := by
      have hcast : (b0 : ℝ) = (pos : ℝ) - ((t : ℝ) + (c3 : ℝ)) := by
        dsimp only [b0]; rw [Nat.cast_sub (by omega : t + c3 ≤ pos), Nat.cast_add t c3]
      have hq2 := nat_div_le_real (t * t) 200000000
      have hq3 := real_le_ceil_div (t * t * t) 60000000000000000 (by norm_num)
      push_cast at hq2 hq3
      have hpos_le : (pos : ℝ) ≤ 100000000 + ((t : ℝ) * (t : ℝ)) / 200000000 := by
        dsimp only [pos]; push_cast; linarith only [hq2]
      have hc3_ge : ((t : ℝ) * (t : ℝ) * (t : ℝ)) / 60000000000000000 ≤ (c3 : ℝ) := by
        dsimp only [c3]; exact hq3
      have h1 : (b0 : ℝ) / 100000000 ≤ 1 - (t : ℝ) / 100000000 + ((t : ℝ) / 100000000) ^ 2 / 2 - ((t : ℝ) / 100000000) ^ 3 / 6 := by
        rw [hcast]
        have halg : (100000000 + ((t : ℝ) * (t : ℝ)) / 200000000 - ((t : ℝ) + ((t : ℝ) * (t : ℝ) * (t : ℝ)) / 60000000000000000)) / 100000000 =
            1 - (t : ℝ) / 100000000 + ((t : ℝ) / 100000000) ^ 2 / 2 - ((t : ℝ) / 100000000) ^ 3 / 6 := by ring
        linarith only [hpos_le, hc3_ge, halg]
      exact le_trans h1 (exp_neg_ge_cubic (by positivity))
    have hstep : ∀ x u : ℝ, 0 ≤ x → x ≤ Real.exp u → x ^ 2 ≤ Real.exp (2 * u) := fun x u hx h => by
      calc x ^ 2 ≤ (Real.exp u) ^ 2 := pow_le_pow_left₀ hx h 2
        _ = Real.exp (2 * u) := by rw [← Real.exp_nat_mul]; norm_num
    have h1 := le_trans (sqFloor8_le b0) (hstep _ _ (by positivity) hb0)
    have h2 := le_trans (sqFloor8_le _) (hstep _ _ (by positivity) h1)
    have h3 := le_trans (sqFloor8_le _) (hstep _ _ (by positivity) h2)
    have h4 := le_trans (sqFloor8_le _) (hstep _ _ (by positivity) h3)
    have h5 := le_trans (sqFloor8_le _) (hstep _ _ (by positivity) h4)
    have h6 := le_trans (sqFloor8_le _) (hstep _ _ (by positivity) h5)
    have hta : a * 10000 ≤ 64 * t := by
      have h1 := Nat.div_add_mod (a * 10000 + 63) 64
      have h2 := Nat.mod_lt (a * 10000 + 63) (by norm_num : 0 < 64)
      omega
    have hr : (a : ℝ) * 10000 ≤ (64 : ℝ) * (t : ℝ) := by exact_mod_cast hta
    exact le_trans h6 (Real.exp_le_exp.mpr (by linarith))

private lemma neg_log_ge_of_cert {p q a : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hcert : p * 100000000 ≤ q * expNegLb64 a) :
    (a : ℝ) / 10000 ≤ -Real.log ((p : ℝ) / (q : ℝ)) := by
  have hp_r : (0 : ℝ) < (p : ℝ) := by positivity
  have hq_r : (0 : ℝ) < (q : ℝ) := by positivity
  have hr : (p : ℝ) * 100000000 ≤ (q : ℝ) * ((expNegLb64 a : ℕ) : ℝ) := by exact_mod_cast hcert
  have hdiv : (p : ℝ) / (q : ℝ) ≤ ((expNegLb64 a : ℕ) : ℝ) / 100000000 := by
    rw [div_le_div_iff₀ hq_r (by norm_num)]; linarith
  have hexp : (p : ℝ) / (q : ℝ) ≤ Real.exp (-((a : ℝ) / 10000)) := le_trans hdiv (expNegLb64_sound a)
  have hlog := Real.log_le_log (div_pos hp_r hq_r) hexp
  rw [Real.log_exp] at hlog; linarith

private lemma neg_log_le_of_cert {p q b : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hcert : q * 100000000 ≤ p * expPosLb64 b) :
    -Real.log ((p : ℝ) / (q : ℝ)) ≤ (b : ℝ) / 10000 := by
  have hp_r : (0 : ℝ) < (p : ℝ) := by positivity
  have hq_r : (0 : ℝ) < (q : ℝ) := by positivity
  have hr : (q : ℝ) * 100000000 ≤ (p : ℝ) * ((expPosLb64 b : ℕ) : ℝ) := by exact_mod_cast hcert
  have hdiv : (q : ℝ) / (p : ℝ) ≤ ((expPosLb64 b : ℕ) : ℝ) / 100000000 := by
    rw [div_le_div_iff₀ hp_r (by norm_num)]; linarith
  have hexp : (q : ℝ) / (p : ℝ) ≤ Real.exp ((b : ℝ) / 10000) := le_trans hdiv (expPosLb64_sound b)
  have hlog := Real.log_le_log (div_pos hq_r hp_r) hexp
  rw [Real.log_exp, Real.log_div hq_r.ne' hp_r.ne'] at hlog
  rw [Real.log_div hp_r.ne' hq_r.ne']; linarith

private lemma exp_half_ge : (16487 / 10000 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by
  have hcert : 164870000 ≤ expPosLb64 5000 := by decide
  have hr : (164870000 : ℝ) ≤ ((expPosLb64 5000 : ℕ) : ℝ) := by exact_mod_cast hcert
  have hs := expPosLb64_sound 5000
  push_cast at hs
  rw [show (5000 : ℝ) / 10000 = 1 / 2 by norm_num] at hs
  linarith

private lemma exp_three_halves_ge : (44816 / 10000 : ℝ) ≤ Real.exp (3 / 2 : ℝ) := by
  have hcert : 448160000 ≤ expPosLb64 15000 := by decide
  have hr : (448160000 : ℝ) ≤ ((expPosLb64 15000 : ℕ) : ℝ) := by exact_mod_cast hcert
  have hs := expPosLb64_sound 15000
  push_cast at hs
  rw [show (15000 : ℝ) / 10000 = 3 / 2 by norm_num] at hs
  linarith

private lemma sqrt_mul_exp_peak_le {L L_lo L_hi c : ℝ} (hL_lo : 0 < L_lo) (h1 : L_lo ≤ L) (h2 : L ≤ L_hi)
    (hc : 0 ≤ c) :
    Real.sqrt L * Real.exp (-(c * L)) ≤
      if 1 / 2 ≤ c * L_lo then Real.sqrt L_lo / Real.exp (c * L_lo)
      else if c * L_hi ≤ 1 / 2 then Real.sqrt L_hi / Real.exp (c * L_hi)
      else Real.sqrt (1 / (2 * c)) / (16487 / 10000 : ℝ) := by
  have hL_pos : 0 < L := lt_of_lt_of_le hL_lo h1
  have hf_deriv : ∀ x : ℝ, 0 < x → HasDerivAt (fun y : ℝ => Real.sqrt y * Real.exp (-(c * y)))
      ((1 - 2 * c * x) / (2 * Real.sqrt x) * Real.exp (-(c * x))) x := by
    intro x hx
    have d1 := Real.hasDerivAt_sqrt hx.ne'
    have d2 := (Real.hasDerivAt_exp (-(c * x))).comp x (((hasDerivAt_id x).const_mul c).neg)
    refine (d1.mul d2).congr_deriv ?_
    have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
    have hsq_ne : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
    simp only [Function.comp_apply, Pi.neg_apply, id_eq, mul_one]
    have h1 : 1 / (2 * Real.sqrt x) * Real.exp (-(c * x)) + Real.sqrt x * (Real.exp (-(c * x)) * -c) =
        (1 - 2 * c * (Real.sqrt x * Real.sqrt x)) / (2 * Real.sqrt x) * Real.exp (-(c * x)) := by
      have hne : (2 : ℝ) * Real.sqrt x ≠ 0 := mul_ne_zero (by norm_num) hsq_ne
      apply mul_left_cancel₀ hne
      rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hne]
      conv_rhs => rw [← mul_assoc, mul_div_cancel₀ _ hne]
      ring
    rw [h1, hsq]
  have hf_cont : ContinuousOn (fun y : ℝ => Real.sqrt y * Real.exp (-(c * y))) (Set.Ioi 0) :=
    (Real.continuous_sqrt.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg)).continuousOn
  split_ifs with hdec hinc
  · have hanti : AntitoneOn (fun y : ℝ => Real.sqrt y * Real.exp (-(c * y))) (Set.Icc L_lo L_hi) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc L_lo L_hi)
      · exact hf_cont.mono fun y hy => lt_of_lt_of_le hL_lo hy.1
      · intro y hy; exact (hf_deriv y (lt_of_lt_of_le hL_lo (interior_subset hy).1)).differentiableAt.differentiableWithinAt
      · intro y hy
        have hy_pos : 0 < y := lt_of_lt_of_le hL_lo (interior_subset hy).1
        rw [(hf_deriv y hy_pos).deriv]
        have hcy : 1 / 2 ≤ c * y := le_trans hdec (mul_le_mul_of_nonneg_left (interior_subset hy).1 hc)
        exact mul_nonpos_of_nonpos_of_nonneg
          (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)) (Real.exp_pos _).le
    have h := hanti ⟨le_refl L_lo, le_trans h1 h2⟩ ⟨h1, h2⟩ h1
    dsimp only at h
    rw [Real.exp_neg (c * L_lo), ← div_eq_mul_inv] at h
    exact h
  · have hmono : MonotoneOn (fun y : ℝ => Real.sqrt y * Real.exp (-(c * y))) (Set.Icc L_lo L_hi) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc L_lo L_hi)
      · exact hf_cont.mono fun y hy => lt_of_lt_of_le hL_lo hy.1
      · intro y hy; exact (hf_deriv y (lt_of_lt_of_le hL_lo (interior_subset hy).1)).differentiableAt.differentiableWithinAt
      · intro y hy
        have hy_pos : 0 < y := lt_of_lt_of_le hL_lo (interior_subset hy).1
        rw [(hf_deriv y hy_pos).deriv]
        have hcy : c * y ≤ 1 / 2 := le_trans (mul_le_mul_of_nonneg_left (interior_subset hy).2 hc) hinc
        exact mul_nonneg (div_nonneg (by linarith) (by positivity)) (Real.exp_pos _).le
    have h := hmono ⟨h1, h2⟩ ⟨le_trans h1 h2, le_refl L_hi⟩ h2
    dsimp only at h
    rw [Real.exp_neg (c * L_hi), ← div_eq_mul_inv] at h
    exact h
  · push Not at hdec hinc
    have hc_pos : 0 < c := by
      by_contra h0; push Not at h0
      have : c = 0 := le_antisymm h0 hc
      subst this; linarith
    -- Global maximum of √L * exp(-c L) on (0, ∞) is at L* = 1/(2c):
    -- Wait: √(2 c L) ≤ exp(c L - 1/2) ↔ 2 c L ≤ exp(2 c L - 1), which is LITERALLY `Real.add_one_le_exp (2*c*L - 1)`!!
    have hexp_1 : 2 * c * L ≤ Real.exp (2 * c * L - 1) := by linarith [Real.add_one_le_exp (2 * c * L - 1)]
    have hsq_1 : Real.sqrt (2 * c * L) ≤ Real.exp (c * L - 1 / 2) := by
      rw [Real.sqrt_le_iff]; refine ⟨(Real.exp_pos _).le, ?_⟩
      rw [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (c * L - 1 / 2) = 2 * c * L - 1 by push_cast; ring]
      exact hexp_1
    have hdiv_1 : Real.sqrt L * Real.exp (-(c * L)) ≤ Real.sqrt (1 / (2 * c)) / Real.exp (1 / 2) := by
      have hL_eq : Real.sqrt L = Real.sqrt (1 / (2 * c)) * Real.sqrt (2 * c * L) := by
        rw [← Real.sqrt_mul (by positivity)]; congr 1; field_simp [hc_pos.ne']
      rw [hL_eq, mul_assoc, Real.exp_neg, ← div_eq_mul_inv]
      have hstep : Real.sqrt (2 * c * L) / Real.exp (c * L) ≤ 1 / Real.exp (1 / 2) := by
        rw [div_le_div_iff₀ (Real.exp_pos _) (Real.exp_pos _), one_mul]
        have := mul_le_mul_of_nonneg_right hsq_1 (Real.exp_pos (1 / 2 : ℝ)).le
        rwa [← Real.exp_add, show c * L - 1 / 2 + 1 / 2 = c * L by ring] at this
      calc Real.sqrt (1 / (2 * c)) * (Real.sqrt (2 * c * L) / Real.exp (c * L))
          ≤ Real.sqrt (1 / (2 * c)) * (1 / Real.exp (1 / 2)) := mul_le_mul_of_nonneg_left hstep (Real.sqrt_nonneg _)
        _ = Real.sqrt (1 / (2 * c)) / Real.exp (1 / 2) := by ring
    exact le_trans hdiv_1 (div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by norm_num) exp_half_ge)

private lemma L32_mul_exp_peak_le {L L_lo L_hi c : ℝ} (hL_lo : 0 < L_lo) (h1 : L_lo ≤ L) (h2 : L ≤ L_hi)
    (hc : 0 ≤ c) :
    L * Real.sqrt L * Real.exp (-(c * L)) ≤
      if 3 / 2 ≤ c * L_lo then L_lo * Real.sqrt L_lo / Real.exp (c * L_lo)
      else if c * L_hi ≤ 3 / 2 then L_hi * Real.sqrt L_hi / Real.exp (c * L_hi)
      else (3 / (2 * c)) * Real.sqrt (3 / (2 * c)) / (44816 / 10000 : ℝ) := by
  have hL_pos : 0 < L := lt_of_lt_of_le hL_lo h1
  have hf_deriv : ∀ x : ℝ, 0 < x → HasDerivAt (fun y : ℝ => y * Real.sqrt y * Real.exp (-(c * y)))
      ((3 / 2 - c * x) * Real.sqrt x * Real.exp (-(c * x))) x := by
    intro x hx
    have d0 := (hasDerivAt_id x).mul (Real.hasDerivAt_sqrt hx.ne')
    have d2 := (Real.hasDerivAt_exp (-(c * x))).comp x (((hasDerivAt_id x).const_mul c).neg)
    refine (d0.mul d2).congr_deriv ?_
    have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
    have hsq_ne : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
    simp only [Pi.mul_apply, Function.comp_apply, Pi.neg_apply, id_eq, mul_one, one_mul]
    have h1 : Real.sqrt x / 2 = Real.sqrt x * Real.sqrt x * (1 / (2 * Real.sqrt x)) := by
      field_simp [hsq_ne]
    rw [hsq] at h1
    rw [← h1]; ring
  have hf_cont : ContinuousOn (fun y : ℝ => y * Real.sqrt y * Real.exp (-(c * y))) (Set.Ioi 0) :=
    ((continuous_id.mul Real.continuous_sqrt).mul (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg)).continuousOn
  split_ifs with hdec hinc
  · have hanti : AntitoneOn (fun y : ℝ => y * Real.sqrt y * Real.exp (-(c * y))) (Set.Icc L_lo L_hi) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc L_lo L_hi)
      · exact hf_cont.mono fun y hy => lt_of_lt_of_le hL_lo hy.1
      · intro y hy; exact (hf_deriv y (lt_of_lt_of_le hL_lo (interior_subset hy).1)).differentiableAt.differentiableWithinAt
      · intro y hy
        have hy_pos : 0 < y := lt_of_lt_of_le hL_lo (interior_subset hy).1
        rw [(hf_deriv y hy_pos).deriv]
        have hcy : 3 / 2 ≤ c * y := le_trans hdec (mul_le_mul_of_nonneg_left (interior_subset hy).1 hc)
        exact mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.sqrt_nonneg y)) (Real.exp_pos _).le
    have h := hanti ⟨le_refl L_lo, le_trans h1 h2⟩ ⟨h1, h2⟩ h1
    dsimp only at h
    rw [Real.exp_neg (c * L_lo), ← div_eq_mul_inv] at h
    exact h
  · have hmono : MonotoneOn (fun y : ℝ => y * Real.sqrt y * Real.exp (-(c * y))) (Set.Icc L_lo L_hi) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc L_lo L_hi)
      · exact hf_cont.mono fun y hy => lt_of_lt_of_le hL_lo hy.1
      · intro y hy; exact (hf_deriv y (lt_of_lt_of_le hL_lo (interior_subset hy).1)).differentiableAt.differentiableWithinAt
      · intro y hy
        have hy_pos : 0 < y := lt_of_lt_of_le hL_lo (interior_subset hy).1
        rw [(hf_deriv y hy_pos).deriv]
        have hcy : c * y ≤ 3 / 2 := le_trans (mul_le_mul_of_nonneg_left (interior_subset hy).2 hc) hinc
        exact mul_nonneg (mul_nonneg (by linarith) (Real.sqrt_nonneg y)) (Real.exp_pos _).le
    have h := hmono ⟨h1, h2⟩ ⟨le_trans h1 h2, le_refl L_hi⟩ h2
    dsimp only at h
    rw [Real.exp_neg (c * L_hi), ← div_eq_mul_inv] at h
    exact h
  · push Not at hdec hinc
    have hc_pos : 0 < c := by
      by_contra h0; push Not at h0
      have : c = 0 := le_antisymm h0 hc
      subst this; linarith
    -- `(2/3 c L) ≤ exp((2/3) c L - 1)` -> `(2/3 c L)^(3/2) ≤ exp(c L - 3/2)`!
    have hexp_1 : (2 / 3 : ℝ) * c * L ≤ Real.exp ((2 / 3 : ℝ) * c * L - 1) := by
      linarith [Real.add_one_le_exp ((2 / 3 : ℝ) * c * L - 1)]
    have hpow3 : ((2 / 3 : ℝ) * c * L) ^ 3 ≤ (Real.exp ((2 / 3 : ℝ) * c * L - 1)) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hexp_1 3
    rw [← Real.exp_nat_mul] at hpow3
    have hsq_3 : (2 / 3 : ℝ) * c * L * Real.sqrt ((2 / 3 : ℝ) * c * L) ≤ Real.exp (c * L - 3 / 2) := by
      have hsq_eq : ((2 / 3 : ℝ) * c * L * Real.sqrt ((2 / 3 : ℝ) * c * L)) ^ 2 = ((2 / 3 : ℝ) * c * L) ^ 3 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
      have hR_eq : (Real.exp (c * L - 3 / 2)) ^ 2 = Real.exp ((3 : ℕ) * ((2 / 3 : ℝ) * c * L - 1)) := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      nlinarith only [hpow3, hsq_eq, hR_eq,
        show 0 ≤ (2 / 3 : ℝ) * c * L * Real.sqrt ((2 / 3 : ℝ) * c * L) by positivity,
        (Real.exp_pos (c * L - 3 / 2)).le]
    have hdiv_1 : L * Real.sqrt L * Real.exp (-(c * L)) ≤ (3 / (2 * c)) * Real.sqrt (3 / (2 * c)) / Real.exp (3 / 2) := by
      have hL_eq : L * Real.sqrt L =
          ((3 / (2 * c)) * Real.sqrt (3 / (2 * c))) * ((2 / 3 : ℝ) * c * L * Real.sqrt ((2 / 3 : ℝ) * c * L)) := by
        have hsq : Real.sqrt (3 / (2 * c)) * Real.sqrt ((2 / 3 : ℝ) * c * L) = Real.sqrt L := by
          rw [← Real.sqrt_mul (by positivity)]; congr 1; field_simp [hc_pos.ne']
        calc L * Real.sqrt L = ((3 / (2 * c)) * ((2 / 3 : ℝ) * c * L)) * (Real.sqrt (3 / (2 * c)) * Real.sqrt ((2 / 3 : ℝ) * c * L)) := by
              rw [hsq]; field_simp [hc_pos.ne']
          _ = _ := by ring
      rw [hL_eq, mul_assoc, Real.exp_neg, ← div_eq_mul_inv]
      have hstep : ((2 / 3 : ℝ) * c * L * Real.sqrt ((2 / 3 : ℝ) * c * L)) / Real.exp (c * L) ≤ 1 / Real.exp (3 / 2) := by
        rw [div_le_div_iff₀ (Real.exp_pos _) (Real.exp_pos _), one_mul]
        have := mul_le_mul_of_nonneg_right hsq_3 (Real.exp_pos (3 / 2 : ℝ)).le
        rwa [← Real.exp_add, show c * L - 3 / 2 + 3 / 2 = c * L by ring] at this
      calc ((3 / (2 * c)) * Real.sqrt (3 / (2 * c))) * (((2 / 3 : ℝ) * c * L * Real.sqrt ((2 / 3 : ℝ) * c * L)) / Real.exp (c * L))
          ≤ ((3 / (2 * c)) * Real.sqrt (3 / (2 * c))) * (1 / Real.exp (3 / 2)) :=
            mul_le_mul_of_nonneg_left hstep (by positivity)
        _ = (3 / (2 * c)) * Real.sqrt (3 / (2 * c)) / Real.exp (3 / 2) := by ring
    exact le_trans hdiv_1 (div_le_div_of_nonneg_left (by positivity) (by norm_num) exp_three_halves_ge)


-- =========================================================================
-- Section 4G.5: Pure-Integer Kernel Checker & 6 Band Certificates
-- =========================================================================

private def edges36 : List ℕ :=
  [5500, 5992, 6527, 7111, 7747, 8439, 9194, 10016, 10911, 11887, 12950, 14107,
   15369, 16743, 18240, 19870, 21647, 23582, 25690, 27987, 30490, 33215, 36185,
   39420, 42945, 46784, 50967, 55523, 60488, 65895, 71787, 78205, 85197, 92814,
   101112, 110152, 120000]

private def wDTab : ℕ → ℕ
  | 0 => 10000 | 1 => 1482 | 2 => 289 | 3 => 61 | 4 => 14 | 5 => 4
  | _ => 1

private lemma dW_succ (j : ℕ) :
    dW (j + 1) = (((3 * (j + 1) - 1 : ℕ) : ℝ) * ((3 * (j + 1) + 1 : ℕ) : ℝ) /
      (18 * ((j + 1 : ℕ) : ℝ) * ((2 * (j + 1) + 1 : ℕ) : ℝ))) * dW j := by
  unfold dW
  have hI : Finset.Icc 1 (j + 1) = insert (j + 1) (Finset.Icc 1 j) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hI, Finset.prod_insert (by simp only [Finset.mem_Icc]; omega)]

private lemma dW_step_le_quarter (j : ℕ) : dW (j + 1) ≤ (1 / 4 : ℝ) * dW j := by
  rw [dW_succ]
  apply mul_le_mul_of_nonneg_right _ (dW_nonneg j)
  rw [div_le_iff₀ (by positivity)]
  have h1 : (((3 * (j + 1) - 1 : ℕ) : ℝ)) = 3 * (j : ℝ) + 2 := by
    rw [show 3 * (j + 1) - 1 = 3 * j + 2 by omega]; push_cast; ring
  rw [h1]; push_cast; nlinarith [sq_nonneg (j : ℝ)]

private lemma dW_le_wDTab (j : ℕ) : dW j ≤ (wDTab j : ℝ) / 10000 := by
  have h0 : dW 0 = 1 := by simp [dW]
  have h1 : dW 1 = 8 / 54 := by rw [dW_succ, h0]; norm_num
  have h2 : dW 2 = (35 / 180) * dW 1 := by rw [dW_succ]; norm_num
  have h3 : dW 3 = (80 / 378) * dW 2 := by rw [dW_succ]; norm_num
  have h4 : dW 4 = (143 / 648) * dW 3 := by rw [dW_succ]; norm_num
  have h5 : dW 5 = (224 / 990) * dW 4 := by rw [dW_succ]; norm_num
  have h6 : dW 6 = (323 / 1404) * dW 5 := by rw [dW_succ]; norm_num
  have hb6 : dW 6 ≤ 1 / 10000 := by rw [h6, h5, h4, h3, h2, h1]; norm_num
  by_cases hj : j ≤ 5
  · interval_cases j
    · simp [wDTab, h0]
    · simp [wDTab, h1]; norm_num
    · simp [wDTab, h2, h1]; norm_num
    · simp [wDTab, h3, h2, h1]; norm_num
    · simp [wDTab, h4, h3, h2, h1]; norm_num
    · simp [wDTab, h5, h4, h3, h2, h1]; norm_num
  · have hw1 : wDTab j = 1 := by
      cases j with
      | zero => omega
      | succ j1 => cases j1 with
        | zero => omega
        | succ j2 => cases j2 with
          | zero => omega
          | succ j3 => cases j3 with
            | zero => omega
            | succ j4 => cases j4 with
              | zero => omega
              | succ j5 => cases j5 with
                | zero => omega
                | succ _ => rfl
    rw [hw1]; push_cast
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show 6 ≤ j by omega)
    clear hj hw1
    induction d with
    | zero => simpa using hb6
    | succ d ih =>
      rw [show 6 + (d + 1) = (6 + d) + 1 by omega]
      linarith [dW_step_le_quarter (6 + d), ih, dW_nonneg (6 + d)]

private def FDivLLb (t t_lo r_lo L_lo_s : ℕ) : ℕ :=
  if t ≤ t_lo then 0
  else
    let t1 := (17888 * 10000) / r_lo
    let t2 := (17889 * 10000 + r_lo - 1) / r_lo
    let t_quad := min t t1
    let part1 :=
      if t_lo < t_quad then
        let cube_diff := (t_quad * t_quad * t_quad - t_lo * t_lo * t_lo) / (3 * 10000 * 10000)
        let pen1 := (t_quad * t_quad + 2 * L_lo_s - 1) / (2 * L_lo_s)
        let vol := cube_diff - pen1
        (3 * r_lo * r_lo * vol) / (16 * 10000 * 10000)
      else 0
    let t_start := max t_lo t2
    let part2 :=
      if t_start < t then
        let pen2 := (10000 * 10000 + L_lo_s - 1) / L_lo_s
        (3 * (t - t_start - pen2)) / 5
      else 0
    part1 + part2

private def abelNodes (t_lo t_hi : ℕ) : List ℕ :=
  (List.range 12).map fun i => t_lo + ((t_hi - t_lo) * (i + 1)) / 12

private def w2OfT (p_lo q_lo r_min_s ti : ℕ) : ℕ :=
  let arg_ub := (ti * (q_lo - p_lo) * 10000 + q_lo * r_min_s - 1) / (q_lo * r_min_s)
  let x_lb := expNegLb arg_ub
  (2 * x_lb * 10000 * 10000) / (10000 * 10000 + x_lb * x_lb)

private def abelCalcGo (t_lo r_lo L_lo_s : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | [(ti, wi)] => (wi * FDivLLb ti t_lo r_lo L_lo_s) / 10000
  | (t1, w1) :: (t2, w2) :: rest =>
      ((w1 - w2) * FDivLLb t1 t_lo r_lo L_lo_s) / 10000 + abelCalcGo t_lo r_lo L_lo_s ((t2, w2) :: rest)

private def cDirCalc (p_lo q_lo r_min_s n_over_L_s L_lo_s j r_lo r_hi : ℕ) : ℕ :=
  let a := 3 * j + 2
  let t_lo_0 := (a * 10000 * 10000 + L_lo_s - 1) / L_lo_s
  let t_cap1 := n_over_L_s - ((3 * j + 1) * 10000 * 10000 + L_lo_s - 1) / L_lo_s
  let t_cap2 := (44000 * 10000) / r_hi
  let t_hi_0 := min t_cap1 t_cap2
  if t_lo_0 < t_hi_0 then
    let pts := (abelNodes t_lo_0 t_hi_0).map fun ti => (ti, w2OfT p_lo q_lo r_min_s ti)
    abelCalcGo t_lo_0 r_lo L_lo_s pts
  else 0

private def cCsCalc (r_min_s om_lo_s ra_fac_s rb_max_s ratio_b_n_s r_lo : ℕ) : ℕ :=
  let term_sin := (121 * r_min_s * r_lo * r_lo) / (144 * 10000)
  let den_lb := isqrtFloor (om_lo_s * om_lo_s + term_sin)
  if 0 < den_lb then
    let sub_cs := ((10000 + rb_max_s) * 10000 + den_lb - 1) / den_lb
    let s_lb := ratio_b_n_s - sub_cs
    (ra_fac_s * s_lb) / 10000
  else 0

private def binContrib (L_lo_s L_hi_s sqL_lo sqL_hi sqrt_fac_s r_lo r_hi c_bin : ℕ) : ℕ :=
  let (sqL_ub, den_e) :=
    if 50000000 ≤ c_bin * L_lo_s then
      (sqL_lo, expPosLb ((c_bin * L_lo_s) / 10000))
    else if c_bin * L_hi_s ≤ 50000000 then
      (sqL_hi, expPosLb ((c_bin * L_hi_s) / 10000))
    else
      let L_pk_ub := (100000000 + 2 * c_bin - 1) / (2 * c_bin)
      (isqrtCeil (L_pk_ub * 10000), 16487)
  let num_b := sqrt_fac_s * 2 * (r_hi - r_lo) * sqL_ub
  let den_b := 10000 * den_e
  (num_b + den_b - 1) / den_b

private def tailContrib (L_lo_s L_hi_s sqL_lo sqL_hi sqrt_fac_s c_tail : ℕ) : ℕ :=
  let (L32_ub, den_e_t) :=
    if 150000000 ≤ c_tail * L_lo_s then
      ((L_lo_s * sqL_lo + 9999) / 10000, expPosLb ((c_tail * L_lo_s) / 10000))
    else if c_tail * L_hi_s ≤ 150000000 then
      ((L_hi_s * sqL_hi + 9999) / 10000, expPosLb ((c_tail * L_hi_s) / 10000))
    else
      let L_pk_ub := (300000000 + 2 * c_tail - 1) / (2 * c_tail)
      ((L_pk_ub * isqrtCeil (L_pk_ub * 10000) + 9999) / 10000, 44816)
  let num_t := sqrt_fac_s * 62832 * L32_ub
  let den_t := 10000 * den_e_t
  (num_t + den_t - 1) / den_t

private def sumBinsGo (p_lo q_lo r_min_s n_over_L_s L_lo_s L_hi_s sqL_lo sqL_hi sqrt_fac_s om_lo_s ra_fac_s rb_max_s ratio_b_n_s j : ℕ) :
    List ℕ → ℕ
  | [] => 0
  | [r_cut] =>
      let c_tail := cCsCalc r_min_s om_lo_s ra_fac_s rb_max_s ratio_b_n_s r_cut
      tailContrib L_lo_s L_hi_s sqL_lo sqL_hi sqrt_fac_s c_tail
  | r_lo :: r_hi :: rest =>
      let c_cs := cCsCalc r_min_s om_lo_s ra_fac_s rb_max_s ratio_b_n_s r_lo
      let c_bin :=
        if 800000000 ≤ c_cs * L_lo_s then c_cs
        else max (cDirCalc p_lo q_lo r_min_s n_over_L_s L_lo_s j r_lo r_hi) c_cs
      binContrib L_lo_s L_hi_s sqL_lo sqL_hi sqrt_fac_s r_lo r_hi c_bin +
        sumBinsGo p_lo q_lo r_min_s n_over_L_s L_lo_s L_hi_s sqL_lo sqL_hi sqrt_fac_s om_lo_s ra_fac_s rb_max_s ratio_b_n_s j (r_hi :: rest)

private def powFloor (r_s : ℕ) : ℕ → ℕ
  | 0 => 10000
  | a + 1 => (powFloor r_s a * r_s) / 10000

private lemma powFloor_le (r_s : ℕ) (a : ℕ) :
    ((powFloor r_s a : ℕ) : ℝ) / 10000 ≤ ((r_s : ℝ) / 10000) ^ a := by
  induction a with
  | zero => simp [powFloor]
  | succ a ih =>
    unfold powFloor
    have h1 := nat_div_le_real (powFloor r_s a * r_s) 10000
    push_cast at h1
    have h2 : (((powFloor r_s a * r_s) / 10000 : ℕ) : ℝ) / 10000 ≤
        (((powFloor r_s a : ℕ) : ℝ) / 10000) * ((r_s : ℝ) / 10000) := by linarith
    calc _ ≤ (((powFloor r_s a : ℕ) : ℝ) / 10000) * ((r_s : ℝ) / 10000) := h2
      _ ≤ ((r_s : ℝ) / 10000) ^ a * ((r_s : ℝ) / 10000) := mul_le_mul_of_nonneg_right ih (by positivity)
      _ = ((r_s : ℝ) / 10000) ^ (a + 1) := by rw [pow_succ]

private def cellTj (p_lo q_lo r_min_s n_over_L_s L_lo_s L_hi_s sqL_lo sqL_hi sqrt_fac_s om_lo_s n_min_s p_hi q_hi nlog_lb_hi j : ℕ) : ℕ :=
  let a := 3 * j + 2
  let sub_b := ((6 * j + 2) * 10000 * 10000 + n_min_s - 1) / n_min_s
  let b_rat_s := 10000 - sub_b
  let ra_lb := powFloor r_min_s a
  let ra_fac_s := (ra_lb * 10000 * 10000) / (10000 * 10000 + ra_lb * ra_lb)
  let (rb_max_s, ratio_b_n_s) :=
    if p_hi < q_hi then
      let rb := min 10000 (expNegUb ((b_rat_s * nlog_lb_hi) / 10000))
      (rb, ((10000 - rb) * q_hi) / (q_hi - p_hi))
    else (10000, b_rat_s)
  sumBinsGo p_lo q_lo r_min_s n_over_L_s L_lo_s L_hi_s sqL_lo sqL_hi sqrt_fac_s om_lo_s ra_fac_s rb_max_s ratio_b_n_s j edges36

private def cellLoop (m : ℕ) (f : ℕ → ℕ) : ℕ × ℕ :=
  (List.range m).foldl (fun (acc : ℕ × ℕ) j =>
    let tj := f j
    let wE := if j == 0 then 10000 else 3 * wDTab j
    (acc.1 + (wDTab j * tj + 9999) / 10000, acc.2 + (wE * tj + 9999) / 10000)) (0, 0)

private def checkCell (L_lo_0 L_hi_s J0 p_lo q_lo nlog_ub_lo p_hi q_hi nlog_lb_hi : ℕ) : Bool :=
  let L_from_y := if 0 < p_lo then (101 * 10000 * (q_lo - p_lo) * 10000) / (q_lo * nlog_ub_lo) else 0
  if L_hi_s < L_from_y then true
  else
    let L_lo_s := max L_lo_0 L_from_y
    let one_m_r_ub := ((q_lo - p_lo) * 10000 * 10000 + q_lo * L_lo_s - 1) / (q_lo * L_lo_s)
    let r_min_s := max 9518 (10000 - one_m_r_ub)
    let n_over_L_s :=
      if p_hi < q_hi then (r_min_s * nlog_lb_hi * q_hi) / (10000 * (q_hi - p_hi))
      else 10000
    let n_min_s := max 1010000 ((n_over_L_s * L_lo_s) / 10000)
    let g_c_s :=
      if 0 < p_lo then
        let rat_ub := (nlog_ub_lo * q_lo + (q_lo - p_lo) - 1) / (q_lo - p_lo)
        let g_c_2 := (2 * rat_ub * rat_ub * rat_ub + 900000000 - 1) / 900000000
        min 24000 g_c_2
      else 24000
    let sqrt_fac_s := isqrtCeil ((g_c_s * 100000000 + 62830) / 62831)
    let om_lo_s := ((q_hi - p_hi) * 10000) / q_hi
    let sqL_lo := isqrtCeil (L_lo_s * 10000)
    let sqL_hi := isqrtCeil (L_hi_s * 10000)
    let (totD, totE) := cellLoop (J0 + 1)
      (cellTj p_lo q_lo r_min_s n_over_L_s L_lo_s L_hi_s sqL_lo sqL_hi sqrt_fac_s om_lo_s n_min_s p_hi q_hi nlog_lb_hi)
    (totD ≤ 2450) && (totE ≤ 3400)

-- All 10 `y`-cells `(p_lo, q_lo, nlog_ub_lo, p_hi, q_hi, nlog_lb_hi)`
private def yCells : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [ (0, 1, 0,     1, 64, 41587),
    (1, 64, 41590, 1, 16, 27724),
    (1, 16, 27727, 1, 8,  20793),
    (1, 8,  20796, 1, 4,  13861),
    (1, 4,  13864, 3, 8,  9807),
    (3, 8,  9810,  1, 2,  6930),
    (1, 2,  6933,  5, 8,  4699),
    (5, 8,  4702,  3, 4,  2875),
    (3, 4,  2878,  7, 8,  1334),
    (7, 8,  1337,  1, 1,  0) ]

private def checkBand (L_lo_0 L_hi_s J0 : ℕ) : Bool :=
  yCells.all fun (p_lo, q_lo, nlog_ub_lo, p_hi, q_hi, nlog_lb_hi) =>
    checkCell L_lo_0 L_hi_s J0 p_lo q_lo nlog_ub_lo p_hi q_hi nlog_lb_hi

private lemma checkBand_of_cells {L_lo_0 L_hi_s J0 : ℕ}
    (h0 : checkCell L_lo_0 L_hi_s J0 0 1 0 1 64 41587 = true)
    (h1 : checkCell L_lo_0 L_hi_s J0 1 64 41590 1 16 27724 = true)
    (h2 : checkCell L_lo_0 L_hi_s J0 1 16 27727 1 8 20793 = true)
    (h3 : checkCell L_lo_0 L_hi_s J0 1 8 20796 1 4 13861 = true)
    (h4 : checkCell L_lo_0 L_hi_s J0 1 4 13864 3 8 9807 = true)
    (h5 : checkCell L_lo_0 L_hi_s J0 3 8 9810 1 2 6930 = true)
    (h6 : checkCell L_lo_0 L_hi_s J0 1 2 6933 5 8 4699 = true)
    (h7 : checkCell L_lo_0 L_hi_s J0 5 8 4702 3 4 2875 = true)
    (h8 : checkCell L_lo_0 L_hi_s J0 3 4 2878 7 8 1334 = true)
    (h9 : checkCell L_lo_0 L_hi_s J0 7 8 1337 1 1 0 = true) :
    checkBand L_lo_0 L_hi_s J0 = true := by
  unfold checkBand yCells
  simp only [List.all_cons, List.all_nil, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, Bool.and_true]

private lemma checkBand0_ok : checkBand 206000 260000 6 = true := by decide
private lemma checkBand1_ok : checkBand 260000 540000 7 = true := by decide

private lemma checkBand2_c0 : checkCell 540000 1200000 8 0 1 0 1 64 41587 = true := by decide
private lemma checkBand2_c1 : checkCell 540000 1200000 8 1 64 41590 1 16 27724 = true := by decide
private lemma checkBand2_c2 : checkCell 540000 1200000 8 1 16 27727 1 8 20793 = true := by decide
private lemma checkBand2_c3 : checkCell 540000 1200000 8 1 8 20796 1 4 13861 = true := by decide
private lemma checkBand2_c4 : checkCell 540000 1200000 8 1 4 13864 3 8 9807 = true := by decide
private lemma checkBand2_c5 : checkCell 540000 1200000 8 3 8 9810 1 2 6930 = true := by decide
private lemma checkBand2_c6 : checkCell 540000 1200000 8 1 2 6933 5 8 4699 = true := by decide
private lemma checkBand2_c7 : checkCell 540000 1200000 8 5 8 4702 3 4 2875 = true := by decide
private lemma checkBand2_c8 : checkCell 540000 1200000 8 3 4 2878 7 8 1334 = true := by decide
private lemma checkBand2_c9 : checkCell 540000 1200000 8 7 8 1337 1 1 0 = true := by decide
private lemma checkBand2_ok : checkBand 540000 1200000 8 = true :=
  checkBand_of_cells checkBand2_c0 checkBand2_c1 checkBand2_c2 checkBand2_c3 checkBand2_c4
    checkBand2_c5 checkBand2_c6 checkBand2_c7 checkBand2_c8 checkBand2_c9

private lemma checkBand3_c0 : checkCell 1200000 4000000 10 0 1 0 1 64 41587 = true := by decide
private lemma checkBand3_c1 : checkCell 1200000 4000000 10 1 64 41590 1 16 27724 = true := by decide
private lemma checkBand3_c2 : checkCell 1200000 4000000 10 1 16 27727 1 8 20793 = true := by decide
private lemma checkBand3_c3 : checkCell 1200000 4000000 10 1 8 20796 1 4 13861 = true := by decide
private lemma checkBand3_c4 : checkCell 1200000 4000000 10 1 4 13864 3 8 9807 = true := by decide
private lemma checkBand3_c5 : checkCell 1200000 4000000 10 3 8 9810 1 2 6930 = true := by decide
private lemma checkBand3_c6 : checkCell 1200000 4000000 10 1 2 6933 5 8 4699 = true := by decide
private lemma checkBand3_c7 : checkCell 1200000 4000000 10 5 8 4702 3 4 2875 = true := by decide
private lemma checkBand3_c8 : checkCell 1200000 4000000 10 3 4 2878 7 8 1334 = true := by decide
private lemma checkBand3_c9 : checkCell 1200000 4000000 10 7 8 1337 1 1 0 = true := by decide
private lemma checkBand3_ok : checkBand 1200000 4000000 10 = true :=
  checkBand_of_cells checkBand3_c0 checkBand3_c1 checkBand3_c2 checkBand3_c3 checkBand3_c4
    checkBand3_c5 checkBand3_c6 checkBand3_c7 checkBand3_c8 checkBand3_c9

private lemma checkBand4_c0 : checkCell 4000000 15000000 11 0 1 0 1 64 41587 = true := by decide
private lemma checkBand4_c1 : checkCell 4000000 15000000 11 1 64 41590 1 16 27724 = true := by decide
private lemma checkBand4_c2 : checkCell 4000000 15000000 11 1 16 27727 1 8 20793 = true := by decide
private lemma checkBand4_c3 : checkCell 4000000 15000000 11 1 8 20796 1 4 13861 = true := by decide
private lemma checkBand4_c4 : checkCell 4000000 15000000 11 1 4 13864 3 8 9807 = true := by decide
private lemma checkBand4_c5 : checkCell 4000000 15000000 11 3 8 9810 1 2 6930 = true := by decide
private lemma checkBand4_c6 : checkCell 4000000 15000000 11 1 2 6933 5 8 4699 = true := by decide
private lemma checkBand4_c7 : checkCell 4000000 15000000 11 5 8 4702 3 4 2875 = true := by decide
private lemma checkBand4_c8 : checkCell 4000000 15000000 11 3 4 2878 7 8 1334 = true := by decide
private lemma checkBand4_c9 : checkCell 4000000 15000000 11 7 8 1337 1 1 0 = true := by decide
private lemma checkBand4_ok : checkBand 4000000 15000000 11 = true :=
  checkBand_of_cells checkBand4_c0 checkBand4_c1 checkBand4_c2 checkBand4_c3 checkBand4_c4
    checkBand4_c5 checkBand4_c6 checkBand4_c7 checkBand4_c8 checkBand4_c9

private lemma checkBand5_c0 : checkCell 15000000 70000000 13 0 1 0 1 64 41587 = true := by decide
private lemma checkBand5_c1 : checkCell 15000000 70000000 13 1 64 41590 1 16 27724 = true := by decide
private lemma checkBand5_c2 : checkCell 15000000 70000000 13 1 16 27727 1 8 20793 = true := by decide
private lemma checkBand5_c3 : checkCell 15000000 70000000 13 1 8 20796 1 4 13861 = true := by decide
private lemma checkBand5_c4 : checkCell 15000000 70000000 13 1 4 13864 3 8 9807 = true := by decide
private lemma checkBand5_c5 : checkCell 15000000 70000000 13 3 8 9810 1 2 6930 = true := by decide
private lemma checkBand5_c6 : checkCell 15000000 70000000 13 1 2 6933 5 8 4699 = true := by decide
private lemma checkBand5_c7 : checkCell 15000000 70000000 13 5 8 4702 3 4 2875 = true := by decide
private lemma checkBand5_c8 : checkCell 15000000 70000000 13 3 4 2878 7 8 1334 = true := by decide
private lemma checkBand5_c9 : checkCell 15000000 70000000 13 7 8 1337 1 1 0 = true := by decide
private lemma checkBand5_ok : checkBand 15000000 70000000 13 = true :=
  checkBand_of_cells checkBand5_c0 checkBand5_c1 checkBand5_c2 checkBand5_c3 checkBand5_c4
    checkBand5_c5 checkBand5_c6 checkBand5_c7 checkBand5_c8 checkBand5_c9

-- Verify all 18 `nlog` bounds via `expPosLb64` / `expNegLb64` in one kernel check!
private def checkNLogs : Bool :=
  let pts : List (ℕ × ℕ × ℕ × ℕ) :=
    [ (1, 64, 41587, 41590), (1, 16, 27724, 27727), (1, 8, 20793, 20796),
      (1, 4, 13861, 13864),  (3, 8, 9807, 9810),    (1, 2, 6930, 6933),
      (5, 8, 4699, 4702),    (3, 4, 2875, 2878),    (7, 8, 1334, 1337) ]
  pts.all fun (p, q, lb, ub) => (p * 100000000 ≤ q * expNegLb64 lb) && (q * 100000000 ≤ p * expPosLb64 ub)

private lemma checkNLogs_ok : checkNLogs = true := by decide


private lemma nat_div_le_nat_div_of_cross {a b c d : ℕ} (hd : 0 < d) (h : a * d ≤ c * b) :
    a / b ≤ c / d := by
  by_cases hb : b = 0
  · subst hb; simp
  · rw [Nat.le_div_iff_mul_le hd]
    have h1 : (a / b) * b ≤ a := by rw [mul_comm]; exact Nat.mul_div_le a b
    have h2 : (a / b) * d * b ≤ c * b := by
      calc (a / b) * d * b = ((a / b) * b) * d := by ring
        _ ≤ a * d := Nat.mul_le_mul_right d h1
        _ ≤ c * b := h
    exact Nat.le_of_mul_le_mul_right h2 (Nat.pos_of_ne_zero hb)

private lemma sqFloor_mono {a b : ℕ} (h : a ≤ b) : sqFloor a ≤ sqFloor b :=
  Nat.div_le_div_right (Nat.mul_le_mul h h)

private lemma sqFloor_le_10000 {a : ℕ} (h : a ≤ 10000) : sqFloor a ≤ 10000 := by
  unfold sqFloor; exact Nat.div_le_of_le_mul (by nlinarith)

private lemma expNegLb_le_10000 (a : ℕ) : expNegLb a ≤ 10000 := by
  unfold expNegLb; dsimp only; split_ifs
  · omega
  · exact sqFloor_le_10000 (sqFloor_le_10000 (sqFloor_le_10000 (sqFloor_le_10000 (sqFloor_le_10000 (by omega)))))

private lemma expNegLb_anti {a b : ℕ} (h : a ≤ b) : expNegLb b ≤ expNegLb a := by
  unfold expNegLb; dsimp only
  have ht : (a + 31) / 32 ≤ (b + 31) / 32 := Nat.div_le_div_right (by omega)
  split_ifs with h1 h2
  · omega
  · omega
  · omega
  · exact sqFloor_mono (sqFloor_mono (sqFloor_mono (sqFloor_mono (sqFloor_mono (by omega)))))

private lemma w2OfT_anti (p_lo q_lo r_min_s : ℕ) {t1 t2 : ℕ} (h : t1 ≤ t2) :
    w2OfT p_lo q_lo r_min_s t2 ≤ w2OfT p_lo q_lo r_min_s t1 := by
  unfold w2OfT; dsimp only
  have harg : (t1 * (q_lo - p_lo) * 10000 + q_lo * r_min_s - 1) / (q_lo * r_min_s) ≤
      (t2 * (q_lo - p_lo) * 10000 + q_lo * r_min_s - 1) / (q_lo * r_min_s) :=
    Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h)) _) _)
  set x1 := expNegLb ((t1 * (q_lo - p_lo) * 10000 + q_lo * r_min_s - 1) / (q_lo * r_min_s))
  set x2 := expNegLb ((t2 * (q_lo - p_lo) * 10000 + q_lo * r_min_s - 1) / (q_lo * r_min_s))
  have hx : x2 ≤ x1 := expNegLb_anti harg
  have hx1_le : x1 ≤ 10000 := expNegLb_le_10000 _
  have hx2_le : x2 ≤ 10000 := le_trans hx hx1_le
  apply nat_div_le_nat_div_of_cross (by positivity)
  have h12 : x1 * x2 ≤ 10000 * 10000 := Nat.mul_le_mul hx1_le hx2_le
  zify [hx, h12]
  nlinarith


-- =========================================================================
-- Section 4G.6: Soundness of `FDivLLb`, `cDirCalc`, `cCsCalc`, `sumBinsGo`, `checkCell`
-- =========================================================================

private lemma FDivLLb_sound {a t t_lo r_lo L_lo_s : ℕ} {L θ : ℝ}
    (hr_lo_pos : 0 < r_lo) (hL_lo_pos : 0 < L_lo_s)
    (hL_ge : (L_lo_s : ℝ) / 10000 ≤ L)
    (ha_le : (a : ℝ) ≤ (t_lo : ℝ) / 10000 * L)
    (hθ_lo : ((r_lo : ℝ) / 10000) / L ≤ θ)
    (hθ_hi_N : ∀ k ≤ Nat.floor ((t : ℝ) / 10000 * L), (k : ℝ) * θ ≤ 44 / 10) :
    ((FDivLLb t t_lo r_lo L_lo_s : ℕ) : ℝ) / 10000 * L ≤
      ∑ k ∈ Finset.Icc a (Nat.floor ((t : ℝ) / 10000 * L)), Real.sin ((k : ℝ) * θ / 2) ^ 2 := by
  have hL_pos : 0 < L := lt_of_lt_of_le (by positivity) hL_ge
  have hθ_nn : 0 ≤ θ := le_trans (by positivity) hθ_lo
  unfold FDivLLb
  split_ifs with hle
  · simp only [Nat.cast_zero, zero_div, zero_mul]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  · dsimp only
    set N := Nat.floor ((t : ℝ) / 10000 * L)
    set t1 := (17888 * 10000) / r_lo
    set t2 := (17889 * 10000 + r_lo - 1) / r_lo
    set t_quad := min t t1
    set t_start := max t_lo t2
    have ht1_lt_t2 : t1 < t2 := by
      have h1 : t1 * r_lo ≤ 17888 * 10000 := by
        dsimp only [t1]; rw [mul_comm]; exact Nat.mul_div_le _ _
      have h2 : 17889 * 10000 ≤ t2 * r_lo := by
        dsimp only [t2]
        have ha := Nat.div_add_mod (17889 * 10000 + r_lo - 1) r_lo
        have hb := Nat.mod_lt (17889 * 10000 + r_lo - 1) hr_lo_pos
        rw [mul_comm] at ha; omega
      nlinarith
    set N1 := Nat.floor ((t_quad : ℝ) / 10000 * L)
    set N2 := Nat.floor ((t_start : ℝ) / 10000 * L)
    have hN1_le_N : N1 ≤ N := Nat.floor_mono (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by exact_mod_cast min_le_left t t1) (by norm_num)) hL_pos.le)
    have hN1_le_N2 : N1 ≤ N2 := Nat.floor_mono (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by exact_mod_cast le_trans (min_le_right t t1) (le_trans ht1_lt_t2.le (le_max_right t_lo t2)))
        (by norm_num)) hL_pos.le)
    have ha_le_N2 : a ≤ N2 := by
      have h1 : (a : ℝ) ≤ (t_start : ℝ) / 10000 * L :=
        le_trans ha_le (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (by exact_mod_cast le_max_left t_lo t2) (by norm_num)) hL_pos.le)
      exact Nat.le_floor h1
    have hsub : Finset.Icc a N1 ∪ Finset.Icc (N2 + 1) N ⊆ Finset.Icc a N := by
      intro k hk; simp only [Finset.mem_union, Finset.mem_Icc] at hk ⊢
      rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    have hdj : Disjoint (Finset.Icc a N1) (Finset.Icc (N2 + 1) N) := by
      rw [Finset.disjoint_left]; intro k h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    have hsplit : (∑ k ∈ Finset.Icc a N1, Real.sin ((k : ℝ) * θ / 2) ^ 2) +
        (∑ k ∈ Finset.Icc (N2 + 1) N, Real.sin ((k : ℝ) * θ / 2) ^ 2) ≤
        ∑ k ∈ Finset.Icc a N, Real.sin ((k : ℝ) * θ / 2) ^ 2 := by
      rw [← Finset.sum_union hdj]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
    -- Part 1 bound on `Icc a N1`
    have hpart1 : ((if t_lo < t_quad then
          (3 * r_lo * r_lo * ((t_quad * t_quad * t_quad - t_lo * t_lo * t_lo) / (3 * 10000 * 10000) -
            (t_quad * t_quad + 2 * L_lo_s - 1) / (2 * L_lo_s))) / (16 * 10000 * 10000)
        else 0 : ℕ) : ℝ) / 10000 * L ≤ ∑ k ∈ Finset.Icc a N1, Real.sin ((k : ℝ) * θ / 2) ^ 2 := by
      split_ifs with hlt
      · set cd := (t_quad * t_quad * t_quad - t_lo * t_lo * t_lo) / (3 * 10000 * 10000)
        set pen1 := (t_quad * t_quad + 2 * L_lo_s - 1) / (2 * L_lo_s)
        by_cases hvol : cd ≤ pen1
        · have hz : cd - pen1 = 0 := by omega
          rw [hz, mul_zero, Nat.zero_div]; simp only [Nat.cast_zero, zero_div, zero_mul]
          exact Finset.sum_nonneg fun _ _ => sq_nonneg _
        · have hpt : ∀ k ∈ Finset.Icc a N1,
              (3 / 16 : ℝ) * (((r_lo : ℝ) / 10000) / L) ^ 2 * (k : ℝ) ^ 2 ≤ Real.sin ((k : ℝ) * θ / 2) ^ 2 := by
            intro k hk; simp only [Finset.mem_Icc] at hk
            have hk_le : (k : ℝ) ≤ (t1 : ℝ) / 10000 * L := by
              have h1 : (k : ℝ) ≤ (N1 : ℝ) := by exact_mod_cast hk.2
              have h2 : (N1 : ℝ) ≤ (t_quad : ℝ) / 10000 * L := Nat.floor_le (by positivity)
              have h3 : (t_quad : ℝ) ≤ (t1 : ℝ) := by exact_mod_cast min_le_right t t1
              nlinarith
            have hku_le : (k : ℝ) * (((r_lo : ℝ) / 10000) / L) ≤ 17888 / 10000 := by
              have h1 : (t1 : ℝ) * (r_lo : ℝ) ≤ 17888 * 10000 := by
                have : t1 * r_lo ≤ 17888 * 10000 := by dsimp only [t1]; rw [mul_comm]; exact Nat.mul_div_le _ _
                exact_mod_cast this
              calc (k : ℝ) * (((r_lo : ℝ) / 10000) / L)
                  ≤ ((t1 : ℝ) / 10000 * L) * (((r_lo : ℝ) / 10000) / L) :=
                    mul_le_mul_of_nonneg_right hk_le (by positivity)
                _ = ((t1 : ℝ) * (r_lo : ℝ)) / (10000 * 10000) := by field_simp [hL_pos.ne']
                _ ≤ (17888 * 10000 : ℝ) / (10000 * 10000) := by linarith
                _ = 17888 / 10000 := by norm_num
            have hmin_eq : (3 / 16 : ℝ) * ((k : ℝ) * (((r_lo : ℝ) / 10000) / L)) ^ 2 ≤ 3 / 5 := by
              have hsq := pow_le_pow_left₀ (by positivity) hku_le 2
              norm_num at hsq; linarith
            have hku_ge : (k : ℝ) * (((r_lo : ℝ) / 10000) / L) ≤ (k : ℝ) * θ :=
              mul_le_mul_of_nonneg_left hθ_lo (Nat.cast_nonneg k)
            have hsq_mono : (3 / 16 : ℝ) * ((k : ℝ) * (((r_lo : ℝ) / 10000) / L)) ^ 2 ≤
                min ((3 / 16 : ℝ) * ((k : ℝ) * θ) ^ 2) (3 / 5) :=
              le_min (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hku_ge 2) (by norm_num)) hmin_eq
            have hs := sin_sq_half_ge_min (by positivity) (hθ_hi_N k (le_trans hk.2 hN1_le_N))
            have hrew : (3 / 16 : ℝ) * (((r_lo : ℝ) / 10000) / L) ^ 2 * (k : ℝ) ^ 2 =
                (3 / 16 : ℝ) * ((k : ℝ) * (((r_lo : ℝ) / 10000) / L)) ^ 2 := by ring
            rw [hrew]; exact le_trans hsq_mono hs
          have hsum_k2 : ((t_quad : ℝ) / 10000 * L) ^ 3 / 3 - ((t_quad : ℝ) / 10000 * L) ^ 2 / 2 -
              ((t_lo : ℝ) / 10000 * L) ^ 3 / 3 ≤ ∑ k ∈ Finset.Icc a N1, (k : ℝ) ^ 2 := by
            have ha_N1 : a ≤ N1 + 1 := by
              have h1 : (a : ℝ) ≤ (t_quad : ℝ) / 10000 * L :=
                le_trans ha_le (mul_le_mul_of_nonneg_right
                  (div_le_div_of_nonneg_right (by exact_mod_cast hlt.le) (by norm_num)) hL_pos.le)
              have : a ≤ N1 := Nat.le_floor h1
              omega
            have hsq := sum_sq_Icc_ge (a := a) (N := N1) (x := (t_quad : ℝ) / 10000 * L)
              (by positivity) (by linarith [Nat.lt_floor_add_one ((t_quad : ℝ) / 10000 * L)]) ha_N1
            have ha3 : (a : ℝ) ^ 3 ≤ ((t_lo : ℝ) / 10000 * L) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg a) ha_le 3
            linarith
          have hvol_le : ((cd - pen1 : ℕ) : ℝ) / 10000 ≤
              ((t_quad : ℝ) / 10000) ^ 3 / 3 - ((t_lo : ℝ) / 10000) ^ 3 / 3 - ((t_quad : ℝ) / 10000) ^ 2 / (2 * L) := by
            have hcd : (cd : ℝ) ≤ ((t_quad : ℝ) ^ 3 - (t_lo : ℝ) ^ 3) / (3 * 10000 * 10000) := by
              have hle3 : t_lo * t_lo * t_lo ≤ t_quad * t_quad * t_quad :=
                Nat.mul_le_mul (Nat.mul_le_mul hlt.le hlt.le) hlt.le
              have h1 : (cd : ℝ) ≤ ((t_quad * t_quad * t_quad - t_lo * t_lo * t_lo : ℕ) : ℝ) / ((3 * 10000 * 10000 : ℕ) : ℝ) :=
                nat_div_le_real _ _
              rw [Nat.cast_sub hle3] at h1; push_cast at h1
              have hrew : ((t_quad : ℝ) * (t_quad : ℝ) * (t_quad : ℝ) - (t_lo : ℝ) * (t_lo : ℝ) * (t_lo : ℝ)) / (3 * 10000 * 10000) =
                  ((t_quad : ℝ) ^ 3 - (t_lo : ℝ) ^ 3) / (3 * 10000 * 10000) := by ring
              linarith
            have hpen : (t_quad : ℝ) ^ 2 / (2 * (L_lo_s : ℝ)) ≤ (pen1 : ℝ) := by
              have h1 := real_le_ceil_div (t_quad * t_quad) (2 * L_lo_s) (by omega)
              push_cast at h1; simpa [sq] using h1
            have hpenL : ((t_quad : ℝ) / 10000) ^ 2 / (2 * L) ≤ (pen1 : ℝ) / 10000 := by
              have hL1 : (t_quad : ℝ) ^ 2 / (2 * (L * 10000)) ≤ (t_quad : ℝ) ^ 2 / (2 * (L_lo_s : ℝ)) :=
                div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
              have heq : ((t_quad : ℝ) / 10000) ^ 2 / (2 * L) = ((t_quad : ℝ) ^ 2 / (2 * (L * 10000))) / 10000 := by
                field_simp [hL_pos.ne']
              rw [heq]; linarith
            rw [Nat.cast_sub (by omega : pen1 ≤ cd)]
            have hcd_div : (cd : ℝ) / 10000 ≤ ((t_quad : ℝ) / 10000) ^ 3 / 3 - ((t_lo : ℝ) / 10000) ^ 3 / 3 := by
              have heq : (((t_quad : ℝ) ^ 3 - (t_lo : ℝ) ^ 3) / (3 * 10000 * 10000)) / 10000 =
                  ((t_quad : ℝ) / 10000) ^ 3 / 3 - ((t_lo : ℝ) / 10000) ^ 3 / 3 := by ring
              linarith
            linarith
          have hnum_le : (((3 * r_lo * r_lo * (cd - pen1)) / (16 * 10000 * 10000) : ℕ) : ℝ) / 10000 ≤
              (3 / 16 : ℝ) * ((r_lo : ℝ) / 10000) ^ 2 * (((cd - pen1 : ℕ) : ℝ) / 10000) := by
            have h1 := nat_div_le_real (3 * r_lo * r_lo * (cd - pen1)) (16 * 10000 * 10000)
            push_cast at h1
            calc _ ≤ (3 * (r_lo : ℝ) * (r_lo : ℝ) * ((cd - pen1 : ℕ) : ℝ) / (16 * 10000 * 10000)) / 10000 := by linarith
              _ = _ := by ring
          calc (((3 * r_lo * r_lo * (cd - pen1)) / (16 * 10000 * 10000) : ℕ) : ℝ) / 10000 * L
              ≤ ((3 / 16 : ℝ) * ((r_lo : ℝ) / 10000) ^ 2 * (((cd - pen1 : ℕ) : ℝ) / 10000)) * L :=
                mul_le_mul_of_nonneg_right hnum_le hL_pos.le
            _ ≤ ((3 / 16 : ℝ) * ((r_lo : ℝ) / 10000) ^ 2 *
                  (((t_quad : ℝ) / 10000) ^ 3 / 3 - ((t_lo : ℝ) / 10000) ^ 3 / 3 - ((t_quad : ℝ) / 10000) ^ 2 / (2 * L))) * L :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hvol_le (by positivity)) hL_pos.le
            _ = (3 / 16 : ℝ) * (((r_lo : ℝ) / 10000) / L) ^ 2 *
                  (((t_quad : ℝ) / 10000 * L) ^ 3 / 3 - ((t_quad : ℝ) / 10000 * L) ^ 2 / 2 - ((t_lo : ℝ) / 10000 * L) ^ 3 / 3) := by
                field_simp [hL_pos.ne']; ring
            _ ≤ (3 / 16 : ℝ) * (((r_lo : ℝ) / 10000) / L) ^ 2 * ∑ k ∈ Finset.Icc a N1, (k : ℝ) ^ 2 :=
                mul_le_mul_of_nonneg_left hsum_k2 (by positivity)
            _ = ∑ k ∈ Finset.Icc a N1, (3 / 16 : ℝ) * (((r_lo : ℝ) / 10000) / L) ^ 2 * (k : ℝ) ^ 2 := by
                rw [Finset.mul_sum]
            _ ≤ ∑ k ∈ Finset.Icc a N1, Real.sin ((k : ℝ) * θ / 2) ^ 2 := Finset.sum_le_sum hpt
      · simp only [Nat.cast_zero, zero_div, zero_mul]
        exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    -- Part 2 bound on `Icc (N2 + 1) N`
    have hpart2 : ((if t_start < t then
          (3 * (t - t_start - (10000 * 10000 + L_lo_s - 1) / L_lo_s)) / 5
        else 0 : ℕ) : ℝ) / 10000 * L ≤ ∑ k ∈ Finset.Icc (N2 + 1) N, Real.sin ((k : ℝ) * θ / 2) ^ 2 := by
      split_ifs with hlt
      · set pen2 := (10000 * 10000 + L_lo_s - 1) / L_lo_s
        by_cases hdiff : t - t_start ≤ pen2
        · have hz : t - t_start - pen2 = 0 := by omega
          rw [hz, mul_zero, Nat.zero_div]; simp only [Nat.cast_zero, zero_div, zero_mul]
          exact Finset.sum_nonneg fun _ _ => sq_nonneg _
        · have hpt : ∀ k ∈ Finset.Icc (N2 + 1) N, (3 / 5 : ℝ) ≤ Real.sin ((k : ℝ) * θ / 2) ^ 2 := by
            intro k hk; simp only [Finset.mem_Icc] at hk
            have hk_gt : (t2 : ℝ) / 10000 * L < (k : ℝ) := by
              have h1 : (t_start : ℝ) / 10000 * L < (N2 : ℝ) + 1 := Nat.lt_floor_add_one _
              have h2 : (t2 : ℝ) ≤ (t_start : ℝ) := by exact_mod_cast le_max_right t_lo t2
              have h3 : ((N2 + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
              push_cast at h3; nlinarith
            have hku_ge : 17889 / 10000 ≤ (k : ℝ) * θ := by
              have h1 : (17889 * 10000 : ℝ) ≤ (t2 : ℝ) * (r_lo : ℝ) := by
                have ha := Nat.div_add_mod (17889 * 10000 + r_lo - 1) r_lo
                have hb := Nat.mod_lt (17889 * 10000 + r_lo - 1) hr_lo_pos
                have hn : 17889 * 10000 ≤ t2 * r_lo := by dsimp only [t2]; rw [mul_comm] at ha; omega
                exact_mod_cast hn
              calc (17889 / 10000 : ℝ) = (17889 * 10000 : ℝ) / (10000 * 10000) := by norm_num
                _ ≤ ((t2 : ℝ) * (r_lo : ℝ)) / (10000 * 10000) := by linarith
                _ = ((t2 : ℝ) / 10000 * L) * (((r_lo : ℝ) / 10000) / L) := by field_simp [hL_pos.ne']
                _ ≤ (k : ℝ) * (((r_lo : ℝ) / 10000) / L) := mul_le_mul_of_nonneg_right hk_gt.le (by positivity)
                _ ≤ (k : ℝ) * θ := mul_le_mul_of_nonneg_left hθ_lo (Nat.cast_nonneg k)
            have hmin_eq : (3 / 5 : ℝ) ≤ (3 / 16 : ℝ) * ((k : ℝ) * θ) ^ 2 := by
              have hsq := pow_le_pow_left₀ (by norm_num) hku_ge 2
              norm_num at hsq; linarith
            exact le_trans (le_min hmin_eq (le_refl _)) (sin_sq_half_ge_min (by positivity) (hθ_hi_N k hk.2))
          have hpen2 : 1 / L ≤ (pen2 : ℝ) / 10000 := by
            have h1 := real_le_ceil_div (10000 * 10000) L_lo_s hL_lo_pos
            push_cast at h1
            have h2 : (10000 : ℝ) / L ≤ (10000 * 10000 : ℝ) / (L_lo_s : ℝ) := by
              rw [div_le_div_iff₀ hL_pos (by positivity)]; linarith
            have h3 : 1 / L = ((10000 : ℝ) / L) / 10000 := by ring
            linarith
          have hcard : ((t - t_start - pen2 : ℕ) : ℝ) / 10000 * L ≤ ((N - N2 : ℕ) : ℝ) := by
            have hN_ge : (t : ℝ) / 10000 * L - 1 ≤ (N : ℝ) := by linarith [Nat.lt_floor_add_one ((t : ℝ) / 10000 * L)]
            have hN2_le : (N2 : ℝ) ≤ (t_start : ℝ) / 10000 * L := Nat.floor_le (by positivity)
            have hN2_le_N : N2 ≤ N := Nat.floor_mono (mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right (by exact_mod_cast hlt.le) (by norm_num)) hL_pos.le)
            rw [Nat.cast_sub hN2_le_N, Nat.cast_sub (by omega : pen2 ≤ t - t_start), Nat.cast_sub hlt.le]
            have h1 : (pen2 : ℝ) / 10000 * L ≥ 1 := by
              have := mul_le_mul_of_nonneg_right hpen2 hL_pos.le
              rwa [one_div_mul_cancel hL_pos.ne'] at this
            nlinarith
          have hdiv5 := nat_div_le_real (3 * (t - t_start - pen2)) 5
          push_cast at hdiv5
          calc (((3 * (t - t_start - pen2)) / 5 : ℕ) : ℝ) / 10000 * L
              ≤ (3 / 5 : ℝ) * (((t - t_start - pen2 : ℕ) : ℝ) / 10000 * L) := by
                have := mul_le_mul_of_nonneg_right hdiv5 (by positivity : 0 ≤ L / 10000)
                linarith
            _ ≤ (3 / 5 : ℝ) * ((N - N2 : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hcard (by norm_num)
            _ = ∑ _k ∈ Finset.Icc (N2 + 1) N, (3 / 5 : ℝ) := by
                rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, show N + 1 - (N2 + 1) = N - N2 by omega]; ring
            _ ≤ ∑ k ∈ Finset.Icc (N2 + 1) N, Real.sin ((k : ℝ) * θ / 2) ^ 2 := Finset.sum_le_sum hpt
      · simp only [Nat.cast_zero, zero_div, zero_mul]
        exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [Nat.cast_add, add_div, add_mul]; linarith only [hpart1, hpart2, hsplit]

private lemma w2_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    2 * x / (1 + x ^ 2) ≤ 2 * y / (1 + y ^ 2) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : 2 * y * (1 + x ^ 2) - 2 * x * (1 + y ^ 2) = 2 * (y - x) * (1 - x * y) := by ring
  have h1 : 0 ≤ 1 - x * y := by nlinarith
  nlinarith

private lemma cDirCalc_sound {n j p_lo q_lo r_min_s n_over_L_s L_lo_s r_lo r_hi : ℕ} {r θ : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1)
    (hL_lo_pos : 0 < L_lo_s) (hr_lo_pos : 0 < r_lo) (hr_hi_pos : 0 < r_hi)
    (hq_lo_pos : 0 < q_lo) (hr_min_pos : 0 < r_min_s)
    (hL_ge : (L_lo_s : ℝ) / 10000 ≤ LSaddle n r)
    (hr_ge : (r_min_s : ℝ) / 10000 ≤ r)
    (hy_lo : (p_lo : ℝ) / (q_lo : ℝ) ≤ r ^ n)
    (hn_L : (n_over_L_s : ℝ) / 10000 ≤ (n : ℝ) / LSaddle n r)
    (hθ_lo : ((r_lo : ℝ) / 10000) / LSaddle n r ≤ θ)
    (hθ_hi : θ ≤ ((r_hi : ℝ) / 10000) / LSaddle n r) :
    ((cDirCalc p_lo q_lo r_min_s n_over_L_s L_lo_s j r_lo r_hi : ℕ) : ℝ) / 10000 * LSaddle n r ≤
      ∑ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1),
        (2 * r ^ k / (1 + r ^ (2 * k))) * Real.sin ((k : ℝ) * θ / 2) ^ 2 := by
  set L := LSaddle n r
  have hL_pos : 0 < L := lt_of_lt_of_le (by positivity) hL_ge
  unfold cDirCalc; dsimp only
  set a := 3 * j + 2
  set t_lo_0 := (a * 10000 * 10000 + L_lo_s - 1) / L_lo_s
  set t_cap1 := n_over_L_s - ((3 * j + 1) * 10000 * 10000 + L_lo_s - 1) / L_lo_s
  set t_cap2 := (44000 * 10000) / r_hi
  set t_hi_0 := min t_cap1 t_cap2
  split_ifs with hlt
  · set ts := abelNodes t_lo_0 t_hi_0
    set pts_n := ts.map fun ti => (ti, w2OfT p_lo q_lo r_min_s ti)
    set pts_r := pts_n.map fun p => (Nat.floor ((p.1 : ℝ) / 10000 * L), ((p.2 : ℕ) : ℝ) / 10000)
    have ha_le : (a : ℝ) ≤ (t_lo_0 : ℝ) / 10000 * L := by
      have h1 := real_le_ceil_div (a * 10000 * 10000) L_lo_s hL_lo_pos
      push_cast at h1
      have h2 : (a : ℝ) / L ≤ (t_lo_0 : ℝ) / 10000 := by
        have hL1 : (a : ℝ) * 10000 / L ≤ (a : ℝ) * 10000 * 10000 / (L_lo_s : ℝ) := by
          rw [div_le_div_iff₀ hL_pos (by positivity)]; nlinarith
        have hrew : (a : ℝ) / L = ((a : ℝ) * 10000 / L) / 10000 := by ring
        linarith
      exact (div_le_iff₀ hL_pos).mp h2
    have hlog_r : -Real.log r ≤ (1 - r) / r := by
      have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hr0)
      rw [Real.log_inv] at h1
      have h2 : r⁻¹ - 1 = (1 - r) / r := by field_simp [hr0.ne']
      linarith
    have hL_log : L * (-Real.log r) ≤ ((q_lo - p_lo : ℕ) : ℝ) / ((q_lo : ℝ) * ((r_min_s : ℝ) / 10000)) := by
      have hpq : p_lo ≤ q_lo := by
        have h1 : (p_lo : ℝ) / (q_lo : ℝ) ≤ 1 := le_trans hy_lo (pow_le_one₀ hr0.le hr1.le)
        have h2 : (p_lo : ℝ) ≤ (q_lo : ℝ) := (div_le_one (by positivity)).mp h1
        exact_mod_cast h2
      have h1mrn : 1 - r ^ n ≤ ((q_lo - p_lo : ℕ) : ℝ) / (q_lo : ℝ) := by
        rw [Nat.cast_sub hpq, sub_div, div_self (by positivity : (q_lo : ℝ) ≠ 0)]; linarith
      have h1 : L * (-Real.log r) ≤ (1 - r ^ n) / r := by
        have hL1 : L * (1 - r) = 1 - r ^ n := by unfold L LSaddle; exact div_mul_cancel₀ _ (by linarith)
        calc L * (-Real.log r) ≤ L * ((1 - r) / r) := mul_le_mul_of_nonneg_left hlog_r hL_pos.le
          _ = (L * (1 - r)) / r := by ring
          _ = (1 - r ^ n) / r := by rw [hL1]
      have h2 := le_trans h1 (div_le_div₀ (by positivity) h1mrn (by positivity) hr_ge)
      rwa [div_div] at h2
    have hti_bound : ∀ ti ∈ ts, ti ≤ t_hi_0 := by
      intro ti hti; simp only [ts, abelNodes, List.mem_map, List.mem_range] at hti
      obtain ⟨i, hi, rfl⟩ := hti
      have h1 : ((t_hi_0 - t_lo_0) * (i + 1)) / 12 ≤ t_hi_0 - t_lo_0 := by
        exact Nat.div_le_of_le_mul (by nlinarith)
      omega
    have hti_cap1 : ∀ ti ≤ t_hi_0, Nat.floor ((ti : ℝ) / 10000 * L) ≤ n - 3 * j - 1 := by
      intro ti hti
      have hle_c1 : ti ≤ t_cap1 := le_trans hti (min_le_left _ _)
      have h3j : ((3 * j + 1 : ℕ) : ℝ) ≤ (((3 * j + 1) * 10000 * 10000 + L_lo_s - 1) / L_lo_s : ℕ) / 10000 * L := by
        have h1 := real_le_ceil_div ((3 * j + 1) * 10000 * 10000) L_lo_s hL_lo_pos
        push_cast at h1
        have hL1 : ((3 * j + 1 : ℕ) : ℝ) * 10000 / L ≤ ((3 * j + 1 : ℕ) : ℝ) * 10000 * 10000 / (L_lo_s : ℝ) := by
          rw [div_le_div_iff₀ hL_pos (by positivity)]; nlinarith
        have hrew : ((3 * j + 1 : ℕ) : ℝ) / L = (((3 * j + 1 : ℕ) : ℝ) * 10000 / L) / 10000 := by ring
        have hdiv : ((3 * j + 1 : ℕ) : ℝ) / L ≤ (((3 * j + 1) * 10000 * 10000 + L_lo_s - 1) / L_lo_s : ℕ) / 10000 := by
          push_cast at hL1 hrew ⊢; linarith
        exact (div_le_iff₀ hL_pos).mp hdiv
      have hsub_nat : ((3 * j + 1) * 10000 * 10000 + L_lo_s - 1) / L_lo_s ≤ n_over_L_s := by
        by_contra hc; push Not at hc
        have htc : t_cap1 = 0 := by dsimp only [t_cap1]; omega
        have hth : t_hi_0 = 0 := by dsimp only [t_hi_0]; rw [htc]; exact Nat.zero_min _
        exact Nat.not_lt_zero t_lo_0 (hth ▸ hlt)
      have hn_ge : (n_over_L_s : ℝ) / 10000 * L ≤ (n : ℝ) := (le_div_iff₀ hL_pos).mp hn_L
      have hti_le : (ti : ℝ) / 10000 * L + ((3 * j + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
        have hti_r : (ti : ℝ) + ((((3 * j + 1) * 10000 * 10000 + L_lo_s - 1) / L_lo_s : ℕ) : ℝ) ≤ (n_over_L_s : ℝ) := by
          have : ti + ((3 * j + 1) * 10000 * 10000 + L_lo_s - 1) / L_lo_s ≤ n_over_L_s := by dsimp only [t_cap1] at hle_c1; omega
          exact_mod_cast this
        nlinarith
      have hfloor_lt : Nat.floor ((ti : ℝ) / 10000 * L) + (3 * j + 1) ≤ n := by
        have h1 : (Nat.floor ((ti : ℝ) / 10000 * L) : ℝ) ≤ (ti : ℝ) / 10000 * L := Nat.floor_le (by positivity)
        have h2 : ((Nat.floor ((ti : ℝ) / 10000 * L) + (3 * j + 1) : ℕ) : ℝ) ≤ (n : ℝ) := by
          push_cast at hti_le ⊢; linarith
        exact_mod_cast h2
      have hge1 : 3 * j + 1 < n := by
        by_cases h0 : Nat.floor ((ti : ℝ) / 10000 * L) = 0
        · have h1 : (a : ℝ) < (t_hi_0 : ℝ) / 10000 * L := by
            have : (t_lo_0 : ℝ) < (t_hi_0 : ℝ) := by exact_mod_cast hlt
            nlinarith
          have hhi_r : (t_hi_0 : ℝ) + ((((3 * j + 1) * 10000 * 10000 + L_lo_s - 1) / L_lo_s : ℕ) : ℝ) ≤ (n_over_L_s : ℝ) := by
            have : t_hi_0 + ((3 * j + 1) * 10000 * 10000 + L_lo_s - 1) / L_lo_s ≤ n_over_L_s := by
              have := min_le_left t_cap1 t_cap2; dsimp only [t_hi_0, t_cap1] at *; omega
            exact_mod_cast this
          have hlt_n : ((3 * j + 2 : ℕ) : ℝ) + ((3 * j + 1 : ℕ) : ℝ) < (n : ℝ) := by dsimp only [a] at h1; nlinarith
          have : 3 * j + 2 + (3 * j + 1) < n := by exact_mod_cast (by push_cast at hlt_n ⊢; linarith : ((3 * j + 2 + (3 * j + 1) : ℕ) : ℝ) < (n : ℝ))
          omega
        · omega
      omega
    have hti_cap2 : ∀ ti ≤ t_hi_0, ∀ k ≤ Nat.floor ((ti : ℝ) / 10000 * L), (k : ℝ) * θ ≤ 44 / 10 := by
      intro ti hti k hk
      have hle_c2 : ti ≤ t_cap2 := le_trans hti (min_le_right _ _)
      have htr : (ti : ℝ) * (r_hi : ℝ) ≤ 44000 * 10000 := by
        have h1 : t_cap2 * r_hi ≤ 44000 * 10000 := by dsimp only [t_cap2]; rw [mul_comm]; exact Nat.mul_div_le _ _
        have h2 : ti * r_hi ≤ 44000 * 10000 := le_trans (Nat.mul_le_mul_right r_hi hle_c2) h1
        exact_mod_cast h2
      have hk_r : (k : ℝ) ≤ (ti : ℝ) / 10000 * L := le_trans (by exact_mod_cast hk) (Nat.floor_le (by positivity))
      calc (k : ℝ) * θ ≤ ((ti : ℝ) / 10000 * L) * (((r_hi : ℝ) / 10000) / L) :=
            mul_le_mul hk_r hθ_hi (le_trans (by positivity) hθ_lo) (by positivity)
        _ = ((ti : ℝ) * (r_hi : ℝ)) / (10000 * 10000) := by field_simp [hL_pos.ne']
        _ ≤ (44000 * 10000 : ℝ) / (10000 * 10000) := by linarith
        _ = 44 / 10 := by norm_num
    have hw2_le : ∀ ti : ℕ, ∀ k ≤ Nat.floor ((ti : ℝ) / 10000 * L),
        ((w2OfT p_lo q_lo r_min_s ti : ℕ) : ℝ) / 10000 ≤ 2 * r ^ k / (1 + r ^ (2 * k)) := by
      intro ti k hk
      unfold w2OfT; dsimp only
      set arg_ub := (ti * (q_lo - p_lo) * 10000 + q_lo * r_min_s - 1) / (q_lo * r_min_s)
      set x_lb := expNegLb arg_ub
      have hx_le_rk : ((x_lb : ℕ) : ℝ) / 10000 ≤ r ^ k := by
        have harg : (k : ℝ) * (-Real.log r) ≤ (arg_ub : ℝ) / 10000 := by
          have hk_r : (k : ℝ) ≤ (ti : ℝ) / 10000 * L := le_trans (by exact_mod_cast hk) (Nat.floor_le (by positivity))
          have h1 : (k : ℝ) * (-Real.log r) ≤ ((ti : ℝ) / 10000) * (L * (-Real.log r)) := by
            have hlog_nn : 0 ≤ -Real.log r := by linarith [Real.log_neg hr0 hr1]
            nlinarith
          have h2 := mul_le_mul_of_nonneg_left hL_log (by positivity : 0 ≤ (ti : ℝ) / 10000)
          have hceil := real_le_ceil_div (ti * (q_lo - p_lo) * 10000) (q_lo * r_min_s) (Nat.mul_pos hq_lo_pos hr_min_pos)
          push_cast at hceil
          have hrew : ((ti : ℝ) / 10000) * (((q_lo - p_lo : ℕ) : ℝ) / ((q_lo : ℝ) * ((r_min_s : ℝ) / 10000))) =
              (((ti : ℝ) * ((q_lo - p_lo : ℕ) : ℝ) * 10000) / ((q_lo : ℝ) * (r_min_s : ℝ))) / 10000 := by
            have hq_ne : (q_lo : ℝ) ≠ 0 := by positivity
            have hr_ne : (r_min_s : ℝ) ≠ 0 := by positivity
            field_simp [hq_ne, hr_ne]
          linarith
        have hexp_rk : Real.exp (-((arg_ub : ℝ) / 10000)) ≤ r ^ k := by
          have hrk : r ^ k = Real.exp (-((k : ℝ) * (-Real.log r))) := by
            rw [show -((k : ℝ) * (-Real.log r)) = (k : ℝ) * Real.log r by ring, Real.exp_nat_mul, Real.exp_log hr0]
          rw [hrk]; exact Real.exp_le_exp.mpr (by linarith)
        exact le_trans (expNegLb_sound arg_ub) hexp_rk
      have hdiv_le : (((2 * x_lb * 10000 * 10000) / (10000 * 10000 + x_lb * x_lb) : ℕ) : ℝ) / 10000 ≤
          2 * (((x_lb : ℕ) : ℝ) / 10000) / (1 + (((x_lb : ℕ) : ℝ) / 10000) ^ 2) := by
        have h1 := nat_div_le_real (2 * x_lb * 10000 * 10000) (10000 * 10000 + x_lb * x_lb)
        push_cast at h1
        have hden : (0 : ℝ) < 10000 * 10000 + (x_lb : ℝ) * (x_lb : ℝ) := by positivity
        have hrew : (2 * (x_lb : ℝ) * 10000 * 10000 / (10000 * 10000 + (x_lb : ℝ) * (x_lb : ℝ))) / 10000 =
            2 * ((x_lb : ℝ) / 10000) / (1 + ((x_lb : ℝ) / 10000) ^ 2) := by field_simp [hden.ne']; try ring
        linarith
      have hr2k : r ^ (2 * k) = (r ^ k) ^ 2 := by rw [← pow_mul, mul_comm]
      rw [hr2k]
      exact le_trans hdiv_le (w2_mono (by positivity) hx_le_rk (pow_le_one₀ hr0.le hr1.le))
    -- Chain property of `abelNodes`
    have hch_ts : ts.IsChain (fun t1 t2 => t1 ≤ t2) := by
      have hmap : ∀ (m : ℕ) (f : ℕ → ℕ), (∀ i j, i ≤ j → f i ≤ f j) →
          ((List.range m).map f).IsChain (fun x y => x ≤ y) := by
        intro m f hf
        rw [List.isChain_iff_getElem]
        intro i hi
        simp only [List.length_map, List.length_range] at hi
        simp only [List.getElem_map, List.getElem_range]
        exact hf i (i + 1) (by omega)
      exact hmap 12 _ fun i j hij => Nat.add_le_add_left (Nat.div_le_div_right (Nat.mul_le_mul_left _ (by omega))) _
    have hch_pts_r : pts_r.IsChain (fun p q => p.1 ≤ q.1) := by
      have hcomp : pts_r = ts.map (fun (ti : ℕ) => (Nat.floor ((ti : ℝ) / 10000 * L), ((w2OfT p_lo q_lo r_min_s ti : ℕ) : ℝ) / 10000)) := by
        dsimp only [pts_r, pts_n]; rw [List.map_map]; rfl
      rw [hcomp, List.isChain_iff_getElem]
      intro i hi
      simp only [List.length_map] at hi
      simp only [List.getElem_map]
      have h1 : ts[i] ≤ ts[i + 1] := List.isChain_iff_getElem.mp hch_ts i hi
      exact Nat.floor_mono (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (by exact_mod_cast h1) (by norm_num)) hL_pos.le)
    -- Connect `abelCalcGo` to `abelSum`
    have hcalc_le : ((abelCalcGo t_lo_0 r_lo L_lo_s pts_n : ℕ) : ℝ) / 10000 * L ≤
        abelSum a (fun k => Real.sin ((k : ℝ) * θ / 2) ^ 2) pts_r := by
      have hgen : ∀ (l : List (ℕ × ℕ)), (∀ p ∈ l, p.1 ≤ t_hi_0) → l.IsChain (fun p q => q.2 ≤ p.2) →
          ((abelCalcGo t_lo_0 r_lo L_lo_s l : ℕ) : ℝ) / 10000 * L ≤
          abelSum a (fun k => Real.sin ((k : ℝ) * θ / 2) ^ 2)
            (l.map fun p => (Nat.floor ((p.1 : ℝ) / 10000 * L), ((p.2 : ℕ) : ℝ) / 10000)) := by
        intro l
        induction l with
        | nil => intro _ _; simp [abelCalcGo, abelSum]
        | cons p rest ih =>
          cases rest with
          | nil =>
            intro hle_l _
            simp only [abelCalcGo, abelSum, List.map_cons, List.map_nil]
            have hF := FDivLLb_sound (a := a) (t := p.1) (t_lo := t_lo_0) (r_lo := r_lo) (L_lo_s := L_lo_s)
              hr_lo_pos hL_lo_pos hL_ge ha_le hθ_lo (hti_cap2 p.1 (hle_l p (by simp)))
            have hdiv := nat_div_le_real (p.2 * FDivLLb p.1 t_lo_0 r_lo L_lo_s) 10000
            push_cast at hdiv
            calc (((p.2 * FDivLLb p.1 t_lo_0 r_lo L_lo_s) / 10000 : ℕ) : ℝ) / 10000 * L
                ≤ ((p.2 : ℝ) / 10000) * (((FDivLLb p.1 t_lo_0 r_lo L_lo_s : ℕ) : ℝ) / 10000 * L) := by
                  have := mul_le_mul_of_nonneg_right hdiv (by positivity : 0 ≤ L / 10000); linarith
              _ ≤ ((p.2 : ℝ) / 10000) * ∑ k ∈ Finset.Icc a (Nat.floor ((p.1 : ℝ) / 10000 * L)), Real.sin ((k : ℝ) * θ / 2) ^ 2 :=
                  mul_le_mul_of_nonneg_left hF (by positivity)
          | cons p2 rest2 =>
            intro hle_l hch_w
            have hih := ih (fun q hq => hle_l q (List.mem_cons_of_mem p hq)) (List.isChain_cons_cons.mp hch_w).2
            simp only [abelCalcGo, abelSum, List.map_cons] at hih ⊢
            have hF := FDivLLb_sound (a := a) (t := p.1) (t_lo := t_lo_0) (r_lo := r_lo) (L_lo_s := L_lo_s)
              hr_lo_pos hL_lo_pos hL_ge ha_le hθ_lo (hti_cap2 p.1 (hle_l p (by simp)))
            have hdiv := nat_div_le_real ((p.2 - p2.2) * FDivLLb p.1 t_lo_0 r_lo L_lo_s) 10000
            push_cast at hdiv
            have hw21 : p2.2 ≤ p.2 := (List.isChain_cons_cons.mp hch_w).1
            have hterm1 : ((((p.2 - p2.2) * FDivLLb p.1 t_lo_0 r_lo L_lo_s) / 10000 : ℕ) : ℝ) / 10000 * L ≤
                ((p.2 : ℝ) / 10000 - (p2.2 : ℝ) / 10000) * ∑ k ∈ Finset.Icc a (Nat.floor ((p.1 : ℝ) / 10000 * L)), Real.sin ((k : ℝ) * θ / 2) ^ 2 := by
              have hsub : ((p.2 - p2.2 : ℕ) : ℝ) / 10000 = (p.2 : ℝ) / 10000 - (p2.2 : ℝ) / 10000 := by
                rw [Nat.cast_sub hw21]; ring
              calc ((((p.2 - p2.2) * FDivLLb p.1 t_lo_0 r_lo L_lo_s) / 10000 : ℕ) : ℝ) / 10000 * L
                  ≤ (((p.2 - p2.2 : ℕ) : ℝ) / 10000) * (((FDivLLb p.1 t_lo_0 r_lo L_lo_s : ℕ) : ℝ) / 10000 * L) := by
                    have := mul_le_mul_of_nonneg_right hdiv (by positivity : 0 ≤ L / 10000); linarith
                _ = ((p.2 : ℝ) / 10000 - (p2.2 : ℝ) / 10000) * (((FDivLLb p.1 t_lo_0 r_lo L_lo_s : ℕ) : ℝ) / 10000 * L) := by rw [hsub]
                _ ≤ ((p.2 : ℝ) / 10000 - (p2.2 : ℝ) / 10000) * ∑ k ∈ Finset.Icc a (Nat.floor ((p.1 : ℝ) / 10000 * L)), Real.sin ((k : ℝ) * θ / 2) ^ 2 :=
                    mul_le_mul_of_nonneg_left hF (by rw [← hsub]; positivity)
            push_cast; linarith
      have hch_pts_n : pts_n.IsChain (fun p q => q.2 ≤ p.2) := by
        rw [show pts_n = ts.map (fun ti => (ti, w2OfT p_lo q_lo r_min_s ti)) from rfl, List.isChain_iff_getElem]
        intro i hi; simp only [List.length_map] at hi; simp only [List.getElem_map]
        exact w2OfT_anti p_lo q_lo r_min_s (List.isChain_iff_getElem.mp hch_ts i hi)
      exact hgen pts_n (fun p hp => by
        simp only [pts_n, List.mem_map] at hp; obtain ⟨ti, hti, rfl⟩ := hp; exact hti_bound ti hti) hch_pts_n
    exact le_trans hcalc_le (abelSum_le (fun _ => by positivity) (fun _ => sq_nonneg _) pts_r
      (fun p hp => by
        simp only [pts_r, pts_n, List.mem_map] at hp
        obtain ⟨_, ⟨ti, hti, rfl⟩, rfl⟩ := hp
        exact hti_cap1 ti (hti_bound ti hti))
      (fun p hp k hk => by
        simp only [pts_r, pts_n, List.mem_map] at hp
        obtain ⟨_, ⟨ti, hti, rfl⟩, rfl⟩ := hp
        exact hw2_le ti k (Finset.mem_Icc.mp hk).2)
      hch_pts_r)
  · simp only [Nat.cast_zero, zero_div, zero_mul]
    exact Finset.sum_nonneg fun _ _ => by positivity


private lemma cCsCalc_sound {n j r_min_s om_lo_s ra_fac_s rb_max_s ratio_b_n_s r_lo : ℕ} {r θ : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1)
    (hL_ge : 206 / 10 ≤ LSaddle n r)
    (hr_lo_le : (r_lo : ℝ) / 10000 ≤ 12)
    (hθ_lo : ((r_lo : ℝ) / 10000) / LSaddle n r ≤ θ) (hθ_hi : θ ≤ Real.pi)
    (hr_ge : (r_min_s : ℝ) / 10000 ≤ r)
    (hom_le : (om_lo_s : ℝ) / 10000 ≤ 1 - r ^ n)
    (hra_le : (ra_fac_s : ℝ) / 10000 ≤ r ^ (3 * j + 2) / (1 + r ^ (2 * (3 * j + 2))))
    (hrb_ge : r ^ (n - 3 * j - 1 + 1 - (3 * j + 2)) ≤ (rb_max_s : ℝ) / 10000)
    (hrat_le : (ratio_b_n_s : ℝ) / 10000 ≤ (1 - r ^ (n - 3 * j - 1 + 1 - (3 * j + 2))) / (1 - r ^ n)) :
    ((cCsCalc r_min_s om_lo_s ra_fac_s rb_max_s ratio_b_n_s r_lo : ℕ) : ℝ) / 10000 * LSaddle n r ≤
      ∑ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1),
        (2 * r ^ k / (1 + r ^ (2 * k))) * Real.sin ((k : ℝ) * θ / 2) ^ 2 := by
  set L := LSaddle n r
  have hL_pos : 0 < L := by linarith
  have h1mr : 0 < 1 - r := by linarith
  have h1mrn : 0 < 1 - r ^ n := by
    have : 0 < L * (1 - r) := mul_pos hL_pos h1mr
    have hL1 : L * (1 - r) = 1 - r ^ n := by unfold L LSaddle; exact div_mul_cancel₀ _ h1mr.ne'
    linarith
  unfold cCsCalc; dsimp only
  set term_sin := (121 * r_min_s * r_lo * r_lo) / (144 * 10000)
  set den_lb := isqrtFloor (om_lo_s * om_lo_s + term_sin)
  split_ifs with hden_pos
  · set sub_cs := ((10000 + rb_max_s) * 10000 + den_lb - 1) / den_lb
    by_cases hs0 : ratio_b_n_s ≤ sub_cs
    · have hz : ratio_b_n_s - sub_cs = 0 := by omega
      rw [hz, mul_zero, Nat.zero_div]; simp only [Nat.cast_zero, zero_div, zero_mul]
      exact Finset.sum_nonneg fun _ _ => by positivity
    · set m := n - 3 * j - 1 + 1 - (3 * j + 2)
      have hq_lb : (den_lb : ℝ) / 10000 ≤ L * ‖(1 : ℂ) - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ := by
        have hsin := sin_half_ge_of_ge hL_ge (by positivity) hr_lo_le hθ_lo hθ_hi
        have hLsin : (11 / 24 : ℝ) * ((r_lo : ℝ) / 10000) ≤ L * Real.sin (θ / 2) := by
          have := mul_le_mul_of_nonneg_left hsin hL_pos.le
          have hrew : L * ((11 / 24 : ℝ) * ((r_lo : ℝ) / 10000 / L)) = (11 / 24 : ℝ) * ((r_lo : ℝ) / 10000) := by
            field_simp [hL_pos.ne']
          linarith
        have hsq_eq : (L * ‖(1 : ℂ) - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖) ^ 2 =
            (1 - r ^ n) ^ 2 + 4 * r * (L * Real.sin (θ / 2)) ^ 2 := by
          rw [mul_pow, norm_one_sub_q_sq r θ]
          have hL1 : L * (1 - r) = 1 - r ^ n := by unfold L LSaddle; exact div_mul_cancel₀ _ h1mr.ne'
          calc L ^ 2 * ((1 - r) ^ 2 + 4 * r * Real.sin (θ / 2) ^ 2)
              = (L * (1 - r)) ^ 2 + 4 * r * (L * Real.sin (θ / 2)) ^ 2 := by ring
            _ = _ := by rw [hL1]
        have hts_le : (term_sin : ℝ) / (10000 * 10000) ≤ 4 * r * (L * Real.sin (θ / 2)) ^ 2 := by
          have h1 := nat_div_le_real (121 * r_min_s * r_lo * r_lo) (144 * 10000)
          push_cast at h1
          have h2 : 4 * ((r_min_s : ℝ) / 10000) * ((11 / 24 : ℝ) * ((r_lo : ℝ) / 10000)) ^ 2 ≤
              4 * r * (L * Real.sin (θ / 2)) ^ 2 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hr_ge (by norm_num))
              (pow_le_pow_left₀ (by positivity) hLsin 2) (by positivity) (by positivity)
          have hrew : (121 * (r_min_s : ℝ) * (r_lo : ℝ) * (r_lo : ℝ) / (144 * 10000)) / (10000 * 10000) =
              4 * ((r_min_s : ℝ) / 10000) * ((11 / 24 : ℝ) * ((r_lo : ℝ) / 10000)) ^ 2 := by ring
          linarith
        have hom_sq : ((om_lo_s : ℝ) / 10000) ^ 2 ≤ (1 - r ^ n) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hom_le 2
        have hden_sq : ((den_lb : ℝ) / 10000) ^ 2 ≤ (L * ‖(1 : ℂ) - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖) ^ 2 := by
          have h1 : (den_lb : ℝ) ^ 2 ≤ ((om_lo_s * om_lo_s + term_sin : ℕ) : ℝ) := by
            have : den_lb * den_lb ≤ om_lo_s * om_lo_s + term_sin := isqrtFloor_sq_le _
            have hr : (den_lb : ℝ) * (den_lb : ℝ) ≤ ((om_lo_s * om_lo_s + term_sin : ℕ) : ℝ) := by exact_mod_cast this
            linarith [sq (den_lb : ℝ)]
          push_cast at h1
          rw [hsq_eq, div_pow]
          have hrew : ((om_lo_s : ℝ) * (om_lo_s : ℝ) + (term_sin : ℝ)) / 10000 ^ 2 =
              ((om_lo_s : ℝ) / 10000) ^ 2 + (term_sin : ℝ) / (10000 * 10000) := by ring
          linarith
        nlinarith only [hden_sq, show 0 ≤ (den_lb : ℝ) / 10000 by positivity,
          mul_nonneg hL_pos.le (norm_nonneg ((1 : ℂ) - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))]
      have hsub_ge : (1 + r ^ m) / (L * ‖(1 : ℂ) - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖) ≤
          (sub_cs : ℝ) / 10000 := by
        have h1 : (1 + r ^ m) / (L * ‖(1 : ℂ) - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖) ≤
            ((10000 + rb_max_s : ℕ) : ℝ) / 10000 / ((den_lb : ℝ) / 10000) := by
          apply div_le_div₀ (by positivity) _ (by positivity) hq_lb
          push_cast; linarith
        have hceil := real_le_ceil_div ((10000 + rb_max_s) * 10000) den_lb hden_pos
        push_cast at hceil
        have hrew : ((10000 + (rb_max_s : ℝ)) / 10000) / ((den_lb : ℝ) / 10000) =
            (((10000 + (rb_max_s : ℝ)) * 10000) / (den_lb : ℝ)) / 10000 := by field_simp [(by positivity : (den_lb : ℝ) ≠ 0)]
        push_cast at h1; linarith
      have hs_le : ((ratio_b_n_s - sub_cs : ℕ) : ℝ) / 10000 ≤
          (1 - r ^ m) / (1 - r ^ n) - (1 + r ^ m) / (L * ‖(1 : ℂ) - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖) := by
        rw [Nat.cast_sub (by omega : sub_cs ≤ ratio_b_n_s)]; linarith
      have hdiv := nat_div_le_real (ra_fac_s * (ratio_b_n_s - sub_cs)) 10000
      push_cast at hdiv
      have hprod_le : (((ra_fac_s * (ratio_b_n_s - sub_cs)) / 10000 : ℕ) : ℝ) / 10000 ≤
          (r ^ (3 * j + 2) / (1 + r ^ (2 * (3 * j + 2)))) *
            ((1 - r ^ m) / (1 - r ^ n) - (1 + r ^ m) / (L * ‖(1 : ℂ) - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖)) := by
        calc _ ≤ ((ra_fac_s : ℝ) / 10000) * (((ratio_b_n_s - sub_cs : ℕ) : ℝ) / 10000) := by linarith
          _ ≤ (r ^ (3 * j + 2) / (1 + r ^ (2 * (3 * j + 2)))) *
                ((1 - r ^ m) / (1 - r ^ n) - (1 + r ^ m) / (L * ‖(1 : ℂ) - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖)) :=
              mul_le_mul hra_le hs_le (by positivity) (by positivity)
      have hmul_L := mul_le_mul_of_nonneg_right hprod_le hL_pos.le
      have hrew_L : (r ^ (3 * j + 2) / (1 + r ^ (2 * (3 * j + 2)))) *
            ((1 - r ^ m) / (1 - r ^ n) - (1 + r ^ m) / (L * ‖(1 : ℂ) - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖)) * L =
          (r ^ (3 * j + 2) / (1 + r ^ (2 * (3 * j + 2)))) *
            ((1 - r ^ m) / (1 - r) - (1 + r ^ m) / ‖(1 : ℂ) - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖) := by
        have hL1 : L / (1 - r ^ n) = 1 / (1 - r) := by
          unfold L LSaddle; field_simp [h1mr.ne', h1mrn.ne']
        have hq_ne : ‖(1 : ℂ) - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ ≠ 0 := by
          have : 0 < L * ‖(1 : ℂ) - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ := lt_of_lt_of_le (by positivity) hq_lb
          intro h0; rw [h0, mul_zero] at this; linarith
        calc _ = (r ^ (3 * j + 2) / (1 + r ^ (2 * (3 * j + 2)))) *
              ((1 - r ^ m) * (L / (1 - r ^ n)) - (1 + r ^ m) * (L / (L * ‖(1 : ℂ) - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖))) := by ring
          _ = _ := by rw [hL1]; field_simp [hL_pos.ne', hq_ne]
      rw [hrew_L] at hmul_L
      exact le_trans hmul_L (sum_r_pow_sin_sq_ge hr0 hr1 θ)
  · simp only [Nat.cast_zero, zero_div, zero_mul]
    exact Finset.sum_nonneg fun _ _ => by positivity

private lemma binContrib_sound {L_lo_s L_hi_s sqL_lo sqL_hi sqrt_fac_s r_lo r_hi c_bin : ℕ} {L : ℝ}
    (hL_lo_pos : 0 < L_lo_s) (hr_le : r_lo ≤ r_hi)
    (hsqL_lo : sqL_lo = isqrtCeil (L_lo_s * 10000)) (hsqL_hi : sqL_hi = isqrtCeil (L_hi_s * 10000))
    (hL_lo : (L_lo_s : ℝ) / 10000 ≤ L) (hL_hi : L ≤ (L_hi_s : ℝ) / 10000) :
    ((sqrt_fac_s : ℝ) / 10000) * (L * Real.sqrt L) *
      (2 * (((r_hi : ℝ) / 10000 - (r_lo : ℝ) / 10000) / L) * Real.exp (-((c_bin : ℝ) / 10000 * L))) ≤
      ((binContrib L_lo_s L_hi_s sqL_lo sqL_hi sqrt_fac_s r_lo r_hi c_bin : ℕ) : ℝ) / 10000 := by
  subst hsqL_lo hsqL_hi
  have hL_pos : 0 < L := lt_of_lt_of_le (by positivity) hL_lo
  have hcancel : ((sqrt_fac_s : ℝ) / 10000) * (L * Real.sqrt L) *
      (2 * (((r_hi : ℝ) / 10000 - (r_lo : ℝ) / 10000) / L) * Real.exp (-((c_bin : ℝ) / 10000 * L))) =
      ((sqrt_fac_s : ℝ) / 10000) * 2 * (((r_hi - r_lo : ℕ) : ℝ) / 10000) *
        (Real.sqrt L * Real.exp (-((c_bin : ℝ) / 10000 * L))) := by
    rw [Nat.cast_sub hr_le]; field_simp [hL_pos.ne']
  rw [hcancel]
  have hpk := sqrt_mul_exp_peak_le (by positivity : (0 : ℝ) < (L_lo_s : ℝ) / 10000) hL_lo hL_hi (by positivity : (0 : ℝ) ≤ (c_bin : ℝ) / 10000)
  unfold binContrib; dsimp only
  have hcond1 : (50000000 ≤ c_bin * L_lo_s) ↔ (1 / 2 ≤ ((c_bin : ℝ) / 10000) * ((L_lo_s : ℝ) / 10000)) := by
    constructor
    · intro h; have : (50000000 : ℝ) ≤ (c_bin : ℝ) * (L_lo_s : ℝ) := by exact_mod_cast h
      linarith
    · intro h; have : (50000000 : ℝ) ≤ (c_bin : ℝ) * (L_lo_s : ℝ) := by linarith
      exact_mod_cast this
  have hcond2 : (c_bin * L_hi_s ≤ 50000000) ↔ (((c_bin : ℝ) / 10000) * ((L_hi_s : ℝ) / 10000) ≤ 1 / 2) := by
    constructor
    · intro h; have : (c_bin : ℝ) * (L_hi_s : ℝ) ≤ 50000000 := by exact_mod_cast h
      linarith
    · intro h; have : (c_bin : ℝ) * (L_hi_s : ℝ) ≤ 50000000 := by linarith
      exact_mod_cast this
  have hfinish : ∀ (sqL_ub den_e : ℕ), 0 < den_e →
      Real.sqrt L * Real.exp (-((c_bin : ℝ) / 10000 * L)) ≤ ((sqL_ub : ℝ) / 10000) / ((den_e : ℝ) / 10000) →
      ((sqrt_fac_s : ℝ) / 10000) * 2 * (((r_hi - r_lo : ℕ) : ℝ) / 10000) *
        (Real.sqrt L * Real.exp (-((c_bin : ℝ) / 10000 * L))) ≤
      (((sqrt_fac_s * 2 * (r_hi - r_lo) * sqL_ub + 10000 * den_e - 1) / (10000 * den_e) : ℕ) : ℝ) / 10000 := by
    intro sqL_ub den_e hde hle_pk
    have hceil := real_le_ceil_div (sqrt_fac_s * 2 * (r_hi - r_lo) * sqL_ub) (10000 * den_e) (by positivity)
    push_cast at hceil
    calc _ ≤ ((sqrt_fac_s : ℝ) / 10000) * 2 * (((r_hi - r_lo : ℕ) : ℝ) / 10000) * (((sqL_ub : ℝ) / 10000) / ((den_e : ℝ) / 10000)) :=
          mul_le_mul_of_nonneg_left hle_pk (by positivity)
      _ = ((sqrt_fac_s : ℝ) * 2 * ((r_hi - r_lo : ℕ) : ℝ) * (sqL_ub : ℝ) / (10000 * (den_e : ℝ))) / 10000 := by
          field_simp [(by positivity : (den_e : ℝ) ≠ 0)]
      _ ≤ _ := by linarith
  by_cases h1 : 50000000 ≤ c_bin * L_lo_s
  · rw [if_pos h1]
    rw [if_pos (hcond1.mp h1)] at hpk
    apply hfinish _ _ (expPosLb_pos _)
    refine le_trans hpk (div_le_div₀ (by positivity) ?_ (div_pos (by exact_mod_cast expPosLb_pos _) (by norm_num)) ?_)
    · have hs := sqrt_le_isqrtCeil (L_lo_s * 10000) (x := (L_lo_s : ℝ) * 10000) (by positivity) (by push_cast; exact le_refl _)
      have heq : Real.sqrt ((L_lo_s : ℝ) / 10000) = Real.sqrt ((L_lo_s : ℝ) * 10000) / 10000 := by
        rw [show (L_lo_s : ℝ) / 10000 = ((L_lo_s : ℝ) * 10000) / (10000 ^ 2) by ring,
          Real.sqrt_div (by positivity), Real.sqrt_sq (by norm_num)]
      rw [heq]; linarith
    · refine le_trans (expPosLb_sound _) (Real.exp_le_exp.mpr ?_)
      have hdiv := nat_div_le_real (c_bin * L_lo_s) 10000; push_cast at hdiv; linarith
  · rw [if_neg h1]
    rw [if_neg (mt hcond1.mpr h1)] at hpk
    by_cases h2 : c_bin * L_hi_s ≤ 50000000
    · rw [if_pos h2]
      rw [if_pos (hcond2.mp h2)] at hpk
      apply hfinish _ _ (expPosLb_pos _)
      refine le_trans hpk (div_le_div₀ (by positivity) ?_ (div_pos (by exact_mod_cast expPosLb_pos _) (by norm_num)) ?_)
      · have hs := sqrt_le_isqrtCeil (L_hi_s * 10000) (x := (L_hi_s : ℝ) * 10000) (by positivity) (by push_cast; exact le_refl _)
        have heq : Real.sqrt ((L_hi_s : ℝ) / 10000) = Real.sqrt ((L_hi_s : ℝ) * 10000) / 10000 := by
          rw [show (L_hi_s : ℝ) / 10000 = ((L_hi_s : ℝ) * 10000) / (10000 ^ 2) by ring,
            Real.sqrt_div (by positivity), Real.sqrt_sq (by norm_num)]
        rw [heq]; linarith
      · refine le_trans (expPosLb_sound _) (Real.exp_le_exp.mpr ?_)
        have hdiv := nat_div_le_real (c_bin * L_hi_s) 10000; push_cast at hdiv; linarith
    · rw [if_neg h2]
      rw [if_neg (mt hcond2.mpr h2)] at hpk
      have hc_pos : 0 < c_bin := by
        by_contra h0; push Not at h0; have : c_bin = 0 := by omega
        subst this; simp at h2
      apply hfinish _ _ (by norm_num)
      refine le_trans hpk (div_le_div_of_nonneg_right ?_ (by norm_num))
      set L_pk_ub := (100000000 + 2 * c_bin - 1) / (2 * c_bin)
      have hpk_le : 1 / (2 * ((c_bin : ℝ) / 10000)) ≤ (L_pk_ub : ℝ) / 10000 := by
        have hceil := real_le_ceil_div 100000000 (2 * c_bin) (by omega)
        push_cast at hceil
        have hrew : 1 / (2 * ((c_bin : ℝ) / 10000)) = (100000000 / (2 * (c_bin : ℝ))) / 10000 := by
          field_simp [(by positivity : (c_bin : ℝ) ≠ 0)]; try ring
        linarith
      have h1 : Real.sqrt (1 / (2 * ((c_bin : ℝ) / 10000))) ≤ Real.sqrt ((L_pk_ub : ℝ) / 10000) :=
        Real.sqrt_le_sqrt hpk_le
      have hs := sqrt_le_isqrtCeil (L_pk_ub * 10000) (x := (L_pk_ub : ℝ) * 10000) (by positivity) (by push_cast; exact le_refl _)
      have heq : Real.sqrt ((L_pk_ub : ℝ) / 10000) = Real.sqrt ((L_pk_ub : ℝ) * 10000) / 10000 := by
        rw [show (L_pk_ub : ℝ) / 10000 = ((L_pk_ub : ℝ) * 10000) / (10000 ^ 2) by ring,
          Real.sqrt_div (by positivity), Real.sqrt_sq (by norm_num)]
      linarith

private lemma tailContrib_sound {L_lo_s L_hi_s sqL_lo sqL_hi sqrt_fac_s c_tail : ℕ} {L : ℝ}
    (hL_lo_pos : 0 < L_lo_s)
    (hsqL_lo : sqL_lo = isqrtCeil (L_lo_s * 10000)) (hsqL_hi : sqL_hi = isqrtCeil (L_hi_s * 10000))
    (hL_lo : (L_lo_s : ℝ) / 10000 ≤ L) (hL_hi : L ≤ (L_hi_s : ℝ) / 10000) :
    ((sqrt_fac_s : ℝ) / 10000) * (L * Real.sqrt L) * (2 * Real.pi * Real.exp (-((c_tail : ℝ) / 10000 * L))) ≤
      ((tailContrib L_lo_s L_hi_s sqL_lo sqL_hi sqrt_fac_s c_tail : ℕ) : ℝ) / 10000 := by
  subst hsqL_lo hsqL_hi
  have hpi : 2 * Real.pi ≤ 62832 / 10000 := by linarith [Real.pi_lt_d4]
  have hpk := L32_mul_exp_peak_le (by positivity : (0 : ℝ) < (L_lo_s : ℝ) / 10000) hL_lo hL_hi (by positivity : (0 : ℝ) ≤ (c_tail : ℝ) / 10000)
  unfold tailContrib; dsimp only
  have hcond1 : (150000000 ≤ c_tail * L_lo_s) ↔ (3 / 2 ≤ ((c_tail : ℝ) / 10000) * ((L_lo_s : ℝ) / 10000)) := by
    constructor
    · intro h; have : (150000000 : ℝ) ≤ (c_tail : ℝ) * (L_lo_s : ℝ) := by exact_mod_cast h
      linarith
    · intro h; have : (150000000 : ℝ) ≤ (c_tail : ℝ) * (L_lo_s : ℝ) := by linarith
      exact_mod_cast this
  have hcond2 : (c_tail * L_hi_s ≤ 150000000) ↔ (((c_tail : ℝ) / 10000) * ((L_hi_s : ℝ) / 10000) ≤ 3 / 2) := by
    constructor
    · intro h; have : (c_tail : ℝ) * (L_hi_s : ℝ) ≤ 150000000 := by exact_mod_cast h
      linarith
    · intro h; have : (c_tail : ℝ) * (L_hi_s : ℝ) ≤ 150000000 := by linarith
      exact_mod_cast this
  have hL32_ub : ∀ X : ℕ, ((X : ℝ) / 10000) * Real.sqrt ((X : ℝ) / 10000) ≤
      (((X * isqrtCeil (X * 10000) + 9999) / 10000 : ℕ) : ℝ) / 10000 := by
    intro X
    have hs := sqrt_le_isqrtCeil (X * 10000) (x := (X : ℝ) * 10000) (by positivity) (by push_cast; exact le_refl _)
    have heq : Real.sqrt ((X : ℝ) / 10000) = Real.sqrt ((X : ℝ) * 10000) / 10000 := by
      rw [show (X : ℝ) / 10000 = ((X : ℝ) * 10000) / (10000 ^ 2) by ring,
        Real.sqrt_div (by positivity), Real.sqrt_sq (by norm_num)]
    have hceil := real_le_ceil_div (X * isqrtCeil (X * 10000)) 10000 (by norm_num)
    push_cast at hceil
    calc ((X : ℝ) / 10000) * Real.sqrt ((X : ℝ) / 10000)
        ≤ ((X : ℝ) / 10000) * ((isqrtCeil (X * 10000) : ℝ) / 10000) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity); rw [heq]; linarith
      _ = (((X : ℝ) * (isqrtCeil (X * 10000) : ℝ)) / 10000) / 10000 := by ring
      _ ≤ _ := by linarith
  have hfinish : ∀ (L32_ub den_e_t : ℕ), 0 < den_e_t →
      L * Real.sqrt L * Real.exp (-((c_tail : ℝ) / 10000 * L)) ≤ ((L32_ub : ℝ) / 10000) / ((den_e_t : ℝ) / 10000) →
      ((sqrt_fac_s : ℝ) / 10000) * (L * Real.sqrt L) * (2 * Real.pi * Real.exp (-((c_tail : ℝ) / 10000 * L))) ≤
      (((sqrt_fac_s * 62832 * L32_ub + 10000 * den_e_t - 1) / (10000 * den_e_t) : ℕ) : ℝ) / 10000 := by
    intro L32_ub den_e_t hde hle_pk
    have hceil := real_le_ceil_div (sqrt_fac_s * 62832 * L32_ub) (10000 * den_e_t) (by positivity)
    push_cast at hceil
    have hL_nn : 0 ≤ L := le_trans (by positivity) hL_lo
    calc ((sqrt_fac_s : ℝ) / 10000) * (L * Real.sqrt L) * (2 * Real.pi * Real.exp (-((c_tail : ℝ) / 10000 * L)))
        = ((sqrt_fac_s : ℝ) / 10000) * (2 * Real.pi) * (L * Real.sqrt L * Real.exp (-((c_tail : ℝ) / 10000 * L))) := by ring
      _ ≤ ((sqrt_fac_s : ℝ) / 10000) * (62832 / 10000) * (((L32_ub : ℝ) / 10000) / ((den_e_t : ℝ) / 10000)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpi (by positivity)) hle_pk (by positivity) (by positivity)
      _ = ((sqrt_fac_s : ℝ) * 62832 * (L32_ub : ℝ) / (10000 * (den_e_t : ℝ))) / 10000 := by
          field_simp [(by positivity : (den_e_t : ℝ) ≠ 0)]
      _ ≤ _ := by linarith
  by_cases h1 : 150000000 ≤ c_tail * L_lo_s
  · rw [if_pos h1]
    rw [if_pos (hcond1.mp h1)] at hpk
    apply hfinish _ _ (expPosLb_pos _)
    refine le_trans hpk (div_le_div₀ (by positivity) (hL32_ub L_lo_s) (div_pos (by exact_mod_cast expPosLb_pos _) (by norm_num)) ?_)
    refine le_trans (expPosLb_sound _) (Real.exp_le_exp.mpr ?_)
    have hdiv := nat_div_le_real (c_tail * L_lo_s) 10000; push_cast at hdiv; linarith
  · rw [if_neg h1]
    rw [if_neg (mt hcond1.mpr h1)] at hpk
    by_cases h2 : c_tail * L_hi_s ≤ 150000000
    · rw [if_pos h2]
      rw [if_pos (hcond2.mp h2)] at hpk
      apply hfinish _ _ (expPosLb_pos _)
      refine le_trans hpk (div_le_div₀ (by positivity) (hL32_ub L_hi_s) (div_pos (by exact_mod_cast expPosLb_pos _) (by norm_num)) ?_)
      refine le_trans (expPosLb_sound _) (Real.exp_le_exp.mpr ?_)
      have hdiv := nat_div_le_real (c_tail * L_hi_s) 10000; push_cast at hdiv; linarith
    · rw [if_neg h2]
      rw [if_neg (mt hcond2.mpr h2)] at hpk
      have hc_pos : 0 < c_tail := by
        by_contra h0; push Not at h0; have : c_tail = 0 := by omega
        subst this; simp at h2
      apply hfinish _ _ (by norm_num)
      refine le_trans hpk (div_le_div_of_nonneg_right ?_ (by norm_num))
      set L_pk_ub := (300000000 + 2 * c_tail - 1) / (2 * c_tail)
      have hpk_le : 3 / (2 * ((c_tail : ℝ) / 10000)) ≤ (L_pk_ub : ℝ) / 10000 := by
        have hceil := real_le_ceil_div 300000000 (2 * c_tail) (by omega)
        push_cast at hceil
        have hrew : 3 / (2 * ((c_tail : ℝ) / 10000)) = (300000000 / (2 * (c_tail : ℝ))) / 10000 := by
          field_simp [(by positivity : (c_tail : ℝ) ≠ 0)]; try ring
        linarith
      exact le_trans (mul_le_mul hpk_le (Real.sqrt_le_sqrt hpk_le) (Real.sqrt_nonneg _) (by positivity)) (hL32_ub L_pk_ub)

private lemma sumBinsGo_sound {n j p_lo q_lo r_min_s n_over_L_s L_lo_s L_hi_s sqL_lo sqL_hi sqrt_fac_s om_lo_s ra_fac_s rb_max_s ratio_b_n_s : ℕ} {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1)
    (hL_lo_pos : 0 < L_lo_s) (hq_lo_pos : 0 < q_lo) (hr_min_pos : 0 < r_min_s)
    (hsqL_lo : sqL_lo = isqrtCeil (L_lo_s * 10000)) (hsqL_hi : sqL_hi = isqrtCeil (L_hi_s * 10000))
    (hL_206 : 206 / 10 ≤ LSaddle n r)
    (hL_lo : (L_lo_s : ℝ) / 10000 ≤ LSaddle n r) (hL_hi : LSaddle n r ≤ (L_hi_s : ℝ) / 10000)
    (hr_ge : (r_min_s : ℝ) / 10000 ≤ r)
    (hy_lo : (p_lo : ℝ) / (q_lo : ℝ) ≤ r ^ n)
    (hn_L : (n_over_L_s : ℝ) / 10000 ≤ (n : ℝ) / LSaddle n r)
    (hom_le : (om_lo_s : ℝ) / 10000 ≤ 1 - r ^ n)
    (hra_le : (ra_fac_s : ℝ) / 10000 ≤ r ^ (3 * j + 2) / (1 + r ^ (2 * (3 * j + 2))))
    (hrb_ge : r ^ (n - 3 * j - 1 + 1 - (3 * j + 2)) ≤ (rb_max_s : ℝ) / 10000)
    (hrat_le : (ratio_b_n_s : ℝ) / 10000 ≤ (1 - r ^ (n - 3 * j - 1 + 1 - (3 * j + 2))) / (1 - r ^ n)) :
    ∀ (es : List ℕ) (e0 : ℕ) (rest : List ℕ), es = e0 :: rest →
      (∀ e ∈ es, 0 < e ∧ e ≤ 120000) →
      es.IsChain (fun a b => a ≤ b) →
      ((sqrt_fac_s : ℝ) / 10000) * (LSaddle n r * Real.sqrt (LSaddle n r)) *
        (2 * ∫ θ in (((e0 : ℝ) / 10000) / LSaddle n r)..Real.pi, Gfn n j r θ) ≤
      ((sumBinsGo p_lo q_lo r_min_s n_over_L_s L_lo_s L_hi_s sqL_lo sqL_hi sqrt_fac_s om_lo_s ra_fac_s rb_max_s ratio_b_n_s j es : ℕ) : ℝ) / 10000 := by
  set L := LSaddle n r
  have hL_pos : 0 < L := by linarith
  intro es
  induction es with
  | nil => intro _ _ h; cases h
  | cons r_lo rest ih =>
    intro e0 rest' heq hmem hch
    cases heq
    cases rest with
    | nil =>
      simp only [sumBinsGo]
      set c_tail := cCsCalc r_min_s om_lo_s ra_fac_s rb_max_s ratio_b_n_s r_lo
      have hr_lo_le : (r_lo : ℝ) / 10000 ≤ 12 := by
        have h1 := (hmem r_lo (by simp)).2
        have h2 : (r_lo : ℝ) ≤ 120000 := by exact_mod_cast h1
        linarith
      have hr_lo_pi : ((r_lo : ℝ) / 10000) / L ≤ Real.pi := by
        have h1 : ((r_lo : ℝ) / 10000) / L ≤ 12 / (206 / 10) := div_le_div₀ (by norm_num) hr_lo_le (by norm_num) hL_206
        linarith [Real.pi_gt_three]
      have hpt : ∀ θ ∈ Set.Icc (((r_lo : ℝ) / 10000) / L) Real.pi,
          Gfn n j r θ ≤ Real.exp (-((c_tail : ℝ) / 10000 * L)) := by
        intro θ hθ
        refine le_trans (Gfn_le_exp hr0.le hr1.le θ) (Real.exp_le_exp.mpr ?_)
        have hcs := cCsCalc_sound hr0 hr1 hL_206 hr_lo_le hθ.1 hθ.2 hr_ge hom_le hra_le hrb_ge hrat_le
        linarith
      have hint := intervalIntegral.integral_mono_on hr_lo_pi
        ((Gfn_continuous n j r).intervalIntegrable _ _) (intervalIntegrable_const (μ := MeasureTheory.volume)) hpt
      rw [intervalIntegral.integral_const, smul_eq_mul] at hint
      have h2int : 2 * ∫ θ in (((r_lo : ℝ) / 10000) / L)..Real.pi, Gfn n j r θ ≤
          2 * Real.pi * Real.exp (-((c_tail : ℝ) / 10000 * L)) := by
        have h1 : Real.pi - ((r_lo : ℝ) / 10000) / L ≤ Real.pi := by linarith [show (0 : ℝ) ≤ ((r_lo : ℝ) / 10000) / L by positivity]
        nlinarith [Real.exp_pos (-((c_tail : ℝ) / 10000 * L))]
      exact le_trans (mul_le_mul_of_nonneg_left h2int (by positivity))
        (tailContrib_sound hL_lo_pos hsqL_lo hsqL_hi hL_lo hL_hi)
    | cons r_hi rest2 =>
      have hle12 : r_lo ≤ r_hi := (List.isChain_cons_cons.mp hch).1
      have hih := ih r_hi rest2 rfl (fun e he => hmem e (List.mem_cons_of_mem r_lo he)) (List.isChain_cons_cons.mp hch).2
      have hr_lo_pos : 0 < r_lo := (hmem r_lo (by simp)).1
      have hr_hi_pos : 0 < r_hi := (hmem r_hi (by simp)).1
      have hr_lo_le : (r_lo : ℝ) / 10000 ≤ 12 := by
        have h1 := (hmem r_lo (by simp)).2
        have h2 : (r_lo : ℝ) ≤ 120000 := by exact_mod_cast h1
        linarith
      have hr_hi_pi : ((r_hi : ℝ) / 10000) / L ≤ Real.pi := by
        have h1 : (r_hi : ℝ) / 10000 ≤ 12 := by
          have h1a := (hmem r_hi (by simp)).2
          have h1b : (r_hi : ℝ) ≤ 120000 := by exact_mod_cast h1a
          linarith
        have h2 : ((r_hi : ℝ) / 10000) / L ≤ 12 / (206 / 10) := div_le_div₀ (by norm_num) h1 (by norm_num) hL_206
        linarith [Real.pi_gt_three]
      have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
        ((Gfn_continuous n j r).intervalIntegrable (((r_lo : ℝ) / 10000) / L) (((r_hi : ℝ) / 10000) / L))
        ((Gfn_continuous n j r).intervalIntegrable (((r_hi : ℝ) / 10000) / L) Real.pi)
      set c_cs := cCsCalc r_min_s om_lo_s ra_fac_s rb_max_s ratio_b_n_s r_lo
      set c_bin := if 800000000 ≤ c_cs * L_lo_s then c_cs
        else max (cDirCalc p_lo q_lo r_min_s n_over_L_s L_lo_s j r_lo r_hi) c_cs
      have hpt : ∀ θ ∈ Set.Icc (((r_lo : ℝ) / 10000) / L) (((r_hi : ℝ) / 10000) / L),
          Gfn n j r θ ≤ Real.exp (-((c_bin : ℝ) / 10000 * L)) := by
        intro θ hθ
        refine le_trans (Gfn_le_exp hr0.le hr1.le θ) (Real.exp_le_exp.mpr ?_)
        have h2 := cCsCalc_sound hr0 hr1 hL_206 hr_lo_le hθ.1 (le_trans hθ.2 hr_hi_pi)
          hr_ge hom_le hra_le hrb_ge hrat_le
        dsimp only [c_bin]; split_ifs
        · linarith
        · have h1 := cDirCalc_sound (j := j) hr0 hr1 hL_lo_pos hr_lo_pos hr_hi_pos hq_lo_pos hr_min_pos
            hL_lo hr_ge hy_lo hn_L hθ.1 hθ.2
          rw [Nat.cast_max]
          rcases max_choice ((cDirCalc p_lo q_lo r_min_s n_over_L_s L_lo_s j r_lo r_hi : ℕ) : ℝ) (c_cs : ℝ) with h | h <;> rw [h] <;> linarith
      have hint := intervalIntegral.integral_mono_on
        (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (by exact_mod_cast hle12) (by norm_num)) hL_pos.le)
        ((Gfn_continuous n j r).intervalIntegrable _ _) (intervalIntegrable_const (μ := MeasureTheory.volume)) hpt
      rw [intervalIntegral.integral_const, smul_eq_mul] at hint
      have hsub_eq : ((r_hi : ℝ) / 10000) / L - ((r_lo : ℝ) / 10000) / L = ((r_hi : ℝ) / 10000 - (r_lo : ℝ) / 10000) / L := by ring
      rw [hsub_eq] at hint
      have hbin := le_trans (mul_le_mul_of_nonneg_left (by linarith : 2 * ∫ θ in (((r_lo : ℝ) / 10000) / L)..(((r_hi : ℝ) / 10000) / L), Gfn n j r θ ≤
        2 * (((r_hi : ℝ) / 10000 - (r_lo : ℝ) / 10000) / L) * Real.exp (-((c_bin : ℝ) / 10000 * L)))
        (by positivity : (0 : ℝ) ≤ ((sqrt_fac_s : ℝ) / 10000) * (L * Real.sqrt L)))
        (binContrib_sound (sqrt_fac_s := sqrt_fac_s) (c_bin := c_bin) hL_lo_pos hle12 hsqL_lo hsqL_hi hL_lo hL_hi)
      simp only [sumBinsGo]
      rw [Nat.cast_add, add_div, ← hsplit, mul_add, mul_add]
      exact add_le_add hbin hih

private lemma cellLoop_eq (f : ℕ → ℕ) (m : ℕ) :
    (cellLoop m f).1 = ∑ j ∈ Finset.range m, (wDTab j * f j + 9999) / 10000 ∧
    (cellLoop m f).2 = ∑ j ∈ Finset.range m, ((if j == 0 then 10000 else 3 * wDTab j) * f j + 9999) / 10000 := by
  have hgen : ∀ (k : ℕ) (a b : ℕ),
      ((List.range k).foldl (fun (acc : ℕ × ℕ) j =>
        let tj := f j
        let wE := if j == 0 then 10000 else 3 * wDTab j
        (acc.1 + (wDTab j * tj + 9999) / 10000, acc.2 + (wE * tj + 9999) / 10000)) (a, b)) =
      (a + ∑ j ∈ Finset.range k, (wDTab j * f j + 9999) / 10000,
       b + ∑ j ∈ Finset.range k, ((if j == 0 then 10000 else 3 * wDTab j) * f j + 9999) / 10000) := by
    intro k
    induction k with
    | zero => intro a b; simp
    | succ k ih =>
      intro a b
      rw [List.range_succ, List.foldl_append, ih, List.foldl_cons, List.foldl_nil,
          Finset.sum_range_succ, Finset.sum_range_succ]
      dsimp only
      exact Prod.ext (by omega) (by omega)
  have h0 := hgen m 0 0
  unfold cellLoop
  rw [h0]
  exact ⟨by omega, by omega⟩

private lemma cellTj_sound {n p_lo q_lo r_min_s n_over_L_s L_lo_s L_hi_s sqL_lo sqL_hi sqrt_fac_s om_lo_s n_min_s p_hi q_hi nlog_lb_hi j : ℕ} {r : ℝ}
    (hrpos : 0 < r) (hr1 : r < 1)
    (hL_lo_s_pos : 0 < L_lo_s) (hq_lo_pos : 0 < q_lo) (hq_hi_pos : 0 < q_hi)
    (hr_min_pos : 0 < r_min_s) (hn_min_pos : 0 < n_min_s)
    (hsqL_lo : sqL_lo = isqrtCeil (L_lo_s * 10000)) (hsqL_hi : sqL_hi = isqrtCeil (L_hi_s * 10000))
    (hL_206 : 206 / 10 ≤ LSaddle n r)
    (hL_lo_eff : (L_lo_s : ℝ) / 10000 ≤ LSaddle n r) (hL_hi : LSaddle n r ≤ (L_hi_s : ℝ) / 10000)
    (hr_ge : (r_min_s : ℝ) / 10000 ≤ r)
    (hy_lo : (p_lo : ℝ) / (q_lo : ℝ) ≤ r ^ n) (hy_hi : r ^ n ≤ (p_hi : ℝ) / (q_hi : ℝ))
    (hlog_hi : p_hi < q_hi → (nlog_lb_hi : ℝ) / 10000 ≤ -Real.log ((p_hi : ℝ) / (q_hi : ℝ)))
    (hn_L : (n_over_L_s : ℝ) / 10000 ≤ (n : ℝ) / LSaddle n r)
    (hn_ge : (n_min_s : ℝ) / 10000 ≤ (n : ℝ))
    (hsqrt_g : Real.sqrt (gSaddle n r / (2 * Real.pi)) ≤ ((sqrt_fac_s : ℝ) / 10000) * (LSaddle n r * Real.sqrt (LSaddle n r)))
    (hom_le : (om_lo_s : ℝ) / 10000 ≤ 1 - r ^ n) :
    Real.sqrt (gSaddle n r / (2 * Real.pi)) * (2 * ∫ θ in ((11 / 20 : ℝ) / LSaddle n r)..Real.pi, Gfn n j r θ) ≤
      (cellTj p_lo q_lo r_min_s n_over_L_s L_lo_s L_hi_s sqL_lo sqL_hi sqrt_fac_s om_lo_s n_min_s p_hi q_hi nlog_lb_hi j : ℝ) / 10000 := by
  set L := LSaddle n r
  set θ0 := (11 / 20 : ℝ) / L
  have hL_pos : 0 < L := by linarith
  have hrn_pos : 0 < r ^ n := pow_pos hrpos n
  have hrn_lt1 : r ^ n < 1 := pow_lt_one₀ hrpos.le hr1 (by
    by_contra h0
    subst h0; simp at hn_ge; linarith [show (0 : ℝ) < (n_min_s : ℝ) / 10000 by positivity])
  set z : ℝ := -Real.log (r ^ n)
  have hz_pos : 0 < z := by dsimp only [z]; linarith [Real.log_neg hrn_pos hrn_lt1]
  have hexp_z : Real.exp (-z) = r ^ n := by dsimp only [z]; rw [neg_neg, Real.exp_log hrn_pos]
  have hz_eq : z = (n : ℝ) * (-Real.log r) := by dsimp only [z]; rw [Real.log_pow]; ring
  have hed_mem : ∀ e ∈ edges36, 0 < e ∧ e ≤ 120000 := by decide
  have hed_ch : edges36.IsChain (fun a b => a ≤ b) := by decide
  unfold cellTj; dsimp only
  set a := 3 * j + 2
  set sub_b := ((6 * j + 2) * 10000 * 10000 + n_min_s - 1) / n_min_s
  set b_rat_s := 10000 - sub_b
  set ra_lb := powFloor r_min_s a
  set ra_fac_s := (ra_lb * 10000 * 10000) / (10000 * 10000 + ra_lb * ra_lb)
  have hra_le : (ra_fac_s : ℝ) / 10000 ≤ r ^ a / (1 + r ^ (2 * a)) := by
    have h1 : (ra_lb : ℝ) / 10000 ≤ r ^ a :=
      le_trans (powFloor_le r_min_s a) (pow_le_pow_left₀ (by positivity) hr_ge a)
    have hdiv := nat_div_le_real (ra_lb * 10000 * 10000) (10000 * 10000 + ra_lb * ra_lb)
    push_cast at hdiv
    have hden : (0 : ℝ) < 10000 * 10000 + (ra_lb : ℝ) * (ra_lb : ℝ) := by positivity
    have hrew : ((ra_lb : ℝ) * 10000 * 10000 / (10000 * 10000 + (ra_lb : ℝ) * (ra_lb : ℝ))) / 10000 =
        ((ra_lb : ℝ) / 10000) / (1 + ((ra_lb : ℝ) / 10000) ^ 2) := by field_simp [hden.ne']; try ring
    have h2 := w2_mono (by positivity : (0 : ℝ) ≤ (ra_lb : ℝ) / 10000) h1 (pow_le_one₀ hrpos.le hr1.le)
    have h2' : ((ra_lb : ℝ) / 10000) / (1 + ((ra_lb : ℝ) / 10000) ^ 2) ≤ r ^ a / (1 + (r ^ a) ^ 2) := by
      linarith [mul_div_assoc 2 ((ra_lb : ℝ) / 10000) (1 + ((ra_lb : ℝ) / 10000) ^ 2),
        mul_div_assoc 2 (r ^ a) (1 + (r ^ a) ^ 2)]
    rw [show r ^ (2 * a) = (r ^ a) ^ 2 by rw [← pow_mul, mul_comm]]
    linarith
  set m := n - 3 * j - 1 + 1 - (3 * j + 2)
  have hb_rat_le : (b_rat_s : ℝ) / 10000 ≤ (m : ℝ) / (n : ℝ) := by
    by_cases hsub : 10000 ≤ sub_b
    · have : b_rat_s = 0 := by dsimp only [b_rat_s]; omega
      rw [this]; simp only [Nat.cast_zero, zero_div]; positivity
    · have hm_eq : 6 * j + 2 ≤ n := by
        have hceil := real_le_ceil_div ((6 * j + 2) * 10000 * 10000) n_min_s hn_min_pos
        push_cast at hceil
        have hlt1 : ((6 * j + 2 : ℕ) : ℝ) < (n_min_s : ℝ) / 10000 := by
          have hsub_lt : (sub_b : ℝ) < 10000 := by exact_mod_cast (by omega : sub_b < 10000)
          have h1 : ((6 * j + 2 : ℕ) : ℝ) * 10000 * 10000 / (n_min_s : ℝ) < 10000 := by push_cast; linarith
          rw [div_lt_iff₀ (by positivity)] at h1; linarith
        have : ((6 * j + 2 : ℕ) : ℝ) < (n : ℝ) := lt_of_lt_of_le hlt1 hn_ge
        exact_mod_cast this.le
      have hm_val : m = n - (6 * j + 2) := by dsimp only [m]; omega
      have hn_pos : 0 < n := by omega
      rw [hm_val, Nat.cast_sub hm_eq, sub_div, div_self (by positivity : (n : ℝ) ≠ 0)]
      rw [show (b_rat_s : ℝ) / 10000 = 1 - (sub_b : ℝ) / 10000 by
        dsimp only [b_rat_s]; rw [Nat.cast_sub (by omega : sub_b ≤ 10000)]; push_cast; ring]
      have hceil := real_le_ceil_div ((6 * j + 2) * 10000 * 10000) n_min_s hn_min_pos
      push_cast at hceil
      have h1 : ((6 * j + 2 : ℕ) : ℝ) / (n : ℝ) ≤ ((6 * j + 2 : ℕ) : ℝ) / ((n_min_s : ℝ) / 10000) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hn_ge
      have hrew : ((6 * j + 2 : ℕ) : ℝ) / ((n_min_s : ℝ) / 10000) =
          (((6 * j + 2 : ℕ) : ℝ) * 10000 * 10000 / (n_min_s : ℝ)) / 10000 := by
        field_simp [(by positivity : (n_min_s : ℝ) ≠ 0)]; try ring
      push_cast at h1 hrew ⊢; linarith
  have hn_pos : 0 < n := by
    by_contra h0; push Not at h0
    have : n = 0 := by omega
    subst this; simp at hn_ge; linarith [(by positivity : (0 : ℝ) < (n_min_s : ℝ) / 10000)]
  have hb_rat_le1 : (m : ℝ) / (n : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]; exact_mod_cast (by dsimp only [m]; omega : m ≤ n)
  have hrm_exp : r ^ m = Real.exp (-(((m : ℝ) / (n : ℝ)) * z)) := by
    have : -(((m : ℝ) / (n : ℝ)) * z) = (m : ℝ) * Real.log r := by
      rw [hz_eq]; field_simp [(by positivity : (n : ℝ) ≠ 0)]; try ring
    rw [this, Real.exp_nat_mul, Real.exp_log hrpos]
  have hint_nn : 0 ≤ 2 * ∫ θ in θ0..Real.pi, Gfn n j r θ := by
    have hθ0_pi : θ0 ≤ Real.pi := by
      have h1 : θ0 ≤ (11 / 20 : ℝ) / (206 / 10) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hL_206
      linarith [Real.pi_gt_three]
    exact mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg hθ0_pi fun θ _ => Gfn_nonneg n j hrpos.le θ)
  have hθ0_eq : θ0 = ((5500 : ℝ) / 10000) / L := by dsimp only [θ0]; congr 1; norm_num
  have hstep1 := mul_le_mul_of_nonneg_right hsqrt_g hint_nn
  rw [hθ0_eq] at hstep1 ⊢
  refine le_trans hstep1 ?_
  split_ifs with hlt
  · set rb := min 10000 (expNegUb ((b_rat_s * nlog_lb_hi) / 10000))
    have hlog_lb := hlog_hi hlt
    set z1 := -Real.log ((p_hi : ℝ) / (q_hi : ℝ))
    have hp_hi_pos : 0 < p_hi := by
      by_contra h0; push Not at h0; have : p_hi = 0 := by omega
      subst this; simp at hy_hi; linarith
    have hz1_pos : 0 < z1 := by
      dsimp only [z1]
      have hlt1 : (p_hi : ℝ) / (q_hi : ℝ) < 1 := (div_lt_one (by positivity)).mpr (by exact_mod_cast hlt)
      linarith [Real.log_neg (div_pos (by positivity) (by positivity)) hlt1]
    have hz1_le_z : z1 ≤ z := by dsimp only [z, z1]; linarith [Real.log_le_log hrn_pos hy_hi]
    have harg_le : (((b_rat_s * nlog_lb_hi) / 10000 : ℕ) : ℝ) / 10000 ≤ ((m : ℝ) / (n : ℝ)) * z1 := by
      have hdiv := nat_div_le_real (b_rat_s * nlog_lb_hi) 10000; push_cast at hdiv
      calc _ ≤ ((b_rat_s : ℝ) / 10000) * ((nlog_lb_hi : ℝ) / 10000) := by linarith
        _ ≤ ((m : ℝ) / (n : ℝ)) * z1 := mul_le_mul hb_rat_le hlog_lb (by positivity) (by positivity)
    have hrb_z1 : Real.exp (-(((m : ℝ) / (n : ℝ)) * z1)) ≤ (rb : ℝ) / 10000 := by
      dsimp only [rb]; rcases min_choice 10000 (expNegUb ((b_rat_s * nlog_lb_hi) / 10000)) with hmin | hmin <;> rw [hmin]
      · rw [show ((10000 : ℕ) : ℝ) / 10000 = 1 by norm_num, Real.exp_le_one_iff]
        exact neg_nonpos.mpr (mul_nonneg (by positivity) hz1_pos.le)
      · exact le_trans (Real.exp_le_exp.mpr (by linarith)) (expNegUb_sound _)
    have hrb_ge : r ^ m ≤ (rb : ℝ) / 10000 := by
      rw [hrm_exp]
      exact le_trans (Real.exp_le_exp.mpr (by nlinarith [show (0 : ℝ) ≤ (m : ℝ) / (n : ℝ) by positivity])) hrb_z1
    have hrat_le : ((((10000 - rb) * q_hi) / (q_hi - p_hi) : ℕ) : ℝ) / 10000 ≤ (1 - r ^ m) / (1 - r ^ n) := by
      rw [hrm_exp, ← hexp_z]
      have hmono := one_sub_exp_beta_div_mono (by positivity : (0 : ℝ) ≤ (m : ℝ) / (n : ℝ)) hb_rat_le1 hz1_pos hz1_le_z
      have hexp_z1 : Real.exp (-z1) = (p_hi : ℝ) / (q_hi : ℝ) := by
        dsimp only [z1]; rw [neg_neg, Real.exp_log (div_pos (by positivity) (by positivity))]
      rw [hexp_z1] at hmono
      have h1m : 0 < 1 - (p_hi : ℝ) / (q_hi : ℝ) := by rw [sub_pos, div_lt_one (by positivity)]; exact_mod_cast hlt
      have hnum : 1 - (rb : ℝ) / 10000 ≤ 1 - Real.exp (-(((m : ℝ) / (n : ℝ)) * z1)) := by linarith
      have hrb_le : rb ≤ 10000 := min_le_left _ _
      have hdiv := nat_div_le_real ((10000 - rb) * q_hi) (q_hi - p_hi)
      push_cast at hdiv
      rw [Nat.cast_sub hrb_le, Nat.cast_sub hlt.le] at hdiv
      push_cast at hdiv
      have hrew : (1 - (rb : ℝ) / 10000) / (1 - (p_hi : ℝ) / (q_hi : ℝ)) =
          (((10000 - (rb : ℝ)) * (q_hi : ℝ)) / ((q_hi : ℝ) - (p_hi : ℝ))) / 10000 := by
        have hne : (q_hi : ℝ) - (p_hi : ℝ) ≠ 0 := by
          have : (p_hi : ℝ) < (q_hi : ℝ) := by exact_mod_cast hlt
          linarith
        field_simp [(by positivity : (q_hi : ℝ) ≠ 0), hne]; try ring
      exact le_trans (by linarith) (le_trans (div_le_div_of_nonneg_right hnum h1m.le) hmono)
    exact sumBinsGo_sound hrpos hr1 hL_lo_s_pos hq_lo_pos hr_min_pos hsqL_lo hsqL_hi hL_206 hL_lo_eff hL_hi
      hr_ge hy_lo hn_L hom_le hra_le hrb_ge hrat_le edges36 5500 edges36.tail rfl hed_mem hed_ch
  · have hrb_ge : r ^ m ≤ (10000 : ℝ) / 10000 := by
      rw [show (10000 : ℝ) / 10000 = 1 by norm_num]; exact pow_le_one₀ hrpos.le hr1.le
    have hrat_le : (b_rat_s : ℝ) / 10000 ≤ (1 - r ^ m) / (1 - r ^ n) := by
      rw [hrm_exp, ← hexp_z]
      have h1 := one_sub_exp_beta_ge (z := z) (by positivity : (0 : ℝ) ≤ (m : ℝ) / (n : ℝ)) hb_rat_le1
      have h2 : (m : ℝ) / (n : ℝ) ≤ (1 - Real.exp (-(((m : ℝ) / (n : ℝ)) * z))) / (1 - Real.exp (-z)) :=
        (le_div_iff₀ (by rw [hexp_z]; linarith)).mpr h1
      exact le_trans hb_rat_le h2
    exact sumBinsGo_sound hrpos hr1 hL_lo_s_pos hq_lo_pos hr_min_pos hsqL_lo hsqL_hi hL_206 hL_lo_eff hL_hi
      hr_ge hy_lo hn_L hom_le hra_le hrb_ge hrat_le edges36 5500 edges36.tail rfl hed_mem hed_ch

private lemma checkCell_g_bound {n p_lo q_lo nlog_ub_lo : ℕ} {r : ℝ}
    (hrpos : 0 < r) (hr1 : r < 1)
    (hq_lo_pos : 0 < q_lo) (hpq_lo : p_lo < q_lo)
    (hy_lo : (p_lo : ℝ) / (q_lo : ℝ) ≤ r ^ n)
    (hlog_lo : 0 < p_lo → 0 < nlog_ub_lo ∧ -Real.log ((p_lo : ℝ) / (q_lo : ℝ)) ≤ (nlog_ub_lo : ℝ) / 10000)
    (hL_pos : 0 < LSaddle n r)
    (hn1 : 101 ≤ n) :
    let g_c_s := if 0 < p_lo then
        let rat_ub := (nlog_ub_lo * q_lo + (q_lo - p_lo) - 1) / (q_lo - p_lo)
        let g_c_2 := (2 * rat_ub * rat_ub * rat_ub + 900000000 - 1) / 900000000
        min 24000 g_c_2
      else 24000
    let sqrt_fac_s := isqrtCeil ((g_c_s * 100000000 + 62830) / 62831)
    Real.sqrt (gSaddle n r / (2 * Real.pi)) ≤ ((sqrt_fac_s : ℝ) / 10000) * (LSaddle n r * Real.sqrt (LSaddle n r)) := by
  intro g_c_s sqrt_fac_s
  set L := LSaddle n r
  set g := gSaddle n r
  have hrn_pos : 0 < r ^ n := pow_pos hrpos n
  have hrn_lt1 : r ^ n < 1 := pow_lt_one₀ hrpos.le hr1 (by omega)
  have h1mr : 0 < 1 - r := by linarith
  have h1mrn : 0 < 1 - r ^ n := by linarith
  set z : ℝ := -Real.log (r ^ n)
  have hz_pos : 0 < z := by dsimp only [z]; linarith [Real.log_neg hrn_pos hrn_lt1]
  have hexp_z : Real.exp (-z) = r ^ n := by dsimp only [z]; rw [neg_neg, Real.exp_log hrn_pos]
  have hz_eq : z = (n : ℝ) * (-Real.log r) := by dsimp only [z]; rw [Real.log_pow]; ring
  have h1mr_le_log : 1 - r ≤ -Real.log r := by
    have h1 := Real.add_one_le_exp (Real.log r); rw [Real.exp_log hrpos] at h1; linarith
  have hg_le_c : g ≤ ((g_c_s : ℝ) / 10000) * L ^ 3 := by
    have h24 : g ≤ (24000 / 10000 : ℝ) * L ^ 3 := by
      have := gSaddle_le_L3 (n := n) hrpos.le hr1; linarith
    dsimp only [g_c_s]; split_ifs with hp
    · obtain ⟨hnub_pos, hlog_ub⟩ := hlog_lo hp
      set rat_ub := (nlog_ub_lo * q_lo + (q_lo - p_lo) - 1) / (q_lo - p_lo)
      set g_c_2 := (2 * rat_ub * rat_ub * rat_ub + 900000000 - 1) / 900000000
      rcases min_choice 24000 g_c_2 with hmin | hmin <;> rw [hmin]
      · push_cast; exact h24
      · set z0 := -Real.log ((p_lo : ℝ) / (q_lo : ℝ))
        have hz0_pos : 0 < z0 := by
          dsimp only [z0]
          have hlt1 : (p_lo : ℝ) / (q_lo : ℝ) < 1 := (div_lt_one (by positivity)).mpr (by exact_mod_cast hpq_lo)
          linarith [Real.log_neg (div_pos (by positivity) (by positivity)) hlt1]
        have hz_le_z0 : z ≤ z0 := by
          dsimp only [z, z0]; linarith [Real.log_le_log (div_pos (by positivity) (by positivity)) hy_lo]
        have hanti := one_sub_exp_div_anti hz_pos hz_le_z0
        rw [hexp_z, show Real.exp (-z0) = (p_lo : ℝ) / (q_lo : ℝ) by dsimp only [z0]; rw [neg_neg, Real.exp_log (div_pos (by positivity) (by positivity))]] at hanti
        have hnL_le : (n : ℝ) / L ≤ (rat_ub : ℝ) / 10000 := by
          have h1 : (n : ℝ) / L ≤ z / (1 - r ^ n) := by
            have hrew : (n : ℝ) / L = (n : ℝ) * (1 - r) / (1 - r ^ n) := by unfold L LSaddle; field_simp [h1mr.ne', h1mrn.ne']
            rw [hrew]; apply div_le_div_of_nonneg_right _ h1mrn.le
            rw [hz_eq]; exact mul_le_mul_of_nonneg_left h1mr_le_log (Nat.cast_nonneg n)
          have h1m : 0 < 1 - (p_lo : ℝ) / (q_lo : ℝ) := by rw [sub_pos, div_lt_one (by positivity)]; exact_mod_cast hpq_lo
          have h2 : z / (1 - r ^ n) ≤ z0 / (1 - (p_lo : ℝ) / (q_lo : ℝ)) := by
            rw [div_le_div_iff₀ h1mrn h1m]; rw [div_le_div_iff₀ hz0_pos hz_pos] at hanti; linarith
          have h3 : z0 / (1 - (p_lo : ℝ) / (q_lo : ℝ)) ≤ ((nlog_ub_lo : ℝ) / 10000) / (1 - (p_lo : ℝ) / (q_lo : ℝ)) :=
            div_le_div_of_nonneg_right hlog_ub h1m.le
          have hceil := real_le_ceil_div (nlog_ub_lo * q_lo) (q_lo - p_lo) (by omega)
          push_cast [Nat.cast_sub hpq_lo.le] at hceil
          have hrew : ((nlog_ub_lo : ℝ) / 10000) / (1 - (p_lo : ℝ) / (q_lo : ℝ)) =
              ((nlog_ub_lo : ℝ) * (q_lo : ℝ) / ((q_lo : ℝ) - (p_lo : ℝ))) / 10000 := by
            have hne : (q_lo : ℝ) - (p_lo : ℝ) ≠ 0 := by
              have : (p_lo : ℝ) < (q_lo : ℝ) := by exact_mod_cast hpq_lo
              linarith
            field_simp [(by positivity : (q_lo : ℝ) ≠ 0), hne]; try ring
          linarith
        have hn_le : (n : ℝ) ≤ ((rat_ub : ℝ) / 10000) * L := (div_le_iff₀ hL_pos).mp hnL_le
        have hg3 : g ≤ (2 / 9 : ℝ) * (((rat_ub : ℝ) / 10000) * L) ^ 3 :=
          le_trans (gSaddle_le_n3 hrpos.le) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg n) hn_le 3) (by norm_num))
        have hceil : ((2 * rat_ub * rat_ub * rat_ub : ℕ) : ℝ) / (900000000 : ℕ) ≤ (g_c_2 : ℝ) :=
          real_le_ceil_div (2 * rat_ub * rat_ub * rat_ub) 900000000 (by norm_num)
        push_cast at hceil
        have hcoef : (2 / 9 : ℝ) * ((rat_ub : ℝ) / 10000) ^ 3 ≤ (g_c_2 : ℝ) / 10000 := by
          have hrew : (2 / 9 : ℝ) * ((rat_ub : ℝ) / 10000) ^ 3 =
              (2 * (rat_ub : ℝ) * (rat_ub : ℝ) * (rat_ub : ℝ) / 900000000) / 10000 := by ring
          linarith
        rw [mul_pow, ← mul_assoc] at hg3
        exact le_trans hg3 (mul_le_mul_of_nonneg_right hcoef (by positivity))
    · push_cast; exact h24
  have h2pi : (62831 / 10000 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_d6]
  have hg_div : g / (2 * Real.pi) ≤ (((g_c_s : ℝ) / 10000) / (62831 / 10000)) * L ^ 3 := by
    calc g / (2 * Real.pi) ≤ (((g_c_s : ℝ) / 10000) * L ^ 3) / (62831 / 10000) :=
          div_le_div₀ (by positivity) hg_le_c (by norm_num) h2pi
      _ = (((g_c_s : ℝ) / 10000) / (62831 / 10000)) * L ^ 3 := by ring
  have hceil := real_le_ceil_div (g_c_s * 100000000) 62831 (by norm_num)
  push_cast at hceil
  have hcoef_le : ((g_c_s : ℝ) / 10000) / (62831 / 10000) ≤ ((sqrt_fac_s : ℝ) / 10000) ^ 2 := by
    have hsq : (((g_c_s * 100000000 + 62830) / 62831 : ℕ) : ℝ) ≤ (sqrt_fac_s : ℝ) ^ 2 := by
      have hr : (((g_c_s * 100000000 + 62830) / 62831 : ℕ) : ℝ) ≤ (sqrt_fac_s : ℝ) * (sqrt_fac_s : ℝ) := by
        exact_mod_cast le_isqrtCeil_sq ((g_c_s * 100000000 + 62830) / 62831)
      linarith [sq (sqrt_fac_s : ℝ)]
    rw [div_pow]
    have hrew : ((g_c_s : ℝ) / 10000) / (62831 / 10000) = ((g_c_s : ℝ) * 100000000 / 62831) / 10000 ^ 2 := by ring
    linarith
  have hsq_rhs : Real.sqrt (((sqrt_fac_s : ℝ) / 10000) ^ 2 * L ^ 3) = ((sqrt_fac_s : ℝ) / 10000) * (L * Real.sqrt L) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity),
      show L ^ 3 = L ^ 2 * L by ring, Real.sqrt_mul (sq_nonneg L), Real.sqrt_sq hL_pos.le]
  rw [← hsq_rhs]
  exact Real.sqrt_le_sqrt (le_trans hg_div (mul_le_mul_of_nonneg_right hcoef_le (by positivity)))

private lemma checkCell_finish {n J0 : ℕ} {r : ℝ} (tjOf : ℕ → ℕ)
    (hrpos : 0 < r) (hL_206 : 206 / 10 ≤ LSaddle n r) (hg_pos : 0 < gSaddle n r)
    (htj_sound : ∀ j : ℕ, Real.sqrt (gSaddle n r / (2 * Real.pi)) * (2 * ∫ θ in ((11 / 20 : ℝ) / LSaddle n r)..Real.pi, Gfn n j r θ) ≤
      (tjOf j : ℝ) / 10000)
    (hchk_loop : ((cellLoop (J0 + 1) tjOf).1 ≤ 2450) ∧ ((cellLoop (J0 + 1) tjOf).2 ≤ 3400)) :
    let θ0 := (11 / 20 : ℝ) / LSaddle n r
    let g := gSaddle n r
    (∑ j ∈ Finset.Icc 0 J0, dW j * (2 * ∫ θ in θ0..Real.pi, Gfn n j r θ)) ≤ (245 / 1000 : ℝ) * Real.sqrt (2 * Real.pi / g) ∧
    (∑ j ∈ Finset.Icc 0 J0, (if j = 0 then (1 : ℝ) else 3 * dW j) * (2 * ∫ θ in θ0..Real.pi, Gfn n j r θ)) ≤
      (340 / 1000 : ℝ) * Real.sqrt (2 * Real.pi / g) := by
  intro θ0 g
  have hloop := cellLoop_eq tjOf (J0 + 1)
  have hIcc_range : Finset.Icc 0 J0 = Finset.range (J0 + 1) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_range]; omega
  have hmul_cancel : ∀ X C : ℝ, Real.sqrt (g / (2 * Real.pi)) * X ≤ C → X ≤ C * Real.sqrt (2 * Real.pi / g) := by
    intro X C h
    have hm := mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg (2 * Real.pi / g))
    have hsq1 : Real.sqrt (g / (2 * Real.pi)) * Real.sqrt (2 * Real.pi / g) = 1 := by
      have hg_ne : g ≠ 0 := hg_pos.ne'
      rw [← Real.sqrt_mul (by positivity), show g / (2 * Real.pi) * (2 * Real.pi / g) = 1 by
        field_simp [hg_ne, Real.pi_pos.ne'], Real.sqrt_one]
    calc X = 1 * X := (one_mul X).symm
      _ = (Real.sqrt (g / (2 * Real.pi)) * Real.sqrt (2 * Real.pi / g)) * X := by rw [hsq1]
      _ = Real.sqrt (g / (2 * Real.pi)) * X * Real.sqrt (2 * Real.pi / g) := by ring
      _ ≤ C * Real.sqrt (2 * Real.pi / g) := hm
  have hint_nn : ∀ j : ℕ, 0 ≤ 2 * ∫ θ in θ0..Real.pi, Gfn n j r θ := fun j => by
    have hθ0_pi : θ0 ≤ Real.pi := by
      have h1 : θ0 ≤ (11 / 20 : ℝ) / (206 / 10) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hL_206
      linarith [Real.pi_gt_three]
    exact mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg hθ0_pi fun θ _ => Gfn_nonneg n j hrpos.le θ)
  constructor
  · apply hmul_cancel
    rw [hIcc_range, Finset.mul_sum]
    have hsum_le : ∑ j ∈ Finset.range (J0 + 1), Real.sqrt (g / (2 * Real.pi)) * (dW j * (2 * ∫ θ in θ0..Real.pi, Gfn n j r θ)) ≤
        ((∑ j ∈ Finset.range (J0 + 1), (wDTab j * tjOf j + 9999) / 10000 : ℕ) : ℝ) / 10000 := by
      rw [Nat.cast_sum, Finset.sum_div]
      apply Finset.sum_le_sum; intro j _
      have h1 := dW_le_wDTab j
      have h2 := htj_sound j
      have hceil := real_le_ceil_div (wDTab j * tjOf j) 10000 (by norm_num)
      push_cast at hceil
      calc Real.sqrt (g / (2 * Real.pi)) * (dW j * (2 * ∫ θ in θ0..Real.pi, Gfn n j r θ))
          = dW j * (Real.sqrt (g / (2 * Real.pi)) * (2 * ∫ θ in θ0..Real.pi, Gfn n j r θ)) := by ring
        _ ≤ ((wDTab j : ℝ) / 10000) * ((tjOf j : ℝ) / 10000) :=
            mul_le_mul h1 h2 (mul_nonneg (Real.sqrt_nonneg _) (hint_nn j)) (by positivity)
        _ = (((wDTab j : ℝ) * (tjOf j : ℝ)) / 10000) / 10000 := by ring
        _ ≤ _ := by linarith
    have htotD : ((∑ j ∈ Finset.range (J0 + 1), (wDTab j * tjOf j + 9999) / 10000 : ℕ) : ℝ) ≤ 2450 := by
      rw [← hloop.1]; exact_mod_cast hchk_loop.1
    linarith
  · apply hmul_cancel
    rw [hIcc_range, Finset.mul_sum]
    have hsum_le : ∑ j ∈ Finset.range (J0 + 1), Real.sqrt (g / (2 * Real.pi)) * ((if j = 0 then (1 : ℝ) else 3 * dW j) * (2 * ∫ θ in θ0..Real.pi, Gfn n j r θ)) ≤
        ((∑ j ∈ Finset.range (J0 + 1), ((if j == 0 then 10000 else 3 * wDTab j) * tjOf j + 9999) / 10000 : ℕ) : ℝ) / 10000 := by
      rw [Nat.cast_sum, Finset.sum_div]
      apply Finset.sum_le_sum; intro j _
      set wE_j : ℕ := if j == 0 then 10000 else 3 * wDTab j
      have hwE : (if j = 0 then (1 : ℝ) else 3 * dW j) ≤ (wE_j : ℝ) / 10000 := by
        dsimp only [wE_j]
        by_cases hj0 : j = 0
        · subst hj0; simp
        · rw [if_neg hj0, if_neg (by simp [hj0])]; push_cast; linarith [dW_le_wDTab j]
      have h2 := htj_sound j
      have hceil := real_le_ceil_div (wE_j * tjOf j) 10000 (by norm_num)
      push_cast at hceil
      calc Real.sqrt (g / (2 * Real.pi)) * ((if j = 0 then (1 : ℝ) else 3 * dW j) * (2 * ∫ θ in θ0..Real.pi, Gfn n j r θ))
          = (if j = 0 then (1 : ℝ) else 3 * dW j) * (Real.sqrt (g / (2 * Real.pi)) * (2 * ∫ θ in θ0..Real.pi, Gfn n j r θ)) := by ring
        _ ≤ ((wE_j : ℝ) / 10000) * ((tjOf j : ℝ) / 10000) :=
            mul_le_mul hwE h2 (mul_nonneg (Real.sqrt_nonneg _) (hint_nn j)) (by positivity)
        _ = (((wE_j : ℝ) * (tjOf j : ℝ)) / 10000) / 10000 := by ring
        _ ≤ _ := by linarith
    have htotE : ((∑ j ∈ Finset.range (J0 + 1), ((if j == 0 then 10000 else 3 * wDTab j) * tjOf j + 9999) / 10000 : ℕ) : ℝ) ≤ 3400 := by
      rw [← hloop.2]; exact_mod_cast hchk_loop.2
    linarith

private lemma checkCell_sound {n L_lo_0 L_hi_s J0 p_lo q_lo nlog_ub_lo p_hi q_hi nlog_lb_hi : ℕ} {r : ℝ}
    (hn1 : 101 ≤ n) (hr0 : (95183 / 100000 : ℝ) ≤ r) (hr1 : r < 1)
    (hL_lo_0_pos : 0 < L_lo_0) (hq_lo_pos : 0 < q_lo) (hq_hi_pos : 0 < q_hi)
    (hpq_lo : p_lo < q_lo) (hpq_hi : p_hi ≤ q_hi)
    (hL_lo : (L_lo_0 : ℝ) / 10000 ≤ LSaddle n r) (hL_hi : LSaddle n r ≤ (L_hi_s : ℝ) / 10000)
    (hy_lo : (p_lo : ℝ) / (q_lo : ℝ) ≤ r ^ n) (hy_hi : r ^ n ≤ (p_hi : ℝ) / (q_hi : ℝ))
    (hlog_lo : 0 < p_lo → 0 < nlog_ub_lo ∧ -Real.log ((p_lo : ℝ) / (q_lo : ℝ)) ≤ (nlog_ub_lo : ℝ) / 10000)
    (hlog_hi : p_hi < q_hi → (nlog_lb_hi : ℝ) / 10000 ≤ -Real.log ((p_hi : ℝ) / (q_hi : ℝ)))
    (hchk : checkCell L_lo_0 L_hi_s J0 p_lo q_lo nlog_ub_lo p_hi q_hi nlog_lb_hi = true) :
    let θ0 := (11 / 20 : ℝ) / LSaddle n r
    let g := gSaddle n r
    (∑ j ∈ Finset.Icc 0 J0, dW j * (2 * ∫ θ in θ0..Real.pi, Gfn n j r θ)) ≤ (245 / 1000 : ℝ) * Real.sqrt (2 * Real.pi / g) ∧
    (∑ j ∈ Finset.Icc 0 J0, (if j = 0 then (1 : ℝ) else 3 * dW j) * (2 * ∫ θ in θ0..Real.pi, Gfn n j r θ)) ≤
      (340 / 1000 : ℝ) * Real.sqrt (2 * Real.pi / g) := by
  set L := LSaddle n r
  have hrpos : 0 < r := by linarith
  have hL_206 : 206 / 10 ≤ L := LSaddle_ge_of_r_ge hn1 hr0 hr1
  have hL_pos : 0 < L := by linarith
  have hg_pos : 0 < gSaddle n r := gSaddle_pos hn1 hrpos
  have hrn_pos : 0 < r ^ n := pow_pos hrpos n
  have hrn_lt1 : r ^ n < 1 := pow_lt_one₀ hrpos.le hr1 (by omega)
  have h1mr : 0 < 1 - r := by linarith
  have h1mrn : 0 < 1 - r ^ n := by linarith
  set z : ℝ := -Real.log (r ^ n)
  have hz_pos : 0 < z := by dsimp only [z]; linarith [Real.log_neg hrn_pos hrn_lt1]
  have hexp_z : Real.exp (-z) = r ^ n := by dsimp only [z]; rw [neg_neg, Real.exp_log hrn_pos]
  have hz_eq : z = (n : ℝ) * (-Real.log r) := by dsimp only [z]; rw [Real.log_pow]; ring
  have h1mr_le_log : 1 - r ≤ -Real.log r := by
    have h1 := Real.add_one_le_exp (Real.log r); rw [Real.exp_log hrpos] at h1; linarith
  have hr_log_le_1mr : r * (-Real.log r) ≤ 1 - r := by
    have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hrpos)
    rw [Real.log_inv] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hrpos.le
    rw [mul_sub, mul_inv_cancel₀ hrpos.ne', mul_one] at h2; linarith
  -- Effective `L_from_y`
  set L_from_y := if 0 < p_lo then (101 * 10000 * (q_lo - p_lo) * 10000) / (q_lo * nlog_ub_lo) else 0
  have hL_from_y : (L_from_y : ℝ) / 10000 ≤ L := by
    dsimp only [L_from_y]; split_ifs with hp
    · obtain ⟨hnub_pos, hlog_ub⟩ := hlog_lo hp
      set z0 := -Real.log ((p_lo : ℝ) / (q_lo : ℝ))
      have hz0_pos : 0 < z0 := by
        dsimp only [z0]
        have hlt1 : (p_lo : ℝ) / (q_lo : ℝ) < 1 := (div_lt_one (by positivity)).mpr (by exact_mod_cast hpq_lo)
        linarith [Real.log_neg (div_pos (by positivity) (by positivity)) hlt1]
      have hz_le_z0 : z ≤ z0 := by
        dsimp only [z, z0]; linarith [Real.log_le_log (div_pos (by positivity) (by positivity)) hy_lo]
      have hanti := one_sub_exp_div_anti hz_pos hz_le_z0
      rw [hexp_z, show Real.exp (-z0) = (p_lo : ℝ) / (q_lo : ℝ) by dsimp only [z0]; rw [neg_neg, Real.exp_log (div_pos (by positivity) (by positivity))]] at hanti
      have h1 : (n : ℝ) * ((1 - r ^ n) / z) ≤ L := by
        have h2 : (n : ℝ) * (1 - r) ≤ z := by rw [hz_eq]; exact mul_le_mul_of_nonneg_left h1mr_le_log (Nat.cast_nonneg n)
        have h3 : (n : ℝ) * (1 - r ^ n) / z ≤ (1 - r ^ n) / (1 - r) := by
          rw [div_le_div_iff₀ hz_pos h1mr]; nlinarith
        unfold L LSaddle; linarith [show (n : ℝ) * ((1 - r ^ n) / z) = (n : ℝ) * (1 - r ^ n) / z by ring]
      have h2 : (101 : ℝ) * ((1 - (p_lo : ℝ) / (q_lo : ℝ)) / ((nlog_ub_lo : ℝ) / 10000)) ≤ (n : ℝ) * ((1 - r ^ n) / z) := by
        have hn101 : (101 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
        have h1m_nn : 0 ≤ 1 - (p_lo : ℝ) / (q_lo : ℝ) := by
          rw [sub_nonneg, div_le_one (by positivity)]; exact_mod_cast hpq_lo.le
        have hdiv : (1 - (p_lo : ℝ) / (q_lo : ℝ)) / ((nlog_ub_lo : ℝ) / 10000) ≤ (1 - (p_lo : ℝ) / (q_lo : ℝ)) / z0 :=
          div_le_div_of_nonneg_left h1m_nn hz0_pos hlog_ub
        exact mul_le_mul hn101 (le_trans hdiv hanti) (div_nonneg h1m_nn (by positivity)) (Nat.cast_nonneg n)
      have hdiv := nat_div_le_real (101 * 10000 * (q_lo - p_lo) * 10000) (q_lo * nlog_ub_lo)
      push_cast [Nat.cast_sub hpq_lo.le] at hdiv
      have hrew : (101 : ℝ) * ((1 - (p_lo : ℝ) / (q_lo : ℝ)) / ((nlog_ub_lo : ℝ) / 10000)) =
          (101 * 10000 * ((q_lo : ℝ) - (p_lo : ℝ)) * 10000 / ((q_lo : ℝ) * (nlog_ub_lo : ℝ))) / 10000 := by
        field_simp [(by positivity : (q_lo : ℝ) ≠ 0), (by positivity : (nlog_ub_lo : ℝ) ≠ 0)]; try ring
      linarith
    · simp only [Nat.cast_zero, zero_div]; exact hL_pos.le
  by_cases hemp : L_hi_s < L_from_y
  · exfalso
    have hlt : (L_hi_s : ℝ) < (L_from_y : ℝ) := by exact_mod_cast hemp
    linarith
  · set L_lo_s := max L_lo_0 L_from_y
    have hL_lo_s_pos : 0 < L_lo_s := lt_of_lt_of_le hL_lo_0_pos (le_max_left _ _)
    have hL_lo_eff : (L_lo_s : ℝ) / 10000 ≤ L := by
      dsimp only [L_lo_s]; rcases max_choice L_lo_0 L_from_y with h | h <;> rw [h]
      · exact hL_lo
      · exact hL_from_y
    set one_m_r_ub := ((q_lo - p_lo) * 10000 * 10000 + q_lo * L_lo_s - 1) / (q_lo * L_lo_s)
    set r_min_s := max 9518 (10000 - one_m_r_ub)
    have hr_min_pos : 0 < r_min_s := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hr_ge : (r_min_s : ℝ) / 10000 ≤ r := by
      dsimp only [r_min_s]; rcases max_choice 9518 (10000 - one_m_r_ub) with h | h <;> rw [h]
      · linarith
      · by_cases hbig : 10000 ≤ one_m_r_ub
        · have : 10000 - one_m_r_ub = 0 := by omega
          rw [this]; simp only [Nat.cast_zero, zero_div]; exact hrpos.le
        · rw [Nat.cast_sub (by omega : one_m_r_ub ≤ 10000)]
          have h1mr_eq : 1 - r = (1 - r ^ n) / L := by unfold L LSaddle; field_simp [h1mr.ne', h1mrn.ne']
          have h1mr_ub : 1 - r ≤ ((q_lo - p_lo : ℕ) : ℝ) / (q_lo : ℝ) / ((L_lo_s : ℝ) / 10000) := by
            rw [h1mr_eq]
            apply div_le_div₀ (by positivity) _ (by positivity) hL_lo_eff
            rw [Nat.cast_sub hpq_lo.le, sub_div, div_self (by positivity : (q_lo : ℝ) ≠ 0)]; linarith
          have hceil := real_le_ceil_div ((q_lo - p_lo) * 10000 * 10000) (q_lo * L_lo_s) (Nat.mul_pos hq_lo_pos hL_lo_s_pos)
          push_cast at hceil
          have hrew : ((q_lo - p_lo : ℕ) : ℝ) / (q_lo : ℝ) / ((L_lo_s : ℝ) / 10000) =
              (((q_lo - p_lo : ℕ) : ℝ) * 10000 * 10000 / ((q_lo : ℝ) * (L_lo_s : ℝ))) / 10000 := by
            field_simp [(by positivity : (q_lo : ℝ) ≠ 0), (by positivity : (L_lo_s : ℝ) ≠ 0)]; try ring
          push_cast; linarith
    set n_over_L_s := if p_hi < q_hi then (r_min_s * nlog_lb_hi * q_hi) / (10000 * (q_hi - p_hi)) else 10000
    have hn_L : (n_over_L_s : ℝ) / 10000 ≤ (n : ℝ) / L := by
      dsimp only [n_over_L_s]; split_ifs with hlt
      · have hlog_lb := hlog_hi hlt
        set z1 := -Real.log ((p_hi : ℝ) / (q_hi : ℝ))
        have hp_hi_pos : 0 < p_hi := by
          by_contra h0; push Not at h0; have : p_hi = 0 := by omega
          subst this; simp at hy_hi; linarith
        have hz1_pos : 0 < z1 := by
          dsimp only [z1]
          have hlt1 : (p_hi : ℝ) / (q_hi : ℝ) < 1 := (div_lt_one (by positivity)).mpr (by exact_mod_cast hlt)
          linarith [Real.log_neg (div_pos (by positivity) (by positivity)) hlt1]
        have hz1_le_z : z1 ≤ z := by
          dsimp only [z, z1]; linarith [Real.log_le_log hrn_pos hy_hi]
        have hanti := one_sub_exp_div_anti hz1_pos hz1_le_z
        rw [hexp_z, show Real.exp (-z1) = (p_hi : ℝ) / (q_hi : ℝ) by dsimp only [z1]; rw [neg_neg, Real.exp_log (div_pos (by positivity) (by positivity))]] at hanti
        have h1 : r * (z / (1 - r ^ n)) ≤ (n : ℝ) / L := by
          have h2 : r * z ≤ (n : ℝ) * (1 - r) := by rw [hz_eq]; nlinarith [Nat.cast_nonneg (α := ℝ) n, hr_log_le_1mr]
          have h3 : r * z / (1 - r ^ n) ≤ (n : ℝ) * (1 - r) / (1 - r ^ n) := div_le_div_of_nonneg_right h2 h1mrn.le
          have hrew : (n : ℝ) / L = (n : ℝ) * (1 - r) / (1 - r ^ n) := by unfold L LSaddle; field_simp [h1mr.ne', h1mrn.ne']
          rw [hrew]; linarith [show r * (z / (1 - r ^ n)) = r * z / (1 - r ^ n) by ring]
        have h2 : z1 / (1 - (p_hi : ℝ) / (q_hi : ℝ)) ≤ z / (1 - r ^ n) := by
          have h1m : 0 < 1 - (p_hi : ℝ) / (q_hi : ℝ) := by rw [sub_pos, div_lt_one (by positivity)]; exact_mod_cast hlt
          rw [div_le_div_iff₀ h1m h1mrn]
          rw [div_le_div_iff₀ hz_pos hz1_pos] at hanti; linarith
        have h3 : ((r_min_s : ℝ) / 10000) * (((nlog_lb_hi : ℝ) / 10000) / (1 - (p_hi : ℝ) / (q_hi : ℝ))) ≤ r * (z / (1 - r ^ n)) := by
          have h1m : 0 < 1 - (p_hi : ℝ) / (q_hi : ℝ) := by rw [sub_pos, div_lt_one (by positivity)]; exact_mod_cast hlt
          exact mul_le_mul hr_ge (le_trans (div_le_div_of_nonneg_right hlog_lb h1m.le) h2) (by positivity) hrpos.le
        have hdiv := nat_div_le_real (r_min_s * nlog_lb_hi * q_hi) (10000 * (q_hi - p_hi))
        push_cast [Nat.cast_sub hlt.le] at hdiv
        have hrew : ((r_min_s : ℝ) / 10000) * (((nlog_lb_hi : ℝ) / 10000) / (1 - (p_hi : ℝ) / (q_hi : ℝ))) =
            ((r_min_s : ℝ) * (nlog_lb_hi : ℝ) * (q_hi : ℝ) / (10000 * ((q_hi : ℝ) - (p_hi : ℝ)))) / 10000 := by
          have hne : (q_hi : ℝ) - (p_hi : ℝ) ≠ 0 := by
            have : (p_hi : ℝ) < (q_hi : ℝ) := by exact_mod_cast hlt
            linarith
          field_simp [(by positivity : (q_hi : ℝ) ≠ 0), hne]; try ring
        linarith
      · norm_num
        exact (one_le_div hL_pos).mpr (LSaddle_le_n hrpos.le hr1)
    set n_min_s := max 1010000 ((n_over_L_s * L_lo_s) / 10000)
    have hn_min_pos : 0 < n_min_s := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hn_ge : (n_min_s : ℝ) / 10000 ≤ (n : ℝ) := by
      dsimp only [n_min_s]; rcases max_choice 1010000 ((n_over_L_s * L_lo_s) / 10000) with h | h <;> rw [h]
      · have : (101 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
        push_cast; linarith
      · have hdiv := nat_div_le_real (n_over_L_s * L_lo_s) 10000; push_cast at hdiv
        have h1 : ((n_over_L_s : ℝ) / 10000) * ((L_lo_s : ℝ) / 10000) ≤ ((n : ℝ) / L) * L :=
          mul_le_mul hn_L hL_lo_eff (by positivity) (by positivity)
        rw [div_mul_cancel₀ _ hL_pos.ne'] at h1
        have hrew : ((n_over_L_s : ℝ) * (L_lo_s : ℝ) / 10000) / 10000 =
            ((n_over_L_s : ℝ) / 10000) * ((L_lo_s : ℝ) / 10000) := by ring
        linarith
    set g_c_s := if 0 < p_lo then
        let rat_ub := (nlog_ub_lo * q_lo + (q_lo - p_lo) - 1) / (q_lo - p_lo)
        let g_c_2 := (2 * rat_ub * rat_ub * rat_ub + 900000000 - 1) / 900000000
        min 24000 g_c_2
      else 24000
    set sqrt_fac_s := isqrtCeil ((g_c_s * 100000000 + 62830) / 62831)
    have hsqrt_g : Real.sqrt (gSaddle n r / (2 * Real.pi)) ≤ ((sqrt_fac_s : ℝ) / 10000) * (L * Real.sqrt L) :=
      checkCell_g_bound hrpos hr1 hq_lo_pos hpq_lo hy_lo hlog_lo hL_pos hn1
    set om_lo_s := ((q_hi - p_hi) * 10000) / q_hi
    have hom_le : (om_lo_s : ℝ) / 10000 ≤ 1 - r ^ n := by
      have hdiv := nat_div_le_real ((q_hi - p_hi) * 10000) q_hi
      push_cast [Nat.cast_sub hpq_hi] at hdiv
      have h1 : (((q_hi : ℝ) - (p_hi : ℝ)) * 10000 / (q_hi : ℝ)) / 10000 = 1 - (p_hi : ℝ) / (q_hi : ℝ) := by
        field_simp [(by positivity : (q_hi : ℝ) ≠ 0)]; try ring
      linarith
    set sqL_lo := isqrtCeil (L_lo_s * 10000)
    set sqL_hi := isqrtCeil (L_hi_s * 10000)
    set tjOf : ℕ → ℕ := cellTj p_lo q_lo r_min_s n_over_L_s L_lo_s L_hi_s sqL_lo sqL_hi sqrt_fac_s om_lo_s n_min_s p_hi q_hi nlog_lb_hi
    have htj_sound : ∀ j : ℕ, Real.sqrt (gSaddle n r / (2 * Real.pi)) * (2 * ∫ θ in ((11 / 20 : ℝ) / LSaddle n r)..Real.pi, Gfn n j r θ) ≤
        (tjOf j : ℝ) / 10000 := fun j =>
      cellTj_sound hrpos hr1 hL_lo_s_pos hq_lo_pos hq_hi_pos hr_min_pos hn_min_pos rfl rfl hL_206
        hL_lo_eff hL_hi hr_ge hy_lo hy_hi hlog_hi hn_L hn_ge hsqrt_g hom_le
    have hchk_loop : ((cellLoop (J0 + 1) tjOf).1 ≤ 2450) ∧ ((cellLoop (J0 + 1) tjOf).2 ≤ 3400) := by
      have hdef : checkCell L_lo_0 L_hi_s J0 p_lo q_lo nlog_ub_lo p_hi q_hi nlog_lb_hi =
          if L_hi_s < L_from_y then true
          else ((cellLoop (J0 + 1) tjOf).1 ≤ 2450) && ((cellLoop (J0 + 1) tjOf).2 ≤ 3400) := rfl
      rw [hdef, if_neg hemp] at hchk
      simpa only [Bool.and_eq_true, decide_eq_true_eq] using hchk
    exact checkCell_finish tjOf hrpos hL_206 hg_pos htj_sound hchk_loop

private lemma checkBand_sound {n L_lo_0 L_hi_s J0 : ℕ} {r : ℝ}
    (hn1 : 101 ≤ n) (hr0 : (95183 / 100000 : ℝ) ≤ r) (hr1 : r < 1)
    (hL_lo_0_pos : 0 < L_lo_0)
    (hL_lo : (L_lo_0 : ℝ) / 10000 ≤ LSaddle n r) (hL_hi : LSaddle n r ≤ (L_hi_s : ℝ) / 10000)
    (hband : checkBand L_lo_0 L_hi_s J0 = true) :
    let θ0 := (11 / 20 : ℝ) / LSaddle n r
    let g := gSaddle n r
    (∑ j ∈ Finset.Icc 0 J0, dW j * (2 * ∫ θ in θ0..Real.pi, Gfn n j r θ)) ≤ (245 / 1000 : ℝ) * Real.sqrt (2 * Real.pi / g) ∧
    (∑ j ∈ Finset.Icc 0 J0, (if j = 0 then (1 : ℝ) else 3 * dW j) * (2 * ∫ θ in θ0..Real.pi, Gfn n j r θ)) ≤
      (340 / 1000 : ℝ) * Real.sqrt (2 * Real.pi / g) := by
  have hcells : ∀ c ∈ yCells, checkCell L_lo_0 L_hi_s J0 c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 = true := by
    intro c hc
    have := List.all_eq_true.mp hband c hc
    exact this
  have hnlog : ∀ (p q lb ub : ℕ), (p, q, lb, ub) ∈
      [ (1, 64, 41587, 41590), (1, 16, 27724, 27727), (1, 8, 20793, 20796),
        (1, 4, 13861, 13864),  (3, 8, 9807, 9810),    (1, 2, 6930, 6933),
        (5, 8, 4699, 4702),    (3, 4, 2875, 2878),    (7, 8, 1334, 1337) ] →
      0 < p → 0 < q →
      (lb : ℝ) / 10000 ≤ -Real.log ((p : ℝ) / (q : ℝ)) ∧ -Real.log ((p : ℝ) / (q : ℝ)) ≤ (ub : ℝ) / 10000 := by
    intro p q lb ub hm hp hq
    have h := List.all_eq_true.mp checkNLogs_ok (p, q, lb, ub) hm
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨neg_log_ge_of_cert hp hq h.1, neg_log_le_of_cert hp hq h.2⟩
  have hrpos : 0 < r := by linarith
  have hy0 : 0 ≤ r ^ n := pow_nonneg hrpos.le n
  have hy1 : r ^ n ≤ 1 := pow_le_one₀ hrpos.le hr1.le
  by_cases h1 : r ^ n ≤ 1 / 64
  · exact checkCell_sound (p_lo := 0) (q_lo := 1) (nlog_ub_lo := 0) (p_hi := 1) (q_hi := 64) (nlog_lb_hi := 41587)
      hn1 hr0 hr1 hL_lo_0_pos (by omega) (by omega) (by omega) (by omega) hL_lo hL_hi
      (by norm_num; exact hy0) (by norm_num; exact h1) (fun h => by omega)
      (fun _ => (hnlog 1 64 41587 41590 (by simp) (by omega) (by omega)).1)
      (hcells (0, 1, 0, 1, 64, 41587) (by simp [yCells]))
  · by_cases h2 : r ^ n ≤ 1 / 16
    · exact checkCell_sound hn1 hr0 hr1 hL_lo_0_pos (by omega) (by omega) (by omega) (by omega) hL_lo hL_hi
        (by norm_num; linarith) (by norm_num; exact h2)
        (fun _ => ⟨by omega, (hnlog 1 64 41587 41590 (by simp) (by omega) (by omega)).2⟩)
        (fun _ => (hnlog 1 16 27724 27727 (by simp) (by omega) (by omega)).1)
        (hcells (1, 64, 41590, 1, 16, 27724) (by simp [yCells]))
    · by_cases h3 : r ^ n ≤ 1 / 8
      · exact checkCell_sound hn1 hr0 hr1 hL_lo_0_pos (by omega) (by omega) (by omega) (by omega) hL_lo hL_hi
          (by norm_num; linarith) (by norm_num; exact h3)
          (fun _ => ⟨by omega, (hnlog 1 16 27724 27727 (by simp) (by omega) (by omega)).2⟩)
          (fun _ => (hnlog 1 8 20793 20796 (by simp) (by omega) (by omega)).1)
          (hcells (1, 16, 27727, 1, 8, 20793) (by simp [yCells]))
      · by_cases h4 : r ^ n ≤ 1 / 4
        · exact checkCell_sound hn1 hr0 hr1 hL_lo_0_pos (by omega) (by omega) (by omega) (by omega) hL_lo hL_hi
            (by norm_num; linarith) (by norm_num; exact h4)
            (fun _ => ⟨by omega, (hnlog 1 8 20793 20796 (by simp) (by omega) (by omega)).2⟩)
            (fun _ => (hnlog 1 4 13861 13864 (by simp) (by omega) (by omega)).1)
            (hcells (1, 8, 20796, 1, 4, 13861) (by simp [yCells]))
        · by_cases h5 : r ^ n ≤ 3 / 8
          · exact checkCell_sound hn1 hr0 hr1 hL_lo_0_pos (by omega) (by omega) (by omega) (by omega) hL_lo hL_hi
              (by norm_num; linarith) (by norm_num; exact h5)
              (fun _ => ⟨by omega, (hnlog 1 4 13861 13864 (by simp) (by omega) (by omega)).2⟩)
              (fun _ => (hnlog 3 8 9807 9810 (by simp) (by omega) (by omega)).1)
              (hcells (1, 4, 13864, 3, 8, 9807) (by simp [yCells]))
          · by_cases h6 : r ^ n ≤ 1 / 2
            · exact checkCell_sound hn1 hr0 hr1 hL_lo_0_pos (by omega) (by omega) (by omega) (by omega) hL_lo hL_hi
                (by norm_num; linarith) (by norm_num; exact h6)
                (fun _ => ⟨by omega, (hnlog 3 8 9807 9810 (by simp) (by omega) (by omega)).2⟩)
                (fun _ => (hnlog 1 2 6930 6933 (by simp) (by omega) (by omega)).1)
                (hcells (3, 8, 9810, 1, 2, 6930) (by simp [yCells]))
            · by_cases h7 : r ^ n ≤ 5 / 8
              · exact checkCell_sound hn1 hr0 hr1 hL_lo_0_pos (by omega) (by omega) (by omega) (by omega) hL_lo hL_hi
                  (by norm_num; linarith) (by norm_num; exact h7)
                  (fun _ => ⟨by omega, (hnlog 1 2 6930 6933 (by simp) (by omega) (by omega)).2⟩)
                  (fun _ => (hnlog 5 8 4699 4702 (by simp) (by omega) (by omega)).1)
                  (hcells (1, 2, 6933, 5, 8, 4699) (by simp [yCells]))
              · by_cases h8 : r ^ n ≤ 3 / 4
                · exact checkCell_sound hn1 hr0 hr1 hL_lo_0_pos (by omega) (by omega) (by omega) (by omega) hL_lo hL_hi
                    (by norm_num; linarith) (by norm_num; exact h8)
                    (fun _ => ⟨by omega, (hnlog 5 8 4699 4702 (by simp) (by omega) (by omega)).2⟩)
                    (fun _ => (hnlog 3 4 2875 2878 (by simp) (by omega) (by omega)).1)
                    (hcells (5, 8, 4702, 3, 4, 2875) (by simp [yCells]))
                · by_cases h9 : r ^ n ≤ 7 / 8
                  · exact checkCell_sound hn1 hr0 hr1 hL_lo_0_pos (by omega) (by omega) (by omega) (by omega) hL_lo hL_hi
                      (by norm_num; linarith) (by norm_num; exact h9)
                      (fun _ => ⟨by omega, (hnlog 3 4 2875 2878 (by simp) (by omega) (by omega)).2⟩)
                      (fun _ => (hnlog 7 8 1334 1337 (by simp) (by omega) (by omega)).1)
                      (hcells (3, 4, 2878, 7, 8, 1334) (by simp [yCells]))
                  · exact checkCell_sound (p_lo := 7) (q_lo := 8) (nlog_ub_lo := 1337) (p_hi := 1) (q_hi := 1) (nlog_lb_hi := 0)
                      hn1 hr0 hr1 hL_lo_0_pos (by omega) (by omega) (by omega) (by omega) hL_lo hL_hi
                      (by norm_num; linarith) (by norm_num; exact hy1)
                      (fun _ => ⟨by omega, (hnlog 7 8 1334 1337 (by simp) (by omega) (by omega)).2⟩)
                      (fun h => by omega)
                      (hcells (7, 8, 1337, 1, 1, 0) (by simp [yCells]))

end BorweinH4

theorem OMA.asm_leaf5 : OMA.R_mo_29233_R1_H1_R1_H2_R1.H4 := by
  intro n r hn1 hn2 hr0 hr1
  have hrpos : 0 < r := by linarith
  have hL_ge := BorweinH4.LSaddle_ge_of_r_ge hn1 hr0 hr1
  have hL_le : BorweinH4.LSaddle n r ≤ 7000 :=
    le_trans (BorweinH4.LSaddle_le_n hrpos.le hr1) (by exact_mod_cast hn2)
  dsimp only
  change (∑ j ∈ Finset.Icc 0 (if BorweinH4.LSaddle n r ≤ 26 then 6 else if BorweinH4.LSaddle n r ≤ 54 then 7
        else if BorweinH4.LSaddle n r ≤ 120 then 8 else if BorweinH4.LSaddle n r ≤ 400 then 10
        else if BorweinH4.LSaddle n r ≤ 1500 then 11 else 13),
      BorweinH4.dW j * (2 * ∫ θ in ((11 / 20 : ℝ) / BorweinH4.LSaddle n r)..Real.pi, BorweinH4.Gfn n j r θ)) ≤
      (245 / 1000 : ℝ) * Real.sqrt (2 * Real.pi / BorweinH4.gSaddle n r) ∧
    (∑ j ∈ Finset.Icc 0 (if BorweinH4.LSaddle n r ≤ 26 then 6 else if BorweinH4.LSaddle n r ≤ 54 then 7
        else if BorweinH4.LSaddle n r ≤ 120 then 8 else if BorweinH4.LSaddle n r ≤ 400 then 10
        else if BorweinH4.LSaddle n r ≤ 1500 then 11 else 13),
      (if j = 0 then (1 : ℝ) else 3 * BorweinH4.dW j) *
        (2 * ∫ θ in ((11 / 20 : ℝ) / BorweinH4.LSaddle n r)..Real.pi, BorweinH4.Gfn n j r θ)) ≤
      (340 / 1000 : ℝ) * Real.sqrt (2 * Real.pi / BorweinH4.gSaddle n r)
  by_cases h1 : BorweinH4.LSaddle n r ≤ 26
  · rw [if_pos h1]
    exact BorweinH4.checkBand_sound hn1 hr0 hr1 (by omega) (by linarith) (by norm_num; exact h1) BorweinH4.checkBand0_ok
  · rw [if_neg h1]
    by_cases h2 : BorweinH4.LSaddle n r ≤ 54
    · rw [if_pos h2]
      exact BorweinH4.checkBand_sound hn1 hr0 hr1 (by omega) (by norm_num; linarith) (by norm_num; exact h2) BorweinH4.checkBand1_ok
    · rw [if_neg h2]
      by_cases h3 : BorweinH4.LSaddle n r ≤ 120
      · rw [if_pos h3]
        exact BorweinH4.checkBand_sound hn1 hr0 hr1 (by omega) (by norm_num; linarith) (by norm_num; exact h3) BorweinH4.checkBand2_ok
      · rw [if_neg h3]
        by_cases h4 : BorweinH4.LSaddle n r ≤ 400
        · rw [if_pos h4]
          exact BorweinH4.checkBand_sound hn1 hr0 hr1 (by omega) (by norm_num; linarith) (by norm_num; exact h4) BorweinH4.checkBand3_ok
        · rw [if_neg h4]
          by_cases h5 : BorweinH4.LSaddle n r ≤ 1500
          · rw [if_pos h5]
            exact BorweinH4.checkBand_sound hn1 hr0 hr1 (by omega) (by norm_num; linarith) (by norm_num; exact h5) BorweinH4.checkBand4_ok
          · rw [if_neg h5]
            exact BorweinH4.checkBand_sound hn1 hr0 hr1 (by omega) (by norm_num; linarith) (by norm_num; exact hL_le) BorweinH4.checkBand5_ok
end ASM5

theorem OMA.solution : OMA.R_mo_29233_R1_H1_R1.H2 :=
  OMA.R_mo_29233_R1_H1_R1_H2_R1.main OMA.asm_leaf2 OMA.asm_leaf3 OMA.asm_leaf4 OMA.asm_leaf5

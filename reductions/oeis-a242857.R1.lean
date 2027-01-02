import OMAStatements.S_oeis_a242857

-- Reduction oeis-a242857.R1 of A242857: Position of zeros in A242647.
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a242857_R1

open Real

/- The digit counter in board note 3450661 by @billylubanski suggested this
   approach. Here a step reads a digit c of the input. The auxiliary state
   a is -1, 0 or 1. For the unused input x the corresponding unused output
   is 2*x in state -1 and a + 2/(x-a) otherwise. The integer m counts the
   output digits removed. The two hypotheses only concern signed sums on
   the input orbit. The proof below connects them to the original ratios. -/
lemma tail_aux {x : ℝ} (hx : Irrational x) :
    Irrational (Int.fract x)⁻¹ ∧ 1 < (Int.fract x)⁻¹ ∧ 0 < Int.fract x := by
  have hf : Irrational (Int.fract x) := by
    exact hx.sub_intCast ⌊x⌋
  have hp := lt_of_le_of_ne (Int.fract_nonneg x) hf.ne_zero.symm
  exact ⟨hf.inv, (one_lt_inv₀ hp).mpr (Int.fract_lt_one x), hp⟩

lemma cf_ge {x : ℝ} (hx : Irrational x) (h : 1 < x) (n : ℕ) :
    1 ≤ x.convergent n := by
  have hi : 1 ≤ ⌊x⌋ := Int.le_floor.mpr (by simpa using h.le)
  induction n generalizing x with
  | zero =>
    rw [Real.convergent_zero]
    exact_mod_cast hi
  | succ n ih =>
    rw [Real.convergent_succ]
    obtain ⟨hy, h1, _⟩ := tail_aux hx
    have hr : 1 ≤ ((Int.fract x)⁻¹).convergent n := ih hy h1 (Int.le_floor.mpr (by simpa using h1.le))
    exact le_add_of_le_of_nonneg (by exact_mod_cast hi) (inv_nonneg.mpr (by linarith))

-- Prepending a digit and translating the integer part, including index zero.
lemma lead (z : ℤ) {t : ℝ} (ht : 1 < t) (n : ℕ) :
    ((z : ℝ) + 1 / t).convergent (n+1) =
      (z : ℚ) + (t.convergent n)⁻¹ := by
  have hf : ⌊(z : ℝ) + 1 / t⌋ = z := by
    rw [Int.floor_eq_iff]
    exact ⟨le_add_of_nonneg_right (by positivity),
      add_lt_add_right ((div_lt_one (by linarith : 0 < t)).mpr ht) _⟩
  rw [Real.convergent_succ, Int.fract, hf, add_sub_cancel_left, one_div, inv_inv]

lemma shift (z : ℤ) (t : ℝ) (n : ℕ) :
    ((z : ℝ) + t).convergent n = (z : ℚ) + t.convergent n := by
  cases n with
  | zero => simp [Int.floor_intCast_add]
  | succ n => simp [Real.convergent_succ, Int.floor_intCast_add, Int.fract_intCast_add, add_assoc]

lemma tail_eq (x : ℝ) : x = (⌊x⌋ : ℝ) + 1 / (Int.fract x)⁻¹ := by
  rw [one_div, inv_inv, Int.fract, add_sub_cancel]

-- The odd remainder uses the tail 1 + 2/(t-1). Its finite version
-- uses r, the reciprocal of a truncated tail, which can also be zero.
lemma odd_head {t : ℝ} (ht : 1 < t) {r : ℚ} (hr : 0 ≤ r) (hu : r < 1)
    (j : ℕ) (h : (1 + 2 / (t - 1)).convergent j = 1 + 2 * r / (1 - r)) :
    (2 / (1 + 1 / t)).convergent (j+1) = 2 / (1 + r) := by
  have ha : 0 < t - 1 := by linarith
  have hb : 1 < 1 + 2 / (t - 1) := by
    exact lt_add_of_pos_right _ (by positivity)
  have ht0 : 0 < t := by linarith
  have he : 2 / (1 + 1 / t) = ((1 : ℤ) : ℝ) + 1 / (1 + 2 / (t - 1)) := by
    push_cast
    field_simp
    ring
  rw [he, lead _ hb, h]
  have hu' : 0 < 1 - r := by linarith
  push_cast
  field_simp
  ring

lemma two_heads (a k : ℤ) (hk : 1 ≤ k) {v : ℝ} (hv : 1 < v)
    {w : ℚ} (j : ℕ) (h : v.convergent j = 2 / w) :
    ((a : ℝ) + 1 / ((k : ℝ) + 1 / v)).convergent (j+2) =
      (a : ℚ) + 2 / (2 * (k : ℚ) + w) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have ht : 1 < (k : ℝ) + 1 / v := lt_add_of_le_of_pos hk' (by positivity)
  rw [lead _ ht, lead _ hv, h, inv_div]
  congr 1
  rw [show (k : ℚ) + w / 2 = (2 * (k : ℚ) + w) / 2 by ring, inv_div]

lemma even_out (a k : ℤ) (hk : 1 ≤ k) {t : ℝ} (ht : 1 < t)
    {r : ℚ} (j : ℕ) (h : (2*t).convergent j = 2 / r) :
    ((a : ℝ) + 2 / (2 * (k : ℝ) + 1 / t)).convergent (j+2) =
      (a : ℚ) + 2 / (2 * (k : ℚ) + r) := by
  have hv : 1 < 2*t := by linarith
  rw [show 2 * (k : ℝ) + 1 / t = 2 * ((k : ℝ) + 1 / (2*t)) by
        have ht0 : 0 < t := by linarith
        field_simp,
      div_mul_eq_div_div, div_self (by norm_num : (2 : ℝ) ≠ 0)]
  exact two_heads a k hk hv j h

lemma odd_out (a k : ℤ) (hk : 1 ≤ k) {t : ℝ} (ht : 1 < t)
    {r : ℚ} (hr : 0 ≤ r) (hu : r < 1) (j : ℕ)
    (h : (1 + 2 / (t - 1)).convergent j = 1 + 2 * r / (1 - r)) :
    ((a : ℝ) + 2 / (2 * (k : ℝ) + 1 + 1 / t)).convergent (j+3) =
      (a : ℚ) + 2 / (2 * (k : ℚ) + 1 + r) := by
  have hv : 1 < 2 / (1 + 1 / t) := by
    rw [lt_div_iff₀ (by positivity), one_mul]
    linarith [(div_lt_one (by linarith : 0 < t)).mpr ht]
  rw [show 2 * (k : ℝ) + 1 + 1 / t = 2 * ((k : ℝ) + 1 / (2 / (1 + 1 / t))) by
        rw [one_div (2 / _), inv_div]; ring,
      div_mul_eq_div_div, div_self (by norm_num : (2 : ℝ) ≠ 0), add_assoc (2 * (k : ℚ))]
  exact two_heads a k hk hv (j+1) (odd_head ht hr hu j h)

-- For a nonnegative state the number of output digits removed depends
-- on b = c-a. The cases are 0, 1, positive even and odd at least 3.
lemma low_out (a b : ℤ) (hb : 0 ≤ b) {t : ℝ} (ht : 1 < t)
    {r : ℚ} (hr : 0 ≤ r) (j : ℕ) :
    let s : ℤ := if b % 2 = 0 then -1 else 1
    let d := if b < 2 then b.toNat else if b % 2 = 0 then 2 else 3
    (s < 0 → 0 < r) → (s = 1 → r < 1) →
    (if s < 0 then 2*t else (s : ℝ) + 2 / (t-s)).convergent j =
      (if s < 0 then 2/r else (s : ℚ) + 2*r / (1-s*r)) →
    ((a : ℝ) + 2 / (b + 1 / t)).convergent (j+d) = (a : ℚ) + 2 / (b+r) := by
  dsimp only
  by_cases he : b % 2 = 0
  · simp only [if_pos he]
    norm_num
    by_cases h0 : b = 0
    · subst b
      simp [shift]
    · have hk : 1 ≤ b / 2 := by omega
      have hh := even_out a (b/2) hk ht (r:=r) j
      have hq : b = 2 * (b/2) := by omega
      have hc : (b : ℝ) = 2 * (↑(b/2 : ℤ) : ℝ) := by exact_mod_cast hq
      have hd : (b : ℚ) = 2 * (↑(b/2 : ℤ) : ℚ) := by exact_mod_cast hq
      rw [if_neg (by omega : ¬b ≤ 1), hc, hd, ← one_div t]
      exact fun _ => hh
  · simp only [if_neg he]
    norm_num
    by_cases h1 : b = 1
    · subst b
      intro hu h
      simp only [if_pos (show (1 : ℤ) ≤ 1 by decide), Int.toNat_one, Int.cast_one,
        ← one_div t, shift, odd_head ht hr hu j h]
    · have hk : 1 ≤ b / 2 := by omega
      have hq : b = 2 * (b/2) + 1 := by omega
      have hc : (b : ℝ) = 2 * (↑(b/2 : ℤ) : ℝ) + 1 := by exact_mod_cast hq
      have hd : (b : ℚ) = 2 * (↑(b/2 : ℤ) : ℚ) + 1 := by exact_mod_cast hq
      rw [if_neg (by omega : ¬b ≤ 1), hc, hd, ← one_div t]
      exact fun hu => odd_out a (b/2) hk ht hr hu j

lemma step_out (c a : ℤ) (hc : 1 ≤ c) (ha : a ≤ 1)
    {t : ℝ} (ht : 1 < t) {r : ℚ} (hr : 0 ≤ r) (j : ℕ) :
    let b := c - a
    let s : ℤ := if a < 0 then 0 else if b % 2 = 0 then -1 else 1
    let d := if a < 0 then 0 else if b < 2 then b.toNat else if b % 2 = 0 then 2 else 3
    (s < 0 → 0 < r) → (s = 1 → r < 1) →
    (if s < 0 then 2*t else (s : ℝ) + 2 / (t-s)).convergent j =
      (if s < 0 then 2/r else (s : ℚ) + 2*r / (1-s*r)) →
    (a = 1 → ((c : ℚ) + r)⁻¹ < 1) ∧
    (if a < 0 then 2*((c : ℝ) + 1/t) else (a : ℝ) + 2 / (c + 1/t - a)).convergent (j+d) =
      (if a < 0 then 2 / ((c : ℚ) + r)⁻¹ else (a : ℚ) +
        2 * ((c : ℚ) + r)⁻¹ / (1 - a*((c : ℚ) + r)⁻¹)) := by
  dsimp only
  have hc' : (1 : ℚ) ≤ c := by exact_mod_cast hc
  have hp : 0 < (c : ℚ) + r := by linarith
  by_cases hn : a < 0
  · simp only [if_pos hn, lt_self_iff_false, ↓reduceIte, Int.cast_zero, sub_zero, zero_mul,
      div_one, zero_add, Nat.add_zero]
    intro _ _ h
    refine ⟨by omega, ?_⟩
    rw [show 2*((c : ℝ) + 1/t) = ((2*c : ℤ) : ℝ) + 2 / t by push_cast; ring,
      shift, h, div_inv_eq_mul]
    push_cast
    ring
  · simp only [if_neg hn]
    intro hl hu h
    have hpos : (a : ℚ) < (c : ℚ) + r := by
      rcases lt_or_eq_of_le (show a ≤ c by omega) with he|he
      · have : (a : ℚ) < c := by exact_mod_cast he
        linarith
      · have hs : (if (c - a) % 2 = 0 then (-1 : ℤ) else 1) < 0 := by
          simp [he]
        linarith [hl hs, show (a : ℚ) = c by exact_mod_cast he]
    refine ⟨fun he => (inv_lt_one₀ hp).mpr (by simpa [he] using hpos), ?_⟩
    have hh := low_out a (c-a) (by omega) ht hr j hl hu h
    rw [show (c : ℝ) + 1/t - a = ((c-a : ℤ) : ℝ) + 1/t by push_cast; ring, hh]
    push_cast
    have hz : (c : ℚ) + r - a ≠ 0 := by linarith
    rw [show (c : ℚ) - a + r = c + r - a by ring]
    field_simp

lemma step_parity {c a : ℤ} (hc : 1 ≤ c) (ha : a ≤ 1)
    {k m : ℕ} (hp : (if a < 0 then m else m+1) % 2 = k % 2) :
    let b := c - a
    let s : ℤ := if a < 0 then 0 else if b % 2 = 0 then -1 else 1
    let d := if a < 0 then 0 else if b < 2 then b.toNat else if b % 2 = 0 then 2 else 3
    (if s < 0 then m+d else m+d+1) % 2 = (k+1) % 2 ∧
      (m < k → k+1 ≤ m+d → 0 ≤ a ∧ 2 ≤ b ∧ m+1=k) := by
  dsimp only
  split_ifs at * <;> omega

-- After k digits, any valid pair of finite residuals can be lifted back
-- through the prefix. An empty input residual (n = 0) is encoded by r = 0.
-- This is allowed only in the states 0 and 1.
lemma orbit_aux (k : ℕ) :
  let f := fun p : ℝ × ℤ × ℕ =>
    let a := p.2.1
    let b := ⌊p.1⌋ - a
    let s : ℤ := if a < 0 then 0 else if b % 2 = 0 then -1 else 1
    let d := if a < 0 then 0 else if b < 2 then b.toNat else if b % 2 = 0 then 2 else 3
    ((Int.fract p.1)⁻¹, s, p.2.2 + d)
  let P : ℕ → ℝ × ℤ × ℕ → Prop := fun k (p : ℝ × ℤ × ℕ) =>
    let x := p.1
    let a := p.2.1
    let m := p.2.2
    Irrational x ∧ 1 < x ∧ a ≤ 1 ∧ (if a < 0 then m else m+1) % 2 = k % 2 ∧
    ∀ (n j : ℕ) (r : ℚ), (n = 0 ∧ r = 0 ∨ ∃ i, n = i+1 ∧ r = (x.convergent i)⁻¹) →
      0 ≤ r → (a < 0 → 0 < r) → (a = 1 → r < 1) →
      (if a < 0 then 2*x else (a : ℝ) + 2 / (x-a)).convergent j =
        (if a < 0 then 2/r else (a : ℚ) + 2*r / (1-a*r)) →
      (2*π).convergent (m+j) = 2 * Real.convergent π (k+n-1)
  P k (f^[k] (π, -1, 0)) := by
  intro f P
  induction k with
  | zero =>
    change P 0 (π, -1, 0)
    refine ⟨irrational_pi, by change 1 < π; linarith [pi_gt_three], by decide, by decide, ?_⟩
    intro n j r hn hr hl _ h
    change (2*π).convergent (0+j) = 2 * Real.convergent π (0+n-1)
    change (2*π).convergent j = 2/r at h
    have hpos := hl (by decide)
    rcases hn with ⟨_, rfl⟩ | ⟨i, rfl, hr'⟩
    · exact False.elim (lt_irrefl _ hpos)
    · change r = (Real.convergent π i)⁻¹ at hr'
      rw [zero_add, h, hr', div_inv_eq_mul, zero_add, Nat.add_sub_cancel]
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    generalize f^[k] (π, -1, 0) = p at ih ⊢
    obtain ⟨x, a, m⟩ := p
    rcases ih with ⟨hx, hx1, ha, hp, ih⟩
    obtain ⟨ht, ht1, _⟩ := tail_aux hx
    have hc : 1 ≤ ⌊x⌋ := Int.le_floor.mpr (by simpa using hx1.le)
    dsimp only [P, f] at *
    refine ⟨ht, ht1, ?_, (step_parity hc ha hp).1, ?_⟩
    · split_ifs <;> omega
    intro n j r hn hr hl hu h
    have hz := step_out ⌊x⌋ a hc ha ht1 hr j hl hu h
    rw [← tail_eq x] at hz
    have hc' : (1 : ℚ) ≤ ⌊x⌋ := by exact_mod_cast hc
    have hpos : 0 < ((⌊x⌋ : ℚ) + r)⁻¹ := inv_pos.mpr (by linarith)
    have he : (⌊x⌋ : ℚ) + r = x.convergent n := by
      rcases hn with ⟨rfl, rfl⟩ | ⟨i, rfl, rfl⟩
      · rw [add_zero, Real.convergent_zero]
      · rw [Real.convergent_succ]
    rw [Nat.add_assoc, Nat.add_comm _ j, Nat.succ_add]
    exact ih (n+1) _ _ (Or.inr ⟨n, rfl, by rw [he]⟩) hpos.le (fun _ => hpos) hz.1 hz.2

-- A crossing from below forces m+1=k and b at least two. Thus the
-- output floor is a and the empty residual gives equal-index convergents.
lemma crossing (k : ℕ) :
  let f := fun p : ℝ × ℤ × ℕ =>
    let a := p.2.1
    let b := ⌊p.1⌋ - a
    let s : ℤ := if a < 0 then 0 else if b % 2 = 0 then -1 else 1
    let d := if a < 0 then 0 else if b < 2 then b.toNat else if b % 2 = 0 then 2 else 3
    ((Int.fract p.1)⁻¹, s, p.2.2 + d)
  (f^[k] (π, -1, 0)).2.2 < k → k+1 ≤ (f^[k+1] (π, -1, 0)).2.2 →
    (2*π).convergent (k-1) = 2 * Real.convergent π (k-1) := by
  intro f
  let P : ℕ → ℝ × ℤ × ℕ → Prop := fun k (p : ℝ × ℤ × ℕ) =>
    let x := p.1
    let a := p.2.1
    let m := p.2.2
    Irrational x ∧ 1 < x ∧ a ≤ 1 ∧ (if a < 0 then m else m+1) % 2 = k % 2 ∧
    ∀ (n j : ℕ) (r : ℚ), (n = 0 ∧ r = 0 ∨ ∃ i, n = i+1 ∧ r = (x.convergent i)⁻¹) →
      0 ≤ r → (a < 0 → 0 < r) → (a = 1 → r < 1) →
      (if a < 0 then 2*x else (a : ℝ) + 2 / (x-a)).convergent j =
        (if a < 0 then 2/r else (a : ℚ) + 2*r / (1-a*r)) →
      (2*π).convergent (m+j) = 2 * Real.convergent π (k+n-1)
  have hi : P k (f^[k] (π, -1, 0)) := orbit_aux k
  rw [Function.iterate_succ_apply']
  generalize f^[k] (π, -1, 0) = p at hi ⊢
  obtain ⟨x,a,m⟩ := p
  dsimp only [P, f] at hi ⊢
  obtain ⟨hx, hx1, ha, hp, hi⟩ := hi
  intro hlow hhigh
  have hc : 1 ≤ ⌊x⌋ := Int.le_floor.mpr (by simpa using hx1.le)
  obtain ⟨ha0,hb,hm⟩ := (step_parity hc ha hp).2 hlow hhigh
  have he : 2 < x - a := by
    have hd : (2 : ℝ) ≤ ⌊x⌋ - (a : ℝ) := by exact_mod_cast hb
    have hf := (tail_aux hx).2.2
    rw [Int.fract] at hf
    linarith
  have hf : ⌊(a : ℝ) + 2 / (x - a)⌋ = a := by
    rw [Int.floor_eq_iff]
    have ht : 0 < x - a := by linarith
    exact ⟨le_add_of_nonneg_right (by positivity),
      add_lt_add_right ((div_lt_one ht).mpr he) _⟩
  have hh := hi 0 0 0 (Or.inl ⟨rfl, rfl⟩) le_rfl (by omega) (by simp)
    (by simp only [if_neg (not_lt.mpr ha0), Real.convergent_zero, hf]; simp)
  simpa only [Nat.add_zero, show k-1=m by omega] using hh

lemma get_crossing (g : ℕ → ℕ) (h₁ : ∀ N, ∃ k > N, g k < k)
    (h₂ : ∀ N, ∃ k > N, k ≤ g k) (N : ℕ) :
    ∃ k > N, g k < k ∧ k+1 ≤ g (k+1) := by
  obtain ⟨i, hi, hi'⟩ := h₁ N
  by_contra hn
  push Not at hn
  have ht : ∀ k ≥ i, g k < k := by
    intro k h
    induction k, h using Nat.le_induction with
    | base => exact hi'
    | succ k hk ih => exact hn k (by omega) ih
  obtain ⟨j,hj,hj'⟩ := h₂ i
  exact not_lt_of_ge hj' (ht j hj.le)

lemma solve_from_counts
    (h₁ : let f := (fun p : ℝ × ℤ × ℕ =>
            let a := p.2.1
            let b := ⌊p.1⌋ - a
            let s : ℤ := if a < 0 then 0 else if b % 2 = 0 then -1 else 1
            let d := if a < 0 then 0 else if b < 2 then b.toNat else if b % 2 = 0 then 2 else 3
            ((Int.fract p.1)⁻¹, s, p.2.2 + d))
          ∀ N : ℕ, ∃ k > N, (f^[k] (π, -1, 0)).2.2 < k)
    (h₂ : let f := (fun p : ℝ × ℤ × ℕ =>
            let a := p.2.1
            let b := ⌊p.1⌋ - a
            let s : ℤ := if a < 0 then 0 else if b % 2 = 0 then -1 else 1
            let d := if a < 0 then 0 else if b < 2 then b.toNat else if b % 2 = 0 then 2 else 3
            ((Int.fract p.1)⁻¹, s, p.2.2 + d))
          ∀ N : ℕ, ∃ k > N, k ≤ (f^[k] (π, -1, 0)).2.2) :
    OMA.S_oeis_a242857.zeroPositions.Infinite := by
  let f := fun p : ℝ × ℤ × ℕ =>
    let a := p.2.1
    let b := ⌊p.1⌋ - a
    let s : ℤ := if a < 0 then 0 else if b % 2 = 0 then -1 else 1
    let d := if a < 0 then 0 else if b < 2 then b.toNat else if b % 2 = 0 then 2 else 3
    ((Int.fract p.1)⁻¹, s, p.2.2 + d)
  rw [Set.infinite_iff_exists_gt]
  intro N
  obtain ⟨k,hk,hlo,hhi⟩ := get_crossing (fun k => (f^[k] (π, -1, 0)).2.2) h₁ h₂ N
  have hh := crossing k hlo hhi
  refine ⟨k, ⟨by omega, ?_⟩, hk⟩
  unfold OMA.S_oeis_a242857.a242647 OMA.S_oeis_a242857.conv
  have hpos := cf_ge irrational_pi (by linarith [pi_gt_three]) (k-1)
  have he : (0 : ℝ) < (Real.convergent π (k-1) : ℝ) := by
    exact_mod_cast (show 0 < Real.convergent π (k-1) by linarith)
  rw [_root_.sign_eq_zero_iff, sub_eq_zero, Real.convs_eq_convergent,
    Real.convs_eq_convergent, div_eq_iff he.ne', hh]
  push_cast
  rfl

-- The weight is the number of removed output digits minus one.
lemma balance (k : ℕ) :
  let f := fun p : ℝ × ℤ × ℕ =>
    let a := p.2.1
    let b := ⌊p.1⌋ - a
    let s : ℤ := if a < 0 then 0 else if b % 2 = 0 then -1 else 1
    let d := if a < 0 then 0 else if b < 2 then b.toNat else if b % 2 = 0 then 2 else 3
    ((Int.fract p.1)⁻¹, s, p.2.2 + d)
  let g := fun p : ℝ × ℤ =>
    let b := ⌊p.1⌋ - p.2
    ((Int.fract p.1)⁻¹, if p.2 < 0 then (0 : ℤ) else if b % 2 = 0 then -1 else 1)
  let w := fun p : ℝ × ℤ =>
    let b := ⌊p.1⌋ - p.2
    if p.2 < 0 ∨ b = 0 then (-1 : ℤ) else if b = 1 then 0 else if b % 2 = 0 then 1 else 2
  let p := f^[k] (π,-1,0)
  (p.1,p.2.1) = g^[k] (π,-1) ∧
    (∑ i ∈ Finset.range k, w (g^[i] (π, -1))) = (p.2.2 : ℤ) - k := by
  intro f g w
  induction k with
  | zero => simp
  | succ k ih =>
    have hx : 1 < (f^[k] (π,-1,0)).1 := (orbit_aux k).2.1
    have ha : (f^[k] (π,-1,0)).2.1 ≤ 1 := (orbit_aux k).2.2.1
    dsimp only at ih ⊢
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply' g, Finset.sum_range_succ,
      ih.2, ← ih.1]
    generalize f^[k] (π,-1,0) = p at hx ha ⊢
    obtain ⟨x,a,m⟩ := p
    change 1 < x at hx
    change a ≤ 1 at ha
    have hc : 1 ≤ ⌊x⌋ := Int.le_floor.mpr (by simpa using hx.le)
    refine ⟨rfl, ?_⟩
    dsimp only [w, f]
    split_ifs <;> omega

-- At a tie the parity invariant forces state -1, whose next cost is zero.
lemma after_tie (k : ℕ) :
  let f := fun p : ℝ × ℤ × ℕ =>
    let a := p.2.1
    let b := ⌊p.1⌋ - a
    let s : ℤ := if a < 0 then 0 else if b % 2 = 0 then -1 else 1
    let d := if a < 0 then 0 else if b < 2 then b.toNat else if b % 2 = 0 then 2 else 3
    ((Int.fract p.1)⁻¹, s, p.2.2 + d)
  (f^[k] (π,-1,0)).2.2 = k → (f^[k+1] (π,-1,0)).2.2 < k+1 := by
  intro f
  have h : (if (f^[k] (π,-1,0)).2.1 < 0 then (f^[k] (π,-1,0)).2.2
      else (f^[k] (π,-1,0)).2.2+1) % 2 = k % 2 := (orbit_aux k).2.2.2.1
  rw [Function.iterate_succ_apply']
  generalize f^[k] (π,-1,0) = p at h ⊢
  obtain ⟨x,a,m⟩ := p
  dsimp only [f] at h ⊢
  intro hm
  rw [if_pos (by split_ifs at h <;> omega : a < 0)]
  omega

-- These two bounds are on a single expansion. The Gauss map reads the
-- digits of pi starting with its integer part. Its auxiliary coordinate
-- takes only the values -1, 0, 1. The two bounds may use different indices.
def H1 : Prop :=
  let g := fun p : ℝ × ℤ =>
    let b := ⌊p.1⌋ - p.2
    ((Int.fract p.1)⁻¹, if p.2 < 0 then (0 : ℤ) else if b % 2 = 0 then -1 else 1)
  let w := fun p : ℝ × ℤ =>
    let b := ⌊p.1⌋ - p.2
    if p.2 < 0 ∨ b = 0 then (-1 : ℤ) else if b = 1 then 0 else if b % 2 = 0 then 1 else 2
  ∀ N : ℕ, ∃ k > N, (∑ i ∈ Finset.range k, w (g^[i] (π, -1))) ≤ 0

def H2 : Prop :=
  let g := fun p : ℝ × ℤ =>
    let b := ⌊p.1⌋ - p.2
    ((Int.fract p.1)⁻¹, if p.2 < 0 then (0 : ℤ) else if b % 2 = 0 then -1 else 1)
  let w := fun p : ℝ × ℤ =>
    let b := ⌊p.1⌋ - p.2
    if p.2 < 0 ∨ b = 0 then (-1 : ℤ) else if b = 1 then 0 else if b % 2 = 0 then 1 else 2
  ∀ N : ℕ, ∃ k > N, 0 ≤ ∑ i ∈ Finset.range k, w (g^[i] (π, -1))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a242857.main := by
  intro h₁ h₂
  let f := fun p : ℝ × ℤ × ℕ =>
    let a := p.2.1
    let b := ⌊p.1⌋ - a
    let s : ℤ := if a < 0 then 0 else if b % 2 = 0 then -1 else 1
    let d := if a < 0 then 0 else if b < 2 then b.toNat else if b % 2 = 0 then 2 else 3
    ((Int.fract p.1)⁻¹, s, p.2.2 + d)
  apply solve_from_counts
  · intro _ N
    obtain ⟨k,hk,hs⟩ := h₁ N
    rw [(balance k).2] at hs
    have hm : (f^[k] (π,-1,0)).2.2 ≤ k := by
      exact_mod_cast sub_nonpos.mp hs
    rcases lt_or_eq_of_le hm with hl|he
    · exact ⟨k,hk,hl⟩
    · exact ⟨k+1, by omega, after_tie k he⟩
  · intro _ N
    obtain ⟨k,hk,hs⟩ := h₂ N
    rw [(balance k).2] at hs
    exact ⟨k,hk, by exact_mod_cast sub_nonneg.mp hs⟩

end OMA.R_oeis_a242857_R1

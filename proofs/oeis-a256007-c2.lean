import OMAStatements.S_oeis_a256007_c2

open OMA.S_oeis_a256007_c2

namespace Orbit256007

private theorem sq : phi ^ 2 = phi + 1 := Real.goldenRatio_sq

private theorem limits : 1.618 < phi ∧ phi < 1.619 := by
  have hp : 0 < phi := by unfold phi; positivity
  constructor <;> nlinarith [sq]

private theorem pos : 0 < phi := by linarith [limits.1]

private theorem oddBounds {n : ℕ} (h : n % 2 = 1) :
    (step n : ℝ) < n * phi ∧ (n : ℝ) * phi < step n + 1 := by
  rw [step, if_pos h]
  have irr : Irrational phi := Real.goldenRatio_irrational
  have hn : n ≠ 0 := by omega
  exact ⟨lt_of_le_of_ne (Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) pos.le))
    ((irr.natCast_mul hn).ne_nat _).symm, Nat.lt_floor_add_one _⟩

private theorem evenBounds {n : ℕ} (h : n % 2 = 0) :
    (step n : ℝ) * phi ≤ n ∧ (n : ℝ) < (step n + 1) * phi := by
  rw [step, if_neg (show n % 2 ≠ 1 by omega)]
  exact ⟨(le_div_iff₀ pos).mp (Nat.floor_le (div_nonneg (Nat.cast_nonneg _) pos.le)),
    (div_lt_iff₀ pos).mp (Nat.lt_floor_add_one _)⟩

private theorem shift (n : ℕ) : bounded n ↔ bounded (step n) := by
  constructor
  · rintro ⟨B, h⟩
    exact ⟨B, fun k => by simpa only [Function.iterate_succ_apply] using h (k+1)⟩
  · rintro ⟨B, h⟩
    refine ⟨max n B, ?_⟩
    rintro (_ | k)
    · exact le_max_left _ _
    · rw [Function.iterate_succ_apply]
      exact le_trans (h k) (le_max_right _ _)

private theorem fixed {n : ℕ} (h : step n = n) : bounded n :=
  ⟨n, fun k => le_of_eq (Function.iterate_fixed h k)⟩

private theorem up {n : ℕ} (hn : 1 < n) (h : n % 2 = 1) : n < step n := by
  have hl : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have : (n : ℝ) < step n := by nlinarith [limits.1, (oddBounds h).2]
  exact_mod_cast this

/- For consecutive odd values the floor error x is in (0,1).
   Multiplication by φ sends the second value to n + step n - (φ-1)x. -/
private theorem nextOdd {n : ℕ} (h : n % 2 = 1) (h' : step n % 2 = 1) :
    step (step n) % 2 = 1 := by
  obtain ⟨a, b⟩ := oddBounds h
  obtain ⟨c, d⟩ := oddBounds h'
  have e : (step n : ℝ) * phi =
      n + (step n : ℝ) - (phi - 1) * (n * phi - step n) := by
    linear_combination (n : ℝ) * sq
  have lo := mul_pos (show 0 < phi - 1 by linarith [limits.1]) (sub_pos.mpr a)
  have hi := mul_lt_mul_of_pos_left (show (n : ℝ) * phi - step n < 1 by linarith)
    (show 0 < phi - 1 by linarith [limits.1])
  have u : (step (step n) : ℝ) < n + (step n : ℝ) := by linarith
  have v : (n : ℝ) + step n < step (step n) + (2 : ℝ) := by linarith [limits.2]
  have u' : step (step n) < n + step n := by exact_mod_cast u
  have v' : n + step n < step (step n) + 2 := by exact_mod_cast v
  omega

private theorem escape {n : ℕ} (hn : 1 < n) (h : n % 2 = 1) (h' : step n % 2 = 1) :
    ¬ bounded n := by
  rintro ⟨B, hb⟩
  have grow (k : ℕ) : n + k ≤ step^[k] n ∧ step^[k] n % 2 = 1 ∧
      step (step^[k] n) % 2 = 1 := by
    induction k with
    | zero => exact ⟨le_rfl, h, h'⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨a, b, c⟩ := ih
      have := up (by omega) b
      exact ⟨by omega, c, nextOdd b c⟩
  have := (grow B).1
  have := hb B
  omega

private theorem downTwo {n : ℕ} (h : n % 2 = 1) (h' : step n % 2 = 0) :
    step (step n) = n - 1 := by
  obtain ⟨a, b⟩ := oddBounds h
  obtain ⟨c, d⟩ := evenBounds h'
  have u : (step (step n) : ℝ) < n := lt_of_mul_lt_mul_right (c.trans_lt a) pos.le
  have v : (n : ℝ) < (step (step n) : ℝ) + 2 := by
    apply lt_of_mul_lt_mul_right _ pos.le
    linarith [limits.1]
  have u' : step (step n) < n := by exact_mod_cast u
  have v' : n < step (step n) + 2 := by exact_mod_cast v
  omega

private theorem down {n : ℕ} (hn : 0 < n) (h : n % 2 = 0) : step n < n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have : (step n : ℝ) < n := by
    apply lt_of_mul_lt_mul_right _ pos.le
    nlinarith [(evenBounds h).1, limits.1]
  exact_mod_cast this

/- The errors at successive doubled Fibonacci numbers differ by a factor 1 - φ. -/
private theorem approxFib (i : ℕ) (hi : 2 ≤ i) :
    |(2 * Nat.fib (i+2) : ℝ) * phi - 2 * Nat.fib (i+3)| < 1/3 := by
  induction i, hi using Nat.le_induction with
  | base =>
    norm_num [show Nat.fib 4 = 3 by decide, show Nat.fib 5 = 5 by decide, abs_lt]
    constructor <;> linarith [limits.1, limits.2]
  | succ i _ ih =>
    have eq : (2 * Nat.fib (i+4) : ℝ) =
        2 * Nat.fib (i+2) + 2 * Nat.fib (i+3) := by
      rw [Nat.fib_add_two (n := i+2)]
      push_cast
      ring
    change |(2 * Nat.fib (i+3) : ℝ) * phi - 2 * Nat.fib (i+4)| < 1/3
    have e : (2 * Nat.fib (i+3) : ℝ) * phi - 2 * Nat.fib (i+4) =
        (1 - phi) * ((2 * Nat.fib (i+2) : ℝ) * phi - 2 * Nat.fib (i+3)) := by
      rw [eq]
      linear_combination 2 * (Nat.fib (i+2) : ℝ) * sq
    rw [e, abs_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _)
      (abs_le.mpr ⟨by linarith [limits.2], by linarith [pos]⟩)) ih

private theorem bigIndex {i n : ℕ} (hn : 4 < n) (h : n ≤ 2 * Nat.fib (i+2)) :
    2 ≤ i := by
  by_contra! e
  have hm := Nat.fib_mono (show i+2 ≤ 3 by omega)
  rw [show Nat.fib 3 = 2 by decide] at hm
  omega

private theorem smallGood {n : ℕ} (hn : n ≤ 6) : good n := by
  by_cases h : n ≤ 2
  · exact ⟨0, by change 2 * 1 ≤ n + 2; omega, by change n ≤ 2 * 1; omega⟩
  by_cases k : n ≤ 4
  · exact ⟨1, by change 2 * 2 ≤ n + 2; omega, by change n ≤ 2 * 2; omega⟩
  exact ⟨2, by change 2 * 3 ≤ n + 2; omega, by change n ≤ 2 * 3; omega⟩

private theorem evenGood {n : ℕ} (h : n % 2 = 0) :
    good n ↔ good (step n) := by
  obtain ⟨a,b⟩ := evenBounds h
  by_cases hn : n ≤ 8
  · have u : (n : ℝ) ≤ 8 := by exact_mod_cast hn
    have v : (step n : ℝ) < 6 := by
      apply lt_of_mul_lt_mul_right _ pos.le
      linarith [limits.1]
    have w : step n < 6 := by exact_mod_cast v
    refine iff_of_true ?_ (smallGood (by omega))
    by_cases e : n = 8
    · subst n; exact ⟨3, by decide⟩
    exact smallGood (by omega)
  have hn' : (10 : ℝ) ≤ n := by exact_mod_cast (show 10 ≤ n by omega)
  have hm : 4 < step n := by
    have : (4 : ℝ) < step n := by
      apply lt_of_mul_lt_mul_right _ pos.le
      linarith [limits.2]
    exact_mod_cast this
  constructor
  · rintro ⟨_ | i, l, u⟩
    · change n ≤ 2 * 1 at u; omega
    have hi : 2 ≤ i := by
      by_contra! he
      have hm' := Nat.fib_mono (show i+1+2 ≤ 4 by omega)
      rw [show Nat.fib 4 = 3 by decide] at hm'
      omega
    obtain ⟨p,q⟩ := abs_lt.mp (approxFib i hi)
    have l' : 2 * (Nat.fib (i+3) : ℝ) ≤ n + 2 := by exact_mod_cast l
    have u' : (n : ℝ) ≤ 2 * Nat.fib (i+3) := by exact_mod_cast u
    refine ⟨i, ?_, ?_⟩
    · by_contra! e
      have t : (step n : ℝ) + 3 ≤ 2 * Nat.fib (i+2) := by
        exact_mod_cast (show step n + 3 ≤ 2 * Nat.fib (i+2) by omega)
      linarith [mul_le_mul_of_nonneg_right t pos.le, limits.1]
    · by_contra! e
      have t : 2 * (Nat.fib (i+2) : ℝ) + 1 ≤ step n := by
        exact_mod_cast (show 2 * Nat.fib (i+2) + 1 ≤ step n by omega)
      linarith [mul_le_mul_of_nonneg_right t pos.le, limits.1]
  · rintro ⟨i, l, u⟩
    obtain ⟨p,q⟩ := abs_lt.mp (approxFib i (bigIndex hm u))
    have l' : 2 * (Nat.fib (i+2) : ℝ) ≤ step n + 2 := by exact_mod_cast l
    have u' : (step n : ℝ) ≤ 2 * Nat.fib (i+2) := by exact_mod_cast u
    have v : (2 : ℝ) * Nat.fib (i+3) < n + 4 := by
      linarith [mul_le_mul_of_nonneg_right l' pos.le, limits.2]
    have w : (n : ℝ) < 2 * Nat.fib (i+3) + 2 := by
      linarith [mul_le_mul_of_nonneg_right u' pos.le, limits.2]
    have v' : 2 * Nat.fib (i+3) < n + 4 := by exact_mod_cast v
    have w' : n < 2 * Nat.fib (i+3) + 2 := by exact_mod_cast w
    exact ⟨i+1, by change 2 * Nat.fib (i+3) ≤ n + 2; omega,
      by change n ≤ 2 * Nat.fib (i+3); omega⟩

private theorem oddGood {n : ℕ} (hn : 1 < n) (h : n % 2 = 1) :
    good n ↔ step n % 2 = 0 ∧ good (n-1) := by
  by_cases hs : n ≤ 5
  · refine iff_of_true (smallGood (by omega)) ⟨?_, smallGood (by omega)⟩
    have hp := pos
    rcases (show n = 3 ∨ n = 5 by omega) with rfl | rfl
    · have e : step 3 = 4 := by
        rw [step, if_pos h, Nat.floor_eq_iff (by positivity)]
        norm_num
        constructor <;> linarith [limits.1, limits.2]
      rw [e]
    · have e : step 5 = 8 := by
        rw [step, if_pos h, Nat.floor_eq_iff (by positivity)]
        norm_num
        constructor <;> linarith [limits.1, limits.2]
      rw [e]
  obtain ⟨a,b⟩ := oddBounds h
  constructor
  · rintro ⟨i,l,u⟩
    refine ⟨?_, i, by omega, by omega⟩
    obtain ⟨p,q⟩ := abs_lt.mp (approxFib i (bigIndex (by omega) u))
    have he : (n : ℝ) + 1 = 2 * Nat.fib (i+2) := by
      exact_mod_cast (show n + 1 = 2 * Nat.fib (i+2) by omega)
    have eq := congrArg (fun x : ℝ => x * phi) he
    have v : (step n : ℝ) + 3 > 2 * Nat.fib (i+3) := by linarith [limits.2]
    have w : (step n : ℝ) + 1 < 2 * Nat.fib (i+3) := by linarith [limits.1]
    have v' : step n + 3 > 2 * Nat.fib (i+3) := by exact_mod_cast v
    have w' : step n + 1 < 2 * Nat.fib (i+3) := by exact_mod_cast w
    omega
  · rintro ⟨hes, i, l, u⟩
    refine ⟨i, by omega, ?_⟩
    by_contra! hc
    obtain ⟨p,q⟩ := abs_lt.mp (approxFib i (bigIndex (by omega) u))
    have he : (n : ℝ) = 2 * Nat.fib (i+2) + 1 := by
      exact_mod_cast (show n = 2 * Nat.fib (i+2) + 1 by omega)
    rw [he] at a b
    have v : (step n : ℝ) > 2 * Nat.fib (i+3) := by linarith [limits.1]
    have w : (step n : ℝ) < 2 * Nat.fib (i+3) + 2 := by linarith [limits.2]
    have v' : step n > 2 * Nat.fib (i+3) := by exact_mod_cast v
    have w' : step n < 2 * Nat.fib (i+3) + 2 := by exact_mod_cast w
    omega

theorem classify (n : ℕ) : bounded n ↔ good n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n ≤ 1
    · refine iff_of_true (fixed ?_) (smallGood (by omega))
      rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
      · simp [step]
      · have hp := pos
        rw [step, if_pos (by decide), Nat.floor_eq_iff (by positivity)]
        norm_num
        constructor <;> linarith [limits.1, limits.2]
    by_cases he : n % 2 = 0
    · rw [shift n, ih _ (down (by omega) he), evenGood he]
    have ho : n % 2 = 1 := by omega
    rw [oddGood (by omega) ho]
    by_cases he' : step n % 2 = 0
    · rw [shift n, shift (step n), downTwo ho he', ih _ (by omega)]
      simp [he']
    · exact iff_of_false (escape (by omega) ho (by omega)) (fun h => he' h.1)

/- The initial overlaps end at 4. From there each Fibonacci value
   supplies exactly one block of three successive terms. -/
def seq (n : ℕ) : ℕ :=
  if n < 4 then n else 2 * Nat.fib ((n-4)/3 + 4) - 2 + (n-4)%3

private theorem block {n k r : ℕ} (hn : n = 4 + 3*k + r) (hr : r < 3) :
    seq n + 2 = 2 * Nat.fib (k+4) + r := by
  have hf := Nat.fib_pos.mpr (show 0 < k+4 by omega)
  rw [seq, if_neg (by omega), show (n-4)/3 = k by omega, show (n-4)%3 = r by omega]
  omega

private theorem initial {n : ℕ} (hn : n ≤ 4) : seq n = n := by
  interval_cases n <;> decide

theorem increasing : StrictMono seq := by
  apply strictMono_nat_of_lt_succ
  intro n
  by_cases hs : n < 4
  · rw [initial (by omega), initial (by omega)]
    omega
  let k := (n-4)/3
  let r := (n-4)%3
  have he : n = 4 + 3*k + r := by unfold k r; omega
  have hr : r < 3 := Nat.mod_lt _ (by decide)
  have h := block he hr
  by_cases ht : r+1 < 3
  · have h' := block (show n+1 = 4 + 3*k + (r+1) by omega) ht
    omega
  · have h' := block (show n+1 = 4 + 3*(k+1) + 0 by omega) (by decide)
    have e : Nat.fib (k+1+4) = Nat.fib (k+3) + Nat.fib (k+4) :=
      Nat.fib_add_two (n := k+3)
    have := Nat.fib_mono (show 3 ≤ k+3 by omega)
    rw [show Nat.fib 3 = 2 by decide] at this
    omega

theorem enumeration (n : ℕ) : good n ↔ n ∈ Set.range seq := by
  constructor
  · rintro ⟨i,l,u⟩
    by_cases hs : n ≤ 4
    · exact ⟨n, initial hs⟩
    have hi := bigIndex (by omega) u
    let k := i-2
    have eq : i+2 = k+4 := by unfold k; omega
    rw [eq] at l u
    let r := n + 2 - 2 * Nat.fib (k+4)
    have hr : r < 3 := by unfold r; omega
    refine ⟨4 + 3*k + r, ?_⟩
    have := block (n := 4 + 3*k + r) (k := k) rfl hr
    unfold r at *
    omega
  · rintro ⟨j,rfl⟩
    by_cases hs : j < 4
    · rw [initial (by omega)]
      exact smallGood (by omega)
    let k := (j-4)/3
    let r := (j-4)%3
    have he : j = 4 + 3*k + r := by unfold k r; omega
    have hr : r < 3 := Nat.mod_lt _ (by decide)
    have := block he hr
    refine ⟨k+2, ?_⟩
    change 2 * Nat.fib (k+4) ≤ seq j + 2 ∧ seq j ≤ 2 * Nat.fib (k+4)
    omega

theorem recurrence (n : ℕ) (hn : 12 < n) :
    (seq n : ℤ) = 2 * (seq (n-3) : ℤ) - (seq (n-9) : ℤ) := by
  let k := (n-13)/3
  let r := (n-13)%3
  have he : n = 13 + 3*k + r := by unfold k r; omega
  have hr : r < 3 := Nat.mod_lt _ (by decide)
  have a := block (show n = 4 + 3*(k+3) + r by omega) hr
  have b := block (show n-3 = 4 + 3*(k+2) + r by omega) hr
  have c := block (show n-9 = 4 + 3*k + r by omega) hr
  have e : Nat.fib (k+3+4) = Nat.fib (k+5) + Nat.fib (k+2+4) :=
    Nat.fib_add_two (n := k+5)
  have f : Nat.fib (k+2+4) = Nat.fib (k+4) + Nat.fib (k+5) :=
    Nat.fib_add_two (n := k+4)
  omega

end Orbit256007

open Orbit256007 PowerSeries

theorem OMA.solution : type_of% @OMA.S_oeis_a256007_c2.main := by
  refine ⟨classify, seq, increasing, enumeration, recurrence, ?_⟩
  apply PowerSeries.ext
  intro n
  rw [show (2 : PowerSeries ℤ) = 1 + 1 by norm_num,
      show (3 : PowerSeries ℤ) = 1 + 1 + 1 by norm_num]
  simp only [add_mul, one_mul, mul_add, mul_sub, mul_one, map_add, map_sub,
    coeff_mul_X_pow', coeff_X_pow, coeff_X, coeff_mk]
  by_cases hn : 12 < n
  · simp (disch := omega) only [if_neg, if_pos]
    have := recurrence n hn
    omega
  · interval_cases n <;> decide

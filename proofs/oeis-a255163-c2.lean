import OMAStatements.S_oeis_a255163_c2

open OMA.S_oeis_a255163_c2 PowerSeries

private lemma splitSeries (f : ℕ → ℚ) :
    mk f = mk (fun n => f (n+1)) * X + C (f 0) := by
  ext n
  cases n with
  | zero => simp [coeff_zero_eq_constantCoeff]
  | succ n => simp [coeff_succ_mul_X]

private lemma generating (a : ℕ → ℤ) (h0 : a 0 = 1) (h1 : a 1 = 2)
    (h : ∀ n, a (n+2) = -12 * a (n+1) + 12 * a n) :
    mk (fun n => (a n : ℚ)) * (12 * X ^ 2 - 12 * X - 1) = -(14 * X + 1) := by
  let f : ℕ → ℚ := fun n => a n
  let g := fun n => f (n+1)
  have e : mk (fun n => g (n+1)) = -(mk g * 12) + mk f * 12 := by
    ext n
    rw [show (12 : PowerSeries ℚ) = C 12 by rw [map_ofNat]]
    simp only [map_add, map_neg, coeff_mk, coeff_mul_C]
    change (a (n+2) : ℚ) = -((a (n+1) : ℚ) * 12) + (a n : ℚ) * 12
    rw [h n]
    push_cast
    ring
  have u : mk f = mk g * X + 1 := by
    rw [splitSeries f, show f 0 = 1 by simp [f,h0], map_one]
  have v := splitSeries g
  rw [e, show g 0 = 2 by simp [g,f,h1], map_ofNat] at v
  change mk f * _ = _
  linear_combination -(1 + 12 * X) * u - X * v

private lemma uniqueCoeff (i j k l : ℤ)
    (h : (i : ℝ) + j * Real.sqrt 3 = k + l * Real.sqrt 3) : j = l := by
  by_contra hn
  have hir : Irrational (Real.sqrt 3) := by
    simpa using Nat.prime_three.irrational_sqrt
  apply hir
  refine ⟨((k : ℚ) - i) / (j - l), ?_⟩
  push_cast
  apply (div_eq_iff (sub_ne_zero.mpr (by exact_mod_cast hn : (j : ℝ) ≠ l))).2
  linarith

private def seq (x y : ℤ) : ℕ → ℤ
  | 0 => x
  | 1 => y
  | n+2 => -12 * seq x y (n+1) + 12 * seq x y n

theorem OMA.solution : type_of% @OMA.S_oeis_a255163_c2.main := by
  let t := Real.sqrt 3
  have ht : t ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hp : 0 < t := by unfold t; positivity
  let q := 4*t - 6
  have hq : 0 < q := by unfold q; nlinarith
  have eq : q * (2+t) = 2*t := by unfold q; nlinarith
  constructor
  · refine ⟨fun n => 4*q^n, fun n => (2+t)*q^n, by simp, ?_⟩
    intro n
    dsimp
    rw [pow_succ q n, ← mul_assoc (2+t), mul_right_comm (2+t), mul_comm (2+t) q, eq]
    exact ⟨by positivity, by positivity, by linear_combination 4*(q^n)^2 * ht, by ring⟩
  rintro s R ⟨hs,H⟩
  have inc (n : ℕ) : 2 * R (n+1) = t * s n := by
    obtain ⟨hsn,_,htri,_⟩ := H n
    have hr := (H (n+1)).2.1
    have he : (2 * R (n+1))^2 = (t*s n)^2 := by
      linear_combination 4*htri - (s n)^2 * ht
    nlinarith [mul_pos hp hsn]
  have step (n : ℕ) : R (n+1) = q * R n := by
    have d := (H n).2.2.2
    have aux : 4 * R n = (2+t)*s n := by linarith [inc n]
    linear_combination (inc n)/2 - q/4 * aux - (s n)/4 * eq
  have recR (n : ℕ) : R (n+2) = -12 * R (n+1) + 12 * R n := by
    rw [step (n+1), step n]
    unfold q
    linear_combination 16 * R n * ht
  have reprR (n : ℕ) : R n = (seq 2 0 n : ℝ) + (seq 1 2 n : ℝ)*t := by
    induction n using Nat.twoStepInduction with
    | zero =>
      have hi := inc 0
      rw [hs] at hi
      norm_num [seq]
      linarith [(H 0).2.2.2]
    | one =>
      have hi := inc 0
      rw [hs] at hi
      norm_num [seq]
      linarith
    | more n h0 h1 =>
      rw [recR n, h1, h0, seq, seq]
      push_cast
      ring
  have ha : ∀ n, seq 1 2 (n+2) = -12 * seq 1 2 (n+1) + 12 * seq 1 2 n :=
    fun n => by rw [seq]
  refine ⟨seq 1 2, fun n => ⟨seq 2 0 n, reprR n⟩, ?_, ha,
    generating _ (by simp [seq]) (by simp [seq]) ha⟩
  intro c hc
  funext n
  obtain ⟨b,hb⟩ := hc n
  exact uniqueCoeff b _ (seq 2 0 n) _ (hb.symm.trans (reprR n))

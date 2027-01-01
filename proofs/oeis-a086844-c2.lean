import OMAStatements.S_oeis_a086844_c2

open OMA.S_oeis_a086844_c2

private theorem orbitSlopeIrrational : Irrational (r 2) := by
  have h := (Nat.Prime.irrational_sqrt (p := 3) (by decide)).intCast_add 1
  norm_num at h
  convert h using 1
  unfold r
  push_cast
  rw [show (2 : ℝ)^2 + 4 * 2 = 2^2 * 3 by norm_num,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  ring

private theorem small (x : ℝ) (h : ∀ k : ℕ, k * x < 1) : x ≤ 0 := by
  by_contra! hx
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / x)
  exact (h k).not_ge ((div_lt_iff₀ hx).mp hk).le

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a086844_c2.main) := by
  intro conjecture
  obtain ⟨a, _, hr, p, N, hp, per⟩ := conjecture 2 (by decide)
  let x (n : ℕ) := r 2 * (a n : ℝ)
  let f (n : ℕ) := ⌊x n⌋
  have oddF (n : ℕ) : Odd (f n) := by
    have hg : good 2 (a n) := by
      change a n ∈ {m | good 2 m}
      rw [← hr]
      exact ⟨n, rfl⟩
    simpa [step, f, x] using hg.2 1
  let s := r 2 * ((4 * p : ℕ) : ℝ)
  have shift (n : ℕ) (hn : N ≤ n) : x (n+p) = x n + s := by
    have ha : a (n+p) = a n + 4*p := by
      have := per n hn
      omega
    unfold x s
    rw [ha, Nat.cast_add, mul_add]
  let e (n : ℕ) := x n - (f n : ℝ)
  have lo (n : ℕ) : 0 ≤ e n := sub_nonneg.mpr (Int.floor_le _)
  have hi (n : ℕ) : e n < 1 := by
    unfold e f
    linarith [Int.lt_floor_add_one (x n)]
  let d := f (N+p) - f N
  -- Two even increments less than two apart must coincide.
  have inc (n : ℕ) (hn : N ≤ n) : f (n+p) - f n = d := by
    have bound (i j : ℕ) (hi' : N ≤ i) (hj : N ≤ j) :
        f (i+p) - f i < f (j+p) - f j + 2 := by
      have b : (f (i+p) : ℝ) - f i < (f (j+p) : ℝ) - f j + 2 := by
        have L := lo (i+p)
        have M := hi i
        have H := hi (j+p)
        have K := lo j
        unfold e at L M H K
        linarith [shift i hi', shift j hj]
      exact_mod_cast b
    have b₁ := bound n N hn le_rfl
    have b₂ := bound N n le_rfl hn
    obtain ⟨u, hu⟩ := oddF n
    obtain ⟨v, hv⟩ := oddF (n+p)
    obtain ⟨w, hw⟩ := oddF N
    obtain ⟨y, hy⟩ := oddF (N+p)
    unfold d
    omega
  -- The fractional parts stay in [0,1), so their constant drift vanishes.
  have drift (k : ℕ) : e (N+k*p) = e N + k * (s - d) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc, Nat.cast_succ]
      have h : (f (N+k*p+p) : ℝ) - f (N+k*p) = d := by
        exact_mod_cast inc (N+k*p) (by omega)
      unfold e at ih ⊢
      linarith [shift (N+k*p) (by omega)]
  have upper := small (s - d) (fun k => by
    linarith [drift k, lo N, hi (N+k*p)])
  have lower := small (d - s) (fun k => by
    linarith [drift k, hi N, lo (N+k*p)])
  apply (orbitSlopeIrrational.mul_natCast (m := 4*p) (by positivity)).ne_int d
  change s = d
  linarith

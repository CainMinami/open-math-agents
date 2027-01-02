import OMAReductions.R_oeis_a122955_R2

-- Credit: @thatoneguy006
-- Source: https://oeis.org/A122955
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/abfb56f0ce26eb1a43c22232b2dcbd2950ef5353/reductions/oeis-a122955.R2.lean
-- Uses boundary, small_tail and length_bounds by @winsid96, with the
-- logarithmic estimate credited there to @para1lel.

open Filter Finset OMA.R_oeis_a122955_R2

/-- If g stays in a unit strip above a line of slope a, a finite net of
its errors supplies bounded waiting times for nearly integral translates. -/
private lemma length_returns (g : ℕ → ℕ) (a ε : ℝ) (hε : 0 < ε)
    (hg : ∀ n : ℕ, (n : ℝ)*a < g n ∧ (g n : ℝ) ≤ n*a + 1) :
    ∃ L : ℕ, ∀ H : ℕ, ∃ h : ℕ, H ≤ h ∧ h ≤ H + L ∧
      ∃ d : ℤ, |(h:ℝ)*a - d| ≤ ε := by
  classical
  let e := fun n : ℕ => (g n : ℝ) - n*a
  have sub : Set.range e ⊆ Set.Icc (0:ℝ) 1 := by
    rintro _ ⟨n,rfl⟩
    exact ⟨sub_nonneg.mpr (hg n).1.le, sub_le_iff_le_add'.mpr (hg n).2⟩
  obtain ⟨s,hs,hfin,hcov⟩ :=
    Metric.finite_approx_of_totallyBounded (isCompact_Icc.totallyBounded.subset sub) ε hε
  let i := Function.invFun e
  let L := hfin.toFinset.sup i
  refine ⟨L, fun H => ?_⟩
  obtain ⟨y,hy,hclose⟩ := Set.mem_iUnion₂.mp (hcov (Set.mem_range_self (H+L)))
  have hi : i y ≤ L := Finset.le_sup (f := i) (hfin.mem_toFinset.mpr hy)
  have he : e (i y) = y := Function.invFun_eq (hs hy)
  have hc : |e (H+L) - e (i y)| ≤ ε := by
    rw [he, ← Real.dist_eq]
    exact (Metric.mem_ball.mp hclose).le
  refine ⟨H+L-i y, by omega, by omega, (g (H+L):ℤ) - g (i y), ?_⟩
  rw [abs_sub_comm]
  have hi' : i y ≤ H+L := by omega
  rw [Nat.cast_sub hi']
  convert hc using 2
  dsimp [e]
  push_cast
  ring

theorem OMA.solution : OMA.R_oeis_a122955_R2.H1 := by
  unfold H1
  intro g w δ hδ
  let a := Real.log 5 / Real.log 10
  have hg (k : ℕ) : (k:ℝ)*a < g k ∧ (g k:ℝ) ≤ k*a+1 := length_bounds k
  obtain ⟨L,hr⟩ := length_returns g a (δ/4) (by positivity) hg
  refine ⟨L, fun H => ?_⟩
  obtain ⟨h,hlo,hhi,d,hd⟩ := hr H
  refine ⟨h,hlo,hhi,?_⟩
  let e := fun k : ℕ => (g k:ℝ) - k*a
  let D := fun k : ℕ => (g (h+k):ℝ) - g k - d
  have he (k : ℕ) : |e k| ≤ 1 := by
    dsimp [e]
    rw [abs_of_nonneg (sub_nonneg.mpr (hg k).1.le)]
    linarith [(hg k).2]
  have eqD (k : ℕ) : D k = e (h+k) - e k + ((h:ℝ)*a - d) := by
    dsimp [D,e]
    push_cast
    ring
  -- All D k lie in one open unit neighborhood of h*a-d and are integers.
  have salt (k : ℕ) : ∃ z : ℤ, D k = (z:ℝ) ∧
      (h:ℝ)*a - d - 1 < z ∧ (z:ℝ) < h*a - d + 1 := by
    refine ⟨(g (h+k):ℤ) - g k - d, ?_, ?_⟩
    · dsimp [D]
      push_cast
      rfl
    · have b := hg (h+k)
      push_cast at b ⊢
      constructor <;> linarith [hg k]
  have sign : (∀ k, 0 ≤ D k) ∨ (∀ k, D k ≤ 0) := by
    rcases le_total (d:ℝ) (h*a) with s|s
    · left
      intro k
      obtain ⟨z,hz,hz',_⟩ := salt k
      have hp : (-1:ℝ) < z := by linarith
      have hp' : (-1:ℤ) < z := by exact_mod_cast hp
      rw [hz]
      exact_mod_cast (show (0:ℤ) ≤ z by omega)
    · right
      intro k
      obtain ⟨z,hz,_,hz'⟩ := salt k
      have hp : (z:ℝ) < 1 := by linarith
      have hp' : z < (1:ℤ) := by exact_mod_cast hp
      rw [hz]
      exact_mod_cast (show z ≤ (0:ℤ) by omega)
  filter_upwards [small_tail (2*h) (δ/4) (by positivity)] with N hN
  -- Sign coherence turns the L¹ bound into a signed sum, and the
  -- bounded errors e cancel except at the two ends of the interval.
  have bound (t : ℕ) : (∑ k ∈ range N, |D (k+t)|) ≤ δ/2*N := by
    have b := boundary (fun k => e (k+t)) (fun k => he (k+t)) h N
    have same : (∑ k ∈ range N, |D (k+t)|) = |∑ k ∈ range N, D (k+t)| := by
      rcases sign with s|s
      · rw [abs_of_nonneg (sum_nonneg (fun k _ => s (k+t)))]
        exact sum_congr rfl (fun k _ => abs_of_nonneg (s (k+t)))
      · rw [abs_of_nonpos (sum_nonpos (fun k _ => s (k+t))), ← sum_neg_distrib]
        exact sum_congr rfl (fun k _ => abs_of_nonpos (s (k+t)))
    rw [same]
    simp_rw [eqD, ← Nat.add_assoc h]
    rw [sum_add_distrib, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, Nat.abs_cast]
    linarith [mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α := ℝ) N)]
  refine le_trans ?_ (show (∑ k ∈ range N, (|D (k+1)| + |D (k+0)|)) ≤ δ*N by
    rw [sum_add_distrib]; linarith [bound 0,bound 1])
  apply sum_le_sum
  intro k _
  have hw : w (h+k) - w k = D (k+1) - D (k+0) := by
    dsimp [w,D]
    rw [Nat.add_assoc]
    ring
  rw [hw]
  exact abs_sub _ _

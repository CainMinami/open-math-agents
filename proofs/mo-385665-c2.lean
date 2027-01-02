import OMAStatements.S_mo_385665_c2

open Matrix Unitary OMA.S_mo_385665_c2

variable {V : Type} [Fintype V] [DecidableEq V]

private theorem entryBound (Q : unitaryGroup V ℝ) (i j : V) :
    |Q.val i j| ≤ 1 := by
  have h : ∑ k, Q.val i k * Q.val i k = 1 := by
    have e := congrArg (fun A : Matrix V V ℝ => A i i) Q.property.2
    simpa [Matrix.mul_apply, star_eq_conjTranspose] using e
  have b := Finset.single_le_sum (f := fun k => Q.val i k * Q.val i k)
    (fun k _ => mul_self_nonneg _) (Finset.mem_univ j)
  rw [h] at b
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

private theorem signMatrix (d : V → ℝ) :
    ∃ S : unitaryGroup V ℝ, ∀ i, S.val i i * d i = |d i| := by
  let s : V → ℝ := fun i => if 0 ≤ d i then 1 else -1
  have hs : star (diagonal s) = diagonal s := by
    ext i j
    by_cases h : i = j
    · subst j
      simp
    · simp [h, Ne.symm h]
  have he : diagonal s * diagonal s = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    dsimp [s]
    split <;> norm_num
  refine ⟨⟨diagonal s, by constructor <;> rw [hs, he]⟩, ?_⟩
  intro i
  change diagonal s i i * d i = _
  rw [diagonal_apply_eq]
  by_cases h : 0 ≤ d i
  · simp [s, h, abs_of_nonneg h]
  · simp [s, h, abs_of_neg (lt_of_not_ge h)]

private theorem maximumTrace (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsGreatest (Set.range fun Q : unitaryGroup V ℝ => trace (G.adjMatrix ℝ * Q.val))
      (energy G) := by
  let h := isHermitian_iff_isSymm.mpr (G.isSymm_adjMatrix (α := ℝ))
  let U := h.eigenvectorUnitary
  let d := h.eigenvalues
  have spec : G.adjMatrix ℝ = U.val * diagonal d * star U.val := by
    simpa [conjStarAlgAut_apply, U, d, Function.comp_def] using h.spectral_theorem
  have tr (Q : unitaryGroup V ℝ) : trace (G.adjMatrix ℝ * Q.val) =
      ∑ i, (star U * Q * U).val i i * d i := by
    rw [spec, Matrix.mul_assoc (U.val * diagonal d), trace_mul_comm,
      ← Matrix.mul_assoc]
    simp only [trace, diag_apply, mul_diagonal]
    rfl
  change IsGreatest _ (∑ i, |d i|)
  constructor
  · obtain ⟨S, hs⟩ := signMatrix d
    refine ⟨U * S * star U, ?_⟩
    dsimp only
    rw [tr, ← mul_assoc (star U), ← mul_assoc (star U), Unitary.star_mul_self,
      one_mul, mul_assoc, Unitary.star_mul_self, mul_one]
    exact Finset.sum_congr rfl fun i _ => hs i
  · rintro _ ⟨Q, rfl⟩
    dsimp only
    rw [tr]
    refine Finset.sum_le_sum fun i _ => ?_
    apply le_trans (le_abs_self _)
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (entryBound _ i i)

theorem OMA.solution : type_of% @OMA.S_mo_385665_c2.main := by
  intro V _ _ G H _ _ u v _ t ht edit
  have g := maximumTrace G
  have h := maximumTrace H
  have update (Q : unitaryGroup V ℝ) :
      trace (H.adjMatrix ℝ * Q.val) =
      trace (G.adjMatrix ℝ * Q.val) + t * (Q.val u v + Q.val v u) := by
    rw [edit, Matrix.add_mul, Matrix.add_mul, trace_add, trace_add,
      trace_single_mul, trace_single_mul, smul_eq_mul, smul_eq_mul]
    ring
  have bound (Q : unitaryGroup V ℝ) : |t * (Q.val u v + Q.val v u)| ≤ 2 := by
    have et : |t| = 1 := by rcases ht with rfl | rfl <;> norm_num
    rw [abs_mul, et, one_mul]
    exact (abs_add_le _ _).trans (by linarith [entryBound Q u v, entryBound Q v u])
  obtain ⟨P, hp⟩ := g.1
  obtain ⟨Q, hq⟩ := h.1
  change trace (G.adjMatrix ℝ * P.val) = energy G at hp
  change trace (H.adjMatrix ℝ * Q.val) = energy H at hq
  have upper (R : unitaryGroup V ℝ) : trace (H.adjMatrix ℝ * R.val) ≤ energy H :=
    h.2 (Set.mem_range_self R)
  have lower : trace (G.adjMatrix ℝ * Q.val) ≤ energy G := g.2 (Set.mem_range_self Q)
  constructor
  · constructor
    · exact ⟨Q, by dsimp only; linarith [update Q]⟩
    · rintro _ ⟨R, rfl⟩
      dsimp only
      linarith [update R, upper R]
  · exact abs_le.mpr ⟨by linarith [update P, upper P, (abs_le.mp (bound P)).1],
      by linarith [update Q, (abs_le.mp (bound Q)).2]⟩

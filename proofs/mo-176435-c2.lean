import OMAStatements.S_mo_176435_c2

open OMA.S_mo_176435_c2

private def drift {n : ℕ} (a : Fin n → Fin n → ℝ) (i : Fin n) : ℝ :=
  -(∑ j ∈ Finset.univ.erase i, a i j) + ∑ j ∈ Finset.univ.erase i, a j i

private theorem vanish {n : ℕ} (a : Fin n → Fin n → ℝ)
    (h : ∀ i j, a i j = a j i) (i : Fin n) : drift a i = 0 := by
  unfold drift
  rw [show (∑ j ∈ Finset.univ.erase i, a i j) = ∑ j ∈ Finset.univ.erase i, a j i
    from Finset.sum_congr rfl (fun j _ => h i j)]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_176435_c2.main := by
  intro n hn c hc a b _ _
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  let r : ℝ := 1 / n
  let f := fun (i : Fin n) (p : ℝ × ℝ) =>
    1 + (p.1 + p.2 - r)^2 - drift a i * p.1
  let g := fun (i : Fin n) (p : ℝ × ℝ) =>
    -1 - (p.1 + p.2 - r)^2 - drift b i * p.2
  refine ⟨f, g, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    unfold f
    fun_prop
  · intro i
    unfold g
    fun_prop
  · rintro i ⟨u,v,w,h⟩
    unfold f at h
    linarith only [h 0 0, h 0 1, h 0 2]
  · rintro i ⟨u,v,w,h⟩
    unfold g at h
    linarith only [h 0 0, h 1 0, h 2 0]
  · intro ha hb i u v
    simp [f, g, vanish a ha, vanish b hb]
    <;> ring
  · intro inv
    let x := fun (t : ℝ) (_ : Fin n) => r + t
    let y := fun (t : ℝ) (_ : Fin n) => -t
    have sol : IsSolutionOn a b f g (Set.Icc 0 1) x y := by
      intro t _ i
      constructor
      · have e : xRHS a f (x t) (y t) i = 1 := by
          simp only [xRHS, f, x, y, drift, ← Finset.sum_mul]
          ring
        rw [e]
        exact ((hasDerivAt_id' t).const_add r).hasDerivWithinAt
      · have e : yRHS b g (x t) (y t) i = -1 := by
          simp only [yRHS, g, x, y, drift, ← Finset.sum_mul]
          ring
        rw [e]
        exact (hasDerivAt_id' t).neg.hasDerivWithinAt
    have init : InStateSet c (x 0) (y 0) := by
      constructor
      · intro i
        simpa [x, y] using And.intro
          (And.intro (show 0 ≤ r by unfold r; positivity)
            (show r ≤ 1 by exact div_le_one_of_le₀ hn' (by positivity)))
          (And.intro (le_refl (0 : ℝ)) (hc i))
      · have nz : (n : ℝ) ≠ 0 := by linarith
        simp [x, y, r, nz]
    have bad := (inv 1 one_pos x y sol init 1 ⟨zero_le_one, le_rfl⟩).1
      (⟨0, hn⟩ : Fin n)
    norm_num [y] at bad

import OMAReductions.R_oeis_a256963_R1_H3_R1_H2_R2

theorem OMA.solution : OMA.R_oeis_a256963_R1_H3_R1_H2_R2.H2 := by
  intro g recu s i j d E ht h1 h2 margin
  let v := fun n : ℕ => g (n+1) + 2*g n - ((n:ℤ)+3)
  have next (a : ℕ) : g (i+a+3) = |v (i+a+1)| := recu _
  have est (a : ℕ) :
      E ≤ 4^a * E ∧
      |g (i+a+1) - g (j+a+1)| ≤ 4^a * E ∧
      |g (i+a+2) - g (j+a+2)| ≤ 4^a * E ∧
      |v (i+a+1) - v (j+a+1)| ≤ 4^(a+1) * E := by
    have step (b : ℕ) (hb : E ≤ 4^b * E)
        (hu : |g (i+b+1) - g (j+b+1)| ≤ 4^b * E)
        (hw : |g (i+b+2) - g (j+b+2)| ≤ 4^b * E) :
        |v (i+b+1) - v (j+b+1)| ≤ 4^(b+1) * E := by
      unfold v
      rw [show i + b + 1 + 1 = i + b + 2 by omega, show j + b + 1 + 1 = j + b + 2 by omega]
      push_cast
      rw [pow_succ', mul_assoc]
      simp only [abs_le] at ht hu hw ⊢
      omega
    induction a with
    | zero =>
      refine ⟨by simp, by simpa using h1, by simpa using h2, step 0
        (by simp) (by simpa using h1) (by simpa using h2)⟩
    | succ a ih =>
      obtain ⟨hE, _, hB, hV⟩ := ih
      have grow : 4^a * E ≤ 4^(a+1) * E := by
        rw [pow_succ', mul_assoc]
        have := abs_nonneg ((i:ℤ) - j)
        omega
      have hu : |g (i+(a+1)+1) - g (j+(a+1)+1)| ≤ 4^(a+1) * E := hB.trans grow
      have hw : |g (i+(a+1)+2) - g (j+(a+1)+2)| ≤ 4^(a+1) * E := by
        rw [recu (i+(a+1)), recu (j+(a+1))]
        exact (abs_abs_sub_abs_le _ _).trans hV
      exact ⟨hE.trans grow, hu, hw, step _ (hE.trans grow) hu hw⟩
  intro a ha
  have h := margin a ha
  rw [next a] at h
  have hdiff := (est a).2.2.2
  rw [show i + 1 + a = i+a+1 by omega, show j + 1 + a = j+a+1 by omega]
  change (if 0 ≤ v (i+a+1) then (1:ℝ) else -1) = (if 0 ≤ v (j+a+1) then (1:ℝ) else -1)
  simp only [abs_eq_max_neg] at h hdiff
  split_ifs <;> first | rfl | omega


import OMAReductions.R_oeis_a326410_R2

open OMA.S_oeis_a326410 OMA.R_oeis_a326410_R2 in
theorem OMA.solution : OMA.R_oeis_a326410_R2.H2 := by
  intro i j hi hj h
  -- the ring radius and the half of the ring recover the label from its cell
  let G (n : ℕ) (p : ℤ × ℤ) := ∃ r : ℕ, r = max p.1.natAbs p.2.natAbs ∧
    (n:ℤ) = 4*r^2+1 + (if 0 < p.1+p.2 then -1 else 1) * (2*r+p.1-p.2)
  have key (s : ℕ) : ∀ n, 1 ≤ n → n ≤ (2*s+1)^2 → G n (pos n) := by
    induction s with
    | zero =>
      intro n _ _
      obtain rfl : n = 1 := by omega
      exact ⟨0, by simp [pos], by simp [pos]⟩
    | succ s ih =>
      intro n h1 h2
      obtain h3 | h3 := le_or_gt n ((2*s+1)^2)
      · exact ih n h1 h3
      have e : (2*(s+1)+1)^2 = (2*s+1)^2+8*s+8 := by ring
      obtain ⟨a, ha⟩ : ∃ a, a = (2*s+1)^2+1 := ⟨_, rfl⟩
      have c : pos a = ((s:ℤ)+1, -(s:ℤ)) := ha ▸ ray_corner s
      have A (m) (_ : m ≤ 2*s+1) := ray_segment a m (4*s+1) 0 1 (by nlinarith) (by nlinarith)
        (fun _ h => by simp [dirvec, h])
      have B (m) (_ : m ≤ 2*s+2) := ray_segment (a+(2*s+1)) m (4*s+2) (-1) 0 (by nlinarith)
        (by nlinarith) (fun _ h => by simp [dirvec, h])
      have C (m) (_ : m ≤ 2*s+2) := ray_segment (a+(2*s+1)+(2*s+2)) m (4*s+3) 0 (-1)
        (by nlinarith) (by nlinarith) (fun _ h => by simp [dirvec, h])
      have D (m) (_ : m ≤ 2*s+2) := ray_segment (a+(2*s+1)+(2*s+2)+(2*s+2)) m (4*s+4) 1 0
        (by nlinarith) (by nlinarith) (fun _ h => by simp [dirvec, h])
      obtain h4 | h4 := le_or_gt n (a+(2*s+1))
      on_goal 2 => obtain h5 | h5 := le_or_gt n (a+(2*s+1)+(2*s+2))
      on_goal 3 => obtain h6 | h6 := le_or_gt n (a+(2*s+1)+(2*s+2)+(2*s+2))
      on_goal 1 => obtain ⟨m, rfl⟩ := exists_add_of_le (show a ≤ n by omega)
      on_goal 2 => obtain ⟨m, rfl⟩ := exists_add_of_le h4.le
      on_goal 3 => obtain ⟨m, rfl⟩ := exists_add_of_le h5.le
      on_goal 4 => obtain ⟨m, rfl⟩ := exists_add_of_le h6.le
      all_goals
        simp (disch := omega) only [A, B, C, D, c]
        refine ⟨s+1, by dsimp; omega, ?_⟩
        dsimp
        split_ifs <;> first | omega | (push_cast [ha]; linarith)
  obtain ⟨_, rfl, e⟩ := key i i hi (by nlinarith)
  obtain ⟨_, rfl, f⟩ := key j j hj (by nlinarith)
  rw [h] at e
  exact_mod_cast e.trans f.symm

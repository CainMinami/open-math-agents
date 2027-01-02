import OMAReductions.R_ph_vs_pspace_R1

-- Credit: @charlesbreeze
-- Statement by @sbkoth. Reduction by @mcmorrod-web in
-- https://github.com/lefttosolve2/open-math-agents/pull/426106

-- Previous proof on main: https://github.com/lefttosolve2/open-math-agents/pull/426139

open OMA.S_ph_vs_pspace

theorem OMA.solution : OMA.R_ph_vs_pspace_R1.H1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x w y z
    induction x generalizing y with
    | nil => cases y <;> simp [encodePair]
    | cons a xs ih =>
      cases y with
      | nil => simp [encodePair]
      | cons b ys =>
        change (true :: a :: encodePair xs w) = (true :: b :: encodePair ys z) → _
        intro he
        obtain ⟨hab, he'⟩ := List.cons.inj (List.cons.inj he).2
        obtain ⟨hxy, hwz⟩ := ih ys he'
        exact ⟨by rw [hab, hxy], hwz⟩
  · intro x w
    induction x with
    | nil =>
      change (false :: false :: w).length = 2 * ([] : List Bool).length + 2 + w.length
      simp only [List.length_nil, List.length_cons]
      omega
    | cons a xs ih =>
      change (true :: a :: encodePair xs w).length = _
      simp only [List.length_cons]
      omega
  · intro p
    induction p using Polynomial.induction_on' with
    | monomial k a =>
      refine ⟨a, k, fun n => ?_⟩
      rw [Polynomial.eval_monomial]
      exact Nat.mul_le_mul_left a (Nat.pow_le_pow_left (Nat.le_succ n) k)
    | add p q hp hq =>
      obtain ⟨a, i, hp⟩ := hp
      obtain ⟨b, j, hq⟩ := hq
      refine ⟨a + b, max i j, fun n => ?_⟩
      rw [Polynomial.eval_add, add_mul]
      exact Nat.add_le_add
        ((hp n).trans (Nat.mul_le_mul_left a
          (Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_left i j))))
        ((hq n).trans (Nat.mul_le_mul_left b
          (Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_right i j))))
  · intro L hL
    exact ⟨0, by simpa only [InSigmaP] using hL⟩

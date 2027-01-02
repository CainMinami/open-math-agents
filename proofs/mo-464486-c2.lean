import OMAStatements.S_mo_464486_c2

open OMA.S_mo_464486_c2

private theorem below (xs : List ℤ) (g : ℤ) (hg : g ∈ xs) : g < outside xs := by
  induction xs with
  | nil => simp at hg
  | cons x xs ih =>
    rw [outside]
    rcases List.mem_cons.mp hg with rfl | h
    · exact lt_of_lt_of_le (by omega : g < g + 1) (le_max_left _ _)
    · exact lt_of_lt_of_le (ih h) (le_max_right _ _)

private theorem best_ge (f : ℤ → ℕ) (a : ℤ) (xs : List ℤ) (g : ℤ)
    (hg : g = a ∨ g ∈ xs) : f g ≤ f (bestGuess f a xs) := by
  induction xs with
  | nil => simp at hg; simp [hg, bestGuess]
  | cons x xs ih =>
    have h : f g ≤ max (f x) (f (bestGuess f a xs)) := by
      by_cases e : g = x
      · subst g; exact le_max_left _ _
      · exact le_max_of_le_right (ih (by simpa [e] using hg))
    simp only [bestGuess]
    split <;> omega

private theorem same_obs (ys : List ℤ) (g a : ℤ) (hg : g ∉ ys) (ha : a ∉ ys)
    (b : Bool) : observe ys g b = observe ys a b := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.mem_cons, not_or] at hg ha
    unfold observe at *
    have eg : (y == g) = false := beq_eq_false_iff_ne.mpr (Ne.symm hg.1)
    have ea : (y == a) = false := beq_eq_false_iff_ne.mpr (Ne.symm ha.1)
    simp only [List.filter_cons, eg, ea, ih hg.2 ha.2]

private theorem optimal (n : ℕ) (xs : List ℤ) (p : Policy) :
    total n xs p ≤ total n xs (hunt n xs) := by
  induction n generalizing xs p with
  | zero => simp [total]
  | succ n ih =>
    let ys := advance xs
    let plan := fun g => branch g (fun b => hunt n (observe ys g b))
    let f := fun g => total (n + 1) xs (plan g)
    rw [hunt]
    change total (n + 1) xs p ≤ f (bestGuess f (outside ys) ys)
    apply le_trans (b := f (p []))
    · simp only [f, plan, total, branch, ys]
      exact Nat.add_le_add (Nat.add_le_add_left (ih _ _) _) (ih _ _)
    · by_cases h : p [] ∈ ys
      · exact best_ge f _ _ _ (.inr h)
      · have ha : outside ys ∉ ys := fun e => (lt_irrefl _) (below ys _ e)
        have eq : f (p []) = f (outside ys) := by
          simp only [f, plan, total, branch, show advance xs = ys from rfl,
            same_obs ys _ _ h ha]
        rw [eq]
        exact best_ge f _ _ _ (.inl rfl)

theorem OMA.solution : type_of% @OMA.S_mo_464486_c2.main := by
  intro N _ p
  unfold expected
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast optimal N [0] p

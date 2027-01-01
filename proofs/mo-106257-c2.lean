import OMAStatements.S_mo_106257_c2

open OMA.S_mo_106257_c2

private theorem comparison (n : ℕ) (hn : 0 < n)
    (A D : Set (Lattice n)) (V : Lattice n → ℝ) (h0 : (0 : Lattice n) ∈ D)
    (hv : ∀ x ∈ D, 0 ≤ V x)
    (hs : ∀ x ∈ D, x ∉ A → ∀ i, x + step i ∈ D ∧ x - step i ∈ D)
    (hd : ∀ x ∈ D, x ∉ A →
      (∑ i : Fin n, (V (x + step i) + V (x - step i))) ≤
        2 * (n : ℝ) * (V x - 1)) :
    expected A ≤ ENNReal.ofReal (V 0) := by
  have bound (k : ℕ) (x : Lattice n) (hx : x ∈ D) : truncated A k x ≤ V x := by
    induction k generalizing x with
    | zero => simpa [truncated] using hv x hx
    | succ k ih =>
      rw [truncated]
      split
      · exact hv x hx
      next h =>
        rw [add_comm, ← le_sub_iff_add_le, div_le_iff₀ (by positivity : (0 : ℝ) < 2 * n),
          mul_comm (V x - 1)]
        refine le_trans (Finset.sum_le_sum ?_) (hd x hx h)
        intro i _
        obtain ⟨hp, hm⟩ := hs x hx h i
        exact add_le_add (ih _ hp) (ih _ hm)
  exact iSup_le fun k => ENNReal.ofReal_le_ofReal (bound k 0 h0)

theorem OMA.solution : type_of% @OMA.S_mo_106257_c2.main := by
  intro n hn
  refine ⟨comparison n hn, ?_⟩
  intro H j a b ha hb cover
  let D : Set (Lattice n) := {x | -a ≤ x j ∧ x j ≤ b}
  let V : Lattice n → ℝ := fun x => (n : ℝ) * ((x j : ℝ) + a) * (b - (x j : ℝ))
  have hzero : V 0 = (n : ℝ) * a * b := by simp [V]
  rw [← hzero]
  apply comparison n hn (planes H) D V
  · simp [D]; omega
  · intro x hx
    change -a ≤ x j ∧ x j ≤ b at hx
    have hp : 0 ≤ (x j : ℝ) + a := by exact_mod_cast (show 0 ≤ x j + a by omega)
    have hm : 0 ≤ (b : ℝ) - x j := by exact_mod_cast (show 0 ≤ b - x j by omega)
    exact mul_nonneg (mul_nonneg (by positivity) hp) hm
  · intro x hx h i
    have he : ¬ (x j = -a ∨ x j = b) := fun e => h (cover e)
    simp only [D, Set.mem_ofPred_eq, Pi.add_apply, Pi.sub_apply, step] at hx ⊢
    split <;> omega
  · intro x _ _
    have pair (i : Fin n) :
        V (x + step i) + V (x - step i) =
          2 * V x - (if j = i then 2 * (n : ℝ) else 0) := by
      by_cases e : j = i <;> simp [V, step, e] <;> ring
    simp_rw [pair]
    rw [Finset.sum_sub_distrib]
    simp
    linarith

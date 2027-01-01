import OMAStatements.S_mo_409040_c2

open OMA.S_mo_409040_c2

private theorem trailing (r s : ℕ) :
    (∑ k ∈ Finset.range r, 2 * (r + s - (k + 1))) =
      r * (r - 1) + 2 * r * s := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ]
    have h : (∑ k ∈ Finset.range r, 2 * (r + 1 + s - (k + 1))) =
        ∑ k ∈ Finset.range r, (2 * (r + s - (k + 1)) + 2) := by
      apply Finset.sum_congr rfl
      intro k hk
      have := Finset.mem_range.mp hk
      omega
    rw [h, Finset.sum_add_distrib, ih, Finset.sum_const, smul_eq_mul,
      Finset.card_range, Nat.add_sub_cancel_left, Nat.add_sub_cancel]
    cases r <;> simp only [Nat.succ_sub_one, Nat.zero_mul] <;> ring

private theorem overhead (m r s : ℕ) (hm : r ≤ m) :
    forward (r+s) m (r+s) r = forward m (r+s) 0 r + r*m +
      (r+s) * (r*(r-1) + 2*r*s) := by
  unfold forward
  rw [← trailing, Finset.mul_sum]
  have hc : r*m = ∑ _k ∈ Finset.range r, m := by simp
  rw [hc, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  have h := Finset.mem_range.mp hk
  generalize hx : m - (k+1) = x
  generalize hy : r+s - (k+1) = y
  have h₁ : m = x + (k+1) := by omega
  have h₂ : r+s = y + (k+1) := by omega
  rw [h₁, h₂]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_409040_c2.main := by
  intro m r s A E hm top bot E₂
  have onto : Function.Surjective E₂ := by
    intro y
    exact ⟨E.symm (0,y), congrArg Prod.snd (E.apply_symm_apply (0,y))⟩
  have exactA : A.range = E₂.ker := by
    ext w
    constructor
    · rintro ⟨x, rfl⟩
      exact bot x
    · intro hw
      obtain ⟨x, hx⟩ := top (E w).1
      exact ⟨x, E.injective (Prod.ext hx ((bot x).trans
        (show (E w).2 = 0 from hw).symm))⟩
  refine ⟨onto, exactA, ?_, ?_⟩
  · intro W _ _ T hT
    let j := E.symm.toLinearMap.comp (LinearMap.inr ℝ (Fin r → ℝ) (Fin s → ℝ))
    have hj (y) : E₂ (j y) = y :=
      congrArg Prod.snd (E.apply_symm_apply (0,y))
    have fac : (T.comp j).comp E₂ = T := by
      apply LinearMap.ext
      intro w
      have hw : j (E₂ w) - w ∈ A.range := by
        rw [exactA, LinearMap.mem_ker, map_sub, hj, sub_self]
      obtain ⟨x, hx⟩ := hw
      change T (j (E₂ w)) = T w
      rw [← sub_eq_zero, ← map_sub, ← hx]
      exact LinearMap.congr_fun hT x
    refine ⟨T.comp j, fac, ?_⟩
    intro U hU
    apply LinearMap.ext
    intro y
    obtain ⟨w, rfl⟩ := onto y
    exact LinearMap.congr_fun (hU.trans fac.symm) w
  · dsimp only
    rw [overhead m r s hm]
    refine ⟨rfl, ?_⟩
    cases r with
    | zero =>
      cases s with
      | zero => simp [solveCost]
      | succ s =>
        have h : 0 < solveCost (0 + (s+1)) (s+1) := by
          simp only [solveCost, Finset.sum_const, Finset.card_range, smul_eq_mul]
          positivity
        omega
    | succ r =>
      have h : 0 < (r+1)*m := Nat.mul_pos (by omega) (by omega)
      omega

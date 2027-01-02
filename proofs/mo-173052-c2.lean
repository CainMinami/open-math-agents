import OMAStatements.S_mo_173052_c2

theorem OMA.solution : type_of% @OMA.S_mo_173052_c2.main := by
  classical
  intro Z _ _ n
  have hc : (Fintype.card (Fin n → Z) : ℝ) = (Fintype.card Z : ℝ) ^ n := by
    simp
  refine ⟨?_, ?_, ?_⟩
  · intro Θ _
    simp
  · intro Θ X _ p hp _ x a w
    dsimp only
    have single (t : Θ) (z : Fin n → Z) : p t x z ≤ ∑ u, p t x u :=
      Finset.single_le_sum (f := p t x) (fun u _ => hp t x u) (Finset.mem_univ z)
    have factor (t : Θ) (z : Fin n → Z) :
        (∑ u, p t x u) * (p t x z / ∑ u, p t x u) = p t x z := by
      by_cases h : (∑ u, p t x u) = 0
      · have hz := le_antisymm ((single t z).trans_eq h) (hp t x z)
        simp [hz]
      · field_simp
    constructor
    · simp only [factor]
    · intro h t
      calc
        _ ≤ ∑ _z : Fin n → Z, ∑ u, p a x u :=
          Finset.sum_le_sum fun z _ => (h t z).trans (single a w)
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc]
  · intro r hr hr'
    let w : Fin n → Z := fun _ => Classical.arbitrary Z
    let k := (Fintype.card Z : ℝ) ^ n
    have hk : 0 < k := by unfold k; positivity
    have hr0 : 0 < r := lt_trans (one_div_pos.mpr hk) hr
    let p : Bool → Bool → (Fin n → Z) → ℝ := fun t x z =>
      if t then (if z = w then (if x then r else 1 - r) else 0)
      else (if x then 1 / k else 0)
    have hu : (∑ z, p false true z) = 1 := by
      simp [p, ← show k = (Fintype.card Z : ℝ) ^ n from rfl, hk.ne']
    refine ⟨p, w, ?_, ?_, ?_, hu, ?_⟩
    · intro t x z
      cases t <;> cases x <;> by_cases hz : z = w <;> simp [p, hz, hk.le, hr0.le, sub_nonneg.mpr hr'.le]
    · intro t
      cases t
      · rw [Fintype.sum_bool, hu]
        simp [p]
      · simp [p]
    · intro t z h
      cases t
      · simpa [p, k] using hr
      · have hz : z ≠ w := fun e => h (by rw [e])
        simpa [p, hz] using hr0
    · simp [p]

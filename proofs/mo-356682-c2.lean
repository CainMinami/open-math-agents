import OMAStatements.S_mo_356682_c2

open OMA.S_mo_356682_c2
noncomputable section

private theorem hiddenRate (D : Finset ℝ) (ε : ℝ) (he : 0 < ε) (x r : ℝ) :
    ¬ riskBound (rates D Real.exp ε 2) x r := by
  intro h
  let K := max 1 (x+r) + 1
  have hk : 1 < K := by unfold K; linarith [le_max_left (1:ℝ) (x+r)]
  obtain ⟨T,hT⟩ := D.finite_toSet.bddAbove
  let b := ε / Real.exp (K*T)
  have hb : 0 < b := by unfold b; positivity
  have hm : K ∈ rates D Real.exp ε 2 := by
    refine ⟨2, le_rfl, ![1,b], ![1,K], ?_, ?_, ⟨1,rfl⟩, ?_⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [hk.ne, hk.ne']
    · intro i
      fin_cases i <;> simp [hb, hk.le, show 0 < K by linarith]
    · intro t ht
      simp [Fin.sum_univ_two, abs_of_pos (mul_pos hb (Real.exp_pos _))]
      calc
        b * Real.exp (K*t) ≤ b * Real.exp (K*T) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left (hT ht) (by linarith))) hb.le
        _ = ε := div_mul_cancel₀ _ (Real.exp_pos _).ne'
  have hl := (abs_le.mp (h K hm)).2
  unfold K at hl
  linarith [le_max_right (1:ℝ) (x+r)]

private theorem optimalRisk (S : Set ℝ) (hn : S.Nonempty)
    (hu : BddAbove S) (hl : BddBelow S) (x r : ℝ) :
    riskBound S x r ↔ (sSup S - sInf S)/2 + |x - (sSup S + sInf S)/2| ≤ r := by
  rw [← le_sub_iff_add_le', abs_le]
  constructor
  · intro h
    have h₁ : sSup S ≤ x+r := csSup_le hn fun z hz => by
      linarith [(abs_le.mp (h z hz)).2]
    have h₂ : x-r ≤ sInf S := le_csInf hn fun z hz => by
      linarith [(abs_le.mp (h z hz)).1]
    constructor <;> linarith
  · intro h z hz
    rw [abs_le]
    constructor <;> linarith [le_csSup hu hz, csInf_le hl hz, h.1, h.2]

private theorem window (D : Finset ℝ) (w y : ℝ → ℝ) (s T : ℝ)
    (h : ∀ t ∈ D, 0 ≤ t ∧ t ≤ T ∧ 0 ≤ w t ∧ 0 ≤ y t) :
    quad D w y s 1 ≤ T * quad D w y s 0 ∧
    2 * quad D w y s 2 ≤ T * quad D w y s 1 := by
  unfold quad
  simp only [Finset.mul_sum, pow_zero, pow_one, Nat.factorial, Nat.cast_one,
    mul_one, div_one]
  constructor <;> apply Finset.sum_le_sum <;> intro t ht <;>
    obtain ⟨ht₀, ht₁, hw, hy⟩ := h t ht
  · exact (mul_le_mul_of_nonneg_left ht₁
      (show 0 ≤ w t * y t * Real.exp (-s*t) by positivity)).trans_eq (mul_comm ..)
  · have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht₁ ht₀)
      (show 0 ≤ w t * y t * Real.exp (-s*t) by positivity)
    linarith

private theorem moment (m : ℕ → ℝ) (s T : ℝ) {n : ℕ} (a k : Fin n → ℝ)
    (h : pade m s a k) (hn : 2 ≤ n) :
    0 ≤ 4*m 2 - 4*T*m 1 + T^2*m 0 := by
  rw [h.2.2 2 (by omega), h.2.2 1 (by omega), h.2.2 0 (by omega)]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_nonneg
  intro i _
  obtain ⟨ha,hk⟩ := h.2.1 i
  have hd := sub_pos.mpr hk
  calc
    0 ≤ a i * (2-T*(s-k i))^2 / (s-k i)^3 := by positivity
    _ = _ := by norm_num; field_simp; ring

private theorem firstOrder (m : ℕ → ℝ) (s : ℝ) (h₀ : 0 < m 0) (h₁ : 0 < m 1) :
    ∃ a : Fin 1 → ℝ, pade m s a (fun _ => s - m 0 / m 1) := by
  refine ⟨fun _ => m 0 * (m 0 / m 1), Function.injective_of_subsingleton _,
    fun _ => ⟨by positivity, sub_lt_self _ (by positivity)⟩, ?_⟩
  intro j hj
  interval_cases j <;> simp [sub_sub_cancel] <;> field_simp

private theorem uniquePole (m : ℕ → ℝ) (s T : ℝ) (ht : 0 < T)
    (hl : T*m 0 < 2*m 1) (hu : 2*m 2 ≤ T*m 1)
    (n : ℕ) (a k : Fin n → ℝ) (hn : 0 < n) (h : pade m s a k) :
    n = 1 ∧ ∀ i, k i = s - m 0 / m 1 := by
  have he : n = 1 := by
    by_contra hn'
    linarith [moment m s T a k h (by omega), mul_lt_mul_of_pos_left hl ht]
  subst n
  refine ⟨rfl, ?_⟩
  intro i
  have ha := (h.2.1 0).1
  have hd := sub_pos.mpr (h.2.1 0).2
  rw [Subsingleton.elim i 0, h.2.2 0 (by decide), h.2.2 1 (by decide)]
  simp
  field_simp
  ring

theorem OMA.solution : type_of% @OMA.S_mo_356682_c2.main := by
  constructor
  · intro D ε he
    refine ⟨⟨1, le_rfl, fun _ => 1, fun _ => 1, Function.injective_of_subsingleton _,
      by simp, ⟨0,rfl⟩, ?_⟩, hiddenRate D ε he⟩
    intro t _
    simp [he.le]
  intro D w y ε B s T N _he _hs ht hst hw S m c d hn
  have hp : ∀ z ∈ S, 0 < z := by
    intro z hz
    obtain ⟨n,_,a,k,_,hk,⟨i,rfl⟩,_⟩ := hz.1
    exact (hk i).2.1
  have hl : BddBelow S := ⟨0, fun z hz => (hp z hz).le⟩
  have hu : BddAbove S := ⟨B, fun z hz => hz.2⟩
  have opt : ∀ x r, riskBound S x r ↔ d + |x-c| ≤ r := optimalRisk S hn hu hl
  refine ⟨opt, (opt c d).mpr (by simp), ?_⟩
  intro h₀ hlate p
  obtain ⟨h₁,h₂⟩ := window D w y s T hw
  change m 1 ≤ T*m 0 at h₁
  have hm : 0 < m 1 := by linarith [mul_pos ht h₀]
  have hneg : p ≤ 0 := by
    unfold p
    rw [sub_nonpos, le_div_iff₀ hm]
    apply le_of_mul_le_mul_left _ ht
    linarith [mul_le_mul_of_nonneg_right hst hm.le]
  refine ⟨hneg, firstOrder m s h₀ hm, uniquePole m s T ht hlate h₂, ?_⟩
  obtain ⟨z,hz⟩ := hn
  have hc : 0 < c := by
    unfold c
    linarith [hp z hz, le_csSup hu hz, show 0 ≤ sInf S from
      le_csInf ⟨z,hz⟩ (fun u h => (hp u h).le)]
  rw [opt]
  linarith [neg_le_abs (p-c)]

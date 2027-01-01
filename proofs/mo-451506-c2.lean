import OMAStatements.S_mo_451506_c2

open OMA.S_mo_451506_c2

private theorem step (k : ℕ) (x : ℝ) (hx : 1 < x) :
    cfDigits (k+1) (1 + x⁻¹) = 1 :: cfDigits k x := by
  have xPos : 0 < x := by linarith
  have hp : 0 < x⁻¹ := by positivity
  have hl := inv_lt_one_of_one_lt₀ hx
  have hf : ⌊1 + x⁻¹⌋ = 1 := by
    apply Int.floor_eq_iff.mpr
    push_cast
    constructor <;> linarith
  rw [cfDigits, hf, Int.cast_one, if_neg (by linarith), add_sub_cancel_left, inv_inv]

private theorem collision (k : ℕ) :
    ∃ x y : ℝ, 1 < x ∧ x < y ∧ y < 2 ∧ cfDigits k x = cfDigits k y := by
  induction k with
  | zero => exact ⟨4/3, 5/3, by norm_num, by norm_num, by norm_num, rfl⟩
  | succ k ih =>
    obtain ⟨x,y,hx,hxy,_,he⟩ := ih
    have hy := hx.trans hxy
    have xPos : 0 < x := by linarith
    have yPos : 0 < y := by linarith
    refine ⟨1 + y⁻¹, 1 + x⁻¹, ?_, ?_, ?_, ?_⟩
    · exact lt_add_of_pos_right _ (by positivity)
    · exact add_lt_add_right ((inv_lt_inv₀ yPos xPos).mpr hxy) _
    · linarith [inv_lt_one_of_one_lt₀ hx]
    · rw [step k y hy, step k x hx, he]

theorem OMA.solution : type_of% @OMA.S_mo_451506_c2.main := by
  intro op hop k n hn
  obtain ⟨x,y,hx,hxy,hy,he⟩ := collision k
  have xp : 0 < x := by linarith
  have yp := xp.trans hxy
  obtain ⟨b,m,hb,hl,hr⟩ : ∃ b : ℝ, ∃ m : ℤ, 0 < b ∧ op x b < ↑m ∧ ↑m ≤ op y b := by
    rcases hop with rfl | rfl
    · refine ⟨2-y, 2, by linarith, ?_, ?_⟩ <;> norm_num <;> linarith
    · refine ⟨y⁻¹, 1, by positivity, ?_, ?_⟩ <;> dsimp only
      · rw [Int.cast_one, ← div_eq_mul_inv]
        exact (div_lt_one yp).mpr hxy
      · rw [Int.cast_one, mul_inv_cancel₀ yp.ne']
  rintro ⟨f,hf⟩
  have eq := hf x b xp hb
  rw [he, hf y b yp hb] at eq
  cases n with
  | zero => omega
  | succ n =>
    rw [cfDigits, cfDigits] at eq
    have hd := (List.cons.inj eq).1
    exact (Int.floor_lt.mpr hl).not_ge (hd.symm ▸ Int.le_floor.mpr hr)

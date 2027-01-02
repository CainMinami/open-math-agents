import OMAStatements.S_oeis_a172066


set_option maxHeartbeats 700000 in
open PowerSeries OMA.S_oeis_a172066 in
-- Two first-order equations for U and B suffice. Eliminate U at consecutive indices.
theorem OMA.solution : type_of% @OMA.S_oeis_a172066.main := by
  intro S c G s z t g n hn
  obtain ⟨m,rfl⟩ := le_iff_exists_add'.mp hn
  let U := (3-S)*G
  let B := 4 • G + X*(2 • G)
  have u : S*U = 2*c^9 := by unfold U; linear_combination g-G*s
  have b : 2*B = 3*U+S*U := by unfold U B; linear_combination G*s
  have y : 1+X*c^2 = c := by
    have i : (4:ℚ⟦X⟧) ≠ 0 := ne_of_apply_ne constantCoeff (by simp [← map_ofNat C])
    apply mul_left_cancel₀ (mul_ne_zero i X_ne_zero)
    linear_combination (2*X*c-1-S)*t+s
  have ds := congr(d⁄dX ℚ $s)
  have dy := congr(d⁄dX ℚ $y)
  have du := congr(d⁄dX ℚ $u)
  have db := congr(d⁄dX ℚ $b)
  simp [← map_ofNat C,Derivation.leibniz] at ds dy du db
  simp only [map_ofNat] at ds dy du db
  have dc : S*d⁄dX ℚ c = c^2 := by linear_combination d⁄dX ℚ c*t-dy
  have h : S*d⁄dX ℚ U + U*d⁄dX ℚ S = 9*c*U := by
    apply mul_left_cancel₀ (a:=S) (by grind)
    linear_combination S*du+18*c^8*dc-9*c*u
  have f : 4*X*d⁄dX ℚ B+18*B = 6*X*d⁄dX ℚ U+36*U := by
    linear_combination 2*X*(db+h)+9*b+9*U*t
  have e : 4*d⁄dX ℚ B = (4+8*X)*d⁄dX ℚ U+40*U := by
    linear_combination 2*(db+h)+2*S*h-2*d⁄dX ℚ U*s-U*ds+18*U*(c*t-2*y)
  clear * - f e
  have l := congrArg (coeff (m+1)) f
  apply_fun coeff (m+2) at f
  apply_fun coeff (m+1) at e
  simp [coeff_derivative,← map_ofNat C,add_mul,mul_assoc,-nsmul_eq_mul] at f l e
  simp [B,-nsmul_eq_mul] at f l e ⊢
  grind

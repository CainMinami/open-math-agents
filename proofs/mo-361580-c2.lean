import OMAStatements.S_mo_361580_c2

open OMA.S_mo_361580_c2

theorem OMA.solution : type_of% @OMA.S_mo_361580_c2.main := by
  intro G X H _ _ _ φ
  constructor
  · intro h g k
    funext y
    change φ (g * k) ((g * k)⁻¹ • y) =
      φ g (g⁻¹ • y) * φ k (k⁻¹ • (g⁻¹ • y))
    rw [h, mul_inv_rev, mul_smul, smul_inv_smul]
  · intro h g k x
    have e := congrFun (h g k) ((g * k) • x)
    change φ (g * k) ((g * k)⁻¹ • ((g * k) • x)) =
      φ g (g⁻¹ • ((g * k) • x)) * φ k (k⁻¹ • (g⁻¹ • ((g * k) • x))) at e
    rw [inv_smul_smul, mul_smul, inv_smul_smul, inv_smul_smul] at e
    exact e

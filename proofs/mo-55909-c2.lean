import OMAStatements.S_mo_55909_c2

open OMA.S_mo_55909_c2 Complex in

theorem OMA.solution : type_of% @OMA.S_mo_55909_c2.main := by
  intro Γ _ B s
  refine ⟨⟨fun h => convolution fun k l => exp (h * I * B k l / 2), by simp, ?_, ?_, ?_,
    fun h k l => by simp [convolution, mode], fun H f m => ?_⟩⟩
  · intro h
    ext k : 2
    simp [convolution, mode]
  · intro h f
    clear s
    induction f using Finsupp.induction_linear <;> simp_all [convolution, mode]
  · intro h f g
    clear s
    induction f using Finsupp.induction_linear <;> try simp_all [add_mul]
    induction g using Finsupp.induction_linear <;> try simp_all [mul_add]
    ext m : 2
    simp [convolution, mode, add_assoc, -Finsupp.single_mul]
    congr 1
    simp only [← exp_add, mul_assoc]
    ring_nf
  · have D : ∀ H f : Obs Γ, HasDerivAt (fun h : ℝ => convolution (fun k l => exp (h * I * B k l / 2)) H f m)
        (convolution (fun k l => I * B k l / 2) H f m) 0 := fun H f => by
      simp [convolution, Finsupp.linearCombination_apply, Finsupp.sum]
      refine .fun_sum fun k _ => (HasDerivAt.fun_sum fun l _ => (HasDerivAt.mul_const ?_ _).const_mul _).const_mul _
      simpa using ((((hasDerivAt_mul_const I).mul_const (B k l : ℂ)).div_const 2).cexp).comp_ofReal (z := 0)
    refine ((D H f).sub (D f H)).congr_deriv ?_
    have : convolution (fun k l => I * B k l / 2) = I • poisson B + (convolution fun k l => I * B k l / 2).flip := by
      ext k l : 4
      simp [poisson, convolution, add_comm l k, s l k]
      module
    exact sub_eq_of_eq_add congr($this H f m)

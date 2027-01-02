import OMAStatements.S_mse_2014146_c2

open OMA.S_mse_2014146_c2

theorem OMA.solution : type_of% @OMA.S_mse_2014146_c2.main := by
  intro R _ _
  classical
  refine ⟨inferInstance, inferInstance, ?_, ?_⟩
  · intro a _ b _
    exact (wellFounded_dvdNotUnit (α := R)).apply b
  · intro p a hp hndvd
    have hcop : IsCoprime p a := by
      have hdvd_p : EuclideanDomain.gcd p a ∣ p := EuclideanDomain.gcd_dvd_left p a
      have hdvd_a : EuclideanDomain.gcd p a ∣ a := EuclideanDomain.gcd_dvd_right p a
      rcases hp.dvd_iff.mp hdvd_p with hunit | hassoc
      · rcases hunit with ⟨u, hu⟩
        refine ⟨EuclideanDomain.gcdA p a * (u⁻¹ : Rˣ), EuclideanDomain.gcdB p a * (u⁻¹ : Rˣ), ?_⟩
        have hbez := EuclideanDomain.gcd_eq_gcd_ab p a
        have h1 : (p * EuclideanDomain.gcdA p a + a * EuclideanDomain.gcdB p a) * (u⁻¹ : Rˣ) = 1 := by
          rw [← hbez, ← hu]
          exact Units.mul_inv u
        calc EuclideanDomain.gcdA p a * (u⁻¹ : Rˣ) * p + EuclideanDomain.gcdB p a * (u⁻¹ : Rˣ) * a
            = (p * EuclideanDomain.gcdA p a + a * EuclideanDomain.gcdB p a) * (u⁻¹ : Rˣ) := by ring
          _ = 1 := h1
      · exact False.elim (hndvd (hassoc.dvd.trans hdvd_a))
    rcases hcop with ⟨x, y, hxy⟩
    exact ⟨x, y, by rw [mul_comm p x, mul_comm a y]; exact hxy⟩

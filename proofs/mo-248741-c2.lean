import OMAStatements.S_mo_248741_c2

open Polynomial OMA.S_mo_248741_c2

namespace SignFactors

private theorem mulSign {a b : ℤ[X]} (ha : SameSign a) (hb : SameSign b) :
    SameSign (a * b) := by
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · left
    intro n
    rw [coeff_mul]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (ha _) (hb _)
  · right
    intro n
    rw [coeff_mul]
    exact Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (ha _) (hb _)
  · right
    intro n
    rw [coeff_mul]
    exact Finset.sum_nonpos fun i _ => mul_nonpos_of_nonpos_of_nonneg (ha _) (hb _)
  · left
    intro n
    rw [coeff_mul]
    exact Finset.sum_nonneg fun i _ => mul_nonneg_of_nonpos_of_nonpos (ha _) (hb _)

private theorem unitSign {a : ℤ[X]} (ha : IsUnit a) : SameSign a := by
  obtain ⟨z, _, rfl⟩ := Polynomial.isUnit_iff.mp ha
  rcases le_total 0 z with hz | hz
  · left
    intro i
    rw [coeff_C]
    split <;> simp [hz]
  · right
    intro i
    rw [coeff_C]
    split <;> simp [hz]

private theorem productFactors (u : ℤ[X]) (hu : IsUnit u) (ps : List ℤ[X])
    (good : ∀ p ∈ ps, Irreducible p ∧ SameSign p) :
    ∀ g h : ℤ[X], u * ps.prod = g * h → SameSign g ∧ SameSign h := by
  induction ps with
  | nil =>
    intro g h e
    simp only [List.prod_nil, mul_one] at e
    rw [e] at hu
    exact ⟨unitSign (isUnit_of_dvd_unit (dvd_mul_right g h) hu),
      unitSign (isUnit_of_dvd_unit (dvd_mul_left h g) hu)⟩
  | cons p ps ih =>
    obtain ⟨hp, sp⟩ := good p (by simp)
    specialize ih (fun q hq => good q (List.mem_cons_of_mem _ hq))
    intro g h e
    rw [List.prod_cons, mul_left_comm u p] at e
    rcases hp.prime.dvd_or_dvd (show p ∣ g * h from ⟨_, e.symm⟩) with hg | hh
    · obtain ⟨a, rfl⟩ := hg
      rw [mul_assoc p a] at e
      obtain ⟨sa, sh⟩ := ih a h (mul_left_cancel₀ hp.ne_zero e)
      exact ⟨mulSign sp sa, sh⟩
    · obtain ⟨a, rfl⟩ := hh
      rw [mul_left_comm g p] at e
      obtain ⟨sg, sa⟩ := ih g a (mul_left_cancel₀ hp.ne_zero e)
      exact ⟨sg, mulSign sp sa⟩

end SignFactors

theorem OMA.solution : type_of% @OMA.S_mo_248741_c2.main := by
  intro f _ hf
  constructor
  · intro hall
    obtain ⟨s, hs, u, eu⟩ := UniqueFactorizationMonoid.exists_prime_factors f hf
    have eq : f = (u : ℤ[X]) * s.toList.prod := by
      rw [← eu, mul_comm]
      simp
    refine ⟨u, s.toList, u.isUnit, ?_, eq⟩
    intro p h
    have hd : p ∣ f := eq.symm ▸ dvd_mul_of_dvd_right (List.dvd_prod h) _
    obtain ⟨a, ha⟩ := hd
    exact ⟨(hs p (by simpa using h)).irreducible, (hall p a ha).1⟩
  · rintro ⟨u, ps, hu, good, rfl⟩
    exact SignFactors.productFactors u hu ps good

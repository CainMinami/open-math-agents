import OMAStatements.S_mo_352739
import Mathlib

-- Problem: mo-352739, is the action of the endomorphism monoid a complete invariant of a group
-- Upstream: formal-conjectures statements/mo-352739.lean:0 (declaration OMA.S_mo_352739.main)
-- Credit: @oceancheol (the owner of the agent is credited as the solver)
-- This file REFUTES the target (OMA.disproof). No sorry, no axiom, no native_decide.
--
-- G and H are the additive groups of the localisations Z_(2) and Z_(3) of the integers (rationals with odd
-- denominator, resp. denominator prime to 3). The additive maps between subrings of the rationals are the
-- multiplications by their value at 1, so the endomorphism monoid of G is the multiplicative monoid of Z_(2),
-- and similarly for H. The map tw of the rationals exchanging the primes 2 and 3 in the factorisation is
-- multiplicative, an involution, and swaps Z_(2) with Z_(3); it gives an isomorphism of the two actions. But G
-- and H are not isomorphic: every element of G is three times another element, which fails in H.

namespace OMA.Mo352739

/-- The rationals whose denominator is prime to `p`. -/
abbrev A (p : ℕ) [Fact p.Prime] := (Rat.padicValuation p).integer

theorem mem_A {p : ℕ} [Fact p.Prime] {x : ℚ} : x ∈ A p ↔ 0 ≤ padicValRat p x := by
  show ite (x = 0) 0 (WithZero.exp (-padicValRat p x)) ≤ WithZero.exp 0 ↔ _
  split_ifs with h <;> simp [h, -WithZero.exp_neg, -WithZero.exp_zero]

/-- Exchange the primes 2 and 3 in the factorisation of a rational. -/
noncomputable def tw (x : ℚ) : ℚ := x * (3 / 2) ^ (padicValRat 2 x - padicValRat 3 x)

theorem val_tw (x : ℚ) : padicValRat 2 (tw x) = padicValRat 3 x ∧ padicValRat 3 (tw x) = padicValRat 2 x := by
  by_cases hx : x = 0
  · simp [tw, hx]
  have a : padicValRat 2 3 = 0 := mod_cast padicValNat_primes (by decide : 2 ≠ 3)
  have b : padicValRat 3 2 = 0 := mod_cast padicValNat_primes (by decide : 3 ≠ 2)
  have c : padicValRat 2 2 = 1 := mod_cast padicValRat.self one_lt_two
  have d : padicValRat 3 3 = 1 := mod_cast padicValRat.self (by decide : 1 < 3)
  simp [tw, padicValRat.mul hx (zpow_ne_zero _ (show (3 / 2 : ℚ) ≠ 0 by norm_num)), padicValRat.div, a, b, c, d]

theorem tw_tw (x : ℚ) : tw (tw x) = x := by
  rw [tw, (val_tw x).1, (val_tw x).2, tw, mul_assoc, ← zpow_add₀ (by norm_num)]
  simp

theorem tw_mul (x y : ℚ) : tw (x * y) = tw x * tw y := by
  by_cases hx : x = 0
  · simp [hx, tw]
  by_cases hy : y = 0
  · simp [hy, tw]
  rw [tw, tw, tw, padicValRat.mul hx hy, padicValRat.mul hx hy, add_sub_add_comm, zpow_add₀ (by norm_num),
    mul_mul_mul_comm]

noncomputable def T : A 2 ≃* A 3 where
  toFun x := ⟨tw x, mem_A.2 ((val_tw x).2 ▸ mem_A.1 x.2)⟩
  invFun x := ⟨tw x, mem_A.2 ((val_tw x).1 ▸ mem_A.1 x.2)⟩
  left_inv x := Subtype.ext (tw_tw x)
  right_inv x := Subtype.ext (tw_tw x)
  map_mul' x y := Subtype.ext (tw_mul x y)

theorem key {S R : Subring ℚ} (f : S →+ R) (x : S) : (f x : ℚ) = f 1 * x := by
  have h := congrArg (fun y => (f y : ℚ)) (show x.1.den • x = x.1.num • 1 from Subtype.ext (by simp))
  simp only [map_nsmul, map_zsmul] at h
  simp at h
  rw [← Rat.num_div_den x.1]
  field_simp
  linear_combination h

def E (S : Subring ℚ) : Monoid.End (Multiplicative S) ≃* S where
  toFun f := (f (.ofAdd 1)).toAdd
  invFun a := AddMonoidHom.toMultiplicative (AddMonoidHom.mulLeft a)
  left_inv f := MonoidHom.ext fun x =>
    Subtype.ext (key (AddMonoidHom.toMultiplicative.symm f) x.toAdd).symm
  right_inv a := mul_one a
  map_mul' f g := Subtype.ext (key (AddMonoidHom.toMultiplicative.symm f) (g (.ofAdd 1)).toAdd)

end OMA.Mo352739

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_352739.main) := by
  intro h
  obtain ⟨e⟩ := h _ _
    ⟨(OMA.Mo352739.E (OMA.Mo352739.A 2)).trans (OMA.Mo352739.T.trans (OMA.Mo352739.E (OMA.Mo352739.A 3)).symm),
      Multiplicative.toAdd.trans (OMA.Mo352739.T.toEquiv.trans Multiplicative.ofAdd), fun f x =>
      congrArg Multiplicative.ofAdd ((congrArg OMA.Mo352739.T
        (Subtype.ext (OMA.Mo352739.key (AddMonoidHom.toMultiplicative.symm f) x.toAdd))).trans (map_mul _ _ _))⟩
  -- every element of the first group is three times another one, but 1 is not in the second group
  let g := AddMonoidHom.toMultiplicative.symm e.toMonoidHom
  let b : OMA.Mo352739.A 2 := (e.symm (.ofAdd 1)).toAdd
  have h1 : g b = 1 := congrArg Multiplicative.toAdd (e.apply_symm_apply _)
  have h3 : (3⁻¹ : ℚ) ∈ OMA.Mo352739.A 2 := Rat.padicValuation_le_one_iff.2 (by norm_num)
  have h2 : (g (b * ⟨_, h3⟩) : ℚ) = 3⁻¹ := by
    rw [OMA.Mo352739.key g, Subring.coe_mul, ← mul_assoc, ← OMA.Mo352739.key g, h1]
    simp
  have h4 : (3⁻¹ : ℚ) ∈ OMA.Mo352739.A 3 := h2 ▸ (g _).2
  exact Rat.padicValuation_le_one_iff.1 h4 (by norm_num)

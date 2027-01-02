import OMAReductions.R_WeighingMatrix_weighing_matrix_conjecture_R4
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-
Proof of `WeighingMatrix.weighing_matrix_conjecture.R4.H2` (Paley 1933 odd-prime conference
matrices): for every odd prime `p`, the `(p + 1) × (p + 1)` bordered quadratic-character matrix
over `Option (ZMod p)` has entries in `{-1, 0, 1}` and satisfies `C * Cᵀ = p • 1`, yielding
`W(p + 1, p)` and hence `W(4 * m, p)` whenever `(p + 1) ∣ 4 * m`.
-/

namespace OMA.WeighingMatrixR4H2

open WeighingMatrix Matrix Finset

/-- For any odd prime `p` and distinct `x, y : ZMod p`, the quadratic-character autocorrelation
sum `∑ z : ZMod p, χ(x - z) * χ(y - z)` equals `-1`. -/
lemma quadraticChar_autocorr (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) {x y : ZMod p} (hxy : x ≠ y) :
    ∑ z : ZMod p, quadraticChar (ZMod p) (x - z) * quadraticChar (ZMod p) (y - z) = -1 := by
  have hchar : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    exact hp
  let d : ZMod p := x - y
  have hd : d ≠ 0 := sub_ne_zero.mpr hxy
  -- Shift summation variable u = y - z so x - z = u + d
  have hshift :
      ∑ z : ZMod p, quadraticChar (ZMod p) (x - z) * quadraticChar (ZMod p) (y - z) =
      ∑ u : ZMod p, quadraticChar (ZMod p) (u + d) * quadraticChar (ZMod p) u := by
    refine Fintype.sum_equiv (Equiv.subLeft y) _ _ fun z => ?_
    rw [Equiv.subLeft_apply]
    dsimp only [d]
    congr 2
    ring
  rw [hshift]
  -- Drop u = 0 since χ(0) = 0
  have hdrop0 :
      ∑ u : ZMod p, quadraticChar (ZMod p) (u + d) * quadraticChar (ZMod p) u =
      ∑ u ∈ Finset.univ.erase (0 : ZMod p),
        quadraticChar (ZMod p) (u + d) * quadraticChar (ZMod p) u := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
    simp
  rw [hdrop0]
  -- For u ≠ 0, χ(u + d) * χ(u) = χ(1 + d * u⁻¹) because χ(u)² = 1
  have hterm : ∀ u ∈ Finset.univ.erase (0 : ZMod p),
      quadraticChar (ZMod p) (u + d) * quadraticChar (ZMod p) u =
      quadraticChar (ZMod p) (1 + d * u⁻¹) := by
    intro u hu
    have hu0 : u ≠ 0 := (Finset.mem_erase.mp hu).1
    have hmul : (u + d) * u⁻¹ = 1 + d * u⁻¹ := by
      rw [add_mul, mul_inv_cancel₀ hu0]
    have hsq : quadraticChar (ZMod p) u ^ 2 = 1 := quadraticChar_sq_one hu0
    have hinv : quadraticChar (ZMod p) u⁻¹ = quadraticChar (ZMod p) u := by
      have h1 : quadraticChar (ZMod p) u * quadraticChar (ZMod p) u⁻¹ = 1 := by
        rw [← map_mul, mul_inv_cancel₀ hu0, map_one]
      rcases quadraticChar_dichotomy hu0 with h | h <;> rw [h] at h1 ⊢ <;> linarith
    rw [← hmul, map_mul, hinv]
  rw [Finset.sum_congr rfl hterm]
  -- Bijection u ↦ 1 + d * u⁻¹ from univ.erase 0 onto univ.erase 1
  have hbij :
      ∑ u ∈ Finset.univ.erase (0 : ZMod p), quadraticChar (ZMod p) (1 + d * u⁻¹) =
      ∑ v ∈ Finset.univ.erase (1 : ZMod p), quadraticChar (ZMod p) v := by
    refine Finset.sum_bij (fun u _ => 1 + d * u⁻¹) ?_ ?_ ?_ ?_
    · intro u hu
      have hu0 : u ≠ 0 := (Finset.mem_erase.mp hu).1
      rw [Finset.mem_erase]
      refine ⟨?_, Finset.mem_univ _⟩
      intro h1
      have hdu : d * u⁻¹ = 0 := by
        have := congrArg (fun t => t - 1) h1
        simpa using this
      exact (mul_ne_zero hd (inv_ne_zero hu0)) hdu
    · intro u1 hu1 u2 hu2 heq
      have hu1' : u1 ≠ 0 := (Finset.mem_erase.mp hu1).1
      have hu2' : u2 ≠ 0 := (Finset.mem_erase.mp hu2).1
      have hdu : d * u1⁻¹ = d * u2⁻¹ := add_left_cancel heq
      have hinv : u1⁻¹ = u2⁻¹ := mul_left_cancel₀ hd hdu
      exact inv_injective hinv
    · intro v hv
      have hv1 : v ≠ 1 := (Finset.mem_erase.mp hv).1
      have hvsub : v - 1 ≠ 0 := sub_ne_zero.mpr hv1
      let u : ZMod p := d * (v - 1)⁻¹
      have hu0 : u ≠ 0 := mul_ne_zero hd (inv_ne_zero hvsub)
      refine ⟨u, Finset.mem_erase.mpr ⟨hu0, Finset.mem_univ _⟩, ?_⟩
      dsimp only [u]
      rw [mul_inv, inv_inv, ← mul_assoc, mul_inv_cancel₀ hd, one_mul, add_sub_cancel]
    · intro u _
      rfl
  rw [hbij]
  have hfull : ∑ v : ZMod p, quadraticChar (ZMod p) v = 0 := quadraticChar_sum_zero hchar
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : ZMod p)), map_one] at hfull
  linarith

/-- For any odd prime `p`, the Paley conference matrix gives `W(p + 1, p)`. -/
lemma exists_paley_conference (p : ℕ) (hp_prime : Nat.Prime p) (hp_odd : Odd p) :
    ∃ W, IsWeighingMatrix (n := p + 1) p W := by
  have : Fact p.Prime := ⟨hp_prime⟩
  have hp2 : p ≠ 2 := by
    obtain ⟨k, hk⟩ := hp_odd
    omega
  have hchar : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    exact hp2
  let C : Matrix (Option (ZMod p)) (Option (ZMod p)) ℤ := fun i j =>
    match i, j with
    | none, none => 0
    | none, some _ => 1
    | some _, none => 1
    | some x, some y => quadraticChar (ZMod p) (x - y)
  have hcard : Fintype.card (Option (ZMod p)) = p + 1 := by
    rw [Fintype.card_option, ZMod.card]
  refine OMA.R_WeighingMatrix_weighing_matrix_conjecture_R4.pack_iso
    ((Fintype.equivFinOfCardEq hcard).symm) C ?_ ?_
  · intro i j
    cases i with
    | none =>
      cases j with
      | none => exact Or.inr (Or.inl rfl)
      | some _ => exact Or.inr (Or.inr rfl)
    | some x =>
      cases j with
      | none => exact Or.inr (Or.inr rfl)
      | some y =>
        dsimp only [C]
        by_cases hxy : x - y = 0
        · rw [hxy, quadraticChar_zero]; exact Or.inr (Or.inl rfl)
        · rcases quadraticChar_dichotomy hxy with h | h
          · exact Or.inr (Or.inr h)
          · exact Or.inl h
  · ext i j
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    simp only [Matrix.transpose_apply, Fintype.sum_option]
    cases i with
    | none =>
      cases j with
      | none =>
        simp [C, ZMod.card]
      | some y =>
        simp only [C, zero_mul, one_mul, zero_add, reduceCtorEq, ↓reduceIte]
        have hshift : ∑ z : ZMod p, quadraticChar (ZMod p) (y - z) =
            ∑ u : ZMod p, quadraticChar (ZMod p) u :=
          Fintype.sum_equiv (Equiv.subLeft y) _ _ fun _ => rfl
        rw [hshift, quadraticChar_sum_zero hchar]
    | some x =>
      cases j with
      | none =>
        simp only [C, mul_zero, mul_one, zero_add, reduceCtorEq, ↓reduceIte]
        have hshift : ∑ z : ZMod p, quadraticChar (ZMod p) (x - z) =
            ∑ u : ZMod p, quadraticChar (ZMod p) u :=
          Fintype.sum_equiv (Equiv.subLeft x) _ _ fun _ => rfl
        rw [hshift, quadraticChar_sum_zero hchar]
      | some y =>
        simp only [C, mul_one, Option.some.injEq]
        by_cases hxy : x = y
        · subst hxy
          simp only [↓reduceIte]
          have hsum_sq : ∑ z : ZMod p,
              quadraticChar (ZMod p) (x - z) * quadraticChar (ZMod p) (x - z) = (p : ℤ) - 1 := by
            have hshift : ∑ z : ZMod p,
                quadraticChar (ZMod p) (x - z) * quadraticChar (ZMod p) (x - z) =
                ∑ u : ZMod p, quadraticChar (ZMod p) u * quadraticChar (ZMod p) u :=
              Fintype.sum_equiv (Equiv.subLeft x) _ _ fun _ => rfl
            rw [hshift, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p)),
              quadraticChar_zero, mul_zero, zero_add]
            have h1 : ∀ u ∈ Finset.univ.erase (0 : ZMod p),
                quadraticChar (ZMod p) u * quadraticChar (ZMod p) u = (1 : ℤ) := by
              intro u hu
              rw [← sq]
              exact quadraticChar_sq_one (Finset.mem_erase.mp hu).1
            rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
              Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
            have hp1 : 1 ≤ p := hp_prime.one_lt.le
            omega
          rw [hsum_sq]
          ring
        · simp only [hxy, ↓reduceIte]
          rw [quadraticChar_autocorr p hp2 hxy]
          ring

end OMA.WeighingMatrixR4H2

theorem OMA.solution :
    OMA.R_WeighingMatrix_weighing_matrix_conjecture_R4.H2 := by
  intro m w _ _ _ hw_prime hw_odd ⟨k, hk⟩
  obtain ⟨A, hA⟩ := OMA.WeighingMatrixR4H2.exists_paley_conference w hw_prime hw_odd
  obtain ⟨B, hB⟩ := OMA.R_WeighingMatrix_weighing_matrix_conjecture_R4.blockRepeat k hA
  have heq : 4 * m = k * (w + 1) := by rw [hk, Nat.mul_comm]
  exact OMA.R_WeighingMatrix_weighing_matrix_conjecture_R4.pack_iso (finCongr heq) B hB.1 hB.2

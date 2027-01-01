import OMAStatements.S_mo_333916_c2

open Matrix OMA.S_mo_333916_c2

namespace Reduction333916

variable {G : Type} [Group G] {n p : ℕ} {ρ : G →* Mat n ℤ}

private theorem stableRange (K : Type) [Field K] {A : Mat n ℤ}
    (h : ∀ g, ρ g * A = A * ρ g) :
    Stable ρ (LinearMap.range (change K A).mulVecLin) := by
  rintro g _ ⟨x, rfl⟩
  refine ⟨(change K (ρ g)).mulVec x, ?_⟩
  simp only [mulVecLin_apply, mulVec_mulVec, ← map_mul, h g]

private theorem autOfCommute
    (irr : SimplePart ρ (⊤ : Submodule ℚ (Fin n → ℚ)))
    {A : Mat n ℤ} (ha : A ≠ 0) (hc : ∀ g, ρ g * A = A * ρ g) :
    IntegralAut ρ A := by
  refine ⟨hc, ?_⟩
  have ht : LinearMap.range (change ℚ A).mulVecLin = ⊤ := by
    refine (irr.2.2 _ le_top (stableRange ℚ hc)).resolve_left ?_
    intro hz
    have hm : change ℚ A = 0 := by
      apply Matrix.mulVec_injective
      funext x
      rw [zero_mulVec, ← mulVecLin_apply, LinearMap.range_eq_bot.mp hz]
      rfl
    apply ha
    ext i j
    have he := congrArg (fun M : Mat n ℚ => M i j) hm
    change (A i j : ℚ) = 0 at he
    exact_mod_cast he
  have hs := LinearMap.range_eq_top.mp ht
  exact ⟨LinearMap.injective_iff_surjective.mpr hs, hs⟩

variable [Fintype G] [Fact p.Prime]

private theorem liftProjection (hp : ¬ p ∣ Fintype.card G)
    (irr : SimplePart ρ (⊤ : Submodule ℚ (Fin n → ℚ)))
    (W : Submodule (ZMod p) (Fin n → ZMod p)) (hw : W ≠ ⊥) (hs : Stable ρ W) :
    ∃ A, IntegralAut ρ A ∧ LinearMap.range (change (ZMod p) A).mulVecLin = W ∧
      ∀ x ∈ W, (change (ZMod p) A).mulVec x = x := by
  classical
  obtain ⟨V, hv⟩ := W.exists_isCompl
  let c := (Fintype.card G : ZMod p)
  have hn : c ≠ 0 := fun h => hp ((CharP.cast_eq_zero_iff (ZMod p) p _).mp h)
  let P := W.projection V hv
  let B := LinearMap.toMatrix' (c⁻¹ • P)
  let L : Mat n ℤ := Matrix.of fun i j => ((B i j).val : ℤ)
  have hl : change (ZMod p) L = B := by
    ext i j
    change (((B i j).val : ℤ) : ZMod p) = B i j
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  let A := ∑ g : G, ρ g * L * ρ g⁻¹
  have hc : ∀ g, ρ g * A = A * ρ g := by
    intro g
    unfold A
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Fintype.sum_equiv (Equiv.mulLeft g)
    intro k
    have e : Equiv.mulLeft g k = g * k := rfl
    have cancel : ρ g⁻¹ * ρ g = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    simp only [e, _root_.mul_inv_rev, map_mul, mul_assoc, cancel, mul_one]
  let R := fun g => change (ZMod p) (ρ g)
  have formula (x : Fin n → ZMod p) :
      (change (ZMod p) A).mulVec x =
        ∑ g : G, (R g).mulVec (c⁻¹ • P ((R g⁻¹).mulVec x)) := by
    unfold A
    rw [map_sum, Matrix.sum_mulVec]
    apply Finset.sum_congr rfl
    intro g _
    rw [map_mul, map_mul, hl, ← mulVec_mulVec, ← mulVec_mulVec,
      ← Matrix.toLin'_apply B, Matrix.toLin'_toMatrix']
    rfl
  have fixes : ∀ x ∈ W, (change (ZMod p) A).mulVec x = x := by
    intro x hx
    rw [formula]
    have term (g : G) : (R g).mulVec (c⁻¹ • P ((R g⁻¹).mulVec x)) = c⁻¹ • x := by
      have he : P ((R g⁻¹).mulVec x) = (R g⁻¹).mulVec x :=
        Submodule.projection_apply_of_mem_left hv (hs g⁻¹ x hx)
      rw [he, mulVec_smul, mulVec_mulVec]
      unfold R
      rw [← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one, one_mulVec]
    simp only [term, Finset.sum_const, Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul (ZMod p), smul_smul, mul_inv_cancel₀ hn, one_smul]
  have hr : LinearMap.range (change (ZMod p) A).mulVecLin = W := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      rw [mulVecLin_apply, formula]
      exact W.sum_mem fun g _ => hs g _ (W.smul_mem _ (Submodule.projection_apply_mem hv _))
    · exact fun x hx => ⟨x, fixes x hx⟩
  have ha : A ≠ 0 := by
    intro h
    apply hw
    rw [← hr, h, map_zero, mulVecLin_zero, LinearMap.range_zero]
  exact ⟨A, autOfCommute irr ha hc, hr, fixes⟩

end Reduction333916

open Reduction333916

theorem OMA.solution : type_of% @OMA.S_mo_333916_c2.main := by
  intro G _ _ n p _ hp ρ irr W
  have getImage (U : Submodule (ZMod p) (Fin n → ZMod p)) (hu : U ≠ ⊥)
      (hs : Stable ρ U) : ImageMod ρ U := by
    obtain ⟨A, h, r, _⟩ := liftProjection hp irr U hu hs
    exact ⟨A, h, r⟩
  have stable (U : Submodule (ZMod p) (Fin n → ZMod p)) (h : ImageMod ρ U) :
      Stable ρ U := by
    obtain ⟨A, ha, rfl⟩ := h
    exact stableRange _ ha.1
  refine ⟨liftProjection hp irr W, ?_⟩
  constructor
  · rintro ⟨hw, hs, hm⟩
    exact ⟨hw, getImage W hw hs, fun U le hu hi =>
      (hm U le (stable U hi)).resolve_left hu⟩
  · rintro ⟨hw, hi, hm⟩
    refine ⟨hw, stable W hi, fun U le hs => ?_⟩
    by_cases hu : U = ⊥
    · exact Or.inl hu
    · exact Or.inr (hm U le hu (getImage U hu hs))

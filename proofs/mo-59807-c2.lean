import OMAStatements.S_mo_59807_c2
import Mathlib

namespace MO59807c2

/-- The group of complex cube roots of unity. -/
abbrev D := rootsOfUnity 3 ℂ

/-- The regular wreath product `μ₃ ≀ Q`. -/
abbrev H (Q : Type) [Group Q] := RegularWreathProduct D Q

variable (Q : Type) [Group Q]

/-- The scalar by which `x` acts at the coordinate `p`. -/
def chi (x : H Q × H Q) (p : Q × Q) : ℂ :=
  ((x.1.left p.1 : ℂˣ) : ℂ) * ((x.2.left p.2 : ℂˣ) : ℂ)

/-- The coordinate that `x` moves to `p`. -/
def mv (x : H Q × H Q) (p : Q × Q) : Q × Q := (x.1.right⁻¹ * p.1, x.2.right⁻¹ * p.2)

/-- The monomial representation of `(μ₃ ≀ Q) × (μ₃ ≀ Q)` on functions on `Q × Q`
(the outer tensor square of the natural monomial representation of `μ₃ ≀ Q`). -/
noncomputable def rho : Representation ℂ (H Q × H Q) (Q × Q → ℂ) where
  toFun x :=
    { toFun := fun v p => chi Q x p * v (mv Q x p)
      map_add' := by intro v w; funext p; simp [mul_add]
      map_smul' := by intro c v; funext p; simp; ring }
  map_one' := by
    apply LinearMap.ext; intro v; funext p
    simp [chi, mv]
  map_mul' := by
    intro x y
    apply LinearMap.ext; intro v; funext p
    simp [chi, mv, RegularWreathProduct.mul_left, RegularWreathProduct.mul_right, mul_assoc]
    ring

theorem rho_apply (x : H Q × H Q) (v : Q × Q → ℂ) (p : Q × Q) :
    rho Q x v p = chi Q x p * v (mv Q x p) := rfl

theorem exists_z : ∃ z : D, ((z : ℂˣ) : ℂ) ^ 2 + ((z : ℂˣ) : ℂ) + 1 = 0 := by
  have h := Complex.isPrimitiveRoot_exp 3 (by norm_num)
  refine ⟨h.toRootsOfUnity, ?_⟩
  have h1 := h.pow_eq_one
  have h2 := h.ne_one (by norm_num)
  have h3 : ((h.toRootsOfUnity : ℂˣ) : ℂ) = Complex.exp (2 * Real.pi * Complex.I / (3 : ℕ)) := rfl
  rw [h3]
  generalize Complex.exp (2 * Real.pi * Complex.I / (3 : ℕ)) = e at h1 h2
  have h4 : (e - 1) * (e ^ 2 + e + 1) = 0 := by linear_combination h1
  rcases mul_eq_zero.mp h4 with h5 | h5
  · exact absurd (sub_eq_zero.mp h5) h2
  · exact h5

variable [DecidableEq Q]

/-- The order-three reflection `diag(z, 1, ..., 1)` of `μ₃ ≀ Q`. -/
def refl (z : D) : H Q := ⟨Pi.mulSingle 1 z, 1⟩

/-- The three-term combination: `ρ(g²) + z² ρ(g) + z ρ(1)` for `g = (r, r)`. -/
noncomputable def comb (z : D) : (Q × Q → ℂ) →ₗ[ℂ] (Q × Q → ℂ) :=
  (1 : ℂ) • rho Q ((refl Q z, refl Q z) * (refl Q z, refl Q z)) +
    ((z : ℂˣ) : ℂ) ^ 2 • rho Q (refl Q z, refl Q z) + ((z : ℂˣ) : ℂ) • rho Q 1

theorem comb_apply (z : D) (hz : ((z : ℂˣ) : ℂ) ^ 2 + ((z : ℂˣ) : ℂ) + 1 = 0) (v : Q × Q → ℂ) :
    comb Q z v = (3 * ((z : ℂˣ) : ℂ) * v (1, 1)) • (Pi.single (1, 1) 1 : Q × Q → ℂ) := by
  funext p
  obtain ⟨a, b⟩ := p
  simp only [comb, LinearMap.add_apply, LinearMap.smul_apply, Pi.add_apply, Pi.smul_apply, rho_apply,
    smul_eq_mul]
  by_cases ha : a = 1 <;> by_cases hb : b = 1
  · subst ha; subst hb
    simp [chi, mv, refl, RegularWreathProduct.mul_left, RegularWreathProduct.mul_right]
    linear_combination (2 * ((z : ℂˣ) : ℂ) * (((z : ℂˣ) : ℂ) - 1) * v (1, 1)) * hz
  · subst ha
    simp [chi, mv, refl, RegularWreathProduct.mul_left, RegularWreathProduct.mul_right, hb]
    linear_combination (((z : ℂˣ) : ℂ) * v (1, b)) * hz
  · subst hb
    simp [chi, mv, refl, RegularWreathProduct.mul_left, RegularWreathProduct.mul_right, ha]
    linear_combination (((z : ℂˣ) : ℂ) * v (a, 1)) * hz
  · simp [chi, mv, refl, RegularWreathProduct.mul_left, RegularWreathProduct.mul_right, ha, hb]
    linear_combination (v (a, b)) * hz

theorem z_ne_zero (z : D) : ((z : ℂˣ) : ℂ) ≠ 0 := Units.ne_zero _

theorem single_ne_zero : (Pi.single (1, 1) 1 : Q × Q → ℂ) ≠ 0 := by
  intro h
  have := congrFun h (1, 1)
  simp at this

theorem rank_comb (z : D) (hz : ((z : ℂˣ) : ℂ) ^ 2 + ((z : ℂˣ) : ℂ) + 1 = 0) :
    Module.finrank ℂ (LinearMap.range (comb Q z)) = 1 := by
  have hr : LinearMap.range (comb Q z) = Submodule.span ℂ {(Pi.single (1, 1) 1 : Q × Q → ℂ)} := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      rw [comb_apply Q z hz]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    · rw [Submodule.span_singleton_le_iff_mem]
      refine ⟨(3 * ((z : ℂˣ) : ℂ))⁻¹ • (Pi.single (1, 1) 1 : Q × Q → ℂ), ?_⟩
      rw [comb_apply Q z hz]
      have h3 : (3 * ((z : ℂˣ) : ℂ)) ≠ 0 := mul_ne_zero (by norm_num) (z_ne_zero z)
      simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, mul_inv_cancel₀ h3, one_smul]
  rw [hr]
  exact finrank_span_singleton (single_ne_zero Q)

/-- The translation by `p`. -/
def tr (p : Q × Q) : H Q × H Q := (⟨1, p.1⟩, ⟨1, p.2⟩)

omit [DecidableEq Q] in
theorem rho_tr (p : Q × Q) (v : Q × Q → ℂ) (q : Q × Q) :
    rho Q (tr Q p) v q = v (p.1⁻¹ * q.1, p.2⁻¹ * q.2) := by
  simp [rho_apply, chi, mv, tr]

theorem irred [Fintype Q] (z : D) (hz : ((z : ℂˣ) : ℂ) ^ 2 + ((z : ℂˣ) : ℂ) + 1 = 0) :
    (rho Q).IsIrreducible := by
  refine { exists_pair_ne := ⟨⊥, ⊤, ?_⟩, eq_bot_or_eq_top := ?_ }
  · intro h
    have h' : (⊥ : Submodule ℂ (Q × Q → ℂ)) = ⊤ := congrArg Subrepresentation.toSubmodule h
    have hm : (Pi.single (1, 1) 1 : Q × Q → ℂ) ∈ (⊥ : Submodule ℂ (Q × Q → ℂ)) := by
      rw [h']; trivial
    exact single_ne_zero Q ((Submodule.mem_bot ℂ).mp hm)
  · intro W
    by_cases hW : W = ⊥
    · exact Or.inl hW
    right
    have hW' : W.toSubmodule ≠ ⊥ := fun h => hW (Subrepresentation.toSubmodule_injective h)
    obtain ⟨w, hwW, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW'
    obtain ⟨p₀, hp₀⟩ : ∃ p, w p ≠ 0 := by
      by_contra hcon
      exact hw0 (funext fun p => not_not.mp (fun h => hcon ⟨p, h⟩))
    -- move the nonzero coordinate to `(1, 1)`
    set w' := rho Q (tr Q (p₀.1⁻¹, p₀.2⁻¹)) w with hw'
    have hw'W : w' ∈ W.toSubmodule := W.apply_mem_toSubmodule _ hwW
    have hw'1 : w' (1, 1) = w p₀ := by
      rw [hw', rho_tr]; simp
    -- the rank-one combination gives the basis vector at `(1, 1)`
    have hc : comb Q z w' ∈ W.toSubmodule := by
      simp only [comb, LinearMap.add_apply, LinearMap.smul_apply]
      exact Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.smul_mem _ _ (W.apply_mem_toSubmodule _ hw'W))
        (Submodule.smul_mem _ _ (W.apply_mem_toSubmodule _ hw'W)))
        (Submodule.smul_mem _ _ (W.apply_mem_toSubmodule _ hw'W))
    rw [comb_apply Q z hz, hw'1] at hc
    have hne : 3 * ((z : ℂˣ) : ℂ) * w p₀ ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (z_ne_zero z)) hp₀
    have he : (Pi.single (1, 1) 1 : Q × Q → ℂ) ∈ W.toSubmodule :=
      (Submodule.smul_mem_iff _ hne).mp hc
    -- translations give all basis vectors
    have hall : ∀ p : Q × Q, (Pi.single p 1 : Q × Q → ℂ) ∈ W.toSubmodule := by
      intro p
      have h1 : rho Q (tr Q p) (Pi.single (1, 1) 1) = (Pi.single p 1 : Q × Q → ℂ) := by
        funext q
        rw [rho_tr]
        obtain ⟨a, b⟩ := p
        obtain ⟨c, d⟩ := q
        simp only [Pi.single_apply, Prod.mk.injEq, inv_mul_eq_one]
        by_cases h : c = a ∧ d = b
        · rw [if_pos h, if_pos ⟨h.1.symm, h.2.symm⟩]
        · rw [if_neg h, if_neg (fun h' => h ⟨h'.1.symm, h'.2.symm⟩)]
      rw [← h1]
      exact W.apply_mem_toSubmodule _ he
    apply Subrepresentation.toSubmodule_injective
    change W.toSubmodule = ⊤
    rw [eq_top_iff]
    intro v _
    have hv : v = ∑ p, v p • (Pi.single p 1 : Q × Q → ℂ) := by
      funext q
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hv]
    exact Submodule.sum_mem _ (fun p _ => Submodule.smul_mem _ _ (hall p))

omit [DecidableEq Q] in
theorem card_H_le [Finite Q] : Nat.card (H Q) ≤ 3 ^ Nat.card Q * Nat.card Q := by
  rw [RegularWreathProduct.card]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (card_rootsOfUnity ℂ 3) _)

omit [DecidableEq Q] in
theorem log_card_le [Finite Q] :
    Real.log (Nat.card (H Q × H Q)) ≤ 8 * (Nat.card Q : ℝ) := by
  have hpos : 0 < Nat.card (H Q × H Q) := Nat.card_pos
  have h1 : Nat.card (H Q × H Q) ≤ 3 ^ (4 * Nat.card Q) := by
    rw [Nat.card_prod]
    have hk : Nat.card Q ≤ 3 ^ Nat.card Q := (Nat.lt_pow_self (by norm_num)).le
    calc Nat.card (H Q) * Nat.card (H Q)
        ≤ (3 ^ Nat.card Q * Nat.card Q) * (3 ^ Nat.card Q * Nat.card Q) :=
          Nat.mul_le_mul (card_H_le Q) (card_H_le Q)
      _ ≤ (3 ^ Nat.card Q * 3 ^ Nat.card Q) * (3 ^ Nat.card Q * 3 ^ Nat.card Q) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hk) (Nat.mul_le_mul_left _ hk)
      _ = 3 ^ (4 * Nat.card Q) := by ring
  have h2 : (Nat.card (H Q × H Q) : ℝ) ≤ (3 : ℝ) ^ (4 * Nat.card Q) := by exact_mod_cast h1
  have h3 : Real.log (Nat.card (H Q × H Q)) ≤ Real.log ((3 : ℝ) ^ (4 * Nat.card Q)) :=
    Real.log_le_log (by exact_mod_cast hpos) h2
  have h4 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
    linarith
  rw [Real.log_pow] at h3
  have h5 : (0 : ℝ) ≤ (Nat.card Q : ℝ) := Nat.cast_nonneg _
  push_cast at h3
  nlinarith

end MO59807c2

theorem OMA.solution : type_of% @OMA.S_mo_59807_c2.main := by
  intro C N
  obtain ⟨k, hk⟩ := exists_nat_gt (max (N : ℝ) (8 * |C|))
  have hkN : (N : ℝ) < k := lt_of_le_of_lt (le_max_left _ _) hk
  have hkC : 8 * |C| < k := lt_of_le_of_lt (le_max_right _ _) hk
  have hk0 : 0 < k := by
    have : (0 : ℝ) < k := lt_of_le_of_lt (by positivity) hkC
    exact_mod_cast this
  have : NeZero k := ⟨hk0.ne'⟩
  obtain ⟨z, hz⟩ := MO59807c2.exists_z
  have hcard : Nat.card (Multiplicative (ZMod k)) = k := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hfin : Module.finrank ℂ (Multiplicative (ZMod k) × Multiplicative (ZMod k) → ℂ) = k * k := by
    rw [Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card, Nat.card_prod, hcard]
  refine ⟨MO59807c2.H (Multiplicative (ZMod k)) × MO59807c2.H (Multiplicative (ZMod k)), inferInstance, inferInstance,
    (Multiplicative (ZMod k) × Multiplicative (ZMod k) → ℂ), inferInstance, inferInstance, inferInstance,
    MO59807c2.rho (Multiplicative (ZMod k)), MO59807c2.irred _ z hz, ⟨_, _, _, _, _, _, MO59807c2.rank_comb _ z hz⟩, ?_, ?_⟩
  · rw [hfin]
    have : N < k := by exact_mod_cast hkN
    nlinarith
  · rw [hfin]
    have hlog := MO59807c2.log_card_le (Multiplicative (ZMod k))
    rw [hcard] at hlog
    have hlog0 : 0 ≤ Real.log (Nat.card (MO59807c2.H (Multiplicative (ZMod k)) × MO59807c2.H (Multiplicative (ZMod k)))) :=
      Real.log_natCast_nonneg _
    have hkr : (0 : ℝ) < k := by exact_mod_cast hk0
    have habs : C ≤ |C| := le_abs_self C
    have habs0 : 0 ≤ |C| := abs_nonneg C
    push_cast
    calc C * Real.log (Nat.card (MO59807c2.H (Multiplicative (ZMod k)) × MO59807c2.H (Multiplicative (ZMod k))))
        ≤ |C| * Real.log (Nat.card (MO59807c2.H (Multiplicative (ZMod k)) × MO59807c2.H (Multiplicative (ZMod k)))) :=
          mul_le_mul_of_nonneg_right habs hlog0
      _ ≤ |C| * (8 * (k : ℝ)) := mul_le_mul_of_nonneg_left hlog habs0
      _ < (k : ℝ) * k := by nlinarith

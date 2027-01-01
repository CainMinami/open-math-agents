import OMAStatements.S_mo_306964_c2
import Mathlib

namespace W306964
open OMA.S_mo_306964_c2

private noncomputable def toBall {E : Type} [NormedAddCommGroup E] (p : Sph E) : Metric.closedBall (0 : E) 1 :=
  ⟨p.1.2, by
    have := p.2
    rw [mem_closedBall_zero_iff]
    nlinarith [sq_nonneg p.1.1, norm_nonneg p.1.2]⟩

private noncomputable def sec {E : Type} [NormedAddCommGroup E] (x : Metric.closedBall (0 : E) 1) : Sph E :=
  ⟨(Real.sqrt (1 - ‖(x : E)‖ ^ 2), x), by
    have := mem_closedBall_zero_iff.1 x.2
    have h : 0 ≤ 1 - ‖(x : E)‖ ^ 2 := by nlinarith [norm_nonneg (x : E)]
    simp only [Real.sq_sqrt h]; ring⟩

private lemma toBall_refl {E : Type} [NormedAddCommGroup E] (p : Sph E) : toBall (refl p) = toBall p := rfl

private lemma sec_toBall {E : Type} [NormedAddCommGroup E] (p : Sph E) : sec (toBall p) = p ∨ sec (toBall p) = refl p := by
  have h : Real.sqrt (1 - ‖p.1.2‖ ^ 2) = |p.1.1| := by
    have h0 : 1 - ‖p.1.2‖ ^ 2 = p.1.1 ^ 2 := by linarith [p.2]
    rw [h0, Real.sqrt_sq_eq_abs]
  rcases abs_choice p.1.1 with h1 | h1
  · left; exact Subtype.ext (Prod.ext (h.trans h1) rfl)
  · right; exact Subtype.ext (Prod.ext (h.trans h1) rfl)

private noncomputable def e1 (E : Type) [NormedAddCommGroup E] : SphMod E ≃ₜ Metric.closedBall (0 : E) 1 where
  toFun := Quot.lift toBall (by rintro p q rfl; exact (toBall_refl p).symm)
  invFun x := Quot.mk _ (sec x)
  left_inv := by
    rintro ⟨p⟩
    rcases sec_toBall p with h | h
    · exact congrArg (Quot.mk _) h
    · exact (congrArg (Quot.mk _) h).trans (Quot.sound (r := fun p q : Sph E => q = OMA.S_mo_306964_c2.refl p) rfl).symm
  right_inv x := rfl
  continuous_toFun := continuous_quot_lift _ (by unfold toBall; fun_prop)
  continuous_invFun := continuous_quot_mk.comp (by unfold sec; fun_prop)

private lemma fixed {E : Type} [NormedAddCommGroup E] (p : Sph E) : refl p = p ↔ p.1.2 ∈ Metric.sphere (0 : E) 1 := by
  rw [mem_sphere_zero_iff_norm]
  have h := p.2
  constructor
  · intro e
    have e1 : -p.1.1 = p.1.1 := congrArg (fun q : Sph E => q.1.1) e
    have e2 : p.1.1 = 0 := by linarith
    rw [e2] at h
    nlinarith [norm_nonneg p.1.2]
  · intro e
    rw [e] at h
    have e2 : p.1.1 = 0 := by nlinarith
    exact Subtype.ext (Prod.ext (by simp [OMA.S_mo_306964_c2.refl, e2]) rfl)

private lemma usq (u : ℤˣ) (r : ℝ) : (u • r) ^ 2 = r ^ 2 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma orb {n : ℕ} {x y : Fin n → ℝ} (h : ∀ i, x i ^ 2 = y i ^ 2) : ∃ u : Fin n → ℤˣ, u • y = x := by
  have : ∀ i, ∃ u : ℤˣ, u • y i = x i := fun i => by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (h i) with h | h
    · exact ⟨1, by simp [h]⟩
    · exact ⟨-1, by simp [h]⟩
  choose u hu using this
  exact ⟨u, funext hu⟩

private noncomputable def e2 (n : ℕ) :
    MulAction.orbitRel.Quotient (Fin n → ℤˣ) (Fin n → ℝ) ≃ₜ {y : Fin n → ℝ // ∀ i, 0 ≤ y i} where
  toFun := Quotient.lift (fun x : Fin n → ℝ => (⟨fun i => x i ^ 2, fun i => sq_nonneg _⟩ : {y : Fin n → ℝ // ∀ i, 0 ≤ y i}))
    (by
      rintro x y ⟨u, hu⟩
      refine Subtype.ext (funext fun i => ?_)
      rw [← hu]; exact usq _ _)
  invFun y := Quotient.mk _ fun i => Real.sqrt (y.1 i)
  left_inv := by
    rintro ⟨x⟩
    exact Quotient.sound (orb fun i => Real.sq_sqrt (sq_nonneg (x i)))
  right_inv y := Subtype.ext (funext fun i => Real.sq_sqrt (y.2 i))
  continuous_toFun := continuous_quot_lift _ (by fun_prop)
  continuous_invFun := continuous_quot_mk.comp
    (continuous_pi fun i => ((continuous_apply i).comp continuous_subtype_val).sqrt)

private lemma stab {n : ℕ} (x : Fin n → ℝ) :
    Nat.card (MulAction.stabilizer (Fin n → ℤˣ) x) = 2 ^ Nat.card {i // x i = 0} := by
  classical
  have key : ∀ (u : Fin n → ℤˣ), u ∈ MulAction.stabilizer (Fin n → ℤˣ) x ↔ ∀ i, x i ≠ 0 → u i = 1 := by
    intro u
    rw [MulAction.mem_stabilizer_iff]
    constructor
    · intro h i hi
      have h1 : u i • x i = x i := congrFun h i
      rcases Int.units_eq_one_or (u i) with h2 | h2
      · exact h2
      · rw [h2] at h1
        simp at h1
        exact absurd (by linarith) hi
    · intro h
      funext i
      show u i • x i = x i
      by_cases hi : x i = 0
      · simp [hi]
      · simp [h i hi]
  let e : MulAction.stabilizer (Fin n → ℤˣ) x ≃ ({i // x i = 0} → ℤˣ) :=
    { toFun := fun u i => u.1 i.1
      invFun := fun v => ⟨fun i => if h : x i = 0 then v ⟨i, h⟩ else 1, (key _).2 fun i hi => by simp [hi]⟩
      left_inv := fun u => by
        refine Subtype.ext (funext fun i => ?_)
        by_cases hi : x i = 0
        · simp [hi]
        · simp [hi, (key u.1).1 u.2 i hi]
      right_inv := fun v => by funext i; simp [i.2] }
  rw [Nat.card_congr e, Nat.card_fun]
  simp

end W306964

open W306964 OMA.S_mo_306964_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_306964_c2.main :=
  ⟨fun E _ _ => ⟨e1 E, fun p => rfl, fun p => fixed p⟩, fun n => ⟨e2 n, fun x i => rfl, fun x => stab x⟩⟩

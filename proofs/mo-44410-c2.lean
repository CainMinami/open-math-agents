import OMAStatements.S_mo_44410_c2
import Mathlib

namespace W3hIz
open Polynomial

variable {F : Type} [Field F]

open Classical in
lemma bounded (n : ℕ) : (∀ p : F[X], p.natDegree ≤ n → (∀ x, p.eval x = 0) → p = 0) ↔
    (n : Cardinal) < Cardinal.mk F := by
  constructor
  · intro h
    by_contra hc
    rw [not_lt] at hc
    have hf : Finite F := Cardinal.lt_aleph0_iff_finite.mp (hc.trans_lt (Cardinal.natCast_lt_aleph0))
    have := Fintype.ofFinite F
    rw [Cardinal.mk_fintype, Nat.cast_le] at hc
    have h1 : 1 < Fintype.card F := Fintype.one_lt_card
    refine FiniteField.X_pow_card_sub_X_ne_zero F h1
      (h _ ((FiniteField.X_pow_card_sub_X_natDegree_eq F h1).trans_le hc) fun x => ?_)
    simp [FiniteField.pow_card]
  · intro h p hp hx
    by_contra h0
    have hs : (Set.univ : Set F) ⊆ (p.roots.toFinset : Set F) := by
      intro x _
      simpa [h0] using hx x
    have hfin : Finite F := Set.finite_univ_iff.mp ((Finset.finite_toSet _).subset hs)
    have := Fintype.ofFinite F
    rw [Cardinal.mk_fintype, Nat.cast_lt] at h
    have h1 : Finset.univ ⊆ p.roots.toFinset := by
      intro x _
      simpa [h0] using hx x
    have h2 := Finset.card_le_card h1
    rw [Finset.card_univ] at h2
    have h3 := p.roots.toFinset_card_le
    have h4 := p.card_roots'
    omega

lemma fin_dvd [Fintype F] (p : F[X]) :
    (∀ x, p.eval x = 0) ↔ X ^ Fintype.card F - X ∣ p := by
  have h1 : 1 < Fintype.card F := Fintype.one_lt_card
  have hm : (X ^ Fintype.card F - X : F[X]).Monic :=
    monic_X_pow_sub (by rw [degree_X]; exact_mod_cast h1)
  constructor
  · intro h
    rw [← modByMonic_eq_zero_iff_dvd hm]
    refine (bounded (Fintype.card F - 1)).mpr ?_ _ ?_ fun x => ?_
    · rw [Cardinal.mk_fintype, Nat.cast_lt]; omega
    · have := natDegree_modByMonic_lt p hm (by
        intro h
        have h2 := FiniteField.X_pow_card_sub_X_natDegree_eq F h1
        rw [h, natDegree_one] at h2
        omega)
      rw [FiniteField.X_pow_card_sub_X_natDegree_eq F h1] at this
      omega
    · have h2 := congrArg (eval x) (modByMonic_add_div p (X ^ Fintype.card F - X))
      simpa [FiniteField.pow_card, h x] using h2
  · rintro ⟨q, rfl⟩ x
    simp [FiniteField.pow_card]

lemma izizp : (∀ p : F[X], (∀ x, p.eval x = 0) → p = 0) ↔ Infinite F := by
  constructor
  · intro h
    by_contra hc
    have hf : Finite F := not_infinite_iff_finite.mp hc
    have := Fintype.ofFinite F
    refine FiniteField.X_pow_card_sub_X_ne_zero F (Fintype.one_lt_card (α := F)) (h _ fun x => ?_)
    simp [FiniteField.pow_card]
  · intro h p hp
    exact Polynomial.funext fun x => by rw [hp, eval_zero]

lemma coeffs (n : ℕ) (x : Fin (n + 1) → F) (hx : Function.Injective x) :
    ∃ w : Fin (n + 1) → Fin (n + 1) → F, ∀ c : Fin (n + 1) → F, ∀ m,
      c m = ∑ i, w m i * ∑ k, c k * x i ^ (k : ℕ) := by
  have hd : IsUnit (Matrix.vandermonde x).det :=
    (Matrix.det_vandermonde_ne_zero_iff.mpr hx).isUnit
  refine ⟨fun m i => ((Matrix.vandermonde x)⁻¹ : Matrix _ _ F) m i, fun c m => ?_⟩
  have h : (Matrix.vandermonde x)⁻¹.mulVec ((Matrix.vandermonde x).mulVec c) = c := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hd, Matrix.one_mulVec]
  refine (congrFun h m).symm.trans ?_
  simp only [Matrix.mulVec, dotProduct, Matrix.vandermonde_apply]
  exact Finset.sum_congr rfl fun i _ =>
    by simp only [mul_comm (c _)]

end W3hIz

open Polynomial W3hIz Classical in
theorem OMA.solution : type_of% @OMA.S_mo_44410_c2.main := by
  intro F _
  refine ⟨bounded, izizp, ?_, coeffs, fun p => fin_dvd p⟩
  rw [izizp]
  refine ⟨fun h => ⟨h, fun p hp => ?_⟩, fun h => h.1⟩
  refine (Finset.finite_toSet p.roots.toFinset).subset fun x hx => ?_
  simpa [hp] using hx

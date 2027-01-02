import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R3
import Mathlib.Algebra.Order.BigOperators.Expect

-- Reduction ComplexityTheory.P_ne_NP.R1.H2.R3.H1.R3.H1.R3 of step ComplexityTheory.P_ne_NP.R1.H2.R3.H1.R3.H1
-- Worst-case hard-core predicate for a length-preserving permutation.

/-!
# Worst-case hard-core predicate to two-completion search hardness

Given a length-preserving injective polynomial-time map `f` and a polynomial-time
predicate `P` such that no polynomial-time machine computes `P (f⁻¹ y)` everywhere,
define `G (b :: r) = f r ++ [P r, b]` (and `G [] = [false]`).
Because `f` is a length-preserving bijection on each length `m`, `G (U_{m+1})`
samples a uniform prefix `x ∈ {0,1}^m` together with one of the two distinct
equally likely completions `[P (f⁻¹ x), false]` and `[P (f⁻¹ x), true]`.
Both completions carry `P (f⁻¹ x)` in their first bit, so any polynomial-time
selector `D` immediately computes `P (f⁻¹ y)` via `(D y).headD false`.
-/
namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R3_H1_R3
open ComplexityTheory Finset
open scoped BigOperators

private lemma perm_bijective_len (f : List Bool → List Bool)
    (hlen : ∀ x, (f x).length = x.length) (hinj : Function.Injective f) (m : ℕ) :
    ∃ e : (Fin m → Bool) ≃ (Fin m → Bool),
      ∀ r : Fin m → Bool, List.ofFn (e r) = f (List.ofFn r) := by
  let φ : (Fin m → Bool) → (Fin m → Bool) := fun r i =>
    (f (List.ofFn r))[i.val]'(by rw [hlen, List.length_ofFn]; exact i.isLt)
  have hφ_ofFn : ∀ r : Fin m → Bool, List.ofFn (φ r) = f (List.ofFn r) := by
    intro r
    apply List.ext_getElem
    · simp [hlen]
    · intro i hi _
      simp [φ]
  have hφ_inj : Function.Injective φ := by
    intro r₁ r₂ h
    have h1 : List.ofFn (φ r₁) = List.ofFn (φ r₂) := congrArg List.ofFn h
    rw [hφ_ofFn, hφ_ofFn] at h1
    exact List.ofFn_injective (hinj h1)
  have hφ_bij : Function.Bijective φ :=
    (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, rfl⟩
  exact ⟨Equiv.ofBijective φ hφ_bij, hφ_ofFn⟩

private lemma perm_surjective (f : List Bool → List Bool)
    (hlen : ∀ x, (f x).length = x.length) (hinj : Function.Injective f) :
    Function.Surjective f := by
  intro y
  obtain ⟨e, he⟩ := perm_bijective_len f hlen hinj y.length
  refine ⟨List.ofFn (e.symm y.get), ?_⟩
  rw [← he, Equiv.apply_symm_apply, List.ofFn_get]

private lemma finCons_equiv (m : ℕ) :
    ∃ e : (Bool × (Fin m → Bool)) ≃ (Fin (m + 1) → Bool),
      ∀ b r, List.ofFn (e (b, r)) = b :: List.ofFn r := by
  let ψ : Bool × (Fin m → Bool) → (Fin (m + 1) → Bool) := fun q => Fin.cons q.1 q.2
  have hψ_ofFn : ∀ b r, List.ofFn (ψ (b, r)) = b :: List.ofFn r := by
    intro b r
    simp [ψ, List.ofFn_succ]
  have hψ_inj : Function.Injective ψ := by
    rintro ⟨b₁, r₁⟩ ⟨b₂, r₂⟩ h
    have h1 := congrArg List.ofFn h
    rw [hψ_ofFn, hψ_ofFn] at h1
    obtain ⟨hb, hr⟩ := List.cons.inj h1
    exact Prod.ext hb (List.ofFn_injective hr)
  have hψ_bij : Function.Bijective ψ :=
    (Fintype.bijective_iff_injective_and_card ψ).mpr ⟨hψ_inj, by simp [pow_succ, mul_comm]⟩
  exact ⟨Equiv.ofBijective ψ hψ_bij, hψ_ofFn⟩

/-- A length-preserving polynomial-time bijection with a worst-case hard-core predicate. -/
def H1 : Prop :=
  ∃ (f : List Bool → List Bool) (P : List Bool → Bool),
    IsPolyTime f ∧ IsPolyTime P ∧ (∀ x, (f x).length = x.length) ∧
    Function.Injective f ∧
    ∀ A : List Bool → Bool, IsPolyTime A → ∃ x, A (f x) ≠ P x

/-- Machine closure for the hard-core two-completion sampler. -/
def H2 : Prop :=
  ∀ (f : List Bool → List Bool) (P : List Bool → Bool),
    IsPolyTime f → IsPolyTime P →
    IsPolyTime (fun s : List Bool =>
      if s.isEmpty then [false] else f s.tail ++ [P s.tail, s.headD false])

/-- Machine closure for reading the first completion bit from a selector. -/
def H3 : Prop :=
  ∀ D : List Bool → List Bool, IsPolyTime D →
    IsPolyTime (fun y : List Bool => (D y).headD false)

theorem main : H1 → H2 → H3 → OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R3.H1 := by
  rintro ⟨f, P, hf, hP, hlen, hinj, hhard⟩ hG_poly hA_poly
  have hsurj : Function.Surjective f := perm_surjective f hlen hinj
  let inv : List Bool → List Bool := Function.surjInv hsurj
  have hright : ∀ y, f (inv y) = y := Function.surjInv_eq hsurj
  have hleft : ∀ x, inv (f x) = x := fun x => hinj (hright (f x))
  let G : List Bool → List Bool := fun s =>
    if s.isEmpty then [false] else f s.tail ++ [P s.tail, s.headD false]
  let u : List Bool → Bool × Bool := fun x => (P (inv x), false)
  let v : List Bool → Bool × Bool := fun x => (P (inv x), true)
  refine ⟨G, u, v, hG_poly f P hf hP, ?_, ?_, ?_, ?_⟩
  · intro s
    cases s with
    | nil => rfl
    | cons b r => simp [G, hlen]
  · intro x h
    exact Bool.false_ne_true (congrArg Prod.snd h)
  · intro m F
    obtain ⟨e₁, he₁⟩ := finCons_equiv m
    obtain ⟨e₂, he₂⟩ := perm_bijective_len f hlen hinj m
    have hstep1 :
        (𝔼 s : Fin (m + 1) → Bool, F (G (List.ofFn s))) =
          𝔼 q : Bool × (Fin m → Bool), F (G (List.ofFn (e₁ q))) :=
      (Fintype.expect_equiv e₁ _ _ (fun _ => rfl)).symm
    rw [hstep1, ← univ_product_univ, expect_product, expect_comm]
    have hinner :
        ∀ r : Fin m → Bool,
          (𝔼 b : Bool, F (G (List.ofFn (e₁ (b, r))))) =
            let x := List.ofFn (e₂ r)
            (F (x ++ [(u x).1, (u x).2]) + F (x ++ [(v x).1, (v x).2])) / 2 := by
      intro r
      have hGeq : ∀ b : Bool,
          G (List.ofFn (e₁ (b, r))) = List.ofFn (e₂ r) ++ [P (inv (List.ofFn (e₂ r))), b] := by
        intro b
        rw [he₁ b r]
        simp only [G, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
          List.tail_cons, List.headD_cons, he₂ r, hleft]
      simp_rw [hGeq]
      rw [Fintype.expect_eq_sum_div_card, Fintype.sum_bool]
      simp only [Fintype.card_bool, Nat.cast_ofNat, u, v]
      ring
    simp_rw [hinner]
    exact Fintype.expect_equiv e₂ _ _ (fun _ => rfl)
  · intro D hD
    obtain ⟨x, hx⟩ := hhard (fun y => (D y).headD false) (hA_poly D hD)
    refine ⟨f x, ?_, ?_⟩
    · intro h
      apply hx
      rw [h]
      simp [u, hleft]
    · intro h
      apply hx
      rw [h]
      simp [v, hleft]

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R3_H1_R3

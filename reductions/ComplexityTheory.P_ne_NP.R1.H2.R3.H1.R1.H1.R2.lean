import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R1

-- Reduction ComplexityTheory.P_ne_NP.R1.H2.R3.H1.R1.H1.R2 of step ComplexityTheory.P_ne_NP.R1.H2.R3.H1.R1.H1
-- Worst-case one-way permutation inversion hardness to a length-preserving permutation
-- with a worst-case hard-core predicate via indexed bit extraction.

/-!
# Worst-case OWP inversion hardness to worst-case hard-core predicate

Given a polynomial-time length-preserving injection `f : List Bool → List Bool` that no
polynomial-time machine inverts everywhere, split any bitstring `s` into `x = s.take (|s|/2)`
and `t = s.drop (|s|/2)` and define:
- `F s := f x ++ t` (length-preserving injection on all lengths, even and odd),
- `b s := (x[t.count true]?).getD false` (extracts bit `t.count true` of `x`).

If a polynomial-time predictor `D` satisfies `∀ s, D (F s) = b s`, then querying `D` on
`y ++ (List.replicate i true ++ List.replicate (|y| - i) false)` for each `i < |y|`
recovers every bit of `f⁻¹ y` in polynomial time, contradicting worst-case OWP hardness.
-/
namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R1_H1_R2

open ComplexityTheory

/-- A length-preserving polynomial-time injection with no worst-case polynomial-time inverter. -/
def H1 : Prop :=
  ∃ f : List Bool → List Bool, IsPolyTime f ∧ (∀ x, (f x).length = x.length) ∧
    Function.Injective f ∧ ∀ I : List Bool → List Bool, IsPolyTime I → ∃ x, I (f x) ≠ x

/-- Machine closure for the indexed permutation `F` and bit-extraction predicate `b`,
plus assembling the inverter from a predictor `D`. -/
def H2 : Prop :=
  (∀ f : List Bool → List Bool, IsPolyTime f →
    IsPolyTime (fun s : List Bool =>
      f (s.take (s.length / 2)) ++ s.drop (s.length / 2))) ∧
  IsPolyTime (fun s : List Bool =>
    ((s.take (s.length / 2))[(s.drop (s.length / 2)).count true]?).getD false) ∧
  (∀ D : List Bool → Bool, IsPolyTime D →
    IsPolyTime (fun y : List Bool =>
      List.ofFn fun i : Fin y.length =>
        D (y ++ (List.replicate i.val true ++ List.replicate (y.length - i.val) false))))

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R1.H1 := by
  rintro ⟨f, hf, hlen, hinj, hhard⟩ ⟨hF_poly, hb_poly, hInv_poly⟩
  let F : List Bool → List Bool := fun s => f (s.take (s.length / 2)) ++ s.drop (s.length / 2)
  let b : List Bool → Bool := fun s =>
    ((s.take (s.length / 2))[(s.drop (s.length / 2)).count true]?).getD false
  refine ⟨F, b, hF_poly f hf, hb_poly, ?_, ?_, ?_⟩
  · intro s
    simp only [F, List.length_append, hlen, List.length_take, List.length_drop]
    omega
  · intro s₁ s₂ heq
    have hlen_eq : s₁.length = s₂.length := by
      have h1 := congrArg List.length heq
      simp only [F, List.length_append, hlen, List.length_take, List.length_drop] at h1
      omega
    have htk_len : (f (s₁.take (s₁.length / 2))).length = (f (s₂.take (s₂.length / 2))).length := by
      simp only [hlen, List.length_take, hlen_eq]
    have hleft : f (s₁.take (s₁.length / 2)) = f (s₂.take (s₂.length / 2)) := by
      have := congrArg (List.take (f (s₁.take (s₁.length / 2))).length) heq
      simpa [F, htk_len] using this
    have hright : s₁.drop (s₁.length / 2) = s₂.drop (s₂.length / 2) := by
      have := congrArg (List.drop (f (s₁.take (s₁.length / 2))).length) heq
      simpa [F, htk_len] using this
    have htake : s₁.take (s₁.length / 2) = s₂.take (s₂.length / 2) := hinj hleft
    rw [← List.take_append_drop (s₁.length / 2) s₁, ← List.take_append_drop (s₂.length / 2) s₂,
      htake, hright]
  · intro D hD
    let I : List Bool → List Bool := fun y =>
      List.ofFn fun i : Fin y.length =>
        D (y ++ (List.replicate i.val true ++ List.replicate (y.length - i.val) false))
    obtain ⟨x, hx⟩ := hhard I (hInv_poly D hD)
    have hnot_all : ¬ ∀ i : Fin x.length,
        D (f x ++ (List.replicate i.val true ++ List.replicate (x.length - i.val) false)) = x[i.val] := by
      intro hall
      apply hx
      apply List.ext_getElem
      · simp [I, hlen]
      · intro i hi1 hi2
        have hfx_len : (f x).length = x.length := hlen x
        simp only [I, List.getElem_ofFn, hfx_len]
        exact hall ⟨i, hi2⟩
    push Not at hnot_all
    obtain ⟨i, hi⟩ := hnot_all
    let tag : List Bool := List.replicate i.val true ++ List.replicate (x.length - i.val) false
    have htag_len : tag.length = x.length := by simp only [tag, List.length_append, List.length_replicate]; omega
    have htag_cnt : tag.count true = i.val := by
      simp [tag, List.count_append, List.count_replicate]
    refine ⟨x ++ tag, ?_⟩
    have hhalf : (x ++ tag).length / 2 = x.length := by rw [List.length_append, htag_len]; omega
    have hF_eq : F (x ++ tag) = f x ++ tag := by
      simp only [F, hhalf, List.take_left' rfl, List.drop_left' rfl]
    have hb_eq : b (x ++ tag) = x[i.val] := by
      simp only [b, hhalf, List.take_left' rfl, List.drop_left' rfl, htag_cnt,
        List.getElem?_eq_getElem i.isLt, Option.getD_some]
    rw [hF_eq, hb_eq]
    exact hi

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R1_H1_R2

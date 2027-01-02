import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R1

-- Reduction ComplexityTheory.P_ne_NP.R1.H2.R3.H1.R1.H1.R3 of step ComplexityTheory.P_ne_NP.R1.H2.R3.H1.R1.H1
-- Worst-case decryption hardness of a bijective 1-bit encryption scheme to a
-- length-preserving permutation with a worst-case hard-core predicate (`headD false`).

/-!
# Worst-case bijective 1-bit encryption to worst-case hard-core predicate

Given a polynomial-time injective encryption map `E : Bool × List Bool → List Bool`
satisfying `(E (b, x)).length = x.length + 1` such that no polynomial-time decrypter `D`
recovers `b` from `E (b, x)` on all `(b, x)`, define `f [] = []`, `f (b :: x) = E (b, x)`,
and `bit s = s.headD false`. Then `f` is a length-preserving polynomial-time injection
(hence a permutation on every length) and `bit (f⁻¹ (E (b, x))) = b`, so `bit` is a
worst-case hard-core predicate for `f`.
-/
namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R1_H1_R3

open ComplexityTheory

/-- A bijective 1-bit encryption scheme whose message bit is worst-case hard to decrypt. -/
def H1 : Prop :=
  ∃ E : Bool × List Bool → List Bool,
    IsPolyTime E ∧ Function.Injective E ∧
    (∀ b x, (E (b, x)).length = x.length + 1) ∧
    ∀ D : List Bool → Bool, IsPolyTime D → ∃ b x, D (E (b, x)) ≠ b

/-- Machine closure for extending `E` to all bitstrings and reading the head bit. -/
def H2 : Prop :=
  (∀ E : Bool × List Bool → List Bool, IsPolyTime E →
    IsPolyTime (fun s : List Bool => if s.isEmpty then [] else E (s.headD false, s.tail))) ∧
  IsPolyTime (fun s : List Bool => s.headD false)

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R1.H1 := by
  rintro ⟨E, hE, hinj, hlen, hhard⟩ ⟨hExt, hHead⟩
  let f : List Bool → List Bool := fun s =>
    if s.isEmpty then [] else E (s.headD false, s.tail)
  refine ⟨f, fun s => s.headD false, hExt E hE, hHead, ?_, ?_, ?_⟩
  · intro s
    cases s with
    | nil => rfl
    | cons b x =>
      simp only [f, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
        List.headD_cons, List.tail_cons, hlen, List.length_cons]
  · intro s₁ s₂ heq
    cases s₁ with
    | nil =>
      cases s₂ with
      | nil => rfl
      | cons b₂ x₂ =>
        exfalso
        have hl := congrArg List.length heq
        simp [f, hlen] at hl
    | cons b₁ x₁ =>
      cases s₂ with
      | nil =>
        exfalso
        have hl := congrArg List.length heq
        simp [f, hlen] at hl
      | cons b₂ x₂ =>
        simp only [f, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
          List.headD_cons, List.tail_cons] at heq
        have hpair := hinj heq
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
        rfl
  · intro D hD
    obtain ⟨b, x, hne⟩ := hhard D hD
    refine ⟨b :: x, ?_⟩
    simpa [f] using hne

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R1_H1_R3

-- corrects: mo-437250
import Mathlib

/-!
For MathOverflow 437250, F is the field of q = p^f elements and C its
algebraic closure inside K. A finite intermediate field E over F is
a field of q^r elements with r = [E : F].
-/
namespace OMA.S_mo_437250_c2

theorem main : ∀ (p f : ℕ) [Fact p.Prime] (_ : 0 < f)
    (F C K : Type) [Field F] [Fintype F] [CharP F p] (_ : Fintype.card F = p ^ f)
    [Field C] [Algebra F C] [IsAlgClosure F C] [CharP C p]
    [Field K] [Algebra C K] [CharP K p]
    (s : ℕ) (w b : Fin s → K), b ≠ 0 →
    {n : ℕ | ∑ i, b i * w i ^ ((p ^ f) ^ n) = 0}.Infinite →
    ∃ E : IntermediateField F C, FiniteDimensional F E ∧
      ∃ a : Fin s → E, a ≠ 0 ∧ ∑ i, algebraMap C K (a i : C) * w i = 0 := by sorry

end OMA.S_mo_437250_c2

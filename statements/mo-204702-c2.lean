-- corrects: mo-204702
import Mathlib

/-!
For X the finite set of rational points of a variety, f is the evaluation
of a regular function. The result holds for every function on a finite set.
ZMod.stdAddChar sends j to exp(2πij/p). Frequency one gives the proposed
count, frequency zero the ordinary count. All frequencies together recover
the point counts of the level sets. The last identities concern quadratic
exponential sums and multiplicatively twisted Gauss sums, including F = F_p.
https://mathoverflow.net/questions/204702
-/

namespace OMA.S_mo_204702_c2

noncomputable def phase (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Fintype F]
    [Algebra (ZMod p) F] : AddChar F ℂ :=
  ZMod.stdAddChar.compAddMonoidHom (Algebra.trace (ZMod p) F).toAddMonoidHom

noncomputable def count (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Fintype F]
    [Algebra (ZMod p) F] {X : Type} [Fintype X] (f : X → F) (a : F) : ℂ :=
  ∑ x, phase p F (a * f x)

theorem main : ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Fintype F]
    [DecidableEq F] [Algebra (ZMod p) F],
    (∀ (X Y : Type) [Fintype X] [Fintype Y] (f : X → F) (g : Y → F) (a : F),
      count p f 0 = Fintype.card X ∧
      count p (Sum.elim f g) a = count p f a + count p g a ∧
      count p (fun z : X × Y => f z.1 + g z.2) a = count p f a * count p g a ∧
      ∀ b : F, (∑ t : F, count p f t * phase p F (-(t * b))) =
        (Fintype.card F : ℂ) * ↑(Finset.univ.filter (fun x => f x = b)).card) ∧
    ((2 : F) ≠ 0 → ∀ a : F, a ≠ 0 →
      count p (fun x : F => x ^ 2) a * count p (fun x : F => x ^ 2) (-a) =
        Fintype.card F) ∧
    (∀ χ : MulChar F ℂ, χ ≠ 1 →
      gaussSum χ (phase p F) * gaussSum χ⁻¹ (phase p F)⁻¹ = Fintype.card F) := by sorry

end OMA.S_mo_204702_c2

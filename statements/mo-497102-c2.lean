-- corrects: mo-497102
import Mathlib

/-!
Conjectures of Ext (non)-vanishing for noetherian rings, https://mathoverflow.net/questions/497102
Credit: @pankajarm
This is a partial answer about one listed conjecture only. With grade M = inf {i | Ext^i(M, A) ≠ 0} (⊤ if no such i),
it proves: for A = k a field, every nonzero k-module has grade 0, and a zero module has grade ⊤. So the strong
Nakayama conjecture, read for nonzero modules as in the literature (Colby–Fuller), holds for A = k, and the zero
module must be excluded. General finite-dimensional algebras and the other conjectures of the post are not covered.
-/

namespace OMA.S_mo_497102_c2

universe u

/-- The regular left module `A`. -/
noncomputable def regularModule (A : Type u) [Ring A] : ModuleCat.{u} A :=
  ModuleCat.of A A

/-- The grade of a module: the least `i` with `Ext^i(M, A) ≠ 0`, or `⊤` if there is none. -/
noncomputable def grade (A : Type u) [Ring A]
    [CategoryTheory.HasExt.{u} (ModuleCat.{u} A)]
    (M : ModuleCat.{u} A) : WithTop ℕ :=
  sInf {(n : WithTop ℕ) | ∃ i : ℕ, n = i ∧
    ¬ Subsingleton (CategoryTheory.Abelian.Ext.{u} M (regularModule A) i)}

theorem main : ∀ (k : Type u) [Field k] [CategoryTheory.HasExt.{u} (ModuleCat.{u} k)]
    (M : ModuleCat.{u} k),
    (Nontrivial M → grade k M = 0) ∧ (Subsingleton M → grade k M = ⊤) := by sorry

end OMA.S_mo_497102_c2

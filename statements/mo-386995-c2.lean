-- corrects: mo-386995
import Mathlib

/-!
The forgetful functor from Groups to Semigroups, https://mathoverflow.net/questions/386995
Credit: @Harry-Jing

The source (Yemon Choi) recalls that a semigroup homomorphism between groups is a group homomorphism
and that a semigroup whose translations are all bijective is a group, and then asks (Question 1)
whether all of this is encompassed by some kind of monadic adjunction machinery and by the
distinction between property and structure, and (Question 2) for expository texts taking this
point of view.

This edition is a PARTIAL ANSWER (kind B): it states the categorical answer to Question 1 that is
given in the comments of the thread by Simon Henry and Maxime Ramzi, together with the sharpening by
Benjamin Steinberg (https://mathoverflow.net/posts/386995/comments). For the forgetful functor U
from the category of groups to the category of semigroups:
 1. U is full and faithful (Henry: groups are a full subcategory of semigroups, that is, being a
    group is a property of a semigroup and not a structure on it);
 2. U is a monadic right adjoint: it has a left adjoint (the free group on a semigroup) and the
    comparison functor to the algebras of the induced monad is an equivalence;
 3. for every adjunction L ⊣ U the counit is an isomorphism and the multiplication of the induced
    monad on semigroups is an isomorphism (Henry, Ramzi: the free group on a semigroup monad is
    idempotent, equivalently the counit is invertible);
 4. the property is explicit: a semigroup S is isomorphic to the underlying semigroup of a group if
    and only if S is nonempty and every left translation and every right translation of S is
    surjective (Steinberg: surjectivity suffices, injectivity is for free).

The earlier statement only restated the two elementary facts that the post recalls as motivation and
said nothing about the adjunction, the monad or the property versus structure question.

NOT covered: Question 2 (a request for references), the general formalism of stuff, structure and
property, Maltsev categories, and the analogous questions for semigroup objects in other monoidal
categories mentioned in the postscript of the post.

Conventions: GrpCat, MonCat and Semigrp are the Mathlib categories of groups, monoids and semigroups
in one fixed universe u, with homomorphisms of groups, of monoids and multiplicative maps as
morphisms; the empty semigroup is an object of Semigrp. U is the composite of the two Mathlib
forgetful functors GrpCat ⥤ MonCat ⥤ Semigrp. Monadic is Mathlib's MonadicRightAdjoint, the monad of
an adjunction is Adjunction.toMonad, and its multiplication is the field μ.
-/

namespace OMA.S_mo_386995_c2

open CategoryTheory

universe u

/-- The forgetful functor from groups to semigroups: a group is sent to its underlying semigroup and
a group homomorphism to its underlying multiplicative map. -/
abbrev forgetGrpSemigrp : GrpCat.{u} ⥤ Semigrp.{u} :=
  forget₂ GrpCat.{u} MonCat.{u} ⋙ forget₂ MonCat.{u} Semigrp.{u}

theorem main :
    (forgetGrpSemigrp.{u}).Full ∧ (forgetGrpSemigrp.{u}).Faithful ∧
    Nonempty (MonadicRightAdjoint forgetGrpSemigrp.{u}) ∧
    (∀ (L : Semigrp.{u} ⥤ GrpCat.{u}) (adj : L ⊣ forgetGrpSemigrp.{u}),
      IsIso adj.counit ∧ IsIso adj.toMonad.μ) ∧
    (∀ S : Semigrp.{u},
      (∃ G : GrpCat.{u}, Nonempty (forgetGrpSemigrp.{u}.obj G ≅ S)) ↔
        (Nonempty S ∧ ∀ a : S, Function.Surjective (fun x : S => a * x) ∧
          Function.Surjective (fun x : S => x * a))) := by sorry

end OMA.S_mo_386995_c2

-- corrects: opg-what-outer-reloids-are-equal-to-inner-ones
import Mathlib

/-!
# Which outer reloids are equal to inner ones?

Victor Porton, Open Problem Garden
https://www.openproblemgarden.org/op/what_outer_reloids_are_equal_to_inner_ones
Algebraic General Topology, Theorem 6.28(2), Section 8.2 and Theorem 8.15
https://math.portonvictor.org/binaries/volume-1-texmacs.pdf

We retain the parent's contact presentation and both reloid constructions.
The classification uses the Stone space of joint ultrafilters whose marginals
are linked by the given contact. For every countable family of continuous
real observables there must be a dense set of points where the marginals
determine all the observed values simultaneously. The dense set can depend
on the family. On countable ground sets the criterion reduces to density
of a single canonical subset, the points with a principal marginal.
-/

namespace OMA.S_opg_what_outer_reloids_are_equal_to_inner_ones_c2

structure Funcoid (A B : Type) where
  contact : Set A → Set B → Prop
  empty_left : ∀ Y, ¬contact ∅ Y
  empty_right : ∀ X, ¬contact X ∅
  union_left : ∀ X U Y, contact (X ∪ U) Y ↔ contact X Y ∨ contact U Y
  union_right : ∀ X Y V, contact X (Y ∪ V) ↔ contact X Y ∨ contact X V

variable {A B : Type}

def Majorizes (f : Funcoid A B) (R : Set (A × B)) : Prop :=
  ∀ X Y, f.contact X Y → ∃ a ∈ X, ∃ b ∈ Y, (a,b) ∈ R

def Linked (f : Funcoid A B) (u : Ultrafilter A) (v : Ultrafilter B) : Prop :=
  ∀ X ∈ (u : Filter A), ∀ Y ∈ (v : Filter B), f.contact X Y

noncomputable def outer (f : Funcoid A B) : Filter (A × B) :=
  ⨅ R : {R : Set (A × B) // Majorizes f R}, Filter.principal R.val

noncomputable def inner (f : Funcoid A B) : Filter (A × B) :=
  ⨆ t : {uv : Ultrafilter A × Ultrafilter B // Linked f uv.1 uv.2},
    ((t.val.1 : Filter A) ×ˢ (t.val.2 : Filter B))

def marginals (w : Ultrafilter (A × B)) : Ultrafilter A × Ultrafilter B :=
  (w.map Prod.fst, w.map Prod.snd)

def spectrum (f : Funcoid A B) : Set (Ultrafilter (A × B)) :=
  {w | Linked f (marginals w).1 (marginals w).2}

def Determined (f : Funcoid A B) (g : ℕ → spectrum f → ℝ) (w : spectrum f) : Prop :=
  ∀ v : spectrum f, marginals v.val = marginals w.val → ∀ n, g n v = g n w

def HasPrincipalMarginal (w : Ultrafilter (A × B)) : Prop :=
  (∃ a, (marginals w).1 = pure a) ∨ (∃ b, (marginals w).2 = pure b)

theorem main :
    ∀ (A B : Type) (f : Funcoid A B),
      (inner f = outer f ↔
        ∀ g : ℕ → spectrum f → ℝ, (∀ n, Continuous (g n)) →
          Dense {w : spectrum f | Determined f g w}) ∧
      (Countable A → Countable B →
        (inner f = outer f ↔ Dense {w : spectrum f | HasPrincipalMarginal w.val})) := by
  sorry

end OMA.S_opg_what_outer_reloids_are_equal_to_inner_ones_c2

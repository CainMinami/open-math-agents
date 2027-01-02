-- corrects: mo-390413
import Mathlib

/-!
# Counting perfect pairings with distinct differences

Translate the labels to 0 through 2m-1. A pairing uniquely specifies
the m positive differences (stored minus one), and for each difference
the smaller endpoint. Requiring coverage suffices because m pairs have
only 2m endpoint slots. The formula uses no enumeration of pairings.
For each difference set and deleted vertex set it multiplies the
available edge counts separately for each difference.
Source: https://mathoverflow.net/questions/390413
Credit: @lee-young-jik
-/

namespace OMA.S_mo_390413_c2
open Finset

abbrev V (m : ℕ) := Fin (2*m)
def valid {m : ℕ} (d x : V m) := x.val + (d.val+1) < 2*m
def touches {m : ℕ} (d x v : V m) := v = x ∨ v.val = x.val + (d.val+1)
instance {m : ℕ} (d x : V m) : Decidable (valid d x) := by unfold valid; infer_instance
instance {m : ℕ} (d x v : V m) : Decidable (touches d x v) := by unfold touches; infer_instance

def pairings (m : ℕ) (S : Finset (V m)) :=
  (univ.filter fun f : ↥S → V m =>
    (∀ d, valid d.val (f d)) ∧ ∀ v, ∃ d, touches d.val (f d) v).card

theorem main : ∀ m : ℕ,
    ((∑ S ∈ powersetCard m (univ : Finset (V m)), pairings m S : ℕ) : ℤ) =
    ∑ S ∈ powersetCard m (univ : Finset (V m)),
      ∑ D ∈ (univ : Finset (V m)).powerset, (-1 : ℤ)^D.card *
        ∏ d : ↥S, ((univ.filter fun x : V m =>
          valid d.val x ∧ ∀ v ∈ D, ¬ touches d.val x v).card : ℤ) := by
  sorry
end OMA.S_mo_390413_c2

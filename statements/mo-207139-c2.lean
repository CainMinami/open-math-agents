-- corrects: mo-207139
import Mathlib

/-!
# Vertices of a simplex section of a cardinality-scaled cube hull

Source: https://mathoverflow.net/questions/207139 (tam, CC BY-SA 3.0).
Credit: @connoranderson

Write h(k)=k d(k). Keep the original layers with h(k)=e. For each pair
with h(k)<e<h(l), cut the segment between the two ordered prefix vectors,
then include all coordinate permutations of the cut. These are nested
supports irrespective of which cardinality is larger. There are at most
quadratically many shapes before permuting. For each distinct candidate x,
form the rows x-y for all other candidates. In coordinate i retain zero
coefficient rows and cross-multiply every positive/negative pair to cancel i.
Output x precisely when no rows remain after all coordinates. This finite
arithmetic rule needs no search over real directions or convex combinations.
-/
namespace OMA.S_mo_207139_c2
open Finset
noncomputable section
abbrev V (n : ℕ) := Fin n → ℝ
abbrev Layer (n : ℕ) := Fin (n+1)
def pref {n : ℕ} (d : Layer n → ℝ) (k : Layer n) (i : Fin n) : ℝ :=
  if i.val<k.val then d k else 0
def ht {n : ℕ} (d : Layer n → ℝ) (k : Layer n) : ℝ := k.val*d k
def orbit {n : ℕ} (σ : Equiv.Perm (Fin n)) (v : V n) : V n := v ∘ σ
def scaleHull {n : ℕ} (d : Layer n → ℝ) : Set (V n) :=
  convexHull ℝ (Set.range (fun p : Layer n × Equiv.Perm (Fin n) => orbit p.2 (pref d p.1)))
def simplex (n : ℕ) (e : ℝ) : Set (V n) := convexHull ℝ (Set.range (fun i : Fin n => Pi.single i e))
def cut {n : ℕ} (d : Layer n → ℝ) (e : ℝ) (k l : Layer n) : V n :=
  ((ht d l-e)/(ht d l-ht d k)) • pref d k + ((e-ht d k)/(ht d l-ht d k)) • pref d l
def candidates {n : ℕ} (d : Layer n → ℝ) (e : ℝ) : Set (V n) :=
  {x | (∃ k σ, ht d k=e ∧ x=orbit σ (pref d k)) ∨
    ∃ k l σ, ht d k < e ∧ e < ht d l ∧ x=orbit σ (cut d e k l)}

def cancelRows {n : ℕ} (R : Set (V n)) (i : Fin n) : Set (V n) :=
  {r | r ∈ R ∧ r i = 0} ∪
  {r | ∃ p ∈ R, ∃ q ∈ R, 0 < p i ∧ q i < 0 ∧ r = p i • q + (-q i) • p}

def coordinates {n : ℕ} (d : Layer n → ℝ) (e : ℝ) : Set (V n) :=
  {x ∈ candidates d e |
    (List.finRange n).foldl cancelRows
      ((fun y => x - y) '' (candidates d e \ {x})) = ∅}

theorem main : ∀ (n : ℕ) (d : Layer n → ℝ) (e : ℝ), (∀ k, 0 ≤ d k) → 0 < e →
    Antitone d → Monotone (ht d) → (scaleHull d ∩ simplex n e).Nonempty →
    (scaleHull d ∩ simplex n e).extremePoints ℝ = coordinates d e := by sorry
end
end OMA.S_mo_207139_c2

-- corrects: mo-427267
import Mathlib

/-!
MathOverflow 427267. A spectral closed form for straight bar tilings.

A cell records the orientation of its bar and its offset from the left or
top end. The full interval condition below requires all k cells of that
bar, including their offsets. Thus the records partition the board into
unlabelled bars, necessarily mn/k of them. There are no choices of labels
for a given tiling when k ≥ 2.

The weights use only m and k. At each distinct characteristic root z,
the Lagrange polynomial L has value 1 at z and 0 at all other roots.
With D = k^m the polynomial 1 - (1 - L^D)^D is congruent to 1 modulo
(X-z)^D and to 0 modulo (X-w)^D at every other root w. This gives
explicit weights even for nontrivial Jordan blocks. The dimension D
is exponential in the height, unlike the domino product formula.
-/

namespace OMA.S_mo_427267_c2

abbrev Column (m k : ℕ) := Fin m → Fin k ⊕ Fin k

def horizontal {k : ℕ} : Fin k ⊕ Fin k → Option (Fin k)
  | .inl d => some d
  | .inr _ => none

def vertical {k : ℕ} : Fin k ⊕ Fin k → Option (Fin k)
  | .inl _ => none
  | .inr d => some d

def intervals {k : ℕ} (p : ℕ → Option (Fin k)) : Prop :=
  ∀ i d, p i = some d → d.val ≤ i ∧ ∀ e : Fin k, p (i - d.val + e.val) = some e

def upright {m k : ℕ} (c : Column m k) : Prop :=
  intervals (fun i => if h : i < m then vertical (c ⟨i,h⟩) else none)

def row {m n k : ℕ} (B : Fin n → Column m k) (r : Fin m) (i : ℕ) : Option (Fin k) :=
  if h : i < n then horizontal (B ⟨i,h⟩ r) else none

def tiling {m n k : ℕ} (B : Fin n → Column m k) : Prop :=
  (∀ i, upright (B i)) ∧ ∀ r, intervals (row B r)

open Classical in
noncomputable def count (m n k : ℕ) : ℕ :=
  (Finset.univ.filter (tiling (m := m) (n := n) (k := k))).card

abbrev Profile (m k : ℕ) := Fin m → Fin k
abbrev Space (m k : ℕ) := Profile m k → ℂ

def incoming {k : ℕ} [NeZero k] (p : Option (Fin k)) : Fin k := p.getD 0

def outgoing {k : ℕ} [NeZero k] : Option (Fin k) → Fin k
  | none => 0
  | some d => if h : d.val + 1 < k then ⟨d.val + 1, h⟩ else 0

def leftEdge {m k : ℕ} [NeZero k] (c : Column m k) : Profile m k :=
  fun r => incoming (horizontal (c r))

def rightEdge {m k : ℕ} [NeZero k] (c : Column m k) : Profile m k :=
  fun r => outgoing (horizontal (c r))

open Classical in
noncomputable def transfer (m k : ℕ) [NeZero k] : Module.End ℂ (Space m k) where
  toFun v a := ∑ c : Column m k, if upright c ∧ leftEdge c = a then v (rightEdge c) else 0
  map_add' v w := by
    funext a
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c _ => by split <;> simp
  map_smul' z v := by
    funext a
    simp only [RingHom.id_apply, Pi.smul_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun c _ => by split <;> simp

noncomputable def emptyEdge (m k : ℕ) [NeZero k] : Space m k :=
  fun a => if a = 0 then 1 else 0

open Polynomial

noncomputable def nodes (m k : ℕ) [NeZero k] : Finset ℂ :=
  (transfer m k).charpoly.roots.toFinset

noncomputable def projector (s : Finset ℂ) (D : ℕ) (z : ℂ) : ℂ[X] :=
  1 - (1 - (Lagrange.basis s id z)^D)^D

noncomputable def weight (m k : ℕ) [NeZero k] (z : ℂ) (j : ℕ) : ℂ :=
  let T := transfer m k
  let P := aeval T (projector (nodes m k) (k^m) z)
  ((T - z • 1)^j) (P (emptyEdge m k)) 0

theorem main : ∀ (m n k : ℕ) (hk : 2 ≤ k),
    letI : NeZero k := ⟨Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 2) hk)⟩
    (count m n k : ℂ) =
      ∑ z ∈ nodes m k, ∑ j ∈ Finset.range (min (n+1) (k^m)),
        (n.choose j : ℂ) * z^(n-j) * weight m k z j := by sorry

end OMA.S_mo_427267_c2

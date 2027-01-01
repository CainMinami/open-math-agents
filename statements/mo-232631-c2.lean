-- corrects: mo-232631
import Mathlib

/-!
MathOverflow 232631. We use the matching expansion of Féray and Śniady,
arXiv:1005.0316, Theorem 1.2, as the definition of the ordinary integral
zonal polynomial. The scalar product parameter allows both Hall (1)
and zonal Jack (2) conventions.
-/
namespace OMA.S_mo_232631_c2

open Equiv
variable {n m k : ℕ}

def rows (d : Nat.Partition n) := d.parts.sort (· ≥ ·)

/-- A box of the doubled diagram records its original cell and a side. -/
abbrev Box (d : Nat.Partition n) :=
  (Σ i : Fin (rows d).length, Fin ((rows d).get i)) × Bool

def standard (d : Nat.Partition n) : Perm (Box d) where
  toFun x := (x.1, !x.2)
  invFun x := (x.1, !x.2)
  left_inv x := by simp
  right_inv x := by simp

abbrev Config (d : Nat.Partition n) := Perm (Box d) × Perm (Box d)

def matching {d : Nat.Partition n} (a : Perm (Box d)) : Prop :=
  ∀ x, a (a x) = x ∧ a x ≠ x

def column {d : Nat.Partition n} (x : Box d) := (x.1.2.val, x.2)

def admissible (d : Nat.Partition n) : Finset (Config d) := by
  unfold Config
  letI : DecidablePred (matching (d := d)) := fun a => by unfold matching; infer_instance
  exact Finset.univ.filter fun c =>
    matching c.1 ∧ matching c.2 ∧
    ∀ x, column (standard d (c.1 x)) = column x ∧ (c.2 x).1.1 = x.1.1

/-- Each alternating loop of length 2i gives two i-cycles of the product.
Mathlib's cycleType omits fixed points, so restore them before halving. -/
def loops {d : Nat.Partition n} (a b : Perm (Box d)) : Multiset ℕ :=
  let p := a * b
  let t := p.cycleType + Multiset.replicate (Fintype.card (Box d) - p.support.card) 1
  t.toFinset.val.bind fun i => Multiset.replicate (t.count i / 2) i

def kind {d : Nat.Partition n} (c : Config d) := loops c.1 c.2

def signOf {d : Nat.Partition n} (c : Config d) : ℚ :=
  (-1) ^ (n - (loops (standard d) c.1).card)

/-- Coefficient of p_r in Z_d. -/
def zonal (d : Nat.Partition n) (r : Multiset ℕ) : ℚ :=
  ∑ c ∈ admissible d, if kind c = r then signOf c else 0

def z (r : Multiset ℕ) : ℚ :=
  ∏ i ∈ r.toFinset, (i : ℚ) ^ r.count i * (r.count i).factorial

def psNorm (α : ℚ) (r : Multiset ℕ) := z r * α ^ r.card

def scale (v : Nat.Partition k) : ℚ :=
  (k.factorial : ℚ) * 2 ^ (k - v.parts.card) / z v.parts

/-- Pair Z_inner times an arbitrary degree-k power-sum expansion f with
Z_outer. Multiplication of power sums concatenates their indices. -/
def productPair (α : ℚ) (outer : Nat.Partition (m+k))
    (inner : Nat.Partition m) (f : Nat.Partition k → ℚ) : ℚ :=
  ∑ a ∈ admissible inner, ∑ v : Nat.Partition k,
    signOf a * f v * zonal outer (kind a + v.parts) * psNorm α (kind a + v.parts)

/-- The adjoint identity with the proposed spherical coefficients w. -/
def IsSkew (α : ℚ) (outer : Nat.Partition (m+k))
    (inner : Nat.Partition m) (w : Nat.Partition k → ℚ) : Prop :=
  ∀ f : Nat.Partition k → ℚ, productPair α outer inner f =
    ∑ v : Nat.Partition k, f v * (scale v * w v) * psNorm α v.parts

/-- Enumerate two admissible configurations. Keep exactly those for which
deleting the inner loops from the outer loop multiset leaves v. -/
def recipe (α : ℚ) (outer : Nat.Partition (m+k))
    (inner : Nat.Partition m) (v : Nat.Partition k) : ℚ :=
  (∑ a ∈ admissible inner, ∑ b ∈ admissible outer,
    if kind b = kind a + v.parts then
      signOf a * signOf b * z (kind b) * α ^ (kind a).card
    else 0) / ((k.factorial : ℚ) * 2 ^ (k - v.parts.card))

theorem main : ∀ (α : ℚ), α ≠ 0 → ∀ (m k : ℕ)
    (outer : Nat.Partition (m+k)) (inner : Nat.Partition m)
    (w : Nat.Partition k → ℚ),
    IsSkew α outer inner w ↔ w = recipe α outer inner := by sorry

end OMA.S_mo_232631_c2

-- corrects: mo-195456
import Mathlib

/-!
Bruhat decomposition of G/Q, MathOverflow 195456.
The author specifies SL in the comment on question 2. We use the partial
flag model, so the columns of a representative give successive subspaces.
The Weyl indices are minimal right coset representatives, not the Levi group.
-/

namespace OMA.S_mo_195456_c2

section Roots
variable {G R : Type} [Group G]

abbrev RootMaps (G R : Type) [Group G] := R → Multiplicative ℂ →* G

def word (u : RootMaps G R) (l : List R) (z : R → ℂ) : G :=
  (l.map fun r => u r (Multiplicative.ofAdd (z r))).prod

/-- Structural input for complex semisimple G. We use the ordered root
subgroup theorem for the unipotent radical of B, conjugation by a Weyl
lift, and the opposite unipotent radical N of Q. No cell factorization
is assumed. The argument works for any group with these data. -/
structure RootData (u : RootMaps G R) (B T Q N : Subgroup G) (w : G) where
  positives : List R
  nodup : positives.Nodup
  positive : R → Bool
  positive_iff : ∀ r, positive r = true ↔ r ∈ positives
  levi : R → Bool
  invAct : Equiv.Perm R
  t_le : T ≤ B
  b_le : B ≤ Q
  inside : ∀ r ∈ positives, (u r).range ≤ B
  factor : ∀ l, l.Perm positives → ∀ b ∈ B, ∃ z t, t ∈ T ∧ b = word u l z * t
  unique : ∀ l, l.Sublist positives → ∀ z y, word u l z = word u l y → ∀ r ∈ l, z r = y r
  transport : ∀ r x, w⁻¹ * u r x * w ∈ (u (invAct r)).range
  torus : ∀ t ∈ T, w⁻¹ * t * w ∈ T
  parabolic : ∀ r, (u r).range ≤ Q ↔ (positive r || levi r) = true
  opposite : ∀ r, (positive r || levi r) = false → (u r).range ≤ N
  disjoint : Disjoint N Q

variable {u : RootMaps G R} {B T Q N : Subgroup G} {w : G}

def surviving (c : RootData u B T Q N w) : List R :=
  c.positives.filter fun r => !(c.positive (c.invAct r) || c.levi (c.invAct r))

def cell (B Q : Subgroup G) (w : G) : Set (G ⧸ Q) :=
  {x | ∃ b ∈ B, (QuotientGroup.mk (b * w) : G ⧸ Q) = x}
end Roots

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
abbrev Vec (n : ℕ) := Fin n → ℂ
abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)
abbrev Flags (n : ℕ) := ℕ → Submodule ℂ (Vec n)

variable {n : ℕ}

/-- Equal block labels correspond to the same step of the partial flag. -/
def flag (b : Fin n → ℕ) (p : Perm n) (A : Mat n) : Flags n :=
  fun k => Submodule.span ℂ (Set.range fun j : {j // b j ≤ k} => A.col (p j.val))

/-- Borel orbit of the coordinate flag indexed by p, in the SL flag model.
The determinant condition is imposed on the acting matrix. -/
def orbit (upper : Bool) (b : Fin n → ℕ) (p : Perm n) : Set (Flags n) :=
  {F | ∃ A : Mat n, A.det = 1 ∧
    (if upper then A.IsUpperTriangular else A.IsLowerTriangular) ∧ flag b p A = F}

def minimalRep (b : Fin n → ℕ) (p : Perm n) : Prop :=
  ∀ i j, i < j → b i = b j → p i < p j

/-- Strict Bruhat order by the northwest ranks of permutation matrices. -/
def bruhatLT (v w : Perm n) : Prop :=
  v ≠ w ∧ ∀ i j : Fin n,
    (Finset.univ.filter fun k => k ≤ j ∧ w k ≤ i).card ≤
    (Finset.univ.filter fun k => k ≤ j ∧ v k ≤ i).card

/-- Row i restricted to the column space P. -/
def coord (P : Submodule ℂ (Vec n)) (i : Fin n) : Module.Dual ℂ P :=
  (LinearMap.proj i).comp P.subtype

/-- Row r increases rank when the rows of a spanning matrix for P are
read from the top. This tests only linear dependence on earlier rows. -/
def jump (P : Submodule ℂ (Vec n)) (r : Fin n) : Prop :=
  coord P r ∉ Submodule.span ℂ (coord P '' Set.Iio r)

/-- Put column w(j) of U in position j, correcting the first column
by the permutation sign so the representative lies in SL. -/
def signedRep (w : Perm n) (U : Mat n) : Mat n :=
  Matrix.of fun i j =>
    (if j.val = 0 then ((Equiv.Perm.sign w : ℤ) : ℂ) else 1) * U i (w j)

def blocks6 (j : Fin 6) : ℕ := if j.val < 2 then 0 else 1

def s (i : Fin 5) : Perm 6 := Equiv.swap i.castSucc i.succ

def w6 : Perm 6 := s 1 * s 0 * s 4 * s 3 * s 2 * s 1
def v6 : Perm 6 := s 2 * s 1

/-- The displayed 6 by 2 matrix is given by its two columns. -/
def plane6 (a b c d : ℂ) : Flags 6 := fun k =>
  if k = 0 then Submodule.span ℂ ({![a,b,1,0,0,0], ![0,0,0,1,c,d]} : Set (Vec 6))
  else ⊤

/-- A determinant-one completion giving an actual SL₆ representative. -/
def rep6 (a b c d : ℂ) : Mat 6 :=
  !![a, 0, 1, 0, 0, 0;
     b, 0, 0, 1, 0, 0;
     1, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0;
     0, c, 0, 0, 1, 0;
     0, d, 0, 0, 0, 1]

theorem main :
    (∀ {G R : Type} [Group G] (u : RootMaps G R) (B T Q N : Subgroup G) (w : G)
      (c : RootData u B T Q N w),
      Set.BijOn (fun z => (QuotientGroup.mk (word u (surviving c) z * w) : G ⧸ Q))
        {z | ∀ r, r ∉ surviving c → z r = 0} (cell B Q w)) ∧
    (∀ {m : ℕ} (b : Fin m → ℕ) (v w : Perm m), Monotone b →
      minimalRep b v → minimalRep b w → bruhatLT v w →
      (∀ U : Mat m, U.IsUpperTriangular → (∀ i, U i i = 1) → (signedRep w U).det = 1) ∧
      orbit true b w ∩ orbit false b v =
        {F | ∃ U : Mat m, U.IsUpperTriangular ∧ (∀ i, U i i = 1) ∧
          (∀ j, jump (flag b w U (b j)) (v j)) ∧ flag b 1 (signedRep w U) = F}) ∧
    (minimalRep blocks6 v6 ∧ minimalRep blocks6 w6 ∧ bruhatLT v6 w6 ∧
      orbit true blocks6 w6 ∩ orbit false blocks6 v6 =
        {F | ∃ a b c d : ℂ, a ≠ 0 ∧ d ≠ 0 ∧ plane6 a b c d = F} ∧
      ∀ a b c d, (rep6 a b c d).det = 1 ∧
        flag blocks6 1 (rep6 a b c d) = plane6 a b c d) := by sorry

end OMA.S_mo_195456_c2

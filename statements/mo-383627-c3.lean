-- corrects: mo-383627-c2
import Mathlib

/-!
Source: https://mathoverflow.net/questions/383627

In a hyperbolic basis of the four-dimensional Hermitian space, the absolute roots
are the off-diagonal positions of A₃. Restriction to the split torus
with diagonal entries (s, t, t⁻¹, s⁻¹) gives the eight weights of C₂.
The diagram involution sends (i,j) to (rev j, rev i).
A fixed position has one binary parameter; a two-position orbit has one field
parameter, with its square in the other position. The four long root groups are
the four coordinate transvection groups. The short root groups have order four
and contain none of the transvections.

Relative to the coordinate flag, the transvections form four orbits of the
upper triangular isometry group. Each orbit is represented by a coordinate
long root, and its distinct elements are parametrized by the indicated ordered
product of positive root groups in the inversion set of the minimal Weyl
representative for that orbit. The orbit size is the product of their orders.
This gives 1 + 4 + 4·2 + 4·4·2 = 45.
The coordinates and transvection parametrization are from mo-383627-c2.
-/
namespace OMA.S_mo_383627_c3

abbrev V (F : Type) := F × F × F × F
variable {F : Type} [Field F]

def h (x y : V F) : F :=
  x.1*y.2.2.2^2 + x.2.1*y.2.2.1^2 + x.2.2.1*y.2.1^2 + x.2.2.2*y.1^2

def T (v x : V F) : V F := x + h x v • v

def A (a : F) (x : V F) : V F :=
  (x.1+a*x.2.1, x.2.1, x.2.2.1+a^2*x.2.2.2, x.2.2.2)
def B (a : F) (x : V F) : V F :=
  (x.1+a*x.2.2.1, x.2.1+a^2*x.2.2.2, x.2.2.1, x.2.2.2)

def bit (b : Bool) : F := if b then 1 else 0

def C (b : Bool) (x : V F) : V F :=
  (x.1+bit b*x.2.2.2, x.2.1, x.2.2.1, x.2.2.2)
def D (b : Bool) (x : V F) : V F :=
  (x.1, x.2.1+bit b*x.2.2.1, x.2.2.1, x.2.2.2)

abbrev Cells (F : Type) := Unit ⊕ F ⊕ (F × Bool) ⊕ (F × F × Bool)

def seed : Cells F → V F
  | .inl _ => (1,0,0,0)
  | .inr (.inl _) => (0,1,0,0)
  | .inr (.inr (.inl _)) => (0,0,1,0)
  | .inr (.inr (.inr _)) => (0,0,0,1)

def move : Cells F → V F → V F
  | .inl _ => id
  | .inr (.inl a) => A a
  | .inr (.inr (.inl (a,b))) => B a ∘ D b
  | .inr (.inr (.inr (a,c,b))) => A (a^2) ∘ B (c^2) ∘ C b

def generator (p : Cells F) := T (move p (seed p))

def coord (x : V F) (i : Fin 4) : F := ![x.1, x.2.1, x.2.2.1, x.2.2.2] i

def basis (i : Fin 4) : V F :=
  ![(1,0,0,0), (0,1,0,0), (0,0,1,0), (0,0,0,1)] i

def weight (i : Fin 4) : ℤ × ℤ := ![(1,0), (0,1), (0,-1), (-1,0)] i

def relative (i j : Fin 4) : ℤ × ℤ := weight i - weight j

def longs : Finset (ℤ × ℤ) := {(2,0), (0,2), (0,-2), (-2,0)}

def shorts : Finset (ℤ × ℤ) := {(1,-1), (1,1), (-1,-1), (-1,1)}

def absoluteElement (i j : Fin 4) (a : F) (x : V F) : V F :=
  x + (a * coord x j) • basis i

def rootElement (i j : Fin 4) (a : F) : V F → V F :=
  if j = Fin.rev i then absoluteElement i j a
  else absoluteElement (Fin.rev j) (Fin.rev i) (a^2) ∘ absoluteElement i j a

def rootGroup (F : Type) [Field F] (r : ℤ × ℤ) : Set (V F → V F) :=
  {f | ∃ i j : Fin 4, i ≠ j ∧ relative i j = r ∧
    ∃ a : F, (j = Fin.rev i → a^2 = a) ∧ f = rootElement i j a}

structure Isometry (f : V F → V F) : Prop where
  iso : ∀ x y, h (f x) (f y) = h x y
  lin : ∀ (x y : V F) (s : F), f (x + s • y) = f x + s • f y
  bij : Function.Bijective f

def pivotAt (x : V F) (i : Fin 4) : Prop :=
  coord x i ≠ 0 ∧ ∀ j, i < j → coord x j = 0

/-- The stabilizer of the flag spanned by the successive prefixes of the basis. -/
def FlagIsometry (f : V F → V F) : Prop :=
  Isometry f ∧ ∀ x i, pivotAt x i ↔ pivotAt (f x) i

def cell (p : Cells F) : Fin 4 :=
  match p with
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr (.inl _)) => 2
  | .inr (.inr (.inr _)) => 3

def orbit (F : Type) [Field F] (i : Fin 4) : Set (V F → V F) :=
  {g | ∃ f, FlagIsometry f ∧ f ∘ T (basis i) = g ∘ f}

/-- The signed permutation representatives modulo the stabilizer of the first weight. -/
def weylRep (i : Fin 4) : Equiv.Perm (Fin 4) :=
  let s := (Equiv.swap (0 : Fin 4) 1).trans (Equiv.swap 2 3)
  let t := Equiv.swap (1 : Fin 4) 2
  ![Equiv.refl _, s, s.trans t, (s.trans t).trans s] i

def positiveLifts : Finset (Fin 4 × Fin 4) := {(0,1), (0,2), (0,3), (1,2)}

def inversions (i : Fin 4) : Finset (Fin 4 × Fin 4) :=
  positiveLifts.filter (fun p => (weylRep i).symm p.2 < (weylRep i).symm p.1)

def wordRoots (i : Fin 4) : List (Fin 4 × Fin 4) :=
  ![[], [(0,1)], [(0,2), (1,2)], [(0,1), (0,2), (0,3)]] i

def rootWord (i : Fin 4) (a : Fin 4 × Fin 4 → F) : V F → V F :=
  ((wordRoots i).map (fun p => rootElement p.1 p.2 (a p))).foldr (· ∘ ·) id

theorem main :
    (∀ r : ℤ × ℤ, r ∈ longs ∪ shorts ↔
      ∃ i j : Fin 4, i ≠ j ∧ relative i j = r) ∧
    (∀ i j k l : Fin 4, i ≠ j → k ≠ l →
      (relative i j = relative k l ↔
        (i,j) = (k,l) ∨ (Fin.rev j, Fin.rev i) = (k,l))) ∧
    (∀ i j : Fin 4, i ≠ j → (relative i j ∈ longs ↔ j = Fin.rev i)) ∧
    (∀ i : Fin 4, weylRep i 0 = i ∧
      (∀ j, weylRep i (Fin.rev j) = Fin.rev (weylRep i j)) ∧
      weylRep i 1 < weylRep i 2 ∧ inversions i = (wordRoots i).toFinset) ∧
    ∀ (F : Type) [Field F] [Fintype F], Fintype.card F = 4 →
      (∀ i j : Fin 4, i ≠ j →
        (rootGroup F (relative i j) =
          rootElement i j '' {a : F | j = Fin.rev i → a^2 = a}) ∧
        Function.Injective (rootElement (F := F) i j) ∧
        Isometry (rootElement (F := F) i j 0) ∧
        (∀ a, (j = Fin.rev i → a^2 = a) →
          Isometry (rootElement (F := F) i j a)) ∧
        (∀ a b : F, rootElement i j a ∘ rootElement i j b = rootElement i j (a+b)) ∧
        (rootGroup F (relative i j)).ncard = if j = Fin.rev i then 2 else 4) ∧
      (∀ i j : Fin 4, i ≠ j → j ≠ Fin.rev i →
        Disjoint (rootGroup F (relative i j)) (T '' {v : V F | v ≠ 0 ∧ h v v = 0})) ∧
      (∀ i : Fin 4,
        rootGroup F (relative i (Fin.rev i)) = {id, T (basis i)}) ∧
      (∀ a : F, A a = rootElement 0 1 a ∧ B a = rootElement 0 2 a) ∧
      (∀ b : Bool, C (F := F) b = rootElement 0 3 (bit b) ∧
        D (F := F) b = rootElement 1 2 (bit b)) ∧
      (∀ p : Cells F, seed p = basis (cell p) ∧ FlagIsometry (move p) ∧
        move p ∘ T (seed p) = generator p ∘ move p ∧
        generator p ≠ id ∧ Function.Involutive (generator p) ∧
        (∀ x y, h (generator p x) (generator p y) = h x y)) ∧
      (∀ p : Cells F, ∃ a : Fin 4 × Fin 4 → F,
        (∀ r ∈ wordRoots (cell p), r.2 = Fin.rev r.1 → (a r)^2 = a r) ∧
        move p = rootWord (cell p) a) ∧
      (∀ i : Fin 4, orbit F i = generator '' {p : Cells F | cell p = i}) ∧
      (∀ i : Fin 4,
        (orbit F i).ncard = (∏ r ∈ inversions i, (rootGroup F (relative r.1 r.2)).ncard) ∧
        (orbit F i).ncard = ![1, 4, 4*2, 4*4*2] i) ∧
      Function.Injective (generator (F := F)) ∧
      Set.range (generator (F := F)) = T '' {v : V F | v ≠ 0 ∧ h v v = 0} ∧
      (Set.range (generator (F := F))).ncard = 45 := by sorry

end OMA.S_mo_383627_c3

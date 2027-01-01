-- corrects: mo-427957
import Mathlib

/-!
MathOverflow 427957, including the edit. The Hall plane obstruction is retained
from mo-427957 (credit @Aryan-Poonacha). The orbit invariant below is a table up to permutations of
columns, independent symbol permutations in each column, and row permutations.
The distinguished point is none. Other points are (column,symbol).
A row records the intersections of a transversal with all pencil lines.
-/

namespace OMA.S_mo_427957_c2

def noThreeCollinear {P L : Type} {n : ℕ} (inc : P → L → Prop)
    (a : Fin n ↪ P) : Prop :=
  ∀ (l : L) (i j k : Fin n), i ≠ j → j ≠ k → i ≠ k →
    inc (a i) l → inc (a j) l → ¬ inc (a k) l

def failsDesargues {P L : Type} (inc : P → L → Prop) : Prop :=
  ∃ (a b : Fin 3 ↪ P) (s t c : Fin 3 ↪ L) (o : P) (d : Fin 3 ↪ P),
    (∀ i j, inc (a i) (s j) ↔ i ≠ j) ∧
    (∀ i j, inc (b i) (t j) ↔ i ≠ j) ∧
    (∀ i, o ≠ a i ∧ o ≠ b i ∧ a i ≠ b i ∧ inc o (c i) ∧
      inc (a i) (c i) ∧ inc (b i) (c i) ∧ s i ≠ t i ∧
      inc (d i) (s i) ∧ inc (d i) (t i)) ∧
    ¬ (∃ l : L, ∀ i, inc (d i) l)

variable {P L X Y W X' Y' W' : Type}

structure Chart (P L X Y W : Type) [Membership P L] where
  pt : Option (X × Y) ≃ P
  ln : X ⊕ W ≃ L
  val : X → W → Y
  center (l) : pt none ∈ ln l ↔ Sum.isLeft l = true
  ray (x y z) : pt (some (x,y)) ∈ ln (.inl z) ↔ x = z
  row (x y w) : pt (some (x,y)) ∈ ln (.inr w) ↔ y = val x w

structure Change (A : X → W → Y) (B : X' → W' → Y') where
  col : X ≃ X'
  symb : X → Y ≃ Y'
  rows : W ≃ W'
  law (x w) : symb x (A x w) = B (col x) (rows w)

def Change.act {A : X → W → Y} {B : X' → W' → Y'} (g : Change A B) :
    Option (X × Y) → Option (X' × Y')
  | none => none
  | some (x,y) => some (g.col x, g.symb x y)

/- A normalized ternary operation. Planarity (unique intersections and
interpolation) is imposed geometrically by requiring its extended table
to be a Chart of the given projective plane in the triangle assertion. -/
structure Ternary (R : Type) where
  zero : R
  one : R
  ne : zero ≠ one
  T : R → R → R → R
  zleft (m b) : T zero m b = b
  zright (x b) : T x zero b = b
  left (m) : T one m zero = m
  right (x) : T x one zero = x

variable {R S : Type}

/-- The extra column is the line at infinity. The extra symbol in the
point type (none) is the vertical ideal point. -/
def Ternary.table (A : Ternary R) : Option R → R × R → R
  | none, (m,_) => m
  | some x, (m,b) => A.T x m b

def TriangleLaw (A : Ternary R) (B : Ternary S) (e : Equiv.Perm P)
    (p : Option (Option R × R) ≃ P) (q : Option (Option S × S) ≃ P) : Prop :=
  ∃ f g h : R ≃ S, f A.zero = B.zero ∧ g A.zero = B.zero ∧ h A.zero = B.zero ∧
    (∀ x m b, h (A.T x m b) = B.T (f x) (g m) (h b)) ∧
    (∀ x y, e (p (some (some x,y))) = q (some (some (f x),h y))) ∧
    (∀ m, e (p (some (none,m))) = q (some (none,g m))) ∧ e (p none) = q none

variable [Membership P L]

/-- Complete invariant of ordered marked tuples, with any one marked
point as center. For centered ternary rings use A.val = T.table and B.val = U.table.
The change law transports the extended ternary tables, allowing the
infinity column to move. For any original quadrangles with point maps p,q
(even when the selected point is the affine origin), the induced map in
their coordinates is q.symm ∘ B.pt ∘ g.act ∘ A.pt.symm ∘ p.
The two transport clauses give both directions of this description. -/
def Classifies (A : Chart P L X Y W) (B : Chart P L X' Y' W')
    {n : ℕ} (a b : Fin n ↪ P) : Prop :=
  ((∃ (e : Equiv.Perm P) (f : Equiv.Perm L),
      (∀ (p : P) (l : L), p ∈ l ↔ e p ∈ f l) ∧ ∀ i, e (a i) = b i) ↔
    ∃ g : Change A.val B.val, ∀ i, g.act (A.pt.symm (a i)) = B.pt.symm (b i)) ∧
  (∀ g : Change A.val B.val,
    ∃ (e : Equiv.Perm P) (f : Equiv.Perm L),
      (∀ (p : P) (l : L), p ∈ l ↔ e p ∈ f l) ∧
      (∀ u, e (A.pt u) = B.pt (g.act u)) ∧
      ∀ l, f (A.ln l) = B.ln (Equiv.sumCongr g.col g.rows l)) ∧
  ∀ (e : Equiv.Perm P) (f : Equiv.Perm L),
    (∀ (p : P) (l : L), p ∈ l ↔ e p ∈ f l) → (∀ i, e (a i) = b i) →
    ∃ g : Change A.val B.val, (∀ u, e (A.pt u) = B.pt (g.act u)) ∧
      ∀ l, f (A.ln l) = B.ln (Equiv.sumCongr g.col g.rows l)

theorem main :
    (∀ n : ℕ, 1 ≤ n → n ≤ 3 →
      ¬ (∀ (P L : Type) [Membership P L] [Finite P] [Finite L]
        [Configuration.ProjectivePlane P L],
        failsDesargues (fun (p : P) (l : L) => p ∈ l) →
        ∀ a b : Fin n ↪ P, noThreeCollinear (fun (p : P) (l : L) => p ∈ l) a → noThreeCollinear (fun (p : P) (l : L) => p ∈ l) b →
          ∃ (e : Equiv.Perm P) (f : Equiv.Perm L),
            (∀ (p : P) (l : L), p ∈ l ↔ e p ∈ f l) ∧
            ∀ j, e (a j) = b j)) ∧
    ∀ (P L : Type) [Membership P L] [Finite P] [Finite L]
      [Configuration.ProjectivePlane P L],
    (∀ o : P, ∃ (R : Type) (T : Ternary R) (A : Chart P L (Option R) R (R × R)),
      A.pt none = o ∧ A.val = T.table) ∧
    (∀ (n : ℕ), 1 ≤ n → n ≤ 3 → ∀ (a b : Fin n ↪ P),
      noThreeCollinear (fun (p : P) (l : L) => p ∈ l) a →
      noThreeCollinear (fun (p : P) (l : L) => p ∈ l) b →
      ∀ (i : Fin n) (X Y W X' Y' W' : Type)
        (A : Chart P L X Y W) (B : Chart P L X' Y' W'),
        A.pt none = a i → B.pt none = b i → Classifies A B a b) ∧
    ∀ (R S : Type) (A : Ternary R) (B : Ternary S)
      (C : Chart P L (Option R) R (R × R)) (D : Chart P L (Option S) S (S × S)),
      C.val = A.table → D.val = B.table →
      ∀ e : Equiv.Perm P,
      ((∃ f : Equiv.Perm L, ∀ (p : P) (l : L), p ∈ l ↔ e p ∈ f l) ∧
        e (C.pt none) = D.pt none ∧
        e (C.pt (some (none,A.zero))) = D.pt (some (none,B.zero)) ∧
        e (C.pt (some (some A.zero,A.zero))) = D.pt (some (some B.zero,B.zero))) ↔
      TriangleLaw A B e C.pt D.pt := by sorry

end OMA.S_mo_427957_c2

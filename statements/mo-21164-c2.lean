-- corrects: mo-21164
import Mathlib

/-!
MathOverflow 21164. A string diagram calculus in finite complex matrices.
Indices run from input to output. Deterministic wires act on basis states
and extend linearly. Reversing a wire transposes its matrix. In particular
the reverse of copying enforces equality of the two incoming labels.
-/
namespace OMA.S_mo_21164_c2
noncomputable section

variable {X Y Z I A : Type}

def wire [DecidableEq Y] (f : X → Y) : Matrix X Y ℂ :=
  Matrix.of fun x y => if f x = y then 1 else 0

def parallel [Fintype I] (M : I → Matrix X Y ℂ) : Matrix (I → X) (I → Y) ℂ :=
  Matrix.of fun x y => ∏ i, M i (x i) (y i)

def beside (M N : Matrix X Y ℂ) : Matrix (X × X) (Y × Y) ℂ :=
  Matrix.of fun x y => M x.1 y.1 * N x.2 y.2

def overlap (x : A × A × A) : (A × A) × (A × A) :=
  ((x.1, x.2.1), (x.2.1, x.2.2))

abbrev PairOp (A : Type) := Matrix (A × A) (A × A) ℂ
abbrev Row (n : ℕ) (A : Type) := Fin n → A
abbrev Weight (A : Type) := A → A → A → A → ℝ

def face (W : Weight A) : PairOp A :=
  Matrix.of fun x y => (W x.1 x.2 y.2 y.1 : ℂ)

variable {m n : ℕ}

def edges [NeZero n] (x : Row n A) : Fin n → A × A :=
  fun j => (x j, x (j + 1))

/-- Route the second copy of each spin to the face on its left. -/
def route [NeZero n] (x : Fin n → A × A) : Fin n → A × A :=
  fun j => ((x j).1, (x (j + 1)).2)

def strip [NeZero n] [Fintype A] [DecidableEq A] (W : Fin n → Weight A) :
    Matrix (Row n A) (Row n A) ℂ :=
  wire (edges (n := n) (A := A)) * parallel (fun j => face (W j)) * (wire (edges (n := n) (A := A))).transpose

/-- Ordered vertical composition of a nonempty stack. -/
def stack [Fintype X] : (k : ℕ) → (Fin (k+1) → Matrix X X ℂ) → Matrix X X ℂ
  | 0, M => M 0
  | k+1, M => M 0 * stack k (fun i => M i.succ)

/-- Shift the rows up, inserting the initial row at the bottom seam. -/
def rotate (s : Fin (m+1) → X) : Fin (m+1) → X :=
  Fin.snoc (α := fun _ => X) (Fin.tail s) (s 0)

/-- The wiring and tensor composition laws, the split-copy law, the local
horizontal gluing rule, and evaluation on an inhomogeneous periodic lattice.
The last sum uses independent spins at every site, in clockwise face order. -/
theorem main :
    (∀ (X Y Z : Type) [Fintype Y] [DecidableEq Y] [DecidableEq Z]
      (f : X → Y) (g : Y → Z), wire f * wire g = wire (g ∘ f)) ∧
    (∀ (I X Y Z : Type) [Fintype I] [DecidableEq I] [Fintype Y]
      (M : I → Matrix X Y ℂ) (N : I → Matrix Y Z ℂ),
      parallel M * parallel N = parallel (fun i => M i * N i)) ∧
    ∀ (A : Type) [Fintype A] [DecidableEq A],
    (let D := wire (fun a : A => (a,a))
     D * D.transpose = 1) ∧
    (∀ (M N : PairOp A) (a b c d e f : A),
      (wire (overlap (A := A)) * beside M N * (wire (overlap (A := A))).transpose) (a,b,c) (d,e,f) =
        M (a,b) (d,e) * N (b,c) (e,f)) ∧
    ∀ (n : ℕ) [NeZero n],
    Function.Bijective (route (n := n) (A := A)) ∧
    wire (edges (n := n) (A := A)) =
      parallel (fun _ : Fin n => wire (fun a : A => (a,a))) *
        wire (route (n := n) (A := A)) ∧
    (∀ (W : Fin n → Weight A) (u v : Row n A),
      strip W u v = ∏ j, (W j (u j) (u (j+1)) (v (j+1)) (v j) : ℂ)) ∧
    ∀ (m : ℕ) (W : Fin (m+1) → Fin n → Weight A),
      (stack m (fun i => strip (W i))).trace =
        ∑ s : Fin (m+1) → Row n A, ∏ i, ∏ j,
          (W i j (s i j) (s i (j+1)) (rotate s i (j+1)) (rotate s i j) : ℂ) := by sorry

end
end OMA.S_mo_21164_c2

-- corrects: mo-332434
import Mathlib

/-!
https://mathoverflow.net/questions/332434
Use an alphabet of size q+1 with a distinguished blank. The rows are
nonadaptive coin weighings. Each row gives one query per nonblank letter.
At depth k the binary construction uses 2^(k+1) landmarks for k*2^k+1
coordinates, hence has leading constant 2 in units of d/log₂ d.
Blocks can be concatenated and excess columns deleted.
-/
namespace OMA.S_mo_332434_c2

structure Tests where
  rows : ℕ
  cols : ℕ
  bit : Fin rows → Fin cols → Bool

def seed : Tests := ⟨1, 1, fun _ _ => true⟩

def splitFin {a b : ℕ} : Fin (a+b) → Fin a ⊕ Fin b :=
  finSumFinEquiv.symm

def splitThree {a b c : ℕ} (i : Fin (a+(b+c))) : Fin a ⊕ (Fin b ⊕ Fin c) :=
  Sum.map id splitFin (splitFin i)

def grow (t : Tests) : Tests :=
  ⟨1 + (t.rows + t.rows), t.cols + (t.cols + t.rows), fun i j =>
    match splitThree i, splitThree j with
    | .inl _, .inr (.inl _) => true
    | .inl _, _ => false
    | .inr (.inl r), .inl c => t.bit r c
    | .inr (.inl r), .inr (.inl c) => t.bit r c
    | .inr (.inl r), .inr (.inr c) => decide (c = r)
    | .inr (.inr r), .inl c => t.bit r c
    | .inr (.inr r), .inr (.inl c) => !(t.bit r c)
    | .inr (.inr _), .inr (.inr _) => false⟩

def block : ℕ → Tests
  | 0 => seed
  | k+1 => grow (block k)

def join (s t : Tests) : Tests :=
  ⟨s.rows + t.rows, s.cols + t.cols, fun i j =>
    match splitFin i, splitFin j with
    | .inl r, .inl c => s.bit r c
    | .inr r, .inr c => t.bit r c
    | _, _ => false⟩

abbrev Word (d q : ℕ) := Fin d → Option (Fin q)

def landmark (t : Tests) {d q : ℕ} (h : d ≤ t.cols) :
    Option (Fin t.rows × Fin q) → Word d q
  | none => fun _ => none
  | some (r,a) => fun i => if t.bit r (Fin.castLE h i) then some a else none

def distance {d q : ℕ} (x y : Word d q) : ℕ :=
  ∑ i, if x i = y i then 0 else 1

def Resolves (t : Tests) (d q : ℕ) : Prop :=
  ∃ h : d ≤ t.cols, Function.Injective (fun x : Word d q =>
    fun i => distance x (landmark t h i))

def example1000 := join (block 7) (block 5)

theorem main :
    (∀ k, (block k).cols = k * 2^k + 1 ∧ (block k).rows + 1 = 2^(k+1)) ∧
    (∀ k d q : ℕ, d ≤ k * 2^k + 1 → Resolves (block k) d q) ∧
    (∀ k l d q : ℕ, d ≤ k * 2^k + 1 + (l * 2^l + 1) →
      Resolves (join (block k) (block l)) d q) ∧
    example1000.rows + 1 = 319 ∧ (∀ q, Resolves example1000 1000 q) := by
  sorry

end OMA.S_mo_332434_c2

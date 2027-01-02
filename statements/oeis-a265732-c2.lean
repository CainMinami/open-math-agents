-- corrects: oeis-a265732
import Mathlib

/-!
OEIS A265732, Anatoly E. Voevudko, https://oeis.org/A265732
We formalize the published PARI enumeration and the displayed sequence data.
A pair records (exponent, base), in the order of the nested loops. The initial
entry 1 is represented once by (2,1). Sorting the summands in loop order
implements i ≤ j, including the diagonal. Each matching output power contributes
a separate occurrence. The displayed data stop at the first 576.
-/
namespace OMA.S_oeis_a265732_c2

abbrev Power := ℕ × ℕ
abbrev Equation := (Power × Power) × Power

def val (p : Power) : ℕ := p.2 ^ p.1

def valid (p : Power) : Prop :=
  1 ≤ p.2 ∧ 2 ≤ p.1 ∧ (p.2 = 1 → p.1 = 2)

def beforeEq (p q : Power) : Prop :=
  p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 ≤ q.2)

instance (p q : Power) : Decidable (beforeEq p q) := by
  unfold beforeEq
  infer_instance

def powers (m : ℕ) : List Power :=
  (2,1) :: (((List.range' 2 (Nat.log 2 m - 1)) ×ˢ
    (List.range' 2 (Nat.sqrt m - 1))).filter fun p => decide (val p ≤ m))

def equations (m : ℕ) : List Equation :=
  let ps := powers m
  let pairs := (ps ×ˢ ps).filter fun t =>
    decide (beforeEq t.1 t.2) && decide (val t.1 + val t.2 ≤ m)
  (pairs ×ˢ ps).filter fun t => val t.1.1 + val t.1.2 == val t.2

def terms (m : ℕ) : List ℕ :=
  ((equations m).map fun t => val t.2).insertionSort (· ≤ ·)

theorem main :
    (∀ m : ℕ, (equations m).Nodup ∧ ∀ a b c : Power,
      ((a,b),c) ∈ equations m ↔
        valid a ∧ valid b ∧ valid c ∧ beforeEq a b ∧
        val a + val b = val c ∧ val c ≤ m) ∧
    (terms 576).take 65 =
      [8,9,16,16,25,25,32,32,32,36,36,64,64,64,81,81,100,100,100,125,125,
       128,128,128,128,128,128,144,144,169,196,225,225,225,225,243,256,256,
       256,289,289,289,324,324,324,343,400,400,400,441,512,512,512,512,512,
       512,512,512,512,512,512,512,512,512,576] := by sorry

end OMA.S_oeis_a265732_c2

-- corrects: mo-445969
import Mathlib
namespace OMA.S_mo_445969_c2

abbrev C (k n : ℕ) :=
  {a : Fin k → Fin (n+1) // (∀ i, 0 < (a i).val) ∧ ∑ i, (a i).val = n}

def entry {k n : ℕ} (b : C (k+1) n) (a : C k n) : ZMod 2 :=
  ∑ i : Fin k,
    if ∀ j : Fin k, (a.val j).val =
        (if j < i then (b.val j.castSucc).val
         else if i = j then (b.val j.castSucc).val + (b.val j.succ).val
         else (b.val j.succ).val)
    then ((b.val i.castSucc).val + (b.val i.succ).val).choose (b.val i.castSucc).val
    else 0

def differential (k n : ℕ) := Matrix.mulVecLin (Matrix.of (entry (k:=k) (n:=n)))

/-!
正合成对应单项式。每行把相邻两个指数合并，按二项式系数的奇偶性计入。
两端的项只涉及零指数，与相邻代入项抵消。
从单项式基开始，逐行消去首个非零主元。每一步同时更新所有列，
最终保留的非零列即为所求的余循环基。
-/
abbrev F := ZMod 2
variable {A B : Type} [DecidableEq A]
abbrev E (A : Type) := Module.End F (A → F)
def unitVec (i : A) : A → F := Pi.single i 1

def clearRow (r : (A → F) →ₗ[F] F) (P : E A) (i : A) : E A :=
  P - (r (P (unitVec i)))⁻¹ • (r.comp P).smulRight (P (unitVec i))

def reduceRows (D : (A → F) →ₗ[F] (B → F)) (cols : List A) :
    List B → E A
  | [] => LinearMap.id
  | b :: bs =>
    let P := reduceRows D cols bs
    let r := (LinearMap.proj b).comp D
    match cols.find? (fun i => decide (r (P (unitVec i)) ≠ 0)) with
    | none => P
    | some i => clearRow r P i

def ordered (T : Type) [Fintype T] [LinearOrder T] : List T := (Finset.univ : Finset T).sort (· ≤ ·)

def indices (k n : ℕ) : List (C k n) :=
  letI : LinearOrder (C k n) := LinearOrder.lift'
    (fun a : C k n => List.ofFn a.val) (fun _ _ h => Subtype.ext (List.ofFn_injective h))
  ordered (C k n)

def columns (k n : ℕ) := reduceRows (differential k n) (indices k n) (indices (k+1) n)
def free (k n : ℕ) := Finset.univ.filter (fun i => columns k n (unitVec i) ≠ 0)
def cocycle (k n : ℕ) (i : ↥(free k n)) := columns k n (unitVec i.val)

theorem main : ∀ k n : ℕ,
    LinearIndependent F (cocycle k n) ∧
    Submodule.span F (Set.range (cocycle k n)) = LinearMap.ker (differential k n) ∧
    Module.finrank F (LinearMap.ker (differential k n)) = (free k n).card := by sorry
end OMA.S_mo_445969_c2

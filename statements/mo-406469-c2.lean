-- corrects: mo-406469
import Mathlib

/-!
Randall Munroe's marble problem, MathOverflow 406469.
Use the uniform law on completed square-lattice self-avoiding walks.
The box is centred at (n,n) in translated coordinates. No n-step walk
from the centre can leave it. The origin is unmarked.

The formula uses ordinary nearest-neighbour transfers with two fixed
masks. The transfer state needs only the time and current vertex.
Two inclusion-exclusion sums recover the joint support counts, hence
the exact mean for arbitrary positive spacing and number of marks.
-/

namespace OMA.S_mo_406469_c2

open Finset
noncomputable section

abbrev Vertex (n : ℕ) := Fin (2*n+1) × Fin (2*n+1)

def centre (n : ℕ) : Vertex n := (⟨n, by omega⟩, ⟨n, by omega⟩)

def step {n : ℕ} (t : ℕ) (p q : Vertex n) : Prop :=
  if t = 0 then q = centre n else
    Nat.dist p.1.val q.1.val + Nat.dist p.2.val q.2.val = 1

def legal {n : ℕ} : (r : ℕ) → ℕ → Vertex n → (Fin r → Vertex n) → Prop
  | 0, _, _, _ => True
  | r+1, t, p, w => step t p (w 0) ∧ legal r (t+1) (w 0) (Fin.tail w)

def marked (N t : ℕ) : Prop := 0 < t ∧ N ∣ t

open Classical in
def marks {n r : ℕ} (N t : ℕ) (w : Fin r → Vertex n) : Finset (Vertex n) :=
  (univ.filter fun i : Fin r => marked N (t+i.val)).image w

open Classical in
def walks (n : ℕ) : Finset (Fin (n+1) → Vertex n) :=
  univ.filter fun w => legal (n+1) 0 (centre n) w ∧ Function.Injective w

def onLine {n : ℕ} (a b x : Vertex n) : Prop :=
  ((b.1.val : ℤ) - a.1.val) * ((x.2.val : ℤ) - a.2.val) =
  ((b.2.val : ℤ) - a.2.val) * ((x.1.val : ℤ) - a.1.val)

open Classical in
def longest {n : ℕ} (M : Finset (Vertex n)) : ℕ :=
  if M.card ≤ 1 then M.card else
    ((M ×ˢ M).filter fun ab => ab.1 ≠ ab.2).sup fun ab =>
      (M.filter (onLine ab.1 ab.2)).card

def mean (N K : ℕ) : ℚ :=
  (∑ w ∈ walks (N*K), (longest (marks N 0 w) : ℚ)) / (walks (N*K)).card

open Classical in
/-- Ordinary walks may revisit vertices. S is available at all times,
and M is an additional restriction at marking times. -/
def transfer {n : ℕ} (N : ℕ) (S M : Finset (Vertex n)) :
    ℕ → ℕ → Vertex n → ℤ
  | 0, _, _ => 1
  | r+1, t, p => ∑ q : Vertex n,
      if step t p q ∧ q ∈ S ∧ (marked N t → q ∈ M)
      then transfer N S M r (t+1) q else 0

def coefficient {n : ℕ} (N : ℕ) (S M : Finset (Vertex n)) : ℤ :=
  ∑ A ∈ S.powerset, (-1)^A.card *
    ∑ B ∈ M.powerset, (-1)^B.card *
      transfer N (S \ A) (M \ B) (n+1) 0 (centre n)

def moment (N n : ℕ) (f : Finset (Vertex n) → ℤ) : ℤ :=
  ∑ S ∈ powersetCard (n+1) (univ : Finset (Vertex n)),
    ∑ M ∈ S.powerset, f M * coefficient N S M

theorem main :
    ∀ N K : ℕ, 0 < N → 0 < K →
      0 < moment N (N*K) (fun _ => 1) ∧
      mean N K = (moment N (N*K) (fun M => longest M) : ℚ) /
        (moment N (N*K) (fun _ => 1) : ℚ) := by sorry

end
end OMA.S_mo_406469_c2

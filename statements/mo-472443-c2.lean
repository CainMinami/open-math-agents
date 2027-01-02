-- corrects: mo-472443
import Mathlib

namespace OMA.S_mo_472443_c2

open Finset
noncomputable section
variable {G : Type} [Group G] [Fintype G] [DecidableEq G]

/-! Right steps on a finite Cayley graph. The noise is a fixed arbitrary field.
With probability q take a downhill step (ties resolved by the given policy),
otherwise pick a uniformly random generator. At q = 0 the policy is immaterial. -/

def potential (S : Finset G) (noise : G → ℝ) (x : G) : ℝ :=
  ((SimpleGraph.fromRel (fun a b : G => a⁻¹ * b ∈ S)).dist 1 x : ℝ) + noise x

def step (S : Finset G) (q : ℝ) (d : G → G) (x : G) (v : G → ℝ) : ℝ :=
  (1 - q) * (∑ s ∈ S, v (x * s)) / S.card + q * v (x * d x)

def reach (S : Finset G) (q : ℝ) (d : G → G) (A : Finset G) : ℕ → G → ℝ
  | 0, x => if x ∈ A then 1 else 0
  | k+1, x => if x ∈ A then 1 else step S q d x (reach S q d A k)

def hit (S : Finset G) (q : ℝ) (d : G → G) (k : ℕ) (A : Finset G) : ℝ :=
  (∑ x : G, reach S q d A k x) / Fintype.card G

/-! Search with n additional posts to assign. After solving the inclusion branch,
discard the exclusion branch if no remaining single-site gain, multiplied by
the budget, can close the gap. The test only uses one-site extensions of A. -/

def search (f : Finset G → ℝ) : List G → Finset G → ℕ → Finset G
  | [], A, _ => A
  | _ :: _, A, 0 => A
  | x :: xs, A, n+1 =>
    let I := search f xs (insert x A) n
    if xs.length < n+1 ∨
        (∀ y ∈ xs.toFinset, f A + ((n : ℝ) + 1) * (f (insert y A) - f A) ≤ f I)
    then I
    else
      let E := search f xs A (n+1)
      if f I ≤ f E then E else I

def anchored (f : Finset G → ℝ) : ℕ → Finset G
  | 0 => ∅
  | n+1 => search f (univ.erase 1).toList {1} n

def optimal (f : Finset G → ℝ) (N : ℕ) (B : Finset G) : Prop :=
  B.card = N ∧ ∀ T : Finset G, T.card = N → f T ≤ f B

def downhill (S : Finset G) (noise : G → ℝ) (d : G → G) : Prop :=
  ∀ x, d x ∈ S ∧ ∀ s ∈ S,
    potential S noise (x * d x) ≤ potential S noise (x * s)

theorem main : ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G]
    (S : Finset G), S.Nonempty → Subgroup.closure (↑S : Set G) = ⊤ →
    ∀ k N : ℕ, N ≤ Fintype.card G →
    (let f := hit S 0 (fun _ => 1) k
     optimal f N (anchored f N) ∧ (0 < N → 1 ∈ anchored f N)) ∧
    ∀ (noise : G → ℝ) (q : ℝ), q ∈ Set.Icc (0 : ℝ) 1 →
    (∃ d, downhill S noise d) ∧
    ∀ d : G → G, downhill S noise d →
    let f := hit S q d k
    optimal f N (search f univ.toList ∅ N) := by sorry

end
end OMA.S_mo_472443_c2

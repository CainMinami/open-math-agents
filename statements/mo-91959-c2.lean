-- corrects: mo-91959
import Mathlib

/-!
MathOverflow 91959, https://mathoverflow.net/questions/91959
按值从小到大依次确定位置。S 为未填位置，C 为仍可行的带方向候选。
每次选择 p 后，要求在候选的指定方向上没有尚未填入的位置排在 p 前面。
终点先忘掉方向，仅保留唯一的位置集。各分支取并以免重复计数。
-/
namespace OMA.S_mo_91959_c2
open Finset
variable {N : ℕ}

abbrev Candidate (N : ℕ) := Finset (Fin N) × Bool

def before (c : Candidate N) (x y : Fin N) : Prop :=
  x ∈ c.1 ∧ y ∈ c.1 ∧ (if c.2 then x < y else y < x)

instance (c : Candidate N) (x y : Fin N) : Decidable (before c x y) := by
  unfold before
  infer_instance

def step (S : Finset (Fin N)) (C : Finset (Candidate N)) (p : Fin N) :=
  C.filter fun c => ∀ x ∈ S, ¬ before c x p

def singletonsOnly (A : Finset (Finset (Fin N))) :=
  if A.card = 1 then A else ∅

def collect : ℕ → Finset (Fin N) → Finset (Candidate N) → Finset (Finset (Fin N))
  | 0, _, C => singletonsOnly (C.image Prod.fst)
  | k+1, S, C => S.biUnion fun p => collect k (S.erase p) (step S C p)

def initial (N k : ℕ) : Finset (Candidate N) :=
  (powersetCard k univ) ×ˢ univ

def monoAt (s : Equiv.Perm (Fin N)) (E : Finset (Fin N)) : Prop :=
  StrictMonoOn s (↑E : Set (Fin N)) ∨ StrictAntiOn s (↑E : Set (Fin N))

noncomputable def supports (N k : ℕ) : Finset (Finset (Fin N)) := by
  classical
  exact (powersetCard k univ).filter fun E =>
    ∃ s : Equiv.Perm (Fin N), monoAt s E ∧
      ∀ F : Finset (Fin N), F.card = k → monoAt s F → F = E

theorem main : ∀ n : ℕ, (supports (n^2+1) (n+1)).card =
    (collect (n^2+1) univ (initial (n^2+1) (n+1))).card := by sorry
end OMA.S_mo_91959_c2

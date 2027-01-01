import OMAReductions.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H3_R2_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1
import Mathlib

-- Credit: @drdedge, using the polarized model of @William7743 and the tests of @Zihanbubu.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/421727
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0c9684a485de11f5eaa666c31751cb2f7b77380f/proofs/wp-hodge-conjecture.R3.H2.R1.H3.R2.H1.R1.H2.R1.H4.lean
/-!
# Remove the middle parts of complete supported strings

On supported homology let L denote hyperplane cap. For each i from 0
through k take L^(i+1) of the primitive part of dimension k+1+i.
Their sum S in dimension k includes at least the hyperplane direction.
H1 supplies numerical detection on this entire sum. Its proof uses
primitive polarization at the last nonzero cut of the given class.
H2 asks to realize linear forms on the remaining quotient by
supported tests. Those forms vanish on S by construction. No primitive lift outside S is assumed.
-/

namespace OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H3_R2_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1
open OMA.S_wp_hodge_conjecture Set Module Submodule
open Finsupp (single)

def H1 : Prop :=
  ∀ n k, 0 < k → ∀ X, SmoothProj n (2*k+1) X →
  let B := fun j => span ℚ {c : Chain (2*j) (HSpace n) |
    ∃ b, ChainIn X b ∧ boundary (2*j) b = c}
  let A := fun j => B j ⊔ span ℚ {c : Chain (2*j) (HSpace n) |
    ∃ Z ⊆ X, SmallSupport n j Z ∧ ChainIn Z c ∧ IsCycle c}
  let V := fun j => (A j).map (B j).mkQ
  let G := ∀ j, ↥(V j)
  let I := fun j => LinearMap.single ℚ (fun j => ↥(V j)) j
  let D := fun j => LinearMap.range (I j)
  let Q := fun j (c : ↥(A j)) => (⟨(B j).mkQ c.val,c.val,c.property,rfl⟩ : ↥(V j))
  let face := fun (a b : ℕ) (v : ℕ → ℕ) (h : ∀ i : Fin (a+1), v i < b+1) =>
    (⟨stdSimplex.map (fun i : Fin (a+1) => (⟨v i,h i⟩ : Fin (b+1))),
      stdSimplex.continuous_map _⟩ : C(BarySimplex a,BarySimplex b))
  let M := fun a b c (_ : a+b=c) (u : Dual ℚ (Chain (2*a) (HSpace n))) =>
    Finsupp.linearCombination ℚ (fun s : Simplex (2*c) (HSpace n) =>
      let v := fun j d h => single (s.comp (face j _ d h)) (1:ℚ)
      u (v (2*a) id (by intro i; dsimp; omega)) • v (2*b) (2*a+·) (by intro i; omega))
  let act := fun (L : Module.End ℚ G) =>
    let P := {x : HSpace n | ∃ z, z ≠ 0 ∧ projPt z = x}
    (∀ v : ↥(V 0), L (I 0 v) = 0) ∧ ∃ α : Dual ℚ (Chain 2 (HSpace n)),
    (∀ b, ChainIn P b → α (boundary 2 b) = 0) ∧
    (∃ c, ChainIn P c ∧ IsCycle c ∧ α c ≠ 0) ∧
    ∀ j (c : ↥(A (j+1))), ∃ y : ↥(A j),
      y.val = M 1 j _ (by omega) α c.val ∧
      L (I (j+1) (Q (j+1) c)) = I j (Q j y)
  let S := fun (L : Module.End ℚ G) =>
    (⨆ i : Fin (k+1), ((D (k+1+i.val) ⊓ LinearMap.ker (L^(2*i.val+2)) :
      Submodule ℚ G).map (L^(i.val+1)))).comap (I k)
  let good := fun (w : Chain (2*(2*k+1)) (HSpace n))
      (u : Dual ℚ (Chain (2*k) (HSpace n))) =>
    (∀ b, ChainIn X b → u (boundary (2*k) b) = 0) ∧
    M k (k+1) _ (by omega) u w ∈ A (k+1)
  ∃ (w : Chain (2*(2*k+1)) (HSpace n)) (L : Module.End ℚ G),
    ChainIn X w ∧ IsCycle w ∧ w ∉ B (2*k+1) ∧ act L ∧
    S L ≠ ⊥ ∧
    ∀ c : ↥(A k), Q k c ∈ S L → c.val ∉ B k →
      ∃ u, good w u ∧ u c.val ≠ 0

def H2 : Prop :=
  ∀ n k, 0 < k → ∀ X, SmoothProj n (2*k+1) X →
  let B := fun j => span ℚ {c : Chain (2*j) (HSpace n) |
    ∃ b, ChainIn X b ∧ boundary (2*j) b = c}
  let A := fun j => B j ⊔ span ℚ {c : Chain (2*j) (HSpace n) |
    ∃ Z ⊆ X, SmallSupport n j Z ∧ ChainIn Z c ∧ IsCycle c}
  let V := fun j => (A j).map (B j).mkQ
  let G := ∀ j, ↥(V j)
  let I := fun j => LinearMap.single ℚ (fun j => ↥(V j)) j
  let D := fun j => LinearMap.range (I j)
  let Q := fun j (c : ↥(A j)) => (⟨(B j).mkQ c.val,c.val,c.property,rfl⟩ : ↥(V j))
  let face := fun (a b : ℕ) (v : ℕ → ℕ) (h : ∀ i : Fin (a+1), v i < b+1) =>
    (⟨stdSimplex.map (fun i : Fin (a+1) => (⟨v i,h i⟩ : Fin (b+1))),
      stdSimplex.continuous_map _⟩ : C(BarySimplex a,BarySimplex b))
  let M := fun a b c (_ : a+b=c) (u : Dual ℚ (Chain (2*a) (HSpace n))) =>
    Finsupp.linearCombination ℚ (fun s : Simplex (2*c) (HSpace n) =>
      let v := fun j d h => single (s.comp (face j _ d h)) (1:ℚ)
      u (v (2*a) id (by intro i; dsimp; omega)) • v (2*b) (2*a+·) (by intro i; omega))
  let act := fun (L : Module.End ℚ G) =>
    let P := {x : HSpace n | ∃ z, z ≠ 0 ∧ projPt z = x}
    (∀ v : ↥(V 0), L (I 0 v) = 0) ∧ ∃ α : Dual ℚ (Chain 2 (HSpace n)),
    (∀ b, ChainIn P b → α (boundary 2 b) = 0) ∧
    (∃ c, ChainIn P c ∧ IsCycle c ∧ α c ≠ 0) ∧
    ∀ j (c : ↥(A (j+1))), ∃ y : ↥(A j),
      y.val = M 1 j _ (by omega) α c.val ∧
      L (I (j+1) (Q (j+1) c)) = I j (Q j y)
  let S := fun (L : Module.End ℚ G) =>
    (⨆ i : Fin (k+1), ((D (k+1+i.val) ⊓ LinearMap.ker (L^(2*i.val+2)) :
      Submodule ℚ G).map (L^(i.val+1)))).comap (I k)
  let good := fun (w : Chain (2*(2*k+1)) (HSpace n))
      (u : Dual ℚ (Chain (2*k) (HSpace n))) =>
    (∀ b, ChainIn X b → u (boundary (2*k) b) = 0) ∧
    M k (k+1) _ (by omega) u w ∈ A (k+1)
  ∀ (w : Chain (2*(2*k+1)) (HSpace n)) (L : Module.End ℚ G),
    ChainIn X w → IsCycle w → w ∉ B (2*k+1) → act L →
    S L ≠ ⊥ →
    ∀ ℓ ∈ (S L).dualAnnihilator, ∃ u, good w u ∧
      ∀ c : ↥(A k), u c.val = ℓ (Q k c)

lemma separate {V : Type} [AddCommGroup V] [Module ℚ V]
    {S : Submodule ℚ V} {p : Prop} (_ : S ≠ ⊥) (v : V) (inside : v ∈ S → p)
    (outside : ∀ ℓ ∈ S.dualAnnihilator, ℓ v ≠ 0 → p) : p := by
  by_cases h : v ∈ S
  · exact inside h
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff] at h
  push Not at h
  obtain ⟨ℓ,hl,hv⟩ := h
  exact outside ℓ hl hv

set_option maxHeartbeats 2600000 in
theorem main : H1 → H2 → OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H3_R2_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1.H2 := by
  intro a b
  unfold OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H3_R2_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1.H2
  intro B C face M n k hk X sx
  obtain ⟨w,L,iw,zw,nw,act,ne,det⟩ := a n k hk X sx
  have tests := b n k hk X sx w L iw zw nw act ne
  refine ⟨w,iw,zw,nw,?_⟩
  intro x hx nx
  let c : ↥(B n X k ⊔ C n X k) := ⟨x,Submodule.mem_sup_right hx⟩
  let v := (⟨(B n X k).mkQ x,x,c.property,rfl⟩ :
    ↥((B n X k ⊔ C n X k).map (B n X k).mkQ))
  apply separate ne v
  · intro ev
    obtain ⟨u,⟨cl,sm⟩,nz⟩ := det c ev nx
    exact ⟨u,cl,sm,nz⟩
  intro ℓ hl hv
  obtain ⟨u,⟨cl,sm⟩,read⟩ := tests ℓ hl
  exact ⟨u,cl,sm,(read c).trans_ne hv⟩

end OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H3_R2_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1

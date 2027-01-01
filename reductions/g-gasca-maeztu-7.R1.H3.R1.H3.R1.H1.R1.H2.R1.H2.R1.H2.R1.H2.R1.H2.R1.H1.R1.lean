import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Split Second centred H1 (78 charts) into 4 disjoint chart families
-/

namespace OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
open Finset
open scoped Classical

/-- Sparse and quadratic triple charts (5 charts: triple[1,3,5,7,10]). -/
def H1 : Prop :=
  ∀ S C : Finset ℝ, S.card=6 → C.card=6 → 0 ∉ C → (∀ x ∈ C, ∃ s ∈ S, s+x ∈ S) → ∀ L K : ℝ, L ≠ 0 → K ≠ 0 → ∀ f : ℝ → ℝ, S.image f=C → Set.InjOn f ↑S → (∀ s ∈ S, s*(f s+L)=K*f s) → ∀ a b : ℝ, a ∉ S → b ∉ S → b-a=L+C.sum id → let A := insert a S; let B := insert b S; 2 ≤ (A.filter fun t => t+L ∈ B).card → (∃ w : ℝ → ℝ, A.image w=B ∧ C ⊆ A.image fun t => w t-t) → (∀ x ∈ C, x ≠ -L ∧ 3 ≤ (A.filter fun t => t+x ∈ B).card ∧ ∃ t ∈ A, t+(x+L) ∈ B) → (∃ q ∈ (((List.range 14).filter fun i => (0x4aa : Nat).testBit i).map fun i => let d : Nat → Int × Int × Int := fun k => let v := ((0x95a95e96742143742a41641e422413434425134419 : Nat) >>> ((2*i+k)*6)) &&& 63; (Int.ofNat (v/12)-2,Int.ofNat ((v/3)%4)-1,Int.ofNat (v%3)-1); [(0,0,0),(1,0,0),(0,1,0),(0,0,1),d 0,d 1]), ∃ x y e m : ℝ, (∀ z, z ∈ S ↔ ∃ u ∈ q, m+((u.1:ℝ)*x+(u.2.1:ℝ)*y+(u.2.2:ℝ)*e)=z) ∧ ∀ a ∈ q, ∀ b ∈ q, ∀ c ∈ q, ∀ d ∈ q, ((a.1:ℝ)-b.1)*x+((a.2.1:ℝ)-b.2.1)*y+((a.2.2:ℝ)-b.2.2)*e=((c.1:ℝ)-d.1)*x+((c.2.1:ℝ)-d.2.1)*y+((c.2.2:ℝ)-d.2.2)*e → (a.1-b.1,a.2.1-b.2.1,a.2.2-b.2.2)=(c.1-d.1,c.2.1-d.2.1,c.2.2-d.2.2)) → False

/-- Kept triple charts (9 charts: triple[0,2,4,6,8,9,11,12,13]). -/
def H2 : Prop :=
  ∀ S C : Finset ℝ, S.card=6 → C.card=6 → 0 ∉ C → (∀ x ∈ C, ∃ s ∈ S, s+x ∈ S) → ∀ L K : ℝ, L ≠ 0 → K ≠ 0 → ∀ f : ℝ → ℝ, S.image f=C → Set.InjOn f ↑S → (∀ s ∈ S, s*(f s+L)=K*f s) → ∀ a b : ℝ, a ∉ S → b ∉ S → b-a=L+C.sum id → let A := insert a S; let B := insert b S; 2 ≤ (A.filter fun t => t+L ∈ B).card → (∃ w : ℝ → ℝ, A.image w=B ∧ C ⊆ A.image fun t => w t-t) → (∀ x ∈ C, x ≠ -L ∧ 3 ≤ (A.filter fun t => t+x ∈ B).card ∧ ∃ t ∈ A, t+(x+L) ∈ B) → (∃ q ∈ (((List.range 14).filter fun i => (0x3b55 : Nat).testBit i).map fun i => let d : Nat → Int × Int × Int := fun k => let v := ((0x95a95e96742143742a41641e422413434425134419 : Nat) >>> ((2*i+k)*6)) &&& 63; (Int.ofNat (v/12)-2,Int.ofNat ((v/3)%4)-1,Int.ofNat (v%3)-1); [(0,0,0),(1,0,0),(0,1,0),(0,0,1),d 0,d 1]), ∃ x y e m : ℝ, (∀ z, z ∈ S ↔ ∃ u ∈ q, m+((u.1:ℝ)*x+(u.2.1:ℝ)*y+(u.2.2:ℝ)*e)=z) ∧ ∀ a ∈ q, ∀ b ∈ q, ∀ c ∈ q, ∀ d ∈ q, ((a.1:ℝ)-b.1)*x+((a.2.1:ℝ)-b.2.1)*y+((a.2.2:ℝ)-b.2.2)*e=((c.1:ℝ)-d.1)*x+((c.2.1:ℝ)-d.2.1)*y+((c.2.2:ℝ)-d.2.2)*e → (a.1-b.1,a.2.1-b.2.1,a.2.2-b.2.2)=(c.1-d.1,c.2.1-d.2.1,c.2.2-d.2.2)) → False

/-- Five-board planar charts (11 charts: plane[0,5,8,10,14,15,19,20,22,23,34]). -/
def H3 : Prop :=
  ∀ S C : Finset ℝ, S.card=6 → C.card=6 → 0 ∉ C → (∀ x ∈ C, ∃ s ∈ S, s+x ∈ S) → ∀ L K : ℝ, L ≠ 0 → K ≠ 0 → ∀ f : ℝ → ℝ, S.image f=C → Set.InjOn f ↑S → (∀ s ∈ S, s*(f s+L)=K*f s) → ∀ a b : ℝ, a ∉ S → b ∉ S → b-a=L+C.sum id → let A := insert a S; let B := insert b S; 2 ≤ (A.filter fun t => t+L ∈ B).card → (∃ w : ℝ → ℝ, A.image w=B ∧ C ⊆ A.image fun t => w t-t) → (∀ x ∈ C, x ≠ -L ∧ 3 ≤ (A.filter fun t => t+x ∈ B).card ∧ ∃ t ∈ A, t+(x+L) ∈ B) → (∃ q ∈ (((List.range 64).filter fun i => (0x400d8c521 : Nat).testBit i).map fun i => let d : Nat → Int × Int × Int := fun k => let v := ((0x56b4eab89160c34aadaa556d57ab6b115b582adac24ab60ab59115a55aad62d56b1e2b87315c3a4ae1a5570d22b86d55c358ad8bd56e912b74c55ba7aadd2e56ea22b82b55ba54add2356e9ab06ad95ba78add2d56e5aab750d1c3a88e192470e92387151c34a8e1aaa64d1a3876d1c3940e1a3470c5a387311c35a8e1a2470cda3864d1c3488e1b5470d623872d1c3744e9c356e56ab652d59b96ad94256ca1b156d55b2748d5c3 : Nat) >>> ((3*i+k)*7)) &&& 127; (Int.ofNat (v/8)-6,Int.ofNat (v%8)-3,0); [(0,0,0),(1,0,0),(0,1,0),d 0,d 1,d 2]), ∃ x y e m : ℝ, (∀ z, z ∈ S ↔ ∃ u ∈ q, m+((u.1:ℝ)*x+(u.2.1:ℝ)*y+(u.2.2:ℝ)*e)=z) ∧ ∀ a ∈ q, ∀ b ∈ q, ∀ c ∈ q, ∀ d ∈ q, ((a.1:ℝ)-b.1)*x+((a.2.1:ℝ)-b.2.1)*y+((a.2.2:ℝ)-b.2.2)*e=((c.1:ℝ)-d.1)*x+((c.2.1:ℝ)-d.2.1)*y+((c.2.2:ℝ)-d.2.2)*e → (a.1-b.1,a.2.1-b.2.1,a.2.2-b.2.2)=(c.1-d.1,c.2.1-d.2.1,c.2.2-d.2.2)) → False

/-- Remaining 53 planar charts (closed53). -/
def H4 : Prop :=
  ∀ S C : Finset ℝ, S.card=6 → C.card=6 → 0 ∉ C → (∀ x ∈ C, ∃ s ∈ S, s+x ∈ S) → ∀ L K : ℝ, L ≠ 0 → K ≠ 0 → ∀ f : ℝ → ℝ, S.image f=C → Set.InjOn f ↑S → (∀ s ∈ S, s*(f s+L)=K*f s) → ∀ a b : ℝ, a ∉ S → b ∉ S → b-a=L+C.sum id → let A := insert a S; let B := insert b S; 2 ≤ (A.filter fun t => t+L ∈ B).card → (∃ w : ℝ → ℝ, A.image w=B ∧ C ⊆ A.image fun t => w t-t) → (∀ x ∈ C, x ≠ -L ∧ 3 ≤ (A.filter fun t => t+x ∈ B).card ∧ ∃ t ∈ A, t+(x+L) ∈ B) → (∃ q ∈ (((List.range 64).filter fun i => (0xfffffffbff273ade : Nat).testBit i).map fun i => let d : Nat → Int × Int × Int := fun k => let v := ((0x56b4eab89160c34aadaa556d57ab6b115b582adac24ab60ab59115a55aad62d56b1e2b87315c3a4ae1a5570d22b86d55c358ad8bd56e912b74c55ba7aadd2e56ea22b82b55ba54add2356e9ab06ad95ba78add2d56e5aab750d1c3a88e192470e92387151c34a8e1aaa64d1a3876d1c3940e1a3470c5a387311c35a8e1a2470cda3864d1c3488e1b5470d623872d1c3744e9c356e56ab652d59b96ad94256ca1b156d55b2748d5c3 : Nat) >>> ((3*i+k)*7)) &&& 127; (Int.ofNat (v/8)-6,Int.ofNat (v%8)-3,0); [(0,0,0),(1,0,0),(0,1,0),d 0,d 1,d 2]), ∃ x y e m : ℝ, (∀ z, z ∈ S ↔ ∃ u ∈ q, m+((u.1:ℝ)*x+(u.2.1:ℝ)*y+(u.2.2:ℝ)*e)=z) ∧ ∀ a ∈ q, ∀ b ∈ q, ∀ c ∈ q, ∀ d ∈ q, ((a.1:ℝ)-b.1)*x+((a.2.1:ℝ)-b.2.1)*y+((a.2.2:ℝ)-b.2.2)*e=((c.1:ℝ)-d.1)*x+((c.2.1:ℝ)-d.2.1)*y+((c.2.2:ℝ)-d.2.2)*e → (a.1-b.1,a.2.1-b.2.1,a.2.2-b.2.2)=(c.1-d.1,c.2.1-d.2.1,c.2.2-d.2.2)) → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4 S C ns nc nz inside L K ln kn f im inj law a b ha hb bal _A _B wide perm rich hsm
  obtain ⟨q, hq, hr⟩ := hsm
  rcases List.mem_append.mp hq with ht | hp
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ht
    have hcov : ∀ j ∈ (List.range 14), ((0x4aa : Nat).testBit j || (0x3b55 : Nat).testBit j) = true := by decide
    have hji := hcov i hi
    rcases (Bool.or_eq_true _ _).mp hji with hL | hR
    · exact h1 S C ns nc nz inside L K ln kn f im inj law a b ha hb bal wide perm rich ⟨_, List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨hi, hL⟩, rfl⟩, hr⟩
    · exact h2 S C ns nc nz inside L K ln kn f im inj law a b ha hb bal wide perm rich ⟨_, List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨hi, hR⟩, rfl⟩, hr⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
    have hcov : ∀ j ∈ (List.range 64), ((0x400d8c521 : Nat).testBit j || (0xfffffffbff273ade : Nat).testBit j) = true := by decide
    have hji := hcov i hi
    rcases (Bool.or_eq_true _ _).mp hji with hL | hR
    · exact h3 S C ns nc nz inside L K ln kn f im inj law a b ha hb bal wide perm rich ⟨_, List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨hi, hL⟩, rfl⟩, hr⟩
    · exact h4 S C ns nc nz inside L K ln kn f im inj law a b ha hb bal wide perm rich ⟨_, List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨hi, hR⟩, rfl⟩, hr⟩

end OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

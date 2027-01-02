import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Reduction of the second centred branch to the 78 small-chart cases

Every counterexample reduces to a six-element set `S` realising one of the
14 triple charts or 64 planar charts (encoded compactly as bit-packed tables
of integer coordinates in the two hypotheses below). `H1` refutes those 78
chart configurations; `H2` extracts a witness satisfying one of them from
any counterexample to the parent statement.
-/

namespace OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
open Finset
open scoped Classical

/-- No six-element configuration realising one of the 78 small charts exists. -/
def H1 : Prop :=
  ∀ S C : Finset ℝ, S.card=6 → C.card=6 → 0 ∉ C → (∀ x ∈ C, ∃ s ∈ S, s+x ∈ S) → ∀ L K : ℝ, L ≠ 0 → K ≠ 0 → ∀ f : ℝ → ℝ, S.image f=C → Set.InjOn f ↑S → (∀ s ∈ S, s*(f s+L)=K*f s) → ∀ a b : ℝ, a ∉ S → b ∉ S → b-a=L+C.sum id → let A := insert a S; let B := insert b S; 2 ≤ (A.filter fun t => t+L ∈ B).card → (∃ w : ℝ → ℝ, A.image w=B ∧ C ⊆ A.image fun t => w t-t) → (∀ x ∈ C, x ≠ -L ∧ 3 ≤ (A.filter fun t => t+x ∈ B).card ∧ ∃ t ∈ A, t+(x+L) ∈ B) → (∃ q ∈ (((List.range 14).map fun i => let d : Nat → Int × Int × Int := fun k => let v := ((0x95a95e96742143742a41641e422413434425134419 : Nat) >>> ((2*i+k)*6)) &&& 63; (Int.ofNat (v/12)-2,Int.ofNat ((v/3)%4)-1,Int.ofNat (v%3)-1); [(0,0,0),(1,0,0),(0,1,0),(0,0,1),d 0,d 1]) ++ ((List.range 64).map fun i => let d : Nat → Int × Int × Int := fun k => let v := ((0x56b4eab89160c34aadaa556d57ab6b115b582adac24ab60ab59115a55aad62d56b1e2b87315c3a4ae1a5570d22b86d55c358ad8bd56e912b74c55ba7aadd2e56ea22b82b55ba54add2356e9ab06ad95ba78add2d56e5aab750d1c3a88e192470e92387151c34a8e1aaa64d1a3876d1c3940e1a3470c5a387311c35a8e1a2470cda3864d1c3488e1b5470d623872d1c3744e9c356e56ab652d59b96ad94256ca1b156d55b2748d5c3 : Nat) >>> ((3*i+k)*7)) &&& 127; (Int.ofNat (v/8)-6,Int.ofNat (v%8)-3,0); [(0,0,0),(1,0,0),(0,1,0),d 0,d 1,d 2])), ∃ x y e m : ℝ, (∀ z, z ∈ S ↔ ∃ u ∈ q, m+((u.1:ℝ)*x+(u.2.1:ℝ)*y+(u.2.2:ℝ)*e)=z) ∧ ∀ a ∈ q, ∀ b ∈ q, ∀ c ∈ q, ∀ d ∈ q, ((a.1:ℝ)-b.1)*x+((a.2.1:ℝ)-b.2.1)*y+((a.2.2:ℝ)-b.2.2)*e=((c.1:ℝ)-d.1)*x+((c.2.1:ℝ)-d.2.1)*y+((c.2.2:ℝ)-d.2.2)*e → (a.1-b.1,a.2.1-b.2.1,a.2.2-b.2.2)=(c.1-d.1,c.2.1-d.2.1,c.2.2-d.2.2)) → False

/-- Every counterexample reduces to one of the 78 small charts. -/
def H2 : Prop :=
  ∀ A B S C : Finset ℝ, A.card=7 → B.card=7 → S.card=6 → S ⊆ A ∩ B → C.card=6 → 0 ∉ C → ∀ L K : ℝ, L ≠ 0 → K ≠ 0 → L=B.sum id-A.sum id-C.sum id → 2 ≤ (A.filter fun a => a+L ∈ B).card → (∃ w : ℝ → ℝ, A.image w=B ∧ C ⊆ A.image fun a => w a-a) → (∀ x ∈ C, x ≠ -L ∧ 3 ≤ (A.filter fun a => a+x ∈ B).card ∧ ∃ a ∈ A, a+(x+L) ∈ B) → (∀ s ∈ S, ∃ x ∈ C, s*(x+L)=K*x) → ∃ f : ℝ → ℝ, ∃ a b : ℝ, a ∉ S ∧ b ∉ S ∧ A=insert a S ∧ B=insert b S ∧ S.image f=C ∧ Set.InjOn f ↑S ∧ (∀ s ∈ S, s*(f s+L)=K*f s) ∧ (∀ x ∈ C, ∃ s ∈ S, s+x ∈ S) ∧ (∃ q ∈ (((List.range 14).map fun i => let d : Nat → Int × Int × Int := fun k => let v := ((0x95a95e96742143742a41641e422413434425134419 : Nat) >>> ((2*i+k)*6)) &&& 63; (Int.ofNat (v/12)-2,Int.ofNat ((v/3)%4)-1,Int.ofNat (v%3)-1); [(0,0,0),(1,0,0),(0,1,0),(0,0,1),d 0,d 1]) ++ ((List.range 64).map fun i => let d : Nat → Int × Int × Int := fun k => let v := ((0x56b4eab89160c34aadaa556d57ab6b115b582adac24ab60ab59115a55aad62d56b1e2b87315c3a4ae1a5570d22b86d55c358ad8bd56e912b74c55ba7aadd2e56ea22b82b55ba54add2356e9ab06ad95ba78add2d56e5aab750d1c3a88e192470e92387151c34a8e1aaa64d1a3876d1c3940e1a3470c5a387311c35a8e1a2470cda3864d1c3488e1b5470d623872d1c3744e9c356e56ab652d59b96ad94256ca1b156d55b2748d5c3 : Nat) >>> ((3*i+k)*7)) &&& 127; (Int.ofNat (v/8)-6,Int.ofNat (v%8)-3,0); [(0,0,0),(1,0,0),(0,1,0),d 0,d 1,d 2])), ∃ x y e m : ℝ, (∀ z, z ∈ S ↔ ∃ u ∈ q, m+((u.1:ℝ)*x+(u.2.1:ℝ)*y+(u.2.2:ℝ)*e)=z) ∧ ∀ a ∈ q, ∀ b ∈ q, ∀ c ∈ q, ∀ d ∈ q, ((a.1:ℝ)-b.1)*x+((a.2.1:ℝ)-b.2.1)*y+((a.2.2:ℝ)-b.2.2)*e=((c.1:ℝ)-d.1)*x+((c.2.1:ℝ)-d.2.1)*y+((c.2.2:ℝ)-d.2.2)*e → (a.1-b.1,a.2.1-b.2.1,a.2.2-b.2.2)=(c.1-d.1,c.2.1-d.2.1,c.2.2-d.2.2))

theorem main : H1 → H2 → OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 A B S C na nb ns sab nc nz L K ln kn lsum wide perm rich coh
  obtain ⟨f, a, b, ha, hb, hA, hB, him, hinj, hlaw, hin, hsm⟩ :=
    h2 A B S C na nb ns sab nc nz L K ln kn lsum wide perm rich coh
  have hbal : b - a = L + C.sum id := by
    have hsA : A.sum id = a + S.sum id := by rw [hA, sum_insert ha]; rfl
    have hsB : B.sum id = b + S.sum id := by rw [hB, sum_insert hb]; rfl
    linarith
  exact h1 S C ns nc nz hin L K ln kn f him hinj hlaw a b ha hb hbal
    (by rwa [← hA, ← hB])
    (by rwa [← hA, ← hB])
    (by rwa [← hA, ← hB]) hsm

end OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

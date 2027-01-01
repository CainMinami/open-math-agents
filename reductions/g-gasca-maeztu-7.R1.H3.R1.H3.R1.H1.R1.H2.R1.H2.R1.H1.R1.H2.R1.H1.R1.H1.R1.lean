import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-!
# Four-way maximum pairwise overlap split of Away Global (R1.H1)

Partitions any eligible 6-user family by the maximum pairwise cell overlap
m = max_{y ≠ z ∈ D} |{u ∈ A | f y u = f z u}|: m = 3 (H1, producing the
(3,1,0) cycle), m ≥ 4 (H2), m = 2 (H3), and m ≤ 1 (H4, the sparse/scalar
family covered by `W30AwayLightAll` and `W29AwayLightBoth.AwayDirect.scalar`).
-/

namespace OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
open Finset
open scoped Classical

def H1 : Prop :=
  ∀ A B C D : Finset ℝ, A.card=7 → B.card=7 → C.card=6 → D.card=6 → 0 ∉ A → 0 ∉ B → 0 ∉ C → 0 ∉ D → 1 ∉ D → ∀ f : ℝ → ℝ → ℝ, (∀ y ∈ D, A.image (f y)=B ∧ C ⊆ A.image (fun u => f y u-u) ∧ 0 ∉ A.image (fun u => f y u-u) ∧ D.erase y ⊆ A.image (fun u => f y u/u) ∧ y ∉ A.image (fun u => f y u/u)) → (∀ y ∈ D, 3 ≤ (A.filter fun u => y*u ∈ B).card) → ((∀ u ∈ A, ∀ v : ℝ, ∃ y ∈ D, f y u ≠ v) ∧ 18 ≤ (D.biUnion fun y => A.image fun u => (u,f y u)).card ∧ ∀ t : ℝ → ℝ, (∑ y ∈ D, t y)=0 → (∀ H : ℝ → ℝ, (∑ y ∈ D, t y*∑ u ∈ A, H (f y u/u))=0) → ∀ y ∈ D, t y=0) → (∃ y ∈ D, ∃ z ∈ D, y ≠ z ∧ (fun y z => (A.filter fun u => f y u = f z u).card) y z = 3) → (∀ y ∈ D, ∀ z ∈ D, y ≠ z → (fun y z => (A.filter fun u => f y u = f z u).card) y z ≤ 3) → ∃ r : Fin 6 ≃ ↥D, ∀ i j : Fin 6, (A.filter fun u => f (r i) u = f (r j) u).card = if (i.val+1)%6=j.val ∨ (j.val+1)%6=i.val then 3 else if (i.val+2)%6=j.val ∨ (j.val+2)%6=i.val then 1 else if (i.val+3)%6=j.val ∨ (j.val+3)%6=i.val then 0 else 7

def H2 : Prop :=
  ∀ A B C D : Finset ℝ, A.card=7 → B.card=7 → C.card=6 → D.card=6 → 0 ∉ A → 0 ∉ B → 0 ∉ C → 0 ∉ D → 1 ∉ D → ∀ f : ℝ → ℝ → ℝ, (∀ y ∈ D, A.image (f y)=B ∧ C ⊆ A.image (fun u => f y u-u) ∧ 0 ∉ A.image (fun u => f y u-u) ∧ D.erase y ⊆ A.image (fun u => f y u/u) ∧ y ∉ A.image (fun u => f y u/u)) → (∀ y ∈ D, 3 ≤ (A.filter fun u => y*u ∈ B).card) → ((∀ u ∈ A, ∀ v : ℝ, ∃ y ∈ D, f y u ≠ v) ∧ 18 ≤ (D.biUnion fun y => A.image fun u => (u,f y u)).card ∧ ∀ t : ℝ → ℝ, (∑ y ∈ D, t y)=0 → (∀ H : ℝ → ℝ, (∑ y ∈ D, t y*∑ u ∈ A, H (f y u/u))=0) → ∀ y ∈ D, t y=0) → (∃ y ∈ D, ∃ z ∈ D, y ≠ z ∧ 4 ≤ (fun y z => (A.filter fun u => f y u = f z u).card) y z) → False

def H3 : Prop :=
  ∀ A B C D : Finset ℝ, A.card=7 → B.card=7 → C.card=6 → D.card=6 → 0 ∉ A → 0 ∉ B → 0 ∉ C → 0 ∉ D → 1 ∉ D → ∀ f : ℝ → ℝ → ℝ, (∀ y ∈ D, A.image (f y)=B ∧ C ⊆ A.image (fun u => f y u-u) ∧ 0 ∉ A.image (fun u => f y u-u) ∧ D.erase y ⊆ A.image (fun u => f y u/u) ∧ y ∉ A.image (fun u => f y u/u)) → (∀ y ∈ D, 3 ≤ (A.filter fun u => y*u ∈ B).card) → ((∀ u ∈ A, ∀ v : ℝ, ∃ y ∈ D, f y u ≠ v) ∧ 18 ≤ (D.biUnion fun y => A.image fun u => (u,f y u)).card ∧ ∀ t : ℝ → ℝ, (∑ y ∈ D, t y)=0 → (∀ H : ℝ → ℝ, (∑ y ∈ D, t y*∑ u ∈ A, H (f y u/u))=0) → ∀ y ∈ D, t y=0) → (∃ y ∈ D, ∃ z ∈ D, y ≠ z ∧ (fun y z => (A.filter fun u => f y u = f z u).card) y z = 2) → (∀ y ∈ D, ∀ z ∈ D, y ≠ z → (fun y z => (A.filter fun u => f y u = f z u).card) y z ≤ 2) → False

def H4 : Prop :=
  ∀ A B C D : Finset ℝ, A.card=7 → B.card=7 → C.card=6 → D.card=6 → 0 ∉ A → 0 ∉ B → 0 ∉ C → 0 ∉ D → 1 ∉ D → ∀ f : ℝ → ℝ → ℝ, (∀ y ∈ D, A.image (f y)=B ∧ C ⊆ A.image (fun u => f y u-u) ∧ 0 ∉ A.image (fun u => f y u-u) ∧ D.erase y ⊆ A.image (fun u => f y u/u) ∧ y ∉ A.image (fun u => f y u/u)) → (∀ y ∈ D, 3 ≤ (A.filter fun u => y*u ∈ B).card) → ((∀ u ∈ A, ∀ v : ℝ, ∃ y ∈ D, f y u ≠ v) ∧ 18 ≤ (D.biUnion fun y => A.image fun u => (u,f y u)).card ∧ ∀ t : ℝ → ℝ, (∑ y ∈ D, t y)=0 → (∀ H : ℝ → ℝ, (∑ y ∈ D, t y*∑ u ∈ A, H (f y u/u))=0) → ∀ y ∈ D, t y=0) → (∀ y ∈ D, ∀ z ∈ D, y ≠ z → (fun y z => (A.filter fun u => f y u = f z u).card) y z ≤ 1) → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4 A B C D na nb nc nd za zb zc zd od f hf rich more
  by_cases c4 : ∃ y ∈ D, ∃ z ∈ D, y ≠ z ∧ 4 ≤ (A.filter fun u => f y u = f z u).card
  · exact (h2 A B C D na nb nc nd za zb zc zd od f hf rich more c4).elim
  have le3 : ∀ y ∈ D, ∀ z ∈ D, y ≠ z → (A.filter fun u => f y u = f z u).card ≤ 3 := by
    intro y hy z hz hne
    have hn : ¬ 4 ≤ (A.filter fun u => f y u = f z u).card := fun h => c4 ⟨y, hy, z, hz, hne, h⟩
    omega
  by_cases c3 : ∃ y ∈ D, ∃ z ∈ D, y ≠ z ∧ (A.filter fun u => f y u = f z u).card = 3
  · exact h1 A B C D na nb nc nd za zb zc zd od f hf rich more c3 le3
  have le2 : ∀ y ∈ D, ∀ z ∈ D, y ≠ z → (A.filter fun u => f y u = f z u).card ≤ 2 := by
    intro y hy z hz hne
    have hle := le3 y hy z hz hne
    have hne3 : (A.filter fun u => f y u = f z u).card ≠ 3 := fun h => c3 ⟨y, hy, z, hz, hne, h⟩
    omega
  by_cases c2 : ∃ y ∈ D, ∃ z ∈ D, y ≠ z ∧ (A.filter fun u => f y u = f z u).card = 2
  · exact (h3 A B C D na nb nc nd za zb zc zd od f hf rich more c2 le2).elim
  have le1 : ∀ y ∈ D, ∀ z ∈ D, y ≠ z → (A.filter fun u => f y u = f z u).card ≤ 1 := by
    intro y hy z hz hne
    have hle := le2 y hy z hz hne
    have hne2 : (A.filter fun u => f y u = f z u).card ≠ 2 := fun h => c2 ⟨y, hy, z, hz, hne, h⟩
    omega
  exact (h4 A B C D na nb nc nd za zb zc zd od f hf rich more le1).elim

end OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1

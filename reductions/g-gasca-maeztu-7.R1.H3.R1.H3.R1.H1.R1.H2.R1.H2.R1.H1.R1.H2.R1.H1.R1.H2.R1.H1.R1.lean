import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-!
# CI-safety split of Away Local Cycles (R2_AwayLocal.H1) by involution vs 4-cycle on edge (r 0, r 1)

Zero-definition split separating `ci ∈ {0, 1}` (P_1 is an involution, `u3Idx ∈ [0, 1074)`,
dropping `U4E`/`U4F` and 88% of `U4D`) from `ci ∈ {2, 3}` (P_1 is a 4-cycle,
`u3Idx ∈ [1074, 1936)`, dropping `U4A..C` and 12% of `U4D`).
-/

namespace OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
open Finset
open scoped Classical

def H1 : Prop :=
  ∀ A B C D : Finset ℝ, A.card=7 → B.card=7 → C.card=6 → D.card=6 → 0 ∉ A → 0 ∉ B → 0 ∉ C → 0 ∉ D → 1 ∉ D → ∀ f : ℝ → ℝ → ℝ, (∀ y ∈ D, A.image (f y)=B ∧ C ⊆ A.image (fun u => f y u-u) ∧ 0 ∉ A.image (fun u => f y u-u) ∧ D.erase y ⊆ A.image (fun u => f y u/u) ∧ y ∉ A.image (fun u => f y u/u)) → (∀ y ∈ D, 3 ≤ (A.filter fun u => y*u ∈ B).card) → ((∀ u ∈ A, ∀ v : ℝ, ∃ y ∈ D, f y u ≠ v) ∧ 18 ≤ (D.biUnion fun y => A.image fun u => (u,f y u)).card ∧ ∀ t : ℝ → ℝ, (∑ y ∈ D, t y)=0 → (∀ H : ℝ → ℝ, (∑ y ∈ D, t y*∑ u ∈ A, H (f y u/u))=0) → ∀ y ∈ D, t y=0) → (∃ r : Fin 6 ≃ ↥D, (∀ i j : Fin 6, (A.filter fun u => f (r i) u = f (r j) u).card = if (i.val+1)%6=j.val ∨ (j.val+1)%6=i.val then 3 else if (i.val+2)%6=j.val ∨ (j.val+2)%6=i.val then 1 else if (i.val+3)%6=j.val ∨ (j.val+3)%6=i.val then 0 else 7) ∧ (∀ u ∈ A, ∀ v ∈ A, f (r 1) u = f (r 0) v → f (r 1) v = f (r 0) u)) → ∃ r : Fin 6 ≃ ↥D, (∀ k : Fin 6, (A.filter fun u => f (r (k+2)) u=f (r k) u).card=1 ∧ (A.filter fun u => f (r (k+3)) u=f (r k) u).card=0) ∧ ∃ X : Fin 7 ≃ ↥A, ∃ P S : Fin 6 → Equiv.Perm (Fin 7), (∀ i, P 0 i=i ∧ S 0 i=i) ∧ (∀ k i, f (r k) (X i)=f (r 0) (X (P k i)) ∧ f (r k) (X i)-X i=f (r 0) (X (S k i))-X (S k i)) ∧ (∀ k i, P k i=i → S k i=i) ∧ (∀ k : Fin 6, ∃ a b c d : Fin 7, a≠b ∧ a≠c ∧ a≠d ∧ b≠c ∧ b≠d ∧ c≠d ∧ ∀ i, P (k+1) i=P k (if i=a then b else if i=b then a else if i=c then d else if i=d then c else i) ∧ S (k+1) i=S k (if i=a then c else if i=c then a else if i=b then d else if i=d then b else i))

def H2 : Prop :=
  ∀ A B C D : Finset ℝ, A.card=7 → B.card=7 → C.card=6 → D.card=6 → 0 ∉ A → 0 ∉ B → 0 ∉ C → 0 ∉ D → 1 ∉ D → ∀ f : ℝ → ℝ → ℝ, (∀ y ∈ D, A.image (f y)=B ∧ C ⊆ A.image (fun u => f y u-u) ∧ 0 ∉ A.image (fun u => f y u-u) ∧ D.erase y ⊆ A.image (fun u => f y u/u) ∧ y ∉ A.image (fun u => f y u/u)) → (∀ y ∈ D, 3 ≤ (A.filter fun u => y*u ∈ B).card) → ((∀ u ∈ A, ∀ v : ℝ, ∃ y ∈ D, f y u ≠ v) ∧ 18 ≤ (D.biUnion fun y => A.image fun u => (u,f y u)).card ∧ ∀ t : ℝ → ℝ, (∑ y ∈ D, t y)=0 → (∀ H : ℝ → ℝ, (∑ y ∈ D, t y*∑ u ∈ A, H (f y u/u))=0) → ∀ y ∈ D, t y=0) → (∃ r : Fin 6 ≃ ↥D, (∀ i j : Fin 6, (A.filter fun u => f (r i) u = f (r j) u).card = if (i.val+1)%6=j.val ∨ (j.val+1)%6=i.val then 3 else if (i.val+2)%6=j.val ∨ (j.val+2)%6=i.val then 1 else if (i.val+3)%6=j.val ∨ (j.val+3)%6=i.val then 0 else 7) ∧ (∃ u ∈ A, ∃ v ∈ A, f (r 1) u = f (r 0) v ∧ f (r 1) v ≠ f (r 0) u)) → ∃ r : Fin 6 ≃ ↥D, (∀ k : Fin 6, (A.filter fun u => f (r (k+2)) u=f (r k) u).card=1 ∧ (A.filter fun u => f (r (k+3)) u=f (r k) u).card=0) ∧ ∃ X : Fin 7 ≃ ↥A, ∃ P S : Fin 6 → Equiv.Perm (Fin 7), (∀ i, P 0 i=i ∧ S 0 i=i) ∧ (∀ k i, f (r k) (X i)=f (r 0) (X (P k i)) ∧ f (r k) (X i)-X i=f (r 0) (X (S k i))-X (S k i)) ∧ (∀ k i, P k i=i → S k i=i) ∧ (∀ k : Fin 6, ∃ a b c d : Fin 7, a≠b ∧ a≠c ∧ a≠d ∧ b≠c ∧ b≠d ∧ c≠d ∧ ∀ i, P (k+1) i=P k (if i=a then b else if i=b then a else if i=c then d else if i=d then c else i) ∧ S (k+1) i=S k (if i=a then c else if i=c then a else if i=b then d else if i=d then b else i))

theorem main : H1 → H2 → OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 A B C D na nb nc nd za zb zc zd od f hf rich more hc
  obtain ⟨r, hr⟩ := hc
  by_cases hinv : ∀ u ∈ A, ∀ v ∈ A, f (r 1) u = f (r 0) v → f (r 1) v = f (r 0) u
  · exact h1 A B C D na nb nc nd za zb zc zd od f hf rich more ⟨r, hr, hinv⟩
  · push_neg at hinv
    exact h2 A B C D na nb nc nd za zb zc zd od f hf rich more ⟨r, hr, hinv⟩

end OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1

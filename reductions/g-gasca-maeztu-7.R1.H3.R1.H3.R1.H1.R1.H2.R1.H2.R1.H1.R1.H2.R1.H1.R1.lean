import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-!
# Global / Local split for the Away-from-centre branch (33122121)

Matches `W30AwayFront.split_target : Global → Local → Target` with zero helper
definitions: H1 asks for a cyclic ordering of the six matchings whose pairwise
cell overlaps are 3 at distance 1, 1 at distance 2, and 0 at distance 3;
H2 derives the two incidence patterns from that cyclic ordering.
-/

namespace OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
open Finset
open scoped Classical

def H1 : Prop :=
  ∀ A B C D : Finset ℝ, A.card=7 → B.card=7 → C.card=6 → D.card=6 → 0 ∉ A → 0 ∉ B → 0 ∉ C → 0 ∉ D → 1 ∉ D → ∀ f : ℝ → ℝ → ℝ, (∀ y ∈ D, A.image (f y)=B ∧ C ⊆ A.image (fun u => f y u-u) ∧ 0 ∉ A.image (fun u => f y u-u) ∧ D.erase y ⊆ A.image (fun u => f y u/u) ∧ y ∉ A.image (fun u => f y u/u)) → (∀ y ∈ D, 3 ≤ (A.filter fun u => y*u ∈ B).card) → ((∀ u ∈ A, ∀ v : ℝ, ∃ y ∈ D, f y u ≠ v) ∧ 18 ≤ (D.biUnion fun y => A.image fun u => (u,f y u)).card ∧ ∀ t : ℝ → ℝ, (∑ y ∈ D, t y)=0 → (∀ H : ℝ → ℝ, (∑ y ∈ D, t y*∑ u ∈ A, H (f y u/u))=0) → ∀ y ∈ D, t y=0) → ∃ r : Fin 6 ≃ ↥D, ∀ i j : Fin 6, (A.filter fun u => f (r i) u = f (r j) u).card = if (i.val+1)%6=j.val ∨ (j.val+1)%6=i.val then 3 else if (i.val+2)%6=j.val ∨ (j.val+2)%6=i.val then 1 else if (i.val+3)%6=j.val ∨ (j.val+3)%6=i.val then 0 else 7

def H2 : Prop :=
  ∀ A B C D : Finset ℝ, A.card=7 → B.card=7 → C.card=6 → D.card=6 → 0 ∉ A → 0 ∉ B → 0 ∉ C → 0 ∉ D → 1 ∉ D → ∀ f : ℝ → ℝ → ℝ, (∀ y ∈ D, A.image (f y)=B ∧ C ⊆ A.image (fun u => f y u-u) ∧ 0 ∉ A.image (fun u => f y u-u) ∧ D.erase y ⊆ A.image (fun u => f y u/u) ∧ y ∉ A.image (fun u => f y u/u)) → (∀ y ∈ D, 3 ≤ (A.filter fun u => y*u ∈ B).card) → ((∀ u ∈ A, ∀ v : ℝ, ∃ y ∈ D, f y u ≠ v) ∧ 18 ≤ (D.biUnion fun y => A.image fun u => (u,f y u)).card ∧ ∀ t : ℝ → ℝ, (∑ y ∈ D, t y)=0 → (∀ H : ℝ → ℝ, (∑ y ∈ D, t y*∑ u ∈ A, H (f y u/u))=0) → ∀ y ∈ D, t y=0) → (∃ r : Fin 6 ≃ ↥D, ∀ i j : Fin 6, (A.filter fun u => f (r i) u = f (r j) u).card = if (i.val+1)%6=j.val ∨ (j.val+1)%6=i.val then 3 else if (i.val+2)%6=j.val ∨ (j.val+2)%6=i.val then 1 else if (i.val+3)%6=j.val ∨ (j.val+3)%6=i.val then 0 else 7) → ∃ b rev : Bool, let L : Fin 6 → ℕ := if b then ![68727869504,558345764864,282574488338433,35321811566608,275415828480,2199056810112] else ![2199325245696,282025269396480,9079560863760,34364981760,137506095105,18691697803266]; let M : Fin 7 → ℕ := if b then ![35253091581952,137975824512,274886295553,282024732590336,1099545313282,2207613191172,1052688] else ![17592454479872,70506720018432,141012370456704,281483600331265,67109888,2199023781890,1048592]; ∃ X Y : Fin 7 → ℝ, ∃ R : Fin 6 → ℝ, ∃ J : ℝ → Fin 7, univ.image X=A ∧ univ.image Y=B ∧ univ.image R=D ∧ Set.InjOn J ↑C ∧ (∀ i j r, Y j=R r*X i → (L r).testBit (if rev then 7*j.val+i.val else 7*i.val+j.val)=true) ∧ (∀ i j x, x ∈ C → Y j=X i+x → (M (J x)).testBit (if rev then 7*j.val+i.val else 7*i.val+j.val)=true)

theorem main : H1 → H2 → OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro g l A B C D na nb nc nd za zb zc zd od f hf rich more
  exact l A B C D na nb nc nd za zb zc zd od f hf rich more
    (g A B C D na nb nc nd za zb zc zd od f hf rich more)

end OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1

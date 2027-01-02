import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-!
# Split of Away Local (R1.H2) into finite cycle exhaustion (H1) and hex-to-target (H2)

Separates the pure-Init `AwayLocal*` 6-cycle catalogue exhaustion (`H1`,
~1.4 MiB with zero `W30Away*` dependencies) from the audited `W30AwayCircuit` +
`W30AwayGraph4` + `W30AwayStrong` hex-to-target closure (`H2`, ~0.38 MiB),
keeping every proof leaf comfortably under the 1,850 KiB cap and CI timeout.
-/

namespace OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
open Finset
open scoped Classical

def H1 : Prop :=
  ∀ A B C D : Finset ℝ, A.card=7 → B.card=7 → C.card=6 → D.card=6 → 0 ∉ A → 0 ∉ B → 0 ∉ C → 0 ∉ D → 1 ∉ D → ∀ f : ℝ → ℝ → ℝ, (∀ y ∈ D, A.image (f y)=B ∧ C ⊆ A.image (fun u => f y u-u) ∧ 0 ∉ A.image (fun u => f y u-u) ∧ D.erase y ⊆ A.image (fun u => f y u/u) ∧ y ∉ A.image (fun u => f y u/u)) → (∀ y ∈ D, 3 ≤ (A.filter fun u => y*u ∈ B).card) → ((∀ u ∈ A, ∀ v : ℝ, ∃ y ∈ D, f y u ≠ v) ∧ 18 ≤ (D.biUnion fun y => A.image fun u => (u,f y u)).card ∧ ∀ t : ℝ → ℝ, (∑ y ∈ D, t y)=0 → (∀ H : ℝ → ℝ, (∑ y ∈ D, t y*∑ u ∈ A, H (f y u/u))=0) → ∀ y ∈ D, t y=0) → (∃ r : Fin 6 ≃ ↥D, ∀ i j : Fin 6, (A.filter fun u => f (r i) u = f (r j) u).card = if (i.val+1)%6=j.val ∨ (j.val+1)%6=i.val then 3 else if (i.val+2)%6=j.val ∨ (j.val+2)%6=i.val then 1 else if (i.val+3)%6=j.val ∨ (j.val+3)%6=i.val then 0 else 7) → ∃ r : Fin 6 ≃ ↥D, (∀ k : Fin 6, (A.filter fun u => f (r (k+2)) u=f (r k) u).card=1 ∧ (A.filter fun u => f (r (k+3)) u=f (r k) u).card=0) ∧ ∃ X : Fin 7 ≃ ↥A, ∃ P S : Fin 6 → Equiv.Perm (Fin 7), (∀ i, P 0 i=i ∧ S 0 i=i) ∧ (∀ k i, f (r k) (X i)=f (r 0) (X (P k i)) ∧ f (r k) (X i)-X i=f (r 0) (X (S k i))-X (S k i)) ∧ (∀ k i, P k i=i → S k i=i) ∧ (∀ k : Fin 6, ∃ a b c d : Fin 7, a≠b ∧ a≠c ∧ a≠d ∧ b≠c ∧ b≠d ∧ c≠d ∧ ∀ i, P (k+1) i=P k (if i=a then b else if i=b then a else if i=c then d else if i=d then c else i) ∧ S (k+1) i=S k (if i=a then c else if i=c then a else if i=b then d else if i=d then b else i))

def H2 : Prop :=
  ∀ A B C D : Finset ℝ, A.card=7 → B.card=7 → C.card=6 → D.card=6 → 0 ∉ A → 0 ∉ B → 0 ∉ C → 0 ∉ D → 1 ∉ D → ∀ f : ℝ → ℝ → ℝ, (∀ y ∈ D, A.image (f y)=B ∧ C ⊆ A.image (fun u => f y u-u) ∧ 0 ∉ A.image (fun u => f y u-u) ∧ D.erase y ⊆ A.image (fun u => f y u/u) ∧ y ∉ A.image (fun u => f y u/u)) → (∀ y ∈ D, 3 ≤ (A.filter fun u => y*u ∈ B).card) → ((∀ u ∈ A, ∀ v : ℝ, ∃ y ∈ D, f y u ≠ v) ∧ 18 ≤ (D.biUnion fun y => A.image fun u => (u,f y u)).card ∧ ∀ t : ℝ → ℝ, (∑ y ∈ D, t y)=0 → (∀ H : ℝ → ℝ, (∑ y ∈ D, t y*∑ u ∈ A, H (f y u/u))=0) → ∀ y ∈ D, t y=0) → (∃ r : Fin 6 ≃ ↥D, (∀ k : Fin 6, (A.filter fun u => f (r (k+2)) u=f (r k) u).card=1 ∧ (A.filter fun u => f (r (k+3)) u=f (r k) u).card=0) ∧ ∃ X : Fin 7 ≃ ↥A, ∃ P S : Fin 6 → Equiv.Perm (Fin 7), (∀ i, P 0 i=i ∧ S 0 i=i) ∧ (∀ k i, f (r k) (X i)=f (r 0) (X (P k i)) ∧ f (r k) (X i)-X i=f (r 0) (X (S k i))-X (S k i)) ∧ (∀ k i, P k i=i → S k i=i) ∧ (∀ k : Fin 6, ∃ a b c d : Fin 7, a≠b ∧ a≠c ∧ a≠d ∧ b≠c ∧ b≠d ∧ c≠d ∧ ∀ i, P (k+1) i=P k (if i=a then b else if i=b then a else if i=c then d else if i=d then c else i) ∧ S (k+1) i=S k (if i=a then c else if i=c then a else if i=b then d else if i=d then b else i))) → ∃ b rev : Bool, let L : Fin 6 → ℕ := if b then ![68727869504,558345764864,282574488338433,35321811566608,275415828480,2199056810112] else ![2199325245696,282025269396480,9079560863760,34364981760,137506095105,18691697803266]; let M : Fin 7 → ℕ := if b then ![35253091581952,137975824512,274886295553,282024732590336,1099545313282,2207613191172,1052688] else ![17592454479872,70506720018432,141012370456704,281483600331265,67109888,2199023781890,1048592]; ∃ X Y : Fin 7 → ℝ, ∃ R : Fin 6 → ℝ, ∃ J : ℝ → Fin 7, univ.image X=A ∧ univ.image Y=B ∧ univ.image R=D ∧ Set.InjOn J ↑C ∧ (∀ i j r, Y j=R r*X i → (L r).testBit (if rev then 7*j.val+i.val else 7*i.val+j.val)=true) ∧ (∀ i j x, x ∈ C → Y j=X i+x → (M (J x)).testBit (if rev then 7*j.val+i.val else 7*i.val+j.val)=true)

theorem main : H1 → H2 → OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 A B C D na nb nc nd za zb zc zd od f hf rich more hc
  exact h2 A B C D na nb nc nd za zb zc zd od f hf rich more
    (h1 A B C D na nb nc nd za zb zc zd od f hf rich more hc)

end OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1

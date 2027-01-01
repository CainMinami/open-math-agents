import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-!
# Zero-definition 4-way split of R3_AwayLocal.H1 (ci ∈ {0, 1}, si ∈ [0, 25))

Exact mirror of `R4_AwayLocal_H2.lean`:
- `H1`: `ci = 0` (`S₁` involution), `¬Q` (`si ∈ [0, 9)`,   `384 U4`, `310 U5`) -> `R5_AwayLocal_H1_H1`
- `H2`: `ci = 0` (`S₁` involution), `Q`  (`si ∈ [9, 15)`,  `270 U4`, `294 U5`) -> `R5_AwayLocal_H1_H2`
- `H3`: `ci = 1` (`S₁` not invol.), `¬Q` (`si ∈ [15, 21)`, `274 U4`, `198 U5`) -> `H2a_1e`
- `H4`: `ci = 1` (`S₁` not invol.), `Q`  (`si ∈ [21, 25)`, `146 U4`, `160 U5`) -> `H2a_1f`
-/

namespace OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
open Finset
open scoped Classical

def H1 : Prop :=
  ∀ A B C D : Finset ℝ, A.card=7 → B.card=7 → C.card=6 → D.card=6 → 0 ∉ A → 0 ∉ B → 0 ∉ C → 0 ∉ D → 1 ∉ D → ∀ f : ℝ → ℝ → ℝ, (∀ y ∈ D, A.image (f y)=B ∧ C ⊆ A.image (fun u => f y u-u) ∧ 0 ∉ A.image (fun u => f y u-u) ∧ D.erase y ⊆ A.image (fun u => f y u/u) ∧ y ∉ A.image (fun u => f y u/u)) → (∀ y ∈ D, 3 ≤ (A.filter fun u => y*u ∈ B).card) → ((∀ u ∈ A, ∀ v : ℝ, ∃ y ∈ D, f y u ≠ v) ∧ 18 ≤ (D.biUnion fun y => A.image fun u => (u,f y u)).card ∧ ∀ t : ℝ → ℝ, (∑ y ∈ D, t y)=0 → (∀ H : ℝ → ℝ, (∑ y ∈ D, t y*∑ u ∈ A, H (f y u/u))=0) → ∀ y ∈ D, t y=0) → (∃ r : Fin 6 ≃ ↥D, (∀ i j : Fin 6, (A.filter fun u => f (r i) u = f (r j) u).card = if (i.val+1)%6=j.val ∨ (j.val+1)%6=i.val then 3 else if (i.val+2)%6=j.val ∨ (j.val+2)%6=i.val then 1 else if (i.val+3)%6=j.val ∨ (j.val+3)%6=i.val then 0 else 7) ∧ (∀ u ∈ A, ∀ v ∈ A, f (r 1) u = f (r 0) v → f (r 1) v = f (r 0) u) ∧ (∀ u ∈ A, ∀ v ∈ A, f (r 1) u - u = f (r 0) v - v → f (r 1) v - v = f (r 0) u - u) ∧ (∀ u ∈ A, ∀ v ∈ A, u ≠ v → f (r 1) u = f (r 0) u → f (r 1) v = f (r 0) v → f (r 2) u ≠ f (r 0) v)) → ∃ r : Fin 6 ≃ ↥D, (∀ k : Fin 6, (A.filter fun u => f (r (k+2)) u=f (r k) u).card=1 ∧ (A.filter fun u => f (r (k+3)) u=f (r k) u).card=0) ∧ ∃ X : Fin 7 ≃ ↥A, ∃ P S : Fin 6 → Equiv.Perm (Fin 7), (∀ i, P 0 i=i ∧ S 0 i=i) ∧ (∀ k i, f (r k) (X i)=f (r 0) (X (P k i)) ∧ f (r k) (X i)-X i=f (r 0) (X (S k i))-X (S k i)) ∧ (∀ k i, P k i=i → S k i=i) ∧ (∀ k : Fin 6, ∃ a b c d : Fin 7, a≠b ∧ a≠c ∧ a≠d ∧ b≠c ∧ b≠d ∧ c≠d ∧ ∀ i, P (k+1) i=P k (if i=a then b else if i=b then a else if i=c then d else if i=d then c else i) ∧ S (k+1) i=S k (if i=a then c else if i=c then a else if i=b then d else if i=d then b else i))

def H2 : Prop :=
  ∀ A B C D : Finset ℝ, A.card=7 → B.card=7 → C.card=6 → D.card=6 → 0 ∉ A → 0 ∉ B → 0 ∉ C → 0 ∉ D → 1 ∉ D → ∀ f : ℝ → ℝ → ℝ, (∀ y ∈ D, A.image (f y)=B ∧ C ⊆ A.image (fun u => f y u-u) ∧ 0 ∉ A.image (fun u => f y u-u) ∧ D.erase y ⊆ A.image (fun u => f y u/u) ∧ y ∉ A.image (fun u => f y u/u)) → (∀ y ∈ D, 3 ≤ (A.filter fun u => y*u ∈ B).card) → ((∀ u ∈ A, ∀ v : ℝ, ∃ y ∈ D, f y u ≠ v) ∧ 18 ≤ (D.biUnion fun y => A.image fun u => (u,f y u)).card ∧ ∀ t : ℝ → ℝ, (∑ y ∈ D, t y)=0 → (∀ H : ℝ → ℝ, (∑ y ∈ D, t y*∑ u ∈ A, H (f y u/u))=0) → ∀ y ∈ D, t y=0) → (∃ r : Fin 6 ≃ ↥D, (∀ i j : Fin 6, (A.filter fun u => f (r i) u = f (r j) u).card = if (i.val+1)%6=j.val ∨ (j.val+1)%6=i.val then 3 else if (i.val+2)%6=j.val ∨ (j.val+2)%6=i.val then 1 else if (i.val+3)%6=j.val ∨ (j.val+3)%6=i.val then 0 else 7) ∧ (∀ u ∈ A, ∀ v ∈ A, f (r 1) u = f (r 0) v → f (r 1) v = f (r 0) u) ∧ (∀ u ∈ A, ∀ v ∈ A, f (r 1) u - u = f (r 0) v - v → f (r 1) v - v = f (r 0) u - u) ∧ (∃ u ∈ A, ∃ v ∈ A, u ≠ v ∧ f (r 1) u = f (r 0) u ∧ f (r 1) v = f (r 0) v ∧ f (r 2) u = f (r 0) v)) → ∃ r : Fin 6 ≃ ↥D, (∀ k : Fin 6, (A.filter fun u => f (r (k+2)) u=f (r k) u).card=1 ∧ (A.filter fun u => f (r (k+3)) u=f (r k) u).card=0) ∧ ∃ X : Fin 7 ≃ ↥A, ∃ P S : Fin 6 → Equiv.Perm (Fin 7), (∀ i, P 0 i=i ∧ S 0 i=i) ∧ (∀ k i, f (r k) (X i)=f (r 0) (X (P k i)) ∧ f (r k) (X i)-X i=f (r 0) (X (S k i))-X (S k i)) ∧ (∀ k i, P k i=i → S k i=i) ∧ (∀ k : Fin 6, ∃ a b c d : Fin 7, a≠b ∧ a≠c ∧ a≠d ∧ b≠c ∧ b≠d ∧ c≠d ∧ ∀ i, P (k+1) i=P k (if i=a then b else if i=b then a else if i=c then d else if i=d then c else i) ∧ S (k+1) i=S k (if i=a then c else if i=c then a else if i=b then d else if i=d then b else i))

def H3 : Prop :=
  ∀ A B C D : Finset ℝ, A.card=7 → B.card=7 → C.card=6 → D.card=6 → 0 ∉ A → 0 ∉ B → 0 ∉ C → 0 ∉ D → 1 ∉ D → ∀ f : ℝ → ℝ → ℝ, (∀ y ∈ D, A.image (f y)=B ∧ C ⊆ A.image (fun u => f y u-u) ∧ 0 ∉ A.image (fun u => f y u-u) ∧ D.erase y ⊆ A.image (fun u => f y u/u) ∧ y ∉ A.image (fun u => f y u/u)) → (∀ y ∈ D, 3 ≤ (A.filter fun u => y*u ∈ B).card) → ((∀ u ∈ A, ∀ v : ℝ, ∃ y ∈ D, f y u ≠ v) ∧ 18 ≤ (D.biUnion fun y => A.image fun u => (u,f y u)).card ∧ ∀ t : ℝ → ℝ, (∑ y ∈ D, t y)=0 → (∀ H : ℝ → ℝ, (∑ y ∈ D, t y*∑ u ∈ A, H (f y u/u))=0) → ∀ y ∈ D, t y=0) → (∃ r : Fin 6 ≃ ↥D, (∀ i j : Fin 6, (A.filter fun u => f (r i) u = f (r j) u).card = if (i.val+1)%6=j.val ∨ (j.val+1)%6=i.val then 3 else if (i.val+2)%6=j.val ∨ (j.val+2)%6=i.val then 1 else if (i.val+3)%6=j.val ∨ (j.val+3)%6=i.val then 0 else 7) ∧ (∀ u ∈ A, ∀ v ∈ A, f (r 1) u = f (r 0) v → f (r 1) v = f (r 0) u) ∧ (∃ u ∈ A, ∃ v ∈ A, f (r 1) u - u = f (r 0) v - v ∧ f (r 1) v - v ≠ f (r 0) u - u) ∧ (∀ u ∈ A, ∀ v ∈ A, u ≠ v → f (r 1) u = f (r 0) u → f (r 1) v = f (r 0) v → f (r 2) u ≠ f (r 0) v)) → ∃ r : Fin 6 ≃ ↥D, (∀ k : Fin 6, (A.filter fun u => f (r (k+2)) u=f (r k) u).card=1 ∧ (A.filter fun u => f (r (k+3)) u=f (r k) u).card=0) ∧ ∃ X : Fin 7 ≃ ↥A, ∃ P S : Fin 6 → Equiv.Perm (Fin 7), (∀ i, P 0 i=i ∧ S 0 i=i) ∧ (∀ k i, f (r k) (X i)=f (r 0) (X (P k i)) ∧ f (r k) (X i)-X i=f (r 0) (X (S k i))-X (S k i)) ∧ (∀ k i, P k i=i → S k i=i) ∧ (∀ k : Fin 6, ∃ a b c d : Fin 7, a≠b ∧ a≠c ∧ a≠d ∧ b≠c ∧ b≠d ∧ c≠d ∧ ∀ i, P (k+1) i=P k (if i=a then b else if i=b then a else if i=c then d else if i=d then c else i) ∧ S (k+1) i=S k (if i=a then c else if i=c then a else if i=b then d else if i=d then b else i))

def H4 : Prop :=
  ∀ A B C D : Finset ℝ, A.card=7 → B.card=7 → C.card=6 → D.card=6 → 0 ∉ A → 0 ∉ B → 0 ∉ C → 0 ∉ D → 1 ∉ D → ∀ f : ℝ → ℝ → ℝ, (∀ y ∈ D, A.image (f y)=B ∧ C ⊆ A.image (fun u => f y u-u) ∧ 0 ∉ A.image (fun u => f y u-u) ∧ D.erase y ⊆ A.image (fun u => f y u/u) ∧ y ∉ A.image (fun u => f y u/u)) → (∀ y ∈ D, 3 ≤ (A.filter fun u => y*u ∈ B).card) → ((∀ u ∈ A, ∀ v : ℝ, ∃ y ∈ D, f y u ≠ v) ∧ 18 ≤ (D.biUnion fun y => A.image fun u => (u,f y u)).card ∧ ∀ t : ℝ → ℝ, (∑ y ∈ D, t y)=0 → (∀ H : ℝ → ℝ, (∑ y ∈ D, t y*∑ u ∈ A, H (f y u/u))=0) → ∀ y ∈ D, t y=0) → (∃ r : Fin 6 ≃ ↥D, (∀ i j : Fin 6, (A.filter fun u => f (r i) u = f (r j) u).card = if (i.val+1)%6=j.val ∨ (j.val+1)%6=i.val then 3 else if (i.val+2)%6=j.val ∨ (j.val+2)%6=i.val then 1 else if (i.val+3)%6=j.val ∨ (j.val+3)%6=i.val then 0 else 7) ∧ (∀ u ∈ A, ∀ v ∈ A, f (r 1) u = f (r 0) v → f (r 1) v = f (r 0) u) ∧ (∃ u ∈ A, ∃ v ∈ A, f (r 1) u - u = f (r 0) v - v ∧ f (r 1) v - v ≠ f (r 0) u - u) ∧ (∃ u ∈ A, ∃ v ∈ A, u ≠ v ∧ f (r 1) u = f (r 0) u ∧ f (r 1) v = f (r 0) v ∧ f (r 2) u = f (r 0) v)) → ∃ r : Fin 6 ≃ ↥D, (∀ k : Fin 6, (A.filter fun u => f (r (k+2)) u=f (r k) u).card=1 ∧ (A.filter fun u => f (r (k+3)) u=f (r k) u).card=0) ∧ ∃ X : Fin 7 ≃ ↥A, ∃ P S : Fin 6 → Equiv.Perm (Fin 7), (∀ i, P 0 i=i ∧ S 0 i=i) ∧ (∀ k i, f (r k) (X i)=f (r 0) (X (P k i)) ∧ f (r k) (X i)-X i=f (r 0) (X (S k i))-X (S k i)) ∧ (∀ k i, P k i=i → S k i=i) ∧ (∀ k : Fin 6, ∃ a b c d : Fin 7, a≠b ∧ a≠c ∧ a≠d ∧ b≠c ∧ b≠d ∧ c≠d ∧ ∀ i, P (k+1) i=P k (if i=a then b else if i=b then a else if i=c then d else if i=d then c else i) ∧ S (k+1) i=S k (if i=a then c else if i=c then a else if i=b then d else if i=d then b else i))

theorem main : H1 → H2 → H3 → H4 → OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4 A B C D na nb nc nd za zb zc zd od f hf rich more hc
  obtain ⟨r, hr, hinv⟩ := hc
  by_cases hs : ∀ u ∈ A, ∀ v ∈ A, f (r 1) u - u = f (r 0) v - v → f (r 1) v - v = f (r 0) u - u
  · by_cases hq : ∃ u ∈ A, ∃ v ∈ A, u ≠ v ∧ f (r 1) u = f (r 0) u ∧ f (r 1) v = f (r 0) v ∧ f (r 2) u = f (r 0) v
    · exact h2 A B C D na nb nc nd za zb zc zd od f hf rich more ⟨r, hr, hinv, hs, hq⟩
    · have hqn : ∀ u ∈ A, ∀ v ∈ A, u ≠ v → f (r 1) u = f (r 0) u → f (r 1) v = f (r 0) v → f (r 2) u ≠ f (r 0) v := fun u hu v hv huv h1u h1v h2u => hq ⟨u, hu, v, hv, huv, h1u, h1v, h2u⟩
      exact h1 A B C D na nb nc nd za zb zc zd od f hf rich more ⟨r, hr, hinv, hs, hqn⟩
  · have hsn : ∃ u ∈ A, ∃ v ∈ A, f (r 1) u - u = f (r 0) v - v ∧ f (r 1) v - v ≠ f (r 0) u - u := by
      by_contra hall; apply hs; intro u hu v hv he
      by_contra hne; exact hall ⟨u, hu, v, hv, he, hne⟩
    by_cases hq : ∃ u ∈ A, ∃ v ∈ A, u ≠ v ∧ f (r 1) u = f (r 0) u ∧ f (r 1) v = f (r 0) v ∧ f (r 2) u = f (r 0) v
    · exact h4 A B C D na nb nc nd za zb zc zd od f hf rich more ⟨r, hr, hinv, hsn, hq⟩
    · have hqn : ∀ u ∈ A, ∀ v ∈ A, u ≠ v → f (r 1) u = f (r 0) u → f (r 1) v = f (r 0) v → f (r 2) u ≠ f (r 0) v := fun u hu v hv huv h1u h1v h2u => hq ⟨u, hu, v, hv, huv, h1u, h1v, h2u⟩
      exact h3 A B C D na nb nc nd za zb zc zd od f hf rich more ⟨r, hr, hinv, hsn, hqn⟩

end OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1

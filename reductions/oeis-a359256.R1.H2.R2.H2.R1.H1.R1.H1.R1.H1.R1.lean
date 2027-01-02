import OMAReductions.R_oeis_a359256_R1_H2_R2_H2_R1_H1_R1_H1_R1

/-!
An outlier count for a finite prefix controls all the moduli at
once. The exact count of holes below a square is obtained by
subtracting the prefix length and adding back terms above the square.
-/

namespace OMA.R_oeis_a359256_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1

open Finset OMA.S_oeis_a359256
open OMA.R_oeis_a359256_R1 (length_terms a_eq)

def H1 : Prop :=
  ∀ k : ℕ, (terms k).Nodup ∧ ∀ x ∈ terms k, 0 < x

def H2 : Prop :=
  ∀ k N : ℕ, (terms k).Nodup → (∀ x ∈ terms k, 0 < x) →
    ((Icc 1 N) \ (terms k).toFinset).card + (k+2) =
      N + ((terms k).toFinset.filter (fun x => N < x)).card

def H3 : Prop :=
  ∀ d l w : ℕ, 0 < d → d ≤ 75 →
    w / 75 ≤ ((Icc l (l+w)).filter (fun x => d ∣ x)).card

def H4 : Prop :=
  ∃ W : ℕ, ∀ w : ℕ, W ≤ w → ∃ k : ℕ,
    w^2 + ((terms k).toFinset.filter (fun x => w^2 < x)).card < k+2 + w/75

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a359256_R1_H2_R2_H2_R1_H1_R1_H1_R1.H1 := by
  rintro valid count density ⟨W,grow⟩ d hd h75 B hB
  refine ⟨W, ?_⟩
  intro t ht l r hl hr hw
  let w := B ^ (2 * t)
  have hW : W ≤ w := le_trans (show W ≤ 2*t by omega) (Nat.lt_pow_self hB).le
  obtain ⟨k,hk⟩ := grow w hW
  have holes := count k (w^2) (valid k).1 (valid k).2
  have bound : r ≤ w^2 := by
    unfold w
    rw [← pow_mul, show 2 * t * 2 = 4 * t by omega]
    exact hr
  change l + w ≤ r at hw
  by_contra missing
  have sub : (Icc l (l+w)).filter (fun x => d ∣ x) ⊆ Icc 1 (w^2) \ (terms k).toFinset := by
    intro x hx
    obtain ⟨hi,hdiv⟩ := mem_filter.mp hx
    obtain ⟨hxl,hxu⟩ := mem_Icc.mp hi
    apply mem_sdiff.mpr
    refine ⟨mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
    intro hm
    obtain ⟨i,hi,he⟩ := List.getElem_of_mem (List.mem_toFinset.mp hm)
    have hil : i < k+2 := by simpa only [length_terms] using hi
    refine missing ⟨x,hdiv,hxl,by omega,i+1,by omega,?_⟩
    rw [a_eq k (i+1) (by omega) (by omega)]
    simpa only [Nat.add_sub_cancel, List.getD_eq_getElem _ _ hi] using he
  have := (density d l w hd h75).trans (card_le_card sub)
  omega

end OMA.R_oeis_a359256_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1

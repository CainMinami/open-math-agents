import OMAReductions.R_oeis_a108315_R1

/-!
# Reindexing the cubic by even differences

For sufficiently large x the smaller prime factor of a composite
sifted value x³+152 has the form x+d with d even and positive.
The sum of two cubes identity leads to divisors of d³-152.
Conversely each divisor in the indicated range certifies a
composite value. The resulting counts therefore give the exact
signed sum on the original block.
-/
namespace OMA.R_oeis_a108315_R1_H2_R1
open Finset OMA.S_oeis_a108315

def H1 : Prop := ∀ x : ℕ, 153 ≤ x → Odd x →
  x^3+152 < (x^3+152).minFac^3 → ¬ (x^3+152).Prime →
  ∃ d : ℕ, Even d ∧ 152+x+d ≤ d^3 ∧ x+d ≤ x^2 ∧
    (x+d).Prime ∧ x+d ∣ d^3-152

def H2 : Prop := ∀ x d : ℕ, 153 ≤ x → 152 ≤ d^3 →
  x+d ≤ x^2 → x+d ∣ d^3-152 → ¬ (x^3+152).Prime

def H3 : Prop := ∃ K : ℕ, ∀ X ≥ K,
  let S := (Ico X (2 * X)).filter fun t : ℕ =>
    (60*t+37).Prime ∧ (8*t+5).Prime ∧
    (60*t+37)^2 + 4 < ((60*t+37)^2 + 4).minFac ^ 3 ∧
    (8*t+5)^3 + 152 < ((8*t+5)^3 + 152).minFac ^ 3
  let D := (range ((16*X+5)^2)).filter (fun d => Even d ∧ 152+(8*X+5)+d ≤ d^3)
  let B := D.biUnion (fun d =>
    ((d^3-152).divisors.filter (fun l => Nat.Prime l ∧ d < l ∧
      (l-d)%8 = 5 ∧ l ≤ (l-d)^2)).image (fun l => (l-d-5)/8))
  2 * (S ∩ B).card ≤ S.card

theorem main : H1 → H2 → H3 → OMA.R_oeis_a108315_R1.H2 := by
  rintro h₁ h₂ ⟨K,hK⟩
  refine ⟨max 20 K,?_⟩
  intro X hX
  let S := (Ico X (2 * X)).filter fun t : ℕ =>
    (60*t+37).Prime ∧ (8*t+5).Prime ∧
    (60*t+37)^2 + 4 < ((60*t+37)^2 + 4).minFac ^ 3 ∧
    (8*t+5)^3 + 152 < ((8*t+5)^3 + 152).minFac ^ 3
  let D := (range ((16*X+5)^2)).filter (fun d => Even d ∧ 152+(8*X+5)+d ≤ d^3)
  let B := D.biUnion (fun d =>
    ((d^3-152).divisors.filter (fun l => Nat.Prime l ∧ d < l ∧
      (l-d)%8 = 5 ∧ l ≤ (l-d)^2)).image (fun l => (l-d-5)/8))
  have hcount : 2 * (S ∩ B).card ≤ S.card := hK X (by omega)
  let f := fun t : ℕ => (8*t+5)^3 + 152
  have heq (t : ℕ) (ht : t ∈ S) : (-1 : ℤ)^omega (f t) =
      (if t ∈ B then 2 else 0) - 1 := by
    have ht' := mem_Ico.mp (mem_filter.mp ht).1
    have hr : f t < (f t).minFac^3 := (mem_filter.mp ht).2.2.2.2
    let x := 8*t+5
    have hx : 153 ≤ x := by unfold x; omega
    rw [OMA.R_oeis_a108315_R1.sign_value (by unfold f; omega) hr]
    by_cases hp : (f t).Prime
    · have hbad : t ∉ B := by
        intro hm
        obtain ⟨d,hd,hm'⟩ := mem_biUnion.mp hm
        obtain ⟨l,hl,htl⟩ := mem_image.mp hm'
        obtain ⟨hdiv,_,hdl,hmod,hu⟩ := mem_filter.mp hl
        have hd3 := (mem_filter.mp hd).2.2
        have hx' : l-d=x := by unfold x; omega
        have hld : x+d=l := by omega
        apply h₂ x d hx (by omega) _ _ hp
        · rw [hld,← hx']
          exact hu
        · rw [hld]
          exact (Nat.mem_divisors.mp hdiv).1
      rw [if_pos hp,if_neg hbad]
      norm_num
    · have hm : t ∈ B := by
        have ho : Odd x := by unfold x; rw [Nat.odd_iff]; omega
        obtain ⟨d,he,hd,hu,hprime,hdiv⟩ := h₁ x hx ho hr hp
        have hle := Nat.pow_le_pow_left (show x ≤ 16*X+5 by unfold x; omega) 2
        have hm : d ∈ D := mem_filter.mpr ⟨mem_range.mpr (by omega),he,by unfold x at *; omega⟩
        refine mem_biUnion.mpr ⟨d,hm,mem_image.mpr ⟨x+d,mem_filter.mpr ⟨?_,hprime,
          by omega,?_,?_⟩,?_⟩⟩
        · exact Nat.mem_divisors.mpr ⟨hdiv,by omega⟩
        · unfold x; omega
        · rwa [Nat.add_sub_cancel]
        · unfold x; omega
      rw [if_neg hp,if_pos hm]
      norm_num
  change (∑ t ∈ S, (-1 : ℤ)^omega (f t)) ≤ 0
  rw [Finset.sum_congr rfl heq,Finset.sum_sub_distrib,← Finset.sum_filter]
  have eq : S.filter (fun t => t ∈ B) = S ∩ B := by ext; simp
  rw [eq]
  simp
  omega

end OMA.R_oeis_a108315_R1_H2_R1

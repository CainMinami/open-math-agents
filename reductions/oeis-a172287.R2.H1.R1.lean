import OMAReductions.R_oeis_a172287_R2

/-!
For p = 7j+3 count each divisibility event using complete periods.
For a negative sieve weight charge a whole extra period. The remaining
inequality involves only divisors, weights and complete residue counts.
-/

namespace OMA.R_oeis_a172287_R2_H1_R1

open Finset

def H1 : Prop :=
  ∀ d : ℕ, 0 < d → ∀ f : ℕ → ℤ, (∀ i, 0 ≤ f i) → (∀ i, f (i+d) = f i) →
    ∀ s n : ℕ, let R := ∑ i ∈ range d, f i
    let C := ∑ i ∈ range n, f (s+i)
    ((n/d:ℕ):ℤ)*R ≤ C ∧ C ≤ ((n/d:ℕ):ℤ)*R + R

def H2 : Prop :=
  ∀ D S : Finset ℕ, ∀ (f : ℕ → ℕ → ℤ) (w b r : ℕ → ℤ),
    (∀ d ∈ D, b d ≤ ∑ i ∈ S, f d i ∧ (∑ i ∈ S, f d i) ≤ b d + r d) →
    0 < (∑ d ∈ D, w d * (b d + if w d < 0 then r d else 0)) →
    ∃ i ∈ S, 0 < ∑ d ∈ D, w d * f d i

def H3 : Prop :=
  ∃ A : ℕ, ∀ X : ℕ, A ≤ X →
    let N := X/7-1
    let R := fun d : ℕ => ∑ j ∈ range d, if d ∣ (7*j+3)*(14*j+3) then (1:ℤ) else 0
    ∃ (D : Finset ℕ) (w : ℕ → ℤ), (∀ d ∈ D, 0 < d) ∧
      (∀ m : ℕ, 1 < m → m.minFac^9 ≤ (4*X)^2 →
        (∑ d ∈ D, w d * (if d ∣ m then 1 else 0)) ≤ 0) ∧
      0 < ∑ d ∈ D, w d * (((N/d:ℕ):ℤ) * R d + if w d < 0 then R d else 0)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a172287_R2.H1 := by
  rintro count extract ⟨A,weights⟩
  refine ⟨max A 14, ?_⟩
  intro X hX
  let N := X/7-1
  let s := X/7+1
  let F := fun j : ℕ => (7*j+3)*(14*j+3)
  let g := fun d j : ℕ => if d ∣ F j then (1:ℤ) else 0
  let R := fun d : ℕ => ∑ j ∈ range d, g d j
  let b := fun d : ℕ => ((N/d:ℕ):ℤ) * R d
  let f := fun d i : ℕ => g d (s+i)
  obtain ⟨D,w,hd,major,lower⟩ := weights X (by omega)
  have discrepancy : ∀ d ∈ D, b d ≤ ∑ i ∈ range N, f d i ∧
      (∑ i ∈ range N, f d i) ≤ b d + R d := by
    intro d h
    have nn : ∀ j, 0 ≤ g d j := by intro j; unfold g; split <;> decide
    have per : ∀ j, g d (j+d) = g d j := by
      intro j
      have hw : j+d ≡ j [MOD d] := Nat.add_modEq_right
      have he : F (j+d) ≡ F j [MOD d] :=
        ((hw.mul_left 7).add_right 3).mul ((hw.mul_left 14).add_right 3)
      unfold g
      simp only [he.dvd_iff (dvd_refl d)]
    exact count d (hd d h) (g d) nn per s N
  obtain ⟨i,hi,hpos⟩ := extract D (range N) f w b R discrepancy lower
  have hi' := mem_range.mp hi
  let p := 7*(s+i)+3
  have hp : X ≤ p ∧ p < 2*X := by unfold p s; unfold N at hi'; omega
  have hq : 2*p-3 = 14*(s+i)+3 := by unfold p; omega
  apply card_pos.mpr
  refine ⟨p,mem_filter.mpr ⟨mem_Ico.mpr hp,by unfold p; omega,?_⟩⟩
  by_contra! bad
  have he : p*(2*p-3)=F (s+i) := by rw [hq]
  rw [he] at bad
  have hle := bad.trans (Nat.pow_le_pow_left (by omega : 2*p-3 ≤ 4*X) 2)
  have hgt : 1 < F (s+i) := by
    rw [← he]
    have hl : 2 ≤ p := by omega
    have hr : 1 ≤ 2*p-3 := by omega
    exact lt_of_lt_of_le (by decide : 1 < 2*1) (Nat.mul_le_mul hl hr)
  exact (not_le.mpr hpos) (major _ hgt hle)

end OMA.R_oeis_a172287_R2_H1_R1

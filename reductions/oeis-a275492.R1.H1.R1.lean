import OMAReductions.R_oeis_a275492_R1

/-!
For each exponent at least two, successive powers above L are
separated by at least sqrt(L). Hence the window of width w at
L=96w² has at most one such power per exponent. Remove an explicit
upper bound for their total von Mangoldt weight. A mean square error
less than one half relative to the expected mass w/2 suffices.
-/

namespace OMA.R_oeis_a275492_R1_H1_R1

open Finset ArithmeticFunction

def H1 : Prop :=
  ∀ (L w : ℕ) (S : Finset ℕ), w^2 ≤ L → S ⊆ Ico L (L+w) →
    (S.filter fun x => IsPrimePow x ∧ ¬ x.Prime).card ≤ Nat.log 2 (L+w)

def H2 : Prop :=
  ∀ (M : ℕ) (S : Finset ℕ), 0 < M → (∀ x ∈ S, 0 < x ∧ x ≤ M) →
    (S.filter fun x => IsPrimePow x ∧ ¬ x.Prime).card ≤ Nat.log 2 M →
    (Nat.log 2 M : ℝ)*Real.log M < (∑ p ∈ S, vonMangoldt p) →
    ∃ p ∈ S, p.Prime

def H3 : Prop :=
  ∀ (N : ℕ) (f : ℕ → ℝ), 2*(∑ j ∈ Ico N (2*N), (f j-1)^2) < (N:ℝ) →
    N < 2*((Ico N (2*N)).filter fun j => 0 < f j).card

def H4 : Prop :=
  let f := fun j : ℕ =>
    let w : ℕ := 2^j
    let L := 96*w^2
    let M := L+w
    let T := (Ico L (M-1)).filter fun p => p%3 = 1
    2*((∑ p ∈ T, vonMangoldt p) - (Nat.log 2 M : ℝ)*Real.log M) / (w:ℝ)
  ∀ B : ℕ, ∃ N ≥ B, 2*(∑ j ∈ Ico N (2*N), (f j-1)^2) < (N:ℝ)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a275492_R1.H1 := by
  intro sparse extract majority mean B
  let f := fun j : ℕ =>
    let w : ℕ := 2^j
    let L := 96*w^2
    let M := L+w
    let T := (Ico L (M-1)).filter fun p => p%3 = 1
    2*((∑ p ∈ T, vonMangoldt p) - (Nat.log 2 M : ℝ)*Real.log M) / (w:ℝ)
  obtain ⟨N,hN,hm⟩ := mean B
  refine ⟨N,hN,(Ico N (2*N)).filter fun j => 0 < f j,filter_subset _ _,majority N f hm,?_⟩
  intro j hj
  let w : ℕ := 2^j
  let L := 96*w^2
  let M := L+w
  let T := (Ico L (M-1)).filter fun p => p%3 = 1
  have hw : 0 < w := by unfold w; positivity
  have hsq : 0 < w^2 := by positivity
  have sub : T ⊆ Ico L (L+w) := by
    intro p hp
    obtain ⟨hl,hu⟩ := mem_Ico.mp (mem_filter.mp hp).1
    unfold M at hu
    exact mem_Ico.mpr ⟨hl,by omega⟩
  have bound (x) (h : x ∈ T) : 0 < x ∧ x ≤ M := by
    obtain ⟨hl,hu⟩ := mem_Ico.mp (sub h)
    change 96*w^2 ≤ x at hl
    change x < M at hu
    omega
  have hpos : 0 < 2*((∑ p ∈ T, vonMangoldt p) - (Nat.log 2 M : ℝ)*Real.log M) / (w:ℝ) :=
    (mem_filter.mp hj).2
  have hi := (lt_div_iff₀ (show (0:ℝ) < w by positivity)).mp hpos
  obtain ⟨p,hp,hprime⟩ := extract M T (by unfold M; omega) bound
    (sparse L w T (by unfold L; omega) sub) (by linarith)
  obtain ⟨lo,up⟩ := mem_Ico.mp (mem_filter.mp hp).1
  change 96*w^2 ≤ p at lo
  change p < 96*w^2+w-1 at up
  refine ⟨p,2*p+3-192*w^2,hprime,(mem_filter.mp hp).2,?_⟩
  change 2*p = 3*(64*w^2-1)+(2*p+3-192*w^2) ∧ 0 < 2*p+3-192*w^2 ∧ 2*p+3-192*w^2 ≤ 2*w
  omega

end OMA.R_oeis_a275492_R1_H1_R1

import OMAReductions.R_oeis_a240087_R1

/-!
Choose the step 6 * (p % 5 + 5t). The predecessor, when positive, has
a factor five, and cannot equal five because it is one modulo six.
The two resulting linear forms have no local obstruction.

To pass to a weighted question we bound the entire contribution of
proper prime powers to any two injective lists using the difference of
the two Chebyshev functions. It then suffices that the von Mangoldt
correlation beat that error at just one cutoff, depending on p.
-/

open Finset
open scoped ArithmeticFunction

namespace OMA.R_oeis_a240087_R1_H1_R1

private def k (p t : ℕ) := p%5 + 5*t
private def u (p t : ℕ) := p + 6*k p t
private def v (p t : ℕ) := p + 12*k p t

private def localOK (p : ℕ) : Prop :=
  ∀ l : ℕ, l.Prime → ∃ t : ℕ, t ≤ 2 ∧ ¬ l ∣ u p t * v p t

private def sample (p N : ℕ) := (range N).filter (fun t => v p t ≤ N)

/-- Uniform bound for the part supported on proper prime powers. -/
def H1 : Prop :=
  ∀ (N : ℕ) (s : Finset ℕ) (f g : ℕ → ℕ), 1 ≤ N →
    Function.Injective f → Function.Injective g →
    (∀ i ∈ s, f i ∈ Ioc 0 N) → (∀ i ∈ s, g i ∈ Ioc 0 N) →
    (∀ i ∈ s, ¬ ((f i).Prime ∧ (g i).Prime)) →
    (∑ i ∈ s, Λ (f i) * Λ (g i)) ≤ 4 * Real.sqrt N * (Real.log N)^2

/-- Local admissibility and exclusion of prime predecessors on the chosen progression. -/
def H2 : Prop := ∀ p : ℕ, 8192 < p → p.Prime → p%6 = 1 →
  localOK p ∧ ∀ t : ℕ, 0 < k p t ∧ ¬ (p - 6*k p t).Prime

/-- A lower bound for the von Mangoldt correlation at some finite scale. -/
def H3 : Prop := ∀ p : ℕ, 8192 < p → p.Prime → p%6 = 1 → localOK p →
  ∃ N : ℕ, 1 ≤ N ∧ 4 * Real.sqrt N * (Real.log N)^2 <
    ∑ t ∈ sample p N, Λ (u p t) * Λ (v p t)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a240087_R1.H1 := by
  intro bound sieve lower p hb hp hr
  obtain ⟨hl,hs⟩ := sieve p hb hp hr
  obtain ⟨N,hN,hw⟩ := lower p hb hp hr hl
  have hex : ∃ t ∈ sample p N, (u p t).Prime ∧ (v p t).Prime := by
    by_contra! h
    apply hw.not_ge
    apply bound N (sample p N) (u p) (v p) hN
    · intro i j hij
      unfold u k at hij
      omega
    · intro i j hij
      unfold v k at hij
      omega
    · intro t ht
      have hu := (mem_filter.mp ht).2
      rw [mem_Ioc]
      unfold v at hu
      unfold u
      omega
    · intro t ht
      refine mem_Ioc.mpr ⟨?_,(mem_filter.mp ht).2⟩
      unfold v
      omega
    · exact fun t ht hh => h t ht hh.1 hh.2
  obtain ⟨t,_,hu,hv⟩ := hex
  obtain ⟨hk,hn⟩ := hs t
  refine ⟨k p t,hk,hu,hv,?_⟩
  rcases le_or_gt p (6*k p t) with h|h
  · exact Or.inl h
  · exact Or.inr ⟨h,hn⟩

end OMA.R_oeis_a240087_R1_H1_R1


import OMAReductions.R_oeis_a243700_R1_H2_R1_H1_R1_H3_R1

/-!
If long jumps have upper density at most one sixth on every sufficiently
large prefix, the count at the diagonal is eventually at most two fifths.
The strict slack absorbs the additive constant in the induction bound.
-/
open Filter

theorem OMA.solution : OMA.R_oeis_a243700_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro T F h f
  obtain ⟨N,hN⟩ := eventually_atTop.1 f
  let C := 5 * (∑ i ∈ Finset.range (2*N+2), T i) + 6
  have hc : 6 ≤ C := by unfold C; omega
  have bound (n : ℕ) : 5*T n ≤ 2*n+C := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n < 2*N+2
      · have hu : T n ≤ ∑ i ∈ Finset.range (2*N+2), T i :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hn)
        unfold C
        omega
      · have h₁ := h (n/2) n (by omega)
        have h₂ := hN (n/2) (by omega)
        have h₃ := ih (n/2) (by omega)
        omega
  refine eventually_atTop.2 ⟨2*N + 12*C + 72, ?_⟩
  intro n hn
  have h₁ := h (n/2) n (by omega)
  have h₂ := hN (n/2) (by omega)
  have h₃ := bound (n/2)
  omega

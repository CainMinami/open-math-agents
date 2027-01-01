import OMAStatements.S_oeis_a395792

-- Reduction oeis-a395792.R2 of A395792: Numbers k such that k-3 and k+3 are prime and gcd(k, sigma(k)) is prime.
-- Credit: @edzhuang
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a395792_R2

open Filter Set
open OMA.S_oeis_a395792 (InSeq sigma)

/-- The number of sequence terms up to `N`, divided by `sqrt N`, tends to infinity. -/
def H1 : Prop :=
  Tendsto
    (fun N : ℕ =>
      (({k : ℕ | k ≤ N ∧ InSeq k}.ncard : ℝ) / ((N.sqrt : ℝ) + 1)))
    atTop atTop

/-- At most `2 * (sqrt N + 1)` sequence terms up to `N` have gcd different from 2. -/
def H2 : Prop :=
  ∀ N : ℕ,
    {k : ℕ | k ≤ N ∧ InSeq k ∧ Nat.gcd k (sigma k) ≠ 2}.ncard ≤ 2 * (N.sqrt + 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a395792.main := by
  intro h1 h2
  let T (N : ℕ) := {k : ℕ | k ≤ N ∧ InSeq k}
  let G (N : ℕ) := {k : ℕ | k ≤ N ∧ InSeq k ∧ Nat.gcd k (sigma k) = 2}
  let B (N : ℕ) := {k : ℕ | k ≤ N ∧ InSeq k ∧ Nat.gcd k (sigma k) ≠ 2}
  let R (N : ℕ) : ℝ := (N.sqrt : ℝ) + 1
  have hR (N : ℕ) : 0 < R N := by
    dsimp [R]
    positivity
  have hpos : ∀ᶠ N in atTop, 0 < ((T N).ncard : ℝ) := by
    filter_upwards [(tendsto_atTop.mp h1) 1] with N hN
    have hmul : R N ≤ ((T N).ncard : ℝ) := by
      simpa using (le_div_iff₀ (hR N)).mp hN
    have hR1 : (1 : ℝ) ≤ R N := by
      dsimp [R]
      exact le_add_of_nonneg_left (Nat.cast_nonneg _)
    exact lt_of_lt_of_le (by norm_num) (hR1.trans hmul)
  have hbad : Tendsto (fun N => ((B N).ncard : ℝ) / ((T N).ncard : ℝ)) atTop (nhds 0) := by
    have hupper : Tendsto (fun N => (2 : ℝ) / (((T N).ncard : ℝ) / R N)) atTop (nhds 0) := by
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp h1).const_mul (2 : ℝ)
    refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ hupper
    filter_upwards [hpos] with N hN
    have hB : ((B N).ncard : ℝ) ≤ 2 * R N := by
      dsimp [B, R]
      exact_mod_cast h2 N
    have hT : 0 < ((T N).ncard : ℝ) := hN
    have hRpos : 0 < R N := hR N
    calc
      ((B N).ncard : ℝ) / ((T N).ncard : ℝ)
          ≤ (2 * R N) / ((T N).ncard : ℝ) :=
            div_le_div_of_nonneg_right hB hT.le
      _ = (2 : ℝ) / (((T N).ncard : ℝ) / R N) := by
            field_simp [hT.ne', hRpos.ne']
  have hlimit :
      Tendsto (fun N => 1 - ((B N).ncard : ℝ) / ((T N).ncard : ℝ)) atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub hbad
  change Tendsto (fun N => ((G N).ncard : ℝ) / ((T N).ncard : ℝ)) atTop (nhds 1)
  refine hlimit.congr' ?_
  filter_upwards [hpos] with N hN
  have hsub : G N ⊆ T N := fun _ hk => ⟨hk.1, hk.2.1⟩
  have hfin : (T N).Finite := (finite_Iic N).subset fun _ hk => hk.1
  have hdiff : B N = T N \ G N := by
    ext k
    simp only [B, T, G, Set.mem_ofPred_eq, Set.mem_sdiff]
    tauto
  rw [hdiff, Set.ncard_sdiff hsub (hfin.subset hsub), Nat.cast_sub (ncard_le_ncard hsub hfin)]
  field_simp [hN.ne']
  ring

end OMA.R_oeis_a395792_R2

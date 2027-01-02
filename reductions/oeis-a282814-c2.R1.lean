import OMAStatements.S_oeis_a282814_c2

/-!
# Bounding subprime Fibonacci periods by odd runs and even counts

Source: https://oeis.org/A282814
Credit: @thatoneguy006
The statement was contributed by Sudharsan Rajendiran.
For the run structure see Guy, Khovanova and Salazar, arXiv:1207.5099.

The local arithmetic of an odd run makes its first pair congruent
modulo a large power of two. Given a uniform limit on this congruence
depth, every sufficiently long block contains an even term. Mapping
even indices to their block numbers then bounds the period from a
bound on the number of even entries. No termination assumption is needed.
-/

namespace OMA.R_oeis_a282814_c2_R1

open Function OMA.S_oeis_a282814_c2

/-- Local constraint on an odd string of length d + 2. At each averaging
step the absolute difference of the consecutive entries halves. -/
def H1 : Prop :=
  ∀ (s : ℕ × ℕ) (d : ℕ), (∀ i < d + 2, (step^[i] s).1 % 2 = 1) →
    s.1 ≡ s.2 [MOD 2 ^ (d + 1)]

/-- A fixed number of low binary digits distinguishes consecutive
terms on all nonconstant positive cycles. -/
def H2 : Prop :=
  ∃ d : ℕ, ∀ s : ℕ × ℕ, 0 < s.1 → 0 < s.2 → 1 < minimalPeriod step s →
    ¬ s.1 ≡ s.2 [MOD 2 ^ (d + 1)]

/-- Uniform bound on the number of even terms in one least period,
irrespective of the lengths of the odd runs separating them. -/
def H3 : Prop :=
  ∃ k : ℕ, ∀ s : ℕ × ℕ, 0 < s.1 → 0 < s.2 → 1 < minimalPeriod step s →
    ((Finset.range (minimalPeriod step s)).filter
      (fun i => (step^[i] s).1 % 2 = 0)).card ≤ k

-- Adapted from positive_iterate in reductions/oeis-a282814.R1.lean.
-- Credit: @i-qedaudit.
lemma positive_iterate {s : ℕ × ℕ} (ha : 0 < s.1) (hb : 0 < s.2) (n : ℕ) :
    0 < (step^[n] s).1 ∧ 0 < (step^[n] s).2 := by
  induction n with
  | zero => exact ⟨ha, hb⟩
  | succ n ih =>
    rw [iterate_succ_apply']
    refine ⟨ih.2, ?_⟩
    change 0 < reduce ((step^[n] s).1 + (step^[n] s).2)
    unfold reduce
    split
    · omega
    · exact Nat.div_pos (Nat.minFac_le (by omega)) (Nat.minFac_pos _)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a282814_c2.main := by
  intro odd_run distinguish count_even
  obtain ⟨d, hd⟩ := distinguish
  obtain ⟨k, hk⟩ := count_even
  apply (Set.finite_Iic ((d + 2) * (k + 1))).subset
  rintro L ⟨hL, a, b, N, ha, hb, rfl⟩
  let s := step^[N] (a, b)
  have hs : 0 < s.1 ∧ 0 < s.2 := positive_iterate (s := (a,b)) ha hb N
  change minimalPeriod step s ≤ (d + 2) * (k + 1)
  by_contra! big
  have hsize : 1 < minimalPeriod step s := by
    have := Nat.mul_le_mul_left (d + 2) (show 1 ≤ k + 1 by omega)
    rw [Nat.mul_one] at this
    omega
  have hp : s ∈ periodicPts step := minimalPeriod_pos_iff_mem_periodicPts.mp hL
  let evens := (Finset.range (minimalPeriod step s)).filter
    (fun i => (step^[i] s).1 % 2 = 0)
  have cover : Finset.range (k + 1) ⊆ evens.image (fun i => i / (d + 2)) := by
    intro j hj
    have hj' := Finset.mem_range.mp hj
    let start := (d + 2) * j
    have pos := positive_iterate hs.1 hs.2 start
    have period : 1 < minimalPeriod step (step^[start] s) := by
      rw [minimalPeriod_apply_iterate hp]
      exact hsize
    have stop := mt (odd_run (step^[start] s) d) (hd _ pos.1 pos.2 period)
    push Not at stop
    obtain ⟨i, hi, hi'⟩ := stop
    rw [← iterate_add_apply] at hi'
    apply Finset.mem_image.mpr
    refine ⟨i + start, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩, ?_⟩
    · have bound := Nat.mul_le_mul_left (d + 2) (show j + 1 ≤ k + 1 by omega)
      rw [Nat.mul_succ] at bound
      dsimp [start]
      omega
    · omega
    · dsimp [start]
      rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hi, Nat.zero_add]
  have impossible : k + 1 ≤ k := calc
    k + 1 = (Finset.range (k + 1)).card := (Finset.card_range _).symm
    _ ≤ _ := Finset.card_le_card cover
    _ ≤ evens.card := Finset.card_image_le
    _ ≤ k := hk s hs.1 hs.2 hsize
  omega

end OMA.R_oeis_a282814_c2_R1

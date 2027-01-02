import OMAStatements.S_erdos_1200

-- Credit: @Qwert-ly

/-!
# Erdős 1200 via a reserve of large primes

H1 asks for a bounded-cost cover by primes at most x/2, allowing an exceptional
set of size at most x/(4 log x). H2 is the lower bound on the number of primes
in (x/2, x) supplied by the prime number theorem.

Assign a distinct reserve prime to each exception and take the exception itself
as its residue. The two prime ranges are disjoint, so all earlier congruences
survive. Even the entire reserve adds at most 2 to the reciprocal sum.
-/

namespace OMA.R_erdos_1200_R2

open Filter

def H1 : Prop :=
  ∃ C : ℝ, ∀ᶠ x : ℕ in atTop, ∃ P : Finset ℕ,
    (∀ p ∈ P, p.Prime ∧ 2 * p ≤ x) ∧
    ∑ p ∈ P, (1 : ℝ) / p < C ∧
    ∃ a : ℕ → ℕ, ∃ E : Finset ℕ,
      (E.card : ℝ) ≤ (x : ℝ) / (4 * Real.log x) ∧
      ∀ n : ℕ, 1 ≤ n → n < x → n ∈ E ∨ ∃ p ∈ P, n ≡ a p [MOD p]

def H2 : Prop :=
  ∀ᶠ x : ℕ in atTop, (x : ℝ) / (4 * Real.log x) <
    (((Finset.range x).filter fun p => p.Prime ∧ x < 2 * p).card : ℝ)

theorem main : H1 → H2 → type_of% @OMA.S_erdos_1200.main := by
  unfold H1 H2
  rintro ⟨C, hC⟩ hprimes
  refine ⟨C + 2, ?_⟩
  filter_upwards [hC, hprimes, eventually_gt_atTop (0 : ℕ)] with x hcover hcount hx
  obtain ⟨P, hP, hcost, a, E, hE, hpartial⟩ := hcover
  let R := (Finset.range x).filter fun p => p.Prime ∧ x < 2 * p
  have hR (p : ℕ) (hp : p ∈ R) : p.Prime ∧ x < 2 * p ∧ p < x := by
    obtain ⟨hr, hprime, hbig⟩ := Finset.mem_filter.mp hp
    exact ⟨hprime, hbig, Finset.mem_range.mp hr⟩
  have hd : Disjoint P R := by
    refine Finset.disjoint_left.mpr ?_
    intro p hp hr
    exact (hR p hr).2.1.not_ge (hP p hp).2

  -- Embed the exceptions into the reserve, then extend the inverse on the image.
  have hcard : Fintype.card ↥E ≤ R.card := by
    rw [Fintype.card_coe]
    exact Nat.cast_le.mp (hE.trans hcount.le)
  obtain ⟨f, hf⟩ := Function.Embedding.exists_of_card_le_finset hcard
  have hmem (n : ↥E) : f n ∈ R := hf (Set.mem_range_self n)
  let b : ℕ → ℕ := Function.extend f Subtype.val a
  have hnew (n : ↥E) : b (f n) = n.val :=
    f.injective.extend_apply Subtype.val a n
  have hold (p : ℕ) (hp : p ∈ P) : b p = a p := by
    apply Function.extend_apply'
    rintro ⟨n, rfl⟩
    exact Finset.disjoint_left.mp hd hp (hmem n)

  -- Each reserve prime costs at most 2/x, and the reserve lies in range x.
  have hx' : 0 < (x : ℝ) := Nat.cast_pos.mpr hx
  have hterm (p : ℕ) (hp : p ∈ R) : (1 : ℝ) / p ≤ 2 / x := by
    have hp' : 0 < (p : ℝ) := Nat.cast_pos.mpr (hR p hp).1.pos
    rw [div_le_div_iff₀ hp' hx', one_mul]
    exact_mod_cast (hR p hp).2.1.le
  have hsize : R.card ≤ x := by
    calc
      R.card ≤ (Finset.range x).card := Finset.card_filter_le _ _
      _ = x := Finset.card_range x
  have hreserve : ∑ p ∈ R, (1 : ℝ) / p ≤ 2 := by
    calc
      ∑ p ∈ R, (1 : ℝ) / p ≤ R.card • ((2 : ℝ) / x) :=
        Finset.sum_le_card_nsmul R _ _ hterm
      _ = (R.card : ℝ) * (2 / x) := nsmul_eq_mul _ _
      _ ≤ (x : ℝ) * (2 / x) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hsize) (div_nonneg zero_le_two hx'.le)
      _ = 2 := mul_div_cancel₀ _ hx'.ne'

  refine ⟨P ∪ R, ?_, ?_, b, ?_⟩
  · intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · obtain ⟨hprime, hsmall⟩ := hP p hp
      exact ⟨hprime, (lt_two_mul_self hprime.pos).trans_le hsmall⟩
    · exact ⟨(hR p hp).1, (hR p hp).2.2⟩
  · rw [Finset.sum_union hd]
    exact add_lt_add_of_lt_of_le hcost hreserve
  · intro n hn hnx
    rcases hpartial n hn hnx with he | ⟨p, hp, hcong⟩
    · refine ⟨f ⟨n, he⟩, Finset.mem_union_right P (hmem ⟨n, he⟩), ?_⟩
      rw [hnew, Nat.ModEq]
    · refine ⟨p, Finset.mem_union_left R hp, ?_⟩
      rw [hold p hp]
      exact hcong

end OMA.R_erdos_1200_R2

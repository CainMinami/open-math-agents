import OMAStatements.S_oeis_a108954_c2

-- Problem: oeis-a108954-c2
-- Upstream: open-math-agents statements/oeis-a108954-c2.lean (declaration OMA.S_oeis_a108954_c2.main)
-- Credit: @kkvirani (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
We identify `a n = π(2n) - π(n)` with the cardinality of `{i : 0 < i ≤ n, Prime (i + n)}`,
use Bertrand's postulate (`Nat.exists_prime_lt_and_le_two_mul`) to get `1 ≤ a n` for `n ≥ 1`
(forcing divergence for `‖z‖ ≥ 1`), verify formal row/column summation in `PowerSeries ℕ`
with the product topology, and dominate `‖term z i j‖` for `‖z‖ < 1` via the injection
`(i, k) ↦ (i, i + k)` into a product of convergent geometric series to justify Fubini.
-/

namespace OMA.P1

open OMA.S_oeis_a108954_c2

open scoped PowerSeries.WithPiTopology



private lemma a_eq_card_filter (n : ℕ) :
    a n = ((Finset.range (n + 1)).filter (fun i => 0 < i ∧ i ≤ n ∧ Nat.Prime (i + n))).card := by
  unfold a Nat.primeCounting Nat.primeCounting'
  rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
  have hsub : (Finset.range (n + 1)).filter Nat.Prime ⊆
      (Finset.range (2 * n + 1)).filter Nat.Prime :=
    Finset.filter_subset_filter _ (Finset.range_mono (by omega))
  rw [← Finset.card_sdiff_of_subset hsub]
  apply Finset.card_bij (fun p _ => p - n)
  · intro p hp
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_range] at hp ⊢
    rcases hp with ⟨⟨hp_lt, hp_pr⟩, hnot⟩
    have hgt : n < p := by
      by_contra hle; exact hnot ⟨by omega, hp_pr⟩
    refine ⟨by omega, by omega, by omega, ?_⟩
    have : p - n + n = p := by omega
    rwa [this]
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_range] at hp₁ hp₂
    have h1 : n < p₁ := by by_contra h; exact hp₁.2 ⟨by omega, hp₁.1.2⟩
    have h2 : n < p₂ := by by_contra h; exact hp₂.2 ⟨by omega, hp₂.1.2⟩
    omega
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi
    refine ⟨i + n, ?_, by omega⟩
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_range]
    exact ⟨⟨by omega, hi.2.2.2⟩, fun h => by omega⟩

private lemma a_pos_of_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ a n := by
  obtain ⟨p, hp_pr, hp_gt, hp_le⟩ := Nat.exists_prime_lt_and_le_two_mul n (by omega)
  rw [a_eq_card_filter, Nat.succ_le_iff, Finset.card_pos]
  refine ⟨p - n, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, by omega, ?_⟩⟩
  have : p - n + n = p := by omega
  rwa [this]

private lemma powerSeries_hasSum {f : ℕ → PowerSeries ℕ} {S : PowerSeries ℕ}
    (h : ∀ n : ℕ, HasSum (fun k => PowerSeries.coeff n (f k)) (PowerSeries.coeff n S)) :
    HasSum f S := by
  refine Pi.hasSum.mpr fun d => ?_
  have hd : Finsupp.single () (d ()) = d := by
    apply Finsupp.ext; intro u; cases u; simp
  have h2 := h (d ())
  change HasSum (fun k => f k (Finsupp.single () (d ()))) (S (Finsupp.single () (d ()))) at h2
  rwa [hd] at h2

private lemma part1 :
    ∃ row : ℕ → PowerSeries ℕ,
      (∀ i, HasSum (term PowerSeries.X i) (row i)) ∧
      HasSum row (PowerSeries.mk a) := by
  let row : ℕ → PowerSeries ℕ := fun i =>
    PowerSeries.mk (fun n => if 0 < i ∧ i ≤ n ∧ Nat.Prime (i + n) then 1 else 0)
  refine ⟨row, fun i => ?_, ?_⟩
  · apply powerSeries_hasSum
    intro n
    dsimp only [row]
    rw [PowerSeries.coeff_mk]
    have hcoeff : ∀ j : ℕ, PowerSeries.coeff n (term (PowerSeries.X : PowerSeries ℕ) i j) =
        if j = n then (if 0 < i ∧ i ≤ n ∧ Nat.Prime (i + n) then 1 else 0) else 0 := by
      intro j
      unfold term
      by_cases hcond : 0 < i ∧ i ≤ j ∧ Nat.Prime (i + j)
      · rw [if_pos hcond, PowerSeries.coeff_X_pow]
        by_cases hjn : j = n
        · subst hjn; simp [hcond]
        · have hnj : ¬ (n = j) := fun h => hjn h.symm
          simp [hnj, hjn]
      · rw [if_neg hcond, map_zero]
        by_cases hjn : j = n
        · subst hjn; simp [hcond]
        · simp [hjn]
    simp_rw [hcoeff]
    exact hasSum_ite_eq n _
  · apply powerSeries_hasSum
    intro n
    rw [PowerSeries.coeff_mk]
    have hsupp : ∀ i ∉ Finset.range (n + 1), PowerSeries.coeff n (row i) = 0 := by
      intro i hi
      rw [Finset.mem_range] at hi
      dsimp only [row]
      rw [PowerSeries.coeff_mk]
      have : ¬ (0 < i ∧ i ≤ n ∧ Nat.Prime (i + n)) := by omega
      exact if_neg this
    have hsum : (∑ i ∈ Finset.range (n + 1), PowerSeries.coeff n (row i)) = a n := by
      dsimp only [row]
      simp only [PowerSeries.coeff_mk, Finset.sum_boole, Nat.cast_id]
      exact (a_eq_card_filter n).symm
    rw [← hsum]
    exact hasSum_sum_of_ne_finset_zero hsupp

private lemma sum_term_col (z : ℂ) (n : ℕ) :
    HasSum (fun i : ℕ => term z i n) ((a n : ℂ) * z ^ n) := by
  have hsupp : ∀ i ∉ Finset.range (n + 1), term z i n = 0 := by
    intro i hi
    rw [Finset.mem_range] at hi
    unfold term
    have : ¬ (0 < i ∧ i ≤ n ∧ Nat.Prime (i + n)) := by omega
    exact if_neg this
  have hsum : (∑ i ∈ Finset.range (n + 1), term z i n) = (a n : ℂ) * z ^ n := by
    unfold term
    rw [← Finset.sum_filter, a_eq_card_filter n]
    simp
  rw [← hsum]
  exact hasSum_sum_of_ne_finset_zero hsupp

private lemma summable_norm_term_of_lt_one {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun p : ℕ × ℕ => ‖term z p.1 p.2‖) := by
  set r := ‖z‖
  have hr0 : 0 ≤ r := norm_nonneg z
  have hgeom : Summable (fun k : ℕ => r ^ k) := summable_geometric_of_lt_one hr0 hz
  have hprod : Summable (fun q : ℕ × ℕ => r ^ q.1 * r ^ q.2) :=
    Summable.mul_of_nonneg hgeom hgeom (fun _ => pow_nonneg hr0 _) (fun _ => pow_nonneg hr0 _)
  let e : ℕ × ℕ → ℕ × ℕ := fun q => (q.1, q.1 + q.2)
  have he_inj : Function.Injective e := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    dsimp only [e] at h
    injection h with h1 h2
    subst h1
    have hb : b₁ = b₂ := by omega
    subst hb; rfl
  let dom : ℕ × ℕ → ℝ := fun p => if p.1 ≤ p.2 then r ^ p.2 else 0
  have hdom_comp : (dom ∘ e) = fun q : ℕ × ℕ => r ^ q.1 * r ^ q.2 := by
    ext ⟨i, k⟩
    dsimp only [Function.comp_apply, dom, e]
    rw [if_pos (Nat.le_add_right i k), pow_add]
  have hdom_supp : ∀ p ∉ Set.range e, dom p = 0 := by
    rintro ⟨i, j⟩ hp
    dsimp only [dom]
    by_cases hij : i ≤ j
    · exfalso; apply hp
      exact ⟨(i, j - i), Prod.ext rfl (Nat.add_sub_of_le hij)⟩
    · exact if_neg hij
  have hdom_sum : Summable dom := by
    rw [← he_inj.summable_iff hdom_supp, hdom_comp]
    exact hprod
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_) hdom_sum
  rcases p with ⟨i, j⟩
  dsimp only [dom, term]
  by_cases hcond : 0 < i ∧ i ≤ j ∧ Nat.Prime (i + j)
  · rw [if_pos hcond, if_pos hcond.2.1, norm_pow]
  · rw [if_neg hcond, norm_zero]
    split_ifs
    · exact pow_nonneg hr0 j
    · exact le_rfl

theorem sol_aux :
    (∃ row : ℕ → PowerSeries ℕ,
      (∀ i, HasSum (term PowerSeries.X i) (row i)) ∧
      HasSum row (PowerSeries.mk a)) ∧
    ∀ z : ℂ,
      (Summable (fun n : ℕ => (a n : ℂ) * z ^ n) ↔ ‖z‖ < 1) ∧
      (‖z‖ < 1 →
        Summable (fun p : ℕ × ℕ => ‖term z p.1 p.2‖) ∧
        HasSum (fun i => ∑' j, term z i j) (∑' n, (a n : ℂ) * z ^ n)) := by
  refine ⟨part1, fun z => ?_⟩
  have himp : ‖z‖ < 1 →
      Summable (fun n : ℕ => (a n : ℂ) * z ^ n) ∧
      Summable (fun p : ℕ × ℕ => ‖term z p.1 p.2‖) ∧
      HasSum (fun i => ∑' j, term z i j) (∑' n, (a n : ℂ) * z ^ n) := by
    intro hz
    have hnorm : Summable (fun p : ℕ × ℕ => ‖term z p.1 p.2‖) := summable_norm_term_of_lt_one hz
    have hterm : Summable (fun p : ℕ × ℕ => term z p.1 p.2) := Summable.of_norm hnorm
    have hswap : Summable (fun p : ℕ × ℕ => term z p.2 p.1) :=
      (((Equiv.prodComm ℕ ℕ).summable_iff (f := fun p : ℕ × ℕ => term z p.1 p.2)).mpr hterm).congr
        (fun _ => rfl)
    have hcol_hasSum : HasSum (fun n : ℕ => (a n : ℂ) * z ^ n) (∑' p : ℕ × ℕ, term z p.2 p.1) :=
      hswap.hasSum.prod_fiberwise (fun n => sum_term_col z n)
    have hcol_summable : Summable (fun n : ℕ => (a n : ℂ) * z ^ n) := hcol_hasSum.summable
    have hrow_hasSum : HasSum (fun i : ℕ => ∑' j : ℕ, term z i j)
        (∑' p : ℕ × ℕ, term z p.1 p.2) :=
      hterm.hasSum.prod_fiberwise (fun i => (hterm.prod_factor i).hasSum)
    have hprod_eq_col : (∑' p : ℕ × ℕ, term z p.1 p.2) = ∑' n : ℕ, (a n : ℂ) * z ^ n := by
      calc (∑' p : ℕ × ℕ, term z p.1 p.2)
          = ∑' p : ℕ × ℕ, term z p.2 p.1 :=
            ((Equiv.prodComm ℕ ℕ).tsum_eq (fun p : ℕ × ℕ => term z p.1 p.2)).symm
        _ = ∑' n : ℕ, (a n : ℂ) * z ^ n := hcol_hasSum.tsum_eq.symm
    rw [hprod_eq_col] at hrow_hasSum
    exact ⟨hcol_summable, hnorm, hrow_hasSum⟩
  refine ⟨⟨fun hsum => ?_, fun hz => (himp hz).1⟩, fun hz => ⟨(himp hz).2.1, (himp hz).2.2⟩⟩
  by_contra hge
  push Not at hge
  have htend := hsum.tendsto_atTop_zero.norm
  rw [norm_zero, Metric.tendsto_atTop] at htend
  obtain ⟨N, hN⟩ := htend (1 / 2) (by norm_num)
  let m := max N 1
  have hm_ge_N : N ≤ m := le_max_left N 1
  have hm_ge_1 : 1 ≤ m := le_max_right N 1
  have hdist := hN m hm_ge_N
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), norm_mul, norm_pow,
    Complex.norm_natCast] at hdist
  have ha1 : (1 : ℝ) ≤ (a m : ℝ) := by exact_mod_cast a_pos_of_pos hm_ge_1
  have hz1 : (1 : ℝ) ≤ ‖z‖ ^ m := one_le_pow₀ hge
  have hge1 : (1 : ℝ) ≤ (a m : ℝ) * ‖z‖ ^ m := one_le_mul_of_one_le_of_one_le ha1 hz1
  linarith


end OMA.P1

theorem OMA.solution : type_of% @OMA.S_oeis_a108954_c2.main := OMA.P1.sol_aux

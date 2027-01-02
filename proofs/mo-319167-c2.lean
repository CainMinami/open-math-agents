import OMAStatements.S_mo_319167_c2
import Mathlib

namespace PfMO319167
open OMA.S_mo_319167_c2 Polynomial

lemma S_mono {F G : Set ℝ} (h : F ⊆ G) : S F ⊆ S G := by
  rintro x ⟨E, a, hE, h1, h2⟩
  exact ⟨E, a, hE, fun e he => ⟨h (h1 e he).1, h (h1 e he).2.1, (h1 e he).2.2⟩, h2⟩

/-- A set containing `0, 1, -1` is contained in its `S`. -/
lemma sub_S {F : Set ℝ} (h0 : (0 : ℝ) ∈ F) (h1 : (1 : ℝ) ∈ F) (h2 : (-1 : ℝ) ∈ F) : F ⊆ S F := by
  intro x hx
  by_cases hx0 : x = 0
  · subst hx0
    exact ⟨{1}, fun _ => 1, by simp, by
      intro e he
      rw [Finset.mem_singleton] at he
      subst he
      exact ⟨h1, h1, one_ne_zero, Or.inr ⟨1, by simp, Or.inr (by norm_num)⟩⟩, by simp⟩
  · refine ⟨{-1, 0}, fun e => if e = 0 then -1 else x, by simp, ?_, ?_⟩
    · intro e he
      rw [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl
      · refine ⟨h2, by simpa using hx, by simpa using hx0, Or.inr ⟨-1, by simp, Or.inl hx0⟩⟩
      · exact ⟨h0, by simpa using h2, by simp, Or.inr ⟨0, by simp, Or.inl hx0⟩⟩
    · rw [Finset.sum_pair (by norm_num)]
      simp [Real.rpow_neg_one, hx0]

lemma rat_sub (n : ℕ) : A 0 ⊆ A n ∧ A n ⊆ A (n + 1) := by
  have key : ∀ n, A 0 ⊆ A n → A n ⊆ A (n + 1) := fun n h =>
    sub_S (h ⟨0, by simp⟩) (h ⟨1, by simp⟩) (h ⟨-1, by simp⟩)
  induction n with
  | zero => exact ⟨subset_rfl, key 0 subset_rfl⟩
  | succ n ih =>
    have := ih.1.trans ih.2
    exact ⟨this, key _ this⟩

lemma A_mono : Monotone A := monotone_nat_of_le_succ fun n => (rat_sub n).2

/-- A root of a Laurent polynomial is algebraic. -/
lemma alg_of_zpow {ι : Type} (E : Finset ι) (hE : E.Nonempty) (k : ι → ℤ) (q : ι → ℚ) (y : ℝ)
    (hy : y ≠ 0) (hk : ∀ i ∈ E, ∀ j ∈ E, k i = k j → i = j) (hq : ∀ i ∈ E, q i ≠ 0)
    (h : ∑ i ∈ E, (q i : ℝ) * y ^ k i = 0) : IsAlgebraic ℚ y := by
  set M : ℤ := ∑ i ∈ E, |k i|
  have hM : ∀ i ∈ E, 0 ≤ k i + M := fun i hi => by
    have h1 : |k i| ≤ M := Finset.single_le_sum (f := fun i => |k i|) (fun _ _ => abs_nonneg _) hi
    have h2 := neg_abs_le (k i)
    omega
  refine ⟨∑ i ∈ E, C (q i) * X ^ (k i + M).toNat, ?_, ?_⟩
  · obtain ⟨i, hi⟩ := hE
    intro h0
    have h1 := congrArg (fun p => coeff p (k i + M).toNat) h0
    simp only [finset_sum_coeff, coeff_C_mul, coeff_X_pow, coeff_zero] at h1
    rw [Finset.sum_eq_single i] at h1
    · simp at h1; exact hq i hi h1
    · intro j hj hne
      rw [if_neg, mul_zero]
      intro e
      have a1 := hM i hi
      have a2 := hM j hj
      exact hne (hk j hj i hi (by omega))
    · intro h; exact absurd hi h
  · rw [map_sum]
    have : ∀ i ∈ E, aeval y (C (q i) * X ^ (k i + M).toNat) = ((q i : ℝ) * y ^ k i) * y ^ M := by
      intro i hi
      rw [map_mul, aeval_C, map_pow, aeval_X, mul_assoc, ← zpow_add₀ hy, ← zpow_natCast,
        Int.toNat_of_nonneg (hM i hi)]
      rfl
    rw [Finset.sum_congr rfl this, ← Finset.sum_mul, h, zero_mul]

lemma A1_sub {x : ℝ} (hx : x ∈ A 1) : IsAlgebraic ℚ x := by
  obtain ⟨E, a, hE, h1, h2⟩ := hx
  have hr : ∀ e : ℝ, ∃ r : ℚ × ℚ, e ∈ E → (r.1 : ℝ) = e ∧ (r.2 : ℝ) = a e := by
    intro e
    by_cases he : e ∈ E
    · obtain ⟨⟨r, hr⟩, ⟨s, hs⟩, -⟩ := h1 e he
      exact ⟨(r, s), fun _ => ⟨hr, hs⟩⟩
    · exact ⟨0, fun h => absurd h he⟩
  choose r hr using hr
  have hq : ∀ e ∈ E, (r e).2 ≠ 0 := by
    intro e he h
    have := (hr e he).2
    rw [h] at this
    exact (h1 e he).2.2.1 (by simpa using this.symm)
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · -- integer exponents
    have hk : ∀ e : ℝ, ∃ k : ℤ, e ∈ E → e = k := by
      intro e
      by_cases he : e ∈ E
      · rcases (h1 e he).2.2.2 with h | ⟨k, hk, -⟩
        · exact absurd h (by linarith [hx])
        · exact ⟨k, fun _ => hk⟩
      · exact ⟨0, fun h => absurd h he⟩
    choose k hk using hk
    refine alg_of_zpow E hE k (fun e => (r e).2) x hx.ne ?_ hq ?_
    · intro i hi j hj h
      rw [hk i hi, hk j hj, h]
    · rw [← h2]
      apply Finset.sum_congr rfl
      intro e he
      rw [(hr e he).2, ← Real.rpow_intCast, ← hk e he]
  · exact isAlgebraic_zero
  · -- common denominator
    set d : ℕ := ∏ e ∈ E, (r e).1.den
    have hd : d ≠ 0 := Finset.prod_ne_zero_iff.2 fun e _ => (r e).1.den_nz
    have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd
    have hk : ∀ e : ℝ, ∃ k : ℤ, e ∈ E → e * d = k := by
      intro e
      by_cases he : e ∈ E
      · obtain ⟨c, hc⟩ : (r e).1.den ∣ d := Finset.dvd_prod_of_mem (fun e => (r e).1.den) he
        refine ⟨(r e).1.num * c, fun _ => ?_⟩
        have h3 : ((r e).1.num : ℝ) = (r e).1 * (r e).1.den := by
          exact_mod_cast (Rat.mul_den_eq_num (r e).1).symm
        rw [hc]
        push_cast
        rw [h3, (hr e he).1]; ring
      · exact ⟨0, fun h => absurd h he⟩
    choose k hk using hk
    set y : ℝ := x ^ (1 / (d : ℝ))
    have hy : 0 < y := Real.rpow_pos_of_pos hx _
    have hyd : y ^ d = x := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le, one_div, inv_mul_cancel₀ hdR, Real.rpow_one]
    have : IsAlgebraic ℚ y := by
      refine alg_of_zpow E hE k (fun e => (r e).2) y hy.ne' ?_ hq ?_
      · intro i hi j hj h
        have : i * d = j * d := by rw [hk i hi, hk j hj, h]
        exact mul_right_cancel₀ hdR this
      · rw [← h2]
        apply Finset.sum_congr rfl
        intro e he
        rw [(hr e he).2, ← Real.rpow_intCast, ← hk e he, ← Real.rpow_mul hx.le]
        congr 2
        field_simp
    rw [← hyd]
    exact this.pow d

lemma sub_A1 {x : ℝ} (hx : IsAlgebraic ℚ x) : x ∈ A 1 := by
  by_cases hx0 : x = 0
  · subst hx0; exact (rat_sub 0).2 ⟨0, by simp⟩
  obtain ⟨p, hp, hpx⟩ := hx
  refine ⟨p.support.image (fun n : ℕ => (n : ℝ)), fun e => (p.coeff ⌊e⌋₊ : ℝ), ?_, ?_, ?_⟩
  · exact (Polynomial.support_nonempty.2 hp).image _
  · intro e he
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 he
    refine ⟨⟨n, by simp⟩, ⟨p.coeff n, by simp⟩, ?_, Or.inr ⟨n, by simp, Or.inl hx0⟩⟩
    have := Polynomial.mem_support_iff.1 hn
    simpa using this
  · rw [Finset.sum_image (fun a _ b _ h => by exact_mod_cast h)]
    rw [aeval_eq_sum_range, ] at hpx
    rw [← hpx, Finset.sum_subset Polynomial.supp_subset_range_natDegree_succ]
    · apply Finset.sum_congr rfl
      intro n _
      simp [Rat.smul_def]
    · intro n _ hn
      have := Polynomial.notMem_support_iff.1 hn
      simp [this]

end PfMO319167

open OMA.S_mo_319167_c2 PfMO319167 in
theorem OMA.solution : type_of% @OMA.S_mo_319167_c2.main := by
  have hA1 : A 1 = {x : ℝ | IsAlgebraic ℚ x} := Set.ext fun x => ⟨A1_sub, sub_A1⟩
  refine ⟨hA1, ?_, ?_, fun n => (rat_sub n).2, ⟨⟨Set.subset_iUnion A 0, ?_⟩, ?_⟩⟩
  · refine ⟨(rat_sub 0).2, fun h => ?_⟩
    have h2 : IsAlgebraic ℚ (√2) := by
      refine IsAlgebraic.of_pow (n := 2) (by norm_num) ?_
      rw [Real.sq_sqrt (by norm_num)]
      exact (map_ofNat (algebraMap ℚ ℝ) 2) ▸ isAlgebraic_algebraMap (A := ℝ) (2 : ℚ)
    obtain ⟨q, hq⟩ := h (sub_A1 h2)
    exact irrational_sqrt_two ⟨q, hq⟩
  · rintro ⟨a, b, ha, haA, hbA, ht⟩
    refine ⟨(rat_sub 1).2, fun h => ht (A1_sub (h ?_))⟩
    have hb : b ≠ 0 := by
      rintro rfl
      rw [Real.rpow_zero] at ht
      exact ht isAlgebraic_one
    have hx : 0 < a ^ b := Real.rpow_pos_of_pos ha b
    refine ⟨{b⁻¹, 0}, fun e => if e = 0 then -a else 1, by simp, ?_, ?_⟩
    · intro e he
      rw [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl
      · exact ⟨sub_A1 hbA.inv, by simpa [hb] using sub_A1 isAlgebraic_one, by simp [hb], Or.inl hx⟩
      · exact ⟨sub_A1 isAlgebraic_zero, by simpa using sub_A1 haA.neg, by simpa using ha.ne',
          Or.inl hx⟩
    · rw [Finset.sum_pair (inv_ne_zero hb), ← Real.rpow_mul ha.le]
      simp [hb]
  · rintro x ⟨E, a, hE, h1, h2⟩
    have : ∀ e : ℝ, ∃ n, e ∈ E → e ∈ A n ∧ a e ∈ A n := by
      intro e
      by_cases he : e ∈ E
      · obtain ⟨n, hn⟩ := Set.mem_iUnion.1 (h1 e he).1
        obtain ⟨m, hm⟩ := Set.mem_iUnion.1 (h1 e he).2.1
        exact ⟨max n m, fun _ => ⟨A_mono (le_max_left _ _) hn, A_mono (le_max_right _ _) hm⟩⟩
      · exact ⟨0, fun h => absurd h he⟩
    choose g hg using this
    refine Set.mem_iUnion.2 ⟨E.sup g + 1, E, a, hE, fun e he => ?_, h2⟩
    have hle : g e ≤ E.sup g := Finset.le_sup he
    exact ⟨A_mono hle (hg e he).1, A_mono hle (hg e he).2, (h1 e he).2.2⟩
  · rintro T ⟨h0, hS⟩
    apply Set.iUnion_subset
    intro n
    induction n with
    | zero => exact h0
    | succ n ih => exact (S_mono ih).trans hS

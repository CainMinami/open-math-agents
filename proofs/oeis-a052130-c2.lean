import OMAStatements.S_oeis_a052130_c2

open OMA.S_oeis_a052130_c2 ArithmeticFunction

private lemma threshold {m n : ℕ} (h : n ≤ m) :
    ⌊(n : ℝ) * Real.log 3 / Real.log (3 / 2)⌋₊ ≤ m ↔
    (2 : ℕ) ^ (m+1) < 3 ^ (m+1-n) := by
  have pos := Real.log_pos (by norm_num : (1 : ℝ) < 3/2)
  have nonneg := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3)
  rw [← Nat.lt_succ_iff, Nat.floor_lt (div_nonneg (mul_nonneg (Nat.cast_nonneg n) nonneg) pos.le),
    div_lt_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 3/2))]
  have eq : (2 : ℕ) ^ (m+1) < 3 ^ (m+1-n) ↔
      (2 : ℝ) ^ (m+1) < 3 ^ (m+1-n) := by norm_cast
  rw [eq, ← Real.log_lt_log_iff (by positivity : (0 : ℝ) < 2 ^ (m+1)) (by positivity : (0 : ℝ) < 3 ^ (m+1-n)),
    Real.log_pow, Real.log_pow, Real.log_div (by norm_num) (by norm_num),
    Nat.cast_sub (by omega : n ≤ m+1)]
  constructor <;> intro H <;> linarith

private lemma lower (l : List ℕ) (h : ∀ p ∈ l, 3 ≤ p) :
    3 ^ l.length ≤ l.prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, pow_succ', List.prod_cons]
    exact Nat.mul_le_mul (h a (by simp)) (ih fun p hp => h p (by simp [hp]))

private lemma step {m n : ℕ} (h : n ≤ m) :
    N (m+1) n = N m n ↔ 2 ^ (m+1) < (3 : ℕ) ^ (m+1-n) := by
  let s := (counted m n).image (fun x => 2*x)
  have sc : s.card = N m n :=
    Finset.card_image_of_injective _ (fun x y e => by exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) e)
  have sub : s ⊆ counted (m+1) n := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    simp only [counted, Finset.mem_filter, Finset.mem_Icc] at hx ⊢
    rw [pow_succ, cardFactors_mul (by decide) (by omega : x ≠ 0),
      cardFactors_apply_prime Nat.prime_two]
    omega
  constructor
  · intro e
    by_contra! le
    have same : s = counted (m+1) n := Finset.eq_of_subset_of_card_le sub (by
      change N (m+1) n ≤ s.card
      rw [sc,e])
    have mem : 3 ^ (m+1-n) ∈ s := by
      rw [same]
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨show 0 < (3 : ℕ) ^ (m+1-n) by positivity, le⟩,
        cardFactors_apply_prime_pow Nat.prime_three⟩
    obtain ⟨x,_,hx⟩ := Finset.mem_image.mp mem
    exact (by decide : ¬ (2 : ℕ) ∣ 3) (Nat.prime_two.dvd_of_dvd_pow ⟨x,hx.symm⟩)
  · intro lt
    have rev : counted (m+1) n ⊆ s := by
      intro y hy
      simp only [counted, Finset.mem_filter, Finset.mem_Icc, pow_succ] at hy
      have dvd : 2 ∣ y := by
        by_contra no
        have b := lower y.primeFactorsList (by
          intro p hp
          have a := (Nat.prime_of_mem_primeFactorsList hp).two_le
          have ne : p ≠ 2 := by
            rintro rfl
            exact no (Nat.dvd_of_mem_primeFactorsList hp)
          omega)
        rw [Nat.prod_primeFactorsList (by omega), ← cardFactors_apply, hy.2] at b
        rw [pow_succ] at lt
        omega
      obtain ⟨x,rfl⟩ := dvd
      refine Finset.mem_image.mpr ⟨x,?_,rfl⟩
      rw [cardFactors_mul (by decide) (by omega : x ≠ 0),
        cardFactors_apply_prime Nat.prime_two] at hy
      simp only [counted, Finset.mem_filter, Finset.mem_Icc]
      omega
    rw [← sc, Finset.Subset.antisymm sub rev]
    rfl

theorem OMA.solution : type_of% @OMA.S_oeis_a052130_c2.main := by
  intro n m _ h
  constructor
  · exact fun H => (threshold h).mpr ((step h).mp (H (m+1) (by omega)))
  · intro t j hj
    induction j, hj using Nat.le_induction with
    | base => rfl
    | succ j hj ih =>
      exact ((step (h.trans hj)).mpr ((threshold (h.trans hj)).mp (t.trans hj))).trans ih

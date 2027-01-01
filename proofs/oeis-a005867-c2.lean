import OMAStatements.S_oeis_a005867_c2

namespace OMA.P_oeis_a005867_c2

open OMA.S_oeis_a005867_c2 Finset

section Rough
variable (M : ℕ)

/-- The predicate enumerated in the statement. -/
private def R (m : ℕ) : Prop := 0 < m ∧ m.Coprime M

private instance : DecidablePred (R M) := fun m => by unfold R; infer_instance

private lemma R_iff (hM : 2 ≤ M) (m : ℕ) : R M m ↔ M.Coprime m := by
  unfold R
  rw [Nat.coprime_comm]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  rcases Nat.eq_zero_or_pos m with rfl | h0
  · rw [Nat.coprime_zero_right] at h; omega
  · exact h0

private lemma R_add (hM : 2 ≤ M) (m : ℕ) : R M (M + m) ↔ R M m := by
  rw [R_iff M hM, R_iff M hM]; simp

private lemma R_sub (hM : 2 ≤ M) {m : ℕ} (h : m ≤ M) : R M (M - m) ↔ R M m := by
  rw [R_iff M hM, R_iff M hM]
  exact Nat.coprime_self_sub_right h

private lemma R_inf (hM : 2 ≤ M) : (setOf (R M)).Infinite := by
  refine Set.infinite_of_not_bddAbove ?_
  rintro ⟨B, hB⟩
  have h1 : R M (M * (B + 1) + 1) := by
    rw [R_iff M hM]; simp
  have := hB h1
  nlinarith

private lemma count_M (hM : 2 ≤ M) : Nat.count (R M) M = M.totient := by
  rw [Nat.count_eq_card_filter_range, Nat.totient]
  congr 1
  ext m
  simp only [mem_filter, R_iff M hM]

private lemma nth_shift (hM : 2 ≤ M) (k : ℕ) :
    Nat.nth (R M) (M.totient + k) = M + Nat.nth (R M) k := by
  have hk : R M (Nat.nth (R M) k) := Nat.nth_mem_of_infinite (R_inf M hM) k
  have h := Nat.nth_count (p := R M) ((R_add M hM _).2 hk)
  rw [Nat.count_add, count_M M hM] at h
  have e : Nat.count (fun i => R M (M + i)) (Nat.nth (R M) k) = k := by
    have : Nat.count (fun i => R M (M + i)) (Nat.nth (R M) k)
        = Nat.count (R M) (Nat.nth (R M) k) := by
      simp only [Nat.count_eq_card_filter_range, R_add M hM]
    rw [this, Nat.count_nth_of_infinite (R_inf M hM)]
  rw [e] at h
  exact h

private lemma nth_lt (hM : 2 ≤ M) {k : ℕ} (hk : k < M.totient) : Nat.nth (R M) k < M :=
  Nat.nth_lt_of_lt_count (by rwa [count_M M hM])

/-- Reflection m ↦ M - m reverses the residues below M. -/
private lemma nth_reflect (hM : 2 ≤ M) {k : ℕ} (hk : k < M.totient) :
    Nat.nth (R M) (M.totient - 1 - k) = M - Nat.nth (R M) k := by
  set y := Nat.nth (R M) k with hy
  have hyR : R M y := Nat.nth_mem_of_infinite (R_inf M hM) k
  have hyM : y < M := nth_lt M hM hk
  have hc : Nat.count (R M) y = k := Nat.count_nth_of_infinite (R_inf M hM) k
  have hsplit : Nat.count (R M) (M - y) + (k + 1) = M.totient := by
    have h1 : Nat.count (R M) (y + 1) = k + 1 := by
      rw [Nat.count_succ, hc, if_pos hyR]
    rw [← h1, ← count_M M hM]
    have h2 : Nat.count (R M) M = Nat.count (R M) (M - y) +
        Nat.count (fun i => R M (M - y + i)) y := by
      rw [← Nat.count_add]; congr 1; omega
    rw [h2]
    congr 1
    simp only [Nat.count_eq_card_filter_range]
    refine Finset.card_bij' (fun i _ => y - i) (fun i _ => y - i) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [mem_filter, mem_range] at hi ⊢
      have hpos := hi.2.1
      refine ⟨by omega, ?_⟩
      have : M - y + (y - i) = M - i := by omega
      rw [this]
      exact (R_sub M hM (by omega)).2 hi.2
    · intro i hi
      simp only [mem_filter, mem_range] at hi ⊢
      refine ⟨by omega, ?_⟩
      have h3 : M - (M - y + i) = y - i := by omega
      rw [← h3]
      exact (R_sub M hM (by omega)).2 hi.2
    · intro i hi
      simp only [mem_filter, mem_range] at hi
      omega
    · intro i hi
      simp only [mem_filter, mem_range] at hi
      omega
  have h := Nat.nth_count (p := R M) ((R_sub M hM hyM.le).2 hyR)
  rw [show Nat.count (R M) (M - y) = M.totient - 1 - k by omega] at h
  exact h

end Rough

private lemma prefix_totient (n : ℕ) : (primePrefix n).totient = period n := by
  induction n with
  | zero => simp [primePrefix, period]
  | succ n ih =>
    have hp : (Nat.nth Nat.Prime n).Prime := Nat.prime_nth_prime n
    have hcop : (primePrefix n).Coprime (Nat.nth Nat.Prime n) := by
      unfold primePrefix
      refine Nat.Coprime.prod_left fun i hi => ?_
      refine (Nat.coprime_primes (Nat.prime_nth_prime i) hp).2 ?_
      exact (Nat.nth_strictMono Nat.infinite_setOf_prime (mem_range.1 hi)).ne
    have e1 : primePrefix (n + 1) = primePrefix n * Nat.nth Nat.Prime n := prod_range_succ _ _
    have e2 : period (n + 1) = period n * (Nat.nth Nat.Prime n - 1) := prod_range_succ _ _
    rw [e1, e2, Nat.totient_mul hcop, ih, Nat.totient_prime hp]

private lemma prefix_two_le {n : ℕ} (hn : 1 ≤ n) : 2 ≤ primePrefix n := by
  have h1 : Nat.nth Nat.Prime 0 ∣ primePrefix n := dvd_prod_of_mem _ (mem_range.2 hn)
  have h2 : 0 < primePrefix n := prod_pos fun i _ => (Nat.prime_nth_prime i).pos
  exact (Nat.prime_nth_prime 0).two_le.trans (Nat.le_of_dvd h2 h1)

/-- The numerator: consecutive differences, closed up by 1 at both ends. -/
private noncomputable def c (u : ℕ → ℤ) (a i : ℕ) : ℤ :=
  if i = 0 ∨ i = a then 1 else if i < a then u i - u (i - 1) else 0

private lemma numerator (u : ℕ → ℤ) (a : ℕ) (T : ℤ) (ha : 0 < a) (h0 : u 0 = 1)
    (hs : ∀ k, u (a + k) = T + u k) (hl : u (a - 1) = T - 1) :
    (1 - PowerSeries.X - PowerSeries.X ^ a + PowerSeries.X ^ (a + 1)) * PowerSeries.mk u
      = PowerSeries.mk (c u a) := by
  have hf : (1 - PowerSeries.X - PowerSeries.X ^ a + PowerSeries.X ^ (a + 1)) * PowerSeries.mk u
      = PowerSeries.mk u - PowerSeries.X ^ 1 * PowerSeries.mk u
        - PowerSeries.X ^ a * PowerSeries.mk u + PowerSeries.X ^ (a + 1) * PowerSeries.mk u := by
    ring
  rw [hf]
  ext i
  simp only [map_add, map_sub, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_mk, c]
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp [h0, ha.ne']
  rcases lt_trichotomy i a with h | rfl | h
  · have h1 : ¬ a ≤ i := by omega
    have h2 : ¬ a + 1 ≤ i := by omega
    have h3 : 1 ≤ i := hi
    have h4 : ¬ (i = 0 ∨ i = a) := by omega
    simp [h1, h2, h3, h4, h]
  · have h2 : ¬ i + 1 ≤ i := by omega
    have h3 : 1 ≤ i := hi
    have := hs 0
    simp only [add_zero] at this
    simp [h2, h3, this, hl, h0]
  · have h1 : a ≤ i := by omega
    have h2 : a + 1 ≤ i := by omega
    have h3 : 1 ≤ i := hi
    have h4 : ¬ (i = 0 ∨ i = a) := by omega
    have h5 : ¬ i < a := by omega
    have e1 := hs (i - a)
    have e2 := hs (i - (a + 1))
    rw [show a + (i - a) = i by omega] at e1
    rw [show a + (i - (a + 1)) = i - 1 by omega] at e2
    simp only [h1, h2, h3, h4, h5, if_true, if_false, e1, e2]
    ring

end OMA.P_oeis_a005867_c2

open OMA.P_oeis_a005867_c2 OMA.S_oeis_a005867_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a005867_c2.main := by
  intro n hn
  have hM := prefix_two_le hn
  have ht := prefix_totient n
  have ha : 0 < period n := by rw [← ht]; exact Nat.totient_pos.2 (by omega)
  set M := primePrefix n with hMdef
  set a := period n with hadef
  let u : ℕ → ℤ := fun k => (Nat.nth (R M) k : ℤ)
  have hshift : ∀ k, u (a + k) = (M : ℤ) + u k := fun k => by
    have := nth_shift M hM k
    rw [ht] at this
    simp only [u, this]; push_cast; ring
  have hrefl : ∀ k, k < a → u (a - 1 - k) = (M : ℤ) - u k := fun k hk => by
    have h1 := nth_reflect M hM (k := k) (by rwa [ht])
    have h2 := nth_lt M hM (k := k) (by rwa [ht])
    rw [ht] at h1
    simp only [u, h1]
    rw [Nat.cast_sub h2.le]
  have h0 : u 0 = 1 := by
    have h1 : R M 1 := ⟨one_pos, Nat.coprime_one_left M⟩
    have h2 := Nat.nth_count h1
    have h3 : Nat.count (R M) 1 = 0 := by
      rw [Nat.count_succ, Nat.count_zero, if_neg (fun h => absurd h.1 (lt_irrefl 0))]
    rw [h3] at h2
    simp only [u, h2, Nat.cast_one]
  have hl : u (a - 1) = (M : ℤ) - 1 := by simpa [h0] using hrefl 0 ha
  refine ⟨∑ i ∈ Finset.range (a + 1), Polynomial.monomial i (c u a i), ?_⟩
  have hco : ∀ j, (∑ i ∈ Finset.range (a + 1), Polynomial.monomial i (c u a i)).coeff j
      = c u a j := by
    intro j
    simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq',
      Finset.mem_range]
    split_ifs with h
    · rfl
    · have h1 : ¬ (j = 0 ∨ j = a) := by omega
      have h2 : ¬ j < a := by omega
      simp [c, h1, h2]
  refine ⟨?_, ?_, ?_⟩
  · refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro j hj
      have h1 : ¬ (j = 0 ∨ j = a) := by omega
      have h2 : ¬ j < a := by omega
      rw [hco]; simp [c, h1, h2]
    · rw [hco]; simp [c]
  · intro i hi
    rw [hco, hco]
    by_cases h : i = 0 ∨ i = a
    · have h' : a - i = 0 ∨ a - i = a := by omega
      simp only [c, if_pos h, if_pos h']
    · have h' : ¬ (a - i = 0 ∨ a - i = a) := by omega
      have h1 : i < a := by omega
      have h2 : a - i < a := by omega
      simp only [c, if_neg h, if_neg h', if_pos h1, if_pos h2]
      have e1 := hrefl i h1
      have e2 := hrefl (i - 1) (by omega)
      rw [show a - 1 - i = a - i - 1 by omega] at e1
      rw [show a - 1 - (i - 1) = a - i by omega] at e2
      rw [e1, e2]; ring
  · have hnum := numerator u a M ha h0 hshift hl
    have hr : roughSeries n = PowerSeries.mk u := rfl
    rw [hr, hnum]
    ext j
    rw [PowerSeries.coeff_mk, Polynomial.coeff_coe, hco]

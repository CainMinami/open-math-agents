import OMAReductions.R_the_sharp_dimension_threshold_for_finite_k_ary_averaging_p_0027_R1_H1_R1_H2_R1
import Mathlib

-- Reduction of the bounded sufficiency band.
-- Thanks to @bigdegenenergy for the merged energy argument. The affine, safety,
-- initialization, packing and heavy-value lemmas below adapt that development.
-- The block transfer and the projective middle-band moves follow @yuka30240.

namespace OMA.R_the_sharp_dimension_threshold_for_finite_k_ary_averaging_p_0027_R1_H1_R1_H2_R1_H2_R1
open BigOperators
open OMA.S_the_sharp_dimension_threshold_for_finite_k_ary_averaging_p_0027
/-! Part 1: Affine invariance, integer moves, and quadratic energy -/

private lemma move_affine {n k : ℕ} (hk : k ≠ 0) (a b : ℚ) {x y : Fin n → ℚ}
    (h : Move k x y) :
    Move k (fun i => a * x i + b) (fun i => a * y i + b) := by
  obtain ⟨S, hS, rfl⟩ := h
  refine ⟨S, hS, ?_⟩
  funext i
  by_cases hi : i ∈ S
  · simp only [hi, ↓reduceIte]
    have hk' : (k : ℚ) ≠ 0 := by exact_mod_cast hk
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, hS, nsmul_eq_mul]
    field_simp
  · simp only [hi, ↓reduceIte]

private lemma reach_affine {n k : ℕ} (hk : k ≠ 0) (a b : ℚ) {x y : Fin n → ℚ}
    (h : Relation.ReflTransGen (Move k) x y) :
    Relation.ReflTransGen (Move k) (fun i => a * x i + b) (fun i => a * y i + b) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hm ih => exact Relation.ReflTransGen.tail ih (move_affine hk a b hm)

private lemma mixable_of_affine {n k : ℕ} (hk : k ≠ 0) (a b : ℚ) (x : Fin n → ℚ)
    (h : Mixable k (fun i => a * x i + b)) (ha : a ≠ 0) : Mixable k x := by
  obtain ⟨y, hxy, hy⟩ := h
  have hback := reach_affine hk a⁻¹ (-(a⁻¹ * b)) hxy
  have hx : (fun i => a⁻¹ * (a * x i + b) + -(a⁻¹ * b)) = x := by
    funext i; field_simp; ring
  rw [hx] at hback
  exact ⟨fun i => a⁻¹ * y i + -(a⁻¹ * b), hback, fun i j => by dsimp only; rw [hy i j]⟩

private def intAvg {n : ℕ} (k : ℕ) (E : Fin n → ℤ) (S : Finset (Fin n)) : Fin n → ℤ :=
  fun i => if i ∈ S then (∑ j ∈ S, E j) / k else E i

private def energy {n : ℕ} (E : Fin n → ℤ) : ℕ :=
  ∑ i : Fin n, (E i).natAbs ^ 2

private def mult {n : ℕ} (E : Fin n → ℤ) (v : ℤ) : ℕ :=
  (Finset.univ.filter fun i => E i = v).card

private def heavy {n : ℕ} (k : ℕ) (E : Fin n → ℤ) : Finset ℤ :=
  (Finset.univ.image E).filter fun v => k ≤ mult E v

private lemma mem_heavy {n k : ℕ} {E : Fin n → ℤ} (hk : 0 < k) {v : ℤ} :
    v ∈ heavy k E ↔ k ≤ mult E v := by
  simp only [heavy, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    have hpos : 0 < (Finset.univ.filter fun i => E i = v).card := by unfold mult at h; omega
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
    exact ⟨i, (Finset.mem_filter.mp hi).2⟩

private lemma intAvg_move {n k : ℕ} (hk : k ≠ 0) (E : Fin n → ℤ) (S : Finset (Fin n))
    (hS : S.card = k) (hdvd : (k : ℤ) ∣ ∑ j ∈ S, E j) :
    Move k (fun i => (E i : ℚ)) (fun i => (intAvg k E S i : ℚ)) := by
  refine ⟨S, hS, ?_⟩
  funext i
  simp only [intAvg]
  split_ifs
  · obtain ⟨m, hm⟩ := hdvd
    have hq : (∑ j ∈ S, E j) / (k : ℤ) = m := by
      rw [hm, Int.mul_ediv_cancel_left _ (by exact_mod_cast hk)]
    rw [hq]
    have hsum : ∑ j ∈ S, (E j : ℚ) = (k : ℚ) * (m : ℚ) := by
      have : ((∑ j ∈ S, E j : ℤ) : ℚ) = ((k : ℤ) * m : ℤ) := by exact_mod_cast hm
      push_cast at this
      exact this
    have hk' : (k : ℚ) ≠ 0 := by exact_mod_cast hk
    rw [hsum]
    field_simp
  · rfl

private lemma intAvg_sum {n k : ℕ} (hk : k ≠ 0) (E : Fin n → ℤ) (S : Finset (Fin n))
    (hS : S.card = k) (hdvd : (k : ℤ) ∣ ∑ j ∈ S, E j) :
    ∑ i, intAvg k E S i = ∑ i, E i := by
  obtain ⟨m, hm⟩ := hdvd
  have hq : (∑ j ∈ S, E j) / (k : ℤ) = m := by
    rw [hm, Int.mul_ediv_cancel_left _ (by exact_mod_cast hk)]
  rw [← Finset.sum_add_sum_compl S, ← Finset.sum_add_sum_compl S (f := E)]
  have h1 : ∑ i ∈ S, intAvg k E S i = ∑ j ∈ S, E j := by
    rw [Finset.sum_congr rfl (g := fun _ => m) (fun i hi => by simp only [intAvg, hi, ↓reduceIte, hq]),
      Finset.sum_const, hS, nsmul_eq_mul, hm]
  have h2 : ∑ i ∈ Sᶜ, intAvg k E S i = ∑ i ∈ Sᶜ, E i :=
    Finset.sum_congr rfl (fun i hi => by simp only [intAvg, Finset.mem_compl.mp hi, ↓reduceIte])
  rw [h1, h2]

private lemma intAvg_energy_lt {n k : ℕ} (hk : k ≠ 0) (E : Fin n → ℤ) (S : Finset (Fin n))
    (hS : S.card = k) (hdvd : (k : ℤ) ∣ ∑ j ∈ S, E j)
    (hnc : ∃ i ∈ S, E i ≠ (∑ j ∈ S, E j) / k) :
    energy (intAvg k E S) < energy E := by
  set m : ℤ := (∑ j ∈ S, E j) / k with hm_def
  have hkm : (k : ℤ) * m = ∑ j ∈ S, E j := by
    obtain ⟨q, hq⟩ := hdvd
    rw [hm_def, hq, Int.mul_ediv_cancel_left _ (by exact_mod_cast hk)]
  suffices hlt : ((energy (intAvg k E S) : ℕ) : ℤ) < ((energy E : ℕ) : ℤ) by exact_mod_cast hlt
  have hcast : ∀ f : Fin n → ℤ, ((energy f : ℕ) : ℤ) = ∑ i : Fin n, (f i) ^ 2 := by
    intro f
    unfold energy
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Nat.cast_pow]
    rcases Int.natAbs_eq (f i) with h | h
    · exact congrArg (· ^ 2) h.symm
    · have h' : (f i) ^ 2 = (-((f i).natAbs : ℤ)) ^ 2 := congrArg (· ^ 2) h
      rw [h']; ring
  rw [hcast, hcast, ← Finset.sum_add_sum_compl S, ← Finset.sum_add_sum_compl S (f := fun i => (E i) ^ 2)]
  have hcompl : ∑ i ∈ Sᶜ, (intAvg k E S i) ^ 2 = ∑ i ∈ Sᶜ, (E i) ^ 2 :=
    Finset.sum_congr rfl (fun i hi => by simp only [intAvg, Finset.mem_compl.mp hi, ↓reduceIte])
  rw [hcompl]
  have hS_new : ∑ i ∈ S, (intAvg k E S i) ^ 2 = (k : ℤ) * m ^ 2 := by
    rw [Finset.sum_congr rfl (g := fun _ => m ^ 2)
      (fun i hi => by simp only [intAvg, hi, ↓reduceIte, hm_def]),
      Finset.sum_const, hS, nsmul_eq_mul]
  rw [hS_new]
  have hdiff : ∑ i ∈ S, (E i) ^ 2 - (k : ℤ) * m ^ 2 = ∑ i ∈ S, (E i - m) ^ 2 := by
    have h1 : ∑ i ∈ S, (E i - m) ^ 2 =
        ∑ i ∈ S, (E i) ^ 2 - 2 * m * (∑ i ∈ S, E i) + (k : ℤ) * m ^ 2 := by
      have : ∀ i ∈ S, (E i - m) ^ 2 = (E i) ^ 2 - 2 * m * E i + m ^ 2 := fun i _ => by ring
      rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, Finset.sum_const, hS, nsmul_eq_mul]
    rw [h1, ← hkm]
    ring
  obtain ⟨i₀, hi₀, hne⟩ := hnc
  have hpos : (0 : ℤ) < ∑ i ∈ S, (E i - m) ^ 2 := by
    have hterm : (0 : ℤ) < (E i₀ - m) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    have hge := Finset.single_le_sum (f := fun i => (E i - m) ^ 2) (fun i _ => sq_nonneg _) hi₀
    linarith
  linarith

private lemma intAvg_mult_eq {n k : ℕ} (E : Fin n → ℤ) (S : Finset (Fin n)) (v : ℤ)
    (hv : v = (∑ j ∈ S, E j) / k) :
    k ≤ S.card → k ≤ mult (intAvg k E S) v := by
  intro hS
  unfold mult
  have hsub : S ⊆ Finset.univ.filter fun i => intAvg k E S i = v := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, intAvg, hi, ↓reduceIte, hv]
  exact hS.trans (Finset.card_le_card hsub)

private lemma intAvg_mult_ge_sdiff {n k : ℕ} (E : Fin n → ℤ) (S : Finset (Fin n)) (v : ℤ) :
    ((Finset.univ.filter fun i => E i = v) \ S).card ≤ mult (intAvg k E S) v := by
  unfold mult
  apply Finset.card_le_card
  intro i hi
  rw [Finset.mem_sdiff, Finset.mem_filter] at hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [intAvg, hi.2, hi.1.2]⟩

private lemma intAvg_mult_ge_sub {n k : ℕ} (E : Fin n → ℤ) (S : Finset (Fin n)) (v : ℤ) :
    mult E v - (S.filter fun i => E i = v).card ≤ mult (intAvg k E S) v := by
  have h1 := intAvg_mult_ge_sdiff (k := k) E S v
  have h2 : ((Finset.univ.filter fun i => E i = v) \ S).card =
      mult E v - (S.filter fun i => E i = v).card := by
    have heq : (Finset.univ.filter fun i => E i = v) ∩ S = S.filter fun i => E i = v := by
      ext i; simp [and_comm]
    have hcard := Finset.card_sdiff_add_card_inter (Finset.univ.filter fun i => E i = v) S
    rw [heq] at hcard
    unfold mult
    omega
  omega

private lemma intAvg_mult_ge_of_disjoint {n k : ℕ} (E : Fin n → ℤ) (S : Finset (Fin n)) (v : ℤ)
    (hdis : ∀ i ∈ S, E i ≠ v) :
    mult E v ≤ mult (intAvg k E S) v := by
  have h := intAvg_mult_ge_sub (k := k) E S v
  have h0 : (S.filter fun i => E i = v).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact hdis
  omega

/-! Part 2: Dangerous primes, legality, and safety lemmas -/

private def dangerPrimes (k n : ℕ) : Finset ℕ :=
  n.primeFactors.filter (fun p => ¬ p ∣ k)

private def Legal (k n : ℕ) (E : Fin n → ℤ) : Prop :=
  ∀ p ∈ dangerPrimes k n, ∃ i j : Fin n, ¬ (p : ℤ) ∣ E i - E j

private lemma legal_init {k n : ℕ} (_hk : 3 ≤ k) (hn : 0 < n)
    (x : Fin n → ℚ) (hx : ∃ i j, x i ≠ x j) (v : Fin n → ℤ)
    (hv : IsPrimitiveVector x v) (hrad : rad (G v) ∣ k) :
    (∑ i : Fin n, (k : ℤ) * v i) = 0 ∧ Legal k n (fun i => (k : ℤ) * v i) := by
  obtain ⟨⟨c, hc0, hc⟩, _⟩ := hv
  have hsumv : ∑ i : Fin n, v i = 0 := by
    have hmean_sum : ∑ i : Fin n, (x i - mean x) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mean]
      have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
      field_simp
      ring
    have hcv : c * (∑ i : Fin n, (v i : ℚ)) = 0 := by
      rw [Finset.mul_sum]
      calc ∑ i, c * (v i : ℚ) = ∑ i, (x i - mean x) := Finset.sum_congr rfl (fun i _ => (hc i).symm)
        _ = 0 := hmean_sum
    have hq : ∑ i : Fin n, (v i : ℚ) = 0 := (mul_eq_zero.mp hcv).resolve_left hc0
    exact_mod_cast hq
  refine ⟨by rw [← Finset.mul_sum, hsumv, mul_zero], ?_⟩
  intro p hp
  rw [dangerPrimes, Finset.mem_filter, Nat.mem_primeFactors] at hp
  obtain ⟨⟨hp_prime, _, _⟩, hpk⟩ := hp
  by_contra hall
  push Not at hall
  have hvdvd : ∀ i j : Fin n, (p : ℤ) ∣ v i - v j := by
    intro i j
    have h1 : (p : ℤ) ∣ (k : ℤ) * (v i - v j) := by
      have := hall i j
      rwa [← mul_sub] at this
    have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp_prime
    rcases hpz.dvd_or_dvd h1 with h | h
    · exact absurd (Int.natCast_dvd_natCast.mp h) hpk
    · exact h
  have hpG : p ∣ G v := by
    unfold G
    apply Finset.dvd_gcd
    intro q _
    exact Int.natCast_dvd.mp (hvdvd q.1 q.2)
  have hGne : G v ≠ 0 := by
    obtain ⟨i, j, hij⟩ := hx
    have hvne : v i ≠ v j := by
      intro h
      apply hij
      have h1 := hc i
      have h2 := hc j
      rw [h] at h1
      linarith
    have hpos : 0 < (v i - v j).natAbs := Int.natAbs_pos.mpr (sub_ne_zero.mpr hvne)
    intro h0
    have hd : G v ∣ (v i - v j).natAbs :=
      Finset.gcd_dvd (f := fun q : Fin n × Fin n => (v q.1 - v q.2).natAbs) (Finset.mem_univ (i, j))
    rw [h0] at hd
    exact hpos.ne' (zero_dvd_iff.mp hd)
  have hpmem : p ∈ (G v).primeFactors := Nat.mem_primeFactors.mpr ⟨hp_prime, hpG, hGne⟩
  have hprad : p ∣ rad (G v) := Finset.dvd_prod_of_mem _ hpmem
  exact hpk (hprad.trans hrad)

/-- Rule S1: If two untouched entries are incongruent mod every dangerous prime, the move is safe. -/
private lemma legal_of_two_untouched {k n : ℕ} (E : Fin n → ℤ) (S : Finset (Fin n))
    (h : ∀ p ∈ dangerPrimes k n, ∃ i ∉ S, ∃ j ∉ S, ¬ (p : ℤ) ∣ E i - E j) :
    Legal k n (intAvg k E S) := by
  intro p hp
  obtain ⟨i, hi, j, hj, hndvd⟩ := h p hp
  exact ⟨i, j, by simpa [intAvg, hi, hj] using hndvd⟩

/-- Rule S2: If at most one entry of `S` lacks an equal untouched copy outside `S`, the move is safe. -/
private lemma legal_of_at_most_one_unique {k n : ℕ} (hk : k ≠ 0) (E : Fin n → ℤ)
    (S : Finset (Fin n)) (hS : S.card = k) (hdvd : (k : ℤ) ∣ ∑ j ∈ S, E j)
    (hleg : Legal k n E)
    (huniq : ∃ i₀ : Fin n, ∀ i ∈ S, i ≠ i₀ → ∃ j ∉ S, E j = E i) :
    Legal k n (intAvg k E S) := by
  obtain ⟨i₀, hi₀⟩ := huniq
  set m : ℤ := (∑ j ∈ S, E j) / k with hm_def
  have hkm : (k : ℤ) * m = ∑ j ∈ S, E j := by
    obtain ⟨q, hq⟩ := hdvd
    rw [hm_def, hq, Int.mul_ediv_cancel_left _ (by exact_mod_cast hk)]
  intro p hp
  by_contra hall
  push Not at hall
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a₀, ha₀⟩ := hSne
  have hEa₀ : intAvg k E S a₀ = m := by simp only [intAvg, ha₀, ↓reduceIte, hm_def]
  have hall_m : ∀ a : Fin n, (p : ℤ) ∣ intAvg k E S a - m := fun a => hEa₀ ▸ hall a a₀
  have hout : ∀ j ∉ S, (p : ℤ) ∣ E j - m := fun j hj => by
    have := hall_m j
    simpa [intAvg, hj] using this
  have hin_ne : ∀ i ∈ S, i ≠ i₀ → (p : ℤ) ∣ E i - m := by
    intro i hi hne
    obtain ⟨j, hj, hji⟩ := hi₀ i hi hne
    rw [← hji]
    exact hout j hj
  have hallE : ∀ a : Fin n, (p : ℤ) ∣ E a - m := by
    intro a
    by_cases ha : a ∈ S
    · by_cases ha0 : a = i₀
      · subst ha0
        have hsum_zero : ∑ i ∈ S, (E i - m) = 0 := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, hS, nsmul_eq_mul, hkm, sub_self]
        have hsplit : (E a - m) + ∑ i ∈ S.erase a, (E i - m) = 0 := by
          rw [Finset.add_sum_erase S (fun i => E i - m) ha, hsum_zero]
        have hrest : (p : ℤ) ∣ ∑ i ∈ S.erase a, (E i - m) :=
          Finset.dvd_sum fun i hi => hin_ne i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi)
        have hneg : E a - m = -(∑ i ∈ S.erase a, (E i - m)) := by linarith
        rw [hneg]
        exact dvd_neg.mpr hrest
      · exact hin_ne a ha ha0
    · exact hout a ha
  obtain ⟨i, j, hij⟩ := hleg p hp
  apply hij
  have : E i - E j = (E i - m) - (E j - m) := by ring
  rw [this]
  exact dvd_sub (hallE i) (hallE j)

/-- Rule S3: Removing at most `(dangerPrimes k n).card` elements from any pool `U` yields a pool
`U'` such that every `k`-subset `S ⊆ U'` is safe for `E`. -/
private lemma exists_safe_pool {k n : ℕ} (h2k : 2 * k < n) (E : Fin n → ℤ) (hleg : Legal k n E)
    (U : Finset (Fin n)) :
    ∃ U' ⊆ U, U.card - (dangerPrimes k n).card ≤ U'.card ∧
      ∀ S ⊆ U', S.card = k →
        ∀ p ∈ dangerPrimes k n, ∃ i ∉ S, ∃ j ∉ S, ¬ (p : ℤ) ∣ E i - E j := by
  classical
  -- For each dangerous prime `p`, pick at most one witness in `U` to exclude.
  let chooseW : ℕ → Finset (Fin n) := fun p =>
    if hp : p ∈ dangerPrimes k n then
      if hdom : ∃ r : ZMod p, n - k ≤ (Finset.univ.filter fun i : Fin n => (E i : ZMod p) = r).card then
        let r := hdom.choose
        let exc := Finset.univ.filter fun i : Fin n => (E i : ZMod p) ≠ r
        if hex : ∃ w ∈ exc, w ∉ U then ∅
        else
          if hne : exc.Nonempty then {hne.choose} else ∅
      else ∅
    else ∅
  have hW_card : ∀ p, (chooseW p).card ≤ 1 := by
    intro p
    dsimp only [chooseW]
    split_ifs <;> simp
  let W : Finset (Fin n) := (dangerPrimes k n).biUnion chooseW
  have hW_le : W.card ≤ (dangerPrimes k n).card := by
    calc W.card ≤ ∑ p ∈ dangerPrimes k n, (chooseW p).card := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ dangerPrimes k n, 1 := Finset.sum_le_sum (fun p _ => hW_card p)
      _ = (dangerPrimes k n).card := by simp
  refine ⟨U \ W, Finset.sdiff_subset, ?_, ?_⟩
  · have := Finset.le_card_sdiff W U
    omega
  · intro S hSU' hS p hp
    have hprime : p.Prime := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1
    have : NeZero p := ⟨hprime.ne_zero⟩
    by_cases hdom : ∃ r : ZMod p, n - k ≤ (Finset.univ.filter fun i : Fin n => (E i : ZMod p) = r).card
    · set r := hdom.choose
      have hr_card : n - k ≤ (Finset.univ.filter fun i : Fin n => (E i : ZMod p) = r).card := hdom.choose_spec
      set exc := Finset.univ.filter fun i : Fin n => (E i : ZMod p) ≠ r
      have hexc_ne : exc.Nonempty := by
        obtain ⟨i, j, hij⟩ := hleg p hp
        have hne : (E i : ZMod p) ≠ (E j : ZMod p) := by
          intro h
          apply hij
          exact (ZMod.intCast_eq_intCast_iff_dvd_sub (E j) (E i) p).mp h.symm
        by_cases hi : (E i : ZMod p) = r
        · exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hne (hi.trans h.symm)⟩⟩
        · exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
      -- Find `w ∈ exc` with `w ∉ S`.
      have hw_ex : ∃ w ∈ exc, w ∉ S := by
        by_cases hex : ∃ w ∈ exc, w ∉ U
        · obtain ⟨w, hw1, hw2⟩ := hex
          exact ⟨w, hw1, fun h => hw2 (Finset.sdiff_subset (hSU' h))⟩
        · refine ⟨hexc_ne.choose, hexc_ne.choose_spec, fun h => ?_⟩
          have hnotW : hexc_ne.choose ∉ W := (Finset.mem_sdiff.mp (hSU' h)).2
          apply hnotW
          refine Finset.mem_biUnion.mpr ⟨p, hp, ?_⟩
          dsimp only [chooseW]
          rw [dif_pos hp, dif_pos hdom, dif_neg hex, dif_pos hexc_ne]
          exact Finset.mem_singleton_self _
      obtain ⟨w, hw_exc, hwS⟩ := hw_ex
      -- Find `j ∉ S` with `(E j : ZMod p) = r`.
      have hj_ex : ∃ j ∉ S, (E j : ZMod p) = r := by
        have hlt : S.card < (Finset.univ.filter fun i : Fin n => (E i : ZMod p) = r).card := by omega
        obtain ⟨j, hj1, hj2⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        exact ⟨j, hj2, (Finset.mem_filter.mp hj1).2⟩
      obtain ⟨j, hjS, hjr⟩ := hj_ex
      refine ⟨w, hwS, j, hjS, ?_⟩
      intro hdvd
      have heq : (E w : ZMod p) = (E j : ZMod p) :=
        ((ZMod.intCast_eq_intCast_iff_dvd_sub (E j) (E w) p).mpr hdvd).symm
      exact (Finset.mem_filter.mp hw_exc).2 (heq.trans hjr)
    · push Not at hdom
      have hSc_ne : Sᶜ.Nonempty := Finset.card_pos.mp (by rw [Finset.card_compl, Fintype.card_fin, hS]; omega)
      obtain ⟨i, hi⟩ := hSc_ne
      set r : ZMod p := (E i : ZMod p)
      have hlt : (Finset.univ.filter fun j : Fin n => (E j : ZMod p) = r).card < Sᶜ.card := by
        rw [Finset.card_compl, Fintype.card_fin, hS]
        exact hdom r
      obtain ⟨j, hjSc, hjnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      refine ⟨i, Finset.mem_compl.mp hi, j, Finset.mem_compl.mp hjSc, ?_⟩
      intro hdvd
      apply hjnot
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      exact (ZMod.intCast_eq_intCast_iff_dvd_sub (E j) (E i) p).mpr hdvd

private def Ready {n : ℕ} (k : ℕ) (E : Fin n → ℤ) : Prop :=
  2 ≤ (heavy k E).card ∨ ∃ b, k ≤ mult E b ∧ mult E b < 2*k

private def Progress {n : ℕ} (k : ℕ) (E : Fin n → ℤ) : Prop :=
  Mixable k (fun i => (E i : ℚ)) ∨
    ∃ F : Fin n → ℤ, Move k (fun i => (E i : ℚ)) (fun i => (F i : ℚ)) ∧
      ∑ i, F i = 0 ∧ Legal k n F ∧ energy F < energy E ∧ Ready k F

private lemma mult_upper {k n : ℕ} (E : Fin n → ℤ) (S : Finset (Fin n)) (m : ℤ)
    (hS : S.card = k) : mult (intAvg k E S) m ≤ mult E m + k := by
  have h : (Finset.univ.filter fun i => intAvg k E S i = m) ⊆
      (Finset.univ.filter fun i => E i = m) ∪ S := by
    intro i hi
    by_cases hiS : i ∈ S
    · exact Finset.mem_union_right _ hiS
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [intAvg,hiS] using (Finset.mem_filter.mp hi).2⟩)
  have := (Finset.card_le_card h).trans (Finset.card_union_le _ _)
  rwa [hS] at this

private lemma fresh_ready {k n : ℕ} (E : Fin n → ℤ) (S : Finset (Fin n)) {m : ℤ}
    (hS : S.card = k) (hm : (∑ j ∈ S, E j) / (k : ℤ) = m) (hl : mult E m < k) :
    Ready k (intAvg k E S) := by
  have := mult_upper E S m hS
  exact Or.inr ⟨m, intAvg_mult_eq E S m hm.symm hS.ge, by omega⟩
private lemma init_ready {k n : ℕ} (hk : 3 ≤ k)
    (hn : 2*k < n) (hcap : k + (dangerPrimes k n).card ≤ n)
    (E : Fin n → ℤ) (hsum : ∑ i, E i = 0) (hleg : Legal k n E)
    (hdiv : ∀ i, (k : ℤ) ∣ E i) (hnc : ∃ i j, E i ≠ E j) :
    ∃ E₁ : Fin n → ℤ,
      Relation.ReflTransGen (Move k) (fun i => (E i : ℚ)) (fun i => (E₁ i : ℚ)) ∧
      ∑ i, E₁ i = 0 ∧ Legal k n E₁ ∧ Ready k E₁ := by
  have hk0 : k ≠ 0 := by omega
  have h2k : 2 * k < n := by omega
  by_cases h2 : 2 ≤ (heavy k E).card
  · exact ⟨E, Relation.ReflTransGen.refl, hsum, hleg, Or.inl h2⟩
  · by_cases h1 : (heavy k E).card = 1
    · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
      have ha_mult : k ≤ mult E a := (mem_heavy (by omega)).mp (ha ▸ Finset.mem_singleton_self a)
      by_cases hbig : 2 * k - 1 ≤ mult E a
      · -- Subcase I2a: pick `k - 1` copies of `a` and one entry `≠ a`.
        have hex : ∃ i₀ : Fin n, E i₀ ≠ a := by
          obtain ⟨i, j, hij⟩ := hnc
          by_cases hi : E i = a
          · exact ⟨j, fun h => hij (hi.trans h.symm)⟩
          · exact ⟨i, hi⟩
        obtain ⟨i₀, hi₀⟩ := hex
        obtain ⟨Ta, hTa, hTac⟩ := Finset.exists_subset_card_eq
          (s := Finset.univ.filter fun i => E i = a) (n := k - 1) (by unfold mult at hbig; omega)
        have hi₀Ta : i₀ ∉ Ta := fun h => hi₀ (Finset.mem_filter.mp (hTa h)).2
        let S : Finset (Fin n) := insert i₀ Ta
        have hS : S.card = k := by rw [Finset.card_insert_of_notMem hi₀Ta, hTac]; omega
        have hdvd : (k : ℤ) ∣ ∑ j ∈ S, E j := Finset.dvd_sum (fun j _ => hdiv j)
        set m : ℤ := (∑ j ∈ S, E j) / k with hm_def
        have hkm : (k : ℤ) * m = ∑ j ∈ S, E j := by
          obtain ⟨q, hq⟩ := hdvd
          rw [hm_def, hq, Int.mul_ediv_cancel_left _ (by exact_mod_cast hk0)]
        have hma : m ≠ a := by
          intro h
          have hsumS : ∑ j ∈ S, E j = E i₀ + ((k - 1 : ℕ) : ℤ) * a := by
            rw [Finset.sum_insert hi₀Ta,
              Finset.sum_congr rfl (fun j hj => (Finset.mem_filter.mp (hTa hj)).2),
              Finset.sum_const, hTac, nsmul_eq_mul]
          rw [h, hsumS, Nat.cast_sub (by omega), Nat.cast_one] at hkm
          apply hi₀
          linarith
        have hleg' : Legal k n (intAvg k E S) := by
          refine legal_of_at_most_one_unique hk0 E S hS hdvd hleg ⟨i₀, fun i hi hne => ?_⟩
          have hiTa : i ∈ Ta := (Finset.mem_insert.mp hi).resolve_left hne
          have hlt : S.card < (Finset.univ.filter fun j => E j = a).card := by
            unfold mult at hbig; omega
          obtain ⟨j, hj1, hj2⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
          exact ⟨j, hj2, (Finset.mem_filter.mp hj1).2.trans (Finset.mem_filter.mp (hTa hiTa)).2.symm⟩
        have hmult_a : k ≤ mult (intAvg k E S) a := by
          have hle := intAvg_mult_ge_sub (k := k) E S a
          have hfilt : (S.filter fun i => E i = a).card ≤ k - 1 := by
            have hsub : (S.filter fun i => E i = a) ⊆ Ta := by
              intro i hi
              rw [Finset.mem_filter] at hi
              rcases Finset.mem_insert.mp hi.1 with rfl | h
              · exact absurd hi.2 hi₀
              · exact h
            exact (Finset.card_le_card hsub).trans hTac.le
          omega
        have hmult_m : k ≤ mult (intAvg k E S) m := intAvg_mult_eq E S m rfl (by omega)
        have h2h : 2 ≤ (heavy k (intAvg k E S)).card := by
          have hsub : ({a, m} : Finset ℤ) ⊆ heavy k (intAvg k E S) := by
            intro v hv
            rw [mem_heavy (by omega)]
            rcases Finset.mem_insert.mp hv with rfl | hv
            · exact hmult_a
            · rw [Finset.mem_singleton.mp hv]; exact hmult_m
          have hpair : ({a, m} : Finset ℤ).card = 2 := Finset.card_pair hma.symm
          exact hpair ▸ Finset.card_le_card hsub
        exact ⟨intAvg k E S, Relation.ReflTransGen.single (intAvg_move hk0 E S hS hdvd),
          by rw [intAvg_sum hk0 E S hS hdvd, hsum], hleg', Or.inl h2h⟩

      · exact ⟨E,.refl,hsum,hleg,Or.inr ⟨a,ha_mult,by omega⟩⟩
    · -- Case I3: `heavy k E = ∅`, make one safe move.
      have h0 : ∀ v : ℤ, mult E v < k := by
        intro v
        by_contra h
        have hmem : v ∈ heavy k E := (mem_heavy (by omega)).mpr (by omega)
        have hpos : 0 < (heavy k E).card := Finset.card_pos.mpr ⟨v, hmem⟩
        omega
      obtain ⟨U1', _, hU1'c, hU1'safe⟩ := exists_safe_pool h2k E hleg Finset.univ
      have hU1'k : k ≤ U1'.card := by
        rw [Finset.card_univ, Fintype.card_fin] at hU1'c; omega
      obtain ⟨S1, hS1U', hS1⟩ := Finset.exists_subset_card_eq hU1'k
      have hdvd1 : (k : ℤ) ∣ ∑ j ∈ S1, E j := Finset.dvd_sum (fun j _ => hdiv j)
      let E1 := intAvg k E S1
      have hm1 : Move k (fun i => (E i : ℚ)) (fun i => (E1 i : ℚ)) := intAvg_move hk0 E S1 hS1 hdvd1
      have hsum1 : ∑ i, E1 i = 0 := by rw [intAvg_sum hk0 E S1 hS1 hdvd1, hsum]
      have hleg1 : Legal k n E1 := legal_of_two_untouched E S1 (hU1'safe S1 hS1U' hS1)
      set a : ℤ := (∑ j ∈ S1, E j) / k with ha_def

      exact ⟨E1,.single hm1,hsum1,hleg1,fresh_ready E S1 hS1 (m := a) rfl (h0 _)⟩

/-- Helper A: Mix two heavy values whose difference shares a factor `g > 1` with `k`. -/
private lemma step_nonunit {k n : ℕ} (hk : 3 ≤ k) (E : Fin n → ℤ)
    (hsum : ∑ i, E i = 0) (hleg : Legal k n E)
    {a b : ℤ} (hab : a ≠ b) (ha : k ≤ mult E a) (hb : k ≤ mult E b)
    (hg : 1 < Int.gcd (a - b) k) :
    let g : ℕ := Int.gcd (a - b) k
    let c : ℤ := b + (a - b) / (g : ℤ)
    ∃ E' : Fin n → ℤ,
      Move k (fun i => (E i : ℚ)) (fun i => (E' i : ℚ)) ∧
      ∑ i, E' i = 0 ∧ Legal k n E' ∧ energy E' < energy E ∧
      c ≠ a ∧ c ≠ b ∧ k ≤ mult E' c ∧
      mult E b - (k - k / g) ≤ mult E' b ∧
      (∀ w : ℤ, w ≠ a → w ≠ b → mult E w ≤ mult E' w) ∧ mult E' c ≤ mult E c + k := by
  intro g c
  have hk0 : k ≠ 0 := by omega
  have hgk : g ∣ k := Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right (a - b) k)
  have hgab : (g : ℤ) ∣ a - b := Int.gcd_dvd_left (a - b) k
  have hgpos : 0 < g := by omega
  have hgle : g ≤ k := Nat.le_of_dvd (by omega) hgk
  set t : ℕ := k / g with ht_def
  have htg : t * g = k := Nat.div_mul_cancel hgk
  have ht1 : 1 ≤ t := Nat.div_pos hgle hgpos
  have htk : t < k := by nlinarith
  obtain ⟨Sa, hSa_sub, hSa_card⟩ := Finset.exists_subset_card_eq
    (s := Finset.univ.filter fun i => E i = a) (n := t) (by unfold mult at ha; omega)
  obtain ⟨Sb, hSb_sub, hSb_card⟩ := Finset.exists_subset_card_eq
    (s := Finset.univ.filter fun i => E i = b) (n := k - t) (by unfold mult at hb; omega)
  have hdis : Disjoint Sa Sb := by
    rw [Finset.disjoint_left]
    intro i hia hib
    exact hab ((Finset.mem_filter.mp (hSa_sub hia)).2.symm.trans (Finset.mem_filter.mp (hSb_sub hib)).2)
  let S : Finset (Fin n) := Sa ∪ Sb
  have hS_card : S.card = k := by
    rw [Finset.card_union_of_disjoint hdis, hSa_card, hSb_card]; omega
  obtain ⟨q, hq⟩ := hgab
  have hq_div : (a - b) / (g : ℤ) = q := by
    rw [hq, Int.mul_ediv_cancel_left _ (by exact_mod_cast hgpos.ne')]
  have hc_eq : c = b + q := by dsimp only [c]; rw [hq_div]
  have hsumS : ∑ i ∈ S, E i = (k : ℤ) * c := by
    rw [Finset.sum_union hdis]
    have h1 : ∑ i ∈ Sa, E i = (t : ℤ) * a := by
      rw [Finset.sum_congr rfl (fun i hi => (Finset.mem_filter.mp (hSa_sub hi)).2),
        Finset.sum_const, hSa_card, nsmul_eq_mul]
    have h2 : ∑ i ∈ Sb, E i = ((k - t : ℕ) : ℤ) * b := by
      rw [Finset.sum_congr rfl (fun i hi => (Finset.mem_filter.mp (hSb_sub hi)).2),
        Finset.sum_const, hSb_card, nsmul_eq_mul]
    rw [h1, h2, Nat.cast_sub (by omega), hc_eq]
    have htg' : (t : ℤ) * (g : ℤ) = (k : ℤ) := by exact_mod_cast htg
    calc (t : ℤ) * a + ((k : ℤ) - t) * b = (k : ℤ) * b + (t : ℤ) * (a - b) := by ring
      _ = (k : ℤ) * b + (t : ℤ) * ((g : ℤ) * q) := by rw [hq]
      _ = (k : ℤ) * b + ((t : ℤ) * (g : ℤ)) * q := by ring
      _ = (k : ℤ) * (b + q) := by rw [htg']; ring
  have hdvd : (k : ℤ) ∣ ∑ i ∈ S, E i := ⟨c, hsumS⟩
  have havg : (∑ i ∈ S, E i) / (k : ℤ) = c := by
    rw [hsumS, Int.mul_ediv_cancel_left _ (by exact_mod_cast hk0)]
  have hqne : q ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hq; exact hab (sub_eq_zero.mp hq)
  have hcb : c ≠ b := by rw [hc_eq]; intro h; exact hqne (by linarith)
  have hca : c ≠ a := by
    rw [hc_eq]
    intro h
    have : a - b = q := by linarith
    rw [this] at hq
    have : ((g : ℤ) - 1) * q = 0 := by linarith
    rcases mul_eq_zero.mp this with h1 | h2
    · omega
    · exact hqne h2
  have hnc : ∃ i ∈ S, E i ≠ (∑ j ∈ S, E j) / k := by
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (by rw [hSa_card]; omega : 0 < Sa.card)
    refine ⟨i, Finset.mem_union_left _ hi, ?_⟩
    rw [havg, (Finset.mem_filter.mp (hSa_sub hi)).2]
    exact hca.symm
  have hleg' : Legal k n (intAvg k E S) := by
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨i₀, _⟩ := hSne
    refine legal_of_at_most_one_unique hk0 E S hS_card hdvd hleg ⟨i₀, fun i hi _ => ?_⟩
    rcases Finset.mem_union.mp hi with hia | hib
    · have hlt : Sa.card < (Finset.univ.filter fun j => E j = a).card := by
        unfold mult at ha; omega
      obtain ⟨j, hj1, hj2⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      have hjS : j ∉ S := by
        intro hj
        rcases Finset.mem_union.mp hj with h1 | h2
        · exact hj2 h1
        · exact hab ((Finset.mem_filter.mp hj1).2.symm.trans (Finset.mem_filter.mp (hSb_sub h2)).2)
      exact ⟨j, hjS, (Finset.mem_filter.mp hj1).2.trans (Finset.mem_filter.mp (hSa_sub hia)).2.symm⟩
    · have hlt : Sb.card < (Finset.univ.filter fun j => E j = b).card := by
        unfold mult at hb; omega
      obtain ⟨j, hj1, hj2⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      have hjS : j ∉ S := by
        intro hj
        rcases Finset.mem_union.mp hj with h1 | h2
        · exact hab ((Finset.mem_filter.mp (hSa_sub h1)).2.symm.trans (Finset.mem_filter.mp hj1).2)
        · exact hj2 h2
      exact ⟨j, hjS, (Finset.mem_filter.mp hj1).2.trans (Finset.mem_filter.mp (hSb_sub hib)).2.symm⟩
  refine ⟨intAvg k E S, intAvg_move hk0 E S hS_card hdvd,
    by rw [intAvg_sum hk0 E S hS_card hdvd, hsum], hleg',
    intAvg_energy_lt hk0 E S hS_card hdvd hnc, hca, hcb,
    intAvg_mult_eq E S c havg.symm (by omega), ?_, ?_, ?_⟩
  · have hle := intAvg_mult_ge_sub (k := k) E S b
    have hfilt : (S.filter fun i => E i = b).card ≤ k - t := by
      have hsub : (S.filter fun i => E i = b) ⊆ Sb := by
        intro i hi
        rw [Finset.mem_filter] at hi
        rcases Finset.mem_union.mp hi.1 with h1 | h2
        · exact absurd ((Finset.mem_filter.mp (hSa_sub h1)).2.symm.trans hi.2) hab
        · exact h2
      exact (Finset.card_le_card hsub).trans hSb_card.le
    omega
  · intro w hwa hwb
    exact intAvg_mult_ge_of_disjoint E S w (fun i hi => by
      rcases Finset.mem_union.mp hi with h1 | h2
      · rw [(Finset.mem_filter.mp (hSa_sub h1)).2]; exact hwa.symm
      · rw [(Finset.mem_filter.mp (hSb_sub h2)).2]; exact hwb.symm)

  · exact mult_upper E S c hS_card

/-- Helper B: Given heavy `a ≠ b` with `gcd(a - b, k) = 1` and an entry `i₀` with `E i₀ ∉ {a, b}`,
form a safe integer move `(a^i, b^(k-1-i), E i₀)`. -/
private lemma step_unit_adj {k n : ℕ} (hk : 3 ≤ k) (E : Fin n → ℤ)
    (hsum : ∑ i, E i = 0) (hleg : Legal k n E)
    {a b : ℤ} (hab : a ≠ b) (ha : k ≤ mult E a) (hb : k ≤ mult E b)
    (hcop : Int.gcd (a - b) k = 1)
    (i₀ : Fin n) (hxa : E i₀ ≠ a) (hxb : E i₀ ≠ b) :
    ∃ (S : Finset (Fin n)) (i : ℕ) (m : ℤ),
      i < k ∧ S.card = k ∧
      Move k (fun j => (E j : ℚ)) (fun j => (intAvg k E S j : ℚ)) ∧
      ∑ j, intAvg k E S j = 0 ∧ Legal k n (intAvg k E S) ∧
      energy (intAvg k E S) < energy E ∧
      (∑ j ∈ S, E j) / (k : ℤ) = m ∧
      (k : ℤ) * m = ∑ j ∈ S, E j ∧
      (k : ℤ) * m = (k : ℤ) * b + (i : ℤ) * (a - b) + (E i₀ - b) ∧
      k ≤ mult (intAvg k E S) m ∧
      mult E a - (k - 1) ≤ mult (intAvg k E S) a ∧
      mult E b - (k - 1) ≤ mult (intAvg k E S) b ∧
      (∀ w : ℤ, w ≠ a → w ≠ b → w ≠ E i₀ → mult E w ≤ mult (intAvg k E S) w) ∧
      (∀ j ∈ S, E j = a ∨ E j = b ∨ j = i₀) ∧
      i₀ ∈ S := by
  have hk0 : k ≠ 0 := by omega
  have hkz : (0 : ℤ) < k := by exact_mod_cast (show 0 < k by omega)
  let inv : ℤ := Int.gcdA (a - b) (k : ℤ)
  have hbez : (1 : ℤ) = (a - b) * inv + (k : ℤ) * Int.gcdB (a - b) (k : ℤ) := by
    have h := Int.gcd_eq_gcd_ab (a - b) (k : ℤ)
    have hgcd : Int.gcd (a - b) (k : ℤ) = 1 := hcop
    rw [hgcd] at h
    exact_mod_cast h
  let i_int : ℤ := (-(E i₀ - b) * inv) % (k : ℤ)
  have hi_nn : 0 ≤ i_int := Int.emod_nonneg _ (ne_of_gt hkz)
  have hi_lt : i_int < k := Int.emod_lt_of_pos _ hkz
  let i : ℕ := i_int.toNat
  have hi_cast : (i : ℤ) = i_int := Int.toNat_of_nonneg hi_nn
  have hi_nat_lt : i < k := by omega
  have hdvd_num : (k : ℤ) ∣ (i : ℤ) * (a - b) + (E i₀ - b) := by
    have hmod : (k : ℤ) ∣ i_int - (-(E i₀ - b) * inv) := by
      apply Int.dvd_iff_emod_eq_zero.mpr
      dsimp only [i_int]
      rw [Int.sub_emod, Int.emod_emod, sub_self, Int.zero_emod]
    obtain ⟨q1, hq1⟩ := hmod
    refine ⟨q1 * (a - b) + (E i₀ - b) * Int.gcdB (a - b) (k : ℤ), ?_⟩
    rw [hi_cast]
    have hi_eq : i_int = -(E i₀ - b) * inv + (k : ℤ) * q1 := by linarith
    rw [hi_eq]
    calc (-(E i₀ - b) * inv + (k : ℤ) * q1) * (a - b) + (E i₀ - b)
        = (E i₀ - b) * (1 - (a - b) * inv) + (k : ℤ) * (q1 * (a - b)) := by ring
      _ = (E i₀ - b) * ((k : ℤ) * Int.gcdB (a - b) (k : ℤ)) + (k : ℤ) * (q1 * (a - b)) := by
          rw [show 1 - (a - b) * inv = (k : ℤ) * Int.gcdB (a - b) (k : ℤ) by linarith]
      _ = (k : ℤ) * (q1 * (a - b) + (E i₀ - b) * Int.gcdB (a - b) (k : ℤ)) := by ring
  obtain ⟨Sa, hSa_sub, hSa_card⟩ := Finset.exists_subset_card_eq
    (s := Finset.univ.filter fun j => E j = a) (n := i) (by unfold mult at ha; omega)
  obtain ⟨Sb, hSb_sub, hSb_card⟩ := Finset.exists_subset_card_eq
    (s := Finset.univ.filter fun j => E j = b) (n := k - 1 - i) (by unfold mult at hb; omega)
  have hdis_ab : Disjoint Sa Sb := by
    rw [Finset.disjoint_left]
    intro j hja hjb
    exact hab ((Finset.mem_filter.mp (hSa_sub hja)).2.symm.trans (Finset.mem_filter.mp (hSb_sub hjb)).2)
  have hi₀Sa : i₀ ∉ Sa := fun h => hxa (Finset.mem_filter.mp (hSa_sub h)).2
  have hi₀Sb : i₀ ∉ Sb := fun h => hxb (Finset.mem_filter.mp (hSb_sub h)).2
  let S : Finset (Fin n) := insert i₀ (Sa ∪ Sb)
  have hi₀U : i₀ ∉ Sa ∪ Sb := fun h => (Finset.mem_union.mp h).elim hi₀Sa hi₀Sb
  have hS_card : S.card = k := by
    rw [Finset.card_insert_of_notMem hi₀U, Finset.card_union_of_disjoint hdis_ab, hSa_card, hSb_card]
    omega
  have hsumS : ∑ j ∈ S, E j = (k : ℤ) * b + (i : ℤ) * (a - b) + (E i₀ - b) := by
    rw [Finset.sum_insert hi₀U, Finset.sum_union hdis_ab]
    have h1 : ∑ j ∈ Sa, E j = (i : ℤ) * a := by
      rw [Finset.sum_congr rfl (fun j hj => (Finset.mem_filter.mp (hSa_sub hj)).2),
        Finset.sum_const, hSa_card, nsmul_eq_mul]
    have h2 : ∑ j ∈ Sb, E j = ((k - 1 - i : ℕ) : ℤ) * b := by
      rw [Finset.sum_congr rfl (fun j hj => (Finset.mem_filter.mp (hSb_sub hj)).2),
        Finset.sum_const, hSb_card, nsmul_eq_mul]
    rw [h1, h2, Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    ring
  have hdvd : (k : ℤ) ∣ ∑ j ∈ S, E j := by
    rw [hsumS, add_assoc]
    exact dvd_add (dvd_mul_right _ _) hdvd_num
  set m : ℤ := (∑ j ∈ S, E j) / (k : ℤ) with hm_def
  have hkm_sum : (k : ℤ) * m = ∑ j ∈ S, E j := by
    obtain ⟨q, hq⟩ := hdvd
    rw [hm_def, hq, Int.mul_ediv_cancel_left _ (by exact_mod_cast hk0)]
  have hkm : (k : ℤ) * m = (k : ℤ) * b + (i : ℤ) * (a - b) + (E i₀ - b) := by
    rw [hkm_sum, hsumS]
  have hnc : ∃ j ∈ S, E j ≠ (∑ l ∈ S, E l) / k := by
    by_contra hall
    push Not at hall
    have hm_eq : m = E i₀ := (hall i₀ (Finset.mem_insert_self _ _)).symm
    by_cases hi0 : 0 < i
    · obtain ⟨j, hj⟩ := Finset.card_pos.mp (by rw [hSa_card]; omega : 0 < Sa.card)
      have hjS : j ∈ S := Finset.mem_insert_of_mem (Finset.mem_union_left _ hj)
      have := hall j hjS
      rw [(Finset.mem_filter.mp (hSa_sub hj)).2, ← hm_def, hm_eq] at this
      exact hxa this.symm
    · obtain ⟨j, hj⟩ := Finset.card_pos.mp (by rw [hSb_card]; omega : 0 < Sb.card)
      have hjS : j ∈ S := Finset.mem_insert_of_mem (Finset.mem_union_right _ hj)
      have := hall j hjS
      rw [(Finset.mem_filter.mp (hSb_sub hj)).2, ← hm_def, hm_eq] at this
      exact hxb this.symm
  have hleg' : Legal k n (intAvg k E S) := by
    refine legal_of_at_most_one_unique hk0 E S hS_card hdvd hleg ⟨i₀, fun j hj hjne => ?_⟩
    rcases Finset.mem_union.mp ((Finset.mem_insert.mp hj).resolve_left hjne) with hja | hjb
    · have hlt : Sa.card < (Finset.univ.filter fun l => E l = a).card := by
        unfold mult at ha; omega
      obtain ⟨l, hl1, hl2⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      have hlS : l ∉ S := by
        intro hl
        rcases Finset.mem_insert.mp hl with rfl | hlU
        · exact hxa (Finset.mem_filter.mp hl1).2
        · rcases Finset.mem_union.mp hlU with h1 | h2
          · exact hl2 h1
          · exact hab ((Finset.mem_filter.mp hl1).2.symm.trans (Finset.mem_filter.mp (hSb_sub h2)).2)
      exact ⟨l, hlS, (Finset.mem_filter.mp hl1).2.trans (Finset.mem_filter.mp (hSa_sub hja)).2.symm⟩
    · have hlt : Sb.card < (Finset.univ.filter fun l => E l = b).card := by
        unfold mult at hb; omega
      obtain ⟨l, hl1, hl2⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      have hlS : l ∉ S := by
        intro hl
        rcases Finset.mem_insert.mp hl with rfl | hlU
        · exact hxb (Finset.mem_filter.mp hl1).2
        · rcases Finset.mem_union.mp hlU with h1 | h2
          · exact hab ((Finset.mem_filter.mp (hSa_sub h1)).2.symm.trans (Finset.mem_filter.mp hl1).2)
          · exact hl2 h2
      exact ⟨l, hlS, (Finset.mem_filter.mp hl1).2.trans (Finset.mem_filter.mp (hSb_sub hjb)).2.symm⟩
  refine ⟨S, i, m, hi_nat_lt, hS_card, intAvg_move hk0 E S hS_card hdvd,
    by rw [intAvg_sum hk0 E S hS_card hdvd, hsum], hleg',
    intAvg_energy_lt hk0 E S hS_card hdvd hnc, rfl, hkm_sum, hkm,
    intAvg_mult_eq E S m rfl (by omega), ?_, ?_, ?_, ?_, Finset.mem_insert_self _ _⟩
  · have hle := intAvg_mult_ge_sub (k := k) E S a
    have hfilt : (S.filter fun j => E j = a).card ≤ k - 1 := by
      have hsub : (S.filter fun j => E j = a) ⊆ Sa := by
        intro j hj
        rw [Finset.mem_filter] at hj
        rcases Finset.mem_insert.mp hj.1 with rfl | hjU
        · exact absurd hj.2 hxa
        · rcases Finset.mem_union.mp hjU with h1 | h2
          · exact h1
          · exact absurd ((Finset.mem_filter.mp (hSb_sub h2)).2.symm.trans hj.2) hab.symm
      exact (Finset.card_le_card hsub).trans (by omega)
    omega
  · have hle := intAvg_mult_ge_sub (k := k) E S b
    have hfilt : (S.filter fun j => E j = b).card ≤ k - 1 := by
      have hsub : (S.filter fun j => E j = b) ⊆ Sb := by
        intro j hj
        rw [Finset.mem_filter] at hj
        rcases Finset.mem_insert.mp hj.1 with rfl | hjU
        · exact absurd hj.2 hxb
        · rcases Finset.mem_union.mp hjU with h1 | h2
          · exact absurd ((Finset.mem_filter.mp (hSa_sub h1)).2.symm.trans hj.2) hab
          · exact h2
      exact (Finset.card_le_card hsub).trans (by omega)
    omega
  · intro w hwa hwb hwx
    refine intAvg_mult_ge_of_disjoint E S w (fun j hj => ?_)
    rcases Finset.mem_insert.mp hj with rfl | hjU
    · exact hwx.symm
    · rcases Finset.mem_union.mp hjU with h1 | h2
      · rw [(Finset.mem_filter.mp (hSa_sub h1)).2]; exact hwa.symm
      · rw [(Finset.mem_filter.mp (hSb_sub h2)).2]; exact hwb.symm
  · intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hjU
    · exact Or.inr (Or.inr rfl)
    · rcases Finset.mem_union.mp hjU with h1 | h2
      · exact Or.inl (Finset.mem_filter.mp (hSa_sub h1)).2
      · exact Or.inr (Or.inl (Finset.mem_filter.mp (hSb_sub h2)).2)

/-- Terminal symmetric triple: `A` copies of `δ`, `A` copies of `-δ`, and `≥ k - 2` copies of `0`
mix to all zeros in `A` moves. -/
private lemma mixable_symmetric_triple {k n : ℕ} (hk : 3 ≤ k) (δ : ℤ) (hδ : δ ≠ 0) :
    ∀ (A : ℕ) (E : Fin n → ℤ),
      (∀ i, E i = δ ∨ E i = -δ ∨ E i = 0) →
      mult E δ = A → mult E (-δ) = A → k - 2 ≤ mult E 0 →
      Mixable k (fun i => (E i : ℚ)) := by
  intro A
  induction A with
  | zero =>
    intro E hvals hpos hneg _
    refine ⟨fun i => (E i : ℚ), Relation.ReflTransGen.refl, fun i j => ?_⟩
    have h0 : ∀ l : Fin n, E l = 0 := by
      intro l
      rcases hvals l with h | h | h
      · have : 0 < mult E δ := Finset.card_pos.mpr ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
        omega
      · have : 0 < mult E (-δ) := Finset.card_pos.mpr ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
        omega
      · exact h
    dsimp only
    rw [h0 i, h0 j]
  | succ A ih =>
    intro E hvals hpos hneg hz
    obtain ⟨i1, hi1⟩ := Finset.card_pos.mp (by unfold mult at hpos; omega : 0 < (Finset.univ.filter fun i => E i = δ).card)
    obtain ⟨i2, hi2⟩ := Finset.card_pos.mp (by unfold mult at hneg; omega : 0 < (Finset.univ.filter fun i => E i = -δ).card)
    obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq
      (s := Finset.univ.filter fun i => E i = 0) (n := k - 2) (by unfold mult at hz; omega)
    have hE1 : E i1 = δ := (Finset.mem_filter.mp hi1).2
    have hE2 : E i2 = -δ := (Finset.mem_filter.mp hi2).2
    have h12 : i1 ≠ i2 := fun h => hδ (by have := h ▸ hE1; linarith)
    have h1T : i1 ∉ T := fun h => hδ (hE1.symm.trans (Finset.mem_filter.mp (hT_sub h)).2)
    have h2T : i2 ∉ T := fun h => hδ (by have := hE2.symm.trans (Finset.mem_filter.mp (hT_sub h)).2; linarith)
    let S : Finset (Fin n) := insert i1 (insert i2 T)
    have hS_card : S.card = k := by
      rw [Finset.card_insert_of_notMem (by simp [h12, h1T]),
        Finset.card_insert_of_notMem h2T, hT_card]
      omega
    have hsumS : ∑ i ∈ S, E i = 0 := by
      rw [Finset.sum_insert (by simp [h12, h1T]), Finset.sum_insert h2T, hE1, hE2,
        Finset.sum_congr rfl (fun i hi => (Finset.mem_filter.mp (hT_sub hi)).2),
        Finset.sum_const_zero]
      ring
    have hdvd : (k : ℤ) ∣ ∑ i ∈ S, E i := by rw [hsumS]; exact dvd_zero _
    have havg : (∑ i ∈ S, E i) / (k : ℤ) = 0 := by rw [hsumS, Int.zero_ediv]
    let E' := intAvg k E S
    have hmv : Move k (fun i => (E i : ℚ)) (fun i => (E' i : ℚ)) :=
      intAvg_move (by omega) E S hS_card hdvd
    have hvals' : ∀ i, E' i = δ ∨ E' i = -δ ∨ E' i = 0 := by
      intro i
      by_cases hi : i ∈ S
      · exact Or.inr (Or.inr (by simp only [E', intAvg, hi, ↓reduceIte, havg]))
      · simp only [E', intAvg, hi, ↓reduceIte]; exact hvals i
    have hpos' : mult E' δ = A := by
      have heq : (Finset.univ.filter fun i => E' i = δ) = (Finset.univ.filter fun i => E i = δ).erase i1 := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, E', intAvg]
        by_cases hi : i ∈ S
        · simp only [hi, ↓reduceIte, havg, hδ.symm, false_iff, not_and]
          intro hne
          rcases Finset.mem_insert.mp hi with rfl | hi'
          · exact absurd rfl hne
          · rcases Finset.mem_insert.mp hi' with rfl | hiT
            · rw [hE2]; intro h; exact hδ (by linarith)
            · rw [(Finset.mem_filter.mp (hT_sub hiT)).2]; exact hδ.symm
        · simp only [hi, ↓reduceIte]
          exact ⟨fun h => ⟨fun h1 => hi (h1 ▸ Finset.mem_insert_self _ _), h⟩, fun h => h.2⟩
      unfold mult
      rw [heq, Finset.card_erase_of_mem hi1]
      unfold mult at hpos; omega
    have hneg' : mult E' (-δ) = A := by
      have heq : (Finset.univ.filter fun i => E' i = -δ) = (Finset.univ.filter fun i => E i = -δ).erase i2 := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, E', intAvg]
        by_cases hi : i ∈ S
        · simp only [hi, ↓reduceIte, havg]
          constructor
          · intro h; exact absurd (by linarith) hδ
          · rintro ⟨hne, hE⟩
            rcases Finset.mem_insert.mp hi with rfl | hi'
            · rw [hE1] at hE; exact absurd (by linarith) hδ
            · rcases Finset.mem_insert.mp hi' with rfl | hiT
              · exact absurd rfl hne
              · rw [(Finset.mem_filter.mp (hT_sub hiT)).2] at hE; exact absurd (by linarith) hδ
        · simp only [hi, ↓reduceIte]
          exact ⟨fun h => ⟨fun h2 => hi (h2 ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)), h⟩,
            fun h => h.2⟩
      unfold mult
      rw [heq, Finset.card_erase_of_mem hi2]
      unfold mult at hneg; omega
    have hz' : k - 2 ≤ mult E' 0 := by
      have hsub : (Finset.univ.filter fun i => E i = 0) ⊆ (Finset.univ.filter fun i => E' i = 0) := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, E', intAvg] at hi ⊢
        split_ifs
        · exact havg
        · exact hi
      exact hz.trans (Finset.card_le_card hsub)
    obtain ⟨y, hy, hconst⟩ := ih E' hvals' hpos' hneg' hz'
    exact ⟨y, Relation.ReflTransGen.head hmv hy, hconst⟩

/-! Part 5: Background lemma (Section 5) -/

private lemma list_sum_cons_head {α : Type} (w : α → ℕ) (l : List α) (hl : 0 < l.length) :
    (l.map w).sum = w l[0] + (l.tail.map w).sum := by
  cases l with
  | nil => simp at hl
  | cons a tl => simp

private lemma list_mul_le_sum (c : ℕ) :
    ∀ l : List ℕ, (∀ a ∈ l, c ≤ a) → l.length * c ≤ l.sum := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons a tl ih =>
    intro h
    have ha : c ≤ a := h a (List.mem_cons_self ..)
    have htl : tl.length * c ≤ tl.sum := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.length_cons, List.sum_cons, Nat.succ_mul]
    omega

/-- Greedy prefix packing: given a nonempty finite set `N` of indices with weights `w : Fin n → ℕ`
satisfying `1 ≤ w i < k`, `∃ i ∈ N, 2 ≤ w i`, and `k ≤ ∑ i ∈ N, w i`, there is a subset
`P ⊆ N` with `2 ≤ P.card ≤ k - 1`, `k ≤ ∑ i ∈ P, w i`, `∑ i ∈ P, w i + P.card ≤ 2 * k`,
`∑ i ∈ P, w i - k ≤ k - 2`, and `∃ i ∈ P, 2 ≤ w i`. -/
private lemma exists_prefix_pack {n k : ℕ} (hk : 3 ≤ k) (N : Finset (Fin n)) (w : Fin n → ℕ)
    (hw_lo : ∀ i ∈ N, 1 ≤ w i) (hw_hi : ∀ i ∈ N, w i < k)
    (hge2 : ∃ i ∈ N, 2 ≤ w i) (hsum : k ≤ ∑ i ∈ N, w i) :
    ∃ P ⊆ N, 2 ≤ P.card ∧ P.card ≤ k - 1 ∧
      k ≤ ∑ i ∈ P, w i ∧ ∑ i ∈ P, w i + P.card ≤ 2 * k ∧
      ∑ i ∈ P, w i - k ≤ k - 2 ∧ ∃ i ∈ P, 2 ≤ w i := by
  classical
  -- Sort `N` in non-increasing order of `w`.
  let L : List (Fin n) := N.toList.mergeSort (fun x y => decide (w y ≤ w x))
  have hperm : L.Perm N.toList := List.mergeSort_perm _ _
  have hnodup : L.Nodup := hperm.nodup_iff.mpr N.nodup_toList
  have hmemL : ∀ x, x ∈ L ↔ x ∈ N := fun x => by rw [hperm.mem_iff, Finset.mem_toList]
  have hsorted : L.Pairwise (fun x y => w y ≤ w x) := by
    have h1 := List.pairwise_mergeSort' (r := fun x y : Fin n => w y ≤ w x) N.toList
    simpa [L] using h1
  have hsumL : (L.map w).sum = ∑ i ∈ N, w i := by
    rw [List.Perm.sum_eq (hperm.map w)]
    have h1 := List.sum_toFinset w N.nodup_toList
    simp
  -- Pick minimal `s ≤ L.length` with `k ≤ ((L.take s).map w).sum`.
  have hex_s : ∃ s, s ≤ L.length ∧ k ≤ ((L.take s).map w).sum := ⟨L.length, le_rfl, by simp [hsumL, hsum]⟩
  let s : ℕ := Nat.find hex_s
  have hs_spec : s ≤ L.length ∧ k ≤ ((L.take s).map w).sum := Nat.find_spec hex_s
  have hs_min : ∀ s' < s, ((L.take s').map w).sum < k := by
    intro s' hs'
    have hnot := Nat.find_min hex_s hs'
    push Not at hnot
    exact hnot (by omega)
  have hs_pos : 0 < s := by
    by_contra h
    have : s = 0 := by omega
    have hge := hs_spec.2
    rw [this] at hge
    simp at hge
    omega
  -- `L` is nonempty and its head has weight `≥ 2`.
  have hLne : 0 < L.length := by omega
  have h0_ge2 : 2 ≤ w L[0] := by
    obtain ⟨i2, hi2N, hwi2⟩ := hge2
    have hi2L : i2 ∈ L := (hmemL i2).mpr hi2N
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hi2L
    rcases Nat.eq_zero_or_pos idx with rfl | hpos
    · exact hwi2
    · have hrel := List.pairwise_iff_getElem.mp hsorted 0 idx hLne hidx hpos
      omega
  have hs_ge2 : 2 ≤ s := by
    by_contra h
    have hs1 : s = 1 := by omega
    have hge := hs_spec.2
    rw [hs1, List.take_one, List.head?_eq_getElem?] at hge
    have hget : L[0]? = some L[0] := List.getElem?_eq_getElem hLne
    rw [hget] at hge
    simp at hge
    have hlt := hw_hi L[0] ((hmemL _).mp (List.getElem_mem hLne))
    omega
  -- Let `prev := L.take (s - 1)` and `last := L[s - 1]`.
  let pref := L.take s
  let prev := L.take (s - 1)
  have hlast_lt : s - 1 < L.length := by omega
  let last := L[s - 1]
  have hpref_eq : pref = prev ++ [last] := by
    dsimp only [pref, prev, last]
    have h1 : s = (s - 1) + 1 := by omega
    conv_lhs => rw [h1, List.take_succ_eq_append_getElem hlast_lt]
  have hprev_sum : (prev.map w).sum < k := hs_min (s - 1) (by omega)
  have hpref_sum : (pref.map w).sum = (prev.map w).sum + w last := by
    rw [hpref_eq, List.map_append, List.sum_append]; simp
  have hprev_len : prev.length = s - 1 := by simp [prev]; omega
  have hpref_len : pref.length = s := by simp [pref]; omega
  -- Every element of `prev` has weight `≥ w last`.
  have hprev_ge_last : (s - 1) * w last ≤ (prev.map w).sum := by
    have h1 : ∀ x ∈ prev, w last ≤ w x := by
      intro x hx
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hx
      have hidx' : idx < s - 1 := by omega
      have hget : prev[idx] = L[idx] := List.getElem_take
      rw [hget]
      exact List.pairwise_iff_getElem.mp hsorted idx (s - 1) (by omega) hlast_lt hidx'
    have h2 : ∀ a ∈ prev.map w, w last ≤ a := by
      intro a ha
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
      exact h1 x hx
    calc (s - 1) * w last = (prev.map w).length * w last := by rw [List.length_map, hprev_len]
      _ ≤ (prev.map w).sum := list_mul_le_sum (w last) (prev.map w) h2
  -- Also `s ≤ (prev.map w).sum` because `L[0] ∈ prev` has weight `≥ 2` and the rest have weight `≥ 1`.
  have hs_le_prev : s ≤ (prev.map w).sum := by
    have hprev_pos : 0 < prev.length := by omega
    have h0eq : prev[0] = L[0] := List.getElem_take
    have htail_len : prev.tail.length = s - 2 := by rw [List.length_tail, hprev_len]; omega
    have htail_ge : s - 2 ≤ (prev.tail.map w).sum := by
      have h2 : ∀ a ∈ prev.tail.map w, 1 ≤ a := by
        intro a ha
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
        have hxL : x ∈ L := List.mem_of_mem_take (List.mem_of_mem_tail hx)
        exact hw_lo x ((hmemL x).mp hxL)
      have h3 := list_mul_le_sum 1 (prev.tail.map w) h2
      rw [List.length_map, htail_len, mul_one] at h3
      exact h3
    have hmap_split : (prev.map w).sum = w prev[0] + (prev.tail.map w).sum :=
      list_sum_cons_head w prev hprev_pos
    calc s = 2 + (s - 2) := by omega
      _ ≤ w L[0] + (prev.tail.map w).sum := by omega
      _ = w prev[0] + (prev.tail.map w).sum := by rw [h0eq]
      _ = (prev.map w).sum := hmap_split.symm
  have hs_le : s ≤ k - 1 := by omega
  -- Key arithmetic inequality: `w last + s ≤ k + 1`.
  have hlast_s : w last + s ≤ k + 1 := by
    have h1 : (s - 1) * (w last + s) ≤ (k - 1) + (s - 1) * s := by
      have : (s - 1) * w last ≤ k - 1 := by omega
      nlinarith
    have h2 : (k - 1) + (s - 1) * s ≤ (s - 1) * (k + 1) := by
      have : 0 ≤ (s - 2 : ℤ) * ((k : ℤ) - s) := mul_nonneg (by omega) (by omega)
      zify [show 1 ≤ k by omega, show 1 ≤ s by omega]
      linarith
    have h3 : (s - 1) * (w last + s) ≤ (s - 1) * (k + 1) := h1.trans h2
    exact Nat.le_of_mul_le_mul_left h3 (by omega)
  -- Convert `pref` into a `Finset`.
  let P : Finset (Fin n) := pref.toFinset
  have hP_nodup : pref.Nodup := hnodup.sublist (List.take_sublist s L)
  have hP_sub : P ⊆ N := fun x hx => (hmemL x).mp (List.mem_of_mem_take (List.mem_toFinset.mp hx))
  have hP_card : P.card = s := by rw [List.toFinset_card_of_nodup hP_nodup, hpref_len]
  have hP_sum : ∑ i ∈ P, w i = (pref.map w).sum := by
    rw [List.sum_toFinset _ hP_nodup]
  have hlast_lt_k : w last < k := hw_hi last ((hmemL last).mp (List.getElem_mem hlast_lt))
  have h0_mem : L[0] ∈ P := by
    rw [List.mem_toFinset]
    have h0eq : pref[0] = L[0] := List.getElem_take
    rw [← h0eq]
    exact List.getElem_mem (by omega)
  refine ⟨P, hP_sub, by omega, by omega, by rw [hP_sum]; exact hs_spec.2, ?_, ?_, ⟨L[0], h0_mem, h0_ge2⟩⟩
  · rw [hP_sum, hP_card, hpref_sum]; omega
  · rw [hP_sum, hpref_sum]; omega

/-- Helper: if every `E i - b` is a multiple of `δ`, `Legal k n E`, and `gcd(δ, k) = 1`,
then `gcd(δ, n) = 1`. -/
private lemma gcd_delta_n_eq_one {k n : ℕ} (hn : 0 < n) (E : Fin n → ℤ) (hleg : Legal k n E)
    (b δ : ℤ) (hcop : Int.gcd δ k = 1) (hmult : ∀ i : Fin n, δ ∣ E i - b) :
    Int.gcd δ n = 1 := by
  by_contra hne
  have hpos : 0 < Int.gcd δ n := Nat.gcd_pos_of_pos_right _ hn
  have hge2 : 2 ≤ Int.gcd δ n := by omega
  obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd (by omega : Int.gcd δ n ≠ 1)
  have hpd : (p : ℤ) ∣ δ := (Int.natCast_dvd_natCast.mpr hpg).trans (Int.gcd_dvd_left δ n)
  have hpn : p ∣ n := hpg.trans (Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right δ n))
  have hpk : ¬ p ∣ k := by
    intro h
    have h1 : p ∣ Int.gcd δ k := Nat.dvd_gcd (Int.natCast_dvd.mp hpd) h
    rw [hcop] at h1
    exact hp.ne_one (Nat.dvd_one.mp h1)
  have hpmem : p ∈ dangerPrimes k n :=
    Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hpn, hn.ne'⟩, hpk⟩
  obtain ⟨i, j, hij⟩ := hleg p hpmem
  apply hij
  have : E i - E j = (E i - b) - (E j - b) := by ring
  rw [this]
  exact dvd_sub (hpd.trans (hmult i)) (hpd.trans (hmult j))

/-- Descent Case 1 (Background Lemma): if some `b` has `mult E b ≥ 2 * k - 1` and `|heavy k E| ≥ 2`,
then either `E` is directly mixable (symmetric triple), or there is a safe energy-dropping step
preserving `|heavy k E'| ≥ 2`. -/
private lemma descent_background {k n : ℕ} (hk : 3 ≤ k) (hn : 2 * k < n)
    (E : Fin n → ℤ) (hsum : ∑ i, E i = 0) (hleg : Legal k n E)
    {a b : ℤ} (hab : a ≠ b) (ha : k ≤ mult E a) (hb : 2 * k - 1 ≤ mult E b) :
    Mixable k (fun i => (E i : ℚ)) ∨
    ∃ E' : Fin n → ℤ,
      Move k (fun i => (E i : ℚ)) (fun i => (E' i : ℚ)) ∧
      ∑ i, E' i = 0 ∧ Legal k n E' ∧ energy E' < energy E ∧ 2 ≤ (heavy k E').card := by
  have hk0 : k ≠ 0 := by omega
  have hb_k : k ≤ mult E b := by omega
  -- Branch 1: `gcd(a - b, k) > 1`.
  by_cases hgcd : 1 < Int.gcd (a - b) k
  · right
    obtain ⟨E', hmv, hsum', hleg', hen', _, hcb, hmc, hmb, _⟩ :=
      step_nonunit hk E hsum hleg hab ha hb_k hgcd
    have hmb' : k ≤ mult E' b := by
      have : 1 ≤ k / Int.gcd (a - b) k :=
        Nat.div_pos (Nat.le_of_dvd (by omega) (Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right _ _))) (by omega)
      omega
    have h2h : 2 ≤ (heavy k E').card := by
      have hsub : ({b, b + (a - b) / (Int.gcd (a - b) k : ℤ)} : Finset ℤ) ⊆ heavy k E' := by
        intro v hv
        rw [mem_heavy (by omega)]
        rcases Finset.mem_insert.mp hv with rfl | hv
        · exact hmb'
        · rw [Finset.mem_singleton.mp hv]; exact hmc
      exact (Finset.card_pair hcb.symm) ▸ Finset.card_le_card hsub
    exact ⟨E', hmv, hsum', hleg', hen', h2h⟩
  -- Now `δ = a - b` is coprime to `k`.
  set δ : ℤ := a - b with hδ_def
  have hδ0 : δ ≠ 0 := sub_ne_zero.mpr hab
  have hcop : Int.gcd δ k = 1 := by
    have hpos : 0 < Int.gcd δ k := Nat.gcd_pos_of_pos_right _ (by omega)
    omega
  -- Branch 2: some `i₀` has `E i₀ ∉ {a, b}` and `E i₀` is not of the form `b - j * δ` (`1 ≤ j < k`).
  by_cases hbad : ∃ i₀ : Fin n, E i₀ ≠ a ∧ E i₀ ≠ b ∧
      ¬ (∃ j : ℕ, 1 ≤ j ∧ j < k ∧ E i₀ = b - (j : ℤ) * δ)
  · right
    obtain ⟨i₀, hxa, hxb, hnotform⟩ := hbad
    obtain ⟨S, i, m, hilt, _, hmv, hsum', hleg', hen', _, _, hkm, hmm, _, hmb, _, _, _⟩ :=
      step_unit_adj hk E hsum hleg hab ha hb_k hcop i₀ hxa hxb
    have hmb' : k ≤ mult (intAvg k E S) b := by omega
    have hmb_ne : m ≠ b := by
      intro h
      rw [h] at hkm
      have hEq : E i₀ = b - (i : ℤ) * δ := by linarith
      have hi1 : 1 ≤ i := by
        by_contra h0
        have hi0 : i = 0 := by omega
        rw [hi0] at hEq
        simp at hEq
        exact hxb hEq
      exact hnotform ⟨i, hi1, hilt, hEq⟩
    have h2h : 2 ≤ (heavy k (intAvg k E S)).card := by
      have hsub : ({b, m} : Finset ℤ) ⊆ heavy k (intAvg k E S) := by
        intro v hv
        rw [mem_heavy (by omega)]
        rcases Finset.mem_insert.mp hv with rfl | hv
        · exact hmb'
        · rw [Finset.mem_singleton.mp hv]; exact hmm
      exact (Finset.card_pair hmb_ne.symm) ▸ Finset.card_le_card hsub
    exact ⟨intAvg k E S, hmv, hsum', hleg', hen', h2h⟩
  push Not at hbad
  -- Now every `i` has `E i = b + δ`, `E i = b`, or `E i = b - j * δ` for some `1 ≤ j < k`.
  have hmult_δ : ∀ i : Fin n, δ ∣ E i - b := by
    intro i
    by_cases hia : E i = a
    · exact hia ▸ dvd_refl δ
    · by_cases hib : E i = b
      · rw [hib, sub_self]; exact dvd_zero δ
      · obtain ⟨j, _, _, hj⟩ := hbad i hia hib
        exact ⟨-(j : ℤ), by rw [hj]; ring⟩
  have hcop_n : Int.gcd δ n = 1 := gcd_delta_n_eq_one (by omega) E hleg b δ hcop hmult_δ
  -- Branch 3: `2 * k - 1 ≤ mult E a`.
  by_cases ha_big : 2 * k - 1 ≤ mult E a
  · right
    -- There must be a third value `i₀` (else `n ∣ mult E a`).
    have hex3 : ∃ i₀ : Fin n, E i₀ ≠ a ∧ E i₀ ≠ b := by
      by_contra hno
      push Not at hno
      have hsum_ab : ∑ i : Fin n, (E i - b) = (mult E a : ℤ) * δ := by
        have hpart : ∀ i : Fin n, E i - b = if E i = a then δ else 0 := by
          intro i
          by_cases hi : E i = a
          · rw [if_pos hi, hi, hδ_def]
          · rw [if_neg hi, hno i hi, sub_self]
        rw [Finset.sum_congr rfl (fun i _ => hpart i), Finset.sum_ite, Finset.sum_const_zero,
          add_zero, Finset.sum_const, nsmul_eq_mul]
        rfl
      have hnb : (mult E a : ℤ) * δ = -(n : ℤ) * b := by
        rw [← hsum_ab, Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        ring
      have hdvd_n : (n : ℤ) ∣ (mult E a : ℤ) * δ := ⟨-b, by linarith⟩
      have hcop' : Nat.Coprime n δ.natAbs := by
        rw [Nat.coprime_comm]
        exact hcop_n
      have hdvd_nat : n ∣ mult E a := hcop'.dvd_of_dvd_mul_right (by
        have := Int.natCast_dvd.mp hdvd_n
        simpa [Int.natAbs_mul] using this)
      have hlt_n : mult E a < n := by
        have hdis : Disjoint (Finset.univ.filter fun i => E i = a) (Finset.univ.filter fun i => E i = b) := by
          rw [Finset.disjoint_left]; intro i h1 h2
          exact hab ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        have hle := Finset.card_le_univ ((Finset.univ.filter fun i => E i = a) ∪ (Finset.univ.filter fun i => E i = b))
        rw [Finset.card_union_of_disjoint hdis, Fintype.card_fin] at hle
        unfold mult at hb ⊢; omega
      have hle_n := Nat.le_of_dvd (by omega) hdvd_nat
      omega
    obtain ⟨i₀, hxa, hxb⟩ := hex3
    obtain ⟨S, _, _, _, _, hmv, hsum', hleg', hen', _, _, _, _, hma, hmb, _, _, _⟩ :=
      step_unit_adj hk E hsum hleg hab ha hb_k hcop i₀ hxa hxb
    have h2h : 2 ≤ (heavy k (intAvg k E S)).card := by
      have hsub : ({a, b} : Finset ℤ) ⊆ heavy k (intAvg k E S) := by
        intro v hv
        rw [mem_heavy (by omega)]
        rcases Finset.mem_insert.mp hv with rfl | hv
        · omega
        · rw [Finset.mem_singleton.mp hv]; omega
      exact (Finset.card_pair hab) ▸ Finset.card_le_card hsub
    exact ⟨intAvg k E S, hmv, hsum', hleg', hen', h2h⟩
  -- Branch 4: some third value `x ≠ a, b` has `2 * k - 1 ≤ mult E x`.
  by_cases hx_big : ∃ x : ℤ, x ≠ a ∧ x ≠ b ∧ 2 * k - 1 ≤ mult E x
  · right
    obtain ⟨x, hxa, hxb, hx_mult⟩ := hx_big
    by_cases hgx : 1 < Int.gcd (x - b) k
    · obtain ⟨E', hmv, hsum', hleg', hen', _, hcb, hmc, hmb, _⟩ :=
        step_nonunit hk E hsum hleg hxb (by omega) hb_k hgx
      have hmb' : k ≤ mult E' b := by
        have : 1 ≤ k / Int.gcd (x - b) k :=
          Nat.div_pos (Nat.le_of_dvd (by omega) (Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right _ _))) (by omega)
        omega
      have h2h : 2 ≤ (heavy k E').card := by
        have hsub : ({b, b + (x - b) / (Int.gcd (x - b) k : ℤ)} : Finset ℤ) ⊆ heavy k E' := by
          intro v hv
          rw [mem_heavy (by omega)]
          rcases Finset.mem_insert.mp hv with rfl | hv
          · exact hmb'
          · rw [Finset.mem_singleton.mp hv]; exact hmc
        exact (Finset.card_pair hcb.symm) ▸ Finset.card_le_card hsub
      exact ⟨E', hmv, hsum', hleg', hen', h2h⟩
    · have hcopx : Int.gcd (x - b) k = 1 := by
        have hpos : 0 < Int.gcd (x - b) k := Nat.gcd_pos_of_pos_right _ (by omega)
        omega
      obtain ⟨ia, hia⟩ := Finset.card_pos.mp (by unfold mult at ha; omega : 0 < (Finset.univ.filter fun i => E i = a).card)
      have hEia : E ia = a := (Finset.mem_filter.mp hia).2
      obtain ⟨S, _, _, _, _, hmv, hsum', hleg', hen', _, _, _, _, hmx, hmb, _, _, _⟩ :=
        step_unit_adj hk E hsum hleg hxb (by omega) hb_k hcopx ia (by rw [hEia]; exact hxa.symm) (by rw [hEia]; exact hab)
      have h2h : 2 ≤ (heavy k (intAvg k E S)).card := by
        have hsub : ({x, b} : Finset ℤ) ⊆ heavy k (intAvg k E S) := by
          intro v hv
          rw [mem_heavy (by omega)]
          rcases Finset.mem_insert.mp hv with rfl | hv
          · omega
          · rw [Finset.mem_singleton.mp hv]; omega
        exact (Finset.card_pair hxb) ▸ Finset.card_le_card hsub
      exact ⟨intAvg k E S, hmv, hsum', hleg', hen', h2h⟩
  push Not at hx_big
  -- Now `mult E a ≤ 2 * k - 2`, `mult E b ≥ 2 * k - 1`, and every `i` not equal to `a` or `b`
  -- has `E i = b - w i * δ` with `1 ≤ w i < k` and `mult E (E i) ≤ 2 * k - 2`.
  let N : Finset (Fin n) := Finset.univ.filter fun i => E i ≠ a ∧ E i ≠ b
  let w : Fin n → ℕ := fun i => ((b - E i) / δ).toNat
  have hw_eq : ∀ i ∈ N, 1 ≤ w i ∧ w i < k ∧ E i = b - (w i : ℤ) * δ := by
    intro i hi
    obtain ⟨hia, hib⟩ := (Finset.mem_filter.mp hi).2
    obtain ⟨j, hj1, hjk, hj⟩ := hbad i hia hib
    have hdiv : (b - E i) / δ = (j : ℤ) := by
      have : b - E i = δ * (j : ℤ) := by rw [hj]; ring
      rw [this, Int.mul_ediv_cancel_left _ hδ0]
    have hwj : w i = j := by simp only [w, hdiv, Int.toNat_natCast]
    rw [hwj]
    exact ⟨hj1, hjk, hj⟩
  -- Compute `0 = ∑ E = n * b + (mult E a - ∑_{i ∈ N} w i) * δ`.
  have hzero_rel : (n : ℤ) * b + ((mult E a : ℤ) - ((∑ i ∈ N, w i : ℕ) : ℤ)) * δ = 0 := by
    have hsplit : ∑ i : Fin n, (E i - b) = ((mult E a : ℤ) - ((∑ i ∈ N, w i : ℕ) : ℤ)) * δ := by
      have h1 : ∀ i : Fin n, E i - b =
          (if E i = a then δ else 0) + (if i ∈ N then -((w i : ℤ) * δ) else 0) := by
        intro i
        by_cases hia : E i = a
        · have hiN : i ∉ N := fun h => (Finset.mem_filter.mp h).2.1 hia
          rw [if_pos hia, if_neg hiN, hia, hδ_def, add_zero]
        · by_cases hib : E i = b
          · have hiN : i ∉ N := fun h => (Finset.mem_filter.mp h).2.2 hib
            rw [if_neg hia, if_neg hiN, hib, sub_self, add_zero]
          · have hiN : i ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hia, hib⟩
            have heq := (hw_eq i hiN).2.2
            rw [if_neg hia, if_pos hiN, heq]
            ring
      rw [Finset.sum_congr rfl (fun i _ => h1 i), Finset.sum_add_distrib]
      have hs1 : ∑ i : Fin n, (if E i = a then δ else 0) = (mult E a : ℤ) * δ := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]; rfl
      have hs2 : ∑ i : Fin n, (if i ∈ N then -((w i : ℤ) * δ) else 0) = -(((∑ i ∈ N, w i : ℕ) : ℤ) * δ) := by
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_neg_distrib, ← Finset.sum_mul]
        push_cast; rfl
      rw [hs1, hs2]; ring
    have h2 : ∑ i : Fin n, (E i - b) = -(n : ℤ) * b := by
      rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    linarith
  have hdvd_diff : (n : ℤ) ∣ (mult E a : ℤ) - ((∑ i ∈ N, w i : ℕ) : ℤ) := by
    have hd1 : (n : ℤ) ∣ ((mult E a : ℤ) - ((∑ i ∈ N, w i : ℕ) : ℤ)) * δ := ⟨-b, by linarith⟩
    have hcop' : IsCoprime (n : ℤ) δ := by
      rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]
      exact hcop_n
    exact hcop'.dvd_of_dvd_mul_right hd1
  have hSneg_ge : k ≤ ∑ i ∈ N, w i := by
    by_contra hlt
    have hpos : (0 : ℤ) < (mult E a : ℤ) - ((∑ i ∈ N, w i : ℕ) : ℤ) := by omega
    have hle_n : (n : ℤ) ≤ (mult E a : ℤ) - ((∑ i ∈ N, w i : ℕ) : ℤ) := Int.le_of_dvd hpos hdvd_diff
    omega
  -- Subcase 6a: some `i ∈ N` has `2 ≤ w i`.
  by_cases hge2 : ∃ i ∈ N, 2 ≤ w i
  · right
    obtain ⟨P, hPN, hP2, hPk1, hPT, hPTs, hPtk2, ⟨i2, hi2P, hwi2⟩⟩ :=
      exists_prefix_pack hk N w (fun i hi => (hw_eq i hi).1) (fun i hi => (hw_eq i hi).2.1) hge2 hSneg_ge
    set s : ℕ := P.card
    set T : ℕ := ∑ i ∈ P, w i
    set t : ℕ := T - k
    set z : ℕ := k - s - t
    have hstz : s + t + z = k := by omega
    obtain ⟨Sa, hSa_sub, hSa_card⟩ := Finset.exists_subset_card_eq
      (s := Finset.univ.filter fun i => E i = a) (n := t) (by unfold mult at ha; omega)
    obtain ⟨Sb, hSb_sub, hSb_card⟩ := Finset.exists_subset_card_eq
      (s := Finset.univ.filter fun i => E i = b) (n := z) (by unfold mult at hb; omega)
    have hdis_Pa : Disjoint P Sa := by
      rw [Finset.disjoint_left]; intro i hiP hia
      exact (Finset.mem_filter.mp (hPN hiP)).2.1 (Finset.mem_filter.mp (hSa_sub hia)).2
    have hdis_Pb : Disjoint P Sb := by
      rw [Finset.disjoint_left]; intro i hiP hib
      exact (Finset.mem_filter.mp (hPN hiP)).2.2 (Finset.mem_filter.mp (hSb_sub hib)).2
    have hdis_ab : Disjoint Sa Sb := by
      rw [Finset.disjoint_left]; intro i hia hib
      exact hab ((Finset.mem_filter.mp (hSa_sub hia)).2.symm.trans (Finset.mem_filter.mp (hSb_sub hib)).2)
    let S : Finset (Fin n) := P ∪ (Sa ∪ Sb)
    have hdis_PU : Disjoint P (Sa ∪ Sb) := Finset.disjoint_union_right.mpr ⟨hdis_Pa, hdis_Pb⟩
    have hS_card : S.card = k := by
      rw [Finset.card_union_of_disjoint hdis_PU, Finset.card_union_of_disjoint hdis_ab, hSa_card, hSb_card]
      omega
    have hsumS : ∑ i ∈ S, E i = (k : ℤ) * (b - δ) := by
      rw [Finset.sum_union hdis_PU, Finset.sum_union hdis_ab]
      have h1 : ∑ i ∈ P, E i = (s : ℤ) * b - (T : ℤ) * δ := by
        rw [Finset.sum_congr rfl (fun i hi => (hw_eq i (hPN hi)).2.2),
          Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul]
        have hTcast : (∑ i ∈ P, (w i : ℤ)) = (T : ℤ) := by dsimp only [T]; rw [Nat.cast_sum]
        rw [hTcast]
      have h2 : ∑ i ∈ Sa, E i = (t : ℤ) * (b + δ) := by
        rw [Finset.sum_congr rfl (g := fun _ => b + δ)
          (fun i hi => by rw [(Finset.mem_filter.mp (hSa_sub hi)).2, hδ_def]; ring),
          Finset.sum_const, hSa_card, nsmul_eq_mul]
      have h3 : ∑ i ∈ Sb, E i = (z : ℤ) * b := by
        rw [Finset.sum_congr rfl (fun i hi => (Finset.mem_filter.mp (hSb_sub hi)).2),
          Finset.sum_const, hSb_card, nsmul_eq_mul]
      rw [h1, h2, h3]
      have hstz' : (s : ℤ) + t + z = k := by exact_mod_cast hstz
      have htT' : (t : ℤ) = (T : ℤ) - k := by dsimp only [t]; omega
      calc (s : ℤ) * b - (T : ℤ) * δ + ((t : ℤ) * (b + δ) + (z : ℤ) * b)
          = ((s : ℤ) + t + z) * b + ((t : ℤ) - T) * δ := by ring
        _ = (k : ℤ) * b + (-(k : ℤ)) * δ := by rw [hstz', show (t : ℤ) - T = -(k : ℤ) by linarith]
        _ = (k : ℤ) * (b - δ) := by ring
    have hdvd : (k : ℤ) ∣ ∑ i ∈ S, E i := ⟨b - δ, hsumS⟩
    have havg : (∑ i ∈ S, E i) / (k : ℤ) = b - δ := by
      rw [hsumS, Int.mul_ediv_cancel_left _ (by exact_mod_cast hk0)]
    have hnc : ∃ i ∈ S, E i ≠ (∑ j ∈ S, E j) / k := by
      refine ⟨i2, Finset.mem_union_left _ hi2P, ?_⟩
      rw [havg, (hw_eq i2 (hPN hi2P)).2.2]
      intro h
      have : ((w i2 : ℤ) - 1) * δ = 0 := by linarith
      rcases mul_eq_zero.mp this with h1 | h2
      · omega
      · exact hδ0 h2
    -- Untouched copies of `a` and `b` give safety via Rule S1 (since `gcd(δ, n) = 1`).
    have hleg' : Legal k n (intAvg k E S) := by
      have hlta : Sa.card < (Finset.univ.filter fun i => E i = a).card := by unfold mult at ha; omega
      obtain ⟨ia, hia1, hia2⟩ := Finset.exists_mem_notMem_of_card_lt_card hlta
      have hiaS : ia ∉ S := by
        intro h
        rcases Finset.mem_union.mp h with h1 | h2
        · exact (Finset.mem_filter.mp (hPN h1)).2.1 (Finset.mem_filter.mp hia1).2
        · rcases Finset.mem_union.mp h2 with h2a | h2b
          · exact hia2 h2a
          · exact hab ((Finset.mem_filter.mp hia1).2.symm.trans (Finset.mem_filter.mp (hSb_sub h2b)).2)
      have hltb : Sb.card < (Finset.univ.filter fun i => E i = b).card := by unfold mult at hb; omega
      obtain ⟨ib, hib1, hib2⟩ := Finset.exists_mem_notMem_of_card_lt_card hltb
      have hibS : ib ∉ S := by
        intro h
        rcases Finset.mem_union.mp h with h1 | h2
        · exact (Finset.mem_filter.mp (hPN h1)).2.2 (Finset.mem_filter.mp hib1).2
        · rcases Finset.mem_union.mp h2 with h2a | h2b
          · exact hab ((Finset.mem_filter.mp (hSa_sub h2a)).2.symm.trans (Finset.mem_filter.mp hib1).2)
          · exact hib2 h2b
      refine legal_of_two_untouched E S (fun p hp => ⟨ia, hiaS, ib, hibS, ?_⟩)
      rw [(Finset.mem_filter.mp hia1).2, (Finset.mem_filter.mp hib1).2]
      intro hd
      have hp_mem := Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1
      have hp1 : p ∣ Int.gcd δ n := Nat.dvd_gcd (Int.natCast_dvd.mp hd) hp_mem.2.1
      rw [hcop_n] at hp1
      exact hp_mem.1.ne_one (Nat.dvd_one.mp hp1)
    have hmb' : k ≤ mult (intAvg k E S) b := by
      have hle := intAvg_mult_ge_sub (k := k) E S b
      have hfilt : (S.filter fun i => E i = b).card ≤ z := by
        have hsub : (S.filter fun i => E i = b) ⊆ Sb := by
          intro i hi
          rw [Finset.mem_filter] at hi
          rcases Finset.mem_union.mp hi.1 with h1 | h2
          · exact absurd hi.2 (Finset.mem_filter.mp (hPN h1)).2.2
          · rcases Finset.mem_union.mp h2 with h2a | h2b
            · exact absurd ((Finset.mem_filter.mp (hSa_sub h2a)).2.symm.trans hi.2) hab
            · exact h2b
        exact (Finset.card_le_card hsub).trans hSb_card.le
      omega
    have hmd' : k ≤ mult (intAvg k E S) (b - δ) := intAvg_mult_eq E S (b - δ) havg.symm (by omega)
    have h2h : 2 ≤ (heavy k (intAvg k E S)).card := by
      have hsub : ({b, b - δ} : Finset ℤ) ⊆ heavy k (intAvg k E S) := by
        intro v hv
        rw [mem_heavy (by omega)]
        rcases Finset.mem_insert.mp hv with rfl | hv
        · exact hmb'
        · rw [Finset.mem_singleton.mp hv]; exact hmd'
      have hne : b ≠ b - δ := fun h => hδ0 (by linarith)
      exact (Finset.card_pair hne) ▸ Finset.card_le_card hsub
    exact ⟨intAvg k E S, intAvg_move hk0 E S hS_card hdvd,
      by rw [intAvg_sum hk0 E S hS_card hdvd, hsum], hleg',
      intAvg_energy_lt hk0 E S hS_card hdvd hnc, h2h⟩
  -- Subcase 6b: every `i ∈ N` has `w i = 1`, yielding the symmetric triple `(δ^A, (-δ)^A, 0^B)`.
  push Not at hge2
  left
  have hw1 : ∀ i ∈ N, w i = 1 := fun i hi => by
    have hlo := (hw_eq i hi).1
    have hhi := hge2 i hi
    omega
  have hN_eq : N = Finset.univ.filter fun i => E i = b - δ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hi
      have h := (hw_eq i hi).2.2
      rw [hw1 i hi, Nat.cast_one, one_mul] at h
      exact h
    · intro h
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun hia => hδ0 (by rw [hia] at h; linarith),
        fun hib => hδ0 (by linarith)⟩
  have hsumN : ∑ i ∈ N, w i = mult E (b - δ) := by
    rw [Finset.sum_congr rfl (fun i hi => hw1 i hi), Finset.sum_const, smul_eq_mul, mul_one, hN_eq]
    rfl
  rw [hsumN] at hdvd_diff hzero_rel
  have hmc_lt : mult E (b - δ) < 2 * k - 1 := by
    have := hx_big (b - δ) (fun h => hδ0 (by linarith)) (fun h => hδ0 (by linarith))
    omega
  have hAc_eq : mult E a = mult E (b - δ) := by
    by_contra hne
    rcases lt_or_gt_of_ne (show (mult E a : ℤ) - (mult E (b - δ) : ℤ) ≠ 0 by omega) with hlt | hgt
    · have hle := Int.le_of_dvd (by omega : 0 < -((mult E a : ℤ) - (mult E (b - δ) : ℤ))) (dvd_neg.mpr hdvd_diff)
      omega
    · have hle := Int.le_of_dvd hgt hdvd_diff
      omega
  have hb0 : b = 0 := by
    rw [hAc_eq, sub_self, zero_mul, add_zero] at hzero_rel
    exact (mul_eq_zero.mp hzero_rel).resolve_left (by exact_mod_cast (show n ≠ 0 by omega))
  have ha_eq : a = δ := by rw [hδ_def, hb0, sub_zero]
  have hvals : ∀ i : Fin n, E i = δ ∨ E i = -δ ∨ E i = 0 := by
    intro i
    by_cases hia : E i = a
    · exact Or.inl (hia.trans ha_eq)
    · by_cases hib : E i = b
      · exact Or.inr (Or.inr (hib.trans hb0))
      · have hiN : i ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hia, hib⟩
        rw [hN_eq] at hiN
        have h := (Finset.mem_filter.mp hiN).2
        rw [hb0, zero_sub] at h
        exact Or.inr (Or.inl h)
  rw [hb0, zero_sub] at hAc_eq
  rw [ha_eq] at hAc_eq
  rw [hb0] at hb
  exact mixable_symmetric_triple hk δ hδ0 (mult E δ) E hvals rfl hAc_eq.symm (by omega)

/-! Part 6: Main descent across all heavy-set sizes and strong induction -/


set_option maxHeartbeats 800000 in
private lemma ray_pack {k n : ℕ} (hk : 3 ≤ k)
    (E : Fin n → ℤ) (hsum : ∑ i, E i = 0) (_hleg : Legal k n E)
    {a b : ℤ} (hab : a ≠ b) (ha : k ≤ mult E a) (hb : k ≤ mult E b)
    (N : Finset (Fin n)) (w : Fin n → ℕ)
    (hw_eq : ∀ i ∈ N, 1 ≤ w i ∧ w i < k ∧ E i = b - (w i : ℤ) * (a - b))
    (hge2 : ∃ i ∈ N, 2 ≤ w i) (hSneg_ge : k ≤ ∑ i ∈ N, w i)
    (hcop_n : Int.gcd (a-b) n = 1) (hthin : mult E (b - (a-b)) < k) :
    Progress k E := by
  have hk0 : k ≠ 0 := by omega
  set δ := a - b with hδ_def
  have hδ0 : δ ≠ 0 := sub_ne_zero.mpr hab
  have haway (i) (hi : i ∈ N) : E i ≠ a ∧ E i ≠ b := by
    obtain ⟨hl,_,he⟩ := hw_eq i hi
    have hh : (w i : ℤ) * δ ≠ 0 := mul_ne_zero (by omega) hδ0
    have hh' : ((w i : ℤ)+1) * δ ≠ 0 := mul_ne_zero (by omega) hδ0
    constructor <;> intro h
    · apply hh'; linarith
    · apply hh; linarith
  right
  obtain ⟨P, hPN, hP2, hPk1, hPT, hPTs, hPtk2, ⟨i2, hi2P, hwi2⟩⟩ :=
    exists_prefix_pack hk N w (fun i hi => (hw_eq i hi).1) (fun i hi => (hw_eq i hi).2.1) hge2 hSneg_ge
  set s : ℕ := P.card
  set T : ℕ := ∑ i ∈ P, w i
  set t : ℕ := T - k
  set z : ℕ := k - s - t
  have hstz : s + t + z = k := by omega
  obtain ⟨Sa, hSa_sub, hSa_card⟩ := Finset.exists_subset_card_eq
    (s := Finset.univ.filter fun i => E i = a) (n := t) (by unfold mult at ha; omega)
  obtain ⟨Sb, hSb_sub, hSb_card⟩ := Finset.exists_subset_card_eq
    (s := Finset.univ.filter fun i => E i = b) (n := z) (by unfold mult at hb; omega)
  have hdis_Pa : Disjoint P Sa := by
    rw [Finset.disjoint_left]; intro i hiP hia
    exact (haway i (hPN hiP)).1 (Finset.mem_filter.mp (hSa_sub hia)).2
  have hdis_Pb : Disjoint P Sb := by
    rw [Finset.disjoint_left]; intro i hiP hib
    exact (haway i (hPN hiP)).2 (Finset.mem_filter.mp (hSb_sub hib)).2
  have hdis_ab : Disjoint Sa Sb := by
    rw [Finset.disjoint_left]; intro i hia hib
    exact hab ((Finset.mem_filter.mp (hSa_sub hia)).2.symm.trans (Finset.mem_filter.mp (hSb_sub hib)).2)
  let S : Finset (Fin n) := P ∪ (Sa ∪ Sb)
  have hdis_PU : Disjoint P (Sa ∪ Sb) := Finset.disjoint_union_right.mpr ⟨hdis_Pa, hdis_Pb⟩
  have hS_card : S.card = k := by
    rw [Finset.card_union_of_disjoint hdis_PU, Finset.card_union_of_disjoint hdis_ab, hSa_card, hSb_card]
    omega
  have hsumS : ∑ i ∈ S, E i = (k : ℤ) * (b - δ) := by
    rw [Finset.sum_union hdis_PU, Finset.sum_union hdis_ab]
    have h1 : ∑ i ∈ P, E i = (s : ℤ) * b - (T : ℤ) * δ := by
      rw [Finset.sum_congr rfl (fun i hi => (hw_eq i (hPN hi)).2.2),
        Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul]
      have hTcast : (∑ i ∈ P, (w i : ℤ)) = (T : ℤ) := by dsimp only [T]; rw [Nat.cast_sum]
      rw [hTcast]
    have h2 : ∑ i ∈ Sa, E i = (t : ℤ) * (b + δ) := by
      rw [Finset.sum_congr rfl (g := fun _ => b + δ)
        (fun i hi => by rw [(Finset.mem_filter.mp (hSa_sub hi)).2, hδ_def]; ring),
        Finset.sum_const, hSa_card, nsmul_eq_mul]
    have h3 : ∑ i ∈ Sb, E i = (z : ℤ) * b := by
      rw [Finset.sum_congr rfl (fun i hi => (Finset.mem_filter.mp (hSb_sub hi)).2),
        Finset.sum_const, hSb_card, nsmul_eq_mul]
    rw [h1, h2, h3]
    have hstz' : (s : ℤ) + t + z = k := by exact_mod_cast hstz
    have htT' : (t : ℤ) = (T : ℤ) - k := by dsimp only [t]; omega
    calc (s : ℤ) * b - (T : ℤ) * δ + ((t : ℤ) * (b + δ) + (z : ℤ) * b)
        = ((s : ℤ) + t + z) * b + ((t : ℤ) - T) * δ := by ring
      _ = (k : ℤ) * b + (-(k : ℤ)) * δ := by rw [hstz', show (t : ℤ) - T = -(k : ℤ) by linarith]
      _ = (k : ℤ) * (b - δ) := by ring
  have hdvd : (k : ℤ) ∣ ∑ i ∈ S, E i := ⟨b - δ, hsumS⟩
  have havg : (∑ i ∈ S, E i) / (k : ℤ) = b - δ := by
    rw [hsumS, Int.mul_ediv_cancel_left _ (by exact_mod_cast hk0)]
  have hnc : ∃ i ∈ S, E i ≠ (∑ j ∈ S, E j) / k := by
    refine ⟨i2, Finset.mem_union_left _ hi2P, ?_⟩
    rw [havg, (hw_eq i2 (hPN hi2P)).2.2]
    intro h
    have : ((w i2 : ℤ) - 1) * δ = 0 := by linarith
    rcases mul_eq_zero.mp this with h1 | h2
    · omega
    · exact hδ0 h2
  -- Untouched copies of `a` and `b` give safety via Rule S1 (since `gcd(δ, n) = 1`).
  have hleg' : Legal k n (intAvg k E S) := by
    have hlta : Sa.card < (Finset.univ.filter fun i => E i = a).card := by unfold mult at ha; omega
    obtain ⟨ia, hia1, hia2⟩ := Finset.exists_mem_notMem_of_card_lt_card hlta
    have hiaS : ia ∉ S := by
      intro h
      rcases Finset.mem_union.mp h with h1 | h2
      · exact (haway ia (hPN h1)).1 (Finset.mem_filter.mp hia1).2
      · rcases Finset.mem_union.mp h2 with h2a | h2b
        · exact hia2 h2a
        · exact hab ((Finset.mem_filter.mp hia1).2.symm.trans (Finset.mem_filter.mp (hSb_sub h2b)).2)
    have hltb : Sb.card < (Finset.univ.filter fun i => E i = b).card := by unfold mult at hb; omega
    obtain ⟨ib, hib1, hib2⟩ := Finset.exists_mem_notMem_of_card_lt_card hltb
    have hibS : ib ∉ S := by
      intro h
      rcases Finset.mem_union.mp h with h1 | h2
      · exact (haway ib (hPN h1)).2 (Finset.mem_filter.mp hib1).2
      · rcases Finset.mem_union.mp h2 with h2a | h2b
        · exact hab ((Finset.mem_filter.mp (hSa_sub h2a)).2.symm.trans (Finset.mem_filter.mp hib1).2)
        · exact hib2 h2b
    refine legal_of_two_untouched E S (fun p hp => ⟨ia, hiaS, ib, hibS, ?_⟩)
    rw [(Finset.mem_filter.mp hia1).2, (Finset.mem_filter.mp hib1).2]
    intro hd
    have hp_mem := Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1
    have hp1 : p ∣ Int.gcd δ n := Nat.dvd_gcd (Int.natCast_dvd.mp hd) hp_mem.2.1
    rw [hcop_n] at hp1
    exact hp_mem.1.ne_one (Nat.dvd_one.mp hp1)
  exact ⟨intAvg k E S, intAvg_move hk0 E S hS_card hdvd,
    by rw [intAvg_sum hk0 E S hS_card hdvd, hsum], hleg',
    intAvg_energy_lt hk0 E S hS_card hdvd hnc, fresh_ready E S hS_card havg hthin⟩

private lemma sum_coeff {k n : ℕ} (hn : 0 < n) (E : Fin n → ℤ) (hs : ∑ i, E i = 0)
    (hl : Legal k n E) (b d : ℤ) (hg : Int.gcd d k = 1) (w : Fin n → ℤ)
    (hw : ∀ i, E i = b + w i * d) :
    Int.gcd d n = 1 ∧ (n : ℤ) ∣ ∑ i, w i ∧ (n : ℤ) * b + (∑ i, w i) * d = 0 := by
  have hc := gcd_delta_n_eq_one hn E hl b d hg (fun i => ⟨w i, by rw [hw]; ring⟩)
  rw [Finset.sum_congr rfl (fun i _ => hw i), Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul] at hs
  have h : IsCoprime (n : ℤ) d := by rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]; exact hc
  exact ⟨hc, h.dvd_of_dvd_mul_right ⟨-b, by linarith⟩, hs⟩

private lemma ray_mass {k n : ℕ} (hk : 3 ≤ k)
    (E : Fin n → ℤ) (hsum : ∑ i, E i = 0) (hleg : Legal k n E)
    {a b : ℤ} (hab : a ≠ b) (ha : k ≤ mult E a) (hb : k ≤ mult E b)
    (w : Fin n → ℤ) (hw : ∀ i, E i = b + w i * (a-b))
    (hlo : ∀ i, -(k:ℤ) < w i) (hs : ∑ i, w i ≤ 0)
    (hcop : Int.gcd (a-b) n = 1) (hthin : mult E (b - (a-b)) < k) : Progress k E := by
  let N := Finset.univ.filter fun i => w i < 0
  let u := fun i => (-w i).toNat
  have hu (i) (hi : i ∈ N) : 1 ≤ u i ∧ u i < k ∧ E i = b - (u i : ℤ) * (a - b) := by
    have hi' := (Finset.mem_filter.mp hi).2
    have hu' : (u i : ℤ) = -w i := Int.toNat_of_nonneg (by omega)
    have := hlo i
    exact ⟨by omega, by omega, by rw [hw,hu']; ring⟩
  have mass : k ≤ ∑ i ∈ N, u i := by
    have hh : (∑ i, if E i = a then (1 : ℤ) else 0) ≤
        ∑ i, (w i + if i ∈ N then (u i : ℤ) else 0) := by
      refine Finset.sum_le_sum (fun i _ => ?_)
      by_cases hi : E i = a
      · have hwi : w i = 1 := by
          apply mul_right_cancel₀ (sub_ne_zero.mpr hab)
          linarith [hw i]
        simp [hi,hwi]; split <;> omega
      · rw [if_neg hi]
        by_cases hiN : i ∈ N
        · rw [if_pos hiN]; dsimp [u]; omega
        · simp [N] at hiN
          split <;> omega
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      mul_one, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, ← Nat.cast_sum] at hh
    unfold mult at ha
    omega
  apply ray_pack hk E hsum hleg hab ha hb N u hu _ mass hcop hthin
  by_contra! hall
  have he : (∑ i ∈ N, u i) = N.card := by
    rw [Finset.sum_congr rfl (g := fun _ => 1) (fun i hi => by
      have := hall i hi; have := (hu i hi).1; omega)]
    simp
  have hsub : N ⊆ Finset.univ.filter fun i => E i = b - (a - b) := by
    intro i hi
    obtain ⟨hl,_,heq⟩ := hu i hi
    have hu1 : u i = 1 := by have := hall i hi; omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [hu1] using heq⟩
  have := Finset.card_le_card hsub
  unfold mult at hthin
  omega

set_option maxHeartbeats 600000 in
private lemma three_exact {k n : ℕ} (hk : 3 ≤ k)
    (E : Fin n → ℤ) (hsum : ∑ i, E i = 0) (hleg : Legal k n E)
    {a b c : ℤ} (hab : a < b) (hbc : b < c) (ha : mult E a = k) (hb : k ≤ mult E b)
    (hc : mult E c = k) (hcop : Int.gcd (a-b) k = 1)
    (htr : ∀ i, E i ≠ a → E i ≠ b → E i = c) : Progress k E := by
  let C := Finset.univ.filter fun i => E i = c
  have hC : C.card = k := hc
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (by omega : 0 < C.card)
  have hE := (Finset.mem_filter.mp hj).2
  obtain ⟨S,i,m,hik,hS,hmv,hs,hl,hen,havg,_,heq,_,_⟩ :=
    step_unit_adj hk E hsum hleg hab.ne ha.ge hb hcop j (by omega) (by omega)
  rw [hE] at heq
  by_cases he : m = b
  · have hci : c = b - (i : ℤ) * (a - b) := by rw [he] at heq; linarith
    have hi : 1 ≤ i := by
      by_contra! h
      rw [show i = 0 by omega] at hci
      simp at hci; omega
    have hn : 0 < n := Fin.pos j
    have hg := gcd_delta_n_eq_one hn E hleg b (a-b) hcop (by
      intro l
      by_cases h : E l = a
      · rw [h]
      by_cases h' : E l = b
      · rw [h',sub_self]; exact dvd_zero _
      rw [htr l h h',hci]
      exact ⟨-(i:ℤ), by ring⟩)
    by_cases hi1 : i = 1
    · have hec : c = b - (a - b) := by simpa [hi1] using hci
      have hv (l) : E l = (if E l = a then a-b else (0:ℤ)) +
          (if E l = c then -(a-b) else 0) + b := by
        have h := htr l
        split_ifs <;> omega
      have hac : (Finset.univ.filter fun l => E l = a).card = k := ha
      have hcc : (Finset.univ.filter fun l => E l = c).card = k := hc
      rw [Finset.sum_congr rfl (fun l _ => hv l), Finset.sum_add_distrib,
        Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_ite, Finset.sum_const_zero,
        Finset.sum_const_zero, Finset.sum_const, Finset.sum_const, Finset.sum_const,
        hac, hcc, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul,
        nsmul_eq_mul] at hsum
      have hb0 : b = 0 := (mul_eq_zero.mp (show (n:ℤ)*b = 0 by linarith)).resolve_left (by omega)
      have hca : c = -a := by omega
      subst hb0; subst hca
      exact Or.inl (mixable_symmetric_triple hk a (by omega) k E
        (fun l => by have := htr l; omega) ha hc (by omega))
    have hne : c ≠ b - (a-b) := by
      intro hec
      have hz : ((i:ℤ)-1) * (a-b) = 0 := by linarith
      rcases mul_eq_zero.mp hz with h|h <;> omega
    have hz : mult E (b - (a-b)) = 0 := by
      unfold mult; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro l _
      have := htr l
      omega
    refine ray_pack hk E hsum hleg hab.ne ha.ge hb C (fun _ => i) ?_ ⟨j,hj,by omega⟩ ?_ hg (by omega)
    · intro l hl
      exact ⟨hi,hik,((Finset.mem_filter.mp hl).2).trans hci⟩
    · simp only [Finset.sum_const,hC,smul_eq_mul]; nlinarith
  · have hma : a < m := by
      apply lt_of_mul_lt_mul_left _ (show 0 ≤ (k:ℤ) by omega)
      nlinarith [mul_nonneg (show 0 ≤ (k:ℤ)-i by omega) (show 0 ≤ b-a by omega)]
    have hmc : m < c := by
      apply lt_of_mul_lt_mul_left _ (show 0 ≤ (k:ℤ) by omega)
      nlinarith [mul_nonneg (show 0 ≤ (i:ℤ) by omega) (show 0 ≤ b-a by omega)]
    have hz : mult E m = 0 := by
      unfold mult; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro l _
      have := htr l
      omega
    exact Or.inr ⟨_,hmv,hs,hl,hen,fresh_ready E S hS havg (by omega)⟩
private lemma descent_step {k n : ℕ} (hk : 3 ≤ k) (hcap : 2 * k < n)
    (E : Fin n → ℤ) (hsum : ∑ i, E i = 0) (hleg : Legal k n E) (h2 : 2 ≤ (heavy k E).card) :
    Mixable k (fun i => (E i : ℚ)) ∨
    ∃ E' : Fin n → ℤ,
      Move k (fun i => (E i : ℚ)) (fun i => (E' i : ℚ)) ∧
      ∑ i, E' i = 0 ∧ Legal k n E' ∧ energy E' < energy E ∧ Ready k E' := by
  have hk0 : k ≠ 0 := by omega
  have h2k : 2 * k < n := by omega
  -- Case 1: some heavy value has multiplicity `≥ 2 * k - 1`.
  by_cases hbg : ∃ b ∈ heavy k E, 2 * k - 1 ≤ mult E b
  · obtain ⟨b, hbH, hb_big⟩ := hbg
    obtain ⟨a, haH, hab⟩ := Finset.exists_mem_ne (by omega : 1 < (heavy k E).card) b
    rcases descent_background hk (by omega) E hsum hleg hab ((mem_heavy (by omega)).mp haH) hb_big with h | ⟨F,m,s,l,e,t⟩
    · exact Or.inl h
    · exact Or.inr ⟨F,m,s,l,e,Or.inl t⟩
  push Not at hbg
  -- Now every `v ∈ heavy k E` satisfies `k ≤ mult E v ≤ 2 * k - 2`.
  -- Case 2: `4 ≤ (heavy k E).card`.
  by_cases h4 : 4 ≤ (heavy k E).card
  · right
    -- Extract 4 sorted heavy values `a1 < a2 < a3 < a4`.
    let L := (heavy k E).sort (· ≤ ·)
    have hLlen : 4 ≤ L.length := by rw [Finset.length_sort]; exact h4
    have hLle : L.Pairwise (· ≤ ·) := Finset.pairwise_sort (heavy k E) (· ≤ ·)
    have hLnd : L.Nodup := Finset.sort_nodup (heavy k E) (· ≤ ·)
    set a1 := L[0]
    set a2 := L[1]
    set a3 := L[2]
    set a4 := L[3]
    have h12 : a1 < a2 := lt_of_le_of_ne
      (List.pairwise_iff_getElem.mp hLle 0 1 (by omega) (by omega) (by omega))
      (List.pairwise_iff_getElem.mp hLnd 0 1 (by omega) (by omega) (by omega))
    have h23 : a2 < a3 := lt_of_le_of_ne
      (List.pairwise_iff_getElem.mp hLle 1 2 (by omega) (by omega) (by omega))
      (List.pairwise_iff_getElem.mp hLnd 1 2 (by omega) (by omega) (by omega))
    have h34 : a3 < a4 := lt_of_le_of_ne
      (List.pairwise_iff_getElem.mp hLle 2 3 (by omega) (by omega) (by omega))
      (List.pairwise_iff_getElem.mp hLnd 2 3 (by omega) (by omega) (by omega))
    have hm1 : k ≤ mult E a1 := (mem_heavy (by omega)).mp ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem (show 0 < L.length by omega)))
    have hm2 : k ≤ mult E a2 := (mem_heavy (by omega)).mp ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem (show 1 < L.length by omega)))
    have hm3 : k ≤ mult E a3 := (mem_heavy (by omega)).mp ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem (show 2 < L.length by omega)))
    have hm4 : k ≤ mult E a4 := (mem_heavy (by omega)).mp ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem (show 3 < L.length by omega)))
    by_cases hg12 : 1 < Int.gcd (a1 - a2) k
    · obtain ⟨E', hmv, hsum', hleg', hen', _, _, _, _, hkeep, _⟩ :=
        step_nonunit hk E hsum hleg h12.ne hm1 hm2 hg12
      have h2h : 2 ≤ (heavy k E').card := by
        have hsub : ({a3, a4} : Finset ℤ) ⊆ heavy k E' := by
          intro v hv
          rw [mem_heavy (by omega)]
          rcases Finset.mem_insert.mp hv with rfl | hv
          · exact hm3.trans (hkeep a3 (by omega) (by omega))
          · rw [Finset.mem_singleton.mp hv]; exact hm4.trans (hkeep a4 (by omega) (by omega))
        exact (Finset.card_pair h34.ne) ▸ Finset.card_le_card hsub
      exact ⟨E', hmv, hsum', hleg', hen', Or.inl h2h⟩
    · have hcop12 : Int.gcd (a1 - a2) k = 1 := by
        have hpos : 0 < Int.gcd (a1 - a2) k := Nat.gcd_pos_of_pos_right _ (by omega)
        omega
      obtain ⟨i3, hi3⟩ := Finset.card_pos.mp (by unfold mult at hm3; omega : 0 < (Finset.univ.filter fun i => E i = a3).card)
      have hEi3 : E i3 = a3 := (Finset.mem_filter.mp hi3).2
      obtain ⟨S, _, m, _, hSc, hmv, hsum', hleg', hen', _, hkm_sum, _, hmm, _, _, hkeep, hSin, _⟩ :=
        step_unit_adj hk E hsum hleg h12.ne hm1 hm2 hcop12 i3 (by rw [hEi3]; omega) (by rw [hEi3]; omega)
      have hm_lt : m < a4 := by
        have hsum_lt : ∑ j ∈ S, E j < (k : ℤ) * a4 := by
          calc ∑ j ∈ S, E j < ∑ _j ∈ S, a4 := by
                apply Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (by omega))
                intro j hj
                rcases hSin j hj with h | h | rfl
                · omega
                · omega
                · rw [hEi3]; exact h34
            _ = (k : ℤ) * a4 := by rw [Finset.sum_const, hSc, nsmul_eq_mul]
        rw [← hkm_sum] at hsum_lt
        exact lt_of_mul_lt_mul_left hsum_lt (by omega)
      have h2h : 2 ≤ (heavy k (intAvg k E S)).card := by
        have hsub : ({m, a4} : Finset ℤ) ⊆ heavy k (intAvg k E S) := by
          intro v hv
          rw [mem_heavy (by omega)]
          rcases Finset.mem_insert.mp hv with rfl | hv
          · exact hmm
          · rw [Finset.mem_singleton.mp hv]
            exact hm4.trans (hkeep a4 (by omega) (by omega) (by rw [hEi3]; omega))
        exact (Finset.card_pair hm_lt.ne) ▸ Finset.card_le_card hsub
      exact ⟨intAvg k E S, hmv, hsum', hleg', hen', Or.inl h2h⟩
  -- Case 3: `(heavy k E).card = 3`.
  by_cases h3 : (heavy k E).card = 3
  · let L := (heavy k E).sort (· ≤ ·)
    have hLlen : L.length = 3 := by rw [Finset.length_sort]; exact h3
    have hLle : L.Pairwise (· ≤ ·) := Finset.pairwise_sort (heavy k E) (· ≤ ·)
    have hLnd : L.Nodup := Finset.sort_nodup (heavy k E) (· ≤ ·)
    set a := L[0]
    set b := L[1]
    set c := L[2]
    have hab : a < b := lt_of_le_of_ne
      (List.pairwise_iff_getElem.mp hLle 0 1 (by omega) (by omega) (by omega))
      (List.pairwise_iff_getElem.mp hLnd 0 1 (by omega) (by omega) (by omega))
    have hbc : b < c := lt_of_le_of_ne
      (List.pairwise_iff_getElem.mp hLle 1 2 (by omega) (by omega) (by omega))
      (List.pairwise_iff_getElem.mp hLnd 1 2 (by omega) (by omega) (by omega))
    have hma : k ≤ mult E a := (mem_heavy (by omega)).mp ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem (show 0 < L.length by omega)))
    have hmb : k ≤ mult E b := (mem_heavy (by omega)).mp ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem (show 1 < L.length by omega)))
    have hmc : k ≤ mult E c := (mem_heavy (by omega)).mp ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem (show 2 < L.length by omega)))
    -- Check if `gcd(b - a, k) > 1` or `gcd(c - b, k) > 1`.
    by_cases hgab : 1 < Int.gcd (b - a) k
    · right
      obtain ⟨E', hmv, hsum', hleg', hen', _, _, hmv', _, hkeep, _⟩ :=
        step_nonunit hk E hsum hleg hab.ne' hmb hma hgab
      have hlt_c : a + (b - a) / (Int.gcd (b - a) k : ℤ) < c := by
        obtain ⟨q, hq⟩ := Int.gcd_dvd_left (b - a) k
        have hpos : (0 : ℤ) < (Int.gcd (b - a) k : ℤ) := by exact_mod_cast (by omega : 0 < Int.gcd (b - a) k)
        have hdiv : (b - a) / (Int.gcd (b - a) k : ℤ) = q := by
          conv_lhs => arg 1; rw [hq]
          exact Int.mul_ediv_cancel_left _ hpos.ne'
        rw [hdiv]
        have hge2 : (2 : ℤ) ≤ (Int.gcd (b - a) k : ℤ) := by exact_mod_cast (by omega : 2 ≤ Int.gcd (b - a) k)
        have hqpos : 0 ≤ q := by nlinarith only [hab, hq, hpos]
        nlinarith only [hab, hbc, hq, hge2, hqpos]
      have h2h : 2 ≤ (heavy k E').card := by
        have hsub : ({a + (b - a) / (Int.gcd (b - a) k : ℤ), c} : Finset ℤ) ⊆ heavy k E' := by
          intro v hv
          rw [mem_heavy (by omega)]
          rcases Finset.mem_insert.mp hv with rfl | hv
          · exact hmv'
          · rw [Finset.mem_singleton.mp hv]; exact hmc.trans (hkeep c (by omega) (by omega))
        exact (Finset.card_pair hlt_c.ne) ▸ Finset.card_le_card hsub
      exact ⟨E', hmv, hsum', hleg', hen', Or.inl h2h⟩
    by_cases hgbc : 1 < Int.gcd (c - b) k
    · right
      obtain ⟨E', hmv, hsum', hleg', hen', _, _, hmv', _, hkeep, _⟩ :=
        step_nonunit hk E hsum hleg hbc.ne' hmc hmb hgbc
      have hgt_a : a < b + (c - b) / (Int.gcd (c - b) k : ℤ) := by
        obtain ⟨q, hq⟩ := Int.gcd_dvd_left (c - b) k
        have hpos : (0 : ℤ) < (Int.gcd (c - b) k : ℤ) := by exact_mod_cast (by omega : 0 < Int.gcd (c - b) k)
        have hdiv : (c - b) / (Int.gcd (c - b) k : ℤ) = q := by
          conv_lhs => arg 1; rw [hq]
          exact Int.mul_ediv_cancel_left _ hpos.ne'
        rw [hdiv]
        have hqpos : 0 ≤ q := by nlinarith only [hbc, hq, hpos]
        linarith only [hab, hqpos]
      have h2h : 2 ≤ (heavy k E').card := by
        have hsub : ({a, b + (c - b) / (Int.gcd (c - b) k : ℤ)} : Finset ℤ) ⊆ heavy k E' := by
          intro v hv
          rw [mem_heavy (by omega)]
          rcases Finset.mem_insert.mp hv with rfl | hv
          · exact hma.trans (hkeep a (by omega) (by omega))
          · rw [Finset.mem_singleton.mp hv]; exact hmv'
        exact (Finset.card_pair hgt_a.ne) ▸ Finset.card_le_card hsub
      exact ⟨E', hmv, hsum', hleg', hen', Or.inl h2h⟩
    -- Now `gcd(a - b, k) = 1` and `gcd(b - c, k) = 1`.
    have hcop_ab : Int.gcd (a - b) k = 1 := by
      have heq : Int.gcd (a - b) k = Int.gcd (b - a) k := by
        unfold Int.gcd; rw [show a - b = -(b - a) by ring, Int.natAbs_neg]
      have hpos : 0 < Int.gcd (b - a) k := Nat.gcd_pos_of_pos_right _ (by omega)
      omega
    have hcop_bc : Int.gcd (b - c) k = 1 := by
      have heq : Int.gcd (b - c) k = Int.gcd (c - b) k := by
        unfold Int.gcd; rw [show b - c = -(c - b) by ring, Int.natAbs_neg]
      have hpos : 0 < Int.gcd (c - b) k := Nat.gcd_pos_of_pos_right _ (by omega)
      omega
    -- Subcase 3a: some entry `i₀` has `E i₀ ∉ {a, b, c}`.
    by_cases hex_out : ∃ i₀ : Fin n, E i₀ ≠ a ∧ E i₀ ≠ b ∧ E i₀ ≠ c
    · right
      obtain ⟨i₀, hxa, hxb, hxc⟩ := hex_out
      by_cases hlt : E i₀ < c
      · obtain ⟨S, i, m, hilt, hSc, hmv, hsum', hleg', hen', _, hkm_sum, _, hmm, _, _, hkeep, hSin, _⟩ :=
          step_unit_adj hk E hsum hleg hab.ne hma hmb hcop_ab i₀ hxa hxb
        have hm_lt : m < c := by
          have hsum_lt : ∑ j ∈ S, E j < (k : ℤ) * c := by
            calc ∑ j ∈ S, E j < ∑ _j ∈ S, c := by
                  apply Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (by omega))
                  intro j hj
                  rcases hSin j hj with h | h | rfl
                  · omega
                  · omega
                  · exact hlt
              _ = (k : ℤ) * c := by rw [Finset.sum_const, hSc, nsmul_eq_mul]
          rw [← hkm_sum] at hsum_lt
          exact lt_of_mul_lt_mul_left hsum_lt (by omega)
        have h2h : 2 ≤ (heavy k (intAvg k E S)).card := by
          have hsub : ({m, c} : Finset ℤ) ⊆ heavy k (intAvg k E S) := by
            intro v hv
            rw [mem_heavy (by omega)]
            rcases Finset.mem_insert.mp hv with rfl | hv
            · exact hmm
            · rw [Finset.mem_singleton.mp hv]; exact hmc.trans (hkeep c (by omega) (by omega) hxc.symm)
          exact (Finset.card_pair hm_lt.ne) ▸ Finset.card_le_card hsub
        exact ⟨intAvg k E S, hmv, hsum', hleg', hen', Or.inl h2h⟩
      · have hgt : a < E i₀ := by omega
        obtain ⟨S, i, m, hilt, hSc, hmv, hsum', hleg', hen', _, hkm_sum, _, hmm, _, _, hkeep, hSin, _⟩ :=
          step_unit_adj hk E hsum hleg hbc.ne hmb hmc hcop_bc i₀ hxb hxc
        have hm_gt : a < m := by
          have hsum_gt : (k : ℤ) * a < ∑ j ∈ S, E j := by
            calc (k : ℤ) * a = ∑ _j ∈ S, a := by rw [Finset.sum_const, hSc, nsmul_eq_mul]
              _ < ∑ j ∈ S, E j := by
                  apply Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (by omega))
                  intro j hj
                  rcases hSin j hj with h | h | rfl
                  · omega
                  · omega
                  · exact hgt
          rw [← hkm_sum] at hsum_gt
          exact lt_of_mul_lt_mul_left hsum_gt (by omega)
        have h2h : 2 ≤ (heavy k (intAvg k E S)).card := by
          have hsub : ({a, m} : Finset ℤ) ⊆ heavy k (intAvg k E S) := by
            intro v hv
            rw [mem_heavy (by omega)]
            rcases Finset.mem_insert.mp hv with rfl | hv
            · exact hma.trans (hkeep a (by omega) (by omega) hxa.symm)
            · rw [Finset.mem_singleton.mp hv]; exact hmm
          exact (Finset.card_pair hm_gt.ne) ▸ Finset.card_le_card hsub
        exact ⟨intAvg k E S, hmv, hsum', hleg', hen', Or.inl h2h⟩
    push Not at hex_out
    -- Subcase 3b: every entry is in `{a, b, c}`. Keep an extreme with surplus if possible;
    -- otherwise use both exact extreme multiplicities.
    have hsum_mult : mult E a + mult E b + mult E c = n := by
      have hunion : (Finset.univ.filter fun i => E i = a) ∪
          ((Finset.univ.filter fun i => E i = b) ∪ (Finset.univ.filter fun i => E i = c)) = Finset.univ := by
        ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        by_cases h1 : E i = a
        · exact Or.inl h1
        · by_cases h2 : E i = b
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr (hex_out i h1 h2))
      have hd1 : Disjoint (Finset.univ.filter fun i => E i = a)
          ((Finset.univ.filter fun i => E i = b) ∪ (Finset.univ.filter fun i => E i = c)) := by
        rw [Finset.disjoint_left]; intro i h1 h2
        rcases Finset.mem_union.mp h2 with h2b | h2c
        · exact hab.ne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2b).2)
        · exact (hab.trans hbc).ne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2c).2)
      have hd2 : Disjoint (Finset.univ.filter fun i => E i = b) (Finset.univ.filter fun i => E i = c) := by
        rw [Finset.disjoint_left]; intro i h1 h2
        exact hbc.ne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      have hcard := congrArg Finset.card hunion
      rw [Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2,
        Finset.card_univ, Fintype.card_fin] at hcard
      unfold mult; omega
    have hmb_small : mult E b < 2 * k - 1 := hbg b ((mem_heavy (by omega)).mpr hmb)
    by_cases ha_gt : k + 1 ≤ mult E a
    · right
      obtain ⟨ia, hia⟩ := Finset.card_pos.mp (by unfold mult at ha_gt; omega : 0 < (Finset.univ.filter fun i => E i = a).card)
      have hEia : E ia = a := (Finset.mem_filter.mp hia).2
      obtain ⟨S, i, m, hilt, _, hmv, hsum', hleg', hen', _, _, hkm, hmm, _, _, _, hSin, _⟩ :=
        step_unit_adj hk E hsum hleg hbc.ne hmb hmc hcop_bc ia (by rw [hEia]; omega) (by rw [hEia]; omega)
      have hm_gt : a < m := by
        rw [hEia] at hkm
        have h1 : (i : ℤ) * (b - c) = -((i : ℤ) * (c - b)) := by ring
        have h2 : (k : ℤ) * m - (k : ℤ) * a = ((k - 1 - i : ℕ) : ℤ) * (c - a) + (i : ℤ) * (b - a) := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]; linarith
        have h3 : (0 : ℤ) < ((k - 1 - i : ℕ) : ℤ) * (c - a) + (i : ℤ) * (b - a) := by
          have hge1 : (0 : ℤ) ≤ ((k - 1 - i : ℕ) : ℤ) * (c - a) := mul_nonneg (by positivity) (by omega)
          have hge2 : (0 : ℤ) ≤ (i : ℤ) * (b - a) := mul_nonneg (by positivity) (by omega)
          by_cases hi0 : i = 0
          · have hpos : (0 : ℤ) < ((k - 1 - i : ℕ) : ℤ) := by exact_mod_cast (by omega : 0 < k - 1 - i)
            have : (0 : ℤ) < ((k - 1 - i : ℕ) : ℤ) * (c - a) := mul_pos hpos (by omega)
            linarith
          · have hpos : (0 : ℤ) < (i : ℤ) := by exact_mod_cast (by omega : 0 < i)
            have : (0 : ℤ) < (i : ℤ) * (b - a) := mul_pos hpos (by omega)
            linarith
        exact lt_of_mul_lt_mul_left (by linarith only [h2, h3] : (k : ℤ) * a < (k : ℤ) * m) (by omega)
      have hma' : k ≤ mult (intAvg k E S) a := by
        have hle := intAvg_mult_ge_sub (k := k) E S a
        have hfilt : (S.filter fun j => E j = a).card ≤ 1 := by
          have hsub : (S.filter fun j => E j = a) ⊆ {ia} := by
            intro j hj
            rw [Finset.mem_filter] at hj
            rcases hSin j hj.1 with h1 | h2 | rfl
            · omega
            · omega
            · exact Finset.mem_singleton_self _
          exact (Finset.card_le_card hsub).trans (by simp)
        omega
      have h2h : 2 ≤ (heavy k (intAvg k E S)).card := by
        have hsub : ({a, m} : Finset ℤ) ⊆ heavy k (intAvg k E S) := by
          intro v hv
          rw [mem_heavy (by omega)]
          rcases Finset.mem_insert.mp hv with rfl | hv
          · exact hma'
          · rw [Finset.mem_singleton.mp hv]; exact hmm
        exact (Finset.card_pair hm_gt.ne) ▸ Finset.card_le_card hsub
      exact ⟨intAvg k E S, hmv, hsum', hleg', hen', Or.inl h2h⟩
    · by_cases hc_gt : k + 1 ≤ mult E c
      case neg =>
        exact three_exact hk E hsum hleg hab hbc (by omega) hmb (by omega) hcop_ab hex_out
      right
      obtain ⟨ic, hic⟩ := Finset.card_pos.mp (by unfold mult at hc_gt; omega : 0 < (Finset.univ.filter fun i => E i = c).card)
      have hEic : E ic = c := (Finset.mem_filter.mp hic).2
      obtain ⟨S, i, m, hilt, _, hmv, hsum', hleg', hen', _, _, hkm, hmm, _, _, _, hSin, _⟩ :=
        step_unit_adj hk E hsum hleg hab.ne hma hmb hcop_ab ic (by rw [hEic]; omega) (by rw [hEic]; omega)
      have hm_lt : m < c := by
        rw [hEic] at hkm
        have h2 : (k : ℤ) * c - (k : ℤ) * m = ((k - 1 - i : ℕ) : ℤ) * (c - b) + (i : ℤ) * (c - a) := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]; linarith
        have h3 : (0 : ℤ) < ((k - 1 - i : ℕ) : ℤ) * (c - b) + (i : ℤ) * (c - a) := by
          have hge1 : (0 : ℤ) ≤ ((k - 1 - i : ℕ) : ℤ) * (c - b) := mul_nonneg (by positivity) (by omega)
          have hge2 : (0 : ℤ) ≤ (i : ℤ) * (c - a) := mul_nonneg (by positivity) (by omega)
          by_cases hi0 : i = 0
          · have hpos : (0 : ℤ) < ((k - 1 - i : ℕ) : ℤ) := by exact_mod_cast (by omega : 0 < k - 1 - i)
            have : (0 : ℤ) < ((k - 1 - i : ℕ) : ℤ) * (c - b) := mul_pos hpos (by omega)
            linarith
          · have hpos : (0 : ℤ) < (i : ℤ) := by exact_mod_cast (by omega : 0 < i)
            have : (0 : ℤ) < (i : ℤ) * (c - a) := mul_pos hpos (by omega)
            linarith
        exact lt_of_mul_lt_mul_left (by linarith only [h2, h3] : (k : ℤ) * m < (k : ℤ) * c) (by omega)
      have hmc' : k ≤ mult (intAvg k E S) c := by
        have hle := intAvg_mult_ge_sub (k := k) E S c
        have hfilt : (S.filter fun j => E j = c).card ≤ 1 := by
          have hsub : (S.filter fun j => E j = c) ⊆ {ic} := by
            intro j hj
            rw [Finset.mem_filter] at hj
            rcases hSin j hj.1 with h1 | h2 | rfl
            · omega
            · omega
            · exact Finset.mem_singleton_self _
          exact (Finset.card_le_card hsub).trans (by simp)
        omega
      have h2h : 2 ≤ (heavy k (intAvg k E S)).card := by
        have hsub : ({m, c} : Finset ℤ) ⊆ heavy k (intAvg k E S) := by
          intro v hv
          rw [mem_heavy (by omega)]
          rcases Finset.mem_insert.mp hv with rfl | hv
          · exact hmm
          · rw [Finset.mem_singleton.mp hv]; exact hmc'
        exact (Finset.card_pair hm_lt.ne) ▸ Finset.card_le_card hsub
      exact ⟨intAvg k E S, hmv, hsum', hleg', hen', Or.inl h2h⟩
  -- Two heavy values. An outsider either creates a fresh value, or lies
  -- on one of the two short integer rays through the heavy pair.
  obtain ⟨a,b,hab,hH⟩ := Finset.card_eq_two.mp (by omega : (heavy k E).card = 2)
  have ha : k ≤ mult E a := (mem_heavy (by omega)).mp (hH ▸ Finset.mem_insert_self _ _)
  have hb : k ≤ mult E b := (mem_heavy (by omega)).mp (hH ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have thin (m) (hma : m ≠ a) (hmb : m ≠ b) : mult E m < k := by
    by_contra! hl
    have := (mem_heavy (by omega : 0 < k)).mpr hl
    simp [hH,hma,hmb] at this
  by_cases hnon : 1 < Int.gcd (a-b) k
  · obtain ⟨F,hm,hs,hl,he,hca,hcb,hmul,_,_,hup⟩ :=
      step_nonunit hk E hsum hleg hab ha hb hnon
    have := thin _ hca hcb
    exact Or.inr ⟨F,hm,hs,hl,he,Or.inr ⟨_,hmul,by omega⟩⟩
  have hg : Int.gcd (a-b) k = 1 := by
    have : 0 < Int.gcd (a-b) k := Nat.gcd_pos_of_pos_right _ (by omega)
    omega
  change Progress k E
  by_contra hstop
  have rep (l : Fin n) : ∃ j : ℤ, E l = b + j * (a-b) ∧ -(k:ℤ) < j ∧ j ≤ k := by
    by_cases hla : E l = a
    · exact ⟨1, by omega, by omega, by omega⟩
    by_cases hlb : E l = b
    · exact ⟨0, by simp [hlb], by omega, by omega⟩
    obtain ⟨S,i,m,hik,hS,hmv,hs,hl,hen,havg,_,heq,_⟩ :=
      step_unit_adj hk E hsum hleg hab ha hb hg l hla hlb
    by_cases hma : m = a
    · rw [hma] at heq
      exact ⟨(k:ℤ)-i,by linarith,by omega,by omega⟩
    by_cases hmb : m = b
    · rw [hmb] at heq
      exact ⟨-(i:ℤ),by linarith,by omega,by omega⟩
    exact (hstop (Or.inr ⟨_,hmv,hs,hl,hen,fresh_ready E S hS havg (thin m hma hmb)⟩)).elim
  choose w hw using rep
  obtain ⟨hgn,hd,_⟩ := sum_coeff (by omega) E hsum hleg b (a-b) hg w (fun i => (hw i).1)
  rcases le_or_gt (∑ i, w i) 0 with h | h
  · exact hstop (ray_mass hk E hsum hleg hab ha hb w (fun i => (hw i).1)
      (fun i => (hw i).2.1) h hgn (thin _ (by omega) (by omega)))
  · have hnw := Int.le_of_dvd h hd
    have hgn' : Int.gcd (b-a) n = 1 := by
      unfold Int.gcd at *; rw [show b-a = -(a-b) by ring, Int.natAbs_neg]; exact hgn
    refine hstop (ray_mass hk E hsum hleg hab.symm hb ha (fun i => 1 - w i)
      (fun i => by linarith [(hw i).1]) (fun i => by have := (hw i).2.2; omega) ?_
      hgn' (thin _ (by omega) (by omega)))
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    omega

open OMA.S_the_sharp_dimension_threshold_for_finite_k_ary_averaging_p_0027

/-- At small positive mass, a modular zero subsum is a genuine zero subsum.
No assumption on the number of initially zero positions is needed. -/
private lemma weights_zero_subsum {k n : ℕ} (hk : 3 ≤ k) (hn : 2*k < n)
    (w : Fin n → ℤ) (hsum : ∑ i, w i = 0) (hbound : ∑ i, (w i).toNat < k)
    (hnc : ∃ i, w i ≠ 0) :
    ∃ S : Finset (Fin n), S.card = k ∧ (∑ i ∈ S, w i) = 0 ∧ ∃ i ∈ S, w i ≠ 0 := by
  let T := Finset.univ.filter fun i => w i ≠ 0
  by_cases ht : T.card ≤ k
  · obtain ⟨S,hTS,_,hS⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ T) ht
      (by rw [Finset.card_univ, Fintype.card_fin]; omega)
    obtain ⟨i,hi⟩ := hnc
    refine ⟨S,hS,?_,i,hTS (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩),hi⟩
    rw [← hsum]
    apply Finset.sum_subset (Finset.subset_univ S)
    intro j _ hj
    by_contra h
    exact hj (hTS (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
  obtain ⟨P,hPT,hP⟩ := Finset.exists_subset_card_eq (s := T) (n := k) (by omega)
  obtain ⟨U,hPU,_,hU⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ P)
    (n := 2*k-1) (by omega) (by rw [Finset.card_univ, Fintype.card_fin]; omega)
  obtain ⟨S,hSU,hS,hd⟩ := Int.erdos_ginzburg_ziv w (s := U) (n := k) (by omega)
  have hupper (A : Finset (Fin n)) : ∑ i ∈ A, w i < (k : ℤ) := by
    calc
      ∑ i ∈ A, w i ≤ ∑ i ∈ A, ((w i).toNat : ℤ) :=
        Finset.sum_le_sum (fun i _ => by omega)
      _ ≤ ∑ i, ((w i).toNat : ℤ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) (fun _ _ _ => by positivity)
      _ < (k : ℤ) := by exact_mod_cast hbound
  refine ⟨S,hS,?_,?_⟩
  · have hu := hupper S
    have hl := hupper Sᶜ
    have he := Finset.sum_add_sum_compl S w
    rw [hsum] at he
    by_contra h
    rcases lt_or_gt_of_ne h with hneg | hpos
    · have := Int.le_of_dvd (by omega : 0 < -(∑ i ∈ S, w i)) (dvd_neg.mpr hd)
      omega
    · have := Int.le_of_dvd hpos hd
      omega
  · by_contra h
    push Not at h
    have hdis : Disjoint P S := by
      rw [Finset.disjoint_left]
      intro i hi hj
      exact (Finset.mem_filter.mp (hPT hi)).2 (h i hj)
    have hle := Finset.card_le_card (Finset.union_subset hPU hSU)
    rw [Finset.card_union_of_disjoint hdis, hP, hS, hU] at hle
    omega

/-- Successively clear nonempty zero subsums until the support is empty. -/
private lemma mixable_of_weight_bound {k n : ℕ} (hk : 3 ≤ k) (hn : 2*k < n)
    (E : Fin n → ℤ) (hsum : ∑ i, E i = 0) (δ : ℤ) (hδ : δ ≠ 0)
    (w : Fin n → ℤ) (hw : ∀ i, E i = w i * δ) (hbound : ∑ i, (w i).toNat < k) :
    Mixable k (fun i => (E i : ℚ)) := by
  have hws : ∑ i, w i = 0 := by
    have he : (∑ i, w i)*δ = 0 := by
      rw [Finset.sum_mul, ← Finset.sum_congr rfl (fun i _ => hw i), hsum]
    exact (mul_eq_zero.mp he).resolve_right hδ
  have aux (m : ℕ) : ∀ f : Fin n → ℤ, (∑ i, f i) = 0 → (∑ i, (f i).toNat) < k →
      (Finset.univ.filter fun i => f i ≠ 0).card ≤ m →
      Mixable k (fun i => ((f i * δ : ℤ) : ℚ)) := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro f hf hb hm
      by_cases hc : ∃ i, f i ≠ 0
      · obtain ⟨S,hS,hs,i,hi,hfi⟩ := weights_zero_subsum hk hn f hf hb hc
        let g : Fin n → ℤ := fun j => if j ∈ S then 0 else f j
        have hg : ∑ j, g j = 0 := by
          rw [← Finset.sum_add_sum_compl S, Finset.sum_eq_zero (fun j hj => by simp [g,hj]),
            zero_add, Finset.sum_congr rfl (g := f) (fun j hj => by simp [g, Finset.mem_compl.mp hj])]
          rw [← Finset.sum_add_sum_compl S, hs, zero_add] at hf
          exact hf
        have hgb : ∑ j, (g j).toNat < k := by
          refine lt_of_le_of_lt (Finset.sum_le_sum (fun j _ => ?_)) hb
          unfold g
          split_ifs <;> simp
        let T := Finset.univ.filter fun j => f j ≠ 0
        have ht : i ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfi⟩
        have hlt : (Finset.univ.filter fun j => g j ≠ 0).card < m := by
          have hsub : (Finset.univ.filter fun j => g j ≠ 0) ⊆ T.erase i := by
            intro j hj
            have hne := (Finset.mem_filter.mp hj).2
            have hjS : j ∉ S := fun hh => hne (by simp [g,hh])
            exact Finset.mem_erase.mpr ⟨fun he => hjS (he.symm ▸ hi),
              Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa [g, hjS] using hne⟩⟩
          exact lt_of_le_of_lt (Finset.card_le_card hsub)
            (lt_of_lt_of_le (Finset.card_erase_lt_of_mem ht) hm)
        obtain ⟨u,hu,hu'⟩ := ih _ hlt g hg hgb le_rfl
        refine ⟨u,.head ?_ hu,hu'⟩
        refine ⟨S,hS,?_⟩
        have hz : ∑ j ∈ S, ((f j * δ : ℤ) : ℚ) = 0 := by
          exact_mod_cast (show ∑ j ∈ S, f j * δ = 0 by rw [← Finset.sum_mul,hs,zero_mul])
        funext j
        rw [hz]
        by_cases hj : j ∈ S <;> simp [g,hj]
      · push Not at hc
        exact ⟨_,.refl,fun i j => by simp [hc]⟩
  simpa only [hw] using aux _ w hws hbound le_rfl

/-! A lone heavy value. If a move with a different mean cannot be made, then
the deviations have a rigid lifting property on the safe positions. -/

open Finset in
private lemma padded_zero {k n : ℕ} (hk : 3 ≤ k)
    (E : Fin n → ℤ) (hsum : ∑ i, E i = 0) (hl : Legal k n E)
    (b : ℤ) (hb : k ≤ mult E b) (honly : ∀ c, c ≠ b → mult E c < k)
    (stop : ¬ Progress k E) (P : Finset (Fin n)) (hc : P.card ≤ k)
    (hne : ∀ i ∈ P, E i - b ≠ 0)
    (safe : (∀ p ∈ dangerPrimes k n, ∃ j ∉ P, ¬ (p:ℤ) ∣ E j - b) ∨
      (∃ i₀ : Fin n, ∀ i ∈ P, i ≠ i₀ → ∃ j ∉ P, E j - b = E i - b) ∨
      (∃ d : ℤ, Int.gcd d n = 1 ∧ ∑ i ∈ P, (E i - b) = (k:ℤ)*d))
    (hd : (k:ℤ) ∣ ∑ i ∈ P, (E i - b)) : ∑ i ∈ P, (E i - b) = 0 := by
  by_contra hbad
  have hk0 : (k:ℤ) ≠ 0 := by omega
  obtain ⟨d, hd⟩ := hd
  have hd0 : d ≠ 0 := by intro h; rw [h,mul_zero] at hd; contradiction
  have hp : 0 < P.card := card_pos.mpr (nonempty_of_ne_empty (by
    intro h; rw [h,sum_empty] at hbad; contradiction))
  let B := univ.filter fun i => E i = b
  have cb : k ≤ B.card := hb
  obtain ⟨T,ht,ct⟩ := exists_subset_card_eq (show k-P.card ≤ B.card by omega)
  have htB (i) (hi : i ∈ T) : E i = b := (mem_filter.mp (ht hi)).2
  have hpB (i) (hi : i ∈ P) : E i ≠ b := sub_ne_zero.mp (hne i hi)
  have dis : Disjoint P T := disjoint_left.mpr fun i hi hj => hpB i hi (htB i hj)
  let S := P ∪ T
  have cs : S.card = k := by rw [card_union_of_disjoint dis,ct]; omega
  have eq : ∑ i ∈ S, E i = (k:ℤ)*(b+d) := by
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at hd
    rw [sum_union dis,sum_congr (show T = T from rfl) htB,sum_const,ct,nsmul_eq_mul,
      Nat.cast_sub hc]
    linarith
  have dv : (k:ℤ) ∣ ∑ i ∈ S, E i := ⟨_,eq⟩
  have hav : (∑ i ∈ S, E i)/(k:ℤ) = b+d := by rw [eq,Int.mul_ediv_cancel_left _ hk0]
  obtain ⟨u,hu,hu'⟩ := exists_mem_notMem_of_card_lt_card (by omega : T.card < B.card)
  have eu : E u = b := (mem_filter.mp hu).2
  have us : u ∉ S := fun h => hu' ((mem_union.mp h).resolve_left (fun h => hpB _ h eu))
  have legal : Legal k n (intAvg k E S) := by
    rcases safe with h | ⟨i₀, h⟩ | ⟨z,hz,he⟩
    · apply legal_of_two_untouched
      intro p hm
      obtain ⟨j,hj,hv⟩ := h p hm
      have hjt : j ∉ T := by intro hj; apply hv; rw [htB j hj,sub_self]; exact dvd_zero _
      exact ⟨j,by simp [S,hj,hjt],u,us,by rwa [eu]⟩
    · apply legal_of_at_most_one_unique (by omega) E S cs dv hl
      refine ⟨i₀,fun i hi hin => ?_⟩
      rcases mem_union.mp hi with hi|hi
      · obtain ⟨j,hj,he⟩ := h i hi hin
        have hjt : j ∉ T := by intro h; have := htB j h; have := hpB i hi; omega
        exact ⟨j,by simp [S,hj,hjt],by omega⟩
      · exact ⟨u,us,eu.trans (htB i hi).symm⟩
    · have he' : d = z := mul_left_cancel₀ hk0 (hd.symm.trans he)
      obtain ⟨v,hv⟩ := card_pos.mp (by omega : 0 < S.card)
      intro p hm
      refine ⟨v,u,?_⟩
      simp only [intAvg,hv,us,↓reduceIte,hav,eu,add_sub_cancel_left,he']
      intro hz'
      have hp' := Nat.mem_primeFactors.mp (mem_filter.mp hm).1
      have hpd : p ∣ Int.gcd z n := Nat.dvd_gcd (Int.natCast_dvd.mp hz') hp'.2.1
      rw [hz] at hpd
      exact hp'.1.ne_one (Nat.dvd_one.mp hpd)
  have hnc : ∃ i ∈ S, E i ≠ (∑ j ∈ S, E j)/(k:ℤ) := by
    by_contra! h
    have hm : S ⊆ univ.filter fun i => E i = b+d :=
      fun i hi => mem_filter.mpr ⟨mem_univ _,(h i hi).trans hav⟩
    exact (honly _ (by omega : b+d ≠ b)).not_ge (cs.ge.trans (card_le_card hm))
  exact stop (Or.inr ⟨_,intAvg_move (by omega) E S cs dv,
    (intAvg_sum (by omega) E S cs dv).trans hsum,legal,
    intAvg_energy_lt (by omega) E S cs dv hnc,fresh_ready E S cs hav (honly _ (by omega))⟩)

open Finset in
private lemma single_pool {k n : ℕ} (E : Fin n → ℤ) (hl : Legal k n E) (b : ℤ) :
    ∃ W : Finset (Fin n), n ≤ W.card + mult E b + (dangerPrimes k n).card ∧
      (∀ i ∈ W, E i - b ≠ 0) ∧
      ∀ p ∈ dangerPrimes k n, ∃ j ∉ W, ¬ (p:ℤ) ∣ E j - b := by
  have ex : ∀ p : ↥(dangerPrimes k n), ∃ j : Fin n, ¬ (p.val:ℤ) ∣ E j - b := by
    intro p
    obtain ⟨i,j,h⟩ := hl p.val p.property
    by_contra! h'
    exact h (by simpa using dvd_sub (h' i) (h' j))
  choose f hf using ex
  let B := univ.filter fun i => E i = b
  let V := univ.image f
  refine ⟨(B ∪ V)ᶜ, ?_, ?_, ?_⟩
  · have hv : V.card ≤ (dangerPrimes k n).card := by
      exact card_image_le.trans (by rw [card_univ,Fintype.card_coe])
    have := card_union_le B V
    rw [card_compl,Fintype.card_fin]
    change n ≤ _ + B.card + _
    omega
  · intro i hi h
    exact mem_compl.mp hi (mem_union_left V (mem_filter.mpr ⟨mem_univ _,sub_eq_zero.mp h⟩))
  · intro p hp
    exact ⟨f ⟨p,hp⟩,fun h => mem_compl.mp h (mem_union_right _ (mem_image_of_mem f (mem_univ _))),
      hf ⟨p,hp⟩⟩

open Finset in
private lemma single_finish {k n : ℕ} (hk : 3 ≤ k) (hn : 2*k < n)
    (E : Fin n → ℤ) (hsum : ∑ i, E i = 0) (hl : Legal k n E)
    (b : ℤ) (hb : k ≤ mult E b) (honly : ∀ c, c ≠ b → mult E c < k)
    (stop : ¬ Progress k E) (D : ℤ) (hg : Int.gcd D k = 1) (hD : D ≠ 0)
    (w : Fin n → ℤ) (hw : ∀ i, E i = b + w i * D)
    (hc : k ≤ ∑ i, (w i).toNat ∨ k ≤ ∑ i, (-w i).toNat →
      ∃ P : Finset (Fin n), P.card ≤ k ∧
        ((∑ i ∈ P, w i) = (k:ℤ) ∨ (∑ i ∈ P, w i) = -(k:ℤ)) ∧ ∀ i ∈ P, w i ≠ 0) :
    False := by
  obtain ⟨hgn,hd,hs⟩ := sum_coeff (by omega) E hsum hl b D hg w hw
  by_cases ht : k ≤ ∑ i, (w i).toNat ∨ k ≤ ∑ i, (-w i).toNat
  · obtain ⟨P,cp,hp,hz⟩ := hc ht
    have he : (∑ i ∈ P, (E i - b)) = (∑ i ∈ P, w i)*D := by
      rw [sum_mul]; exact sum_congr rfl (fun i _ => by rw [hw]; ring)
    obtain ⟨d,gd,eq⟩ : ∃ d : ℤ, Int.gcd d n = 1 ∧ (∑ i ∈ P, (E i - b)) = (k:ℤ)*d := by
      rcases hp with h|h
      · exact ⟨D,hgn,by rw [he,h]⟩
      · exact ⟨-D,by simpa [Int.gcd] using hgn,by rw [he,h,neg_mul,mul_neg]⟩
    have hnon (i) (hi : i ∈ P) : E i - b ≠ 0 := by
      rw [hw,add_sub_cancel_left]; exact mul_ne_zero (hz i hi) hD
    have hzero := padded_zero hk E hsum hl b hb honly stop P cp hnon
      (Or.inr (Or.inr ⟨d,gd,eq⟩)) ⟨d,eq⟩
    rw [he] at hzero
    have := (mul_eq_zero.mp hzero).resolve_right hD
    omega
  push Not at ht
  have he : ∑ i, w i = ((∑ i, (w i).toNat : ℕ):ℤ) - ((∑ i, (-w i).toNat : ℕ):ℤ) := by
    rw [Nat.cast_sum,Nat.cast_sum,← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by omega
  have hw0 : ∑ i, w i = 0 := by
    by_contra h
    rcases lt_or_gt_of_ne h with h|h
    · have := Int.le_of_dvd (by omega : 0 < -(∑ i, w i)) (dvd_neg.mpr hd); omega
    · have := Int.le_of_dvd h hd; omega
  rw [hw0,zero_mul,add_zero] at hs
  have hb0 : b = 0 := (mul_eq_zero.mp hs).resolve_left (by omega)
  apply stop
  left
  exact mixable_of_weight_bound hk hn E hsum D hD w (fun i => by rw [hw,hb0,zero_add]) ht.1

namespace Dense

open Finset

variable {n k : ℕ}

private def sums (f : Fin n → ZMod k) (T : Finset (Fin n)) : Finset (ZMod k) :=
  T.powerset.image fun V => ∑ i ∈ V, f i

private lemma mem_sums (f : Fin n → ZMod k) {T : Finset (Fin n)} {x : ZMod k} :
    x ∈ sums f T ↔ ∃ V ⊆ T, ∑ i ∈ V, f i = x := by
  simp only [sums, mem_image, mem_powerset]

private lemma double_count [NeZero k] (W : Finset (ZMod k)) (v : ZMod k)
    (hW : ∀ x ∈ W, x + x = v) : W.card ≤ 2 := by
  let g (x : ZMod k) : Bool := decide (x.val + x.val < k)
  have hg : Set.InjOn g W := by
    intro x hx y hy h
    have hxy : x + x = y + y := (hW x hx).trans (hW y hy).symm
    have he : x.val + x.val < k ↔ y.val + y.val < k := by
      by_cases hx' : x.val + x.val < k <;> by_cases hy' : y.val + y.val < k <;>
        simp [g, hx', hy'] at h ⊢
    apply ZMod.val_injective k
    by_cases hlt : x.val + x.val < k
    · have hxv := ZMod.val_add_of_lt hlt
      have hyv := ZMod.val_add_of_lt (he.mp hlt)
      rw [hxy] at hxv
      omega
    · have hxv := ZMod.val_add_val_of_le (le_of_not_gt hlt)
      have hyv := ZMod.val_add_val_of_le (le_of_not_gt (mt he.mpr hlt))
      rw [hxy] at hxv
      omega
  rw [← card_image_of_injOn hg]
  exact (card_le_univ _).trans (by simp)

/-- In a zero-sum-free layer with distinct residues, count singletons and
their complements. A collision can only be a solution of twice x = total. -/
private lemma layer [NeZero k] (f : Fin n → ZMod k) (T : Finset (Fin n))
    (hf : Set.InjOn f T) (hz : ∀ S ⊆ T, S.Nonempty → ∑ i ∈ S, f i ≠ 0) :
    2 * T.card ≤ (sums f T).card := by
  let v := ∑ i ∈ T, f i
  let A := T.image f
  let B := T.image (fun j => v - f j)
  have hA : A.card = T.card := card_image_of_injOn hf
  have hB : B.card = T.card := by
    apply card_image_of_injOn
    intro i hi j hj he
    apply hf hi hj
    change v - f i = v - f j at he
    exact sub_right_inj.mp he
  have hn (i : Fin n) (hi : i ∈ T) : f i ≠ 0 := by
    simpa using hz {i} (singleton_subset_iff.mpr hi) (singleton_nonempty i)
  have h0 := (mem_sums f (T := T) (x := 0)).mpr ⟨∅, empty_subset _, sum_empty⟩
  have hsub : A ⊆ sums f T := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    exact (mem_sums f).mpr ⟨{i}, singleton_subset_iff.mpr hi, sum_singleton _ _⟩
  have h0A : 0 ∉ A := by
    intro h
    obtain ⟨i, hi, he⟩ := mem_image.mp h
    exact hn i hi he
  by_cases ht : T.card ≤ 1
  · have hc := card_le_card (insert_subset h0 hsub)
    rw [card_insert_of_notMem h0A, hA] at hc
    omega
  have hv : v ≠ 0 := hz T Subset.rfl (card_pos.mp (by omega))
  have hvA : v ∉ A := by
    intro h
    obtain ⟨i, hi, he⟩ := mem_image.mp h
    apply hz (T.erase i) (erase_subset _ _) (card_pos.mp (by rw [card_erase_of_mem hi]; omega))
    rw [sum_erase_eq_sub hi, he]
    exact sub_self v
  have hvB : v ∉ B := by
    intro h
    obtain ⟨i, hi, he⟩ := mem_image.mp h
    exact hn i hi (sub_eq_self.mp he)
  have h0B : 0 ∉ B := by
    intro h
    obtain ⟨i, hi, he⟩ := mem_image.mp h
    exact hvA (mem_image.mpr ⟨i, hi, (sub_eq_zero.mp he).symm⟩)
  have hsubB : B ⊆ sums f T := by
    intro x hx
    obtain ⟨i, hi, he⟩ := mem_image.mp hx
    exact (mem_sums f).mpr ⟨T.erase i, erase_subset _ _, (sum_erase_eq_sub hi).trans he⟩
  have hall : insert 0 (insert v (A ∪ B)) ⊆ sums f T :=
    insert_subset h0 (insert_subset ((mem_sums f).mpr ⟨T, Subset.rfl, rfl⟩)
      (union_subset hsub hsubB))
  have hc := card_le_card hall
  rw [card_insert_of_notMem (by simp [Ne.symm hv, h0A, h0B]),
    card_insert_of_notMem (by simp [hvA, hvB])] at hc
  have hcard := card_union_add_card_inter A B
  by_cases ht2 : T.card ≤ 2
  · have := card_le_card (show A ⊆ A ∪ B from subset_union_left)
    omega
  have hcap : (A ∩ B).card ≤ 2 := by
    apply double_count _ v
    intro x hx
    obtain ⟨ha,hb⟩ := mem_inter.mp hx
    obtain ⟨i,hi,hi'⟩ := mem_image.mp ha
    obtain ⟨j,hj,hj'⟩ := mem_image.mp hb
    by_cases he : i = j
    · subst j
      rw [hi'] at hj'
      exact (sub_eq_iff_eq_add.mp hj').symm
    · have hi2 := mem_erase.mpr ⟨he,hi⟩
      exfalso
      apply hz ((T.erase j).erase i) ((erase_subset _ _).trans (erase_subset _ _))
        (card_pos.mp (by rw [card_erase_of_mem hi2, card_erase_of_mem hj]; omega))
      rw [sum_erase_eq_sub hi2, sum_erase_eq_sub hj, hi']
      exact sub_eq_zero.mpr hj'
  omega


private lemma split (f : Fin n → ZMod k) (U T : Finset (Fin n)) (ht : T ⊆ U)
    (hz : ∀ S ⊆ U, S.Nonempty → ∑ i ∈ S, f i ≠ 0) :
    (sums f T).card + (sums f (U \ T)).card ≤ (sums f U).card + 1 := by
  let v := ∑ i ∈ T, f i
  let B := (sums f (U \ T)).image (v + ·)
  have hB : B.card = (sums f (U \ T)).card :=
    card_image_of_injOn (fun _ _ _ _ h => add_left_cancel h)
  have hsub : sums f T ∪ B ⊆ sums f U := by
    intro z hz'
    rcases mem_union.mp hz' with h | h
    · obtain ⟨S, hs, he⟩ := (mem_sums f).mp h
      exact (mem_sums f).mpr ⟨S, hs.trans ht, he⟩
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      obtain ⟨S, hs, rfl⟩ := (mem_sums f).mp hx
      have hd : Disjoint T S := disjoint_left.mpr fun i hi h => (mem_sdiff.mp (hs h)).2 hi
      exact (mem_sums f).mpr ⟨T ∪ S, union_subset ht (hs.trans sdiff_subset), sum_union hd⟩
  have hsmall : sums f T ∩ B ⊆ {v} := by
    intro z hz'
    obtain ⟨ha,hb⟩ := mem_inter.mp hz'
    obtain ⟨A,hA,haz⟩ := (mem_sums f).mp ha
    obtain ⟨x,hx,hbx⟩ := mem_image.mp hb
    obtain ⟨S,hS,rfl⟩ := (mem_sums f).mp hx
    rcases S.eq_empty_or_nonempty with he | he
    · subst S
      simpa using hbx.symm
    have hd : Disjoint (T \ A) S :=
      disjoint_left.mpr fun i hi h => (mem_sdiff.mp (hS h)).2 (mem_sdiff.mp hi).1
    exfalso
    apply hz ((T \ A) ∪ S) (union_subset (sdiff_subset.trans ht) (hS.trans sdiff_subset))
      (he.mono subset_union_right)
    rw [sum_union hd, sum_sdiff_eq_sub hA, haz]
    change v - z + _ = 0
    rw [← hbx]
    abel
  have hc := card_union_add_card_inter (sums f T) B
  have hi := card_le_card hsmall
  rw [card_singleton] at hi
  have hu := card_le_card hsub
  omega

private lemma count [NeZero k] (f : Fin n → ZMod k) (M : ℕ) (U : Finset (Fin n))
    (hz : ∀ S ⊆ U, S.Nonempty → ∑ i ∈ S, f i ≠ 0)
    (hm : ∀ i ∈ U, (U.filter fun j => f j = f i).card ≤ M) :
    2 * U.card + 1 ≤ (sums f U).card + M := by
  induction M generalizing U with
  | zero =>
    have he : U = ∅ := by
      by_contra h
      obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr h
      have hpos : 0 < (U.filter fun j => f j = f i).card :=
        card_pos.mpr ⟨i, mem_filter.mpr ⟨hi,rfl⟩⟩
      exact (hm i hi).not_gt hpos
    simp [he, sums]
  | succ M ih =>
    have hsur : Set.SurjOn f (↑U) ↑(U.image f) := by
      intro x hx
      exact mem_image.mp hx
    obtain ⟨T,hT,hf,him⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn _ _ hsur
    have ht : T ⊆ U := hT
    have hm' : ∀ i ∈ U \ T, ((U \ T).filter fun j => f j = f i).card ≤ M := by
      intro i hi
      have hiU := (mem_sdiff.mp hi).1
      have hmem : f i ∈ T.image f := by rw [him]; exact mem_image_of_mem f hiU
      obtain ⟨j,hj,hji⟩ := mem_image.mp hmem
      have hsub : insert j ((U \ T).filter fun l => f l = f i) ⊆ U.filter fun l => f l = f i :=
        insert_subset (mem_filter.mpr ⟨ht hj,hji⟩) (filter_subset_filter _ sdiff_subset)
      have hc := (card_le_card hsub).trans (hm i hiU)
      rw [card_insert_of_notMem (fun h => (mem_sdiff.mp (mem_filter.mp h).1).2 hj)] at hc
      omega
    have hrest := ih (U \ T) (fun S h => hz S (h.trans sdiff_subset)) hm'
    have hl := layer f T hf (fun S h => hz S (h.trans ht))
    have hsplit := split f U T ht hz
    have hcard := card_sdiff_add_card_eq_card ht
    omega

theorem dense (hk : 3 ≤ k) (E : Fin n → ℤ) (U : Finset (Fin n))
    (hU : ∀ S ⊆ U, S.Nonempty → ¬ (k : ℤ) ∣ ∑ i ∈ S, E i)
    (hbig : k ≤ 2 * U.card) :
    ∃ i ∈ U, 2 * U.card + 1 ≤ k + (U.filter fun j => (k : ℤ) ∣ E j - E i).card := by
  let _ : NeZero k := ⟨by omega⟩
  let f : Fin n → ZMod k := fun i => (E i : ZMod k)
  have hz : ∀ S ⊆ U, S.Nonempty → ∑ i ∈ S, f i ≠ 0 := by
    intro S hs hne h
    apply hU S hs hne
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sum]
    exact h
  obtain ⟨i,hi,hmax⟩ := exists_max_image U (fun i => (U.filter fun j => f j = f i).card)
    (card_pos.mp (by omega))
  have hc := count f _ U hz hmax
  have hb := card_le_univ (sums f U)
  rw [ZMod.card] at hb
  have he : (U.filter fun j => (k : ℤ) ∣ E j - E i) = U.filter fun j => f j = f i := by
    ext j
    rw [mem_filter, mem_filter, ← ZMod.intCast_eq_intCast_iff_dvd_sub]
    exact and_congr Iff.rfl eq_comm
  exact ⟨i,hi,by rw [he]; omega⟩

theorem short (hk : 3 ≤ k) (E : Fin n → ℤ) (U : Finset (Fin n))
    (hU : ∀ S ⊆ U, S.Nonempty → ¬ (k : ℤ) ∣ ∑ i ∈ S, E i) : U.card < k := by
  by_cases h : k ≤ 2 * U.card
  · obtain ⟨i,_,hi⟩ := dense hk E U hU h
    have := card_filter_le U (fun j => (k : ℤ) ∣ E j - E i)
    omega
  · omega

theorem many (hk : 3 ≤ k) (E : Fin n → ℤ) (U : Finset (Fin n))
    (hU : ∀ S ⊆ U, S.Nonempty → ¬ (k : ℤ) ∣ ∑ i ∈ S, E i)
    (hbig : 3 * k ≤ 4 * U.card) :
    ∃ i ∈ U, k < 2 * (U.filter fun j => (k : ℤ) ∣ E j - E i).card := by
  obtain ⟨i,hi,h⟩ := dense hk E U hU (by omega)
  exact ⟨i,hi,by omega⟩

end Dense

namespace Rect

open Finset

variable {n k : ℕ}

private lemma packet (hk : 3 ≤ k) (δ : Fin n → ℤ) (W : Finset (Fin n))
    (hW : k ≤ W.card) :
    ∃ P ⊆ W, P.Nonempty ∧ P.card ≤ k ∧ (k : ℤ) ∣ ∑ i ∈ P, δ i := by
  obtain ⟨T,hT,hc⟩ := exists_subset_card_eq hW
  by_contra h
  have hfree (S : Finset (Fin n)) (hs : S ⊆ T) (hne : S.Nonempty) :
      ¬ (k : ℤ) ∣ ∑ i ∈ S, δ i := fun hd =>
    h ⟨S,hs.trans hT,hne,(card_le_card hs).trans hc.le,hd⟩
  exact (Dense.short hk δ T hfree).ne hc

/-- Remove the length restriction by repeatedly extracting packets. -/
theorem all_subsets (hk : 3 ≤ k) (δ : Fin n → ℤ) (W : Finset (Fin n))
    (hz : ∀ P ⊆ W, P.card ≤ k → (k : ℤ) ∣ ∑ i ∈ P, δ i → ∑ i ∈ P, δ i = 0) :
    ∀ P ⊆ W, (k : ℤ) ∣ ∑ i ∈ P, δ i → ∑ i ∈ P, δ i = 0 := by
  have aux (m : ℕ) : ∀ P ⊆ W, P.card ≤ m →
      (k : ℤ) ∣ ∑ i ∈ P, δ i → ∑ i ∈ P, δ i = 0 := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro P hp hc hd
      by_cases hle : P.card ≤ k
      · exact hz P hp hle hd
      obtain ⟨Q,hq,hne,hcQ,hdQ⟩ := packet hk δ P (by omega)
      have he := hz Q (hq.trans hp) hcQ hdQ
      have hsum : (∑ i ∈ P \ Q, δ i) = ∑ i ∈ P, δ i := by
        rw [sum_sdiff_eq_sub hq, he, sub_zero]
      have hlt : (P \ Q).card < m := by
        have := card_pos.mpr hne
        rw [card_sdiff_of_subset hq]
        omega
      have hd' : (k : ℤ) ∣ ∑ i ∈ P \ Q, δ i := hsum.symm ▸ hd
      exact hsum.symm.trans (ih _ hlt (P \ Q) (sdiff_subset.trans hp) le_rfl hd')
  exact fun P hp => aux _ P hp le_rfl

/-- Delete one position, then find a zero subsum that uses another position
of the same sign. Any swap across the cut preserves the zero sum. -/
private lemma constant (hk : 3 ≤ k) (δ : Fin n → ℤ) (U V : Finset (Fin n))
    (hu : 0 < U.card) (hv : k + 2 ≤ U.card + V.card)
    (hd : Disjoint U V)
    (hf : ∀ P ⊆ V, P.Nonempty → ∑ i ∈ P, δ i ≠ 0)
    (hc : ∀ i ∈ U, ∀ j ∈ U, (k : ℤ) ∣ δ i - δ j)
    (hz : ∀ P ⊆ U ∪ V, P.card ≤ k → (k : ℤ) ∣ ∑ i ∈ P, δ i → ∑ i ∈ P, δ i = 0) :
    ∃ i ∈ U, ∀ j ∈ U, δ j = δ i := by
  obtain ⟨i,hi⟩ := card_pos.mp hu
  have hcard : k ≤ ((U ∪ V).erase i).card := by
    rw [card_erase_of_mem (mem_union_left V hi), card_union_of_disjoint hd]
    omega
  obtain ⟨P,hP,hne,hPc,hmod⟩ := packet hk δ _ hcard
  have hs := hP.trans (erase_subset _ _)
  have hsum := hz P hs hPc hmod
  have hiP : i ∉ P := fun h => (mem_erase.mp (hP h)).1 rfl
  have hmeet : ∃ a ∈ U, a ∈ P := by
    by_contra h
    have hsub : P ⊆ V := fun a ha => (mem_union.mp (hs ha)).resolve_left (fun hu' =>
      h ⟨a,hu',ha⟩)
    exact hf P hsub hne hsum
  have swap (a : Fin n) (ha : a ∈ U) (haP : a ∈ P)
      (b : Fin n) (hb : b ∈ U) (hbP : b ∉ P) : δ b = δ a := by
    let Q := insert b (P.erase a)
    have hb' : b ∉ P.erase a := fun h => hbP (mem_of_mem_erase h)
    have hq : Q ⊆ U ∪ V :=
      insert_subset (mem_union_left V hb) ((erase_subset _ _).trans hs)
    have hqc : Q.card ≤ k := by
      rw [show Q = insert b (P.erase a) from rfl, card_insert_of_notMem hb',
        card_erase_add_one haP]
      exact hPc
    have hsumQ : (∑ j ∈ Q, δ j) = δ b - δ a := by
      rw [show Q = insert b (P.erase a) from rfl, sum_insert hb', sum_erase_eq_sub haP, hsum]
      abel
    have hdiv : (k : ℤ) ∣ ∑ j ∈ Q, δ j := by rw [hsumQ]; exact hc b hb a ha
    exact sub_eq_zero.mp (hsumQ.symm.trans (hz Q hq hqc hdiv))
  refine ⟨i,hi,fun j hj => ?_⟩
  by_cases hjP : j ∈ P
  · exact (swap j hj hjP i hi hiP).symm
  obtain ⟨a,ha,haP⟩ := hmeet
  exact (swap a ha haP j hj hjP).trans (swap a ha haP i hi hiP).symm

/-- A long set of nonzero increments has two opposite-sign constant classes
of combined size at least k + 2. Orient the larger class positively. -/
theorem positive (hk : 3 ≤ k) (f : Fin n → ℤ) (W : Finset (Fin n))
    (hw : 3*k ≤ 2*W.card) (hn : ∀ i ∈ W, f i ≠ 0)
    (hzero : ∀ P ⊆ W, P.card ≤ k → (k : ℤ) ∣ ∑ i ∈ P, f i → ∑ i ∈ P, f i = 0) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ ∃ A B : ℕ, ∃ D E : ℤ,
      0 < D ∧ E < 0 ∧ k+2 ≤ A+B ∧ B ≤ A ∧ A < k ∧ 0 < B ∧
      A ≤ (W.filter fun i => s*f i = D).card ∧ B ≤ (W.filter fun i => s*f i = E).card := by
  let X := W.filter fun i => 0 < f i
  let Y := W.filter fun i => ¬ 0 < f i
  have hx (i) (hi : i ∈ X) := (mem_filter.mp hi).2
  have hy (i) (hi : i ∈ Y) : f i < 0 :=
    lt_of_le_of_ne (le_of_not_gt (mem_filter.mp hi).2) (hn i (mem_filter.mp hi).1)
  have hs : X.card + Y.card = W.card := card_filter_add_card_filter_not (s := W) (fun i => 0 < f i)
  have he := all_subsets hk f W hzero
  have hX (P : Finset (Fin n)) (hP : P ⊆ X) (h : P.Nonempty) :
      ¬ (k : ℤ) ∣ ∑ i ∈ P, f i := fun hd =>
    (sum_pos (fun i hi => hx i (hP hi)) h).ne'
      (he P (hP.trans (filter_subset _ _)) hd)
  have hY (P : Finset (Fin n)) (hP : P ⊆ Y) (h : P.Nonempty) :
      ¬ (k : ℤ) ∣ ∑ i ∈ P, f i := fun hd =>
    (sum_neg (fun i hi => hy i (hP hi)) h).ne
      (he P (hP.trans (filter_subset _ _)) hd)
  have hXk := Dense.short hk f X hX
  have hYk := Dense.short hk f Y hY
  obtain ⟨a,ha,hA⟩ := Dense.dense hk f X hX (by omega)
  obtain ⟨b,hb,hB⟩ := Dense.dense hk f Y hY (by omega)
  let U := X.filter fun i => (k : ℤ) ∣ f i - f a
  let V := Y.filter fun i => (k : ℤ) ∣ f i - f b
  change 2*X.card + 1 ≤ k + U.card at hA
  change 2*Y.card + 1 ≤ k + V.card at hB
  have hU : U ⊆ X := filter_subset _ _
  have hV : V ⊆ Y := filter_subset _ _
  have hUk := lt_of_le_of_lt (card_le_card hU) hXk
  have hVk := lt_of_le_of_lt (card_le_card hV) hYk
  have hUW : U ⊆ W := hU.trans (filter_subset _ _)
  have hVW : V ⊆ W := hV.trans (filter_subset _ _)
  have hD : Disjoint U V :=
    disjoint_left.mpr fun i hi hj => (hx i (hU hi)).not_ge (hy i (hV hj)).le
  have huc (i) (hi : i ∈ U) (j) (hj : j ∈ U) : (k : ℤ) ∣ f i - f j := by
    have h := dvd_sub (mem_filter.mp hi).2 (mem_filter.mp hj).2
    rwa [sub_sub_sub_cancel_right] at h
  have hvc (i) (hi : i ∈ V) (j) (hj : j ∈ V) : (k : ℤ) ∣ f i - f j := by
    have h := dvd_sub (mem_filter.mp hi).2 (mem_filter.mp hj).2
    rwa [sub_sub_sub_cancel_right] at h
  obtain ⟨i,hi,hI⟩ := constant hk f U V (by omega) (by omega) hD
    (fun _ hp h => (sum_neg (fun l hl => hy l (hV (hp hl))) h).ne) huc
    (fun _ hp => hzero _ (hp.trans (union_subset hUW hVW)))
  obtain ⟨j,hj,hJ⟩ := constant hk f V U (by omega) (by omega) hD.symm
    (fun _ hp h => (sum_pos (fun l hl => hx l (hU (hp hl))) h).ne') hvc
    (fun _ hp => hzero _ (hp.trans (union_subset hVW hUW)))
  have hpos := hx i (hU hi)
  have hneg := hy j (hV hj)
  by_cases hle : V.card ≤ U.card
  · refine ⟨1, Or.inl rfl, U.card, V.card, f i, f j, hpos, hneg, by omega, hle, hUk,
      by omega, card_le_card ?_, card_le_card ?_⟩
    · intro l hl
      exact mem_filter.mpr ⟨hUW hl, by rw [one_mul,hI l hl]⟩
    · intro l hl
      exact mem_filter.mpr ⟨hVW hl, by rw [one_mul,hJ l hl]⟩
  · refine ⟨-1, Or.inr rfl, V.card, U.card, -f j, -f i, by omega, by omega, by omega,
      by omega, hVk, by omega, card_le_card ?_, card_le_card ?_⟩
    · intro l hl
      exact mem_filter.mpr ⟨hVW hl, by rw [neg_one_mul,hJ l hl]⟩
    · intro l hl
      exact mem_filter.mpr ⟨hUW hl, by rw [neg_one_mul,hI l hl]⟩

end Rect

namespace Pair

open Finset

variable {k A : ℕ} {D E : ℤ}

private lemma coprime (hk : 3 ≤ k) (hA : k/2 ≤ A) (hD : D ≠ 0)
    (h : ∀ i : ℕ, i ≤ A → (k : ℤ) ∣ (i : ℤ)*D → (i : ℤ)*D = 0) :
    Int.gcd D k = 1 := by
  set g := Int.gcd D k
  have hg : g ∣ k := Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right D k)
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_right _ (by omega)
  by_contra hne
  have hg2 : 2 ≤ g := by omega
  set i := k/g
  have hi : i*g = k := Nat.div_mul_cancel hg
  have hi0 : 0 < i := Nat.div_pos (Nat.le_of_dvd (by omega) hg) hg0
  have hia : i ≤ A := by
    have hle := Nat.mul_le_mul_left i hg2
    omega
  have hid : (k : ℤ) ∣ (i : ℤ)*D := by
    obtain ⟨m,hm⟩ := (show (g : ℤ) ∣ D from Int.gcd_dvd_left D k)
    exact ⟨m,by rw [hm, ← mul_assoc, ← Nat.cast_mul, hi]⟩
  exact (mul_ne_zero (by omega : (i : ℤ) ≠ 0) hD) (h i hia hid)

end Pair

namespace Rect

open Finset

variable {k A B : ℕ} {D E : ℤ}

private lemma injection (hD : D ≠ 0)
    (h : ∀ i : ℕ, i ≤ A → (k : ℤ) ∣ (i : ℤ)*D → (i : ℤ)*D = 0) :
    Set.InjOn (fun i : ℕ => (((i : ℤ)*D : ℤ) : ZMod k)) (range (A+1)) := by
  have aux (i j : ℕ) (hi : i ∈ range (A+1)) (hj : j ∈ range (A+1)) (hij : i ≤ j)
      (he : (((i : ℤ)*D : ℤ) : ZMod k) = (((j : ℤ)*D : ℤ) : ZMod k)) : i = j := by
    have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ k).mp he
    rw [← sub_mul, ← Nat.cast_sub hij] at hd
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    have hz := h (j-i) (by omega) hd
    have ht := (mul_eq_zero.mp hz).resolve_right hD
    omega
  intro i hi j hj he
  rcases le_total i j with hle | hle
  · exact aux i j hi hj hle he
  · exact (aux j i hj hi hle he.symm).symm

private lemma hit (hk : 3 ≤ k)
    (hf : Set.InjOn (fun i : ℕ => (((i : ℤ)*D : ℤ) : ZMod k)) (range (A+1)))
    (hg : Set.InjOn (fun j : ℕ => (((j : ℤ)*E : ℤ) : ZMod k)) (range (B+1)))
    (x : ℤ) :
    ∃ T : Finset (ZMod k), A+B+2 ≤ k + T.card ∧ ∀ z ∈ T,
      ∃ i j : ℕ, i ≤ A ∧ j ≤ B ∧ (((i : ℤ)*D : ℤ) : ZMod k) = z ∧
        ((((j : ℤ)*E - x : ℤ)) : ZMod k) = z ∧
        (k : ℤ) ∣ x + (i : ℤ)*D - (j : ℤ)*E := by
  have : NeZero k := ⟨by omega⟩
  let f := fun i : ℕ => (((i : ℤ)*D : ℤ) : ZMod k)
  let g := fun j : ℕ => (((j : ℤ)*E - x : ℤ) : ZMod k)
  let U := (range (A+1)).image f
  let V := (range (B+1)).image g
  have hcU : U.card = A+1 := (card_image_of_injOn hf).trans (card_range _)
  have hcV : V.card = B+1 := by
    have hin : Set.InjOn g (range (B+1)) := by
      intro i hi j hj he
      simp only [g,Int.cast_sub] at he
      exact hg hi hj (sub_left_injective he)
    exact (card_image_of_injOn hin).trans (card_range _)
  refine ⟨U ∩ V,?_,?_⟩
  · have hcap : (U ∪ V).card ≤ k := by simpa only [ZMod.card] using card_le_univ (U ∪ V)
    have := card_union_add_card_inter U V
    omega
  · intro z hz
    obtain ⟨h1,h2⟩ := mem_inter.mp hz
    obtain ⟨i,hi,hfi⟩ := mem_image.mp h1
    obtain ⟨j,hj,hgj⟩ := mem_image.mp h2
    refine ⟨i,j,Nat.le_of_lt_succ (mem_range.mp hi),Nat.le_of_lt_succ (mem_range.mp hj),hfi,hgj,?_⟩
    rw [show x + (i : ℤ)*D - (j : ℤ)*E = (i : ℤ)*D - ((j : ℤ)*E - x) by ring]
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (hgj.trans hfi.symm)

private lemma no_escape {u v g : ℕ} (hk : 3 ≤ k) (hAB : k+2 ≤ A+B)
    (hg : 0 < g) (hu0 : 2 ≤ u) (hu : u ≤ B) (hv : v ≤ A) (hc : Nat.Coprime u v)
    (h : ∀ i j : ℕ, i ≤ A → j ≤ B →
      (k : ℤ) ∣ (i : ℤ)*D - (j : ℤ)*E → (i : ℤ)*D - (j : ℤ)*E = 0)
    (hd : D = ((g*u : ℕ) : ℤ)) (he : E = ((g*v : ℕ) : ℤ)) : A+u+2 ≤ B+v := by
  obtain ⟨j,hj,hj'⟩ := Nat.exists_mul_mod_eq_of_coprime (u*k-k) hc.symm (by omega)
  have hex : u ∣ k+j*v := by
    have hm : v*j ≡ u*k-k [MOD u] := hj'
    rw [mul_comm j v]
    apply ((hm.add_left k).dvd_iff (dvd_refl u)).mpr
    rw [Nat.add_sub_of_le (Nat.le_mul_of_pos_left k (by omega : 0 < u))]
    exact dvd_mul_right _ _
  obtain ⟨i,hi⟩ := hex
  have him : A+1 ≤ i := by
    by_contra! hle
    have heq : (i : ℤ)*D - (j : ℤ)*E = (k : ℤ)*g := by
      rw [hd,he,Nat.cast_mul,Nat.cast_mul]
      have hc' : (k : ℤ)+j*v = (u : ℤ)*i := by exact_mod_cast hi
      linear_combination -(g : ℤ)*hc'
    have hzero := h i j (by omega) (by omega) ⟨g,heq⟩
    rw [heq] at hzero
    exact (mul_ne_zero (by omega : (k : ℤ) ≠ 0) (by omega : (g : ℤ) ≠ 0)) hzero
  have h₁ := Nat.mul_le_mul_left u him
  have h₂ := Nat.mul_le_mul_right v (show j+1 ≤ u by omega)
  have h₃ := Nat.mul_le_mul_right (A-v) hu0
  have h₄ := Nat.sub_add_cancel hv
  nlinarith only [h₁,h₂,h₃,h₄,hAB,hi,congrArg (fun t => u*t) h₄]

private lemma ratio (hk : 3 ≤ k) (hD : 0 < D) (hE : E < 0) (hAB : k+2 ≤ A+B)
    (hBA : B ≤ A)
    (h : ∀ i j : ℕ, i ≤ A → j ≤ B → (k : ℤ) ∣ (i : ℤ)*D + (j : ℤ)*E →
      (i : ℤ)*D + (j : ℤ)*E = 0) :
    Int.gcd D k = 1 ∧ ∃ v : ℕ, 0 < v ∧ v ≤ A ∧ -E = (v : ℤ)*D ∧ B*v < k := by
  have h' (i j : ℕ) (hi : i ≤ A) (hj : j ≤ B) :
      (k : ℤ) ∣ (i : ℤ)*D - (j : ℤ)*(-E) → (i : ℤ)*D - (j : ℤ)*(-E) = 0 := by
    simpa only [mul_neg, sub_neg_eq_add] using h i j hi hj
  have h'' (i j : ℕ) (hi : i ≤ B) (hj : j ≤ A) :
      (k : ℤ) ∣ (i : ℤ)*(-E) - (j : ℤ)*D → (i : ℤ)*(-E) - (j : ℤ)*D = 0 := by
    rw [← neg_sub, dvd_neg, neg_eq_zero]
    exact h' j i hj hi
  have hd := Pair.coprime hk (by omega : k/2 ≤ A) hD.ne'
    (fun i hi => by simpa using h' i 0 hi (by omega))
  have hf := injection (k := k) (A := A) hD.ne'
    (fun i hi => by simpa using h' i 0 hi (by omega))
  have he := injection (k := k) (A := B) (by omega : -E ≠ 0)
    (fun i hi => by simpa using h'' i 0 hi (by omega))
  obtain ⟨T,hT,hrep⟩ := hit hk hf he 0
  obtain ⟨z,hz,hz0⟩ := exists_mem_ne (by omega : 1 < T.card) 0
  obtain ⟨i,j,hi,hj,hfi,hgj,hij⟩ := hrep z hz
  rw [zero_add] at hij
  have hi0 : 0 < i := Nat.pos_of_ne_zero (by rintro rfl; exact hz0 (by simpa using hfi.symm))
  have hj0 : 0 < j := Nat.pos_of_ne_zero (by rintro rfl; exact hz0 (by simpa using hgj.symm))
  let d := D.toNat
  let e := (-E).toNat
  let g := Nat.gcd d e
  let u := d/g
  let v := e/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (by unfold d; omega)
  have hcop : Nat.Coprime u v := Nat.coprime_div_gcd_div_gcd hg
  have hgu : g*u = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hgv : g*v = e := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hd' : D = ((g*u : ℕ) : ℤ) := by rw [hgu]; unfold d; omega
  have he' : -E = ((g*v : ℕ) : ℤ) := by rw [hgv]; unfold e; omega
  have hu0 : 0 < u := by
    by_contra! ht
    rw [show u = 0 from le_antisymm ht (Nat.zero_le _),mul_zero] at hd'
    omega
  have hv0 : 0 < v := by
    by_contra! ht
    rw [show v = 0 from le_antisymm ht (Nat.zero_le _),mul_zero] at he'
    omega
  have heq := sub_eq_zero.mp (h' i j hi hj hij)
  rw [hd',he'] at heq
  have hmul : i*u = j*v := by
    have hm : i*(g*u) = j*(g*v) := by exact_mod_cast heq
    apply Nat.eq_of_mul_eq_mul_left hg
    rw [mul_left_comm g i, mul_left_comm g j, hm]
  have hu : u ≤ B := (Nat.le_of_dvd hj0 (hcop.dvd_of_dvd_mul_right
    (show u ∣ j*v by rw [← hmul]; exact dvd_mul_left _ _))).trans hj
  have hv : v ≤ A := (Nat.le_of_dvd hi0 (hcop.symm.dvd_of_dvd_mul_right
    (show v ∣ i*u by rw [hmul]; exact dvd_mul_left _ _))).trans hi
  have hu1 : u = 1 := by
    by_contra hne
    have huv := no_escape hk hAB hg (by omega : 2 ≤ u) hu hv hcop h' hd' he'
    have hvu := no_escape hk (by omega : k+2 ≤ B+A) hg (by omega : 2 ≤ v)
      hv hu hcop.symm h'' he' hd'
    omega
  have hratio : -E = (v : ℤ)*D := by
    rw [hu1,mul_one] at hd'
    rw [he',hd',Nat.cast_mul,mul_comm]
  refine ⟨hd,v,hv0,hv,hratio,?_⟩
  have bound (t : ℕ) (ht : t ≤ B) : t*v < k := by
    induction t with
    | zero => omega
    | succ t ih =>
      have hlt := ih (by omega)
      by_contra! hge
      let s := (t+1)*v-k
      have hs : s ≤ A := by unfold s; rw [Nat.add_mul,one_mul]; omega
      have heq : (s : ℤ)*D - ((t+1 : ℕ) : ℤ)*(-E) = (k : ℤ)*(-D) := by
        have hs' : (s : ℤ) = ((t+1 : ℕ) : ℤ)*v-k := by
          unfold s
          rw [Nat.cast_sub hge,Nat.cast_mul]
        rw [hratio,hs']
        ring
      have hz' := h' s (t+1) hs ht ⟨-D,heq⟩
      rw [heq] at hz'
      exact (mul_ne_zero (by omega : (k : ℤ) ≠ 0) (by omega : -D ≠ 0)) hz'
  exact bound B le_rfl

private lemma locate (hk : 3 ≤ k) (hD : 0 < D) (hE : E < 0) (hAB : k+2 ≤ A+B)
    (hBA : B ≤ A) (hAk : A < k)
    (h : ∀ i j : ℕ, i ≤ A → j ≤ B → (k : ℤ) ∣ (i : ℤ)*D + (j : ℤ)*E →
      (i : ℤ)*D + (j : ℤ)*E = 0)
    {v : ℕ} (he : -E = (v : ℤ)*D) (hv : B*v < k)
    (x : ℤ)
    (hx : ∀ i j : ℕ, i < A → j < B → i+j+1 ≤ k →
      (k : ℤ) ∣ x + (i : ℤ)*D + (j : ℤ)*E → x + (i : ℤ)*D + (j : ℤ)*E = 0) :
    ∃ w : ℤ, x = w*D ∧ -(A : ℤ) < w ∧ w ≤ (k : ℤ)-A := by
  have hf := injection (k := k) (A := A-1) hD.ne'
    (fun i hi => by simpa using h i 0 (by omega) (by omega))
  have hg := injection (k := k) (A := k-A) (by omega : -E ≠ 0)
    (fun i hi => by simpa using h 0 i (by omega) (by omega))
  obtain ⟨T,hT,hrep⟩ := hit hk hf hg x
  obtain ⟨z,hz⟩ := card_pos.mp (by omega : 0 < T.card)
  obtain ⟨i,j,hi,hj,_,_,hd⟩ := hrep z hz
  rw [mul_neg,sub_neg_eq_add] at hd
  have hzero := hx i j (by omega) (by omega) (by omega) hd
  let w := ((j*v : ℕ) : ℤ)-i
  have heq : x = w*D := by
    unfold w
    rw [Nat.cast_mul]
    linear_combination hzero + (j : ℤ)*he
  have hl := Nat.mul_le_mul_right v (show j ≤ B by omega)
  have hw : -(A : ℤ) < w ∧ w < (k : ℤ) := by unfold w; omega
  refine ⟨w,heq,hw.1,?_⟩
  by_contra! hgt
  let t := ((k : ℤ)-w).toNat
  have ht : (t : ℤ) = (k : ℤ)-w := by unfold t; omega
  have hsum : x + (t : ℤ)*D + ((0 : ℕ) : ℤ)*E = (k : ℤ)*D := by rw [heq,ht]; ring
  have hzero' := hx t 0 (by omega) (by omega) (by omega) ⟨D,hsum⟩
  rw [hsum] at hzero'
  exact (mul_ne_zero (by omega : (k : ℤ) ≠ 0) hD.ne') hzero'

set_option maxHeartbeats 600000 in
theorem correct {n : ℕ} (hk : 3 ≤ k) (f : Fin n → ℤ) (W : Finset (Fin n))
    (A B : ℕ) (D E : ℤ) (hD : 0 < D) (hE : E < 0)
    (hAB : k+2 ≤ A+B) (hBA : B ≤ A) (hAk : A < k) (_hB : 0 < B)
    (hfD : A ≤ (W.filter fun i => f i = D).card)
    (hfE : B ≤ (W.filter fun i => f i = E).card)
    (hzero : ∀ P ⊆ W, P.card ≤ k → (k:ℤ) ∣ ∑ i∈P, f i → ∑ i∈P, f i=0)
    (h : ∀ P : Finset (Fin n), P.Nonempty → P.card ≤ k → (∀ i ∈ P, f i ≠ 0) →
      (∃ i₀ : Fin n, ∀ i ∈ P, i ≠ i₀ → ∃ j ∉ P, f j = f i) →
      (k : ℤ) ∣ ∑ i ∈ P, f i → ∑ i ∈ P, f i = 0) :
    Int.gcd D k = 1 ∧ ∃ w : Fin n → ℤ, (∀ i, f i = w i * D) ∧
      (∀ i, -(A : ℤ) < w i ∧ w i ≤ (k : ℤ)-A) := by
  let U := W.filter (fun i => f i = D)
  let V := W.filter (fun i => f i = E)
  have hu (i) (hi : i ∈ U) : f i = D := (mem_filter.mp hi).2
  have hv (i) (hi : i ∈ V) : f i = E := (mem_filter.mp hi).2
  have huv : Disjoint U V := disjoint_left.mpr fun i hi hj => by
    have hi' := hu i hi
    have hj' := hv i hj
    omega
  have blocks (i j : ℕ) (hi : i ≤ A) (hj : j ≤ B) :
      ∃ I ⊆ U, ∃ J ⊆ V, I.card = i ∧ J.card = j ∧
        (∑ t ∈ I ∪ J, f t) = (i : ℤ)*D + (j : ℤ)*E := by
    obtain ⟨I,hI,hci⟩ := exists_subset_card_eq (hi.trans hfD)
    obtain ⟨J,hJ,hcj⟩ := exists_subset_card_eq (hj.trans hfE)
    refine ⟨I,hI,J,hJ,hci,hcj,?_⟩
    rw [sum_union (Disjoint.mono hI hJ huv),
      sum_congr rfl (fun t ht => hu t (hI ht)),sum_congr rfl (fun t ht => hv t (hJ ht)),
      sum_const,sum_const,hci,hcj,nsmul_eq_mul,nsmul_eq_mul]
  have hr (i j : ℕ) (hi : i ≤ A) (hj : j ≤ B) (hd : (k : ℤ) ∣ (i : ℤ)*D + (j : ℤ)*E) :
      (i : ℤ)*D + (j : ℤ)*E = 0 := by
    obtain ⟨I,hI,J,hJ,_,_,hs⟩ := blocks i j hi hj
    rw [← hs] at hd ⊢
    exact all_subsets hk f W hzero _ (union_subset
      (hI.trans (filter_subset _ _)) (hJ.trans (filter_subset _ _))) hd
  obtain ⟨hg,v,_,_,he,hbound⟩ := ratio hk hD hE hAB hBA hr
  have hvlt : v < A := by
    have := Nat.mul_le_mul_right v (by omega : 2 ≤ B)
    omega
  have rep (x : Fin n) : ∃ w : ℤ, f x = w*D ∧ -(A : ℤ) < w ∧ w ≤ (k : ℤ)-A := by
    by_cases hx0 : f x = 0
    · exact ⟨0,by rw [zero_mul,hx0],by omega,by omega⟩
    by_cases hxd : f x = D
    · exact ⟨1,by rw [one_mul,hxd],by omega,by omega⟩
    by_cases hxe : f x = E
    · exact ⟨-(v : ℤ),by rw [neg_mul, ← he, neg_neg,hxe],by omega,by omega⟩
    apply locate hk hD hE hAB hBA hAk hr he hbound
    intro i j hi hj hc hd
    obtain ⟨I,hI,J,hJ,hci,hcj,hs⟩ := blocks i j hi.le hj.le
    have hx : x ∉ I ∪ J := fun ht => (mem_union.mp ht).elim
      (fun hh => hxd (hu x (hI hh))) (fun hh => hxe (hv x (hJ hh)))
    let P := insert x (I ∪ J)
    have hsum : (∑ t ∈ P, f t) = f x + (i : ℤ)*D + (j : ℤ)*E := by
      rw [sum_insert hx,hs,add_assoc]
    rw [← hsum] at hd ⊢
    apply h P (insert_nonempty _ _) _ _ _ hd
    · rw [card_insert_of_notMem hx,card_union_of_disjoint (Disjoint.mono hI hJ huv),hci,hcj]
      exact hc
    · intro l hl
      rcases mem_insert.mp hl with rfl | hl
      · exact hx0
      rcases mem_union.mp hl with hl | hl
      · rw [hu l (hI hl)]; exact hD.ne'
      · rw [hv l (hJ hl)]; exact hE.ne
    · refine ⟨x,fun l hl hlx => ?_⟩
      rcases mem_union.mp ((mem_insert.mp hl).resolve_left hlx) with hl | hl
      · obtain ⟨a,ha,haI⟩ := exists_mem_notMem_of_card_lt_card
          (show I.card < U.card by rw [hci]; exact hi.trans_le hfD)
        have hax : a ≠ x := fun e => hxd (e ▸ hu a ha)
        have haJ : a ∉ J := fun hh => disjoint_left.mp huv ha (hJ hh)
        exact ⟨a,by simp [P,hax,haI,haJ],(hu a ha).trans (hu l (hI hl)).symm⟩
      · obtain ⟨a,ha,haJ⟩ := exists_mem_notMem_of_card_lt_card
          (show J.card < V.card by rw [hcj]; exact hj.trans_le hfE)
        have hax : a ≠ x := fun e => hxe (e ▸ hv a ha)
        have haI : a ∉ I := fun hh => disjoint_left.mp huv (hI hh) ha
        exact ⟨a,by simp [P,hax,haI,haJ],(hv a ha).trans (hv l (hJ hl)).symm⟩
  choose w hw hl hu' using rep
  exact ⟨hg,w,hw,fun i => ⟨hl i,hu' i⟩⟩

end Rect

/-- Take a maximal sum at most k using only weights greater than one.
Any remaining deficit can be supplied by positions of weight one. -/
private lemma cover_weight {k n : ℕ} (_hk : 3 ≤ k) (w : Fin n → ℤ)
    (hw : ∀ i, w i ≤ (k : ℤ)/2)
    (hm : k/2 + 1 ≤ (Finset.univ.filter fun i => w i = 1).card)
    (ht : k ≤ ∑ i, (w i).toNat) :
    ∃ P : Finset (Fin n), P.card ≤ k ∧ ∑ i ∈ P, w i = (k : ℤ) ∧ ∀ i ∈ P, 0 < w i := by
  let A := Finset.univ.filter fun i => w i = 1
  let B := Finset.univ.filter fun i => 1 < w i
  let F := B.powerset.filter fun P => (∑ i ∈ P, w i) ≤ (k : ℤ)
  have hF : F.Nonempty := ⟨∅,by simp [F]⟩
  obtain ⟨Q,hQ,hmax⟩ := Finset.exists_max_image F (fun P => ∑ i ∈ P, w i) hF
  obtain ⟨hq,hqk⟩ := Finset.mem_filter.mp hQ
  have hQB : Q ⊆ B := Finset.mem_powerset.mp hq
  have hq1 (i) (hi : i ∈ Q) : 1 < w i := (Finset.mem_filter.mp (hQB hi)).2
  have ha1 (i) (hi : i ∈ A) : w i = 1 := (Finset.mem_filter.mp hi).2
  have hqa : Disjoint Q A := by
    rw [Finset.disjoint_left]
    intro i hi hj
    exact (hq1 i hi).ne' (ha1 i hj)
  change k/2 + 1 ≤ A.card at hm
  have hle : (k : ℤ) - ∑ i ∈ Q, w i ≤ A.card := by
    by_contra h
    have hBQ : B ⊆ Q := by
      intro i hi
      by_contra hnot
      have hi1 : 1 < w i := (Finset.mem_filter.mp hi).2
      have hins : insert i Q ∈ F := Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.insert_subset hi hQB), by
          rw [Finset.sum_insert hnot]
          have := hw i
          omega⟩
      have hbad := hmax (insert i Q) hins
      rw [Finset.sum_insert hnot] at hbad
      omega
    have hs : ∑ i, ((w i).toNat : ℤ) = (∑ i ∈ Q, w i) + (A.card : ℤ) := by
      have hsub : ∑ i ∈ Q ∪ A, ((w i).toNat : ℤ) = ∑ i, ((w i).toNat : ℤ) := by
        apply Finset.sum_subset (Finset.subset_univ _)
        intro i _ hi
        have hi' : w i ≤ 0 := by
          by_contra hpos
          apply hi
          by_cases hone : w i = 1
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hone⟩)
          · exact Finset.mem_union_left _ (hBQ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩))
        omega
      rw [← hsub, Finset.sum_union hqa,
        Finset.sum_congr rfl (g := w) (fun i hi => Int.toNat_of_nonneg (by have := hq1 i hi; omega)),
        Finset.sum_congr (rfl : A = A) (g := fun _ => (1 : ℤ)) (fun i hi => by rw [ha1 i hi]; norm_num),
        Finset.sum_const, nsmul_eq_mul, mul_one]
    have ht' : (k : ℤ) ≤ ∑ i, ((w i).toNat : ℤ) := by exact_mod_cast ht
    omega
  obtain ⟨T,hTA,hT⟩ := Finset.exists_subset_card_eq (s := A)
    (n := ((k : ℤ) - ∑ i ∈ Q, w i).toNat) (by omega)
  have hs : ∑ i ∈ Q ∪ T, w i = (k : ℤ) := by
    rw [Finset.sum_union (Finset.disjoint_of_subset_right hTA hqa),
      Finset.sum_congr (rfl : T = T) (g := fun _ => (1 : ℤ)) (fun i hi => ha1 i (hTA hi)),
      Finset.sum_const, nsmul_eq_mul, mul_one, hT]
    omega
  have hp : ∀ i ∈ Q ∪ T, 0 < w i := by
    intro i hi
    rcases Finset.mem_union.mp hi with hq' | ht'
    · exact lt_trans zero_lt_one (hq1 i hq')
    · rw [ha1 i (hTA ht')]
      exact zero_lt_one
  refine ⟨Q ∪ T,?_,hs,hp⟩
  have hcard : ∑ _i ∈ Q ∪ T, (1 : ℤ) ≤ ∑ i ∈ Q ∪ T, w i :=
    Finset.sum_le_sum (fun i hi => by have := hp i hi; omega)
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, hs] at hcard
  exact_mod_cast hcard

/-- Choose a smallest set of negative positions of absolute sum at least k.
Each chosen weight strictly exceeds the overshoot. There are at least two
chosen weights, so there is room to correct the overshoot using ones. -/
private lemma cover_rect {k n A : ℕ} (hk : 3 ≤ k) (w : Fin n → ℤ)
    (hA : k/2+1 ≤ A) (hAk : A < k)
    (hm : A ≤ (Finset.univ.filter fun i => w i = 1).card)
    (hw : ∀ i, -(A : ℤ) ≤ w i ∧ w i ≤ (k : ℤ)-A)
    (ht : k ≤ ∑ i, (w i).toNat ∨ k ≤ ∑ i, (-w i).toNat) :
    ∃ P : Finset (Fin n), P.card ≤ k ∧
      ((∑ i ∈ P, w i) = (k : ℤ) ∨ (∑ i ∈ P, w i) = -(k : ℤ)) ∧ ∀ i ∈ P, w i ≠ 0 := by
  rcases ht with ht | ht
  · obtain ⟨P,hP,hs,hpos⟩ := cover_weight hk w
      (fun i => by have := hw i; omega) (by omega) ht
    exact ⟨P,hP,Or.inl hs,fun i hi => (hpos i hi).ne'⟩
  let N := Finset.univ.filter fun i => w i < 0
  let u := fun i => (-w i).toNat
  let F := N.powerset.filter fun Q => k ≤ ∑ i ∈ Q, u i
  have hF : F.Nonempty := by
    refine ⟨N,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _),?_⟩⟩
    have he : ∑ i ∈ N, u i = ∑ i, u i := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      have : 0 ≤ w i := le_of_not_gt (fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
      unfold u
      omega
    rw [he]
    exact ht
  obtain ⟨Q,hQ,hmin⟩ := Finset.exists_min_image F Finset.card hF
  obtain ⟨hQN,hkQ⟩ := Finset.mem_filter.mp hQ
  have hsub : Q ⊆ N := Finset.mem_powerset.mp hQN
  have hneg (i) (hi : i ∈ Q) : w i < 0 := (Finset.mem_filter.mp (hsub hi)).2
  let e := (∑ i ∈ Q, u i) - k
  have he : ∑ i ∈ Q, u i = k+e := by unfold e; omega
  have hb (i) (hi : i ∈ Q) : e+1 ≤ u i := by
    by_contra h
    have hs := Finset.add_sum_erase Q u hi
    have hq : Q.erase i ∈ F := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans hsub),by omega⟩
    exact (Finset.card_erase_lt_of_mem hi).not_ge (hmin _ hq)
  have hqne : Q.Nonempty := by
    by_contra h
    have h0 := Finset.not_nonempty_iff_eq_empty.mp h
    rw [h0,Finset.sum_empty] at hkQ
    omega
  obtain ⟨j,hj⟩ := hqne
  have huj : u j ≤ A := by unfold u; have := hw j; omega
  have hq2 : 2 ≤ Q.card := by
    have hpos := Finset.card_pos.mpr (show Q.Nonempty from ⟨j,hj⟩)
    by_contra h
    obtain ⟨i,hq⟩ := Finset.card_eq_one.mp (show Q.card = 1 by omega)
    have hij : j = i := Finset.mem_singleton.mp (hq ▸ hj)
    rw [hq,Finset.sum_singleton,← hij] at hkQ
    omega
  have hfit : Q.card + e ≤ k := by
    have hl : ∑ _i ∈ Q, (e+1) ≤ ∑ i ∈ Q, u i := Finset.sum_le_sum hb
    rw [Finset.sum_const,smul_eq_mul,he,Nat.mul_add,Nat.mul_one] at hl
    have := Nat.mul_le_mul_right e hq2
    omega
  obtain ⟨T,hT,htc⟩ := Finset.exists_subset_card_eq
    (s := Finset.univ.filter fun i => w i = 1) (n := e) (by have := hb j hj; omega)
  have ht1 (i) (hi : i ∈ T) : w i = 1 := (Finset.mem_filter.mp (hT hi)).2
  have hd : Disjoint Q T := by
    rw [Finset.disjoint_left]
    intro i hi hi'
    have := hneg i hi
    rw [ht1 i hi'] at this
    omega
  refine ⟨Q ∪ T,?_,Or.inr ?_,?_⟩
  · rwa [Finset.card_union_of_disjoint hd,htc]
  · have hs : ∑ i ∈ Q, w i = -((k : ℤ)+e) := by
      have hu : ∑ i ∈ Q, (u i : ℤ) = (k : ℤ) + e := by exact_mod_cast he
      rw [Finset.sum_congr rfl (g := fun i => -w i) (fun i hi =>
        Int.toNat_of_nonneg (neg_nonneg.mpr (hneg i hi).le)), Finset.sum_neg_distrib] at hu
      omega
    rw [Finset.sum_union hd,hs,Finset.sum_congr rfl ht1,Finset.sum_const,htc,nsmul_eq_mul]
    ring
  · intro i hi
    rcases Finset.mem_union.mp hi with h | h
    · exact (hneg i h).ne
    · rw [ht1 i h]
      exact one_ne_zero

open Finset in
set_option maxHeartbeats 800000 in
private lemma dense_progress {k n : ℕ} (hk : 3 ≤ k) (hn : 2*k < n)
    (E : Fin n → ℤ) (hsum : ∑ i, E i = 0) (hl : Legal k n E)
    (b : ℤ) (hb : k ≤ mult E b) (honly : ∀ c, c ≠ b → mult E c < k)
    (hbound : 3*k + 2*mult E b + 2*(dangerPrimes k n).card ≤ 2*n) : Progress k E := by
  by_contra stop
  let f := fun i => E i - b
  obtain ⟨W,hW,hnz,hsafe⟩ := single_pool E hl b
  have hz : ∀ P ⊆ W, P.card ≤ k → (k:ℤ) ∣ ∑ i ∈ P, f i → ∑ i ∈ P, f i = 0 := by
    intro P hp cp hd
    refine padded_zero hk E hsum hl b hb honly stop P cp (fun i hi => hnz i (hp hi))
      (Or.inl ?_) hd
    intro p h
    obtain ⟨j,hj,hv⟩ := hsafe p h
    exact ⟨j,fun h => hj (hp h),hv⟩
  obtain ⟨s,hs,A,B,D,F,hD,hF,hab,hba,hak,hB,hp,hm⟩ :=
    Rect.positive hk f W (by omega) hnz hz
  have sn : s ≠ 0 := by omega
  have mv (P : Finset (Fin n)) (h : (k:ℤ) ∣ ∑ i ∈ P, s*f i) : (k:ℤ) ∣ ∑ i ∈ P, f i := by
    rw [← mul_sum] at h
    rcases hs with rfl|rfl <;> simpa using h
  have hz' : ∀ P ⊆ W, P.card ≤ k → (k:ℤ) ∣ ∑ i ∈ P, s*f i → ∑ i ∈ P, s*f i = 0 := by
    intro P hP hc hd
    rw [← mul_sum, hz P hP hc (mv P hd), mul_zero]
  have hz'' (P : Finset (Fin n)) (_hne : P.Nonempty) (cp : P.card ≤ k)
      (h₀ : ∀ i ∈ P, s*f i ≠ 0) (h₁ : ∃ a : Fin n, ∀ i ∈ P, i ≠ a → ∃ j ∉ P, s*f j = s*f i)
      (hd : (k:ℤ) ∣ ∑ i ∈ P, s*f i) : ∑ i ∈ P, s*f i = 0 := by
    have hzP : ∑ i ∈ P, f i = 0 := by
      refine padded_zero hk E hsum hl b hb honly stop P cp
        (fun i hi => right_ne_zero_of_mul (h₀ i hi)) (Or.inr (Or.inl ?_)) (mv P hd)
      obtain ⟨a,ha⟩ := h₁
      refine ⟨a,fun i hi he => ?_⟩
      obtain ⟨j,hj,heq⟩ := ha i hi he
      exact ⟨j,hj,mul_left_cancel₀ sn heq⟩
    rw [← mul_sum,hzP,mul_zero]
  obtain ⟨hg,w,hw,hw'⟩ := Rect.correct hk (fun i => s*f i) W A B D F hD hF hab hba hak hB hp hm hz' hz''
  have hmass : A ≤ (univ.filter fun i => w i = 1).card := by
    refine hp.trans (card_le_card ?_)
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _,mul_right_cancel₀ hD.ne'
      (by rw [one_mul, ← hw, (mem_filter.mp hi).2])⟩
  have hg' : Int.gcd (s*D) k = 1 := by
    rcases hs with rfl|rfl <;> simpa [Int.gcd] using hg
  refine single_finish hk hn E hsum hl b hb honly stop (s*D) hg' (mul_ne_zero sn hD.ne') w ?_
    (cover_rect hk w (by omega) hak hmass (fun i => ⟨(hw' i).1.le,(hw' i).2⟩))
  intro i
  have hw₁ := hw i
  dsimp [f] at hw₁
  rcases hs with rfl|rfl <;> linarith

private lemma pool_bound {k n : ℕ} (hk : 3 ≤ k) (hn : 2*k < n) :
    k + (dangerPrimes k n).card ≤ n := by
  have h2 : 2 ^ (dangerPrimes k n).card ≤ n := by
    calc
      _ = ∏ _p ∈ dangerPrimes k n, 2 := by rw [Finset.prod_const]
      _ ≤ ∏ p ∈ dangerPrimes k n, p := Finset.prod_le_prod' fun _ hp =>
        (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1.two_le
      _ ≤ n := Nat.le_of_dvd (by omega)
        ((Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)).trans (Nat.prod_primeFactors_dvd n))
  by_contra! h
  have he : 2*(n-k) < 2^(n-k+1) := by
    have hh : n-k < 2^(n-k) := Nat.lt_two_pow_self
    rw [pow_succ]; omega
  have := Nat.pow_le_pow_right (by omega : 0 < 2)
    (show n-k+1 ≤ (dangerPrimes k n).card by omega)
  omega


private lemma from_sparse {k n : ℕ} (hk : 3 ≤ k) (hn : 2*k < n)
    (tail : ∀ (E : Fin n → ℤ), ∑ i, E i = 0 → Legal k n E →
      ∀ b : ℤ, k ≤ mult E b → mult E b < 2*k →
      (∀ c, c ≠ b → mult E c < k) →
      2*n < 3*k + 2*mult E b + 2*(dangerPrimes k n).card →
      (∀ P : Finset (Fin n), P.card ≤ k → (∀ i ∈ P, E i ≠ b) →
        (∀ p ∈ dangerPrimes k n, ∃ j ∉ P, ¬ (p:ℤ) ∣ E j - b) →
        (k:ℤ) ∣ ∑ i ∈ P, (E i - b) → ∑ i ∈ P, (E i - b) = 0) →
      Mixable k (fun i => (E i : ℚ))) :
    ∀ x : Fin n → ℚ, (∃ i j, x i ≠ x j) → ∀ v : Fin n → ℤ, IsPrimitiveVector x v →
      rad (G v) ∣ k → Mixable k x := by
  intro x hx v hv hrad
  have step (E : Fin n → ℤ) (hs : ∑ i, E i = 0) (hl : Legal k n E)
      (hr : Ready k E) : Progress k E := by
    by_cases h : 2 ≤ (heavy k E).card
    · exact descent_step hk hn E hs hl h
    obtain ⟨b,hb,ub⟩ := hr.resolve_left h
    have only (c) (hc : c ≠ b) : mult E c < k := by
      by_contra! hbig
      have sub : ({c,b} : Finset ℤ) ⊆ heavy k E := by
        intro y hy
        rw [mem_heavy (by omega)]
        rcases Finset.mem_insert.mp hy with rfl|hy
        · exact hbig
        · rw [Finset.mem_singleton.mp hy]; exact hb
      exact h (by simpa [Finset.card_pair hc] using Finset.card_le_card sub)
    by_cases bound : 3*k + 2*mult E b + 2*(dangerPrimes k n).card ≤ 2*n
    · exact dense_progress hk hn E hs hl b hb only bound
    by_contra stop
    apply stop
    left
    refine tail E hs hl b hb ub only (by omega) (fun P cp hp hp' => ?_)
    exact padded_zero hk E hs hl b hb only stop P cp
      (fun i hi => sub_ne_zero.mpr (hp i hi)) (Or.inl hp')
  have mix (e : ℕ) : ∀ E : Fin n → ℤ, energy E ≤ e → ∑ i, E i = 0 →
      Legal k n E → Ready k E → Mixable k (fun i => (E i : ℚ)) := by
    induction e using Nat.strong_induction_on with
    | h e ih =>
      intro E he hs hl hr
      rcases step E hs hl hr with H | ⟨F,hm,hs',hl',lt,hr'⟩
      · exact H
      obtain ⟨y,hy,hc⟩ := ih (energy F) (by omega) F le_rfl hs' hl' hr'
      exact ⟨y,.head hm hy,hc⟩
  have hk0 : k ≠ 0 := by omega
  obtain ⟨hsum0, hleg0⟩ := legal_init hk (by omega) x hx v hv hrad
  let E0 : Fin n → ℤ := fun i => (k : ℤ) * v i
  have hnc0 : ∃ i j, E0 i ≠ E0 j := by
    obtain ⟨⟨c, hc0, hc⟩, _⟩ := hv
    obtain ⟨i, j, hij⟩ := hx
    refine ⟨i, j, fun h => hij ?_⟩
    have hveq : v i = v j := mul_left_cancel₀ (by exact_mod_cast hk0) h
    have h1 := hc i
    have h2 := hc j
    rw [hveq] at h1
    linarith
  obtain ⟨E1, hreach1, hsum1, hleg1, h2_1⟩ :=
    init_ready hk hn (pool_bound hk hn) E0 hsum0 hleg0 (fun i => dvd_mul_right _ _) hnc0
  obtain ⟨y, hreach2, hconst⟩ :=
    mix (energy E1) E1 le_rfl hsum1 hleg1 h2_1
  have hmixE0 : Mixable k (fun i => (E0 i : ℚ)) := ⟨y, hreach1.trans hreach2, hconst⟩
  obtain ⟨⟨c, hc0, hc⟩, _⟩ := hv
  have hkc : (k : ℚ) / c ≠ 0 := div_ne_zero (by exact_mod_cast hk0) hc0
  refine mixable_of_affine hk0 ((k : ℚ) / c) (-((k : ℚ) / c * OMA.S_the_sharp_dimension_threshold_for_finite_k_ary_averaging_p_0027.mean x)) x ?_ hkc
  have heq : (fun i => (k : ℚ) / c * x i + -((k : ℚ) / c * OMA.S_the_sharp_dimension_threshold_for_finite_k_ary_averaging_p_0027.mean x)) =
      fun i => (E0 i : ℚ) := by
    funext i
    simp only [E0, Int.cast_mul, Int.cast_natCast]
    have hci := hc i
    field_simp
    linarith
  rwa [heq]


/-- The entire upper band above the new explicit threshold. -/
theorem high_band {k n : ℕ} (hk : 3 ≤ k)
    (hn : 7*k + 2*(n.primeFactors.filter fun p => ¬ p ∣ k).card ≤ 2*n + 2) :
    ∀ x : Fin n → ℚ, (∃ i j, x i ≠ x j) → ∀ v : Fin n → ℤ, IsPrimitiveVector x v →
      rad (G v) ∣ k → Mixable k x := by
  apply from_sparse hk (by omega)
  intro E _ _ b _ hb _ h _
  unfold dangerPrimes at h
  omega

open OMA.S_the_sharp_dimension_threshold_for_finite_k_ary_averaging_p_0027
namespace Transfer

/- Common factor transfer, following @yuka30240. We use integer rescaling and
a decreasing singleton difference in place of an asymptotic valuation argument. -/

variable {n p K N : ℕ}

private def rows {α : Type} [AddCommMonoid α]
    (e : Fin p × Fin N ≃ Fin n) (v : Fin n → α) (j : Fin N) :=
  ∑ i : Fin p, v (e (i,j))

private lemma simulate (hp : 0 < p) (hK : 0 < K)
    (e : Fin p × Fin N ≃ Fin n) (x : Fin n → ℚ) (S : Finset (Fin N)) (hs : S.card = K) :
    ∃ y, Move (p*K) x y ∧
      rows e y = (fun j => if j ∈ S then (∑ l ∈ S, rows e x l) / K else rows e x j) ∧
      ∀ i j, y (e (i,j)) =
        if j ∈ S then ((∑ l ∈ S, rows e x l) / K) / p else x (e (i,j)) := by
  let T := (Finset.univ ×ˢ S).image e
  have ht : T.card = p*K := by
    rw [Finset.card_image_of_injective _ e.injective, Finset.card_product,
      Finset.card_univ, Fintype.card_fin, hs]
  have hsum : ∑ i ∈ T, x i = ∑ l ∈ S, rows e x l := by
    rw [Finset.sum_image e.injective.injOn, Finset.sum_product, Finset.sum_comm]
    rfl
  let y := fun i => if i ∈ T then (∑ j ∈ T, x j) / (p*K : ℕ) else x i
  have hy : ∀ i j, y (e (i,j)) =
        if j ∈ S then ((∑ l ∈ S, rows e x l) / K) / p else x (e (i,j)) := by
    intro i j
    have hmem : e (i,j) ∈ T ↔ j ∈ S := by simp [T]
    simp only [y, hmem, hsum, Nat.cast_mul, div_div, mul_comm (K : ℚ) (p : ℚ)]
  refine ⟨y, ⟨T, ht, rfl⟩, ?_, hy⟩
  funext j
  by_cases hj : j ∈ S
  · simp only [hj, ↓reduceIte, rows, hy, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp
  · simp only [rows, hy, hj, ↓reduceIte]

private lemma sim_mix (hp : 0 < p) (hK : 0 < K) (hkN : K ≤ N)
    (e : Fin p × Fin N ≃ Fin n) (x : Fin n → ℚ)
    (h : Mixable K (rows e x)) : Mixable (p*K) x := by
  obtain ⟨z,hz,hc⟩ := h
  have lift : ∀ u w, Relation.ReflTransGen (Move K) u w → ∀ y : Fin n → ℚ, rows e y = u →
      ∃ t, Relation.ReflTransGen (Move (p*K)) y t ∧ rows e t = w := by
    intro u w h
    induction h with
    | refl => exact fun y hy => ⟨y, .refl, hy⟩
    | tail _ hm ih =>
      intro y hy
      obtain ⟨a,ha,rfl⟩ := ih y hy
      obtain ⟨S,hS,rfl⟩ := hm
      obtain ⟨t,m,ht,_⟩ := simulate hp hK e a S hS
      exact ⟨t, ha.tail m, ht⟩
  obtain ⟨y,hxy,hy⟩ := lift _ _ hz x rfl
  have flatten : ∀ U : Finset (Fin N), ∃ t, Relation.ReflTransGen (Move (p*K)) y t ∧
      rows e t = z ∧ ∀ j ∈ U, ∀ i, t (e (i,j)) = z j / p := by
    intro U
    induction U using Finset.induction_on with
    | empty => exact ⟨y, .refl, hy, by simp⟩
    | @insert j U _ ih =>
      obtain ⟨t,ht,he,hu⟩ := ih
      obtain ⟨V,hv,cv⟩ := Finset.exists_subset_card_eq
        (s := (Finset.univ : Finset (Fin N)).erase j) (n := K-1)
        (by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
            omega)
      let S := insert j V
      have cS : S.card = K := by
        rw [Finset.card_insert_of_notMem (fun h => (Finset.mem_erase.mp (hv h)).1 rfl), cv]
        omega
      obtain ⟨a,m,ha,hval⟩ := simulate hp hK e t S cS
      have heq (l : Fin N) : (∑ r ∈ S, rows e t r) / K = z l := by
        rw [he, Finset.sum_congr rfl (g := fun _ => z l) (fun r _ => hc r l),
          Finset.sum_const, cS, nsmul_eq_mul]
        field_simp
      refine ⟨a, ht.tail m, ?_, ?_⟩
      · funext l
        rw [ha]
        rw [heq l, he]
        simp only [ite_self]
      · intro l hl i
        rw [hval, heq l]
        split_ifs with h
        · rfl
        · refine hu l ?_ i
          rcases Finset.mem_insert.mp hl with rfl | hl
          · exact (h (Finset.mem_insert_self _ _)).elim
          · exact hl
  obtain ⟨t,ht,_,hall⟩ := flatten Finset.univ
  refine ⟨t, hxy.trans ht, ?_⟩
  intro i j
  obtain ⟨⟨a,b⟩,rfl⟩ := e.surjective i
  obtain ⟨⟨c,d⟩,rfl⟩ := e.surjective j
  rw [hall b (Finset.mem_univ _) a, hall d (Finset.mem_univ _) c, hc b d]

private lemma row_zero (e : Fin p × Fin N ≃ Fin n) (v : Fin n → ℤ) (hv : ∑ i, v i = 0) :
    ∑ j, rows e v j = 0 := by
  have h := e.sum_comp v
  rw [Fintype.sum_prod_type_right, hv] at h
  exact h

private def varies {m : ℕ} (q : ℕ) (v : Fin m → ℤ) :=
  ∃ i j, (v i : ZMod q) ≠ (v j : ZMod q)

private lemma prime_size (hN : 0 < N) (v : Fin N → ℤ) (hv : ∑ i, v i = 0)
    (hg : Finset.univ.gcd v = 1) {q : ℕ} (hq : q.Prime) (hd : q ∣ G v) :
    q ∣ N := by
  let j : Fin N := ⟨0,hN⟩
  have hdiff : ∀ i, (q : ℤ) ∣ v i - v j := fun i =>
    Int.natCast_dvd.mpr (hd.trans (Finset.gcd_dvd
      (f := fun a : Fin N × Fin N => (v a.1 - v a.2).natAbs) (Finset.mem_univ (i,j))))
  have hsum : (q : ℤ) ∣ ∑ i, (v i - v j) := Finset.dvd_sum fun i _ => hdiff i
  rw [Finset.sum_sub_distrib, hv, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, zero_sub] at hsum
  rcases (Nat.prime_iff_prime_int.mp hq).dvd_or_dvd (dvd_neg.mp hsum) with h | h
  · exact Int.natCast_dvd_natCast.mp h
  · have hall (i : Fin N) (_ : i ∈ Finset.univ) : (q : ℤ) ∣ v i := by
      simpa only [sub_add_cancel] using dvd_add (hdiff i) h
    have hone : (q : ℤ) ∣ 1 := hg ▸ Finset.dvd_gcd hall
    exact (hq.ne_one (Nat.dvd_one.mp (by exact_mod_cast hone : q ∣ 1))).elim

private lemma norm_mix (hK : 2 ≤ K) (hN : K < N)
    (h : ∀ x : Fin N → ℚ, (∃ i j, x i ≠ x j) → ∀ v : Fin N → ℤ,
      IsPrimitiveVector x v → rad (G v) ∣ K → Mixable K x)
    (u : Fin N → ℤ) (hu : ∑ i, u i = 0)
    (hok : ∀ q ∈ N.primeFactors, ¬ q ∣ K → varies q u) :
    Mixable K (fun i => (u i : ℚ)) := by
  by_cases hnc : ∃ i j, (u i : ℚ) ≠ (u j : ℚ)
  · obtain ⟨v,hv,hg⟩ := Finset.extract_gcd u (s := Finset.univ)
      ⟨⟨0,by omega⟩,Finset.mem_univ _⟩
    set g := Finset.univ.gcd u
    have he (i : Fin N) : u i = g * v i := hv i (Finset.mem_univ _)
    have hgne : g ≠ 0 := by
      obtain ⟨a,b,hab⟩ := hnc
      intro ht
      exact hab (by rw [he a, he b, ht, zero_mul, zero_mul])
    have hsum : ∑ i, v i = 0 := by
      apply (mul_eq_zero.mp (show g * ∑ i, v i = 0 by
        rw [Finset.mul_sum, Finset.sum_congr rfl (fun i _ => (he i).symm), hu])).resolve_left hgne
    have hmu : mean (fun i => (u i : ℚ)) = 0 := by
      rw [mean, show (∑ i, (u i : ℚ)) = 0 by exact_mod_cast hu, zero_div]
    refine h _ hnc v ⟨⟨(g : ℚ), by exact_mod_cast hgne, fun i => ?_⟩,hg⟩ ?_
    · simp only [hmu, sub_zero, he i, Int.cast_mul]
    · apply (Nat.prod_primeFactors_dvd_iff (by omega : K ≠ 0)).mpr
      intro q hq
      have hp := (Nat.mem_primeFactors.mp hq).1
      have hd := (Nat.mem_primeFactors.mp hq).2.1
      refine Nat.mem_primeFactors.mpr ⟨hp,?_,by omega⟩
      by_contra hqk
      have hqn := prime_size (by omega) v hsum hg hp hd
      obtain ⟨i,j,hij⟩ := hok q (Nat.mem_primeFactors.mpr ⟨hp,hqn,by omega⟩) hqk
      have hdij : (q : ℤ) ∣ v j - v i :=
        Int.natCast_dvd.mpr (hd.trans (Finset.gcd_dvd
          (f := fun a : Fin N × Fin N => (v a.1 - v a.2).natAbs) (Finset.mem_univ (j,i))))
      apply hij
      rw [he i, he j, Int.cast_mul, Int.cast_mul,
        (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr hdij]
  · push Not at hnc
    exact ⟨_, Relation.ReflTransGen.refl, hnc⟩

private lemma except_two {q : ℕ} (u : Fin N → ℤ) (hs : ∑ i, u i = 0) (hq : q ∣ N)
    (hu : varies q u) (a b : Fin N)
    (c : ZMod q) (hc : ∀ i, i ≠ a → i ≠ b → (u i : ZMod q) = c) :
    (u a : ZMod q) ≠ c := by
  intro ha
  have hout (i : Fin N) (hi : i ≠ b) : (u i : ZMod q) = c := by
    by_cases e : i = a
    · rw [e,ha]
    · exact hc i e hi
  have hsum : ∑ i, ((u i : ZMod q) - c) = 0 := by
    rw [Finset.sum_sub_distrib, ← Int.cast_sum, hs, Int.cast_zero, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, (ZMod.natCast_eq_zero_iff _ _).mpr hq,
      zero_mul, sub_zero]
  have hb : (u b : ZMod q) = c := by
    rw [Finset.sum_eq_single b (fun i _ hi => sub_eq_zero.mpr (hout i hi))
      (by simp)] at hsum
    exact sub_eq_zero.mp hsum
  have hall (i : Fin N) : (u i : ZMod q) = c := by
    by_cases e : i = b
    · rw [e,hb]
    · exact hout i e
  obtain ⟨i,j,hij⟩ := hu
  exact hij ((hall i).trans (hall j).symm)

private lemma protect_pair {q : ℕ} (hN : 5 ≤ N) (u : Fin N → ℤ)
    (hs : ∑ i, u i = 0) (hq : q ∣ N) (hu : varies q u) :
    ∃ U : Finset (Fin N), U.card ≤ 2 ∧ ∀ a ∉ U, ∀ b, a ≠ b →
      ∀ w : Fin N → ℤ, (∀ i, i ≠ a → i ≠ b → w i = u i) → varies q w := by
  classical
  by_cases hbad : ∃ a b : Fin N, a ≠ b ∧ ∃ c : ZMod q,
      ∀ i, i ≠ a → i ≠ b → (u i : ZMod q) = c
  · obtain ⟨i,j,hij,c,hc⟩ := hbad
    have hi := except_two u hs hq hu i j c hc
    have hj := except_two u hs hq hu j i c (fun l hl hk => hc l hk hl)
    refine ⟨{i,j}, (Finset.card_pair hij).le, ?_⟩
    intro a ha b _ w hw
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
    have hex : ({a,b,i,j} : Finset (Fin N)).card < (Finset.univ : Finset (Fin N)).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      have hc1 := Finset.card_insert_le a ({b,i,j} : Finset (Fin N))
      have hc2 := Finset.card_insert_le b ({i,j} : Finset (Fin N))
      rw [Finset.card_pair hij] at hc2
      omega
    obtain ⟨l,_,hl⟩ := Finset.exists_mem_notMem_of_card_lt_card hex
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
    have hwl : (w l : ZMod q) = c := by
      rw [hw l hl.1 hl.2.1, hc l hl.2.2.1 hl.2.2.2]
    by_cases hb : b = i
    · refine ⟨j,l,?_⟩
      rw [hw j (Ne.symm ha.2) (by rw [hb]; exact hij.symm), hwl]
      exact hj
    · refine ⟨i,l,?_⟩
      rw [hw i (Ne.symm ha.1) (Ne.symm hb), hwl]
      exact hi
  · refine ⟨∅,by simp,?_⟩
    intro a _ b hab w hw
    by_contra h
    unfold varies at h
    push Not at h
    exact hbad ⟨a,b,hab,(w a : ZMod q),fun i hi hj => by rw [← hw i hi hj, h i a]⟩

private lemma prime_count (hN : 0 < N) (D : Finset ℕ) (hd : D ⊆ N.primeFactors)
    {q : ℕ} (hq : q ∈ N.primeFactors) (ho : q ∉ D) : D.card * 2 < N := by
  have h2 (i : ℕ) : i * 2 < 2 ^ (i+1) := by
    have h := i.lt_two_pow_self
    rw [pow_succ]
    omega
  have hc : D.card + 1 ≤ N.primeFactors.card :=
    Finset.card_lt_card ⟨hd,fun hsub => ho (hsub hq)⟩
  refine lt_of_lt_of_le (h2 D.card) ((Nat.pow_le_pow_right (by omega : 0 < 2) hc).trans ?_)
  exact (Finset.pow_card_le_prod _ (fun z : ℕ => z) 2
    (fun _ hz => (Nat.mem_primeFactors.mp hz).1.two_le)).trans
    (Nat.le_of_dvd hN (Nat.prod_primeFactors_dvd _))

private lemma protect_rows (hN : 3 ≤ N) (D : Finset ℕ) (hd : D ⊆ N.primeFactors)
    {q : ℕ} (hq : q ∈ N.primeFactors) (ho : q ∉ D)
    (u : Fin N → ℤ) (hs : ∑ i, u i = 0) (hu : ∀ t ∈ D, varies t u) :
    ∃ a : Fin N, ∀ b, a ≠ b → ∀ w : Fin N → ℤ,
      (∀ i, i ≠ a → i ≠ b → w i = u i) → ∀ t ∈ D, varies t w := by
  classical
  have hb (t : ℕ) (ht : t ∈ D) : 5 ≤ N := by
    have hnt : t ≠ q := fun he => ho (he ▸ ht)
    have hsub : ({t,q} : Finset ℕ) ⊆ N.primeFactors := by
      intro s hs
      rcases Finset.mem_insert.mp hs with rfl | hs
      · exact hd ht
      · exact Finset.mem_singleton.mp hs ▸ hq
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_pair hnt] at hcard
    by_contra hlt
    have he : N = 3 ∨ N = 4 := by omega
    rcases he with rfl | rfl
    · rw [Nat.prime_three.primeFactors, Finset.card_singleton] at hcard
      omega
    · rw [show 4 = (2 : ℕ)^2 by rfl, Nat.primeFactors_prime_pow (by decide) Nat.prime_two,
        Finset.card_singleton] at hcard
      omega
  have hex := fun t ht => protect_pair (hb t ht) u hs (Nat.mem_primeFactors.mp (hd ht)).2.1 (hu t ht)
  choose! U hU hsafe using hex
  have hlt : (D.biUnion U).card < (Finset.univ : Finset (Fin N)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt (D.card_biUnion_le_card_mul U 2 hU) (prime_count (by omega) D hd hq ho)
  obtain ⟨a,_,ha⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  exact ⟨a,fun b hab w hw t ht =>
    hsafe t ht a (fun h => ha (Finset.mem_biUnion.mpr ⟨t,ht,h⟩)) b hab w hw⟩

private lemma cross_pair (hp : 0 < p) (hN : 3 ≤ N)
    (e : Fin p × Fin N ≃ Fin n) (v : Fin n → ℤ)
    {q : ℕ} (hv : varies q v) (a : Fin N) :
    ∃ b : Fin N, a ≠ b ∧ ∃ i j : Fin p,
      (v (e (i,a)) : ZMod q) ≠ (v (e (j,b)) : ZMod q) := by
  by_contra h
  push Not at h
  obtain ⟨b,_,hb⟩ := Finset.exists_mem_ne
    (show 1 < (Finset.univ : Finset (Fin N)).card by
      rw [Finset.card_univ, Fintype.card_fin]; omega) a
  let t : Fin p := ⟨0,hp⟩
  have hall (x : Fin n) : (v x : ZMod q) = (v (e (t,a)) : ZMod q) := by
    obtain ⟨⟨i,j⟩,rfl⟩ := e.surjective x
    by_cases hj : a = j
    · subst j
      exact (h b hb.symm i t).trans (h b hb.symm t t).symm
    · exact (h j hj t i).symm
  obtain ⟨i,j,hij⟩ := hv
  exact hij ((hall i).trans (hall j).symm)

private lemma rows_vary (hp : 0 < p) (hN : 3 ≤ N) (v : Fin (p*N) → ℤ)
    (hs : ∑ i, v i = 0) (D : Finset ℕ) (hd : D ⊆ N.primeFactors)
    (hv : ∀ q ∈ D, varies q v) :
    ∃ e : Fin p × Fin N ≃ Fin (p*N), ∀ q ∈ D, varies q (rows e v) := by
  classical
  induction D using Finset.induction_on with
  | empty => exact ⟨finProdFinEquiv,by simp⟩
  | @insert q D ho ih =>
    have hd' : D ⊆ N.primeFactors := (Finset.subset_insert _ _).trans hd
    have hq := hd (Finset.mem_insert_self _ _)
    obtain ⟨e,he⟩ := ih hd' (fun t ht => hv t (Finset.mem_insert_of_mem ht))
    by_cases hall : varies q (rows e v)
    · exact ⟨e,fun t ht => by
        rcases Finset.mem_insert.mp ht with rfl | ht
        · exact hall
        · exact he t ht⟩
    unfold varies at hall
    push Not at hall
    obtain ⟨a,ha⟩ := protect_rows hN D hd' hq ho (rows e v) (row_zero e v hs) he
    obtain ⟨b,hab,i,j,hij⟩ := cross_pair hp hN e v (hv q (Finset.mem_insert_self _ _)) a
    let e' := (Equiv.swap (i,a) (j,b)).trans e
    have hw (c : Fin N) (hc : c ≠ a) (hc' : c ≠ b) : rows e' v c = rows e v c := by
      apply Finset.sum_congr rfl
      intro l _
      simp only [e',Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne
        (show (l,c) ≠ (i,a) from fun h => hc (congrArg Prod.snd h))
        (show (l,c) ≠ (j,b) from fun h => hc' (congrArg Prod.snd h))]
    refine ⟨e',fun t ht => ?_⟩
    rcases Finset.mem_insert.mp ht with rfl | ht
    · obtain ⟨c,_,hc⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (show ({a,b} : Finset (Fin N)).card < (Finset.univ : Finset (Fin N)).card by
          rw [Finset.card_pair hab, Finset.card_univ,Fintype.card_fin]; omega)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
      have heq : rows e' v a - rows e v a = v (e (j,b)) - v (e (i,a)) := by
        unfold rows
        rw [← Finset.sum_sub_distrib]
        rw [Finset.sum_eq_single i]
        · simp [e']
        · intro l _ hl
          simp only [e',Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne
            (show (l,a) ≠ (i,a) from fun h => hl (congrArg Prod.fst h))
            (show (l,a) ≠ (j,b) from fun h => hab (congrArg Prod.snd h)), sub_self]
        · simp
      refine ⟨a,c,?_⟩
      rw [hw c hc.1 hc.2, ← hall a c]
      intro h
      apply hij
      rw [ZMod.intCast_eq_intCast_iff_dvd_sub, ← heq]
      exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h.symm
    · exact ha b hab _ hw t ht

private lemma transfer_int (hp : 0 < p) (hK : 2 ≤ K) (hN : K < N)
    (h : ∀ x : Fin N → ℚ, (∃ i j, x i ≠ x j) → ∀ v : Fin N → ℤ,
      IsPrimitiveVector x v → rad (G v) ∣ K → Mixable K x)
    (v : Fin (p*N) → ℤ) (hs : ∑ i, v i = 0)
    (hv : ∀ q ∈ N.primeFactors, ¬ q ∣ K → varies q v) :
    Mixable (p*K) (fun i => (v i : ℚ)) := by
  obtain ⟨e,he⟩ := rows_vary hp (by omega : 3 ≤ N) v hs
    (N.primeFactors.filter (fun q => ¬ q ∣ K)) (Finset.filter_subset _ _)
    (fun q hq => hv q (Finset.mem_filter.mp hq).1 (Finset.mem_filter.mp hq).2)
  apply sim_mix hp (by omega) hN.le e
  have hrows : rows e (fun i => (v i : ℚ)) = fun j => ((rows e v j : ℤ) : ℚ) := by
    ext j
    simp only [rows,Int.cast_sum]
  rw [hrows]
  exact norm_mix hK hN h _ (row_zero e v hs)
    (fun q hq hqk => he q (Finset.mem_filter.mpr ⟨hq,hqk⟩))

-- The affine transport follows @bigdegenenergy's merged proof for the upper tail.
private lemma affine_mix {k : ℕ} (hk : k ≠ 0) (a b : ℚ) {x : Fin n → ℚ}
    (h : Mixable k x) : Mixable k (fun i => a*x i + b) := by
  obtain ⟨y,hy,he⟩ := h
  refine ⟨fun i => a*y i + b, ?_, fun i j => by dsimp only; rw [he i j]⟩
  clear he
  induction hy with
  | refl => exact .refl
  | tail _ hm ih =>
    refine .tail ih ?_
    obtain ⟨S,hS,rfl⟩ := hm
    refine ⟨S,hS,?_⟩
    funext i
    by_cases hi : i ∈ S
    · simp only [hi,↓reduceIte]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, hS, nsmul_eq_mul]
      have hk' : (k : ℚ) ≠ 0 := by exact_mod_cast hk
      field_simp
    · simp only [hi,↓reduceIte]

private lemma scaled_move (hp : 0 < p) (hK : 0 < K) (v : Fin n → ℤ)
    (hs : ∑ i, v i = 0) (hv : ¬ varies p v) (A : Finset (Fin n)) (hA : A.card = p*K) :
    ∃ (w : Fin n → ℤ) (m : ℤ),
      (p : ℤ)*m = ∑ j ∈ A, v j ∧ (∀ i ∈ A, w i = m) ∧ (∀ i ∉ A, w i = K*v i) ∧
      (∑ i, w i = 0) ∧
      (Mixable (p*K) (fun i => (w i : ℚ)) → Mixable (p*K) (fun i => (v i : ℚ))) := by
  have hk := Nat.mul_pos hp hK
  obtain ⟨a,_⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
  unfold varies at hv
  push Not at hv
  have hd : (p : ℤ) ∣ ∑ j ∈ A, v j := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sum,
      Finset.sum_congr rfl (fun i _ => hv i a), Finset.sum_const, hA, nsmul_eq_mul]
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr (dvd_mul_right p K),zero_mul]
  obtain ⟨m,hm⟩ := hd
  let w := fun i => if i ∈ A then m else (K : ℤ)*v i
  have hi (i : Fin n) (h : i ∈ A) : w i = m := if_pos h
  have ho (i : Fin n) (h : i ∉ A) : w i = K*v i := if_neg h
  refine ⟨w,m,hm.symm,hi,ho,?_,?_⟩
  · rw [← Finset.sum_add_sum_compl A] at hs ⊢
    rw [Finset.sum_congr rfl hi, Finset.sum_const, hA, nsmul_eq_mul, Nat.cast_mul,
      Finset.sum_congr rfl (fun i h => ho i (Finset.mem_compl.mp h)), ← Finset.mul_sum]
    rw [hm] at hs
    linear_combination (K : ℤ) * hs
  · intro hw
    obtain ⟨z,hz,hc⟩ := affine_mix hk.ne' (K : ℚ)⁻¹ 0 hw
    refine ⟨z,Relation.ReflTransGen.head ?_ hz,hc⟩
    refine ⟨A,hA,?_⟩
    funext i
    by_cases h : i ∈ A
    · simp only [h,↓reduceIte,add_zero,hi i h,← Int.cast_sum,hm,Int.cast_mul,Int.cast_natCast,Nat.cast_mul]
      field_simp
    · simp only [h,↓reduceIte,add_zero,ho i h,Int.cast_mul,Int.cast_natCast]
      field_simp

private lemma singleton (hp : p.Prime) (hK : 2 ≤ K) (D : Finset ℕ)
    (hd : ∀ q ∈ D, q.Prime ∧ ¬ q ∣ K)
    (base : ∀ v : Fin n → ℤ, (∑ i, v i = 0) → (∀ q ∈ D, varies q v) → varies p v →
      Mixable (p*K) (fun i => (v i : ℚ)))
    (v : Fin n → ℤ) (hs : ∑ i, v i = 0) (hv : ∀ q ∈ D, varies q v)
    (A : Finset (Fin n)) (hA : A.card = p*K) (c : ℤ) (hc : ∀ i ∈ A, v i = c)
    (b : Fin n) (hb : b ∉ A) (hne : v b ≠ c) :
    Mixable (p*K) (fun i => (v i : ℚ)) := by
  by_cases h : varies p v
  · exact base v hs hv h
  have hk := Nat.mul_pos hp.pos (by omega : 0 < K)
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
  let B := insert b (A.erase a)
  have hab : a ≠ b := fun e => hb (e ▸ ha)
  have haB : a ∉ B := by simp [B,hab]
  have hbA : b ∉ A.erase a := fun e => hb (Finset.mem_of_mem_erase e)
  have hB : B.card = p*K := by
    rw [Finset.card_insert_of_notMem hbA, Finset.card_erase_of_mem ha, hA]
    omega
  obtain ⟨w,m,hm,hin,hout,hw,hlift⟩ := scaled_move hp.pos (by omega) v hs h B hB
  have hwa : w a = K*c := by rw [hout a haB,hc a ha]
  have hwb : w b = m := hin b (Finset.mem_insert_self _ _)
  have hdiff : (p : ℤ) * (w a - m) = c - v b := by
    rw [Finset.sum_insert hbA, Finset.sum_congr rfl (fun i hi => hc i (Finset.mem_of_mem_erase hi)),
      Finset.sum_const, Finset.card_erase_of_mem ha, hA, nsmul_eq_mul, Nat.cast_sub hk,
      Nat.cast_mul, Nat.cast_one] at hm
    rw [hwa]
    linear_combination -hm
  have hne' : w a ≠ m := fun e => hne (by rw [e,sub_self,mul_zero] at hdiff; linarith)
  have hv' (q : ℕ) (hq : q ∈ D) : varies q w := by
    have : Fact q.Prime := ⟨(hd q hq).1⟩
    have hqk : (K : ZMod q) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp (hd q hq).2
    by_contra hn
    unfold varies at hn
    push Not at hn
    have hconst (i : Fin n) : (v i : ZMod q) = (c : ZMod q) := by
      by_cases hi : i ∈ A
      · rw [hc i hi]
      by_cases hi' : i = b
      · subst i
        have he : (w a : ZMod q) = (m : ZMod q) := hwb ▸ hn a b
        have hh := congrArg (fun z : ℤ => (z : ZMod q)) hdiff
        simp only [Int.cast_mul, Int.cast_sub, he, sub_self, mul_zero] at hh
        exact (sub_eq_zero.mp hh.symm).symm
      · have hiB : i ∉ B := by simp [B, hi, hi']
        have hh := hn i a
        rw [hout i hiB, hwa, Int.cast_mul, Int.cast_mul, Int.cast_natCast] at hh
        exact mul_left_cancel₀ hqk hh
    obtain ⟨i,j,hij⟩ := hv q hq
    exact hij ((hconst i).trans (hconst j).symm)
  exact hlift (singleton hp hK D hd base w hw hv' B hB m hin a haB hne')
termination_by (v b - c).natAbs
decreasing_by
  have he := congrArg Int.natAbs hdiff
  rw [Int.natAbs_mul, Int.natAbs_natCast, show c - v b = -(v b - c) by ring, Int.natAbs_neg] at he
  have hg := hp.two_le
  have ht := Int.natAbs_pos.mpr (sub_ne_zero.mpr hne')
  nlinarith

private lemma first_bulk (hp : p.Prime) (hK : 2 ≤ K) (D : Finset ℕ)
    (hd : ∀ q ∈ D, q.Prime ∧ ¬ q ∣ K) (hsize : D.card + 2 ≤ n - p*K)
    (base : ∀ v : Fin n → ℤ, (∑ i, v i = 0) → (∀ q ∈ D, varies q v) → varies p v →
      Mixable (p*K) (fun i => (v i : ℚ)))
    (v : Fin n → ℤ) (hs : ∑ i, v i = 0) (hv : ∀ q ∈ D, varies q v)
    (hnc : ∃ a b, v a ≠ v b) :
    Mixable (p*K) (fun i => (v i : ℚ)) := by
  classical
  by_cases h : varies p v
  · exact base v hs hv h
  obtain ⟨a,b,hab⟩ := hnc
  have hex (q : ℕ) (hq : q ∈ D) : ∃ j : Fin n, (v j : ZMod q) ≠ (v a : ZMod q) := by
    obtain ⟨i,j,hij⟩ := hv q hq
    by_cases hi : (v i : ZMod q) = (v a : ZMod q)
    · exact ⟨j,fun e => hij (hi.trans e.symm)⟩
    · exact ⟨i,hi⟩
  have : Nonempty (Fin n) := ⟨a⟩
  choose! f hf using hex
  let S := insert a (insert b (D.image f))
  have hS : p*K ≤ Sᶜ.card := by
    rw [Finset.card_compl, Fintype.card_fin]
    have h₁ := Finset.card_insert_le a (insert b (D.image f))
    have h₂ := Finset.card_insert_le b (D.image f)
    have h₃ : (D.image f).card ≤ D.card := Finset.card_image_le
    unfold S
    omega
  obtain ⟨A,hAS,hA⟩ := Finset.exists_subset_card_eq hS
  have hkeep (i : Fin n) (hi : i ∈ S) : i ∉ A := fun hiA => Finset.mem_compl.mp (hAS hiA) hi
  have ha : a ∉ A := hkeep a (Finset.mem_insert_self _ _)
  have hb : b ∉ A := hkeep b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  obtain ⟨w,m,_,hin,hout,hw,hlift⟩ := scaled_move hp.pos (by omega) v hs h A hA
  have hv' (q : ℕ) (hq : q ∈ D) : varies q w := by
    have : Fact q.Prime := ⟨(hd q hq).1⟩
    have hqk : (K : ZMod q) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp (hd q hq).2
    have hj : f q ∉ A := hkeep _ (Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem f hq)))
    refine ⟨f q,a,?_⟩
    rw [hout _ hj,hout _ ha,Int.cast_mul, Int.cast_mul, Int.cast_natCast]
    exact fun e => hf q hq (mul_left_cancel₀ hqk e)
  have hab' : w a ≠ w b := by
    rw [hout a ha,hout b hb]
    exact fun e => hab (mul_left_cancel₀ (by omega : (K : ℤ) ≠ 0) e)
  apply hlift
  by_cases hma : w a = m
  · exact singleton hp hK D hd base w hw hv' A hA m hin b hb (fun e => hab' (hma.trans e.symm))
  · exact singleton hp hK D hd base w hw hv' A hA m hin a ha hma

/-- Transfer through a common prime. The size bound is needed only when the
quotient acquires a new prime at which constant residues must be avoided. -/
theorem transfer_aux (hp : p.Prime) (hK : 2 ≤ K) (hN : K < N)
    (hsize : p ∣ N → ¬ p ∣ K → N.primeFactors.card + 1 ≤ p*N-p*K)
    (h : ∀ x : Fin N → ℚ, (∃ i j, x i ≠ x j) → ∀ v : Fin N → ℤ,
      IsPrimitiveVector x v → rad (G v) ∣ K → Mixable K x) :
    ∀ x : Fin (p*N) → ℚ, (∃ i j, x i ≠ x j) → ∀ v : Fin (p*N) → ℤ,
      IsPrimitiveVector x v → rad (G v) ∣ p*K → Mixable (p*K) x := by
  intro x hx v hv hr
  have hpn := Nat.mul_pos hp.pos (by omega : 0 < N)
  have hpk := Nat.mul_pos hp.pos (by omega : 0 < K)
  obtain ⟨⟨c,hc0,hc⟩,_⟩ := hv
  have hnc : ∃ a b, v a ≠ v b := by
    obtain ⟨a,b,hab⟩ := hx
    exact ⟨a,b,fun e => hab (by have h1 := hc a; rw [e] at h1; linarith [hc b])⟩
  have hs : ∑ i, v i = 0 := by
    have hμ : (∑ i, (x i - mean x)) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mean]
      have hn' : ((p*N : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hpn.ne'
      field_simp
      ring
    have hz : c * (∑ i, (v i : ℚ)) = 0 := by
      rw [Finset.mul_sum, Finset.sum_congr rfl (fun i _ => (hc i).symm),hμ]
    have hq : (∑ i, (v i : ℚ)) = 0 := (mul_eq_zero.mp hz).resolve_left hc0
    exact_mod_cast hq
  let D := (N.primeFactors.erase p).filter fun q => ¬ q ∣ K
  have hd (q : ℕ) (hq : q ∈ D) : q.Prime ∧ ¬ q ∣ K :=
    ⟨(Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase (Finset.mem_filter.mp hq).1)).1,
      (Finset.mem_filter.mp hq).2⟩
  have hvar (q : ℕ) (hq : q ∈ D) : varies q v := by
    have hqp := (Finset.mem_erase.mp (Finset.mem_filter.mp hq).1).1
    by_contra e
    unfold varies at e
    push Not at e
    have hqg : q ∣ G v := by
      apply Finset.dvd_gcd
      intro ij _
      exact Int.natCast_dvd.mp ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (e ij.2 ij.1))
    have hg : G v ≠ 0 := by
      obtain ⟨a,b,hab⟩ := hnc
      exact Finset.gcd_ne_zero_iff.mpr ⟨(a,b),Finset.mem_univ _,
        (Int.natAbs_pos.mpr (sub_ne_zero.mpr hab)).ne'⟩
    have hqrad : q ∣ rad (G v) :=
      Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨(hd q hq).1,hqg,hg⟩)
    rcases (hd q hq).1.dvd_mul.mp (hqrad.trans hr) with hqp' | hqk
    · exact hqp ((Nat.prime_dvd_prime_iff_eq (hd q hq).1 hp).mp hqp')
    · exact (hd q hq).2 hqk
  have hmix : Mixable (p*K) (fun i => (v i : ℚ)) := by
    by_cases hbad : p ∣ N ∧ ¬ p ∣ K
    · have hcap : D.card + 2 ≤ p*N-p*K := by
        have h1 : D.card ≤ (N.primeFactors.erase p).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
        rw [Finset.card_erase_of_mem (Nat.mem_primeFactors.mpr ⟨hp,hbad.1,by omega⟩)] at h1
        have h2 := hsize hbad.1 hbad.2
        have h3 : 0 < N.primeFactors.card :=
          Finset.card_pos.mpr ⟨p,Nat.mem_primeFactors.mpr ⟨hp,hbad.1,by omega⟩⟩
        omega
      refine first_bulk hp hK D hd hcap ?_ v hs hvar hnc
      intro w hw hD hw'
      refine transfer_int hp.pos hK hN h w hw ?_
      intro q hq hqk
      by_cases e : q = p
      · subst q
        exact hw'
      · exact hD q (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨e,hq⟩,hqk⟩)
    · refine transfer_int hp.pos hK hN h v hs ?_
      intro q hq hqk
      have e : q ≠ p := by
        rintro rfl
        exact hbad ⟨(Nat.mem_primeFactors.mp hq).2.1,hqk⟩
      exact hvar q (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨e,hq⟩,hqk⟩)
  have he : (fun i => c * (v i : ℚ) + mean x) = x := by
    funext i
    linarith [hc i]
  rw [← he]
  exact affine_mix hpk.ne' c (mean x) hmix

theorem transfer (hp : p.Prime) (hK : 2 ≤ K) (hN : K < N)
    (hsize : N.primeFactors.card + 1 ≤ p*N-p*K)
    (h : ∀ x : Fin N → ℚ, (∃ i j, x i ≠ x j) → ∀ v : Fin N → ℤ,
      IsPrimitiveVector x v → rad (G v) ∣ K → Mixable K x) :
    ∀ x : Fin (p*N) → ℚ, (∃ i j, x i ≠ x j) → ∀ v : Fin (p*N) → ℤ,
      IsPrimitiveVector x v → rad (G v) ∣ p*K → Mixable (p*K) x :=
  transfer_aux hp hK hN (fun _ _ => hsize) h

theorem transfer_dvd {k : ℕ} (hp : p.Prime) (hpk : p ∣ k) (hpn : p ∣ n)
    (hK : 2 ≤ k/p) (hn : k < n) (hsize : (n/p).primeFactors.card + 1 ≤ n-k)
    (h : ∀ x : Fin (n/p) → ℚ, (∃ i j, x i ≠ x j) → ∀ v : Fin (n/p) → ℤ,
      IsPrimitiveVector x v → rad (G v) ∣ k/p → Mixable (k/p) x) :
    ∀ x : Fin n → ℚ, (∃ i j, x i ≠ x j) → ∀ v : Fin n → ℤ,
      IsPrimitiveVector x v → rad (G v) ∣ k → Mixable k x := by
  have hN : k/p < n/p := by
    by_contra! hh
    have hle := Nat.mul_le_mul_left p hh
    rw [Nat.mul_div_cancel' hpk,Nat.mul_div_cancel' hpn] at hle
    omega
  have hcap : (n/p).primeFactors.card + 1 ≤ p*(n/p) - p*(k/p) := by
    rw [Nat.mul_div_cancel' hpn,Nat.mul_div_cancel' hpk]
    exact hsize
  have result := transfer hp hK hN hcap h
  rw [Nat.mul_div_cancel' hpk,Nat.mul_div_cancel' hpn] at result
  exact result

theorem transfer_size {k : ℕ} (hp : p.Prime) (hkn : k < n) (hn : 2*k ≤ n)
    (hpn : p ∣ n) : (n/p).primeFactors.card + 1 ≤ n-k := by
  have he := Nat.mul_div_cancel' hpn
  have hN : 0 < n/p := Nat.div_pos (Nat.le_of_dvd (by omega) hpn) hp.pos
  have hl : (n/p).primeFactors.card < n/p :=
    lt_of_lt_of_le ((n/p).primeFactors.card.lt_two_pow_self) ((Finset.pow_card_le_prod _ (fun t : ℕ => t) 2
      (fun _ ht => (Nat.mem_primeFactors.mp ht).1.two_le)).trans
      (Nat.le_of_dvd hN (Nat.prod_primeFactors_dvd _)))
  have h₂ := Nat.mul_le_mul_right (n/p) hp.two_le
  omega


private lemma card_factorial (s : Finset ℕ) (hs : ∀ t ∈ s, 0 < t) :
    s.card.factorial ≤ ∏ t ∈ s, t := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s ha ih =>
    have hn : a ∉ s := fun h => (ha a h).false
    have hpos := hs a (Finset.mem_insert_self _ _)
    have hs' (t) (ht : t ∈ s) := hs t (Finset.mem_insert_of_mem ht)
    have hsub : s ⊆ Finset.Ioo 0 a :=
      fun t ht => Finset.mem_Ioo.mpr ⟨hs' t ht,ha t ht⟩
    have hcard := Finset.card_le_card hsub
    rw [Nat.card_Ioo] at hcard
    rw [Finset.card_insert_of_notMem hn, Nat.factorial_succ,Finset.prod_insert hn]
    exact Nat.mul_le_mul (by omega) (ih hs')

private lemma threshold_factorial (hK : 2 ≤ K) {r : ℕ} (hr : Sk K < r) :
    K ≤ (r-1).factorial * (r-1).factorial := by
  have hf := Nat.factorial_ne_zero (r-1)
  apply Nat.le_of_dvd (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
  apply (Nat.factorization_le_iff_dvd (by omega : K ≠ 0) (mul_ne_zero hf hf)).mp
  intro q
  by_cases hq : q ∈ K.primeFactors
  · have hp := (Nat.mem_primeFactors.mp hq).1
    have hle : q ^ ((K.factorization q + 1) / 2) ≤ Sk K :=
      Finset.le_sup (f := fun t => t ^ ((K.factorization t + 1) / 2)) hq
    have hm := (hp.pow_dvd_iff_le_factorization hf).mp
      (Nat.dvd_factorial (Nat.pow_pos hp.pos)
        (show q ^ ((K.factorization q + 1) / 2) ≤ r-1 by omega))
    rw [Nat.factorization_mul hf hf, Finsupp.add_apply]
    omega
  · have hz : K.factorization q = 0 := by
      rw [← Finsupp.notMem_support_iff,Nat.support_factorization]
      exact hq
    rw [hz]
    exact Nat.zero_le _

private lemma threshold_count (hK : 2 ≤ K) (hl : K + Sk K + 1 ≤ N) :
    N.primeFactors.card + 1 ≤ 2*(N-K) := by
  set r := N-K
  have hle := threshold_factorial hK (show Sk K < r by omega)
  have hr : 2 ≤ r := by
    by_contra! hh
    rw [show r-1 = 0 by omega,Nat.factorial_zero,one_mul] at hle
    omega
  have hlt : N < r.factorial*r.factorial := by
    let f := (r-1).factorial
    have hf : 1 ≤ f := Nat.factorial_pos _
    have hsq : 1 ≤ f*f := Nat.mul_pos hf hf
    have hmul : r.factorial = r*f := (Nat.mul_factorial_pred (by omega : r ≠ 0)).symm
    rw [hmul]
    change K ≤ f*f at hle
    have hcap : f*f + r < (r*f)*(r*f) := by
      have hprod := Nat.mul_le_mul_right (f*f) (show r+2 ≤ r*r by nlinarith)
      nlinarith only [hprod,Nat.mul_le_mul_left (r+1) hsq]
    omega
  by_contra! hbad
  have hprod := Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add r r)
  have hf := Nat.factorial_le (show r+r ≤ N.primeFactors.card by omega)
  have hc := card_factorial N.primeFactors (fun _ h => (Nat.mem_primeFactors.mp h).1.pos)
  exact hlt.not_ge (hprod.trans (hf.trans (hc.trans
    (Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd N)))))

/-- The expected lower bound in the quotient supplies all the reserved positions. -/
theorem transfer_threshold_size {k : ℕ} (hp : p.Prime) (hpk : p ∣ k) (hpn : p ∣ n)
    (hK : 2 ≤ k/p) (hl : k/p + Sk (k/p) + 1 ≤ n/p) :
    (n/p).primeFactors.card + 1 ≤ n-k := by
  have he := Nat.mul_le_mul_right (n/p-k/p) hp.two_le
  rw [Nat.mul_sub p, Nat.mul_div_cancel' hpn,Nat.mul_div_cancel' hpk] at he
  exact (threshold_count hK hl).trans he


/-- Lift the merged square network through equal row sizes, without any
primality restriction on the row size. -/
theorem transfer_square {m q : ℕ} (hq : 0 < q) (hm : 2 ≤ m)
    (x : Fin (q*(m*m)) → ℚ) : Mixable (q*(m*(m-1))) x := by
  have hk := Nat.mul_pos (by omega : 0 < m) (by omega : 0 < m-1)
  refine sim_mix hq hk (Nat.mul_le_mul_left m (Nat.sub_le _ _)) finProdFinEquiv x ?_
  exact OMA.R_the_sharp_dimension_threshold_for_finite_k_ary_averaging_p_0027_R1_H1_R1_H2_R1.mixable_sq_mul_pred hm _

theorem even_double {k : ℕ} (hk : 3 ≤ k) (he : 2 ∣ k)
    (x : Fin (2*k) → ℚ) : Mixable k x := by
  let q := k/2
  have hkq : k = q*(2*(2-1)) := by unfold q; omega
  have hnq : 2*k = q*(2*2) := by unfold q; omega
  have hh : ∀ t : Fin (2*k) → ℚ, Mixable k t := by
    rw [hnq,hkq]
    exact transfer_square (by unfold q; omega) (by omega)
  exact hh x


end Transfer

/- The centered three-block coordinates and the exchange scheme are from
@yuka30240's notes of 28 December, 19:46. -/

namespace Core

open OMA.S_the_sharp_dimension_threshold_for_finite_k_ary_averaging_p_0027
open OMA.R_the_sharp_dimension_threshold_for_finite_k_ary_averaging_p_0027_R1
open Finset Relation

variable {n k r : ℕ} {v : Fin n → ℚ} {x z : ℚ}

private def IsCore {n : ℕ} (k r : ℕ) (v : Fin n → ℚ) (x z : ℚ) : Prop :=
  (∑ i, v i) = 0 ∧ ∃ A B C : Finset (Fin n),
    A.card = k ∧ B.card = k ∧ C.card = r ∧
    Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧
    (∀ i ∈ A, v i = x) ∧ (∀ i ∈ B, v i = r*z - x) ∧ (∀ i ∈ C, v i = -(k : ℚ)*z)

private lemma IsCore.swap (hv : IsCore k r v x z) : IsCore k r v (r*z - x) z := by
  obtain ⟨hs,A,B,C,ha,hb,hc,hab,hac,hbc,fa,fb,fc⟩ := hv
  exact ⟨hs,B,A,C,hb,ha,hc,hab.symm,hbc,hac,fb,fun i hi => by rw [fa i hi]; ring,fc⟩

private lemma flat_sum {A : Finset (Fin n)} {m : ℕ} (ha : A.card = m)
    (fa : ∀ i ∈ A, v i = x) : ∑ i ∈ A, v i = m * x := by
  rw [sum_congr rfl fa, sum_const, ha, nsmul_eq_mul]

private lemma avg (v : Fin n → ℚ) {S : Finset (Fin n)} (hS : S.card = k) :
    ∃ w, Move k v w ∧ (∀ i ∈ S, w i = (∑ j ∈ S, v j) / k) ∧
      ∀ i ∉ S, w i = v i := by
  exact ⟨_, ⟨S, hS, rfl⟩, fun _ hi => if_pos hi, fun _ hi => if_neg hi⟩

private lemma close_core (hk : 3 ≤ k) (hn : n = 2*k+r) (hv : ∑ i, v i = 0)
    {A C : Finset (Fin n)} (ha : A.card = k) (hc : C.card = r) (hac : Disjoint A C)
    (fa : ∀ i ∈ A, v i = x) (fc : ∀ i ∈ C, v i = -(k : ℚ)*z) :
    ∃ w, Move k v w ∧ IsCore k r w x z := by
  let B := (A ∪ C)ᶜ
  have hb : B.card = k := by
    rw [card_compl, Fintype.card_fin, card_union_of_disjoint hac, ha, hc]
    omega
  have hab : Disjoint A B := disjoint_of_subset_left subset_union_left disjoint_compl_right
  have hcb : Disjoint C B := disjoint_of_subset_left subset_union_right disjoint_compl_right
  have sb : (∑ j ∈ B, v j) / (k : ℚ) = r*z - x := by
    have he := sum_add_sum_compl (A ∪ C) v
    rw [sum_union hac, flat_sum ha fa, flat_sum hc fc, hv] at he
    apply (div_eq_iff (by exact_mod_cast (show k ≠ 0 by omega) : (k : ℚ) ≠ 0)).mpr
    unfold B
    linarith only [he]
  obtain ⟨w,hw,hin,hout⟩ := avg v hb
  refine ⟨w,hw,(sum_move (by omega) hw).trans hv,A,B,C,ha,hb,hc,hab,hac,hcb.symm,?_,?_,?_⟩
  · exact fun i hi => (hout i (disjoint_left.mp hab hi)).trans (fa i hi)
  · exact fun i hi => (hin i hi).trans sb
  · exact fun i hi => (hout i (disjoint_left.mp hcb hi)).trans (fc i hi)

private theorem enter (hk : 3 ≤ k) (hrk : r ≤ k) (hn : n = 2*k+r) (hv : ∑ i, v i = 0)
    (D A : Finset (Fin n)) (hD : D.card = k) (hA : A.card = k) (hDA : Disjoint D A) :
    ∃ w, ReflTransGen (Move k) v w ∧
      IsCore k r w ((∑ i ∈ A, v i) / k) (-((∑ i ∈ D, v i) / k) / k) := by
  obtain ⟨C,hCD,hC⟩ := exists_subset_card_eq (s := D) (n := r) (by omega)
  have hCA := disjoint_of_subset_left hCD hDA
  obtain ⟨u,hu,fu,gu⟩ := avg v hD
  obtain ⟨t,ht,ft,gt⟩ := avg u hA
  have st : ∑ i, t i = 0 := by rw [sum_move (by omega) ht, sum_move (by omega) hu, hv]
  have fa : ∀ i ∈ A, t i = (∑ j ∈ A, v j) / k := by
    intro i hi
    rw [ft i hi, sum_congr rfl (g := v) (fun j hj => gu j (disjoint_left.mp hDA.symm hj))]
  have fc : ∀ i ∈ C, t i = -(k : ℚ)*(-((∑ j ∈ D, v j) / k) / k) := by
    intro i hi
    rw [gt i (disjoint_left.mp hCA hi), fu i (hCD hi)]
    have h0 : (k : ℚ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    field_simp
  obtain ⟨w,hw,hcore⟩ := close_core hk hn st hA hC hCA.symm fa fc
  exact ⟨w, .head hu (.head ht (.single hw)), hcore⟩

/-- Cancel as many opposite pairs as fit, repeatedly padding the move with zeros. -/
private lemma cancel_pairs (hk : 3 ≤ k) (x : ℚ) (m : ℕ) (hm : m ≤ k) (hn : 2*k < n)
    (A B : Finset (Fin n)) (ha : A.card = m) (hb : B.card = m) (hab : Disjoint A B)
    (fa : ∀ i ∈ A, v i = x) (fb : ∀ i ∈ B, v i = -x)
    (fz : ∀ i, i ∉ A → i ∉ B → v i = 0) : Mixable k v := by
  induction m using Nat.strong_induction_on generalizing A B v with
  | h m ih =>
    by_cases hm0 : m = 0
    · have ha0 := card_eq_zero.mp (ha.trans hm0)
      have hb0 := card_eq_zero.mp (hb.trans hm0)
      have hv0 (i : Fin n) : v i = 0 := fz i (by simp [ha0]) (by simp [hb0])
      exact ⟨v,.refl,fun i j => (hv0 i).trans (hv0 j).symm⟩
    let d := min m (k / 2)
    have hd : 0 < d ∧ d ≤ m ∧ 2*d ≤ k ∧ k - 2*d ≤ n - (m+m) := by
      unfold d
      omega
    obtain ⟨P,hPA,hP⟩ := exists_subset_card_eq (s := A) (n := d) (by omega)
    obtain ⟨Q,hQB,hQ⟩ := exists_subset_card_eq (s := B) (n := d) (by omega)
    obtain ⟨T,hTz,hT⟩ := exists_subset_card_eq (s := (A ∪ B)ᶜ) (n := k-2*d) (by
      rw [card_compl, Fintype.card_fin, card_union_of_disjoint hab, ha, hb]
      omega)
    have hPQ := disjoint_of_subset_left hPA (disjoint_of_subset_right hQB hab)
    have hsub : P ∪ Q ⊆ A ∪ B := union_subset_union hPA hQB
    have hpqt : Disjoint (P ∪ Q) T :=
      disjoint_of_subset_left hsub (disjoint_of_subset_right hTz disjoint_compl_right)
    let S := (P ∪ Q) ∪ T
    have hS : S.card = k := by
      rw [card_union_of_disjoint hpqt, card_union_of_disjoint hPQ, hP, hQ, hT]
      omega
    have hzero : ∀ i ∈ T, v i = 0 := by
      intro i hi
      have hi' := mem_compl.mp (hTz hi)
      exact fz i (fun h => hi' (mem_union_left _ h)) (fun h => hi' (mem_union_right _ h))
    have hsum : ∑ i ∈ S, v i = 0 := by
      rw [sum_union hpqt, sum_union hPQ, flat_sum hP (fun i hi => fa i (hPA hi)),
        flat_sum hQ (fun i hi => fb i (hQB hi)), flat_sum hT hzero]
      ring
    obtain ⟨w,hw,fw,gw⟩ := avg v hS
    have fz' : ∀ i, i ∉ A \ P → i ∉ B \ Q → w i = 0 := by
      intro i hi hj
      by_cases hs : i ∈ S
      · rw [fw i hs, hsum, zero_div]
      rw [gw i hs]
      exact fz i (fun h => hi (mem_sdiff.mpr ⟨h,fun h' => hs (mem_union_left _ (mem_union_left _ h'))⟩))
        (fun h => hj (mem_sdiff.mpr ⟨h,fun h' => hs (mem_union_left _ (mem_union_right _ h'))⟩))
    have fa' : ∀ i ∈ A \ P, w i = x := by
      intro i hi
      obtain ⟨h,h'⟩ := mem_sdiff.mp hi
      refine (gw i ?_).trans (fa i h)
      intro hi'
      rcases mem_union.mp hi' with h1 | h1
      · exact disjoint_left.mp hab h (hQB ((mem_union.mp h1).resolve_left h'))
      · exact mem_compl.mp (hTz h1) (mem_union_left _ h)
    have fb' : ∀ i ∈ B \ Q, w i = -x := by
      intro i hi
      obtain ⟨h,h'⟩ := mem_sdiff.mp hi
      refine (gw i ?_).trans (fb i h)
      intro hi'
      rcases mem_union.mp hi' with h1 | h1
      · exact disjoint_left.mp hab (hPA ((mem_union.mp h1).resolve_right h')) h
      · exact mem_compl.mp (hTz h1) (mem_union_right _ h)
    have hab' : Disjoint (A \ P) (B \ Q) :=
      disjoint_of_subset_left sdiff_subset (disjoint_of_subset_right sdiff_subset hab)
    have hw' : Mixable k w := by
      apply ih (m-d) (by omega) (by omega) (A \ P) (B \ Q) _ _ hab' fa' fb' fz'
      · rw [card_sdiff_of_subset hPA, ha, hP]
      · rw [card_sdiff_of_subset hQB, hb, hQ]
    obtain ⟨u,hu,hu'⟩ := hw'
    exact ⟨u,.head hw hu,hu'⟩

private theorem finish (hk : 3 ≤ k) (hr : 0 < r) (hn : n = 2*k+r)
    (hv : IsCore k r v x 0) : Mixable k v := by
  obtain ⟨_,A,B,C,ha,hb,hc,hab,hac,hbc,fa,fb,fc⟩ := hv
  have hcover : A ∪ B ∪ C = univ := by
    apply eq_univ_of_card
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hac,hbc⟩),
      card_union_of_disjoint hab, ha, hb, hc, Fintype.card_fin]
    omega
  refine cancel_pairs hk x k le_rfl (by omega) A B ha hb hab fa ?_ ?_
  · intro i hi
    simpa using fb i hi
  · intro i hi hj
    have h : i ∈ A ∪ B ∪ C := hcover.symm ▸ mem_univ i
    have h' := (mem_union.mp h).resolve_left (fun ht => (mem_union.mp ht).elim hi hj)
    simpa using fc i h'

/-- Iterate exchanges of an h-set and h members of a constant k-block.
The next available h-set consists of the entries removed from the old block. -/
private lemma exchange {h : ℕ} (hk : 3 ≤ k) (hh : h ≤ k)
    {R S T : Finset (Fin n)} (hs : S.card = k) (ht : T.card = h)
    (hst : Disjoint S T) (hsr : Disjoint S R) (htr : Disjoint T R)
    (d : ℕ → ℚ) (z : ℚ)
    (hrec : ∀ j, d (j+2) - d (j+1) = (-(h : ℚ)/k)*(d (j+1) - d j))
    (fs : ∀ i ∈ S, v i = d 0 * z / k)
    (ft : ∑ i ∈ T, v i = (d 1 - d 0 + h * (d 0 / k)) * z) (j : ℕ) :
    ∃ w, ∃ S' T' : Finset (Fin n), ReflTransGen (Move k) v w ∧
      S'.card = k ∧ T'.card = h ∧ Disjoint S' T' ∧ Disjoint S' R ∧ Disjoint T' R ∧
      (∀ i ∈ R, w i = v i) ∧ (∀ i ∈ S', w i = d j * z / k) ∧
      ∑ i ∈ T', w i = (d (j+1) - d j + h * (d j / k)) * z := by
  induction j with
  | zero => exact ⟨v,S,T,.refl,hs,ht,hst,hsr,htr,fun _ _ => rfl,fs,ft⟩
  | succ j ih =>
    obtain ⟨w,A,B,hw,ha,hb,hab,har,hbr,fr,fa,fb⟩ := ih
    obtain ⟨P,hPA,hP⟩ := exists_subset_card_eq (s := A) (n := h) (by omega)
    let D := (A \ P) ∪ B
    have hAP : (A \ P).card = k-h := by rw [card_sdiff_of_subset hPA, ha, hP]
    have hAB : Disjoint (A \ P) B := disjoint_of_subset_left sdiff_subset hab
    have hd : D.card = k := by rw [card_union_of_disjoint hAB, hAP, hb]; omega
    have hdp : Disjoint D P := disjoint_union_left.mpr
      ⟨sdiff_disjoint, disjoint_of_subset_right hPA hab.symm⟩
    have hdr : Disjoint D R := disjoint_union_left.mpr
      ⟨disjoint_of_subset_left sdiff_subset har, hbr⟩
    have sd : ∑ i ∈ D, w i = d (j+1) * z := by
      rw [sum_union hAB, flat_sum hAP (fun i hi => fa i (mem_sdiff.mp hi).1), fb,
        Nat.cast_sub hh]
      have hk0 : (k : ℚ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
      field_simp
      ring
    obtain ⟨u,hu,fu,gu⟩ := avg w hd
    refine ⟨u,D,P,hw.tail hu,hd,hP,hdp,hdr,disjoint_of_subset_left hPA har,?_,?_,?_⟩
    · exact fun i hi => (gu i (disjoint_left.mp hdr.symm hi)).trans (fr i hi)
    · exact fun i hi => by rw [fu i hi, sd]
    · rw [flat_sum hP (fun i hi => (gu i (disjoint_left.mp hdp.symm hi)).trans (fa i (hPA hi))),
        hrec j]
      ring

private lemma prepare {i s h : ℕ} (hi : i + r ≤ k) (hs : s ≤ r)
    (he : 2*i+s = k) (hh : (h = 1 ∧ s < r) ∨ (h = 2 ∧ i + r < k))
    (hv : IsCore k r v x z) :
    ∃ R S T : Finset (Fin n), R.card = r ∧ S.card = k ∧ T.card = h ∧
      Disjoint S T ∧ Disjoint S R ∧ Disjoint T R ∧ (∀ l ∈ R, v l = x) ∧
      (∑ l ∈ S, v l) = ((i : ℚ)*(2*k+r)-k^2)*z ∧
      (∑ l ∈ T, v l) = (if h = 1 then -(k : ℚ) else r)*z := by
  obtain ⟨_,A,B,C,ha,hb,hc,hab,hac,hbc,fa,fb,fc⟩ := hv
  obtain ⟨R,hRA,hR⟩ := exists_subset_card_eq (s := A) (n := r) (by omega)
  have hAR : (A \ R).card = k-r := by rw [card_sdiff_of_subset hRA, ha, hR]
  obtain ⟨P,hP',hP⟩ := exists_subset_card_eq (s := A \ R) (n := i) (by omega)
  obtain ⟨Q,hQB,hQ⟩ := exists_subset_card_eq (s := B) (n := i) (by omega)
  obtain ⟨F,hFC,hF⟩ := exists_subset_card_eq (s := C) (n := s) (by omega)
  have hPA : P ⊆ A := hP'.trans sdiff_subset
  have hpq := disjoint_of_subset_left hPA (disjoint_of_subset_right hQB hab)
  have hpf := disjoint_of_subset_left hPA (disjoint_of_subset_right hFC hac)
  have hqf := disjoint_of_subset_left hQB (disjoint_of_subset_right hFC hbc)
  have hpqf := disjoint_union_left.mpr ⟨hpf,hqf⟩
  let S := P ∪ Q ∪ F
  have hS : S.card = k := by
    rw [card_union_of_disjoint hpqf, card_union_of_disjoint hpq, hP, hQ, hF]
    omega
  have hSR : Disjoint S R := by
    refine disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨?_,?_⟩,?_⟩
    · exact disjoint_of_subset_left hP' sdiff_disjoint
    · exact disjoint_of_subset_left hQB (disjoint_of_subset_right hRA hab.symm)
    · exact disjoint_of_subset_left hFC (disjoint_of_subset_right hRA hac.symm)
  have hsum : ∑ l ∈ S, v l = ((i : ℚ)*(2*k+r)-k^2)*z := by
    rw [sum_union hpqf, sum_union hpq, flat_sum hP (fun l hl => fa l (hPA hl)),
      flat_sum hQ (fun l hl => fb l (hQB hl)), flat_sum hF (fun l hl => fc l (hFC hl))]
    have he' : 2*(i : ℚ)+s = k := by exact_mod_cast he
    rw [← he']
    ring
  have hfr : ∀ l ∈ R, v l = x := fun l hl => fa l (hRA hl)
  rcases hh with ⟨rfl,hlt⟩ | ⟨rfl,hlt⟩
  · obtain ⟨T,hT,hTc⟩ := exists_subset_card_eq (s := C \ F) (n := 1) (by
      rw [card_sdiff_of_subset hFC, hc, hF]; omega)
    have hTC : T ⊆ C := hT.trans sdiff_subset
    have hST : Disjoint S T := by
      refine disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨?_,?_⟩,?_⟩
      · exact disjoint_of_subset_left hPA (disjoint_of_subset_right hTC hac)
      · exact disjoint_of_subset_left hQB (disjoint_of_subset_right hTC hbc)
      · exact disjoint_of_subset_right hT disjoint_sdiff
    refine ⟨R,S,T,hR,hS,hTc,hST,hSR,
      disjoint_of_subset_left hTC (disjoint_of_subset_right hRA hac.symm),hfr,hsum,?_⟩
    rw [flat_sum hTc (fun l hl => fc l (hTC hl))]
    simp
  · obtain ⟨U,hU,hUc⟩ := exists_subset_card_eq (s := (A \ R) \ P) (n := 1) (by
      rw [card_sdiff_of_subset hP', hAR, hP]; omega)
    obtain ⟨V,hV,hVc⟩ := exists_subset_card_eq (s := B \ Q) (n := 1) (by
      rw [card_sdiff_of_subset hQB, hb, hQ]; omega)
    have hUA : U ⊆ A := (hU.trans sdiff_subset).trans sdiff_subset
    have hVB : V ⊆ B := hV.trans sdiff_subset
    have hUV := disjoint_of_subset_left hUA (disjoint_of_subset_right hVB hab)
    have hSU : Disjoint S U := by
      refine disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨?_,?_⟩,?_⟩
      · exact disjoint_of_subset_right hU disjoint_sdiff
      · exact disjoint_of_subset_left hQB (disjoint_of_subset_right hUA hab.symm)
      · exact disjoint_of_subset_left hFC (disjoint_of_subset_right hUA hac.symm)
    have hSV : Disjoint S V := by
      refine disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨?_,?_⟩,?_⟩
      · exact disjoint_of_subset_left hPA (disjoint_of_subset_right hVB hab)
      · exact disjoint_of_subset_right hV disjoint_sdiff
      · exact disjoint_of_subset_left hFC (disjoint_of_subset_right hVB hbc.symm)
    refine ⟨R,S,U ∪ V,hR,hS,?_,disjoint_union_right.mpr ⟨hSU,hSV⟩,hSR,?_,hfr,hsum,?_⟩
    · rw [card_union_of_disjoint hUV, hUc, hVc]
    · exact disjoint_union_left.mpr ⟨disjoint_of_subset_left (hU.trans sdiff_subset) sdiff_disjoint,
        disjoint_of_subset_left hVB (disjoint_of_subset_right hRA hab.symm)⟩
    · rw [sum_union hUV, flat_sum hUc (fun l hl => fa l (hUA hl)),
        flat_sum hVc (fun l hl => fb l (hVB hl))]
      simp only [Nat.cast_one, one_mul, if_neg (by decide : (2 : ℕ) ≠ 1)]
      ring

private lemma parameters (_hk : 3 ≤ k) (hr : 0 < r) (hrk : r < k) :
    ∃ i s h : ℕ, 1 ≤ i ∧ i + r ≤ k ∧ s ≤ r ∧ 2*i+s = k ∧
      ((h = 1 ∧ s < r) ∨ (h = 2 ∧ i + r < k ∧ s = r ∧ Odd k)) := by
  by_cases h : (k-r)%2 = 1
  · exact ⟨(k-r+1)/2,r-1,1,by omega,by omega,by omega,by omega,Or.inl ⟨rfl,by omega⟩⟩
  by_cases h' : k%2 = 0
  · exact ⟨(k-r+2)/2,r-2,1,by omega,by omega,by omega,by omega,Or.inl ⟨rfl,by omega⟩⟩
  exact ⟨(k-r)/2,r,2,by omega,by omega,by omega,by omega,
    Or.inr ⟨rfl,by omega,rfl,Nat.odd_iff.mpr (by omega)⟩⟩

private theorem inversions (hk : 3 ≤ k) (hr : 0 < r) (hrk : r < k) (hn : n = 2*k+r) :
    ∃ i h : ℕ, ∃ d : ℕ → ℚ, 1 ≤ i ∧ i ≤ k-r ∧ (h = 1 ∨ (h = 2 ∧ Odd k)) ∧
      d 0 = (i : ℚ)*n - (k : ℚ)^2 ∧
      (∀ j : ℕ, d (j+1) - d j = (-(h : ℚ)/k)^j *
        ((if h = 1 then -(i : ℚ) else (r : ℚ))*n/k)) ∧
      ∀ (j : ℕ) {v : Fin n → ℚ} {x z : ℚ}, IsCore k r v x z →
        ∃ w, ReflTransGen (Move k) v w ∧ IsCore k r w (d j*z/k) (-x/k) := by
  obtain ⟨i,s,h,hi,hik,hs,he,hh⟩ := parameters hk hr hrk
  let M : ℚ := (if h = 1 then -(i : ℚ) else r)*n/k
  let d : ℕ → ℚ := Nat.rec ((i : ℚ)*n - k^2) (fun j y => y + (-(h : ℚ)/k)^j * M)
  have hd0 : d 0 = (i : ℚ)*n - (k : ℚ)^2 := rfl
  have hd (j : ℕ) : d (j+1) - d j = (-(h : ℚ)/k)^j * M := by
    change d j + (-(h : ℚ)/k)^j * M - d j = _
    ring
  have hrec (j : ℕ) : d (j+2) - d (j+1) = (-(h : ℚ)/k)*(d (j+1) - d j) := by
    rw [hd (j+1), hd j, pow_succ]
    ring
  have hk0 : (k : ℚ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hnk : (n : ℚ) = 2*k+r := by exact_mod_cast hn
  have hhk : h ≤ k := by rcases hh with hh | hh <;> omega
  have hd1 : d 1 - d 0 + h * (d 0 / k) = (if h = 1 then -(k : ℚ) else r) := by
    have hi0 : d 1 - d 0 = (-(h : ℚ)/k)^0 * M := hd 0
    rw [hi0, pow_zero, one_mul, hd0]
    unfold M
    rcases hh with ⟨hh,_⟩ | ⟨hh,_,hs',_⟩
    · rw [hh, if_pos rfl, if_pos rfl, Nat.cast_one]
      field_simp
      ring
    · have hi' : 2*(i : ℚ) + r = k := by
        rw [hs'] at he
        exact_mod_cast he
      rw [hh, if_neg (by decide : (2 : ℕ) ≠ 1), if_neg (by decide : (2 : ℕ) ≠ 1), hnk]
      push_cast
      field_simp
      rw [← hi']
      ring
  refine ⟨i,h,d,hi,by omega,?_,hd0,hd,?_⟩
  · exact hh.imp (fun a => a.1) (fun a => ⟨a.1,a.2.2.2⟩)
  intro j v x z hv
  obtain ⟨R,S,T,hR,hS,hT,hST,hSR,hTR,fr,fs,ft⟩ :=
    prepare hik hs he (hh.imp id (fun a => ⟨a.1,a.2.1⟩)) hv
  obtain ⟨u,hu,fu,gu⟩ := avg v hS
  have fs' : ∀ l ∈ S, u l = d 0 * z / k := by
    intro l hl
    rw [fu l hl, fs, hd0, hnk]
  have ft' : ∑ l ∈ T, u l = (d 1 - d 0 + h * (d 0 / k)) * z := by
    rw [hd1, sum_congr rfl (g := v) (fun l hl => gu l (disjoint_left.mp hST.symm hl)), ft]
  obtain ⟨w,P,_,hw,hP,_,_,hPR,_,fr',fp,_⟩ :=
    exchange hk hhk hS hT hST hSR hTR d z hrec fs' ft' j
  have hsum : ∑ l, w l = 0 := by rw [sum_reach (by omega) hw, sum_move (by omega) hu, hv.1]
  have fc : ∀ l ∈ R, w l = -(k : ℚ) * (-x / k) := by
    intro l hl
    rw [fr' l hl, gu l (disjoint_left.mp hSR.symm hl), fr l hl]
    field_simp
  obtain ⟨t,ht,hcore⟩ := close_core hk hn hsum hP hR hPR fp fc
  exact ⟨t,.head hu (hw.tail ht),hcore⟩

/-- All rational rescalings of a pair of coordinates have a physical finish. -/
private def Done (n k r : ℕ) (x z : ℚ) : Prop :=
  ∀ c : ℚ, ∀ v : Fin n → ℚ, IsCore k r v (c*x) (c*z) → Mixable k v

private lemma Done.run (h : Done n k r x z) (hv : IsCore k r v x z) : Mixable k v :=
  h 1 v (by simpa only [one_mul] using hv)

private lemma Done.scale (c : ℚ) (hc : c ≠ 0) (x z : ℚ) (h : Done n k r (c*x) (c*z)) :
    Done n k r x z := by
  intro b v hv
  apply h (b/c) v
  rw [← mul_assoc, ← mul_assoc, div_mul_cancel₀ b hc]
  exact hv

private lemma Done.reflect (x z : ℚ) (h : Done n k r (r*z-x) z) : Done n k r x z := by
  intro c v hv
  apply h c v
  rw [show c*(r*z-x) = r*(c*z)-c*x by ring]
  exact hv.swap

private lemma integer_action (P : ℚ → ℚ → Prop) (r : ℕ)
    (hs : ∀ x z, P (r*z-x) z → P x z) (t : ℚ)
    (hu : ∀ x z, P (x+t*z) z → P x z) (m : ℤ) (x z : ℚ) :
    P (x+(m : ℚ)*t*z) z → P x z := by
  have pos : ∀ l : ℕ, ∀ y : ℚ, P (y+(l : ℚ)*t*z) z → P y z := by
    intro l
    induction l with
    | zero => simp
    | succ l ih =>
      intro y hy
      apply hu
      apply ih
      rw [show y+t*z+(l : ℚ)*t*z = y+((l+1 : ℕ) : ℚ)*t*z by push_cast; ring]
      exact hy
  intro h
  by_cases hm : 0 ≤ m
  · apply pos m.toNat
    rwa [show (m.toNat : ℚ) = m by exact_mod_cast Int.toNat_of_nonneg hm]
  · apply hs
    apply pos (-m).toNat
    apply hs
    rw [show ((-m).toNat : ℚ) = -(m : ℚ) by exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ -m),
      show (r : ℚ)*z - (r*z-x + -(m : ℚ)*t*z) = x+(m : ℚ)*t*z by ring]
    exact h

/-- Projective operations, written as implications in the order required for a
backward induction. The two involutions give a dilation, the reflection yields
integer translates, and conjugation by an involution gives an opposite shear. -/
private theorem controller (hk : 3 ≤ k) (hr : 0 < r) (hrk : r < k) (hn : n = 2*k+r) :
    ∃ i h : ℕ, ∃ d : ℕ → ℚ, 1 ≤ i ∧ i ≤ k-r ∧ (h = 1 ∨ (h = 2 ∧ Odd k)) ∧
      d 0 = (i : ℚ)*n - (k : ℚ)^2 ∧
      (∀ j : ℕ, d (j+1) - d j = (-(h : ℚ)/k)^j *
        ((if h = 1 then -(i : ℚ) else (r : ℚ))*n/k)) ∧
      (∀ x, Done n k r x 0) ∧
      (∀ x z, Done n k r (r*z-x) z → Done n k r x z) ∧
      (∀ j x z, Done n k r (d j*z) (-x) → Done n k r x z) ∧
      (∀ c : ℚ, c ≠ 0 → ∀ x z, Done n k r (c*x) (c*z) → Done n k r x z) ∧
      (∀ a b, d a ≠ 0 → d b ≠ 0 → ∀ x z, Done n k r (d b / d a * x) z → Done n k r x z) ∧
      (∀ a b, d a ≠ 0 → d b ≠ 0 → ∀ (m : ℤ) x z,
        Done n k r (x + (m : ℚ)*r*(d b / d a - 1)*z) z → Done n k r x z) ∧
      (∀ j, d j ≠ 0 → ∀ t : ℚ, (∀ x z, Done n k r (x + t*z) z → Done n k r x z) →
        ∀ x z, Done n k r x (z - t/d j*x) → Done n k r x z) := by
  obtain ⟨i,h,d,hi,hik,hh,hd0,hd,hJ⟩ := inversions hk hr hrk hn
  let P := Done n k r
  have hs : ∀ x z, P (r*z-x) z → P x z := Done.reflect
  have sc : ∀ c : ℚ, c ≠ 0 → ∀ x z, P (c*x) (c*z) → P x z := Done.scale
  have hj : ∀ j x z, P (d j*z) (-x) → P x z := by
    intro j x z H c v hv
    obtain ⟨w,hw,hw'⟩ := hJ j hv
    have hc : IsCore k r w (c/k*(d j*z)) (c/k*(-x)) := by
      rw [show c/k*(d j*z) = d j*(c*z)/k by ring,
        show c/k*(-x) = -(c*x)/k by ring]
      exact hw'
    obtain ⟨u,hu,hu'⟩ := H (c/k) w hc
    exact ⟨u, hw.trans hu, hu'⟩
  have hdil : ∀ a b, d a ≠ 0 → d b ≠ 0 → ∀ x z, P (d b / d a * x) z → P x z := by
    intro a b ha _ x z H
    apply hj a
    apply hj b
    apply sc (-1/d a) (by exact div_ne_zero (by norm_num) ha)
    rw [show -1/d a*(d b*(-x)) = d b / d a * x by ring,
      show -1/d a*(-(d a*z)) = z by field_simp]
    exact H
  refine ⟨i,h,d,hi,hik,hh,hd0,hd,?_,hs,hj,sc,hdil,?_,?_⟩
  · intro x c v hv
    rw [mul_zero] at hv
    exact finish hk hr hn hv
  · intro a b ha hb m x z H
    have hu : ∀ x z, P (x + r*(d b/d a-1)*z) z → P x z := by
      intro y w hy
      apply hs
      apply hdil b a hb ha
      apply hs
      apply hdil a b ha hb
      rw [show d b/d a*(r*w - d a/d b*(r*w-y)) = y + r*(d b/d a-1)*w by
        field_simp
        ring]
      exact hy
    apply integer_action P r hs _ hu m
    rwa [← mul_assoc (m : ℚ)]
  · intro j hne t hu x z H
    apply hj j
    apply hu
    apply hj j
    apply sc (-1/d j) (by exact div_ne_zero (by norm_num) hne)
    rw [show -1/d j*(d j*(-x)) = x by field_simp,
      show -1/d j*(-(d j*z+t*(-x))) = z - t/d j*x by field_simp; ring]
    exact H

end Core

namespace Core

/-- A geometric sequence of increments with ratio different from 0 and -1
always has two consecutive nonzero vertices within a distance of two. -/
private lemma neighboring (d : ℕ → ℚ) (u v : ℚ) (hu : u ≠ 0) (hu' : u ≠ -1) (hv : v ≠ 0)
    (hd : ∀ j : ℕ, d (j+1) - d j = u^j * v) (m : ℕ) :
    ∃ j : ℕ, m ≤ j ∧ j ≤ m+2 ∧ d j ≠ 0 ∧ d (j+1) ≠ 0 := by
  have step (j : ℕ) : d (j+1) ≠ d j :=
    sub_ne_zero.mp ((hd j).symm ▸ mul_ne_zero (pow_ne_zero j hu) hv)
  have jump (j : ℕ) : d (j+2) ≠ d j := by
    have he : d (j+2) - d j = (u+1)*(u^j*v) := by
      rw [← hd j]
      have h := hd (j+1)
      rw [pow_succ] at h
      have h' : d (j+2) - d (j+1) = u*(d (j+1) - d j) := by rw [hd j,h]; ring
      linarith only [h']
    apply sub_ne_zero.mp
    rw [he]
    exact mul_ne_zero (by intro h; exact hu' (by linarith))
      (mul_ne_zero (pow_ne_zero j hu) hv)
  by_cases h : d (m+1) = 0
  · exact ⟨m+2,by omega,le_rfl,fun t => step (m+1) (t.trans h.symm),
      fun t => jump (m+1) (t.trans h.symm)⟩
  by_cases hm : d m = 0
  · exact ⟨m+1,by omega,by omega,h,fun t => jump m (t.trans hm.symm)⟩
  exact ⟨m,le_rfl,by omega,hm,h⟩

/-- The translations preserving a predicate in both directions. -/
private def translations (P : ℚ → ℚ → Prop) : AddSubgroup ℚ where
  carrier := {t | ∀ (m : ℤ) (x z : ℚ), P (x + (m : ℚ)*t*z) z → P x z}
  zero_mem' := by
    intro m x z hx
    simpa using hx
  add_mem' := by
    intro a b ha hb m x z hx
    apply ha m
    apply hb m
    rw [show x + (m : ℚ)*a*z + m*b*z = x + m*(a+b)*z by ring]
    exact hx
  neg_mem' := by
    intro a ha m x z hx
    apply ha (-m)
    rw [show x + ((-m : ℤ) : ℚ)*a*z = x + m*(-a)*z by push_cast; ring]
    exact hx

private lemma int_scale {W : AddSubgroup ℚ} {t : ℚ} (ht : t ∈ W) (m : ℤ) :
    (m : ℚ)*t ∈ W := by simpa only [zsmul_eq_mul] using W.zsmul_mem ht m

/-- Bézout turns a cofinal supply of ratios with numerator a power of h
into all powers of k in the denominator. -/
private lemma denominators {W : AddSubgroup ℚ} {h k : ℕ} {b : ℚ}
    (hk : 3 ≤ k) (hh : h = 1 ∨ (h = 2 ∧ Odd k))
    (hs : ∀ m : ℕ, ∃ j : ℕ, m ≤ j ∧ j ≤ m+2 ∧ b * (-(h : ℚ)/k)^j ∈ W) (l : ℕ) :
    4*b/(k : ℚ)^l ∈ W := by
  have hk0 : (k : ℚ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hb : 4*b ∈ W := by
    obtain ⟨j,_,hj,hjW⟩ := hs 0
    have he : ∃ a : ℤ, a * (-(h : ℤ))^j = 4 := by
      have hj' : j ≤ 2 := by omega
      rcases hh with rfl | ⟨rfl,_⟩
      · exact ⟨4*((-1 : ℤ)^j),by interval_cases j <;> norm_num⟩
      · exact ⟨4/((-2 : ℤ)^j),by interval_cases j <;> norm_num⟩
    obtain ⟨a,ha⟩ := he
    have ha' : (a : ℚ) * (-(h : ℚ))^j = 4 := by exact_mod_cast ha
    have H := int_scale hjW (a*(k : ℤ)^j)
    have ht : ((a*(k : ℤ)^j : ℤ) : ℚ) * (b * (-(h : ℚ)/k)^j) = 4*b := by
      rw [div_pow]
      push_cast
      calc
        _ = ((a : ℚ)*(-(h : ℚ))^j)*b := by field_simp
        _ = _ := by rw [ha']
    rwa [ht] at H
  obtain ⟨j,hj,_,hjW⟩ := hs l
  have hcop : IsCoprime (k : ℤ) (-(h : ℤ)) := by
    apply IsCoprime.neg_right
    apply Nat.Coprime.isCoprime
    rcases hh with rfl | ⟨rfl,ho⟩
    · exact Nat.coprime_one_right k
    · exact ho.coprime_two_right
  have hip : IsCoprime ((k : ℤ)^j) ((-(h : ℤ))^j) := hcop.pow
  obtain ⟨a,c,he⟩ := hip
  have he' : (a : ℚ) * (k : ℚ)^j + c * (-(h : ℚ))^j = 1 := by exact_mod_cast he
  have HW : 4*b/(k : ℚ)^j ∈ W := by
    have H := W.add_mem (int_scale hb a) (int_scale hjW (4*c))
    have ht : (a : ℚ) * (4*b) + ((4*c : ℤ) : ℚ)*(b * (-(h : ℚ)/k)^j) = 4*b/(k : ℚ)^j := by
      rw [div_pow]
      push_cast
      calc
        _ = 4*b*((a : ℚ)*(k : ℚ)^j+c*(-(h : ℚ))^j)/(k : ℚ)^j := by field_simp
        _ = _ := by rw [he',mul_one]
    rwa [ht] at H
  have H := int_scale HW ((k : ℤ)^(j-l))
  have hpow : (k : ℚ)^j = (k : ℚ)^(j-l) * (k : ℚ)^l := by rw [← pow_add, Nat.sub_add_cancel hj]
  push_cast at H
  have heq : (k : ℚ)^(j-l)*(4*b/(k : ℚ)^j) = 4*b/(k : ℚ)^l := by
    rw [hpow]
    field_simp
  rwa [heq] at H

set_option maxHeartbeats 800000 in
/-- From the controller alone one obtains both elementary shears with every
denominator a power of k. The factor 4 permits skipping the first two pairs. -/
private lemma localize {k n r i h : ℕ} {d : ℕ → ℚ} (P : ℚ → ℚ → Prop)
    (hk : 3 ≤ k) (hr : 0 < r) (hn : n = 2*k+r) (hi : 1 ≤ i)
    (hh : h = 1 ∨ (h = 2 ∧ Odd k)) (hd0 : d 0 = (i : ℚ)*n - (k : ℚ)^2)
    (hd : ∀ j : ℕ, d (j+1) - d j = (-(h : ℚ)/k)^j *
        ((if h = 1 then -(i : ℚ) else (r : ℚ))*n/k))
    (hu : ∀ a b, d a ≠ 0 → d b ≠ 0 → ∀ (m : ℤ) x z,
        P (x + (m : ℚ)*r*(d b / d a - 1)*z) z → P x z)
    (hl : ∀ j, d j ≠ 0 → ∀ t : ℚ, (∀ x z, P (x + t*z) z → P x z) →
        ∀ x z, P x (z - t/d j*x) → P x z) :
    ∀ j : ℕ, ∀ m : ℤ,
      let t := (m : ℚ)*(4*r*(if h = 1 then -(i : ℚ) else (r : ℚ))*n)/(k : ℚ)^j
      (∀ x z, P (x+t*z) z → P x z) ∧ (∀ x z, P x (z+t*x) → P x z) := by
  let c : ℚ := if h = 1 then -(i : ℚ) else r
  let v : ℚ := c*n/k
  let u : ℚ := -(h : ℚ)/k
  let W := translations P
  have hk0 : (k : ℚ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hnn : (n : ℚ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hc : c ≠ 0 := by
    unfold c
    split_ifs
    · exact neg_ne_zero.mpr (by exact_mod_cast (show i ≠ 0 by omega))
    · exact_mod_cast hr.ne'
  have hv : v ≠ 0 := div_ne_zero (mul_ne_zero hc hnn) hk0
  have hhr : 0 < h ∧ h < k := by rcases hh with hh | hh <;> omega
  have hu0 : u ≠ 0 := div_ne_zero (neg_ne_zero.mpr (by exact_mod_cast hhr.1.ne')) hk0
  have hu1 : u ≠ -1 := by
    intro he
    have := (div_eq_iff hk0).mp he
    have hlt : (h : ℚ) < k := by exact_mod_cast hhr.2
    linarith
  have h1 : d 1 - d 0 = v := by
    have he : d 1 - d 0 = u^0*v := hd 0
    simpa only [pow_zero,one_mul] using he
  have hwit : ∃ a : ℕ, ∃ D : ℤ, d a ≠ 0 ∧ (D : ℚ) = k*d a := by
    by_cases h0 : d 0 = 0
    · have hd1 : d 1 = v := by rwa [h0, sub_zero] at h1
      refine ⟨1, (if h = 1 then -(i : ℤ) else r)*n,by rwa [hd1],?_⟩
      rw [hd1]
      unfold v c
      split_ifs <;> push_cast <;> field_simp
    · refine ⟨0,(k : ℤ)*(i*n-(k : ℤ)^2),h0,?_⟩
      rw [hd0]
      push_cast
      rfl
  obtain ⟨a,D,ha,hD⟩ := hwit
  have htr (b : ℕ) (hb : d b ≠ 0) : (r : ℚ)*(d b / d a - 1) ∈ W := by
    intro m x z H
    apply hu a b ha hb m
    rwa [mul_assoc (m : ℚ) (r : ℚ)]
  have hs (l : ℕ) : ∃ j : ℕ, l ≤ j ∧ j ≤ l+2 ∧ ((r : ℚ)*c*n) * u^j ∈ W := by
    obtain ⟨j,hj,hj',hj0,hj1⟩ := neighboring d u v hu0 hu1 hv hd l
    refine ⟨j,hj,hj',?_⟩
    have H := int_scale (W.sub_mem (htr (j+1) hj1) (htr j hj0)) D
    have he : (D : ℚ)*(r*(d (j+1) / d a - 1) - r*(d j / d a - 1)) =
        ((r : ℚ)*c*n) * u^j := by
      rw [hD, show (r : ℚ)*(d (j+1) / d a - 1) - r*(d j / d a - 1) =
        r*((d (j+1) - d j) / d a) by ring, hd j]
      unfold u c
      field_simp
    rwa [he] at H
  have upper (j : ℕ) (m : ℤ) : ∀ x z, P (x + (m : ℚ)*(4*r*c*n)/(k : ℚ)^j*z) z → P x z := by
    have H : 4*((r : ℚ)*c*n)/(k : ℚ)^j ∈ W := denominators hk hh hs j
    change ∀ (q : ℤ) (x z : ℚ), P (x + (q : ℚ)*(4*((r : ℚ)*c*n)/(k : ℚ)^j)*z) z → P x z at H
    intro x z ht
    apply H m
    rwa [show (m : ℚ)*(4*((r : ℚ)*c*n)/(k : ℚ)^j) = (m : ℚ)*(4*r*c*n)/(k : ℚ)^j by ring]
  intro j m
  refine ⟨upper j m,?_⟩
  intro x z H
  apply hl a ha _ (upper (j+1) (-m*D))
  have he : z - (((-m*D : ℤ) : ℚ)*(4*r*c*n)/(k : ℚ)^(j+1))/d a*x =
      z + (m : ℚ)*(4*r*c*n)/(k : ℚ)^j*x := by
    push_cast
    rw [hD, pow_succ]
    field_simp
    ring
  rw [he]
  exact H

end Core

namespace Separate

open Finset

variable {k n : ℕ}

private def sums (g : Fin n → ZMod k) (T : Finset (Fin n)) : Finset (ZMod k) :=
  T.powerset.image fun V => ∑ l ∈ V, g l

private lemma mem_sums (g : Fin n → ZMod k) {T : Finset (Fin n)} {x : ZMod k} :
    x ∈ sums g T ↔ ∃ V ⊆ T, ∑ l ∈ V, g l = x := by
  simp only [sums, mem_image, mem_powerset]

/-- In prime order, a nonzero translation cannot preserve a nonempty
proper subset. Thus each position contributes a new sum until saturation. -/
private lemma grow (hk : k.Prime) (g : Fin n → ZMod k) (T : Finset (Fin n))
    (hg : ∀ l ∈ T, g l ≠ 0) :
    T.card < (sums g T).card ∨ ∀ x, x ∈ sums g T := by
  have : Fact k.Prime := ⟨hk⟩
  induction T using Finset.induction_on with
  | empty => left; simp [sums]
  | @insert l T hl ih =>
    have hT : T ⊆ insert l T := subset_insert _ _
    have hs : sums g T ⊆ sums g (insert l T) := by
      intro x hx
      obtain ⟨V,hV,he⟩ := (mem_sums g).mp hx
      exact (mem_sums g).mpr ⟨V,hV.trans hT,he⟩
    rcases ih (fun i hi => hg i (hT hi)) with hsmall | hfull
    · by_cases hlt : (sums g T).card < (sums g (insert l T)).card
      · left
        rw [card_insert_of_notMem hl]
        omega
      right
      have he := eq_of_subset_of_card_le hs (le_of_not_gt hlt)
      have hstep (x : ZMod k) (hx : x ∈ sums g T) : g l + x ∈ sums g T := by
        obtain ⟨V,hV,rfl⟩ := (mem_sums g).mp hx
        rw [he]
        exact (mem_sums g).mpr ⟨insert l V, insert_subset_insert l hV,
          sum_insert (fun h => hl (hV h))⟩
      have hmul (m : ℕ) : (m : ZMod k) * g l ∈ sums g T := by
        induction m with
        | zero =>
          rw [Nat.cast_zero, zero_mul]
          exact (mem_sums g).mpr ⟨∅,empty_subset _,sum_empty⟩
        | succ m hm =>
          rw [Nat.cast_succ, add_mul, one_mul, add_comm]
          exact hstep _ hm
      intro x
      have hx := hmul (x / g l).val
      rw [ZMod.natCast_zmod_val, div_mul_cancel₀ _ (hg l (mem_insert_self _ _))] at hx
      exact hs hx
    · exact Or.inr (fun x => hs (hfull x))

theorem separate (hk : k.Prime) (f : Fin n → ℤ) (U : Finset (Fin n))
    (hu : k + 1 ≤ U.card) (hf : ∀ i ∈ U, ¬ (k : ℤ) ∣ f i)
    {i j : Fin n} (hi : i ∈ U) (hj : j ∈ U) (hij : i ≠ j) :
    ∃ P ⊆ U, i ∈ P ∧ j ∉ P ∧ (k : ℤ) ∣ ∑ l ∈ P, f l := by
  have : NeZero k := ⟨hk.ne_zero⟩
  let T := (U.erase j).erase i
  let g : Fin n → ZMod k := fun l => (f l : ZMod k)
  have hTU : T ⊆ U := (erase_subset _ _).trans (erase_subset _ _)
  have hc : k ≤ T.card + 1 := by
    have hi' := mem_erase.mpr ⟨hij,hi⟩
    unfold T
    rw [card_erase_of_mem hi',card_erase_of_mem hj]
    have := hk.two_le
    omega
  have hg (l) (hl : l ∈ T) : g l ≠ 0 :=
    fun he => hf l (hTU hl) ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp he)
  have hfull : ∀ x, x ∈ sums g T := by
    rcases grow hk g T hg with h | h
    · have he : sums g T = univ := eq_of_subset_of_card_le (subset_univ _) (by
        rw [card_univ,ZMod.card]
        omega)
      intro x
      rw [he]
      exact mem_univ _
    · exact h
  obtain ⟨V,hV,he⟩ := (mem_sums g).mp (hfull (-g i))
  have hiV : i ∉ V := fun h => (mem_erase.mp (hV h)).1 rfl
  have hjV : j ∉ V := fun h => (mem_erase.mp (mem_of_mem_erase (hV h))).1 rfl
  refine ⟨insert i V, insert_subset hi (hV.trans hTU), mem_insert_self _ _,
    by simp [hij.symm,hjV], ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sum]
  change ∑ l ∈ insert i V, g l = 0
  rw [sum_insert hiV, he, add_neg_cancel]

end Separate

open OMA.S_the_sharp_dimension_threshold_for_finite_k_ary_averaging_p_0027

/- Clear one zero-sum packet. The padding can include any current zeros,
even when they lie in a packet to be processed later. -/
open Finset in
private lemma clear_pack {k n : ℕ} (hk : 3 ≤ k) (E : Fin n → ℤ)
    (U : Finset (Fin n)) (su : ∑ i ∈ U, E i = 0)
    (hu : ∀ P ⊆ U, P.Nonempty → P.card ≤ k → (k : ℤ) ∣ ∑ i ∈ P, E i → ∑ i ∈ P, E i = 0)
    (v : Fin n → ℚ) (hz : k ≤ (univ.filter fun i => v i = 0).card)
    (he : ∀ i ∈ U, v i = (E i : ℚ)) :
    ∃ w, Relation.ReflTransGen (Move k) v w ∧ (∀ i ∈ U, w i = 0) ∧
      (∀ i ∉ U, w i = v i) ∧ k ≤ (univ.filter fun i => w i = 0).card := by
  induction U using Finset.strongInductionOn generalizing v with
  | _ U ih =>
    by_cases hne : U.Nonempty
    · have hex : ∃ P ⊆ U, P.Nonempty ∧ P.card ≤ k ∧ ∑ i ∈ P, E i = 0 := by
        by_cases hsmall : U.card ≤ k
        · exact ⟨U,Subset.rfl,hne,hsmall,su⟩
        obtain ⟨T,hT,hc⟩ := exists_subset_card_eq (s := U) (n := k) (by omega)
        by_contra h
        have hfree (S : Finset (Fin n)) (hs : S ⊆ T) (hneS : S.Nonempty) :
            ¬ (k : ℤ) ∣ ∑ i ∈ S, E i := by
          intro hd
          have hle := (card_le_card hs).trans hc.le
          exact h ⟨S,hs.trans hT,hneS,hle,hu S (hs.trans hT) hneS hle hd⟩
        exact (Dense.short hk E T hfree).ne hc
      obtain ⟨P,hP,hpn,hpc,hps⟩ := hex
      let Z := univ.filter fun i => v i = 0
      have hpad : k ≤ (P ∪ Z).card := hz.trans (card_le_card subset_union_right)
      obtain ⟨S,hPS,hSZ,hS⟩ := exists_subsuperset_card_eq
        (show P ⊆ P ∪ Z from subset_union_left) hpc hpad
      have hzero (i) (hi : i ∈ S) (hiP : i ∉ P) : v i = 0 :=
        (mem_filter.mp ((mem_union.mp (hSZ hi)).resolve_left hiP)).2
      have hs : ∑ i ∈ S, v i = 0 := by
        rw [← sum_subset hPS (fun i hi hiP => hzero i hi hiP),
          sum_congr rfl (g := fun i => (E i : ℚ)) (fun i hi => he i (hP hi))]
        exact_mod_cast hps
      let u := fun i => if i ∈ P then (0 : ℚ) else v i
      have hvu : Move k v u := by
        refine ⟨S,hS,?_⟩
        funext i
        rw [hs,zero_div]
        by_cases hiP : i ∈ P
        · simp [u,hiP,hPS hiP]
        by_cases hiS : i ∈ S
        · simp [u,hiP,hiS,hzero i hiS hiP]
        · simp [u,hiP,hiS]
      have hz' : k ≤ (univ.filter fun i => u i = 0).card := by
        refine hz.trans (card_le_card ?_)
        intro i hi
        exact mem_filter.mpr ⟨mem_univ _,by simp [u,(mem_filter.mp hi).2]⟩
      have he' : ∀ i ∈ U \ P, u i = (E i : ℚ) := by
        intro i hi
        obtain ⟨hi,hni⟩ := mem_sdiff.mp hi
        simp [u,hni,he i hi]
      have hlt : U \ P ⊂ U := by
        refine ⟨sdiff_subset,?_⟩
        obtain ⟨i,hi⟩ := hpn
        exact fun h => (mem_sdiff.mp (h (hP hi))).2 hi
      have su' : ∑ i ∈ U \ P, E i = 0 := by rw [sum_sdiff_eq_sub hP,su,hps,sub_zero]
      obtain ⟨w,hw,huw,how,hzw⟩ := ih _ hlt su' (fun Q hQ => hu Q (hQ.trans sdiff_subset)) u hz' he'
      refine ⟨w,.head hvu hw,?_,?_,hzw⟩
      · intro i hi
        by_cases hiP : i ∈ P
        · rw [how i (fun h => (mem_sdiff.mp h).2 hiP)]
          simp [u,hiP]
        exact huw i (mem_sdiff.mpr ⟨hi,hiP⟩)
      · intro i hi
        rw [how i (fun h => hi (mem_sdiff.mp h).1)]
        exact if_neg (fun h => hi (hP h))
    · exact ⟨v,.refl,fun i hi => (hne ⟨i,hi⟩).elim,fun _ _ => rfl,hz⟩

open Finset in
private lemma mixable_zero_packs {k n : ℕ} (hk : 3 ≤ k) (_hn : 2*k < n)
    (E : Fin n → ℤ) (hz : k ≤ (univ.filter fun i => E i = 0).card)
    (U V : Finset (Fin n)) (hd : Disjoint U V) (hc : ∀ i, E i ≠ 0 → i ∈ U ∪ V)
    (su : ∑ i ∈ U, E i = 0) (sv : ∑ i ∈ V, E i = 0)
    (hu : ∀ P ⊆ U, P.Nonempty → P.card ≤ k → (k : ℤ) ∣ ∑ i ∈ P, E i → ∑ i ∈ P, E i = 0)
    (hv : ∀ P ⊆ V, P.Nonempty → P.card ≤ k → (k : ℤ) ∣ ∑ i ∈ P, E i → ∑ i ∈ P, E i = 0) :
    Mixable k (fun i => (E i : ℚ)) := by
  have hz' : k ≤ (univ.filter fun i => (E i : ℚ) = 0).card := by simpa using hz
  obtain ⟨w,hw,hi,ho,hz''⟩ := clear_pack hk E U su hu (fun i => (E i : ℚ)) hz' (fun _ _ => rfl)
  obtain ⟨t,ht,hi',ho',_⟩ := clear_pack hk E V sv hv w hz''
    (fun i hj => ho i (disjoint_left.mp hd.symm hj))
  have hzero (i : Fin n) : t i = 0 := by
    by_cases hV : i ∈ V
    · exact hi' i hV
    rw [ho' i hV]
    by_cases hU : i ∈ U
    · exact hi i hU
    rw [ho i hU]
    have hE : E i = 0 := by
      by_contra h
      exact (mem_union.mp (hc i h)).elim hU hV
    rw [hE,Int.cast_zero]
  exact ⟨t,hw.trans ht,fun i j => (hzero i).trans (hzero j).symm⟩

/-! When n = 3k, divisibility of the total deviation sum supplies a
second packet. The only external prime that may need protection is 3. -/

open Finset in
set_option maxHeartbeats 800000 in
private lemma triple_sparse {k n : ℕ} (hk : 3 ≤ k) (hp : k.Prime)
    (hk3 : k ≠ 3) (hn : n = 3*k)
    (E : Fin n → ℤ) (hs : ∑ i, E i = 0) (hl : Legal k n E)
    (b : ℤ) (hb : k ≤ mult E b) (hub : mult E b < 2*k)
    (hz : ∀ P : Finset (Fin n), P.card ≤ k → (∀ i ∈ P, E i ≠ b) →
      (∀ p ∈ dangerPrimes k n, ∃ j ∉ P, ¬ (p:ℤ) ∣ E j - b) →
      (k:ℤ) ∣ ∑ i ∈ P, (E i - b) → ∑ i ∈ P, (E i - b) = 0) :
    Mixable k (fun i => (E i : ℚ)) := by
  have p3 : Nat.Prime 3 := by decide
  have h3 : 3 ∈ dangerPrimes k n := by
    have hd : 3 ∣ n := hn.symm ▸ dvd_mul_right _ _
    exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨p3,hd,by omega⟩,
      fun h => hk3 ((Nat.prime_dvd_prime_iff_eq p3 hp).mp h).symm⟩
  have only (p) (h : p ∈ dangerPrimes k n) : p = 3 := by
    obtain ⟨hf,hk'⟩ := mem_filter.mp h
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp hf
    rw [hn] at dv
    exact (Nat.prime_dvd_prime_iff_eq pr p3).mp ((pr.dvd_mul.mp dv).resolve_right hk')
  let f := fun i => E i - b
  let U := univ.filter fun i => E i ≠ b
  have hu : k+1 ≤ U.card := by
    have h : U = (univ.filter fun i => E i = b)ᶜ := by ext i; simp [U]
    rw [h,card_compl,Fintype.card_fin]
    unfold mult at hub
    omega
  have hfull : ∑ i ∈ U, f i = -(n:ℤ)*b := by
    have h : (∑ i ∈ U, f i) = ∑ i, f i := by
      apply sum_subset (subset_univ _)
      intro i _ hi
      simp [U] at hi
      simp [f,hi]
    rw [h]
    simp [f,sum_sub_distrib,hs]
  have all3 : (3:ℤ) ∣ ∑ i ∈ U, f i := by rw [hfull,hn]; exact ⟨-(k:ℤ)*b,by push_cast; ring⟩
  have allk : (k:ℤ) ∣ ∑ i ∈ U, f i := by rw [hfull,hn]; exact ⟨-3*b,by push_cast; ring⟩
  have ex : ∃ i ∈ U, ¬ (3:ℤ) ∣ f i := by
    obtain ⟨i,j,h⟩ := hl 3 h3
    by_contra! h₀
    have hh (l) : (3:ℤ) ∣ f l := by
      by_cases hlb : E l = b
      · simp [f,hlb]
      exact h₀ l (mem_filter.mpr ⟨mem_univ _,hlb⟩)
    apply h
    simpa [f] using dvd_sub (hh i) (hh j)
  obtain ⟨i,hi,hfi⟩ := ex
  obtain ⟨j,hj,hij,hfj⟩ : ∃ j ∈ U, i ≠ j ∧ ¬ (3:ℤ) ∣ f j := by
    by_contra! none
    have hd : (3:ℤ) ∣ ∑ j ∈ U.erase i, f j := dvd_sum fun j h =>
      none j (mem_of_mem_erase h) (ne_of_mem_erase h).symm
    apply hfi
    have := dvd_sub all3 hd
    rwa [← add_sum_erase _ _ hi,add_sub_cancel_right] at this
  have safe (T : Finset (Fin n)) (ht : T ⊆ U) (q : Fin n) (hq : q ∉ T)
      (hq' : ¬ (3:ℤ) ∣ f q) (c : T.card ≤ k) (dv : (k:ℤ) ∣ ∑ l ∈ T, f l) :
      ∑ l ∈ T, f l = 0 := by
    apply hz T c (fun l h => (mem_filter.mp (ht h)).2) _ dv
    intro p h
    rw [only p h]
    exact ⟨q,hq,hq'⟩
  have hfree (l) (hlU : l ∈ U) : ¬ (k:ℤ) ∣ f l := by
    intro hd
    have he : (∑ q ∈ ({l} : Finset (Fin n)), f q) = 0 := by
      have hL := singleton_subset_iff.mpr hlU
      by_cases h : i = l
      · exact safe _ hL j (by simp [← h,hij.symm]) hfj (by simp; omega) (by simpa)
      · exact safe _ hL i (by simpa) hfi (by simp; omega) (by simpa)
    exact (mem_filter.mp hlU).2 (sub_eq_zero.mp (by simpa [f] using he))
  obtain ⟨P,hP,hiP,hjP,hkd⟩ := Separate.separate hp f U hu hfree hi hj hij
  let Q := U \ P
  have hQ : Q ⊆ U := sdiff_subset
  have hiQ : i ∉ Q := fun h => (mem_sdiff.mp h).2 hiP
  have hqk : (k:ℤ) ∣ ∑ l ∈ Q, f l := by
    rw [show Q = U \ P by rfl,sum_sdiff_eq_sub hP]; exact dvd_sub allk hkd
  have sp := Rect.all_subsets hk f P (fun T ht => safe T (ht.trans hP) j
    (fun h => hjP (ht h)) hfj) P Subset.rfl hkd
  have sq := Rect.all_subsets hk f Q (fun T ht => safe T (ht.trans hQ) i
    (fun h => hiQ (ht h)) hfi) Q Subset.rfl hqk
  have hb0 : b = 0 := by
    have he : ∑ l ∈ Q, f l = (∑ l ∈ U, f l) - ∑ l ∈ P, f l := sum_sdiff_eq_sub hP
    rw [hfull,sp,sq,sub_zero] at he
    exact (mul_eq_zero.mp he.symm).resolve_left (by omega)
  have hf : f = E := by funext l; simp [f,hb0]
  rw [hb0] at hb
  rw [hf] at sp sq
  refine mixable_zero_packs hk (by omega) E hb P Q ?_ ?_ sp sq ?_ ?_
  · exact disjoint_left.mpr (fun _ h h' => (mem_sdiff.mp h').2 h)
  · intro l hl'
    have hu' : l ∈ U := mem_filter.mpr ⟨mem_univ _,by rwa [hb0]⟩
    by_cases h : l ∈ P
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hu',h⟩)
  · intro T ht _ c
    rw [← hf]; exact safe T (ht.trans hP) j (fun h => hjP (ht h)) hfj c
  · intro T ht _ c
    rw [← hf]; exact safe T (ht.trans hQ) i (fun h => hiQ (ht h)) hfi c

/- The centered three-block coordinates and the exchange scheme are from
@yuka30240's notes of 28 December, 19:46. -/

-- Inlined and adapted from the merged step by @Cameron-Lyons.
-- Step the-sharp-dimension-threshold-for-finite-k-ary-averaging-p-0027.R1.H1.R1.H1
-- Credit: @Cameron-Lyons
-- Proof of binary perfect mixability for non-power-of-2 n >= 5 (following Coviello Gonzalez
-- and Chrobak, arXiv:1806.08875, Section 5, adapted directly to primitive integer vectors).

namespace BinaryMix

open BigOperators
open OMA.S_the_sharp_dimension_threshold_for_finite_k_ary_averaging_p_0027
open OMA.R_the_sharp_dimension_threshold_for_finite_k_ary_averaging_p_0027_R1_H1_R1

/-! ### Part 1: Affine invariance and integer mixing operations -/

private lemma move_affine {n k : ℕ} (hk : k ≠ 0) (a b : ℚ) {x y : Fin n → ℚ}
    (h : Move k x y) :
    Move k (fun i => a * x i + b) (fun i => a * y i + b) := by
  obtain ⟨S, hS, rfl⟩ := h
  refine ⟨S, hS, ?_⟩
  funext i
  by_cases hi : i ∈ S
  · simp only [hi, ↓reduceIte]
    have hk' : (k : ℚ) ≠ 0 := by exact_mod_cast hk
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, hS, nsmul_eq_mul]
    field_simp
  · simp only [hi, ↓reduceIte]

private lemma reach_affine {n k : ℕ} (hk : k ≠ 0) (a b : ℚ) {x y : Fin n → ℚ}
    (h : Relation.ReflTransGen (Move k) x y) :
    Relation.ReflTransGen (Move k) (fun i => a * x i + b) (fun i => a * y i + b) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hm ih => exact Relation.ReflTransGen.tail ih (move_affine hk a b hm)

private lemma mixable_of_affine {n k : ℕ} (hk : k ≠ 0) (a b : ℚ) (x : Fin n → ℚ)
    (h : Mixable k (fun i => a * x i + b)) (ha : a ≠ 0) : Mixable k x := by
  obtain ⟨y, hxy, hy⟩ := h
  have hback := reach_affine hk a⁻¹ (-(a⁻¹ * b)) hxy
  have hx : (fun i => a⁻¹ * (a * x i + b) + -(a⁻¹ * b)) = x := by
    funext i; field_simp; ring
  rw [hx] at hback
  exact ⟨fun i => a⁻¹ * y i + -(a⁻¹ * b), hback, fun i j => by dsimp only; rw [hy i j]⟩

private def intMix {n : ℕ} (E : Fin n → ℤ) (a b : Fin n) : Fin n → ℤ :=
  fun i => if i = a ∨ i = b then (E a + E b) / 2 else E i

private def psi {n : ℕ} (E : Fin n → ℤ) : ℕ :=
  ∑ i : Fin n, (E i * E i).natAbs

private def mult {n : ℕ} (E : Fin n → ℤ) (v : ℤ) : ℕ :=
  (Finset.univ.filter fun i => E i = v).card

private def vals {n : ℕ} (E : Fin n → ℤ) : Finset ℤ :=
  Finset.univ.image E

private def PIncong (n : ℕ) (E : Fin n → ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ n → ∃ i j : Fin n, ¬ (p : ℤ) ∣ E i - E j

private def HasTwoNonSingletons {n : ℕ} (E : Fin n → ℤ) : Prop :=
  ∃ v₁ v₂ : ℤ, v₁ ≠ v₂ ∧ 2 ≤ mult E v₁ ∧ 2 ≤ mult E v₂

private def NonBlocking (n : ℕ) (E : Fin n → ℤ) : Prop :=
  ∀ a : ℤ, mult E a = n - 2 → ∃ i : Fin n, E i ≠ a ∧ Even (E i - a)

private lemma even_sub_iff (x y : ℤ) : Even (x - y) ↔ (Even x ↔ Even y) := by
  simp only [Int.even_iff]
  omega

private lemma even_add_of_even_sub {x y : ℤ} (h : Even (x - y)) : 2 ∣ (x + y) := by
  rw [Int.even_iff] at h
  omega

private lemma two_mul_mid {x y : ℤ} (h : Even (x - y)) : 2 * ((x + y) / 2) = x + y := by
  have hd := even_add_of_even_sub h
  omega

private lemma mid_ne_left {x y : ℤ} (hne : x ≠ y) (h : Even (x - y)) : (x + y) / 2 ≠ x := by
  have hm := two_mul_mid h; omega

private lemma mid_ne_right {x y : ℤ} (hne : x ≠ y) (h : Even (x - y)) : (x + y) / 2 ≠ y := by
  have hm := two_mul_mid h; omega

private lemma intMix_move {n : ℕ} (E : Fin n → ℤ) {a b : Fin n} (hab : a ≠ b)
    (hev : Even (E a - E b)) :
    Move 2 (fun i => (E i : ℚ)) (fun i => (intMix E a b i : ℚ)) := by
  refine ⟨{a, b}, Finset.card_pair hab, ?_⟩
  funext i
  simp only [intMix, Finset.mem_insert, Finset.mem_singleton]
  split_ifs with h
  · rw [Finset.sum_pair hab]
    have hm : (2 : ℤ) * ((E a + E b) / 2) = E a + E b := two_mul_mid hev
    have hq : (2 : ℚ) * (((E a + E b) / 2 : ℤ) : ℚ) = (E a : ℚ) + (E b : ℚ) := by
      exact_mod_cast hm
    linarith
  · rfl

private lemma intMix_sum {n : ℕ} (E : Fin n → ℤ) {a b : Fin n} (hab : a ≠ b)
    (hev : Even (E a - E b)) :
    ∑ i, intMix E a b i = ∑ i, E i := by
  have hm : 2 * ((E a + E b) / 2) = E a + E b := two_mul_mid hev
  let S : Finset (Fin n) := {a, b}
  rw [← Finset.sum_add_sum_compl S (f := intMix E a b), ← Finset.sum_add_sum_compl S (f := E)]
  have h1 : ∑ i ∈ S, intMix E a b i = ∑ i ∈ S, E i := by
    simp only [S, Finset.sum_pair hab, intMix, true_or, or_true, ↓reduceIte]
    omega
  have h2 : ∑ i ∈ Sᶜ, intMix E a b i = ∑ i ∈ Sᶜ, E i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [S, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    simp only [intMix, hi.1, hi.2, or_self, ↓reduceIte]
  rw [h1, h2]

private lemma intMix_psi_lt {n : ℕ} (E : Fin n → ℤ) {a b : Fin n} (hab : a ≠ b)
    (hne : E a ≠ E b) (hev : Even (E a - E b)) :
    psi (intMix E a b) < psi E := by
  have hm : 2 * ((E a + E b) / 2) = E a + E b := two_mul_mid hev
  let S : Finset (Fin n) := {a, b}
  unfold psi
  rw [← Finset.sum_add_sum_compl S, ← Finset.sum_add_sum_compl S (f := fun i => (E i * E i).natAbs)]
  have h2 : ∑ i ∈ Sᶜ, (intMix E a b i * intMix E a b i).natAbs =
      ∑ i ∈ Sᶜ, (E i * E i).natAbs := by
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [S, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    simp only [intMix, hi.1, hi.2, or_self, ↓reduceIte]
  rw [h2]
  suffices h1 : ∑ i ∈ S, (intMix E a b i * intMix E a b i).natAbs <
      ∑ i ∈ S, (E i * E i).natAbs by omega
  simp only [S, Finset.sum_pair hab, intMix, true_or, or_true, ↓reduceIte]
  set m : ℤ := (E a + E b) / 2
  suffices hlt : (m * m + m * m : ℤ) < E a * E a + E b * E b by
    have hcast : (((m * m).natAbs + (m * m).natAbs : ℕ) : ℤ) <
        (((E a * E a).natAbs + (E b * E b).natAbs : ℕ) : ℤ) := by
      push_cast
      rw [abs_of_nonneg (mul_self_nonneg m), abs_of_nonneg (mul_self_nonneg (E a)),
        abs_of_nonneg (mul_self_nonneg (E b))]
      exact hlt
    exact_mod_cast hcast
  have hdiff : E a - E b ≠ 0 := sub_ne_zero.mpr hne
  have hpos : (0 : ℤ) < (E a - E b) * (E a - E b) := mul_self_pos.mpr hdiff
  have h4m : 4 * (m * m) = (E a + E b) * (E a + E b) := by
    rw [show 4 * (m * m) = (2 * m) * (2 * m) by ring, hm]
  linarith

private lemma mixable_of_intMix {n : ℕ} {E : Fin n → ℤ} {a b : Fin n} (hab : a ≠ b)
    (hev : Even (E a - E b)) (h : Mixable 2 (fun i => (intMix E a b i : ℚ))) :
    Mixable 2 (fun i => (E i : ℚ)) := by
  obtain ⟨y, hy, hconst⟩ := h
  exact ⟨y, Relation.ReflTransGen.head (intMix_move E hab hev) hy, hconst⟩

/-! ### Part 2: Multiplicity and sorted value-profile helpers -/

private lemma mult_pos_iff {n : ℕ} (E : Fin n → ℤ) (v : ℤ) :
    0 < mult E v ↔ v ∈ vals E := by
  simp only [mult, vals, Finset.card_pos, Finset.filter_nonempty_iff, Finset.mem_image,
    Finset.mem_univ, true_and]

private lemma exists_eq_of_mult_pos {n : ℕ} {E : Fin n → ℤ} {v : ℤ} (h : 0 < mult E v) :
    ∃ i : Fin n, E i = v := by
  have := (mult_pos_iff E v).mp h
  simpa [vals] using this

private lemma exists_ne_of_two_le_mult {n : ℕ} {E : Fin n → ℤ} {v : ℤ}
    (h : 2 ≤ mult E v) (a : Fin n) : ∃ b : Fin n, b ≠ a ∧ E b = v := by
  let S := Finset.univ.filter (fun i : Fin n => E i = v)
  have hcard : 1 ≤ (S.erase a).card := by
    have := Finset.card_erase_le (s := S) (a := a)
    by_cases ha : a ∈ S
    · rw [Finset.card_erase_of_mem ha]; exact Nat.le_sub_of_add_le (by simpa [S, mult] using h)
    · rw [Finset.erase_eq_of_notMem ha]; exact le_trans (by omega) h
  obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < (S.erase a).card)
  rw [Finset.mem_erase, Finset.mem_filter] at hb
  exact ⟨b, hb.1, hb.2.2⟩

private lemma exists_two_indices_of_two_le_mult {n : ℕ} {E : Fin n → ℤ} {v : ℤ}
    (h : 2 ≤ mult E v) : ∃ a b : Fin n, a ≠ b ∧ E a = v ∧ E b = v := by
  obtain ⟨a, ha⟩ := exists_eq_of_mult_pos (by omega : 0 < mult E v)
  obtain ⟨b, hba, hb⟩ := exists_ne_of_two_le_mult h a
  exact ⟨a, b, hba.symm, ha, hb⟩

private lemma mult_intMix_left {n : ℕ} (E : Fin n → ℤ) {a b : Fin n}
    (hab : a ≠ b) (hne : E a ≠ E b) (hev : Even (E a - E b)) :
    mult (intMix E a b) (E a) = mult E (E a) - 1 := by
  have hmid := mid_ne_left hne hev
  have heq : (Finset.univ.filter fun i => intMix E a b i = E a) =
      (Finset.univ.filter fun i => E i = E a).erase a := by
    ext i
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
    dsimp only [intMix]
    by_cases hia : i = a
    · subst hia; simp [hmid]
    · by_cases hib : i = b
      · subst hib; simp [hmid, hne.symm]
      · simp [hia, hib]
  unfold mult
  rw [heq, Finset.card_erase_of_mem (by simp)]

private lemma mult_intMix_right {n : ℕ} (E : Fin n → ℤ) {a b : Fin n}
    (hab : a ≠ b) (hne : E a ≠ E b) (hev : Even (E a - E b)) :
    mult (intMix E a b) (E b) = mult E (E b) - 1 := by
  have hmid := mid_ne_right hne hev
  have heq : (Finset.univ.filter fun i => intMix E a b i = E b) =
      (Finset.univ.filter fun i => E i = E b).erase b := by
    ext i
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
    dsimp only [intMix]
    by_cases hia : i = a
    · subst hia; simp [hmid, hne]
    · by_cases hib : i = b
      · subst hib; simp [hmid]
      · simp [hia, hib]
  unfold mult
  rw [heq, Finset.card_erase_of_mem (by simp)]

private lemma mult_intMix_mid {n : ℕ} (E : Fin n → ℤ) {a b : Fin n}
    (hab : a ≠ b) (hne : E a ≠ E b) (hev : Even (E a - E b)) :
    mult (intMix E a b) ((E a + E b) / 2) = mult E ((E a + E b) / 2) + 2 := by
  have hml := mid_ne_left hne hev
  have hmr := mid_ne_right hne hev
  set e := (E a + E b) / 2
  have heq : (Finset.univ.filter fun i => intMix E a b i = e) =
      insert a (insert b (Finset.univ.filter fun i => E i = e)) := by
    ext i
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
    dsimp only [intMix]
    by_cases hia : i = a
    · subst hia; simp [e]
    · by_cases hib : i = b
      · subst hib; simp [e]
      · simp [hia, hib]
  have ha_not : a ∉ insert b (Finset.univ.filter fun i => E i = e) := by
    simp [hab, Ne.symm hml]
  have hb_not : b ∉ (Finset.univ.filter fun i => E i = e) := by
    simp [Ne.symm hmr]
  unfold mult
  rw [heq, Finset.card_insert_of_notMem ha_not, Finset.card_insert_of_notMem hb_not]

private lemma mult_intMix_other {n : ℕ} (E : Fin n → ℤ) {a b : Fin n}
    {w : ℤ} (hwa : w ≠ E a) (hwb : w ≠ E b) (hwm : w ≠ (E a + E b) / 2) :
    mult (intMix E a b) w = mult E w := by
  unfold mult
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  dsimp only [intMix]
  by_cases hia : i = a
  · subst hia; simp [Ne.symm hwm, Ne.symm hwa]
  · by_cases hib : i = b
    · subst hib; simp [Ne.symm hwm, Ne.symm hwb]
    · simp [hia, hib]

private lemma sum_mult_eq_card {n : ℕ} (E : Fin n → ℤ) :
    ∑ v ∈ vals E, mult E v = n := by
  have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin n)))
    (t := vals E) (f := E) (fun i _ => Finset.mem_image_of_mem E (Finset.mem_univ i))
  simpa [mult] using h.symm

private lemma sum_eq_sum_mult {n : ℕ} (E : Fin n → ℤ) :
    ∑ i : Fin n, E i = ∑ v ∈ vals E, (mult E v : ℤ) * v := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := E) (t := vals E)
    (fun i _ => Finset.mem_image_of_mem E (Finset.mem_univ i))]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_congr rfl (fun i hi => (Finset.mem_filter.mp hi).2), Finset.sum_const,
    nsmul_eq_mul]
  rfl

private lemma vals_intMix_subset {n : ℕ} (E : Fin n → ℤ) (a b : Fin n) :
    vals (intMix E a b) ⊆ insert ((E a + E b) / 2) (vals E) := by
  intro w hw
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw
  simp only [intMix, Finset.mem_insert]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr (Finset.mem_image_of_mem E (Finset.mem_univ i))

private lemma card_vals_intMix_le_two_of {n : ℕ} (E : Fin n → ℤ) {a b : Fin n}
    {x y : ℤ} (hsub : ∀ w, 0 < mult (intMix E a b) w → w = x ∨ w = y) :
    (vals (intMix E a b)).card ≤ 2 := by
  have h : vals (intMix E a b) ⊆ {x, y} := by
    intro w hw
    rcases hsub w ((mult_pos_iff _ w).mpr hw) with rfl | rfl <;> simp
  exact (Finset.card_le_card h).trans Finset.card_le_two

private lemma mult_le_of_sum_sub {n : ℕ} (E : Fin n → ℤ) (v : ℤ) :
    mult E v ≤ n := by
  have h := Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i => E i = v)
  simpa [mult] using h

private lemma sorted_vals {n : ℕ} (E : Fin n → ℤ) :
    ∃ L : List ℤ, L.Nodup ∧ L.length = (vals E).card ∧
      (∀ v, v ∈ L ↔ v ∈ vals E) ∧
      L.Pairwise (fun u v => mult E v ≤ mult E u) ∧
      (L.map (mult E)).sum = n := by
  let L := (vals E).toList.mergeSort (fun u v => decide (mult E v ≤ mult E u))
  have hperm : L.Perm (vals E).toList := List.mergeSort_perm _ _
  have hnodup : L.Nodup := hperm.nodup_iff.mpr (Finset.nodup_toList _)
  have hlen : L.length = (vals E).card := by
    rw [hperm.length_eq, Finset.length_toList]
  have hmem : ∀ v, v ∈ L ↔ v ∈ vals E := fun v => by
    rw [hperm.mem_iff, Finset.mem_toList]
  have hpair : L.Pairwise (fun u v => mult E v ≤ mult E u) := by
    have hs := List.pairwise_mergeSort (le := fun u v => decide (mult E v ≤ mult E u))
      (by intro a b c hab hbc; simp only [decide_eq_true_eq] at hab hbc ⊢; omega)
      (by intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)
      (vals E).toList
    exact hs.imp fun h => of_decide_eq_true h
  have hsum : (L.map (mult E)).sum = n := by
    rw [(hperm.map (mult E)).sum_eq, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
    exact sum_mult_eq_card E
  exact ⟨L, hnodup, hlen, hmem, hpair, hsum⟩

/-! ### Part 3: Base mixability lemmas (paired zero and at most 2 distinct values) -/

private lemma mixable_of_paired_zero {n : ℕ} (E : Fin n → ℤ) (a : ℤ)
    (S₁ S₂ : Finset (Fin n)) (hdis : Disjoint S₁ S₂) (hcard : S₁.card = S₂.card)
    (h1 : ∀ i ∈ S₁, E i = a) (h2 : ∀ i ∈ S₂, E i = -a)
    (hout : ∀ i, i ∉ S₁ → i ∉ S₂ → E i = 0) :
    Mixable 2 (fun i => (E i : ℚ)) := by
  let A : Fin 2 → Finset (Fin n) := fun r => if r = 0 then S₁ else S₂
  let c : Fin 2 → ℚ := fun r => if r = 0 then (a : ℚ) else -(a : ℚ)
  have hAc : ∀ r, (A r).card = S₁.card := fun r => by fin_cases r <;> simp [A, hcard]
  have hAd : ∀ r s, r ≠ s → Disjoint (A r) (A s) := fun r s hrs => by
    fin_cases r <;> fin_cases s
    · exact absurd rfl hrs
    · simpa [A] using hdis
    · simpa [A] using hdis.symm
    · exact absurd rfl hrs
  have hAy : ∀ r, ∀ i ∈ A r, (E i : ℚ) = c r := fun r i hi => by
    fin_cases r
    · simp only [A, c] at hi ⊢; exact_mod_cast h1 i hi
    · simp only [A, c] at hi ⊢
      have := h2 i hi; push_cast [this]; rfl
  obtain ⟨z, hz, hzin, hzout⟩ := tuple_mix S₁.card A (fun i => (E i : ℚ)) c hAc hAd hAy
  have hsumc : (∑ r : Fin 2, c r) / (2 : ℕ) = 0 := by
    rw [Fin.sum_univ_two]; simp [c]
  refine ⟨z, hz, fun i j => ?_⟩
  have hzero : ∀ l : Fin n, z l = 0 := fun l => by
    by_cases hl : l ∈ Finset.univ.biUnion A
    · rw [hzin l hl, hsumc]
    · rw [hzout l hl]
      have hl1 : l ∉ S₁ := fun h => hl (Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _, by simpa [A] using h⟩)
      have hl2 : l ∉ S₂ := fun h => hl (Finset.mem_biUnion.mpr ⟨1, Finset.mem_univ _, by simpa [A] using h⟩)
      exact_mod_cast hout l hl1 hl2
  rw [hzero i, hzero j]

private lemma mix_blocks_zero_aux {n τ : ℕ} (a₁ a₂ : ℕ) (c₁ c₂ : ℚ)
    (hcard : a₁ + a₂ = 2 ^ τ) (hsum : (a₁ : ℚ) * c₁ + (a₂ : ℚ) * c₂ = 0) :
    ∀ (r : ℕ) (T : Finset (Fin n)) (x : Fin n → ℚ),
      (T.filter fun i => x i = c₁).card = r * a₁ →
      (T.filter fun i => x i = c₂).card = r * a₂ →
      (∀ i ∈ T, x i = c₁ ∨ x i = c₂) →
      c₁ ≠ c₂ →
      ∃ y, Relation.ReflTransGen (Move 2) x y ∧ (∀ i ∈ T, y i = 0) ∧ (∀ i, i ∉ T → y i = x i) := by
  intro r
  induction r with
  | zero =>
    intro T x h1 h2 hT hc
    have hTempty : T = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro i hi
      rcases hT i hi with h | h
      · have hpos : 0 < (T.filter fun j => x j = c₁).card :=
          Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, h⟩⟩
        omega
      · have hpos : 0 < (T.filter fun j => x j = c₂).card :=
          Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, h⟩⟩
        omega
    subst hTempty
    exact ⟨x, Relation.ReflTransGen.refl, fun _ h => absurd h (Finset.notMem_empty _), fun _ _ => rfl⟩
  | succ r ih =>
    intro T x h1 h2 hT hc
    let T₁ := T.filter fun i => x i = c₁
    let T₂ := T.filter fun i => x i = c₂
    have hdis12 : Disjoint T₁ T₂ := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      exact hc ((Finset.mem_filter.mp hi1).2.symm.trans (Finset.mem_filter.mp hi2).2)
    obtain ⟨A₁, hA₁sub, hA₁card⟩ := Finset.exists_subset_card_eq (s := T₁) (n := a₁)
      (by rw [show T₁.card = (r + 1) * a₁ from h1, Nat.succ_mul]; omega)
    obtain ⟨A₂, hA₂sub, hA₂card⟩ := Finset.exists_subset_card_eq (s := T₂) (n := a₂)
      (by rw [show T₂.card = (r + 1) * a₂ from h2, Nat.succ_mul]; omega)
    have hdisA : Disjoint A₁ A₂ :=
      Finset.disjoint_of_subset_left hA₁sub (Finset.disjoint_of_subset_right hA₂sub hdis12)
    let B := A₁ ∪ A₂
    have hBsub : B ⊆ T := Finset.union_subset
      (hA₁sub.trans (Finset.filter_subset _ _)) (hA₂sub.trans (Finset.filter_subset _ _))
    have hBcard : B.card = 2 ^ τ := by
      rw [Finset.card_union_of_disjoint hdisA, hA₁card, hA₂card, hcard]
    have hBsum : ∑ i ∈ B, x i = 0 := by
      rw [Finset.sum_union hdisA]
      have hs1 : ∑ i ∈ A₁, x i = (a₁ : ℚ) * c₁ := by
        rw [Finset.sum_congr rfl (fun i hi => (Finset.mem_filter.mp (hA₁sub hi)).2),
          Finset.sum_const, hA₁card, nsmul_eq_mul]
      have hs2 : ∑ i ∈ A₂, x i = (a₂ : ℚ) * c₂ := by
        rw [Finset.sum_congr rfl (fun i hi => (Finset.mem_filter.mp (hA₂sub hi)).2),
          Finset.sum_const, hA₂card, nsmul_eq_mul]
      rw [hs1, hs2, hsum]
    obtain ⟨x₁, hx₁, hx₁in, hx₁out⟩ := block_mix (by omega : 0 < 2) τ B x hBcard
    have hx₁zero : ∀ i ∈ B, x₁ i = 0 := fun i hi => by rw [hx₁in i hi, hBsum, zero_div]
    have hf1 : ((T \ B).filter fun i => x₁ i = c₁) = T₁ \ A₁ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_sdiff, T₁, B, Finset.mem_union, not_or]
      constructor
      · rintro ⟨⟨hiT, hiA1, hiA2⟩, hxi⟩
        rw [hx₁out i (by simp [B, hiA1, hiA2])] at hxi
        exact ⟨⟨hiT, hxi⟩, hiA1⟩
      · rintro ⟨⟨hiT, hxi⟩, hiA1⟩
        have hiA2 : i ∉ A₂ := fun h => Finset.disjoint_left.mp hdis12
          (Finset.mem_filter.mpr ⟨hiT, hxi⟩) (hA₂sub h)
        refine ⟨⟨hiT, hiA1, hiA2⟩, ?_⟩
        rw [hx₁out i (by simp [B, hiA1, hiA2]), hxi]
    have hf2 : ((T \ B).filter fun i => x₁ i = c₂) = T₂ \ A₂ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_sdiff, T₂, B, Finset.mem_union, not_or]
      constructor
      · rintro ⟨⟨hiT, hiA1, hiA2⟩, hxi⟩
        rw [hx₁out i (by simp [B, hiA1, hiA2])] at hxi
        exact ⟨⟨hiT, hxi⟩, hiA2⟩
      · rintro ⟨⟨hiT, hxi⟩, hiA2⟩
        have hiA1 : i ∉ A₁ := fun h => Finset.disjoint_left.mp hdis12
          (hA₁sub h) (Finset.mem_filter.mpr ⟨hiT, hxi⟩)
        refine ⟨⟨hiT, hiA1, hiA2⟩, ?_⟩
        rw [hx₁out i (by simp [B, hiA1, hiA2]), hxi]
    have hc1 : ((T \ B).filter fun i => x₁ i = c₁).card = r * a₁ := by
      rw [hf1, Finset.card_sdiff_of_subset hA₁sub, hA₁card]
      have : T₁.card = (r + 1) * a₁ := h1
      rw [this, Nat.succ_mul]; omega
    have hc2 : ((T \ B).filter fun i => x₁ i = c₂).card = r * a₂ := by
      rw [hf2, Finset.card_sdiff_of_subset hA₂sub, hA₂card]
      have : T₂.card = (r + 1) * a₂ := h2
      rw [this, Nat.succ_mul]; omega
    have hTB : ∀ i ∈ T \ B, x₁ i = c₁ ∨ x₁ i = c₂ := fun i hi => by
      rw [hx₁out i (Finset.mem_sdiff.mp hi).2]
      exact hT i (Finset.mem_sdiff.mp hi).1
    obtain ⟨y, hy, hyin, hyout⟩ := ih (T \ B) x₁ hc1 hc2 hTB hc
    refine ⟨y, hx₁.trans hy, ?_, ?_⟩
    · intro i hi
      by_cases hiB : i ∈ B
      · rw [hyout i (fun h => (Finset.mem_sdiff.mp h).2 hiB), hx₁zero i hiB]
      · exact hyin i (Finset.mem_sdiff.mpr ⟨hi, hiB⟩)
    · intro i hi
      rw [hyout i (fun h => hi (Finset.sdiff_subset h)), hx₁out i (fun h => hi (hBsub h))]

/-- Lemma 10 + Lemma 9: if `E` has sum `0`, is `p̄`-incongruent, and takes at most `2` distinct
values, then `E` is `2`-mixable. -/
private lemma mixable_of_card_vals_le_two {n : ℕ} (hn : 0 < n) (E : Fin n → ℤ)
    (hsum : ∑ i, E i = 0) (hpinc : PIncong n E) (hcard : (vals E).card ≤ 2) :
    Mixable 2 (fun i => (E i : ℚ)) := by
  by_cases h1 : (vals E).card ≤ 1
  · refine ⟨fun i => (E i : ℚ), Relation.ReflTransGen.refl, fun i j => ?_⟩
    have hi : E i ∈ vals E := Finset.mem_image_of_mem E (Finset.mem_univ i)
    have hj : E j ∈ vals E := Finset.mem_image_of_mem E (Finset.mem_univ j)
    have heq := Finset.card_le_one.mp h1 (E i) hi (E j) hj
    dsimp only
    exact_mod_cast heq
  · have h2 : (vals E).card = 2 := by omega
    obtain ⟨c₁, c₂, hcne, hvals⟩ := Finset.card_eq_two.mp h2
    have hmem : ∀ i : Fin n, E i = c₁ ∨ E i = c₂ := fun i => by
      have : E i ∈ vals E := Finset.mem_image_of_mem E (Finset.mem_univ i)
      rw [hvals, Finset.mem_insert, Finset.mem_singleton] at this
      exact this
    let f₁ := mult E c₁
    let f₂ := mult E c₂
    have hfsum : f₁ + f₂ = n := by
      have h := sum_mult_eq_card E
      rw [hvals, Finset.sum_pair hcne] at h
      exact h
    have hEsum : (f₁ : ℤ) * c₁ + (f₂ : ℤ) * c₂ = 0 := by
      have h := sum_eq_sum_mult E
      rw [hsum, hvals, Finset.sum_pair hcne] at h
      exact h.symm
    let τ := n.factorization 2
    let σ := n / 2 ^ τ
    have hpow_dvd : 2 ^ τ ∣ n := Nat.ordProj_dvd n 2
    have hn_eq : σ * 2 ^ τ = n := Nat.div_mul_cancel hpow_dvd
    have hσ_pos : 0 < σ := Nat.div_pos (Nat.le_of_dvd hn hpow_dvd) (by positivity)
    have hσ_dvd_n : σ ∣ n := ⟨2 ^ τ, hn_eq.symm⟩
    have hσ_odd : ¬ 2 ∣ σ := by
      intro h2σ
      obtain ⟨k, hk⟩ := h2σ
      have hdiv : 2 ^ (τ + 1) ∣ n := ⟨k, by rw [← hn_eq, hk, pow_succ]; ring⟩
      have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hn.ne').mp hdiv
      omega
    have hcop : Nat.Coprime σ (c₁ - c₂).natAbs := by
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hg
      obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hg
      have hpσ : p ∣ σ := hpdvd.trans (Nat.gcd_dvd_left _ _)
      have hpc : p ∣ (c₁ - c₂).natAbs := hpdvd.trans (Nat.gcd_dvd_right _ _)
      have hp2 : p ≠ 2 := fun h => hσ_odd (h ▸ hpσ)
      have hpn : p ∣ n := hpσ.trans hσ_dvd_n
      obtain ⟨i, j, hij⟩ := hpinc p hp hp2 hpn
      have hpz : (p : ℤ) ∣ c₁ - c₂ := Int.natCast_dvd.mpr hpc
      apply hij
      rcases hmem i with hi | hi <;> rcases hmem j with hj | hj <;> rw [hi, hj]
      · simp
      · exact hpz
      · simpa [neg_sub] using hpz.neg_right
      · simp
    have hσ_dvd_prod : σ ∣ f₁ * (c₁ - c₂).natAbs := by
      have hzeq : (f₁ : ℤ) * (c₁ - c₂) = -(n : ℤ) * c₂ := by
        have hfn : (f₁ : ℤ) + (f₂ : ℤ) = (n : ℤ) := by exact_mod_cast hfsum
        linear_combination hEsum - c₂ * hfn
      have hzdvd : (σ : ℤ) ∣ (f₁ : ℤ) * (c₁ - c₂) := by
        rw [hzeq]
        obtain ⟨k, hk⟩ := hσ_dvd_n
        refine ⟨-(k : ℤ) * c₂, ?_⟩
        push_cast [hk]; ring
      have hnat : σ ∣ ((f₁ : ℤ) * (c₁ - c₂)).natAbs := Int.natCast_dvd.mp hzdvd
      simpa [Int.natAbs_mul] using hnat
    have hσ_dvd_f₁ : σ ∣ f₁ := hcop.dvd_of_dvd_mul_right hσ_dvd_prod
    have hσ_dvd_f₂ : σ ∣ f₂ := by
      have : f₂ = n - f₁ := by omega
      rw [this]
      exact Nat.dvd_sub hσ_dvd_n hσ_dvd_f₁
    obtain ⟨a₁, ha₁⟩ := hσ_dvd_f₁
    obtain ⟨a₂, ha₂⟩ := hσ_dvd_f₂
    have ha_sum : a₁ + a₂ = 2 ^ τ := by
      have : σ * (a₁ + a₂) = σ * 2 ^ τ := by rw [mul_add, ← ha₁, ← ha₂, hfsum, hn_eq]
      exact Nat.eq_of_mul_eq_mul_left hσ_pos this
    have ha_zsum : (a₁ : ℚ) * (c₁ : ℚ) + (a₂ : ℚ) * (c₂ : ℚ) = 0 := by
      have hσq : (σ : ℚ) ≠ 0 := by exact_mod_cast hσ_pos.ne'
      have hq : (σ : ℚ) * ((a₁ : ℚ) * (c₁ : ℚ) + (a₂ : ℚ) * (c₂ : ℚ)) = 0 := by
        have : ((f₁ : ℤ) * c₁ + (f₂ : ℤ) * c₂ : ℚ) = 0 := by exact_mod_cast hEsum
        rw [ha₁, ha₂] at this
        push_cast at this
        linarith
      exact (mul_eq_zero.mp hq).resolve_left hσq
    have hfilt1 : (Finset.univ.filter fun i : Fin n => (E i : ℚ) = (c₁ : ℚ)).card = σ * a₁ := by
      have : (Finset.univ.filter fun i : Fin n => (E i : ℚ) = (c₁ : ℚ)) =
          (Finset.univ.filter fun i : Fin n => E i = c₁) := by
        ext i; simp [Int.cast_inj]
      rw [this]; exact ha₁
    have hfilt2 : (Finset.univ.filter fun i : Fin n => (E i : ℚ) = (c₂ : ℚ)).card = σ * a₂ := by
      have : (Finset.univ.filter fun i : Fin n => (E i : ℚ) = (c₂ : ℚ)) =
          (Finset.univ.filter fun i : Fin n => E i = c₂) := by
        ext i; simp [Int.cast_inj]
      rw [this]; exact ha₂
    obtain ⟨y, hy, hy0, _⟩ := mix_blocks_zero_aux a₁ a₂ (c₁ : ℚ) (c₂ : ℚ) ha_sum ha_zsum
      σ Finset.univ (fun i => (E i : ℚ)) hfilt1 hfilt2
      (fun i _ => by rcases hmem i with h | h <;> simp [h]) (by exact_mod_cast hcne)
    exact ⟨y, hy, fun i j => by rw [hy0 i (Finset.mem_univ _), hy0 j (Finset.mem_univ _)]⟩

/-! ### Part 4: Lemma 12 (p-safety, uniqueness of blocked pairs, non-singletons, counting) -/

private lemma blocked_endpoints_not_cong {n p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hpn : p ∣ n)
    {E : Fin n → ℤ} (hpinc : PIncong n E) {a b : Fin n} (hev : Even (E a - E b))
    (hcong : ∀ i j : Fin n, (p : ℤ) ∣ intMix E a b i - intMix E a b j) :
    ¬ (p : ℤ) ∣ E a - (E a + E b) / 2 ∧ ¬ (p : ℤ) ∣ E b - (E a + E b) / 2 := by
  set β := (E a + E b) / 2
  have h2β : 2 * β = E a + E b := two_mul_mid hev
  have hsym : E a - β = -(E b - β) := by omega
  have hiff : (p : ℤ) ∣ E a - β ↔ (p : ℤ) ∣ E b - β := by
    rw [hsym, dvd_neg]
  suffices hna : ¬ (p : ℤ) ∣ E a - β from ⟨hna, fun hb => hna (hiff.mpr hb)⟩
  intro ha
  have hb : (p : ℤ) ∣ E b - β := hiff.mp ha
  obtain ⟨i, j, hij⟩ := hpinc p hp hp2 hpn
  have hall : ∀ k : Fin n, (p : ℤ) ∣ E k - β := fun k => by
    by_cases hka : k = a
    · exact hka ▸ ha
    · by_cases hkb : k = b
      · exact hkb ▸ hb
      · have hk := hcong k a
        simp only [intMix, hka, hkb, or_self, true_or, ↓reduceIte] at hk
        exact hk
  apply hij
  have := dvd_sub (hall i) (hall j)
  rwa [sub_sub_sub_cancel_right] at this

/-- Lemma 12(a): for `n ≥ 5` and each odd prime `p ∣ n`, at most one unordered index pair
`{a, b}` is `p`-blocked. -/
private lemma blocked_pair_unique {n p : ℕ} (hn : 5 ≤ n) (hp : p.Prime) (hp2 : p ≠ 2)
    (hpn : p ∣ n) {E : Fin n → ℤ} (hpinc : PIncong n E)
    {a₁ b₁ a₂ b₂ : Fin n} (hab₁ : a₁ ≠ b₁) (hab₂ : a₂ ≠ b₂)
    (hpair : ({a₁, b₁} : Finset (Fin n)) ≠ {a₂, b₂})
    (hev₁ : Even (E a₁ - E b₁))
    (hcong₁ : ∀ i j : Fin n, (p : ℤ) ∣ intMix E a₁ b₁ i - intMix E a₁ b₁ j) :
    ∃ i j : Fin n, ¬ (p : ℤ) ∣ intMix E a₂ b₂ i - intMix E a₂ b₂ j := by
  set β := (E a₁ + E b₁) / 2
  have ⟨hna₁, hnb₁⟩ := blocked_endpoints_not_cong hp hp2 hpn hpinc hev₁ hcong₁
  -- There exists x in {a₁, b₁} \ {a₂, b₂}
  have hx_ex : ∃ x ∈ ({a₁, b₁} : Finset (Fin n)), x ∉ ({a₂, b₂} : Finset (Fin n)) := by
    by_contra hall
    push Not at hall
    have hsub : ({a₁, b₁} : Finset (Fin n)) ⊆ {a₂, b₂} := fun x hx => hall x hx
    exact hpair (Finset.eq_of_subset_of_card_le hsub
      (by rw [Finset.card_pair hab₁, Finset.card_pair hab₂]))
  obtain ⟨x, hx1, hx2⟩ := hx_ex
  -- There exists k outside {a₁, b₁} ∪ {a₂, b₂} since its card is ≤ 4 < 5 ≤ n
  have hucard : (({a₁, b₁} : Finset (Fin n)) ∪ {a₂, b₂}).card < (Finset.univ : Finset (Fin n)).card := by
    have h1 := Finset.card_union_le ({a₁, b₁} : Finset (Fin n)) {a₂, b₂}
    rw [Finset.card_pair hab₁, Finset.card_pair hab₂] at h1
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hucard
  rw [Finset.mem_union, not_or] at hk
  have hx_not_ab2 : ¬ (x = a₂ ∨ x = b₂) := by simpa using hx2
  have hk_not_ab2 : ¬ (k = a₂ ∨ k = b₂) := by simpa using hk.2
  have hk_not_ab1 : ¬ (k = a₁ ∨ k = b₁) := by simpa using hk.1
  have hk_cong : (p : ℤ) ∣ E k - β := by
    have h := hcong₁ k a₁
    simp only [intMix, hk_not_ab1, true_or, ↓reduceIte] at h
    exact h
  have hx_not_cong : ¬ (p : ℤ) ∣ E x - β := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx1
    rcases hx1 with rfl | rfl
    · exact hna₁
    · exact hnb₁
  refine ⟨x, k, ?_⟩
  simp only [intMix, hx_not_ab2, hk_not_ab2, ↓reduceIte]
  intro hdiv
  apply hx_not_cong
  have := dvd_add hdiv hk_cong
  rwa [sub_add_sub_cancel] at this

/-- Lemma 12(c): mixing a non-singleton with any different same-parity element preserves `PIncong`. -/
private lemma pIncong_of_nonSingleton {n : ℕ} {E : Fin n → ℤ} (hpinc : PIncong n E)
    {a b : Fin n} (hne : E a ≠ E b) (hev : Even (E a - E b)) (hmult : 2 ≤ mult E (E a)) :
    PIncong n (intMix E a b) := by
  intro p hp hp2 hpn
  by_contra hall
  push Not at hall
  have ⟨hna, _⟩ := blocked_endpoints_not_cong hp hp2 hpn hpinc hev hall
  obtain ⟨a', ha'a, ha'eq⟩ := exists_ne_of_two_le_mult hmult a
  have ha'b : a' ≠ b := fun h => hne (ha'eq.symm.trans (h ▸ rfl))
  have h := hall a' a
  simp only [intMix, ha'a, ha'b, or_self, true_or, ↓reduceIte, ha'eq] at h
  exact hna h

private lemma two_mul_add_five_le_three_pow (s : ℕ) (hs : 2 ≤ s) : 2 * s + 5 ≤ 3 ^ s := by
  induction s with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 1
    · subst hk; norm_num
    · have hk2 : 2 ≤ k := by omega
      have h1 := ih hk2
      rw [pow_succ]
      omega

/-- Lemma 12(b): for `n ≥ 7`, at least `5` indices are safe with every same-parity partner. -/
private lemma exists_five_safe_indices {n : ℕ} (hn : 7 ≤ n) {E : Fin n → ℤ} (hpinc : PIncong n E) :
    ∃ S : Finset (Fin n), 5 ≤ S.card ∧
      ∀ a ∈ S, ∀ b : Fin n, a ≠ b → E a ≠ E b → Even (E a - E b) → PIncong n (intMix E a b) := by
  classical
  let P : Finset ℕ := n.primeFactors.filter (· ≠ 2)
  let blockedPair : ℕ → Finset (Fin n) := fun p =>
    if h : ∃ a b : Fin n, a ≠ b ∧ Even (E a - E b) ∧
        ∀ i j : Fin n, (p : ℤ) ∣ intMix E a b i - intMix E a b j
    then {h.choose, h.choose_spec.choose} else ∅
  let U : Finset (Fin n) := P.biUnion blockedPair
  have hU_le : U.card ≤ 2 * P.card := by
    have h1 := Finset.card_biUnion_le (s := P) (t := blockedPair)
    have h2 : ∀ p ∈ P, (blockedPair p).card ≤ 2 := fun p _ => by
      dsimp only [blockedPair]
      split_ifs
      · exact Finset.card_le_two
      · simp
    calc U.card ≤ ∑ p ∈ P, (blockedPair p).card := h1
      _ ≤ ∑ _p ∈ P, 2 := Finset.sum_le_sum h2
      _ = 2 * P.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have h2s5 : 2 * P.card + 5 ≤ n := by
    by_cases hs : P.card ≤ 1
    · omega
    · have hs2 : 2 ≤ P.card := by omega
      have hprod_dvd : (∏ p ∈ P, p) ∣ n :=
        (Finset.prod_dvd_prod_of_subset P n.primeFactors (fun p => p)
          (Finset.filter_subset _ _)).trans (Nat.prod_primeFactors_dvd n)
      have hprod_le : ∏ p ∈ P, p ≤ n := Nat.le_of_dvd (by omega) hprod_dvd
      have h3pow : 3 ^ P.card ≤ ∏ p ∈ P, p := by
        have hge3 : ∀ p ∈ P, 3 ≤ p := fun p hp => by
          rw [Finset.mem_filter, Nat.mem_primeFactors] at hp
          have := hp.1.1.two_le
          omega
        calc 3 ^ P.card = ∏ _p ∈ P, 3 := by rw [Finset.prod_const]
          _ ≤ ∏ p ∈ P, p := Finset.prod_le_prod' hge3
      exact (two_mul_add_five_le_three_pow P.card hs2).trans (h3pow.trans hprod_le)
  refine ⟨Finset.univ \ U, ?_, ?_⟩
  · rw [Finset.card_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ, Fintype.card_fin]
    omega
  · intro a ha b hab _ hev p hp hp2 hpn
    by_contra hcong
    push Not at hcong
    have hpP : p ∈ P := Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hpn, by omega⟩, hp2⟩
    have hex : ∃ a' b' : Fin n, a' ≠ b' ∧ Even (E a' - E b') ∧
        ∀ i j : Fin n, (p : ℤ) ∣ intMix E a' b' i - intMix E a' b' j :=
      ⟨a, b, hab, hev, hcong⟩
    let a₀ := hex.choose
    let b₀ := hex.choose_spec.choose
    have hspec := hex.choose_spec.choose_spec
    have hpair_eq : ({a₀, b₀} : Finset (Fin n)) = {a, b} := by
      by_contra hne_pair
      obtain ⟨i, j, hij⟩ := blocked_pair_unique (by omega) hp hp2 hpn hpinc hspec.1 hab hne_pair
        hspec.2.1 hspec.2.2
      exact hij (hcong i j)
    have ha_in_up : a ∈ blockedPair p := by
      dsimp only [blockedPair]
      rw [dif_pos hex]
      change a ∈ ({a₀, b₀} : Finset (Fin n))
      rw [hpair_eq]
      simp
    have ha_in_U : a ∈ U := Finset.mem_biUnion.mpr ⟨p, hpP, ha_in_up⟩
    exact (Finset.mem_sdiff.mp ha).2 ha_in_U

/-! ### Part 5: Proof for `n ≥ 7` (Lemmas 13–18 and initial conversion) -/

/-- Lemma 13: same-parity distinct values with `mult E e₁ ≥ 3` preserve Invariant (I). -/
private lemma step_lemma13 {n : ℕ} {E : Fin n → ℤ} (_hsum : ∑ i, E i = 0) (hpinc : PIncong n E)
    {e₁ e₂ : ℤ} (hne : e₁ ≠ e₂) (hev : Even (e₁ - e₂)) (hf1 : 3 ≤ mult E e₁) (hf2 : 1 ≤ mult E e₂) :
    ∃ a b : Fin n, a ≠ b ∧ E a ≠ E b ∧ Even (E a - E b) ∧
      PIncong n (intMix E a b) ∧ HasTwoNonSingletons (intMix E a b) := by
  obtain ⟨a, ha⟩ := exists_eq_of_mult_pos (by omega : 0 < mult E e₁)
  obtain ⟨b, hb⟩ := exists_eq_of_mult_pos (by omega : 0 < mult E e₂)
  have hab : a ≠ b := fun h => hne (ha.symm.trans (h ▸ hb))
  have hneab : E a ≠ E b := by rw [ha, hb]; exact hne
  have hevab : Even (E a - E b) := by rw [ha, hb]; exact hev
  refine ⟨a, b, hab, hneab, hevab, pIncong_of_nonSingleton hpinc hneab hevab (by rw [ha]; omega), ?_⟩
  refine ⟨e₁, (E a + E b) / 2, ?_, ?_, ?_⟩
  · have := mid_ne_left hneab hevab; rw [← ha]; exact this.symm
  · rw [← ha, mult_intMix_left E hab hneab hevab, ha]; omega
  · rw [mult_intMix_mid E hab hneab hevab]; omega

/-- Lemma 14: three distinct same-parity values with `mult E e₁ ≥ 2` and `mult E e₂ ≥ 2`
preserve Invariant (I). -/
private lemma step_lemma14 {n : ℕ} {E : Fin n → ℤ} (hpinc : PIncong n E)
    {e₁ e₂ e₃ : ℤ} (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (h23 : e₂ ≠ e₃)
    (hev13 : Even (e₁ - e₃)) (hev23 : Even (e₂ - e₃))
    (hf1 : 2 ≤ mult E e₁) (hf2 : 2 ≤ mult E e₂) (hf3 : 1 ≤ mult E e₃) :
    ∃ a b : Fin n, a ≠ b ∧ E a ≠ E b ∧ Even (E a - E b) ∧
      PIncong n (intMix E a b) ∧ HasTwoNonSingletons (intMix E a b) := by
  have helper : ∀ u v : ℤ, u ≠ v → u ≠ e₃ → v ≠ e₃ → Even (u - e₃) →
      2 ≤ mult E u → 2 ≤ mult E v → (u - e₃).natAbs ≤ (v - e₃).natAbs →
      ∃ a b : Fin n, a ≠ b ∧ E a ≠ E b ∧ Even (E a - E b) ∧
        PIncong n (intMix E a b) ∧ HasTwoNonSingletons (intMix E a b) := by
    intro u v huv hu3 hv3 hevu hfu hfv hle
    obtain ⟨a, ha⟩ := exists_eq_of_mult_pos (by omega : 0 < mult E u)
    obtain ⟨b, hb⟩ := exists_eq_of_mult_pos (by omega : 0 < mult E e₃)
    have hab : a ≠ b := fun h => hu3 (ha.symm.trans (h ▸ hb))
    have hneab : E a ≠ E b := by rw [ha, hb]; exact hu3
    have hevab : Even (E a - E b) := by rw [ha, hb]; exact hevu
    have hmid_ne_v : (E a + E b) / 2 ≠ v := by
      have hm := two_mul_mid hevab
      rw [ha, hb] at hm ⊢
      intro heq
      have h1 : u - e₃ = 2 * (v - e₃) := by omega
      have h2 : (u - e₃).natAbs = 2 * (v - e₃).natAbs := by
        rw [h1, Int.natAbs_mul]; simp
      have h3 : 0 < (v - e₃).natAbs := Int.natAbs_pos.mpr (sub_ne_zero.mpr hv3)
      omega
    refine ⟨a, b, hab, hneab, hevab, pIncong_of_nonSingleton hpinc hneab hevab (by rw [ha]; omega), ?_⟩
    refine ⟨v, (E a + E b) / 2, hmid_ne_v.symm, ?_, ?_⟩
    · rw [mult_intMix_other E (by rw [ha]; exact huv.symm) (by rw [hb]; exact hv3) hmid_ne_v.symm]
      exact hfv
    · rw [mult_intMix_mid E hab hneab hevab]; omega
  by_cases hle : (e₁ - e₃).natAbs ≤ (e₂ - e₃).natAbs
  · exact helper e₁ e₂ h12 h13 h23 hev13 hf1 hf2 hle
  · exact helper e₂ e₁ h12.symm h23 h13 hev23 hf2 hf1 (by omega)

/-- Lemma 15: three distinct same-parity values `e₁, e₂, e₃` with `mult E e₁ ≥ 2`, plus a fourth
distinct value `e₄` with `mult E e₄ ≥ 2`, preserve Invariant (I). -/
private lemma step_lemma15 {n : ℕ} {E : Fin n → ℤ} (hpinc : PIncong n E)
    {e₁ e₂ e₃ e₄ : ℤ} (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (h23 : e₂ ≠ e₃)
    (h41 : e₄ ≠ e₁) (h42 : e₄ ≠ e₂) (h43 : e₄ ≠ e₃)
    (hev12 : Even (e₁ - e₂)) (hev13 : Even (e₁ - e₃))
    (hf1 : 2 ≤ mult E e₁) (hf2 : 1 ≤ mult E e₂) (hf3 : 1 ≤ mult E e₃) (hf4 : 2 ≤ mult E e₄) :
    ∃ a b : Fin n, a ≠ b ∧ E a ≠ E b ∧ Even (E a - E b) ∧
      PIncong n (intMix E a b) ∧ HasTwoNonSingletons (intMix E a b) := by
  have helper : ∀ w : ℤ, e₁ ≠ w → e₄ ≠ w → Even (e₁ - w) → 1 ≤ mult E w → (e₁ + w) / 2 ≠ e₄ →
      ∃ a b : Fin n, a ≠ b ∧ E a ≠ E b ∧ Even (E a - E b) ∧
        PIncong n (intMix E a b) ∧ HasTwoNonSingletons (intMix E a b) := by
    intro w h1w h4w hevw hfw hmid
    obtain ⟨a, ha⟩ := exists_eq_of_mult_pos (by omega : 0 < mult E e₁)
    obtain ⟨b, hb⟩ := exists_eq_of_mult_pos (by omega : 0 < mult E w)
    have hab : a ≠ b := fun h => h1w (ha.symm.trans (h ▸ hb))
    have hneab : E a ≠ E b := by rw [ha, hb]; exact h1w
    have hevab : Even (E a - E b) := by rw [ha, hb]; exact hevw
    have hmid' : (E a + E b) / 2 ≠ e₄ := by rw [ha, hb]; exact hmid
    refine ⟨a, b, hab, hneab, hevab, pIncong_of_nonSingleton hpinc hneab hevab (by rw [ha]; omega), ?_⟩
    refine ⟨e₄, (E a + E b) / 2, hmid'.symm, ?_, ?_⟩
    · rw [mult_intMix_other E (by rw [ha]; exact h41) (by rw [hb]; exact h4w) hmid'.symm]
      exact hf4
    · rw [mult_intMix_mid E hab hneab hevab]; omega
  by_cases hm2 : (e₁ + e₂) / 2 ≠ e₄
  · exact helper e₂ h12 h42 hev12 hf2 hm2
  · push Not at hm2
    have hm3 : (e₁ + e₃) / 2 ≠ e₄ := by
      have h2a := two_mul_mid hev12
      have h2b := two_mul_mid hev13
      omega
    exact helper e₃ h13 h43 hev13 hf3 hm3

/-- Parity helper: among 3 integers, if none of the last two matches the first, they match each other. -/
private lemma even_sub_of_not_even_sub {x y z : ℤ}
    (h1 : ¬ Even (x - y)) (h2 : ¬ Even (x - z)) : Even (y - z) := by
  rw [even_sub_iff] at h1 h2 ⊢; tauto

private lemma even_sub_symm {x y : ℤ} (h : Even (x - y)) : Even (y - x) := by
  rw [even_sub_iff] at h ⊢; exact h.symm

private lemma even_sub_trans {x y z : ℤ} (h1 : Even (x - y)) (h2 : Even (y - z)) :
    Even (x - z) := by
  rw [even_sub_iff] at h1 h2 ⊢; exact h1.trans h2

private lemma step_ge7_card3 {n : ℕ} (hn : 7 ≤ n) {E : Fin n → ℤ}
    (hsum : ∑ i, E i = 0) (hpinc : PIncong n E) (htwo : HasTwoNonSingletons E)
    (hstep : ∀ {a b : Fin n}, a ≠ b → E a ≠ E b → Even (E a - E b) →
      PIncong n (intMix E a b) → HasTwoNonSingletons (intMix E a b) →
      Mixable 2 (fun i => (E i : ℚ)))
    (L : List ℤ) (hnodup : L.Nodup) (hmem : ∀ v, v ∈ L ↔ v ∈ vals E)
    (hpair : L.Pairwise (fun u v => mult E v ≤ mult E u)) (hlsum : (L.map (mult E)).sum = n)
    (h3 : L.length = 3) : Mixable 2 (fun i => (E i : ℚ)) := by
  match L, h3, hnodup, hmem, hpair, hlsum with
  | [e₀, e₁, e₂], _, hnd, hm, hp, hs =>
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true] at hnd
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      List.Pairwise.nil, false_implies, implies_true, and_true] at hp
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hs
    have h01 : e₀ ≠ e₁ := hnd.1.1
    have h02 : e₀ ≠ e₂ := hnd.1.2
    have h12 : e₁ ≠ e₂ := hnd.2
    have hf01 : mult E e₁ ≤ mult E e₀ := hp.1 e₁ (Or.inl rfl)
    have hf12 : mult E e₂ ≤ mult E e₁ := hp.2 e₂ rfl
    have hf2_pos : 1 ≤ mult E e₂ := by
      have := (mult_pos_iff E e₂).mpr ((hm e₂).mp (by simp)); omega
    have hf0_ge3 : 3 ≤ mult E e₀ := by omega
    have hf1_ge2 : 2 ≤ mult E e₁ := by
      obtain ⟨v₁, v₂, hvne, hv1, hv2⟩ := htwo
      have hv1m : v₁ ∈ [e₀, e₁, e₂] := (hm v₁).mpr ((mult_pos_iff E v₁).mp (by omega))
      have hv2m : v₂ ∈ [e₀, e₁, e₂] := (hm v₂).mpr ((mult_pos_iff E v₂).mp (by omega))
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv1m hv2m
      rcases hv1m with rfl | rfl | rfl <;> rcases hv2m with rfl | rfl | rfl <;> omega
    by_cases hev01 : Even (e₀ - e₁)
    · obtain ⟨a, b, hab, hne, hev, hp', ht'⟩ :=
        step_lemma13 hsum hpinc h01 hev01 hf0_ge3 (by omega)
      exact hstep hab hne hev hp' ht'
    · by_cases hev02 : Even (e₀ - e₂)
      · obtain ⟨a, b, hab, hne, hev, hp', ht'⟩ :=
          step_lemma13 hsum hpinc h02 hev02 hf0_ge3 hf2_pos
        exact hstep hab hne hev hp' ht'
      · have hev12 : Even (e₁ - e₂) := even_sub_of_not_even_sub hev01 hev02
        by_cases hmid0 : (e₁ + e₂) / 2 = e₀ ∧ mult E e₁ = mult E e₂
        · -- Paired zero: e₀ = 0 and e₂ = -e₁!
          have h2m := two_mul_mid hev12
          have hEsum : (mult E e₀ : ℤ) * e₀ + (mult E e₁ : ℤ) * e₁ + (mult E e₂ : ℤ) * e₂ = 0 := by
            have h := sum_eq_sum_mult E
            have hvs : vals E = {e₀, e₁, e₂} := by
              ext x; rw [← hm x]; simp
            rw [hsum, hvs, Finset.sum_insert (by simp [h01, h02]),
              Finset.sum_insert (by simp [h12]), Finset.sum_singleton] at h
            linarith
          have he0_zero : e₀ = 0 := by
            have hfeq : (mult E e₁ : ℤ) = (mult E e₂ : ℤ) := by exact_mod_cast hmid0.2
            have hn_pos : (0 : ℤ) < (n : ℤ) := by omega
            have hmul : (n : ℤ) * e₀ = 0 := by
              have hns : (mult E e₀ : ℤ) + ((mult E e₁ : ℤ) + (mult E e₂ : ℤ)) = (n : ℤ) := by
                exact_mod_cast hs
              have hsum12 : e₁ + e₂ = 2 * e₀ := by omega
              rw [← hns, ← hfeq]
              rw [← hfeq] at hEsum
              linear_combination hEsum - (mult E e₁ : ℤ) * hsum12
            exact (mul_eq_zero.mp hmul).resolve_left hn_pos.ne'
          have he2_neg : e₂ = -e₁ := by omega
          refine mixable_of_paired_zero E e₁
            (Finset.univ.filter fun i => E i = e₁) (Finset.univ.filter fun i => E i = e₂)
            (by rw [Finset.disjoint_left]; intro i hi1 hi2
                exact h12 ((Finset.mem_filter.mp hi1).2.symm.trans (Finset.mem_filter.mp hi2).2))
            hmid0.2
            (fun i hi => (Finset.mem_filter.mp hi).2)
            (fun i hi => by rw [(Finset.mem_filter.mp hi).2, he2_neg])
            (fun i hi1 hi2 => by
              have hi := (hm (E i)).mpr (Finset.mem_image_of_mem E (Finset.mem_univ i))
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
              rcases hi with h | h | h
              · rw [h, he0_zero]
              · exact absurd h hi1
              · exact absurd h hi2)
        · -- Mix e₁ and e₂!
          obtain ⟨a, ha⟩ := exists_eq_of_mult_pos (by omega : 0 < mult E e₁)
          obtain ⟨b, hb⟩ := exists_eq_of_mult_pos (by omega : 0 < mult E e₂)
          have hab : a ≠ b := fun h => h12 (ha.symm.trans (h ▸ hb))
          have hneab : E a ≠ E b := by rw [ha, hb]; exact h12
          have hevab : Even (E a - E b) := by rw [ha, hb]; exact hev12
          have hp' : PIncong n (intMix E a b) :=
            pIncong_of_nonSingleton hpinc hneab hevab (by rw [ha]; exact hf1_ge2)
          by_cases hme0 : (E a + E b) / 2 = e₀
          · by_cases hf2_1 : mult E e₂ = 1
            · -- e₂ disappears, so ‖E'‖ ≤ 2!
              have hle2 : (vals (intMix E a b)).card ≤ 2 := by
                refine card_vals_intMix_le_two_of E (x := e₀) (y := e₁) fun w hw => ?_
                by_cases hw0 : w = e₀; · exact Or.inl hw0
                by_cases hw1 : w = e₁; · exact Or.inr hw1
                by_cases hw2 : w = e₂
                · subst hw2
                  rw [← hb, mult_intMix_right E hab hneab hevab, hb] at hw
                  omega
                · rw [mult_intMix_other E (by rw [ha]; exact hw1) (by rw [hb]; exact hw2)
                    (by rw [hme0]; exact hw0)] at hw
                  have hwm := (hm w).mpr ((mult_pos_iff E w).mp hw)
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hwm
                  tauto
              exact mixable_of_intMix hab hevab
                (mixable_of_card_vals_le_two (by omega) (intMix E a b)
                  (by rw [intMix_sum E hab hevab, hsum]) hp' hle2)
            · -- mult E e₂ ≥ 2 and mult E e₁ > mult E e₂ ⇒ mult E e₁ ≥ 3!
              have hf1_ge3 : 3 ≤ mult E e₁ := by
                have : mult E e₁ ≠ mult E e₂ := fun heq => hmid0 ⟨by rw [← ha, ← hb]; exact hme0, heq⟩
                omega
              have ht' : HasTwoNonSingletons (intMix E a b) := by
                refine ⟨e₀, e₁, h01, ?_, ?_⟩
                · rw [← hme0, mult_intMix_mid E hab hneab hevab]; omega
                · rw [← ha, mult_intMix_left E hab hneab hevab, ha]; omega
              exact hstep hab hneab hevab hp' ht'
          · -- (E a + E b) / 2 ≠ e₀: e₀ still has ≥ 3 and mid has ≥ 2!
            have ht' : HasTwoNonSingletons (intMix E a b) := by
              refine ⟨e₀, (E a + E b) / 2, Ne.symm hme0, ?_, ?_⟩
              · rw [mult_intMix_other E (by rw [ha]; exact h01) (by rw [hb]; exact h02)
                  (Ne.symm hme0)]
                omega
              · rw [mult_intMix_mid E hab hneab hevab]; omega
            exact hstep hab hneab hevab hp' ht'

private lemma step_ge7_card4 {n : ℕ} (hn : 7 ≤ n) {E : Fin n → ℤ}
    (hsum : ∑ i, E i = 0) (hpinc : PIncong n E) (htwo : HasTwoNonSingletons E)
    (hstep : ∀ {a b : Fin n}, a ≠ b → E a ≠ E b → Even (E a - E b) →
      PIncong n (intMix E a b) → HasTwoNonSingletons (intMix E a b) →
      Mixable 2 (fun i => (E i : ℚ)))
    (L : List ℤ) (hnodup : L.Nodup) (hmem : ∀ v, v ∈ L ↔ v ∈ vals E)
    (hpair : L.Pairwise (fun u v => mult E v ≤ mult E u)) (hlsum : (L.map (mult E)).sum = n)
    (h4 : L.length = 4) : Mixable 2 (fun i => (E i : ℚ)) := by
  match L, h4, hnodup, hmem, hpair, hlsum with
  | [e₀, e₁, e₂, e₃], _, hnd, hm, hp, hs =>
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true] at hnd
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      List.Pairwise.nil, false_implies, implies_true, and_true] at hp
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hs
    have h01 : e₀ ≠ e₁ := hnd.1.1
    have h02 : e₀ ≠ e₂ := hnd.1.2.1
    have h03 : e₀ ≠ e₃ := hnd.1.2.2
    have h12 : e₁ ≠ e₂ := hnd.2.1.1
    have h13 : e₁ ≠ e₃ := hnd.2.1.2
    have h23 : e₂ ≠ e₃ := hnd.2.2
    have hf01 : mult E e₁ ≤ mult E e₀ := hp.1 e₁ (Or.inl rfl)
    have hf12 : mult E e₂ ≤ mult E e₁ := hp.2.1 e₂ (Or.inl rfl)
    have hf23 : mult E e₃ ≤ mult E e₂ := hp.2.2 e₃ rfl
    have hf3_pos : 1 ≤ mult E e₃ := by
      have := (mult_pos_iff E e₃).mpr ((hm e₃).mp (by simp)); omega
    have hf1_ge2 : 2 ≤ mult E e₁ := by
      obtain ⟨v₁, v₂, hvne, hv1, hv2⟩ := htwo
      have hv1m : v₁ ∈ [e₀, e₁, e₂, e₃] := (hm v₁).mpr ((mult_pos_iff E v₁).mp (by omega))
      have hv2m : v₂ ∈ [e₀, e₁, e₂, e₃] := (hm v₂).mpr ((mult_pos_iff E v₂).mp (by omega))
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv1m hv2m
      rcases hv1m with rfl | rfl | rfl | rfl <;> rcases hv2m with rfl | rfl | rfl | rfl <;> omega
    by_cases hf0_ge3 : 3 ≤ mult E e₀
    · -- Case 1: f₀ ≥ 3
      by_cases hev01 : Even (e₀ - e₁)
      · obtain ⟨a, b, hab, hne, hev, hp', ht'⟩ := step_lemma13 hsum hpinc h01 hev01 hf0_ge3 (by omega)
        exact hstep hab hne hev hp' ht'
      · by_cases hev02 : Even (e₀ - e₂)
        · obtain ⟨a, b, hab, hne, hev, hp', ht'⟩ := step_lemma13 hsum hpinc h02 hev02 hf0_ge3 (by omega)
          exact hstep hab hne hev hp' ht'
        · by_cases hev03 : Even (e₀ - e₃)
          · obtain ⟨a, b, hab, hne, hev, hp', ht'⟩ := step_lemma13 hsum hpinc h03 hev03 hf0_ge3 hf3_pos
            exact hstep hab hne hev hp' ht'
          · have hev13 := even_sub_of_not_even_sub hev01 hev03
            have hev23 := even_sub_of_not_even_sub hev02 hev03
            have hev12 := even_sub_of_not_even_sub hev01 hev02
            by_cases hf2_ge2 : 2 ≤ mult E e₂
            · obtain ⟨a, b, hab, hne, hev, hp', ht'⟩ :=
                step_lemma14 hpinc h12 h13 h23 hev13 hev23 hf1_ge2 hf2_ge2 hf3_pos
              exact hstep hab hne hev hp' ht'
            · obtain ⟨a, b, hab, hne, hev, hp', ht'⟩ :=
                step_lemma15 hpinc h12 h13 h23 h01 h02 h03 hev12 hev13 hf1_ge2 (by omega) hf3_pos (by omega)
              exact hstep hab hne hev hp' ht'
    · -- Case 2: f₀ = 2 ⇒ f₀ = f₁ = f₂ = 2
      have hf0_eq2 : mult E e₀ = 2 := by omega
      have hf1_eq2 : mult E e₁ = 2 := by omega
      have hf2_eq2 : mult E e₂ = 2 := by omega
      -- Helper for 2-2 parity split: mix e_a (mult 2) with e₃, keeping one of e_b, e_c (both mult 2)
      have split22 : ∀ ea eb ec : ℤ, ea ≠ e₃ → eb ≠ ea → eb ≠ e₃ → ec ≠ ea → ec ≠ e₃ → eb ≠ ec →
          Even (ea - e₃) → 2 ≤ mult E ea → 2 ≤ mult E eb → 2 ≤ mult E ec →
          Mixable 2 (fun i => (E i : ℚ)) := by
        intro ea eb ec ha3 hba hb3 hca hc3 hbc heva3 hfa hfb hfc
        obtain ⟨a, ha⟩ := exists_eq_of_mult_pos (by omega : 0 < mult E ea)
        obtain ⟨b, hb⟩ := exists_eq_of_mult_pos (by omega : 0 < mult E e₃)
        have hab : a ≠ b := fun h => ha3 (ha.symm.trans (h ▸ hb))
        have hneab : E a ≠ E b := by rw [ha, hb]; exact ha3
        have hevab : Even (E a - E b) := by rw [ha, hb]; exact heva3
        have hp' := pIncong_of_nonSingleton hpinc hneab hevab (by rw [ha]; exact hfa)
        have ht' : HasTwoNonSingletons (intMix E a b) := by
          by_cases hmb : (E a + E b) / 2 ≠ eb
          · refine ⟨eb, (E a + E b) / 2, hmb.symm, ?_, ?_⟩
            · rw [mult_intMix_other E (by rw [ha]; exact hba) (by rw [hb]; exact hb3) hmb.symm]; exact hfb
            · rw [mult_intMix_mid E hab hneab hevab]; omega
          · push Not at hmb
            have hmc : (E a + E b) / 2 ≠ ec := by rw [hmb]; exact hbc
            refine ⟨ec, (E a + E b) / 2, hmc.symm, ?_, ?_⟩
            · rw [mult_intMix_other E (by rw [ha]; exact hca) (by rw [hb]; exact hc3) hmc.symm]; exact hfc
            · rw [mult_intMix_mid E hab hneab hevab]; omega
        exact hstep hab hneab hevab hp' ht'
      by_cases h01e : Even (e₀ - e₁)
      · by_cases h02e : Even (e₀ - e₂)
        · obtain ⟨a, b, hab, hne, hev, hp', ht'⟩ :=
            step_lemma14 hpinc h01 h02 h12 h02e (even_sub_trans (even_sub_symm h01e) h02e)
              (by omega) (by omega) (by omega)
          exact hstep hab hne hev hp' ht'
        · by_cases h03e : Even (e₀ - e₃)
          · obtain ⟨a, b, hab, hne, hev, hp', ht'⟩ :=
              step_lemma14 hpinc h01 h03 h13 h03e (even_sub_trans (even_sub_symm h01e) h03e)
                (by omega) (by omega) hf3_pos
            exact hstep hab hne hev hp' ht'
          · exact split22 e₂ e₀ e₁ h23 h02 h03 h12 h13 h01
              (even_sub_of_not_even_sub h02e h03e) (by omega) (by omega) (by omega)
      · by_cases h02e : Even (e₀ - e₂)
        · by_cases h03e : Even (e₀ - e₃)
          · obtain ⟨a, b, hab, hne, hev, hp', ht'⟩ :=
              step_lemma14 hpinc h02 h03 h23 h03e (even_sub_trans (even_sub_symm h02e) h03e)
                (by omega) (by omega) hf3_pos
            exact hstep hab hne hev hp' ht'
          · exact split22 e₁ e₀ e₂ h13 h01 h03 h12.symm h23 h02
              (even_sub_of_not_even_sub h01e h03e) (by omega) (by omega) (by omega)
        · have h12e := even_sub_of_not_even_sub h01e h02e
          by_cases h03e : Even (e₀ - e₃)
          · exact split22 e₀ e₁ e₂ h03 h01.symm h13 h02.symm h23 h12
              h03e (by omega) (by omega) (by omega)
          · obtain ⟨a, b, hab, hne, hev, hp', ht'⟩ :=
              step_lemma14 hpinc h12 h13 h23 (even_sub_of_not_even_sub h01e h03e)
                (even_sub_of_not_even_sub h02e h03e) (by omega) (by omega) hf3_pos
            exact hstep hab hne hev hp' ht'

private lemma step_ge7_card5 {n : ℕ} (hn : 7 ≤ n) {E : Fin n → ℤ}
    (hsum : ∑ i, E i = 0) (hpinc : PIncong n E) (htwo : HasTwoNonSingletons E)
    (hstep : ∀ {a b : Fin n}, a ≠ b → E a ≠ E b → Even (E a - E b) →
      PIncong n (intMix E a b) → HasTwoNonSingletons (intMix E a b) →
      Mixable 2 (fun i => (E i : ℚ)))
    (L : List ℤ) (hnodup : L.Nodup) (hmem : ∀ v, v ∈ L ↔ v ∈ vals E)
    (hpair : L.Pairwise (fun u v => mult E v ≤ mult E u)) (hlsum : (L.map (mult E)).sum = n)
    (h5 : 5 ≤ L.length) : Mixable 2 (fun i => (E i : ℚ)) := by
  match L, h5, hnodup, hmem, hpair, hlsum with
  | e₀ :: e₁ :: e₂ :: e₃ :: e₄ :: rest, _, hnd, hm, hp, hs =>
    simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
    simp only [List.pairwise_cons, List.mem_cons] at hp
    have h01 : e₀ ≠ e₁ := hnd.1.1
    have h02 : e₀ ≠ e₂ := hnd.1.2.1
    have h03 : e₀ ≠ e₃ := hnd.1.2.2.1
    have h04 : e₀ ≠ e₄ := hnd.1.2.2.2.1
    have h12 : e₁ ≠ e₂ := hnd.2.1.1
    have h13 : e₁ ≠ e₃ := hnd.2.1.2.1
    have h14 : e₁ ≠ e₄ := hnd.2.1.2.2.1
    have h23 : e₂ ≠ e₃ := hnd.2.2.1.1
    have h24 : e₂ ≠ e₄ := hnd.2.2.1.2.1
    have h34 : e₃ ≠ e₄ := hnd.2.2.2.1.1
    have hf01 : mult E e₁ ≤ mult E e₀ := hp.1 e₁ (Or.inl rfl)
    have hf12 : mult E e₂ ≤ mult E e₁ := hp.2.1 e₂ (Or.inl rfl)
    have hf23 : mult E e₃ ≤ mult E e₂ := hp.2.2.1 e₃ (Or.inl rfl)
    have hf34 : mult E e₄ ≤ mult E e₃ := hp.2.2.2.1 e₄ (Or.inl rfl)
    have hfpos : ∀ v ∈ e₀ :: e₁ :: e₂ :: e₃ :: e₄ :: rest, 1 ≤ mult E v := fun v hv => by
      have := (mult_pos_iff E v).mpr ((hm v).mp hv); omega
    have hf2_pos : 1 ≤ mult E e₂ := hfpos e₂ (by simp)
    have hf3_pos : 1 ≤ mult E e₃ := hfpos e₃ (by simp)
    have hf4_pos : 1 ≤ mult E e₄ := hfpos e₄ (by simp)
    have hf1_ge2 : 2 ≤ mult E e₁ := by
      obtain ⟨v₁, v₂, hvne, hv1, hv2⟩ := htwo
      have hv1m := (hm v₁).mpr ((mult_pos_iff E v₁).mp (by omega))
      have hv2m := (hm v₂).mpr ((mult_pos_iff E v₂).mp (by omega))
      have hle0 : ∀ v ∈ e₀ :: e₁ :: e₂ :: e₃ :: e₄ :: rest, v ≠ e₀ → mult E v ≤ mult E e₁ := by
        intro v hv hv0
        simp only [List.mem_cons] at hv
        rcases hv with rfl | rfl | hr
        · exact absurd rfl hv0
        · exact le_rfl
        · exact hp.2.1 v hr
      by_cases h1 : v₁ = e₀
      · have h2 : v₂ ≠ e₀ := fun h => hvne (h1.trans h.symm)
        exact le_trans hv2 (hle0 v₂ hv2m h2)
      · exact le_trans hv1 (hle0 v₁ hv1m h1)
    by_cases hf0_ge3 : 3 ≤ mult E e₀
    · -- Case 1: f₀ ≥ 3
      by_cases hev01 : Even (e₀ - e₁)
      · obtain ⟨a, b, hab, hne, hev, hp', ht'⟩ := step_lemma13 hsum hpinc h01 hev01 hf0_ge3 (by omega)
        exact hstep hab hne hev hp' ht'
      · by_cases hev02 : Even (e₀ - e₂)
        · obtain ⟨a, b, hab, hne, hev, hp', ht'⟩ := step_lemma13 hsum hpinc h02 hev02 hf0_ge3 hf2_pos
          exact hstep hab hne hev hp' ht'
        · by_cases hev03 : Even (e₀ - e₃)
          · obtain ⟨a, b, hab, hne, hev, hp', ht'⟩ := step_lemma13 hsum hpinc h03 hev03 hf0_ge3 hf3_pos
            exact hstep hab hne hev hp' ht'
          · have hev12 := even_sub_of_not_even_sub hev01 hev02
            have hev13 := even_sub_of_not_even_sub hev01 hev03
            have hev23 := even_sub_of_not_even_sub hev02 hev03
            by_cases hf2_ge2 : 2 ≤ mult E e₂
            · obtain ⟨a, b, hab, hne, hev, hp', ht'⟩ :=
                step_lemma14 hpinc h12 h13 h23 hev13 hev23 hf1_ge2 hf2_ge2 hf3_pos
              exact hstep hab hne hev hp' ht'
            · obtain ⟨a, b, hab, hne, hev, hp', ht'⟩ :=
                step_lemma15 hpinc h12 h13 h23 h01 h02 h03 hev12 hev13 hf1_ge2 hf2_pos hf3_pos (by omega)
              exact hstep hab hne hev hp' ht'
    · -- Case 2: f₀ = 2, f₁ = 2
      have hf0_eq2 : mult E e₀ = 2 := by omega
      have hf1_eq2 : mult E e₁ = 2 := by omega
      by_cases hf2_ge2 : 2 ≤ mult E e₂
      · -- Case 2.1: f₀ = f₁ = f₂ = 2; pick 3 of {e₀,e₁,e₂,e₃,e₄} with same parity!
        -- Helper: given u, v, w pairwise distinct same-parity in {e₀..e₄} with u ∈ {e₀,e₁,e₂}:
        -- if v or w has mult ≥ 2 use Lemma 14; else pick another from {e₀,e₁,e₂} \ {u} and use Lemma 15!
        have tri : ∀ u v w : ℤ, u ≠ v → u ≠ w → v ≠ w → Even (u - v) → Even (u - w) →
            (u = e₀ ∨ u = e₁ ∨ u = e₂) →
            (v = e₀ ∨ v = e₁ ∨ v = e₂ ∨ v = e₃ ∨ v = e₄) →
            (w = e₀ ∨ w = e₁ ∨ w = e₂ ∨ w = e₃ ∨ w = e₄) →
            Mixable 2 (fun i => (E i : ℚ)) := by
          intro u v w huv huw hvw hevuv hevuw hu hv hw
          have hfu : 2 ≤ mult E u := by rcases hu with rfl | rfl | rfl <;> omega
          have hfv1 : 1 ≤ mult E v := by rcases hv with rfl | rfl | rfl | rfl | rfl <;> omega
          have hfw1 : 1 ≤ mult E w := by rcases hw with rfl | rfl | rfl | rfl | rfl <;> omega
          by_cases hfv2 : 2 ≤ mult E v
          · obtain ⟨a, b, hab, hne, hev, hp', ht'⟩ :=
              step_lemma14 hpinc huv huw hvw hevuw (even_sub_trans (even_sub_symm hevuv) hevuw) hfu hfv2 hfw1
            exact hstep hab hne hev hp' ht'
          · by_cases hfw2 : 2 ≤ mult E w
            · obtain ⟨a, b, hab, hne, hev, hp', ht'⟩ :=
                step_lemma14 hpinc huw huv hvw.symm hevuv (even_sub_trans (even_sub_symm hevuw) hevuv) hfu hfw2 hfv1
              exact hstep hab hne hev hp' ht'
            · -- Both v, w have mult = 1, so v, w ∉ {e₀, e₁, e₂}! Pick z ∈ {e₀, e₁, e₂} \ {u}!
              have hv012 : v ≠ e₀ ∧ v ≠ e₁ ∧ v ≠ e₂ := ⟨by rintro rfl; omega, by rintro rfl; omega, by rintro rfl; omega⟩
              have hw012 : w ≠ e₀ ∧ w ≠ e₁ ∧ w ≠ e₂ := ⟨by rintro rfl; omega, by rintro rfl; omega, by rintro rfl; omega⟩
              obtain ⟨z, hzu, hzv, hzw, hfz⟩ : ∃ z, z ≠ u ∧ z ≠ v ∧ z ≠ w ∧ 2 ≤ mult E z := by
                rcases hu with rfl | rfl | rfl
                · exact ⟨e₁, h01.symm, hv012.2.1.symm, hw012.2.1.symm, by omega⟩
                · exact ⟨e₀, h01, hv012.1.symm, hw012.1.symm, by omega⟩
                · exact ⟨e₀, h02, hv012.1.symm, hw012.1.symm, by omega⟩
              obtain ⟨a, b, hab, hne, hev, hp', ht'⟩ :=
                step_lemma15 hpinc huv huw hvw hzu hzv hzw hevuv hevuw hfu hfv1 hfw1 hfz
              exact hstep hab hne hev hp' ht'
        -- Among e₀, e₁, e₂, e₃, e₄, at least 3 share parity, and at least one of those 3 is in {e₀, e₁, e₂}!
        by_cases h01e : Even (e₀ - e₁)
        · by_cases h02e : Even (e₀ - e₂)
          · exact tri e₀ e₁ e₂ h01 h02 h12 h01e h02e (Or.inl rfl) (by simp) (by simp)
          · by_cases h03e : Even (e₀ - e₃)
            · exact tri e₀ e₁ e₃ h01 h03 h13 h01e h03e (Or.inl rfl) (by simp) (by simp)
            · by_cases h04e : Even (e₀ - e₄)
              · exact tri e₀ e₁ e₄ h01 h04 h14 h01e h04e (Or.inl rfl) (by simp) (by simp)
              · exact tri e₂ e₃ e₄ h23 h24 h34 (even_sub_of_not_even_sub h02e h03e)
                  (even_sub_of_not_even_sub h02e h04e) (Or.inr (Or.inr rfl)) (by simp) (by simp)
        · by_cases h02e : Even (e₀ - e₂)
          · by_cases h03e : Even (e₀ - e₃)
            · exact tri e₀ e₂ e₃ h02 h03 h23 h02e h03e (Or.inl rfl) (by simp) (by simp)
            · by_cases h04e : Even (e₀ - e₄)
              · exact tri e₀ e₂ e₄ h02 h04 h24 h02e h04e (Or.inl rfl) (by simp) (by simp)
              · exact tri e₁ e₃ e₄ h13 h14 h34 (even_sub_of_not_even_sub h01e h03e)
                  (even_sub_of_not_even_sub h01e h04e) (Or.inr (Or.inl rfl)) (by simp) (by simp)
          · have h12e := even_sub_of_not_even_sub h01e h02e
            by_cases h03e : Even (e₀ - e₃)
            · by_cases h04e : Even (e₀ - e₄)
              · exact tri e₀ e₃ e₄ h03 h04 h34 h03e h04e (Or.inl rfl) (by simp) (by simp)
              · exact tri e₁ e₂ e₄ h12 h14 h24 h12e (even_sub_of_not_even_sub h01e h04e)
                  (Or.inr (Or.inl rfl)) (by simp) (by simp)
            · exact tri e₁ e₂ e₃ h12 h13 h23 h12e (even_sub_of_not_even_sub h01e h03e)
                (Or.inr (Or.inl rfl)) (by simp) (by simp)
      · -- Case 2.2 & 2.3: f₀ = f₁ = 2, f₂ = ... = 1 (all values other than e₀, e₁ are singletons!)
        have hsing : ∀ v ∈ vals E, v ≠ e₀ → v ≠ e₁ → mult E v = 1 := by
          intro v hv hv0 hv1
          have hvm := (hm v).mpr hv
          simp only [List.mem_cons] at hvm
          have hle : mult E v ≤ mult E e₂ := by
            rcases hvm with rfl | rfl | rfl | hr
            · exact absurd rfl hv0
            · exact absurd rfl hv1
            · exact le_rfl
            · exact hp.2.2.1 v hr
          have hpos := (mult_pos_iff E v).mpr hv
          omega
        by_cases h01e : Even (e₀ - e₁)
        · -- Case 2.3: e₀, e₁ have SAME parity!
          by_cases hex : ∃ j : Fin n, E j ≠ e₀ ∧ E j ≠ e₁ ∧ Even (e₀ - E j)
          · obtain ⟨j, hj0, hj1, hjev⟩ := hex
            have hj1' : Even (e₁ - E j) := even_sub_trans (even_sub_symm h01e) hjev
            obtain ⟨a, b, hab, hne, hev, hp', ht'⟩ :=
              step_lemma14 hpinc h01 hj0.symm hj1.symm hjev hj1' (by omega) (by omega)
                (by have := (mult_pos_iff E (E j)).mpr (Finset.mem_image_of_mem E (Finset.mem_univ j)); omega)
            exact hstep hab hne hev hp' ht'
          · -- ALL n - 4 other indices have opposite parity to e₀, e₁ (hence same parity as each other!)
            -- and ALL of them are singletons (pairwise distinct values)!
            push Not at hex
            obtain ⟨Ssafe, hSsafe5, hsafe⟩ := exists_five_safe_indices hn hpinc
            let B01 : Finset (Fin n) := Finset.univ.filter (fun i => E i = e₀ ∨ E i = e₁)
            have hB01_card : B01.card = 4 := by
              have hsplit : B01 = (Finset.univ.filter fun i => E i = e₀) ∪
                  (Finset.univ.filter fun i => E i = e₁) := by
                ext i; simp [B01]
              rw [hsplit, Finset.card_union_of_disjoint]
              · exact (by omega : mult E e₀ + mult E e₁ = 4)
              · rw [Finset.disjoint_left]; intro i hi0 hi1
                exact h01 ((Finset.mem_filter.mp hi0).2.symm.trans (Finset.mem_filter.mp hi1).2)
            have hgood_nonempty : (Ssafe \ B01).Nonempty := by
              rw [← Finset.card_pos]
              have h1 := Finset.card_sdiff_add_card_inter Ssafe B01
              have h2 : (Ssafe ∩ B01).card ≤ B01.card := Finset.card_le_card Finset.inter_subset_right
              omega
            obtain ⟨a, ha⟩ := hgood_nonempty
            have haS : a ∈ Ssafe := (Finset.mem_sdiff.mp ha).1
            have haNot : E a ≠ e₀ ∧ E a ≠ e₁ := by
              have h := (Finset.mem_sdiff.mp ha).2
              simp only [B01, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at h
              exact h
            have hother_card : 2 ≤ (Finset.univ \ B01).card := by
              rw [Finset.card_sdiff_of_subset (Finset.subset_univ B01), Finset.card_univ,
                Fintype.card_fin, hB01_card]
              omega
            have hb_nonempty : ((Finset.univ \ B01).erase a).Nonempty := by
              rw [← Finset.card_pos, Finset.card_erase_of_mem (by simp [B01, haNot.1, haNot.2])]
              omega
            obtain ⟨b, hb⟩ := hb_nonempty
            have hba : b ≠ a := (Finset.mem_erase.mp hb).1
            have hbNot : E b ≠ e₀ ∧ E b ≠ e₁ := by
              have h := (Finset.mem_sdiff.mp (Finset.mem_erase.mp hb).2).2
              simp only [B01, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at h
              exact h
            have hneab : E a ≠ E b := by
              intro heq
              have hm1 : mult E (E a) = 1 :=
                hsing (E a) (Finset.mem_image_of_mem E (Finset.mem_univ a)) haNot.1 haNot.2
              have hsub : ({a, b} : Finset (Fin n)) ⊆ Finset.univ.filter (fun i => E i = E a) := by
                intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
                rcases hi with rfl | rfl <;> simp [heq]
              have h2 := Finset.card_le_card hsub
              rw [Finset.card_pair hba.symm] at h2
              change 2 ≤ mult E (E a) at h2
              omega
            have hevab : Even (E a - E b) :=
              even_sub_of_not_even_sub (hex a haNot.1 haNot.2) (hex b hbNot.1 hbNot.2)
            have hp' := hsafe a haS b hba.symm hneab hevab
            have ht' : HasTwoNonSingletons (intMix E a b) := by
              refine ⟨e₀, e₁, h01, ?_, ?_⟩
              · by_cases hm0 : (E a + E b) / 2 = e₀
                · rw [← hm0, mult_intMix_mid E hba.symm hneab hevab]; omega
                · rw [mult_intMix_other E haNot.1.symm hbNot.1.symm (Ne.symm hm0)]; omega
              · by_cases hm1 : (E a + E b) / 2 = e₁
                · rw [← hm1, mult_intMix_mid E hba.symm hneab hevab]; omega
                · rw [mult_intMix_other E haNot.2.symm hbNot.2.symm (Ne.symm hm1)]; omega
            exact hstep hba.symm hneab hevab hp' ht'
        · -- Case 2.2: e₀, e₁ have OPPOSITE parities; among e₂, e₃, e₄ two share parity with e₀ or e₁!
          by_cases h02e : Even (e₀ - e₂)
          · by_cases h03e : Even (e₀ - e₃)
            · obtain ⟨a, b, hab, hne, hev, hp', ht'⟩ :=
                step_lemma15 hpinc h02 h03 h23 h01.symm h12 h13 h02e h03e (by omega) hf2_pos hf3_pos (by omega)
              exact hstep hab hne hev hp' ht'
            · by_cases h04e : Even (e₀ - e₄)
              · obtain ⟨a, b, hab, hne, hev, hp', ht'⟩ :=
                  step_lemma15 hpinc h02 h04 h24 h01.symm h12 h14 h02e h04e (by omega) hf2_pos hf4_pos (by omega)
                exact hstep hab hne hev hp' ht'
              · obtain ⟨a, b, hab, hne, hev, hp', ht'⟩ :=
                  step_lemma15 hpinc h13 h14 h34 h01 h03 h04
                    (even_sub_of_not_even_sub h01e h03e) (even_sub_of_not_even_sub h01e h04e)
                    (by omega) hf3_pos hf4_pos (by omega)
                exact hstep hab hne hev hp' ht'
          · by_cases h03e : Even (e₀ - e₃)
            · by_cases h04e : Even (e₀ - e₄)
              · obtain ⟨a, b, hab, hne, hev, hp', ht'⟩ :=
                  step_lemma15 hpinc h03 h04 h34 h01.symm h13 h14 h03e h04e (by omega) hf3_pos hf4_pos (by omega)
                exact hstep hab hne hev hp' ht'
              · obtain ⟨a, b, hab, hne, hev, hp', ht'⟩ :=
                  step_lemma15 hpinc h12 h14 h24 h01 h02 h04
                    (even_sub_of_not_even_sub h01e h02e) (even_sub_of_not_even_sub h01e h04e)
                    (by omega) hf2_pos hf4_pos (by omega)
                exact hstep hab hne hev hp' ht'
            · obtain ⟨a, b, hab, hne, hev, hp', ht'⟩ :=
                step_lemma15 hpinc h12 h13 h23 h01 h02 h03
                  (even_sub_of_not_even_sub h01e h02e) (even_sub_of_not_even_sub h01e h03e)
                  (by omega) hf2_pos hf3_pos (by omega)
              exact hstep hab hne hev hp' ht'


private lemma mixable_of_inv_ge7 {n : ℕ} (hn : 7 ≤ n) :
    ∀ (M : ℕ) (E : Fin n → ℤ), psi E ≤ M → ∑ i, E i = 0 → PIncong n E →
      HasTwoNonSingletons E → Mixable 2 (fun i => (E i : ℚ)) := by
  intro M
  induction M with
  | zero =>
    intro E hpsi _ _ _
    refine ⟨fun i => (E i : ℚ), Relation.ReflTransGen.refl, fun i j => ?_⟩
    have h0 : ∀ k : Fin n, E k = 0 := fun k => by
      have hk : (E k * E k).natAbs = 0 := by
        have hle : (E k * E k).natAbs ≤ ∑ i : Fin n, (E i * E i).natAbs :=
          Finset.single_le_sum (f := fun i : Fin n => (E i * E i).natAbs)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
        change psi E ≤ 0 at hpsi
        unfold psi at hpsi
        omega
      exact mul_self_eq_zero.mp (Int.natAbs_eq_zero.mp hk)
    dsimp only; rw [h0 i, h0 j]
  | succ M ih =>
    intro E hpsi hsum hpinc htwo
    by_cases hcard2 : (vals E).card ≤ 2
    · exact mixable_of_card_vals_le_two (by omega) E hsum hpinc hcard2
    have hstep : ∀ {a b : Fin n}, a ≠ b → E a ≠ E b → Even (E a - E b) →
        PIncong n (intMix E a b) → HasTwoNonSingletons (intMix E a b) →
        Mixable 2 (fun i => (E i : ℚ)) := fun {a b} hab hne hev hp' ht' =>
      mixable_of_intMix hab hev (ih (intMix E a b)
        (Nat.le_of_lt_succ ((intMix_psi_lt E hab hne hev).trans_le hpsi))
        (by rw [intMix_sum E hab hev, hsum]) hp' ht')
    obtain ⟨L, hnodup, hlen, hmem, hpair, hlsum⟩ := sorted_vals E
    rcases (show L.length = 3 ∨ L.length = 4 ∨ 5 ≤ L.length by omega) with h3 | h4 | h5
    · exact step_ge7_card3 hn hsum hpinc htwo hstep L hnodup hmem hpair hlsum h3
    · exact step_ge7_card4 hn hsum hpinc htwo hstep L hnodup hmem hpair hlsum h4
    · exact step_ge7_card5 hn hsum hpinc htwo hstep L hnodup hmem hpair hlsum h5

/-- Helper for Case 2 of converting `Č` to Invariant (I) (`n ≥ 7`): one doubleton `val`, all other
`n - 2` entries are pairwise distinct singletons of the SAME parity. -/
private lemma to_inv_ge7_one_doubleton {n : ℕ} (hn : 7 ≤ n) (E : Fin n → ℤ)
    (hsum : ∑ i, E i = 0) (hpinc : PIncong n E) (val : ℤ) (hval2 : mult E val = 2)
    (hsing : ∀ i j : Fin n, E i ≠ val → E j ≠ val → i ≠ j → E i ≠ E j)
    (hpar : ∀ i j : Fin n, E i ≠ val → E j ≠ val → Even (E i - E j)) :
    Mixable 2 (fun i => (E i : ℚ)) := by
  obtain ⟨Ssafe, hSsafe5, hsafe⟩ := exists_five_safe_indices hn hpinc
  let Bval := Finset.univ.filter fun i : Fin n => E i = val
  have hBcard : Bval.card = 2 := hval2
  have hcard3 : 3 ≤ (Ssafe \ Bval).card := by
    have h1 := Finset.card_sdiff_add_card_inter Ssafe Bval
    have h2 : (Ssafe ∩ Bval).card ≤ Bval.card := Finset.card_le_card Finset.inter_subset_right
    omega
  obtain ⟨T3, hT3sub, hT3card⟩ := Finset.exists_subset_card_eq hcard3
  obtain ⟨i₁, i₂, i₃, h12, h13, h23, hT3eq⟩ := Finset.card_eq_three.mp hT3card
  have hmem1 : i₁ ∈ Ssafe \ Bval := hT3sub (by rw [hT3eq]; simp)
  have hmem2 : i₂ ∈ Ssafe \ Bval := hT3sub (by rw [hT3eq]; simp)
  have hmem3 : i₃ ∈ Ssafe \ Bval := hT3sub (by rw [hT3eq]; simp)
  have hi1S : i₁ ∈ Ssafe := (Finset.mem_sdiff.mp hmem1).1
  have hne1 : E i₁ ≠ val := by simpa [Bval] using (Finset.mem_sdiff.mp hmem1).2
  have hne2 : E i₂ ≠ val := by simpa [Bval] using (Finset.mem_sdiff.mp hmem2).2
  have hne3 : E i₃ ≠ val := by simpa [Bval] using (Finset.mem_sdiff.mp hmem3).2
  have hE12 : E i₁ ≠ E i₂ := hsing i₁ i₂ hne1 hne2 h12
  have hE13 : E i₁ ≠ E i₃ := hsing i₁ i₃ hne1 hne3 h13
  have hE23 : E i₂ ≠ E i₃ := hsing i₂ i₃ hne2 hne3 h23
  have hev12 : Even (E i₁ - E i₂) := hpar i₁ i₂ hne1 hne2
  have hev13 : Even (E i₁ - E i₃) := hpar i₁ i₃ hne1 hne3
  have finish : ∀ j : Fin n, i₁ ≠ j → E j ≠ val → E i₁ ≠ E j → Even (E i₁ - E j) →
      (E i₁ + E j) / 2 ≠ val → Mixable 2 (fun i => (E i : ℚ)) := by
    intro j hij hnej hEij hevij hmid
    have hp' := hsafe i₁ hi1S j hij hEij hevij
    have ht' : HasTwoNonSingletons (intMix E i₁ j) := by
      refine ⟨val, (E i₁ + E j) / 2, hmid.symm, ?_, ?_⟩
      · rw [mult_intMix_other E hne1.symm hnej.symm hmid.symm]; omega
      · rw [mult_intMix_mid E hij hEij hevij]; omega
    exact mixable_of_intMix hij hevij
      (mixable_of_inv_ge7 hn (psi (intMix E i₁ j)) (intMix E i₁ j) le_rfl
        (by rw [intMix_sum E hij hevij, hsum]) hp' ht')
  by_cases hm2 : (E i₁ + E i₂) / 2 ≠ val
  · exact finish i₂ h12 hne2 hE12 hev12 hm2
  · push Not at hm2
    have hm3 : (E i₁ + E i₃) / 2 ≠ val := by
      have ha := two_mul_mid hev12; have hb := two_mul_mid hev13; omega
    exact finish i₃ h13 hne3 hE13 hev13 hm3

/-- Initial conversion for `n ≥ 7`: from an all-even zero-sum `p̄`-incongruent vector `E` to `Mixable 2 E`. -/
private lemma mixable_of_even_ge7 {n : ℕ} (hn : 7 ≤ n) (E : Fin n → ℤ)
    (hsum : ∑ i, E i = 0) (hpinc : PIncong n E) (heven : ∀ i, Even (E i))
    (hnc : ∃ i j : Fin n, E i ≠ E j) :
    Mixable 2 (fun i => (E i : ℚ)) := by
  by_cases htwo : HasTwoNonSingletons E
  · exact mixable_of_inv_ge7 hn (psi E) E le_rfl hsum hpinc htwo
  by_cases hone : ∃ val : ℤ, 2 ≤ mult E val
  · obtain ⟨val, hval⟩ := hone
    by_cases hge3 : 3 ≤ mult E val
    · -- Case 1: one non-singleton of multiplicity ≥ 3!
      obtain ⟨a, ha⟩ := exists_eq_of_mult_pos (by omega : 0 < mult E val)
      have hb_ex : ∃ b : Fin n, E b ≠ val := by
        obtain ⟨i, j, hij⟩ := hnc
        by_cases hi : E i = val
        · exact ⟨j, fun h => hij (hi.trans h.symm)⟩
        · exact ⟨i, hi⟩
      obtain ⟨b, hb⟩ := hb_ex
      have hab : a ≠ b := fun h => hb (h ▸ ha)
      have hneab : E a ≠ E b := by rw [ha]; exact hb.symm
      have hevab : Even (E a - E b) := (even_sub_iff _ _).mpr ⟨fun _ => heven b, fun _ => heven a⟩
      have hp' := pIncong_of_nonSingleton hpinc hneab hevab (by rw [ha]; omega)
      have ht' : HasTwoNonSingletons (intMix E a b) := by
        refine ⟨val, (E a + E b) / 2, ?_, ?_, ?_⟩
        · have := mid_ne_left hneab hevab; rw [← ha]; exact this.symm
        · rw [← ha, mult_intMix_left E hab hneab hevab, ha]; omega
        · rw [mult_intMix_mid E hab hneab hevab]; omega
      exact mixable_of_intMix hab hevab
        (mixable_of_inv_ge7 hn (psi (intMix E a b)) (intMix E a b) le_rfl
          (by rw [intMix_sum E hab hevab, hsum]) hp' ht')
    · -- Case 2: unique non-singleton `val` has multiplicity = 2!
      have hval2 : mult E val = 2 := by omega
      have hsing : ∀ i j : Fin n, E i ≠ val → E j ≠ val → i ≠ j → E i ≠ E j := by
        intro i j hi hj hij heq
        apply htwo
        refine ⟨val, E i, hi.symm, by omega, ?_⟩
        have hsub : ({i, j} : Finset (Fin n)) ⊆ Finset.univ.filter (fun k => E k = E i) := by
          intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          rcases hk with rfl | rfl <;> simp [heq]
        have := Finset.card_le_card hsub
        rw [Finset.card_pair hij] at this
        exact this
      exact to_inv_ge7_one_doubleton hn E hsum hpinc val hval2 hsing
        (fun i j _ _ => (even_sub_iff _ _).mpr ⟨fun _ => heven j, fun _ => heven i⟩)
  · -- Case 3: all n entries are pairwise distinct!
    push Not at hone
    have hinj : Function.Injective E := by
      intro i j heq
      by_contra hij
      have hsub : ({i, j} : Finset (Fin n)) ⊆ Finset.univ.filter (fun k => E k = E i) := by
        intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl <;> simp [heq]
      have h2 := Finset.card_le_card hsub
      rw [Finset.card_pair hij] at h2
      have hlt := hone (E i)
      change 2 ≤ mult E (E i) at h2
      omega
    obtain ⟨Ssafe, hSsafe5, hsafe⟩ := exists_five_safe_indices hn hpinc
    obtain ⟨a, haS⟩ := Finset.card_pos.mp (by omega : 0 < Ssafe.card)
    have herase_ne : (Finset.univ.erase a : Finset (Fin n)).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ a),
        Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨b, hbmem, hbmin⟩ := Finset.exists_min_image (Finset.univ.erase a)
      (fun j => (E j - E a).natAbs) herase_ne
    have hba : b ≠ a := (Finset.mem_erase.mp hbmem).1
    have hneab : E a ≠ E b := fun h => hba.symm (hinj h)
    have hevab : Even (E a - E b) := (even_sub_iff _ _).mpr ⟨fun _ => heven b, fun _ => heven a⟩
    set val := (E a + E b) / 2
    have hval_fresh : ∀ k : Fin n, E k ≠ val := by
      intro k hk
      have hka : k ≠ a := fun h => mid_ne_left hneab hevab (hk.symm.trans (h ▸ rfl))
      have hle := hbmin k (Finset.mem_erase.mpr ⟨hka, Finset.mem_univ k⟩)
      have hm := two_mul_mid hevab
      have h1 : E b - E a = 2 * (E k - E a) := by omega
      have h2 : (E b - E a).natAbs = 2 * (E k - E a).natAbs := by
        rw [h1, Int.natAbs_mul]; simp
      have hpos : 0 < (E k - E a).natAbs := Int.natAbs_pos.mpr (sub_ne_zero.mpr (fun h => hka (hinj h)))
      omega
    have hmult_val : mult (intMix E a b) val = 2 := by
      have hmid := mult_intMix_mid E hba.symm hneab hevab
      have h0 : mult E val = 0 := by
        unfold mult; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro k _; exact hval_fresh k
      change mult (intMix E a b) val = mult E val + 2 at hmid
      omega
    have hp' := hsafe a haS b hba.symm hneab hevab
    have hsing' : ∀ i j : Fin n, intMix E a b i ≠ val → intMix E a b j ≠ val → i ≠ j →
        intMix E a b i ≠ intMix E a b j := by
      intro i j hi hj hij
      have hia : ¬ (i = a ∨ i = b) := fun h => hi (by simp [intMix, h, val])
      have hjb : ¬ (j = a ∨ j = b) := fun h => hj (by simp [intMix, h, val])
      simp only [intMix, hia, hjb, ↓reduceIte]
      exact fun h => hij (hinj h)
    have hpar' : ∀ i j : Fin n, intMix E a b i ≠ val → intMix E a b j ≠ val →
        Even (intMix E a b i - intMix E a b j) := by
      intro i j hi hj
      have hia : ¬ (i = a ∨ i = b) := fun h => hi (by simp [intMix, h, val])
      have hjb : ¬ (j = a ∨ j = b) := fun h => hj (by simp [intMix, h, val])
      simp only [intMix, hia, hjb, ↓reduceIte]
      exact (even_sub_iff _ _).mpr ⟨fun _ => heven j, fun _ => heven i⟩
    exact mixable_of_intMix hba.symm hevab
      (to_inv_ge7_one_doubleton hn (intMix E a b)
        (by rw [intMix_sum E hba.symm hevab, hsum]) hp' val hmult_val hsing' hpar')

/-! ### Part 6: Proof for `n = 5` and `n = 6` (direct strong induction under `NonBlocking`) -/

/-- Helper for `n = 5` or `n = 6` (single odd prime `p`): among any `3` indices, at least one
index `a` is safe with EVERY other index `b ≠ a`! -/
private lemma exists_safe_in_three_of_single_odd_prime {n p : ℕ} (hn : 5 ≤ n)
    (hp : p.Prime) (hp2 : p ≠ 2) (hpn : p ∣ n)
    (honly : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ n → q = p)
    {E : Fin n → ℤ} (hpinc : PIncong n E)
    {S : Finset (Fin n)} (hS : 3 ≤ S.card) :
    ∃ a ∈ S, ∀ b : Fin n, a ≠ b → Even (E a - E b) → PIncong n (intMix E a b) := by
  by_cases hex : ∃ a₀ b₀ : Fin n, a₀ ≠ b₀ ∧ Even (E a₀ - E b₀) ∧
      ∀ i j : Fin n, (p : ℤ) ∣ intMix E a₀ b₀ i - intMix E a₀ b₀ j
  · obtain ⟨a₀, b₀, hab₀, hev₀, hcong₀⟩ := hex
    have hpos : 0 < (S \ {a₀, b₀}).card := by
      have h1 := Finset.card_sdiff_add_card_inter S {a₀, b₀}
      have h2 : (S ∩ {a₀, b₀}).card ≤ ({a₀, b₀} : Finset (Fin n)).card :=
        Finset.card_le_card Finset.inter_subset_right
      have h3 := Finset.card_le_two (a := a₀) (b := b₀)
      omega
    obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
    have haS : a ∈ S := (Finset.mem_sdiff.mp ha).1
    have haNot : a ∉ ({a₀, b₀} : Finset (Fin n)) := (Finset.mem_sdiff.mp ha).2
    refine ⟨a, haS, fun b hab _ q hq hq2 hqn => ?_⟩
    have hqp : q = p := honly q hq hq2 hqn
    subst hqp
    have hne : ({a₀, b₀} : Finset (Fin n)) ≠ {a, b} := fun heq => haNot (by rw [heq]; simp)
    exact blocked_pair_unique hn hp hp2 hpn hpinc hab₀ hab hne hev₀ hcong₀
  · push Not at hex
    obtain ⟨a, haS⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    refine ⟨a, haS, fun b hab hev q hq hq2 hqn => ?_⟩
    have hqp : q = p := honly q hq hq2 hqn
    subst hqp
    exact hex a b hab hev

private lemma odd_prime_dvd_5 {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hq5 : q ∣ 5) : q = 5 := by
  have := (Nat.dvd_prime (by decide : Nat.Prime 5)).mp hq5
  rcases this with rfl | rfl
  · exact absurd hq.ne_one (by simp)
  · rfl

private lemma odd_prime_dvd_6 {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hq6 : q ∣ 6) : q = 3 := by
  have hle : q ≤ 6 := Nat.le_of_dvd (by omega) hq6
  have h2 := hq.two_le
  rcases (show q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 by omega) with rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl hq2
  · rfl
  · exact absurd hq (by decide)
  · exact absurd hq6 (by decide)
  · exact absurd hq (by decide)

/-- Helper: if every value in `E'` has multiplicity `< n - 2`, then `NonBlocking n E'` holds vacuously. -/
private lemma nonBlocking_of_mult_lt {n : ℕ} {E : Fin n → ℤ} (h : ∀ v : ℤ, mult E v < n - 2) :
    NonBlocking n E :=
  fun a ha => absurd ha (h a).ne

private lemma step_5_card3 {E : Fin 5 → ℤ}
    (hsum : ∑ i, E i = 0) (hpinc : PIncong 5 E) (hnb : NonBlocking 5 E)
    (hstep : ∀ {a b : Fin 5}, a ≠ b → E a ≠ E b → Even (E a - E b) →
      PIncong 5 (intMix E a b) → NonBlocking 5 (intMix E a b) →
      Mixable 2 (fun i => (E i : ℚ)))
    (L : List ℤ) (hnodup : L.Nodup) (hlen : L.length = (vals E).card)
    (hmem : ∀ v, v ∈ L ↔ v ∈ vals E)
    (hpair : L.Pairwise (fun u v => mult E v ≤ mult E u)) (hlsum : (L.map (mult E)).sum = 5)
    (h3 : L.length = 3) : Mixable 2 (fun i => (E i : ℚ)) := by
  match L, h3, hnodup, hmem, hpair, hlsum with
  | [e₀, e₁, e₂], _, hnd, hm, hp, hs =>
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true] at hnd
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      List.Pairwise.nil, false_implies, implies_true, and_true] at hp
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hs
    have h01 : e₀ ≠ e₁ := hnd.1.1
    have h02 : e₀ ≠ e₂ := hnd.1.2
    have h12 : e₁ ≠ e₂ := hnd.2
    have hf01 : mult E e₁ ≤ mult E e₀ := hp.1 e₁ (Or.inl rfl)
    have hf12 : mult E e₂ ≤ mult E e₁ := hp.2 e₂ rfl
    have hf2_pos : 1 ≤ mult E e₂ := by
      have := (mult_pos_iff E e₂).mpr ((hm e₂).mp (by simp)); omega
    have hall_m : ∀ w : ℤ, w ≠ e₀ → w ≠ e₁ → w ≠ e₂ → mult E w = 0 := fun w hw0 hw1 hw2 => by
      by_contra hne0
      have := (hm w).mpr ((mult_pos_iff E w).mp (by omega))
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      tauto
    by_cases hf0_3 : mult E e₀ = 3
    · -- (3, 1, 1): by NonBlocking 5 E, some e_a in {e₁, e₂} matches e₀ in parity
      obtain ⟨i, hi_ne, hi_ev⟩ := hnb e₀ hf0_3
      have hmix311 : ∀ ea eb : ℤ, e₀ ≠ ea → e₀ ≠ eb → ea ≠ eb →
          mult E ea = 1 → mult E eb = 1 → Even (e₀ - ea) →
          (∀ w, w ≠ e₀ → w ≠ ea → w ≠ eb → mult E w = 0) →
          Mixable 2 (fun i => (E i : ℚ)) := by
        intro ea eb h0a h0b hab' hfa hfb hev0a hoth
        obtain ⟨a, ha⟩ := exists_eq_of_mult_pos (by omega : 0 < mult E e₀)
        obtain ⟨b, hb⟩ := exists_eq_of_mult_pos (by omega : 0 < mult E ea)
        have hab : a ≠ b := fun h => h0a (ha.symm.trans (h ▸ hb))
        have hneab : E a ≠ E b := by rw [ha, hb]; exact h0a
        have hevab : Even (E a - E b) := by rw [ha, hb]; exact hev0a
        have hp' := pIncong_of_nonSingleton hpinc hneab hevab (by rw [ha]; omega)
        by_cases hmb : (E a + E b) / 2 = eb
        · have hle2 : (vals (intMix E a b)).card ≤ 2 := by
            refine card_vals_intMix_le_two_of E (x := e₀) (y := eb) fun w hw => ?_
            by_cases hw0 : w = e₀; · exact Or.inl hw0
            by_cases hwb : w = eb; · exact Or.inr hwb
            by_cases hwa : w = ea
            · subst hwa; rw [← hb, mult_intMix_right E hab hneab hevab, hb] at hw; omega
            · rw [mult_intMix_other E (by rw [ha]; exact hw0) (by rw [hb]; exact hwa)
                (by rw [hmb]; exact hwb)] at hw
              have := hoth w hw0 hwa hwb; omega
          exact mixable_of_intMix hab hevab
            (mixable_of_card_vals_le_two (by omega) _ (by rw [intMix_sum E hab hevab, hsum]) hp' hle2)
        · have hnb' : NonBlocking 5 (intMix E a b) := by
            refine nonBlocking_of_mult_lt fun w => ?_
            by_cases hw0 : w = e₀
            · subst hw0; rw [← ha, mult_intMix_left E hab hneab hevab, ha]; omega
            by_cases hwa : w = ea
            · subst hwa; rw [← hb, mult_intMix_right E hab hneab hevab, hb]; omega
            by_cases hwm : w = (E a + E b) / 2
            · subst hwm; rw [mult_intMix_mid E hab hneab hevab]
              have : mult E ((E a + E b) / 2) = 0 :=
                hoth _ (by rw [← ha]; exact mid_ne_left hneab hevab)
                  (by rw [← hb]; exact mid_ne_right hneab hevab) hmb
              omega
            · rw [mult_intMix_other E (by rw [ha]; exact hw0) (by rw [hb]; exact hwa) hwm]
              by_cases hwb : w = eb
              · subst hwb; omega
              · have := hoth w hw0 hwa hwb; omega
          exact hstep hab hneab hevab hp' hnb'
      have him := (hm (E i)).mpr (Finset.mem_image_of_mem E (Finset.mem_univ i))
      simp only [List.mem_cons, List.not_mem_nil, or_false] at him
      rcases him with h | h | h
      · exact absurd h hi_ne
      · exact hmix311 e₁ e₂ h01 h02 h12 (by omega) (by omega) (even_sub_symm (h ▸ hi_ev)) hall_m
      · exact hmix311 e₂ e₁ h02 h01 h12.symm (by omega) (by omega) (even_sub_symm (h ▸ hi_ev))
          (fun w h0 h2 h1 => hall_m w h0 h1 h2)
    · -- (2, 2, 1)!
      have hf0_2 : mult E e₀ = 2 := by omega
      have hf1_2 : mult E e₁ = 2 := by omega
      have hf2_1 : mult E e₂ = 1 := by omega
      by_cases h01e : Even (e₀ - e₁)
      · by_cases hmid2 : (e₀ + e₁) / 2 = e₂
        · -- e₀ + e₁ = 2 e₂, sum = 2 e₀ + 2 e₁ + e₂ = 5 e₂ = 0 ⇒ e₂ = 0, e₁ = -e₀!
          have h2m := two_mul_mid h01e
          have hEsum : (2 : ℤ) * e₀ + 2 * e₁ + e₂ = 0 := by
            have h := sum_eq_sum_mult E
            have hvs : vals E = {e₀, e₁, e₂} := by ext x; rw [← hm x]; simp
            rw [hsum, hvs, Finset.sum_insert (by simp [h01, h02]),
              Finset.sum_insert (by simp [h12]), Finset.sum_singleton, hf0_2, hf1_2, hf2_1] at h
            push_cast at h
            linarith
          have he2_0 : e₂ = 0 := by omega
          have he1_neg : e₁ = -e₀ := by omega
          refine mixable_of_paired_zero E e₀
            (Finset.univ.filter fun i => E i = e₀) (Finset.univ.filter fun i => E i = e₁)
            (by rw [Finset.disjoint_left]; intro i hi0 hi1
                exact h01 ((Finset.mem_filter.mp hi0).2.symm.trans (Finset.mem_filter.mp hi1).2))
            (by omega : mult E e₀ = mult E e₁)
            (fun i hi => (Finset.mem_filter.mp hi).2)
            (fun i hi => by rw [(Finset.mem_filter.mp hi).2, he1_neg])
            (fun i hi0 hi1 => by
              have hi := (hm (E i)).mpr (Finset.mem_image_of_mem E (Finset.mem_univ i))
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi0 hi1
              rcases hi with h | h | h
              · exact absurd h hi0
              · exact absurd h hi1
              · rw [h, he2_0])
        · obtain ⟨a, ha⟩ := exists_eq_of_mult_pos (by omega : 0 < mult E e₀)
          obtain ⟨b, hb⟩ := exists_eq_of_mult_pos (by omega : 0 < mult E e₁)
          have hab : a ≠ b := fun h => h01 (ha.symm.trans (h ▸ hb))
          have hneab : E a ≠ E b := by rw [ha, hb]; exact h01
          have hevab : Even (E a - E b) := by rw [ha, hb]; exact h01e
          have hp' := pIncong_of_nonSingleton hpinc hneab hevab (by rw [ha]; omega)
          have hnb' : NonBlocking 5 (intMix E a b) := by
            refine nonBlocking_of_mult_lt fun w => ?_
            by_cases hw0 : w = e₀
            · subst hw0; rw [← ha, mult_intMix_left E hab hneab hevab, ha]; omega
            by_cases hw1 : w = e₁
            · subst hw1; rw [← hb, mult_intMix_right E hab hneab hevab, hb]; omega
            by_cases hwm : w = (E a + E b) / 2
            · subst hwm; rw [mult_intMix_mid E hab hneab hevab]
              have : mult E ((E a + E b) / 2) = 0 :=
                hall_m _ (by rw [← ha]; exact mid_ne_left hneab hevab)
                  (by rw [← hb]; exact mid_ne_right hneab hevab) (by rw [ha, hb]; exact hmid2)
              omega
            · rw [mult_intMix_other E (by rw [ha]; exact hw0) (by rw [hb]; exact hw1) hwm]
              by_cases hw2 : w = e₂
              · subst hw2; omega
              · have := hall_m w hw0 hw1 hw2; omega
          exact hstep hab hneab hevab hp' hnb'
      · -- e₀, e₁ opposite parity ⇒ e₂ matches one of e₀, e₁
        have hmix221 : ∀ ea eb : ℤ, ea ≠ eb → ea ≠ e₂ → eb ≠ e₂ →
            mult E ea = 2 → mult E eb = 2 → Even (ea - e₂) →
            (∀ w, w ≠ ea → w ≠ eb → w ≠ e₂ → mult E w = 0) →
            Mixable 2 (fun i => (E i : ℚ)) := by
          intro ea eb hab' ha2 hb2 hfa hfb heva2 hoth
          obtain ⟨a, ha⟩ := exists_eq_of_mult_pos (by omega : 0 < mult E ea)
          obtain ⟨b, hb⟩ := exists_eq_of_mult_pos (by omega : 0 < mult E e₂)
          have hab : a ≠ b := fun h => ha2 (ha.symm.trans (h ▸ hb))
          have hneab : E a ≠ E b := by rw [ha, hb]; exact ha2
          have hevab : Even (E a - E b) := by rw [ha, hb]; exact heva2
          have hp' := pIncong_of_nonSingleton hpinc hneab hevab (by rw [ha]; omega)
          by_cases hmb : (E a + E b) / 2 = eb
          · have hle2 : (vals (intMix E a b)).card ≤ 2 := by
              refine card_vals_intMix_le_two_of E (x := ea) (y := eb) fun w hw => ?_
              by_cases hwa : w = ea; · exact Or.inl hwa
              by_cases hwb : w = eb; · exact Or.inr hwb
              by_cases hw2 : w = e₂
              · subst hw2; rw [← hb, mult_intMix_right E hab hneab hevab, hb] at hw; omega
              · rw [mult_intMix_other E (by rw [ha]; exact hwa) (by rw [hb]; exact hw2)
                  (by rw [hmb]; exact hwb)] at hw
                have := hoth w hwa hwb hw2; omega
            exact mixable_of_intMix hab hevab
              (mixable_of_card_vals_le_two (by omega) _ (by rw [intMix_sum E hab hevab, hsum]) hp' hle2)
          · have hnb' : NonBlocking 5 (intMix E a b) := by
              refine nonBlocking_of_mult_lt fun w => ?_
              by_cases hwa : w = ea
              · subst hwa; rw [← ha, mult_intMix_left E hab hneab hevab, ha]; omega
              by_cases hw2 : w = e₂
              · subst hw2; rw [← hb, mult_intMix_right E hab hneab hevab, hb]; omega
              by_cases hwm : w = (E a + E b) / 2
              · subst hwm; rw [mult_intMix_mid E hab hneab hevab]
                have : mult E ((E a + E b) / 2) = 0 :=
                  hoth _ (by rw [← ha]; exact mid_ne_left hneab hevab) hmb
                    (by rw [← hb]; exact mid_ne_right hneab hevab)
                omega
              · rw [mult_intMix_other E (by rw [ha]; exact hwa) (by rw [hb]; exact hw2) hwm]
                by_cases hwb : w = eb
                · subst hwb; omega
                · have := hoth w hwa hwb hw2; omega
            exact hstep hab hneab hevab hp' hnb'
        by_cases h02e : Even (e₀ - e₂)
        · exact hmix221 e₀ e₁ h01 h02 h12 hf0_2 hf1_2 h02e hall_m
        · exact hmix221 e₁ e₀ h01.symm h12 h02 hf1_2 hf0_2
            (even_sub_of_not_even_sub h01e h02e) (fun w h1 h0 h2 => hall_m w h0 h1 h2)

private lemma step_5_card4 {E : Fin 5 → ℤ}
    (hsum : ∑ i, E i = 0) (hpinc : PIncong 5 E) (_hnb : NonBlocking 5 E)
    (hstep : ∀ {a b : Fin 5}, a ≠ b → E a ≠ E b → Even (E a - E b) →
      PIncong 5 (intMix E a b) → NonBlocking 5 (intMix E a b) →
      Mixable 2 (fun i => (E i : ℚ)))
    (L : List ℤ) (hnodup : L.Nodup) (hlen : L.length = (vals E).card)
    (hmem : ∀ v, v ∈ L ↔ v ∈ vals E)
    (hpair : L.Pairwise (fun u v => mult E v ≤ mult E u)) (hlsum : (L.map (mult E)).sum = 5)
    (h4 : L.length = 4) : Mixable 2 (fun i => (E i : ℚ)) := by
  match L, h4, hnodup, hmem, hpair, hlsum with
  | [e₀, e₁, e₂, e₃], _, hnd, hm, hp, hs =>
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true] at hnd
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      List.Pairwise.nil, false_implies, implies_true, and_true] at hp
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hs
    have h01 : e₀ ≠ e₁ := hnd.1.1
    have h02 : e₀ ≠ e₂ := hnd.1.2.1
    have h03 : e₀ ≠ e₃ := hnd.1.2.2
    have h12 : e₁ ≠ e₂ := hnd.2.1.1
    have h13 : e₁ ≠ e₃ := hnd.2.1.2
    have h23 : e₂ ≠ e₃ := hnd.2.2
    have hf01 : mult E e₁ ≤ mult E e₀ := hp.1 e₁ (Or.inl rfl)
    have hf12 : mult E e₂ ≤ mult E e₁ := hp.2.1 e₂ (Or.inl rfl)
    have hf23 : mult E e₃ ≤ mult E e₂ := hp.2.2 e₃ rfl
    have hf3_pos : 1 ≤ mult E e₃ := by
      have := (mult_pos_iff E e₃).mpr ((hm e₃).mp (by simp)); omega
    have hf0_2 : mult E e₀ = 2 := by omega
    have hf1_1 : mult E e₁ = 1 := by omega
    have hf2_1 : mult E e₂ = 1 := by omega
    have hf3_1 : mult E e₃ = 1 := by omega
    have hall_m : ∀ w : ℤ, w ≠ e₀ → w ≠ e₁ → w ≠ e₂ → w ≠ e₃ → mult E w = 0 := fun w h0 h1 h2 h3 => by
      by_contra hne0
      have := (hm w).mpr ((mult_pos_iff E w).mp (by omega))
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      tauto
    -- Helper: mix e₀ with u (mult 1, same parity as e₀), knowing v, w are the other two singletons
    -- and if mid = x then some remaining value in E' has the same parity as x!
    have mix_e0_with : ∀ u v w : ℤ, e₀ ≠ u → e₀ ≠ v → e₀ ≠ w → u ≠ v → u ≠ w → v ≠ w →
        mult E u = 1 → mult E v = 1 → mult E w = 1 → Even (e₀ - u) →
        (∀ z, z ≠ e₀ → z ≠ u → z ≠ v → z ≠ w → mult E z = 0) →
        ((e₀ + u) / 2 = v → Even (e₀ - v) ∨ Even (w - v)) →
        ((e₀ + u) / 2 = w → Even (e₀ - w) ∨ Even (v - w)) →
        Mixable 2 (fun i => (E i : ℚ)) := by
      intro u v w h0u h0v h0w huv huw hvw hfu hfv hfw hev0u hoth hcondv hcondw
      obtain ⟨a, ha⟩ := exists_eq_of_mult_pos (by omega : 0 < mult E e₀)
      obtain ⟨b, hb⟩ := exists_eq_of_mult_pos (by omega : 0 < mult E u)
      have hab : a ≠ b := fun h => h0u (ha.symm.trans (h ▸ hb))
      have hneab : E a ≠ E b := by rw [ha, hb]; exact h0u
      have hevab : Even (E a - E b) := by rw [ha, hb]; exact hev0u
      have hp' := pIncong_of_nonSingleton hpinc hneab hevab (by rw [ha]; omega)
      have hnb' : NonBlocking 5 (intMix E a b) := by
        intro x hx
        have h0lt : mult (intMix E a b) e₀ = 1 := by
          rw [← ha, mult_intMix_left E hab hneab hevab, ha]; omega
        have hult : mult (intMix E a b) u = 0 := by
          rw [← hb, mult_intMix_right E hab hneab hevab, hb]; omega
        by_cases hxm : x = (E a + E b) / 2
        · subst hxm
          by_cases hmv : (E a + E b) / 2 = v
          · rcases hcondv (by rw [← ha, ← hb]; exact hmv) with he0v | hewv
            · obtain ⟨i, hi⟩ := exists_eq_of_mult_pos (by omega : 0 < mult (intMix E a b) e₀)
              exact ⟨i, by rw [hi, hmv]; exact h0v, by rw [hi, hmv]; exact he0v⟩
            · have hmw1 : mult (intMix E a b) w = 1 := by
                rw [mult_intMix_other E (by rw [ha]; exact h0w.symm) (by rw [hb]; exact huw.symm)
                  (by rw [hmv]; exact hvw.symm)]; exact hfw
              obtain ⟨i, hi⟩ := exists_eq_of_mult_pos (by omega : 0 < mult (intMix E a b) w)
              exact ⟨i, by rw [hi, hmv]; exact hvw.symm, by rw [hi, hmv]; exact hewv⟩
          · by_cases hmw : (E a + E b) / 2 = w
            · rcases hcondw (by rw [← ha, ← hb]; exact hmw) with he0w | hevw
              · obtain ⟨i, hi⟩ := exists_eq_of_mult_pos (by omega : 0 < mult (intMix E a b) e₀)
                exact ⟨i, by rw [hi, hmw]; exact h0w, by rw [hi, hmw]; exact he0w⟩
              · have hmv1 : mult (intMix E a b) v = 1 := by
                  rw [mult_intMix_other E (by rw [ha]; exact h0v.symm) (by rw [hb]; exact huv.symm)
                    (by rw [hmw]; exact hvw)]; exact hfv
                obtain ⟨i, hi⟩ := exists_eq_of_mult_pos (by omega : 0 < mult (intMix E a b) v)
                exact ⟨i, by rw [hi, hmw]; exact hvw, by rw [hi, hmw]; exact hevw⟩
            · rw [mult_intMix_mid E hab hneab hevab] at hx
              have : mult E ((E a + E b) / 2) = 0 :=
                hoth _ (by rw [← ha]; exact mid_ne_left hneab hevab)
                  (by rw [← hb]; exact mid_ne_right hneab hevab) hmv hmw
              omega
        · by_cases hx0 : x = e₀; · subst hx0; omega
          by_cases hxu : x = u; · subst hxu; omega
          rw [mult_intMix_other E (by rw [ha]; exact hx0) (by rw [hb]; exact hxu) hxm] at hx
          by_cases hxv : x = v; · subst hxv; omega
          by_cases hxw : x = w; · subst hxw; omega
          have := hoth x hx0 hxu hxv hxw; omega
      exact hstep hab hneab hevab hp' hnb'
    -- Subcase helper when TWO singletons u, v match e₀ (third is w)
    have case_two : ∀ u v w : ℤ, e₀ ≠ u → e₀ ≠ v → e₀ ≠ w → u ≠ v → u ≠ w → v ≠ w →
        mult E u = 1 → mult E v = 1 → mult E w = 1 → Even (e₀ - u) → Even (e₀ - v) →
        (∀ z, z ≠ e₀ → z ≠ u → z ≠ v → z ≠ w → mult E z = 0) →
        Mixable 2 (fun i => (E i : ℚ)) := by
      intro u v w h0u h0v h0w huv huw hvw hfu hfv hfw hev0u hev0v hoth
      by_cases hmu : (e₀ + u) / 2 ≠ w
      · exact mix_e0_with u v w h0u h0v h0w huv huw hvw hfu hfv hfw hev0u hoth
          (fun _ => Or.inl hev0v) (fun h => absurd h hmu)
      · push Not at hmu
        have hmv : (e₀ + v) / 2 ≠ w := by
          have ha := two_mul_mid hev0u; have hb := two_mul_mid hev0v; omega
        exact mix_e0_with v u w h0v h0u h0w huv.symm hvw huw hfv hfu hfw hev0v
          (fun z h0 hv hu hw => hoth z h0 hu hv hw)
          (fun _ => Or.inl hev0u) (fun h => absurd h hmv)
    by_cases h01e : Even (e₀ - e₁)
    · by_cases h02e : Even (e₀ - e₂)
      · exact case_two e₁ e₂ e₃ h01 h02 h03 h12 h13 h23 hf1_1 hf2_1 hf3_1 h01e h02e hall_m
      · by_cases h03e : Even (e₀ - e₃)
        · exact case_two e₁ e₃ e₂ h01 h03 h02 h13 h12 h23.symm hf1_1 hf3_1 hf2_1 h01e h03e
            (fun z h0 h1 h3 h2 => hall_m z h0 h1 h2 h3)
        · exact mix_e0_with e₁ e₂ e₃ h01 h02 h03 h12 h13 h23 hf1_1 hf2_1 hf3_1 h01e hall_m
            (fun _ => Or.inr (even_sub_symm (even_sub_of_not_even_sub h02e h03e)))
            (fun _ => Or.inr (even_sub_of_not_even_sub h02e h03e))
    · by_cases h02e : Even (e₀ - e₂)
      · by_cases h03e : Even (e₀ - e₃)
        · exact case_two e₂ e₃ e₁ h02 h03 h01 h23 h12.symm h13.symm hf2_1 hf3_1 hf1_1 h02e h03e
            (fun z h0 h2 h3 h1 => hall_m z h0 h1 h2 h3)
        · exact mix_e0_with e₂ e₁ e₃ h02 h01 h03 h12.symm h23 h13 hf2_1 hf1_1 hf3_1 h02e
            (fun z h0 h2 h1 h3 => hall_m z h0 h1 h2 h3)
            (fun _ => Or.inr (even_sub_symm (even_sub_of_not_even_sub h01e h03e)))
            (fun _ => Or.inr (even_sub_of_not_even_sub h01e h03e))
      · by_cases h03e : Even (e₀ - e₃)
        · exact mix_e0_with e₃ e₁ e₂ h03 h01 h02 h13.symm h23.symm h12 hf3_1 hf1_1 hf2_1 h03e
            (fun z h0 h3 h1 h2 => hall_m z h0 h1 h2 h3)
            (fun _ => Or.inr (even_sub_symm (even_sub_of_not_even_sub h01e h02e)))
            (fun _ => Or.inr (even_sub_of_not_even_sub h01e h02e))
        · -- Case 3: e₁, e₂, e₃ ALL have opposite parity to e₀!
          let S123 := Finset.univ.filter fun i : Fin 5 => E i ≠ e₀
          have hS123_card : S123.card = 3 := by
            have hcompl : S123 = Finset.univ \ (Finset.univ.filter fun i => E i = e₀) := by
              ext i; simp [S123]
            rw [hcompl, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
              Fintype.card_fin]
            change 5 - mult E e₀ = 3; omega
          obtain ⟨a, haS, hsafe_a⟩ := exists_safe_in_three_of_single_odd_prime (by omega)
            (by decide : Nat.Prime 5) (by decide) (dvd_refl 5)
            (fun q hq hq2 hq5 => odd_prime_dvd_5 hq hq2 hq5) hpinc (by omega : 3 ≤ S123.card)
          have hb_ex : (S123.erase a).Nonempty := by
            rw [← Finset.card_pos, Finset.card_erase_of_mem haS]; omega
          obtain ⟨b, hb⟩ := hb_ex
          have hba : b ≠ a := (Finset.mem_erase.mp hb).1
          have hbS : b ∈ S123 := (Finset.mem_erase.mp hb).2
          have hc_ex : ((S123.erase a).erase b).Nonempty := by
            rw [← Finset.card_pos, Finset.card_erase_of_mem hb, Finset.card_erase_of_mem haS]; omega
          obtain ⟨c, hc⟩ := hc_ex
          have hcb : c ≠ b := (Finset.mem_erase.mp hc).1
          have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
          have hcS : c ∈ S123 := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).2
          have ha0 : E a ≠ e₀ := (Finset.mem_filter.mp haS).2
          have hb0 : E b ≠ e₀ := (Finset.mem_filter.mp hbS).2
          have hc0 : E c ≠ e₀ := (Finset.mem_filter.mp hcS).2
          have hsingS : ∀ i j : Fin 5, E i ≠ e₀ → E j ≠ e₀ → i ≠ j → E i ≠ E j := by
            intro i j hi0 hj0 hij heq
            have hmi : mult E (E i) = 1 := by
              have := (hm (E i)).mpr (Finset.mem_image_of_mem E (Finset.mem_univ i))
              simp only [List.mem_cons, List.not_mem_nil, or_false] at this
              rcases this with h | h | h | h
              · exact absurd h hi0
              · rw [h]; exact hf1_1
              · rw [h]; exact hf2_1
              · rw [h]; exact hf3_1
            have hsub : ({i, j} : Finset (Fin 5)) ⊆ Finset.univ.filter (fun k => E k = E i) := by
              intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
              rcases hk with rfl | rfl <;> simp [heq]
            have h2 := Finset.card_le_card hsub; rw [Finset.card_pair hij] at h2
            change 2 ≤ mult E (E i) at h2; omega
          have hneab : E a ≠ E b := hsingS a b ha0 hb0 hba.symm
          have hneac : E a ≠ E c := hsingS a c ha0 hc0 hca.symm
          have hnebc : E b ≠ E c := hsingS b c hb0 hc0 hcb.symm
          have hnot_ev0 : ∀ i : Fin 5, E i ≠ e₀ → ¬ Even (e₀ - E i) := fun i hi => by
            have := (hm (E i)).mpr (Finset.mem_image_of_mem E (Finset.mem_univ i))
            simp only [List.mem_cons, List.not_mem_nil, or_false] at this
            rcases this with h | h | h | h
            · exact absurd h hi
            · rw [h]; exact h01e
            · rw [h]; exact h02e
            · rw [h]; exact h03e
          have hevab : Even (E a - E b) := even_sub_of_not_even_sub (hnot_ev0 a ha0) (hnot_ev0 b hb0)
          have hp' := hsafe_a b hba.symm hevab
          have hall_idx : ∀ i : Fin 5, E i = e₀ ∨ i = a ∨ i = b ∨ i = c := by
            intro i
            by_cases hi0 : E i = e₀; · exact Or.inl hi0
            have hS_eq : S123 = {a, b, c} := by
              refine Finset.eq_of_subset_of_card_le ?_ ?_ |>.symm
              · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl | rfl <;> assumption
              · rw [hS123_card, Finset.card_insert_of_notMem (by simp [hba.symm, hca.symm]),
                  Finset.card_pair hcb.symm]
            have hiS : i ∈ S123 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi0⟩
            rw [hS_eq] at hiS; simp only [Finset.mem_insert, Finset.mem_singleton] at hiS
            exact Or.inr hiS
          by_cases hm0c : (E a + E b) / 2 = e₀ ∨ (E a + E b) / 2 = E c
          · have hle2 : (vals (intMix E a b)).card ≤ 2 := by
              refine card_vals_intMix_le_two_of E (x := e₀) (y := E c) fun w hw => ?_
              obtain ⟨i, hi⟩ := exists_eq_of_mult_pos hw
              rcases hall_idx i with h0 | rfl | rfl | rfl
              · by_cases hia : i = a; · subst hia; exact absurd h0 ha0
                by_cases hib : i = b; · subst hib; exact absurd h0 hb0
                simp only [intMix, hia, hib, or_self, ↓reduceIte] at hi
                exact Or.inl (hi.symm.trans h0)
              · simp only [intMix, true_or, ↓reduceIte] at hi; rw [← hi]; exact hm0c
              · simp only [intMix, or_true, ↓reduceIte] at hi; rw [← hi]; exact hm0c
              · simp only [intMix, hca, hcb, or_self, ↓reduceIte] at hi; exact Or.inr hi.symm
            exact mixable_of_intMix hba.symm hevab
              (mixable_of_card_vals_le_two (by omega) _ (by rw [intMix_sum E hba.symm hevab, hsum]) hp' hle2)
          · push Not at hm0c
            have hnb' : NonBlocking 5 (intMix E a b) := by
              refine nonBlocking_of_mult_lt fun w => ?_
              by_cases hwa : w = E a
              · subst hwa; rw [mult_intMix_left E hba.symm hneab hevab]
                have : mult E (E a) = 1 := by
                  have := (hm (E a)).mpr (Finset.mem_image_of_mem E (Finset.mem_univ a))
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
                  rcases this with h | h | h | h
                  · exact absurd h ha0
                  · rw [h]; exact hf1_1
                  · rw [h]; exact hf2_1
                  · rw [h]; exact hf3_1
                omega
              by_cases hwb : w = E b
              · subst hwb; rw [mult_intMix_right E hba.symm hneab hevab]
                have : mult E (E b) = 1 := by
                  have := (hm (E b)).mpr (Finset.mem_image_of_mem E (Finset.mem_univ b))
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
                  rcases this with h | h | h | h
                  · exact absurd h hb0
                  · rw [h]; exact hf1_1
                  · rw [h]; exact hf2_1
                  · rw [h]; exact hf3_1
                omega
              by_cases hwm : w = (E a + E b) / 2
              · subst hwm; rw [mult_intMix_mid E hba.symm hneab hevab]
                have h0 : mult E ((E a + E b) / 2) = 0 := by
                  unfold mult; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                  intro i _ hi
                  rcases hall_idx i with h0 | rfl | rfl | rfl
                  · exact hm0c.1 (hi.symm.trans h0)
                  · exact mid_ne_left hneab hevab hi.symm
                  · exact mid_ne_right hneab hevab hi.symm
                  · exact hm0c.2 hi.symm
                omega
              · rw [mult_intMix_other E hwa hwb hwm]
                by_cases hw0 : w = e₀; · subst hw0; omega
                by_cases hwc : w = E c
                · subst hwc
                  have : mult E (E c) = 1 := by
                    have := (hm (E c)).mpr (Finset.mem_image_of_mem E (Finset.mem_univ c))
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
                    rcases this with h | h | h | h
                    · exact absurd h hc0
                    · rw [h]; exact hf1_1
                    · rw [h]; exact hf2_1
                    · rw [h]; exact hf3_1
                  omega
                · have h0 : mult E w = 0 := by
                    unfold mult; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                    intro i _ hi
                    rcases hall_idx i with h0 | rfl | rfl | rfl
                    · exact hw0 (hi.symm.trans h0)
                    · exact hwa hi.symm
                    · exact hwb hi.symm
                    · exact hwc hi.symm
                  omega
            exact hstep hba.symm hneab hevab hp' hnb'

private lemma step_5_card5 {E : Fin 5 → ℤ}
    (_hsum : ∑ i, E i = 0) (hpinc : PIncong 5 E) (_hnb : NonBlocking 5 E)
    (hstep : ∀ {a b : Fin 5}, a ≠ b → E a ≠ E b → Even (E a - E b) →
      PIncong 5 (intMix E a b) → NonBlocking 5 (intMix E a b) →
      Mixable 2 (fun i => (E i : ℚ)))
    (L : List ℤ) (_hnodup : L.Nodup) (hlen : L.length = (vals E).card)
    (_hmem : ∀ v, v ∈ L ↔ v ∈ vals E)
    (_hpair : L.Pairwise (fun u v => mult E v ≤ mult E u)) (_hlsum : (L.map (mult E)).sum = 5)
    (h5 : L.length = 5) : Mixable 2 (fun i => (E i : ℚ)) := by
  have hinj : Function.Injective E := by
    have hcard5 : (Finset.univ.image E).card = (Finset.univ : Finset (Fin 5)).card := by
      simp only [Finset.card_univ, Fintype.card_fin]
      change (vals E).card = 5; omega
    intro i j hij
    exact Finset.injOn_of_card_image_eq hcard5 (Finset.mem_univ i) (Finset.mem_univ j) hij
  have hmult1 : ∀ v : ℤ, mult E v ≤ 1 := fun v => by
    by_contra h
    obtain ⟨a, b, hab, ha, hb⟩ := exists_two_indices_of_two_le_mult (by omega : 2 ≤ mult E v)
    exact hab (hinj (ha.trans hb.symm))
  let Ev := Finset.univ.filter fun i : Fin 5 => Even (E i)
  let Od := Finset.univ.filter fun i : Fin 5 => ¬ Even (E i)
  have hEvOd : Ev.card + Od.card = 5 := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 5)))
      (p := fun i => Even (E i))
    simpa [Ev, Od] using h
  -- Majority parity class S has card ≥ 3, complement T = univ \ S has card ≤ 2
  obtain ⟨S, hS3, hSpar, hTpar⟩ : ∃ S : Finset (Fin 5), 3 ≤ S.card ∧
      (∀ i ∈ S, ∀ j ∈ S, Even (E i - E j)) ∧
      (∀ i ∉ S, ∀ j ∉ S, Even (E i - E j)) := by
    by_cases hEv3 : 3 ≤ Ev.card
    · refine ⟨Ev, hEv3, ?_, ?_⟩
      · intro i hi j hj
        exact (even_sub_iff _ _).mpr ⟨fun _ => (Finset.mem_filter.mp hj).2,
          fun _ => (Finset.mem_filter.mp hi).2⟩
      · intro i hi j hj
        simp only [Ev, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
        exact (even_sub_iff _ _).mpr ⟨fun h => absurd h hi, fun h => absurd h hj⟩
    · refine ⟨Od, by omega, ?_, ?_⟩
      · intro i hi j hj
        simp only [Od, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
        exact (even_sub_iff _ _).mpr ⟨fun h => absurd h hi, fun h => absurd h hj⟩
      · intro i hi j hj
        simp only [Od, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi hj
        exact (even_sub_iff _ _).mpr ⟨fun _ => hj, fun _ => hi⟩
  obtain ⟨a, haS, hsafe_a⟩ := exists_safe_in_three_of_single_odd_prime (by omega)
    (by decide : Nat.Prime 5) (by decide) (dvd_refl 5)
    (fun q hq hq2 hq5 => odd_prime_dvd_5 hq hq2 hq5) hpinc hS3
  have hSmax : S.card ≤ 5 := (Finset.card_le_univ S).trans (by simp)
  rcases (show S.card = 5 ∨ S.card = 4 ∨ S.card = 3 by omega) with hS5 | hS4 | hS3eq
  · -- Case 1: S.card = 5 (all 5 same parity)
    have herase_ne : (S.erase a).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem haS]; omega
    obtain ⟨b, hbmem, hbmin⟩ := Finset.exists_min_image (S.erase a)
      (fun j => (E j - E a).natAbs) herase_ne
    have hba : b ≠ a := (Finset.mem_erase.mp hbmem).1
    have hbS : b ∈ S := (Finset.mem_erase.mp hbmem).2
    have hneab : E a ≠ E b := fun h => hba.symm (hinj h)
    have hevab : Even (E a - E b) := hSpar a haS b hbS
    have hp' := hsafe_a b hba.symm hevab
    have hfresh : ∀ k : Fin 5, E k ≠ (E a + E b) / 2 := by
      intro k hk
      have hkS : k ∈ S := by
        have := Finset.eq_univ_of_card S (by simpa using hS5); rw [this]; exact Finset.mem_univ k
      have hka : k ≠ a := fun h => mid_ne_left hneab hevab (hk.symm.trans (h ▸ rfl))
      have hle := hbmin k (Finset.mem_erase.mpr ⟨hka, hkS⟩)
      have hm := two_mul_mid hevab
      have h1 : E b - E a = 2 * (E k - E a) := by omega
      have h2 : (E b - E a).natAbs = 2 * (E k - E a).natAbs := by rw [h1, Int.natAbs_mul]; simp
      have hpos : 0 < (E k - E a).natAbs := Int.natAbs_pos.mpr (sub_ne_zero.mpr (fun h => hka (hinj h)))
      omega
    have hnb' : NonBlocking 5 (intMix E a b) := by
      refine nonBlocking_of_mult_lt fun w => ?_
      by_cases hwa : w = E a
      · subst hwa; rw [mult_intMix_left E hba.symm hneab hevab]; have := hmult1 (E a); omega
      by_cases hwb : w = E b
      · subst hwb; rw [mult_intMix_right E hba.symm hneab hevab]; have := hmult1 (E b); omega
      by_cases hwm : w = (E a + E b) / 2
      · subst hwm; rw [mult_intMix_mid E hba.symm hneab hevab]
        have h0 : mult E ((E a + E b) / 2) = 0 := by
          unfold mult; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro k _; exact hfresh k
        omega
      · rw [mult_intMix_other E hwa hwb hwm]; have := hmult1 w; omega
    exact hstep hba.symm hneab hevab hp' hnb'
  · -- Case 2: S.card = 4, complement has 1 element t
    have hTc : (Finset.univ \ S).card = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨t, ht_eq⟩ := Finset.card_eq_one.mp hTc
    have ht_notS : t ∉ S := (Finset.mem_sdiff.mp (by rw [ht_eq]; simp)).2
    have hSea : (S.erase a).card = 3 := by rw [Finset.card_erase_of_mem haS]; omega
    obtain ⟨b₁, b₂, b₃, h12, h13, h23, hSeq⟩ := Finset.card_eq_three.mp hSea
    have hb1S : b₁ ∈ S := (Finset.mem_erase.mp (by rw [hSeq]; simp)).2
    have hb2S : b₂ ∈ S := (Finset.mem_erase.mp (by rw [hSeq]; simp)).2
    have hb3S : b₃ ∈ S := (Finset.mem_erase.mp (by rw [hSeq]; simp)).2
    have h1a : b₁ ≠ a := (Finset.mem_erase.mp (by rw [hSeq]; simp)).1
    have h2a : b₂ ≠ a := (Finset.mem_erase.mp (by rw [hSeq]; simp)).1
    have h3a : b₃ ≠ a := (Finset.mem_erase.mp (by rw [hSeq]; simp)).1
    have finish4 : ∀ b c₁ c₂ : Fin 5, b ≠ a → c₁ ≠ a → c₂ ≠ a → b ≠ c₁ → b ≠ c₂ → c₁ ≠ c₂ →
        b ∈ S → c₁ ∈ S → c₂ ∈ S → (E a + E b) / 2 ≠ E t →
        Mixable 2 (fun i => (E i : ℚ)) := by
      intro b c₁ c₂ hba hc1a hc2a hbc1 hbc2 hc12 hbS hc1S hc2S hmt
      have hneab : E a ≠ E b := fun h => hba.symm (hinj h)
      have hevab : Even (E a - E b) := hSpar a haS b hbS
      have hp' := hsafe_a b hba.symm hevab
      have hnb' : NonBlocking 5 (intMix E a b) := by
        intro x hx
        by_cases hxm : x = (E a + E b) / 2
        · subst hxm
          have hex_k : ∃ k : Fin 5, E k = (E a + E b) / 2 := by
            rw [mult_intMix_mid E hba.symm hneab hevab] at hx
            exact exists_eq_of_mult_pos (by omega)
          obtain ⟨k, hk⟩ := hex_k
          have hkS : k ∈ S := by
            by_contra hknS
            have hkt : k = t := by
              have : k ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hknS⟩
              rw [ht_eq, Finset.mem_singleton] at this; exact this
            exact hmt (hk.symm.trans (hkt ▸ rfl))
          have hka : k ≠ a := fun h => mid_ne_left hneab hevab (hk.symm.trans (h ▸ rfl))
          have hkb : k ≠ b := fun h => mid_ne_right hneab hevab (hk.symm.trans (h ▸ rfl))
          by_cases hkc1 : k = c₁
          · refine ⟨c₂, ?_, ?_⟩
            · simp only [intMix, hc2a, hbc2.symm, or_self, ↓reduceIte]
              rw [← hk, hkc1]; exact fun h => hc12.symm (hinj h)
            · simp only [intMix, hc2a, hbc2.symm, or_self, ↓reduceIte]
              rw [← hk]; exact hSpar c₂ hc2S k hkS
          · refine ⟨c₁, ?_, ?_⟩
            · simp only [intMix, hc1a, hbc1.symm, or_self, ↓reduceIte]
              rw [← hk]; exact fun h => hkc1 (hinj h).symm
            · simp only [intMix, hc1a, hbc1.symm, or_self, ↓reduceIte]
              rw [← hk]; exact hSpar c₁ hc1S k hkS
        · by_cases hxa : x = E a
          · subst hxa; rw [mult_intMix_left E hba.symm hneab hevab] at hx; have := hmult1 (E a); omega
          by_cases hxb : x = E b
          · subst hxb; rw [mult_intMix_right E hba.symm hneab hevab] at hx; have := hmult1 (E b); omega
          rw [mult_intMix_other E hxa hxb hxm] at hx; have := hmult1 x; omega
      exact hstep hba.symm hneab hevab hp' hnb'
    by_cases hm1 : (E a + E b₁) / 2 ≠ E t
    · exact finish4 b₁ b₂ b₃ h1a h2a h3a h12 h13 h23 hb1S hb2S hb3S hm1
    · push Not at hm1
      have hm2 : (E a + E b₂) / 2 ≠ E t := by
        have hA := two_mul_mid (hSpar a haS b₁ hb1S)
        have hB := two_mul_mid (hSpar a haS b₂ hb2S)
        have hE12 : E b₁ ≠ E b₂ := fun h => h12 (hinj h)
        omega
      exact finish4 b₂ b₁ b₃ h2a h1a h3a h12.symm h23 h13 hb2S hb1S hb3S hm2
  · -- Case 3: S.card = 3, complement T has 2 elements t₁, t₂
    have hTc : (Finset.univ \ S).card = 2 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨t₁, t₂, ht12, ht_eq⟩ := Finset.card_eq_two.mp hTc
    have ht1_notS : t₁ ∉ S := (Finset.mem_sdiff.mp (by rw [ht_eq]; simp)).2
    have ht2_notS : t₂ ∉ S := (Finset.mem_sdiff.mp (by rw [ht_eq]; simp)).2
    have hSea : (S.erase a).card = 2 := by rw [Finset.card_erase_of_mem haS]; omega
    obtain ⟨b₁, b₂, h12, hSeq⟩ := Finset.card_eq_two.mp hSea
    have hb1S : b₁ ∈ S := (Finset.mem_erase.mp (by rw [hSeq]; simp)).2
    have hb2S : b₂ ∈ S := (Finset.mem_erase.mp (by rw [hSeq]; simp)).2
    have h1a : b₁ ≠ a := (Finset.mem_erase.mp (by rw [hSeq]; simp)).1
    have h2a : b₂ ≠ a := (Finset.mem_erase.mp (by rw [hSeq]; simp)).1
    have finish3 : ∀ b b' : Fin 5, b ≠ a → b' ≠ a → b ≠ b' → b ∈ S → b' ∈ S →
        (E b - E a).natAbs ≤ (E b' - E a).natAbs → Mixable 2 (fun i => (E i : ℚ)) := by
      intro b b' hba hb'a hbb' hbS hb'S hle
      have hneab : E a ≠ E b := fun h => hba.symm (hinj h)
      have hevab : Even (E a - E b) := hSpar a haS b hbS
      have hmid_ne_b' : (E a + E b) / 2 ≠ E b' := by
        have hm := two_mul_mid hevab
        intro heq
        have h1 : E b - E a = 2 * (E b' - E a) := by omega
        have h2 : (E b - E a).natAbs = 2 * (E b' - E a).natAbs := by rw [h1, Int.natAbs_mul]; simp
        have hpos : 0 < (E b' - E a).natAbs := Int.natAbs_pos.mpr (sub_ne_zero.mpr (fun h => hb'a (hinj h)))
        omega
      have hp' := hsafe_a b hba.symm hevab
      have hnb' : NonBlocking 5 (intMix E a b) := by
        intro x hx
        by_cases hxm : x = (E a + E b) / 2
        · subst hxm
          have hex_k : ∃ k : Fin 5, E k = (E a + E b) / 2 := by
            rw [mult_intMix_mid E hba.symm hneab hevab] at hx
            exact exists_eq_of_mult_pos (by omega)
          obtain ⟨k, hk⟩ := hex_k
          have hk_notS : k ∉ S := by
            intro hkS
            have hka : k ≠ a := fun h => mid_ne_left hneab hevab (hk.symm.trans (h ▸ rfl))
            have hkb : k ≠ b := fun h => mid_ne_right hneab hevab (hk.symm.trans (h ▸ rfl))
            have hk_in : k ∈ S.erase a := Finset.mem_erase.mpr ⟨hka, hkS⟩
            have hS_eq' : S.erase a = {b, b'} := by
              refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
              · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl
                · exact Finset.mem_erase.mpr ⟨hba, hbS⟩
                · exact Finset.mem_erase.mpr ⟨hb'a, hb'S⟩
              · rw [hSea, Finset.card_pair hbb']
            rw [hS_eq'] at hk_in
            simp only [Finset.mem_insert, Finset.mem_singleton] at hk_in
            rcases hk_in with rfl | rfl
            · exact hkb rfl
            · exact hmid_ne_b' hk.symm
          have hkT : k ∈ ({t₁, t₂} : Finset (Fin 5)) := by
            rw [← ht_eq]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hk_notS⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hkT
          have ht1a : t₁ ≠ a := fun h => ht1_notS (h ▸ haS)
          have ht1b : t₁ ≠ b := fun h => ht1_notS (h ▸ hbS)
          have ht2a : t₂ ≠ a := fun h => ht2_notS (h ▸ haS)
          have ht2b : t₂ ≠ b := fun h => ht2_notS (h ▸ hbS)
          rcases hkT with hkt1 | hkt2
          · refine ⟨t₂, ?_, ?_⟩
            · simp only [intMix, ht2a, ht2b, or_self, ↓reduceIte]
              rw [← hk, hkt1]; exact fun h => ht12.symm (hinj h)
            · simp only [intMix, ht2a, ht2b, or_self, ↓reduceIte]
              rw [← hk, hkt1]; exact hTpar t₂ ht2_notS t₁ ht1_notS
          · refine ⟨t₁, ?_, ?_⟩
            · simp only [intMix, ht1a, ht1b, or_self, ↓reduceIte]
              rw [← hk, hkt2]; exact fun h => ht12 (hinj h)
            · simp only [intMix, ht1a, ht1b, or_self, ↓reduceIte]
              rw [← hk, hkt2]; exact hTpar t₁ ht1_notS t₂ ht2_notS
        · by_cases hxa : x = E a
          · subst hxa; rw [mult_intMix_left E hba.symm hneab hevab] at hx; have := hmult1 (E a); omega
          by_cases hxb : x = E b
          · subst hxb; rw [mult_intMix_right E hba.symm hneab hevab] at hx; have := hmult1 (E b); omega
          rw [mult_intMix_other E hxa hxb hxm] at hx; have := hmult1 x; omega
      exact hstep hba.symm hneab hevab hp' hnb'
    by_cases hle : (E b₁ - E a).natAbs ≤ (E b₂ - E a).natAbs
    · exact finish3 b₁ b₂ h1a h2a h12 hb1S hb2S hle
    · exact finish3 b₂ b₁ h2a h1a h12.symm hb2S hb1S (by omega)


private lemma mixable_of_inv_5 :
    ∀ (M : ℕ) (E : Fin 5 → ℤ), psi E ≤ M → ∑ i, E i = 0 → PIncong 5 E →
      NonBlocking 5 E → Mixable 2 (fun i => (E i : ℚ)) := by
  intro M
  induction M with
  | zero =>
    intro E hpsi _ _ _
    refine ⟨fun i => (E i : ℚ), Relation.ReflTransGen.refl, fun i j => ?_⟩
    have h0 : ∀ k : Fin 5, E k = 0 := fun k => by
      have hk : (E k * E k).natAbs = 0 := by
        have hle := Finset.single_le_sum (f := fun i : Fin 5 => (E i * E i).natAbs)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
        change psi E ≤ 0 at hpsi; unfold psi at hpsi; omega
      exact mul_self_eq_zero.mp (Int.natAbs_eq_zero.mp hk)
    dsimp only; rw [h0 i, h0 j]
  | succ M ih =>
    intro E hpsi hsum hpinc hnb
    by_cases hcard2 : (vals E).card ≤ 2
    · exact mixable_of_card_vals_le_two (by omega) E hsum hpinc hcard2
    have hstep : ∀ {a b : Fin 5}, a ≠ b → E a ≠ E b → Even (E a - E b) →
        PIncong 5 (intMix E a b) → NonBlocking 5 (intMix E a b) →
        Mixable 2 (fun i => (E i : ℚ)) := fun {a b} hab hne hev hp' hnb' =>
      mixable_of_intMix hab hev (ih (intMix E a b)
        (Nat.le_of_lt_succ ((intMix_psi_lt E hab hne hev).trans_le hpsi))
        (by rw [intMix_sum E hab hev, hsum]) hp' hnb')
    obtain ⟨L, hnodup, hlen, hmem, hpair, hlsum⟩ := sorted_vals E
    have hLmax : L.length ≤ 5 := by
      rw [hlen]; exact (Finset.card_image_le).trans (by simp)
    rcases (show L.length = 3 ∨ L.length = 4 ∨ L.length = 5 by omega) with h3 | h4 | h5
    · exact step_5_card3 hsum hpinc hnb hstep L hnodup hlen hmem hpair hlsum h3
    · exact step_5_card4 hsum hpinc hnb hstep L hnodup hlen hmem hpair hlsum h4
    · exact step_5_card5 hsum hpinc hnb hstep L hnodup hlen hmem hpair hlsum h5

private lemma step_6_card3 {E : Fin 6 → ℤ}
    (hsum : ∑ i, E i = 0) (hpinc : PIncong 6 E) (hnb : NonBlocking 6 E)
    (hstep : ∀ {a b : Fin 6}, a ≠ b → E a ≠ E b → Even (E a - E b) →
      PIncong 6 (intMix E a b) → NonBlocking 6 (intMix E a b) →
      Mixable 2 (fun i => (E i : ℚ)))
    (L : List ℤ) (hnodup : L.Nodup) (hlen : L.length = (vals E).card)
    (hmem : ∀ v, v ∈ L ↔ v ∈ vals E)
    (hpair : L.Pairwise (fun u v => mult E v ≤ mult E u)) (hlsum : (L.map (mult E)).sum = 6)
    (h3 : L.length = 3) : Mixable 2 (fun i => (E i : ℚ)) := by
  match L, h3, hnodup, hmem, hpair, hlsum with
  | [e₀, e₁, e₂], _, hnd, hm, hp, hs =>
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true] at hnd
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      List.Pairwise.nil, false_implies, implies_true, and_true] at hp
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hs
    have h01 : e₀ ≠ e₁ := hnd.1.1
    have h02 : e₀ ≠ e₂ := hnd.1.2
    have h12 : e₁ ≠ e₂ := hnd.2
    have hf01 : mult E e₁ ≤ mult E e₀ := hp.1 e₁ (Or.inl rfl)
    have hf12 : mult E e₂ ≤ mult E e₁ := hp.2 e₂ rfl
    have hf2_pos : 1 ≤ mult E e₂ := by
      have := (mult_pos_iff E e₂).mpr ((hm e₂).mp (by simp)); omega
    have hall_m : ∀ w : ℤ, w ≠ e₀ → w ≠ e₁ → w ≠ e₂ → mult E w = 0 := fun w h0 h1 h2 => by
      by_contra hne0
      have := (hm w).mpr ((mult_pos_iff E w).mp (by omega))
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this; tauto
    rcases (show mult E e₀ = 4 ∨ mult E e₀ = 3 ∨ mult E e₀ = 2 by omega) with hf0_4 | hf0_3 | hf0_2
    · -- (4, 1, 1)
      obtain ⟨i, hi_ne, hi_ev⟩ := hnb e₀ hf0_4
      have hmix411 : ∀ ea eb : ℤ, e₀ ≠ ea → e₀ ≠ eb → ea ≠ eb →
          mult E ea = 1 → mult E eb = 1 → Even (e₀ - ea) →
          (∀ w, w ≠ e₀ → w ≠ ea → w ≠ eb → mult E w = 0) →
          Mixable 2 (fun i => (E i : ℚ)) := by
        intro ea eb h0a h0b hab' hfa hfb hev0a hoth
        obtain ⟨a, ha⟩ := exists_eq_of_mult_pos (by omega : 0 < mult E e₀)
        obtain ⟨b, hb⟩ := exists_eq_of_mult_pos (by omega : 0 < mult E ea)
        have hab : a ≠ b := fun h => h0a (ha.symm.trans (h ▸ hb))
        have hneab : E a ≠ E b := by rw [ha, hb]; exact h0a
        have hevab : Even (E a - E b) := by rw [ha, hb]; exact hev0a
        have hp' := pIncong_of_nonSingleton hpinc hneab hevab (by rw [ha]; omega)
        by_cases hmb : (E a + E b) / 2 = eb
        · have hle2 : (vals (intMix E a b)).card ≤ 2 := by
            refine card_vals_intMix_le_two_of E (x := e₀) (y := eb) fun w hw => ?_
            by_cases hw0 : w = e₀; · exact Or.inl hw0
            by_cases hwb : w = eb; · exact Or.inr hwb
            by_cases hwa : w = ea
            · subst hwa; rw [← hb, mult_intMix_right E hab hneab hevab, hb] at hw; omega
            · rw [mult_intMix_other E (by rw [ha]; exact hw0) (by rw [hb]; exact hwa)
                (by rw [hmb]; exact hwb)] at hw
              have := hoth w hw0 hwa hwb; omega
          exact mixable_of_intMix hab hevab
            (mixable_of_card_vals_le_two (by omega) _ (by rw [intMix_sum E hab hevab, hsum]) hp' hle2)
        · have hnb' : NonBlocking 6 (intMix E a b) := by
            refine nonBlocking_of_mult_lt fun w => ?_
            by_cases hw0 : w = e₀
            · subst hw0; rw [← ha, mult_intMix_left E hab hneab hevab, ha]; omega
            by_cases hwa : w = ea
            · subst hwa; rw [← hb, mult_intMix_right E hab hneab hevab, hb]; omega
            by_cases hwm : w = (E a + E b) / 2
            · subst hwm; rw [mult_intMix_mid E hab hneab hevab]
              have : mult E ((E a + E b) / 2) = 0 :=
                hoth _ (by rw [← ha]; exact mid_ne_left hneab hevab)
                  (by rw [← hb]; exact mid_ne_right hneab hevab) hmb
              omega
            · rw [mult_intMix_other E (by rw [ha]; exact hw0) (by rw [hb]; exact hwa) hwm]
              by_cases hwb : w = eb; · subst hwb; omega
              · have := hoth w hw0 hwa hwb; omega
          exact hstep hab hneab hevab hp' hnb'
      have him := (hm (E i)).mpr (Finset.mem_image_of_mem E (Finset.mem_univ i))
      simp only [List.mem_cons, List.not_mem_nil, or_false] at him
      rcases him with h | h | h
      · exact absurd h hi_ne
      · exact hmix411 e₁ e₂ h01 h02 h12 (by omega) (by omega) (even_sub_symm (h ▸ hi_ev)) hall_m
      · exact hmix411 e₂ e₁ h02 h01 h12.symm (by omega) (by omega) (even_sub_symm (h ▸ hi_ev))
          (fun w h0 h2 h1 => hall_m w h0 h1 h2)
    · -- (3, 2, 1)
      have hf1_2 : mult E e₁ = 2 := by omega
      have hf2_1 : mult E e₂ = 1 := by omega
      by_cases h01e : Even (e₀ - e₁)
      · obtain ⟨a, ha⟩ := exists_eq_of_mult_pos (by omega : 0 < mult E e₀)
        obtain ⟨b, hb⟩ := exists_eq_of_mult_pos (by omega : 0 < mult E e₁)
        have hab : a ≠ b := fun h => h01 (ha.symm.trans (h ▸ hb))
        have hneab : E a ≠ E b := by rw [ha, hb]; exact h01
        have hevab : Even (E a - E b) := by rw [ha, hb]; exact h01e
        have hp' := pIncong_of_nonSingleton hpinc hneab hevab (by rw [ha]; omega)
        have hnb' : NonBlocking 6 (intMix E a b) := by
          refine nonBlocking_of_mult_lt fun w => ?_
          by_cases hw0 : w = e₀
          · subst hw0; rw [← ha, mult_intMix_left E hab hneab hevab, ha]; omega
          by_cases hw1 : w = e₁
          · subst hw1; rw [← hb, mult_intMix_right E hab hneab hevab, hb]; omega
          by_cases hwm : w = (E a + E b) / 2
          · subst hwm; rw [mult_intMix_mid E hab hneab hevab]
            by_cases hm2 : (E a + E b) / 2 = e₂
            · rw [hm2]; omega
            · have := hall_m ((E a + E b) / 2) (by rw [← ha]; exact mid_ne_left hneab hevab)
                (by rw [← hb]; exact mid_ne_right hneab hevab) hm2; omega
          · rw [mult_intMix_other E (by rw [ha]; exact hw0) (by rw [hb]; exact hw1) hwm]
            by_cases hw2 : w = e₂; · subst hw2; omega
            · have := hall_m w hw0 hw1 hw2; omega
        exact hstep hab hneab hevab hp' hnb'
      · by_cases h02e : Even (e₀ - e₂)
        · obtain ⟨a, ha⟩ := exists_eq_of_mult_pos (by omega : 0 < mult E e₀)
          obtain ⟨b, hb⟩ := exists_eq_of_mult_pos (by omega : 0 < mult E e₂)
          have hab : a ≠ b := fun h => h02 (ha.symm.trans (h ▸ hb))
          have hneab : E a ≠ E b := by rw [ha, hb]; exact h02
          have hevab : Even (E a - E b) := by rw [ha, hb]; exact h02e
          have hp' := pIncong_of_nonSingleton hpinc hneab hevab (by rw [ha]; omega)
          by_cases hm1 : (E a + E b) / 2 = e₁
          · have hle2 : (vals (intMix E a b)).card ≤ 2 := by
              refine card_vals_intMix_le_two_of E (x := e₀) (y := e₁) fun w hw => ?_
              by_cases hw0 : w = e₀; · exact Or.inl hw0
              by_cases hw1 : w = e₁; · exact Or.inr hw1
              by_cases hw2 : w = e₂
              · subst hw2; rw [← hb, mult_intMix_right E hab hneab hevab, hb] at hw; omega
              · rw [mult_intMix_other E (by rw [ha]; exact hw0) (by rw [hb]; exact hw2)
                  (by rw [hm1]; exact hw1)] at hw
                have := hall_m w hw0 hw1 hw2; omega
            exact mixable_of_intMix hab hevab
              (mixable_of_card_vals_le_two (by omega) _ (by rw [intMix_sum E hab hevab, hsum]) hp' hle2)
          · have hnb' : NonBlocking 6 (intMix E a b) := by
              refine nonBlocking_of_mult_lt fun w => ?_
              by_cases hw0 : w = e₀
              · subst hw0; rw [← ha, mult_intMix_left E hab hneab hevab, ha]; omega
              by_cases hw2 : w = e₂
              · subst hw2; rw [← hb, mult_intMix_right E hab hneab hevab, hb]; omega
              by_cases hwm : w = (E a + E b) / 2
              · subst hwm; rw [mult_intMix_mid E hab hneab hevab]
                have := hall_m ((E a + E b) / 2) (by rw [← ha]; exact mid_ne_left hneab hevab)
                  hm1 (by rw [← hb]; exact mid_ne_right hneab hevab); omega
              · rw [mult_intMix_other E (by rw [ha]; exact hw0) (by rw [hb]; exact hw2) hwm]
                by_cases hw1 : w = e₁; · subst hw1; omega
                · have := hall_m w hw0 hw1 hw2; omega
            exact hstep hab hneab hevab hp' hnb'
        · -- Mix e₁ and e₂!
          have h12e := even_sub_of_not_even_sub h01e h02e
          obtain ⟨a, ha⟩ := exists_eq_of_mult_pos (by omega : 0 < mult E e₁)
          obtain ⟨b, hb⟩ := exists_eq_of_mult_pos (by omega : 0 < mult E e₂)
          have hab : a ≠ b := fun h => h12 (ha.symm.trans (h ▸ hb))
          have hneab : E a ≠ E b := by rw [ha, hb]; exact h12
          have hevab : Even (E a - E b) := by rw [ha, hb]; exact h12e
          have hp' := pIncong_of_nonSingleton hpinc hneab hevab (by rw [ha]; omega)
          by_cases hm0 : (E a + E b) / 2 = e₀
          · have hle2 : (vals (intMix E a b)).card ≤ 2 := by
              refine card_vals_intMix_le_two_of E (x := e₀) (y := e₁) fun w hw => ?_
              by_cases hw0 : w = e₀; · exact Or.inl hw0
              by_cases hw1 : w = e₁; · exact Or.inr hw1
              by_cases hw2 : w = e₂
              · subst hw2; rw [← hb, mult_intMix_right E hab hneab hevab, hb] at hw; omega
              · rw [mult_intMix_other E (by rw [ha]; exact hw1) (by rw [hb]; exact hw2)
                  (by rw [hm0]; exact hw0)] at hw
                have := hall_m w hw0 hw1 hw2; omega
            exact mixable_of_intMix hab hevab
              (mixable_of_card_vals_le_two (by omega) _ (by rw [intMix_sum E hab hevab, hsum]) hp' hle2)
          · have hnb' : NonBlocking 6 (intMix E a b) := by
              refine nonBlocking_of_mult_lt fun w => ?_
              by_cases hw1 : w = e₁
              · subst hw1; rw [← ha, mult_intMix_left E hab hneab hevab, ha]; omega
              by_cases hw2 : w = e₂
              · subst hw2; rw [← hb, mult_intMix_right E hab hneab hevab, hb]; omega
              by_cases hwm : w = (E a + E b) / 2
              · subst hwm; rw [mult_intMix_mid E hab hneab hevab]
                have := hall_m ((E a + E b) / 2) hm0 (by rw [← ha]; exact mid_ne_left hneab hevab)
                  (by rw [← hb]; exact mid_ne_right hneab hevab); omega
              · rw [mult_intMix_other E (by rw [ha]; exact hw1) (by rw [hb]; exact hw2) hwm]
                by_cases hw0 : w = e₀; · subst hw0; omega
                · have := hall_m w hw0 hw1 hw2; omega
            exact hstep hab hneab hevab hp' hnb'
    · -- (2, 2, 2)
      have hf1_2 : mult E e₁ = 2 := by omega
      have hf2_2 : mult E e₂ = 2 := by omega
      have hmix222 : ∀ ea eb ec : ℤ, ea ≠ eb → ea ≠ ec → eb ≠ ec →
          mult E ea = 2 → mult E eb = 2 → mult E ec = 2 → Even (ea - eb) →
          (∀ w, w ≠ ea → w ≠ eb → w ≠ ec → mult E w = 0) →
          Mixable 2 (fun i => (E i : ℚ)) := by
        intro ea eb ec hab' hac hbc hfa hfb hfc hevab' hoth
        by_cases hmc : (ea + eb) / 2 = ec
        · have h2m := two_mul_mid hevab'
          have hEsum : (2 : ℤ) * ea + 2 * eb + 2 * ec = 0 := by
            have h := sum_eq_sum_mult E
            have hvs : vals E = {ea, eb, ec} := by
              ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
              constructor
              · intro hx; by_contra h; push Not at h
                have := hoth x h.1 h.2.1 h.2.2
                have := (mult_pos_iff E x).mpr hx; omega
              · rintro (rfl | rfl | rfl) <;> exact (mult_pos_iff E _).mp (by omega)
            rw [hsum, hvs, Finset.sum_insert (by simp [hab', hac]),
              Finset.sum_insert (by simp [hbc]), Finset.sum_singleton, hfa, hfb, hfc] at h
            push_cast at h
            linarith
          have hec0 : ec = 0 := by omega
          have heb_neg : eb = -ea := by omega
          refine mixable_of_paired_zero E ea
            (Finset.univ.filter fun i => E i = ea) (Finset.univ.filter fun i => E i = eb)
            (by rw [Finset.disjoint_left]; intro i hi1 hi2
                exact hab' ((Finset.mem_filter.mp hi1).2.symm.trans (Finset.mem_filter.mp hi2).2))
            (by omega : mult E ea = mult E eb)
            (fun i hi => (Finset.mem_filter.mp hi).2)
            (fun i hi => by rw [(Finset.mem_filter.mp hi).2, heb_neg])
            (fun i hi1 hi2 => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
              by_cases hic : E i = ec
              · rw [hic, hec0]
              · have := hoth (E i) hi1 hi2 hic
                have := (mult_pos_iff E (E i)).mpr (Finset.mem_image_of_mem E (Finset.mem_univ i))
                omega)
        · obtain ⟨a, ha⟩ := exists_eq_of_mult_pos (by omega : 0 < mult E ea)
          obtain ⟨b, hb⟩ := exists_eq_of_mult_pos (by omega : 0 < mult E eb)
          have hab : a ≠ b := fun h => hab' (ha.symm.trans (h ▸ hb))
          have hneab : E a ≠ E b := by rw [ha, hb]; exact hab'
          have hevab : Even (E a - E b) := by rw [ha, hb]; exact hevab'
          have hp' := pIncong_of_nonSingleton hpinc hneab hevab (by rw [ha]; omega)
          have hnb' : NonBlocking 6 (intMix E a b) := by
            refine nonBlocking_of_mult_lt fun w => ?_
            by_cases hwa : w = ea
            · subst hwa; rw [← ha, mult_intMix_left E hab hneab hevab, ha]; omega
            by_cases hwb : w = eb
            · subst hwb; rw [← hb, mult_intMix_right E hab hneab hevab, hb]; omega
            by_cases hwm : w = (E a + E b) / 2
            · subst hwm; rw [mult_intMix_mid E hab hneab hevab]
              have := hoth ((E a + E b) / 2) (by rw [← ha]; exact mid_ne_left hneab hevab)
                (by rw [← hb]; exact mid_ne_right hneab hevab) (by rw [ha, hb]; exact hmc); omega
            · rw [mult_intMix_other E (by rw [ha]; exact hwa) (by rw [hb]; exact hwb) hwm]
              by_cases hwc : w = ec; · subst hwc; omega
              · have := hoth w hwa hwb hwc; omega
          exact hstep hab hneab hevab hp' hnb'
      by_cases h01e : Even (e₀ - e₁)
      · exact hmix222 e₀ e₁ e₂ h01 h02 h12 hf0_2 hf1_2 hf2_2 h01e hall_m
      · by_cases h02e : Even (e₀ - e₂)
        · exact hmix222 e₀ e₂ e₁ h02 h01 h12.symm hf0_2 hf2_2 hf1_2 h02e
            (fun w h0 h2 h1 => hall_m w h0 h1 h2)
        · exact hmix222 e₁ e₂ e₀ h12 h01.symm h02.symm hf1_2 hf2_2 hf0_2
            (even_sub_of_not_even_sub h01e h02e) (fun w h1 h2 h0 => hall_m w h0 h1 h2)

private lemma step_6_card4 {E : Fin 6 → ℤ}
    (hsum : ∑ i, E i = 0) (hpinc : PIncong 6 E) (_hnb : NonBlocking 6 E)
    (hstep : ∀ {a b : Fin 6}, a ≠ b → E a ≠ E b → Even (E a - E b) →
      PIncong 6 (intMix E a b) → NonBlocking 6 (intMix E a b) →
      Mixable 2 (fun i => (E i : ℚ)))
    (L : List ℤ) (hnodup : L.Nodup) (hlen : L.length = (vals E).card)
    (hmem : ∀ v, v ∈ L ↔ v ∈ vals E)
    (hpair : L.Pairwise (fun u v => mult E v ≤ mult E u)) (hlsum : (L.map (mult E)).sum = 6)
    (h4 : L.length = 4) : Mixable 2 (fun i => (E i : ℚ)) := by
  match L, h4, hnodup, hmem, hpair, hlsum with
  | [e₀, e₁, e₂, e₃], _, hnd, hm, hp, hs =>
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true] at hnd
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      List.Pairwise.nil, false_implies, implies_true, and_true] at hp
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hs
    have h01 : e₀ ≠ e₁ := hnd.1.1
    have h02 : e₀ ≠ e₂ := hnd.1.2.1
    have h03 : e₀ ≠ e₃ := hnd.1.2.2
    have h12 : e₁ ≠ e₂ := hnd.2.1.1
    have h13 : e₁ ≠ e₃ := hnd.2.1.2
    have h23 : e₂ ≠ e₃ := hnd.2.2
    have hf01 : mult E e₁ ≤ mult E e₀ := hp.1 e₁ (Or.inl rfl)
    have hf12 : mult E e₂ ≤ mult E e₁ := hp.2.1 e₂ (Or.inl rfl)
    have hf23 : mult E e₃ ≤ mult E e₂ := hp.2.2 e₃ rfl
    have hf3_pos : 1 ≤ mult E e₃ := by
      have := (mult_pos_iff E e₃).mpr ((hm e₃).mp (by simp)); omega
    have hall_m : ∀ w : ℤ, w ≠ e₀ → w ≠ e₁ → w ≠ e₂ → w ≠ e₃ → mult E w = 0 := fun w h0 h1 h2 h3 => by
      by_contra hne0
      have := (hm w).mpr ((mult_pos_iff E w).mp (by omega))
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this; tauto
    by_cases hf0_3 : mult E e₀ = 3
    · -- (3, 1, 1, 1)
      have hf1_1 : mult E e₁ = 1 := by omega
      have hf2_1 : mult E e₂ = 1 := by omega
      have hf3_1 : mult E e₃ = 1 := by omega
      have mix3111 : ∀ u : ℤ, e₀ ≠ u → mult E u = 1 → Even (e₀ - u) →
          Mixable 2 (fun i => (E i : ℚ)) := by
        intro u h0u hfu hev0u
        obtain ⟨a, ha⟩ := exists_eq_of_mult_pos (by omega : 0 < mult E e₀)
        obtain ⟨b, hb⟩ := exists_eq_of_mult_pos (by omega : 0 < mult E u)
        have hab : a ≠ b := fun h => h0u (ha.symm.trans (h ▸ hb))
        have hneab : E a ≠ E b := by rw [ha, hb]; exact h0u
        have hevab : Even (E a - E b) := by rw [ha, hb]; exact hev0u
        have hp' := pIncong_of_nonSingleton hpinc hneab hevab (by rw [ha]; omega)
        have hnb' : NonBlocking 6 (intMix E a b) := by
          refine nonBlocking_of_mult_lt fun w => ?_
          by_cases hw0 : w = e₀
          · subst hw0; rw [← ha, mult_intMix_left E hab hneab hevab, ha]; omega
          by_cases hwu : w = u
          · subst hwu; rw [← hb, mult_intMix_right E hab hneab hevab, hb]; omega
          by_cases hwm : w = (E a + E b) / 2
          · subst hwm; rw [mult_intMix_mid E hab hneab hevab]
            have hle1 : mult E ((E a + E b) / 2) ≤ 1 := by
              have hne0 : (E a + E b) / 2 ≠ e₀ := by rw [← ha]; exact mid_ne_left hneab hevab
              by_cases h1 : (E a + E b) / 2 = e₁; · rw [h1]; omega
              by_cases h2 : (E a + E b) / 2 = e₂; · rw [h2]; omega
              by_cases h3 : (E a + E b) / 2 = e₃; · rw [h3]; omega
              have := hall_m _ hne0 h1 h2 h3; omega
            omega
          · rw [mult_intMix_other E (by rw [ha]; exact hw0) (by rw [hb]; exact hwu) hwm]
            by_cases h1 : w = e₁; · rw [h1]; omega
            by_cases h2 : w = e₂; · rw [h2]; omega
            by_cases h3 : w = e₃; · rw [h3]; omega
            have := hall_m w hw0 h1 h2 h3; omega
        exact hstep hab hneab hevab hp' hnb'
      by_cases h01e : Even (e₀ - e₁)
      · exact mix3111 e₁ h01 hf1_1 h01e
      · by_cases h02e : Even (e₀ - e₂)
        · exact mix3111 e₂ h02 hf2_1 h02e
        · by_cases h03e : Even (e₀ - e₃)
          · exact mix3111 e₃ h03 hf3_1 h03e
          · -- e₁, e₂, e₃ all opposite parity to e₀!
            let S123 := Finset.univ.filter fun i : Fin 6 => E i ≠ e₀
            have hS123_card : S123.card = 3 := by
              have hcompl : S123 = Finset.univ \ (Finset.univ.filter fun i => E i = e₀) := by
                ext i; simp [S123]
              rw [hcompl, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
                Fintype.card_fin]
              change 6 - mult E e₀ = 3; omega
            obtain ⟨a, haS, hsafe_a⟩ := exists_safe_in_three_of_single_odd_prime (by omega)
              (by decide : Nat.Prime 3) (by decide) (by decide : 3 ∣ 6)
              (fun q hq hq2 hq6 => odd_prime_dvd_6 hq hq2 hq6) hpinc (by omega : 3 ≤ S123.card)
            obtain ⟨b, hb⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem haS]; omega : 0 < (S123.erase a).card)
            have hba : b ≠ a := (Finset.mem_erase.mp hb).1
            have hbS : b ∈ S123 := (Finset.mem_erase.mp hb).2
            obtain ⟨c, hc⟩ := Finset.card_pos.mp
              (by rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem haS]; omega : 0 < ((S123.erase a).erase b).card)
            have hcb : c ≠ b := (Finset.mem_erase.mp hc).1
            have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
            have hcS : c ∈ S123 := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).2
            have ha0 : E a ≠ e₀ := (Finset.mem_filter.mp haS).2
            have hb0 : E b ≠ e₀ := (Finset.mem_filter.mp hbS).2
            have hc0 : E c ≠ e₀ := (Finset.mem_filter.mp hcS).2
            have hmult1S : ∀ i : Fin 6, E i ≠ e₀ → mult E (E i) = 1 := fun i hi0 => by
              have := (hm (E i)).mpr (Finset.mem_image_of_mem E (Finset.mem_univ i))
              simp only [List.mem_cons, List.not_mem_nil, or_false] at this
              rcases this with h | h | h | h
              · exact absurd h hi0
              · rw [h]; exact hf1_1
              · rw [h]; exact hf2_1
              · rw [h]; exact hf3_1
            have hneab : E a ≠ E b := by
              intro heq
              have hsub : ({a, b} : Finset (Fin 6)) ⊆ Finset.univ.filter (fun k => E k = E a) := by
                intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
                rcases hk with rfl | rfl <;> simp [heq]
              have h2 := Finset.card_le_card hsub; rw [Finset.card_pair hba.symm] at h2
              have := hmult1S a ha0; change 2 ≤ mult E (E a) at h2; omega
            have hnot_ev0 : ∀ i : Fin 6, E i ≠ e₀ → ¬ Even (e₀ - E i) := fun i hi => by
              have := (hm (E i)).mpr (Finset.mem_image_of_mem E (Finset.mem_univ i))
              simp only [List.mem_cons, List.not_mem_nil, or_false] at this
              rcases this with h | h | h | h
              · exact absurd h hi
              · rw [h]; exact h01e
              · rw [h]; exact h02e
              · rw [h]; exact h03e
            have hevab : Even (E a - E b) := even_sub_of_not_even_sub (hnot_ev0 a ha0) (hnot_ev0 b hb0)
            have hp' := hsafe_a b hba.symm hevab
            have hall_idx : ∀ i : Fin 6, E i = e₀ ∨ i = a ∨ i = b ∨ i = c := by
              intro i
              by_cases hi0 : E i = e₀; · exact Or.inl hi0
              have hS_eq : S123 = {a, b, c} := by
                refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
                · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                  rcases hx with rfl | rfl | rfl <;> assumption
                · rw [hS123_card, Finset.card_insert_of_notMem (by simp [hba.symm, hca.symm]),
                    Finset.card_pair hcb.symm]
              have hiS : i ∈ S123 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi0⟩
              rw [hS_eq] at hiS; simp only [Finset.mem_insert, Finset.mem_singleton] at hiS
              exact Or.inr hiS
            by_cases hm0 : (E a + E b) / 2 = e₀
            · have hle2 : (vals (intMix E a b)).card ≤ 2 := by
                refine card_vals_intMix_le_two_of E (x := e₀) (y := E c) fun w hw => ?_
                obtain ⟨i, hi⟩ := exists_eq_of_mult_pos hw
                rcases hall_idx i with h0 | rfl | rfl | rfl
                · by_cases hia : i = a; · subst hia; exact absurd h0 ha0
                  by_cases hib : i = b; · subst hib; exact absurd h0 hb0
                  simp only [intMix, hia, hib, or_self, ↓reduceIte] at hi
                  exact Or.inl (hi.symm.trans h0)
                · simp only [intMix, true_or, ↓reduceIte] at hi; exact Or.inl (hi.symm.trans hm0)
                · simp only [intMix, or_true, ↓reduceIte] at hi; exact Or.inl (hi.symm.trans hm0)
                · simp only [intMix, hca, hcb, or_self, ↓reduceIte] at hi; exact Or.inr hi.symm
              exact mixable_of_intMix hba.symm hevab
                (mixable_of_card_vals_le_two (by omega) _ (by rw [intMix_sum E hba.symm hevab, hsum]) hp' hle2)
            · have hnb' : NonBlocking 6 (intMix E a b) := by
                refine nonBlocking_of_mult_lt fun w => ?_
                by_cases hwa : w = E a
                · subst hwa; rw [mult_intMix_left E hba.symm hneab hevab]; have := hmult1S a ha0; omega
                by_cases hwb : w = E b
                · subst hwb; rw [mult_intMix_right E hba.symm hneab hevab]; have := hmult1S b hb0; omega
                by_cases hwm : w = (E a + E b) / 2
                · subst hwm; rw [mult_intMix_mid E hba.symm hneab hevab]
                  have hle1 : mult E ((E a + E b) / 2) ≤ 1 := by
                    by_cases h1 : (E a + E b) / 2 = e₁; · rw [h1]; omega
                    by_cases h2 : (E a + E b) / 2 = e₂; · rw [h2]; omega
                    by_cases h3 : (E a + E b) / 2 = e₃; · rw [h3]; omega
                    have := hall_m _ hm0 h1 h2 h3; omega
                  omega
                · rw [mult_intMix_other E hwa hwb hwm]
                  by_cases hw0 : w = e₀; · subst hw0; omega
                  by_cases h1 : w = e₁; · rw [h1]; omega
                  by_cases h2 : w = e₂; · rw [h2]; omega
                  by_cases h3 : w = e₃; · rw [h3]; omega
                  have := hall_m w hw0 h1 h2 h3; omega
              exact hstep hba.symm hneab hevab hp' hnb'
    · -- (2, 2, 1, 1)
      have hf0_2 : mult E e₀ = 2 := by omega
      have hf1_2 : mult E e₁ = 2 := by omega
      have hf2_1 : mult E e₂ = 1 := by omega
      have hf3_1 : mult E e₃ = 1 := by omega
      -- Helper: mix u (mult 2) with v (mult ≥ 1) where mid ∉ {e₀, e₁} (so max mult in E' ≤ 3 < 4!)
      have mix2211_safe : ∀ u v : ℤ, u ≠ v → 2 ≤ mult E u → 1 ≤ mult E v → Even (u - v) →
          (u + v) / 2 ≠ e₀ → (u + v) / 2 ≠ e₁ → Mixable 2 (fun i => (E i : ℚ)) := by
        intro u v huv hfu hfv hevuv hm0 hm1
        obtain ⟨a, ha⟩ := exists_eq_of_mult_pos (by omega : 0 < mult E u)
        obtain ⟨b, hb⟩ := exists_eq_of_mult_pos (by omega : 0 < mult E v)
        have hab : a ≠ b := fun h => huv (ha.symm.trans (h ▸ hb))
        have hneab : E a ≠ E b := by rw [ha, hb]; exact huv
        have hevab : Even (E a - E b) := by rw [ha, hb]; exact hevuv
        have hp' := pIncong_of_nonSingleton hpinc hneab hevab (by rw [ha]; exact hfu)
        have hnb' : NonBlocking 6 (intMix E a b) := by
          refine nonBlocking_of_mult_lt fun w => ?_
          by_cases hwu : w = u
          · rw [hwu, ← ha, mult_intMix_left E hab hneab hevab, ha]
            have hle2 : mult E u ≤ 2 := by
              have := (hm u).mpr ((mult_pos_iff E u).mp (by omega))
              simp only [List.mem_cons, List.not_mem_nil, or_false] at this
              rcases this with rfl | rfl | rfl | rfl <;> omega
            omega
          by_cases hwv : w = v
          · rw [hwv, ← hb, mult_intMix_right E hab hneab hevab, hb]
            have hle2 : mult E v ≤ 2 := by
              have := (hm v).mpr ((mult_pos_iff E v).mp (by omega))
              simp only [List.mem_cons, List.not_mem_nil, or_false] at this
              rcases this with rfl | rfl | rfl | rfl <;> omega
            omega
          by_cases hwm : w = (E a + E b) / 2
          · subst hwm; rw [mult_intMix_mid E hab hneab hevab]
            have hle1 : mult E ((E a + E b) / 2) ≤ 1 := by
              by_cases h2 : (E a + E b) / 2 = e₂; · rw [h2]; omega
              by_cases h3 : (E a + E b) / 2 = e₃; · rw [h3]; omega
              have := hall_m _ (by rw [ha, hb]; exact hm0) (by rw [ha, hb]; exact hm1) h2 h3; omega
            omega
          · rw [mult_intMix_other E (by rw [ha]; exact hwu) (by rw [hb]; exact hwv) hwm]
            by_cases h0 : w = e₀; · rw [h0]; omega
            by_cases h1 : w = e₁; · rw [h1]; omega
            by_cases h2 : w = e₂; · rw [h2]; omega
            by_cases h3 : w = e₃; · rw [h3]; omega
            have := hall_m w h0 h1 h2 h3; omega
        exact hstep hab hneab hevab hp' hnb'
      by_cases h01e : Even (e₀ - e₁)
      · exact mix2211_safe e₀ e₁ h01 (by omega) (by omega) h01e
          (mid_ne_left h01 h01e) (mid_ne_right h01 h01e)
      · -- e₀, e₁ have OPPOSITE parities!
        have opp_helper : ∀ ea eb : ℤ, ea ≠ eb → ea ≠ e₂ → ea ≠ e₃ → eb ≠ e₂ → eb ≠ e₃ →
            mult E ea = 2 → mult E eb = 2 → Even (ea - e₂) → ¬ Even (ea - eb) →
            (ea = e₀ ∧ eb = e₁ ∨ ea = e₁ ∧ eb = e₀) →
            Mixable 2 (fun i => (E i : ℚ)) := by
          intro ea eb hab' ha2 ha3 hb2 hb3 hfa hfb heva2 hne_ab hab_eq
          by_cases hmb : (ea + e₂) / 2 ≠ eb
          · have hma : (ea + e₂) / 2 ≠ ea := mid_ne_left ha2 heva2
            exact mix2211_safe ea e₂ ha2 (by omega) (by omega) heva2
              (by rcases hab_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
              (by rcases hab_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · push Not at hmb
            by_cases hev3b : Even (e₃ - eb)
            · -- Mix (ea, e₂): eb gets mult 4, AND e₃ has same parity as eb!
              obtain ⟨a, ha⟩ := exists_eq_of_mult_pos (by omega : 0 < mult E ea)
              obtain ⟨b, hb⟩ := exists_eq_of_mult_pos (by omega : 0 < mult E e₂)
              have hab : a ≠ b := fun h => ha2 (ha.symm.trans (h ▸ hb))
              have hneab : E a ≠ E b := by rw [ha, hb]; exact ha2
              have hevab : Even (E a - E b) := by rw [ha, hb]; exact heva2
              have hp' := pIncong_of_nonSingleton hpinc hneab hevab (by rw [ha]; omega)
              have hnb' : NonBlocking 6 (intMix E a b) := by
                intro x hx
                have hmb' : (E a + E b) / 2 = eb := by rw [ha, hb]; exact hmb
                by_cases hxb : x = eb
                · subst hxb
                  have hm3 : mult (intMix E a b) e₃ = 1 := by
                    rw [mult_intMix_other E (by rw [ha]; exact ha3.symm)
                      (by rw [hb]; exact h23.symm) (by rw [hmb']; exact hb3.symm)]; exact hf3_1
                  obtain ⟨i, hi⟩ := exists_eq_of_mult_pos (by omega : 0 < mult (intMix E a b) e₃)
                  exact ⟨i, by rw [hi]; exact hb3.symm, by rw [hi]; exact hev3b⟩
                · by_cases hxa : x = ea
                  · subst hxa; rw [← ha, mult_intMix_left E hab hneab hevab, ha] at hx; omega
                  by_cases hx2 : x = e₂
                  · subst hx2; rw [← hb, mult_intMix_right E hab hneab hevab, hb] at hx; omega
                  rw [mult_intMix_other E (by rw [ha]; exact hxa) (by rw [hb]; exact hx2)
                    (by rw [hmb']; exact hxb)] at hx
                  by_cases hx3 : x = e₃; · subst hx3; omega
                  have h0 : mult E x = 0 := by
                    rcases hab_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                    · exact hall_m x hxa hxb hx2 hx3
                    · exact hall_m x hxb hxa hx2 hx3
                  omega
              exact hstep hab hneab hevab hp' hnb'
            · -- e₃ has same parity as ea, and (ea + e₃)/2 ≠ eb!
              have heva3 : Even (ea - e₃) := by
                rw [even_sub_iff] at hne_ab hev3b ⊢; tauto
              have hmb3 : (ea + e₃) / 2 ≠ eb := by
                have hA := two_mul_mid heva2; have hB := two_mul_mid heva3; omega
              have hma3 : (ea + e₃) / 2 ≠ ea := mid_ne_left ha3 heva3
              exact mix2211_safe ea e₃ ha3 (by omega) (by omega) heva3
                (by rcases hab_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
                (by rcases hab_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        by_cases h02e : Even (e₀ - e₂)
        · exact opp_helper e₀ e₁ h01 h02 h03 h12 h13 hf0_2 hf1_2 h02e h01e (Or.inl ⟨rfl, rfl⟩)
        · exact opp_helper e₁ e₀ h01.symm h12 h13 h02 h03 hf1_2 hf0_2
            (even_sub_of_not_even_sub h01e h02e) (fun h => h01e (even_sub_symm h)) (Or.inr ⟨rfl, rfl⟩)

private lemma step_6_card5 {E : Fin 6 → ℤ}
    (_hsum : ∑ i, E i = 0) (hpinc : PIncong 6 E) (_hnb : NonBlocking 6 E)
    (hstep : ∀ {a b : Fin 6}, a ≠ b → E a ≠ E b → Even (E a - E b) →
      PIncong 6 (intMix E a b) → NonBlocking 6 (intMix E a b) →
      Mixable 2 (fun i => (E i : ℚ)))
    (L : List ℤ) (hnodup : L.Nodup) (hlen : L.length = (vals E).card)
    (hmem : ∀ v, v ∈ L ↔ v ∈ vals E)
    (hpair : L.Pairwise (fun u v => mult E v ≤ mult E u)) (hlsum : (L.map (mult E)).sum = 6)
    (h5 : L.length = 5) : Mixable 2 (fun i => (E i : ℚ)) := by
  match L, h5, hnodup, hmem, hpair, hlsum with
  | [e₀, e₁, e₂, e₃, e₄], _, hnd, hm, hp, hs =>
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true] at hnd
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      List.Pairwise.nil, false_implies, implies_true, and_true] at hp
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hs
    have hf01 : mult E e₁ ≤ mult E e₀ := hp.1 e₁ (Or.inl rfl)
    have hf12 : mult E e₂ ≤ mult E e₁ := hp.2.1 e₂ (Or.inl rfl)
    have hf23 : mult E e₃ ≤ mult E e₂ := hp.2.2.1 e₃ (Or.inl rfl)
    have hf34 : mult E e₄ ≤ mult E e₃ := hp.2.2.2 e₄ rfl
    have hf4_pos : 1 ≤ mult E e₄ := by
      have := (mult_pos_iff E e₄).mpr ((hm e₄).mp (by simp)); omega
    have hf0_2 : mult E e₀ = 2 := by omega
    have hmult_other_le1 : ∀ w : ℤ, w ≠ e₀ → mult E w ≤ 1 := fun w hw0 => by
      by_cases hmw : w ∈ vals E
      · have := (hm w).mpr hmw
        simp only [List.mem_cons, List.not_mem_nil, or_false] at this
        rcases this with rfl | rfl | rfl | rfl | rfl <;> omega
      · have : mult E w = 0 := by by_contra h0; exact hmw ((mult_pos_iff E w).mp (by omega))
        omega
    by_cases hex : ∃ j : Fin 6, E j ≠ e₀ ∧ Even (e₀ - E j)
    · obtain ⟨b, hb0, hbev⟩ := hex
      obtain ⟨a, ha⟩ := exists_eq_of_mult_pos (by omega : 0 < mult E e₀)
      have hab : a ≠ b := fun h => hb0 (h ▸ ha)
      have hneab : E a ≠ E b := by rw [ha]; exact hb0.symm
      have hevab : Even (E a - E b) := by rw [ha]; exact hbev
      have hp' := pIncong_of_nonSingleton hpinc hneab hevab (by rw [ha]; omega)
      have hnb' : NonBlocking 6 (intMix E a b) := by
        refine nonBlocking_of_mult_lt fun w => ?_
        by_cases hw0 : w = e₀
        · subst hw0; rw [← ha, mult_intMix_left E hab hneab hevab, ha]; omega
        by_cases hwb : w = E b
        · subst hwb; rw [mult_intMix_right E hab hneab hevab]; have := hmult_other_le1 (E b) hb0; omega
        by_cases hwm : w = (E a + E b) / 2
        · subst hwm; rw [mult_intMix_mid E hab hneab hevab]
          have := hmult_other_le1 ((E a + E b) / 2) (by rw [← ha]; exact mid_ne_left hneab hevab); omega
        · rw [mult_intMix_other E (by rw [ha]; exact hw0) hwb hwm]
          have := hmult_other_le1 w hw0; omega
      exact hstep hab hneab hevab hp' hnb'
    · -- All 4 singletons have opposite parity to e₀ (same parity as each other, pairwise distinct!)
      push Not at hex
      let S4 := Finset.univ.filter fun i : Fin 6 => E i ≠ e₀
      have hS4_card : S4.card = 4 := by
        have hcompl : S4 = Finset.univ \ (Finset.univ.filter fun i => E i = e₀) := by
          ext i; simp [S4]
        rw [hcompl, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          Fintype.card_fin]
        change 6 - mult E e₀ = 4; omega
      obtain ⟨a, haS, hsafe_a⟩ := exists_safe_in_three_of_single_odd_prime (by omega)
        (by decide : Nat.Prime 3) (by decide) (by decide : 3 ∣ 6)
        (fun q hq hq2 hq6 => odd_prime_dvd_6 hq hq2 hq6) hpinc (by omega : 3 ≤ S4.card)
      have hS4_inj : ∀ i ∈ S4, ∀ j ∈ S4, E i = E j → i = j := by
        intro i hi j hj heq
        by_contra hij
        have hsub : ({i, j} : Finset (Fin 6)) ⊆ Finset.univ.filter (fun k => E k = E i) := by
          intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          rcases hk with rfl | rfl <;> simp [heq]
        have h2 := Finset.card_le_card hsub; rw [Finset.card_pair hij] at h2
        have := hmult_other_le1 (E i) (Finset.mem_filter.mp hi).2
        change 2 ≤ mult E (E i) at h2; omega
      -- In S4.erase a (card 3), pick two distinct b₁, b₂; at least one has (E a + E b)/2 ≠ e₀!
      have hcard3 : (S4.erase a).card = 3 := by rw [Finset.card_erase_of_mem haS]; omega
      obtain ⟨b₁, hb1⟩ := Finset.card_pos.mp (by omega : 0 < (S4.erase a).card)
      obtain ⟨b₂, hb2⟩ := Finset.card_pos.mp
        (by rw [Finset.card_erase_of_mem hb1]; omega : 0 < ((S4.erase a).erase b₁).card)
      have hb1a : b₁ ≠ a := (Finset.mem_erase.mp hb1).1
      have hb1S : b₁ ∈ S4 := (Finset.mem_erase.mp hb1).2
      have hb21 : b₂ ≠ b₁ := (Finset.mem_erase.mp hb2).1
      have hb2a : b₂ ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hb2).2).1
      have hb2S : b₂ ∈ S4 := (Finset.mem_erase.mp (Finset.mem_erase.mp hb2).2).2
      have ha0 : E a ≠ e₀ := (Finset.mem_filter.mp haS).2
      have finish5 : ∀ b : Fin 6, b ≠ a → b ∈ S4 → (E a + E b) / 2 ≠ e₀ →
          Mixable 2 (fun i => (E i : ℚ)) := by
        intro b hba hbS hne0
        have hb0 : E b ≠ e₀ := (Finset.mem_filter.mp hbS).2
        have hneab : E a ≠ E b := fun h => hba.symm (hS4_inj a haS b hbS h)
        have hevab : Even (E a - E b) := even_sub_of_not_even_sub (hex a ha0) (hex b hb0)
        have hp' := hsafe_a b hba.symm hevab
        have hnb' : NonBlocking 6 (intMix E a b) := by
          refine nonBlocking_of_mult_lt fun w => ?_
          by_cases hwa : w = E a
          · subst hwa; rw [mult_intMix_left E hba.symm hneab hevab]; have := hmult_other_le1 (E a) ha0; omega
          by_cases hwb : w = E b
          · subst hwb; rw [mult_intMix_right E hba.symm hneab hevab]; have := hmult_other_le1 (E b) hb0; omega
          by_cases hwm : w = (E a + E b) / 2
          · subst hwm; rw [mult_intMix_mid E hba.symm hneab hevab]
            have := hmult_other_le1 ((E a + E b) / 2) hne0; omega
          · rw [mult_intMix_other E hwa hwb hwm]
            by_cases hw0 : w = e₀; · subst hw0; omega
            have := hmult_other_le1 w hw0; omega
        exact hstep hba.symm hneab hevab hp' hnb'
      by_cases hm1 : (E a + E b₁) / 2 ≠ e₀
      · exact finish5 b₁ hb1a hb1S hm1
      · push Not at hm1
        have hm2 : (E a + E b₂) / 2 ≠ e₀ := by
          have hA := two_mul_mid (even_sub_of_not_even_sub (hex a ha0) (hex b₁ (Finset.mem_filter.mp hb1S).2))
          have hB := two_mul_mid (even_sub_of_not_even_sub (hex a ha0) (hex b₂ (Finset.mem_filter.mp hb2S).2))
          have hE12 : E b₁ ≠ E b₂ := fun h => hb21.symm (hS4_inj b₁ hb1S b₂ hb2S h)
          omega
        exact finish5 b₂ hb2a hb2S hm2

private lemma step_6_card6 {E : Fin 6 → ℤ}
    (_hsum : ∑ i, E i = 0) (hpinc : PIncong 6 E) (_hnb : NonBlocking 6 E)
    (hstep : ∀ {a b : Fin 6}, a ≠ b → E a ≠ E b → Even (E a - E b) →
      PIncong 6 (intMix E a b) → NonBlocking 6 (intMix E a b) →
      Mixable 2 (fun i => (E i : ℚ)))
    (L : List ℤ) (_hnodup : L.Nodup) (hlen : L.length = (vals E).card)
    (_hmem : ∀ v, v ∈ L ↔ v ∈ vals E)
    (_hpair : L.Pairwise (fun u v => mult E v ≤ mult E u)) (_hlsum : (L.map (mult E)).sum = 6)
    (h6 : L.length = 6) : Mixable 2 (fun i => (E i : ℚ)) := by
  have hinj : Function.Injective E := by
    have hcard6 : (Finset.univ.image E).card = (Finset.univ : Finset (Fin 6)).card := by
      simp only [Finset.card_univ, Fintype.card_fin]
      change (vals E).card = 6; omega
    intro i j hij
    exact Finset.injOn_of_card_image_eq hcard6 (Finset.mem_univ i) (Finset.mem_univ j) hij
  have hmult1 : ∀ v : ℤ, mult E v ≤ 1 := fun v => by
    by_contra h
    obtain ⟨a, b, hab, ha, hb⟩ := exists_two_indices_of_two_le_mult (by omega : 2 ≤ mult E v)
    exact hab (hinj (ha.trans hb.symm))
  let Ev := Finset.univ.filter fun i : Fin 6 => Even (E i)
  let Od := Finset.univ.filter fun i : Fin 6 => ¬ Even (E i)
  have hEvOd : Ev.card + Od.card = 6 := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 6)))
      (p := fun i => Even (E i))
    simpa [Ev, Od] using h
  obtain ⟨S, hS3, hSpar⟩ : ∃ S : Finset (Fin 6), 3 ≤ S.card ∧ ∀ i ∈ S, ∀ j ∈ S, Even (E i - E j) := by
    by_cases hEv3 : 3 ≤ Ev.card
    · refine ⟨Ev, hEv3, fun i hi j hj => (even_sub_iff _ _).mpr
        ⟨fun _ => (Finset.mem_filter.mp hj).2, fun _ => (Finset.mem_filter.mp hi).2⟩⟩
    · refine ⟨Od, by omega, fun i hi j hj => ?_⟩
      simp only [Od, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      exact (even_sub_iff _ _).mpr ⟨fun h => absurd h hi, fun h => absurd h hj⟩
  obtain ⟨a, haS, hsafe_a⟩ := exists_safe_in_three_of_single_odd_prime (by omega)
    (by decide : Nat.Prime 3) (by decide) (by decide : 3 ∣ 6)
    (fun q hq hq2 hq6 => odd_prime_dvd_6 hq hq2 hq6) hpinc hS3
  obtain ⟨b, hb⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem haS]; omega : 0 < (S.erase a).card)
  have hba : b ≠ a := (Finset.mem_erase.mp hb).1
  have hbS : b ∈ S := (Finset.mem_erase.mp hb).2
  have hneab : E a ≠ E b := fun h => hba.symm (hinj h)
  have hevab : Even (E a - E b) := hSpar a haS b hbS
  have hp' := hsafe_a b hba.symm hevab
  have hnb' : NonBlocking 6 (intMix E a b) := by
    refine nonBlocking_of_mult_lt fun w => ?_
    by_cases hwa : w = E a
    · subst hwa; rw [mult_intMix_left E hba.symm hneab hevab]; have := hmult1 (E a); omega
    by_cases hwb : w = E b
    · subst hwb; rw [mult_intMix_right E hba.symm hneab hevab]; have := hmult1 (E b); omega
    by_cases hwm : w = (E a + E b) / 2
    · subst hwm; rw [mult_intMix_mid E hba.symm hneab hevab]; have := hmult1 ((E a + E b) / 2); omega
    · rw [mult_intMix_other E hwa hwb hwm]; have := hmult1 w; omega
  exact hstep hba.symm hneab hevab hp' hnb'


private lemma mixable_of_inv_6 :
    ∀ (M : ℕ) (E : Fin 6 → ℤ), psi E ≤ M → ∑ i, E i = 0 → PIncong 6 E →
      NonBlocking 6 E → Mixable 2 (fun i => (E i : ℚ)) := by
  intro M
  induction M with
  | zero =>
    intro E hpsi _ _ _
    refine ⟨fun i => (E i : ℚ), Relation.ReflTransGen.refl, fun i j => ?_⟩
    have h0 : ∀ k : Fin 6, E k = 0 := fun k => by
      have hk : (E k * E k).natAbs = 0 := by
        have hle := Finset.single_le_sum (f := fun i : Fin 6 => (E i * E i).natAbs)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
        change psi E ≤ 0 at hpsi; unfold psi at hpsi; omega
      exact mul_self_eq_zero.mp (Int.natAbs_eq_zero.mp hk)
    dsimp only; rw [h0 i, h0 j]
  | succ M ih =>
    intro E hpsi hsum hpinc hnb
    by_cases hcard2 : (vals E).card ≤ 2
    · exact mixable_of_card_vals_le_two (by omega) E hsum hpinc hcard2
    have hstep : ∀ {a b : Fin 6}, a ≠ b → E a ≠ E b → Even (E a - E b) →
        PIncong 6 (intMix E a b) → NonBlocking 6 (intMix E a b) →
        Mixable 2 (fun i => (E i : ℚ)) := fun {a b} hab hne hev hp' hnb' =>
      mixable_of_intMix hab hev (ih (intMix E a b)
        (Nat.le_of_lt_succ ((intMix_psi_lt E hab hne hev).trans_le hpsi))
        (by rw [intMix_sum E hab hev, hsum]) hp' hnb')
    obtain ⟨L, hnodup, hlen, hmem, hpair, hlsum⟩ := sorted_vals E
    have hLmax : L.length ≤ 6 := by
      rw [hlen]; exact (Finset.card_image_le).trans (by simp)
    rcases (show L.length = 3 ∨ L.length = 4 ∨ L.length = 5 ∨ L.length = 6 by omega) with
      h3 | h4 | h5 | h6
    · exact step_6_card3 hsum hpinc hnb hstep L hnodup hlen hmem hpair hlsum h3
    · exact step_6_card4 hsum hpinc hnb hstep L hnodup hlen hmem hpair hlsum h4
    · exact step_6_card5 hsum hpinc hnb hstep L hnodup hlen hmem hpair hlsum h5
    · exact step_6_card6 hsum hpinc hnb hstep L hnodup hlen hmem hpair hlsum h6

/-! ### Part 7: Assembly into `H1` -/

private lemma pIncong_of_rad_dvd_two {n : ℕ} {v : Fin n → ℤ}
    (hnc : ∃ i j : Fin n, v i ≠ v j) (hrad : rad (G v) ∣ 2) :
    PIncong n (fun i => 2 * v i) := by
  intro p hp hp2 _
  by_contra hall
  push Not at hall
  have hv_div : ∀ i j : Fin n, (p : ℤ) ∣ v i - v j := by
    intro i j
    have h2v : (p : ℤ) ∣ 2 * (v i - v j) := by
      have := hall i j
      rwa [show 2 * v i - 2 * v j = 2 * (v i - v j) by ring] at this
    have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    rcases hpz.dvd_or_dvd h2v with h2 | hv
    · have : p ∣ 2 := by exact_mod_cast h2
      have := (Nat.dvd_prime Nat.prime_two).mp this
      rcases this with rfl | rfl
      · exact absurd rfl hp.ne_one
      · exact absurd rfl hp2
    · exact hv
  have hpG : p ∣ G v := by
    unfold G
    refine Finset.dvd_gcd fun q _ => ?_
    exact Int.natCast_dvd.mp (hv_div q.1 q.2)
  have hGne0 : G v ≠ 0 := by
    obtain ⟨i, j, hij⟩ := hnc
    intro h0
    have hd : G v ∣ (v i - v j).natAbs :=
      Finset.gcd_dvd (f := fun q : Fin n × Fin n => (v q.1 - v q.2).natAbs) (Finset.mem_univ (i, j))
    rw [h0, zero_dvd_iff, Int.natAbs_eq_zero, sub_eq_zero] at hd
    exact hij hd
  have hpmem : p ∈ (G v).primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpG, hGne0⟩
  have hprad : p ∣ rad (G v) := Finset.dvd_prod_of_mem (fun q => q) hpmem
  have hp2dvd : p ∣ 2 := hprad.trans hrad
  rcases (Nat.dvd_prime Nat.prime_two).mp hp2dvd with rfl | rfl
  · exact hp.ne_one rfl
  · exact hp2 rfl

private lemma binary (n : ℕ) (hn : 5 ≤ n) :
    ∀ x : Fin n → ℚ, (∃ i j, x i ≠ x j) → ∀ v : Fin n → ℤ, IsPrimitiveVector x v →
      rad (G v) ∣ 2 → Mixable 2 x := by
  intro x hx v hv hrad
  obtain ⟨⟨c, hc0, hc⟩, _⟩ := hv
  have hv_sum : ∑ i : Fin n, v i = 0 := by
    have hq : c * ∑ i : Fin n, (v i : ℚ) = 0 := by
      rw [Finset.mul_sum]
      have h1 : ∑ i : Fin n, c * (v i : ℚ) = ∑ i : Fin n, (x i - mean x) :=
        Finset.sum_congr rfl fun i _ => (hc i).symm
      rw [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mean]
      have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      field_simp
      ring
    have hsumq : (∑ i : Fin n, v i : ℤ) = (0 : ℚ) := by
      push_cast
      exact (mul_eq_zero.mp hq).resolve_left hc0
    exact_mod_cast hsumq
  have hv_nc : ∃ i j : Fin n, v i ≠ v j := by
    obtain ⟨i, j, hij⟩ := hx
    refine ⟨i, j, fun h => hij ?_⟩
    have hi := hc i; have hj := hc j; rw [h] at hi
    linarith
  let E : Fin n → ℤ := fun i => 2 * v i
  have hE_sum : ∑ i : Fin n, E i = 0 := by
    simp only [E, ← Finset.mul_sum, hv_sum, mul_zero]
  have hE_pinc : PIncong n E := pIncong_of_rad_dvd_two hv_nc hrad
  have hE_even : ∀ i : Fin n, Even (E i) := fun i => ⟨v i, by simp [E]; ring⟩
  have hE_nc : ∃ i j : Fin n, E i ≠ E j := by
    obtain ⟨i, j, hij⟩ := hv_nc
    exact ⟨i, j, by simp [E]; omega⟩
  have hEmix : Mixable 2 (fun i => (E i : ℚ)) := by
    rcases (show n = 5 ∨ n = 6 ∨ 7 ≤ n by omega) with rfl | rfl | hn7
    · refine mixable_of_inv_5 (psi E) E le_rfl hE_sum hE_pinc ?_
      intro a ha
      obtain ⟨i, j, hij⟩ := hE_nc
      by_cases hi : E i = a
      · exact ⟨j, fun h => hij (hi.trans h.symm),
          (even_sub_iff _ _).mpr ⟨fun _ => hi ▸ hE_even i, fun _ => hE_even j⟩⟩
      · exact ⟨i, hi, (even_sub_iff _ _).mpr ⟨fun _ => by
            obtain ⟨k, hk⟩ := exists_eq_of_mult_pos (by omega : 0 < mult E a)
            exact hk ▸ hE_even k, fun _ => hE_even i⟩⟩
    · refine mixable_of_inv_6 (psi E) E le_rfl hE_sum hE_pinc ?_
      intro a ha
      obtain ⟨i, j, hij⟩ := hE_nc
      by_cases hi : E i = a
      · exact ⟨j, fun h => hij (hi.trans h.symm),
          (even_sub_iff _ _).mpr ⟨fun _ => hi ▸ hE_even i, fun _ => hE_even j⟩⟩
      · exact ⟨i, hi, (even_sub_iff _ _).mpr ⟨fun _ => by
            obtain ⟨k, hk⟩ := exists_eq_of_mult_pos (by omega : 0 < mult E a)
            exact hk ▸ hE_even k, fun _ => hE_even i⟩⟩
    · exact mixable_of_even_ge7 hn7 E hE_sum hE_pinc hE_even hE_nc
  have haff : (fun i : Fin n => (2 / c) * x i + (-(2 / c) * mean x)) = fun i => (E i : ℚ) := by
    funext i
    have hci := hc i
    simp only [E]
    push_cast
    have : (2 / c) * (x i - mean x) = 2 * (v i : ℚ) := by rw [hci]; field_simp
    linarith
  refine mixable_of_affine (by omega : 2 ≠ 0) (2 / c) (-(2 / c) * mean x) x ?_ (div_ne_zero (by norm_num) hc0)
  rw [haff]
  exact hEmix

end BinaryMix

private lemma eight_mul_factorial (d : ℕ) (hd : 3 ≤ d) : 8*d ≤ (d+1).factorial := by
  induction d, hd using Nat.le_induction with
  | base => decide
  | succ d hd ih =>
    rw [Nat.factorial_succ (d+1)]
    nlinarith

/-- A simpler corollary with no prime-count term. -/
theorem four_band {k n : ℕ} (hk : 3 ≤ k) (hn : 4*k ≤ n) :
    ∀ x : Fin n → ℚ, (∃ i j, x i ≠ x j) → ∀ v : Fin n → ℤ, IsPrimitiveVector x v →
      rad (G v) ∣ k → Mixable k x := by
  apply high_band hk
  have h1 : 1 ∉ n.primeFactors := fun h => (Nat.mem_primeFactors.mp h).1.ne_one rfl
  have hf := Transfer.card_factorial (insert 1 n.primeFactors) (by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl|h
    · exact Nat.zero_lt_one
    · exact (Nat.mem_primeFactors.mp h).1.pos)
  rw [Finset.card_insert_of_notMem h1, Finset.prod_insert h1, one_mul] at hf
  have hle := hf.trans (Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd n))
  have h := Finset.card_filter_le n.primeFactors (fun p => ¬ p ∣ k)
  by_contra! hbad
  have := eight_mul_factorial n.primeFactors.card (by omega)
  omega

private lemma strict_sk {k : ℕ} (hk : 2 ≤ k) (hc : ¬ k.Prime) : Sk k < k := by
  have h : Sk k ≤ k-1 := by
    apply Finset.sup_le
    intro p hp
    obtain ⟨pr,dv,hk0⟩ := Nat.mem_primeFactors.mp hp
    have hf := pr.factorization_pos_of_dvd hk0 dv
    by_cases he : k.factorization p = 1
    · rw [he]
      change p^1 ≤ k-1
      rw [pow_one]
      have := Nat.le_of_dvd (by omega) dv
      have hn : p ≠ k := fun h => hc (h ▸ pr)
      omega
    · have ht := Nat.pow_lt_pow_right pr.one_lt
        (show (k.factorization p + 1)/2 < k.factorization p by omega)
      have hle := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd k p)
      omega
  omega

private lemma coprime_strip {k n t : ℕ} (_hk : 3 ≤ k)
    (hl : t*k < n) (hu : n < (t+1)*k)
    (h : ∀ p : ℕ, p.Prime → p ∣ k → p ∣ n → k = p) : k.Coprime n := by
  change Nat.gcd k n = 1
  by_contra hh
  obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd hh
  obtain ⟨hpk,hpn⟩ := Nat.dvd_gcd_iff.mp hpd
  have he := h p hp hpk hpn
  have hkn : k ∣ n := he.symm ▸ hpn
  obtain ⟨u,rfl⟩ := hkn
  have htu : t < u := by
    by_contra! e
    have := Nat.mul_le_mul_left k e
    rw [mul_comm t k] at hl
    omega
  rw [mul_comm (t+1) k] at hu
  exact hu.not_ge (Nat.mul_le_mul_left k (show t+1 ≤ u from htu))

private lemma odd_boundary {k : ℕ} (hk : 3 ≤ k) (hl : k + Sk k + 1 ≤ 2*k)
    (h : ¬ ∃ p : ℕ, p.Prime ∧ p ∣ k ∧ p ∣ (2*k) ∧ 2 ≤ k/p ∧ k/p + Sk (k/p) + 1 ≤ 2*k/p) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p*q := by
  obtain ⟨p,hp,hpk⟩ := Nat.exists_prime_and_dvd (by omega : k ≠ 1)
  have hkq := Nat.mul_div_cancel' hpk
  have hpos := Nat.div_pos (Nat.le_of_dvd (by omega) hpk) hp.pos
  have hK : 2 ≤ k/p := by
    by_contra! hlt
    have he : k/p = 1 := by omega
    rw [he,mul_one] at hkq
    have hpr : k.Prime := hkq ▸ hp
    have hsk : Sk k = k := by
      unfold Sk
      rw [hpr.primeFactors,Finset.sup_singleton,hpr.factorization_self]
      exact pow_one _
    omega
  refine ⟨p,k/p,hp,?_,hkq.symm⟩
  by_contra he
  have hs := strict_sk hK he
  apply h
  refine ⟨p,hp,hpk,dvd_mul_of_dvd_right hpk _,hK,?_⟩
  rw [Nat.mul_div_assoc _ hpk]
  omega

private lemma small_sk {k : ℕ} (hk : 2 ≤ k) : Sk k ≤ k := by
  apply Finset.sup_le
  intro p hp
  obtain ⟨pr,dv,hk0⟩ := Nat.mem_primeFactors.mp hp
  have hf := pr.factorization_pos_of_dvd hk0 dv
  exact (Nat.pow_le_pow_right pr.pos (by omega : (k.factorization p + 1)/2 ≤ k.factorization p)).trans
    (Nat.le_of_dvd (by omega) (Nat.ordProj_dvd k p))

private lemma high_quotient {p k n : ℕ} (_hp : p.Prime) (hk : p ∣ k) (hn : p ∣ n)
    (h : 2*k < n) (hK : 2 ≤ k/p) : k/p + Sk (k/p) + 1 ≤ n/p := by
  have hlt : 2*(k/p) < n/p := by
    by_contra! hh
    have he := Nat.mul_le_mul_left p hh
    rw [Nat.mul_left_comm p 2, Nat.mul_div_cancel' hk, Nat.mul_div_cancel' hn] at he
    omega
  have := small_sk hK
  omega

private lemma no_divisor {k n : ℕ} (h3 : 3 ≤ k) (hn : 2*k < n)
    (h : ¬ ∃ p : ℕ, p.Prime ∧ p ∣ k ∧ p ∣ n ∧ 2 ≤ k/p ∧ k/p + Sk (k/p) + 1 ≤ n/p) :
    ∀ p : ℕ, p.Prime → p ∣ k → p ∣ n → k = p := by
  intro p hp hk hd
  by_contra hn'
  by_cases hK : 2 ≤ k/p
  · exact h ⟨p,hp,hk,hd,hK,high_quotient hp hk hd hn hK⟩
  have he := Nat.mul_div_cancel' hk
  have ht : k/p = 1 ∨ k = 0 := by
    rcases Nat.eq_zero_or_pos (k/p) with e|e
    · right; rw [e,mul_zero] at he; exact he.symm
    · left; omega
  rcases ht with t|t
  · rw [t,mul_one] at he; exact hn' he.symm
  · omega

/-- Prime arity at three full blocks. -/
private lemma triple_prime {k n : ℕ} (hk : 3 ≤ k) (hp : k.Prime) (hn : n = 3*k) :
    ∀ x : Fin n → ℚ, (∃ i j, x i ≠ x j) → ∀ v : Fin n → ℤ, IsPrimitiveVector x v →
      rad (G v) ∣ k → Mixable k x := by
  by_cases h : k = 3
  · have he : n = k^2 := by rw [hn,h]; norm_num
    rw [he]
    intro x _ _ _ _
    exact OMA.R_the_sharp_dimension_threshold_for_finite_k_ary_averaging_p_0027_R1_H1_R1.mixable_pow
      (by omega) 2 x
  exact from_sparse hk (by omega) (fun E hs hl b hb hu _ _ =>
    triple_sparse hk hp h hn E hs hl b hb hu)

/-- All arities at three full blocks, by induction on the arity. -/
theorem three_band (k : ℕ) (hk : 2 ≤ k) :
    ∀ x : Fin (3*k) → ℚ, (∃ i j, x i ≠ x j) → ∀ v : Fin (3*k) → ℤ, IsPrimitiveVector x v →
      rad (G v) ∣ k → Mixable k x := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases h : k = 2
    · subst k
      exact BinaryMix.binary 6 (by omega)
    by_cases hpr : k.Prime
    · exact triple_prime (by omega) hpr rfl
    obtain ⟨p,hp,hpk⟩ := Nat.exists_prime_and_dvd (by omega : k ≠ 1)
    have hpn : p ∣ 3*k := dvd_mul_of_dvd_right hpk _
    have hkq := Nat.mul_div_cancel' hpk
    have hK : 2 ≤ k/p := by
      by_contra! he
      rcases Nat.eq_zero_or_pos (k/p) with e|e
      · rw [e,mul_zero] at hkq; omega
      · have heq : k/p = 1 := by omega
        rw [heq,mul_one] at hkq; exact hpr (hkq ▸ hp)
    refine Transfer.transfer_dvd hp hpk hpn hK (by omega)
      (Transfer.transfer_size hp (by omega) (by omega) hpn) ?_
    have he : 3*k/p = 3*(k/p) := by rw [Nat.mul_div_assoc _ hpk]
    rw [he]
    exact ih _ (Nat.div_lt_self (by omega) hp.one_lt) hK

/-- Strict lower band after removing all transferable factors and scaled square networks. -/
def H1 : Prop :=
  ∀ k n : ℕ, 3 ≤ k → k + Sk k + 1 ≤ n → n < 2*k →
    (¬ ∃ q m : ℕ, 0 < q ∧ 2 ≤ m ∧ k = q*(m*(m-1)) ∧ n = q*(m*m)) →
    (¬ ∃ p : ℕ, p.Prime ∧ p ∣ k ∧ p ∣ n ∧ 2 ≤ k/p ∧ k/p + Sk (k/p) + 1 ≤ n/p) →
    ∀ x : Fin n → ℚ, (∃ i j, x i ≠ x j) → ∀ v : Fin n → ℤ,
      IsPrimitiveVector x v → rad (G v) ∣ k → Mixable k x

/-- Double dimension at odd semiprime arities, including squares. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → Odd k → k + Sk k + 1 ≤ 2*k →
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p*q) →
    ∀ x : Fin (2*k) → ℚ, (∃ i j, x i ≠ x j) → ∀ v : Fin (2*k) → ℤ,
      IsPrimitiveVector x v → rad (G v) ∣ k → Mixable k x

/-- Middle band. Steer the remaining sparse configurations to two disjoint
blocks whose coordinates can be reduced by the indicated projective operations. -/
def H3 : Prop :=
  ∀ k n r : ℕ, 3 ≤ k → 0 < r → r < k → n = 2*k+r →
    k.Coprime n →
    ∀ (E : Fin n → ℤ) (b : ℤ), ∑ i, E i = 0 →
    (∀ p ∈ n.primeFactors, ¬ p ∣ k → ∃ i j, ¬ (p:ℤ) ∣ E i - E j) →
    k ≤ (Finset.univ.filter fun i => E i = b).card →
    (Finset.univ.filter fun i => E i = b).card < 2*k →
    (∀ c, c ≠ b → (Finset.univ.filter fun i => E i = c).card < k) →
    2*n < 3*k + 2*(Finset.univ.filter fun i => E i = b).card +
      2*(n.primeFactors.filter fun p => ¬ p ∣ k).card →
    (∀ P : Finset (Fin n), P.card ≤ k → (∀ i ∈ P, E i ≠ b) →
      (∀ p ∈ n.primeFactors, ¬ p ∣ k → ∃ j ∉ P, ¬ (p:ℤ) ∣ E j - b) →
      (k:ℤ) ∣ ∑ i ∈ P, (E i - b) → ∑ i ∈ P, (E i - b) = 0) →
    ∀ (i h : ℕ) (d : ℕ → ℚ), 1 ≤ i → i ≤ k-r → (h = 1 ∨ (h = 2 ∧ Odd k)) →
    d 0 = (i:ℚ)*n - (k:ℚ)^2 →
    (∀ j : ℕ, d (j+1) - d j = (-(h:ℚ)/k)^j *
        ((if h=1 then -(i:ℚ) else (r:ℚ))*n/k)) →
    ∀ P : ℚ → ℚ → Prop, (∀ x, P x 0) →
      (∀ x z, P (r*z-x) z → P x z) →
      (∀ j x z, P (d j*z) (-x) → P x z) →
      (∀ c : ℚ, c ≠ 0 → ∀ x z, P (c*x) (c*z) → P x z) →
      (∀ j : ℕ, ∀ m : ℤ, let t := (m:ℚ)*(4*r*(if h=1 then -(i:ℚ) else (r:ℚ))*n)/(k:ℚ)^j
        (∀ x z, P (x+t*z) z → P x z) ∧ (∀ x z, P x (z+t*x) → P x z)) →
      ∃ y : Fin n → ℚ, Relation.ReflTransGen (Move k) (fun j => (E j : ℚ)) y ∧
        ∃ D A : Finset (Fin n), D.card = k ∧ A.card = k ∧ Disjoint D A ∧
          P ((∑ j ∈ A, y j)/k) (-((∑ j ∈ D, y j)/k)/k)

/-- Residual upper strip. One heavy integer value, few non-background
positions and no safe modular packet of nonzero deviation sum. -/
def H4 : Prop :=
  ∀ k n : ℕ, 3 ≤ k → 3*k < n → n < 4*k →
    k.Coprime n →
    ∀ (E : Fin n → ℤ) (b : ℤ), ∑ i, E i = 0 →
    (∀ p ∈ n.primeFactors, ¬ p ∣ k → ∃ i j, ¬ (p:ℤ) ∣ E i - E j) →
    k ≤ (Finset.univ.filter fun i => E i = b).card →
    (Finset.univ.filter fun i => E i = b).card < 2*k →
    (∀ c, c ≠ b → (Finset.univ.filter fun i => E i = c).card < k) →
    2*n < 3*k + 2*(Finset.univ.filter fun i => E i = b).card +
      2*(n.primeFactors.filter fun p => ¬ p ∣ k).card →
    (∀ P : Finset (Fin n), P.card ≤ k → (∀ i ∈ P, E i ≠ b) →
      (∀ p ∈ n.primeFactors, ¬ p ∣ k → ∃ j ∉ P, ¬ (p:ℤ) ∣ E j - b) →
      (k:ℤ) ∣ ∑ i ∈ P, (E i - b) → ∑ i ∈ P, (E i - b) = 0) →
    Mixable k (fun i => (E i : ℚ))

section
set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 → H4 →
    OMA.R_the_sharp_dimension_threshold_for_finite_k_ary_averaging_p_0027_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4
  have suff (k : ℕ) (hk : 3 ≤ k) : ∀ n : ℕ, k + Sk k + 1 ≤ n → n < 5*k →
      ∀ x : Fin n → ℚ, (∃ i j, x i ≠ x j) → ∀ v : Fin n → ℤ,
        IsPrimitiveVector x v → rad (G v) ∣ k → Mixable k x := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro n hlow hhigh
      by_cases hq : ∃ q m : ℕ, 0 < q ∧ 2 ≤ m ∧ k = q*(m*(m-1)) ∧ n = q*(m*m)
      · obtain ⟨q,m,hq,hm,rfl,rfl⟩ := hq
        exact fun x _ _ _ _ => Transfer.transfer_square hq hm x
      by_cases hd : ∃ p : ℕ, p.Prime ∧ p ∣ k ∧ p ∣ n ∧ 2 ≤ k/p ∧ k/p + Sk (k/p) + 1 ≤ n/p
      · obtain ⟨p,hp,hpk,hpn,hK,hqlo⟩ := hd
        refine Transfer.transfer_dvd hp hpk hpn hK (by omega)
          (Transfer.transfer_threshold_size hp hpk hpn hK hqlo) ?_
        by_cases he : k/p = 2
        · rw [he] at hqlo ⊢
          have hs : Sk 2 = 2 := by
            unfold Sk
            rw [Nat.prime_two.primeFactors,Finset.sup_singleton,Nat.prime_two.factorization_self]
            norm_num
          rw [hs] at hqlo
          exact BinaryMix.binary _ (by omega)
        have hqu : n/p < 5*(k/p) := by
          by_contra! hh
          have ht := Nat.mul_le_mul_left p hh
          rw [Nat.mul_left_comm p 5, Nat.mul_div_cancel' hpk,Nat.mul_div_cancel' hpn] at ht
          omega
        exact ih _ (Nat.div_lt_self (by omega) hp.one_lt) (by omega) _ hqlo hqu
      rcases lt_trichotomy n (2*k) with hn|hn|hn
      · exact h1 k n hk hlow hn hq hd
      · subst n
        by_cases he : 2 ∣ k
        · exact fun x _ _ _ _ => Transfer.even_double hk he x
        exact h2 k hk (Nat.odd_iff.mpr (by omega)) hlow (odd_boundary hk hlow hd)
      have hd' := no_divisor hk hn hd
      rcases lt_trichotomy n (3*k) with hu|hu|hu
      · let r := n - 2*k
        have hr : 0 < r := by omega
        have hrk : r < k := by omega
        have he : n = 2*k+r := by omega
        apply from_sparse hk hn
        intro E hs hl b hb hub only bound hz
        obtain ⟨i,h,d,hi,hik,hh,hd0,dd,h0,hflip,hj,hsc,_,ht,hlow'⟩ :=
          Core.controller hk hr hrk he
        have hloc := Core.localize _ hk hr he hi hh hd0 dd ht hlow'
        obtain ⟨y,hy,D,A,hD,hA,hDA,hP⟩ := h3 k n r hk hr hrk he (coprime_strip (t := 2) hk hn hu hd') E b hs
          (fun p hpm hpk => hl p (Finset.mem_filter.mpr ⟨hpm,hpk⟩)) hb hub only bound
          (fun Q cq hq h => hz Q cq hq fun p hpm => h p (Finset.mem_filter.mp hpm).1 (Finset.mem_filter.mp hpm).2)
          i h d hi hik hh hd0 dd (Core.Done n k r) h0 hflip hj hsc hloc
        have hsy : ∑ j, y j = 0 := by
          rw [OMA.R_the_sharp_dimension_threshold_for_finite_k_ary_averaging_p_0027_R1.sum_reach
            (by omega) hy]
          exact_mod_cast hs
        obtain ⟨w,hw,hw'⟩ := Core.enter hk hrk.le he hsy D A hD hA hDA
        obtain ⟨z,hz,hc⟩ := Core.Done.run hP hw'
        exact ⟨z,(hy.trans hw).trans hz,hc⟩
      · subst n
        exact three_band k (by omega)
      · by_cases hfour : 4*k ≤ n
        · exact four_band hk hfour
        have hlt : n < 4*k := by omega
        apply from_sparse hk hn
        intro E hs hl b hb hub only bound hz
        refine h4 k n hk hu hlt (coprime_strip (t := 3) hk hu hlt hd') E b hs
          (fun p hpm hpk => hl p (Finset.mem_filter.mpr ⟨hpm,hpk⟩)) hb hub only bound ?_
        exact fun P cp hp h => hz P cp hp fun p hpm =>
          h p (Finset.mem_filter.mp hpm).1 (Finset.mem_filter.mp hpm).2
  exact fun k hk n hl hu _ => suff k hk n hl hu
end

end OMA.R_the_sharp_dimension_threshold_for_finite_k_ary_averaging_p_0027_R1_H1_R1_H2_R1_H2_R1

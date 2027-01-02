import OMAReductions.R_mo_113959_R1_H2_R3_H2_R1

-- Credit: @djinyus
-- Source: https://mathoverflow.net/questions/113959/a-function-whose-fixed-points-are-the-primes
-- The question about a recurring prime and the unbounded multiplicity
-- observation are from Can I play with Mathness, https://mathoverflow.net/a/129317
/-!
We quantify multiplicity by restricting the prime to at most three times
the length of the prefix. For long enough prefixes without a prime term
some such least factor must occur more than B times. Otherwise every
large subset of positions contains an index with a large prime, by
Chebyshev. Removing such indices bounds the squared growth by a linear
function, contradicting strict increase of the integer orbit.
-/

namespace OMA.R_mo_113959_R1_H2_R3_H2_R1_H2_R1
open OMA.S_mo_113959 Finset Filter Function

theorem sparse (B : ℕ) :
    ∃ L : ℕ, ∀ t > L, B * Nat.primeCounting (3*t) < t := by
  have large : Tendsto (fun t : ℕ => (↑(3*t) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono
      (f := fun t : ℕ => t) (fun t => show t ≤ 3*t by omega) tendsto_id)
  have he := large.eventually (Chebyshev.eventually_primeCounting_le (by norm_num : (0 : ℝ) < 1))
  have hl := (Real.tendsto_log_atTop.comp large).eventually
    (eventually_gt_atTop (3 * (B : ℝ) * (Real.log 4 + 1)))
  obtain ⟨L,hL⟩ := eventually_atTop.mp (he.and hl)
  refine ⟨L, fun t ht => ?_⟩
  obtain ⟨h,hh⟩ := hL t ht.le
  simp only [Function.comp_apply, Nat.floor_natCast] at h hh
  have ht' : 0 < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
  have pos : 0 < Real.log ((↑(3*t) : ℝ)) := lt_of_le_of_lt (by positivity) hh
  have aux := (le_div_iff₀ pos).mp h
  have hcast : (B : ℝ) * (Nat.primeCounting (3*t) : ℝ) < t := by
    apply lt_of_mul_lt_mul_right _ pos.le
    have hu := mul_le_mul_of_nonneg_left aux (Nat.cast_nonneg B)
    have hv := mul_lt_mul_of_pos_right hh ht'
    push_cast at hu hv ⊢
    linarith
  exact_mod_cast hcast

theorem growth_budget (B L T : ℕ)
    (sparse' : ∀ t > L, B * Nat.primeCounting (3*t) < t)
    (p : ℕ → ℕ) (pr : ∀ i, (p i).Prime)
    (s : Finset ℕ) (size : s.card ≤ T)
    (cap : ∀ q ≤ 3*T, (s.filter (fun i => p i = q)).card ≤ B) :
    (∏ i ∈ s, (p i + 1)^2) ≤ 4^L * (s.card+1) * ∏ i ∈ s, (p i)^2 := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases small : s.card ≤ L
    · calc
        _ ≤ ∏ i ∈ s, 4 * (p i)^2 := by
          apply prod_le_prod'
          intro i _
          nlinarith [(pr i).two_le]
        _ ≤ _ := by
          rw [prod_mul_distrib, prod_const]
          exact Nat.mul_le_mul_right _ ((Nat.pow_le_pow_right (by decide : 0 < 4) small).trans
            (Nat.le_mul_of_pos_right _ (by omega)))
    have big : ∃ i ∈ s, 3*s.card < p i := by
      by_contra! h
      have count := card_le_mul_card_image_of_maps_to
        (f := p) (s := s) (t := (3*s.card).primesLE)
        (fun i hi => Nat.mem_primesLE.mpr ⟨h i hi, pr i⟩) B
        (fun q hq => cap q ((Nat.mem_primesLE.mp hq).1.trans (by omega)))
      rw [Nat.primesLE_card_eq_primeCounting] at count
      exact (sparse' _ (by omega)).not_ge count
    obtain ⟨i,hi,hu⟩ := big
    have h := ih (s.erase i) (erase_ssubset hi) (card_erase_le.trans size)
      (fun q hq => (card_le_card (filter_subset_filter _ (erase_subset i s))).trans (cap q hq))
    have step : (p i+1)^2 * s.card ≤ (s.card+1) * (p i)^2 := by
      nlinarith [Nat.mul_le_mul_right (p i) hu.le]
    rw [card_erase_add_one hi] at h
    rw [← mul_prod_erase _ _ hi, ← mul_prod_erase s (fun j => (p j)^2) hi]
    refine (Nat.mul_le_mul_left _ h).trans ?_
    calc
      _ = 4^L * ((p i+1)^2 * s.card) * (∏ j ∈ s.erase i, (p j)^2) := by ring
      _ ≤ 4^L * ((s.card+1) * (p i)^2) * (∏ j ∈ s.erase i, (p j)^2) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ step)
      _ = _ := by ring

theorem walk (n : ℕ) (hn : 2 ≤ n) (T : ℕ) (bad : ∀ i < T, ¬ (f^[i] n).Prime) :
    let p (i : ℕ) := (f^[i] n).minFac
    T + 2 ≤ f^[T] n ∧
    (f^[T] n)^2 * (∏ i ∈ range T, (p i)^2) ≤ n^2 * ∏ i ∈ range T, (p i+1)^2 := by
  intro p
  induction T with
  | zero => simp [hn]
  | succ T ih =>
    specialize ih (fun i hi => bad i (by omega))
    let x := f^[T] n
    have hx : T + 2 ≤ x := ih.1
    have hq : 1 < x / x.minFac := by
      have q := Nat.div_pos (Nat.minFac_le (show 0 < x by omega)) (Nat.minFac_pos x)
      by_contra! h
      have he := Nat.div_mul_cancel (Nat.minFac_dvd x)
      rw [show x / x.minFac = 1 by omega, one_mul] at he
      exact bad T (by omega) (Nat.prime_def_minFac.mpr ⟨by change 2 ≤ x; omega, he⟩)
    have hmul : f x * p T ≤ x * (p T + 1) := by
      change (x + x / x.minFac - 1) * x.minFac ≤ x * (x.minFac + 1)
      refine le_trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) ?_
      rw [add_mul, Nat.div_mul_cancel (Nat.minFac_dvd x), mul_add, mul_one]
    rw [iterate_succ_apply', prod_range_succ, prod_range_succ]
    constructor
    · change T + 1 + 2 ≤ x + x / x.minFac - 1
      omega
    · calc
        _ = (f x * p T)^2 * (∏ i ∈ range T, (p i)^2) := by
          dsimp [x]
          ring
        _ ≤ (x * (p T+1))^2 * (∏ i ∈ range T, (p i)^2) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hmul 2)
        _ = (x^2 * (∏ i ∈ range T, (p i)^2)) * (p T+1)^2 := by ring
        _ ≤ _ := by
          rw [← mul_assoc (n^2)]
          exact Nat.mul_le_mul_right _ ih.2

/-- Uniform in the start, with an explicit dependence on its size.
No parity assumption is needed for this estimate. -/
theorem multiplicity (B : ℕ) :
    ∃ C : ℕ, ∀ n ≥ 2, ∀ T > C*n^2, (∀ i < T, ¬ (f^[i] n).Prime) →
      ∃ q ≤ 3*T, B < ((range T).filter (fun i => (f^[i] n).minFac = q)).card := by
  obtain ⟨L,hL⟩ := sparse B
  refine ⟨4^L, ?_⟩
  intro n hn T ht bad
  by_contra! cap
  let p (i : ℕ) := (f^[i] n).minFac
  have high (i : ℕ) : 2 ≤ f^[i] n := by
    induction i with
    | zero => exact hn
    | succ i ih =>
      rw [iterate_succ_apply']
      have h := Nat.div_pos (Nat.minFac_le (show 0 < f^[i] n by omega))
        (Nat.minFac_pos (f^[i] n))
      change 2 ≤ f^[i] n + f^[i] n / (f^[i] n).minFac - 1
      omega
  have pr (i : ℕ) : (p i).Prime :=
    Nat.minFac_prime (by have := high i; omega)
  have lim := growth_budget B L T hL p pr (range T) (by simp) cap
  rw [card_range] at lim
  obtain ⟨lo, cost⟩ := walk n hn T bad
  have h : (f^[T] n)^2 ≤ 4^L*n^2*(T+1) := by
    have pos : 0 < ∏ i ∈ range T, (p i)^2 :=
      prod_pos (fun i _ => pow_pos (pr i).pos _)
    apply le_of_mul_le_mul_right _ pos
    refine cost.trans ((Nat.mul_le_mul_left _ lim).trans ?_)
    exact le_of_eq (by ring)
  have h₁ := Nat.mul_le_mul_right (T+1) ht.le
  have h₂ := Nat.pow_le_pow_left lo 2
  nlinarith

-- An orbit with a recurring least prime factor.
def H1 : Prop :=
  ∀ n : ℕ, 300 < n → Odd n → ¬ n.Prime → ¬ 3 ∣ n → n % 8 ≠ 3 →
    (¬ ∃ p a : ℕ, p.Prime ∧ Odd p ∧ 1 < a ∧ Odd a ∧ p ≤ a.minFac ∧
      n + 1 = (p + 1) * a) →
    (∃ p : ℕ, ∀ K : ℕ, ∃ i ≥ K, (f^[i] n).minFac = p) →
    ∃ k : ℕ, (f^[k] n).Prime

-- If every fixed factor disappears, ask for a uniform cap only
-- along a subsequence of prefixes and only up to the moving cutoff.
def H2 : Prop :=
  ∀ n : ℕ, 300 < n → Odd n → ¬ n.Prime → ¬ 3 ∣ n → n % 8 ≠ 3 →
    (¬ ∃ p a : ℕ, p.Prime ∧ Odd p ∧ 1 < a ∧ Odd a ∧ p ≤ a.minFac ∧
      n + 1 = (p + 1) * a) →
    (∀ p : ℕ, ∃ K : ℕ, ∀ i ≥ K, (f^[i] n).minFac ≠ p) →
    ∃ B : ℕ, ∀ K : ℕ, ∃ T ≥ K, ∀ q ≤ 3*T,
      ((range T).filter (fun i => (f^[i] n).minFac = q)).card ≤ B

theorem main : H1 → H2 → OMA.R_mo_113959_R1_H2_R3_H2_R1.H2 := by
  intro recurrent escaping n hn ho hp h3 h8 hroot
  by_cases r : ∃ p : ℕ, ∀ K : ℕ, ∃ i ≥ K, (f^[i] n).minFac = p
  · exact recurrent n hn ho hp h3 h8 hroot r
  push Not at r
  obtain ⟨B,hB⟩ := escaping n hn ho hp h3 h8 hroot r
  by_contra! bad
  obtain ⟨C,hC⟩ := multiplicity B
  obtain ⟨T,ht,cap⟩ := hB (C*n^2+1)
  obtain ⟨q,hq,gt⟩ := hC n (by omega) T (by omega) (fun i _ => bad i)
  exact gt.not_ge (cap q hq)

end OMA.R_mo_113959_R1_H2_R3_H2_R1_H2_R1

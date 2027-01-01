import OMAReductions.R_oeis_a174583_R1

/-! A block-averaged parity minorant for prime pairs at decimal shifts.
We use the arithmetic Möbius function on each coordinate separately.
A square is the only rough composite that can escape the positive sign. -/

namespace OMA.R_oeis_a174583_R1_H1_R1

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

/-- In the rough range every composite is a product of exactly two primes. -/
lemma rough_composite {x : ℕ} (hx : 2 ≤ x) (h : x < x.minFac ^ 3) (hn : ¬x.Prime) :
    x.minFac.Prime ∧ (x / x.minFac).Prime := by
  have hp := Nat.minFac_prime (show x ≠ 1 by omega)
  have e := Nat.mul_div_cancel' (Nat.minFac_dvd x)
  let q := x / x.minFac
  have hq : 2 ≤ q := hp.two_le.trans (Nat.minFac_le_div (by omega) hn)
  refine ⟨hp, ?_⟩
  change q.Prime
  by_contra hc
  have hd : q ∣ x := ⟨x.minFac, by rw [mul_comm]; exact e.symm⟩
  have hq' := Nat.minFac_prime (show q ≠ 1 by omega)
  have hle := Nat.minFac_le_of_dvd hq'.two_le ((Nat.minFac_dvd q).trans hd)
  have hsq : x.minFac ^ 2 ≤ q :=
    (Nat.pow_le_pow_left hle 2).trans (Nat.minFac_sq_le_self (by omega) hc)
  apply (not_le.mpr h)
  rw [show x.minFac ^ 3 = x.minFac * x.minFac ^ 2 by ring]
  exact (Nat.mul_le_mul_left x.minFac hsq).trans_eq e

lemma rough_sign {x : ℕ} (hx : 2 ≤ x) (h : x < x.minFac ^ 3) (hn : ¬x.Prime) :
    μ x = 1 ∨ (x.minFac ^ 2 = x ∧ μ x = 0) := by
  obtain ⟨hp, hq⟩ := rough_composite hx h hn
  have e := Nat.mul_div_cancel' (Nat.minFac_dvd x)
  by_cases he : x.minFac = x / x.minFac
  · have sq : x.minFac ^ 2 = x := by
      rw [sq]
      exact (congrArg (x.minFac * ·) he).trans e
    right
    refine ⟨sq, ?_⟩
    exact (congrArg (fun y => μ y) sq).symm.trans
      (by rw [moebius_apply_prime_pow hp (by decide : (2 : ℕ) ≠ 0)]; norm_num)
  have hc := hp.coprime_iff_not_dvd.mpr (mt (Nat.prime_dvd_prime_iff_eq hp hq).mp he)
  left
  exact (congrArg (fun y => μ y) e).symm.trans
    ((isMultiplicative_moebius.map_mul_of_coprime hc).trans
      (by rw [moebius_apply_prime hp, moebius_apply_prime hq]; norm_num))

lemma sign_minorant {x y : ℕ} (hx : 2 ≤ x) (hy : 2 ≤ y)
    (h : x < x.minFac ^ 3) (k : y < y.minFac ^ 3) :
    -(μ x + μ y) ≤ 2 * (if x.Prime ∧ y.Prime then (1 : ℤ) else 0) +
      (if x.minFac^2 = x then 1 else 0) + (if y.minFac^2 = y then 1 else 0) := by
  by_cases p : x.Prime
  · rw [moebius_apply_prime p]
    by_cases q : y.Prime
    · rw [moebius_apply_prime q, if_pos ⟨p, q⟩]
      split_ifs <;> omega
    rw [if_neg (fun h' => q h'.2)]
    rcases rough_sign hy k q with e | ⟨s,e⟩
    · split_ifs <;> omega
    rw [if_pos s]
    split <;> omega
  rw [if_neg (fun h' => p h'.1)]
  have lb : -1 ≤ μ y := (abs_le.mp abs_moebius_le_one).1
  rcases rough_sign hx h p with e | ⟨s,e⟩
  · split_ifs <;> omega
  rw [if_pos s]
  split <;> omega

lemma square_loss (D a : ℕ) (ha : a ≤ 2 * D) (T : Finset ℕ) (ht : T ⊆ range D) :
    (∑ n ∈ T, if (a+n).minFac^2 = a+n then (1 : ℤ) else 0) ≤ (Nat.sqrt (3 * D) : ℤ) := by
  rw [Finset.sum_boole]
  let U := T.filter fun n => (a+n).minFac^2 = a+n
  have hc : U.card ≤ (Icc 1 (Nat.sqrt (3 * D))).card := by
    apply Finset.card_le_card_of_injOn (fun n => (a+n).minFac)
    · intro n hn
      obtain ⟨u,v⟩ := Finset.mem_filter.mp hn
      have hlt := Finset.mem_range.mp (ht u)
      refine Finset.mem_Icc.mpr ⟨Nat.minFac_pos _, Nat.le_sqrt.mpr ?_⟩
      rw [← sq, v]
      omega
    intro n hn m hm e
    have eq := congrArg (fun t : ℕ => t^2) e
    change (a+n).minFac^2 = (a+m).minFac^2 at eq
    rw [(Finset.mem_filter.mp hn).2, (Finset.mem_filter.mp hm).2] at eq
    omega
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hc
  exact_mod_cast hc

/-- The signed count on any rough subset only costs two square errors. -/
theorem parity_bound (D : ℕ) (hd : 2 ≤ D) (T : Finset ℕ) (ht : T ⊆ range D)
    (hr : ∀ n ∈ T, 3 * D < (D+n).minFac^3 ∧ 3 * D < (2*D+n).minFac^3) :
    (∑ n ∈ T, -(μ (D+n) + μ (2*D+n))) ≤
      2 * (((range D).filter fun n => (D+n).Prime ∧ (2*D+n).Prime).card : ℤ) +
        2 * (Nat.sqrt (3*D) : ℤ) := by
  have hi := Finset.sum_le_sum (s := T) (fun n hn => by
    have u := Finset.mem_range.mp (ht hn)
    obtain ⟨a,b⟩ := hr n hn
    exact sign_minorant (x := D+n) (y := 2*D+n) (by omega) (by omega) (by omega) (by omega))
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole] at hi
  have sub := Finset.card_le_card
    (Finset.filter_subset_filter (fun n => (D+n).Prime ∧ (2*D+n).Prime) ht)
  have l := square_loss D D (by omega) T ht
  have r := square_loss D (2 * D) le_rfl T ht
  omega

lemma decimal_growth (m : ℕ) (hm : 9 ≤ m) : 19200 * m^4 ≤ 10^m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have e : (2 * (m+1)) ^ 4 ≤ (3*m)^4 := Nat.pow_le_pow_left (by omega) _
    rw [mul_pow, mul_pow] at e
    rw [pow_succ 10]
    omega

lemma square_budget (m D : ℕ) (h : 19200 * m^4 ≤ D) :
    80 * m^2 * Nat.sqrt (3*D) ≤ D := by
  apply (pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : (2 : ℕ) ≠ 0)).mp
  have hs : Nat.sqrt (3*D)^2 ≤ 3*D := by rw [sq]; exact Nat.sqrt_le _
  calc
    _ = (80 * m^2)^2 * Nat.sqrt (3*D)^2 := by rw [mul_pow]
    _ ≤ (80 * m^2)^2 * (3*D) := Nat.mul_le_mul_left _ hs
    _ = (19200 * m^4) * D := by ring
    _ ≤ D^2 := by rw [sq]; exact Nat.mul_le_mul_right _ h

lemma deficient_scale (m D : ℕ) (hd : 2 ≤ D) (hg : 19200 * m^4 ≤ D)
    (bad : 10 * m^2 * ((range D).filter fun n => (D+n).Prime ∧ (2*D+n).Prime).card ≤ D) :
    let R := (range D).filter fun n =>
      3 * D < (D+n).minFac^3 ∧ 3 * D < (2*D+n).minFac^3
    (m : ℚ)^2 / D * ((∑ n ∈ R, -(μ (D+n) + μ (2*D+n)) : ℤ) : ℚ) ≤ 9/40 := by
  intro R
  have hb := parity_bound D hd R (filter_subset _ _) (fun _ hn => (mem_filter.mp hn).2)
  have h := mul_le_mul_of_nonneg_left hb (by positivity : (0 : ℤ) ≤ 40 * (m : ℤ)^2)
  have p : (10 : ℤ) * m^2 *
      ((range D).filter fun n => (D+n).Prime ∧ (2*D+n).Prime).card ≤ D := by
    exact_mod_cast bad
  have q : (80 : ℤ) * m^2 * (Nat.sqrt (3*D) : ℤ) ≤ D := by exact_mod_cast square_budget m D hg
  have b : (40 : ℤ) * m^2 * (∑ n ∈ R, -(μ (D+n) + μ (2*D+n))) ≤ 9 * D := by
    linarith
  have pos : (0 : ℚ) < D := by exact_mod_cast (show 0 < D by omega)
  rw [div_mul_eq_mul_div, div_le_div_iff₀ pos (by norm_num)]
  rw [mul_comm _ (40 : ℚ), ← mul_assoc]
  exact_mod_cast b

/-- Sieve one translated coordinate by inclusion-exclusion. -/
lemma rough_indicator (D x : ℕ) (hx : 2 ≤ x) (hx' : x ≤ 3*D) :
    let P := (range (3*D+1)).filter fun p => p.Prime ∧ p^3 ≤ 3*D
    (if 3*D < x.minFac^3 then (1 : ℤ) else 0) =
      ∑ s ∈ P.powerset, if (∏ p ∈ s, p) ∣ x then (-1 : ℤ)^s.card else 0 := by
  intro P
  have iff' : 3*D < x.minFac^3 ↔ ∀ p ∈ P, ¬p ∣ x := by
    constructor
    · intro h p hp hdiv
      obtain ⟨_,hpr,hc⟩ := mem_filter.mp hp
      exact (not_le.mpr h) ((Nat.pow_le_pow_left
        (Nat.minFac_le_of_dvd hpr.two_le hdiv) 3).trans hc)
    intro h
    by_contra! hn
    have hle := Nat.minFac_le (show 0 < x by omega)
    exact h x.minFac (mem_filter.mpr ⟨mem_range.mpr (by omega),
      Nat.minFac_prime (by omega), hn⟩) (Nat.minFac_dvd _)
  rw [if_congr iff' rfl rfl, ← Finset.prod_boole]
  let f := fun p : ℕ => if p ∣ x then (-1 : ℤ) else 0
  have e : (∏ p ∈ P, if ¬p ∣ x then (1 : ℤ) else 0) = ∏ p ∈ P, (f p + 1) := by
    refine prod_congr rfl fun p _ => ?_
    by_cases h : p ∣ x <;> simp [f,h]
  rw [e, Finset.prod_add_one]
  refine sum_congr rfl fun s hs => ?_
  have h : (∀ p ∈ s, p ∣ x) ↔ (∏ p ∈ s, p) ∣ x := by
    constructor
    · exact Finset.prod_primes_dvd x fun p hp =>
        (mem_filter.mp ((mem_powerset.mp hs) hp)).2.1.prime
    intro u p hp
    exact dvd_trans (Finset.dvd_prod_of_mem (fun i => i) hp) u
  unfold f
  rw [Finset.prod_ite_zero, Finset.prod_const, if_congr h rfl rfl]

/-- A single rough-weighted progression sum. The other coordinate
appears only through a congruence, with moduli truncated at 3D. -/
lemma switch_coordinate (D a b : ℕ) (hb : 2 ≤ b) (hb' : b ≤ 2*D) (w : ℕ → ℤ) :
    let P := (range (3*D+1)).filter fun p => p.Prime ∧ p^3 ≤ 3*D
    let U := (range D).filter fun n => 3*D < (a+n).minFac^3
    (∑ n ∈ U.filter (fun n => 3*D < (b+n).minFac^3), w (a+n)) =
      ∑ s ∈ P.powerset.filter (fun s => (∏ p ∈ s, p) ≤ 3*D),
        (-1 : ℤ)^s.card * ∑ n ∈ U.filter (fun n => (∏ p ∈ s, p) ∣ b+n), w (a+n) := by
  intro P U
  rw [sum_filter]
  calc
    _ = ∑ n ∈ U, ∑ s ∈ P.powerset,
        (if (∏ p ∈ s, p) ∣ b+n then (-1 : ℤ)^s.card else 0) * w (a+n) := by
      apply sum_congr rfl
      intro n hn
      have hu := mem_range.mp (mem_filter.mp hn).1
      rw [← sum_mul, ← rough_indicator D (b+n) (by omega) (by omega)]
      split <;> simp
    _ = _ := by
      rw [sum_comm, sum_filter]
      apply sum_congr rfl
      intro s _
      by_cases small : (∏ p ∈ s, p) ≤ 3*D
      · rw [if_pos small, mul_sum]
        conv_rhs => rw [sum_filter]
        apply sum_congr rfl
        intro n _
        split <;> simp
      rw [if_neg small]
      apply sum_eq_zero
      intro n hn
      have hu := mem_range.mp (mem_filter.mp hn).1
      have nv : ¬ (∏ p ∈ s, p) ∣ b+n :=
        fun v => small ((Nat.le_of_dvd (by omega : 0 < b+n) v).trans (by omega))
      rw [if_neg nv, zero_mul]

lemma progression_identity (D : ℕ) (hd : 2 ≤ D) :
    let P := (range (3*D+1)).filter fun p => p.Prime ∧ p^3 ≤ 3*D
    let W := fun a b : ℕ =>
      let U := (range D).filter fun n => 3*D < (a+n).minFac^3
      ∑ s ∈ P.powerset.filter (fun s => (∏ p ∈ s, p) ≤ 3*D),
        (-1 : ℤ)^s.card * ∑ n ∈ U.filter (fun n => (∏ p ∈ s, p) ∣ b+n),
          (-20 * μ (a+n) - 3)
    let R := (range D).filter fun n =>
      3 * D < (D+n).minFac^3 ∧ 3 * D < (2*D+n).minFac^3
    W D (2*D) + W (2*D) D =
      20 * (∑ n ∈ R, -(μ (D+n) + μ (2*D+n))) - 6 * (R.card : ℤ) := by
  intro P W R
  let w : ℕ → ℤ := fun x => -20 * μ x - 3
  have l : W D (2*D) = ∑ n ∈ R, w (D+n) := by
    have e := switch_coordinate D D (2*D) (by omega) le_rfl w
    dsimp only at e
    rw [filter_filter] at e
    exact e.symm
  have r : W (2*D) D = ∑ n ∈ R, w (2*D+n) := by
    have e := switch_coordinate D (2*D) D hd (by omega) w
    dsimp only at e
    rw [filter_comm, filter_filter] at e
    exact e.symm
  rw [l, r, ← sum_add_distrib, mul_sum,
    show 6 * (R.card : ℤ) = ∑ _n ∈ R, (6 : ℤ) by simp [mul_comm],
    ← sum_sub_distrib]
  refine sum_congr rfl fun n _ => ?_
  unfold w
  ring

/-- A density input for the unsigned rough pair sieve, averaged over
blocks of decimal exponents. Neither coordinate is required to be prime. -/
def H1 : Prop :=
  ∀ K : ℕ, ∃ M ≥ K, 3 * (M : ℚ) / 4 <
    ∑ m ∈ Ico M (2*M),
      let D : ℕ := 10^m
      let R := (range D).filter fun n =>
        3 * D < (D+n).minFac^3 ∧ 3 * D < (2*D+n).minFac^3
      (m : ℚ)^2 / D * R.card

/-- A signed input on single-coordinate rough sums in progressions.
The signs of individual scales and individual moduli need not be controlled. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ M ≥ K, (0 : ℚ) ≤
    ∑ m ∈ Ico M (2*M),
      let D : ℕ := 10^m
      let P := (range (3*D+1)).filter fun p => p.Prime ∧ p^3 ≤ 3*D
      let W := fun a b : ℕ =>
        let U := (range D).filter fun n => 3*D < (a+n).minFac^3
        ∑ s ∈ P.powerset.filter (fun s => (∏ p ∈ s, p) ≤ 3*D),
          (-1 : ℤ)^s.card * ∑ n ∈ U.filter (fun n => (∏ p ∈ s, p) ∣ b+n),
            (-20 * μ (a+n) - 3)
      (m : ℚ)^2 / D * (W D (2*D) + W (2*D) D : ℤ)

lemma winning_scale {M : ℕ} {f g : ℕ → ℚ}
    (hf : 3 * (M : ℚ) / 4 < ∑ m ∈ Ico M (2*M), f m)
    (hg : 0 ≤ ∑ m ∈ Ico M (2*M), g m) :
    ∃ m ∈ Ico M (2*M), 9/2 < g m + 6 * f m := by
  by_contra! h
  have e := sum_le_sum (s := Ico M (2*M)) h
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul,
    Nat.card_Ico, show 2*M-M = M by omega] at e
  linarith

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_oeis_a174583_R1.H1 := by
  intro h1 h2 K
  obtain ⟨N,hn⟩ := h2
  obtain ⟨M, hM, hf⟩ := h1 (max (max (K+1) N) 9)
  obtain ⟨m, hm, win⟩ := winning_scale hf (hn M (by omega))
  have hm' := mem_Ico.mp hm
  have h9 : 9 ≤ m := by omega
  let D := (10 : ℕ)^m
  have hd : 2 ≤ D := by
    have h := decimal_growth m h9
    have u : 1 ≤ m^4 := one_le_pow₀ (by omega)
    unfold D
    omega
  refine ⟨m-1, by omega, ?_⟩
  rw [Nat.sub_add_cancel (by omega : 1 ≤ m)]
  change D < 10 * m^2 * ((range D).filter fun n => (D+n).Prime ∧ (2*D+n).Prime).card
  by_contra! bad
  have v := deficient_scale m D hd (decimal_growth m h9) bad
  let R := (range D).filter fun n =>
    3 * D < (D+n).minFac^3 ∧ 3 * D < (2*D+n).minFac^3
  let T := ∑ n ∈ R, -(μ (D+n) + μ (2*D+n))
  have e := progression_identity D hd
  let A := (m : ℚ)^2 / D
  have w : 9/2 < A * ((20*T - 6 * R.card : ℤ) : ℚ) + 6 * (A * R.card) := by
    dsimp only at e
    rw [← e]
    exact win
  change A * (T : ℚ) ≤ 9/40 at v
  push_cast at w
  linarith

end OMA.R_oeis_a174583_R1_H1_R1


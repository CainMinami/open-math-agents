import OMAStatements.S_mo_371297

-- Reduction mo-371297.R3 of Integers $n$ such that $n ^ d + (n + 1) ^ d$ is never prime
-- Credit: @MonMothma1ABY

/-!
Count each base in [X, 2X) at the least k such that the exponent 2^k
gives a prime sum, if such a k exists. A single level might account for
many bases. Alternatively, many levels could each capture a small share.

The unconditional sieve below proves that each fixed positive exponent
gives prime sums on a vanishing fraction of the interval. It uses one
forbidden residue per prime in a progression. Its threshold depends on
the exponent.

H2 controls a single level when the level and interval grow together.
H1 bounds the contribution of small classes by weighting each base by
the number of times the size of its class can double within X. Each
hypothesis concerns finite counts. In the proof the cutoff is taken
after choosing a finite set of bases and a witness for each of them.
-/

namespace OMA.R_mo_371297_R3

open Filter Finset ArithmeticFunction.vonMangoldt
open scoped Topology BigOperators

/-- For each finite prefix, count a base only at its first prime level.
The integer weight per base is the base-two logarithm of the reciprocal
frequency of that level, rounded down. Empty levels contribute zero. -/
def H1 : Prop := ∃ C : ℕ, ∀ X K : ℕ,
  let c := fun k : ℕ =>
    Finset.card {n ∈ Ico X (2 * X) |
      (n ^ (2 ^ k) + (n + 1) ^ (2 ^ k)).Prime ∧
      ∀ j < k, ¬ (n ^ (2 ^ j) + (n + 1) ^ (2 ^ j)).Prime}
  ∑ k ∈ range K, c k * Nat.log 2 (X / c k) ≤ C * X

/-- No single high level captures a fixed positive proportion of a large interval
as first occurrences. Both parameters must be large, with no relation between them. -/
def H2 : Prop := ∀ A : ℕ, ∃ L : ℕ, ∀ X ≥ L, ∀ k ≥ L,
  A * Finset.card {n ∈ Ico X (2 * X) |
      (n ^ (2 ^ k) + (n + 1) ^ (2 ^ k)).Prime ∧
      ∀ j < k, ¬ (n ^ (2 ^ j) + (n + 1) ^ (2 ^ j)).Prime} ≤ X

/-- For the prime terms use u ≤ exp u with u = (x - 1) log n.
The nonprime terms already have a summable bound at x = 1. -/
lemma estimate_term {q : ℕ} (a : ZMod q) {x : ℝ} (hx : x ∈ Set.Ioc 1 2)
    (n : ℕ) :
    ‖(x - 1) * (residueClass a n / (n : ℝ) ^ x)‖ ≤
      (if n.Prime ∧ (n : ZMod q) = a then (1 : ℝ) / n else 0) +
      (if n.Prime then 0 else residueClass a n) / (n : ℝ) := by
  have hx' := sub_pos.mpr hx.1
  have ha := residueClass_nonneg a n
  rw [Real.norm_of_nonneg (by positivity)]
  by_cases hn : n = 0
  · simp [hn, residueClass_apply_zero]
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have hn0 : (0 : ℝ) < n := by positivity
  by_cases hp : n.Prime
  · simp only [hp, if_true, zero_div, add_zero, true_and]
    split_ifs with h
    · rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) hn0,
          one_mul, ← le_div_iff₀ hn0, ← Real.rpow_sub_one hn0.ne',
          Real.rpow_def_of_pos hn0]
      have hlog := (residueClass_le a n).trans ArithmeticFunction.vonMangoldt_le_log
      nlinarith [Real.add_one_le_exp (Real.log n * (x - 1))]
    · simp [residueClass, h]
  · simp only [hp, false_and, if_false, zero_add]
    calc
      _ ≤ 1 * (residueClass a n / (n : ℝ) ^ x) :=
        mul_le_mul_of_nonneg_right (by linarith [hx.2]) (by positivity)
      _ ≤ _ := by
        rw [one_mul]
        exact div_le_div_of_nonneg_left ha hn0 (by
          exact (Real.rpow_one (n : ℝ)).symm.le.trans <|
            Real.rpow_le_rpow_of_exponent_le hn' hx.1.le)

/-- The pole at 1 forces the reciprocal primes in this progression to have divergent sum. -/
lemma reciprocal_divergence {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a) :
    ¬ Summable (fun n : ℕ =>
      if n.Prime ∧ (n : ZMod q) = a then (1 : ℝ) / n else 0) := by
  intro h
  have hu := h.add (summable_residueClass_non_primes_div a)
  let f := fun (x : ℝ) (n : ℕ) => (x - 1) * (residueClass a n / (n : ℝ) ^ x)
  have hx : Tendsto (fun x : ℝ => x) (𝓝[>] 1) (𝓝 1) := nhdsWithin_le_nhds
  have ht : Tendsto (fun x => ∑' n, f x n) (𝓝[>] 1) (𝓝 0) := by
    have hv : ∀ n, Tendsto (fun x => f x n) (𝓝[>] 1) (𝓝 (0 : ℝ)) := by
      intro n
      by_cases hn : n = 0
      · simp [hn, f, residueClass_apply_zero]
      have hn' : (0 : ℝ) < n := by positivity
      have hr := (tendsto_const_nhds (x := (n : ℝ))).rpow hx (.inl hn'.ne')
      have hv := (hx.sub (tendsto_const_nhds (x := (1 : ℝ)))).mul
        ((tendsto_const_nhds (x := residueClass a n)).div hr (by positivity))
      simpa [f] using hv
    have hh := tendsto_tsum_of_dominated_convergence (f := f) (g := fun _ => (0 : ℝ))
      hu hv (by
        filter_upwards [Ioc_mem_nhdsGT (show (1 : ℝ) < 2 by norm_num)] with x hx'
        exact estimate_term a hx')
    simpa using hh
  obtain ⟨C, hC⟩ := LSeries_residueClass_lower_bound ha
  have hc : Tendsto (fun x : ℝ => (q.totient : ℝ)⁻¹ - (x - 1) * C) (𝓝[>] 1)
      (𝓝 (q.totient : ℝ)⁻¹) := by
    simpa using (tendsto_const_nhds (x := (q.totient : ℝ)⁻¹)).sub
      ((hx.sub (tendsto_const_nhds (x := (1 : ℝ)))).mul (tendsto_const_nhds (x := C)))
  have hle : (q.totient : ℝ)⁻¹ ≤ 0 := by
    refine le_of_tendsto_of_tendsto hc ht ?_
    filter_upwards [Ioc_mem_nhdsGT (show (1 : ℝ) < 2 by norm_num)] with x hx'
    dsimp [f]
    rw [tsum_mul_left]
    have hpos := sub_pos.mpr hx'.1
    have hm := mul_le_mul_of_nonneg_left (hC hx') hpos.le
    rwa [mul_sub, mul_div_cancel₀ _ hpos.ne'] at hm
  have := Nat.totient_pos.mpr (NeZero.pos q)
  exact (not_lt_of_ge hle) (by positivity)

/-- Take z of order 2d and solve a = z(a+1) in the prime field. -/
lemma roots_mod_prime (d p : ℕ) (hp : p.Prime)
    (hp1 : (p : ZMod (2 * d)) = 1) :
    ∃ r < p, ∀ n : ℕ, n % p = r → p ∣ n ^ d + (n + 1) ^ d := by
  let : Fact p.Prime := ⟨hp⟩
  have hdiv : 2 * d ∣ p - 1 := by
    rw [← Nat.modEq_iff_dvd' hp.one_le, ← ZMod.natCast_eq_natCast_iff]
    simpa using hp1.symm
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp] at hg
  obtain ⟨m, hm⟩ := hdiv
  let z : ZMod p := (g : ZMod p) ^ m
  have h1 : z ^ d ≠ 1 := by
    intro hz
    have hh : g ^ (m * d) = 1 := Units.ext (by
      rw [Units.val_pow_eq_pow_val, pow_mul]
      exact hz)
    have hu := orderOf_dvd_iff_pow_eq_one.mpr hh
    rw [hg] at hu
    have hpos : 0 < m * d := by
      have h := hp.two_le
      have hh' : 0 < p - 1 := by omega
      nlinarith
    have := Nat.le_of_dvd hpos hu
    nlinarith
  have hz : z ^ d = -1 := by
    apply (sq_eq_one_iff.mp ?_).resolve_left h1
    dsimp only [z]
    rw [← pow_mul, ← pow_mul, show m * (d * 2) = orderOf g by rw [hg, hm]; ring,
      ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one]
    rfl
  have hz1 : 1 - z ≠ 0 := sub_ne_zero.mpr (by
    intro h
    exact h1 (by rw [← h, one_pow]))
  let a := z / (1 - z)
  have ha : a = z * (a + 1) := by
    dsimp [a]
    field_simp
    ring
  refine ⟨a.val, ZMod.val_lt a, fun n hn => ?_⟩
  have he : (n : ZMod p) = a := by
    rw [← ZMod.natCast_zmod_val a, ZMod.natCast_eq_natCast_iff]
    exact hn.trans (Nat.mod_eq_of_lt (ZMod.val_lt a)).symm
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [he, congrArg (fun b => b ^ d) ha, mul_pow, hz, neg_one_mul, neg_add_cancel]

lemma plentiful_primes (d C : ℕ) (hd : 0 < d) :
    ∃ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ (p : ZMod (2 * d)) = 1) ∧
      (C : ℝ) < ∑ p ∈ s, (1 : ℝ) / p := by
  let : NeZero (2 * d) := ⟨by positivity⟩
  by_contra! hc
  apply reciprocal_divergence (a := (1 : ZMod (2 * d))) isUnit_one
  apply summable_of_sum_le (c := (C : ℝ))
  · intro n
    dsimp
    split <;> positivity
  · intro t
    rw [← sum_filter]
    exact hc _ fun _ hp => (mem_filter.mp hp).2

/-- Avoiding one class per prime loses a factor at least 1 + ∑ 1/p. -/
lemma ratio_estimate {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    (1 + ∑ p ∈ s, (1 : ℝ) / p) * (∏ p ∈ s, ((p - 1 : ℕ) : ℝ)) ≤ ∏ p ∈ s, (p : ℝ) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hps ih =>
    have hp := (hs p (mem_insert_self ..)).one_le
    have hpos : (0 : ℝ) < p := by exact_mod_cast hp
    have hh := ih fun q hq => hs q (mem_insert_of_mem hq)
    have ht : 0 ≤ ∑ q ∈ s, (1 : ℝ) / q := by positivity
    rw [sum_insert hps, prod_insert hps, prod_insert hps, Nat.cast_sub hp, Nat.cast_one,
      ← mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hh hpos.le)
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have hone : (1 : ℝ) / p * p = 1 := div_mul_cancel₀ _ hpos.ne'
    linarith [show 0 ≤ (1 : ℝ) / p by positivity]

lemma common_modEq {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) {m n : ℕ}
    (he : ∀ p ∈ s, m % p = n % p) : m ≡ n [MOD ∏ p ∈ s, p] := by
  suffices ∀ a b : ℕ, a ≤ b → (∀ p ∈ s, a ≡ b [MOD p]) → a ≡ b [MOD ∏ p ∈ s, p] by
    rcases le_total m n with h | h
    · exact this m n h he
    · exact (this n m h fun p hp => (he p hp).symm).symm
  clear he m n
  intro a b hab
  induction s using Finset.induction_on with
  | empty => simp [Nat.ModEq, Nat.mod_one]
  | @insert p s hps ih =>
    intro he
    rw [prod_insert hps, Nat.modEq_iff_dvd' hab]
    have hp := hs p (mem_insert_self ..)
    have hs' := fun q (hq : q ∈ s) => hs q (mem_insert_of_mem hq)
    have hcop : p.Coprime (∏ q ∈ s, q) := by
      rw [Nat.coprime_prod_right_iff]
      intro q hq
      exact (Nat.coprime_primes hp (hs' q hq)).2 (by rintro rfl; contradiction)
    exact hcop.mul_dvd_of_dvd_of_dvd
      ((Nat.modEq_iff_dvd' hab).mp (he p (mem_insert_self ..)))
      ((Nat.modEq_iff_dvd' hab).mp (ih hs' fun q hq => he q (mem_insert_of_mem hq)))

/-- Record the quotient by the product and the residue at each prime.
The Chinese remainder theorem gives injectivity. -/
lemma sift_bound {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) (r : ℕ → ℕ)
    (hr : ∀ p ∈ s, r p < p) (T : Finset ℕ) (X : ℕ) (hT : ∀ n ∈ T, n < 2 * X)
    (ha : ∀ n ∈ T, ∀ p ∈ s, n % p ≠ r p) :
    T.card ≤ (2 * X / (∏ p ∈ s, p) + 1) * ∏ p ∈ s, (p - 1) := by
  let M := ∏ p ∈ s, p
  let A := fun p : s => (range p.val).erase (r p.val)
  let B := range (2 * X / M + 1) ×ˢ Fintype.piFinset A
  let f := fun n : ℕ => (n / M, fun p : s => n % p.val)
  have hc : B.card = (2 * X / M + 1) * ∏ p ∈ s, (p - 1) := by
    dsimp only [B]
    rw [card_product, card_range, Fintype.card_piFinset, ← Finset.prod_coe_sort s]
    congr 1
    apply prod_congr rfl
    intro p _
    dsimp [A]
    rw [card_erase_of_mem (mem_range.mpr (hr p p.property)), card_range]
  refine le_trans (card_le_card_of_injOn (s := T) (t := B) f ?_ ?_) hc.le
  · intro n hn
    refine mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right (hT n hn).le)), Fintype.mem_piFinset.mpr ?_⟩
    intro p
    exact mem_erase.mpr ⟨ha n hn p p.property,
      mem_range.mpr (Nat.mod_lt _ (hs p p.property).pos)⟩
  · intro m _ n _ he
    have hq : m / M = n / M := congrArg Prod.fst he
    have hr' : m % M = n % M :=
      common_modEq hs (fun p hp => congrFun (congrArg Prod.snd he) ⟨p, hp⟩)
    exact (Nat.mod_add_div m M).symm.trans (by rw [hq, hr', Nat.mod_add_div])

/-- For every fixed positive d, prime values have density zero on [X, 2X). -/
lemma single_exponent (d C : ℕ) (hd : 0 < d) :
    ∀ᶠ X : ℕ in atTop,
      C * Finset.card {n ∈ Ico X (2 * X) | (n ^ d + (n + 1) ^ d).Prime} ≤ X := by
  obtain ⟨s, hs, hsum⟩ := plentiful_primes d (3 * C) hd
  have hsp : ∀ p ∈ s, p.Prime := fun p h => (hs p h).1
  have hroot : ∀ p ∈ s, ∃ r < p, ∀ n : ℕ, n % p = r → p ∣ n ^ d + (n + 1) ^ d :=
    fun p h => roots_mod_prime d p (hs p h).1 (hs p h).2
  choose! r hr hdiv using hroot
  let M := ∏ p ∈ s, p
  let R := ∏ p ∈ s, (p - 1)
  have hM : 0 < M := Finset.prod_pos fun p h => (hsp p h).pos
  have hR : 3 * C * R ≤ M := by
    have h₁ : ((3 * C : ℕ) : ℝ) * (R : ℝ) ≤ M := by
      unfold R M
      rw [Nat.cast_prod, Nat.cast_prod]
      exact (mul_le_mul_of_nonneg_right (by linarith : ((3 * C : ℕ) : ℝ) ≤
        1 + ∑ p ∈ s, (1 : ℝ) / p) (by positivity)).trans (ratio_estimate hsp)
    exact_mod_cast h₁
  filter_upwards [eventually_ge_atTop M] with X hX
  let T := {n ∈ Ico X (2 * X) | (n ^ d + (n + 1) ^ d).Prime}
  have ha : ∀ n ∈ T, ∀ p ∈ s, n % p ≠ r p := by
    intro n hn p hp he
    obtain ⟨h, hprime⟩ := mem_filter.mp hn
    have hpn := (Nat.le_of_dvd hM (Finset.dvd_prod_of_mem (fun p => p) hp)).trans
      (hX.trans (mem_Ico.mp h).1)
    have hlt : p < n ^ d + (n + 1) ^ d := by
      have h₁ : n + 1 ≤ (n + 1) ^ d :=
        (pow_one (n + 1)).symm.le.trans (pow_le_pow_right₀ (by omega) hd)
      omega
    exact (Nat.prime_def_lt'.mp hprime).2 _ (hsp p hp).one_lt hlt (hdiv p hp n he)
  have hT := sift_bound hsp r hr T X (fun n h => (mem_Ico.mp (mem_filter.mp h).1).2) ha
  apply le_of_mul_le_mul_right _ (show (0 : ℕ) < 3 by decide)
  calc
    _ ≤ C * ((2 * X / M + 1) * R) * 3 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left C hT)
    _ = (2 * X / M + 1) * (3 * C * R) := by ring
    _ ≤ (2 * X / M + 1) * M := Nat.mul_le_mul_left _ hR
    _ ≤ X * 3 := by rw [add_mul, one_mul]; have := Nat.div_mul_le_self (2 * X) M; omega

-- Max Alekseyev's observation on https://mathoverflow.net/questions/371297
-- See also the odd part arguments in mo-371297.R1 and mo-371297.R2.
lemma dyadic_hit {n d : ℕ} (hn : 0 < n) (hd : 0 < d)
    (hp : (n ^ d + (n + 1) ^ d).Prime) :
    ∃ k : ℕ, (n ^ (2 ^ k) + (n + 1) ^ (2 ^ k)).Prime := by
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hd.ne'
  rw [pow_mul, pow_mul] at hp
  have h := hm.nat_add_dvd_pow_add_pow (n ^ (2 ^ k)) ((n + 1) ^ (2 ^ k))
  refine ⟨k, ?_⟩
  rcases hp.eq_one_or_self_of_dvd _ h with he | he
  · have := Nat.one_le_pow (2 ^ k) n hn
    have := Nat.one_le_pow (2 ^ k) (n + 1) (by omega)
    omega
  · rw [he]
    exact hp

/-- A finite counting lemma. If every class is small, covering many elements
requires a large total logarithmic weight. Overlap of classes is harmless. -/
lemma entropy_cover {X C B : ℕ} (T : ℕ → Finset ℕ) (S : Finset ℕ)
    (hw : ∀ K : ℕ, ∑ k ∈ range K, (T k).card * Nat.log 2 (X / (T k).card) ≤ C * X)
    (hs : ∀ k : ℕ, 2 ^ (B * (C + 1)) * (T k).card ≤ X)
    (hc : ∀ n ∈ S, ∃ k, n ∈ T k) : B * S.card ≤ X := by
  choose! f hf using hc
  let I := range (S.sup f + 1)
  have sub : S ⊆ I.biUnion T := by
    intro n hn
    exact mem_biUnion.mpr ⟨f n, mem_range.mpr (Nat.lt_succ_of_le (le_sup hn)), hf n hn⟩
  have hcard := (card_le_card sub).trans card_biUnion_le
  apply le_of_mul_le_mul_left _ (Nat.succ_pos C)
  calc
    (C + 1) * (B * S.card) = S.card * (B * (C + 1)) := by ring
    _ ≤ (∑ k ∈ I, (T k).card) * (B * (C + 1)) := Nat.mul_le_mul_right _ hcard
    _ = ∑ k ∈ I, (T k).card * (B * (C + 1)) := sum_mul ..
    _ ≤ ∑ k ∈ I, (T k).card * Nat.log 2 (X / (T k).card) := by
      refine sum_le_sum fun k _ => ?_
      rcases Nat.eq_zero_or_pos (T k).card with hz|hp
      · simp [hz]
      · exact Nat.mul_le_mul_left _ (Nat.le_log_of_pow_le (by decide)
          ((Nat.le_div_iff_mul_le hp).mpr (hs k)))
    _ ≤ C * X := hw _
    _ ≤ (C + 1) * X := Nat.mul_le_mul_right _ (Nat.le_succ _)

/-- Quantitative conclusion for every finite set of bases having a prime sum
at some positive exponent, with no common bound on their exponents. -/
lemma rare_bases (h₁ : H1) (h₂ : H2) (B : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ S : Finset ℕ, S ⊆ Ico X (2 * X) →
      (∀ n ∈ S, ∃ d : ℕ, 0 < d ∧ (n ^ d + (n + 1) ^ d).Prime) →
      B * S.card ≤ X := by
  obtain ⟨C, hw⟩ := h₁
  let A := 2 ^ (B * (C + 1))
  obtain ⟨L, ht⟩ := h₂ A
  have hlow : ∀ᶠ X : ℕ in atTop, ∀ k ∈ range L,
      A * Finset.card {n ∈ Ico X (2 * X) | (n ^ (2 ^ k) + (n + 1) ^ (2 ^ k)).Prime} ≤ X := by
    exact (Finset.eventually_all (range L)).2 fun k _ => single_exponent (2 ^ k) A (by positivity)
  filter_upwards [hlow, eventually_ge_atTop L, eventually_ge_atTop 1] with X hl hL hX
  intro S hS hprime
  let T := fun k : ℕ => {n ∈ Ico X (2 * X) |
      (n ^ (2 ^ k) + (n + 1) ^ (2 ^ k)).Prime ∧
      ∀ j < k, ¬ (n ^ (2 ^ j) + (n + 1) ^ (2 ^ j)).Prime}
  refine entropy_cover (C := C) T S (hw X) ?_ ?_
  · intro k
    rcases lt_or_ge k L with hk|hk
    · refine le_trans (Nat.mul_le_mul_left A (card_le_card ?_)) (hl k (mem_range.mpr hk))
      intro n hn
      exact mem_filter.mpr ⟨(mem_filter.mp hn).1, (mem_filter.mp hn).2.1⟩
    · exact ht X hL k hk
  · intro n hn
    obtain ⟨d, hd, hp⟩ := hprime n hn
    have hn' : 0 < n := hX.trans (mem_Ico.mp (hS hn)).1
    have he := dyadic_hit hn' hd hp
    exact ⟨Nat.find he, mem_filter.mpr ⟨hS hn, Nat.find_spec he, fun _ hj => Nat.find_min he hj⟩⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_371297.main := by
  intro h₁ h₂
  change ∃ n : ℕ, 0 < n ∧ ∀ d : ℕ, 0 < d → ¬ (n ^ d + (n + 1) ^ d).Prime
  by_contra! hn
  obtain ⟨X, h, hX⟩ := ((rare_bases h₁ h₂ 2).and (eventually_ge_atTop 1)).exists
  have hb := h (Ico X (2 * X)) (fun _ hmem => hmem)
    (fun n hmem => hn n (hX.trans (mem_Ico.mp hmem).1))
  rw [Nat.card_Ico] at hb
  omega

end OMA.R_mo_371297_R3

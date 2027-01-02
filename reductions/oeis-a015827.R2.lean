import OMAStatements.S_oeis_a015827

-- Reduction oeis-a015827.R2 of A015827: Numbers k such that phi(k + 9) | sigma(k).
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# A divisor-sum reduction for A015827

Robert Israel's comment on https://oeis.org/A015827 gives the family k = 6p.
Here we use it only after extracting a prime pair from four estimates on
ordinary integer intervals. No distribution estimate is assumed proved.

Set x = y^5, b = y^2 and a = log(y^3). In the Möbius expansion of the
von Mangoldt function subtract a constant from the logarithm. This makes
the coefficient of μ(n) independent of n. Split the factorization n = de
by d ≤ b, both factors > b, and e ≤ b. Isolate e = 1 in the last sum.

H1 concerns ordinary progressions with moduli up to x^(2/5) and their
divisor-sum model. H2 has a balanced factorization in every term. H3
concerns proper complementary factors up to x^(2/5). The summands of
H2 and H3 vanish on simultaneous primes. H4 asks only for a one-sided
bound along unbounded scales for a single unweighted Möbius correlation.
The estimates below are sufficient conditions, including the sign bound.

For background on splitting a Möbius sum in a prime-pair problem see
M. Ram Murty and Akshaa Vatwani, Twin primes and the parity problem (2017).
-/

namespace OMA.R_oeis_a015827_R2

open ArithmeticFunction Finset

private lemma sigmaAtPrime {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  simpa [sum_range_succ, add_comm] using (sigma_apply_prime_pow (k := 1) (i := 1) hp)

-- Separate the arithmetic at 2 and 3 before specializing to prime n.
private lemma sixCriterion {n : ℕ} (hn : Nat.Coprime 6 n)
    (hq : Nat.Coprime 3 (2 * n + 3)) :
    Nat.totient (6 * n + 9) ∣ sigma 1 (6 * n) ↔
    Nat.totient (2 * n + 3) ∣ 6 * sigma 1 n := by
  rw [show 6 * n + 9 = 3 * (2 * n + 3) by ring, Nat.totient_mul hq,
    isMultiplicative_sigma.map_mul_of_coprime hn, show Nat.totient 3 = 2 by decide,
    show sigma 1 6 = 12 by decide, show 12 * sigma 1 n = 2 * (6 * sigma 1 n) by ring]
  exact Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)

private lemma sixPrime {p : ℕ} (hp : p.Prime) (h : 6 < p) (hq : (2 * p + 3).Prime) :
    Nat.totient (6 * p + 9) ∣ sigma 1 (6 * p) := by
  rw [sixCriterion (Nat.coprime_of_lt_prime (by decide) h hp).symm
    (Nat.coprime_of_lt_prime (by decide) (by omega) hq).symm,
    Nat.totient_prime hq, sigmaAtPrime hp]
  exact ⟨3, by omega⟩

private lemma cancelMu {n : ℕ} (h : 1 < n) :
    (∑ d ∈ n.divisors, (moebius d : ℝ)) = 0 := by
  rw [← Int.cast_sum, ← coe_mul_zeta_apply, moebius_mul_coe_zeta,
    one_apply, if_neg h.ne', Int.cast_zero]

private lemma shiftedLog {n : ℕ} (hn : 1 < n) (a : ℝ) :
    (∑ d ∈ n.divisors, (moebius d : ℝ) * (a - ArithmeticFunction.log d)) = vonMangoldt n := by
  simp_rw [mul_sub]
  rw [sum_sub_distrib, ← sum_mul, cancelMu hn, zero_mul, zero_sub, sum_moebius_mul_log_eq, neg_neg]

private lemma baseBelow {n z : ℕ} (h : IsPrimePow n) (hc : ¬ n.Prime) (hz : n ≤ z) :
    ∃ a r : ℕ, a.Prime ∧ 2 ≤ r ∧ a ^ r = n ∧ a ≤ Nat.sqrt z := by
  obtain ⟨a,r,ha,hr,hrn⟩ := (isPrimePow_nat_iff n).mp h
  have hr' : 2 ≤ r := by
    by_contra! h1
    rw [show r = 1 by omega, pow_one] at hrn
    exact hc (hrn ▸ ha)
  refine ⟨a, r, ha, hr', hrn, Nat.le_sqrt.mpr ?_⟩
  rw [← sq]
  exact (Nat.pow_le_pow_right ha.pos hr').trans (hrn.le.trans hz)

private lemma separatePowers {a i j u : ℕ} (ha : a.Prime) (hi : u ≤ a ^ i)
    (hj : a ^ j < 2 * u) : j ≤ i := by
  by_contra! hij
  have hm := Nat.pow_le_pow_right ha.pos (show i + 1 ≤ j by omega)
  rw [pow_succ'] at hm
  exact (not_lt_of_ge ((Nat.mul_le_mul ha.two_le hi).trans hm)) hj

-- On an interval [u, 2u) each prime base occurs at most once.
private lemma countPowers {s : Finset ℕ} {g : ℕ → ℕ} {u z : ℕ}
    (inj : Function.Injective g)
    (bounds : ∀ n ∈ s, u ≤ g n ∧ g n < 2 * u ∧ g n ≤ z)
    (powers : ∀ n ∈ s, IsPrimePow (g n) ∧ ¬ (g n).Prime) :
    s.card ≤ Nat.sqrt z := by
  classical
  have ex : ∀ n ∈ s, ∃ a r : ℕ, a.Prime ∧ 2 ≤ r ∧ a ^ r = g n ∧ a ≤ Nat.sqrt z :=
    fun n hn => baseBelow (powers n hn).1 (powers n hn).2 (bounds n hn).2.2
  choose! a r h using ex
  have maps : Set.MapsTo a (s : Set ℕ) (↑(Icc 1 (Nat.sqrt z)) : Set ℕ) :=
    fun n hn => mem_Icc.mpr ⟨(h n hn).1.pos, (h n hn).2.2.2⟩
  have unique : Set.InjOn a (s : Set ℕ) := by
    intro i hi j hj he
    have ei := (h i hi).2.2.1
    have ej := (h j hj).2.2.1
    rw [← he] at ej
    have bi := bounds i hi
    have bj := bounds j hj
    rw [← ei] at bi
    rw [← ej] at bj
    have er := le_antisymm (separatePowers (h i hi).1 bj.1 bi.2.1)
      (separatePowers (h i hi).1 bi.1 bj.2.1)
    apply inj
    rw [← ei, ← ej, er]
  simpa using card_le_card_of_injOn a maps unique

-- If no pair is prime, each nonzero term has a proper prime power
-- on one side. The two exceptional sets together have size at most 2√z.
private lemma pairFromMass (x : ℕ) (_hx : 6 < x)
    (hmass : 2 * (Nat.sqrt (4 * x + 3) : ℝ) * Real.log (4 * (x : ℝ) + 3) ^ 2 <
      ∑ n ∈ Ico x (2 * x), vonMangoldt n * vonMangoldt (2 * n + 3)) :
    ∃ p ∈ Ico x (2 * x), p.Prime ∧ (2 * p + 3).Prime := by
  classical
  by_contra! hno
  let s := Ico x (2 * x)
  let z := 4 * x + 3
  let bad := fun n : ℕ => IsPrimePow n ∧ ¬ n.Prime
  let a := s.filter bad
  let b := s.filter (fun n => bad (2 * n + 3))
  have ca : a.card ≤ z.sqrt := by
    refine countPowers (g := id) (u := x) Function.injective_id ?_
      (fun n hn => (mem_filter.mp hn).2)
    intro n hn
    obtain ⟨hl,hu⟩ := mem_Ico.mp (mem_filter.mp hn).1
    exact ⟨hl,hu,by change n ≤ 4 * x + 3; omega⟩
  have cb : b.card ≤ z.sqrt := by
    refine countPowers (g := fun n => 2 * n + 3) (u := 2 * x + 3)
      (by intro i j h; dsimp at h; omega) ?_ (fun n hn => (mem_filter.mp hn).2)
    intro n hn
    obtain ⟨hl,hu⟩ := mem_Ico.mp (mem_filter.mp hn).1
    dsimp [z]
    omega
  have cc : (a ∪ b).card ≤ 2 * z.sqrt := by
    have h := card_union_le a b
    omega
  have hsub : a ∪ b ⊆ s := union_subset (filter_subset _ _) (filter_subset _ _)
  have hsum : (∑ n ∈ a ∪ b, vonMangoldt n * vonMangoldt (2 * n + 3)) =
      ∑ n ∈ s, vonMangoldt n * vonMangoldt (2 * n + 3) := by
    apply sum_subset hsub
    intro n hn hout
    by_cases h1 : IsPrimePow n
    · by_cases h2 : IsPrimePow (2 * n + 3)
      · exfalso
        apply hout
        by_cases hp : n.Prime
        · exact mem_union.mpr (.inr (mem_filter.mpr ⟨hn, h2, hno n hn hp⟩))
        · exact mem_union.mpr (.inl (mem_filter.mpr ⟨hn, h1, hp⟩))
      · rw [vonMangoldt_eq_zero_iff.mpr h2, mul_zero]
    · rw [vonMangoldt_eq_zero_iff.mpr h1, zero_mul]
  have cap : ∀ m : ℕ, 0 < m → m ≤ z → vonMangoldt m ≤ Real.log (4 * (x : ℝ) + 3) := by
    intro m hm hz
    apply vonMangoldt_le_log.trans
    apply Real.log_le_log (by positivity)
    dsimp [z] at hz
    exact_mod_cast hz
  apply (not_le_of_gt hmass)
  rw [← hsum]
  refine (sum_le_card_nsmul _ _ (Real.log (4 * (x : ℝ) + 3) ^ 2) ?_).trans ?_
  · intro n hn
    have hg := mem_Ico.mp (hsub hn)
    rw [sq]
    exact mul_le_mul (cap n (by omega) (by dsimp [z]; omega))
      (cap (2 * n + 3) (by omega) (by dsimp [z]; omega)) vonMangoldt_nonneg
      (vonMangoldt_nonneg.trans (cap n (by omega) (by dsimp [z]; omega)))
  · rw [nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact_mod_cast cc

-- Split the Möbius sum into disjoint regions. The term e = 1 is
-- responsible for the unweighted correlation in the last estimate.
private lemma partitionWeight (n b : ℕ) (a : ℝ) (hb : 0 < b) (h : b * b < n) :
    (∑ d ∈ n.divisors with d ≤ b,
      (moebius d : ℝ) * (ArithmeticFunction.log (n / d) - a)) +
    (∑ d ∈ n.divisors with b < d ∧ b < n / d,
      (moebius d : ℝ) * (ArithmeticFunction.log (n / d) - a)) +
    (∑ e ∈ n.divisors with 1 < e ∧ e ≤ b,
      (moebius (n / e) : ℝ) * (ArithmeticFunction.log e - a)) -
    a * (moebius n : ℝ) = vonMangoldt n := by
  have hn : 1 < n := lt_of_le_of_lt (Nat.mul_pos hb hb) h
  have hn0 : n ≠ 0 := by omega
  have hsing : (∑ e ∈ n.divisors, if e = 1 then
      (moebius (n / e) : ℝ) * (ArithmeticFunction.log e - a) else 0) =
      -(a * (moebius n : ℝ)) := by
    simp [Nat.one_mem_divisors.mpr hn0, ArithmeticFunction.log_apply, mul_comm]
  rw [sub_eq_add_neg, ← hsing, sum_filter, sum_filter, sum_filter]
  rw [← Nat.sum_div_divisors n (fun e => if 1 < e ∧ e ≤ b then
       (moebius (n / e) : ℝ) * (ArithmeticFunction.log e - a) else 0)]
  rw [← Nat.sum_div_divisors n (fun e => if e = 1 then
       (moebius (n / e) : ℝ) * (ArithmeticFunction.log e - a) else 0)]
  rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib,
      ← shiftedLog hn (ArithmeticFunction.log n - a)]
  apply sum_congr rfl
  intro d hd
  have hdv := (Nat.mem_divisors.mp hd).1
  have hdpos := Nat.pos_of_dvd_of_pos hdv (by omega : 0 < n)
  have hepos := Nat.div_pos (Nat.le_of_dvd (by omega : 0 < n) hdv) hdpos
  have hex : b < d ∨ b < n / d := by
    by_contra! hf
    have hg := Nat.mul_le_mul hf.1 hf.2
    rw [Nat.mul_div_cancel' hdv] at hg
    omega
  have hlog : ArithmeticFunction.log n =
      ArithmeticFunction.log d + ArithmeticFunction.log (n / d) := by
    simp only [ArithmeticFunction.log_apply]
    rw [← Real.log_mul (by positivity) (by positivity), ← Nat.cast_mul, Nat.mul_div_cancel' hdv]
  rw [Nat.div_div_self hdv hn0, hlog, show ArithmeticFunction.log d +
      ArithmeticFunction.log (n / d) - a - ArithmeticFunction.log d =
      ArithmeticFunction.log (n / d) - a by ring]
  split_ifs <;> first | omega | ring


-- A coarse explicit cutoff suffices since the scales are unbounded.
private lemma higherPowerError {y : ℕ} (hy : 576 ≤ y) :
    let x := y ^ 5
    2 * (Nat.sqrt (4 * x + 3) : ℝ) * Real.log (4 * (x : ℝ) + 3) ^ 2 ≤ (x : ℝ) / 2 := by
  let x := y ^ 5
  have hy0 : 0 < y := by omega
  have hx : 0 < x := pow_pos hy0 _
  have hz : 4 * x + 3 ≤ y ^ 6 := by
    have h := Nat.mul_le_mul_right x (show 7 ≤ y by omega)
    rw [show y ^ 6 = y * x by dsimp [x]; ring]
    omega
  have hs : Nat.sqrt (4 * x + 3) ≤ y ^ 3 := by
    have h := (Nat.sqrt_le _).trans hz
    rw [show y ^ 6 = y ^ 3 * y ^ 3 by ring] at h
    exact Nat.mul_self_le_mul_self_iff.mp h
  have hsr : (Nat.sqrt (4 * x + 3) : ℝ) ≤ (y : ℝ) ^ 3 := by exact_mod_cast hs
  have hyr : (576 : ℝ) ≤ y := by exact_mod_cast hy
  have hlg : Real.log (y : ℝ) ≤ 2 * Real.sqrt (y : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos_of_pos (show (0 : ℝ) < y by positivity))
    rw [Real.log_sqrt (by positivity)] at h
    linarith
  have hcap : Real.log (4 * (x : ℝ) + 3) ≤ 12 * Real.sqrt (y : ℝ) := by
    have h := Real.log_le_log (show (0 : ℝ) < 4 * (x : ℝ) + 3 by positivity)
      (show 4 * (x : ℝ) + 3 ≤ (y : ℝ) ^ 6 by exact_mod_cast hz)
    rw [Real.log_pow] at h
    norm_num at h
    linarith
  have hsq := pow_le_pow_left₀ (Real.log_nonneg (by linarith : (1 : ℝ) ≤ 4 * (x : ℝ) + 3)) hcap 2
  rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
  calc
    _ ≤ 2 * (y : ℝ)^3 * (12^2 * (y : ℝ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hsr (by norm_num)) hsq (sq_nonneg _) (by positivity)
    _ ≤ ((y : ℝ) ^ 5) / 2 := by nlinarith [mul_le_mul_of_nonneg_right hyr (pow_nonneg (Nat.cast_nonneg (α := ℝ) y) 4)]
    _ = _ := by simp

/-- Each mixed sum uses one von Mangoldt factor and one sum over
divisors up to b. Subtract the overlapping contribution. -/
def H1 : Prop := ∃ Y : ℕ, ∀ y : ℕ, Y ≤ y →
    let x := y ^ 5
    let b := y ^ 2
    let a := ArithmeticFunction.log (y ^ 3)
    let L := fun n : ℕ => ∑ d ∈ n.divisors with d ≤ b,
      (moebius d : ℝ) * (ArithmeticFunction.log (n / d) - a)
    2 * (x : ℝ) <
    (∑ n ∈ Ico x (2 * x),
      (L n * vonMangoldt (2 * n + 3) + vonMangoldt n * L (2 * n + 3) - L n * L (2 * n + 3)))

/-- In each product at least one form has a divisor and its complementary
factor both exceeding b. -/
def H2 : Prop := ∃ Y : ℕ, ∀ y : ℕ, Y ≤ y →
    let x := y ^ 5
    let b := y ^ 2
    let a := ArithmeticFunction.log (y ^ 3)
    let M := fun n : ℕ => ∑ d ∈ n.divisors with b < d ∧ b < n / d,
      (moebius d : ℝ) * (ArithmeticFunction.log (n / d) - a)
    let D := fun n : ℕ => ∑ e ∈ n.divisors with 1 < e ∧ e ≤ b,
      (moebius (n / e) : ℝ) * (ArithmeticFunction.log e - a)
    let R := fun n : ℕ => D n - a * (moebius n : ℝ)
    (-(x : ℝ) / 2) ≤ (∑ n ∈ Ico x (2 * x),
      (M n * (M (2 * n + 3) + R (2 * n + 3)) + R n * M (2 * n + 3)))

/-- Terms with complementary factors at most b, at least one exceeding 1.
The summation permits cancellation across different pairs of factors. -/
def H3 : Prop := ∃ Y : ℕ, ∀ y : ℕ, Y ≤ y →
    let x := y ^ 5
    let b := y ^ 2
    let a := ArithmeticFunction.log (y ^ 3)
    let D := fun n : ℕ => ∑ e ∈ n.divisors with 1 < e ∧ e ≤ b,
      (moebius (n / e) : ℝ) * (ArithmeticFunction.log e - a)
    (-(x : ℝ) / 2) ≤ (∑ n ∈ Ico x (2 * x),
      (D n * D (2 * n + 3) - a * ((moebius n : ℝ) * D (2 * n + 3) + D n * (moebius (2 * n + 3) : ℝ))))

/-- The remaining two-point correlation. We need a lower bound only
along an unbounded set of scales. -/
def H4 : Prop := ∀ Y : ℕ, ∃ y : ℕ, Y ≤ y ∧
    let x := y ^ 5
    let a := ArithmeticFunction.log (y ^ 3)
    (-(x : ℝ) / 2) ≤ a ^ 2 * (∑ n ∈ Ico x (2 * x),
      ((moebius n : ℝ) * (moebius (2 * n + 3) : ℝ)))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a015827.main := by
  intro h1 h2 h3 h4
  obtain ⟨Y1, g1⟩ := h1
  obtain ⟨Y2, g2⟩ := h2
  obtain ⟨Y3, g3⟩ := h3
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨y, hy, hD⟩ := h4 (N + Y1 + Y2 + Y3 + 576)
  have hy0 : 1 < y := by omega
  let x := y ^ 5
  let b := y ^ 2
  let a := ArithmeticFunction.log (y ^ 3)
  let L := fun n : ℕ => ∑ d ∈ n.divisors with d ≤ b,
    (moebius d : ℝ) * (ArithmeticFunction.log (n / d) - a)
  let M := fun n : ℕ => ∑ d ∈ n.divisors with b < d ∧ b < n / d,
    (moebius d : ℝ) * (ArithmeticFunction.log (n / d) - a)
  let D := fun n : ℕ => ∑ e ∈ n.divisors with 1 < e ∧ e ≤ b,
    (moebius (n / e) : ℝ) * (ArithmeticFunction.log e - a)
  let R := fun n : ℕ => D n - a * (moebius n : ℝ)
  have hxy : y ≤ x := Nat.le_self_pow (by decide : 5 ≠ 0) y
  have hbb : b * b < x := by
    calc
      b * b = y ^ 4 := by dsimp [b]; ring
      _ < y ^ 5 := pow_lt_pow_right₀ hy0 (by decide)
  have hid : ∀ m : ℕ, x ≤ m →
      vonMangoldt m = L m + M m + D m - a * (moebius m : ℝ) :=
    fun m hm => (partitionWeight m b a (by dsimp [b]; positivity) (hbb.trans_le hm)).symm
  have hsum : (∑ n ∈ Ico x (2 * x), vonMangoldt n * vonMangoldt (2 * n + 3)) =
      (∑ n ∈ Ico x (2 * x),
      (L n * vonMangoldt (2 * n + 3) + vonMangoldt n * L (2 * n + 3) - L n * L (2 * n + 3))) +
      (∑ n ∈ Ico x (2 * x),
      (M n * (M (2 * n + 3) + R (2 * n + 3)) + R n * M (2 * n + 3))) +
      (∑ n ∈ Ico x (2 * x),
      (D n * D (2 * n + 3) - a * ((moebius n : ℝ) * D (2 * n + 3) + D n * (moebius (2 * n + 3) : ℝ)))) +
      a ^ 2 * (∑ n ∈ Ico x (2 * x),
      ((moebius n : ℝ) * (moebius (2 * n + 3) : ℝ))) := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro n hn
    have hx := (mem_Ico.mp hn).1
    rw [hid n hx, hid (2 * n + 3) (by omega)]
    dsimp only [R]
    ring
  have hA : 2 * (x : ℝ) < (∑ n ∈ Ico x (2 * x),
      (L n * vonMangoldt (2 * n + 3) + vonMangoldt n * L (2 * n + 3) - L n * L (2 * n + 3))) := g1 y (by omega)
  have hB : -(x : ℝ) / 2 ≤ (∑ n ∈ Ico x (2 * x),
      (M n * (M (2 * n + 3) + R (2 * n + 3)) + R n * M (2 * n + 3))) := g2 y (by omega)
  have hC : -(x : ℝ) / 2 ≤ (∑ n ∈ Ico x (2 * x),
      (D n * D (2 * n + 3) - a * ((moebius n : ℝ) * D (2 * n + 3) + D n * (moebius (2 * n + 3) : ℝ)))) := g3 y (by omega)
  have hD' : -(x : ℝ) / 2 ≤ a ^ 2 * (∑ n ∈ Ico x (2 * x),
      ((moebius n : ℝ) * (moebius (2 * n + 3) : ℝ))) := hD
  have mass : (x : ℝ) / 2 < ∑ n ∈ Ico x (2 * x), vonMangoldt n * vonMangoldt (2 * n + 3) := by
    rw [hsum]
    linarith only [hA,hB,hC,hD']
  obtain ⟨p, hp, hprime, hq⟩ := pairFromMass x (by omega)
    ((higherPowerError (y := y) (by omega)).trans_lt mass)
  have hxp := (mem_Ico.mp hp).1
  exact ⟨6 * p, ⟨by omega, sixPrime hprime (by omega) hq⟩, by omega⟩

end OMA.R_oeis_a015827_R2

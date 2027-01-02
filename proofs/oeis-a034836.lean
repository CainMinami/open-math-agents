import OMAStatements.S_oeis_a034836

-- Problem: A034836, the number of ways to write n = x * y * z with 1 <= x <= y <= z.
-- Upstream: statements/oeis-a034836.lean (declaration OMA.S_oeis_a034836.main)
--
-- Proof outline (Burnside's lemma for the symmetric group on three letters, done by hand).
-- Let T count ordered triples with product n, E those with x = y and F those with x = y = z.
-- * Every ordered triple is a permutation of exactly one sorted triple, and for each sorted
--   triple (#orderings) + 3 (#orderings with x = y) + 2 (#orderings with x = y = z) = 6.
--   Summing over the sorted triples: 6 a(n) = T + 3 E + 2 F.
-- * T = (zeta * sigma_0)(n) is multiplicative with value binomial(k + 2, 2) at p^k, so T = np.
-- * x^2 | n exactly when x | floorRoot 2 n, so E = nsq by the divisor-count formula.
-- * n is a cube exactly when every exponent is divisible by 3, so F = ntp.

namespace OMA.P034836

open OMA.S_oeis_a034836 ArithmeticFunction
open scoped ArithmeticFunction.sigma ArithmeticFunction.zeta

/-- Ordered factorizations of `n` into three factors. -/
def ordered (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.Icc 1 n ×ˢ Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun t => t.1 * t.2.1 * t.2.2 = n)

lemma mem_ordered {n : ℕ} (hn : 1 ≤ n) {t : ℕ × ℕ × ℕ} :
    t ∈ ordered n ↔ t.1 * t.2.1 * t.2.2 = n := by
  have h : ∀ d, d ∣ n → 1 ≤ d ∧ d ≤ n := fun d h =>
    ⟨Nat.pos_of_dvd_of_pos h hn, Nat.le_of_dvd hn h⟩
  simp only [ordered, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, and_iff_right_iff_imp]
  rintro rfl
  exact ⟨h _ ((dvd_mul_right _ _).mul_right _), h _ ((dvd_mul_left _ _).mul_right _),
    h _ (dvd_mul_left _ _)⟩

/-- The six orderings of a triple. -/
def perms : ℕ × ℕ × ℕ → Finset (ℕ × ℕ × ℕ)
  | (a, b, c) => {(a, b, c), (a, c, b), (b, a, c), (b, c, a), (c, a, b), (c, b, a)}

/-- The increasing rearrangement of a triple. -/
def sort : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ
  | (x, y, z) =>
    if x ≤ y then if y ≤ z then (x, y, z) else if x ≤ z then (x, z, y) else (z, x, y)
    else if x ≤ z then (y, x, z) else if y ≤ z then (y, z, x) else (z, y, x)

def sorted (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (ordered n).filter (fun t => t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2)

lemma count {n : ℕ} (hn : 1 ≤ n) (p : ℕ × ℕ × ℕ → Prop) [DecidablePred p] :
    ((ordered n).filter p).card = ∑ s ∈ sorted n, ((perms s).filter p).card := by
  have h : ordered n = (sorted n).biUnion perms := by
    ext t
    have key : ∀ s, t ∈ perms s → t.1 * t.2.1 * t.2.2 = s.1 * s.2.1 * s.2.2 := by
      rintro ⟨a, b, c⟩ h
      simp only [perms, Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> ring
    have hs : (sort t).1 ≤ (sort t).2.1 ∧ (sort t).2.1 ≤ (sort t).2.2 ∧ t ∈ perms (sort t) := by
      obtain ⟨x, y, z⟩ := t
      simp only [sort]
      split_ifs <;> simp [perms] <;> omega
    simp only [Finset.mem_biUnion, sorted, Finset.mem_filter, mem_ordered hn]
    constructor
    · intro h
      exact ⟨_, ⟨(key _ hs.2.2).symm.trans h, hs.1, hs.2.1⟩, hs.2.2⟩
    · rintro ⟨s, ⟨h, -⟩, ht⟩
      rw [key s ht, h]
  rw [h, Finset.filter_biUnion, Finset.card_biUnion]
  rintro ⟨a, b, c⟩ ha ⟨d, e, f⟩ hb h
  refine Finset.disjoint_filter_filter (Finset.disjoint_left.2 fun t h1 h2 => h ?_)
  simp [sorted, perms] at ha hb h1 h2 ⊢
  rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl <;> simp at h2 <;> omega

theorem burnside {n : ℕ} (hn : 1 ≤ n) :
    6 * a n = (ordered n).card + 3 * ((ordered n).filter fun t => t.1 = t.2.1).card +
      2 * ((ordered n).filter fun t => t.1 = t.2.1 ∧ t.2.1 = t.2.2).card := by
  have ha : a n = (sorted n).card := by
    simp only [a, sorted, ordered, Finset.filter_filter, and_comm, and_left_comm]
  have h0 := count hn fun _ => True
  simp only [Finset.filter_true] at h0
  rw [ha, h0, count hn, count hn, mul_comm, ← smul_eq_mul, ← Finset.sum_const, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ⟨a, b, c⟩ hs => ?_
  obtain ⟨-, hab, hbc⟩ := Finset.mem_filter.1 hs
  dsimp only at hab hbc
  rcases hab.eq_or_lt with rfl | h <;> rcases hbc.eq_or_lt with rfl | h' <;>
    (try have := h.trans h') <;>
    simp [perms, Finset.filter_insert, Finset.filter_singleton, *, ne_of_lt, ne_of_gt]

theorem card_ordered {n : ℕ} (hn : 1 ≤ n) : (ordered n).card = np n := by
  have hn0 : n ≠ 0 := by omega
  have h : (ordered n).card = (ζ * σ 0 : ArithmeticFunction ℕ) n := by
    simp only [zeta_mul_apply, sigma_zero_apply, ← Finset.card_sigma]
    refine Finset.card_nbij (fun t => ⟨t.1 * t.2.1, t.1⟩) ?_ ?_ ?_
    · rintro ⟨x, y, z⟩ h
      rw [Finset.mem_coe, mem_ordered hn] at h
      subst h
      simp_all
    · refine Set.LeftInvOn.injOn (f₁' := fun p => (p.2, p.1 / p.2, n / p.1)) ?_
      rintro ⟨x, y, z⟩ h
      rw [Finset.mem_coe, mem_ordered hn] at h
      subst h
      simp_all
    · rintro ⟨d, x⟩ h
      simp at h
      obtain ⟨⟨⟨z, rfl⟩, -⟩, ⟨y, rfl⟩, -⟩ := h
      exact ⟨(x, y, z), by simp [mem_ordered hn], rfl⟩
  rw [h, (isMultiplicative_zeta.mul isMultiplicative_sigma).multiplicative_factorization _ hn0,
    Nat.prod_factorization_eq_prod_primeFactors, np]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp' := Nat.prime_of_mem_primeFactors hp
  simp only [zeta_mul_apply, Nat.sum_divisors_prime_pow hp', sigma_zero_apply_prime_pow hp']
  rw [add_comm 2]
  simpa using Nat.sum_range_add_choose (n.factorization p) 1

lemma card_sq {n : ℕ} (hn : 1 ≤ n) : ((ordered n).filter fun t => t.1 = t.2.1).card = nsq n := by
  have hn0 : n ≠ 0 := by omega
  have h0 : Nat.floorRoot 2 n ≠ 0 := Nat.floorRoot_ne_zero.2 ⟨two_ne_zero, hn0⟩
  have h : ((ordered n).filter fun t => t.1 = t.2.1) =
      (Nat.floorRoot 2 n).divisors.image fun x => (x, x, n / (x * x)) := by
    ext ⟨x, y, z⟩
    simp only [Finset.mem_filter, mem_ordered hn, Finset.mem_image, Nat.mem_divisors,
      ← Nat.pow_dvd_iff_dvd_floorRoot, sq, Prod.mk.injEq]
    constructor
    · rintro ⟨h, rfl⟩
      refine ⟨x, ⟨⟨z, h.symm⟩, h0⟩, rfl, rfl, ?_⟩
      rw [← h, Nat.mul_div_cancel_left]
      exact Nat.pos_of_ne_zero (left_ne_zero_of_mul (h ▸ hn0))
    · rintro ⟨a, ⟨h, -⟩, rfl, rfl, rfl⟩
      exact ⟨Nat.mul_div_cancel' h, rfl⟩
  rw [h, Finset.card_image_of_injective _ fun a b h => congrArg Prod.fst h, Nat.card_divisors h0, nsq]
  refine (Finset.prod_subset (Nat.primeFactors_mono ((dvd_pow_self _ two_ne_zero).trans
    Nat.floorRoot_pow_dvd) hn0) fun p _ hp => ?_).trans (Finset.prod_congr rfl fun p _ => by simp)
  exact congrArg (· + 1) (Finsupp.notMem_support_iff.1 (Nat.support_factorization _ ▸ hp))

lemma card_cube {n : ℕ} (hn : 1 ≤ n) :
    ((ordered n).filter fun t => t.1 = t.2.1 ∧ t.2.1 = t.2.2).card = ntp n := by
  have hn0 : n ≠ 0 := by omega
  set r := Nat.floorRoot 3 n with hr
  have h : ((ordered n).filter fun t => t.1 = t.2.1 ∧ t.2.1 = t.2.2) =
      ({(r, r, r)} : Finset _).filter fun _ => r ^ 3 = n := by
    ext ⟨x, y, z⟩
    simp only [Finset.mem_filter, mem_ordered hn, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨h, rfl, rfl⟩
      rw [← pow_three'] at h
      have : r = x := by rw [hr, ← h, Nat.floorRoot_pow_self three_ne_zero]
      rw [this]
      exact ⟨⟨rfl, rfl, rfl⟩, h⟩
    · rintro ⟨⟨rfl, rfl, rfl⟩, h⟩
      rw [pow_three'] at h
      exact ⟨h, rfl, rfl⟩
  have key : r ^ 3 = n ↔ ∀ p ∈ n.primeFactors, n.factorization p % 3 = 0 := by
    constructor
    · intro h p _
      rw [← h]
      simp
    · intro h
      refine Nat.eq_of_factorization_eq
        (pow_ne_zero _ (Nat.floorRoot_ne_zero.2 ⟨three_ne_zero, hn0⟩)) hn0 fun p => ?_
      have : n.factorization p % 3 = 0 := by
        by_cases hp : p ∈ n.primeFactors
        · exact h p hp
        · simp [Finsupp.notMem_support_iff.1 (Nat.support_factorization _ ▸ hp)]
      simp [hr]
      omega
  rw [h, Finset.filter_const, apply_ite Finset.card, ntp]
  simp only [key, Finset.card_singleton, Finset.card_empty, ← Finset.prod_boole]
  refine Finset.prod_congr rfl fun p hp => ?_
  have : n.factorization p ≠ 0 := Finsupp.mem_support_iff.1 hp
  split_ifs with h
  · rw [h, Nat.sub_zero, Nat.div_self this.bot_lt]
  · exact (Nat.div_eq_of_lt (by omega)).symm

theorem main_proof : ∀ n : ℕ, 1 ≤ n →
    a n = (np n + 3 * (nsq n - ntp n) + 5 * ntp n) / 6 ∧
      a n = (np n + 3 * nsq n + 2 * ntp n) / 6 := by
  intro n hn
  have hb := burnside hn
  have hle : ntp n ≤ nsq n := by
    rw [← card_cube hn, ← card_sq hn]
    exact Finset.card_le_card (Finset.monotone_filter_right _ fun _ _ h => h.1)
  rw [card_ordered hn, card_sq hn, card_cube hn] at hb
  constructor <;> omega

end OMA.P034836

theorem OMA.solution : type_of% @OMA.S_oeis_a034836.main := OMA.P034836.main_proof

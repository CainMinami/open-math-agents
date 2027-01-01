import OMAStatements.S_oeis_a060649_c2

-- Reduction oeis-a060649-c2.R1 of A060649: Smallest squarefree number k == 3 (mod 4) such that Q(sqrt(-k)) has class number n, or 0 if no such k exists.
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a060649_c2_R1

open OMA.S_oeis_a060649_c2 Polynomial Filter NumberField Classical
open scoped nonZeroDivisors

-- A counts discriminants with class number divisible by n. Bound its growth
-- on doubling the cutoff, up to the explicit construction below.
def H1 : Prop :=
  let A := fun n X : ℕ => ((Finset.range (X + 1)).filter fun k => Squarefree k ∧ k % 4 = 3 ∧ n ∣ h k).card
  ∀ n : ℕ, 2 ≤ n → ∀ j : ℕ,
    let X := 8 * n ^ 2 * 2 ^ j
    X < 4 * (11 * (2 * n + 1)) ^ n → A n (2 * X) ^ 2 ≤ 16 * n * (A n X) ^ 2

-- F keeps the odd quotients. Compare the two counts at just one scale.
def H2 : Prop :=
  let A := fun n X : ℕ => ((Finset.range (X + 1)).filter fun k => Squarefree k ∧ k % 4 = 3 ∧ n ∣ h k).card
  let F := fun n X : ℕ => ((Finset.range (X + 1)).filter fun k =>
      Squarefree k ∧ k % 4 = 3 ∧ ∃ j : ℕ, h k = (2 * j + 1) * n).card
  ∀ n : ℕ, 2 ≤ n → A n (8 * n ^ 2) ^ 2 ≤ 4 * n * (F n (8 * n ^ 2)) ^ 2

-- Weight each field by a power of n²/k. At least one of two successive
-- doublings of that power should increase the weighted mean by c/(j+1).
-- The order is fixed before n tends to infinity.
def H3 : Prop :=
  let F := fun n : ℕ => ((Finset.range (8 * n ^ 2 + 1)).filter fun k =>
      Squarefree k ∧ k % 4 = 3 ∧ ∃ j : ℕ, h k = (2 * j + 1) * n)
  let M := fun (n r : ℕ) => ∑ k ∈ F n, ((n: ℝ) ^ 2 / k) ^ r
  let R := fun n j : ℕ => M n (2 ^ j + 1) / M n (2 ^ j)
  ∃ c : ℝ, 0 < c ∧ ∀ j : ℕ, ∀ᶠ n : ℕ in atTop,
    (F n).Nonempty → ∃ i : ℕ, 2 * j ≤ i ∧ i ≤ 2 * j + 1 ∧
      R n i + c / ((j: ℝ) + 1) ≤ R n (i + 1)

-- Bound the proportion with an additional odd prime divisor in the quotient.
-- At the initial scale the bound is needed for every n ≥ 2. At each smaller
-- fixed scale it is enough to have it eventually.
def H4 : Prop :=
  let F := fun n X : ℕ => ((Finset.range (X + 1)).filter fun k =>
      Squarefree k ∧ k % 4 = 3 ∧ ∃ j : ℕ, h k = (2 * j + 1) * n).card
  let bound := fun n j : ℕ =>
    let X := 8 * n ^ 2 / (j + 1)
    ∀ p : ℕ, p.Prime → 3 ≤ p → p ^ 2 * F (p * n) X ≤ 4 * F n X
  (∀ n : ℕ, 2 ≤ n → bound n 0) ∧ ∀ j : ℕ, ∀ᶠ n : ℕ in atTop, bound n j

lemma witness_bounds {n k : ℕ} (hs : Squarefree k) (hk : k % 4 = 3)
    (hh : h k = n) : 0 < a n ∧ a n ≤ k := by
  let S := {d : ℕ | Squarefree d ∧ d % 4 = 3 ∧ h d = n}
  have hm : k ∈ S := ⟨hs, hk, hh⟩
  have hm' : sInf S ∈ S := Nat.sInf_mem ⟨k, hm⟩
  have hmod : sInf S % 4 = 3 := hm'.2.1
  exact ⟨show 0 < sInf S by omega, Nat.sInf_le hm⟩

lemma irred_pos {k : ℕ} (hk : 0 < k) :
    Irreducible (X ^ 2 + C (k : ℚ)) := by
  have hd : (X ^ 2 + C (k : ℚ)).natDegree = 2 := natDegree_X_pow_add_C
  apply (Polynomial.irreducible_iff_roots_eq_zero_of_degree_le_three hd.ge (by omega)).mpr
  apply Multiset.eq_zero_of_forall_notMem
  intro x hx
  have hne : X ^ 2 + C (k : ℚ) ≠ 0 := by
    intro he
    rw [he, natDegree_zero] at hd
    contradiction
  have hroot := (mem_roots hne).mp hx
  simp only [IsRoot.def, eval_add, eval_pow, eval_X, eval_C] at hroot
  have hp : 0 < (k : ℚ) := by exact_mod_cast hk
  nlinarith [sq_nonneg x]

-- The element (√(-3) - 1)/2 is a primitive cube root and generates the field.
lemma h_three : h 3 = 1 := by
  let f : ℚ[X] := X ^ 2 + C ((3 : ℕ) : ℚ)
  have hi : Irreducible f := irred_pos (by decide : 0 < 3)
  let : Fact (Irreducible f) := ⟨hi⟩
  let r := AdjoinRoot.root f
  let z := (r - 1) / 2
  have hr : r ^ 2 + 3 = 0 := by
    have hr' := AdjoinRoot.eval₂_root f
    unfold f at hr'
    simpa [r, f] using hr'
  have hz : IsPrimitiveRoot z 3 := by
    rw [← isRoot_cyclotomic_iff, cyclotomic_three, IsRoot.def]
    simp only [eval_add, eval_pow, eval_X, eval_one, z]
    linear_combination hr / 4
  have : IsCyclotomicExtension {3} ℚ (AdjoinRoot f) := by
    constructor
    · intro n hn _
      obtain rfl : n = 3 := hn
      exact ⟨z, hz⟩
    · intro x
      let B := Algebra.adjoin ℚ {b : AdjoinRoot f | ∃ n ∈ ({3} : Set ℕ), n ≠ 0 ∧ b ^ n = 1}
      have hz' : z ∈ B := Algebra.subset_adjoin ⟨3, rfl, by decide, hz.pow_eq_one⟩
      have hr' : r ∈ B := by
        rw [show r = z + z + 1 by unfold z; ring]
        exact B.add_mem (B.add_mem hz' hz') B.one_mem
      have htop : (⊤ : Subalgebra ℚ (AdjoinRoot f)) ≤ B := by
        have ht : Algebra.adjoin ℚ ({r} : Set (AdjoinRoot f)) = ⊤ :=
          AdjoinRoot.adjoinRoot_eq_top (f := f)
        exact ht.ge.trans (Algebra.adjoin_le (Set.singleton_subset_iff.mpr hr'))
      exact htop Algebra.mem_top
  unfold h
  rw [dif_pos hi]
  exact NumberField.classNumber_eq_one_iff.mpr (IsCyclotomicExtension.Rat.three_pid _)

lemma a_one : a 1 = 3 := by
  have hb := witness_bounds (Nat.prime_iff.mp (by decide : Nat.Prime 3)).squarefree
    (by decide) h_three
  have hm : a 1 ∈ {k : ℕ | Squarefree k ∧ k % 4 = 3 ∧ h k = 1} :=
    Nat.sInf_mem ⟨3, (Nat.prime_iff.mp (by decide : Nat.Prime 3)).squarefree, rfl, h_three⟩
  have : a 1 % 4 = 3 := hm.2.1
  omega

-- A construction in the classical family studied by A. Ito, section 2.2.3 of
-- https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/1710-12.pdf
-- Here we take odd q divisible by 11 and larger than n. We prove the needed
-- special case directly. The ideal (q,z) has nth power (z) if z(1-z) = q^n.
lemma root_ideal {R : Type*} [CommRing R] (a b : R) {n : ℕ}
    (ha : a * (1 - a) = b ^ n) :
    ∃ I : Ideal R, I ^ n = Ideal.span {a} := by
  let I := Ideal.span {b} ⊔ Ideal.span {a}
  have hi : ∀ i : ℕ, I ^ i ≤ Ideal.span {b ^ i} ⊔ Ideal.span {a} := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ, pow_succ]
      refine (Ideal.mul_mono ih (le_refl I)).trans ?_
      unfold I
      rw [Ideal.sup_mul, Ideal.mul_sup, Ideal.span_singleton_mul_span_singleton]
      exact sup_le (sup_le le_sup_left (Ideal.mul_le_right.trans le_sup_right))
        (Ideal.mul_le_left.trans le_sup_right)
  refine ⟨I, le_antisymm ((hi n).trans (sup_le ?_ le_rfl))
    ((Ideal.span_singleton_le_iff_mem _).mpr ?_)⟩
  · rw [← ha, Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
    exact dvd_mul_right _ _
  · have h1 : a ∈ I := (show Ideal.span {a} ≤ I from le_sup_right) (Ideal.subset_span rfl)
    have h2 : b ∈ I := (show Ideal.span {b} ≤ I from le_sup_left) (Ideal.subset_span rfl)
    suffices ∀ i ≤ n, a ∈ I ^ i by exact this n le_rfl
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro h
      have hs : a * a ∈ I ^ (i + 1) := by
        rw [pow_succ]
        exact Ideal.mul_mem_mul (ih (by omega)) h1
      have hb : b ^ n ∈ I ^ (i + 1) := Ideal.pow_le_pow_right h (Ideal.pow_mem_pow h2 n)
      have he : a * a + b ^ n = a := by rw [← ha]; ring
      exact he ▸ (I ^ (i + 1)).add_mem hs hb

-- If the ideal class had smaller order d, then z would be a unit times
-- an (n/d)th power of an algebraic integer.
lemma divides_card {K : Type} [Field K] [NumberField K] {a : 𝓞 K} (ha : a ≠ 0)
    (b : 𝓞 K) {n : ℕ} (hn : 0 < n) (he : a * (1 - a) = b ^ n)
    (hnot : ∀ d p : ℕ, 0 < d → 1 < p → n = d * p → ∀ x : 𝓞 K, ∀ u : (𝓞 K)ˣ,
      x ^ p * (u : 𝓞 K) ≠ a) : n ∣ NumberField.classNumber K := by
  obtain ⟨I, hI⟩ := root_ideal a b he
  have hne : I ≠ 0 := by
    intro h
    rw [h, zero_pow hn.ne'] at hI
    exact ha (Ideal.span_singleton_eq_bot.mp hI.symm)
  let J : (Ideal (𝓞 K))⁰ := ⟨I, mem_nonZeroDivisors_of_ne_zero hne⟩
  let g := ClassGroup.mk0 J
  have hg (i : ℕ) : g ^ i = 1 ↔ Submodule.IsPrincipal (I ^ i) := by
    unfold g
    rw [← map_pow, ← ClassGroup.mk0_eq_one_iff (pow_mem J.property i)]
    rfl
  have hg' : orderOf g ∣ n := orderOf_dvd_of_pow_eq_one ((hg n).mpr (hI.symm ▸ inferInstance))
  let d := orderOf g
  obtain ⟨p, hp⟩ := hg'
  have hp' : n = d * p := hp
  have hd : 0 < d := orderOf_pos g
  have hpr : Submodule.IsPrincipal (I ^ d) := (hg d).mp (pow_orderOf_eq_one _)
  obtain ⟨x, hx⟩ := hpr.principal
  have hx' : Ideal.span {x ^ p} = Ideal.span {a} := by
    rw [← hI, hp', pow_mul, hx, Ideal.span_singleton_pow]
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp hx'
  have hp1 : p = 1 := by
    by_contra h
    have : p ≠ 0 := by intro e; rw [e, mul_zero] at hp'; omega
    exact hnot d p hd (by omega) hp' x u hu
  rw [hp', hp1, mul_one]
  exact orderOf_dvd_card

lemma quad_coords {K : Type} [Field K] [NumberField K] (r : K) (k : ℕ)
    (hr : r ^ 2 + (k : K) = 0) (hg : Algebra.adjoin ℚ ({r} : Set K) = ⊤)
    (σ : K →ₐ[ℚ] K) (hs : σ r = -r) (x : K) :
    ∃ a b : ℚ, x = algebraMap ℚ K a + algebraMap ℚ K b * r ∧
      σ x = algebraMap ℚ K a - algebraMap ℚ K b * r := by
  have hx : x ∈ Algebra.adjoin ℚ ({r} : Set K) := hg.symm ▸ Algebra.mem_top
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    obtain rfl : y = r := hy
    exact ⟨0, 1, by simp, by simp [hs]⟩
  | algebraMap a => exact ⟨a, 0, by simp, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, b, hx, sx⟩ := hx
    obtain ⟨c, d, hy, sy⟩ := hy
    exact ⟨a + c, b + d, by rw [hx, hy, map_add, map_add]; ring,
      by rw [map_add, sx, sy, map_add, map_add]; ring⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a, b, hx, sx⟩ := hx
    obtain ⟨c, d, hy, sy⟩ := hy
    refine ⟨a * c - b * d * k, a * d + b * c, ?_, ?_⟩
    · rw [hx, hy]
      simp only [map_sub, map_add, map_mul, map_natCast]
      linear_combination (algebraMap ℚ K b * algebraMap ℚ K d) * hr
    · rw [map_mul, sx, sy]
      simp only [map_sub, map_add, map_mul, map_natCast]
      linear_combination (algebraMap ℚ K b * algebraMap ℚ K d) * hr

-- Integral trace t and norm m. The discriminant identity also controls units.
lemma quad_data {K : Type} [Field K] [NumberField K] (r : K) (k : ℕ)
    (hr : r ^ 2 + (k : K) = 0) (hg : Algebra.adjoin ℚ ({r} : Set K) = ⊤)
    (σ : K →ₐ[ℚ] K) (hs : σ r = -r) (b : ℕ) (x : K) (hint : IsIntegral ℤ x) :
    ∃ t m : ℤ, x + σ x = (t : K) ∧ x * σ x = (m : K) ∧ t ^ 2 ≤ 4 * m ∧
      IsSquare ((4 * m - t ^ 2) * ((b: ℤ) ^ 2 * k)) := by
  obtain ⟨u, v, e, f⟩ := quad_coords r k hr hg σ hs x
  have hint' : IsIntegral ℤ (σ x) := hint.map σ
  have ht : x + σ x = algebraMap ℚ K (2 * u) := by rw [f, e]; push_cast; simp; ring
  have hm : x * σ x = algebraMap ℚ K (u ^ 2 + k * v ^ 2) := by
    rw [f, e]
    simp only [map_add, map_mul, map_pow, map_natCast]
    linear_combination -(algebraMap ℚ K v) ^ 2 * hr
  have ti := hint.add hint'
  have mi := hint.mul hint'
  rw [ht, isIntegral_algebraMap_iff (algebraMap ℚ K).injective] at ti
  rw [hm, isIntegral_algebraMap_iff (algebraMap ℚ K).injective] at mi
  obtain ⟨t, ht'⟩ := IsIntegrallyClosed.isIntegral_iff.mp ti
  obtain ⟨m, hm'⟩ := IsIntegrallyClosed.isIntegral_iff.mp mi
  simp at ht' hm'
  refine ⟨t, m, ?_, ?_, ?_, ?_⟩
  · rw [ht, ← ht', map_intCast]
  · rw [hm, ← hm', map_intCast]
  · suffices (t: ℚ) ^ 2 ≤ 4 * (m: ℚ) by exact_mod_cast this
    rw [ht', hm']
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℚ) k) (sq_nonneg v)]
  · apply Rat.isSquare_intCast_iff.mp
    refine ⟨2 * v * b * k, ?_⟩
    push_cast
    rw [ht', hm']
    ring

lemma sq11 (x : ℤ) : (x * x) % 11 ≠ 7 ∧ (x * x) % 11 ≠ 8 ∧ (x * x) % 11 ≠ 10 := by
  rw [Int.mul_emod]
  have hlo := Int.emod_nonneg x (by decide : (11: ℤ) ≠ 0)
  have hhi := Int.emod_lt_of_pos x (by decide : (0: ℤ) < 11)
  interval_cases x % 11 <;> decide

lemma sq4 (x : ℤ) : (x * x) % 4 ≠ 3 := by
  rw [Int.mul_emod]
  have hlo := Int.emod_nonneg x (by decide : (4: ℤ) ≠ 0)
  have hhi := Int.emod_lt_of_pos x (by decide : (0: ℤ) < 4)
  interval_cases x % 4 <;> decide

-- For a unit m = 1. As D is -1 modulo 11, the traces 0 and ±1 would make
-- -4 or -3 a square modulo 11. Only the two rational units remain.
lemma small_unit {K : Type} [Field K] [NumberField K] {σ : K →ₐ[ℚ] K}
    {D : ℤ} (hd : D % 11 = 10)
    (hdata : ∀ x : K, IsIntegral ℤ x → ∃ t m : ℤ, x + σ x = (t: K) ∧
      x * σ x = (m: K) ∧ t ^ 2 ≤ 4 * m ∧ IsSquare ((4 * m - t ^ 2) * D))
    {x y : K} (hx : IsIntegral ℤ x) (hy : IsIntegral ℤ y) (hxy : x * y = 1) :
    x = 1 ∨ x = -1 := by
  obtain ⟨t, m, ht, hm, hle, hs⟩ := hdata x hx
  obtain ⟨_, m', _, hm', _⟩ := hdata y hy
  have hprod : m * m' = 1 := by
    apply Int.cast_injective (α := K)
    push_cast
    rw [← hm, ← hm', mul_mul_mul_comm, ← map_mul, hxy, map_one, one_mul]
  have h1 : m = 1 := by
    rcases Int.isUnit_iff.mp (isUnit_of_dvd_one ⟨m', hprod.symm⟩) with h|h
    · exact h
    · nlinarith [sq_nonneg t]
  subst m
  norm_num at hm hs hle
  obtain ⟨s, hs⟩ := hs
  have hs' := congrArg (fun z : ℤ => z % 11) hs
  change ((4 - t ^ 2) * D) % 11 = s * s % 11 at hs'
  rw [Int.mul_emod, hd] at hs'
  have hb := sq11 s
  have ha : -2 ≤ t := by nlinarith
  have hc : t ≤ 2 := by nlinarith
  have ht' : t = 2 ∨ t = -2 := by
    interval_cases t <;> norm_num at hs' ⊢ <;> omega
  rcases ht' with h|h
  · left
    rw [h] at ht
    norm_num at ht
    apply sub_eq_zero.mp
    apply sq_eq_zero_iff.mp
    linear_combination x * ht - hm
  · right
    rw [h] at ht
    norm_num at ht
    apply sub_eq_zero.mp
    apply sq_eq_zero_iff.mp
    linear_combination x * ht - hm

-- For odd i the trace of the ith power is divisible by the original trace.
lemma tr_rec {K : Type} [Field K] [CharZero K] {x y : K} {t m : ℤ}
    (ht : x + y = (t: K)) (hm : x * y = (m: K)) (i : ℕ) :
    ∃ z : ℤ, x ^ i + y ^ i = (z: K) ∧ (Odd i → t ∣ z) := by
  induction i using Nat.twoStepInduction with
  | zero => exact ⟨2, by norm_num, by simp⟩
  | one => exact ⟨t, by simpa using ht, fun _ => dvd_refl _⟩
  | more i h0 h1 =>
    obtain ⟨u, hu, hu'⟩ := h0
    obtain ⟨v, hv, _⟩ := h1
    refine ⟨t * v - m * u, ?_, fun hi => dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_right
      (hu' (by obtain ⟨j, hj⟩ := hi; exact ⟨j - 1, by omega⟩)) _)⟩
    push_cast
    rw [← ht, ← hm, ← hv, ← hu, pow_succ, pow_succ x i, pow_succ y (i + 1), pow_succ y i]
    ring

-- When the trace is 1, retain the linear term in the norm m. This gives
-- a contradiction modulo m² if a power has trace 1 and its exponent is below m.
lemma tr_expansion {K : Type} [Field K] [CharZero K] {x y : K} {m : ℤ}
    (ht : x + y = 1) (hm : x * y = (m: K)) (i : ℕ) :
    ∃ z : ℤ, x ^ (i + 2) + y ^ (i + 2) = 1 - (i + 2: K) * m + (m: K) ^ 2 * z := by
  induction i using Nat.twoStepInduction with
  | zero =>
    refine ⟨0, ?_⟩
    norm_num
    rw [← hm]
    linear_combination (x + y + 1) * ht
  | one =>
    refine ⟨0, ?_⟩
    norm_num
    rw [← hm]
    linear_combination (x ^ 2 - x * y + y ^ 2 + x + y + 1) * ht
  | more i h0 h1 =>
    obtain ⟨u, hu⟩ := h0
    obtain ⟨v, hv⟩ := h1
    refine ⟨v + (i: ℤ) + 2 - m * u, ?_⟩
    have hrec : x ^ (i + 2 + 2) + y ^ (i + 2 + 2) =
        (x ^ (i + 1 + 2) + y ^ (i + 1 + 2)) - m * (x ^ (i + 2) + y ^ (i + 2)) := by
      rw [← hm]
      simp only [pow_add, pow_one]
      linear_combination (x ^ i * x ^ 3 + y ^ i * y ^ 3) * ht
    rw [hrec, hu, hv]
    push_cast
    ring

lemma tr_no_one {K : Type} [Field K] [CharZero K] {x y : K} {m : ℤ}
    (ht : x + y = 1) (hm : x * y = (m: K)) {p : ℕ} (hp : 1 < p) (hm2 : 2 < m)
    (hpm : (p: ℤ) < m) (h : x ^ p + y ^ p = 1 ∨ x ^ p + y ^ p = -1) : False := by
  obtain ⟨i, rfl⟩ : ∃ i, p = i + 2 := ⟨p - 2, by omega⟩
  obtain ⟨z, hz⟩ := tr_expansion ht hm i
  rw [hz] at h
  rcases h with h|h
  · have he : (1 - (i + 2: ℤ) * m + m ^ 2 * z) = 1 := by exact_mod_cast h
    have hd : m ∣ ((i: ℤ) + 2) := by
      refine ⟨z, ?_⟩
      apply mul_left_cancel₀ (by omega : m ≠ 0)
      linear_combination -he
    have := Int.le_of_dvd (by omega) hd
    omega
  · have he : (1 - (i + 2: ℤ) * m + m ^ 2 * z) = -1 := by exact_mod_cast h
    have hd : m ∣ (2: ℤ) := ⟨(i + 2: ℤ) - m * z, by linear_combination he⟩
    have := Int.le_of_dvd (by decide) hd
    omega

lemma tr_no_odd {K : Type} [Field K] [CharZero K] {x y : K} {m t : ℤ}
    (ht : x + y = (t: K)) (hm : x * y = (m: K)) {p : ℕ} (hp : 1 < p) (ho : Odd p)
    (hm2 : 2 < m) (hpm : (p: ℤ) < m) (h : x ^ p + y ^ p = 1 ∨ x ^ p + y ^ p = -1) : False := by
  obtain ⟨z, hz, hd⟩ := tr_rec ht hm p
  have h1 : t ∣ 1 := by
    rw [hz] at h
    rcases h with h|h
    · have : z = 1 := by exact_mod_cast h
      simpa [this] using hd ho
    · have : z = -1 := by exact_mod_cast h
      simpa [this] using hd ho
  rcases Int.isUnit_iff.mp (isUnit_of_dvd_one h1) with h'|h'
  · simp [h'] at ht
    exact tr_no_one ht hm hp hm2 hpm h
  · have ht' : -x + -y = 1 := by simp [h'] at ht; linear_combination -ht
    apply tr_no_one ht' (m := m) (by simpa using hm) hp hm2 hpm
    rw [ho.neg_pow, ho.neg_pow, ← neg_add]
    rcases h with h|h <;> simp [h]

-- In the square case use the trace equation modulo 4 for +1 and modulo 11 for -1.
lemma tr_no_sq {K : Type} [Field K] [CharZero K] {x y : K} {m t : ℤ}
    (ht : x + y = (t: K)) (hm : x * y = (m: K)) (ho : Odd m) (hd : 11 ∣ m)
    (h : x ^ 2 + y ^ 2 = 1 ∨ x ^ 2 + y ^ 2 = -1) : False := by
  have he : x ^ 2 + y ^ 2 = ((t * t - 2 * m: ℤ): K) := by
    push_cast
    rw [← ht, ← hm]
    ring
  rw [he] at h
  rcases h with h|h
  · have h' : t * t - 2 * m = 1 := by exact_mod_cast h
    obtain ⟨u, hu⟩ := ho
    have := sq4 t
    omega
  · have h' : t * t - 2 * m = -1 := by exact_mod_cast h
    have := sq11 t
    omega

lemma no_trace_power {K : Type} [Field K] [NumberField K] {σ : K →ₐ[ℚ] K}
    (hdata : ∀ x : K, IsIntegral ℤ x → ∃ t m : ℤ, x + σ x = (t: K) ∧
      x * σ x = (m: K) ∧ t ^ 2 ≤ 4 * m)
    (x : K) (hx : IsIntegral ℤ x) {q d p : ℕ}
    (hq : 2 < q) (ho : Odd q) (h11 : 11 ∣ q) (hd : 0 < d)
    (hp : 1 < p) (hpq : p < q) (he : x ^ p * σ (x ^ p) = (q: K) ^ (d * p))
    (ht : x ^ p + σ (x ^ p) = 1 ∨ x ^ p + σ (x ^ p) = -1) : False := by
  obtain ⟨t, m, htx, hmx, hle⟩ := hdata x hx
  have hq' : (q: ℤ) ≤ (q: ℤ) ^ d := by exact_mod_cast Nat.le_self_pow hd.ne' q
  have hm0 : 0 ≤ m := by nlinarith [sq_nonneg t]
  have hm : m = (q: ℤ) ^ d := by
    apply (pow_left_inj₀ hm0 (by positivity) (by omega : p ≠ 0)).mp
    rw [map_pow, ← mul_pow, hmx, pow_mul] at he
    exact_mod_cast he
  have hm11 : 11 ∣ m := by
    rw [hm]
    exact dvd_pow (by exact_mod_cast h11) hd.ne'
  have hodd : Odd m := by
    rw [hm]
    exact Odd.pow (by exact_mod_cast ho)
  rw [map_pow] at ht
  rcases Nat.even_or_odd p with hp'|hp'
  · obtain ⟨j, hj⟩ := hp'
    obtain ⟨_, _, htu, _, _⟩ := hdata (x ^ j) (hx.pow _)
    have hj' : j ≠ 0 := by omega
    rw [map_pow] at htu
    rw [show p = j * 2 by omega, pow_mul, pow_mul] at ht
    apply tr_no_sq htu (m := m ^ j) _ hodd.pow (dvd_pow hm11 hj') ht
    rw [← mul_pow, hmx, Int.cast_pow]
  · exact tr_no_odd htx hmx hp hp' (by omega) (by omega) ht

lemma realize_dvd {K : Type} [Field K] [NumberField K]
    (σ : K →ₐ[ℚ] K) (z : K) {n q : ℕ} (hn : 0 < n) (hq : 2 < q)
    (hnq : n < q) (ho : Odd q) (h11 : 11 ∣ q)
    (ht : z + σ z = 1) (hm : z * σ z = (q: K) ^ n)
    {D : ℤ} (hd : D % 11 = 10)
    (hdata : ∀ x : K, IsIntegral ℤ x → ∃ t m : ℤ, x + σ x = (t: K) ∧
      x * σ x = (m: K) ∧ t ^ 2 ≤ 4 * m ∧ IsSquare ((4 * m - t ^ 2) * D)) :
    n ∣ NumberField.classNumber K := by
  have hz : IsIntegral ℤ z := by
    refine ⟨X ^ 2 + (-X + C ((q: ℤ) ^ n)), monic_X_pow_add (by compute_degree!), ?_⟩
    rw [eval₂_add, eval₂_pow, eval₂_X, eval₂_add, eval₂_neg, eval₂_X, eval₂_C, map_pow, map_natCast]
    linear_combination z * ht - hm
  let a : 𝓞 K := ⟨z, hz⟩
  let ι := algebraMap (𝓞 K) K
  have he : ι a = z := rfl
  have hne : a ≠ 0 := by
    intro ha
    rw [← he, ha, map_zero, map_zero] at ht
    simp at ht
  have hrel : a * (1 - a) = (q: 𝓞 K) ^ n := by
    apply RingOfIntegers.coe_injective
    change ι _ = ι _
    rw [map_mul, map_sub, map_one, he, map_pow, map_natCast]
    linear_combination hm - z * ht
  refine divides_card hne (q: 𝓞 K) hn hrel ?_
  intro d p hdp hp hnp x u hx
  have hpq : p < q := lt_of_le_of_lt (hnp ▸ (Nat.le_mul_of_pos_left p hdp) : p ≤ n) hnq
  have hu : ι (u: 𝓞 K) = 1 ∨ ι (u: 𝓞 K) = -1 :=
    small_unit hd hdata (RingOfIntegers.isIntegral_coe _) (RingOfIntegers.isIntegral_coe (↑u⁻¹))
      (by rw [← map_mul, Units.mul_inv, map_one])
  replace hx := congrArg ι hx
  rw [map_mul, map_pow, he] at hx
  have hx' : (ι x) ^ p = z ∨ (ι x) ^ p = -z := by
    rcases hu with hu|hu <;> simp [hu] at hx <;> grind
  refine no_trace_power (σ := σ) ?_ (ι x) (RingOfIntegers.isIntegral_coe x) hq ho h11 hdp hp hpq ?_ ?_
  · intro w hw
    obtain ⟨t, m, t1, m1, h1, _⟩ := hdata w hw
    exact ⟨t, m, t1, m1, h1⟩
  · rw [← hnp]
    rcases hx' with e|e <;> simp [e, hm]
  · rcases hx' with e|e
    · exact Or.inl (by rw [e, ht])
    · right
      rw [e, map_neg, ← neg_add, ht]

-- Apply the preceding argument in the precise AdjoinRoot used to define h.
lemma family {n q k b : ℕ} (hn : 0 < n) (hq : 2 < q)
    (hnq : n < q) (ho : Odd q) (h11 : 11 ∣ q)
    (hk : 0 < k) (hD : b ^ 2 * k + 1 = 4 * q ^ n) : n ∣ h k := by
  let f := X ^ 2 + C (k : ℚ)
  have hi : Irreducible f := irred_pos hk
  let : Fact (Irreducible f) := ⟨hi⟩
  let r := AdjoinRoot.root f
  have hr : r ^ 2 + (k : AdjoinRoot f) = 0 := by
    have hr' := AdjoinRoot.eval₂_root f
    unfold f at hr'
    simpa [r, f] using hr'
  let g := Algebra.ofId ℚ (AdjoinRoot f)
  have hσ : eval₂ g.toRingHom (-r) f = 0 := by
    change eval₂ g.toRingHom (-r) (X ^ 2 + C (k: ℚ)) = 0
    rw [eval₂_add, eval₂_pow, eval₂_X, eval₂_C, map_natCast, neg_sq, hr]
  let σ := AdjoinRoot.liftAlgHom f g (-r) hσ
  have hs : σ r = -r := AdjoinRoot.liftAlgHom_root _ _ _ _
  let z := (1 + (b : AdjoinRoot f) * r) / 2
  have hσz : σ z = (1 - (b : AdjoinRoot f) * r) / 2 := by
    simp [z, hs, sub_eq_add_neg, map_ofNat]
  have ht : z + σ z = 1 := by rw [hσz]; unfold z; ring
  have hm : z * σ z = (q:AdjoinRoot f) ^ n := by
    rw [hσz]
    unfold z
    have hD' : (b:AdjoinRoot f) ^ 2 * k + 1 = 4 * (q:AdjoinRoot f) ^ n := by exact_mod_cast hD
    linear_combination hD'/4 - (b:AdjoinRoot f) ^ 2 * hr / 4
  have hd : ((b: ℤ) ^ 2 * k) % 11 = 10 := by
    have hdiv : 11 ∣ q ^ n := dvd_pow h11 hn.ne'
    have hD' : (b: ℤ) ^ 2 * k + 1 = 4 * (q: ℤ) ^ n := by exact_mod_cast hD
    have : (11: ℤ) ∣ (q: ℤ) ^ n := by exact_mod_cast hdiv
    omega
  unfold h
  rw [dif_pos hi]
  exact realize_dvd σ z hn hq hnq ho h11 ht hm hd
    (quad_data r k hr (AdjoinRoot.adjoinRoot_eq_top (f := f)) σ hs b)

-- Unconditional starting point for every positive n, including even n.
lemma first_multiple (n : ℕ) (hn : 0 < n) :
    ∃ k : ℕ, Squarefree k ∧ k % 4 = 3 ∧ n ∣ h k ∧ k ≤ 4 * (11 * (2 * n + 1)) ^ n := by
  let q := 11 * (2 * n + 1)
  have hq : 2 < q := by unfold q; omega
  have hnq : n < q := by unfold q; omega
  have ho : Odd q := ⟨11 * n + 5, by unfold q; ring⟩
  have h11 : 11 ∣ q := dvd_mul_right _ _
  have hp : 0 < q ^ n := pow_pos (by omega) _
  obtain ⟨k, b, e, hs⟩ := Nat.sq_mul_squarefree (4 * q ^ n - 1)
  have he : b ^ 2 * k + 1 = 4 * q ^ n := by omega
  have hb : 0 < b := Nat.pos_of_ne_zero (by intro hb; simp [hb] at he; omega)
  have hmod : k % 4 = 3 := by
    have hg : b * b * k % 4 = 3 := by rw [← sq]; omega
    rw [Nat.mul_mod (b * b) k, Nat.mul_mod b b] at hg
    have hu := Nat.mod_lt b (by decide : 0 < 4)
    interval_cases b % 4 <;> norm_num at hg <;> omega
  refine ⟨k, hs, hmod, family hn hq hnq ho h11 (by omega) he, ?_⟩
  have := Nat.le_mul_of_pos_left k (pow_pos hb 2)
  change k ≤ 4 * q ^ n
  omega

-- An empty initial interval would stay empty up to the constructed field.
lemma descend_counts {n : ℕ} (A : ℕ → ℕ) {B X : ℕ} (hX : 0 < X)
    (h1 : ∀ j : ℕ, X * 2 ^ j < B → A (2 * (X * 2 ^ j)) ^ 2 ≤ 16 * n * (A (X * 2 ^ j)) ^ 2)
    (hB : ∀ Y ≥ B, 0 < A Y) : 0 < A X := by
  by_contra! h
  have hz (j : ℕ) : A (X * 2 ^ j) = 0 := by
    induction j with
    | zero => simpa using (Nat.eq_zero_of_le_zero h)
    | succ j ih =>
      have hlt : X * 2 ^ j < B := by
        by_contra! he
        exact (hB _ he).ne' ih
      have hw := h1 j hlt
      rw [ih] at hw
      rw [show X * 2 ^ (j + 1) = 2 * (X * 2 ^ j) by ring]
      simpa using hw
  exact (hB (X * 2 ^ B) (Nat.lt_two_pow_self.le.trans
    (Nat.le_mul_of_pos_left _ hX))).ne' (hz B)

lemma positive_start (h₁ : H1) (h₂ : H2) {n : ℕ} (hn : 2 ≤ n) :
    ((Finset.range (8 * n ^ 2 + 1)).filter fun k =>
        Squarefree k ∧ k % 4 = 3 ∧ ∃ j : ℕ, h k = (2 * j + 1) * n).Nonempty := by
  let A := fun X : ℕ => ((Finset.range (X + 1)).filter fun k => Squarefree k ∧ k % 4 = 3 ∧ n ∣ h k).card
  let F := ((Finset.range (8 * n ^ 2 + 1)).filter fun k =>
      Squarefree k ∧ k % 4 = 3 ∧ ∃ j : ℕ, h k = (2 * j + 1) * n)
  obtain ⟨k, hs, hk, hd, hb⟩ := first_multiple n (by omega)
  have hA : 0 < A (8 * n ^ 2) := by
    apply descend_counts (n := n) A (B := 4 * (11 * (2 * n + 1)) ^ n) (by positivity) (h₁ n hn)
    intro Y hY
    exact Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hb.trans hY)), hs, hk, hd⟩⟩
  have hh : A (8 * n ^ 2) ^ 2 ≤ 4 * n * F.card ^ 2 := h₂ n hn
  change F.Nonempty
  apply Finset.card_pos.mp
  by_contra! hz
  rw [Nat.eq_zero_of_le_zero hz] at hh
  have : 0 < A (8 * n ^ 2) ^ 2 := pow_pos hA _
  simp at hh
  omega

-- For i ≥ 1 use 4/(2i+3)² ≤ 1/(i+1) - 1/(i+2). At i = 0 use 4/9
-- in place of 1/2. The saving of 1/18 survives the entire sum.
lemma weighted_tail (f : ℕ → ℕ) (A : ℕ)
    (ht : ∀ i : ℕ, (2 * i + 3) ^ 2 * f i ≤ 4 * A) (M : ℕ) :
    M = 0 ∨ 18 * (M + 1) * (∑ i ∈ Finset.range M, f i) + (M + 1) * A ≤ 18 * M * A := by
  induction M with
  | zero => simp
  | succ M ih =>
    right
    rw [Finset.sum_range_succ]
    cases M with
    | zero =>
      simp
      have h0 := ht 0
      norm_num at h0
      omega
    | succ L =>
      replace ih := ih.resolve_left (Nat.succ_ne_zero _)
      have t : 4 * (L + 1 + 1) * (L + 1 + 2) * f (L + 1) ≤ 4 * A :=
        (Nat.mul_le_mul_right (f (L + 1)) (by nlinarith :
          4 * (L + 1 + 1) * (L + 1 + 2) ≤ (2 * (L + 1) + 3) ^ 2)).trans (ht (L + 1))
      apply le_of_mul_le_mul_left _ (Nat.succ_pos (L + 1))
      nlinarith only [Nat.mul_le_mul_left (L + 1 + 2) ih, t]

-- The obstructing sets need not be disjoint. A finite subcover suffices.
lemma sieve_count (S E : Finset ℕ) (B : ℕ → Finset ℕ)
    (cover : ∀ k ∈ S, k ∈ E ∨ ∃ i : ℕ, k ∈ B i)
    (ht : ∀ i : ℕ, (2 * i + 3) ^ 2 * (B i).card ≤ 4 * S.card) :
    S.card ≤ 18 * E.card := by
  classical
  have hcov : ∃ M : ℕ, S ⊆ E ∪ (Finset.range M).biUnion B := by
    have he : ∀ k : ℕ, ∃ i : ℕ, k ∈ S → k ∈ E ∨ k ∈ B i := by
      intro k
      by_cases hk : k ∈ S
      · rcases cover k hk with hk' | ⟨i, hi⟩
        · exact ⟨0, fun _ => Or.inl hk'⟩
        · exact ⟨i, fun _ => Or.inr hi⟩
      · exact ⟨0, fun h => (hk h).elim⟩
    choose j hj using he
    refine ⟨S.sup j + 1, ?_⟩
    intro k hk
    rcases hj k hk with he' | hb
    · exact Finset.mem_union_left _ he'
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨j k, Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup hk)), hb⟩)
  obtain ⟨M, hM⟩ := hcov
  have hcard : S.card ≤ E.card + ∑ i ∈ Finset.range M, (B i).card :=
    (Finset.card_le_card hM).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left Finset.card_biUnion_le _))
  have hsum := weighted_tail (fun i => (B i).card) S.card ht M
  rcases hsum with rfl|hsum
  · simp at hcard
    omega
  have ht' : 18 * (∑ i ∈ Finset.range M, (B i).card) ≤ 17 * S.card := by
    apply le_of_mul_le_mul_left _ (Nat.succ_pos M)
    nlinarith
  omega

-- A proper odd quotient has an odd prime divisor. Index the corresponding
-- obstructions by the odd numbers from 3 on, using empty sets at composites.
lemma sieve_hit {n X : ℕ} :
    let F := fun n : ℕ => ((Finset.range (X + 1)).filter fun k =>
        Squarefree k ∧ k % 4 = 3 ∧ ∃ j : ℕ, h k = (2 * j + 1) * n)
    0 < (F n).card →
    (∀ p : ℕ, p.Prime → 3 ≤ p → p ^ 2 * (F (p * n)).card ≤ 4 * (F n).card) →
    0 < a n ∧ a n ≤ X := by
  intro F hpos htail
  let E := (F n).filter fun k => h k = n
  let B := fun i : ℕ => if (2 * i + 3).Prime then F ((2 * i + 3) * n) else ∅
  have hc : (F n).card ≤ 18 * E.card := by
    refine sieve_count (F n) E B ?_ ?_
    · intro k hk
      by_cases he : h k = n
      · exact Or.inl (Finset.mem_filter.mpr ⟨hk, he⟩)
      right
      obtain ⟨hkr, hsf, hk3, j, hj⟩ := Finset.mem_filter.mp hk
      have hj1 : 2 * j + 1 ≠ 1 := by intro e; rw [e, one_mul] at hj; exact he hj
      obtain ⟨p, hp, r, hr⟩ := Nat.exists_prime_and_dvd hj1
      have hop : Odd p ∧ Odd r := Nat.odd_mul.mp (show Odd (p * r) from hr ▸ (show Odd (2 * j + 1) from ⟨j, rfl⟩))
      obtain ⟨m, hm⟩ := hop.1
      obtain ⟨l, hl⟩ := hop.2
      have hp2 := hp.two_le
      refine ⟨m - 1, ?_⟩
      have hmp : 2 * (m - 1) + 3 = p := by omega
      unfold B
      rw [hmp, if_pos hp]
      exact Finset.mem_filter.mpr ⟨hkr, hsf, hk3, l, by rw [hj, hr, hl]; ring⟩
    · intro i
      unfold B
      split
      · exact htail _ (by assumption) (by omega)
      · simp
  obtain ⟨k, hk⟩ := Finset.card_pos.mp (show 0 < E.card by omega)
  obtain ⟨hfk, he⟩ := Finset.mem_filter.mp hk
  obtain ⟨hkr, hs, hk3, _⟩ := Finset.mem_filter.mp hfk
  have hw := witness_bounds hs hk3 he
  exact ⟨hw.1, hw.2.trans (Nat.le_of_lt_succ (Finset.mem_range.mp hkr))⟩

-- An unconditional comparison of the moment ratios. Pairing k and l gives
-- a nonnegative term containing (Y k - Y l) times (Y k ^ r - Y l ^ r).
lemma moment_cross (S : Finset ℕ) (Y : ℕ → ℝ) (hy : ∀ k, 0 ≤ Y k) (r : ℕ) :
    let M := fun a : ℕ => ∑ k ∈ S, (Y k) ^ a
    M (r + 1) * M (2 * r) ≤ M r * M (2 * r + 1) := by
  intro M
  have hpair (k l : ℕ) : 0 ≤
      Y k ^ r * Y l ^ (2 * r + 1) - Y k ^ (r + 1) * Y l ^ (2 * r) -
      Y k ^ (2 * r) * Y l ^ (r + 1) + Y k ^ (2 * r + 1) * Y l ^ r := by
    have hm : 0 ≤ (Y k ^ r - Y l ^ r) * (Y k - Y l) := by
      rcases le_total (Y k) (Y l) with h|h
      · exact mul_nonneg_of_nonpos_of_nonpos
          (sub_nonpos.mpr (pow_le_pow_left₀ (hy k) h _)) (sub_nonpos.mpr h)
      · exact mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (hy l) h _)) (sub_nonneg.mpr h)
    have h := mul_nonneg (mul_nonneg (pow_nonneg (hy k) r) (pow_nonneg (hy l) r)) hm
    simp only [two_mul, pow_add, pow_one] at *
    linarith
  have hsum := Finset.sum_nonneg (s := S) fun k _ =>
    Finset.sum_nonneg (s := S) fun l _ => hpair k l
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at hsum
  unfold M
  linarith

-- Sum the gains at finitely many fixed orders before applying the eventual bounds.
lemma ratio_large (R : ℕ → ℕ → ℝ) {c : ℝ} (hc : 0 < c)
    (hr : ∀ n, 0 ≤ R n 0)
    (hg : ∀ j : ℕ, ∀ᶠ n : ℕ in atTop, R n j + c / (j + 1: ℝ) ≤ R n (j + 1))
    (B : ℝ) : ∃ j, ∀ᶠ n : ℕ in atTop, B < R n j := by
  have hb (j : ℕ) : ∀ᶠ n : ℕ in atTop, c * (harmonic j : ℝ) ≤ R n j := by
    induction j with
    | zero => simpa using (Eventually.of_forall hr : ∀ᶠ n : ℕ in atTop, 0 ≤ R n 0)
    | succ j ih =>
      filter_upwards [ih, hg j] with n h1 h2
      rw [harmonic_succ]
      push_cast
      rw [mul_add, ← div_eq_mul_inv]
      exact (add_le_add_left h1 _).trans h2
  obtain ⟨j, hj⟩ := exists_nat_gt (Real.exp (B / c))
  have hl : B / c < (harmonic j : ℝ) := by
    have hlog : B / c < Real.log ((j: ℝ) + 1) :=
      (Real.lt_log_iff_exp_lt (by linarith [Real.exp_pos (B / c)])).mpr (by linarith)
    exact hlog.trans_le (by simpa using log_add_one_le_harmonic j)
  have hb' : B < c * (harmonic j : ℝ) := by rw [mul_comm]; exact (div_lt_iff₀ hc).mp hl
  exact ⟨j, (hb j).mono fun n hn => hb'.trans_le hn⟩

-- A weighted average above B requires a member above B.
lemma large_value (S : Finset ℕ) (Y : ℕ → ℝ) (hY : ∀ k, 0 ≤ Y k) (r : ℕ)
    {B : ℝ} (hB : 0 < B)
    (hR : B < (∑ k ∈ S, Y k ^ (r + 1)) / (∑ k ∈ S, Y k ^ r)) :
    ∃ k ∈ S, B < Y k := by
  by_contra! h
  have hd : 0 ≤ ∑ k ∈ S, Y k ^ r := Finset.sum_nonneg fun k _ => pow_nonneg (hY _) _
  rcases hd.eq_or_lt with h0 | h1
  · rw [← h0, div_zero] at hR
    exact (hB.trans hR).false
  apply (not_le_of_gt ((lt_div_iff₀ h1).mp hR))
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun k hk => by
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_right (h k hk) (pow_nonneg (hY k) _)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a060649_c2.main := by
  intro h₁ h₂ h₃ h₄
  constructor
  · intro n hn
    rcases hn.eq_or_lt with he|hgt
    · rw [← he, a_one]
      decide
    have hs := h₄.1 n hgt
    simp only [Nat.zero_add, Nat.div_one] at hs
    exact (sieve_hit (n := n) (X := 8 * n ^ 2)
      (Finset.card_pos.mpr (positive_start h₁ h₂ hgt)) hs).1
  · let F := fun n : ℕ => ((Finset.range (8 * n ^ 2 + 1)).filter fun k =>
      Squarefree k ∧ k % 4 = 3 ∧ ∃ j : ℕ, h k = (2 * j + 1) * n)
    let Y := fun n k : ℕ => (n: ℝ) ^ 2 / k
    let M := fun n r : ℕ => ∑ k ∈ F n, (Y n k) ^ r
    let R := fun n j : ℕ => M n (2 ^ j + 1) / M n (2 ^ j)
    have hY (n k : ℕ) : 0 ≤ Y n k := by unfold Y; positivity
    have hM (n r : ℕ) : 0 ≤ M n r :=
      Finset.sum_nonneg fun k _ => pow_nonneg (hY n k) _
    have hr (n : ℕ) : 0 ≤ R n 0 := div_nonneg (hM _ _) (hM _ _)
    obtain ⟨c, hc, hgrow⟩ := h₃
    have hg (j : ℕ) : ∀ᶠ n : ℕ in atTop, R n (2 * j) + c / ((j: ℝ) + 1) ≤ R n (2 * (j + 1)) := by
      filter_upwards [hgrow j, eventually_ge_atTop (2: ℕ)] with n hg' hn
      have hne : (F n).Nonempty := positive_start h₁ h₂ hn
      have hmp (r : ℕ) : 0 < M n r := by
        refine Finset.sum_pos ?_ hne
        intro k hk
        have hmod := (Finset.mem_filter.mp hk).2.2.1
        have hk0 : 0 < k := by omega
        unfold Y
        positivity
      have hstep (l : ℕ) : R n l ≤ R n (l + 1) := by
        unfold R
        rw [pow_succ', div_le_div_iff₀ (hmp _) (hmp _), mul_comm (M n (2 * 2 ^ l + 1))]
        exact moment_cross (F n) (Y n) (hY n) (2 ^ l)
      obtain ⟨i, hi, hii, hh⟩ := hg' hne
      rw [show 2 * (j + 1) = 2 * j + 1 + 1 by omega]
      rcases (show i = 2 * j ∨ i = 2 * j + 1 by omega) with rfl|rfl
      · exact hh.trans (hstep _)
      · exact (add_le_add_left (hstep _) _).trans hh
    apply Asymptotics.IsLittleO.of_bound
    intro ε hε
    obtain ⟨t, ht⟩ := exists_nat_gt (8 / ε)
    obtain ⟨j, hj⟩ := ratio_large (fun n j => R n (2 * j)) hc hr hg ((t: ℝ) + 1)
    filter_upwards [hj, h₄.2 t] with n hbig htail
    obtain ⟨k, hk, hk'⟩ := large_value (F n) (Y n) (hY n) (2 ^ (2 * j)) (by positivity : 0 < (t: ℝ) + 1) hbig
    obtain ⟨_, hs, hmod, hw⟩ := Finset.mem_filter.mp hk
    have hk0 : 0 < k := by omega
    have ht1 : (t + 1) * k ≤ 8 * n ^ 2 := by
      have hw' := (lt_div_iff₀ (by positivity : 0 < (k: ℝ))).mp hk'
      have ht' : (t + 1) * k < n ^ 2 := by exact_mod_cast hw'
      omega
    let X := 8 * n ^ 2 / (t + 1)
    have hkX : k ≤ X := by
      rw [mul_comm] at ht1
      exact (Nat.le_div_iff_mul_le (by omega : 0 < t + 1)).mpr ht1
    have hp : 0 < ((Finset.range (X + 1)).filter fun k =>
        Squarefree k ∧ k % 4 = 3 ∧ ∃ j : ℕ, h k = (2 * j + 1) * n).card :=
      Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hkX), hs, hmod, hw⟩⟩
    have ha := (sieve_hit (n := n) (X := X) hp htail).2
    have hmul : a n * (t + 1) ≤ 8 * n ^ 2 :=
      (Nat.mul_le_mul_right _ ha).trans (Nat.div_mul_le_self _ _)
    have hmul' : (a n: ℝ) * ((t: ℝ) + 1) ≤ 8 * (n: ℝ) ^ 2 := by exact_mod_cast hmul
    have h8 : 8 ≤ ε * ((t: ℝ) + 1) := by
      have := (div_lt_iff₀ hε).mp ht
      nlinarith
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (t: ℝ) + 1)
    exact hmul'.trans ((mul_le_mul_of_nonneg_right h8 (sq_nonneg (n: ℝ))).trans_eq (by ring))

end OMA.R_oeis_a060649_c2_R1

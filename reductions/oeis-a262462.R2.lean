import OMAStatements.S_oeis_a262462
import Mathlib

-- Credit: @kumagi
namespace OMA.R_oeis_a262462_R2
open Finset Filter ArithmeticFunction
open scoped Classical Topology



/-- In a block of length X compare with uniform positive integers up to π((2X)²). -/
def H1 : Prop := ∀ C : ℝ, 0 ≤ C → ∀ᶠ X : ℕ in atTop,
  let L := Nat.primeCounting ((2 * X) ^ 2)
  C < (X : ℝ) / L * L.sqrt

/-- A one-sided second moment on arbitrarily late ranges of disjoint dyadic blocks.
Only deficits count, so a systematic excess over the uniform reference is harmless. -/
def H2 : Prop :=
  let L := fun j : ℕ => Nat.primeCounting ((2 * 2 ^ j) ^ 2)
  let U := fun j : ℕ => ((2 ^ j : ℕ) : ℝ) / L j * (L j).sqrt
  let E := fun j : ℕ => ∑ d ∈ Ioc 0 (L j), (liouville d : ℝ) *
    ((((Ico (2 ^ j) (2 * 2 ^ j)).filter fun x : ℕ => d ∣ Nat.primeCounting (x ^ 2)).card : ℝ)
      - ((2 ^ j : ℕ) : ℝ) / L j * ↑(L j / d : ℕ))
  ∃ C : ℝ, 0 ≤ C ∧ ∀ K : ℕ, ∃ M ≥ K,
    ∑ j ∈ Ico M (2 * M), (max 0 (-E j)) ^ 2 ≤ C * ∑ j ∈ Ico M (2 * M), U j


/-- Evaluate the square detector at prime powers by cancelling consecutive signs. -/
lemma local_factor {p : ℕ} (hp : Nat.Prime p) (k : ℕ) :
    (liouville * zeta) (p ^ k) = if Even k then 1 else 0 := by
  rw [coe_mul_zeta_apply, Nat.divisors_prime_pow hp, sum_map]
  simp only [Function.Embedding.coeFn_mk, liouville_apply (pow_ne_zero _ hp.ne_zero),
    cardFactors_apply_prime_pow hp]
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => norm_num [sum_range_succ]
  | more k ih _ =>
    rw [sum_range_succ, sum_range_succ, ih, pow_succ (-1 : ℤ) (k + 1)]
    simp [Nat.even_add_one, add_assoc]

theorem detector {n : ℕ} (hn : n ≠ 0) :
    (liouville * zeta) n = if IsSquare n then 1 else 0 := by
  have hm := isMultiplicative_liouville.mul isMultiplicative_zeta.natCast
  rw [hm.multiplicative_factorization _ hn, Finsupp.prod, n.support_factorization]
  split
  · rename_i h
    obtain ⟨a, rfl⟩ := h
    have ha : a ≠ 0 := by intro h; simp [h] at hn
    apply prod_eq_one
    intro p hp
    rw [local_factor (Nat.prime_of_mem_primeFactors hp), Nat.factorization_mul ha ha,
      Finsupp.add_apply, if_pos (show Even (a.factorization p + a.factorization p) from ⟨_, rfl⟩)]
  · rename_i h
    by_cases he : ∀ p ∈ n.primeFactors, Even (n.factorization p)
    · exfalso
      apply h
      refine ⟨∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2), ?_⟩
      rw [← prod_mul_distrib]
      refine (Nat.prod_primeFactors_pow_factorization hn).trans (prod_congr rfl ?_)
      intro p hp
      rw [← pow_add]
      congr 1
      obtain ⟨t, ht⟩ := he p hp
      omega
    · push Not at he
      obtain ⟨p,hp,hp'⟩ := he
      exact prod_eq_zero hp (by rw [local_factor (Nat.prime_of_mem_primeFactors hp), if_neg hp'])

/-- The exact floor terms of the uniform model collapse to an integer square root. -/
theorem uniform (L : ℕ) :
    (∑ d ∈ Ioc 0 L, (liouville d : ℝ) * ↑(L / d : ℕ)) = (L.sqrt : ℝ) := by
  have eq : ((Ioc 0 L).filter IsSquare) =
      (Ioc 0 L.sqrt).image (fun y : ℕ => y ^ 2) := by
    ext n
    simp only [mem_image, mem_filter, mem_Ioc]
    constructor
    · rintro ⟨⟨hn,hu⟩,y,rfl⟩
      refine ⟨y, ⟨Nat.pos_of_ne_zero (by intro h; simp [h] at hn), Nat.le_sqrt'.2 ?_⟩, sq y⟩
      simpa [sq] using hu
    · rintro ⟨y,⟨hy,hl⟩,rfl⟩
      exact ⟨⟨by positivity, Nat.le_sqrt'.1 hl⟩, y, sq y⟩
  have h := sum_Ioc_mul_zeta_eq_sum liouville L
  have g : (∑ n ∈ Ioc 0 L, (liouville * zeta) n) = (L.sqrt : ℤ) := by
    refine (sum_congr rfl (fun n hn => detector (mem_Ioc.mp hn).1.ne')).trans ?_
    rw [sum_boole, eq, card_image_of_injective _ (Nat.pow_left_injective (by decide : 2 ≠ 0)),
      Nat.card_Ioc, Nat.sub_zero]
  rw [h] at g
  simpa only [Int.cast_sum, Int.cast_mul, Int.cast_natCast] using congrArg (Int.cast : ℤ → ℝ) g


/-- Transfer to a finite sample, allowing repetitions in the values of f. -/
lemma discrepancy (B : Finset ℕ) (f : ℕ → ℕ) (L : ℕ)
    (hf : ∀ x ∈ B, f x ∈ Ioc 0 L) :
    (∑ d ∈ Ioc 0 L, (liouville d : ℝ) *
      (((B.filter fun x => d ∣ f x).card : ℝ) - (B.card : ℝ) / L * ↑(L / d : ℕ))) =
    ((B.filter fun x => IsSquare (f x)).card : ℝ) - (B.card : ℝ) / L * L.sqrt := by
  simp_rw [mul_sub, mul_left_comm (↑(liouville _) : ℝ) ((B.card : ℝ) / L)]
  rw [sum_sub_distrib, ← mul_sum, uniform]
  congr 1
  simp_rw [← sum_boole, mul_sum, mul_ite, mul_one, mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  obtain ⟨hpos, hle⟩ := mem_Ioc.mp (hf x hx)
  have eq : ((Ioc 0 L).filter fun d => d ∣ f x) = (f x).divisors := by
    ext d
    rw [mem_filter, mem_Ioc, Nat.mem_divisors]
    exact ⟨fun h => ⟨h.2,hpos.ne'⟩, fun h =>
      ⟨⟨Nat.pos_of_dvd_of_pos h.1 hpos, (Nat.le_of_dvd hpos h.1).trans hle⟩, h.1⟩⟩
  rw [← sum_filter, eq, ← Int.cast_sum, ← coe_mul_zeta_apply, detector hpos.ne']
  simp


lemma sample_pos {x : ℕ} (hx : 2 ≤ x) : 0 < Nat.primeCounting (x ^ 2) :=
  lt_of_lt_of_le (by decide : 0 < Nat.primeCounting 2)
    (Nat.monotone_primeCounting (by nlinarith : 2 ≤ x ^ 2))

theorem reference_growth : H1 := by
  intro C hC
  have ht : Tendsto (fun X : ℕ => (((2 * X) ^ 2 : ℕ) : ℝ)) atTop atTop := by
    apply tendsto_atTop_mono _ tendsto_natCast_atTop_atTop
    intro X
    exact_mod_cast (show X ≤ (2 * X) ^ 2 by nlinarith)
  filter_upwards [eventually_ge_atTop 2,
    ht.eventually (Chebyshev.eventually_primeCounting_le (by norm_num : (0 : ℝ) < 1)),
    (Real.tendsto_log_atTop.comp ht).eventually
      (eventually_gt_atTop (16 * C ^ 2 * (Real.log 4 + 1)))] with X hx hπ hlog
  let L := Nat.primeCounting ((2 * X) ^ 2)
  have hL : 0 < L := sample_pos (by omega)
  have hl : 0 < (L : ℝ) := by exact_mod_cast hL
  have hs : (L : ℝ) ≤ 4 * (L.sqrt : ℝ) ^ 2 := by
    have := Nat.lt_succ_sqrt L
    have hp := Nat.sqrt_pos.mpr hL
    exact_mod_cast (show L ≤ 4 * L.sqrt ^ 2 by nlinarith)
  let t : ℝ := (((2 * X) ^ 2 : ℕ) : ℝ)
  change 16 * C ^ 2 * (Real.log 4 + 1) < Real.log t at hlog
  rw [Nat.floor_natCast] at hπ
  have ht' : (0 : ℝ) < Real.log t := lt_of_le_of_lt (by positivity) hlog
  have hb : 4 * C ^ 2 * L < (X : ℝ) ^ 2 := by
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hπ (by positivity : 0 ≤ 4 * C ^ 2))
    rw [← mul_div_assoc, div_lt_iff₀ ht']
    have eq : t = 4 * (X : ℝ) ^ 2 := by dsimp [t]; push_cast; ring
    change 4 * C ^ 2 * ((Real.log 4 + 1) * t) < (X : ℝ) ^ 2 * Real.log t
    conv_lhs => rw [eq]
    nlinarith only [mul_lt_mul_of_pos_left hlog (by positivity : 0 < (X : ℝ) ^ 2)]
  change C < (X : ℝ) / L * L.sqrt
  rw [div_mul_eq_mul_div, lt_div_iff₀ hl]
  have hsq : (C * L) ^ 2 < ((X : ℝ) * L.sqrt) ^ 2 := by
    nlinarith only [mul_lt_mul_of_pos_right hb hl,
      mul_le_mul_of_nonneg_left hs (sq_nonneg (X : ℝ))]
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq


/-- A finite second-moment test. It certifies more than A observations on some block. -/
lemma large_sample (S : Finset ℕ) (hs : S.Nonempty) (U E : ℕ → ℝ)
    {A C : ℝ} (ha : 0 ≤ A) (hc : 0 ≤ C)
    (hu : ∀ j ∈ S, 4 * C + 2 * A < U j)
    (hv : ∑ j ∈ S, (max 0 (-E j)) ^ 2 ≤ C * ∑ j ∈ S, U j) :
    ∃ j ∈ S, A < U j + E j := by
  by_contra! h
  rw [mul_sum] at hv
  refine (not_lt_of_ge hv) (sum_lt_sum_of_nonempty hs ?_)
  intro j hj
  have hu' := hu j hj
  have hm : U j / 2 < max 0 (-E j) :=
    lt_of_lt_of_le (by linarith [h j hj]) (le_max_right _ _)
  have hp : 0 < U j := by linarith
  nlinarith [mul_pos hp (show 0 < U j - 4 * C by linarith),
    mul_self_lt_mul_self (by linarith : 0 ≤ U j / 2) hm]

theorem many_in_block (hg : H1) (hv : H2) (K A : ℕ) :
    ∃ X > K, 2 ≤ X ∧ A <
      ((Ico X (2 * X)).filter fun x : ℕ => IsSquare (Nat.primeCounting (x ^ 2))).card := by
  let L := fun j : ℕ => Nat.primeCounting ((2 * 2 ^ j) ^ 2)
  let U := fun j : ℕ => ((2 ^ j : ℕ) : ℝ) / L j * (L j).sqrt
  let E := fun j : ℕ => ∑ d ∈ Ioc 0 (L j), (liouville d : ℝ) *
    ((((Ico (2 ^ j) (2 * 2 ^ j)).filter fun x : ℕ => d ∣ Nat.primeCounting (x ^ 2)).card : ℝ)
      - ((2 ^ j : ℕ) : ℝ) / L j * ↑(L j / d : ℕ))
  obtain ⟨C,hc,hv⟩ := hv
  have ht := tendsto_pow_atTop_atTop_of_one_lt (by decide : (1 : ℕ) < 2)
  obtain ⟨N,hn⟩ := eventually_atTop.1 ((ht.eventually
    (hg (4 * C + 2 * A) (by positivity))).and (ht.eventually (eventually_gt_atTop (K + 1))))
  obtain ⟨M,hm,hv⟩ := hv (N + 1)
  obtain ⟨j,hj,he⟩ := large_sample (Ico M (2*M))
    ⟨M,mem_Ico.mpr ⟨le_rfl,by omega⟩⟩ U E (Nat.cast_nonneg A) hc
    (fun i hi => (hn i (by have := (mem_Ico.mp hi).1; omega)).1) hv
  let X : ℕ := 2 ^ j
  have hx : K + 1 < X := (hn j (by have := (mem_Ico.mp hj).1; omega)).2
  refine ⟨X, by omega, by omega, ?_⟩
  have eq := discrepancy (Ico X (2 * X)) (fun x => Nat.primeCounting (x ^ 2)) (L j)
    (by
      intro x h
      obtain ⟨hl,hu⟩ := mem_Ico.mp h
      exact mem_Ioc.mpr ⟨sample_pos (by omega),
        Nat.monotone_primeCounting (Nat.pow_le_pow_left hu.le 2)⟩)
  rw [show (Ico X (2 * X)).card = X by rw [Nat.card_Ico]; omega] at eq
  change E j = _ - U j at eq
  rw [eq, add_sub_cancel] at he
  exact_mod_cast he

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a262462.main := by
  intro hg hv
  apply Set.infinite_of_forall_exists_gt
  intro K
  obtain ⟨X,hk,hx,h⟩ := many_in_block hg hv K 0
  obtain ⟨x,hx'⟩ := card_pos.mp h
  obtain ⟨hl,y,hy⟩ := mem_filter.mp hx'
  have hb := (mem_Ico.mp hl).1
  have hp := sample_pos (show 2 ≤ x by omega)
  refine ⟨x, ⟨by omega, y, ?_, hy.trans (sq y).symm⟩, by omega⟩
  exact Nat.pos_of_ne_zero (by intro h; simp [hy,h] at hp)

end OMA.R_oeis_a262462_R2


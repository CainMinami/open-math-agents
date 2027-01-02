import OMAReductions.R_oeis_a234567_R1_H3_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @deetilya
-- Adapted from @Coglizer's partition and totient certificates:
-- https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a234567.R1.H1.lean
-- https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a234567.R1.H2.lean
-- Partition evaluation adapted from @prathameshnium.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bcf3a8555171b84eea3968d0033823ac8bfa497f/proofs/OeisA41.noPowerPartitionNumber.R1.H1.R1.H1.lean (via LTS Wiki)
-- Factor certificates and interval lemmas adapted from @physbuzz.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5bdfc4663a2d1dfe1cd46e8f1427a55410e451eb/proofs/OeisA236097.conjecture.R1.H1.lean (via LTS Wiki)
-- Lucas certificate helpers adapted from @kimihiro64, with credit to @i-kacba.

/-!
# A234567, the interval 7000 < n ≤ 14000

Four primes suffice: 1297, 2137, 3169 and 4663. The table uses the first two
wherever a smooth totient sum reaches them, and 3169 or 4663 on the rest.
P(1296), P(2136), P(3168) and P(4662) are digits of one inverse of the
truncated pentagonal series in base 2^9324. Lucas certificates prove the two
new partition numbers prime, and norm_num proves every prime factor below 10^12.
Each table entry records factorizations of k and m.
-/

namespace PartitionDigits

open PowerSeries PowerSeries.WithPiTopology

/-- `(-1)^j`. -/
def sgn (j : ℕ) : ℤ := if j % 2 = 0 then 1 else -1

/-- The pentagonal number of `j`. -/
def pP (j : ℕ) : ℕ := pentagonal (j : ℤ)

/-- The pentagonal number of `-j`. -/
def pN (j : ℕ) : ℕ := pentagonal (-(j : ℤ))

/-- The terms of index `j` and `-j` of the pentagonal series truncated at degree `N`, at `b`. -/
def term (N b j : ℕ) : ℤ :=
  sgn j * ((if pP j ≤ N then ((b ^ pP j : ℕ) : ℤ) else 0) +
    (if 0 < j ∧ pN j ≤ N then ((b ^ pN j : ℕ) : ℤ) else 0))

/-- `term N b j`, divided by `b ^ pP j`. -/
def leaf (N b j : ℕ) : ℤ :=
  sgn j * ((if pP j ≤ N then 1 else 0) +
    (if 0 < j ∧ pN j ≤ N then ((b ^ (pN j - pP j) : ℕ) : ℤ) else 0))

/-- A pair `(v, o)` with `v * b ^ o` the sum of `term N b j` for `lo ≤ j < lo + len`.
The balanced split keeps every intermediate number small. -/
def node (N b : ℕ) : ℕ → ℕ → ℕ → ℤ × ℕ
  | 0, lo, len => (∑ i ∈ Finset.range len, term N b (lo + i), 0)
  | d + 1, lo, len =>
    if len = 0 then (0, 0) else
    if len = 1 then (leaf N b lo, pP lo) else
    let l := node N b d lo (len / 2)
    let r := node N b d (lo + len / 2) (len - len / 2)
    let o := min l.2 r.2
    (l.1 * ((b ^ (l.2 - o) : ℕ) : ℤ) + r.1 * ((b ^ (r.2 - o) : ℕ) : ℤ), o)

/- Correctness of the tree -/

lemma pP_le_pN (j : ℕ) : pP j ≤ pN j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [pP, pN]
  · exact (pentagonal_lt_pentagonal_neg (by exact_mod_cast hj)).le

lemma leaf_spec (N b j : ℕ) : leaf N b j * ((b ^ pP j : ℕ) : ℤ) = term N b j := by
  have h := pP_le_pN j
  have hp : (b ^ pN j : ℕ) = b ^ (pN j - pP j) * b ^ pP j := by
    rw [← pow_add, Nat.sub_add_cancel h]
  unfold leaf term
  rw [hp]
  push_cast
  split_ifs <;> ring

lemma node_spec (N b : ℕ) (d : ℕ) : ∀ lo len : ℕ,
    (node N b d lo len).1 * ((b ^ (node N b d lo len).2 : ℕ) : ℤ) =
      ∑ i ∈ Finset.range len, term N b (lo + i) := by
  induction d with
  | zero => intro lo len; simp [node]
  | succ d ih =>
    intro lo len
    rw [node]
    split_ifs with h0 h1
    · simp [h0]
    · subst h1
      simpa using leaf_spec N b lo
    · dsimp only
      have hl := ih lo (len / 2)
      have hr := ih (lo + len / 2) (len - len / 2)
      set l := node N b d lo (len / 2)
      set r := node N b d (lo + len / 2) (len - len / 2)
      have hsplit : len = len / 2 + (len - len / 2) := by omega
      have hsum : ∑ i ∈ Finset.range len, term N b (lo + i) =
          ∑ i ∈ Finset.range (len / 2), term N b (lo + i) +
            ∑ i ∈ Finset.range (len - len / 2), term N b (lo + len / 2 + i) := by
        conv_lhs => rw [hsplit]
        rw [Finset.sum_range_add]
        simp only [add_assoc]
      rw [hsum]
      have e1 : ((b ^ (l.2 - min l.2 r.2) : ℕ) : ℤ) * ((b ^ min l.2 r.2 : ℕ) : ℤ) =
          ((b ^ l.2 : ℕ) : ℤ) := by
        rw [← Nat.cast_mul, ← pow_add, Nat.sub_add_cancel (min_le_left _ _)]
      have e2 : ((b ^ (r.2 - min l.2 r.2) : ℕ) : ℤ) * ((b ^ min l.2 r.2 : ℕ) : ℤ) =
          ((b ^ r.2 : ℕ) : ℤ) := by
        rw [← Nat.cast_mul, ← pow_add, Nat.sub_add_cancel (min_le_right _ _)]
      rw [← hl, ← hr]
      linear_combination l.1 * e1 + r.1 * e2

/- The pentagonal series, truncated and evaluated -/

lemma negOnePow_natCast (j : ℕ) : ((Int.negOnePow (j : ℤ) : ℤˣ) : ℤ) = sgn j := by
  unfold sgn
  split_ifs with h
  · rw [Int.negOnePow_even _ ((Int.even_coe_nat j).2 (Nat.even_iff.2 h))]; rfl
  · rw [Int.negOnePow_odd _ ((Int.odd_coe_nat j).2 (Nat.odd_iff.2 (by omega)))]; rfl

lemma coeff_pP (j : ℕ) : coeff (pP j) (pentagonalSeries ℤ) = sgn j := by
  rw [pP, coeff_pentagonalSeries_pentagonal]
  simp [negOnePow_natCast]

lemma coeff_pN (j : ℕ) : coeff (pN j) (pentagonalSeries ℤ) = sgn j := by
  rw [pN, coeff_pentagonalSeries_pentagonal, Int.negOnePow_neg]
  simp [negOnePow_natCast]

lemma abs_coeff_le_one (i : ℕ) : |coeff i (pentagonalSeries ℤ)| ≤ 1 := by
  by_cases hi : i ∈ Set.range pentagonal
  · obtain ⟨k, rfl⟩ := hi
    rw [coeff_pentagonalSeries_pentagonal]
    rcases Int.even_or_odd k with h | h
    · rw [Int.negOnePow_even _ h]; simp
    · rw [Int.negOnePow_odd _ h]; simp
  · rw [coeff_pentagonalSeries_eq_zero _ hi]; simp

lemma pP_inj : Function.Injective pP := fun a c h => by
  have := pentagonal_injective h
  exact_mod_cast this

lemma pN_inj : Function.Injective pN := fun a c h => by
  have := pentagonal_injective h
  have : (a : ℤ) = c := by linarith
  exact_mod_cast this

/-- The truncated pentagonal series at `b`, as a sparse sum. -/
lemma sum_reindex (N J b : ℕ) (hJ1 : N < pentagonal ((J : ℤ) + 1))
    (hJ2 : N < pentagonal (-((J : ℤ) + 1))) :
    ∑ i ∈ Finset.range (N + 1), coeff i (pentagonalSeries ℤ) * (b : ℤ) ^ i =
      ∑ j ∈ Finset.range (J + 1), term N b j := by
  set P := pentagonalSeries ℤ
  set A := ((Finset.range (J + 1)).filter (fun j => pP j ≤ N)).image pP
  set B := ((Finset.range (J + 1)).filter (fun j => 0 < j ∧ pN j ≤ N)).image pN
  have hA : ∑ j ∈ Finset.range (J + 1), (if pP j ≤ N then sgn j * ((b ^ pP j : ℕ) : ℤ) else 0) =
      ∑ i ∈ A, coeff i P * (b : ℤ) ^ i := by
    rw [Finset.sum_image (fun x _ y _ h => pP_inj h), Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp [P, coeff_pP]
  have hB : ∑ j ∈ Finset.range (J + 1),
      (if 0 < j ∧ pN j ≤ N then sgn j * ((b ^ pN j : ℕ) : ℤ) else 0) =
      ∑ i ∈ B, coeff i P * (b : ℤ) ^ i := by
    rw [Finset.sum_image (fun x _ y _ h => pN_inj h), Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp [P, coeff_pN]
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro i hiA hiB
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hiA
    obtain ⟨c, hc, hac⟩ := Finset.mem_image.1 hiB
    have hc0 := (Finset.mem_filter.1 hc).2.1
    have h := pentagonal_injective hac
    omega
  have hterm : ∀ j, term N b j = (if pP j ≤ N then sgn j * ((b ^ pP j : ℕ) : ℤ) else 0) +
      (if 0 < j ∧ pN j ≤ N then sgn j * ((b ^ pN j : ℕ) : ℤ) else 0) := by
    intro j; unfold term; split_ifs <;> ring
  rw [Finset.sum_congr rfl (fun j _ => hterm j), Finset.sum_add_distrib, hA, hB,
    ← Finset.sum_union hdisj]
  symm
  apply Finset.sum_subset
  · intro i hi
    rcases Finset.mem_union.1 hi with h | h
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h
      exact Finset.mem_range.2 (by have := (Finset.mem_filter.1 ha).2; omega)
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h
      exact Finset.mem_range.2 (by have := (Finset.mem_filter.1 ha).2.2; omega)
  · intro i hi hni
    have hiN : i ≤ N := by have := Finset.mem_range.1 hi; omega
    by_contra hne
    have hc : coeff i P ≠ 0 := left_ne_zero_of_mul hne
    have hr : i ∈ Set.range pentagonal := by
      by_contra h
      exact hc (coeff_pentagonalSeries_eq_zero _ h)
    obtain ⟨k, rfl⟩ := hr
    rcases le_or_gt 0 k with hk | hk
    · obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = j := ⟨k.toNat, by omega⟩
      have hjJ : j ≤ J := by
        by_contra hjJ
        have := pentagonal_strictMonoOn.monotoneOn (a := (J : ℤ) + 1) (b := (j : ℤ))
          (by simp only [Set.mem_Ici]; positivity) (by simp) (by omega)
        omega
      apply hni
      apply Finset.mem_union_left
      exact Finset.mem_image.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hiN⟩, rfl⟩
    · obtain ⟨c, rfl⟩ : ∃ c : ℕ, k = -(c : ℤ) := ⟨(-k).toNat, by omega⟩
      have hc0 : 0 < c := by omega
      have hcJ : c ≤ J := by
        by_contra hcJ
        have := pentagonal_strictAntiOn.antitoneOn (a := -(c : ℤ)) (b := -((J : ℤ) + 1))
          (by simp only [Set.mem_Iic]; omega) (by simp only [Set.mem_Iic]; omega) (by omega)
        omega
      apply hni
      apply Finset.mem_union_right
      exact Finset.mem_image.2
        ⟨c, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hc0, hiN⟩, rfl⟩

lemma eval_trunc (N : ℕ) (x : ℤ) :
    (trunc (N + 1) (pentagonalSeries ℤ)).eval x =
      ∑ i ∈ Finset.range (N + 1), coeff i (pentagonalSeries ℤ) * x ^ i := by
  rw [Polynomial.eval_eq_sum_range' (natDegree_trunc_lt _ N)]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [coeff_trunc, if_pos (Finset.mem_range.1 hi)]

/- Reading coefficients off as digits -/

lemma digits_aux (b : ℤ) (hb : 0 < b) : ∀ (L : ℕ) (d : ℕ → ℤ), (∀ i < L, 0 ≤ d i ∧ d i < b) →
    0 ≤ ∑ i ∈ Finset.range L, d i * b ^ i ∧ ∑ i ∈ Finset.range L, d i * b ^ i < b ^ L ∧
      ∀ m < L, (∑ i ∈ Finset.range L, d i * b ^ i) / b ^ m % b = d m := by
  intro L
  induction L with
  | zero => intro d _; simp
  | succ L ih =>
    intro d hd
    obtain ⟨h0, h1, h2⟩ := ih (fun i => d (i + 1)) (fun i hi => hd (i + 1) (by omega))
    set S := ∑ i ∈ Finset.range L, d (i + 1) * b ^ i
    have hsum : ∑ i ∈ Finset.range (L + 1), d i * b ^ i = d 0 + b * S := by
      rw [Finset.sum_range_succ', Finset.mul_sum]
      simp only [pow_succ, pow_zero, mul_one]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    obtain ⟨hd0, hd1⟩ := hd 0 (by omega)
    rw [hsum]
    refine ⟨by positivity, ?_, ?_⟩
    · have : S ≤ b ^ L - 1 := by omega
      calc d 0 + b * S ≤ (b - 1) + b * (b ^ L - 1) := by nlinarith
        _ = b ^ (L + 1) - 1 := by ring
        _ < b ^ (L + 1) := by omega
    · intro m hm
      rcases m with _ | m
      · rw [pow_zero, Int.ediv_one, Int.add_mul_emod_self_left]
        exact Int.emod_eq_of_lt hd0 hd1
      · have hdiv : (d 0 + b * S) / b = S := by
          rw [Int.add_mul_ediv_left _ _ hb.ne', Int.ediv_eq_zero_of_lt hd0 hd1, zero_add]
        rw [pow_succ', ← Int.ediv_ediv_of_nonneg hb.le, hdiv]
        exact h2 m (by omega)

/- The generating function -/

lemma partitionNumber_eq_card (n : ℕ) :
    (OMA.S_oeis_a234567.P n : ℤ) = ((Nat.Partition.restricted n (fun _ => True)).card : ℤ) := by
  simp [OMA.S_oeis_a234567.P, Nat.Partition.restricted]

lemma gf : PowerSeries.mk (fun n => (OMA.S_oeis_a234567.P n : ℤ)) * pentagonalSeries ℤ = 1 := by
  have h1 : PowerSeries.mk (fun n => (OMA.S_oeis_a234567.P n : ℤ)) =
      PowerSeries.mk (fun n => ((Nat.Partition.restricted n (fun _ => True)).card : ℤ)) := by
    ext n
    simp only [coeff_mk]
    exact partitionNumber_eq_card n
  rw [h1, Nat.Partition.powerSeriesMk_card_restricted_eq_tprod ℤ (fun _ => True),
    ← tprod_one_sub_X_pow ℤ,
    ← (Nat.Partition.multipliable_powerSeriesMk_card_restricted ℤ (fun _ => True)).tprod_mul
      (multipliable_one_sub_X_pow ℤ)]
  simp only [↓reduceIte, pow_mul]
  conv in fun b ↦ _ =>
    ext b
    rw [tsum_pow_mul_one_sub_of_constantCoeff_eq_zero (by simp)]
  exact tprod_one

/-- A crude bound: a partition is determined by its part counts. -/
lemma pn_le (n : ℕ) : OMA.S_oeis_a234567.P n ≤ 2 ^ (n + n - 1) := by
  have h1 : OMA.S_oeis_a234567.P n = (Finset.univ : Finset n.Partition).card := by
    simp [OMA.S_oeis_a234567.P]
  have h2 := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset n.Partition))
    (t := (Finset.Icc 1 n).finsuppAntidiag n) Nat.Partition.toFinsuppAntidiag
    (fun p _ => Nat.Partition.toFinsuppAntidiag_mem_finsuppAntidiag p)
    ((Nat.Partition.toFinsuppAntidiag_injective n).injOn)
  rw [Finset.card_finsuppAntidiag_nat_eq_choose, Nat.card_Icc, Nat.add_sub_cancel] at h2
  rw [h1]
  exact h2.trans (Nat.choose_le_two_pow _ _)

lemma eval_trunc_gen (f : PowerSeries ℤ) (N : ℕ) (x : ℤ) :
    (trunc (N + 1) f).eval x = ∑ i ∈ Finset.range (N + 1), coeff i f * x ^ i := by
  rw [Polynomial.eval_eq_sum_range' (natDegree_trunc_lt _ N)]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [coeff_trunc, if_pos (Finset.mem_range.1 hi)]

/-- The truncated generating function times the truncated pentagonal series is `1` modulo
`b ^ (N + 1)`, after substituting `X = b`. -/
lemma kronecker_inverse (N : ℕ) (b : ℤ) :
    b ^ (N + 1) ∣ (∑ i ∈ Finset.range (N + 1), (OMA.S_oeis_a234567.P i : ℤ) * b ^ i) *
      (∑ i ∈ Finset.range (N + 1), coeff i (pentagonalSeries ℤ) * b ^ i) - 1 := by
  set PG := PowerSeries.mk (fun n => (OMA.S_oeis_a234567.P n : ℤ)) with hPG
  have hcoef : ∀ d < N + 1,
      (trunc (N + 1) PG * trunc (N + 1) (pentagonalSeries ℤ) - 1).coeff d = 0 := by
    intro d hd
    have h := trunc_trunc_mul_trunc (n := N + 1) PG (pentagonalSeries ℤ)
    rw [gf, trunc_one] at h
    have h' := congrArg (fun q : Polynomial ℤ => q.coeff d) h
    simp only [coeff_trunc, if_pos hd, ← Polynomial.coe_mul, Polynomial.coeff_coe] at h'
    rw [Polynomial.coeff_sub, h', sub_self]
  have hdvd := Polynomial.eval_dvd (x := b) (Polynomial.X_pow_dvd_iff.mpr hcoef)
  simp only [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_one, eval_trunc_gen] at hdvd
  simpa [hPG] using hdvd

/- The computation -/

/-- Newton iteration for an inverse modulo `b ^ m`, doubling `m` up to `N + 1`. -/
def newt (e : ℤ) (b N : ℕ) : ℕ → ℕ → ℤ → ℤ
  | 0, _, y => y
  | s + 1, m, y =>
    let m' := min (2 * m) (N + 1)
    let M : ℤ := ((b ^ m' : ℕ) : ℤ)
    newt e b N s m' (y * (2 - e % M * y) % M)

/-- The degree. -/
def N0 : ℕ := 4662

/-- The number of pentagonal index pairs below the degree. -/
def J0 : ℕ := 55

/-- The base of the substitution. -/
def bb : ℕ := 2 ^ 9324

/-- `E(bb)`, the truncated pentagonal series at `bb`. -/
def Ev : ℤ := (node N0 bb 20 0 (J0 + 1)).1 * ((bb ^ (node N0 bb 20 0 (J0 + 1)).2 : ℕ) : ℤ)

/-- The modulus `bb ^ (N0 + 1)`. -/
def BB : ℤ := ((bb ^ (N0 + 1) : ℕ) : ℤ)

/-- The inverse of `E(bb)` modulo `BB`. -/
def xinv : ℤ := newt Ev bb N0 13 1 1

/-- Everything the kernel checks. -/
def cert : Bool :=
  decide (0 ≤ xinv) && decide (xinv < BB) && decide (Ev * xinv % BB = 1)

set_option maxHeartbeats 200000000 in
theorem cert_true : cert = true := by
  decide +kernel

lemma bb_pos : 1 < bb := by decide +kernel

lemma Ev_eq : Ev = ∑ i ∈ Finset.range (N0 + 1), coeff i (pentagonalSeries ℤ) * (bb : ℤ) ^ i := by
  have h := node_spec N0 bb 20 0 (J0 + 1)
  simp only [zero_add] at h
  unfold Ev
  rw [sum_reindex N0 J0 bb (by decide) (by decide)]
  exact h

theorem partition_digit (k : ℕ) (hk : k ≤ 4662) :
    OMA.S_oeis_a234567.P k = xinv.toNat / bb ^ k % bb := by
  have hc := cert_true
  simp only [cert, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨h0, h1⟩, h2⟩ := hc
  set xn := xinv.toNat with hxn
  have hx : (xn : ℤ) = xinv := Int.toNat_of_nonneg h0
  have hb : (0 : ℤ) < bb := by exact_mod_cast (show 0 < bb by have := bb_pos; omega)
  have hBB : BB = (bb : ℤ) ^ (N0 + 1) := by rw [BB, Nat.cast_pow]
  have hB1 : (1 : ℤ) < BB := by
    rw [BB]
    exact_mod_cast Nat.one_lt_pow (by norm_num [N0]) bb_pos
  -- the digits of `P(bb)` are the partition numbers
  have hd : ∀ i < N0 + 1,
      0 ≤ (OMA.S_oeis_a234567.P i : ℤ) ∧ (OMA.S_oeis_a234567.P i : ℤ) < bb := by
    intro i hi
    refine ⟨Int.natCast_nonneg _, ?_⟩
    have hlt : 2 ^ (i + i - 1) < bb := by
      have he : i + i - 1 < 9324 := by
        simp only [N0] at hi
        omega
      exact Nat.pow_lt_pow_right (by decide : 1 < (2 : ℕ)) he
    exact_mod_cast (pn_le i).trans_lt hlt
  obtain ⟨g0, g1, g2⟩ :=
    digits_aux (bb : ℤ) hb (N0 + 1) (fun i => (OMA.S_oeis_a234567.P i : ℤ)) hd
  set Pb := ∑ i ∈ Finset.range (N0 + 1), (OMA.S_oeis_a234567.P i : ℤ) * (bb : ℤ) ^ i with hPb
  -- `P(bb) * E(bb) ≡ 1` and `E(bb) * xinv ≡ 1`, so `P(bb) ≡ xinv`
  have e1 : Pb * Ev ≡ 1 [ZMOD BB] := by
    rw [hBB, Ev_eq]
    exact (Int.modEq_iff_dvd.mpr (kronecker_inverse N0 bb)).symm
  have e2 : Ev * xinv ≡ 1 [ZMOD BB] := by
    unfold Int.ModEq
    rw [h2, Int.emod_eq_of_lt (by norm_num) hB1]
  have e3 : Pb ≡ xinv [ZMOD BB] := by
    calc Pb = Pb * 1 := (mul_one _).symm
      _ ≡ Pb * (Ev * xinv) [ZMOD BB] := (e2.mul_left Pb).symm
      _ = (Pb * Ev) * xinv := by ring
      _ ≡ 1 * xinv [ZMOD BB] := e1.mul_right xinv
      _ = xinv := one_mul _
  have hPx : Pb = xinv := by
    have h := e3
    unfold Int.ModEq at h
    rwa [Int.emod_eq_of_lt g0 (hBB ▸ g1), Int.emod_eq_of_lt h0 h1] at h
  -- read off digit `k`
  have hk' : k < N0 + 1 := by simp only [N0]; omega
  have hdig := g2 k hk'
  rw [hPx, ← hx] at hdig
  have hnat : OMA.S_oeis_a234567.P k = xn / bb ^ k % bb := by
    have : ((xn / bb ^ k % bb : ℕ) : ℤ) = (OMA.S_oeis_a234567.P k : ℤ) := by
      push_cast
      exact hdig
    exact_mod_cast this.symm
  exact hnat

set_option maxHeartbeats 200000000 in
theorem value1297 : OMA.S_oeis_a234567.P 1296 = 1398703012615213588677365804960180341 := by
  rw [partition_digit 1296 (by decide)]
  decide +kernel

set_option maxHeartbeats 200000000 in
theorem value2137 : OMA.S_oeis_a234567.P 2136 = 204931453786129197483756438132982529754356479553 := by
  rw [partition_digit 2136 (by decide)]
  decide +kernel

set_option maxHeartbeats 200000000 in
theorem value3169 : OMA.S_oeis_a234567.P 3168 = 22757918197082858017617136646280039394687006502870793231847 := by
  rw [partition_digit 3168 (by decide)]
  decide +kernel

set_option maxHeartbeats 200000000 in
theorem value4663 : OMA.S_oeis_a234567.P 4662 = 355796142699611121470833669016554460211447993864118624860056027833637947 := by
  rw [partition_digit 4662 (by decide)]
  decide +kernel


end PartitionDigits

namespace CoverPrime

-- Lucas certificate helpers adapted from @kimihiro64, with credit to @i-kacba.
-- https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a350132.R1.H1.R1.lean
-- https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a253176.R1.lean

private def modPower (a n m : ℕ) : ℕ :=
  Nat.binaryRec (motive := fun _ => ℕ) (1 % m)
    (fun b _ t => (if b then a * (t * t) else t * t) % m) n

private theorem cast_modPower (a n m : ℕ) :
    (modPower a n m : ZMod m) = (a : ZMod m) ^ n := by
  induction n using Nat.binaryRec with
  | zero => simp [modPower, ZMod.natCast_mod]
  | bit b n ih =>
    unfold modPower
    rw [Nat.binaryRec_eq b n (Or.inl (by
      change ((1 % m) * (1 % m)) % m = 1 % m
      simpa only [one_mul] using (Nat.mul_mod 1 1 m).symm))]
    change (((if b then a * (modPower a n m * modPower a n m)
      else modPower a n m * modPower a n m) % m : ℕ) : ZMod m) =
      (a : ZMod m) ^ (n.bit b)
    rw [ZMod.natCast_mod]
    cases b
    · simp [Nat.bit, two_mul, pow_add, ih]
    · simp [Nat.bit, pow_add, ih, mul_comm, pow_mul, pow_two]

private theorem modPower_lt (a n m : ℕ) (hm : 0 < m) : modPower a n m < m := by
  induction n using Nat.binaryRec with
  | zero => exact Nat.mod_lt _ hm
  | bit b n _ =>
    unfold modPower
    rw [Nat.binaryRec_eq b n (Or.inl (by
      change ((1 % m) * (1 % m)) % m = 1 % m
      simpa only [one_mul] using (Nat.mul_mod 1 1 m).symm))]
    exact Nat.mod_lt _ hm

private theorem mem_prime_factors {q : ℕ} (hq : q.Prime) (factors : List ℕ)
    (hf : ∀ d ∈ factors, Nat.Prime d) (h : q ∣ factors.prod) : q ∈ factors := by
  induction factors with
  | nil => exact (hq.not_dvd_one h).elim
  | cons d ds ih =>
    rcases hq.dvd_mul.mp (show q ∣ d * ds.prod from h) with hd | hd
    · exact List.mem_cons.mpr (Or.inl
        ((Nat.prime_dvd_prime_iff_eq hq (hf d (by simp))).mp hd))
    · exact List.mem_cons.mpr (Or.inr (ih (fun x hx => hf x (by simp [hx])) hd))

private theorem prime_from_factors (N a : ℕ) (factors : List ℕ) (hN : 1 < N)
    (hprod : factors.prod = N - 1) (hf : ∀ d ∈ factors, Nat.Prime d)
    (hfirst : modPower a (N - 1) N = 1)
    (hrest : ∀ d ∈ factors, modPower a ((N - 1) / d) N ≠ 1) : N.Prime := by
  apply lucas_primality N (a : ZMod N)
  · simpa only [hfirst, Nat.cast_one] using (cast_modPower a (N - 1) N).symm
  · intro q hq hd hpow
    have hmem := mem_prime_factors hq factors hf (hprod.symm ▸ hd)
    have hcast : (modPower a ((N - 1) / q) N : ZMod N) = (1 : ℕ) := by
      rw [cast_modPower, Nat.cast_one, hpow]
    have hcong := (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
    have hlt : modPower a ((N - 1) / q) N < N := modPower_lt a _ N (by omega)
    exact hrest q hmem (by
      simpa only [Nat.ModEq, Nat.mod_eq_of_lt hlt,
        Nat.mod_eq_of_lt hN] using hcong)

private theorem primePacked (N b : ℕ) (fs : List ℕ) (hN : 1<N)
    (hprod : fs.prod=N-1) (hprime : ∀ q ∈ fs, q.Prime)
    (hfirst : modPower b (N-1) N=1)
    (hrest : fs.all (fun q => decide (modPower b ((N-1)/q) N ≠ 1)) = true) : N.Prime := by
  apply prime_from_factors N b fs hN hprod hprime hfirst
  intro q hq
  exact of_decide_eq_true ((List.all_eq_true.mp hrest) q hq)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1400000 in
private theorem factor445219909 : Nat.Prime 445219909 := by
  apply primePacked 445219909 6 [2, 2, 3, 7, 47, 112771] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1400000 in
private theorem factor4452199091 : Nat.Prime 4452199091 := by
  apply primePacked 4452199091 2 [2, 5, 445219909] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact factor445219909
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1400000 in
private theorem factor52453913 : Nat.Prime 52453913 := by
  apply primePacked 52453913 3 [2, 2, 2, 7, 7, 133811] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1400000 in
private theorem factor104489153 : Nat.Prime 104489153 := by
  apply primePacked 104489153 3 [2, 2, 2, 2, 2, 2, 157, 10399] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1400000 in
private theorem factor71163550392719465977 : Nat.Prime 71163550392719465977 := by
  apply primePacked 71163550392719465977 10 [2, 2, 2, 3, 541, 52453913, 104489153] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact factor52453913
    · exact factor104489153
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1400000 in
theorem prime1297 : Nat.Prime 1398703012615213588677365804960180341 := by
  apply primePacked 1398703012615213588677365804960180341 6 [2, 2, 3, 5, 7, 23, 457, 4452199091, 71163550392719465977] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact factor4452199091
    · exact factor71163550392719465977
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1400000 in
private theorem factor3569539 : Nat.Prime 3569539 := by
  apply primePacked 3569539 3 [2, 3, 7, 37, 2297] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1400000 in
private theorem factor137507 : Nat.Prime 137507 := by
  apply primePacked 137507 2 [2, 197, 349] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1400000 in
private theorem factor86078275343 : Nat.Prime 86078275343 := by
  apply primePacked 86078275343 5 [2, 181, 281, 593, 1427] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1400000 in
private theorem factor174738898946291 : Nat.Prime 174738898946291 := by
  apply primePacked 174738898946291 2 [2, 5, 7, 29, 86078275343] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact factor86078275343
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1400000 in
private theorem factor95451915624414925786151647 : Nat.Prime 95451915624414925786151647 := by
  apply primePacked 95451915624414925786151647 5 [2, 3, 19, 34847, 137507, 174738898946291] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact factor137507
    · exact factor174738898946291
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1400000 in
private theorem factor676129 : Nat.Prime 676129 := by
  apply primePacked 676129 7 [2, 2, 2, 2, 2, 3, 7043] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1400000 in
private theorem factor527380621 : Nat.Prime 527380621 := by
  apply primePacked 527380621 7 [2, 2, 3, 5, 13, 676129] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact factor676129
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1400000 in
private theorem factor9397922666221 : Nat.Prime 9397922666221 := by
  apply primePacked 9397922666221 6 [2, 2, 3, 3, 3, 3, 5, 11, 527380621] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact factor527380621
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1400000 in
theorem prime2137 : Nat.Prime 204931453786129197483756438132982529754356479553 := by
  apply primePacked 204931453786129197483756438132982529754356479553 3 [2, 2, 2, 2, 2, 2, 3569539, 9397922666221, 95451915624414925786151647] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact factor3569539
    · exact factor9397922666221
    · exact factor95451915624414925786151647
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem factor4277762828604479 : Nat.Prime 4277762828604479 := by
  apply primePacked 4277762828604479 7 [2, 90011, 23762444749] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num [Nat.Prime]
    · norm_num [Nat.Prime]
    · norm_num [Nat.Prime]
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem factor461998385489283733 : Nat.Prime 461998385489283733 := by
  apply primePacked 461998385489283733 2 [2, 2, 3, 3, 3, 4277762828604479] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [Nat.Prime]
    · norm_num [Nat.Prime]
    · norm_num [Nat.Prime]
    · norm_num [Nat.Prime]
    · norm_num [Nat.Prime]
    · exact factor4277762828604479
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem factor4629286947707 : Nat.Prime 4629286947707 := by
  apply primePacked 4629286947707 2 [2, 364027, 6358439] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num [Nat.Prime]
    · norm_num [Nat.Prime]
    · norm_num [Nat.Prime]
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem factor3009036516009551 : Nat.Prime 3009036516009551 := by
  apply primePacked 3009036516009551 11 [2, 5, 5, 13, 4629286947707] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num [Nat.Prime]
    · norm_num [Nat.Prime]
    · norm_num [Nat.Prime]
    · norm_num [Nat.Prime]
    · exact factor4629286947707
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem factor2472267031757431717 : Nat.Prime 2472267031757431717 := by
  apply primePacked 2472267031757431717 19 [2, 2, 3, 23, 29, 107, 193, 337, 44383067] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [Nat.Prime]
    · norm_num [Nat.Prime]
    · norm_num [Nat.Prime]
    · norm_num [Nat.Prime]
    · norm_num [Nat.Prime]
    · norm_num [Nat.Prime]
    · norm_num [Nat.Prime]
    · norm_num [Nat.Prime]
    · norm_num [Nat.Prime]
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem factor42760186927785004488560386126987477117 : Nat.Prime 42760186927785004488560386126987477117 := by
  apply primePacked 42760186927785004488560386126987477117 2 [2, 2, 3, 479, 3009036516009551, 2472267031757431717] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [Nat.Prime]
    · norm_num [Nat.Prime]
    · norm_num [Nat.Prime]
    · norm_num [Nat.Prime]
    · exact factor3009036516009551
    · exact factor2472267031757431717
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem factor684162990844560071816966178031799633873 : Nat.Prime 684162990844560071816966178031799633873 := by
  apply primePacked 684162990844560071816966178031799633873 3 [2, 2, 2, 2, 42760186927785004488560386126987477117] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num [Nat.Prime]
    · norm_num [Nat.Prime]
    · norm_num [Nat.Prime]
    · norm_num [Nat.Prime]
    · exact factor42760186927785004488560386126987477117
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem factor8209955890134720861803594136381595606477 : Nat.Prime 8209955890134720861803594136381595606477 := by
  apply primePacked 8209955890134720861803594136381595606477 2 [2, 2, 3, 684162990844560071816966178031799633873] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num [Nat.Prime]
    · norm_num [Nat.Prime]
    · norm_num [Nat.Prime]
    · exact factor684162990844560071816966178031799633873
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem prime3169 : Nat.Prime 22757918197082858017617136646280039394687006502870793231847 := by
  apply primePacked 22757918197082858017617136646280039394687006502870793231847 17 [2, 3, 461998385489283733, 8209955890134720861803594136381595606477] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num [Nat.Prime]
    · norm_num [Nat.Prime]
    · exact factor461998385489283733
    · exact factor8209955890134720861803594136381595606477
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem factor372935626048496131 : Nat.Prime 372935626048496131 := by
  apply primePacked 372935626048496131 2 [2, 3, 5, 89, 1409, 1483, 66845237] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [Nat.Prime]
    · norm_num [Nat.Prime]
    · norm_num [Nat.Prime]
    · norm_num [Nat.Prime]
    · norm_num [Nat.Prime]
    · norm_num [Nat.Prime]
    · norm_num [Nat.Prime]
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem factor3729356260484961311 : Nat.Prime 3729356260484961311 := by
  apply primePacked 3729356260484961311 7 [2, 5, 372935626048496131] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num [Nat.Prime]
    · norm_num [Nat.Prime]
    · exact factor372935626048496131
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem factor40141760871613925219 : Nat.Prime 40141760871613925219 := by
  apply primePacked 40141760871613925219 2 [2, 53, 137, 257, 7417, 35171, 41231] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [Nat.Prime]
    · norm_num [Nat.Prime]
    · norm_num [Nat.Prime]
    · norm_num [Nat.Prime]
    · norm_num [Nat.Prime]
    · norm_num [Nat.Prime]
    · norm_num [Nat.Prime]
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem factor172420102636625860714666321 : Nat.Prime 172420102636625860714666321 := by
  apply primePacked 172420102636625860714666321 13 [2, 2, 2, 2, 3, 5, 11, 1627, 40141760871613925219] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [Nat.Prime]
    · norm_num [Nat.Prime]
    · norm_num [Nat.Prime]
    · norm_num [Nat.Prime]
    · norm_num [Nat.Prime]
    · norm_num [Nat.Prime]
    · norm_num [Nat.Prime]
    · norm_num [Nat.Prime]
    · exact factor40141760871613925219
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem factor31815212609807256341747830210298058277236512402724636409 : Nat.Prime 31815212609807256341747830210298058277236512402724636409 := by
  apply primePacked 31815212609807256341747830210298058277236512402724636409 7 [2, 2, 2, 3, 41, 113, 444979, 3729356260484961311, 172420102636625860714666321] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [Nat.Prime]
    · norm_num [Nat.Prime]
    · norm_num [Nat.Prime]
    · norm_num [Nat.Prime]
    · norm_num [Nat.Prime]
    · norm_num [Nat.Prime]
    · norm_num [Nat.Prime]
    · exact factor3729356260484961311
    · exact factor172420102636625860714666321
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem factor377525039566242669057321267884834613168178358742963026063747621 : Nat.Prime 377525039566242669057321267884834613168178358742963026063747621 := by
  apply primePacked 377525039566242669057321267884834613168178358742963026063747621 2 [2, 2, 5, 31, 19139, 31815212609807256341747830210298058277236512402724636409] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [Nat.Prime]
    · norm_num [Nat.Prime]
    · norm_num [Nat.Prime]
    · norm_num [Nat.Prime]
    · norm_num [Nat.Prime]
    · exact factor31815212609807256341747830210298058277236512402724636409
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem prime4663 : Nat.Prime 355796142699611121470833669016554460211447993864118624860056027833637947 := by
  apply primePacked 355796142699611121470833669016554460211447993864118624860056027833637947 2 [2, 3, 311, 505061, 377525039566242669057321267884834613168178358742963026063747621] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num [Nat.Prime]
    · norm_num [Nat.Prime]
    · norm_num [Nat.Prime]
    · norm_num [Nat.Prime]
    · exact factor377525039566242669057321267884834613168178358742963026063747621
  · decide +kernel
  · decide +kernel


end CoverPrime

namespace OMA.TotientCover

private def trial (n : ℕ) : ℕ → ℕ → Bool
  | 0, d => decide (n < d*d)
  | k+1, d => if n < d*d then true else (n % d != 0) && trial n k (d+1)

private theorem trial_sound {n k d : ℕ} (h : trial n k d = true) :
    ∀ m, d ≤ m → m ≤ n.sqrt → ¬ m ∣ n := by
  induction k generalizing d with
  | zero =>
    have ht : n.sqrt < d := Nat.sqrt_lt.mpr (by simpa [trial] using h)
    intro m hm hs; omega
  | succ k ih =>
    intro m hm hs
    by_cases hd : n < d*d
    · have := Nat.sqrt_lt.mpr hd
      omega
    · simp only [trial,if_neg hd,Bool.and_eq_true,bne_iff_ne] at h
      rcases eq_or_lt_of_le hm with rfl | hlt
      · exact fun hn => h.1 (Nat.mod_eq_zero_of_dvd hn)
      · exact ih h.2 _ hlt hs

private def test (n : ℕ) := decide (2 ≤ n) && trial n 40 2
private theorem prime_of_test {n : ℕ} (h : test n = true) : n.Prime := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at h
  exact Nat.prime_def_le_sqrt.mpr ⟨h.1,trial_sound h.2⟩

private def evalFactors : List ℕ → ℕ × ℕ
  | [] => (1,1)
  | p::ps =>
    let v := evalFactors ps
    (p*v.1, (if v.1 % p = 0 then p else p-1)*v.2)

private theorem eval_sound {ps : List ℕ} (h : ps.all test = true) :
    (evalFactors ps).1.totient = (evalFactors ps).2 := by
  induction ps with
  | nil => simp [evalFactors]
  | cons p ps ih =>
    simp only [List.all_cons,Bool.and_eq_true] at h
    have hp := prime_of_test h.1
    simp only [evalFactors]
    by_cases hd : (evalFactors ps).1 % p = 0
    · rw [if_pos hd,Nat.totient_mul_of_prime_of_dvd hp (Nat.dvd_of_mod_eq_zero hd),ih h.2]
    · rw [if_neg hd,Nat.totient_mul_of_prime_of_not_dvd hp (fun hdiv => hd (Nat.mod_eq_zero_of_dvd hdiv)),ih h.2]

private def indices : Finset ℕ := {1297, 2137, 3169, 4663}

private def Covered (n : ℕ) : Prop :=
  ∃ k : ℕ, 0 < k ∧ k + 3 ≤ n ∧
    k.totient + (n - k).totient / 2 + 1 ∈ indices

private abbrev Witness := List ℕ × List ℕ

private def check (n : ℕ) (w : Witness) : Bool :=
  let u := evalFactors w.1
  let v := evalFactors w.2
  decide (0 < u.1 ∧ u.1 + 3 ≤ n ∧ u.1 + v.1 = n) && w.1.all test && w.2.all test &&
    decide (u.2 + v.2 / 2 + 1 ∈ indices)

private theorem of_check {n : ℕ} {w : Witness} (h : check n w = true) : Covered n := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hlo, hhi, hs⟩, h₁⟩, h₂⟩, hg⟩ := h
  refine ⟨(evalFactors w.1).1, hlo, hhi, ?_⟩
  have hd : n - (evalFactors w.1).1 = (evalFactors w.2).1 := by omega
  rw [hd, eval_sound h₁, eval_sound h₂]
  exact hg

private def Segment (lo hi : ℕ) : Prop := ∀ n, lo ≤ n → n < hi → Covered n

private theorem fromTable (lo len : ℕ) (w : Array Witness)
    (ok : ∀ i : Fin len, check (lo+i.val) (w[i.val]?.getD ([],[])) = true) : Segment lo (lo+len) := by
  intro n hl hu
  have hi : n-lo < len := by omega
  have h := of_check (ok ⟨n-lo,hi⟩)
  simpa only [Fin.val_mk,Nat.add_sub_of_le hl] using h

private theorem join {a b c : ℕ} (hl : Segment a b) (hr : Segment b c) : Segment a c := by
  intro n hn hc
  by_cases h : n < b
  · exact hl _ hn h
  · exact hr _ (by omega) hc


private theorem good_index (p : ℕ) (hp : p ∈ indices) :
    p.Prime ∧ (OMA.S_oeis_a234567.P (p - 1)).Prime := by
  simp only [indices, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · refine ⟨by norm_num, ?_⟩
    change Nat.Prime (OMA.S_oeis_a234567.P 1296)
    rw [PartitionDigits.value1297]
    exact CoverPrime.prime1297
  · refine ⟨by norm_num, ?_⟩
    change Nat.Prime (OMA.S_oeis_a234567.P 2136)
    rw [PartitionDigits.value2137]
    exact CoverPrime.prime2137
  · refine ⟨by norm_num, ?_⟩
    change Nat.Prime (OMA.S_oeis_a234567.P 3168)
    rw [PartitionDigits.value3169]
    exact CoverPrime.prime3169
  · refine ⟨by norm_num, ?_⟩
    change Nat.Prime (OMA.S_oeis_a234567.P 4662)
    rw [PartitionDigits.value4663]
    exact CoverPrime.prime4663

private def w7001 : Array Witness := #[
  ([3, 3, 3, 13], [2, 5, 5, 7, 19]), ([2, 2, 2, 2, 2], [2, 5, 17, 41]), ([11, 13], [2, 2, 5, 7, 7, 7]), ([2, 17], [2, 5, 17, 41]),
  ([3, 7, 17], [2, 2, 2, 3, 277]), ([2, 3, 7, 13], [2, 2, 5, 17, 19]), ([2, 2, 2, 13], [3, 3, 13, 59]), ([3, 5, 7], [3, 3, 13, 59]),
  ([157], [2, 2, 3, 571]), ([2, 2, 2, 5], [2, 5, 17, 41]), ([3, 89], [2, 2, 2, 3, 281]), ([2, 2, 11, 13], [2, 2, 2, 5, 7, 23]),
  ([2, 2, 3, 3, 11], [13, 509]), ([2, 97], [2, 2, 5, 11, 31]), ([2, 2, 2, 2, 7], [3, 3, 13, 59]), ([2, 3, 3, 17], [2, 5, 11, 61]),
  ([2, 5, 23], [11, 617]), ([2, 2, 2, 2, 3], [2, 5, 17, 41]), ([5, 7, 7], [2, 3, 1129]), ([3, 19], [3, 11, 211]),
  ([163], [2, 3, 3, 3, 127]), ([2, 2, 2, 3, 13], [2, 5, 11, 61]), ([3, 109], [2, 2, 2, 3, 3, 3, 31]), ([2, 2, 109], [2, 2, 3, 3, 3, 61]),
  ([5, 109], [2, 2, 2, 2, 3, 3, 3, 3, 5]), ([3, 3, 7], [3, 11, 211]), ([7, 43], [2, 3, 19, 59]), ([2, 2, 2, 2, 13], [2, 2, 5, 11, 31]),
  ([3, 3, 37], [2, 2, 2, 3, 3, 3, 31]), ([2, 2, 3, 5], [2, 5, 17, 41]), ([17, 19], [2, 2, 3, 13, 43]), ([7, 79], [11, 19, 31]),
  ([2, 2, 2, 13], [13, 13, 41]), ([3, 5, 7], [13, 13, 41]), ([5, 5, 7], [2, 2, 5, 7, 7, 7]), ([2, 2, 97], [2, 2, 2, 3, 277]),
  ([2, 37], [3, 11, 211]), ([7, 23], [13, 23, 23]), ([2, 2, 19], [3, 11, 211]), ([271], [7, 967])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b7001 : Segment 7001 7041 := fromTable 7001 40 w7001 (by decide +kernel)

private def w7041 : Array Witness := #[
  ([2, 2, 2, 2, 7], [13, 13, 41]), ([7, 53], [7, 953]), ([2, 2, 5, 7], [3, 3, 13, 59]), ([2, 2, 2, 2, 2, 7], [2, 2, 5, 11, 31]),
  ([151], [2, 3, 3, 383]), ([2, 2, 3, 13], [2, 5, 13, 53]), ([2, 2, 2, 2, 3, 3], [3, 3, 13, 59]), ([2, 2, 7, 19], [2, 2, 3, 3, 181]),
  ([3, 7, 19], [2, 5, 5, 7, 19]), ([2, 5, 61], [2, 2, 2, 5, 7, 23]), ([13, 37], [2, 3, 3, 5, 73]), ([2, 2, 5, 31], [2, 2, 2, 2, 2, 3, 67]),
  ([3, 3, 29], [2, 2, 2, 3, 283]), ([157], [3, 11, 11, 19]), ([2, 193], [3, 3, 3, 13, 19]), ([2, 2, 7, 17], [2, 2, 5, 7, 47]),
  ([17], [2, 2, 2, 2, 2, 2, 2, 5, 11]), ([2, 2, 2, 3, 7], [2, 5, 13, 53]), ([2, 5, 13], [13, 13, 41]), ([193], [3, 3, 7, 109]),
  ([5, 137], [2, 2, 2, 797]), ([577], [5, 1297]), ([3, 7, 13], [2, 5, 7, 97]), ([2, 181], [2, 3, 1117]),
  ([3, 3, 3, 3, 3], [2, 3, 3, 379]), ([37], [3, 3, 11, 71]), ([2, 2, 3, 3, 3, 3], [11, 613]), ([3, 79], [3, 3, 3, 11, 23]),
  ([2, 2, 5, 7], [13, 13, 41]), ([2, 2, 3, 3, 5], [2, 5, 13, 53]), ([2, 2, 3, 3, 3], [3, 11, 211]), ([2, 2, 2, 2, 2], [2, 2, 2, 2, 2, 2, 2, 5, 11]),
  ([2, 2, 2, 2, 3, 3], [13, 13, 41]), ([2, 17], [2, 2, 2, 2, 2, 2, 2, 5, 11]), ([241], [2, 3, 17, 67]), ([2, 181], [2, 3, 3, 373]),
  ([2, 3, 19], [3, 11, 211]), ([3, 67], [13, 23, 23]), ([2, 3, 7, 11], [13, 509]), ([2, 2, 2, 5], [2, 2, 2, 2, 2, 2, 2, 5, 11])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b7041 : Segment 7041 7081 := fromTable 7041 40 w7041 (by decide +kernel)

private def w7081 : Array Witness := #[
  ([13, 31], [2, 3, 3, 7, 53]), ([271], [7, 7, 139]), ([2, 2, 3, 3, 5], [3, 3, 13, 59]), ([3, 3, 23], [13, 23, 23]),
  ([2, 2, 3, 13], [13, 13, 41]), ([3, 19], [3, 3, 11, 71]), ([2, 2, 139], [3, 7, 311]), ([2, 2, 2, 2, 3], [2, 2, 2, 2, 2, 2, 2, 5, 11]),
  ([2, 3, 3, 7], [3, 11, 211]), ([2, 13, 17], [2, 2, 2, 3, 277]), ([3, 7, 11], [2, 2, 5, 7, 7, 7]), ([3, 3, 7], [3, 3, 11, 71]),
  ([433], [2, 2, 3, 3, 5, 37]), ([2, 2, 2, 2, 19], [2, 5, 7, 97]), ([3, 7, 19], [2, 2, 2, 3, 3, 3, 31]), ([2, 2, 2, 2, 2, 2, 7], [2, 2, 2, 3, 277]),
  ([97], [2, 2, 2, 5, 5, 5, 7]), ([5, 7, 17], [7, 929]), ([409], [2, 3, 5, 223]), ([2, 2, 3, 5], [2, 2, 2, 2, 2, 2, 2, 5, 11]),
  ([3, 3, 3, 3, 3], [2, 3, 3, 3, 127]), ([2, 173], [2, 2, 3, 563]), ([2, 37], [3, 3, 11, 71]), ([223], [7, 983]),
  ([2, 2, 19], [3, 3, 11, 71]), ([379], [7, 31, 31]), ([3, 127], [2, 3, 19, 59]), ([157], [3, 7, 331]),
  ([2, 2, 3, 3, 5], [13, 13, 41]), ([2, 2, 5, 37], [2, 5, 7, 7, 13]), ([2, 13, 17], [3, 3, 3, 13, 19]), ([2, 2, 2, 2, 23], [2, 2, 2, 3, 281]),
  ([2, 3, 5, 7], [3, 3, 13, 59]), ([2, 13, 17], [2, 2, 2, 2, 3, 139]), ([5, 109], [2, 3, 3, 5, 73]), ([7, 103], [5, 1279]),
  ([2, 2, 2, 2, 2, 2, 7], [3, 3, 3, 13, 19]), ([2, 2, 2, 43], [2, 3, 1129]), ([7, 17], [2, 2, 2, 5, 5, 5, 7]), ([13, 13], [3, 7, 331])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b7081 : Segment 7081 7121 := fromTable 7081 40 w7081 (by decide +kernel)

private def w7121 : Array Witness := #[
  ([7, 41], [2, 3, 17, 67]), ([3, 5, 31], [3, 7, 317]), ([569], [2, 29, 113]), ([2, 2, 7, 17], [2, 2, 2, 3, 277]),
  ([3, 7, 17], [2, 2, 2, 2, 3, 3, 47]), ([7, 41], [7, 977]), ([7, 47], [2, 3, 11, 103]), ([2, 2, 2, 2, 2, 3, 3, 3], [2, 2, 2, 3, 3, 3, 29]),
  ([163], [2, 3, 3, 3, 3, 43]), ([409], [11, 13, 47]), ([3, 73], [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3]), ([2, 2, 2, 3, 13], [2, 2, 5, 11, 31]),
  ([5, 37], [2, 2, 3, 3, 193]), ([3, 79], [3, 11, 11, 19]), ([373], [2, 3, 7, 7, 23]), ([199], [7, 991]),
  ([2, 2, 3, 3, 3], [3, 3, 11, 71]), ([2, 2, 199], [2, 3, 7, 151]), ([2, 3, 5, 7], [13, 13, 41]), ([2, 2, 2, 2, 5, 7], [2, 2, 5, 7, 47]),
  ([7, 37], [2, 3, 31, 37]), ([3, 157], [7, 953]), ([2, 3, 19], [3, 3, 11, 71]), ([5, 61], [7, 977]),
  ([2, 2, 67], [13, 23, 23]), ([2, 11, 13], [2, 2, 5, 7, 7, 7]), ([2, 2, 79], [3, 3, 3, 11, 23]), ([2, 163], [2, 3, 3, 379]),
  ([3, 5, 5, 7], [2, 2, 2, 2, 2, 3, 3, 23]), ([2, 2, 13, 13], [2, 3, 13, 83]), ([5, 73], [2, 3, 3, 13, 29]), ([3, 3, 5, 11], [3, 7, 317]),
  ([127], [2, 3, 1171]), ([2, 2, 7, 13], [2, 5, 7, 97]), ([2, 3, 3, 7], [3, 3, 11, 71]), ([2, 2, 2, 41], [2, 2, 3, 569]),
  ([7, 97], [2, 41, 79]), ([3, 97], [3, 3, 7, 109]), ([5, 5, 13], [2, 3, 17, 67]), ([181], [7, 997])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b7121 : Segment 7121 7161 := fromTable 7121 40 w7121 (by decide +kernel)

private def w7161 : Array Witness := #[
  ([3, 5, 23], [2, 2, 2, 2, 2, 3, 71]), ([2, 3, 97], [2, 2, 5, 7, 47]), ([7, 23], [2, 3, 3, 389]), ([5, 5, 13], [7, 977]),
  ([13, 41], [2, 2, 2, 829]), ([2, 157], [2, 2, 3, 571]), ([97], [2, 5, 7, 101]), ([2, 2, 7, 11], [2, 2, 5, 7, 7, 7]),
  ([5, 37], [2, 2, 2, 3, 3, 97]), ([2, 5, 31], [2, 2, 5, 7, 7, 7]), ([7, 73], [2, 2, 3, 3, 5, 37]), ([2, 2, 89], [2, 2, 2, 2, 2, 3, 71]),
  ([461], [2, 2, 2, 839]), ([17, 19], [13, 17, 31]), ([2, 2, 7, 29], [3, 3, 7, 101]), ([2, 3, 103], [2, 3, 1093]),
  ([3, 7, 53], [2, 2, 2, 2, 379]), ([3, 13, 13], [7, 953]), ([3, 181], [2, 2, 3, 7, 79]), ([2, 2, 2, 2, 2, 11], [2, 2, 3, 569]),
  ([401], [2, 2, 3, 5, 113]), ([3, 5, 5, 7], [3, 7, 317]), ([241], [2, 3, 13, 89]), ([2, 163], [2, 3, 3, 3, 127]),
  ([3, 7, 13], [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3]), ([193], [3, 3, 3, 7, 37]), ([19, 23], [2, 3, 3, 3, 5, 5, 5]), ([11, 19], [7, 997]),
  ([7, 17], [2, 5, 7, 101]), ([2, 157], [2, 2, 3, 3, 191]), ([3, 7, 13], [2, 3, 1153]), ([2, 2, 79], [2, 2, 3, 3, 191]),
  ([5, 37], [2, 2, 2, 2, 2, 3, 73]), ([2, 97], [2, 2, 2, 5, 5, 5, 7]), ([3, 5, 13], [2, 2, 2, 5, 5, 5, 7]), ([7, 31], [7, 997]),
  ([3, 7, 13], [2, 2, 3, 577]), ([2, 7, 29], [2, 2, 2, 3, 283]), ([2, 7, 23], [13, 23, 23]), ([2, 2, 3, 3, 19], [2, 2, 3, 3, 181])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b7161 : Segment 7161 7201 := fromTable 7161 40 w7161 (by decide +kernel)

private def w7201 : Array Witness := #[
  ([127], [2, 3, 3, 3, 131]), ([2, 11, 17], [2, 2, 3, 569]), ([3, 67], [2, 3, 3, 389]), ([2, 2, 73], [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3]),
  ([5, 103], [2, 3, 5, 223]), ([2, 3, 3, 3, 13], [2, 2, 2, 3, 271]), ([19, 53], [2, 2, 2, 5, 5, 31]), ([2, 2, 2, 2, 13], [2, 2, 2, 5, 5, 5, 7]),
  ([3, 3, 23], [2, 3, 3, 389]), ([2, 2, 73], [2, 3, 1153]), ([2, 157], [3, 11, 11, 19]), ([2, 2, 3, 53], [2, 2, 2, 2, 3, 137]),
  ([7, 37], [2, 3, 19, 61]), ([13, 17], [3, 3, 3, 7, 37]), ([3, 3, 37], [2, 3, 31, 37]), ([2, 2, 73], [2, 2, 3, 577]),
  ([2, 2, 7, 23], [3, 7, 313]), ([3, 103], [3, 7, 7, 47]), ([5, 7, 11], [2, 3, 17, 67]), ([11, 13], [3, 7, 337]),
  ([3, 7, 13], [2, 2, 3, 3, 193]), ([2, 2, 2, 2, 19], [2, 3, 1153]), ([3, 3, 17], [2, 5, 7, 101]), ([2, 2, 2, 2, 2, 7], [2, 2, 2, 5, 5, 5, 7]),
  ([337], [2, 2, 2, 3, 7, 41]), ([2, 3, 61], [2, 2, 5, 7, 7, 7]), ([3, 73], [2, 2, 2, 2, 2, 3, 73]), ([2, 2, 2, 2, 19], [2, 2, 3, 577]),
  ([113], [2, 2, 3, 593]), ([2, 3, 97], [2, 2, 2, 3, 277]), ([11, 41], [2, 2, 3, 5, 113]), ([5, 31], [3, 7, 337]),
  ([3, 5, 19], [2, 2, 3, 3, 193]), ([2, 2, 3, 37], [2, 5, 7, 97]), ([11, 13], [2, 2, 3, 3, 197]), ([5, 103], [11, 13, 47]),
  ([3, 3, 89], [2, 2, 1609]), ([2, 7, 17], [2, 2, 2, 5, 5, 5, 7]), ([3, 3, 5, 7], [2, 2, 3, 577]), ([2, 2, 73], [2, 2, 3, 3, 193])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b7201 : Segment 7201 7241 := fromTable 7201 40 w7201 (by decide +kernel)

private def w7241 : Array Witness := #[
  ([13, 29], [2, 2, 2, 2, 3, 11, 13]), ([17, 19], [11, 17, 37]), ([11, 11], [2, 3, 1187]), ([2, 2, 2, 37], [2, 2, 3, 3, 193]),
  ([3, 3, 3, 17], [2, 3, 3, 13, 29]), ([2, 2, 2, 3, 19], [2, 5, 7, 97]), ([97], [2, 5, 5, 11, 13]), ([5, 37], [7, 1009]),
  ([3, 5, 79], [2, 2, 2, 2, 379]), ([5, 79], [3, 5, 457]), ([2, 3, 97], [3, 3, 3, 13, 19]), ([7, 23], [7, 1013]),
  ([257], [2, 2, 3, 11, 53]), ([449], [5, 1361]), ([109], [2, 3, 3, 397]), ([109], [7, 1021]),
  ([3, 7, 13], [2, 2, 2, 3, 3, 97]), ([3, 3, 31], [7, 997]), ([2, 2, 2, 2, 3, 19], [11, 577]), ([3, 61], [3, 7, 337]),
  ([5, 29], [2, 2, 3, 593]), ([11, 13], [3, 3, 7, 113]), ([3, 59], [2, 3, 1181]), ([2, 97], [2, 5, 7, 101]),
  ([113], [2, 2, 2, 2, 3, 149]), ([2, 3, 11, 13], [2, 2, 2, 3, 3, 89]), ([5, 5, 7], [2, 2, 3, 3, 197]), ([17, 19], [3, 5, 463]),
  ([7, 17], [2, 5, 5, 11, 13]), ([2, 2, 67], [2, 3, 3, 389]), ([3, 269], [2, 2, 2, 2, 2, 2, 101]), ([2, 3, 3, 31], [2, 3, 3, 373]),
  ([109], [2, 2, 3, 3, 199]), ([5, 31], [3, 3, 7, 113]), ([3, 61], [2, 2, 3, 3, 197]), ([2, 2, 73], [2, 2, 2, 3, 3, 97]),
  ([2, 2, 5, 31], [3, 7, 317]), ([2, 2, 2, 2, 13], [2, 5, 7, 101]), ([7, 19], [2, 3, 3, 397]), ([7, 19], [7, 1021])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b7241 : Segment 7241 7281 := fromTable 7241 40 w7241 (by decide +kernel)

private def w7281 : Array Witness := #[
  ([3, 7, 13], [2, 2, 2, 2, 2, 3, 73]), ([79], [3, 7, 7, 7, 7]), ([73], [2, 5, 7, 103]), ([3, 97], [3, 3, 3, 7, 37]),
  ([313], [2, 2, 3, 7, 83]), ([23, 73], [3, 3, 7, 89]), ([3, 5, 17], [2, 2, 2, 3, 293]), ([2, 2, 2, 2, 2, 2, 2, 2], [2, 2, 2, 3, 293]),
  ([101], [2, 2, 3, 599]), ([2, 2, 3, 43], [2, 3, 1129]), ([2, 3, 3, 23], [13, 23, 23]), ([3, 67], [7, 1013]),
  ([3, 5, 19], [2, 2, 2, 2, 2, 3, 73]), ([5, 5, 7], [3, 3, 7, 113]), ([3, 439], [2, 7, 7, 61]), ([79], [7, 1031]),
  ([7, 19], [2, 2, 3, 3, 199]), ([3, 3, 23], [7, 1013]), ([3, 3, 5, 7], [2, 2, 2, 3, 3, 97]), ([2, 2, 73], [2, 2, 2, 2, 2, 3, 73]),
  ([7, 13], [2, 5, 7, 103]), ([3, 61], [3, 3, 7, 113]), ([97], [2, 3, 1201]), ([73], [7, 1033]),
  ([5, 19], [2, 5, 7, 103]), ([2, 3, 3, 17], [2, 2, 2, 5, 5, 5, 7]), ([2, 5, 5, 13], [3, 7, 317]), ([3, 7, 11], [3, 7, 337]),
  ([97], [2, 2, 3, 601]), ([5, 73], [3, 5, 463]), ([3, 3, 41], [2, 3, 13, 89]), ([2, 2, 2, 2, 19], [2, 2, 2, 2, 2, 3, 73]),
  ([5, 5, 5], [2, 2, 3, 599]), ([409], [5, 1381]), ([97], [2, 3, 3, 401]), ([2, 241], [2, 3, 17, 67]),
  ([3, 53], [2, 3, 1193]), ([3, 3, 19], [7, 1021]), ([2, 2, 2, 103], [3, 5, 433]), ([397], [7, 23, 43])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b7281 : Segment 7281 7321 := fromTable 7281 40 w7281 (by decide +kernel)

private def w7321 : Array Witness := #[
  ([3, 37], [2, 5, 7, 103]), ([7, 13], [7, 1033]), ([3, 73], [2, 2, 2, 2, 2, 2, 3, 37]), ([2, 7, 23], [2, 3, 3, 389]),
  ([7, 17], [2, 3, 1201]), ([5, 19], [7, 1033]), ([3, 3, 13], [2, 5, 7, 103]), ([2, 127], [2, 3, 3, 3, 131]),
  ([3, 3, 5, 11], [2, 3, 17, 67]), ([2, 2, 5, 13], [2, 5, 7, 101]), ([7, 17], [2, 2, 3, 601]), ([3, 3, 53], [3, 5, 457]),
  ([3, 13, 23], [2, 2, 1609]), ([409], [5, 5, 277]), ([3, 3, 19], [2, 2, 3, 3, 199]), ([3, 3, 3, 7], [7, 1021]),
  ([7, 17], [2, 3, 3, 401]), ([2, 3, 5, 31], [2, 2, 2, 3, 3, 89]), ([2, 313], [7, 7, 137]), ([2, 2, 2, 31], [2, 2, 3, 3, 197]),
  ([2, 181], [7, 997]), ([3, 37], [7, 1033]), ([5, 61], [2, 3, 3, 17, 23]), ([2, 97], [2, 5, 5, 11, 13]),
  ([97], [2, 2, 2, 2, 3, 151]), ([2, 433], [2, 2, 2, 2, 3, 3, 3, 3, 5]), ([3, 199], [2, 3, 3, 3, 5, 5, 5]), ([61], [3, 7, 347]),
  ([1097], [2, 2, 3, 521]), ([3, 7, 11], [3, 3, 7, 113]), ([7, 73], [2, 2, 2, 3, 3, 5, 19]), ([2, 2, 2, 2, 2, 2, 5], [2, 2, 2, 3, 293]),
  ([3, 3, 3, 7], [2, 2, 3, 3, 199]), ([3, 3, 3, 3], [7, 1039]), ([2, 2, 73], [7, 1009]), ([2, 73], [2, 5, 7, 103]),
  ([2, 2, 5, 5, 7], [3, 7, 317]), ([2, 2, 37], [2, 5, 7, 103]), ([3, 3, 17], [2, 3, 1201]), ([2, 2, 2, 3, 3, 5], [2, 2, 2, 5, 5, 5, 7])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b7321 : Segment 7321 7361 := fromTable 7321 40 w7321 (by decide +kernel)

private def w7361 : Array Witness := #[
  ([2, 79], [3, 7, 7, 7, 7]), ([61], [7, 7, 149]), ([2, 2, 61], [3, 3, 7, 113]), ([7, 11], [3, 7, 347]),
  ([3, 3, 17], [2, 2, 3, 601]), ([3, 3, 3, 5], [7, 1033]), ([7, 17], [2, 2, 2, 2, 3, 151]), ([373], [5, 1399]),
  ([97], [2, 2, 2, 3, 3, 101]), ([2, 2, 53], [2, 3, 1193]), ([3, 3, 17], [2, 3, 3, 401]), ([2, 2, 5, 17], [2, 2, 2, 3, 293]),
  ([2, 11, 37], [7, 937]), ([2, 2, 2, 2, 2, 7], [2, 5, 5, 11, 13]), ([2, 79], [7, 1031]), ([19], [7, 1051]),
  ([2, 73], [7, 1033]), ([5, 7], [7, 1049]), ([2, 2, 37], [7, 1033]), ([3, 31], [3, 7, 347]),
  ([2, 2, 97], [3, 3, 3, 7, 37]), ([3, 13], [7, 1049]), ([2, 2, 2, 19], [7, 1033]), ([3, 3, 3], [7, 1051]),
  ([2, 2, 7, 11], [3, 7, 337]), ([3, 3, 11], [3, 7, 347]), ([7, 37], [2, 2, 2, 3, 3, 3, 3, 11]), ([3, 3, 5], [7, 1049]),
  ([3, 5, 19], [2, 2, 2, 2, 2, 2, 3, 37]), ([2, 101], [2, 2, 3, 599]), ([7, 17], [2, 2, 2, 3, 3, 101]), ([2, 7, 13], [2, 5, 7, 103]),
  ([5, 11, 11], [2, 2, 1697]), ([5, 13], [3, 7, 349]), ([2, 19], [7, 1051]), ([2, 2, 73], [2, 2, 2, 2, 2, 2, 3, 37]),
  ([2, 11, 19], [7, 997]), ([353], [5, 1409]), ([2, 2, 2, 7], [7, 1049]), ([3, 3, 11], [7, 7, 149])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b7361 : Segment 7361 7401 := fromTable 7361 40 w7361 (by decide +kernel)

private def w7401 : Array Witness := #[
  ([3, 3, 17], [2, 2, 2, 2, 3, 151]), ([2, 5, 31], [2, 2, 3, 3, 197]), ([3, 233], [2, 2, 2, 2, 419]), ([2, 3, 67], [2, 3, 3, 389]),
  ([2, 11, 13], [3, 3, 7, 113]), ([2, 97], [2, 2, 3, 601]), ([3, 43], [2, 3, 1213]), ([2, 2, 2, 2, 19], [2, 2, 2, 2, 2, 2, 3, 37]),
  ([2, 61], [3, 7, 347]), ([2, 2, 5, 13], [2, 5, 5, 11, 13]), ([2, 3, 3, 3], [7, 1051]), ([2, 97], [2, 3, 3, 401]),
  ([2, 5, 7], [7, 1049]), ([2, 2, 2, 2, 13], [2, 3, 1201]), ([2, 2, 2, 3, 3], [7, 1049]), ([2, 2, 2, 2, 2, 2, 2, 3], [2, 2, 2, 3, 293]),
  ([241], [2, 2, 2, 3, 13, 23]), ([19], [7, 7, 151]), ([3, 3, 5, 7], [2, 2, 2, 2, 2, 2, 3, 37]), ([2, 2, 2, 2, 13], [2, 2, 3, 601]),
  ([2, 3, 13], [7, 1049]), ([2, 3, 73], [2, 2, 2, 3, 3, 97]), ([2, 61], [7, 7, 149]), ([349], [5, 5, 283]),
  ([3, 41], [2, 3, 1217]), ([3, 3, 3], [7, 7, 151]), ([2, 2, 3, 7], [7, 1049]), ([2, 2, 3, 37], [2, 2, 2, 3, 3, 97]),
  ([73], [2, 2, 3, 613]), ([2, 2, 2, 2, 2, 7], [2, 3, 1201]), ([3, 7, 7], [2, 2, 3, 607]), ([2, 3, 37], [2, 5, 7, 103]),
  ([2, 3, 3, 5], [7, 1049]), ([3, 5, 7], [3, 7, 349]), ([73], [2, 3, 3, 409]), ([2, 2, 2, 2, 2, 7], [2, 2, 3, 601]),
  ([2, 19], [7, 7, 151]), ([2, 2, 3, 19], [2, 5, 7, 103]), ([3, 229], [2, 2, 2, 2, 2, 211]), ([2, 3, 59], [2, 3, 1181])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b7401 : Segment 7401 7441 := fromTable 7401 40 w7401 (by decide +kernel)

private def w7441 : Array Witness := #[
  ([73], [2, 2, 2, 3, 307]), ([2, 97], [2, 2, 2, 2, 3, 151]), ([3, 5, 13], [2, 2, 2, 2, 3, 151]), ([2, 3, 3, 13], [2, 5, 7, 103]),
  ([3, 3, 97], [2, 2, 31, 53]), ([2, 3, 73], [2, 2, 2, 2, 2, 3, 73]), ([7, 13], [2, 2, 3, 613]), ([5, 7], [3, 7, 353]),
  ([2, 2, 3, 31], [3, 7, 337]), ([2, 2, 43], [2, 3, 1213]), ([5, 19], [2, 2, 3, 613]), ([3, 13], [3, 7, 353]),
  ([2, 3, 3, 3], [7, 7, 151]), ([2, 109], [2, 2, 3, 3, 3, 67]), ([2, 7, 11], [7, 7, 149]), ([2, 2, 43], [2, 2, 3, 607]),
  ([5, 19], [2, 3, 3, 409]), ([3, 3, 5], [3, 7, 353]), ([7, 13], [2, 2, 2, 3, 307]), ([2, 3, 5, 13], [2, 5, 7, 101]),
  ([3, 3, 37], [2, 2, 2, 3, 3, 3, 3, 11]), ([2, 2, 3, 3, 7], [2, 5, 7, 103]), ([5, 19], [2, 2, 2, 3, 307]), ([2, 2, 3, 29], [2, 2, 3, 593]),
  ([2, 2, 13], [3, 7, 353]), ([2, 2, 41], [2, 3, 1217]), ([3, 37], [2, 2, 3, 613]), ([2, 2, 7, 13], [2, 2, 2, 2, 2, 2, 3, 37]),
  ([2, 2, 2, 7], [3, 7, 353]), ([2, 2, 3, 3, 3, 3], [2, 3, 3, 397]), ([73], [2, 3, 3, 3, 137]), ([2, 2, 2, 2, 2, 7], [2, 2, 2, 2, 3, 151]),
  ([3, 37], [2, 3, 3, 409]), ([2, 2, 7, 7], [2, 3, 1213]), ([3, 313], [2, 2, 2, 19, 43]), ([2, 3, 53], [2, 3, 1193]),
  ([3, 7, 53], [2, 2, 37, 43]), ([2, 2, 2, 2, 11], [2, 3, 1217]), ([3, 37], [2, 2, 2, 3, 307]), ([2, 2, 7, 7], [2, 2, 3, 607])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b7441 : Segment 7441 7481 := fromTable 7441 40 w7441 (by decide +kernel)

private def w7481 : Array Witness := #[
  ([5, 37], [2, 2, 2, 2, 2, 2, 2, 3, 19]), ([2, 3, 5, 19], [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3]), ([61], [2, 3, 1237]), ([2, 2, 5, 19], [2, 2, 2, 2, 2, 2, 3, 37]),
  ([5, 13], [2, 2, 5, 7, 53]), ([2, 7, 17], [2, 2, 2, 2, 3, 151]), ([2, 3, 31], [7, 7, 149]), ([293], [5, 1439]),
  ([61], [2, 2, 3, 619]), ([5, 67], [3, 3, 3, 5, 53]), ([2, 3, 13], [3, 7, 353]), ([2, 2, 2, 5, 7], [2, 2, 3, 601]),
  ([5, 19], [2, 3, 3, 3, 137]), ([2, 2, 2, 2, 2, 3, 3], [2, 3, 1201]), ([2, 2, 2, 2, 3, 3, 3], [7, 1009]), ([2, 2, 2, 2, 2, 7], [2, 2, 2, 3, 3, 101]),
  ([17], [2, 2, 2, 5, 11, 17]), ([193], [3, 5, 487]), ([7, 11], [2, 3, 1237]), ([2, 2, 2, 2, 2, 3, 3], [2, 2, 3, 601]),
  ([13, 19], [2, 3, 3, 13, 31]), ([2, 73], [2, 2, 3, 613]), ([2, 3, 3, 5], [3, 7, 353]), ([2, 2, 37], [2, 2, 3, 613]),
  ([7, 11], [2, 2, 3, 619]), ([2, 2, 2, 2, 2, 3, 3], [2, 3, 3, 401]), ([7, 13], [2, 2, 2, 3, 3, 103]), ([2, 73], [2, 3, 3, 409]),
  ([3, 37], [2, 3, 3, 3, 137]), ([2, 2, 37], [2, 3, 3, 409]), ([5, 19], [2, 2, 2, 3, 3, 103]), ([2, 2, 2, 2, 2], [2, 2, 2, 5, 11, 17]),
  ([7, 37], [2, 3, 3, 13, 31]), ([2, 17], [2, 2, 2, 5, 11, 17]), ([3, 31], [2, 3, 1237]), ([2, 2, 37], [2, 2, 2, 3, 307]),
  ([11, 37], [2, 3, 3, 5, 79]), ([2, 3, 3, 17], [2, 2, 3, 601]), ([2, 2, 2, 3, 19], [7, 1009]), ([2, 2, 2, 5], [2, 2, 2, 5, 11, 17])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b7481 : Segment 7481 7521 := fromTable 7481 40 w7481 (by decide +kernel)

private def w7521 : Array Witness := #[
  ([3, 31], [2, 2, 3, 619]), ([2, 2, 5, 11], [2, 3, 1217]), ([421], [2, 53, 67]), ([2, 2, 2, 13], [2, 2, 5, 7, 53]),
  ([5, 7], [2, 5, 7, 107]), ([13, 17], [3, 5, 487]), ([3, 3, 11], [2, 2, 3, 619]), ([2, 2, 2, 2, 3], [2, 2, 2, 5, 11, 17]),
  ([3, 13], [2, 5, 7, 107]), ([2, 2, 2, 3, 13], [2, 3, 3, 401]), ([2, 2, 3, 3, 13], [7, 1009]), ([2, 2, 2, 2, 7], [2, 2, 5, 7, 53]),
  ([3, 3, 13], [2, 2, 2, 3, 3, 103]), ([7, 37], [3, 5, 5, 97]), ([3, 3, 5], [2, 5, 7, 107]), ([2, 3, 43], [2, 3, 1213]),
  ([337], [2, 2, 2, 2, 2, 3, 3, 5, 5]), ([2, 7, 13], [2, 2, 3, 613]), ([2, 3, 5, 7], [3, 7, 349]), ([2, 2, 3, 5], [2, 2, 2, 5, 11, 17]),
  ([2, 2, 11, 19], [3, 3, 5, 149]), ([2, 2, 13], [2, 5, 7, 107]), ([2, 2, 5, 19], [13, 19, 29]), ([2, 61], [2, 3, 1237]),
  ([3, 3, 3, 13], [2, 3, 11, 109]), ([2, 2, 2, 7], [2, 5, 7, 107]), ([17, 19], [2, 2, 2, 3, 7, 43]), ([2, 3, 41], [2, 3, 1217]),
  ([2, 13, 29], [3, 3, 5, 151]), ([2, 61], [2, 2, 3, 619]), ([3, 29], [2, 2, 2, 3, 311]), ([2, 2, 31], [2, 2, 3, 619]),
  ([13, 17], [2, 2, 3, 13, 47]), ([2, 3, 3, 17], [2, 2, 2, 2, 3, 151]), ([19, 29], [2, 2, 17, 103]), ([13, 17], [3, 3, 5, 163]),
  ([5, 5, 5, 7], [2, 13, 257]), ([2, 5, 19], [2, 2, 2, 3, 307]), ([5, 13], [2, 3, 1249]), ([2, 5, 7], [2, 5, 7, 107])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b7521 : Segment 7521 7561 := fromTable 7521 40 w7521 (by decide +kernel)

private def w7561 : Array Witness := #[
  ([109], [2, 2, 3, 3, 3, 3, 23]), ([2, 2, 2, 3, 3], [2, 5, 7, 107]), ([3, 73], [2, 2, 2, 2, 3, 3, 3, 17]), ([2, 2, 2, 2, 3, 3], [2, 2, 5, 7, 53]),
  ([3, 5, 19], [2, 2, 2, 2, 5, 7, 13]), ([2, 2, 2, 3, 11], [2, 3, 1217]), ([2, 5, 23], [11, 23, 29]), ([2, 3, 13], [2, 5, 7, 107]),
  ([3, 7, 13], [2, 2, 2, 2, 2, 2, 2, 3, 19]), ([2, 2, 3, 5, 7], [2, 5, 5, 11, 13]), ([2, 2, 3, 61], [7, 977]), ([2, 2, 2, 3, 3, 3], [2, 2, 3, 613]),
  ([13, 19], [2, 3, 3, 11, 37]), ([2, 2, 3, 7], [2, 5, 7, 107]), ([11, 43], [2, 53, 67]), ([2, 7, 11], [2, 3, 1237]),
  ([5, 13], [2, 2, 2, 3, 313]), ([2, 2, 2, 3, 3, 3], [2, 3, 3, 409]), ([13, 47], [2, 2, 2, 13, 67]), ([2, 3, 3, 5], [2, 5, 7, 107]),
  ([3, 5, 19], [2, 2, 2, 2, 2, 2, 2, 3, 19]), ([2, 7, 11], [2, 2, 3, 619]), ([2, 17, 17], [3, 5, 467]), ([2, 2, 2, 3, 3, 3], [2, 2, 2, 3, 307]),
  ([43], [2, 3, 3, 419]), ([2, 7, 37], [2, 2, 3, 19, 31]), ([3, 3, 3, 3], [2, 3, 3, 3, 139]), ([2, 2, 2, 3, 7], [2, 2, 5, 7, 53]),
  ([5, 73], [2, 2, 2, 3, 7, 43]), ([2, 3, 37], [2, 2, 2, 3, 307]), ([7, 7], [2, 3, 3, 419]), ([13, 17], [3, 3, 3, 3, 7, 13]),
  ([3, 7, 19], [2, 3, 11, 109]), ([2, 2, 5, 23], [2, 3, 29, 41]), ([3, 3, 5, 7], [2, 2, 2, 2, 5, 7, 13]), ([2, 2, 2, 2, 2, 2, 3], [2, 2, 3, 617]),
  ([2, 7, 53], [3, 5, 457]), ([2, 2, 2, 13], [2, 3, 1249]), ([3, 5, 7], [2, 3, 1249]), ([2, 2, 3, 3, 5], [2, 2, 5, 7, 53])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b7561 : Segment 7561 7601 := fromTable 7561 40 w7561 (by decide +kernel)

private def w7601 : Array Witness := #[
  ([5, 13], [2, 2, 2, 2, 3, 157]), ([2, 3, 3, 13], [2, 2, 2, 3, 307]), ([2, 2, 3, 3, 3, 5], [7, 1009]), ([3, 163], [5, 1423]),
  ([317], [2, 2, 2, 911]), ([2, 2, 2, 2, 7], [2, 3, 1249]), ([13, 29], [2, 3, 5, 241]), ([2, 3, 31], [2, 3, 1237]),
  ([37], [2, 2, 3, 631]), ([2, 2, 2, 2, 23], [2, 3, 17, 71]), ([3, 3, 5, 7], [2, 2, 2, 2, 2, 2, 2, 3, 19]), ([2, 7, 41], [2, 3, 3, 17, 23]),
  ([2, 2, 3, 23], [11, 23, 29]), ([2, 3, 31], [2, 2, 3, 619]), ([37], [2, 3, 3, 421]), ([2, 2, 2, 13], [2, 2, 2, 3, 313]),
  ([3, 5, 7], [2, 2, 2, 3, 313]), ([2, 2, 151], [2, 3, 7, 167]), ([2, 2, 2, 3, 19], [13, 19, 29]), ([2, 3, 3, 11], [2, 3, 1237]),
  ([2, 613], [5, 1279]), ([3, 3, 53], [5, 1429]), ([3, 3, 19], [2, 2, 3, 3, 3, 3, 23]), ([2, 2, 2, 2, 7], [2, 2, 2, 3, 313]),
  ([11, 13], [2, 3, 29, 43]), ([2, 3, 3, 11], [2, 2, 3, 619]), ([1153], [2, 3, 13, 83]), ([2, 43], [2, 3, 3, 419]),
  ([3, 19], [2, 2, 3, 631]), ([2, 3, 5, 7], [2, 2, 5, 7, 53]), ([5, 37], [2, 3, 17, 73]), ([197], [5, 1487]),
  ([37], [2, 2, 3, 3, 211]), ([2, 2, 5, 7], [2, 3, 1249]), ([3, 19], [2, 3, 3, 421]), ([2, 2, 73], [2, 2, 2, 2, 3, 3, 3, 17]),
  ([5, 31], [2, 3, 29, 43]), ([2, 2, 2, 2, 3, 3], [2, 3, 1249]), ([5, 127], [2, 2, 17, 103]), ([2, 7, 7], [2, 3, 3, 419])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b7601 : Segment 7601 7641 := fromTable 7601 40 w7601 (by decide +kernel)

private def w7641 : Array Witness := #[
  ([3, 3, 7], [2, 3, 3, 421]), ([2, 5, 13], [2, 2, 2, 3, 313]), ([421], [2, 23, 157]), ([5, 13], [11, 13, 53]),
  ([2, 5, 79], [3, 5, 457]), ([2, 37], [2, 2, 3, 631]), ([3, 3, 61], [2, 3, 7, 13, 13]), ([2, 2, 19], [2, 2, 3, 631]),
  ([5, 13], [2, 2, 2, 2, 2, 3, 79]), ([2, 2, 3, 13], [2, 3, 1249]), ([2, 3, 3, 5, 19], [13, 457]), ([2, 37], [2, 3, 3, 421]),
  ([3, 19], [2, 2, 3, 3, 211]), ([2, 2, 19], [2, 3, 3, 421]), ([2, 2, 5, 43], [3, 3, 5, 151]), ([2, 2, 2, 2, 3, 3], [2, 2, 2, 3, 313]),
  ([5, 5, 7], [2, 3, 29, 43]), ([3, 3, 47], [5, 1447]), ([3, 17], [2, 2, 2, 3, 317]), ([2, 2, 7, 13], [2, 2, 2, 2, 2, 2, 2, 3, 19]),
  ([2, 2, 3, 79], [7, 7, 137]), ([2, 2, 2, 3, 7], [2, 3, 1249]), ([2, 13, 23], [3, 3, 5, 157]), ([5, 5, 19], [7, 13, 79]),
  ([3, 61], [2, 3, 29, 43]), ([2, 5, 13], [2, 2, 2, 2, 3, 157]), ([7, 67], [2, 59, 61]), ([2, 2, 3, 13], [2, 2, 2, 3, 313]),
  ([2, 2, 2, 2, 2, 37], [5, 1297]), ([2, 37], [2, 2, 3, 3, 211]), ([3, 163], [2, 3, 3, 3, 7, 19]), ([2, 2, 2, 2, 2, 2], [2, 2, 2, 3, 317]),
  ([5, 37], [2, 2, 2, 2, 2, 2, 3, 3, 13]), ([2, 2, 3, 3, 5], [2, 3, 1249]), ([19, 29], [2, 2, 13, 137]), ([2, 2, 17], [2, 2, 2, 3, 317]),
  ([3, 3, 3, 13], [2, 3, 3, 11, 37]), ([919], [3, 3, 751]), ([5, 83], [2, 2, 2, 2, 2, 227]), ([2, 2, 3, 3, 3], [2, 2, 3, 631])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b7641 : Segment 7641 7681 := fromTable 7641 40 w7641 (by decide +kernel)

private def w7681 : Array Witness := #[
  ([761], [2, 2, 2, 5, 173]), ([3, 3, 43], [5, 1459]), ([2, 2, 2, 13], [11, 13, 53]), ([3, 5, 7], [11, 13, 53]),
  ([3, 3, 61], [2, 2, 2, 2, 2, 223]), ([2, 2, 3, 3, 3], [2, 3, 3, 421]), ([5, 5], [2, 3, 1277]), ([2, 2, 2, 2, 5], [2, 2, 2, 3, 317]),
  ([3, 5, 7], [2, 2, 2, 2, 2, 3, 79]), ([2, 2, 109], [2, 3, 3, 13, 31]), ([2, 2, 2, 2, 7], [11, 13, 53]), ([2, 3, 19], [2, 3, 3, 421]),
  ([19], [2, 3, 1279]), ([409], [5, 31, 47]), ([3, 11], [2, 3, 1277]), ([2, 2, 2, 2, 7], [2, 2, 2, 2, 2, 3, 79]),
  ([5, 13], [2, 2, 2, 2, 3, 3, 53]), ([2, 3, 3, 7], [2, 2, 3, 631]), ([7, 53], [2, 2, 2, 2, 2, 229]), ([5, 37], [3, 3, 5, 167]),
  ([3, 3, 3], [2, 3, 1279]), ([2, 2, 5, 23], [2, 3, 17, 71]), ([3, 173], [2, 2, 2, 2, 449]), ([2, 2, 2, 2, 2, 3], [2, 2, 2, 3, 317]),
  ([37], [2, 2, 3, 3, 3, 71]), ([2, 2, 11], [2, 3, 1277]), ([3, 73], [2, 2, 2, 2, 2, 2, 3, 3, 13]), ([2, 2, 7, 13], [2, 2, 2, 2, 3, 3, 3, 17]),
  ([17], [2, 2, 3, 641]), ([2, 3, 17], [2, 2, 2, 3, 317]), ([2, 2, 109], [3, 5, 5, 97]), ([2, 19], [2, 3, 1279]),
  ([3, 7, 11], [2, 3, 29, 43]), ([2, 5, 13], [2, 2, 2, 2, 2, 3, 79]), ([2, 2, 2, 2, 2, 3, 3, 3], [13, 17, 31]), ([2, 2, 3, 3, 5], [2, 2, 2, 2, 3, 157]),
  ([241], [2, 2, 3, 7, 89]), ([2, 7, 19], [2, 2, 3, 3, 3, 3, 23]), ([2, 2, 5, 7], [11, 13, 53]), ([2, 2, 97], [2, 2, 3, 13, 47])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b7681 : Segment 7681 7721 := fromTable 7681 40 w7681 (by decide +kernel)

private def w7721 : Array Witness := #[
  ([2, 2, 89], [3, 5, 491]), ([2, 3, 3, 7], [2, 2, 3, 3, 211]), ([97], [2, 3, 31, 41]), ([2, 2, 2, 2, 2], [2, 2, 3, 641]),
  ([3, 19], [2, 2, 3, 3, 3, 71]), ([2, 17], [2, 2, 3, 641]), ([331], [2, 2, 43, 43]), ([2, 3, 3, 3], [2, 3, 1279]),
  ([13], [2, 2, 3, 643]), ([3, 73], [7, 29, 37]), ([3, 3, 7], [2, 2, 3, 3, 3, 71]), ([2, 2, 2, 5], [2, 2, 3, 641]),
  ([5, 37], [2, 2, 3, 17, 37]), ([3, 73], [3, 3, 5, 167]), ([2, 2, 3, 13], [11, 13, 53]), ([2, 2, 2, 13], [2, 2, 2, 2, 3, 3, 53]),
  ([3, 7], [2, 2, 3, 643]), ([2, 2, 73], [2, 3, 17, 73]), ([5, 7], [2, 2, 2, 3, 3, 107]), ([2, 2, 2, 2, 3], [2, 2, 3, 641]),
  ([2, 2, 61], [3, 3, 7, 7, 17]), ([2, 13], [2, 2, 3, 643]), ([3, 13], [2, 2, 2, 3, 3, 107]), ([2, 2, 7], [2, 2, 3, 643]),
  ([7, 17], [2, 3, 31, 41]), ([2, 3, 5, 7], [2, 2, 2, 2, 3, 157]), ([109], [2, 3, 19, 67]), ([2, 2, 2, 2, 2, 13], [2, 2, 3, 13, 47]),
  ([3, 5], [2, 3, 1289]), ([2, 2, 2, 2], [2, 3, 1289]), ([5, 37], [2, 3, 13, 97]), ([2, 2, 3, 3], [2, 2, 3, 643]),
  ([7], [2, 3, 1291]), ([2, 2, 5], [2, 3, 1289]), ([3, 3], [2, 3, 1291]), ([2, 2, 13], [2, 2, 2, 3, 3, 107]),
  ([13, 29], [2, 2, 3, 3, 5, 41]), ([2, 2, 2, 3], [2, 3, 1289]), ([2, 2, 3, 3, 5], [11, 13, 53]), ([2, 7], [2, 3, 1291])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b7721 : Segment 7721 7761 := fromTable 7721 40 w7721 (by decide +kernel)

private def w7761 : Array Witness := #[
  ([3, 7, 13], [2, 2, 2, 2, 2, 2, 3, 3, 13]), ([2, 5, 13], [2, 2, 2, 2, 3, 3, 53]), ([7, 41], [2, 2, 3, 7, 89]), ([2, 3, 3], [2, 3, 1291]),
  ([7], [2, 3, 3, 431]), ([2, 2, 2, 2, 2, 2, 2, 7], [2, 3, 5, 229]), ([3, 3], [2, 3, 3, 431]), ([3, 67], [7, 23, 47]),
  ([5], [2, 2, 3, 647]), ([3, 5, 19], [3, 5, 499]), ([7, 19], [2, 3, 19, 67]), ([2, 2, 2], [2, 2, 3, 647]),
  ([3, 5, 19], [2, 2, 2, 2, 2, 2, 3, 3, 13]), ([2, 5], [2, 2, 3, 647]), ([11, 29], [2, 2, 2, 2, 2, 233]), ([2, 2, 3], [2, 2, 3, 647]),
  ([2, 2, 7, 7], [3, 7, 19, 19]), ([1747], [37, 163]), ([3, 3, 17], [2, 3, 31, 41]), ([157], [3, 3, 7, 11, 11]),
  ([2, 2, 2, 37], [3, 5, 499]), ([2, 3, 13], [2, 2, 2, 3, 3, 107]), ([7, 37], [2, 2, 3, 3, 11, 19]), ([109], [5, 5, 307]),
  ([3, 73], [2, 3, 13, 97]), ([2, 2, 7, 19], [2, 3, 3, 13, 31]), ([5, 71], [2, 2, 2, 929]), ([2, 2, 3, 7], [2, 2, 2, 3, 3, 107]),
  ([2, 3, 5, 7], [11, 13, 53]), ([2, 2, 7, 11], [2, 3, 29, 43]), ([2, 2, 139], [5, 1447]), ([13, 13], [3, 3, 7, 11, 11]),
  ([2, 7, 37], [3, 5, 5, 97]), ([2, 3, 3, 5], [2, 2, 2, 3, 3, 107]), ([13, 23], [2, 2, 2, 937]), ([3, 5, 19], [7, 29, 37]),
  ([97], [2, 2, 5, 5, 7, 11]), ([1009], [3, 31, 73]), ([3, 157], [2, 2, 2, 2, 2, 229]), ([2, 2, 2, 3, 7], [2, 2, 2, 2, 3, 3, 53])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b7761 : Segment 7761 7801 := fromTable 7761 40 w7761 (by decide +kernel)

private def w7801 : Array Witness := #[
  ([2, 2, 2, 2, 2, 2, 2, 2], [3, 5, 503]), ([3, 7, 17], [5, 1489]), ([2, 2, 73], [7, 29, 37]), ([2, 2, 2, 151], [2, 2, 17, 97]),
  ([2, 2, 7, 11], [3, 3, 7, 7, 17]), ([3, 5, 43], [3, 7, 11, 31]), ([2, 2, 73], [3, 3, 5, 167]), ([7, 19], [5, 5, 307]),
  ([3, 3, 19], [2, 3, 19, 67]), ([2, 2, 7, 13], [2, 3, 17, 73]), ([2, 2, 2, 37], [3, 3, 5, 167]), ([2, 2, 3, 3, 5], [2, 2, 2, 2, 3, 3, 53]),
  ([2, 13, 17], [3, 3, 3, 3, 7, 13]), ([2, 2, 89], [2, 3, 11, 113]), ([2, 2, 2, 2, 19], [7, 29, 37]), ([2, 5, 37], [2, 3, 17, 73]),
  ([2, 2, 2, 2, 17], [3, 5, 503]), ([73], [5, 1549]), ([7, 17], [2, 2, 5, 5, 7, 11]), ([2, 97], [2, 3, 31, 41]),
  ([3, 5, 13], [2, 3, 31, 41]), ([97], [3, 5, 5, 103]), ([3, 149], [2, 2, 2, 2, 461]), ([2, 3, 5, 23], [2, 3, 29, 41]),
  ([2, 2, 5, 23], [3, 5, 491]), ([3, 3, 19], [5, 1531]), ([3, 3, 3, 7], [2, 3, 19, 67]), ([7, 29], [5, 5, 5, 61]),
  ([2, 197], [5, 1487]), ([3, 3, 5, 7], [3, 3, 5, 167]), ([5, 67], [2, 2, 2, 937]), ([2, 5, 5, 7], [2, 3, 29, 43]),
  ([281], [2, 2, 2, 2, 2, 2, 2, 59]), ([2, 2, 2, 2, 13], [2, 3, 31, 41]), ([2, 2, 67], [7, 23, 47]), ([7, 13], [5, 1549]),
  ([2, 3, 3, 3, 17], [11, 17, 37]), ([2, 19, 23], [2, 2, 1741]), ([2, 3, 43], [3, 7, 19, 19]), ([5, 19], [5, 1549])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b7801 : Segment 7801 7841 := fromTable 7801 40 w7801 (by decide +kernel)

private def w7841 : Array Witness := #[
  ([2, 173], [5, 1499]), ([2, 3, 5, 7], [2, 2, 2, 2, 3, 3, 53]), ([317], [2, 53, 71]), ([7, 17], [3, 5, 5, 103]),
  ([3, 3, 41], [2, 2, 3, 7, 89]), ([3, 3, 19], [5, 5, 307]), ([2, 2, 53], [3, 5, 509]), ([53], [5, 1559]),
  ([13, 19], [2, 3, 7, 181]), ([5, 17], [5, 1553]), ([3, 5, 19], [2, 3, 13, 97]), ([2, 2, 2, 2, 19], [2, 2, 3, 17, 37]),
  ([3, 3, 17], [2, 2, 5, 5, 7, 11]), ([2, 2, 3, 31], [2, 3, 29, 43]), ([2, 5, 37], [3, 5, 499]), ([3, 37], [5, 1549]),
  ([233], [2, 2, 2, 953]), ([73], [3, 3, 5, 173]), ([373], [2, 19, 197]), ([3, 79], [3, 3, 7, 11, 11]),
  ([7, 37], [2, 3, 7, 181]), ([3, 3, 13], [5, 1549]), ([3, 3, 5, 7], [2, 2, 3, 17, 37]), ([3, 3, 3, 7], [5, 5, 307]),
  ([2, 2, 2, 2, 2, 2, 5], [3, 5, 503]), ([2, 3, 5, 19], [2, 2, 2, 2, 2, 2, 2, 3, 19]), ([3, 3, 3, 17], [2, 2, 2, 2, 463]), ([2, 2, 5, 19], [2, 2, 2, 2, 2, 2, 3, 3, 13]),
  ([2, 2, 3, 31], [3, 3, 7, 7, 17]), ([5, 7, 7], [5, 5, 5, 61]), ([11, 29], [2, 2, 2, 2, 2, 2, 2, 59]), ([37], [5, 1567]),
  ([2, 109], [5, 1531]), ([2, 337], [2, 2, 2, 2, 2, 3, 3, 5, 5]), ([2, 3, 7, 7], [3, 7, 19, 19]), ([7, 13], [3, 3, 5, 173]),
  ([3, 17, 19], [2, 2, 11, 157]), ([3, 3, 17], [3, 5, 5, 103]), ([2, 2, 7, 13], [3, 3, 5, 167]), ([5, 19], [3, 3, 5, 173])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b7841 : Segment 7841 7881 := fromTable 7841 40 w7841 (by decide +kernel)

private def w7881 : Array Witness := #[
  ([233], [2, 2, 2, 2, 2, 239]), ([3, 3, 7, 11], [7, 13, 79]), ([3, 137], [2, 2, 2, 2, 467]), ([29], [5, 1571]),
  ([2, 2, 5, 17], [3, 5, 503]), ([2, 2, 5, 13], [2, 3, 31, 41]), ([2, 2, 43], [5, 1543]), ([193], [3, 3, 3, 3, 5, 19]),
  ([17], [2, 2, 2, 2, 2, 2, 3, 41]), ([5, 13], [5, 5, 313]), ([2, 73], [5, 1549]), ([3, 19], [5, 1567]),
  ([2, 2, 2, 2, 2, 2, 2], [5, 1553]), ([2, 97], [2, 2, 5, 5, 7, 11]), ([3, 5, 13], [2, 2, 5, 5, 7, 11]), ([3, 37], [3, 3, 5, 173]),
  ([2, 2, 2, 19], [5, 1549]), ([3, 3, 7], [5, 1567]), ([2, 3, 89], [3, 5, 491]), ([2, 2, 2, 2, 37], [2, 2, 3, 3, 7, 29]),
  ([2, 53], [5, 1559]), ([3, 29], [3, 5, 521]), ([7, 101], [2, 2, 7, 257]), ([2, 2, 2, 2, 2], [2, 2, 2, 2, 2, 2, 3, 41]),
  ([3, 11, 13], [2, 2, 3, 7, 89]), ([2, 17], [2, 2, 2, 2, 2, 2, 3, 41]), ([5, 71], [2, 2, 2, 2, 2, 2, 2, 59]), ([13], [5, 1579]),
  ([2, 37], [5, 1567]), ([3, 3, 7], [7, 19, 59]), ([2, 2, 19], [5, 1567]), ([2, 2, 2, 5], [2, 2, 2, 2, 2, 2, 3, 41]),
  ([2, 29], [5, 1571]), ([2, 2, 2, 2, 2, 3, 3], [2, 3, 31, 41]), ([317], [2, 29, 131]), ([3, 7], [5, 1579]),
  ([2, 2, 2, 2, 3, 3, 3], [3, 5, 499]), ([353], [5, 17, 89]), ([2, 97], [3, 5, 5, 103]), ([5], [5, 1583])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b7881 : Segment 7881 7921 := fromTable 7881 40 w7881 (by decide +kernel)

private def w7921 : Array Witness := #[
  ([2, 13], [5, 1579]), ([2, 317], [2, 2, 2, 911]), ([2, 2, 2], [5, 1583]), ([2, 2, 2, 2, 2, 7], [2, 2, 5, 5, 7, 11]),
  ([2, 5], [5, 1583]), ([2, 3, 73], [2, 2, 2, 2, 2, 2, 3, 3, 13]), ([2, 2, 3], [5, 1583]), ([2, 2, 5, 19], [2, 2, 3, 17, 37]),
  ([2, 2, 2, 13], [5, 5, 313]), ([3, 5, 7], [5, 5, 313]), ([2, 2, 3, 3], [5, 1579]), ([2, 2, 3, 5], [2, 2, 2, 2, 2, 2, 3, 41]),
  ([2, 2, 37], [3, 3, 5, 173]), ([2, 2, 11, 19], [2, 3, 7, 13, 13]), ([2, 5, 17], [5, 1553]), ([2, 5, 37], [2, 3, 13, 97]),
  ([2, 3, 7], [5, 1579]), ([2, 7, 17], [2, 2, 5, 5, 7, 11]), ([2, 2, 79], [3, 3, 7, 11, 11]), ([3, 5], [5, 5, 317]),
  ([2, 2, 2, 2], [5, 5, 317]), ([257], [5, 29, 53]), ([2, 2, 3, 3, 3], [5, 1567]), ([2, 2, 2, 3, 19], [2, 2, 2, 2, 2, 2, 3, 3, 13]),
  ([2, 2, 5], [5, 5, 317]), ([2, 2, 5, 19], [2, 3, 13, 97]), ([2, 2, 2, 2, 3, 3, 3], [3, 3, 5, 167]), ([2, 2, 2, 2, 2, 31], [2, 2, 37, 47]),
  ([2, 2, 2, 3], [5, 5, 317]), ([3, 5, 7], [3, 5, 523]), ([3, 241], [2, 2, 13, 139]), ([3, 7, 19], [7, 13, 83]),
  ([2, 3, 53], [3, 5, 509]), ([2, 313], [2, 2, 2, 2, 2, 229]), ([2, 3, 5], [5, 5, 317]), ([17, 23], [5, 17, 89]),
  ([2, 2, 2, 2, 7], [3, 5, 523]), ([3, 3, 3, 3, 5], [7, 13, 83]), ([13, 19], [2, 2, 2, 2, 2, 241]), ([2, 2, 5, 13], [2, 2, 5, 5, 7, 11])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b7921 : Segment 7921 7961 := fromTable 7921 40 w7921 (by decide +kernel)

private def w7961 : Array Witness := #[
  ([2, 3, 19], [7, 19, 59]), ([2, 2, 3, 3, 3, 3], [2, 3, 19, 67]), ([2, 7, 17], [3, 5, 5, 103]), ([2, 2, 2, 61], [2, 2, 3, 7, 89]),
  ([2, 2, 5, 7], [5, 5, 313]), ([2, 2, 7, 31], [2, 3, 7, 13, 13]), ([2, 7, 13], [3, 3, 5, 173]), ([2, 2, 2, 3, 3, 11], [2, 2, 2, 3, 13, 23]),
  ([2, 2, 2, 2, 3, 3], [5, 5, 313]), ([2, 5, 101], [2, 2, 2, 2, 3, 5, 29]), ([3, 73], [2, 2, 2, 3, 17, 19]), ([2, 2, 2, 2, 31], [2, 2, 3, 7, 89]),
  ([2, 3, 3, 7], [7, 19, 59]), ([2, 3, 3, 5, 7], [2, 2, 2, 2, 3, 3, 3, 17]), ([97], [2, 3, 13, 101]), ([2, 229], [2, 3, 7, 179]),
  ([17, 19], [2, 43, 89]), ([2, 2, 7, 31], [2, 3, 3, 5, 79]), ([2, 3, 3, 13], [5, 1549]), ([7, 29], [7, 11, 101]),
  ([2, 2, 3, 13], [5, 5, 313]), ([2, 13, 37], [2, 2, 3, 3, 3, 5, 13]), ([2, 2, 3, 3, 13], [3, 3, 5, 167]), ([449], [5, 11, 137]),
  ([2, 2, 5, 7], [3, 5, 523]), ([3, 97], [3, 3, 3, 3, 5, 19]), ([337], [2, 3, 3, 5, 5, 17]), ([2, 2, 2, 2, 2, 3, 3], [2, 2, 5, 5, 7, 11]),
  ([2, 2, 2, 2, 3, 3], [3, 5, 523]), ([2, 7, 61], [2, 2, 2, 2, 2, 223]), ([3, 3, 107], [2, 2, 7, 251]), ([5, 43], [7, 11, 101]),
  ([2, 2, 2, 3, 7], [5, 5, 313]), ([2, 281], [2, 2, 2, 929]), ([2, 2, 2, 2, 3, 13], [3, 3, 3, 3, 7, 13]), ([2, 409], [2, 37, 97]),
  ([7, 17], [2, 3, 13, 101]), ([2, 2, 2, 2, 3, 3, 3], [2, 3, 13, 97]), ([7, 19], [2, 3, 3, 19, 23]), ([2, 2, 2, 71], [2, 2, 2, 929])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b7961 : Segment 7961 8001 := fromTable 7961 40 w7961 (by decide +kernel)

private def w8001 : Array Witness := #[
  ([2, 2, 3, 13], [3, 5, 523]), ([2, 2, 2, 103], [2, 37, 97]), ([3, 113], [2, 2, 2, 2, 479]), ([13, 23], [5, 23, 67]),
  ([2, 2, 3, 3, 5], [5, 5, 313]), ([2, 3, 3, 17], [2, 2, 5, 5, 7, 11]), ([2, 3, 37], [3, 3, 5, 173]), ([2, 2, 2, 2, 43], [2, 2, 2, 3, 5, 61]),
  ([2, 3, 7, 7], [5, 1543]), ([2, 2, 3, 37], [2, 3, 13, 97]), ([3, 3, 3, 3, 3, 3], [2, 11, 331]), ([2, 2, 2, 3, 13], [2, 2, 5, 5, 7, 11]),
  ([2, 2, 2, 3, 7], [3, 5, 523]), ([2, 2, 2, 2, 7, 7], [2, 3, 5, 241]), ([2, 3, 3, 3, 5], [5, 1549]), ([2, 3, 3, 3, 7], [2, 3, 19, 67]),
  ([7, 47], [2, 2, 2, 31, 31]), ([2, 13, 19], [2, 2, 3, 3, 11, 19]), ([2, 3, 3, 13], [3, 3, 5, 173]), ([2, 2, 137], [2, 2, 2, 2, 467]),
  ([2, 2, 2, 2, 2, 2, 3, 3], [5, 1489]), ([5, 7, 7], [7, 11, 101]), ([3, 269], [2, 2, 2, 2, 11, 41]), ([2, 2, 2, 2, 23], [2, 2, 2, 3, 11, 29]),
  ([2, 2, 3, 3, 5], [3, 5, 523]), ([3, 3, 149], [5, 7, 191]), ([13, 29], [2, 3, 3, 5, 5, 17]), ([17, 29], [5, 11, 137]),
  ([2, 2, 3, 47], [5, 1493]), ([5, 13], [3, 3, 3, 5, 59]), ([3, 3, 17], [2, 3, 13, 101]), ([2, 2, 2, 67], [2, 2, 2, 937]),
  ([5, 61], [2, 2, 2, 2, 3, 7, 23]), ([2, 2, 3, 3, 13], [2, 3, 13, 97]), ([37], [2, 3, 31, 43]), ([2, 2, 2, 2, 3, 7], [2, 2, 5, 5, 7, 11]),
  ([3, 3, 19], [2, 3, 3, 19, 23]), ([3, 3, 29], [7, 11, 101]), ([3, 109], [2, 2, 2, 2, 2, 241]), ([109], [7, 11, 103])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b8001 : Segment 8001 8041 := fromTable 8001 40 w8001 (by decide +kernel)

private def w8041 : Array Witness := #[
  ([13, 37], [2, 2, 2, 3, 3, 3, 5, 7]), ([17], [3, 5, 5, 107]), ([2, 2, 2, 2, 2, 3, 7], [3, 3, 3, 3, 7, 13]), ([2, 2, 73], [2, 2, 2, 3, 17, 19]),
  ([3, 103], [2, 2, 2, 967]), ([2, 2, 3, 5, 7], [2, 3, 31, 41]), ([2, 13, 19], [7, 13, 83]), ([113], [3, 5, 23, 23]),
  ([3, 109], [2, 3, 3, 3, 11, 13]), ([2, 7, 41], [2, 2, 3, 7, 89]), ([5, 47], [2, 2, 2, 977]), ([3, 7, 17], [3, 3, 3, 3, 5, 19]),
  ([251], [2, 47, 83]), ([409], [5, 11, 139]), ([3, 19], [2, 3, 31, 43]), ([2, 2, 2, 2, 19], [2, 2, 2, 3, 17, 19]),
  ([2, 2, 2, 2, 2], [3, 5, 5, 107]), ([2, 3, 5, 19], [2, 2, 2, 2, 2, 2, 3, 3, 13]), ([2, 17], [3, 5, 5, 107]), ([11, 13], [3, 7, 13, 29]),
  ([3, 3, 7], [2, 3, 31, 43]), ([2, 137], [2, 2, 3, 11, 59]), ([17, 19], [2, 2, 3, 3, 5, 43]), ([7, 19], [7, 11, 103]),
  ([2, 2, 2, 5], [3, 5, 5, 107]), ([2, 337], [2, 2, 2, 2, 2, 3, 7, 11]), ([7, 37], [2, 2, 2, 2, 2, 2, 2, 61]), ([2, 2, 2, 2, 43], [2, 2, 3, 3, 5, 41]),
  ([2, 2, 2, 13], [3, 3, 3, 5, 59]), ([3, 5, 7], [3, 3, 3, 5, 59]), ([7, 37], [2, 2, 3, 3, 7, 31]), ([2, 37], [2, 3, 31, 43]),
  ([2, 2, 2, 2, 3], [3, 5, 5, 107]), ([2, 2, 19], [2, 3, 31, 43]), ([397], [2, 11, 349]), ([2, 3, 3, 5, 7], [2, 3, 17, 73]),
  ([2, 2, 2, 2, 7], [3, 3, 3, 5, 59]), ([2, 3, 241], [2, 2, 2, 829]), ([3, 3, 3, 17], [2, 2, 3, 5, 127]), ([5, 29], [3, 5, 23, 23])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b8041 : Segment 8041 8081 := fromTable 8041 40 w8041 (by decide +kernel)

private def w8081 : Array Witness := #[
  ([2, 193], [3, 3, 3, 3, 5, 19]), ([2, 2, 3, 3, 3, 7], [2, 3, 3, 11, 37]), ([3, 97], [2, 2, 2, 2, 487]), ([2, 109], [2, 3, 3, 19, 23]),
  ([2, 2, 3, 5], [3, 5, 5, 107]), ([2, 2, 2, 2, 13], [2, 3, 13, 101]), ([2, 2, 173], [3, 5, 17, 29]), ([3, 7, 23], [3, 3, 5, 13, 13]),
  ([5, 17], [2, 2, 3, 23, 29]), ([2, 3, 5, 13], [2, 2, 5, 5, 7, 11]), ([3, 3, 3, 3, 5], [2, 3, 3, 7, 61]), ([5, 5, 7], [3, 7, 13, 29]),
  ([2, 2, 3, 3, 23], [5, 1453]), ([2, 3, 7, 13], [2, 2, 3, 17, 37]), ([2, 5, 13], [3, 3, 3, 5, 59]), ([2, 2, 2, 59], [2, 2, 2, 953]),
  ([13, 13], [2, 2, 2, 991]), ([7, 89], [5, 5, 13, 23]), ([313], [2, 17, 229]), ([3, 61], [3, 7, 13, 29]),
  ([163], [2, 3, 3, 3, 3, 7, 7]), ([3, 3, 19], [7, 11, 103]), ([3, 3, 3, 17], [2, 2, 3, 7, 7, 13]), ([2, 2, 2, 2, 7, 7], [2, 2, 2, 3, 5, 61]),
  ([2, 2, 5, 7], [3, 3, 3, 5, 59]), ([2, 2, 3, 3, 3], [2, 3, 31, 43]), ([73], [2, 3, 13, 103]), ([2, 2, 2, 2, 53], [2, 2, 3, 5, 11, 11]),
  ([2, 2, 2, 2, 3, 3], [3, 3, 3, 5, 59]), ([2, 397], [2, 2, 31, 59]), ([3, 7, 19], [2, 2, 2, 2, 2, 241]), ([2, 3, 19], [2, 3, 31, 43]),
  ([5, 7, 11], [2, 2, 2, 2, 3, 7, 23]), ([2, 233], [2, 2, 2, 2, 2, 239]), ([2, 3, 5, 13], [3, 5, 5, 103]), ([2, 7, 17], [2, 3, 13, 101]),
  ([13, 17], [2, 2, 2, 3, 7, 47]), ([2, 3, 5, 19], [2, 2, 3, 17, 37]), ([3, 5, 43], [2, 37, 101]), ([3, 3, 3, 7], [7, 11, 103])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b8081 : Segment 8081 8121 := fromTable 8081 40 w8081 (by decide +kernel)

private def w8121 : Array Witness := #[
  ([2, 2, 3, 13], [3, 3, 3, 5, 59]), ([2, 5, 37], [2, 2, 2, 3, 17, 19]), ([5, 13], [2, 3, 17, 79]), ([2, 3, 3, 7], [2, 3, 31, 43]),
  ([7, 13], [2, 3, 13, 103]), ([2, 2, 149], [2, 3, 5, 251]), ([3, 3, 3, 3, 5], [2, 3, 3, 3, 11, 13]), ([2, 2, 2, 2, 29], [2, 2, 2, 2, 479]),
  ([5, 19], [2, 3, 13, 103]), ([2, 3, 5, 59], [2, 2, 2, 3, 5, 53]), ([37], [2, 3, 19, 71]), ([2, 2, 2, 2, 2, 2, 2], [2, 2, 3, 23, 29]),
  ([2, 2, 2, 3, 7], [3, 3, 3, 5, 59]), ([2, 2, 7, 19], [2, 3, 7, 181]), ([3, 109], [2, 2, 2, 2, 2, 2, 2, 61]), ([2, 3, 5, 19], [2, 3, 13, 97]),
  ([337], [2, 2, 2, 3, 5, 5, 13]), ([2, 2, 5, 13], [2, 3, 13, 101]), ([3, 109], [2, 2, 3, 3, 7, 31]), ([2, 2, 2, 17], [2, 2, 3, 23, 29]),
  ([5, 37], [2, 2, 3, 3, 13, 17]), ([3, 3, 5, 5], [3, 7, 13, 29]), ([13, 23], [2, 2, 37, 53]), ([7, 37], [5, 19, 83]),
  ([3, 37], [2, 3, 13, 103]), ([2, 2, 13, 13], [2, 3, 3, 5, 83]), ([229], [2, 37, 107]), ([3, 7, 11], [3, 7, 13, 29]),
  ([97], [2, 2, 3, 11, 61]), ([2, 3, 3, 71], [2, 2, 2, 859]), ([3, 19], [2, 3, 19, 71]), ([13, 19], [3, 5, 17, 31]),
  ([17, 19], [2, 3, 3, 3, 5, 29]), ([2, 2, 3, 3, 3, 3, 3], [2, 3, 3, 3, 7, 19]), ([11, 37], [2, 2, 13, 149]), ([3, 7, 31], [5, 19, 79]),
  ([3, 3, 7], [2, 3, 19, 71]), ([2, 2, 2, 5, 7], [2, 3, 13, 101]), ([3, 3, 3, 13], [2, 2, 2, 2, 2, 2, 2, 61]), ([5, 103], [5, 11, 139])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b8121 : Segment 8121 8161 := fromTable 8121 40 w8121 (by decide +kernel)

private def w8161 : Array Witness := #[
  ([5, 37], [2, 2, 2, 997]), ([2, 2, 2, 13], [2, 3, 17, 79]), ([3, 5, 7], [2, 3, 17, 79]), ([2, 2, 2, 2, 2, 5], [2, 2, 3, 23, 29]),
  ([3, 79], [2, 2, 2, 991]), ([2, 2, 2, 2, 2, 3, 3], [2, 3, 13, 101]), ([5, 5], [2, 3, 23, 59]), ([2, 37], [2, 3, 19, 71]),
  ([3, 3, 3, 5], [2, 3, 13, 103]), ([2, 2, 19], [2, 3, 19, 71]), ([7, 17], [2, 2, 3, 11, 61]), ([2, 2, 2, 3, 3, 3, 3], [2, 2, 3, 3, 11, 19]),
  ([3, 7, 29], [2, 2, 31, 61]), ([2, 5, 17], [2, 2, 3, 23, 29]), ([3, 11], [2, 3, 23, 59]), ([2, 2, 5, 5, 7], [2, 2, 3, 7, 89]),
  ([5, 13], [2, 2, 2, 2, 3, 13, 13]), ([2, 193], [2, 2, 2, 2, 487]), ([157], [2, 3, 7, 191]), ([2, 73], [2, 3, 13, 103]),
  ([3, 3, 3, 3, 3], [2, 3, 3, 3, 3, 7, 7]), ([2, 2, 37], [2, 3, 13, 103]), ([13, 19], [2, 2, 2, 2, 2, 2, 2, 2, 31]), ([2, 3, 3, 17], [2, 3, 13, 101]),
  ([937], [2, 2, 2, 2, 3, 151]), ([2, 2, 11], [2, 3, 23, 59]), ([3, 97], [2, 2, 2, 3, 7, 47]), ([2, 5, 13], [2, 3, 17, 79]),
  ([337], [2, 2, 13, 151]), ([2, 2, 2, 3, 13], [2, 3, 13, 101]), ([13, 13], [2, 3, 7, 191]), ([2, 5, 5], [2, 3, 23, 59]),
  ([3, 5], [2, 3, 29, 47]), ([2, 2, 2, 2], [2, 3, 29, 47]), ([3, 73], [2, 2, 2, 997]), ([2, 2, 2, 2, 2, 2, 3], [2, 2, 3, 23, 29]),
  ([2, 7, 19], [7, 11, 103]), ([2, 2, 5], [2, 3, 29, 47]), ([3, 3, 3, 17], [2, 2, 3, 3, 5, 43]), ([5, 163], [5, 7, 211])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b8161 : Segment 8161 8201 := fromTable 8161 40 w8161 (by decide +kernel)

private def w8201 : Array Witness := #[
  ([13, 19], [2, 41, 97]), ([2, 2, 2, 3], [2, 3, 29, 47]), ([3, 73], [2, 2, 2, 2, 499]), ([2, 7, 37], [2, 3, 3, 7, 61]),
  ([3, 3, 17], [2, 2, 3, 11, 61]), ([2, 13, 19], [2, 2, 2, 2, 2, 241]), ([257], [2, 3, 5, 5, 53]), ([2, 3, 5], [2, 3, 29, 47]),
  ([3, 5, 37], [2, 43, 89]), ([2, 173], [2, 2, 2, 983]), ([3, 7, 19], [2, 2, 3, 3, 7, 31]), ([3, 109], [5, 19, 83]),
  ([7, 37], [2, 41, 97]), ([2, 2, 3, 13], [2, 3, 17, 79]), ([97], [2, 3, 3, 11, 41]), ([2, 2, 2, 13], [2, 2, 2, 2, 3, 13, 13]),
  ([3, 5, 7], [2, 2, 2, 2, 3, 13, 13]), ([3, 3, 37], [5, 19, 83]), ([2, 3, 3, 37], [7, 13, 83]), ([2, 3, 3, 7], [2, 3, 19, 71]),
  ([3, 7, 23], [2, 53, 73]), ([2, 2, 229], [2, 13, 281]), ([5, 5, 19], [2, 2, 13, 149]), ([2, 2, 2, 2, 7], [2, 2, 2, 2, 3, 13, 13]),
  ([2, 5, 29], [3, 5, 23, 23]), ([2, 2, 2, 3, 7], [2, 3, 17, 79]), ([5, 31], [2, 2, 2, 1009]), ([3, 7, 13], [5, 37, 43]),
  ([3, 7, 13], [2, 2, 3, 3, 13, 17]), ([2, 7, 37], [2, 2, 2, 2, 2, 241]), ([13, 29], [2, 3, 7, 11, 17]), ([3, 109], [3, 5, 17, 31]),
  ([3, 7, 31], [2, 17, 223]), ([2, 13, 17], [2, 2, 2, 2, 487]), ([17, 19], [2, 2, 2, 23, 43]), ([3, 3, 3, 13], [5, 19, 83]),
  ([7, 17], [2, 3, 3, 11, 41]), ([2, 2, 3, 3, 5], [2, 3, 17, 79]), ([3, 3, 5, 13], [2, 43, 89]), ([3, 5, 19], [5, 37, 43])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b8201 : Segment 8201 8241 := fromTable 8201 40 w8201 (by decide +kernel)

private def w8241 : Array Witness := #[
  ([3, 5, 19], [2, 2, 3, 3, 13, 17]), ([2, 5, 13], [2, 2, 2, 2, 3, 13, 13]), ([7, 197], [2, 2, 2, 2, 3, 11, 13]), ([2, 2, 2, 2, 3, 5], [2, 2, 3, 23, 29]),
  ([347], [2, 11, 359]), ([5, 7], [3, 7, 17, 23]), ([5, 5, 7], [2, 2, 2, 1009]), ([2, 2, 73], [2, 2, 3, 3, 13, 17]),
  ([5, 29], [2, 2, 2, 1013]), ([3, 13], [3, 7, 17, 23]), ([241], [2, 3, 3, 5, 89]), ([2, 2, 5, 7], [2, 2, 2, 2, 3, 13, 13]),
  ([101], [2, 2, 2, 1019]), ([89], [5, 23, 71]), ([3, 61], [2, 2, 2, 1009]), ([3, 3, 5], [3, 7, 17, 23]),
  ([3, 7, 13], [2, 2, 2, 2, 499]), ([2, 2, 137], [2, 3, 5, 257]), ([193], [2, 37, 109]), ([2, 2, 2, 2, 13], [2, 2, 3, 11, 61]),
  ([3, 5, 19], [2, 2, 2, 997]), ([2, 2, 3, 19], [2, 3, 13, 103]), ([2, 2, 13], [3, 7, 17, 23]), ([2, 163], [2, 3, 3, 3, 3, 7, 7]),
  ([97], [2, 2, 2, 1021]), ([2, 13, 13], [2, 2, 2, 991]), ([2, 2, 2, 7], [3, 7, 17, 23]), ([2, 2, 3, 13], [2, 2, 2, 2, 3, 13, 13]),
  ([3, 5, 19], [2, 2, 2, 2, 499]), ([3, 3, 5, 7], [5, 37, 43]), ([11, 13], [2, 2, 2, 2, 2, 2, 127]), ([2, 2, 2, 37], [2, 2, 2, 997]),
  ([2, 3, 3, 19], [7, 11, 103]), ([2, 2, 2, 67], [2, 53, 73]), ([3, 199], [2, 11, 349]), ([2, 2, 2, 2, 2, 7], [2, 2, 3, 11, 61]),
  ([5, 5, 5], [2, 2, 2, 1019]), ([2, 7, 7, 13], [2, 2, 17, 103]), ([19, 53], [2, 2, 2, 3, 3, 101]), ([5, 13], [5, 31, 53])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b8241 : Segment 8241 8281 := fromTable 8241 40 w8241 (by decide +kernel)

private def w8281 : Array Witness := #[
  ([2, 5, 7], [3, 7, 17, 23]), ([2, 193], [2, 2, 2, 3, 7, 47]), ([2, 2, 2, 3, 3], [3, 7, 17, 23]), ([2, 2, 97], [2, 2, 2, 3, 7, 47]),
  ([5, 7, 13], [2, 3, 3, 3, 5, 29]), ([2, 2, 3, 3, 7], [2, 3, 13, 103]), ([7, 17], [2, 2, 2, 1021]), ([2, 2, 2, 2, 19], [2, 2, 2, 2, 499]),
  ([2, 3, 13], [3, 7, 17, 23]), ([2, 7, 17], [2, 2, 3, 11, 61]), ([5, 37], [2, 3, 7, 193]), ([2, 2, 3, 3, 5], [2, 2, 2, 2, 3, 13, 13]),
  ([3, 13, 13], [2, 17, 229]), ([2, 3, 137], [2, 2, 2, 2, 467]), ([2, 2, 3, 7], [3, 7, 17, 23]), ([2, 2, 2, 2, 2, 2, 2, 2, 3], [2, 2, 2, 941]),
  ([3, 3, 5, 5], [2, 2, 2, 1009]), ([2, 2, 3, 5, 7], [2, 3, 13, 101]), ([3, 3, 5, 7], [2, 2, 2, 2, 499]), ([2, 2, 11, 13], [2, 2, 2, 2, 3, 7, 23]),
  ([2, 3, 3, 5], [3, 7, 17, 23]), ([2, 13, 19], [2, 2, 2, 2, 2, 2, 2, 61]), ([7, 17], [2, 2, 2, 3, 11, 31]), ([2, 2, 2, 2, 2, 2, 2, 2], [2, 2, 2, 2, 503]),
  ([281], [2, 2, 2, 17, 59]), ([2, 137], [2, 2, 2, 2, 2, 251]), ([5, 23], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]), ([2, 2, 3, 71], [2, 2, 2, 2, 2, 233]),
  ([2, 3, 3, 3, 7], [7, 11, 103]), ([3, 3, 3, 3, 5], [3, 5, 17, 31]), ([3, 61], [2, 2, 2, 2, 2, 2, 127]), ([2, 97], [2, 3, 3, 11, 41]),
  ([89], [2, 2, 2, 2, 2, 257]), ([601], [3, 3, 857]), ([5, 61], [2, 3, 3, 5, 89]), ([2, 2, 61], [2, 2, 2, 1009]),
  ([13, 41], [2, 2, 2, 7, 139]), ([2, 13, 29], [2, 2, 31, 61]), ([2, 2, 2, 13], [5, 31, 53]), ([3, 5, 7], [5, 31, 53])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b8281 : Segment 8281 8321 := fromTable 8281 40 w8281 (by decide +kernel)

private def w8321 : Array Witness := #[
  ([3, 3, 17], [2, 2, 2, 1021]), ([2, 3, 5, 7], [2, 2, 2, 2, 3, 13, 13]), ([11, 31], [2, 13, 307]), ([2, 2, 2, 73], [2, 2, 3, 3, 5, 43]),
  ([3, 73], [2, 3, 7, 193]), ([2, 2, 2, 2, 13], [2, 3, 3, 11, 41]), ([2, 2, 2, 2, 7], [5, 31, 53]), ([7, 29], [5, 5, 5, 5, 13]),
  ([7, 137], [2, 5, 11, 67]), ([2, 113], [2, 2, 2, 1013]), ([157], [2, 61, 67]), ([2, 2, 2, 5, 7], [2, 2, 3, 11, 61]),
  ([5, 13], [2, 2, 3, 13, 53]), ([2, 2, 2, 3, 3, 3, 3], [2, 3, 3, 7, 61]), ([5, 5, 13], [2, 3, 3, 5, 89]), ([2, 2, 2, 29], [2, 2, 2, 1013]),
  ([73], [2, 2, 2, 1033]), ([2, 2, 79], [2, 3, 7, 191]), ([5, 23], [2, 2, 2, 2, 2, 257]), ([5, 43], [5, 5, 5, 5, 13]),
  ([13, 29], [2, 2, 11, 181]), ([97], [5, 17, 97]), ([13, 13], [2, 61, 67]), ([2, 2, 2, 2, 2, 2, 7], [2, 2, 2, 3, 7, 47]),
  ([2, 5, 13], [5, 31, 53]), ([3, 3, 3, 13], [3, 5, 13, 41]), ([13, 19], [2, 2, 3, 3, 3, 3, 5, 5]), ([2, 2, 7, 13], [2, 2, 2, 2, 499]),
  ([2, 2, 2, 23], [5, 23, 71]), ([2, 337], [2, 2, 19, 101]), ([7, 79], [2, 7, 557]), ([2, 223], [2, 59, 67]),
  ([3, 3, 5, 5], [2, 2, 2, 2, 2, 2, 127]), ([2, 101], [2, 2, 2, 1019]), ([7, 13], [2, 2, 2, 1033]), ([2, 2, 53], [2, 2, 2, 2, 509]),
  ([3, 97], [2, 37, 109]), ([2, 11, 13], [2, 2, 2, 1009]), ([5, 19], [2, 2, 2, 1033]), ([2, 2, 2, 37], [2, 2, 2, 2, 2, 2, 2, 3, 3, 7])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b8321 : Segment 8321 8361 := fromTable 8321 40 w8321 (by decide +kernel)

private def w8361 : Array Witness := #[
  ([229], [2, 2, 19, 107]), ([2, 97], [2, 2, 2, 1021]), ([3, 5, 13], [2, 2, 2, 1021]), ([7, 17], [5, 17, 97]),
  ([5, 5, 13], [2, 2, 2, 3, 5, 67]), ([2, 3, 109], [2, 2, 2, 2, 2, 241]), ([3, 73], [2, 2, 3, 7, 97]), ([2, 2, 2, 2, 19], [2, 2, 2, 2, 2, 2, 2, 3, 3, 7]),
  ([2, 457], [3, 5, 7, 71]), ([2, 89], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]), ([2, 2, 3, 13], [5, 31, 53]), ([2, 2, 2, 13], [2, 2, 3, 13, 53]),
  ([61], [2, 2, 2, 1039]), ([2, 257], [2, 2, 3, 5, 131]), ([3, 37], [2, 2, 2, 1033]), ([2, 2, 2, 23], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]),
  ([13, 19], [2, 3, 5, 271]), ([2, 97], [2, 2, 2, 3, 11, 31]), ([3, 5, 13], [2, 2, 2, 3, 11, 31]), ([2, 2, 2, 2, 7], [2, 2, 3, 13, 53]),
  ([17], [2, 2, 3, 17, 41]), ([2, 5, 31], [2, 2, 2, 1009]), ([2, 2, 2, 3, 7], [5, 31, 53]), ([11, 61], [3, 3, 857]),
  ([3, 13], [2, 3, 13, 107]), ([3, 3, 29], [5, 5, 5, 5, 13]), ([5, 31], [2, 2, 2, 3, 7, 7, 7]), ([2, 2, 2, 2, 3, 7], [2, 2, 3, 11, 61]),
  ([7, 11], [2, 2, 2, 1039]), ([2, 2, 109], [2, 41, 97]), ([3, 3, 5], [2, 3, 13, 107]), ([2, 2, 2, 2, 13], [2, 2, 2, 3, 11, 31]),
  ([3, 103], [2, 2, 43, 47]), ([2, 5, 29], [2, 2, 2, 1013]), ([2, 2, 3, 3, 5], [5, 31, 53]), ([2, 2, 2, 2, 2], [2, 2, 3, 17, 41]),
  ([7, 101], [2, 5, 769]), ([2, 17], [2, 2, 3, 17, 41]), ([3, 3, 3, 5], [2, 2, 2, 1033]), ([3, 3, 3, 3, 5], [3, 5, 13, 41])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b8361 : Segment 8361 8401 := fromTable 8361 40 w8361 (by decide +kernel)

private def w8401 : Array Witness := #[
  ([7, 13, 13], [2, 3, 3, 401]), ([2, 2, 2, 7], [2, 3, 13, 107]), ([2, 7, 37], [5, 19, 83]), ([2, 2, 2, 5], [2, 2, 3, 17, 41]),
  ([3, 31], [2, 2, 2, 1039]), ([2, 7, 17], [2, 2, 2, 1021]), ([5, 5, 7], [2, 2, 2, 3, 7, 7, 7]), ([2, 2, 5, 7], [2, 2, 3, 13, 53]),
  ([3, 113], [2, 3, 5, 269]), ([2, 73], [2, 2, 2, 1033]), ([3, 3, 11], [2, 2, 2, 1039]), ([2, 2, 2, 2, 3], [2, 2, 3, 17, 41]),
  ([179], [2, 23, 179]), ([2, 11, 13], [2, 2, 2, 2, 2, 2, 127]), ([3, 61], [2, 2, 2, 3, 7, 7, 7]), ([2, 5, 7], [2, 3, 13, 107]),
  ([11, 13], [2, 3, 7, 197]), ([2, 2, 2, 3, 3], [2, 3, 13, 107]), ([37], [2, 3, 11, 127]), ([5, 31], [3, 5, 19, 29]),
  ([3, 7, 13], [2, 2, 3, 7, 97]), ([2, 5, 23], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]), ([3, 29], [2, 2, 2, 2, 521]), ([2, 2, 3, 5], [2, 2, 3, 17, 41]),
  ([2, 3, 5, 7], [5, 31, 53]), ([2, 433], [2, 2, 2, 3, 3, 3, 5, 7]), ([3, 109], [2, 2, 3, 3, 3, 3, 5, 5]), ([2, 2, 5, 13], [2, 2, 2, 1021]),
  ([5, 31], [2, 3, 7, 197]), ([2, 2, 3, 7], [2, 3, 13, 107]), ([2, 2, 109], [3, 5, 13, 41]), ([2, 2, 2, 2, 2, 2, 2, 3], [2, 2, 2, 2, 503]),
  ([41], [2, 2, 2, 1049]), ([2, 61], [2, 2, 2, 1039]), ([3, 151], [2, 13, 307]), ([2, 3, 3, 5], [2, 3, 13, 107]),
  ([13, 23], [2, 13, 313]), ([2, 5, 31], [2, 2, 2, 2, 2, 2, 127]), ([3, 19], [2, 3, 11, 127]), ([5, 5, 7], [3, 5, 19, 29])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b8401 : Segment 8401 8441 := fromTable 8401 40 w8401 (by decide +kernel)

private def w8441 : Array Witness := #[
  ([13, 19], [2, 17, 241]), ([2, 3, 5, 13], [2, 2, 3, 11, 61]), ([2, 3, 11, 19], [7, 13, 79]), ([2, 2, 5, 13], [2, 2, 2, 3, 11, 31]),
  ([37], [2, 2, 2, 1051]), ([2, 7, 13], [2, 2, 2, 1033]), ([5, 11], [2, 2, 2, 1049]), ([2, 2, 3, 3, 5], [2, 2, 3, 13, 53]),
  ([5, 5, 7], [2, 3, 7, 197]), ([2, 2, 2, 2, 2, 2, 13], [2, 13, 293]), ([3, 3, 3, 13], [2, 2, 3, 3, 3, 3, 5, 5]), ([2, 2, 29], [2, 2, 2, 2, 521]),
  ([2, 2, 2, 2, 13], [5, 17, 97]), ([2, 5, 19], [2, 2, 2, 1033]), ([3, 3, 3, 29], [2, 2, 2, 7, 137]), ([2, 37], [2, 3, 11, 127]),
  ([41], [2, 2, 2, 2, 2, 263]), ([2, 2, 19], [2, 3, 11, 127]), ([2, 2, 2, 3, 3, 7], [5, 37, 43]), ([5, 53], [5, 11, 149]),
  ([13, 37], [2, 2, 3, 5, 7, 19]), ([2, 3, 53], [2, 2, 2, 2, 509]), ([3, 7, 11], [2, 2, 2, 3, 7, 7, 7]), ([2, 2, 2, 5, 7], [2, 2, 2, 3, 11, 31]),
  ([17], [2, 2, 2, 2, 2, 2, 2, 2, 3, 11]), ([2, 7, 11], [2, 2, 2, 1039]), ([3, 5, 5], [2, 2, 2, 1049]), ([2, 2, 3, 23], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]),
  ([2, 2, 2, 2, 2, 7], [5, 17, 97]), ([2, 2, 7, 13], [2, 3, 7, 193]), ([5, 11], [2, 2, 2, 2, 2, 263]), ([2, 2, 2, 13], [2, 2, 2, 2, 523]),
  ([3, 5, 7], [2, 2, 2, 2, 523]), ([2, 41], [2, 2, 2, 1049]), ([3, 5, 31], [2, 3, 3, 5, 89]), ([2, 2, 61], [2, 2, 2, 3, 7, 7, 7]),
  ([13, 13], [2, 2, 31, 67]), ([2, 3, 5, 7], [2, 2, 3, 13, 53]), ([113], [2, 47, 89]), ([2, 2, 2, 2, 2], [2, 2, 2, 2, 2, 2, 2, 2, 3, 11])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b8441 : Segment 8441 8481 := fromTable 8441 40 w8441 (by decide +kernel)

private def w8481 : Array Witness := #[
  ([3, 3, 3, 13], [2, 3, 5, 271]), ([2, 17], [2, 2, 2, 2, 2, 2, 2, 2, 3, 11]), ([109], [2, 53, 79]), ([2, 2, 19], [2, 2, 2, 1051]),
  ([107], [2, 59, 71]), ([2, 3, 37], [2, 2, 2, 1033]), ([409], [2, 7, 577]), ([2, 2, 2, 5], [2, 2, 2, 2, 2, 2, 2, 2, 3, 11]),
  ([2, 13, 19], [3, 5, 13, 41]), ([2, 2, 3, 3, 3], [2, 3, 11, 127]), ([3, 5, 5], [2, 2, 2, 2, 2, 263]), ([2, 2, 5, 5], [2, 2, 2, 1049]),
  ([457], [2, 2, 7, 7, 41]), ([2, 3, 61], [2, 2, 2, 2, 2, 2, 127]), ([13, 13], [2, 23, 181]), ([2, 2, 2, 2, 3], [2, 2, 2, 2, 2, 2, 2, 2, 3, 11]),
  ([5, 31], [2, 43, 97]), ([2, 41], [2, 2, 2, 2, 2, 263]), ([3, 3, 5, 5], [2, 3, 7, 197]), ([2, 2, 29], [2, 2, 2, 2, 2, 2, 131]),
  ([2, 3, 7, 13], [5, 37, 43]), ([2, 5, 11], [2, 2, 2, 1049]), ([193], [2, 3, 5, 277]), ([2, 2, 2, 11], [2, 2, 2, 2, 2, 263]),
  ([17], [2, 2, 2, 1061]), ([2, 2, 2, 2, 31], [2, 3, 3, 5, 89]), ([7, 19], [2, 53, 79]), ([2, 2, 3, 5], [2, 2, 2, 2, 2, 2, 2, 2, 3, 11]),
  ([2, 2, 61], [3, 5, 19, 29]), ([2, 3, 29], [2, 2, 2, 2, 521]), ([5, 29], [2, 47, 89]), ([2, 2, 2, 2, 3, 3], [2, 2, 2, 2, 523]),
  ([2, 2, 2, 31], [3, 5, 19, 29]), ([2, 2, 2, 2, 2, 2, 7], [2, 37, 109]), ([13, 23], [2, 2, 2, 13, 79]), ([2, 2, 5, 5], [2, 2, 2, 2, 2, 263]),
  ([13], [2, 2, 2, 1063]), ([2, 2, 61], [2, 3, 7, 197]), ([3, 313], [2, 2, 5, 379]), ([2, 2, 2, 2, 2], [2, 2, 2, 1061])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b8481 : Segment 8481 8521 := fromTable 8481 40 w8481 (by decide +kernel)

private def w8521 : Array Witness := #[
  ([241], [2, 2, 2, 3, 3, 5, 23]), ([2, 17], [2, 2, 2, 1061]), ([3, 479], [2, 3, 1181]), ([2, 2, 3, 11], [2, 2, 2, 1049]),
  ([3, 7], [2, 2, 2, 1063]), ([2, 5, 11], [2, 2, 2, 2, 2, 263]), ([3, 3, 37], [2, 17, 241]), ([2, 2, 2, 5], [2, 2, 2, 1061]),
  ([3, 3, 19], [2, 3, 7, 199]), ([2, 13], [2, 2, 2, 1063]), ([13, 17], [2, 3, 5, 277]), ([2, 2, 7], [2, 2, 2, 1063]),
  ([193], [2, 2, 3, 5, 139]), ([2, 3, 3, 7], [2, 2, 2, 1051]), ([7, 47], [2, 11, 373]), ([2, 2, 2, 2, 3], [2, 2, 2, 1061]),
  ([5, 5, 7], [2, 37, 113]), ([2, 2, 3, 5, 7], [2, 3, 3, 11, 41]), ([3, 7, 23], [2, 2, 2, 19, 53]), ([2, 2, 3, 3], [2, 2, 2, 1063]),
  ([2, 2, 2, 2, 7, 13], [5, 13, 109]), ([2, 3, 5, 5], [2, 2, 2, 1049]), ([97], [2, 41, 103]), ([2, 2, 2, 3, 3, 5], [2, 2, 2, 3, 11, 31]),
  ([3, 3, 19], [2, 53, 79]), ([2, 3, 7], [2, 2, 2, 1063]), ([3, 3, 3, 7], [2, 3, 7, 199]), ([2, 2, 3, 5], [2, 2, 2, 1061]),
  ([2, 337], [3, 3, 5, 5, 5, 7]), ([5, 7, 7], [5, 11, 151]), ([37], [2, 3, 3, 11, 43]), ([7, 89], [3, 3, 881]),
  ([2, 2, 2, 3, 3, 3, 3], [3, 5, 17, 31]), ([2, 3, 5, 19], [2, 2, 2, 2, 499]), ([7, 37], [2, 2, 2, 17, 61]), ([2, 137], [2, 41, 101]),
  ([2, 2, 2, 3, 13], [5, 17, 97]), ([2, 3, 29], [2, 2, 2, 2, 2, 2, 131]), ([2, 2, 2, 2, 19], [5, 13, 127]), ([5, 5, 7], [3, 5, 13, 43])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b8521 : Segment 8521 8561 := fromTable 8521 40 w8521 (by decide +kernel)

private def w8561 : Array Witness := #[
  ([13, 17], [2, 2, 3, 5, 139]), ([2, 2, 2, 3, 19], [2, 3, 7, 193]), ([3, 3, 3, 7], [2, 53, 79]), ([2, 2, 3, 3, 3, 7], [2, 2, 2, 2, 2, 2, 2, 61]),
  ([7, 17], [2, 41, 103]), ([2, 3, 5, 5], [2, 2, 2, 2, 2, 263]), ([3, 3, 5, 5], [2, 43, 97]), ([3, 61], [3, 5, 13, 43]),
  ([2, 2, 3, 3, 19], [5, 19, 83]), ([3, 3, 5, 7], [5, 13, 127]), ([3, 19], [2, 3, 3, 11, 43]), ([19, 37], [3, 43, 61]),
  ([3, 7, 11], [2, 43, 97]), ([2, 3, 5, 13], [2, 2, 2, 3, 11, 31]), ([7, 19], [2, 3, 3, 7, 67]), ([2, 109], [2, 3, 7, 199]),
  ([3, 3, 7], [2, 3, 3, 11, 43]), ([2, 3, 5, 7], [2, 2, 2, 2, 523]), ([7, 97], [2, 2, 5, 5, 79]), ([5, 13], [5, 13, 131]),
  ([97], [2, 2, 3, 7, 101]), ([2, 2, 7, 11], [2, 3, 7, 197]), ([3, 607], [2, 3, 7, 7, 23]), ([2, 5, 31], [2, 3, 7, 197]),
  ([5, 61], [2, 2, 2, 3, 3, 5, 23]), ([2, 2, 61], [2, 43, 97]), ([3, 3, 5, 5], [2, 37, 113]), ([2, 37], [2, 3, 3, 11, 43]),
  ([2, 2, 3, 3, 19], [3, 5, 17, 31]), ([2, 2, 19], [2, 3, 3, 11, 43]), ([97], [2, 31, 137]), ([2, 107], [2, 59, 71]),
  ([3, 7, 11], [2, 37, 113]), ([13, 23], [3, 5, 7, 79]), ([5, 5, 5, 7], [2, 2, 2, 5, 193]), ([13, 61], [3, 3, 3, 17, 17]),
  ([379], [2, 7, 587]), ([2, 2, 2, 29], [2, 47, 89]), ([3, 3, 17], [2, 41, 103]), ([7, 149], [3, 11, 229])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b8561 : Segment 8561 8601 := fromTable 8561 40 w8561 (by decide +kernel)

private def w8601 : Array Witness := #[
  ([3, 97], [2, 3, 5, 277]), ([2, 2, 2, 3, 3, 3, 3], [2, 41, 97]), ([7, 17], [2, 2, 3, 7, 101]), ([2, 2, 2, 2, 23], [2, 2, 29, 71]),
  ([5, 5, 13], [2, 2, 2, 3, 3, 5, 23]), ([2, 2, 61], [2, 37, 113]), ([2, 3, 3, 3, 13], [3, 5, 17, 31]), ([2, 3, 109], [2, 41, 97]),
  ([5, 29], [2, 2, 2, 2, 23, 23]), ([3, 3, 5, 5], [3, 5, 13, 43]), ([5, 7], [2, 2, 2, 2, 2, 2, 2, 67]), ([2, 2, 11, 13], [2, 2, 2, 3, 5, 67]),
  ([7, 17], [2, 31, 137]), ([2, 7, 41], [2, 2, 2, 3, 5, 67]), ([3, 13], [2, 2, 2, 2, 2, 2, 2, 67]), ([3, 7, 11], [3, 5, 13, 43]),
  ([13, 19], [2, 3, 3, 3, 5, 31]), ([2, 7, 37], [2, 2, 3, 3, 3, 3, 5, 5]), ([2, 2, 2, 13], [5, 13, 131]), ([3, 5, 7], [5, 13, 131]),
  ([3, 3, 5], [2, 2, 2, 2, 2, 2, 2, 67]), ([2, 2, 3, 3, 3], [2, 3, 3, 11, 43]), ([5, 31], [2, 2, 29, 73]), ([2, 7, 19], [2, 3, 7, 199]),
  ([2, 5, 37], [5, 13, 127]), ([2, 2, 2, 2, 5, 7], [2, 37, 109]), ([2, 2, 2, 2, 7], [5, 13, 131]), ([2, 2, 13], [2, 2, 2, 2, 2, 2, 2, 67]),
  ([2, 2, 61], [3, 5, 13, 43]), ([5, 67], [3, 5, 7, 79]), ([3, 3, 3, 7], [2, 3, 3, 7, 67]), ([2, 2, 2, 7], [2, 2, 2, 2, 2, 2, 2, 67]),
  ([2, 2, 2, 31], [3, 5, 13, 43]), ([409], [5, 5, 7, 47]), ([2, 2, 5, 19], [5, 13, 127]), ([2, 2, 2, 2, 7, 7], [2, 2, 13, 151]),
  ([3, 3, 17], [2, 2, 3, 7, 101]), ([439], [3, 3, 911]), ([3, 229], [2, 2, 2, 2, 7, 71]), ([2, 3, 3, 7], [2, 3, 3, 11, 43])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b8601 : Segment 8601 8641 := fromTable 8601 40 w8601 (by decide +kernel)

private def w8641 : Array Witness := #[
  ([3, 5, 13], [2, 41, 103]), ([2, 2, 79], [2, 23, 181]), ([5, 5, 7], [2, 2, 29, 73]), ([2, 2, 2, 53], [2, 2, 3, 5, 137]),
  ([2, 5, 13], [5, 13, 131]), ([2, 5, 7], [2, 2, 2, 2, 2, 2, 2, 67]), ([3, 3, 17], [2, 31, 137]), ([2, 2, 2, 3, 3], [2, 2, 2, 2, 2, 2, 2, 67]),
  ([3, 3, 37], [2, 2, 3, 3, 3, 7, 11]), ([2, 2, 7, 11], [2, 43, 97]), ([3, 61], [2, 2, 29, 73]), ([2, 5, 31], [2, 43, 97]),
  ([193], [2, 2, 3, 3, 5, 47]), ([2, 3, 13], [2, 2, 2, 2, 2, 2, 2, 67]), ([2, 2, 5, 7], [5, 13, 131]), ([2, 5, 29], [2, 47, 89]),
  ([3, 3, 7, 19], [2, 2, 5, 373]), ([2, 3, 3, 3, 17], [2, 2, 3, 3, 5, 43]), ([2, 2, 2, 2, 3, 3], [5, 13, 131]), ([2, 2, 3, 7], [2, 2, 2, 2, 2, 2, 2, 67]),
  ([2, 2, 3, 3, 11], [3, 5, 19, 29]), ([13, 19], [3, 3, 5, 11, 17]), ([17, 67], [2, 2, 3, 3, 11, 19]), ([2, 13, 13], [2, 23, 181]),
  ([5, 7, 11], [2, 2, 2, 3, 3, 5, 23]), ([2, 3, 3, 5], [2, 2, 2, 2, 2, 2, 2, 67]), ([3, 3, 3, 13], [2, 2, 3, 3, 3, 7, 11]), ([19, 53], [47, 163]),
  ([11, 13], [2, 3, 7, 7, 29]), ([2, 2, 2, 2, 2, 7], [2, 41, 103]), ([137], [2, 17, 251]), ([2, 5, 31], [2, 37, 113]),
  ([11, 53], [2, 5, 809]), ([7, 37], [3, 3, 5, 11, 17]), ([29, 31], [2, 2, 2, 2, 2, 3, 3, 3, 3, 3]), ([2, 3, 5, 19], [2, 3, 7, 193]),
  ([2, 2, 3, 7, 13], [5, 37, 41]), ([2, 97], [2, 2, 3, 7, 101]), ([5, 13], [2, 59, 73]), ([577], [3, 37, 73])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b8641 : Segment 8641 8681 := fromTable 8641 40 w8641 (by decide +kernel)

private def w8681 : Array Witness := #[
  ([5, 31], [2, 3, 7, 7, 29]), ([2, 2, 3, 3, 3, 3], [2, 3, 7, 199]), ([2, 2, 2, 3, 7], [5, 13, 131]), ([2, 7, 17], [2, 41, 103]),
  ([67], [2, 31, 139]), ([23, 43], [43, 179]), ([2, 2, 2, 2, 3, 3, 3], [5, 13, 127]), ([2, 97], [2, 31, 137]),
  ([3, 5, 13], [2, 31, 137]), ([2, 113], [2, 2, 2, 2, 23, 23]), ([7, 37], [2, 2, 2, 2, 17, 31]), ([2, 2, 2, 2, 13], [2, 2, 3, 7, 101]),
  ([7, 29], [2, 3, 5, 283]), ([2, 3, 7, 11], [2, 2, 2, 3, 7, 7, 7]), ([2, 2, 3, 3, 5], [5, 13, 131]), ([2, 2, 2, 29], [2, 2, 2, 2, 23, 23]),
  ([13, 17], [2, 2, 13, 163]), ([193], [3, 3, 3, 3, 3, 5, 7]), ([37], [2, 61, 71]), ([5, 13], [5, 11, 157]),
  ([5, 5, 7], [2, 3, 7, 7, 29]), ([2, 2, 2, 2, 13], [2, 31, 137]), ([3, 3, 37], [2, 3, 3, 3, 5, 31]), ([2, 2, 2, 2, 7, 7], [2, 2, 2, 2, 3, 3, 5, 11]),
  ([5, 43], [2, 3, 5, 283]), ([2, 2, 5, 13], [2, 41, 103]), ([3, 5, 31], [2, 13, 317]), ([2, 2, 2, 2, 2, 7], [2, 2, 3, 7, 101]),
  ([3, 61], [2, 3, 7, 7, 29]), ([2, 2, 5, 5, 7], [2, 3, 3, 5, 89]), ([2, 7, 29], [5, 11, 151]), ([2, 2, 61], [2, 2, 29, 73]),
  ([2, 2, 3, 7, 7], [5, 5, 5, 5, 13]), ([2, 2, 3, 29], [2, 47, 89]), ([3, 7, 19], [2, 2, 3, 3, 3, 7, 11]), ([2, 2, 2, 31], [2, 2, 29, 73]),
  ([13, 71], [2, 3, 3, 433]), ([2, 2, 2, 13], [2, 59, 73]), ([3, 19], [2, 61, 71]), ([2, 11, 43], [2, 13, 13, 23])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b8681 : Segment 8681 8721 := fromTable 8681 40 w8681 (by decide +kernel)

private def w8721 : Array Witness := #[
  ([3, 3, 3, 13], [2, 3, 3, 3, 5, 31]), ([2, 7, 17], [2, 2, 3, 7, 101]), ([37], [2, 43, 101]), ([2, 3, 3, 5, 5], [2, 3, 7, 197]),
  ([3, 3, 7], [2, 61, 71]), ([2, 2, 2, 2, 7], [2, 59, 73]), ([5, 17], [2, 29, 149]), ([7, 29], [5, 5, 11, 31]),
  ([103], [2, 19, 227]), ([2, 2, 2, 61], [2, 13, 317]), ([11, 13], [2, 2, 19, 113]), ([2, 7, 17], [2, 31, 137]),
  ([3, 457], [2, 3, 3, 409]), ([2, 2, 2, 2, 2, 3, 3], [2, 41, 103]), ([5, 7, 7], [2, 3, 5, 283]), ([2, 37], [2, 61, 71]),
  ([337], [2, 2, 2, 2, 3, 5, 5, 7]), ([2, 2, 19], [2, 61, 71]), ([2, 2, 2, 13], [5, 11, 157]), ([3, 5, 7], [5, 11, 157]),
  ([3, 3, 5, 5, 5], [2, 2, 2, 2, 2, 2, 7, 17]), ([3, 109], [3, 3, 5, 11, 17]), ([3, 19], [2, 43, 101]), ([2, 5, 13], [2, 59, 73]),
  ([3, 5, 31], [2, 2, 2, 3, 3, 5, 23]), ([2, 3, 3, 3, 3, 5], [2, 2, 2, 2, 2, 2, 2, 2, 31]), ([5, 19], [2, 2, 3, 7, 103]), ([3, 3, 37], [3, 3, 5, 11, 17]),
  ([3, 3, 7], [2, 43, 101]), ([2, 5, 53], [2, 2, 3, 5, 137]), ([3, 3, 5, 5], [2, 3, 7, 7, 29]), ([2, 67], [2, 31, 139]),
  ([5, 37], [2, 2, 2, 3, 3, 7, 17]), ([2, 2, 5, 7], [2, 59, 73]), ([197], [2, 11, 389]), ([2, 2, 2, 2, 2, 13], [2, 2, 3, 5, 139]),
  ([3, 7, 11], [2, 3, 7, 7, 29]), ([2, 2, 2, 2, 3, 3], [2, 59, 73]), ([5, 5, 7], [2, 2, 2, 29, 37]), ([2, 37], [2, 43, 101])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b8721 : Segment 8721 8761 := fromTable 8721 40 w8721 (by decide +kernel)

private def w8761 : Array Witness := #[
  ([113], [2, 2, 2, 23, 47]), ([2, 2, 19], [2, 43, 101]), ([3, 37], [2, 2, 3, 7, 103]), ([2, 2, 2, 5, 7], [2, 2, 3, 7, 101]),
  ([2, 5, 13], [5, 11, 157]), ([2, 2, 3, 3, 3, 3], [2, 3, 3, 7, 67]), ([3, 61], [2, 2, 2, 29, 37]), ([2, 2, 2, 61], [2, 2, 2, 3, 3, 5, 23]),
  ([3, 3, 13], [2, 2, 3, 7, 103]), ([2, 2, 3, 3, 3], [2, 61, 71]), ([3, 61], [2, 2, 19, 113]), ([2, 2, 2, 2, 2, 3, 3], [2, 2, 3, 7, 101]),
  ([811], [2, 3, 1327]), ([2, 2, 2, 31], [2, 3, 7, 7, 29]), ([2, 2, 5, 7], [5, 11, 157]), ([2, 3, 19], [2, 61, 71]),
  ([13, 29], [2, 2, 2, 2, 3, 5, 5, 7]), ([2, 2, 2, 17], [2, 29, 149]), ([3, 29], [2, 2, 41, 53]), ([2, 3, 7, 17], [2, 37, 109]),
  ([2, 2, 3, 3, 11], [3, 5, 13, 43]), ([2, 2, 2, 3, 7], [2, 59, 73]), ([13, 19], [2, 2, 2, 11, 97]), ([2, 3, 3, 19], [2, 3, 3, 7, 67]),
  ([811], [2, 3, 3, 443]), ([3, 3, 29], [5, 5, 11, 31]), ([3, 3, 3, 5], [2, 2, 3, 7, 103]), ([2, 3, 3, 7], [2, 61, 71]),
  ([3, 373], [2, 5, 13, 59]), ([2, 3, 3, 17], [2, 2, 3, 7, 101]), ([17], [2, 41, 107]), ([2, 3, 3, 5, 5], [2, 43, 97]),
  ([89], [2, 2, 2, 2, 2, 2, 2, 2, 2, 17]), ([2, 2, 3, 3, 3], [2, 43, 101]), ([37], [2, 29, 151]), ([3, 97], [3, 3, 3, 3, 3, 5, 7]),
  ([5, 13], [2, 2, 37, 59]), ([2, 73], [2, 2, 3, 7, 103]), ([13, 43], [2, 2, 2, 2, 5, 103]), ([2, 3, 19], [2, 43, 101])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b8761 : Segment 8761 8801 := fromTable 8761 40 w8761 (by decide +kernel)

private def w8801 : Array Witness := #[
  ([373], [2, 2, 7, 7, 43]), ([2, 2, 2, 2, 2, 5], [2, 29, 149]), ([5], [2, 53, 83]), ([2, 2, 2, 19], [2, 2, 3, 7, 103]),
  ([3, 5, 5, 7], [2, 2, 2, 3, 3, 5, 23]), ([2, 2, 2], [2, 53, 83]), ([409], [2, 13, 17, 19]), ([2, 5], [2, 53, 83]),
  ([3, 3, 5, 5], [2, 2, 2, 29, 37]), ([2, 2, 3], [2, 53, 83]), ([5, 5, 7], [2, 2, 17, 127]), ([2, 3, 3, 7], [2, 43, 101]),
  ([3, 3, 5, 5], [2, 2, 19, 113]), ([2, 2, 2, 5], [2, 41, 107]), ([3, 19], [2, 29, 151]), ([2, 2, 7, 17], [2, 2, 3, 5, 139]),
  ([3, 7, 17], [2, 2, 3, 3, 5, 47]), ([349], [3, 3, 941]), ([5, 23], [2, 2, 2, 2, 2, 2, 2, 2, 2, 17]), ([2, 2, 2, 2, 3, 7], [2, 2, 3, 7, 101]),
  ([3, 3, 7], [2, 29, 151]), ([2, 2, 2, 2, 3], [2, 41, 107]), ([13, 41], [2, 5, 829]), ([2, 3, 5, 7], [2, 59, 73]),
  ([5, 37], [2, 2, 2, 2, 2, 2, 3, 3, 3, 5]), ([3, 13, 23], [3, 3, 881]), ([89], [2, 17, 257]), ([2, 2, 61], [2, 2, 2, 29, 37]),
  ([2, 2, 2, 163], [5, 5, 7, 43]), ([2, 2, 2, 2, 3, 7], [2, 31, 137]), ([3, 43], [2, 19, 229]), ([2, 37], [2, 29, 151]),
  ([47], [2, 23, 191]), ([2, 2, 3, 5], [2, 41, 107]), ([7, 29], [2, 2, 2, 13, 83]), ([2, 2, 2, 13], [2, 2, 37, 59]),
  ([3, 5, 7], [2, 2, 37, 59]), ([857], [23, 347]), ([3, 7, 59], [2, 2, 2, 2, 5, 5, 19]), ([2, 2, 3, 31], [2, 2, 29, 73])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b8801 : Segment 8801 8841 := fromTable 8801 40 w8801 (by decide +kernel)

private def w8841 : Array Witness := #[
  ([37], [2, 2, 31, 71]), ([2, 5, 19], [2, 2, 3, 7, 103]), ([3, 79], [2, 13, 331]), ([2, 2, 2, 2, 7], [2, 2, 37, 59]),
  ([2, 3, 5, 7], [5, 11, 157]), ([2, 2, 3, 17], [2, 29, 149]), ([5, 43], [2, 2, 2, 13, 83]), ([2, 2, 97], [2, 2, 3, 3, 5, 47]),
  ([3, 7, 7], [2, 19, 229]), ([3, 3, 109], [3, 43, 61]), ([2, 2, 109], [3, 3, 5, 11, 17]), ([2, 2, 11, 13], [2, 2, 2, 3, 3, 5, 23]),
  ([5, 23], [2, 17, 257]), ([331], [3, 3, 947]), ([3, 109], [2, 2, 2, 2, 13, 41]), ([2, 2, 3, 53], [2, 2, 3, 5, 137]),
  ([5, 5, 43], [2, 3, 1297]), ([11, 37], [3, 3, 3, 313]), ([3, 73], [2, 2, 2, 2, 2, 2, 3, 3, 3, 5]), ([2, 2, 73], [2, 2, 2, 3, 3, 7, 17]),
  ([3, 19], [2, 2, 31, 71]), ([2, 5, 13], [2, 2, 37, 59]), ([3, 109], [2, 2, 2, 11, 97]), ([2, 2, 2, 37], [2, 2, 2, 3, 3, 7, 17]),
  ([3, 3, 19], [2, 3, 3, 3, 7, 23]), ([2, 2, 3, 3, 3], [2, 29, 151]), ([3, 3, 7], [2, 2, 31, 71]), ([2, 2, 2, 3, 3, 3], [2, 2, 3, 7, 103]),
  ([5, 37], [2, 2, 13, 167]), ([2, 11, 13], [2, 2, 2, 29, 37]), ([3, 7, 79], [2, 2, 3, 601]), ([2, 3, 19], [2, 29, 151]),
  ([1489], [2, 2, 2, 13, 71]), ([2, 2, 43], [2, 19, 229]), ([5, 127], [2, 2, 2, 2, 5, 103]), ([2, 2, 2, 2, 3, 3], [2, 2, 37, 59]),
  ([5, 7, 7], [2, 2, 2, 13, 83]), ([2, 37], [2, 2, 31, 71]), ([3, 3, 3, 13], [2, 2, 2, 2, 13, 41]), ([2, 2, 19], [2, 2, 31, 71])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b8841 : Segment 8841 8881 := fromTable 8841 40 w8841 (by decide +kernel)

private def w8881 : Array Witness := #[
  ([2, 433], [5, 7, 229]), ([2, 89], [2, 2, 2, 2, 2, 2, 2, 2, 2, 17]), ([3, 3, 3, 7], [2, 3, 3, 3, 7, 23]), ([2, 3, 3, 7], [2, 29, 151]),
  ([2, 3, 3, 5, 7], [5, 13, 127]), ([2, 3, 3, 13], [2, 2, 3, 7, 103]), ([3, 3, 3, 13], [2, 2, 2, 11, 97]), ([2, 2, 3, 13], [2, 2, 37, 59]),
  ([3, 439], [2, 2, 3, 631]), ([313], [3, 3, 953]), ([157], [2, 11, 397]), ([2, 2, 7, 11], [2, 2, 2, 29, 37]),
  ([3, 3, 29], [2, 2, 2, 13, 83]), ([2, 5, 31], [2, 2, 2, 29, 37]), ([3, 439], [2, 3, 3, 421]), ([2, 2, 7, 11], [2, 2, 19, 113]),
  ([109], [2, 2, 13, 13, 13]), ([2, 2, 7, 7], [2, 19, 229]), ([37], [2, 3, 7, 211]), ([2, 2, 2, 3, 7], [2, 2, 37, 59]),
  ([3, 3, 3, 13], [2, 3, 3, 5, 5, 19]), ([2, 13, 17], [2, 2, 3, 3, 5, 47]), ([13, 13], [2, 11, 397]), ([2, 2, 3, 3, 7], [2, 2, 3, 7, 103]),
  ([11, 13], [2, 13, 337]), ([5, 163], [3, 3, 29, 31]), ([11, 47], [2, 5, 839]), ([2, 2, 2, 2, 2, 2, 7], [2, 2, 3, 3, 5, 47]),
  ([2, 13, 19], [3, 3, 5, 11, 17]), ([2, 3, 3, 3, 3, 5], [2, 2, 3, 3, 3, 3, 5, 5]), ([3, 3, 3, 5, 7], [2, 7, 569]), ([2, 2, 3, 3, 3], [2, 2, 31, 71]),
  ([5, 7], [2, 23, 193]), ([2, 2, 3, 5, 7], [2, 31, 137]), ([5, 37], [2, 3, 3, 5, 97]), ([2, 89], [2, 17, 257]),
  ([3, 13], [2, 23, 193]), ([2, 3, 19], [2, 2, 31, 71]), ([3, 19], [2, 3, 7, 211]), ([2, 157], [2, 13, 331])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b8881 : Segment 8881 8921 := fromTable 8881 40 w8881 (by decide +kernel)

private def w8921 : Array Witness := #[
  ([7, 19], [2, 2, 13, 13, 13]), ([2, 2, 2, 23], [2, 17, 257]), ([3, 3, 5], [2, 23, 193]), ([2, 2, 2, 2, 2, 2, 7], [2, 2, 13, 163]),
  ([3, 3, 7], [2, 3, 7, 211]), ([5, 5, 19], [3, 3, 3, 313]), ([3, 7, 19], [2, 2, 2, 2, 13, 41]), ([2, 2, 109], [2, 2, 11, 193]),
  ([3, 11, 19], [2, 7, 593]), ([2, 2, 13], [2, 23, 193]), ([2, 7, 29], [5, 5, 11, 31]), ([2, 2, 73], [2, 2, 2, 2, 2, 2, 3, 3, 3, 5]),
  ([3, 3, 3, 3, 5], [2, 2, 2, 2, 13, 41]), ([2, 2, 2, 7], [2, 23, 193]), ([5, 53], [2, 3, 5, 17, 17]), ([2, 37], [2, 3, 7, 211]),
  ([5, 5, 7], [2, 13, 337]), ([2, 2, 19], [2, 3, 7, 211]), ([2, 2, 7, 23], [3, 5, 7, 79]), ([3, 193], [3, 3, 929]),
  ([3, 3, 3, 3, 5], [2, 2, 2, 11, 97]), ([2, 3, 5, 7], [2, 2, 37, 59]), ([3, 17, 29], [2, 2, 2, 3, 311]), ([2, 2, 2, 2, 19], [2, 2, 2, 2, 2, 2, 3, 3, 3, 5]),
  ([3, 61], [2, 13, 337]), ([2, 5, 31], [2, 2, 17, 127]), ([337], [2, 3, 5, 7, 41]), ([2, 5, 7], [2, 23, 193]),
  ([3, 73], [2, 3, 3, 5, 97]), ([2, 2, 2, 3, 3], [2, 23, 193]), ([2, 2, 3, 73], [5, 5, 17, 19]), ([2, 197], [2, 11, 389]),
  ([2, 2, 2, 2, 2, 2, 7], [3, 3, 3, 3, 3, 5, 7]), ([2, 3, 61], [2, 2, 19, 113]), ([3, 73], [2, 2, 2, 2, 2, 3, 7, 13]), ([2, 3, 13], [2, 23, 193]),
  ([3, 7, 13], [2, 2, 13, 167]), ([2, 2, 2, 13], [2, 19, 233]), ([5, 7], [2, 2, 23, 97]), ([5, 7, 7], [3, 5, 7, 83])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b8921 : Segment 8921 8961 := fromTable 8921 40 w8921 (by decide +kernel)

private def w8961 : Array Witness := #[
  ([17, 19], [2, 7, 617]), ([2, 2, 3, 7], [2, 23, 193]), ([3, 13], [2, 2, 23, 97]), ([2, 2, 109], [2, 2, 2, 2, 13, 41]),
  ([2, 5, 67], [3, 5, 7, 79]), ([2, 2, 2, 2, 7], [2, 19, 233]), ([3, 89], [2, 2, 3, 5, 5, 29]), ([2, 3, 3, 5], [2, 23, 193]),
  ([3, 3, 5], [2, 2, 23, 97]), ([2, 2, 3, 3, 3], [2, 3, 7, 211]), ([5, 31], [2, 2, 2, 2, 19, 29]), ([5, 79], [3, 3, 953]),
  ([1237], [2, 2, 2, 967]), ([271], [3, 3, 967]), ([2, 541], [3, 3, 877]), ([2, 2, 13], [2, 2, 23, 97]),
  ([3, 3, 3, 7], [2, 2, 13, 13, 13]), ([2, 2, 2, 2, 79], [2, 7, 19, 29]), ([3, 73], [2, 2, 2, 3, 5, 73]), ([2, 2, 2, 7], [2, 2, 23, 97]),
  ([2, 2, 7, 17], [3, 3, 3, 3, 3, 5, 7]), ([3, 3, 61], [3, 3, 937]), ([37], [2, 3, 3, 7, 71]), ([2, 5, 13], [2, 19, 233]),
  ([277], [2, 2, 7, 311]), ([2, 5, 5, 7], [2, 2, 17, 127]), ([137], [2, 3, 5, 5, 59]), ([2, 3, 3, 7], [2, 3, 7, 211]),
  ([937], [2, 2, 3, 11, 61]), ([3, 5, 37], [5, 7, 241]), ([5, 5, 7], [2, 2, 2, 2, 19, 29]), ([7, 97], [3, 17, 163]),
  ([17], [2, 2, 2, 2, 3, 11, 17]), ([2, 5, 7], [2, 2, 23, 97]), ([3, 29], [2, 2, 17, 131]), ([2, 2, 2, 3, 3], [2, 2, 23, 97]),
  ([5, 11], [2, 17, 263]), ([2, 2, 2, 2, 3, 3], [2, 19, 233]), ([3, 61], [2, 2, 2, 2, 19, 29]), ([5, 43], [5, 7, 251])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b8961 : Segment 8961 9001 := fromTable 8961 40 w8961 (by decide +kernel)

private def w9001 : Array Witness := #[
  ([2, 2, 229], [3, 5, 7, 7, 11]), ([2, 3, 13], [2, 2, 23, 97]), ([3, 19], [2, 3, 3, 7, 71]), ([2, 2, 7, 13], [2, 2, 2, 2, 2, 2, 3, 3, 3, 5]),
  ([5, 11, 13], [2, 5, 829]), ([2, 109], [2, 2, 13, 13, 13]), ([3, 269], [2, 2, 2, 5, 5, 41]), ([2, 2, 2, 2, 2], [2, 2, 2, 2, 3, 11, 17]),
  ([3, 3, 7], [2, 3, 3, 7, 71]), ([2, 17], [2, 2, 2, 2, 3, 11, 17]), ([421], [2, 5, 859]), ([2, 2, 3, 37], [2, 2, 2, 3, 3, 7, 17]),
  ([3, 5, 23], [2, 2, 11, 197]), ([2, 3, 3, 5], [2, 2, 23, 97]), ([3, 5, 19], [2, 3, 3, 5, 97]), ([2, 2, 2, 5], [2, 2, 2, 2, 3, 11, 17]),
  ([3, 5, 5], [2, 17, 263]), ([2, 2, 3, 3, 3, 3], [2, 3, 3, 3, 7, 23]), ([2, 2, 2, 73], [5, 7, 241]), ([2, 37], [2, 3, 3, 7, 71]),
  ([3, 5, 19], [2, 2, 2, 2, 2, 3, 7, 13]), ([2, 2, 19], [2, 3, 3, 7, 71]), ([5, 7], [2, 2, 3, 7, 107]), ([2, 2, 2, 2, 3], [2, 2, 2, 2, 3, 11, 17]),
  ([137], [2, 2, 2, 11, 101]), ([2, 2, 2, 37], [2, 3, 3, 5, 97]), ([3, 13], [2, 2, 3, 7, 107]), ([2, 2, 73], [2, 2, 2, 2, 2, 3, 7, 13]),
  ([3, 7, 59], [2, 5, 19, 41]), ([2, 2, 2, 11], [2, 17, 263]), ([3, 397], [2, 2, 2, 2, 2, 5, 7, 7]), ([2, 2, 2, 37], [2, 2, 2, 2, 2, 3, 7, 13]),
  ([3, 3, 5], [2, 2, 3, 7, 107]), ([2, 5, 13], [2, 2, 2, 3, 7, 53]), ([3, 151], [2, 7, 613]), ([2, 2, 3, 5], [2, 2, 2, 2, 3, 11, 17]),
  ([7, 37], [2, 3, 7, 11, 19]), ([2, 7, 29], [2, 2, 2, 13, 83]), ([2, 2, 13, 17], [5, 7, 233]), ([2, 2, 13], [2, 2, 3, 7, 107])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b9001 : Segment 9001 9041 := fromTable 9001 40 w9001 (by decide +kernel)

private def w9041 : Array Witness := #[
  ([3, 3, 5, 5], [2, 2, 2, 2, 19, 29]), ([2, 2, 5, 5], [2, 17, 263]), ([2, 2, 2, 2, 2, 19], [5, 7, 241]), ([2, 2, 2, 7], [2, 2, 3, 7, 107]),
  ([3, 5, 17], [2, 3, 5, 293]), ([2, 2, 2, 2, 2, 2, 2, 2], [2, 3, 5, 293]), ([3, 7, 11], [2, 2, 2, 2, 19, 29]), ([2, 2, 2, 2, 3, 3], [2, 2, 2, 3, 7, 53]),
  ([3, 151], [2, 2, 7, 307]), ([2, 2, 79], [2, 11, 397]), ([3, 3, 5, 7], [2, 2, 2, 2, 2, 3, 7, 13]), ([2, 5, 11], [2, 17, 263]),
  ([113], [2, 2, 3, 5, 149]), ([2, 2, 3, 3, 3], [2, 3, 3, 7, 71]), ([757], [2, 3, 3, 461]), ([2, 2, 2, 37], [2, 2, 2, 3, 5, 73]),
  ([457], [2, 2, 2, 5, 5, 43]), ([2, 5, 7], [2, 2, 3, 7, 107]), ([2, 2, 2, 43], [3, 5, 7, 83]), ([2, 2, 2, 3, 3], [2, 2, 3, 7, 107]),
  ([7, 13, 13], [2, 3, 13, 101]), ([2, 2, 2, 2, 17], [2, 3, 5, 293]), ([13, 23], [2, 2, 7, 313]), ([2, 3, 5, 7], [2, 19, 233]),
  ([5, 37], [2, 2, 2, 2, 3, 5, 37]), ([2, 3, 13], [2, 2, 3, 7, 107]), ([5, 139], [2, 2, 7, 13, 23]), ([2, 2, 2, 2, 23], [2, 2, 3, 5, 5, 29]),
  ([73], [2, 2, 13, 173]), ([223], [3, 3, 983]), ([5, 199], [2, 2, 3, 673]), ([2, 2, 3, 7], [2, 2, 3, 7, 107]),
  ([3, 5, 7], [2, 2, 2, 19, 59]), ([2, 2, 3, 11], [2, 17, 263]), ([3, 3, 5, 7], [2, 2, 2, 3, 5, 73]), ([17, 31], [83, 103]),
  ([2, 439], [3, 3, 911]), ([2, 3, 3, 5], [2, 2, 3, 7, 107]), ([17, 37], [2, 5, 5, 13, 13]), ([2, 2, 2, 2, 7], [2, 2, 2, 19, 59])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b9041 : Segment 9041 9081 := fromTable 9041 40 w9041 (by decide +kernel)

private def w9081 : Array Witness := #[
  ([457], [2, 2, 2, 2, 7, 7, 11]), ([2, 3, 29], [2, 2, 17, 131]), ([61], [2, 13, 347]), ([2, 2, 3, 3, 5], [2, 2, 2, 3, 7, 53]),
  ([5, 29], [2, 2, 3, 5, 149]), ([2, 3, 3, 5, 5], [2, 2, 17, 127]), ([7, 13], [2, 2, 13, 173]), ([2, 2, 3, 3, 17], [2, 2, 13, 163]),
  ([7, 131], [2, 2, 3, 3, 227]), ([743], [17, 491]), ([5, 19], [2, 2, 13, 173]), ([97], [5, 7, 257]),
  ([5, 7, 13], [2, 7, 617]), ([2, 13, 13], [2, 2, 11, 199]), ([97], [2, 11, 409]), ([2, 137], [2, 11, 401]),
  ([97], [2, 2, 2, 3, 3, 5, 5, 5]), ([2, 5, 13], [2, 2, 2, 19, 59]), ([7, 11], [2, 13, 347]), ([2, 2, 7, 13], [2, 2, 2, 2, 2, 3, 7, 13]),
  ([3, 5, 43], [2, 2, 2, 7, 151]), ([2, 11, 13], [2, 2, 2, 2, 19, 29]), ([19, 43], [2, 3, 1381]), ([2, 3, 7, 23], [2, 13, 313]),
  ([3, 109], [2, 3, 7, 11, 19]), ([2, 5, 37], [2, 2, 2, 2, 2, 3, 7, 13]), ([3, 37], [2, 2, 13, 173]), ([2, 2, 5, 7], [2, 2, 2, 19, 59]),
  ([19, 43], [2, 2, 3, 691]), ([2, 2, 2, 2, 2, 2, 5], [2, 3, 5, 293]), ([157], [2, 11, 11, 37]), ([2, 2, 2, 2, 3, 3], [2, 2, 2, 19, 59]),
  ([3, 3, 13], [2, 2, 13, 173]), ([7, 17], [5, 7, 257]), ([3, 31], [2, 13, 347]), ([2, 2, 5, 19], [2, 2, 2, 2, 2, 3, 7, 13]),
  ([7, 17], [2, 11, 409]), ([199], [3, 3, 991]), ([7, 17], [2, 2, 2, 3, 3, 5, 5, 5]), ([2, 3, 5, 23], [2, 3, 5, 281])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b9081 : Segment 9081 9121 := fromTable 9081 40 w9081 (by decide +kernel)

private def w9121 : Array Witness := #[
  ([3, 3, 11], [2, 13, 347]), ([2, 3, 73], [2, 2, 13, 167]), ([13, 13], [2, 11, 11, 37]), ([2, 2, 3, 13], [2, 2, 2, 19, 59]),
  ([3, 139], [2, 2, 7, 311]), ([2, 5, 31], [2, 2, 2, 2, 19, 29]), ([3, 61], [2, 2, 2, 2, 13, 43]), ([2, 3, 61], [2, 13, 337]),
  ([2, 2, 2, 43], [5, 7, 251]), ([7, 43], [3, 3, 3, 3, 109]), ([3, 3, 3, 5], [2, 2, 13, 173]), ([2, 2, 2, 2, 2, 3, 7], [2, 2, 3, 3, 5, 47]),
  ([739], [2, 3, 1399]), ([2, 2, 3, 31], [2, 13, 337]), ([5, 5, 23], [2, 2, 2, 2, 5, 107]), ([2, 2, 2, 3, 7], [2, 2, 2, 19, 59]),
  ([2, 2, 2, 97], [3, 3, 929]), ([2, 3, 5, 19], [2, 2, 2, 3, 3, 7, 17]), ([5, 13], [2, 13, 349]), ([2, 2, 5, 19], [2, 2, 2, 3, 5, 73]),
  ([1297], [2, 2, 37, 53]), ([2, 73], [2, 2, 13, 173]), ([17, 19], [2, 2, 3, 3, 5, 7, 7]), ([2, 61], [2, 13, 347]),
  ([2, 5, 43], [3, 5, 7, 83]), ([2, 2, 31], [2, 13, 347]), ([5, 7], [2, 2, 2, 17, 67]), ([2, 2, 2, 19], [2, 2, 13, 173]),
  ([3, 5, 7, 7], [2, 7, 601]), ([373], [67, 131]), ([37], [2, 3, 7, 7, 31]), ([2, 2, 3, 3, 13], [2, 2, 13, 167]),
  ([3, 3, 17], [2, 2, 2, 3, 3, 5, 5, 5]), ([181], [3, 3, 997]), ([2, 379], [3, 3, 3, 311]), ([823], [13, 641]),
  ([3, 3, 5], [2, 2, 2, 17, 67]), ([2, 2, 3, 3, 11], [2, 13, 337]), ([3, 409], [2, 2, 3, 661]), ([397], [3, 23, 127])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b9121 : Segment 9121 9161 := fromTable 9121 40 w9121 (by decide +kernel)

private def w9161 : Array Witness := #[
  ([97], [2, 2, 2, 11, 103]), ([2, 137], [2, 2, 2, 11, 101]), ([7, 41], [2, 2, 7, 317]), ([2, 2, 13], [2, 2, 2, 17, 67]),
  ([3, 5, 19], [2, 2, 2, 2, 3, 5, 37]), ([2, 113], [2, 2, 3, 5, 149]), ([2, 349], [3, 3, 941]), ([2, 2, 2, 7], [2, 2, 2, 17, 67]),
  ([3, 3, 5, 5], [2, 2, 2, 2, 13, 43]), ([17, 37], [3, 3, 13, 73]), ([3, 19], [2, 3, 7, 7, 31]), ([2, 2, 2, 29], [2, 2, 3, 5, 149]),
  ([5, 223], [2, 3, 17, 79]), ([2, 2, 2, 2, 2, 2, 2, 3], [2, 3, 5, 293]), ([3, 7, 11], [2, 2, 2, 2, 13, 43]), ([2, 7, 11], [2, 13, 347]),
  ([3, 3, 7], [2, 3, 7, 7, 31]), ([2, 2, 2, 13], [2, 13, 349]), ([3, 5, 7], [2, 13, 349]), ([2, 2, 3, 37], [2, 2, 2, 2, 2, 3, 7, 13]),
  ([5, 61], [2, 2, 7, 317]), ([2, 5, 7], [2, 2, 2, 17, 67]), ([7, 17], [2, 2, 2, 11, 103]), ([2, 2, 2, 3, 3], [2, 2, 2, 17, 67]),
  ([5, 73], [2, 2, 3, 3, 5, 7, 7]), ([2, 2, 2, 2, 7], [2, 13, 349]), ([97], [2, 3, 3, 5, 101]), ([2, 37], [2, 3, 7, 7, 31]),
  ([2, 97], [5, 7, 257]), ([2, 2, 19], [2, 3, 7, 7, 31]), ([3, 79], [2, 11, 11, 37]), ([2, 97], [2, 11, 409]),
  ([3, 5, 13], [2, 11, 409]), ([2, 97], [2, 2, 2, 3, 3, 5, 5, 5]), ([3, 5, 13], [2, 2, 2, 3, 3, 5, 5, 5]), ([2, 2, 3, 7], [2, 2, 2, 17, 67]),
  ([37, 37], [2, 2, 19, 103]), ([317], [83, 107]), ([19, 61], [2, 2, 2, 3, 5, 67]), ([19, 23], [3, 23, 127])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b9161 : Segment 9161 9201 := fromTable 9161 40 w9161 (by decide +kernel)

private def w9201 : Array Witness := #[
  ([5, 5, 13], [2, 2, 7, 317]), ([2, 3, 3, 5], [2, 2, 2, 17, 67]), ([2, 2, 2, 2, 13], [5, 7, 257]), ([2, 5, 13], [2, 13, 349]),
  ([2, 5, 7, 7], [3, 5, 7, 83]), ([2, 2, 2, 2, 13], [2, 11, 409]), ([3, 569], [2, 2, 3, 5, 5, 5, 5]), ([2, 3, 31], [2, 13, 347]),
  ([7, 17], [2, 3, 3, 5, 101]), ([3, 127], [3, 3, 3, 3, 109]), ([241], [2, 3, 5, 13, 23]), ([2, 2, 2, 3, 3, 3], [2, 2, 13, 173]),
  ([5, 7], [2, 13, 353]), ([2, 2, 5, 7], [2, 13, 349]), ([409], [2, 7, 17, 37]), ([3, 3, 43], [3, 3, 3, 3, 109]),
  ([3, 13], [2, 13, 353]), ([2, 2, 2, 2, 3, 3], [2, 13, 349]), ([2, 2, 2, 2, 2, 7], [5, 7, 257]), ([2, 3, 3, 11], [2, 13, 347]),
  ([13, 19], [2, 7, 641]), ([2, 2, 3, 3, 3], [2, 3, 7, 7, 31]), ([3, 3, 5], [2, 13, 353]), ([2, 2, 2, 2, 2, 7], [2, 2, 2, 3, 3, 5, 5, 5]),
  ([3, 5, 43], [2, 2, 3, 5, 11, 13]), ([2, 2, 7, 29], [2, 7, 601]), ([13, 83], [2, 2, 3, 7, 97]), ([2, 3, 19], [2, 3, 7, 7, 31]),
  ([3, 3, 71], [2, 5, 859]), ([2, 2, 13], [2, 13, 353]), ([2, 2, 3, 43], [3, 5, 7, 83]), ([7, 67], [3, 23, 127]),
  ([2, 7, 17], [5, 7, 257]), ([2, 2, 2, 7], [2, 13, 353]), ([5, 103], [2, 2, 2, 2, 5, 109]), ([2, 7, 17], [2, 11, 409]),
  ([3, 109], [2, 3, 3, 3, 3, 5, 11]), ([2, 7, 17], [2, 2, 2, 3, 3, 5, 5, 5]), ([2, 13, 31], [3, 3, 937]), ([5, 7], [5, 7, 263])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b9201 : Segment 9201 9241 := fromTable 9201 40 w9201 (by decide +kernel)

private def w9241 : Array Witness := #[
  ([1409], [2, 2, 2, 11, 89]), ([2, 2, 2, 3, 7], [2, 13, 349]), ([3, 3, 17], [2, 3, 3, 5, 101]), ([3, 13], [5, 7, 263]),
  ([3, 3, 41], [2, 2, 7, 317]), ([3, 3, 67], [3, 43, 67]), ([97], [2, 3, 5, 5, 61]), ([2, 5, 7], [2, 13, 353]),
  ([5, 373], [2, 2, 2, 13, 71]), ([3, 3, 5], [5, 7, 263]), ([5, 199], [2, 2, 2, 2, 2, 2, 3, 43]), ([263], [89, 101]),
  ([2, 2, 13, 13], [3, 3, 953]), ([2, 2, 3, 3, 5], [2, 13, 349]), ([3, 5, 13], [2, 2, 3, 5, 151]), ([2, 3, 13], [2, 13, 353]),
  ([2, 2, 13], [5, 7, 263]), ([2, 97], [2, 2, 2, 11, 103]), ([3, 5, 13], [2, 2, 2, 11, 103]), ([2, 2, 5, 13], [2, 2, 2, 3, 3, 5, 5, 5]),
  ([2, 2, 2, 7], [5, 7, 263]), ([2, 2, 3, 7], [2, 13, 353]), ([5, 211], [2, 2, 2, 2, 3, 3, 3, 19]), ([2, 2, 2, 3, 3, 7], [2, 2, 2, 3, 5, 73]),
  ([47], [2, 11, 419]), ([5, 37], [3, 3, 1009]), ([577], [2, 5, 11, 79]), ([2, 3, 3, 5], [2, 13, 353]),
  ([7, 17], [2, 3, 5, 5, 61]), ([293], [47, 191]), ([3, 13, 19], [2, 5, 853]), ([2, 2, 2, 2, 13], [2, 2, 2, 11, 103]),
  ([3, 397], [2, 3, 3, 449]), ([313], [3, 29, 103]), ([2, 5, 7], [5, 7, 263]), ([3, 3, 3, 13], [3, 5, 5, 7, 17]),
  ([2, 2, 2, 3, 3], [5, 7, 263]), ([11, 13], [3, 3, 5, 7, 29]), ([3, 3, 3, 17], [2, 2, 3, 3, 5, 7, 7]), ([2, 2, 2, 5, 7], [2, 2, 2, 3, 3, 5, 5, 5])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b9241 : Segment 9241 9281 := fromTable 9241 40 w9241 (by decide +kernel)

private def w9281 : Array Witness := #[
  ([2, 2, 2, 61], [3, 3, 977]), ([379], [29, 307]), ([73], [2, 3, 5, 307]), ([5, 37], [3, 3, 3, 337]),
  ([3, 5, 13], [2, 3, 3, 5, 101]), ([2, 2, 2, 2, 2, 3, 3], [2, 11, 409]), ([3, 229], [2, 2, 2, 5, 5, 43]), ([2, 2, 2, 2, 2, 7], [2, 2, 2, 11, 103]),
  ([2, 2, 3, 7], [5, 7, 263]), ([5, 31], [3, 3, 5, 7, 29]), ([5, 7], [2, 2, 2, 13, 89]), ([7, 43], [3, 3, 3, 3, 3, 37]),
  ([2, 223], [3, 3, 983]), ([2, 5, 5, 7], [2, 2, 2, 2, 13, 43]), ([3, 13], [2, 2, 2, 13, 89]), ([2, 7, 37], [2, 3, 7, 11, 19]),
  ([1129], [2, 2, 2, 1021]), ([109], [3, 3, 1021]), ([37], [2, 11, 421]), ([3, 73], [3, 3, 1009]),
  ([3, 3, 5], [2, 2, 2, 13, 89]), ([2, 7, 17], [2, 2, 2, 11, 103]), ([3, 3, 17], [2, 3, 5, 5, 61]), ([2, 3, 3, 17], [2, 11, 409]),
  ([5, 19], [2, 3, 5, 307]), ([2, 3, 3, 17], [2, 2, 2, 3, 3, 5, 5, 5]), ([2, 2, 2, 3, 13], [5, 7, 257]), ([2, 2, 13], [2, 2, 2, 13, 89]),
  ([3, 7, 19], [2, 3, 3, 3, 3, 5, 11]), ([5, 5, 7], [3, 3, 5, 7, 29]), ([3, 229], [2, 2, 2, 2, 7, 7, 11]), ([2, 2, 2, 7], [2, 2, 2, 13, 89]),
  ([709], [2, 2, 3, 3, 239]), ([2, 2, 2, 2, 2, 7], [2, 3, 3, 5, 101]), ([3, 3, 3, 3, 5], [2, 3, 3, 3, 3, 5, 11]), ([2, 2, 3, 31], [2, 2, 2, 2, 13, 43]),
  ([2, 199], [3, 3, 991]), ([3, 61], [3, 3, 5, 7, 29]), ([3, 19], [2, 11, 421]), ([2, 2, 5, 13], [2, 2, 3, 5, 151])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b9281 : Segment 9281 9321 := fromTable 9281 40 w9281 (by decide +kernel)

private def w9321 : Array Witness := #[
  ([37], [2, 2, 11, 211]), ([7, 19], [3, 3, 1021]), ([181], [2, 7, 653]), ([3, 3, 23], [3, 3, 1013]),
  ([3, 3, 7], [2, 11, 421]), ([2, 5, 7], [2, 2, 2, 13, 89]), ([3, 3, 13], [2, 3, 5, 307]), ([2, 2, 2, 3, 3], [2, 2, 2, 13, 89]),
  ([701], [2, 2, 3, 719]), ([3, 3, 3, 3, 5], [3, 5, 5, 7, 17]), ([2, 2, 2, 2, 3, 7], [5, 7, 257]), ([7, 53], [3, 29, 103]),
  ([3, 389], [2, 3, 1361]), ([2, 3, 13], [2, 2, 2, 13, 89]), ([2, 181], [3, 3, 997]), ([2, 37], [2, 11, 421]),
  ([2, 2, 127], [3, 3, 3, 3, 109]), ([2, 2, 19], [2, 11, 421]), ([3, 73], [2, 2, 2, 2, 2, 3, 5, 19]), ([5, 13], [5, 5, 7, 53]),
  ([3, 19], [2, 2, 11, 211]), ([7, 11, 13], [19, 439]), ([73], [2, 3, 3, 5, 103]), ([2, 97], [2, 3, 5, 5, 61]),
  ([3, 3, 3, 5], [2, 3, 5, 307]), ([2, 3, 3, 5], [2, 2, 2, 13, 89]), ([3, 3, 7], [2, 2, 11, 211]), ([2, 2, 2, 2, 2, 3, 3], [2, 2, 3, 5, 151]),
  ([13, 17], [2, 2, 2, 7, 163]), ([2, 2, 5, 13], [2, 3, 3, 5, 101]), ([11, 19], [2, 7, 653]), ([2, 2, 2, 2, 2, 3, 3], [2, 2, 2, 11, 103]),
  ([157], [2, 2, 11, 11, 19]), ([3, 7, 13], [3, 3, 1009]), ([2, 2, 2, 3, 3, 5], [5, 7, 257]), ([2, 73], [2, 3, 5, 307]),
  ([2, 2, 73], [5, 7, 7, 37]), ([2, 37], [2, 2, 11, 211]), ([7, 31], [2, 7, 653]), ([5, 13], [5, 11, 13, 13])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b9321 : Segment 9321 9361 := fromTable 9321 40 w9321 (by decide +kernel)

private def w9361 : Array Witness := #[
  ([7, 13], [2, 3, 3, 5, 103]), ([2, 2, 2, 19], [2, 3, 5, 307]), ([7, 197], [2, 2, 2, 2, 499]), ([433], [3, 13, 229]),
  ([5, 19], [2, 3, 3, 5, 103]), ([223], [41, 223]), ([2, 7, 41], [3, 3, 977]), ([2, 17, 19], [2, 7, 7, 89]),
  ([2, 2, 2, 2, 19], [5, 7, 7, 37]), ([73], [3, 3, 1033]), ([3, 3, 5, 11], [2, 2, 7, 317]), ([3, 73], [3, 3, 3, 3, 113]),
  ([2, 2, 73], [3, 3, 1009]), ([163], [61, 151]), ([3, 5, 37], [2, 2, 3, 3, 5, 7, 7]), ([2, 3, 19], [2, 11, 421]),
  ([2, 2, 2, 37], [3, 3, 1009]), ([3, 3, 3, 7], [3, 3, 1021]), ([2, 2, 2, 13], [5, 5, 7, 53]), ([5, 7], [3, 5, 7, 89]),
  ([3, 37], [2, 3, 3, 5, 103]), ([13, 61], [3, 7, 409]), ([2, 2, 2, 31], [3, 3, 5, 7, 29]), ([3, 13], [3, 5, 7, 89]),
  ([2, 2, 67], [3, 3, 1013]), ([5, 73], [3, 31, 97]), ([2, 2, 2, 2, 7], [5, 5, 7, 53]), ([7, 13], [3, 3, 1033]),
  ([163], [2, 7, 659]), ([3, 3, 5], [3, 5, 7, 89]), ([2, 2, 73], [3, 3, 3, 337]), ([5, 19], [3, 3, 1033]),
  ([3, 7, 13], [2, 2, 2, 2, 2, 3, 5, 19]), ([2, 3, 3, 5, 5], [2, 2, 2, 2, 13, 43]), ([2, 2, 2, 37], [3, 3, 3, 337]), ([2, 3, 3, 17], [2, 3, 3, 5, 101]),
  ([2, 2, 13], [3, 5, 7, 89]), ([2, 3, 19], [2, 2, 11, 211]), ([2, 2, 2, 13], [5, 11, 13, 13]), ([3, 5, 7], [5, 11, 13, 13])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b9361 : Segment 9361 9401 := fromTable 9361 40 w9361 (by decide +kernel)

private def w9401 : Array Witness := #[
  ([2, 2, 2, 7], [3, 5, 7, 89]), ([139], [59, 157]), ([2, 2, 2, 2, 19], [3, 3, 3, 337]), ([3, 3, 43], [71, 127]),
  ([2, 5, 13], [5, 5, 7, 53]), ([2, 3, 7, 11], [2, 2, 2, 2, 13, 43]), ([2, 2, 2, 2, 7], [5, 11, 13, 13]), ([3, 37], [3, 3, 1033]),
  ([2, 2, 2, 7, 11], [3, 3, 977]), ([2, 3, 3, 7], [2, 2, 11, 211]), ([157], [2, 7, 661]), ([2, 2, 73], [2, 2, 2, 2, 2, 3, 5, 19]),
  ([2, 2, 5, 31], [3, 3, 977]), ([113], [71, 131]), ([2, 5, 7], [3, 5, 7, 89]), ([7], [97, 97]),
  ([2, 2, 2, 3, 3], [3, 5, 7, 89]), ([3, 3], [97, 97]), ([7, 17], [2, 2, 3, 5, 5, 31]), ([7, 7, 7], [29, 313]),
  ([3, 3, 31], [2, 7, 653]), ([109], [67, 139]), ([2, 7], [97, 97]), ([2, 2, 2, 2, 19], [2, 2, 2, 2, 2, 3, 5, 19]),
  ([2, 5, 13], [5, 11, 13, 13]), ([2, 2, 2, 3, 3, 3], [2, 3, 5, 307]), ([2, 3, 3], [97, 97]), ([2, 3, 79], [2, 11, 11, 37]),
  ([2, 2, 3, 7], [3, 5, 7, 89]), ([2, 2, 2, 5, 7], [2, 3, 5, 5, 61]), ([2, 2, 3, 13], [5, 5, 7, 53]), ([3, 3, 3, 3], [3, 3, 1039]),
  ([17], [2, 2, 2, 11, 107]), ([5, 7, 13], [3, 41, 73]), ([2, 3, 3, 5], [3, 5, 7, 89]), ([2, 2, 7, 23], [2, 2, 2, 7, 157]),
  ([2, 79], [3, 3, 1031]), ([2, 2, 3, 19], [2, 3, 5, 307]), ([2, 2, 2, 2, 3, 3], [5, 11, 13, 13]), ([2, 2, 5, 43], [2, 2, 3, 5, 11, 13])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b9401 : Segment 9401 9441 := fromTable 9401 40 w9401 (by decide +kernel)

private def w9441 : Array Witness := #[
  ([601], [2, 2, 2, 5, 13, 17]), ([7, 73], [3, 13, 229]), ([2, 73], [3, 3, 1033]), ([2, 2, 29], [2, 2, 2, 2, 11, 53]),
  ([2, 2, 37], [3, 3, 1033]), ([2, 2, 29], [2, 3, 5, 311]), ([457], [2, 5, 29, 31]), ([2, 2, 2, 2, 2], [2, 2, 2, 11, 107]),
  ([2, 2, 2, 19], [3, 3, 1033]), ([2, 17], [2, 2, 2, 11, 107]), ([2, 2, 3, 13], [5, 11, 13, 13]), ([2, 7, 13], [2, 3, 3, 5, 103]),
  ([3, 3, 17], [2, 2, 3, 5, 5, 31]), ([3, 3, 3, 3, 3], [61, 151]), ([5, 13], [2, 3, 5, 313]), ([2, 2, 2, 5], [2, 2, 2, 11, 107]),
  ([2, 2, 2, 2, 19], [3, 3, 3, 3, 113]), ([3, 3, 7, 7], [71, 127]), ([3, 3, 3, 43], [2, 3, 3, 461]), ([37], [3, 3, 3, 349]),
  ([2, 2, 5, 19], [3, 3, 1009]), ([109], [47, 199]), ([2, 2, 2, 3, 7], [5, 11, 13, 13]), ([2, 2, 2, 2, 3], [2, 2, 2, 11, 107]),
  ([3, 5, 19], [2, 2, 3, 3, 3, 5, 17]), ([13, 31], [3, 3, 19, 53]), ([5, 37], [2, 3, 7, 13, 17]), ([3, 3, 5, 7], [3, 3, 3, 3, 113]),
  ([3, 3, 3, 3, 3], [2, 7, 659]), ([11, 37], [3, 3, 19, 53]), ([5, 7, 13], [2, 2, 2, 7, 7, 23]), ([7, 37], [3, 37, 83]),
  ([313], [2, 2, 2, 5, 229]), ([3, 3, 181], [3, 5, 523]), ([2, 2, 3, 3, 5], [5, 11, 13, 13]), ([5, 7], [3, 3, 1049]),
  ([1069], [2, 2, 2, 1051]), ([19], [3, 3, 1051]), ([2, 7, 13], [3, 3, 1033]), ([3, 13], [3, 3, 1049])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b9441 : Segment 9441 9481 := fromTable 9441 40 w9441 (by decide +kernel)

private def w9481 : Array Witness := #[
  ([673], [2, 2, 2, 3, 367]), ([2, 2, 2, 5, 19], [2, 7, 7, 89]), ([397], [2, 7, 11, 59]), ([3, 3, 19], [67, 139]),
  ([5, 13], [2, 2, 3, 5, 157]), ([3, 3, 3], [3, 3, 1051]), ([2, 5, 19], [3, 3, 1033]), ([2, 3, 151], [2, 7, 613]),
  ([3, 3, 3, 17], [2, 3, 5, 7, 43]), ([2, 5, 37], [2, 2, 2, 2, 2, 3, 5, 19]), ([3, 79], [2, 7, 661]), ([103], [41, 229]),
  ([2, 2, 13], [3, 3, 1049]), ([2, 2, 2, 13], [2, 3, 5, 313]), ([3, 5, 7], [2, 3, 5, 313]), ([7, 79], [3, 11, 271]),
  ([2, 19], [3, 3, 1051]), ([2, 2, 3, 19], [2, 3, 3, 5, 103]), ([2, 2, 19], [3, 3, 3, 349]), ([2, 2, 5, 19], [2, 2, 2, 2, 2, 3, 5, 19]),
  ([3, 73], [2, 3, 7, 13, 17]), ([2, 2, 2, 2, 7], [2, 3, 5, 313]), ([3, 3, 3, 13], [2, 2, 2, 2, 2, 2, 11, 13]), ([2, 3, 29], [2, 3, 5, 311]),
  ([2, 3, 5, 7], [5, 11, 13, 13]), ([523], [13, 691]), ([2, 2, 3, 31], [3, 3, 5, 7, 29]), ([2, 2, 2, 2, 13], [2, 2, 3, 5, 5, 31]),
  ([2, 2, 3, 37], [5, 7, 7, 37]), ([2, 157], [2, 2, 11, 11, 19]), ([2, 5, 7], [3, 3, 1049]), ([2, 2, 79], [2, 2, 11, 11, 19]),
  ([2, 3, 3, 3], [3, 3, 1051]), ([2, 193], [2, 2, 2, 7, 163]), ([3, 43], [2, 13, 19, 19]), ([2, 2, 97], [2, 2, 2, 7, 163]),
  ([3, 3, 37], [2, 2, 2, 2, 2, 7, 41]), ([2, 5, 67], [2, 2, 2, 2, 7, 79]), ([2, 3, 13], [3, 3, 1049]), ([2, 5, 13], [2, 3, 5, 313])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b9481 : Segment 9481 9521 := fromTable 9481 40 w9481 (by decide +kernel)

private def w9521 : Array Witness := #[
  ([2, 71], [83, 113]), ([2, 2, 3, 3, 7], [2, 3, 3, 5, 103]), ([2, 5, 37], [3, 3, 3, 3, 113]), ([2, 2, 2, 13], [2, 2, 3, 5, 157]),
  ([2, 2, 3, 7], [3, 3, 1049]), ([2, 5, 5, 13], [2, 2, 7, 317]), ([2, 113], [71, 131]), ([7, 61], [19, 479]),
  ([661], [2, 2, 3, 739]), ([2, 2, 5, 7], [2, 3, 5, 313]), ([2, 3, 3, 5], [3, 3, 1049]), ([2, 2, 2, 2, 7], [2, 2, 3, 5, 157]),
  ([3, 7, 7], [2, 13, 19, 19]), ([2, 2, 2, 2, 3, 3], [2, 3, 5, 313]), ([3, 3, 3, 13], [2, 2, 2, 2, 2, 7, 41]), ([11, 67], [3, 7, 419]),
  ([2, 3, 19], [3, 3, 3, 349]), ([2, 7, 17], [2, 2, 3, 5, 5, 31]), ([17, 43], [2, 2, 2, 3, 367]), ([2, 3, 3, 3, 5], [2, 3, 3, 5, 103]),
  ([5, 7, 7], [2, 2, 2, 2, 7, 83]), ([3, 3, 3, 7], [47, 199]), ([2, 2, 3, 37], [3, 3, 3, 337]), ([2, 2, 7, 13], [2, 2, 3, 3, 3, 5, 17]),
  ([5, 13], [2, 2, 2, 3, 5, 79]), ([2, 2, 3, 13], [2, 3, 5, 313]), ([3, 11, 19], [2, 2, 2, 5, 223]), ([2, 2, 2, 7, 13], [2, 2, 3, 3, 5, 7, 7]),
  ([2, 3, 3, 7], [3, 3, 3, 349]), ([2, 5, 13], [2, 2, 3, 5, 157]), ([2, 191], [53, 173]), ([2, 163], [2, 7, 659]),
  ([5, 11, 19], [2, 2, 3, 709]), ([17, 19], [3, 17, 181]), ([3, 7, 13], [2, 3, 7, 13, 17]), ([2, 2, 2, 97], [2, 2, 5, 439]),
  ([3, 3, 29], [2, 2, 2, 2, 7, 83]), ([2, 2, 2, 3, 7], [2, 3, 5, 313]), ([3, 163], [2, 5, 907]), ([2, 2, 5, 7], [2, 2, 3, 5, 157])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b9521 : Segment 9521 9561 := fromTable 9521 40 w9521 (by decide +kernel)

private def w9561 : Array Witness := #[
  ([3, 17], [2, 3, 5, 317]), ([3, 11, 37], [19, 439]), ([2, 2, 2, 73], [3, 41, 73]), ([2, 2, 2, 2, 3, 3], [2, 2, 3, 5, 157]),
  ([11, 13], [2, 7, 673]), ([2, 2, 7, 37], [2, 5, 853]), ([2, 3, 3, 3, 5], [3, 3, 1033]), ([2, 157], [2, 7, 661]),
  ([2, 2, 2, 3, 3, 7], [5, 7, 7, 37]), ([2, 2, 3, 3, 5], [2, 3, 5, 313]), ([2, 109], [47, 199]), ([5, 97], [3, 13, 233]),
  ([2, 2, 2, 3, 3, 3, 3], [3, 5, 5, 7, 17]), ([2, 2, 2, 2, 2, 2], [2, 3, 5, 317]), ([2, 13, 31], [3, 37, 79]), ([23], [41, 233]),
  ([5, 31], [2, 7, 673]), ([2, 2, 17], [2, 3, 5, 317]), ([11, 13], [2, 2, 7, 337]), ([2, 2, 2, 5, 7], [2, 2, 3, 5, 5, 31]),
  ([2, 2, 127], [43, 211]), ([2, 2, 7, 7], [2, 13, 19, 19]), ([17, 19], [2, 2, 5, 463]), ([2, 2, 2, 13], [2, 2, 2, 3, 5, 79]),
  ([3, 5, 7], [2, 2, 2, 3, 5, 79]), ([2, 2, 2, 2, 19], [2, 3, 7, 13, 17]), ([109], [2, 7, 677]), ([2, 2, 2, 3, 7], [2, 2, 3, 5, 157]),
  ([3, 3, 3, 3, 5], [2, 2, 2, 2, 2, 7, 41]), ([73], [31, 307]), ([5, 31], [2, 2, 7, 337]), ([2, 2, 2, 2, 7], [2, 2, 2, 3, 5, 79]),
  ([2, 7, 43], [3, 3, 3, 3, 3, 37]), ([563], [11, 821]), ([2, 103], [41, 229]), ([7, 29], [3, 31, 101]),
  ([5, 5, 7], [2, 7, 673]), ([2, 2, 3, 73], [2, 7, 7, 89]), ([2, 23], [41, 233]), ([2, 2, 3, 3, 5], [2, 2, 3, 5, 157])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b9561 : Segment 9561 9601 := fromTable 9561 40 w9561 (by decide +kernel)

private def w9601 : Array Witness := #[
  ([281], [2, 2, 2, 5, 233]), ([5, 37], [3, 43, 73]), ([5, 7], [2, 2, 2, 2, 2, 13, 23]), ([2, 2, 7, 17], [2, 2, 2, 7, 163]),
  ([5, 13], [2, 2, 3, 3, 5, 53]), ([2, 2, 2, 2, 2, 3], [2, 3, 5, 317]), ([3, 13], [2, 2, 2, 2, 2, 13, 23]), ([7, 13], [31, 307]),
  ([11, 29], [2, 5, 929]), ([2, 5, 13], [2, 2, 2, 3, 5, 79]), ([7, 19], [2, 7, 677]), ([5, 19], [31, 307]),
  ([3, 3, 5], [2, 2, 2, 2, 2, 13, 23]), ([2, 2, 2, 73], [2, 3, 5, 7, 43]), ([3, 3, 5, 13], [2, 3, 5, 7, 43]), ([5, 7, 23], [3, 3, 11, 89]),
  ([17], [2, 2, 2, 2, 2, 2, 2, 3, 5, 5]), ([5, 73], [19, 487]), ([3, 61], [2, 2, 7, 337]), ([2, 2, 13], [2, 2, 2, 2, 2, 13, 23]),
  ([2, 2, 3, 3, 13], [3, 3, 3, 3, 113]), ([2, 2, 2, 2, 37], [2, 3, 5, 7, 43]), ([13, 59], [2, 2, 2, 3, 3, 3, 41]), ([2, 2, 2, 7], [2, 2, 2, 2, 2, 13, 23]),
  ([3, 7, 13], [2, 2, 2, 7, 167]), ([17, 73], [3, 5, 13, 43]), ([13, 29], [2, 5, 5, 5, 37]), ([3, 37], [31, 307]),
  ([17, 17], [2, 2, 5, 467]), ([2, 2, 2, 3, 5], [2, 3, 5, 317]), ([3, 157], [2, 2, 2, 5, 229]), ([2, 2, 2, 2, 2], [2, 2, 2, 2, 2, 2, 2, 3, 5, 5]),
  ([3, 7, 13], [2, 2, 2, 2, 3, 3, 5, 13]), ([2, 17], [2, 2, 2, 2, 2, 2, 2, 3, 5, 5]), ([2, 3, 5, 19], [5, 7, 7, 37]), ([2, 2, 3, 13], [2, 2, 2, 3, 5, 79]),
  ([3, 5, 19], [2, 2, 2, 7, 167]), ([2, 5, 7], [2, 2, 2, 2, 2, 13, 23]), ([11, 29], [2, 2, 2, 5, 233]), ([2, 2, 2, 5], [2, 2, 2, 2, 2, 2, 2, 3, 5, 5])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b9601 : Segment 9601 9641 := fromTable 9601 40 w9601 (by decide +kernel)

private def w9641 : Array Witness := #[
  ([7, 7, 17], [2, 2, 2, 3, 367]), ([43], [29, 331]), ([3, 151], [2, 5, 919]), ([2, 2, 2, 13], [2, 2, 3, 3, 5, 53]),
  ([3, 5, 7], [2, 2, 3, 3, 5, 53]), ([2, 3, 13], [2, 2, 2, 2, 2, 13, 23]), ([3, 3, 5, 5], [2, 7, 673]), ([2, 2, 2, 2, 3], [2, 2, 2, 2, 2, 2, 2, 3, 5, 5]),
  ([11, 13], [2, 7, 7, 97]), ([11, 37], [3, 3, 13, 79]), ([2, 3, 5, 19], [3, 3, 1009]), ([2, 2, 3, 7], [2, 2, 2, 2, 2, 13, 23]),
  ([3, 7, 11], [2, 7, 673]), ([13], [31, 311]), ([2, 3, 3, 19], [67, 139]), ([2, 2, 2, 37], [2, 2, 2, 2, 3, 3, 5, 13]),
  ([2, 2, 2, 3, 3, 7], [3, 3, 3, 3, 113]), ([2, 3, 3, 5], [2, 2, 2, 2, 2, 13, 23]), ([3, 7, 29], [2, 5, 5, 181]), ([2, 2, 3, 5], [2, 2, 2, 2, 2, 2, 2, 3, 5, 5]),
  ([5, 31], [2, 7, 7, 97]), ([3, 7], [31, 311]), ([2, 73], [31, 307]), ([2, 2, 2, 2, 19], [2, 2, 2, 2, 3, 3, 5, 13]),
  ([5, 7], [2, 3, 3, 5, 107]), ([2, 2, 61], [2, 7, 673]), ([2, 13], [31, 311]), ([5, 37], [3, 29, 109]),
  ([2, 2, 7], [31, 311]), ([2, 5, 13], [2, 2, 3, 3, 5, 53]), ([2, 3, 3, 3, 3], [37, 257]), ([3, 127], [3, 19, 163]),
  ([2, 2, 181], [3, 19, 157]), ([5, 7, 31], [3, 7, 409]), ([3, 3, 5], [2, 3, 3, 5, 107]), ([2, 17, 19], [2, 3, 5, 7, 43]),
  ([2, 2, 3, 3], [31, 311]), ([3, 3, 43], [3, 19, 163]), ([2, 2, 2, 5, 31], [3, 29, 97]), ([2, 2, 5, 7], [2, 2, 3, 3, 5, 53])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b9641 : Segment 9641 9681 := fromTable 9641 40 w9641 (by decide +kernel)

private def w9681 : Array Witness := #[
  ([5, 5, 7], [2, 7, 7, 97]), ([2, 2, 13], [2, 3, 3, 5, 107]), ([2, 3, 7], [31, 311]), ([2, 2, 2, 2, 3, 3], [2, 2, 3, 3, 5, 53]),
  ([2, 43], [29, 331]), ([2, 2, 2, 7], [2, 3, 3, 5, 107]), ([457], [2, 5, 13, 71]), ([109], [3, 31, 103]),
  ([3, 61], [2, 7, 7, 97]), ([11, 19], [19, 499]), ([2, 3, 3, 3, 7], [67, 139]), ([7, 53], [3, 13, 239]),
  ([2, 2, 3, 3, 3, 5], [3, 3, 3, 3, 113]), ([2, 3, 3, 3, 5, 5], [2, 2, 2, 7, 149]), ([2, 3, 3, 19], [47, 199]), ([2, 2, 3, 13], [2, 2, 3, 3, 5, 53]),
  ([2, 7, 7], [29, 331]), ([11, 13], [3, 5, 7, 7, 13]), ([2, 7, 13], [31, 307]), ([2, 5, 7], [2, 3, 3, 5, 107]),
  ([11, 67], [2, 2, 3, 3, 3, 83]), ([2, 2, 2, 3, 3], [2, 3, 3, 5, 107]), ([5, 73], [2, 7, 23, 29]), ([2, 2, 2, 2, 2, 2, 3, 3], [2, 2, 2, 7, 163]),
  ([5, 67], [2, 5, 937]), ([5, 13, 23], [3, 7, 17, 23]), ([2, 5, 19], [31, 307]), ([2, 3, 13], [2, 3, 3, 5, 107]),
  ([7, 37], [2, 3, 3, 3, 5, 5, 7]), ([5, 31], [3, 5, 7, 7, 13]), ([2, 3, 3, 5, 7], [3, 3, 1009]), ([7, 19], [3, 31, 103]),
  ([2, 2, 2, 37], [3, 43, 73]), ([2, 2, 3, 7], [2, 3, 3, 5, 107]), ([2, 2, 67], [3, 47, 67]), ([2, 2, 7, 13], [2, 2, 2, 7, 167]),
  ([2, 2, 3, 7, 11], [3, 3, 977]), ([5, 5, 19], [3, 3, 13, 79]), ([3, 3, 3, 17], [2, 2, 5, 463]), ([2, 3, 3, 5], [2, 3, 3, 5, 107])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b9681 : Segment 9681 9721 := fromTable 9681 40 w9681 (by decide +kernel)

private def w9721 : Array Witness := #[
  ([281], [2, 2, 2, 2, 2, 5, 59]), ([5, 17], [23, 419]), ([2, 3, 5, 19], [3, 3, 3, 3, 113]), ([2, 2, 7, 13], [2, 2, 2, 2, 3, 3, 5, 13]),
  ([23, 37], [2, 3, 3, 17, 29]), ([43], [23, 421]), ([2, 2, 5, 47], [3, 29, 101]), ([11, 19], [3, 19, 167]),
  ([2, 3, 3, 5, 7], [3, 3, 3, 337]), ([5, 5, 7], [3, 5, 7, 7, 13]), ([3, 3, 5, 5], [2, 7, 7, 97]), ([7, 7], [23, 421]),
  ([2, 2, 2, 3, 3, 3], [31, 307]), ([2, 11, 37], [2, 2, 2, 5, 223]), ([5, 5, 31], [2, 2, 2, 2, 2, 2, 2, 2, 5, 7]), ([7, 31], [3, 19, 167]),
  ([3, 7, 11], [2, 7, 7, 97]), ([167], [17, 563]), ([37], [2, 3, 3, 7, 7, 11]), ([2, 2, 5, 19], [2, 2, 2, 2, 3, 3, 5, 13]),
  ([67], [2, 7, 691]), ([5, 37], [19, 503]), ([7, 11, 19], [2, 2, 2, 3, 3, 5, 23]), ([2, 7, 19], [2, 7, 677]),
  ([2, 2, 3, 19], [31, 307]), ([2, 5, 31], [2, 2, 7, 337]), ([577], [2, 5, 7, 131]), ([5, 139], [11, 823]),
  ([2, 263], [23, 401]), ([3, 3, 19], [3, 31, 103]), ([2, 3, 3, 13], [31, 307]), ([7, 23], [3, 23, 139]),
  ([2, 3, 127], [3, 3, 3, 3, 3, 37]), ([2, 2, 2, 31], [2, 7, 7, 97]), ([2, 13, 31], [3, 19, 157]), ([3, 7, 13], [3, 29, 109]),
  ([2, 2, 2, 2, 2, 2, 19], [3, 3, 13, 73]), ([307], [13, 727]), ([3, 19], [2, 3, 3, 7, 7, 11]), ([3, 3, 31], [19, 499])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b9721 : Segment 9721 9761 := fromTable 9721 40 w9721 (by decide +kernel)

private def w9761 : Array Witness := #[
  ([73], [2, 2, 2, 7, 173]), ([2, 79], [2, 2, 7, 7, 7, 7]), ([233], [2, 5, 953]), ([5, 13], [3, 53, 61]),
  ([3, 3, 7], [2, 3, 3, 7, 7, 11]), ([2, 313], [2, 2, 5, 457]), ([5, 163], [2, 2, 2, 3, 373]), ([3, 3, 3, 7], [3, 31, 103]),
  ([2, 43], [23, 421]), ([3, 3, 7, 7], [19, 491]), ([157], [2, 11, 19, 23]), ([2, 5, 5, 7], [2, 7, 673]),
  ([2, 2, 2, 17], [23, 419]), ([2, 7, 61], [2, 2, 2, 5, 223]), ([11, 13], [2, 2, 2, 2, 2, 7, 43]), ([2, 37], [2, 3, 3, 7, 7, 11]),
  ([61], [2, 2, 7, 347]), ([2, 2, 19], [2, 3, 3, 7, 7, 11]), ([7, 13], [2, 2, 2, 7, 173]), ([3, 3, 5, 5], [3, 5, 7, 7, 13]),
  ([2, 7, 7], [23, 421]), ([5, 13], [3, 41, 79]), ([5, 19], [2, 2, 2, 7, 173]), ([2, 2, 2, 2, 3, 3, 3], [2, 2, 2, 7, 167]),
  ([2, 2, 2, 7, 7], [3, 31, 101]), ([3, 7, 11], [3, 5, 7, 7, 13]), ([5, 31], [2, 2, 2, 2, 2, 7, 43]), ([2, 3, 61], [2, 7, 673]),
  ([1153], [2, 2, 17, 127]), ([2, 3, 73], [2, 2, 2, 7, 167]), ([2, 3, 3, 43], [71, 127]), ([3, 67], [3, 23, 139]),
  ([7, 11], [2, 2, 7, 347]), ([2, 2, 3, 31], [2, 7, 673]), ([5, 71], [2, 2, 2, 2, 2, 5, 59]), ([2, 2, 3, 37], [2, 2, 2, 7, 167]),
  ([2, 2, 2, 2, 2, 5], [23, 419]), ([3, 3, 23], [3, 23, 139]), ([3, 37], [2, 2, 2, 7, 173]), ([271], [13, 733])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b9761 : Segment 9761 9801 := fromTable 9761 40 w9761 (by decide +kernel)

private def w9801 : Array Witness := #[
  ([3, 3, 3, 13], [2, 3, 3, 3, 5, 5, 7]), ([2, 2, 3, 3, 3, 3], [2, 7, 677]), ([2, 2, 2, 13], [3, 53, 61]), ([3, 5, 7], [3, 53, 61]),
  ([3, 3, 13], [2, 2, 2, 7, 173]), ([2, 3, 109], [2, 2, 2, 2, 2, 2, 11, 13]), ([2, 5, 17], [23, 419]), ([2, 67], [2, 7, 691]),
  ([3, 31], [2, 2, 7, 347]), ([103], [17, 571]), ([2, 2, 2, 2, 7], [3, 53, 61]), ([2, 2, 3, 43], [2, 2, 2, 2, 7, 83]),
  ([2, 2, 2, 127], [19, 463]), ([2, 2, 7, 11], [2, 7, 7, 97]), ([3, 3, 11], [2, 2, 7, 347]), ([2, 3, 19], [2, 3, 3, 7, 7, 11]),
  ([601], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3]), ([2, 2, 3, 3, 11], [2, 7, 673]), ([3, 337], [2, 2, 2, 3, 367]), ([2, 3, 3, 19], [2, 7, 677]),
  ([2, 2, 2, 13], [3, 41, 79]), ([3, 5, 7], [3, 41, 79]), ([3, 3, 3, 5], [2, 2, 2, 7, 173]), ([7, 137], [3, 3, 5, 197]),
  ([5, 59], [2, 5, 953]), ([13, 67], [3, 3, 5, 199]), ([3, 269], [2, 2, 5, 11, 41]), ([2, 3, 3, 7], [2, 3, 3, 7, 7, 11]),
  ([2, 2, 2, 2, 7], [3, 41, 79]), ([3, 7, 13], [19, 503]), ([3, 349], [2, 2, 2, 2, 3, 3, 61]), ([2, 2, 3, 3, 11], [2, 2, 7, 337]),
  ([13, 53], [2, 2, 2, 3, 3, 127]), ([2, 73], [2, 2, 2, 7, 173]), ([23, 29], [2, 2, 2, 2, 3, 191]), ([2, 2, 37], [2, 2, 2, 7, 173]),
  ([5, 13], [2, 2, 7, 349]), ([2, 61], [2, 2, 7, 347]), ([2, 2, 5, 7], [3, 53, 61]), ([2, 2, 31], [2, 2, 7, 347])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b9801 : Segment 9801 9841 := fromTable 9801 40 w9801 (by decide +kernel)

private def w9841 : Array Witness := #[
  ([2, 2, 3, 17], [23, 419]), ([5, 37], [3, 3, 29, 37]), ([2, 2, 2, 2, 3, 3], [3, 53, 61]), ([2, 2, 2, 73], [2, 2, 5, 463]),
  ([2, 7, 19], [3, 31, 103]), ([353], [11, 863]), ([97], [2, 3, 5, 5, 5, 13]), ([2, 2, 2, 2, 3, 3, 5], [2, 2, 2, 7, 163]),
  ([2, 2, 73], [19, 503]), ([2, 3, 3, 37], [2, 2, 2, 2, 2, 7, 41]), ([37], [2, 7, 701]), ([2, 281], [2, 5, 929]),
  ([2, 2, 2, 37], [19, 503]), ([5, 7, 13], [3, 13, 241]), ([2, 2, 3, 13], [3, 53, 61]), ([2, 5, 5, 7], [2, 7, 7, 97]),
  ([17], [2, 2, 2, 2, 3, 5, 41]), ([3, 127], [3, 3, 3, 3, 3, 3, 13]), ([2, 2, 67], [3, 23, 139]), ([3, 5, 67], [5, 7, 11, 23]),
  ([2, 2, 2, 2, 3, 3], [3, 41, 79]), ([2, 2, 7, 29], [2, 5, 5, 181]), ([3, 7, 11], [2, 2, 2, 2, 2, 7, 43]), ([3, 3, 43], [3, 3, 3, 3, 3, 3, 13]),
  ([2, 5, 31], [3, 5, 7, 7, 13]), ([2, 3, 3, 5, 11], [2, 2, 7, 317]), ([2, 2, 2, 3, 7], [3, 53, 61]), ([2, 2, 2, 2, 2, 19], [2, 2, 5, 463]),
  ([7, 17], [2, 3, 5, 5, 5, 13]), ([2, 7, 11], [2, 2, 7, 347]), ([3, 19], [2, 7, 701]), ([2, 2, 2, 2, 2], [2, 2, 2, 2, 3, 5, 41]),
  ([2, 2, 3, 13], [3, 41, 79]), ([2, 17], [2, 2, 2, 2, 3, 5, 41]), ([5, 37], [2, 3, 5, 17, 19]), ([2, 2, 2, 13], [2, 2, 7, 349]),
  ([3, 3, 7], [2, 7, 701]), ([2, 5, 19], [2, 2, 2, 7, 173]), ([2, 2, 3, 3, 5], [3, 53, 61]), ([2, 2, 2, 5], [2, 2, 2, 2, 3, 5, 41])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b9841 : Segment 9841 9881 := fromTable 9841 40 w9841 (by decide +kernel)

private def w9881 : Array Witness := #[
  ([2, 181], [3, 19, 167]), ([3, 17], [3, 29, 113]), ([2, 5, 7, 7], [3, 31, 101]), ([2, 2, 2, 2, 7], [2, 2, 7, 349]),
  ([2, 2, 2, 3, 7], [3, 41, 79]), ([3, 3, 29], [5, 5, 5, 7, 11]), ([13, 19], [2, 2, 2, 5, 241]), ([2, 2, 2, 2, 3], [2, 2, 2, 2, 3, 5, 41]),
  ([2, 5, 7, 13], [3, 41, 73]), ([2, 2, 19], [2, 7, 701]), ([2, 2, 2, 2, 3, 19], [3, 41, 73]), ([2, 2, 3, 3, 3, 5], [2, 2, 2, 7, 167]),
  ([3, 5, 37], [2, 7, 23, 29]), ([3, 7, 31], [3, 3, 13, 79]), ([2, 2, 2, 2, 2, 2], [3, 29, 113]), ([23, 37], [3, 3, 3, 5, 67]),
  ([2, 2, 3, 3, 5], [3, 41, 79]), ([2, 3, 7, 11], [2, 2, 7, 337]), ([2, 2, 17], [3, 29, 113]), ([2, 2, 3, 5], [2, 2, 2, 2, 3, 5, 41]),
  ([241], [2, 2, 3, 5, 7, 23]), ([2, 5, 13], [2, 2, 7, 349]), ([3, 3, 17], [2, 3, 5, 5, 5, 13]), ([2, 2, 2, 3, 3, 3], [2, 2, 2, 7, 173]),
  ([2, 167], [17, 563]), ([2, 2, 2, 67], [2, 5, 937]), ([197], [2, 5, 971]), ([2, 2, 3, 3, 3, 7], [2, 2, 2, 2, 2, 2, 11, 13]),
  ([2, 3, 5, 7], [3, 53, 61]), ([2, 3, 37], [2, 2, 2, 7, 173]), ([2, 2, 2, 2, 5], [3, 29, 113]), ([2, 2, 5, 7], [2, 2, 7, 349]),
  ([2, 103], [17, 571]), ([2, 3, 3, 11], [2, 2, 7, 347]), ([3, 5, 23], [2, 3, 5, 11, 29]), ([2, 2, 2, 2, 3, 3], [2, 2, 7, 349]),
  ([457], [2, 2, 5, 11, 43]), ([2, 11, 13], [2, 2, 2, 2, 2, 7, 43]), ([5, 7], [2, 2, 7, 353]), ([5, 5, 41], [3, 5, 593])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b9881 : Segment 9881 9921 := fromTable 9881 40 w9881 (by decide +kernel)

private def w9921 : Array Witness := #[
  ([2, 3, 3, 19], [3, 31, 103]), ([2, 2, 3, 3, 3], [2, 7, 701]), ([3, 13], [2, 2, 7, 353]), ([2, 257], [2, 5, 941]),
  ([13, 29], [2, 2, 7, 11, 31]), ([163], [13, 751]), ([2, 2, 2, 2, 2, 3], [3, 29, 113]), ([2, 3, 19], [2, 7, 701]),
  ([3, 3, 5], [2, 2, 7, 353]), ([3, 67], [3, 3, 23, 47]), ([2, 7, 43], [19, 491]), ([373], [11, 11, 79]),
  ([2, 3, 17], [3, 29, 113]), ([73], [3, 19, 173]), ([37], [2, 7, 7, 101]), ([2, 2, 13], [2, 2, 7, 353]),
  ([2, 2, 5, 19], [19, 503]), ([2, 2, 2, 2, 23], [2, 3, 5, 11, 29]), ([13], [2, 7, 709]), ([2, 2, 2, 7], [2, 2, 7, 353]),
  ([2, 2, 2, 2, 2, 19], [3, 3, 17, 61]), ([3, 5, 19], [3, 3, 29, 37]), ([19, 53], [2, 2, 2, 1117]), ([2, 97], [2, 3, 5, 5, 5, 13]),
  ([3, 5, 13], [2, 3, 5, 5, 5, 13]), ([13, 43], [3, 3, 7, 149]), ([3, 7], [2, 7, 709]), ([2, 3, 3, 3, 17], [2, 3, 5, 7, 43]),
  ([2, 2, 73], [3, 3, 29, 37]), ([2, 5, 79], [2, 2, 2, 5, 229]), ([2, 2, 2, 3, 5], [3, 29, 113]), ([2, 13], [2, 7, 709]),
  ([2, 2, 2, 37], [3, 3, 29, 37]), ([2, 2, 7], [2, 7, 709]), ([3, 19], [2, 7, 7, 101]), ([2, 2, 2, 3, 3], [2, 2, 7, 353]),
  ([2, 3, 3, 3, 7], [3, 31, 103]), ([2, 2, 2, 2, 13], [2, 3, 5, 5, 5, 13]), ([7, 37], [2, 2, 5, 5, 97]), ([2, 19, 23], [2, 7, 11, 59])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b9921 : Segment 9921 9961 := fromTable 9921 40 w9921 (by decide +kernel)

private def w9961 : Array Witness := #[
  ([3, 3, 7], [2, 7, 7, 101]), ([2, 2, 3, 3], [2, 7, 709]), ([3, 7, 13], [2, 3, 5, 17, 19]), ([2, 2, 7, 67], [2, 2, 2, 3, 337]),
  ([5, 61], [2, 2, 3, 5, 7, 23]), ([3, 3, 97], [3, 7, 433]), ([3, 109], [2, 2, 2, 5, 241]), ([2, 3, 7], [2, 7, 709]),
  ([2, 2, 2, 43], [5, 5, 5, 7, 11]), ([7, 37], [3, 3, 13, 83]), ([2, 3, 3, 3, 3], [17, 577]), ([2, 37], [2, 7, 7, 101]),
  ([3, 3, 37], [2, 2, 2, 5, 241]), ([2, 2, 19], [2, 7, 7, 101]), ([3, 5, 19], [2, 3, 5, 17, 19]), ([7, 367], [3, 3, 823]),
  ([3, 109], [2, 5, 5, 193]), ([3, 3, 13], [3, 19, 173]), ([3, 103], [2, 5, 967]), ([5, 193], [3, 5, 601]),
  ([5, 67], [2, 7, 13, 53]), ([2, 3, 5, 7], [2, 2, 7, 349]), ([7, 37], [2, 2, 11, 13, 17]), ([3, 3, 5, 13], [3, 13, 241]),
  ([5, 5, 13], [2, 2, 3, 5, 7, 23]), ([2, 2, 2, 37], [2, 3, 5, 17, 19]), ([2, 2, 2, 3, 3, 7], [3, 29, 109]), ([2, 7, 17], [2, 3, 5, 5, 5, 13]),
  ([2, 2, 2, 2, 3, 3, 3], [19, 503]), ([233], [11, 887]), ([3, 3, 3, 13], [2, 2, 2, 5, 241]), ([7, 29], [3, 13, 251]),
  ([2, 3, 67], [3, 23, 139]), ([2, 2, 2, 2, 19], [2, 3, 5, 17, 19]), ([2, 3, 73], [19, 503]), ([103], [13, 761]),
  ([97], [2, 2, 3, 3, 5, 5, 11]), ([2, 3, 61], [2, 2, 2, 2, 2, 7, 43]), ([13, 53], [2, 5, 7, 7, 19]), ([199], [3, 3, 3, 3, 11, 11])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b9961 : Segment 9961 10001 := fromTable 9961 40 w9961 (by decide +kernel)

private def w10001 : Array Witness := #[
  ([3, 3, 3, 13], [2, 5, 5, 193]), ([2, 2, 2, 59], [2, 5, 953]), ([5, 7], [2, 2, 2, 2, 7, 89]), ([5, 43], [3, 13, 251]),
  ([5, 47], [2, 5, 977]), ([2, 2, 3, 3, 3], [2, 7, 7, 101]), ([3, 13], [2, 2, 2, 2, 7, 89]), ([2, 2, 2, 71], [2, 2, 2, 2, 2, 5, 59]),
  ([2, 2, 37], [3, 19, 173]), ([2, 2, 5, 13], [2, 3, 5, 5, 5, 13]), ([2, 3, 7, 19], [3, 37, 83]), ([2, 3, 19], [2, 7, 7, 101]),
  ([3, 3, 5], [2, 2, 2, 2, 7, 89]), ([7, 43], [11, 883]), ([3, 5, 29], [2, 2, 5, 479]), ([2, 997], [2, 3, 7, 191]),
  ([7, 37], [2, 7, 17, 41]), ([1009], [3, 3, 7, 11, 13]), ([7, 17], [2, 2, 3, 3, 5, 5, 11]), ([2, 2, 13], [2, 2, 2, 2, 7, 89]),
  ([2, 2, 7, 13], [3, 3, 29, 37]), ([5, 127], [3, 3, 7, 149]), ([2, 2, 3, 3, 3, 5], [3, 29, 109]), ([2, 2, 2, 7], [2, 2, 2, 2, 7, 89]),
  ([2, 2, 3, 3, 13], [19, 503]), ([2, 233], [2, 2, 2, 5, 239]), ([3, 109], [2, 2, 5, 5, 97]), ([2, 2, 3, 3, 11], [2, 2, 2, 2, 2, 7, 43]),
  ([3, 3, 41], [2, 2, 3, 5, 7, 23]), ([2, 2, 2, 5, 7], [2, 3, 5, 5, 5, 13]), ([3, 97], [2, 2, 5, 487]), ([2, 2, 113], [2, 2, 5, 479]),
  ([3, 3, 37], [2, 2, 5, 5, 97]), ([5, 7, 7], [3, 13, 251]), ([193], [2, 7, 19, 37]), ([13, 31], [3, 13, 13, 19]),
  ([2, 97], [3, 17, 193]), ([2, 5, 7], [2, 2, 2, 2, 7, 89]), ([3, 7, 19], [2, 2, 2, 5, 241]), ([2, 2, 2, 3, 3], [2, 2, 2, 2, 7, 89])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b10001 : Segment 10001 10041 := fromTable 10001 40 w10001 (by decide +kernel)

private def w10041 : Array Witness := #[
  ([23, 61], [2, 7, 617]), ([2, 2, 3, 3, 3, 3, 3], [2, 5, 907]), ([2, 7, 13], [3, 19, 173]), ([3, 3, 37], [3, 3, 13, 83]),
  ([5, 7, 11], [2, 2, 3, 5, 7, 23]), ([2, 3, 13], [2, 2, 2, 2, 7, 89]), ([2, 3, 3, 5, 7], [3, 43, 73]), ([13, 67], [3, 7, 19, 23]),
  ([3, 7, 19], [2, 5, 5, 193]), ([3, 3, 29], [3, 13, 251]), ([2, 5, 19], [3, 19, 173]), ([2, 2, 3, 7], [2, 2, 2, 2, 7, 89]),
  ([3, 3, 17], [2, 2, 3, 3, 5, 5, 11]), ([2, 2, 7, 13], [2, 3, 5, 17, 19]), ([3, 3, 3, 3, 5], [2, 5, 5, 193]), ([2, 3, 3, 17], [2, 3, 5, 5, 5, 13]),
  ([3, 3, 37], [2, 2, 11, 13, 17]), ([2, 3, 3, 5], [2, 2, 2, 2, 7, 89]), ([2, 3, 5, 5, 5], [3, 29, 107]), ([2, 5, 37], [2, 3, 5, 17, 19]),
  ([2, 2, 2, 2, 2, 2, 5], [3, 17, 191]), ([2, 2, 2, 3, 13], [2, 3, 5, 5, 5, 13]), ([193], [2, 3, 5, 7, 47]), ([2, 691], [2, 3, 1447]),
  ([2, 307], [13, 727]), ([7, 79], [3, 3, 7, 151]), ([157], [2, 5, 991]), ([2, 337], [2, 7, 11, 61]),
  ([5, 241], [2, 2, 2, 2, 2, 277]), ([2, 2, 5, 19], [2, 3, 5, 17, 19]), ([2, 271], [13, 733]), ([2, 2, 349], [2, 2, 3, 3, 241]),
  ([2, 2, 5, 37], [3, 3, 17, 61]), ([2, 5, 103], [2, 2, 7, 17, 19]), ([3, 3, 3, 13], [2, 2, 11, 13, 17]), ([2, 2, 109], [2, 2, 2, 5, 241]),
  ([2, 2, 2, 3, 3, 3], [3, 19, 173]), ([3, 3, 3, 3], [13, 769]), ([13, 13], [2, 5, 991]), ([31], [13, 773])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b10041 : Segment 10041 10081 := fromTable 10041 40 w10041 (by decide +kernel)

private def w10081 : Array Witness := #[
  ([2, 7, 17], [3, 17, 193]), ([2, 2, 103], [2, 5, 967]), ([2, 3, 37], [3, 19, 173]), ([2, 3, 7, 29], [2, 11, 13, 31]),
  ([3, 109], [2, 7, 17, 41]), ([2, 2, 2, 2, 3, 7], [2, 3, 5, 5, 5, 13]), ([3, 89], [2, 2, 5, 491]), ([2, 3, 79], [2, 11, 19, 23]),
  ([2, 2, 3, 19], [3, 19, 173]), ([409], [3, 7, 461]), ([13, 17], [2, 3, 5, 7, 47]), ([3, 409], [3, 3, 5, 197]),
  ([3, 3, 37], [2, 2, 2, 2, 2, 5, 61]), ([2, 97], [2, 2, 3, 3, 5, 5, 11]), ([3, 5, 13], [2, 2, 3, 3, 5, 5, 11]), ([2, 3, 151], [2, 5, 919]),
  ([3, 7, 17], [2, 2, 5, 487]), ([3, 17], [3, 17, 197]), ([2, 103], [13, 761]), ([3, 3, 43], [11, 883]),
  ([2, 2, 3, 37], [3, 3, 29, 37]), ([5, 113], [3, 11, 17, 17]), ([13, 19], [2, 2, 2, 2, 2, 2, 2, 7, 11]), ([2, 197], [2, 5, 971]),
  ([3, 3, 3, 3, 5], [2, 2, 5, 5, 97]), ([2, 3, 13, 17], [2, 2, 5, 439]), ([157], [2, 5, 5, 199]), ([2, 2, 2, 2, 13], [2, 2, 3, 3, 5, 5, 11]),
  ([3, 3, 3, 13], [2, 7, 17, 41]), ([139], [13, 13, 59]), ([2, 31], [13, 773]), ([2, 2, 2, 211], [2, 2, 2, 3, 3, 3, 3, 13]),
  ([2, 2, 3, 3, 7], [3, 19, 173]), ([2, 3, 149], [2, 2, 5, 461]), ([2, 2, 17], [3, 17, 197]), ([3, 3, 3, 3, 5], [3, 3, 13, 83]),
  ([3, 89], [2, 5, 5, 197]), ([1303], [5, 41, 43]), ([13, 13], [2, 5, 5, 199]), ([97], [3, 13, 257])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b10081 : Segment 10081 10121 := fromTable 10081 40 w10081 (by decide +kernel)

private def w10121 : Array Witness := #[
  ([601], [2, 2, 2, 2, 5, 7, 17]), ([2, 2, 2, 2, 3, 3, 3], [2, 3, 5, 17, 19]), ([2, 2, 2, 5, 7], [3, 17, 193]), ([2, 2, 2, 2, 2, 7], [2, 2, 3, 3, 5, 5, 11]),
  ([2, 2, 2, 2, 2, 2, 2, 3], [3, 17, 191]), ([37], [3, 3, 19, 59]), ([2, 2, 2, 2, 5], [3, 17, 197]), ([2, 2, 97], [2, 2, 5, 487]),
  ([3, 3, 3, 3, 5], [2, 2, 11, 13, 17]), ([2, 5, 139], [2, 2, 5, 19, 23]), ([2, 3, 3, 3, 5], [3, 19, 173]), ([2, 2, 3, 151], [2, 2, 2, 2, 2, 2, 2, 5, 13]),
  ([3, 97], [2, 7, 19, 37]), ([113], [11, 911]), ([5, 103], [2, 2, 5, 13, 37]), ([2, 2, 109], [2, 2, 5, 5, 97]),
  ([137], [2, 2, 2, 2, 5, 5, 5, 5]), ([7, 23], [11, 907]), ([157], [2, 7, 23, 31]), ([2, 3, 5, 13], [2, 3, 5, 5, 5, 13]),
  ([2, 2, 3, 43], [5, 5, 5, 7, 11]), ([7, 17], [3, 13, 257]), ([2, 2, 2, 2, 2, 3], [3, 17, 197]), ([2, 13, 19], [2, 5, 5, 193]),
  ([3, 5, 43], [2, 2, 5, 5, 5, 19]), ([3, 19], [3, 3, 19, 59]), ([3, 79], [2, 5, 991]), ([2, 2, 2, 61], [2, 2, 3, 5, 7, 23]),
  ([2, 3, 17], [3, 17, 197]), ([2, 5, 59], [2, 2, 2, 5, 239]), ([13, 13], [2, 7, 23, 31]), ([3, 3, 7], [3, 3, 19, 59]),
  ([13, 163], [2, 3, 13, 103]), ([3, 3, 7, 7], [11, 883]), ([5, 37], [2, 5, 997]), ([2, 2, 2, 2, 2, 13], [2, 2, 5, 487]),
  ([3, 7, 19], [2, 7, 17, 41]), ([2, 2, 3, 3, 13], [2, 3, 5, 17, 19]), ([2, 3, 3, 3, 3], [13, 769]), ([109], [19, 23, 23])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b10121 : Segment 10121 10161 := fromTable 10121 40 w10121 (by decide +kernel)

private def w10161 : Array Witness := #[
  ([3, 97], [2, 3, 5, 7, 47]), ([2, 3, 137], [2, 2, 5, 467]), ([2, 37], [3, 3, 19, 59]), ([2, 277], [2, 5, 31, 31]),
  ([2, 2, 19], [3, 3, 19, 59]), ([5, 29], [11, 911]), ([2, 2, 2, 3, 5], [3, 17, 197]), ([2, 7, 37], [2, 5, 5, 193]),
  ([11, 109], [2, 3, 5, 13, 23]), ([2, 2, 3, 5, 7], [2, 3, 5, 5, 5, 13]), ([19, 31], [2, 3, 1597]), ([2, 2, 7, 19], [2, 2, 2, 5, 241]),
  ([2, 3, 3, 7, 7], [3, 19, 163]), ([2, 337], [2, 2, 5, 5, 5, 19]), ([23, 31], [2, 3, 19, 83]), ([3, 3, 17], [3, 13, 257]),
  ([137], [2, 2, 2, 5, 251]), ([3, 67], [11, 907]), ([7, 37], [2, 2, 2, 2, 2, 2, 5, 31]), ([2, 2, 2, 5, 7], [2, 2, 3, 3, 5, 5, 11]),
  ([2, 2, 2, 7, 7], [3, 13, 251]), ([73], [11, 919]), ([3, 109], [2, 2, 2, 2, 2, 2, 2, 7, 11]), ([7, 19], [19, 23, 23]),
  ([3, 5, 5, 7], [2, 2, 3, 5, 7, 23]), ([13, 67], [3, 3, 3, 3, 5, 23]), ([3, 79], [2, 5, 5, 199]), ([2, 2, 2, 2, 2, 3, 3], [2, 2, 3, 3, 5, 5, 11]),
  ([3, 73], [2, 5, 997]), ([523], [7, 1381]), ([11, 61], [2, 2, 2, 2, 5, 7, 17]), ([7, 67], [3, 7, 463]),
  ([3, 5, 43], [2, 2, 7, 11, 31]), ([2, 2, 109], [2, 7, 17, 41]), ([3, 5, 23], [2, 5, 5, 197]), ([2, 2, 109], [2, 2, 2, 2, 2, 5, 61]),
  ([2, 2, 3, 3, 3], [3, 3, 19, 59]), ([19, 37], [3, 3, 5, 211]), ([3, 73], [2, 2, 5, 499]), ([7, 13], [11, 919])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b10161 : Segment 10161 10201 := fromTable 10161 40 w10161 (by decide +kernel)

private def w10201 : Array Witness := #[
  ([5, 7], [2, 13, 17, 23]), ([7, 29], [3, 3, 11, 101]), ([2, 3, 19], [3, 3, 19, 59]), ([5, 19], [11, 919]),
  ([3, 13], [2, 13, 17, 23]), ([2, 3, 3, 17], [2, 2, 3, 3, 5, 5, 11]), ([3, 3, 3, 13], [2, 2, 2, 2, 2, 2, 2, 7, 11]), ([3, 409], [7, 1283]),
  ([2, 2, 3, 73], [3, 3, 17, 61]), ([2, 2, 2, 2, 2, 3, 3, 5], [2, 5, 877]), ([3, 3, 5], [2, 13, 17, 23]), ([2, 2, 2, 3, 13], [2, 2, 3, 3, 5, 5, 11]),
  ([17, 19], [2, 5, 23, 43]), ([5, 43], [3, 3, 11, 101]), ([2, 3, 3, 7], [3, 3, 19, 59]), ([2, 2, 7, 17], [2, 2, 5, 487]),
  ([17], [2, 2, 2, 3, 5, 5, 17]), ([2, 2, 13], [2, 13, 17, 23]), ([3, 79], [2, 7, 23, 31]), ([3, 37], [11, 919]),
  ([2, 2, 2, 2, 2, 3, 5], [3, 17, 191]), ([2, 2, 2, 7], [2, 13, 17, 23]), ([2, 233], [11, 887]), ([2, 157], [2, 5, 991]),
  ([5, 127], [2, 5, 7, 137]), ([3, 3, 13], [11, 919]), ([3, 7, 17], [2, 3, 5, 7, 47]), ([2, 193], [2, 7, 19, 37]),
  ([2, 2, 2, 59], [11, 887]), ([2, 2, 97], [2, 7, 19, 37]), ([2, 2, 2, 2, 13], [3, 13, 257]), ([2, 2, 2, 2, 2], [2, 2, 2, 3, 5, 5, 17]),
  ([11, 13], [2, 5, 1009]), ([2, 17], [2, 2, 2, 3, 5, 5, 17]), ([13, 53], [2, 3, 37, 43]), ([2, 5, 7], [2, 13, 17, 23]),
  ([3, 43], [2, 2, 7, 19, 19]), ([2, 2, 2, 3, 3], [2, 13, 17, 23]), ([2, 3, 127], [3, 3, 3, 3, 3, 3, 13]), ([2, 2, 2, 5], [2, 2, 2, 3, 5, 5, 17])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b10201 : Segment 10201 10241 := fromTable 10201 40 w10201 (by decide +kernel)

private def w10241 : Array Witness := #[
  ([5, 13, 13], [2, 2, 3, 3, 3, 3, 29]), ([23], [11, 929]), ([113], [2, 5, 1013]), ([2, 3, 13], [2, 13, 17, 23]),
  ([3, 5, 7], [2, 2, 3, 5, 13, 13]), ([397], [3, 7, 7, 67]), ([2, 2, 2, 2, 2, 7], [3, 13, 257]), ([2, 2, 2, 2, 3], [2, 2, 2, 3, 5, 5, 17]),
  ([2, 139], [13, 13, 59]), ([2, 2, 3, 7], [2, 13, 17, 23]), ([2, 3, 5, 17], [3, 17, 191]), ([2, 2, 2, 2, 7], [2, 2, 3, 5, 13, 13]),
  ([2, 2, 2, 29], [11, 911]), ([2, 13, 19], [2, 2, 2, 2, 2, 5, 61]), ([2, 73], [11, 919]), ([2, 3, 3, 5], [2, 13, 17, 23]),
  ([2, 2, 37], [11, 919]), ([2, 2, 97], [2, 3, 5, 7, 47]), ([13, 47], [2, 2, 2, 2, 3, 3, 67]), ([2, 2, 3, 5], [2, 2, 2, 3, 5, 5, 17]),
  ([2, 2, 2, 19], [11, 919]), ([2, 2, 73], [2, 5, 997]), ([2, 2, 3, 5, 7], [3, 17, 193]), ([7, 19], [3, 11, 307]),
  ([2, 23], [11, 929]), ([2, 2, 2, 37], [2, 5, 997]), ([13, 107], [2, 2, 7, 317]), ([17, 37], [3, 3, 3, 3, 7, 17]),
  ([2, 109], [19, 23, 23]), ([2, 5, 13], [2, 2, 3, 5, 13, 13]), ([3, 3, 3, 13], [2, 2, 2, 2, 2, 2, 5, 31]), ([2, 2, 73], [2, 2, 5, 499]),
  ([3, 61], [2, 5, 1009]), ([2, 137], [2, 2, 2, 2, 5, 5, 5, 5]), ([5, 29], [2, 5, 1013]), ([2, 2, 2, 37], [2, 2, 5, 499]),
  ([7, 89], [2, 3, 1609]), ([2, 7, 37], [2, 2, 2, 2, 2, 5, 61]), ([2, 5, 7, 7], [3, 13, 251]), ([2, 2, 5, 7], [2, 2, 3, 5, 13, 13])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b10241 : Segment 10241 10281 := fromTable 10241 40 w10241 (by decide +kernel)

private def w10281 : Array Witness := #[
  ([919], [2, 31, 151]), ([2, 2, 2, 3, 43], [2, 5, 5, 5, 37]), ([2, 2, 5, 13], [3, 13, 257]), ([2, 2, 2, 2, 3, 3], [2, 2, 3, 5, 13, 13]),
  ([3, 3, 5, 7], [2, 5, 997]), ([2, 2, 2, 2, 2, 13], [2, 3, 5, 7, 47]), ([2, 3, 3, 5, 7], [3, 3, 29, 37]), ([2, 13, 13], [2, 5, 5, 199]),
  ([409], [2, 2, 2, 5, 13, 19]), ([2, 3, 5, 13], [2, 2, 3, 3, 5, 5, 11]), ([101], [2, 5, 1019]), ([5, 7], [3, 13, 263]),
  ([797], [2, 2, 2, 1187]), ([13, 31], [3, 3, 7, 157]), ([3, 3, 5, 7], [2, 2, 5, 499]), ([3, 13], [3, 13, 263]),
  ([5, 5, 7, 7], [2, 2, 2, 2, 3, 3, 3, 3, 7]), ([2, 2, 79], [2, 7, 23, 31]), ([2, 5, 19], [11, 919]), ([2, 2, 2, 2, 5, 7], [2, 2, 5, 487]),
  ([2, 541], [3, 7, 439]), ([3, 3, 5], [3, 13, 263]), ([11, 13], [2, 2, 2, 2, 5, 127]), ([2, 2, 7, 7], [2, 2, 7, 19, 19]),
  ([2, 2, 3, 43], [3, 13, 251]), ([109], [3, 3, 11, 103]), ([97], [2, 5, 1021]), ([2, 2, 2, 3, 7], [2, 2, 3, 5, 13, 13]),
  ([2, 2, 13], [3, 13, 263]), ([2, 2, 5, 23], [2, 5, 5, 197]), ([281], [2, 5, 17, 59]), ([2, 13, 17], [2, 3, 5, 7, 47]),
  ([2, 2, 2, 7], [3, 13, 263]), ([2, 137], [2, 2, 2, 5, 251]), ([5, 5, 5], [2, 5, 1019]), ([2, 2, 2, 2, 2, 2, 2, 2], [2, 2, 5, 503]),
  ([2, 7, 19], [19, 23, 23]), ([7, 61], [3, 3, 7, 157]), ([3, 7, 19], [2, 2, 2, 2, 2, 2, 5, 31]), ([2, 2, 3, 3, 5], [2, 2, 3, 5, 13, 13])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b10281 : Segment 10281 10321 := fromTable 10281 40 w10281 (by decide +kernel)

private def w10321 : Array Witness := #[
  ([3, 7, 11], [2, 5, 1009]), ([2, 3, 97], [2, 2, 5, 487]), ([3, 7, 7, 7], [2, 3, 1549]), ([2, 2, 3, 3, 19], [2, 2, 2, 5, 241]),
  ([2, 2, 2, 3, 3, 3], [11, 919]), ([3, 3, 67], [3, 7, 463]), ([2, 5, 7], [3, 13, 263]), ([2, 3, 3, 3, 23], [2, 7, 11, 59]),
  ([2, 2, 2, 3, 3], [3, 13, 263]), ([7, 19], [3, 3, 11, 103]), ([2, 3, 37], [11, 919]), ([2, 2, 2, 2, 17], [2, 2, 5, 503]),
  ([2, 5, 73], [3, 3, 11, 97]), ([2, 2, 61], [2, 5, 1009]), ([2, 3, 13], [3, 13, 263]), ([2, 3, 7, 23], [2, 5, 937]),
  ([2, 2, 3, 19], [11, 919]), ([2, 2, 2, 31], [2, 5, 1009]), ([5, 7], [2, 2, 2, 2, 2, 2, 7, 23]), ([2, 5, 37], [2, 5, 997]),
  ([2, 2, 3, 7], [3, 13, 263]), ([2, 3, 3, 3, 13], [2, 2, 2, 5, 241]), ([3, 13], [2, 2, 2, 2, 2, 2, 7, 23]), ([2, 2, 7, 13], [2, 2, 5, 499]),
  ([5, 7, 13], [2, 5, 23, 43]), ([2, 2, 7, 17], [2, 3, 5, 7, 47]), ([2, 3, 3, 5], [3, 13, 263]), ([2, 2, 2, 3, 3, 3, 3], [2, 2, 5, 5, 97]),
  ([3, 3, 5], [2, 2, 2, 2, 2, 2, 7, 23]), ([2, 3, 5, 7], [2, 2, 3, 5, 13, 13]), ([2, 17, 37], [3, 7, 433]), ([463], [11, 29, 31]),
  ([3, 7, 13], [2, 2, 2, 2, 2, 3, 3, 5, 7]), ([2, 3, 89], [2, 2, 5, 491]), ([5, 23], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5]), ([2, 2, 13], [2, 2, 2, 2, 2, 2, 7, 23]),
  ([2, 2, 181], [3, 13, 13, 19]), ([397], [7, 1423]), ([2, 2, 2, 2, 3, 7], [3, 13, 257]), ([2, 2, 2, 7], [2, 2, 2, 2, 2, 2, 7, 23])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b10321 : Segment 10321 10361 := fromTable 10321 40 w10321 (by decide +kernel)

private def w10361 : Array Witness := #[
  ([2, 2, 3, 3, 7], [11, 919]), ([2, 2, 2, 29], [2, 5, 1013]), ([3, 3, 17], [2, 5, 1021]), ([5, 37], [3, 3, 3, 13, 29]),
  ([3, 5, 19], [2, 2, 2, 2, 2, 3, 3, 5, 7]), ([2, 3, 43], [2, 2, 7, 19, 19]), ([5, 5, 7], [2, 2, 2, 2, 7, 7, 13]), ([3, 3, 19], [3, 3, 11, 103]),
  ([89], [2, 2, 2, 5, 257]), ([2, 2, 2, 2, 2, 2, 3, 5], [2, 5, 941]), ([3, 7, 7, 7], [2, 3, 3, 3, 173]), ([2, 2, 73], [2, 2, 2, 2, 2, 3, 3, 5, 7]),
  ([3, 3, 3, 29], [2, 5, 7, 137]), ([2, 5, 7], [2, 2, 2, 2, 2, 2, 7, 23]), ([3, 61], [2, 2, 2, 2, 7, 7, 13]), ([2, 2, 2, 3, 3], [2, 2, 2, 2, 2, 2, 7, 23]),
  ([11, 13], [2, 7, 17, 43]), ([2, 3, 109], [2, 2, 11, 13, 17]), ([2, 3, 3, 3, 5], [11, 919]), ([2, 2, 2, 2, 2, 2, 5], [2, 2, 5, 503]),
  ([5, 5, 7, 7], [2, 2, 3, 7, 109]), ([2, 3, 13], [2, 2, 2, 2, 2, 2, 7, 23]), ([3, 3, 17], [2, 3, 5, 11, 31]), ([2, 2, 2, 2, 19], [2, 2, 2, 2, 2, 3, 3, 5, 7]),
  ([3, 3, 5, 5], [2, 2, 2, 2, 5, 127]), ([3, 3, 3, 7], [3, 3, 11, 103]), ([137], [2, 5, 5, 5, 41]), ([2, 2, 3, 7], [2, 2, 2, 2, 2, 2, 7, 23]),
  ([5, 31], [2, 7, 17, 43]), ([2, 2, 2, 5, 13], [2, 3, 5, 7, 47]), ([3, 7, 11], [2, 2, 2, 2, 5, 127]), ([2, 101], [2, 5, 1019]),
  ([2, 3, 3, 19], [19, 23, 23]), ([5, 13], [3, 11, 313]), ([5, 23], [2, 2, 2, 5, 257]), ([2, 2, 3, 3, 3, 7], [2, 2, 2, 5, 241]),
  ([97], [2, 2, 5, 5, 103]), ([3, 73], [3, 3, 3, 13, 29]), ([5, 5, 43], [2, 2, 3, 3, 7, 37]), ([2, 5, 31], [2, 5, 1009])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b10361 : Segment 10361 10401 := fromTable 10361 40 w10361 (by decide +kernel)

private def w10401 : Array Witness := #[
  ([3, 17, 19], [2, 2, 2, 3, 3, 131]), ([2, 3, 7, 7], [2, 2, 7, 19, 19]), ([73], [2, 5, 1033]), ([2, 97], [2, 5, 1021]),
  ([3, 5, 13], [2, 5, 1021]), ([2, 2, 2, 3, 3, 3, 3], [2, 7, 17, 41]), ([2, 2, 2, 2, 3, 3, 7], [3, 13, 241]), ([2, 2, 2, 31], [2, 2, 2, 2, 5, 127]),
  ([5, 5, 7], [2, 7, 17, 43]), ([3, 5, 101], [3, 5, 593]), ([5, 7, 43], [2, 61, 73]), ([2, 2, 2, 2, 3, 3, 3], [2, 2, 5, 499]),
  ([2, 3, 5, 13], [3, 13, 257]), ([2, 2, 3, 37], [2, 5, 997]), ([2, 109], [3, 3, 11, 103]), ([3, 3, 7, 13], [3, 7, 457]),
  ([3, 61], [2, 7, 17, 43]), ([2, 89], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5]), ([7, 17], [2, 2, 5, 5, 103]), ([2, 5, 29], [2, 5, 1013]),
  ([7, 13], [2, 5, 1033]), ([349], [7, 1439]), ([3, 7, 11], [2, 2, 2, 2, 7, 7, 13]), ([2, 2, 2, 23], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5]),
  ([5, 19], [2, 5, 1033]), ([2, 2, 2, 3, 19], [2, 5, 997]), ([7, 11, 17], [2, 47, 97]), ([3, 17, 23], [3, 5, 617]),
  ([2, 3, 3, 3, 7], [19, 23, 23]), ([7, 67], [7, 1423]), ([3, 269], [2, 2, 2, 3, 401]), ([577], [3, 3, 3, 5, 73]),
  ([2, 2, 2, 13], [3, 11, 313]), ([3, 5, 7], [3, 11, 313]), ([577], [2, 3, 31, 53]), ([2, 2, 61], [2, 2, 2, 2, 7, 7, 13]),
  ([3, 3, 5, 5, 5], [2, 2, 2, 2, 2, 3, 97]), ([2, 2, 2, 2, 13], [2, 3, 5, 11, 31]), ([19, 29], [2, 2, 2, 2, 2, 3, 103]), ([2, 2, 2, 31], [2, 2, 2, 2, 7, 7, 13])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b10401 : Segment 10401 10441 := fromTable 10401 40 w10401 (by decide +kernel)

private def w10441 : Array Witness := #[
  ([3, 37], [2, 5, 1033]), ([2, 2, 3, 3, 19], [2, 7, 17, 41]), ([2, 2, 3, 5, 7], [3, 13, 257]), ([2, 2, 7, 13], [2, 2, 2, 2, 2, 3, 3, 5, 7]),
  ([5, 31], [2, 3, 5, 7, 7, 7]), ([2, 11, 13], [2, 2, 2, 2, 5, 127]), ([3, 3, 13], [2, 5, 1033]), ([2, 7, 17], [2, 5, 1021]),
  ([3, 3, 7, 17], [2, 3, 3, 521]), ([2, 5, 37], [2, 2, 2, 2, 2, 3, 3, 5, 7]), ([61], [2, 5, 1039]), ([3, 7, 13], [3, 3, 3, 13, 29]),
  ([3, 3, 17], [2, 2, 5, 5, 103]), ([2, 2, 2, 2, 2, 7], [2, 3, 5, 11, 31]), ([2, 2, 3, 3, 3, 3], [3, 11, 307]), ([2, 3, 61], [2, 5, 1009]),
  ([7, 83], [2, 2, 3, 823]), ([2, 89], [2, 2, 2, 5, 257]), ([2, 5, 13], [3, 11, 313]), ([2, 2, 5, 19], [2, 2, 2, 2, 2, 3, 3, 5, 7]),
  ([3, 421], [2, 3, 3, 7, 73]), ([2, 2, 3, 31], [2, 5, 1009]), ([2, 7, 19], [3, 3, 11, 103]), ([2, 2, 2, 23], [2, 2, 2, 5, 257]),
  ([3, 3, 3, 5], [2, 5, 1033]), ([2, 2, 2, 2, 3, 13], [2, 7, 19, 37]), ([7, 11], [2, 5, 1039]), ([2, 7, 17], [2, 3, 5, 11, 31]),
  ([2, 2, 5, 7], [3, 11, 313]), ([2, 5, 23], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5]), ([2, 2, 73], [3, 3, 3, 13, 29]), ([2, 2, 2, 151], [2, 2, 2, 2, 3, 193]),
  ([2, 2, 2, 2, 3, 3], [3, 11, 313]), ([5, 97], [7, 1427]), ([157], [2, 7, 11, 67]), ([3, 5], [3, 11, 317]),
  ([2, 2, 2, 2], [3, 11, 317]), ([2, 2, 37], [2, 5, 1033]), ([3, 277], [2, 2, 2, 2, 3, 3, 67]), ([2, 2, 3, 3, 3, 7], [2, 2, 11, 13, 17])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b10441 : Segment 10441 10481 := fromTable 10441 40 w10441 (by decide +kernel)

private def w10481 : Array Witness := #[
  ([2, 2, 5], [3, 11, 317]), ([2, 2, 2, 19], [2, 5, 1033]), ([3, 31], [2, 5, 1039]), ([2, 2, 2, 3, 3, 7], [2, 2, 5, 499]),
  ([2, 2, 2, 3], [3, 11, 317]), ([2, 2, 3, 3, 11], [2, 5, 1009]), ([13, 13], [2, 7, 11, 67]), ([19, 19], [13, 19, 41]),
  ([3, 3, 11], [2, 5, 1039]), ([2, 2, 5, 13], [2, 3, 5, 11, 31]), ([2, 3, 5], [3, 11, 317]), ([5, 5, 19], [3, 3, 3, 7, 53]),
  ([13, 53], [2, 2, 3, 19, 43]), ([2, 97], [2, 2, 5, 5, 103]), ([3, 5, 13], [2, 2, 5, 5, 103]), ([2, 2, 2, 13, 13], [2, 2, 2, 3, 3, 127]),
  ([2, 2, 2, 3, 7], [3, 11, 313]), ([2, 2, 2, 2, 2, 3, 3], [2, 5, 1021]), ([17, 31], [2, 2, 3, 3, 277]), ([2, 2, 7, 11], [2, 2, 2, 2, 7, 7, 13]),
  ([7, 7, 13], [2, 2, 2, 3, 3, 137]), ([2, 5, 31], [2, 2, 2, 2, 7, 7, 13]), ([3, 269], [2, 2, 2, 2, 2, 3, 101]), ([2, 2, 2, 3, 3, 3, 3], [2, 2, 2, 2, 2, 2, 2, 7, 11]),
  ([13, 41], [2, 2, 3, 3, 277]), ([3, 3, 109], [3, 5, 5, 127]), ([3, 29], [2, 2, 5, 521]), ([2, 2, 2, 2, 13], [2, 2, 5, 5, 103]),
  ([2, 2, 3, 3, 5], [3, 11, 313]), ([2, 5, 23], [2, 2, 2, 5, 257]), ([7, 151], [2, 29, 163]), ([2, 61], [2, 5, 1039]),
  ([2, 5, 7, 13], [3, 3, 11, 97]), ([2, 2, 31], [2, 5, 1039]), ([3, 3, 5, 5], [2, 3, 5, 7, 7, 7]), ([2, 2, 3, 23], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5]),
  ([2, 397], [3, 7, 463]), ([2, 2, 2, 2, 2, 3, 3], [2, 3, 5, 11, 31]), ([2, 2, 199], [3, 7, 463]), ([2, 5, 19], [2, 5, 1033])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b10481 : Segment 10481 10521 := fromTable 10481 40 w10481 (by decide +kernel)

private def w10521 : Array Witness := #[
  ([3, 7, 11], [2, 3, 5, 7, 7, 7]), ([2, 2, 2, 3, 13], [2, 5, 1021]), ([5, 127], [2, 2, 2, 2, 2, 3, 103]), ([2, 2, 2, 2, 2, 7], [2, 2, 5, 5, 103]),
  ([5, 13], [2, 2, 5, 523]), ([2, 3, 61], [2, 2, 2, 2, 5, 127]), ([3, 5, 73], [2, 2, 2, 3, 3, 131]), ([7, 43], [3, 7, 487]),
  ([461], [2, 2, 3, 839]), ([2, 3, 5, 43], [2, 2, 2, 3, 5, 7, 11]), ([41], [2, 5, 1049]), ([2, 2, 3, 31], [2, 2, 2, 2, 5, 127]),
  ([3, 349], [2, 3, 3, 17, 31]), ([2, 2, 61], [2, 3, 5, 7, 7, 7]), ([17, 31], [2, 2, 2, 3, 3, 139]), ([2, 2, 29], [2, 2, 5, 521]),
  ([7, 97], [2, 3, 31, 53]), ([2, 7, 17], [2, 2, 5, 5, 103]), ([2, 3, 5, 7], [3, 11, 313]), ([229], [3, 7, 491]),
  ([13, 41], [2, 2, 2, 3, 3, 139]), ([2, 2, 7, 11], [2, 7, 17, 43]), ([2, 2, 7, 13], [3, 3, 3, 13, 29]), ([2, 7, 11], [2, 5, 1039]),
  ([5, 11], [2, 5, 1049]), ([2, 2, 2, 3, 3, 3], [2, 5, 1033]), ([37], [2, 5, 1051]), ([2, 2, 3, 3, 13], [2, 2, 2, 2, 2, 3, 3, 5, 7]),
  ([2, 5, 37], [3, 3, 3, 13, 29]), ([2, 3, 5, 19], [2, 2, 5, 499]), ([3, 13, 23], [2, 3, 1609]), ([2, 3, 37], [2, 5, 1033]),
  ([3, 7, 23], [2, 5, 19, 53]), ([3, 3, 101], [3, 5, 643]), ([3, 79], [2, 7, 11, 67]), ([2, 2, 3, 23], [2, 2, 2, 5, 257]),
  ([709], [2, 2, 2, 1231]), ([2, 2, 3, 19], [2, 5, 1033]), ([2, 2, 5, 19], [3, 3, 3, 13, 29]), ([2, 2, 5, 13], [2, 2, 5, 5, 103])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b10521 : Segment 10521 10561 := fromTable 10521 40 w10521 (by decide +kernel)

private def w10561 : Array Witness := #[
  ([41], [2, 2, 2, 5, 263]), ([2, 2, 2, 2, 3, 3, 5], [2, 7, 19, 37]), ([829], [2, 31, 157]), ([2, 2, 2, 13], [2, 2, 5, 523]),
  ([3, 5, 5], [2, 5, 1049]), ([2, 2, 2, 2, 3, 7], [2, 3, 5, 11, 31]), ([3, 19], [2, 5, 1051]), ([3, 193], [7, 1427]),
  ([13, 23], [2, 5, 13, 79]), ([7, 43], [3, 3, 7, 163]), ([2, 1153], [3, 5, 19, 29]), ([2, 41], [2, 5, 1049]),
  ([3, 3, 7], [2, 5, 1051]), ([2, 3, 109], [2, 2, 2, 2, 2, 2, 5, 31]), ([5, 11], [2, 2, 2, 5, 263]), ([2, 3, 31], [2, 5, 1039]),
  ([17], [2, 2, 2, 2, 2, 2, 3, 5, 11]), ([2, 2, 2, 11], [2, 5, 1049]), ([7, 79], [2, 3, 3, 557]), ([2, 2, 2, 5, 7], [2, 2, 5, 5, 103]),
  ([3, 13, 23], [2, 2, 3, 3, 269]), ([2, 2, 3, 3, 7], [2, 5, 1033]), ([2, 5, 5, 19], [3, 13, 13, 19]), ([13], [11, 31, 31]),
  ([457], [2, 2, 2, 2, 3, 211]), ([2, 2, 19], [2, 5, 1051]), ([37], [2, 5, 5, 211]), ([2, 3, 3, 11], [2, 5, 1039]),
  ([5, 157], [2, 2, 3, 19, 43]), ([2, 2, 5, 5], [2, 5, 1049]), ([3, 7, 41], [2, 5, 7, 139]), ([3, 7], [11, 31, 31]),
  ([2, 2, 3, 3, 5, 7], [3, 3, 17, 61]), ([2, 17], [2, 2, 2, 2, 2, 2, 3, 5, 11]), ([3, 5, 5], [2, 2, 2, 5, 263]), ([2, 2, 29], [2, 2, 2, 2, 5, 131]),
  ([2, 13], [11, 31, 31]), ([7, 43], [7, 1471]), ([2, 2, 7], [11, 31, 31]), ([2, 2, 2, 5], [2, 2, 2, 2, 2, 2, 3, 5, 11])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b10561 : Segment 10561 10601 := fromTable 10561 40 w10561 (by decide +kernel)

private def w10601 : Array Witness := #[
  ([7, 101], [2, 3, 17, 97]), ([2, 41], [2, 2, 2, 5, 263]), ([19, 41], [2, 2, 2, 2, 2, 307]), ([2, 2, 2, 2, 3, 3], [2, 2, 5, 523]),
  ([5, 67], [2, 5, 13, 79]), ([2, 3, 3, 17], [2, 2, 5, 5, 103]), ([2, 2, 3, 3], [11, 31, 31]), ([2, 2, 2, 2, 3], [2, 2, 2, 2, 2, 2, 3, 5, 11]),
  ([13, 101], [2, 2, 2, 2, 7, 83]), ([2, 3, 3, 5, 5], [2, 2, 2, 2, 5, 127]), ([2, 2, 2, 2, 3, 3, 3], [3, 3, 3, 13, 29]), ([2, 2, 2, 3, 13], [2, 2, 5, 5, 103]),
  ([2, 3, 7], [11, 31, 31]), ([3, 3, 43], [3, 7, 487]), ([2, 2, 181], [3, 3, 7, 157]), ([89], [3, 11, 11, 29]),
  ([13, 19], [2, 5, 17, 61]), ([2, 2, 3, 3, 3], [2, 5, 1051]), ([7, 17], [2, 2, 3, 5, 5, 5, 7]), ([2, 2, 3, 5], [2, 2, 2, 2, 2, 2, 3, 5, 11]),
  ([3, 19, 31], [2, 19, 233]), ([2, 2, 3, 11], [2, 5, 1049]), ([2, 2, 3, 37], [3, 3, 3, 13, 29]), ([2, 37], [2, 5, 5, 211]),
  ([829], [2, 2, 31, 79]), ([2, 2, 19], [2, 5, 5, 211]), ([17], [2, 5, 1061]), ([2, 2, 2, 3, 7], [2, 2, 5, 523]),
  ([7, 37], [2, 5, 17, 61]), ([2, 5, 11], [2, 2, 2, 5, 263]), ([5, 139], [2, 2, 2, 2, 3, 3, 3, 23]), ([2, 157], [2, 7, 11, 67]),
  ([439], [2, 3, 1699]), ([2, 2, 79], [2, 7, 11, 67]), ([2, 2, 2, 3, 19], [3, 3, 3, 13, 29]), ([2, 3, 3, 7], [2, 5, 1051]),
  ([3, 3, 3, 47], [2, 2, 2, 1171]), ([3, 281], [3, 5, 653]), ([5, 7, 37], [2, 2, 2, 2, 2, 2, 2, 73]), ([2, 3, 5, 5], [2, 5, 1049])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b10601 : Segment 10601 10641 := fromTable 10601 40 w10601 (by decide +kernel)

private def w10641 : Array Witness := #[
  ([3, 349], [2, 3, 3, 13, 41]), ([2, 2, 2, 2, 2], [2, 5, 1061]), ([13], [2, 5, 1063]), ([2, 17], [2, 5, 1061]),
  ([2, 2, 199], [3, 7, 7, 67]), ([2, 2, 3, 11, 13], [2, 5, 19, 47]), ([13, 19], [2, 2, 2, 2, 2, 5, 5, 13]), ([2, 2, 2, 2, 2, 2, 19], [2, 2, 2, 3, 3, 131]),
  ([5, 151], [2, 3, 17, 97]), ([2, 2, 2, 5], [2, 5, 1061]), ([3, 7], [2, 5, 1063]), ([2, 2, 3, 11], [2, 2, 2, 5, 263]),
  ([3, 3, 17], [2, 2, 3, 5, 5, 5, 7]), ([2, 3, 29], [2, 2, 2, 2, 5, 131]), ([11, 61], [2, 2, 2, 2, 2, 2, 2, 2, 3, 13]), ([2, 13], [2, 5, 1063]),
  ([5, 11, 13], [2, 3, 1657]), ([2, 2, 7], [2, 5, 1063]), ([7, 37], [2, 2, 2, 2, 2, 5, 5, 13]), ([181], [3, 7, 499]),
  ([2, 7, 67], [3, 7, 463]), ([2, 2, 3, 31], [2, 3, 5, 7, 7, 7]), ([2, 2, 151], [3, 7, 479]), ([2, 3, 19], [2, 5, 5, 211]),
  ([673], [2, 2, 2, 1249]), ([2, 2, 3, 3], [2, 5, 1063]), ([5, 5, 5, 7], [2, 2, 2, 2, 2, 2, 3, 3, 17]), ([3, 3, 7, 7], [3, 7, 487]),
  ([433], [2, 2, 3, 853]), ([2, 2, 3, 5], [2, 5, 1061]), ([3, 241], [2, 2, 3, 829]), ([2, 3, 7], [2, 5, 1063]),
  ([5, 13, 23], [2, 13, 353]), ([3, 3, 3, 37], [3, 3, 5, 5, 43]), ([433], [2, 3, 3, 569]), ([2, 3, 3, 7], [2, 5, 5, 211]),
  ([13, 73], [2, 2, 2, 2, 2, 2, 2, 2, 2, 19]), ([3, 127], [7, 1471]), ([17, 31], [2, 2, 2, 3, 3, 3, 47]), ([3, 3, 3, 3, 3, 5], [3, 5, 631])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b10641 : Segment 10641 10681 := fromTable 10641 40 w10641 (by decide +kernel)

private def w10681 : Array Witness := #[
  ([457], [2, 2, 2, 2, 3, 3, 71]), ([2, 2, 2, 3, 5, 7], [2, 7, 19, 37]), ([2, 2, 2, 3, 3, 7], [3, 3, 3, 13, 29]), ([3, 3, 43], [7, 1471]),
  ([13, 41], [2, 2, 2, 3, 3, 3, 47]), ([2, 2, 3, 3, 11], [2, 3, 5, 7, 7, 7]), ([3, 29], [2, 2, 2, 5, 5, 53]), ([11, 19], [3, 7, 499]),
  ([673], [2, 2, 2, 2, 2, 313]), ([2, 3, 5, 13], [2, 2, 5, 5, 103]), ([7, 101], [2, 2, 2, 2, 2, 2, 2, 2, 3, 13]), ([3, 3, 3, 5, 5], [3, 3, 3, 7, 53]),
  ([113], [2, 2, 5, 23, 23]), ([2, 97], [2, 2, 3, 5, 5, 5, 7]), ([3, 5, 13], [2, 2, 3, 5, 5, 5, 7]), ([7, 29], [7, 1499]),
  ([3, 109], [2, 5, 17, 61]), ([2, 409], [2, 2, 2, 5, 13, 19]), ([11, 13], [2, 2, 7, 13, 29]), ([2, 2, 269], [2, 2, 2, 3, 401]),
  ([3, 3, 101], [2, 2, 2, 2, 2, 2, 3, 3, 17]), ([181], [3, 3, 7, 167]), ([3, 3, 37], [2, 5, 17, 61]), ([2, 2, 2, 103], [2, 2, 2, 5, 13, 19]),
  ([2, 89], [3, 11, 11, 29]), ([2, 2, 2, 2, 61], [2, 5, 7, 139]), ([7, 139], [2, 31, 157]), ([2, 2, 2, 2, 13], [2, 2, 3, 5, 5, 5, 7]),
  ([29, 31], [2, 3, 3, 5, 109]), ([3, 3, 7, 7], [3, 3, 7, 163]), ([5, 31], [2, 2, 7, 13, 29]), ([2, 3, 397], [2, 5, 7, 7, 17]),
  ([5, 181], [2, 2, 2, 2, 613]), ([3, 3, 37], [7, 1483]), ([7, 107], [2, 3, 11, 151]), ([2, 2, 29], [2, 2, 2, 5, 5, 53]),
  ([17], [2, 2, 5, 5, 107]), ([3, 103], [7, 1487]), ([13, 19], [2, 2, 2, 7, 11, 17]), ([157], [3, 7, 503])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b10681 : Segment 10681 10721 := fromTable 10681 40 w10681 (by decide +kernel)

private def w10721 : Array Witness := #[
  ([3, 3, 3, 13], [2, 5, 17, 61]), ([523], [7, 31, 47]), ([13, 37], [2, 3, 3, 569]), ([2, 2, 2, 2, 2, 7], [2, 2, 3, 5, 5, 5, 7]),
  ([5, 29], [2, 2, 5, 23, 23]), ([3, 3, 43], [7, 7, 211]), ([3, 109], [2, 2, 2, 2, 2, 5, 5, 13]), ([3, 3, 97], [3, 3, 3, 5, 73]),
  ([421], [2, 2, 3, 859]), ([11, 19], [3, 3, 7, 167]), ([5, 5, 7], [2, 2, 7, 13, 29]), ([2, 2, 2, 2, 2], [2, 2, 5, 5, 107]),
  ([3, 3, 37], [2, 2, 2, 2, 2, 5, 5, 13]), ([2, 17], [2, 2, 5, 5, 107]), ([2, 2, 127], [3, 7, 487]), ([2, 7, 97], [2, 3, 3, 521]),
  ([3, 3, 79], [2, 3, 3, 557]), ([7, 23], [7, 1511]), ([3, 61], [2, 2, 7, 13, 29]), ([2, 2, 2, 5], [2, 2, 5, 5, 107]),
  ([2, 11, 31], [3, 7, 479]), ([2, 2, 3, 3, 67], [2, 5, 7, 7, 17]), ([3, 313], [2, 2, 3, 19, 43]), ([2, 2, 349], [2, 2, 3, 19, 41]),
  ([2, 7, 61], [3, 3, 7, 157]), ([3, 3, 67], [3, 3, 7, 7, 23]), ([7, 73], [2, 2, 3, 853]), ([2, 2, 2, 2, 3], [2, 2, 5, 5, 107]),
  ([2, 3, 5, 19], [3, 3, 3, 13, 29]), ([2, 521], [2, 2, 3, 809]), ([3, 3, 3, 13], [2, 2, 2, 2, 2, 5, 5, 13]), ([2, 3, 7, 11], [2, 3, 5, 7, 7, 7]),
  ([3, 7, 23], [2, 5, 13, 79]), ([3, 3, 29], [7, 1499]), ([5, 7], [2, 2, 2, 2, 2, 5, 67]), ([2, 2, 2, 131], [2, 2, 3, 809]),
  ([2, 5, 23], [3, 11, 11, 29]), ([97], [7, 1523]), ([3, 13], [2, 2, 2, 2, 2, 5, 67]), ([2, 2, 3, 5], [2, 2, 5, 5, 107])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b10721 : Segment 10721 10761 := fromTable 10721 40 w10721 (by decide +kernel)

private def w10761 : Array Witness := #[
  ([2, 379], [7, 1429]), ([2, 5, 151], [2, 2, 3, 3, 257]), ([5, 13, 13], [2, 3, 3, 19, 29]), ([3, 3, 3, 23], [3, 3, 7, 7, 23]),
  ([3, 3, 5], [2, 2, 2, 2, 2, 5, 67]), ([2, 2, 3, 73], [2, 5, 23, 43]), ([3, 277], [2, 2, 2, 2, 3, 3, 3, 23]), ([17, 29], [3, 5, 5, 137]),
  ([3, 7, 19], [2, 5, 17, 61]), ([3, 3, 5, 5, 5], [3, 5, 643]), ([2, 349], [7, 1439]), ([2, 2, 13], [2, 2, 2, 2, 2, 5, 67]),
  ([769], [2, 2, 41, 61]), ([2, 3, 29], [2, 2, 2, 5, 5, 53]), ([3, 3, 3, 3, 5], [2, 5, 17, 61]), ([2, 2, 2, 7], [2, 2, 2, 2, 2, 5, 67]),
  ([409], [2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3]), ([3, 67], [7, 1511]), ([17, 43], [2, 2, 2, 2, 2, 2, 157]), ([7, 17], [7, 1523]),
  ([3, 3, 5, 5], [2, 2, 7, 13, 29]), ([3, 3, 7, 19], [3, 3, 3, 5, 71]), ([2, 313], [7, 1451]), ([3, 3, 23], [7, 1511]),
  ([2, 307], [7, 1453]), ([3, 3, 3, 3, 5], [7, 1483]), ([37], [2, 5, 5, 5, 43]), ([2, 2, 2, 2, 2, 3, 3], [2, 2, 3, 5, 5, 5, 7]),
  ([2, 2, 2, 79], [7, 1451]), ([2, 5, 7], [2, 2, 2, 2, 2, 5, 67]), ([3, 229], [2, 2, 2, 3, 421]), ([2, 2, 2, 3, 3], [2, 2, 2, 2, 2, 5, 67]),
  ([2, 577], [3, 3, 3, 3, 7, 17]), ([2, 2, 7, 43], [2, 5, 7, 137]), ([409], [2, 3, 3, 577]), ([2, 13, 41], [2, 5, 7, 139]),
  ([2, 2, 2, 73], [7, 1459]), ([2, 3, 13], [2, 2, 2, 2, 2, 5, 67]), ([7, 37], [2, 2, 5, 17, 31]), ([3, 79], [3, 7, 503])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b10761 : Segment 10761 10801 := fromTable 10761 40 w10761 (by decide +kernel)

private def w10801 : Array Witness := #[
  ([409], [2, 2, 2, 3, 433]), ([2, 2, 2, 2, 3, 19], [2, 5, 23, 43]), ([5, 13], [2, 7, 13, 59]), ([2, 2, 3, 7], [2, 2, 2, 2, 2, 5, 67]),
  ([3, 3, 37], [2, 2, 2, 7, 11, 17]), ([2, 113], [2, 2, 5, 23, 23]), ([3, 19], [2, 5, 5, 5, 43]), ([7, 13], [7, 1531]),
  ([2, 3, 3, 5, 7], [3, 3, 3, 13, 29]), ([2, 3, 3, 5], [2, 2, 2, 2, 2, 5, 67]), ([3, 19, 29], [2, 19, 241]), ([5, 19], [7, 1531]),
  ([3, 3, 7], [2, 5, 5, 5, 43]), ([3, 3, 17], [7, 1523]), ([3, 229], [2, 2, 2, 2, 3, 211]), ([7, 73], [3, 3, 5, 229]),
  ([2, 2, 109], [7, 1483]), ([3, 3, 3, 11], [3, 3, 7, 167]), ([5, 107], [2, 2, 3, 857]), ([5, 5, 23], [3, 5, 683]),
  ([2, 199], [7, 1489]), ([2, 5, 151], [2, 2, 2, 2, 2, 3, 97]), ([3, 3, 3, 13], [2, 2, 2, 7, 11, 17]), ([2, 37], [2, 5, 5, 5, 43]),
  ([7, 7, 17], [2, 2, 2, 1249]), ([2, 2, 19], [2, 5, 5, 5, 43]), ([13, 29], [2, 5, 5, 11, 19]), ([3, 37], [7, 1531]),
  ([2, 7, 43], [3, 7, 487]), ([2, 3, 337], [2, 2, 2, 3, 367]), ([409], [2, 3, 3, 3, 193]), ([11, 13], [3, 7, 509]),
  ([13, 31], [2, 5, 7, 149]), ([3, 3, 13], [7, 1531]), ([709], [2, 61, 83]), ([2, 2, 2, 2, 3, 7], [2, 2, 3, 5, 5, 5, 7]),
  ([2, 2, 2, 43], [7, 1499]), ([37], [7, 1543]), ([7, 113], [2, 2, 2, 2, 2, 2, 157]), ([5, 113], [3, 5, 5, 137])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b10801 : Segment 10801 10841 := fromTable 10801 40 w10801 (by decide +kernel)

private def w10841 : Array Witness := #[
  ([2, 181], [3, 7, 499]), ([2, 2, 2, 13], [2, 7, 13, 59]), ([3, 5, 7], [2, 7, 13, 59]), ([5, 31], [3, 7, 509]),
  ([2, 2, 67], [7, 1511]), ([2, 953], [2, 2, 3, 5, 149]), ([2, 2, 127], [7, 7, 211]), ([3, 3, 11, 17], [3, 5, 13, 47]),
  ([2, 19, 19], [13, 19, 41]), ([2, 2, 2, 2, 7], [2, 7, 13, 59]), ([19, 73], [2, 2, 2, 7, 13, 13]), ([3, 3, 3, 5], [7, 1531]),
  ([2, 2, 11, 19], [3, 3, 3, 7, 53]), ([3, 233], [3, 5, 677]), ([2, 97], [7, 1523]), ([3, 5, 13], [7, 1523]),
  ([7, 61], [2, 5, 7, 149]), ([3, 19], [7, 1543]), ([2, 17, 19], [7, 1459]), ([2, 2, 2, 3, 3, 5], [2, 2, 3, 5, 5, 5, 7]),
  ([3, 23, 31], [2, 7, 7, 89]), ([19], [7, 1549]), ([2, 73], [7, 1531]), ([3, 3, 7], [7, 1543]),
  ([2, 2, 37], [7, 1531]), ([2, 5, 31], [2, 2, 7, 13, 29]), ([3, 109], [2, 2, 5, 17, 31]), ([2, 5, 13], [2, 7, 13, 59]),
  ([2, 2, 2, 19], [7, 1531]), ([3, 3, 3], [7, 1549]), ([3, 7, 19], [2, 2, 2, 7, 11, 17]), ([3, 61], [3, 7, 509]),
  ([11, 13], [2, 5, 29, 37]), ([2, 2, 3, 67], [2, 5, 19, 53]), ([2, 37], [7, 1543]), ([2, 3, 3, 7], [2, 5, 5, 5, 43]),
  ([2, 2, 19], [7, 1543]), ([7], [7, 1553]), ([2, 2, 79], [3, 7, 503]), ([3, 3], [7, 1553])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b10841 : Segment 10841 10881 := fromTable 10841 40 w10841 (by decide +kernel)

private def w10881 : Array Witness := #[
  ([2, 19], [7, 1549]), ([2, 2, 2, 2, 3, 3], [2, 7, 13, 59]), ([2, 181], [3, 3, 7, 167]), ([2, 2, 11, 31], [2, 2, 2, 2, 5, 7, 17]),
  ([2, 7], [7, 1553]), ([13, 41], [3, 7, 17, 29]), ([3, 5, 61], [2, 2, 3, 3, 277]), ([2, 7, 37], [2, 5, 17, 61]),
  ([2, 3, 3], [7, 1553]), ([2, 3, 5, 13], [2, 2, 3, 5, 5, 5, 7]), ([3, 3, 3, 13], [2, 2, 5, 17, 31]), ([2, 2, 5, 73], [2, 2, 2, 3, 3, 131]),
  ([3, 3, 73], [2, 2, 3, 853]), ([2, 2, 3, 13], [2, 7, 13, 59]), ([5, 37], [2, 3, 3, 5, 7, 17]), ([2, 2, 2, 3, 3, 3, 3, 3], [2, 2, 2, 3, 373]),
  ([2, 3, 3, 3], [7, 1549]), ([2, 2, 3, 3, 23], [2, 5, 19, 53]), ([2, 7, 13], [7, 1531]), ([2, 7, 89], [2, 3, 1609]),
  ([2, 13, 13], [3, 7, 503]), ([2, 2, 7, 19], [2, 5, 17, 61]), ([7, 113], [2, 2, 2, 2, 2, 2, 2, 79]), ([2, 2, 2, 127], [2, 2, 2, 2, 2, 3, 103]),
  ([5, 5, 7], [2, 5, 29, 37]), ([2, 2, 2, 3, 7], [2, 7, 13, 59]), ([2, 5, 19], [7, 1531]), ([2, 2, 109], [2, 2, 2, 7, 11, 17]),
  ([2, 2, 3, 3, 3], [7, 1543]), ([2, 5, 103], [2, 2, 2, 5, 13, 19]), ([3, 229], [2, 2, 2, 2, 3, 3, 71]), ([2, 2, 241], [2, 2, 3, 829]),
  ([3, 61], [2, 5, 29, 37]), ([3, 3, 5, 5], [3, 7, 509]), ([2, 3, 19], [7, 1543]), ([5, 37], [3, 7, 7, 73]),
  ([13, 19], [2, 5, 11, 97]), ([2, 2, 3, 3, 5], [2, 7, 13, 59]), ([7, 37], [2, 2, 5, 13, 41]), ([3, 7, 11], [3, 7, 509])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b10881 : Segment 10881 10921 := fromTable 10881 40 w10881 (by decide +kernel)

private def w10921 : Array Witness := #[
  ([2, 2, 5, 13], [7, 1523]), ([43], [11, 23, 43]), ([113], [2, 5, 23, 47]), ([2, 2, 2, 2, 61], [2, 2, 3, 829]),
  ([5, 7, 37], [2, 3, 3, 5, 107]), ([3, 3, 7, 17], [3, 3, 3, 5, 73]), ([2, 3, 3, 7], [7, 1543]), ([7, 7], [11, 23, 43]),
  ([3, 73], [2, 3, 3, 5, 7, 17]), ([2, 7, 89], [2, 2, 3, 3, 269]), ([13, 61], [2, 37, 137]), ([2, 2, 7, 19], [2, 2, 2, 2, 2, 5, 5, 13]),
  ([2, 2, 2, 3, 3, 3], [7, 1531]), ([7, 43], [7, 7, 7, 31]), ([7, 137], [2, 2, 2, 29, 43]), ([2, 2, 149], [2, 2, 5, 11, 47]),
  ([2, 2, 2, 31], [3, 7, 509]), ([563], [5, 5, 5, 83]), ([2, 3, 37], [7, 1531]), ([5, 103], [3, 5, 5, 139]),
  ([2, 2, 2, 5, 7], [7, 1523]), ([2, 2, 2, 7, 23], [2, 3, 1609]), ([2, 5, 73], [7, 1459]), ([3, 3, 5, 43], [3, 3, 7, 11, 13]),
  ([2, 2, 3, 19], [7, 1531]), ([2, 2, 2, 2, 3, 37], [2, 5, 7, 131]), ([13, 29], [2, 5, 7, 151]), ([2, 3, 5, 7], [2, 7, 13, 59]),
  ([2, 2, 2, 2, 2, 3, 3], [7, 1523]), ([3, 73], [3, 7, 7, 73]), ([2, 3, 3, 13], [7, 1531]), ([2, 2, 3, 3, 11], [2, 2, 7, 13, 29]),
  ([577], [2, 2, 2, 1297]), ([1531], [3, 3, 3, 349]), ([5, 29], [2, 5, 23, 47]), ([3, 7, 41], [3, 5, 673]),
  ([3, 5, 127], [2, 2, 31, 73]), ([2, 5, 17, 23], [2, 2, 2, 881]), ([11, 61], [2, 2, 2, 2, 643]), ([2, 2, 2, 2, 2, 2, 29], [2, 2, 2, 2, 569])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b10921 : Segment 10921 10961 := fromTable 10921 40 w10921 (by decide +kernel)

private def w10961 : Array Witness := #[
  ([3, 7, 11], [2, 5, 29, 37]), ([3, 3, 73], [3, 3, 5, 229]), ([13, 43], [2, 2, 3, 3, 17, 17]), ([2, 2, 2, 2, 2, 31], [2, 2, 3, 3, 277]),
  ([2, 43], [11, 23, 43]), ([2, 13, 19], [2, 2, 2, 7, 11, 17]), ([2, 3, 3, 17], [7, 1523]), ([3, 7, 73], [3, 5, 17, 37]),
  ([89], [2, 2, 2, 2, 2, 2, 2, 5, 17]), ([5, 97], [3, 3, 5, 233]), ([37], [2, 7, 11, 71]), ([73], [3, 3, 7, 173]),
  ([2, 2, 2, 3, 13], [7, 1523]), ([2, 2, 61], [2, 5, 29, 37]), ([2, 11, 13], [3, 7, 509]), ([2, 2, 109], [2, 2, 5, 17, 31]),
  ([2, 7, 7], [11, 23, 43]), ([2, 2, 2, 31], [2, 5, 29, 37]), ([2, 3, 67], [7, 1511]), ([19, 19], [7, 37, 41]),
  ([13, 67], [2, 3, 5, 337]), ([17, 19], [3, 11, 17, 19]), ([5, 7], [2, 2, 7, 17, 23]), ([409], [3, 3, 5, 5, 47]),
  ([727], [2, 23, 223]), ([3, 3, 3, 3, 13], [3, 7, 11, 43]), ([3, 13], [2, 2, 7, 17, 23]), ([463], [5, 5, 421]),
  ([2, 3, 127], [3, 7, 487]), ([7, 13], [3, 3, 7, 173]), ([3, 19], [2, 7, 11, 71]), ([2, 2, 2, 3, 79], [2, 2, 2, 3, 379]),
  ([3, 3, 5], [2, 2, 7, 17, 23]), ([5, 19], [3, 3, 7, 173]), ([5, 23], [2, 2, 2, 2, 2, 2, 2, 5, 17]), ([2, 17, 31], [2, 3, 1657]),
  ([3, 3, 7], [2, 7, 11, 71]), ([2, 17, 59], [2, 2, 2, 2, 2, 281]), ([2, 5, 31], [3, 7, 509]), ([2, 2, 13], [2, 2, 7, 17, 23])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b10961 : Segment 10961 11001 := fromTable 10961 40 w10961 (by decide +kernel)

private def w11001 : Array Witness := #[
  ([709], [2, 2, 31, 83]), ([2, 2, 73], [2, 3, 3, 5, 7, 17]), ([3, 3, 37], [2, 5, 11, 97]), ([2, 2, 2, 7], [2, 2, 7, 17, 23]),
  ([5, 43], [2, 5, 13, 83]), ([5, 13], [3, 7, 521]), ([5, 7, 29], [2, 2, 2, 1249]), ([2, 37], [2, 7, 11, 71]),
  ([5, 97], [2, 2, 3, 877]), ([2, 2, 19], [2, 7, 11, 71]), ([3, 3, 3, 13], [2, 2, 5, 13, 41]), ([13, 29], [3, 5, 709]),
  ([557], [2, 2, 2, 1307]), ([2, 2, 2, 2, 19], [2, 3, 3, 5, 7, 17]), ([2, 3, 3, 29], [7, 1499]), ([3, 3, 13], [3, 3, 7, 173]),
  ([2, 19, 23], [3, 3, 7, 7, 23]), ([2, 5, 7], [2, 2, 7, 17, 23]), ([3, 7, 37], [2, 3, 3, 569]), ([37], [3, 7, 523]),
  ([3, 3, 3, 13], [2, 5, 11, 97]), ([2, 3, 313], [2, 2, 2, 3, 3, 127]), ([2, 2, 73], [3, 7, 7, 73]), ([5, 73], [3, 11, 17, 19]),
  ([3, 3, 5, 7], [2, 3, 3, 5, 7, 17]), ([2, 3, 13], [2, 2, 7, 17, 23]), ([2, 2, 2, 37], [3, 7, 7, 73]), ([2, 2, 3, 151], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3]),
  ([2, 2, 2, 3, 3, 3, 3], [7, 1483]), ([439], [7, 17, 89]), ([3, 11, 23], [2, 2, 2, 2, 2, 3, 107]), ([2, 2, 3, 7], [2, 2, 7, 17, 23]),
  ([5, 97], [2, 2, 3, 3, 293]), ([3, 3, 3, 5], [3, 3, 7, 173]), ([5, 7, 7], [2, 5, 13, 83]), ([2, 113], [2, 5, 23, 47]),
  ([2, 3, 79], [3, 7, 503]), ([2, 3, 3, 5], [2, 2, 7, 17, 23]), ([2, 5, 5, 7], [3, 7, 509]), ([3, 19], [3, 7, 523])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b11001 : Segment 11001 11041 := fromTable 11001 40 w11001 (by decide +kernel)

private def w11041 : Array Witness := #[
  ([7, 7, 13], [2, 2, 3, 3, 17, 17]), ([2, 2, 3, 3, 3], [2, 7, 11, 71]), ([3, 199], [2, 3, 1741]), ([2, 2, 2, 103], [2, 2, 5, 7, 73]),
  ([2, 2, 2, 13], [3, 7, 521]), ([3, 3, 7], [3, 7, 523]), ([2, 2, 37], [3, 3, 7, 173]), ([2, 3, 19], [2, 7, 11, 71]),
  ([409], [2, 2, 2, 2, 5, 7, 19]), ([13, 31], [3, 3, 7, 13, 13]), ([2, 2, 2, 19], [3, 3, 7, 173]), ([2, 2, 3, 3, 53], [2, 2, 2, 3, 3, 127]),
  ([2, 2, 2, 2, 7], [3, 7, 521]), ([11, 37], [3, 3, 7, 13, 13]), ([2, 3, 61], [3, 7, 509]), ([23], [11, 17, 59]),
  ([2, 37], [3, 7, 523]), ([2, 89], [2, 2, 2, 2, 2, 2, 2, 5, 17]), ([2, 2, 19], [3, 7, 523]), ([2, 3, 3, 7], [2, 7, 11, 71]),
  ([2, 2, 3, 31], [3, 7, 509]), ([2, 17, 31], [2, 2, 2, 3, 3, 139]), ([13, 47], [2, 2, 3, 13, 67]), ([2, 2, 2, 23], [2, 2, 2, 2, 2, 2, 2, 5, 17]),
  ([3, 3, 3, 3, 5], [2, 2, 5, 13, 41]), ([2, 3, 3, 37], [2, 2, 2, 2, 2, 5, 5, 13]), ([3, 3, 3, 23], [2, 3, 1741]), ([313], [3, 3, 5, 239]),
  ([3, 7, 19], [2, 5, 11, 97]), ([3, 17, 19], [3, 7, 13, 37]), ([2, 5, 13], [3, 7, 521]), ([11, 37], [3, 3, 3, 5, 79]),
  ([2, 3, 3, 3, 11], [3, 7, 499]), ([7, 43], [3, 3, 3, 3, 7, 19]), ([3, 3, 3, 3, 5], [2, 5, 11, 97]), ([3, 241], [3, 7, 17, 29]),
  ([13, 31], [2, 3, 3, 593]), ([2, 1129], [2, 2, 3, 3, 5, 7, 7]), ([2, 23], [11, 17, 59]), ([2, 5, 5, 7], [2, 5, 29, 37])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b11041 : Segment 11041 11081 := fromTable 11041 40 w11041 (by decide +kernel)

private def w11081 : Array Witness := #[
  ([2, 2, 5, 7], [3, 7, 521]), ([3, 7, 37], [3, 3, 5, 229]), ([2, 3, 3, 3, 13], [7, 1483]), ([2, 2, 3, 3, 19], [2, 2, 2, 2, 2, 5, 5, 13]),
  ([2, 2, 2, 2, 3, 3], [3, 7, 521]), ([2, 2, 2, 11, 13], [2, 3, 1657]), ([2, 2, 233], [3, 5, 677]), ([2, 2, 2, 2, 109], [2, 2, 2, 2, 2, 2, 2, 73]),
  ([2, 5, 19], [3, 3, 7, 173]), ([2, 2, 5, 19], [2, 3, 3, 5, 7, 17]), ([2, 2, 3, 3, 3], [3, 7, 523]), ([7, 61], [3, 3, 3, 5, 79]),
  ([3, 19, 23], [2, 67, 73]), ([307], [7, 23, 67]), ([2, 2, 7, 13], [3, 7, 7, 73]), ([2, 3, 61], [2, 5, 29, 37]),
  ([2, 3, 19], [3, 7, 523]), ([2, 2, 3, 3, 23], [2, 5, 13, 79]), ([13, 47], [2, 2, 2, 3, 19, 23]), ([2, 5, 29], [2, 5, 23, 47]),
  ([2, 5, 37], [3, 7, 7, 73]), ([7, 7, 7], [7, 29, 53]), ([3, 193], [2, 2, 3, 877]), ([2, 2, 2, 2, 101], [2, 2, 2, 2, 593]),
  ([5, 37], [2, 2, 2, 3, 5, 7, 13]), ([2, 2, 109], [2, 5, 11, 97]), ([13, 31], [2, 2, 2, 2, 3, 223]), ([2, 433], [2, 3, 3, 569]),
  ([2, 3, 3, 7], [3, 7, 523]), ([2, 5, 23], [2, 2, 2, 2, 2, 2, 2, 5, 17]), ([2, 2, 5, 19], [3, 7, 7, 73]), ([2, 2, 3, 13, 13], [2, 2, 3, 757]),
  ([5, 7, 17], [2, 3, 1753]), ([5, 7, 13], [3, 11, 17, 19]), ([2, 2, 2, 3, 3, 3], [3, 3, 7, 173]), ([2, 2, 241], [2, 2, 2, 3, 3, 3, 47]),
  ([19, 37], [2, 41, 127]), ([3, 3, 3, 17], [3, 11, 17, 19]), ([5, 7, 17], [2, 2, 3, 877]), ([2, 2, 2, 3, 3, 3, 3], [2, 2, 2, 7, 11, 17])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b11081 : Segment 11081 11121 := fromTable 11081 40 w11081 (by decide +kernel)

private def w11121 : Array Witness := #[
  ([2, 2, 3, 3, 5], [3, 7, 521]), ([5, 5, 19], [3, 3, 7, 13, 13]), ([17, 37], [2, 3, 3, 11, 53]), ([2, 337], [2, 5, 5, 11, 19]),
  ([683], [2, 23, 227]), ([7, 53], [3, 3, 5, 239]), ([2, 2, 3, 19], [3, 3, 7, 173]), ([2, 2, 2, 2, 61], [2, 2, 2, 3, 3, 3, 47]),
  ([7, 109], [2, 71, 73]), ([3, 3, 7, 19], [3, 7, 11, 43]), ([13, 31], [2, 2, 2, 3, 3, 149]), ([2, 7, 79], [2, 3, 3, 557]),
  ([2, 3, 3, 13], [3, 3, 7, 173]), ([2, 2, 2, 43], [2, 5, 13, 83]), ([11, 37], [2, 2, 2, 3, 3, 149]), ([2, 907], [2, 59, 79]),
  ([137], [2, 2, 2, 5, 5, 5, 11]), ([2, 3, 3, 37], [2, 2, 2, 7, 11, 17]), ([3, 73], [2, 2, 2, 3, 5, 7, 13]), ([5, 5, 19], [3, 3, 3, 5, 79]),
  ([2, 2, 127], [7, 7, 7, 31]), ([2, 2, 2, 2, 3, 3, 3], [2, 3, 3, 5, 7, 17]), ([19, 19], [2, 3, 3, 599]), ([2, 2, 2, 2, 2, 31], [2, 2, 2, 3, 3, 3, 47]),
  ([1009], [2, 2, 2, 7, 181]), ([2, 769], [2, 2, 2, 1201]), ([5, 139], [2, 2, 3, 13, 67]), ([2, 3, 73], [2, 3, 3, 5, 7, 17]),
  ([5, 5, 19], [2, 3, 3, 593]), ([5, 79], [3, 3, 5, 239]), ([2, 3, 5, 7], [3, 7, 521]), ([2, 2, 211], [2, 2, 3, 859]),
  ([3, 307], [2, 2, 2, 1279]), ([3, 127], [3, 3, 3, 3, 7, 19]), ([337], [2, 3, 3, 601]), ([2, 2, 3, 23], [2, 2, 2, 2, 2, 2, 2, 5, 17]),
  ([3, 241], [2, 3, 37, 47]), ([2, 2, 3, 29], [2, 5, 23, 47]), ([29, 31], [2, 2, 3, 3, 3, 5, 19]), ([3, 3, 43], [3, 3, 3, 3, 7, 19])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b11121 : Segment 11121 11161 := fromTable 11121 40 w11121 (by decide +kernel)

private def w11161 : Array Witness := #[
  ([2, 19, 19], [11, 13, 73]), ([2, 2, 5, 61], [2, 3, 1657]), ([11, 13], [2, 2, 5, 19, 29]), ([2, 13, 19], [2, 5, 11, 97]),
  ([5, 199], [2, 3, 3, 5, 113]), ([2, 2, 2, 3, 19], [2, 3, 3, 5, 7, 17]), ([937], [2, 3, 5, 11, 31]), ([17, 19], [3, 3, 5, 241]),
  ([2, 3, 3, 3, 5], [3, 3, 7, 173]), ([5, 13, 17], [3, 5, 11, 61]), ([5, 103], [2, 2, 2, 2, 2, 3, 3, 37]), ([3, 3, 7, 17], [3, 7, 13, 37]),
  ([7, 97], [2, 3, 3, 11, 53]), ([17, 37], [3, 5, 19, 37]), ([5, 31], [2, 2, 5, 19, 29]), ([2, 3, 241], [2, 5, 7, 139]),
  ([7, 109], [2, 41, 127]), ([2, 2, 3, 3, 13], [2, 3, 3, 5, 7, 17]), ([5, 5, 19], [2, 2, 2, 2, 3, 223]), ([2, 3, 3, 5, 5], [2, 5, 29, 37]),
  ([3, 13, 17], [2, 3, 1753]), ([2, 2, 2, 7, 7], [2, 5, 13, 83]), ([5, 139], [2, 2, 2, 3, 19, 23]), ([2, 2, 2, 103], [2, 2, 2, 5, 7, 37]),
  ([3, 5, 7, 7], [2, 5, 5, 11, 19]), ([19, 19], [5, 5, 433]), ([337], [2, 5, 5, 7, 31]), ([37], [3, 3, 3, 7, 59]),
  ([2, 2, 2, 103], [3, 5, 691]), ([3, 181], [3, 3, 7, 13, 13]), ([7, 89], [2, 2, 2, 1321]), ([2, 3, 7, 11], [2, 5, 29, 37]),
  ([3, 7, 13], [2, 2, 2, 3, 5, 7, 13]), ([2, 3, 109], [2, 2, 5, 17, 31]), ([5, 13], [2, 3, 5, 7, 53]), ([2, 7, 29], [2, 5, 13, 83]),
  ([3, 3, 101], [2, 2, 2, 2, 643]), ([2, 3, 7, 19], [2, 2, 2, 2, 2, 5, 5, 13]), ([2, 2, 3, 3, 13], [3, 7, 7, 73]), ([2, 919], [2, 31, 151])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b11161 : Segment 11161 11201 := fromTable 11161 40 w11161 (by decide +kernel)

private def w11201 : Array Witness := #[
  ([19, 37], [2, 29, 181]), ([2, 2, 7, 19], [2, 5, 11, 97]), ([3, 61], [2, 2, 5, 19, 29]), ([13, 23], [3, 5, 727]),
  ([3, 5, 19], [2, 2, 2, 3, 5, 7, 13]), ([2, 3, 3, 37], [2, 2, 5, 17, 31]), ([3, 3, 139], [2, 2, 19, 131]), ([3, 19], [3, 3, 3, 7, 59]),
  ([337], [2, 2, 2, 3, 3, 151]), ([5, 73], [3, 3, 5, 241]), ([3, 13, 17], [2, 2, 3, 3, 293]), ([2, 2, 73], [2, 2, 2, 3, 5, 7, 13]),
  ([2, 2, 2, 11, 11], [3, 5, 683]), ([3, 3, 7], [3, 3, 3, 7, 59]), ([593], [2, 47, 113]), ([2, 2, 2, 37], [2, 2, 2, 3, 5, 7, 13]),
  ([3, 181], [2, 3, 3, 593]), ([2, 13, 41], [2, 2, 2, 3, 3, 3, 47]), ([13, 67], [2, 2, 13, 199]), ([2, 5, 43], [2, 5, 13, 83]),
  ([2, 3, 3, 7, 7], [7, 7, 211]), ([2, 7, 149], [2, 2, 2, 2, 571]), ([3, 3, 61], [2, 3, 3, 593]), ([2, 2, 2, 2, 19], [2, 2, 2, 3, 5, 7, 13]),
  ([2, 37], [3, 3, 3, 7, 59]), ([3, 157], [3, 3, 5, 239]), ([2, 2, 19], [3, 3, 3, 7, 59]), ([2, 2, 3, 3, 3, 7], [2, 2, 2, 7, 11, 17]),
  ([5, 163], [2, 41, 127]), ([2, 2, 13, 19], [2, 3, 3, 569]), ([13, 61], [2, 17, 307]), ([3, 149], [3, 5, 719]),
  ([5, 193], [2, 2, 17, 151]), ([2, 2, 2, 13], [2, 3, 5, 7, 53]), ([3, 5, 7], [2, 3, 5, 7, 53]), ([241], [3, 5, 733]),
  ([17], [2, 2, 3, 5, 11, 17]), ([1063], [5, 5, 11, 37]), ([2, 2, 2, 11, 13], [3, 5, 673]), ([5, 67], [3, 5, 727])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b11201 : Segment 11201 11241 := fromTable 11201 40 w11201 (by decide +kernel)

private def w11241 : Array Witness := #[
  ([11, 73], [2, 17, 307]), ([2, 2, 2, 2, 7], [2, 3, 5, 7, 53]), ([17, 31], [2, 2, 3, 19, 47]), ([3, 3, 5, 13], [3, 11, 17, 19]),
  ([3, 3, 5, 5], [2, 2, 5, 19, 29]), ([2, 2, 2, 103], [2, 3, 3, 3, 193]), ([137], [2, 5, 11, 101]), ([2, 2, 2, 5, 31], [2, 2, 2, 3, 3, 139]),
  ([317], [2, 2, 3, 911]), ([2, 2, 3, 3, 3, 5], [2, 3, 3, 5, 7, 17]), ([3, 7, 11], [2, 2, 5, 19, 29]), ([2, 2, 2, 2, 2], [2, 2, 3, 5, 11, 17]),
  ([3, 3, 61], [2, 2, 2, 2, 3, 223]), ([2, 17], [2, 2, 3, 5, 11, 17]), ([7, 109], [2, 2, 43, 61]), ([2, 3, 7, 13], [2, 3, 3, 5, 7, 17]),
  ([2, 2, 193], [3, 3, 5, 233]), ([283], [5, 5, 439]), ([2, 2, 3, 3, 3], [3, 3, 3, 7, 59]), ([2, 2, 2, 5], [2, 2, 3, 5, 11, 17]),
  ([7, 109], [2, 29, 181]), ([3, 13, 13], [3, 3, 5, 239]), ([2, 3, 3, 3, 3, 7], [7, 1447]), ([127], [7, 37, 43]),
  ([2, 3, 19], [3, 3, 3, 7, 59]), ([409], [3, 7, 11, 47]), ([2, 2, 2, 2, 2, 19], [3, 11, 17, 19]), ([2, 2, 2, 2, 3], [2, 2, 3, 5, 11, 17]),
  ([2, 2, 2, 2, 73], [3, 7, 13, 37]), ([2, 2, 5, 7], [2, 3, 5, 7, 53]), ([2, 2, 3, 3, 3, 5], [3, 7, 7, 73]), ([2, 2, 7, 37], [2, 2, 3, 853]),
  ([13, 53], [2, 2, 2, 3, 3, 3, 7, 7]), ([2, 2, 2, 2, 3, 3], [2, 3, 5, 7, 53]), ([5, 13], [2, 5, 19, 59]), ([2, 2, 7, 73], [2, 2, 2, 2, 577]),
  ([2, 3, 3, 7], [3, 3, 3, 7, 59]), ([2, 2, 7, 37], [2, 3, 3, 569]), ([11, 61], [2, 2, 2, 2, 3, 13, 17]), ([2, 2, 3, 5], [2, 2, 3, 5, 11, 17])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b11241 : Segment 11241 11281 := fromTable 11241 40 w11241 (by decide +kernel)

private def w11281 : Array Witness := #[
  ([313], [2, 2, 2, 3, 457]), ([7, 41], [3, 5, 733]), ([3, 3, 5, 17], [2, 3, 1753]), ([2, 2, 7, 13], [2, 2, 2, 3, 5, 7, 13]),
  ([13, 29], [2, 2, 3, 3, 3, 101]), ([2, 2, 3, 13], [2, 3, 5, 7, 53]), ([1549], [2, 3, 3, 541]), ([2, 2, 2, 103], [2, 2, 2, 2, 2, 3, 109]),
  ([13, 23], [2, 5, 7, 157]), ([2, 5, 37], [2, 2, 2, 3, 5, 7, 13]), ([7, 107], [2, 3, 7, 251]), ([3, 11, 19], [3, 3, 3, 5, 79]),
  ([2, 2, 13, 19], [3, 3, 5, 229]), ([2, 2, 2, 97], [2, 3, 1753]), ([3, 173], [2, 2, 2, 3, 449]), ([2, 2, 3, 3, 3, 7], [2, 2, 5, 17, 31]),
  ([13, 19], [2, 5, 5, 13, 17]), ([2, 2, 2, 3, 7], [2, 3, 5, 7, 53]), ([3, 3, 113], [2, 53, 97]), ([5, 61], [3, 5, 733]),
  ([13, 41], [2, 2, 2, 2, 673]), ([2, 7, 71], [2, 2, 3, 859]), ([7, 199], [2, 5, 991]), ([3, 3, 3, 17], [3, 3, 5, 241]),
  ([313], [2, 2, 2, 2, 3, 229]), ([2, 11, 13], [2, 2, 5, 19, 29]), ([5, 163], [2, 2, 43, 61]), ([2, 2, 2, 3, 3, 3, 3], [2, 2, 5, 13, 41]),
  ([7, 37], [2, 5, 5, 13, 17]), ([2, 2, 3, 3, 5], [2, 3, 5, 7, 53]), ([5, 83], [2, 2, 2, 2, 3, 227]), ([2, 3, 3, 29], [2, 5, 13, 83]),
  ([3, 3, 5, 17], [2, 2, 3, 3, 293]), ([2, 2, 2, 13], [2, 5, 19, 59]), ([3, 5, 7], [2, 5, 19, 59]), ([3, 3, 23], [3, 7, 23, 23]),
  ([13, 41], [2, 2, 2, 2, 2, 337]), ([7, 89], [3, 5, 23, 31]), ([3, 277], [2, 2, 2, 3, 19, 23]), ([5, 5, 13], [3, 5, 733])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b11281 : Segment 11281 11321 := fromTable 11281 40 w11281 (by decide +kernel)

private def w11321 : Array Witness := #[
  ([5, 127], [2, 3, 13, 137]), ([2, 2, 2, 2, 7], [2, 5, 19, 59]), ([11, 13], [2, 2, 5, 13, 43]), ([2, 3, 109], [2, 5, 11, 97]),
  ([5, 67], [2, 5, 7, 157]), ([2, 3, 3, 37], [2, 2, 5, 13, 41]), ([2, 7, 73], [3, 3, 5, 229]), ([2, 2, 7, 11], [2, 2, 5, 19, 29]),
  ([2, 2, 2, 2, 61], [3, 7, 17, 29]), ([2, 5, 31], [2, 2, 5, 19, 29]), ([3, 11, 19], [2, 2, 2, 2, 3, 223]), ([13, 19], [3, 5, 739]),
  ([2, 2, 2, 2, 2, 2, 3, 7], [7, 1427]), ([2, 17, 47], [2, 2, 2, 1217]), ([5, 31], [2, 2, 5, 13, 43]), ([2, 3, 3, 37], [2, 5, 11, 97]),
  ([449], [2, 2, 2, 1361]), ([2, 3, 7, 19], [2, 2, 5, 17, 31]), ([7, 53], [2, 2, 2, 3, 457]), ([2, 5, 13], [2, 5, 19, 59]),
  ([2, 19, 19], [7, 37, 41]), ([2, 373], [2, 2, 3, 883]), ([5, 181], [2, 17, 307]), ([7, 37], [3, 5, 739]),
  ([3, 17, 19], [2, 2, 2, 1297]), ([3, 337], [3, 5, 13, 53]), ([3, 3, 109], [2, 71, 73]), ([1303], [5, 7, 7, 41]),
  ([673], [2, 2, 17, 157]), ([2, 2, 5, 7], [2, 5, 19, 59]), ([3, 269], [2, 2, 2, 2, 659]), ([2, 2, 2, 2, 3, 3, 3], [2, 2, 2, 3, 5, 7, 13]),
  ([409], [2, 2, 2, 2, 2, 2, 3, 3, 19]), ([2, 2, 2, 2, 3, 3], [2, 5, 19, 59]), ([5, 5, 7], [2, 2, 5, 13, 43]), ([2, 2, 2, 2, 2, 2, 13], [2, 2, 3, 877]),
  ([13, 53], [2, 2, 3, 7, 127]), ([2, 3, 73], [2, 2, 2, 3, 5, 7, 13]), ([13, 23], [2, 2, 5, 7, 79]), ([2, 2, 2, 2, 7, 19], [2, 2, 2, 2, 577])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b11321 : Segment 11321 11361 := fromTable 11321 40 w11321 (by decide +kernel)

private def w11361 : Array Witness := #[
  ([2, 3, 3, 5, 7], [3, 7, 7, 73]), ([2, 3, 3, 3, 13], [2, 2, 5, 13, 41]), ([3, 61], [2, 2, 5, 13, 43]), ([3, 3, 41], [3, 5, 733]),
  ([3, 3, 3, 37], [2, 71, 73]), ([2, 2, 3, 13], [2, 5, 19, 59]), ([3, 173], [2, 2, 2, 2, 2, 3, 113]), ([503], [5, 41, 53]),
  ([11, 31], [2, 2, 3, 919]), ([2, 5, 5, 7], [2, 2, 5, 19, 29]), ([397], [2, 3, 31, 59]), ([5, 103], [3, 7, 11, 47]),
  ([3, 163], [2, 2, 3, 907]), ([769], [3, 5, 7, 101]), ([11, 31], [2, 3, 3, 613]), ([3, 3, 7, 7], [3, 3, 3, 3, 3, 3, 3, 5]),
  ([2, 2, 67], [3, 7, 23, 23]), ([2, 2, 2, 3, 7], [2, 5, 19, 59]), ([3, 7, 31], [2, 2, 2, 3, 3, 149]), ([5, 7, 11], [3, 5, 733]),
  ([17, 29], [2, 2, 2, 1361]), ([2, 2, 7, 29], [2, 5, 7, 151]), ([3, 3, 37], [2, 5, 5, 13, 17]), ([2, 137], [2, 5, 11, 101]),
  ([631], [2, 19, 283]), ([2, 3, 61], [2, 2, 5, 19, 29]), ([5, 79], [2, 2, 2, 2, 3, 229]), ([263], [5, 5, 5, 89]),
  ([2, 2, 181], [3, 3, 3, 5, 79]), ([2, 2, 3, 3, 5], [2, 5, 19, 59]), ([2, 127], [7, 37, 43]), ([2, 2, 3, 31], [2, 2, 5, 19, 29]),
  ([11, 31], [2, 2, 3, 3, 307]), ([2, 673], [2, 2, 2, 2, 2, 2, 157]), ([5, 67], [2, 2, 5, 7, 79]), ([2, 2, 337], [2, 2, 2, 2, 2, 2, 157]),
  ([3, 3, 3, 19], [2, 2, 3, 907]), ([2, 2, 181], [2, 3, 3, 593]), ([7, 71], [2, 3, 23, 79]), ([3, 5, 37], [3, 3, 5, 241])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b11361 : Segment 11361 11401 := fromTable 11361 40 w11361 (by decide +kernel)

private def w11401 : Array Witness := #[
  ([3, 3, 3, 13], [2, 5, 5, 13, 17]), ([487], [5, 37, 59]), ([3, 3, 3, 5, 5], [2, 2, 2, 3, 3, 149]), ([1009], [3, 3, 3, 5, 7, 11]),
  ([3, 3, 5, 5], [2, 2, 5, 13, 43]), ([2, 2, 349], [2, 5, 7, 11, 13]), ([17, 43], [2, 2, 17, 157]), ([2, 2, 13, 17], [2, 2, 3, 877]),
  ([3, 7, 43], [2, 3, 17, 103]), ([2, 2, 2, 2, 61], [2, 3, 37, 47]), ([3, 7, 11], [2, 2, 5, 13, 43]), ([3, 109], [3, 5, 739]),
  ([19, 41], [2, 13, 409]), ([2, 2, 2, 2, 2, 2, 2, 7], [2, 3, 1753]), ([2, 2, 2, 2, 3, 37], [3, 3, 3, 3, 7, 17]), ([2, 2, 3, 3, 11], [2, 2, 5, 19, 29]),
  ([673], [2, 2, 2, 17, 79]), ([3, 3, 37], [3, 5, 739]), ([641], [2, 17, 317]), ([2, 3, 5, 7], [2, 5, 19, 59]),
  ([3, 3, 7, 11], [2, 2, 2, 3, 3, 149]), ([2, 5, 103], [2, 2, 2, 3, 433]), ([11, 61], [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 7]), ([2, 2, 61], [2, 2, 5, 13, 43]),
  ([5, 7], [2, 5, 17, 67]), ([631], [5, 17, 127]), ([97], [2, 5, 11, 103]), ([2, 2, 2, 31], [2, 2, 5, 13, 43]),
  ([3, 13], [2, 5, 17, 67]), ([3, 3, 5, 13], [3, 3, 5, 241]), ([2, 7, 23], [3, 7, 23, 23]), ([5, 73], [3, 7, 17, 31]),
  ([17, 37], [2, 2, 37, 73]), ([2, 2, 2, 2, 2, 2, 19], [2, 3, 13, 131]), ([3, 3, 5], [2, 5, 17, 67]), ([3, 3, 3, 13], [3, 5, 739]),
  ([2, 2, 2, 2, 37], [3, 3, 5, 241]), ([823], [5, 11, 193]), ([3, 157], [2, 2, 2, 3, 457]), ([5, 53], [3, 5, 5, 149])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b11401 : Segment 11401 11441 := fromTable 11401 40 w11401 (by decide +kernel)

private def w11441 : Array Witness := #[
  ([2, 2, 2, 67], [3, 5, 727]), ([2, 2, 13], [2, 5, 17, 67]), ([7, 67], [2, 3, 31, 59]), ([2, 2, 2, 2, 2, 2, 2, 7], [2, 2, 3, 3, 293]),
  ([3, 3, 53], [2, 2, 2, 3, 457]), ([2, 2, 2, 7], [2, 5, 17, 67]), ([13, 19], [2, 2, 2, 2, 2, 2, 5, 5, 7]), ([3, 101], [3, 5, 743]),
  ([7, 17], [2, 5, 11, 103]), ([2, 617], [2, 2, 2, 1277]), ([3, 3, 3, 3, 7], [2, 2, 3, 907]), ([13, 19], [3, 3, 3, 5, 83]),
  ([5, 113], [2, 2, 2, 1361]), ([2, 3, 233], [2, 2, 2, 3, 419]), ([3, 3, 3, 3, 5], [2, 5, 5, 13, 17]), ([2, 2, 3, 103], [2, 2, 5, 7, 73]),
  ([409], [2, 2, 2, 1381]), ([2, 3, 7, 19], [2, 2, 5, 13, 41]), ([7, 37], [2, 2, 2, 2, 2, 2, 5, 5, 7]), ([2, 5, 7], [2, 5, 17, 67]),
  ([2, 11, 37], [3, 3, 7, 13, 13]), ([2, 2, 2, 3, 3], [2, 5, 17, 67]), ([3, 157], [2, 2, 2, 2, 3, 229]), ([7, 37], [3, 3, 3, 5, 83]),
  ([281], [2, 2, 2, 2, 3, 233]), ([2, 11, 13], [2, 2, 5, 13, 43]), ([11, 29], [2, 2, 3, 929]), ([2, 3, 13], [2, 5, 17, 67]),
  ([3, 3, 53], [2, 2, 2, 2, 3, 229]), ([2, 3, 3, 5, 5], [2, 2, 5, 19, 29]), ([5, 73], [2, 3, 3, 617]), ([2, 2, 2, 3, 59], [2, 2, 2, 3, 419]),
  ([277], [2, 2, 3, 3, 311]), ([43], [7, 23, 71]), ([3, 13, 13], [2, 2, 2, 3, 457]), ([2, 2, 2, 7, 17], [2, 2, 3, 877]),
  ([5, 73], [2, 2, 2, 3, 463]), ([2, 3, 229], [2, 2, 2, 3, 421]), ([2, 11, 37], [3, 3, 3, 5, 79]), ([7, 7], [7, 23, 71])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b11441 : Segment 11441 11481 := fromTable 11441 40 w11441 (by decide +kernel)

private def w11481 : Array Witness := #[
  ([3, 151], [2, 2, 3, 919]), ([2, 3, 7, 11], [2, 2, 5, 19, 29]), ([3, 3, 17], [2, 5, 11, 103]), ([3, 7, 19], [3, 5, 739]),
  ([5, 5, 7, 7], [2, 2, 3, 3, 3, 5, 19]), ([2, 2, 109], [2, 5, 5, 13, 17]), ([3, 151], [2, 3, 3, 613]), ([2, 2, 7, 11], [2, 2, 5, 13, 43]),
  ([5, 5, 23], [2, 3, 17, 107]), ([2, 5, 31], [2, 2, 5, 13, 43]), ([2, 2, 2, 2, 31], [3, 5, 733]), ([17, 31], [3, 5, 17, 43]),
  ([5, 163], [2, 19, 281]), ([769], [3, 5, 5, 11, 13]), ([3, 5, 43], [2, 5, 5, 7, 31]), ([3, 3, 89], [3, 5, 23, 31]),
  ([17, 17], [2, 2, 2, 3, 467]), ([7, 29], [3, 3, 5, 251]), ([3, 13, 13], [2, 2, 2, 2, 3, 229]), ([5, 7, 23], [3, 5, 23, 31]),
  ([7, 101], [2, 3, 7, 257]), ([2, 3, 229], [2, 2, 2, 2, 3, 211]), ([11, 29], [2, 2, 2, 2, 3, 233]), ([2, 19, 19], [2, 3, 3, 599]),
  ([401], [2, 2, 2, 2, 2, 347]), ([2, 2, 2, 2, 43], [2, 3, 3, 601]), ([3, 241], [2, 2, 2, 2, 2, 337]), ([3, 5, 7, 11], [3, 7, 17, 29]),
  ([7, 7, 17], [2, 2, 17, 157]), ([5, 43], [3, 3, 5, 251]), ([2, 3, 67], [3, 7, 23, 23]), ([2, 2, 5, 7, 11], [2, 2, 3, 3, 277]),
  ([5, 13, 13], [2, 2, 3, 7, 127]), ([3, 17, 19], [3, 5, 19, 37]), ([11, 73], [2, 2, 2, 13, 103]), ([17, 19], [3, 7, 13, 41]),
  ([2, 43], [7, 23, 71]), ([2, 11, 37], [2, 2, 2, 2, 3, 223]), ([5, 107], [2, 2, 2, 1373]), ([3, 5, 5, 5], [3, 5, 743])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b11481 : Segment 11481 11521 := fromTable 11481 40 w11481 (by decide +kernel)

private def w11521 : Array Witness := #[
  ([2, 2, 109], [3, 5, 739]), ([5, 7, 13], [3, 7, 17, 31]), ([2, 3, 3, 23], [3, 7, 23, 23]), ([2, 97], [2, 5, 11, 103]),
  ([3, 5, 13], [2, 5, 11, 103]), ([3, 3, 29], [3, 5, 751]), ([3, 109], [2, 2, 2, 2, 2, 2, 5, 5, 7]), ([103], [5, 5, 457]),
  ([2, 7, 7], [7, 23, 71]), ([2, 5, 5, 7], [2, 2, 5, 13, 43]), ([5, 103], [2, 2, 2, 3, 3, 3, 3, 17]), ([3, 109], [3, 3, 3, 5, 83]),
  ([3, 3, 37], [2, 2, 2, 2, 2, 2, 5, 5, 7]), ([2, 13, 31], [2, 2, 2, 3, 3, 149]), ([17, 31], [2, 2, 2, 2, 2, 2, 2, 2, 43]), ([2, 2, 163], [2, 2, 3, 907]),
  ([2, 7, 43], [3, 3, 3, 3, 3, 3, 3, 5]), ([2, 2, 2, 2, 13], [2, 5, 11, 103]), ([5, 71], [2, 2, 2, 2, 3, 233]), ([5, 37], [3, 5, 757]),
  ([13, 41], [2, 2, 2, 2, 2, 2, 2, 2, 43]), ([2, 11, 37], [2, 2, 2, 3, 3, 149]), ([13, 23], [2, 2, 3, 937]), ([2, 13, 19], [2, 5, 5, 13, 17]),
  ([2, 5, 79], [3, 3, 5, 239]), ([2, 3, 61], [2, 2, 5, 13, 43]), ([2, 19, 19], [5, 5, 433]), ([229], [3, 7, 7, 7, 11]),
  ([257], [2, 2, 3, 941]), ([2, 3, 3, 5, 7], [2, 2, 2, 3, 5, 7, 13]), ([3, 3, 3, 13], [2, 2, 2, 2, 2, 2, 5, 5, 7]), ([2, 2, 3, 31], [2, 2, 5, 13, 43]),
  ([3, 5, 43], [2, 2, 3, 3, 3, 101]), ([2, 2, 2, 2, 2, 7], [2, 5, 11, 103]), ([11, 41], [2, 2, 2, 2, 2, 347]), ([3, 3, 29], [3, 3, 5, 251]),
  ([5, 11, 13], [2, 3, 13, 139]), ([5, 73], [3, 7, 13, 41]), ([5, 5, 37], [2, 13, 409]), ([2, 2, 2, 83], [2, 2, 2, 2, 3, 227])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b11521 : Segment 11521 11561 := fromTable 11521 40 w11521 (by decide +kernel)

private def w11561 : Array Witness := #[
  ([5, 7, 13], [2, 3, 3, 617]), ([3, 3, 3, 3, 17], [3, 5, 7, 97]), ([5, 103], [2, 2, 2, 1381]), ([2, 2, 11, 19], [2, 2, 2, 3, 3, 149]),
  ([373], [2, 2, 2, 1399]), ([2, 317], [2, 2, 3, 911]), ([13, 23], [2, 2, 3, 3, 313]), ([2, 7, 17], [2, 5, 11, 103]),
  ([2, 7, 41], [3, 5, 733]), ([5, 7, 7], [3, 5, 5, 151]), ([3, 3, 3, 17], [2, 2, 2, 3, 463]), ([2, 13, 29], [2, 3, 3, 601]),
  ([5, 103], [2, 3, 19, 97]), ([3, 73], [3, 5, 757]), ([2, 5, 67], [3, 5, 727]), ([2, 2, 3, 3, 11], [2, 2, 5, 13, 43]),
  ([3, 151], [2, 2, 3, 3, 3, 103]), ([743], [5, 11, 197]), ([5, 67], [2, 2, 3, 937]), ([3, 5, 47], [3, 5, 5, 5, 29]),
  ([577], [2, 2, 3, 7, 131]), ([2, 2, 7, 19], [2, 5, 5, 13, 17]), ([3, 3, 137], [2, 3, 3, 5, 5, 23]), ([2, 2, 2, 2, 71], [2, 2, 2, 2, 653]),
  ([463], [2, 67, 83]), ([3, 3, 29], [3, 5, 5, 151]), ([509], [2, 29, 191]), ([2, 13, 23], [2, 5, 7, 157]),
  ([7, 7, 13], [2, 2, 2, 37, 37]), ([2, 2, 5, 13], [2, 5, 11, 103]), ([1009], [2, 11, 13, 37]), ([607], [5, 13, 13, 13]),
  ([17, 19], [2, 5, 7, 7, 23]), ([439], [5, 23, 97]), ([3, 3, 3, 23], [2, 3, 31, 59]), ([2, 2, 2, 67], [2, 2, 5, 7, 79]),
  ([499], [2, 31, 179]), ([2, 2, 2, 3, 53], [2, 3, 1721]), ([3, 7, 19], [2, 2, 2, 2, 2, 2, 5, 5, 7]), ([2, 2, 2, 79], [2, 2, 2, 3, 457])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b11561 : Segment 11561 11601 := fromTable 11561 40 w11561 (by decide +kernel)

private def w11601 : Array Witness := #[
  ([877], [2, 2, 7, 383]), ([2, 2, 2, 2, 7, 7], [2, 3, 3, 601]), ([193], [2, 5, 7, 163]), ([3, 7, 19], [3, 3, 3, 5, 83]),
  ([5, 7], [2, 5, 13, 89]), ([2, 2, 2, 13, 19], [2, 3, 3, 5, 107]), ([23, 31], [2, 13, 419]), ([13, 61], [3, 5, 7, 103]),
  ([3, 13], [2, 5, 13, 89]), ([2, 2, 2, 5, 7], [2, 5, 11, 103]), ([2, 2, 2, 7, 11], [3, 5, 733]), ([2, 2, 2, 2, 2, 37], [2, 2, 3, 11, 79]),
  ([3, 139], [2, 2, 3, 3, 311]), ([2, 2, 3, 3, 29], [2, 5, 7, 151]), ([3, 3, 5], [2, 5, 13, 89]), ([3, 3, 7, 17], [3, 5, 19, 37]),
  ([2, 2, 7, 19], [3, 5, 739]), ([43], [5, 5, 463]), ([3, 137], [2, 2, 2, 3, 467]), ([2, 2, 157], [2, 2, 2, 2, 3, 229]),
  ([5, 157], [2, 2, 3, 3, 7, 43]), ([2, 2, 13], [2, 5, 13, 89]), ([3, 3, 11, 11], [2, 23, 229]), ([7, 7], [5, 5, 463]),
  ([353], [2, 2, 2, 1409]), ([2, 2, 2, 7], [2, 5, 13, 89]), ([2, 2, 2, 2, 47], [3, 5, 5, 5, 29]), ([3, 7, 13], [3, 5, 757]),
  ([3, 7, 41], [2, 2, 2, 2, 673]), ([2, 3, 3, 5, 5], [2, 2, 5, 13, 43]), ([2, 103], [5, 5, 457]), ([97], [3, 5, 769]),
  ([5, 103], [2, 3, 17, 109]), ([2, 2, 7, 23], [2, 5, 7, 157]), ([5, 73], [2, 5, 7, 7, 23]), ([2, 3, 3, 17], [2, 5, 11, 103]),
  ([5, 5, 37], [2, 2, 2, 13, 103]), ([503], [5, 17, 131]), ([5, 67], [2, 2, 2, 3, 3, 157]), ([2, 5, 7], [2, 5, 13, 89])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b11601 : Segment 11601 11641 := fromTable 11601 40 w11601 (by decide +kernel)

private def w11641 : Array Witness := #[
  ([409], [2, 2, 2, 2, 2, 3, 3, 3, 13]), ([2, 2, 2, 3, 3], [2, 5, 13, 89]), ([3, 5, 7, 7], [2, 2, 3, 3, 3, 101]), ([2, 2, 13, 13], [2, 2, 2, 3, 457]),
  ([2, 2, 5, 5, 5], [3, 5, 743]), ([19, 19], [5, 37, 61]), ([97], [2, 3, 5, 5, 7, 11]), ([2, 3, 13], [2, 5, 13, 89]),
  ([353], [2, 2, 2, 2, 2, 353]), ([2, 5, 223], [2, 2, 3, 5, 157]), ([2, 2, 2, 37], [3, 5, 757]), ([3, 3, 3, 17], [3, 7, 13, 41]),
  ([241], [2, 2, 3, 3, 317]), ([2, 2, 3, 7], [2, 5, 13, 89]), ([3, 173], [2, 2, 2, 2, 2, 2, 2, 3, 29]), ([2, 2, 151], [2, 2, 3, 3, 307]),
  ([2, 2, 2, 7, 7], [3, 5, 751]), ([2, 13, 23], [2, 2, 5, 7, 79]), ([2, 2, 2, 2, 19], [3, 5, 757]), ([2, 3, 3, 5], [2, 5, 13, 89]),
  ([2, 43], [5, 5, 463]), ([97], [3, 3, 5, 257]), ([17, 23], [2, 2, 2, 1409]), ([2, 2, 2, 2, 67], [2, 2, 2, 2, 2, 331]),
  ([1471], [2, 3, 1699]), ([2, 2, 2, 2, 3, 7], [2, 5, 11, 103]), ([3, 5, 37], [2, 2, 2, 3, 463]), ([2, 2, 13, 13], [2, 2, 2, 2, 3, 229]),
  ([7, 17], [2, 3, 5, 5, 7, 11]), ([3, 5, 17], [3, 5, 761]), ([2, 2, 2, 2, 2, 2, 2, 2], [3, 5, 761]), ([2, 2, 2, 7, 29], [2, 2, 2, 2, 2, 2, 157]),
  ([2, 7, 7], [5, 5, 463]), ([1171], [3, 3, 3, 389]), ([13, 23], [2, 2, 2, 2, 3, 3, 79]), ([19, 19], [5, 31, 73]),
  ([3, 3, 97], [2, 2, 37, 73]), ([3], [5, 5, 467]), ([2, 2], [5, 5, 467]), ([5, 11, 13], [3, 5, 17, 43])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b11641 : Segment 11641 11681 := fromTable 11641 40 w11641 (by decide +kernel)

private def w11681 : Array Witness := #[
  ([2, 3], [5, 5, 467]), ([2, 3, 193], [2, 2, 3, 877]), ([337], [2, 3, 31, 61]), ([7, 17], [3, 3, 5, 257]),
  ([5, 281], [2, 2, 2, 5, 257]), ([2, 5, 103], [2, 2, 2, 2, 2, 3, 3, 37]), ([13, 19], [2, 2, 2, 2, 5, 11, 13]), ([3, 3, 17], [3, 5, 769]),
  ([3, 3, 7, 19], [2, 2, 43, 61]), ([2, 2, 2, 3, 3, 5], [2, 5, 11, 103]), ([3, 3, 5, 13], [2, 3, 3, 617]), ([577], [3, 3, 5, 13, 19]),
  ([3, 3, 113], [2, 2, 17, 157]), ([2, 13, 19], [2, 2, 2, 2, 2, 2, 5, 5, 7]), ([2, 5, 43], [3, 5, 751]), ([223], [7, 11, 149]),
  ([3, 3, 5, 13], [2, 2, 2, 3, 463]), ([2, 2, 2, 2, 37], [2, 3, 3, 617]), ([7, 37], [2, 2, 2, 2, 5, 11, 13]), ([3, 5, 67], [3, 5, 23, 31]),
  ([3, 97], [2, 5, 7, 163]), ([2, 457], [2, 2, 3, 29, 31]), ([3, 3, 17], [2, 3, 5, 5, 7, 11]), ([2, 2, 2, 2, 37], [2, 2, 2, 3, 463]),
  ([2, 3, 3, 3, 3], [7, 17, 97]), ([2, 3, 193], [2, 2, 3, 3, 293]), ([3, 3, 3, 3, 3, 5], [2, 2, 43, 61]), ([2, 283], [2, 3, 3, 619]),
  ([7, 89], [2, 23, 241]), ([2, 281], [2, 2, 3, 929]), ([5, 67], [2, 2, 2, 2, 3, 3, 79]), ([2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [2, 2, 2, 2, 2, 2, 167]),
  ([17, 37], [2, 2, 17, 163]), ([2, 2, 2, 2, 2, 19], [2, 3, 3, 617]), ([13, 73], [2, 7, 769]), ([2, 2, 2, 71], [2, 2, 3, 929]),
  ([5, 61], [2, 2, 3, 3, 317]), ([3, 41], [3, 5, 773]), ([2, 2, 7, 13], [3, 5, 757]), ([2, 3, 5, 13], [2, 5, 11, 103])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b11681 : Segment 11681 11721 := fromTable 11681 40 w11681 (by decide +kernel)

private def w11721 : Array Witness := #[
  ([13, 29], [2, 2, 2, 2, 709]), ([2, 2, 2, 2, 5, 37], [2, 13, 337]), ([13, 29], [2, 3, 31, 61]), ([2, 2, 11, 29], [2, 2, 2, 2, 653]),
  ([2, 5, 37], [3, 5, 757]), ([2, 5, 83], [2, 2, 2, 2, 3, 227]), ([13, 19], [2, 2, 2, 5, 7, 41]), ([2, 2, 151], [2, 2, 3, 3, 3, 103]),
  ([2, 97], [3, 5, 769]), ([3, 5, 13], [3, 5, 769]), ([5, 59], [2, 2, 3, 953]), ([2, 2, 7, 19], [2, 2, 2, 2, 2, 2, 5, 5, 7]),
  ([317], [2, 2, 2, 1427]), ([2, 11, 31], [2, 2, 3, 3, 307]), ([2, 2, 2, 2, 2, 2, 5], [3, 5, 761]), ([991], [5, 7, 307]),
  ([5, 5, 13], [2, 2, 3, 3, 317]), ([7, 7, 7], [5, 43, 53]), ([7, 37], [2, 2, 2, 5, 7, 41]), ([5, 5, 37], [3, 5, 7, 103]),
  ([5, 89], [2, 2, 2, 2, 2, 353]), ([2, 2, 271], [2, 73, 73]), ([2, 2, 2, 2, 13], [3, 5, 769]), ([2, 97], [2, 3, 5, 5, 7, 11]),
  ([3, 5, 13], [2, 3, 5, 5, 7, 11]), ([2, 281], [2, 2, 2, 2, 3, 233]), ([3, 29], [2, 2, 5, 11, 53]), ([3, 5, 37], [3, 7, 13, 41]),
  ([2, 523], [7, 11, 139]), ([2, 2, 3, 5, 7], [2, 5, 11, 103]), ([3, 7, 23], [2, 2, 3, 3, 313]), ([2, 2, 139], [2, 2, 3, 3, 311]),
  ([2, 2, 2, 5, 5, 7], [3, 7, 17, 29]), ([2, 2, 2, 3, 3, 3, 7], [2, 3, 3, 569]), ([2, 2, 5, 17], [3, 5, 761]), ([5, 37], [3, 7, 19, 29]),
  ([2, 2, 2, 2, 3, 19], [3, 3, 5, 241]), ([2, 2, 2, 2, 13], [2, 3, 5, 5, 7, 11]), ([2, 2, 41], [3, 5, 773]), ([3, 5, 11], [3, 5, 773])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b11721 : Segment 11721 11761 := fromTable 11721 40 w11721 (by decide +kernel)

private def w11761 : Array Witness := #[
  ([19, 41], [2, 17, 17, 19]), ([2, 409], [2, 2, 2, 2, 2, 2, 3, 3, 19]), ([5, 7, 17], [2, 2, 2, 2, 2, 349]), ([2, 2, 233], [2, 2, 2, 2, 677]),
  ([2, 5, 7, 11], [3, 5, 733]), ([2, 2, 2, 2, 2, 3, 13], [2, 3, 1753]), ([5, 59], [2, 2, 2, 2, 3, 239]), ([2, 397], [2, 3, 31, 59]),
  ([2, 2, 3, 3, 19], [3, 5, 739]), ([2, 2, 199], [2, 3, 31, 59]), ([2, 2, 2, 2, 11], [3, 5, 773]), ([2, 3, 3, 61], [2, 3, 3, 593]),
  ([2, 2, 2, 2, 13], [3, 3, 5, 257]), ([2, 2, 2, 2, 2, 7], [2, 3, 5, 5, 7, 11]), ([7, 79], [2, 31, 181]), ([2, 2, 29], [2, 2, 5, 11, 53]),
  ([2, 229], [3, 7, 7, 7, 11]), ([3, 3, 5, 13], [3, 7, 13, 41]), ([17, 31], [2, 2, 29, 97]), ([2, 2, 2, 67], [2, 2, 3, 937]),
  ([3, 3, 41], [2, 2, 3, 3, 317]), ([2, 5, 79], [2, 2, 2, 2, 3, 229]), ([5, 67], [2, 2, 2, 3, 3, 3, 53]), ([2, 2, 2, 2, 2, 3, 13], [2, 2, 2, 3, 439]),
  ([211], [2, 3, 3, 643]), ([2, 17, 17], [2, 2, 2, 3, 467]), ([17], [2, 5, 11, 107]), ([2, 7, 17], [2, 3, 5, 5, 7, 11]),
  ([2, 2, 2, 2, 2, 7], [3, 3, 5, 257]), ([163], [7, 11, 151]), ([3, 3, 3, 13], [2, 2, 2, 2, 5, 11, 13]), ([2, 2, 2, 113], [2, 2, 2, 1361]),
  ([2, 3, 73], [3, 5, 757]), ([7, 97], [3, 3, 5, 13, 19]), ([2, 2, 2, 5, 5], [3, 5, 773]), ([2, 193], [2, 5, 7, 163]),
  ([7, 37], [2, 3, 3, 641]), ([17, 19], [3, 3, 3, 5, 5, 17]), ([2, 2, 2, 2, 2, 2, 2, 3], [3, 5, 761]), ([13, 97], [3, 3, 1171])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b11761 : Segment 11761 11801 := fromTable 11761 40 w11761 (by decide +kernel)

private def w11801 : Array Witness := #[
  ([2, 2, 2, 2, 2, 19], [3, 7, 13, 41]), ([2, 2, 2, 2, 2], [2, 5, 11, 107]), ([2, 7, 17], [3, 3, 5, 257]), ([2, 17], [2, 5, 11, 107]),
  ([293], [2, 2, 2, 1439]), ([2, 257], [2, 2, 3, 941]), ([3, 109], [2, 2, 2, 5, 7, 41]), ([2, 593], [2, 47, 113]),
  ([277], [2, 2, 3, 31, 31]), ([2, 2, 2, 5], [2, 5, 11, 107]), ([2, 127], [7, 13, 127]), ([1303], [3, 31, 113]),
  ([3, 3, 37], [2, 2, 2, 5, 7, 41]), ([2, 3, 173], [2, 2, 2, 3, 449]), ([2, 2, 5, 11], [3, 5, 773]), ([2, 2, 2, 2, 2, 29], [2, 2, 2, 1361]),
  ([2, 3, 3, 29], [3, 3, 5, 251]), ([2, 2, 2, 2, 3], [2, 5, 11, 107]), ([1069], [2, 5, 5, 5, 43]), ([2, 2, 3, 3, 31], [2, 2, 2, 2, 3, 223]),
  ([29, 53], [2, 2, 3, 857]), ([2, 11, 29], [2, 2, 2, 2, 3, 233]), ([7, 29], [2, 2, 5, 7, 83]), ([1087], [3, 3, 1193]),
  ([2, 2, 5, 13], [3, 3, 5, 257]), ([2, 2, 2, 2, 2, 13], [2, 5, 7, 163]), ([7, 37], [2, 2, 2, 2, 3, 241]), ([7, 29], [3, 5, 5, 5, 31]),
  ([811], [2, 7, 787]), ([2, 2, 3, 5], [2, 5, 11, 107]), ([3, 3, 3, 13], [2, 2, 2, 5, 7, 41]), ([2, 2, 2, 2, 7, 13], [2, 2, 2, 1297]),
  ([7, 97], [2, 3, 11, 13, 13]), ([2, 3, 29], [2, 2, 5, 11, 53]), ([5, 43], [2, 2, 5, 7, 83]), ([2, 2, 2, 2, 2, 17], [2, 2, 3, 941]),
  ([5, 89], [2, 2, 2, 2, 2, 2, 2, 89]), ([2, 2, 2, 2, 2, 3, 3], [2, 3, 5, 5, 7, 11]), ([3, 7, 19], [2, 2, 2, 2, 5, 11, 13]), ([5, 7], [3, 5, 787])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b11801 : Segment 11801 11841 := fromTable 11801 40 w11801 (by decide +kernel)

private def w11841 : Array Witness := #[
  ([2, 3, 41], [3, 5, 773]), ([2, 13, 23], [2, 2, 3, 937]), ([7, 7, 17], [2, 3, 5, 367]), ([3, 13], [3, 5, 787]),
  ([199], [2, 3, 3, 647]), ([2, 2, 5, 37], [2, 3, 3, 617]), ([2, 2, 2, 3, 13], [3, 5, 769]), ([2, 2, 2, 3, 3, 3, 3], [2, 2, 2, 2, 2, 2, 5, 5, 7]),
  ([197], [2, 2, 3, 971]), ([3, 3, 5], [3, 5, 787]), ([337], [2, 3, 19, 101]), ([2, 13, 17], [2, 5, 7, 163]),
  ([277], [2, 2, 2, 1447]), ([2, 2, 2, 73], [2, 5, 7, 7, 23]), ([3, 3, 5, 13], [2, 5, 7, 7, 23]), ([3, 5, 19], [3, 7, 19, 29]),
  ([2, 2, 13], [3, 5, 787]), ([2, 2, 2, 2, 2, 2, 7], [2, 5, 7, 163]), ([2, 2, 2, 3, 11], [3, 5, 773]), ([5, 7, 23], [3, 5, 11, 67]),
  ([2, 2, 2, 7], [3, 5, 787]), ([2, 2, 2, 3, 13], [2, 3, 5, 5, 7, 11]), ([2, 2, 73], [3, 7, 19, 29]), ([2, 2, 3, 67], [2, 2, 5, 7, 79]),
  ([5, 7, 7], [2, 2, 5, 7, 83]), ([2, 13, 23], [2, 2, 3, 3, 313]), ([2, 2, 2, 37], [3, 7, 19, 29]), ([2, 2, 2, 2, 2, 2, 3, 7], [2, 2, 3, 877]),
  ([3, 7, 41], [2, 2, 2, 2, 2, 2, 2, 2, 43]), ([5, 7], [3, 3, 5, 263]), ([2, 3, 3, 17], [3, 3, 5, 257]), ([2, 2, 2, 5, 19], [2, 2, 2, 3, 463]),
  ([3, 163], [2, 2, 2, 1423]), ([3, 13], [3, 3, 5, 263]), ([2, 5, 7], [3, 5, 787]), ([2, 2, 109], [2, 2, 2, 2, 5, 11, 13]),
  ([2, 2, 2, 3, 3], [3, 5, 787]), ([263], [5, 23, 101]), ([2, 2, 2, 13], [3, 5, 5, 157]), ([3, 3, 5], [3, 3, 5, 263])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b11841 : Segment 11841 11881 := fromTable 11841 40 w11841 (by decide +kernel)

private def w11881 : Array Witness := #[
  ([193], [2, 2, 2, 3, 487]), ([2, 2, 2, 103], [2, 3, 19, 97]), ([2, 3, 13], [3, 5, 787]), ([2, 2, 3, 3, 19], [2, 2, 2, 2, 2, 2, 5, 5, 7]),
  ([13, 17], [2, 2, 2, 2, 3, 3, 3, 3, 3, 3]), ([3, 3, 29], [3, 5, 5, 5, 31]), ([2, 2, 13], [3, 3, 5, 263]), ([2, 2, 7, 23], [2, 2, 3, 937]),
  ([2, 2, 3, 7], [3, 5, 787]), ([2, 281], [2, 2, 2, 2, 2, 2, 3, 59]), ([2, 2, 2, 7], [3, 3, 5, 263]), ([2, 2, 3, 83], [2, 2, 2, 2, 3, 227]),
  ([19, 37], [2, 3, 5, 373]), ([2, 241], [2, 2, 3, 3, 317]), ([2, 3, 3, 5], [3, 5, 787]), ([2, 2, 2, 71], [2, 2, 2, 2, 2, 2, 3, 59]),
  ([3, 3, 3, 19], [2, 2, 2, 1423]), ([2, 19, 37], [2, 2, 43, 61]), ([3, 5, 73], [2, 2, 37, 73]), ([2, 2, 2, 61], [2, 2, 3, 3, 317]),
  ([3, 3, 37], [2, 2, 2, 2, 3, 241]), ([2, 233], [2, 2, 3, 953]), ([3, 157], [2, 2, 2, 1429]), ([2, 2, 2, 3, 43], [2, 2, 2, 3, 3, 151]),
  ([2, 5, 7], [3, 3, 5, 263]), ([2, 401], [2, 2, 2, 2, 2, 347]), ([2, 2, 2, 3, 3], [3, 3, 5, 263]), ([2, 2, 2, 59], [2, 2, 3, 953]),
  ([3, 73], [2, 5, 7, 167]), ([2, 2, 2, 3, 3, 5], [2, 3, 5, 5, 7, 11]), ([2, 29, 37], [3, 3, 5, 7, 31]), ([2, 2, 2, 67], [2, 2, 2, 2, 3, 3, 79]),
  ([2, 3, 13], [3, 3, 5, 263]), ([2, 5, 67], [2, 2, 3, 937]), ([2, 2, 5, 7], [3, 5, 5, 157]), ([2, 2, 109], [2, 2, 2, 5, 7, 41]),
  ([3, 241], [2, 29, 193]), ([2, 2, 19, 23], [2, 3, 3, 5, 113]), ([2, 2, 3, 7], [3, 3, 5, 263]), ([2, 2, 2, 2, 53], [2, 2, 2, 2, 2, 2, 173])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b11881 : Segment 11881 11921 := fromTable 11881 40 w11881 (by decide +kernel)

private def w11921 : Array Witness := #[
  ([397], [2, 2, 43, 67]), ([2, 3, 3, 53], [2, 2, 2, 3, 457]), ([13, 23], [2, 2, 2, 1453]), ([5, 37], [3, 7, 13, 43]),
  ([2, 3, 3, 5], [3, 3, 5, 263]), ([2, 2, 11, 23], [2, 3, 17, 107]), ([7, 97], [2, 2, 2, 2, 19, 37]), ([2, 2, 2, 11, 13], [2, 2, 2, 2, 2, 337]),
  ([193], [2, 2, 2, 3, 3, 163]), ([5, 37], [3, 3, 3, 3, 5, 29]), ([2, 2, 3, 13], [3, 5, 5, 157]), ([2, 2, 2, 2, 2, 2, 2, 5], [2, 2, 3, 941]),
  ([3, 3, 79], [2, 31, 181]), ([3, 3, 3, 17], [3, 3, 3, 5, 5, 17]), ([181], [2, 3, 3, 653]), ([2, 409], [2, 3, 17, 109]),
  ([3, 7, 19], [2, 3, 3, 641]), ([2, 233], [2, 2, 2, 2, 3, 239]), ([397], [2, 29, 199]), ([2, 3, 5, 13], [2, 3, 5, 5, 7, 11]),
  ([2, 5, 37], [3, 7, 19, 29]), ([2, 2, 2, 103], [2, 3, 17, 109]), ([2, 2, 2, 3, 7], [3, 5, 5, 157]), ([2, 2, 2, 59], [2, 2, 2, 2, 3, 239]),
  ([3, 3, 3, 37], [2, 13, 421]), ([2, 3, 3, 53], [2, 2, 2, 2, 3, 229]), ([3, 271], [2, 19, 293]), ([2, 2, 113], [2, 2, 2, 3, 479]),
  ([5, 73], [2, 2, 2, 2, 2, 2, 181]), ([2, 11, 61], [2, 2, 2, 2, 3, 13, 17]), ([2, 2, 5, 19], [3, 7, 19, 29]), ([3, 13, 23], [3, 5, 11, 67]),
  ([2, 163], [7, 11, 151]), ([2, 601], [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 7]), ([2, 2, 3, 3, 5], [3, 5, 5, 157]), ([311], [5, 17, 137]),
  ([13, 17], [2, 2, 2, 3, 3, 163]), ([3, 73], [3, 7, 13, 43]), ([5, 47], [2, 2, 3, 977]), ([2, 2, 2, 2, 29], [2, 2, 2, 3, 479])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b11921 : Segment 11921 11961 := fromTable 11921 40 w11921 (by decide +kernel)

private def w11961 : Array Witness := #[
  ([11, 37], [2, 53, 109]), ([2, 2, 241], [2, 3, 3, 13, 47]), ([11, 19], [2, 3, 3, 653]), ([3, 73], [3, 3, 3, 3, 5, 29]),
  ([193], [2, 2, 3, 3, 3, 109]), ([2, 11, 29], [2, 2, 2, 2, 2, 2, 3, 59]), ([5, 67], [2, 2, 2, 2, 727]), ([2, 2, 2, 2, 47], [2, 2, 2, 2, 701]),
  ([173], [2, 2, 3, 983]), ([2, 2, 3, 5, 7], [2, 3, 5, 5, 7, 11]), ([7, 31], [2, 3, 3, 653]), ([2, 2, 7, 19], [2, 2, 2, 2, 5, 11, 13]),
  ([7, 43], [2, 2, 2, 1459]), ([2, 2, 109], [2, 3, 3, 641]), ([3, 5, 19], [2, 5, 7, 167]), ([2, 2, 2, 2, 2, 3, 3, 3], [2, 2, 2, 3, 463]),
  ([2, 5, 7, 13], [3, 7, 17, 31]), ([2, 353], [2, 2, 2, 1409]), ([3, 97], [2, 2, 2, 3, 487]), ([2, 7, 7, 11], [2, 3, 23, 79]),
  ([17, 19], [2, 3, 29, 67]), ([2, 2, 73], [2, 5, 7, 167]), ([5, 103], [2, 2, 47, 61]), ([2, 2, 2, 67], [2, 2, 2, 3, 3, 3, 53]),
  ([2, 3, 5, 7], [3, 5, 5, 157]), ([2, 2, 2, 37], [2, 5, 7, 167]), ([13, 67], [2, 2, 7, 397]), ([3, 3, 97], [3, 3, 5, 13, 19]),
  ([3, 5, 43], [2, 2, 2, 2, 709]), ([5, 13], [3, 3, 5, 5, 53]), ([13, 41], [2, 17, 337]), ([2, 3, 97], [2, 5, 7, 163]),
  ([13, 17], [2, 2, 3, 3, 3, 109]), ([2, 2, 2, 2, 19], [2, 5, 7, 167]), ([5, 7], [2, 2, 2, 5, 13, 23]), ([2, 211], [2, 3, 3, 643]),
  ([229], [2, 2, 2, 1471]), ([2, 7, 37], [2, 2, 2, 5, 7, 41]), ([3, 13], [2, 2, 2, 5, 13, 23]), ([2, 5, 73], [2, 5, 7, 7, 23])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b11961 : Segment 11961 12001 := fromTable 11961 40 w11961 (by decide +kernel)

private def w12001 : Array Witness := #[
  ([5, 13, 19], [2, 7, 769]), ([2, 353], [2, 2, 2, 2, 2, 353]), ([2, 2, 2, 2, 3, 3, 3], [3, 7, 19, 29]), ([2, 2, 109], [2, 2, 2, 2, 3, 241]),
  ([3, 3, 5], [2, 2, 2, 5, 13, 23]), ([2, 11, 41], [2, 2, 2, 2, 2, 347]), ([2, 19, 19], [5, 37, 61]), ([17, 19], [3, 5, 19, 41]),
  ([2, 3, 73], [3, 7, 19, 29]), ([2, 2, 5, 37], [2, 5, 7, 7, 23]), ([7, 67], [2, 29, 199]), ([2, 2, 13], [2, 2, 2, 5, 13, 23]),
  ([17, 79], [2, 5, 11, 97]), ([2, 229], [2, 2, 3, 3, 3, 107]), ([7, 41], [2, 2, 2, 2, 733]), ([2, 2, 2, 7], [2, 2, 2, 5, 13, 23]),
  ([2, 2, 2, 7, 7], [3, 5, 5, 5, 31]), ([3, 7, 13], [3, 3, 3, 3, 5, 29]), ([193], [2, 3, 3, 3, 3, 73]), ([2, 2, 7, 23], [2, 2, 2, 2, 3, 3, 79]),
  ([3, 7, 17], [2, 2, 2, 2, 3, 3, 3, 3, 3, 3]), ([577], [3, 5, 7, 109]), ([5, 73], [2, 3, 29, 67]), ([3, 5, 19], [3, 7, 13, 43]),
  ([163], [2, 3, 3, 659]), ([2, 7, 29], [2, 2, 5, 7, 83]), ([3, 97], [2, 2, 2, 3, 3, 163]), ([2, 2, 2, 7, 11], [2, 2, 3, 3, 317]),
  ([2, 2, 2, 13], [3, 3, 5, 5, 53]), ([2, 5, 7], [2, 2, 2, 5, 13, 23]), ([7, 41], [2, 2, 2, 2, 2, 367]), ([2, 2, 2, 3, 3], [2, 2, 2, 5, 13, 23]),
  ([3, 3, 31], [2, 3, 3, 653]), ([2, 2, 2, 2, 3, 13], [2, 5, 7, 163]), ([2, 2, 2, 37], [3, 7, 13, 43]), ([2, 2, 163], [2, 2, 2, 1423]),
  ([2, 2, 2, 2, 7], [3, 3, 5, 5, 53]), ([2, 3, 13], [2, 2, 2, 5, 13, 23]), ([3, 109], [2, 2, 2, 2, 2, 2, 3, 61]), ([2, 3, 5, 7, 7], [2, 5, 7, 151])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b12001 : Segment 12001 12041 := fromTable 12001 40 w12001 (by decide +kernel)

private def w12041 : Array Witness := #[
  ([2, 2, 2, 37], [3, 3, 3, 3, 5, 29]), ([2, 3, 3, 47], [2, 2, 3, 3, 311]), ([2, 2, 2, 2, 19], [3, 7, 13, 43]), ([2, 2, 3, 7], [2, 2, 2, 5, 13, 23]),
  ([3, 3, 37], [2, 2, 2, 2, 2, 2, 3, 61]), ([2, 197], [2, 2, 3, 971]), ([13, 17], [2, 3, 3, 3, 3, 73]), ([2, 2, 3, 67], [2, 2, 3, 937]),
  ([157], [2, 2, 3, 991]), ([2, 3, 3, 5], [2, 2, 2, 5, 13, 23]), ([3, 89], [2, 2, 2, 3, 491]), ([2, 2, 97], [2, 2, 2, 2, 3, 3, 3, 3, 3, 3]),
  ([5, 5, 13], [2, 2, 2, 2, 733]), ([3, 3, 5, 7], [3, 7, 13, 43]), ([2, 5, 13], [3, 3, 5, 5, 53]), ([2, 7, 37], [2, 3, 3, 641]),
  ([2, 2, 2, 2, 2, 3, 3, 3], [3, 7, 13, 41]), ([2, 313], [2, 2, 2, 1429]), ([3, 3, 43], [2, 2, 2, 1459]), ([3, 3, 5, 7], [3, 3, 3, 3, 5, 29]),
  ([13, 13], [2, 2, 3, 991]), ([2, 13, 19], [2, 2, 2, 2, 3, 241]), ([3, 97], [2, 2, 3, 3, 3, 109]), ([2, 2, 2, 79], [2, 2, 2, 1429]),
  ([2, 2, 5, 7], [3, 3, 5, 5, 53]), ([2, 3, 3, 5, 17], [2, 2, 2, 3, 439]), ([13, 13], [2, 3, 3, 661]), ([463], [5, 11, 211]),
  ([2, 2, 2, 2, 3, 3], [3, 3, 5, 5, 53]), ([2, 2, 5, 19], [2, 5, 7, 167]), ([13, 19], [2, 2, 2, 2, 739]), ([2, 2, 3, 67], [2, 2, 3, 3, 313]),
  ([157], [2, 2, 3, 3, 331]), ([2, 193], [2, 2, 2, 3, 487]), ([2, 2, 2, 3, 3, 7], [3, 7, 19, 29]), ([2, 2, 97], [2, 2, 2, 3, 487]),
  ([3, 181], [2, 73, 79]), ([2, 17, 23], [2, 2, 2, 2, 2, 353]), ([397], [2, 3, 3, 11, 59]), ([2, 2, 2, 2, 2, 13], [2, 2, 2, 2, 3, 3, 3, 3, 3, 3])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b12041 : Segment 12041 12081 := fromTable 12041 40 w12041 (by decide +kernel)

private def w12081 : Array Witness := #[
  ([2, 2, 3, 13], [3, 3, 5, 5, 53]), ([2, 2, 2, 2, 2, 3, 7], [2, 5, 7, 163]), ([7, 37], [2, 2, 2, 2, 739]), ([3, 193], [3, 5, 13, 59]),
  ([13, 13], [2, 2, 3, 3, 331]), ([2, 7, 37], [2, 2, 2, 2, 3, 241]), ([3, 277], [2, 2, 2, 3, 7, 67]), ([2, 2, 139], [2, 2, 3, 31, 31]),
  ([3, 3, 3, 41], [2, 17, 17, 19]), ([3, 3, 5, 23], [3, 5, 11, 67]), ([3, 5, 67], [2, 23, 241]), ([2, 2, 7, 23], [2, 2, 2, 3, 3, 3, 53]),
  ([2, 2, 2, 3, 7], [3, 3, 5, 5, 53]), ([2, 3, 109], [2, 2, 2, 2, 5, 11, 13]), ([313], [2, 43, 137]), ([2, 2, 3, 3, 23], [2, 2, 3, 3, 313]),
  ([3, 3, 41], [2, 2, 2, 2, 733]), ([2, 293], [2, 2, 2, 1439]), ([11, 37], [2, 2, 37, 79]), ([2, 2, 2, 47], [2, 2, 3, 977]),
  ([5, 67], [2, 3, 37, 53]), ([3, 3, 11, 13], [3, 5, 7, 103]), ([2, 2, 7, 13], [3, 7, 13, 43]), ([17, 19], [3, 3, 7, 11, 17]),
  ([2, 2, 3, 3, 5], [3, 3, 5, 5, 53]), ([71], [5, 29, 83]), ([3, 7, 23], [2, 2, 2, 1453]), ([2, 2, 13, 13], [2, 2, 2, 1429]),
  ([2, 2, 7, 13], [3, 3, 3, 3, 5, 29]), ([2, 5, 7, 7], [2, 2, 5, 7, 83]), ([3, 7, 19], [2, 2, 2, 2, 2, 2, 3, 61]), ([2, 2, 2, 2, 2, 2, 7], [2, 2, 2, 2, 3, 3, 3, 3, 3, 3]),
  ([5, 53], [2, 2, 2, 1481]), ([2, 2, 2, 2, 3, 3, 7], [2, 3, 3, 617]), ([337], [2, 3, 13, 151]), ([2, 181], [2, 3, 3, 653]),
  ([3, 97], [2, 3, 3, 3, 3, 73]), ([23], [5, 41, 59]), ([2, 2, 5, 19], [3, 7, 13, 43]), ([2, 2, 2, 7, 17], [2, 2, 2, 2, 2, 349])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b12081 : Segment 12081 12121 := fromTable 12081 40 w12081 (by decide +kernel)

private def w12121 : Array Witness := #[
  ([19, 23], [2, 2, 23, 127]), ([2, 193], [2, 2, 2, 3, 3, 163]), ([3, 7, 29], [2, 3, 19, 101]), ([2, 2, 97], [2, 2, 2, 3, 3, 163]),
  ([2, 2, 5, 19], [3, 3, 3, 3, 5, 29]), ([19, 19], [5, 13, 181]), ([3, 3, 67], [2, 2, 43, 67]), ([2, 3, 73], [2, 5, 7, 167]),
  ([193], [2, 2, 2, 2, 2, 373]), ([2, 13, 17], [2, 2, 2, 3, 487]), ([7, 101], [2, 2, 2, 2, 2, 3, 7, 17]), ([2, 2, 139], [2, 2, 2, 1447]),
  ([13, 17], [2, 2, 2, 1489]), ([2, 2, 3, 37], [2, 5, 7, 167]), ([2, 3, 5, 7], [3, 3, 5, 5, 53]), ([2, 2, 2, 2, 2, 2, 7], [2, 2, 2, 3, 487]),
  ([3, 5, 5, 19], [2, 2, 2, 13, 103]), ([2, 2, 2, 113], [2, 41, 137]), ([3, 5, 37], [2, 2, 2, 2, 2, 2, 181]), ([2, 2, 89], [2, 2, 2, 3, 491]),
  ([2, 23], [5, 41, 59]), ([2, 173], [2, 2, 3, 983]), ([5, 103], [2, 2, 3, 3, 17, 19]), ([3, 3, 3, 17], [3, 5, 19, 41]),
  ([3, 3, 67], [2, 29, 199]), ([5, 73], [3, 3, 7, 11, 17]), ([13, 19], [2, 2, 5, 5, 7, 17]), ([2, 2, 109], [2, 2, 2, 2, 2, 2, 3, 61]),
  ([5, 37], [2, 2, 3, 997]), ([2, 3, 3, 41], [2, 2, 3, 3, 317]), ([13, 19], [2, 2, 2, 2, 2, 2, 2, 3, 31]), ([2, 2, 2, 2, 23], [2, 2, 2, 3, 491]),
  ([3, 79], [2, 2, 3, 3, 331]), ([2, 3, 229], [2, 2, 5, 7, 7, 11]), ([7, 29], [2, 2, 2, 2, 3, 3, 83]), ([2, 2, 2, 3, 31], [2, 2, 3, 3, 317]),
  ([13, 17], [2, 2, 2, 2, 2, 373]), ([2, 193], [2, 2, 3, 3, 3, 109]), ([7, 37], [2, 2, 5, 5, 7, 17]), ([2, 2, 97], [2, 2, 3, 3, 3, 109])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b12121 : Segment 12121 12161 := fromTable 12121 40 w12121 (by decide +kernel)

private def w12161 : Array Witness := #[
  ([5, 37], [2, 2, 2, 3, 499]), ([2, 5, 89], [2, 2, 2, 1409]), ([7, 37], [2, 2, 2, 2, 2, 2, 2, 3, 31]), ([2, 2, 7, 17], [2, 2, 2, 3, 487]),
  ([173], [2, 2, 2, 1499]), ([1303], [3, 3, 17, 71]), ([5, 43], [2, 2, 2, 2, 3, 3, 83]), ([2, 2, 2, 67], [2, 2, 2, 2, 727]),
  ([3, 3, 5, 13], [2, 2, 2, 2, 2, 2, 181]), ([2, 2, 2, 2, 61], [2, 29, 193]), ([2, 2, 2, 2, 3, 3, 3], [3, 7, 13, 43]), ([2, 11, 19], [2, 3, 3, 653]),
  ([3, 103], [2, 2, 2, 1483]), ([2, 3, 113], [2, 2, 2, 3, 479]), ([3, 3, 3, 13], [2, 2, 2, 2, 739]), ([2, 2, 2, 2, 37], [2, 2, 2, 2, 2, 2, 181]),
  ([2, 71], [5, 29, 83]), ([2, 13, 17], [2, 2, 2, 3, 3, 163]), ([5, 47], [2, 2, 2, 1493]), ([2, 2, 127], [2, 2, 2, 1459]),
  ([139], [2, 3, 3, 3, 223]), ([2, 3, 3, 3, 13], [2, 2, 2, 5, 7, 41]), ([73], [2, 5, 7, 173]), ([2, 2, 2, 2, 2, 2, 7], [2, 2, 2, 3, 3, 163]),
  ([137], [2, 2, 2, 2, 3, 251]), ([2, 2, 2, 3, 3, 3, 3], [2, 3, 3, 641]), ([269], [2, 59, 101]), ([2, 163], [2, 3, 3, 659]),
  ([2, 2, 3, 37], [3, 3, 3, 3, 5, 29]), ([2, 7, 47], [2, 2, 3, 31, 31]), ([3, 101], [2, 2, 2, 2, 743]), ([127], [5, 19, 127]),
  ([3, 5, 31], [2, 2, 2, 2, 733]), ([2, 5, 47], [2, 2, 3, 977]), ([5, 31], [2, 2, 2, 5, 7, 43]), ([2, 2, 3, 3, 3, 7], [2, 2, 2, 2, 5, 11, 13]),
  ([5, 7, 7], [2, 2, 2, 2, 3, 3, 83]), ([2, 2, 3, 7, 13], [2, 3, 3, 617]), ([5, 73], [2, 61, 97]), ([2, 2, 2, 3, 67], [2, 2, 2, 2, 2, 331])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b12161 : Segment 12161 12201 := fromTable 12161 40 w12161 (by decide +kernel)

private def w12201 : Array Witness := #[
  ([7, 13], [2, 5, 7, 173]), ([2, 2, 2, 2, 43], [2, 3, 19, 101]), ([3, 97], [2, 2, 2, 1489]), ([2, 3, 3, 37], [2, 3, 3, 641]),
  ([5, 19], [2, 5, 7, 173]), ([2, 157], [2, 2, 3, 991]), ([3, 7, 19], [2, 2, 2, 2, 2, 3, 3, 41]), ([2, 2, 79], [2, 2, 3, 991]),
  ([5, 37], [2, 2, 2, 3, 3, 167]), ([2, 241], [2, 2, 2, 2, 733]), ([3, 3, 5, 17], [2, 59, 97]), ([2, 157], [2, 3, 3, 661]),
  ([3, 3, 29], [2, 2, 2, 2, 3, 3, 83]), ([2, 2, 79], [2, 3, 3, 661]), ([5, 5, 7], [2, 2, 2, 5, 7, 43]), ([2, 2, 2, 61], [2, 2, 2, 2, 733]),
  ([5, 7, 19], [2, 2, 2, 2, 2, 19, 19]), ([17, 19], [3, 5, 13, 61]), ([7, 29], [2, 2, 2, 2, 751]), ([2, 2, 2, 2, 2, 2, 7], [2, 2, 3, 3, 3, 109]),
  ([3, 37], [2, 5, 7, 173]), ([2, 13, 23], [2, 2, 2, 1453]), ([3, 61], [2, 2, 2, 5, 7, 43]), ([2, 2, 2, 2, 31], [2, 2, 2, 2, 733]),
  ([271], [2, 43, 139]), ([2, 229], [2, 2, 2, 1471]), ([3, 3, 13], [2, 5, 7, 173]), ([2, 2, 2, 2, 61], [2, 2, 29, 97]),
  ([3, 3, 3, 3, 5], [2, 2, 2, 2, 739]), ([127], [7, 7, 13, 19]), ([5, 43], [2, 2, 2, 2, 751]), ([2, 2, 79], [2, 2, 3, 3, 331]),
  ([3, 3, 37], [2, 2, 5, 5, 7, 17]), ([2, 7, 47], [2, 2, 2, 1447]), ([257], [2, 53, 113]), ([2, 13, 13], [2, 3, 3, 661]),
  ([149], [2, 2, 2, 1511]), ([2, 3, 7, 19], [2, 2, 2, 2, 5, 11, 13]), ([3, 3, 5, 11], [2, 2, 2, 2, 2, 367]), ([3, 3, 3, 17], [3, 3, 7, 11, 17])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b12201 : Segment 12201 12241 := fromTable 12201 40 w12201 (by decide +kernel)

private def w12241 : Array Witness := #[
  ([3, 3, 61], [2, 2, 37, 79]), ([2, 2, 2, 2, 2, 13], [2, 3, 3, 3, 3, 73]), ([3, 73], [2, 2, 2, 3, 3, 167]), ([2, 2, 109], [2, 2, 2, 2, 2, 3, 3, 41]),
  ([3, 3, 3, 5], [2, 5, 7, 173]), ([2, 3, 97], [2, 2, 2, 2, 3, 3, 3, 3, 3, 3]), ([3, 3, 7, 11], [2, 53, 109]), ([2, 2, 7, 17], [2, 2, 3, 3, 3, 109]),
  ([3, 7, 13], [2, 2, 2, 3, 499]), ([2, 2, 2, 2, 37], [2, 3, 29, 67]), ([11, 13], [2, 2, 3, 1009]), ([2, 2, 3, 3, 19], [2, 2, 2, 2, 3, 241]),
  ([3, 157], [2, 43, 137]), ([2, 13, 13], [2, 2, 3, 3, 331]), ([3, 3, 3, 13], [2, 2, 2, 2, 2, 2, 2, 3, 31]), ([2, 73], [2, 5, 7, 173]),
  ([11, 13], [2, 3, 3, 673]), ([2, 2, 37], [2, 5, 7, 173]), ([457], [2, 3, 7, 281]), ([2, 2, 2, 37], [2, 2, 3, 997]),
  ([5, 7, 7], [2, 2, 2, 2, 751]), ([2, 2, 2, 19], [2, 5, 7, 173]), ([5, 31], [2, 2, 3, 1009]), ([2, 2, 2, 2, 2, 2, 3, 3], [2, 2, 2, 3, 487]),
  ([3, 3, 5, 5], [2, 2, 2, 5, 7, 43]), ([2, 2, 2, 2, 2, 19], [2, 3, 29, 67]), ([5, 89], [2, 23, 257]), ([2, 2, 73], [2, 2, 2, 3, 499]),
  ([113], [2, 2, 3, 1013]), ([2, 3, 97], [2, 2, 2, 3, 487]), ([3, 7, 11], [2, 2, 2, 5, 7, 43]), ([2, 2, 2, 37], [2, 2, 2, 3, 499]),
  ([3, 7, 31], [2, 3, 13, 149]), ([2, 2, 2, 2, 2, 2, 7], [2, 3, 3, 3, 3, 73]), ([11, 13], [2, 2, 3, 3, 337]), ([2, 2, 103], [2, 2, 2, 1483]),
  ([3, 3, 29], [2, 2, 2, 2, 751]), ([2, 2, 181], [2, 53, 109]), ([3, 97], [2, 2, 3, 3, 3, 3, 37]), ([2, 2, 2, 2, 19], [2, 2, 2, 3, 499])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b12241 : Segment 12241 12281 := fromTable 12241 40 w12241 (by decide +kernel)

private def w12281 : Array Witness := #[
  ([3, 199], [2, 2, 23, 127]), ([2, 2, 2, 107], [2, 29, 197]), ([5, 5, 7], [2, 2, 3, 1009]), ([2, 2, 61], [2, 2, 2, 5, 7, 43]),
  ([13, 41], [2, 2, 2, 13, 113]), ([2, 409], [2, 2, 47, 61]), ([37], [2, 5, 5, 5, 7, 7]), ([2, 2, 2, 31], [2, 2, 2, 5, 7, 43]),
  ([5, 5, 7], [2, 3, 3, 673]), ([2, 197], [2, 2, 2, 1487]), ([3, 61], [2, 2, 3, 1009]), ([2, 7, 13], [2, 5, 7, 173]),
  ([3, 7, 17], [2, 2, 2, 2, 2, 373]), ([2, 5, 67], [2, 2, 2, 1453]), ([109], [2, 3, 3, 677]), ([2, 2, 2, 43], [2, 2, 2, 2, 3, 3, 83]),
  ([3, 61], [2, 3, 3, 673]), ([2, 193], [2, 2, 2, 1489]), ([3, 7, 19], [2, 2, 5, 5, 7, 17]), ([2, 5, 19], [2, 5, 7, 173]),
  ([5, 29], [2, 2, 3, 1013]), ([2, 2, 7, 17], [2, 3, 3, 3, 3, 73]), ([3, 7, 19], [2, 2, 2, 2, 2, 2, 2, 3, 31]), ([2, 17, 19], [2, 3, 29, 67]),
  ([3, 3, 3, 3, 5], [2, 2, 5, 5, 7, 17]), ([2, 5, 5, 17], [2, 2, 2, 2, 2, 2, 179]), ([3, 19], [2, 5, 5, 5, 7, 7]), ([5, 13], [3, 7, 11, 53]),
  ([3, 5, 19], [2, 2, 2, 3, 3, 167]), ([2, 2, 2, 3, 3, 3, 3, 3], [2, 71, 73]), ([11, 61], [2, 2, 2, 3, 5, 97]), ([2, 3, 3, 31], [2, 3, 3, 653]),
  ([3, 3, 7], [2, 5, 5, 5, 7, 7]), ([2, 5, 73], [2, 2, 2, 2, 2, 2, 181]), ([3, 61], [2, 2, 3, 3, 337]), ([2, 2, 73], [2, 2, 2, 3, 3, 167]),
  ([281], [2, 2, 3, 17, 59]), ([2, 13, 19], [2, 2, 2, 2, 739]), ([7, 19], [2, 3, 3, 677]), ([2, 139], [2, 3, 3, 3, 223])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b12281 : Segment 12281 12321 := fromTable 12281 40 w12281 (by decide +kernel)

private def w12321 : Array Witness := #[
  ([7, 61], [2, 19, 313]), ([2, 137], [2, 2, 2, 2, 3, 251]), ([13, 29], [2, 3, 11, 181]), ([2, 37], [2, 5, 5, 5, 7, 7]),
  ([7, 7, 17], [2, 2, 13, 13, 17]), ([2, 2, 19], [2, 5, 5, 5, 7, 7]), ([3, 5, 17], [2, 2, 2, 3, 503]), ([2, 2, 2, 2, 2, 2, 2, 2], [2, 2, 2, 3, 503]),
  ([101], [2, 2, 3, 1019]), ([2, 2, 13, 17], [2, 59, 97]), ([3, 73], [2, 2, 2, 2, 757]), ([2, 3, 37], [2, 5, 7, 173]),
  ([3, 3, 5, 5], [2, 2, 3, 1009]), ([2, 5, 37], [2, 2, 3, 997]), ([11, 13], [2, 2, 2, 2, 2, 3, 127]), ([2, 2, 109], [2, 2, 5, 5, 7, 17]),
  ([5, 73], [2, 2, 41, 73]), ([2, 2, 3, 19], [2, 5, 7, 173]), ([3, 3, 5, 5], [2, 3, 3, 673]), ([2, 2, 7, 13], [2, 2, 2, 3, 499]),
  ([433], [2, 2, 13, 229]), ([2, 7, 37], [2, 2, 2, 2, 739]), ([5, 79], [2, 2, 29, 103]), ([2, 3, 3, 13], [2, 5, 7, 173]),
  ([3, 7, 11], [2, 3, 3, 673]), ([2, 5, 37], [2, 2, 2, 3, 499]), ([2, 2, 2, 13], [3, 7, 11, 53]), ([3, 5, 7], [3, 7, 11, 53]),
  ([97], [2, 2, 3, 1021]), ([2, 5, 31], [2, 2, 2, 5, 7, 43]), ([17, 19], [2, 2, 31, 97]), ([2, 2, 61], [2, 2, 3, 1009]),
  ([5, 5, 5], [2, 2, 3, 1019]), ([2, 13, 17], [2, 2, 2, 1489]), ([2, 2, 2, 2, 7], [3, 7, 11, 53]), ([2, 2, 2, 31], [2, 2, 3, 1009]),
  ([109], [2, 2, 2, 1531]), ([2, 2, 3, 3, 3], [2, 5, 5, 5, 7, 7]), ([5, 31], [2, 2, 3, 3, 3, 113]), ([2, 2, 2, 43], [2, 2, 2, 2, 751])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b12321 : Segment 12321 12361 := fromTable 12321 40 w12321 (by decide +kernel)

private def w12361 : Array Witness := #[
  ([103], [2, 3, 3, 3, 227]), ([2, 2, 2, 31], [2, 3, 3, 673]), ([3, 7, 11], [2, 2, 3, 3, 337]), ([2, 3, 19], [2, 5, 5, 5, 7, 7]),
  ([211], [2, 59, 103]), ([2, 3, 79], [2, 2, 3, 991]), ([5, 5, 7], [2, 2, 2, 2, 2, 3, 127]), ([17, 19], [3, 5, 11, 73]),
  ([113], [2, 2, 2, 2, 2, 383]), ([2, 2, 11, 19], [2, 73, 79]), ([7, 17], [2, 2, 3, 1021]), ([2, 3, 79], [2, 3, 3, 661]),
  ([2, 5, 13], [3, 7, 11, 53]), ([2, 193], [2, 2, 3, 3, 3, 3, 37]), ([3, 53], [2, 2, 2, 3, 509]), ([2, 3, 3, 7], [2, 5, 5, 5, 7, 7]),
  ([89], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3]), ([2, 13, 17], [2, 2, 2, 2, 2, 373]), ([5, 5, 7], [2, 2, 3, 3, 3, 113]), ([2, 2, 2, 31], [2, 2, 3, 3, 337]),
  ([7, 19], [2, 2, 2, 1531]), ([2, 113], [2, 2, 3, 1013]), ([2, 2, 5, 7], [3, 7, 11, 53]), ([2, 2, 2, 2, 2, 2, 7], [2, 2, 2, 2, 2, 373]),
  ([3, 7, 13], [2, 2, 2, 2, 757]), ([2, 149], [2, 2, 2, 1511]), ([2, 2, 2, 2, 3, 3], [3, 7, 11, 53]), ([2, 2, 2, 29], [2, 2, 3, 1013]),
  ([13, 37], [2, 2, 13, 229]), ([2, 5, 5, 7], [2, 2, 2, 5, 7, 43]), ([5, 71], [2, 2, 3, 17, 59]), ([2, 2, 2, 2, 2, 2, 5], [2, 2, 2, 3, 503]),
  ([5, 73], [2, 2, 31, 97]), ([2, 11, 13], [2, 2, 3, 1009]), ([409], [2, 13, 461]), ([2, 2, 2, 2, 3, 3, 3], [2, 2, 3, 997]),
  ([3, 5, 19], [2, 2, 2, 2, 757]), ([2, 13, 19], [2, 2, 2, 2, 2, 2, 2, 3, 31]), ([2, 2, 3, 13], [3, 7, 11, 53]), ([2, 11, 13], [2, 3, 3, 673])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b12361 : Segment 12361 12401 := fromTable 12361 40 w12361 (by decide +kernel)

private def w12401 : Array Witness := #[
  ([97], [2, 2, 2, 2, 769]), ([2, 3, 73], [2, 2, 3, 997]), ([5, 23], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3]), ([2, 109], [2, 3, 3, 677]),
  ([3, 3, 17], [2, 2, 3, 1021]), ([2, 3, 61], [2, 2, 2, 5, 7, 43]), ([5, 5, 19], [2, 2, 19, 157]), ([2, 2, 2, 37], [2, 2, 2, 2, 757]),
  ([3, 7, 23], [2, 67, 89]), ([5, 73], [3, 5, 11, 73]), ([2, 2, 2, 3, 7], [3, 7, 11, 53]), ([2, 2, 5, 17], [2, 2, 2, 3, 503]),
  ([3, 5, 19], [2, 2, 2, 2, 2, 379]), ([2, 3, 73], [2, 2, 2, 3, 499]), ([337], [2, 3, 3, 11, 61]), ([2, 2, 2, 2, 19], [2, 2, 2, 2, 757]),
  ([3, 3, 5, 5], [2, 2, 2, 2, 2, 3, 127]), ([2, 11, 13], [2, 2, 3, 3, 337]), ([3, 3, 19], [2, 2, 2, 1531]), ([2, 2, 73], [2, 2, 2, 2, 2, 379]),
  ([5, 7, 13], [2, 31, 193]), ([2, 2, 7, 11], [2, 3, 3, 673]), ([7, 17], [2, 2, 2, 2, 769]), ([2, 2, 2, 37], [2, 2, 2, 2, 2, 379]),
  ([89], [2, 2, 2, 2, 3, 257]), ([2, 2, 2, 2, 37], [2, 61, 97]), ([229], [2, 3, 19, 107]), ([2, 2, 53], [2, 2, 2, 3, 509]),
  ([3, 3, 5, 5], [2, 2, 3, 3, 3, 113]), ([2, 101], [2, 2, 3, 1019]), ([3, 5, 17], [2, 2, 2, 2, 761]), ([2, 2, 2, 2, 2, 2, 2, 2], [2, 2, 2, 2, 761]),
  ([3, 5, 5, 13], [2, 17, 337]), ([2, 3, 127], [2, 2, 2, 1459]), ([3, 7, 11], [2, 2, 3, 3, 3, 113]), ([2, 2, 61], [2, 2, 2, 2, 2, 3, 127]),
  ([3, 3, 3, 7], [2, 2, 2, 1531]), ([2, 5, 5, 11], [2, 2, 2, 2, 743]), ([7, 283], [2, 3, 3, 7, 83]), ([43], [7, 7, 11, 23])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b12401 : Segment 12401 12441 := fromTable 12401 40 w12401 (by decide +kernel)

private def w12441 : Array Witness := #[
  ([229], [2, 2, 43, 71]), ([2, 5, 31], [2, 2, 3, 3, 337]), ([229], [2, 31, 197]), ([2, 2, 3, 3, 13], [2, 2, 2, 3, 499]),
  ([3, 109], [2, 73, 83]), ([7, 7], [7, 7, 11, 23]), ([3, 5, 13], [2, 2, 3, 1021]), ([2, 2, 61], [2, 2, 3, 3, 3, 113]),
  ([97], [2, 2, 2, 2, 2, 2, 193]), ([3, 5, 37], [3, 5, 13, 61]), ([5, 23], [2, 2, 2, 2, 3, 257]), ([2, 2, 2, 31], [2, 2, 3, 3, 3, 113]),
  ([2, 3, 5, 7], [3, 7, 11, 53]), ([2, 2, 11, 19], [2, 37, 157]), ([13, 29], [2, 3, 3, 11, 61]), ([2, 2, 2, 2, 2, 2, 2, 3], [2, 2, 2, 3, 503]),
  ([3, 3, 17], [2, 2, 2, 2, 769]), ([2, 5, 5, 7], [2, 2, 3, 1009]), ([17, 19], [2, 2, 2, 37, 41]), ([2, 2, 2, 2, 13], [2, 2, 3, 1021]),
  ([5, 7, 13], [2, 3, 3, 23, 29]), ([2, 3, 73], [2, 2, 2, 3, 3, 167]), ([7, 149], [2, 2, 5, 571]), ([2, 103], [2, 3, 3, 3, 227]),
  ([73], [2, 2, 2, 1549]), ([2, 89], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3]), ([229], [2, 29, 211]), ([2, 2, 3, 37], [2, 2, 2, 3, 3, 167]),
  ([73], [2, 2, 3, 1033]), ([23, 37], [3, 3, 1291]), ([7, 17], [2, 2, 2, 2, 2, 2, 193]), ([2, 2, 2, 23], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3]),
  ([3, 43], [2, 2, 2, 1543]), ([3, 73], [3, 5, 19, 43]), ([19, 23], [2, 13, 463]), ([2, 2, 2, 2, 2, 7], [2, 2, 3, 1021]),
  ([7, 79], [2, 2, 11, 271]), ([2, 5, 5, 5], [2, 2, 3, 1019]), ([3, 5, 17], [2, 2, 2, 2, 2, 2, 191]), ([2, 2, 2, 2, 2, 2, 2, 2], [2, 2, 2, 2, 2, 2, 191])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b12441 : Segment 12441 12481 := fromTable 12441 40 w12441 (by decide +kernel)

private def w12481 : Array Witness := #[
  ([3, 3, 61], [2, 2, 19, 157]), ([2, 113], [2, 2, 2, 2, 2, 383]), ([2, 43], [7, 7, 11, 23]), ([2, 2, 113], [2, 2, 2, 2, 2, 2, 2, 2, 47]),
  ([7, 257], [2, 3, 13, 137]), ([2, 2, 3, 31], [2, 3, 3, 673]), ([7, 13], [2, 2, 3, 1033]), ([223], [5, 11, 223]),
  ([3, 229], [2, 3, 7, 281]), ([2, 7, 17], [2, 2, 3, 1021]), ([5, 19], [2, 2, 3, 1033]), ([2, 2, 7, 13], [2, 2, 2, 2, 2, 379]),
  ([179], [2, 47, 131]), ([2, 3, 97], [2, 2, 2, 1489]), ([5, 7], [2, 2, 5, 7, 89]), ([2, 2, 2, 2, 17], [2, 2, 2, 2, 2, 2, 191]),
  ([3, 3, 3, 5, 7], [2, 2, 2, 2, 2, 19, 19]), ([2, 97], [2, 2, 2, 2, 769]), ([3, 13], [2, 2, 5, 7, 89]), ([2, 2, 7, 11], [2, 2, 2, 2, 2, 3, 127]),
  ([5, 73], [2, 2, 2, 37, 41]), ([2, 5, 31], [2, 2, 2, 2, 2, 3, 127]), ([3, 37], [2, 2, 2, 1549]), ([2, 2, 3, 29], [2, 2, 3, 1013]),
  ([3, 3, 5], [2, 2, 5, 7, 89]), ([2, 5, 7, 7], [2, 2, 2, 2, 751]), ([3, 37], [2, 2, 3, 1033]), ([2, 2, 5, 19], [2, 2, 2, 2, 2, 379]),
  ([5, 17], [2, 2, 2, 1553]), ([2, 2, 3, 3, 3, 3], [2, 3, 3, 677]), ([457], [2, 3, 7, 7, 41]), ([2, 2, 13], [2, 2, 5, 7, 89]),
  ([97], [2, 2, 2, 2, 2, 2, 2, 97]), ([2, 89], [2, 2, 2, 2, 3, 257]), ([373], [2, 13, 467]), ([2, 2, 2, 7], [2, 2, 5, 7, 89]),
  ([3, 7, 19], [2, 73, 83]), ([103], [5, 13, 191]), ([19, 37], [2, 2, 2, 7, 211]), ([2, 2, 2, 23], [2, 2, 2, 2, 3, 257])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b12481 : Segment 12481 12521 := fromTable 12481 40 w12481 (by decide +kernel)

private def w12521 : Array Witness := #[
  ([3, 5, 37], [2, 31, 193]), ([2, 2, 2, 2, 2, 17], [2, 53, 113]), ([3, 3, 3, 3, 5], [2, 73, 83]), ([2, 13, 23], [2, 67, 89]),
  ([53], [2, 2, 2, 1559]), ([2, 3, 3, 3, 13], [2, 2, 2, 2, 739]), ([3, 3, 3, 5], [2, 2, 2, 1549]), ([2, 2, 2, 2, 2, 7], [2, 2, 2, 2, 769]),
  ([61], [2, 2, 3, 1039]), ([2, 5, 7], [2, 2, 5, 7, 89]), ([3, 3, 3, 5], [2, 2, 3, 1033]), ([2, 2, 2, 3, 3], [2, 2, 5, 7, 89]),
  ([5, 17], [2, 2, 2, 2, 2, 389]), ([2, 3, 53], [2, 2, 2, 3, 509]), ([7, 17], [2, 2, 2, 2, 2, 2, 2, 97]), ([2, 2, 2, 2, 3, 13], [2, 2, 2, 1489]),
  ([199], [2, 31, 199]), ([2, 3, 13], [2, 2, 5, 7, 89]), ([5, 31], [2, 2, 2, 2, 2, 3, 3, 43]), ([2, 2, 37], [2, 2, 2, 1549]),
  ([2, 17, 19], [3, 5, 13, 61]), ([2, 73], [2, 2, 3, 1033]), ([7, 37], [2, 2, 37, 83]), ([2, 2, 3, 7], [2, 2, 5, 7, 89]),
  ([7, 11], [2, 2, 3, 1039]), ([2, 97], [2, 2, 2, 2, 2, 2, 193]), ([7, 13], [2, 2, 2, 3, 3, 173]), ([2, 2, 2, 19], [2, 2, 3, 1033]),
  ([5, 89], [2, 2, 2, 17, 89]), ([2, 3, 3, 5], [2, 2, 5, 7, 89]), ([5, 19], [2, 2, 2, 3, 3, 173]), ([2, 2, 2, 2, 2, 2, 2], [2, 2, 2, 1553]),
  ([61], [2, 2, 3, 3, 347]), ([2, 5, 5, 7], [2, 2, 3, 3, 3, 113]), ([3, 7, 29], [2, 3, 11, 181]), ([2, 2, 3, 37], [2, 2, 2, 2, 757]),
  ([5, 5, 11], [2, 3, 23, 89]), ([2, 3, 3, 17], [2, 2, 3, 1021]), ([5, 5, 7], [2, 2, 2, 2, 2, 3, 3, 43]), ([2, 2, 2, 17], [2, 2, 2, 1553])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b12521 : Segment 12521 12561 := fromTable 12521 40 w12521 (by decide +kernel)

private def w12561 : Array Witness := #[
  ([3, 31], [2, 2, 3, 1039]), ([2, 2, 7, 7], [2, 3, 3, 3, 229]), ([3, 3, 3, 5, 13], [2, 2, 2, 7, 193]), ([2, 2, 5, 13], [2, 2, 2, 2, 769]),
  ([2, 2, 5, 29], [3, 5, 17, 47]), ([2, 5, 23], [2, 2, 2, 2, 3, 257]), ([3, 3, 11], [2, 2, 3, 1039]), ([2, 2, 2, 5, 5], [2, 2, 2, 2, 773]),
  ([7, 11], [2, 2, 3, 3, 347]), ([3, 3, 5, 7], [3, 5, 19, 43]), ([2, 2, 2, 2, 7, 13], [3, 3, 5, 13, 19]), ([2, 67], [2, 3, 3, 691]),
  ([37], [2, 2, 2, 1567]), ([2, 7, 13], [2, 2, 2, 1549]), ([7, 31], [2, 37, 167]), ([2, 2, 2, 2, 2, 2, 2], [2, 2, 2, 2, 2, 389]),
  ([13, 79], [2, 3, 5, 5, 7, 11]), ([2, 53], [2, 2, 2, 1559]), ([7, 37], [2, 2, 2, 2, 2, 5, 7, 11]), ([2, 2, 3, 3, 13], [2, 2, 2, 2, 757]),
  ([5, 67], [2, 3, 13, 157]), ([2, 5, 19], [2, 2, 2, 1549]), ([3, 3, 29], [2, 61, 101]), ([2, 2, 2, 17], [2, 2, 2, 2, 2, 389]),
  ([3, 31], [2, 2, 3, 3, 347]), ([2, 5, 19], [2, 2, 3, 1033]), ([3, 3, 7, 11], [2, 19, 313]), ([2, 2, 5, 11], [2, 2, 2, 2, 773]),
  ([3, 5, 61], [2, 13, 449]), ([2, 61], [2, 2, 3, 1039]), ([3, 29], [2, 2, 2, 3, 521]), ([2, 2, 31], [2, 2, 3, 1039]),
  ([3, 19], [2, 2, 2, 1567]), ([2, 5, 17], [2, 2, 2, 1553]), ([3, 3, 3, 17], [2, 2, 2, 37, 41]), ([2, 2, 3, 3, 13], [2, 2, 2, 2, 2, 379]),
  ([29], [2, 2, 2, 1571]), ([2, 281], [2, 2, 3, 17, 59]), ([3, 3, 7], [2, 2, 2, 1567]), ([2, 2, 3, 3, 11], [2, 2, 3, 3, 3, 113])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b12561 : Segment 12561 12601 := fromTable 12561 40 w12561 (by decide +kernel)

private def w12601 : Array Witness := #[
  ([5, 97], [2, 2, 13, 233]), ([2, 73], [2, 2, 2, 3, 3, 173]), ([3, 97], [2, 2, 2, 3, 3, 3, 3, 19]), ([2, 2, 37], [2, 2, 2, 3, 3, 173]),
  ([5, 139], [2, 3, 5, 397]), ([2, 3, 3, 5, 7], [2, 2, 2, 3, 499]), ([3, 3, 3, 5, 5], [2, 2, 19, 157]), ([2, 2, 2, 19], [2, 2, 2, 3, 3, 173]),
  ([3, 3, 5, 5], [2, 2, 2, 2, 2, 3, 3, 43]), ([2, 37], [2, 2, 2, 1567]), ([3, 5, 13], [2, 2, 2, 2, 2, 2, 2, 97]), ([2, 2, 19], [2, 2, 2, 1567]),
  ([337], [2, 2, 3, 3, 11, 31]), ([2, 61], [2, 2, 3, 3, 347]), ([3, 7, 11], [2, 2, 2, 2, 2, 3, 3, 43]), ([2, 2, 31], [2, 2, 3, 3, 347]),
  ([5, 13], [2, 2, 2, 3, 523]), ([2, 5, 17], [2, 2, 2, 2, 2, 389]), ([157], [2, 3, 31, 67]), ([2, 2, 29], [2, 2, 2, 3, 521]),
  ([2, 103], [5, 13, 191]), ([2, 7, 11], [2, 2, 3, 1039]), ([13, 23], [2, 2, 3, 13, 79]), ([2, 2, 2, 2, 13], [2, 2, 2, 2, 2, 2, 2, 97]),
  ([2, 5, 37], [3, 5, 19, 43]), ([2, 29], [2, 2, 2, 1571]), ([5, 7], [2, 2, 2, 2, 787]), ([2, 2, 3, 17], [2, 2, 2, 1553]),
  ([41], [2, 2, 3, 1049]), ([2, 3, 3, 13], [2, 2, 3, 1033]), ([3, 13], [2, 2, 2, 2, 787]), ([2, 2, 2, 31], [2, 2, 2, 2, 2, 3, 3, 43]),
  ([3, 3, 241], [2, 2, 2, 2, 2, 3, 109]), ([2, 2, 2, 2, 43], [2, 3, 11, 181]), ([3, 3, 3, 13], [2, 2, 37, 83]), ([3, 3, 29], [3, 3, 5, 5, 5, 11]),
  ([3, 3, 5], [2, 2, 2, 2, 787]), ([2, 7, 13], [2, 2, 2, 3, 3, 173]), ([3, 7, 59], [2, 2, 2, 3, 5, 5, 19]), ([2, 2, 2, 2, 2, 2, 3], [2, 2, 2, 2, 2, 389])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b12601 : Segment 12601 12641 := fromTable 12601 40 w12601 (by decide +kernel)

private def w12641 : Array Witness := #[
  ([409], [2, 2, 2, 11, 139]), ([2, 3, 5, 13], [2, 2, 3, 1021]), ([5, 11], [2, 2, 3, 1049]), ([2, 2, 13], [2, 2, 2, 2, 787]),
  ([13], [2, 2, 2, 1579]), ([2, 7, 11], [2, 2, 3, 3, 347]), ([5, 13], [2, 3, 3, 3, 233]), ([2, 2, 2, 7], [2, 2, 2, 2, 787]),
  ([37], [2, 2, 3, 1051]), ([2, 3, 19], [2, 2, 2, 1567]), ([3, 7, 23], [2, 2, 2, 3, 3, 13, 13]), ([2, 2, 3, 17], [2, 2, 2, 2, 2, 389]),
  ([3, 7], [2, 2, 2, 1579]), ([2, 3, 31], [2, 2, 3, 1039]), ([37], [2, 3, 3, 701]), ([2, 2, 2, 13], [2, 2, 2, 3, 523]),
  ([3, 5, 7], [2, 2, 2, 3, 523]), ([2, 13], [2, 2, 2, 1579]), ([3, 17], [2, 2, 2, 2, 2, 2, 197]), ([2, 2, 7], [2, 2, 2, 1579]),
  ([3, 13, 31], [2, 2, 7, 409]), ([2, 5, 7], [2, 2, 2, 2, 787]), ([3, 5, 5], [2, 2, 3, 1049]), ([2, 2, 2, 3, 3], [2, 2, 2, 2, 787]),
  ([41], [2, 2, 2, 2, 3, 263]), ([2, 3, 3, 11], [2, 2, 3, 1039]), ([797], [2, 5, 1187]), ([2, 2, 3, 3], [2, 2, 2, 1579]),
  ([5], [2, 2, 2, 1583]), ([2, 3, 13], [2, 2, 2, 2, 787]), ([11, 13], [2, 2, 2, 2, 3, 3, 3, 29]), ([2, 2, 2], [2, 2, 2, 1583]),
  ([5, 73], [2, 2, 17, 181]), ([2, 5], [2, 2, 2, 1583]), ([3, 19], [2, 3, 3, 701]), ([2, 2, 3], [2, 2, 2, 1583]),
  ([5, 337], [2, 2, 2, 2, 3, 229]), ([2, 3, 29], [2, 2, 2, 3, 521]), ([5, 11], [2, 2, 2, 2, 3, 263]), ([2, 2, 2, 103], [2, 2, 2, 2, 3, 13, 19])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b12641 : Segment 12641 12681 := fromTable 12641 40 w12641 (by decide +kernel)

private def w12681 : Array Witness := #[
  ([3, 3, 7], [2, 3, 3, 701]), ([2, 3, 3, 5], [2, 2, 2, 2, 787]), ([5, 31], [2, 2, 2, 2, 3, 3, 3, 29]), ([2, 2, 3, 19], [2, 2, 2, 3, 3, 173]),
  ([3, 7, 37], [2, 2, 13, 229]), ([2, 37], [2, 2, 3, 1051]), ([3, 5, 7], [2, 3, 3, 3, 233]), ([2, 2, 19], [2, 2, 3, 1051]),
  ([7, 43], [2, 2, 19, 163]), ([2, 3, 3, 11], [2, 2, 3, 3, 347]), ([13, 19], [2, 2, 3, 17, 61]), ([2, 37], [2, 3, 3, 701]),
  ([2, 3, 73], [3, 5, 19, 43]), ([2, 2, 19], [2, 3, 3, 701]), ([3, 193], [2, 2, 13, 233]), ([2, 2, 2, 2, 3, 3], [2, 2, 2, 3, 523]),
  ([13, 43], [2, 3, 7, 17, 17]), ([103], [5, 11, 229]), ([3, 5, 5], [2, 2, 2, 2, 3, 263]), ([2, 2, 97], [2, 2, 2, 3, 3, 3, 3, 19]),
  ([13, 23], [2, 3, 3, 13, 53]), ([487], [5, 7, 349]), ([5, 5, 7], [2, 2, 2, 2, 3, 3, 3, 29]), ([2, 2, 2, 2, 2, 3], [2, 2, 2, 2, 2, 2, 197]),
  ([7, 101], [2, 7, 857]), ([2, 41], [2, 2, 2, 2, 3, 263]), ([2, 3, 3, 3, 3], [5, 13, 193]), ([2, 2, 2, 2, 3, 3], [2, 2, 3, 3, 349]),
  ([17, 67], [2, 5, 13, 89]), ([2, 3, 17], [2, 2, 2, 2, 2, 2, 197]), ([3, 61], [2, 2, 2, 2, 3, 3, 3, 29]), ([2, 2, 2, 11], [2, 2, 2, 2, 3, 263]),
  ([1009], [2, 2, 2, 7, 11, 19]), ([2, 2, 2, 7, 7], [2, 61, 101]), ([3, 101], [2, 2, 29, 107]), ([2, 2, 3, 5, 13], [2, 2, 2, 2, 2, 373]),
  ([3, 97], [2, 3, 19, 109]), ([2, 457], [2, 2, 13, 227]), ([241], [2, 17, 367]), ([2, 2, 3, 3, 3], [2, 2, 3, 1051])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b12681 : Segment 12681 12721 := fromTable 12681 40 w12681 (by decide +kernel)

private def w12721 : Array Witness := #[
  ([373], [2, 2, 3, 3, 7, 7, 7]), ([2, 2, 5, 7], [2, 3, 3, 3, 233]), ([2, 2, 3, 3, 13], [3, 5, 19, 43]), ([2, 2, 5, 5], [2, 2, 2, 2, 3, 263]),
  ([3, 3, 3, 3, 5], [2, 2, 2, 2, 2, 5, 7, 11]), ([2, 2, 3, 3, 3], [2, 3, 3, 701]), ([89], [2, 71, 89]), ([2, 2, 2, 3, 5], [2, 2, 2, 2, 2, 2, 197]),
  ([3, 7, 23], [2, 3, 13, 157]), ([2, 2, 2, 2, 7, 7], [2, 3, 11, 181]), ([3, 7, 7, 13], [2, 2, 5, 541]), ([2, 3, 19], [2, 3, 3, 701]),
  ([3, 11, 17], [2, 2, 17, 179]), ([2, 5, 11], [2, 2, 2, 2, 3, 263]), ([2, 2, 3, 3, 5, 7], [3, 3, 3, 5, 5, 17]), ([2, 199], [2, 31, 199]),
  ([3, 3, 19], [2, 61, 103]), ([2, 3, 3, 7], [2, 2, 3, 1051]), ([5, 43], [2, 2, 31, 101]), ([5, 13], [3, 5, 5, 13, 13]),
  ([5, 37], [2, 2, 43, 73]), ([2, 3, 5, 13], [2, 2, 2, 2, 2, 2, 193]), ([5, 7], [2, 2, 3, 3, 353]), ([2, 3, 3, 7], [2, 3, 3, 701]),
  ([359], [2, 11, 563]), ([2, 5, 71], [2, 2, 3, 17, 59]), ([3, 13], [2, 2, 3, 3, 353]), ([2, 5, 53], [2, 41, 149]),
  ([17], [2, 2, 3, 1061]), ([2, 2, 2, 3, 7], [2, 3, 3, 3, 233]), ([2, 463], [5, 5, 11, 43]), ([2, 2, 2, 2, 3, 7], [2, 2, 2, 2, 2, 2, 2, 97]),
  ([3, 3, 5], [2, 2, 3, 3, 353]), ([2, 13, 17], [2, 2, 2, 3, 3, 3, 3, 19]), ([3, 3, 3, 7], [2, 61, 103]), ([2, 2, 3, 11], [2, 2, 2, 2, 3, 263]),
  ([7, 23], [2, 2, 47, 67]), ([2, 3, 3, 5, 7], [2, 2, 2, 2, 2, 379]), ([3, 7, 11], [2, 2, 2, 2, 3, 3, 3, 29]), ([2, 2, 13], [2, 2, 3, 3, 353])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b12721 : Segment 12721 12761 := fromTable 12721 40 w12721 (by decide +kernel)

private def w12761 : Array Witness := #[
  ([3, 3, 149], [2, 2, 5, 571]), ([2, 2, 3, 3, 5], [2, 3, 3, 3, 233]), ([5, 7, 13], [2, 2, 17, 181]), ([2, 2, 2, 2, 2], [2, 2, 3, 1061]),
  ([7, 41], [2, 17, 367]), ([2, 17], [2, 2, 3, 1061]), ([2, 2, 2, 7, 7], [3, 3, 5, 5, 5, 11]), ([2, 2, 5, 37], [2, 2, 31, 97]),
  ([13], [2, 2, 3, 1063]), ([2, 2, 2, 3, 3, 13], [2, 61, 97]), ([3, 109], [2, 2, 3, 17, 61]), ([2, 2, 2, 5], [2, 2, 3, 1061]),
  ([5, 127], [2, 3, 7, 17, 17]), ([2, 3, 5, 5], [2, 2, 2, 2, 3, 263]), ([13], [2, 3, 3, 709]), ([2, 2, 2, 31], [2, 2, 2, 2, 3, 3, 3, 29]),
  ([3, 7], [2, 2, 3, 1063]), ([2, 5, 7], [2, 2, 3, 3, 353]), ([2, 2, 2, 13], [3, 5, 5, 13, 13]), ([2, 2, 2, 2, 3], [2, 2, 3, 1061]),
  ([2, 7, 29], [3, 3, 5, 5, 5, 11]), ([2, 13], [2, 2, 3, 1063]), ([3, 7], [2, 3, 3, 709]), ([2, 2, 7], [2, 2, 3, 1063]),
  ([3, 3, 29], [2, 2, 31, 101]), ([2, 3, 13], [2, 2, 3, 3, 353]), ([2, 2, 2, 2, 7], [3, 5, 5, 13, 13]), ([2, 13], [2, 3, 3, 709]),
  ([769], [2, 2, 5, 601]), ([2, 2, 7], [2, 3, 3, 709]), ([5, 97], [2, 3, 7, 293]), ([2, 2, 3, 3], [2, 2, 3, 1063]),
  ([13, 19], [2, 3, 3, 17, 41]), ([439], [5, 7, 353]), ([11, 31], [2, 13, 479]), ([2, 3, 7, 23], [2, 5, 7, 13, 13]),
  ([3, 67], [2, 2, 47, 67]), ([2, 2, 3, 3], [2, 3, 3, 709]), ([7, 53], [2, 2, 13, 239]), ([2, 13, 13], [2, 3, 31, 67])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b12761 : Segment 12761 12801 := fromTable 12761 40 w12761 (by decide +kernel)

private def w12801 : Array Witness := #[
  ([2, 103], [5, 11, 229]), ([2, 7, 37], [2, 2, 37, 83]), ([3, 3, 23], [2, 2, 47, 67]), ([2, 3, 7], [2, 3, 3, 709]),
  ([2, 5, 13], [3, 5, 5, 13, 13]), ([2, 3, 5, 13], [2, 2, 2, 2, 2, 2, 2, 97]), ([3, 7, 23], [2, 2, 3, 13, 79]), ([2, 2, 2, 2, 2, 2, 2, 2, 2], [2, 2, 2, 29, 53]),
  ([5, 13], [2, 2, 2, 3, 3, 3, 59]), ([2, 257], [2, 2, 2, 29, 53]), ([3, 7, 23], [2, 2, 2, 23, 67]), ([2, 193], [2, 3, 19, 109]),
  ([3, 5, 7, 7], [2, 3, 3, 11, 61]), ([2, 11, 13], [2, 2, 2, 2, 3, 3, 3, 29]), ([2, 2, 5, 7], [3, 5, 5, 13, 13]), ([2, 89], [2, 71, 89]),
  ([1249], [2, 2, 2, 2, 3, 241]), ([2, 2, 2, 7, 17], [2, 17, 349]), ([2, 2, 2, 2, 3, 3], [3, 5, 5, 13, 13]), ([2, 3, 3, 3, 13], [2, 73, 83]),
  ([19, 29], [2, 3, 5, 409]), ([2, 2, 2, 23], [2, 71, 89]), ([5, 79], [2, 2, 13, 239]), ([2, 3, 127], [2, 37, 163]),
  ([2, 3, 5, 19], [3, 5, 19, 43]), ([1423], [3, 3, 7, 181]), ([3, 3, 3, 5, 7], [2, 13, 457]), ([2, 2, 2, 2, 41], [2, 2, 17, 179]),
  ([31], [2, 3, 3, 3, 3, 79]), ([2, 2, 2, 2, 2, 3, 3, 3], [2, 31, 193]), ([2, 2, 3, 13], [3, 5, 5, 13, 13]), ([2, 7, 19], [2, 61, 103]),
  ([541], [2, 2, 7, 439]), ([2, 3, 3, 5, 5], [2, 2, 2, 2, 2, 3, 3, 43]), ([5, 7, 37], [2, 2, 5, 577]), ([2, 2, 7, 11], [2, 2, 2, 2, 3, 3, 3, 29]),
  ([17, 37], [2, 2, 2, 2, 7, 109]), ([23], [5, 11, 233]), ([2, 2, 2, 2, 2, 37], [3, 3, 5, 7, 37]), ([2, 2, 2, 2, 2, 17], [2, 2, 2, 29, 53])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b12801 : Segment 12801 12841 := fromTable 12801 40 w12801 (by decide +kernel)

private def w12841 : Array Witness := #[
  ([5, 29], [2, 2, 2, 3, 23, 23]), ([2, 2, 2, 2, 2, 13], [2, 3, 19, 109]), ([2, 2, 2, 3, 7], [3, 5, 5, 13, 13]), ([2, 3, 3, 29], [2, 61, 101]),
  ([11, 13], [2, 3, 29, 73]), ([2, 3, 7, 11], [2, 2, 2, 2, 2, 3, 3, 43]), ([193], [2, 3, 3, 19, 37]), ([2, 2, 2, 13], [2, 2, 2, 3, 3, 3, 59]),
  ([3, 5, 7], [2, 2, 2, 3, 3, 3, 59]), ([2, 769], [2, 2, 2, 2, 7, 101]), ([5, 7], [2, 2, 2, 2, 3, 3, 89]), ([2, 2, 2, 37], [2, 2, 43, 73]),
  ([3, 3, 3, 5, 7], [2, 2, 13, 229]), ([2, 2, 3, 53], [2, 41, 149]), ([3, 13], [2, 2, 2, 2, 3, 3, 89]), ([2, 2, 2, 2, 7], [2, 2, 2, 3, 3, 3, 59]),
  ([5, 31], [2, 3, 29, 73]), ([2, 2, 11, 11], [2, 23, 269]), ([3, 17, 29], [2, 2, 5, 569]), ([2, 31], [2, 3, 3, 3, 3, 79]),
  ([3, 3, 5], [2, 2, 2, 2, 3, 3, 89]), ([577], [3, 3, 3, 5, 7, 13]), ([3, 73], [2, 2, 29, 109]), ([2, 2, 67], [2, 2, 47, 67]),
  ([353], [2, 2, 2, 2, 2, 17, 23]), ([2, 5, 73], [2, 2, 2, 37, 41]), ([19, 31], [2, 7, 877]), ([2, 2, 13], [2, 2, 2, 2, 3, 3, 89]),
  ([29, 31], [2, 3, 3, 5, 7, 19]), ([2, 2, 2, 2, 2, 3, 3, 3], [2, 3, 3, 23, 29]), ([3, 89], [2, 2, 23, 137]), ([2, 2, 2, 7], [2, 2, 2, 2, 3, 3, 89]),
  ([181], [2, 2, 19, 167]), ([2, 5, 13], [2, 2, 2, 3, 3, 3, 59]), ([61], [2, 43, 149]), ([2, 2, 2, 2, 2, 2, 11], [2, 2, 17, 179]),
  ([5, 5, 7], [2, 3, 29, 73]), ([2, 5, 5, 7], [2, 2, 2, 2, 3, 3, 3, 29]), ([3, 3, 37], [2, 3, 3, 17, 41]), ([2, 2, 109], [2, 2, 3, 17, 61])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b12841 : Segment 12841 12881 := fromTable 12841 40 w12841 (by decide +kernel)

private def w12881 : Array Witness := #[
  ([109], [2, 2, 31, 103]), ([2, 2, 3, 73], [2, 3, 3, 23, 29]), ([11, 13], [2, 2, 5, 7, 7, 13]), ([2, 2, 5, 7], [2, 2, 2, 3, 3, 3, 59]),
  ([3, 61], [2, 3, 29, 73]), ([2, 5, 7], [2, 2, 2, 2, 3, 3, 89]), ([7, 97], [2, 2, 2, 2, 7, 109]), ([2, 2, 2, 3, 3], [2, 2, 2, 2, 3, 3, 89]),
  ([13, 43], [2, 3, 3, 5, 137]), ([2, 2, 3, 3, 3, 3], [2, 61, 103]), ([7, 11], [2, 43, 149]), ([2, 2, 2, 73], [2, 2, 17, 181]),
  ([7, 13], [2, 37, 173]), ([2, 3, 13], [2, 2, 2, 2, 3, 3, 89]), ([5, 31], [2, 2, 5, 7, 7, 13]), ([2, 2, 127], [2, 2, 19, 163]),
  ([5, 19], [2, 37, 173]), ([2, 2, 3, 43], [2, 41, 151]), ([5, 7], [2, 2, 2, 2, 2, 2, 3, 67]), ([2, 2, 3, 7], [2, 2, 2, 2, 3, 3, 89]),
  ([11, 19], [2, 2, 19, 167]), ([2, 2, 7, 17], [2, 3, 19, 109]), ([3, 13], [2, 2, 2, 2, 2, 2, 3, 67]), ([2, 3, 3, 29], [2, 41, 151]),
  ([7, 19], [2, 2, 31, 103]), ([2, 3, 3, 5], [2, 2, 2, 2, 3, 3, 89]), ([3, 31], [2, 43, 149]), ([2, 3, 3, 19], [2, 61, 103]),
  ([3, 3, 5], [2, 2, 2, 2, 2, 2, 3, 67]), ([2, 2, 3, 7, 7], [2, 61, 101]), ([19, 29], [2, 2, 2, 3, 5, 103]), ([2, 2, 2, 3, 7], [2, 2, 2, 3, 3, 3, 59]),
  ([3, 3, 11], [2, 43, 149]), ([2, 2, 3, 23], [2, 71, 89]), ([5, 7], [2, 2, 2, 2, 5, 7, 23]), ([2, 2, 13], [2, 2, 2, 2, 2, 2, 3, 67]),
  ([3, 7, 13], [2, 2, 29, 109]), ([2, 7, 23], [2, 2, 47, 67]), ([3, 13], [2, 2, 2, 2, 5, 7, 23]), ([2, 2, 2, 7], [2, 2, 2, 2, 2, 2, 3, 67])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b12881 : Segment 12881 12921 := fromTable 12881 40 w12881 (by decide +kernel)

private def w12921 : Array Witness := #[
  ([3, 5, 43], [2, 2, 3, 3, 11, 31]), ([2, 113], [2, 2, 2, 3, 23, 23]), ([3, 61], [2, 2, 5, 7, 7, 13]), ([2, 2, 3, 3, 5], [2, 2, 2, 3, 3, 3, 59]),
  ([3, 3, 5], [2, 2, 2, 2, 5, 7, 23]), ([2, 5, 37], [2, 2, 43, 73]), ([3, 3, 5, 5], [2, 3, 29, 73]), ([2, 2, 2, 29], [2, 2, 2, 3, 23, 23]),
  ([3, 5, 19], [2, 2, 29, 109]), ([2, 7, 29], [2, 2, 31, 101]), ([7, 37], [2, 2, 2, 2, 2, 2, 2, 3, 3, 11]), ([2, 2, 13], [2, 2, 2, 2, 5, 7, 23]),
  ([5, 11], [2, 47, 137]), ([2, 5, 7], [2, 2, 2, 2, 2, 2, 3, 67]), ([13, 17], [2, 3, 13, 163]), ([2, 2, 2, 7], [2, 2, 2, 2, 5, 7, 23]),
  ([3, 3, 3, 5], [2, 37, 173]), ([2, 2, 19], [2, 59, 109]), ([5, 13], [2, 41, 157]), ([2, 2, 2, 37], [2, 2, 29, 109]),
  ([1217], [2, 2, 3, 977]), ([2, 3, 13], [2, 2, 2, 2, 2, 2, 3, 67]), ([3, 3, 19], [2, 2, 31, 103]), ([2, 3, 3, 3, 7], [2, 61, 103]),
  ([3, 97], [2, 3, 3, 19, 37]), ([2, 2, 61], [2, 3, 29, 73]), ([3, 73], [2, 2, 2, 37, 43]), ([2, 2, 3, 7], [2, 2, 2, 2, 2, 2, 3, 67]),
  ([7, 23], [2, 2, 23, 139]), ([2, 5, 7], [2, 2, 2, 2, 5, 7, 23]), ([3, 3, 3, 3, 5], [2, 3, 3, 17, 41]), ([2, 2, 2, 3, 3], [2, 2, 2, 2, 5, 7, 23]),
  ([3, 5, 5], [2, 47, 137]), ([2, 3, 3, 5], [2, 2, 2, 2, 2, 2, 3, 67]), ([2, 5, 7, 13], [3, 5, 11, 73]), ([2, 2, 3, 3, 3, 13], [2, 2, 2, 2, 2, 19, 19]),
  ([5, 89], [2, 2, 2, 2, 2, 17, 23]), ([2, 3, 13], [2, 2, 2, 2, 5, 7, 23]), ([3, 3, 5, 7], [2, 2, 29, 109]), ([2, 41], [2, 47, 137])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b12921 : Segment 12921 12961 := fromTable 12921 40 w12921 (by decide +kernel)

private def w12961 : Array Witness := #[
  ([3, 3, 3, 7], [2, 2, 31, 103]), ([2, 7, 37], [2, 2, 3, 17, 61]), ([7, 43], [2, 13, 487]), ([2, 2, 3, 7], [2, 2, 2, 2, 5, 7, 23]),
  ([3, 3, 5, 5], [2, 2, 5, 7, 7, 13]), ([2, 2, 2, 11], [2, 47, 137]), ([3, 3, 3, 13], [2, 2, 2, 19, 83]), ([2, 7, 11], [2, 43, 149]),
  ([523], [2, 7, 7, 127]), ([2, 3, 3, 5], [2, 2, 2, 2, 5, 7, 23]), ([3, 7, 11], [2, 2, 5, 7, 7, 13]), ([2, 2, 2, 2, 23], [2, 2, 23, 137]),
  ([3, 97], [2, 17, 373]), ([2, 2, 2, 2, 31], [2, 17, 367]), ([3, 109], [2, 2, 2, 3, 17, 31]), ([2, 3, 19], [2, 59, 109]),
  ([13, 59], [2, 3, 5, 11, 37]), ([2, 2, 5, 5], [2, 47, 137]), ([3, 5, 7], [2, 41, 157]), ([2, 2, 2, 2, 3, 3, 7], [2, 2, 41, 73]),
  ([3, 3, 37], [2, 2, 2, 3, 17, 31]), ([2, 2, 109], [2, 3, 3, 17, 41]), ([3, 3, 59], [2, 2, 11, 283]), ([2, 7, 13], [2, 37, 173]),
  ([13, 19], [2, 3, 11, 193]), ([2, 2, 2, 2, 7], [2, 41, 157]), ([5, 7, 13], [2, 2, 13, 241]), ([2, 5, 11], [2, 47, 137]),
  ([3, 67], [2, 2, 23, 139]), ([2, 109], [2, 2, 31, 103]), ([157], [2, 3, 3, 23, 31]), ([2, 5, 19], [2, 37, 173]),
  ([3, 7, 17], [2, 2, 3, 3, 3, 3, 3, 13]), ([2, 3, 73], [2, 2, 43, 73]), ([61], [2, 29, 223]), ([2, 2, 3, 3, 23], [2, 2, 2, 3, 3, 13, 13]),
  ([5, 13], [2, 2, 53, 61]), ([2, 3, 67], [2, 2, 47, 67]), ([3, 109], [2, 2, 2, 2, 2, 2, 2, 3, 3, 11]), ([2, 3, 31], [2, 43, 149])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b12961 : Segment 12961 13001 := fromTable 12961 40 w12961 (by decide +kernel)

private def w13001 : Array Witness := #[
  ([3, 7, 13], [2, 2, 2, 37, 43]), ([2, 2, 2, 2, 2, 2, 3, 3], [2, 3, 19, 109]), ([13, 13], [2, 3, 3, 23, 31]), ([2, 5, 13], [2, 41, 157]),
  ([19], [2, 43, 151]), ([2, 409], [2, 2, 11, 277]), ([3, 5, 127], [2, 7, 13, 61]), ([2, 2, 7, 13], [2, 2, 29, 109]),
  ([3, 3, 3, 3, 13], [2, 2, 7, 7, 61]), ([2, 2, 3, 11], [2, 47, 137]), ([7, 11], [2, 29, 223]), ([2, 3, 3, 11], [2, 43, 149]),
  ([3, 3, 3], [2, 43, 151]), ([2, 2, 5, 7], [2, 41, 157]), ([89], [2, 23, 281]), ([2, 5, 103], [2, 13, 461]),
  ([17, 19], [2, 11, 577]), ([2, 2, 2, 2, 3, 3], [2, 41, 157]), ([11, 13], [2, 2, 3, 29, 37]), ([2, 2, 73], [2, 2, 2, 37, 43]),
  ([5, 13], [2, 2, 41, 79]), ([2, 193], [2, 2, 3, 3, 3, 3, 3, 13]), ([3, 3, 3, 13], [2, 2, 2, 2, 2, 2, 2, 3, 3, 11]), ([2, 19], [2, 43, 151]),
  ([11, 13], [2, 3, 19, 113]), ([2, 11, 13], [2, 2, 5, 7, 7, 13]), ([3, 31], [2, 29, 223]), ([2, 3, 5, 5], [2, 47, 137]),
  ([2, 3, 3, 3, 41], [3, 5, 7, 103]), ([2, 2, 3, 13], [2, 41, 157]), ([5, 31], [2, 2, 3, 29, 37]), ([2, 2, 2, 2, 19], [2, 2, 2, 37, 43]),
  ([3, 3, 11], [2, 29, 223]), ([2, 2, 2, 2, 2, 37], [2, 3, 5, 5, 79]), ([2, 2, 3, 5, 19], [3, 5, 13, 61]), ([2, 2, 2, 13], [2, 2, 53, 61]),
  ([3, 5, 7], [2, 2, 53, 61]), ([2, 7, 19], [2, 2, 31, 103]), ([13, 19], [2, 2, 2, 3, 13, 41]), ([2, 3, 3, 3], [2, 43, 151])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b13001 : Segment 13001 13041 := fromTable 13001 40 w13001 (by decide +kernel)

private def w13041 : Array Witness := #[
  ([5, 23], [2, 23, 281]), ([2, 2, 2, 3, 7], [2, 41, 157]), ([3, 3, 5, 7], [2, 2, 2, 37, 43]), ([2, 2, 2, 2, 7], [2, 2, 53, 61]),
  ([23, 37], [2, 7, 13, 67]), ([2, 3, 3, 29], [2, 2, 31, 101]), ([3, 7, 19], [2, 2, 2, 3, 17, 31]), ([2, 2, 7, 11], [2, 2, 5, 7, 7, 13]),
  ([3, 3, 43], [2, 13, 487]), ([2, 5, 31], [2, 2, 5, 7, 7, 13]), ([5, 5, 7], [2, 2, 3, 29, 37]), ([2, 5, 5, 7], [2, 3, 29, 73]),
  ([5, 73], [2, 2, 2, 2, 13, 61]), ([2, 2, 3, 3, 5], [2, 41, 157]), ([3, 3, 61], [2, 13, 13, 37]), ([2, 61], [2, 29, 223]),
  ([5, 5, 7], [2, 3, 19, 113]), ([2, 2, 31], [2, 29, 223]), ([3, 61], [2, 2, 3, 29, 37]), ([2, 2, 2, 13], [2, 2, 41, 79]),
  ([3, 5, 7], [2, 2, 41, 79]), ([2, 5, 13], [2, 2, 53, 61]), ([7, 37], [2, 2, 3, 11, 97]), ([2, 7, 23], [2, 23, 277]),
  ([3, 61], [2, 3, 19, 113]), ([2, 2, 2, 2, 2, 2, 19], [2, 3, 5, 5, 79]), ([3, 17, 37], [2, 2, 5, 13, 43]), ([2, 2, 2, 2, 7], [2, 2, 41, 79]),
  ([3, 5, 47], [2, 2, 11, 281]), ([2, 2, 97], [2, 17, 373]), ([5, 37], [2, 17, 379]), ([2, 2, 5, 7], [2, 2, 53, 61]),
  ([13, 61], [2, 2, 2, 5, 307]), ([2, 2, 3, 31], [2, 3, 29, 73]), ([5, 13, 19], [2, 2, 2, 2, 2, 2, 5, 37]), ([2, 2, 2, 2, 3, 3], [2, 2, 53, 61]),
  ([3, 3, 3, 3, 5], [2, 2, 2, 2, 2, 2, 2, 3, 3, 11]), ([2, 13, 17], [2, 2, 3, 3, 3, 3, 3, 13]), ([3, 7, 13], [2, 19, 337]), ([3, 5, 67], [3, 5, 5, 7, 23])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b13041 : Segment 13041 13081 := fromTable 13041 40 w13041 (by decide +kernel)

private def w13081 : Array Witness := #[
  ([601], [2, 2, 2, 2, 2, 2, 3, 5, 13]), ([2, 3, 73], [2, 2, 29, 109]), ([11, 73], [2, 2, 2, 5, 307]), ([2, 3, 5, 7], [2, 41, 157]),
  ([67], [2, 23, 283]), ([2, 5, 13], [2, 2, 41, 79]), ([457], [2, 3, 5, 421]), ([2, 7, 11], [2, 29, 223]),
  ([3, 3, 3, 13], [2, 3, 11, 193]), ([2, 5, 5, 7], [2, 2, 5, 7, 7, 13]), ([3, 5, 19], [2, 19, 337]), ([2, 2, 7, 13], [2, 2, 2, 37, 43]),
  ([3, 3, 7, 13], [2, 17, 19, 19]), ([2, 2, 2, 7, 11], [2, 17, 367]), ([5, 7, 43], [2, 5, 19, 61]), ([2, 2, 5, 7], [2, 2, 41, 79]),
  ([11, 13], [2, 3, 17, 127]), ([2, 2, 73], [2, 19, 337]), ([17, 31], [2, 2, 7, 449]), ([5, 13], [3, 5, 11, 79]),
  ([19], [2, 31, 211]), ([2, 2, 2, 37], [2, 19, 337]), ([13, 29], [2, 3, 3, 7, 101]), ([2, 89], [2, 23, 281]),
  ([3, 73], [2, 17, 379]), ([2, 3, 61], [2, 2, 5, 7, 7, 13]), ([3, 3, 5, 5], [2, 3, 19, 113]), ([2, 2, 5, 19], [2, 2, 2, 37, 43]),
  ([3, 3, 3], [2, 31, 211]), ([2, 2, 2, 23], [2, 23, 281]), ([13, 103], [2, 2, 3, 3, 3, 109]), ([2, 2, 3, 13], [2, 2, 41, 79]),
  ([3, 7, 11], [2, 3, 19, 113]), ([2, 3, 3, 19], [2, 2, 31, 103]), ([5, 139], [2, 2, 3, 3, 3, 5, 23]), ([271], [5, 7, 367]),
  ([5, 29], [2, 2, 3, 23, 47]), ([2, 3, 7, 19], [2, 2, 2, 2, 2, 5, 7, 11]), ([3, 109], [2, 2, 2, 3, 13, 41]), ([2, 19], [2, 31, 211])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b13081 : Segment 13081 13121 := fromTable 13081 40 w13081 (by decide +kernel)

private def w13121 : Array Witness := #[
  ([3, 3, 5, 7], [2, 19, 337]), ([2, 2, 3, 3, 29], [2, 3, 3, 11, 61]), ([3, 113], [2, 2, 2, 2, 17, 47]), ([2, 2, 2, 3, 7], [2, 2, 41, 79]),
  ([3, 29], [2, 3, 41, 53]), ([2, 2, 61], [2, 3, 19, 113]), ([1297], [2, 5, 7, 13, 13]), ([2, 5, 5, 13], [2, 17, 367]),
  ([5, 5, 7], [2, 3, 17, 127]), ([2, 2, 2, 31], [2, 3, 19, 113]), ([3, 109], [2, 2, 3, 11, 97]), ([2, 3, 3, 11], [2, 29, 223]),
  ([3, 11, 19], [2, 13, 13, 37]), ([2, 7, 37], [2, 2, 2, 19, 83]), ([113], [2, 17, 383]), ([2, 3, 3, 3], [2, 31, 211]),
  ([3, 61], [2, 3, 17, 127]), ([2, 3, 89], [2, 2, 23, 137]), ([2, 2, 2, 13], [3, 5, 11, 79]), ([3, 5, 7], [3, 5, 11, 79]),
  ([2, 3, 19, 71], [7, 7, 103]), ([2, 3, 5, 7], [2, 2, 53, 61]), ([3, 7, 7], [2, 2, 3, 3, 19, 19]), ([2, 3, 67], [2, 23, 277]),
  ([89], [2, 2, 2, 2, 2, 2, 2, 2, 3, 17]), ([2, 3, 3, 3, 13], [2, 2, 3, 17, 61]), ([2, 2, 2, 2, 7], [3, 5, 11, 79]), ([2, 157], [2, 3, 3, 23, 31]),
  ([5, 7, 13], [2, 11, 577]), ([2, 2, 79], [2, 3, 3, 23, 31]), ([7, 29], [2, 2, 3, 13, 83]), ([2, 67], [2, 23, 283]),
  ([89], [2, 2, 2, 23, 71]), ([2, 2, 29], [2, 3, 41, 53]), ([181], [2, 13, 499]), ([2, 5, 23], [2, 23, 281]),
  ([3, 7, 31], [2, 13, 13, 37]), ([2, 2, 7, 17], [2, 17, 373]), ([3, 17], [2, 2, 29, 113]), ([2, 2, 2, 2, 3, 3, 3], [2, 2, 2, 37, 43])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b13121 : Segment 13121 13161 := fromTable 13121 40 w13121 (by decide +kernel)

private def w13161 : Array Witness := #[
  ([3, 17, 43], [2, 2, 2, 3, 457]), ([2, 11, 13], [2, 2, 3, 29, 37]), ([5, 13], [2, 3, 37, 59]), ([2, 3, 7, 11], [2, 3, 29, 73]),
  ([2, 5, 13], [3, 5, 11, 79]), ([2, 3, 5, 7], [2, 2, 41, 79]), ([5, 29], [2, 17, 383]), ([2, 2, 43], [2, 2, 3, 3, 19, 19]),
  ([457], [2, 2, 2, 7, 227]), ([2, 2, 7, 13], [2, 19, 337]), ([5], [2, 29, 227]), ([2, 2, 2, 2, 2, 2], [2, 2, 29, 113]),
  ([3, 7, 43], [2, 3, 5, 409]), ([2, 2, 2], [2, 29, 227]), ([2, 2, 5, 7], [3, 5, 11, 79]), ([2, 5], [2, 29, 227]),
  ([409], [2, 2, 2, 2, 2, 3, 7, 19]), ([2, 2, 3], [2, 29, 227]), ([5, 23], [2, 2, 2, 23, 71]), ([2, 2, 7, 19], [2, 2, 2, 3, 17, 31]),
  ([3, 3, 3, 5, 5], [2, 13, 13, 37]), ([2, 2, 2, 37], [2, 17, 379]), ([11, 19], [2, 13, 499]), ([2, 2, 7, 11], [2, 2, 3, 29, 37]),
  ([3, 7, 11], [2, 3, 17, 127]), ([2, 5, 31], [2, 2, 3, 29, 37]), ([7, 101], [2, 2, 2, 2, 2, 2, 3, 5, 13]), ([2, 2, 2, 2, 5], [2, 2, 29, 113]),
  ([13, 41], [2, 2, 2, 2, 7, 113]), ([2, 2, 2, 2, 19], [2, 17, 379]), ([2, 2, 3, 13], [3, 5, 11, 79]), ([2, 2, 7, 7], [2, 2, 3, 3, 19, 19]),
  ([5, 7, 7], [2, 2, 3, 13, 83]), ([2, 2, 2, 3, 3, 3, 3], [2, 3, 3, 17, 41]), ([3, 3, 7, 17], [2, 2, 7, 433]), ([2, 2, 3, 3, 13], [2, 2, 2, 37, 43]),
  ([3, 3, 3, 3, 5], [2, 2, 2, 3, 13, 41]), ([2, 113], [2, 2, 3, 23, 47]), ([3, 3, 7, 11], [2, 13, 13, 37]), ([2, 3, 109], [2, 3, 3, 17, 41])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b13161 : Segment 13161 13201 := fromTable 13161 40 w13161 (by decide +kernel)

private def w13201 : Array Witness := #[
  ([3, 3, 5, 7], [2, 17, 379]), ([2, 2, 2, 13], [2, 3, 37, 59]), ([3, 5, 7], [2, 3, 37, 59]), ([2, 2, 2, 2, 2, 3], [2, 2, 29, 113]),
  ([5, 5, 37], [2, 2, 2, 5, 307]), ([2, 2, 3, 5, 13], [2, 3, 19, 109]), ([7, 89], [2, 2, 2, 11, 11, 13]), ([2, 2, 2, 2, 3, 23], [2, 2, 2, 17, 89]),
  ([5, 13], [2, 2, 2, 31, 53]), ([2, 3, 17], [2, 2, 29, 113]), ([5, 37], [2, 3, 13, 167]), ([2, 3, 29], [2, 3, 41, 53]),
  ([5, 73], [2, 2, 2, 2, 11, 73]), ([2, 2, 2, 2, 5, 7], [2, 3, 3, 19, 37]), ([2, 2, 3, 3, 5], [3, 5, 11, 79]), ([2, 3, 3, 41], [2, 17, 367]),
  ([17, 31], [2, 3, 3, 3, 5, 47]), ([2, 3, 97], [2, 2, 3, 3, 3, 3, 3, 13]), ([17, 19], [2, 2, 2, 2, 2, 13, 31]), ([2, 2, 2, 2, 3, 19], [2, 2, 17, 181]),
  ([73], [2, 2, 19, 173]), ([2, 2, 2, 3, 31], [2, 17, 367]), ([13, 41], [2, 3, 3, 3, 5, 47]), ([2, 229], [2, 13, 491]),
  ([157], [2, 2, 3, 3, 3, 11, 11]), ([2, 5, 5, 7], [2, 2, 3, 29, 37]), ([3, 3, 241], [2, 3, 19, 97]), ([2, 2, 2, 3, 5], [2, 2, 29, 113]),
  ([433], [2, 2, 7, 457]), ([2, 2, 2, 2, 2, 2, 3, 3], [2, 3, 3, 19, 37]), ([3, 13, 23], [2, 7, 881]), ([2, 5, 5, 7], [2, 3, 19, 113]),
  ([673], [2, 2, 2, 2, 5, 157]), ([2, 89], [2, 2, 2, 2, 2, 2, 2, 2, 3, 17]), ([157], [2, 13, 503]), ([2, 2, 113], [2, 2, 2, 2, 17, 47]),
  ([13, 13], [2, 2, 3, 3, 3, 11, 11]), ([2, 2, 5, 7], [2, 3, 37, 59]), ([7, 13], [2, 2, 19, 173]), ([2, 2, 2, 23], [2, 2, 2, 2, 2, 2, 2, 2, 3, 17])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b13201 : Segment 13201 13241 := fromTable 13201 40 w13201 (by decide +kernel)

private def w13241 : Array Witness := #[
  ([2, 757], [3, 3, 1303]), ([2, 2, 2, 2, 3, 3], [2, 3, 37, 59]), ([37], [2, 3, 31, 71]), ([2, 2, 2, 2, 2, 2, 2, 2], [2, 2, 17, 191]),
  ([2, 3, 5, 7], [3, 5, 11, 79]), ([2, 3, 5, 37], [2, 2, 2, 37, 41]), ([13, 13], [2, 13, 503]), ([2, 2, 2, 13], [2, 2, 2, 31, 53]),
  ([3, 5, 7], [2, 2, 2, 31, 53]), ([2, 2, 7, 13], [2, 17, 379]), ([11, 37], [2, 2, 13, 13, 19]), ([2, 5, 103], [2, 3, 3, 7, 97]),
  ([3, 3, 31], [2, 13, 499]), ([2, 2, 3, 13], [2, 3, 37, 59]), ([7, 29], [2, 2, 13, 251]), ([2, 2, 2, 2, 7], [2, 2, 2, 31, 53]),
  ([5, 37], [2, 2, 2, 2, 19, 43]), ([2, 2, 2, 2, 2, 2, 3, 3], [2, 17, 373]), ([3, 37], [2, 2, 19, 173]), ([2, 2, 2, 2, 17], [2, 2, 17, 191]),
  ([5, 73], [2, 2, 2, 2, 2, 13, 31]), ([2, 5, 29], [2, 2, 3, 23, 47]), ([3, 19], [2, 3, 31, 71]), ([2, 5, 31], [2, 3, 17, 127]),
  ([3, 3, 13], [2, 2, 19, 173]), ([2, 2, 2, 3, 7], [2, 3, 37, 59]), ([3, 3, 3, 3], [2, 19, 347]), ([2, 2, 3, 3, 3, 5], [2, 2, 2, 37, 43]),
  ([3, 3, 7], [2, 3, 31, 71]), ([2, 2, 7, 19], [2, 3, 11, 193]), ([3, 3, 3, 11], [2, 13, 499]), ([2, 2, 3, 3, 11], [2, 2, 3, 29, 37]),
  ([3, 3, 5, 13], [2, 2, 2, 2, 13, 61]), ([2, 5, 13], [2, 2, 2, 31, 53]), ([3, 3, 3, 73], [2, 2, 2, 3, 3, 157]), ([7, 67], [3, 3, 1423]),
  ([3, 3, 17], [2, 2, 17, 193]), ([2, 2, 3, 3, 5], [2, 3, 37, 59]), ([3, 3, 5, 13], [2, 11, 577]), ([2, 37], [2, 3, 31, 71])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b13241 : Segment 13241 13281 := fromTable 13241 40 w13241 (by decide +kernel)

private def w13281 : Array Witness := #[
  ([5, 113], [2, 2, 11, 17, 17]), ([2, 2, 19], [2, 3, 31, 71]), ([5, 7], [2, 2, 2, 2, 2, 2, 3, 3, 23]), ([2, 2, 5, 7], [2, 2, 2, 31, 53]),
  ([1153], [2, 2, 3, 3, 337]), ([2, 5, 23], [2, 2, 2, 2, 2, 2, 2, 2, 3, 17]), ([3, 13], [2, 2, 2, 2, 2, 2, 3, 3, 23]), ([2, 2, 2, 2, 3, 3], [2, 2, 2, 31, 53]),
  ([97], [2, 2, 2, 17, 97]), ([2, 3, 7, 7], [2, 2, 3, 3, 19, 19]), ([109], [2, 3, 13, 13, 13]), ([2, 2, 2, 43], [2, 2, 3, 13, 83]),
  ([3, 3, 5], [2, 2, 2, 2, 2, 2, 3, 3, 23]), ([2, 73], [2, 2, 19, 173]), ([3, 241], [2, 2, 7, 449]), ([2, 2, 37], [2, 2, 19, 173]),
  ([5, 7, 7], [2, 2, 13, 251]), ([2, 13, 19], [2, 2, 3, 11, 97]), ([37], [2, 19, 349]), ([2, 2, 13], [2, 2, 2, 2, 2, 2, 3, 3, 23]),
  ([11, 13], [2, 3, 3, 17, 43]), ([2, 2, 2, 2, 2, 19], [2, 11, 577]), ([13, 13], [2, 3, 11, 199]), ([2, 2, 2, 7], [2, 2, 2, 2, 2, 2, 3, 3, 23]),
  ([3, 79], [2, 2, 3, 3, 3, 11, 11]), ([2, 2, 2, 2, 3, 13], [2, 17, 373]), ([3, 3, 3, 17], [2, 2, 2, 2, 11, 73]), ([2, 3, 5, 7], [2, 3, 37, 59]),
  ([7, 199], [2, 2, 3, 3, 331]), ([2, 2, 2, 3, 3, 7], [2, 19, 337]), ([5, 17], [2, 17, 389]), ([2, 2, 2, 3, 7], [2, 2, 2, 31, 53]),
  ([5, 31], [2, 3, 3, 17, 43]), ([2, 2, 3, 3, 3], [2, 3, 31, 71]), ([7, 19], [2, 3, 13, 13, 13]), ([2, 2, 2, 2, 3, 3, 7], [2, 2, 17, 181]),
  ([409], [2, 2, 7, 461]), ([2, 5, 7], [2, 2, 2, 2, 2, 2, 3, 3, 23]), ([3, 19], [2, 19, 349]), ([2, 2, 2, 3, 3], [2, 2, 2, 2, 2, 2, 3, 3, 23])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b13281 : Segment 13281 13321 := fromTable 13281 40 w13281 (by decide +kernel)

private def w13321 : Array Witness := #[
  ([641], [2, 2, 2, 5, 317]), ([2, 2, 2, 37], [2, 3, 13, 167]), ([19, 37], [2, 2, 5, 631]), ([2, 2, 3, 3, 5], [2, 2, 2, 31, 53]),
  ([3, 3, 7], [2, 19, 349]), ([2, 3, 13], [2, 2, 2, 2, 2, 2, 3, 3, 23]), ([1321], [2, 3, 3, 23, 29]), ([7, 29], [3, 5, 5, 5, 5, 7]),
  ([3, 5, 43], [2, 2, 3, 7, 151]), ([2, 7, 13], [2, 2, 19, 173]), ([17, 103], [2, 2, 3, 5, 193]), ([2, 2, 3, 7], [2, 2, 2, 2, 2, 2, 3, 3, 23]),
  ([5, 5, 7], [2, 3, 3, 17, 43]), ([2, 17, 19], [2, 2, 2, 2, 13, 61]), ([7, 73], [2, 2, 2, 7, 229]), ([2, 37], [2, 19, 349]),
  ([13, 19], [2, 5, 7, 11, 17]), ([2, 2, 19], [2, 19, 349]), ([277], [2, 3, 7, 311]), ([5, 43], [3, 5, 5, 5, 5, 7]),
  ([3, 61], [2, 3, 3, 17, 43]), ([2, 2, 2, 3, 19], [2, 17, 379]), ([7, 197], [2, 2, 3, 997]), ([2, 3, 7, 11], [2, 3, 19, 113]),
  ([3, 3, 17], [2, 2, 2, 17, 97]), ([2, 2, 3, 3, 3, 5], [2, 19, 337]), ([17, 19], [2, 2, 2, 2, 2, 11, 37]), ([2, 3, 3, 3, 3], [2, 19, 347]),
  ([7, 37], [2, 5, 7, 11, 17]), ([2, 2, 3, 3, 11], [2, 3, 17, 127]), ([5, 7, 13], [2, 2, 2, 2, 2, 13, 31]), ([2, 3, 7, 13], [2, 19, 337]),
  ([3, 3, 19], [2, 3, 13, 13, 13]), ([2, 2, 2, 2, 2, 2, 2], [2, 17, 389]), ([3, 3, 3, 17], [2, 2, 2, 2, 2, 13, 31]), ([2, 2, 3, 3, 19], [2, 2, 2, 2, 2, 2, 2, 3, 3, 11]),
  ([179], [2, 11, 599]), ([2, 2, 89], [2, 3, 11, 197]), ([929], [2, 5, 11, 113]), ([7, 61], [3, 3, 3, 479])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b13321 : Segment 13321 13361 := fromTable 13321 40 w13321 (by decide +kernel)

private def w13361 : Array Witness := #[
  ([397], [2, 2, 7, 463]), ([2, 2, 2, 17], [2, 17, 389]), ([1237], [2, 3, 43, 47]), ([2, 2, 2, 3, 3, 3], [2, 2, 19, 173]),
  ([5, 193], [2, 2, 2, 2, 5, 5, 31]), ([2, 17, 59], [2, 2, 2, 2, 2, 5, 71]), ([11, 13], [2, 2, 2, 3, 19, 29]), ([2, 2, 2, 37], [2, 2, 2, 2, 19, 43]),
  ([409], [2, 2, 2, 2, 2, 3, 3, 3, 3, 5]), ([2, 2, 3, 3, 3], [2, 19, 349]), ([3, 3, 3, 7], [2, 3, 13, 13, 13]), ([313], [3, 3, 1451]),
  ([17, 73], [2, 2, 3, 3, 337]), ([3, 3, 3, 17], [3, 3, 5, 7, 41]), ([23, 53], [2, 2, 3, 1013]), ([2, 3, 19], [2, 19, 349]),
  ([11, 13], [2, 13, 509]), ([2, 5, 43], [2, 2, 3, 13, 83]), ([5, 31], [2, 2, 2, 3, 19, 29]), ([3, 5, 73], [3, 3, 3, 5, 7, 13]),
  ([1129], [2, 2, 3, 1021]), ([2, 3, 3, 13], [2, 2, 19, 173]), ([3, 3, 5, 5], [2, 3, 3, 17, 43]), ([2, 2, 5, 13], [2, 2, 17, 193]),
  ([3, 3, 89], [2, 2, 2, 11, 11, 13]), ([2, 2, 2, 2, 2, 5], [2, 17, 389]), ([3, 5, 13], [2, 2, 2, 17, 97]), ([2, 3, 3, 7], [2, 19, 349]),
  ([5, 31], [2, 13, 509]), ([2, 2, 7, 13], [2, 3, 13, 167]), ([7, 47], [2, 3, 7, 311]), ([127], [5, 7, 379]),
  ([5, 37], [2, 2, 2, 13, 127]), ([2, 2, 79], [2, 13, 503]), ([5, 13, 19], [2, 2, 2, 2, 2, 2, 2, 5, 19]), ([2, 5, 17], [2, 17, 389]),
  ([769], [2, 2, 7, 11, 41]), ([2, 3, 7, 41], [2, 2, 3, 7, 139]), ([5, 5, 7], [2, 2, 2, 3, 19, 29]), ([2, 2, 2, 2, 13], [2, 2, 2, 17, 97])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b13361 : Segment 13361 13401 := fromTable 13361 40 w13361 (by decide +kernel)

private def w13401 : Array Witness := #[
  ([19, 23], [2, 2, 7, 463]), ([2, 2, 61], [2, 3, 3, 17, 43]), ([3, 5, 37], [2, 2, 2, 2, 11, 73]), ([2, 2, 2, 5, 7], [2, 2, 17, 193]),
  ([5, 11, 13], [2, 3, 3, 3, 5, 47]), ([2, 2, 2, 31], [2, 3, 3, 17, 43]), ([3, 61], [2, 2, 2, 3, 19, 29]), ([2, 7, 31], [2, 13, 499]),
  ([97], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 13]), ([3, 3, 67], [3, 3, 1423]), ([2, 19, 41], [3, 3, 3, 439]), ([2, 2, 2, 2, 2, 3, 3], [2, 2, 17, 193]),
  ([3, 241], [2, 3, 3, 3, 5, 47]), ([2, 2, 2, 2, 43], [2, 3, 3, 7, 101]), ([5, 5, 23], [2, 2, 2, 3, 5, 107]), ([2, 2, 2, 2, 2, 7], [2, 2, 2, 17, 97]),
  ([3, 61], [2, 13, 509]), ([2, 2, 2, 2, 2, 2, 3], [2, 17, 389]), ([3, 5, 7, 7], [2, 2, 3, 7, 151]), ([2, 2, 2, 3, 37], [2, 2, 13, 241]),
  ([5, 7], [2, 3, 23, 97]), ([3, 193], [3, 3, 1427]), ([157], [2, 3, 3, 11, 67]), ([2, 5, 73], [2, 11, 577]),
  ([3, 13], [2, 3, 23, 97]), ([2, 2, 3, 3, 3, 5], [2, 17, 379]), ([3, 73], [2, 2, 2, 13, 127]), ([3, 3, 3, 23], [3, 3, 1423]),
  ([7, 137], [2, 5, 29, 43]), ([2, 2, 3, 17], [2, 17, 389]), ([3, 3, 5], [2, 3, 23, 97]), ([2, 3, 7, 13], [2, 17, 379]),
  ([7, 67], [2, 2, 7, 463]), ([2, 2, 2, 2, 3, 3, 5], [2, 3, 13, 163]), ([13, 13], [2, 3, 3, 11, 67]), ([2, 2, 2, 3, 13], [2, 2, 17, 193]),
  ([5, 43], [2, 11, 601]), ([2, 2, 13], [2, 3, 23, 97]), ([2, 577], [3, 3, 3, 5, 7, 13]), ([2, 2, 2, 2, 37], [2, 2, 2, 2, 11, 73])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b13401 : Segment 13401 13441 := fromTable 13401 40 w13401 (by decide +kernel)

private def w13441 : Array Witness := #[
  ([3, 3, 3, 13], [2, 5, 7, 11, 17]), ([2, 2, 2, 7], [2, 3, 23, 97]), ([3, 5, 173], [2, 2, 2, 2, 2, 3, 113]), ([2, 11, 13], [2, 3, 3, 17, 43]),
  ([13, 23], [2, 3, 7, 313]), ([2, 3, 109], [2, 2, 2, 3, 13, 41]), ([3, 17], [2, 2, 17, 197]), ([2, 7, 19], [2, 3, 13, 13, 13]),
  ([3, 29], [2, 3, 17, 131]), ([2, 2, 79], [2, 3, 11, 199]), ([3, 5, 37], [2, 2, 2, 2, 2, 13, 31]), ([2, 2, 5, 13], [2, 2, 2, 17, 97]),
  ([2, 199], [5, 7, 373]), ([17, 19], [3, 3, 1459]), ([3, 7, 11], [2, 2, 2, 3, 19, 29]), ([2, 5, 7], [2, 3, 23, 97]),
  ([2, 613], [3, 3, 3, 3, 151]), ([2, 2, 2, 3, 3], [2, 3, 23, 97]), ([3, 3, 5, 5], [2, 13, 509]), ([2, 2, 2, 2, 2, 2], [2, 2, 17, 197]),
  ([97], [2, 2, 13, 257]), ([2, 2, 5, 23], [2, 3, 11, 197]), ([7, 109], [2, 2, 5, 5, 127]), ([2, 2, 17], [2, 2, 17, 197]),
  ([3, 3, 17], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 13]), ([2, 2, 2, 2, 3, 5], [2, 17, 389]), ([5, 7, 7], [2, 11, 601]), ([2, 2, 61], [2, 2, 2, 3, 19, 29]),
  ([137], [2, 2, 3, 11, 101]), ([2, 2, 3, 7], [2, 3, 23, 97]), ([3, 11, 19], [2, 2, 13, 13, 19]), ([2, 2, 2, 31], [2, 2, 2, 3, 19, 29]),
  ([7, 7, 17], [2, 2, 2, 2, 2, 5, 79]), ([2, 2, 241], [2, 3, 3, 5, 139]), ([5, 103], [2, 2, 2, 2, 2, 3, 3, 3, 3, 5]), ([2, 2, 2, 2, 5], [2, 2, 17, 197]),
  ([29, 41], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3]), ([2, 2, 29], [2, 3, 17, 131]), ([3, 139], [2, 3, 7, 311]), ([2, 2, 2, 2, 2, 3, 3], [2, 2, 2, 17, 97])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b13441 : Segment 13441 13481 := fromTable 13441 40 w13441 (by decide +kernel)

private def w13481 : Array Witness := #[
  ([3, 7, 13], [2, 2, 2, 13, 127]), ([2, 2, 2, 31], [2, 13, 509]), ([7, 17], [2, 2, 13, 257]), ([79], [5, 7, 383]),
  ([3, 3, 47], [2, 3, 7, 311]), ([2, 2, 2, 2, 61], [2, 3, 3, 5, 139]), ([13, 23], [2, 2, 3, 7, 157]), ([2, 2, 2, 2, 37], [2, 2, 2, 2, 2, 13, 31]),
  ([3, 7, 19], [2, 5, 7, 11, 17]), ([2, 5, 5, 43], [2, 2, 3, 3, 3, 3, 5, 7]), ([7, 29], [2, 2, 2, 11, 151]), ([2, 2, 2, 2, 2, 3], [2, 2, 17, 197]),
  ([139], [2, 11, 607]), ([2, 2, 3, 3, 13], [2, 3, 13, 167]), ([3, 3, 3, 3, 5], [2, 5, 7, 11, 17]), ([5, 73], [3, 3, 1459]),
  ([2, 19, 19], [5, 5, 7, 73]), ([2, 3, 17], [2, 2, 17, 197]), ([2, 2, 2, 73], [3, 3, 5, 7, 41]), ([2, 2, 73], [2, 2, 2, 13, 127]),
  ([3, 337], [2, 5, 1249]), ([2, 2, 233], [2, 3, 5, 419]), ([5, 43], [2, 2, 2, 11, 151]), ([2, 2, 2, 37], [2, 2, 2, 13, 127]),
  ([5, 103], [2, 3, 5, 433]), ([2, 97], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 13]), ([3, 5, 13], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 13]), ([2, 5, 5, 7], [2, 3, 3, 17, 43]),
  ([3, 373], [2, 3, 5, 7, 59]), ([2, 11, 13], [2, 2, 2, 3, 19, 29]), ([7, 79], [2, 11, 19, 31]), ([2, 2, 2, 2, 19], [2, 2, 2, 13, 127]),
  ([409], [2, 2, 2, 2, 3, 3, 7, 13]), ([5, 73], [3, 3, 3, 487]), ([5, 163], [2, 2, 5, 5, 127]), ([2, 2, 2, 3, 5], [2, 2, 17, 197]),
  ([5, 13], [2, 2, 3, 19, 59]), ([2, 2, 2, 2, 2, 2, 3, 3, 3], [2, 3, 3, 5, 131]), ([2, 127], [5, 7, 379]), ([5, 37], [3, 5, 7, 127])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b13481 : Segment 13481 13521 := fromTable 13481 40 w13481 (by decide +kernel)

private def w13521 : Array Witness := #[
  ([13, 31], [2, 7, 937]), ([2, 2, 2, 3, 5, 7], [2, 17, 373]), ([3, 3, 5, 7], [2, 2, 2, 13, 127]), ([2, 3, 3, 19], [2, 3, 13, 13, 13]),
  ([11, 37], [2, 7, 937]), ([17, 19], [3, 3, 3, 3, 163]), ([3, 613], [2, 2, 2, 3, 487]), ([2, 2, 2, 2, 3, 7], [2, 2, 2, 17, 97]),
  ([397], [2, 2, 7, 7, 67]), ([2, 2, 3, 31], [2, 3, 3, 17, 43]), ([193], [2, 3, 3, 3, 13, 19]), ([2, 2, 7, 11], [2, 2, 2, 3, 19, 29]),
  ([5, 7, 7], [2, 2, 2, 11, 151]), ([2, 5, 31], [2, 2, 2, 3, 19, 29]), ([5, 7, 29], [2, 2, 2, 5, 313]), ([2, 3, 29], [2, 3, 17, 131]),
  ([3, 3, 7, 11], [2, 2, 13, 13, 19]), ([2, 2, 7, 29], [2, 3, 3, 7, 101]), ([3, 7, 13, 13], [2, 3, 3, 3, 5, 37]), ([7, 43], [3, 3, 1471]),
  ([3, 241], [2, 13, 17, 29]), ([2, 2, 7, 11], [2, 13, 509]), ([17, 71], [2, 2, 2, 2, 3, 257]), ([2, 5, 31], [2, 13, 509]),
  ([7, 61], [2, 7, 937]), ([2, 2, 229], [2, 3, 5, 421]), ([577], [2, 5, 1297]), ([2, 2, 3, 3, 3, 7], [2, 2, 2, 3, 13, 41]),
  ([3, 3, 29], [2, 2, 2, 11, 151]), ([2, 7, 17], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 13]), ([3, 7, 41], [2, 3, 3, 3, 5, 47]), ([223], [3, 3, 1481]),
  ([1409], [2, 2, 2, 2, 3, 11, 23]), ([3, 73], [3, 5, 7, 127]), ([241], [2, 3, 7, 317]), ([2, 2, 2, 13], [2, 2, 3, 19, 59]),
  ([3, 5, 7], [2, 2, 3, 19, 59]), ([2, 97], [2, 2, 13, 257]), ([11, 13], [2, 2, 2, 3, 13, 43]), ([2, 3, 3, 3, 7], [2, 3, 13, 13, 13])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b13521 : Segment 13521 13561 := fromTable 13521 40 w13521 (by decide +kernel)

private def w13561 : Array Witness := #[
  ([3, 89], [2, 17, 17, 23]), ([2, 2, 2, 2, 97], [2, 5, 1201]), ([2, 79], [5, 7, 383]), ([2, 2, 2, 2, 7], [2, 2, 3, 19, 59]),
  ([3, 13, 19], [2, 2, 2, 7, 229]), ([2, 2, 2, 43], [2, 11, 601]), ([73], [2, 3, 13, 173]), ([5, 73], [3, 3, 3, 3, 163]),
  ([19, 23], [2, 2, 7, 7, 67]), ([2, 2, 3, 73], [2, 11, 577]), ([5, 31], [2, 2, 2, 3, 13, 43]), ([2, 2, 2, 2, 13], [2, 2, 13, 257]),
  ([3, 7, 37], [2, 2, 7, 457]), ([2, 5, 5, 7], [2, 2, 2, 3, 19, 29]), ([5, 7, 29], [2, 2, 2, 2, 5, 157]), ([2, 2, 2, 3, 3, 7], [2, 2, 2, 2, 19, 43]),
  ([13, 59], [2, 3, 5, 7, 61]), ([2, 5, 37], [2, 2, 2, 13, 127]), ([3, 5, 37], [2, 2, 2, 2, 2, 11, 37]), ([2, 157], [2, 3, 3, 11, 67]),
  ([23, 37], [2, 5, 19, 67]), ([2, 5, 13], [2, 2, 3, 19, 59]), ([5, 19, 19], [2, 3, 13, 151]), ([2, 5, 5, 7], [2, 13, 509]),
  ([7, 13], [2, 3, 13, 173]), ([5, 7, 13], [3, 3, 1459]), ([7, 59], [2, 7, 941]), ([2, 2, 2, 2, 2, 7], [2, 2, 13, 257]),
  ([5, 19], [2, 3, 13, 173]), ([2, 3, 61], [2, 2, 2, 3, 19, 29]), ([5, 5, 7], [2, 2, 2, 3, 13, 43]), ([2, 2, 5, 7], [2, 2, 3, 19, 59]),
  ([5, 5, 19], [2, 7, 937]), ([13, 19], [3, 3, 1483]), ([109], [2, 11, 613]), ([2, 2, 2, 2, 3, 3], [2, 2, 3, 19, 59]),
  ([5, 5, 7, 13], [2, 3, 3, 17, 37]), ([2, 5, 7, 13], [2, 2, 2, 2, 13, 61]), ([3, 61], [2, 2, 2, 3, 13, 43]), ([199], [3, 3, 1489])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b13561 : Segment 13561 13601 := fromTable 13561 40 w13561 (by decide +kernel)

private def w13601 : Array Witness := #[
  ([7, 41], [2, 3, 7, 317]), ([2, 7, 17], [2, 2, 13, 257]), ([2, 2, 199], [3, 3, 1423]), ([2, 13, 13], [2, 3, 3, 11, 67]),
  ([3, 37], [2, 3, 13, 173]), ([7, 37], [3, 3, 1483]), ([5, 67], [2, 2, 2, 3, 7, 79]), ([2, 2, 3, 13], [2, 2, 3, 19, 59]),
  ([3, 3, 5, 13], [2, 2, 2, 2, 2, 11, 37]), ([2, 13, 41], [2, 2, 2, 2, 2, 2, 2, 2, 7, 7]), ([5, 13], [2, 13, 521]), ([2, 2, 3, 5, 7], [2, 2, 2, 17, 97]),
  ([37, 41], [2, 2, 2, 2, 2, 2, 3, 3, 3, 7]), ([2, 2, 2, 7, 7], [2, 11, 601]), ([2, 5, 7, 7], [3, 5, 5, 5, 5, 7]), ([2, 277], [2, 3, 7, 311]),
  ([109], [2, 2, 11, 307]), ([2, 3, 3, 17], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 13]), ([7, 19], [2, 11, 613]), ([2, 2, 2, 3, 7], [2, 2, 3, 19, 59]),
  ([3, 13, 29], [2, 5, 1249]), ([7], [5, 7, 389]), ([3, 229], [2, 2, 2, 3, 7, 7, 11]), ([3, 3], [5, 7, 389]),
  ([19, 37], [2, 7, 13, 71]), ([3, 3, 43], [3, 3, 1471]), ([2, 2, 73], [3, 5, 7, 127]), ([2, 7, 29], [2, 11, 601]),
  ([2, 7], [5, 7, 389]), ([2, 2, 3, 3, 11], [2, 13, 509]), ([2, 2, 2, 37], [3, 5, 7, 127]), ([2, 2, 3, 3, 5], [2, 2, 3, 19, 59]),
  ([2, 3, 3], [5, 7, 389]), ([2, 3, 3, 5, 13], [2, 2, 2, 2, 19, 41]), ([37], [2, 13, 523]), ([523], [3, 3, 31, 47]),
  ([13, 59], [2, 3, 3, 5, 11, 13]), ([3, 127], [3, 3, 3, 491]), ([2, 2, 2, 2, 19], [3, 5, 7, 127]), ([2, 73], [2, 3, 13, 173])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b13601 : Segment 13601 13641 := fromTable 13601 40 w13601 (by decide +kernel)

private def w13641 : Array Witness := #[
  ([7, 19], [2, 2, 11, 307]), ([2, 2, 37], [2, 3, 13, 173]), ([5, 7, 17], [2, 2, 2, 7, 233]), ([2, 2, 2, 5, 7], [2, 2, 13, 257]),
  ([2, 5, 73], [3, 3, 5, 7, 41]), ([2, 2, 2, 19], [2, 3, 13, 173]), ([3, 7, 11], [2, 2, 2, 3, 13, 43]), ([2, 2, 2, 2, 3, 7], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 13]),
  ([7, 97], [2, 5, 1297]), ([2, 2, 2, 13], [2, 13, 521]), ([3, 5, 7], [2, 13, 521]), ([2, 2, 2, 2, 2, 3, 3], [2, 2, 13, 257]),
  ([3, 7, 11, 11], [2, 2, 2, 3, 463]), ([181], [3, 3, 3, 499]), ([3, 19], [2, 13, 523]), ([2, 3, 3, 5, 7], [2, 3, 13, 167]),
  ([3, 3, 19], [2, 11, 613]), ([2, 2, 2, 2, 7], [2, 13, 521]), ([1667], [2, 2, 2, 1499]), ([2, 2, 61], [2, 2, 2, 3, 13, 43]),
  ([3, 3, 7], [2, 13, 523]), ([2, 3, 5, 7], [2, 2, 3, 19, 59]), ([89], [2, 11, 617]), ([2, 2, 2, 31], [2, 2, 2, 3, 13, 43]),
  ([3, 5, 5, 13], [2, 3, 3, 3, 5, 47]), ([379], [3, 43, 103]), ([3, 3, 61], [2, 7, 937]), ([2, 2, 2, 109], [2, 2, 7, 457]),
  ([569], [2, 2, 5, 5, 131]), ([2, 3, 3, 17], [2, 2, 13, 257]), ([3, 7, 23], [2, 2, 3, 7, 157]), ([2, 37], [2, 13, 523]),
  ([3, 3, 3, 3, 13], [2, 2, 5, 631]), ([2, 2, 19], [2, 13, 523]), ([3, 3, 3, 7], [2, 11, 613]), ([2, 5, 13], [2, 13, 521]),
  ([2, 3, 3, 89], [3, 5, 5, 7, 23]), ([2, 2, 3, 3, 3, 13], [2, 17, 19, 19]), ([3, 3, 19], [2, 2, 11, 307]), ([3, 3, 37], [3, 3, 1483])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b13641 : Segment 13641 13681 := fromTable 13641 40 w13641 (by decide +kernel)

private def w13681 : Array Witness := #[
  ([2, 19, 23], [3, 3, 1423]), ([11, 19], [3, 3, 3, 499]), ([3, 3, 41], [2, 3, 7, 317]), ([2, 5, 19], [2, 3, 13, 173]),
  ([2, 313], [3, 3, 1451]), ([2, 2, 5, 7], [2, 13, 521]), ([2, 2, 157], [3, 3, 1451]), ([2, 2, 2, 11, 13], [2, 2, 2, 2, 2, 2, 2, 2, 7, 7]),
  ([5, 13], [2, 2, 2, 13, 131]), ([2, 2, 2, 2, 3, 3], [2, 13, 521]), ([5, 67], [2, 2, 3, 3, 7, 53]), ([3, 103], [3, 3, 1487]),
  ([97], [2, 2, 3, 11, 103]), ([7, 29], [3, 3, 1499]), ([3, 7, 17], [2, 3, 3, 3, 13, 19]), ([2, 3, 7, 11], [2, 13, 509]),
  ([79], [2, 11, 619]), ([3, 3, 3, 13], [3, 3, 1483]), ([17, 19], [2, 2, 2, 2, 2, 2, 11, 19]), ([2, 2, 2, 2, 3, 7], [2, 2, 13, 257]),
  ([5, 97], [2, 2, 2, 2, 2, 7, 59]), ([2, 2, 3, 13], [2, 13, 521]), ([5, 7], [2, 2, 3, 17, 67]), ([2, 109], [2, 11, 613]),
  ([2, 5, 37], [3, 5, 7, 127]), ([2, 2, 3, 3, 3], [2, 13, 523]), ([3, 13], [2, 2, 3, 17, 67]), ([181], [3, 3, 3, 3, 167]),
  ([3, 433], [2, 5, 17, 73]), ([2, 2, 2, 3, 3, 3], [2, 3, 13, 173]), ([5, 7], [2, 2, 13, 263]), ([2, 3, 19], [2, 13, 523]),
  ([3, 3, 5], [2, 2, 3, 17, 67]), ([2, 2, 2, 3, 7], [2, 13, 521]), ([3, 13], [2, 2, 13, 263]), ([2, 3, 37], [2, 3, 13, 173]),
  ([3, 3, 103], [2, 5, 1279]), ([2, 5, 43], [2, 2, 2, 11, 151]), ([7, 97], [2, 2, 2, 2, 5, 163]), ([2, 2, 13], [2, 2, 3, 17, 67])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b13681 : Segment 13681 13721 := fromTable 13681 40 w13681 (by decide +kernel)

private def w13721 : Array Witness := #[
  ([3, 3, 5], [2, 2, 13, 263]), ([2, 2, 3, 19], [2, 3, 13, 173]), ([7, 37], [2, 2, 2, 3, 3, 11, 17]), ([2, 2, 2, 7], [2, 2, 3, 17, 67]),
  ([3, 5, 53], [2, 3, 5, 431]), ([2, 2, 3, 3, 5], [2, 13, 521]), ([5, 31], [2, 2, 3, 3, 13, 29]), ([2, 2, 13], [2, 2, 13, 263]),
  ([3, 5, 7], [2, 2, 2, 13, 131]), ([5, 37], [3, 3, 5, 7, 43]), ([2, 2, 2, 3, 3, 23], [3, 5, 5, 7, 23]), ([2, 2, 2, 7], [2, 2, 13, 263]),
  ([2, 2, 2, 73], [3, 3, 3, 487]), ([3, 3, 5, 13], [3, 3, 3, 487]), ([3, 3, 67], [2, 2, 7, 7, 67]), ([2, 2, 2, 2, 7], [2, 2, 2, 13, 131]),
  ([5, 79], [2, 7, 953]), ([2, 5, 7], [2, 2, 3, 17, 67]), ([313], [2, 7, 7, 137]), ([2, 2, 2, 3, 3], [2, 2, 3, 17, 67]),
  ([5, 73], [2, 2, 2, 2, 2, 2, 11, 19]), ([2, 2, 2, 2, 7, 11], [2, 3, 3, 5, 139]), ([3, 11, 13], [2, 3, 7, 317]), ([7, 31], [3, 3, 3, 3, 167]),
  ([3, 11, 19], [2, 7, 937]), ([2, 5, 7], [2, 2, 13, 263]), ([5, 5, 7], [2, 2, 3, 3, 13, 29]), ([2, 2, 2, 3, 3], [2, 2, 13, 263]),
  ([3, 3, 17], [2, 2, 3, 11, 103]), ([2, 2, 5, 59], [2, 3, 5, 419]), ([11, 109], [2, 2, 2, 3, 523]), ([2, 2, 3, 7], [2, 2, 3, 17, 67]),
  ([11, 31], [2, 2, 7, 479]), ([2, 3, 13], [2, 2, 13, 263]), ([3, 61], [2, 2, 3, 3, 13, 29]), ([2, 3, 5, 7], [2, 13, 521]),
  ([2, 2, 2, 2, 2, 19], [3, 3, 3, 487]), ([2, 3, 3, 5], [2, 2, 3, 17, 67]), ([5, 5, 73], [2, 3, 3, 3, 13, 17]), ([2, 2, 3, 7], [2, 2, 13, 263])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b13721 : Segment 13721 13761 := fromTable 13721 40 w13721 (by decide +kernel)

private def w13761 : Array Witness := #[
  ([3, 3, 3, 3, 23], [2, 3, 3, 661]), ([2, 7, 7, 13], [2, 2, 2, 7, 223]), ([17, 59], [2, 2, 2, 5, 11, 29]), ([2, 2, 5, 7], [2, 2, 2, 13, 131]),
  ([2, 2, 127], [3, 3, 3, 491]), ([2, 3, 3, 5], [2, 2, 13, 263]), ([2, 2, 2, 2, 3, 3, 3], [3, 5, 7, 127]), ([2, 2, 2, 2, 3, 3], [2, 2, 2, 13, 131]),
  ([3, 7, 31], [2, 7, 937]), ([3, 3, 3, 11], [3, 3, 3, 499]), ([3, 3, 5, 17], [2, 7, 929]), ([5, 61], [3, 67, 67]),
  ([2, 3, 73], [3, 5, 7, 127]), ([2, 7, 19], [2, 2, 11, 307]), ([2, 223], [3, 3, 1481]), ([2, 79], [2, 11, 619]),
  ([2, 17, 19], [3, 3, 1459]), ([2, 5, 7, 7], [2, 2, 2, 11, 151]), ([5, 79], [2, 2, 2, 7, 239]), ([2, 2, 3, 13], [2, 2, 2, 13, 131]),
  ([1049], [2, 2, 3, 1061]), ([2, 3, 61], [2, 2, 2, 3, 13, 43]), ([13, 31], [2, 2, 3, 5, 223]), ([2, 2, 3, 5, 7], [2, 2, 13, 257]),
  ([5, 5, 29], [2, 2, 5, 653]), ([2, 2, 2, 2, 2, 2, 7], [2, 3, 3, 3, 13, 19]), ([11, 37], [2, 2, 3, 5, 223]), ([2, 2, 3, 31], [2, 2, 2, 3, 13, 43]),
  ([13, 97], [2, 2, 2, 2, 3, 3, 3, 29]), ([2, 97], [2, 2, 3, 11, 103]), ([3, 5, 13], [2, 2, 3, 11, 103]), ([2, 2, 2, 3, 7], [2, 2, 2, 13, 131]),
  ([3, 3, 3, 5, 5], [2, 7, 937]), ([2, 5, 5, 19], [2, 2, 13, 13, 19]), ([2, 2, 103], [3, 3, 1487]), ([2, 241], [2, 3, 7, 317]),
  ([3, 3, 5, 5], [2, 2, 3, 3, 13, 29]), ([2, 5, 103], [2, 2, 2, 2, 2, 3, 7, 19]), ([2, 199], [3, 3, 1489]), ([3, 67], [3, 3, 1511])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b13761 : Segment 13761 13801 := fromTable 13761 40 w13761 (by decide +kernel)

private def w13801 : Array Witness := #[
  ([193], [2, 2, 2, 3, 3, 3, 3, 3, 7]), ([2, 2, 2, 61], [2, 3, 7, 317]), ([3, 7, 11], [2, 2, 3, 3, 13, 29]), ([97], [3, 3, 1523]),
  ([5, 139], [2, 3, 5, 19, 23]), ([3, 3, 23], [3, 3, 1511]), ([7, 61], [2, 2, 3, 5, 223]), ([2, 2, 2, 67], [2, 2, 2, 3, 7, 79]),
  ([271], [2, 7, 967]), ([2, 2, 3, 3, 3, 3], [2, 11, 613]), ([5, 7, 17], [2, 2, 2, 2, 2, 7, 59]), ([2, 2, 3, 3, 11], [2, 2, 2, 3, 13, 43]),
  ([13, 31], [2, 3, 3, 5, 149]), ([2, 2, 7, 17], [2, 3, 3, 3, 13, 19]), ([3, 3, 3, 13], [2, 2, 2, 3, 3, 11, 17]), ([2, 2, 61], [2, 2, 3, 3, 13, 29]),
  ([11, 37], [2, 3, 3, 5, 149]), ([3, 7, 13], [3, 3, 5, 7, 43]), ([157], [2, 3, 3, 3, 11, 23]), ([5, 13], [3, 5, 7, 131]),
  ([5, 79], [2, 7, 7, 137]), ([2, 373], [2, 2, 7, 467]), ([17, 181], [2, 3, 3, 3, 199]), ([3, 3, 3, 11], [3, 3, 3, 3, 167]),
  ([7, 89], [2, 7, 23, 41]), ([7, 17], [3, 3, 1523]), ([2, 2, 2, 2, 3, 19], [3, 3, 5, 7, 41]), ([2, 3, 3, 19], [2, 11, 613]),
  ([13, 17], [2, 2, 2, 3, 3, 3, 3, 3, 7]), ([3, 5, 19], [3, 3, 5, 7, 43]), ([13, 13], [2, 3, 3, 3, 11, 23]), ([2, 2, 3, 3, 3, 3], [2, 2, 11, 307]),
  ([379], [2, 7, 31, 31]), ([2, 3, 5, 7], [2, 2, 2, 13, 131]), ([2, 2, 2, 43], [3, 3, 1499]), ([3, 3, 41], [3, 67, 67]),
  ([5, 13], [2, 2, 11, 313]), ([2, 3, 3, 5, 7], [2, 2, 2, 13, 127]), ([3, 7, 23], [2, 2, 3, 3, 7, 53]), ([2, 2, 3, 3, 3, 19], [2, 2, 7, 421])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b13801 : Segment 13801 13841 := fromTable 13801 40 w13801 (by decide +kernel)

private def w13841 : Array Witness := #[
  ([2, 2, 2, 37], [3, 3, 5, 7, 43]), ([2, 2, 181], [2, 7, 937]), ([7, 89], [2, 2, 5, 661]), ([2, 2, 5, 5, 13], [2, 2, 2, 2, 2, 2, 2, 2, 7, 7]),
  ([3, 5, 7, 11], [2, 3, 3, 3, 5, 47]), ([2, 2, 2, 3, 23], [2, 17, 17, 23]), ([17, 19], [2, 2, 3, 7, 7, 23]), ([2, 2, 2, 13, 17], [2, 2, 2, 2, 5, 151]),
  ([2, 2, 2, 2, 19], [3, 3, 5, 7, 43]), ([2, 2, 3, 23], [2, 11, 617]), ([409], [2, 11, 13, 47]), ([73], [3, 3, 1531]),
  ([3, 7, 41], [2, 2, 2, 2, 2, 2, 7, 29]), ([3, 7, 13], [3, 3, 3, 503]), ([457], [2, 3, 7, 11, 29]), ([2, 2, 5, 13], [2, 2, 3, 11, 103]),
  ([3, 349], [2, 3, 5, 7, 61]), ([2, 11, 13], [2, 2, 3, 3, 13, 29]), ([2, 2, 2, 13], [3, 5, 7, 131]), ([3, 5, 7], [3, 5, 7, 131]),
  ([5, 73], [2, 2, 2, 7, 241]), ([2, 2, 7, 59], [2, 3, 5, 11, 37]), ([3, 7, 19], [2, 2, 2, 3, 3, 11, 17]), ([2, 3, 3, 3, 7], [2, 11, 613]),
  ([3, 151], [2, 2, 7, 479]), ([3, 5, 19], [3, 3, 3, 503]), ([2, 2, 2, 2, 7], [3, 5, 7, 131]), ([2, 2, 337], [2, 2, 2, 5, 313]),
  ([3, 3, 3, 3, 5], [2, 2, 2, 3, 3, 11, 17]), ([7, 13], [3, 3, 1531]), ([5, 13], [2, 3, 3, 13, 59]), ([2, 349], [2, 7, 941]),
  ([2, 2, 73], [3, 3, 3, 503]), ([5, 19], [3, 3, 1531]), ([2, 2, 3, 3, 3, 5], [3, 5, 7, 127]), ([2, 2, 2, 13], [2, 2, 11, 313]),
  ([3, 5, 7], [2, 2, 11, 313]), ([2, 3, 7, 11], [2, 2, 2, 3, 13, 43]), ([2, 2, 7, 19], [3, 3, 1483]), ([2, 2, 7, 11], [2, 2, 3, 3, 13, 29])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b13841 : Segment 13841 13881 := fromTable 13841 40 w13841 (by decide +kernel)

private def w13881 : Array Witness := #[
  ([5, 13], [2, 2, 2, 11, 157]), ([2, 5, 31], [2, 2, 3, 3, 13, 29]), ([2, 2, 2, 7, 7], [3, 3, 1499]), ([2, 2, 2, 2, 7], [2, 2, 11, 313]),
  ([2, 5, 13], [3, 5, 7, 131]), ([2, 3, 3, 3, 7], [2, 2, 11, 307]), ([3, 29, 31], [2, 3, 5, 373]), ([2, 7, 41], [2, 3, 7, 317]),
  ([2, 181], [3, 3, 3, 3, 167]), ([3, 37], [3, 3, 1531]), ([2, 11, 19], [3, 3, 3, 499]), ([2, 2, 2, 67], [2, 2, 3, 3, 7, 53]),
  ([271], [2, 7, 7, 139]), ([2, 7, 101], [2, 2, 2, 2, 2, 2, 3, 5, 13]), ([2, 2, 5, 7], [3, 5, 7, 131]), ([3, 3, 13], [3, 3, 1531]),
  ([2, 7, 29], [3, 3, 1499]), ([2, 2, 2, 2, 5, 7], [2, 3, 3, 3, 13, 19]), ([2, 2, 2, 2, 3, 3], [3, 5, 7, 131]), ([2, 2, 109], [2, 2, 2, 3, 3, 11, 17]),
  ([19], [2, 11, 631]), ([2, 5, 13], [2, 2, 11, 313]), ([3, 3, 53], [2, 7, 7, 137]), ([2, 2, 2, 103], [2, 2, 2, 3, 5, 109]),
  ([2, 3, 5, 19], [3, 5, 7, 127]), ([2, 673], [2, 2, 2, 2, 5, 157]), ([2, 7, 31], [3, 3, 3, 499]), ([2, 2, 2, 3, 13], [2, 2, 3, 11, 103]),
  ([3, 3, 3], [2, 11, 631]), ([2, 2, 2, 13], [2, 3, 3, 13, 59]), ([3, 5, 7], [2, 3, 3, 13, 59]), ([2, 2, 5, 7], [2, 2, 11, 313]),
  ([13, 17], [2, 2, 3, 7, 163]), ([3, 3, 3, 5], [3, 3, 1531]), ([7, 23], [2, 13, 23, 23]), ([2, 2, 2, 2, 3, 3], [2, 2, 11, 313]),
  ([3, 349], [2, 3, 3, 5, 11, 13]), ([2, 2, 2, 2, 7], [2, 3, 3, 13, 59]), ([5, 7], [2, 2, 3, 13, 89]), ([2, 19], [2, 11, 631])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b13881 : Segment 13881 13921 := fromTable 13881 40 w13881 (by decide +kernel)

private def w13921 : Array Witness := #[
  ([3, 5, 7], [2, 2, 2, 11, 157]), ([2, 5, 5, 7], [2, 2, 3, 3, 13, 29]), ([3, 13], [2, 2, 3, 13, 89]), ([37], [3, 3, 1543]),
  ([2, 73], [3, 3, 1531]), ([2, 397], [2, 2, 7, 7, 67]), ([2, 2, 37], [3, 3, 1531]), ([2, 2, 2, 2, 7], [2, 2, 2, 11, 157]),
  ([3, 3, 5], [2, 2, 3, 13, 89]), ([2, 2, 2, 7, 11], [2, 3, 7, 317]), ([2, 2, 2, 19], [3, 3, 1531]), ([2, 2, 2, 2, 3, 7], [2, 2, 3, 11, 103]),
  ([3, 13, 13], [2, 7, 7, 137]), ([2, 2, 5, 31], [2, 3, 7, 317]), ([2, 2, 3, 3, 5], [3, 5, 7, 131]), ([2, 2, 13], [2, 2, 3, 13, 89]),
  ([7, 43], [2, 2, 7, 487]), ([2, 3, 61], [2, 2, 3, 3, 13, 29]), ([3, 17, 19], [2, 5, 1297]), ([2, 2, 2, 7], [2, 2, 3, 13, 89]),
  ([3, 277], [2, 3, 5, 19, 23]), ([631], [3, 3, 3, 17, 29]), ([2, 2, 5, 37], [3, 3, 3, 3, 163]), ([3, 19], [3, 3, 1543]),
  ([2, 7, 17], [3, 3, 1523]), ([2, 5, 13], [2, 2, 2, 11, 157]), ([19, 37], [2, 2, 7, 11, 43]), ([2, 2, 3, 3, 5, 7], [2, 2, 2, 2, 13, 61]),
  ([2, 241], [3, 67, 67]), ([3, 3, 7], [3, 3, 1543]), ([157], [2, 3, 11, 11, 19]), ([2, 2, 3, 3, 5], [2, 2, 11, 313]),
  ([3, 181], [2, 3, 3, 5, 149]), ([2, 5, 7], [2, 2, 3, 13, 89]), ([3, 67], [2, 13, 23, 23]), ([2, 2, 2, 3, 3], [2, 2, 3, 13, 89]),
  ([5, 103], [2, 11, 13, 47]), ([2, 13, 19], [2, 2, 2, 3, 3, 11, 17]), ([3, 3, 61], [2, 3, 3, 5, 149]), ([19], [3, 3, 1549])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b13921 : Segment 13921 13961 := fromTable 13921 40 w13921 (by decide +kernel)

private def w13961 : Array Witness := #[
  ([2, 37], [3, 3, 1543]), ([2, 3, 13], [2, 2, 3, 13, 89]), ([3, 5], [2, 2, 11, 317]), ([2, 2, 2, 2], [2, 2, 11, 317]),
  ([2, 3, 5, 7], [3, 5, 7, 131]), ([2, 2, 229], [2, 3, 3, 5, 5, 29]), ([2, 2, 5, 13], [3, 3, 1523]), ([2, 2, 5], [2, 2, 11, 317]),
  ([5, 13], [2, 2, 2, 2, 11, 79]), ([2, 2, 2, 2, 7], [2, 13, 13, 41]), ([2, 2, 3, 3, 41], [3, 5, 7, 7, 17]), ([2, 2, 2, 3], [2, 2, 11, 317]),
  ([2, 523], [3, 31, 139]), ([2, 3, 3, 5], [2, 2, 3, 13, 89]), ([13, 19], [2, 2, 2, 2, 2, 3, 11, 13]), ([2, 157], [2, 3, 3, 3, 11, 23]),
  ([229], [2, 2, 7, 491]), ([2, 3, 5], [2, 2, 11, 317]), ([2, 19], [3, 3, 1549]), ([2, 5, 193], [2, 5, 5, 241]),
  ([2, 5, 7, 7], [3, 3, 1499]), ([2, 3, 5, 7], [2, 2, 11, 313]), ([3, 19], [2, 3, 11, 211]), ([7], [3, 3, 1553]),
  ([223], [2, 7, 983]), ([3, 3], [3, 3, 1553]), ([7, 37], [2, 2, 2, 2, 2, 3, 11, 13]), ([2, 5, 13], [2, 13, 13, 41]),
  ([3, 3, 7], [2, 3, 11, 211]), ([2, 5, 103], [2, 2, 2, 2, 2, 3, 3, 3, 3, 5]), ([2, 7], [3, 3, 1553]), ([3, 5, 5, 7], [3, 67, 67]),
  ([13, 41], [2, 2, 5, 673]), ([2, 193], [2, 2, 2, 3, 3, 3, 3, 3, 7]), ([2, 3, 3], [3, 3, 1553]), ([2, 2, 3, 3, 5], [2, 2, 2, 11, 157]),
  ([3, 3, 5, 11, 13], [2, 19, 199]), ([2, 2, 5, 7], [2, 13, 13, 41]), ([5, 17, 19], [2, 2, 2, 2, 2, 3, 3, 43]), ([2, 37], [2, 3, 11, 211])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem b13961 : Segment 13961 14001 := fromTable 13961 40 w13961 (by decide +kernel)

private theorem allCases : Segment 7001 14001 :=
  (join (join (join (join (join (join (join b7001 b7041) (join b7081 (join b7121 b7161))) (join (join b7201 b7241) (join b7281 (join b7321 b7361)))) (join (join (join b7401 b7441) (join b7481 (join b7521 b7561))) (join (join b7601 (join b7641 b7681)) (join b7721 (join b7761 b7801))))) (join (join (join (join b7841 b7881) (join b7921 (join b7961 b8001))) (join (join b8041 (join b8081 b8121)) (join b8161 (join b8201 b8241)))) (join (join (join b8281 b8321) (join b8361 (join b8401 b8441))) (join (join b8481 (join b8521 b8561)) (join b8601 (join b8641 b8681)))))) (join (join (join (join (join b8721 b8761) (join b8801 (join b8841 b8881))) (join (join b8921 (join b8961 b9001)) (join b9041 (join b9081 b9121)))) (join (join (join b9161 b9201) (join b9241 (join b9281 b9321))) (join (join b9361 (join b9401 b9441)) (join b9481 (join b9521 b9561))))) (join (join (join (join b9601 b9641) (join b9681 (join b9721 b9761))) (join (join b9801 (join b9841 b9881)) (join b9921 (join b9961 b10001)))) (join (join (join b10041 b10081) (join b10121 (join b10161 b10201))) (join (join b10241 (join b10281 b10321)) (join b10361 (join b10401 b10441))))))) (join (join (join (join (join (join b10481 b10521) (join b10561 (join b10601 b10641))) (join (join b10681 (join b10721 b10761)) (join b10801 (join b10841 b10881)))) (join (join (join b10921 b10961) (join b11001 (join b11041 b11081))) (join (join b11121 (join b11161 b11201)) (join b11241 (join b11281 b11321))))) (join (join (join (join b11361 b11401) (join b11441 (join b11481 b11521))) (join (join b11561 (join b11601 b11641)) (join b11681 (join b11721 b11761)))) (join (join (join b11801 b11841) (join b11881 (join b11921 b11961))) (join (join b12001 (join b12041 b12081)) (join b12121 (join b12161 b12201)))))) (join (join (join (join (join b12241 b12281) (join b12321 (join b12361 b12401))) (join (join b12441 (join b12481 b12521)) (join b12561 (join b12601 b12641)))) (join (join (join b12681 b12721) (join b12761 (join b12801 b12841))) (join (join b12881 (join b12921 b12961)) (join b13001 (join b13041 b13081))))) (join (join (join (join b13121 b13161) (join b13201 (join b13241 b13281))) (join (join b13321 (join b13361 b13401)) (join b13441 (join b13481 b13521)))) (join (join (join b13561 b13601) (join b13641 (join b13681 b13721))) (join (join b13761 (join b13801 b13841)) (join b13881 (join b13921 b13961))))))))

end OMA.TotientCover

open OMA.TotientCover in
theorem OMA.solution : OMA.R_oeis_a234567_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi
  obtain ⟨k, hk, hkm, hp⟩ := allCases n (by omega) (by omega)
  exact ⟨k, n - k, _, hk, by omega, by omega, rfl, good_index _ hp⟩

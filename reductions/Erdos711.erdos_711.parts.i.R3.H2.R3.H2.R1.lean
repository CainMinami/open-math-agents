import OMAReductions.R_Erdos711_erdos_711_parts_i_R3_H2_R3
import Mathlib

-- Reduction Erdos711.erdos_711.parts.i.R3.H2.R3.H2.R1 of step Erdos711.erdos_711.parts.i.R3.H2.R3.H2

/-!
# Inline Erdős–Pomerance `k = 1` (`L ^ 2 ≤ n ^ 3`) Discharge and Large-Divisor Hall Reduction for `Erdos711.erdos_711.parts.i.R3.H2.R3.H2`

Permanently discharges the `k = 1` (`L ^ 2 ≤ n ^ 3`, i.e., `f(n, m) ≤ n ^ (3/2)`) case completely
inline via an elementary Hall-block consecutive-difference proof:
* Partition `(m, m + 2 * n * b]` (with `b = (Nat.sqrt n - 1) / 2`, so `L = 2 * n * b + 1`
  satisfies `L ^ 2 ≤ n ^ 3`) into `b` disjoint blocks `J_v` of length `2 * n`.
* Inside each block `J_v`, every `d ∈ D ⊆ {1, ..., n}` has at least `⌊2 * n / d⌋` consecutive
  multiples, producing `⌊2 * n / d⌋ - 1` consecutive pairs `(x, y) ∈ A_v × A_v` with `y - x = d`.
  Since `y - x` uniquely recovers `d`, these pairs inject into `{(x, y) ∈ A_v × A_v : x < y}`,
  yielding `2 * ∑ d ∈ D, (⌊2 * n / d⌋ - 1) ≤ |A_v| ^ 2`.
* A three-cutoff pigeonhole lower bound at `2 * n / 3`, `n / 2`, `n / 3` implies
  `40 * |D| ^ 2 ≤ 19 * n * lb ≤ 80 * b ^ 2 * lb ≤ 40 * (b * |A_v|) ^ 2` for all `n ≥ 20000`,
  giving `|D| ≤ b * |A_v|` in every block and hence Hall's condition `|D| ≤ |D.biUnion N|` by
  summing over the `b` disjoint blocks.

For the remaining dyadic exponents `2 ≤ k` (`L ^ (2 ^ k) ≤ n ^ (2 ^ k + 1)`), reduces to:
* `H1`: Large-divisor Hall sufficiency (small divisors `d ≤ t` each have at least `n` multiples in
  `(m, m + n * t]`, so Hall's condition on `D ⊆ {d ∈ [1, n] : t < d}` suffices).
* `H2`: Large-divisor Hall condition for every dyadic exponent `2 ^ k` with `2 ≤ k`.
-/

namespace OMA.R_Erdos711_erdos_711_parts_i_R3_H2_R3_H2_R1

open Finset

private lemma card_filter_add_not {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter fun x => ¬ p x).card = s.card := by
  have h := Finset.sum_filter_add_sum_filter_not s p (fun _ => (1 : ℕ))
  simpa using h

private lemma card_fin_ge_le (n t : ℕ) :
    ((Finset.univ : Finset (Fin n)).filter fun i => t ≤ i.val).card ≤ n - t := by
  have hsub : (((Finset.univ : Finset (Fin n)).filter fun i => t ≤ i.val).image Fin.val) ⊆
      Finset.Ico t n := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hi).2, i.isLt⟩
  calc ((Finset.univ : Finset (Fin n)).filter fun i => t ≤ i.val).card
      = (((Finset.univ : Finset (Fin n)).filter fun i => t ≤ i.val).image Fin.val).card :=
        (Finset.card_image_of_injective _ Fin.val_injective).symm
    _ ≤ (Finset.Ico t n).card := Finset.card_le_card hsub
    _ = n - t := Nat.card_Ico t n

private lemma card_filter_le_mul_ge (n a c : ℕ) (D : Finset (Fin n)) :
    D.card - (n - c / a) ≤ (D.filter fun i => a * (i.val + 1) ≤ c).card := by
  have hsplit := card_filter_add_not D (fun i => a * (i.val + 1) ≤ c)
  have hsub : (D.filter fun i => ¬ a * (i.val + 1) ≤ c) ⊆
      (Finset.univ : Finset (Fin n)).filter fun i => c / a ≤ i.val := by
    intro i hi
    have hnot : ¬ a * (i.val + 1) ≤ c := (Finset.mem_filter.mp hi).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
    by_contra hlt
    have hle : i.val + 1 ≤ c / a := by omega
    have hmul : a * (i.val + 1) ≤ a * (c / a) := Nat.mul_le_mul_left a hle
    have hdiv : a * (c / a) ≤ c := Nat.mul_div_le c a
    exact hnot (le_trans hmul hdiv)
  have hle : (D.filter fun i => ¬ a * (i.val + 1) ≤ c).card ≤ n - c / a :=
    le_trans (Finset.card_le_card hsub) (card_fin_ge_le n (c / a))
  omega

private lemma block_pairs_bound (B n : ℕ) (D : Finset (Fin n)) :
    let A := (Finset.Ioc B (B + 2 * n)).filter fun x => ∃ i ∈ D, (i.val + 1) ∣ x
    2 * ∑ i ∈ D, (2 * n / (i.val + 1) - 1) ≤ A.card * A.card := by
  classical
  intro A
  let P := D.sigma fun i => Finset.range (2 * n / (i.val + 1) - 1)
  let x0 (i : Fin n) : ℕ := (i.val + 1) * (B / (i.val + 1) + 1)
  let φ : (Σ _ : Fin n, ℕ) → ℕ × ℕ :=
    fun p => (x0 p.1 + p.2 * (p.1.val + 1), x0 p.1 + (p.2 + 1) * (p.1.val + 1))
  let U := (A ×ˢ A).filter fun z => z.1 < z.2
  have hmemA : ∀ i ∈ D, ∀ t < 2 * n / (i.val + 1),
      x0 i + t * (i.val + 1) ∈ A := by
    intro i hi t ht
    set d := i.val + 1
    have hd : 0 < d := Nat.succ_pos i.val
    have hdecomp := Nat.div_add_mod B d
    have hmod := Nat.mod_lt B hd
    have hlo : B < x0 i := by
      have hd1 : d * (B / d) + B % d = B := hdecomp
      change B < d * (B / d + 1)
      rw [Nat.mul_add, Nat.mul_one]
      omega
    have hhi : x0 i + t * d ≤ B + 2 * n := by
      have h1 : x0 i + t * d = d * (B / d) + (t + 1) * d := by
        dsimp only [x0]; ring
      have h2 : (t + 1) * d ≤ (2 * n / d) * d := Nat.mul_le_mul_right d ht
      have h3 : (2 * n / d) * d ≤ 2 * n := Nat.div_mul_le_self (2 * n) d
      omega
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, hhi⟩, i, hi, ?_⟩
    refine ⟨B / d + 1 + t, ?_⟩
    dsimp only [x0]
    ring
  have hmaps : ∀ p ∈ P, φ p ∈ U := by
    intro p hp
    rcases Finset.mem_sigma.mp hp with ⟨hi, ht⟩
    have ht' : p.2 < 2 * n / (p.1.val + 1) - 1 := Finset.mem_range.mp ht
    have h1 : x0 p.1 + p.2 * (p.1.val + 1) ∈ A := hmemA p.1 hi p.2 (by omega)
    have h2 : x0 p.1 + (p.2 + 1) * (p.1.val + 1) ∈ A := hmemA p.1 hi (p.2 + 1) (by omega)
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1, h2⟩, ?_⟩
    dsimp only [φ]
    nlinarith
  have hinj : Set.InjOn φ (P : Set _) := by
    intro p1 _ p2 _ heq
    have hfst : x0 p1.1 + p1.2 * (p1.1.val + 1) = x0 p2.1 + p2.2 * (p2.1.val + 1) :=
      congrArg Prod.fst heq
    have hsnd : x0 p1.1 + (p1.2 + 1) * (p1.1.val + 1) = x0 p2.1 + (p2.2 + 1) * (p2.1.val + 1) :=
      congrArg Prod.snd heq
    have hdiff1 : x0 p1.1 + (p1.2 + 1) * (p1.1.val + 1) - (x0 p1.1 + p1.2 * (p1.1.val + 1)) =
        p1.1.val + 1 := by
      rw [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc, Nat.add_sub_cancel_left]
    have hdiff2 : x0 p2.1 + (p2.2 + 1) * (p2.1.val + 1) - (x0 p2.1 + p2.2 * (p2.1.val + 1)) =
        p2.1.val + 1 := by
      rw [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc, Nat.add_sub_cancel_left]
    have hval : p1.1.val = p2.1.val := by
      have : p1.1.val + 1 = p2.1.val + 1 := by rw [← hdiff1, ← hdiff2, hfst, hsnd]
      omega
    have h1eq : p1.1 = p2.1 := Fin.ext hval
    rcases p1 with ⟨i1, t1⟩
    rcases p2 with ⟨i2, t2⟩
    dsimp only at h1eq hfst
    subst h1eq
    have ht : t1 * (i1.val + 1) = t2 * (i1.val + 1) := by omega
    have ht_eq : t1 = t2 := Nat.eq_of_mul_eq_mul_right (Nat.succ_pos i1.val) ht
    subst ht_eq
    rfl
  have hPU : P.card ≤ U.card := by
    calc P.card = (P.image φ).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ U.card := Finset.card_le_card (Finset.image_subset_iff.mpr hmaps)
  have hPcard : P.card = ∑ i ∈ D, (2 * n / (i.val + 1) - 1) := by
    simp [P, Finset.card_sigma]
  let U' := (A ×ˢ A).filter fun z => z.2 < z.1
  have hdisj : Disjoint U U' := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    have h1 := (Finset.mem_filter.mp hz1).2
    have h2 := (Finset.mem_filter.mp hz2).2
    omega
  have hswap : U.image Prod.swap = U' := by
    ext ⟨a, b⟩
    simp only [U, U', Finset.mem_image, Finset.mem_filter, Finset.mem_product, Prod.exists,
      Prod.swap_prod_mk, Prod.mk.injEq]
    constructor
    · rintro ⟨x, y, ⟨⟨hx, hy⟩, hxy⟩, rfl, rfl⟩
      exact ⟨⟨hy, hx⟩, hxy⟩
    · rintro ⟨⟨ha, hb⟩, hba⟩
      exact ⟨b, a, ⟨⟨hb, ha⟩, hba⟩, rfl, rfl⟩
  have hUeq : U'.card = U.card := by
    rw [← hswap]
    exact Finset.card_image_of_injective U Prod.swap_injective
  have hsubAA : U ∪ U' ⊆ A ×ˢ A :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have h2U : 2 * U.card ≤ A.card * A.card := by
    have hu := Finset.card_union_of_disjoint hdisj
    have hle := Finset.card_le_card hsubAA
    rw [Finset.card_product] at hle
    omega
  omega

private lemma three_cutoff_sum_lower (n : ℕ) (D : Finset (Fin n)) :
    D.card + (D.card - (n - 2 * n / 3)) + (D.card - (n - n / 2)) +
      2 * (D.card - (n - n / 3)) ≤ ∑ i ∈ D, (2 * n / (i.val + 1) - 1) := by
  have hpt : ∀ i ∈ D,
      1 + (if 3 * (i.val + 1) ≤ 2 * n then 1 else 0) +
          (if 2 * (i.val + 1) ≤ n then 1 else 0) +
          (if 3 * (i.val + 1) ≤ n then 2 else 0) ≤ 2 * n / (i.val + 1) - 1 := by
    intro i _
    set d := i.val + 1
    have hd : 0 < d := Nat.succ_pos i.val
    have hdn : d ≤ n := i.isLt
    have hq2 : 2 ≤ 2 * n / d := (Nat.le_div_iff_mul_le hd).mpr (by omega)
    have hq3 : 3 * d ≤ 2 * n → 3 ≤ 2 * n / d := fun h => (Nat.le_div_iff_mul_le hd).mpr (by omega)
    have hq4 : 2 * d ≤ n → 4 ≤ 2 * n / d := fun h => (Nat.le_div_iff_mul_le hd).mpr (by omega)
    have hq6 : 3 * d ≤ n → 6 ≤ 2 * n / d := fun h => (Nat.le_div_iff_mul_le hd).mpr (by omega)
    split_ifs with h1 h2 h3
    · have := hq6 h3; omega
    · have := hq4 h2; omega
    · omega
    · have := hq3 h1; omega
    · omega
    · omega
    · omega
    · omega
  have hsum :
      ∑ i ∈ D, (1 + (if 3 * (i.val + 1) ≤ 2 * n then 1 else 0) +
        (if 2 * (i.val + 1) ≤ n then 1 else 0) +
        (if 3 * (i.val + 1) ≤ n then 2 else 0)) ≤
      ∑ i ∈ D, (2 * n / (i.val + 1) - 1) :=
    Finset.sum_le_sum hpt
  have h1 : ∑ i ∈ D, (if 3 * (i.val + 1) ≤ 2 * n then (1 : ℕ) else 0) =
      (D.filter fun i => 3 * (i.val + 1) ≤ 2 * n).card := by
    simp [Finset.sum_boole]
  have h2 : ∑ i ∈ D, (if 2 * (i.val + 1) ≤ n then (1 : ℕ) else 0) =
      (D.filter fun i => 2 * (i.val + 1) ≤ n).card := by
    simp [Finset.sum_boole]
  have h3 : ∑ i ∈ D, (if 3 * (i.val + 1) ≤ n then (2 : ℕ) else 0) =
      2 * (D.filter fun i => 3 * (i.val + 1) ≤ n).card := by
    have : ∀ i ∈ D, (if 3 * (i.val + 1) ≤ n then (2 : ℕ) else 0) =
        2 * (if 3 * (i.val + 1) ≤ n then 1 else 0) := by
      intro i _; split_ifs <;> rfl
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum]
    simp [Finset.sum_boole]
  have hsplit :
      ∑ i ∈ D, (1 + (if 3 * (i.val + 1) ≤ 2 * n then (1 : ℕ) else 0) +
        (if 2 * (i.val + 1) ≤ n then 1 else 0) +
        (if 3 * (i.val + 1) ≤ n then 2 else 0)) =
      D.card + (D.filter fun i => 3 * (i.val + 1) ≤ 2 * n).card +
        (D.filter fun i => 2 * (i.val + 1) ≤ n).card +
        2 * (D.filter fun i => 3 * (i.val + 1) ≤ n).card := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, h1, h2, h3]
  have hc1 := card_filter_le_mul_ge n 3 (2 * n) D
  have hc2 := card_filter_le_mul_ge n 2 n D
  have hc3 := card_filter_le_mul_ge n 3 n D
  omega

private lemma quadratic_three_cutoff (n s : ℕ) (hn : 20000 ≤ n) (hs : s ≤ n) :
    40 * s ^ 2 ≤ 19 * n * (s + (s - (n - 2 * n / 3)) + (s - (n - n / 2)) +
      2 * (s - (n - n / 3))) := by
  set c1 := s - (n - 2 * n / 3)
  set c2 := s - (n - n / 2)
  set c3 := s - (n - n / 3)
  set lb := s + c1 + c2 + 2 * c3
  have ht1 : 2 * n - 2 ≤ 3 * (2 * n / 3) := by omega
  have ht2 : n - 1 ≤ 2 * (n / 2) := by omega
  have ht3 : n - 2 ≤ 3 * (n / 3) := by omega
  by_cases h1 : 3 * s ≤ n
  · have hlb : s ≤ lb := by omega
    have hmul : 3 * (40 * s ^ 2) ≤ 3 * (19 * n * lb) := by nlinarith
    omega
  · by_cases h2 : 2 * s ≤ n
    · have hc1' : 3 * s ≤ 3 * c1 + n + 2 := by omega
      have hlb : 6 * s ≤ 3 * lb + n + 2 := by omega
      zify at hn hs h1 h2 hlb ⊢
      nlinarith [(show (0 : ℤ) ≤ (3 * (s : ℤ) - n) * (n - 2 * s) by nlinarith)]
    · by_cases h3 : 3 * s ≤ 2 * n
      · have hc1' : 3 * s ≤ 3 * c1 + n + 2 := by omega
        have hc2' : 2 * s ≤ 2 * c2 + n + 1 := by omega
        have hlb : 18 * s ≤ 6 * lb + 5 * n + 7 := by omega
        zify at hn hs h1 h2 h3 hlb ⊢
        nlinarith [(show (0 : ℤ) ≤ (2 * (s : ℤ) - n) * (2 * n - 3 * s) by nlinarith)]
      · have hc1' : 3 * s ≤ 3 * c1 + n + 2 := by omega
        have hc2' : 2 * s ≤ 2 * c2 + n + 1 := by omega
        have hc3' : 3 * s ≤ 3 * c3 + 2 * n + 2 := by omega
        have hlb : 30 * s ≤ 6 * lb + 13 * n + 15 := by omega
        zify at hn hs h1 h2 h3 hlb ⊢
        nlinarith [(show (0 : ℤ) ≤ (3 * (s : ℤ) - 2 * n) * (n - s) by nlinarith)]

private lemma erdos_pomerance_k1 :
    ∃ N : ℕ, ∀ n ≥ N, ∀ m, ∃ L,
      Erdos711.HasDivisibleDistinctTuple n m L ∧ L ^ 2 ≤ n ^ 3 := by
  classical
  refine ⟨20000, fun n hn m => ?_⟩
  set r := Nat.sqrt n
  have hr_lo : 141 ≤ r := by
    have : 141 ^ 2 ≤ n := by omega
    exact Nat.le_sqrt.mpr (by omega)
  have hr_sq : r * r ≤ n := Nat.sqrt_le n
  have hr_hi : n < (r + 1) * (r + 1) := Nat.lt_succ_sqrt n
  set b := (r - 1) / 2
  have hb_pos : 0 < b := by omega
  have hb_hi : 2 * b + 1 ≤ r := by omega
  have hb_lo : r ≤ 2 * b + 2 := by omega
  have h80b : 19 * n ≤ 80 * b ^ 2 := by
    zify at hr_lo hr_hi hb_lo ⊢
    nlinarith
  set L := 2 * n * b + 1
  have hL_bd : L ^ 2 ≤ n ^ 3 := by
    have hLr : L ≤ n * r := by
      have : 2 * n * b + 1 ≤ n * (2 * b + 1) := by nlinarith
      exact le_trans this (Nat.mul_le_mul_left n hb_hi)
    calc L ^ 2 ≤ (n * r) ^ 2 := Nat.pow_le_pow_left hLr 2
      _ = n ^ 2 * (r * r) := by ring
      _ ≤ n ^ 2 * n := Nat.mul_le_mul_left (n ^ 2) hr_sq
      _ = n ^ 3 := by ring
  let Nset (i : Fin n) : Finset ℕ :=
    (Finset.Ioc m (m + 2 * n * b)).filter fun x => (i.val + 1) ∣ x
  let J (v : Fin b) : Finset ℕ :=
    Finset.Ioc (m + 2 * n * v.val) (m + 2 * n * (v.val + 1))
  have hall : ∀ D : Finset (Fin n), D.card ≤ (D.biUnion Nset).card := by
    intro D
    have hDle : D.card ≤ n := by
      calc D.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ D
        _ = n := Fintype.card_fin n
    have hblk : ∀ v : Fin b, D.card ≤ b * ((D.biUnion Nset) ∩ J v).card := by
      intro v
      let Av := (Finset.Ioc (m + 2 * n * v.val) (m + 2 * n * v.val + 2 * n)).filter
        fun x => ∃ i ∈ D, (i.val + 1) ∣ x
      have hsub : Av ⊆ (D.biUnion Nset) ∩ J v := by
        intro x hx
        rcases Finset.mem_filter.mp hx with ⟨hxI, i, hiD, hdvd⟩
        rcases Finset.mem_Ioc.mp hxI with ⟨hxlo, hxhi⟩
        have hv1 : v.val + 1 ≤ b := v.isLt
        have hxhi' : x ≤ m + 2 * n * (v.val + 1) := by
          rw [Nat.mul_add, Nat.mul_one, ← Nat.add_assoc]; exact hxhi
        have hxL : x ≤ m + 2 * n * b :=
          le_trans hxhi' (Nat.add_le_add_left (Nat.mul_le_mul_left (2 * n) hv1) m)
        refine Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨i, hiD, ?_⟩,
          Finset.mem_Ioc.mpr ⟨hxlo, hxhi'⟩⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, hxL⟩, hdvd⟩
      have hAv_le : Av.card ≤ ((D.biUnion Nset) ∩ J v).card := Finset.card_le_card hsub
      have hpairs := block_pairs_bound (m + 2 * n * v.val) n D
      have hcut := three_cutoff_sum_lower n D
      have hquad := quadratic_three_cutoff n D.card hn hDle
      have hsq : D.card ^ 2 ≤ (b * Av.card) ^ 2 := by
        set lb := D.card + (D.card - (n - 2 * n / 3)) + (D.card - (n - n / 2)) +
          2 * (D.card - (n - n / 3))
        have h1 : 40 * D.card ^ 2 ≤ 80 * b ^ 2 * lb :=
          le_trans hquad (Nat.mul_le_mul_right lb h80b)
        have h2 : 2 * lb ≤ Av.card * Av.card := le_trans (Nat.mul_le_mul_left 2 hcut) hpairs
        have h3 : 40 * D.card ^ 2 ≤ 40 * (b * Av.card) ^ 2 := by
          calc 40 * D.card ^ 2 ≤ 40 * b ^ 2 * (2 * lb) := by nlinarith
            _ ≤ 40 * b ^ 2 * (Av.card * Av.card) := Nat.mul_le_mul_left (40 * b ^ 2) h2
            _ = 40 * (b * Av.card) ^ 2 := by ring
        omega
      have hD_le : D.card ≤ b * Av.card := by
        by_contra hlt
        have hlt' : b * Av.card < D.card := by omega
        have hsqlt : (b * Av.card) ^ 2 < D.card ^ 2 := Nat.pow_lt_pow_left hlt' (by omega)
        omega
      exact le_trans hD_le (Nat.mul_le_mul_left b hAv_le)
    have hdisj : ∀ u v : Fin b, u ≠ v → Disjoint (J u) (J v) := by
      intro u v huv
      rw [Finset.disjoint_left]
      intro x hxu hxv
      rcases Finset.mem_Ioc.mp hxu with ⟨hu1, hu2⟩
      rcases Finset.mem_Ioc.mp hxv with ⟨hv1, hv2⟩
      have hne : u.val ≠ v.val := fun h => huv (Fin.ext h)
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have : u.val + 1 ≤ v.val := hlt
        have : 2 * n * (u.val + 1) ≤ 2 * n * v.val := Nat.mul_le_mul_left (2 * n) this
        omega
      · have : v.val + 1 ≤ u.val := hgt
        have : 2 * n * (v.val + 1) ≤ 2 * n * u.val := Nat.mul_le_mul_left (2 * n) this
        omega
    have hsum : b * D.card ≤ b * ∑ v : Fin b, ((D.biUnion Nset) ∩ J v).card := by
      calc b * D.card = ∑ _v : Fin b, D.card := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        _ ≤ ∑ v : Fin b, b * ((D.biUnion Nset) ∩ J v).card :=
            Finset.sum_le_sum fun v _ => hblk v
        _ = b * ∑ v : Fin b, ((D.biUnion Nset) ∩ J v).card := by rw [Finset.mul_sum]
    have hle : D.card ≤ ∑ v : Fin b, ((D.biUnion Nset) ∩ J v).card :=
      Nat.le_of_mul_le_mul_left hsum hb_pos
    have hunion : (Finset.univ.biUnion fun v : Fin b => (D.biUnion Nset) ∩ J v).card =
        ∑ v : Fin b, ((D.biUnion Nset) ∩ J v).card := by
      apply Finset.card_biUnion
      intro u _ v _ huv
      exact Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right (hdisj u v huv)
    have hsubU : (Finset.univ.biUnion fun v : Fin b => (D.biUnion Nset) ∩ J v) ⊆
        D.biUnion Nset :=
      Finset.biUnion_subset.mpr fun _ _ => Finset.inter_subset_left
    exact le_trans hle (hunion ▸ Finset.card_le_card hsubU)
  obtain ⟨a, hinj, hmem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' Nset).1 hall
  refine ⟨L, ⟨a, hinj, fun i => ?_⟩, hL_bd⟩
  rcases Finset.mem_filter.mp (hmem i) with ⟨hI, hdvd⟩
  rcases Finset.mem_Ioc.mp hI with ⟨hlo, hhi⟩
  exact ⟨hlo, by omega, hdvd⟩

/-- Large-divisor Hall sufficiency: to produce `n` distinct multiples of `1, ..., n` in
`(m, m + n * t + 1)`, it suffices that every subset `D` of large divisors `t < d ≤ n`
has at least `|D|` multiples in `(m, m + n * t]`, since each small divisor `d ≤ t`
already has at least `n` multiples in `(m, m + n * t]`. -/
def H1 : Prop :=
  ∀ n m t : ℕ, 1 ≤ n → 1 ≤ t →
    (∀ D : Finset ℕ, D ⊆ (Finset.Icc 1 n).filter (fun d => t < d) →
      D.card ≤ ((Finset.Ioc m (m + n * t)).filter (fun x => ∃ d ∈ D, d ∣ x)).card) →
    Erdos711.HasDivisibleDistinctTuple n m (n * t + 1)

/-- Large-divisor Hall condition for dyadic exponents `2 ^ k` with `2 ≤ k`: for every
`k ≥ 2`, all large `n`, and every `m`, there is `t ≥ 1` with `(n * t + 1) ^ (2 ^ k) ≤ n ^ (2 ^ k + 1)`
such that every subset `D` of divisors in `(t, n]` has at least `|D|` multiples in `(m, m + n * t]`. -/
def H2 : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∃ N : ℕ, ∀ n ≥ N, ∀ m, ∃ t : ℕ,
    1 ≤ t ∧ (n * t + 1) ^ (2 ^ k) ≤ n ^ (2 ^ k + 1) ∧
    ∀ D : Finset ℕ, D ⊆ (Finset.Icc 1 n).filter (fun d => t < d) →
      D.card ≤ ((Finset.Ioc m (m + n * t)).filter (fun x => ∃ d ∈ D, d ∣ x)).card

theorem main : H1 → H2 → OMA.R_Erdos711_erdos_711_parts_i_R3_H2_R3.H2 := by
  intro h1 h2 k hk
  by_cases hk1 : k = 1
  · subst hk1
    simpa using erdos_pomerance_k1
  · obtain ⟨N, hN⟩ := h2 k (by omega)
    refine ⟨max N 1, fun n hn m => ?_⟩
    have hn1 : 1 ≤ n := le_trans (le_max_right N 1) hn
    obtain ⟨t, ht1, hbd, hhall⟩ := hN n (le_trans (le_max_left N 1) hn) m
    exact ⟨n * t + 1, h1 n m t hn1 ht1 hhall, hbd⟩

end OMA.R_Erdos711_erdos_711_parts_i_R3_H2_R3_H2_R1

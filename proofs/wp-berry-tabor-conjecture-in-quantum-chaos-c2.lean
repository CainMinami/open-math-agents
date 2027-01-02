import OMAStatements.S_wp_berry_tabor_conjecture_in_quantum_chaos_c2
import Mathlib

/-!
Proof of wp-berry-tabor-conjecture-in-quantum-chaos-c2. Source of the argument: P. Sarnak, Values at integers of binary
quadratic forms (1997), as reported by J. Marklof, The Berry-Tabor conjecture (2001),
http://www.maths.bris.ac.uk/~majm/bib/3ecm.pdf : tori commensurable with the square torus have highly degenerate spectra
(Landau, sums of two squares have density zero), they are dense, and a Baire category argument transfers the degeneracy
to topologically generic tori.

Plan. 1. Sums of two squares have density zero (sieve by the primes 3 mod 4, whose reciprocals have divergent sum).
2. Fourier analysis on the torus: the multiplicity of an eigenvalue is the number of dual lattice vectors on a circle.
3. For lattices with rational coordinates the eigenvalues are a constant times sums of two squares, so that most
consecutive spacings vanish. 4. The first N levels depend continuously on the lattice. 5. Baire category.
6. A spacing distribution concentrated at 0 forces many close pairs.
-/

open OMA.S_wp_berry_tabor_conjecture_in_quantum_chaos_c2
open Filter Topology MeasureTheory

/-- good residues -/
def btGood (p : ℕ) (n : ℕ) : Prop := ¬ (p ∣ n ∧ ¬ p ^ 2 ∣ n)

lemma bt_sq_good {p n : ℕ} (hp : p.Prime) (h3 : p % 4 = 3) (hn : ∃ x y : ℕ, n = x ^ 2 + y ^ 2) : btGood p n := by
  rintro ⟨h1, h2⟩
  have hn0 : n ≠ 0 := by rintro rfl; exact h2 (dvd_zero _)
  have hev := (Nat.eq_sq_add_sq_iff.1 hn) p (Nat.mem_primeFactors.2 ⟨hp, h1, hn0⟩) h3
  have hpf := Fact.mk hp
  have h4 : padicValNat p n = 1 := by
    have a1 : 1 ≤ padicValNat p n := (padicValNat_dvd_iff_le hn0).1 (by simpa using h1)
    have a2 : ¬ 2 ≤ padicValNat p n := fun h => h2 ((padicValNat_dvd_iff_le hn0).2 h)
    omega
  rw [h4] at hev
  exact absurd hev (by decide)

open Classical in
lemma bt_card_bad (p : ℕ) (hp : p.Prime) :
    p - 1 ≤ ((Finset.range (p ^ 2)).filter (fun n => ¬ btGood p n)).card := by
  have : ((Finset.range (p - 1)).image (fun i => p * (i + 1))) ⊆
      ((Finset.range (p ^ 2)).filter (fun n => ¬ btGood p n)) := by
    intro n hn
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hn
    have hi' := Finset.mem_range.1 hi
    have hp0 := hp.pos
    have h1 : i + 1 < p := by omega
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 ?_, ?_⟩
    · rw [pow_two]; exact Nat.mul_lt_mul_of_pos_left h1 hp0
    · unfold btGood
      rw [not_not]
      refine ⟨dvd_mul_right _ _, fun h => ?_⟩
      rw [pow_two] at h
      have := Nat.le_of_dvd (by omega) (Nat.dvd_of_mul_dvd_mul_left hp0 h)
      omega
  refine le_trans ?_ (Finset.card_le_card this)
  rw [Finset.card_image_of_injective, Finset.card_range]
  intro a b h
  have := Nat.eq_of_mul_eq_mul_left hp.pos h
  omega

open Classical in
lemma bt_card_mul (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a.Coprime b) (P Q : ℕ → Prop)
    (hP : ∀ n, P (n % a) ↔ P n) (hQ : ∀ n, Q (n % b) ↔ Q n) :
    ((Finset.range (a * b)).filter (fun n => P n ∧ Q n)).card ≤
      ((Finset.range a).filter P).card * ((Finset.range b).filter Q).card := by
  rw [← Finset.card_product]
  refine Finset.card_le_card_of_injOn (fun n => (n % a, n % b)) ?_ ?_
  · intro n hn
    obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hn
    refine Finset.mem_coe.2 (Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.mod_lt _ (Nat.pos_of_ne_zero ha)), (hP n).2 h2⟩,
      Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.mod_lt _ (Nat.pos_of_ne_zero hb)), (hQ n).2 h3⟩⟩)
  · intro n hn m hm h
    have h1 := Finset.mem_range.1 (Finset.mem_filter.1 hn).1
    have h2 := Finset.mem_range.1 (Finset.mem_filter.1 hm).1
    have h3 : n ≡ m [MOD a] := (Prod.mk.inj h).1
    have h4 : n ≡ m [MOD b] := (Prod.mk.inj h).2
    have := (Nat.modEq_and_modEq_iff_modEq_mul hab).1 ⟨h3, h4⟩
    exact Nat.ModEq.eq_of_lt_of_lt this h1 h2

lemma btGood_mod (p M n : ℕ) (h : p ^ 2 ∣ M) : btGood p (n % M) ↔ btGood p n := by
  have hp : p ∣ M := (dvd_pow_self p two_ne_zero).trans h
  unfold btGood
  rw [Nat.dvd_mod_iff hp, Nat.dvd_mod_iff h]

open Classical in
lemma bt_card_prod (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    (((Finset.range (∏ p ∈ S, p ^ 2)).filter (fun n => ∀ p ∈ S, btGood p n)).card : ℝ) ≤
      (∏ p ∈ S, (p : ℝ) ^ 2) * Real.exp (-∑ p ∈ S, (1 / (2 * p) : ℝ)) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert q S hq ih =>
    have hq' := hS q (Finset.mem_insert_self _ _)
    have ih := ih (fun p hp => hS p (Finset.mem_insert_of_mem hp))
    rw [Finset.prod_insert hq, Finset.prod_insert hq, Finset.sum_insert hq]
    have hcop : Nat.Coprime (q ^ 2) (∏ p ∈ S, p ^ 2) := by
      refine Nat.Coprime.prod_right fun p hp => ?_
      refine Nat.Coprime.pow _ _ ((Nat.coprime_primes hq' (hS p (Finset.mem_insert_of_mem hp))).2 ?_)
      rintro rfl; exact hq hp
    have h1 := bt_card_mul (q ^ 2) (∏ p ∈ S, p ^ 2) (pow_ne_zero _ hq'.ne_zero)
      (Finset.prod_ne_zero_iff.2 fun p hp => pow_ne_zero _ (hS p (Finset.mem_insert_of_mem hp)).ne_zero) hcop
      (btGood q) (fun n => ∀ p ∈ S, btGood p n) (fun n => btGood_mod q _ n dvd_rfl)
      (fun n => forall₂_congr fun p hp => btGood_mod p _ n (Finset.dvd_prod_of_mem (fun p => p ^ 2) hp))
    have h2 : (((Finset.range (q ^ 2)).filter (btGood q)).card : ℝ) ≤ (q : ℝ) ^ 2 * Real.exp (-(1 / (2 * q))) := by
      have e1 := Finset.card_filter_add_card_filter_not (s := Finset.range (q ^ 2)) (btGood q)
      have e2 := bt_card_bad q hq'
      rw [Finset.card_range] at e1
      have e2' : q - 1 ≤ ((Finset.range (q ^ 2)).filter (fun n => ¬ btGood q n)).card := by convert e2
      have e3 : ((Finset.range (q ^ 2)).filter (btGood q)).card + (q - 1) ≤ q ^ 2 := by omega
      have hq2 := hq'.two_le
      have e4 : (((Finset.range (q ^ 2)).filter (btGood q)).card : ℝ) + ((q : ℝ) - 1) ≤ (q : ℝ) ^ 2 := by
        have := (Nat.cast_le (α := ℝ)).2 e3
        push_cast [Nat.cast_sub hq'.one_le] at this
        exact this
      have hq2' : (2 : ℝ) ≤ q := by exact_mod_cast hq2
      have e5 : (1 : ℝ) - 1 / (2 * q) ≤ Real.exp (-(1 / (2 * q))) := by
        have := Real.add_one_le_exp (-(1 / (2 * (q : ℝ))))
        linarith
      have e6 : (q : ℝ) ^ 2 * (1 - 1 / (2 * q)) = (q : ℝ) ^ 2 - q / 2 := by field_simp
      nlinarith [mul_le_mul_of_nonneg_left e5 (by positivity : (0 : ℝ) ≤ (q : ℝ) ^ 2)]
    have h3 : (((Finset.range (q ^ 2 * ∏ p ∈ S, p ^ 2)).filter (fun n => ∀ p ∈ insert q S, btGood p n)).card : ℝ) ≤
        ((Finset.range (q ^ 2)).filter (btGood q)).card *
          ((Finset.range (∏ p ∈ S, p ^ 2)).filter (fun n => ∀ p ∈ S, btGood p n)).card := by
      rw [← Nat.cast_mul]
      refine Nat.cast_le.2 ?_
      have hfe : (Finset.range (q ^ 2 * ∏ p ∈ S, p ^ 2)).filter (fun n => ∀ p ∈ insert q S, btGood p n) =
          (Finset.range (q ^ 2 * ∏ p ∈ S, p ^ 2)).filter (fun n => btGood q n ∧ ∀ p ∈ S, btGood p n) := by
        ext n; simp
      rw [hfe]; convert h1
    refine h3.trans ?_
    calc _ ≤ ((q : ℝ) ^ 2 * Real.exp (-(1 / (2 * q)))) * ((∏ p ∈ S, (p : ℝ) ^ 2) * Real.exp (-∑ p ∈ S, (1 / (2 * p) : ℝ))) :=
          mul_le_mul h2 ih (by positivity) (by positivity)
      _ = _ := by rw [neg_add, Real.exp_add]; ring

open ArithmeticFunction.vonMangoldt in
lemma bt_exists_primes (C : ℝ) : ∃ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ p % 4 = 3) ∧ C ≤ ∑ p ∈ S, (1 / (2 * p) : ℝ) := by
  classical
  by_contra hcon
  push Not at hcon
  have hun : IsUnit (3 : ZMod 4) := by decide
  have hz : ∀ n : ℕ, ((n : ZMod 4) = 3) ↔ n % 4 = 3 := by
    intro n
    have := ZMod.natCast_eq_natCast_iff' n 3 4
    simpa using this
  set g : ℕ → ℝ := fun n => if n.Prime ∧ n % 4 = 3 then (1 / n : ℝ) else 0 with hg
  have hg0 : ∀ n, 0 ≤ g n := fun n => by simp only [hg]; split_ifs <;> positivity
  have hgs : Summable g := by
    refine summable_of_sum_le (c := 2 * C) hg0 fun u => ?_
    have h1 := hcon (u.filter (fun n => n.Prime ∧ n % 4 = 3)) (fun p hp => (Finset.mem_filter.1 hp).2)
    have h2 : ∑ n ∈ u, g n = 2 * ∑ p ∈ u.filter (fun n => n.Prime ∧ n % 4 = 3), (1 / (2 * p) : ℝ) := by
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ => ?_
      simp only [hg]; split_ifs with h
      · have : (n : ℝ) ≠ 0 := by exact_mod_cast h.1.ne_zero
        field_simp
      · rfl
    rw [h2]; linarith
  set r : ℕ → ℝ := residueClass (3 : ZMod 4) with hr
  have hr0 : ∀ n, 0 ≤ r n := residueClass_nonneg _
  have hes : Summable fun n : ℕ => (if n.Prime then 0 else r n) / n := summable_residueClass_non_primes_div (3 : ZMod 4)
  obtain ⟨T, hT⟩ : ∃ T : Finset ℕ, ∑' n, g n - ∑ n ∈ T, g n < 1 / 8 := by
    have h1 : HasSum g (∑' n, g n) := hgs.hasSum
    have h2 : Tendsto (fun T : Finset ℕ => ∑ n ∈ T, g n) atTop (𝓝 (∑' n, g n)) := h1
    obtain ⟨T, hT⟩ := (h2.eventually (lt_mem_nhds (show ∑' n, g n - 1 / 8 < ∑' n, g n by linarith))).exists
    exact ⟨T, by linarith⟩
  obtain ⟨C', hC'⟩ := LSeries_residueClass_lower_bound hun
  set K : ℝ := ∑' n : ℕ, (if n.Prime then 0 else r n) / n + ∑ n ∈ T, r n / n with hK
  have key : ∀ t : ℝ, 0 < t → t ≤ 1 → 1 / 2 - C' * t ≤ t * K + 1 / 8 := by
    intro t ht ht1
    have h1 := hC' (x := 1 + t) ⟨by linarith, by linarith⟩
    have htot : ((Nat.totient 4 : ℕ) : ℝ) = 2 := by
      have : Nat.totient 4 = 2 := by decide
      rw [this]; norm_num
    rw [htot, add_sub_cancel_left] at h1
    have h2 : t * ∑' n : ℕ, r n / (n : ℝ) ^ (1 + t) ≤ t * K + (∑' n, g n - ∑ n ∈ T, g n) := by
      have hB : HasSum (fun n : ℕ => t * ((if n.Prime then 0 else r n) / n + if n ∈ T then r n / n else 0) +
          (g n - if n ∈ T then g n else 0)) (t * K + (∑' n, g n - ∑ n ∈ T, g n)) := by
        have a1 : HasSum (fun n : ℕ => if n ∈ T then r n / n else 0) (∑ n ∈ T, r n / n) := by
          have : HasSum (fun n : ℕ => if n ∈ T then r n / n else 0) (∑ n ∈ T, if n ∈ T then r n / n else 0) := hasSum_sum_of_ne_finset_zero (fun n hn => by simp [hn])
          rwa [Finset.sum_congr rfl (fun n hn => if_pos hn)] at this
        have a2 : HasSum (fun n : ℕ => if n ∈ T then g n else 0) (∑ n ∈ T, g n) := by
          have : HasSum (fun n : ℕ => if n ∈ T then g n else 0) (∑ n ∈ T, if n ∈ T then g n else 0) := hasSum_sum_of_ne_finset_zero (fun n hn => by simp [hn])
          rwa [Finset.sum_congr rfl (fun n hn => if_pos hn)] at this
        exact ((hes.hasSum.add a1).mul_left t).add (hgs.hasSum.sub a2)
      rw [← hB.tsum_eq, ← tsum_mul_left]
      have hle : ∀ n : ℕ, t * (r n / (n : ℝ) ^ (1 + t)) ≤ t * ((if n.Prime then 0 else r n) / n + if n ∈ T then r n / n else 0) +
          (g n - if n ∈ T then g n else 0) := by
        intro n
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · have : r 0 = 0 := residueClass_apply_zero _
          simp [this, hg]
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
        have hn0 : (0 : ℝ) < n := by linarith
        have hmono : r n / (n : ℝ) ^ (1 + t) ≤ r n / n := by
          refine div_le_div_of_nonneg_left (hr0 n) hn0 ?_
          conv_lhs => rw [← Real.rpow_one (n : ℝ)]
          exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
        have hmono' := mul_le_mul_of_nonneg_left hmono ht.le
        have hrn : 0 ≤ r n / n := div_nonneg (hr0 n) hn0.le
        by_cases hp : n.Prime
        · by_cases hnT : n ∈ T
          · simp only [hp, hnT, if_true, zero_div, zero_add, sub_self, add_zero]; exact hmono'
          · simp only [hp, hnT, if_true, if_false, zero_div, zero_add, add_zero, mul_zero, sub_zero]
            by_cases h3 : n % 4 = 3
            · have e1 : r n = Real.log n := by
                simp only [hr, residueClass]
                rw [Set.indicator_of_mem (show n ∈ {n : ℕ | (n : ZMod 4) = 3} from (hz n).2 h3)]
                exact ArithmeticFunction.vonMangoldt_apply_prime hp
              simp only [hg, hp, h3, and_self, if_true]
              rw [e1, Real.rpow_add hn0, Real.rpow_one]
              have e2 : t * Real.log n ≤ (n : ℝ) ^ t := by
                rw [← Real.log_rpow hn0]
                have := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn0 t)
                linarith
              have e3 : 0 < (n : ℝ) ^ t := Real.rpow_pos_of_pos hn0 t
              rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) hn0]
              nlinarith
            · have e1 : r n = 0 := by
                simp only [hr, residueClass]
                exact Set.indicator_of_notMem (show n ∉ {n : ℕ | (n : ZMod 4) = 3} from fun h => h3 ((hz n).1 h)) _
              rw [e1]; simp [hg0 n]
        · have hgn : g n = 0 := by simp [hg, hp]
          simp only [hp, if_false, hgn, ite_self, sub_zero, add_zero]
          refine hmono'.trans (mul_le_mul_of_nonneg_left ?_ ht.le)
          have : 0 ≤ if n ∈ T then r n / (n : ℝ) else 0 := by split_ifs <;> [exact hrn; exact le_rfl]
          linarith
      refine Summable.tsum_le_tsum hle ?_ hB.summable
      refine Summable.of_nonneg_of_le (fun n => mul_nonneg ht.le (div_nonneg (hr0 n) (by positivity))) hle hB.summable
    have h3 := mul_le_mul_of_nonneg_left h1 ht.le
    have h4 : t * ((2 : ℝ)⁻¹ / t - C') = 1 / 2 - C' * t := by field_simp
    rw [h4] at h3
    linarith
  set A := |C'| + |K| + 1 with hA
  have hA1 : 1 ≤ A := by have := abs_nonneg C'; have := abs_nonneg K; linarith
  have h5 := key (1 / (4 * A)) (by positivity) (by rw [div_le_one (by positivity)]; linarith)
  have h6 : (C' + K) * (1 / (4 * A)) ≤ 1 / 4 := by
    have : C' + K ≤ A := by have := le_abs_self C'; have := le_abs_self K; linarith
    calc (C' + K) * (1 / (4 * A)) ≤ A * (1 / (4 * A)) := mul_le_mul_of_nonneg_right this (by positivity)
      _ = 1 / 4 := by field_simp
  nlinarith

open Classical in
/-- sums of two squares have density zero -/
lemma bt_landau (η : ℝ) (hη : 0 < η) : ∃ X0 : ℕ, ∀ X ≥ X0,
    (((Finset.range X).filter (fun n => ∃ x y : ℕ, n = x ^ 2 + y ^ 2)).card : ℝ) ≤ η * X := by
  obtain ⟨S, hS, hC⟩ := bt_exists_primes (-Real.log (η / 2))
  set M := ∏ p ∈ S, p ^ 2 with hM
  have hM0 : 0 < M := Finset.prod_pos fun p hp => pow_pos (hS p hp).1.pos _
  have hcard := bt_card_prod S (fun p hp => (hS p hp).1)
  set G := (Finset.range M).filter (fun n => ∀ p ∈ S, btGood p n) with hG
  have hG1 : (G.card : ℝ) ≤ M * (η / 2) := by
    refine hcard.trans ?_
    rw [hM]; push_cast
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← Real.exp_log (show 0 < η / 2 by positivity)]
    exact Real.exp_le_exp.2 (by linarith)
  refine ⟨M, fun X hX => ?_⟩
  have h1 : ((Finset.range X).filter (fun n => ∃ x y : ℕ, n = x ^ 2 + y ^ 2)).card ≤ (X / M + 1) * G.card := by
    rw [← Finset.card_range (X / M + 1), ← Finset.card_product]
    refine Finset.card_le_card_of_injOn (fun n => (n / M, n % M)) ?_ ?_
    · intro n hn
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hn
      refine Finset.mem_coe.2 (Finset.mem_product.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right (Finset.mem_range.1 h1).le)),
        Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.mod_lt _ hM0), fun p hp => ?_⟩⟩)
      exact (btGood_mod p M n (Finset.dvd_prod_of_mem (fun p => p ^ 2) hp)).2 (bt_sq_good (hS p hp).1 (hS p hp).2 h2)
    · intro n _ m _ h
      have h1 : n / M = m / M := (Prod.mk.inj h).1
      have h2 : n % M = m % M := (Prod.mk.inj h).2
      rw [← Nat.div_add_mod n M, ← Nat.div_add_mod m M, h1, h2]
  have h2 : (X / M + 1) * M ≤ 2 * X := by
    have := Nat.div_mul_le_self X M
    nlinarith
  have h2' : ((X / M + 1 : ℕ) : ℝ) * M ≤ 2 * X := by exact_mod_cast h2
  calc _ ≤ (((X / M + 1) * G.card : ℕ) : ℝ) := by exact_mod_cast h1
    _ = ((X / M + 1 : ℕ) : ℝ) * G.card := by push_cast; ring
    _ ≤ ((X / M + 1 : ℕ) : ℝ) * (M * (η / 2)) := mul_le_mul_of_nonneg_left hG1 (by positivity)
    _ = (((X / M + 1 : ℕ) : ℝ) * M) * (η / 2) := by ring
    _ ≤ (2 * X) * (η / 2) := mul_le_mul_of_nonneg_right h2' (by positivity)
    _ = η * X := by ring

noncomputable def btD (b : Fin 2 → Plane) : ℝ := b 0 0 * b 1 1 - b 0 1 * b 1 0
noncomputable def btx0 (b : Fin 2 → Plane) (v : ℤ × ℤ) : ℝ := (v.1 * b 1 1 - v.2 * b 0 1) / btD b
noncomputable def btx1 (b : Fin 2 → Plane) (v : ℤ × ℤ) : ℝ := (v.2 * b 0 0 - v.1 * b 1 0) / btD b
/-- the eigenvalue attached to the dual lattice vector `v` -/
noncomputable def btlam (b : Fin 2 → Plane) (v : ℤ × ℤ) : ℝ := 4 * Real.pi ^ 2 * (btx0 b v ^ 2 + btx1 b v ^ 2)
noncomputable def btL (b : Fin 2 → Plane) (v : ℤ × ℤ) : Plane →L[ℝ] ℝ :=
  btx0 b v • (EuclideanSpace.proj 0 : Plane →L[ℝ] ℝ) + btx1 b v • (EuclideanSpace.proj 1 : Plane →L[ℝ] ℝ)
noncomputable def btchar (b : Fin 2 → Plane) (v : ℤ × ℤ) : Plane → ℂ :=
  fun x => Complex.exp (2 * Real.pi * Complex.I * ((btL b v x : ℝ) : ℂ))

lemma btL_apply (b v x) : btL b v x = btx0 b v * x 0 + btx1 b v * x 1 := by
  simp [btL]

lemma btL_b0 {b} (hD : btD b ≠ 0) (v) : btL b v (b 0) = v.1 := by
  rw [btL_apply, btx0, btx1]; field_simp; unfold btD; ring
lemma btL_b1 {b} (hD : btD b ≠ 0) (v) : btL b v (b 1) = v.2 := by
  rw [btL_apply, btx0, btx1]; field_simp; unfold btD; ring

lemma btL_pt {b} (hD : btD b ≠ 0) (v) (s t : ℝ) : btL b v (s • b 0 + t • b 1) = s * v.1 + t * v.2 := by
  rw [map_add, map_smul, map_smul, btL_b0 hD, btL_b1 hD]; simp

lemma btL_neg (b v x) : btL b (-v) x = - btL b v x := by
  simp only [btL_apply, btx0, btx1, Prod.fst_neg, Prod.snd_neg, Int.cast_neg]; ring

lemma btchar_neg (b v x) : btchar b v x * btchar b (-v) x = 1 := by
  unfold btchar
  rw [btL_neg, ← Complex.exp_add]
  push_cast
  rw [mul_neg, add_neg_cancel, Complex.exp_zero]

lemma btchar_hasFDerivAt (b v x) : HasFDerivAt (btchar b v)
    (btchar b v x • ((2 * Real.pi * Complex.I : ℂ) • (Complex.ofRealCLM.comp (btL b v)))) x := by
  have h1 : HasFDerivAt (fun x => ((btL b v x : ℝ) : ℂ)) (Complex.ofRealCLM.comp (btL b v)) x :=
    (Complex.ofRealCLM.comp (btL b v)).hasFDerivAt
  exact (h1.const_mul (2 * Real.pi * Complex.I : ℂ)).cexp

lemma btchar_fderiv (b v x w) : fderiv ℝ (btchar b v) x w = 2 * Real.pi * Complex.I * (btL b v w : ℂ) * btchar b v x := by
  rw [(btchar_hasFDerivAt b v x).fderiv]
  simp; ring

lemma btchar_contDiff (b v) {n : WithTop ℕ∞} : ContDiff ℝ n (btchar b v) := by
  have h1 : ContDiff ℝ n (fun x => ((btL b v x : ℝ) : ℂ)) :=
    (Complex.ofRealCLM.comp (btL b v)).contDiff
  exact (contDiff_const.mul h1).cexp

lemma btchar_per {b} (hD : btD b ≠ 0) (v i x) : btchar b v (x + b i) = btchar b v x := by
  have key : ∃ n : ℤ, btL b v (b i) = n := by
    fin_cases i
    · exact ⟨v.1, btL_b0 hD v⟩
    · exact ⟨v.2, btL_b1 hD v⟩
  obtain ⟨n, hn⟩ := key
  unfold btchar
  rw [map_add, hn, Complex.exp_eq_exp_iff_exists_int]
  exact ⟨n, by push_cast; ring⟩

lemma bt_lap {f : Plane → ℂ} (hf : ContDiff ℝ 2 f) (x) :
    (Laplacian.laplacian f : Plane → ℂ) x = ∑ i : Fin 2, fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single i 1)) x (EuclideanSpace.single i 1) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f (EuclideanSpace.basisFun (Fin 2) ℝ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedFDeriv_two_apply]
  have h1 : DifferentiableAt ℝ (fderiv ℝ f) x := (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x
  rw [fderiv_clm_apply h1 (differentiableAt_const _)]
  simp

lemma btchar_lap (b v x) : (Laplacian.laplacian (btchar b v) : Plane → ℂ) x = -(btlam b v : ℂ) * btchar b v x := by
  rw [bt_lap (btchar_contDiff b v)]
  have h : ∀ w, (fun y => fderiv ℝ (btchar b v) y w) = fun y => (2 * Real.pi * Complex.I * (btL b v w : ℂ)) * btchar b v y := by
    intro w; funext y; exact btchar_fderiv b v y w
  have h2 : ∀ w, fderiv ℝ (fun y => fderiv ℝ (btchar b v) y w) x w =
      (2 * Real.pi * Complex.I * (btL b v w : ℂ)) * (2 * Real.pi * Complex.I * (btL b v w : ℂ) * btchar b v x) := by
    intro w
    rw [h, fderiv_const_mul (btchar_hasFDerivAt b v x).differentiableAt, smul_apply, btchar_fderiv, smul_eq_mul]
  rw [Fin.sum_univ_two, h2, h2]
  simp only [btL_apply, btlam]
  simp
  ring_nf
  simp [Complex.I_sq]
  ring

lemma btchar_mem {b} (hD : btD b ≠ 0) (v) : btchar b v ∈ eigenspace b (btlam b v) := by
  refine ⟨btchar_contDiff b v, btchar_per hD v, fun x => ?_⟩
  rw [btchar_lap]; ring

/-- double integral over the fundamental domain -/
noncomputable def btJ (b : Fin 2 → Plane) (F : Plane → ℂ) : ℂ :=
  ∫ s in (0:ℝ)..1, ∫ t in (0:ℝ)..1, F (s • b 0 + t • b 1)

lemma bt_cont2 (b : Fin 2 → Plane) {F : Plane → ℂ} (hF : Continuous F) :
    Continuous (Function.uncurry fun s t : ℝ => F (s • b 0 + t • b 1)) := by
  unfold Function.uncurry; fun_prop

lemma btJ_add (b) {F G : Plane → ℂ} (hF : Continuous F) (hG : Continuous G) :
    btJ b (fun x => F x + G x) = btJ b F + btJ b G := by
  unfold btJ
  rw [← intervalIntegral.integral_add]
  · refine intervalIntegral.integral_congr fun s _ => ?_
    exact intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)
  · exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (bt_cont2 b hF) 0 1).intervalIntegrable _ _
  · exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (bt_cont2 b hG) 0 1).intervalIntegrable _ _

lemma btJ_add' (b) {F G H : Plane → ℂ} (hF : Continuous F) (hG : Continuous G) (h : ∀ x, H x = F x + G x) :
    btJ b H = btJ b F + btJ b G := by
  rw [← btJ_add b hF hG]; congr 1; funext x; exact h x

lemma btJ_mul (b) (c : ℂ) (F : Plane → ℂ) : btJ b (fun x => c * F x) = c * btJ b F := by
  unfold btJ
  simp_rw [intervalIntegral.integral_const_mul]

lemma btJ_sum (b) {ι : Type*} (S : Finset ι) (F : ι → Plane → ℂ) (hF : ∀ i, Continuous (F i)) :
    btJ b (fun x => ∑ i ∈ S, F i x) = ∑ i ∈ S, btJ b (F i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [btJ]
  | insert a S ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [btJ_add b (hF a) (continuous_finsetSum _ fun i _ => hF i), ih]

lemma btJ_deriv {b} (hD : btD b ≠ 0) {F : Plane → ℂ} (hF : ContDiff ℝ 1 F) (hp : ∀ i x, F (x + b i) = F x) (w) :
    btJ b (fun x => fderiv ℝ F x w) = 0 := by
  have hd : ∀ x, HasFDerivAt F (fderiv ℝ F x) x := fun x => (hF.differentiable (by norm_num) x).hasFDerivAt
  have hc : Continuous (fderiv ℝ F) := hF.continuous_fderiv (by norm_num)
  have hcw : ∀ w, Continuous fun x => fderiv ℝ F x w := fun w => hc.clm_apply continuous_const
  have h1 : btJ b (fun x => fderiv ℝ F x (b 1)) = 0 := by
    unfold btJ
    have : ∀ s : ℝ, ∫ t in (0:ℝ)..1, fderiv ℝ F (s • b 0 + t • b 1) (b 1) = 0 := by
      intro s
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => F (s • b 0 + t • b 1))]
      · simp [hp]
      · intro t _
        have e : HasDerivAt (fun t : ℝ => s • b 0 + t • b 1) (b 1) t := by
          simpa using ((hasDerivAt_id t).smul_const (b 1)).const_add (s • b 0)
        exact (hd _).comp_hasDerivAt t e
      · exact ((hcw (b 1)).comp (by fun_prop)).intervalIntegrable _ _
    simp [this]
  have h0 : btJ b (fun x => fderiv ℝ F x (b 0)) = 0 := by
    unfold btJ
    rw [intervalIntegral_intervalIntegral_swap]
    · have : ∀ t : ℝ, ∫ s in (0:ℝ)..1, fderiv ℝ F (s • b 0 + t • b 1) (b 0) = 0 := by
        intro t
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s : ℝ => F (s • b 0 + t • b 1))]
        · simp only [one_smul, zero_smul, zero_add]
          rw [add_comm, hp, sub_self]
        · intro s _
          have e : HasDerivAt (fun s : ℝ => s • b 0 + t • b 1) (b 0) s := by
            simpa using ((hasDerivAt_id s).smul_const (b 0)).add_const (t • b 1)
          exact (hd _).comp_hasDerivAt s e
        · exact ((hcw (b 0)).comp (by fun_prop)).intervalIntegrable _ _
      simp [this]
    · exact ((bt_cont2 b (hcw (b 0))).continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
        (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)
  have hw : w = btL b (1, 0) w • b 0 + btL b (0, 1) w • b 1 := by
    ext i
    fin_cases i
    · simp [btL_apply, btx0, btx1]; field_simp; unfold btD; ring
    · simp [btL_apply, btx0, btx1]; field_simp; unfold btD; ring
  have hfun : (fun x => fderiv ℝ F x w) = fun x => ((btL b (1, 0) w : ℝ) : ℂ) * fderiv ℝ F x (b 0) + ((btL b (0, 1) w : ℝ) : ℂ) * fderiv ℝ F x (b 1) := by
    funext x
    conv_lhs => rw [hw]
    rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
  rw [hfun, btJ_add' b (F := fun x => ((btL b (1, 0) w : ℝ) : ℂ) * fderiv ℝ F x (b 0)) (G := fun x => ((btL b (0, 1) w : ℝ) : ℂ) * fderiv ℝ F x (b 1))
    (continuous_const.mul (hcw _)) (continuous_const.mul (hcw _)) (fun x => rfl), btJ_mul, btJ_mul, h0, h1]; simp

/-- Fourier coefficient -/
noncomputable def btcf (b : Fin 2 → Plane) (v : ℤ × ℤ) (f : Plane → ℂ) : ℂ := btJ b (fun x => f x * btchar b (-v) x)

lemma btcf_deriv {b} (hD : btD b ≠ 0) (v) {f : Plane → ℂ} (hf : ContDiff ℝ 1 f) (hp : ∀ i x, f (x + b i) = f x) (w) :
    btcf b v (fun x => fderiv ℝ f x w) = 2 * Real.pi * Complex.I * (btL b v w : ℂ) * btcf b v f := by
  have h := btJ_deriv hD (F := fun x => f x * btchar b (-v) x) (hf.mul (btchar_contDiff b (-v)))
    (fun i x => by simp only [hp, btchar_per hD]) w
  have e : (fun x => fderiv ℝ (fun x => f x * btchar b (-v) x) x w) =
      fun x => fderiv ℝ f x w * btchar b (-v) x + (-(2 * Real.pi * Complex.I * (btL b v w : ℂ))) * (f x * btchar b (-v) x) := by
    funext x
    rw [fderiv_fun_mul (hf.differentiable (by norm_num) x) (btchar_hasFDerivAt b (-v) x).differentiableAt]
    simp only [add_apply, smul_apply, smul_eq_mul, btchar_fderiv, btL_neg]
    push_cast; ring
  have hc : Continuous fun x => fderiv ℝ f x w := (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hch : Continuous (btchar b (-v)) := (btchar_contDiff b (-v) (n := 0)).continuous
  rw [e, btJ_add' b (F := fun x => fderiv ℝ f x w * btchar b (-v) x)
    (G := fun x => (-(2 * Real.pi * Complex.I * (btL b v w : ℂ))) * (f x * btchar b (-v) x))
    (hc.mul hch) (continuous_const.mul (hf.continuous.mul hch)) (fun x => rfl), btJ_mul] at h
  unfold btcf
  linear_combination h

lemma btcf_eig {b} (hD : btD b ≠ 0) (v) {lam : ℝ} {f : Plane → ℂ} (hf : f ∈ eigenspace b lam) :
    ((btlam b v : ℂ) - lam) * btcf b v f = 0 := by
  obtain ⟨hf1, hp, he⟩ := hf
  have hg : ∀ w, ContDiff ℝ 1 (fun y => fderiv ℝ f y w) := fun w =>
    (hf1.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hgp : ∀ w i x, fderiv ℝ f (x + b i) w = fderiv ℝ f x w := by
    intro w i x
    have : (fun y => f (y + b i)) = f := funext (hp i)
    conv_rhs => rw [← this]
    rw [fderiv_comp_add_right]
  have h1 : ∀ w, btcf b v (fun x => fderiv ℝ (fun y => fderiv ℝ f y w) x w) =
      2 * Real.pi * Complex.I * (btL b v w : ℂ) * (2 * Real.pi * Complex.I * (btL b v w : ℂ) * btcf b v f) := by
    intro w
    rw [btcf_deriv hD v (hg w) (hgp w) w, btcf_deriv hD v (hf1.of_le (by norm_num)) hp w]
  have hch : Continuous (btchar b (-v)) := (btchar_contDiff b (-v) (n := 0)).continuous
  have hcc : ∀ w, Continuous fun x => fderiv ℝ (fun y => fderiv ℝ f y w) x w := fun w =>
    ((hg w).continuous_fderiv (by norm_num)).clm_apply continuous_const
  have h2 : btcf b v (fun x => -((lam : ℂ) * f x)) = btcf b v (fun x => fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single 0 1)) x (EuclideanSpace.single 0 1)) +
      btcf b v (fun x => fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single 1 1)) x (EuclideanSpace.single 1 1)) := by
    unfold btcf
    refine btJ_add' b ((hcc _).mul hch) ((hcc _).mul hch) fun x => ?_
    show -((lam : ℂ) * f x) * _ = fderiv ℝ _ x _ * _ + fderiv ℝ _ x _ * _
    rw [← he x, neg_neg, bt_lap hf1, Fin.sum_univ_two]; ring
  have h3 : btcf b v (fun x => -((lam : ℂ) * f x)) = -(lam : ℂ) * btcf b v f := by
    unfold btcf
    rw [← btJ_mul]; congr 1; funext x; ring
  rw [h3, h1, h1] at h2
  simp only [btL_apply] at h2
  simp at h2
  have h4 : (btlam b v : ℂ) = 4 * Real.pi ^ 2 * ((btx0 b v : ℂ) ^ 2 + (btx1 b v : ℂ) ^ 2) := by
    unfold btlam; push_cast; ring
  rw [h4]
  linear_combination h2 + 4 * Real.pi ^ 2 * ((btx0 b v : ℂ) ^ 2 + (btx1 b v : ℂ) ^ 2) * btcf b v f * Complex.I_sq

lemma btcf_char_self (b v) : btcf b v (btchar b v) = 1 := by
  unfold btcf btJ
  simp [btchar_neg]

lemma btcf_char_ne {b} (hD : btD b ≠ 0) {u v} (huv : u ≠ v) : btcf b u (btchar b v) = 0 := by
  have h : ∀ w, ((btL b v w : ℂ) - btL b u w) * btcf b u (btchar b v) = 0 := by
    intro w
    have h1 := btcf_deriv hD u (btchar_contDiff b v) (btchar_per hD v) w
    have h2 : btcf b u (fun x => fderiv ℝ (btchar b v) x w) = 2 * Real.pi * Complex.I * (btL b v w : ℂ) * btcf b u (btchar b v) := by
      unfold btcf
      rw [← btJ_mul]; congr 1; funext x; show fderiv ℝ (btchar b v) x w * _ = _; rw [btchar_fderiv]; ring
    rw [h2] at h1
    have h3 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
    apply mul_left_cancel₀ h3
    linear_combination h1
  by_contra hne
  apply huv
  have a0 := (mul_eq_zero.1 (h (b 0))).resolve_right hne
  have a1 := (mul_eq_zero.1 (h (b 1))).resolve_right hne
  rw [btL_b0 hD, btL_b0 hD, sub_eq_zero] at a0
  rw [btL_b1 hD, btL_b1 hD, sub_eq_zero] at a1
  ext
  · exact_mod_cast a0.symm
  · exact_mod_cast a1.symm

lemma bt_fourier1 (h : ℝ → ℂ) (hc : Continuous h) (hp : Function.Periodic h 1)
    (h0 : ∀ n : ℤ, ∫ t in (0:ℝ)..1, h t * Complex.exp (-(2 * Real.pi * Complex.I * n * t)) = 0) (t : ℝ) : h t = 0 := by
  have : Fact ((0:ℝ) < 1) := ⟨one_pos⟩
  let φ : C(AddCircle (1:ℝ), ℂ) := ⟨hp.lift, continuous_coinduced_dom.2 hc⟩
  have hφ : ∀ t : ℝ, φ (t : AddCircle (1:ℝ)) = h t := fun t => hp.lift_coe t
  have hz : ∀ n, fourierCoeff φ n = 0 := by
    intro n
    rw [fourierCoeff_eq_intervalIntegral φ n 0]
    have := h0 n
    rw [zero_add]
    rw [show (∫ x in (0:ℝ)..1, (fourier (-n) (x : AddCircle (1:ℝ))) • φ x) = ∫ t in (0:ℝ)..1, h t * Complex.exp (-(2 * Real.pi * Complex.I * n * t)) from ?_, this, smul_zero]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [hφ, fourier_coe_apply, smul_eq_mul]
    rw [mul_comm]; congr 2; push_cast; ring
  have hz' : fourierCoeff φ = 0 := funext hz
  have hs := has_pointwise_sum_fourier_series_of_summable (f := φ) (by rw [hz']; exact summable_zero) (t : AddCircle (1:ℝ))
  simp only [hz, zero_smul] at hs
  rw [← hφ]
  exact hs.unique hasSum_zero

lemma bt_complete {b} (hD : btD b ≠ 0) {f : Plane → ℂ} (hf : Continuous f) (hp : ∀ i x, f (x + b i) = f x)
    (h0 : ∀ v, btcf b v f = 0) : f = 0 := by
  have hst : ∀ s t : ℝ, f (s • b 0 + t • b 1) = 0 := by
    intro s
    refine bt_fourier1 (fun t => f (s • b 0 + t • b 1)) (by fun_prop) (fun t => ?_) (fun n => ?_)
    · show f (s • b 0 + (t + 1) • b 1) = _
      rw [add_smul, one_smul, ← add_assoc, hp]
    · refine bt_fourier1 (fun s => ∫ t in (0:ℝ)..1, f (s • b 0 + t • b 1) * Complex.exp (-(2 * Real.pi * Complex.I * n * t))) ?_ ?_ ?_ s
      · exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by unfold Function.uncurry; fun_prop) 0 1
      · intro s
        refine intervalIntegral.integral_congr fun t _ => ?_
        show f ((s + 1) • b 0 + t • b 1) * _ = _
        rw [add_smul, one_smul, add_right_comm, hp]
      · intro m
        have := h0 (m, n)
        unfold btcf btJ at this
        rw [← this]
        refine intervalIntegral.integral_congr fun s _ => ?_
        show (∫ t in (0:ℝ)..1, _) * _ = _
        rw [← intervalIntegral.integral_mul_const]
        refine intervalIntegral.integral_congr fun t _ => ?_
        show f _ * _ * _ = f _ * _
        rw [mul_assoc, ← Complex.exp_add]
        unfold btchar
        rw [btL_pt hD]
        congr 2
        simp only [Prod.neg_mk]; push_cast; ring
  funext x
  have hw : x = btL b (1, 0) x • b 0 + btL b (0, 1) x • b 1 := by
    ext i
    fin_cases i
    · simp [btL_apply, btx0, btx1]; field_simp; unfold btD; ring
    · simp [btL_apply, btx0, btx1]; field_simp; unfold btD; ring
  rw [hw]; exact hst _ _

/-- the multiplicity of an eigenvalue is the number of dual lattice vectors on the circle -/
lemma bt_rank {b} (hD : btD b ≠ 0) (lam : ℝ) (hfin : {v | btlam b v = lam}.Finite) :
    Module.rank ℂ (eigenspace b lam) = Cardinal.mk {v : ℤ × ℤ // btlam b v = lam} := by
  classical
  have hch : ∀ v, Continuous (btchar b v) := fun v => (btchar_contDiff b v (n := 0)).continuous
  have hlin : ∀ (S : Finset (ℤ × ℤ)) (a : ℤ × ℤ → ℂ) (u), btcf b u (fun x => ∑ v ∈ S, a v * btchar b v x) = if u ∈ S then a u else 0 := by
    intro S a u
    have : btcf b u (fun x => ∑ v ∈ S, a v * btchar b v x) = ∑ v ∈ S, a v * btcf b u (btchar b v) := by
      unfold btcf
      simp_rw [Finset.sum_mul]
      rw [btJ_sum b S (fun v x => a v * btchar b v x * btchar b (-u) x) (fun v => (continuous_const.mul (hch v)).mul (hch _))]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← btJ_mul]; congr 1; funext x; ring
    rw [this]
    split_ifs with hu
    · rw [Finset.sum_eq_single_of_mem u hu, btcf_char_self, mul_one]
      intro v _ hv; rw [btcf_char_ne hD hv.symm, mul_zero]
    · refine Finset.sum_eq_zero fun v hv => ?_
      rw [btcf_char_ne hD (by rintro rfl; exact hu hv), mul_zero]
  have hli : LinearIndependent ℂ (btchar b) := by
    rw [linearIndependent_iff']
    intro S a h0 u hu
    have h1 := hlin S a u
    rw [if_pos hu] at h1
    rw [← h1]
    have h2 : (fun x => ∑ v ∈ S, a v * btchar b v x) = fun _ => (0 : ℂ) := by
      funext x
      have := congrFun h0 x
      simpa [Finset.sum_apply] using this
    rw [h2]; simp [btcf, btJ]
  have hli' : LinearIndependent ℂ (fun v : {v : ℤ × ℤ // btlam b v = lam} => btchar b v) :=
    hli.comp _ Subtype.val_injective
  have hspan : eigenspace b lam = Submodule.span ℂ (Set.range (fun v : {v : ℤ × ℤ // btlam b v = lam} => btchar b v)) := by
    apply le_antisymm
    · intro f hf
      set S := hfin.toFinset with hS
      have hg : f - (fun x => ∑ v ∈ S, btcf b v f * btchar b v x) = 0 := by
        refine bt_complete hD ?_ ?_ ?_
        · exact hf.1.continuous.sub (continuous_finsetSum _ fun v _ => continuous_const.mul (hch v))
        · intro i x
          simp only [Pi.sub_apply, hf.2.1, btchar_per hD]
        · intro u
          have h1 := hlin S (fun v => btcf b v f) u
          have h2 : btcf b u (f - fun x => ∑ v ∈ S, btcf b v f * btchar b v x) =
              btcf b u f + (-1) * btcf b u (fun x => ∑ v ∈ S, btcf b v f * btchar b v x) := by
            unfold btcf
            rw [← btJ_mul]
            refine btJ_add' b (hf.1.continuous.mul (hch _)) (continuous_const.mul ((continuous_finsetSum _ fun v _ => continuous_const.mul (hch v)).mul (hch _))) fun x => ?_
            simp only [Pi.sub_apply]; ring
          rw [h2, h1]
          split_ifs with hu
          · ring
          · have h3 := btcf_eig hD u hf
            have h4 : (btlam b u : ℂ) - lam ≠ 0 := by
              rw [sub_ne_zero]; intro h; apply hu; rw [hS, Set.Finite.mem_toFinset]; exact_mod_cast h
            rw [(mul_eq_zero.1 h3).resolve_left h4]; ring
      rw [sub_eq_zero.1 hg]
      have : (fun x => ∑ v ∈ S, btcf b v f * btchar b v x) = ∑ v ∈ S, btcf b v f • btchar b v := by
        funext x; simp [Finset.sum_apply]
      rw [this]
      refine Submodule.sum_mem _ fun v hv => Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨v, ?_⟩, rfl⟩)
      rw [hS, Set.Finite.mem_toFinset] at hv; exact hv
    · rw [Submodule.span_le]
      rintro _ ⟨⟨v, hv⟩, rfl⟩
      have := btchar_mem hD v
      rw [hv] at this; exact this
  rw [hspan, rank_span hli', Cardinal.mk_range_eq _ hli'.injective]

/-- the eigenvalues as a quadratic form in the dual lattice vector -/
lemma btlam_eq (b v) : btlam b v = 4 * Real.pi ^ 2 / btD b ^ 2 *
    (((v.1 : ℝ) * b 1 1 - v.2 * b 0 1) ^ 2 + ((v.2 : ℝ) * b 0 0 - v.1 * b 1 0) ^ 2) := by
  unfold btlam btx0 btx1
  rw [div_pow, div_pow]; ring

lemma btlam_nonneg (b v) : 0 ≤ btlam b v := by unfold btlam; positivity

noncomputable def btS (b : Fin 2 → Plane) : ℝ := b 0 0 ^ 2 + b 0 1 ^ 2 + b 1 0 ^ 2 + b 1 1 ^ 2

lemma btS_pos {b} (hD : btD b ≠ 0) : 0 < btS b := by
  unfold btS
  by_contra h
  apply hD
  have h1 : b 0 0 = 0 := by nlinarith [sq_nonneg (b 0 0), sq_nonneg (b 0 1), sq_nonneg (b 1 0), sq_nonneg (b 1 1)]
  have h2 : b 0 1 = 0 := by nlinarith [sq_nonneg (b 0 0), sq_nonneg (b 0 1), sq_nonneg (b 1 0), sq_nonneg (b 1 1)]
  unfold btD; rw [h1, h2]; ring

/-- lower bound -/
lemma btlam_lower {b} (hD : btD b ≠ 0) (v) : 4 * Real.pi ^ 2 / btS b * ((v.1 : ℝ) ^ 2 + (v.2 : ℝ) ^ 2) ≤ btlam b v := by
  have hS := btS_pos hD
  have e1 : (v.1 : ℝ) = btx0 b v * b 0 0 + btx1 b v * b 0 1 := by
    unfold btx0 btx1; field_simp; unfold btD; ring
  have e2 : (v.2 : ℝ) = btx0 b v * b 1 0 + btx1 b v * b 1 1 := by
    unfold btx0 btx1; field_simp; unfold btD; ring
  have h : (v.1 : ℝ) ^ 2 + (v.2 : ℝ) ^ 2 ≤ btS b * (btx0 b v ^ 2 + btx1 b v ^ 2) := by
    generalize btx0 b v = p at *
    generalize btx1 b v = q at *
    rw [e1, e2]; unfold btS
    nlinarith [sq_nonneg (p * b 0 1 - q * b 0 0), sq_nonneg (p * b 1 1 - q * b 1 0)]
  unfold btlam
  rw [div_mul_eq_mul_div, div_le_iff₀ hS]
  have := mul_le_mul_of_nonneg_left h (show 0 ≤ 4 * Real.pi ^ 2 by positivity)
  linarith

/-- upper bound -/
lemma btlam_upper {b} (v) : btlam b v ≤ 4 * Real.pi ^ 2 / btD b ^ 2 * (btS b * ((v.1 : ℝ) ^ 2 + (v.2 : ℝ) ^ 2)) := by
  rw [btlam_eq]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  unfold btS
  nlinarith [sq_nonneg ((v.1 : ℝ) * b 0 1 + v.2 * b 1 1), sq_nonneg ((v.1 : ℝ) * b 0 0 + v.2 * b 1 0)]

lemma bt_sublevel {b} (hD : btD b ≠ 0) (T : ℝ) : {v | btlam b v ≤ T}.Finite := by
  have hS := btS_pos hD
  obtain ⟨M, hM⟩ := exists_nat_ge (T / (4 * Real.pi ^ 2 / btS b))
  have hc : 0 < 4 * Real.pi ^ 2 / btS b := by positivity
  refine ((Set.finite_Icc (-(M:ℤ)) M).prod (Set.finite_Icc (-(M:ℤ)) M)).subset fun v hv => ?_
  have h1 := (btlam_lower hD v).trans hv
  rw [← le_div_iff₀' hc] at h1
  have h2 : (v.1 : ℝ) ^ 2 + (v.2 : ℝ) ^ 2 ≤ M := h1.trans hM
  have h3 : v.1 ^ 2 + v.2 ^ 2 ≤ (M : ℤ) := by exact_mod_cast h2
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith [sq_nonneg v.1, sq_nonneg v.2, Int.le_self_sq v.1, Int.le_self_sq v.2, Int.le_self_sq (-v.1), Int.le_self_sq (-v.2)]

/-- a function with finite sublevel sets on a countable infinite set can be enumerated increasingly -/
lemma bt_enum {V : Type} [Countable V] [Infinite V] (φ : V → ℝ) (hφ : ∀ T, {v | φ v ≤ T}.Finite) :
    ∃ e : ℕ ≃ V, Monotone (fun j => φ (e j)) := by
  classical
  obtain ⟨c, hc⟩ := exists_injective_nat V
  let F : V → ℝ ×ₗ ℕ := fun v => toLex (φ v, c v)
  have hF : Function.Injective F := fun u v h => hc (Prod.mk.inj (toLex.injective h)).2
  letI : LinearOrder V := LinearOrder.lift' F hF
  have hle : ∀ u v : V, u ≤ v → φ u ≤ φ v := by
    intro u v h
    have h' : F u ≤ F v := h
    rcases (Prod.Lex.toLex_le_toLex).1 h' with h | h
    · exact h.le
    · exact h.1.le
  have hIic : ∀ v : V, (Set.Iic v).Finite := fun v => (hφ (φ v)).subset fun u hu => hle u v hu
  letI : LocallyFiniteOrder V := LocallyFiniteOrder.ofFiniteIcc fun a b => (hIic b).subset Set.Icc_subset_Iic_self
  letI : SuccOrder V := LinearLocallyFiniteOrder.succOrder V
  letI : PredOrder V := LinearLocallyFiniteOrder.predOrder V
  have hmax : NoMaxOrder V := ⟨fun a => by
    obtain ⟨x, hx⟩ := (hIic a).infinite_compl.nonempty
    exact ⟨x, not_le.1 hx⟩⟩
  obtain ⟨v0⟩ := (inferInstance : Nonempty V)
  obtain ⟨m, hm, hm'⟩ := Set.exists_min_image (Set.Iic v0) id (hIic v0) ⟨v0, le_refl v0⟩
  have hbot : ∀ x, m ≤ x := by
    intro x
    rcases le_total x v0 with h | h
    · exact hm' x h
    · exact le_trans hm h
  letI : OrderBot V := { bot := m, bot_le := hbot }
  refine ⟨(orderIsoNatOfLinearSuccPredArch (ι := V)).symm.toEquiv, fun i j hij => ?_⟩
  exact hle _ _ ((orderIsoNatOfLinearSuccPredArch (ι := V)).symm.monotone hij)

/-- comparison of two increasing enumerations -/
lemma bt_compare {V : Type} (φ ψ : V → ℝ) (e e' : ℕ ≃ V) (he : Monotone (fun j => φ (e j)))
    (he' : Monotone (fun j => ψ (e' j))) (c : ℝ) (hc : 0 ≤ c) (h : ∀ v, φ v ≤ c * ψ v) (j : ℕ) :
    φ (e j) ≤ c * ψ (e' j) := by
  by_contra hcon
  push Not at hcon
  have h1 : ∀ i ∈ Finset.range (j + 1), e.symm (e' i) ∈ Finset.range j := by
    intro i hi
    rw [Finset.mem_range]
    by_contra h2
    push Not at h2
    have h3 : φ (e j) ≤ φ (e (e.symm (e' i))) := he h2
    rw [Equiv.apply_symm_apply] at h3
    have h4 : ψ (e' i) ≤ ψ (e' j) := he' (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
    have := h (e' i)
    have := mul_le_mul_of_nonneg_left h4 hc
    linarith
  have h2 := Finset.card_le_card_of_injOn (fun i => e.symm (e' i)) h1 (fun a _ b _ hab => e'.injective (e.symm.injective hab))
  simp at h2

/-- the spectrum is enumerated by dual lattice vectors -/
lemma bt_spectrum {b} (hD : btD b ≠ 0) (e : ℕ ≃ ℤ × ℤ) (he : Monotone (fun j => btlam b (e j))) :
    IsSpectrum b (fun j => btlam b (e j)) := by
  refine ⟨he, fun lam => ?_⟩
  rw [bt_rank hD lam ((bt_sublevel hD lam).subset fun v hv => le_of_eq hv)]
  exact Cardinal.mk_congr (e.subtypeEquiv fun j => Iff.rfl)

/-- closeness of eigenvalues, uniformly in the dual lattice vector -/
lemma bt_close {b₀} (hD : btD b₀ ≠ 0) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ b in 𝓝 b₀, btD b ≠ 0 ∧ ∀ v, |btlam b v - btlam b₀ v| ≤ δ * btlam b₀ v := by
  have hS := btS_pos hD
  have hc : ∀ i j, Continuous fun b : Fin 2 → Plane => b i j := fun i j => by fun_prop
  have hDc : Continuous btD := by unfold btD; fun_prop
  let A : (Fin 2 → Plane) → ℝ := fun b => 4 * Real.pi ^ 2 / btD b ^ 2 * (b 1 1 ^ 2 + b 1 0 ^ 2)
  let B : (Fin 2 → Plane) → ℝ := fun b => 4 * Real.pi ^ 2 / btD b ^ 2 * (b 1 1 * b 0 1 + b 0 0 * b 1 0)
  let C : (Fin 2 → Plane) → ℝ := fun b => 4 * Real.pi ^ 2 / btD b ^ 2 * (b 0 1 ^ 2 + b 0 0 ^ 2)
  have hform : ∀ b v, btlam b v = A b * (v.1 : ℝ) ^ 2 - 2 * B b * (v.1 * v.2) + C b * (v.2 : ℝ) ^ 2 := by
    intro b v; rw [btlam_eq]; simp only [A, B, C]; ring
  have hq : ContinuousAt (fun b => 4 * Real.pi ^ 2 / btD b ^ 2) b₀ :=
    continuousAt_const.div (hDc.pow 2).continuousAt (pow_ne_zero _ hD)
  have hA : ContinuousAt A b₀ := hq.mul (by fun_prop)
  have hB : ContinuousAt B b₀ := hq.mul (by fun_prop)
  have hC : ContinuousAt C b₀ := hq.mul (by fun_prop)
  set κ := 4 * Real.pi ^ 2 / btS b₀ with hκ
  have hκ0 : 0 < κ := by positivity
  have hτ : 0 < δ * κ / 2 := by positivity
  filter_upwards [hDc.continuousAt.eventually_ne hD, Metric.continuousAt_iff'.1 hA _ hτ, Metric.continuousAt_iff'.1 hB _ hτ,
    Metric.continuousAt_iff'.1 hC _ hτ] with b h1 h2 h3 h4
  refine ⟨h1, fun v => ?_⟩
  rw [Real.dist_eq] at h2 h3 h4
  have h5 := btlam_lower hD v
  rw [← hκ] at h5
  have h6 : |btlam b v - btlam b₀ v| ≤ δ * (κ * ((v.1 : ℝ) ^ 2 + (v.2 : ℝ) ^ 2)) := by
    rw [hform, hform]
    obtain ⟨a1, a2⟩ := abs_lt.1 h2
    obtain ⟨b1, b2⟩ := abs_lt.1 h3
    obtain ⟨c1, c2⟩ := abs_lt.1 h4
    generalize (v.1 : ℝ) = x at *
    generalize (v.2 : ℝ) = y at *
    have hx := sq_nonneg x
    have hy := sq_nonneg y
    have hxy1 := sq_nonneg (x + y)
    have hxy2 := sq_nonneg (x - y)
    have k1 : |A b - A b₀| * x ^ 2 ≤ δ * κ / 2 * x ^ 2 := mul_le_mul_of_nonneg_right h2.le hx
    have k2 : |C b - C b₀| * y ^ 2 ≤ δ * κ / 2 * y ^ 2 := mul_le_mul_of_nonneg_right h4.le hy
    have k3 : |B b - B b₀| * |2 * (x * y)| ≤ δ * κ / 2 * (x ^ 2 + y ^ 2) :=
      mul_le_mul h3.le (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _) hτ.le
    have e : A b * x ^ 2 - 2 * B b * (x * y) + C b * y ^ 2 - (A b₀ * x ^ 2 - 2 * B b₀ * (x * y) + C b₀ * y ^ 2) =
      ((A b - A b₀) * x ^ 2 + (C b - C b₀) * y ^ 2) - (B b - B b₀) * (2 * (x * y)) := by ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    refine (add_le_add_left (abs_add_le _ _) _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hx, abs_of_nonneg hy]
    linarith
  exact h6.trans (mul_le_mul_of_nonneg_left h5 hδ.le)

/-- continuity of the first `N + 1` levels -/
lemma bt_levels {b₀} (hD : btD b₀ ≠ 0) (e₀ : ℕ ≃ ℤ × ℤ) (he₀ : Monotone (fun j => btlam b₀ (e₀ j))) (N : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ b in 𝓝 b₀, btD b ≠ 0 ∧ ∀ e : ℕ ≃ ℤ × ℤ, Monotone (fun j => btlam b (e j)) → ∀ j ≤ N,
      |btlam b (e j) - btlam b₀ (e₀ j)| ≤ ε := by
  set Y := btlam b₀ (e₀ N) with hY
  have hY0 : 0 ≤ Y := btlam_nonneg _ _
  set δ := min 1 (ε / (2 * Y + 2)) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ2 : δ * (2 * Y + 2) ≤ ε := by
    have := min_le_right 1 (ε / (2 * Y + 2))
    rw [← hδ, le_div_iff₀ (by positivity)] at this; exact this
  filter_upwards [bt_close hD (δ / 2) (by positivity)] with b hb
  refine ⟨hb.1, fun e he j hj => ?_⟩
  have h1 : ∀ v, btlam b v ≤ (1 + δ) * btlam b₀ v := fun v => by
    have := (abs_le.1 (hb.2 v)).2
    have := mul_nonneg hδ0.le (btlam_nonneg b₀ v)
    linarith
  have h2 : ∀ v, btlam b₀ v ≤ (1 + δ) * btlam b v := fun v => by
    have h3 := (abs_le.1 (hb.2 v)).1
    have h4 := btlam_nonneg b₀ v
    have h5 : (1 - δ / 2) * btlam b₀ v ≤ btlam b v := by linarith
    have h6 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ 1 + δ by linarith)
    have h7 : 1 ≤ (1 + δ) * (1 - δ / 2) := by nlinarith
    have h8 := mul_le_mul_of_nonneg_right h7 h4
    linarith
  have k1 := bt_compare _ _ e e₀ he he₀ (1 + δ) (by linarith) h1 j
  have k2 := bt_compare _ _ e₀ e he₀ he (1 + δ) (by linarith) h2 j
  have k3 : btlam b₀ (e₀ j) ≤ Y := he₀ hj
  have k4 := btlam_nonneg b₀ (e₀ j)
  have k5 := btlam_nonneg b (e j)
  rw [abs_le]
  constructor
  · have : btlam b (e j) ≤ 2 * Y := by nlinarith
    have := mul_le_mul_of_nonneg_left this hδ0.le
    nlinarith
  · have := mul_le_mul_of_nonneg_left k3 hδ0.le
    nlinarith

/-- lattices commensurable with the square lattice -/
def btRat : Set (Fin 2 → Plane) := {b | btD b ≠ 0 ∧ ∃ c : ℝ, 0 < c ∧ ∀ v, ∃ k : ℕ, (∃ x y : ℕ, k = x ^ 2 + y ^ 2) ∧ btlam b v = c * k}

lemma btRat_dense : Dense btRat := by
  have hDc : Continuous btD := by unfold btD; fun_prop
  have h1 : IsOpen {b | btD b ≠ 0} := isOpen_ne_fun hDc continuous_const
  have h2 : Dense {b | btD b ≠ 0} := by
    intro b
    by_cases hb : btD b = 0
    swap
    · exact subset_closure hb
    let γ : ℝ → (Fin 2 → Plane) := fun t i => b i + t • EuclideanSpace.single i 1
    have hγc : Continuous γ := by
      refine continuous_pi fun i => ?_
      exact continuous_const.add (continuous_id.smul continuous_const)
    have hγ0 : γ 0 = b := by funext i; simp [γ]
    have hγD : ∀ t, btD (γ t) = t * (t + (b 0 0 + b 1 1)) := by
      intro t
      have : btD (γ t) = btD b + t * (t + (b 0 0 + b 1 1)) := by
        simp [γ, btD]; ring
      rw [this, hb, zero_add]
    have hlim : Tendsto γ (𝓝[≠] 0) (𝓝 b) := by
      have := (hγc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
      rwa [hγ0] at this
    refine mem_closure_of_tendsto hlim ?_
    have h5 : ∀ᶠ t : ℝ in 𝓝[≠] 0, t ≠ 0 := eventually_mem_nhdsWithin
    by_cases htr : b 0 0 + b 1 1 = 0
    · filter_upwards [h5] with t ht
      show btD (γ t) ≠ 0
      rw [hγD, htr, add_zero]; exact mul_ne_zero ht ht
    · have h6 : ∀ᶠ t : ℝ in 𝓝[≠] 0, t + (b 0 0 + b 1 1) ≠ 0 := by
        have hco : ContinuousAt (fun t : ℝ => t + (b 0 0 + b 1 1)) 0 := by fun_prop
        exact (hco.eventually_ne (by simpa using htr)).filter_mono nhdsWithin_le_nhds
      filter_upwards [h5, h6] with t ht ht'
      show btD (γ t) ≠ 0
      rw [hγD]; exact mul_ne_zero ht ht'
  let R : (Fin 2 → Fin 2 → ℚ) → (Fin 2 → Plane) := fun r i => WithLp.toLp 2 (fun j => (r i j : ℝ))
  have h3 : DenseRange R := by
    have a1 : DenseRange (fun r : Fin 2 → Fin 2 → ℚ => (fun i j => (r i j : ℝ) : Fin 2 → Fin 2 → ℝ)) :=
      DenseRange.piMap fun i => DenseRange.piMap fun j => Rat.denseRange_cast
    have a2 : Function.Surjective (fun (m : Fin 2 → Fin 2 → ℝ) => (fun i => WithLp.toLp 2 (m i) : Fin 2 → Plane)) :=
      fun b => ⟨fun i j => b i j, rfl⟩
    exact a2.denseRange.comp a1 (by fun_prop)
  refine (h2.inter_of_isOpen_left h3 h1).mono ?_
  rintro b ⟨hb, r, rfl⟩
  refine ⟨hb, ?_⟩
  have hb' : btD (R r) ≠ 0 := hb
  set q : ℤ := (r 0 0).den * (r 0 1).den * (r 1 0).den * (r 1 1).den with hq
  have hden : ∀ i j, ((r i j).den : ℝ) ≠ 0 := fun i j => by exact_mod_cast (r i j).den_nz
  have hq0 : (q : ℝ) ≠ 0 := by
    rw [hq]; push_cast
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hden _ _) (hden _ _)) (hden _ _)) (hden _ _)
  have hdvd : ∀ i j, ((r i j).den : ℤ) ∣ q := by
    simp only [Fin.forall_fin_two]
    refine ⟨⟨⟨((r 0 1).den * (r 1 0).den * (r 1 1).den : ℤ), by rw [hq]; ring⟩, ⟨((r 0 0).den * (r 1 0).den * (r 1 1).den : ℤ), by rw [hq]; ring⟩⟩,
      ⟨⟨((r 0 0).den * (r 0 1).den * (r 1 1).den : ℤ), by rw [hq]; ring⟩, ⟨((r 0 0).den * (r 0 1).den * (r 1 0).den : ℤ), by rw [hq]; ring⟩⟩⟩
  have hint : ∀ i j, ∃ n : ℤ, (n : ℝ) = q * r i j := by
    intro i j
    have e : ((r i j : ℚ) : ℝ) = (r i j).num / (r i j).den := by exact_mod_cast (Rat.num_div_den (r i j)).symm
    have e' : ((r i j).den : ℤ) ∣ q := hdvd i j
    obtain ⟨k, hk⟩ := e'
    refine ⟨k * (r i j).num, ?_⟩
    rw [e, hk]; push_cast; field_simp [hden i j]
  choose n hn using hint
  refine ⟨4 * Real.pi ^ 2 / (btD (R r) ^ 2 * q ^ 2), by positivity, fun v => ?_⟩
  refine ⟨(v.1 * n 1 1 - v.2 * n 0 1).natAbs ^ 2 + (v.2 * n 0 0 - v.1 * n 1 0).natAbs ^ 2, ⟨_, _, rfl⟩, ?_⟩
  rw [btlam_eq]
  have e1 : ∀ i j, R r i j = (r i j : ℝ) := fun i j => rfl
  push_cast
  rw [Nat.cast_natAbs, Nat.cast_natAbs]
  push_cast
  rw [sq_abs, sq_abs, hn, hn, hn, hn, e1, e1, e1, e1]
  field_simp

open Classical in
/-- for these lattices most consecutive spacings vanish -/
lemma bt_rat_gaps {b} (hb : b ∈ btRat) (e : ℕ ≃ ℤ × ℤ) (he : Monotone (fun j => btlam b (e j))) (η : ℝ) (hη : 0 < η) (K : ℕ) :
    ∃ N ≥ K, (((Finset.range N).filter (fun j => btlam b (e (j + 1)) ≠ btlam b (e j))).card : ℝ) ≤ η * N := by
  obtain ⟨hD, c, hc, hk⟩ := hb
  have hS := btS_pos hD
  choose k hk1 hk2 using hk
  set C := 4 * Real.pi ^ 2 / btD b ^ 2 * (btS b * 2) with hC
  have hC0 : 0 < C := by positivity
  set ρ := C / c with hρ
  have hρ0 : 0 < ρ := by positivity
  obtain ⟨X0, hX0⟩ := bt_landau (η / (ρ + 2)) (by positivity)
  set M := X0 + K + 1 + ⌈X0 / ρ⌉₊ with hM
  have hM1 : 1 ≤ M := by omega
  have hMM : M ≤ M ^ 2 := by nlinarith
  refine ⟨M ^ 2, by omega, ?_⟩
  have hlev : ∀ j < M ^ 2, btlam b (e j) ≤ C * M ^ 2 := by
    intro j hj
    by_contra hcon
    push Not at hcon
    have h1 : ∀ p ∈ Finset.range M ×ˢ Finset.range M, e.symm ((p.1 : ℤ), (p.2 : ℤ)) ∈ Finset.range j := by
      intro p hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.1 hp
      rw [Finset.mem_range] at hp1 hp2 ⊢
      by_contra h2
      push Not at h2
      have h3 : btlam b (e j) ≤ btlam b (e (e.symm ((p.1 : ℤ), (p.2 : ℤ)))) := he h2
      rw [Equiv.apply_symm_apply] at h3
      have h4 := btlam_upper (b := b) ((p.1 : ℤ), (p.2 : ℤ))
      have h5 : btS b * ((((p.1 : ℤ) : ℝ)) ^ 2 + (((p.2 : ℤ) : ℝ)) ^ 2) ≤ btS b * (2 * M ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ hS.le
        have a1 : ((p.1 : ℤ) : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 := by push_cast; exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hp1.le) 2
        have a2 : ((p.2 : ℤ) : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 := by push_cast; exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hp2.le) 2
        linarith
      have h6 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ 4 * Real.pi ^ 2 / btD b ^ 2 by positivity)
      have h7 : 4 * Real.pi ^ 2 / btD b ^ 2 * (btS b * (2 * (M:ℝ) ^ 2)) = C * M ^ 2 := by rw [hC]; ring
      rw [h7] at h6
      exact absurd (h3.trans (h4.trans h6)) (not_le.2 hcon)
    have h2 := Finset.card_le_card_of_injOn (fun p : ℕ × ℕ => e.symm ((p.1 : ℤ), (p.2 : ℤ))) h1 (by
      intro p _ p' _ hpp
      have := e.symm.injective hpp
      simp only [Prod.mk.injEq, Nat.cast_inj] at this
      exact Prod.ext this.1 this.2)
    rw [Finset.card_product, Finset.card_range, Finset.card_range] at h2
    nlinarith
  set X := ⌊ρ * (M:ℝ) ^ 2⌋₊ + 1 with hX
  have hM1' : (1:ℝ) ≤ (M:ℝ) ^ 2 := by exact_mod_cast hM1.trans hMM
  have hXX0 : X ≥ X0 := by
    have h1 : (X0 : ℝ) ≤ ρ * M ^ 2 := by
      have a1 : (X0 : ℝ) / ρ ≤ M := (Nat.le_ceil _).trans (by rw [hM]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) X0, Nat.cast_nonneg (α := ℝ) K])
      have a2 : (M : ℝ) ≤ M ^ 2 := by exact_mod_cast hMM
      rw [div_le_iff₀' hρ0] at a1
      exact a1.trans (mul_le_mul_of_nonneg_left a2 hρ0.le)
    have := Nat.le_floor h1
    omega
  have hXle : (X : ℝ) ≤ (ρ + 1) * M ^ 2 := by
    have := Nat.floor_le (show 0 ≤ ρ * (M:ℝ) ^ 2 by positivity)
    rw [hX]; push_cast; nlinarith
  have hcard : ((Finset.range (M ^ 2)).filter (fun j => btlam b (e (j + 1)) ≠ btlam b (e j))).card ≤
      ((Finset.range X).filter (fun n => ∃ x y : ℕ, n = x ^ 2 + y ^ 2)).card := by
    refine Finset.card_le_card_of_injOn (fun j => k (e j)) ?_ ?_
    · intro j hj
      obtain ⟨hj1, hj2⟩ := Finset.mem_filter.1 hj
      refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_range.2 ?_, hk1 _⟩)
      have h1 := hlev j (Finset.mem_range.1 hj1)
      rw [hk2] at h1
      have h2 : (k (e j) : ℝ) ≤ ρ * M ^ 2 := by
        rw [hρ, div_mul_eq_mul_div, le_div_iff₀' hc]; exact h1
      exact Nat.lt_succ_of_le (Nat.le_floor h2)
    · have key : ∀ i j, btlam b (e (i + 1)) ≠ btlam b (e i) → i < j → k (e i) ≠ k (e j) := by
        intro i j hi hij h
        have h1 : btlam b (e i) = btlam b (e j) := by rw [hk2, hk2, h]
        have h2 : btlam b (e i) ≤ btlam b (e (i + 1)) := he (Nat.le_succ i)
        have h3 : btlam b (e (i + 1)) ≤ btlam b (e j) := he hij
        exact hi (le_antisymm (h3.trans h1.ge) h2)
      intro i hi j hj h
      have hi' := (Finset.mem_filter.1 hi).2
      have hj' := (Finset.mem_filter.1 hj).2
      rcases lt_trichotomy i j with h1 | h1 | h1
      · exact absurd h (key i j hi' h1)
      · exact h1
      · exact absurd h.symm (key j i hj' h1)
  calc _ ≤ (((Finset.range X).filter (fun n => ∃ x y : ℕ, n = x ^ 2 + y ^ 2)).card : ℝ) := by exact_mod_cast hcard
    _ ≤ η / (ρ + 2) * X := hX0 X hXX0
    _ ≤ η / (ρ + 2) * ((ρ + 2) * M ^ 2) := by
        refine mul_le_mul_of_nonneg_left (hXle.trans ?_) (by positivity)
        nlinarith
    _ = η * ((M ^ 2 : ℕ) : ℝ) := by push_cast; field_simp

open Classical in
/-- few large gaps force many close pairs -/
lemma bt_pairs (x : ℕ → ℝ) (hx : Monotone x) (N : ℕ) (ε : ℝ) (hε : 0 ≤ ε) (B : ℕ)
    (hB : ((Finset.range N).filter (fun j => ε < x (j + 1) - x j)).card ≤ B) (K : ℕ) :
    K * N ≤ ((Finset.range N ×ˢ Finset.range N).filter (fun p => p.1 ≠ p.2 ∧ |x p.1 - x p.2| ≤ K * ε)).card + K * (K * (B + 1)) := by
  let R : ℕ → Finset ℕ := fun i => (Finset.range N).filter (fun j => j + i < N ∧ x (j + i) - x j ≤ i * ε)
  have hR : ∀ i, N ≤ (R i).card + i * (B + 1) := by
    intro i
    induction i with
    | zero =>
      have : R 0 = Finset.range N := by
        refine Finset.filter_true_of_mem fun j hj => ⟨by simpa using hj, by simp⟩
      rw [this, Finset.card_range]; omega
    | succ i ih =>
      have h1 : (R i \ R (i + 1)).card ≤ B + 1 := by
        have h2 : (R i \ R (i + 1)).card ≤ (insert (N - 1) ((Finset.range N).filter (fun j => ε < x (j + 1) - x j))).card := by
          refine Finset.card_le_card_of_injOn (fun j => j + i) ?_ (fun a _ b _ h => Nat.add_right_cancel h)
          intro j hj
          obtain ⟨hj1, hj2⟩ := Finset.mem_sdiff.1 hj
          obtain ⟨hj3, hj4, hj5⟩ := Finset.mem_filter.1 hj1
          refine Finset.mem_coe.2 (Finset.mem_insert.2 ?_)
          by_cases hlast : j + i = N - 1
          · exact Or.inl hlast
          · refine Or.inr (Finset.mem_filter.2 ⟨Finset.mem_range.2 hj4, ?_⟩)
            by_contra hcon
            push Not at hcon
            apply hj2
            refine Finset.mem_filter.2 ⟨hj3, by omega, ?_⟩
            rw [← add_assoc]; push_cast; linarith
        refine h2.trans ((Finset.card_insert_le _ _).trans (by omega))
      have h3 := Finset.card_le_card_sdiff_add_card (s := R i) (t := R (i + 1))
      have h4 : (i + 1) * (B + 1) = i * (B + 1) + (B + 1) := by ring
      omega
  have h1 : ((Finset.Icc 1 K).sigma R).card ≤ ((Finset.range N ×ˢ Finset.range N).filter (fun p => p.1 ≠ p.2 ∧ |x p.1 - x p.2| ≤ K * ε)).card := by
    refine Finset.card_le_card_of_injOn (fun p => (p.2, p.2 + p.1)) ?_ ?_
    · rintro ⟨i, j⟩ hp
      obtain ⟨hi, hj⟩ := Finset.mem_sigma.1 hp
      obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.1 hi
      obtain ⟨hj1, hj2, hj3⟩ := Finset.mem_filter.1 hj
      simp only at hi1 hi2 hj1 hj2 hj3
      refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hj1, Finset.mem_range.2 hj2⟩, ?_, ?_⟩)
      · show j ≠ j + i; omega
      · show |x j - x (j + i)| ≤ K * ε
        have h5 := hx (Nat.le_add_right j i)
        rw [abs_sub_comm, abs_of_nonneg (by linarith)]
        have h6 : (i : ℝ) * ε ≤ K * ε := mul_le_mul_of_nonneg_right (by exact_mod_cast hi2) hε
        linarith
    · rintro ⟨i, j⟩ _ ⟨i', j'⟩ _ h
      have h1 : j = j' := (Prod.mk.inj h).1
      have h2 : j + i = j' + i' := (Prod.mk.inj h).2
      subst h1
      have : i = i' := by omega
      subst this; rfl
  rw [Finset.card_sigma] at h1
  have h2 : ∑ i ∈ Finset.Icc 1 K, N ≤ ∑ i ∈ Finset.Icc 1 K, ((R i).card + K * (B + 1)) :=
    Finset.sum_le_sum fun i hi => (hR i).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Finset.mem_Icc.1 hi).2) _)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, Nat.card_Icc] at h2
  simp only [Nat.add_sub_cancel, smul_eq_mul] at h2
  omega

open Classical in
def btU (k : ℕ) : Set (Fin 2 → Plane) := {b | btD b ≠ 0 ∧ ∀ e : ℕ ≃ ℤ × ℤ, Monotone (fun j => btlam b (e j)) →
  ∃ N, k + 1 ≤ N ∧ (((Finset.range N).filter (fun j => 1 / ((k : ℝ) + 1) < btlam b (e (j + 1)) - btlam b (e j))).card : ℝ) ≤ 1 / ((k : ℝ) + 1) * N}

lemma btRat_sub (k : ℕ) : btRat ⊆ interior (btU k) := by
  classical
  intro b₀ hb₀
  rw [mem_interior_iff_mem_nhds]
  obtain ⟨e₀, he₀⟩ := bt_enum (btlam b₀) (bt_sublevel hb₀.1)
  have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
  obtain ⟨N, hN1, hN2⟩ := bt_rat_gaps hb₀ e₀ he₀ _ hk (k + 1)
  have h1 := bt_levels hb₀.1 e₀ he₀ N (1 / ((k : ℝ) + 1) / 2) (by positivity)
  filter_upwards [h1] with b hb
  refine ⟨hb.1, fun e he => ⟨N, hN1, le_trans ?_ hN2⟩⟩
  refine Nat.cast_le.2 (Finset.card_le_card fun j hj => ?_)
  obtain ⟨hj1, hj2⟩ := Finset.mem_filter.1 hj
  refine Finset.mem_filter.2 ⟨hj1, fun heq => ?_⟩
  have hjN := Finset.mem_range.1 hj1
  have a1 := abs_le.1 (hb.2 e he j hjN.le)
  have a2 := abs_le.1 (hb.2 e he (j + 1) hjN)
  rw [heq] at a2
  linarith [a1.1, a2.2]

lemma bt_linInd {b : Fin 2 → Plane} (hD : btD b ≠ 0) : LinearIndependent ℝ b := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_two] at hg
  have h0 : g 0 * b 0 0 + g 1 * b 1 0 = 0 := by simpa using congrArg (fun x : Plane => x 0) hg
  have h1 : g 0 * b 0 1 + g 1 * b 1 1 = 0 := by simpa using congrArg (fun x : Plane => x 1) hg
  have a0 : g 0 * btD b = 0 := by unfold btD; linear_combination b 1 1 * h0 - b 1 0 * h1
  have a1 : g 1 * btD b = 0 := by unfold btD; linear_combination b 0 0 * h1 - b 0 1 * h0
  rw [Fin.forall_fin_two]
  exact ⟨(mul_eq_zero.1 a0).resolve_right hD, (mul_eq_zero.1 a1).resolve_right hD⟩

/-- the increasing enumeration of the spectrum is unique -/
lemma bt_unique {b : Fin 2 → Plane} {x y : ℕ → ℝ} (hx : IsSpectrum b x) (hy : IsSpectrum b y) : x = y := by
  have h : ∀ c : ℝ, Nonempty ({j : ℕ // y j = c} ≃ {j : ℕ // x j = c}) := fun c =>
    Cardinal.eq.1 ((hy.2 c).trans (hx.2 c).symm)
  let σ : ℕ ≃ ℕ := Equiv.ofFiberEquiv fun c => (h c).some
  have hσ : ∀ j, x (σ j) = y j := fun j => Equiv.ofFiberEquiv_map _ j
  have hmy : Monotone (fun j => x (σ j)) := by
    have : (fun j => x (σ j)) = y := funext hσ
    rw [this]; exact hy.1
  funext j
  apply le_antisymm
  · have := bt_compare x x (Equiv.refl ℕ) σ hx.1 hmy 1 zero_le_one (fun v => by rw [one_mul]) j
    rwa [one_mul, hσ] at this
  · have := bt_compare x x σ (Equiv.refl ℕ) hmy hx.1 1 zero_le_one (fun v => by rw [one_mul]) j
    rwa [one_mul, hσ] at this

theorem OMA.solution : type_of% @OMA.S_wp_berry_tabor_conjecture_in_quantum_chaos_c2.main := by
  classical
  have hres : ∀ᶠ b : Fin 2 → Plane in residual (Fin 2 → Plane), ∀ k : ℕ, b ∈ interior (btU k) := by
    rw [eventually_countable_forall]
    intro k
    exact residual_of_dense_open isOpen_interior (btRat_dense.mono (btRat_sub k))
  filter_upwards [hres] with b hb
  have hb' : ∀ k, b ∈ btU k := fun k => interior_subset (hb k)
  have hD : btD b ≠ 0 := (hb' 0).1
  obtain ⟨e, he⟩ := bt_enum (btlam b) (bt_sublevel hD)
  choose N hN1 hN2 using fun k => (hb' k).2 e he
  set ev : ℕ → ℝ := fun j => btlam b (e j) with hev
  set κ := area b / (4 * Real.pi) with hκ
  have hκ0 : 0 < κ := by
    have : 0 < area b := abs_pos.2 hD
    positivity
  have hNt : Tendsto N atTop atTop := tendsto_atTop_mono (fun k => (Nat.le_succ k).trans (hN1 k)) tendsto_id
  have hNpos : ∀ k, (0 : ℝ) < N k := fun k => by
    have := hN1 k
    exact_mod_cast (by omega : 0 < N k)
  have hev0 : ∀ c : ℝ, ∀ᶠ k : ℕ in atTop, c ≤ (k : ℝ) + 1 := fun c => by
    filter_upwards [eventually_ge_atTop ⌈c⌉₊] with k hk
    have := Nat.ceil_le.1 hk
    linarith
  have hS1 : ∀ s : ℝ, 0 < s → Tendsto (fun k => spacingCDF b ev (N k) s) atTop (𝓝 1) := by
    intro s hs
    have hlow : Tendsto (fun k : ℕ => 1 - 1 / ((k : ℝ) + 1)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [hev0 (κ / s)] with k hk
      unfold spacingCDF
      rw [le_div_iff₀ (hNpos k)]
      have hc := Finset.card_filter_add_card_filter_not (s := Finset.range (N k)) (fun j => 1 / ((k : ℝ) + 1) < ev (j + 1) - ev j)
      rw [Finset.card_range] at hc
      have hc' : ((Finset.range (N k)).filter (fun j => ¬ 1 / ((k : ℝ) + 1) < ev (j + 1) - ev j)).card ≤
          ((Finset.range (N k)).filter (fun j => level b ev (j + 1) - level b ev j ≤ s)).card := by
        refine Finset.card_le_card fun j hj => ?_
        obtain ⟨hj1, hj2⟩ := Finset.mem_filter.1 hj
        refine Finset.mem_filter.2 ⟨hj1, ?_⟩
        rw [not_lt] at hj2
        unfold level
        rw [← hκ, ← mul_sub]
        have h1 := mul_le_mul_of_nonneg_left hj2 hκ0.le
        refine h1.trans ?_
        rw [div_le_iff₀ hs] at hk
        rw [mul_one_div, div_le_iff₀ (by positivity)]
        linarith
      have h2 := hN2 k
      have hcR : (((Finset.range (N k)).filter (fun j => 1 / ((k : ℝ) + 1) < ev (j + 1) - ev j)).card : ℝ) +
          ((Finset.range (N k)).filter (fun j => ¬ 1 / ((k : ℝ) + 1) < ev (j + 1) - ev j)).card = N k := by exact_mod_cast hc
      have hcR' := (Nat.cast_le (α := ℝ)).2 hc'
      have h3 : (((Finset.range (N k)).filter (fun j => 1 / ((k : ℝ) + 1) < ev (j + 1) - ev j)).card : ℝ) ≤ 1 / ((k : ℝ) + 1) * N k := by
        convert h2
      calc (1 - 1 / ((k : ℝ) + 1)) * N k ≤ _ := by linarith
        _ ≤ _ := hcR'
        _ ≤ _ := le_of_eq (by congr)
    · refine Eventually.of_forall fun k => ?_
      unfold spacingCDF
      rw [div_le_one (hNpos k)]
      have := Finset.card_filter_le (Finset.range (N k)) (fun j => level b ev (j + 1) - level b ev j ≤ s)
      rw [Finset.card_range] at this
      exact_mod_cast this
  have hP : ∀ s : ℝ, 0 < s → Tendsto (fun k => pairCorrelation b ev (N k) s) atTop atTop := by
    intro s hs
    rw [tendsto_atTop]
    intro A
    set K : ℕ := ⌈2 * A⌉₊ with hK
    have hKA : 2 * A ≤ K := Nat.le_ceil _
    filter_upwards [hev0 (κ * K / s), hev0 (4 * K)] with k hk1 hk2
    have hk0 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hp := bt_pairs ev he (N k) (1 / ((k : ℝ) + 1)) (by positivity) _ le_rfl K
    have h3 : (((Finset.range (N k)).filter (fun j => 1 / ((k : ℝ) + 1) < ev (j + 1) - ev j)).card : ℝ) ≤ 1 / ((k : ℝ) + 1) * N k := by
      convert hN2 k
    have hsub : ((Finset.range (N k) ×ˢ Finset.range (N k)).filter (fun p => p.1 ≠ p.2 ∧ |ev p.1 - ev p.2| ≤ K * (1 / ((k : ℝ) + 1)))).card ≤
        ((Finset.range (N k) ×ˢ Finset.range (N k)).filter (fun p => p.1 ≠ p.2 ∧ |level b ev p.1 - level b ev p.2| ≤ s)).card := by
      refine Finset.card_le_card fun p hp => ?_
      obtain ⟨hp1, hp2, hp3⟩ := Finset.mem_filter.1 hp
      refine Finset.mem_filter.2 ⟨hp1, hp2, ?_⟩
      unfold level
      rw [← hκ, ← mul_sub, abs_mul, abs_of_pos hκ0]
      refine (mul_le_mul_of_nonneg_left hp3 hκ0.le).trans ?_
      rw [div_le_iff₀ hs] at hk1
      rw [← mul_assoc, mul_one_div, div_le_iff₀ hk0]
      linarith
    have hpR := (Nat.cast_le (α := ℝ)).2 (hp.trans (Nat.add_le_add_right hsub _))
    push_cast at hpR
    have hgoal : A * N k ≤ (((Finset.range (N k) ×ˢ Finset.range (N k)).filter (fun p => p.1 ≠ p.2 ∧ |level b ev p.1 - level b ev p.2| ≤ s)).card : ℝ) := by
      set Bd := (((Finset.range (N k)).filter (fun j => 1 / ((k : ℝ) + 1) < ev (j + 1) - ev j)).card : ℝ) with hBd
      have hNk : (k : ℝ) + 1 ≤ N k := by exact_mod_cast hN1 k
      have b1 : Bd + 1 ≤ 2 * N k / ((k : ℝ) + 1) := by
        rw [le_div_iff₀ hk0]
        have : Bd * ((k : ℝ) + 1) ≤ N k := by
          have := mul_le_mul_of_nonneg_right h3 hk0.le
          rwa [one_div, mul_comm _ (N k : ℝ), mul_assoc, inv_mul_cancel₀ hk0.ne', mul_one] at this
        linarith
      have b2 : (K : ℝ) * (Bd + 1) ≤ N k / 2 := by
        have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
        refine (mul_le_mul_of_nonneg_left b1 hK0).trans ?_
        rw [← mul_div_assoc, div_le_iff₀ hk0]
        nlinarith [hNpos k]
      have b3 := mul_le_mul_of_nonneg_left b2 (Nat.cast_nonneg (α := ℝ) K)
      have b4 := mul_le_mul_of_nonneg_right hKA (hNpos k).le
      linarith
    unfold pairCorrelation
    rw [le_div_iff₀ (hNpos k)]
    convert hgoal
  have hspec : IsSpectrum b ev := bt_spectrum hD e he
  refine ⟨bt_linInd hD, ⟨ev, hspec⟩, fun ev' hev' => ?_⟩
  obtain rfl : ev' = ev := bt_unique hev' hspec
  refine ⟨⟨N, hNt, hS1, hP⟩, ?_, ?_⟩
  · intro s hs h
    have h1 := tendsto_nhds_unique (h.comp hNt) (hS1 s hs)
    have := Real.exp_pos (-s)
    linarith
  · rintro s hs ⟨L, h⟩
    exact not_tendsto_nhds_of_tendsto_atTop (hP s hs) L (h.comp hNt)

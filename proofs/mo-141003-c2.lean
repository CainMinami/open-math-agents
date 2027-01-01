import OMAStatements.S_mo_141003_c2
import Mathlib

namespace MO141003

open OMA.S_mo_141003_c2 Finset ArithmeticFunction

lemma coprime_iff (d : ℕ) [NeZero d] (a b : ZMod d) :
    IsCoprime a b ↔ Nat.gcd (Nat.gcd a.val b.val) d = 1 := by
  constructor
  · rintro ⟨u, w, h⟩
    by_contra hne
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
    have : Fact p.Prime := ⟨hp⟩
    have h1 : p ∣ d := hpd.trans (Nat.gcd_dvd_right _ _)
    have h2 : p ∣ Nat.gcd a.val b.val := hpd.trans (Nat.gcd_dvd_left _ _)
    have key : ∀ c : ZMod d, p ∣ c.val → ZMod.castHom h1 (ZMod p) c = 0 := by
      intro c hc
      rw [← ZMod.natCast_zmod_val c, map_natCast]
      exact (ZMod.natCast_eq_zero_iff _ _).2 hc
    have h3 := congrArg (ZMod.castHom h1 (ZMod p)) h
    rw [map_add, map_mul, map_mul, key a (h2.trans (Nat.gcd_dvd_left _ _)),
      key b (h2.trans (Nat.gcd_dvd_right _ _)), mul_zero, mul_zero, add_zero, map_one] at h3
    exact zero_ne_one h3
  · intro h
    have hu : IsUnit ((Nat.gcd a.val b.val : ℕ) : ZMod d) := (ZMod.isUnit_iff_coprime _ _).2 h
    obtain ⟨r, hr⟩ := hu.exists_left_inv
    have hb := congrArg (Int.cast : ℤ → ZMod d) (Nat.gcd_eq_gcd_ab a.val b.val)
    push_cast at hb
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hb
    refine ⟨r * (Nat.gcdA a.val b.val : ZMod d), r * (Nat.gcdB a.val b.val : ZMod d), ?_⟩
    linear_combination hr - r * hb

open scoped Classical in
lemma P_eq (d : ℕ) (hd : 0 < d) :
    P d = ((range d ×ˢ range d).filter fun v => Nat.gcd (Nat.gcd v.1 v.2) d = 1).card := by
  have : NeZero d := ⟨hd.ne'⟩
  rw [P, Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine card_bij (fun v _ => (v.1.val, v.2.val)) ?_ ?_ ?_
  · intro v hv
    simp only [mem_filter, mem_univ, true_and, mem_product, mem_range] at hv ⊢
    exact ⟨⟨ZMod.val_lt _, ZMod.val_lt _⟩, (coprime_iff d _ _).1 hv⟩
  · intro v _ w _ h
    rw [Prod.mk.injEq] at h
    exact Prod.ext (ZMod.val_injective d h.1) (ZMod.val_injective d h.2)
  · intro v hv
    simp only [mem_filter, mem_product, mem_range] at hv
    refine ⟨((v.1 : ZMod d), (v.2 : ZMod d)), ?_, ?_⟩
    · simp only [mem_filter, mem_univ, true_and]
      rw [coprime_iff, ZMod.val_natCast_of_lt hv.1.1, ZMod.val_natCast_of_lt hv.1.2]
      exact hv.2
    · simp only [ZMod.val_natCast_of_lt hv.1.1, ZMod.val_natCast_of_lt hv.1.2]

lemma card_mult (d r : ℕ) (hr : r ∣ d) (hd : 0 < d) :
    ((range d).filter (r ∣ ·)).card = d / r := by
  have hr0 : 0 < r := Nat.pos_of_dvd_of_pos hr hd
  have h1 : (range d).filter (r ∣ ·) = (range (d / r)).image (r * ·) := by
    ext a
    simp only [mem_filter, mem_range, mem_image]
    constructor
    · rintro ⟨h, k, rfl⟩
      exact ⟨k, (Nat.lt_div_iff_mul_lt' hr k).2 h, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨(Nat.lt_div_iff_mul_lt' hr k).1 hk, dvd_mul_right _ _⟩
  rw [h1, card_image_of_injective _ fun x y h => Nat.eq_of_mul_eq_mul_left hr0 h, card_range]

lemma sum_moebius (n : ℕ) : ∑ r ∈ n.divisors, moebius r = if n = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℤ => f n) moebius_mul_coe_zeta
  simp only [coe_mul_zeta_apply, one_apply] at h
  exact h

/-- Primitive vectors counted by Moebius inversion over the common divisor. -/
lemma P_moebius (d : ℕ) (hd : 0 < d) :
    (P d : ℤ) = ∑ r ∈ d.divisors, moebius r * ((d / r : ℕ) : ℤ) ^ 2 := by
  rw [P_eq d hd, card_filter, Nat.cast_sum]
  have h1 : ∀ v ∈ range d ×ˢ range d, ((if Nat.gcd (Nat.gcd v.1 v.2) d = 1 then 1 else 0 : ℕ) : ℤ) =
      ∑ r ∈ d.divisors, if r ∣ v.1 ∧ r ∣ v.2 then moebius r else 0 := by
    intro v _
    rw [← sum_filter]
    have h2 : d.divisors.filter (fun r => r ∣ v.1 ∧ r ∣ v.2) =
        (Nat.gcd (Nat.gcd v.1 v.2) d).divisors := by
      ext r
      simp only [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
      have := (Nat.gcd_pos_of_pos_right (Nat.gcd v.1 v.2) hd).ne'
      exact ⟨fun h => ⟨⟨h.2, h.1.1⟩, this⟩, fun h => ⟨⟨h.1.2, hd.ne'⟩, h.1.1⟩⟩
    rw [h2, sum_moebius]
    split_ifs <;> simp
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl fun r hr => ?_
  have hrd := Nat.dvd_of_mem_divisors hr
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  congr 1
  rw [filter_product (fun a => r ∣ a) (fun a => r ∣ a), card_product, card_mult d r hrd hd]
  push_cast
  ring

/-- `1 / n ^ 2` as an arithmetic function. -/
def invSq : ArithmeticFunction ℚ := ⟨fun n => 1 / (n : ℚ) ^ 2, by simp⟩

lemma invSq_mult : invSq.IsMultiplicative := by
  refine ⟨by simp [invSq], fun {m n} _ => ?_⟩
  simp only [invSq, coe_mk]
  push_cast
  rw [mul_pow, one_div_mul_one_div]

lemma euler_eq (d : ℕ) (hd : 0 < d) :
    euler d = ∑ r ∈ d.divisors, (moebius r : ℚ) * (1 / (r : ℚ) ^ 2) := by
  set m := ∏ p ∈ d.primeFactors, p with hm
  have hp : m.primeFactors = d.primeFactors := Nat.primeFactors_prod fun p hp => Nat.prime_of_mem_primeFactors hp
  have hmd : m ∣ d := Nat.prod_primeFactors_dvd d
  have hm0 : m ≠ 0 := (Nat.pos_of_dvd_of_pos hmd hd).ne'
  have hsq : Squarefree m := by
    rw [hm]
    exact Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp q hq hpq => by
      exact Nat.coprime_iff_isRelPrime.1 ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
        (Nat.prime_of_mem_primeFactors hq)).2 hpq)) fun p hp =>
        (Nat.prime_of_mem_primeFactors hp).prime.squarefree
  have h1 := IsMultiplicative.prodPrimeFactors_one_sub_of_squarefree invSq invSq_mult hsq
  rw [hp] at h1
  rw [euler]
  refine Eq.trans h1 (sum_subset (Nat.divisors_subset_of_dvd hd.ne' hmd) fun r hr hr' => ?_)
  have hrd := Nat.dvd_of_mem_divisors hr
  have : ¬ Squarefree r := fun hs => hr' (Nat.mem_divisors.2 ⟨by
    rw [← Nat.prod_primeFactors_of_squarefree hs]
    exact prod_dvd_prod_of_subset _ _ _ (Nat.primeFactors_mono hrd hd.ne'), hm0⟩)
  rw [moebius_eq_zero_of_not_squarefree this]
  simp

lemma P_euler (d : ℕ) (hd : 0 < d) : (P d : ℚ) = d ^ 2 * euler d := by
  have h := congrArg (Int.cast : ℤ → ℚ) (P_moebius d hd)
  rw [Int.cast_natCast] at h
  rw [h, euler_eq d hd, mul_sum, Int.cast_sum]
  refine sum_congr rfl fun r hr => ?_
  have hrd := Nat.dvd_of_mem_divisors hr
  have hr0 : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.pos_of_dvd_of_pos hrd hd).ne'
  have h1 : (((d / r : ℕ) : ℤ) : ℚ) = d / r := by rw [Int.cast_natCast, Nat.cast_div hrd hr0]
  rw [Int.cast_mul, Int.cast_pow, h1]
  field_simp

lemma sum_P (d : ℕ) (hd : 0 < d) : ∑ e ∈ d.divisors, P e = d ^ 2 := by
  have h := (sum_eq_iff_sum_mul_moebius_eq (R := ℤ) (f := fun n => (P n : ℤ))
    (g := fun n => (n : ℤ) ^ 2)).2 (fun n hn => by
      rw [P_moebius n hn]
      exact Nat.sum_divisorsAntidiagonal (fun i j => (moebius i : ℤ) * ((j : ℕ) : ℤ) ^ 2)) d hd
  exact_mod_cast h

/-- A matrix of determinant one is a primitive first row and a free parameter in `ℤ/d`. -/
lemma card_SL (d : ℕ) :
    Nat.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod d)) = d * P d := by
  have hch : ∀ v : {v : ZMod d × ZMod d // IsCoprime v.1 v.2},
      ∃ q : ZMod d × ZMod d, q.1 * v.1.1 + q.2 * v.1.2 = 1 := fun v => by
    obtain ⟨u, w, h⟩ := v.2
    exact ⟨(u, w), h⟩
  choose q hq using hch
  let F : ZMod d × {v : ZMod d × ZMod d // IsCoprime v.1 v.2} →
      Matrix.SpecialLinearGroup (Fin 2) (ZMod d) := fun x =>
    ⟨!![x.2.1.1, x.2.1.2; -(q x.2).2 + x.1 * x.2.1.1, (q x.2).1 + x.1 * x.2.1.2], by
      rw [Matrix.det_fin_two_of]
      linear_combination hq x.2⟩
  have hF : Function.Bijective F := by
    constructor
    · rintro ⟨t, v⟩ ⟨t', v'⟩ h
      have h0 := congrArg Subtype.val h
      have e1 : v.1.1 = v'.1.1 := by simpa [F] using congrFun (congrFun h0 0) 0
      have e2 : v.1.2 = v'.1.2 := by simpa [F] using congrFun (congrFun h0 0) 1
      obtain rfl : v = v' := Subtype.ext (Prod.ext e1 e2)
      have e3 : t * v.1.1 = t' * v.1.1 := by simpa [F] using congrFun (congrFun h0 1) 0
      have e4 : t * v.1.2 = t' * v.1.2 := by simpa [F] using congrFun (congrFun h0 1) 1
      have : t = t' := by
        linear_combination (q v).1 * e3 + (q v).2 * e4 - (t - t') * hq v
      rw [this]
    · intro M
      have hdet : M.1 0 0 * M.1 1 1 - M.1 0 1 * M.1 1 0 = 1 := by
        rw [← Matrix.det_fin_two]; exact M.2
      let v : {v : ZMod d × ZMod d // IsCoprime v.1 v.2} :=
        ⟨(M.1 0 0, M.1 0 1), M.1 1 1, -M.1 1 0, by linear_combination hdet⟩
      have hv : (q v).1 * M.1 0 0 + (q v).2 * M.1 0 1 = 1 := hq v
      refine ⟨((q v).1 * M.1 1 0 + (q v).2 * M.1 1 1, v), Subtype.ext ?_⟩
      ext i j
      fin_cases i <;> fin_cases j
      · rfl
      · rfl
      · change -(q v).2 + ((q v).1 * M.1 1 0 + (q v).2 * M.1 1 1) * M.1 0 0 = M.1 1 0
        linear_combination M.1 1 0 * hv + (q v).2 * hdet
      · change (q v).1 + ((q v).1 * M.1 1 0 + (q v).2 * M.1 1 1) * M.1 0 1 = M.1 1 1
        linear_combination M.1 1 1 * hv - (q v).1 * hdet
  rw [← Nat.card_congr (Equiv.ofBijective F hF), Nat.card_prod, Nat.card_zmod, P]

end MO141003

open MO141003 OMA.S_mo_141003_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_141003_c2.main := by
  intro d hd
  have h2 := P_euler d hd
  have h3 := card_SL d
  have h4 : (Nat.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod d)) : ℚ) = d ^ 3 * euler d := by
    rw [h3, Nat.cast_mul, h2]; ring
  refine ⟨sum_P d hd, h2, h3, h4, ?_, ?_⟩
  · rw [h4, N11]; ring
  · rw [h2, N2]; ring

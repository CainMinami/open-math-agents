import OMAStatements.S_oeis_a382943
import Mathlib

namespace OMA.P382943
open OMA.S_oeis_a382943 Finset ArithmeticFunction

def F (m : ℕ) : ℤ := ∑ d ∈ m.divisors, A382883 d

lemma val_spec (n d e : ℕ) (hn : 1 ≤ n) (hd : 2 ≤ d) : d ^ e ∣ n ↔ e ≤ valuation n d :=
  ⟨fun h => Nat.le_findGreatest ((Nat.lt_pow_self hd).le.trans (Nat.le_of_dvd hn h)) h,
    fun h => (pow_dvd_pow d h).trans
      (Nat.findGreatest_spec (P := fun e => d ^ e ∣ n) (Nat.zero_le n) (by simp))⟩

lemma sumF (n N : ℕ) (hn : 2 ≤ n) (hN : n ≤ N) :
    ∑ e ∈ Icc 1 N, F (Nat.floorRoot e n) = N - 1 := by
  have a1 : A382883 1 = 1 := by simp [A382883, T]
  have h0 : ∑ d ∈ n.divisors, (V n d : ℤ) * A382883 d = 0 := by
    have : V n n = 1 := by
      rw [V, if_neg (by omega)]
      exact eq_of_forall_le_iff fun e => (val_spec n n e (by omega) hn).symm.trans
        (by simpa using Nat.pow_dvd_pow_iff_le_right (k := e) (l := 1) (show 1 < n by omega))
    rw [← Nat.cons_self_properDivisors (by omega), sum_cons, this, A382883, T, if_neg (by omega),
      if_neg (by omega), sum_attach _ fun d => (V n d : ℤ) * T d 1]
    simp [A382883]
  have h1 : ∀ d ∈ n.divisors, ∑ e ∈ Icc 1 N, (if d ^ e ∣ n then A382883 d else 0)
      = V n d * A382883 d + if 1 = d then (N - 1 : ℤ) else 0 := by
    intro d hd
    rcases eq_or_ne 1 d with rfl | h
    · simp [V, a1]
    · have h2 : 2 ≤ d := by have := Nat.pos_of_mem_divisors hd; omega
      have : (Icc 1 N).filter (d ^ · ∣ n) = Icc 1 (valuation n d) := by
        ext e
        have : valuation n d ≤ n := Nat.findGreatest_le n
        simp [val_spec n d e (by omega) h2]
        omega
      simp [← sum_filter, this, V, h, h.symm]
  trans ∑ e ∈ Icc 1 N, ∑ d ∈ n.divisors, if d ^ e ∣ n then A382883 d else 0
  · refine sum_congr rfl fun e he => ?_
    rw [← sum_filter]
    refine sum_congr (Finset.ext fun d => ?_) fun _ _ => rfl
    have : e ≠ 0 := by simp at he; omega
    simp [← Nat.pow_dvd_iff_dvd_floorRoot, this, show n ≠ 0 by omega]
    exact fun h => (dvd_pow_self d this).trans h
  rw [sum_comm, sum_congr rfl h1, sum_add_distrib, h0, sum_ite_eq]
  simp [show n ≠ 0 by omega]

lemma F_rec (n N : ℕ) (hn : 2 ≤ n) (hN : n ≤ N) :
    F n = ∑ e ∈ Ioc 1 N, (1 - F (Nat.floorRoot e n)) := by
  have h := sumF n N hn hN
  rw [← add_sum_Ioc_eq_sum_Icc (by omega), Nat.floorRoot_one_left] at h
  simp [sum_sub_distrib]
  omega

lemma F_congr (n m : ℕ) (hn : 0 < n) (hm : 0 < m)
    (h : ∀ e, (∃ p, p.Prime ∧ p ^ e ∣ n) ↔ ∃ p, p.Prime ∧ p ^ e ∣ m) : F n = F m := by
  induction n using Nat.strong_induction_on generalizing m with
  | _ n ih =>
    have h1 : n = 1 ↔ m = 1 := by
      simpa [← Nat.ne_one_iff_exists_prime_dvd, not_iff_not] using h 1
    rcases eq_or_ne n 1 with rfl | hn1
    · rw [h1.1 rfl]
    have := mt h1.2 hn1
    rw [F_rec n (n + m) (by omega) (by omega), F_rec m (n + m) (by omega) (by omega)]
    refine sum_congr rfl fun e he => ?_
    rw [mem_Ioc] at he
    have h2 : Nat.floorRoot e n < n := by
      refine (Nat.le_of_dvd hn ((dvd_pow_self _ (by omega)).trans Nat.floorRoot_pow_dvd)).lt_of_ne
        fun h2 => ?_
      have h3 := Nat.floorRoot_pow_dvd (n := e) (a := n)
      rw [h2] at h3
      exact (Nat.le_of_dvd hn h3).not_gt (lt_self_pow₀ (by omega) he.1)
    have h0 : ∀ k, 0 < k → 0 < Nat.floorRoot e k := fun k _ =>
      Nat.pos_of_ne_zero (Nat.floorRoot_ne_zero.2 ⟨by omega, by omega⟩)
    rw [ih _ h2 _ (h0 n hn) (h0 m hm) fun k => by
      simp only [← Nat.pow_dvd_iff_dvd_floorRoot, ← pow_mul]; exact h _]

lemma key (n p q : ℕ) (hn : 1 ≤ n) (hp : p.Prime) (hq : q.Prime) (hpn : p ∣ n)
    (hlt : n.factorization p < n.factorization q) : A382883 n = 0 := by
  rw [← (sum_eq_iff_sum_smul_moebius_eq (f := A382883) (g := F)).1 (fun _ _ => rfl) n hn,
    Nat.sum_divisorsAntidiagonal fun x y => moebius x • F y, ← sum_filter_of_ne (p := Squarefree),
    Nat.sum_divisors_filter_squarefree (by omega), Nat.factors_eq, List.toFinset_coe, Nat.toFinset_factors,
    ← insert_erase (Nat.mem_primeFactors.2 ⟨hp, hpn, by omega⟩),
    sum_powerset_insert (notMem_erase _ _), ← sum_add_distrib]
  · refine sum_eq_zero fun t ht => ?_
    rw [mem_powerset] at ht
    have hpt : p ∉ t := fun h => notMem_erase _ _ (ht h)
    rw [insert_val_of_notMem hpt, Multiset.prod_cons, prod_val]
    have hc : p.Coprime (t.prod id) := Nat.Coprime.prod_right fun r hr =>
      (Nat.coprime_primes hp (Nat.prime_of_mem_primeFactors (mem_of_mem_erase (ht hr)))).2
        (ne_of_mem_erase (ht hr)).symm
    have hd : t.prod id ∣ n :=
      (prod_dvd_prod_of_subset _ _ _ (ht.trans (erase_subset _ _))).trans n.prod_primeFactors_dvd
    generalize t.prod id = y at hc hd ⊢
    obtain ⟨m, rfl⟩ := hd
    obtain ⟨c, rfl⟩ := hc.dvd_of_dvd_mul_left hpn
    have hy : 0 < y := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
    have hc0 : 0 < c := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
    have e1 : y * (p * c) / y = p * c := Nat.mul_div_cancel_left _ hy
    rw [isMultiplicative_moebius.map_mul_of_coprime hc, moebius_apply_prime hp, e1, mul_comm p y,
      Nat.mul_div_mul_left _ _ hy, Nat.mul_div_cancel_left _ hp.pos]
    by_cases hμ : moebius y = 0
    · simp [hμ]
    rw [F_congr (p * c) c (Nat.mul_pos hp.pos hc0) hc0 fun e => ⟨?_, ?_⟩]
    · simp
    · rintro ⟨r, hr, h⟩
      obtain ⟨s, hs, hsp, h⟩ : ∃ s : ℕ, s.Prime ∧ s ≠ p ∧ s ^ e ∣ p * c := by
        rcases ne_or_eq r p with hrp | hrp
        · exact ⟨r, hr, hrp, h⟩
        have hqp : q ≠ p := by rintro rfl; omega
        refine ⟨q, hq, hqp, ?_⟩
        have := (hr.pow_dvd_iff_le_factorization (by omega)).1
          (h.trans (dvd_mul_left (p * c) y))
        have := (moebius_ne_zero_iff_squarefree.1 hμ).natFactorization_le_one q
        rw [hq.pow_dvd_iff_le_factorization (Nat.mul_pos hp.pos hc0).ne', ← e1,
          Nat.factorization_div (dvd_mul_right _ _), Finsupp.tsub_apply]
        subst hrp
        omega
      exact ⟨s, hs, (((Nat.coprime_primes hs hp).2 hsp).pow_left e).dvd_of_dvd_mul_left h⟩
    · rintro ⟨r, hr, h⟩
      exact ⟨r, hr, h.trans (dvd_mul_left c p)⟩
  · exact fun x _ h => moebius_ne_zero_iff_squarefree.1 (left_ne_zero_of_smul h)

end OMA.P382943

theorem OMA.solution : type_of% @OMA.S_oeis_a382943.main := by
  rintro n ⟨hn, p, q, hp, hq, hpn, hqn, hne⟩
  refine ⟨hn, ?_⟩
  rcases hne.lt_or_gt with h | h
  · exact OMA.P382943.key n p q hn hp hq hpn h
  · exact OMA.P382943.key n q p hn hq hp hqn h

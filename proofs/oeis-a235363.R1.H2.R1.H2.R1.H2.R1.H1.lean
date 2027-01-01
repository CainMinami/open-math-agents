import OMAReductions.R_oeis_a235363_R1_H2_R1_H2_R1_H2_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/363111
-- Credit: @aren209 and @wholien for the local power-sum argument.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/429319
-- Credit: @sashaMSU for the quotient-sum comparison.

/-!
The power-sum congruence implies that m/p is 1 modulo p at every
prime divisor p of m. The sum of those quotients is then 1 modulo m.
Compare with the first eight odd primes: their reciprocal sum is still
below one, and the product of the first nine is 3234846615.
-/

namespace OddGiuga

private lemma zmod_natCast_eq_zero_iff {a p : ℕ} : (a : ZMod p) = 0 ↔ p ∣ a := by
  rw [← Int.cast_natCast (R := ZMod p) a, ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_dvd_natCast]

private lemma sum_range_mul_zmod (p : ℕ) (f : ZMod p → ZMod p) :
    ∀ q : ℕ, (∑ k ∈ Finset.range (q * p), f k) = (q : ZMod p) * ∑ r ∈ Finset.range p, f r
  | 0 => by simp
  | q + 1 => by
      rw [Nat.succ_mul, Finset.sum_range_add, sum_range_mul_zmod p f q]
      have hshift : (∑ x ∈ Finset.range p, f ↑(q * p + x)) = ∑ x ∈ Finset.range p, f x := by
        refine Finset.sum_congr rfl fun x _ => ?_
        have hqp : ((q * p : ℕ) : ZMod p) = 0 := by rw [Nat.cast_mul, ZMod.natCast_self, mul_zero]
        rw [Nat.cast_add, hqp, zero_add]
      rw [hshift]
      push_cast
      ring

private lemma zmod_sum_pow_ne_zero {p d : ℕ} (hp : p.Prime) (hd : 0 < d)
    (hsum : (∑ r ∈ Finset.range p, (r : ZMod p) ^ d) ≠ 0) :
    (∑ r ∈ Finset.range p, (r : ZMod p) ^ d) = -1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hcast : (∑ r ∈ Finset.range p, (r : ZMod p) ^ d) = ∑ x : ZMod p, x ^ d := by
    refine Finset.sum_bij (fun r _ => (r : ZMod p)) (fun _ _ => Finset.mem_univ _) ?_ ?_
      (fun _ _ => rfl)
    · intro a ha b hb hab
      have hval := congr_arg ZMod.val hab
      rwa [ZMod.val_natCast_of_lt (Finset.mem_range.mp ha),
        ZMod.val_natCast_of_lt (Finset.mem_range.mp hb)] at hval
    · intro x _
      exact ⟨x.val, Finset.mem_range.mpr (ZMod.val_lt x), ZMod.natCast_zmod_val x⟩
  rw [hcast] at hsum ⊢
  have hdvd : p - 1 ∣ d := by
    by_contra hndvd
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
    have hord : orderOf g = p - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers (fun x => Subgroup.mem_zpowers_iff.mpr (hg x)),
        Nat.card_eq_fintype_card, Fintype.card_units, ZMod.card]
    have hgne : (g : ZMod p) ^ d ≠ 1 := by
      intro h1
      have h1u : g ^ d = 1 := Units.ext (by simpa using h1)
      exact hndvd (hord ▸ orderOf_dvd_iff_pow_eq_one.mpr h1u)
    have hmul : (g : ZMod p) ^ d * ∑ x : ZMod p, x ^ d = ∑ x : ZMod p, x ^ d := by
      rw [Finset.mul_sum]
      calc
        (∑ x : ZMod p, (g : ZMod p) ^ d * x ^ d)
            = ∑ x : ZMod p, ((g : ZMod p) * x) ^ d := by
                refine Finset.sum_congr rfl fun x _ => (mul_pow _ _ _).symm
        _ = ∑ x : ZMod p, x ^ d :=
            Fintype.sum_equiv (Equiv.mulLeft₀ (g : ZMod p) g.ne_zero) _ _ fun _ => rfl
    have hzero : ((g : ZMod p) ^ d - 1) * ∑ x : ZMod p, x ^ d = 0 := by
      rw [sub_mul, one_mul, hmul, sub_self]
    rcases mul_eq_zero.mp hzero with h | h
    · exact hgne (sub_eq_zero.mp h)
    · exact hsum h
  have hplus : (∑ x : ZMod p, x ^ d) + 1 = ∑ _x : ZMod p, (1 : ZMod p) := by
    have hsep : (∑ x : ZMod p, (if x = 0 then (1 : ZMod p) else x ^ d)) =
        (∑ x : ZMod p, x ^ d) + 1 := by
      have h0 : (0 : ZMod p) ^ d = 0 := zero_pow hd.ne'
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p)), if_pos rfl]
      conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p)), h0, zero_add]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun x hx => if_neg (Finset.mem_erase.mp hx).1
    rw [← hsep]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x = 0
    · simp [hx]
    · rw [if_neg hx]
      obtain ⟨t, ht⟩ := hdvd
      rw [ht, pow_mul, ZMod.pow_card_sub_one_eq_one hx, one_pow]
  have hcard : (∑ _x : ZMod p, (1 : ZMod p)) = 0 := by simp
  rw [hcard] at hplus
  exact eq_neg_of_add_eq_zero_left hplus

open Finset


private def small := (Ico 3 29).filter Nat.Prime

-- The first eight primes from 3 have reciprocal sum below 1.
-- Round each reciprocal up in millionths so only integers are needed.
set_option maxRecDepth 8000 in
private lemma small_bound (n : ℕ) : ∑ p ∈ small, n / p ≤ n := by
  have check : ∑ p ∈ small, (1000000 / p + 1) ≤ 1000000 := by
    unfold small
    decide +kernel
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 1000000)
  calc
    _ = ∑ p ∈ small, 1000000 * (n/p) := mul_sum ..
    _ ≤ ∑ p ∈ small, (1000000/p+1) * n := by
      refine sum_le_sum fun p hp => ?_
      have pp := (mem_filter.mp hp).2.pos
      calc
        _ ≤ (p * (1000000/p + 1)) * (n/p) :=
          Nat.mul_le_mul_right _ (Nat.lt_mul_div_succ _ pp).le
        _ = (1000000/p+1) * (p * (n/p)) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
    _ ≤ _ := by rw [← sum_mul]; exact Nat.mul_le_mul_right _ check

-- Compare the primes missing from the first eight with those beyond 23.
-- An excess of the latter forces the product past the cutoff. Otherwise
-- the sum of the quotients is bounded by the sum on the first eight.
private lemma sum_bound (n : ℕ) (nz : n ≠ 0) (lo : ∀ p ∈ n.primeFactors, 3 ≤ p)
    (hi : n < 29 * ∏ p ∈ small, p) : ∑ p ∈ n.primeFactors, n / p ≤ n := by
  let S := n.primeFactors
  let T := S ∩ small
  have st : T ⊆ S := inter_subset_left
  have tt : T ⊆ small := inter_subset_right
  have large (p) (hp : p ∈ S \ T) : 29 ≤ p := by
    obtain ⟨h,h'⟩ := mem_sdiff.mp hp
    exact le_of_not_gt fun bad => h' (mem_inter.mpr ⟨h, mem_filter.mpr
      ⟨mem_Ico.mpr ⟨lo _ h,bad⟩,(Nat.mem_primeFactors.mp h).1⟩⟩)
  have little (p) (hp : p ∈ small \ T) : 3 ≤ p ∧ p < 29 :=
    mem_Ico.mp (mem_filter.mp (mem_sdiff.mp hp).1).1
  have count : (S \ T).card ≤ (small \ T).card := by
    by_contra! h
    have cap : 29 * (∏ p ∈ small \ T, p) ≤ ∏ p ∈ S \ T, p := by
      calc
        _ ≤ 29 * ∏ _p ∈ small \ T, 29 :=
          Nat.mul_le_mul_left _ (prod_le_prod (by intros; omega) fun p hp => (little p hp).2.le)
        _ ≤ ∏ _p ∈ S \ T, 29 := by
          rw [prod_const,prod_const,← pow_succ']
          exact Nat.pow_le_pow_right (by decide) h
        _ ≤ _ := prod_le_prod (by intros; omega) large
    have e := Nat.mul_le_mul_right (∏ p ∈ T, p) cap
    rw [mul_assoc, prod_sdiff tt, prod_sdiff st] at e
    exact hi.not_ge (e.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero nz) n.prod_primeFactors_dvd))
  have cap : ∑ p ∈ S \ T, n/p ≤ ∑ p ∈ small \ T, n/p := by
    calc
      _ ≤ ∑ _p ∈ S \ T, n/29 := sum_le_sum fun p hp =>
        Nat.div_le_div_left (large p hp) (by decide)
      _ ≤ ∑ _p ∈ small \ T, n/29 := by
        simp only [sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right _ count
      _ ≤ _ := sum_le_sum fun p hp => Nat.div_le_div_left (little p hp).2.le
        (by have := (little p hp).1; omega)
  apply le_trans _ (small_bound n)
  change ∑ p ∈ S, n/p ≤ _
  rw [← sum_sdiff st, ← sum_sdiff tt]
  exact Nat.add_le_add_right cap _

-- Only the quotient congruences are needed, without the Korselt condition.
theorem criterion (n : ℕ) (hn : 1 < n) (odd : Odd n) (hi : n < 3234846615)
    (localEq : ∀ p : ℕ, p.Prime → p ∣ n → Nat.ModEq p (n/p) 1) : n.Prime := by
  have sq : Squarefree n := by
    refine Nat.squarefree_iff_prime_squarefree.mpr fun p hp h => ?_
    have d : p ∣ n := dvd_trans (dvd_mul_right p p) h
    exact hp.ne_one (Nat.dvd_one.mp (((localEq p hp d).dvd_iff (dvd_refl _)).mp
      ((Nat.dvd_div_iff_mul_dvd d).mpr h)))
  have lo (p) (hp : p ∈ n.primeFactors) : 3 ≤ p := by
    obtain ⟨pr,d,_⟩ := Nat.mem_primeFactors.mp hp
    have ne : p ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr d)
    have := pr.two_le
    omega
  have bound := sum_bound n (by omega) lo (by
    apply lt_of_lt_of_le hi
    unfold small
    decide +kernel)
  let a := ∑ p ∈ n.primeFactors, n/p
  have modp (p : ℕ) (hp : p ∈ n.primeFactors) : Nat.ModEq p a 1 := by
    obtain ⟨pr,d,_⟩ := Nat.mem_primeFactors.mp hp
    have rest : p ∣ ∑ q ∈ n.primeFactors.erase p, n/q := by
      refine dvd_sum fun q hq => ?_
      obtain ⟨ne,hq⟩ := mem_erase.mp hq
      obtain ⟨qr,qd,_⟩ := Nat.mem_primeFactors.mp hq
      exact (Nat.dvd_div_iff_mul_dvd qd).mpr
        (((Nat.coprime_primes qr pr).mpr ne).mul_dvd_of_dvd_of_dvd qd d)
    unfold a
    rw [← add_sum_erase _ _ hp]
    simpa using (localEq p pr d).add (Nat.modEq_zero_iff_dvd.mpr rest)
  obtain ⟨p,hp,d⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
  have mem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,d,by omega⟩
  have le : n/p ≤ a := single_le_sum (f := fun q => n/q) (fun _ _ => Nat.zero_le _) mem
  have pos := Nat.div_pos (Nat.le_of_dvd (by omega) d) hp.pos
  have eq : a = 1 := by
    by_contra h
    have nz : a-1 ≠ 0 := by omega
    have divides : n ∣ a-1 := by
      conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree sq]
      refine (Nat.prod_primeFactors_dvd_iff nz).mpr fun q hq => ?_
      exact Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hq).1,
        (Nat.modEq_iff_dvd' (by omega : 1 ≤ a)).mp (modp q hq).symm,nz⟩
    change a ≤ n at bound
    exact (Nat.le_of_dvd (Nat.pos_of_ne_zero nz) divides).not_gt (by omega)
  have e : n = p := by
    rw [← Nat.div_mul_cancel d, show n/p = 1 by omega, one_mul]
  exact e.symm ▸ hp

theorem prime_of_sum (n : ℕ) (hn1 : 1 ≤ n) (hi : 2*n+1 < 3234846615)
    (hcong : (1 + ∑ k ∈ Finset.Icc 1 (2 * n), k ^ (2 * n)) % (2 * n + 1) = 0) :
    (2*n+1).Prime := by
  set m := 2 * n + 1
  have hdvd_cong : m ∣ 1 + ∑ k ∈ Finset.Icc 1 (2 * n), k ^ (2 * n) :=
    Nat.dvd_of_mod_eq_zero hcong
  apply criterion m (by omega) ⟨n,rfl⟩ hi
  intro p hp hpm
  have local_cast : ((m/p : ℕ) : ZMod p) = 1 := by
    have : Fact p.Prime := ⟨hp⟩
    have hz : (1 + ∑ k ∈ Finset.Icc 1 (2 * n), (k : ZMod p) ^ (2 * n)) = 0 := by
      have hz_nat := zmod_natCast_eq_zero_iff.mpr (hpm.trans hdvd_cong)
      simpa using hz_nat
    have hrange_eq : (∑ k ∈ Finset.range m, (k : ZMod p) ^ (2 * n)) =
        ∑ k ∈ Finset.Icc 1 (2 * n), (k : ZMod p) ^ (2 * n) := by
      dsimp [m]
      rw [Finset.sum_range_succ', Nat.cast_zero, zero_pow (by omega : 2 * n ≠ 0), add_zero]
      have hmap : Finset.Icc 1 (2 * n) =
          (Finset.range (2 * n)).map ⟨Nat.succ, Nat.succ_injective⟩ := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
        exact ⟨fun hx => ⟨x - 1, by omega, by omega⟩, fun ⟨a, ha, hax⟩ => by omega⟩
      rw [hmap, Finset.sum_map]
      simp
    have hrange_m1 : (∑ k ∈ Finset.range m, (k : ZMod p) ^ (2 * n)) = -1 := by
      rw [hrange_eq]
      exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact hz)
    have hsplit : ((m / p : ℕ) : ZMod p) * ∑ r ∈ Finset.range p, (r : ZMod p) ^ (2 * n) = -1 := by
      rw [← sum_range_mul_zmod p (fun x : ZMod p => x ^ (2 * n)) (m / p), Nat.div_mul_cancel hpm]
      exact hrange_m1
    have hne0 : (∑ r ∈ Finset.range p, (r : ZMod p) ^ (2 * n)) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hsplit
      have h1 : ((1 : ℕ) : ZMod p) = 0 := by simpa using neg_eq_zero.mp hsplit.symm
      exact hp.ne_one (Nat.eq_one_of_dvd_one (zmod_natCast_eq_zero_iff.mp h1))
    have hs1 := zmod_sum_pow_ne_zero hp (by omega : 0 < 2 * n) hne0
    rw [hs1, mul_neg_one] at hsplit
    exact neg_inj.mp hsplit
  exact (ZMod.natCast_eq_natCast_iff (m/p) 1 p).mp (by simpa using local_cast)

end OddGiuga

theorem OMA.solution : OMA.R_oeis_a235363_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi np _ h
  exact np (OddGiuga.prime_of_sum n (by omega) (by omega) h)


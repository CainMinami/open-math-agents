import OMAReductions.R_oeis_a231903_R1_H1_R1
import Mathlib

/-!
Choose two primes absent from n and force them to divide opposite summands.
The Chinese remainder theorem handles the small factors of n in one step.
Each other prime factor of n rules out at most one candidate in the resulting
short arithmetic progression. Primorial estimates give room for the search.
-/

open Finset

namespace Pair231903

private theorem factor_bound {n t : ℕ} (hn : 0 < n)
    (ht : t.primesLE.card ≤ n.primeFactors.card) :
    primorial t * (t+1) ^ (n.primeFactors.card - t.primesLE.card) ≤ n := by
  let s := t.primesLE
  let u := n.primeFactors
  let c := s ∩ u
  have cs : c ⊆ s := inter_subset_left
  have cu : c ⊆ u := inter_subset_right
  have e : #(s \ c) + (#u - #s) = #(u \ c) := by
    rw [card_sdiff_of_subset cs, card_sdiff_of_subset cu]
    change #s ≤ #u at ht
    have := card_le_card cs
    omega
  have small : (∏ p ∈ s \ c, p) ≤ (t+1) ^ #(s \ c) := by
    rw [← prod_const]
    refine prod_le_prod (fun _ _ => Nat.zero_le _) ?_
    intro p hp
    exact (Nat.mem_primesLE.mp (mem_sdiff.mp hp).1).1.trans (Nat.le_succ _)
  have large : (t+1) ^ #(u \ c) ≤ ∏ p ∈ u \ c, p := by
    rw [← prod_const]
    refine prod_le_prod (fun _ _ => Nat.zero_le _) ?_
    intro p hp
    obtain ⟨hu,hc⟩ := mem_sdiff.mp hp
    exact Nat.lt_of_not_ge fun h => hc (mem_inter.mpr
      ⟨Nat.mem_primesLE.mpr ⟨h, (Nat.mem_primeFactors.mp hu).1⟩, hu⟩)
  have h : (∏ p ∈ s \ c, p) * (t+1) ^ (#u - #s) ≤ ∏ p ∈ u \ c, p := by
    refine (Nat.mul_le_mul_right _ small).trans ?_
    rw [← pow_add, e]
    exact large
  change (∏ p ∈ s, p) * (t+1) ^ (#u - #s) ≤ n
  apply le_trans _ (Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n))
  change _ ≤ ∏ p ∈ u, p
  rw [← prod_sdiff cs, ← prod_sdiff cu, mul_right_comm]
  exact Nat.mul_le_mul_right _ h

private theorem supply (j : ℕ) :
    13 + j ≤ (Nat.primesLE (41 * 2^j)).card := by
  induction j with
  | zero => decide +kernel
  | succ j ih =>
    let b := 41 * 2^j
    obtain ⟨p,hp,hgt,hlt⟩ := Nat.exists_prime_lt_and_le_two_mul b (by unfold b; positivity)
    have sub : b.primesLE ⊂ (2*b).primesLE := by
      refine ⟨Nat.primesLE_mono (by omega),fun h => ?_⟩
      exact (not_le.mpr hgt) (Nat.mem_primesLE.mp
        (h (Nat.mem_primesLE.mpr ⟨hlt,hp⟩))).1
    rw [pow_succ, ← mul_assoc, mul_comm _ 2]
    exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (card_lt_card sub))

private theorem growth (j : ℕ) :
    (41 * 2^j) * (41 * 2^j) * 4^(11+j) * (14+j) <
      9699690 * 23^(3+j) := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [← Nat.add_assoc, ← Nat.add_assoc, ← Nat.add_assoc, pow_succ, pow_succ, pow_succ]
    nlinarith [Nat.zero_le ((41 * 2^j) * (41 * 2^j) * 4^(11+j)),
      Nat.zero_le ((41 * 2^j) * (41 * 2^j) * 4^(11+j)*j)]

private theorem setup {n : ℕ} (hn : 36000 < n) (h6 : n%6 = 0) :
    ∃ t L B : ℕ, (n.primeFactors.filter (fun r => t < r)).card < L ∧
      (∀ r : ℕ, r.Prime → t < r → L ≤ r) ∧ n.primeFactors.card + 2 ≤ B.primesLE.card ∧
      B * B * primorial t * (L+2) < n := by
  have hn0 : 0 < n := by omega
  let k := n.primeFactors.card
  have cut (t : ℕ) (ht : 3 ≤ t) :
      (n.primeFactors.filter (fun r => t < r)).card + 2 ≤ k := by
    have sub : ({2,3} : Finset ℕ) ⊆ n.primeFactors.filter (fun r => ¬ t < r) := by
      intro p hp
      simp only [mem_insert,mem_singleton] at hp
      rcases hp with rfl|rfl
      · exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
          ⟨Nat.prime_two, by omega, hn0.ne'⟩,by omega⟩
      · exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
          ⟨Nat.prime_three, by omega, hn0.ne'⟩,by omega⟩
    have two := card_le_card sub
    rw [show ({2,3} : Finset ℕ).card = 2 by decide] at two
    have := card_filter_add_card_filter_not (s := n.primeFactors) (p := fun r => t < r)
    unfold k
    omega
  by_cases small : k ≤ 6
  · refine ⟨3,5,19,by have := cut 3 le_rfl; omega,?_,?_,?_⟩
    · intro r hr h
      by_contra! h'
      exact (by decide : ¬ Nat.Prime 4) (by rwa [show 4 = r by omega])
    · exact le_trans (Nat.add_le_add_right small 2) (by decide +kernel)
    · exact lt_trans (by decide +kernel) hn
  by_cases mid : k = 7
  · refine ⟨5,6,23,by have := cut 5 (by decide); omega,fun _ _ h => h,?_,?_⟩
    · change k + 2 ≤ _
      rw [mid]
      decide +kernel
    · have h := factor_bound (t := 17) hn0 (by change _ ≤ k; rw [mid]; decide +kernel)
      rw [show (Nat.primesLE 17).card = 7 by decide +kernel, show n.primeFactors.card = 7 from mid] at h
      exact lt_of_lt_of_le (by decide +kernel) h
  have hk : 8 ≤ k := by omega
  have big : 9699690 * 23^(k-8) ≤ n := by
    have h := factor_bound (t := 22) hn0
      (le_trans (show (Nat.primesLE 22).card ≤ 8 by decide +kernel) hk)
    rw [show (Nat.primesLE 22).card = 8 by decide +kernel,
        show primorial 22 = 9699690 by decide +kernel] at h
    exact h
  have size : (n.primeFactors.filter (fun r => k < r)).card < k+1 :=
    Nat.lt_succ_of_le (card_filter_le _ _)
  by_cases hs : k ≤ 10
  · refine ⟨k,k+1,41,size,fun _ _ h => h,?_,?_⟩
    · exact le_trans (Nat.add_le_add_right hs 2) (by decide +kernel)
    · have a := Nat.mul_le_mul (Nat.mul_le_mul_left (41*41) (primorial_mono hs))
        (show k+1+2 ≤ 13 by omega)
      exact lt_of_le_of_lt a (lt_of_lt_of_le (by decide +kernel)
        ((Nat.le_mul_of_pos_right 9699690 (by positivity : 0 < 23^(k-8))).trans big))
  let j := k-11
  refine ⟨k,k+1,41 * 2^j,size,fun _ _ h => h,?_,?_⟩
  · exact le_trans (by change k+2 ≤ 13+j; unfold j; omega) (supply j)
  · have g := growth j
    rw [show 11+j=k by unfold j; omega, show 14+j=k+1+2 by unfold j; omega,
        show 3+j=k-8 by unfold j; omega] at g
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (primorial_le_four_pow k)))
      (lt_of_lt_of_le g big)

private theorem avoid {n t L D c : ℕ} (hn : 0 < n)
    (size : (n.primeFactors.filter (fun r => t < r)).card < L)
    (wide : ∀ r : ℕ, r.Prime → t < r → L ≤ r)
    (small : ∀ r : ℕ, r.Prime → r ∣ n → r ≤ t → r ∣ D ∧ ¬ r ∣ c)
    (large : ∀ r : ℕ, r.Prime → r ∣ n → t < r → ¬ r ∣ D) :
    ∃ i ∈ Icc 1 L, n.Coprime (D*i+c) := by
  by_contra! h
  have bad (i : ℕ) (hi : i ∈ Icc 1 L) :
      ∃ r : ℕ, r.Prime ∧ r ∣ n ∧ t < r ∧ r ∣ D*i+c := by
    by_contra! hh
    apply h i hi
    apply Nat.coprime_of_dvd
    intro r pr rn
    rcases le_or_gt r t with le|gt
    · obtain ⟨rd,rc⟩ := small r pr rn le
      exact fun e => rc ((Nat.dvd_add_iff_right (dvd_mul_of_dvd_left rd i)).mpr e)
    exact hh r pr rn gt
  choose! f hf using bad
  have sub : Set.MapsTo f ↑(Icc 1 L) ↑(n.primeFactors.filter (fun r => t < r)) := by
    intro i hi
    obtain ⟨pr,rn,gt,_⟩ := hf i hi
    exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pr,rn,hn.ne'⟩,gt⟩
  have sep (i j : ℕ) (hi : i ∈ Icc 1 L) (hj : j ∈ Icc 1 L) (e : f i = f j) :
      ¬ i < j := by
    intro lt
    obtain ⟨pr,rn,gt,di⟩ := hf i hi
    have dj := (hf j hj).2.2.2
    rw [← e] at dj
    have dd : f i ∣ D*(j-i) := by
      rw [Nat.mul_sub]
      simpa only [Nat.add_sub_add_right] using Nat.dvd_sub dj di
    have dvd := (pr.coprime_iff_not_dvd.mpr (large _ pr rn gt)).dvd_of_dvd_mul_left dd
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt lt) dvd
    have := wide _ pr gt
    have := (mem_Icc.mp hi).1
    have := (mem_Icc.mp hj).2
    omega
  have le := card_le_card_of_injOn f sub (by
    intro i hi j hj e
    exact le_antisymm (le_of_not_gt (sep j i hj hi e.symm)) (le_of_not_gt (sep i j hi hj e)))
  rw [Nat.card_Icc] at le
  omega

private theorem construct {n : ℕ} (hn : 36000 < n) (h6 : n%6 = 0) :
    ∃ a < n-a, n.Coprime a ∧ ¬a.Prime ∧ ¬(n-a).Prime := by
  obtain ⟨t,L,B,size,wide,plenty,bound⟩ := setup hn h6
  have hn0 : 0 < n := by omega
  have enough : 1 < #(B.primesLE \ n.primeFactors) := by
    have := le_card_sdiff n.primeFactors B.primesLE
    omega
  obtain ⟨p,hp,q,hq,ne⟩ := one_lt_card.mp enough
  obtain ⟨lp,pp⟩ := Nat.mem_primesLE.mp (mem_sdiff.mp hp).1
  obtain ⟨lq,pq⟩ := Nat.mem_primesLE.mp (mem_sdiff.mp hq).1
  have pn : ¬p ∣ n := fun h => (mem_sdiff.mp hp).2 (Nat.mem_primeFactors.mpr ⟨pp,h,hn0.ne'⟩)
  have qn : ¬q ∣ n := fun h => (mem_sdiff.mp hq).2 (Nat.mem_primeFactors.mpr ⟨pq,h,hn0.ne'⟩)
  have cop : p.Coprime q := pp.coprime_iff_not_dvd.mpr fun h =>
    ne ((Nat.dvd_prime pq).mp h |>.resolve_left pp.ne_one)
  let d := n.gcd (primorial t)
  have dp : 0 < d := Nat.gcd_pos_of_pos_left _ hn0
  have dn : d ∣ n := Nat.gcd_dvd_left _ _
  have du : d ≤ primorial t := Nat.le_of_dvd (primorial_pos t) (Nat.gcd_dvd_right _ _)
  have cop' : (p*q).Coprime d :=
    (pp.coprime_iff_not_dvd.mpr fun h => pn (dvd_trans h dn)).mul_left
      (pq.coprime_iff_not_dvd.mpr fun h => qn (dvd_trans h dn))
  let x := Nat.chineseRemainder cop 0 n
  let y := Nat.chineseRemainder cop' x.val 1
  let c := y.val
  let D := p*q*d
  have dd : d ∣ D := dvd_mul_left _ _
  have pc : p ∣ c := (y.property.1.dvd_iff (dvd_mul_right p q)).mpr
    (Nat.modEq_zero_iff_dvd.mp x.property.1)
  have qc : c ≡ n [MOD q] := (y.property.1.of_dvd (dvd_mul_left q p)).trans x.property.2
  have small (r : ℕ) (pr : r.Prime) (rn : r ∣ n) (le : r ≤ t) : r ∣ D ∧ ¬r ∣ c := by
    have rd : r ∣ d := Nat.dvd_gcd rn (pr.dvd_primorial_iff.mpr le)
    exact ⟨dvd_trans rd dd, fun h => pr.not_dvd_one ((y.property.2.dvd_iff rd).mp h)⟩
  have large (r : ℕ) (pr : r.Prime) (rn : r ∣ n) (gt : t < r) : ¬r ∣ D := by
    intro rd
    rcases pr.dvd_mul.mp rd with h|h
    · rcases pr.dvd_mul.mp h with e|e
      · have eq := (Nat.dvd_prime pp).mp e |>.resolve_left pr.ne_one
        exact pn (eq ▸ rn)
      · have eq := (Nat.dvd_prime pq).mp e |>.resolve_left pr.ne_one
        exact qn (eq ▸ rn)
    · exact (not_le.mpr gt) (pr.dvd_primorial_iff.mp
        (dvd_trans h (Nat.gcd_dvd_right _ _)))
  obtain ⟨i,hi,unit⟩ := avoid hn0 size wide small large
  let a := D*i+c
  have p2 := pp.two_le
  have q2 := pq.two_le
  have pd : p < D :=
    lt_of_lt_of_le (by nlinarith : p < p*q) (Nat.le_mul_of_pos_right _ dp)
  have qd : q < D :=
    lt_of_lt_of_le (by nlinarith : q < p*q) (Nat.le_mul_of_pos_right _ dp)
  have cd : c < D := Nat.chineseRemainder_lt_mul cop' x.val 1 (by positivity) dp.ne'
  have db : D * (L+2) < n :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul lp lq) du)) bound
  obtain ⟨lo,hi⟩ := mem_Icc.mp hi
  have pa : p < a := by
    have := Nat.le_mul_of_pos_right D (show 0 < i from lo)
    unfold a
    omega
  have aq : a+D < n := by
    have := Nat.mul_le_mul_left D hi
    rw [Nat.mul_add, Nat.mul_two] at db
    unfold a
    omega
  have ad : a ≡ c [MOD D] := Nat.ModEq.modulus_mul_add
  have pdv : p ∣ a := (ad.dvd_iff (dvd_mul_of_dvd_left (dvd_mul_right p q) d)).mpr pc
  have qdv : q ∣ n-a :=
    ((ad.of_dvd (dvd_mul_of_dvd_left (dvd_mul_left q p) d)).trans qc).dvd'
  have left := Nat.not_prime_of_dvd_of_lt pdv p2 pa
  have right := Nat.not_prime_of_dvd_of_lt qdv q2 (by omega)
  change n.Coprime a at unit
  rcases lt_trichotomy a (n-a) with h|h|h
  · exact ⟨a,h,unit,left,right⟩
  · have dvd : a ∣ n := ⟨2, by omega⟩
    exact (pn (pdv.trans dvd)).elim
  · refine ⟨n-a, by omega, ((Nat.coprime_self_sub_left (by omega : a ≤ n)).mpr unit.symm).symm,
      right, ?_⟩
    rwa [Nat.sub_sub_self (by omega : a ≤ n)]

end Pair231903

theorem OMA.solution : OMA.R_oeis_a231903_R1_H1_R1.H1 := by
  intro n hn h6 _ _
  exact Pair231903.construct hn h6

import OMAStatements.S_oeis_a366562

namespace SquareWeights
open Finset OMA.S_oeis_a366562
open scoped ArithmeticFunction.Moebius

def atom (p : ℕ) (x y : ZMod p) : ℚ := if x^2=y^2 then 1-(p : ℚ) else 1

def weight (n x y : ℕ) : ℚ := ∏ p ∈ n.primeFactors, atom p x y

def total (n : ℕ) : ℚ := ∑ x ∈ Icc 1 n, ∑ y ∈ Icc 1 n, weight n x y

def target (n : ℕ) : ℚ := if Odd n then (n : ℚ)*n.totient*(-1)^n.primeFactors.card else 0

lemma Icc_lift (m p : ℕ) [NeZero p] (F : ZMod p → ℚ) :
    ∑ k ∈ Icc 1 (m*p), F k = m*∑ x, F x := by
  have h : ∑ k ∈ range p, F (1+k) = ∑ x, F x :=
    sum_nbij' (fun k => 1+k) (fun x => (x-1).val) (by simp) (fun x _ => mem_range.2 (x-1).val_lt)
      (fun k hk => by simp [ZMod.val_natCast_of_lt (mem_range.1 hk)]) (by simp) (fun _ _ => rfl)
  rw [← Ico_add_one_right_eq_Icc,sum_Ico_eq_sum_range,Nat.add_sub_cancel]
  push_cast
  induction m <;> simp [add_mul,sum_range_add, *]

lemma weight_gcd (n x y : ℕ) (hn : n≠0) :
    (A023900 (Int.gcd ((x : ℤ)^2-(y : ℤ)^2) n) : ℚ) = weight n x y := by
  rw [A023900,← Nat.primeFactors_filter_dvd_of_dvd hn
    (Int.natCast_dvd_natCast.1 (Int.gcd_dvd_right _ _)),Int.cast_prod,prod_filter]
  refine prod_congr rfl fun p hp => ?_
  simp only [atom,Int.dvd_gcd_iff,← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp [sub_eq_zero,(ZMod.natCast_eq_zero_iff n p).2 (Nat.dvd_of_mem_primeFactors hp)]

lemma weight_cast (n x y : ℕ) [NeZero n] :
    weight n (x : ZMod n).val (y : ZMod n).val = weight n x y :=
  prod_congr rfl fun p hp => by
    simp only [ZMod.natCast_val,ZMod.cast_natCast (Nat.dvd_of_mem_primeFactors hp)]

lemma total_eq (n : ℕ) [NeZero n] :
    total n = ∑ x : ZMod n, ∑ y : ZMod n, weight n x.val y.val := by
  have e (F : ZMod n → ℚ) : ∑ x, F x = ∑ k ∈ Icc 1 n, F k := by simpa using (Icc_lift 1 n F).symm
  simp only [total,e,weight_cast]

lemma total_mul (m n : ℕ) [NeZero m] [NeZero n] (h : m.Coprime n) :
    total (m*n)=total m*total n := by
  let e := ZMod.chineseRemainder h
  have key (x y : ZMod (m*n)) : weight (m*n) x.val y.val =
      weight m (e x).1.val (e y).1.val * weight n (e x).2.val (e y).2.val := by
    obtain ⟨a,rfl⟩ := ZMod.natCast_zmod_surjective x
    obtain ⟨b,rfl⟩ := ZMod.natCast_zmod_surjective y
    simp only [map_natCast,Prod.fst_natCast,Prod.snd_natCast,weight_cast]
    simp only [weight,h.primeFactors_mul,prod_union h.disjoint_primeFactors]
  calc
    total (m*n) = ∑ x : ZMod m × ZMod n, ∑ y : ZMod m × ZMod n,
        weight m x.1.val y.1.val * weight n x.2.val y.2.val := by
      rw [total_eq]
      exact Fintype.sum_equiv e.toEquiv _ _ fun x => Fintype.sum_equiv e.toEquiv _ _ (key x)
    _ = total m*total n := by simp only [total_eq,sum_mul_sum,Fintype.sum_prod_type]

lemma prime_sum (p : ℕ) [Fact p.Prime] (hp : Odd p) :
    ∑ x, ∑ y, atom p x y = -(p:ℚ)*(p-1) := by
  have row (x : ZMod p) : ∑ y, atom p x y = if x=0 then 0 else -(p:ℚ) := by
    have h (y : ZMod p) : atom p x y = 1-(if y ∈ ({x,-x} : Finset _) then (p:ℚ) else 0) := by
      simp only [atom,eq_comm (a := x^2),sq_eq_sq_iff_eq_or_eq_neg,mem_insert,mem_singleton]
      split_ifs <;> ring
    simp only [h,sum_sub_distrib,sum_ite_mem,univ_inter,sum_const,card_univ,ZMod.card,nsmul_eq_mul,mul_one]
    split_ifs with hx
    · simp [hx]
    · rw [card_pair (ZMod.ne_neg_self hp hx)]
      push_cast; ring
  simp [row,sum_ite,filter_ne',Nat.cast_pred (Fact.out : p.Prime).pos]
  ring

lemma target_mul (m n : ℕ) (h : m.Coprime n) : target (m*n)=target m*target n := by
  simp only [target,Nat.odd_mul,h.primeFactors_mul,
    card_union_of_disjoint h.disjoint_primeFactors,Nat.totient_mul h,pow_add,ite_and]
  split_ifs <;> push_cast <;> ring

lemma prime_target (p k : ℕ) (hp : p.Prime) (hk : 0<k) : total (p^k)=target (p^k) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hk.ne'
  have e : total (p^(k+1)) = (p^k : ℕ)^2 * ∑ x, ∑ y, atom p x y := by
    simp only [total,weight,Nat.primeFactors_prime_pow k.succ_ne_zero hp,prod_singleton]
    rw [pow_succ]
    simp only [Icc_lift (p^k) p (atom p _),← mul_sum,Icc_lift (p^k) p fun x => ∑ y, atom p x y]
    ring
  rw [e,target,Nat.primeFactors_prime_pow k.succ_ne_zero hp,card_singleton,Nat.totient_prime_pow_succ hp]
  rcases hp.eq_two_or_odd' with rfl | h
  · rw [show ∑ x, ∑ y, atom 2 x y = 0 by decide +kernel]
    simp [pow_succ,Nat.odd_mul]
  · rw [prime_sum p h,if_pos h.pow]
    push_cast [hp.one_le]
    ring

lemma total_all (n : ℕ) : total n=target n := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk => exact prime_target p k hp hk
  | zero => simp [total,target]
  | one => simp [total,target,weight]
  | coprime a b ha hb h iha ihb =>
    have : NeZero a := ⟨by omega⟩
    have : NeZero b := ⟨by omega⟩
    rw [total_mul a b h,iha,ihb,target_mul a b h]

lemma from_sequence (n : ℕ) (hn : n≠0) : (n : ℚ)*a n = total n := by
  have h : ∀ q ∈ Icc 1 n ×ˢ Icc 1 n, Int.gcd ((q.1 : ℤ)^2-(q.2 : ℤ)^2) n ∈ Icc 1 n := fun q _ =>
    mem_Icc.2 ⟨Int.gcd_pos_of_ne_zero_right _ (mod_cast hn),
      Nat.le_of_dvd hn.bot_lt (Int.natCast_dvd_natCast.1 (Int.gcd_dvd_right _ _))⟩
  rw [a,mul_div_cancel₀ _ (mod_cast hn),total]
  simp only [← weight_gcd n _ _ hn,← sum_product']
  rw [← sum_fiberwise_of_maps_to' h fun k => (A023900 k : ℚ)]
  simp [T]

lemma moebius_oddPart (n : ℕ) (hn : 0<n) :
    (∑ d ∈ n.divisors, (μ (n/d) : ℚ)*(oddPart d : ℚ)) = if Odd n then (n.totient : ℚ) else 0 := by
  have h := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq
    (f := fun d => if Odd d then (d.totient : ℚ) else 0)
    (g := fun d => (oddPart d : ℚ))).mp ?_ n hn
  · rwa [Nat.sum_divisorsAntidiagonal' fun x y => (μ x : ℚ)*(oddPart y : ℚ)] at h
  intro n hn
  have ho : oddPart n≠0 := (Nat.ordCompl_pos 2 hn.ne').ne'
  have key (d : ℕ) : d ∣ n ∧ Odd d ↔ d ∣ oddPart n :=
    ⟨fun ⟨h,hd⟩ => Nat.dvd_ordCompl_of_dvd_not_dvd h hd.not_two_dvd_nat,
      fun h => ⟨h.trans (Nat.ordCompl_dvd n 2), Nat.not_even_iff_odd.1 fun e =>
        Nat.not_dvd_ordCompl Nat.prime_two hn.ne' (e.two_dvd.trans h)⟩⟩
  rw [← sum_filter,show n.divisors.filter Odd = (oddPart n).divisors by ext; simp [← key,hn.ne',ho]]
  exact_mod_cast Nat.sum_totient _

theorem finish : type_of% @OMA.S_oeis_a366562.main := by
  have form (n : ℕ) (hn : 1≤n) :
      a n = if n%2=1 then (n.totient : ℚ)*(-1)^n.primeFactors.card else 0 := by
    have h : n≠0 := by omega
    apply mul_left_cancel₀ (Nat.cast_ne_zero.2 h : (n : ℚ)≠0)
    rw [from_sequence n h,total_all,target]
    simp only [Nat.odd_iff]
    split_ifs <;> ring
  refine ⟨form,fun n hn => ?_,fun n hn => ?_,fun n hn => ?_,fun n => ?_⟩
  · rw [form n hn]
    rcases Nat.even_or_odd n with h | h
    · simp [Nat.even_iff.1 h,Nat.totient_two_mul_of_even h]
    · simp [Nat.odd_iff.1 h,Nat.totient_two_mul_of_odd h]; ring
  · rw [form n hn,moebius_oddPart n (by omega)]
    simp only [Nat.odd_iff]
    split <;> ring
  · rw [form (2*n) (by omega),if_neg (by omega)]
  · rw [form (2*n+1) (by omega),if_pos (by omega),mul_comm]

end SquareWeights

theorem OMA.solution : type_of% @OMA.S_oeis_a366562.main :=
  SquareWeights.finish

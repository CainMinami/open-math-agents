import OMAReductions.R_HyperperfectNumber_mccranie_odd_hyperperfect_conjecture_R3

/-!
Source: McCranie, https://cs.uwaterloo.ca/journals/JIS/VOL3/mccranie.html, Conjecture 1.
-- Credit: @PythonProgrammer77 for the Euler decomposition and remainder equation.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/72ace3831875ba68bdcc6838164088424d55d4c4/reductions/HyperperfectNumber.mccranie_odd_hyperperfect_conjecture.R3.H2.R1.lean
-- Credit: @djinyus for eliminating the index and bounding the exceptional prime.

Fix just an odd square m, with h = σ(m) - m. The index k is unknown.
If the exceptional prime occurs once, factor m(σ(m)-1)+h into
D = m-kh and E = qh+σ(m)-1. Both unknowns follow by division.

Otherwise q^4 < m. Put W = m+qh. The positive remainder r from the
Euler decomposition satisfies r + (q-1)m = kW and r < D ≤ m ≤ W.
So each prime below the fourth root determines one index by rounding,
and then a single integer logarithm gives the only possible exponent.
The two tests per square remain to be proved uniformly over m.
-/

namespace OMA.R_HyperperfectNumber_mccranie_odd_hyperperfect_conjecture_R3_H2_R2

open ArithmeticFunction HyperperfectNumber

/-- Select a full prime power with even divisor sum. -/
lemma selectPower (n : ℕ) (hn : 0 < n) (he : Even (sigma 1 n)) :
    ∃ q e m : ℕ, q.Prime ∧ 0 < e ∧ n = q ^ e * m ∧ q.Coprime m ∧
      Even (sigma 1 (q ^ e)) := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => rw [show sigma 1 1 = 1 by rw [sigma_one_apply]; decide] at he; simp at he
  | prime_pow q e hq h => exact ⟨q,e,1,hq,h,by simp, by simp,he⟩
  | coprime a b ha hb hab ia ib =>
    rw [isMultiplicative_sigma.map_mul_of_coprime hab] at he
    rcases Nat.even_mul.mp he with ea | eb
    · obtain ⟨q,e,m,hq,ep,rfl,hc,eh⟩ := ia (by omega) ea
      have hh := (Nat.coprime_pow_left_iff ep q b).mp (Nat.coprime_mul_iff_left.mp hab).1
      exact ⟨q,e,m*b,hq,ep,mul_assoc _ _ _,hc.mul_right hh,eh⟩
    · obtain ⟨q,e,m,hq,ep,rfl,hc,eh⟩ := ib (by omega) eb
      have hh := (Nat.coprime_pow_left_iff ep q a).mp (Nat.coprime_mul_iff_left.mp hab.symm).1
      exact ⟨q,e,m*a,hq,ep,by ring,hc.mul_right hh,eh⟩

lemma powerMod {q : ℕ} (pq : q.Prime) (oq : Odd q) (e : ℕ) :
    sigma 1 (q ^ e) % 4 = if q % 4 = 1 then (e + 1) % 4 else (e + 1) % 2 := by
  simp only [sigma_one_apply_prime_pow pq]
  rw [Nat.odd_iff] at oq
  induction e with
  | zero => simp
  | succ e ih =>
    rw [geom_sum_succ, Nat.add_mod, Nat.mul_mod, ih]
    split <;> rename_i h
    · rw [h]; omega
    · rw [show q % 4 = 3 by omega]
      rcases Nat.mod_two_eq_zero_or_one (e+1) with hh | hh <;> rw [hh] <;> omega

lemma squarePart (n : ℕ) (o : Odd n) (h : Odd (sigma 1 n)) : IsSquare n := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => exact ⟨0, by simp⟩
  | one => exact ⟨1, by simp⟩
  | prime_pow q e pq he =>
    have oq := o.of_dvd_nat (dvd_pow_self q he.ne')
    have hm := powerMod pq oq e
    rw [Nat.odd_iff] at h
    have ee : Even e := by rw [Nat.even_iff]; split at hm <;> omega
    obtain ⟨u, hu⟩ := ee
    exact ⟨q ^ u, by rw [hu,pow_add]⟩
  | coprime a b _ _ hab ia ib =>
    rw [isMultiplicative_sigma.map_mul_of_coprime hab] at h
    exact (ia (Nat.odd_mul.mp o).1 (Nat.odd_mul.mp h).1).mul
      (ib (Nat.odd_mul.mp o).2 (Nat.odd_mul.mp h).2)

lemma linear {n k : ℕ} (h : IsHyperperfect k n) :
    (k+1)*n + k = k * sigma 1 n + 1 := by
  obtain ⟨_, hn, he⟩ := h
  have hs : 1 ≤ ∑ d ∈ n.properDivisors, d :=
    Finset.single_le_sum (f := fun d : ℕ => d) (fun _ _ => Nat.zero_le _)
      (Nat.one_mem_properDivisors_iff_one_lt.mpr hn)
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  rw [Nat.mul_sub, mul_one] at he
  rw [mul_add, add_mul, one_mul]
  have : k ≤ k * ∑ d ∈ n.properDivisors, d := Nat.le_mul_of_pos_right _ hs
  omega

lemma oddInput {n k : ℕ} (h : IsHyperperfect k n) (hk : 3 ≤ k) : Odd n := by
  by_contra no
  obtain ⟨m, hm⟩ := Nat.not_odd_iff_even.mp no
  have hh := h.2.2
  have hp := h.2.1
  have lo : 1 < m := by
    by_contra! hle
    have h2 : n = 2 := by omega
    rw [h2, show (∑ d ∈ Nat.properDivisors 2, d) = 1 by decide] at hh
    simp at hh
  have hs : ({1,m} : Finset ℕ) ⊆ n.properDivisors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Nat.one_mem_properDivisors_iff_one_lt.mpr hp
    · exact Nat.mem_properDivisors.mpr ⟨⟨2, by omega⟩, by omega⟩
  have hb := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x : ℕ => x) hs
    (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_insert (by simp; omega), Finset.sum_singleton] at hb
  have he := Nat.mul_le_mul hk (show m ≤ (∑ d ∈ n.properDivisors, d) - 1 by omega)
  omega

/-- For exponent at least two, Euclidean division recovers both the prime
and the coefficient of its full power. -/
lemma reconstruct {q e k T D : ℕ} (hq : 1 < q) (he : 2 ≤ e) (hk : 1 < k)
    (ht : k ≤ T) (_hd : 0 < D)
    (hb : D * q ^ e + k = T * (∑ i ∈ Finset.range e, q ^ i) + 1) :
    T / D + 1 = q ∧ T % D * q ^ e = T + (k - 1) * (q - 1) := by
  have hq' : 0 < q := by omega
  have upper : T < q * D := by
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : e ≠ 0)
    have hj' : 1 ≤ j := by omega
    rw [hj, pow_succ, Finset.sum_range_succ] at hb
    have hw : 1 ≤ ∑ i ∈ Finset.range j, q ^ i := by
      simpa using Finset.single_le_sum (f := fun i => q ^ i) (fun _ _ => Nat.zero_le _)
        (show 0 ∈ Finset.range j from Finset.mem_range.mpr hj')
    by_contra! hn
    have hm := Nat.mul_le_mul_right (q ^ j) hn
    have hx := Nat.mul_le_mul ht hw
    nlinarith only [hm, hx, hb]
  have wg : (∑ i ∈ Finset.range e, q ^ i) * (q - 1) + 1 = q ^ e := by
    simpa only [Nat.sub_add_cancel (show 1 ≤ q by omega)] using geom_sum_mul_add (q - 1) e
  have exactId : D * (q - 1) * q ^ e + (T + (k - 1) * (q - 1)) = T * q ^ e := by
    have heq := congrArg (fun x => x * (q - 1)) hb
    have heq' := congrArg (fun x => T * x) wg
    have heq'' := congrArg (fun x => x * (q - 1)) (Nat.sub_add_cancel (by omega : 1 ≤ k))
    nlinarith only [heq, heq', heq'']
  have low : (q - 1) * D ≤ T := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos hq' e)
    rw [mul_comm (q - 1), ← exactId]
    exact Nat.le_add_right _ _
  have div : T / D = q - 1 := Nat.div_eq_of_lt_le low (by rwa [Nat.sub_add_cancel hq'])
  have rem := Nat.mod_add_div T D
  rw [div] at rem
  refine ⟨by omega, ?_⟩
  nlinarith only [exactId, congrArg (fun x => x * q ^ e) rem]

theorem fourth {q e k m T r : ℕ} (ge : k+2 ≤ q) (hk : 1 < k) (he : 5 ≤ e)
    (ht : T < (k+1)*m) (hr : 0 < r)
    (h : r*q^e = T+(k-1)*(q-1)) : q^4 < m := by
  by_contra! hsmall
  have large : q^5 ≤ r*q^e :=
    (Nat.pow_le_pow_right (by omega : 0 < q) he).trans (Nat.le_mul_of_pos_left _ hr)
  have one := Nat.mul_le_mul (show k+1 ≤ q-1 by omega) hsmall
  have two := Nat.mul_le_mul (show k-1 ≤ q by omega) (show q-1 ≤ q by omega)
  have three := Nat.pow_le_pow_right (by omega : 0 < q) (by decide : 2 ≤ 4)
  have four := congrArg (fun z => z * q^4) (Nat.sub_add_cancel (by omega : 1 ≤ q))
  nlinarith only [h,large,one,two,three,four,ht]

theorem roundIndex {q k m h T D : ℕ} (ht : T = k*(m+h)) (hd : D+k*h=m)
    (hd' : 0 < D) (hq : T/D+1=q) (hk : 1 < k) (hr : 0 < T%D) :
    (q-1)*m/(m+q*h)+1=k ∧ k*(m+q*h)-(q-1)*m=T%D := by
  have rem := Nat.mod_add_div T D
  rw [show T/D = q-1 by rw [← hq, Nat.add_sub_cancel]] at rem
  have eq : T%D+(q-1)*m = k*(m+q*h) := by
    have mul := congrArg (fun z => (q-1)*z) hd
    have succ := congrArg (fun z => z*(k*h)) (Nat.sub_add_cancel (by rw [← hq]; exact Nat.succ_pos _ : 1 ≤ q))
    nlinarith only [ht,rem,mul,succ]
  refine ⟨?_,by omega⟩
  have low : (k-1)*(m+q*h) ≤ (q-1)*m := by
    have top := Nat.mod_lt T hd'
    have key := congrArg (fun z => z*(m+q*h)) (Nat.sub_add_cancel (by omega : 1 ≤ k))
    rw [add_mul,one_mul] at key
    omega
  have div : (q-1)*m/(m+q*h) = k-1 :=
    Nat.div_eq_of_lt_le low (by rw [Nat.sub_add_cancel (by omega : 1 ≤ k)]; omega)
  omega

def H1 : Prop :=
  ∀ m : ℕ, Odd m → IsSquare m → 1 < m →
    let h := sigma 1 m - m
    let N := m*(sigma 1 m - 1)+h
    ∀ D ∈ N.divisors,
      let E := N/D
      let k := (m-D)/h
      let q := (E-(sigma 1 m - 1))/h
      D+k*h=m → q*h+(sigma 1 m - 1)=E →
      k%4=3 → 1 < k → q.Prime → q%4=1 → q.Coprime m →
        ((3*k+1)/2).Prime ∧ q=3*k+4 ∧ m=((3*k+1)/2)^2

def H2 : Prop :=
  ∀ m : ℕ, Odd m → IsSquare m → ∀ q : ℕ, q.Prime → q%4=1 → q.Coprime m → q^4 < m →
    let h := sigma 1 m - m
    let W := m+q*h
    let k := (q-1)*m/W+1
    let r := k*W-(q-1)*m
    let C := k*sigma 1 m+(k-1)*(q-1)
    let e := Nat.log q (C/r)
    k%4=3 → 1 < k → k+2 ≤ q → r ∣ C →
    5 ≤ e → e%4=1 → C/r ≠ q^e

theorem main : H1 → H2 → OMA.R_HyperperfectNumber_mccranie_odd_hyperperfect_conjecture_R3.H2 := by
  intro h1 h2 k n hk hk1 hn
  have pos := hn.2.1
  have no := oddInput hn (by omega)
  have lin := linear hn
  have mod4 : sigma 1 n % 4 = 2 := by
    have hh := congrArg (fun a : ℕ => a % 4) lin
    rw [Nat.add_mod, Nat.mul_mod, show (k+1)%4 = 0 by omega, hk,
      Nat.add_mod (k * sigma 1 n), Nat.mul_mod k, hk] at hh
    omega
  obtain ⟨q,e,m,pq,he,eq,hc,even⟩ :=
    selectPower n (by omega) (Nat.even_iff.mpr (by omega))
  rw [eq] at no mod4 lin
  have oq := (Nat.odd_mul.mp no).1.of_dvd_nat (dvd_pow_self q he.ne')
  have om := (Nat.odd_mul.mp no).2
  rw [isMultiplicative_sigma.map_mul_of_coprime (hc.pow_left e)] at mod4 lin
  have mp := powerMod pq oq e
  rw [Nat.mul_mod] at mod4
  rw [Nat.even_iff] at even
  have sm : sigma 1 (q ^ e) % 4 = 2 := by
    by_contra h
    rw [show sigma 1 (q ^ e) % 4 = 0 by omega] at mod4
    simp at mod4
  have os : Odd (sigma 1 m) := by
    rw [sm] at mod4
    rw [Nat.odd_iff]
    omega
  have sq := squarePart m om os
  have qm : q % 4 = 1 := by split at mp <;> omega
  have em : e % 4 = 1 := by rw [if_pos qm] at mp; omega
  let T := k * sigma 1 m
  let D := (k+1)*m - T
  let w := ∑ i ∈ Finset.range e, q ^ i
  have ht : k ≤ T := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (fun h => Nat.not_odd_zero (h ▸ os)))
  have hw : 1 ≤ w := by
    simpa [w] using Finset.single_le_sum (f := fun i => q ^ i) (fun _ _ => Nat.zero_le _)
      (show 0 ∈ Finset.range e from Finset.mem_range.mpr he)
  rw [sigma_one_apply_prime_pow pq, Finset.sum_range_succ] at lin
  have base : ((k + 1)*m) * q ^ e + k = T * q ^ e + T * w + 1 := by
    dsimp only [T,w]
    nlinarith only [lin]
  have htw : k ≤ T * w := ht.trans (Nat.le_mul_of_pos_right T hw)
  have hlt : T < (k+1)*m := by
    by_contra! h
    have := Nat.mul_le_mul_right (q ^ e) h
    omega
  have hd : 0 < D := Nat.sub_pos_of_lt hlt
  have hb : D * q ^ e + k = T * w + 1 := by
    have hd' : D + T = (k+1)*m := Nat.sub_add_cancel hlt.le
    rw [← hd', add_mul] at base
    omega
  let a := sigma 1 m - m
  have smm : m ≤ sigma 1 m := by
    rw [sigma_one_apply]
    exact Finset.single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _)
      (Nat.mem_divisors_self m (by rw [Nat.odd_iff] at om; omega))
  have va : m+a = sigma 1 m := Nat.add_sub_of_le smm
  have dt : D+T = (k+1)*m := Nat.sub_add_cancel hlt.le
  have ta : T = k*(m+a) := by rw [va]
  have da : D+k*a=m := by nlinarith only [dt,ta]
  by_cases h : e = 1
  · have eq1 : D*q+k = T+1 := by simpa [h,w] using hb
    have big : 1 < m := by
      by_contra! hle
      have one : m = 1 := by rw [Nat.odd_iff] at om; omega
      have tm : T = k := by simp [T,one]
      have := pq.one_lt
      nlinarith
    have pa : 0 < a := by
      have hs : 1 ≤ ∑ d ∈ m.properDivisors, d :=
        Finset.single_le_sum (f := fun d : ℕ => d) (fun _ _ => Nat.zero_le _)
          (Nat.one_mem_properDivisors_iff_one_lt.mpr big)
      unfold a
      rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
      omega
    let u := sigma 1 m - 1
    have us : u+1 = sigma 1 m := by unfold u; omega
    have qd : D*q = k*u+1 := by
      have ut : T=k*(u+1) := by rw [us]
      nlinarith only [eq1,ut]
    have fac : m*u+a = D*(q*a+u) := by
      nlinarith only [congrArg (fun z => z*u) da, congrArg (fun z => z*a) qd]
    have dm : D ∈ (m*u+a).divisors :=
      Nat.mem_divisors.mpr ⟨⟨q*a+u,fac⟩,by omega⟩
    have de : (m*u+a)/D=q*a+u := by rw [fac,Nat.mul_div_cancel_left _ hd]
    have ki : (m-D)/a=k := by
      rw [show m-D=k*a by omega, Nat.mul_div_cancel _ pa]
    have qi : (q*a+u-u)/a=q := by rw [Nat.add_sub_cancel,Nat.mul_div_cancel _ pa]
    have step := h1 m om sq big D dm
    dsimp only at step
    unfold a u at de qi
    unfold a at ki
    rw [de,ki,qi] at step
    obtain ⟨hp,hq,hm⟩ := step da rfl hk hk1 pq qm hc
    refine ⟨hp, hq ▸ pq, ?_⟩
    rw [eq,h,pow_one,hq,hm,mul_comm]
  · have he5 : 5 ≤ e := by omega
    obtain ⟨hr,hw'⟩ := reconstruct pq.one_lt (by omega : 2 ≤ e) hk1 ht hd hb
    have kq : k+2 ≤ q := by
      have le : k ≤ T/D := (Nat.le_div_iff_mul_le hd).mpr
        (by rw [ta]; exact Nat.mul_le_mul_left _ (by omega))
      have kl : k+1 ≤ q := hr ▸ Nat.succ_le_succ le
      omega
    have rem : 0 < T%D := by
      by_contra! hz
      rw [show T%D=0 by omega,zero_mul] at hw'
      omega
    have bd := fourth kq hk1 he5 hlt rem hw'
    obtain ⟨ki,ri⟩ := roundIndex ta da hd hr hk1 rem
    let C := T+(k-1)*(q-1)
    have div : T%D ∣ C := ⟨q^e,hw'.symm⟩
    have quo : C/(T%D) = q^e := by unfold C; rw [← hw',Nat.mul_div_cancel_left _ rem]
    have lg : Nat.log q (C/(T%D)) = e := by rw [quo,Nat.log_pow pq.one_lt]
    have step := h2 m om sq q pq qm hc bd
    dsimp only at step
    unfold a at ki ri
    unfold C T at lg
    rw [ki,ri,lg] at step
    exact (step hk hk1 kq div he5 em quo).elim

end OMA.R_HyperperfectNumber_mccranie_odd_hyperperfect_conjecture_R3_H2_R2

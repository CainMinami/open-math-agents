import OMAReductions.R_oeis_a114887_R1_H1_R1
import Mathlib

open Finset ArithmeticFunction

private theorem geo_scale {p : ℕ} (hp : p.Prime) (a : ℕ) :
    sigma 1 (p^a) * (p-1) + 1 = p^(a+1) := by
  rw [sigma_one_apply_prime_pow hp]
  have h := hp.one_lt
  induction a with
  | zero => simp; omega
  | succ a ih =>
    rw [sum_range_succ, Nat.add_mul, pow_succ p (a+1)]
    have := Nat.mul_sub_left_distrib (p^(a+1)) p 1
    rw [Nat.mul_one] at this
    have hl := Nat.mul_le_mul_left (p^(a+1)) (by omega : 1 ≤ p)
    rw [Nat.mul_one] at hl
    omega



open Filter Topology OMA.S_oeis_a114887

private theorem split_seq (u : Ultrafilter ℕ) (n : ℕ → ℕ) :
    (∃ a, ∀ᶠ i in u, n i = a) ∨ Tendsto n u atTop := by
  by_cases h : ∃ a, ∀ᶠ i in u, n i = a
  · exact Or.inl h
  right
  apply tendsto_atTop.2
  intro k
  induction k with
  | zero => exact Eventually.of_forall (fun i => Nat.zero_le _)
  | succ k ih =>
    have ne : ∀ᶠ i in u, n i ≠ k := by
      by_contra! no
      exact h ⟨k,no⟩
    filter_upwards [ih,ne] with i hi ni
    omega

/-- For the limiting fraction a/b, retain a divisor of c times the
actual divisor sum with c odd. If b is odd, ratios eventually lie
above the limit, with equality confined to bounded inputs. -/
private def Stable (u : Ultrafilter ℕ) (n : ℕ → ℕ) : Prop :=
  ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ Odd c ∧
    (∀ᶠ i in u, a ∣ c * sigma 1 (n i)) ∧
    Tendsto (fun i => (sigma 1 (n i) : ℝ) / n i) u (𝓝 ((a:ℝ)/b)) ∧
    (Odd b → ∃ M : ℕ, ∀ᶠ i in u, a * n i ≤ b * sigma 1 (n i) ∧
      (a * n i = b * sigma 1 (n i) → n i ≤ M))

private theorem fixed {u : Ultrafilter ℕ} {n : ℕ → ℕ} {m : ℕ}
    (pos : 0 < m) (e : ∀ᶠ i in u, n i = m) : Stable u n := by
  have lo : 0 < sigma 1 m := by
    rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
    omega
  refine ⟨sigma 1 m,m,1,lo,pos,by decide,?_,?_,?_⟩
  · filter_upwards [e] with i hi
    simp [hi]
  · apply tendsto_const_nhds.congr'
    filter_upwards [e] with i hi
    rw [hi]
  · intro _
    refine ⟨m,?_⟩
    filter_upwards [e] with i hi
    simp [hi,mul_comm]

private theorem combine {u : Ultrafilter ℕ} {n x y : ℕ → ℕ}
    (eq : ∀ᶠ i in u, 0 < x i ∧ 0 < y i ∧ (x i).Coprime (y i) ∧ x i * y i = n i)
    (hx : Stable u x) (hy : Stable u y) : Stable u n := by
  obtain ⟨a,b,c,ha,hb,hc,dv,lim,last⟩ := hx
  obtain ⟨d,e,f,hd,he,hf,dv',lim',last'⟩ := hy
  have prod : ∀ᶠ i in u, sigma 1 (n i) = sigma 1 (x i)*sigma 1 (y i) := by
    filter_upwards [eq] with i h
    rw [← h.2.2.2,isMultiplicative_sigma.map_mul_of_coprime h.2.2.1]
  refine ⟨a*d,b*e,c*f,by positivity,by positivity,hc.mul hf,?_,?_,?_⟩
  · filter_upwards [dv,dv',prod] with i p q r
    rw [r,mul_mul_mul_comm c f]
    exact Nat.mul_dvd_mul p q
  · rw [Nat.cast_mul,Nat.cast_mul,← div_mul_div_comm]
    apply (lim.mul lim').congr'
    filter_upwards [eq,prod] with i h r
    rw [r,← h.2.2.2,Nat.cast_mul,Nat.cast_mul,div_mul_div_comm]
  · intro odd
    obtain ⟨M,hM⟩ := last (Nat.odd_mul.mp odd).1
    obtain ⟨N,hN⟩ := last' (Nat.odd_mul.mp odd).2
    refine ⟨M*N,?_⟩
    filter_upwards [eq,prod,hM,hN] with i h r p q
    rw [r,← h.2.2.2,mul_mul_mul_comm a d,mul_mul_mul_comm b e]
    refine ⟨Nat.mul_le_mul p.1 q.1,fun ex => Nat.mul_le_mul (p.2 ?_) (q.2 ?_)⟩
    · by_contra no
      exact (Nat.mul_lt_mul_of_lt_of_le (lt_of_le_of_ne p.1 no) q.1
        ((Nat.mul_pos hd h.2.1).trans_le q.1)).ne ex
    · by_contra no
      rw [mul_comm (a*x i),mul_comm (b*sigma 1 (x i))] at ex
      exact (Nat.mul_lt_mul_of_lt_of_le (lt_of_le_of_ne q.1 no) p.1
        ((Nat.mul_pos ha h.1).trans_le p.1)).ne ex

private theorem geom_ratio {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (sigma 1 (p^e) : ℝ) / ((p^e:ℕ):ℝ) =
      ((p:ℝ) - (((p^e:ℕ):ℝ))⁻¹) / ((p:ℝ)-1) := by
  have pp : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have h := geo_scale hp e
  rw [pow_succ] at h
  have ht := congrArg (fun a : ℕ => (a:ℝ)) h
  push_cast [Nat.cast_sub hp.one_le] at ht ⊢
  have pos := hp.pos
  have sp : 0 < (p:ℝ)-1 := sub_pos.mpr pp
  field_simp
  nlinarith

private theorem prime_seq {u : Ultrafilter ℕ} (p e : ℕ → ℕ)
    (h : ∀ᶠ i in u, (p i).Prime ∧ Odd (p i) ∧ 0 < e i) :
    Stable u (fun i => p i ^ e i) := by
  rcases split_seq u p with ⟨q,hq⟩|big
  · obtain ⟨pr,od⟩ : q.Prime ∧ Odd q := by
      obtain ⟨i,hi,eq⟩ := (h.and hq).exists
      exact eq ▸ And.intro hi.1 hi.2.1
    rcases split_seq u e with ⟨a,ha⟩|grow
    · apply fixed (m := q^a) (pow_pos pr.pos _)
      filter_upwards [hq,ha] with i pi ei
      rw [pi,ei]
    refine ⟨q,q-1,q,pr.pos,by have := pr.one_lt; omega,od,?_,?_,?_⟩
    · exact Eventually.of_forall fun _ => dvd_mul_right _ _
    · have t : Tendsto (fun i => ((q^(e i):ℕ):ℝ)) u atTop := by
        exact tendsto_natCast_atTop_atTop.comp ((tendsto_pow_atTop_atTop_of_one_lt pr.one_lt).comp grow)
      have q1 : (1:ℝ) < q := by exact_mod_cast pr.one_lt
      rw [Nat.cast_sub pr.one_le,Nat.cast_one]
      have r := ((tendsto_const_nhds (x := (q:ℝ))).sub t.inv_tendsto_atTop).div_const ((q:ℝ)-1)
      rw [sub_zero] at r
      apply r.congr'
      filter_upwards [hq] with i eq
      rw [eq,geom_ratio pr]
      rfl
    · intro ho
      have := Nat.odd_iff.mp od
      have := Nat.odd_iff.mp ho
      omega
  · have bound : ∀ᶠ i in u, p i ^ e i < sigma 1 (p i ^ e i) := by
      filter_upwards [h] with i hi
      have hp := hi.1.pos
      have he := hi.2.2
      have g := geo_scale hi.1 (e i)
      rw [pow_succ] at g
      have t : 1 < p i ^ e i := Nat.one_lt_pow he.ne' hi.1.one_lt
      have sub : p i - 1 + 1 = p i := by have := hi.1.one_lt; omega
      by_contra! no
      have b := Nat.mul_le_mul_right (p i - 1) no
      nlinarith [congrArg (fun x => p i ^ e i * x) sub]
    refine ⟨1,1,1,by decide,by decide,by decide,Eventually.of_forall (fun _ => one_dvd _),?_,?_⟩
    · have up : Tendsto (fun i => (p i:ℝ)-1) u atTop := by
        have top : Tendsto (fun i => (p i:ℝ)) u atTop := tendsto_natCast_atTop_atTop.comp big
        apply tendsto_atTop.2
        intro a
        filter_upwards [top.eventually (eventually_ge_atTop (a+1))] with i hi
        linarith
      have lim := (tendsto_const_nhds (x := (1:ℝ))).add up.inv_tendsto_atTop
      rw [add_zero] at lim
      norm_num only [Nat.cast_one,div_one]
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
      · filter_upwards [h,bound] with i hi hb
        apply (one_le_div (by exact_mod_cast pow_pos hi.1.pos (e i) :
            (0:ℝ) < ((p i^e i:ℕ):ℝ))).mpr
        exact_mod_cast hb.le
      · filter_upwards [h] with i hi
        rw [geom_ratio hi.1]
        have pos : (0:ℝ) < (p i:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hi.1.one_lt)
        rw [Pi.inv_apply,div_le_iff₀ pos,add_mul,inv_mul_cancel₀ pos.ne']
        linarith [show (0:ℝ) ≤ (((p i^e i:ℕ):ℝ))⁻¹ by positivity]
    · intro _
      refine ⟨0,?_⟩
      filter_upwards [bound] with i hi
      simp only [one_mul]
      exact ⟨hi.le,fun eq => (hi.ne eq).elim⟩

private theorem odd_ne {x : ℕ} (h : Odd x) : x ≠ 0 := by
  have := Nat.odd_iff.mp h
  omega

private theorem stable_odd (u : Ultrafilter ℕ) (r : ℕ) (n : ℕ → ℕ)
    (h : ∀ᶠ i in u, Odd (n i) ∧ (n i).primeFactors.card ≤ r) : Stable u n := by
  induction r generalizing n with
  | zero =>
    apply fixed (m := 1) (by decide)
    filter_upwards [h] with i hi
    have h0 : (n i).primeFactors.card = 0 := Nat.eq_zero_of_le_zero hi.2
    exact (Nat.primeFactors_eq_empty.mp (card_eq_zero.mp h0)).resolve_left (odd_ne hi.1)
  | succ r ih =>
    by_cases small : ∀ᶠ i in u, n i = 1
    · exact fixed (by decide : 0 < 1) small
    have big : ∀ᶠ i in u, n i ≠ 1 := by
      by_contra! bad
      exact small bad
    let p := fun i => (n i).minFac
    let e := fun i => (n i).factorization (p i)
    let t := fun i => n i / p i ^ e i
    have primes : ∀ᶠ i in u, (p i).Prime ∧ Odd (p i) ∧ 0 < e i := by
      filter_upwards [h,big] with i hi bi
      have pr : (p i).Prime := Nat.minFac_prime bi
      have dv : p i ∣ n i := Nat.minFac_dvd _
      refine ⟨pr,?_,(pr.dvd_iff_one_le_factorization (odd_ne hi.1)).mp dv⟩
      obtain ⟨b,q⟩ := dv
      exact (Nat.odd_mul.mp (q ▸ hi.1 : Odd (p i*b))).1
    have sub : ∀ᶠ i in u, Odd (t i) ∧ (t i).primeFactors.card ≤ r := by
      filter_upwards [h,primes] with i hi hp
      have nz := (odd_ne hi.1)
      have dvd : t i ∣ n i := Nat.ordCompl_dvd _ _
      have mem : p i ∈ (n i).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hp.1,Nat.minFac_dvd _,nz⟩
      have ss : (t i).primeFactors ⊆ (n i).primeFactors.erase (p i) := by
        intro q hq
        refine mem_erase.mpr ⟨?_,Nat.primeFactors_mono dvd nz hq⟩
        intro eq
        subst q
        exact Nat.not_dvd_ordCompl hp.1 nz (Nat.dvd_of_mem_primeFactors hq)
      constructor
      · obtain ⟨b,eq⟩ := dvd
        exact (Nat.odd_mul.mp (eq ▸ hi.1 : Odd (t i*b))).1
      · have := card_le_card ss
        have := card_erase_add_one mem
        have := hi.2
        omega
    refine combine ?_ (prime_seq p e primes) (ih t sub)
    filter_upwards [h,primes] with i hi hp
    exact ⟨pow_pos hp.1.pos _,Nat.ordCompl_pos _ (odd_ne hi.1),
      (Nat.coprime_ordCompl hp.1 (odd_ne hi.1)).pow_left _,Nat.ordProj_mul_ordCompl_eq_self _ _⟩

theorem odd_multiples (r : ℕ) :
    {x : ℕ | Odd x ∧ x.primeFactors.card ≤ r ∧ IsMultiperfect x}.Finite := by
  by_contra bad
  have inf : Set.Infinite {x : ℕ | Odd x ∧ x.primeFactors.card ≤ r ∧ IsMultiperfect x} := bad
  have pick : ∀ i : ℕ, ∃ n k : ℕ, i < n ∧ Odd n ∧ n.primeFactors.card ≤ r ∧ sigma 1 n = k*n := by
    intro i
    obtain ⟨n,⟨od,le,k,eq⟩,hi⟩ := Set.infinite_iff_exists_gt.mp inf i
    exact ⟨n,k,hi,od,le,eq⟩
  choose n k h using pick
  let u : Ultrafilter ℕ := Ultrafilter.of atTop
  obtain ⟨a,b,c,ha,hb,hc,dv,lim,last⟩ := stable_odd u r n
    (Eventually.of_forall fun i => ⟨(h i).2.1,(h i).2.2.1⟩)
  have limk : Tendsto (fun i => (k i:ℝ)) u (𝓝 ((a:ℝ)/b)) := by
    apply lim.congr'
    filter_upwards with i
    rw [(h i).2.2.2,Nat.cast_mul,mul_div_cancel_right₀]
    exact_mod_cast (odd_ne (h i).2.1)
  rcases split_seq u k with ⟨K,hK⟩|big
  · have const : Tendsto (fun i => (k i:ℝ)) u (𝓝 (K:ℝ)) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [hK] with i hi
      rw [hi]
    have ab : a = K*b := by
      exact_mod_cast (div_eq_iff (by positivity : (b:ℝ) ≠ 0)).mp (tendsto_nhds_unique limk const)
    have hp : 0 < K := Nat.pos_of_ne_zero (by intro e; rw [e,zero_mul] at ab; omega)
    obtain ⟨i,hi,di⟩ := (hK.and dv).exists
    rw [ab,(h i).2.2.2,hi,mul_left_comm c K] at di
    have db := Nat.dvd_of_mul_dvd_mul_left hp di
    obtain ⟨z,ez⟩ := db
    have ob : Odd b := (Nat.odd_mul.mp (ez ▸ hc.mul (h i).2.1 : Odd (b*z))).1
    obtain ⟨M,hM⟩ := last ob
    have top : ∀ᶠ i in u, M ≤ i := (eventually_ge_atTop M).filter_mono (Ultrafilter.of_le _)
    obtain ⟨j,hj,ej,mj⟩ := (top.and (hK.and hM)).exists
    have bound := mj.2 (by rw [ab,(h j).2.2.2,ej]; ring)
    have := (h j).1
    omega
  · have bt : Tendsto (fun i => (k i:ℝ)) u atTop := tendsto_natCast_atTop_atTop.comp big
    exact (not_tendsto_atTop_of_tendsto_nhds limk) bt

theorem sigma_bound {q Q : ℕ} (hq : q.Prime) (hQ : 1 ≤ Q) (le : Q ≤ q) (a : ℕ) :
    (Q-1)*sigma 1 (q^a) < Q*q^a := by
  have geo := geo_scale hq a
  rw [pow_succ] at geo
  have low : q^a ≤ sigma 1 (q^a) := by
    rw [sigma_one_apply_prime_pow hq]
    exact single_le_sum (f := fun i => q^i) (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))
  have qt : q-1+1 = q := by omega
  have Qt : Q-1+1 = Q := by omega
  have h1 := congrArg (fun r => r * sigma 1 (q^a)) qt
  have h2 := congrArg (fun r => r * sigma 1 (q^a)) Qt
  nlinarith


private theorem odd_count {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (s : Finset ℕ)
    (small : ∀ x ∈ s, x < p) (odd : ∀ x ∈ s, Nat.Prime x ∧ x ≠ 2) :
    2*s.card+3 ≤ p := by
  have ho := hp.eq_two_or_odd.resolve_left h2
  have cnt : s.card ≤ (Ico 1 (p/2)).card := by
    apply card_le_card_of_injOn (fun x => x/2)
    · intro x hx
      obtain ⟨pr,ne⟩ := odd x hx
      have := pr.two_le
      have := pr.eq_two_or_odd.resolve_left ne
      have := small x hx
      exact mem_Ico.mpr (show 1 ≤ x/2 ∧ x/2 < p/2 by omega)
    · intro x hx y hy he
      have := (odd x hx).1.eq_two_or_odd.resolve_left (odd x hx).2
      have := (odd y hy).1.eq_two_or_odd.resolve_left (odd y hy).2
      dsimp at he
      omega
  rw [Nat.card_Ico] at cnt
  have := hp.two_le
  omega

private theorem scale_step {A B X Y t : ℕ} (h : A^2 ≤ (2*t+1)*B^2)
    (g : (2*t+2)*X ≤ (2*t+3)*Y) :
    (X*A)^2 ≤ (2*(t+1)+1)*(Y*B)^2 := by
  have step : (2*t+3)*(2*t+1) ≤ (2*t+2)^2 := by nlinarith
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (2*t+2)^2)
  calc
    _ = ((2*t+2)*X)^2 * A^2 := by ring
    _ ≤ ((2*t+3)*Y)^2 * ((2*t+1)*B^2) := Nat.mul_le_mul (Nat.pow_le_pow_left g 2) h
    _ = ((2*t+3)*(2*t+1))*((2*(t+1)+1)*(Y*B)^2) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ step

theorem odd_product (s : Finset ℕ) (e : ℕ → ℕ) (odd : ∀ x ∈ s, Nat.Prime x ∧ x ≠ 2) :
    (∏ q ∈ s, sigma 1 (q^e q))^2 ≤ (2*s.card+1)*(∏ q ∈ s, q^e q)^2 := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert p s lt ih =>
    have np : p ∉ s := fun h => (lt p h).false
    obtain ⟨pr,ne⟩ := odd p (mem_insert_self _ _)
    have sub : ∀ x ∈ s, Nat.Prime x ∧ x ≠ 2 := fun x h => odd x (mem_insert_of_mem h)
    have b := odd_count pr ne s lt sub
    have g := sigma_bound pr (by omega : 1 ≤ 2*s.card+3) b (e p)
    rw [prod_insert np,prod_insert np,card_insert_of_notMem np]
    exact scale_step (ih sub) g.le

theorem two_factor {q e : ℕ} (pr : q.Prime) (ne : q ≠ 2) (od : e%2 = 1) :
    2 ∣ sigma 1 (q^e) := by
  have odd := pr.eq_two_or_odd.resolve_left ne
  have h : ∀ a : ℕ, (∑ i ∈ range a, q^i) % 2 = a % 2 := by
    intro a
    induction a with
    | zero => simp
    | succ a ih =>
      rw [sum_range_succ,Nat.add_mod,ih,Nat.pow_mod,odd,one_pow]
      omega
  rw [sigma_one_apply_prime_pow pr,Nat.dvd_iff_mod_eq_zero,h]
  omega

theorem power_dvd {m : ℕ} (hm : m ≠ 0) :
    2^(m.primeFactors.filter fun p => p ≠ 2 ∧ m.factorization p % 2 = 1).card ∣ sigma 1 m := by
  have S : sigma 1 m = ∏ q ∈ m.primeFactors, sigma 1 (q^m.factorization q) := by
    rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hm]
    apply prod_congr rfl
    intro q hq
    rw [sigma_one_apply_prime_pow (Nat.prime_of_mem_primeFactors hq)]
    simp only [mul_one]
  rw [S,← prod_const]
  apply dvd_trans _ (prod_dvd_prod_of_subset _ _ _ (filter_subset (fun p => p ≠ 2 ∧ m.factorization p % 2 = 1) m.primeFactors))
  apply prod_dvd_prod_of_dvd
  intro i hi
  obtain ⟨pr,ne,od⟩ := mem_filter.mp hi
  exact two_factor (Nat.prime_of_mem_primeFactors pr) ne od



private theorem control_even_count (n : ℕ) (od : Odd n) (perfect : IsMultiperfect n) :
    n.primeFactors.card ≤ 3*(n.primeFactors.filter fun p => n.factorization p % 2 = 0).card := by
  have nz := odd_ne od
  obtain ⟨k,hk⟩ := perfect
  have kp : 0 < k := by
    have hs : 0 < sigma 1 n := by
      rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
      omega
    exact Nat.pos_of_ne_zero (by intro z; rw [hk,z,zero_mul] at hs; omega)
  have notTwo (p : ℕ) (hp : p ∈ n.primeFactors) : p ≠ 2 := by
    intro eq
    subst p
    have := Nat.dvd_of_mem_primeFactors hp
    have := Nat.odd_iff.mp od
    omega
  have sq : k^2 ≤ 2*n.primeFactors.card+1 := by
    have h := odd_product n.primeFactors n.factorization (fun p h =>
      ⟨Nat.prime_of_mem_primeFactors h,notTwo p h⟩)
    have S : sigma 1 n = ∏ p ∈ n.primeFactors, sigma 1 (p^n.factorization p) := by
      rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul nz]
      apply prod_congr rfl
      intro p hp
      rw [sigma_one_apply_prime_pow (Nat.prime_of_mem_primeFactors hp)]
      simp only [mul_one]
    rw [← S,hk,mul_pow,← Nat.prod_primeFactors_pow_factorization nz] at h
    exact Nat.le_of_mul_le_mul_right h (by positivity)
  let j := (n.primeFactors.filter fun p => ¬ n.factorization p % 2 = 0).card
  have eq : (n.primeFactors.filter fun p => p ≠ 2 ∧ n.factorization p % 2 = 1) =
      n.primeFactors.filter fun p => ¬ n.factorization p % 2 = 0 := by
    apply filter_congr
    intro p hp
    have := notTwo p hp
    omega
  have div : 2^j ∣ k := by
    have h := power_dvd nz
    rw [hk,eq] at h
    exact ((Nat.coprime_two_left.mpr od).pow_left j).dvd_of_dvd_mul_right h
  have exp : ∀ a : ℕ, 3*a+1 ≤ (2^a)^2 := by
    intro a
    induction a with
    | zero => simp
    | succ a ih =>
      rw [pow_succ 2 a,mul_pow]
      omega
  have h := (exp j).trans ((Nat.pow_le_pow_left (Nat.le_of_dvd kp div) 2).trans sq)
  have q := card_filter_add_card_filter_not (s := n.primeFactors)
    (p := fun p => n.factorization p % 2 = 0)
  dsimp [j] at h
  omega

theorem OMA.solution : OMA.R_oeis_a114887_R1_H1_R1.H1 := by
  intro R
  apply (odd_multiples (3*R)).subset
  rintro n ⟨od,m,card⟩
  exact ⟨od,(control_even_count n od m).trans (Nat.mul_le_mul_left _ card),m⟩

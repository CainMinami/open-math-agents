import OMAReductions.R_oeis_a013597_R1

/-! A local bound for the higher prime powers in the second Chebyshev
function. At a power of two, prime divisors of the endpoint exponent
are unavailable even when the interval starts exactly at a perfect power. -/

namespace OMA.R_oeis_a013597_R1_H2_R1

open Finset ArithmeticFunction OMA.S_oeis_a013597

lemma separated_powers (X L r u v : ℕ) (hl : L^2 ≤ X) (hx : 0 < X)
    (hr : 2 ≤ r) (hu : X ≤ u^r) (hv : v^r ≤ X + L) : v ≤ u := by
  by_contra! h
  have up : 0 < u := by
    by_contra! h0
    rw [show u = 0 by omega, zero_pow (by omega : r ≠ 0)] at hu
    omega
  have e : u^(r-1) * u = u^r := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have e' : v^(r-1) * v = v^r := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have ht : L ≤ u^(r-1) := by
    apply (Nat.pow_le_pow_iff_left (by decide : (2 : ℕ) ≠ 0)).mp
    rw [← pow_mul]
    exact (hl.trans hu).trans (Nat.pow_le_pow_right up (by omega))
  have hgap : u^r + L < v^r := by
    calc
      _ ≤ u^(r-1) * (u+1) := by rw [mul_add, mul_one, e]; omega
      _ ≤ u^(r-1) * v := Nat.mul_le_mul_left _ h
      _ < v^(r-1) * v :=
        Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left h (by omega)) (by omega)
      _ = _ := e'
  omega

lemma unique_power {X L r u v : ℕ} (hl : L^2 ≤ X) (hx : 0 < X)
    (hr : 2 ≤ r) (hu : X ≤ u^r ∧ u^r ≤ X + L) (hv : X ≤ v^r ∧ v^r ≤ X + L) :
    u = v :=
  le_antisymm (separated_powers X L r v u hl hx hr hv.1 hu.2)
    (separated_powers X L r u v hl hx hr hu.1 hv.2)

lemma exponent_range {n L b r : ℕ} (hl : L^2 ≤ 2^n) (hl' : L < 2^n)
    (hr : r.Prime) (hb : 2^n < b^r ∧ b^r ≤ 2^n + L) :
    ¬ r ∣ n ∧ 3*r ≤ 2*n+1 := by
  have htop : b^r < 2^(n+1) := by rw [pow_succ]; omega
  constructor
  · rintro ⟨k, hk⟩
    have he : (2^k)^r = (2 : ℕ)^n := by rw [← pow_mul, mul_comm k, ← hk]
    have h := separated_powers (2^n) L r (2^k) b hl (by positivity) hr.two_le he.ge hb.2
    have h' := Nat.pow_le_pow_left h r
    omega
  have h3 : 3 ≤ b := by
    by_contra! hc
    have hle : r ≤ n := by
      by_contra! h
      have h2 : 2 ≤ b := by
        by_contra! hu
        have h1 := Nat.pow_le_pow_left (show b ≤ 1 by omega) r
        rw [one_pow] at h1
        have := Nat.one_le_pow n 2 (by decide)
        omega
      have hh := (Nat.pow_le_pow_right (by decide : 0 < 2) h).trans
        (Nat.pow_le_pow_left h2 r)
      omega
    have hh := (Nat.pow_le_pow_left (show b ≤ 2 by omega) r).trans
      (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
    omega
  have cmp : (2 : ℕ)^(3*r) < 2^((n+1)*2) := by
    rw [pow_mul, pow_mul]
    calc
      _ ≤ (b^2)^r := Nat.pow_le_pow_left (by nlinarith) _
      _ = (b^r)^2 := by rw [← pow_mul, ← pow_mul, mul_comm r]
      _ < _ := Nat.pow_lt_pow_left htop (by decide)
  by_contra! bad
  exact (not_le.mpr cmp) (Nat.pow_le_pow_right (by decide) (by omega))

lemma charge_power {n L x : ℕ} (hl : L^2 ≤ 2^n) (hl' : L < 2^n)
    (hx : x ∈ Ioc (2^n) (2^n+L)) (hc : ¬x.Prime) (hv : Λ x ≠ 0) :
    ∃ r : ℕ, (r.Prime ∧ ¬ r ∣ n ∧ 3*r ≤ 2*n+1) ∧ (∃ b : ℕ, b^r = x) ∧
      Λ x ≤ Real.log ((2^n+L : ℕ) : ℝ) / r := by
  obtain ⟨p,k,hp,hk,e⟩ := (isPrimePow_nat_iff x).mp (vonMangoldt_ne_zero_iff.mp hv)
  have kn : k ≠ 1 := by rintro rfl; rw [pow_one] at e; exact hc (e ▸ hp)
  obtain ⟨r,hr,t,ht⟩ := Nat.exists_prime_and_dvd kn
  have eq : (p^t)^r = x := by rw [← pow_mul, mul_comm t, ← ht, e]
  have hu := mem_Ioc.mp hx
  obtain ⟨nd,bound⟩ := exponent_range hl hl' hr (b := p^t) (by rwa [eq])
  refine ⟨r, ⟨hr,nd,bound⟩, ⟨_,eq⟩, ?_⟩
  have rp : (0 : ℝ) < r := by exact_mod_cast hr.pos
  have pp : 0 < p^t := pow_pos hp.pos _
  have top : ((p^t : ℕ) : ℝ)^r ≤ ((2^n+L : ℕ) : ℝ) := by
    exact_mod_cast eq.le.trans hu.2
  have hlog := Real.log_le_log (by positivity) top
  rw [Real.log_pow] at hlog
  apply (le_div_iff₀ rp).mpr
  rw [mul_comm, ← eq, vonMangoldt_apply_pow hr.ne_zero]
  exact (mul_le_mul_of_nonneg_left vonMangoldt_le_log rp.le).trans hlog

/-- A local estimate independent of any assertion about the presence of primes.
Only prime exponents which do not divide n can contribute. -/
theorem higher_power_mass (n L : ℕ) (hl : L^2 ≤ 2^n) (hl' : L < 2^n) :
    (∑ x ∈ (Ioc (2^n) (2^n+L)).filter (fun x : ℕ => ¬ x.Prime), Λ x) ≤
      ∑ r ∈ (range (2*n+2)).filter (fun r => r.Prime ∧ ¬r ∣ n ∧ 3*r ≤ 2*n+1),
        Real.log ((2^n+L : ℕ) : ℝ) / r := by
  classical
  let I := (Ioc (2^n) (2^n+L)).filter (fun x : ℕ => ¬ x.Prime)
  let T := I.filter fun x => Λ x ≠ 0
  let P := (range (2*n+2)).filter (fun r => r.Prime ∧ ¬r ∣ n ∧ 3*r ≤ 2*n+1)
  let w := fun r : ℕ => Real.log ((2^n+L : ℕ) : ℝ) / r
  have charge (x : ℕ) (h : x ∈ T) :
      ∃ r ∈ P, (∃ b : ℕ, b^r = x) ∧ Λ x ≤ w r := by
    obtain ⟨hi,hv⟩ := mem_filter.mp h
    obtain ⟨u,v⟩ := mem_filter.mp hi
    obtain ⟨r,hr,e,hw⟩ := charge_power hl hl' u v hv
    exact ⟨r,mem_filter.mpr ⟨mem_range.mpr (by omega),hr⟩,e,hw⟩
  choose! f hf he hw using charge
  have hinj : Set.InjOn f ↑T := by
    intro x hx y hy eq
    have hr := (mem_filter.mp (hf x hx)).2.1
    obtain ⟨u,hu⟩ := he x hx
    obtain ⟨v,hv⟩ := he y hy
    rw [← eq] at hv
    have inI (z) (hz : z ∈ T) : 2^n < z ∧ z ≤ 2^n+L :=
      mem_Ioc.mp (mem_filter.mp (mem_filter.mp hz).1).1
    have huv := unique_power (u := u) (v := v) hl (by positivity) hr.two_le
      (by rw [hu]; exact ⟨(inI x hx).1.le,(inI x hx).2⟩)
      (by rw [hv]; exact ⟨(inI y hy).1.le,(inI y hy).2⟩)
    rw [← hu, ← hv, huv]
  have hs : T.image f ⊆ P := by
    intro r hr
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hr
    exact hf x hx
  calc
    _ = ∑ x ∈ T, Λ x := (sum_filter_of_ne (p := fun x => Λ x ≠ 0)
      (s := I) (f := fun x => Λ x) (fun _ _ h => h)).symm
    _ ≤ ∑ x ∈ T, w (f x) := sum_le_sum hw
    _ = ∑ r ∈ T.image f, w r := (sum_image hinj).symm
    _ ≤ ∑ r ∈ P, w r := by
      apply sum_le_sum_of_subset_of_nonneg hs
      intro r _ _
      have htop : 1 ≤ 2^n + L := by
        have := Nat.one_le_pow n 2 (by decide)
        omega
      exact div_nonneg (Real.log_nonneg (by exact_mod_cast htop)) (by positivity)

lemma reciprocal_band (k : ℕ) (hk : 1 ≤ k) :
    (∑ p ∈ Ioc (2^k) (2^(k+1)), if Nat.Prime p then (p : ℝ)⁻¹ else 0) ≤
      4 * (k : ℝ)⁻¹ := by
  let X := (2 : ℕ)^k
  let Y := (2 : ℕ)^(k+1)
  have hx : 0 < (X : ℝ) := by unfold X; positivity
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have kp : 0 < (k : ℝ) := by exact_mod_cast hk
  let A := (X : ℝ) * k * Real.log 2
  have ap : 0 < A := by unfold A; positivity
  apply le_of_mul_le_mul_left _ ap
  rw [← sum_filter, mul_sum]
  calc
    _ ≤ ∑ p ∈ (Ioc X Y).filter Nat.Prime, Real.log (p : ℝ) := by
      refine sum_le_sum fun p hp => ?_
      have le := (mem_Ioc.mp (mem_filter.mp hp).1).1
      have e : (X : ℝ) ≤ p := by exact_mod_cast le.le
      have lp := Real.log_le_log hx e
      have hlog : Real.log (X : ℝ) = k * Real.log 2 := by
        unfold X
        rw [Nat.cast_pow, Real.log_pow]
        norm_num
      have pp : 0 < (p : ℝ) := hx.trans_le e
      rw [← div_eq_mul_inv, div_le_iff₀ pp]
      change (X : ℝ) * k * Real.log 2 ≤ _
      rw [mul_assoc, ← hlog, mul_comm (Real.log (p : ℝ))]
      exact mul_le_mul e lp (by rw [hlog]; positivity) pp.le
    _ ≤ Chebyshev.theta (Y : ℝ) := by
      rw [Chebyshev.theta, Nat.floor_natCast]
      apply sum_le_sum_of_subset_of_nonneg
      · exact filter_subset_filter _ (Ioc_subset_Ioc (Nat.zero_le _) le_rfl)
      exact fun p _ _ => Real.log_natCast_nonneg p
    _ ≤ Real.log 4 * (Y : ℝ) := Chebyshev.theta_le_log4_mul_x (by positivity)
    _ = A * (4 * (k : ℝ)⁻¹) := by
      have ey : (Y : ℝ) = (X : ℝ) * 2 := by
        unfold Y X
        exact_mod_cast pow_succ (2 : ℕ) k
      have elog : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2^2 by norm_num, Real.log_pow]
        norm_num
      unfold A
      rw [ey, elog]
      field_simp
      norm_num

lemma reciprocal_blocks (m : ℕ) :
    (∑ p ∈ Ioc 1 (2^(m+1)), if Nat.Prime p then (p : ℝ)⁻¹ else 0) ≤
      1/2 + 4 * (harmonic m : ℝ) := by
  induction m with
  | zero =>
    rw [show Ioc 1 ((2 : ℕ)^(0+1)) = {2} by decide]
    norm_num [harmonic]
  | succ m ih =>
    have h := sum_Ioc_consecutive (fun p : ℕ => if p.Prime then (p : ℝ)⁻¹ else 0)
      (show 1 ≤ (2 : ℕ)^(m+1) from Nat.one_le_pow _ _ (by decide))
      (show (2 : ℕ)^(m+1) ≤ 2^(m+1+1) from Nat.pow_le_pow_right (by decide) (by omega))
    rw [← h, harmonic_succ]
    push_cast
    have hb := reciprocal_band (m+1) (by omega)
    push_cast at hb
    linarith

/-- An explicit O(log U log log n) upper bound for the local error,
where U = 2^n + L. -/
theorem higher_power_mass_uniform (n L : ℕ) (hl : L^2 ≤ 2^n) (hl' : L < 2^n) :
    (∑ x ∈ (Ioc (2^n) (2^n+L)).filter (fun x : ℕ => ¬ x.Prime), Λ x) ≤
      Real.log ((2^n+L : ℕ) : ℝ) * (1/2 + 4 * (1 + Real.log (Nat.log 2 n))) := by
  apply (higher_power_mass n L hl hl').trans
  simp_rw [div_eq_mul_inv]
  rw [← mul_sum]
  have ht : (1 : ℝ) ≤ ((2^n+L : ℕ) : ℝ) := by
    exact_mod_cast (Nat.one_le_pow n 2 (by decide)).trans (Nat.le_add_right _ L)
  apply mul_le_mul_of_nonneg_left _ (Real.log_nonneg ht)
  have h := reciprocal_blocks (Nat.log 2 n)
  rw [← sum_filter] at h
  refine le_trans ?_ (h.trans ?_)
  · apply sum_le_sum_of_subset_of_nonneg
    · intro p hp
      obtain ⟨_,pr,_,bound⟩ := mem_filter.mp hp
      have hb := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨pr.one_lt, by omega⟩,pr⟩
    exact fun p _ _ => by positivity
  · linarith [harmonic_le_one_add_log (Nat.log 2 n)]

lemma lcm_jump (X L : ℕ) :
    Real.log ((X+L).lcmUpto : ℝ) - Real.log (X.lcmUpto : ℝ) =
      ∑ x ∈ Ioc X (X+L), Λ x := by
  rw [← Chebyshev.psi_eq_log_lcmUpto, ← Chebyshev.psi_eq_log_lcmUpto]
  simp only [Chebyshev.psi, Nat.floor_natCast]
  have h := sum_Ioc_consecutive (fun x => Λ x) (Nat.zero_le X) (Nat.le_add_right X L)
  linarith

lemma interval_length (n : ℕ) (hn : 16 ≤ n) :
    ((n^2-1)/2)^2 ≤ 2^n ∧ (n^2-1)/2 < 2^n := by
  have h : n^4 ≤ 2^n := by
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
      have h1 : (8 * (n+1)) ^ 4 ≤ (9*n)^4 := Nat.pow_le_pow_left (by omega) _
      rw [mul_pow, mul_pow] at h1
      rw [pow_succ 2]
      omega
  have hh : n^2 ≤ n^4 := Nat.pow_le_pow_right (by omega) (by decide)
  constructor
  · exact (Nat.pow_le_pow_left (show (n^2-1)/2 ≤ n^2 by omega) 2).trans
      (by rw [← pow_mul]; exact h)
  · have h1 : 1 ≤ n^2 := one_le_pow₀ (by omega)
    omega

lemma witness_iff (n : ℕ) (hn : 1 < n) :
    2 * a n < n^2 ↔ ∃ p ∈ Ioc (2^n) (2^n+(n^2-1)/2), Nat.Prime p := by
  obtain ⟨q,hq,hqp⟩ := Nat.exists_infinite_primes (2^n+1)
  have h : 2^n < nextprime (2^n) ∧ (nextprime (2^n)).Prime :=
    Nat.sInf_mem (s := {p : ℕ | 2^n < p ∧ p.Prime}) ⟨q,hq,hqp⟩
  unfold a
  have hn2 : 1 ≤ n^2 := one_le_pow₀ (by omega)
  constructor
  · intro ha
    exact ⟨_,mem_Ioc.mpr ⟨h.1,by omega⟩,h.2⟩
  rintro ⟨p,hp,hprime⟩
  obtain ⟨u,v⟩ := mem_Ioc.mp hp
  have le : nextprime (2^n) ≤ p :=
    Nat.sInf_le (s := {p : ℕ | 2^n < p ∧ p.Prime}) ⟨u,hprime⟩
  omega

set_option maxHeartbeats 1600000 in
lemma small_indices (n : ℕ) (hn : 1 < n) (hs : n ≤ 24) : 2 * a n < n^2 := by
  apply (witness_iff n hn).mpr
  interval_cases n
  · exact ⟨5, by decide, by norm_num⟩
  · exact ⟨11, by decide, by norm_num⟩
  · exact ⟨17, by decide, by norm_num⟩
  · exact ⟨37, by decide, by norm_num⟩
  · exact ⟨67, by decide, by norm_num⟩
  · exact ⟨131, by decide, by norm_num⟩
  · exact ⟨257, by decide, by norm_num⟩
  · exact ⟨521, by decide, by norm_num⟩
  · exact ⟨1031, by decide, by norm_num⟩
  · exact ⟨2053, by decide, by norm_num⟩
  · exact ⟨4099, by decide, by norm_num⟩
  · exact ⟨8209, by decide, by norm_num⟩
  · exact ⟨16411, by decide, by norm_num⟩
  · exact ⟨32771, by decide, by norm_num⟩
  · exact ⟨65537, by decide, by norm_num⟩
  · exact ⟨131101, by decide, by norm_num⟩
  · exact ⟨262147, by decide, by norm_num⟩
  · exact ⟨524309, by decide, by norm_num⟩
  · exact ⟨1048583, by decide, by norm_num⟩
  · exact ⟨2097169, by decide, by norm_num⟩
  · exact ⟨4194319, by decide, by norm_num⟩
  · exact ⟨8388617, by decide, by norm_num⟩
  · exact ⟨16777259, by decide, by norm_num⟩

/-- Local upper bound for the log LCM gain, with the prime count isolated. -/
def H1 : Prop :=
  ∀ n L : ℕ, L^2 ≤ 2^n → L < 2^n →
    Real.log ((2^n+L : ℕ).lcmUpto : ℝ) - Real.log ((2^n : ℕ).lcmUpto : ℝ) ≤
      (((Ioc (2^n) (2^n+L)).filter Nat.Prime).card : ℝ) * Real.log ((2^n+L : ℕ) : ℝ) +
      ∑ r ∈ (range (2*n+2)).filter (fun r => r.Prime ∧ ¬r ∣ n ∧ 3*r ≤ 2*n+1),
        Real.log ((2^n+L : ℕ) : ℝ) / r

/-- The remaining lower estimate is for jumps in log LCM alone. -/
def H2 : Prop :=
  ∀ n : ℕ, 25 ≤ n →
    let L := (n^2-1)/2
    (∑ r ∈ (range (2*n+2)).filter (fun r => r.Prime ∧ ¬r ∣ n ∧ 3*r ≤ 2*n+1),
        Real.log ((2^n+L : ℕ) : ℝ) / r) <
      Real.log ((2^n+L : ℕ).lcmUpto : ℝ) - Real.log ((2^n : ℕ).lcmUpto : ℝ)

theorem count_transfer : H1 := by
  intro n L hl hl'
  let I := Ioc (2^n) (2^n+L)
  let U := Real.log ((2^n+L : ℕ) : ℝ)
  have hpr : (∑ x ∈ I.filter Nat.Prime, Λ x) ≤ ((I.filter Nat.Prime).card : ℝ) * U := by
    calc
      _ ≤ ∑ _x ∈ I.filter Nat.Prime, U := by
        apply sum_le_sum
        intro x hx
        obtain ⟨hi, hp⟩ := mem_filter.mp hx
        rw [vonMangoldt_apply_prime hp]
        apply Real.log_le_log
        · exact_mod_cast hp.pos
        · exact_mod_cast (mem_Ioc.mp hi).2
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  rw [lcm_jump, ← sum_filter_add_sum_filter_not _ Nat.Prime]
  exact add_le_add hpr (higher_power_mass n L hl hl')

theorem main : H1 → H2 → OMA.R_oeis_a013597_R1.H2 := by
  intro h1 h2 n hn
  by_cases hs : n ≤ 24
  · exact small_indices n hn hs
  apply (witness_iff n hn).mpr
  let L := (n^2-1)/2
  obtain ⟨hl,hl'⟩ := interval_length n (by omega)
  have upper := h1 n L hl hl'
  have lower := h2 n (by omega)
  by_contra! empty
  have he : ((Ioc (2^n) (2^n+L)).filter Nat.Prime) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro p hp
    exact empty p (mem_filter.mp hp).1 (mem_filter.mp hp).2
  rw [he,card_empty,Nat.cast_zero,zero_mul,zero_add] at upper
  exact (not_lt.mpr upper) lower

end OMA.R_oeis_a013597_R1_H2_R1


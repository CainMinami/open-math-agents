import OMAReductions.R_oeis_a059455_R1
import Mathlib

/-!
# A059455, R1.H2 via two weighted sums

Remove the sieve condition on one of the three forms. On the remaining
two-form sifted set compare its von Mangoldt mass and a balanced divisor
convolution. A bad survivor has two distinct prime factors, each above
N^(2/5), so both orders contribute to the convolution.
-/
-- Credit: @kumagi
namespace OMA.R_oeis_a059455_R1_H2_R1
open Finset ArithmeticFunction Filter
open scoped ArithmeticFunction

lemma form_bounds {N q a : ℕ} (hq : q ∈ Ico N (2*N))
    (ha : a ∈ ({1,2,4} : Finset ℕ)) :
    N ≤ a*q+(a-1) ∧ a*q+(a-1) ≤ 8*N := by
  obtain ⟨l,u⟩ := mem_Ico.mp hq
  simp only [mem_insert, mem_singleton] at ha
  rcases ha with rfl | rfl | rfl <;> omega

lemma no_three {N x : ℕ} (hN : 32768 < N) (hr : N^2 < x.minFac^5) : ¬3 ∣ x := by
  intro hd
  have := Nat.pow_le_pow_left (Nat.minFac_le_of_dvd (by decide) hd) 5
  have h := Nat.pow_le_pow_left (show 16 ≤ N by omega) 2
  omega

lemma residue {N q : ℕ} (hN : 32768 < N)
    (hr : N^2 < q.minFac^5 ∧ N^2 < (2*q+1).minFac^5 ∧ N^2 < (4*q+3).minFac^5)
    (a : ℕ) (ha : a ∈ ({1,2,4} : Finset ℕ)) :
    (a*q+(a-1)) % 3 = 2 := by
  have h := no_three hN hr.1
  have g := no_three hN hr.2.1
  simp only [mem_insert, mem_singleton] at ha
  have qr : q%3 = 2 := by
    by_contra ne
    have rem : q%3 ≠ 0 := fun e => h (Nat.dvd_of_mod_eq_zero e)
    exact g ⟨2*(q/3)+1, by omega⟩
  have e : a*q+(a-1) = 3*(a*(q/3)+(a-1))+2 := by
    rcases ha with rfl|rfl|rfl <;> omega
  rw [e, Nat.mul_add_mod]

lemma cubic {N p : ℕ} (hN : 32768 < N) (hr : N^2 < p^5) : 8*N < p^3 := by
  by_contra! h
  have h₁ := Nat.pow_lt_pow_left hr (show 3 ≠ 0 by decide)
  have h₂ := Nat.pow_le_pow_left h 5
  have h₃ := Nat.mul_le_mul_right (N^5) hN.le
  nlinarith only [h₁,h₂,h₃]

lemma nonsquare {x : ℕ} (hx : x % 3 = 2) (p : ℕ) : x ≠ p*p := by
  rintro rfl
  rw [Nat.mul_mod] at hx
  have := Nat.mod_lt p (show 0 < 3 by decide)
  interval_cases p % 3 <;> norm_num at hx

lemma split_bad {N x : ℕ} (hN : 32768 < N) (_lo : N ≤ x) (hi : x ≤ 8*N)
    (rough : N^2 < x.minFac^5) (res : x % 3 = 2) (bad : x.minFac^2 ≤ x) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≠ r ∧ x = p*r ∧ N^2 < p^5 ∧ N^2 < r^5 := by
  let p := x.minFac
  let r := x / p
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have e : x = p*r := (Nat.mul_div_cancel' (Nat.minFac_dvd x)).symm
  have lp : 2 ≤ p := hp.two_le
  have lr : p ≤ r := by
    apply Nat.le_of_mul_le_mul_left _ hp.pos
    rw [← e, ← sq]
    exact bad
  have hr : r.Prime := by
    by_contra h
    have hs := Nat.minFac_sq_le_self (show 0 < r by omega) h
    have hd : r.minFac ∣ x := (Nat.minFac_dvd r).trans (dvd_of_mul_left_eq _ e.symm)
    have le : p ≤ r.minFac := Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : r ≠ 1)).two_le hd
    have small := (Nat.pow_le_pow_left le 2).trans hs
    have hu := Nat.mul_le_mul_left p small
    have big : 8*N < p^3 := cubic hN rough
    rw [pow_succ'] at big
    omega
  have ne : p ≠ r := fun eq => nonsquare res p (by rw [e,eq])
  exact ⟨p,r,hp,hr,ne,e,rough,lt_of_lt_of_le rough (Nat.pow_le_pow_left lr 5)⟩

lemma log_cut {N p : ℕ} (hN : 1 ≤ N) (h : N^2 < p^5) :
    2 * Real.log N ≤ 5 * Real.log p := by
  have cmp : (N:ℝ)^2 ≤ (p:ℝ)^5 := by exact_mod_cast h.le
  have n : (0:ℝ) < N := by exact_mod_cast hN
  have hh := Real.log_le_log (by positivity) cmp
  rw [Real.log_pow, Real.log_pow] at hh
  norm_num at hh
  exact hh

lemma pair_cost {N p r : ℕ} (hN : 1 ≤ N) (hp : p.Prime) (hr : r.Prime)
    (lo : N ≤ p*r) (sp : N^2 < p^5) (sr : N^2 < r^5) :
    6 * (Real.log N)^2 ≤ 25 * (Real.log p * Real.log r) := by
  have n : (1:ℝ) ≤ N := by exact_mod_cast hN
  have lp : (0:ℝ) < p := by exact_mod_cast hp.pos
  have lr : (0:ℝ) < r := by exact_mod_cast hr.pos
  have e := Real.log_le_log (by linarith : (0:ℝ) < N)
    (show (N:ℝ) ≤ (p:ℝ)*r by exact_mod_cast lo)
  rw [Real.log_mul lp.ne' lr.ne'] at e
  have a := sub_nonneg.mpr (log_cut hN sp)
  have b := sub_nonneg.mpr (log_cut hN sr)
  nlinarith only [mul_nonneg a b, mul_le_mul_of_nonneg_left e (Real.log_nonneg n)]

lemma charge {N x p r : ℕ} (hN : 1 ≤ N) (lo : N ≤ x)
    (hp : p.Prime) (hr : r.Prime) (ne : p ≠ r) (eq : x = p*r)
    (sp : N^2 < p^5) (sr : N^2 < r^5) :
    12 * (Real.log N)^2 ≤ 25 *
      ∑ d ∈ x.divisors with N^2 < d^5 ∧ N^2 < (x/d)^5, Λ d * Λ (x/d) := by
  have ep := Nat.div_eq_of_eq_mul_right hp.pos eq
  have er := Nat.div_eq_of_eq_mul_left hr.pos eq
  have nz : x ≠ 0 := by omega
  have sub : ({p,r} : Finset ℕ) ⊆
      x.divisors.filter (fun d => N^2 < d^5 ∧ N^2 < (x/d)^5) := by
    intro d hd
    simp only [mem_insert,mem_singleton] at hd
    rcases hd with rfl|rfl
    · exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨⟨r,eq⟩,nz⟩,sp,by rwa [ep]⟩
    · exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨⟨p,by rw [eq,mul_comm]⟩,nz⟩,sr,by rwa [er]⟩
  have le := sum_le_sum_of_subset_of_nonneg (f := fun d => Λ d * Λ (x/d)) sub
    (fun _ _ _ => mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg)
  rw [sum_pair ne,ep,er,vonMangoldt_apply_prime hp,vonMangoldt_apply_prime hr] at le
  linarith [pair_cost hN hp hr (eq ▸ lo : N ≤ p*r) sp sr]

-- Credit: @kumagi
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/429301 (same author's separated lemma)
lemma separated {x y : ℕ} (px : IsPrimePow x) (py : IsPrimePow y)
    (eq : x.minFac = y.minFac) (lt : x < y) : 2*x ≤ y := by
  obtain ⟨a, _, _, ha⟩ := (isPrimePow_nat_iff_bounded_log_minFac x).mp px
  obtain ⟨b, _, _, hb⟩ := (isPrimePow_nat_iff_bounded_log_minFac y).mp py
  rw [eq] at ha
  have hp := Nat.minFac_prime (show y ≠ 1 by rintro rfl; exact not_isPrimePow_one py)
  have ab : a < b := by
    by_contra! h
    have := Nat.pow_le_pow_right hp.pos h
    omega
  calc
    2*x ≤ y.minFac*x := Nat.mul_le_mul_right _ hp.two_le
    _ = y.minFac^(a+1) := by rw [ha, pow_succ, mul_comm]
    _ ≤ y.minFac^b := Nat.pow_le_pow_right hp.pos ab
    _ = y := hb.symm

lemma power_count {N a : ℕ} (hN : 32768 < N) (ha : a ∈ ({1,2,4} : Finset ℕ))
    (F : ℕ → ℕ) (hf : ∀ q, F q = a*q+(a-1)) (D : Finset ℕ)
    (hD : ∀ q ∈ D, q ∈ Ico N (2*N) ∧ IsPrimePow (F q) ∧ ¬ (F q).Prime) :
    D.card ≤ Nat.sqrt (8*N) := by
  have one (q r : ℕ) (hq : q ∈ D) (hr : r ∈ D)
      (eq : (F q).minFac = (F r).minFac) : ¬q < r := by
    intro lt
    obtain ⟨ql,qu⟩ := mem_Ico.mp (hD q hq).1
    obtain ⟨rl,ru⟩ := mem_Ico.mp (hD r hr).1
    have sep := separated (hD q hq).2.1 (hD r hr).2.1 eq
    rw [hf,hf] at sep
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl|rfl <;> omega
  have inj : Set.InjOn (fun q => (F q).minFac) (D : Set ℕ) := by
    intro q hq r hr eq
    exact le_antisymm (le_of_not_gt (one r q hr hq eq.symm)) (le_of_not_gt (one q r hq hr eq))
  have maps : Set.MapsTo (fun q => (F q).minFac) (D : Set ℕ) (Ioc 0 (Nat.sqrt (8*N)) : Finset ℕ) := by
    intro q hq
    obtain ⟨hm,_,np⟩ := hD _ hq
    obtain ⟨lo,hi⟩ := form_bounds hm ha
    rw [← hf] at lo hi
    apply mem_Ioc.mpr
    refine ⟨Nat.minFac_pos _,Nat.le_sqrt.mpr ?_⟩
    rw [← sq]
    exact (Nat.minFac_sq_le_self (by omega) np).trans hi
  simpa using card_le_card_of_injOn _ maps inj

lemma negligible : ∀ᶠ N : ℕ in atTop,
    20 * (Real.log N)^3 * (Nat.sqrt (8*N) : ℝ) ≤ N := by
  have h := (isLittleO_log_rpow_rpow_atTop (6:ℕ) (show (0:ℝ) < 1 by norm_num)).def
    (show (0:ℝ) < 1/3200 by norm_num)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with N hN
  simp only [Real.rpow_natCast,Real.rpow_one,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) N)] at hN
  have hlog : 3200 * (Real.log N)^6 ≤ N := by linarith [le_abs_self (Real.log N ^ 6)]
  have hs : (Nat.sqrt (8*N) : ℝ) ^ 2 ≤ 8*N := by
    rw [sq]
    exact_mod_cast Nat.sqrt_le (8*N)
  have hp := mul_le_mul hlog hs (sq_nonneg _) (Nat.cast_nonneg _)
  by_contra! gt
  nlinarith only [hp, pow_lt_pow_left₀ gt (Nat.cast_nonneg _) (by decide : 2 ≠ 0)]

lemma mangoldt_mass {N a : ℕ} (hN : 32768 < N) (ha : a ∈ ({1,2,4} : Finset ℕ))
    (F : ℕ → ℕ) (hf : ∀ q, F q = a*q+(a-1)) (B : Finset ℕ) (sub : B ⊆ Ico N (2*N)) :
    ∑ q ∈ B, Λ (F q) ≤
      (((B.filter fun q => (F q).Prime).card : ℝ) + Nat.sqrt (8*N)) * Real.log (8*N) := by
  let P := B.filter fun q => (F q).Prime
  let D := B.filter fun q => IsPrimePow (F q) ∧ ¬(F q).Prime
  let U := B.filter fun q => IsPrimePow (F q)
  have hd : D.card ≤ Nat.sqrt (8*N) := by
    apply power_count hN ha F hf
    intro q h
    exact ⟨sub (mem_filter.mp h).1,(mem_filter.mp h).2⟩
  have incl : U ⊆ P ∪ D := by
    intro q h
    obtain ⟨hq,pow⟩ := mem_filter.mp h
    by_cases hp : (F q).Prime
    · exact mem_union_left _ (mem_filter.mpr ⟨hq,hp⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hq,pow,hp⟩)
  have hc : U.card ≤ P.card + Nat.sqrt (8*N) :=
    (card_le_card incl).trans ((card_union_le _ _).trans (Nat.add_le_add_left hd _))
  have n : (1:ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  calc
    _ = ∑ q ∈ U, Λ (F q) := by
      symm
      exact sum_subset (filter_subset _ _) fun q h nh =>
        vonMangoldt_eq_zero_iff.mpr fun he => nh (mem_filter.mpr ⟨h,he⟩)
    _ ≤ ∑ _q ∈ U, Real.log (8*N) := by
      apply sum_le_sum
      intro q hq
      obtain ⟨l,u⟩ := form_bounds (sub (mem_filter.mp hq).1) ha
      rw [← hf] at l u
      exact vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast (by omega : 0 < F q))
        (by exact_mod_cast u))
    _ = (U.card : ℝ) * Real.log (8*N) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (Real.log_nonneg (by linarith))

lemma compare_counts {N L U E G R V T : ℝ}
    (n : 0 ≤ N) (l : 0 < L) (u : 0 < U)
    (lower : 28*N*U ≤ 5*L^3*V) (upper : 50*L*T ≤ 57*N)
    (mass : V ≤ (G+R)*U) (err : 20*L^3*R ≤ N) (cost : E*(12*L^2) ≤ 25*T) :
    7*E ≤ 3*G := by
  have raw : 28*N ≤ 5*L^3*(G+R) := by
    apply le_of_mul_le_mul_right _ u
    linarith only [lower,mul_le_mul_of_nonneg_left mass (show 0 ≤ 5*L^3 by positivity)]
  have good : 111*N ≤ 20*L^3*G := by linarith only [raw,err]
  have bad : 24*L^3*E ≤ 57*N := by
    linarith only [upper,mul_le_mul_of_nonneg_left cost l.le]
  apply le_of_mul_le_mul_left _ (show 0 < L^3 by positivity)
  linarith only [good,bad,n]

lemma still_rough {N x : ℕ} (hN : 32768 < N) (lo : N ≤ x) (hp : x.Prime) :
    N^2 < x.minFac^5 := by
  rw [hp.minFac_eq]
  have h : 1 < x := by omega
  exact (Nat.pow_le_pow_left lo 2).trans_lt (pow_lt_pow_right₀ h (by decide))

lemma all_forms {N q : ℕ} (hr : N^2 < q.minFac^5 ∧ N^2 < (2*q+1).minFac^5 ∧
      N^2 < (4*q+3).minFac^5) (a : ℕ) (ha : a ∈ ({1,2,4} : Finset ℕ)) :
    N^2 < (a*q+(a-1)).minFac^5 := by
  simp only [mem_insert,mem_singleton] at ha
  rcases ha with rfl|rfl|rfl
  · simpa using hr.1
  · exact hr.2.1
  · exact hr.2.2

/-- First moment after removing the sieve on the chosen form. -/
def H1 : Prop :=
  let F := fun a q : ℕ => a*q+(a-1)
  ∃ M : ℕ, ∀ N : ℕ, M < N → ∀ a ∈ ({1,2,4} : Finset ℕ),
    let B := (Ico N (2*N)).filter fun q =>
      ∀ b ∈ ({1,2,4} : Finset ℕ), b ≠ a → N^2 < (F b q).minFac^5
    28*N*Real.log (8*N) ≤ 5*(Real.log N)^3 * ∑ q ∈ B, Λ (F a q)

/-- Balanced von Mangoldt convolution over the same two-form sieve. -/
def H2 : Prop :=
  let F := fun a q : ℕ => a*q+(a-1)
  ∃ M : ℕ, ∀ N : ℕ, M < N → ∀ a ∈ ({1,2,4} : Finset ℕ),
    let B := (Ico N (2*N)).filter fun q =>
      ∀ b ∈ ({1,2,4} : Finset ℕ), b ≠ a → N^2 < (F b q).minFac^5
    50*Real.log N * (∑ q ∈ B,
      ∑ d ∈ (F a q).divisors with N^2 < d^5 ∧ N^2 < (F a q/d)^5,
        Λ d * Λ (F a q/d)) ≤ 57*N

/-- The first estimate alone also gives the size condition in the parent reduction. -/
lemma abundance (h : H1) : OMA.R_oeis_a059455_R1.H1 := by
  obtain ⟨M,hM⟩ := h
  obtain ⟨R,hR⟩ := eventually_atTop.mp negligible
  intro b
  let N := M+R+b+32769
  have hN : 32768 < N := by unfold N; omega
  let A := (Ico N (2*N)).filter fun q =>
    N^2 < q.minFac^5 ∧ N^2 < (2*q+1).minFac^5 ∧ N^2 < (4*q+3).minFac^5
  let F := fun a q : ℕ => a*q+(a-1)
  let B := (Ico N (2*N)).filter fun q =>
    ∀ a ∈ ({1,2,4} : Finset ℕ), a ≠ 1 → N^2 < (F a q).minFac^5
  let G := B.filter fun q => (F 1 q).Prime
  have sub : G ⊆ A := by
    intro q hq
    obtain ⟨hb,hp⟩ := mem_filter.mp hq
    obtain ⟨hi,hh⟩ := mem_filter.mp hb
    have prime : q.Prime := by simpa [F] using hp
    exact mem_filter.mpr ⟨hi,still_rough hN (mem_Ico.mp hi).1 prime,
      hh 2 (by decide) (by decide),hh 4 (by decide) (by decide)⟩
  have ha : 1 ∈ ({1,2,4} : Finset ℕ) := by decide
  have mass := mangoldt_mass hN ha (F 1) (fun _ => rfl) B (filter_subset _ _)
  have big : (1:ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have L := Real.log_pos big
  have U := Real.log_pos (show (1:ℝ) < 8*N by linarith)
  have low : 28*(N:ℝ)*Real.log (8*N) ≤ 5*(Real.log N)^3 * ∑ q ∈ B, Λ (F 1 q) :=
    hM N (by unfold N; omega) 1 ha
  have raw : 28*(N:ℝ) ≤ 5*(Real.log N)^3*((G.card:ℝ) + Nat.sqrt (8*N)) := by
    apply le_of_mul_le_mul_right _ U
    change (∑ q ∈ B, Λ (F 1 q)) ≤ ((G.card : ℝ) + Nat.sqrt (8*N))*Real.log (8*N) at mass
    linarith only [low,mul_le_mul_of_nonneg_left mass (show 0 ≤ 5*(Real.log N)^3 by positivity)]
  refine ⟨N, by unfold N; omega, ?_⟩
  change N ≤ A.card^2
  by_contra! small
  have g : G.card ≤ Nat.sqrt (8*N) := by
    apply (card_le_card sub).trans
    apply Nat.le_sqrt.mpr
    rw [← sq]
    omega
  have g' : (G.card:ℝ) ≤ Nat.sqrt (8*N) := by exact_mod_cast g
  have err := hR N (by unfold N; omega)
  linarith only [raw,big,err,mul_le_mul_of_nonneg_left g' (show 0 ≤ (Real.log N)^3 by positivity)]
theorem main : H1 → H2 → OMA.R_oeis_a059455_R1.H2 := by
  rintro ⟨M,hM⟩ ⟨K,hK⟩
  obtain ⟨R,hR⟩ := eventually_atTop.mp negligible
  refine ⟨M+K+R+32768, ?_⟩
  intro N hn
  let A := (Ico N (2*N)).filter fun q =>
    N^2 < q.minFac^5 ∧ N^2 < (2*q+1).minFac^5 ∧ N^2 < (4*q+3).minFac^5
  let F := fun a q : ℕ => a*q+(a-1)
  change ∀ a ∈ ({1,2,4} : Finset ℕ),
    10 * (A.filter fun q => (F a q).minFac^2 ≤ F a q).card ≤ 3 * A.card
  intro a ha
  let B := (Ico N (2*N)).filter fun q =>
    ∀ b ∈ ({1,2,4} : Finset ℕ), b ≠ a → N^2 < (F b q).minFac^5
  let G := B.filter fun q => (F a q).Prime
  let E := A.filter fun q => (F a q).minFac^2 ≤ F a q
  let T := fun q => ∑ d ∈ (F a q).divisors with N^2 < d^5 ∧ N^2 < (F a q/d)^5,
    Λ d * Λ (F a q/d)
  have hN : 32768 < N := by omega
  have big : (1:ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have good (q : ℕ) (h : q ∈ G) : q ∈ A ∧ ¬ (F a q).minFac^2 ≤ F a q := by
    obtain ⟨hb,prime⟩ := mem_filter.mp h
    obtain ⟨hq,others⟩ := mem_filter.mp hb
    have each (b : ℕ) (h : b ∈ ({1,2,4} : Finset ℕ)) : N^2 < (F b q).minFac^5 := by
      by_cases eq : b = a
      · subst b
        exact still_rough hN (form_bounds hq ha).1 prime
      · exact others b h eq
    refine ⟨mem_filter.mpr ⟨hq, ?_, each 2 (by decide), each 4 (by decide)⟩, ?_⟩
    · simpa [F] using each 1 (by decide)
    · rw [prime.minFac_eq]
      exact not_le.mpr (by nlinarith [prime.two_le])
  have size : E.card + G.card ≤ A.card := by
    have dis : Disjoint E G := disjoint_left.mpr fun q he hg =>
      (good q hg).2 (mem_filter.mp he).2
    rw [← card_union_of_disjoint dis]
    exact card_le_card (union_subset (filter_subset _ _) (fun _ h => (good _ h).1))
  have eb : E ⊆ B := by
    intro q he
    obtain ⟨hq,hr⟩ := mem_filter.mp (mem_filter.mp he).1
    exact mem_filter.mpr ⟨hq, fun b h _ => all_forms hr b h⟩
  have cost : (E.card : ℝ)*(12*(Real.log N)^2) ≤ 25 * ∑ q ∈ B, T q := by
    calc
      _ = ∑ _q ∈ E, 12*(Real.log N)^2 := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ q ∈ E, 25*T q := by
        apply sum_le_sum
        intro q h
        obtain ⟨hA,hbad⟩ := mem_filter.mp h
        obtain ⟨hq,hr⟩ := mem_filter.mp hA
        obtain ⟨lo,hi⟩ := form_bounds hq ha
        obtain ⟨p,r,hp,hr',ne,eq,sp,sr⟩ := split_bad hN lo hi (all_forms hr a ha)
          (residue hN hr a ha) hbad
        exact charge (by omega : 1 ≤ N) lo hp hr' ne eq sp sr
      _ ≤ _ := by
        rw [← mul_sum]
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact sum_le_sum_of_subset_of_nonneg eb fun q _ _ =>
          sum_nonneg fun d _ => mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg
  have mass := mangoldt_mass hN ha (F a) (fun _ => rfl) B (filter_subset _ _)
  have ineq : 7*(E.card : ℝ) ≤ 3*G.card :=
    compare_counts (Nat.cast_nonneg N) (Real.log_pos big)
      (Real.log_pos (show (1:ℝ) < 8*N by linarith))
      (hM N (by omega) a ha) (hK N (by omega) a ha) mass (hR N (by omega)) cost
  have result : 7*E.card ≤ 3*G.card := by exact_mod_cast ineq
  change 10*E.card ≤ 3*A.card
  omega

end OMA.R_oeis_a059455_R1_H2_R1


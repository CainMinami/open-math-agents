import FormalConjectures.OEIS.«245212»
import Mathlib

-- Reduction OeisA245212.conjecture.R3 of Difference between $n \tau(n)$ and $\sum_{d \mid n, d < n} d \tau(d)$
-- Credit: @vovakirdan
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# The reciprocal sum of the A245212 exceptions and an exact factor test

Write F(b) for the weighted divisor sum and T(b)=b tau(b).
A fresh prime occurring once is recovered from a linear equation.
Two fresh primes give a hyperbola. Complete the product and search
only the smaller divisor x of a fixed integer M. The residual tests
use powerful cofactors for zero or one fresh prime and arbitrary
cofactors for the two-prime test. Both implications are proved.

An independent unconditional estimate: the sum of 1/n over all
possible exceptions is at most 1. Group by the second-largest prime.
Each new layer of the truncated sum over smooth integers absorbs
the cost of all possible larger prime powers, and the unused even
threshold makes the upper bounds telescope. If some prime factor
exceeds 2m, the total reciprocal mass is at most 4/sqrt(2m).
-/

namespace OMA.R_OeisA245212_conjecture_R3

open Filter Topology Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma

/- Source: reductions/OeisA245212.conjecture.R1.H2.R1.lean, building
on project PRs 488 and 1048. We reuse the prime-base uniqueness
theorem and its divisor-sum helpers, with local names. -/
lemma moment_function :
    ∃ F : ArithmeticFunction ℕ, F.IsMultiplicative ∧
      ∀ n, F n = ∑ d ∈ n.divisors, d*d.divisors.card := by
  refine ⟨(ArithmeticFunction.id.pmul (σ 0))*ArithmeticFunction.zeta,
    (isMultiplicative_id.pmul isMultiplicative_sigma).mul isMultiplicative_zeta, ?_⟩
  intro n
  rw [ArithmeticFunction.mul_zeta_apply]
  simp only [pmul_apply, id_apply, sigma_zero_apply]

lemma moment_mul (u v : ℕ) (hc : u.Coprime v) :
    (∑ d ∈ (u*v).divisors, d*d.divisors.card) =
      (∑ d ∈ u.divisors, d*d.divisors.card)*(∑ d ∈ v.divisors, d*d.divisors.card) := by
  obtain ⟨F,hF,h⟩ := moment_function
  simpa only [h] using hF.map_mul_of_coprime hc

lemma moment_at_power (p e : ℕ) (hp : p.Prime) :
    (∑ d ∈ (p^e).divisors, d*d.divisors.card) = ∑ j ∈ range (e+1), p^j*(j+1) := by
  rw [Nat.sum_divisors_prime_pow hp]
  simp only [Nat.divisors_prime_pow hp, card_map, card_range]

lemma moment_nonzero (n : ℕ) (hn : n ≠ 0) :
    (∑ d ∈ n.divisors, d*d.divisors.card) ≠ 0 := by
  apply Nat.ne_of_gt
  apply sum_pos' (fun _ _ => Nat.zero_le _)
  exact ⟨1, Nat.one_mem_divisors.mpr hn, by simp⟩

lemma equality_nat (n : ℕ) (hn : n ≠ 0) :
    OeisA245212.a n = (σ 1 n : ℤ) ↔
      (∑ d ∈ n.divisors, d*d.divisors.card) + σ 1 n = 2 * n * n.divisors.card := by
  have hs : (∑ d ∈ n.divisors, d*d.divisors.card) =
      n*n.divisors.card + ∑ d ∈ n.properDivisors, d*d.divisors.card := by
    calc
      _ = ∑ d ∈ insert n n.properDivisors, d*d.divisors.card := by rw [Nat.insert_self_properDivisors hn]
      _ = _ := sum_insert Nat.self_notMem_properDivisors
  rw [hs]
  unfold OeisA245212.a
  constructor
  · intro h
    zify
    linarith
  · intro h
    zify at h
    linarith

lemma at_power_product (p e b : ℕ) (hp : p.Prime) (hb : b ≠ 0) (hc : p.Coprime b) :
    OeisA245212.a (p^e*b) = (σ 1 (p^e*b) : ℤ) ↔
      (∑ j ∈ range (e+1), ((j+1)*(∑ d ∈ b.divisors, d*d.divisors.card)+σ 1 b)*p^j) =
        (2*b*(e+1)*b.divisors.card)*p^e := by
  have hc' := hc.pow_left e
  rw [equality_nat _ (Nat.mul_ne_zero (pow_ne_zero _ hp.ne_zero) hb),
    moment_mul _ _ hc', moment_at_power _ _ hp, isMultiplicative_sigma.map_mul_of_coprime hc',
    sigma_apply_prime_pow hp, hc'.card_divisors_mul, Nat.divisors_prime_pow hp, card_map, card_range]
  simp only [mul_one]
  have split : (∑ j ∈ range (e+1), ((j+1)*(∑ d ∈ b.divisors, d*d.divisors.card)+σ 1 b)*p^j) =
      (∑ j ∈ range (e+1), p^j*(j+1))*(∑ d ∈ b.divisors, d*d.divisors.card) +
        (∑ j ∈ range (e+1), p^j)*σ 1 b := by
    rw [sum_mul, sum_mul, ← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    ring
  rw [split]
  ring_nf

lemma cross_weighted (f : ℕ → ℕ) (hf : 0 < f 0) (p q : ℕ)
    (hp : 0 < p) (hpq : p < q) (e : ℕ) :
    (∑ j ∈ range (e+1), f j*q^j)*p^e ≤ (∑ j ∈ range (e+1), f j*p^j)*q^e ∧
    (0 < e → (∑ j ∈ range (e+1), f j*q^j)*p^e < (∑ j ∈ range (e+1), f j*p^j)*q^e) := by
  induction e with
  | zero => simp
  | succ e ih =>
    have hpos : 0 < (∑ j ∈ range (e+1), f j*p^j)*q^e := Nat.mul_pos
      (sum_pos' (fun _ _ => Nat.zero_le _) ⟨0, mem_range.mpr (by omega), by simpa using hf⟩)
      (pow_pos (by omega) _)
    have hs := lt_of_le_of_lt (Nat.mul_le_mul_right p ih.1) (Nat.mul_lt_mul_of_pos_left hpq hpos)
    have hstrict : (∑ j ∈ range (e+1+1), f j*q^j)*p^(e+1) <
        (∑ j ∈ range (e+1+1), f j*p^j)*q^(e+1) := by
      rw [sum_range_succ (fun j => f j*q^j) (e+1), sum_range_succ (fun j => f j*p^j) (e+1)]
      simp only [pow_succ]
      nlinarith only [hs]
    exact ⟨hstrict.le, fun _ => hstrict⟩

/-- For each cofactor and positive exponent there is at most one prime base
that can produce equality. The normalized equation decreases in the base. -/
lemma unique_prime_base {p q e b : ℕ} (hp : p.Prime) (hq : q.Prime) (he : 0 < e)
    (hb : 0 < b) (hc : p.Coprime b) (hd : q.Coprime b)
    (h₁ : OeisA245212.a (p^e*b) = (σ 1 (p^e*b) : ℤ))
    (h₂ : OeisA245212.a (q^e*b) = (σ 1 (q^e*b) : ℤ)) : p = q := by
  let f (j : ℕ) := (j+1)*(∑ d ∈ b.divisors, d*d.divisors.card)+σ 1 b
  have hf : 0 < f 0 := by
    have h := moment_nonzero b hb.ne'
    dsimp [f]
    omega
  have H₁ := (at_power_product p e b hp hb.ne' hc).mp h₁
  have H₂ := (at_power_product q e b hq hb.ne' hd).mp h₂
  have exchange : (∑ j ∈ range (e+1), f j*q^j)*p^e = (∑ j ∈ range (e+1), f j*p^j)*q^e := by
    dsimp only [f]
    rw [H₁,H₂]
    ring
  rcases lt_trichotomy p q with lt | eq | gt
  · exact False.elim (((cross_weighted f hf p q hp.pos lt e).2 he).ne exchange)
  · exact eq
  · exact False.elim (((cross_weighted f hf q p hq.pos gt e).2 he).ne exchange.symm)

lemma balance (p e : ℕ) :
    (∑ j ∈ range (e+1), p^j) + p * (∑ j ∈ range e, p^j*(j+1)) =
      (e+1)*p^e + (∑ j ∈ range e, p^j*(j+1)) := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [sum_range_succ _ (e+1),sum_range_succ (fun j => p^j*(j+1)) e,pow_succ]
    linear_combination ih

lemma power_solution (k : ℕ) :
    OeisA245212.a (2^k) = (σ 1 (2^k) : ℤ) := by
  rw [equality_nat _ (by positivity),moment_at_power _ _ Nat.prime_two,
    sigma_apply_prime_pow Nat.prime_two,Nat.divisors_prime_pow Nat.prime_two,
    card_map,card_range,sum_range_succ (fun j => 2^j*(j+1))]
  simp only [mul_one]
  linear_combination balance 2 k

lemma extension_eq {b p e : ℕ} (hb : 0 < b) (hp : p.Prime) (he : 0 < e)
    (cop : p.Coprime b)
    (s : OeisA245212.a b = (σ 1 b : ℤ))
    (t : OeisA245212.a (p^e*b) = (σ 1 (p^e*b) : ℤ)) :
    p * σ 1 b = 2*b*b.divisors.card := by
  let F := ∑ d ∈ b.divisors, d*d.divisors.card
  let S := σ 1 b
  let U := ∑ j ∈ range e, p^j*(j+1)
  let V := ∑ j ∈ range (e+1), p^j
  have B : V + p*U = (e+1)*p^e + U := balance p e
  have A : F+S = 2*b*b.divisors.card := (equality_nat b hb.ne').mp s
  have C := (equality_nat _ (Nat.mul_ne_zero (pow_ne_zero _ hp.ne_zero) hb.ne')).mp t
  have hc := cop.pow_left e
  rw [moment_mul _ _ hc,moment_at_power p e hp,isMultiplicative_sigma.map_mul_of_coprime hc,
    sigma_apply_prime_pow hp,hc.card_divisors_mul,Nat.divisors_prime_pow hp,card_map,
    card_range,sum_range_succ (fun j => p^j*(j+1)) e] at C
  simp only [mul_one] at C
  change (U+p^e*(e+1))*F + V*S = 2*(p^e*b)*((e+1)*b.divisors.card) at C
  have hU : 0 < U := sum_pos' (fun _ _ => Nat.zero_le _)
    ⟨0,mem_range.mpr he,by simp⟩
  have eq : U*(F+S) = U*(p*S) := by
    zify at A B C ⊢
    linear_combination C - S*B - (e+1)*p^e*A
  exact (Nat.eq_of_mul_eq_mul_left hU eq).symm.trans A

lemma dyadic_exclusive {k p e : ℕ} (hp : p.Prime) (odd : 2 < p)
    (he : 0 < e) (cop : p.Coprime (2^k))
    (t : OeisA245212.a (p^e*2^k) = (σ 1 (p^e*2^k) : ℤ)) : False := by
  have H := extension_eq (by positivity) hp he cop (power_solution k) t
  rw [sigma_apply_prime_pow Nat.prime_two,Nat.divisors_prime_pow Nat.prime_two,card_map,
    card_range] at H
  simp only [mul_one] at H
  rw [Nat.geomSum_eq (by decide : 2 ≤ 2)] at H
  simp only [Nat.reduceSub,Nat.div_one] at H
  cases k with
  | zero => norm_num at H; omega
  | succ k =>
    have u : k+1+1 < 2^(k+1+1)-1 := by
      have l := Nat.lt_two_pow_self (n:=k+1)
      rw [pow_succ 2 (k+1)]
      omega
    let m := 2^(k+1+1)-1
    have a : m+1 = 2*2^(k+1) := by
      unfold m
      rw [pow_succ 2 (k+1)]
      have := Nat.two_pow_pos (k+1)
      omega
    change p*m = 2*2^(k+1)*(k+1+1) at H
    rw [← a] at H
    have q : k+1+1 < m := u
    by_cases b : p ≤ k+1+1
    · nlinarith
    · have l : k+1+1+1 ≤ p := by omega
      nlinarith

lemma nested (X : ℕ) {i j : ℕ} (u : i ≤ j) :
    Nat.smoothNumbersUpTo X i ⊆ Nat.smoothNumbersUpTo X j := by
  intro b hb
  obtain ⟨le,t⟩ := Nat.mem_smoothNumbersUpTo.mp hb
  exact Nat.mem_smoothNumbersUpTo.mpr ⟨le,Nat.smoothNumbers_mono u t⟩

lemma at_edge {X q b : ℕ} (h : b ∈ Nat.smoothNumbersUpTo X (q+1) \ Nat.smoothNumbersUpTo X q) :
    q.Prime ∧ q ∣ b ∧ 0 < b := by
  obtain ⟨u,v⟩ := mem_sdiff.mp h
  obtain ⟨le,p⟩ := Nat.mem_smoothNumbersUpTo.mp u
  have t : b ∉ Nat.smoothNumbers q := fun e => v (Nat.mem_smoothNumbersUpTo.mpr ⟨le,e⟩)
  rw [Nat.mem_smoothNumbers'] at t
  push Not at t
  obtain ⟨r,s,d,l⟩ := t
  have e := Nat.mem_smoothNumbers'.mp p r s d
  have z : r = q := by omega
  subst r
  exact ⟨s,d,Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_smoothNumbers p)⟩

/-- Deleting one factor q injects the newly available integers
into the current smooth set, with a precise weight ratio. -/
lemma smooth_jump (X q : ℕ) (hq : 0 < q) :
    let R (q : ℕ) := ∑ b ∈ Nat.smoothNumbersUpTo X (q+1), (b:ℝ)⁻¹
    R q - R (q-1) ≤ R q / q := by
  intro R
  let S := Nat.smoothNumbersUpTo X (q+1)
  let A := S \ Nat.smoothNumbersUpTo X q
  have e : R q - R (q-1) = ∑ n ∈ A, (n:ℝ)⁻¹ := by
    unfold A S R
    rw [Nat.sub_add_cancel hq,sum_sdiff_eq_sub (nested X (Nat.le_succ q))]
  have div (n) (hn : n ∈ A) : n/q*q = n :=
    Nat.div_mul_cancel (at_edge hn).2.1
  have sub : A.image (fun n => n/q) ⊆ S := by
    intro n hn
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hn
    obtain ⟨a,p⟩ := Nat.mem_smoothNumbersUpTo.mp (mem_sdiff.mp hb).1
    exact Nat.mem_smoothNumbersUpTo.mpr ⟨(Nat.div_le_self _ _).trans a,
      Nat.mem_smoothNumbers_of_dvd p (Nat.div_dvd_of_dvd (at_edge hb).2.1)⟩
  have inj : Set.InjOn (fun n => n/q) A := by
    intro a ha b hb u
    exact (div a ha).symm.trans ((congrArg (· * q) u).trans (div b hb))
  have p : 0 < (q:ℝ) := by exact_mod_cast hq
  rw [e,le_div_iff₀ p,sum_mul]
  calc
    _ = ∑ b ∈ A.image (fun n => n/q), (b:ℝ)⁻¹ := by
      rw [sum_image inj]
      refine sum_congr rfl fun n hn => ?_
      rw [Nat.cast_div (at_edge hn).2.1 p.ne',inv_div,div_eq_mul_inv,mul_comm]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)

lemma no_jump {q : ℕ} (c : ¬ q.Prime) (X : ℕ) :
    Nat.smoothNumbersUpTo X (q+1) = Nat.smoothNumbersUpTo X q := by
  refine Subset.antisymm ?_ (nested X (Nat.le_succ q))
  intro b h
  by_contra t
  exact c (at_edge (mem_sdiff.mpr ⟨h,t⟩)).1

lemma smooth_start (X : ℕ) :
    let R (q : ℕ) := ∑ b ∈ Nat.smoothNumbersUpTo X (q+1), (b:ℝ)⁻¹
    R 2 / 2 ≤ 1 := by
  intro R
  have e : R 1 ≤ 1 := by
    have h : Nat.smoothNumbersUpTo X (1+1) ⊆ {1} := by
      rw [no_jump (by decide : ¬ Nat.Prime 1)]
      intro b hb
      have u := (Nat.mem_smoothNumbersUpTo.mp hb).2
      simpa only [Nat.smoothNumbers_one, Set.mem_singleton_iff,mem_singleton] using u
    calc
      _ ≤ ∑ b ∈ ({1}:Finset ℕ), (b:ℝ)⁻¹ :=
        sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => by positivity)
      _ = _ := by simp
  have q : R 2 - R (2-1) ≤ R 2 / (↑(2:ℕ):ℝ) := smooth_jump X 2 (by decide)
  norm_num only [Nat.reduceSub,Nat.cast_ofNat] at q
  linarith

lemma reciprocal_progression {q : ℕ} (T : Finset ℕ) :
    ∑ i ∈ T, (↑(q+2:ℕ):ℝ)⁻¹^(i+1) ≤ 1 / ((q:ℝ)+1) := by
  let z := (↑(q+2:ℕ):ℝ)⁻¹
  have p : 0 < z := by unfold z; positivity
  have h : z < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (show 1 < q+2 by omega))
  have g : HasSum (fun i : ℕ => z^(i+1)) ((1-z)⁻¹*z) := by
    simpa only [pow_succ] using (hasSum_geometric_of_lt_one p.le h).mul_right z
  have e : (1-z)⁻¹*z = 1/((q:ℝ)+1) := by
    apply (eq_div_iff (by positivity : (q:ℝ)+1 ≠ 0)).mpr
    rw [mul_assoc,inv_mul_eq_div,div_eq_iff (sub_pos.mpr h).ne']
    unfold z
    push_cast
    field_simp
    ring
  rw [← e]
  rw [← g.tsum_eq]
  exact g.summable.sum_le_tsum _ (fun _ _ => by positivity)

theorem fiber_bound (S : Finset ℕ) (b q : ℕ) (hb : 0 < b)
    (h : ∀ n ∈ S, ∃ p e : ℕ, p.Prime ∧ q+2 ≤ p ∧ 0 < e ∧ p.Coprime b ∧
        n = p^e*b ∧ OeisA245212.a n = (σ 1 n : ℤ)) :
    ∑ n ∈ S, (n:ℝ)⁻¹ ≤ (b:ℝ)⁻¹ / ((q:ℝ)+1) := by
  classical
  choose! p e w using h
  let j (n : ℕ) := e n - 1
  have inj : Set.InjOn j S := by
    intro n hn m hm same
    obtain ⟨pn,_,en,cn,dn,sn⟩ := w n hn
    obtain ⟨pm,_,em,cm,dm,sm⟩ := w m hm
    change e n - 1 = e m - 1 at same
    have e' : e n = e m := by omega
    rw [dn] at sn
    rw [dm,← e'] at sm
    have E := unique_prime_base pn pm en hb cn cm sn sm
    exact dn.trans ((congrArg (fun z => z*b) (by rw [E,e'] : p n ^ e n = p m ^ e m)).trans dm.symm)
  calc
    _ ≤ ∑ i ∈ S.image j, (b:ℝ)⁻¹ * (↑(q+2:ℕ):ℝ)⁻¹^(i+1) := by
      rw [sum_image inj]
      refine sum_le_sum fun n hn => ?_
      obtain ⟨_,u,v,_,dn,_⟩ := w n hn
      have E : j n+1=e n := Nat.sub_add_cancel v
      rw [E]
      have h' : (n:ℝ) = (p n:ℝ)^e n*b := by exact_mod_cast dn
      rw [h',mul_inv,← inv_pow,mul_comm]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply pow_le_pow_left₀ (by positivity)
      exact inv_anti₀ (by positivity) (Nat.cast_le.mpr u)
    _ ≤ _ := by
      rw [← mul_sum,div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left (reciprocal_progression _) (by positivity)

lemma even_flat (X q : ℕ) (hq : 3 ≤ q) (o : q%2 = 1) :
    let R (q : ℕ) := ∑ b ∈ Nat.smoothNumbersUpTo X (q+1), (b:ℝ)⁻¹
    R (q+1) = R q := by
  intro R
  have np : ¬ (q+1).Prime := by
    intro p
    have := p.eq_two_or_odd
    omega
  unfold R
  rw [no_jump np]

lemma smooth_drop (X q : ℕ) (hq : 3 ≤ q) (o : q%2 = 1) :
    let R (q : ℕ) := ∑ b ∈ Nat.smoothNumbersUpTo X (q+1), (b:ℝ)⁻¹
    (R q - R (q-1)) / ((q:ℝ)+1) ≤ R (q-1)/((q:ℝ)-1) - R (q+1)/((q:ℝ)+1) := by
  intro R
  have p : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
  have big : (3:ℝ) ≤ q := by exact_mod_cast hq
  have a : 0 < (q:ℝ)-1 := by linarith
  have eq : R (q+1) = R q := even_flat X q hq o
  have jump : R q - R (q-1) ≤ R q / q := smooth_jump X q (by omega)
  rw [le_div_iff₀ p] at jump
  rw [eq,le_sub_iff_add_le,← add_div,div_le_div_iff₀ (by positivity) a]
  linarith

/-- Stratify by the second-largest prime q. There is only one possible
largest prime per exponent and cofactor. For odd q the next possible
prime is at least q+2, and the smooth sum stays flat from q to q+1.
These two facts turn the majorant into a telescoping difference. -/
theorem one_stratum (X q : ℕ) (hq : 3 ≤ q) (o : q%2 = 1)
    (S : Finset ℕ) (h : ∀ n ∈ S, ∃ b ∈ Nat.smoothNumbersUpTo X (q+1) \ Nat.smoothNumbersUpTo X q,
        ∃ p e : ℕ, p.Prime ∧ q+2 ≤ p ∧ 0 < e ∧ p.Coprime b ∧
        n = p^e*b ∧ OeisA245212.a n = (σ 1 n : ℤ)) :
    let R (q : ℕ) := ∑ b ∈ Nat.smoothNumbersUpTo X (q+1), (b:ℝ)⁻¹
    ∑ n ∈ S, (n:ℝ)⁻¹ ≤ R (q-1)/((q:ℝ)-1) - R (q+1)/((q:ℝ)+1) := by
  intro R
  let T := Nat.smoothNumbersUpTo X (q+1) \ Nat.smoothNumbersUpTo X q
  choose! b hb w using h
  have maps : ∀ n ∈ S, b n ∈ T := hb
  rw [← sum_fiberwise_of_maps_to maps]
  calc
    _ ≤ ∑ t ∈ T, (t:ℝ)⁻¹/((q:ℝ)+1) := by
      refine sum_le_sum fun t ht => fiber_bound _ t q (at_edge ht).2.2 ?_
      intro n hn
      obtain ⟨a,e⟩ := mem_filter.mp hn
      exact e ▸ w n a
    _ = (R q-R (q-1))/((q:ℝ)+1) := by
      unfold T R
      rw [← sum_div,sum_sdiff_eq_sub (nested X (Nat.le_succ q)),
        Nat.sub_add_cancel (by omega : 1 ≤ q)]
    _ ≤ _ := smooth_drop X q hq o

lemma top_odd_prime (n : ℕ) (hn : 0 < n) (ex : ¬∃ k : ℕ, n=2^k) :
    ∃ p ∈ n.primeFactors, 3 ≤ p ∧ ∀ t ∈ n.primeFactors, t ≤ p := by
  obtain ⟨e,b,u,v⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' 2 (by decide)
  have not0 : b ≠ 0 := by intro z; rw [z,mul_zero] at v; omega
  have not1 : b ≠ 1 := fun o => ex ⟨e,by simpa only [o,mul_one] using v⟩
  obtain ⟨a,ha⟩ := Nat.nonempty_primeFactors.mpr (show 1 < b by omega)
  have t := (Nat.prime_of_mem_primeFactors ha).two_le
  have k : a ≠ 2 := fun z => u (z ▸ Nat.dvd_of_mem_primeFactors ha)
  have p := Nat.primeFactors_mono (show b ∣ n by rw [v]; exact dvd_mul_left _ _) hn.ne' ha
  have r : n.primeFactors.Nonempty := ⟨a,p⟩
  exact ⟨_,max'_mem _ r,(show 3 ≤ a by omega).trans (le_max' _ a p),
    fun _ h => le_max' _ _ h⟩

lemma stratum_exists {X n : ℕ} (hn : 0 < n) (l : n ≤ X)
    (s : OeisA245212.a n = (σ 1 n : ℤ)) (ex : ¬∃ k : ℕ, n=2^k) :
    ∃ q : ℕ, 3 ≤ q ∧ q%2 = 1 ∧ q ≤ X ∧ ∃ b ∈ Nat.smoothNumbersUpTo X (q+1) \ Nat.smoothNumbersUpTo X q,
        ∃ p e : ℕ, p.Prime ∧ q+2 ≤ p ∧ 0 < e ∧ p.Coprime b ∧
        n = p^e*b ∧ OeisA245212.a n = (σ 1 n : ℤ) := by
  obtain ⟨p,hp,u,top⟩ := top_odd_prime n hn ex
  have prime := Nat.prime_of_mem_primeFactors hp
  obtain ⟨e,b,ne,eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' p prime.ne_one
  have pos : 0 < b := Nat.pos_of_ne_zero fun z => by rw [z,mul_zero] at eq; omega
  have cp := prime.coprime_iff_not_dvd.mpr ne
  have ep : 0 < e := by
    by_contra! h
    rw [show e=0 by omega,pow_zero,one_mul] at eq
    exact ne (eq ▸ Nat.dvd_of_mem_primeFactors hp)
  have no : ¬∃ k : ℕ, b=2^k := by
    rintro ⟨k,rfl⟩
    rw [eq] at s
    exact dyadic_exclusive prime u ep cp s
  obtain ⟨q,hq,v,great⟩ := top_odd_prime b pos no
  have qprime := Nat.prime_of_mem_primeFactors hq
  have qd := Nat.dvd_of_mem_primeFactors hq
  have d : b ∣ n := by rw [eq]; exact dvd_mul_left _ _
  have lt := lt_of_le_of_ne (top q (Nat.primeFactors_mono d hn.ne' hq))
    (show q ≠ p from fun z => ne (z ▸ qd))
  have pOdd := prime.eq_two_or_odd.resolve_left (by omega)
  have qOdd := qprime.eq_two_or_odd.resolve_left (by omega)
  have bx := (Nat.le_of_dvd hn d).trans l
  have qx := (Nat.le_of_dvd pos qd).trans bx
  refine ⟨q,v,qOdd,qx,b,mem_sdiff.mpr ⟨?_,?_⟩,p,e,prime,by omega,ep,cp,eq,s⟩
  · exact Nat.mem_smoothNumbersUpTo.mpr ⟨bx,Nat.mem_smoothNumbers'.mpr
      fun t h a => Nat.lt_succ_of_le (great t (Nat.mem_primeFactors.mpr ⟨h,a,pos.ne'⟩))⟩
  · intro h
    exact lt_irrefl q (Nat.mem_smoothNumbers'.mp (Nat.mem_smoothNumbersUpTo.mp h).2 q qprime qd)

/-- Iteration over pairs of consecutive thresholds, starting and
ending at even thresholds. X only truncates the cofactors. -/
theorem telescope (X : ℕ) (Q : ℕ → ℕ) (j r : ℕ) (hj : 0 < j) (S : Finset ℕ)
    (h : ∀ n ∈ S, 2*j < Q n ∧ Q n ≤ 2*(j+r) ∧ Q n%2=1 ∧
      ∃ b ∈ Nat.smoothNumbersUpTo X ((Q n)+1) \ Nat.smoothNumbersUpTo X (Q n),
        ∃ p e : ℕ, p.Prime ∧ (Q n)+2 ≤ p ∧ 0 < e ∧ p.Coprime b ∧
        n = p^e*b ∧ OeisA245212.a n = (σ 1 n : ℤ)) :
    let R (q : ℕ) := ∑ b ∈ Nat.smoothNumbersUpTo X (q+1), (b:ℝ)⁻¹
    ∑ n ∈ S, (n:ℝ)⁻¹ ≤ R (2*j) / ↑(2*j:ℕ) - R (2*(j+r)) / ↑(2*(j+r):ℕ) := by
  intro R
  induction r generalizing S with
  | zero =>
    have e : S = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro n hn
      obtain ⟨a,b,_⟩ := h n hn
      omega
    simp [e]
  | succ r ih =>
    let q := 2*(j+r)+1
    have q3 : 3 ≤ q := by unfold q; omega
    have o : q%2=1 := by unfold q; omega
    let P (n : ℕ) := Q n ≤ 2*(j+r)
    have a := ih (S.filter P) (by
      intro n hn
      obtain ⟨b,c⟩ := mem_filter.mp hn
      obtain ⟨d,_,f,g⟩ := h n b
      exact ⟨d,c,f,g⟩)
    let T := S.filter fun n => ¬ P n
    have b : ∑ n ∈ T, (n:ℝ)⁻¹ ≤ R (q-1)/((q:ℝ)-1) - R (q+1)/((q:ℝ)+1) := by
      apply one_stratum X q q3 o
      intro n hn
      obtain ⟨c,d⟩ := mem_filter.mp hn
      obtain ⟨_,u,f,g⟩ := h n c
      have e : Q n = q := by unfold P at d; unfold q; omega
      exact e ▸ g
    have u : (q:ℝ)-1 = ↑(2*(j+r):ℕ) := by unfold q; push_cast; ring
    have v : (q:ℝ)+1 = ↑(2*(j+r.succ):ℕ) := by unfold q; push_cast; ring
    rw [u,v,show q-1=2*(j+r) by unfold q; omega,
      show q+1=2*(j+r.succ) by unfold q; omega] at b
    rw [← sum_filter_add_sum_filter_not S P]
    exact (add_le_add a b).trans_eq (by ring)

/-- All possible counterexamples together have harmonic mass at most
one, including the case of infinitely many counterexamples. -/
theorem exceptional_mass (S : Finset ℕ)
    (h : ∀ n ∈ S, 0 < n ∧ OeisA245212.a n = (σ 1 n : ℤ) ∧ ¬∃ k : ℕ, n=2^k) :
    ∑ n ∈ S, (n:ℝ)⁻¹ ≤ 1 := by
  let X := S.sup id
  have layer (n) (hn : n ∈ S) :
      ∃ q : ℕ, 3 ≤ q ∧ q%2 = 1 ∧ q ≤ X ∧ ∃ b ∈ Nat.smoothNumbersUpTo X (q+1) \ Nat.smoothNumbersUpTo X q,
        ∃ p e : ℕ, p.Prime ∧ q+2 ≤ p ∧ 0 < e ∧ p.Coprime b ∧
        n = p^e*b ∧ OeisA245212.a n = (σ 1 n : ℤ) := by
    obtain ⟨p,s,b⟩ := h n hn
    exact stratum_exists p (le_sup (f:=id) hn) s b
  choose! Q u using layer
  have result := telescope X Q 1 X (by decide) S (by
    intro n hn
    obtain ⟨p,o,b,d⟩ := u n hn
    exact ⟨by omega,by omega,o,d⟩)
  let R (q : ℕ) := ∑ b ∈ Nat.smoothNumbersUpTo X (q+1), (b:ℝ)⁻¹
  have nn : 0 ≤ R (2*(1+X)) / ↑(2*(1+X):ℕ) :=
    div_nonneg (sum_nonneg (fun _ _ => by positivity)) (by positivity)
  have st : R 2 / (↑(2:ℕ):ℝ) ≤ 1 := by simpa only [Nat.cast_ofNat] using smooth_start X
  exact result.trans ((sub_le_self _ nn).trans st)

theorem exceptional_summable :
    Summable fun a : {n : ℕ | 0 < n ∧ OeisA245212.a n = (σ 1 n : ℤ) ∧ ¬∃ k : ℕ, n=2^k} =>
      ((a.val:ℕ):ℝ)⁻¹ := by
  refine summable_of_sum_le (c:=1) (fun a => by positivity) ?_
  intro S
  have b := exceptional_mass (S.image Subtype.val) (by
    intro n hn
    obtain ⟨x,_,rfl⟩ := mem_image.mp hn
    exact x.property)
  rw [sum_image (by exact Subtype.val_injective.injOn)] at b
  exact b

lemma smooth_square (X m : ℕ) (hm : 1 ≤ m) :
    let R (q : ℕ) := ∑ b ∈ Nat.smoothNumbersUpTo X (q+1), (b:ℝ)⁻¹
    R (2*m)^2 ≤ 4*((↑(2*m:ℕ):ℝ)-1) := by
  intro R
  have pos (q : ℕ) : 0 ≤ R q := sum_nonneg fun _ _ => by positivity
  induction m, hm using Nat.le_induction with
  | base =>
    have u : R 2/2 ≤ 1 := smooth_start X
    norm_num
    nlinarith [pos 2]
  | succ m hm ih =>
    let q := 2*m+1
    have q3 : 3 ≤ q := by unfold q; omega
    have e : R (2*(m+1)) = R q := by
      rw [show 2*(m+1) = q+1 by unfold q; omega]
      exact even_flat X q q3 (by unfold q; omega)
    rw [e]
    let y := (↑(2*m:ℕ):ℝ)
    have a : 0 < y := by unfold y; positivity
    have t : R q - R (q-1) ≤ R q / q := smooth_jump X q (by omega)
    have z : (q:ℝ) = y + 1 := by unfold q y; push_cast; rfl
    rw [show q-1=2*m by unfold q; omega,z,le_div_iff₀ (by positivity)] at t
    have u : R q * y ≤ R (2*m)*(y+1) := by linarith
    have v := pow_le_pow_left₀ (mul_nonneg (pos q) a.le) u 2
    rw [mul_pow,mul_pow] at v
    have b : R (2*m)^2 ≤ 4*(y-1) := ih
    have g := v.trans (mul_le_mul_of_nonneg_right b (sq_nonneg _))
    have step : (↑(2*(m+1):ℕ):ℝ)-1 = y+1 := by unfold y; push_cast; ring
    rw [step]
    apply le_of_mul_le_mul_right _ (show 0 < y^2 by positivity)
    exact g.trans (by nlinarith)

lemma smooth_decay (X m : ℕ) (hm : 1 ≤ m) :
    let R (q : ℕ) := ∑ b ∈ Nat.smoothNumbersUpTo X (q+1), (b:ℝ)⁻¹
    R (2*m)/↑(2*m:ℕ) ≤ 2 / Real.sqrt (↑(2*m:ℕ):ℝ) := by
  intro R
  let y := (↑(2*m:ℕ):ℝ)
  have p : 0 < y := by unfold y; positivity
  have u : R (2*m)^2 ≤ 4*(y-1) := smooth_square X m hm
  have d : R (2*m) ≤ 2*Real.sqrt y := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt p.le]
    linarith
  rw [div_le_div_iff₀ p (Real.sqrt_pos.mpr p)]
  refine (mul_le_mul_of_nonneg_right d (Real.sqrt_nonneg _)).trans ?_
  rw [mul_assoc,Real.mul_self_sqrt p.le]

/-- Quantitative large-prime tail. The same estimate works for any
finite truncation, with no bound on exponents or on the support. -/
theorem prime_tail (S : Finset ℕ) {m : ℕ} (hm : 0 < m)
    (h : ∀ n ∈ S, 0 < n ∧ OeisA245212.a n = (σ 1 n : ℤ) ∧
      ∃ p ∈ n.primeFactors, 2*m < p) :
    ∑ n ∈ S, (n:ℝ)⁻¹ ≤ 4 / Real.sqrt (2*(m:ℝ)) := by
  classical
  let X := S.sup id
  have layer (n) (hn : n ∈ S) :
      ∃ q : ℕ, 3 ≤ q ∧ q%2 = 1 ∧ q ≤ X ∧ ∃ b ∈ Nat.smoothNumbersUpTo X (q+1) \ Nat.smoothNumbersUpTo X q,
        ∃ p e : ℕ, p.Prime ∧ q+2 ≤ p ∧ 0 < e ∧ p.Coprime b ∧
        n = p^e*b ∧ OeisA245212.a n = (σ 1 n : ℤ) := by
    obtain ⟨a,b,t,u,v⟩ := h n hn
    have nd : ¬∃ k : ℕ, n=2^k := by
      rintro ⟨k,rfl⟩
      have l := (Nat.prime_of_mem_primeFactors u).dvd_of_dvd_pow
        (Nat.dvd_of_mem_primeFactors u)
      have := Nat.le_of_dvd (by decide : 0 < 2) l
      omega
    exact stratum_exists a (le_sup (f:=id) hn) b nd
  choose! Q u using layer
  let R (q : ℕ) := ∑ b ∈ Nat.smoothNumbersUpTo X (q+1), (b:ℝ)⁻¹
  let P (n : ℕ) := 2*m < Q n
  let A := S.filter P
  let D := S.filter fun n => ¬ P n
  have big : ∑ n ∈ A, (n:ℝ)⁻¹ ≤ R (2*m)/↑(2*m:ℕ) := by
    have t := telescope X Q m X hm A (by
      intro n hn
      obtain ⟨s,w⟩ := mem_filter.mp hn
      obtain ⟨_,o,l,g⟩ := u n s
      exact ⟨w,by omega,o,g⟩)
    exact t.trans (sub_le_self _ (div_nonneg (sum_nonneg fun _ _ => by positivity)
      (by positivity)))
  let B := Nat.smoothNumbersUpTo X (2*m+1)
  have pick (n) (hn : n ∈ D) :
      ∃ b ∈ B, ∃ p e : ℕ, p.Prime ∧ 2*m+1 ≤ p ∧ 0 < e ∧ p.Coprime b ∧
        n = p^e*b ∧ OeisA245212.a n = (σ 1 n : ℤ) := by
    obtain ⟨s,w⟩ := mem_filter.mp hn
    unfold P at w
    obtain ⟨_,_,_,b,t,p,e,prime,_,ep,cp,eq,sol⟩ := u n s
    have v := nested X (show Q n+1 ≤ 2*m+1 by omega) (mem_sdiff.mp t).1
    obtain ⟨_,_,r,hr,l⟩ := h n s
    have pr := Nat.prime_of_mem_primeFactors hr
    have d := Nat.dvd_of_mem_primeFactors hr
    rw [eq] at d
    rcases pr.dvd_mul.mp d with g|g
    · have y := Nat.le_of_dvd prime.pos (pr.dvd_of_dvd_pow g)
      exact ⟨b,v,p,e,prime,by omega,ep,cp,eq,sol⟩
    · have y := Nat.mem_smoothNumbers'.mp (Nat.mem_smoothNumbersUpTo.mp v).2 r pr g
      omega
  choose! b hb w using pick
  have low : (∑ n ∈ D, (n:ℝ)⁻¹) ≤ R (2*m)/↑(2*m:ℕ) := by
    have maps : ∀ n ∈ D, b n ∈ B := hb
    rw [← sum_fiberwise_of_maps_to maps]
    change _ ≤ (∑ x ∈ B, (x:ℝ)⁻¹)/↑(2*m:ℕ)
    rw [sum_div]
    refine sum_le_sum fun x hx => ?_
    have p := Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_smoothNumbers
      (Nat.mem_smoothNumbersUpTo.mp hx).2)
    have z : (↑(2*m-1:ℕ):ℝ)+1=↑(2*m:ℕ) := by
      exact_mod_cast (show 2*m-1+1=2*m by omega)
    refine (fiber_bound _ x (2*m-1) p ?_).trans_eq (by rw [z])
    intro n hn
    obtain ⟨a,t⟩ := mem_filter.mp hn
    rw [show 2*m-1+2=2*m+1 by omega]
    exact t ▸ w n a
  rw [← sum_filter_add_sum_filter_not S P]
  have z : R (2*m)/↑(2*m:ℕ) ≤ 2 / Real.sqrt (↑(2*m:ℕ):ℝ) := smooth_decay X m hm
  refine (add_le_add (big.trans z) (low.trans z)).trans_eq ?_
  push_cast
  ring

lemma prime_moment (p : ℕ) (hp : p.Prime) :
    ∑ d ∈ p.divisors, d*d.divisors.card = 2*p+1 := by
  simpa [sum_range_succ,mul_comm,add_comm] using moment_at_power p 1 hp

lemma prime_sum (p : ℕ) (hp : p.Prime) : σ 1 p = p+1 := by
  simpa [sum_range_succ,add_comm] using sigma_apply_prime_pow (k:=1) (i:=1) hp

lemma prime_count (p : ℕ) (hp : p.Prime) : p.divisors.card = 2 := by
  simpa only [pow_one,card_map,card_range] using congrArg Finset.card (Nat.divisors_prime_pow hp 1)

lemma single_eq (b p : ℕ) (hb : 0 < b) (hp : p.Prime) (cp : p.Coprime b) :
    let F := ∑ d ∈ b.divisors, d*d.divisors.card
    let S := σ 1 b
    let T := b*b.divisors.card
    OeisA245212.a (p*b) = (σ 1 (p*b) : ℤ) ↔
      (2*F+S)*p+(F+S)=4*T*p := by
  intro F S T
  rw [equality_nat _ (Nat.mul_ne_zero hp.ne_zero hb.ne'),moment_mul p b cp,
    isMultiplicative_sigma.map_mul_of_coprime cp,cp.card_divisors_mul,
    prime_moment p hp,prime_sum p hp,prime_count p hp]
  unfold F S T
  ring_nf

lemma double_eq (b p q : ℕ) (hb : 0 < b) (hp : p.Prime) (hq : q.Prime)
    (pq : p < q) (cp : p.Coprime b) (cq : q.Coprime b) :
    let F := ∑ d ∈ b.divisors, d*d.divisors.card
    let S := σ 1 b
    let T := b*b.divisors.card
    OeisA245212.a (p*(q*b)) = (σ 1 (p*(q*b)) : ℤ) ↔
      (4*F+S)*(p*q)+(2*F+S)*(p+q)+(F+S) = 8*T*(p*q) := by
  intro F S T
  have cop := ((Nat.coprime_primes hp hq).mpr pq.ne).mul_right cp
  rw [equality_nat _ (Nat.mul_ne_zero hp.ne_zero (Nat.mul_ne_zero hq.ne_zero hb.ne')),
    moment_mul p _ cop,moment_mul q _ cq,isMultiplicative_sigma.map_mul_of_coprime cop,
    isMultiplicative_sigma.map_mul_of_coprime cq,cop.card_divisors_mul,
    cq.card_divisors_mul,prime_moment p hp,prime_moment q hq,
    prime_sum p hp,prime_sum q hq,prime_count p hp,prime_count q hq]
  unfold F S T
  ring_nf

lemma residual_linear {K L C p : ℕ} (u : 0 < C) :
    K*p+C = L*p ↔ 0 < L-K ∧ C=(L-K)*p := by
  constructor
  · intro h
    have d : K < L := by
      by_contra! e
      have := Nat.mul_le_mul_right p e
      omega
    rw [Nat.sub_mul]
    omega
  · rintro ⟨d,h⟩
    rw [Nat.sub_mul] at h
    have := Nat.mul_le_mul_right p (show K ≤ L by omega)
    omega

theorem factor_test {A B D p q : ℕ} (b : 0 < B) (d : 0 < D) (lt : p < q) :
    let M := A^2 + D*B
    A*(p+q)+B = D*(p*q) ↔
      ∃ x ∈ M.divisors, x^2 < M ∧ x+A = D*p ∧ M/x+A = D*q := by
  intro M
  have pos : 0 < M := by unfold M; positivity
  have v := Nat.mul_lt_mul_of_pos_left lt d
  constructor
  · intro eq
    have big : A < D*p := by
      by_contra! h
      nlinarith [Nat.mul_le_mul_right q h]
    let x := D*p-A
    let y := D*q-A
    have u : x+A=D*p := Nat.sub_add_cancel big.le
    have w : y+A=D*q := Nat.sub_add_cancel (big.trans v).le
    have x0 : 0 < x := by omega
    have xy : x < y := by omega
    have f : x*y=M := by
      unfold M
      zify at u w eq ⊢
      linear_combination y*u+(D*p-A)*w-D*eq
    have e : x ∣ M := ⟨y,f.symm⟩
    refine ⟨x,Nat.mem_divisors.mpr ⟨e,pos.ne'⟩,?_,u,?_⟩
    · rw [← f,sq]
      exact Nat.mul_lt_mul_of_pos_left xy x0
    · rw [← f,Nat.mul_div_cancel_left _ x0]
      exact w
  · rintro ⟨x,hx,_,u,w⟩
    have e : x*(M/x) = A^2+D*B := Nat.mul_div_cancel' (Nat.mem_divisors.mp hx).1
    apply Nat.eq_of_mul_eq_mul_left d
    zify at u w e ⊢
    linear_combination ((M:ℤ)/x)*u + (D*p-A)*w - e

theorem single_recover (b p : ℕ) (hb : 0 < b) (hp : p.Prime) (cp : p.Coprime b) :
    let F := ∑ d ∈ b.divisors, d*d.divisors.card
    let S := σ 1 b
    let T := b*b.divisors.card
    let D := 4*T - (2*F+S)
    OeisA245212.a (p*b) = (σ 1 (p*b) : ℤ) ↔ 0 < D ∧ F+S=D*p := by
  intro F S T D
  have f : 0 < F := Nat.pos_of_ne_zero (moment_nonzero _ hb.ne')
  exact (single_eq b p hb hp cp).trans (residual_linear (by omega))

theorem pair_recover (b p q : ℕ) (hb : 0 < b) (hp : p.Prime) (hq : q.Prime)
    (pq : p < q) (cp : p.Coprime b) (cq : q.Coprime b) :
    let F := ∑ d ∈ b.divisors, d*d.divisors.card
    let S := σ 1 b
    let T := b*b.divisors.card
    let A := 2*F + S
    let B := F+S
    let D := 8*T - (4*F+S)
    let M := A^2 + D*B
    OeisA245212.a (p*(q*b)) = (σ 1 (p*(q*b)) : ℤ) ↔ 0 < D ∧
      ∃ x ∈ M.divisors, x^2 < M ∧ x+A = D*p ∧ M/x+A = D*q := by
  intro F S T A B D M
  have f : 0 < F := Nat.pos_of_ne_zero (moment_nonzero _ hb.ne')
  have a : 0 < B := by unfold B; omega
  have y : 0 < A*(p+q)+B := by omega
  refine (double_eq b p q hb hp hq pq cp cq).trans ?_
  rw [add_assoc]
  refine (residual_linear y).trans ?_
  exact and_congr_right (fun d => factor_test a d pq)

lemma split_or_powerful (n : ℕ) (hn : 0 < n) :
    (∃ p b : ℕ, p.Prime ∧ p.Coprime b ∧ n=p*b) ∨
    (∃ a b : ℕ, 0 < a ∧ 0 < b ∧ Squarefree b ∧ n=a^2*b^3) := by
  by_cases ex : ∃ p b : ℕ, p.Prime ∧ p.Coprime b ∧ n=p*b
  · exact Or.inl ex
  have strong (p : ℕ) (hp : p.Prime) (d : p ∣ n) : p^2 ∣ n := by
    obtain ⟨b,e⟩ := d
    have pb : p ∣ b := by
      by_contra v
      exact ex ⟨p,b,hp,hp.coprime_iff_not_dvd.mpr v,e⟩
    rw [sq,e]
    exact Nat.mul_dvd_mul_left _ pb
  obtain ⟨b,c,e,s⟩ := Nat.sq_mul_squarefree n
  have z : b ≠ 0 := by intro h; rw [h,mul_zero] at e; omega
  have cn : c ≠ 0 := by intro h; simp [h,hn.ne] at e
  have bc : b ∣ c := by
    rw [← Nat.prod_primeFactors_of_squarefree s]
    apply (Nat.prod_primeFactors_dvd_iff cn).mpr
    intro p hp
    have prime := Nat.prime_of_mem_primeFactors hp
    have d := Nat.dvd_of_mem_primeFactors hp
    refine Nat.mem_primeFactors.mpr ⟨prime,?_,cn⟩
    by_contra nd
    have p2 := strong p prime (d.trans (by rw [← e]; exact dvd_mul_left _ _))
    rw [← e] at p2
    have pb := ((prime.coprime_iff_not_dvd.mpr nd).pow 2 2).dvd_of_dvd_mul_left p2
    rw [sq] at pb
    exact Nat.squarefree_iff_prime_squarefree.mp s p prime pb
  obtain ⟨a,rfl⟩ := bc
  exact Or.inr ⟨a,b,Nat.pos_of_ne_zero (fun t => cn (by simp [t])),Nat.pos_of_ne_zero z,
    s,by rw [← e]; ring⟩

lemma two_singletons {n : ℕ} {p q b : ℕ}
    (hp : p.Prime) (hq : q.Prime) (x : p.Coprime (q*b)) (y : q.Coprime b)
    (e : n = p*(q*b)) :
    ∃ r t : ℕ, r.Prime ∧ t.Prime ∧ r < t ∧ r.Coprime b ∧ t.Coprime b ∧ n = r*(t*b) := by
  obtain ⟨c,d⟩ := Nat.coprime_mul_iff_right.mp x
  have ne := (Nat.coprime_primes hp hq).mp c
  rcases lt_or_gt_of_ne ne with a|a
  · exact ⟨p,q,hp,hq,a,d,y,e⟩
  · exact ⟨q,p,hq,hp,a,y,d,e.trans (mul_left_comm _ _ _)⟩

/-- No prime occurs to the first power. Test a square times the cube
of a squarefree number. -/
def H1 : Prop :=
  ∀ u v : ℕ, 0 < u → 0 < v → Squarefree v →
    let b := u^2*v^3
    (¬∃ k : ℕ, b=2^k) →
    let F := ∑ d ∈ b.divisors, d*d.divisors.card
    let S := σ 1 b
    let T := b*b.divisors.card
    F+S ≠ 2*T

/-- Exactly one prime occurs to the first power. Test a single
quotient for each powerful cofactor. -/
def H2 : Prop :=
  ∀ u v : ℕ, 0 < u → 0 < v → Squarefree v →
    let b := u^2*v^3
    (¬∃ k : ℕ, b=2^k) →
    let F := ∑ d ∈ b.divisors, d*d.divisors.card
    let S := σ 1 b
    let T := b*b.divisors.card
    let D := 4*T - (2*F+S)
    let p := (F+S)/D
    0 < D → D ∣ F+S → ¬ (p.Prime ∧ p.Coprime b)

/-- Two fresh primes. For each b only the divisors below the square
root of a single computable integer need to be tested. -/
def H3 : Prop :=
  ∀ b : ℕ, 0 < b →
    let F := ∑ d ∈ b.divisors, d*d.divisors.card
    let S := σ 1 b
    let T := b*b.divisors.card
    let A := 2*F + S
    let B := F+S
    let D := 8*T - (4*F+S)
    let M := A^2+D*B
    0 < D → ∀ x ∈ M.divisors, x^2 < M →
      let y := M/x
      let p := (x+A)/D
      let q := (y+A)/D
      D ∣ x+A → D ∣ y+A →
        ¬ (p.Prime ∧ q.Prime ∧ p.Coprime b ∧ q.Coprime b)

lemma forbid_two (test : H3) (b p q : ℕ) (hb : 0 < b) (hp : p.Prime)
    (hq : q.Prime) (lt : p < q) (cp : p.Coprime b) (cq : q.Coprime b)
    (s : OeisA245212.a (p*(q*b)) = (σ 1 (p*(q*b)) : ℤ)) : False := by
  obtain ⟨d,x,hx,small,ep,eq⟩ := (pair_recover b p q hb hp hq lt cp cq).mp s
  apply test b hb d x hx small (dvd_of_mul_right_eq _ ep.symm)
    (dvd_of_mul_right_eq _ eq.symm)
  rw [ep,eq,Nat.mul_div_cancel_left _ d,Nat.mul_div_cancel_left _ d]
  exact ⟨hp,hq,cp,cq⟩

lemma forbid_one (test : H2) (u v p : ℕ) (hu : 0 < u) (hv : 0 < v)
    (vs : Squarefree v) (hp : p.Prime) (cp : p.Coprime (u^2*v^3))
    (s : OeisA245212.a (p*(u^2*v^3)) = (σ 1 (p*(u^2*v^3)) : ℤ))
    (ex : ¬∃ k : ℕ, p*(u^2*v^3)=2^k) : False := by
  have b : ¬∃ k : ℕ, u^2*v^3=2^k := by
    rintro ⟨k,e⟩
    rw [e] at cp s ex
    have ne : p ≠ 2 := by
      intro t
      exact ex ⟨k+1,by rw [t,pow_succ,mul_comm]⟩
    exact dyadic_exclusive (k:=k) (e:=1) hp
      (lt_of_le_of_ne hp.two_le (Ne.symm ne)) (by decide) cp (by simpa only [pow_one] using s)
  obtain ⟨d,eq⟩ := (single_recover _ _ (by positivity) hp cp).mp s
  apply test u v hu hv vs b d (dvd_of_mul_right_eq _ eq.symm)
  rw [eq,Nat.mul_div_cancel_left _ d]
  exact ⟨hp,cp⟩

theorem main : H1 → H2 → H3 → type_of% @OeisA245212.conjecture := by
  intro full single pairs n hn
  constructor
  · intro sol
    by_contra ex
    rcases split_or_powerful n hn with ⟨p,m,hp,cp,rfl⟩ | ⟨u,v,hu,hv,vs,rfl⟩
    · have a : 0 < m := Nat.pos_of_ne_zero fun z => by simp [z] at hn
      rcases split_or_powerful m a with ⟨q,b,hq,cq,rfl⟩ | ⟨u,v,hu,hv,vs,rfl⟩
      · have hb : 0 < b := Nat.pos_of_ne_zero fun z => by simp [z] at a
        obtain ⟨r,t,hr,ht,l,d,e,f⟩ := two_singletons hp hq cp cq rfl
        rw [f] at sol
        exact forbid_two pairs b r t hb hr ht l d e sol
      · exact forbid_one single u v p hu hv vs hp cp sol ex
    · apply full u v hu hv vs ex
      rw [← mul_assoc]
      exact (equality_nat _ hn.ne').mp sol
  · rintro ⟨k,rfl⟩
    exact power_solution k

lemma odd_divisor_rules_out {n q : ℕ} (p : q.Prime) (l : 2 < q) (u : q ∣ n) :
    ¬ ∃ k : ℕ, n=2^k := by
  rintro ⟨k,rfl⟩
  exact l.not_ge (Nat.le_of_dvd (by decide : 0 < 2) (p.dvd_of_dvd_pow u))

lemma strict_factors {x M : ℕ} (d : x ∣ M) (l : x^2 < M) : x < M/x := by
  by_contra! h
  have t := Nat.mul_le_mul_left x h
  rw [Nat.mul_div_cancel' d,← sq] at t
  exact l.not_ge t

theorem converse (h : type_of% @OeisA245212.conjecture) : H1 ∧ H2 ∧ H3 := by
  refine ⟨?_,?_,?_⟩
  · intro u v hu hv vs b ex F S T e
    have pb : 0 < b := by unfold b; positivity
    apply ex
    apply (h b pb).mp
    apply (equality_nat _ pb.ne').mpr
    rw [mul_assoc]
    exact e
  · intro u v hu hv vs b ex F S T D p d dv
    rintro ⟨hp,cp⟩
    have pb : 0 < b := by unfold b; positivity
    have e : F+S = D*p := (Nat.mul_div_cancel' dv).symm
    have sol := (single_recover b p pb hp cp).mpr ⟨d,e⟩
    obtain ⟨q,hq,l,_⟩ := top_odd_prime b pb ex
    have div : q ∣ p*b := (Nat.dvd_of_mem_primeFactors hq).mul_left _
    exact odd_divisor_rules_out (Nat.prime_of_mem_primeFactors hq) l div
      ((h _ (Nat.mul_pos hp.pos pb)).mp sol)
  · intro b hb F S T A B D M d x dx lt y p q dp dq
    rintro ⟨hp,hq,cp,cq⟩
    have u : x+A=D*p := (Nat.mul_div_cancel' dp).symm
    have v : y+A=D*q := (Nat.mul_div_cancel' dq).symm
    have low : x < y := strict_factors (Nat.mem_divisors.mp dx).1 lt
    have pq : p < q := by
      by_contra! e
      have := Nat.mul_le_mul_left D e
      omega
    have sol := (pair_recover b p q hb hp hq pq cp cq).mpr ⟨d,x,dx,lt,u,v⟩
    have ge := hp.two_le
    exact odd_divisor_rules_out hq (ge.trans_lt pq) ((dvd_mul_right q b).mul_left p)
      ((h _ (Nat.mul_pos hp.pos (Nat.mul_pos hq.pos hb))).mp sol)

lemma sum_upper {E : Set ℕ} (C : ℝ)
    (h : ∀ S : Finset ℕ, (∀ a ∈ S, a ∈ E) → ∑ n ∈ S, (n:ℝ)⁻¹ ≤ C) :
    (∑' a : E, (a.val:ℝ)⁻¹) ≤ C := by
  have B (S : Finset E) : ∑ a ∈ S, (a.val:ℝ)⁻¹ ≤ C := by
    have d := h (S.image Subtype.val) (by
      intro y hy
      obtain ⟨x,_,rfl⟩ := mem_image.mp hy
      exact x.property)
    rw [sum_image (by exact Subtype.val_injective.injOn)] at d
    exact d
  have t : Summable (fun a : E => (a.val:ℝ)⁻¹) :=
    summable_of_sum_le (c:=C) (fun _ => by positivity) B
  exact le_of_tendsto t.hasSum (Eventually.of_forall B)

theorem exception_tsum :
    (∑' n : {n : ℕ | 0 < n ∧ OeisA245212.a n = (σ 1 n : ℤ) ∧ ¬∃ k : ℕ, n=2^k}, (n.val:ℝ)⁻¹) ≤ 1 :=
  sum_upper 1 exceptional_mass

theorem tail_tsum (m : ℕ) (hm : 0 < m) :
    (∑' n : {n : ℕ | 0 < n ∧ OeisA245212.a n = (σ 1 n : ℤ) ∧
        ∃ p ∈ n.primeFactors, 2*m < p}, (n.val:ℝ)⁻¹) ≤ 4 / Real.sqrt (2*(m:ℝ)) :=
  sum_upper _ (fun S => prime_tail S hm)

end OMA.R_OeisA245212_conjecture_R3

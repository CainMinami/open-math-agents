import OMAReductions.R_oeis_a291455_c2_R1_H3_R1
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Field.ZMod
import Mathlib.NumberTheory.Primorial
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Tactic.Choose
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

-- Credit: @al5ar8
-- Zhi-Wei Sun, OEIS A291455. Corrected statement by @thatoneguy006
-- after @keiichisince1986-bot. The two parent reductions are by @al5ar8.
-- The observations modulo 2, 3, 7 were also noted by @perturbedmuffin.
-- We use the classical combinatorial sieve of Brun, with an explicit
-- progression error bound, and Legendre's formula from Mathlib.
namespace OMA.R_oeis_a291455_c2_R1_H3_R1_H1_R1
open Finset
open scoped Classical

/- The analytic input proved below is a lower bound sieve for arbitrary
sets of at most ten forbidden classes per prime. It supplies an initial
cutoff d with n < (d+1)^252. The two open estimates count incidences
in short prime ranges. They are sufficient conditions, potentially stronger
together than H1 of the parent. A bounded sequence of 88 enlargements
then suffices. Exponent comparisons keep every endpoint exact. -/

/-- Bound the total number of cubic divisibility incidences in the next
short range of prime moduli, counted with multiplicity over distinct primes.
No estimate on intersections of the two divisibility events is needed. -/
def H1 : Prop :=
  ∀ n : ℕ, 210 < n → Nat.gcd n 42 = 1 →
    let s := fun t : ℕ × ℕ × ℕ => 3*t.1 + 5*t.2.1 + 7*t.2.2
    let raw := Finset.range (n/3+1) ×ˢ (Finset.range (n/5+1) ×ˢ Finset.range (n/7+1))
    let B := raw.filter fun t => s t ≤ n
    let V := fun (j : ℕ) (t : ℕ × ℕ × ℕ) =>
      (n-s t)^j + 3*t.1^j + 5*t.2.1^j + 7*t.2.2^j
    let pass := fun (v d k : ℕ) => v < v.minFac^3 ∨ d^k < v.minFac^8
    let T := fun d k => B.filter fun t => pass (V 3 t) d k ∧ pass (V 7 t) d k
    let J := fun d k : ℕ => (Icc 2 (n^7)).filter fun p =>
      p.Prime ∧ d^k < p^8 ∧ p^8 ≤ d^(k+1)
    let I := fun i d k : ℕ => ∑ p ∈ J d k,
      ((T d k).filter fun t => p^3 ≤ V i t ∧ p ∣ V i t).card
    ∀ d k : ℕ, 7 ≤ d → n < (d+1)^252 → 8 ≤ k → k < 16 →
      5 * I 3 d k ≤ 2 * (T d k).card

/-- Bound the total number of septic divisibility incidences in the next
short range of prime moduli, counted with multiplicity over distinct primes.
No estimate on intersections of the two divisibility events is needed. -/
def H2 : Prop :=
  ∀ n : ℕ, 210 < n → Nat.gcd n 42 = 1 →
    let s := fun t : ℕ × ℕ × ℕ => 3*t.1 + 5*t.2.1 + 7*t.2.2
    let raw := Finset.range (n/3+1) ×ˢ (Finset.range (n/5+1) ×ˢ Finset.range (n/7+1))
    let B := raw.filter fun t => s t ≤ n
    let V := fun (j : ℕ) (t : ℕ × ℕ × ℕ) =>
      (n-s t)^j + 3*t.1^j + 5*t.2.1^j + 7*t.2.2^j
    let pass := fun (v d k : ℕ) => v < v.minFac^3 ∨ d^k < v.minFac^8
    let T := fun d k => B.filter fun t => pass (V 3 t) d k ∧ pass (V 7 t) d k
    let J := fun d k : ℕ => (Icc 2 (n^7)).filter fun p =>
      p.Prime ∧ d^k < p^8 ∧ p^8 ≤ d^(k+1)
    let I := fun i d k : ℕ => ∑ p ∈ J d k,
      ((T d k).filter fun t => p^3 ≤ V i t ∧ p ∣ V i t).card
    ∀ d k : ℕ, 7 ≤ d → n < (d+1)^252 → 8 ≤ k → k < 16 →
      5 * I 7 d k ≤ 2 * (T d k).card

open Real

lemma tangent (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (k : ℕ) :
    x^(k+1) + ((k:ℝ)+1)*y*x^k ≤ (y+x)^(k+1) := by
  induction k with
  | zero => simp [add_comm]
  | succ k ih =>
    have H := mul_le_mul_of_nonneg_right ih (add_nonneg hy hx)
    rw [pow_succ (y+x) (k+1)]
    push_cast
    have hp : 0 ≤ ((k:ℝ)+1) * y^2 * x^k := by positivity
    simp only [pow_succ x] at H ⊢
    linarith only [H, hp]

/-- Intersect a progression with one residue class. -/
lemma range_length (p n j : ℕ) (hj : j < p) :
    ∃ k : ℕ, (∀ i, i < k ↔ j + p*i < n) ∧ |(k:ℝ) - n/(p:ℝ)| ≤ 1 := by
  have hp : 0 < p := by omega
  have hu := Nat.mod_add_div n p
  have hv := Nat.mod_lt n hp
  obtain ⟨k,h1,h2⟩ : ∃ k : ℕ, n ≤ j+p*k ∧ j+p*k < n+p := by
    by_cases h : j < n%p
    · refine ⟨n/p+1,?_⟩
      rw [Nat.mul_succ]
      omega
    exact ⟨n/p,by omega,by omega⟩
  refine ⟨k,?_,?_⟩
  · intro i
    constructor
    · intro hi
      have h := Nat.mul_le_mul_left p hi
      change p*(i+1) ≤ _ at h
      rw [Nat.mul_succ] at h
      omega
    · intro hi
      by_contra! he
      have := Nat.mul_le_mul_left p he
      omega
  · have hr : 0 < (p:ℝ) := by exact_mod_cast hp
    have hx : (n:ℝ) ≤ (p:ℝ)*k + p := by exact_mod_cast (show n ≤ p*k+p by omega)
    have hy : (p:ℝ)*k ≤ (n:ℝ) + p := by exact_mod_cast (show p*k ≤ n+p by omega)
    rw [abs_le,le_sub_iff_add_le,sub_le_iff_le_add']
    constructor
    · rw [← le_sub_iff_add_le', div_le_iff₀ hr]
      linarith
    · rw [← sub_le_iff_le_add,le_div_iff₀ hr]
      linarith

lemma sum_residue (p n j k : ℕ) (hj : j < p)
    (hk : ∀ i, i < k ↔ j + p*i < n) (r q : ℕ) (w : ℕ → ℝ) :
    (∑ i ∈ range n with i % p = j, w (r+q*i)) =
      ∑ i ∈ range k, w (r+q*j+(q*p)*i) := by
  symm
  apply sum_bij (fun i _ => j+p*i)
  · intro i hi
    exact mem_filter.mpr ⟨mem_range.mpr ((hk i).mp (mem_range.mp hi)),
      by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hj]⟩
  · intro i _ l _ he
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < p) (Nat.add_left_cancel he)
  · intro i hi
    obtain ⟨hn,hh⟩ := mem_filter.mp hi
    have he := Nat.mod_add_div i p
    rw [hh] at he
    exact ⟨i/p,mem_range.mpr ((hk _).mpr (by rw [he]; exact mem_range.mp hn)),he⟩
  · intro i _
    congr 1
    ring

lemma index_class (p r q : ℕ) (hp : Nat.Prime p) (hq : ¬ p ∣ q) (u : ZMod p) :
    ∃ j : ℕ, j < p ∧ ∀ i : ℕ, ((r+q*i : ℕ) : ZMod p) = u ↔ i%p = j := by
  have : Fact p.Prime := ⟨hp⟩
  have hne : (q : ZMod p) ≠ 0 := by rwa [Ne,ZMod.natCast_eq_zero_iff]
  let t := (u - r)/(q : ZMod p)
  refine ⟨t.val,t.val_lt,?_⟩
  intro i
  calc
    ((r+q*i : ℕ) : ZMod p) = u ↔ (i : ZMod p) = t := by
      dsimp only [t]
      rw [Nat.cast_add,Nat.cast_mul,eq_div_iff hne,eq_sub_iff_add_eq,mul_comm (i : ZMod p),add_comm]
    _ ↔ (i : ZMod p) = (t.val : ZMod p) := by rw [ZMod.natCast_zmod_val]
    _ ↔ i%p = t.val := by
      rw [ZMod.natCast_eq_natCast_iff]
      change (i % p = t.val % p) ↔ _
      rw [Nat.mod_eq_of_lt t.val_lt]

lemma factorial_valuation (d p : ℕ) (hp : p.Prime) :
    d/p ≤ d.factorial.factorization p := by
  let b := Nat.log p d + 2
  rw [Nat.factorization_factorial hp (show Nat.log p d < b by dsimp [b]; omega)]
  have h := single_le_sum (f := fun i => d / p^i) (s := Ico 1 b)
    (fun _ _ => Nat.zero_le _) (show 1 ∈ Ico 1 b by simp [b])
  simpa using h

lemma logs_of_powers (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p) (e : ℕ → ℕ) :
    (∑ p ∈ P, (e p : ℝ) * log p) = log ((∏ p ∈ P, p ^ e p : ℕ) : ℝ) := by
  rw [Nat.cast_prod,log_prod]
  · exact sum_congr rfl (fun i _ => by rw [Nat.cast_pow,log_pow])
  · intro p h
    have hpos := (hp p h).pos
    positivity

lemma factorial_sum (P : Finset ℕ) (d : ℕ)
    (hp : ∀ p ∈ P, Nat.Prime p ∧ p ≤ d) :
    (∑ p ∈ P, ((d / p : ℕ) : ℝ) * log p) ≤ (d:ℝ) * log d := by
  let A := d.factorial.primeFactors
  have hnf := Nat.factorial_ne_zero d
  have ha : ∀ p ∈ A, Nat.Prime p := fun _ h => Nat.prime_of_mem_primeFactors h
  have hsub : P ⊆ A := by
    intro p h
    obtain ⟨h1,h2⟩ := hp p h
    exact Nat.mem_primeFactors.mpr ⟨h1,h1.dvd_factorial.mpr h2,hnf⟩
  have hfull := logs_of_powers A ha (fun p => d.factorial.factorization p)
  change (∑ p ∈ A, (d.factorial.factorization p : ℝ) * log p) =
    log ((∏ p ∈ d.factorial.primeFactors, p ^ d.factorial.factorization p : ℕ) : ℝ) at hfull
  rw [← Nat.prod_primeFactors_pow_factorization hnf] at hfull
  calc
    _ ≤ ∑ p ∈ P, (d.factorial.factorization p : ℝ) * log p := by
      apply sum_le_sum
      intro p h
      have hpr := (hp p h).1
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast factorial_valuation d p hpr)
        (log_nonneg (by exact_mod_cast hpr.one_lt.le))
    _ ≤ ∑ p ∈ A, (d.factorial.factorization p : ℝ) * log p := by
      apply sum_le_sum_of_subset_of_nonneg hsub
      intro p h _
      exact mul_nonneg (by positivity) (log_nonneg (by exact_mod_cast (ha p h).one_lt.le))
    _ = log (d.factorial : ℝ) := hfull
    _ ≤ log ((d : ℝ)^d) := log_le_log (by positivity) (by exact_mod_cast Nat.factorial_le_pow d)
    _ = _ := log_pow _ _

lemma primorial_sum (P : Finset ℕ) (d : ℕ)
    (hp : ∀ p ∈ P, Nat.Prime p ∧ p ≤ d) :
    (∑ p ∈ P, log p) ≤ (d:ℝ) * log 4 := by
  let A := (range (d+1)).filter Nat.Prime
  have ha : ∀ p ∈ A, Nat.Prime p := fun _ h => (mem_filter.mp h).2
  have hsub : P ⊆ A := by
    intro p h
    obtain ⟨h1,h2⟩ := hp p h
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),h1⟩
  have hfull := logs_of_powers A ha (fun _ => 1)
  simp only [Nat.cast_one,one_mul,pow_one] at hfull
  calc
    _ ≤ ∑ p ∈ A, log p := by
      apply sum_le_sum_of_subset_of_nonneg hsub
      intro p h _
      exact log_nonneg (by exact_mod_cast (ha p h).one_lt.le)
    _ = log (primorial d : ℝ) := hfull
    _ ≤ log ((4:ℝ)^d) := log_le_log (by exact_mod_cast primorial_pos d)
      (by exact_mod_cast primorial_le_four_pow d)
    _ = _ := log_pow _ _

/-- Elementary upper bound for the sum of log p / p, using the
first term of Legendre's formula and the primorial estimate. -/
theorem log_mass (P : Finset ℕ) (d : ℕ) (hd : 0 < d)
    (hp : ∀ p ∈ P, Nat.Prime p ∧ p ≤ d) :
    (∑ p ∈ P, log p / p) ≤ log d + log 4 := by
  have hr : 0 < (d:ℝ) := by exact_mod_cast hd
  apply le_of_mul_le_mul_left _ hr
  rw [mul_sum,mul_add]
  refine le_trans ?_ (add_le_add (factorial_sum P d hp) (primorial_sum P d hp))
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro p h
  have hpr := (hp p h).1
  have hpos : 0 < (p:ℝ) := by exact_mod_cast hpr.pos
  have hlt : (d:ℝ)/p ≤ ((d / p : ℕ) : ℝ)+1 := by
    rw [div_le_iff₀ hpos,mul_comm]
    exact_mod_cast (Nat.lt_mul_div_succ d hpr.pos).le
  have hlog := log_nonneg (by exact_mod_cast hpr.one_lt.le : 1 ≤ (p:ℝ))
  rw [← one_mul (log (p:ℝ))] -- expose the single copy on the right
  convert mul_le_mul_of_nonneg_right hlt hlog using 1 <;> ring

lemma log_four_bound (d : ℕ) (hd : 101 ≤ d) : 3 * log 4 ≤ log d := by
  have hh := log_le_log (by norm_num : (0:ℝ) < 4^3)
    (by exact_mod_cast (show 4^3 ≤ d by omega) : (4:ℝ)^3 ≤ d)
  rw [log_pow] at hh
  norm_num at hh
  exact hh

lemma log_prime_bound (p : ℕ) (hp : 100 < p) : 4 ≤ log p := by
  have hpos : 0 < (p:ℝ) := by exact_mod_cast (show 0 < p by omega)
  rw [le_log_iff_exp_le hpos]
  have h := pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_three.le 4
  rw [← exp_nat_mul] at h
  norm_num at h
  exact h.trans (by exact_mod_cast (show 81 ≤ p by omega))

lemma factorial_tail (x : ℝ) (hx : 0 ≤ x) (hl : x ≤ 27)
    (j n : ℕ) (hn : 106 + 2*j ≤ n) :
    x^n / (n.factorial : ℝ) ≤ (7/10:ℝ)^(106+2*j) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn' : (106:ℝ) ≤ n := by exact_mod_cast (show 106 ≤ n by omega)
  have h1 : x/n * exp 1 ≤ 7/10 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hp]
    have he := exp_one_lt_d9
    linarith [mul_le_mul_of_nonneg_right hl (exp_pos 1).le]
  have h2 := Real.pow_div_factorial_le_exp n hp.le n
  calc
    _ = (x/n)^n * ((n:ℝ)^n / (n.factorial:ℝ)) := by
      rw [div_pow]
      field_simp
    _ ≤ (x/n)^n * exp n := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = (x/n * exp 1)^n := by rw [mul_pow,← exp_nat_mul,mul_one]
    _ ≤ (7/10:ℝ)^n := pow_le_pow_left₀ (by positivity) h1 _
    _ ≤ _ := pow_le_pow_of_le_one (by norm_num) (by norm_num) hn

lemma lower_product {a b c d e f : ℝ}
    (h1 : a ≤ b) (h2 : b ≤ c) (h3 : d ≤ e) (h4 : e ≤ f)
    (hb : 0 ≤ b) (he : 0 ≤ e) :
    c*d - (c*f - a*f) ≤ b*e := by
  linarith only [mul_nonneg (hb.trans h2) (sub_nonneg.mpr h3),
    mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr h4),
    mul_nonneg (sub_nonneg.mpr h1) (he.trans h4)]


/- A uniform interval estimate with arbitrary exclusions of at most ten
residues per prime. We keep the proof's model averages and error estimates
local. Every bound is uniform in both the initial value and the step. -/
set_option maxHeartbeats 6400000 in
set_option maxRecDepth 6000 in
lemma brun_interval (S₀ : (p : ℕ) → Finset (ZMod p)) (P₀ : Finset ℕ)
    (d₀ r₀ q₀ N₀ : ℕ) (hd₀ : 101 ≤ d₀)
    (hp₀ : ∀ p ∈ P₀, Nat.Prime p ∧ p ≤ d₀ ∧ (S₀ p).card ≤ 10 ∧ 100 < p)
    (hq₀ : ∀ p ∈ P₀, ¬ p ∣ q₀) (hn₀ : 4*d₀^220 ≤ N₀) :
    ∃ i : ℕ, i < N₀ ∧ ∀ p ∈ P₀, ((r₀+q₀*i : ℕ) : ZMod p) ∉ S₀ p := by
  /- Finite inclusion and exclusion up to order k. -/
  let cut : List ℕ → ℕ → (ℕ → ℝ) → ℝ := fun L =>
    L.foldr (fun p g => fun k f =>
      match k with
      | 0 => 1
      | i+1 => g (i+1) f - f p * g i f) (fun _ _ => 1)
  have cut_nil (k : ℕ) (f : ℕ → ℝ) : cut [] k f = 1 := rfl
  have cut_cons (p : ℕ) (ps : List ℕ) (k : ℕ) (f : ℕ → ℝ) :
      cut (p::ps) (k+1) f = cut ps (k+1) f - f p * cut ps k f := by
    rfl
  let mass (ps : List ℕ) (f : ℕ → ℝ) := (ps.map f).sum
  let survive (ps : List ℕ) (f : ℕ → ℝ) := (ps.map fun p => 1 - f p).prod

  have mass_nil (f : ℕ → ℝ) : mass [] f = 0 := rfl
  have survive_nil (f : ℕ → ℝ) : survive [] f = 1 := rfl
  have mass_cons (p : ℕ) (ps : List ℕ) (f : ℕ → ℝ) :
      mass (p :: ps) f = f p + mass ps f := by simp [mass]
  have survive_cons (p : ℕ) (ps : List ℕ) (f : ℕ → ℝ) :
      survive (p :: ps) f = (1 - f p) * survive ps f := by simp [survive]
  have cut_zero (ps : List ℕ) (f : ℕ → ℝ) : cut ps 0 f = 1 := by
    cases ps <;> rfl

  have basic (ps : List ℕ) (f : ℕ → ℝ) (hf : ∀ p ∈ ps, 0 ≤ f p ∧ f p ≤ 1) :
      0 ≤ mass ps f ∧ 0 ≤ survive ps f ∧ survive ps f ≤ 1 ∧ 1 - survive ps f ≤ mass ps f := by
    induction ps with
    | nil => simp [mass_nil,survive_nil]
    | cons p ps ih =>
      obtain ⟨ha,hb⟩ := hf p (by simp)
      obtain ⟨hc,hd,he,hg⟩ := ih (fun q h => hf q (List.mem_cons_of_mem _ h))
      rw [mass_cons,survive_cons]
      refine ⟨add_nonneg ha hc, mul_nonneg (sub_nonneg.mpr hb) hd, ?_, ?_⟩
      · exact (mul_le_of_le_one_left hd (by linarith)).trans he
      · linarith [mul_le_of_le_one_right ha he]

  /- Alternating bounds for arbitrary numbers in the unit interval. -/
  have bonferroni (ps : List ℕ) (f : ℕ → ℝ) (hf : ∀ p ∈ ps, 0 ≤ f p ∧ f p ≤ 1)
      (j : ℕ) : cut ps (2*j+1) f ≤ survive ps f ∧ survive ps f ≤ cut ps (2*j) f := by
    induction ps generalizing j with
    | nil => simp [cut_nil,survive_nil]
    | cons p ps ih =>
      have ha := (hf p (by simp)).1
      have ht : ∀ q ∈ ps, 0 ≤ f q ∧ f q ≤ 1 := fun q h => hf q (List.mem_cons_of_mem _ h)
      obtain ⟨lo,hi⟩ := ih ht j
      constructor
      · rw [cut_cons, survive_cons]
        linarith [mul_le_mul_of_nonneg_left hi ha]
      · cases j with
        | zero => simpa only [Nat.mul_zero,cut_zero] using (basic _ _ hf).2.2.1
        | succ j =>
          rw [Nat.mul_succ] at hi
          change survive (p :: ps) f ≤ cut (p :: ps) (2*j+1+1) f
          rw [cut_cons,survive_cons]
          have lo' := (ih ht j).1
          change survive ps f ≤ cut ps (2*j+1+1) f at hi
          linarith [mul_le_mul_of_nonneg_left lo' ha]

  /- Bound the first omitted elementary symmetric sum without enumerating subsets. -/
  have remainder (ps : List ℕ) (f : ℕ → ℝ) (hf : ∀ p ∈ ps, 0 ≤ f p ∧ f p ≤ 1)
      (k : ℕ) :
      |cut ps k f - survive ps f| ≤ (mass ps f)^(k+1) / (Nat.factorial (k+1) : ℝ) := by
    induction ps generalizing k with
    | nil =>
      simp only [cut_nil,survive_nil,sub_self,abs_zero,mass_nil]
      positivity
    | cons p ps ih =>
      have ha := (hf p (by simp)).1
      have ht : ∀ q ∈ ps, 0 ≤ f q ∧ f q ≤ 1 := fun q h => hf q (List.mem_cons_of_mem _ h)
      cases k with
      | zero =>
        have hb := (basic _ _ hf).2.2
        rw [cut_zero, abs_of_nonneg (sub_nonneg.mpr hb.1)]
        simpa using hb.2
      | succ k =>
        rw [cut_cons, survive_cons, mass_cons]
        have he :
            cut ps (k+1) f - f p * cut ps k f - (1 - f p) * survive ps f =
            (cut ps (k+1) f - survive ps f) - f p * (cut ps k f - survive ps f) := by ring
        rw [he]
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_of_nonneg ha]
        refine (add_le_add (ih ht (k+1)) (mul_le_mul_of_nonneg_left (ih ht k) ha)).trans ?_
        rw [Nat.factorial_succ (k+1), Nat.cast_mul]
        have htang := tangent (mass ps f) (f p) (basic ps f ht).1 ha (k+1)
        have hpos : 0 < (Nat.factorial (k+1) : ℝ) := by positivity
        have he' : ((k + 1 + 1 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
        rw [he']
        field_simp
        linarith only [htang]

  /- An error bound uniform over progressions whose step avoids P.
  We also control the absolute value of the model average. -/
  let Regular := fun (P : Finset ℕ) (w : ℕ → ℝ) (m D : ℝ) =>
    |m| ≤ D ∧ ∀ (r q N : ℕ), (∀ p ∈ P, ¬ p ∣ q) →
      |(∑ i ∈ range N, w (r+q*i)) - N*m| ≤ D

  have reg_nonneg {P : Finset ℕ} {w : ℕ → ℝ} {m D : ℝ} (h : Regular P w m D) : 0 ≤ D := (abs_nonneg m).trans h.1

  have reg_weaken {E : ℝ} {P : Finset ℕ} {w : ℕ → ℝ} {m D : ℝ} (h : Regular P w m D) {Q : Finset ℕ} (hP : P ⊆ Q)
      (hD : D ≤ E) : Regular Q w m E :=
    ⟨h.1.trans hD, fun r q n hq =>
      (h.2 r q n (fun p hp => hq p (hP hp))).trans hD⟩

  have reg_sub {v : ℕ → ℝ} {a E : ℝ} {P : Finset ℕ} {w : ℕ → ℝ} {m D : ℝ} (h : Regular P w m D) (g : Regular P v a E) :
      Regular P (fun x => w x - v x) (m-a) (D+E) := by
    refine ⟨(abs_sub _ _).trans (add_le_add h.1 g.1),?_⟩
    intro r q n hq
    rw [sum_sub_distrib,mul_sub,sub_sub_sub_comm]
    exact (abs_sub _ _).trans (add_le_add (h.2 r q n hq) (g.2 r q n hq))

  have regular_one : Regular ∅ (fun _ => 1) 1 1 := by
    constructor
    · simp
    · intro r q n _
      simp

  have reg_slice {P : Finset ℕ} {w : ℕ → ℝ} {m D : ℝ} (h : Regular P w m D) (p : ℕ) (hp : p.Prime)
      (hsep : ∀ l ∈ P, l.Prime ∧ l ≠ p)
      (r q n : ℕ) (hq : ∀ l ∈ insert p P, ¬ l ∣ q) (u : ZMod p) :
      |(∑ i ∈ range n with ((r+q*i : ℕ) : ZMod p) = u, w (r+q*i)) -
        (n:ℝ) / p * m| ≤ 2*D := by
    have hqp : ∀ l ∈ P, ¬ l ∣ q*p := by
      intro l hl hd
      obtain ⟨hlp,hne⟩ := hsep l hl
      rcases hlp.dvd_mul.mp hd with hh|hh
      · exact hq l (mem_insert_of_mem hl) hh
      · exact hne ((Nat.prime_dvd_prime_iff_eq hlp hp).mp hh)
    obtain ⟨j,hj,he⟩ := index_class p r q hp (hq p (mem_insert_self _ _)) u
    obtain ⟨k,hk,hd⟩ := range_length p n j hj
    simp only [he]
    rw [sum_residue p n j k hj hk]
    have hh := h.2 (r+q*j) (q*p) k hqp
    have hm : |(k:ℝ)*m - n/(p:ℝ)*m| ≤ D := by
      rw [← sub_mul,abs_mul]
      simpa only [one_mul] using mul_le_mul hd h.1 (abs_nonneg _) zero_le_one
    rw [two_mul]
    exact (abs_sub_le _ ((k:ℝ)*m) _).trans (add_le_add hh hm)

  /- Set of forbidden classes for each prime. -/
  let Classes := (p : ℕ) → Finset (ZMod p)

  let hit (S : Classes) (x p : ℕ) : ℝ := if (x : ZMod p) ∈ S p then 1 else 0

  let rate (S : Classes) (p : ℕ) : ℝ := (S p).card / (p:ℝ)

  have hit_unit (S : Classes) (x p : ℕ) : 0 ≤ hit S x p ∧ hit S x p ≤ 1 := by
    unfold hit
    split <;> simp

  have rate_nonneg (S : Classes) (p : ℕ) : 0 ≤ rate S p := by
    unfold rate
    positivity

  have rate_le (S : Classes) (p : ℕ) (hp : 100 < p) (h : (S p).card ≤ 10) :
      rate S p ≤ 1/10 := by
    have hpos : 0 < (p:ℝ) := by exact_mod_cast (show 0 < p by omega)
    unfold rate
    rw [div_le_iff₀ hpos]
    have hu : ((S p).card:ℝ) ≤ 10 := by exact_mod_cast h
    have hv : 100 < (p:ℝ) := by exact_mod_cast hp
    linarith

  have reg_hit_mul {P : Finset ℕ} {w : ℕ → ℝ} {m D : ℝ} (h : Regular P w m D) (S : Classes)
      (p : ℕ) (hp : p.Prime) (hl : 100 < p) (hc : (S p).card ≤ 10)
      (hsep : ∀ l ∈ P, l.Prime ∧ l ≠ p) :
      Regular (insert p P) (fun x => hit S x p * w x) (rate S p * m) (20*D) := by
    have hD := reg_nonneg h
    constructor
    · rw [abs_mul,abs_of_nonneg (rate_nonneg S p)]
      exact mul_le_mul (by linarith [rate_le S p hl hc] : rate S p ≤ 20) h.1
        (abs_nonneg _) (by norm_num)
    intro r q n hq
    have he : (∑ i ∈ range n, hit S (r+q*i) p * w (r+q*i)) =
        ∑ u ∈ S p, ∑ i ∈ range n with ((r+q*i : ℕ) : ZMod p) = u, w (r+q*i) := by
      simp only [sum_filter]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      simp [hit]
    have hm : (n:ℝ) * (rate S p * m) = ∑ _u ∈ S p, (n:ℝ) / p * m := by
      rw [sum_const,nsmul_eq_mul]
      unfold rate
      ring
    rw [he,hm,← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum (fun u _ => reg_slice h p hp hsep r q n hq u)).trans ?_
    rw [sum_const,nsmul_eq_mul]
    have hcard : ((S p).card:ℝ) ≤ 10 := by exact_mod_cast hc
    linarith [mul_le_mul_of_nonneg_right hcard hD]

  have mass_list (S : Classes) (P : Finset ℕ) :
      mass P.toList (rate S) = ∑ p ∈ P, rate S p := by
    unfold mass
    rw [← List.sum_toFinset _ P.nodup_toList,Finset.toList_toFinset]

  have survival_list (S : Classes) (P : Finset ℕ) :
      survive P.toList (rate S) = ∏ p ∈ P, (1 - rate S p) := by
    unfold survive
    rw [← List.prod_toFinset _ P.nodup_toList,Finset.toList_toFinset]

  have weighted_mass (S : Classes) (P : Finset ℕ) (d : ℕ) (hd : 0 < d)
      (hp : ∀ p ∈ P, Nat.Prime p ∧ p ≤ d ∧ (S p).card ≤ 10)
      (c : ℝ) (hc : ∀ p ∈ P, c ≤ log p) :
      c * mass P.toList (rate S) ≤ 10*(log d + log 4) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (log_mass P d hd (fun p h => ⟨(hp p h).1,(hp p h).2.1⟩)) (by norm_num : (0:ℝ) ≤ 10))
    rw [mass_list, mul_sum,mul_sum]
    apply sum_le_sum
    intro p h
    obtain ⟨hpr,_,hu⟩ := hp p h
    have hnp : 0 ≤ log p := log_nonneg (by exact_mod_cast hpr.one_lt.le)
    have hs : ((S p).card : ℝ) ≤ 10 := by exact_mod_cast hu
    unfold rate
    rw [← mul_div_assoc,← mul_div_assoc,mul_comm (10:ℝ)]
    exact div_le_div_of_nonneg_right
      (mul_le_mul (hc p h) hs (by positivity) hnp) (by positivity)

  have block_mass (S : Classes) (P : Finset ℕ) (d : ℕ) (hd : 101 ≤ d)
      (hp : ∀ p ∈ P, Nat.Prime p ∧ p ≤ d ∧ (S p).card ≤ 10)
      (hl : ∀ p ∈ P, d.sqrt < p) :
      mass P.toList (rate S) ≤ 27 := by
    have hlog := log_prime_bound d (by omega)
    have hc : ∀ p ∈ P, log d / 2 ≤ log p := by
      intro p h
      have hg := (Nat.sqrt_lt.mp (hl p h)).le
      have hh := log_le_log (by exact_mod_cast (show 0 < d by omega) : (0:ℝ) < d)
        (by exact_mod_cast hg : (d:ℝ) ≤ (p:ℝ)*p)
      rw [← sq,log_pow] at hh
      norm_num at hh
      linarith
    have hm := weighted_mass S P d (by omega) hp _ hc
    apply le_of_mul_le_mul_left _ (by linarith : 0 < log d / 2)
    linarith [log_four_bound d hd]

  have exp_lower (ps : List ℕ) (f : ℕ → ℝ)
      (hf : ∀ p ∈ ps, 0 ≤ f p ∧ f p ≤ 1/10) :
      exp (-(10/9) * mass ps f) ≤ survive ps f := by
    induction ps with
    | nil => simp [mass_nil,survive_nil]
    | cons p ps ih =>
      obtain ⟨ha,hb⟩ := hf p (by simp)
      have ht := ih (fun q h => hf q (List.mem_cons_of_mem _ h))
      have he : exp (-(10/9) * f p) ≤ 1 - f p := by
        rw [neg_mul,exp_neg,inv_eq_one_div,div_le_iff₀ (exp_pos _)]
        have h1 := mul_le_mul_of_nonneg_left (add_one_le_exp (10/9 * f p))
          (show 0 ≤ 1 - f p by linarith)
        linarith [mul_le_mul_of_nonneg_left hb ha]
      rw [mass_cons,mul_add,exp_add,survive_cons]
      exact mul_le_mul he ht (exp_pos _).le (by linarith)

  have global_density (S : Classes) (P : Finset ℕ) (d : ℕ) (hd : 101 ≤ d)
      (hp : ∀ p ∈ P, Nat.Prime p ∧ p ≤ d ∧ (S p).card ≤ 10 ∧ 100 < p) :
      1/(d:ℝ)^4 ≤ ∏ p ∈ P, (1 - rate S p) := by
    have hlog := log_prime_bound d (by omega)
    have hm := weighted_mass S P d (by omega)
      (fun p h => ⟨(hp p h).1,(hp p h).2.1,(hp p h).2.2.1⟩) 4
      (fun p h => log_prime_bound p (hp p h).2.2.2)
    have hf : ∀ p ∈ P.toList, 0 ≤ rate S p ∧ rate S p ≤ 1/10 := by
      intro p h
      obtain ⟨_,_,hc,hl⟩ := hp p (mem_toList.mp h)
      exact ⟨rate_nonneg S p,rate_le S p hl hc⟩
    rw [← survival_list]
    refine le_trans ?_ (exp_lower _ _ hf)
    have hpos : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
    rw [one_div,← exp_log (pow_pos hpos 4),← exp_neg,log_pow,exp_le_exp]
    norm_num
    linarith [log_four_bound d hd]

  let slack (j : ℕ) := (1/8:ℝ) * (1/2)^j

  have slack_pos (j : ℕ) : 0 < slack j := by unfold slack; positivity

  have slack_succ (j : ℕ) : 2 * slack (j+1) = slack j := by
    unfold slack
    rw [pow_succ]
    ring

  have tail_numeric (j : ℕ) :
      2 * (7/10:ℝ)^(106+2*j) ≤ slack (j+1) * exp (-30) := by
    have he : 1 / (3:ℝ)^30 ≤ exp (-30) := by
      rw [exp_neg,one_div]
      have h := pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_three.le 30
      rw [← Real.exp_nat_mul] at h
      norm_num at h ⊢
      simpa only [one_div] using one_div_le_one_div_of_le (exp_pos 30) h
    refine le_trans ?_ (mul_le_mul_of_nonneg_left he (slack_pos _).le)
    rw [pow_add,pow_mul]
    have hs := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ (7/10)^2)
      (by norm_num : (7/10:ℝ)^2 ≤ 1/2) j
    have hh := mul_le_mul (by norm_num :
      2 * (7/10:ℝ)^106 ≤ 1/8 * (1/2) * (1/3^30)) hs (by positivity) (by positivity)
    unfold slack
    rw [pow_succ]
    convert hh using 1 <;> ring

  have block_bounds (j : ℕ) (ps : List ℕ) (f : ℕ → ℝ)
      (hf : ∀ p ∈ ps, 0 ≤ f p ∧ f p ≤ 1/10) (hm : mass ps f ≤ 27) :
      survive ps f ≤ cut ps (106+2*j) f ∧
        (1 - slack (j+1)) * cut ps (106+2*j) f ≤ cut ps (105+2*j) f := by
    have hu : ∀ p ∈ ps, 0 ≤ f p ∧ f p ≤ 1 := fun p h => ⟨(hf p h).1,
      (hf p h).2.trans (by norm_num)⟩
    have hh := (bonferroni ps f hu (53+j)).2
    rw [show 2*(53+j) = 106+2*j by omega] at hh
    refine ⟨hh,?_⟩
    have hpos := (basic ps f hu).1
    have ht (m : ℕ) (h : 105+2*j ≤ m) :=
      (remainder ps f hu m).trans (factorial_tail _ hpos hm j _ (by omega))
    have h1 := (abs_le.mp (ht (106+2*j) (by omega))).2
    have h2 := (abs_le.mp (ht (105+2*j) le_rfl)).1
    have h3 : exp (-30) ≤ cut ps (106+2*j) f :=
      le_trans (Real.exp_le_exp.mpr (by linarith)) ((exp_lower ps f hf).trans hh)
    have h4 := (tail_numeric j).trans (mul_le_mul_of_nonneg_left h3 (slack_pos _).le)
    linarith only [h1,h2,h4]

  let work (d : ℝ) (l k : ℕ) := Real.exp (40 * l / d) * (d/2)^k

  have work_one (d : ℝ) (hd : 2 ≤ d) (l k : ℕ) : 1 ≤ work d l k := by
    have hd' : 0 < d := by linarith
    exact one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by positivity))
      (one_le_pow₀ (by linarith : 1 ≤ d/2))

  have work_step (d : ℝ) (hd : 2 ≤ d) (l k : ℕ) :
      work d l (k+1) + 20 * work d l k ≤ work d (l+1) (k+1) := by
    have hd' : 0 < d := by linarith
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (40/d))
      (show 0 ≤ work d l (k+1) from le_trans zero_le_one (work_one d hd l _))
    calc
      _ = work d l (k+1) * (40/d + 1) := by
        unfold work
        rw [pow_succ]
        field_simp
        ring
      _ ≤ work d l (k+1) * Real.exp (40/d) := h
      _ = _ := by
        unfold work
        push_cast
        rw [show 40*((l:ℝ)+1)/d = 40*l/d + 40/d by ring, Real.exp_add]
        ring

  have work_large (d : ℝ) (hd : 2 ≤ d) (l k : ℕ)
      (hl : (l:ℝ) ≤ d) (hk : 105 ≤ k) :
      3 * work d l k ≤ d^k := by
    have hd' : 0 < d := by linarith
    have he : 40*(l:ℝ)/d ≤ 40 := by rw [div_le_iff₀ hd']; linarith
    have he' : Real.exp 40 ≤ (3:ℝ)^40 := by
      have h := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le 40
      rw [← Real.exp_nat_mul] at h
      norm_num at h ⊢
      exact h
    have h2 : 3 * Real.exp (40*l/d) ≤ (2:ℝ)^k := by
      calc
        _ ≤ 3 * (3:ℝ)^40 := mul_le_mul_of_nonneg_left
          ((Real.exp_le_exp.mpr he).trans he') (by norm_num)
        _ ≤ 2^105 := by norm_num
        _ ≤ 2^k := pow_le_pow_right₀ (by norm_num) hk
    unfold work
    rw [← mul_assoc,div_pow]
    apply le_trans (mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ d^k/2^k))
    exact le_of_eq (mul_div_cancel₀ _ (by positivity))

  /- The cost is measured on all progressions, so one more local class
  can be imposed without opening up the full Chinese remainder period. -/
  have regular_cut (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p)
      (w : ℕ → ℝ) (m D : ℝ) (hw : Regular P w m D)
      (S : Classes) (d : ℝ) (hd : 2 ≤ d)
      (ps : List ℕ) (hnd : ps.Nodup)
      (hs : ∀ p ∈ ps, p ∉ P ∧ Nat.Prime p ∧ 100 < p ∧ (S p).card ≤ 10)
      (k : ℕ) :
      Regular (ps.toFinset ∪ P) (fun x => cut ps k (hit S x) * w x)
        (cut ps k (rate S) * m) (work d ps.length k * D) := by
    have small (l k : ℕ) : D ≤ work d l k * D :=
      le_mul_of_one_le_left (reg_nonneg hw) (work_one d hd l k)
    induction ps generalizing k with
    | nil =>
      simp only [List.toFinset_nil,empty_union,cut_nil,one_mul,List.length_nil]
      exact reg_weaken hw (Finset.Subset.refl _) (small 0 k)
    | cons p ps ih =>
      obtain ⟨hn,hnd⟩ := List.nodup_cons.mp hnd
      obtain ⟨hne,hp,hl,hc⟩ := hs p (by simp)
      have ht : ∀ q ∈ ps, q ∉ P ∧ Nat.Prime q ∧ 100 < q ∧ (S q).card ≤ 10 :=
        fun q h => hs q (List.mem_cons_of_mem p h)
      have hsep : ∀ l ∈ ps.toFinset ∪ P, l.Prime ∧ l ≠ p := by
        intro l hh
        rcases mem_union.mp hh with ha|ha
        · have hl' := List.mem_toFinset.mp ha
          exact ⟨(ht l hl').2.1, fun he => hn (he ▸ hl')⟩
        · exact ⟨hP l ha,fun he => hne (he ▸ ha)⟩
      rw [List.toFinset_cons,insert_union,List.length_cons]
      cases k with
      | zero =>
        simp only [cut_zero,one_mul]
        exact reg_weaken hw (fun l h => mem_insert_of_mem (mem_union_right _ h)) (small _ _)
      | succ k =>
        have h1 := ih hnd ht (k+1)
        have h2 := reg_hit_mul (w := fun x => cut ps k (hit S x) * w x)
          (m := cut ps k (rate S) * m) (D := work d ps.length k * D) (ih hnd ht k) S p hp hl hc hsep
        have h3 := reg_sub (w := fun x => cut ps (k+1) (hit S x) * w x)
          (v := fun x => hit S x p * (cut ps k (hit S x) * w x))
          (reg_weaken (w := fun x => cut ps (k+1) (hit S x) * w x)
            h1 (subset_insert p _) le_rfl) h2
        simp only [cut_cons,sub_mul,mul_assoc]
        refine reg_weaken (w := fun x => cut ps (k+1) (hit S x) * w x -
          hit S x p * (cut ps k (hit S x) * w x)) h3 (Finset.Subset.refl _) ?_
        rw [← mul_assoc (20:ℝ),← add_mul]
        exact mul_le_mul_of_nonneg_right (work_step d hd _ _) (reg_nonneg hw)

  let budget (d j : ℕ) : ℝ := (d:ℝ)^(216+4*j)

  let density (S : Classes) (P : Finset ℕ) := ∏ p ∈ P, (1 - rate S p)
  let good (S : Classes) (P : Finset ℕ) (x : ℕ) := ∏ p ∈ P, (1 - hit S x p)

  have good_nonneg (S : Classes) (P : Finset ℕ) (x : ℕ) : 0 ≤ good S P x :=
    prod_nonneg (fun p _ => sub_nonneg.mpr (hit_unit S x p).2)

  let valid (S : Classes) (P : Finset ℕ) (d : ℕ) : Prop :=
    ∀ p ∈ P, Nat.Prime p ∧ p ≤ d ∧ (S p).card ≤ 10 ∧ 100 < p

  have density_nonneg {S : Classes} {P : Finset ℕ} {d : ℕ} (hp : valid S P d) :
      0 ≤ density S P := by
    apply prod_nonneg
    intro p h
    have hr := rate_le S p (hp p h).2.2.2 (hp p h).2.2.1
    linarith

  have valid_card {S : Classes} {P : Finset ℕ} {d : ℕ} (hp : valid S P d) :
      P.card ≤ d := by
    have sub : P ⊆ Ioc 0 d := by
      intro p h
      exact mem_Ioc.mpr ⟨(hp p h).1.pos,(hp p h).2.1⟩
    simpa using card_le_card sub

  have budget_step (d j : ℕ) :
      (d:ℝ)^(106+2*j) * budget d.sqrt (j+1) ≤ budget d j := by
    have hs : (d.sqrt:ℝ)^2 ≤ d := by
      rw [sq]
      exact_mod_cast Nat.sqrt_le d
    unfold budget
    rw [show 216 + 4*(j+1) = 2 * (110+2*j) by omega,pow_mul]
    rw [show 216 + 4*j = 106+2*j + (110+2*j) by omega,pow_add (d:ℝ) (106+2*j) (110+2*j)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) hs _) (by positivity)

  have block_regular {S : Classes} {P B : Finset ℕ} {d j : ℕ}
      (hd : 101 ≤ d) (hp : valid S P d.sqrt) (hb : valid S B d)
      (hdis : Disjoint B P) (w : ℕ → ℝ) (m : ℝ)
      (hw : Regular P w m (budget d.sqrt (j+1))) (k : ℕ)
      (hk : 105 ≤ k) (hku : k ≤ 106+2*j) :
      Regular (B ∪ P) (fun x => cut B.toList k (hit S x) * w x)
        (cut B.toList k (rate S) * m) (budget d j / 3) := by
    have hd' : (2:ℝ) ≤ d := by exact_mod_cast (show 2 ≤ d by omega)
    have hv : ∀ p ∈ B.toList, p ∉ P ∧ Nat.Prime p ∧ 100 < p ∧ (S p).card ≤ 10 := by
      intro p h
      have hh := mem_toList.mp h
      obtain ⟨ha,_,hc,hl⟩ := hb p hh
      exact ⟨disjoint_left.mp hdis hh,ha,hl,hc⟩
    have hctrl := regular_cut P (fun p h => (hp p h).1) w m _ hw S d hd' B.toList
      B.nodup_toList hv k
    rw [toList_toFinset,length_toList] at hctrl
    refine reg_weaken (w := fun x => cut B.toList k (hit S x) * w x)
      (m := cut B.toList k (rate S) * m) (D := work d B.card k * budget d.sqrt (j+1))
      hctrl (Finset.Subset.refl _) ?_
    have hsize := work_large _ hd' B.card k (by exact_mod_cast valid_card hb) hk
    have hu := hsize.trans (pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ d) hku)
    have hh := (mul_le_mul_of_nonneg_right hu (reg_nonneg hw)).trans (budget_step d j)
    linarith only [hh]

  /- The two controlled weights enclose the actual indicator. The lower
  model average loses at most a fixed fraction of the upper one. -/
  let Bracket := fun (S : Classes) (P : Finset ℕ) (d j : ℕ) =>
    ∃ (lo hi : ℕ → ℝ) (l u : ℝ), Regular P lo l (budget d j) ∧
      Regular P hi u (budget d j) ∧
      (∀ x, lo x ≤ good S P x ∧ good S P x ≤ hi x) ∧
      density S P ≤ u ∧ (1 - slack j) * u ≤ l

  have cut_actual (S : Classes) (B : Finset ℕ) (j x : ℕ) :
      cut B.toList (105+2*j) (hit S x) ≤ good S B x ∧
        good S B x ≤ cut B.toList (106+2*j) (hit S x) := by
    have h1 := (bonferroni B.toList (hit S x) (fun p _ => hit_unit S x p) (52+j)).1
    have h2 := (bonferroni B.toList (hit S x) (fun p _ => hit_unit S x p) (53+j)).2
    rw [show 2*(52+j)+1 = 105+2*j by omega] at h1
    rw [show 2*(53+j) = 106+2*j by omega] at h2
    have he : survive B.toList (hit S x) = good S B x := by
      unfold survive good
      rw [← List.prod_toFinset _ B.nodup_toList,toList_toFinset]
    rw [he] at h1 h2
    exact ⟨h1,h2⟩

  /- Joining two scales costs three signed terms instead of a sum over
  all products of bad classes. -/
  have extend {S : Classes} {P B : Finset ℕ} {d j : ℕ}
      (prev : Bracket S P d.sqrt (j+1))
      (hd : 101 ≤ d) (hp : valid S P d.sqrt) (hb : valid S B d)
      (hl : ∀ p ∈ B, d.sqrt < p) (hdis : Disjoint B P) :
      Bracket S (B ∪ P) d j := by
    obtain ⟨ilo,ihi,il,iu,ilow,ihigh,ibounds,imodel,iloss⟩ := prev
    let U := fun x => cut B.toList (106+2*j) (hit S x)
    let L := fun x => cut B.toList (105+2*j) (hit S x)
    let u := cut B.toList (106+2*j) (rate S)
    let l := cut B.toList (105+2*j) (rate S)
    have hm : density S B ≤ u ∧ (1-slack (j+1))*u ≤ l := by
      have hh : ∀ p ∈ B.toList, 0 ≤ rate S p ∧ rate S p ≤ 1/10 := by
        intro p h
        obtain ⟨_,_,hc,ht⟩ := hb p (mem_toList.mp h)
        exact ⟨rate_nonneg S p, rate_le S p ht hc⟩
      have hsum := block_mass S B d hd
        (fun p h => ⟨(hb p h).1,(hb p h).2.1,(hb p h).2.2.1⟩) hl
      have hg := block_bounds j B.toList (rate S) hh hsum
      rw [survival_list] at hg
      exact hg
    have hU := block_regular hd hp hb hdis _ _ ihigh (106+2*j) (by omega) le_rfl
    have hL := block_regular hd hp hb hdis _ _ ilow (106+2*j) (by omega) le_rfl
    have hL' := block_regular hd hp hb hdis _ _ ihigh (105+2*j) (by omega) (by omega)
    have hpos : 0 ≤ budget d j := by unfold budget; positivity
    have hu := (density_nonneg hb).trans hm.1
    have hu' := (density_nonneg hp).trans imodel
    refine ⟨fun x => U x * ilo x - (U x * ihi x - L x * ihi x),
      fun x => U x * ihi x, u * il - (u*iu - l*iu), u * iu,
      ?_, ?_, ?_, ?_, ?_⟩
    · have gap := reg_sub (w := fun x => U x * ihi x) (v := fun x => L x * ihi x)
        (m := u * iu) (a := l * iu) (D := budget d j / 3) (E := budget d j / 3) hU hL'
      have lower := reg_sub (w := fun x => U x * ilo x)
        (v := fun x => U x * ihi x - L x * ihi x)
        (m := u * il) (a := u * iu - l * iu) hL gap
      exact reg_weaken (w := fun x => U x * ilo x - (U x * ihi x - L x * ihi x))
        (m := u * il - (u * iu - l * iu)) lower (Finset.Subset.refl _) (by linarith only [hpos])
    · exact reg_weaken (w := fun x => U x * ihi x) (m := u * iu) hU
        (Finset.Subset.refl _) (by linarith only [hpos])
    · intro x
      have he : good S (B ∪ P) x = good S B x * good S P x := prod_union hdis
      rw [he]
      obtain ⟨ha,hb'⟩ := cut_actual S B j x
      obtain ⟨hc,hd'⟩ := ibounds x
      have hnn := good_nonneg S B x
      have hnn' := good_nonneg S P x
      exact ⟨lower_product ha hb' hc hd' hnn hnn',mul_le_mul hb' hd' hnn' (hnn.trans hb')⟩
    · have he : density S (B ∪ P) = density S B * density S P := prod_union hdis
      rw [he]
      exact mul_le_mul hm.1 imodel (density_nonneg hp) hu
    · rw [← slack_succ j]
      linarith only [mul_le_mul_of_nonneg_left iloss hu, mul_le_mul_of_nonneg_right hm.2 hu']

  have base (S : Classes) (d j : ℕ) (h : 0 < d) : Bracket S ∅ d j := by
    have hsize : 1 ≤ budget d j := one_le_pow₀ (by exact_mod_cast h : (1:ℝ) ≤ d)
    have hh := reg_weaken (w := fun _ => 1) (m := 1) regular_one (Finset.Subset.refl _) hsize
    exact ⟨fun _ => 1,fun _ => 1,1,1,hh,hh,fun _ => by simp [good],by simp [density],
      by linarith [slack_pos j]⟩

  have bracket_exists (S : Classes) (P : Finset ℕ) (d j : ℕ)
      (hd : 0 < d) (hp : valid S P d) : Bracket S P d j := by
    induction d using Nat.strong_induction_on generalizing P j with
    | h d ih =>
      by_cases h : 101 ≤ d
      · let B := P.filter fun p => d.sqrt < p
        let A := P.filter fun p => p ≤ d.sqrt
        have ha : valid S A d.sqrt := by
          intro p hmem
          obtain ⟨h1,h2⟩ := mem_filter.mp hmem
          exact ⟨(hp p h1).1,h2,(hp p h1).2.2⟩
        have hb : valid S B d := fun p hmem => hp p (mem_filter.mp hmem).1
        have hl : ∀ p ∈ B, d.sqrt < p := fun p hmem => (mem_filter.mp hmem).2
        have hdis : Disjoint B A := disjoint_left.mpr fun p h1 h2 =>
          (not_le_of_gt (hl p h1)) (mem_filter.mp h2).2
        have he : B ∪ A = P := by
          ext p
          simp only [B,A,mem_union,mem_filter]
          rcases lt_or_ge d.sqrt p with hg|hg
          · simp [hg,not_le_of_gt hg]
          · simp [hg,not_lt_of_ge hg]
        have hs : 0 < d.sqrt := Nat.sqrt_pos.mpr hd
        have prev := ih d.sqrt (Nat.sqrt_lt_self (by omega)) A (j+1) hs ha
        rw [← he]
        exact extend prev h ha hb hl hdis
      · have he : P = ∅ := eq_empty_iff_forall_notMem.mpr (by
          intro p hmem
          have hg := (hp p hmem).2.2.2
          have hb := (hp p hmem).2.1
          omega)
        rw [he]
        exact base S d j hd

  let sift (S : Classes) (P : Finset ℕ) (r q n : ℕ) :=
    (range n).filter fun i => ∀ p ∈ P, ((r+q*i : ℕ) : ZMod p) ∉ S p

  have indicator (S : Classes) (P : Finset ℕ) (x : ℕ) :
      good S P x = if ∀ p ∈ P, (x : ZMod p) ∉ S p then 1 else 0 := by
    unfold good
    split
    next h => exact prod_eq_one fun p hp => by simp [hit,h p hp]
    next h =>
      push Not at h
      obtain ⟨p,hp,hmem⟩ := h
      exact prod_eq_zero hp (by simp [hit,hmem])

  have sum_sift (S : Classes) (P : Finset ℕ) (r q n : ℕ) :
      ((sift S P r q n).card:ℝ) = ∑ i ∈ range n, good S P (r+q*i) := by
    simp only [indicator, sum_boole,sift]

  have linear_count (S : Classes) (P : Finset ℕ) (d r q n : ℕ)
      (hd : 101 ≤ d) (hp : valid S P d) (hq : ∀ p ∈ P, ¬ p ∣ q) :
      (7/8:ℝ) * n * density S P - (d:ℝ)^216 ≤ ((sift S P r q n).card:ℝ) := by
    obtain ⟨flo,fhi,fl,fu,flow,fhigh,fbounds,fmodel,floss⟩ := bracket_exists S P d 0 (by omega) hp
    have hl : (7/8:ℝ) * density S P ≤ fl := by
      refine le_trans (mul_le_mul_of_nonneg_left fmodel
        (by norm_num : (0:ℝ) ≤ 7/8)) ?_
      have h := floss
      norm_num [slack] at h
      linarith
    have hb := (abs_le.mp (flow.2 r q n hq)).1
    change -((d:ℝ)^216) ≤ (∑ i ∈ range n, flo (r+q*i)) - n*fl at hb
    rw [sum_sift]
    have hh : (∑ i ∈ range n, flo (r+q*i)) ≤ ∑ i ∈ range n, good S P (r+q*i) :=
      sum_le_sum fun i _ => (fbounds (r+q*i)).1
    linarith only [hh, hb, mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) n)]

  /- In every interval of length at least 4 d^220, at least one out
  of 2 d^4 indices survives the simultaneous local prohibitions. -/
  have count (S : Classes) (P : Finset ℕ) (d r q n : ℕ)
      (hd : 101 ≤ d) (hp : valid S P d) (hq : ∀ p ∈ P, ¬ p ∣ q)
      (hn : 4*d^220 ≤ n) :
      n ≤ 2*d^4*(sift S P r q n).card := by
    have hpos : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
    have hdens : 1 / (d:ℝ)^4 ≤ density S P := global_density S P d hd hp
    have hmain := linear_count S P d r q n hd hp hq
    have hn' : (4:ℝ)*(d:ℝ)^216 ≤ (n:ℝ)/d^4 := by
      rw [le_div_iff₀ (by positivity : (0:ℝ) < d^4),mul_assoc,←pow_add]
      exact_mod_cast hn
    have hden : (n:ℝ) / d^4 ≤ (n:ℝ) * density S P := by
      simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hdens
        (Nat.cast_nonneg (α := ℝ) n)
    have hu : (n:ℝ) / d^4 ≤ 2 * (sift S P r q n).card := by
      have hd0 : 0 ≤ (n:ℝ)/d^4 := by positivity
      linarith only [hn',hden,hmain,hd0]
    rw [div_le_iff₀ (by positivity : (0:ℝ) < d^4),mul_right_comm] at hu
    exact_mod_cast hu

  have exists_survivor (S : Classes) (P : Finset ℕ) (d r q n : ℕ)
      (hd : 101 ≤ d) (hp : valid S P d) (hq : ∀ p ∈ P, ¬ p ∣ q)
      (hn : 4*d^220 ≤ n) :
      ∃ i : ℕ, i < n ∧ ∀ p ∈ P, ((r+q*i : ℕ) : ZMod p) ∉ S p := by
    have hh := count S P d r q n hd hp hq hn
    have hpos : 0 < d := by omega
    have hn' : 0 < n := lt_of_lt_of_le (by positivity) hn
    have hne : 0 < (sift S P r q n).card := by
      by_contra! he
      rw [Nat.eq_zero_of_le_zero he,Nat.mul_zero] at hh
      omega
    obtain ⟨i,hi⟩ := card_pos.mp hne
    obtain ⟨h1,h2⟩ := mem_filter.mp hi
    exact ⟨i,mem_range.mp h1,h2⟩

  exact exists_survivor S₀ P₀ d₀ r₀ q₀ N₀ hd₀ hp₀ hq₀ hn₀

open Polynomial

lemma polynomial_interval (d Q r N : ℕ) (hd : 101 ≤ d) (hN : 4*d^220 ≤ N)
    (hq : ∀ p : ℕ, p.Prime → 100 < p → p ≤ d → ¬ p ∣ Q)
    (F : (p : ℕ) → (ZMod p)[X])
    (hf : ∀ p : ℕ, p.Prime → 100 < p → p ≤ d → F p ≠ 0 ∧ (F p).natDegree ≤ 10) :
    ∃ i : ℕ, i < N ∧ ∀ p : ℕ, p.Prime → 100 < p → p ≤ d →
        (F p).eval ((r + Q*i : ℕ) : ZMod p) ≠ 0 := by
  let S : (p : ℕ) → Finset (ZMod p) := fun p => if h : p.Prime then
    let _ : Fact p.Prime := ⟨h⟩
    (F p).roots.toFinset
    else ∅
  let P := (Ioc 100 d).filter Nat.Prime
  have hp : ∀ p ∈ P, Nat.Prime p ∧ p ≤ d ∧ (S p).card ≤ 10 ∧ 100 < p := by
    intro p h
    obtain ⟨hu,hpr⟩ := mem_filter.mp h
    obtain ⟨hl,hb⟩ := mem_Ioc.mp hu
    have : Fact p.Prime := ⟨hpr⟩
    refine ⟨hpr,hb,?_,hl⟩
    have hs : S p = (F p).roots.toFinset := by simp only [S,dif_pos hpr]
    rw [hs]
    exact (Multiset.toFinset_card_le _).trans
      ((card_roots' _).trans (hf p hpr hl hb).2)
  have hq' : ∀ p ∈ P, ¬ p ∣ Q :=
    fun p h => hq p (hp p h).1 (hp p h).2.2.2 (hp p h).2.1
  obtain ⟨i,hi,hs⟩ := brun_interval S P d r Q N hd hp hq' hN
  refine ⟨i,hi,?_⟩
  intro p hpr hl hb he
  have : Fact p.Prime := ⟨hpr⟩
  have hh : S p = (F p).roots.toFinset := by simp only [S,dif_pos hpr]
  have hm : p ∈ P := mem_filter.mpr ⟨mem_Ioc.mpr ⟨hl,hb⟩,hpr⟩
  apply hs p hm
  rw [hh,Multiset.mem_toFinset,mem_roots (hf p hpr hl hb).1]
  exact he

lemma select_cutoff (n : ℕ) (hcut : 20*4^100*101^220+12 ≤ n) :
    ∃ d : ℕ, 101 ≤ d ∧ 20*4^100*d^220+12 ≤ n ∧ n < (d+1)^252 := by
  let f := fun d : ℕ => 20*4^100*d^220+12
  have mono : Monotone f := fun _ _ hab => Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hab 220)) _
  have hex : ∃ m : ℕ, n < f m := by
    refine ⟨n+1,?_⟩
    have hn : n+1 ≤ (n+1)^220 := by
      simpa only [pow_one] using Nat.pow_le_pow_right (Nat.succ_pos n)
        (show 1 ≤ 220 by decide)
    have hh := Nat.le_mul_of_pos_left ((n+1)^220) (show 0 < 20*4^100 by decide)
    exact lt_of_lt_of_le (lt_of_lt_of_le (Nat.lt_succ_self n) (hn.trans hh))
      (Nat.le_add_right _ 12)
  let m := Nat.find hex
  have hm : n < f m := Nat.find_spec hex
  have hl : 101 < m := by
    by_contra! h
    exact (not_le_of_gt hm) ((mono h).trans hcut)
  let d := m-1
  have he : d+1 = m := by dsimp only [d]; omega
  have hd : 101 ≤ d := by omega
  have hd' : d < Nat.find hex := by change d < m; omega
  refine ⟨d,hd,le_of_not_gt (Nat.find_min hex hd'),?_⟩
  rw [he]
  have h1 : 20*4^100+12 ≤ m^32 :=
    le_trans (by decide +kernel : 20*4^100+12 ≤ 101^32) (Nat.pow_le_pow_left hl.le 32)
  have h2 : 1 ≤ m^220 := Nat.one_le_pow _ m (by omega)
  apply hm.trans_le
  change 20*4^100*m^220 + 12 ≤ m^252
  calc
    _ ≤ (20*4^100+12)*m^220 := by
      rw [Nat.add_mul]
      exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ h2) _
    _ ≤ m^32*m^220 := Nat.mul_le_mul_right _ h1
    _ = m^252 := (pow_add m 32 220).symm

/- After sieving, each form has no prime factor up to d. The
    relation n < (d+1)^252 places a uniform limit on the number of
    subsequent enlargements needed, even at small eligible indices. -/
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 4000 in
lemma initial_level (n₀ : ℕ) (hn₀ : 210 < n₀) (hg₀ : n₀.gcd 42 = 1) :
    ∃ d : ℕ, 7 ≤ d ∧ n₀ < (d+1)^252 ∧
      ∃ x y z w : ℕ, n₀ = x + 3*y + 5*z + 7*w ∧
        ∀ p : ℕ, p.Prime → p ≤ d →
          ¬ p ∣ (x^3 + 3*y^3 + 5*z^3 + 7*w^3) ∧
          ¬ p ∣ (x^7 + 3*y^7 + 5*z^7 + 7*w^7) := by
  let V := fun k x y z w : ℕ => x^k + 3*y^k + 5*z^k + 7*w^k
  /- The direction (2,1,-1,0) preserves the linear form. -/
  let F {K : Type} [CommRing K] (k : ℕ) (a b c : K) : K[X] :=
    (C a + C 2 * X)^k + C 3 * X^k + C 5 * (C b - X)^k + C (7*c^k)

  have F_degree {K : Type} [Field K] (k : ℕ) (a b c : K) :
      (F k a b c).natDegree ≤ k := by
    have e : (C a + C 2 * X).natDegree ≤ 1 :=
      natDegree_add_le_of_degree_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp))
    have d : (C b - X).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by simp)
    unfold F
    refine natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le
      (natDegree_add_le_of_degree_le ?_ ?_) ?_) (by rw [natDegree_C]; exact Nat.zero_le _)
    · simpa only [Nat.mul_one] using natDegree_pow_le_of_le k e
    · exact (natDegree_C_mul_le _ _).trans (by simp)
    · exact (natDegree_C_mul_le _ _).trans (by simpa only [Nat.mul_one] using natDegree_pow_le_of_le k d)

  have F_coeff {K : Type} [Field K] (k : ℕ) (hk : k ≠ 0) (a b c : K) :
      (F k a b c).coeff k = 2^k + 3 + 5*((-1)^k) := by
    have e : (C a + C 2 * X).natDegree ≤ 1 :=
      natDegree_add_le_of_degree_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp))
    have d : (C b - X).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by simp)
    have e' := coeff_pow_of_natDegree_le (m := k) e
    have d' := coeff_pow_of_natDegree_le (m := k) d
    simp only [Nat.mul_one] at e' d'
    have hc : (C (7*c^k)).coeff k = 0 :=
      coeff_eq_zero_of_natDegree_lt (by rw [natDegree_C]; omega)
    unfold F
    rw [coeff_add, hc]
    simp [coeff_C_mul, e', d']

  have F_eval {K : Type} [CommRing K] (k : ℕ) (a b c t : K) :
      (F k a b c).eval t = (a+2*t)^k + 3*t^k + 5*(b-t)^k + 7*c^k := by
    simp [F]

  have avoids (p : ℕ) [Fact p.Prime] (f : (ZMod p)[X]) (hf : f ≠ 0)
      (hl : f.natDegree < p) : ∃ t : ZMod p, f.eval t ≠ 0 := by
    by_contra he
    have hs : (Finset.univ : Finset (ZMod p)).val ⊆ f.roots := by
      intro t _
      exact (mem_roots hf).mpr (by
        change f.eval t = 0
        by_contra h
        exact he ⟨t,h⟩)
    have := card_le_degree_of_subset_roots hs
    rw [Finset.card_univ, ZMod.card] at this
    exact (not_le_of_gt hl) this

  have avoidBoth (p : ℕ) [hp : Fact p.Prime] (h : 10 < p) (a b c : ZMod p) :
      ∃ t : ZMod p, (F 3 a b c).eval t ≠ 0 ∧ (F 7 a b c).eval t ≠ 0 := by
    have h6 : (6 : ZMod p) ≠ 0 := by
      change ((6 : ℕ) : ZMod p) ≠ 0
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hd
      have := Nat.le_of_dvd (by decide : 0 < 6) hd
      omega
    have h126 : (126 : ZMod p) ≠ 0 := by
      change ((126 : ℕ) : ZMod p) ≠ 0
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hd
      have h' : p ∣ 6 * 3 * 7 := hd
      rcases hp.out.dvd_mul.mp h' with hA | hB
      · rcases hp.out.dvd_mul.mp hA with hC | hD
        · have := Nat.le_of_dvd (by decide : 0 < 6) hC
          omega
        · have := Nat.le_of_dvd (by decide : 0 < 3) hD
          omega
      · have := Nat.le_of_dvd (by decide : 0 < 7) hB
        omega
    have g : F 3 a b c ≠ 0 := by
      intro hg
      have hc := F_coeff 3 (by decide) a b c
      rw [hg, coeff_zero] at hc
      norm_num at hc
      exact h6 hc.symm
    have j : F 7 a b c ≠ 0 := by
      intro hj
      have hc := F_coeff 7 (by decide) a b c
      rw [hj, coeff_zero] at hc
      norm_num at hc
      exact h126 hc.symm
    have df : (F 3 a b c * F 7 a b c).natDegree ≤ 10 :=
      natDegree_mul_le_of_le (F_degree 3 a b c) (F_degree 7 a b c)
    obtain ⟨t,ht⟩ := avoids p _ (mul_ne_zero g j) (lt_of_le_of_lt df h)
    rw [eval_mul] at ht
    exact ⟨t, left_ne_zero_of_mul ht, right_ne_zero_of_mul ht⟩

  have avoidCube (p : ℕ) [hp : Fact p.Prime] (h : 3 < p) (a b c : ZMod p) :
      ∃ t : ZMod p, (F 3 a b c).eval t ≠ 0 := by
    have h6 : (6 : ZMod p) ≠ 0 := by
      change ((6 : ℕ) : ZMod p) ≠ 0
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hd
      rcases hp.out.dvd_mul.mp (show p ∣ 2 * 3 from hd) with hA | hB
      · have := Nat.le_of_dvd (by decide : 0 < 2) hA
        omega
      · exact (not_le_of_gt h) (Nat.le_of_dvd (by decide : 0 < 3) hB)
    have g : F 3 a b c ≠ 0 := by
      intro hg
      have hc := F_coeff 3 (by decide) a b c
      rw [hg, coeff_zero] at hc
      norm_num at hc
      exact h6 hc.symm
    exact avoids p _ g (lt_of_le_of_lt (F_degree 3 a b c) h)

  have smallTwo (x : ZMod 2) : x^3 = x ∧ x^7 = x := by
    revert x
    decide +kernel

  have smallThree (x : ZMod 3) : x^3 = x ∧ x^7 = x := by
    revert x
    decide +kernel

  have smallFive (x : ZMod 5) : x^7 = x^3 := by
    revert x
    decide +kernel

  have localLine (p : ℕ) [hp : Fact p.Prime] (a b c : ZMod p)
      (h : p ∣ 42 → a + 5*b + 7*c ≠ 0) :
      ∃ t : ZMod p, (F 3 a b c).eval t ≠ 0 ∧ (F 7 a b c).eval t ≠ 0 := by
    by_cases hbig : 10 < p
    · exact avoidBoth p hbig a b c
    have hsmall : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 := by
      have hpr := hp.out
      have hm : p ≤ 10 := by omega
      interval_cases p <;> first | decide | exact (absurd hpr (by decide))
    rcases hsmall with rfl | rfl | rfl | rfl
    · refine ⟨0, ?_⟩
      simp only [F_eval, (smallTwo _).1, (smallTwo _).2]
      simpa using h (by decide)
    · refine ⟨0, ?_⟩
      simp only [F_eval, (smallThree _).1, (smallThree _).2]
      simpa using h (by decide)
    · obtain ⟨t,ht⟩ := avoidCube 5 (by decide) a b c
      refine ⟨t,ht,?_⟩
      simp only [F_eval, smallFive] at ht ⊢
      exact ht
    · obtain ⟨t,ht⟩ := avoidCube 7 (by decide) a b c
      refine ⟨t,ht,?_⟩
      simp only [F_eval, ZMod.pow_card]
      convert h (by decide) using 1
      ring

  /- Realize any family of residue choices at a finite set of primes
  by one natural number below the product. -/
  have simultaneous (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
      (a : ∀ p : ℕ, ZMod p) :
      ∃ t : ℕ, t < ∏ p ∈ P, p ∧ ∀ p ∈ P, (t : ZMod p) = a p := by
    have hn : ∀ i ∈ P, id i ≠ (0 : ℕ) := fun p h => (hp p h).ne_zero
    have hpair : Set.Pairwise (P : Set ℕ) (fun i j => Nat.Coprime (id i) (id j)) := by
      intro i hi j hj hne
      exact (hp i hi).coprime_iff_not_dvd.mpr (fun h =>
        hne ((Nat.prime_dvd_prime_iff_eq (hp i hi) (hp j hj)).mp h))
    let v := fun p => (a p).val
    let u := Nat.chineseRemainderOfFinset v id P hn hpair
    refine ⟨u.val, Nat.chineseRemainderOfFinset_lt_prod v id hn hpair, ?_⟩
    intro p h
    have : NeZero p := ⟨(hp p h).ne_zero⟩
    exact ((ZMod.natCast_eq_natCast_iff _ _ _).mpr (u.property p h)).trans
      (ZMod.natCast_zmod_val (a p))

  /- Every line contains an entire progression of admissible simultaneous
  residues for any finite sieve. The step is the product of the primes.
  Only nonnegative positions not exceeding b enter the conclusion. -/
  have lineProgression (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
      (a b c : ℕ) (hn : Nat.gcd (a+5*b+7*c) 42 = 1) :
      let M := ∏ p ∈ P, p
      ∃ r : ℕ, r < M ∧ ∀ t : ℕ, t ≤ b → t ≡ r [MOD M] →
        a + 5*b + 7*c = (a+2*t) + 3*t + 5*(b-t) + 7*c ∧
        ∀ p ∈ P,
          ¬ p ∣ ((a+2*t)^3 + 3*t^3 + 5*(b-t)^3 + 7*c^3) ∧
          ¬ p ∣ ((a+2*t)^7 + 3*t^7 + 5*(b-t)^7 + 7*c^7) := by
    intro M
    have loc : ∀ p : ℕ, ∃ u : ZMod p, p ∈ P →
        (F 3 (a : ZMod p) b c).eval u ≠ 0 ∧ (F 7 (a : ZMod p) b c).eval u ≠ 0 := by
      intro p
      by_cases h : p ∈ P
      · have : Fact p.Prime := ⟨hp p h⟩
        have hcond : p ∣ 42 → (a : ZMod p) + 5*b + 7*c ≠ 0 := by
          intro hd he
          have e : ((a + 5*b + 7*c : ℕ) : ZMod p) = 0 := by
            simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using he
          have h1 := Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff _ _).mp e) hd
          rw [hn] at h1
          exact (hp p h).ne_one (Nat.eq_one_of_dvd_one h1)
        obtain ⟨u,hu⟩ := localLine p a b c hcond
        exact ⟨u,fun _ => hu⟩
      · exact ⟨0,fun h' => (h h').elim⟩
    choose U spec using loc
    obtain ⟨r, hr, er⟩ := simultaneous P hp U
    refine ⟨r,hr,?_⟩
    intro t ht he
    refine ⟨by omega,?_⟩
    intro p h
    have hd : p ∣ M := Finset.dvd_prod_of_mem (fun i => i) h
    have et : (t : ZMod p) = U p :=
      ((ZMod.natCast_eq_natCast_iff _ _ _).mpr (he.of_dvd hd)).trans (er p h)
    rw [← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_zero_iff]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_sub ht, et]
    simpa only [F_eval] using spec p h

  /- Every length-M interval of valid parameters contains at least one
  simultaneous survivor. The interval can start at an arbitrary coordinate. -/
  have eachWindow (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
      (a b c k : ℕ) (hn : Nat.gcd (a+5*b+7*c) 42 = 1)
      (hb : k + (∏ p ∈ P, p) ≤ b+1) :
      ∃ t : ℕ, k ≤ t ∧ t < k + (∏ p ∈ P, p) ∧ t ≤ b ∧
        a + 5*b + 7*c = (a+2*t) + 3*t + 5*(b-t) + 7*c ∧
        ∀ p ∈ P,
          ¬ p ∣ ((a+2*t)^3 + 3*t^3 + 5*(b-t)^3 + 7*c^3) ∧
          ¬ p ∣ ((a+2*t)^7 + 3*t^7 + 5*(b-t)^7 + 7*c^7) := by
    let M := ∏ p ∈ P, p
    obtain ⟨r,hr,h⟩ := lineProgression P hp a b c hn
    change r < M at hr
    change k + M ≤ b+1 at hb
    have hk := Nat.mod_lt k (show 0 < M by omega)
    have he := Nat.mod_add_div k M
    by_cases hkr : k % M ≤ r
    · let t := r + M*(k/M)
      have ht : t ≤ b := by dsimp [t]; omega
      have eq : t ≡ r [MOD M] := by
        change (r + M*(k/M)) % M = r % M
        rw [Nat.add_mul_mod_self_left]
      refine ⟨t, ?_, ?_, ht, h t ht eq⟩
      · dsimp [t]
        omega
      · change t < k + M
        dsimp [t]
        omega
    · let t := r + M*(k/M+1)
      have et : t = r + (M*(k/M) + M) := by unfold t; rw [Nat.mul_succ]
      have ht : t ≤ b := by omega
      have eq : t ≡ r [MOD M] := by
        change (r + M*(k/M+1)) % M = r % M
        rw [Nat.add_mul_mod_self_left]
      refine ⟨t, by omega, ?_, ht, h t ht eq⟩
      change t < k + M
      omega

  /- A concrete uniform lower bound. For any requested cutoff d,
  every admissible n at least 5 * 4^d + 12 has a representation with all
  four coordinates positive and both higher forms free of prime divisors
  up to d. The cutoff can therefore grow logarithmically with n. -/
  have uniformSieve (n d : ℕ) (hn : Nat.gcd n 42 = 1) (hb : 5 * 4^d + 12 ≤ n) :
      ∃ x y z w : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 0 < w ∧
        n = x + 3*y + 5*z + 7*w ∧
        ∀ p : ℕ, p.Prime → p ≤ d →
          ¬ p ∣ (x^3 + 3*y^3 + 5*z^3 + 7*w^3) ∧
          ¬ p ∣ (x^7 + 3*y^7 + 5*z^7 + 7*w^7) := by
    let P := (Finset.range (d+1)).filter Nat.Prime
    let b := 4^d + 1
    let a := n - (5*b + 7)
    have he : a + 5*b + 7*1 = n := by dsimp [a,b]; omega
    have hP : ∀ p ∈ P, Nat.Prime p := fun p h => (Finset.mem_filter.mp h).2
    have hM : (∏ p ∈ P, p) ≤ 4^d := primorial_le_four_pow d
    obtain ⟨t, ht, hu, _, eq, spec⟩ := eachWindow P hP a b 1 1 (by rwa [he])
      (by dsimp only [b]; omega)
    rw [he] at eq
    have hlt : t < b := by dsimp only [b]; omega
    refine ⟨a+2*t, t, b-t, 1, by omega, ht, by omega, by decide, eq, ?_⟩
    intro p hp hpd
    exact spec p (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩)

  /- All local hypotheses for the abstract interval estimate hold on
  the specified weighted line, uniformly in the three parameters. -/
  have degree_ten (p : ℕ) (hp : p.Prime) (hl : 100 < p) (a b c : ZMod p) :
      F 3 a b c * F 7 a b c ≠ 0 ∧ (F 3 a b c * F 7 a b c).natDegree ≤ 10 := by
    have : Fact p.Prime := ⟨hp⟩
    refine ⟨?_,natDegree_mul_le_of_le (F_degree 3 a b c) (F_degree 7 a b c)⟩
    obtain ⟨t,h3,h7⟩ := avoidBoth p (by omega) a b c
    intro he
    have ht := congrArg (Polynomial.eval t) he
    rw [eval_mul,eval_zero] at ht
    exact mul_ne_zero h3 h7 ht

  have positive_rough (n d : ℕ) (hg : n.gcd 42 = 1)
      (hd : 101 ≤ d) (hsize : 20*4^100*d^220 + 12 ≤ n) :
      ∃ x y z w : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 0 < w ∧ n = x + 3*y + 5*z + 7*w ∧
        ∀ p : ℕ, p.Prime → p ≤ d → ¬ p ∣ V 3 x y z w ∧ ¬ p ∣ V 7 x y z w := by
    let P := (Finset.range 101).filter Nat.Prime
    let Q := primorial 100
    let L := 4*d^220
    let b := Q*L + 1
    let a := n - (5*b + 7)
    have hP : ∀ p ∈ P, Nat.Prime p := fun p h => (Finset.mem_filter.mp h).2
    have hQ : Q ≤ 4^100 := primorial_le_four_pow 100
    have hB : 5*b + 7 ≤ n := by
      calc
        5*b + 7 = 20*Q*d^220 + 12 := by
          dsimp only [b,L]
          rw [Nat.mul_add,Nat.mul_one,← Nat.mul_assoc,← Nat.mul_assoc]
          rw [show 5*Q*4 = 20*Q by ring, Nat.add_assoc]
        _ ≤ 20*4^100*d^220 + 12 := Nat.add_le_add_right
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hQ)) _
        _ ≤ n := hsize
    have he : a + 5*b + 7*1 = n := by dsimp only [a]; omega
    obtain ⟨r,hr,prog⟩ := lineProgression P hP a b 1 (by rwa [he])
    change r < Q at hr
    have hex : ∃ u : ℕ, 0 < u ∧ u ≤ Q ∧ u ≡ r [MOD Q] := by
      by_cases h : r = 0
      · exact ⟨Q,by omega,le_rfl,by rw [h]; exact Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)⟩
      exact ⟨r,by omega,hr.le,Nat.ModEq.refl _⟩
    obtain ⟨u,hu,huQ,hur⟩ := hex
    let G := fun p : ℕ => F 3 (a : ZMod p) b 1 * F 7 (a : ZMod p) b 1
    have hcop : ∀ p : ℕ, p.Prime → 100 < p → p ≤ d → ¬ p ∣ Q := by
      intro p hp hpl _ h
      exact (not_le_of_gt hpl) (hp.dvd_primorial_iff.mp h)
    obtain ⟨i,hi,hgood⟩ := polynomial_interval d Q u L hd le_rfl hcop G (fun p hp h _ => degree_ten p hp h _ _ _)
    let t := u + Q*i
    have ht : t < b := by
      change i+1 ≤ L at hi
      have hmul := Nat.mul_le_mul_left Q hi
      rw [Nat.mul_succ] at hmul
      dsimp only [t,b]
      omega
    have htr : t ≡ r [MOD Q] := by
      change (u+Q*i) % Q = r % Q
      rw [Nat.add_mul_mod_self_left]
      exact hur
    obtain ⟨eq,spec⟩ := prog t ht.le htr
    rw [he] at eq
    refine ⟨a+2*t,t,b-t,1,by dsimp only [t]; omega,by dsimp only [t]; omega,
      by omega,by decide,eq,?_⟩
    intro p hp hpd
    by_cases hs : p ≤ 100
    · exact spec p (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hp⟩)
    have hne := hgood p hp (by omega) hpd
    change (G p).eval (t : ZMod p) ≠ 0 at hne
    dsimp only [G] at hne
    rw [eval_mul] at hne
    have hpair := And.intro (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne)
    unfold V
    rw [← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_zero_iff]
    simpa only [F_eval, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow,
      Nat.cast_sub ht.le, Nat.cast_one] using hpair


  by_cases h : 20*4^100*101^220+12 ≤ n₀
  · obtain ⟨d,hd,hsize,hmax⟩ := select_cutoff n₀ h
    obtain ⟨x,y,z,w,_,_,_,_,he,hp⟩ := positive_rough n₀ d hg₀ hd hsize
    exact ⟨d,by omega,hmax,x,y,z,w,he,hp⟩
  by_cases hb : 5*4^100+12 ≤ n₀
  · obtain ⟨x,y,z,w,_,_,_,_,he,hp⟩ := uniformSieve n₀ 100 hg₀ hb
    exact ⟨100,by decide,lt_of_lt_of_le (Nat.lt_of_not_ge h) (by decide +kernel),
      x,y,z,w,he,hp⟩
  let P : Finset ℕ := {5,7}
  have hP : ∀ p ∈ P, p.Prime := by
    intro p hp
    simp only [P,mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl <;> decide
  have he : n₀ - 187 + 5*36 + 7*1 = n₀ := by omega
  obtain ⟨t,_,_,_,eq,hs⟩ := eachWindow P hP (n₀-187) 36 1 1
    (by rwa [he]) (by decide +kernel)
  rw [he] at eq
  let x := n₀-187+2*t
  let z := 36-t
  change n₀ = x + 3*t + 5*z + 7*1 at eq
  refine ⟨7,le_rfl,lt_of_lt_of_le (Nat.lt_of_not_ge hb) (by decide +kernel),
    x,t,z,1,eq,?_⟩
  intro p hp hl
  by_cases hm : p ∈ P
  · exact hs p hm
  have he' : p = 2 ∨ p = 3 := by
    simp only [P,mem_insert,mem_singleton] at hm
    interval_cases p <;> first | decide | exact (absurd hp (by decide)) | tauto
  have h0 : ((x + 3*t + 5*z + 7*1 : ℕ) : ZMod p) ≠ 0 := by
    rw [← eq,Ne,ZMod.natCast_eq_zero_iff]
    intro hdiv
    have hd : p ∣ 42 := by rcases he' with rfl|rfl <;> decide
    have hh := Nat.dvd_gcd hdiv hd
    rw [hg₀] at hh
    exact hp.ne_one (Nat.eq_one_of_dvd_one hh)
  rw [← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_zero_iff]
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] at h0 ⊢
  rcases he' with rfl|rfl
  · simpa only [(smallTwo _).1,(smallTwo _).2] using And.intro h0 h0
  · simpa only [(smallThree _).1,(smallThree _).2] using And.intro h0 h0

/-- The weighted form of positive degree is at least the linear form
and at most its corresponding power. -/
lemma weighted_bounds (n k x y z w : ℕ) (he : n = x + 3*y + 5*z + 7*w) :
    n ≤ x^(k+1) + 3*y^(k+1) + 5*z^(k+1) + 7*w^(k+1) ∧
    x^(k+1) + 3*y^(k+1) + 5*z^(k+1) + 7*w^(k+1) ≤ n^(k+1) := by
  have grow (m : ℕ) (h : m ≤ n) : m ≤ m^(k+1) ∧ m^(k+1) ≤ n^k*m := by
    constructor
    · by_cases hm : m = 0
      · subst m
        exact Nat.zero_le _
      simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < m)
        (show 1 ≤ k+1 by omega)
    · rw [Nat.pow_succ]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h k)
  have a := grow x (by omega)
  have b := grow y (by omega)
  have c := grow z (by omega)
  have d := grow w (by omega)
  have hh : n^(k+1) = n^k*x + 3*(n^k*y) + 5*(n^k*z) + 7*(n^k*w) := by
    rw [Nat.pow_succ]
    conv => lhs; rhs; rw [he]
    ring
  omega

lemma advance (n : ℕ) (B : Finset (ℕ × ℕ × ℕ)) (V : ℕ → ℕ × ℕ × ℕ → ℕ)
    (hb : ∀ t ∈ B, (1 < V 3 t ∧ V 3 t ≤ n^7) ∧ (1 < V 7 t ∧ V 7 t ≤ n^7)) :
    let pass := fun (v d k : ℕ) => v < v.minFac^3 ∨ d^k < v.minFac^8
    let T := fun d k => B.filter fun t => pass (V 3 t) d k ∧ pass (V 7 t) d k
    let J := fun d k : ℕ => (Icc 2 (n^7)).filter fun p =>
      p.Prime ∧ d^k < p^8 ∧ p^8 ≤ d^(k+1)
    let I := fun i d k : ℕ => ∑ p ∈ J d k,
      ((T d k).filter fun t => p^3 ≤ V i t ∧ p ∣ V i t).card
    (∀ d k : ℕ, 7 ≤ d → n < (d+1)^252 → 8 ≤ k → k < 16 →
      5 * I 3 d k ≤ 2 * (T d k).card) →
    (∀ d k : ℕ, 7 ≤ d → n < (d+1)^252 → 8 ≤ k → k < 16 →
      5 * I 7 d k ≤ 2 * (T d k).card) →
    ∀ d : ℕ, 7 ≤ d → n < (d+1)^252 →
      (T d 8).card ≤ 5^88 *
        (B.filter fun t => V 3 t < (V 3 t).minFac^3 ∧ V 7 t < (V 7 t).minFac^3).card := by
  intro pass T J I hc hs
  have head (v d k : ℕ) (hv : 1 < v ∧ v ≤ n^7) (hold : pass v d k)
      (hnew : ¬ pass v d (k+1)) :
      ∃ p ∈ J d k, p^3 ≤ v ∧ p ∣ v := by
    have hp := Nat.minFac_prime (n := v) (by omega)
    have hdiv := Nat.minFac_dvd v
    have hle := (Nat.le_of_dvd (by omega : 0 < v) hdiv).trans hv.2
    have a : v.minFac^3 ≤ v := le_of_not_gt (fun h => hnew (Or.inl h))
    have b : d^k < v.minFac^8 := Or.resolve_left hold (not_lt_of_ge a)
    have c : v.minFac^8 ≤ d^(k+1) := le_of_not_gt (fun h => hnew (Or.inr h))
    exact ⟨v.minFac,mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le,hle⟩,hp,b,c⟩,a,hdiv⟩
  have step (d k : ℕ) (hd : 7 ≤ d) (hn : n < (d+1)^252) (hk : 8 ≤ k) (hk' : k < 16) :
      (T d k).card ≤ 5 * (T d (k+1)).card := by
    let bad := fun i : ℕ => (J d k).biUnion fun p =>
      (T d k).filter fun t => p^3 ≤ V i t ∧ p ∣ V i t
    have size (i : ℕ) : (bad i).card ≤ I i d k := card_biUnion_le
    have sub : T d k ⊆ (T d (k+1)) ∪ (bad 3 ∪ bad 7) := by
      intro t ht
      obtain ⟨h0,h3,h7⟩ := mem_filter.mp ht
      by_cases a : pass (V 3 t) d (k+1)
      · by_cases b : pass (V 7 t) d (k+1)
        · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨h0,a,b⟩))
        obtain ⟨p,hp,hv⟩ := head _ d k (hb t h0).2 h7 b
        exact mem_union.mpr (Or.inr (mem_union.mpr (Or.inr
          (mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨ht,hv⟩⟩))))
      obtain ⟨p,hp,hv⟩ := head _ d k (hb t h0).1 h3 a
      exact mem_union.mpr (Or.inr (mem_union.mpr (Or.inl
        (mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨ht,hv⟩⟩))))
    have hle := (card_le_card sub).trans (card_union_le _ _)
    have hs' := (card_union_le (bad 3) (bad 7)).trans (Nat.add_le_add (size 3) (size 7))
    have h1 := hc d k hd hn hk hk'
    have h2 := hs d k hd hn hk hk'
    omega
  have twice (d : ℕ) (hd : 7 ≤ d) (hn : n < (d+1)^252) :
      (T d 8).card ≤ 5^8 * (T (d^2) 8).card := by
    have iter (i : ℕ) (hi : i ≤ 8) : (T d 8).card ≤ 5^i * (T d (8+i)).card := by
      induction i with
      | zero => simp
      | succ i ih =>
        have hh := step d (8+i) hd hn (by omega) (by omega)
        rw [pow_succ,mul_assoc,← Nat.add_assoc]
        exact le_trans (ih (by omega)) (Nat.mul_le_mul_left _ hh)
    have he : T d (8+8) = T (d^2) 8 := by
      dsimp only [T,pass]
      simp only [←pow_mul]
    simpa only [he] using iter 8 le_rfl
  intro d hd hn
  have hd' : 0 < d := by omega
  have iter (j : ℕ) : (T d 8).card ≤ 5^(8*j) * (T (d^(2^j)) 8).card := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hge : d ≤ d^(2^j) := by
        simpa only [pow_one] using Nat.pow_le_pow_right hd'
          (show 1 ≤ 2^j from Nat.one_le_pow _ _ (by decide))
      have hh := twice _ (hd.trans hge) (hn.trans_le
        (Nat.pow_le_pow_left (Nat.succ_le_succ hge) _))
      rw [Nat.mul_succ,pow_add,mul_assoc,pow_succ 2, pow_mul d]
      exact ih.trans (Nat.mul_le_mul_left _ hh)
  let R := d^(2^11)
  have hcut : n^7 ≤ R^3 := by
    have he : d+1 ≤ d^2 := by
      have := Nat.mul_le_mul_right d (show 2 ≤ d by omega)
      rw [pow_two]
      omega
    have h1 := Nat.pow_le_pow_left (hn.le.trans (Nat.pow_le_pow_left he _)) 7
    dsimp only [R]
    rw [← pow_mul]
    rw [← pow_mul,← pow_mul] at h1
    have hle : (2 * 252) * 7 ≤ (2^11)*3 := by decide
    exact h1.trans (Nat.pow_le_pow_right hd' hle)
  have endtest (v : ℕ) (hv : 1 < v ∧ v ≤ n^7) (hp : pass v R 8) :
      v < v.minFac^3 := by
    rcases hp with h|h
    · exact h
    have hlt : R < v.minFac := lt_of_not_ge (fun hle =>
      (not_le_of_gt h) (Nat.pow_le_pow_left hle 8))
    exact lt_of_le_of_lt (hv.2.trans hcut) (Nat.pow_lt_pow_left hlt (by decide))
  refine (iter 11).trans (Nat.mul_le_mul_left _ (card_le_card ?_))
  intro t ht
  obtain ⟨ht,h3,h7⟩ := mem_filter.mp ht
  exact mem_filter.mpr ⟨ht,endtest _ (hb t ht).1 h3,endtest _ (hb t ht).2 h7⟩

theorem main : H1 → H2 → OMA.R_oeis_a291455_c2_R1_H3_R1.H1 := by
  intro h1 h2 n hn hg
  let s := fun t : ℕ × ℕ × ℕ => 3*t.1 + 5*t.2.1 + 7*t.2.2
  let raw := Finset.range (n/3+1) ×ˢ (Finset.range (n/5+1) ×ˢ Finset.range (n/7+1))
  let B := raw.filter fun t => s t ≤ n
  let V := fun (j : ℕ) (t : ℕ × ℕ × ℕ) =>
    (n-s t)^j + 3*t.1^j + 5*t.2.1^j + 7*t.2.2^j
  have bounds : ∀ t ∈ B, (1 < V 3 t ∧ V 3 t ≤ n^7) ∧ (1 < V 7 t ∧ V 7 t ≤ n^7) := by
    intro t ht
    have hst : s t ≤ n := (mem_filter.mp ht).2
    have he : n = (n-s t) + 3*t.1 + 5*t.2.1 + 7*t.2.2 := by
      dsimp only [s] at hst ⊢
      omega
    obtain ⟨ha,hb⟩ := weighted_bounds n 2 _ _ _ _ he
    obtain ⟨hc,hd⟩ := weighted_bounds n 6 _ _ _ _ he
    exact ⟨⟨lt_of_lt_of_le (by omega : 1 < n) ha,
      hb.trans (Nat.pow_le_pow_right (by omega : 0 < n) (by decide : 2+1 ≤ 7))⟩,
      lt_of_lt_of_le (by omega : 1 < n) hc,hd⟩
  obtain ⟨d,hmin,hd,x,y,z,w,he,hs⟩ := initial_level n hn hg
  have hstart : (y,z,w) ∈ B := by
    have hY : y < n/3+1 := by omega
    have hZ : z < n/5+1 := by omega
    have hW : w < n/7+1 := by omega
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr hY,
      mem_product.mpr ⟨mem_range.mpr hZ,mem_range.mpr hW⟩⟩,?_⟩
    dsimp only [s]
    omega
  have hx : n - s (y,z,w) = x := by dsimp only [s]; omega
  have init (v : ℕ) (hv : 1 < v) (h : ∀ p : ℕ, p.Prime → p ≤ d → ¬ p ∣ v) :
      d^8 < v.minFac^8 := by
    have hp := Nat.minFac_prime (n := v) (by omega)
    have hu : d < v.minFac :=
      lt_of_not_ge (fun hl => h _ hp hl (Nat.minFac_dvd v))
    exact Nat.pow_lt_pow_left hu (by decide)
  have h3 : d^8 < (V 3 (y,z,w)).minFac^8 := by
    refine init _ (bounds _ hstart).1.1 ?_
    intro p hp hl
    dsimp only [V]
    rw [hx]
    exact (hs p hp hl).1
  have h7 : d^8 < (V 7 (y,z,w)).minFac^8 := by
    refine init _ (bounds _ hstart).2.1 ?_
    intro p hp hl
    dsimp only [V]
    rw [hx]
    exact (hs p hp hl).2
  let T := B.filter fun t =>
    (V 3 t < (V 3 t).minFac^3 ∨ d^8 < (V 3 t).minFac^8) ∧
    (V 7 t < (V 7 t).minFac^3 ∨ d^8 < (V 7 t).minFac^8)
  have hne : T.Nonempty :=
    ⟨(y,z,w),mem_filter.mpr ⟨hstart,Or.inr h3,Or.inr h7⟩⟩
  have hle := advance n B V bounds (h1 n hn hg) (h2 n hn hg) d hmin hd
  let R := B.filter fun t =>
    V 3 t < (V 3 t).minFac^3 ∧ V 7 t < (V 7 t).minFac^3
  change T.card ≤ 5^88 * R.card at hle
  have hfinal : 0 < R.card := by
    have hpos := card_pos.mpr hne
    by_contra! hzero
    rw [Nat.eq_zero_of_le_zero hzero,Nat.mul_zero] at hle
    exact (not_le_of_gt hpos) hle
  obtain ⟨t,ht⟩ := card_pos.mp hfinal
  obtain ⟨htb,hc,hv⟩ := mem_filter.mp ht
  obtain ⟨ht0,hst⟩ := mem_filter.mp htb
  exact ⟨t,mem_filter.mpr ⟨ht0,hst,hc,hv⟩⟩

end OMA.R_oeis_a291455_c2_R1_H3_R1_H1_R1

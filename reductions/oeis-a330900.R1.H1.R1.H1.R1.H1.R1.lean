import OMAReductions.R_oeis_a330900_R1_H1_R1_H1_R1

-- Credit: @al5ar8

/-!
# Centered prime correlations from two marginal Fourier estimates and local densities

Credit to Amiram Eldar for https://oeis.org/A330900, Joseph L. Pe for
https://oeis.org/A066038 and Sudharsan Rajendiran for the original Lean statement.
This continues @al5ar8's #424163, #424514 and #424893. For the original density
question see Luca and Moodley, https://doi.org/10.5817/AM2020-1-49, and the
early observation by @perturbedmuffin about shifted primes. The finite sieve
below uses Selberg's quadratic majorant principle, here proved using centered
local scores, an elementary CRT expansion, and a logarithmic first moment.
The exponential sum method follows the classical circle method. No assertion
about the distribution of primes in short intervals is used.

Let X be 10^n, B(m) the sum of distinct prime divisors, b(m) = B(m)/2,
and f(i) the indicator that 2i+1 is prime. For the odd cofactors with even B
we need a signed average of the population covariance in two windows separated
by b(m). Expand the centered sum as an average over d,e in {1,...,H} of
  f(i+d) [f(i+b(m)+d) - f(i+b(m)+e)].
For any rectangular block I times M the exact finite Fourier transform is
a product of two ordinary prime transforms, the single cofactor transform
sum of z^b(m), and z^d-z^e, averaged over roots of unity of order dividing
10X. The first transform uses f(i+d), so neither endpoint needs translation.
The padding is proved to exclude aliasing. The last factor kills the zero
frequency and has norm at most 2H times the distance to 1.

Fix an integer j, take Y = 10^floor(n/j) and Z = 10^floor(n/(2j)). H1 concerns
only the weighted energy of ordinary prime transforms. The weight at z is
large near roots of unity of small order, decaying as the inverse fourth
root of the order down to a background 1/log X away from 1. H2 concerns
only the cofactor exponential sum, restricted to m with a prime divisor
above Y and frequencies farther than 1/Z from 1. Nearer frequencies are
handled here using the exact multiplier and H/Z tending to zero for k ≥ 4j.
Cauchy's inequality now gives arbitrarily small scaled rectangle bounds.

To restore the moving cutoff, subdivide each dyadic cofactor interval into
j pieces. In a piece starting at a, replace the upper cutoff at m by that
at a. For m with a divisor above Y, the change in the starting-position
range has length at most 3X/(jm). Both this error and the complementary
Y-smooth cofactors are handled by the following unconditional interval sieve.
For log y ≥ 8, the number of p,p+t prime, p > y, with p in any translated
interval of N integers is bounded by
  8 N V(t) / (log y)^2 + y^48,
where V is the product of l/(l-1) over odd primes l ≤ y dividing t.
Even t = 0 is included. At each prime we use scores -1 on the forbidden
residues and g = v/(l-v) on the allowed ones, for v distinct forbidden
residues. These have mean zero and second moment g. Products on different
subsets are orthogonal over their combined period, and truncation at y^8
retains at least half of the full mass by a first moment calculation.
We take y = 10^floor(n/256), making the aggregate absolute remainder at
most 4 times 8^n. H3 asks only for a harmonic upper bound on V averaged over
the smooth cofactors and the two offsets. Its j=1 instance controls the
full mass as well. No simultaneous primality test occurs in H2 or H3.

The three analytic estimates are hypotheses of this reduction. In particular
the unconditional sieve and finite Fourier identities here do not establish
the original density by themselves.
-/

namespace OMA.R_oeis_a330900_R1_H1_R1_H1_R1_H1_R1
open Finset Filter Real
open OMA.R_oeis_a330900_R1_H1_R1_H1_R1


/-- Ordinary unshifted odd primes. Rational frequencies of small denominator
carry weight decreasing like the inverse fourth root of that denominator.
The length of the frequency grid is ten times X. -/
def H1 : Prop :=
  let f : ℕ → ℝ := fun i => if (2*i+1).Prime then 1 else 0
  ∀ j : ℕ, 1 ≤ j → ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    let X : ℕ := 10^n
    let Z : ℕ := 10^(n/(2*j))
    let D := 10*X
    let W := fun z : ℂ => (insert 1 (Icc 1 X)).sup' (insert_nonempty _ _)
      (fun a => if ‖z^a-1‖ * (Z : ℝ) ≤ 1 then (Real.sqrt (Real.sqrt a))⁻¹ else (log X)⁻¹)
    ∀ ω : ℂ, IsPrimitiveRoot ω D → ∀ a c d U : ℕ, d ≤ X.sqrt → c ≤ U →
      X.sqrt ≤ U → U ≤ 4*X →
      (∑ r ∈ range D,
        ‖∑ i ∈ Ioc a c, (f (i+d) : ℂ) * (ω^r)^i‖^2 * W (ω^r)) ≤
        (D : ℝ) * (C * (U : ℝ) / (log X)^2)


/-- Cofactors alone, with at least one prime divisor above a fixed power
of X. This asks for exponential sum cancellation away from 1. -/
def H2 : Prop :=
  let B : ℕ → ℕ := fun m => ∑ q ∈ m.primeFactors, q
  ∀ j : ℕ, 1 ≤ j → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    let X : ℕ := 10^n
    let Y : ℕ := 10^(n/j)
    let Z : ℕ := 10^(n/(2*j))
    let W := fun z : ℂ => (insert 1 (Icc 1 X)).sup' (insert_nonempty _ _)
      (fun a => if ‖z^a-1‖ * (Z : ℝ) ≤ 1 then (Real.sqrt (Real.sqrt a))⁻¹ else (log X)⁻¹)
    ∀ a c : ℕ, c ≤ X.sqrt → ∀ z : ℂ, ‖z‖ = 1 → 1 < ‖z-1‖ * (Z : ℝ) →
      ‖∑ m ∈ (Ioc a c).filter (fun m =>
         Odd m ∧ Even (B m) ∧ ∃ p ∈ m.primeFactors, Y < p), z^(B m/2)‖ ≤
        ε * (c : ℝ) * W z


/-- Harmonic upper bound for a local product on smooth cofactors. No joint
primality test occurs here. The shift zero is allowed and keeps the full
finite product, even on the diagonal. -/
def H3 : Prop :=
  let B : ℕ → ℕ := fun m => ∑ q ∈ m.primeFactors, q
  ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, 1 ≤ j → ∀ k : ℕ, ∀ᶠ n : ℕ in atTop,
    let X : ℕ := 10^n
    let Y : ℕ := 10^(n/j)
    let H : ℕ := 10^(n/(k+4))
    let V := fun t : ℕ =>
      ∏ p ∈ ((Nat.primesLE (10^(n/256))).erase 2).filter (· ∣ t), (p : ℝ)/((p : ℝ)-1)
    let M := (Ioc 1 X.sqrt).filter (fun m =>
      Odd m ∧ Even (B m) ∧ ¬ ∃ p ∈ m.primeFactors, Y < p)
    (∑ m ∈ M, (∑ d ∈ Icc 1 H, ∑ e ∈ Icc 1 H,
      (V (2 * Nat.dist d (B m/2+d)) + V (2 * Nat.dist d (B m/2+e)))) /
      (H : ℝ)^2 / (m : ℝ)) ≤ C * log X / (j : ℝ)


lemma product_period {S : Finset ℕ} (w : ℕ → ℕ → ℝ)
    (hper : ∀ p ∈ S, ∀ n, w p (n%p) = w p n) (n : ℕ) :
    (∏ p ∈ S, w p (n % (∏ q ∈ S, q))) = ∏ p ∈ S, w p n := by
  apply prod_congr rfl
  intro p hp
  rw [← hper p hp (n % (∏ q ∈ S, q)), Nat.mod_mod_of_dvd n
      (show p ∣ ∏ q ∈ S, q from dvd_prod_of_mem (fun q : ℕ => q) hp), hper p hp]

lemma crt_split {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : Nat.Coprime a b)
    (u v : ℕ → ℝ) :
    (∑ n ∈ range (a*b), u (n%a) * v (n%b)) =
    (∑ i ∈ range a, u i) * (∑ j ∈ range b, v j) := by
  let r (n : ℕ) := (n%a,n%b)
  have hi : Set.InjOn r (↑(range (a*b)) : Set ℕ) := by
    intro n hn m hm he
    have h1 : n ≡ m [MOD a] := congrArg Prod.fst he
    have h2 : n ≡ m [MOD b] := congrArg Prod.snd he
    have h : n % (a*b) = m % (a*b) := (Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨h1,h2⟩
    rwa [Nat.mod_eq_of_lt (mem_range.mp hn), Nat.mod_eq_of_lt (mem_range.mp hm)] at h
  have hs : (range (a*b)).image r = range a ×ˢ range b := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro t ht
      obtain ⟨n,_,rfl⟩ := mem_image.mp ht
      exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt n ha), mem_range.mpr (Nat.mod_lt n hb)⟩
    · rw [card_image_of_injOn hi, card_product, card_range, card_range, card_range]
  have he := sum_image (f := fun x : ℕ × ℕ => u x.1 * v x.2) hi
  rw [hs, sum_product] at he
  rw [sum_mul]
  simp_rw [mul_sum]
  exact he.symm

lemma crt_prod {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) (w : ℕ → ℕ → ℝ)
    (hper : ∀ p ∈ S, ∀ n, w p (n%p) = w p n) :
    (∑ n ∈ range (∏ p ∈ S, p), ∏ p ∈ S, w p n) =
    ∏ p ∈ S, ∑ i ∈ range p, w p i := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    have hP := hS p (mem_insert_self _ _)
    have hs (q : ℕ) (hq : q ∈ S) := hS q (mem_insert_of_mem hq)
    have hw (q : ℕ) (hq : q ∈ S) := hper q (mem_insert_of_mem hq)
    let a := ∏ q ∈ S, q
    have ha : 0 < a := prod_pos fun q hq => (hs q hq).pos
    have hc : Nat.Coprime p a := by
      refine Nat.coprime_prod_right_iff.mpr ?_
      intro q hq
      exact (Nat.coprime_primes hP (hs q hq)).mpr (fun h => hp (h ▸ hq))
    have h := crt_split hP.pos ha hc (w p) (fun i => ∏ q ∈ S, w q i)
    simp_rw [prod_insert hp]
    rw [← ih hs hw]
    refine Eq.trans (sum_congr rfl ?_) h
    intro n _
    rw [hper p (mem_insert_self p S), product_period w hw]

lemma sum_periodic_bound {d : ℕ} (hd : 0 < d) (u : ℕ → ℝ) (hp : ∀ n, u (n%d) = u n)
    {r B : ℝ} (hr : 0 ≤ r) (hb : 0 ≤ B)
    (hs : (∑ n ∈ range d, u n) = d * r) (hu : ∀ n, u n ≤ B) (X : ℕ) :
    ∑ n ∈ range X, u n ≤ (X : ℝ)*r + d*B := by
  have hm (k : ℕ) : ∑ n ∈ range (k*d), u n = ((k*d : ℕ) : ℝ)*r := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, sum_range_add, ih]
      have he (i : ℕ) : u (k*d+i) = u i := by
        rw [← hp (k*d+i), Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, hp]
      rw [sum_congr rfl (fun i _ => he i), hs, Nat.cast_add, add_mul]
  have hq : X/d*d + X%d = X := Nat.div_add_mod' X d
  conv_lhs => rw [← hq, sum_range_add, hm]
  refine add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.div_mul_le_self X d) hr) ?_
  refine (sum_le_sum (fun n _ => hu _)).trans ?_
  rw [sum_const, nsmul_eq_mul, card_range]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.mod_lt X hd).le) hb


lemma sum_slide {p : ℕ} (_hp : 0 < p) (v : ℕ → ℝ)
    (hv : ∀ n, v (n%p) = v n) (A : ℕ) :
    ∑ n ∈ range p, v (n+A) = ∑ n ∈ range p, v n := by
  induction A with
  | zero => simp
  | succ A ih =>
    have he : v (p+A) = v A := by
      rw [← hv (p+A), Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, hv]
    have hs := sum_range_succ' (fun n => v (n+A)) p
    rw [sum_range_succ, he, ih, zero_add] at hs
    refine Eq.trans (sum_congr rfl ?_) (add_right_cancel hs).symm
    intro n _
    congr 1
    omega


set_option maxHeartbeats 5000000 in
/-- Orthogonal CRT sieve with a logarithmic moment cutoff. -/
lemma moment_sieve {P : Finset ℕ} (g : ℕ → ℝ) (u : ℕ → ℕ → ℝ)
  (primes : ∀ p ∈ P, Nat.Prime p)
  (nonneg : ∀ p ∈ P, 0 ≤ g p)
  (periodic : ∀ p ∈ P, ∀ n, u p (n%p) = u p n)
  (bounded : ∀ p ∈ P, ∀ n, |u p n| ≤ p)
  (mean : ∀ p ∈ P, (∑ n ∈ range p, u p n) = 0)
  (square : ∀ p ∈ P, (∑ n ∈ range p, (u p n)^2) = (p : ℝ)*g p)
  {Z : ℕ} (hZ : 1 < Z)
  (hcostZ : 2 * (∑ p ∈ P, g p / (1+g p) * log p) ≤ log Z)
  {C V : ℝ} (hC : 0 ≤ C) (hV : 0 < V)
  (hV' : V ≤ C * ∏ p ∈ P, (1 + g p))
  {X : ℕ} {T : Finset ℕ} (hT : T ⊆ range X)
  (hg : ∀ n ∈ T, ∀ p ∈ P, u p n = g p) :
  (T.card : ℝ) ≤ 2 * C * (X : ℝ) / V + (Z : ℝ)^6 := by
  let score (S : Finset ℕ) (n : ℕ) := ∏ p ∈ S, u p n
  let mass (S : Finset ℕ) := ∏ p ∈ S, g p

  have mass_nonneg {S} (h : S ⊆ P) : 0 ≤ mass S :=
    prod_nonneg fun p hp => nonneg p (h hp)

  have extended_score {S T : Finset ℕ} (h : S ⊆ T) (n : ℕ) :
      (∏ p ∈ T, if p ∈ S then u p n else 1) = score S n := by
    rw [← prod_filter]
    have ht : T.filter (· ∈ S) = S := by
      ext p
      rw [mem_filter]
      exact ⟨And.right, fun h' => ⟨h h',h'⟩⟩
    rw [ht]


  have orthogonal {S T : Finset ℕ} (hs : S ⊆ P) (ht : T ⊆ P) :
      let D := ∏ p ∈ S ∪ T, p
      (∑ n ∈ range D, score S n * score T n) =
      (D : ℝ) * (if S = T then mass S else 0) := by
    intro D
    have hu : S ∪ T ⊆ P := union_subset hs ht
    let w (p n : ℕ) := (if p ∈ S then u p n else 1) * (if p ∈ T then u p n else 1)
    have he (n : ℕ) : score S n * score T n = ∏ p ∈ S ∪ T, w p n := by
      unfold w
      rw [prod_mul_distrib, extended_score subset_union_left, extended_score subset_union_right]
    have hw (p : ℕ) (hp : p ∈ S ∪ T) (n : ℕ) : w p (n%p) = w p n := by
      unfold w
      rw [periodic p (hu hp)]
    rw [sum_congr rfl (fun n _ => he n), crt_prod (fun p hp => primes p (hu hp)) w hw]
    by_cases hst : S = T
    · subst T
      simp only [D, union_idempotent, if_true, Nat.cast_prod, mass, ← prod_mul_distrib]
      refine prod_congr rfl fun p hp => ?_
      simpa [w, hp, sq] using square p (hs hp)
    · rw [if_neg hst, mul_zero]
      obtain ⟨p,hp⟩ := not_forall.mp (mt Finset.ext hst)
      by_cases hpS : p ∈ S
      · have hpT : p ∉ T := fun h => hp (iff_of_true hpS h)
        exact prod_eq_zero (mem_union_left _ hpS) (by simpa [w,hpS,hpT] using mean p (hs hpS))
      · have hpT : p ∈ T := by by_contra h; exact hp (iff_of_false hpS h)
        exact prod_eq_zero (mem_union_right _ hpT) (by simpa [w,hpS,hpT] using mean p (ht hpT))

  have score_bound {S : Finset ℕ} (hs : S ⊆ P) (n : ℕ) :
      |score S n| ≤ ((∏ p ∈ S, p : ℕ) : ℝ) := by
    unfold score
    rw [Nat.cast_prod, Finset.abs_prod]
    exact prod_le_prod (fun p _ => abs_nonneg _) fun p hp => bounded p (hs hp) n


  let mods (Z : ℕ) := P.powerset.filter (fun S => ∏ p ∈ S, p ≤ Z)
  let G (Z : ℕ) := ∑ S ∈ mods Z, mass S

  have member {Z : ℕ} {S : Finset ℕ} (h : S ∈ mods Z) :
      S ⊆ P ∧ ∏ p ∈ S, p ≤ Z :=
    ⟨mem_powerset.mp (mem_filter.mp h).1,(mem_filter.mp h).2⟩

  have mods_card (Z : ℕ) : (mods Z).card ≤ Z := by
    let d (S : Finset ℕ) := ∏ p ∈ S, p
    have hf (S) (h : S ∈ mods Z) : (d S).primeFactors = S :=
      Nat.primeFactors_prod fun p hp => primes p ((member h).1 hp)
    have hi : Set.InjOn d (↑(mods Z) : Set (Finset ℕ)) := by
      intro S hS T hT he
      calc
        S = (d S).primeFactors := (hf S hS).symm
        _ = (d T).primeFactors := congrArg Nat.primeFactors he
        _ = T := hf T hT
    have hsub : (mods Z).image d ⊆ Icc 1 Z := by
      intro n hn
      obtain ⟨S,hS,rfl⟩ := mem_image.mp hn
      have hm := member hS
      exact mem_Icc.mpr ⟨prod_pos fun p hp => (primes p (hm.1 hp)).pos, hm.2⟩
    rw [← card_image_of_injOn hi]
    simpa using card_le_card hsub

  have pair_partial {Z : ℕ} {S T : Finset ℕ} (hS : S ∈ mods Z) (hT : T ∈ mods Z)
      (X : ℕ) :
      ∑ n ∈ range X, score S n * score T n ≤
        (X : ℝ) * (if S = T then mass S else 0) + (Z : ℝ)^4 := by
    obtain ⟨hs,hsZ⟩ := member hS
    obtain ⟨ht,htZ⟩ := member hT
    let D := ∏ p ∈ S ∪ T, p
    have hd : 0 < D := prod_pos fun p hp => (primes p (union_subset hs ht hp)).pos
    have hz : D ≤ Z * Z := by
      have hsi : 0 < ∏ p ∈ S ∩ T, p := prod_pos fun p hp =>
        (primes p (hs (mem_inter.mp hp).1)).pos
      have he := prod_union_inter (s₁ := S) (s₂ := T) (f := fun i : ℕ => i)
      calc
        D ≤ D * (∏ p ∈ S ∩ T, p) := Nat.le_mul_of_pos_right _ hsi
        _ = _ := he
        _ ≤ _ := Nat.mul_le_mul hsZ htZ
    let pairfun := fun n => score S n * score T n
    have hp (n : ℕ) : pairfun (n%D) = pairfun n := by
      have h (A : Finset ℕ) (ha : A ⊆ S ∪ T) : score A (n%D) = score A n := by
        apply prod_congr rfl
        intro p hpa
        have hpp := periodic p (union_subset hs ht (ha hpa))
        have hdv : p ∣ D := dvd_prod_of_mem (fun p : ℕ => p) (ha hpa)
        rw [← hpp (n%D), Nat.mod_mod_of_dvd n hdv, hpp]
      unfold pairfun
      rw [h S subset_union_left, h T subset_union_right]
    have hu (n : ℕ) : pairfun n ≤ (Z : ℝ)^2 := by
      apply (le_abs_self _).trans
      unfold pairfun
      rw [abs_mul, sq]
      exact mul_le_mul ((score_bound hs n).trans (by exact_mod_cast hsZ))
        ((score_bound ht n).trans (by exact_mod_cast htZ)) (abs_nonneg _) (by positivity)
    have hr : 0 ≤ if S = T then mass S else 0 := by split; exact mass_nonneg hs; exact le_rfl
    refine (sum_periodic_bound hd pairfun hp hr (by positivity) (orthogonal hs ht) hu X).trans ?_
    refine add_le_add le_rfl ?_
    have hz' : (D : ℝ) ≤ (Z : ℝ)^2 := by rw [sq]; exact_mod_cast hz
    exact (mul_le_mul_of_nonneg_right hz' (sq_nonneg _)).trans_eq (by ring)


  have energy (X Z : ℕ) :
      (∑ n ∈ range X, (∑ S ∈ mods Z, score S n)^2) ≤
      (X : ℝ)*G Z + (Z : ℝ)^6 := by
    have hs (S : Finset ℕ) (hS : S ∈ mods Z) :
        (∑ T ∈ mods Z, ∑ n ∈ range X, score S n * score T n) ≤
          (X : ℝ) * mass S + ((mods Z).card : ℝ) * (Z : ℝ)^4 := by
      refine (sum_le_sum fun _ hT => pair_partial hS hT X).trans_eq ?_
      rw [sum_add_distrib, ← mul_sum, sum_ite_eq_of_mem _ S (fun _ => mass S) hS,
          sum_const, nsmul_eq_mul]
    calc
      _ = ∑ S ∈ mods Z, ∑ T ∈ mods Z, ∑ n ∈ range X, score S n * score T n := by
        simp_rw [sq, sum_mul, mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun S _ => sum_comm
      _ ≤ _ := by
        refine (sum_le_sum hs).trans ?_
        rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
        refine add_le_add le_rfl ?_
        have hc : ((mods Z).card : ℝ) ≤ Z := by exact_mod_cast mods_card Z
        exact (mul_le_mul hc (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (Z : ℝ)^4))
          (by positivity) (by positivity)).trans_eq (by ring)

  /- A finite upper sieve, valid for arbitrary good scores meeting the
  per-prime mean and second moment conditions. -/
  have upper_bound {X : ℕ} (Z : ℕ) {T : Finset ℕ} (hT : T ⊆ range X)
      (hg : ∀ n ∈ T, ∀ p ∈ P, u p n = g p) :
      (T.card : ℝ)*G Z ^ 2 ≤ (X : ℝ)*G Z + (Z : ℝ)^6 := by
    calc
      _ = ∑ n ∈ T, (∑ S ∈ mods Z, score S n)^2 := by
        rw [show (T.card : ℝ)*G Z^2 = ∑ _n ∈ T, G Z^2 by simp]
        refine sum_congr rfl fun n hn => ?_
        apply congrArg (·^2)
        refine sum_congr rfl fun S hS => ?_
        exact prod_congr rfl fun p hp => (hg n hn p ((member hS).1 hp)).symm
      _ ≤ _ := (sum_le_sum_of_subset_of_nonneg hT fun _ _ _ => sq_nonneg _).trans (energy X Z)


  let total (Q : Finset ℕ) := ∏ p ∈ Q, (1 + g p)
  let cost (p : ℕ) := g p / (1 + g p) * log p
  let charge (S : Finset ℕ) := mass S * log ((∏ p ∈ S, p : ℕ) : ℝ)

  have mass_sum (Q : Finset ℕ) : ∑ S ∈ Q.powerset, mass S = total Q :=
    (prod_one_add Q).symm

  have charge_sum {Q : Finset ℕ} (h : Q ⊆ P) :
      ∑ S ∈ Q.powerset, charge S = total Q * ∑ p ∈ Q, cost p := by
    induction Q using Finset.induction_on with
    | empty => simp [charge]
    | @insert p Q hp ih =>
      have hq := (insert_subset_iff.mp h).2
      have hpp := (insert_subset_iff.mp h).1
      have hpg := nonneg p hpp
      have hpr := (primes p hpp).pos
      have ht : total (insert p Q) = (1+g p) * total Q := prod_insert hp
      have he (S) (hS : S ∈ Q.powerset) :
          charge (insert p S) = g p * charge S +
            (g p * log p) * mass S := by
        have hs := mem_powerset.mp hS
        have hpS : p ∉ S := fun h' => hp (hs h')
        have hpos : 0 < ∏ q ∈ S, q := prod_pos fun q h' => (primes q (hq (hs h'))).pos
        unfold charge mass
        rw [prod_insert hpS, prod_insert hpS, Nat.cast_mul,
          Real.log_mul (by positivity) (by positivity)]
        ring
      rw [sum_powerset_insert hp, sum_congr rfl he, sum_add_distrib, ← mul_sum,
        ← mul_sum, ih hq, mass_sum, ht, sum_insert hp]
      unfold cost
      have hp1 : 0 < 1+g p := by positivity
      field_simp
      ring

  have one_le_G {Z : ℕ} (hz : 1 ≤ Z) : 1 ≤ G Z := by
    have h : ∅ ∈ mods Z := by simp [mods, hz]
    simpa [G, mass] using (single_le_sum
      (f := mass) (fun S hS => mass_nonneg (member hS).1) h)

  have total_le {Z : ℕ} (hz : 1 < Z)
      (hcost : 2 * (∑ p ∈ P, cost p) ≤ log Z) : total P ≤ 2 * G Z := by
    have hl := log_pos (show (1 : ℝ) < Z by exact_mod_cast hz)
    have hq : 0 ≤ total P := prod_nonneg fun p hp => add_nonneg zero_le_one (nonneg p hp)
    have h : total P * log Z ≤ G Z * log Z + total P * ∑ p ∈ P, cost p := by
      rw [← charge_sum (Subset.refl P), ← mass_sum]
      unfold G mods
      rw [sum_filter, sum_mul,
        sum_mul, ← sum_add_distrib]
      refine sum_le_sum fun S hS => ?_
      have hs := mem_powerset.mp hS
      have hm := mass_nonneg hs
      have hpos : 0 < ∏ p ∈ S, p := prod_pos fun p hp => (primes p (hs hp)).pos
      unfold charge
      split
      · exact le_add_of_nonneg_right (mul_nonneg hm (log_nonneg (by exact_mod_cast hpos)))
      · rename_i h'
        rw [zero_mul, zero_add]
        exact mul_le_mul_of_nonneg_left (log_le_log (by positivity)
          (by exact_mod_cast (le_of_not_ge h'))) hm
    apply le_of_mul_le_mul_right _ hl
    linarith [mul_le_mul_of_nonneg_left hcost hq]

  have hu := upper_bound Z hT hg
  have hg0 : 1 ≤ G Z := one_le_G hZ.le
  have hg' : 0 < G Z := by linarith
  have hm : (X : ℝ)*G Z ≤ 2 * C * (X : ℝ) / V * (G Z)^2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hV]
    have hl : V ≤ C*(2*G Z) := hV'.trans (mul_le_mul_of_nonneg_left (total_le hZ hcostZ) hC)
    exact (mul_le_mul_of_nonneg_left hl (show 0 ≤ (X : ℝ)*G Z by positivity)).trans_eq (by ring)
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hg')
  rw [add_mul]
  exact hu.trans (add_le_add hm (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hg0)))

open scoped ArithmeticFunction

lemma log_factorial_sum (n : ℕ) :
    Real.log (n.factorial : ℝ) = ∑ k ∈ range (n + 1), Real.log (k : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity),
        sum_range_succ, ih, add_comm]

lemma factorial_weights (n : ℕ) :
    Real.log (n.factorial : ℝ) =
      ∑ d ∈ range (n + 1), ((n / d : ℕ) : ℝ) * Λ d := by
  rw [log_factorial_sum]
  have he (i : ℕ) (hi : i ∈ range (n + 1)) :
      Real.log (i : ℝ) = ∑ d ∈ range (n + 1), if i ≠ 0 ∧ d ∣ i then Λ d else 0 := by
    rw [← ArithmeticFunction.vonMangoldt_sum, ← sum_filter]
    apply congrArg (fun s : Finset ℕ => ∑ d ∈ s, Λ d)
    ext d
    simp only [Nat.mem_divisors, mem_filter, mem_range]
    obtain hi := mem_range.mp hi
    exact ⟨fun ⟨h, h'⟩ => ⟨lt_of_le_of_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero h') h) hi, h', h⟩,
      fun h => ⟨h.2.2, h.2.1⟩⟩
  rw [sum_congr rfl he, sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [← sum_filter, sum_const, Nat.card_multiples', nsmul_eq_mul]

lemma mangoldt_estimate {n : ℕ} (hn : 0 < n) :
    |(∑ d ∈ range (n + 1), Λ d / (d : ℝ)) - Real.log n| ≤ 8 := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hlog := log_nonneg (show (1 : ℝ) ≤ n by exact_mod_cast hn)
  have lower : (n : ℝ) * Real.log n - n ≤ Real.log (n.factorial : ℝ) := by
    have hpi : 0 ≤ Real.log (2 * Real.pi) :=
      Real.log_nonneg (by linarith [Real.pi_gt_three])
    linarith [Stirling.le_log_factorial_stirling hn.ne']
  have upper : Real.log (n.factorial : ℝ) ≤ (n + 1 : ℝ) * Real.log n := by
    rw [log_factorial_sum]
    calc
      _ ≤ ∑ _ ∈ range (n + 1), Real.log n := by
        refine sum_le_sum fun i hi => ?_
        by_cases h : i = 0
        · simpa [h] using hlog
        · exact Real.log_le_log (by positivity)
            (by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hi))
      _ = _ := by simp
  have hlow : Real.log (n.factorial : ℝ) ≤
      (n : ℝ) * ∑ d ∈ range (n + 1), Λ d / (d : ℝ) := by
    rw [factorial_weights, mul_sum]
    refine sum_le_sum fun d _ => ?_
    rw [← mul_div_assoc, mul_comm (n : ℝ), mul_div_assoc, mul_comm (Λ d)]
    exact mul_le_mul_of_nonneg_right Nat.cast_div_le ArithmeticFunction.vonMangoldt_nonneg
  have hhigh : (n : ℝ) * ∑ d ∈ range (n + 1), Λ d / (d : ℝ) ≤
      Real.log (n.factorial : ℝ) + Chebyshev.psi n := by
    have hI : Icc 0 n = range (n + 1) := by
      ext d
      simp only [mem_Icc, mem_range]
      omega
    rw [factorial_weights, Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast,
        hI, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun d _ => ?_
    have hd : (n : ℝ) / d ≤ ((n / d : ℕ) : ℝ) + 1 := by
      by_cases hd : d = 0
      · simp [hd]
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < d)]
      exact_mod_cast (show n ≤ (n / d + 1) * d by
        rw [add_mul, one_mul, mul_comm (n / d)]
        have := Nat.mod_add_div n d
        have := Nat.mod_lt n (Nat.pos_of_ne_zero hd)
        omega)
    have h := mul_le_mul_of_nonneg_right hd
      (ArithmeticFunction.vonMangoldt_nonneg (n := d))
    rw [add_mul, one_mul] at h
    rw [← mul_div_assoc, mul_comm (n : ℝ), mul_div_assoc, mul_comm (Λ d)]
    exact h
  have helm := Chebyshev.psi_le_const_mul_self hnR.le
  have h4 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
  have hm := mul_le_mul_of_nonneg_right h4 hnR.le
  have hl := Real.log_le_sub_one_of_pos hnR
  apply abs_le.mpr
  constructor
  · apply le_of_mul_le_mul_left _ hnR
    linarith
  · apply le_of_mul_le_mul_left _ hnR
    linarith



set_option maxHeartbeats 4200000 in
/-- Uniformly for translated intervals and all nonzero or zero shifts. -/
lemma shifted_sieve {Y : ℕ} (hy : 1 < Y) (hlog : 8 ≤ log Y) (h A N : ℕ)
    {T : Finset ℕ} (hT : T ⊆ range N)
    (hp : ∀ n ∈ T, Y < n+A ∧ (n+A).Prime ∧ (n+A+h).Prime) :
    (T.card : ℝ) ≤ 8 *
      (∏ p ∈ ((Nat.primesLE Y).erase 2).filter (· ∣ h), (p : ℝ)/((p : ℝ)-1)) *
        (N : ℝ) / (log Y)^2 + (Y : ℝ)^48 := by
  let primes (Y : ℕ) := (Nat.primesLE Y).erase 2
  let excluded (h p : ℕ) : Finset ℕ := if p ∣ h then {0} else {0, p - h%p}

  let beta (h p : ℕ) := ((excluded h p).card : ℝ)
  let weight (h p : ℕ) := beta h p / ((p : ℝ) - beta h p)
  let localScore (h p n : ℕ) : ℝ :=
    if n % p ∈ excluded h p then -1 else weight h p

  have prime_bounds {p Y : ℕ} (hp : p ∈ primes Y) : p.Prime ∧ 3 ≤ p ∧ p ≤ Y := by
    obtain ⟨h1,h2⟩ := mem_erase.mp hp
    obtain ⟨h3,h4⟩ := Nat.mem_primesLE.mp h2
    exact ⟨h4,by have := h4.two_le; omega,h3⟩

  have excluded_subset {p : ℕ} (hp : 0 < p) (h : ℕ) : excluded h p ⊆ range p := by
    intro n hn
    unfold excluded at hn
    split at hn
    · simpa [(mem_singleton.mp hn)] using hp
    · rename_i hx
      have h0 := mt Nat.dvd_of_mod_eq_zero hx
      simp only [mem_insert, mem_singleton] at hn
      exact mem_range.mpr (by omega)

  have beta_eq {p : ℕ} (hp : 0 < p) (h : ℕ) :
      beta h p = if p ∣ h then 1 else 2 := by
    have h0 : 0 ≠ p - h%p := by have := Nat.mod_lt h hp; omega
    by_cases hd : p ∣ h <;> simp [beta, excluded, hd, h0]

  have beta_bounds {p : ℕ} (hp : 0 < p) (h : ℕ) : 1 ≤ beta h p ∧ beta h p ≤ 2 := by
    rw [beta_eq hp]
    split <;> norm_num

  have weight_bounds {p : ℕ} (hp : 3 ≤ p) (h : ℕ) : 0 ≤ weight h p ∧ weight h p ≤ 2 := by
    have hb := beta_bounds (show 0 < p by omega) h
    have hpR : (3 : ℝ) ≤ p := by exact_mod_cast hp
    have h0 : 0 < (p : ℝ) - beta h p := by linarith
    unfold weight
    exact ⟨div_nonneg (by linarith) h0.le,(div_le_iff₀ h0).mpr (by linarith)⟩

  have local_sum {p : ℕ} (hp : 0 < p) (h : ℕ) (a b : ℝ) :
      (∑ n ∈ range p, if n%p ∈ excluded h p then a else b) =
      beta h p * a + ((p : ℝ) - beta h p) * b := by
    have he (n : ℕ) (hn : n ∈ range p) :
        (if n%p ∈ excluded h p then a else b) =
          (if n ∈ excluded h p then a-b else 0) + b := by
      rw [Nat.mod_eq_of_lt (mem_range.mp hn)]
      split <;> ring
    have hs : (range p).filter (· ∈ excluded h p) = excluded h p := by
      ext n
      rw [mem_filter]
      exact ⟨And.right,fun hn => ⟨excluded_subset hp h hn, hn⟩⟩
    rw [sum_congr rfl he, sum_add_distrib, ← sum_filter, hs, sum_const,
        sum_const, nsmul_eq_mul, nsmul_eq_mul, card_range]
    unfold beta
    ring


  have periodic : ∀ p ∈ primes Y, ∀ n, localScore h p (n%p) = localScore h p n := by
    intro p _ n
    simp only [localScore, Nat.mod_mod]
  have bounded : ∀ p ∈ primes Y, ∀ n, |localScore h p n| ≤ p := by
    intro p hp n
    have hpR : (3 : ℝ) ≤ p := by exact_mod_cast (prime_bounds hp).2.1
    have hw := weight_bounds (prime_bounds hp).2.1 h
    unfold localScore
    split
    · rw [abs_neg, abs_one]; linarith
    · rw [abs_of_nonneg hw.1]; linarith
  have mean : ∀ p ∈ primes Y, (∑ n ∈ range p, localScore h p n) = 0 := by
    intro p hp
    have hpR : (3 : ℝ) ≤ p := by exact_mod_cast (prime_bounds hp).2.1
    have h0 := (prime_bounds hp).1.pos
    have hpos : 0 < (p : ℝ) - beta h p := by linarith [(beta_bounds h0 h).2]
    unfold localScore
    rw [local_sum h0]
    unfold weight
    field_simp
    ring
  have square : ∀ p ∈ primes Y, (∑ n ∈ range p, (localScore h p n)^2) = (p : ℝ)*weight h p := by
    intro p hp
    have hpR : (3 : ℝ) ≤ p := by exact_mod_cast (prime_bounds hp).2.1
    have h0 := (prime_bounds hp).1.pos
    have hpos : 0 < (p : ℝ) - beta h p := by linarith [(beta_bounds h0 h).2]
    simp only [localScore, ite_pow]
    rw [local_sum h0]
    unfold weight
    field_simp
    ring


  have good_score {p Y n h : ℕ} (hp : p ∈ primes Y)
      (hn : Y < n) (hpn : n.Prime) (hph : (n+h).Prime) :
      localScore h p n = weight h p := by
    obtain ⟨hpp,_,hpY⟩ := prime_bounds hp
    have hn0 : n%p ≠ 0 := by
      intro h0
      have := (Nat.prime_dvd_prime_iff_eq hpp hpn).mp (Nat.dvd_of_mod_eq_zero h0)
      omega
    have hn1 : n%p ≠ p-h%p := by
      intro h0
      have h1 : (n+h)%p = 0 := by
        rw [Nat.add_mod, h0, Nat.sub_add_cancel (Nat.mod_lt h hpp.pos).le, Nat.mod_self]
      have := (Nat.prime_dvd_prime_iff_eq hpp hph).mp (Nat.dvd_of_mod_eq_zero h1)
      omega
    have hs : n%p ∉ excluded h p := by
      unfold excluded
      split <;> simp [hn0,hn1]
    exact if_neg hs


  have cost_eq {Y p : ℕ} (hp : p ∈ primes Y) (h : ℕ) :
      (weight h p / (1 + weight h p) * log p) = beta h p * (Λ p / (p : ℝ)) := by
    have hpR : (3 : ℝ) ≤ p := by exact_mod_cast (prime_bounds hp).2.1
    have h0 := (prime_bounds hp).1
    have hpos : 0 < (p : ℝ) - beta h p := by linarith [(beta_bounds h0.pos h).2]
    have hpr : 0 < (p : ℝ) := by linarith
    rw [ArithmeticFunction.vonMangoldt_apply_prime h0]
    change weight h p / (1 + weight h p) * log p = _
    unfold weight
    rw [show 1 + beta h p / ((p : ℝ) - beta h p) = p / ((p : ℝ) - beta h p) by
      field_simp; ring]
    field_simp

  have small_cost {Y : ℕ} (hy : 1 < Y) (hlog : 8 ≤ log Y) (h : ℕ) :
      2 * (∑ p ∈ primes Y, weight h p / (1 + weight h p) * log p) ≤ log ((Y^8 : ℕ) : ℝ) := by
    have hp : primes Y ⊆ range (Y+1) := fun p h => mem_range.mpr (by
      have := (prime_bounds h).2.2; omega)
    have hq : ∑ p ∈ primes Y, (weight h p / (1 + weight h p) * log p) ≤
        2 * ∑ d ∈ range (Y+1), Λ d / (d : ℝ) := by
      rw [mul_sum]
      refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg hp fun d _ _ =>
        mul_nonneg (by norm_num) (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)))
      intro p hp'
      rw [cost_eq hp']
      exact mul_le_mul_of_nonneg_right (beta_bounds (prime_bounds hp').1.pos h).2
        (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity))
    change 2 * (∑ p ∈ primes Y, (weight h p / (1 + weight h p) * log p)) ≤ _
    rw [Nat.cast_pow, Real.log_pow]
    norm_num
    linarith [(abs_le.mp (mangoldt_estimate (by omega : 0 < Y))).2]


  let factor (p : ℕ) := (p : ℝ) / ((p : ℝ)-1)

  have factor_nonneg {p : ℕ} (hp : 2 ≤ p) : 0 ≤ factor p :=
    div_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ p by omega)))

  have lower_product {Y : ℕ} (hy : 1 < Y) :
      log Y ≤ 2 * ∏ p ∈ primes Y, factor p := by
    let f : ℕ →* ℝ := {
      toFun := fun n => (n : ℝ)⁻¹
      map_one' := by simp
      map_mul' := by intro a b; simp [mul_comm] }
    have hf {p : ℕ} (hp : p.Prime) : ‖f p‖ < 1 := by
      change ‖(p : ℝ)⁻¹‖ < 1
      rw [Real.norm_of_nonneg (by positivity)]
      exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
    have hs : ∀ m ∈ Icc 1 Y, m ∈ (Y+1).smoothNumbers := by
      intro m hm
      obtain ⟨hl, hu⟩ := mem_Icc.mp hm
      exact Nat.mem_smoothNumbers'.mpr fun p _ hd =>
        Nat.lt_succ_of_le ((Nat.le_of_dvd hl hd).trans hu)
    have hh := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
      (f := f) hf (Y+1)).2
    have ha : log Y ≤ (harmonic Y : ℝ) := by
      simpa using log_le_harmonic_floor (Y : ℝ) (by positivity)
    have hb : (harmonic Y : ℝ) = ∑ m ∈ Icc 1 Y, f m := by
      simp [harmonic_eq_sum_Icc, f]
    rw [hb, ← sum_subtype_of_mem (fun m => f m) hs] at ha
    refine ha.trans ((sum_le_hasSum _
      (fun m _ => show 0 ≤ ((m.val : ℕ) : ℝ)⁻¹ by positivity) hh).trans_eq ?_)
    have he (p : ℕ) (hp : p ∈ Nat.primesLE Y) : (1 - f p)⁻¹ = factor p := by
      have hpr : 0 < (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).pos
      change (1 - (p : ℝ)⁻¹)⁻¹ = _
      rw [show 1 - (p : ℝ)⁻¹ = (p-1 : ℝ) / p by field_simp, inv_div]
    change (∏ p ∈ Nat.primesLE Y, (1 - f p)⁻¹) = _
    rw [prod_congr rfl he, ← mul_prod_erase _ factor (Nat.mem_primesLE.mpr ⟨hy,Nat.prime_two⟩)]
    norm_num [factor, primes]


  let badPrimes (Y h : ℕ) := (primes Y).filter (· ∣ h)
  let singular (Y h : ℕ) := ∏ p ∈ badPrimes Y h, factor p

  have factor_compare {Y p : ℕ} (hp : p ∈ primes Y) (h : ℕ) :
      (factor p)^2 ≤ (1 + weight h p) * (if p ∣ h then factor p else 1) := by
    have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (prime_bounds hp).2.1
    have hp1 : 0 < (p : ℝ)-1 := by linarith
    have hp2 : 0 < (p : ℝ)-2 := by linarith
    unfold weight factor
    rw [beta_eq (prime_bounds hp).1.pos]
    split
    · apply le_of_eq
      field_simp
      ring
    · rw [mul_one, show 1 + 2 / ((p : ℝ) - 2) = (p : ℝ)/(p-2) by field_simp; ring]
      have hp0 : (0 : ℝ) < p := by linarith
      field_simp
      nlinarith

  have hb : 0 ≤ singular Y h := prod_nonneg fun _ hp =>
    factor_nonneg (prime_bounds (mem_filter.mp hp).1).1.two_le
  have ha := pow_le_pow_left₀ (show 0 ≤ log Y by linarith) (lower_product hy) 2
  rw [mul_pow, ← prod_pow] at ha
  have hc : ∏ p ∈ primes Y, factor p ^ 2 ≤
      (∏ p ∈ primes Y, (1 + weight h p)) * singular Y h := by
    refine (prod_le_prod (fun _ _ => sq_nonneg _) fun _ hp => factor_compare hp h).trans_eq ?_
    rw [prod_mul_distrib, ← prod_filter]
  have hlow : (log Y)^2 ≤ (4 * singular Y h) * (∏ p ∈ primes Y, (1 + weight h p)) := by
    linarith
  have hZ := one_lt_pow₀ hy (by decide : 8 ≠ 0)
  have hper (p : ℕ) (hP : p ∈ primes Y) (n : ℕ) :
      localScore h p (n%p+A) = localScore h p (n+A) := by
    rw [← periodic p hP (n%p+A), Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, periodic p hP]
  have hmean (p : ℕ) (hP : p ∈ primes Y) : (∑ n ∈ range p, localScore h p (n+A)) = 0 :=
    (sum_slide (prime_bounds hP).1.pos (localScore h p) (periodic p hP) A).trans (mean p hP)
  have hsquare (p : ℕ) (hP : p ∈ primes Y) :
      (∑ n ∈ range p, (localScore h p (n+A))^2) = (p : ℝ)*weight h p :=
    (sum_slide (prime_bounds hP).1.pos (fun n => (localScore h p n)^2)
      (fun n => congrArg (·^2) (periodic p hP n)) A).trans (square p hP)
  have hypos : 0 < log Y := by linarith
  have hres := moment_sieve (P := primes Y) (weight h) (fun p n => localScore h p (n+A))
    (fun _ hp => (prime_bounds hp).1) (fun _ hp => (weight_bounds (prime_bounds hp).2.1 h).1)
    hper (fun p hP n => bounded p hP (n+A)) hmean hsquare hZ (small_cost hy hlog h)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hb) (sq_pos_of_pos hypos) hlow hT
    (fun n hn p hP => good_score hP (hp n hn).1 (hp n hn).2.1 (hp n hn).2.2)
  rw [Nat.cast_pow, ← pow_mul, ← mul_assoc (2 : ℝ), show (2 : ℝ)*4=8 by norm_num] at hres
  exact hres


/-- Exact detection of equality, with enough padding to exclude wraparound. -/
lemma detect {ω : ℂ} {D : ℕ} (hω : IsPrimitiveRoot ω D) {a b : ℕ}
    (ha : a < D) (hb : b < D) :
    (∑ r ∈ range D, (ω^r)^a * ((ω^r)⁻¹)^b) = if a = b then (D : ℂ) else 0 := by
  have hd : D ≠ 0 := by omega
  have hw : ω ≠ 0 := hω.ne_zero hd
  have he (r : ℕ) : (ω^r)^a * ((ω^r)⁻¹)^b = (ω^a / ω^b)^r := by
    rw [div_pow, div_eq_mul_inv, inv_pow, pow_right_comm ω r a, pow_right_comm ω r b]
  rw [sum_congr rfl (fun r _ => he r)]
  split
  · subst b
    simp [hw]
  · rename_i hn
    have hne : ω^a / ω^b ≠ 1 := fun h =>
      hn (hω.pow_inj ha hb ((div_eq_one_iff_eq (pow_ne_zero _ hw)).mp h))
    rw [geom_sum_eq hne, div_pow, pow_right_comm ω a D, pow_right_comm ω b D, hω.pow_eq_one]
    simp

lemma power_increment {z : ℂ} (hz : ‖z‖ = 1) (d : ℕ) :
    ‖z^d - 1‖ ≤ (d : ℝ) * ‖z-1‖ := by
  induction d with
  | zero => simp
  | succ d ih =>
    have he : z^(d+1)-1 = z^d * (z-1) + (z^d-1) := by ring
    rw [he]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_pow, hz, one_pow, one_mul, Nat.cast_add, Nat.cast_one]
    linarith

lemma low_frequency {z : ℂ} (hz : ‖z‖ = 1) {d e H : ℕ} (hd : d ≤ H) (he : e ≤ H) :
    ‖z^d - z^e‖ ≤ 2 * (H : ℝ) * ‖z-1‖ := by
  have h := norm_sub_le (z^d - 1) (z^e - 1)
  rw [sub_sub_sub_cancel_right] at h
  have h1 := mul_le_mul_of_nonneg_right (show (d : ℝ) ≤ H by exact_mod_cast hd) (norm_nonneg (z-1))
  have h2 := mul_le_mul_of_nonneg_right (show (e : ℝ) ≤ H by exact_mod_cast he) (norm_nonneg (z-1))
  linarith [power_increment hz d, power_increment hz e]


lemma detect_weight {ω : ℂ} {D : ℕ} (hω : IsPrimitiveRoot ω D) {A : Finset ℕ}
    (hA : ∀ i ∈ A, i < D) (f : ℕ → ℝ) {a : ℕ} (ha : a ∈ A) :
    (∑ r ∈ range D, (ω^r)^a * (∑ i ∈ A, (f i : ℂ) * ((ω^r)⁻¹)^i)) =
      (D : ℂ) * f a := by
  simp_rw [mul_sum]
  rw [sum_comm]
  have he (i : ℕ) (hi : i ∈ A) :
      (∑ r ∈ range D, (ω^r)^a * ((f i : ℂ) * ((ω^r)⁻¹)^i)) =
        if a = i then (D : ℂ)*f i else 0 := by
    calc
      _ = (f i : ℂ) * ∑ r ∈ range D, (ω^r)^a * ((ω^r)⁻¹)^i := by
        rw [mul_sum]
        exact sum_congr rfl fun r _ => mul_left_comm _ _ _
      _ = _ := by rw [detect hω (hA a ha) (hA i hi)]; split <;> ring
  rw [sum_congr rfl he, sum_ite_eq_of_mem _ a _ ha]

lemma detect_block {ω : ℂ} {D : ℕ} (hω : IsPrimitiveRoot ω D)
    {A I M : Finset ℕ} (hA : ∀ i ∈ A, i < D) (f : ℕ → ℝ) (b : ℕ → ℕ) (d e : ℕ)
    (h : ∀ m ∈ M, ∀ i ∈ I, i + b m + e ∈ A) :
    (∑ r ∈ range D, (∑ i ∈ I, (f (i+d) : ℂ) * (ω^r)^i) *
      (∑ t ∈ A, (f t : ℂ) * ((ω^r)⁻¹)^t) * (∑ m ∈ M, (ω^r)^(b m)) * (ω^r)^e) =
    (D : ℂ) * ((∑ m ∈ M, ∑ i ∈ I, f (i+d) * f (i+b m+e) : ℝ) : ℂ) := by
  let F (r : ℕ) := ∑ t ∈ A, (f t : ℂ) * ((ω^r)⁻¹)^t
  calc
    _ = ∑ r ∈ range D, ∑ m ∈ M, ∑ i ∈ I,
        (f (i+d) : ℂ) * ((ω^r)^(i+b m+e) * F r) := by
      refine sum_congr rfl fun r _ => ?_
      rw [mul_sum, sum_mul]
      refine sum_congr rfl fun m _ => ?_
      rw [sum_mul, sum_mul, sum_mul]
      refine sum_congr rfl fun i _ => ?_
      rw [pow_add, pow_add]
      unfold F
      ring
    _ = _ := by
      rw [sum_comm, Complex.ofReal_sum, mul_sum]
      refine sum_congr rfl fun m hm => ?_
      rw [sum_comm, Complex.ofReal_sum, mul_sum]
      refine sum_congr rfl fun i hi => ?_
      unfold F
      rw [← mul_sum, detect_weight hω hA f (h m hm i hi), Complex.ofReal_mul]
      ring

lemma detect_difference {ω : ℂ} {D : ℕ} (hω : IsPrimitiveRoot ω D)
    {A I M : Finset ℕ} (hA : ∀ i ∈ A, i < D) (f : ℕ → ℝ) (b : ℕ → ℕ) (d e : ℕ)
    (hd : ∀ m ∈ M, ∀ i ∈ I, i+b m+d ∈ A)
    (he : ∀ m ∈ M, ∀ i ∈ I, i+b m+e ∈ A) :
    (∑ r ∈ range D, (∑ i ∈ I, (f (i+d) : ℂ) * (ω^r)^i) *
      (∑ t ∈ A, (f t : ℂ) * ((ω^r)⁻¹)^t) * (∑ m ∈ M, (ω^r)^(b m)) *
      ((ω^r)^d - (ω^r)^e)) =
    (D : ℂ) * ((∑ m ∈ M, ∑ i ∈ I,
      (f (i+d) * f (i+b m+d) - f (i+d) * f (i+b m+e)) : ℝ) : ℂ) := by
  simp_rw [mul_sub, sum_sub_distrib]
  rw [detect_block hω hA f b d d hd, detect_block hω hA f b d e he,
    Complex.ofReal_sub, mul_sub]


open scoped ComplexConjugate

lemma norm_inv_sum {z : ℂ} (hz : ‖z‖ = 1) (A : Finset ℕ) (f : ℕ → ℝ) :
    ‖∑ t ∈ A, (f t : ℂ) * (z⁻¹)^t‖ = ‖∑ t ∈ A, (f t : ℂ) * z^t‖ := by
  have he : (∑ t ∈ A, (f t : ℂ) * (z⁻¹)^t) = conj (∑ t ∈ A, (f t : ℂ) * z^t) := by
    simp only [Complex.inv_eq_conj hz, map_sum, map_mul, map_pow, Complex.conj_ofReal]
  rw [he, RCLike.norm_conj]

lemma spectral_pair (u v g t : ℂ) {w A : ℝ} (hw : 0 ≤ w) (ha : 0 ≤ A)
    (hg : ‖g‖*‖t‖ ≤ 2*A*w) :
    ‖u*v*g*t‖ ≤ A * (‖u‖^2*w + ‖v‖^2*w) := by
  rw [norm_mul, norm_mul, norm_mul, mul_assoc (‖u‖*‖v‖)]
  refine (mul_le_mul_of_nonneg_left hg (by positivity)).trans ?_
  linarith [mul_nonneg (mul_nonneg ha hw) (sq_nonneg (‖u‖-‖v‖))]

lemma spectral_bound {ω : ℂ} {D : ℕ} (hω : IsPrimitiveRoot ω D) (hD : 0 < D)
    {A I M : Finset ℕ} (hA : ∀ i ∈ A, i < D) (f : ℕ → ℝ) (b : ℕ → ℕ) (d e : ℕ)
    (hd : ∀ m ∈ M, ∀ i ∈ I, i+b m+d ∈ A)
    (he : ∀ m ∈ M, ∀ i ∈ I, i+b m+e ∈ A)
    (w : ℂ → ℝ) (hw : ∀ z : ℂ, 0 ≤ w z)
    {P Q : ℝ} (hp : 0 ≤ P)
    (hshift : ∀ z : ℂ, ‖z‖ = 1 → ‖∑ m ∈ M, z^(b m)‖ * ‖z^d - z^e‖ ≤ 2*P*w z)
    (hu : (∑ r ∈ range D, ‖∑ i ∈ I, (f (i+d) : ℂ) * (ω^r)^i‖^2 * w (ω^r)) ≤ D * Q)
    (hv : (∑ r ∈ range D, ‖∑ t ∈ A, (f t : ℂ) * (ω^r)^t‖^2 * w (ω^r)) ≤ D * Q) :
    |∑ m ∈ M, ∑ i ∈ I, (f (i+d)*f (i+b m+d) - f (i+d)*f (i+b m+e))| ≤ 2 * P * Q := by
  have hd' : 0 < (D : ℝ) := by exact_mod_cast hD
  apply le_of_mul_le_mul_left _ hd'
  rw [← Real.norm_eq_abs, ← Complex.norm_real, ← Complex.norm_natCast, ← norm_mul,
    ← detect_difference hω hA f b d e hd he]
  refine (norm_sum_le _ _).trans ?_
  have hb (r : ℕ) := show ‖ω ^ r‖ = 1 by rw [norm_pow, hω.norm'_eq_one hD.ne', one_pow]
  refine (sum_le_sum (fun r _ => spectral_pair _ _ _ _ (hw _) hp (hshift _ (hb r)))).trans ?_
  simp_rw [norm_inv_sum (hb _)]
  rw [← mul_sum, sum_add_distrib]
  exact (mul_le_mul_of_nonneg_left (add_le_add hu hv) hp).trans_eq (by rw [Complex.norm_natCast]; ring)

lemma centered_multiplier {H d e : ℕ} (hd : d ≤ H) (he : e ≤ H)
    {M : Finset ℕ} {B : ℝ} (hm : (M.card : ℝ) ≤ B)
    (b : ℕ → ℕ) {z : ℂ} (hz : ‖z‖ = 1) {ε w Z : ℝ}
    (hw : 0 ≤ w) (hB : 0 ≤ B) (hε : 0 < ε) (_hz' : 0 < Z)
    (hcut : (H : ℝ) ≤ ε * Z)
    (hclose : ‖z-1‖*Z ≤ 1 → 1 ≤ w)
    (hfar : 1 < ‖z-1‖*Z → ‖∑ m ∈ M, z^(b m)‖ ≤ ε * B * w) :
    ‖∑ m ∈ M, z^(b m)‖ * ‖z^d-z^e‖ ≤ 2*(ε*B)*w := by
  rcases le_or_gt (‖z-1‖*Z) 1 with ha | ha
  · have hnorm : ‖∑ m ∈ M, z^(b m)‖ ≤ B := by
      refine (norm_sum_le _ _).trans ?_
      simpa [norm_pow, hz] using hm
    have hh : (H : ℝ) * ‖z-1‖ ≤ ε := by
      calc
        _ ≤ ε * Z * ‖z-1‖ := mul_le_mul_of_nonneg_right hcut (norm_nonneg _)
        _ = ε * (‖z-1‖ * Z) := by ring
        _ ≤ ε := mul_le_of_le_one_right hε.le ha
    have hc := hclose ha
    have hl := low_frequency hz hd he
    have hs : ‖z^d-z^e‖ ≤ 2*ε := by linarith
    exact (mul_le_mul hnorm hs (norm_nonneg _) hB).trans
      ((show B * (2*ε) = 2*(ε*B) by ring).le.trans (le_mul_of_one_le_right (by positivity) hc))
  · have h2 : ‖z^d-z^e‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      norm_num [norm_pow,hz]
    exact (mul_le_mul (hfar ha) h2 (norm_nonneg _) (by positivity)).trans_eq (by ring)


lemma major_weight (X Z : ℕ) (hx : 1 ≤ X) :
    let W := fun z : ℂ => (insert 1 (Icc 1 X)).sup' (insert_nonempty _ _)
      (fun a => if ‖z^a-1‖ * (Z : ℝ) ≤ 1 then (Real.sqrt (Real.sqrt a))⁻¹ else (log X)⁻¹)
    (∀ z : ℂ, 0 ≤ W z) ∧ (∀ z : ℂ, ‖z-1‖ * (Z : ℝ) ≤ 1 → 1 ≤ W z) := by
  intro W
  have he (z : ℂ) :
      (if ‖z-1‖ * (Z : ℝ) ≤ 1 then 1 else (log X)⁻¹) ≤ W z := by
    unfold W
    have h := Finset.le_sup' (s := insert 1 (Icc 1 X))
      (fun a : ℕ => if ‖z^a-1‖ * (Z : ℝ) ≤ 1 then (Real.sqrt (Real.sqrt a))⁻¹ else (log X)⁻¹)
      (mem_insert_self 1 (Icc 1 X))
    simpa only [pow_one, Nat.cast_one, Real.sqrt_one, inv_one] using h
  constructor
  · intro z
    have hlog := log_nonneg (show (1 : ℝ) ≤ X by exact_mod_cast hx)
    refine le_trans ?_ (he z)
    split <;> positivity
  · intro z hz
    simpa [hz] using he z


lemma pair_interval {Y A : ℕ} (hy : 1 < Y) (hlog : 8 ≤ log Y) (hA : Y ≤ 2*A+1)
    (R d e : ℕ) :
  let f := (fun i : ℕ => if (2*i+1).Prime then (1:ℝ) else 0)
  let V := (fun t : ℕ => ∏ p ∈ ((Nat.primesLE Y).erase 2).filter (· ∣ t), (p : ℝ)/((p : ℝ)-1))
  |∑ i ∈ Ioc A R, f (i+d) * f (i+e)| ≤
    16 * ((R-A : ℕ) : ℝ) * V (2*Nat.dist d e) / (log Y)^2 + (Y : ℝ)^48 := by
  intro f V
  let S := (Ioc A R).filter fun i => (2*(i+d)+1).Prime ∧ (2*(i+e)+1).Prime
  have hsum : (∑ i ∈ Ioc A R, f (i+d) * f (i+e)) = (S.card : ℝ) := by
    have he (i : ℕ) : f (i+d)*f (i+e) =
      if (2*(i+d)+1).Prime ∧ (2*(i+e)+1).Prime then (1:ℝ) else 0 := by
      unfold f
      by_cases hd : (2*(i+d)+1).Prime <;> by_cases he : (2*(i+e)+1).Prime <;> simp [hd,he]
    rw [sum_congr rfl (fun i _ => he i), ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  let r (i : ℕ) := 2*(i-A-1)
  let T := S.image r
  have hi : Set.InjOn r (↑S : Set ℕ) := by
    intro i hi j hj hij
    have hi1 := (mem_Ioc.mp (mem_filter.mp hi).1).1
    have hj1 := (mem_Ioc.mp (mem_filter.mp hj).1).1
    unfold r at hij
    omega
  have ht : T ⊆ range (2*(R-A)) := by
    intro n hn
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
    obtain ⟨hi1,hi2⟩ := mem_Ioc.mp (mem_filter.mp hi).1
    unfold r
    rw [mem_range]
    omega
  let B := 2*(A+1+min d e)+1
  let t := 2*Nat.dist d e
  have hp (n : ℕ) (hn : n ∈ T) : Y < n+B ∧ (n+B).Prime ∧ (n+B+t).Prime := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
    obtain ⟨hri,hpd,hpe⟩ := mem_filter.mp hi
    have hi1 := (mem_Ioc.mp hri).1
    unfold r B t Nat.dist
    refine ⟨by omega,?_⟩
    rcases le_total d e with h | h
    · constructor
      · convert hpd using 1; omega
      · convert hpe using 1; omega
    · constructor
      · convert hpe using 1; omega
      · convert hpd using 1; omega
  rw [hsum, abs_of_nonneg (by positivity), ← card_image_of_injOn hi]
  refine (shifted_sieve hy hlog t B _ ht hp).trans_eq ?_
  unfold V t
  push_cast
  ring


lemma rectangle {X H Z : ℕ} (hx : 4 ≤ X) (hh : H ≤ X.sqrt) (hz : 0 < Z)
    {ε C : ℝ} (heps : 0 < ε) (hC : 0 < C) (hcut : (H : ℝ) ≤ ε * Z)
    (f : ℕ → ℝ) (b : ℕ → ℕ) (keep : ℕ → Prop) [DecidablePred keep]
    (hb : ∀ m, 0 < m → b m ≤ m)
    (w : ℂ → ℝ) (hw : ∀ z : ℂ, 0 ≤ w z)
    (hw1 : ∀ z : ℂ, ‖z-1‖ * (Z : ℝ) ≤ 1 → 1 ≤ w z)
    (hF : ∀ ω : ℂ, IsPrimitiveRoot ω (10*X) → ∀ a c d U : ℕ, d ≤ X.sqrt → c ≤ U →
      X.sqrt ≤ U → U ≤ 4*X →
      (∑ r ∈ range (10*X),
        ‖∑ i ∈ Ioc a c, (f (i+d) : ℂ) * (ω^r)^i‖^2 * w (ω^r)) ≤
        ((10*X : ℕ) : ℝ) * (C * (U : ℝ) / (log X)^2))
    (hG : ∀ a c : ℕ, c ≤ X.sqrt → ∀ z : ℂ, ‖z‖ = 1 → 1 < ‖z-1‖ * (Z : ℝ) →
      ‖∑ m ∈ (Ioc a c).filter keep, z^(b m)‖ ≤ ε * (c : ℝ) * w z)
    {a c d e : ℕ} (ha : 1 ≤ a) (hc : c ≤ X.sqrt) (hac : c ≤ 2*a)
    (hd : d ≤ H) (he : e ≤ H) (K : ℕ) :
    |∑ m ∈ (Ioc a c).filter keep, ∑ i ∈ Ioc K ((X/a-1)/2-H),
      (f (i+d)*f (i+b m+d) - f (i+d)*f (i+b m+e))| ≤
      12 * ε * C * X / (log X)^2 := by
  have hL := logX_pos hx
  by_cases hac' : c ≤ a
  · simp [Ioc_eq_empty_of_le hac']
    positivity
  have ha' : a ≤ X.sqrt := by omega
  let D := 10*X
  let P := X/a
  let U := 3*P
  let J := (X/a-1)/2-H
  let M := (Ioc a c).filter keep
  have hs : X.sqrt ≤ P := by
    rw [show P = X/a by rfl, Nat.le_div_iff_mul_le ha]
    exact (Nat.mul_le_mul_left _ ha').trans (Nat.sqrt_le _)
  have hp : P ≤ X := Nat.div_le_self _ _
  have hu : U ≤ 4*X := by unfold U; omega
  have hU : X.sqrt ≤ U := by unfold U; omega
  have hJ : J ≤ P := by change (P-1)/2-H ≤ P; omega
  have hm : (M.card : ℝ) ≤ c := by
    have : M.card ≤ c := (card_filter_le _ _).trans (by simp)
    exact_mod_cast this
  have hD : 0 < D := by unfold D; omega
  let ω := Complex.exp (2*Real.pi*Complex.I/D)
  have hω : IsPrimitiveRoot ω D := Complex.isPrimitiveRoot_exp D hD.ne'
  have hA : ∀ i ∈ Ioc 0 U, i < D := by
    intro i hi
    unfold D
    have := (mem_Ioc.mp hi).2
    omega
  have had (u : ℕ) (h : u ≤ H) (m : ℕ) (hm : m ∈ M) (i : ℕ) (hi : i ∈ Ioc K J) :
      i+b m+u ∈ Ioc 0 U := by
    obtain ⟨hm1,hm2⟩ := mem_Ioc.mp (mem_filter.mp hm).1
    obtain ⟨hi1,hi2⟩ := mem_Ioc.mp hi
    have := hb m (by omega)
    unfold U
    rw [mem_Ioc]
    omega
  have hshift (z : ℂ) (z1 : ‖z‖ = 1) :
      ‖∑ m ∈ M, z^(b m)‖ * ‖z^d-z^e‖ ≤ 2*(ε*(c : ℝ))*w z :=
    centered_multiplier hd he hm b z1 (hw z) (by positivity) heps (by positivity)
      hcut (hw1 z) (hG a c hc z z1)
  have hu1 := hF ω hω K J d U (hd.trans hh) (by unfold U; omega) hU hu
  have hu2 := hF ω hω 0 U 0 U (Nat.zero_le _) le_rfl hU hu
  simp only [Nat.add_zero] at hu2
  refine (spectral_bound hω hD hA f b d e (had _ hd) (had _ he) w hw
    (by positivity) hshift hu1 hu2).trans ?_
  have hcU : (c : ℝ)*U ≤ 6*X := by
    have : c*U ≤ 6*X := calc
      _ ≤ (2*a)*(3*P) := Nat.mul_le_mul_right _ hac
      _ = 6*(a*(X/a)) := by unfold P; ring
      _ ≤ 6*X := Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
    exact_mod_cast this
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  linarith [mul_le_mul_of_nonneg_left hcU (show 0 ≤ 2*ε*C by positivity)]


lemma trimmed {K : ℕ} (F : ℕ → ℝ) {c a : ℝ} (hc : 0 ≤ c) (ha : 0 ≤ a)
    (hint : ∀ A R : ℕ, K ≤ A → |∑ i ∈ Ioc A R, F i| ≤ c * ((R-A : ℕ) : ℝ) + a)
    {N T : ℕ} (ht : T ≤ N) :
    |(∑ i ∈ Ioc K N, F i) - ∑ i ∈ Ioc K T, F i| ≤ c * ((N-T : ℕ) : ℝ) + a := by
  rcases le_total K N with h | h
  · have he : Ioc K (max K T) = Ioc K T := by
      ext i
      rw [mem_Ioc, mem_Ioc]
      omega
    rw [← he, ← sum_Ioc_consecutive F (le_max_left K T) (max_le h ht), add_sub_cancel_left]
    refine (hint _ _ (le_max_left _ _)).trans ?_
    exact add_le_add (mul_le_mul_of_nonneg_left (by exact_mod_cast
      (show N - max K T ≤ N - T by omega)) hc) le_rfl
  · rw [Ioc_eq_empty_of_le h, Ioc_eq_empty_of_le (ht.trans h), sum_empty, sub_zero, abs_zero]
    positivity


lemma product_nonneg (Y t : ℕ) :
    0 ≤ (∏ p ∈ ((Nat.primesLE Y).erase 2).filter (· ∣ t), (p : ℝ)/((p : ℝ)-1)) := by
  refine prod_nonneg fun p hp => ?_
  have h := (Nat.prime_of_mem_primesLE (mem_erase.mp (mem_filter.mp hp).1).2).one_lt
  exact div_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast h.le))

lemma interval_diff {Y K : ℕ} (hy : 1 < Y) (hlog : 8 ≤ log Y) (hk : Y ≤ 2*K+1)
    (a d e : ℕ) {N T : ℕ} (ht : T ≤ N) :
  let f := (fun i : ℕ => if (2*i+1).Prime then (1:ℝ) else 0)
  let V := (fun t : ℕ => ∏ p ∈ ((Nat.primesLE Y).erase 2).filter (· ∣ t), (p : ℝ)/((p : ℝ)-1))
  let u := fun i => f (i+d)*f (i+a+d) - f (i+d)*f (i+a+e)
  |(∑ i ∈ Ioc K N, u i) - ∑ i ∈ Ioc K T, u i| ≤
    (16 * ((N-T : ℕ) : ℝ) / (log Y)^2) *
      (V (2*Nat.dist d (a+d)) + V (2*Nat.dist d (a+e))) + 2*(Y : ℝ)^48 := by
  intro f V u
  have hv (t : ℕ) : 0 ≤ V t := product_nonneg Y t
  have hb (t : ℕ) :
      |(∑ i ∈ Ioc K N, f (i+d)*f (i+(a+t))) - ∑ i ∈ Ioc K T, f (i+d)*f (i+(a+t))| ≤
        (16 * V (2*Nat.dist d (a+t)) / (log Y)^2) * ((N-T : ℕ) : ℝ) + (Y : ℝ)^48 := by
    refine trimmed (fun i => f (i+d)*f (i+(a+t)))
      (div_nonneg (mul_nonneg (by norm_num) (hv _)) (sq_nonneg _)) (by positivity) ?_ ht
    intro A R ha
    exact (pair_interval hy hlog (by omega : Y ≤ 2*A+1) R d (a+t)).trans_eq (by unfold V; ring)
  unfold u
  simp only [Nat.add_assoc, sum_sub_distrib]
  rw [sub_sub_sub_comm]
  exact (abs_sub _ _).trans ((add_le_add (hb d) (hb e)).trans_eq (by ring))


lemma average_diff {Y K H : ℕ} (hy : 1 < Y) (hlog : 8 ≤ log Y) (hk : Y ≤ 2*K+1)
    (hh : 0 < H) (a : ℕ) {N T : ℕ} (ht : T ≤ N) :
  let f := (fun i : ℕ => if (2*i+1).Prime then (1:ℝ) else 0)
  let V := (fun t : ℕ => ∏ p ∈ ((Nat.primesLE Y).erase 2).filter (· ∣ t), (p : ℝ)/((p : ℝ)-1))
  let C := fun a N : ℕ =>
    (∑ d ∈ Icc 1 H, ∑ e ∈ Icc 1 H, ∑ i ∈ Ioc K N,
      (f (i+d)*f (i+a+d) - f (i+d)*f (i+a+e))) / (H : ℝ)^2
  let W := fun a : ℕ =>
    (∑ d ∈ Icc 1 H, ∑ e ∈ Icc 1 H,
      (V (2*Nat.dist d (a+d)) + V (2*Nat.dist d (a+e)))) / (H : ℝ)^2
  |C a N - C a T| ≤ (16 * ((N-T : ℕ) : ℝ) / (log Y)^2) * W a + 2*(Y : ℝ)^48 := by
  intro f V C W
  unfold C
  rw [← sub_div, abs_div, abs_of_nonneg (sq_nonneg (H : ℝ))]
  simp_rw [← sum_sub_distrib]
  have hb := sum_le_sum (s := Icc 1 H) fun d _ =>
    sum_le_sum (s := Icc 1 H) fun e _ => interval_diff hy hlog hk a d e ht
  refine (div_le_div_of_nonneg_right
    ((abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _).trans hb))
    (sq_nonneg _)).trans_eq ?_
  unfold W V
  simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
  field_simp


lemma average_is_centered (f : ℕ → ℝ) {H : ℕ} (hh : 0 < H) (K a N : ℕ) :
  let C := fun a N : ℕ =>
    (∑ d ∈ Icc 1 H, ∑ e ∈ Icc 1 H, ∑ i ∈ Ioc K N,
      (f (i+d)*f (i+a+d) - f (i+d)*f (i+a+e))) / (H : ℝ)^2
  let A := fun i : ℕ => (∑ d ∈ Icc 1 H, f (i+d)) / (H : ℝ)
  let R := fun i d : ℕ => f (i+d)-A i
  C a N =
    ∑ i ∈ Ioc K N, (∑ d ∈ Icc 1 H, R i d * R (i+a) d) / (H : ℝ) := by
  intro C A R
  have hcard : ((Icc 1 H).card : ℝ) = H := by simp
  unfold C
  have h (i : ℕ) :
      (∑ d ∈ Icc 1 H, ∑ e ∈ Icc 1 H,
        (f (i+d)*f (i+a+d) - f (i+d)*f (i+a+e))) / (H : ℝ)^2 =
      (∑ d ∈ Icc 1 H, R i d * R (i+a) d) / (H : ℝ) := by
    have ha := center_identity f hh i (i+a)
    change _ = (∑ d ∈ Icc 1 H, R i d * R (i+a) d) / (H : ℝ) + A i * A (i+a) at ha
    rw [eq_sub_iff_add_eq.mpr ha.symm]
    simp_rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hcard, ← mul_sum, ← sum_mul]
    unfold A
    field_simp
  rw [sum_congr rfl (fun i _ => (h i).symm), ← sum_div]
  apply congrArg (· / (H : ℝ)^2)
  rw [sum_comm (s := Ioc K N)]
  exact sum_congr rfl fun d _ => sum_comm


lemma average_of_bounds {H : ℕ} (hh : 0 < H) {M : Finset ℕ} (g : ℕ → ℕ → ℕ → ℝ)
    {P : ℝ} (hb : ∀ d ∈ Icc 1 H, ∀ e ∈ Icc 1 H, |∑ m ∈ M, g m d e| ≤ P) :
    |∑ m ∈ M, (∑ d ∈ Icc 1 H, ∑ e ∈ Icc 1 H, g m d e) / (H : ℝ)^2| ≤ P := by
  rw [← sum_div, sum_comm (s := M), sum_congr rfl
    (fun d _ => sum_comm (s := M) (t := Icc 1 H) (f := fun m e => g m d e))]
  rw [abs_div, abs_of_nonneg (sq_nonneg (H : ℝ)), div_le_iff₀ (by positivity)]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (fun d hd => (abs_sum_le_sum_abs _ _).trans (sum_le_sum (hb d hd)))).trans_eq ?_
  simp only [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
  ring


lemma grid_spectral {X H Z : ℕ} (hx : 4 ≤ X) (hh : H ≤ X.sqrt) (hH : 0 < H) (hz : 0 < Z)
    {ε C : ℝ} (heps : 0 < ε) (hC : 0 < C) (hcut : (H : ℝ) ≤ ε * Z)
    (f : ℕ → ℝ) (b : ℕ → ℕ) (keep : ℕ → Prop) [DecidablePred keep]
    (hb : ∀ m, 0 < m → b m ≤ m)
    (w : ℂ → ℝ) (hw : ∀ z : ℂ, 0 ≤ w z)
    (hw1 : ∀ z : ℂ, ‖z-1‖ * (Z : ℝ) ≤ 1 → 1 ≤ w z)
    (hF : ∀ ω : ℂ, IsPrimitiveRoot ω (10*X) → ∀ a c d U : ℕ, d ≤ X.sqrt → c ≤ U →
      X.sqrt ≤ U → U ≤ 4*X →
      (∑ r ∈ range (10*X),
        ‖∑ i ∈ Ioc a c, (f (i+d) : ℂ) * (ω^r)^i‖^2 * w (ω^r)) ≤
        ((10*X : ℕ) : ℝ) * (C * (U : ℝ) / (log X)^2))
    (hG : ∀ a c : ℕ, c ≤ X.sqrt → ∀ z : ℂ, ‖z‖ = 1 → 1 < ‖z-1‖ * (Z : ℝ) →
      ‖∑ m ∈ (Ioc a c).filter keep, z^(b m)‖ ≤ ε * (c : ℝ) * w z)
    (K : ℕ) :
    let F := fun a N : ℕ =>
    (∑ d ∈ Icc 1 H, ∑ e ∈ Icc 1 H, ∑ i ∈ Ioc K N,
      (f (i+d)*f (i+a+d) - f (i+d)*f (i+a+e))) / (H : ℝ)^2
    ∀ a c : ℕ, 1 ≤ a → c ≤ 2*a →
      |∑ m ∈ (Ioc a (min c X.sqrt)).filter keep, F (b m) ((X/a-1)/2-H)| ≤
       12 * ε * C * X / (log X)^2 := by
  intro F a c ha hc
  let g := fun m d e : ℕ => ∑ i ∈ Ioc K ((X/a-1)/2-H),
    (f (i+d)*f (i+b m+d) - f (i+d)*f (i+b m+e))
  refine average_of_bounds hH (M := (Ioc a (min c X.sqrt)).filter keep) g ?_
  intro d hd e he
  exact rectangle hx hh hz heps hC hcut f b keep hb w hw hw1 hF hG ha
    (min_le_right c _) ((min_le_left _ _).trans hc) (mem_Icc.mp hd).2 (mem_Icc.mp he).2 K


lemma chain_bound (f g : ℕ → ℝ) {C : ℝ} (n : ℕ)
    (h : ∀ i < n, |f (i+1) - f i| ≤ C + (g (i+1)-g i)) :
    |f n - f 0| ≤ (n : ℝ)*C + (g n - g 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hs := ih fun i hi => h i (by omega)
    have ha := abs_sub_le (f (n+1)) (f n) (f 0)
    push_cast
    linarith [h n (by omega)]

lemma dyadic_grid (f g : ℕ → ℝ) {C : ℝ} (n : ℕ) {J : ℕ} (hJ : 1 ≤ J)
    (h : ∀ a c : ℕ, 1 ≤ a → a ≤ c → c ≤ 2*a → J*(c-a) ≤ a+J →
      |f c - f a| ≤ C + (g c-g a)) :
    |f (2^n) - f 1| ≤ (n : ℝ)*((J : ℝ)*C) + (g (2^n)-g 1) := by
  suffices he : ∀ i < n, |f (2^(i+1)) - f (2^i)| ≤ (J : ℝ)*C + (g (2^(i+1))-g (2^i)) by
    simpa using (chain_bound (fun i => f (2^i)) (fun i => g (2^i)) n he)
  intro i _
  let B := 2^i
  let a (r : ℕ) := B + B*r/J
  have hb : 1 ≤ B := by unfold B; exact one_le_pow₀ (by decide : (1:ℕ) ≤ 2)
  have ha0 : a 0 = B := by simp [a]
  have haJ : a J = 2^(i+1) := by
    unfold a B
    rw [Nat.mul_div_cancel _ hJ, pow_succ]
    omega
  have hstep (r : ℕ) (hr : r < J) :
      |f (a (r+1)) - f (a r)| ≤ C + (g (a (r+1)) - g (a r)) := by
    have h1 : B ≤ a r := Nat.le_add_right _ _
    have h2 : a r ≤ a (r+1) :=
      Nat.add_le_add_left (Nat.div_le_div_right (Nat.mul_le_mul_left _ (by omega))) _
    have h3 : B*(r+1)/J ≤ B := by
      have : B*(r+1)/J ≤ B*J/J := Nat.div_le_div_right (Nat.mul_le_mul_left B (show r+1 ≤ J by omega))
      rwa [Nat.mul_div_cancel _ hJ] at this
    refine h _ _ (hb.trans h1) h2 (by unfold a at *; omega) ?_
    rw [Nat.mul_sub, show a (r+1) = B+B*(r+1)/J from rfl, show a r = B+B*r/J from rfl,
      Nat.mul_add J B, Nat.mul_add J B, Nat.mul_succ, Nat.add_sub_add_left, Nat.sub_le_iff_le_add]
    have hu := Nat.mul_div_le (B*(r+1)) J
    have hl := Nat.mod_add_div (B*r) J
    have hm := Nat.mod_lt (B*r) hJ
    rw [Nat.mul_succ] at hu
    apply hu.trans
    conv_lhs => rw [← hl]
    have hnon := Nat.zero_le (B*r/J)
    omega
  have ht := chain_bound (fun r => f (a r)) (fun r => g (a r)) J hstep
  simpa only [ha0,haJ] using ht


lemma prefix_gap (f : ℕ → ℝ) (keep : ℕ → Prop) [DecidablePred keep]
    {a c R : ℕ} (ha : 1 ≤ a) (hac : a ≤ c) :
    (∑ m ∈ (Ioc 1 (min c R)).filter keep, f m) -
      (∑ m ∈ (Ioc 1 (min a R)).filter keep, f m) =
    ∑ m ∈ (Ioc a (min c R)).filter keep, f m := by
  by_cases har : a ≤ R
  · rw [min_eq_left har, sum_filter, sum_filter, sum_filter,
      ← sum_Ioc_consecutive _ ha (le_min hac har), add_sub_cancel_left]
  · have h : R ≤ a := by omega
    rw [min_eq_right h, min_eq_right (h.trans hac), sub_self,
      Ioc_eq_empty_of_le h, filter_empty, sum_empty]

lemma split_grid (f g : ℕ → ℝ) (keep : ℕ → Prop) [DecidablePred keep]
    {n R J : ℕ} (hr : R ≤ 2^n) (hJ : 1 ≤ J) {C : ℝ}
    (h : ∀ a c : ℕ, 1 ≤ a → a ≤ c → c ≤ 2*a → J*(c-a) ≤ a+J →
      |∑ m ∈ (Ioc a (min c R)).filter keep, f m| ≤ C +
        ∑ m ∈ (Ioc a (min c R)).filter keep, g m) :
    |∑ m ∈ (Ioc 1 R).filter keep, f m| ≤ (n : ℝ)*((J : ℝ)*C) +
        ∑ m ∈ (Ioc 1 R).filter keep, g m := by
  let S := fun (u : ℕ → ℝ) (t : ℕ) => ∑ m ∈ (Ioc 1 (min t R)).filter keep, u m
  have hs (a c : ℕ) (ha : 1 ≤ a) (hac : a ≤ c) (hc : c ≤ 2*a) (hlt : J*(c-a) ≤ a+J) :
      |S f c - S f a| ≤ C + (S g c - S g a) := by
    unfold S
    rw [prefix_gap f keep ha hac, prefix_gap g keep ha hac]
    exact h a c ha hac hc hlt
  have he := dyadic_grid (S f) (S g) n hJ hs
  simpa only [S,min_eq_right hr,Ioc_eq_empty_of_le (min_le_left 1 R),filter_empty,sum_empty,
    sub_zero] using he


lemma cut_control {a m X J : ℕ} (ha : 1 ≤ a) (ham : a ≤ m) (hm : m ≤ X.sqrt)
    (hJ : 1 ≤ J) (hJa : J ≤ a) (hstep : J*(m-a) ≤ a+J) (H : ℕ) :
    (X/m-1)/2-H ≤ (X/a-1)/2-H ∧
    ((((X/a-1)/2-H) - ((X/m-1)/2-H) : ℕ) : ℝ) ≤
      3 * (X : ℝ) / (J : ℝ) / (m : ℝ) := by
  have hpos : 0 < m := ha.trans ham
  have hd : X/m ≤ X/a := Nat.div_le_div_left ham ha
  refine ⟨by omega, ?_⟩
  have hp : J*m ≤ X := (Nat.mul_le_mul ((hJa.trans ham).trans hm) hm).trans (Nat.sqrt_le _)
  have hu : (J*m)*(X/a) ≤ J*X + 2*X := by
    calc
      _ = J*(a*(X/a)) + J*(m-a)*(X/a) := by
        rw [mul_assoc J (m-a), ← mul_add, ← add_mul, Nat.add_sub_of_le ham]
        ring
      _ ≤ J*X + 2*a*(X/a) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_div_le _ _))
          (Nat.mul_le_mul_right _ (by omega))
      _ ≤ _ := by
        rw [mul_assoc 2 a]
        exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)) _
  have hl : J*X ≤ J*m*(X/m) + X := by
    calc
      _ ≤ J*(m*(X/m) + m) := Nat.mul_le_mul_left _ (by
        have := Nat.mod_add_div X m
        have := Nat.mod_lt X hpos
        omega)
      _ ≤ _ := by rw [mul_add, ← mul_assoc]; exact Nat.add_le_add_left hp _
  have he : J*m*(((X/a-1)/2-H)-((X/m-1)/2-H)) ≤ 3*X := by
    refine (Nat.mul_le_mul_left (J*m)
      (show ((X/a-1)/2-H)-((X/m-1)/2-H) ≤ X/a-X/m by omega)).trans ?_
    rw [Nat.mul_sub]
    omega
  rw [le_div_iff₀ (by positivity), le_div_iff₀ (by positivity)]
  have hle : (J : ℝ) * m * ((((X/a-1)/2-H)-((X/m-1)/2-H) : ℕ) : ℝ) ≤ 3 * (X : ℝ) := by
    exact_mod_cast he
  exact le_trans (le_of_eq (by ring)) hle


lemma with_error {S : Finset ℕ} (f g E : ℕ → ℝ) {C : ℝ}
    (h : |∑ m ∈ S, g m| ≤ C) (he : ∀ m ∈ S, |g m - f m| ≤ E m) :
    |∑ m ∈ S, f m| ≤ C + ∑ m ∈ S, E m := by
  have he' : |(∑ m ∈ S, g m) - ∑ m ∈ S, f m| ≤ ∑ m ∈ S, E m := by
    rw [← sum_sub_distrib]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum he)
  have ha := abs_sub_le (∑ m ∈ S, f m) (∑ m ∈ S, g m) 0
  rw [sub_zero, sub_zero, abs_sub_comm] at ha
  linarith

lemma full_grid {n X H J : ℕ} (hr : X.sqrt ≤ 2^n) (hJ : 1 ≤ J)
    (keep : ℕ → Prop) [DecidablePred keep] (hkeep : ∀ m, keep m → 2*J ≤ m)
    (F : ℕ → ℕ → ℝ) (W : ℕ → ℝ) (hw : ∀ m, 0 ≤ W m)
    {B c A : ℝ} (hc : 0 ≤ c)
    (hdiff : ∀ m N T, T ≤ N → |F m N - F m T| ≤ c * ((N-T : ℕ) : ℝ) * W m + A)
    (hspec : ∀ a r : ℕ, 1 ≤ a → r ≤ 2*a →
      |∑ m ∈ (Ioc a (min r X.sqrt)).filter keep, F m ((X/a-1)/2-H)| ≤ B) :
    let M := (Ioc 1 X.sqrt).filter keep
    |∑ m ∈ M, F m ((X/m-1)/2-H)| ≤
      (n : ℝ) * ((J : ℝ)*B) + ((3*c*X / J) * (∑ m ∈ M, W m / m) + M.card * A) := by
  intro M
  let f := fun m => F m ((X/m-1)/2-H)
  let E := fun m : ℕ => 3*c*X / J * (W m / m) + A
  have he : ∑ m ∈ M, E m = (3*c*X / J) * (∑ m ∈ M, W m / m) + M.card * A := by
    unfold E
    rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  rw [← he]
  refine split_grid f E keep hr hJ ?_
  intro a r ha _ hra hstep
  refine with_error f (fun m => F m ((X/a-1)/2-H)) E (hspec a r ha hra) ?_
  intro m hm
  obtain ⟨hm1,hm2⟩ := mem_filter.mp hm
  obtain ⟨hma,hmr⟩ := mem_Ioc.mp hm1
  obtain ⟨hmr',hmx⟩ := le_min_iff.mp hmr
  have hjm := hkeep m hm2
  obtain ⟨hcut,herror⟩ := cut_control ha hma.le hmx hJ (by omega)
    ((Nat.mul_le_mul_left J (Nat.sub_le_sub_right hmr' a)).trans hstep) H
  refine (hdiff m _ _ hcut).trans ?_
  exact add_le_add ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left herror hc)
    (hw m)).trans_eq (by ring)) le_rfl


lemma smooth_error {S : Finset ℕ} (F : ℕ → ℕ → ℝ) (W : ℕ → ℝ)
    {X H : ℕ} (h0 : ∀ m, F m 0 = 0) (hw : ∀ m, 0 ≤ W m)
    {c A : ℝ} (hc : 0 ≤ c)
    (hdiff : ∀ m N T, T ≤ N → |F m N - F m T| ≤ c * ((N-T : ℕ) : ℝ) * W m + A) :
    |∑ m ∈ S, F m ((X/m-1)/2-H)| ≤
      c*X * (∑ m ∈ S, W m / m) + S.card * A := by
  have hm (m : ℕ) (_ : m ∈ S) :
      |F m ((X/m-1)/2-H)| ≤ c*X*(W m / m) + A := by
    have h := hdiff m ((X/m-1)/2-H) 0 (Nat.zero_le _)
    rw [h0, sub_zero, Nat.sub_zero] at h
    have h1 : (((X/m-1)/2-H : ℕ) : ℝ) ≤ (X : ℝ)/m := by
      refine le_trans ?_ Nat.cast_div_le
      exact_mod_cast (show (X/m-1)/2-H ≤ X/m by have := Nat.zero_le (X/m); omega)
    exact h.trans (add_le_add
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hc)
        (hw m)).trans_eq (by ring)) le_rfl)
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hm).trans_eq (by
    rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]))


lemma cap_sum {n X H J : ℕ} (hr : X.sqrt ≤ 2^n) (hJ : 1 ≤ J)
    (base good : ℕ → Prop) [DecidablePred base] [DecidablePred good]
    (hkeep : ∀ m, good m → 2*J ≤ m)
    (F : ℕ → ℕ → ℝ) (W : ℕ → ℝ) (hw : ∀ m, 0 ≤ W m) (h0 : ∀ m, F m 0 = 0)
    {B c A Q : ℝ} (hc : 0 ≤ c) (ha : 0 ≤ A)
    (hdiff : ∀ m N T, T ≤ N → |F m N - F m T| ≤ c * ((N-T : ℕ) : ℝ) * W m + A)
    (hspec : ∀ a r : ℕ, 1 ≤ a → r ≤ 2*a →
      |∑ m ∈ (Ioc a (min r X.sqrt)).filter (fun m => base m ∧ good m),
        F m ((X/a-1)/2-H)| ≤ B)
    (hfull : (∑ m ∈ (Ioc 1 X.sqrt).filter base, W m / m) ≤ Q)
    (hsmooth : (∑ m ∈ (Ioc 1 X.sqrt).filter (fun m => base m ∧ ¬good m),
      W m / m) ≤ Q / (J : ℝ)) :
    |∑ m ∈ (Ioc 1 X.sqrt).filter base, F m ((X/m-1)/2-H)| ≤
      (n : ℝ) * ((J : ℝ)*B) + 4*c*X*Q / J + 2*X.sqrt*A := by
  let S := (Ioc 1 X.sqrt).filter base
  let Sg := S.filter good
  let Sb := S.filter (fun m => ¬good m)
  have hmass : (∑ m ∈ Sg, W m / m) ≤ Q :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset good S)
      (fun m _ _ => div_nonneg (hw m) (Nat.cast_nonneg m))).trans hfull
  have ht : (∑ m ∈ Sb, W m / m) ≤ Q / (J : ℝ) := by
    unfold Sb S
    rw [filter_filter]
    exact hsmooth
  have ht1 := full_grid (H := H) hr hJ (fun m => base m ∧ good m)
    (fun m h => hkeep m h.2) F W hw hc hdiff hspec
  have ht2 := smooth_error (S := Sb) (X := X) (H := H) F W h0 hw hc hdiff
  have hS : S.card ≤ X.sqrt := (card_filter_le _ _).trans (by simp)
  have hsub : (Sg.card : ℝ) ≤ X.sqrt := by exact_mod_cast (card_filter_le S good).trans hS
  have hsub' : (Sb.card : ℝ) ≤ X.sqrt := by
    exact_mod_cast (card_filter_le S (fun m => ¬good m)).trans hS
  change |∑ m ∈ S, F m ((X/m-1)/2-H)| ≤ _
  rw [← sum_filter_add_sum_filter_not S good]
  have hg : Sg = (Ioc 1 X.sqrt).filter (fun m => base m ∧ good m) := by
    unfold Sg S
    rw [filter_filter]
  dsimp only at ht1
  rw [← hg] at ht1
  refine (abs_add_le _ _).trans ((add_le_add ht1 ht2).trans ?_)
  have hp := mul_le_mul_of_nonneg_left hmass (show 0 ≤ 3*c*X/J by positivity)
  have hq := mul_le_mul_of_nonneg_left ht (show 0 ≤ c*X by positivity)
  have hem := mul_le_mul_of_nonneg_right hsub ha
  have hen := mul_le_mul_of_nonneg_right hsub' ha
  simp only [div_eq_mul_inv] at hp hq ⊢
  linarith only [hp,hq,hem,hen]


lemma decimal_sieve {n : ℕ} (hn : 2048 ≤ n) :
    let X : ℕ := 10^n
    let Y : ℕ := 10^(n/256)
    let K := (X.sqrt-1)/2
    4 ≤ X ∧ X.sqrt ≤ 2^(4*n) ∧ (n : ℝ) ≤ log X ∧
    1 < Y ∧ 8 ≤ log Y ∧ log X ≤ 512*log Y ∧ Y ≤ 2*K+1 ∧
    (X.sqrt : ℝ)*(Y : ℝ)^48 ≤ (8 : ℝ)^n := by
  intro X Y K
  have hx : 4 ≤ X := by
    exact le_trans (by decide : 4 ≤ 10^1) (Nat.pow_le_pow_right (by decide) (by omega))
  have hu : X ≤ 2^(4*n) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have h10 : 1 ≤ log 10 := by
    rw [← Real.exp_le_exp, Real.exp_log (by norm_num)]
    linarith [Real.exp_one_lt_d9]
  have hl : log X = n * log 10 := by unfold X; rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]
  have hy : 1 < Y := one_lt_pow₀ (by decide : (1:ℕ)<10) (by omega : n/256 ≠ 0)
  have hm : log Y = ((n/256 : ℕ) : ℝ) * log 10 := by
    unfold Y; rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]
  have h0 : 0 < log 10 := by linarith
  have hpp : (Y^48)^4 ≤ X := by
    unfold X Y
    rw [← pow_mul, ← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    omega
  have hsq : Y^2 ≤ X.sqrt := by
    apply Nat.le_sqrt'.mpr
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right (by omega : 0 < Y) (by decide : 2*2 ≤ 48*4)).trans
      (by rw [pow_mul]; exact hpp)
  have hsmall : Y < X.sqrt :=
    (show Y < Y^2 by rw [sq]; exact (lt_mul_of_one_lt_right (by omega : 0 < Y) hy)).trans_le hsq
  have h4 : X.sqrt ≤ 4^n := by
    have h := (Nat.sqrt_le X).trans (Nat.pow_le_pow_left (by decide : 10 ≤ 16) n)
    rw [show (16 : ℕ) = 4*4 by decide, mul_pow] at h
    by_contra! h'
    exact h.not_gt (Nat.mul_self_lt_mul_self h')
  have h2 : Y^48 ≤ 2^n := by
    rw [← Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0), pow_right_comm (2 : ℕ)]
    exact hpp.trans (Nat.pow_le_pow_left (by decide : 10 ≤ (2:ℕ)^4) n)
  refine ⟨hx,(Nat.sqrt_le_self _).trans hu,?_,hy,?_,?_,by unfold K; omega,?_⟩
  · rw [hl]
    exact le_mul_of_one_le_right (by positivity) h10
  · rw [hm]
    have h8 : (8 : ℝ) ≤ ((n/256 : ℕ) : ℝ) := by exact_mod_cast (by omega : 8 ≤ n/256)
    exact h8.trans (le_mul_of_one_le_right (by positivity) h10)
  · rw [hl, hm, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : n ≤ 512*(n/256))) h0.le
  · exact_mod_cast (show X.sqrt * Y^48 ≤ 8^n by
      rw [show (8 : ℕ) = 4*2 by decide, mul_pow]
      exact Nat.mul_le_mul h4 h2)


lemma scale_errors {X L l n J C D δ ε E F : ℝ}
    (hx : 0 ≤ X) (hl : 0 < L) (hl' : 0 < l) (hlog : L ≤ 512*l)
    (hn : n ≤ L) (hJ : 0 < J) (hc : 0 < C) (hd : 0 < D)
    (hd' : 0 < δ) (hδ : 192*J*δ*C ≤ ε)
    (hj : 256*512^2*D ≤ ε*J) (ht : E*F ≤ ε/8 * (X/L)) :
    4*n*(J*(12*δ*C*X/L^2)) + 4*(16/l^2)*X*(D*L)/J + 2*E*(2*F) ≤ ε*(X/L) := by
  have ha : 4*n*(J*(12*δ*C*X/L^2)) ≤ ε/4*(X/L) := by
    calc
      _ ≤ 4*L*(J*(12*δ*C*X/L^2)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn (by norm_num)) (by positivity)
      _ = (192*J*δ*C)/4 * (X/L) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hδ]) (by positivity)
  have hb : 4*(16/l^2)*X*(D*L)/J ≤ ε/4*(X/L) := by
    have hh : (1:ℝ)/l^2 ≤ 512^2/L^2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← mul_pow]
      exact pow_le_pow_left₀ hl.le hlog _
    calc
      _ = 64*X*D*L/J*(1/l^2) := by ring
      _ ≤ 64*X*D*L/J*(512^2/L^2) :=
        mul_le_mul_of_nonneg_left hh (by positivity)
      _ = (256*512^2*D/J)/4*(X/L) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right ((div_le_iff₀ hJ).mpr hj) (by norm_num)) (by positivity)
  linarith only [ha,hb,ht]


lemma power_cut {J k : ℕ} (hj : 1 ≤ J) (hk : 4*J ≤ k) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, 2*J ≤ (10 : ℕ)^(n/J) ∧
      ((10^(n/(k+4)) : ℕ) : ℝ) ≤ δ * ((10^(n/(2*J)) : ℕ) : ℝ) := by
  have ht : Tendsto (fun n : ℕ => (10 : ℕ)^n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  obtain ⟨A,ha⟩ := ((ht.eventually (eventually_ge_atTop (2*J))).and
    ((tendsto_natCast_atTop_atTop.comp ht).eventually
      (eventually_ge_atTop (1/δ)))).exists
  filter_upwards [eventually_ge_atTop (A*(4*J))] with n hn
  have hu : A ≤ n/(4*J) := (Nat.le_div_iff_mul_le (by omega : 0 < 4*J)).mpr hn
  have hJ : n/(4*J) ≤ n/J := Nat.div_le_div_left (by omega) hj
  have hk' : n/(k+4) ≤ n/(4*J) := Nat.div_le_div_left (by omega) (by omega)
  have hm : n/(k+4) + A ≤ n/(2*J) := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < 2*J)).mpr
    calc
      _ ≤ (n/(4*J)+n/(4*J))*(2*J) := Nat.mul_le_mul_right _ (Nat.add_le_add hk' hu)
      _ = n/(4*J)*(4*J) := by ring
      _ ≤ _ := Nat.div_mul_le_self _ _
  refine ⟨ha.1.trans (Nat.pow_le_pow_right (by decide) (hu.trans hJ)), ?_⟩
  have he : 1 ≤ (↑((10 : ℕ)^A) : ℝ)*δ := (div_le_iff₀ hd).mp ha.2
  calc
    _ ≤ (↑((10 : ℕ)^(n/(k+4))) : ℝ) * ((↑((10 : ℕ)^A) : ℝ)*δ) :=
      le_mul_of_one_le_right (by positivity) he
    _ = δ * ↑((10 : ℕ)^(n/(k+4)+A)) := by rw [pow_add, Nat.cast_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by
      exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < (10:ℕ)) hm) hd.le


lemma all_smooth (X : ℕ) (base : ℕ → Prop) [DecidablePred base] :
    (Ioc 1 X.sqrt).filter (fun m => base m ∧ ¬∃ p ∈ m.primeFactors, X < p) =
      (Ioc 1 X.sqrt).filter base := by
  ext m
  simp only [mem_filter,mem_Ioc]
  refine ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,?_⟩⟩
  rintro ⟨p,hp,hlt⟩
  have hd := Nat.le_of_dvd (by omega : 0 < m) (Nat.dvd_of_mem_primeFactors hp)
  have hx := Nat.sqrt_le_self X
  omega


set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → H3 → OMA.R_oeis_a330900_R1_H1_R1_H1_R1.H1 := by
  intro h₁ h₂ h₃
  unfold H1 at h₁
  unfold H2 at h₂
  unfold H3 at h₃
  dsimp only at h₁ h₂ h₃
  obtain ⟨D,hD,hsmooth⟩ := h₃
  unfold OMA.R_oeis_a330900_R1_H1_R1_H1_R1.H1
  intro f B ε he
  obtain ⟨J,hJ0⟩ := exists_nat_gt (256*512^2*D/ε)
  have hJ : 1 ≤ J := by
    have h : (0 : ℝ) < J := lt_trans (by positivity) hJ0
    exact_mod_cast h
  have hbudget : 256*512^2*D ≤ ε*(J:ℝ) := by
    rw [mul_comm ε]
    exact (div_le_iff₀ he).mp hJ0.le
  obtain ⟨C,hC,hprime⟩ := h₁ J hJ
  let δ := ε / (192*(J:ℝ)*C)
  have hδ : 0 < δ := by unfold δ; positivity
  have hbudget' : 192*(J:ℝ)*δ*C ≤ ε := by unfold δ; apply le_of_eq; field_simp
  filter_upwards [eventually_ge_atTop (4*J)] with k hk
  filter_upwards [eventually_ge_atTop 2048, power_cut hJ hk hδ, hprime, h₂ J hJ δ hδ,
      hsmooth J hJ k, hsmooth 1 le_rfl k,
      decimal_errors (C := 0) (show 0 < ε/8 by positivity)] with
      n hn hcut hF hG hsmall hfull hdec
  intro X H A R M
  let Y : ℕ := 10^(n/256)
  let U : ℕ := 10^(n/J)
  let Z : ℕ := 10^(n/(2*J))
  let K := (X.sqrt-1)/2
  let b := fun m => B m/2
  let base := fun m => Odd m ∧ Even (B m)
  let good := fun m : ℕ => ∃ p ∈ m.primeFactors, U < p
  let V := (fun t : ℕ => ∏ p ∈ ((Nat.primesLE Y).erase 2).filter (· ∣ t), (p : ℝ)/((p : ℝ)-1))
  let F := fun a N : ℕ =>
    (∑ d ∈ Icc 1 H, ∑ e ∈ Icc 1 H, ∑ i ∈ Ioc K N,
      (f (i+d)*f (i+a+d) - f (i+d)*f (i+a+e))) / (H : ℝ)^2
  let W := fun a : ℕ =>
    (∑ d ∈ Icc 1 H, ∑ e ∈ Icc 1 H,
      (V (2*Nat.dist d (a+d)) + V (2*Nat.dist d (a+e)))) / (H : ℝ)^2
  let w := fun z : ℂ => (insert 1 (Icc 1 X)).sup' (insert_nonempty _ _)
      (fun a => if ‖z^a-1‖ * (Z : ℝ) ≤ 1 then (Real.sqrt (Real.sqrt a))⁻¹ else (log X)⁻¹)
  obtain ⟨hx,hr,hnL,hy,hl,hL,hk',ht⟩ := decimal_sieve hn
  have hxL : 0 < log X := logX_pos hx
  have hyL : 0 < log Y := by change 8 ≤ log Y at hl; linarith
  obtain ⟨hH,hh,_⟩ := width_bounds n k
  have hb (m : ℕ) (hm : 0 < m) : b m ≤ m :=
    (Nat.div_le_self _ _).trans (prime_sum_bound hm)
  have hgood (m : ℕ) (h : good m) : 2*J ≤ m := by
    obtain ⟨p,hp,hp'⟩ := h
    exact (hcut.1.trans hp'.le).trans (Nat.le_of_dvd
      (Nat.pos_of_ne_zero ((Nat.mem_primeFactors.mp hp).2.2)) (Nat.dvd_of_mem_primeFactors hp))
  have hV (t : ℕ) : 0 ≤ V t := product_nonneg Y t
  have hW (m : ℕ) : 0 ≤ W (b m) :=
    div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      add_nonneg (hV _) (hV _)) (sq_nonneg _)
  have h0 (m : ℕ) : F (b m) 0 = 0 := by simp [F]
  have hdiff (m N T : ℕ) (h : T ≤ N) :
      |F (b m) N - F (b m) T| ≤ 16 / (log Y)^2 * ((N-T : ℕ) : ℝ) * W (b m) + 2*(Y : ℝ)^48 := by
    rw [div_mul_eq_mul_div]
    exact average_diff hy hl hk' hH (b m) h


  have hw : ∀ z : ℂ, 0 ≤ w z := (major_weight X Z (by omega)).1
  have hw1 : ∀ z : ℂ, ‖z-1‖*(Z : ℝ) ≤ 1 → 1 ≤ w z := (major_weight X Z (by omega)).2
  have hG' : ∀ a c : ℕ, c ≤ X.sqrt → ∀ z : ℂ, ‖z‖ = 1 → 1 < ‖z-1‖ * (Z : ℝ) →
      ‖∑ m ∈ (Ioc a c).filter (fun m => base m ∧ good m), z^(b m)‖ ≤
        δ * (c : ℝ) * w z := by
    simpa only [base,good,and_assoc] using hG
  have hspec := grid_spectral (Z := Z) (X := X) (H := H) hx hh hH (by unfold Z; positivity)
    hδ hC hcut.2 f b (fun m => base m ∧ good m) hb w hw hw1 hF hG' K
  have hm1 : (∑ m ∈ (Ioc 1 X.sqrt).filter base, W (b m) / m) ≤ D * log X := by
    rw [← all_smooth X base]
    simpa only [base,Nat.div_one,Nat.cast_one,div_one,and_assoc] using hfull
  have hm2 : (∑ m ∈ (Ioc 1 X.sqrt).filter (fun m => base m ∧ ¬good m),
      W (b m) / m) ≤ D * log X / (J : ℝ) := by
    simpa only [base,good,and_assoc] using hsmall
  have hf := cap_sum (H := H) hr hJ base good hgood (fun m => F (b m))
    (fun m => W (b m)) hW h0 (by positivity : 0 ≤ 16 / (log Y)^2)
    (by positivity : 0 ≤ 2*(Y : ℝ)^48) hdiff hspec hm1 hm2
  have hrem : (X.sqrt : ℝ) * (Y : ℝ)^48 ≤ ε/8 * ((X : ℝ)/log X) := ht.trans hdec.2.1
  have hbnd := scale_errors (X := (X : ℝ)) (by positivity) hxL hyL hL hnL
    (by positivity : 0 < (J:ℝ)) hC hD hδ hbudget' hbudget hrem
  rw [Nat.cast_mul, Nat.cast_ofNat] at hf
  have hM : M = (Ioc 1 X.sqrt).filter base := by
    unfold M base
    ext m
    simp only [mem_filter, mem_Icc, mem_Ioc]
    exact and_congr (by omega) Iff.rfl
  rw [hM]
  refine le_trans (le_of_eq ?_) (hf.trans hbnd)
  apply congrArg (abs : ℝ → ℝ)
  exact sum_congr rfl fun m _ => (average_is_centered f hH K (b m) ((X/m-1)/2-H)).symm

end OMA.R_oeis_a330900_R1_H1_R1_H1_R1_H1_R1

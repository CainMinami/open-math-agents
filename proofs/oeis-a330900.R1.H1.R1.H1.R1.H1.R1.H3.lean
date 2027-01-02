import OMAReductions.R_oeis_a330900_R1_H1_R1_H1_R1_H1_R1

-- Credit: @al5ar8
/-!
# Harmonic average of the local factors for A330900

Proof by @al5ar8. Original sequence by Amiram Eldar (https://oeis.org/A330900),
counting Joseph L. Pe's A066038. The Lean statement is by Sudharsan Rajendiran.
The target is the third estimate from @al5ar8's reduction #425405. For the
larger counting problem see Luca and Moodley, Archivum Mathematicum 56
(2020), https://doi.org/10.5817/AM2020-1-49, and Ding and Lü,
https://doi.org/10.1007/s11139-020-00370-y. The shifted-prime perspective
also appears in the earlier observation by @perturbedmuffin. We use
the parent quadratic sieve and its elementary von Mangoldt estimate.

Write B(m) for the sum of the distinct prime divisors of m and V_Z(h) for
the product of p/(p-1) over odd p ≤ Z dividing h. This proof does not
require distribution estimates for prime pairs.

* An elementary Euler product bound gives harmonic mass O(1+log Y)
  on every finite set of positive Y-smooth numbers. Inserting prime
  divisors in increasing order shows that V_Z(h) is at most 1 plus
  1200 times the sum of (1+log p)/p over the prime divisors used.
  For h positive the primes above a cutoff D contribute at most
  3 log h / D to that sum.
* Let T=2^a and 0 ≤ b ≤ 4T². For primes q in (T,2T] we prove
  sum V_Z(q+b) = O(T/(a+1)), uniformly in b and Z. Take D=2^floor(a/64).
  For p ≤ D, the condition p | q+b singles out one progression.
  An application of the finite moment sieve, with that residue as the
  sole allowed class at p and zero forbidden at other primes, bounds
  its cost by O(T/(p(a+1))). The error D^48 is absorbed uniformly.
  The remaining numerical series sum (1+log p)/p² converges.
* If the largest prime q of m lies in the block, remove its entire
  power and write m=q^e r. Now B(m)=q+B(r) and B(r) ≤ 4T².
  Enlarging to all 2T-smooth r and all powers costs O(a+1) for
  the r reciprocals and at most 2/q for the powers. The previous
  estimate leaves O(1) per block in the sum of V_Z(B(m))/m. This
  settles the first offset because even B(m) gives precisely B(m).
* For the other offset fix d and vary e. For odd p ≤ H the divisibility
  test on 2 dist(d,B(m)/2+e) selects one class modulo p. At most 2H/p
  indices lie in it. The same bound allows all indices at p=2.
  The positive shifts are at most 4X², and log X ≤ H eventually for
  each fixed k. At most one e gives shift zero, and its full product is
  at most 600(1+log Z). Thus the translated average is O(1).

There are at most 4 floor(n/j) blocks for the smooth set in H3. The
translated estimate uses its unweighted harmonic mass. Both bounds
are O(log X/j) with an absolute constant, including all multiplicities.
-/
namespace HarmonicA330900
open Finset Filter Real
open OMA.R_oeis_a330900_R1_H1_R1_H1_R1_H1_R1
open scoped ArithmeticFunction

lemma harmonic_product {Y : ℕ} (hy : 1 ≤ Y) {S : Finset ℕ}
    (hs : S ⊆ Y.primesLE) :
    (∏ p ∈ S, (1 + (p : ℝ)⁻¹)) ≤ 300*(1+log Y) := by
  let g (p : ℕ) := (p : ℝ)⁻¹
  let P := S
  have primes (p : ℕ) (hp : p ∈ P) := Nat.prime_of_mem_primesLE (hs hp)
  have nonneg (p : ℕ) (_ : p ∈ P) : 0 ≤ g p := by unfold g; positivity
  let mass (Q : Finset ℕ) := ∏ p ∈ Q, g p
  have mass_nonneg {Q : Finset ℕ} (_h : Q ⊆ P) : 0 ≤ mass Q :=
    prod_nonneg fun p hp => nonneg p (_h hp)
  let mods (Z : ℕ) := P.powerset.filter (fun Q => ∏ p ∈ Q, p ≤ Z)
  let G (Z : ℕ) := ∑ Q ∈ mods Z, mass Q
  have member {Z : ℕ} {Q : Finset ℕ} (h : Q ∈ mods Z) :
      Q ⊆ P ∧ ∏ p ∈ Q, p ≤ Z :=
    ⟨mem_powerset.mp (mem_filter.mp h).1,(mem_filter.mp h).2⟩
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


  let Z := 10^16 * Y^2
  have hZ : 1 < Z := by
    have h := Nat.mul_le_mul_left (10^16) (one_le_pow₀ (show 1 ≤ Y from hy) (n := 2))
    unfold Z
    omega
  have hlog : log Z = 16*log 10 + 2*log Y := by
    unfold Z
    rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    simp only [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]
  have hQ : P ⊆ range (Y+1) := fun p hp =>
    mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_mem_primesLE (hs hp)))
  have hcharge : ∑ p ∈ P, cost p ≤ ∑ n ∈ range (Y+1), Λ n / (n : ℝ) := by
    refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg hQ fun n _ _ =>
      div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity))
    intro p hp
    have hpos : (1:ℝ) ≤ p := by exact_mod_cast (primes p hp).pos
    rw [ArithmeticFunction.vonMangoldt_apply_prime (primes p hp), div_eq_inv_mul]
    unfold cost
    exact mul_le_mul_of_nonneg_right
      (div_le_self (nonneg p hp) (le_add_of_nonneg_right (nonneg p hp))) (log_nonneg hpos)
  have h10 : 1 ≤ log 10 := by
    rw [← Real.exp_le_exp, Real.exp_log (by norm_num)]
    linarith [Real.exp_one_lt_d9]
  have hcost : 2*(∑ p ∈ P, cost p) ≤ log Z := by
    rw [hlog]
    linarith [(abs_le.mp (mangoldt_estimate hy)).2]
  have hsmall : G Z ≤ 1 + log Z := by
    let d (Q : Finset ℕ) := ∏ p ∈ Q, p
    have hf (Q) (h : Q ∈ mods Z) : (d Q).primeFactors = Q :=
      Nat.primeFactors_prod fun p hp => primes p ((member h).1 hp)
    have hi : Set.InjOn d (↑(mods Z) : Set (Finset ℕ)) := by
      intro Q hQ R hR he
      exact (hf Q hQ).symm.trans ((congrArg Nat.primeFactors he).trans (hf R hR))
    have hsub : (mods Z).image d ⊆ Icc 1 Z := by
      intro n hn
      obtain ⟨Q,hQ,rfl⟩ := mem_image.mp hn
      exact mem_Icc.mpr ⟨prod_pos fun p hp => (primes p ((member hQ).1 hp)).pos, (member hQ).2⟩
    calc
      _ = ∑ m ∈ (mods Z).image d, (m : ℝ)⁻¹ := by
        rw [sum_image hi]
        unfold G mass g d
        simp only [Nat.cast_prod, prod_inv_distrib]
      _ ≤ ∑ m ∈ Icc 1 Z, (m : ℝ)⁻¹ :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = (harmonic Z : ℝ) := by simp [harmonic_eq_sum_Icc]
      _ ≤ _ := harmonic_le_one_add_log Z
  refine (total_le hZ hcost).trans ?_
  have hl := log_nonneg (show (1 : ℝ) ≤ Y by exact_mod_cast hy)
  have hu := log_le_sub_one_of_pos (show (0:ℝ) < 10 by norm_num)
  linarith


lemma telescoping_prod {Y : ℕ} (hy : 1 ≤ Y) :
    ∏ n ∈ Icc 2 Y, (n : ℝ)^2 / (((n : ℝ)-1)*(n+1)) = 2*(Y:ℝ)/(Y+1) := by
  induction Y, hy using Nat.le_induction with
  | base => norm_num
  | succ n h ih =>
    rw [prod_Icc_succ_top (by omega), ih, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    have hn : (0 : ℝ) < n := by exact_mod_cast h
    field_simp

lemma mertens_upper {Y : ℕ} (hy : 1 ≤ Y) {S : Finset ℕ} (hs : S ⊆ Y.primesLE) :
    (∏ p ∈ S, (p : ℝ)/((p:ℝ)-1)) ≤ 600*(1+log Y) := by
  let v (p : ℕ) := (p : ℝ)^2/(((p : ℝ)-1)*(p+1))
  have hsub : S ⊆ Icc 2 Y := by
    intro p hp
    obtain ⟨hp1,hp2⟩ := Nat.mem_primesLE.mp (hs hp)
    exact mem_Icc.mpr ⟨hp2.two_le,hp1⟩
  have hv (p : ℕ) (hp : p ∈ Icc 2 Y) : 1 ≤ v p := by
    have hpR : (2:ℝ) ≤ p := by exact_mod_cast (mem_Icc.mp hp).1
    have h : 0 < (p:ℝ)-1 := by linarith
    unfold v
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hprod : ∏ p ∈ S, v p ≤ 2 := by
    refine (prod_le_prod_of_subset_of_one_le hsub
      (fun p hp => zero_le_one.trans (hv p (hsub hp))) (fun p hp _ => hv p hp)).trans ?_
    unfold v
    rw [telescoping_prod hy, div_le_iff₀ (by positivity)]
    linarith
  calc
    _ = (∏ p ∈ S, v p) * ∏ p ∈ S, (1 + (p : ℝ)⁻¹) := by
      rw [← prod_mul_distrib]
      refine prod_congr rfl fun p hp => ?_
      have hpR : (1:ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primesLE (hs hp)).one_lt
      have h : 0 < (p:ℝ)-1 := by linarith
      have h' : 0 < (p:ℝ) := by linarith
      unfold v
      field_simp
    _ ≤ 2*(300*(1+log Y)) := mul_le_mul hprod (harmonic_product hy hs)
      (prod_nonneg fun _ _ => by positivity) (by norm_num)
    _ = _ := by ring


lemma reciprocal_product (Y : ℕ) :
    log Y ≤ ∏ p ∈ Y.primesLE, (p : ℝ)/((p : ℝ)-1) := by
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
  have he (p : ℕ) (hp : p ∈ Nat.primesLE Y) : (1 - f p)⁻¹ = (p:ℝ)/((p:ℝ)-1) := by
    have hpr : 0 < (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).pos
    change (1 - (p : ℝ)⁻¹)⁻¹ = _
    rw [show 1 - (p : ℝ)⁻¹ = (p-1 : ℝ) / p by field_simp, inv_div]
  change (∏ p ∈ Nat.primesLE Y, (1 - f p)⁻¹) = _
  exact prod_congr rfl he

lemma smooth_mass {Y : ℕ} (hy : 1 ≤ Y) {S : Finset ℕ}
    (hs : ∀ m ∈ S, m ∈ (Y+1).smoothNumbers) :
    (∑ m ∈ S, (m : ℝ)⁻¹) ≤ 600*(1+log Y) := by
  let f : ℕ →* ℝ := {
    toFun := fun n => (n : ℝ)⁻¹
    map_one' := by simp
    map_mul' := by intro a b; simp [mul_comm] }
  have hf {p : ℕ} (hp : p.Prime) : ‖f p‖ < 1 := by
    change ‖(p : ℝ)⁻¹‖ < 1
    rw [Real.norm_of_nonneg (by positivity)]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  have hh := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
    (f := f) hf (Y+1)).2
  change (∑ m ∈ S, f m) ≤ _
  rw [← sum_subtype_of_mem (fun m => f m) hs]
  refine (sum_le_hasSum _ (fun m _ => show 0 ≤ ((m.val : ℕ) : ℝ)⁻¹ by positivity) hh).trans ?_
  have he (p : ℕ) (hp : p ∈ Nat.primesLE Y) : (1 - f p)⁻¹ = (p:ℝ)/((p:ℝ)-1) := by
    have hpr : 0 < (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).pos
    change (1 - (p : ℝ)⁻¹)⁻¹ = _
    rw [show 1 - (p : ℝ)⁻¹ = (p-1 : ℝ) / p by field_simp, inv_div]
  change (∏ p ∈ Y.primesLE, (1 - f p)⁻¹) ≤ _
  rw [prod_congr rfl he]
  exact mertens_upper hy (Subset.refl _)


lemma factor_sum {S : Finset ℕ} (hp : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, (p : ℝ)/((p:ℝ)-1)) ≤
    1 + 1200 * ∑ p ∈ S, (1+log p)/(p:ℝ) := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert p S hmax ih =>
    have hn : p ∉ S := fun h => (hmax p h).false
    have hq := hp p (mem_insert_self p S)
    have hs (r : ℕ) (hr : r ∈ S) := hp r (mem_insert_of_mem hr)
    have h2 : (2:ℝ) ≤ p := by exact_mod_cast hq.two_le
    have h1 : (0:ℝ) < p-1 := by linarith
    have h0 : (0:ℝ) < p := by linarith
    have hl : 0 ≤ log p := log_nonneg (by linarith)
    have hv := mertens_upper hq.pos (show S ⊆ p.primesLE from
      fun r hr => Nat.mem_primesLE.mpr ⟨(hmax r hr).le,hs r hr⟩)
    have hu : 600*(1+log p)/((p:ℝ)-1) ≤ 1200*((1+log p)/(p:ℝ)) := by
      rw [← mul_div_assoc, div_le_div_iff₀ h1 h0]
      nlinarith [mul_nonneg (show 0 ≤ (p:ℝ)-2 by linarith) hl]
    rw [prod_insert hn, sum_insert hn]
    let M := ∏ q ∈ S, (q:ℝ)/((q:ℝ)-1)
    have hE : (p:ℝ)/((p:ℝ)-1)*M = M + M/((p:ℝ)-1) := by field_simp; ring
    rw [hE]
    exact (add_le_add (ih hs) ((div_le_div_of_nonneg_right hv h1.le).trans hu)).trans_eq (by ring)


/- Upper sieve for primes in a prescribed class. The modulus d is prime at most
Y, or 1 for the count without a congruence condition. -/
set_option maxHeartbeats 2600000 in
lemma residue_sieve {Y d N : ℕ} (hy : 1 < Y) (hl : 8 ≤ log Y)
    (hd : d = 1 ∨ d ∈ Y.primesLE) (b : ℕ)
    {T : Finset ℕ} (ht : T ⊆ range N)
    (htp : ∀ n ∈ T, Y < n ∧ n.Prime ∧ d ∣ n+b) :
    (T.card : ℝ) ≤ 4*N/(d*log Y) + (Y:ℝ)^48 := by
  let P := Y.primesLE
  let g := fun p : ℕ => if p=d then (p:ℝ)-1 else ((p:ℝ)-1)⁻¹
  let u := fun p n : ℕ =>
    if p=d then (if (n+b)%p=0 then (p:ℝ)-1 else -1)
    else (if n%p=0 then (-1:ℝ) else ((p:ℝ)-1)⁻¹)
  have hY : 0 < log Y := by linarith
  have hpd : 0 < d := hd.elim (by rintro rfl; exact Nat.one_pos)
    (fun h => (Nat.prime_of_mem_primesLE h).pos)
  have hp2 (p : ℕ) (hp : p ∈ P) : (2:ℝ) ≤ p := by
    exact_mod_cast (Nat.prime_of_mem_primesLE hp).two_le
  have hp1 (p : ℕ) (hp : p ∈ P) : 0 < (p:ℝ)-1 := by linarith [hp2 p hp]
  have hgn (p : ℕ) (hp : p ∈ P) : 0 ≤ g p := by
    have := hp1 p hp
    unfold g
    split <;> positivity
  have hper (p : ℕ) (_ : p ∈ P) (n : ℕ) : u p (n%p) = u p n := by
    unfold u
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have hbound (p : ℕ) (hp : p ∈ P) (n : ℕ) : |u p n| ≤ p := by
    have h := hp2 p hp
    have h' := hp1 p hp
    have hi : ((p:ℝ)-1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    unfold u
    split <;> split
    · rw [abs_of_pos h']; linarith
    · rw [abs_neg,abs_one]; linarith
    · rw [abs_neg,abs_one]; linarith
    · rw [abs_of_pos (by positivity)]; linarith
  have hsum (p : ℕ) (hp : p ∈ P) (A : ℕ) (x y : ℝ) :
      (∑ n ∈ range p, if (n+A)%p=0 then x else y) = x + ((p:ℝ)-1)*y := by
    have hp0 := (Nat.prime_of_mem_primesLE hp).pos
    let w := fun n : ℕ => if n%p=0 then x else y
    have hs := sum_slide hp0 w (by intro n; simp [w]) A
    refine hs.trans ?_
    have he (n : ℕ) (hn : n ∈ range p) : w n =
        (if n=0 then x-y else 0)+y := by
      unfold w
      rw [Nat.mod_eq_of_lt (mem_range.mp hn)]
      split <;> ring
    rw [sum_congr rfl he,sum_add_distrib,sum_ite_eq' _ 0,if_pos (mem_range.mpr hp0),
      sum_const,card_range,nsmul_eq_mul]
    ring


  have hmean (p : ℕ) (hp : p ∈ P) : ∑ n ∈ range p, u p n = 0 := by
    have := hp1 p hp
    by_cases h : p=d
    · simp only [u,if_pos h]
      rw [hsum p hp]
      ring
    · simp only [u,if_neg h]
      have he := hsum p hp 0 (-1) ((p:ℝ)-1)⁻¹
      simp only [Nat.add_zero] at he
      rw [he, mul_inv_cancel₀ this.ne', neg_add_cancel]
  have hsq (p : ℕ) (hp : p ∈ P) :
      (∑ n ∈ range p, (u p n)^2) = (p:ℝ)*g p := by
    have := hp1 p hp
    by_cases h : p=d
    · simp only [u,g,if_pos h,ite_pow]
      rw [hsum p hp]
      ring
    · simp only [u,g,if_neg h,ite_pow]
      have he := hsum p hp 0 ((-1)^2) (((p:ℝ)-1)⁻¹^2)
      simp only [Nat.add_zero] at he
      rw [he]
      field_simp
      ring
  have hc (p : ℕ) (hp : p ∈ P) : g p / (1+g p) * log p ≤
      Λ p / (p:ℝ) + (if p=d then log Y else 0) := by
    have hpp := Nat.prime_of_mem_primesLE hp
    have h0 : 0 < (p:ℝ) := by exact_mod_cast hpp.pos
    have h1 := hp1 p hp
    have h2 : 0 ≤ log p := log_nonneg (by exact_mod_cast hpp.pos)
    rw [ArithmeticFunction.vonMangoldt_apply_prime hpp]
    by_cases h : p=d
    · rw [if_pos h]
      have hle : g p / (1+g p) ≤ 1 := by
        rw [div_le_iff₀ (by linarith [hgn p hp] : 0 < 1+g p)]
        linarith
      have hy' : log p ≤ log Y :=
        log_le_log h0 (by exact_mod_cast Nat.le_of_mem_primesLE hp)
      exact (mul_le_of_le_one_left h2 hle).trans
        (hy'.trans (le_add_of_nonneg_left (by positivity)))
    · simp only [g,if_neg h,add_zero]
      have he : 1+((p:ℝ)-1)⁻¹ = (p:ℝ)/(p-1) := by field_simp; ring
      rw [he]
      exact le_of_eq (by field_simp)
  have hP : P ⊆ range (Y+1) := fun p hp =>
    mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_mem_primesLE hp))
  have hcost : 2*(∑ p ∈ P, g p / (1+g p) * log p) ≤ log ((Y^8 : ℕ) : ℝ) := by
    have he := sum_le_sum hc
    rw [sum_add_distrib, sum_ite_eq' P d] at he
    have hm : ∑ p ∈ P, Λ p / (p:ℝ) ≤ ∑ m ∈ range (Y+1), Λ m / (m:ℝ) :=
      sum_le_sum_of_subset_of_nonneg hP
        fun _ _ _ => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)
    have hh := (abs_le.mp (mangoldt_estimate (by omega : 0 < Y))).2
    rw [Nat.cast_pow,Real.log_pow]
    norm_num
    split at he <;> linarith


  have hv : (d:ℝ)*log Y ≤ 2 * ∏ p ∈ P, (1+g p) := by
    have he (p : ℕ) (hp : p ∈ P) :
        1 + g p = (if p=d then (p:ℝ)-1 else 1) * ((p:ℝ)/((p:ℝ)-1)) := by
      have h := hp1 p hp
      unfold g
      split <;> field_simp <;> ring
    rw [prod_congr rfl he, prod_mul_distrib, prod_ite_eq' P d, ← mul_assoc]
    have hd' : (d:ℝ) ≤ 2 * (if d ∈ P then (d:ℝ)-1 else 1) := by
      rcases hd with h | h
      · have h1 : d ∉ P := by simp [P, h, Nat.mem_primesLE, Nat.not_prime_one]
        rw [if_neg h1,h]; norm_num
      · rw [if_pos h]
        linarith [hp2 _ h]
    exact mul_le_mul hd' (reciprocal_product Y) hY.le (by linarith [Nat.cast_nonneg (α := ℝ) d])
  have hgood (n : ℕ) (hn : n ∈ T) (p : ℕ) (hp : p ∈ P) : u p n = g p := by
    obtain ⟨hnY,hnp,hdn⟩ := htp n hn
    have hlp := Nat.le_of_mem_primesLE hp
    by_cases h : p=d
    · subst p
      simp [u,g,Nat.mod_eq_zero_of_dvd hdn]
    · have hn0 : n%p ≠ 0 := by
        intro h0
        have := (Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primesLE hp) hnp).mp
          (Nat.dvd_of_mod_eq_zero h0)
        omega
      simp [u,g,h,hn0]
  have hu := moment_sieve (P := P) g u (fun _ hp => Nat.prime_of_mem_primesLE hp)
    hgn hper hbound hmean hsq (one_lt_pow₀ hy (by decide : 8 ≠ 0)) hcost
    (by norm_num : (0:ℝ) ≤ 2) (by positivity : 0 < (d:ℝ)*log Y) hv ht hgood
  rw [Nat.cast_pow, ← pow_mul, show (2:ℝ)*2=4 by norm_num] at hu
  exact hu


lemma block_scale (a : ℕ) :
    let T : ℕ := 2^a
    let Y : ℕ := 2^(a/64)
    1 ≤ Y ∧ Y ≤ T ∧ Y^50 ≤ T ∧
    a+1 ≤ 64*Y ∧ log T ≤ a ∧
    (1024 ≤ a → 1 < Y ∧ 8 ≤ log Y ∧ (a:ℝ)+1 ≤ 256*log Y) := by
  intro T Y
  have hp : 1 ≤ Y := one_le_pow₀ (by decide : (1:ℕ) ≤ 2)
  have h1 : a/64+1 ≤ Y := Nat.lt_two_pow_self
  have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  refine ⟨hp,Nat.pow_le_pow_right (by decide) (Nat.div_le_self _ _),?_,by omega,?_,?_⟩
  · unfold Y T
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · unfold T
    rw [Nat.cast_pow,Real.log_pow,Nat.cast_ofNat]
    exact mul_le_of_le_one_right (by positivity) (by linarith)
  · intro ha
    refine ⟨by omega,?_⟩
    have h3 : (1:ℝ)/2 ≤ log 2 := by linarith [Real.log_two_gt_d9]
    have h4 : (16:ℝ) ≤ ((a/64 : ℕ) : ℝ) := by exact_mod_cast (by omega : 16 ≤ a/64)
    have h5 : (a:ℝ)+1 ≤ 128*((a/64 : ℕ) : ℝ) := by exact_mod_cast (by omega : a+1 ≤ 128*(a/64))
    unfold Y
    rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left h3 (show 0 ≤ ((a/64 : ℕ):ℝ) by positivity)]


lemma progression_bound {a d : ℕ}
    (hd : d = 1 ∨ d ∈ (2^(a/64) : ℕ).primesLE) (b : ℕ) {S : Finset ℕ}
    (hs : S ⊆ Ioc (2^a) (2*(2^a)))
    (hp : ∀ n ∈ S, n.Prime ∧ d ∣ n+b) :
    (S.card : ℝ) ≤ 1000000000*((2^a : ℕ) : ℝ) / (d*((a:ℝ)+1)) := by
  let T := (2:ℕ)^a
  let Y := (2:ℕ)^(a/64)
  obtain ⟨h1,h2,h3,h4,_,h5⟩ := block_scale a
  have ht : 1 ≤ T := h1.trans h2
  have hpd : 0 < d := hd.elim (by rintro rfl; exact Nat.one_pos)
    (fun h => (Nat.prime_of_mem_primesLE h).pos)
  have hdy : d ≤ Y := hd.elim (by rintro rfl; exact h1) Nat.le_of_mem_primesLE
  rw [le_div_iff₀ (by positivity)]
  by_cases ha : 1024 ≤ a
  · obtain ⟨hy,hl,hr⟩ := h5 ha
    have hs' : S ⊆ range (2*T+1) := fun i hi =>
      mem_range.mpr (Nat.lt_succ_of_le (mem_Ioc.mp (hs hi)).2)
    have hu := residue_sieve hy hl hd b hs' (fun n hn =>
      ⟨h2.trans_lt (mem_Ioc.mp (hs hn)).1, hp n hn⟩)
    have he : (Y:ℝ)^48 * (d*((a:ℝ)+1)) ≤ 64*(T:ℝ) := by
      exact_mod_cast (show Y^48 * (d*(a+1)) ≤ 64*T by
        calc
          _ ≤ Y^48*(Y*(64*Y)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hdy h4)
          _ = 64*Y^50 := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ h3)
    have hlt : 0 < log Y := by change 8 ≤ log Y at hl; linarith
    have hmain : (4 * ((2*T+1:ℕ) : ℝ)/(d*log Y)) * (d*((a:ℝ)+1)) ≤
        3072*(T:ℝ) := by
      have hn : ((2*T+1:ℕ) : ℝ) ≤ 3*(T:ℝ) := by exact_mod_cast (by omega : 2*T+1 ≤ 3*T)
      have hle := mul_le_mul hn hr (by positivity) (by positivity)
      field_simp
      linarith
    change _ ≤ 1000000000*(T:ℝ)
    refine (mul_le_mul_of_nonneg_right hu (show 0 ≤ (d:ℝ)*(a+1:ℝ) by positivity)).trans ?_
    rw [add_mul]
    change 4 * ((2*T+1:ℕ) : ℝ)/(d*log Y) * (d*((a:ℝ)+1)) +
      (Y:ℝ)^48 * (d*((a:ℝ)+1)) ≤ _
    linarith [Nat.cast_nonneg (α := ℝ) T]
  · have hc : S.card ≤ T := (card_le_card hs).trans (by rw [Nat.card_Ioc]; change 2*T-T ≤ T; omega)
    have hY : Y ≤ 2^16 := Nat.pow_le_pow_right (by decide) (by omega)
    have hh : d*(a+1) ≤ 1000000000 :=
      (Nat.mul_le_mul (hdy.trans hY) (show a+1 ≤ 1024 by omega)).trans (by decide)
    exact_mod_cast (show S.card*(d*(a+1)) ≤ 1000000000*T by
      rw [mul_comm 1000000000]
      exact Nat.mul_le_mul hc hh)


lemma log_weight_nonneg (p : ℕ) : 0 ≤ (1+log p)/(p:ℝ) := by
  by_cases h : p=0
  · simp [h]
  have h' := log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast Nat.pos_of_ne_zero h)
  positivity

lemma log_weight_sum : ∃ K : ℝ, 0 ≤ K ∧ ∀ S : Finset ℕ,
    (∑ p ∈ S, (1+log p)/(p:ℝ)/p) ≤ K := by
  let F (n : ℕ) := 3 * (1/((n:ℝ)^(3/2:ℝ)))
  have hf (n : ℕ) : 0 ≤ F n := by unfold F; positivity
  have hs : Summable F :=
    (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1:ℝ)<3/2)).mul_left 3
  refine ⟨∑' n : ℕ, F n, tsum_nonneg hf, fun S =>
    (sum_le_sum ?_).trans (hs.sum_le_tsum S fun n _ => hf n)⟩
  intro n _
  by_cases hn : n = 0
  · rw [hn,Nat.cast_zero,div_zero]
    exact hf 0
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have h2 := Real.log_le_rpow_div (show 0 ≤ (n:ℝ) by positivity) (by norm_num : (0:ℝ)<1/2)
  have h3 := Real.one_le_rpow h1 (by norm_num : (0:ℝ)≤1/2)
  have he : (n:ℝ)^2 = (n:ℝ)^(3/2:ℝ)*(n:ℝ)^(1/2:ℝ) := by
    rw [← Real.rpow_add (by positivity), show (3/2:ℝ)+1/2 = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  unfold F
  rw [div_div, ← sq, he]
  field_simp
  linarith


lemma local_factor_bound (Z : ℕ) {h Y : ℕ} (hh : 0 < h) (hy : 1 ≤ Y) :
    (∏ p ∈ ((Nat.primesLE Z).erase 2).filter (· ∣ h), (p:ℝ)/((p:ℝ)-1)) ≤
      1 + 1200 * ((3/(Y:ℝ))*log h +
        ∑ p ∈ Y.primesLE, if p ∣ h then (1+log p)/(p:ℝ) else 0) := by
  let S := ((Nat.primesLE Z).erase 2).filter (· ∣ h)
  have hp (p : ℕ) (hp : p ∈ S) := Nat.prime_of_mem_primesLE (mem_erase.mp (mem_filter.mp hp).1).2
  have hs : S ⊆ h.primeFactors := fun p h' => Nat.mem_primeFactors.mpr
    ⟨hp p h', (mem_filter.mp h').2,hh.ne'⟩
  have hl : (∑ p ∈ S, log (p : ℝ)) ≤ log h := by
    have hd : (∏ p ∈ S,p) ∣ h := (prod_dvd_prod_of_subset S h.primeFactors (fun i : ℕ => i) hs).trans
      (Nat.prod_primeFactors_dvd h)
    have h0 : 0 < ∏ p ∈ S,p := prod_pos fun p h' => (hp p h').pos
    rw [← Real.log_prod (fun p h' => by exact_mod_cast (hp p h').ne_zero), ← Nat.cast_prod]
    exact log_le_log (by positivity) (by exact_mod_cast Nat.le_of_dvd hh hd)
  let u (p : ℕ) := (1+log p)/(p:ℝ)
  have hlarge : ∑ p ∈ S.filter (fun p => Y < p), u p ≤ (3/(Y:ℝ))*log h := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (3:ℝ)/Y))
    rw [mul_sum]
    have hn (p : ℕ) (hp' : p ∈ S) : 0 ≤ (3:ℝ)/Y*log p := by
      have h' := log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast (hp p hp').pos)
      positivity
    refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg
      (filter_subset _ S) fun p h' _ => hn p h')
    intro p h'
    obtain ⟨hp',hY⟩ := mem_filter.mp h'
    have h1 : (1:ℝ)/2 ≤ log p := le_trans (by linarith [Real.log_two_gt_d9] :
      (1:ℝ)/2 ≤ log 2) (log_le_log (by norm_num) (by exact_mod_cast (hp p hp').two_le))
    unfold u
    rw [div_mul_eq_mul_div]
    exact div_le_div₀ (by linarith) (by linarith) (by positivity) (by exact_mod_cast hY.le)
  have hsmall : ∑ p ∈ S.filter (fun p => ¬Y < p), u p ≤
      ∑ p ∈ Y.primesLE, if p ∣ h then (1+log p)/(p:ℝ) else 0 := by
    rw [← sum_filter]
    refine sum_le_sum_of_subset_of_nonneg ?_ fun p _ _ => log_weight_nonneg p
    intro p h'
    obtain ⟨hp',hY⟩ := mem_filter.mp h'
    exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨le_of_not_gt hY,hp p hp'⟩, (mem_filter.mp hp').2⟩
  refine (factor_sum hp).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by norm_num)))
  rw [← sum_filter_add_sum_filter_not S (fun p => Y < p)]
  exact add_le_add hlarge hsmall


lemma dyadic_prime_weight :
    ∃ C : ℝ, 0 < C ∧ ∀ (Z a b : ℕ), b ≤ (2*(2^a))^2 →
    let T := (2:ℕ)^a
    let V := fun h : ℕ => ∏ p ∈ ((Nat.primesLE Z).erase 2).filter (· ∣ h), (p:ℝ)/((p:ℝ)-1)
    (∑ q ∈ (Ioc T (2*T)).filter Nat.Prime, V (q+b)) ≤ C*(T:ℝ)/((a:ℝ)+1) := by
  obtain ⟨K,hK,hks⟩ := log_weight_sum
  refine ⟨1000000000*(1+1200*(768+K)), by positivity, ?_⟩
  intro Z a b hb T V
  let Y := (2:ℕ)^(a/64)
  let P := (Ioc T (2*T)).filter Nat.Prime
  let W := fun p : ℕ => (1+log p)/(p:ℝ)
  let M : ℝ := 1000000000*(T:ℝ)/((a:ℝ)+1)
  have hM : 0 ≤ M := by unfold M; positivity
  obtain ⟨hy,_,_,hy1,_,_⟩ := block_scale a
  have hp : (P.card : ℝ) ≤ M := by
    have h := progression_bound (a := a) (d := 1) (Or.inl rfl) b
      (filter_subset Nat.Prime (Ioc T (2*T))) (fun n hn => ⟨(mem_filter.mp hn).2,one_dvd _⟩)
    simpa only [M,P,Nat.cast_one,one_mul] using h
  have hu (p : ℕ) (hp : p ∈ Y.primesLE) :
      (∑ q ∈ P, if p ∣ q+b then W p else 0) ≤ M * (W p / p) := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    have h := progression_bound (a := a) (d := p) (Or.inr hp) b
      (show P.filter (fun q => p ∣ q+b) ⊆ Ioc T (2*T) from
        (filter_subset _ P).trans (filter_subset _ _))
      (fun q hq => ⟨(mem_filter.mp (mem_filter.mp hq).1).2,(mem_filter.mp hq).2⟩)
    refine (mul_le_mul_of_nonneg_right h (show 0 ≤ W p from log_weight_nonneg p)).trans_eq ?_
    unfold M T
    rw [← div_div]
    ring
  have hv : (∑ q ∈ P, ∑ p ∈ Y.primesLE, if p ∣ q+b then W p else 0) ≤ M*K := by
    rw [sum_comm]
    refine (sum_le_sum hu).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (hks _) hM


  have hT : 1 ≤ T := one_le_pow₀ (by decide : (1:ℕ) ≤ 2)
  have htail (q : ℕ) (hq : q ∈ P) : 3/(Y:ℝ)*log (q+b : ℕ) ≤ 768 := by
    obtain ⟨hl,hr⟩ := mem_Ioc.mp (mem_filter.mp hq).1
    have hu1 : q+b ≤ 2^(4+2*a) := by
      rw [pow_add, mul_comm 2 a, pow_mul]
      change q+b ≤ 16*T^2
      change b ≤ (2*T)^2 at hb
      nlinarith
    have hu2 := log_le_log (by exact_mod_cast (show 0 < q+b by omega) : 0 < ((q+b:ℕ):ℝ))
      (show ((q+b:ℕ):ℝ) ≤ ((2^(4+2*a):ℕ):ℝ) by exact_mod_cast hu1)
    rw [Nat.cast_pow,Real.log_pow,Nat.cast_ofNat] at hu2
    have he : log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    have hu3 := hu2.trans (mul_le_of_le_one_right (by positivity) he)
    push_cast at hu3
    have hY : (a:ℝ)+1 ≤ 64*(Y:ℝ) := by exact_mod_cast hy1
    rw [Nat.cast_add, div_mul_eq_mul_div, div_le_iff₀ (by exact_mod_cast hy : 0 < (Y:ℝ))]
    linarith
  have hq (q : ℕ) (hq : q ∈ P) :
      V (q+b) ≤ (1 + 1200*768) +
        1200*(∑ p ∈ Y.primesLE, if p ∣ q+b then W p else 0) := by
    have hq0 := (mem_filter.mp hq).2.pos
    have h := local_factor_bound Z (by omega : 0 < q+b) hy
    have hh := htail q hq
    change _ ≤ 1 + 1200 * ((3/(Y:ℝ))*log (q+b:ℕ) +
      ∑ p ∈ Y.primesLE, if p ∣ q+b then W p else 0) at h
    unfold V
    linarith only [h,hh]
  refine (sum_le_sum hq).trans ?_
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
  exact (add_le_add (mul_le_mul_of_nonneg_right hp (by norm_num : (0:ℝ) ≤ 1+1200*768))
    (mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 1200))).trans_eq (by unfold M; ring)


lemma positive_cover {A B : Type} (S : Finset A) (T : Finset B) (F : A → ℝ) (G : B → ℝ)
    (r : B → A) (h : ∀ x ∈ S, ∃ y ∈ T, r y = x ∧ F x = G y)
    (hg : ∀ y ∈ T, 0 ≤ G y) :
    (∑ x ∈ S, F x) ≤ ∑ y ∈ T, G y := by
  classical
  by_cases hT : T.Nonempty
  · have hmap (x : A) : ∃ y : B, x ∈ S → y ∈ T ∧ r y=x ∧ F x = G y := by
      by_cases hx : x ∈ S
      · obtain ⟨y,hy,he,hf⟩ := h x hx
        exact ⟨y,fun _ => ⟨hy,he,hf⟩⟩
      · exact ⟨hT.choose, fun hm => False.elim (hx hm)⟩
    choose t ht using hmap
    have hi : Set.InjOn t (↑S : Set A) := by
      intro x hx y hy he
      exact (ht x hx).2.1.symm.trans ((congrArg r he).trans (ht y hy).2.1)
    have hs : S.image t ⊆ T := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact (ht x hx).1
    rw [sum_congr rfl (fun x hx => (ht x hx).2.2), ← sum_image hi]
    exact sum_le_sum_of_subset_of_nonneg hs fun _ hy _ => hg _ hy
  · have hs : S = ∅ := eq_empty_of_forall_notMem fun x hx =>
      hT (by obtain ⟨y,hy,_⟩ := h x hx; exact ⟨y,hy⟩)
    rw [hs,sum_empty]
    exact sum_nonneg hg

lemma geometric_weight {q : ℕ} (hq : 2 ≤ q) (N : ℕ) :
    (∑ e ∈ range N, ((q^(e+1) : ℕ) : ℝ)⁻¹) ≤ 2/(q:ℝ) := by
  have hqR : (2:ℝ) ≤ q := by exact_mod_cast hq
  have h0 : (0:ℝ) < q := by linarith
  have hs (n : ℕ) : (∑ e ∈ range n, ((q^(e+1) : ℕ) : ℝ)⁻¹) ≤ 2/(q:ℝ) := by
    induction n with
    | zero => rw [sum_range_zero]; positivity
    | succ n ih =>
      rw [sum_range_succ']
      have he (i : ℕ) : ((q^(i+1+1) : ℕ) : ℝ)⁻¹ =
          ((q^(i+1) : ℕ) : ℝ)⁻¹ * (q:ℝ)⁻¹ := by
        rw [pow_succ, Nat.cast_mul, mul_inv]
      rw [sum_congr rfl (fun i _ => he i), ← sum_mul]
      rw [Nat.zero_add, pow_one]
      refine le_trans (add_le_add (mul_le_mul_of_nonneg_right ih (by positivity : 0 ≤ (q:ℝ)⁻¹))
        (le_refl _)) ?_
      field_simp
      linarith
  exact hs N


lemma cofactor_size {N r : ℕ} (h : ∀ p ∈ r.primeFactors, p ≤ N) :
    (∑ p ∈ r.primeFactors, p) ≤ N^2 := by
  have hs : r.primeFactors ⊆ Icc 1 N :=
    fun p hp => mem_Icc.mpr ⟨Nat.pos_of_mem_primeFactors hp,h p hp⟩
  have hh : r.primeFactors.card ≤ N := (card_le_card hs).trans (by simp)
  refine (sum_le_sum h).trans ?_
  rw [sum_const,smul_eq_mul,sq]
  exact Nat.mul_le_mul_right _ hh

lemma cofactor_cover {T m X : ℕ} (hm : m ∈ Icc 2 X)
    (h : ∀ p ∈ m.primeFactors, p ≤ 2*T) (hq : ¬ ∀ p ∈ m.primeFactors, p ≤ T) :
    ∃ r ∈ (Icc 1 X).filter (fun r => ∀ p ∈ r.primeFactors, p ≤ 2*T),
      ∃ q ∈ (Ioc T (2*T)).filter Nat.Prime, ∃ e ∈ range X,
        q^(e+1)*r=m ∧ (∑ p ∈ m.primeFactors,p) = q + ∑ p ∈ r.primeFactors,p := by
  push Not at hq
  obtain ⟨q,hq,hqt⟩ := hq
  obtain ⟨h1,h2⟩ := mem_Icc.mp hm
  obtain ⟨hqp,hqd,hm0⟩ := Nat.mem_primeFactors.mp hq
  obtain ⟨k,r,hr,hkr⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm0 q hqp.ne_one
  have hr0 : r ≠ 0 := by intro hr; rw [hr,mul_zero] at hkr; exact hm0 hkr
  have hk0 : k ≠ 0 := by intro hk; rw [hk,pow_zero,one_mul] at hkr; exact hr (hkr ▸ hqd)
  obtain ⟨e,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
  have hR : r ∣ m := hkr.symm ▸ dvd_mul_left _ _
  have hp : q^(e+1) ∣ m := hkr.symm ▸ dvd_mul_right _ _
  have hs (p : ℕ) (hp : p ∈ r.primeFactors) : p ≤ 2*T := by
    obtain ⟨hpp,hpd,_⟩ := Nat.mem_primeFactors.mp hp
    exact h p (Nat.mem_primeFactors.mpr ⟨hpp,hpd.trans hR,hm0⟩)
  have hle : e < X := by
    have he := (Nat.pow_le_pow_left hqp.two_le (e+1)).trans
      ((Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hp).trans h2)
    have : e+1 < 2^(e+1) := Nat.lt_two_pow_self
    omega
  refine ⟨r,mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_ne_zero hr0,
    (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hR).trans h2⟩,hs⟩,q,
    mem_filter.mpr ⟨mem_Ioc.mpr ⟨hqt,h q hq⟩,hqp⟩,e,mem_range.mpr hle,hkr.symm,?_⟩
  have hnr : q ∉ r.primeFactors := fun h' => hr (Nat.dvd_of_mem_primeFactors h')
  rw [hkr, Nat.primeFactors_mul (pow_ne_zero _ hqp.ne_zero) hr0,
    Nat.primeFactors_prime_pow (by omega) hqp,singleton_union, sum_insert hnr]


lemma average_powers {R Q : Finset ℕ} {T X : ℕ} (ht : 1 ≤ T)
    (hq : ∀ q ∈ Q, T < q) (V : ℕ → ℕ → ℝ) (hv : ∀ r q, 0 ≤ V r q)
    {A B : ℝ} (ha : ∀ r ∈ R, (∑ q ∈ Q, V r q) ≤ A) (ha0 : 0 ≤ A)
    (hb : (∑ r ∈ R, (r:ℝ)⁻¹) ≤ B) :
    (∑ t ∈ R ×ˢ (Q ×ˢ range X),
       (t.1:ℝ)⁻¹ * (V t.1 t.2.1 * ((t.2.1^(t.2.2+1) : ℕ) : ℝ)⁻¹)) ≤
       B * (A*(2/(T:ℝ))) := by
  have he (r : ℕ) (hr : r ∈ R) :
      (∑ t ∈ Q ×ˢ range X, (r:ℝ)⁻¹ * (V r t.1 * ((t.1^(t.2+1) : ℕ) : ℝ)⁻¹)) ≤
        (r:ℝ)⁻¹ * (A*(2/(T:ℝ))) := by
    rw [← mul_sum, sum_product]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (ha r hr) (show 0 ≤ (2:ℝ)/T by positivity))
    rw [sum_mul]
    refine sum_le_sum fun q hq' => ?_
    dsimp only
    rw [← mul_sum]
    have hqt := hq q hq'
    refine mul_le_mul_of_nonneg_left ((geometric_weight (by omega : 2 ≤ q) X).trans ?_) (hv _ _)
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast hqt.le)
  rw [sum_product]
  refine (sum_le_sum he).trans ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right hb (by positivity)


lemma maximal_block :
    let B := fun m : ℕ => ∑ p ∈ m.primeFactors, p
    let V := fun Z h : ℕ => ∏ p ∈ ((Nat.primesLE Z).erase 2).filter (· ∣ h), (p:ℝ)/((p:ℝ)-1)
    ∃ C : ℝ, 0 < C ∧ ∀ (Z a X : ℕ) (S : Finset ℕ),
      (∀ m ∈ S, m ∈ Icc 2 X ∧ (∀ p ∈ m.primeFactors, p ≤ 2*2^a) ∧
        ¬ ∀ p ∈ m.primeFactors, p ≤ 2^a) →
      (∑ m ∈ S, V Z (B m) / m) ≤ C := by
  intro B V
  obtain ⟨C,hC,hprime⟩ := dyadic_prime_weight
  refine ⟨2400*C,by positivity,?_⟩
  intro Z a X S hs
  let T := (2:ℕ)^a
  let R := (Icc 1 X).filter fun r => ∀ p ∈ r.primeFactors, p ≤ 2*T
  let Q := (Ioc T (2*T)).filter Nat.Prime
  let G := fun t : ℕ × ℕ × ℕ =>
    (t.1:ℝ)⁻¹ * (V Z (t.2.1+B t.1) * ((t.2.1^(t.2.2+1) : ℕ) : ℝ)⁻¹)
  let val := fun t : ℕ × ℕ × ℕ => t.2.1^(t.2.2+1)*t.1
  have hv (h : ℕ) : 0 ≤ V Z h := product_nonneg Z h
  have hmap (m : ℕ) (hm : m ∈ S) :
      ∃ t ∈ R ×ˢ (Q ×ˢ range X), val t = m ∧ V Z (B m)/m = G t := by
    obtain ⟨hm',hT,hT'⟩ := hs m hm
    obtain ⟨r,hr,q,hq,e,he,hqr,hB⟩ := cofactor_cover (T := T) hm' hT hT'
    refine ⟨(r,q,e),mem_product.mpr ⟨hr,mem_product.mpr ⟨hq,he⟩⟩,hqr,?_⟩
    change B m = q + B r at hB
    change V Z (B m) / m =
      (r:ℝ)⁻¹ * (V Z (q+B r) * ((q^(e+1) : ℕ) : ℝ)⁻¹)
    rw [hB, ← hqr, Nat.cast_mul, div_eq_mul_inv, mul_inv]
    ring


  have hg (t : ℕ × ℕ × ℕ) (_ : t ∈ R ×ˢ (Q ×ˢ range X)) : 0 ≤ G t :=
    mul_nonneg (by positivity) (mul_nonneg (hv _) (by positivity))
  refine (positive_cover S _ (fun m => V Z (B m)/m) G val hmap hg).trans ?_
  have ht : 1 ≤ T := one_le_pow₀ (by decide : (1:ℕ) ≤ 2)
  have hQ (q : ℕ) (hq : q ∈ Q) : T < q := (mem_Ioc.mp (mem_filter.mp hq).1).1
  have hR (r : ℕ) (hr : r ∈ R) : r ∈ (2*T+1).smoothNumbers := by
    obtain ⟨h,hp⟩ := mem_filter.mp hr
    have h0 : r ≠ 0 := Nat.ne_of_gt (mem_Icc.mp h).1
    exact Nat.mem_smoothNumbers'.mpr fun p hpp hd =>
      Nat.lt_succ_of_le (hp p (Nat.mem_primeFactors.mpr ⟨hpp,hd,h0⟩))
  have hA (r : ℕ) (hr : r ∈ R) :
      ∑ q ∈ Q, V Z (q+B r) ≤ C*(T:ℝ)/((a:ℝ)+1) :=
    hprime Z a (B r) (cofactor_size (mem_filter.mp hr).2)
  have hB : (∑ r ∈ R, (r:ℝ)⁻¹) ≤ 1200*((a:ℝ)+1) := by
    refine (smooth_mass (by omega : 1 ≤ 2*T) hR).trans ?_
    have hl : log T ≤ a := (block_scale a).2.2.2.2.1
    rw [Nat.cast_mul, Real.log_mul (by norm_num) (by positivity), Nat.cast_ofNat]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2),Nat.cast_nonneg (α:=ℝ) a]
  exact (average_powers ht hQ (fun r q => V Z (q+B r)) (fun _ _ => hv _) hA
    (by positivity) hB).trans_eq (by field_simp; ring)


lemma divisor_harmonic :
    let B := fun m : ℕ => ∑ p ∈ m.primeFactors, p
    let V := fun Z h : ℕ => ∏ p ∈ ((Nat.primesLE Z).erase 2).filter (· ∣ h), (p:ℝ)/((p:ℝ)-1)
    ∃ C : ℝ, 0 < C ∧ ∀ (Z a X : ℕ) (S : Finset ℕ),
      (∀ m ∈ S, m ∈ Icc 2 X ∧ (∀ p ∈ m.primeFactors, p ≤ 2^a)) →
      (∑ m ∈ S, V Z (B m) / m) ≤ C*a := by
  intro B V
  obtain ⟨C,hc,h⟩ := maximal_block
  refine ⟨C,hc,?_⟩
  intro Z a X
  induction a with
  | zero =>
    intro S hs
    have he : S = ∅ := by
      refine eq_empty_of_forall_notMem fun m hm => ?_
      obtain ⟨hm',hsmall⟩ := hs m hm
      have h2 := (mem_Icc.mp hm').1
      obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
      have hu := hsmall q (Nat.mem_primeFactors.mpr ⟨hq,hd,by omega⟩)
      exact (not_le_of_gt hq.one_lt) (by simpa using hu)
    simp [he]
  | succ a ih =>
    intro S hs
    let smooth := fun m : ℕ => ∀ p ∈ m.primeFactors, p ≤ 2^a
    have h1 := ih (S.filter smooth) (fun m hm =>
      ⟨(hs m (mem_filter.mp hm).1).1,(mem_filter.mp hm).2⟩)
    have h2 := h Z a X (S.filter (fun m => ¬smooth m)) (by
      intro m hm
      obtain ⟨hms,hns⟩ := mem_filter.mp hm
      obtain ⟨hmx,hmax⟩ := hs m hms
      rw [pow_succ'] at hmax
      exact ⟨hmx,hmax,hns⟩)
    rw [← sum_filter_add_sum_filter_not S smooth, Nat.cast_succ,mul_add,mul_one]
    exact add_le_add h1 h2


lemma residue_card {H p : ℕ} (hp : p.Prime) (ph : p ≤ H) (b d : ℕ) :
    let S := (Icc 1 H).filter fun e => p ∣ 2 * Nat.dist d (b+e)
    (S.card:ℝ) ≤ 2*(H:ℝ)/p := by
  intro S
  rw [le_div_iff₀ (by exact_mod_cast hp.pos : (0:ℝ) < p)]
  suffices S.card * p ≤ 2*H by exact_mod_cast this
  by_cases h : p ∣ 2
  · have he := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h
    have hc : S.card ≤ H := (card_filter_le _ _).trans (by simp)
    rw [he]
    omega
  have he (e : ℕ) (he : e ∈ S) : d ≡ b+e [MOD p] := by
    have hd := (hp.dvd_mul.mp (mem_filter.mp he).2).resolve_left h
    rcases le_total d (b+e) with h'|h'
    · exact (Nat.modEq_iff_dvd' h').mpr (by
        rwa [show Nat.dist d (b+e) = b+e-d by unfold Nat.dist; omega] at hd)
    · exact ((Nat.modEq_iff_dvd' h').mpr (by
        rwa [show Nat.dist d (b+e) = d-(b+e) by unfold Nat.dist; omega] at hd)).symm
  have hi : Set.InjOn (fun e => e/p) (↑S : Set ℕ) := by
    intro e he' f hf' heq
    have hm : e % p = f % p := Nat.ModEq.add_left_cancel' b
      ((he e he').symm.trans (he f hf'))
    change e/p = f/p at heq
    exact (Nat.mod_add_div e p).symm.trans (by rw [heq,hm,Nat.mod_add_div])
  have hsub : S.image (fun e => e/p) ⊆ range (H/p+1) := by
    intro u hu
    obtain ⟨e,h',rfl⟩ := mem_image.mp hu
    exact mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right (mem_Icc.mp (mem_filter.mp h').1).2))
  have hc := card_le_card hsub
  rw [card_image_of_injOn hi,card_range] at hc
  refine (Nat.mul_le_mul_right _ hc).trans ?_
  rw [add_mul,one_mul]
  have := Nat.div_mul_le_self H p
  omega


noncomputable def localWeight (Z h : ℕ) :=
  ∏ p ∈ ((Nat.primesLE Z).erase 2).filter (· ∣ h), (p:ℝ)/((p:ℝ)-1)

lemma translate_sum :
    ∃ C : ℝ, 0 < C ∧ ∀ {X H Z : ℕ}, 1 ≤ H → H ≤ X → log X ≤ H →
      1 ≤ Z → Z ≤ X → ∀ b d : ℕ, b ≤ X^2 → d ≤ H →
      (∑ e ∈ Icc 1 H, localWeight Z (2 * Nat.dist d (b+e))) ≤ C*H := by
  obtain ⟨K,hK,hK'⟩ := log_weight_sum
  refine ⟨19201+2400*K,by positivity,?_⟩
  intro X H Z hH hHX hlog hZ hZX b d hb hd
  let W := fun p : ℕ => (1+log p)/(p:ℝ)
  let h := fun e : ℕ => 2 * Nat.dist d (b+e)
  let U := fun e : ℕ => ∑ p ∈ H.primesLE, if p ∣ h e then W p else 0
  have hu (p : ℕ) (hp : p ∈ H.primesLE) :
      (∑ e ∈ Icc 1 H, if p ∣ h e then W p else 0) ≤ 2*H*(W p/p) := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    obtain ⟨h1,h2⟩ := Nat.mem_primesLE.mp hp
    exact (mul_le_mul_of_nonneg_right (residue_card h2 h1 b d)
      (show 0 ≤ W p from log_weight_nonneg _)).trans_eq (by ring)
  have hU : ∑ e ∈ Icc 1 H, U e ≤ 2*H*K := by
    unfold U
    rw [sum_comm]
    refine (sum_le_sum hu).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (hK' _) (by positivity)
  have hzero : (∑ e ∈ Icc 1 H, if b+e=d then 1200*(H:ℝ) else 0) ≤ 1200*H := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    have hc : ((Icc 1 H).filter fun e => b+e=d).card ≤ 1 := by
      apply card_le_one.mpr
      intro i hi j hj
      exact Nat.add_left_cancel ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
    exact mul_le_of_le_one_left (by positivity) (by exact_mod_cast hc)
  have hH' : (1:ℝ) ≤ H := by exact_mod_cast hH
  have hx0 : (0:ℝ) < X := by exact_mod_cast (le_trans hH hHX : 1 ≤ X)
  have hc (e : ℕ) (he : e ∈ Icc 1 H) : localWeight Z (h e) ≤
      18001 + 1200*U e + if b+e=d then 1200*(H:ℝ) else 0 := by
    split_ifs with heq
    · have hsmall : localWeight Z (h e) ≤ 600*(1+log Z) := by
        apply mertens_upper hZ
        intro p hp
        exact (mem_erase.mp (mem_filter.mp hp).1).2
      have h0 : 0 ≤ U e := by
        unfold U W
        refine sum_nonneg fun p _ => ?_
        split_ifs
        · exact log_weight_nonneg p
        · exact le_rfl
      have hl : log Z ≤ H :=
        (log_le_log (by exact_mod_cast hZ : (0:ℝ) < Z) (by exact_mod_cast hZX)).trans hlog
      linarith


    · have hpos : 0 < h e := by unfold h Nat.dist; omega
      have hle : h e ≤ 4 * X^2 := by
        have heH := (mem_Icc.mp he).2
        have : X ≤ X^2 := by nlinarith
        unfold h Nat.dist
        omega
      have hll := log_le_log (show (0:ℝ) < h e by exact_mod_cast hpos)
        (show ((h e):ℝ) ≤ ((4*X^2:ℕ):ℝ) by exact_mod_cast hle)
      rw [show ((4*X^2:ℕ):ℝ) = 4*(X:ℝ)^2 by norm_cast,
        log_mul (by norm_num : (4:ℝ) ≠ 0) (by positivity : (X:ℝ)^2 ≠ 0),
        log_pow,Nat.cast_ofNat] at hll
      have hcost : (3/(H:ℝ))*log (h e) ≤ 15 := by
        rw [div_mul_eq_mul_div,div_le_iff₀ (by exact_mod_cast hH : (0:ℝ) < H)]
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]
      have hu' : localWeight Z (h e) ≤ 1 + 1200 * ((3/(H:ℝ))*log (h e) + U e) :=
        local_factor_bound Z hpos hH
      linarith
  refine (sum_le_sum hc).trans ?_
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,show (Icc 1 H).card = H by simp]
  linarith


lemma window_cost {C : ℝ} {H Z b : ℕ} (hH : 1 ≤ H) (hb : Even b)
    (ht : ∀ d : ℕ, d ≤ H →
      (∑ e ∈ Icc 1 H, localWeight Z (2 * Nat.dist d (b/2+e))) ≤ C*H) :
    (∑ d ∈ Icc 1 H, ∑ e ∈ Icc 1 H,
      (localWeight Z (2 * Nat.dist d (b/2+d)) + localWeight Z (2 * Nat.dist d (b/2+e)))) /
        (H:ℝ)^2 ≤ localWeight Z b + C := by
  apply (div_le_iff₀ (by positivity : (0:ℝ) < (H:ℝ)^2)).mpr
  have hd (d : ℕ) : 2 * Nat.dist d (b/2+d) = b := by
    obtain ⟨r,hr⟩ := hb
    unfold Nat.dist
    omega
  have hh (d : ℕ) (hd' : d ∈ Icc 1 H) : (∑ e ∈ Icc 1 H,
      (localWeight Z (2 * Nat.dist d (b/2+d)) + localWeight Z (2 * Nat.dist d (b/2+e)))) ≤
      H * localWeight Z b + C*H := by
    rw [sum_add_distrib,hd,sum_const,nsmul_eq_mul,show (Icc 1 H).card = H by simp]
    exact add_le_add le_rfl (ht d (mem_Icc.mp hd').2)
  refine (sum_le_sum hh).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,show (Icc 1 H).card = H by simp]
  ring

lemma window_scale (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, log ((10^n:ℕ):ℝ) ≤ ((10^(n/(k+4)):ℕ):ℝ) := by
  have hpow (a : ℕ) : (a+1)^2 ≤ (10:ℕ)^a := by
    induction a with
    | zero => decide
    | succ a ih =>
      calc
        (a+1+1)^2 ≤ ((a+1)*2)^2 := Nat.pow_le_pow_left (by omega) 2
        _ = (a+1)^2*2^2 := mul_pow _ _ _
        _ ≤ 10^a*10 := Nat.mul_le_mul ih (by decide)
        _ = 10^(a+1) := (pow_succ (10:ℕ) a).symm
  filter_upwards [eventually_ge_atTop (9*(k+4)*(k+4))] with n hn
  have h0 : 0 < k+4 := by omega
  have h1 : 9*(k+4) ≤ n/(k+4) := (Nat.le_div_iff_mul_le h0).mpr hn
  have h2 : n ≤ (n/(k+4)+1)*(k+4) :=
    ((Nat.div_lt_iff_lt_mul h0).mp (by omega : n/(k+4) < n/(k+4)+1)).le
  have he : n*9 ≤ 10^(n/(k+4)) := by
    calc
      _ ≤ (n/(k+4)+1)*(k+4)*9 := Nat.mul_le_mul_right _ h2
      _ = (n/(k+4)+1)*(9*(k+4)) := by ring
      _ ≤ (n/(k+4)+1)^2 := by
        rw [sq]
        exact Nat.mul_le_mul_left _ (by omega)
      _ ≤ _ := hpow _
  rw [Nat.cast_pow,log_pow,Nat.cast_ofNat]
  have h10 := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10)
  exact (mul_le_mul_of_nonneg_left (show log 10 ≤ 9 by linarith)
    (Nat.cast_nonneg n : (0:ℝ) ≤ n)).trans (by exact_mod_cast he)

end HarmonicA330900

open HarmonicA330900
open Finset Filter Real

theorem OMA.solution : OMA.R_oeis_a330900_R1_H1_R1_H1_R1_H1_R1.H3 := by
  unfold OMA.R_oeis_a330900_R1_H1_R1_H1_R1_H1_R1.H3
  intro B
  obtain ⟨A,hA,hmass⟩ := divisor_harmonic
  obtain ⟨C,hC,htrans⟩ := translate_sum
  refine ⟨4*A+1200*C,by positivity,?_⟩
  intro j hj k
  filter_upwards [eventually_ge_atTop j,window_scale k] with n hn hlog
  intro X Y H V M
  let Z : ℕ := 10^(n/256)
  have hj0 : (0:ℝ) < j := by exact_mod_cast hj
  have hH : 1 ≤ H := one_le_pow₀ (by decide : (1:ℕ) ≤ 10)
  have hY : 1 ≤ Y := one_le_pow₀ (by decide : (1:ℕ) ≤ 10)
  have hZ : 1 ≤ Z := one_le_pow₀ (by decide : (1:ℕ) ≤ 10)
  have hHX : H ≤ X := Nat.pow_le_pow_right (by decide) (Nat.div_le_self _ _)
  have hZX : Z ≤ X := Nat.pow_le_pow_right (by decide) (Nat.div_le_self _ _)
  have hYX : Y ≤ X := Nat.pow_le_pow_right (by decide) (Nat.div_le_self _ _)
  have hY2 : Y ≤ 2^(4*(n/j)) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left (by decide) _
  have h10 : 1 ≤ log 10 := by
    rw [← exp_le_exp,exp_log (by norm_num)]
    linarith [Real.exp_one_lt_d9]
  have hxL : log X = n*log 10 := by unfold X; rw [Nat.cast_pow,log_pow,Nat.cast_ofNat]
  have hnL : (n:ℝ) ≤ log X := (le_mul_of_one_le_right (by positivity : 0 ≤ (n:ℝ)) h10).trans_eq hxL.symm
  have hq : ((n/j:ℕ):ℝ) ≤ (n:ℝ)/j := Nat.cast_div_le
  have hq' : ((n/j:ℕ):ℝ) ≤ log X/j := hq.trans (div_le_div_of_nonneg_right hnL hj0.le)
  have hlogY : log Y ≤ log X/j := by
    unfold Y
    rw [Nat.cast_pow,log_pow,Nat.cast_ofNat,hxL]
    exact (mul_le_mul_of_nonneg_right hq (zero_le_one.trans h10)).trans_eq (by ring)
  have hjL : 1 ≤ log X/j := (one_le_div hj0).mpr
    ((show (j:ℝ) ≤ n by exact_mod_cast hn).trans hnL)
  have hprop (m : ℕ) (hm : m ∈ M) :
      m ∈ Icc 2 X.sqrt ∧ (∀ p ∈ m.primeFactors, p ≤ Y) ∧ Even (B m) := by
    obtain ⟨h,_,he,ht⟩ := mem_filter.mp hm
    exact ⟨mem_Icc.mpr (mem_Ioc.mp h),
      fun p hp => le_of_not_gt fun h' => ht ⟨p,hp,h'⟩,he⟩
  have hmain : (∑ m ∈ M, V (B m)/m) ≤ A * ((4*(n/j):ℕ):ℝ) :=
    hmass Z (4*(n/j)) X.sqrt M (fun m hm => ⟨(hprop m hm).1,
      fun p hp => ((hprop m hm).2.1 p hp).trans hY2⟩)
  have hsmall : (∑ m ∈ M, (m:ℝ)⁻¹) ≤ 600*(1+log Y) := by
    apply smooth_mass hY
    intro m hm
    obtain ⟨hm',hmy,_⟩ := hprop m hm
    have := (mem_Icc.mp hm').1
    exact Nat.mem_smoothNumbers'.mpr fun p hp hd =>
      Nat.lt_succ_of_le (hmy p (Nat.mem_primeFactors.mpr ⟨hp,hd,by omega⟩))
  have hpoint (m : ℕ) (hm : m ∈ M) :
      (∑ d ∈ Icc 1 H, ∑ e ∈ Icc 1 H,
        (V (2 * Nat.dist d (B m/2+d)) + V (2 * Nat.dist d (B m/2+e)))) /
        (H:ℝ)^2 / (m:ℝ) ≤ V (B m)/m + C*(m:ℝ)⁻¹ := by
    obtain ⟨_,hmy,he⟩ := hprop m hm
    have hb : B m/2 ≤ X^2 := (Nat.div_le_self _ _).trans
      (cofactor_size fun p hp => (hmy p hp).trans hYX)
    have hu := window_cost hH he (fun d hd => htrans hH hHX hlog hZ hZX _ d hb hd)
    rw [← div_eq_mul_inv C,← add_div]
    exact div_le_div_of_nonneg_right hu (by positivity)
  refine (sum_le_sum hpoint).trans ?_
  rw [sum_add_distrib,← mul_sum]
  push_cast at hmain
  have hmain' := hmain.trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq' (by norm_num : (0:ℝ) ≤ 4)) hA.le)
  have hsmall' : (∑ m ∈ M, (m:ℝ)⁻¹) ≤ 1200*(log X/j) := by linarith
  exact (add_le_add hmain' (mul_le_mul_of_nonneg_left hsmall' hC.le)).trans_eq (by ring)

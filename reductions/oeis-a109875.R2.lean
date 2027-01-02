import OMAStatements.S_oeis_a109875

-- Reduction oeis-a109875.R2 of A109875: Chen primes p such that their p + 2 counterpart is a golden semiprime.
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a109875_R2

open Real Finset OMA.S_oeis_a109875
open scoped goldenRatio

/-
For each odd q use its unique odd partner r in the golden strip.
The rounding formula makes all four estimates integer statements.
The odd partner observation also appears in @Loungeless's board note.

Keep a row if every coordinate n in (q,r,qr-2) is below the cube
of its least prime factor. In such a row the number D(n) of divisors
from 2 through the square root is zero or one. Write c for the sum
of the three counts. The pointwise weight (1-c)(3-c) equals 3 on
prime triples and is nonpositive on all other rows.

The first three estimates bound each single count by three sevenths
of the number of rows, up to a bounded error. The fourth asks that
the sum of pair counts exceed that same share by an unbounded amount.
These coefficients cancel the row count in the weighted inequality.
The four distribution estimates are left as separate hypotheses.
-/

/-- Bounded excess of medium divisor incidences in the first coordinate. -/
def H1 : Prop :=
  let r := fun q : ℕ => 2*((q + Nat.sqrt (5*q^2))/4)+1
  let p := fun q => q*r q-2
  let T := fun N : ℕ => (Icc 3 N).filter (fun q =>
    q%2 = 1 ∧ q < q.minFac^3 ∧ r q < (r q).minFac^3 ∧ p q < (p q).minFac^3)
  ∃ C : ℕ, ∀ N : ℕ,
    7*(∑ d ∈ (Icc 2 (2*N)).filter Nat.Prime, ((T N).filter (fun q =>
      d^2 ≤ q ∧ q < d^3 ∧ d ∣ q)).card) ≤ 3*(T N).card + C

/-- Bounded excess of medium divisor incidences in the odd partner. -/
def H2 : Prop :=
  let r := fun q : ℕ => 2*((q + Nat.sqrt (5*q^2))/4)+1
  let p := fun q => q*r q-2
  let T := fun N : ℕ => (Icc 3 N).filter (fun q =>
    q%2 = 1 ∧ q < q.minFac^3 ∧ r q < (r q).minFac^3 ∧ p q < (p q).minFac^3)
  ∃ C : ℕ, ∀ N : ℕ,
    7*(∑ d ∈ (Icc 2 (2*N)).filter Nat.Prime, ((T N).filter (fun q =>
      d^2 ≤ r q ∧ r q < d^3 ∧ d ∣ r q)).card) ≤ 3*(T N).card + C

/-- Count occupied first residues on the modular hyperbolas, without
multiplicity. For prime d there is at most one row in each such residue. -/
def H3 : Prop :=
  let r := fun q : ℕ => 2*((q + Nat.sqrt (5*q^2))/4)+1
  let p := fun q => q*r q-2
  let T := fun N : ℕ => (Icc 3 N).filter (fun q =>
    q%2 = 1 ∧ q < q.minFac^3 ∧ r q < (r q).minFac^3 ∧ p q < (p q).minFac^3)
  ∃ C : ℕ, ∀ N : ℕ,
    7*(∑ d ∈ (Icc 2 (2*N)).filter Nat.Prime, (((T N).filter (fun q =>
      d^2 ≤ p q ∧ p q < d^3 ∧ 2 ≡ q*r q [MOD d])).image
        (fun q => q % d)).card) ≤ 3*(T N).card + C

/-- Unbounded excess of within-row pairs of divisor incidences. -/
def H4 : Prop :=
  let r := fun q : ℕ => 2*((q + Nat.sqrt (5*q^2))/4)+1
  let p := fun q => q*r q-2
  let T := fun N : ℕ => (Icc 3 N).filter (fun q =>
    q%2 = 1 ∧ q < q.minFac^3 ∧ r q < (r q).minFac^3 ∧ p q < (p q).minFac^3)
  let D := fun n : ℕ => ((Icc 2 n.sqrt).filter (fun d => d ∣ n)).card
  ∀ L : ℕ, ∃ N : ℕ, 3*(T N).card + L ≤
    7*(∑ q ∈ T N, (D q*D (r q) + D q*D (p q) + D (r q)*D (p q)))

lemma partner_spec {q : ℕ} (hq : 0 < q) :
    let r := 2 * ⌊(q:ℝ) * φ / 2⌋₊ + 1
    Odd r ∧ |(q:ℝ)*φ - r| < 1 ∧
      ∀ s : ℕ, Odd s → |(q:ℝ)*φ - s| < 1 → s = r := by
  let t := ⌊(q:ℝ) * φ / 2⌋₊
  have hu : (q:ℝ) * φ / 2 < t + 1 := Nat.lt_floor_add_one _
  have hl : (t:ℝ) < (q:ℝ) * φ / 2 := by
    refine lt_of_le_of_ne (Nat.floor_le (by positivity)) ?_
    intro he
    have hn := (goldenRatio_irrational.natCast_mul hq.ne').ne_nat (2*t)
    apply hn
    push_cast
    linarith
  have hg : |(q:ℝ)*φ - (↑(2*t+1:ℕ):ℝ)| < 1 := by
    rw [abs_lt]
    push_cast
    constructor <;> linarith
  refine ⟨⟨t,rfl⟩,hg,?_⟩
  rintro s ⟨k,rfl⟩ hs
  rw [abs_lt] at hs
  push_cast at hs
  have h₁ : t < k + 1 := by exact_mod_cast (show (t:ℝ) < k + 1 by linarith)
  have h₂ : k < t + 1 := by exact_mod_cast (show (k:ℝ) < t + 1 by linarith)
  change 2*k+1 = 2*t+1
  omega

lemma strip_growth {q r : ℕ} (hq : 2 ≤ q) (hg : |(q:ℝ)*φ - r| < 1) :
    q < r ∧ r ≤ 2*q ∧ q < q*r-2 := by
  have hφ : 3/2 < φ := by nlinarith [goldenRatio_sq,one_lt_goldenRatio]
  have hq' : (2:ℝ) ≤ q := by exact_mod_cast hq
  rw [abs_lt] at hg
  have h₀ : q < r := by exact_mod_cast (show (q:ℝ) < r by nlinarith)
  have h₁ : r < 2*q+1 := by
    exact_mod_cast (show (r:ℝ) < 2*q+1 by nlinarith [goldenRatio_lt_two])
  have h₂ : 3*q ≤ q*r := by nlinarith
  exact ⟨h₀,by omega,by omega⟩

lemma integer_rounding (q : ℕ) :
    (q + Nat.sqrt (5*q^2)) / 4 = ⌊(q:ℝ) * φ / 2⌋₊ := by
  let m := Nat.sqrt (5*q^2)
  let t := (q+m)/4
  have h₁ : (m:ℝ) * m ≤ 5 * (q:ℝ)^2 := by
    exact_mod_cast (Nat.le_sqrt.mp (show m ≤ Nat.sqrt (5*q^2) from le_rfl))
  have h₂ : 5 * (q:ℝ)^2 < (m+1:ℝ)*(m+1) := by
    exact_mod_cast (Nat.sqrt_lt.mp (show Nat.sqrt (5*q^2) < m+1 from Nat.lt_succ_self _))
  have hsq : ((q:ℝ)*Real.sqrt 5)^2 = 5*(q:ℝ)^2 := by
    rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5),mul_comm]
  have hm : (m:ℝ) ≤ q*Real.sqrt 5 := by
    nlinarith [show (0:ℝ) ≤ q*Real.sqrt 5 by positivity]
  have hm' : (q:ℝ)*Real.sqrt 5 < m+1 := by nlinarith
  have hlo : 4 * (t:ℝ) ≤ q + (m:ℝ) := by
    exact_mod_cast (show 4*t ≤ q+m by unfold t; omega)
  have hhi : (q:ℝ) + m + 1 ≤ 4 * (t+1:ℝ) := by
    exact_mod_cast (show q+m+1 ≤ 4*(t+1) by unfold t; omega)
  change t = _
  symm
  apply (Nat.floor_eq_iff (by positivity)).mpr
  unfold Real.goldenRatio
  constructor <;> linarith

lemma factor_prime {n d e : ℕ} (hs : n < n.minFac ^ 3)
    (hd : 2 ≤ d) (he : 2 ≤ e) (hn : n = d * e) : d.Prime := by
  by_contra hc
  have hm : n.minFac ≤ d.minFac :=
    Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : d ≠ 1)).two_le
      ((Nat.minFac_dvd d).trans (by rw [hn]; exact dvd_mul_right d e))
  have he' : n.minFac ≤ e :=
    Nat.minFac_le_of_dvd he (by rw [hn]; exact dvd_mul_left e d)
  have hd' : n.minFac ^ 2 ≤ d :=
    (Nat.pow_le_pow_left hm 2).trans (Nat.minFac_sq_le_self (by omega) hc)
  apply hs.not_ge
  rw [pow_succ]
  exact (Nat.mul_le_mul hd' he').trans_eq hn.symm

lemma only_small_divisor {n d : ℕ} (hs : n < n.minFac ^ 3)
    (hd : 2 ≤ d) (hds : d ≤ n.sqrt) (hdn : d ∣ n) :
    d = n.minFac := by
  obtain ⟨e,he⟩ := hdn
  have hde : d ≤ e := by
    have h := Nat.le_sqrt.mp hds
    rw [he] at h
    exact Nat.le_of_mul_le_mul_left h (by omega)
  have h₁ := factor_prime hs hd (hd.trans hde) he
  have h₂ := factor_prime hs (hd.trans hde) hd (he.trans (Nat.mul_comm _ _))
  have hn : n ≠ 1 := by nlinarith
  have hm := Nat.minFac_prime hn
  have h₃ := Nat.minFac_le_of_dvd hd (by rw [he]; exact dvd_mul_right d e : d ∣ n)
  have h₄ := Nat.minFac_dvd n
  have h₅ := hm.two_le
  conv_rhs at h₄ => rw [he]
  rcases hm.dvd_mul.mp h₄ with h|h
  · rcases h₁.eq_one_or_self_of_dvd _ h with h|h <;> omega
  · rcases h₂.eq_one_or_self_of_dvd _ h with h|h <;> omega

lemma divisor_count {n : ℕ} (hn : 2 ≤ n) (hs : n < n.minFac ^ 3) :
    ((Icc 2 n.sqrt).filter (fun d => d ∣ n)).card =
      if n.Prime then 0 else 1 := by
  split
  next hp =>
    rw [card_eq_zero,eq_empty_iff_forall_notMem]
    intro d h
    obtain ⟨hd,hdn⟩ := mem_filter.mp h
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hd
    have h₃ := Nat.le_sqrt.mp h₂
    rcases hp.eq_one_or_self_of_dvd d hdn with h|h
    · omega
    · subst d; nlinarith
  next hp =>
    have hm := (Nat.minFac_prime (by omega : n ≠ 1)).two_le
    have hl : n.minFac ≤ n.sqrt := by
      rw [Nat.le_sqrt,← sq]
      exact Nat.minFac_sq_le_self (by omega) hp
    rw [card_eq_one]
    refine ⟨n.minFac,?_⟩
    ext d
    rw [mem_filter,mem_Icc,mem_singleton]
    exact ⟨fun h => only_small_divisor hs h.1.1 h.1.2 h.2,
      fun h => h.symm ▸ (show (2 ≤ n.minFac ∧ n.minFac ≤ n.sqrt) ∧ n.minFac ∣ n from
        ⟨⟨hm,hl⟩,Nat.minFac_dvd n⟩)⟩

-- The integral norm estimate and its strip corollary below are adapted
-- from @kumagi, reductions/oeis-a109875.R1.lean (norm_gap and spacing).
lemma norm_gap {m : ℕ} {d e : ℤ} (hd : d ≠ 0)
    (hdm : (m:ℤ) ∣ d) (hem : (m:ℤ) ∣ e)
    (hs : |(d:ℝ)*φ - e| < 2) :
    (m:ℝ)^2 < 4 + 2*Real.sqrt 5*|(d:ℝ)| := by
  let z : ℤ := e*e - d*e - d*d
  have hz : (z:ℝ) = ((d:ℝ)*φ - e)*((d:ℝ)*ψ - e) := by
    unfold z
    push_cast
    linear_combination - (d:ℝ)^2 * goldenRatio_mul_goldenConj +
      ((d:ℝ)*e) * goldenRatio_add_goldenConj
  have hne : (z:ℝ) ≠ 0 := by
    rw [hz]
    exact mul_ne_zero (sub_ne_zero.mpr ((goldenRatio_irrational.intCast_mul hd).ne_int e))
      (sub_ne_zero.mpr ((goldenConj_irrational.intCast_mul hd).ne_int e))
  have hdv : (m:ℤ)^2 ∣ z := by
    rw [sq]
    exact dvd_sub (dvd_sub (mul_dvd_mul hem hem) (mul_dvd_mul hdm hem))
      (mul_dvd_mul hdm hdm)
  have hlow : (m:ℝ)^2 ≤ |(z:ℝ)| := by
    have hne' : z ≠ 0 := by exact_mod_cast hne
    have hab : (m:ℤ)^2 ∣ |z| := by
      rcases le_total 0 z with h|h
      · rwa [abs_of_nonneg h]
      · rwa [abs_of_nonpos h,dvd_neg]
    have hl := Int.le_of_dvd (abs_pos.mpr hne') hab
    exact_mod_cast hl
  have hu : |(d:ℝ)*ψ - e| < 2 + Real.sqrt 5*|(d:ℝ)| := by
    calc
      _ = |((d:ℝ)*φ - e) - (φ-ψ)*d| := by congr 1; ring
      _ ≤ |(d:ℝ)*φ - e| + |(φ-ψ)*d| := abs_sub _ _
      _ < _ := by
        rw [abs_mul,goldenRatio_sub_goldenConj,abs_of_nonneg (Real.sqrt_nonneg _)]
        exact add_lt_add_left hs _
  rw [hz,abs_mul] at hlow
  exact hlow.trans_lt (by nlinarith [abs_nonneg ((d:ℝ)*ψ-e)])

lemma spacing {m q r u v : ℕ} (hne : q ≠ u)
    (hq : q ≡ u [MOD m]) (hr : r ≡ v [MOD m])
    (h : |(q:ℝ)*φ - r| < 1) (h' : |(u:ℝ)*φ - v| < 1) :
    (m:ℝ)^2 < 4 + 2*Real.sqrt 5*|(u:ℝ) - q| := by
  have hs : |(((u:ℤ)-q:ℤ):ℝ)*φ - (((v:ℤ)-r:ℤ):ℝ)| < 2 := by
    push_cast
    rw [abs_lt] at h h' ⊢
    constructor <;> linarith
  have H := norm_gap (by omega : (u:ℤ)-q ≠ 0)
    (Nat.modEq_iff_dvd.mp hq) (Nat.modEq_iff_dvd.mp hr) hs
  push_cast at H
  exact H


/-- Two odd strip points below the cube cutoff cannot agree in both
residues. The parity data upgrades the modulus to twice the divisor. -/
lemma no_repeat {d q r u v : ℕ} (hd : 3 ≤ d) (hq : 3 ≤ q) (hqu : q < u)
    (hu : u^2 < d^3) (h₁ : q ≡ u [MOD 2*d]) (h₂ : r ≡ v [MOD 2*d])
    (hg : |(q:ℝ)*φ - r| < 1) (hg' : |(u:ℝ)*φ - v| < 1) : False := by
  have hb : 3*u ≤ 2*d^2 := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    have h : 9*d^3 ≤ 4*d*d^3 := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  have hq' : (3:ℝ) ≤ q := by exact_mod_cast hq
  have hqu' : (q:ℝ) < u := by exact_mod_cast hqu
  have hb' : 3*(u:ℝ) ≤ 2*(d:ℝ)^2 := by exact_mod_cast hb
  have hx := spacing hqu.ne h₁ h₂ hg hg'
  push_cast at hx
  rw [abs_of_pos (sub_pos.mpr hqu')] at hx
  have h₅ : 2*Real.sqrt 5 ≤ 5 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
  nlinarith

lemma below_cube {d q r : ℕ} (hq : 3 ≤ q) (hg : |(q:ℝ)*φ - r| < 1)
    (hc : q*r-2 < d^3) : q^2 < d^3 ∧ 3 ≤ d := by
  have hl := (strip_growth (by omega : 2 ≤ q) hg).1
  have he : q^2 < d^3 := by
    have hu : q^2 + 2 ≤ q*r := by nlinarith
    omega
  refine ⟨he,?_⟩
  by_contra! hd
  have h' := Nat.pow_le_pow_left (show d ≤ 2 by omega) 3
  nlinarith

/-- On the modular hyperbola qr = 2, the first residue determines the
second. Within this size range the first residue even determines q. -/
lemma residue_inj {d q r u v : ℕ} (hp : d.Prime) (hq : 3 ≤ q) (hu : 3 ≤ u)
    (ho : q%2 = 1) (ho' : u%2 = 1) (hr : r%2 = 1) (hv : v%2 = 1)
    (hg : |(q:ℝ)*φ - r| < 1) (hg' : |(u:ℝ)*φ - v| < 1)
    (h₁ : q*r-2 < d^3) (h₂ : u*v-2 < d^3)
    (ha : 2 ≡ q*r [MOD d]) (hb : 2 ≡ u*v [MOD d])
    (he : q ≡ u [MOD d]) : q = u := by
  obtain ⟨hc,hd⟩ := below_cube hq hg h₁
  have hc' := (below_cube hu hg' h₂).1
  have hcop : d.Coprime q := by
    apply hp.coprime_iff_not_dvd.mpr
    intro hm
    have hz := (Nat.modEq_zero_iff_dvd.mpr hm).mul_right r
    rw [zero_mul] at hz
    have hh := Nat.le_of_dvd (by decide : 0 < 2) (Nat.modEq_zero_iff_dvd.mp (ha.trans hz))
    omega
  have hrv : r ≡ v [MOD d] := Nat.ModEq.cancel_left_of_coprime hcop.gcd_eq_one
    ((ha.symm.trans hb).trans (he.symm.mul_right v))
  have hodd : Nat.Coprime 2 d := Nat.coprime_two_left.mpr
    (Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left (by omega)))
  have hq' := (Nat.modEq_and_modEq_iff_modEq_mul hodd).mp
    ⟨show q ≡ u [MOD 2] from ho.trans ho'.symm, he⟩
  have hr' := (Nat.modEq_and_modEq_iff_modEq_mul hodd).mp
    ⟨show r ≡ v [MOD 2] from hr.trans hv.symm, hrv⟩
  rcases lt_trichotomy q u with h|h|h
  · exact (no_repeat hd hq h hc' hq' hr' hg hg').elim
  · exact h
  · exact (no_repeat hd hu h hc hq'.symm hr'.symm hg' hg).elim

lemma occupied (t : Finset ℕ) (r : ℕ → ℕ) (d : ℕ) (hp : d.Prime)
    (hb : ∀ q ∈ t, 3 ≤ q) (hg : ∀ q ∈ t, |(q:ℝ)*φ - r q| < 1)
    (ho : ∀ q ∈ t, q%2 = 1 ∧ r q%2 = 1) :
    let p := fun q => q*r q-2
    (t.filter (fun q => d^2 ≤ p q ∧ p q < d^3 ∧ d ∣ p q)).card =
    ((t.filter (fun q => d^2 ≤ p q ∧ p q < d^3 ∧ 2 ≡ q*r q [MOD d])).image
      (fun q => q % d)).card := by
  intro p
  have hh : t.filter (fun q => d^2 ≤ p q ∧ p q < d^3 ∧ d ∣ p q) =
      t.filter (fun q => d^2 ≤ p q ∧ p q < d^3 ∧ 2 ≡ q*r q [MOD d]) := by
    ext q
    rw [mem_filter,mem_filter]
    refine and_congr_right fun hq => ?_
    have hq' := hb q hq
    have hqr := strip_growth (by omega : 2 ≤ q) (hg q hq)
    rw [Nat.modEq_iff_dvd' (by omega : 2 ≤ q*r q)]
  rw [hh]
  symm
  apply card_image_iff.mpr
  intro q hq u hu he
  obtain ⟨hq,_,h₁,ha⟩ := mem_filter.mp hq
  obtain ⟨hu,_,h₂,hb'⟩ := mem_filter.mp hu
  exact residue_inj hp (hb q hq) (hb u hu) (ho q hq).1 (ho u hu).1
    (ho q hq).2 (ho u hu).2 (hg q hq) (hg u hu) h₁ h₂ ha hb' he

/-- Each pair of defects pays back two of three units. The exact
error is the number of rows with exactly two defects. -/
lemma pair_identity (t : Finset ℕ) (a b c : ℕ → ℕ)
    (h : ∀ i ∈ t, a i ≤ 1 ∧ b i ≤ 1 ∧ c i ≤ 1) :
    3*t.card + 2*(∑ i ∈ t, (a i*b i + a i*c i + b i*c i)) +
        (t.filter (fun i => a i + b i + c i = 2)).card =
      3*(t.filter (fun i => a i + b i + c i = 0)).card +
        3*((∑ i ∈ t, a i) + (∑ i ∈ t, b i) + (∑ i ∈ t, c i)) := by
  have point (x y z : ℕ) (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1) :
      3 + 2*(x*y+x*z+y*z) + (if x+y+z=2 then 1 else 0) =
      3*(if x+y+z=0 then 1 else 0) + 3*(x+y+z) := by
    interval_cases x <;> interval_cases y <;> interval_cases z <;> decide
  have he := sum_congr (s₁ := t) (s₂ := t) (f := fun i =>
      3 + 2*(a i*b i+a i*c i+b i*c i) + (if a i+b i+c i=2 then 1 else 0))
    (g := fun i => 3*(if a i+b i+c i=0 then 1 else 0) + 3*(a i+b i+c i))
    rfl (fun i hi => point _ _ _ (h i hi).1 (h i hi).2.1 (h i hi).2.2)
  simpa only [sum_add_distrib,← Finset.mul_sum,sum_const,smul_eq_mul,
    Nat.cast_id,show t.card * 3 = 3*t.card by omega,card_filter] using he

/-- Exchange the order of summation and isolate only the medium divisors.
The endpoint d² = n includes the single contribution of a square. -/
lemma exchange (t : Finset ℕ) (n : ℕ → ℕ) (B : ℕ)
    (hs : ∀ q ∈ t, n q < (n q).minFac ^ 3)
    (hb : ∀ q ∈ t, (n q).sqrt ≤ B) :
    (∑ d ∈ (Icc 2 B).filter Nat.Prime, (t.filter (fun q =>
      d^2 ≤ n q ∧ n q < d^3 ∧ d ∣ n q)).card) =
    ∑ q ∈ t, ((Icc 2 (n q).sqrt).filter (fun d => d ∣ n q)).card := by
  simp_rw [card_filter (fun q => _ ∧ _ ∧ _)]
  rw [sum_comm]
  apply sum_congr rfl
  intro q hq
  rw [← card_filter]
  congr 1
  ext d
  simp only [mem_filter,mem_Icc]
  constructor
  · rintro ⟨⟨⟨h,_⟩,_⟩,h₂,_,hd⟩
    exact ⟨⟨h,Nat.le_sqrt.mpr (by rwa [← sq])⟩,hd⟩
  · rintro ⟨⟨h,h₂⟩,hd⟩
    have he := Nat.minFac_le_of_dvd h hd
    have hp : d.Prime := by
      rw [only_small_divisor (hs q hq) h h₂ hd]
      apply Nat.minFac_prime
      have := Nat.le_sqrt.mp h₂
      nlinarith
    exact ⟨⟨⟨h,h₂.trans (hb q hq)⟩,hp⟩,by rw [sq]; exact Nat.le_sqrt.mp h₂,
      (hs q hq).trans_le (Nat.pow_le_pow_left he 3),hd⟩

lemma output_card (t : Finset ℕ) (r : ℕ → ℕ)
    (hb : ∀ q ∈ t, 3 ≤ q) (hg : ∀ q ∈ t, |(q:ℝ)*φ - r q| < 1)
    (h : S.Finite) :
    (t.filter (fun q => q.Prime ∧ (r q).Prime ∧ (q*r q-2).Prime)).card ≤
      h.toFinset.card := by
  have hlt (u v : ℕ) (hu : u ∈ t) (hv : v ∈ t) (huv : u < v) :
      u*r u-2 < v*r v-2 := by
    have h₁ := abs_lt.mp (hg u hu)
    have h₂ := abs_lt.mp (hg v hv)
    have h₃ : (u:ℝ) + 1 ≤ v := by exact_mod_cast huv
    have h₄ : (r u:ℝ) < r v + 1 := by nlinarith [one_lt_goldenRatio]
    have h₅ : r u < r v + 1 := by exact_mod_cast h₄
    have h₆ := strip_growth (by have := hb u hu; omega : 2 ≤ u) (hg u hu)
    have h₇ : u*r u < v*r v :=
      lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right huv (by omega))
        (Nat.mul_le_mul_left v (by omega))
    omega
  apply Finset.card_le_card_of_injOn (fun q => q*r q-2)
  · intro q hq
    obtain ⟨hqt,h₁,h₂,h₃⟩ := mem_filter.mp hq
    have h₄ := strip_growth (by have := hb q hqt; omega : 2 ≤ q) (hg q hqt)
    exact h.mem_toFinset.mpr ⟨h₃,q,r q,h₁,h₂,Nat.sub_add_cancel (by omega),hg q hqt⟩
  · intro u hu v hv he
    have hu' := (mem_filter.mp hu).1
    have hv' := (mem_filter.mp hv).1
    rcases lt_trichotomy u v with huv|huv|huv
    · exact ((hlt u v hu' hv' huv).ne he).elim
    · exact huv
    · exact ((hlt v u hv' hu' huv).ne he.symm).elim

/-- Quantitative bound on the pair count under a finite-output assumption. -/
lemma finite_budget (t : Finset ℕ) (r : ℕ → ℕ)
    (hb : ∀ q ∈ t, 3 ≤ q) (hg : ∀ q ∈ t, |(q:ℝ)*φ - r q| < 1)
    (hs : ∀ q ∈ t, q < q.minFac^3 ∧ r q < (r q).minFac^3 ∧
      q*r q-2 < (q*r q-2).minFac^3) (h : S.Finite) :
    let p := fun q => q*r q-2
    let D := fun n : ℕ => ((Icc 2 n.sqrt).filter (fun d => d ∣ n)).card
    3*t.card + 2*(∑ q ∈ t, (D q*D (r q) + D q*D (p q) + D (r q)*D (p q))) ≤
      3*h.toFinset.card + 3*((∑ q ∈ t, D q) + (∑ q ∈ t, D (r q)) +
        (∑ q ∈ t, D (p q))) := by
  intro p D
  have hd (q : ℕ) (hq : q ∈ t) :
      D q = (if q.Prime then 0 else 1) ∧
      D (r q) = (if (r q).Prime then 0 else 1) ∧
      D (p q) = (if (p q).Prime then 0 else 1) := by
    have hq' := hb q hq
    have hqr := strip_growth (by omega : 2 ≤ q) (hg q hq)
    obtain ⟨sq,sr,sp⟩ := hs q hq
    exact ⟨divisor_count (by omega) sq,divisor_count (by omega) sr,
      divisor_count (by change 2 ≤ q*r q-2; omega) sp⟩
  have he := pair_identity t D (fun q => D (r q)) (fun q => D (p q)) (by
    intro i hi
    obtain ⟨h₁,h₂,h₃⟩ := hd i hi
    rw [h₁,h₂,h₃]
    split_ifs <;> omega)
  have hz : t.filter (fun q => D q + D (r q) + D (p q) = 0) =
      t.filter (fun q => q.Prime ∧ (r q).Prime ∧ (q*r q-2).Prime) := by
    ext q
    rw [mem_filter,mem_filter]
    refine and_congr_right fun hq => ?_
    obtain ⟨h₁,h₂,h₃⟩ := hd q hq
    rw [h₁,h₂,h₃]
    change _ ↔ q.Prime ∧ (r q).Prime ∧ (p q).Prime
    simp [and_assoc]
  rw [hz] at he
  have ho := output_card t r hb hg h
  omega

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a109875.main := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩ ⟨C,hC⟩ hD
  intro hf
  let r := fun q : ℕ => 2*((q + Nat.sqrt (5*q^2))/4)+1
  let p := fun q => q*r q-2
  let T := fun N : ℕ => (Icc 3 N).filter (fun q =>
    q%2 = 1 ∧ q < q.minFac^3 ∧ r q < (r q).minFac^3 ∧ p q < (p q).minFac^3)
  let D := fun n : ℕ => ((Icc 2 n.sqrt).filter (fun d => d ∣ n)).card
  obtain ⟨N,hN⟩ := hD (21*hf.toFinset.card + 3*(A+B+C) + 1)
  change 3*(T N).card + _ ≤
    7*(∑ q ∈ T N, (D q*D (r q) + D q*D (p q) + D (r q)*D (p q))) at hN
  have hb (q : ℕ) (hq : q ∈ T N) : 3 ≤ q ∧ q ≤ N :=
    mem_Icc.mp (mem_filter.mp hq).1
  have hs (q : ℕ) (hq : q ∈ T N) :
      q < q.minFac^3 ∧ r q < (r q).minFac^3 ∧ p q < (p q).minFac^3 :=
    (mem_filter.mp hq).2.2
  have hg (q : ℕ) (hq : q ∈ T N) : |(q:ℝ)*φ - r q| < 1 := by
    unfold r
    rw [integer_rounding]
    exact (partner_spec (by have := hb q hq; omega : 0 < q)).2.1
  have hsize (q : ℕ) (hq : q ∈ T N) :
      q.sqrt ≤ 2*N ∧ (r q).sqrt ≤ 2*N ∧ (p q).sqrt ≤ 2*N := by
    have hq' := hb q hq
    have hqr := strip_growth (by omega : 2 ≤ q) (hg q hq)
    have h₁ : q ≤ 2*N := by omega
    have h₂ : r q ≤ 2*N := by omega
    have h₃ : p q ≤ 2*N*(2*N) :=
      (Nat.sub_le _ 2).trans (Nat.mul_le_mul h₁ h₂)
    exact ⟨(Nat.sqrt_le_self q).trans h₁,(Nat.sqrt_le_self _).trans h₂,
      (Nat.sqrt_le_sqrt h₃).trans_eq (Nat.sqrt_eq _)⟩
  have ha : 7*(∑ q ∈ T N, D q) ≤ 3*(T N).card + A := by
    rw [← exchange (T N) (fun q => q) (2*N) (fun q hq => (hs q hq).1)
      (fun q hq => (hsize q hq).1)]
    exact hA N
  have hb' : 7*(∑ q ∈ T N, D (r q)) ≤ 3*(T N).card + B := by
    rw [← exchange (T N) r (2*N) (fun q hq => (hs q hq).2.1)
      (fun q hq => (hsize q hq).2.1)]
    exact hB N
  have hc : 7*(∑ q ∈ T N, D (p q)) ≤ 3*(T N).card + C := by
    rw [← exchange (T N) p (2*N) (fun q hq => (hs q hq).2.2)
      (fun q hq => (hsize q hq).2.2)]
    have ho (q : ℕ) (hq : q ∈ T N) : q%2 = 1 ∧ r q%2 = 1 :=
      ⟨(mem_filter.mp hq).2.1,by unfold r; omega⟩
    refine le_trans (le_of_eq (congrArg (7 * ·) (sum_congr rfl ?_))) (hC N)
    intro d hd
    exact occupied (T N) r d (mem_filter.mp hd).2 (fun q hq => (hb q hq).1) hg ho
  have hbudget := finite_budget (T N) r (fun q hq => (hb q hq).1) hg hs hf
  change 3*(T N).card +
    2*(∑ q ∈ T N, (D q*D (r q) + D q*D (p q) + D (r q)*D (p q))) ≤
    3*hf.toFinset.card + 3*((∑ q ∈ T N, D q) + (∑ q ∈ T N, D (r q)) +
      (∑ q ∈ T N, D (p q))) at hbudget
  omega

end OMA.R_oeis_a109875_R2

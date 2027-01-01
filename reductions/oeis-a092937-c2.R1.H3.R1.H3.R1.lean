import OMAReductions.R_oeis_a092937_c2_R1_H3_R1
import Mathlib

/-!
# Competition between nearby gap sizes

The score below is the gap-dependent part of the prime-pair singular
series for even gaps. The arithmetic lemma finds a nearby competitor with
a strictly better weighted score by retaining small prime factors. The first hypothesis
supplies an unconditional threshold for a winning bin.

Two distribution estimates remain. The tail estimate concerns gaps
larger than n squared. The local comparison concerns only bins reaching
the threshold. It tests a gain of 4/3 in the weighted score when the
gap increases by at most a fixed additive constant or decreases.
It compares ordinary counts of consecutive prime pairs, allowing the
last incomplete interval on the left and omitting it on the right.
-/

namespace OMA.R_oeis_a092937_c2_R1_H3_R1_H3_R1

open Finset Filter

private def starts (n d : ℕ) : Finset ℕ :=
  (Icc 3 (10^n)).filter fun p : ℕ =>
    p.Prime ∧ (p+d).Prime ∧ ∀ q ∈ Ioo p (p+d), ¬ q.Prime

private def W (n d : ℕ) : ℕ :=
  ∑ p ∈ starts n d, min (d / 2) ((10^n + 1 - p) / 2)

private def full (n d : ℕ) := (starts n d).filter fun p => p+d ≤ 10^n

private def factor (p : ℕ) : ℚ := if 2 < p then ((p:ℚ)-1)/(p-2) else 1
private def score (d : ℕ) : ℚ := ∏ p ∈ d.primeFactors, factor p

theorem factor_low (p : ℕ) : 1 ≤ factor p := by
  unfold factor
  split
  next hp =>
    have : (2:ℚ) < p := by exact_mod_cast hp
    exact (le_div_iff₀ (by linarith : 0 < (p:ℚ)-2)).mpr (by linarith)
  exact le_rfl

theorem factor_high {p : ℕ} (hp : 30 ≤ p) : factor p ≤ 4/3 := by
  rw [factor,if_pos (by omega)]
  have : (30:ℚ) ≤ p := by exact_mod_cast hp
  apply (div_le_iff₀ (by linarith : 0 < (p:ℚ)-2)).mpr
  linarith

theorem mono {s t : Finset ℕ} (h : s ⊆ t) :
    (∏ p ∈ s, factor p) ≤ ∏ p ∈ t, factor p := by
  exact prod_le_prod_of_subset_of_one_le h (fun p _ => zero_le_one.trans (factor_low p))
    (fun p _ _ => factor_low p)

theorem gain {d e p : ℕ} (hd : 0 < d)
    (ht : 3 ∣ e) (hp : 30 ≤ p)
    (keep : ∀ q ∈ d.primeFactors, q ≠ p → q ∣ e) :
    6 ∣ e ∨ ¬ Even d := by
  by_cases ev : Even d
  · have h2 := even_iff_two_dvd.mp ev
    have := keep 2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,h2,hd.ne'⟩) (by omega)
    left
    omega
  exact .inr ev

theorem boost {d e p : ℕ} (h3 : ¬ 3 ∣ d) (he : 0 < e)
    (ht : 3 ∣ e) (hp : 30 ≤ p)
    (keep : ∀ q ∈ d.primeFactors, q ≠ p → q ∣ e) :
    3*score d ≤ 2*score e := by
  let s := d.primeFactors.erase p
  have hm : 3 ∉ s := fun h => h3 (Nat.mem_primeFactors.mp (mem_erase.mp h).2).2.1
  have hs : insert 3 s ⊆ e.primeFactors := by
    intro q hq
    rcases mem_insert.mp hq with rfl|hq
    · exact Nat.mem_primeFactors.mpr ⟨Nat.prime_three,ht,he.ne'⟩
    obtain ⟨hne,h⟩ := mem_erase.mp hq
    exact Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp h).1,keep q h hne,he.ne'⟩
  have sub : d.primeFactors ⊆ insert p s := by
    intro q hq
    by_cases heq : q = p
    · exact mem_insert.mpr (.inl heq)
    · exact mem_insert.mpr (.inr (mem_erase.mpr ⟨heq,hq⟩))
  have h1 := mono sub
  have h2 := mono hs
  rw [prod_insert (show p ∉ s from notMem_erase _ _)] at h1
  rw [prod_insert hm,show factor 3 = 2 by norm_num [factor]] at h2
  have hpos : 0 ≤ ∏ q ∈ s, factor q :=
    prod_nonneg fun q _ => zero_le_one.trans (factor_low q)
  unfold score
  linarith [mul_le_mul_of_nonneg_right (factor_high hp) hpos]

private def cap : ℕ := ∏ p ∈ Nat.primesLE 30, p

theorem split_large {d : ℕ} (hbig : 30*cap < d) :
    ∃ p r t : ℕ, 30 ≤ p ∧ d = r*t ∧ 30 ≤ t ∧
      ∀ q ∈ d.primeFactors, q ≠ p → q ∣ r := by
  by_cases h : ∃ p ∈ d.primeFactors, 30 ≤ p
  · obtain ⟨p,hp,hle⟩ := h
    obtain ⟨pr,⟨r,hr⟩,_⟩ := Nat.mem_primeFactors.mp hp
    refine ⟨p,r,p,hle,by rw [mul_comm r,hr],hle,?_⟩
    intro q hq hne
    obtain ⟨pq,hdiv,_⟩ := Nat.mem_primeFactors.mp hq
    rw [hr] at hdiv
    exact (pq.dvd_mul.mp hdiv).resolve_left
      ((pq.coprime_iff_not_dvd).mp ((Nat.coprime_primes pq pr).mpr hne))
  push Not at h
  let r := ∏ q ∈ d.primeFactors, q
  have hsub : d.primeFactors ⊆ Nat.primesLE 30 :=
    fun q hq => Nat.mem_primesLE.mpr ⟨(h q hq).le,(Nat.mem_primeFactors.mp hq).1⟩
  have hc : 0 < cap := prod_pos fun _ hp => (Nat.mem_primesLE.mp hp).2.pos
  have hlo : r ≤ cap := Nat.le_of_dvd hc (prod_dvd_prod_of_subset _ _ _ hsub)
  obtain ⟨t,ht⟩ := Nat.prod_primeFactors_dvd d
  change d = r*t at ht
  refine ⟨30,r,t,le_rfl,ht,?_,fun q hq _ => dvd_prod_of_mem (fun x : ℕ => x) hq⟩
  by_contra! ht'
  have he := Nat.mul_le_mul hlo ht'.le
  rw [mul_comm cap] at he
  omega

theorem move : ∀ᶠ n : ℕ in atTop, ∀ d : ℕ, 0 < d → Even d → ¬ 3 ∣ d →
    ∃ e : ℕ, 6 ∣ e ∧ 9*d ≤ 10*e ∧ 5*e ≤ 5*d+n ∧ 3*score d ≤ 2*score e := by
  filter_upwards [eventually_ge_atTop (300*cap)] with n hn
  intro d hd hev h3
  by_cases h : d ≤ 30*cap
  · have h2 := even_iff_two_dvd.mp hev
    refine ⟨3*d,by omega,by omega,by omega,boost h3 (by omega) (dvd_mul_right _ _)
      (le_refl 30) ?_⟩
    exact fun q hq _ => dvd_mul_of_dvd_right (Nat.mem_primeFactors.mp hq).2.1 _
  obtain ⟨p,r,t,hp,ht,h30,hkeep⟩ := split_large (lt_of_not_ge h)
  let e := r*(3*(t/3))
  have lo : 9*d ≤ 10*e := by
    rw [ht]
    unfold e
    rw [mul_left_comm 9,mul_left_comm 10]
    exact Nat.mul_le_mul_left _ (by omega)
  have hi : e ≤ d := by rw [ht]; exact Nat.mul_le_mul_left _ (by omega)
  have he : 0 < e := by omega
  have hte : 3 ∣ e := dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have keep (q) (hq : q ∈ d.primeFactors) (hne : q ≠ p) : q ∣ e :=
    dvd_mul_of_dvd_left (hkeep q hq hne) _
  exact ⟨e,(gain hd hte hp keep).resolve_right (not_not.mpr hev),lo,by omega,
    boost h3 he hte hp keep⟩

/-- The length can increase by at most a constant independent of d. -/
theorem uniform : ∃ K : ℕ, ∀ d : ℕ, 0 < d → Even d → ¬ 3 ∣ d →
    ∃ e : ℕ, 6 ∣ e ∧ e ≤ d+K ∧ 4*((d:ℚ)*score d) ≤ 3*((e:ℚ)*score e) := by
  obtain ⟨K,hK⟩ := move.exists
  refine ⟨K,?_⟩
  intro d hd hev h3
  obtain ⟨e,h6,hlo,hhi,hs⟩ := hK d hd hev h3
  refine ⟨e,h6,by omega,?_⟩
  have hpos : 0 ≤ score d := prod_nonneg fun p _ => zero_le_one.trans (factor_low p)
  have hle : 9*(d:ℚ) ≤ 10*e := by exact_mod_cast hlo
  have h₁ := mul_le_mul_of_nonneg_right hle hpos
  have h₂ := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α:=ℚ) e)
  have h₃ := mul_nonneg (Nat.cast_nonneg (α:=ℚ) d) hpos
  linarith

private def scale (n : ℕ) := 400*(n:ℚ)*harmonic (100*n)

private def value (d : ℕ) : ℚ := d*score d

/-- A logarithmic loss in the pigeonhole bound for complete gaps suffices. -/
def H1 : Prop := ∀ᶠ n : ℕ in atTop, ∃ d : ℕ, (10:ℚ)^n ≤ scale n * W n d

/-- Very long gaps carry little weight even if the last interval is charged in full. -/
def H2 : Prop := ∀ᶠ n : ℕ in atTop, ∀ d : ℕ, n^2 < d →
  scale n * ((d * (starts n d).card : ℕ) : ℚ) < 10^n

/-- Local comparison for well-populated bins, with room for boundary effects. -/
def H3 : Prop := ∀ K : ℕ, ∀ᶠ n : ℕ in atTop, ∀ d e : ℕ, 0 < d → d ≤ n^2 → Even d → Even e →
  (10:ℚ)^n ≤ scale n * ((d * (starts n d).card : ℕ) : ℚ) →
  e ≤ d+K → 4*value d ≤ 3*value e →
  d * (starts n d).card < e * (full n e).card

theorem upper (n d : ℕ) : 2*W n d ≤ d*(starts n d).card := by
  rw [W,mul_sum]
  calc
    _ ≤ ∑ _p ∈ starts n d, d := sum_le_sum fun _ _ => by omega
    _ = _ := by simp [mul_comm]

theorem lower (n e : ℕ) (he : Even e) : e*(full n e).card ≤ 2*W n e := by
  rw [W,mul_sum]
  obtain ⟨k,hk⟩ := he
  calc
    _ = ∑ _p ∈ full n e, e := by simp [mul_comm]
    _ ≤ ∑ p ∈ full n e, 2*min (e/2) ((10^n+1-p)/2) := by
      apply sum_le_sum
      intro p hp
      have := (mem_filter.mp hp).2
      omega
    _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)

theorem mode (n : ℕ) : ∃ d, ∀ e, W n e ≤ W n d := by
  have bd : BddAbove (Set.range (W n)) := by
    refine ⟨(Icc 3 (10^n) : Finset ℕ).card*(10^n+1),?_⟩
    rintro _ ⟨d,rfl⟩
    calc
      W n d ≤ ∑ _p ∈ starts n d, (10^n+1) := sum_le_sum fun _ _ =>
        (min_le_right _ _).trans ((Nat.div_le_self _ _).trans (Nat.sub_le _ _))
      _ = (starts n d).card * (10^n+1) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (card_filter_le _ _)
  obtain ⟨d,hd⟩ := Nat.sSup_mem (Set.range_nonempty (W n)) bd
  exact ⟨d,fun e => by rw [hd]; exact le_csSup bd (Set.mem_range_self e)⟩

theorem main : H1 → H2 → H3 → OMA.R_oeis_a092937_c2_R1_H3_R1.H3 := by
  intro pop tail compare
  obtain ⟨K,ha⟩ := uniform
  refine ⟨0,?_⟩
  filter_upwards [pop,tail,compare K,eventually_gt_atTop (0:ℕ)] with n hp ht hc hn
  have spos : 0 < scale n := by
    have := harmonic_pos (show 100*n ≠ 0 by omega)
    unfold scale
    positivity
  obtain ⟨d,hd⟩ := mode n
  obtain ⟨m,hm⟩ := hp
  have winners (d : ℕ) (hd : ∀ e, W n e ≤ W n d) : 6 ∣ d := by
    have hw : (10:ℚ)^n ≤ scale n * W n d :=
      hm.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hd m) spos.le)
    have wd : 0 < W n d := Nat.pos_of_ne_zero (by
      intro hz
      rw [hz,Nat.cast_zero,mul_zero] at hw
      exact (by positivity : (0:ℚ)<10^n).not_ge hw)
    have ub := upper n d
    have pos : 0 < d * (starts n d).card := by omega
    have dp : 0 < d := Nat.pos_of_ne_zero (by intro h; simp [h] at pos)
    have sp : 0 < (starts n d).card := Nat.pos_of_ne_zero (by intro h; simp [h] at pos)
    have threshold : (10:ℚ)^n ≤ scale n * ((d * (starts n d).card : ℕ) : ℚ) :=
      hw.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast
        (show W n d ≤ d * (starts n d).card by omega)) spos.le)
    have bound : d ≤ n^2 := le_of_not_gt fun he => (ht d he).not_ge threshold
    have ev : Even d := by
      obtain ⟨p,hp⟩ := card_pos.mp sp
      obtain ⟨h,a,b,_⟩ := mem_filter.mp hp
      have := (mem_Icc.mp h).1
      obtain ⟨i,hi⟩ := a.odd_of_ne_two (by omega)
      obtain ⟨j,hj⟩ := b.odd_of_ne_two (by omega)
      exact ⟨j-i,by omega⟩
    by_contra he
    have h2 := even_iff_two_dvd.mp ev
    obtain ⟨e,he6,hi,hs⟩ := ha d dp ev (by omega)
    have ee : Even e := even_iff_two_dvd.mpr (by omega)
    have hit := hc d e dp bound ev ee threshold hi hs
    have h₃ := lower n e ee
    have h₄ := hd e
    omega

  have h6 := winners d hd
  intro a _ _ hbad
  change ∃ e, 6 ∣ e ∧ (W n a < W n e ∨ (W n a = W n e ∧ e < a))
  refine ⟨d,h6,.inl (lt_of_le_of_ne (hd a) ?_)⟩
  intro eq
  have h6a := winners a (fun e => (hd e).trans_eq eq.symm)
  omega

end OMA.R_oeis_a092937_c2_R1_H3_R1_H3_R1


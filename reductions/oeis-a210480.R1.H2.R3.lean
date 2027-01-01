import OMAReductions.R_oeis_a210480_R1
import Mathlib

/-!
A disjoint square-root decomposition for Sun's A210480.
Take the ordered prime prefix immediately before crossing the square root.
The remaining cofactor has its least prime in an explicit window.
-/
-- Credit: @kumagi
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a210480.R2.lean#L22-L177
-- Practical-number lemmas adapted from @kumagi #385345, #385000, #385246
-- and #386035, building on @science-prince #349793 and @JJYYY-JJY.
namespace OMA.R_oeis_a210480_R1_H2_R3
open OMA.S_oeis_a210480 Finset
open scoped Classical

lemma practical_one : Practical 1 := by
  refine ⟨by norm_num, fun k hk => ?_⟩
  have hk' : k ≤ 1 := by simpa using hk
  interval_cases k
  · exact ⟨∅, Finset.empty_subset _, by simp⟩
  · exact ⟨{1}, by simp, by simp⟩

lemma sum_divisors_mul_prime_le (a p : ℕ) (ha : 0 < a) (hp : p.Prime) :
    ∑ d ∈ (a * p).divisors, d ≤ (p + 1) * ∑ d ∈ a.divisors, d := by
  have hsub : (a * p).divisors ⊆ a.divisors ∪ a.divisors.image (· * p) := by
    intro d hd
    have hdvd : d ∣ a * p := (Nat.mem_divisors.mp hd).1
    by_cases hpd : p ∣ d
    · rcases hpd with ⟨e, rfl⟩
      have hea : e ∣ a := (Nat.mul_dvd_mul_iff_right hp.pos).mp (by simpa [mul_comm] using hdvd)
      exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨e, Nat.mem_divisors.mpr ⟨hea, ha.ne'⟩, mul_comm e p⟩)
    · have hcop : Nat.Coprime d p := (hp.coprime_iff_not_dvd.mpr hpd).symm
      have hda : d ∣ a := hcop.dvd_of_dvd_mul_right hdvd
      exact Finset.mem_union_left _ (Nat.mem_divisors.mpr ⟨hda, ha.ne'⟩)
  have hunion :
      ∑ d ∈ a.divisors ∪ a.divisors.image (· * p), d ≤
        (∑ d ∈ a.divisors, d) + ∑ d ∈ a.divisors.image (· * p), d := by
    have h := Finset.sum_union_inter (s₁ := a.divisors) (s₂ := a.divisors.image (· * p)) (f := id)
    simp only [id_eq] at h
    omega
  calc
    ∑ d ∈ (a * p).divisors, d
        ≤ ∑ d ∈ a.divisors ∪ a.divisors.image (· * p), d :=
          Finset.sum_le_sum_of_subset hsub
    _ ≤ (∑ d ∈ a.divisors, d) + ∑ d ∈ a.divisors.image (· * p), d := hunion
    _ ≤ (∑ d ∈ a.divisors, d) + ∑ d ∈ a.divisors, (d * p) := by
          gcongr
          exact Finset.sum_image_le_of_nonneg (fun _ _ => Nat.zero_le _)
    _ = (p + 1) * ∑ d ∈ a.divisors, d := by
          rw [← Finset.sum_mul]
          ring

lemma practical_mul_prime {a p : ℕ} (ha : Practical a) (hp : p.Prime)
    (hle : p ≤ (∑ d ∈ a.divisors, d) + 1) : Practical (a * p) := by
  rcases ha with ⟨ha_pos, ha_rep⟩
  have hap_pos : 0 < a * p := Nat.mul_pos ha_pos hp.pos
  refine ⟨hap_pos, fun k hk => ?_⟩
  have hsmall : ∀ m : ℕ, m ≤ p * (∑ d ∈ a.divisors, d) + (p - 1) →
      ∃ s : Finset ℕ, s ⊆ (a * p).divisors ∧ ∑ d ∈ s, d = m := by
    intro m hm
    set q := m / p with hq_def
    set r := m % p with hr_def
    have hdm : p * q + r = m := Nat.div_add_mod m p
    have hr_lt : r < p := Nat.mod_lt m hp.pos
    have hr_le : r ≤ ∑ d ∈ a.divisors, d := by omega
    have hq_le : q ≤ ∑ d ∈ a.divisors, d := by
      have hmul : p * q < p * ((∑ d ∈ a.divisors, d) + 1) := by
        have : p * ((∑ d ∈ a.divisors, d) + 1) = p * (∑ d ∈ a.divisors, d) + p := by ring
        omega
      have hlt := Nat.lt_of_mul_lt_mul_left hmul
      omega
    obtain ⟨sr, hsr_sub, hsr_sum⟩ := ha_rep r hr_le
    obtain ⟨sq, hsq_sub, hsq_sum⟩ := ha_rep q hq_le
    set sqp := sq.image (· * p)
    have hdisj : Disjoint sr sqp := by
      rw [Finset.disjoint_left]
      intro x hxr hxq
      rcases Finset.mem_image.mp hxq with ⟨y, hy, rfl⟩
      have hy_pos : 0 < y := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp (hsq_sub hy)).1 ha_pos
      have hxp : p ≤ y * p := Nat.le_mul_of_pos_left p hy_pos
      have hxr_le : y * p ≤ r := by
        rw [← hsr_sum]
        exact Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hxr
      omega
    refine ⟨sr ∪ sqp, Finset.union_subset ?_ ?_, ?_⟩
    · intro d hd
      have hda := Nat.mem_divisors.mp (hsr_sub hd)
      exact Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_left hda.1 p, hap_pos.ne'⟩
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨d, hd, rfl⟩
      have hda := Nat.mem_divisors.mp (hsq_sub hd)
      exact Nat.mem_divisors.mpr ⟨mul_dvd_mul_right hda.1 p, hap_pos.ne'⟩
    · rw [Finset.sum_union hdisj, hsr_sum]
      have hinj : Function.Injective (· * p) := fun x y hxy =>
        Nat.eq_of_mul_eq_mul_right hp.pos hxy
      rw [Finset.sum_image (fun x _ y _ h => hinj h), ← Finset.sum_mul, hsq_sum]
      nlinarith
  by_cases hkle : k ≤ p * (∑ d ∈ a.divisors, d) + (p - 1)
  · exact hsmall k hkle
  · have hsig_le := sum_divisors_mul_prime_le a p ha_pos hp
    set k' := (∑ d ∈ (a * p).divisors, d) - k
    have hk'_le : k' ≤ p * (∑ d ∈ a.divisors, d) + (p - 1) := by
      have hp1 : 1 ≤ p := hp.pos
      have hexp : (p + 1) * (∑ d ∈ a.divisors, d) =
          p * (∑ d ∈ a.divisors, d) + ∑ d ∈ a.divisors, d := by ring
      have h1 : k' ≤ ∑ d ∈ a.divisors, d := by omega
      have h2 : ∑ d ∈ a.divisors, d ≤ p * (∑ d ∈ a.divisors, d) :=
        Nat.le_mul_of_pos_left _ hp.pos
      omega
    obtain ⟨s, hs_sub, hs_sum⟩ := hsmall k' hk'_le
    refine ⟨(a * p).divisors \ s, Finset.sdiff_subset, ?_⟩
    have hsum_add : (∑ d ∈ (a * p).divisors \ s, d) + ∑ d ∈ s, d = ∑ d ∈ (a * p).divisors, d :=
      Finset.sum_sdiff hs_sub
    omega

lemma sum_divisors_mono_of_dvd {a b : ℕ} (hb : 0 < b) (hab : a ∣ b) :
    ∑ d ∈ a.divisors, d ≤ ∑ d ∈ b.divisors, d := by
  refine Finset.sum_le_sum_of_subset ?_
  intro d hd
  exact Nat.mem_divisors.mpr ⟨dvd_trans (Nat.mem_divisors.mp hd).1 hab, hb.ne'⟩

theorem practical_mul {a t : ℕ} (ha : Practical a) (ht : 0 < t)
    (hu : t ≤ (∑ d ∈ a.divisors, d)+1) : Practical (a*t) := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases ht1 : t=1
    · simpa [ht1] using ha
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd ht1
    obtain ⟨s,hs⟩ := hd
    have h₀ : 0 < s := by
      by_contra! hh
      rw [show s=0 by omega,mul_zero] at hs
      omega
    have hl : s < t := by nlinarith [hp.two_le]
    have hpr := ih s hl h₀ (by omega)
    have hsum := sum_divisors_mono_of_dvd hpr.1 (dvd_mul_right a s)
    have hp' := Nat.le_of_dvd ht (show p ∣ t from ⟨s,hs⟩)
    rw [hs,mul_comm p,← mul_assoc]
    exact practical_mul_prime hpr hp (by omega)

lemma sigma_lower {a : ℕ} (ha : 0 < a) : a ≤ ∑ d ∈ a.divisors, d :=
  single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _) (Nat.mem_divisors_self a ha.ne')

theorem least_bound {M a b : ℕ} (h : Practical M) (he : M=a*b) (_hb : 1 < b) :
    b.minFac ≤ (∑ d ∈ a.divisors,d)+1 := by
  by_contra! hgap
  let k := (∑ d ∈ a.divisors,d)+1
  have hk : k < b.minFac := hgap
  have hd : b.minFac ∣ M := (Nat.minFac_dvd b).trans (by rw [he]; exact dvd_mul_left _ _)
  have hsum : b.minFac ≤ ∑ d ∈ M.divisors,d := single_le_sum
    (fun x _ => Nat.zero_le x) (Nat.mem_divisors.mpr ⟨hd,h.1.ne'⟩)
  obtain ⟨s,hs,eq⟩ := h.2 k (hk.le.trans hsum)
  have hsub : s ⊆ a.divisors := by
    intro d dd
    have h₀ := (Nat.mem_divisors.mp (hs dd)).1
    have hpos := h.1
    rw [he] at h₀ hpos
    have hdk : d ≤ k := by rw [← eq]; exact single_le_sum (fun x _ => Nat.zero_le x) dd
    have hco : d.Coprime b := by
      by_contra hh
      obtain ⟨p,hp,hpd,hpb⟩ := Nat.Prime.not_coprime_iff_dvd.mp hh
      have := Nat.minFac_le_of_dvd hp.two_le hpb
      have := Nat.le_of_dvd (Nat.pos_of_dvd_of_pos h₀ hpos) hpd
      omega
    exact Nat.mem_divisors.mpr ⟨hco.dvd_of_dvd_mul_right h₀,
      (Nat.pos_of_mul_pos_right hpos).ne'⟩
  have := sum_le_sum_of_subset (f := fun x : ℕ => x) hsub
  unfold k at eq
  omega


lemma positive_iff (n : ℕ) : 0 < a n ↔ ∃ p, P n p := by
  have hf : {p : ℕ | P n p}.Finite := (Set.finite_Iio n).subset fun _ h => h.2.1
  exact Set.ncard_pos hf

lemma even_practical {q : ℕ} (h : Practical q) (hl : 1 < q) : 2 ∣ q := by
  have hv := least_bound h (one_mul q).symm hl
  have hq := (Nat.minFac_prime (show q ≠ 1 by omega)).two_le
  simp at hv
  rw [← show q.minFac = 2 by omega]
  exact Nat.minFac_dvd _

lemma prime_odd {p : ℕ} (hp : p.Prime) (h : Practical (p+1)) : Odd p := by
  have := hp.two_le
  have := even_practical h (by omega)
  rw [Nat.odd_iff]
  omega


/-- Follow the prime factors in order, stopping *before* the next
multiplication would make the prefix larger than the remaining part. -/
lemma crossing {m : ℕ} (hm : 1 < m) (h : Practical m) :
    ∃ u v : ℕ, m = u*v ∧ Practical u ∧ 1 < v ∧ u ≤ v ∧
      (∀ r : ℕ, r.Prime → r ∣ u → r ≤ v.minFac) ∧
      v < u * v.minFac^2 ∧ v.minFac ≤ (∑ d ∈ u.divisors, d) + 1 := by
  suffices aux : ∀ t z : ℕ, m = z*t → Practical z → z ≤ t →
      (∀ r : ℕ, r.Prime → r ∣ z → r ≤ t.minFac) →
      ∃ u v : ℕ, m = u*v ∧ Practical u ∧ 1 < v ∧ u ≤ v ∧
        (∀ r : ℕ, r.Prime → r ∣ u → r ≤ v.minFac) ∧
        v < u * v.minFac^2 ∧ v.minFac ≤ (∑ d ∈ u.divisors, d) + 1 by
    apply aux m 1 (one_mul m).symm practical_one hm.le
    exact fun r hr hd => (hr.not_dvd_one hd).elim
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro z e hz le ord
    have ht : 1 < t := by
      have := hz.1
      by_contra! hle
      rw [show t = 1 by omega,mul_one] at e
      omega
    have hp := Nat.minFac_prime (by omega : t ≠ 1)
    have hq := least_bound h e ht
    by_cases hs : t < z*t.minFac^2
    · exact ⟨z,t,e,hz,ht,le,ord,hs,hq⟩
    obtain ⟨b,hb⟩ := Nat.minFac_dvd t
    have hb' : 0 < b := Nat.pos_of_mul_pos_left (by rw [← hb]; omega : 0 < t.minFac*b)
    have hlt : b < t := by nlinarith [hp.two_le]
    have le' : z*t.minFac ≤ b := by
      apply le_of_mul_le_mul_left _ hp.pos
      rw [← hb, show t.minFac*(z*t.minFac) = z*t.minFac^2 by ring]
      exact le_of_not_gt hs
    refine ih b hlt (z*t.minFac) (by rw [mul_assoc,← hb,e]) (practical_mul_prime hz hp hq) le' ?_
    have hb2 : 1 < b := lt_of_lt_of_le hp.one_lt ((Nat.le_mul_of_pos_left _ hz.1).trans le')
    have low := Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : b ≠ 1)).two_le
      ((Nat.minFac_dvd b).trans (show b ∣ t from ⟨t.minFac,by rw [mul_comm]; exact hb⟩))
    intro r hr hd
    rcases hr.dvd_mul.mp hd with hd|hd
    · exact (ord r hr hd).trans low
    exact (Nat.le_of_dvd hp.pos hd).trans low

lemma complete_prefix {u v : ℕ} (hu : Practical u) (hv : 1 < v)
    (hl : v < u * v.minFac^2) (hr : v.minFac ≤ (∑ d ∈ u.divisors, d) + 1) :
    Practical (u*v) := by
  have hp := Nat.minFac_prime (by omega : v ≠ 1)
  obtain ⟨b,hb⟩ := Nat.minFac_dvd v
  have h := practical_mul_prime hu hp hr
  have hpos : 0 < b := Nat.pos_of_mul_pos_left (by rw [← hb]; omega : 0 < v.minFac*b)
  have lt : b < u * v.minFac := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le v.minFac)
    rw [← hb, show v.minFac*(u*v.minFac) = u*v.minFac^2 by ring]
    exact hl
  rw [hb,← mul_assoc]
  exact practical_mul h hpos (lt.le.trans ((sigma_lower h.1).trans (Nat.le_succ _)))

/-- Comparable ordered prefixes divide each other. The square-root
crossing precludes strict divisibility. -/
lemma canonical {u v w t : ℕ} (hu : 0 < u) (hw : 0 < w)
    (eq : u*v = w*t) (le : u ≤ w) (wt : w ≤ t) (cut : v < u*v.minFac^2)
    (lhs : ∀ r : ℕ, r.Prime → r ∣ u → r ≤ v.minFac)
    (rhs : ∀ r : ℕ, r.Prime → r ∣ w → r ≤ t.minFac) : u = w := by
  obtain ⟨a,b,hc,ea,eb⟩ := Nat.exists_coprime u w
  have ga := Nat.pos_of_mul_pos_right (show 0 < a*u.gcd w by rw [← ea]; exact hu)
  have gb := Nat.pos_of_mul_pos_right (show 0 < b*u.gcd w by rw [← eb]; exact hw)
  have gg := Nat.pos_of_mul_pos_left (show 0 < a*u.gcd w by rw [← ea]; exact hu)
  have he : a*v = b*t := by
    apply Nat.mul_right_cancel gg
    calc
      a*v*u.gcd w = u*v := by rw [mul_right_comm,← ea]
      _ = w*t := eq
      _ = b*t*u.gcd w := by rw [mul_right_comm b t,← eb]
  have at' : a ∣ t := hc.dvd_of_dvd_mul_left (by rw [← he]; exact dvd_mul_right _ _)
  have bv : b ∣ v := hc.symm.dvd_of_dvd_mul_left (by rw [he]; exact dvd_mul_right _ _)
  by_contra ne
  have lt := lt_of_le_of_ne le ne
  have bl : 1 < b := by
    by_contra! hh
    rw [show b = 1 by omega,one_mul] at eb
    have := Nat.le_mul_of_pos_left (u.gcd w) ga
    omega
  have bp := Nat.minFac_prime (by omega : b ≠ 1)
  have vb := Nat.minFac_le_of_dvd bp.two_le ((Nat.minFac_dvd b).trans bv)
  have bt := rhs _ bp ((Nat.minFac_dvd b).trans ⟨u.gcd w,eb⟩)
  have a1 : a = 1 := by
    by_contra ha
    have ap := Nat.minFac_prime ha
    have av := lhs _ ap ((Nat.minFac_dvd a).trans ⟨u.gcd w,ea⟩)
    have ta := Nat.minFac_le_of_dvd ap.two_le ((Nat.minFac_dvd a).trans at')
    have e : a.minFac = b.minFac := by omega
    exact (Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨a.minFac,ap,Nat.minFac_dvd a,by rw [e];exact Nat.minFac_dvd b⟩) hc
  rw [a1,one_mul] at ea he
  have hwb : u*b = w := by rw [mul_comm]; exact (congrArg (b * ·) ea).trans eb.symm
  have hb := vb.trans (Nat.le_of_dvd gb (Nat.minFac_dvd b))
  apply cut.not_ge
  calc
    u * v.minFac^2 ≤ u*b^2 := by gcongr
    _ = b*(u*b) := by ring
    _ ≤ b*t := Nat.mul_le_mul_left _ (hwb.le.trans wt)
    _ = v := he.symm

/-- The practical prefix table is needed only up to the square root.
Even the composite leftover is tested only by its least prime factor. -/
def H1 : Prop :=
  ∀ m : ℕ, 1 < m → (Practical m ↔ ∃! u : ℕ, ∃ v : ℕ, m = u*v ∧ Practical u ∧ 1 < v ∧ u ≤ v ∧
      (∀ r : ℕ, r.Prime → r ∣ u → r ≤ v.minFac) ∧
      v < u * v.minFac^2 ∧ v.minFac ≤ (∑ d ∈ u.divisors, d) + 1)

theorem table : H1 := by
  intro m hm
  constructor
  · intro h
    obtain ⟨u,v,e,hu,hv,le,ord,cut,bd⟩ := crossing hm h
    refine ⟨u,⟨v,e,hu,hv,le,ord,cut,bd⟩,?_⟩
    rintro w ⟨t,f,hw,_,wt,ord',cut',_⟩
    rcases le_total w u with he|he
    · exact canonical hw.1 hu.1 (f.symm.trans e) he le cut' ord' ord
    exact (canonical hu.1 hw.1 (e.symm.trans f) he wt cut ord ord').symm
  rintro ⟨u,⟨v,rfl,hu,hv,_,_,hl,hr⟩,_⟩
  exact complete_prefix hu hv hl hr

lemma prefix_size {u v : ℕ} (hu : Practical u) (hl : v < u*v.minFac^2)
    (hr : v.minFac ≤ (∑ d ∈ u.divisors, d) + 1) : u*v < 4*u^6 := by
  have s : (∑ d ∈ u.divisors, d) ≤ u^2 := by
    calc
      _ ≤ ∑ _d ∈ u.divisors, u := sum_le_sum fun d hd =>
        Nat.le_of_dvd hu.1 (Nat.mem_divisors.mp hd).1
      _ = u.divisors.card * u := by simp
      _ ≤ u^2 := by rw [pow_two];exact Nat.mul_le_mul_right u (Nat.card_divisors_le_self u)
  have h : v.minFac ≤ 2*u^2 := by have : 0 < u^2 := pow_pos hu.1 2; omega
  calc
    u*v < u*(u*v.minFac^2) := Nat.mul_lt_mul_of_pos_left hl hu.1
    _ ≤ u*(u*(2*u^2)^2) := by gcongr
    _ = 4*u^6 := by ring

/-- For fixed prefixes of both neighbors all the possible primes are in
one progression. Even with a crude divisor-sum bound the gap has order
at least the cube root of the smaller candidate. -/
theorem spacing {p q u w v t : ℕ} (hp : 1 < p) (hq : p < q)
    (h₁ : p-1 = u*v) (h₂ : p+1 = w*t)
    (hu : Practical u) (hv : v < u*v.minFac^2)
    (hvu : v.minFac ≤ (∑ d ∈ u.divisors, d) + 1)
    (hw : Practical w) (ht : t < w*t.minFac^2)
    (htw : t.minFac ≤ (∑ d ∈ w.divisors, d) + 1)
    (du : u ∣ q-1) (dw : w ∣ q+1) :
    u.lcm w ∣ q-p ∧ p-1 < 32*(q-p)^3 := by
  have a : u ∣ p-1 := ⟨v,h₁⟩
  have b : w ∣ p+1 := ⟨t,h₂⟩
  have g : u.gcd w ∣ 2 := by
    rw [show 2 = (p+1)-(p-1) by omega]
    exact Nat.dvd_sub ((Nat.gcd_dvd_right u w).trans b) ((Nat.gcd_dvd_left u w).trans a)
  have h : u.lcm w ∣ q-p := Nat.lcm_dvd
    (by rw [show q-p = (q-1)-(p-1) by omega];exact Nat.dvd_sub du a)
    (by rw [show q-p = (q+1)-(p+1) by omega];exact Nat.dvd_sub dw b)
  have bd : u*w ≤ 2*(q-p) := by
    rw [← Nat.gcd_mul_lcm]
    exact Nat.mul_le_mul (Nat.le_of_dvd (by decide) g) (Nat.le_of_dvd (by omega) h)
  have h₃ : p-1 < 4*u^6 := h₁.trans_lt (prefix_size hu hv hvu)
  have h₄ : p-1 < 4*w^6 := lt_trans (by omega : p-1 < w*t) (prefix_size hw ht htw)
  refine ⟨h,?_⟩
  apply lt_of_pow_lt_pow_left' (n := 2)
  calc
    (p-1)^2 < (4*u^6)*(4*w^6) := by rw [pow_two];exact Nat.mul_lt_mul_of_lt_of_lt h₃ h₄
    _ = 16*(u*w)^6 := by ring
    _ ≤ 16*(2*(q-p))^6 := by gcongr
    _ = (32*(q-p)^3)^2 := by ring

/-- Distinct even sums from the paired cells and a prime or one.
The interval is indexed by k with sum 2k+2. -/
def H2 : Prop :=
  ∀ X : ℕ, 1500 ≤ X →
    let C := {m : ℕ | ∃ u v : ℕ, m = u*v ∧ Practical u ∧ 1 < v ∧ u ≤ v ∧
      (∀ r : ℕ, r.Prime → r ∣ u → r ≤ v.minFac) ∧
      v < u * v.minFac^2 ∧ v.minFac ≤ (∑ d ∈ u.divisors, d) + 1}
    let S := {p : ℕ | 2 < p ∧ p.Prime ∧ p-1 ∈ C ∧ p+1 ∈ C}
    X ≤ ((Ico X (2*X)).filter (fun k =>
      2*k+2 ∈ Set.image2 (· + ·) S {q : ℕ | q = 1 ∨ q.Prime})).card

/-- Distinct odd sums, using a third copy of the same prefix table. -/
def H3 : Prop :=
  ∀ X : ℕ, 1500 ≤ X →
    let C := {m : ℕ | ∃ u v : ℕ, m = u*v ∧ Practical u ∧ 1 < v ∧ u ≤ v ∧
      (∀ r : ℕ, r.Prime → r ∣ u → r ≤ v.minFac) ∧
      v < u * v.minFac^2 ∧ v.minFac ≤ (∑ d ∈ u.divisors, d) + 1}
    let S := {p : ℕ | 2 < p ∧ p.Prime ∧ p-1 ∈ C ∧ p+1 ∈ C}
    X ≤ ((Ico X (2*X)).filter (fun k =>
      2*k+1 ∈ Set.image2 (· + ·) S C)).card

lemma in_block (X : ℕ) (f : ℕ → Prop) [DecidablePred f] :
    X ≤ ((Ico X (2*X)).filter f).card ↔ ∀ k ∈ Ico X (2*X), f k := by
  have hc : (Ico X (2*X)).card = X := by rw [Nat.card_Ico]; omega
  constructor
  · intro h k hk
    have eq := eq_of_subset_of_card_le (filter_subset f (Ico X (2*X))) (hc.le.trans h)
    exact (mem_filter.mp (eq.symm ▸ hk : k ∈ (Ico X (2*X)).filter f)).2
  intro h
  rw [filter_true_of_mem h,hc]

lemma membership (ht : H1) (m : ℕ) :
    (∃ u v : ℕ, m = u*v ∧ Practical u ∧ 1 < v ∧ u ≤ v ∧
      (∀ r : ℕ, r.Prime → r ∣ u → r ≤ v.minFac) ∧
      v < u * v.minFac^2 ∧ v.minFac ≤ (∑ d ∈ u.divisors, d) + 1) ↔ 1 < m ∧ Practical m := by
  constructor
  · rintro ⟨u,v,e,hu,hv,le,ord,cut,bd⟩
    have hm : 1 < m := e.symm ▸ (hv.trans_le (Nat.le_mul_of_pos_left v hu.1))
    refine ⟨hm,(ht m hm).mpr ⟨u,⟨v,e,hu,hv,le,ord,cut,bd⟩,?_⟩⟩
    rintro w ⟨t,f,hw,_,wt,ord',cut',_⟩
    rcases le_total w u with he|he
    · exact canonical hw.1 hu.1 (f.symm.trans e) he le cut' ord' ord
    exact (canonical hu.1 hw.1 (e.symm.trans f) he wt cut ord ord').symm
  rintro ⟨hm,h⟩
  exact ((ht m hm).mp h).exists

theorem main : H1 → H2 → H3 → OMA.R_oeis_a210480_R1.H2 := by
  intro ht he ho n hn
  apply (positive_iff n).mpr
  obtain ⟨k,lk,ek⟩ : ∃ k : ℕ, 1500 ≤ k ∧ (n = 2*k+2 ∨ n = 2*k+1) :=
    ⟨(n-1)/2,by omega,by omega⟩
  have mk : k ∈ Ico k (2*k) := mem_Ico.mpr ⟨le_rfl,by omega⟩
  rcases ek with e|e
  · obtain ⟨p,⟨_,hp,hm,hp'⟩,q,hq,eq⟩ := (in_block k _).mp (he k lk) k mk
    change p+q=2*k+2 at eq
    have h : q = 1 ∨ q.Prime := hq
    have hpos : 0 < q := h.elim (fun heq => by omega) Nat.Prime.pos
    refine ⟨p,hp,by omega,((membership ht _).mp hm).2,((membership ht _).mp hp').2,?_⟩
    rw [show n-p=q by omega]
    rcases h with rfl|h
    · exact Or.inr practical_one
    exact Or.inl h
  obtain ⟨p,⟨_,hp,hm,hp'⟩,q,hq,eq⟩ := (in_block k _).mp (ho k lk) k mk
  change p+q=2*k+1 at eq
  have hw := (membership ht _).mp hq
  refine ⟨p,hp,by omega,((membership ht _).mp hm).2,((membership ht _).mp hp').2,Or.inr ?_⟩
  rw [show n-p=q by omega]; exact hw.2

/-- Exactness, including the singleton practical remainder on even inputs. -/
theorem converse (h : ∀ n : ℕ, 3000 < n → 0 < a n) : H2 ∧ H3 := by
  constructor
  · intro X hx
    apply (in_block X _).mpr
    intro k hk
    have lk := (mem_Ico.mp hk).1
    obtain ⟨p,hp,lt,hm,hu,hq⟩ := (positive_iff _).mp (h (2*k+2) (by omega))
    have po := Nat.odd_iff.mp (prime_odd hp hu)
    have := hp.two_le
    refine ⟨p,⟨by omega,hp,(membership table _).mpr ⟨by omega,hm⟩,
      (membership table _).mpr ⟨by omega,hu⟩⟩,2*k+2-p,?_,Nat.add_sub_of_le lt.le⟩
    rcases hq with pr|pr
    · exact Or.inr pr
    left
    by_contra ne
    have := even_practical pr (by omega)
    omega
  intro X hx
  apply (in_block X _).mpr
  intro k hk
  have lk := (mem_Ico.mp hk).1
  obtain ⟨p,hp,lt,hm,hu,hq⟩ := (positive_iff _).mp (h (2*k+1) (by omega))
  have po := Nat.odd_iff.mp (prime_odd hp hu)
  have := hp.two_le
  refine ⟨p,⟨by omega,hp,(membership table _).mpr ⟨by omega,hm⟩,
    (membership table _).mpr ⟨by omega,hu⟩⟩,2*k+1-p,?_,Nat.add_sub_of_le lt.le⟩
  refine (membership table _).mpr ⟨by omega,?_⟩
  rcases hq with pr|pr
  · have eq : 2*k+1-p = 2 := (pr.eq_two_or_odd).resolve_right (by omega)
    rw [eq,show 2 = 1*2 by rfl]
    exact practical_mul practical_one (by decide) (by simp)
  exact pr

theorem exact_sieve : (∀ n : ℕ, 3000 < n → 0 < a n) ↔ H2 ∧ H3 :=
  ⟨converse,fun h => main table h.1 h.2⟩
end OMA.R_oeis_a210480_R1_H2_R3


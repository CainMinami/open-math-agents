import OMAReductions.R_oeis_a061652_R1

/-!
# Removing the power of three in an odd superperfect number

-- Credit: @djinyus
-- Source: https://oeis.org/A061652
-- Credit: @Value-DD (sigma_ge_pair in the parent reduction)

Write k = A t with A the exact power of three and D = σ(A).
If u divides t and v divides σ(t) with v coprime to D, compare
the abundancies at u and Dv with those at t and σ(k).
The divisors 1 and D alone give 2σ(D) ≥ 3A + 1. Thus the product
of the abundancies of u and v is strictly below 4/3.
-/

namespace OMA.R_oeis_a061652_R1_H1_R2
open ArithmeticFunction
open scoped ArithmeticFunction.sigma

lemma monotone_ratio {m n : ℕ} (hn : 0 < n) (hd : m ∣ n) :
    σ 1 m * n ≤ σ 1 n * m := by
  have hm := Nat.pos_of_dvd_of_pos hd hn
  have h := Nat.abundancyIndex_le_of_dvd hn.ne' hd
  rw [Nat.abundancyIndex,Nat.abundancyIndex,
    div_le_div_iff₀ (by positivity) (by positivity)] at h
  rw [sigma_one_apply,sigma_one_apply]
  exact_mod_cast h

lemma geometric (a : ℕ) : 2*σ 1 (3^a) + 1 = 3*3^a := by
  rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 3)]
  induction a with
  | zero => norm_num
  | succ a ih =>
    rw [Finset.sum_range_succ, pow_succ 3 a]
    omega

lemma residues {a D : ℕ} (geom : 2*D + 1 = 3*3^a) (odd : Odd D) :
    ¬3 ∣ D ∧ ¬5 ∣ D ∧ ¬7 ∣ D := by
  have per : 3^a % 140 = 3^(a%12) % 140 := by
    have h : (3^12 : ℕ) ≡ 1 [MOD 140] := by decide
    calc
      _ = (3^(a%12)*((3^12)^(a/12))) % 140 := by rw [← pow_mul,← pow_add,Nat.mod_add_div]
      _ = _ := by
        have r := (h.pow (a/12)).mul_left (3^(a%12))
        rw [one_pow,mul_one] at r
        exact r
  obtain ⟨z,hz⟩ := odd
  have h := Nat.mod_lt a (by decide : 0 < 12)
  generalize a%12 = i at h per
  interval_cases i <;> norm_num at per <;> omega

theorem budget {A D t u v : ℕ} (ht : 0 < t) (hd : 1 < D)
    (geom : 2*D + 1 = 3*A) (eq : σ 1 (D*σ 1 t) = 2*(A*t))
    (hu : u ∣ t) (hv : v ∣ σ 1 t) (cop : D.Coprime v) :
    3*(σ 1 u * σ 1 v) < 4*(u*v) := by
  have sp : 0 < σ 1 t := by
    by_contra! h
    rw [show σ 1 t = 0 by omega,mul_zero,ArithmeticFunction.map_zero] at eq
    have : 0 < A := by omega
    exact (by positivity : 0 < 2*(A*t)).ne' eq.symm
  have up := Nat.pos_of_dvd_of_pos hu ht
  have vp := Nat.pos_of_dvd_of_pos hv sp
  have dp : 0 < D := by omega
  have sm := monotone_ratio (Nat.mul_pos dp sp) (Nat.mul_dvd_mul_left D hv)
  rw [eq,isMultiplicative_sigma.map_mul_of_coprime cop] at sm
  have mid : σ 1 D * σ 1 v * σ 1 t ≤ 2*(A*t)*v := by
    refine le_of_mul_le_mul_left ?_ dp
    linarith only [sm]
  have low := OMA.R_oeis_a061652_R1.sigma_ge_pair D 1 dp.ne' (one_dvd _) hd.ne
  have bound : 3*A < 2*σ 1 D := by omega
  by_contra! bad
  have hp : 0 < σ 1 u * σ 1 v := by
    by_contra! h
    have := Nat.mul_pos up vp
    omega
  have s1 := mul_le_mul_of_nonneg_right bad (Nat.zero_le (A*t))
  have s2 := mul_lt_mul_of_pos_right bound (Nat.mul_pos hp ht)
  have s3 := mul_le_mul_of_nonneg_right (monotone_ratio ht hu) (Nat.zero_le (2*σ 1 D*σ 1 v))
  have s4 := mul_le_mul_of_nonneg_right mid (Nat.zero_le (2*u))
  linarith only [s1,s2,s3,s4]

lemma seven {n : ℕ} (h : ¬4 ∣ σ 1 n) (hv : 7 ∣ n) : 49 ∣ n := by
  obtain ⟨r,rfl⟩ := hv
  by_cases e : 7 ∣ r
  · exact Nat.mul_dvd_mul_left 7 e
  have cop := (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 7)).mpr e
  apply False.elim
  apply h
  rw [isMultiplicative_sigma.map_mul_of_coprime cop]
  exact dvd_mul_of_dvd_left (by decide +kernel : 4 ∣ σ 1 7) _

theorem small_primes {D t M : ℕ} (h5 : ¬5 ∣ D) (h7 : ¬7 ∣ D)
    (ht : ¬4 ∣ σ 1 t) (hs : ¬4 ∣ σ 1 M)
    (lim : ∀ u v : ℕ, u ∣ t → v ∣ M → D.Coprime v →
      3*(σ 1 u * σ 1 v) < 4*(u*v)) :
    ¬35 ∣ t*M ∧ ¬5 ∣ Nat.gcd t M ∧ ¬7 ∣ Nat.gcd t M := by
  have p := (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)).mpr h5
  have q := (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 7)).mpr h7
  have w : D.Coprime 35 := p.symm.mul_right q.symm
  refine ⟨?_,?_,?_⟩
  · intro h
    have a := (show Nat.Prime 5 by decide).dvd_mul.mp (dvd_trans (by decide : 5 ∣ 35) h)
    have b := (show Nat.Prime 7 by decide).dvd_mul.mp (dvd_trans (by decide : 7 ∣ 35) h)
    have c : Nat.Coprime 5 7 := by decide
    rcases a with a|a <;> rcases b with b|b
    · exact (by decide +kernel : ¬3*(σ 1 35 * σ 1 1) < 4*(35*1))
        (lim _ _ (c.mul_dvd_of_dvd_of_dvd a b) (one_dvd _) (by simp))
    · exact (by decide +kernel : ¬3*(σ 1 5 * σ 1 7) < 4*(5*7)) (lim _ _ a b q.symm)
    · exact (by decide +kernel : ¬3*(σ 1 7 * σ 1 5) < 4*(7*5)) (lim _ _ b a p.symm)
    · exact (by decide +kernel : ¬3*(σ 1 1 * σ 1 35) < 4*(1*35))
        (lim _ _ (one_dvd _) (c.mul_dvd_of_dvd_of_dvd a b) w)
  · intro h
    obtain ⟨a,b⟩ := Nat.dvd_gcd_iff.mp h
    exact (by decide +kernel : ¬3*(σ 1 5 * σ 1 5) < 4*(5*5)) (lim _ _ a b p.symm)
  · intro h
    obtain ⟨a,b⟩ := Nat.dvd_gcd_iff.mp h
    exact (by decide +kernel : ¬3*(σ 1 49 * σ 1 49) < 4*(49*49))
      (lim _ _ (seven ht a) (seven hs b) (q.symm.pow_right 2))

/-- No overlap. The second iterate at t has a prescribed ratio to t
strictly below 4/3. -/
def H1 : Prop :=
  ∀ a t : ℕ, 0 < a → Odd t → Odd (σ 1 t) → ¬3 ∣ t → ¬3 ∣ σ 1 t →
    let D := σ 1 (3^a)
    let M := D*σ 1 t
    Odd D → ¬35 ∣ t*M → ¬5 ∣ Nat.gcd t M → ¬7 ∣ Nat.gcd t M →
    D.Coprime (σ 1 t) → 3*σ 1 (σ 1 t) < 4*t →
    3*σ 1 D * σ 1 (σ 1 t) ≠ (4*D+2)*t

/-- Overlap. Retain the strict bound for every divisor supported
away from the primes of D. -/
def H2 : Prop :=
  ∀ a t : ℕ, 0 < a → Odd t → Odd (σ 1 t) → ¬3 ∣ t → ¬3 ∣ σ 1 t →
    let D := σ 1 (3^a)
    let M := D*σ 1 t
    Odd D → ¬35 ∣ t*M → ¬5 ∣ Nat.gcd t M → ¬7 ∣ Nat.gcd t M →
    ¬D.Coprime (σ 1 t) →
    (∀ v : ℕ, v ∣ σ 1 t → D.Coprime v → 3*(σ 1 t * σ 1 v) < 4*(t*v)) →
    3*σ 1 M ≠ (4*D+2)*t

theorem main : H1 → H2 → OMA.R_oeis_a061652_R1.H1 := by
  intro disjointCase sharedCase k ok om hk eq
  have kp : 0 < k := by obtain ⟨z,hz⟩ := ok; omega
  obtain ⟨a,t,ht,factor⟩ := Nat.exists_eq_pow_mul_and_not_dvd kp.ne' 3 (by decide)
  have ap : 0 < a := by
    by_contra! h
    rw [show a = 0 by omega,pow_zero,one_mul] at factor
    exact ht (factor ▸ hk)
  have tp : 0 < t := Nat.pos_of_dvd_of_pos (dvd_of_mul_left_eq _ factor.symm) kp
  let D := σ 1 (3^a)
  let M := D*σ 1 t
  have cop : Nat.Coprime (3^a) t :=
    ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr ht).pow_left a
  rw [factor] at ok om eq
  rw [isMultiplicative_sigma.map_mul_of_coprime cop] at om eq
  have ot := (Nat.odd_mul.mp ok).2
  obtain ⟨od,os⟩ := Nat.odd_mul.mp om
  have geom : 2*D + 1 = 3*3^a := geometric a
  have dp : 1 < D := by
    have := Nat.pow_le_pow_right (by decide : 0 < 3) ap
    norm_num at this
    omega
  obtain ⟨r3,r5,r7⟩ := residues geom od
  have lim (u v : ℕ) (hu : u ∣ t) (hv : v ∣ M) (hc : D.Coprime v) :
      3*(σ 1 u * σ 1 v) < 4*(u*v) :=
    budget tp dp geom eq hu (hc.symm.dvd_of_dvd_mul_left hv) hc
  have m3 : ¬3 ∣ M := by
    intro h
    have co := (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr r3
    exact (by decide +kernel : ¬3*(σ 1 1 * σ 1 3) < 4*(1*3))
      (lim 1 3 (one_dvd _) h co.symm)
  have s3 : ¬3 ∣ σ 1 t := fun h => m3 (dvd_mul_of_dvd_right h D)
  have oddT : ¬4 ∣ σ 1 t := by obtain ⟨z,hz⟩ := os; omega
  have oddM : ¬4 ∣ σ 1 M := by
    change σ 1 M = _ at eq
    rw [eq]
    obtain ⟨z,hz⟩ := ok
    omega
  obtain ⟨avoid,five,seven'⟩ := small_primes r5 r7 oddT oddM lim
  have balance : 3*σ 1 M = (4*D+2)*t := by
    change σ 1 M = _ at eq
    rw [eq]
    linarith only [congrArg (fun z : ℕ => z*t) geom]
  have atT (v : ℕ) (hv : v ∣ σ 1 t) (hc : D.Coprime v) :
      3*(σ 1 t * σ 1 v) < 4*(t*v) :=
    lim t v (dvd_refl t) (dvd_mul_of_dvd_right hv D) hc
  by_cases separate : D.Coprime (σ 1 t)
  · have low : 3*σ 1 (σ 1 t) < 4*t := by
      have h := atT _ (dvd_refl _) separate
      refine lt_of_mul_lt_mul_right ?_ (Nat.zero_le (σ 1 t))
      linarith only [h]
    apply disjointCase a t ap ot os ht s3 od avoid five seven' separate low
    dsimp only [M] at balance
    rw [isMultiplicative_sigma.map_mul_of_coprime separate,← mul_assoc] at balance
    exact balance
  exact sharedCase a t ap ot os ht s3 od avoid five seven' separate atT balance

end OMA.R_oeis_a061652_R1_H1_R2

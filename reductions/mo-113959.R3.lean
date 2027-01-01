import OMAStatements.S_mo_113959
import Mathlib

-- Credit: @kumagi
-- Source: https://mathoverflow.net/questions/113959/a-function-whose-fixed-points-are-the-primes

/-!
The MathOverflow discussion considers injectivity of the infinite least-factor code.
Here we use a finite gap estimate. A shared prefix of k symbols forces distinct odd
inputs to be separated by at least (5/3)^k, even after removing powers of two
from the difference. This gives a collision test on a single finite orbit prefix.
-/

namespace OMA.R_mo_113959_R3
open OMA.S_mo_113959 Function


/-- Separation of distinct odd seeds with a common least-factor word. -/
def H1 : Prop := ∀ a b k : ℕ, 2 ≤ a → a < b → Odd a → Odd b →
  (∀ i < k, (f^[i] a).minFac = (f^[i] b).minFac) → 5^k ≤ 3^k * (b-a)

/-- A finite repetition test at arbitrarily large scales. Blocks may overlap. -/
def H2 : Prop := ∀ n : ℕ, 2 ≤ n → Odd n → ∀ R : ℕ, ∃ r ≥ R,
  ∃ i j : ℕ, i < j ∧ j ≤ 5*r ∧
    ∀ s < 3*r, (f^[s+i] n).minFac = (f^[s+j] n).minFac

lemma step_le {n : ℕ} (hn : 2 ≤ n) : n ≤ f n := by
  have := Nat.div_pos (Nat.minFac_le (by omega : 0 < n)) (Nat.minFac_pos n)
  unfold f
  omega

lemma fixed_prime {n : ℕ} (hn : 2 ≤ n) (he : f n = n) : n.Prime := by
  unfold f at he
  have hq : n / n.minFac = 1 := by omega
  have h := Nat.div_mul_cancel (Nat.minFac_dvd n)
  rw [hq, one_mul] at h
  exact Nat.prime_def_minFac.mpr ⟨hn,h⟩

lemma odd_factor {n : ℕ} (hn : 2 ≤ n) (ho : Odd n) : 3 ≤ n.minFac := by
  have := (Nat.minFac_prime (show n ≠ 1 by omega)).two_le
  have hne : n.minFac ≠ 2 := fun h => ho.not_two_dvd_nat ((Nat.minFac_eq_two_iff n).mp h)
  omega

lemma odd_step {n : ℕ} (ho : Odd n) : Odd (f n) := by
  have hd : n / n.minFac ∣ n := ⟨n.minFac, (Nat.div_mul_cancel (Nat.minFac_dvd n)).symm⟩
  obtain ⟨a,ha⟩ := ho.of_dvd_nat hd
  obtain ⟨b,hb⟩ := ho
  unfold f
  exact ⟨a+b, by omega⟩

lemma affine_step {n p : ℕ} (hn : 2 ≤ n) (h : n.minFac = p) :
    p * (f n + 1) = (p+1) * n := by
  subst p
  have hq : f n + 1 = n + n / n.minFac :=
    Nat.sub_add_cancel ((show 1 ≤ n by omega).trans (Nat.le_add_right _ _))
  rw [hq, Nat.mul_add, Nat.mul_div_cancel' (Nat.minFac_dvd n), Nat.add_mul, one_mul]

/-- Strip powers of two from the input difference. The residual factor shrinks by
at least 5/3 per shared symbol. For p = 3 we can strip two powers at once. -/
lemma shrink {a b t d : ℕ} (ha : 2 ≤ a) (hb : a < b) (hoa : Odd a)
    (hp : a.minFac = b.minFac) (hd : b-a = 2^t*d) :
    f a < f b ∧ ∃ u e : ℕ, f b - f a = 2^u*e ∧ 5*e ≤ 3*d := by
  let p := a.minFac
  have hp3 : 3 ≤ p := odd_factor ha hoa
  have hpr : p.Prime := Nat.minFac_prime (by omega : a ≠ 1)
  have hdv : p ∣ b-a :=
    Nat.dvd_sub (show a.minFac ∣ b by rw [hp]; exact Nat.minFac_dvd b) (Nat.minFac_dvd a)
  have hpd : p ∣ d := by
    rw [hd] at hdv
    refine (hpr.dvd_mul.mp hdv).resolve_left ?_
    intro h
    have := Nat.le_of_dvd (by decide : 0 < 2) (hpr.dvd_of_dvd_pow h)
    omega
  obtain ⟨q,rfl⟩ := hpd
  have hab : b = a + 2^t * (p*q) := by omega
  have hfa : p * (f a + 1) = (p+1)*a := affine_step ha rfl
  have hfb : p * (f b + 1) = (p+1)*b := affine_step (by omega) hp.symm
  have heq : f b + 1 = f a + 1 + 2^t*((p+1)*q) := by
    apply Nat.mul_left_cancel hpr.pos
    rw [hfb, Nat.mul_add p, hfa, hab]
    ring
  have hq : 0 < q := by
    by_contra! h
    rw [show q = 0 by omega, mul_zero, mul_zero] at hd
    omega
  have hpos : 0 < 2^t*((p+1)*q) := by positivity
  refine ⟨by omega, ?_⟩
  have hsub : f b - f a = 2^t*((p+1)*q) := by omega
  rw [hsub]
  by_cases ht : p = 3
  · refine ⟨t+2,q,?_,?_⟩
    · rw [ht, pow_add]; ring
    · rw [ht]; omega
  · obtain ⟨s,hs⟩ := hpr.odd_of_ne_two (by omega)
    refine ⟨t+1,(s+1)*q,?_,?_⟩
    · rw [hs,pow_succ]; ring
    · rw [← mul_assoc, ← mul_assoc]
      exact Nat.mul_le_mul_right q (by omega)

/-- The stronger separation estimate holds with any removed power of two. -/
theorem stripped_gap (k a b t d : ℕ) (ha : 2 ≤ a) (hb : a < b) (hoa : Odd a)
    (hd : b-a = 2^t*d) (h : ∀ i < k, (f^[i] a).minFac = (f^[i] b).minFac) :
    5^k ≤ 3^k*d := by
  induction k generalizing a b t d with
  | zero =>
    simp only [pow_zero, one_mul]
    by_contra! he
    rw [show d = 0 by omega, mul_zero] at hd
    omega
  | succ k ih =>
    obtain ⟨hlt,u,e,he,hle⟩ := shrink ha hb hoa (h 0 (by omega)) hd
    have hh := ih _ _ u e (ha.trans (step_le ha)) hlt (odd_step hoa) he
      (fun i hi => by simpa only [iterate_succ_apply] using h (i+1) (by omega))
    rw [pow_succ, pow_succ]
    calc
      _ ≤ 3^k*e*5 := Nat.mul_le_mul_right 5 hh
      _ = 3^k*(5*e) := by ring
      _ ≤ 3^k*(3*d) := Nat.mul_le_mul_left _ hle
      _ = _ := by ring

theorem gap_bound : H1 := by
  intro a b k ha hb hoa _ h
  exact stripped_gap k a b 0 (b-a) ha hb hoa (by simp) h


lemma increasing {n : ℕ} (hn : 2 ≤ n) : Monotone (fun j => f^[j] n) := by
  have hall : ∀ i : ℕ, 2 ≤ f^[i] n := by
    intro i
    induction i with
    | zero => exact hn
    | succ i ih =>
      rw [iterate_succ_apply']
      exact ih.trans (step_le ih)
  apply monotone_nat_of_le_succ
  intro i
  exact (iterate_succ_apply' f i n).symm ▸ step_le (hall i)

lemma high {n : ℕ} (hn : 2 ≤ n) (i : ℕ) : 2 ≤ f^[i] n :=
  hn.trans (increasing hn (Nat.zero_le i))

lemma odd_run {n : ℕ} (ho : Odd n) (i : ℕ) : Odd (f^[i] n) := by
  induction i with
  | zero => exact ho
  | succ i ih => rw [iterate_succ_apply']; exact odd_step ih

lemma growth {n : ℕ} (hn : 2 ≤ n) (ho : Odd n) (k : ℕ) :
    3^k * f^[k] n ≤ 4^k * n := by
  induction k with
  | zero => simp
  | succ k ih =>
    have step : ∀ a : ℕ, 2 ≤ a → Odd a → 3 * f a ≤ 4*a := by
      intro a ha ho'
      have h : 3 * (a / a.minFac) ≤ a :=
        (Nat.mul_le_mul_right _ (odd_factor ha ho')).trans (Nat.mul_div_le _ _)
      unfold f
      omega
    rw [iterate_succ_apply',pow_succ,pow_succ, mul_assoc]
    calc
      _ ≤ 3^k * (4 * f^[k] n) := Nat.mul_le_mul_left _ (step _ (high hn k) (odd_run ho k))
      _ = 4 * (3^k * f^[k] n) := by ring
      _ ≤ 4 * (4^k * n) := Nat.mul_le_mul_left 4 ih
      _ = _ := by ring

/-- Any sufficiently long collision certifies primality already at the first
offset. The condition uses only the seed and the scale. -/
theorem collision (hg : H1) {n r i j : ℕ} (hn : 2 ≤ n) (ho : Odd n)
    (hsize : 1024^r*n < 1125^r) (hij : i < j) (hj : j ≤ 5*r)
    (hh : ∀ s < 3*r, (f^[s+i] n).minFac = (f^[s+j] n).minFac) :
    (f^[i] n).Prime := by
  have hmono := increasing hn
  by_cases h : f^[i] n < f^[j] n
  · have hgap := hg _ _ (3*r) (high hn i) h (odd_run ho i) (odd_run ho j)
      (fun s hs => by simpa only [iterate_add_apply] using hh s hs)
    have hu : 3^(5*r) * (f^[j] n - f^[i] n) ≤ 4^(5*r) * n :=
      (Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans (hmono hj))).trans (growth hn ho _)
    have hbad : 3^(2*r) * 5^(3*r) ≤ 4^(5*r) * n := by
      refine (Nat.mul_le_mul_left (3^(2*r)) hgap).trans ?_
      rw [← mul_assoc, ← pow_add, show 2*r + 3*r = 5*r by omega]
      exact hu
    rw [pow_mul, pow_mul, pow_mul, ← mul_pow] at hbad
    exact False.elim (hsize.not_ge hbad)
  · apply fixed_prime (high hn i)
    rw [← iterate_succ_apply' f i n]
    exact le_antisymm ((hmono (show i+1 ≤ j by omega)).trans (le_of_not_gt h))
      (hmono (Nat.le_succ i))

lemma large_scale (n : ℕ) : ∃ R : ℕ, ∀ r ≥ R, 1024^r*n < 1125^r := by
  obtain ⟨R,hR⟩ := pow_unbounded_of_one_lt (n : ℚ)
    (show (1 : ℚ) < 1125/1024 by norm_num)
  refine ⟨R, fun r hr => ?_⟩
  have h := hR.trans_le (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 1125/1024) hr)
  rw [div_pow, lt_div_iff₀ (by positivity), mul_comm] at h
  exact_mod_cast h


/-- At these scales, offsets prior to the first prime have distinct words,
and the entire tail from the first prime has one word. Thus each finite prefix
with offsets 0 through 5r records the first hitting time, truncated at 5r. -/
theorem collision_iff {n r i j : ℕ} (hn : 2 ≤ n) (ho : Odd n)
    (hsize : 1024^r*n < 1125^r) (hij : i < j) (hj : j ≤ 5*r) :
    (∀ s < 3*r, (f^[s+i] n).minFac = (f^[s+j] n).minFac) ↔ (f^[i] n).Prime := by
  refine ⟨collision gap_bound hn ho hsize hij hj, ?_⟩
  intro hp
  have hfix : f (f^[i] n) = f^[i] n := by
    change f^[i] n + f^[i] n / (f^[i] n).minFac - 1 = f^[i] n
    rw [hp.minFac_eq, Nat.div_self hp.pos, Nat.add_sub_cancel]
  have htail : ∀ k ≥ i, f^[k] n = f^[i] n := by
    intro k hk
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [Nat.add_comm, iterate_add_apply]
    exact iterate_fixed hfix d
  intro s _
  rw [htail (s+i) (by omega), htail (s+j) (by omega)]

/-- No infinite odd trajectory can have a periodic factor tail without fixing. -/
theorem periodic_tail {n i T : ℕ} (hn : 2 ≤ n) (ho : Odd n) (ht : 0 < T)
    (h : ∀ j ≥ i, (f^[j] n).minFac = (f^[j+T] n).minFac) :
    (f^[i] n).Prime := by
  obtain ⟨R,hR⟩ := large_scale n
  refine collision gap_bound hn ho (hR (R+i+T) (by omega))
    (show i < i+T by omega) (by omega) ?_
  intro s _
  rw [← Nat.add_assoc]
  exact h (s+i) (by omega)

/-- Enter the odd subsystem by decreasing the power of two dividing n - 2. -/
lemma reaches_odd (k u : ℕ) (hu : Odd u) :
    ∃ j : ℕ, Odd (f^[j] (2 + 2^k*u)) := by
  induction k generalizing u with
  | zero =>
    refine ⟨0, ?_⟩
    simp only [iterate_zero_apply, pow_zero, one_mul]
    obtain ⟨a,ha⟩ := hu
    exact ⟨a+1, by omega⟩
  | succ k ih =>
    obtain ⟨j,hj⟩ := ih (3*u) ((by decide : Odd 3).mul hu)
    have eq : f (2 + 2^(k+1)*u) = 2 + 2^k*(3*u) := by
      rw [pow_succ, mul_right_comm (2^k) 2 u]
      unfold f
      rw [(Nat.minFac_eq_two_iff _).mpr (by omega)]
      rw [show 2^k*(3*u) = 3*(2^k*u) by ring]
      omega
    exact ⟨j+1, by rw [iterate_succ_apply, eq]; exact hj⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_113959.main := by
  intro hg hw n hn
  rcases hn.eq_or_lt with he | h
  · exact ⟨0, he ▸ Nat.prime_two⟩
  obtain ⟨k,u,hu,he⟩ := Nat.exists_eq_two_pow_mul_odd (show n-2 ≠ 0 by omega)
  obtain ⟨j,hj⟩ := reaches_odd k u hu
  rw [show 2 + 2^k*u = n by omega] at hj
  obtain ⟨R,hR⟩ := large_scale (f^[j] n)
  obtain ⟨r,hr,a,b,hab,hb,hw⟩ := hw _ (high hn j) hj R
  exact ⟨a+j, by rw [iterate_add_apply]; exact collision hg (high hn j) hj (hR r hr) hab hb hw⟩

end OMA.R_mo_113959_R3


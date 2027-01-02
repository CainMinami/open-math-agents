import FormalConjectures.GreensOpenProblems.«93»
import Mathlib

-- Problem: Green93.green_93.variants.bskk_small (known)
-- Credit: @apullin
--
-- Use the large modular factor idea of Bary-Soroker, Koukoulopoulos and
-- Kozma (arXiv:2007.14567), with constant term fixed to one. We also
-- require the modular cofactor to have no nontrivial palindromic divisor
-- of constant term one. Summing over its possible degrees gives positive
-- density. A reducible lift then has a small asymmetric factor, to which
-- we apply a weighted version of the reversal argument of C. Kogler
-- (arXiv:2609.26771, Section 2).

open Polynomial Finset Filter Real
open scoped Classical
noncomputable section
namespace ShiftBound

-- At each vertex it suffices to bound the sum on one representative of each child.
set_option maxHeartbeats 1200000 in
lemma reps {α β : Type} (s : Finset α) (g : α → β) :
    ∃ r ⊆ s, Set.InjOn g r ∧ r.image g = s.image g := by
  induction s using Finset.induction_on with
  | empty => exact ⟨∅, by simp, by simp, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨r,hr,hi,he⟩ := ih
    by_cases h : g a ∈ r.image g
    · exact ⟨r, hr.trans (subset_insert ..), hi, by rw [image_insert, ← he, insert_eq_of_mem h]⟩
    refine ⟨insert a r, insert_subset_insert a hr, ?_, by rw [image_insert,image_insert,he]⟩
    intro x hx y hy hxy
    simp only [Set.InjOn, mem_coe, mem_image, mem_insert] at *
    grind

set_option maxHeartbeats 1200000 in
lemma branch {α β : Type} (s : Finset α) (x : α → ℕ → β) (w : α → ℕ → ℝ)
    (b : ℕ → ℝ) (hw : ∀ a i, 0 ≤ w a i) (hb : ∀ i, 0 ≤ b i)
    (n : ℕ) (consistent : ∀ i, i < n → ∀ a, a ∈ s → ∀ c ∈ s, (∀ l ≤ i, x a l = x c l) → w a i = w c i)
    (step : ∀ i, i < n → ∀ (r : Finset α), r ⊆ s → (∀ a ∈ r, ∀ c ∈ r, ∀ l < i, x a l = x c l) →
      Set.InjOn (fun a => x a i) r → ∑ a ∈ r, w a i ≤ b i)
    (hsep : ∀ a ∈ s, ∀ c ∈ s, (∀ l < n, x a l = x c l) → a = c) :
    ∑ a ∈ s, ∏ i ∈ range n, w a i ≤ ∏ i ∈ range n, b i := by
  suffices aux : ∀ i ≤ n, ∀ t ⊆ s, (∀ a ∈ t, ∀ c ∈ t, ∀ l < i, x a l = x c l) →
      ∑ a ∈ t, ∏ k ∈ Ico i n, w a k ≤ ∏ k ∈ Ico i n, b k by
    simpa using aux 0 (Nat.zero_le n) s (by simp) (by simp)
  intro i hi
  induction hi using Nat.decreasingInduction with
  | self =>
    intro t ht hp
    have hcard : t.card ≤ 1 := card_le_one.mpr fun a ha c hc =>
      hsep a (ht ha) c (ht hc) (hp a ha c hc)
    simpa using (Nat.cast_le (α := ℝ)).mpr hcard
  | @of_succ i hi ih =>
    intro t ht hp
    let g := fun a => x a i
    obtain ⟨r,hr,hin,he⟩ := reps t g
    rw [← sum_fiberwise_of_maps_to (t := r.image g) (g := g)
      (fun a ha => he.symm ▸ mem_image_of_mem g ha), sum_image hin,
      prod_eq_prod_Ico_succ_bot hi]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (step i hi r (hr.trans ht)
      (fun a ha c hc => hp a (hr ha) c (hr hc)) hin) (prod_nonneg fun _ _ => hb _))
    rw [sum_mul]
    apply sum_le_sum
    intro a ha
    let u := t.filter fun c => g c = g a
    have sub : u ⊆ t := filter_subset ..
    have heq (c) (hc : c ∈ u) : x c i = x a i := (mem_filter.mp hc).2
    have hind := ih u (sub.trans ht) (by
      intro c hc d hd l hl
      by_cases h : l = i
      · subst l; exact (heq c hc).trans (heq d hd).symm
      exact hp c (sub hc) d (sub hd) l (by omega))
    have eqw : ∀ c ∈ u, w c i = w a i := by
      intro c hc
      apply consistent i hi c (ht (sub hc)) a (ht (hr ha))
      intro l hl
      rcases hl.eq_or_lt with h|h
      · exact h.symm ▸ heq c hc
      exact hp c (sub hc) a (hr ha) l h
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hind (hw a i))
    rw [mul_sum]
    exact le_of_eq (sum_congr rfl fun c hc => by rw [prod_eq_prod_Ico_succ_bot hi, eqw c hc])
def cost (M : ℕ) (z : ℤ) : ℝ := (z : ℝ)^2 - M * (z : ℝ)
def tilt (M : ℕ) (t : ℝ) (x y : ℤ) :=
  t * (cost M x - cost M y) + (if x = y then 0 else t / 2)

-- Pair opposite digits. A fixed nonzero integral shift incurs a strict loss.
set_option maxHeartbeats 1200000 in
lemma tilt_sum {M : ℕ} {t : ℝ} (ht : 0 < t) (hm : t * M ^ 2 ≤ 1 / 2)
    (s : ℤ) (hs : s ≠ 0) :
    (∑ i : Fin (M+1), exp (tilt M t i.val (i.val + s))) ≤
      ((M:ℝ) + 1) * exp (-t / 4) := by
  let f := fun i : Fin (M+1) => exp (tilt M t i.val (i.val + s))
  have pair (i : Fin (M+1)) : (f i + f i.rev) / 2 ≤ exp (-t / 4) := by
    let u := t * s * ((M : ℝ) - 2 * i.val)
    let v := -t * s ^ 2 + t/2
    have rv : (i.rev.val : ℝ) = (M:ℝ) - i.val := by
      rw [Fin.val_rev, Nat.add_sub_add_right, Nat.cast_sub (by omega)]
    have ef : (f i + f i.rev) / 2 = exp v * cosh u := by
      rw [cosh_eq, ← mul_div_assoc, mul_add, ← exp_add, ← exp_add]
      simp only [f, tilt, cost, left_eq_add, hs, if_false, Int.cast_natCast, Int.cast_add, rv]
      dsimp [u,v]
      congr 3 <;> ring
    rw [ef]
    refine le_trans (mul_le_mul_of_nonneg_left (cosh_le_exp_half_sq u) (exp_pos v).le) ?_
    rw [← exp_add, exp_le_exp]
    have hi : (i.val : ℝ) ≤ M := by exact_mod_cast Nat.le_of_lt_succ i.isLt
    have ha : ((M : ℝ) - 2 * i.val)^2 ≤ (M:ℝ)^2 := by
      nlinarith [mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg (α := ℝ) i.val)]
    have h1 : (1:ℝ) ≤ (s:ℝ)^2 := by
      exact_mod_cast (show (1:ℤ) ≤ s^2 by rcases (show s ≤ -1 ∨ 1 ≤ s by omega) with h|h <;> nlinarith)
    have hu : u^2 ≤ t*s^2*(1/2) := by
      calc
        _ = t*s^2*(t*((M:ℝ)-2*i.val)^2) := by dsimp [u]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left ha ht.le).trans hm)
          (by positivity)
    dsimp [v]
    nlinarith [mul_le_mul_of_nonneg_left h1 ht.le]
  have h := sum_le_sum (s := univ) (fun i _ => pair i)
  rw [← sum_div, sum_add_distrib, show (∑ i, f (Fin.rev i)) = ∑ i, f i from
    Equiv.sum_comp Fin.revPerm f, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one] at h
  change (∑ i, f i) ≤ _
  linarith

def weight (M : ℕ) (t : ℝ) (x y z : ℤ) :=
  exp (tilt M t x y - if z = 0 then 0 else t/2)

def rate (M : ℕ) (t : ℝ) :=
  max (((M:ℝ)+1)*exp (-t/4)) ((M:ℝ)+exp (-t/2))

set_option maxHeartbeats 1200000 in
lemma rate_lt (M : ℕ) {t : ℝ} (ht : 0 < t) : rate M t < (M:ℝ)+1 := by
  apply max_lt
  · exact mul_lt_of_lt_one_right (by positivity) (exp_lt_one_iff.mpr (by linarith))
  exact add_lt_add_right (exp_lt_one_iff.mpr (by linarith)) _

set_option maxHeartbeats 1200000 in
lemma wt_step {M : ℕ} {t : ℝ} (ht : 0 < t) (hm : t * M ^ 2 ≤ 1 / 2)
    {α : Type} (r : Finset α) (x : α → Fin (M+1)) (s : ℤ) (z : α → ℤ)
    (hi : Set.InjOn x r) (hz : Set.InjOn z r) (hM : 1 ≤ M) :
    ∑ a ∈ r, weight M t (x a).val ((x a).val + s) (z a) ≤ rate M t := by
  by_cases hs : s = 0
  · subst s
    refine le_trans ?_ (le_max_right _ _)
    have card := card_le_univ (r.image x)
    rw [card_image_of_injOn hi,Fintype.card_fin] at card
    have b (a : α) : weight M t (x a).val ((x a).val + 0) (z a) ≤ 1 := by
      simp [weight,tilt]
      split <;> linarith
    by_cases small : r.card ≤ M
    · have h := sum_le_sum (s := r) (fun a _ => b a)
      simp at h
      exact h.trans (le_add_of_le_of_nonneg (by exact_mod_cast small) (exp_pos _).le)
    have : ∃ a ∈ r, z a ≠ 0 := by
      by_contra! h
      have : r.card ≤ 1 := card_le_one.mpr (fun a ha c hc => hz ha hc ((h a ha).trans (h c hc).symm))
      omega
    obtain ⟨a,ha,hn⟩ := this
    rw [← add_sum_erase r _ ha,add_comm]
    apply add_le_add
    · have h := sum_le_sum (s := r.erase a) (fun i _ => b i)
      simp [card_erase_of_mem ha] at h
      exact h.trans (by exact_mod_cast (show r.card - 1 ≤ M by omega))
    · simp [weight,tilt,hn,neg_div]
  refine le_trans ?_ (le_max_left _ _)
  let f := fun i : Fin (M+1) => exp (tilt M t i.val (i.val+s))
  calc
    _ ≤ ∑ a ∈ r, f (x a) := by
      apply sum_le_sum
      intro a _
      apply exp_le_exp.mpr
      exact sub_le_self _ (by split <;> linarith)
    _ = ∑ i ∈ r.image x, f i := (sum_image hi).symm
    _ ≤ ∑ i, f i := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => (exp_pos _).le
    _ ≤ _ := tilt_sum ht hm s hs

set_option maxHeartbeats 1200000 in
lemma early (M : ℕ) {t : ℝ} (ht : 0 < t) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {α : Type} (r : Finset α) (x : α → Fin (M+1)) (y z : α → ℤ),
    Set.InjOn (fun a => (x a,y a)) r →
    ∑ a ∈ r, weight M t (x a).val (y a) (z a) ≤ C := by
  let g : ℤ → ℝ := fun y => exp (-|(y:ℝ)|)
  have hg : Summable g := by
    rw [summable_int_iff_summable_nat_and_neg]
    constructor <;> simpa [g] using summable_exp_neg_nat
  let K := t/2 + (t*M+1)^2 / (4*t)
  refine ⟨max 1 (((M:ℝ)+1) * (exp K * ∑' y, g y)), le_max_left .., ?_⟩
  intro α r x y z hi
  refine le_trans ?_ (le_max_right ..)
  rw [← sum_fiberwise_of_maps_to (g := x) (t := univ) (fun a _ => mem_univ _)]
  let S := exp K * ∑' y, g y
  have he : ((M:ℝ)+1) * S = ∑ _ : Fin (M+1), S := by simp
  rw [he]
  apply sum_le_sum
  intro i _
  let u := r.filter fun a => x a = i
  have hin : Set.InjOn y u := by
    intro a ha b hb e
    obtain ⟨ha,h1⟩ := mem_filter.mp ha
    obtain ⟨hb,h2⟩ := mem_filter.mp hb
    exact hi ha hb (Prod.ext (h1.trans h2.symm) e)
  calc
    _ ≤ ∑ a ∈ u, exp K * g (y a) := by
      apply sum_le_sum
      intro a _
      unfold weight g
      rw [← exp_add, exp_le_exp]
      have h1 : cost M (x a).val ≤ 0 := by
        simp only [cost,Int.cast_natCast]
        have hle : ((x a).val:ℝ) ≤ M := by exact_mod_cast Nat.le_of_lt_succ (x a).isLt
        nlinarith [mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg (α := ℝ) (x a).val)]
      have h2 : t * (M:ℝ) * (y a) ≤ t*M*|(y a:ℝ)| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
      have h3 : (t*M+1)*|(y a:ℝ)| - t*(y a:ℝ)^2 ≤ (t*M+1)^2/(4*t) := by
        apply (le_div_iff₀ (by positivity)).mpr
        have h := sq_nonneg (2*t*|(y a:ℝ)| - (t*M+1))
        rw [sub_sq,mul_pow, sq_abs] at h
        linarith
      have h4 := mul_nonpos_of_nonneg_of_nonpos ht.le h1
      unfold tilt K
      unfold cost at *
      split_ifs <;> linarith
    _ = exp K * ∑ j ∈ u.image y, g j := by rw [sum_image hin, mul_sum]
    _ ≤ S := mul_le_mul_of_nonneg_left (hg.sum_le_tsum _ (fun _ _ => (exp_pos _).le)) (exp_pos _).le

-- Inspired by C. Kogler, arXiv:2609.26771, §2. Work over the integers throughout.
structure Twin (D : ℕ) where
  A : ℤ[X]
  B : ℤ[X]
  a0 : A.coeff 0 = 1
  b0 : B.coeff 0 = 1
  am : A.Monic
  small : A.natDegree ≤ D
  asymm : A.reverse ≠ A

namespace Twin
variable {D : ℕ} (u v : Twin D)
def P := u.A * u.B
def Q := u.A.reverse * u.B
def E := u.Q - u.P

set_option maxHeartbeats 1200000 in
lemma p0 : u.P.coeff 0 = 1 := by simp [P,mul_coeff_zero,u.a0,u.b0]
set_option maxHeartbeats 1200000 in
lemma e0 : u.E.coeff 0 = 0 := by
  rw [E,coeff_sub,u.p0,Q,mul_coeff_zero,coeff_zero_reverse,u.b0,u.am,one_mul,sub_self]

set_option maxHeartbeats 1200000 in
lemma low : ∃ j ≤ D, u.E.coeff j ≠ 0 := by
  by_contra! h
  have he : u.E = (u.A.reverse - u.A)*u.B := (sub_mul ..).symm
  have hd : X^(D+1) ∣ u.E := X_pow_dvd_iff.mpr fun i hi => h i (by omega)
  rw [he] at hd
  have hd' := prime_X.pow_dvd_of_dvd_mul_right _ (by simp [X_dvd_iff,u.b0]) hd
  have hle := natDegree_le_of_dvd hd' (sub_ne_zero.mpr u.asymm)
  rw [natDegree_X_pow] at hle
  exact (Nat.not_succ_le_self D) (hle.trans ((natDegree_sub_le ..).trans
    (max_le (u.A.reverse_natDegree_le.trans u.small) u.small)))

def lag := Nat.find u.low
set_option maxHeartbeats 1200000 in
lemma lag_spec : u.lag ≤ D ∧ u.E.coeff u.lag ≠ 0 := Nat.find_spec u.low
set_option maxHeartbeats 1200000 in
lemma lag_min (i : ℕ) (hi : i < u.lag) : u.E.coeff i = 0 := by
  by_contra h
  exact (Nat.find_min u.low hi) ⟨hi.le.trans u.lag_spec.1,h⟩

set_option maxHeartbeats 1200000 in
lemma cross {i : ℕ} (hi : 2*D < i) (hp : X^i ∣ u.P - v.P) (hq : X^i ∣ u.Q - v.Q) :
    (u.E - v.E)*v.P = v.E*(u.P-v.P) := by
  have h : X^i ∣ (u.A.reverse * v.A - v.A.reverse * u.A) * (u.B * v.B) := by
    rw [show (u.A.reverse * v.A - v.A.reverse * u.A) * (u.B * v.B) =
      (u.Q-v.Q)*v.P - v.Q*(u.P-v.P) by unfold P Q; ring]
    exact dvd_sub (dvd_mul_of_dvd_left hq _) (dvd_mul_of_dvd_right hp _)
  have h' := prime_X.pow_dvd_of_dvd_mul_right _
    (by simp [X_dvd_iff,mul_coeff_zero,u.b0,v.b0]) h
  have he : u.A.reverse * v.A - v.A.reverse * u.A = 0 := by
    by_contra hn
    have hle := natDegree_le_of_dvd h' hn
    rw [natDegree_X_pow] at hle
    have aux (a b : Twin D) : (a.A.reverse * b.A).natDegree ≤ D+D :=
      natDegree_mul_le.trans (Nat.add_le_add (a.A.reverse_natDegree_le.trans a.small) b.small)
    have := hle.trans ((natDegree_sub_le ..).trans (max_le (aux u v) (aux v u)))
    omega
  unfold E P Q
  linear_combination (u.B * v.B) * he

set_option maxHeartbeats 1200000 in
lemma at_lag {i : ℕ} (hi : 2*D < i) (hp : X^i ∣ u.P - v.P) (hq : X^i ∣ u.Q - v.Q) :
    u.E.coeff i = v.E.coeff i ∧ u.lag = v.lag ∧
    u.E.coeff (i+v.lag) - v.E.coeff (i+v.lag) =
      v.E.coeff v.lag * (u.P.coeff i - v.P.coeff i) := by
  have h := u.cross v hi hp hq
  have hv : X^v.lag ∣ v.E := X_pow_dvd_iff.mpr v.lag_min
  have hdiv : X^(i+v.lag) ∣ u.E - v.E := by
    apply prime_X.pow_dvd_of_dvd_mul_right _ (b := v.P) (by simp [X_dvd_iff,v.p0])
    rw [h,pow_add,mul_comm (X^i)]
    exact mul_dvd_mul hv hp
  have hmin (k : ℕ) (hk : k < i+v.lag) : u.E.coeff k = v.E.coeff k := by
    simpa [coeff_sub,sub_eq_zero] using X_pow_dvd_iff.mp hdiv k hk
  have hj := v.lag_spec
  have hju := u.lag_spec
  have hpos : 0 < v.lag := Nat.pos_of_ne_zero fun he => hj.2 (he.symm ▸ v.e0)
  refine ⟨hmin _ (by omega),?_,?_⟩
  · rcases lt_trichotomy u.lag v.lag with he|he|he
    · exact (hju.2 ((hmin _ (by omega)).trans (v.lag_min _ he))).elim
    · exact he
    · exact (hj.2 ((hmin _ (by omega)).symm.trans (u.lag_min _ he))).elim
  · obtain ⟨F,hF⟩ := hdiv
    obtain ⟨G,hG⟩ := hv
    obtain ⟨H,hH⟩ := hp
    have hc : F*v.P = G*H := by
      apply mul_left_cancel₀ (pow_ne_zero (i+v.lag) (X_ne_zero (R := ℤ)))
      rw [hF,hG,hH] at h
      rw [pow_add] at h ⊢
      linear_combination h
    have hc' := congrArg (fun p : ℤ[X] => p.coeff 0) hc
    simp only [mul_coeff_zero,v.p0,mul_one] at hc'
    rw [← coeff_sub, ← coeff_sub, hF, hG, hH]
    simpa [coeff_X_pow_mul'] using hc'
end Twin

namespace Twin
variable {D : ℕ} (u : Twin D)

set_option maxHeartbeats 1200000 in
lemma revdeg (A : ℤ[X]) (h : A.coeff 0 = 1) : A.reverse.natDegree = A.natDegree := by
  rw [reverse_natDegree,natTrailingDegree_eq_zero.mpr (by simp [h]),tsub_zero]

set_option maxHeartbeats 1200000 in
lemma deg : u.Q.natDegree = u.P.natDegree := by
  have b : u.B ≠ 0 := fun h => by simpa [h] using u.b0
  have a := u.am.ne_zero
  rw [P,Q,natDegree_mul a b,natDegree_mul (by simpa using a) b,revdeg _ u.a0]

set_option maxHeartbeats 1200000 in
lemma revrev : u.A.reverse.reverse = u.A := by
  rw [reverse, revdeg _ u.a0]
  exact reflect_reflect

set_option maxHeartbeats 1200000 in
lemma squares (F : ℤ[X]) :
    (F*F.reverse).coeff F.natDegree = ∑ k ∈ range (F.natDegree+1), (F.coeff k)^2 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => F.coeff i * F.reverse.coeff j)]
  apply sum_congr rfl
  intro i hi
  rw [coeff_reverse,revAt_le (by omega),Nat.sub_sub_self (by simpa using hi),sq]

set_option maxHeartbeats 1200000 in
lemma conserved (M : ℕ) :
    (∑ k ∈ range (u.P.natDegree+1), cost M (u.P.coeff k)) =
      ∑ k ∈ range (u.P.natDegree+1), cost M (u.Q.coeff k) := by
  have h : u.Q * u.Q.reverse = u.P * u.P.reverse := by
    unfold Q P
    rw [reverse_mul_of_domain,reverse_mul_of_domain,u.revrev]
    ring
  have hsq := squares u.Q
  rw [h,u.deg,squares] at hsq
  have he : eval 1 u.A.reverse = eval 1 u.A := by
    letI : Invertible (1 : ℤ) := ⟨1, by simp, by simp⟩
    simpa using eval₂_reverse_mul_pow (RingHom.id ℤ) (1 : ℤ) u.A
  have he' : eval 1 u.P = eval 1 u.Q := by simp [P,Q,he]
  rw [eval_eq_sum_range,eval_eq_sum_range (p := u.Q),u.deg] at he'
  simp only [one_pow,mul_one] at he'
  simp only [cost,sum_sub_distrib,← mul_sum]
  congr 1
  · exact_mod_cast hsq
  · congr 1; exact_mod_cast he'

def future (i : ℕ) := if 2*D < i then u.E.coeff (i+u.lag) else 0
end Twin

namespace Twin
variable {D M n : ℕ} {t : ℝ}
def W (M : ℕ) (t : ℝ) (u : Twin D) (i : ℕ) :=
  weight M t (u.P.coeff i) (u.Q.coeff i) (u.future i)

-- The two products have equal total cost. Each future penalty is charged
-- to a distinct discrepancy, and coefficients beyond the degree vanish.
set_option maxHeartbeats 1200000 in
lemma pays (ht : 0 < t) (M : ℕ) (u : Twin D) (hn : u.P.natDegree = n) :
    1 ≤ ∏ i ∈ range (n+1), W M t u i := by
  let r := range (n+1)
  let f (z : ℤ) := if z = 0 then (0:ℝ) else t/2
  have hf (z) : 0 ≤ f z := by unfold f; split <;> linarith
  have hb : (∑ i ∈ r, f (u.future i)) ≤ ∑ i ∈ r, f (u.E.coeff i) := by
    calc
      _ ≤ ∑ i ∈ r, f (u.E.coeff (i+u.lag)) := by
        apply sum_le_sum
        intro i _
        unfold future
        split
        · exact le_rfl
        · simpa [f] using hf (u.E.coeff (i+u.lag))
      _ = ∑ i ∈ r.image (fun i => i+u.lag), f (u.E.coeff i) := by
        rw [sum_image (by intro a _ b _ e;exact Nat.add_right_cancel e)]
      _ = ∑ i ∈ (r.image (fun i => i+u.lag)) ∩ r, f (u.E.coeff i) := by
        symm
        apply sum_subset inter_subset_left
        intro i hi hn'
        have hi' : i ∉ r := fun h => hn' (mem_inter.mpr ⟨hi,h⟩)
        have hle : u.E.natDegree ≤ n := by
          exact (natDegree_sub_le ..).trans (by rw [u.deg,hn,max_self])
        have hlt : n < i := by simp [r] at hi';omega
        simp [coeff_eq_zero_of_natDegree_lt (hle.trans_lt hlt),f]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg inter_subset_right fun _ _ _ => hf _
  have hc := u.conserved M
  rw [hn] at hc
  have eq (i : ℕ) : tilt M t (u.P.coeff i) (u.Q.coeff i) =
      t * (cost M (u.P.coeff i) - cost M (u.Q.coeff i)) + f (u.E.coeff i) := by
    simp only [tilt,f,E,coeff_sub,sub_eq_zero,eq_comm (a := u.Q.coeff i)]
  simp only [W,weight,← Real.exp_sum,one_le_exp_iff,eq,sum_sub_distrib,sum_add_distrib,
    ← mul_sum,hc,sub_self,mul_zero,zero_add]
  exact sub_nonneg.mpr hb

set_option maxHeartbeats 1200000 in
lemma compare (u v : Twin D) {i : ℕ} (hi : 2*D < i)
    (he : ∀ l < i, (u.P.coeff l,u.Q.coeff l) = (v.P.coeff l,v.Q.coeff l)) :
    u.E.coeff i = v.E.coeff i ∧
    u.future i - v.future i = v.E.coeff v.lag * (u.P.coeff i - v.P.coeff i) := by
  obtain ⟨h1,h2,h3⟩ := u.at_lag v hi
    (X_pow_dvd_iff.mpr fun j hj => by rw [coeff_sub,(Prod.mk.inj (he j hj)).1,sub_self])
    (X_pow_dvd_iff.mpr fun j hj => by rw [coeff_sub,(Prod.mk.inj (he j hj)).2,sub_self])
  exact ⟨h1,by rw [future,future,if_pos hi,if_pos hi,h2,h3]⟩
-- After the first 2D+1 positions the shift is forced by the prefix;
-- even for a zero shift, the future discrepancies separate the children.
set_option maxHeartbeats 1200000 in
lemma count (hM : 1 ≤ M) (ht : 0 < t) (hm : t * M ^ 2 ≤ 1 / 2)
    {C : ℝ} (hC : 1 ≤ C)
    (hearly : ∀ {α : Type} (r : Finset α) (x : α → Fin (M+1)) (y z : α → ℤ),
      Set.InjOn (fun a => (x a,y a)) r →
      ∑ a ∈ r, weight M t (x a).val (y a) (z a) ≤ C)
    {α : Type} [Fintype α] (u : α → Twin D) (x : ℕ → α → Fin (M+1))
    (hx : ∀ i, i < n+1 → ∀ a, (u a).P.coeff i = (x i a).val)
    (hd : ∀ a, (u a).P.natDegree = n)
    (hi : Function.Injective fun a => (u a).P) :
    (Fintype.card α:ℝ) ≤ C^(2*D+1) * rate M t ^ (n+1) := by
  let y (a : α) (i : ℕ) := ((u a).P.coeff i,(u a).Q.coeff i)
  let b (i : ℕ) := if 2*D < i then rate M t else C
  have hr : 1 ≤ rate M t := le_trans (show (1:ℝ) ≤ M by exact_mod_cast hM)
    ((le_add_of_nonneg_right (exp_pos _).le).trans (le_max_right ..))
  have hb (i) : 0 ≤ b i := by unfold b; split <;> linarith
  calc
    _ = ∑ _a : α, (1:ℝ) := by simp
    _ ≤ ∑ a : α, ∏ i ∈ range (n+1), W M t (u a) i :=
      sum_le_sum fun a _ => pays ht M _ (hd a)
    _ ≤ ∏ i ∈ range (n+1), b i := by
      apply branch univ y (fun a => W M t (u a)) b (fun _ _ => (exp_pos _).le) hb
      · intro i _ a _ c _ he
        obtain ⟨hp,hq⟩ := Prod.mk.inj (he i le_rfl)
        have hf : (u a).future i = (u c).future i := by
          by_cases h : 2*D < i
          · have H := ((u a).compare (u c) h fun l hl => he l hl.le).2
            rwa [hp,sub_self,mul_zero,sub_eq_zero] at H
          simp [future,h]
        rw [W,W,hp,hq,hf]
      · intro i hn r _ hpre hin
        simp only [W,hx i hn]
        unfold b
        split
        · rename_i h
          have comp (a) (ha : a ∈ r) (c) (hc : c ∈ r) :=
            (u a).compare (u c) h (hpre a ha c hc)
          have inj : Set.InjOn (x i) r := by
            intro a ha c hc e
            have H := (comp a ha c hc).1
            rw [E,E,coeff_sub,coeff_sub,hx i hn,hx i hn,e] at H
            apply hin ha hc
            exact Prod.ext (by simp [y,hx i hn,e]) (sub_left_inj.mp H)
          have zin : Set.InjOn (fun a => (u a).future i) r := by
            intro a ha c hc e
            have H := (comp a ha c hc).2
            dsimp only at e
            rw [e,sub_self] at H
            have H' := sub_eq_zero.mp ((mul_eq_zero.mp H.symm).resolve_left (u c).lag_spec.2)
            rw [hx i hn,hx i hn] at H'
            exact inj ha hc (Fin.ext (by exact_mod_cast H'))
          rcases r.eq_empty_or_nonempty with hr'|⟨c,hc⟩
          · simp [hr']; linarith
          refine le_trans (le_of_eq (sum_congr rfl ?_))
            (wt_step ht hm r (x i) ((u c).E.coeff i) _ inj zin hM)
          intro a ha
          rw [← (comp a ha c hc).1,E,coeff_sub,hx i hn,add_sub_cancel]
        · exact hearly r (x i) _ _ (by
            intro a ha c hc he
            apply hin ha hc
            simp only [y,hx i hn,(Prod.mk.inj he).1,(Prod.mk.inj he).2])
      · intro a _ c _ he
        apply hi
        ext i
        by_cases h : i < n+1
        · exact (Prod.mk.inj (he i h)).1
        rw [coeff_eq_zero_of_natDegree_lt (by rw [hd];omega),
          coeff_eq_zero_of_natDegree_lt (by rw [hd];omega)]
    _ ≤ _ := by
      let F := (range (n+1)).filter fun i => ¬2*D < i
      have hsub : F ⊆ range (2*D+1) := by intro i hi; simp [F] at hi; simp;omega
      have hcard := card_le_card hsub
      rw [card_range] at hcard
      calc
        _ ≤ ∏ i ∈ range (n+1), (if ¬2*D < i then C else 1) * rate M t := by
          apply prod_le_prod (fun _ _ => hb _)
          intro i _
          unfold b; split_ifs <;> first | linarith | nlinarith
        _ = C^F.card * rate M t ^ (n+1) := by
          rw [prod_mul_distrib,← prod_filter,prod_const,prod_const,card_range]
        _ ≤ _ := by gcongr
end Twin

open IntermediateField Module
variable {p : ℕ} [Fact p.Prime]
-- A nongenerator lies in a proper subfield of dimension at most half.
set_option maxHeartbeats 1200000 in
lemma few (K : Type) [Field K] [Fintype K] [Algebra (ZMod p) K]
    {k : ℕ} (hk : finrank (ZMod p) K = k) :
    (univ.filter fun x : K => (ZMod p)⟮x⟯ ≠ ⊤).card < p^(k/2+1) := by
  have hp := (Fact.out : p.Prime).two_le
  let R (i : ℕ) := ((X : K[X])^(p^i) - X).roots.toFinset
  refine lt_of_le_of_lt (card_le_card (t := (Icc 1 (k/2)).biUnion R) ?_) (lt_of_le_of_lt
    card_biUnion_le (lt_of_le_of_lt (sum_le_sum ?_) (Nat.geomSum_lt (s := Icc 1 (k/2)) hp
      (fun i hi => by simp at hi; omega))))
  · intro x hx
    let L := (ZMod p)⟮x⟯
    have hn : finrank L K ≠ 1 := mt finrank_eq_one_iff_eq_top.mp (mem_filter.mp hx).2
    have hpos : 0 < finrank L K := finrank_pos
    have hd : finrank (ZMod p) L * finrank L K = k := (finrank_mul_finrank ..).trans hk
    let i := finrank (ZMod p) L
    have hi : 0 < i := finrank_pos
    have hle : i*2 ≤ k := hd ▸ Nat.mul_le_mul_left i (by omega)
    refine mem_biUnion.mpr ⟨i,mem_Icc.mpr ⟨hi,by omega⟩,Multiset.mem_toFinset.mpr
      ((mem_roots ?_).mpr ?_)⟩
    · intro he
      have he' := congrArg natDegree (sub_eq_zero.mp he)
      rw [natDegree_X_pow,natDegree_X] at he'
      exact (one_lt_pow₀ hp hi.ne').ne' he'
    · letI := Fintype.ofFinite L
      have h := FiniteField.pow_card (⟨x,mem_adjoin_simple_self _ _⟩ : L)
      rw [Module.card_eq_pow_finrank (K := ZMod p),ZMod.card] at h
      change eval x _ = 0
      rw [eval_sub,eval_pow,eval_X,sub_eq_zero]
      exact congrArg (fun a : L => (a : K)) h
  · intro i hi
    refine le_trans (Multiset.toFinset_card_le _) ((card_roots' _).trans ((natDegree_sub_le ..).trans ?_))
    rw [natDegree_X_pow,natDegree_X]
    exact max_le le_rfl (one_le_pow₀ (by omega))

-- Prescribe norm (-1)^k to prescribe constant term one. Discard all
-- nongenerators and allow at most k roots per minimal polynomial.
set_option maxHeartbeats 1200000 in
lemma gauss (p k : ℕ) [Fact p.Prime] (hk : 8 ≤ k) :
    ∃ s : Finset (ZMod p)[X], p^k ≤ 2*p*k*s.card ∧
      ∀ f ∈ s, f.Monic ∧ f.natDegree = k ∧ f.coeff 0 = 1 ∧ Irreducible f := by
  let K := GaloisField p k
  letI := Fintype.ofFinite K
  have hr : finrank (ZMod p) K = k := GaloisField.finrank p (by omega)
  let N := Algebra.norm (ZMod p) (S := K)
  let c := (-1 : ZMod p)^k
  have hc : c ≠ 0 := by unfold c; simp
  let S := univ.filter fun x : K => N x = c
  have hS : p^k - 1 ≤ p*S.card := by
    choose b hb using FiniteField.norm_surjective (ZMod p) K
    let f (x : K) := (N x, x * b (c / N x))
    have h : (univ.erase (0 : K)).card ≤ ((univ : Finset (ZMod p)) ×ˢ S).card := by
      apply card_le_card_of_injOn f
      · intro x hx
        have hz : N x ≠ 0 := Algebra.norm_ne_zero_iff.mpr (mem_erase.mp hx).1
        simp only [mem_coe,f,mem_product,mem_univ,true_and,S,mem_filter,map_mul]
        rw [show N _ = _ from hb (c / N x),mul_div_cancel₀ _ hz]
      · intro x hx y hy he
        have hz : N y ≠ 0 := Algebra.norm_ne_zero_iff.mpr (mem_erase.mp hy).1
        have hb' : b (c / N y) ≠ 0 := Algebra.norm_ne_zero_iff.mp
          ((hb _).symm ▸ div_ne_zero hc hz : N (b (c / N y)) ≠ 0)
        obtain ⟨h1,h2⟩ := Prod.mk.inj he
        rw [h1] at h2
        exact mul_right_cancel₀ hb' h2
    rw [card_erase_of_mem (mem_univ _),card_product,card_univ,card_univ,ZMod.card,
      ← Nat.card_eq_fintype_card,GaloisField.card p k (by omega)] at h
    exact h
  let T := S.filter fun x => (ZMod p)⟮x⟯ = ⊤
  have ht : p^k ≤ 2*p*T.card := by
    have hp := (Fact.out : p.Prime).two_le
    have h := card_filter_add_card_filter_not (s := S) (fun x => (ZMod p)⟮x⟯ = ⊤)
    have he := lt_of_le_of_lt (card_le_card (filter_subset_filter _ (subset_univ S))) (few K hr)
    change T.card + (S.filter fun x => (ZMod p)⟮x⟯ ≠ ⊤).card = S.card at h
    have hb : 2*p*p^(k/2+1) ≤ p^k := by
      calc
        _ ≤ p*p*p^(k/2+1) := by gcongr
        _ = p^(1+1+(k/2+1)) := by ring
        _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
    have h1 : p*S.card + 1 ≤ p*T.card + p*p^(k/2+1) := by
      nlinarith [Nat.mul_le_mul_left p (show S.card + 1 ≤ T.card + p^(k/2+1) by omega)]
    nlinarith [show p^k ≤ p*S.card+1 by omega]
  let m := minpoly (ZMod p) (B := K)
  have spec : ∀ f ∈ T.image m, f.Monic ∧ f.natDegree = k ∧ f.coeff 0 = 1 ∧ Irreducible f := by
    intro f hf
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hf
    obtain ⟨hx,htop⟩ := mem_filter.mp hx
    have hi := IsIntegral.of_finite (ZMod p) x
    have ha : Algebra.adjoin (ZMod p) {x} = ⊤ := by
      rw [← adjoin_simple_toSubalgebra_of_isAlgebraic hi.isAlgebraic,htop]; rfl
    let B := PowerBasis.ofAdjoinEqTop hi ha
    have hdim := B.finrank.symm.trans hr
    have hd := B.natDegree_minpoly
    have hn := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly B
    rw [hdim,show B.gen = x from PowerBasis.ofAdjoinEqTop_gen _ _] at hd hn
    refine ⟨minpoly.monic hi,hd,?_,minpoly.irreducible hi⟩
    exact mul_left_cancel₀ hc (hn.symm.trans (((mem_filter.mp hx).2).trans (mul_one c).symm))
  refine ⟨_,ht.trans ?_,spec⟩
  rw [mul_assoc (2*p)]
  apply Nat.mul_le_mul_left
  apply card_le_mul_card_image_of_maps_to (fun x hx => mem_image_of_mem m hx)
  intro f hf
  refine le_trans (card_le_card (t := (f.aroots K).toFinset) ?_) ((Multiset.toFinset_card_le _).trans
    ((card_roots' _).trans (natDegree_map_le.trans (spec f hf).2.1.le)))
  intro x hx
  rw [Multiset.mem_toFinset,mem_aroots]
  exact ⟨(spec f hf).1.ne_zero, (mem_filter.mp hx).2 ▸ minpoly.aeval _ _⟩

section Poly
variable {R : Type} [CommRing R] [IsDomain R] {n : ℕ}
def makeP (a : Fin n → R) : R[X] := X^n + ∑ j : Fin n, C (a j) * X^j.val

set_option maxHeartbeats 1200000 in
lemma digit (a : Fin n → R) (i : Fin n) : (makeP a).coeff i.val = a i := by
  rw [makeP,coeff_add,coeff_X_pow,if_neg (by omega),zero_add,finsetSum_coeff,
    sum_eq_single i]
  · simp
  · intro j _ h
    rw [coeff_C_mul_X_pow,if_neg]
    exact fun e => h (Fin.ext e.symm)
  · simp

set_option maxHeartbeats 1200000 in
lemma topP (a : Fin n → R) : (makeP a).Monic ∧ (makeP a).natDegree = n := by
  have h : (makeP a).coeff n = 1 := by
    rw [makeP,coeff_add,coeff_X_pow,if_pos rfl,finsetSum_coeff,sum_eq_zero,add_zero]
    intro j _
    rw [coeff_C_mul_X_pow,if_neg (by omega)]
  have hd : (makeP a).natDegree = n := by
    refine le_antisymm (natDegree_add_le_of_degree_le ?_ ?_) (le_natDegree_of_ne_zero (by rw [h];simp))
    · simp
    apply natDegree_sum_le_of_forall_le
    intro j _
    exact (natDegree_C_mul_le ..).trans (by simp)
  exact ⟨by rw [Monic.def,leadingCoeff,hd,h],hd⟩

set_option maxHeartbeats 1200000 in
lemma sameP {a b : R[X]} (ha : a.Monic) (hb : b.Monic)
    (h : a.natDegree = n) (g : b.natDegree = n)
    (he : ∀ i < n, a.coeff i = b.coeff i) : a = b := by
  ext i
  rcases lt_trichotomy i n with hi|hi|hi
  · exact he i hi
  · subst i
    have ha' := ha.leadingCoeff
    have hb' := hb.leadingCoeff
    rw [leadingCoeff,h] at ha'
    rw [leadingCoeff,g] at hb'
    exact ha'.trans hb'.symm
  rw [coeff_eq_zero_of_natDegree_lt (by omega),coeff_eq_zero_of_natDegree_lt (by omega)]

def Pal (a : R[X]) := a.Monic ∧ a.coeff 0 = 1 ∧ a.reverse = a
def FreeP (a : R[X]) := ∀ b, Pal b → b ∣ a → b.natDegree = 0

set_option maxHeartbeats 1200000 in
lemma stripP (a : R[X]) (ha : a.Monic) (ha0 : a.coeff 0 = 1) :
    ∃ b c, a = b*c ∧ Pal b ∧ c.Monic ∧ c.coeff 0 = 1 ∧ FreeP c := by
  by_cases h : FreeP a
  · exact ⟨1,a,(one_mul _).symm,⟨monic_one,by simp,by simpa using reverse_C (1:R)⟩,ha,ha0,h⟩
  unfold FreeP at h
  push Not at h
  obtain ⟨d,hd,⟨e,rfl⟩,hne⟩ := h
  have he := hd.1.of_mul_monic_left ha
  rw [mul_coeff_zero,hd.2.1,one_mul] at ha0
  have hlt : e.natDegree < (d*e).natDegree := by
    rw [natDegree_mul hd.1.ne_zero he.ne_zero]; omega
  obtain ⟨b,c,eq,hb,hc⟩ := stripP e he ha0
  exact ⟨d*b,c,by rw [eq,mul_assoc],⟨hd.1.mul hb.1,by simp [mul_coeff_zero,hd.2.1,hb.2.1],
    by rw [reverse_mul_of_domain,hd.2.2,hb.2.2]⟩,hc⟩
termination_by a.natDegree

set_option maxHeartbeats 1200000 in
lemma palcount [Fintype R] (s : Finset R[X]) (d : ℕ)
    (h : ∀ f ∈ s, Pal f ∧ f.natDegree = d) :
    s.card ≤ (Fintype.card R)^(d/2+1) := by
  let g := fun f : R[X] => fun i : Fin (d/2+1) => f.coeff i.val
  have hi : Set.InjOn g s := by
    intro a ha b hb he
    obtain ⟨ha',ea⟩ := h a ha
    obtain ⟨hb',eb⟩ := h b hb
    apply sameP ha'.1 hb'.1 ea eb
    intro i hi
    by_cases hil : i ≤ d/2
    · exact congrFun he ⟨i,by omega⟩
    rw [← ha'.2.2,← hb'.2.2,coeff_reverse,coeff_reverse,ea,eb,revAt_le hi.le]
    exact congrFun he ⟨d-i,by omega⟩
  have hh := card_le_univ (s.image g)
  rwa [card_image_of_injOn hi,Fintype.card_fun,Fintype.card_fin] at hh
end Poly
def Large (p n d : ℕ) [Fact p.Prime] (F : (ZMod p)[X]) :=
  F.Monic ∧ F.natDegree = n ∧ F.coeff 0 = 1 ∧
  ∃ a b, F = a*b ∧ a.Monic ∧ FreeP a ∧ a.natDegree ≤ d ∧ b.Monic ∧ Irreducible b

section Mass
variable (p : ℕ) [Fact p.Prime]
def mass (f : (ZMod p)[X]) : ℝ := 1 / (p:ℝ)^f.natDegree

set_option maxHeartbeats 1200000 in
lemma massPal (s : Finset (ZMod p)[X]) (h : ∀ f ∈ s, Pal f) :
    ∑ f ∈ s, mass p f ≤ 4*p := by
  have hp : (2:ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hp' : (0:ℝ) < p := by linarith
  let D := s.sup natDegree
  have step (d : ℕ) : ∑ f ∈ s.filter (fun f => f.natDegree = d), mass p f ≤
      p * (1/2:ℝ)^(d/2) := by
    let u := s.filter fun f => f.natDegree = d
    have hu := palcount u d fun f hf =>
      ⟨h f (mem_filter.mp hf).1,(mem_filter.mp hf).2⟩
    rw [ZMod.card] at hu
    calc
      _ = ∑ _f ∈ u, 1 / (p:ℝ)^d := sum_congr rfl fun f hf => by
        unfold mass; rw [(mem_filter.mp hf).2]
      _ = (u.card:ℝ) / p^d := by simp [div_eq_mul_inv]
      _ ≤ (p:ℝ)^(d/2+1) / p^(d/2+d/2) := by
        apply div_le_div₀ (by positivity) (by exact_mod_cast hu) (by positivity)
        exact pow_le_pow_right₀ (by linarith) (by omega)
      _ = (p:ℝ)*(1/p)^(d/2) := by rw [pow_succ,pow_add,div_pow,one_pow]; field_simp
      _ ≤ _ := by gcongr
  rw [← sum_fiberwise_of_maps_to (g := natDegree) (t := range (D+1))
    (fun a ha => mem_range.mpr (Nat.lt_succ_of_le (le_sup ha)))]
  refine le_trans (sum_le_sum fun d _ => step d) ?_
  have bound (n : ℕ) : ∑ d ∈ range (2*n), (p:ℝ)*(1/2:ℝ)^(d/2) =
      4*p*(1-(1/2:ℝ)^n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ,sum_range_succ,sum_range_succ,ih,
        show (2*n+1)/2 = n by omega,show 2*n/2=n by omega,pow_succ]
      ring
  refine le_trans (sum_le_sum_of_subset_of_nonneg (range_mono
    (show D+1 ≤ 2*(D+1) by omega)) (fun _ _ _ => by positivity)) ?_
  rw [bound]
  exact mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity))
-- Give a degree-d polynomial weight p^(-d). Stripping palindromic divisors
-- costs a bounded factor in total weight, uniformly in the cutoff D.
set_option maxHeartbeats 1200000 in
lemma supply (D : ℕ) :
    ∃ s : Finset (ZMod p)[X], (D:ℝ) ≤ 4*p*p*∑ f ∈ s, mass p f ∧
      ∀ f ∈ s, f.Monic ∧ f.coeff 0 = 1 ∧ FreeP f ∧ f.natDegree ≤ D := by
  have hp : (0:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  let A := Σ i : Fin D, Fin i.val → ZMod p
  let F (a : A) := makeP (Fin.cons (1 : ZMod p) a.2)
  have spec (a : A) : (F a).Monic ∧ (F a).natDegree = a.1.val+1 ∧ (F a).coeff 0 = 1 := by
    refine ⟨(topP _).1,(topP _).2,?_⟩
    simpa using digit (Fin.cons (1 : ZMod p) a.2) 0
  have hi : Function.Injective F := by
    rintro ⟨i,x⟩ ⟨j,y⟩ h
    have he := (spec ⟨i,x⟩).2.1.symm.trans ((congrArg natDegree h).trans (spec ⟨j,y⟩).2.1)
    have : i = j := Fin.ext (Nat.succ.inj he)
    subst j
    have : x = y := by
      funext l
      have he' := congrArg (fun f : (ZMod p)[X] => f.coeff l.succ.val) h
      simpa only [F,digit,Fin.cons_succ] using he'
    rw [this]
  have total : ∑ a : A, mass p (F a) = (D:ℝ)/p := by
    rw [Fintype.sum_sigma]
    calc
      _ = ∑ _ : Fin D, (1:ℝ)/p := by
        apply sum_congr rfl
        intro i _
        simp only [mass,(spec _).2.1,sum_const,card_univ,Fintype.card_fun,
          Fintype.card_fin,ZMod.card,nsmul_eq_mul,Nat.cast_pow,pow_succ]
        field_simp
      _ = _ := by simp [div_eq_mul_inv]
  choose b c he hb hc h0 hf using fun a : A => stripP (F a) (spec a).1 (spec a).2.2
  let B := univ.image b
  let C' := univ.image c
  have hdeg (a : A) : (b a).natDegree + (c a).natDegree = a.1.val+1 := by
    rw [← natDegree_mul (hb a).1.ne_zero (hc a).ne_zero,← he,(spec a).2.1]
  refine ⟨C',?_,?_⟩
  · have hB := massPal p B (by
      intro f h; obtain ⟨a,_,rfl⟩ := mem_image.mp h; exact hb a)
    let g := fun a => (b a,c a)
    have inj : Function.Injective g := by
      intro a a' hh
      obtain ⟨h1,h2⟩ := Prod.mk.inj hh
      apply hi
      rw [he,he a',h1,h2]
    have H : (D:ℝ)/p ≤ 4*p*∑ f ∈ C', mass p f := by
      calc
        _ = ∑ a ∈ univ.image g, mass p a.1 * mass p a.2 := by
          rw [← total,sum_image inj.injOn]
          apply sum_congr rfl
          intro a _
          simp only [g,mass,(spec a).2.1,← hdeg a,pow_add,one_div,mul_inv]
        _ ≤ ∑ a ∈ B ×ˢ C', mass p a.1 * mass p a.2 := by
          apply sum_le_sum_of_subset_of_nonneg
          · intro a ha
            obtain ⟨i,hi',rfl⟩ := mem_image.mp ha
            exact mem_product.mpr ⟨mem_image_of_mem b hi',mem_image_of_mem c hi'⟩
          · intros; unfold mass; positivity
        _ = (∑ f ∈ B, mass p f)*(∑ f ∈ C',mass p f) := by rw [sum_product,sum_mul];simp [mul_sum]
        _ ≤ _ := mul_le_mul_of_nonneg_right hB (sum_nonneg fun _ _ => by unfold mass; positivity)
    exact (div_le_iff₀ hp).mp H |>.trans_eq (by ring)
  · intro f h
    obtain ⟨a,_,rfl⟩ := mem_image.mp h
    exact ⟨hc a,h0 a,hf a,by have := hdeg a;omega⟩
end Mass

section Product
variable {p n D : ℕ} [Fact p.Prime]
set_option maxHeartbeats 1200000 in
lemma uniqBig {a b c d : (ZMod p)[X]} (e : a*b = c*d)
    (ha : a.Monic) (hb : b.Monic) (hc : c.Monic) (hd : d.Monic)
    (hi : Irreducible b) (hj : Irreducible d) (hlt : c.natDegree < b.natDegree) :
    a = c ∧ b = d := by
  have h : b ∣ c*d := e ▸ dvd_mul_left b a
  have hdv := (hi.prime.dvd_or_dvd h).resolve_left fun h' =>
    hlt.not_ge (natDegree_le_of_dvd h' hc.ne_zero)
  have hbd := eq_of_monic_of_associated hb hd (associated_of_dvd_dvd hdv
    (hi.dvd_symm hj hdv))
  exact ⟨mul_right_cancel₀ hd.ne_zero (hbd ▸ e : a*d = c*d),hbd⟩

-- Multiply each cofactor by a complementary large irreducible. The latter
-- is unique, so the resulting products can be counted without multiplicity.
set_option maxHeartbeats 1200000 in
lemma many (p : ℕ) [Fact p.Prime] (hn : 2*D+8 ≤ n) :
    ∃ v : Finset (ZMod p)[X], (D:ℝ)*p^n ≤ 8*(p:ℝ)^3*n*v.card ∧
      ∀ f ∈ v, Large p n D f := by
  obtain ⟨s,hs,hspec⟩ := supply p D
  have deg (a : s) := (hspec a a.property).2.2.2
  choose t ht ht' using fun a : s => gauss p (n-a.val.natDegree) (by have := deg a; omega)
  let u := s.attach.sigma t
  let g := fun z : Σ _a : s, (ZMod p)[X] => z.1.val * z.2
  have hi : Set.InjOn g u := by
    rintro ⟨a,b⟩ h ⟨c,d⟩ h' he
    obtain ⟨hb,eb,_,ib⟩ := ht' a b (mem_sigma.mp h).2
    obtain ⟨hd,_,_,id'⟩ := ht' c d (mem_sigma.mp h').2
    change a.val * b = c.val * d at he
    obtain ⟨ea,rfl⟩ := uniqBig he (hspec a a.property).1 hb (hspec c c.property).1 hd ib id'
      (by have := deg a; have := deg c;omega)
    rw [show a = c from Subtype.ext ea]
  refine ⟨u.image g,?_,?_⟩
  · rw [card_image_of_injOn hi,show u = _ from (rfl : u = s.attach.sigma t),card_sigma,Nat.cast_sum]
    have hsum : (∑ f ∈ s, mass p f)*p^n ≤ 2*(p:ℝ)*n*∑ a ∈ s.attach, ((t a).card:ℝ) := by
      rw [← sum_attach,sum_mul,mul_sum]
      apply sum_le_sum
      intro a _
      have h := deg a
      have hp : (0:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
      calc
        _ = (p:ℝ)^(n-a.val.natDegree) := by
          unfold mass; rw [pow_sub₀ _ hp.ne' (by omega)];ring
        _ ≤ 2*(p:ℝ)*(↑(n-a.val.natDegree):ℝ)*(t a).card := by exact_mod_cast ht a
        _ ≤ _ := by gcongr;omega
    calc
      _ ≤ (4*p*p*∑ f ∈ s, mass p f)*p^n := by gcongr
      _ = 4*p*p*((∑ f ∈ s, mass p f)*p^n) := by ring
      _ ≤ 4*p*p*(2*(p:ℝ)*n*∑ a ∈ s.attach, ((t a).card:ℝ)) := by gcongr
      _ = _ := by ring
  · intro f hf
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp hf
    obtain ⟨hb,eb,b0,ib⟩ := ht' a b (mem_sigma.mp hab).2
    obtain ⟨ha,a0,fa,da⟩ := hspec a a.property
    exact ⟨ha.mul hb, by simp only [g,natDegree_mul ha.ne_zero hb.ne_zero,eb];omega,
      by simp [g,mul_coeff_zero,a0,b0],a,b,rfl,ha,fa,da,hb,ib⟩
end Product

variable {M n p D : ℕ}
abbrev Dig (M n : ℕ) := Fin n → Fin (M+1)
def pol (a : Dig M n) := Green93.monicPoly fun j => (a j : ℕ)
set_option maxHeartbeats 1200000 in
lemma polspec (a : Dig M n) : (pol a).Monic ∧ (pol a).natDegree = n :=
  topP fun j => ((a j).val : ℤ)
set_option maxHeartbeats 1200000 in
lemma pdigit (a : Dig M n) (i : Fin n) : (pol a).coeff i.val = (a i).val :=
  digit (fun j => ((a j).val : ℤ)) i
set_option maxHeartbeats 1200000 in
lemma pinj : Function.Injective (pol (M := M) (n := n)) := by
  intro a b h
  funext i
  apply Fin.ext
  exact_mod_cast ((pdigit a i).symm.trans ((congrArg (fun f : ℤ[X] => f.coeff i.val) h).trans
    (pdigit b i)))

def nice (M n p D : ℕ) [Fact p.Prime] :=
  univ.filter fun a : Dig M n => (pol a).coeff 0 = 1 ∧
    Large p n D ((pol a).map (Int.castRingHom (ZMod p)))

-- Lift every nonconstant digit independently, keeping the constant one.
set_option maxHeartbeats 1200000 in
lemma lift_count [Fact p.Prime] (hM : 1 ≤ M) {q : ℕ} (hm : M+1 = p*q)
    (v : Finset (ZMod p)[X]) (hv : ∀ f ∈ v, Large p (n+1) D f) :
    v.card * q^n ≤ (nice M (n+1) p D).card := by
  have hp := (Fact.out : p.Prime).pos
  let F (z : (ZMod p)[X] × (Fin n → Fin q)) : Dig M (n+1) :=
    Fin.cons ⟨1,by omega⟩ fun i : Fin n =>
      ⟨(z.1.coeff i.succ.val).val + p*(z.2 i).val,by
        have := ZMod.val_lt (z.1.coeff i.succ.val)
        have hh := Nat.mul_le_mul_left p (z.2 i).isLt
        rw [Nat.mul_succ] at hh
        omega⟩
  let u := v ×ˢ (univ : Finset (Fin n → Fin q))
  have F0 (z) : (pol (F z)).coeff 0 = 1 := by simpa [F] using pdigit (F z) 0
  have eq (z) (hz : z ∈ u) : (pol (F z)).map (Int.castRingHom (ZMod p)) = z.1 := by
    obtain ⟨hf,hd,h0,_⟩ := hv z.1 (mem_product.mp hz).1
    obtain ⟨ha,he⟩ := polspec (F z)
    apply sameP (ha.map _) hf ((ha.natDegree_map _).trans he) hd
    intro i hi
    rw [coeff_map]
    cases i with
    | zero => simp [F0,h0]
    | succ j =>
      let l : Fin n := ⟨j,by omega⟩
      change Int.castRingHom (ZMod p) ((pol (F z)).coeff l.succ.val) = z.1.coeff l.succ.val
      rw [pdigit]
      simp [F]
  have hi : Set.InjOn F u := by
    intro x hx y hy h
    have he := (eq x hx).symm.trans (by rw [h,eq y hy])
    apply Prod.ext he
    funext i
    have hh := congrArg Fin.val (congrFun h i.succ)
    simp only [F,Fin.cons_succ,he] at hh
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left hp (Nat.add_left_cancel hh))
  simpa [u,Fintype.card_fun] using card_le_card_of_injOn (s := u) (t := nice M (n+1) p D)
    F (fun z hz => mem_filter.mpr ⟨mem_univ _, F0 z,by rw [eq z hz];exact hv _ (mem_product.mp hz).1⟩) hi

set_option maxHeartbeats 1200000 in
lemma posfactor (a : Dig M n) (h0 : (pol a).coeff 0 = 1)
    (g : ℤ[X]) (hg : g.Monic) (hd : 0 < g.natDegree) (hv : g ∣ pol a) :
    0 < g.coeff 0 := by
  by_contra! h
  let φ := Int.castRingHom ℝ
  let G := g.map φ
  have hdeg : 0 < G.degree := by
    rw [degree_eq_natDegree (hg.map φ).ne_zero,hg.natDegree_map];exact_mod_cast hd
  have ht := G.tendsto_atTop_of_leadingCoeff_nonneg hdeg (by rw [(hg.map φ).leadingCoeff];simp)
  obtain ⟨b,hb,hb'⟩ := ((eventually_ge_atTop (0:ℝ)).and (ht.eventually
    (eventually_ge_atTop 0))).exists
  have hz : G.eval 0 ≤ 0 := by
    rw [← coeff_zero_eq_eval_zero,coeff_map];simpa [φ] using h
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc hb G.continuous.continuousOn
    (show (0:ℝ) ∈ Set.Icc (G.eval 0) (G.eval b) from ⟨hz,hb'⟩)
  have hev : ((pol a).map φ).eval x = 0 := by
    obtain ⟨f,hf⟩ := Polynomial.map_dvd φ hv
    rw [hf,eval_mul,show (g.map φ).eval x = 0 from he,zero_mul]
  rcases hx.1.eq_or_lt with h'|h'
  · subst x
    simp [← coeff_zero_eq_eval_zero,coeff_map,h0] at hev
  have hpos : 0 < ((pol a).map φ).eval x := by
    simp only [pol,Green93.monicPoly,Polynomial.map_add,Polynomial.map_pow,Polynomial.map_X,
      Polynomial.map_sum,Polynomial.map_mul,Polynomial.map_C,eval_add,eval_pow,eval_X,
      eval_finsetSum,eval_mul,eval_C,φ,Int.coe_castRingHom,Int.cast_natCast]
    exact add_pos_of_pos_of_nonneg (by positivity) (sum_nonneg fun _ _ => by positivity)
  exact hpos.ne' hev

-- The large irreducible must divide the larger factor modulo p. Cancel it
-- to see that the smaller factor divides the palindrome-free cofactor.
set_option maxHeartbeats 1200000 in
lemma smallfactor [Fact p.Prime] (hn : 2*D < n) {a : Dig M n} (ha : a ∈ nice M n p D)
    (hir : ¬Irreducible (pol a)) :
    ∃ g f : ℤ[X], g*f = pol a ∧ g.coeff 0 = 1 ∧ f.coeff 0 = 1 ∧ g.Monic ∧
      g.natDegree ≤ D ∧ g.reverse ≠ g := by
  obtain ⟨ha0,_,_,_,A,B,hab,hm,hfree,hD,hB,hI⟩ := (mem_filter.mp ha).2
  obtain ⟨hm',hd⟩ := polspec a
  have hne : pol a ≠ 1 := by intro h; rw [h,natDegree_one] at hd; omega
  rw [hm'.irreducible_iff_natDegree',not_and] at hir
  have hh := hir hne
  push Not at hh
  obtain ⟨f,g,hf,hg,hfg,hgdeg⟩ := hh
  rw [mem_Ioc,hd] at hgdeg
  have h0 := posfactor a ha0 g hg hgdeg.1 ⟨f,by rw [mul_comm,hfg]⟩
  rw [← hfg,mul_coeff_zero] at ha0
  have hg0 : g.coeff 0 = 1 := by
    rcases Int.isUnit_iff.mp (isUnit_iff_exists_inv.mpr ⟨f.coeff 0,(mul_comm _ _).trans ha0⟩ : IsUnit (g.coeff 0)) with e|e <;> omega
  rw [hg0,mul_one] at ha0
  let φ := Int.castRingHom (ZMod p)
  have hmul : f.map φ * g.map φ = A*B := by rw [← Polynomial.map_mul,hfg]; exact hab
  have hdB : n = A.natDegree + B.natDegree := by
    rw [← natDegree_mul hm.ne_zero hB.ne_zero,← hab,hm'.natDegree_map,hd]
  have hdiv : B ∣ f.map φ := by
    have hv : B ∣ f.map φ * g.map φ := by rw [hmul]; exact dvd_mul_left _ _
    apply (hI.prime.dvd_or_dvd hv).resolve_right
    intro h
    have hle := natDegree_le_of_dvd h (hg.map φ).ne_zero
    rw [hg.natDegree_map] at hle
    omega
  obtain ⟨c,hc⟩ := hdiv
  have hv : g.map φ ∣ A := by
    refine ⟨c,mul_left_cancel₀ hB.ne_zero ?_⟩
    rw [hc] at hmul
    linear_combination -hmul
  have hs := natDegree_le_of_dvd hv hm.ne_zero
  rw [hg.natDegree_map] at hs
  refine ⟨g,f,by rw [mul_comm,hfg],hg0,ha0,hg,hs.trans hD,fun he => ?_⟩
  have hpal : Pal (g.map φ) := by
    refine ⟨hg.map φ,by simp [coeff_map,hg0],?_⟩
    rw [reverse,hg.natDegree_map,reflect_map,show reflect g.natDegree g = g from he]
  have hz := hfree _ hpal hv
  rw [hg.natDegree_map] at hz
  omega

-- Choose a block length K so that the strict loss absorbs the initial cost.
set_option maxHeartbeats 1200000 in
lemma decay {C r b : ℝ} (hc : 1 ≤ C) (hr : 1 ≤ r) (hb : r < b) :
    ∃ K : ℕ, 4 ≤ K ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      C^(2*(n/K)+1)*r^(n+1) ≤ ε*b^n := by
  have hC : 0 < C := by linarith
  have hR : 0 < r := by linarith
  have hB : 0 < b := by linarith
  have h : r/b < 1 := (div_lt_one hB).mpr hb
  have h0 : 0 ≤ r/b := by positivity
  obtain ⟨K,hK,hsmall⟩ := ((eventually_ge_atTop (4:ℕ)).and
    ((tendsto_pow_atTop_nhds_zero_of_lt_one h0 h).eventually
      (gt_mem_nhds (show (0:ℝ) < 1/C^2 by positivity)))).exists
  have he : C^2*(r/b)^K < 1 := by
    rw [mul_comm]
    exact (lt_div_iff₀ (by positivity)).mp hsmall
  refine ⟨K,hK,fun ε hε => ?_⟩
  have hdiv : Tendsto (fun n : ℕ => n/K) atTop atTop := by
    refine tendsto_atTop.2 fun m => ?_
    filter_upwards [eventually_ge_atTop (m*K)] with n hn
    exact (Nat.le_div_iff_mul_le (by omega)).mpr hn
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) he).comp
    hdiv
  filter_upwards [ht.eventually (gt_mem_nhds (show (0:ℝ) < ε/(C*r) by positivity))] with n hn
  apply (div_le_iff₀ (by positivity)).mp
  calc
    _ = C*r*((C^2)^(n/K)*(r/b)^n) := by rw [pow_succ,pow_mul,pow_succ,div_pow];ring
    _ ≤ C*r*((C^2)^(n/K)*(r/b)^(K*(n/K))) := by
      gcongr ?_ * (_ * ?_)
      exact pow_le_pow_of_le_one h0 h.le (Nat.mul_div_le n K)
    _ = (C^2*(r/b)^K)^(n/K)*(C*r) := by rw [pow_mul,mul_pow];ring
    _ ≤ ε := ((lt_div_iff₀ (by positivity)).mp hn).le

def bad (M n p D : ℕ) [Fact p.Prime] :=
  (nice M n p D).filter fun a => ¬Irreducible (pol a)

set_option maxHeartbeats 1200000 in
lemma negligible (hM : 1 ≤ M) :
    ∃ K : ℕ, 4 ≤ K ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∀ p : ℕ, ∀ [Fact p.Prime], ((bad M n p (n/K)).card : ℝ) ≤ ε*((M:ℝ)+1)^n := by
  have hp : (0:ℝ) < M := by exact_mod_cast hM
  let t : ℝ := 1/2/(M:ℝ)^2
  have ht : 0 < t := by unfold t; positivity
  have hm : t * M ^ 2 ≤ 1 / 2 := (div_mul_cancel₀ _ (by positivity : (M:ℝ)^2 ≠ 0)).le
  obtain ⟨C,hC,hearly⟩ := early M ht
  have hr : 1 ≤ rate M t := le_trans (show (1:ℝ) ≤ M by exact_mod_cast hM)
    ((le_add_of_nonneg_right (exp_pos _).le).trans (le_max_right ..))
  obtain ⟨K,hK,hdec⟩ := decay hC hr (rate_lt M ht)
  refine ⟨K,hK,fun ε hε => ?_⟩
  filter_upwards [hdec ε hε,eventually_ge_atTop 1] with n hn hn'
  intro p inst
  have hD : 2*(n/K) < n := by
    have h := (Nat.mul_le_mul_right (n/K) hK).trans (Nat.mul_div_le n K)
    omega
  let s := bad M n p (n/K)
  choose g f he hg hf hmon hdeg has using fun a : s =>
    smallfactor hD (mem_filter.mp a.property).1 (mem_filter.mp a.property).2
  let u (a : s) : Twin (n/K) := ⟨g a,f a,hg a,hf a,hmon a,hdeg a,has a⟩
  have hu (a : s) : (u a).P = pol a.val := he a
  let x (i : ℕ) (a : s) : Fin (M+1) := if hi : i < n then a.val ⟨i,hi⟩ else ⟨1,by omega⟩
  have hx (i) (hi : i < n+1) (a : s) : (u a).P.coeff i = (x i a).val := by
    rw [hu]
    unfold x
    split
    · rename_i h;exact pdigit a.val ⟨i,h⟩
    · have h := (polspec a.val).1.leadingCoeff
      rw [leadingCoeff,(polspec a.val).2] at h
      rw [show i=n by omega,h]; simp
  have hd (a : s) : (u a).P.natDegree = n := by rw [hu,(polspec a.val).2]
  have hi : Function.Injective fun a => (u a).P := by
    intro a b e
    exact Subtype.ext (pinj ((hu a).symm.trans (e.trans (hu b))))
  apply le_trans _ hn
  simpa [s] using Twin.count hM ht hm hC hearly u x hx hd hi

set_option maxHeartbeats 1200000 in
lemma lift_alg {M p q n D K : ℕ} (hm : M+1 = p*q) (hk : 0 < K)
    (hn : n+1 ≤ 2*K*D) (hD : 0 < D)
    {v w : ℕ} (h : (D:ℝ)*p^(n+1) ≤ 8*(p:ℝ)^3*(↑(n+1):ℝ)*v)
    (h' : v * q^n ≤ w) :
    ((M:ℝ)+1)^(n+1) ≤ (16*(p:ℝ)^3*K*q)*w := by
  have h1 : (↑(n+1):ℝ) ≤ 2*(K:ℝ)*D := by exact_mod_cast hn
  have h2 : (v:ℝ)*q^n ≤ w := by exact_mod_cast h'
  have h3 : (M:ℝ)+1 = p*(q:ℝ) := by exact_mod_cast hm
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < D by exact_mod_cast hD)
  calc
    _ = (D:ℝ)*p^(n+1)*q^(n+1) := by rw [h3,mul_pow,mul_assoc]
    _ ≤ 8*(p:ℝ)^3*(2*K*D)*v*q^(n+1) := by
      apply mul_le_mul_of_nonneg_right (h.trans _) (by positivity)
      gcongr
    _ = (D:ℝ)*(16*(p:ℝ)^3*K*q)*(v*q^n) := by ring
    _ ≤ _ := by rw [mul_assoc (D:ℝ)]; gcongr

set_option maxHeartbeats 1200000 in
lemma floorparam {n K : ℕ} (hk : 4 ≤ K) (hn : 4*K ≤ n) :
    2*(n/K)+8 ≤ n ∧ n ≤ 2*K*(n/K) ∧ 0 < n/K := by
  have hl : 4 ≤ n/K := (Nat.le_div_iff_mul_le (by omega)).mpr hn
  have h1 := (Nat.mul_le_mul_right (n/K) hk).trans (Nat.mul_div_le n K)
  have h2 := Nat.mod_add_div n K
  have h3 := Nat.mod_lt n (show 0 < K by omega)
  have h4 := Nat.mul_le_mul_left K hl
  rw [mul_assoc 2 K]
  omega

set_option maxHeartbeats 1200000 in
lemma prob_lower [Fact p.Prime] {δ : ℝ} (hδ : 0 < δ)
    (hv : 2*δ*((M:ℝ)+1)^n ≤ (nice M n p D).card)
    (hb : ((bad M n p D).card:ℝ) ≤ δ*((M:ℝ)+1)^n) :
    δ ≤ Green93.irreducibleProb M n := by
  let U := univ.filter fun a : Dig M n => (pol a).coeff 0 ≠ 0
  let V := univ.filter fun a : Dig M n => (pol a).coeff 0 ≠ 0 ∧ Irreducible (pol a)
  have h : nice M n p D ⊆ V ∪ bad M n p D := by
    intro a ha
    by_cases hi : Irreducible (pol a)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, by rw [(mem_filter.mp ha).2.1];simp,hi⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨ha,hi⟩)
  have hcard : ((nice M n p D).card:ℝ) ≤ V.card + ((bad M n p D).card:ℝ) := by
    exact_mod_cast (card_le_card h).trans (card_union_le ..)
  have hV : δ*((M:ℝ)+1)^n ≤ V.card := by linarith
  have hVU : V ⊆ U := fun a ha => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ha).2.1⟩
  have hU : 0 < (U.card:ℝ) :=
    lt_of_lt_of_le (by positivity : 0 < δ*((M:ℝ)+1)^n)
      (hV.trans (by exact_mod_cast card_le_card hVU))
  have hU' : (U.card:ℝ) ≤ ((M:ℝ)+1)^n := by
    have hh := card_le_univ U
    simp only [Dig,Fintype.card_fun,Fintype.card_fin] at hh
    exact_mod_cast hh
  change δ ≤ (V.card:ℝ)/U.card
  exact (le_div_iff₀ hU).mpr ((mul_le_mul_of_nonneg_left hU' hδ.le).trans hV)

set_option maxHeartbeats 1200000 in
lemma pointwise (M : ℕ) (hM : 1 ≤ M) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, δ ≤ Green93.irreducibleProb M n := by
  let p := (M+1).minFac
  haveI : Fact p.Prime := ⟨Nat.minFac_prime (by omega)⟩
  obtain ⟨q,hq⟩ := (Nat.minFac_dvd (M+1) : p ∣ M+1)
  obtain ⟨K,hK,hbad⟩ := negligible hM
  have hq' : 0 < q := Nat.pos_of_ne_zero fun e => by rw [e,mul_zero] at hq;omega
  have hp := (Fact.out : p.Prime).pos
  let c : ℝ := 16*(p:ℝ)^3*K*q
  have hc : 0 < c := by unfold c;positivity
  let δ := 1/c/2
  have hd : 0 < δ := by unfold δ; positivity
  refine ⟨δ,hd,?_⟩
  filter_upwards [hbad δ hd,eventually_ge_atTop (4*K)] with m hb hm
  obtain ⟨hn,h1,h2⟩ := floorparam hK hm
  obtain ⟨v,hv,hv'⟩ := many p hn
  apply prob_lower hd _ (hb p)
  cases m with
  | zero => omega
  | succ n =>
    have hw := lift_alg hq (by omega : 0 < K) h1 h2 hv (lift_count hM hq v hv')
    rw [show 2*δ = 1/c by unfold δ;ring,one_div,inv_mul_le_iff₀ hc]
    exact hw

set_option maxHeartbeats 1200000 in
lemma uniform (k : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ M : ℕ, 1 ≤ M → M ≤ k →
      δ ≤ Green93.irreducibleProb M n := by
  induction k with
  | zero => exact ⟨1,one_pos,Eventually.of_forall fun n M h h' => by omega⟩
  | succ k ih =>
    obtain ⟨d,hd,he⟩ := ih
    obtain ⟨c,hc,hf⟩ := pointwise (k+1) (by omega)
    refine ⟨min d c,lt_min hd hc,?_⟩
    filter_upwards [he,hf] with n hn hn'
    intro M hM h
    rcases Nat.eq_or_lt_of_le h with rfl|hl
    · exact (min_le_right ..).trans hn'
    exact (min_le_left ..).trans (hn M hM (by omega))
end ShiftBound

theorem OMA.solution : type_of% @Green93.green_93.variants.bskk_small := by
  obtain ⟨δ,hd,h⟩ := ShiftBound.uniform 33
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  exact ⟨δ,hd,N,fun M n hM hu hn => hN n hn M hM hu⟩

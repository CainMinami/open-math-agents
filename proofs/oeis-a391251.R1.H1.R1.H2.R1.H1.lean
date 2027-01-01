import OMAReductions.R_oeis_a391251_R1_H1_R1_H2_R1

-- Credit: @PythonProgrammer77
-- Source: https://oeis.org/A391251
-- The block identity follows the induction of @planet-poler-egion's bConcat
-- in the parent. The block formula is from Dilcher and Tomkins, Integers 18 (2018).
/-!
# A slope obstruction for squares with a separated binary expansion

Write the derivative error at n = Kq+r as a quadratic in the factor
by which the power K of two is enlarged. In the linear case its constant
coefficient is positive and strictly less than its slope. The estimates
use the first difference u and a reflected block sum h. They work for
all positive odd q,r except the pair (1,1), with no length bounds.
-/

namespace Slope391251

structure Rec (f : ℕ → ℤ) : Prop where
  z : f 0 = 0
  o : f 1 = 0
  even : ∀ n, f (2*n) = 2*f n+n
  odd : ∀ n, f (2*n+1) = f n+f (n+1)

def u (f : ℕ → ℤ) (a : ℕ) := f (a+1)-f a+a
def h (f : ℕ → ℤ) (K b : ℕ) := f (K-b)+f b-b
def D (f : ℕ → ℤ) (K b : ℕ) := K+h f K (b+1)-h f K b

variable {f : ℕ → ℤ} (hf : Rec f)
include hf

lemma bounds (n : ℕ) : 0 ≤ f n ∧ 4*f n ≤ n^2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n ≤ 1
    · interval_cases n <;> simp [hf.z,hf.o]
    obtain ⟨j,rfl|rfl⟩ := Nat.even_or_odd' n
    all_goals obtain ⟨_,_⟩ := ih j (by omega)
    · rw [hf.even]
      push_cast
      obtain rfl|_ := eq_or_ne j 1
      · simp [hf.o]
      have : (2:ℤ) ≤ j := by omega
      constructor <;> nlinarith
    · obtain ⟨_,_⟩ := ih (j+1) (by omega)
      rw [hf.odd]
      push_cast at *
      constructor <;> nlinarith

lemma ueven (n : ℕ) : u f (2*n) = u f n := by
  simp [u,hf.even,hf.odd]
  ring

lemma uodd (n : ℕ) : u f (2*n+1) = 2*n+2+u f n := by
  unfold u
  rw [show 2*n+1+1 = 2*(n+1) by rfl,hf.even,hf.odd]
  push_cast
  ring

lemma ubounds (n : ℕ) : 0 ≤ u f n ∧ u f n ≤ 2*n := by
  induction n using Nat.evenOddRec with
  | h0 => simp [u,hf.o,hf.z]
  | h_even n ih => rw [ueven hf]; omega
  | h_odd n ih => rw [uodd hf]; omega

lemma ulow {n : ℕ} (hn : Odd n) : n+1 ≤ u f n := by
  obtain ⟨j,rfl⟩ := hn
  rw [uodd hf]
  have := ubounds hf j
  omega

lemma uone : u f 1 = 2 := (uodd hf 0).trans (by simp [u,hf.z,hf.o])

lemma heven (K b : ℕ) (hb : b ≤ K) : h f (2*K) (2*b) = 2*h f K b+K := by
  simp only [h,← Nat.mul_sub,hf.even]
  omega

lemma hodd (K b : ℕ) (hb : b < K) : h f (2*K) (2*b+1) = h f K b+h f K (b+1) := by
  simp only [h,show 2*K-(2*b+1) = 2*(K-(b+1))+1 by omega,hf.odd,show K-(b+1)+1 = K-b by omega]
  omega

lemma block (d a b : ℕ) (hb : b ≤ 2^d) : f (2^d*a+b) = 2^d*f a+a*h f (2^d) b+f b+b*u f a := by
  induction d generalizing b with
  | zero =>
    rw [pow_zero] at hb
    interval_cases b <;> simp [h,u,hf.z,hf.o] <;> ring
  | succ d ih =>
    simp only [pow_succ'] at hb ⊢
    obtain ⟨c,rfl|rfl⟩ := Nat.even_or_odd' b
    · rw [heven hf _ _ (by omega),mul_assoc,← mul_add,hf.even,hf.even,ih c (by omega)]
      push_cast
      ring
    · rw [hodd hf _ _ (by omega),mul_assoc,← add_assoc,← mul_add,hf.odd,hf.odd,add_assoc,
        ih c (by omega),ih (c+1) (by omega)]
      push_cast
      ring

lemma hdouble (d b : ℕ) (hb : b ≤ 2^d) : h f (2*2^d) b = 2*h f (2^d) b+(2^d:ℕ) := by
  have t := block hf d 1 (2^d-b) (by omega)
  unfold h at *
  rw [hf.o,uone hf,show 2^d-(2^d-b) = b by omega,show 2^d*1+(2^d-b) = 2*2^d-b by omega] at t
  omega

lemma hdblarg {d b : ℕ} (hb : 0 < b) (ht : 2*b ≤ 2^d) : h f (2^d) (2*b) = h f (2^d) b := by
  cases d with
  | zero => omega
  | succ d =>
    rw [pow_succ'] at ht ⊢
    rw [heven hf _ _ (by omega),hdouble hf _ _ (by omega)]

lemma hbounds (d b : ℕ) (hb : 1 ≤ b) (ht : b ≤ 2^d) :
    4*f (2^d)-2^d*(b+3) ≤ 4*h f (2^d) b ∧ h f (2^d) b ≤ f (2^d)-2^d := by
  induction d generalizing b with
  | zero =>
    obtain rfl : b = 1 := by omega
    simp [h,hf.o,hf.z]
  | succ d ih =>
    rw [pow_succ'] at ht
    rw [pow_succ',pow_succ' (2:ℤ),hf.even]
    push_cast
    have hp : (0:ℤ) < 2^d := by positivity
    obtain ⟨j,rfl|rfl⟩ := Nat.even_or_odd' b
    · rw [heven hf _ _ (by omega)]
      obtain ⟨_,_⟩ := ih j (by omega) (by omega)
      have := mul_nonneg hp.le j.cast_nonneg
      push_cast
      constructor <;> nlinarith
    · rw [hodd hf _ _ (by omega)]
      obtain ⟨_,_⟩ := ih (j+1) (by omega) (by omega)
      obtain rfl|_ := eq_or_ne j 0
      · have : h f (2^d) 0 = f (2^d) := by simp [h,hf.z]
        push_cast at *
        constructor <;> linarith
      obtain ⟨_,_⟩ := ih j (by omega) (by omega)
      obtain rfl|_ := eq_or_ne j 1
      · rw [show (1:ℕ)+1 = 2*1 by rfl,hdblarg hf one_pos (by omega)]
        push_cast at *
        constructor <;> linarith
      have := mul_le_mul_of_nonneg_left (show (2:ℤ) ≤ j by omega) hp.le
      push_cast at *
      constructor <;> nlinarith

lemma Dlow {K x : ℕ} (hx : Odd x) (hk : K%2 = 0) (ht : x < K) : K ≤ D f (2*K) (2*x) := by
  have := ulow hf hx
  rw [Nat.odd_iff] at hx
  have := (ubounds hf ((K-1-x)/2)).2
  have h2 := ueven hf ((K-1-x)/2)
  rw [show 2*((K-1-x)/2) = K-1-x by omega] at h2
  unfold D
  rw [hodd hf _ _ ht,heven hf _ _ ht.le]
  unfold h u at *
  rw [show K-(x+1) = K-1-x by omega,show K-1-x+1 = K-x by omega] at *
  omega

lemma ublock (d a b : ℕ) (hb : b < 2^d) : u f (2^d*a+b) = a*D f (2^d) b+u f b+u f a := by
  unfold u D
  rw [Nat.add_assoc,block hf d a b hb.le,block hf d a (b+1) hb]
  unfold u
  push_cast
  ring

def E (f : ℕ → ℤ) (n : ℕ) := f (n^2)-2*n*f n

def a (f : ℕ → ℤ) (K q r : ℕ) := K*E f q+q^2*(h f K (2*(q*r))+h f K (r^2)-2*h f K r)

def b (f : ℕ → ℤ) (K q r : ℕ) :=
  K*(f (2*(q*r))-2*r*f q-2*q*f r+2*q*r*(u f (q^2)-u f q))+
  2*q*r*(h f K (r^2)-h f K r)+(q*r)^2*D f K (2*(q*r))

def c (f : ℕ → ℤ) (q r : ℕ) := E f r+r^2*(u f (q^2)+u f (q*r)-2*u f q)

lemma expand {q r d : ℕ} (hs : r^2 ≤ 2^d) (hw : 2*(q*r) < 2^d) :
    E f (2^d*q+r) = 2^d*a f (2^d) q r+b f (2^d) q r+c f q r := by
  have hr := (Nat.le_self_pow two_ne_zero r).trans hs
  unfold a b c E
  rw [show (2^d*q+r)^2 = 2^d*(2^d*q^2+2*(q*r))+r^2 by ring,
    block hf d _ _ hs,block hf d _ _ hw.le,ublock hf d _ _ hw,ueven hf,block hf d q r hr]
  push_cast
  ring

lemma rescale {q r d : ℕ} (hs : r^2 ≤ 2^d) (hw : 2*(q*r) < 2^d) (i : ℕ) :
    a f (2^(d+i)) q r = 2^i*a f (2^d) q r ∧ b f (2^(d+i)) q r = 2^i*b f (2^d) q r := by
  induction i with
  | zero => simp
  | succ i ih =>
    have m : 2^d ≤ 2^(d+i) := Nat.pow_le_pow_right two_pos (d.le_add_right i)
    have H x := hdouble hf (d+i) x
    unfold a b D at ih ⊢
    rw [← add_assoc,pow_succ' 2 (d+i),H _ ((Nat.le_self_pow two_ne_zero r).trans (hs.trans m)),H _ (hs.trans m),
      H _ (hw.le.trans m),H (2*(q*r)+1) (by omega),pow_succ' (2:ℤ)]
    push_cast at ih ⊢
    exact ⟨by linear_combination 2*ih.1,by linear_combination 2*ih.2⟩

lemma cpos {q r : ℕ} (hq : Odd q) (hr : Odd r) (hne : ¬(q=1 ∧ r=1)) : 0 < c f q r := by
  have := ulow hf (hq.mul hq)
  have := ulow hf (hq.mul hr)
  have := (ubounds hf q).2
  have rp : (0:ℤ) < r := Nat.cast_pos.2 hr.pos
  have w : r < 2*(u f (q^2)+u f (q*r)-2*u f q) := by
    rw [sq]
    rcases (show q=1 ∧ 3≤r ∨ 3≤(q:ℤ) by rw [Nat.odd_iff] at hq hr; omega) with ⟨rfl,_⟩|_
    · norm_num at *
      omega
    · push_cast at *
      nlinarith
  have := mul_lt_mul_of_pos_left w (pow_pos rp 2)
  have := mul_le_mul_of_nonneg_left (bounds hf r).2 rp.le
  have := (bounds hf (r^2)).1
  unfold c E
  nlinarith

lemma strict {q r d : ℕ} (hq : Odd q) (hr : Odd r) (hs : r^2 ≤ 2^d) (hw : 2*(q*r) < 2^d)
    (ha : a f (2^d) q r = 0) : c f q r < b f (2^d) q r := by
  have := (hq.mul hr).pos
  have rp : (0:ℤ) < r := Nat.cast_pos.2 hr.pos
  have hs' : (r:ℤ)^2 ≤ 2^d := mod_cast hs
  have hd : (2^d:ℤ) ≤ 2*D f (2^d) (2*(q*r)) := by
    have : 1 < d := (Nat.pow_lt_pow_iff_right one_lt_two).1 (show 2^1 < 2^d by omega)
    obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le' this
    have := Dlow hf (K:=2^(e+1)) (hq.mul hr) (by rw [pow_succ]; omega) (by rw [pow_succ] at hw; omega)
    rw [← pow_succ'] at this
    rw [pow_succ']
    push_cast at this
    linarith
  replace ha := mul_eq_zero_of_right (2*(r:ℤ)) ha
  have h4 := (bounds hf (r^2)).2
  unfold a E at ha
  push_cast at ha h4
  obtain rfl|h1 := eq_or_ne q 1
  · have := hdblarg hf (d:=d) hr.pos (by omega)
    unfold b c E
    simp only [one_mul,one_pow,hf.o,hf.even,uone hf,this] at *
    push_cast at *
    nlinarith [mul_le_mul_of_nonneg_left hd (sq_nonneg (r:ℤ)),
      mul_le_mul_of_nonneg_left hs' (show (0:ℤ) ≤ r^2+2*r by positivity),
      mul_pos (pow_pos rp 2) (show (0:ℤ) < (r-2)^2+4 by positivity),
      mul_nonneg rp.le (bounds hf r).1,
      mul_le_mul_of_nonneg_left (ubounds hf r).2 (sq_nonneg (r:ℤ))]
  have hq3 : (3:ℤ) ≤ q := by rw [Nat.odd_iff] at hq; omega
  have hb : 2^d*q*r*(r+2*q+4) ≤ 2*b f (2^d) q r := by
    have : (r:ℤ)+2*q+4 ≤ (q-2)*r+3*q^2-8*q+7 := by nlinarith
    have h1 := ulow hf (hq.pow (n:=2))
    have h2 := (hbounds hf d r hr.pos (by nlinarith)).1
    have h3 := (hbounds hf d (2*(q*r)) (by omega) hw.le).2
    have h5 := (bounds hf (q^2)).2
    push_cast at h1 h2 h5
    apply le_of_mul_le_mul_left _ (show (0:ℤ) < q by omega)
    unfold b
    rw [hf.even]
    push_cast
    linarith only [ha,
      mul_le_mul_of_nonneg_left this (show (0:ℤ) ≤ 2^d*q^2*r by positivity),
      mul_le_mul_of_nonneg_left (show 2^d*(1-r) ≤ 4*(h f (2^d) r-h f (2^d) (2*(q*r))) by linarith) (show (0:ℤ) ≤ q^2*r by positivity),
      mul_le_mul_of_nonneg_left hd (show (0:ℤ) ≤ q^3*r^2 by positivity),
      mul_le_mul_of_nonneg_left h1 (show (0:ℤ) ≤ 4*2^d*q^2*r by positivity),
      mul_le_mul_of_nonneg_left (ubounds hf q).2 (show (0:ℤ) ≤ 4*2^d*q^2*r by positivity),
      mul_nonneg (show (0:ℤ) ≤ 2^d*q by positivity) (bounds hf (q*r)).1,
      mul_nonneg (show (0:ℤ) ≤ 2^d*q*r by positivity) (bounds hf q).1,
      mul_le_mul_of_nonneg_left (bounds hf r).2 (show (0:ℤ) ≤ 2^d*q^2 by positivity),
      mul_le_mul_of_nonneg_left h5 (show (0:ℤ) ≤ 2^d*r by positivity)]
  have hw' : 2*(q*r) < (2^d:ℤ) := mod_cast hw
  have u1 := (ubounds hf (q^2)).2
  have u2 := (ubounds hf (q*r)).2
  push_cast at u1 u2
  unfold c E
  nlinarith [mul_le_mul_of_nonneg_left hs' (show (0:ℤ) ≤ r^2+8*q*r by positivity),
    mul_le_mul_of_nonneg_left hw'.le (show (0:ℤ) ≤ 4*q*r by positivity),
    mul_pos (show (0:ℤ) < 2^d*r by positivity) (show (0:ℤ) < (2*q-1)*r+4*q^2-4*q by nlinarith),
    mul_nonneg rp.le (bounds hf r).1,
    mul_le_mul_of_nonneg_left u1 (sq_nonneg (r:ℤ)),
    mul_le_mul_of_nonneg_left u2 (sq_nonneg (r:ℤ)),
    mul_nonneg (sq_nonneg (r:ℤ)) (ubounds hf q).1]

end Slope391251

open Slope391251 in
theorem OMA.solution : OMA.R_oeis_a391251_R1_H1_R1_H2_R1.H1 := by
  intro f f0 f1 he ho q r hq hr hne d E' A L C hz div
  have hf : Rec f := ⟨f0,f1,he,ho⟩
  obtain ⟨hs,hw⟩ : r^2 < 2^d ∧ 2*(q*r) < 2^d := max_lt_iff.mp (Nat.lt_pow_succ_log_self one_lt_two _)
  have x (i) : E' i = 2^i*(2^i*(2^d*a f (2^d) q r)+b f (2^d) q r)+c f q r := by
    have m : 2^d ≤ 2^(d+i) := Nat.pow_le_pow_right two_pos (d.le_add_right i)
    have y := rescale hf hs.le hw i
    rw [show E' i = _ from expand hf (hs.le.trans m) (hw.trans_le m),y.1,y.2,pow_add]
    ring
  simp only [A,L,C,x] at hz div
  ring_nf at hz div
  have ha : a f (2^d) q r = 0 := by simpa using hz
  have := Int.le_of_dvd (by linarith [cpos hf hq hr hne]) div
  linarith [strict hf hq hr hs.le hw ha]

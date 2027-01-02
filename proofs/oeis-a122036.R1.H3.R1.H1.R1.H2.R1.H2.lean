import OMAReductions.R_oeis_a122036_R1_H3_R1_H1_R1_H2_R1
import Mathlib

/-!
The prefix divisor ratio S/N lies in [x/y,a/d] with y ≤ N.
When a power first reaches 60000, the lower bound at that exponent
and the infinite geometric upper bound cover every larger exponent.
A strict excess above two in the numerator persists under extension.
The last prime is bounded below by the two leading terms in its ratio.
Every exhausted search returns false, so both fuel limits are safe.
-/

open ArithmeticFunction Finset

private def gs (p k : ℕ) := (p^(k+1)-1)/(p-1)

private def powers (p x y a d : ℕ) (f : ℕ → ℕ → ℕ → ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel+1,k =>
    let b := p^k
    let s := gs p k
    if 2*y*b+2 < x*s then true
    else if 60000 ≤ b then f (x*s) (y*b) (a*p) (d*(p-1))
    else f (x*s) (y*b) (a*s) (d*b) && powers p x y a d f fuel (k+1)

private def primes (t a d : ℕ) (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel+1,b =>
    if a*b^t ≤ 2*d*(b-1)^t then true
    else (if b.Prime then f b else true) && primes t a d f fuel (b+1)

private def lastP (r x y a d : ℕ) : Bool :=
  if 2*y ≤ x then true else
  primes 1 a d (fun s =>
    powers s x y a d (fun _ _ u v => decide (u ≤ 2*v)) 14 1)
    6 (max (r+1) ((x-2)/(2*y-x)))

private def lastTwo (q x y a d : ℕ) : Bool :=
  primes 2 a d (fun r => powers r x y a d (lastP r) 14 1) 32 (q+1)

private def base (q : ℕ) : Bool :=
  powers 3 1 1 1 1 (fun x y a d => powers q x y a d (lastTwo q) 14 1) 14 1

private theorem geo_scale {p : ℕ} (hp : p.Prime) (a : ℕ) :
    sigma 1 (p^a) * (p-1) + 1 = p^(a+1) := by
  rw [sigma_one_apply_prime_pow hp]
  have h := hp.one_lt
  induction a with
  | zero => simp; omega
  | succ a ih =>
    rw [sum_range_succ, Nat.add_mul, pow_succ p (a+1)]
    have := Nat.mul_sub_left_distrib (p^(a+1)) p 1
    rw [Nat.mul_one] at this
    have hl := Nat.mul_le_mul_left (p^(a+1)) (by omega : 1 ≤ p)
    rw [Nat.mul_one] at hl
    omega


private theorem sigma_bound {q Q : ℕ} (hq : q.Prime) (hQ : 1 ≤ Q) (le : Q ≤ q) (a : ℕ) :
    (Q-1)*sigma 1 (q^a) < Q*q^a := by
  have geo := geo_scale hq a
  rw [pow_succ] at geo
  have low : q^a ≤ sigma 1 (q^a) := by
    rw [sigma_one_apply_prime_pow hq]
    exact single_le_sum (f := fun i => q^i) (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))
  have qt : q-1+1 = q := by omega
  have Qt : Q-1+1 = Q := by omega
  have h1 := congrArg (fun r => r * sigma 1 (q^a)) qt
  have h2 := congrArg (fun r => r * sigma 1 (q^a)) Qt
  nlinarith

private theorem gs_eq {p : ℕ} (hp : p.Prime) (e : ℕ) :
    gs p e = sigma 1 (p^e) := by
  have hh := hp.one_lt
  have h := geo_scale hp e
  unfold gs
  rw [← h, Nat.add_sub_cancel, Nat.mul_div_cancel _ (by omega : 0 < p-1)]

private theorem lowerPow {p k e : ℕ} (hp : p.Prime) (le : k ≤ e) :
    gs p k * p^e ≤ sigma 1 (p^e) * p^k := by
  rw [gs_eq hp]
  apply Nat.le_of_mul_le_mul_right (c := p-1) _ (by have := hp.one_lt; omega)
  have h1 := congrArg (fun z => z * p^e) (geo_scale hp k)
  have h2 := congrArg (fun z => z * p^k) (geo_scale hp e)
  rw [pow_succ] at h1 h2
  have low := Nat.pow_le_pow_right hp.pos le
  nlinarith only [h1,h2,low]

private theorem subprefix {S N p e : ℕ} (hp : p.Prime)
    (h : S * sigma 1 (p^e) ≤ 2*(N*p^e)+2) : S ≤ 2*N+2 := by
  have ge : p^e ≤ sigma 1 (p^e) := by
    have hl := lowerPow hp (Nat.zero_le e)
    rw [gs_eq hp, pow_zero] at hl
    simpa using hl
  have b : 1 ≤ p^e := Nat.one_le_iff_ne_zero.mpr (by have := hp.pos; positivity)
  apply Nat.le_of_mul_le_mul_right (c := p^e) _ b
  nlinarith only [h,Nat.mul_le_mul_left S ge,b]

private structure Valid (S N x y a d : ℕ) : Prop where
  low : x*N ≤ S*y
  high : S*d ≤ a*N
  ypos : 0 < y
  dpos : 0 < d
  size : y ≤ N

private theorem Valid.extend {S N x y a d A D p e k : ℕ}
    (v : Valid S N x y a d) (hp : p.Prime) (hk : k ≤ e)
    (h : sigma 1 (p^e) * D ≤ A * p^e) (hd : 0 < D) :
    Valid (S*sigma 1 (p^e)) (N*p^e) (x*gs p k) (y*p^k) (a*A) (d*D) := by
  have := hp.pos
  constructor
  · rw [mul_mul_mul_comm x, mul_mul_mul_comm S]
    exact Nat.mul_le_mul v.low (lowerPow hp hk)
  · rw [mul_mul_mul_comm S, mul_mul_mul_comm a]
    exact Nat.mul_le_mul v.high h
  · exact Nat.mul_pos v.ypos (by positivity)
  · exact Nat.mul_pos v.dpos hd
  · exact Nat.mul_le_mul v.size (Nat.pow_le_pow_right hp.pos hk)

private theorem Valid.below {S N x y a d : ℕ} (v : Valid S N x y a d)
    (h : S ≤ 2*N+2) : x ≤ 2*y+2 := by
  apply Nat.le_of_mul_le_mul_right (c := N) _ (v.ypos.trans_le v.size)
  nlinarith only [v.low,v.size,Nat.mul_le_mul_right y h]

private theorem Valid.above {S N x y a d : ℕ} (v : Valid S N x y a d)
    (h : 2*N < S) : 2*d < a := by
  by_contra! he
  have := Nat.mul_lt_mul_of_pos_right h v.dpos
  nlinarith only [this,v.high,Nat.mul_le_mul_right N he]

private theorem powers_sound {S N p e x y a d fuel k : ℕ} {f : ℕ → ℕ → ℕ → ℕ → Bool}
    (v : Valid S N x y a d) (hp : p.Prime)
    (h : S*sigma 1 (p^e) ≤ 2*(N*p^e)+2)
    (hk : k ≤ e) (pos : 1 ≤ k) (pass : powers p x y a d f fuel k = true) :
    ∃ l m u w, Valid (S*sigma 1 (p^e)) (N*p^e) l m u w ∧ f l m u w = true ∧ 2 ≤ m := by
  induction fuel generalizing k with
  | zero => simp [powers] at pass
  | succ fuel ih =>
    have eq : sigma 1 (p^e) * (p-1) ≤ p*p^e := by
      have he := geo_scale hp e
      rw [pow_succ, mul_comm (p^e)] at he
      omega
    have next := v.extend hp hk eq (by have := hp.one_lt; omega)
    have two : 2 ≤ y*p^k := by
      have h2 : p ≤ p^k := by simpa using Nat.pow_le_pow_right hp.pos pos
      simpa only [one_mul] using Nat.mul_le_mul (show 1 ≤ y from v.ypos) (hp.two_le.trans h2)
    have lo := next.below h
    simp only [powers, mul_assoc 2 y, if_neg (not_lt.mpr lo)] at pass
    split at pass
    · exact ⟨_,_,_,_,next,pass,two⟩
    · obtain ⟨here,rest⟩ := Bool.and_eq_true_iff.mp pass
      rcases hk.eq_or_lt with rfl|hke
      · rw [gs_eq hp] at here
        have := hp.pos
        have ok := v.extend hp (le_refl k)
          (A := sigma 1 (p^k)) (D := p^k) le_rfl (by positivity)
        rw [gs_eq hp] at ok
        exact ⟨_,_,_,_,ok,here,two⟩
      · exact ih hke (by omega) rest

private theorem primes_sound {t a d p fuel b : ℕ} {f : ℕ → Bool}
    (hp : p.Prime) (hb : 1 < b) (le : b ≤ p)
    (bound : ∀ c : ℕ, 1 < c → c ≤ p → 2*d*(c-1)^t < a*c^t)
    (pass : primes t a d f fuel b = true) : f p = true := by
  induction fuel generalizing b with
  | zero => simp [primes] at pass
  | succ fuel ih =>
    simp only [primes,if_neg (not_le.mpr (bound b hb le)),Bool.and_eq_true] at pass
    rcases le.eq_or_lt with rfl|lt
    · simpa [hp] using pass.1
    · exact ih (by omega) lt pass.2

private theorem bound1 {x y a d S N s k : ℕ} (v : Valid S N x y a d)
    (hs : s.Prime) (h : 2*(N*s^k) < S * sigma 1 (s^k)) :
    ∀ c : ℕ, 1 < c → c ≤ s → 2*d*(c-1)^1 < a*c^1 := by
  intro c hc le
  have u := sigma_bound hs (show 1 ≤ c by omega) le k
  rw [mul_comm (c-1)] at u
  have vh := v.extend hs (le_refl k) u.le (by omega)
  rw [pow_one,pow_one, mul_assoc]
  exact vh.above h

private theorem bound2 {x y a d S N r s j k : ℕ} (v : Valid S N x y a d)
    (hr : r.Prime) (hs : s.Prime) (lt : r < s)
    (h : 2*(N*r^j*s^k) < S * sigma 1 (r^j) * sigma 1 (s^k)) :
    ∀ c : ℕ, 1 < c → c ≤ r → 2*d*(c-1)^2 < a*c^2 := by
  intro c hc le
  have u := sigma_bound hr (show 1 ≤ c by omega) le j
  rw [mul_comm (c-1)] at u
  have vh := v.extend hr (le_refl j) u.le (by omega)
  have w := bound1 vh hs h c hc (le.trans lt.le)
  rw [pow_one,pow_one] at w
  rw [pow_two,pow_two]
  nlinarith only [w]

private theorem last_bound {x y a d S N s k : ℕ} (v : Valid S N x y a d)
    (hs : s.Prime) (hk : 0 < k) (hy : 2 ≤ y)
    (h : S * sigma 1 (s^k) ≤ 2*(N*s^k)+2) :
    x < 2*y ∧ (x-2)/(2*y-x) ≤ s := by
  have he := v.extend hs (show 1 ≤ k from hk)
    (A := sigma 1 (s^k)) (D := s^k) le_rfl (by have := hs.pos; positivity)
  have eq := he.below h
  rw [gs_eq hs,sigma_one_apply_prime_pow hs, pow_one] at eq
  norm_num [sum_range_succ] at eq
  have hx : x < 2*y := by
    by_contra! no
    nlinarith only [eq,hy,no,Nat.mul_le_mul_right s no]
  refine ⟨hx,?_⟩
  apply Nat.div_le_of_le_mul
  rw [mul_comm, Nat.mul_sub]
  have hl := Nat.mul_le_mul_left s hx.le
  rw [Nat.sub_le_iff_le_add]
  have : x ≤ 2 + (s*(2*y) - s*x) := by
    have := Nat.sub_add_cancel hl
    nlinarith only [this,eq]
  omega

set_option maxHeartbeats 4500000 in
private theorem five : base 5 = true := by decide +kernel
set_option maxHeartbeats 4500000 in
private theorem seven : base 7 = true := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a122036_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro q r s t i j k hq qr rs hr hs ht hi hj hk eq
  have pq : q.Prime := by rcases hq with rfl|rfl <;> decide
  have pass : base q = true := by rcases hq with rfl|rfl; exact five; exact seven
  have e3 := subprefix hs eq.le
  have e2 := subprefix hr e3
  have e1 := subprefix pq e2
  have v0 : Valid 1 1 1 1 1 1 := ⟨le_rfl,le_rfl,by decide,by decide,le_rfl⟩
  unfold base at pass
  obtain ⟨x,y,a,d,v,ok,_⟩ := powers_sound v0 Nat.prime_three
    (show 1*sigma 1 (3^t) ≤ 2*(1*3^t)+2 by simpa using e1) ht le_rfl pass
  simp only [one_mul] at v
  obtain ⟨x',y',a',d',v',ok',_⟩ := powers_sound v pq e2 hi le_rfl ok
  unfold lastTwo at ok'
  have h := primes_sound (b := q+1) hr (by have := pq.two_le; omega) qr
    (bound2 (j := j) (k := k) v' hr hs rs (by omega)) ok'
  obtain ⟨l,m,u,w,vh,ch,hm⟩ := powers_sound v' hr e3 hj le_rfl h
  obtain ⟨small,le⟩ := last_bound vh hs hk hm eq.le
  unfold lastP at ch
  rw [if_neg (not_le.mpr small)] at ch
  have g := primes_sound hs (lt_of_lt_of_le (show 1 < r+1 by have := hr.two_le; omega) (le_max_left _ _))
    (max_le rs le) (bound1 (k := k) vh hs (by omega)) ch
  obtain ⟨_,_,_,_,vf,z,_⟩ := powers_sound vh hs eq.le hk le_rfl g
  exact (not_le.mpr (vf.above (by omega))) (of_decide_eq_true z)

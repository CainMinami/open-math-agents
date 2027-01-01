import OMAReductions.R_OeisA63880_unique_primitive_108_R1_H2_R1_H1_R1_H1_R1
import Mathlib

/-!
Extend the four-prime interval checker from the parent reduction to five
prime powers. The last two primes vary independently, subject to order.
Each cut covers both sides of an integer interval. Final boxes are ruled
out by a composite endpoint, an order contradiction or exact rational
bounds checked by cross multiplication.
-/

namespace FivePrimeRatios

private def ratio (p : ℕ) (x : ℚ) : ℚ :=
  ((p:ℚ)*x-1)/(((p:ℚ)-1)*(x+1))

private def value (p a : ℕ) := ratio p ((p:ℚ)^a)
private def limit (p : ℕ) : ℚ := p / ((p:ℚ)-1)

private theorem ratio_mono {p : ℕ} (hp : 2 ≤ p) {x y : ℚ}
    (hx : 0 ≤ x) (hxy : x ≤ y) : ratio p x ≤ ratio p y := by
  have h : (2:ℚ) ≤ p := by exact_mod_cast hp
  have hy : 0 ≤ y := hx.trans hxy
  unfold ratio
  apply (div_le_div_iff₀ (mul_pos (by linarith) (by linarith))
    (mul_pos (by linarith) (by linarith))).2
  nlinarith only [mul_nonneg (sub_nonneg.mpr hxy) (show 0 ≤ (p:ℚ)^2-1 by nlinarith)]

private theorem ratio_upper {p : ℕ} (hp : 2 ≤ p) {x : ℚ} (hx : 0 ≤ x) :
    ratio p x ≤ (p:ℚ)/(p-1) := by
  have h : (2:ℚ) ≤ p := by exact_mod_cast hp
  unfold ratio
  apply (div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by linarith)).2
  nlinarith

private theorem value_mono {p a b : ℕ} (hp : 2 ≤ p) (hab : a ≤ b) :
    value p a ≤ value p b := by
  apply ratio_mono hp (by positivity)
  apply pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ p by omega)) hab

private theorem value_limit {p : ℕ} (hp : 2 ≤ p) (a : ℕ) : value p a ≤ limit p :=
  ratio_upper hp (by positivity)

private theorem value_nonneg {p : ℕ} (hp : 2 ≤ p) (a : ℕ) : 0 ≤ value p a := by
  have h : 2 ≤ (p:ℚ) := by exact_mod_cast hp
  have hx : 1 ≤ (p:ℚ)^a := one_le_pow₀ (by linarith)
  unfold value ratio
  apply div_nonneg _ (mul_nonneg (by linarith) (by positivity))
  nlinarith only [h,hx,mul_nonneg (show 0≤(p:ℚ)-1 by linarith) (show 0≤(p:ℚ)^a-1 by linarith)]

private theorem one_le_value {p a : ℕ} (hp : 2 ≤ p) (ha : 1 ≤ a) : 1 ≤ value p a := by
  have h : 2 ≤ (p:ℚ) := by exact_mod_cast hp
  have he : value p 1 = 1 := by
    unfold value ratio
    rw [pow_one,div_eq_iff (mul_ne_zero (by linarith) (by linarith))]
    ring
  exact he ▸ value_mono hp ha

private theorem limit_anti {j p : ℕ} (hj : 2 ≤ j) (hjp : j ≤ p) : limit p ≤ limit j := by
  have hj' : 2 ≤ (j:ℚ) := by exact_mod_cast hj
  have hp' : (j:ℚ) ≤ p := by exact_mod_cast hjp
  unfold limit
  apply (div_le_div_iff₀ (by linarith) (by linarith)).2
  linarith

private theorem exponent_two_lower {s a u : ℕ} (hs : 2 ≤ s) (hu : s ≤ u) (ha : 2 ≤ a) :
    ((u:ℚ)+2)/(u+1) ≤ value s a := by
  apply le_trans _ (value_mono hs ha)
  have hs' : 2 ≤ (s:ℚ) := by exact_mod_cast hs
  have hu' : (s:ℚ) ≤ u := by exact_mod_cast hu
  have mono : ((u:ℚ)+2)/(u+1) ≤ ((s:ℚ)+2)/(s+1) := by
    apply (div_le_div_iff₀ (by linarith) (by linarith)).2
    linarith
  apply mono.trans
  unfold value ratio
  apply (div_le_div_iff₀ (by linarith) (mul_pos (by linarith) (by positivity))).2
  nlinarith only [sq_nonneg ((s:ℚ)-1)]

/-- An upper endpoint of zero denotes an unbounded interval. -/
private structure Interval where
  lo : ℕ
  hi : ℕ

private def Interval.contains (b : Interval) (x : ℕ) : Prop :=
  b.lo ≤ x ∧ (b.hi = 0 ∨ x ≤ b.hi)

private def Interval.exact (b : Interval) : Prop := b.lo=b.hi ∧ b.hi≠0
private instance (b : Interval) : Decidable b.exact := by unfold Interval.exact; infer_instance

private def lower (p : ℕ) (b : Interval) : ℚ := value p b.lo
private def upper (p : ℕ) (b : Interval) : ℚ := if b.hi=0 then limit p else value p b.hi

private theorem bounds {p a : ℕ} {b : Interval} (hp : 2≤p) (h : b.contains a) :
    lower p b ≤ value p a ∧ value p a ≤ upper p b := by
  refine ⟨value_mono hp h.1,?_⟩
  by_cases hh : b.hi=0
  · simpa [upper,hh] using value_limit hp a
  · simpa [upper,hh] using value_mono hp (h.2.resolve_left hh)

private inductive Axis
  | a | b | c | d | e | s | t

private structure Box where
  a : Interval
  b : Interval
  c : Interval
  d : Interval
  e : Interval
  s : Interval
  t : Interval

private def Box.get (B : Box) : Axis → Interval
  | .a => B.a | .b => B.b | .c => B.c | .d => B.d | .e => B.e | .s => B.s | .t => B.t

private def Box.put (B : Box) (i : Axis) (v : Interval) : Box := match i with
  | .a => {B with a := v} | .b => {B with b := v} | .c => {B with c := v}
  | .d => {B with d := v} | .e => {B with e := v} | .s => {B with s := v} | .t => {B with t := v}

private def Inside (B : Box) (v : Axis → ℕ) := ∀ i, (B.get i).contains (v i)

private theorem inside_put {B : Box} {v : Axis → ℕ} (h : Inside B v) (i : Axis) (b : Interval)
    (hb : b.contains (v i)) : Inside (B.put i b) v := by
  intro j
  have hj := h j
  cases i <;> cases j <;> first | exact hb | exact hj

private structure Fraction where
  num : ℕ
  den : ℕ

private def Fraction.val (f : Fraction) : ℚ := f.num / (f.den : ℚ)
private def Fraction.mul (f g : Fraction) : Fraction := ⟨f.num*g.num,f.den*g.den⟩
private def Represents (f : Fraction) (x : ℚ) : Prop := 0 < f.den ∧ f.val=x

private theorem Represents.mul {f g : Fraction} {x y : ℚ}
    (hx : Represents f x) (hy : Represents g y) : Represents (f.mul g) (x*y) := by
  refine ⟨Nat.mul_pos hx.1 hy.1,?_⟩
  rw [← hx.2,← hy.2]
  simp only [Fraction.val,Fraction.mul,Nat.cast_mul]
  ring

private def powFraction (p a : ℕ) : Fraction :=
  let x := p^a
  ⟨p*x-1,(p-1)*(x+1)⟩

private def limFraction (p : ℕ) : Fraction := ⟨p,p-1⟩

private theorem pow_rep {p : ℕ} (hp : 2 ≤ p) (a : ℕ) : Represents (powFraction p a) (value p a) := by
  have pp : 0 < p := by omega
  have hh := Nat.mul_pos pp (Nat.pow_pos pp (n:=a))
  refine ⟨Nat.mul_pos (by omega) (Nat.succ_pos _),?_⟩
  simp [powFraction,Fraction.val,value,ratio,Nat.cast_sub (show 1 ≤ p*p^a by omega),
    Nat.cast_sub (show 1 ≤ p by omega)]

private theorem lim_rep {p : ℕ} (hp : 2 ≤ p) : Represents (limFraction p) (limit p) := by
  refine ⟨by change 0 < p-1; omega,?_⟩
  simp [limFraction,Fraction.val,limit,Nat.cast_sub (show 1 ≤ p by omega)]

private def loFr (p : ℕ) (b : Interval) := powFraction p b.lo
private def hiFr (p : ℕ) (b : Interval) := if b.hi=0 then limFraction p else powFraction p b.hi

private theorem hi_rep {p : ℕ} (hp : 2≤p) (b : Interval) : Represents (hiFr p b) (upper p b) := by
  by_cases h : b.hi=0
  · simpa [hiFr,upper,h] using lim_rep hp
  · simpa [hiFr,upper,h] using pow_rep hp b.hi

private structure Pair where
  lo : Fraction
  hi : Fraction

private def Pair.mul (u v : Pair) : Pair := ⟨u.lo.mul v.lo, u.hi.mul v.hi⟩
private def Traps (f : Pair) (x : ℚ) : Prop :=
  0 < f.lo.den ∧ 0 < f.hi.den ∧ f.lo.val ≤ x ∧ x ≤ f.hi.val

private theorem Frpos (f : Fraction) : 0 ≤ f.val := by unfold Fraction.val; positivity

private theorem Traps.mul {f g : Pair} {x y : ℚ} (hx : Traps f x) (hy : Traps g y) :
    Traps (f.mul g) (x*y) := by
  obtain ⟨fl,fu,hfl,hfu⟩ := hx
  obtain ⟨gl,gu,hgl,hgu⟩ := hy
  have ml := Represents.mul (show Represents f.lo f.lo.val from ⟨fl,rfl⟩)
    (show Represents g.lo g.lo.val from ⟨gl,rfl⟩)
  have mu := Represents.mul (show Represents f.hi f.hi.val from ⟨fu,rfl⟩)
    (show Represents g.hi g.hi.val from ⟨gu,rfl⟩)
  exact ⟨ml.1,mu.1,ml.2.le.trans (mul_le_mul hfl hgl (Frpos _) ((Frpos _).trans hfl)),
    (mul_le_mul hfu hgu ((Frpos _).trans hgl) (Frpos _)).trans mu.2.ge⟩

private def fixed (p : ℕ) (b : Interval) : Pair := ⟨loFr p b, hiFr p b⟩

private theorem fixed_good {p a : ℕ} {b : Interval} (hp : 2 ≤ p) (h : b.contains a) :
    Traps (fixed p b) (value p a) := by
  have l := pow_rep hp b.lo
  have u := hi_rep hp b
  have w := bounds hp h
  exact ⟨l.1,u.1,l.2.le.trans w.1,w.2.trans u.2.ge⟩

private def vary (v b : Interval) : Pair :=
  if v.exact then fixed v.lo b
  else ⟨if v.hi = 0 then ⟨1,1⟩ else ⟨v.hi+2,v.hi+1⟩, limFraction (max 2 v.lo)⟩

private theorem vary_good {p a : ℕ} {v b : Interval} (hp : p.Prime) (ha : 2 ≤ a)
    (hv : v.contains p) (hb : b.contains a) :
    Traps (vary v b) (value p a) := by
  obtain ⟨hl,hu⟩ := hv
  unfold vary
  split
  · rename_i h
    obtain ⟨he,hn⟩ := h
    have : v.lo = p := by omega
    rw [this]
    exact fixed_good hp.two_le hb
  · have hrep := lim_rep (le_max_left 2 v.lo)
    have hub := ((value_limit hp.two_le a).trans
      (limit_anti (le_max_left 2 v.lo) (max_le hp.two_le hl))).trans hrep.2.ge
    split
    · exact ⟨Nat.zero_lt_one,hrep.1,by simpa [Fraction.val] using one_le_value hp.two_le (by omega : 1 ≤ a),hub⟩
    · rename_i hn
      refine ⟨Nat.succ_pos _,hrep.1,?_,hub⟩
      simpa [Fraction.val] using exponent_two_lower hp.two_le (hu.resolve_left hn) ha

private def boxPair (q r : ℕ) (B : Box) : Pair :=
  ((((fixed 3 B.a).mul (fixed q B.b)).mul (fixed r B.c)).mul
    (vary B.s B.d)).mul (vary B.t B.e)

private def cell (q r : ℕ) (B : Box) : Bool :=
  let u := boxPair q r B
  decide (2*u.lo.den < u.lo.num ∨ u.hi.num < 2*u.hi.den)

private def badPrime (b : Interval) (f : ℕ) : Bool :=
  decide (b.exact ∧ 1 < f ∧ f < b.lo ∧ f ∣ b.lo)

private lemma bad_sound {p f : ℕ} {b : Interval} (hp : p.Prime) (h : b.contains p)
    (yes : badPrime b f = true) : False := by
  obtain ⟨⟨e,hn⟩,one,lt,dvd⟩ := of_decide_eq_true yes
  obtain ⟨hl,hu⟩ := h
  have he : b.lo = p := by omega
  rw [he] at dvd lt
  rcases (Nat.dvd_prime hp).mp dvd with h1|heq <;> omega

private inductive Tree
  | leaf
  | skipS (f : ℕ)
  | skipT (f : ℕ)
  | order
  | cut (i : Axis) (k : ℕ) (left right : Tree)

private def check (q r : ℕ) : Tree → Box → Bool
  | .leaf, B => cell q r B
  | .skipS f, B => badPrime B.s f
  | .skipT f, B => badPrime B.t f
  | .order, B => decide (B.t.hi ≠ 0 ∧ B.t.hi ≤ B.s.lo)
  | .cut i k l t, B =>
    check q r l (B.put i ⟨(B.get i).lo,k⟩) &&
    check q r t (B.put i ⟨k+1,(B.get i).hi⟩)

private theorem check_sound {q r : ℕ} (hq : 2≤q) (hr : 2≤r) (t : Tree)
    (B : Box) (v : Axis → ℕ) (h : Inside B v) (hs : (v .s).Prime) (ht : (v .t).Prime)
    (hst : v .s < v .t) (hd : 2≤v .d) (he : 2≤v .e)
    (yes : check q r t B=true) :
    value 3 (v .a) * value q (v .b) * value r (v .c) * value (v .s) (v .d) *
      value (v .t) (v .e) ≠ 2 := by
  induction t generalizing B with
  | leaf =>
    intro eqn
    have cert := ((((fixed_good (by decide : 2≤3) (h .a)).mul (fixed_good hq (h .b))).mul
      (fixed_good hr (h .c))).mul (vary_good hs hd (h .s) (h .d))).mul
      (vary_good ht he (h .t) (h .e))
    let u := boxPair q r B
    rw [eqn] at cert
    change Traps u 2 at cert
    obtain ⟨dl,dh,lower,upper⟩ := cert
    change decide (2*u.lo.den < u.lo.num ∨ u.hi.num < 2*u.hi.den) = true at yes
    rcases of_decide_eq_true yes with hl|hu
    · apply (not_lt_of_ge lower)
      exact (lt_div_iff₀ (by exact_mod_cast dl)).2 (by exact_mod_cast hl)
    · apply (not_lt_of_ge upper)
      exact (div_lt_iff₀ (by exact_mod_cast dh)).2 (by exact_mod_cast hu)
  | skipS f => exact (bad_sound hs (h .s) yes).elim
  | skipT f => exact (bad_sound ht (h .t) yes).elim
  | order =>
    have hl : B.s.lo ≤ v .s := (h .s).1
    have hu : B.t.hi = 0 ∨ v .t ≤ B.t.hi := (h .t).2
    obtain ⟨hn,hle⟩ := of_decide_eq_true yes
    omega
  | cut i k l t il it =>
    obtain ⟨hl,ht'⟩ := Bool.and_eq_true_iff.mp yes
    by_cases atLeft : v i ≤ k
    · exact il _ (inside_put h i ⟨(B.get i).lo,k⟩ ⟨(h i).1,Or.inr atLeft⟩) hl
    · exact it _ (inside_put h i ⟨k+1,(B.get i).hi⟩ ⟨by change k+1 ≤ v i; omega,(h i).2⟩) ht'

private def initial (r : ℕ) : Box :=
  ⟨⟨2,0⟩, ⟨2,0⟩, ⟨2,0⟩, ⟨2,0⟩, ⟨2,0⟩, ⟨r+1,0⟩, ⟨r+2,0⟩⟩


private lemma apply_tree {q r s t a b c d f : ℕ} (hq : 2 ≤ q) (hr : r.Prime) (hs : s.Prime)
    (ht : t.Prime) (hrs : r < s) (hst : s < t)
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) (hd : 2 ≤ d) (hf : 2 ≤ f)
    {T : Tree} (hT : check q r T (initial r) = true) :
    value 3 a * value q b * value r c * value s d * value t f ≠ 2 := by
  let v : Axis → ℕ
    | .a => a | .b => b | .c => c | .d => d | .e => f | .s => s | .t => t
  have h : Inside (initial r) v := by
    intro i
    cases i
    · exact ⟨ha, Or.inl rfl⟩
    · exact ⟨hb, Or.inl rfl⟩
    · exact ⟨hc, Or.inl rfl⟩
    · exact ⟨hd, Or.inl rfl⟩
    · exact ⟨hf, Or.inl rfl⟩
    · exact ⟨hrs, Or.inl rfl⟩
    · exact ⟨show r+2 ≤ t by omega, Or.inl rfl⟩
  exact check_sound hq hr.two_le T _ v h hs ht hst hd hf hT

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem accepted_11_13 : check 11 13
  (.cut .a 2 .leaf (.cut .s 28 (.cut .t 30 (.cut .a 3 .leaf (.cut .s 18 (.cut .t 20 (.cut .s 15 (.cut .t 17 (.cut .a
    4 (.cut .t 15 (.skipT 3) (.cut .s 14 (.skipS 2) (.skipS 3))) (.cut .t 15 (.skipT 3) (.cut .s 14 (.skipS 2)
    (.skipS 3)))) (.cut .a 4 (.cut .s 14 (.skipS 2) (.skipS 3)) (.cut .s 14 (.skipS 2) (.skipS 3)))) (.cut .t 17
    (.cut .a 4 (.cut .t 15 .order (.cut .s 16 (.skipS 2) .order)) (.cut .t 15 .order (.cut .s 16 (.skipS 2)
    .order))) (.cut .a 4 .leaf (.cut .s 16 (.skipS 2) (.cut .t 18 (.skipT 2) (.cut .s 17 (.cut .b 2 .leaf (.cut .t
    19 (.cut .c 2 .leaf (.cut .a 5 .leaf (.cut .d 2 .leaf (.cut .e 2 .leaf (.cut .a 6 (.cut .b 3 .leaf (.cut .c 3
    (.cut .d 3 .leaf (.cut .e 3 .leaf (.cut .b 4 .leaf .leaf))) .leaf)) .leaf))))) (.skipT 2))) (.skipS 2)))))))
    (.cut .s 15 (.cut .t 24 (.cut .a 4 .leaf (.cut .s 14 (.skipS 2) (.skipS 3))) (.cut .a 4 .leaf (.cut .s 14
    (.skipS 2) (.skipS 3)))) (.cut .t 24 (.cut .a 4 .leaf (.cut .s 16 (.skipS 2) .leaf)) .leaf))) (.cut .t 20 (.cut
    .t 17 .order .leaf) .leaf))) .leaf) .leaf)) (initial 13) = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem accepted_7_17 : check 7 17
  (.cut .a 2 .leaf (.cut .s 36 (.cut .t 38 (.cut .a 3 .leaf (.cut .s 24 (.cut .t 25 (.cut .b 2 (.cut .s 20 (.cut .a
    4 .leaf (.cut .t 21 (.cut .s 18 (.skipS 2) (.cut .t 19 .order (.cut .s 19 (.cut .t 20 (.skipT 2) (.skipT 3))
    (.skipS 2)))) (.cut .s 18 (.skipS 2) (.cut .t 23 (.cut .s 19 (.cut .t 22 (.skipT 2) (.cut .a 5 .leaf (.cut .c 2
    .leaf (.cut .d 2 .leaf (.cut .e 2 (.cut .a 6 .leaf (.cut .a 7 .leaf (.cut .c 3 (.cut .a 8 (.cut .d 3 .leaf
    .leaf) .leaf) .leaf))) .leaf))))) (.skipS 2)) (.cut .s 19 (.cut .a 5 .leaf (.cut .t 24 (.skipT 2) (.skipT 5)))
    (.skipS 2)))))) (.cut .a 4 .leaf (.cut .t 21 .order .leaf))) (.cut .s 20 (.cut .a 4 (.cut .t 21 (.cut .s 18
    (.skipS 2) (.cut .t 19 .order (.cut .s 19 (.cut .t 20 (.skipT 2) (.skipT 3)) (.skipS 2)))) (.cut .s 18 (.skipS
    2) (.cut .t 23 (.cut .s 19 (.cut .t 22 (.skipT 2) (.cut .c 2 (.cut .b 3 (.cut .d 2 .leaf .leaf) .leaf) .leaf))
    (.skipS 2)) (.cut .s 19 (.cut .t 24 (.skipT 2) (.skipT 5)) (.skipS 2))))) (.cut .t 21 .leaf (.cut .s 18 (.skipS
    2) (.cut .t 23 .leaf (.cut .s 19 .leaf (.skipS 2)))))) (.cut .a 4 (.cut .t 21 .order (.cut .s 22 (.cut .t 23
    (.cut .s 21 (.skipS 3) (.skipS 2)) (.cut .s 21 (.skipS 3) (.skipS 2))) (.cut .t 23 .order .leaf))) (.cut .t 21
    .order (.cut .s 22 (.cut .t 23 (.cut .s 21 (.skipS 3) (.skipS 2)) (.cut .s 21 (.skipS 3) (.skipS 2))) (.cut .t
    23 .order (.cut .a 5 (.cut .s 23 (.cut .t 24 (.skipT 2) (.skipT 5)) (.skipS 2)) (.cut .s 23 (.cut .t 24 (.skipT
    2) (.skipT 5)) (.skipS 2))))))))) (.cut .b 2 (.cut .s 20 (.cut .a 4 .leaf (.cut .t 30 (.cut .s 18 (.skipS 2)
    .leaf) .leaf)) .leaf) (.cut .s 20 (.cut .a 4 (.cut .t 30 (.cut .s 18 (.skipS 2) (.cut .s 19 (.cut .t 27 (.cut .t
    26 (.skipT 2) (.skipT 3)) (.cut .t 28 (.skipT 2) .leaf)) (.skipS 2))) (.cut .s 18 (.skipS 2) .leaf)) (.cut .t 30
    (.cut .s 18 (.skipS 2) (.cut .s 19 (.cut .t 27 .leaf (.cut .a 5 (.cut .t 28 (.skipT 2) (.cut .c 2 (.cut .t 29
    (.cut .b 3 (.cut .d 2 (.cut .e 2 .leaf .leaf) .leaf) .leaf) (.skipT 2)) .leaf)) .leaf)) (.skipS 2))) (.cut .s 18
    (.skipS 2) (.cut .s 19 (.cut .t 34 (.cut .a 5 (.cut .t 32 (.cut .c 2 (.cut .b 3 (.cut .t 31 (.cut .d 2 .leaf
    .leaf) (.skipT 2)) (.cut .t 31 .leaf (.skipT 2))) (.cut .b 3 (.cut .t 31 .leaf (.skipT 2)) .leaf)) (.cut .c 2
    (.cut .b 3 .leaf (.cut .d 2 .leaf (.cut .t 33 (.skipT 3) (.skipT 2)))) (.cut .b 3 (.cut .d 2 (.cut .t 33 (.skipT
    3) (.skipT 2)) .leaf) .leaf))) (.cut .t 32 (.cut .c 2 (.cut .b 3 (.cut .t 31 .leaf (.skipT 2)) .leaf) .leaf)
    (.cut .c 2 (.cut .b 3 (.cut .d 2 (.cut .t 33 (.skipT 3) (.skipT 2)) .leaf) .leaf) .leaf))) (.cut .a 5 (.cut .t
    36 (.cut .c 2 (.cut .b 3 .leaf (.cut .d 2 .leaf (.cut .t 35 (.skipT 5) (.skipT 2)))) (.cut .b 3 (.cut .d 2 .leaf
    (.cut .t 35 (.skipT 5) (.skipT 2))) (.cut .d 2 (.cut .t 35 (.skipT 5) (.skipT 2)) .leaf))) (.cut .c 2 .leaf
    (.cut .b 3 .leaf (.cut .d 2 (.cut .t 37 (.cut .e 2 .leaf (.cut .b 4 .leaf (.cut .c 3 .leaf .leaf))) (.skipT 2))
    .leaf)))) (.cut .t 36 (.cut .c 2 (.cut .b 3 (.cut .d 2 (.cut .t 35 (.skipT 5) (.skipT 2)) (.cut .t 35 (.skipT 5)
    (.skipT 2))) (.cut .d 2 (.cut .t 35 (.skipT 5) (.skipT 2)) .leaf)) (.cut .b 3 (.cut .d 2 (.cut .t 35 (.skipT 5)
    (.skipT 2)) .leaf) .leaf)) (.cut .c 2 (.cut .b 3 (.cut .d 2 .leaf (.cut .t 37 (.cut .a 6 .leaf .leaf) (.skipT
    2))) (.cut .d 2 (.cut .t 37 (.cut .a 6 (.cut .e 2 .leaf (.cut .b 4 .leaf .leaf)) .leaf) (.skipT 2)) .leaf))
    (.cut .b 3 (.cut .d 2 (.cut .t 37 (.cut .a 6 (.cut .e 2 .leaf .leaf) .leaf) (.skipT 2)) .leaf) .leaf)))))
    (.skipS 2))))) (.cut .a 4 .leaf (.cut .t 30 (.cut .s 22 (.cut .t 27 (.cut .s 21 (.skipS 3) (.skipS 2)) (.cut .s
    21 (.skipS 3) (.skipS 2))) (.cut .t 27 (.cut .a 5 (.cut .s 23 (.cut .t 26 (.skipT 2) (.skipT 3)) (.skipS 2))
    (.cut .s 23 (.cut .t 26 (.skipT 2) (.skipT 3)) (.skipS 2))) (.cut .a 5 (.cut .s 23 (.cut .t 28 (.skipT 2) (.cut
    .c 2 .leaf (.cut .t 29 (.cut .b 3 .leaf (.cut .d 2 .leaf (.cut .e 2 .leaf .leaf))) (.skipT 2)))) (.skipS 2))
    (.cut .s 23 (.cut .t 28 (.skipT 2) (.cut .c 2 (.cut .t 29 (.cut .b 3 .leaf (.cut .d 2 (.cut .a 6 .leaf (.cut .e
    2 .leaf (.cut .a 7 (.cut .b 4 .leaf .leaf) .leaf))) (.cut .a 6 (.cut .e 2 .leaf .leaf) .leaf))) (.skipT 2))
    (.cut .t 29 (.cut .b 3 (.cut .d 2 (.cut .a 6 .leaf (.cut .e 2 (.cut .a 7 .leaf (.cut .c 3 .leaf (.cut .a 8 .leaf
    .leaf))) .leaf)) (.cut .a 6 (.cut .e 2 (.cut .c 3 (.cut .d 3 .leaf .leaf) .leaf) .leaf) .leaf)) .leaf) (.skipT
    2)))) (.skipS 2))))) (.cut .s 22 (.cut .t 34 (.cut .s 21 (.skipS 3) (.skipS 2)) (.cut .s 21 (.skipS 3) (.skipS
    2))) (.cut .t 34 (.cut .a 5 .leaf (.cut .s 23 (.cut .t 32 (.cut .c 2 (.cut .b 3 .leaf (.cut .t 31 (.cut .d 2
    .leaf (.cut .a 6 .leaf (.cut .e 2 .leaf (.cut .a 7 (.cut .b 4 .leaf (.cut .d 3 .leaf (.cut .b 5 .leaf .leaf)))
    (.cut .b 4 (.cut .a 8 .leaf .leaf) .leaf))))) (.skipT 2))) (.cut .b 3 (.cut .t 31 (.cut .d 2 .leaf (.cut .a 6
    .leaf (.cut .e 2 .leaf .leaf))) (.skipT 2)) (.cut .t 31 (.cut .d 2 (.cut .a 6 (.cut .e 2 .leaf (.cut .b 4 (.cut
    .c 3 .leaf .leaf) .leaf)) (.cut .e 2 (.cut .a 7 (.cut .b 4 (.cut .c 3 .leaf .leaf) .leaf) .leaf) .leaf)) .leaf)
    (.skipT 2)))) (.cut .c 2 .leaf (.cut .b 3 .leaf (.cut .t 33 (.skipT 3) (.skipT 2))))) (.skipS 2))) (.cut .a 5
    .leaf (.cut .s 23 (.cut .t 36 (.cut .c 2 .leaf (.cut .b 3 .leaf (.cut .t 35 (.skipT 5) (.skipT 2)))) .leaf)
    (.skipS 2)))))))))) (.cut .t 25 .order (.cut .b 2 .leaf (.cut .a 4 .leaf (.cut .s 29 (.cut .t 30 (.cut .s 26
    (.cut .t 27 (.cut .a 5 (.cut .s 25 (.skipS 5) (.skipS 2)) (.cut .s 25 (.skipS 5) (.skipS 2))) (.cut .a 5 .leaf
    (.cut .t 28 (.skipT 2) (.cut .s 25 (.skipS 5) (.skipS 2))))) (.cut .t 27 .order (.cut .a 5 .leaf (.cut .s 27
    (.skipS 3) .leaf)))) (.cut .s 26 (.cut .t 34 (.cut .a 5 .leaf (.cut .t 32 (.cut .s 25 (.skipS 5) (.skipS 2))
    .leaf)) .leaf) .leaf)) (.cut .t 30 .order .leaf))))))) (.cut .a 3 .leaf (.cut .s 24 (.cut .t 78 (.cut .b 2 .leaf
    (.cut .s 20 (.cut .a 4 .leaf (.cut .t 52 (.cut .s 18 (.skipS 2) (.cut .s 19 (.cut .t 44 (.cut .a 5 (.cut .t 41
    (.cut .c 2 .leaf (.cut .b 3 .leaf (.cut .d 2 .leaf (.cut .t 39 (.skipT 3) (.cut .t 40 (.skipT 2) (.cut .e 2
    .leaf (.cut .b 4 .leaf (.cut .c 3 (.cut .d 3 (.cut .b 5 .leaf (.cut .e 3 .leaf (.cut .b 6 .leaf .leaf))) .leaf)
    .leaf)))))))) .leaf) (.cut .t 41 (.cut .c 2 (.cut .b 3 (.cut .d 2 .leaf (.cut .t 39 (.skipT 3) .leaf)) (.cut .d
    2 (.cut .t 39 (.skipT 3) .leaf) (.cut .t 39 (.skipT 3) (.cut .a 6 (.cut .t 40 (.skipT 2) (.cut .e 2 .leaf (.cut
    .b 4 .leaf .leaf))) (.cut .t 40 (.skipT 2) .leaf))))) (.cut .b 3 (.cut .d 2 (.cut .t 39 (.skipT 3) (.cut .a 6
    .leaf (.cut .t 40 (.skipT 2) .leaf))) (.cut .t 39 (.skipT 3) (.cut .a 6 (.cut .t 40 (.skipT 2) (.cut .e 2 (.cut
    .c 3 .leaf (.cut .d 3 .leaf .leaf)) .leaf)) .leaf))) (.cut .d 2 (.cut .t 39 (.skipT 3) (.cut .a 6 (.cut .t 40
    (.skipT 2) (.cut .e 2 (.cut .b 4 (.cut .c 3 .leaf .leaf) .leaf) .leaf)) .leaf)) .leaf))) (.cut .c 2 (.cut .b 3
    .leaf (.cut .d 2 .leaf (.cut .t 42 (.skipT 2) (.cut .a 6 .leaf (.cut .t 43 (.cut .a 7 (.cut .e 2 .leaf (.cut .b
    4 .leaf .leaf)) (.cut .e 2 (.cut .b 4 (.cut .a 8 .leaf (.cut .d 3 .leaf (.cut .a 9 .leaf (.cut .a 10 .leaf (.cut
    .d 4 .leaf (.cut .a 11 .leaf .leaf)))))) .leaf) .leaf)) (.skipT 2)))))) (.cut .b 3 (.cut .d 2 .leaf (.cut .t 42
    (.skipT 2) (.cut .a 6 .leaf (.cut .t 43 (.cut .a 7 (.cut .e 2 (.cut .c 3 .leaf .leaf) .leaf) .leaf) (.skipT
    2))))) (.cut .d 2 (.cut .t 42 (.skipT 2) (.cut .a 6 .leaf (.cut .t 43 (.cut .a 7 (.cut .e 2 (.cut .b 4 (.cut .c
    3 .leaf .leaf) .leaf) .leaf) .leaf) (.skipT 2)))) .leaf))))) (.cut .a 5 .leaf (.cut .t 48 (.cut .c 2 .leaf (.cut
    .b 3 (.cut .d 2 .leaf (.cut .t 46 (.cut .a 6 .leaf (.cut .t 45 (.skipT 3) (.skipT 2))) .leaf)) (.cut .d 2 (.cut
    .t 46 (.cut .a 6 .leaf (.cut .t 45 (.skipT 3) (.skipT 2))) .leaf) (.cut .t 46 (.cut .a 6 (.cut .t 45 (.skipT 3)
    (.skipT 2)) .leaf) (.cut .a 6 (.cut .t 47 (.cut .b 4 (.cut .e 2 .leaf (.cut .c 3 (.cut .d 3 .leaf .leaf) .leaf))
    (.cut .e 2 (.cut .c 3 (.cut .d 3 (.cut .b 5 .leaf (.cut .b 6 .leaf .leaf)) .leaf) .leaf) .leaf)) (.skipT 2))
    (.cut .t 47 .leaf (.skipT 2))))))) (.cut .c 2 .leaf (.cut .b 3 .leaf (.cut .d 2 .leaf (.cut .t 50 (.cut .a 6
    .leaf (.cut .t 49 (.skipT 7) (.skipT 2))) (.cut .a 6 .leaf (.cut .t 51 (.skipT 3) (.skipT 2)))))))))) (.skipS
    2))) (.cut .s 18 (.skipS 2) (.cut .s 19 (.cut .t 63 (.cut .a 5 .leaf (.cut .c 2 .leaf (.cut .t 57 (.cut .b 3
    .leaf (.cut .d 2 .leaf (.cut .t 54 (.cut .a 6 .leaf (.cut .t 53 (.cut .a 7 .leaf (.cut .b 4 .leaf (.cut .e 2
    .leaf (.cut .c 3 .leaf (.cut .a 8 (.cut .d 3 .leaf (.cut .b 5 .leaf (.cut .c 4 .leaf (.cut .b 6 .leaf (.cut .d 4
    .leaf (.cut .e 3 .leaf .leaf)))))) (.cut .d 3 (.cut .b 5 .leaf (.cut .a 9 .leaf .leaf)) .leaf)))))) (.skipT 2)))
    .leaf))) .leaf))) .leaf) (.skipS 2))))) (.cut .a 4 .leaf (.cut .t 52 (.cut .s 22 (.cut .t 44 (.cut .s 21 (.skipS
    3) (.skipS 2)) .leaf) .leaf) .leaf)))) .leaf) .leaf))) (.cut .t 38 (.cut .a 3 .leaf (.cut .t 25 .order .leaf))
    .leaf))) (initial 17) = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem accepted_7_19 : check 7 19
  (.cut .a 2 .leaf (.cut .s 40 (.cut .a 3 .leaf (.cut .t 42 (.cut .s 26 (.cut .t 28 (.cut .b 2 .leaf (.cut .a 4
    (.cut .s 22 (.cut .t 24 (.cut .t 22 (.cut .s 20 (.skipS 2) (.cut .t 21 .order (.skipT 2))) .leaf) .leaf) .leaf)
    (.cut .s 22 (.cut .t 24 (.cut .t 22 (.cut .s 20 (.skipS 2) (.cut .t 21 .order (.skipT 2))) (.cut .s 20 (.skipS
    2) (.cut .s 21 (.skipS 3) (.skipS 2)))) (.cut .s 20 (.skipS 2) (.cut .t 26 (.cut .s 21 (.skipS 3) (.skipS 2))
    (.cut .s 21 (.skipS 3) (.skipS 2))))) (.cut .t 24 (.cut .t 22 .order (.cut .s 24 (.cut .a 5 (.cut .t 23 .order
    (.skipT 2)) (.cut .t 23 .order (.skipT 2))) .order)) (.cut .s 24 (.cut .t 26 (.cut .a 5 (.cut .s 23 (.cut .t 25
    (.skipT 5) (.skipT 2)) (.skipS 2)) (.cut .s 23 (.cut .t 25 (.skipT 5) (.skipT 2)) (.skipS 2))) (.cut .a 5 .leaf
    (.cut .s 23 (.cut .t 27 (.skipT 3) (.skipT 2)) (.skipS 2)))) (.cut .t 26 (.cut .a 5 .leaf (.cut .t 25 .order
    (.skipT 2))) .leaf)))))) (.cut .b 2 .leaf (.cut .a 4 .leaf (.cut .s 22 (.cut .t 34 (.cut .s 20 (.skipS 2) (.cut
    .t 31 (.cut .s 21 (.skipS 3) (.skipS 2)) (.cut .s 21 (.skipS 3) (.skipS 2)))) (.cut .s 20 (.skipS 2) .leaf))
    (.cut .t 34 (.cut .s 24 (.cut .t 31 (.cut .a 5 .leaf (.cut .s 23 (.cut .t 29 (.cut .b 3 .leaf (.cut .c 2 .leaf
    (.cut .d 2 .leaf (.cut .a 6 .leaf (.cut .e 2 .leaf (.cut .a 7 .leaf (.cut .b 4 .leaf (.cut .a 8 .leaf (.cut .c 3
    .leaf (.cut .d 3 .leaf (.cut .b 5 (.cut .a 9 .leaf (.cut .e 3 .leaf (.cut .a 10 .leaf (.cut .c 4 (.cut .a 11
    .leaf (.cut .d 4 .leaf (.cut .a 12 (.cut .e 4 .leaf .leaf) .leaf))) (.cut .a 11 (.cut .d 4 .leaf .leaf)
    .leaf))))) (.cut .a 9 (.cut .e 3 .leaf (.cut .b 6 (.cut .c 4 .leaf (.cut .d 4 .leaf (.cut .e 4 .leaf .leaf)))
    (.cut .c 4 (.cut .d 4 .leaf .leaf) .leaf))) (.cut .e 3 (.cut .a 10 (.cut .b 6 (.cut .c 4 .leaf .leaf) .leaf)
    .leaf) .leaf))))))))))))) .leaf) (.skipS 2))) .leaf) .leaf) .leaf))))) (.cut .t 28 (.cut .b 2 .leaf (.cut .a 4
    .leaf (.cut .t 24 .order .leaf))) .leaf)) .leaf)) .leaf)) (initial 19) = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem accepted_5_37 : check 5 37
  (.cut .a 2 .leaf (.cut .a 3 .leaf (.cut .b 2 .leaf (.cut .s 76 (.cut .t 78 (.cut .a 4 .leaf (.cut .s 50 (.cut .t
    52 (.cut .b 3 (.cut .t 44 (.cut .s 43 (.cut .a 5 (.cut .s 40 (.cut .t 41 (.cut .s 38 (.skipS 2) .leaf) .leaf)
    .leaf) (.cut .s 40 (.cut .t 41 (.cut .s 38 (.skipS 2) (.cut .t 39 .order (.cut .s 39 (.skipS 3) (.skipS 2))))
    (.cut .s 38 (.skipS 2) (.cut .t 42 (.skipT 2) (.cut .s 39 (.skipS 3) (.skipS 2))))) (.cut .t 41 .order (.cut .s
    41 (.cut .t 42 (.skipT 2) (.cut .a 6 .leaf (.cut .t 43 (.cut .c 2 (.cut .a 7 (.cut .d 2 .leaf (.cut .e 2 .leaf
    .leaf)) (.cut .d 2 (.cut .e 2 .leaf (.cut .a 8 .leaf .leaf)) (.cut .e 2 (.cut .a 8 (.cut .d 3 .leaf .leaf)
    .leaf) .leaf))) (.cut .a 7 (.cut .d 2 (.cut .e 2 .leaf .leaf) .leaf) .leaf)) (.skipT 2)))) (.cut .t 42 .order
    (.cut .a 6 .leaf (.cut .s 42 (.skipS 2) (.cut .t 43 .order (.skipT 2))))))))) .order) (.cut .s 43 (.cut .a 5
    .leaf (.cut .s 40 (.cut .t 48 (.cut .s 38 (.skipS 2) (.cut .t 46 (.cut .s 39 (.skipS 3) (.skipS 2)) (.cut .s 39
    (.skipS 3) (.skipS 2)))) (.cut .s 38 (.skipS 2) .leaf)) (.cut .t 48 (.cut .t 46 (.cut .s 41 (.cut .a 6 .leaf
    (.cut .t 45 (.skipT 3) (.skipT 2))) .leaf) .leaf) .leaf))) .leaf)) (.cut .t 44 (.cut .s 43 (.cut .a 5 (.cut .s
    40 .leaf (.cut .t 41 .order (.cut .s 41 .leaf (.cut .t 42 .order (.cut .b 4 (.cut .s 42 (.skipS 2) (.cut .t 43
    .order (.skipT 2))) .leaf))))) .leaf) .order) (.cut .s 43 (.cut .a 5 (.cut .s 40 (.cut .t 48 (.cut .s 38 (.skipS
    2) (.cut .t 46 (.cut .b 4 (.cut .s 39 (.skipS 3) (.skipS 2)) .leaf) (.cut .b 4 (.cut .s 39 (.skipS 3) (.skipS
    2)) .leaf))) (.cut .s 38 (.skipS 2) (.cut .t 50 (.cut .b 4 (.cut .s 39 (.skipS 3) (.skipS 2)) (.cut .s 39
    (.skipS 3) (.skipS 2))) (.cut .b 4 (.cut .s 39 (.skipS 3) (.skipS 2)) (.cut .s 39 (.skipS 3) (.skipS 2))))))
    (.cut .t 48 (.cut .t 46 (.cut .s 41 (.cut .b 4 (.cut .t 45 (.skipT 3) (.skipT 2)) .leaf) (.cut .b 4 (.cut .s 42
    (.skipS 2) (.cut .t 45 (.skipT 3) (.skipT 2))) (.cut .s 42 (.skipS 2) .leaf))) (.cut .s 41 (.cut .b 4 (.cut .t
    47 (.cut .c 2 (.cut .d 2 (.cut .e 2 .leaf .leaf) .leaf) .leaf) (.skipT 2)) .leaf) (.cut .b 4 (.cut .s 42 (.skipS
    2) (.cut .t 47 (.cut .c 2 .leaf (.cut .d 2 .leaf .leaf)) (.skipT 2))) (.cut .s 42 (.skipS 2) (.cut .t 47 .leaf
    (.skipT 2)))))) (.cut .s 41 (.cut .t 50 (.cut .b 4 (.cut .t 49 (.skipT 7) (.skipT 2)) (.cut .t 49 (.skipT 7)
    (.skipT 2))) (.cut .b 4 .leaf (.cut .t 51 (.skipT 3) (.skipT 2)))) (.cut .t 50 (.cut .b 4 (.cut .s 42 (.skipS 2)
    .leaf) (.cut .s 42 (.skipS 2) (.cut .t 49 (.skipT 7) (.skipT 2)))) (.cut .b 4 .leaf (.cut .s 42 (.skipS 2) (.cut
    .t 51 (.skipT 3) (.skipT 2)))))))) (.cut .s 40 .leaf (.cut .t 48 .leaf (.cut .s 41 .leaf (.cut .t 50 .leaf (.cut
    .b 4 (.cut .a 6 (.cut .s 42 (.skipS 2) .leaf) .leaf) .leaf)))))) (.cut .a 5 (.cut .t 48 (.cut .s 46 (.cut .t 46
    (.cut .s 44 (.skipS 2) (.cut .b 4 (.cut .t 45 .order (.skipT 2)) (.cut .t 45 .order (.skipT 2)))) (.cut .s 44
    (.skipS 2) (.cut .b 4 .leaf (.cut .s 45 (.skipS 3) (.skipS 2))))) (.cut .t 46 .order (.cut .s 48 (.cut .b 4
    .leaf (.cut .t 47 .order (.skipT 2))) .order))) (.cut .s 46 (.cut .s 44 (.skipS 2) (.cut .t 50 (.cut .b 4 .leaf
    (.cut .s 45 (.skipS 3) (.skipS 2))) .leaf)) .leaf)) (.cut .t 48 (.cut .s 46 (.cut .t 46 .leaf (.cut .s 44
    (.skipS 2) (.cut .b 4 (.cut .a 6 (.cut .s 45 (.skipS 3) (.skipS 2)) .leaf) .leaf))) (.cut .t 46 .order (.cut .s
    48 (.cut .b 4 (.cut .a 6 (.cut .t 47 .order (.skipT 2)) (.cut .t 47 .order (.skipT 2))) .leaf) .order))) (.cut
    .s 46 (.cut .s 44 (.skipS 2) (.cut .t 50 (.cut .b 4 (.cut .a 6 (.cut .s 45 (.skipS 3) (.skipS 2)) .leaf) .leaf)
    (.cut .b 4 (.cut .a 6 (.cut .s 45 (.skipS 3) (.skipS 2)) (.cut .s 45 (.skipS 3) (.skipS 2))) (.cut .a 6 (.cut .s
    45 (.skipS 3) (.skipS 2)) .leaf)))) (.cut .s 48 (.cut .t 50 (.cut .b 4 (.cut .a 6 (.cut .s 47 (.cut .t 49
    (.skipT 7) (.skipT 2)) (.skipS 2)) (.cut .s 47 .leaf (.skipS 2))) (.cut .a 6 (.cut .s 47 .leaf (.skipS 2))
    .leaf)) (.cut .b 4 (.cut .a 6 (.cut .s 47 (.cut .t 51 (.skipT 3) (.skipT 2)) (.skipS 2)) (.cut .s 47 (.cut .t 51
    (.skipT 3) (.skipT 2)) (.skipS 2))) (.cut .a 6 (.cut .s 47 (.cut .t 51 (.skipT 3) (.skipT 2)) (.skipS 2))
    .leaf))) (.cut .t 50 (.cut .b 4 (.cut .a 6 (.cut .t 49 .order (.skipT 2)) (.cut .t 49 .order (.skipT 2))) (.cut
    .a 6 (.cut .t 49 .order (.skipT 2)) (.cut .t 49 .order (.skipT 2)))) (.cut .b 4 (.cut .a 6 .leaf (.cut .s 49
    (.skipS 7) (.skipS 2))) (.cut .a 6 (.cut .s 49 (.skipS 7) (.skipS 2)) (.cut .s 49 (.skipS 7) (.skipS
    2)))))))))))) (.cut .b 3 .leaf (.cut .s 43 (.cut .t 63 (.cut .a 5 (.cut .s 40 (.cut .t 57 (.cut .s 38 (.skipS 2)
    (.cut .t 54 (.cut .b 4 (.cut .s 39 (.skipS 3) (.skipS 2)) (.cut .s 39 (.skipS 3) (.skipS 2))) (.cut .b 4 .leaf
    (.cut .s 39 (.skipS 3) (.skipS 2))))) (.cut .s 38 (.skipS 2) (.cut .b 4 .leaf (.cut .t 60 (.cut .s 39 (.skipS 3)
    (.skipS 2)) .leaf)))) (.cut .t 57 (.cut .s 41 (.cut .t 54 (.cut .b 4 .leaf (.cut .t 53 (.cut .c 2 (.cut .d 2
    .leaf (.cut .b 5 .leaf (.cut .e 2 (.cut .b 6 .leaf (.cut .b 7 .leaf (.cut .d 3 .leaf .leaf))) .leaf))) (.cut .d
    2 (.cut .b 5 (.cut .e 2 .leaf .leaf) .leaf) .leaf)) (.skipT 2))) (.cut .b 4 .leaf (.cut .t 55 (.skipT 5) (.cut
    .t 56 (.skipT 2) (.skipT 3))))) (.cut .t 54 (.cut .b 4 .leaf (.cut .s 42 (.skipS 2) .leaf)) .leaf)) .leaf))
    (.cut .s 40 (.cut .t 57 (.cut .s 38 (.skipS 2) (.cut .t 54 .leaf (.cut .b 4 (.cut .s 39 (.skipS 3) (.skipS 2))
    .leaf))) (.cut .s 38 (.skipS 2) (.cut .b 4 (.cut .t 60 (.cut .s 39 (.skipS 3) (.skipS 2)) (.cut .s 39 (.skipS 3)
    (.skipS 2))) (.cut .t 60 .leaf (.cut .s 39 (.skipS 3) (.skipS 2)))))) (.cut .t 57 (.cut .s 41 (.cut .t 54 .leaf
    (.cut .b 4 (.cut .a 6 (.cut .t 55 (.skipT 5) (.cut .t 56 (.skipT 2) (.skipT 3))) .leaf) .leaf)) (.cut .t 54
    (.cut .b 4 (.cut .a 6 (.cut .s 42 (.skipS 2) (.cut .t 53 .leaf (.skipT 2))) .leaf) .leaf) (.cut .b 4 (.cut .a 6
    (.cut .s 42 (.skipS 2) (.cut .t 55 (.skipT 5) (.cut .t 56 (.skipT 2) (.skipT 3)))) (.cut .s 42 (.skipS 2) (.cut
    .t 55 (.skipT 5) (.cut .t 56 (.skipT 2) (.skipT 3))))) (.cut .a 6 (.cut .s 42 (.skipS 2) (.cut .t 55 (.skipT 5)
    (.cut .t 56 (.skipT 2) (.skipT 3)))) .leaf)))) (.cut .s 41 (.cut .b 4 (.cut .t 60 (.cut .a 6 (.cut .t 58 (.skipT
    2) (.cut .t 59 (.cut .c 2 (.cut .d 2 .leaf (.cut .e 2 .leaf .leaf)) (.cut .d 2 (.cut .e 2 .leaf .leaf) .leaf))
    (.skipT 2))) (.cut .t 58 (.skipT 2) (.cut .t 59 .leaf (.skipT 2)))) (.cut .a 6 (.cut .t 61 (.cut .c 2 .leaf
    (.cut .d 2 .leaf .leaf)) (.cut .t 62 (.skipT 2) (.skipT 3))) (.cut .t 61 (.cut .c 2 (.cut .a 7 (.cut .d 2 (.cut
    .e 2 .leaf .leaf) .leaf) .leaf) .leaf) (.cut .t 62 (.skipT 2) (.skipT 3))))) (.cut .t 60 .leaf (.cut .a 6 (.cut
    .t 61 .leaf (.cut .t 62 (.skipT 2) (.skipT 3))) .leaf))) (.cut .b 4 (.cut .t 60 (.cut .a 6 (.cut .s 42 (.skipS
    2) (.cut .t 58 (.skipT 2) .leaf)) (.cut .s 42 (.skipS 2) (.cut .t 58 (.skipT 2) (.cut .t 59 (.cut .c 2 (.cut .a
    7 (.cut .d 2 .leaf (.cut .e 2 .leaf .leaf)) (.cut .d 2 (.cut .e 2 .leaf .leaf) .leaf)) .leaf) (.skipT 2)))))
    (.cut .a 6 .leaf (.cut .s 42 (.skipS 2) (.cut .t 61 (.cut .c 2 (.cut .a 7 .leaf (.cut .d 2 .leaf (.cut .e 2
    .leaf .leaf))) (.cut .a 7 (.cut .d 2 .leaf .leaf) (.cut .d 2 (.cut .e 2 (.cut .a 8 .leaf .leaf) .leaf) .leaf)))
    (.cut .t 62 (.skipT 2) (.skipT 3)))))) (.cut .t 60 (.cut .a 6 (.cut .s 42 (.skipS 2) (.cut .t 58 (.skipT 2)
    (.cut .t 59 (.cut .c 2 (.cut .d 2 (.cut .b 5 .leaf (.cut .e 2 (.cut .b 6 .leaf .leaf) .leaf)) .leaf) .leaf)
    (.skipT 2)))) (.cut .s 42 (.skipS 2) .leaf)) (.cut .a 6 (.cut .s 42 (.skipS 2) (.cut .t 61 (.cut .c 2 (.cut .d 2
    .leaf (.cut .b 5 .leaf (.cut .e 2 (.cut .b 6 .leaf .leaf) .leaf))) (.cut .d 2 (.cut .b 5 (.cut .e 2 .leaf .leaf)
    .leaf) .leaf)) (.cut .t 62 (.skipT 2) (.skipT 3)))) (.cut .s 42 (.skipS 2) (.cut .t 61 .leaf (.cut .t 62 (.skipT
    2) (.skipT 3))))))))))) (.cut .a 5 .leaf (.cut .s 40 (.cut .t 70 (.cut .s 38 (.skipS 2) (.cut .b 4 (.cut .s 39
    (.skipS 3) (.skipS 2)) (.cut .s 39 (.skipS 3) (.skipS 2)))) (.cut .s 38 (.skipS 2) (.cut .b 4 (.cut .s 39
    (.skipS 3) (.skipS 2)) (.cut .s 39 (.skipS 3) (.skipS 2))))) (.cut .t 70 (.cut .s 41 (.cut .b 4 (.cut .a 6 .leaf
    (.cut .t 66 (.cut .t 64 (.skipT 2) (.cut .c 2 (.cut .t 65 (.skipT 5) (.skipT 2)) (.cut .t 65 (.skipT 5) (.skipT
    2)))) (.cut .t 68 (.cut .c 2 .leaf (.cut .t 67 (.cut .a 7 (.cut .d 2 .leaf (.cut .e 2 .leaf .leaf)) (.cut .d 2
    (.cut .e 2 .leaf (.cut .a 8 .leaf (.cut .a 9 .leaf .leaf))) .leaf)) (.skipT 2))) (.cut .c 2 .leaf (.cut .t 69
    (.skipT 3) (.skipT 2)))))) (.cut .a 6 (.cut .t 66 (.cut .t 64 (.skipT 2) (.cut .c 2 (.cut .t 65 (.skipT 5)
    (.skipT 2)) (.cut .t 65 (.skipT 5) (.skipT 2)))) (.cut .t 68 (.cut .c 2 (.cut .t 67 (.cut .d 2 .leaf (.cut .b 5
    .leaf (.cut .e 2 .leaf (.cut .b 6 .leaf (.cut .b 7 .leaf (.cut .d 3 .leaf .leaf)))))) (.skipT 2)) (.cut .t 67
    (.cut .d 2 (.cut .b 5 .leaf (.cut .e 2 .leaf .leaf)) .leaf) (.skipT 2))) (.cut .c 2 .leaf (.cut .t 69 (.skipT 3)
    (.skipT 2))))) (.cut .t 66 .leaf (.cut .t 68 (.cut .c 2 (.cut .t 67 .leaf (.skipT 2)) .leaf) (.cut .c 2 (.cut .t
    69 (.skipT 3) (.skipT 2)) (.cut .t 69 (.skipT 3) (.skipT 2))))))) (.cut .b 4 (.cut .a 6 .leaf (.cut .t 66 (.cut
    .s 42 (.skipS 2) (.cut .t 64 (.skipT 2) .leaf)) (.cut .s 42 (.skipS 2) .leaf))) (.cut .a 6 (.cut .t 66 (.cut .s
    42 (.skipS 2) (.cut .t 64 (.skipT 2) (.cut .c 2 .leaf (.cut .t 65 (.skipT 5) (.skipT 2))))) (.cut .s 42 (.skipS
    2) .leaf)) (.cut .t 66 (.cut .s 42 (.skipS 2) (.cut .t 64 (.skipT 2) (.cut .c 2 (.cut .t 65 (.skipT 5) (.skipT
    2)) (.cut .t 65 (.skipT 5) (.skipT 2))))) (.cut .s 42 (.skipS 2) (.cut .t 68 (.cut .c 2 (.cut .t 67 (.cut .a 7
    (.cut .d 2 .leaf (.cut .b 5 .leaf (.cut .e 2 .leaf (.cut .b 6 .leaf .leaf)))) (.cut .d 2 (.cut .b 5 .leaf (.cut
    .e 2 .leaf (.cut .a 8 .leaf (.cut .b 6 (.cut .a 9 .leaf .leaf) .leaf)))) (.cut .b 5 (.cut .e 2 (.cut .a 8 .leaf
    (.cut .a 9 (.cut .d 3 .leaf .leaf) .leaf)) .leaf) .leaf))) (.skipT 2)) (.cut .t 67 (.cut .a 7 (.cut .d 2 (.cut
    .b 5 .leaf (.cut .e 2 (.cut .b 6 .leaf .leaf) .leaf)) .leaf) .leaf) (.skipT 2))) (.cut .c 2 (.cut .t 69 (.skipT
    3) (.skipT 2)) (.cut .t 69 (.skipT 3) (.skipT 2))))))))) (.cut .s 41 (.cut .b 4 .leaf (.cut .a 6 .leaf (.cut .t
    74 (.cut .t 72 (.cut .c 2 (.cut .a 7 (.cut .d 2 .leaf (.cut .t 71 (.cut .b 5 .leaf .leaf) (.skipT 2))) (.cut .d
    2 (.cut .t 71 (.cut .b 5 .leaf (.cut .a 8 (.cut .e 2 .leaf .leaf) .leaf)) (.skipT 2)) (.cut .t 71 .leaf (.skipT
    2)))) (.cut .a 7 (.cut .d 2 (.cut .t 71 (.cut .b 5 (.cut .e 2 .leaf .leaf) .leaf) (.skipT 2)) .leaf) (.cut .d 2
    (.cut .t 71 .leaf (.skipT 2)) .leaf))) (.cut .c 2 (.cut .a 7 .leaf (.cut .d 2 .leaf (.cut .t 73 (.cut .b 5 (.cut
    .a 8 (.cut .e 2 .leaf (.cut .d 3 .leaf .leaf)) (.cut .e 2 (.cut .a 9 .leaf (.cut .a 10 .leaf (.cut .d 3 (.cut .a
    11 .leaf .leaf) .leaf))) .leaf)) .leaf) (.skipT 2)))) (.cut .a 7 (.cut .d 2 (.cut .t 73 (.cut .b 5 .leaf (.cut
    .e 2 .leaf .leaf)) (.skipT 2)) (.cut .t 73 .leaf (.skipT 2))) (.cut .d 2 (.cut .t 73 (.cut .b 5 (.cut .a 8 (.cut
    .e 2 .leaf .leaf) .leaf) .leaf) (.skipT 2)) .leaf)))) (.cut .t 76 (.cut .c 2 (.cut .a 7 .leaf (.cut .d 2 .leaf
    (.cut .t 75 (.skipT 3) (.skipT 2)))) (.cut .a 7 (.cut .d 2 .leaf (.cut .t 75 (.skipT 3) (.skipT 2))) (.cut .d 2
    (.cut .t 75 (.skipT 3) (.skipT 2)) (.cut .t 75 (.skipT 3) (.skipT 2))))) (.cut .c 2 .leaf (.cut .a 7 (.cut .d 2
    .leaf (.cut .t 77 (.skipT 7) (.skipT 2))) (.cut .d 2 (.cut .t 77 (.skipT 7) (.skipT 2)) (.cut .t 77 (.skipT 7)
    (.skipT 2))))))))) (.cut .b 4 .leaf (.cut .a 6 .leaf (.cut .s 42 (.skipS 2) (.cut .t 74 (.cut .t 72 (.cut .c 2
    .leaf (.cut .a 7 .leaf (.cut .t 71 (.cut .d 2 (.cut .b 5 .leaf (.cut .a 8 .leaf (.cut .e 2 .leaf (.cut .b 6
    .leaf (.cut .a 9 .leaf (.cut .a 10 .leaf (.cut .c 3 (.cut .b 7 .leaf (.cut .a 11 .leaf (.cut .b 8 .leaf (.cut .e
    3 .leaf (.cut .a 12 .leaf .leaf))))) (.cut .b 7 (.cut .a 11 .leaf .leaf) .leaf)))))))) (.cut .b 5 (.cut .a 8
    .leaf (.cut .e 2 .leaf .leaf)) .leaf)) (.skipT 2)))) (.cut .c 2 .leaf (.cut .a 7 .leaf (.cut .d 2 .leaf (.cut .t
    73 (.cut .b 5 .leaf (.cut .a 8 .leaf (.cut .e 2 .leaf .leaf))) (.skipT 2)))))) .leaf))))))))) (.cut .t 63 (.cut
    .a 5 .leaf (.cut .s 46 (.cut .t 57 (.cut .t 54 (.cut .s 44 (.skipS 2) (.cut .b 4 (.cut .a 6 (.cut .s 45 (.skipS
    3) (.skipS 2)) (.cut .s 45 (.skipS 3) (.skipS 2))) (.cut .a 6 (.cut .s 45 (.skipS 3) (.skipS 2)) .leaf))) (.cut
    .s 44 (.skipS 2) (.cut .b 4 (.cut .a 6 .leaf (.cut .s 45 (.skipS 3) (.skipS 2))) (.cut .a 6 (.cut .s 45 (.skipS
    3) (.skipS 2)) (.cut .s 45 (.skipS 3) (.skipS 2)))))) (.cut .s 44 (.skipS 2) (.cut .b 4 (.cut .t 60 (.cut .a 6
    .leaf (.cut .s 45 (.skipS 3) (.skipS 2))) .leaf) (.cut .t 60 (.cut .a 6 (.cut .s 45 (.skipS 3) (.skipS 2)) (.cut
    .s 45 (.skipS 3) (.skipS 2))) (.cut .a 6 (.cut .s 45 (.skipS 3) (.skipS 2)) (.cut .s 45 (.skipS 3) (.skipS
    2))))))) (.cut .t 57 (.cut .s 48 (.cut .t 54 (.cut .b 4 (.cut .a 6 .leaf (.cut .s 47 (.cut .t 53 (.cut .c 2
    (.cut .a 7 (.cut .d 2 .leaf (.cut .e 2 .leaf .leaf)) (.cut .d 2 (.cut .e 2 .leaf .leaf) .leaf)) .leaf) (.skipT
    2)) (.skipS 2))) (.cut .a 6 (.cut .s 47 (.cut .t 53 (.cut .c 2 (.cut .d 2 (.cut .b 5 .leaf (.cut .e 2 (.cut .b 6
    .leaf (.cut .b 7 .leaf .leaf)) .leaf)) .leaf) .leaf) (.skipT 2)) (.skipS 2)) (.cut .s 47 .leaf (.skipS 2))))
    (.cut .b 4 (.cut .a 6 .leaf (.cut .s 47 (.cut .t 55 (.skipT 5) (.cut .t 56 (.skipT 2) (.skipT 3))) (.skipS 2)))
    (.cut .a 6 (.cut .s 47 (.cut .t 55 (.skipT 5) (.cut .t 56 (.skipT 2) (.skipT 3))) (.skipS 2)) (.cut .s 47 (.cut
    .t 55 (.skipT 5) (.cut .t 56 (.skipT 2) (.skipT 3))) (.skipS 2))))) (.cut .t 54 (.cut .b 4 (.cut .a 6 .leaf
    (.cut .s 49 (.skipS 7) (.skipS 2))) (.cut .a 6 (.cut .s 49 (.skipS 7) (.skipS 2)) (.cut .s 49 (.skipS 7) (.skipS
    2)))) (.cut .b 4 .leaf (.cut .a 6 (.cut .t 55 (.skipT 5) .leaf) (.cut .t 55 (.skipT 5) (.cut .s 49 (.skipS 7)
    (.skipS 2))))))) (.cut .s 48 (.cut .b 4 .leaf (.cut .t 60 (.cut .a 6 .leaf (.cut .s 47 (.cut .t 58 (.skipT 2)
    (.cut .t 59 (.cut .c 2 (.cut .a 7 (.cut .d 2 .leaf (.cut .b 5 .leaf (.cut .e 2 .leaf .leaf))) (.cut .d 2 (.cut
    .b 5 .leaf (.cut .e 2 .leaf (.cut .a 8 (.cut .b 6 .leaf .leaf) .leaf))) (.cut .b 5 (.cut .e 2 (.cut .a 8 .leaf
    (.cut .a 9 .leaf .leaf)) .leaf) .leaf))) (.cut .a 7 (.cut .d 2 (.cut .b 5 (.cut .e 2 .leaf (.cut .c 3 .leaf
    (.cut .e 3 (.cut .c 4 .leaf .leaf) .leaf))) .leaf) .leaf) .leaf)) (.skipT 2))) (.skipS 2))) (.cut .a 6 .leaf
    (.cut .s 47 (.cut .t 61 (.cut .c 2 (.cut .a 7 .leaf (.cut .d 2 .leaf (.cut .b 5 .leaf (.cut .e 2 .leaf (.cut .a
    8 .leaf (.cut .b 6 (.cut .a 9 (.cut .d 3 .leaf (.cut .e 3 .leaf .leaf)) .leaf) .leaf)))))) (.cut .a 7 (.cut .d 2
    .leaf (.cut .b 5 .leaf (.cut .e 2 (.cut .b 6 .leaf (.cut .c 3 .leaf (.cut .b 7 .leaf (.cut .d 3 (.cut .b 8 (.cut
    .c 4 .leaf .leaf) .leaf) .leaf)))) .leaf))) (.cut .d 2 (.cut .b 5 (.cut .e 2 .leaf (.cut .a 8 .leaf (.cut .a 9
    .leaf .leaf))) (.cut .e 2 (.cut .a 8 .leaf (.cut .b 6 (.cut .a 9 (.cut .c 3 .leaf .leaf) .leaf) .leaf)) .leaf))
    .leaf))) (.cut .t 62 (.skipT 2) (.skipT 3))) (.skipS 2))))) (.cut .b 4 .leaf (.cut .t 60 (.cut .a 6 .leaf (.cut
    .s 49 (.skipS 7) (.skipS 2))) (.cut .a 6 .leaf (.cut .s 49 (.skipS 7) (.skipS 2))))))))) (.cut .a 5 .leaf (.cut
    .s 46 (.cut .t 70 (.cut .s 44 (.skipS 2) (.cut .b 4 .leaf (.cut .a 6 .leaf (.cut .t 66 (.cut .s 45 (.skipS 3)
    (.skipS 2)) (.cut .s 45 (.skipS 3) (.skipS 2)))))) (.cut .s 44 (.skipS 2) .leaf)) (.cut .t 70 (.cut .s 48 (.cut
    .b 4 .leaf (.cut .a 6 .leaf (.cut .t 66 (.cut .s 47 (.cut .t 64 (.skipT 2) .leaf) (.skipS 2)) .leaf))) .leaf)
    .leaf))))))) (.cut .t 52 (.cut .b 3 .leaf (.cut .t 44 .order (.cut .s 61 (.cut .a 5 .leaf (.cut .s 55 (.cut .t
    48 .order (.cut .s 52 (.cut .t 50 .order (.cut .b 4 (.cut .a 6 .leaf (.cut .t 51 .order (.skipT 2))) (.cut .a 6
    (.cut .t 51 .order (.skipT 2)) (.cut .t 51 .order (.skipT 2))))) .order)) .order)) .order))) (.cut .b 3 .leaf
    (.cut .s 61 (.cut .t 63 (.cut .a 5 .leaf (.cut .s 55 (.cut .t 57 (.cut .s 52 (.cut .t 54 (.cut .b 4 .leaf (.cut
    .a 6 .leaf (.cut .s 51 (.skipS 3) (.skipS 2)))) (.cut .b 4 .leaf (.cut .a 6 .leaf (.cut .t 55 (.skipT 5) (.cut
    .s 51 (.skipS 3) (.skipS 2)))))) (.cut .t 54 (.cut .b 4 .leaf (.cut .a 6 .leaf (.cut .s 53 (.cut .t 53 .order
    (.skipT 2)) .order))) (.cut .b 4 .leaf (.cut .a 6 .leaf (.cut .s 53 (.cut .t 55 (.skipT 5) .leaf) .leaf)))))
    (.cut .s 52 (.cut .b 4 .leaf (.cut .t 60 (.cut .a 6 .leaf (.cut .t 58 (.skipT 2) .leaf)) .leaf)) .leaf)) .leaf))
    .leaf) .leaf))))) (.cut .a 4 .leaf (.cut .s 50 (.cut .t 158 (.cut .b 3 .leaf (.cut .s 43 (.cut .t 105 (.cut .a 5
    .leaf (.cut .s 40 (.cut .t 90 (.cut .s 38 (.skipS 2) (.cut .b 4 .leaf (.cut .s 39 (.skipS 3) (.skipS 2)))) (.cut
    .s 38 (.skipS 2) .leaf)) (.cut .t 90 (.cut .s 41 (.cut .b 4 .leaf (.cut .a 6 .leaf (.cut .t 84 (.cut .t 81 (.cut
    .c 2 .leaf (.cut .t 79 (.cut .a 7 .leaf (.cut .d 2 .leaf (.cut .b 5 .leaf (.cut .a 8 (.cut .e 2 .leaf (.cut .b 6
    (.cut .c 3 .leaf (.cut .d 3 .leaf .leaf)) .leaf)) (.cut .e 2 (.cut .b 6 (.cut .a 9 .leaf (.cut .a 10 (.cut .c 3
    (.cut .d 3 .leaf .leaf) .leaf) .leaf)) .leaf) .leaf))))) (.cut .a 7 .leaf (.cut .d 2 .leaf (.cut .t 80 (.skipT
    2) (.skipT 3)))))) .leaf) .leaf))) .leaf) .leaf))) .leaf) .leaf)) .leaf) .leaf))) (.cut .t 78 (.cut .a 4 .leaf
    (.cut .t 52 .order .leaf)) .leaf))))) (initial 37) = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem accepted_5_41 : check 5 41
  (.cut .a 2 .leaf (.cut .a 3 .leaf (.cut .b 2 .leaf (.cut .s 84 (.cut .t 86 (.cut .a 4 .leaf (.cut .s 56 (.cut .t
    57 (.cut .b 3 .leaf (.cut .s 48 (.cut .t 49 (.cut .a 5 (.cut .s 44 (.cut .t 45 (.cut .s 42 (.skipS 2) (.cut .t
    43 .order (.cut .b 4 .leaf (.cut .s 43 (.cut .t 44 (.skipT 2) (.skipT 3)) (.skipS 2))))) (.cut .t 47 (.cut .s 42
    (.skipS 2) (.cut .b 4 .leaf (.cut .s 43 (.cut .t 46 (.skipT 2) .leaf) (.skipS 2)))) .leaf)) (.cut .t 45 .order
    .leaf)) (.cut .s 44 (.cut .t 45 (.cut .s 42 (.skipS 2) (.cut .t 43 .order (.cut .b 4 (.cut .a 6 (.cut .s 43
    .leaf (.skipS 2)) .leaf) .leaf))) (.cut .t 47 (.cut .s 42 (.skipS 2) (.cut .b 4 (.cut .a 6 (.cut .s 43 (.cut .t
    46 (.skipT 2) (.cut .c 2 (.cut .d 2 (.cut .e 2 .leaf .leaf) .leaf) .leaf)) (.skipS 2)) (.cut .s 43 .leaf (.skipS
    2))) (.cut .a 6 (.cut .s 43 .leaf (.skipS 2)) .leaf))) (.cut .s 42 (.skipS 2) (.cut .b 4 (.cut .a 6 (.cut .s 43
    (.cut .t 48 (.skipT 2) (.skipT 7)) (.skipS 2)) (.cut .s 43 (.cut .t 48 (.skipT 2) (.skipT 7)) (.skipS 2))) (.cut
    .a 6 (.cut .s 43 .leaf (.skipS 2)) .leaf))))) (.cut .t 45 .order (.cut .s 46 (.cut .t 47 (.cut .b 4 (.cut .a 6
    (.cut .s 45 (.skipS 3) (.skipS 2)) (.cut .s 45 (.skipS 3) (.skipS 2))) (.cut .a 6 (.cut .s 45 (.skipS 3) (.skipS
    2)) .leaf)) (.cut .b 4 (.cut .a 6 .leaf (.cut .s 45 (.skipS 3) (.skipS 2))) (.cut .a 6 (.cut .s 45 (.skipS 3)
    (.skipS 2)) (.cut .s 45 (.skipS 3) (.skipS 2))))) (.cut .t 47 .order (.cut .b 4 (.cut .a 6 .leaf (.cut .s 47
    (.cut .t 48 (.skipT 2) (.skipT 7)) (.skipS 2))) (.cut .a 6 (.cut .s 47 (.cut .t 48 (.skipT 2) (.skipT 7))
    (.skipS 2)) (.cut .s 47 (.cut .t 48 (.skipT 2) (.skipT 7)) (.skipS 2))))))))) (.cut .a 5 .leaf (.cut .s 44 (.cut
    .t 53 (.cut .s 42 (.skipS 2) (.cut .b 4 (.cut .t 51 (.cut .a 6 (.cut .s 43 (.cut .t 50 (.skipT 2) (.skipT 3))
    (.skipS 2)) (.cut .s 43 (.cut .t 50 (.skipT 2) (.skipT 3)) (.skipS 2))) (.cut .a 6 .leaf (.cut .s 43 (.cut .t 52
    (.skipT 2) (.cut .a 7 (.cut .c 2 .leaf (.cut .d 2 .leaf (.cut .e 2 .leaf .leaf))) (.cut .c 2 (.cut .d 2 .leaf
    (.cut .e 2 .leaf (.cut .a 8 (.cut .d 3 .leaf (.cut .e 3 .leaf .leaf)) .leaf))) (.cut .d 2 (.cut .e 2 .leaf
    .leaf) .leaf)))) (.skipS 2)))) (.cut .t 51 (.cut .a 6 (.cut .s 43 (.cut .t 50 (.skipT 2) (.skipT 3)) (.skipS 2))
    (.cut .s 43 .leaf (.skipS 2))) (.cut .a 6 (.cut .s 43 (.cut .t 52 (.skipT 2) (.cut .c 2 (.cut .d 2 .leaf (.cut
    .b 5 .leaf (.cut .e 2 .leaf .leaf))) (.cut .d 2 (.cut .b 5 .leaf (.cut .e 2 .leaf .leaf)) .leaf))) (.skipS 2))
    (.cut .s 43 (.cut .t 52 (.skipT 2) .leaf) (.skipS 2)))))) (.cut .s 42 (.skipS 2) (.cut .b 4 (.cut .a 6 .leaf
    (.cut .t 55 (.cut .s 43 (.cut .t 54 (.skipT 2) (.skipT 5)) (.skipS 2)) .leaf)) (.cut .a 6 (.cut .t 55 (.cut .s
    43 (.cut .t 54 (.skipT 2) (.skipT 5)) (.skipS 2)) .leaf) (.cut .t 55 (.cut .s 43 (.cut .t 54 (.skipT 2) (.skipT
    5)) (.skipS 2)) (.cut .s 43 (.cut .t 56 (.skipT 2) (.skipT 3)) (.skipS 2))))))) (.cut .t 53 (.cut .s 46 (.cut .b
    4 (.cut .t 51 (.cut .a 6 .leaf (.cut .s 45 (.skipS 3) (.skipS 2))) (.cut .a 6 .leaf (.cut .s 45 (.skipS 3)
    (.skipS 2)))) (.cut .t 51 (.cut .a 6 (.cut .s 45 (.skipS 3) (.skipS 2)) (.cut .s 45 (.skipS 3) (.skipS 2)))
    (.cut .a 6 (.cut .s 45 (.skipS 3) (.skipS 2)) (.cut .s 45 (.skipS 3) (.skipS 2))))) (.cut .b 4 .leaf (.cut .t 51
    (.cut .a 6 (.cut .s 47 (.cut .t 50 (.skipT 2) (.skipT 3)) (.skipS 2)) (.cut .s 47 (.cut .t 50 (.skipT 2) (.skipT
    3)) (.skipS 2))) (.cut .a 6 .leaf (.cut .s 47 (.cut .t 52 (.skipT 2) (.cut .a 7 (.cut .c 2 .leaf (.cut .d 2
    .leaf (.cut .b 5 .leaf (.cut .e 2 .leaf (.cut .b 6 (.cut .c 3 (.cut .d 3 .leaf .leaf) .leaf) .leaf))))) (.cut .c
    2 (.cut .d 2 .leaf (.cut .b 5 .leaf (.cut .e 2 .leaf (.cut .a 8 .leaf (.cut .b 6 (.cut .a 9 .leaf (.cut .a 10
    .leaf (.cut .d 3 (.cut .a 11 (.cut .e 3 .leaf .leaf) .leaf) .leaf))) (.cut .a 9 (.cut .b 7 (.cut .d 3 (.cut .e 3
    .leaf .leaf) .leaf) .leaf) .leaf)))))) (.cut .d 2 (.cut .b 5 .leaf (.cut .e 2 .leaf (.cut .a 8 (.cut .b 6 .leaf
    .leaf) .leaf))) (.cut .b 5 (.cut .e 2 .leaf .leaf) .leaf))))) (.skipS 2)))))) (.cut .s 46 (.cut .b 4 .leaf (.cut
    .a 6 .leaf (.cut .t 55 (.cut .s 45 (.skipS 3) (.skipS 2)) (.cut .s 45 (.skipS 3) (.skipS 2))))) (.cut .b 4 .leaf
    (.cut .a 6 .leaf (.cut .t 55 (.cut .s 47 (.cut .t 54 (.skipT 2) (.skipT 5)) (.skipS 2)) .leaf)))))))) (.cut .t
    49 .order (.cut .a 5 .leaf (.cut .s 52 (.cut .t 53 (.cut .s 50 (.cut .b 4 .leaf (.cut .t 51 (.cut .a 6 .leaf
    (.cut .s 49 (.skipS 7) (.skipS 2))) (.cut .a 6 .leaf (.cut .s 49 (.skipS 7) (.skipS 2))))) (.cut .b 4 .leaf
    (.cut .t 51 .order .leaf))) .leaf) .leaf))))) (.cut .b 3 .leaf (.cut .s 48 (.cut .t 69 (.cut .a 5 .leaf (.cut .s
    44 (.cut .t 63 (.cut .s 42 (.skipS 2) (.cut .b 4 .leaf (.cut .t 60 (.cut .a 6 .leaf (.cut .s 43 (.cut .t 58
    (.skipT 2) (.cut .t 59 (.cut .a 7 (.cut .c 2 .leaf (.cut .d 2 .leaf (.cut .b 5 .leaf (.cut .e 2 .leaf .leaf))))
    (.cut .c 2 (.cut .d 2 .leaf (.cut .b 5 .leaf (.cut .e 2 .leaf (.cut .a 8 .leaf .leaf)))) (.cut .d 2 (.cut .b 5
    .leaf (.cut .e 2 .leaf (.cut .a 8 (.cut .b 6 .leaf (.cut .b 7 (.cut .c 3 .leaf .leaf) (.cut .c 3 (.cut .e 3
    (.cut .b 8 .leaf .leaf) .leaf) .leaf))) .leaf))) (.cut .b 5 (.cut .e 2 (.cut .a 8 .leaf .leaf) .leaf) .leaf))))
    (.skipT 2))) (.skipS 2))) (.cut .a 6 .leaf (.cut .s 43 (.cut .t 61 (.cut .a 7 .leaf (.cut .c 2 .leaf (.cut .d 2
    .leaf (.cut .b 5 .leaf (.cut .e 2 .leaf (.cut .a 8 (.cut .b 6 .leaf (.cut .b 7 .leaf (.cut .c 3 .leaf (.cut .d 3
    .leaf .leaf)))) .leaf)))))) .leaf) (.skipS 2)))))) (.cut .s 42 (.skipS 2) .leaf)) (.cut .t 63 (.cut .s 46 (.cut
    .b 4 .leaf (.cut .t 60 (.cut .a 6 .leaf (.cut .s 45 (.skipS 3) (.skipS 2))) .leaf)) .leaf) .leaf))) .leaf)
    .leaf))) (.cut .t 57 .order .leaf))) .leaf) .leaf)))) (initial 41) = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem accepted_5_43 : check 5 43
  (.cut .a 2 .leaf (.cut .a 3 .leaf (.cut .b 2 .leaf (.cut .s 88 (.cut .t 90 (.cut .a 4 .leaf (.cut .s 58 (.cut .t
    60 (.cut .b 3 .leaf (.cut .t 51 (.cut .s 50 (.cut .a 5 .leaf (.cut .s 46 (.cut .t 47 (.cut .s 44 (.skipS 2)
    (.cut .b 4 (.cut .t 45 .order (.cut .a 6 .leaf (.cut .s 45 (.skipS 3) (.skipS 2)))) (.cut .t 45 .order (.cut .a
    6 (.cut .s 45 (.skipS 3) (.skipS 2)) (.cut .s 45 (.skipS 3) (.skipS 2)))))) (.cut .t 49 (.cut .s 44 (.skipS 2)
    (.cut .b 4 (.cut .a 6 .leaf (.cut .s 45 (.skipS 3) (.skipS 2))) (.cut .a 6 (.cut .s 45 (.skipS 3) (.skipS 2))
    (.cut .s 45 (.skipS 3) (.skipS 2))))) (.cut .s 44 (.skipS 2) (.cut .b 4 .leaf (.cut .a 6 .leaf (.cut .s 45
    (.skipS 3) (.skipS 2))))))) (.cut .t 47 .order (.cut .s 48 (.cut .t 49 (.cut .b 4 .leaf (.cut .a 6 .leaf (.cut
    .s 47 (.cut .t 48 (.skipT 2) (.skipT 7)) (.skipS 2)))) (.cut .b 4 .leaf (.cut .a 6 .leaf (.cut .s 47 (.cut .t 50
    (.skipT 2) (.skipT 3)) (.skipS 2))))) (.cut .t 49 .order .leaf))))) .order) (.cut .s 50 (.cut .a 5 .leaf (.cut
    .s 46 (.cut .t 55 (.cut .s 44 (.skipS 2) (.cut .b 4 .leaf (.cut .a 6 .leaf (.cut .t 53 (.cut .s 45 (.skipS 3)
    (.skipS 2)) (.cut .s 45 (.skipS 3) (.skipS 2)))))) (.cut .s 44 (.skipS 2) .leaf)) .leaf)) .leaf))) .leaf)
    .leaf)) .leaf) .leaf)))) (initial 43) = true := by decide +kernel

end FivePrimeRatios

open FivePrimeRatios

set_option maxHeartbeats 1500000 in
theorem OMA.solution : OMA.R_OeisA63880_unique_primitive_108_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro q r s t a b c d f h hr hs ht hqr hrs hst ha hb hc hd hf
  have hcases : (q = 11 ∧ r = 13) ∨ (q = 7 ∧ r = 17) ∨ (q = 7 ∧ r = 19) ∨ (q = 5 ∧ r = 37) ∨ (q = 5 ∧ r = 41) ∨ (q = 5 ∧ r = 43) := by
    rcases h with ⟨rfl,h⟩ | ⟨rfl,hlo,h⟩ | ⟨rfl,hlo,h⟩
    all_goals interval_cases r <;> first | decide | norm_num at hr
  change value 3 a * value q b * value r c * value s d * value t f ≠ 2
  rcases hcases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact apply_tree (by decide) hr hs ht hrs hst ha hb hc hd hf accepted_11_13
  · exact apply_tree (by decide) hr hs ht hrs hst ha hb hc hd hf accepted_7_17
  · exact apply_tree (by decide) hr hs ht hrs hst ha hb hc hd hf accepted_7_19
  · exact apply_tree (by decide) hr hs ht hrs hst ha hb hc hd hf accepted_5_37
  · exact apply_tree (by decide) hr hs ht hrs hst ha hb hc hd hf accepted_5_41
  · exact apply_tree (by decide) hr hs ht hrs hst ha hb hc hd hf accepted_5_43

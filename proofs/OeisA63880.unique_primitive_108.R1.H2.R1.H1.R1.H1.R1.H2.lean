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

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8000 in
private theorem accepted_7_11 : check 7 11
  (.cut .a 2 .leaf (.cut .s 24 (.cut .t 26 (.cut .a 3 (.cut .s 16 (.cut .t 17 (.cut .s 13 .leaf (.cut .t 14 .order
    (.cut .b 2 (.cut .s 14 (.skipS 2) (.cut .t 15 .order (.cut .s 15 (.skipS 3) (.skipS 2)))) .leaf))) (.cut .s 13
    (.cut .b 2 (.cut .t 21 (.cut .s 12 (.skipS 2) (.cut .t 19 .leaf (.cut .c 2 (.cut .t 20 (.skipT 2) (.skipT 3))
    .leaf))) (.cut .s 12 (.skipS 2) (.cut .t 23 (.cut .c 2 (.cut .d 2 (.cut .t 22 (.skipT 2) .leaf) .leaf) .leaf)
    (.cut .c 2 (.cut .d 2 .leaf (.cut .t 24 (.skipT 2) (.cut .t 25 (.skipT 5) (.skipT 2)))) (.cut .d 2 (.cut .t 24
    (.skipT 2) (.cut .t 25 (.skipT 5) (.skipT 2))) .leaf))))) .leaf) (.cut .b 2 (.cut .t 21 (.cut .s 14 (.skipS 2)
    (.cut .t 19 (.cut .s 15 (.skipS 3) (.skipS 2)) (.cut .s 15 (.skipS 3) (.skipS 2)))) (.cut .s 14 (.skipS 2) (.cut
    .s 15 (.skipS 3) (.skipS 2)))) (.cut .t 21 .leaf (.cut .s 14 (.skipS 2) (.cut .s 15 (.skipS 3) (.skipS 2)))))))
    (.cut .t 17 .order (.cut .b 2 (.cut .s 19 (.cut .t 21 (.cut .t 19 (.cut .s 17 (.cut .c 2 .leaf (.cut .t 18
    (.skipT 2) (.cut .d 2 (.cut .e 2 .leaf (.cut .c 3 (.cut .e 3 .leaf .leaf) .leaf)) .leaf))) (.cut .c 2 .leaf
    (.cut .t 18 .order (.cut .s 18 (.skipS 2) .order)))) (.cut .s 17 (.cut .c 2 .leaf (.cut .t 20 (.skipT 2) (.skipT
    3))) .leaf)) .leaf) .leaf) (.cut .s 19 (.cut .t 21 (.cut .t 19 (.cut .s 17 .leaf (.cut .c 2 (.cut .t 18 .order
    .leaf) .leaf)) (.cut .s 17 .leaf (.cut .c 2 (.cut .s 18 (.skipS 2) (.cut .t 20 (.skipT 2) (.skipT 3))) .leaf)))
    (.cut .s 17 (.cut .t 23 (.cut .c 2 (.cut .t 22 (.skipT 2) .leaf) .leaf) (.cut .c 2 (.cut .t 24 (.skipT 2) (.cut
    .t 25 (.skipT 5) (.skipT 2))) .leaf)) (.cut .t 23 (.cut .c 2 (.cut .s 18 (.skipS 2) (.cut .t 22 (.skipT 2) (.cut
    .b 3 .leaf (.cut .d 2 .leaf (.cut .e 2 (.cut .b 4 (.cut .d 3 .leaf .leaf) .leaf) .leaf))))) (.cut .s 18 (.skipS
    2) .leaf)) (.cut .c 2 (.cut .s 18 (.skipS 2) (.cut .t 24 (.skipT 2) .leaf)) (.cut .s 18 (.skipS 2) (.cut .t 24
    (.skipT 2) (.cut .t 25 (.skipT 5) (.skipT 2)))))))) (.cut .t 21 (.cut .t 19 .order (.cut .s 21 (.cut .c 2 (.cut
    .t 20 .order (.skipT 3)) (.cut .t 20 .order (.skipT 3))) .order)) (.cut .s 21 (.cut .t 23 (.cut .c 2 (.cut .s 20
    (.skipS 2) (.skipS 3)) (.cut .s 20 (.skipS 2) (.skipS 3))) (.cut .c 2 .leaf (.cut .s 20 (.skipS 2) (.skipS 3))))
    (.cut .t 23 (.cut .c 2 .leaf (.cut .s 22 (.skipS 2) .order)) (.cut .c 2 .leaf (.cut .s 22 (.skipS 2) (.cut .t 24
    (.skipT 2) .leaf)))))))))) (.cut .s 16 .leaf (.cut .t 17 .order (.cut .b 2 (.cut .s 19 (.cut .t 21 .leaf (.cut
    .a 4 (.cut .s 17 .leaf (.cut .t 23 .leaf (.cut .c 2 (.cut .s 18 (.skipS 2) .leaf) .leaf))) .leaf)) (.cut .t 21
    (.cut .a 4 (.cut .t 19 .order (.cut .s 21 .leaf .order)) .leaf) (.cut .a 4 (.cut .s 21 (.cut .t 23 (.cut .c 2
    (.cut .s 20 (.skipS 2) (.skipS 3)) .leaf) (.cut .c 2 (.cut .s 20 (.skipS 2) (.skipS 3)) .leaf)) (.cut .t 23
    (.cut .c 2 (.cut .s 22 (.skipS 2) .order) .leaf) (.cut .c 2 (.cut .s 22 (.skipS 2) (.cut .t 24 (.skipT 2)
    .leaf)) (.cut .s 22 (.skipS 2) (.cut .t 24 (.skipT 2) (.cut .s 23 .leaf (.skipS 2))))))) (.cut .s 21 .leaf (.cut
    .t 23 .leaf (.cut .c 2 (.cut .s 22 (.skipS 2) (.cut .t 24 (.skipT 2) (.cut .a 5 (.cut .s 23 .leaf (.skipS 2))
    .leaf))) .leaf)))))) .leaf)))) (.cut .a 3 (.cut .s 16 (.cut .t 54 (.cut .s 13 (.cut .b 2 (.cut .t 36 (.cut .s 12
    (.skipS 2) (.cut .t 30 (.cut .c 2 .leaf (.cut .d 2 (.cut .t 28 (.cut .t 27 (.skipT 3) (.skipT 2)) .leaf) .leaf))
    (.cut .c 2 .leaf (.cut .d 2 .leaf (.cut .t 33 (.cut .t 31 .leaf (.cut .t 32 (.skipT 2) (.skipT 3))) .leaf)))))
    (.cut .s 12 (.skipS 2) .leaf)) (.cut .t 36 (.cut .s 12 (.skipS 2) .leaf) (.cut .s 12 (.skipS 2) (.cut .t 43
    (.cut .c 2 (.cut .d 2 (.cut .t 39 (.cut .b 3 (.cut .t 37 .leaf (.cut .t 38 (.skipT 2) (.skipT 3))) .leaf) (.cut
    .b 3 .leaf (.cut .t 41 .leaf (.cut .t 42 (.skipT 2) .leaf)))) .leaf) .leaf) (.cut .c 2 (.cut .d 2 (.cut .t 48
    (.cut .b 3 .leaf (.cut .t 45 (.cut .t 44 (.skipT 2) (.skipT 3)) .leaf)) .leaf) (.cut .t 48 .leaf (.cut .b 3
    (.cut .t 51 (.cut .t 49 (.skipT 7) (.cut .t 50 (.skipT 2) (.skipT 3))) (.cut .t 52 (.skipT 2) .leaf)) .leaf)))
    .leaf))))) (.cut .b 2 (.cut .t 36 (.cut .s 14 (.skipS 2) .leaf) .leaf) (.cut .t 36 (.cut .s 14 (.skipS 2) (.cut
    .s 15 (.skipS 3) (.skipS 2))) (.cut .s 14 (.skipS 2) (.cut .s 15 (.skipS 3) (.skipS 2)))))) (.cut .s 13 (.cut .b
    2 .leaf (.cut .t 110 (.cut .s 12 (.skipS 2) (.cut .t 73 (.cut .c 2 (.cut .d 2 .leaf (.cut .t 62 (.cut .b 3 .leaf
    (.cut .t 58 (.cut .t 56 .leaf (.cut .t 57 (.skipT 3) (.skipT 2))) (.cut .t 60 (.cut .t 59 (.cut .d 3 (.cut .b 4
    (.cut .e 2 .leaf .leaf) .leaf) .leaf) (.skipT 2)) (.cut .t 61 (.cut .d 3 (.cut .b 4 .leaf (.cut .e 2 .leaf
    .leaf)) (.cut .b 4 (.cut .e 2 .leaf .leaf) .leaf)) (.skipT 2))))) (.cut .b 3 .leaf (.cut .t 67 (.cut .t 64 (.cut
    .t 63 (.skipT 3) (.skipT 2)) .leaf) .leaf)))) (.cut .d 2 (.cut .t 62 (.cut .b 3 (.cut .t 58 (.cut .t 56 (.cut .t
    55 (.skipT 5) (.skipT 2)) (.cut .t 57 (.skipT 3) (.skipT 2))) (.cut .t 60 (.cut .t 59 (.cut .c 3 .leaf .leaf)
    (.skipT 2)) .leaf)) .leaf) (.cut .b 3 .leaf (.cut .t 67 (.cut .t 64 .leaf (.cut .t 65 (.skipT 5) (.cut .c 3
    (.cut .t 66 (.skipT 2) .leaf) .leaf))) (.cut .t 70 (.cut .t 68 (.skipT 2) (.cut .c 3 (.cut .t 69 (.skipT 3)
    (.skipT 2)) .leaf)) (.cut .c 3 (.cut .t 71 (.cut .b 4 .leaf (.cut .e 2 .leaf (.cut .b 5 .leaf .leaf))) .leaf)
    (.cut .t 71 .leaf (.cut .t 72 (.skipT 2) (.cut .b 4 .leaf .leaf)))))))) .leaf)) (.cut .c 2 .leaf (.cut .d 2
    (.cut .t 88 (.cut .b 3 .leaf (.cut .t 80 (.cut .t 76 (.cut .c 3 .leaf (.cut .t 74 (.skipT 2) (.cut .t 75 (.skipT
    3) (.skipT 2)))) .leaf) .leaf)) .leaf) (.cut .t 88 (.cut .b 3 (.cut .t 80 .leaf (.cut .t 84 .leaf (.cut .c 3
    (.cut .t 86 (.cut .d 3 (.cut .t 85 (.skipT 5) (.skipT 2)) .leaf) (.cut .d 3 .leaf .leaf)) .leaf))) .leaf) (.cut
    .b 3 (.cut .t 98 (.cut .t 93 (.cut .c 3 (.cut .t 90 (.cut .d 3 .leaf (.cut .t 89 .leaf (.skipT 2))) .leaf) (.cut
    .t 90 .leaf (.cut .d 3 (.cut .t 91 (.skipT 7) (.cut .t 92 (.skipT 2) (.skipT 3))) .leaf))) (.cut .c 3 .leaf
    (.cut .t 95 (.cut .d 3 .leaf (.cut .t 94 (.skipT 2) (.skipT 5))) (.cut .d 3 .leaf (.cut .t 96 (.skipT 2) (.cut
    .t 97 (.cut .e 2 .leaf (.cut .c 4 .leaf .leaf)) (.skipT 2))))))) .leaf) .leaf)))))) (.cut .s 12 (.skipS 2) (.cut
    .t 222 (.cut .c 2 .leaf (.cut .d 2 .leaf (.cut .t 148 (.cut .b 3 .leaf (.cut .t 126 (.cut .t 118 (.cut .c 3
    (.cut .t 114 (.cut .d 3 (.cut .b 4 (.cut .t 112 .leaf (.cut .t 113 .leaf (.skipT 2))) .leaf) .leaf) (.cut .d 3
    (.cut .b 4 .leaf .leaf) .leaf)) .leaf) (.cut .c 3 (.cut .t 122 (.cut .d 3 (.cut .b 4 .leaf (.cut .t 120 (.cut .t
    119 (.skipT 7) (.skipT 2)) (.cut .t 121 (.skipT 11) (.skipT 2)))) (.cut .b 4 (.cut .t 120 (.cut .t 119 (.skipT
    7) (.skipT 2)) (.cut .t 121 (.skipT 11) (.skipT 2))) .leaf)) (.cut .d 3 .leaf (.cut .b 4 .leaf (.cut .t 124
    .leaf (.cut .t 125 (.skipT 5) (.skipT 2)))))) (.cut .t 122 .leaf (.cut .d 3 (.cut .b 4 (.cut .t 124 (.cut .t 123
    (.skipT 3) (.skipT 2)) (.cut .t 125 (.skipT 5) (.skipT 2))) .leaf) .leaf)))) (.cut .t 136 (.cut .c 3 (.cut .t
    131 (.cut .d 3 .leaf (.cut .b 4 .leaf (.cut .t 128 (.cut .t 127 (.cut .b 5 (.cut .e 2 .leaf .leaf) .leaf)
    (.skipT 2)) .leaf))) .leaf) (.cut .t 131 (.cut .d 3 (.cut .b 4 .leaf (.cut .t 128 .leaf (.cut .t 129 (.skipT 3)
    (.cut .t 130 (.skipT 2) .leaf)))) (.cut .b 4 (.cut .t 128 .leaf (.cut .t 129 (.skipT 3) (.cut .t 130 (.skipT 2)
    .leaf))) .leaf)) (.cut .d 3 (.cut .b 4 .leaf (.cut .t 133 (.cut .t 132 (.skipT 2) (.skipT 7)) (.cut .t 134
    (.skipT 2) .leaf))) (.cut .b 4 (.cut .t 133 (.cut .t 132 (.skipT 2) (.skipT 7)) (.cut .t 134 (.skipT 2) .leaf))
    .leaf)))) (.cut .c 3 .leaf (.cut .t 142 (.cut .d 3 .leaf (.cut .b 4 .leaf (.cut .t 139 (.cut .t 137 .leaf (.cut
    .t 138 (.skipT 2) .leaf)) (.cut .t 140 (.skipT 2) (.cut .t 141 (.skipT 3) (.skipT 2)))))) (.cut .d 3 .leaf (.cut
    .b 4 .leaf (.cut .t 145 (.cut .t 143 (.skipT 11) (.cut .t 144 (.skipT 2) (.skipT 5))) .leaf)))))))) .leaf)))
    .leaf)))) (.cut .b 2 .leaf (.cut .t 110 (.cut .s 14 (.skipS 2) (.cut .s 15 (.skipS 3) (.skipS 2))) .leaf))))
    (.cut .t 54 (.cut .b 2 .leaf (.cut .s 19 (.cut .t 36 (.cut .s 17 (.cut .t 30 (.cut .c 2 (.cut .t 28 (.cut .t 27
    (.skipT 3) (.skipT 2)) .leaf) (.cut .t 28 (.cut .t 27 (.skipT 3) (.skipT 2)) (.cut .d 2 (.cut .t 29 (.cut .b 3
    (.cut .e 2 (.cut .c 3 .leaf .leaf) .leaf) .leaf) (.skipT 2)) .leaf))) (.cut .c 2 .leaf (.cut .t 33 (.cut .t 31
    (.cut .d 2 (.cut .b 3 .leaf .leaf) .leaf) (.cut .d 2 (.cut .b 3 .leaf (.cut .t 32 (.skipT 2) (.skipT 3))) (.cut
    .b 3 (.cut .t 32 (.skipT 2) (.skipT 3)) .leaf))) (.cut .d 2 .leaf (.cut .b 3 (.cut .t 34 (.skipT 2) .leaf) (.cut
    .t 34 (.skipT 2) (.cut .t 35 (.skipT 5) (.skipT 2)))))))) (.cut .t 30 (.cut .c 2 .leaf (.cut .s 18 (.skipS 2)
    (.cut .t 28 (.cut .t 27 (.skipT 3) (.skipT 2)) (.cut .t 29 (.cut .b 3 .leaf (.cut .d 2 .leaf (.cut .e 2 (.cut .c
    3 (.cut .b 4 .leaf (.cut .d 3 .leaf .leaf)) .leaf) .leaf))) (.skipT 2))))) (.cut .c 2 .leaf (.cut .s 18 (.skipS
    2) .leaf)))) (.cut .s 17 (.cut .t 43 (.cut .c 2 .leaf (.cut .t 39 (.cut .d 2 .leaf (.cut .b 3 .leaf (.cut .t 37
    (.cut .c 3 (.cut .e 2 .leaf (.cut .b 4 .leaf (.cut .d 3 .leaf .leaf))) (.cut .e 2 (.cut .b 4 .leaf (.cut .d 3
    (.cut .c 4 .leaf (.cut .b 5 .leaf .leaf)) .leaf)) .leaf)) (.cut .t 38 (.skipT 2) (.skipT 3))))) .leaf)) .leaf)
    .leaf)) (.cut .t 36 (.cut .s 21 (.cut .t 30 (.cut .c 2 .leaf (.cut .s 20 (.skipS 2) (.skipS 3))) .leaf) .leaf)
    .leaf))) .leaf)) (.cut .s 16 (.cut .t 54 (.cut .s 13 .leaf (.cut .b 2 (.cut .t 36 (.cut .s 14 (.skipS 2) (.cut
    .a 4 (.cut .s 15 (.skipS 3) (.skipS 2)) .leaf)) (.cut .s 14 (.skipS 2) (.cut .a 4 (.cut .s 15 (.skipS 3) (.skipS
    2)) (.cut .s 15 (.skipS 3) (.skipS 2))))) .leaf)) (.cut .s 13 (.cut .b 2 (.cut .t 110 (.cut .s 12 (.skipS 2)
    (.cut .a 4 (.cut .t 73 .leaf (.cut .c 2 (.cut .d 2 (.cut .t 88 (.cut .t 80 (.cut .t 76 (.cut .t 74 (.skipT 2)
    (.cut .t 75 (.skipT 3) (.skipT 2))) (.cut .t 78 (.cut .t 77 (.skipT 7) (.skipT 2)) .leaf)) .leaf) .leaf) .leaf)
    .leaf)) .leaf)) (.cut .s 12 (.skipS 2) (.cut .a 4 (.cut .t 222 (.cut .c 2 (.cut .d 2 .leaf (.cut .t 148 (.cut .t
    126 .leaf (.cut .t 136 .leaf (.cut .t 142 (.cut .d 3 (.cut .t 139 (.cut .t 137 .leaf (.cut .t 138 (.skipT 2)
    .leaf)) (.cut .t 140 (.skipT 2) .leaf)) .leaf) (.cut .d 3 .leaf (.cut .t 145 .leaf (.cut .t 146 (.skipT 2) (.cut
    .t 147 (.skipT 3) (.skipT 2)))))))) (.cut .t 178 (.cut .t 162 (.cut .t 155 (.cut .d 3 .leaf (.cut .t 151 (.cut
    .t 149 (.cut .e 2 (.cut .d 4 .leaf .leaf) .leaf) (.cut .t 150 (.skipT 2) .leaf)) .leaf)) .leaf) .leaf) .leaf)))
    (.cut .d 2 (.cut .t 148 .leaf (.cut .t 178 .leaf (.cut .t 198 .leaf (.cut .c 3 (.cut .t 209 (.cut .t 203 .leaf
    (.cut .t 206 (.cut .t 204 (.skipT 2) (.cut .t 205 (.skipT 5) (.skipT 2))) .leaf)) .leaf) .leaf)))) .leaf)) (.cut
    .c 2 .leaf (.cut .d 2 (.cut .t 446 (.cut .t 297 (.cut .t 254 (.cut .c 3 .leaf (.cut .t 237 .leaf (.cut .t 245
    (.cut .t 241 (.cut .t 239 .leaf (.cut .c 4 (.cut .t 240 (.skipT 2) .leaf) .leaf)) (.cut .t 243 (.cut .c 4 (.cut
    .t 242 (.skipT 2) (.skipT 3)) .leaf) (.cut .c 4 .leaf .leaf))) (.cut .t 249 (.cut .t 247 (.cut .c 4 .leaf (.cut
    .t 246 (.skipT 2) (.skipT 13))) .leaf) .leaf)))) .leaf) .leaf) .leaf) .leaf))) (.cut .t 222 .leaf (.cut .c 2
    (.cut .d 2 (.cut .a 5 (.cut .t 446 .leaf (.cut .t 894 (.cut .t 596 (.cut .t 510 (.cut .t 476 (.cut .t 461 .leaf
    (.cut .t 468 .leaf (.cut .t 472 (.cut .t 470 .leaf (.cut .t 471 (.skipT 3) (.skipT 2))) .leaf))) .leaf) .leaf)
    .leaf) .leaf)) .leaf) .leaf) .leaf))))) .leaf) (.cut .b 2 (.cut .t 110 (.cut .s 14 (.skipS 2) (.cut .a 4 (.cut
    .s 15 (.skipS 3) (.skipS 2)) (.cut .s 15 (.skipS 3) (.skipS 2)))) (.cut .s 14 (.skipS 2) (.cut .a 4 (.cut .s 15
    (.skipS 3) (.skipS 2)) (.cut .s 15 (.skipS 3) (.skipS 2))))) (.cut .t 110 (.cut .s 14 (.skipS 2) (.cut .a 4
    (.cut .s 15 (.skipS 3) (.skipS 2)) .leaf)) (.cut .s 14 (.skipS 2) (.cut .a 4 (.cut .s 15 (.skipS 3) (.skipS 2))
    .leaf)))))) (.cut .t 54 (.cut .b 2 (.cut .s 19 (.cut .t 36 (.cut .a 4 (.cut .s 17 (.cut .t 30 .leaf (.cut .c 2
    (.cut .t 33 (.cut .t 31 .leaf (.cut .d 2 (.cut .t 32 (.skipT 2) (.skipT 3)) .leaf)) (.cut .d 2 (.cut .t 34
    (.skipT 2) .leaf) .leaf)) .leaf)) (.cut .t 30 (.cut .c 2 (.cut .s 18 (.skipS 2) (.cut .t 28 (.cut .t 27 (.skipT
    3) (.skipT 2)) (.cut .t 29 (.cut .d 2 .leaf .leaf) (.skipT 2)))) .leaf) (.cut .c 2 (.cut .s 18 (.skipS 2) (.cut
    .t 33 (.cut .t 31 (.cut .d 2 .leaf (.cut .e 2 .leaf (.cut .d 3 .leaf .leaf))) .leaf) .leaf)) (.cut .s 18 (.skipS
    2) (.cut .t 33 .leaf (.cut .t 34 (.skipT 2) (.cut .d 2 (.cut .t 35 (.skipT 5) (.skipT 2)) .leaf))))))) (.cut .s
    17 .leaf (.cut .t 30 .leaf (.cut .c 2 (.cut .s 18 (.skipS 2) .leaf) .leaf)))) (.cut .a 4 (.cut .s 17 (.cut .t 43
    (.cut .c 2 (.cut .t 39 (.cut .d 2 .leaf (.cut .t 37 .leaf (.cut .t 38 (.skipT 2) (.skipT 3)))) .leaf) .leaf)
    (.cut .c 2 .leaf (.cut .t 48 (.cut .d 2 (.cut .t 45 (.cut .t 44 (.skipT 2) (.skipT 3)) (.cut .t 46 (.skipT 2)
    (.cut .t 47 (.cut .c 3 .leaf .leaf) (.skipT 2)))) .leaf) (.cut .d 2 .leaf (.cut .t 51 .leaf (.cut .t 52 (.skipT
    2) (.cut .t 53 .leaf (.skipT 2)))))))) (.cut .t 43 (.cut .c 2 .leaf (.cut .s 18 (.skipS 2) (.cut .t 39 (.cut .d
    2 (.cut .t 37 (.cut .c 3 .leaf (.cut .e 2 (.cut .c 4 .leaf .leaf) .leaf)) (.cut .t 38 (.skipT 2) (.skipT 3)))
    .leaf) (.cut .d 2 .leaf (.cut .t 41 (.cut .t 40 (.skipT 2) (.cut .c 3 (.cut .e 2 .leaf .leaf) .leaf)) (.cut .t
    42 (.skipT 2) .leaf)))))) (.cut .c 2 .leaf (.cut .s 18 (.skipS 2) .leaf)))) (.cut .s 17 (.cut .t 43 .leaf (.cut
    .c 2 (.cut .a 5 (.cut .t 48 .leaf (.cut .d 2 (.cut .t 51 .leaf (.cut .t 52 (.skipT 2) (.cut .t 53 (.cut .e 2
    .leaf .leaf) (.skipT 2)))) .leaf)) .leaf) .leaf)) (.cut .t 43 (.cut .c 2 (.cut .s 18 (.skipS 2) (.cut .a 5 (.cut
    .t 39 .leaf (.cut .d 2 (.cut .t 41 (.cut .t 40 (.skipT 2) (.cut .e 2 .leaf .leaf)) .leaf) .leaf)) .leaf)) .leaf)
    (.cut .c 2 (.cut .s 18 (.skipS 2) (.cut .a 5 (.cut .t 48 (.cut .d 2 .leaf (.cut .t 45 (.cut .t 44 (.skipT 2)
    (.skipT 3)) (.cut .t 46 (.skipT 2) .leaf))) .leaf) (.cut .t 48 (.cut .d 2 (.cut .t 45 .leaf (.cut .a 6 (.cut .t
    46 (.skipT 2) (.cut .t 47 .leaf (.skipT 2))) .leaf)) .leaf) (.cut .d 2 (.cut .t 51 (.cut .a 6 .leaf (.cut .t 49
    (.skipT 7) (.cut .t 50 (.skipT 2) (.skipT 3)))) (.cut .a 6 .leaf (.cut .t 52 (.skipT 2) .leaf))) (.cut .t 51
    .leaf (.cut .a 6 (.cut .t 52 (.skipT 2) (.cut .t 53 .leaf (.skipT 2))) .leaf)))))) (.cut .s 18 (.skipS 2)
    .leaf)))))) (.cut .t 36 (.cut .a 4 (.cut .s 21 (.cut .t 30 (.cut .c 2 (.cut .s 20 (.skipS 2) (.skipS 3)) (.cut
    .s 20 (.skipS 2) (.skipS 3))) (.cut .c 2 .leaf (.cut .s 20 (.skipS 2) (.skipS 3)))) (.cut .t 30 (.cut .c 2 .leaf
    (.cut .s 22 (.skipS 2) (.cut .t 28 (.cut .s 23 (.cut .t 27 (.skipT 3) (.skipT 2)) (.skipS 2)) (.cut .s 23 (.cut
    .t 29 (.cut .d 2 .leaf (.cut .e 2 (.cut .c 3 .leaf .leaf) .leaf)) (.skipT 2)) (.skipS 2))))) (.cut .c 2 .leaf
    (.cut .s 22 (.skipS 2) .leaf)))) (.cut .s 21 (.cut .t 30 .leaf (.cut .c 2 (.cut .s 20 (.skipS 2) (.skipS 3))
    .leaf)) (.cut .t 30 (.cut .c 2 (.cut .s 22 (.skipS 2) (.cut .t 28 (.cut .a 5 (.cut .s 23 .leaf (.skipS 2))
    .leaf) (.cut .a 5 (.cut .s 23 (.cut .t 29 .leaf (.skipT 2)) (.skipS 2)) (.cut .s 23 .leaf (.skipS 2))))) .leaf)
    (.cut .c 2 (.cut .s 22 (.skipS 2) (.cut .t 33 (.cut .a 5 (.cut .s 23 (.cut .t 31 (.cut .d 2 .leaf .leaf) (.cut
    .t 32 (.skipT 2) (.skipT 3))) (.skipS 2)) (.cut .s 23 (.cut .t 31 .leaf (.cut .t 32 (.skipT 2) (.skipT 3)))
    (.skipS 2))) (.cut .a 5 .leaf (.cut .s 23 (.cut .t 34 (.skipT 2) (.cut .t 35 (.skipT 5) (.skipT 2))) (.skipS
    2))))) (.cut .s 22 (.skipS 2) (.cut .t 33 .leaf (.cut .a 5 (.cut .s 23 .leaf (.skipS 2)) .leaf))))))) (.cut .a 4
    (.cut .s 21 (.cut .t 43 (.cut .c 2 .leaf (.cut .s 20 (.skipS 2) (.skipS 3))) .leaf) .leaf) (.cut .s 21 (.cut .t
    43 (.cut .c 2 (.cut .s 20 (.skipS 2) (.skipS 3)) (.cut .s 20 (.skipS 2) (.skipS 3))) (.cut .c 2 (.cut .s 20
    (.skipS 2) (.skipS 3)) (.cut .s 20 (.skipS 2) (.skipS 3)))) (.cut .t 43 (.cut .c 2 (.cut .s 22 (.skipS 2) (.cut
    .a 5 .leaf (.cut .s 23 (.cut .t 39 (.cut .t 37 (.cut .d 2 .leaf (.cut .a 6 .leaf .leaf)) (.cut .t 38 (.skipT 2)
    (.skipT 3))) .leaf) (.skipS 2)))) (.cut .s 22 (.skipS 2) (.cut .a 5 (.cut .s 23 (.cut .t 39 (.cut .t 37 .leaf
    (.cut .t 38 (.skipT 2) (.skipT 3))) (.cut .t 41 (.cut .d 2 (.cut .t 40 (.skipT 2) (.cut .c 3 .leaf (.cut .e 2
    .leaf .leaf))) .leaf) (.cut .d 2 .leaf (.cut .t 42 (.skipT 2) (.cut .c 3 (.cut .e 2 .leaf .leaf) .leaf)))))
    (.skipS 2)) (.cut .s 23 .leaf (.skipS 2))))) (.cut .c 2 .leaf (.cut .s 22 (.skipS 2) (.cut .a 5 (.cut .s 23
    (.cut .t 48 (.cut .t 45 (.cut .d 2 .leaf (.cut .t 44 (.skipT 2) (.skipT 3))) .leaf) .leaf) (.skipS 2)) (.cut .s
    23 (.cut .t 48 (.cut .t 45 (.cut .d 2 (.cut .a 6 (.cut .t 44 (.skipT 2) (.skipT 3)) .leaf) .leaf) (.cut .d 2
    (.cut .a 6 (.cut .t 46 (.skipT 2) (.cut .t 47 (.cut .c 3 .leaf .leaf) (.skipT 2))) (.cut .t 46 (.skipT 2) (.cut
    .t 47 .leaf (.skipT 2)))) .leaf)) (.cut .t 51 (.cut .d 2 (.cut .a 6 .leaf (.cut .t 49 (.skipT 7) (.cut .t 50
    (.skipT 2) (.skipT 3)))) (.cut .a 6 (.cut .t 49 (.skipT 7) (.cut .t 50 (.skipT 2) (.skipT 3))) .leaf)) (.cut .d
    2 (.cut .a 6 .leaf (.cut .t 52 (.skipT 2) (.cut .t 53 (.cut .c 3 .leaf (.cut .a 7 .leaf (.cut .e 2 .leaf (.cut
    .a 8 .leaf .leaf)))) (.skipT 2)))) (.cut .a 6 (.cut .t 52 (.skipT 2) (.cut .t 53 (.cut .c 3 .leaf (.cut .e 2
    .leaf .leaf)) (.skipT 2))) (.cut .t 52 (.skipT 2) (.cut .t 53 .leaf (.skipT 2))))))) (.skipS 2)))))))))) (.cut
    .s 19 (.cut .t 36 .leaf (.cut .a 4 (.cut .s 17 .leaf (.cut .t 43 .leaf (.cut .c 2 (.cut .s 18 (.skipS 2) .leaf)
    .leaf))) .leaf)) (.cut .t 36 (.cut .a 4 (.cut .s 21 .leaf (.cut .t 30 .leaf (.cut .c 2 (.cut .s 22 (.skipS 2)
    (.cut .t 33 .leaf (.cut .s 23 .leaf (.skipS 2)))) .leaf))) .leaf) (.cut .a 4 (.cut .s 21 (.cut .t 43 (.cut .c 2
    (.cut .s 20 (.skipS 2) (.skipS 3)) .leaf) (.cut .c 2 (.cut .s 20 (.skipS 2) (.skipS 3)) .leaf)) (.cut .t 43
    (.cut .c 2 (.cut .s 22 (.skipS 2) (.cut .s 23 (.cut .t 39 .leaf (.cut .b 3 (.cut .t 41 (.cut .d 2 (.cut .t 40
    (.skipT 2) (.cut .e 2 .leaf .leaf)) .leaf) (.cut .d 2 .leaf (.cut .t 42 (.skipT 2) .leaf))) .leaf)) (.skipS 2)))
    .leaf) (.cut .c 2 (.cut .s 22 (.skipS 2) (.cut .s 23 (.cut .t 48 (.cut .b 3 (.cut .t 45 (.cut .d 2 .leaf (.cut
    .t 44 (.skipT 2) (.skipT 3))) .leaf) (.cut .t 45 (.cut .d 2 (.cut .t 44 (.skipT 2) (.skipT 3)) .leaf) (.cut .d 2
    (.cut .t 46 (.skipT 2) (.cut .t 47 (.cut .b 4 .leaf (.cut .e 2 .leaf .leaf)) (.skipT 2))) .leaf))) (.cut .b 3
    .leaf (.cut .t 51 (.cut .d 2 .leaf (.cut .t 49 (.skipT 7) (.cut .t 50 (.skipT 2) (.skipT 3)))) (.cut .d 2 .leaf
    (.cut .t 52 (.skipT 2) .leaf))))) (.skipS 2))) (.cut .s 22 (.skipS 2) (.cut .s 23 .leaf (.skipS 2))))))
    .leaf)))) (.cut .b 2 (.cut .s 19 (.cut .t 110 (.cut .a 4 (.cut .s 17 (.cut .t 73 (.cut .c 2 .leaf (.cut .t 62
    (.cut .d 2 .leaf (.cut .t 58 (.cut .t 56 (.cut .t 55 (.skipT 5) (.skipT 2)) (.cut .t 57 (.skipT 3) (.skipT 2)))
    .leaf)) .leaf)) .leaf) .leaf) (.cut .s 17 (.cut .t 73 (.cut .c 2 (.cut .a 5 (.cut .t 62 (.cut .d 2 .leaf .leaf)
    (.cut .d 2 .leaf (.cut .t 67 (.cut .t 64 (.cut .t 63 (.skipT 3) (.skipT 2)) (.cut .t 65 (.skipT 5) (.cut .t 66
    (.skipT 2) .leaf))) .leaf))) (.cut .t 62 .leaf (.cut .d 2 (.cut .t 67 (.cut .a 6 (.cut .t 64 .leaf (.cut .t 65
    (.skipT 5) (.cut .t 66 (.skipT 2) .leaf))) .leaf) (.cut .a 6 .leaf (.cut .t 70 .leaf (.cut .t 71 .leaf (.cut .a
    7 (.cut .t 72 (.skipT 2) .leaf) (.cut .t 72 (.skipT 2) .leaf)))))) .leaf))) .leaf) (.cut .c 2 (.cut .a 5 .leaf
    (.cut .t 88 (.cut .d 2 (.cut .t 80 (.cut .a 6 .leaf (.cut .t 76 (.cut .t 74 (.skipT 2) (.cut .a 7 .leaf (.cut .t
    75 (.skipT 3) (.skipT 2)))) .leaf)) .leaf) (.cut .t 80 .leaf (.cut .a 6 (.cut .t 84 (.cut .t 82 .leaf (.cut .t
    83 .leaf (.skipT 2))) (.cut .t 86 (.cut .t 85 (.skipT 5) (.skipT 2)) (.cut .t 87 (.skipT 3) (.skipT 2))))
    .leaf))) (.cut .d 2 .leaf (.cut .t 98 (.cut .a 6 .leaf (.cut .t 93 .leaf (.cut .t 95 (.cut .a 7 (.cut .t 94
    (.skipT 2) (.skipT 5)) .leaf) (.cut .a 7 (.cut .t 96 (.skipT 2) (.cut .t 97 (.cut .d 3 .leaf (.cut .e 2 .leaf
    .leaf)) (.skipT 2))) (.cut .t 96 (.skipT 2) (.cut .t 97 .leaf (.skipT 2))))))) (.cut .a 6 .leaf (.cut .t 104
    (.cut .t 101 (.cut .a 7 .leaf (.cut .t 99 (.skipT 3) (.cut .t 100 (.skipT 2) (.cut .d 3 (.cut .a 8 .leaf (.cut
    .e 2 .leaf (.cut .a 9 .leaf .leaf))) (.cut .a 8 (.cut .e 2 .leaf .leaf) .leaf))))) (.cut .a 7 .leaf (.cut .t 102
    (.skipT 2) (.cut .t 103 (.cut .d 3 .leaf (.cut .a 8 .leaf (.cut .e 2 .leaf (.cut .a 9 .leaf .leaf)))) (.skipT
    2))))) .leaf)))))) (.cut .a 5 (.cut .t 88 .leaf (.cut .d 2 (.cut .t 98 (.cut .t 93 (.cut .c 3 (.cut .t 90 .leaf
    (.cut .t 91 (.skipT 7) (.cut .t 92 (.skipT 2) (.skipT 3)))) .leaf) (.cut .c 3 (.cut .t 95 (.cut .t 94 (.skipT 2)
    (.skipT 5)) .leaf) .leaf)) (.cut .t 104 (.cut .c 3 .leaf (.cut .t 101 (.cut .t 99 (.skipT 3) (.cut .t 100
    (.skipT 2) (.cut .e 2 .leaf .leaf))) .leaf)) .leaf)) .leaf)) .leaf))) (.cut .t 73 (.cut .c 2 (.cut .s 18 (.skipS
    2) (.cut .a 5 .leaf (.cut .t 62 (.cut .d 2 .leaf (.cut .t 58 (.cut .a 6 (.cut .t 56 (.cut .t 55 (.skipT 5)
    (.skipT 2)) .leaf) (.cut .t 56 .leaf (.cut .t 57 (.skipT 3) (.skipT 2)))) (.cut .a 6 .leaf (.cut .t 60 (.cut .t
    59 (.cut .a 7 (.cut .e 2 .leaf .leaf) .leaf) (.skipT 2)) (.cut .t 61 (.cut .a 7 .leaf (.cut .e 2 .leaf (.cut .a
    8 (.cut .d 3 .leaf .leaf) .leaf))) (.skipT 2)))))) .leaf))) (.cut .s 18 (.skipS 2) (.cut .a 5 (.cut .t 62 (.cut
    .d 2 (.cut .t 58 .leaf (.cut .t 60 (.cut .t 59 .leaf (.skipT 2)) (.cut .c 3 (.cut .t 61 (.cut .e 2 .leaf .leaf)
    (.skipT 2)) .leaf))) .leaf) (.cut .d 2 (.cut .t 67 (.cut .t 64 (.cut .c 3 .leaf (.cut .t 63 (.skipT 3) (.skipT
    2))) .leaf) .leaf) (.cut .t 67 .leaf (.cut .t 70 .leaf (.cut .c 3 (.cut .t 71 .leaf (.cut .t 72 (.skipT 2) (.cut
    .e 2 (.cut .d 3 .leaf .leaf) .leaf))) .leaf))))) .leaf))) (.cut .c 2 (.cut .s 18 (.skipS 2) .leaf) (.cut .s 18
    (.skipS 2) (.cut .a 5 (.cut .t 88 (.cut .d 2 .leaf (.cut .t 80 (.cut .t 76 (.cut .c 3 (.cut .t 74 (.skipT 2)
    .leaf) (.cut .t 74 (.skipT 2) (.cut .t 75 (.skipT 3) (.skipT 2)))) (.cut .c 3 .leaf (.cut .t 78 (.cut .t 77
    (.skipT 7) (.skipT 2)) .leaf))) .leaf)) .leaf) (.cut .t 88 (.cut .d 2 (.cut .t 80 (.cut .a 6 (.cut .t 76 .leaf
    (.cut .c 3 (.cut .t 78 (.cut .t 77 (.skipT 7) (.skipT 2)) .leaf) .leaf)) .leaf) (.cut .a 6 (.cut .t 84 (.cut .c
    3 .leaf (.cut .t 82 (.cut .t 81 (.skipT 3) (.skipT 2)) (.cut .t 83 (.cut .e 2 .leaf .leaf) (.skipT 2)))) .leaf)
    (.cut .t 84 .leaf (.cut .c 3 (.cut .t 86 (.cut .a 7 (.cut .t 85 (.skipT 5) (.skipT 2)) .leaf) (.cut .a 7 .leaf
    (.cut .t 87 (.skipT 3) (.skipT 2)))) .leaf)))) .leaf) (.cut .d 2 (.cut .t 98 (.cut .a 6 .leaf (.cut .t 93 (.cut
    .c 3 (.cut .t 90 (.cut .a 7 .leaf (.cut .t 89 (.cut .a 8 (.cut .e 2 .leaf .leaf) .leaf) (.skipT 2))) (.cut .a 7
    .leaf (.cut .t 91 (.skipT 7) .leaf))) (.cut .t 90 .leaf (.cut .a 7 (.cut .t 91 (.skipT 7) (.cut .t 92 (.skipT 2)
    (.skipT 3))) .leaf))) (.cut .c 3 .leaf (.cut .t 95 (.cut .a 7 .leaf (.cut .t 94 (.skipT 2) (.skipT 5))) (.cut .a
    7 .leaf (.cut .t 96 (.skipT 2) (.cut .t 97 (.cut .a 8 .leaf (.cut .e 2 (.cut .c 4 .leaf (.cut .a 9 .leaf .leaf))
    .leaf)) (.skipT 2)))))))) .leaf) (.cut .t 98 (.cut .a 6 (.cut .t 93 .leaf (.cut .c 3 (.cut .t 95 .leaf (.cut .t
    96 (.skipT 2) (.cut .t 97 .leaf (.skipT 2)))) .leaf)) .leaf) (.cut .a 6 (.cut .t 104 (.cut .c 3 (.cut .t 101
    (.cut .t 99 (.skipT 3) (.cut .t 100 (.skipT 2) (.cut .d 3 .leaf (.cut .e 2 .leaf .leaf)))) .leaf) .leaf) (.cut
    .c 3 .leaf (.cut .t 107 (.cut .t 105 (.skipT 3) (.cut .t 106 (.skipT 2) (.cut .d 3 (.cut .e 2 (.cut .c 4 .leaf
    .leaf) .leaf) .leaf))) (.cut .t 108 (.skipT 2) (.cut .t 109 (.cut .d 3 .leaf (.cut .e 2 (.cut .c 4 .leaf .leaf)
    .leaf)) (.skipT 2)))))) .leaf)))))))))) (.cut .a 4 .leaf (.cut .s 17 (.cut .t 222 (.cut .c 2 .leaf (.cut .a 5
    (.cut .t 148 (.cut .d 2 .leaf (.cut .t 126 .leaf (.cut .t 136 .leaf (.cut .c 3 (.cut .t 142 (.cut .t 139 (.cut
    .d 3 (.cut .t 137 .leaf (.cut .t 138 (.skipT 2) .leaf)) .leaf) (.cut .d 3 .leaf (.cut .t 140 (.skipT 2) (.cut .t
    141 (.skipT 3) (.skipT 2))))) .leaf) .leaf)))) (.cut .d 2 .leaf (.cut .t 178 (.cut .t 162 (.cut .c 3 .leaf (.cut
    .t 155 (.cut .t 151 .leaf (.cut .d 3 (.cut .t 153 (.cut .t 152 (.skipT 2) (.skipT 3)) (.cut .t 154 (.skipT 2)
    (.skipT 5))) .leaf)) (.cut .t 158 (.cut .d 3 (.cut .t 156 (.skipT 2) .leaf) (.cut .t 156 (.skipT 2) (.cut .t 157
    .leaf (.skipT 2)))) (.cut .d 3 .leaf (.cut .t 160 (.cut .t 159 (.skipT 3) (.skipT 2)) (.cut .t 161 (.skipT 7)
    (.skipT 2))))))) .leaf) .leaf))) (.cut .t 148 (.cut .d 2 (.cut .t 126 .leaf (.cut .a 6 (.cut .t 136 .leaf (.cut
    .c 3 (.cut .t 142 (.cut .t 139 .leaf (.cut .t 140 (.skipT 2) (.cut .t 141 (.skipT 3) (.skipT 2)))) .leaf)
    .leaf)) .leaf)) .leaf) (.cut .d 2 (.cut .t 178 (.cut .a 6 (.cut .t 162 (.cut .c 3 .leaf (.cut .t 155 .leaf (.cut
    .t 158 (.cut .t 156 (.skipT 2) (.cut .t 157 .leaf (.skipT 2))) (.cut .t 160 (.cut .t 159 (.skipT 3) (.skipT 2))
    (.cut .t 161 (.skipT 7) (.skipT 2)))))) .leaf) (.cut .t 162 .leaf (.cut .c 3 (.cut .a 7 (.cut .t 170 .leaf (.cut
    .t 174 (.cut .t 172 (.cut .t 171 (.skipT 3) (.skipT 2)) .leaf) .leaf)) .leaf) .leaf))) (.cut .a 6 .leaf (.cut .t
    198 (.cut .c 3 (.cut .a 7 .leaf (.cut .t 188 (.cut .t 183 .leaf (.cut .a 8 (.cut .t 185 (.cut .t 184 (.skipT 2)
    (.skipT 5)) .leaf) .leaf)) (.cut .t 193 (.cut .a 8 .leaf (.cut .t 190 (.cut .t 189 (.skipT 3) (.skipT 2)) (.cut
    .t 191 (.cut .a 9 .leaf .leaf) (.cut .t 192 (.skipT 2) .leaf)))) .leaf))) (.cut .a 7 (.cut .t 188 .leaf (.cut .t
    193 .leaf (.cut .t 195 .leaf (.cut .t 196 (.skipT 2) (.cut .t 197 .leaf (.skipT 2)))))) .leaf)) (.cut .c 3 .leaf
    (.cut .a 7 (.cut .t 209 (.cut .t 203 (.cut .t 200 (.cut .t 199 (.cut .c 4 .leaf .leaf) (.skipT 2)) (.cut .t 201
    (.skipT 3) .leaf)) .leaf) .leaf) (.cut .t 209 .leaf (.cut .t 215 (.cut .a 8 (.cut .t 212 .leaf (.cut .t 213
    (.skipT 3) (.cut .c 4 (.cut .t 214 (.skipT 2) (.skipT 5)) .leaf))) .leaf) (.cut .a 8 (.cut .t 218 (.cut .t 216
    (.skipT 2) (.cut .c 4 .leaf (.cut .t 217 (.skipT 7) (.skipT 2)))) .leaf) (.cut .t 218 .leaf (.cut .t 220 (.cut
    .c 4 (.cut .a 9 (.cut .t 219 (.skipT 3) (.skipT 2)) .leaf) .leaf) (.cut .c 4 (.cut .a 9 (.cut .t 221 (.skipT 13)
    (.skipT 2)) .leaf) .leaf))))))))))) .leaf)))) (.cut .c 2 .leaf (.cut .a 5 .leaf (.cut .t 446 (.cut .d 2 (.cut .t
    297 (.cut .a 6 .leaf (.cut .t 254 (.cut .c 3 .leaf (.cut .a 7 .leaf (.cut .t 237 (.cut .t 229 (.cut .a 8 .leaf
    (.cut .t 225 (.cut .t 223 (.cut .c 4 (.cut .a 9 .leaf .leaf) .leaf) (.cut .c 4 (.cut .a 9 .leaf (.cut .t 224
    (.skipT 2) (.skipT 3))) (.cut .a 9 (.cut .t 224 (.skipT 2) (.skipT 3)) .leaf))) (.cut .t 227 (.cut .c 4 .leaf
    (.cut .a 9 .leaf (.cut .t 226 (.skipT 2) (.cut .a 10 (.cut .e 2 .leaf .leaf) .leaf)))) (.cut .c 4 .leaf (.cut .a
    9 .leaf (.cut .t 228 (.skipT 2) .leaf)))))) .leaf) .leaf))) .leaf)) .leaf) (.cut .t 297 (.cut .a 6 (.cut .t 254
    .leaf (.cut .c 3 (.cut .t 274 .leaf (.cut .t 285 (.cut .d 3 (.cut .t 279 (.cut .t 276 .leaf (.cut .t 277 .leaf
    (.cut .t 278 (.skipT 2) (.skipT 3)))) .leaf) .leaf) (.cut .d 3 .leaf (.cut .t 291 .leaf (.cut .t 294 .leaf (.cut
    .t 295 (.skipT 5) (.cut .t 296 (.skipT 2) (.skipT 3)))))))) .leaf)) .leaf) (.cut .a 6 (.cut .t 357 (.cut .c 3
    .leaf (.cut .t 324 .leaf (.cut .t 340 .leaf (.cut .d 3 (.cut .t 348 .leaf (.cut .t 352 (.cut .c 4 (.cut .t 350
    .leaf (.cut .t 351 (.skipT 3) (.skipT 2))) .leaf) (.cut .c 4 .leaf .leaf))) .leaf)))) (.cut .c 3 .leaf (.cut .t
    397 (.cut .t 376 (.cut .d 3 (.cut .t 366 (.cut .t 361 (.cut .c 4 .leaf (.cut .t 359 .leaf (.cut .t 360 (.skipT
    2) (.skipT 19)))) (.cut .c 4 .leaf (.cut .t 363 (.cut .t 362 (.skipT 2) (.skipT 3)) .leaf))) .leaf) .leaf) (.cut
    .d 3 .leaf (.cut .t 386 (.cut .t 381 (.cut .c 4 (.cut .t 378 .leaf (.cut .t 379 .leaf (.cut .t 380 (.skipT 2)
    (.skipT 3)))) .leaf) (.cut .c 4 .leaf .leaf)) (.cut .t 391 (.cut .c 4 .leaf (.cut .t 388 .leaf (.cut .t 389
    .leaf (.cut .t 390 (.skipT 2) (.skipT 17))))) (.cut .c 4 .leaf (.cut .t 394 (.cut .t 392 (.skipT 2) (.cut .t 393
    (.skipT 3) (.skipT 2))) .leaf)))))) .leaf))) (.cut .t 357 .leaf (.cut .c 3 (.cut .a 7 (.cut .t 397 .leaf (.cut
    .t 420 .leaf (.cut .d 3 (.cut .t 433 (.cut .t 426 (.cut .t 423 (.cut .t 421 .leaf (.cut .t 422 (.skipT 2)
    (.skipT 3))) .leaf) .leaf) .leaf) .leaf))) .leaf) .leaf))))) (.cut .d 2 .leaf (.cut .t 894 (.cut .a 6 .leaf
    (.cut .t 596 (.cut .c 3 (.cut .a 7 (.cut .t 510 (.cut .t 476 (.cut .d 3 .leaf (.cut .t 461 .leaf (.cut .t 468
    (.cut .t 464 (.cut .t 462 (.skipT 2) (.cut .t 463 (.cut .d 4 (.cut .e 2 .leaf .leaf) .leaf) (.skipT 2))) (.cut
    .t 466 (.cut .t 465 (.skipT 3) (.skipT 2)) .leaf)) .leaf))) .leaf) .leaf) (.cut .t 510 (.cut .t 476 .leaf (.cut
    .d 3 (.cut .a 8 (.cut .t 492 .leaf (.cut .t 501 .leaf (.cut .t 505 .leaf (.cut .t 507 .leaf (.cut .t 508 (.skipT
    2) (.cut .t 509 .leaf (.skipT 2))))))) .leaf) .leaf)) (.cut .t 550 (.cut .d 3 (.cut .a 8 (.cut .t 529 (.cut .t
    519 (.cut .t 514 (.cut .t 512 (.cut .t 511 (.skipT 7) (.skipT 2)) .leaf) .leaf) .leaf) .leaf) (.cut .t 529 .leaf
    (.cut .t 539 .leaf (.cut .a 9 (.cut .t 544 .leaf (.cut .t 547 .leaf (.cut .t 548 (.skipT 2) (.cut .t 549 (.skipT
    3) (.skipT 2))))) .leaf)))) .leaf) (.cut .d 3 (.cut .a 8 .leaf (.cut .t 572 (.cut .t 561 (.cut .a 9 .leaf .leaf)
    (.cut .a 9 .leaf (.cut .t 566 (.cut .a 10 (.cut .t 563 (.cut .t 562 (.skipT 2) (.cut .e 2 .leaf .leaf)) .leaf)
    .leaf) (.cut .a 10 .leaf (.cut .t 569 (.cut .t 567 (.skipT 3) (.cut .t 568 (.skipT 2) (.cut .a 11 .leaf (.cut .e
    2 (.cut .a 12 .leaf .leaf) .leaf)))) (.cut .t 570 (.skipT 2) .leaf)))))) .leaf)) (.cut .a 8 (.cut .t 572 (.cut
    .t 561 .leaf (.cut .t 566 .leaf (.cut .t 569 (.cut .d 4 (.cut .t 567 (.skipT 3) (.cut .t 568 (.skipT 2) .leaf))
    .leaf) (.cut .d 4 (.cut .t 570 (.skipT 2) .leaf) .leaf)))) (.cut .t 584 (.cut .t 578 (.cut .t 575 (.cut .d 4
    .leaf (.cut .t 573 (.skipT 3) (.cut .t 574 (.skipT 2) (.skipT 5)))) .leaf) .leaf) .leaf)) .leaf))))) .leaf)
    (.cut .c 3 (.cut .a 7 .leaf (.cut .t 715 (.cut .t 650 (.cut .d 3 .leaf (.cut .a 8 .leaf (.cut .t 622 (.cut .t
    609 .leaf (.cut .a 9 (.cut .t 615 .leaf (.cut .t 618 (.cut .d 4 (.cut .t 616 (.skipT 2) (.cut .t 617 .leaf
    (.skipT 2))) .leaf) (.cut .t 620 (.cut .d 4 .leaf .leaf) (.cut .d 4 .leaf (.cut .t 621 (.skipT 3) (.skipT
    2)))))) .leaf)) (.cut .t 636 (.cut .a 9 (.cut .t 629 (.cut .t 625 (.cut .d 4 .leaf (.cut .t 623 (.skipT 7)
    .leaf)) .leaf) .leaf) (.cut .t 629 .leaf (.cut .a 10 (.cut .t 632 .leaf (.cut .d 4 (.cut .t 634 (.cut .t 633
    (.skipT 3) (.skipT 2)) (.cut .t 635 (.skipT 5) (.skipT 2))) .leaf)) .leaf))) (.cut .a 9 .leaf (.cut .t 643 (.cut
    .a 10 (.cut .t 639 (.cut .d 4 .leaf (.cut .t 637 (.skipT 7) (.cut .t 638 (.skipT 2) (.skipT 3)))) (.cut .d 4
    .leaf (.cut .t 641 (.cut .t 640 (.skipT 2) (.cut .e 2 .leaf (.cut .d 5 .leaf .leaf))) .leaf))) (.cut .t 639
    .leaf (.cut .d 4 (.cut .t 641 (.cut .a 11 (.cut .t 640 (.skipT 2) .leaf) .leaf) (.cut .a 11 (.cut .t 642 (.skipT
    2) .leaf) (.cut .t 642 (.skipT 2) .leaf))) .leaf))) (.cut .a 10 .leaf (.cut .t 646 (.cut .d 4 (.cut .t 644
    (.skipT 2) (.cut .a 11 .leaf (.cut .t 645 (.skipT 3) (.skipT 2)))) (.cut .t 644 (.skipT 2) (.cut .a 11 (.cut .t
    645 (.skipT 3) (.skipT 2)) .leaf))) (.cut .d 4 .leaf (.cut .t 648 (.cut .a 11 (.cut .t 647 (.cut .e 2 .leaf
    .leaf) (.skipT 2)) (.cut .t 647 .leaf (.skipT 2))) (.cut .a 11 .leaf (.cut .t 649 (.skipT 11) (.skipT
    2))))))))))))) .leaf) .leaf)) (.cut .a 7 (.cut .t 715 (.cut .t 650 (.cut .d 3 (.cut .t 622 (.cut .c 4 (.cut .t
    609 .leaf (.cut .t 615 .leaf (.cut .t 618 (.cut .t 616 (.skipT 2) (.cut .t 617 .leaf (.skipT 2))) .leaf)))
    .leaf) (.cut .c 4 .leaf (.cut .t 636 .leaf (.cut .t 643 .leaf (.cut .t 646 (.cut .t 644 (.skipT 2) (.cut .t 645
    (.skipT 3) (.skipT 2))) (.cut .t 648 (.cut .t 647 (.cut .c 5 .leaf (.cut .e 2 (.cut .c 6 .leaf .leaf) .leaf))
    (.skipT 2)) .leaf)))))) .leaf) (.cut .d 3 .leaf (.cut .t 681 .leaf (.cut .c 4 (.cut .t 698 .leaf (.cut .t 706
    (.cut .t 702 .leaf (.cut .d 4 (.cut .t 704 .leaf (.cut .t 705 (.skipT 3) (.skipT 2))) .leaf)) (.cut .t 710 (.cut
    .d 4 .leaf .leaf) (.cut .d 4 .leaf (.cut .t 712 (.cut .t 711 (.skipT 3) (.skipT 2)) (.cut .t 713 (.skipT 23)
    .leaf)))))) .leaf)))) (.cut .t 795 (.cut .d 3 .leaf (.cut .t 753 (.cut .c 4 .leaf (.cut .t 734 .leaf (.cut .t
    743 (.cut .t 738 .leaf (.cut .d 4 (.cut .t 740 .leaf (.cut .t 741 (.skipT 3) (.cut .c 5 (.cut .t 742 (.skipT 2)
    .leaf) .leaf))) .leaf)) (.cut .t 748 (.cut .d 4 (.cut .t 745 (.cut .c 5 .leaf (.cut .t 744 (.skipT 2) (.skipT
    5))) (.cut .t 746 (.skipT 2) .leaf)) (.cut .t 745 .leaf (.cut .t 746 (.skipT 2) (.cut .c 5 (.cut .t 747 (.skipT
    3) (.skipT 2)) .leaf)))) (.cut .d 4 .leaf (.cut .t 750 (.cut .c 5 (.cut .t 749 (.skipT 7) (.skipT 2)) .leaf)
    (.cut .t 751 (.cut .c 5 .leaf .leaf) (.cut .c 5 .leaf (.cut .t 752 (.skipT 2) (.skipT 3)))))))))) .leaf))
    .leaf)) (.cut .t 715 .leaf (.cut .t 795 .leaf (.cut .d 3 (.cut .a 8 (.cut .t 842 (.cut .c 4 (.cut .t 818 .leaf
    (.cut .t 830 (.cut .t 824 (.cut .t 821 .leaf (.cut .t 822 (.skipT 2) (.cut .t 823 .leaf (.skipT 2)))) (.cut .t
    827 (.cut .t 825 (.skipT 3) .leaf) .leaf)) .leaf)) .leaf) (.cut .c 4 .leaf (.cut .t 867 .leaf (.cut .t 880 (.cut
    .t 873 (.cut .t 870 .leaf (.cut .c 5 (.cut .t 871 (.skipT 13) (.cut .t 872 (.skipT 2) (.skipT 3))) .leaf)) (.cut
    .t 876 (.cut .c 5 (.cut .t 874 (.skipT 2) .leaf) .leaf) (.cut .c 5 .leaf (.cut .t 878 (.cut .t 877 .leaf (.skipT
    2)) (.cut .t 879 (.skipT 3) (.skipT 2)))))) .leaf)))) .leaf) .leaf))))))) (.cut .a 6 .leaf (.cut .t 1790 (.cut
    .c 3 .leaf (.cut .a 7 .leaf (.cut .t 1193 (.cut .t 1022 (.cut .d 3 (.cut .a 8 .leaf (.cut .t 954 (.cut .c 4
    (.cut .t 923 .leaf (.cut .a 9 (.cut .t 938 (.cut .t 930 (.cut .t 926 .leaf (.cut .t 928 (.cut .t 927 (.skipT 3)
    (.skipT 2)) (.cut .t 929 (.cut .e 2 .leaf .leaf) (.skipT 2)))) .leaf) .leaf) .leaf)) .leaf) (.cut .c 4 (.cut .t
    987 (.cut .a 9 .leaf (.cut .t 970 (.cut .a 10 (.cut .t 962 .leaf (.cut .t 966 .leaf (.cut .t 968 (.cut .t 967
    .leaf (.skipT 2)) (.cut .t 969 (.skipT 3) (.skipT 2))))) .leaf) (.cut .a 10 .leaf (.cut .t 978 .leaf (.cut .t
    982 .leaf (.cut .a 11 (.cut .t 984 (.cut .t 983 .leaf (.skipT 2)) .leaf) .leaf)))))) (.cut .a 9 .leaf (.cut .t
    1004 (.cut .a 10 .leaf (.cut .t 995 (.cut .t 991 (.cut .a 11 .leaf (.cut .t 989 (.cut .t 988 (.skipT 2) (.skipT
    23)) (.cut .t 990 (.skipT 2) (.cut .a 12 .leaf (.cut .e 2 .leaf (.cut .a 13 .leaf .leaf)))))) .leaf) .leaf))
    .leaf))) (.cut .t 987 .leaf (.cut .a 9 (.cut .t 1004 (.cut .t 995 (.cut .t 991 (.cut .c 5 (.cut .t 989 .leaf
    (.cut .t 990 (.skipT 2) (.cut .e 2 .leaf .leaf))) .leaf) (.cut .c 5 .leaf .leaf)) (.cut .t 999 (.cut .c 5 .leaf
    (.cut .t 997 (.cut .t 996 (.skipT 2) (.cut .e 2 (.cut .c 6 .leaf .leaf) .leaf)) (.cut .t 998 (.skipT 2) (.skipT
    3)))) .leaf)) .leaf) .leaf))))) (.cut .a 8 (.cut .t 954 .leaf (.cut .c 4 (.cut .t 987 .leaf (.cut .t 1004 (.cut
    .t 995 (.cut .d 4 (.cut .t 991 (.cut .t 989 .leaf (.cut .t 990 (.skipT 2) (.cut .e 2 .leaf .leaf))) .leaf)
    .leaf) (.cut .d 4 .leaf (.cut .t 999 .leaf (.cut .t 1001 .leaf (.cut .t 1002 (.skipT 2) (.cut .t 1003 (.skipT
    17) (.skipT 2))))))) .leaf)) .leaf)) .leaf)) (.cut .d 3 (.cut .a 8 .leaf (.cut .t 1101 (.cut .c 4 .leaf (.cut .t
    1060 (.cut .a 9 .leaf (.cut .t 1041 (.cut .a 10 (.cut .t 1031 .leaf (.cut .t 1036 (.cut .c 5 (.cut .t 1033 .leaf
    (.cut .t 1034 (.skipT 2) (.cut .t 1035 (.skipT 3) (.skipT 2)))) .leaf) (.cut .c 5 (.cut .t 1038 (.cut .t 1037
    (.skipT 17) (.skipT 2)) .leaf) .leaf))) .leaf) (.cut .a 10 (.cut .t 1050 (.cut .t 1045 (.cut .c 5 .leaf (.cut .t
    1043 (.cut .t 1042 (.skipT 2) (.skipT 7)) (.cut .t 1044 (.skipT 2) (.skipT 5)))) .leaf) .leaf) (.cut .t 1050
    .leaf (.cut .t 1055 (.cut .a 11 (.cut .c 5 (.cut .t 1052 .leaf (.cut .t 1053 (.skipT 3) (.cut .t 1054 (.skipT 2)
    (.skipT 5)))) .leaf) .leaf) (.cut .a 11 (.cut .c 5 .leaf (.cut .t 1057 .leaf (.cut .t 1058 (.skipT 2) (.cut .t
    1059 (.skipT 3) (.skipT 2))))) (.cut .c 5 (.cut .t 1057 .leaf (.cut .t 1058 (.skipT 2) (.cut .t 1059 (.skipT 3)
    (.skipT 2)))) .leaf))))))) (.cut .a 9 .leaf (.cut .t 1080 (.cut .a 10 .leaf (.cut .t 1070 (.cut .t 1065 (.cut .a
    11 (.cut .c 5 .leaf (.cut .t 1062 (.cut .t 1061 (.cut .e 2 (.cut .c 6 .leaf (.cut .c 7 .leaf .leaf)) .leaf)
    (.skipT 2)) .leaf)) (.cut .c 5 (.cut .t 1062 (.cut .t 1061 (.cut .a 12 .leaf (.cut .e 2 (.cut .a 13 .leaf .leaf)
    .leaf)) (.skipT 2)) .leaf) .leaf)) (.cut .a 11 .leaf (.cut .c 5 .leaf (.cut .t 1067 (.cut .t 1066 (.skipT 2)
    (.skipT 11)) (.cut .t 1068 (.skipT 2) (.cut .t 1069 (.cut .a 12 .leaf (.cut .e 2 (.cut .a 13 .leaf (.cut .c 6
    .leaf .leaf)) (.cut .a 13 (.cut .c 6 .leaf .leaf) .leaf))) (.skipT 2))))))) .leaf)) .leaf)))) .leaf)) (.cut .a 8
    (.cut .t 1101 (.cut .c 4 .leaf (.cut .t 1060 .leaf (.cut .t 1080 (.cut .t 1070 (.cut .d 4 (.cut .t 1065 (.cut .c
    5 (.cut .t 1062 (.cut .t 1061 .leaf (.skipT 2)) .leaf) .leaf) (.cut .c 5 .leaf (.cut .t 1067 .leaf (.cut .t 1068
    (.skipT 2) (.cut .t 1069 (.cut .e 2 (.cut .c 6 .leaf .leaf) .leaf) (.skipT 2)))))) .leaf) (.cut .d 4 .leaf (.cut
    .t 1075 (.cut .c 5 (.cut .t 1072 .leaf (.cut .t 1073 (.skipT 29) (.cut .t 1074 (.skipT 2) (.skipT 5)))) .leaf)
    (.cut .c 5 (.cut .t 1077 (.cut .t 1076 (.skipT 2) (.skipT 3)) .leaf) .leaf)))) (.cut .t 1090 (.cut .d 4 .leaf
    (.cut .t 1085 (.cut .c 5 .leaf (.cut .t 1082 (.cut .t 1081 (.skipT 23) (.skipT 2)) (.cut .t 1083 (.skipT 3)
    (.cut .t 1084 (.skipT 2) (.skipT 5))))) .leaf)) .leaf)))) .leaf) (.cut .t 1101 .leaf (.cut .c 4 (.cut .t 1145
    (.cut .a 9 (.cut .t 1123 .leaf (.cut .t 1134 .leaf (.cut .d 4 (.cut .t 1139 .leaf (.cut .t 1142 .leaf (.cut .t
    1143 (.skipT 3) (.cut .t 1144 (.skipT 2) (.skipT 5))))) .leaf))) .leaf) (.cut .a 9 (.cut .t 1169 (.cut .t 1157
    (.cut .d 4 .leaf .leaf) (.cut .d 4 .leaf (.cut .t 1163 (.cut .t 1160 (.cut .t 1158 (.skipT 2) (.cut .t 1159
    (.skipT 19) (.skipT 2))) (.cut .t 1161 (.skipT 3) .leaf)) .leaf))) .leaf) .leaf)) .leaf))))) (.cut .t 1432 (.cut
    .d 3 .leaf (.cut .a 8 .leaf (.cut .t 1302 (.cut .c 4 (.cut .t 1245 (.cut .a 9 .leaf (.cut .t 1218 (.cut .a 10
    (.cut .t 1205 .leaf (.cut .d 4 (.cut .t 1211 (.cut .t 1208 (.cut .t 1206 (.skipT 2) (.cut .t 1207 (.skipT 17)
    (.skipT 2))) .leaf) .leaf) .leaf)) .leaf) (.cut .a 10 (.cut .t 1231 (.cut .d 4 .leaf (.cut .t 1224 (.cut .t 1221
    .leaf (.cut .t 1222 (.skipT 2) (.cut .t 1223 .leaf (.skipT 2)))) (.cut .t 1227 (.cut .t 1225 (.skipT 5) .leaf)
    .leaf))) .leaf) (.cut .t 1231 (.cut .d 4 (.cut .t 1224 .leaf (.cut .a 11 (.cut .t 1227 .leaf (.cut .t 1229 (.cut
    .t 1228 (.skipT 2) (.cut .e 2 .leaf .leaf)) .leaf)) .leaf)) .leaf) (.cut .d 4 (.cut .t 1238 (.cut .a 11 .leaf
    (.cut .t 1234 .leaf (.cut .t 1236 (.cut .a 12 (.cut .t 1235 (.skipT 5) (.skipT 2)) .leaf) (.cut .a 12 (.cut .t
    1237 (.cut .e 2 .leaf .leaf) (.skipT 2)) (.cut .t 1237 .leaf (.skipT 2)))))) (.cut .a 11 .leaf (.cut .t 1241
    (.cut .t 1239 (.skipT 3) (.cut .a 12 .leaf (.cut .t 1240 (.skipT 2) (.skipT 17)))) .leaf))) .leaf))))) (.cut .a
    9 .leaf (.cut .t 1273 (.cut .a 10 .leaf (.cut .t 1259 (.cut .d 4 .leaf (.cut .t 1252 (.cut .a 11 (.cut .t 1248
    (.cut .t 1246 (.skipT 2) (.cut .t 1247 (.skipT 29) (.skipT 2))) .leaf) .leaf) (.cut .a 11 .leaf (.cut .t 1255
    (.cut .t 1253 (.skipT 7) (.cut .a 12 (.cut .t 1254 (.skipT 2) (.skipT 5)) .leaf)) (.cut .t 1257 (.cut .a 12
    (.cut .t 1256 (.skipT 2) (.skipT 3)) (.cut .t 1256 (.skipT 2) (.skipT 3))) (.cut .a 12 .leaf (.cut .t 1258
    (.skipT 2) (.cut .a 13 (.cut .d 5 .leaf (.cut .e 2 .leaf .leaf)) (.cut .d 5 (.cut .e 2 .leaf .leaf)
    .leaf))))))))) (.cut .d 4 .leaf (.cut .t 1266 (.cut .a 11 .leaf (.cut .t 1262 (.cut .t 1260 (.skipT 2) .leaf)
    .leaf)) .leaf)))) .leaf))) (.cut .t 1245 (.cut .a 9 (.cut .t 1218 .leaf (.cut .t 1231 .leaf (.cut .d 4 (.cut .t
    1238 .leaf (.cut .c 5 (.cut .t 1241 (.cut .t 1239 (.skipT 3) (.cut .t 1240 (.skipT 2) (.skipT 17))) .leaf)
    .leaf)) .leaf))) .leaf) (.cut .a 9 (.cut .t 1273 (.cut .t 1259 (.cut .d 4 (.cut .t 1252 (.cut .c 5 .leaf (.cut
    .t 1248 .leaf (.cut .t 1250 (.cut .t 1249 .leaf (.skipT 2)) (.cut .t 1251 (.skipT 3) (.skipT 2))))) .leaf) (.cut
    .t 1252 .leaf (.cut .c 5 (.cut .t 1255 .leaf (.cut .t 1257 .leaf (.cut .t 1258 (.skipT 2) (.cut .d 5 (.cut .e 2
    .leaf .leaf) .leaf)))) .leaf))) (.cut .d 4 .leaf (.cut .t 1266 (.cut .c 5 (.cut .t 1262 (.cut .t 1260 (.skipT 2)
    .leaf) .leaf) .leaf) (.cut .c 5 .leaf (.cut .t 1269 (.cut .t 1267 (.skipT 7) (.cut .t 1268 (.skipT 2) (.skipT
    3))) (.cut .t 1271 (.cut .t 1270 (.skipT 2) (.skipT 31)) .leaf)))))) .leaf) .leaf))) (.cut .c 4 .leaf (.cut .t
    1364 (.cut .a 9 .leaf (.cut .t 1332 (.cut .a 10 (.cut .t 1317 (.cut .d 4 (.cut .t 1309 .leaf (.cut .c 5 (.cut .t
    1313 (.cut .t 1311 .leaf (.cut .t 1312 (.skipT 2) (.skipT 13))) (.cut .t 1315 (.cut .t 1314 (.skipT 2) (.skipT
    5)) .leaf)) .leaf)) .leaf) (.cut .d 4 (.cut .t 1324 (.cut .c 5 .leaf (.cut .t 1320 .leaf (.cut .t 1322 .leaf
    (.cut .t 1323 (.skipT 3) (.skipT 2))))) (.cut .c 5 .leaf (.cut .t 1328 (.cut .t 1326 (.cut .t 1325 (.skipT 5)
    (.skipT 2)) .leaf) .leaf))) .leaf)) .leaf) (.cut .a 10 (.cut .t 1348 (.cut .d 4 .leaf (.cut .t 1340 (.cut .c 5
    (.cut .t 1336 (.cut .t 1334 (.cut .t 1333 (.skipT 31) (.skipT 2)) (.cut .t 1335 (.skipT 3) (.skipT 2))) .leaf)
    .leaf) (.cut .c 5 .leaf (.cut .t 1344 .leaf (.cut .t 1346 (.cut .t 1345 (.skipT 5) (.skipT 2)) (.cut .t 1347
    (.skipT 3) (.skipT 2))))))) .leaf) (.cut .t 1348 (.cut .d 4 (.cut .t 1340 (.cut .a 11 (.cut .c 5 (.cut .t 1336
    .leaf (.cut .t 1338 .leaf (.cut .t 1339 (.skipT 13) (.skipT 2)))) .leaf) .leaf) (.cut .a 11 (.cut .c 5 (.cut .t
    1344 (.cut .t 1342 (.cut .t 1341 (.skipT 3) (.skipT 2)) .leaf) .leaf) .leaf) .leaf)) .leaf) (.cut .d 4 (.cut .t
    1356 (.cut .a 11 (.cut .c 5 .leaf (.cut .t 1352 (.cut .t 1350 .leaf (.cut .t 1351 (.skipT 7) (.skipT 2))) (.cut
    .t 1354 (.cut .t 1353 (.skipT 3) (.skipT 2)) .leaf))) (.cut .c 5 (.cut .t 1352 (.cut .t 1350 (.cut .a 12 (.cut
    .t 1349 (.skipT 19) (.skipT 2)) .leaf) (.cut .a 12 .leaf (.cut .t 1351 (.skipT 7) (.skipT 2)))) (.cut .t 1354
    (.cut .a 12 .leaf (.cut .t 1353 (.skipT 3) (.skipT 2))) .leaf)) .leaf)) (.cut .a 11 .leaf (.cut .c 5 .leaf (.cut
    .t 1360 (.cut .t 1358 .leaf (.cut .a 12 (.cut .t 1359 (.skipT 3) (.skipT 2)) .leaf)) (.cut .t 1362 (.cut .a 12
    (.cut .t 1361 (.cut .c 6 (.cut .e 2 .leaf .leaf) .leaf) (.skipT 2)) .leaf) (.cut .a 12 .leaf (.cut .t 1363
    (.skipT 29) (.skipT 2)))))))) (.cut .t 1356 .leaf (.cut .a 11 (.cut .c 5 (.cut .t 1360 .leaf (.cut .t 1362 (.cut
    .t 1361 .leaf (.skipT 2)) (.cut .t 1363 (.skipT 29) (.skipT 2)))) .leaf) .leaf))))))) (.cut .a 9 .leaf (.cut .t
    1397 (.cut .a 10 .leaf (.cut .t 1380 (.cut .d 4 (.cut .t 1372 (.cut .a 11 .leaf (.cut .c 5 .leaf (.cut .t 1368
    (.cut .t 1366 (.cut .a 12 .leaf (.cut .t 1365 (.skipT 3) (.skipT 2))) (.cut .a 12 .leaf (.cut .t 1367 (.cut .a
    13 .leaf (.cut .c 6 .leaf (.cut .e 2 .leaf (.cut .a 14 .leaf (.cut .a 15 (.cut .c 7 .leaf .leaf) .leaf)))))
    (.skipT 2)))) .leaf))) .leaf) (.cut .t 1372 (.cut .a 11 (.cut .c 5 .leaf .leaf) (.cut .c 5 (.cut .t 1368 .leaf
    (.cut .t 1370 .leaf (.cut .a 12 (.cut .t 1371 (.skipT 3) (.skipT 2)) .leaf))) .leaf)) (.cut .a 11 (.cut .c 5
    .leaf (.cut .t 1376 (.cut .t 1374 (.cut .t 1373 .leaf (.skipT 2)) (.cut .t 1375 (.skipT 5) (.skipT 2))) .leaf))
    (.cut .c 5 (.cut .t 1376 (.cut .t 1374 (.cut .a 12 (.cut .t 1373 (.cut .d 5 .leaf (.cut .e 2 .leaf .leaf))
    (.skipT 2)) (.cut .t 1373 .leaf (.skipT 2))) (.cut .a 12 .leaf (.cut .t 1375 (.skipT 5) (.skipT 2)))) (.cut .t
    1378 (.cut .a 12 .leaf (.cut .t 1377 (.skipT 3) (.skipT 2))) .leaf)) .leaf)))) (.cut .d 4 .leaf (.cut .t 1388
    (.cut .a 11 .leaf (.cut .c 5 .leaf (.cut .t 1384 (.cut .t 1382 (.cut .a 12 (.cut .t 1381 .leaf (.skipT 2))
    .leaf) (.cut .a 12 (.cut .t 1383 (.skipT 3) (.skipT 2)) .leaf)) (.cut .t 1386 (.cut .a 12 (.cut .t 1385 (.skipT
    5) (.skipT 2)) (.cut .t 1385 (.skipT 5) (.skipT 2))) (.cut .a 12 .leaf (.cut .t 1387 (.skipT 19) (.skipT
    2))))))) (.cut .a 11 .leaf (.cut .c 5 .leaf (.cut .t 1392 (.cut .t 1390 (.cut .a 12 .leaf (.cut .t 1389 (.skipT
    3) (.skipT 2))) (.cut .a 12 .leaf (.cut .t 1391 (.skipT 13) (.skipT 2)))) .leaf))))))) .leaf))))))) .leaf))))
    .leaf)))))))) (.cut .t 222 (.cut .c 2 .leaf (.cut .s 18 (.skipS 2) (.cut .a 5 .leaf (.cut .t 148 (.cut .d 2
    .leaf (.cut .t 126 (.cut .a 6 .leaf (.cut .t 118 (.cut .c 3 (.cut .t 114 (.cut .a 7 (.cut .t 112 (.cut .t 111
    (.skipT 3) (.skipT 2)) (.cut .t 113 (.cut .d 3 (.cut .e 2 .leaf .leaf) .leaf) (.skipT 2))) .leaf) (.cut .a 7
    (.cut .t 116 (.cut .t 115 (.skipT 5) (.skipT 2)) .leaf) (.cut .t 116 .leaf (.cut .t 117 (.skipT 3) (.skipT
    2))))) .leaf) (.cut .c 3 (.cut .a 7 .leaf (.cut .t 122 (.cut .t 120 (.cut .t 119 (.skipT 7) (.skipT 2)) (.cut .a
    8 .leaf (.cut .t 121 (.skipT 11) (.skipT 2)))) (.cut .t 124 (.cut .a 8 .leaf (.cut .t 123 (.skipT 3) (.skipT
    2))) .leaf))) (.cut .a 7 (.cut .t 122 (.cut .t 120 .leaf (.cut .t 121 (.skipT 11) (.skipT 2))) (.cut .t 124
    (.cut .t 123 (.skipT 3) (.skipT 2)) (.cut .t 125 (.skipT 5) (.skipT 2)))) .leaf)))) (.cut .a 6 .leaf (.cut .t
    136 (.cut .c 3 .leaf (.cut .t 131 (.cut .a 7 (.cut .t 128 (.cut .t 127 (.cut .d 3 .leaf (.cut .c 4 .leaf (.cut
    .e 2 .leaf .leaf))) (.skipT 2)) .leaf) (.cut .t 128 .leaf (.cut .t 129 (.skipT 3) (.cut .a 8 (.cut .t 130
    (.skipT 2) (.cut .d 3 (.cut .c 4 .leaf (.cut .e 2 .leaf .leaf)) .leaf)) (.cut .t 130 (.skipT 2) .leaf))))) (.cut
    .a 7 .leaf (.cut .t 133 (.cut .a 8 (.cut .t 132 (.skipT 2) (.skipT 7)) (.cut .t 132 (.skipT 2) (.skipT 7)))
    (.cut .t 134 (.skipT 2) (.cut .a 8 .leaf (.cut .t 135 (.skipT 3) (.skipT 2)))))))) (.cut .c 3 .leaf (.cut .t 142
    (.cut .a 7 .leaf (.cut .t 139 (.cut .t 137 (.cut .a 8 .leaf (.cut .d 3 .leaf (.cut .c 4 .leaf (.cut .a 9 .leaf
    (.cut .e 2 .leaf .leaf))))) .leaf) .leaf)) .leaf)))))) .leaf)))) (.cut .c 2 .leaf (.cut .s 18 (.skipS 2)
    .leaf)))))) (.cut .t 110 (.cut .a 4 .leaf (.cut .s 21 (.cut .t 73 (.cut .c 2 .leaf (.cut .s 20 (.skipS 2)
    (.skipS 3))) (.cut .c 2 .leaf (.cut .s 20 (.skipS 2) (.skipS 3)))) (.cut .t 73 (.cut .c 2 .leaf (.cut .s 22
    (.skipS 2) (.cut .a 5 .leaf (.cut .s 23 (.cut .t 62 (.cut .t 58 (.cut .d 2 .leaf (.cut .a 6 .leaf (.cut .t 56
    (.cut .t 55 (.skipT 5) (.skipT 2)) (.cut .t 57 (.skipT 3) (.skipT 2))))) (.cut .d 2 .leaf (.cut .a 6 .leaf (.cut
    .t 60 (.cut .t 59 (.cut .c 3 .leaf (.cut .a 7 .leaf (.cut .e 2 .leaf (.cut .a 8 .leaf (.cut .d 3 (.cut .c 4
    (.cut .a 9 .leaf .leaf) .leaf) .leaf))))) (.skipT 2)) .leaf)))) .leaf) (.skipS 2))))) .leaf))) .leaf)) (.cut .s
    19 (.cut .t 110 (.cut .a 4 (.cut .s 17 (.cut .t 73 .leaf (.cut .c 2 (.cut .t 88 .leaf (.cut .d 2 (.cut .b 3
    (.cut .t 98 .leaf (.cut .t 104 (.cut .t 101 (.cut .t 99 (.skipT 3) (.cut .t 100 (.skipT 2) .leaf)) .leaf)
    .leaf)) .leaf) .leaf)) .leaf)) (.cut .t 73 (.cut .c 2 (.cut .s 18 (.skipS 2) (.cut .t 62 (.cut .b 3 (.cut .d 2
    (.cut .t 58 .leaf (.cut .t 60 .leaf (.cut .t 61 .leaf (.skipT 2)))) .leaf) .leaf) (.cut .b 3 (.cut .d 2 (.cut .t
    67 (.cut .t 64 (.cut .t 63 (.skipT 3) (.skipT 2)) .leaf) .leaf) .leaf) .leaf))) .leaf) (.cut .c 2 (.cut .s 18
    (.skipS 2) (.cut .t 88 (.cut .b 3 (.cut .d 2 .leaf (.cut .t 80 (.cut .t 76 (.cut .t 74 (.skipT 2) (.cut .t 75
    (.skipT 3) (.skipT 2))) (.cut .t 78 (.cut .t 77 (.skipT 7) (.skipT 2)) .leaf)) .leaf)) (.cut .d 2 (.cut .t 80
    (.cut .t 76 (.cut .t 74 (.skipT 2) (.cut .t 75 (.skipT 3) (.skipT 2))) (.cut .t 78 (.cut .t 77 (.skipT 7)
    (.skipT 2)) (.cut .b 4 .leaf (.cut .t 79 .leaf (.skipT 2))))) .leaf) .leaf)) (.cut .b 3 .leaf (.cut .d 2 .leaf
    (.cut .t 98 (.cut .t 93 .leaf (.cut .t 95 .leaf (.cut .b 4 (.cut .t 96 (.skipT 2) (.cut .t 97 .leaf (.skipT 2)))
    .leaf))) (.cut .t 104 (.cut .t 101 (.cut .b 4 (.cut .t 99 (.skipT 3) (.cut .t 100 (.skipT 2) .leaf)) .leaf)
    (.cut .b 4 .leaf (.cut .t 102 (.skipT 2) (.cut .t 103 (.cut .d 3 (.cut .e 2 .leaf .leaf) .leaf) (.skipT 2)))))
    (.cut .t 107 (.cut .b 4 .leaf (.cut .t 105 (.skipT 3) .leaf)) .leaf))))))) (.cut .s 18 (.skipS 2) .leaf))))
    .leaf) (.cut .a 4 (.cut .s 17 (.cut .t 222 (.cut .c 2 (.cut .t 148 (.cut .d 2 (.cut .b 3 .leaf (.cut .t 126
    .leaf (.cut .t 136 .leaf (.cut .t 142 (.cut .b 4 (.cut .t 139 .leaf (.cut .t 140 (.skipT 2) (.cut .t 141 (.skipT
    3) (.skipT 2)))) .leaf) (.cut .b 4 .leaf (.cut .t 145 .leaf (.cut .t 146 (.skipT 2) (.cut .t 147 (.skipT 3)
    (.skipT 2))))))))) .leaf) (.cut .d 2 (.cut .b 3 .leaf (.cut .t 178 (.cut .t 162 (.cut .t 155 (.cut .b 4 .leaf
    (.cut .t 151 (.cut .t 149 (.cut .b 5 (.cut .e 2 .leaf .leaf) .leaf) (.cut .t 150 (.skipT 2) (.cut .b 5 .leaf
    (.cut .e 2 .leaf .leaf)))) .leaf)) .leaf) .leaf) .leaf)) (.cut .b 3 (.cut .t 178 (.cut .t 162 (.cut .t 155 (.cut
    .t 151 .leaf (.cut .d 3 (.cut .t 153 (.cut .t 152 (.skipT 2) (.skipT 3)) .leaf) .leaf)) (.cut .t 158 (.cut .d 3
    .leaf (.cut .t 156 (.skipT 2) (.cut .t 157 .leaf (.skipT 2)))) (.cut .d 3 .leaf (.cut .t 160 (.cut .t 159
    (.skipT 3) (.skipT 2)) .leaf)))) .leaf) .leaf) .leaf))) .leaf) (.cut .c 2 (.cut .t 446 (.cut .d 2 .leaf (.cut .b
    3 .leaf (.cut .t 297 (.cut .t 254 .leaf (.cut .t 274 (.cut .b 4 (.cut .t 264 .leaf (.cut .d 3 (.cut .t 269 .leaf
    (.cut .t 271 .leaf (.cut .t 272 (.skipT 2) (.cut .t 273 (.skipT 3) (.skipT 2))))) .leaf)) .leaf) (.cut .b 4
    (.cut .t 285 (.cut .d 3 .leaf .leaf) (.cut .d 3 .leaf (.cut .t 291 (.cut .t 288 (.cut .t 286 (.skipT 2) (.cut .t
    287 (.skipT 7) (.skipT 2))) (.cut .t 289 (.skipT 17) (.cut .t 290 (.skipT 2) (.skipT 3)))) .leaf))) .leaf)))
    (.cut .t 357 (.cut .t 324 (.cut .b 4 .leaf (.cut .t 310 (.cut .d 3 (.cut .t 303 .leaf (.cut .t 306 (.cut .b 5
    (.cut .t 304 (.skipT 2) (.cut .t 305 (.skipT 5) (.skipT 2))) .leaf) (.cut .b 5 (.cut .t 308 (.cut .t 307 (.cut
    .e 2 .leaf .leaf) (.skipT 2)) .leaf) .leaf))) .leaf) (.cut .d 3 (.cut .t 317 (.cut .t 313 (.cut .b 5 .leaf (.cut
    .t 311 .leaf (.cut .t 312 (.skipT 2) (.cut .e 2 (.cut .b 6 .leaf .leaf) .leaf)))) (.cut .b 5 .leaf (.cut .t 315
    (.cut .t 314 (.skipT 2) (.skipT 3)) .leaf))) .leaf) .leaf))) (.cut .b 4 .leaf (.cut .t 340 (.cut .d 3 .leaf
    (.cut .t 332 (.cut .t 328 (.cut .b 5 (.cut .t 326 .leaf (.cut .t 327 (.skipT 3) (.skipT 2))) .leaf) (.cut .b 5
    (.cut .t 330 (.cut .t 329 (.skipT 7) (.skipT 2)) .leaf) .leaf)) (.cut .t 336 (.cut .b 5 .leaf (.cut .t 334 (.cut
    .t 333 (.skipT 3) (.skipT 2)) (.cut .t 335 (.skipT 5) (.skipT 2)))) .leaf))) .leaf))) .leaf)))) .leaf) (.cut .t
    446 .leaf (.cut .d 2 (.cut .b 3 (.cut .t 894 (.cut .t 596 (.cut .c 3 (.cut .t 510 .leaf (.cut .t 550 .leaf (.cut
    .t 572 (.cut .t 561 (.cut .t 555 .leaf (.cut .t 558 (.cut .t 556 (.skipT 2) (.cut .t 557 (.cut .e 2 .leaf .leaf)
    (.skipT 2))) .leaf)) .leaf) .leaf))) .leaf) (.cut .c 3 .leaf .leaf)) (.cut .t 1790 (.cut .c 3 .leaf (.cut .t
    1193 (.cut .t 1022 (.cut .t 954 (.cut .c 4 (.cut .t 923 .leaf (.cut .t 938 .leaf (.cut .t 946 .leaf (.cut .t 950
    .leaf (.cut .t 952 (.cut .t 951 (.skipT 3) (.skipT 2)) .leaf))))) .leaf) (.cut .c 4 .leaf (.cut .t 987 .leaf
    (.cut .t 1004 .leaf (.cut .t 1013 .leaf (.cut .t 1017 (.cut .c 5 (.cut .t 1015 .leaf (.cut .t 1016 (.skipT 2)
    (.skipT 3))) .leaf) (.cut .c 5 (.cut .t 1019 (.cut .t 1018 (.skipT 2) .leaf) .leaf) .leaf))))))) (.cut .t 1101
    (.cut .c 4 .leaf (.cut .t 1060 (.cut .t 1041 (.cut .t 1031 (.cut .t 1026 (.cut .c 5 .leaf (.cut .t 1024 (.cut .t
    1023 (.skipT 3) (.skipT 2)) (.cut .t 1025 (.skipT 5) (.skipT 2)))) .leaf) .leaf) .leaf) .leaf)) .leaf)) .leaf))
    .leaf)) .leaf) .leaf)))) (.cut .t 222 (.cut .c 2 (.cut .s 18 (.skipS 2) .leaf) (.cut .s 18 (.skipS 2) (.cut .t
    148 (.cut .b 3 (.cut .d 2 (.cut .t 126 .leaf (.cut .t 136 (.cut .c 3 (.cut .t 131 (.cut .t 128 .leaf (.cut .t
    129 (.skipT 3) (.cut .t 130 (.skipT 2) (.cut .e 2 .leaf .leaf)))) .leaf) .leaf) (.cut .c 3 .leaf (.cut .t 142
    .leaf (.cut .t 145 (.cut .t 143 (.skipT 11) (.cut .t 144 (.skipT 2) (.skipT 5))) (.cut .t 146 (.skipT 2) (.cut
    .t 147 (.skipT 3) (.skipT 2)))))))) .leaf) .leaf) (.cut .b 3 (.cut .d 2 .leaf (.cut .t 178 .leaf (.cut .t 198
    .leaf (.cut .c 3 (.cut .t 209 (.cut .t 203 .leaf (.cut .t 206 (.cut .d 3 (.cut .t 204 (.skipT 2) (.cut .t 205
    (.skipT 5) (.skipT 2))) .leaf) (.cut .d 3 .leaf .leaf))) (.cut .t 215 (.cut .t 212 (.cut .d 3 .leaf (.cut .t 210
    (.skipT 2) (.cut .t 211 .leaf (.skipT 2)))) (.cut .d 3 .leaf (.cut .t 213 (.skipT 3) .leaf))) .leaf)) .leaf))))
    (.cut .d 2 (.cut .t 178 .leaf (.cut .t 198 .leaf (.cut .c 3 (.cut .t 209 (.cut .b 4 (.cut .t 203 .leaf (.cut .t
    206 .leaf (.cut .t 207 (.skipT 3) (.cut .t 208 (.skipT 2) (.skipT 11))))) .leaf) (.cut .b 4 (.cut .t 215 (.cut
    .t 212 (.cut .t 210 (.skipT 2) .leaf) .leaf) .leaf) .leaf)) .leaf))) .leaf))))) (.cut .c 2 .leaf (.cut .s 18
    (.skipS 2) (.cut .t 446 (.cut .b 3 (.cut .d 2 .leaf (.cut .t 297 (.cut .t 254 (.cut .c 3 .leaf (.cut .t 237
    .leaf (.cut .t 245 (.cut .t 241 .leaf (.cut .d 3 (.cut .t 243 (.cut .c 4 (.cut .t 242 (.skipT 2) (.skipT 3))
    .leaf) (.cut .c 4 (.cut .t 244 (.skipT 2) (.skipT 5)) .leaf)) .leaf)) (.cut .t 249 (.cut .d 3 (.cut .t 247 (.cut
    .c 4 .leaf (.cut .t 246 (.skipT 2) (.skipT 13))) (.cut .c 4 .leaf (.cut .t 248 (.skipT 2) (.skipT 3)))) .leaf)
    (.cut .d 3 .leaf (.cut .t 251 .leaf (.cut .c 4 (.cut .t 252 (.skipT 2) (.cut .t 253 (.skipT 11) (.skipT 2)))
    .leaf))))))) (.cut .c 3 .leaf (.cut .t 274 (.cut .t 264 (.cut .t 259 (.cut .d 3 .leaf (.cut .t 256 (.cut .c 4
    .leaf (.cut .t 255 (.skipT 3) (.skipT 2))) (.cut .c 4 .leaf (.cut .t 257 (.cut .e 2 (.cut .d 4 .leaf .leaf)
    .leaf) (.cut .t 258 (.skipT 2) (.skipT 7)))))) .leaf) .leaf) .leaf))) .leaf)) (.cut .d 2 (.cut .t 297 (.cut .t
    254 (.cut .c 3 (.cut .t 237 (.cut .b 4 .leaf (.cut .t 229 (.cut .t 225 .leaf (.cut .t 227 .leaf (.cut .b 5 (.cut
    .t 228 (.skipT 2) .leaf) .leaf))) (.cut .t 233 (.cut .t 231 (.cut .b 5 (.cut .t 230 (.skipT 2) (.skipT 3))
    .leaf) (.cut .b 5 .leaf (.cut .t 232 (.skipT 2) (.cut .e 2 (.cut .b 6 .leaf .leaf) .leaf)))) (.cut .t 235 (.cut
    .b 5 .leaf (.cut .t 234 (.skipT 2) (.skipT 5))) .leaf)))) .leaf) (.cut .t 237 .leaf (.cut .b 4 (.cut .t 245
    .leaf (.cut .t 249 (.cut .t 247 .leaf (.cut .c 4 (.cut .t 248 (.skipT 2) (.skipT 3)) .leaf)) (.cut .t 251 (.cut
    .c 4 .leaf .leaf) (.cut .c 4 .leaf (.cut .t 252 (.skipT 2) (.cut .t 253 (.skipT 11) (.skipT 2))))))) .leaf)))
    (.cut .c 3 .leaf (.cut .t 274 (.cut .b 4 .leaf .leaf) (.cut .b 4 .leaf (.cut .t 285 (.cut .t 279 (.cut .t 276
    .leaf (.cut .c 4 (.cut .b 5 (.cut .t 277 .leaf (.cut .t 278 (.skipT 2) (.skipT 3))) .leaf) .leaf)) (.cut .t 282
    (.cut .c 4 (.cut .b 5 .leaf (.cut .t 280 (.skipT 2) (.cut .t 281 .leaf (.skipT 2)))) (.cut .b 5 (.cut .t 280
    (.skipT 2) (.cut .t 281 .leaf (.skipT 2))) .leaf)) (.cut .c 4 (.cut .b 5 .leaf (.cut .t 283 (.cut .e 2 .leaf
    (.cut .b 6 .leaf .leaf)) .leaf)) (.cut .b 5 (.cut .t 283 (.cut .e 2 .leaf .leaf) .leaf) .leaf)))) (.cut .t 291
    (.cut .t 288 (.cut .c 4 .leaf (.cut .b 5 .leaf (.cut .t 286 (.skipT 2) (.cut .t 287 (.skipT 7) (.skipT 2)))))
    (.cut .c 4 .leaf (.cut .b 5 .leaf (.cut .t 289 (.skipT 17) .leaf)))) .leaf)))))) .leaf) .leaf)) (.cut .b 3 .leaf
    (.cut .d 2 .leaf (.cut .t 894 (.cut .t 596 (.cut .c 3 (.cut .t 510 (.cut .b 4 (.cut .t 476 .leaf (.cut .d 3
    (.cut .t 492 .leaf (.cut .t 501 (.cut .t 496 .leaf (.cut .t 498 .leaf (.cut .t 499 .leaf (.cut .t 500 (.skipT 2)
    (.skipT 3))))) .leaf)) .leaf)) .leaf) (.cut .b 4 (.cut .t 550 (.cut .d 3 .leaf (.cut .t 529 .leaf (.cut .t 539
    (.cut .t 534 .leaf (.cut .t 536 .leaf (.cut .t 537 (.skipT 3) (.cut .t 538 (.skipT 2) (.skipT 7))))) (.cut .t
    544 (.cut .t 541 (.cut .t 540 (.skipT 2) (.cut .d 4 .leaf .leaf)) (.cut .t 542 (.skipT 2) (.cut .t 543 (.skipT
    3) (.skipT 2)))) .leaf)))) .leaf) .leaf)) .leaf) (.cut .c 3 (.cut .t 715 (.cut .b 4 .leaf (.cut .t 650 (.cut .d
    3 (.cut .t 622 .leaf (.cut .t 636 (.cut .b 5 (.cut .t 629 (.cut .t 625 .leaf (.cut .t 627 .leaf (.cut .t 628
    (.skipT 2) (.skipT 17)))) .leaf) .leaf) (.cut .b 5 .leaf .leaf))) .leaf) (.cut .d 3 (.cut .t 681 (.cut .t 665
    (.cut .b 5 .leaf (.cut .t 657 (.cut .t 653 (.cut .b 6 (.cut .t 651 (.skipT 3) (.cut .t 652 (.skipT 2) (.cut .e 2
    .leaf .leaf))) .leaf) (.cut .t 655 (.cut .b 6 .leaf .leaf) (.cut .b 6 .leaf (.cut .t 656 (.skipT 2) (.skipT
    3))))) (.cut .t 661 (.cut .t 659 (.cut .b 6 .leaf (.cut .t 658 (.skipT 2) .leaf)) .leaf) .leaf))) .leaf) .leaf)
    (.cut .t 681 .leaf (.cut .t 698 (.cut .b 5 (.cut .t 689 .leaf (.cut .t 693 (.cut .t 691 .leaf (.cut .d 4 (.cut
    .t 692 (.skipT 2) (.skipT 3)) .leaf)) (.cut .t 695 (.cut .d 4 .leaf .leaf) (.cut .t 696 (.skipT 2) (.cut .d 4
    .leaf (.cut .t 697 (.skipT 17) (.skipT 2))))))) .leaf) (.cut .b 5 .leaf .leaf)))))) (.cut .b 4 .leaf (.cut .t
    795 (.cut .d 3 .leaf (.cut .t 753 (.cut .t 734 (.cut .b 5 .leaf (.cut .t 724 (.cut .t 719 .leaf (.cut .t 721
    (.cut .b 6 (.cut .d 4 (.cut .t 720 (.skipT 2) (.skipT 7)) .leaf) .leaf) (.cut .b 6 (.cut .d 4 (.cut .t 722
    (.skipT 2) .leaf) .leaf) .leaf))) (.cut .t 729 (.cut .t 726 (.cut .b 6 (.cut .d 4 .leaf (.cut .t 725 (.skipT 5)
    (.skipT 2))) (.cut .d 4 (.cut .t 725 (.skipT 5) (.skipT 2)) .leaf)) (.cut .b 6 .leaf (.cut .d 4 (.cut .t 727
    (.cut .e 2 .leaf (.cut .b 7 .leaf .leaf)) .leaf) (.cut .t 727 .leaf (.cut .t 728 (.skipT 2) (.skipT 3))))))
    (.cut .t 731 (.cut .b 6 .leaf (.cut .d 4 .leaf (.cut .t 730 (.skipT 2) (.skipT 17)))) .leaf)))) .leaf) .leaf))
    .leaf))) (.cut .t 715 .leaf (.cut .b 4 (.cut .t 795 .leaf (.cut .d 3 (.cut .t 842 (.cut .c 4 (.cut .t 818 (.cut
    .t 806 (.cut .t 800 (.cut .t 797 .leaf (.cut .t 798 (.skipT 2) (.cut .t 799 (.skipT 17) (.skipT 2)))) .leaf)
    .leaf) .leaf) .leaf) (.cut .c 4 .leaf (.cut .t 867 (.cut .t 854 (.cut .t 848 (.cut .t 845 (.cut .c 5 (.cut .t
    843 (.skipT 3) (.cut .t 844 (.skipT 2) (.skipT 5))) .leaf) (.cut .c 5 .leaf (.cut .t 846 (.skipT 2) (.cut .t 847
    (.skipT 7) (.skipT 2))))) (.cut .t 851 (.cut .c 5 .leaf (.cut .t 849 (.skipT 3) .leaf)) .leaf)) .leaf) .leaf)))
    .leaf)) .leaf)))) (.cut .t 1790 (.cut .c 3 .leaf (.cut .t 1193 (.cut .b 4 (.cut .t 1022 (.cut .d 3 .leaf (.cut
    .t 954 (.cut .c 4 (.cut .t 923 (.cut .t 908 (.cut .t 901 .leaf (.cut .t 904 (.cut .d 4 (.cut .t 902 (.skipT 2)
    (.cut .t 903 (.skipT 3) (.skipT 2))) .leaf) (.cut .d 4 .leaf .leaf))) (.cut .t 915 (.cut .t 911 (.cut .d 4 .leaf
    (.cut .t 909 (.skipT 3) (.cut .t 910 (.skipT 2) (.cut .e 2 .leaf (.cut .d 5 .leaf .leaf))))) .leaf) .leaf))
    .leaf) .leaf) (.cut .c 4 .leaf (.cut .t 987 (.cut .t 970 (.cut .t 962 (.cut .t 958 .leaf (.cut .d 4 (.cut .c 5
    (.cut .t 960 .leaf (.cut .t 961 (.skipT 31) (.skipT 2))) .leaf) .leaf)) (.cut .t 966 (.cut .d 4 (.cut .c 5 (.cut
    .t 964 (.cut .t 963 (.skipT 3) (.skipT 2)) .leaf) .leaf) .leaf) (.cut .d 4 (.cut .c 5 .leaf (.cut .t 968 (.cut
    .t 967 .leaf (.skipT 2)) (.cut .t 969 (.skipT 3) (.skipT 2)))) (.cut .c 5 (.cut .t 968 .leaf (.cut .t 969
    (.skipT 3) (.skipT 2))) .leaf)))) (.cut .t 978 (.cut .t 974 (.cut .d 4 .leaf (.cut .c 5 .leaf .leaf)) (.cut .d 4
    .leaf (.cut .c 5 .leaf (.cut .t 976 (.cut .t 975 (.skipT 3) (.skipT 2)) (.cut .t 977 (.cut .e 2 .leaf (.cut .c 6
    .leaf (.cut .d 5 .leaf .leaf))) (.skipT 2)))))) .leaf)) .leaf)))) .leaf) (.cut .t 1022 .leaf (.cut .d 3 (.cut .t
    1101 .leaf (.cut .c 4 (.cut .t 1145 .leaf (.cut .b 5 (.cut .t 1169 .leaf (.cut .t 1181 .leaf (.cut .t 1187 (.cut
    .t 1184 (.cut .t 1182 (.skipT 2) (.cut .t 1183 (.skipT 7) (.skipT 2))) (.cut .t 1185 (.skipT 3) .leaf)) .leaf)))
    .leaf)) .leaf)) .leaf))) (.cut .b 4 .leaf (.cut .t 1432 (.cut .d 3 (.cut .t 1302 (.cut .c 4 (.cut .t 1245 (.cut
    .b 5 .leaf .leaf) (.cut .b 5 .leaf (.cut .t 1273 (.cut .t 1259 .leaf (.cut .b 6 (.cut .t 1266 .leaf (.cut .t
    1269 .leaf (.cut .t 1271 .leaf (.cut .t 1272 (.skipT 2) (.skipT 19))))) .leaf)) (.cut .t 1287 (.cut .b 6 .leaf
    (.cut .t 1280 .leaf (.cut .t 1283 .leaf (.cut .t 1285 .leaf (.cut .t 1286 (.skipT 2) (.skipT 3)))))) (.cut .b 6
    .leaf (.cut .t 1294 (.cut .t 1290 (.cut .t 1288 (.skipT 2) (.cut .t 1289 (.cut .b 7 .leaf (.cut .e 2 .leaf
    .leaf)) (.skipT 2))) .leaf) .leaf)))))) (.cut .t 1245 .leaf (.cut .b 5 (.cut .t 1273 .leaf (.cut .t 1287 .leaf
    (.cut .t 1294 (.cut .c 5 (.cut .t 1290 (.cut .t 1288 (.skipT 2) (.cut .t 1289 (.cut .e 2 .leaf .leaf) (.skipT
    2))) .leaf) .leaf) (.cut .c 5 .leaf (.cut .t 1298 (.cut .t 1296 .leaf (.cut .t 1297 .leaf (.skipT 2))) (.cut .t
    1300 (.cut .t 1299 (.skipT 3) (.skipT 2)) .leaf)))))) .leaf))) (.cut .c 4 .leaf (.cut .t 1364 (.cut .b 5 .leaf
    .leaf) (.cut .b 5 .leaf (.cut .t 1397 (.cut .t 1380 .leaf (.cut .b 6 (.cut .t 1388 .leaf (.cut .c 5 (.cut .t
    1392 (.cut .t 1390 .leaf (.cut .t 1391 (.skipT 13) (.skipT 2))) (.cut .t 1394 (.cut .t 1393 (.skipT 7) (.skipT
    2)) .leaf)) .leaf)) .leaf)) (.cut .t 1414 (.cut .b 6 (.cut .t 1405 (.cut .c 5 .leaf (.cut .t 1401 .leaf (.cut .t
    1403 .leaf (.cut .t 1404 (.skipT 2) (.skipT 5))))) (.cut .c 5 .leaf (.cut .t 1409 (.cut .t 1407 (.cut .t 1406
    (.skipT 2) (.skipT 3)) .leaf) .leaf))) (.cut .t 1405 .leaf (.cut .c 5 (.cut .t 1409 (.cut .t 1407 .leaf (.cut .t
    1408 (.skipT 2) .leaf)) (.cut .t 1411 (.cut .t 1410 (.skipT 2) (.skipT 17)) (.cut .t 1412 (.skipT 2) .leaf)))
    .leaf))) (.cut .b 6 .leaf (.cut .t 1423 (.cut .c 5 .leaf (.cut .t 1418 .leaf (.cut .t 1420 .leaf (.cut .t 1421
    (.skipT 7) (.cut .t 1422 (.skipT 2) (.cut .b 7 (.cut .c 6 .leaf (.cut .e 2 .leaf .leaf)) .leaf)))))) (.cut .c 5
    .leaf (.cut .t 1427 (.cut .t 1425 (.cut .t 1424 (.skipT 2) (.skipT 3)) (.cut .t 1426 (.skipT 2) .leaf))
    .leaf)))))))))) (.cut .t 1302 .leaf (.cut .c 4 (.cut .t 1364 .leaf (.cut .b 5 (.cut .t 1397 .leaf (.cut .t 1414
    .leaf (.cut .t 1423 .leaf (.cut .d 4 (.cut .t 1427 .leaf (.cut .t 1429 .leaf (.cut .t 1430 (.skipT 2) (.cut .t
    1431 (.skipT 3) (.skipT 2))))) .leaf)))) .leaf)) .leaf))) (.cut .d 3 .leaf (.cut .t 1591 (.cut .c 4 (.cut .t
    1507 (.cut .b 5 (.cut .t 1469 (.cut .t 1450 (.cut .t 1441 (.cut .d 4 .leaf .leaf) (.cut .d 4 .leaf (.cut .t 1445
    .leaf (.cut .t 1447 (.cut .t 1446 (.skipT 2) .leaf) (.cut .t 1448 (.skipT 2) (.cut .t 1449 (.skipT 3) (.skipT
    2))))))) .leaf) .leaf) .leaf) (.cut .b 5 .leaf (.cut .t 1548 .leaf (.cut .t 1569 (.cut .b 6 (.cut .t 1558 .leaf
    (.cut .d 4 (.cut .t 1563 (.cut .t 1560 .leaf (.cut .t 1561 (.skipT 7) (.cut .t 1562 (.skipT 2) (.skipT 3))))
    .leaf) .leaf)) .leaf) (.cut .b 6 (.cut .t 1580 (.cut .d 4 .leaf (.cut .t 1574 .leaf (.cut .t 1577 .leaf (.cut .t
    1578 (.skipT 2) (.cut .t 1579 .leaf (.skipT 2)))))) (.cut .d 4 .leaf (.cut .t 1585 (.cut .t 1582 (.cut .t 1581
    (.skipT 3) (.skipT 2)) .leaf) .leaf))) (.cut .t 1580 .leaf (.cut .d 4 (.cut .t 1585 (.cut .t 1582 (.cut .b 7
    (.cut .t 1581 (.skipT 3) (.skipT 2)) .leaf) (.cut .t 1583 (.cut .b 7 (.cut .e 2 .leaf .leaf) .leaf) (.cut .b 7
    .leaf (.cut .t 1584 (.skipT 2) (.skipT 5))))) (.cut .t 1588 (.cut .t 1586 (.skipT 2) .leaf) .leaf)) .leaf)))))))
    (.cut .t 1507 .leaf (.cut .b 5 (.cut .t 1548 .leaf (.cut .t 1569 .leaf (.cut .t 1580 .leaf (.cut .d 4 (.cut .c 5
    (.cut .t 1585 (.cut .t 1582 .leaf (.cut .t 1583 .leaf (.cut .t 1584 (.skipT 2) (.skipT 5)))) (.cut .t 1588 (.cut
    .t 1586 (.skipT 2) .leaf) .leaf)) .leaf) .leaf)))) .leaf))) (.cut .c 4 (.cut .t 1685 (.cut .b 5 .leaf (.cut .t
    1637 (.cut .t 1614 (.cut .b 6 .leaf (.cut .t 1602 (.cut .d 4 .leaf (.cut .t 1596 .leaf (.cut .t 1599 .leaf (.cut
    .t 1600 (.skipT 2) (.cut .b 7 (.cut .t 1601 .leaf (.skipT 2)) .leaf))))) (.cut .d 4 .leaf (.cut .t 1608 (.cut .t
    1605 (.cut .t 1603 (.skipT 7) (.cut .b 7 .leaf (.cut .t 1604 (.skipT 2) (.skipT 3)))) (.cut .t 1606 (.skipT 2)
    (.cut .b 7 .leaf (.cut .t 1607 (.cut .d 5 .leaf (.cut .e 2 .leaf (.cut .b 8 .leaf .leaf))) (.skipT 2)))))
    .leaf)))) .leaf) .leaf)) .leaf) (.cut .t 1685 (.cut .b 5 (.cut .t 1637 (.cut .t 1614 (.cut .t 1602 (.cut .d 4
    (.cut .c 5 .leaf (.cut .t 1596 .leaf (.cut .t 1599 .leaf (.cut .t 1600 (.skipT 2) (.cut .t 1601 (.cut .c 6 (.cut
    .e 2 .leaf .leaf) .leaf) (.skipT 2)))))) .leaf) (.cut .d 4 (.cut .c 5 .leaf (.cut .t 1608 (.cut .t 1605 (.cut .t
    1603 (.skipT 7) .leaf) .leaf) .leaf)) (.cut .c 5 (.cut .t 1608 (.cut .t 1605 (.cut .t 1603 (.skipT 7) (.cut .t
    1604 (.skipT 2) (.skipT 3))) (.cut .t 1606 (.skipT 2) .leaf)) .leaf) .leaf))) (.cut .t 1625 (.cut .d 4 .leaf
    (.cut .c 5 .leaf (.cut .t 1619 .leaf (.cut .t 1622 (.cut .t 1620 (.skipT 2) (.cut .t 1621 (.cut .c 6 (.cut .d 5
    (.cut .e 2 .leaf .leaf) .leaf) .leaf) (.skipT 2))) (.cut .t 1623 (.skipT 3) (.cut .t 1624 (.skipT 2) (.skipT
    5))))))) .leaf)) .leaf) .leaf) (.cut .b 5 .leaf (.cut .t 1736 .leaf (.cut .t 1763 (.cut .b 6 (.cut .t 1749 (.cut
    .d 4 (.cut .c 5 (.cut .t 1742 .leaf (.cut .t 1745 .leaf (.cut .t 1747 (.cut .t 1746 (.skipT 2) (.cut .e 2 .leaf
    .leaf)) .leaf))) .leaf) .leaf) (.cut .d 4 (.cut .c 5 .leaf .leaf) .leaf)) .leaf) (.cut .b 6 (.cut .t 1776 (.cut
    .d 4 (.cut .c 5 .leaf (.cut .t 1769 (.cut .t 1766 (.cut .t 1764 (.skipT 2) (.cut .t 1765 (.skipT 5) (.skipT 2)))
    (.cut .t 1767 (.skipT 3) (.cut .t 1768 (.skipT 2) (.skipT 29)))) .leaf)) (.cut .c 5 (.cut .t 1769 .leaf (.cut .t
    1772 (.cut .t 1770 (.skipT 2) (.cut .t 1771 (.skipT 7) (.skipT 2))) .leaf)) .leaf)) (.cut .d 4 .leaf (.cut .c 5
    .leaf (.cut .t 1783 .leaf (.cut .t 1786 .leaf (.cut .t 1788 .leaf (.cut .t 1789 .leaf (.skipT 2)))))))) (.cut .t
    1776 (.cut .d 4 (.cut .c 5 (.cut .t 1769 .leaf (.cut .t 1772 (.cut .b 7 (.cut .t 1770 (.skipT 2) (.cut .t 1771
    (.skipT 7) (.skipT 2))) .leaf) (.cut .t 1774 (.cut .b 7 (.cut .t 1773 (.skipT 3) (.skipT 2)) .leaf) (.cut .b 7
    .leaf (.cut .t 1775 (.skipT 5) (.skipT 2)))))) .leaf) .leaf) (.cut .d 4 (.cut .c 5 (.cut .t 1783 (.cut .t 1779
    (.cut .b 7 .leaf (.cut .t 1777 (.cut .e 2 .leaf .leaf) .leaf)) .leaf) .leaf) .leaf) .leaf)))))))))))))) (.cut .c
    3 .leaf (.cut .t 3582 (.cut .b 4 .leaf (.cut .t 2388 (.cut .d 3 .leaf (.cut .t 2046 (.cut .c 4 .leaf (.cut .t
    1910 (.cut .b 5 .leaf (.cut .t 1848 (.cut .t 1819 (.cut .b 6 (.cut .t 1804 (.cut .d 4 .leaf (.cut .c 5 .leaf
    (.cut .t 1797 (.cut .t 1793 (.cut .t 1791 (.skipT 3) (.cut .t 1792 (.skipT 2) (.skipT 11))) (.cut .t 1795 (.cut
    .t 1794 (.skipT 2) (.skipT 5)) .leaf)) .leaf))) .leaf) (.cut .t 1804 (.cut .d 4 (.cut .c 5 .leaf (.cut .t 1797
    (.cut .t 1793 (.cut .b 7 (.cut .t 1791 (.skipT 3) (.cut .t 1792 (.skipT 2) (.skipT 11))) .leaf) (.cut .t 1795
    (.cut .b 7 (.cut .t 1794 (.skipT 2) (.skipT 5)) (.cut .t 1794 (.skipT 2) (.skipT 5))) (.cut .b 7 .leaf (.cut .t
    1796 (.skipT 2) (.skipT 3))))) (.cut .t 1800 (.cut .b 7 .leaf (.cut .t 1798 (.skipT 2) (.cut .t 1799 (.skipT 7)
    (.skipT 2)))) .leaf))) (.cut .c 5 (.cut .t 1797 (.cut .t 1793 .leaf (.cut .t 1795 .leaf (.cut .b 7 (.cut .t 1796
    (.skipT 2) (.skipT 3)) .leaf))) (.cut .t 1800 (.cut .b 7 (.cut .t 1798 (.skipT 2) (.cut .t 1799 (.skipT 7)
    (.skipT 2))) (.cut .t 1798 (.skipT 2) (.cut .t 1799 (.skipT 7) (.skipT 2)))) (.cut .t 1802 (.cut .b 7 .leaf
    (.cut .t 1801 (.cut .d 5 (.cut .e 2 (.cut .b 8 .leaf .leaf) .leaf) .leaf) (.skipT 2))) (.cut .b 7 .leaf (.cut .t
    1803 (.skipT 3) (.skipT 2)))))) .leaf)) (.cut .d 4 .leaf (.cut .c 5 .leaf (.cut .t 1811 .leaf (.cut .t 1815
    .leaf (.cut .t 1817 (.cut .b 7 (.cut .t 1816 (.skipT 2) (.skipT 23)) .leaf) (.cut .b 7 (.cut .t 1818 (.skipT 2)
    (.skipT 17)) .leaf)))))))) (.cut .b 6 .leaf (.cut .t 1833 (.cut .d 4 .leaf (.cut .c 5 .leaf (.cut .t 1826 (.cut
    .t 1822 (.cut .b 7 (.cut .t 1820 (.skipT 2) (.cut .t 1821 (.skipT 3) (.skipT 2))) (.cut .t 1820 (.skipT 2) (.cut
    .t 1821 (.skipT 3) (.skipT 2)))) (.cut .t 1824 (.cut .b 7 .leaf (.cut .t 1823 (.cut .c 6 (.cut .d 5 .leaf (.cut
    .e 2 .leaf .leaf)) (.cut .d 5 (.cut .e 2 (.cut .b 8 .leaf .leaf) .leaf) .leaf)) (.skipT 2))) (.cut .b 7 .leaf
    (.cut .t 1825 (.skipT 5) (.skipT 2))))) .leaf))) .leaf))) .leaf)) .leaf)) .leaf)) .leaf)) .leaf))))))))))) (.cut
    .s 17 .leaf (.cut .t 222 (.cut .c 2 (.cut .s 18 (.skipS 2) (.cut .a 5 (.cut .t 148 .leaf (.cut .b 3 (.cut .d 2
    (.cut .t 178 .leaf (.cut .t 198 .leaf (.cut .t 209 (.cut .t 203 .leaf (.cut .t 206 (.cut .t 204 (.skipT 2) (.cut
    .t 205 (.skipT 5) (.skipT 2))) .leaf)) .leaf))) .leaf) .leaf)) .leaf)) .leaf) (.cut .c 2 (.cut .s 18 (.skipS 2)
    (.cut .a 5 (.cut .t 446 (.cut .b 3 (.cut .d 2 .leaf .leaf) .leaf) (.cut .b 3 (.cut .d 2 .leaf (.cut .t 894 (.cut
    .t 596 (.cut .t 510 (.cut .t 476 (.cut .d 3 (.cut .t 461 .leaf (.cut .t 468 .leaf (.cut .t 472 .leaf (.cut .t
    474 .leaf (.cut .t 475 (.skipT 5) (.skipT 2)))))) .leaf) (.cut .d 3 (.cut .t 492 (.cut .t 484 (.cut .t 480 (.cut
    .t 478 (.cut .t 477 (.skipT 3) (.skipT 2)) .leaf) .leaf) .leaf) .leaf) .leaf)) (.cut .t 550 (.cut .d 3 .leaf
    (.cut .t 529 (.cut .t 519 (.cut .t 514 (.cut .t 512 (.cut .t 511 (.skipT 7) (.skipT 2)) (.cut .t 513 (.skipT 3)
    (.skipT 2))) (.cut .t 516 (.cut .t 515 (.skipT 5) (.skipT 2)) .leaf)) .leaf) .leaf)) .leaf)) .leaf) .leaf))
    (.cut .d 2 (.cut .t 894 (.cut .t 596 (.cut .t 510 (.cut .b 4 (.cut .t 476 .leaf (.cut .t 492 .leaf (.cut .t 501
    (.cut .t 496 .leaf (.cut .t 498 (.cut .t 497 (.skipT 7) (.skipT 2)) (.cut .t 499 (.cut .e 2 .leaf .leaf)
    .leaf))) .leaf))) .leaf) (.cut .b 4 .leaf .leaf)) (.cut .t 715 (.cut .b 4 .leaf (.cut .t 650 (.cut .t 622 .leaf
    (.cut .t 636 (.cut .b 5 (.cut .t 629 (.cut .t 625 .leaf (.cut .t 627 (.cut .t 626 (.skipT 2) (.skipT 3)) .leaf))
    .leaf) .leaf) (.cut .b 5 .leaf (.cut .t 643 .leaf (.cut .t 646 .leaf (.cut .t 648 .leaf (.cut .b 6 (.cut .t 649
    (.skipT 11) (.skipT 2)) .leaf))))))) (.cut .t 681 (.cut .t 665 (.cut .b 5 .leaf (.cut .t 657 (.cut .t 653 (.cut
    .b 6 .leaf (.cut .t 651 (.skipT 3) (.cut .t 652 (.skipT 2) .leaf))) (.cut .t 655 (.cut .b 6 .leaf (.cut .t 654
    (.skipT 2) (.skipT 5))) .leaf)) .leaf)) .leaf) .leaf))) .leaf)) .leaf) .leaf))) (.cut .t 446 .leaf (.cut .b 3
    (.cut .d 2 (.cut .t 894 (.cut .a 6 (.cut .t 596 .leaf (.cut .t 715 .leaf (.cut .t 795 .leaf (.cut .t 842 (.cut
    .t 818 .leaf (.cut .t 830 (.cut .t 824 .leaf (.cut .t 827 .leaf (.cut .t 828 (.skipT 2) (.cut .t 829 .leaf
    (.skipT 2))))) (.cut .t 836 (.cut .t 833 (.cut .t 831 (.skipT 3) .leaf) .leaf) .leaf))) .leaf)))) .leaf) (.cut
    .a 6 .leaf .leaf)) .leaf) .leaf)))) .leaf))))) (.cut .t 110 (.cut .a 4 (.cut .s 21 (.cut .t 73 (.cut .c 2 (.cut
    .s 20 (.skipS 2) (.skipS 3)) (.cut .s 20 (.skipS 2) (.skipS 3))) (.cut .c 2 (.cut .s 20 (.skipS 2) (.skipS 3))
    (.cut .s 20 (.skipS 2) (.skipS 3)))) (.cut .t 73 (.cut .c 2 (.cut .s 22 (.skipS 2) .leaf) (.cut .s 22 (.skipS 2)
    (.cut .s 23 (.cut .t 62 (.cut .b 3 (.cut .t 58 .leaf (.cut .d 2 (.cut .t 60 (.cut .t 59 .leaf (.skipT 2)) (.cut
    .c 3 (.cut .t 61 (.cut .e 2 .leaf .leaf) (.skipT 2)) .leaf)) .leaf)) .leaf) (.cut .b 3 (.cut .t 67 (.cut .d 2
    (.cut .t 64 (.cut .c 3 .leaf (.cut .t 63 (.skipT 3) (.skipT 2))) (.cut .t 65 (.skipT 5) .leaf)) .leaf) (.cut .d
    2 .leaf (.cut .t 70 (.cut .t 68 (.skipT 2) (.cut .c 3 (.cut .t 69 (.skipT 3) (.skipT 2)) .leaf)) (.cut .c 3
    .leaf (.cut .t 71 .leaf (.cut .t 72 (.skipT 2) (.cut .e 2 (.cut .d 3 (.cut .c 4 .leaf .leaf) .leaf) .leaf)))))))
    (.cut .t 67 .leaf (.cut .d 2 (.cut .t 70 .leaf (.cut .c 3 (.cut .t 71 .leaf (.cut .t 72 (.skipT 2) .leaf))
    .leaf)) .leaf)))) (.skipS 2)))) (.cut .c 2 .leaf (.cut .s 22 (.skipS 2) (.cut .s 23 (.cut .t 88 (.cut .b 3 (.cut
    .t 80 (.cut .d 2 .leaf (.cut .t 76 (.cut .c 3 .leaf (.cut .t 74 (.skipT 2) .leaf)) .leaf)) .leaf) (.cut .t 80
    (.cut .d 2 (.cut .t 76 (.cut .c 3 (.cut .t 74 (.skipT 2) (.cut .t 75 (.skipT 3) (.skipT 2))) .leaf) (.cut .c 3
    (.cut .t 78 (.cut .t 77 (.skipT 7) (.skipT 2)) .leaf) (.cut .t 78 (.cut .t 77 (.skipT 7) (.skipT 2)) (.cut .b 4
    (.cut .t 79 (.cut .e 2 .leaf .leaf) (.skipT 2)) (.cut .t 79 .leaf (.skipT 2)))))) .leaf) (.cut .d 2 (.cut .t 84
    (.cut .c 3 .leaf (.cut .t 82 (.cut .b 4 .leaf (.cut .t 81 (.skipT 3) (.skipT 2))) .leaf)) .leaf) (.cut .t 84
    .leaf (.cut .c 3 (.cut .t 86 (.cut .b 4 (.cut .t 85 (.skipT 5) (.skipT 2)) .leaf) (.cut .b 4 (.cut .t 87 (.skipT
    3) (.skipT 2)) .leaf)) .leaf))))) (.cut .b 3 .leaf (.cut .t 98 (.cut .d 2 .leaf (.cut .t 93 (.cut .c 3 (.cut .t
    90 (.cut .b 4 .leaf (.cut .t 89 .leaf (.skipT 2))) (.cut .b 4 .leaf (.cut .t 91 (.skipT 7) .leaf))) (.cut .t 90
    .leaf (.cut .b 4 (.cut .t 91 (.skipT 7) (.cut .t 92 (.skipT 2) (.skipT 3))) .leaf))) (.cut .c 3 .leaf (.cut .t
    95 (.cut .b 4 (.cut .t 94 (.skipT 2) (.skipT 5)) (.cut .t 94 (.skipT 2) (.skipT 5))) (.cut .b 4 .leaf (.cut .t
    96 (.skipT 2) (.cut .t 97 (.cut .e 2 (.cut .d 3 (.cut .c 4 .leaf (.cut .b 5 .leaf (.cut .b 6 .leaf (.cut .c 5
    .leaf .leaf)))) (.cut .c 4 (.cut .b 5 .leaf .leaf) .leaf)) (.cut .d 3 (.cut .c 4 (.cut .b 5 .leaf .leaf) .leaf)
    .leaf)) (.skipT 2)))))))) .leaf))) (.skipS 2)))))) (.cut .s 21 (.cut .t 73 .leaf (.cut .c 2 (.cut .s 20 (.skipS
    2) (.skipS 3)) .leaf)) (.cut .t 73 (.cut .c 2 (.cut .s 22 (.skipS 2) (.cut .a 5 (.cut .s 23 (.cut .t 62 .leaf
    (.cut .b 3 (.cut .t 67 .leaf (.cut .d 2 (.cut .t 70 .leaf (.cut .t 71 .leaf (.cut .t 72 (.skipT 2) .leaf)))
    .leaf)) .leaf)) (.skipS 2)) .leaf)) .leaf) (.cut .c 2 (.cut .s 22 (.skipS 2) (.cut .a 5 (.cut .s 23 (.cut .t 88
    (.cut .b 3 (.cut .t 80 (.cut .d 2 (.cut .t 76 (.cut .t 74 (.skipT 2) .leaf) .leaf) .leaf) (.cut .d 2 .leaf (.cut
    .t 84 .leaf (.cut .t 86 (.cut .t 85 (.skipT 5) (.skipT 2)) (.cut .t 87 (.skipT 3) (.skipT 2)))))) .leaf) (.cut
    .b 3 .leaf (.cut .t 98 (.cut .d 2 (.cut .t 93 (.cut .t 90 .leaf (.cut .b 4 (.cut .t 91 (.skipT 7) (.cut .t 92
    (.skipT 2) (.skipT 3))) .leaf)) (.cut .t 95 (.cut .b 4 (.cut .t 94 (.skipT 2) (.skipT 5)) .leaf) (.cut .b 4
    .leaf (.cut .t 96 (.skipT 2) (.cut .t 97 (.cut .e 2 (.cut .b 5 .leaf .leaf) .leaf) (.skipT 2)))))) .leaf) (.cut
    .d 2 .leaf .leaf)))) (.skipS 2)) (.cut .s 23 (.cut .t 88 .leaf (.cut .b 3 (.cut .t 98 .leaf (.cut .d 2 (.cut .a
    6 (.cut .t 104 (.cut .t 101 (.cut .t 99 (.skipT 3) (.cut .t 100 (.skipT 2) (.cut .e 2 .leaf .leaf))) .leaf)
    .leaf) .leaf) .leaf)) .leaf)) (.skipS 2)))) .leaf)))) (.cut .a 4 (.cut .s 21 (.cut .t 222 (.cut .c 2 .leaf (.cut
    .s 20 (.skipS 2) (.skipS 3))) (.cut .c 2 .leaf (.cut .s 20 (.skipS 2) (.skipS 3)))) (.cut .t 222 (.cut .c 2
    .leaf (.cut .s 22 (.skipS 2) .leaf)) .leaf)) (.cut .s 21 (.cut .t 222 (.cut .c 2 (.cut .s 20 (.skipS 2) (.skipS
    3)) .leaf) (.cut .c 2 (.cut .s 20 (.skipS 2) (.skipS 3)) (.cut .s 20 (.skipS 2) (.skipS 3)))) (.cut .t 222 (.cut
    .c 2 (.cut .s 22 (.skipS 2) (.cut .a 5 (.cut .s 23 (.cut .t 148 (.cut .b 3 .leaf (.cut .t 126 (.cut .d 2 .leaf
    (.cut .t 118 (.cut .t 114 (.cut .b 4 (.cut .t 112 .leaf (.cut .t 113 .leaf (.skipT 2))) .leaf) (.cut .b 4 (.cut
    .t 116 (.cut .t 115 (.skipT 5) (.skipT 2)) .leaf) (.cut .t 116 .leaf (.cut .t 117 (.skipT 3) (.skipT 2)))))
    (.cut .t 122 (.cut .b 4 .leaf (.cut .t 120 (.cut .t 119 (.skipT 7) (.skipT 2)) (.cut .t 121 (.skipT 11) (.skipT
    2)))) .leaf))) .leaf)) .leaf) (.skipS 2)) (.cut .s 23 (.cut .t 148 (.cut .b 3 (.cut .t 126 (.cut .d 2 (.cut .a 6
    .leaf (.cut .t 118 (.cut .t 114 (.cut .a 7 (.cut .t 112 .leaf (.cut .t 113 .leaf (.skipT 2))) .leaf) (.cut .a 7
    (.cut .t 116 (.cut .t 115 (.skipT 5) (.skipT 2)) .leaf) .leaf)) (.cut .a 7 .leaf (.cut .t 122 (.cut .t 120 (.cut
    .t 119 (.skipT 7) (.skipT 2)) (.cut .a 8 (.cut .t 121 (.skipT 11) (.skipT 2)) (.cut .t 121 (.skipT 11) (.skipT
    2)))) (.cut .t 124 (.cut .a 8 .leaf (.cut .t 123 (.skipT 3) (.skipT 2))) .leaf))))) (.cut .a 6 (.cut .t 118
    .leaf (.cut .t 122 .leaf (.cut .t 124 (.cut .t 123 (.skipT 3) (.skipT 2)) (.cut .t 125 (.skipT 5) (.skipT 2)))))
    .leaf)) (.cut .d 2 .leaf (.cut .a 6 .leaf (.cut .t 136 .leaf (.cut .t 142 .leaf (.cut .a 7 (.cut .t 145 .leaf
    (.cut .t 146 (.skipT 2) (.cut .t 147 (.skipT 3) (.skipT 2)))) .leaf)))))) (.cut .t 126 .leaf (.cut .d 2 (.cut .a
    6 (.cut .t 136 .leaf (.cut .t 142 (.cut .b 4 (.cut .t 139 .leaf (.cut .t 140 (.skipT 2) (.cut .t 141 (.skipT 3)
    (.skipT 2)))) .leaf) (.cut .b 4 .leaf .leaf))) .leaf) .leaf))) (.cut .b 3 (.cut .t 178 (.cut .d 2 .leaf (.cut .a
    6 .leaf (.cut .t 162 (.cut .t 155 (.cut .a 7 (.cut .t 151 (.cut .t 149 (.cut .d 3 .leaf (.cut .e 2 .leaf .leaf))
    (.cut .t 150 (.skipT 2) .leaf)) .leaf) .leaf) (.cut .a 7 .leaf (.cut .t 158 (.cut .a 8 (.cut .t 156 (.skipT 2)
    (.cut .t 157 (.cut .d 3 (.cut .e 2 .leaf .leaf) .leaf) (.skipT 2))) .leaf) (.cut .a 8 (.cut .t 160 (.cut .t 159
    (.skipT 3) (.skipT 2)) .leaf) (.cut .t 160 (.cut .t 159 (.skipT 3) (.skipT 2)) (.cut .t 161 (.skipT 7) (.skipT
    2))))))) (.cut .a 7 .leaf (.cut .t 170 (.cut .t 166 (.cut .a 8 .leaf (.cut .t 164 (.cut .t 163 (.cut .d 3 .leaf
    (.cut .a 9 (.cut .e 2 .leaf .leaf) .leaf)) (.skipT 2)) .leaf)) .leaf) .leaf))))) .leaf) (.cut .t 178 (.cut .d 2
    (.cut .a 6 (.cut .t 162 (.cut .t 155 (.cut .b 4 .leaf (.cut .t 151 (.cut .t 149 .leaf (.cut .t 150 (.skipT 2)
    (.cut .b 5 (.cut .e 2 .leaf .leaf) .leaf))) (.cut .t 153 (.cut .t 152 (.skipT 2) (.skipT 3)) .leaf))) .leaf)
    .leaf) (.cut .t 162 .leaf (.cut .a 7 (.cut .t 170 .leaf (.cut .b 4 (.cut .t 174 (.cut .t 172 (.cut .t 171
    (.skipT 3) (.skipT 2)) .leaf) .leaf) .leaf)) .leaf))) .leaf) (.cut .d 2 (.cut .a 6 .leaf (.cut .t 198 (.cut .a 7
    (.cut .t 188 (.cut .b 4 .leaf (.cut .t 183 .leaf (.cut .t 185 (.cut .t 184 (.skipT 2) (.skipT 5)) (.cut .t 186
    (.skipT 2) (.cut .t 187 (.skipT 11) (.skipT 2)))))) .leaf) (.cut .t 188 (.cut .b 4 (.cut .t 183 .leaf (.cut .a 8
    (.cut .t 185 (.cut .t 184 (.skipT 2) (.skipT 5)) .leaf) .leaf)) .leaf) (.cut .b 4 (.cut .t 193 (.cut .a 8 .leaf
    (.cut .t 190 (.cut .t 189 (.skipT 3) (.skipT 2)) (.cut .t 191 (.cut .a 9 .leaf .leaf) (.cut .t 192 (.skipT 2)
    .leaf)))) .leaf) .leaf))) (.cut .a 7 .leaf (.cut .t 209 (.cut .b 4 .leaf (.cut .t 203 (.cut .a 8 (.cut .t 200
    (.cut .t 199 .leaf (.skipT 2)) (.cut .t 201 (.skipT 3) (.cut .t 202 (.skipT 2) (.skipT 7)))) .leaf) (.cut .a 8
    .leaf (.cut .t 206 (.cut .t 204 (.skipT 2) (.cut .t 205 (.skipT 5) (.skipT 2))) (.cut .t 207 (.skipT 3) (.cut .t
    208 (.skipT 2) (.skipT 11))))))) (.cut .b 4 .leaf (.cut .t 215 (.cut .a 8 .leaf (.cut .t 212 (.cut .t 210
    (.skipT 2) (.cut .b 5 .leaf (.cut .a 9 .leaf (.cut .t 211 (.cut .a 10 (.cut .e 2 .leaf (.cut .b 6 .leaf .leaf))
    (.cut .e 2 (.cut .b 6 .leaf (.cut .a 11 .leaf .leaf)) .leaf)) (.skipT 2))))) .leaf)) .leaf)))))) (.cut .a 6
    (.cut .t 198 (.cut .t 188 .leaf (.cut .b 4 (.cut .t 193 .leaf (.cut .t 195 (.cut .d 3 (.cut .t 194 (.skipT 2)
    (.skipT 3)) .leaf) (.cut .t 196 (.skipT 2) (.cut .d 3 .leaf (.cut .t 197 .leaf (.skipT 2)))))) .leaf)) (.cut .t
    209 (.cut .b 4 .leaf .leaf) (.cut .b 4 .leaf (.cut .t 215 (.cut .t 212 (.cut .t 210 (.skipT 2) (.cut .d 3 (.cut
    .b 5 (.cut .t 211 (.cut .e 2 .leaf .leaf) (.skipT 2)) .leaf) .leaf)) (.cut .t 213 (.skipT 3) (.cut .d 3 (.cut .b
    5 .leaf (.cut .t 214 (.skipT 2) (.skipT 5))) (.cut .b 5 (.cut .t 214 (.skipT 2) (.skipT 5)) .leaf)))) (.cut .t
    218 (.cut .d 3 .leaf (.cut .t 216 (.skipT 2) (.cut .b 5 .leaf (.cut .t 217 (.skipT 7) (.skipT 2))))) .leaf)))))
    .leaf))))) (.skipS 2)))) (.cut .s 22 (.skipS 2) (.cut .a 5 (.cut .s 23 (.cut .t 148 .leaf (.cut .b 3 (.cut .t
    178 .leaf (.cut .d 2 (.cut .t 198 (.cut .c 3 (.cut .t 188 (.cut .t 183 .leaf (.cut .t 185 (.cut .t 184 (.skipT
    2) (.skipT 5)) (.cut .t 186 (.skipT 2) .leaf))) .leaf) .leaf) (.cut .c 3 .leaf (.cut .t 209 .leaf (.cut .t 215
    (.cut .t 212 .leaf (.cut .t 213 (.skipT 3) (.cut .c 4 (.cut .t 214 (.skipT 2) (.skipT 5)) .leaf))) (.cut .t 218
    (.cut .t 216 (.skipT 2) (.cut .c 4 .leaf .leaf)) (.cut .t 220 (.cut .c 4 .leaf (.cut .t 219 (.skipT 3) (.skipT
    2))) .leaf)))))) .leaf)) .leaf)) (.skipS 2)) (.cut .s 23 .leaf (.skipS 2))))) (.cut .c 2 (.cut .s 22 (.skipS 2)
    (.cut .a 5 .leaf (.cut .s 23 (.cut .t 446 (.cut .b 3 .leaf (.cut .t 297 (.cut .d 2 .leaf (.cut .a 6 .leaf (.cut
    .t 254 (.cut .a 7 (.cut .t 237 .leaf (.cut .b 4 (.cut .t 245 .leaf (.cut .t 249 .leaf (.cut .t 251 .leaf (.cut
    .d 3 (.cut .t 252 (.skipT 2) (.cut .t 253 (.skipT 11) (.skipT 2))) .leaf)))) .leaf)) .leaf) (.cut .a 7 (.cut .t
    274 (.cut .b 4 (.cut .t 264 (.cut .t 259 (.cut .t 256 (.cut .d 3 (.cut .t 255 (.skipT 3) (.skipT 2)) .leaf)
    (.cut .d 3 .leaf (.cut .t 257 .leaf (.cut .t 258 (.skipT 2) (.skipT 7))))) (.cut .t 261 (.cut .d 3 .leaf (.cut
    .t 260 (.skipT 2) (.skipT 3))) .leaf)) .leaf) .leaf) (.cut .b 4 .leaf (.cut .t 285 (.cut .t 279 .leaf (.cut .t
    282 .leaf (.cut .d 3 (.cut .b 5 (.cut .t 283 .leaf (.cut .t 284 (.skipT 2) (.skipT 3))) .leaf) .leaf))) (.cut .t
    291 (.cut .d 3 (.cut .t 288 (.cut .b 5 .leaf (.cut .t 286 (.skipT 2) (.cut .t 287 (.skipT 7) (.skipT 2)))) (.cut
    .b 5 .leaf (.cut .t 289 (.skipT 17) (.cut .t 290 (.skipT 2) (.skipT 3))))) (.cut .t 288 .leaf (.cut .b 5 (.cut
    .t 289 (.skipT 17) (.cut .t 290 (.skipT 2) (.skipT 3))) .leaf))) (.cut .d 3 .leaf (.cut .t 294 (.cut .b 5 (.cut
    .t 292 (.skipT 2) .leaf) .leaf) (.cut .b 5 .leaf (.cut .t 295 (.skipT 5) (.cut .t 296 (.skipT 2) (.skipT
    3)))))))))) (.cut .t 274 .leaf (.cut .b 4 (.cut .t 285 (.cut .a 8 (.cut .t 279 .leaf (.cut .t 282 .leaf (.cut .d
    3 (.cut .t 283 .leaf (.cut .t 284 (.skipT 2) (.skipT 3))) .leaf))) .leaf) (.cut .a 8 (.cut .t 291 (.cut .d 3
    .leaf (.cut .t 288 .leaf (.cut .t 289 (.skipT 17) (.cut .t 290 (.skipT 2) (.skipT 3))))) .leaf) (.cut .t 291
    .leaf (.cut .d 3 (.cut .t 294 .leaf (.cut .a 9 (.cut .t 295 (.skipT 5) (.cut .t 296 (.skipT 2) (.skipT 3)))
    .leaf)) .leaf)))) .leaf)))))) (.cut .d 2 .leaf (.cut .a 6 .leaf (.cut .t 357 (.cut .a 7 (.cut .t 324 (.cut .b 4
    .leaf (.cut .t 310 (.cut .t 303 (.cut .d 3 .leaf (.cut .t 300 (.cut .b 5 .leaf (.cut .t 298 (.skipT 2) .leaf))
    .leaf)) .leaf) .leaf)) .leaf) (.cut .t 324 (.cut .b 4 (.cut .t 310 (.cut .a 8 .leaf (.cut .t 303 (.cut .d 3
    (.cut .t 300 (.cut .a 9 .leaf (.cut .t 298 (.skipT 2) (.cut .t 299 (.skipT 13) (.skipT 2)))) (.cut .a 9 .leaf
    (.cut .t 301 (.skipT 7) (.cut .t 302 (.skipT 2) (.skipT 3))))) (.cut .t 300 .leaf (.cut .a 9 (.cut .t 301
    (.skipT 7) (.cut .t 302 (.skipT 2) (.skipT 3))) .leaf))) (.cut .d 3 .leaf (.cut .t 306 (.cut .a 9 .leaf (.cut .t
    304 (.skipT 2) (.cut .t 305 (.skipT 5) (.skipT 2)))) (.cut .a 9 .leaf (.cut .t 308 (.cut .t 307 (.cut .a 10
    (.cut .e 2 (.cut .d 4 .leaf .leaf) .leaf) .leaf) (.skipT 2)) (.cut .t 309 (.skipT 3) (.skipT 2)))))))) .leaf)
    (.cut .t 310 .leaf (.cut .a 8 (.cut .t 317 .leaf (.cut .d 3 (.cut .t 320 .leaf (.cut .b 5 (.cut .t 322 (.cut .t
    321 (.skipT 3) (.skipT 2)) .leaf) .leaf)) .leaf)) .leaf))) (.cut .b 4 .leaf (.cut .t 340 (.cut .a 8 (.cut .t 332
    (.cut .d 3 (.cut .t 328 (.cut .b 5 .leaf (.cut .t 326 .leaf (.cut .t 327 (.skipT 3) (.skipT 2)))) (.cut .b 5
    .leaf (.cut .t 330 (.cut .t 329 (.skipT 7) (.skipT 2)) .leaf))) (.cut .t 328 .leaf (.cut .b 5 (.cut .t 330 (.cut
    .t 329 (.skipT 7) (.skipT 2)) (.cut .t 331 (.cut .e 2 .leaf (.cut .d 4 .leaf .leaf)) (.skipT 2))) .leaf))) (.cut
    .d 3 .leaf (.cut .t 336 (.cut .b 5 .leaf (.cut .t 334 .leaf (.cut .t 335 (.skipT 5) (.skipT 2)))) (.cut .b 5
    .leaf (.cut .t 338 (.cut .t 337 (.cut .b 6 (.cut .e 2 .leaf .leaf) .leaf) (.skipT 2)) .leaf))))) (.cut .t 332
    .leaf (.cut .d 3 (.cut .t 336 (.cut .b 5 (.cut .a 9 (.cut .t 334 .leaf (.cut .t 335 (.skipT 5) (.skipT 2)))
    .leaf) .leaf) (.cut .b 5 (.cut .a 9 .leaf .leaf) .leaf)) .leaf))) (.cut .a 8 .leaf (.cut .t 348 (.cut .d 3 (.cut
    .t 344 (.cut .b 5 (.cut .a 9 .leaf (.cut .t 342 (.cut .t 341 (.skipT 11) (.skipT 2)) (.cut .t 343 (.skipT 7)
    (.skipT 2)))) (.cut .a 9 (.cut .t 342 (.cut .t 341 (.skipT 11) (.skipT 2)) (.cut .t 343 (.skipT 7) (.skipT 2)))
    .leaf)) (.cut .b 5 .leaf (.cut .a 9 .leaf (.cut .t 346 .leaf (.cut .t 347 .leaf (.skipT 2)))))) (.cut .t 344
    .leaf (.cut .b 5 (.cut .a 9 (.cut .t 346 (.cut .t 345 (.skipT 3) (.skipT 2)) .leaf) .leaf) .leaf))) (.cut .d 3
    (.cut .t 352 (.cut .b 5 .leaf (.cut .a 9 .leaf (.cut .t 350 (.cut .t 349 (.cut .a 10 (.cut .b 6 .leaf (.cut .e 2
    (.cut .b 7 .leaf .leaf) .leaf)) .leaf) (.skipT 2)) (.cut .t 351 (.skipT 3) (.skipT 2))))) .leaf) (.cut .t 352
    (.cut .b 5 (.cut .a 9 .leaf (.cut .t 350 (.cut .t 349 .leaf (.skipT 2)) (.cut .t 351 (.skipT 3) (.skipT 2))))
    (.cut .a 9 (.cut .t 350 .leaf (.cut .t 351 (.skipT 3) (.skipT 2))) .leaf)) (.cut .b 5 (.cut .a 9 .leaf (.cut .t
    354 (.cut .t 353 (.cut .a 10 .leaf (.cut .e 2 (.cut .a 11 (.cut .d 4 .leaf .leaf) .leaf) .leaf)) (.skipT 2))
    (.cut .t 355 (.skipT 5) .leaf))) (.cut .a 9 (.cut .t 354 (.cut .t 353 (.cut .b 6 (.cut .e 2 .leaf .leaf) .leaf)
    (.skipT 2)) (.cut .t 355 (.skipT 5) .leaf)) .leaf)))))))))) (.cut .a 7 .leaf (.cut .t 397 (.cut .b 4 .leaf (.cut
    .t 376 (.cut .a 8 .leaf (.cut .t 366 (.cut .d 3 .leaf (.cut .t 361 (.cut .b 5 .leaf (.cut .a 9 .leaf (.cut .t
    359 (.cut .t 358 (.skipT 2) (.cut .a 10 (.cut .b 6 (.cut .e 2 .leaf .leaf) .leaf) .leaf)) (.cut .t 360 (.skipT
    2) (.skipT 19))))) (.cut .b 5 .leaf (.cut .a 9 .leaf (.cut .t 363 (.cut .t 362 (.skipT 2) (.skipT 3)) .leaf)))))
    .leaf)) .leaf)) .leaf))))))) .leaf) (.skipS 2)))) (.cut .s 22 (.skipS 2) (.cut .a 5 (.cut .s 23 (.cut .t 446
    (.cut .b 3 (.cut .t 297 (.cut .d 2 .leaf (.cut .t 254 .leaf (.cut .c 3 (.cut .t 274 .leaf (.cut .t 285 .leaf
    (.cut .t 291 (.cut .d 3 (.cut .t 288 (.cut .t 286 (.skipT 2) (.cut .t 287 (.skipT 7) (.skipT 2))) .leaf) .leaf)
    (.cut .d 3 .leaf (.cut .t 294 (.cut .t 292 (.skipT 2) (.cut .t 293 .leaf (.skipT 2))) .leaf))))) .leaf))) (.cut
    .d 2 .leaf (.cut .t 357 (.cut .c 3 .leaf .leaf) (.cut .c 3 .leaf (.cut .t 397 (.cut .t 376 (.cut .t 366 (.cut .d
    3 (.cut .t 361 .leaf (.cut .c 4 (.cut .t 363 .leaf (.cut .t 364 (.skipT 2) (.cut .t 365 (.skipT 5) (.skipT 2))))
    .leaf)) .leaf) (.cut .d 3 (.cut .t 371 (.cut .c 4 .leaf .leaf) (.cut .c 4 .leaf (.cut .t 373 .leaf (.cut .t 374
    (.skipT 2) (.cut .t 375 (.skipT 3) (.skipT 2)))))) (.cut .t 371 .leaf (.cut .c 4 (.cut .t 373 .leaf (.cut .t 374
    (.skipT 2) (.cut .t 375 (.skipT 3) (.skipT 2)))) .leaf)))) (.cut .t 386 (.cut .d 3 .leaf (.cut .t 381 (.cut .c 4
    (.cut .t 378 (.cut .t 377 (.skipT 13) (.skipT 2)) .leaf) .leaf) (.cut .c 4 .leaf (.cut .t 383 .leaf (.cut .t 384
    (.skipT 2) (.cut .t 385 (.skipT 5) (.skipT 2))))))) (.cut .d 3 .leaf (.cut .t 391 (.cut .c 4 .leaf (.cut .t 388
    (.cut .t 387 (.skipT 3) (.skipT 2)) .leaf)) .leaf)))) .leaf))))) (.cut .t 297 .leaf (.cut .d 2 (.cut .t 357
    .leaf (.cut .c 3 (.cut .t 397 (.cut .b 4 (.cut .t 376 .leaf (.cut .t 386 .leaf (.cut .t 391 .leaf (.cut .t 394
    .leaf (.cut .t 395 (.skipT 5) (.cut .t 396 (.skipT 2) .leaf)))))) .leaf) (.cut .b 4 (.cut .t 420 (.cut .t 408
    (.cut .t 402 (.cut .t 399 (.cut .t 398 (.skipT 2) (.skipT 3)) .leaf) .leaf) .leaf) .leaf) .leaf)) .leaf))
    .leaf))) (.cut .b 3 .leaf (.cut .t 894 (.cut .d 2 (.cut .t 596 (.cut .c 3 (.cut .t 510 (.cut .b 4 .leaf (.cut .t
    476 (.cut .t 461 .leaf (.cut .t 468 .leaf (.cut .b 5 (.cut .t 472 .leaf (.cut .t 474 (.cut .t 473 (.skipT 11)
    (.skipT 2)) (.cut .t 475 (.skipT 5) (.skipT 2)))) .leaf))) (.cut .t 492 (.cut .t 484 (.cut .b 5 .leaf .leaf)
    (.cut .b 5 .leaf (.cut .t 488 (.cut .t 486 .leaf (.cut .t 487 .leaf (.skipT 2))) (.cut .t 490 (.cut .t 489
    (.skipT 3) (.skipT 2)) .leaf)))) .leaf))) .leaf) (.cut .t 510 .leaf (.cut .b 4 (.cut .t 550 .leaf (.cut .t 572
    (.cut .c 4 (.cut .t 561 .leaf (.cut .t 566 (.cut .t 563 .leaf (.cut .t 564 (.skipT 2) (.cut .t 565 (.skipT 5)
    (.skipT 2)))) .leaf)) .leaf) (.cut .c 4 .leaf (.cut .t 584 .leaf (.cut .t 590 (.cut .t 587 (.cut .t 585 (.skipT
    3) (.cut .t 586 (.skipT 2) (.cut .c 5 (.cut .e 2 .leaf .leaf) .leaf))) (.cut .t 588 (.skipT 2) (.cut .t 589
    (.skipT 19) (.skipT 2)))) .leaf))))) .leaf))) (.cut .c 3 .leaf (.cut .t 715 (.cut .b 4 .leaf .leaf) (.cut .b 4
    .leaf (.cut .t 795 (.cut .t 753 (.cut .c 4 (.cut .t 734 (.cut .b 5 (.cut .t 724 .leaf (.cut .t 729 .leaf (.cut
    .t 731 .leaf (.cut .t 732 (.skipT 2) (.cut .t 733 .leaf (.skipT 2)))))) .leaf) (.cut .b 5 .leaf .leaf)) .leaf)
    (.cut .c 4 (.cut .t 773 (.cut .b 5 .leaf (.cut .t 763 .leaf (.cut .t 768 (.cut .t 765 .leaf (.cut .b 6 (.cut .t
    766 (.skipT 2) (.cut .t 767 (.skipT 13) (.skipT 2))) .leaf)) (.cut .t 770 (.cut .b 6 .leaf .leaf) (.cut .b 6
    .leaf (.cut .t 771 (.skipT 3) (.cut .t 772 (.skipT 2) (.cut .e 2 .leaf (.cut .b 7 .leaf .leaf))))))))) .leaf)
    (.cut .t 773 (.cut .b 5 (.cut .t 763 .leaf (.cut .t 768 .leaf (.cut .t 770 .leaf (.cut .c 5 (.cut .t 771 (.skipT
    3) (.cut .t 772 (.skipT 2) (.cut .e 2 .leaf .leaf))) .leaf)))) .leaf) (.cut .b 5 (.cut .t 784 (.cut .t 778 (.cut
    .t 775 (.cut .c 5 .leaf (.cut .t 774 (.skipT 2) (.skipT 5))) (.cut .c 5 .leaf (.cut .t 776 (.skipT 2) (.cut .t
    777 (.skipT 3) (.skipT 2))))) .leaf) .leaf) .leaf)))) (.cut .t 842 (.cut .c 4 .leaf (.cut .t 818 (.cut .b 5
    .leaf (.cut .t 806 .leaf (.cut .t 812 (.cut .t 809 (.cut .b 6 (.cut .c 5 (.cut .t 807 (.skipT 3) (.cut .t 808
    (.skipT 2) (.cut .e 2 .leaf .leaf))) .leaf) .leaf) (.cut .b 6 (.cut .c 5 .leaf (.cut .t 810 (.skipT 2) (.cut .t
    811 .leaf (.skipT 2)))) .leaf)) (.cut .t 815 (.cut .b 6 (.cut .c 5 .leaf (.cut .t 813 (.skipT 3) .leaf)) (.cut
    .c 5 (.cut .t 813 (.skipT 3) (.cut .t 814 (.skipT 2) (.skipT 5))) .leaf)) (.cut .b 6 .leaf (.cut .c 5 .leaf
    (.cut .t 816 (.skipT 2) (.cut .t 817 (.skipT 19) (.skipT 2))))))))) (.cut .b 5 .leaf (.cut .t 830 (.cut .t 824
    (.cut .t 821 (.cut .b 6 .leaf (.cut .c 5 .leaf (.cut .t 819 (.skipT 3) (.cut .t 820 (.skipT 2) .leaf)))) .leaf)
    .leaf) .leaf)))) .leaf)))))) .leaf) (.cut .d 2 .leaf (.cut .t 1790 (.cut .c 3 (.cut .t 1193 .leaf (.cut .b 4
    (.cut .t 1432 .leaf (.cut .t 1591 (.cut .d 3 (.cut .t 1507 .leaf (.cut .t 1548 .leaf (.cut .t 1569 .leaf (.cut
    .t 1580 .leaf (.cut .t 1585 .leaf (.cut .t 1588 (.cut .t 1586 (.skipT 2) (.cut .t 1587 (.skipT 3) (.skipT 2)))
    .leaf)))))) .leaf) (.cut .d 3 .leaf .leaf))) .leaf)) .leaf) (.cut .c 3 (.cut .t 3582 (.cut .b 4 (.cut .t 2388
    (.cut .t 2046 (.cut .d 3 .leaf (.cut .t 1910 (.cut .t 1848 (.cut .t 1819 .leaf (.cut .t 1833 (.cut .t 1826 (.cut
    .d 4 (.cut .t 1822 .leaf (.cut .t 1824 (.cut .t 1823 .leaf (.skipT 2)) (.cut .t 1825 (.skipT 5) (.skipT 2))))
    .leaf) (.cut .d 4 .leaf .leaf)) (.cut .t 1840 (.cut .d 4 .leaf (.cut .t 1836 (.cut .t 1834 (.skipT 2) (.cut .t
    1835 (.skipT 5) (.skipT 2))) (.cut .t 1838 (.cut .t 1837 (.skipT 11) (.skipT 2)) .leaf))) .leaf))) .leaf)
    .leaf)) .leaf) .leaf) .leaf) (.cut .b 4 .leaf (.cut .t 7166 (.cut .t 4777 (.cut .d 3 (.cut .t 4094 .leaf (.cut
    .b 5 (.cut .t 4409 .leaf (.cut .t 4586 (.cut .t 4496 .leaf (.cut .t 4541 (.cut .t 4518 (.cut .t 4507 (.cut .t
    4501 .leaf (.cut .t 4504 (.cut .t 4502 (.skipT 2) (.cut .t 4503 (.skipT 3) (.skipT 2))) .leaf)) .leaf) .leaf)
    .leaf)) .leaf)) .leaf)) .leaf) (.cut .d 3 (.cut .t 5733 (.cut .b 5 .leaf .leaf) (.cut .b 5 .leaf (.cut .t 6370
    (.cut .t 6035 .leaf (.cut .b 6 (.cut .t 6198 (.cut .t 6115 (.cut .t 6075 .leaf (.cut .t 6095 .leaf (.cut .t 6105
    .leaf (.cut .t 6110 (.cut .t 6107 (.cut .t 6106 (.skipT 2) (.skipT 31)) (.cut .t 6108 (.skipT 2) .leaf))
    .leaf)))) .leaf) .leaf) .leaf)) (.cut .t 6745 (.cut .b 6 .leaf (.cut .t 6552 (.cut .t 6460 (.cut .t 6415 .leaf
    (.cut .b 7 (.cut .t 6437 (.cut .t 6426 .leaf (.cut .t 6431 .leaf (.cut .t 6434 (.cut .t 6432 (.skipT 2) (.cut .t
    6433 (.skipT 7) (.skipT 2))) (.cut .t 6435 (.skipT 3) .leaf)))) .leaf) .leaf)) (.cut .t 6506 (.cut .b 7 .leaf
    (.cut .t 6483 .leaf (.cut .t 6494 (.cut .t 6488 (.cut .b 8 (.cut .t 6485 (.cut .t 6484 (.skipT 2) (.skipT 5))
    .leaf) .leaf) (.cut .b 8 .leaf (.cut .t 6491 (.cut .t 6489 (.skipT 3) (.cut .t 6490 (.skipT 2) .leaf)) (.cut .t
    6492 (.skipT 2) (.cut .t 6493 (.skipT 43) (.skipT 2)))))) .leaf))) .leaf)) .leaf)) .leaf)))) (.cut .t 5733 .leaf
    (.cut .b 5 (.cut .t 6370 .leaf (.cut .t 6745 .leaf (.cut .t 6949 .leaf (.cut .t 7056 .leaf (.cut .d 4 (.cut .t
    7111 .leaf (.cut .t 7138 .leaf (.cut .t 7152 (.cut .t 7145 (.cut .t 7141 .leaf (.cut .t 7143 (.cut .t 7142
    (.skipT 2) (.skipT 3)) (.cut .t 7144 (.skipT 2) (.skipT 5)))) .leaf) .leaf))) .leaf))))) .leaf)))) (.cut .t
    14334 (.cut .d 3 .leaf (.cut .t 9556 (.cut .b 5 (.cut .t 8190 (.cut .t 7644 (.cut .t 7397 (.cut .t 7280 (.cut .d
    4 .leaf .leaf) (.cut .d 4 .leaf (.cut .t 7338 (.cut .t 7309 .leaf (.cut .t 7323 .leaf (.cut .t 7330 (.cut .d 5
    (.cut .t 7326 .leaf (.cut .t 7328 .leaf (.cut .t 7329 (.skipT 3) (.skipT 2)))) .leaf) (.cut .t 7334 (.cut .d 5
    (.cut .t 7332 (.cut .t 7331 (.cut .e 2 .leaf .leaf) (.skipT 2)) .leaf) .leaf) (.cut .d 5 .leaf (.cut .t 7336
    .leaf (.cut .t 7337 (.skipT 11) (.skipT 2)))))))) (.cut .t 7367 (.cut .t 7352 (.cut .t 7345 (.cut .d 5 .leaf
    (.cut .t 7341 (.cut .t 7339 (.skipT 41) .leaf) .leaf)) .leaf) .leaf) .leaf)))) .leaf) .leaf) .leaf) .leaf) (.cut
    .b 5 .leaf (.cut .t 11467 .leaf (.cut .t 12741 (.cut .b 6 (.cut .t 12071 .leaf (.cut .t 12397 (.cut .d 4 (.cut
    .t 12232 .leaf (.cut .t 12314 (.cut .t 12273 (.cut .t 12252 (.cut .t 12242 (.cut .t 12237 .leaf (.cut .t 12239
    .leaf (.cut .t 12240 (.skipT 2) (.cut .t 12241 (.cut .e 2 .leaf .leaf) (.skipT 2))))) .leaf) .leaf) .leaf)
    .leaf)) .leaf) (.cut .d 4 .leaf .leaf))) .leaf) (.cut .b 6 (.cut .t 13491 (.cut .t 13105 (.cut .d 4 .leaf (.cut
    .t 12920 (.cut .t 12830 (.cut .t 12785 .leaf (.cut .t 12807 (.cut .d 5 (.cut .t 12796 .leaf (.cut .t 12801 (.cut
    .t 12798 (.cut .t 12797 (.skipT 67) (.skipT 2)) (.cut .t 12799 (.cut .e 2 .leaf .leaf) .leaf)) .leaf)) .leaf)
    (.cut .d 5 .leaf (.cut .t 12818 .leaf (.cut .t 12824 (.cut .t 12821 .leaf (.cut .t 12822 (.skipT 2) (.cut .t
    12823 .leaf (.skipT 2)))) (.cut .t 12827 (.cut .t 12825 (.skipT 3) (.cut .t 12826 (.skipT 2) (.skipT 101)))
    .leaf)))))) .leaf) .leaf)) .leaf) .leaf) (.cut .t 13491 .leaf (.cut .t 13900 (.cut .d 4 (.cut .t 13692 (.cut .b
    7 (.cut .t 13591 .leaf (.cut .t 13641 (.cut .t 13616 .leaf (.cut .t 13628 .leaf (.cut .t 13634 (.cut .t 13631
    (.cut .t 13629 (.skipT 3) (.cut .t 13630 (.skipT 2) (.skipT 43))) .leaf) .leaf))) .leaf)) .leaf) (.cut .b 7
    .leaf (.cut .t 13795 .leaf (.cut .t 13847 .leaf (.cut .t 13873 (.cut .b 8 (.cut .t 13860 (.cut .t 13853 (.cut .t
    13850 .leaf (.cut .t 13851 (.skipT 3) (.cut .t 13852 (.skipT 2) (.skipT 7)))) (.cut .t 13856 (.cut .t 13854
    (.skipT 2) .leaf) .leaf)) .leaf) .leaf) (.cut .b 8 .leaf (.cut .t 13886 (.cut .t 13879 .leaf (.cut .t 13882
    .leaf (.cut .b 9 (.cut .t 13884 .leaf (.cut .t 13885 (.skipT 5) (.skipT 2))) .leaf))) (.cut .t 13893 (.cut .t
    13889 (.cut .b 9 (.cut .t 13887 (.skipT 3) .leaf) .leaf) (.cut .b 9 .leaf (.cut .t 13891 (.cut .t 13890 (.skipT
    2) (.skipT 29)) (.cut .t 13892 (.skipT 2) (.skipT 3))))) .leaf)))))))) .leaf) (.cut .d 4 .leaf (.cut .t 14114
    .leaf (.cut .b 7 (.cut .t 14223 .leaf (.cut .t 14278 .leaf (.cut .t 14306 .leaf (.cut .d 5 (.cut .t 14320 .leaf
    (.cut .t 14327 (.cut .t 14323 .leaf (.cut .t 14325 (.cut .t 14324 (.skipT 2) (.skipT 3)) (.cut .t 14326 (.skipT
    2) .leaf))) .leaf)) .leaf)))) .leaf))))))))))) (.cut .d 3 .leaf (.cut .t 28670 (.cut .b 5 .leaf (.cut .t 19113
    (.cut .t 16382 (.cut .b 6 .leaf (.cut .t 15290 (.cut .t 14797 (.cut .d 4 .leaf (.cut .t 14562 (.cut .b 7 (.cut
    .t 14447 (.cut .t 14390 (.cut .t 14362 (.cut .d 5 .leaf (.cut .t 14348 .leaf (.cut .t 14355 .leaf (.cut .t 14358
    (.cut .t 14356 (.skipT 2) (.cut .t 14357 (.skipT 7) (.skipT 2))) (.cut .t 14360 (.cut .t 14359 (.skipT 83)
    (.skipT 2)) .leaf))))) .leaf) .leaf) .leaf) .leaf) (.cut .b 7 .leaf (.cut .t 14679 (.cut .t 14620 (.cut .t 14591
    (.cut .b 8 (.cut .d 5 (.cut .t 14576 (.cut .t 14569 .leaf (.cut .t 14572 .leaf (.cut .t 14574 (.cut .t 14573
    (.skipT 13) (.skipT 2)) (.cut .t 14575 (.skipT 5) (.skipT 2))))) .leaf) .leaf) .leaf) (.cut .b 8 (.cut .d 5
    .leaf (.cut .t 14605 .leaf (.cut .t 14612 (.cut .t 14608 (.cut .t 14606 (.skipT 2) (.cut .t 14607 (.skipT 3)
    (.skipT 2))) (.cut .t 14610 (.cut .t 14609 (.skipT 7) (.skipT 2)) .leaf)) .leaf))) (.cut .d 5 (.cut .t 14605
    .leaf (.cut .t 14612 (.cut .t 14608 .leaf (.cut .b 9 (.cut .t 14610 (.cut .t 14609 (.skipT 7) (.skipT 2)) (.cut
    .t 14611 (.skipT 19) (.skipT 2))) .leaf)) (.cut .t 14616 (.cut .b 9 .leaf (.cut .t 14614 .leaf (.cut .t 14615
    (.skipT 5) (.skipT 2)))) (.cut .b 9 .leaf (.cut .t 14618 (.cut .t 14617 (.skipT 47) (.skipT 2)) .leaf)))))
    .leaf))) (.cut .t 14649 (.cut .b 8 .leaf (.cut .d 5 .leaf (.cut .t 14634 .leaf (.cut .t 14641 .leaf (.cut .t
    14645 (.cut .b 9 (.cut .t 14643 (.cut .t 14642 (.skipT 2) (.skipT 3)) (.cut .t 14644 (.skipT 2) (.skipT 5)))
    .leaf) (.cut .b 9 .leaf (.cut .t 14647 .leaf (.cut .t 14648 (.skipT 2) (.skipT 3))))))))) (.cut .b 8 .leaf (.cut
    .d 5 .leaf (.cut .t 14664 (.cut .t 14656 (.cut .t 14652 (.cut .b 9 .leaf (.cut .t 14650 (.skipT 2) (.cut .t
    14651 (.skipT 7) (.skipT 2)))) .leaf) .leaf) .leaf))))) .leaf)))) .leaf) .leaf)) .leaf) .leaf)) .leaf))))))
    .leaf)))))) (.skipS 2)) (.cut .s 23 (.cut .t 446 .leaf (.cut .b 3 (.cut .t 894 (.cut .d 2 (.cut .a 6 (.cut .t
    596 (.cut .c 3 (.cut .t 510 .leaf (.cut .t 550 .leaf (.cut .t 572 .leaf (.cut .t 584 (.cut .t 578 .leaf (.cut .t
    581 .leaf (.cut .t 582 (.skipT 2) (.cut .t 583 (.skipT 11) (.skipT 2))))) .leaf)))) .leaf) (.cut .c 3 .leaf
    .leaf)) .leaf) .leaf) (.cut .d 2 (.cut .a 6 (.cut .t 1790 (.cut .c 3 .leaf (.cut .t 1193 (.cut .t 1022 .leaf
    (.cut .t 1101 (.cut .c 4 (.cut .t 1060 (.cut .t 1041 (.cut .t 1031 (.cut .t 1026 .leaf (.cut .t 1028 .leaf (.cut
    .t 1029 (.skipT 3) (.cut .t 1030 (.skipT 2) .leaf)))) .leaf) .leaf) .leaf) .leaf) (.cut .c 4 .leaf (.cut .t 1145
    (.cut .t 1123 (.cut .t 1112 (.cut .t 1106 (.cut .c 5 (.cut .t 1103 .leaf (.cut .t 1104 (.skipT 2) (.cut .t 1105
    (.skipT 5) (.skipT 2)))) .leaf) (.cut .c 5 (.cut .t 1109 (.cut .t 1107 (.skipT 3) .leaf) .leaf) .leaf)) (.cut .t
    1117 (.cut .c 5 .leaf (.cut .t 1114 (.cut .t 1113 (.skipT 3) (.skipT 2)) (.cut .t 1115 (.skipT 5) (.cut .t 1116
    (.skipT 2) .leaf)))) .leaf)) .leaf) .leaf)))) .leaf)) .leaf) (.cut .t 1790 .leaf (.cut .c 3 (.cut .a 7 (.cut .t
    3582 (.cut .t 2388 (.cut .t 2046 (.cut .t 1910 .leaf (.cut .t 1976 .leaf (.cut .t 2010 .leaf (.cut .t 2028 (.cut
    .t 2019 (.cut .t 2014 (.cut .t 2012 (.cut .t 2011 .leaf (.skipT 2)) .leaf) .leaf) .leaf) .leaf)))) .leaf) .leaf)
    .leaf) (.cut .t 3582 .leaf (.cut .t 7166 .leaf (.cut .a 8 (.cut .t 14334 (.cut .t 9556 .leaf (.cut .t 11467
    (.cut .t 10425 .leaf (.cut .t 10921 .leaf (.cut .t 11187 (.cut .t 11052 (.cut .t 10986 .leaf (.cut .t 11019
    .leaf (.cut .t 11035 .leaf (.cut .t 11043 (.cut .t 11039 .leaf (.cut .t 11041 .leaf (.cut .t 11042 (.skipT 2)
    (.skipT 3)))) .leaf)))) .leaf) .leaf))) .leaf)) .leaf) .leaf)))) .leaf))) .leaf)) .leaf)) (.skipS
    2))))))))))))))) (.cut .t 26 (.cut .a 3 (.cut .t 17 .order (.cut .s 50 (.cut .b 2 .leaf (.cut .s 33 (.cut .t 21
    .order (.cut .s 28 (.cut .t 23 .order .leaf) .order)) .order)) .order)) (.cut .t 17 .order (.cut .s 50 (.cut .b
    2 (.cut .s 33 (.cut .t 21 .order (.cut .a 4 (.cut .s 28 (.cut .t 23 .order (.cut .c 2 .leaf (.cut .s 26 (.cut .t
    24 .order (.cut .t 25 .order (.skipT 2))) .order))) .order) (.cut .s 28 (.cut .t 23 .order (.cut .c 2 (.cut .s
    26 (.cut .t 24 .order (.cut .a 5 (.cut .t 25 .order (.skipT 2)) .leaf)) .order) .leaf)) .order))) .order) (.cut
    .s 33 (.cut .t 21 .order (.cut .a 4 (.cut .s 28 .leaf .order) .leaf)) .order)) .order))) (.cut .a 3 .leaf (.cut
    .s 50 (.cut .t 54 (.cut .b 2 (.cut .s 33 (.cut .t 36 (.cut .a 4 (.cut .s 28 (.cut .t 30 (.cut .c 2 .leaf (.cut
    .s 26 (.cut .t 28 (.cut .s 25 (.skipS 5) (.skipS 2)) .leaf) .leaf)) .leaf) .leaf) (.cut .s 28 (.cut .t 30 (.cut
    .c 2 (.cut .s 26 (.cut .t 28 (.cut .a 5 (.cut .s 25 (.skipS 5) (.skipS 2)) (.cut .s 25 (.skipS 5) (.skipS 2)))
    (.cut .a 5 (.cut .s 25 (.skipS 5) (.skipS 2)) (.cut .s 25 (.skipS 5) (.skipS 2)))) (.cut .t 28 (.cut .a 5 .leaf
    (.cut .t 27 .order (.skipT 2))) (.cut .a 5 .leaf (.cut .s 27 (.skipS 3) (.skipS 2))))) (.cut .s 26 .leaf (.cut
    .t 28 .leaf (.cut .a 5 (.cut .s 27 (.skipS 3) (.skipS 2)) .leaf)))) (.cut .c 2 (.cut .s 26 (.cut .t 33 (.cut .a
    5 .leaf (.cut .s 25 (.skipS 5) (.skipS 2))) (.cut .a 5 .leaf (.cut .s 25 (.skipS 5) (.skipS 2)))) (.cut .t 33
    (.cut .a 5 .leaf (.cut .s 27 (.skipS 3) (.skipS 2))) .leaf)) (.cut .s 26 (.cut .t 33 (.cut .a 5 (.cut .s 25
    (.skipS 5) (.skipS 2)) .leaf) (.cut .a 5 (.cut .s 25 (.skipS 5) (.skipS 2)) (.cut .s 25 (.skipS 5) (.skipS 2))))
    (.cut .t 33 (.cut .a 5 (.cut .s 27 (.skipS 3) (.skipS 2)) (.cut .s 27 (.skipS 3) (.skipS 2))) (.cut .a 5 (.cut
    .s 27 (.skipS 3) (.skipS 2)) (.cut .s 27 (.skipS 3) (.skipS 2))))))) (.cut .t 30 (.cut .c 2 (.cut .s 30 (.cut .t
    28 .order .leaf) .order) (.cut .s 30 (.cut .t 28 .order (.cut .a 5 (.cut .t 29 .order (.skipT 2)) (.cut .t 29
    .order (.skipT 2)))) .order)) (.cut .c 2 .leaf (.cut .t 33 (.cut .s 30 (.cut .a 5 (.cut .t 31 (.cut .s 29 (.cut
    .d 2 .leaf (.cut .e 2 .leaf .leaf)) (.skipS 2)) (.cut .s 29 (.cut .t 32 (.skipT 2) (.skipT 3)) (.skipS 2)))
    (.cut .t 31 (.cut .s 29 .leaf (.skipS 2)) (.cut .s 29 (.cut .t 32 (.skipT 2) (.skipT 3)) (.skipS 2)))) (.cut .a
    5 .leaf (.cut .t 31 .order (.cut .s 31 (.cut .t 32 (.skipT 2) (.skipT 3)) (.cut .t 32 .order (.skipT 3))))))
    (.cut .s 30 (.cut .a 5 .leaf (.cut .s 29 (.cut .t 34 (.skipT 2) (.cut .t 35 (.skipT 5) (.skipT 2))) (.skipS 2)))
    (.cut .a 5 .leaf (.cut .s 31 (.cut .t 34 (.skipT 2) (.cut .t 35 (.skipT 5) (.skipT 2))) (.cut .t 34 (.skipT 2)
    .leaf))))))))) (.cut .a 4 .leaf (.cut .s 28 (.cut .t 43 (.cut .c 2 .leaf (.cut .s 26 (.cut .a 5 (.cut .t 39
    (.cut .s 25 (.skipS 5) (.skipS 2)) .leaf) (.cut .t 39 (.cut .s 25 (.skipS 5) (.skipS 2)) (.cut .s 25 (.skipS 5)
    (.skipS 2)))) (.cut .a 5 .leaf (.cut .t 39 (.cut .s 27 (.skipS 3) (.skipS 2)) (.cut .s 27 (.skipS 3) (.skipS
    2)))))) (.cut .c 2 .leaf (.cut .s 26 (.cut .a 5 .leaf (.cut .t 48 (.cut .s 25 (.skipS 5) (.skipS 2)) (.cut .s 25
    (.skipS 5) (.skipS 2)))) .leaf))) (.cut .t 43 (.cut .c 2 .leaf (.cut .s 30 (.cut .a 5 .leaf (.cut .t 39 (.cut .s
    29 (.cut .t 37 (.cut .a 6 .leaf (.cut .d 2 .leaf (.cut .c 3 (.cut .e 2 .leaf (.cut .a 7 .leaf .leaf)) (.cut .e 2
    (.cut .a 7 .leaf .leaf) .leaf)))) (.cut .t 38 (.skipT 2) (.skipT 3))) (.skipS 2)) .leaf)) .leaf)) .leaf))))
    (.cut .t 36 (.cut .a 4 .leaf (.cut .t 30 .order (.cut .s 40 (.cut .c 2 .leaf (.cut .t 33 .order .leaf))
    .order))) .leaf)) (.cut .s 33 (.cut .t 36 (.cut .a 4 (.cut .s 28 (.cut .t 30 (.cut .c 2 (.cut .s 26 .leaf (.cut
    .t 28 .leaf (.cut .s 27 (.skipS 3) (.skipS 2)))) .leaf) (.cut .c 2 (.cut .s 26 (.cut .t 33 (.cut .s 25 (.skipS
    5) (.skipS 2)) (.cut .s 25 (.skipS 5) (.skipS 2))) (.cut .t 33 (.cut .s 27 (.skipS 3) (.skipS 2)) (.cut .s 27
    (.skipS 3) (.skipS 2)))) .leaf)) (.cut .t 30 (.cut .c 2 (.cut .s 30 (.cut .t 28 .order (.cut .t 29 .order
    (.skipT 2))) .order) .leaf) (.cut .c 2 (.cut .t 33 (.cut .s 30 (.cut .t 31 (.cut .s 29 (.cut .b 3 (.cut .d 2
    .leaf (.cut .e 2 .leaf .leaf)) .leaf) (.skipS 2)) (.cut .s 29 (.cut .b 3 .leaf (.cut .t 32 (.skipT 2) (.skipT
    3))) (.skipS 2))) (.cut .t 31 .order (.cut .s 31 (.cut .b 3 .leaf (.cut .t 32 (.skipT 2) (.skipT 3))) .leaf)))
    (.cut .s 30 (.cut .s 29 (.cut .b 3 .leaf (.cut .t 34 (.skipT 2) (.cut .t 35 (.skipT 5) (.skipT 2)))) (.skipS 2))
    .leaf)) (.cut .t 33 (.cut .s 30 .leaf (.cut .t 31 .order (.cut .s 31 .leaf (.cut .b 3 (.cut .t 32 .order (.skipT
    3)) .leaf)))) (.cut .s 30 (.cut .s 29 .leaf (.skipS 2)) (.cut .s 31 (.cut .b 3 (.cut .t 34 (.skipT 2) (.cut .t
    35 (.skipT 5) (.skipT 2))) .leaf) (.cut .b 3 (.cut .t 34 (.skipT 2) (.cut .s 32 (.skipS 2) (.skipS 3))) (.cut .t
    34 (.skipT 2) (.cut .s 32 (.skipS 2) (.skipS 3)))))))))) (.cut .s 28 .leaf (.cut .t 30 .leaf (.cut .c 2 (.cut .t
    33 .leaf (.cut .s 30 .leaf (.cut .a 5 (.cut .s 31 .leaf (.cut .b 3 (.cut .t 34 (.skipT 2) (.cut .s 32 (.skipS 2)
    (.skipS 3))) .leaf)) .leaf))) .leaf)))) (.cut .a 4 (.cut .s 28 (.cut .t 43 (.cut .c 2 (.cut .s 26 (.cut .t 39
    (.cut .s 25 (.skipS 5) (.skipS 2)) (.cut .s 25 (.skipS 5) (.skipS 2))) (.cut .t 39 (.cut .s 27 (.skipS 3)
    (.skipS 2)) .leaf)) (.cut .s 26 .leaf (.cut .t 39 (.cut .s 27 (.skipS 3) (.skipS 2)) (.cut .s 27 (.skipS 3)
    (.skipS 2))))) (.cut .c 2 (.cut .s 26 (.cut .t 48 (.cut .s 25 (.skipS 5) (.skipS 2)) .leaf) .leaf) (.cut .s 26
    (.cut .t 48 (.cut .s 25 (.skipS 5) (.skipS 2)) (.cut .s 25 (.skipS 5) (.skipS 2))) (.cut .t 48 (.cut .s 27
    (.skipS 3) (.skipS 2)) (.cut .s 27 (.skipS 3) (.skipS 2)))))) (.cut .t 43 (.cut .c 2 .leaf (.cut .s 30 (.cut .t
    39 (.cut .s 29 (.cut .b 3 (.cut .t 37 .leaf (.cut .t 38 (.skipT 2) (.skipT 3))) .leaf) (.skipS 2)) (.cut .s 29
    (.cut .b 3 (.cut .t 41 (.cut .t 40 (.skipT 2) (.cut .d 2 (.cut .c 3 .leaf (.cut .e 2 (.cut .c 4 .leaf (.cut .c 5
    .leaf .leaf)) .leaf)) .leaf)) (.cut .t 42 (.skipT 2) (.cut .d 2 .leaf (.cut .c 3 .leaf .leaf)))) .leaf) (.skipS
    2))) (.cut .t 39 (.cut .s 31 (.cut .b 3 (.cut .t 37 (.cut .d 2 (.cut .c 3 (.cut .e 2 .leaf .leaf) .leaf) .leaf)
    (.cut .t 38 (.skipT 2) (.skipT 3))) .leaf) (.cut .b 3 (.cut .s 32 (.skipS 2) (.skipS 3)) (.cut .s 32 (.skipS 2)
    (.skipS 3)))) (.cut .s 31 (.cut .b 3 (.cut .t 41 (.cut .t 40 (.skipT 2) .leaf) .leaf) (.cut .t 41 (.cut .t 40
    (.skipT 2) (.cut .d 2 (.cut .c 3 (.cut .e 2 (.cut .b 4 .leaf .leaf) .leaf) .leaf) .leaf)) (.cut .t 42 (.skipT 2)
    (.cut .d 2 (.cut .c 3 .leaf (.cut .e 2 (.cut .b 4 .leaf (.cut .c 4 (.cut .b 5 .leaf (.cut .b 6 .leaf .leaf))
    .leaf)) .leaf)) (.cut .c 3 (.cut .e 2 (.cut .b 4 .leaf .leaf) .leaf) .leaf))))) (.cut .b 3 .leaf (.cut .t 41
    (.cut .s 32 (.skipS 2) (.skipS 3)) (.cut .s 32 (.skipS 2) (.skipS 3)))))))) (.cut .c 2 .leaf (.cut .s 30 (.cut
    .t 48 (.cut .s 29 (.cut .b 3 (.cut .t 45 (.cut .t 44 (.skipT 2) (.skipT 3)) .leaf) (.cut .t 45 (.cut .t 44
    (.skipT 2) (.skipT 3)) (.cut .t 46 (.skipT 2) (.cut .t 47 (.cut .d 2 (.cut .c 3 .leaf (.cut .b 4 (.cut .e 2
    .leaf .leaf) .leaf)) .leaf) (.skipT 2))))) (.skipS 2)) (.cut .s 29 (.cut .b 3 .leaf (.cut .t 51 (.cut .t 49
    (.skipT 7) (.cut .d 2 .leaf (.cut .t 50 (.skipT 2) (.skipT 3)))) .leaf)) (.skipS 2))) (.cut .t 48 (.cut .s 31
    (.cut .b 3 .leaf (.cut .t 45 (.cut .t 44 (.skipT 2) (.skipT 3)) (.cut .t 46 (.skipT 2) .leaf))) (.cut .b 3 .leaf
    (.cut .t 45 (.cut .s 32 (.skipS 2) (.skipS 3)) .leaf))) .leaf))))) (.cut .s 28 (.cut .t 43 .leaf (.cut .c 2
    (.cut .s 26 (.cut .a 5 (.cut .t 48 .leaf (.cut .s 25 (.skipS 5) (.skipS 2))) .leaf) (.cut .a 5 (.cut .t 48 (.cut
    .s 27 (.skipS 3) (.skipS 2)) (.cut .s 27 (.skipS 3) (.skipS 2))) (.cut .t 48 .leaf (.cut .s 27 (.skipS 3)
    (.skipS 2))))) .leaf)) (.cut .t 43 (.cut .c 2 (.cut .s 30 (.cut .a 5 (.cut .t 39 .leaf (.cut .s 29 .leaf (.skipS
    2))) .leaf) (.cut .a 5 (.cut .t 39 (.cut .s 31 .leaf (.cut .b 3 (.cut .s 32 (.skipS 2) (.skipS 3)) .leaf)) (.cut
    .s 31 (.cut .b 3 (.cut .t 41 (.cut .t 40 (.skipT 2) (.cut .d 2 (.cut .e 2 .leaf .leaf) .leaf)) (.cut .t 42
    (.skipT 2) (.cut .d 2 .leaf (.cut .e 2 .leaf .leaf)))) .leaf) (.cut .b 3 (.cut .t 41 (.cut .s 32 (.skipS 2)
    (.skipS 3)) .leaf) (.cut .t 41 (.cut .s 32 (.skipS 2) (.skipS 3)) (.cut .s 32 (.skipS 2) (.skipS 3)))))) (.cut
    .t 39 .leaf (.cut .s 31 .leaf (.cut .b 3 (.cut .t 41 .leaf (.cut .s 32 (.skipS 2) (.skipS 3))) .leaf))))) .leaf)
    (.cut .c 2 (.cut .s 30 (.cut .a 5 (.cut .t 48 (.cut .s 29 (.cut .b 3 (.cut .t 45 (.cut .t 44 (.skipT 2) (.skipT
    3)) (.cut .t 46 (.skipT 2) (.cut .t 47 (.cut .d 2 .leaf .leaf) (.skipT 2)))) .leaf) (.skipS 2)) (.cut .s 29
    (.cut .b 3 .leaf (.cut .t 51 (.cut .t 49 (.skipT 7) (.cut .d 2 (.cut .t 50 (.skipT 2) (.skipT 3)) .leaf)) (.cut
    .t 52 (.skipT 2) (.cut .d 2 (.cut .t 53 (.cut .b 4 .leaf (.cut .e 2 .leaf .leaf)) (.skipT 2)) (.cut .t 53 .leaf
    (.skipT 2)))))) (.skipS 2))) (.cut .t 48 (.cut .s 29 .leaf (.skipS 2)) (.cut .s 29 (.cut .b 3 (.cut .t 51 .leaf
    (.cut .a 6 (.cut .t 52 (.skipT 2) (.cut .d 2 (.cut .t 53 .leaf (.skipT 2)) .leaf)) .leaf)) .leaf) (.skipS 2))))
    (.cut .a 5 (.cut .t 48 (.cut .s 31 (.cut .b 3 .leaf (.cut .t 45 .leaf (.cut .t 46 (.skipT 2) (.cut .t 47 (.cut
    .d 2 (.cut .b 4 (.cut .e 2 .leaf .leaf) .leaf) .leaf) (.skipT 2))))) (.cut .b 3 .leaf (.cut .t 45 (.cut .s 32
    (.skipS 2) (.skipS 3)) (.cut .s 32 (.skipS 2) (.skipS 3))))) (.cut .s 31 (.cut .b 3 .leaf (.cut .t 51 (.cut .t
    49 (.skipT 7) (.cut .t 50 (.skipT 2) (.skipT 3))) .leaf)) .leaf)) (.cut .t 48 (.cut .s 31 (.cut .b 3 (.cut .t 45
    .leaf (.cut .a 6 (.cut .t 46 (.skipT 2) (.cut .t 47 .leaf (.skipT 2))) .leaf)) .leaf) (.cut .b 3 (.cut .t 45
    (.cut .s 32 (.skipS 2) (.skipS 3)) (.cut .s 32 (.skipS 2) (.skipS 3))) (.cut .t 45 .leaf (.cut .s 32 (.skipS 2)
    (.skipS 3))))) (.cut .s 31 (.cut .b 3 (.cut .t 51 (.cut .a 6 (.cut .t 49 (.skipT 7) (.cut .t 50 (.skipT 2)
    (.skipT 3))) (.cut .t 49 (.skipT 7) (.cut .t 50 (.skipT 2) (.skipT 3)))) (.cut .a 6 .leaf (.cut .t 52 (.skipT 2)
    (.cut .d 2 (.cut .t 53 (.cut .a 7 .leaf (.cut .e 2 .leaf .leaf)) (.skipT 2)) (.cut .t 53 .leaf (.skipT 2))))))
    .leaf) (.cut .b 3 (.cut .s 32 (.skipS 2) (.skipS 3)) (.cut .s 32 (.skipS 2) (.skipS 3))))))) (.cut .s 30 .leaf
    (.cut .a 5 (.cut .t 48 .leaf (.cut .s 31 .leaf (.cut .b 3 (.cut .s 32 (.skipS 2) (.skipS 3)) .leaf)))
    .leaf))))))) (.cut .t 36 (.cut .a 4 (.cut .t 30 .order (.cut .s 40 (.cut .c 2 .leaf (.cut .t 33 .order (.cut .s
    36 (.cut .b 3 (.cut .t 34 .order (.cut .s 34 (.skipS 2) (.cut .t 35 .order (.skipT 2)))) (.cut .t 34 .order
    (.cut .s 34 (.skipS 2) (.cut .t 35 .order (.skipT 2))))) .order))) .order)) (.cut .t 30 .order (.cut .s 40 (.cut
    .c 2 (.cut .t 33 .order (.cut .s 36 (.cut .a 5 (.cut .b 3 (.cut .t 34 .order (.cut .s 34 (.skipS 2) (.cut .t 35
    .order (.skipT 2)))) .leaf) .leaf) .order)) .leaf) .order))) (.cut .a 4 (.cut .s 40 (.cut .t 43 (.cut .c 2 .leaf
    (.cut .s 36 (.cut .t 39 (.cut .b 3 .leaf (.cut .s 34 (.skipS 2) (.cut .t 37 (.cut .s 35 (.skipS 5) (.skipS 2))
    (.cut .s 35 (.skipS 5) (.skipS 2))))) (.cut .b 3 .leaf (.cut .s 34 (.skipS 2) .leaf))) (.cut .t 39 (.cut .b 3
    .leaf (.cut .s 38 (.cut .t 37 .order .leaf) .order)) .leaf))) .leaf) .leaf) (.cut .s 40 (.cut .t 43 (.cut .c 2
    (.cut .s 36 (.cut .a 5 (.cut .t 39 (.cut .b 3 (.cut .s 34 (.skipS 2) (.cut .t 37 (.cut .s 35 (.skipS 5) (.skipS
    2)) .leaf)) (.cut .s 34 (.skipS 2) (.cut .t 37 .leaf (.cut .s 35 (.skipS 5) (.skipS 2))))) (.cut .b 3 .leaf
    (.cut .s 34 (.skipS 2) (.cut .t 41 (.cut .s 35 (.skipS 5) (.skipS 2)) (.cut .s 35 (.skipS 5) (.skipS 2))))))
    (.cut .t 39 (.cut .b 3 (.cut .s 34 (.skipS 2) (.cut .t 37 .leaf (.cut .s 35 (.skipS 5) (.skipS 2)))) .leaf)
    (.cut .b 3 (.cut .s 34 (.skipS 2) (.cut .t 41 (.cut .s 35 (.skipS 5) (.skipS 2)) (.cut .s 35 (.skipS 5) (.skipS
    2)))) (.cut .s 34 (.skipS 2) (.cut .t 41 .leaf (.cut .s 35 (.skipS 5) (.skipS 2))))))) (.cut .a 5 (.cut .t 39
    (.cut .b 3 .leaf (.cut .s 38 (.cut .t 37 .order (.cut .s 37 (.cut .t 38 (.skipT 2) (.skipT 3)) (.skipS 2)))
    .order)) (.cut .b 3 .leaf (.cut .s 38 (.cut .t 41 (.cut .s 37 (.cut .t 40 (.skipT 2) .leaf) (.skipS 2)) .leaf)
    .leaf))) (.cut .t 39 (.cut .b 3 (.cut .s 38 (.cut .t 37 .order (.cut .s 37 (.cut .t 38 (.skipT 2) (.skipT 3))
    (.skipS 2))) .order) (.cut .s 38 .leaf .order)) (.cut .b 3 (.cut .s 38 (.cut .t 41 (.cut .s 37 (.cut .a 6 (.cut
    .t 40 (.skipT 2) .leaf) (.cut .t 40 (.skipT 2) (.cut .d 2 (.cut .a 7 (.cut .e 2 .leaf .leaf) (.cut .e 2 (.cut .a
    8 .leaf .leaf) .leaf)) .leaf))) (.skipS 2)) (.cut .s 37 (.cut .a 6 .leaf (.cut .t 42 (.skipT 2) (.cut .d 2 .leaf
    (.cut .a 7 .leaf (.cut .e 2 .leaf .leaf))))) (.skipS 2))) (.cut .t 41 (.cut .s 39 (.skipS 3) (.skipS 2)) .leaf))
    (.cut .s 38 (.cut .t 41 (.cut .s 37 .leaf (.skipS 2)) (.cut .s 37 (.cut .a 6 (.cut .t 42 (.skipT 2) .leaf)
    .leaf) (.skipS 2))) (.cut .t 41 (.cut .s 39 (.skipS 3) (.skipS 2)) (.cut .s 39 (.skipS 3) (.skipS 2))))))))
    (.cut .s 36 .leaf (.cut .a 5 (.cut .t 39 .leaf (.cut .b 3 (.cut .s 38 (.cut .t 41 .leaf (.cut .s 37 .leaf
    (.skipS 2))) (.cut .t 41 (.cut .s 39 (.skipS 3) (.skipS 2)) (.cut .s 39 (.skipS 3) (.skipS 2)))) .leaf))
    .leaf))) (.cut .c 2 (.cut .s 36 (.cut .a 5 (.cut .t 48 (.cut .b 3 .leaf (.cut .s 34 (.skipS 2) .leaf)) .leaf)
    (.cut .t 48 (.cut .b 3 (.cut .s 34 (.skipS 2) (.cut .t 45 (.cut .s 35 (.skipS 5) (.skipS 2)) (.cut .s 35 (.skipS
    5) (.skipS 2)))) (.cut .s 34 (.skipS 2) (.cut .t 45 (.cut .s 35 (.skipS 5) (.skipS 2)) (.cut .s 35 (.skipS 5)
    (.skipS 2))))) (.cut .b 3 .leaf (.cut .s 34 (.skipS 2) (.cut .t 51 (.cut .s 35 (.skipS 5) (.skipS 2)) (.cut .s
    35 (.skipS 5) (.skipS 2))))))) (.cut .a 5 .leaf (.cut .t 48 (.cut .b 3 .leaf (.cut .s 38 (.cut .t 45 (.cut .s 37
    (.cut .a 6 (.cut .t 44 (.skipT 2) (.skipT 3)) (.cut .t 44 (.skipT 2) (.skipT 3))) (.skipS 2)) (.cut .s 37 (.cut
    .a 6 (.cut .t 46 (.skipT 2) .leaf) (.cut .t 46 (.skipT 2) (.cut .t 47 (.cut .d 2 (.cut .a 7 (.cut .b 4 .leaf
    (.cut .e 2 .leaf .leaf)) (.cut .b 4 (.cut .e 2 (.cut .a 8 .leaf (.cut .a 9 .leaf (.cut .a 10 .leaf .leaf)))
    .leaf) .leaf)) .leaf) (.skipT 2)))) (.skipS 2))) (.cut .t 45 (.cut .s 39 (.skipS 3) (.skipS 2)) (.cut .s 39
    (.skipS 3) (.skipS 2))))) (.cut .b 3 .leaf (.cut .s 38 (.cut .t 51 (.cut .s 37 (.cut .a 6 .leaf (.cut .t 49
    (.skipT 7) (.cut .t 50 (.skipT 2) (.skipT 3)))) (.skipS 2)) .leaf) .leaf))))) (.cut .s 36 (.cut .a 5 (.cut .t 48
    (.cut .b 3 (.cut .s 34 (.skipS 2) (.cut .t 45 .leaf (.cut .s 35 (.skipS 5) (.skipS 2)))) .leaf) (.cut .b 3 (.cut
    .s 34 (.skipS 2) (.cut .t 51 (.cut .s 35 (.skipS 5) (.skipS 2)) (.cut .s 35 (.skipS 5) (.skipS 2)))) (.cut .s 34
    (.skipS 2) (.cut .t 51 .leaf (.cut .s 35 (.skipS 5) (.skipS 2)))))) .leaf) (.cut .a 5 (.cut .t 48 (.cut .b 3
    (.cut .s 38 (.cut .t 45 (.cut .s 37 .leaf (.skipS 2)) (.cut .s 37 (.cut .t 46 (.skipT 2) (.cut .t 47 (.cut .c 3
    (.cut .d 2 (.cut .e 2 .leaf .leaf) .leaf) .leaf) (.skipT 2))) (.skipS 2))) (.cut .t 45 (.cut .s 39 (.skipS 3)
    (.skipS 2)) (.cut .s 39 (.skipS 3) (.skipS 2)))) (.cut .s 38 .leaf (.cut .t 45 .leaf (.cut .s 39 (.skipS 3)
    (.skipS 2))))) (.cut .b 3 (.cut .s 38 (.cut .t 51 (.cut .s 37 (.cut .t 49 (.skipT 7) (.cut .t 50 (.skipT 2)
    (.skipT 3))) (.skipS 2)) .leaf) .leaf) (.cut .s 38 (.cut .t 51 (.cut .s 37 .leaf (.skipS 2)) (.cut .s 37 (.cut
    .t 52 (.skipT 2) (.cut .t 53 .leaf (.skipT 2))) (.skipS 2))) (.cut .t 51 (.cut .s 39 (.skipS 3) (.skipS 2))
    (.cut .s 39 (.skipS 3) (.skipS 2)))))) (.cut .t 48 .leaf (.cut .b 3 (.cut .s 38 (.cut .t 51 .leaf (.cut .s 37
    .leaf (.skipS 2))) (.cut .t 51 (.cut .s 39 (.skipS 3) (.skipS 2)) (.cut .s 39 (.skipS 3) (.skipS 2))))
    .leaf)))))) (.cut .t 43 (.cut .c 2 (.cut .a 5 .leaf (.cut .s 45 (.cut .t 39 .order (.cut .b 3 .leaf (.cut .s 42
    (.cut .t 41 .order (.cut .a 6 .leaf (.cut .s 41 (.cut .t 42 (.skipT 2) (.cut .a 7 (.cut .d 2 .leaf (.cut .e 2
    .leaf (.cut .b 4 .leaf .leaf))) (.cut .d 2 (.cut .e 2 .leaf (.cut .b 4 .leaf .leaf)) (.cut .e 2 (.cut .b 4 .leaf
    .leaf) .leaf)))) (.skipS 2)))) .order))) .order)) (.cut .a 5 (.cut .s 45 (.cut .t 39 .order (.cut .b 3 (.cut .s
    42 (.cut .t 41 .order (.cut .s 41 (.cut .t 42 (.skipT 2) (.cut .c 3 (.cut .d 2 .leaf (.cut .e 2 .leaf .leaf))
    (.cut .d 2 (.cut .e 2 (.cut .c 4 .leaf .leaf) .leaf) .leaf))) (.skipS 2))) .order) (.cut .s 42 .leaf .order)))
    .order) (.cut .s 45 (.cut .t 39 .order (.cut .b 3 (.cut .s 42 .leaf .order) .leaf)) .order))) (.cut .c 2 (.cut
    .a 5 .leaf (.cut .s 45 (.cut .t 48 (.cut .b 3 .leaf (.cut .s 42 (.cut .t 45 (.cut .a 6 .leaf (.cut .s 41 (.cut
    .t 44 (.skipT 2) (.skipT 3)) (.skipS 2))) .leaf) .leaf)) .leaf) .leaf)) (.cut .a 5 (.cut .s 45 (.cut .t 48 (.cut
    .b 3 (.cut .s 42 (.cut .t 45 (.cut .s 41 (.cut .t 44 (.skipT 2) (.skipT 3)) (.skipS 2)) .leaf) .leaf) (.cut .s
    42 (.cut .t 45 (.cut .s 41 .leaf (.skipS 2)) (.cut .t 46 (.skipT 2) (.cut .s 41 (.cut .t 47 .leaf (.skipT 2))
    (.skipS 2)))) (.cut .t 45 (.cut .s 43 (.cut .t 44 (.skipT 2) (.skipT 3)) (.cut .t 44 .order (.skipT 3))) (.cut
    .s 43 (.cut .t 46 (.skipT 2) (.cut .t 47 (.cut .c 3 (.cut .d 2 .leaf (.cut .b 4 (.cut .e 2 .leaf .leaf) (.cut .e
    2 (.cut .b 5 .leaf .leaf) .leaf))) (.cut .d 2 (.cut .b 4 (.cut .e 2 .leaf .leaf) .leaf) .leaf)) (.skipT 2)))
    (.cut .t 46 (.skipT 2) (.cut .s 44 (.skipS 2) (.skipS 3))))))) (.cut .b 3 .leaf (.cut .s 42 (.cut .t 51 (.cut .s
    41 (.cut .t 49 (.skipT 7) (.cut .t 50 (.skipT 2) (.skipT 3))) (.skipS 2)) (.cut .s 41 (.cut .t 52 (.skipT 2)
    (.cut .t 53 (.cut .c 3 .leaf (.cut .d 2 .leaf (.cut .b 4 .leaf (.cut .e 2 .leaf (.cut .c 4 .leaf (.cut .b 5
    .leaf .leaf)))))) (.skipT 2))) (.skipS 2))) (.cut .t 51 (.cut .s 43 (.cut .t 49 (.skipT 7) (.cut .t 50 (.skipT
    2) (.skipT 3))) .leaf) .leaf)))) (.cut .t 48 (.cut .b 3 .leaf (.cut .t 45 .order (.cut .s 47 (.cut .t 46 .order
    .leaf) .order))) .leaf)) (.cut .s 45 (.cut .t 48 (.cut .b 3 (.cut .s 42 (.cut .t 45 .leaf (.cut .a 6 (.cut .t 46
    (.skipT 2) (.cut .s 41 .leaf (.skipS 2))) .leaf)) (.cut .t 45 (.cut .s 43 .leaf (.cut .a 6 (.cut .t 44 .order
    (.skipT 3)) .leaf)) (.cut .s 43 (.cut .a 6 (.cut .t 46 (.skipT 2) (.cut .t 47 (.cut .c 3 (.cut .d 2 (.cut .e 2
    .leaf .leaf) .leaf) .leaf) (.skipT 2))) .leaf) (.cut .a 6 (.cut .t 46 (.skipT 2) (.cut .s 44 (.skipS 2) (.skipS
    3))) (.cut .t 46 (.skipT 2) (.cut .s 44 (.skipS 2) (.skipS 3))))))) .leaf) (.cut .b 3 (.cut .s 42 (.cut .t 51
    (.cut .a 6 (.cut .s 41 (.cut .t 49 (.skipT 7) (.cut .t 50 (.skipT 2) (.skipT 3))) (.skipS 2)) (.cut .s 41 .leaf
    (.skipS 2))) (.cut .a 6 (.cut .s 41 (.cut .t 52 (.skipT 2) (.cut .t 53 (.cut .c 3 .leaf (.cut .d 2 .leaf (.cut
    .e 2 (.cut .c 4 .leaf (.cut .d 3 .leaf (.cut .c 5 .leaf .leaf))) .leaf))) (.skipT 2))) (.skipS 2)) (.cut .s 41
    (.cut .t 52 (.skipT 2) (.cut .t 53 (.cut .c 3 (.cut .a 7 (.cut .d 2 (.cut .e 2 .leaf .leaf) .leaf) .leaf) .leaf)
    (.skipT 2))) (.skipS 2)))) (.cut .t 51 (.cut .s 43 (.cut .a 6 (.cut .t 49 (.skipT 7) (.cut .t 50 (.skipT 2)
    (.skipT 3))) (.cut .t 49 (.skipT 7) (.cut .t 50 (.skipT 2) (.skipT 3)))) (.cut .a 6 (.cut .t 49 (.skipT 7)
    .leaf) (.cut .t 49 (.skipT 7) (.cut .s 44 (.skipS 2) (.skipS 3))))) (.cut .s 43 (.cut .a 6 .leaf (.cut .t 52
    (.skipT 2) (.cut .t 53 (.cut .c 3 (.cut .a 7 .leaf (.cut .d 2 .leaf (.cut .e 2 .leaf (.cut .a 8 (.cut .d 3 .leaf
    (.cut .e 3 (.cut .d 4 .leaf .leaf) .leaf)) .leaf)))) (.cut .a 7 (.cut .d 2 .leaf (.cut .e 2 (.cut .c 4 .leaf
    .leaf) .leaf)) (.cut .d 2 (.cut .e 2 (.cut .a 8 .leaf (.cut .c 4 (.cut .a 9 .leaf .leaf) .leaf)) .leaf) .leaf)))
    (.skipT 2)))) (.cut .a 6 .leaf (.cut .s 44 (.skipS 2) (.skipS 3)))))) (.cut .s 42 (.cut .t 51 .leaf (.cut .a 6
    (.cut .s 41 .leaf (.skipS 2)) .leaf)) (.cut .t 51 (.cut .s 43 .leaf (.cut .a 6 (.cut .t 49 (.skipT 7) (.cut .s
    44 (.skipS 2) (.skipS 3))) .leaf)) (.cut .s 43 (.cut .a 6 (.cut .t 52 (.skipT 2) (.cut .t 53 .leaf (.skipT 2)))
    .leaf) (.cut .a 6 (.cut .s 44 (.skipS 2) (.skipS 3)) (.cut .s 44 (.skipS 2) (.skipS 3)))))))) (.cut .t 48 (.cut
    .b 3 (.cut .t 45 .order (.cut .s 47 (.cut .a 6 (.cut .t 46 .order (.cut .s 46 (.skipS 2) .leaf)) (.cut .t 46
    .order (.cut .s 46 (.skipS 2) (.cut .t 47 .order (.skipT 2))))) .order)) (.cut .t 45 .order (.cut .s 47 (.cut .a
    6 (.cut .t 46 .order (.cut .s 46 (.skipS 2) (.cut .t 47 .order (.skipT 2)))) .leaf) .order))) (.cut .b 3 (.cut
    .t 51 (.cut .s 47 (.cut .a 6 .leaf (.cut .t 49 (.skipT 7) (.cut .s 46 (.skipS 2) (.cut .t 50 (.skipT 2) (.skipT
    3))))) (.cut .a 6 .leaf (.cut .s 48 (.skipS 2) .leaf))) .leaf) (.cut .t 51 (.cut .s 47 (.cut .a 6 (.cut .t 49
    (.skipT 7) (.cut .s 46 (.skipS 2) (.cut .t 50 (.skipT 2) (.skipT 3)))) (.cut .t 49 (.skipT 7) (.cut .s 46
    (.skipS 2) (.cut .t 50 (.skipT 2) (.skipT 3))))) (.cut .a 6 (.cut .s 48 (.skipS 2) (.cut .t 49 .order (.cut .s
    49 (.skipS 7) (.skipS 2)))) (.cut .s 48 (.skipS 2) (.cut .t 49 .order (.cut .s 49 (.skipS 7) (.skipS 2))))))
    (.cut .s 47 (.cut .a 6 (.cut .t 52 (.skipT 2) (.cut .s 46 (.skipS 2) (.cut .t 53 (.cut .c 3 .leaf (.cut .b 4
    (.cut .d 2 .leaf (.cut .e 2 .leaf (.cut .c 4 .leaf .leaf))) (.cut .d 2 (.cut .e 2 .leaf (.cut .c 4 .leaf (.cut
    .b 5 .leaf .leaf))) (.cut .e 2 (.cut .c 4 (.cut .b 5 .leaf .leaf) .leaf) .leaf)))) (.skipT 2)))) (.cut .t 52
    (.skipT 2) (.cut .s 46 (.skipS 2) (.cut .t 53 (.cut .c 3 (.cut .a 7 (.cut .b 4 (.cut .d 2 .leaf .leaf) .leaf)
    .leaf) .leaf) (.skipT 2))))) (.cut .a 6 (.cut .s 48 (.skipS 2) .leaf) (.cut .s 48 (.skipS 2) (.cut .t 52 (.skipT
    2) (.cut .s 49 (.skipS 7) (.skipS 2)))))))))))))))))) (.cut .b 2 .leaf (.cut .s 33 (.cut .t 110 (.cut .a 4 (.cut
    .s 28 (.cut .t 73 (.cut .c 2 .leaf (.cut .s 26 (.cut .t 62 (.cut .s 25 (.skipS 5) (.skipS 2)) (.cut .s 25
    (.skipS 5) (.skipS 2))) (.cut .t 62 (.cut .s 27 (.skipS 3) (.skipS 2)) .leaf))) .leaf) .leaf) (.cut .s 28 (.cut
    .t 73 (.cut .c 2 (.cut .s 26 (.cut .a 5 (.cut .t 62 (.cut .s 25 (.skipS 5) (.skipS 2)) (.cut .s 25 (.skipS 5)
    (.skipS 2))) (.cut .t 62 (.cut .s 25 (.skipS 5) (.skipS 2)) (.cut .s 25 (.skipS 5) (.skipS 2)))) (.cut .a 5
    (.cut .t 62 (.cut .s 27 (.skipS 3) (.skipS 2)) (.cut .s 27 (.skipS 3) (.skipS 2))) (.cut .t 62 (.cut .s 27
    (.skipS 3) (.skipS 2)) (.cut .s 27 (.skipS 3) (.skipS 2))))) (.cut .s 26 .leaf (.cut .a 5 (.cut .t 62 .leaf
    (.cut .s 27 (.skipS 3) (.skipS 2))) .leaf))) (.cut .c 2 (.cut .s 26 (.cut .a 5 (.cut .t 88 (.cut .s 25 (.skipS
    5) (.skipS 2)) .leaf) (.cut .t 88 (.cut .s 25 (.skipS 5) (.skipS 2)) (.cut .s 25 (.skipS 5) (.skipS 2)))) (.cut
    .a 5 .leaf (.cut .t 88 (.cut .s 27 (.skipS 3) (.skipS 2)) (.cut .s 27 (.skipS 3) (.skipS 2))))) (.cut .s 26
    (.cut .a 5 (.cut .t 88 (.cut .s 25 (.skipS 5) (.skipS 2)) (.cut .s 25 (.skipS 5) (.skipS 2))) .leaf) (.cut .a 5
    (.cut .t 88 (.cut .s 27 (.skipS 3) (.skipS 2)) (.cut .s 27 (.skipS 3) (.skipS 2))) (.cut .t 88 .leaf (.cut .s 27
    (.skipS 3) (.skipS 2))))))) (.cut .t 73 (.cut .c 2 (.cut .s 30 (.cut .a 5 (.cut .t 62 (.cut .s 29 (.cut .b 3
    .leaf (.cut .t 58 (.cut .t 56 (.cut .d 2 .leaf (.cut .t 55 (.skipT 5) (.skipT 2))) (.cut .d 2 .leaf (.cut .t 57
    (.skipT 3) (.skipT 2)))) .leaf)) (.skipS 2)) .leaf) (.cut .t 62 (.cut .s 29 (.cut .b 3 (.cut .t 58 (.cut .a 6
    (.cut .t 56 (.cut .d 2 .leaf .leaf) (.cut .d 2 .leaf (.cut .t 57 (.skipT 3) (.skipT 2)))) (.cut .t 56 .leaf
    (.cut .d 2 (.cut .t 57 (.skipT 3) (.skipT 2)) .leaf))) (.cut .a 6 .leaf (.cut .t 60 (.cut .d 2 (.cut .t 59 (.cut
    .a 7 .leaf (.cut .e 2 (.cut .a 8 .leaf .leaf) .leaf)) (.skipT 2)) .leaf) (.cut .d 2 .leaf (.cut .t 61 .leaf
    (.skipT 2)))))) .leaf) (.skipS 2)) (.cut .s 29 (.cut .b 3 (.cut .t 67 (.cut .a 6 .leaf (.cut .t 64 (.cut .d 2
    .leaf (.cut .t 63 (.skipT 3) (.skipT 2))) (.cut .d 2 .leaf (.cut .t 65 (.skipT 5) .leaf)))) .leaf) (.cut .t 67
    (.cut .a 6 (.cut .t 64 (.cut .d 2 (.cut .t 63 (.skipT 3) (.skipT 2)) .leaf) (.cut .d 2 (.cut .t 65 (.skipT 5)
    (.cut .t 66 (.skipT 2) .leaf)) .leaf)) .leaf) (.cut .a 6 (.cut .t 70 (.cut .d 2 .leaf (.cut .t 68 (.skipT 2)
    (.cut .t 69 (.skipT 3) (.skipT 2)))) (.cut .d 2 .leaf (.cut .t 71 (.cut .b 4 .leaf (.cut .e 2 (.cut .b 5 .leaf
    (.cut .d 3 (.cut .b 6 .leaf (.cut .b 7 .leaf .leaf)) .leaf)) .leaf)) (.cut .t 72 (.skipT 2) .leaf)))) (.cut .t
    70 (.cut .d 2 (.cut .t 68 (.skipT 2) (.cut .t 69 (.skipT 3) (.skipT 2))) .leaf) (.cut .d 2 (.cut .t 71 (.cut .a
    7 (.cut .b 4 .leaf (.cut .e 2 (.cut .b 5 .leaf .leaf) .leaf)) (.cut .b 4 (.cut .a 8 (.cut .e 2 .leaf .leaf)
    .leaf) .leaf)) (.cut .a 7 (.cut .t 72 (.skipT 2) .leaf) (.cut .t 72 (.skipT 2) (.cut .b 4 .leaf (.cut .a 8 (.cut
    .e 2 (.cut .b 5 .leaf .leaf) .leaf) .leaf))))) .leaf))))) (.skipS 2)))) (.cut .a 5 .leaf (.cut .t 62 (.cut .s 31
    (.cut .b 3 (.cut .t 58 (.cut .a 6 .leaf (.cut .t 56 (.cut .d 2 .leaf (.cut .t 55 (.skipT 5) (.skipT 2))) .leaf))
    .leaf) (.cut .t 58 (.cut .a 6 (.cut .t 56 (.cut .d 2 (.cut .t 55 (.skipT 5) (.skipT 2)) .leaf) (.cut .d 2 (.cut
    .t 57 (.skipT 3) (.skipT 2)) .leaf)) .leaf) (.cut .a 6 (.cut .t 60 (.cut .d 2 .leaf (.cut .t 59 .leaf (.skipT
    2))) (.cut .d 2 .leaf (.cut .t 61 (.cut .b 4 .leaf (.cut .e 2 (.cut .b 5 .leaf (.cut .d 3 .leaf .leaf)) .leaf))
    (.skipT 2)))) (.cut .t 60 (.cut .d 2 (.cut .t 59 .leaf (.skipT 2)) .leaf) (.cut .d 2 (.cut .t 61 (.cut .a 7
    (.cut .b 4 .leaf .leaf) .leaf) (.skipT 2)) .leaf))))) (.cut .b 3 .leaf (.cut .s 32 (.skipS 2) (.skipS 3))))
    (.cut .s 31 (.cut .b 3 .leaf (.cut .t 67 (.cut .a 6 .leaf (.cut .t 64 (.cut .d 2 (.cut .t 63 (.skipT 3) (.skipT
    2)) (.cut .t 63 (.skipT 3) (.skipT 2))) (.cut .d 2 (.cut .t 65 (.skipT 5) .leaf) (.cut .t 65 (.skipT 5) (.cut .t
    66 (.skipT 2) (.cut .a 7 (.cut .b 4 .leaf (.cut .e 2 .leaf (.cut .b 5 .leaf (.cut .d 3 .leaf .leaf)))) (.cut .b
    4 (.cut .e 2 .leaf (.cut .a 8 .leaf .leaf)) .leaf))))))) (.cut .a 6 .leaf (.cut .t 70 (.cut .d 2 .leaf (.cut .t
    68 (.skipT 2) (.cut .t 69 (.skipT 3) (.skipT 2)))) .leaf)))) (.cut .b 3 .leaf (.cut .s 32 (.skipS 2) (.skipS
    3))))))) (.cut .s 30 (.cut .a 5 (.cut .t 62 (.cut .s 29 .leaf (.skipS 2)) (.cut .s 29 (.cut .b 3 (.cut .t 67
    .leaf (.cut .t 70 .leaf (.cut .d 2 (.cut .c 3 (.cut .t 71 (.cut .e 2 .leaf .leaf) (.cut .t 72 (.skipT 2) .leaf))
    .leaf) .leaf))) .leaf) (.skipS 2))) .leaf) (.cut .a 5 (.cut .t 62 (.cut .s 31 (.cut .b 3 (.cut .t 58 .leaf (.cut
    .t 60 .leaf (.cut .d 2 (.cut .c 3 (.cut .t 61 .leaf (.skipT 2)) .leaf) .leaf))) .leaf) (.cut .b 3 (.cut .s 32
    (.skipS 2) (.skipS 3)) (.cut .s 32 (.skipS 2) (.skipS 3)))) (.cut .s 31 (.cut .b 3 (.cut .t 67 (.cut .t 64 (.cut
    .d 2 (.cut .c 3 .leaf (.cut .t 63 (.skipT 3) (.skipT 2))) .leaf) (.cut .d 2 (.cut .t 65 (.skipT 5) .leaf) (.cut
    .t 65 (.skipT 5) (.cut .c 3 (.cut .t 66 (.skipT 2) .leaf) .leaf)))) (.cut .t 70 (.cut .d 2 .leaf (.cut .t 68
    (.skipT 2) (.cut .c 3 .leaf (.cut .t 69 (.skipT 3) (.skipT 2))))) .leaf)) .leaf) (.cut .b 3 (.cut .s 32 (.skipS
    2) (.skipS 3)) (.cut .s 32 (.skipS 2) (.skipS 3))))) (.cut .t 62 .leaf (.cut .s 31 .leaf (.cut .b 3 (.cut .s 32
    (.skipS 2) (.skipS 3)) .leaf)))))) (.cut .c 2 (.cut .s 30 (.cut .a 5 .leaf (.cut .t 88 (.cut .s 29 (.cut .b 3
    .leaf (.cut .t 80 (.cut .a 6 .leaf (.cut .t 76 (.cut .d 2 (.cut .t 74 (.skipT 2) (.cut .a 7 .leaf (.cut .t 75
    (.skipT 3) (.skipT 2)))) (.cut .t 74 (.skipT 2) (.cut .a 7 (.cut .t 75 (.skipT 3) (.skipT 2)) .leaf))) (.cut .d
    2 .leaf (.cut .t 78 (.cut .a 7 (.cut .t 77 (.skipT 7) (.skipT 2)) (.cut .t 77 (.skipT 7) (.skipT 2))) (.cut .a 7
    (.cut .b 4 .leaf (.cut .t 79 (.cut .e 2 .leaf (.cut .b 5 .leaf (.cut .d 3 .leaf .leaf))) (.skipT 2))) (.cut .b 4
    (.cut .t 79 (.cut .a 8 .leaf (.cut .e 2 .leaf .leaf)) (.skipT 2)) (.cut .t 79 .leaf (.skipT 2)))))))) (.cut .a 6
    .leaf (.cut .t 84 (.cut .d 2 .leaf (.cut .t 82 (.cut .a 7 .leaf (.cut .b 4 .leaf (.cut .t 81 (.skipT 3) (.skipT
    2)))) (.cut .a 7 .leaf (.cut .b 4 .leaf (.cut .t 83 (.cut .a 8 .leaf (.cut .e 2 .leaf (.cut .b 5 .leaf (.cut .a
    9 .leaf (.cut .d 3 .leaf (.cut .a 10 .leaf (.cut .b 6 .leaf (.cut .a 11 (.cut .e 3 (.cut .d 4 .leaf (.cut .b 7
    .leaf (.cut .b 8 .leaf (.cut .d 5 (.cut .b 9 .leaf .leaf) .leaf)))) (.cut .d 4 (.cut .b 7 .leaf .leaf) .leaf))
    .leaf)))))))) (.skipT 2)))))) .leaf)))) (.skipS 2)) .leaf)) .leaf) (.cut .s 30 (.cut .a 5 (.cut .t 88 (.cut .s
    29 (.cut .b 3 (.cut .t 80 (.cut .t 76 (.cut .d 2 (.cut .c 3 .leaf (.cut .t 74 (.skipT 2) (.cut .t 75 (.skipT 3)
    (.skipT 2)))) .leaf) (.cut .d 2 .leaf (.cut .c 3 (.cut .t 78 (.cut .t 77 (.skipT 7) (.skipT 2)) .leaf) .leaf)))
    (.cut .t 84 (.cut .d 2 .leaf (.cut .c 3 .leaf (.cut .t 82 (.cut .t 81 (.skipT 3) (.skipT 2)) (.cut .t 83 (.cut
    .e 2 (.cut .c 4 .leaf (.cut .d 3 .leaf .leaf)) .leaf) (.skipT 2))))) .leaf)) .leaf) (.skipS 2)) (.cut .s 29
    (.cut .b 3 .leaf (.cut .t 98 (.cut .t 93 (.cut .d 2 (.cut .c 3 (.cut .t 90 (.cut .b 4 (.cut .t 89 .leaf (.skipT
    2)) .leaf) (.cut .b 4 .leaf (.cut .t 91 (.skipT 7) (.cut .t 92 (.skipT 2) (.skipT 3))))) .leaf) .leaf) (.cut .d
    2 (.cut .c 3 (.cut .t 95 (.cut .b 4 .leaf (.cut .t 94 (.skipT 2) (.skipT 5))) .leaf) (.cut .t 95 (.cut .b 4
    (.cut .t 94 (.skipT 2) (.skipT 5)) .leaf) (.cut .b 4 (.cut .t 96 (.skipT 2) (.cut .t 97 (.cut .e 2 .leaf (.cut
    .c 4 .leaf .leaf)) (.skipT 2))) .leaf))) .leaf)) (.cut .d 2 (.cut .t 104 (.cut .c 3 .leaf (.cut .t 101 (.cut .b
    4 .leaf (.cut .t 99 (.skipT 3) (.cut .t 100 (.skipT 2) (.cut .e 2 (.cut .c 4 .leaf (.cut .b 5 .leaf (.cut .b 6
    (.cut .c 5 .leaf .leaf) .leaf))) (.cut .c 4 (.cut .b 5 .leaf .leaf) .leaf))))) (.cut .b 4 .leaf (.cut .t 102
    (.skipT 2) .leaf)))) .leaf) (.cut .t 104 (.cut .c 3 (.cut .t 101 (.cut .b 4 (.cut .t 99 (.skipT 3) (.cut .t 100
    (.skipT 2) (.cut .e 2 .leaf .leaf))) .leaf) (.cut .b 4 .leaf (.cut .t 102 (.skipT 2) (.cut .t 103 .leaf (.skipT
    2))))) .leaf) (.cut .c 3 (.cut .t 107 (.cut .b 4 .leaf (.cut .t 105 (.skipT 3) (.cut .t 106 (.skipT 2) .leaf)))
    .leaf) (.cut .t 107 .leaf (.cut .b 4 (.cut .t 108 (.skipT 2) (.cut .t 109 (.cut .e 2 (.cut .c 4 .leaf (.cut .d 3
    (.cut .c 5 .leaf .leaf) .leaf)) .leaf) (.skipT 2))) .leaf))))))) (.skipS 2))) (.cut .t 88 (.cut .s 29 .leaf
    (.skipS 2)) (.cut .s 29 (.cut .b 3 (.cut .t 98 (.cut .a 6 (.cut .t 93 .leaf (.cut .d 2 (.cut .c 3 (.cut .t 95
    .leaf (.cut .t 96 (.skipT 2) (.cut .t 97 (.cut .e 2 .leaf .leaf) (.skipT 2)))) .leaf) .leaf)) .leaf) (.cut .a 6
    (.cut .d 2 (.cut .t 104 (.cut .c 3 .leaf (.cut .t 101 .leaf (.cut .t 102 (.skipT 2) (.cut .t 103 .leaf (.skipT
    2))))) (.cut .c 3 .leaf (.cut .t 107 (.cut .t 105 (.skipT 3) .leaf) .leaf))) (.cut .t 104 .leaf (.cut .c 3 (.cut
    .t 107 .leaf (.cut .t 108 (.skipT 2) (.cut .t 109 (.cut .e 2 (.cut .d 3 .leaf .leaf) .leaf) (.skipT 2))))
    .leaf))) (.cut .d 2 (.cut .t 104 .leaf (.cut .c 3 (.cut .a 7 (.cut .t 107 .leaf (.cut .t 108 (.skipT 2) (.cut .t
    109 .leaf (.skipT 2)))) .leaf) .leaf)) .leaf))) .leaf) (.skipS 2)))) (.cut .a 5 (.cut .t 88 (.cut .s 31 (.cut .b
    3 .leaf (.cut .t 80 (.cut .t 76 (.cut .d 2 (.cut .c 3 (.cut .t 74 (.skipT 2) (.cut .t 75 (.skipT 3) (.skipT 2)))
    .leaf) .leaf) (.cut .d 2 (.cut .c 3 (.cut .t 78 (.cut .t 77 (.skipT 7) (.skipT 2)) .leaf) (.cut .t 78 .leaf
    (.cut .b 4 (.cut .t 79 .leaf (.skipT 2)) .leaf))) .leaf)) (.cut .t 84 (.cut .d 2 (.cut .c 3 .leaf (.cut .t 82
    (.cut .b 4 .leaf (.cut .t 81 (.skipT 3) (.skipT 2))) (.cut .b 4 .leaf (.cut .t 83 (.cut .e 2 .leaf (.cut .c 4
    (.cut .b 5 .leaf .leaf) .leaf)) (.skipT 2))))) (.cut .c 3 (.cut .t 82 (.cut .b 4 (.cut .t 81 (.skipT 3) (.skipT
    2)) .leaf) (.cut .b 4 .leaf (.cut .t 83 .leaf (.skipT 2)))) .leaf)) (.cut .d 2 .leaf (.cut .c 3 (.cut .t 86
    (.cut .b 4 .leaf (.cut .t 85 (.skipT 5) (.skipT 2))) .leaf) (.cut .t 86 (.cut .b 4 (.cut .t 85 (.skipT 5)
    (.skipT 2)) .leaf) (.cut .b 4 (.cut .t 87 (.skipT 3) (.skipT 2)) .leaf))))))) (.cut .b 3 .leaf (.cut .s 32
    (.skipS 2) (.skipS 3)))) (.cut .s 31 (.cut .b 3 .leaf (.cut .t 98 (.cut .t 93 (.cut .d 2 .leaf (.cut .c 3 .leaf
    (.cut .t 90 (.cut .b 4 .leaf (.cut .t 89 .leaf (.skipT 2))) (.cut .b 4 .leaf (.cut .t 91 (.skipT 7) (.cut .t 92
    (.skipT 2) (.skipT 3))))))) .leaf) .leaf)) .leaf)) (.cut .t 88 (.cut .s 31 (.cut .b 3 (.cut .t 80 (.cut .a 6
    (.cut .t 76 .leaf (.cut .d 2 (.cut .c 3 (.cut .t 78 .leaf (.cut .t 79 .leaf (.skipT 2))) .leaf) .leaf)) .leaf)
    (.cut .a 6 (.cut .t 84 (.cut .d 2 (.cut .c 3 .leaf (.cut .t 82 .leaf (.cut .t 83 .leaf (.skipT 2)))) .leaf)
    (.cut .d 2 (.cut .c 3 .leaf (.cut .t 86 (.cut .t 85 (.skipT 5) (.skipT 2)) .leaf)) (.cut .c 3 (.cut .t 86 (.cut
    .t 85 (.skipT 5) (.skipT 2)) (.cut .t 87 (.skipT 3) (.skipT 2))) .leaf))) (.cut .t 84 .leaf (.cut .d 2 (.cut .c
    3 (.cut .t 86 .leaf (.cut .a 7 (.cut .t 87 (.skipT 3) (.skipT 2)) .leaf)) .leaf) .leaf)))) .leaf) (.cut .b 3
    (.cut .s 32 (.skipS 2) (.skipS 3)) (.cut .s 32 (.skipS 2) (.skipS 3)))) (.cut .s 31 (.cut .b 3 (.cut .t 98 (.cut
    .a 6 (.cut .t 93 (.cut .d 2 .leaf (.cut .c 3 .leaf (.cut .t 90 .leaf (.cut .t 91 (.skipT 7) (.cut .t 92 (.skipT
    2) (.skipT 3)))))) (.cut .d 2 .leaf (.cut .c 3 .leaf (.cut .t 95 (.cut .t 94 (.skipT 2) (.skipT 5)) .leaf))))
    (.cut .t 93 (.cut .d 2 (.cut .c 3 (.cut .t 90 (.cut .a 7 (.cut .t 89 (.cut .e 2 .leaf .leaf) (.skipT 2)) .leaf)
    (.cut .a 7 .leaf (.cut .t 91 (.skipT 7) (.cut .t 92 (.skipT 2) (.skipT 3))))) .leaf) .leaf) (.cut .d 2 (.cut .c
    3 (.cut .t 95 (.cut .a 7 .leaf (.cut .t 94 (.skipT 2) (.skipT 5))) .leaf) (.cut .t 95 (.cut .a 7 (.cut .t 94
    (.skipT 2) (.skipT 5)) .leaf) (.cut .a 7 (.cut .t 96 (.skipT 2) .leaf) (.cut .t 96 (.skipT 2) (.cut .t 97 .leaf
    (.skipT 2)))))) (.cut .c 3 (.cut .t 95 .leaf (.cut .a 7 (.cut .t 96 (.skipT 2) (.cut .t 97 .leaf (.skipT 2)))
    .leaf)) .leaf)))) (.cut .a 6 .leaf (.cut .t 104 (.cut .d 2 (.cut .c 3 .leaf (.cut .t 101 (.cut .a 7 .leaf (.cut
    .t 99 (.skipT 3) (.cut .t 100 (.skipT 2) (.cut .a 8 .leaf (.cut .e 2 (.cut .c 4 .leaf (.cut .a 9 .leaf (.cut .a
    10 .leaf .leaf))) (.cut .c 4 (.cut .a 9 .leaf .leaf) .leaf)))))) (.cut .a 7 .leaf (.cut .t 102 (.skipT 2)
    .leaf)))) (.cut .c 3 (.cut .t 101 (.cut .a 7 .leaf (.cut .t 99 (.skipT 3) (.cut .t 100 (.skipT 2) .leaf))) (.cut
    .a 7 .leaf (.cut .t 102 (.skipT 2) (.cut .t 103 (.cut .a 8 .leaf (.cut .e 2 (.cut .a 9 (.cut .d 3 .leaf .leaf)
    .leaf) .leaf)) (.skipT 2))))) .leaf)) (.cut .d 2 .leaf (.cut .c 3 .leaf (.cut .a 7 (.cut .t 107 (.cut .t 105
    (.skipT 3) (.cut .t 106 (.skipT 2) (.cut .e 2 .leaf (.cut .c 4 .leaf (.cut .d 3 .leaf .leaf))))) .leaf) (.cut .t
    107 .leaf (.cut .t 108 (.skipT 2) (.cut .t 109 .leaf (.skipT 2)))))))))) (.cut .t 98 .leaf (.cut .a 6 (.cut .t
    104 (.cut .d 2 (.cut .c 3 (.cut .t 101 .leaf (.cut .b 4 (.cut .t 102 (.skipT 2) (.cut .t 103 .leaf (.skipT 2)))
    .leaf)) .leaf) .leaf) (.cut .d 2 (.cut .c 3 (.cut .t 107 (.cut .b 4 .leaf (.cut .t 105 (.skipT 3) (.cut .t 106
    (.skipT 2) .leaf))) (.cut .b 4 .leaf (.cut .t 108 (.skipT 2) (.cut .t 109 (.cut .e 2 .leaf (.cut .b 5 .leaf
    .leaf)) (.skipT 2))))) .leaf) .leaf)) .leaf))) (.cut .b 3 (.cut .s 32 (.skipS 2) (.skipS 3)) (.cut .s 32 (.skipS
    2) (.skipS 3))))))))))) (.cut .a 4 .leaf (.cut .s 28 (.cut .t 222 (.cut .c 2 (.cut .s 26 (.cut .a 5 .leaf (.cut
    .t 148 (.cut .s 25 (.skipS 5) (.skipS 2)) (.cut .s 25 (.skipS 5) (.skipS 2)))) .leaf) (.cut .s 26 (.cut .a 5
    (.cut .t 148 (.cut .s 25 (.skipS 5) (.skipS 2)) (.cut .s 25 (.skipS 5) (.skipS 2))) (.cut .t 148 (.cut .s 25
    (.skipS 5) (.skipS 2)) (.cut .s 25 (.skipS 5) (.skipS 2)))) (.cut .a 5 (.cut .t 148 (.cut .s 27 (.skipS 3)
    (.skipS 2)) (.cut .s 27 (.skipS 3) (.skipS 2))) (.cut .t 148 (.cut .s 27 (.skipS 3) (.skipS 2)) (.cut .s 27
    (.skipS 3) (.skipS 2)))))) (.cut .c 2 .leaf (.cut .s 26 (.cut .a 5 (.cut .t 446 (.cut .s 25 (.skipS 5) (.skipS
    2)) .leaf) (.cut .t 446 (.cut .s 25 (.skipS 5) (.skipS 2)) (.cut .s 25 (.skipS 5) (.skipS 2)))) (.cut .a 5 .leaf
    (.cut .t 446 (.cut .s 27 (.skipS 3) (.skipS 2)) (.cut .s 27 (.skipS 3) (.skipS 2))))))) (.cut .t 222 (.cut .c 2
    .leaf (.cut .s 30 (.cut .a 5 (.cut .t 148 (.cut .s 29 (.cut .b 3 .leaf (.cut .t 126 (.cut .d 2 .leaf (.cut .t
    118 (.cut .c 3 .leaf (.cut .t 114 (.cut .b 4 .leaf (.cut .t 112 .leaf (.cut .t 113 .leaf (.skipT 2)))) (.cut .b
    4 .leaf (.cut .t 116 (.cut .t 115 (.skipT 5) (.skipT 2)) .leaf)))) .leaf)) .leaf)) (.skipS 2)) .leaf) (.cut .t
    148 (.cut .s 29 (.cut .b 3 (.cut .t 126 (.cut .a 6 (.cut .d 2 .leaf (.cut .t 118 (.cut .c 3 .leaf (.cut .t 114
    .leaf (.cut .t 116 .leaf (.cut .t 117 (.skipT 3) (.skipT 2))))) (.cut .c 3 .leaf (.cut .t 122 (.cut .t 120 (.cut
    .t 119 (.skipT 7) (.skipT 2)) (.cut .t 121 (.skipT 11) (.skipT 2))) .leaf)))) (.cut .d 2 (.cut .t 118 (.cut .c 3
    (.cut .t 114 (.cut .a 7 .leaf (.cut .t 112 .leaf (.cut .t 113 .leaf (.skipT 2)))) (.cut .a 7 .leaf (.cut .t 116
    (.cut .t 115 (.skipT 5) (.skipT 2)) (.cut .t 117 (.skipT 3) (.skipT 2))))) (.cut .t 114 .leaf (.cut .a 7 (.cut
    .t 116 .leaf (.cut .t 117 (.skipT 3) (.skipT 2))) .leaf))) (.cut .c 3 .leaf (.cut .a 7 (.cut .t 122 (.cut .t 120
    (.cut .t 119 (.skipT 7) (.skipT 2)) (.cut .t 121 (.skipT 11) (.skipT 2))) .leaf) (.cut .t 122 .leaf (.cut .t 124
    .leaf (.cut .a 8 (.cut .t 125 (.skipT 5) (.skipT 2)) .leaf)))))) (.cut .t 118 .leaf (.cut .c 3 (.cut .a 7 (.cut
    .t 122 .leaf (.cut .t 124 .leaf (.cut .t 125 (.skipT 5) (.skipT 2)))) .leaf) .leaf)))) (.cut .a 6 .leaf (.cut .d
    2 (.cut .t 136 (.cut .c 3 .leaf (.cut .t 131 (.cut .a 7 .leaf (.cut .t 128 (.cut .a 8 (.cut .t 127 (.cut .c 4
    .leaf (.cut .e 2 .leaf .leaf)) (.skipT 2)) (.cut .t 127 .leaf (.skipT 2))) (.cut .t 129 (.skipT 3) (.cut .a 8
    .leaf (.cut .t 130 (.skipT 2) .leaf))))) .leaf)) .leaf) (.cut .t 136 (.cut .c 3 (.cut .t 131 (.cut .a 7 (.cut .t
    128 (.cut .t 127 (.cut .e 2 .leaf (.cut .d 3 .leaf .leaf)) (.skipT 2)) .leaf) .leaf) (.cut .a 7 .leaf (.cut .t
    133 (.cut .a 8 (.cut .t 132 (.skipT 2) (.skipT 7)) .leaf) (.cut .t 134 (.skipT 2) (.cut .a 8 .leaf (.cut .t 135
    (.skipT 3) (.skipT 2))))))) .leaf) (.cut .c 3 (.cut .t 142 (.cut .a 7 .leaf (.cut .t 139 (.cut .t 137 (.cut .a 8
    .leaf (.cut .a 9 .leaf (.cut .e 2 .leaf (.cut .d 3 (.cut .a 10 .leaf (.cut .a 11 .leaf .leaf)) .leaf)))) .leaf)
    .leaf)) .leaf) (.cut .t 142 (.cut .a 7 (.cut .t 139 (.cut .t 137 .leaf (.cut .t 138 (.skipT 2) (.cut .c 4 (.cut
    .e 2 (.cut .d 3 .leaf .leaf) .leaf) .leaf))) (.cut .t 140 (.skipT 2) (.cut .t 141 (.skipT 3) (.skipT 2))))
    .leaf) (.cut .a 7 .leaf (.cut .t 145 .leaf (.cut .a 8 (.cut .t 146 (.skipT 2) (.cut .t 147 (.skipT 3) (.skipT
    2))) .leaf))))))))) (.cut .t 126 .leaf (.cut .a 6 (.cut .d 2 (.cut .t 136 (.cut .c 3 (.cut .t 131 .leaf (.cut .b
    4 (.cut .t 133 (.cut .t 132 (.skipT 2) (.skipT 7)) (.cut .t 134 (.skipT 2) .leaf)) .leaf)) .leaf) (.cut .c 3
    (.cut .t 142 (.cut .b 4 .leaf (.cut .t 139 .leaf (.cut .t 140 (.skipT 2) (.cut .t 141 (.skipT 3) (.skipT 2)))))
    (.cut .b 4 .leaf (.cut .t 145 (.cut .t 143 (.skipT 11) .leaf) .leaf))) (.cut .t 142 .leaf (.cut .b 4 (.cut .t
    145 .leaf (.cut .t 146 (.skipT 2) (.cut .t 147 (.skipT 3) (.skipT 2)))) .leaf)))) .leaf) .leaf))) (.skipS 2))
    (.cut .s 29 (.cut .b 3 (.cut .t 178 (.cut .a 6 .leaf (.cut .d 2 .leaf (.cut .t 162 (.cut .c 3 .leaf (.cut .t 155
    (.cut .a 7 .leaf (.cut .t 151 (.cut .a 8 (.cut .t 149 (.cut .c 4 .leaf (.cut .e 2 (.cut .d 3 .leaf .leaf)
    .leaf)) (.cut .t 150 (.skipT 2) .leaf)) (.cut .t 149 .leaf (.cut .t 150 (.skipT 2) (.cut .c 4 (.cut .a 9 (.cut
    .e 2 (.cut .d 3 .leaf (.cut .d 4 .leaf .leaf)) .leaf) .leaf) .leaf)))) (.cut .t 153 (.cut .a 8 .leaf (.cut .t
    152 (.skipT 2) (.skipT 3))) (.cut .a 8 .leaf (.cut .t 154 (.skipT 2) (.skipT 5)))))) .leaf)) .leaf))) .leaf)
    (.cut .t 178 (.cut .a 6 (.cut .d 2 (.cut .t 162 (.cut .c 3 .leaf (.cut .t 155 (.cut .b 4 (.cut .t 151 (.cut .t
    149 (.cut .c 4 .leaf .leaf) (.cut .t 150 (.skipT 2) .leaf)) .leaf) .leaf) (.cut .b 4 .leaf (.cut .t 158 (.cut .t
    156 (.skipT 2) (.cut .t 157 .leaf (.skipT 2))) (.cut .t 160 (.cut .t 159 (.skipT 3) (.skipT 2)) (.cut .t 161
    (.skipT 7) (.skipT 2))))))) .leaf) (.cut .t 162 (.cut .c 3 (.cut .t 155 .leaf (.cut .b 4 (.cut .t 158 (.cut .t
    156 (.skipT 2) (.cut .t 157 .leaf (.skipT 2))) (.cut .t 160 (.cut .t 159 (.skipT 3) (.skipT 2)) .leaf)) .leaf))
    .leaf) (.cut .c 3 (.cut .t 170 (.cut .b 4 .leaf (.cut .t 166 .leaf (.cut .t 168 .leaf (.cut .t 169 (.skipT 13)
    (.skipT 2))))) (.cut .b 4 .leaf (.cut .t 174 (.cut .t 172 (.cut .t 171 (.skipT 3) (.skipT 2)) (.cut .t 173 (.cut
    .b 5 .leaf (.cut .d 3 .leaf (.cut .e 2 .leaf .leaf))) (.skipT 2))) .leaf))) .leaf))) (.cut .d 2 (.cut .t 162
    (.cut .c 3 (.cut .t 155 .leaf (.cut .a 7 (.cut .b 4 (.cut .t 158 .leaf (.cut .t 160 (.cut .t 159 (.skipT 3)
    (.skipT 2)) .leaf)) .leaf) .leaf)) .leaf) (.cut .c 3 (.cut .a 7 (.cut .t 170 (.cut .b 4 .leaf (.cut .t 166 .leaf
    (.cut .t 168 .leaf (.cut .t 169 (.skipT 13) (.skipT 2))))) (.cut .b 4 .leaf (.cut .t 174 (.cut .t 172 (.cut .t
    171 (.skipT 3) (.skipT 2)) (.cut .t 173 (.cut .b 5 .leaf (.cut .e 2 .leaf (.cut .b 6 .leaf .leaf))) (.skipT 2)))
    .leaf))) (.cut .t 170 (.cut .b 4 (.cut .t 166 .leaf (.cut .a 8 (.cut .t 168 .leaf (.cut .t 169 (.skipT 13)
    (.skipT 2))) .leaf)) .leaf) (.cut .b 4 (.cut .t 174 (.cut .a 8 (.cut .t 172 (.cut .t 171 (.skipT 3) (.skipT 2))
    .leaf) (.cut .t 172 .leaf (.cut .t 173 .leaf (.skipT 2)))) (.cut .a 8 .leaf (.cut .t 176 (.cut .t 175 (.skipT 5)
    (.skipT 2)) (.cut .t 177 (.skipT 3) (.skipT 2))))) .leaf))) .leaf)) .leaf)) (.cut .a 6 (.cut .d 2 .leaf (.cut .t
    198 (.cut .c 3 .leaf (.cut .t 188 (.cut .b 4 (.cut .t 183 (.cut .t 180 (.cut .t 179 .leaf (.skipT 2)) (.cut .t
    181 (.cut .c 4 (.cut .d 3 .leaf (.cut .e 2 (.cut .d 4 .leaf .leaf) .leaf)) .leaf) (.cut .t 182 (.skipT 2)
    (.skipT 3)))) (.cut .t 185 (.cut .t 184 (.skipT 2) (.skipT 5)) .leaf)) .leaf) (.cut .b 4 .leaf (.cut .t 193
    (.cut .t 190 .leaf (.cut .t 191 .leaf (.cut .t 192 (.skipT 2) .leaf))) (.cut .t 195 (.cut .t 194 (.skipT 2)
    (.skipT 3)) (.cut .t 196 (.skipT 2) (.cut .t 197 (.cut .c 4 (.cut .b 5 .leaf (.cut .d 3 (.cut .e 2 .leaf .leaf)
    .leaf)) (.cut .b 5 (.cut .d 3 (.cut .e 2 .leaf .leaf) .leaf) .leaf)) (.skipT 2)))))))) (.cut .c 3 .leaf (.cut .t
    209 (.cut .b 4 .leaf (.cut .t 203 (.cut .t 200 (.cut .t 199 (.cut .c 4 (.cut .b 5 .leaf (.cut .d 3 .leaf (.cut
    .e 2 .leaf (.cut .b 6 .leaf .leaf)))) (.cut .b 5 (.cut .d 3 .leaf (.cut .e 2 .leaf .leaf)) (.cut .d 3 (.cut .e 2
    (.cut .b 6 (.cut .c 5 .leaf .leaf) .leaf) .leaf) .leaf))) (.skipT 2)) (.cut .t 201 (.skipT 3) (.cut .c 4 .leaf
    (.cut .t 202 (.skipT 2) (.skipT 7))))) .leaf)) .leaf)))) (.cut .d 2 (.cut .t 198 (.cut .c 3 (.cut .a 7 .leaf
    (.cut .t 188 (.cut .b 4 .leaf (.cut .t 183 (.cut .a 8 (.cut .t 180 .leaf (.cut .t 181 .leaf (.cut .t 182 (.skipT
    2) (.skipT 3)))) .leaf) (.cut .a 8 (.cut .t 185 (.cut .t 184 (.skipT 2) (.skipT 5)) (.cut .t 186 (.skipT 2)
    .leaf)) (.cut .t 185 .leaf (.cut .t 186 (.skipT 2) (.cut .t 187 (.skipT 11) (.skipT 2))))))) (.cut .b 4 .leaf
    (.cut .t 193 (.cut .a 8 .leaf (.cut .t 190 (.cut .t 189 (.skipT 3) (.skipT 2)) (.cut .t 191 (.cut .b 5 (.cut .a
    9 .leaf (.cut .e 2 .leaf (.cut .a 10 .leaf (.cut .a 11 .leaf .leaf)))) (.cut .a 9 (.cut .e 2 .leaf (.cut .b 6
    .leaf .leaf)) .leaf)) (.cut .t 192 (.skipT 2) (.cut .b 5 .leaf (.cut .a 9 .leaf (.cut .e 2 .leaf (.cut .a 10
    .leaf (.cut .b 6 (.cut .a 11 .leaf .leaf) .leaf))))))))) .leaf)))) (.cut .a 7 (.cut .t 188 (.cut .b 4 (.cut .t
    183 (.cut .t 180 (.cut .t 179 .leaf (.skipT 2)) (.cut .t 181 (.cut .c 4 (.cut .e 2 .leaf .leaf) .leaf) (.cut .t
    182 (.skipT 2) (.skipT 3)))) (.cut .t 185 (.cut .t 184 (.skipT 2) (.skipT 5)) .leaf)) .leaf) (.cut .b 4 .leaf
    (.cut .t 193 .leaf (.cut .t 195 (.cut .t 194 (.skipT 2) (.skipT 3)) (.cut .t 196 (.skipT 2) (.cut .t 197 (.cut
    .c 4 (.cut .b 5 .leaf .leaf) .leaf) (.skipT 2))))))) (.cut .t 188 .leaf (.cut .b 4 (.cut .t 193 .leaf (.cut .a 8
    (.cut .t 195 (.cut .t 194 (.skipT 2) (.skipT 3)) (.cut .t 196 (.skipT 2) (.cut .t 197 (.cut .c 4 .leaf .leaf)
    (.skipT 2)))) .leaf)) .leaf)))) (.cut .c 3 .leaf (.cut .a 7 (.cut .t 209 (.cut .b 4 .leaf (.cut .t 203 (.cut .t
    200 (.cut .t 199 (.cut .c 4 .leaf (.cut .b 5 (.cut .e 2 .leaf (.cut .c 5 .leaf .leaf)) .leaf)) (.skipT 2)) (.cut
    .t 201 (.skipT 3) .leaf)) .leaf)) .leaf) (.cut .t 209 (.cut .b 4 (.cut .t 203 (.cut .a 8 .leaf (.cut .t 200
    (.cut .t 199 .leaf (.skipT 2)) (.cut .t 201 (.skipT 3) (.cut .c 4 (.cut .t 202 (.skipT 2) (.skipT 7)) (.cut .t
    202 (.skipT 2) (.skipT 7)))))) (.cut .a 8 .leaf (.cut .t 206 (.cut .t 204 (.skipT 2) (.cut .c 4 .leaf (.cut .t
    205 (.skipT 5) (.skipT 2)))) (.cut .t 207 (.skipT 3) .leaf)))) .leaf) (.cut .b 4 .leaf (.cut .t 215 (.cut .a 8
    (.cut .t 212 (.cut .t 210 (.skipT 2) (.cut .c 4 (.cut .b 5 (.cut .t 211 .leaf (.skipT 2)) .leaf) .leaf)) (.cut
    .t 213 (.skipT 3) (.cut .c 4 (.cut .b 5 .leaf (.cut .t 214 (.skipT 2) (.skipT 5))) (.cut .b 5 (.cut .t 214
    (.skipT 2) (.skipT 5)) .leaf)))) .leaf) (.cut .a 8 (.cut .t 218 (.cut .t 216 (.skipT 2) (.cut .c 4 .leaf (.cut
    .b 5 .leaf (.cut .t 217 (.skipT 7) (.skipT 2))))) (.cut .t 220 (.cut .c 4 .leaf (.cut .b 5 .leaf (.cut .t 219
    (.skipT 3) (.skipT 2)))) .leaf)) (.cut .t 218 (.cut .t 216 (.skipT 2) (.cut .c 4 (.cut .b 5 (.cut .a 9 (.cut .t
    217 (.skipT 7) (.skipT 2)) .leaf) .leaf) .leaf)) (.cut .t 220 (.cut .c 4 (.cut .b 5 (.cut .a 9 (.cut .t 219
    (.skipT 3) (.skipT 2)) (.cut .t 219 (.skipT 3) (.skipT 2))) .leaf) .leaf) (.cut .c 4 (.cut .b 5 (.cut .a 9 .leaf
    (.cut .t 221 (.skipT 13) (.skipT 2))) (.cut .a 9 (.cut .t 221 (.skipT 13) (.skipT 2)) .leaf)) (.cut .b 5 (.cut
    .a 9 (.cut .t 221 (.skipT 13) (.skipT 2)) .leaf) .leaf))))))))))) (.cut .t 198 (.cut .c 3 (.cut .a 7 (.cut .t
    188 .leaf (.cut .b 4 (.cut .t 193 .leaf (.cut .t 195 .leaf (.cut .t 196 (.skipT 2) (.cut .t 197 (.cut .d 3 (.cut
    .e 2 .leaf .leaf) .leaf) (.skipT 2))))) .leaf)) .leaf) .leaf) (.cut .c 3 (.cut .a 7 (.cut .t 209 (.cut .b 4
    (.cut .t 203 (.cut .t 200 (.cut .t 199 (.cut .d 3 .leaf (.cut .e 2 .leaf .leaf)) (.skipT 2)) .leaf) .leaf)
    .leaf) (.cut .b 4 .leaf (.cut .t 215 (.cut .t 212 .leaf (.cut .t 213 (.skipT 3) (.cut .b 5 (.cut .t 214 (.skipT
    2) (.skipT 5)) .leaf))) (.cut .t 218 (.cut .t 216 (.skipT 2) (.cut .b 5 .leaf (.cut .t 217 (.skipT 7) (.skipT
    2)))) (.cut .t 220 (.cut .b 5 .leaf (.cut .t 219 (.skipT 3) (.skipT 2))) .leaf))))) (.cut .t 209 .leaf (.cut .b
    4 (.cut .t 215 (.cut .a 8 (.cut .t 212 .leaf (.cut .t 213 (.skipT 3) (.cut .t 214 (.skipT 2) (.skipT 5))))
    .leaf) (.cut .a 8 (.cut .t 218 (.cut .t 216 (.skipT 2) .leaf) .leaf) (.cut .t 218 .leaf (.cut .t 220 (.cut .a 9
    (.cut .t 219 (.skipT 3) (.skipT 2)) .leaf) (.cut .a 9 (.cut .t 221 (.skipT 13) (.skipT 2)) (.cut .t 221 (.skipT
    13) (.skipT 2))))))) .leaf))) .leaf)))))) (.skipS 2)))) (.cut .a 5 .leaf (.cut .t 148 (.cut .s 31 (.cut .b 3
    (.cut .t 126 (.cut .a 6 .leaf (.cut .t 118 (.cut .d 2 .leaf (.cut .c 3 .leaf (.cut .t 114 (.cut .a 7 .leaf (.cut
    .t 112 (.cut .t 111 (.skipT 3) (.skipT 2)) (.cut .t 113 (.cut .a 8 .leaf (.cut .e 2 (.cut .c 4 .leaf (.cut .a 9
    .leaf (.cut .d 3 (.cut .a 10 .leaf .leaf) .leaf))) (.cut .c 4 (.cut .a 9 .leaf (.cut .d 3 (.cut .a 10 .leaf
    .leaf) .leaf)) .leaf))) (.skipT 2)))) .leaf))) .leaf)) .leaf) (.cut .t 126 (.cut .a 6 (.cut .t 118 (.cut .d 2
    (.cut .c 3 .leaf (.cut .t 114 (.cut .b 4 (.cut .t 112 (.cut .t 111 (.skipT 3) (.skipT 2)) (.cut .t 113 (.cut .e
    2 (.cut .c 4 .leaf (.cut .c 5 .leaf .leaf)) .leaf) (.skipT 2))) .leaf) (.cut .b 4 .leaf (.cut .t 116 .leaf (.cut
    .t 117 (.skipT 3) (.skipT 2)))))) (.cut .c 3 (.cut .t 114 .leaf (.cut .b 4 (.cut .t 116 (.cut .t 115 (.skipT 5)
    (.skipT 2)) (.cut .t 117 (.skipT 3) (.skipT 2))) .leaf)) .leaf)) (.cut .d 2 (.cut .c 3 .leaf (.cut .t 122 (.cut
    .b 4 .leaf (.cut .t 120 (.cut .t 119 (.skipT 7) (.skipT 2)) .leaf)) .leaf)) (.cut .c 3 (.cut .t 122 (.cut .b 4
    .leaf (.cut .t 120 .leaf (.cut .t 121 (.skipT 11) (.skipT 2)))) (.cut .b 4 .leaf (.cut .t 124 (.cut .t 123
    (.skipT 3) (.skipT 2)) .leaf))) (.cut .t 122 .leaf (.cut .b 4 (.cut .t 124 .leaf (.cut .t 125 (.skipT 5) (.skipT
    2))) .leaf))))) (.cut .t 118 (.cut .d 2 (.cut .c 3 (.cut .t 114 .leaf (.cut .a 7 (.cut .b 4 (.cut .t 116 .leaf
    (.cut .t 117 (.skipT 3) (.skipT 2))) .leaf) .leaf)) .leaf) .leaf) (.cut .d 2 (.cut .c 3 (.cut .a 7 (.cut .t 122
    (.cut .b 4 (.cut .t 120 (.cut .t 119 (.skipT 7) (.skipT 2)) .leaf) .leaf) (.cut .b 4 .leaf (.cut .t 124 (.cut .t
    123 (.skipT 3) (.skipT 2)) (.cut .t 125 (.skipT 5) (.skipT 2))))) (.cut .t 122 .leaf (.cut .b 4 (.cut .t 124
    (.cut .a 8 (.cut .t 123 (.skipT 3) (.skipT 2)) .leaf) (.cut .a 8 (.cut .t 125 (.skipT 5) (.skipT 2)) (.cut .t
    125 (.skipT 5) (.skipT 2)))) .leaf))) .leaf) .leaf))) (.cut .a 6 (.cut .t 136 (.cut .d 2 .leaf (.cut .c 3 .leaf
    (.cut .t 131 (.cut .b 4 (.cut .t 128 (.cut .t 127 (.cut .c 4 (.cut .e 2 (.cut .d 3 .leaf .leaf) .leaf) .leaf)
    (.skipT 2)) (.cut .t 129 (.skipT 3) .leaf)) .leaf) (.cut .b 4 .leaf (.cut .t 133 (.cut .t 132 (.skipT 2) (.skipT
    7)) (.cut .t 134 (.skipT 2) (.cut .t 135 (.skipT 3) (.skipT 2)))))))) (.cut .d 2 .leaf (.cut .c 3 .leaf (.cut .t
    142 (.cut .b 4 .leaf (.cut .t 139 (.cut .t 137 (.cut .c 4 .leaf (.cut .b 5 .leaf (.cut .e 2 (.cut .d 3 .leaf
    (.cut .b 6 (.cut .c 5 .leaf .leaf) .leaf)) .leaf))) (.cut .t 138 (.skipT 2) .leaf)) .leaf)) .leaf)))) (.cut .t
    136 (.cut .d 2 (.cut .c 3 (.cut .t 131 (.cut .a 7 .leaf (.cut .b 4 (.cut .t 128 (.cut .a 8 .leaf (.cut .t 127
    (.cut .a 9 (.cut .e 2 .leaf .leaf) .leaf) (.skipT 2))) .leaf) (.cut .t 128 .leaf (.cut .t 129 (.skipT 3) (.cut
    .a 8 (.cut .t 130 (.skipT 2) .leaf) .leaf))))) (.cut .a 7 .leaf (.cut .b 4 .leaf (.cut .t 133 (.cut .a 8 (.cut
    .t 132 (.skipT 2) (.skipT 7)) (.cut .t 132 (.skipT 2) (.skipT 7))) (.cut .t 134 (.skipT 2) (.cut .a 8 .leaf
    (.cut .t 135 (.skipT 3) (.skipT 2)))))))) (.cut .t 131 (.cut .a 7 (.cut .b 4 (.cut .t 128 .leaf (.cut .t 129
    (.skipT 3) (.cut .t 130 (.skipT 2) (.cut .c 4 .leaf .leaf)))) .leaf) .leaf) (.cut .a 7 (.cut .b 4 (.cut .t 133
    (.cut .t 132 (.skipT 2) (.skipT 7)) .leaf) .leaf) .leaf))) (.cut .c 3 (.cut .t 131 .leaf (.cut .a 7 (.cut .b 4
    (.cut .t 133 .leaf (.cut .t 134 (.skipT 2) (.cut .t 135 (.skipT 3) (.skipT 2)))) .leaf) .leaf)) .leaf)) (.cut .d
    2 (.cut .c 3 (.cut .t 142 (.cut .a 7 .leaf (.cut .b 4 .leaf (.cut .t 139 (.cut .t 137 (.cut .a 8 .leaf (.cut .b
    5 .leaf (.cut .a 9 .leaf (.cut .e 2 .leaf (.cut .a 10 .leaf (.cut .b 6 .leaf (.cut .a 11 .leaf (.cut .a 12 .leaf
    (.cut .b 7 (.cut .a 13 .leaf (.cut .e 3 .leaf .leaf)) .leaf))))))))) .leaf) .leaf))) .leaf) (.cut .t 142 (.cut
    .a 7 (.cut .b 4 .leaf (.cut .t 139 (.cut .t 137 .leaf (.cut .t 138 (.skipT 2) (.cut .c 4 (.cut .b 5 .leaf (.cut
    .e 2 .leaf .leaf)) (.cut .b 5 (.cut .e 2 .leaf .leaf) .leaf)))) (.cut .t 140 (.skipT 2) (.cut .t 141 (.skipT 3)
    (.skipT 2))))) (.cut .b 4 (.cut .t 139 (.cut .t 137 .leaf (.cut .a 8 (.cut .t 138 (.skipT 2) (.cut .c 4 .leaf
    (.cut .e 2 .leaf .leaf))) (.cut .t 138 (.skipT 2) .leaf))) (.cut .a 8 .leaf (.cut .t 140 (.skipT 2) (.cut .t 141
    (.skipT 3) (.skipT 2))))) .leaf)) (.cut .a 7 .leaf (.cut .b 4 (.cut .t 145 (.cut .a 8 .leaf (.cut .t 143 (.skipT
    11) .leaf)) .leaf) (.cut .t 145 (.cut .a 8 (.cut .t 143 (.skipT 11) (.cut .t 144 (.skipT 2) (.skipT 5))) .leaf)
    (.cut .a 8 (.cut .t 146 (.skipT 2) (.cut .t 147 (.skipT 3) (.skipT 2))) (.cut .t 146 (.skipT 2) (.cut .t 147
    (.skipT 3) (.skipT 2))))))))) (.cut .c 3 (.cut .t 142 (.cut .a 7 (.cut .b 4 .leaf .leaf) .leaf) (.cut .a 7 (.cut
    .b 4 .leaf (.cut .t 145 (.cut .t 143 (.skipT 11) (.cut .t 144 (.skipT 2) (.skipT 5))) (.cut .t 146 (.skipT 2)
    .leaf))) (.cut .b 4 (.cut .t 145 (.cut .a 8 (.cut .t 143 (.skipT 11) (.cut .t 144 (.skipT 2) (.skipT 5))) (.cut
    .t 143 (.skipT 11) (.cut .t 144 (.skipT 2) (.skipT 5)))) (.cut .a 8 .leaf (.cut .t 146 (.skipT 2) (.cut .t 147
    (.skipT 3) (.skipT 2))))) .leaf))) .leaf)))))) (.cut .b 3 .leaf (.cut .s 32 (.skipS 2) (.skipS 3)))) (.cut .s 31
    (.cut .b 3 .leaf (.cut .t 178 (.cut .a 6 .leaf (.cut .t 162 (.cut .d 2 (.cut .c 3 .leaf (.cut .t 155 (.cut .a 7
    .leaf (.cut .b 4 .leaf (.cut .t 151 (.cut .a 8 (.cut .t 149 (.cut .c 4 .leaf (.cut .b 5 .leaf (.cut .e 2 .leaf
    .leaf))) .leaf) (.cut .t 149 (.cut .c 4 (.cut .b 5 (.cut .a 9 (.cut .e 2 .leaf .leaf) .leaf) .leaf) .leaf) (.cut
    .t 150 (.skipT 2) (.cut .c 4 (.cut .b 5 .leaf (.cut .a 9 .leaf (.cut .e 2 (.cut .a 10 .leaf .leaf) .leaf)))
    (.cut .b 5 (.cut .a 9 (.cut .e 2 .leaf (.cut .c 5 .leaf .leaf)) (.cut .e 2 (.cut .a 10 (.cut .c 5 .leaf .leaf)
    .leaf) .leaf)) .leaf))))) (.cut .t 153 (.cut .a 8 .leaf (.cut .t 152 (.skipT 2) (.skipT 3))) (.cut .a 8 .leaf
    (.cut .t 154 (.skipT 2) (.skipT 5))))))) .leaf)) (.cut .c 3 (.cut .t 155 (.cut .a 7 .leaf (.cut .b 4 (.cut .t
    151 (.cut .a 8 .leaf (.cut .t 149 (.cut .a 9 .leaf (.cut .e 2 .leaf (.cut .d 3 .leaf (.cut .a 10 .leaf (.cut .a
    11 .leaf .leaf))))) .leaf)) .leaf) (.cut .t 151 .leaf (.cut .t 153 (.cut .a 8 (.cut .t 152 (.skipT 2) (.skipT
    3)) .leaf) (.cut .a 8 (.cut .t 154 (.skipT 2) (.skipT 5)) (.cut .t 154 (.skipT 2) (.skipT 5))))))) (.cut .a 7
    .leaf (.cut .b 4 .leaf (.cut .t 158 (.cut .a 8 .leaf (.cut .t 156 (.skipT 2) (.cut .t 157 (.cut .b 5 (.cut .a 9
    (.cut .e 2 .leaf (.cut .d 3 .leaf .leaf)) (.cut .e 2 (.cut .d 3 .leaf .leaf) .leaf)) (.cut .a 9 (.cut .e 2 (.cut
    .d 3 .leaf .leaf) .leaf) .leaf)) (.skipT 2)))) (.cut .a 8 .leaf (.cut .t 160 (.cut .t 159 (.skipT 3) (.skipT 2))
    .leaf)))))) (.cut .t 155 (.cut .a 7 (.cut .b 4 (.cut .t 151 (.cut .t 149 .leaf (.cut .t 150 (.skipT 2) (.cut .c
    4 (.cut .e 2 (.cut .d 3 .leaf .leaf) .leaf) .leaf))) (.cut .t 153 (.cut .t 152 (.skipT 2) (.skipT 3)) .leaf))
    .leaf) .leaf) (.cut .a 7 (.cut .b 4 .leaf (.cut .t 158 .leaf (.cut .t 160 (.cut .t 159 (.skipT 3) (.skipT 2))
    (.cut .t 161 (.skipT 7) (.skipT 2))))) (.cut .b 4 (.cut .t 158 .leaf (.cut .a 8 (.cut .t 160 (.cut .t 159
    (.skipT 3) (.skipT 2)) (.cut .t 161 (.skipT 7) (.skipT 2))) .leaf)) .leaf))))) (.cut .d 2 .leaf (.cut .c 3 .leaf
    (.cut .a 7 (.cut .t 170 (.cut .b 4 .leaf (.cut .t 166 (.cut .t 164 (.cut .t 163 (.cut .c 4 (.cut .b 5 .leaf
    (.cut .e 2 (.cut .d 3 .leaf (.cut .b 6 .leaf (.cut .b 7 .leaf (.cut .d 4 .leaf .leaf)))) (.cut .d 3 (.cut .b 6
    .leaf .leaf) .leaf))) (.cut .b 5 (.cut .e 2 (.cut .d 3 .leaf (.cut .c 5 (.cut .d 4 .leaf .leaf) .leaf)) .leaf)
    .leaf)) (.skipT 2)) (.cut .t 165 (.skipT 3) (.skipT 2))) .leaf)) .leaf) (.cut .t 170 (.cut .b 4 (.cut .t 166
    (.cut .a 8 (.cut .t 164 (.cut .t 163 (.cut .c 4 .leaf (.cut .e 2 (.cut .d 3 .leaf (.cut .c 5 .leaf .leaf))
    .leaf)) (.skipT 2)) .leaf) (.cut .t 164 (.cut .t 163 .leaf (.skipT 2)) (.cut .t 165 (.skipT 3) (.skipT 2))))
    (.cut .a 8 .leaf (.cut .t 168 (.cut .t 167 (.cut .c 4 (.cut .a 9 .leaf (.cut .e 2 .leaf (.cut .d 3 .leaf
    .leaf))) (.cut .a 9 (.cut .e 2 .leaf (.cut .d 3 .leaf .leaf)) (.cut .e 2 (.cut .d 3 (.cut .a 10 (.cut .c 5 .leaf
    .leaf) .leaf) .leaf) .leaf))) (.skipT 2)) (.cut .t 169 (.skipT 13) (.skipT 2))))) .leaf) (.cut .b 4 .leaf (.cut
    .t 174 (.cut .a 8 (.cut .t 172 (.cut .t 171 (.skipT 3) (.skipT 2)) (.cut .t 173 (.cut .c 4 (.cut .b 5 (.cut .d 3
    .leaf (.cut .e 2 .leaf .leaf)) .leaf) .leaf) (.skipT 2))) .leaf) (.cut .a 8 (.cut .t 176 (.cut .t 175 (.skipT 5)
    (.skipT 2)) (.cut .t 177 (.skipT 3) (.skipT 2))) (.cut .t 176 (.cut .t 175 (.skipT 5) (.skipT 2)) (.cut .t 177
    (.skipT 3) (.skipT 2)))))))))))) (.cut .a 6 .leaf (.cut .t 198 (.cut .d 2 .leaf (.cut .c 3 .leaf (.cut .a 7
    .leaf (.cut .t 188 (.cut .b 4 .leaf (.cut .t 183 (.cut .a 8 .leaf (.cut .t 180 (.cut .t 179 (.cut .c 4 (.cut .b
    5 (.cut .a 9 .leaf (.cut .d 3 .leaf (.cut .e 2 .leaf .leaf))) (.cut .a 9 (.cut .d 3 .leaf (.cut .e 2 .leaf
    .leaf)) (.cut .d 3 (.cut .e 2 (.cut .a 10 (.cut .b 6 .leaf .leaf) .leaf) .leaf) .leaf))) (.cut .b 5 (.cut .a 9
    (.cut .d 3 (.cut .e 2 .leaf (.cut .c 5 .leaf (.cut .c 6 .leaf .leaf))) (.cut .e 2 (.cut .c 5 .leaf .leaf)
    .leaf)) .leaf) .leaf)) (.skipT 2)) (.cut .t 181 (.cut .c 4 (.cut .b 5 .leaf (.cut .a 9 .leaf (.cut .d 3 .leaf
    (.cut .e 2 (.cut .a 10 .leaf (.cut .b 6 .leaf (.cut .a 11 .leaf (.cut .a 12 (.cut .b 7 .leaf (.cut .d 4 .leaf
    .leaf)) .leaf)))) .leaf)))) (.cut .b 5 (.cut .a 9 .leaf (.cut .d 3 (.cut .e 2 .leaf (.cut .a 10 .leaf (.cut .a
    11 .leaf (.cut .c 5 .leaf .leaf)))) (.cut .e 2 (.cut .a 10 .leaf (.cut .a 11 (.cut .c 5 .leaf .leaf) (.cut .c 5
    (.cut .a 12 (.cut .d 4 .leaf .leaf) .leaf) .leaf))) .leaf))) (.cut .a 9 (.cut .d 3 (.cut .e 2 .leaf (.cut .b 6
    .leaf (.cut .c 5 .leaf .leaf))) (.cut .e 2 (.cut .b 6 (.cut .c 5 .leaf (.cut .d 4 .leaf (.cut .c 6 (.cut .d 5
    .leaf .leaf) .leaf))) .leaf) .leaf)) .leaf))) (.cut .t 182 (.skipT 2) (.skipT 3))))) (.cut .a 8 .leaf (.cut .t
    185 (.cut .t 184 (.skipT 2) (.skipT 5)) .leaf)))) .leaf)))) .leaf)))) (.cut .b 3 .leaf (.cut .s 32 (.skipS 2)
    (.skipS 3)))))))) (.cut .c 2 .leaf (.cut .s 30 (.cut .a 5 .leaf (.cut .t 446 (.cut .s 29 (.cut .b 3 .leaf (.cut
    .t 297 (.cut .a 6 .leaf (.cut .d 2 (.cut .t 254 (.cut .c 3 .leaf (.cut .a 7 .leaf (.cut .t 237 (.cut .b 4 .leaf
    (.cut .t 229 (.cut .a 8 .leaf (.cut .t 225 (.cut .t 223 (.cut .c 4 (.cut .b 5 .leaf (.cut .a 9 .leaf .leaf))
    (.cut .b 5 (.cut .a 9 .leaf .leaf) .leaf)) (.cut .c 4 (.cut .b 5 .leaf (.cut .a 9 .leaf (.cut .t 224 (.skipT 2)
    (.skipT 3)))) (.cut .b 5 (.cut .a 9 .leaf (.cut .t 224 (.skipT 2) (.skipT 3))) (.cut .a 9 (.cut .t 224 (.skipT
    2) (.skipT 3)) .leaf)))) (.cut .t 227 (.cut .c 4 (.cut .b 5 .leaf (.cut .a 9 .leaf (.cut .t 226 (.skipT 2)
    .leaf))) (.cut .b 5 (.cut .a 9 .leaf (.cut .t 226 (.skipT 2) .leaf)) (.cut .a 9 (.cut .t 226 (.skipT 2) .leaf)
    (.cut .t 226 (.skipT 2) (.cut .a 10 (.cut .e 2 (.cut .b 6 (.cut .c 5 .leaf .leaf) .leaf) .leaf) .leaf))))) (.cut
    .c 4 .leaf (.cut .b 5 .leaf (.cut .a 9 .leaf (.cut .t 228 (.skipT 2) (.cut .a 10 .leaf (.cut .e 2 .leaf (.cut .b
    6 (.cut .a 11 .leaf (.cut .c 5 (.cut .a 12 .leaf (.cut .a 13 .leaf .leaf)) .leaf)) .leaf)))))))))) .leaf))
    .leaf))) .leaf) (.cut .t 254 (.cut .c 3 (.cut .a 7 .leaf (.cut .t 237 (.cut .b 4 (.cut .t 229 (.cut .a 8 .leaf
    (.cut .t 225 (.cut .t 223 (.cut .a 9 (.cut .d 3 .leaf (.cut .e 2 .leaf (.cut .d 4 (.cut .e 3 .leaf .leaf)
    .leaf))) (.cut .d 3 (.cut .a 10 (.cut .e 2 .leaf .leaf) (.cut .e 2 (.cut .a 11 .leaf .leaf) .leaf)) .leaf))
    (.cut .a 9 .leaf (.cut .t 224 (.skipT 2) (.skipT 3)))) (.cut .t 227 (.cut .a 9 .leaf (.cut .t 226 (.skipT 2)
    .leaf)) .leaf))) .leaf) (.cut .t 229 .leaf (.cut .a 8 (.cut .t 233 .leaf (.cut .t 235 (.cut .b 5 (.cut .t 234
    (.skipT 2) (.skipT 5)) .leaf) (.cut .b 5 (.cut .t 236 (.skipT 2) (.skipT 3)) (.cut .t 236 (.skipT 2) (.skipT
    3))))) .leaf))) (.cut .b 4 .leaf (.cut .t 245 (.cut .a 8 (.cut .t 241 (.cut .t 239 (.cut .b 5 .leaf (.cut .t 238
    (.skipT 2) (.cut .d 3 .leaf .leaf))) (.cut .b 5 .leaf (.cut .t 240 (.skipT 2) (.cut .d 3 .leaf (.cut .e 2 .leaf
    (.cut .b 6 .leaf .leaf)))))) .leaf) (.cut .t 241 (.cut .t 239 .leaf (.cut .b 5 (.cut .a 9 (.cut .t 240 (.skipT
    2) .leaf) .leaf) .leaf)) (.cut .t 243 (.cut .b 5 (.cut .a 9 (.cut .t 242 (.skipT 2) (.skipT 3)) .leaf) .leaf)
    (.cut .b 5 (.cut .a 9 (.cut .t 244 (.skipT 2) (.skipT 5)) (.cut .t 244 (.skipT 2) (.skipT 5))) (.cut .a 9 (.cut
    .t 244 (.skipT 2) (.skipT 5)) .leaf))))) (.cut .a 8 .leaf (.cut .t 249 (.cut .t 247 (.cut .b 5 (.cut .a 9 .leaf
    (.cut .t 246 (.skipT 2) (.skipT 13))) (.cut .a 9 (.cut .t 246 (.skipT 2) (.skipT 13)) .leaf)) (.cut .b 5 (.cut
    .a 9 .leaf (.cut .t 248 (.skipT 2) (.skipT 3))) (.cut .a 9 (.cut .t 248 (.skipT 2) (.skipT 3)) (.cut .t 248
    (.skipT 2) (.skipT 3))))) (.cut .t 251 (.cut .b 5 .leaf (.cut .a 9 .leaf (.cut .t 250 (.skipT 2) (.cut .d 3
    (.cut .a 10 .leaf (.cut .e 2 .leaf (.cut .b 6 .leaf (.cut .a 11 .leaf (.cut .a 12 .leaf (.cut .b 7 .leaf (.cut
    .a 13 .leaf (.cut .a 14 (.cut .b 8 .leaf .leaf) .leaf)))))))) (.cut .a 10 (.cut .e 2 (.cut .b 6 .leaf .leaf)
    .leaf) .leaf))))) (.cut .b 5 .leaf (.cut .a 9 .leaf (.cut .t 252 (.skipT 2) (.cut .t 253 (.skipT 11) (.skipT
    2)))))))))))) (.cut .a 7 (.cut .t 237 (.cut .b 4 (.cut .t 229 .leaf (.cut .t 233 (.cut .t 231 (.cut .c 4 (.cut
    .t 230 (.skipT 2) (.skipT 3)) .leaf) (.cut .c 4 (.cut .t 232 (.skipT 2) (.cut .d 3 .leaf (.cut .e 2 .leaf
    .leaf))) (.cut .t 232 (.skipT 2) .leaf))) (.cut .t 235 (.cut .c 4 .leaf (.cut .t 234 (.skipT 2) (.skipT 5)))
    (.cut .c 4 .leaf (.cut .t 236 (.skipT 2) (.skipT 3)))))) .leaf) (.cut .b 4 .leaf (.cut .t 245 .leaf (.cut .t 249
    .leaf (.cut .t 251 .leaf (.cut .c 4 (.cut .b 5 (.cut .t 252 (.skipT 2) (.cut .t 253 (.skipT 11) (.skipT 2)))
    .leaf) .leaf)))))) (.cut .t 237 .leaf (.cut .b 4 (.cut .t 245 .leaf (.cut .a 8 (.cut .t 249 .leaf (.cut .t 251
    .leaf (.cut .c 4 (.cut .t 252 (.skipT 2) (.cut .t 253 (.skipT 11) (.skipT 2))) .leaf))) .leaf)) .leaf)))) (.cut
    .c 3 .leaf (.cut .a 7 (.cut .t 274 (.cut .b 4 .leaf (.cut .t 264 (.cut .t 259 (.cut .t 256 (.cut .c 4 (.cut .b 5
    (.cut .t 255 (.skipT 3) (.skipT 2)) .leaf) .leaf) (.cut .c 4 (.cut .b 5 (.cut .t 257 (.cut .d 3 .leaf .leaf)
    (.cut .t 258 (.skipT 2) (.skipT 7))) (.cut .t 257 .leaf (.cut .t 258 (.skipT 2) (.skipT 7)))) (.cut .b 5 (.cut
    .t 257 .leaf (.cut .t 258 (.skipT 2) (.skipT 7))) .leaf))) (.cut .t 261 (.cut .c 4 (.cut .b 5 .leaf (.cut .t 260
    (.skipT 2) (.skipT 3))) (.cut .b 5 (.cut .t 260 (.skipT 2) (.skipT 3)) .leaf)) (.cut .c 4 (.cut .b 5 .leaf (.cut
    .t 262 (.skipT 2) .leaf)) (.cut .b 5 (.cut .t 262 (.skipT 2) (.cut .t 263 (.cut .d 3 .leaf (.cut .e 2 .leaf
    (.cut .c 5 .leaf (.cut .d 4 (.cut .c 6 .leaf .leaf) .leaf)))) (.skipT 2))) (.cut .t 262 (.skipT 2) (.cut .t 263
    (.cut .d 3 (.cut .e 2 (.cut .b 6 (.cut .c 5 .leaf .leaf) .leaf) .leaf) .leaf) (.skipT 2))))))) (.cut .t 269
    (.cut .t 266 (.cut .c 4 .leaf (.cut .b 5 .leaf (.cut .d 3 .leaf (.cut .t 265 (.skipT 5) (.skipT 2))))) (.cut .c
    4 .leaf (.cut .b 5 .leaf (.cut .t 267 (.skipT 3) .leaf)))) .leaf))) .leaf) (.cut .t 274 (.cut .b 4 (.cut .t 264
    (.cut .a 8 (.cut .t 259 (.cut .t 256 (.cut .c 4 (.cut .t 255 (.skipT 3) (.skipT 2)) .leaf) (.cut .c 4 (.cut .t
    257 (.cut .d 3 .leaf (.cut .e 2 .leaf .leaf)) .leaf) (.cut .t 257 .leaf (.cut .t 258 (.skipT 2) (.skipT 7)))))
    (.cut .t 261 (.cut .c 4 .leaf (.cut .t 260 (.skipT 2) (.skipT 3))) (.cut .c 4 .leaf (.cut .t 262 (.skipT 2)
    (.cut .t 263 (.cut .d 3 .leaf (.cut .e 2 .leaf (.cut .c 5 .leaf (.cut .d 4 .leaf (.cut .c 6 .leaf .leaf)))))
    (.skipT 2)))))) (.cut .t 259 .leaf (.cut .t 261 .leaf (.cut .c 4 (.cut .a 9 (.cut .t 262 (.skipT 2) (.cut .t 263
    .leaf (.skipT 2))) .leaf) .leaf)))) (.cut .a 8 .leaf (.cut .t 269 (.cut .t 266 (.cut .c 4 (.cut .a 9 (.cut .d 3
    .leaf (.cut .t 265 (.skipT 5) (.skipT 2))) (.cut .d 3 (.cut .t 265 (.skipT 5) (.skipT 2)) .leaf)) .leaf) (.cut
    .c 4 (.cut .a 9 (.cut .t 267 (.skipT 3) .leaf) (.cut .t 267 (.skipT 3) (.cut .d 3 (.cut .t 268 (.skipT 2) (.cut
    .a 10 .leaf (.cut .e 2 .leaf (.cut .a 11 .leaf (.cut .a 12 .leaf .leaf))))) (.cut .t 268 (.skipT 2) .leaf))))
    (.cut .a 9 (.cut .t 267 (.skipT 3) (.cut .d 3 (.cut .t 268 (.skipT 2) (.cut .e 2 .leaf .leaf)) .leaf)) .leaf)))
    (.cut .t 271 (.cut .c 4 (.cut .a 9 .leaf (.cut .d 3 .leaf (.cut .t 270 (.skipT 2) (.cut .a 10 .leaf (.cut .e 2
    (.cut .a 11 .leaf (.cut .a 12 (.cut .d 4 .leaf .leaf) .leaf)) .leaf))))) (.cut .a 9 (.cut .d 3 .leaf (.cut .t
    270 (.skipT 2) .leaf)) (.cut .d 3 (.cut .t 270 (.skipT 2) .leaf) .leaf))) (.cut .c 4 (.cut .a 9 .leaf (.cut .t
    272 (.skipT 2) .leaf)) (.cut .a 9 (.cut .t 272 (.skipT 2) .leaf) (.cut .t 272 (.skipT 2) (.cut .d 3 (.cut .t 273
    (.skipT 3) (.skipT 2)) (.cut .t 273 (.skipT 3) (.skipT 2)))))))))) .leaf) (.cut .b 4 (.cut .t 285 (.cut .a 8
    .leaf (.cut .t 279 (.cut .t 276 (.cut .c 4 .leaf (.cut .a 9 .leaf (.cut .d 3 .leaf (.cut .t 275 (.skipT 5)
    (.skipT 2))))) (.cut .c 4 .leaf (.cut .a 9 .leaf (.cut .t 277 (.cut .d 3 .leaf (.cut .a 10 .leaf (.cut .e 2
    .leaf (.cut .a 11 (.cut .c 5 .leaf .leaf) .leaf)))) .leaf)))) .leaf)) .leaf) (.cut .t 285 (.cut .a 8 (.cut .t
    279 .leaf (.cut .t 282 .leaf (.cut .c 4 (.cut .b 5 (.cut .t 283 .leaf (.cut .d 3 (.cut .t 284 (.skipT 2) (.skipT
    3)) .leaf)) .leaf) .leaf))) .leaf) (.cut .a 8 (.cut .t 291 (.cut .t 288 (.cut .c 4 (.cut .b 5 (.cut .t 286
    (.skipT 2) (.cut .d 3 .leaf (.cut .t 287 (.skipT 7) (.skipT 2)))) (.cut .t 286 (.skipT 2) (.cut .d 3 (.cut .t
    287 (.skipT 7) (.skipT 2)) .leaf))) .leaf) (.cut .c 4 (.cut .b 5 .leaf (.cut .t 289 (.skipT 17) (.cut .d 3 (.cut
    .t 290 (.skipT 2) (.skipT 3)) .leaf))) (.cut .b 5 (.cut .t 289 (.skipT 17) (.cut .d 3 (.cut .t 290 (.skipT 2)
    (.skipT 3)) .leaf)) .leaf))) (.cut .t 294 (.cut .c 4 (.cut .b 5 .leaf (.cut .t 292 (.skipT 2) (.cut .d 3 .leaf
    (.cut .t 293 (.cut .e 2 .leaf (.cut .b 6 (.cut .d 4 (.cut .e 3 .leaf .leaf) .leaf) .leaf)) (.skipT 2))))) (.cut
    .b 5 (.cut .t 292 (.skipT 2) (.cut .d 3 .leaf (.cut .t 293 (.cut .e 2 (.cut .c 5 .leaf .leaf) .leaf) (.skipT
    2)))) (.cut .t 292 (.skipT 2) (.cut .d 3 (.cut .t 293 .leaf (.skipT 2)) .leaf)))) (.cut .c 4 .leaf (.cut .b 5
    .leaf (.cut .t 295 (.skipT 5) (.cut .d 3 (.cut .t 296 (.skipT 2) (.skipT 3)) (.cut .t 296 (.skipT 2) (.skipT
    3)))))))) (.cut .t 291 .leaf (.cut .t 294 .leaf (.cut .c 4 (.cut .b 5 (.cut .a 9 (.cut .t 295 (.skipT 5) (.cut
    .d 3 (.cut .t 296 (.skipT 2) (.skipT 3)) .leaf)) .leaf) .leaf) .leaf)))))))))))) (.cut .a 6 .leaf (.cut .d 2
    .leaf (.cut .t 357 (.cut .c 3 .leaf (.cut .a 7 .leaf (.cut .t 324 (.cut .b 4 .leaf (.cut .t 310 (.cut .a 8 (.cut
    .t 303 (.cut .t 300 (.cut .c 4 .leaf (.cut .b 5 .leaf (.cut .t 298 (.skipT 2) (.cut .d 3 .leaf (.cut .t 299
    (.skipT 13) (.skipT 2)))))) .leaf) .leaf) (.cut .t 303 (.cut .t 300 (.cut .c 4 (.cut .b 5 (.cut .a 9 (.cut .t
    298 (.skipT 2) (.cut .d 3 .leaf (.cut .t 299 (.skipT 13) (.skipT 2)))) (.cut .t 298 (.skipT 2) (.cut .d 3 (.cut
    .t 299 (.skipT 13) (.skipT 2)) .leaf))) (.cut .a 9 (.cut .t 298 (.skipT 2) (.cut .d 3 (.cut .t 299 (.skipT 13)
    (.skipT 2)) .leaf)) .leaf)) .leaf) (.cut .c 4 (.cut .b 5 (.cut .a 9 .leaf (.cut .t 301 (.skipT 7) (.cut .d 3
    (.cut .t 302 (.skipT 2) (.skipT 3)) (.cut .t 302 (.skipT 2) (.skipT 3))))) (.cut .a 9 (.cut .t 301 (.skipT 7)
    (.cut .d 3 (.cut .t 302 (.skipT 2) (.skipT 3)) .leaf)) .leaf)) (.cut .b 5 (.cut .a 9 (.cut .t 301 (.skipT 7)
    (.cut .d 3 (.cut .t 302 (.skipT 2) (.skipT 3)) .leaf)) .leaf) .leaf))) (.cut .t 306 (.cut .c 4 (.cut .b 5 (.cut
    .a 9 .leaf (.cut .t 304 (.skipT 2) (.cut .d 3 .leaf (.cut .t 305 (.skipT 5) (.skipT 2))))) (.cut .a 9 (.cut .t
    304 (.skipT 2) (.cut .d 3 .leaf (.cut .t 305 (.skipT 5) (.skipT 2)))) (.cut .t 304 (.skipT 2) (.cut .d 3 (.cut
    .t 305 (.skipT 5) (.skipT 2)) .leaf)))) (.cut .b 5 (.cut .a 9 (.cut .t 304 (.skipT 2) (.cut .d 3 .leaf (.cut .t
    305 (.skipT 5) (.skipT 2)))) (.cut .t 304 (.skipT 2) (.cut .d 3 (.cut .t 305 (.skipT 5) (.skipT 2)) .leaf)))
    (.cut .a 9 (.cut .t 304 (.skipT 2) (.cut .d 3 (.cut .t 305 (.skipT 5) (.skipT 2)) .leaf)) .leaf))) (.cut .c 4
    (.cut .b 5 .leaf (.cut .a 9 .leaf (.cut .t 308 (.cut .d 3 (.cut .t 307 (.cut .a 10 .leaf (.cut .e 2 (.cut .b 6
    .leaf (.cut .a 11 .leaf .leaf)) (.cut .b 6 (.cut .a 11 .leaf .leaf) .leaf))) (.skipT 2)) (.cut .t 307 .leaf
    (.skipT 2))) (.cut .d 3 .leaf (.cut .t 309 (.skipT 3) (.skipT 2)))))) (.cut .b 5 (.cut .a 9 .leaf (.cut .t 308
    (.cut .d 3 (.cut .t 307 (.cut .a 10 .leaf (.cut .e 2 (.cut .a 11 (.cut .c 5 .leaf .leaf) .leaf) .leaf)) (.skipT
    2)) .leaf) (.cut .d 3 (.cut .t 309 (.skipT 3) (.skipT 2)) (.cut .t 309 (.skipT 3) (.skipT 2))))) (.cut .a 9
    (.cut .t 308 (.cut .d 3 (.cut .t 307 (.cut .e 2 (.cut .b 6 (.cut .c 5 .leaf .leaf) .leaf) .leaf) (.skipT 2))
    .leaf) (.cut .d 3 (.cut .t 309 (.skipT 3) (.skipT 2)) (.cut .t 309 (.skipT 3) (.skipT 2)))) (.cut .t 308 .leaf
    (.cut .d 3 (.cut .t 309 (.skipT 3) (.skipT 2)) .leaf)))))))) (.cut .a 8 .leaf (.cut .t 317 (.cut .t 313 (.cut .c
    4 (.cut .b 5 .leaf (.cut .a 9 .leaf (.cut .d 3 .leaf (.cut .t 311 (.cut .a 10 .leaf (.cut .e 2 (.cut .b 6 .leaf
    (.cut .a 11 .leaf .leaf)) (.cut .b 6 (.cut .a 11 .leaf .leaf) .leaf))) (.cut .t 312 (.skipT 2) .leaf))))) (.cut
    .b 5 (.cut .a 9 .leaf (.cut .d 3 .leaf (.cut .t 311 (.cut .a 10 (.cut .e 2 .leaf (.cut .c 5 .leaf (.cut .d 4
    .leaf (.cut .c 6 .leaf .leaf)))) (.cut .e 2 (.cut .a 11 (.cut .c 5 .leaf .leaf) .leaf) .leaf)) (.cut .t 312
    (.skipT 2) (.cut .a 10 .leaf (.cut .e 2 .leaf (.cut .a 11 .leaf (.cut .c 5 .leaf (.cut .a 12 .leaf (.cut .d 4
    (.cut .a 13 .leaf (.cut .c 6 (.cut .a 14 .leaf (.cut .a 15 .leaf (.cut .e 3 (.cut .a 16 .leaf (.cut .a 17 .leaf
    (.cut .a 18 .leaf .leaf))) .leaf))) .leaf)) .leaf)))))))))) (.cut .a 9 (.cut .d 3 .leaf (.cut .t 311 (.cut .e 2
    (.cut .b 6 (.cut .c 5 .leaf .leaf) .leaf) .leaf) (.cut .t 312 (.skipT 2) (.cut .e 2 .leaf (.cut .b 6 .leaf (.cut
    .c 5 .leaf (.cut .d 4 (.cut .b 7 .leaf .leaf) .leaf))))))) (.cut .d 3 (.cut .t 311 (.cut .a 10 (.cut .e 2 (.cut
    .b 6 (.cut .c 5 .leaf .leaf) .leaf) .leaf) .leaf) (.cut .t 312 (.skipT 2) (.cut .a 10 (.cut .e 2 .leaf (.cut .b
    6 .leaf (.cut .c 5 .leaf .leaf))) (.cut .e 2 (.cut .b 6 (.cut .a 11 (.cut .c 5 .leaf (.cut .c 6 .leaf .leaf))
    (.cut .c 5 (.cut .a 12 .leaf .leaf) .leaf)) .leaf) .leaf)))) .leaf)))) (.cut .c 4 .leaf (.cut .b 5 .leaf (.cut
    .a 9 .leaf (.cut .t 315 (.cut .d 3 (.cut .t 314 (.skipT 2) (.skipT 3)) (.cut .t 314 (.skipT 2) (.skipT 3)))
    (.cut .d 3 .leaf (.cut .t 316 (.skipT 2) (.cut .a 10 (.cut .e 2 .leaf (.cut .b 6 .leaf (.cut .c 5 (.cut .d 4
    .leaf (.cut .b 7 .leaf .leaf)) .leaf))) (.cut .e 2 (.cut .b 6 (.cut .a 11 (.cut .c 5 .leaf .leaf) (.cut .c 5
    (.cut .a 12 (.cut .d 4 .leaf .leaf) .leaf) .leaf)) .leaf) .leaf))))))))) (.cut .t 320 (.cut .c 4 .leaf (.cut .b
    5 .leaf (.cut .a 9 .leaf (.cut .d 3 .leaf (.cut .t 318 (.skipT 2) (.cut .t 319 (.skipT 11) (.skipT 2)))))))
    .leaf))))) .leaf))) .leaf))))) (.skipS 2)) .leaf)) .leaf)))))) (.cut .t 110 (.cut .a 4 .leaf (.cut .s 40 (.cut
    .t 73 (.cut .c 2 (.cut .s 36 (.cut .a 5 .leaf (.cut .t 62 (.cut .b 3 .leaf (.cut .s 34 (.skipS 2) (.cut .t 58
    (.cut .s 35 (.skipS 5) (.skipS 2)) .leaf))) .leaf)) .leaf) (.cut .s 36 (.cut .a 5 (.cut .t 62 (.cut .b 3 (.cut
    .s 34 (.skipS 2) (.cut .t 58 (.cut .s 35 (.skipS 5) (.skipS 2)) .leaf)) (.cut .s 34 (.skipS 2) (.cut .t 58 (.cut
    .s 35 (.skipS 5) (.skipS 2)) (.cut .s 35 (.skipS 5) (.skipS 2))))) (.cut .b 3 .leaf (.cut .s 34 (.skipS 2) (.cut
    .t 67 (.cut .s 35 (.skipS 5) (.skipS 2)) (.cut .s 35 (.skipS 5) (.skipS 2)))))) (.cut .t 62 (.cut .b 3 (.cut .s
    34 (.skipS 2) (.cut .t 58 (.cut .s 35 (.skipS 5) (.skipS 2)) (.cut .s 35 (.skipS 5) (.skipS 2)))) .leaf) (.cut
    .b 3 (.cut .s 34 (.skipS 2) (.cut .t 67 (.cut .s 35 (.skipS 5) (.skipS 2)) (.cut .s 35 (.skipS 5) (.skipS 2))))
    (.cut .s 34 (.skipS 2) (.cut .t 67 (.cut .s 35 (.skipS 5) (.skipS 2)) (.cut .s 35 (.skipS 5) (.skipS 2)))))))
    (.cut .a 5 (.cut .t 62 (.cut .b 3 .leaf (.cut .s 38 (.cut .t 58 (.cut .s 37 (.cut .t 56 (.cut .t 55 (.skipT 5)
    (.skipT 2)) (.cut .t 57 (.skipT 3) (.skipT 2))) (.skipS 2)) (.cut .s 37 (.cut .t 60 (.cut .t 59 (.cut .c 3 .leaf
    (.cut .d 2 (.cut .b 4 .leaf (.cut .e 2 .leaf (.cut .c 4 .leaf (.cut .b 5 .leaf .leaf)))) (.cut .b 4 (.cut .e 2
    (.cut .c 4 .leaf (.cut .d 3 (.cut .c 5 .leaf .leaf) .leaf)) .leaf) .leaf))) (.skipT 2)) (.cut .c 3 .leaf (.cut
    .t 61 (.cut .d 2 .leaf (.cut .b 4 .leaf (.cut .e 2 .leaf .leaf))) (.skipT 2)))) (.skipS 2))) (.cut .t 58 (.cut
    .s 39 (.skipS 3) (.skipS 2)) .leaf))) .leaf) (.cut .t 62 (.cut .b 3 (.cut .s 38 (.cut .t 58 (.cut .s 37 (.cut .a
    6 (.cut .t 56 (.cut .t 55 (.skipT 5) (.skipT 2)) (.cut .t 57 (.skipT 3) (.skipT 2))) .leaf) (.skipS 2)) (.cut .s
    37 (.cut .a 6 (.cut .t 60 (.cut .t 59 (.cut .c 3 (.cut .d 2 .leaf (.cut .e 2 (.cut .d 3 .leaf .leaf) .leaf))
    (.cut .d 2 (.cut .e 2 (.cut .c 4 .leaf .leaf) .leaf) .leaf)) (.skipT 2)) (.cut .c 3 .leaf (.cut .t 61 (.cut .d 2
    .leaf .leaf) (.skipT 2)))) (.cut .t 60 (.cut .t 59 .leaf (.skipT 2)) (.cut .c 3 (.cut .t 61 (.cut .d 2 (.cut .a
    7 (.cut .e 2 .leaf .leaf) .leaf) .leaf) (.skipT 2)) .leaf))) (.skipS 2))) (.cut .t 58 (.cut .s 39 (.skipS 3)
    (.skipS 2)) (.cut .s 39 (.skipS 3) (.skipS 2)))) (.cut .s 38 (.cut .t 58 .leaf (.cut .s 37 .leaf (.skipS 2)))
    (.cut .t 58 (.cut .s 39 (.skipS 3) (.skipS 2)) (.cut .s 39 (.skipS 3) (.skipS 2))))) (.cut .b 3 (.cut .s 38
    (.cut .t 67 (.cut .s 37 (.cut .a 6 (.cut .t 64 (.cut .c 3 .leaf (.cut .d 2 .leaf (.cut .t 63 (.skipT 3) (.skipT
    2)))) .leaf) (.cut .t 64 (.cut .c 3 (.cut .d 2 (.cut .t 63 (.skipT 3) (.skipT 2)) (.cut .t 63 (.skipT 3) (.skipT
    2))) (.cut .d 2 (.cut .t 63 (.skipT 3) (.skipT 2)) .leaf)) (.cut .t 65 (.skipT 5) (.cut .c 3 (.cut .d 2 .leaf
    (.cut .t 66 (.skipT 2) (.cut .a 7 .leaf (.cut .e 2 .leaf (.cut .a 8 .leaf (.cut .a 9 (.cut .d 3 .leaf (.cut .e 3
    .leaf .leaf)) .leaf)))))) (.cut .d 2 (.cut .t 66 (.skipT 2) (.cut .a 7 .leaf (.cut .e 2 .leaf (.cut .a 8 .leaf
    (.cut .c 4 (.cut .a 9 .leaf .leaf) .leaf))))) (.cut .t 66 (.skipT 2) (.cut .a 7 (.cut .e 2 (.cut .c 4 .leaf
    .leaf) .leaf) .leaf))))))) (.skipS 2)) (.cut .s 37 (.cut .a 6 .leaf (.cut .t 70 (.cut .t 68 (.skipT 2) (.cut .c
    3 .leaf (.cut .d 2 .leaf (.cut .t 69 (.skipT 3) (.skipT 2))))) (.cut .c 3 .leaf (.cut .t 71 (.cut .d 2 .leaf
    (.cut .a 7 .leaf (.cut .a 8 .leaf (.cut .e 2 .leaf (.cut .c 4 .leaf (.cut .a 9 .leaf (.cut .a 10 (.cut .d 3
    .leaf .leaf) (.cut .d 3 (.cut .a 11 (.cut .c 5 (.cut .e 3 .leaf (.cut .e 4 .leaf .leaf)) .leaf) .leaf)
    .leaf)))))))) .leaf)))) (.skipS 2))) (.cut .t 67 (.cut .s 39 (.skipS 3) (.skipS 2)) .leaf)) (.cut .s 38 (.cut .t
    67 (.cut .s 37 (.cut .a 6 (.cut .t 64 .leaf (.cut .t 65 (.skipT 5) (.cut .c 3 (.cut .d 2 (.cut .t 66 (.skipT 2)
    .leaf) .leaf) .leaf))) .leaf) (.skipS 2)) (.cut .s 37 (.cut .a 6 (.cut .t 70 (.cut .t 68 (.skipT 2) (.cut .c 3
    (.cut .d 2 (.cut .t 69 (.skipT 3) (.skipT 2)) .leaf) .leaf)) (.cut .c 3 (.cut .t 71 (.cut .d 2 .leaf .leaf)
    (.cut .d 2 .leaf (.cut .t 72 (.skipT 2) (.cut .b 4 .leaf .leaf)))) (.cut .t 71 .leaf (.cut .d 2 (.cut .t 72
    (.skipT 2) (.cut .b 4 .leaf .leaf)) .leaf)))) (.cut .t 70 .leaf (.cut .c 3 (.cut .t 71 .leaf (.cut .d 2 (.cut .a
    7 (.cut .t 72 (.skipT 2) .leaf) .leaf) .leaf)) .leaf))) (.skipS 2))) (.cut .t 67 (.cut .s 39 (.skipS 3) (.skipS
    2)) (.cut .s 39 (.skipS 3) (.skipS 2))))))))) (.cut .c 2 .leaf (.cut .s 36 (.cut .a 5 .leaf (.cut .t 88 (.cut .b
    3 (.cut .s 34 (.skipS 2) (.cut .t 80 (.cut .s 35 (.skipS 5) (.skipS 2)) .leaf)) (.cut .s 34 (.skipS 2) (.cut .t
    80 (.cut .s 35 (.skipS 5) (.skipS 2)) (.cut .s 35 (.skipS 5) (.skipS 2))))) (.cut .b 3 .leaf (.cut .s 34 (.skipS
    2) (.cut .t 98 (.cut .s 35 (.skipS 5) (.skipS 2)) (.cut .s 35 (.skipS 5) (.skipS 2))))))) (.cut .a 5 .leaf (.cut
    .t 88 (.cut .b 3 .leaf (.cut .s 38 (.cut .t 80 (.cut .s 37 (.cut .a 6 (.cut .t 76 (.cut .c 3 (.cut .d 2 .leaf
    (.cut .t 74 (.skipT 2) .leaf)) (.cut .d 2 (.cut .t 74 (.skipT 2) (.cut .t 75 (.skipT 3) (.skipT 2))) (.cut .t 74
    (.skipT 2) (.cut .t 75 (.skipT 3) (.skipT 2))))) (.cut .c 3 .leaf (.cut .t 78 (.cut .d 2 .leaf (.cut .t 77
    (.skipT 7) (.skipT 2))) (.cut .d 2 .leaf (.cut .b 4 .leaf (.cut .t 79 (.cut .e 2 .leaf (.cut .c 4 (.cut .b 5
    .leaf (.cut .d 3 .leaf .leaf)) (.cut .b 5 (.cut .d 3 (.cut .c 5 .leaf (.cut .e 3 .leaf (.cut .c 6 .leaf .leaf)))
    .leaf) .leaf))) (.skipT 2))))))) (.cut .t 76 (.cut .c 3 (.cut .d 2 (.cut .t 74 (.skipT 2) (.cut .a 7 (.cut .t 75
    (.skipT 3) (.skipT 2)) (.cut .t 75 (.skipT 3) (.skipT 2)))) .leaf) .leaf) (.cut .c 3 (.cut .t 78 (.cut .d 2
    (.cut .a 7 (.cut .t 77 (.skipT 7) (.skipT 2)) (.cut .t 77 (.skipT 7) (.skipT 2))) (.cut .a 7 (.cut .t 77 (.skipT
    7) (.skipT 2)) .leaf)) (.cut .d 2 (.cut .a 7 .leaf (.cut .b 4 .leaf (.cut .t 79 (.cut .a 8 (.cut .e 2 .leaf
    .leaf) .leaf) (.skipT 2)))) (.cut .a 7 (.cut .b 4 (.cut .t 79 (.cut .e 2 .leaf (.cut .d 3 .leaf .leaf)) (.skipT
    2)) (.cut .t 79 .leaf (.skipT 2))) (.cut .b 4 (.cut .t 79 .leaf (.skipT 2)) .leaf)))) (.cut .t 78 (.cut .d 2
    (.cut .a 7 (.cut .t 77 (.skipT 7) (.skipT 2)) .leaf) .leaf) (.cut .d 2 (.cut .a 7 (.cut .b 4 (.cut .t 79 (.cut
    .e 2 .leaf .leaf) (.skipT 2)) (.cut .t 79 .leaf (.skipT 2))) (.cut .b 4 (.cut .t 79 .leaf (.skipT 2)) .leaf))
    .leaf))))) (.skipS 2)) (.cut .s 37 (.cut .a 6 .leaf (.cut .t 84 (.cut .c 3 (.cut .d 2 (.cut .t 82 (.cut .a 7
    .leaf (.cut .b 4 .leaf (.cut .t 81 (.skipT 3) (.skipT 2)))) .leaf) (.cut .t 82 (.cut .a 7 (.cut .b 4 .leaf (.cut
    .t 81 (.skipT 3) (.skipT 2))) (.cut .b 4 (.cut .t 81 (.skipT 3) (.skipT 2)) .leaf)) (.cut .a 7 .leaf (.cut .b 4
    (.cut .t 83 (.cut .a 8 .leaf (.cut .e 2 .leaf (.cut .a 9 .leaf (.cut .a 10 .leaf (.cut .d 3 .leaf (.cut .a 11
    .leaf (.cut .a 12 (.cut .e 3 .leaf .leaf) .leaf))))))) (.skipT 2)) (.cut .t 83 .leaf (.skipT 2)))))) (.cut .d 2
    (.cut .t 82 (.cut .a 7 (.cut .b 4 .leaf (.cut .t 81 (.skipT 3) (.skipT 2))) (.cut .b 4 (.cut .t 81 (.skipT 3)
    (.skipT 2)) .leaf)) (.cut .a 7 .leaf (.cut .b 4 (.cut .t 83 (.cut .a 8 .leaf (.cut .e 2 .leaf (.cut .c 4 .leaf
    (.cut .a 9 (.cut .c 5 .leaf .leaf) .leaf)))) (.skipT 2)) (.cut .t 83 .leaf (.skipT 2))))) (.cut .t 82 (.cut .a 7
    (.cut .b 4 (.cut .t 81 (.skipT 3) (.skipT 2)) .leaf) .leaf) (.cut .a 7 (.cut .b 4 (.cut .t 83 (.cut .e 2 (.cut
    .c 4 .leaf .leaf) .leaf) (.skipT 2)) .leaf) .leaf)))) (.cut .c 3 (.cut .d 2 .leaf (.cut .t 86 (.cut .a 7 .leaf
    (.cut .b 4 .leaf (.cut .t 85 (.skipT 5) (.skipT 2)))) .leaf)) (.cut .d 2 (.cut .t 86 (.cut .a 7 .leaf (.cut .b 4
    .leaf (.cut .t 85 (.skipT 5) (.skipT 2)))) .leaf) (.cut .t 86 (.cut .a 7 (.cut .b 4 .leaf (.cut .t 85 (.skipT 5)
    (.skipT 2))) (.cut .b 4 (.cut .t 85 (.skipT 5) (.skipT 2)) .leaf)) (.cut .a 7 (.cut .b 4 .leaf (.cut .t 87
    (.skipT 3) (.skipT 2))) (.cut .b 4 (.cut .t 87 (.skipT 3) (.skipT 2)) (.cut .t 87 (.skipT 3) (.skipT 2)))))))))
    (.skipS 2))) (.cut .t 80 (.cut .s 39 (.skipS 3) (.skipS 2)) (.cut .s 39 (.skipS 3) (.skipS 2))))) (.cut .b 3
    .leaf (.cut .s 38 (.cut .t 98 (.cut .s 37 (.cut .a 6 .leaf (.cut .t 93 (.cut .c 3 .leaf (.cut .d 2 .leaf (.cut
    .t 90 (.cut .a 7 .leaf (.cut .b 4 (.cut .t 89 (.cut .a 8 .leaf (.cut .e 2 .leaf (.cut .c 4 .leaf (.cut .a 9
    .leaf (.cut .a 10 .leaf (.cut .d 3 .leaf (.cut .a 11 .leaf (.cut .c 5 .leaf (.cut .a 12 .leaf (.cut .e 3 .leaf
    (.cut .a 13 (.cut .c 6 .leaf (.cut .d 4 (.cut .c 7 .leaf .leaf) .leaf)) (.cut .c 6 (.cut .d 4 (.cut .a 14 .leaf
    .leaf) .leaf) .leaf)))))))))))) (.skipT 2)) (.cut .t 89 (.cut .a 8 (.cut .e 2 (.cut .c 4 (.cut .b 5 (.cut .d 3
    .leaf .leaf) .leaf) .leaf) .leaf) .leaf) (.skipT 2)))) (.cut .a 7 .leaf (.cut .b 4 .leaf (.cut .t 91 (.skipT 7)
    (.cut .t 92 (.skipT 2) (.skipT 3)))))))) .leaf)) (.skipS 2)) .leaf) .leaf))))))) (.cut .t 73 (.cut .c 2 .leaf
    (.cut .a 5 .leaf (.cut .s 45 (.cut .t 62 (.cut .b 3 (.cut .s 42 (.cut .t 58 (.cut .a 6 .leaf (.cut .s 41 (.cut
    .t 56 (.cut .t 55 (.skipT 5) (.skipT 2)) (.cut .t 57 (.skipT 3) (.skipT 2))) (.skipS 2))) (.cut .a 6 .leaf (.cut
    .s 41 (.cut .t 60 (.cut .t 59 (.cut .c 3 .leaf (.cut .a 7 .leaf (.cut .d 2 .leaf (.cut .e 2 .leaf (.cut .a 8
    (.cut .c 4 .leaf .leaf) .leaf))))) (.skipT 2)) .leaf) (.skipS 2)))) (.cut .t 58 (.cut .s 43 (.cut .a 6 .leaf
    (.cut .t 56 (.cut .t 55 (.skipT 5) (.skipT 2)) .leaf)) .leaf) .leaf)) (.cut .s 42 (.cut .t 58 (.cut .a 6 (.cut
    .s 41 (.cut .t 56 .leaf (.cut .t 57 (.skipT 3) (.skipT 2))) (.skipS 2)) (.cut .s 41 .leaf (.skipS 2))) (.cut .a
    6 (.cut .s 41 (.cut .t 60 (.cut .t 59 (.cut .c 3 (.cut .d 2 (.cut .b 4 .leaf (.cut .e 2 (.cut .b 5 .leaf .leaf)
    .leaf)) .leaf) .leaf) (.skipT 2)) (.cut .c 3 (.cut .t 61 (.cut .d 2 .leaf (.cut .b 4 .leaf (.cut .e 2 (.cut .b 5
    (.cut .d 3 .leaf .leaf) .leaf) .leaf))) (.skipT 2)) (.cut .t 61 (.cut .d 2 (.cut .b 4 (.cut .e 2 .leaf .leaf)
    .leaf) .leaf) (.skipT 2)))) (.skipS 2)) (.cut .s 41 (.cut .t 60 .leaf (.cut .c 3 (.cut .t 61 .leaf (.skipT 2))
    .leaf)) (.skipS 2)))) (.cut .t 58 (.cut .s 43 (.cut .a 6 (.cut .t 56 (.cut .t 55 (.skipT 5) (.skipT 2)) (.cut .t
    57 (.skipT 3) (.skipT 2))) (.cut .t 56 .leaf (.cut .t 57 (.skipT 3) (.skipT 2)))) (.cut .a 6 (.cut .t 56 (.cut
    .s 44 (.skipS 2) (.skipS 3)) (.cut .s 44 (.skipS 2) (.skipS 3))) (.cut .t 56 (.cut .s 44 (.skipS 2) (.skipS 3))
    (.cut .s 44 (.skipS 2) (.skipS 3))))) (.cut .s 43 (.cut .a 6 (.cut .t 60 (.cut .t 59 (.cut .c 3 .leaf (.cut .d 2
    (.cut .b 4 .leaf (.cut .e 2 .leaf (.cut .c 4 .leaf (.cut .b 5 .leaf .leaf)))) (.cut .b 4 (.cut .e 2 .leaf .leaf)
    .leaf))) (.skipT 2)) (.cut .c 3 .leaf (.cut .t 61 (.cut .d 2 .leaf (.cut .b 4 .leaf (.cut .e 2 .leaf (.cut .c 4
    .leaf (.cut .b 5 .leaf (.cut .d 3 .leaf (.cut .b 6 (.cut .c 5 .leaf (.cut .e 3 .leaf (.cut .c 6 (.cut .d 4 .leaf
    .leaf) .leaf))) (.cut .c 5 (.cut .e 3 .leaf .leaf) .leaf)))))))) (.skipT 2)))) (.cut .t 60 (.cut .t 59 (.cut .c
    3 (.cut .a 7 (.cut .d 2 (.cut .b 4 .leaf .leaf) .leaf) .leaf) .leaf) (.skipT 2)) (.cut .c 3 (.cut .t 61 (.cut .a
    7 (.cut .d 2 .leaf (.cut .b 4 .leaf .leaf)) (.cut .d 2 (.cut .b 4 .leaf (.cut .e 2 (.cut .a 8 .leaf .leaf)
    .leaf)) .leaf)) (.skipT 2)) (.cut .t 61 (.cut .a 7 (.cut .d 2 (.cut .b 4 (.cut .e 2 .leaf .leaf) .leaf) .leaf)
    .leaf) (.skipT 2))))) (.cut .a 6 (.cut .s 44 (.skipS 2) (.skipS 3)) (.cut .s 44 (.skipS 2) (.skipS 3)))))))
    (.cut .b 3 .leaf (.cut .s 42 (.cut .t 67 (.cut .a 6 (.cut .s 41 (.cut .t 64 (.cut .c 3 .leaf (.cut .t 63 (.skipT
    3) (.skipT 2))) (.cut .t 65 (.skipT 5) .leaf)) (.skipS 2)) (.cut .s 41 (.cut .t 64 (.cut .c 3 (.cut .t 63
    (.skipT 3) (.skipT 2)) (.cut .t 63 (.skipT 3) (.skipT 2))) (.cut .t 65 (.skipT 5) (.cut .c 3 (.cut .t 66 (.skipT
    2) (.cut .a 7 (.cut .d 2 .leaf (.cut .b 4 .leaf (.cut .e 2 .leaf (.cut .b 5 (.cut .d 3 .leaf .leaf) .leaf))))
    (.cut .d 2 (.cut .b 4 .leaf (.cut .e 2 .leaf (.cut .a 8 .leaf (.cut .b 5 (.cut .a 9 .leaf (.cut .a 10 .leaf
    .leaf)) (.cut .a 9 (.cut .b 6 (.cut .e 3 .leaf .leaf) .leaf) .leaf))))) (.cut .b 4 (.cut .e 2 .leaf (.cut .a 8
    (.cut .d 3 .leaf .leaf) .leaf)) .leaf)))) (.cut .t 66 (.skipT 2) (.cut .a 7 (.cut .d 2 (.cut .b 4 .leaf (.cut .e
    2 (.cut .c 4 .leaf (.cut .b 5 .leaf .leaf)) .leaf)) .leaf) (.cut .d 2 (.cut .b 4 (.cut .e 2 (.cut .a 8 .leaf
    .leaf) .leaf) .leaf) .leaf)))))) (.skipS 2))) (.cut .a 6 .leaf (.cut .s 41 (.cut .t 70 (.cut .t 68 (.skipT 2)
    (.cut .c 3 (.cut .t 69 (.skipT 3) (.skipT 2)) (.cut .t 69 (.skipT 3) (.skipT 2)))) (.cut .c 3 .leaf (.cut .t 71
    (.cut .a 7 (.cut .d 2 .leaf (.cut .b 4 .leaf (.cut .e 2 .leaf (.cut .c 4 .leaf (.cut .b 5 .leaf .leaf))))) (.cut
    .d 2 (.cut .b 4 .leaf (.cut .a 8 .leaf (.cut .e 2 .leaf (.cut .c 4 .leaf (.cut .b 5 .leaf (.cut .a 9 .leaf
    .leaf)))))) (.cut .b 4 (.cut .a 8 .leaf (.cut .e 2 .leaf .leaf)) .leaf))) (.cut .a 7 .leaf (.cut .d 2 .leaf
    (.cut .t 72 (.skipT 2) (.cut .b 4 .leaf (.cut .a 8 (.cut .e 2 .leaf (.cut .c 4 .leaf (.cut .b 5 .leaf .leaf)))
    (.cut .e 2 (.cut .c 4 (.cut .b 5 .leaf (.cut .a 9 .leaf (.cut .a 10 .leaf (.cut .d 3 .leaf (.cut .b 6 .leaf
    (.cut .a 11 .leaf (.cut .a 12 .leaf (.cut .b 7 .leaf (.cut .a 13 .leaf (.cut .d 4 .leaf (.cut .a 14 .leaf (.cut
    .b 8 .leaf (.cut .a 15 .leaf (.cut .a 16 .leaf (.cut .b 9 .leaf (.cut .a 17 .leaf (.cut .d 5 .leaf
    .leaf))))))))))))))))) (.cut .b 5 (.cut .a 9 .leaf (.cut .a 10 .leaf (.cut .d 3 .leaf (.cut .a 11 .leaf (.cut .c
    5 .leaf .leaf))))) (.cut .a 9 (.cut .d 3 .leaf (.cut .b 6 .leaf (.cut .c 5 (.cut .b 7 .leaf (.cut .d 4 .leaf
    (.cut .b 8 .leaf (.cut .b 9 .leaf (.cut .d 5 .leaf (.cut .b 10 .leaf .leaf)))))) .leaf))) .leaf)))
    .leaf))))))))) (.skipS 2)))) (.cut .t 67 (.cut .s 43 (.cut .a 6 .leaf (.cut .t 64 (.cut .c 3 (.cut .t 63 (.skipT
    3) (.skipT 2)) (.cut .t 63 (.skipT 3) (.skipT 2))) (.cut .t 65 (.skipT 5) (.cut .c 3 .leaf (.cut .t 66 (.skipT
    2) (.cut .a 7 .leaf (.cut .d 2 .leaf (.cut .b 4 .leaf (.cut .e 2 (.cut .a 8 .leaf (.cut .c 4 (.cut .b 5 .leaf
    (.cut .a 9 .leaf .leaf)) (.cut .b 5 (.cut .a 9 .leaf .leaf) .leaf))) (.cut .a 8 (.cut .c 4 (.cut .b 5 (.cut .d 3
    .leaf (.cut .e 3 .leaf .leaf)) .leaf) .leaf) .leaf)))))))))) (.cut .a 6 .leaf (.cut .s 44 (.skipS 2) (.skipS
    3)))) (.cut .s 43 (.cut .a 6 .leaf (.cut .t 70 (.cut .t 68 (.skipT 2) .leaf) .leaf)) .leaf))))) (.cut .t 62
    (.cut .b 3 .leaf (.cut .t 58 (.cut .s 47 (.cut .a 6 (.cut .t 56 (.cut .s 46 (.skipS 2) .leaf) .leaf) (.cut .t 56
    (.cut .s 46 (.skipS 2) (.cut .t 55 (.skipT 5) (.skipT 2))) (.cut .s 46 (.skipS 2) (.cut .t 57 (.skipT 3) (.skipT
    2))))) (.cut .a 6 .leaf (.cut .s 48 (.skipS 2) (.cut .t 56 (.cut .s 49 (.skipS 7) (.skipS 2)) (.cut .s 49
    (.skipS 7) (.skipS 2)))))) (.cut .s 47 (.cut .a 6 .leaf (.cut .s 46 (.skipS 2) (.cut .t 60 (.cut .t 59 (.cut .c
    3 .leaf (.cut .a 7 .leaf (.cut .b 4 .leaf (.cut .d 2 .leaf (.cut .e 2 (.cut .a 8 .leaf (.cut .c 4 (.cut .b 5
    .leaf (.cut .a 9 .leaf (.cut .a 10 .leaf (.cut .d 3 (.cut .b 6 .leaf (.cut .a 11 .leaf (.cut .a 12 (.cut .b 7
    .leaf .leaf) .leaf))) (.cut .b 6 (.cut .a 11 .leaf .leaf) .leaf))))) (.cut .b 5 (.cut .a 9 .leaf (.cut .a 10
    .leaf (.cut .d 3 (.cut .a 11 (.cut .c 5 .leaf .leaf) .leaf) .leaf))) (.cut .a 9 (.cut .d 3 (.cut .b 6 (.cut .c 5
    .leaf (.cut .c 6 .leaf (.cut .c 7 .leaf .leaf))) .leaf) .leaf) .leaf)))) .leaf))))) (.skipT 2)) .leaf)))
    .leaf))) .leaf)))) (.cut .c 2 .leaf (.cut .a 5 .leaf (.cut .s 45 (.cut .t 88 (.cut .b 3 .leaf (.cut .s 42 (.cut
    .t 80 (.cut .a 6 .leaf (.cut .s 41 (.cut .t 76 (.cut .c 3 .leaf (.cut .t 74 (.skipT 2) .leaf)) .leaf) (.skipS
    2))) .leaf) .leaf)) .leaf) .leaf)))))) (.cut .a 4 .leaf (.cut .s 40 (.cut .t 222 (.cut .c 2 .leaf (.cut .s 36
    (.cut .a 5 .leaf (.cut .t 148 (.cut .b 3 .leaf (.cut .s 34 (.skipS 2) .leaf)) .leaf)) .leaf)) .leaf) .leaf))))))
    (.cut .t 54 (.cut .b 2 .leaf (.cut .s 102 (.cut .t 36 .order (.cut .a 4 .leaf (.cut .s 68 (.cut .t 43 .order
    (.cut .c 2 .leaf (.cut .a 5 .leaf (.cut .s 58 (.cut .t 48 .order (.cut .b 3 .leaf (.cut .s 54 (.cut .t 51 .order
    (.cut .a 6 .leaf (.cut .s 52 (.cut .t 52 (.skipT 2) (.cut .s 51 (.skipS 3) (.skipS 2))) (.cut .t 52 .order
    .leaf)))) .order))) .order)))) .order))) .order)) .leaf)))))) (initial 11) = true := by decide +kernel

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8000 in
private theorem accepted_7_13 : check 7 13
  (.cut .a 2 .leaf (.cut .s 28 (.cut .t 30 (.cut .a 3 (.cut .s 18 (.cut .t 20 (.cut .b 2 (.cut .s 15 (.cut .t 17
    (.cut .t 15 (.skipT 3) (.cut .s 14 (.skipS 2) (.skipS 3))) (.cut .s 14 (.skipS 2) (.skipS 3))) (.cut .t 17 (.cut
    .t 15 .order (.cut .s 16 (.skipS 2) .order)) .leaf)) (.cut .s 15 (.cut .t 17 .leaf (.cut .s 14 (.skipS 2)
    (.skipS 3))) (.cut .t 17 (.cut .t 15 .order (.cut .s 16 (.skipS 2) .order)) (.cut .s 16 (.skipS 2) (.cut .t 18
    (.skipT 2) (.cut .s 17 (.cut .t 19 (.cut .c 2 (.cut .d 2 (.cut .b 3 .leaf (.cut .e 2 .leaf .leaf)) (.cut .b 3
    (.cut .e 2 .leaf .leaf) .leaf)) .leaf) (.skipT 2)) (.skipS 2))))))) (.cut .b 2 .leaf (.cut .s 15 (.cut .t 24
    (.cut .s 14 (.skipS 2) (.skipS 3)) (.cut .s 14 (.skipS 2) (.skipS 3))) (.cut .t 24 (.cut .s 16 (.skipS 2) (.cut
    .t 22 (.cut .s 17 (.cut .c 2 (.cut .t 21 (.skipT 3) (.skipT 2)) (.cut .t 21 (.skipT 3) (.skipT 2))) (.skipS 2))
    (.cut .s 17 (.cut .c 2 .leaf (.cut .t 23 (.cut .d 2 .leaf (.cut .b 3 .leaf (.cut .e 2 (.cut .c 3 (.cut .b 4
    .leaf .leaf) .leaf) .leaf))) (.skipT 2))) (.skipS 2)))) (.cut .s 16 (.skipS 2) .leaf))))) (.cut .t 20 (.cut .b 2
    .leaf (.cut .t 17 .order (.cut .s 22 (.cut .s 20 (.cut .t 18 .order (.cut .t 19 .order (.skipT 2))) .order)
    .order))) (.cut .b 2 .leaf (.cut .s 22 (.cut .t 24 (.cut .s 20 (.cut .t 22 (.cut .s 19 (.cut .c 2 .leaf (.cut .t
    21 (.skipT 3) (.skipT 2))) (.skipS 2)) .leaf) .leaf) .leaf) .leaf)))) (.cut .s 18 (.cut .t 20 (.cut .b 2 (.cut
    .s 15 .leaf (.cut .t 17 .leaf (.cut .a 4 (.cut .s 16 (.skipS 2) (.cut .t 18 (.skipT 2) (.cut .s 17 .leaf (.skipS
    2)))) .leaf))) .leaf) (.cut .b 2 (.cut .s 15 (.cut .t 24 .leaf (.cut .a 4 (.cut .s 14 (.skipS 2) (.skipS 3))
    .leaf)) (.cut .t 24 (.cut .a 4 (.cut .s 16 (.skipS 2) (.cut .t 22 (.cut .s 17 .leaf (.skipS 2)) (.cut .s 17
    (.cut .c 2 (.cut .t 23 .leaf (.skipT 2)) .leaf) (.skipS 2)))) .leaf) (.cut .a 4 (.cut .s 16 (.skipS 2) (.cut .s
    17 (.cut .t 27 (.cut .c 2 (.cut .t 25 (.skipT 5) (.cut .t 26 (.skipT 2) (.skipT 3))) (.cut .t 25 (.skipT 5)
    (.cut .t 26 (.skipT 2) (.skipT 3)))) (.cut .c 2 .leaf (.cut .t 28 (.skipT 2) (.cut .d 2 .leaf (.cut .t 29 .leaf
    (.skipT 2)))))) (.skipS 2))) (.cut .s 16 (.skipS 2) (.cut .s 17 .leaf (.skipS 2)))))) .leaf)) (.cut .t 20 (.cut
    .b 2 (.cut .t 17 .order (.cut .s 22 (.cut .a 4 (.cut .s 20 (.cut .t 18 .order (.cut .t 19 .order (.skipT 2)))
    .order) .leaf) .order)) .leaf) (.cut .b 2 (.cut .s 22 (.cut .t 24 (.cut .a 4 (.cut .s 20 (.cut .t 22 (.cut .s 19
    (.cut .c 2 (.cut .t 21 (.skipT 3) (.skipT 2)) .leaf) (.skipS 2)) (.cut .s 19 (.cut .c 2 .leaf (.cut .t 23 .leaf
    (.skipT 2))) (.skipS 2))) (.cut .t 22 (.cut .c 2 .leaf (.cut .t 21 .order (.skipT 2))) (.cut .c 2 .leaf (.cut .s
    21 (.skipS 3) (.skipS 2))))) (.cut .s 20 (.cut .t 22 .leaf (.cut .s 19 .leaf (.skipS 2))) (.cut .t 22 (.cut .c 2
    (.cut .t 21 .order (.skipT 2)) .leaf) (.cut .c 2 (.cut .s 21 (.skipS 3) (.skipS 2)) (.cut .s 21 (.skipS 3)
    (.skipS 2)))))) (.cut .a 4 (.cut .s 20 (.cut .t 27 (.cut .s 19 (.cut .c 2 .leaf (.cut .t 25 (.skipT 5) (.cut .t
    26 (.skipT 2) (.skipT 3)))) (.skipS 2)) .leaf) .leaf) (.cut .s 20 (.cut .t 27 (.cut .s 19 (.cut .c 2 (.cut .t 25
    (.skipT 5) (.cut .a 5 (.cut .t 26 (.skipT 2) (.skipT 3)) .leaf)) .leaf) (.skipS 2)) (.cut .s 19 (.cut .c 2 (.cut
    .a 5 (.cut .t 28 (.skipT 2) (.cut .t 29 (.cut .d 2 .leaf (.cut .e 2 .leaf .leaf)) (.skipT 2))) (.cut .t 28
    (.skipT 2) (.cut .t 29 .leaf (.skipT 2)))) .leaf) (.skipS 2))) (.cut .t 27 (.cut .c 2 (.cut .s 21 (.skipS 3)
    (.skipS 2)) (.cut .s 21 (.skipS 3) (.skipS 2))) (.cut .c 2 (.cut .s 21 (.skipS 3) (.skipS 2)) (.cut .s 21
    (.skipS 3) (.skipS 2))))))) (.cut .t 24 (.cut .a 4 (.cut .s 25 (.cut .t 22 .order .leaf) .order) (.cut .s 25
    (.cut .t 22 .order (.cut .s 23 (.cut .c 2 (.cut .a 5 (.cut .t 23 .order (.skipT 2)) (.cut .t 23 .order (.skipT
    2))) (.cut .a 5 (.cut .t 23 .order (.skipT 2)) .leaf)) .order)) .order)) (.cut .a 4 .leaf (.cut .s 25 (.cut .t
    27 (.cut .s 23 (.cut .c 2 (.cut .t 25 (.skipT 5) (.cut .a 5 .leaf (.cut .t 26 (.skipT 2) (.skipT 3)))) (.cut .t
    25 (.skipT 5) (.cut .a 5 (.cut .t 26 (.skipT 2) (.skipT 3)) (.cut .t 26 (.skipT 2) (.skipT 3))))) (.cut .c 2
    (.cut .t 25 (.skipT 5) .leaf) (.cut .t 25 (.skipT 5) (.cut .a 5 .leaf (.cut .s 24 (.skipS 2) (.skipS 5))))))
    (.cut .s 23 (.cut .c 2 .leaf (.cut .a 5 .leaf (.cut .t 28 (.skipT 2) (.cut .t 29 (.cut .d 2 (.cut .a 6 .leaf
    (.cut .e 2 .leaf (.cut .a 7 (.cut .c 3 .leaf .leaf) .leaf))) (.cut .a 6 (.cut .e 2 .leaf .leaf) .leaf)) (.skipT
    2))))) (.cut .c 2 .leaf (.cut .a 5 .leaf (.cut .s 24 (.skipS 2) (.skipS 5)))))) (.cut .t 27 (.cut .c 2 .leaf
    (.cut .t 25 .order (.cut .a 5 .leaf (.cut .s 26 (.skipS 2) .order)))) .leaf))))) (.cut .s 22 (.cut .t 24 .leaf
    (.cut .a 4 (.cut .s 20 (.cut .t 27 .leaf (.cut .s 19 .leaf (.skipS 2))) (.cut .t 27 (.cut .c 2 (.cut .s 21
    (.skipS 3) (.skipS 2)) .leaf) (.cut .c 2 (.cut .s 21 (.skipS 3) (.skipS 2)) .leaf))) .leaf)) (.cut .t 24 (.cut
    .a 4 (.cut .s 25 (.cut .t 22 .order (.cut .s 23 .leaf .order)) .order) .leaf) (.cut .a 4 (.cut .s 25 (.cut .t 27
    (.cut .s 23 (.cut .c 2 (.cut .t 25 (.skipT 5) (.cut .t 26 (.skipT 2) (.skipT 3))) .leaf) (.cut .c 2 (.cut .t 25
    (.skipT 5) (.cut .s 24 (.skipS 2) (.skipS 5))) (.cut .t 25 (.skipT 5) (.cut .s 24 (.skipS 2) (.skipS 5)))))
    (.cut .s 23 (.cut .c 2 (.cut .t 28 (.skipT 2) (.cut .t 29 (.cut .b 3 .leaf (.cut .d 2 (.cut .e 2 (.cut .b 4
    .leaf .leaf) .leaf) .leaf)) (.skipT 2))) .leaf) (.cut .c 2 (.cut .s 24 (.skipS 2) (.skipS 5)) (.cut .s 24
    (.skipS 2) (.skipS 5))))) (.cut .t 27 (.cut .c 2 (.cut .t 25 .order (.cut .s 26 (.skipS 2) .order)) (.cut .t 25
    .order (.cut .s 26 (.skipS 2) .order))) (.cut .c 2 .leaf (.cut .s 26 (.skipS 2) (.cut .t 28 (.skipT 2) (.cut .s
    27 (.skipS 3) (.skipS 2))))))) (.cut .s 25 .leaf (.cut .t 27 .leaf (.cut .c 2 (.cut .a 5 (.cut .s 26 (.skipS 2)
    (.cut .t 28 (.skipT 2) (.cut .s 27 (.skipS 3) (.skipS 2)))) .leaf) .leaf)))))))))) (.cut .a 3 (.cut .s 18 (.cut
    .t 62 (.cut .b 2 .leaf (.cut .s 15 (.cut .t 41 (.cut .s 14 (.skipS 2) (.skipS 3)) .leaf) .leaf)) .leaf) .leaf)
    (.cut .s 18 (.cut .t 62 (.cut .b 2 (.cut .s 15 (.cut .t 41 (.cut .a 4 (.cut .s 14 (.skipS 2) (.skipS 3)) (.cut
    .s 14 (.skipS 2) (.skipS 3))) (.cut .a 4 (.cut .s 14 (.skipS 2) (.skipS 3)) (.cut .s 14 (.skipS 2) (.skipS 3))))
    (.cut .t 41 (.cut .a 4 (.cut .s 16 (.skipS 2) (.cut .s 17 (.cut .t 35 (.cut .c 2 .leaf (.cut .t 32 (.cut .d 2
    .leaf (.cut .t 31 (.cut .e 2 .leaf (.cut .c 3 .leaf .leaf)) (.skipT 2))) .leaf)) .leaf) (.skipS 2))) (.cut .s 16
    (.skipS 2) (.cut .s 17 (.cut .t 35 (.cut .c 2 (.cut .a 5 (.cut .t 32 (.cut .d 2 (.cut .t 31 .leaf (.skipT 2))
    .leaf) (.cut .d 2 .leaf (.cut .t 33 (.skipT 3) (.cut .t 34 (.skipT 2) (.skipT 5))))) (.cut .t 32 .leaf (.cut .d
    2 (.cut .t 33 (.skipT 3) (.cut .t 34 (.skipT 2) (.skipT 5))) .leaf))) .leaf) (.cut .c 2 (.cut .a 5 (.cut .t 38
    (.cut .d 2 .leaf (.cut .t 36 (.skipT 2) .leaf)) .leaf) (.cut .t 38 (.cut .d 2 (.cut .t 36 (.skipT 2) (.cut .t 37
    (.cut .a 6 .leaf .leaf) (.skipT 2))) .leaf) (.cut .d 2 .leaf (.cut .t 39 (.skipT 3) (.cut .a 6 (.cut .t 40
    (.skipT 2) (.cut .e 2 .leaf .leaf)) .leaf))))) (.cut .a 5 (.cut .t 38 (.cut .d 2 (.cut .t 36 (.skipT 2) (.cut .t
    37 .leaf (.skipT 2))) .leaf) (.cut .d 2 (.cut .t 39 (.skipT 3) (.cut .t 40 (.skipT 2) .leaf)) .leaf)) .leaf)))
    (.skipS 2)))) (.cut .a 4 .leaf (.cut .s 16 (.skipS 2) (.cut .s 17 (.cut .t 50 (.cut .c 2 (.cut .a 5 .leaf (.cut
    .t 45 (.cut .d 2 .leaf (.cut .t 43 (.cut .a 6 .leaf (.cut .t 42 (.skipT 2) (.cut .a 7 (.cut .e 2 (.cut .d 3
    .leaf .leaf) .leaf) .leaf))) (.cut .a 6 .leaf (.cut .t 44 (.skipT 2) (.skipT 3))))) .leaf)) (.cut .a 5 (.cut .t
    45 (.cut .d 2 .leaf (.cut .t 43 .leaf (.cut .t 44 (.skipT 2) (.skipT 3)))) (.cut .d 2 .leaf (.cut .t 47 (.cut .t
    46 (.skipT 2) (.cut .c 3 .leaf (.cut .e 2 .leaf (.cut .d 3 .leaf (.cut .c 4 (.cut .d 4 .leaf (.cut .e 3 .leaf
    .leaf)) .leaf))))) .leaf))) (.cut .t 45 (.cut .d 2 (.cut .t 43 .leaf (.cut .a 6 (.cut .t 44 (.skipT 2) (.skipT
    3)) .leaf)) .leaf) (.cut .d 2 (.cut .t 47 (.cut .a 6 (.cut .t 46 (.skipT 2) (.cut .c 3 .leaf (.cut .e 2 .leaf
    (.cut .c 4 .leaf .leaf)))) (.cut .t 46 (.skipT 2) .leaf)) (.cut .a 6 .leaf (.cut .t 48 (.skipT 2) (.cut .t 49
    (.skipT 7) (.skipT 2))))) .leaf)))) (.cut .c 2 .leaf (.cut .a 5 .leaf (.cut .t 55 (.cut .d 2 (.cut .t 52 (.cut
    .a 6 .leaf (.cut .t 51 (.skipT 3) (.skipT 2))) .leaf) (.cut .t 52 .leaf (.cut .a 6 (.cut .t 53 .leaf (.cut .t 54
    (.skipT 2) (.skipT 5))) .leaf))) (.cut .d 2 .leaf (.cut .t 58 (.cut .a 6 (.cut .t 56 (.skipT 2) .leaf) (.cut .t
    56 (.skipT 2) (.cut .t 57 (.skipT 3) (.skipT 2)))) (.cut .a 6 .leaf (.cut .t 60 (.cut .t 59 (.cut .a 7 (.cut .c
    3 (.cut .e 2 .leaf (.cut .d 3 .leaf (.cut .d 4 .leaf .leaf))) (.cut .e 2 (.cut .d 3 .leaf .leaf) .leaf)) (.cut
    .c 3 (.cut .e 2 (.cut .d 3 (.cut .a 8 .leaf .leaf) .leaf) .leaf) .leaf)) (.skipT 2)) (.cut .t 61 (.cut .a 7
    .leaf (.cut .c 3 (.cut .e 2 .leaf (.cut .d 3 .leaf (.cut .a 8 .leaf (.cut .a 9 .leaf .leaf)))) (.cut .e 2 (.cut
    .d 3 (.cut .a 8 .leaf (.cut .a 9 .leaf (.cut .c 4 (.cut .a 10 .leaf .leaf) .leaf))) .leaf) .leaf))) (.skipT
    2)))))))))) (.skipS 2)))))) (.cut .s 15 (.cut .t 41 .leaf (.cut .a 4 (.cut .s 14 (.skipS 2) (.skipS 3)) .leaf))
    (.cut .t 41 (.cut .a 4 (.cut .s 16 (.skipS 2) (.cut .s 17 .leaf (.skipS 2))) .leaf) (.cut .a 4 (.cut .s 16
    (.skipS 2) (.cut .s 17 (.cut .t 50 (.cut .c 2 (.cut .t 45 (.cut .d 2 (.cut .b 3 (.cut .t 43 (.cut .t 42 (.skipT
    2) .leaf) (.cut .t 44 (.skipT 2) (.skipT 3))) .leaf) .leaf) (.cut .d 2 (.cut .b 3 .leaf (.cut .t 47 .leaf (.cut
    .t 48 (.skipT 2) (.cut .t 49 (.skipT 7) (.skipT 2))))) .leaf)) .leaf) (.cut .c 2 (.cut .t 55 (.cut .d 2 (.cut .b
    3 .leaf (.cut .t 52 (.cut .t 51 (.skipT 3) (.skipT 2)) .leaf)) (.cut .b 3 (.cut .t 52 (.cut .t 51 (.skipT 3)
    (.skipT 2)) (.cut .t 53 (.cut .e 2 .leaf (.cut .d 3 .leaf .leaf)) .leaf)) .leaf)) (.cut .d 2 .leaf (.cut .b 3
    .leaf (.cut .t 58 .leaf (.cut .t 60 (.cut .t 59 .leaf (.skipT 2)) (.cut .t 61 (.cut .b 4 (.cut .e 2 (.cut .d 3
    .leaf .leaf) .leaf) .leaf) (.skipT 2))))))) (.cut .t 55 .leaf (.cut .d 2 (.cut .b 3 (.cut .t 58 .leaf (.cut .t
    60 (.cut .t 59 .leaf (.skipT 2)) (.cut .t 61 (.cut .c 3 .leaf (.cut .e 2 (.cut .c 4 .leaf .leaf) .leaf)) (.skipT
    2)))) .leaf) .leaf)))) (.skipS 2))) (.cut .s 16 (.skipS 2) (.cut .s 17 .leaf (.skipS 2))))))) (.cut .b 2 (.cut
    .s 15 (.cut .a 4 .leaf (.cut .t 126 (.cut .s 14 (.skipS 2) (.skipS 3)) (.cut .s 14 (.skipS 2) (.skipS 3))))
    (.cut .a 4 .leaf (.cut .t 126 (.cut .s 16 (.skipS 2) (.cut .s 17 (.cut .t 84 (.cut .c 2 .leaf (.cut .a 5 .leaf
    (.cut .t 72 (.cut .d 2 .leaf (.cut .t 67 (.cut .a 6 .leaf (.cut .t 64 (.cut .t 63 (.skipT 3) (.skipT 2)) .leaf))
    .leaf)) .leaf))) .leaf) (.skipS 2))) .leaf))) (.cut .s 15 (.cut .a 4 (.cut .t 126 (.cut .s 14 (.skipS 2) (.skipS
    3)) (.cut .s 14 (.skipS 2) (.skipS 3))) (.cut .t 126 (.cut .s 14 (.skipS 2) (.skipS 3)) (.cut .s 14 (.skipS 2)
    (.skipS 3)))) (.cut .a 4 (.cut .t 126 (.cut .s 16 (.skipS 2) (.cut .s 17 (.cut .t 84 (.cut .c 2 (.cut .t 72
    (.cut .d 2 .leaf (.cut .b 3 .leaf (.cut .t 67 (.cut .t 64 (.cut .t 63 (.skipT 3) (.skipT 2)) .leaf) .leaf)))
    .leaf) (.cut .t 72 (.cut .d 2 (.cut .b 3 .leaf (.cut .t 67 .leaf (.cut .t 69 .leaf (.cut .t 70 (.skipT 2) (.cut
    .t 71 .leaf (.skipT 2)))))) .leaf) (.cut .d 2 (.cut .b 3 .leaf (.cut .t 78 (.cut .t 75 (.cut .t 73 (.cut .c 3
    (.cut .b 4 .leaf .leaf) .leaf) (.cut .t 74 (.skipT 2) (.skipT 3))) (.cut .t 76 (.skipT 2) (.cut .t 77 (.skipT 7)
    (.skipT 2)))) .leaf)) (.cut .b 3 (.cut .t 78 (.cut .t 75 (.cut .t 73 .leaf (.cut .t 74 (.skipT 2) (.skipT 3)))
    (.cut .t 76 (.skipT 2) (.cut .t 77 (.skipT 7) (.skipT 2)))) (.cut .t 81 (.cut .t 79 (.cut .c 3 .leaf (.cut .d 3
    .leaf (.cut .e 2 .leaf .leaf))) .leaf) .leaf)) .leaf)))) (.cut .c 2 .leaf (.cut .t 101 (.cut .d 2 .leaf (.cut .b
    3 .leaf (.cut .t 92 .leaf (.cut .t 96 (.cut .t 94 .leaf (.cut .c 3 (.cut .b 4 (.cut .t 95 (.skipT 5) (.skipT 2))
    .leaf) .leaf)) (.cut .t 98 (.cut .c 3 (.cut .b 4 (.cut .t 97 (.cut .d 3 .leaf .leaf) (.skipT 2)) .leaf) .leaf)
    (.cut .c 3 (.cut .b 4 .leaf (.cut .t 99 (.skipT 3) (.cut .t 100 (.skipT 2) (.cut .d 3 .leaf .leaf)))) (.cut .b 4
    (.cut .t 99 (.skipT 3) (.cut .t 100 (.skipT 2) (.cut .d 3 (.cut .e 2 .leaf (.cut .c 4 .leaf (.cut .c 5 .leaf
    (.cut .e 3 (.cut .c 6 .leaf .leaf) .leaf)))) .leaf))) .leaf))))))) (.cut .d 2 .leaf (.cut .b 3 .leaf (.cut .t
    112 (.cut .t 106 (.cut .t 103 (.cut .c 3 (.cut .b 4 .leaf (.cut .t 102 (.skipT 2) (.cut .d 3 .leaf (.cut .e 2
    .leaf (.cut .b 5 .leaf (.cut .d 4 .leaf (.cut .b 6 .leaf .leaf))))))) (.cut .b 4 (.cut .t 102 (.skipT 2) (.cut
    .d 3 .leaf (.cut .e 2 .leaf (.cut .c 4 .leaf .leaf)))) (.cut .t 102 (.skipT 2) .leaf))) (.cut .c 3 .leaf (.cut
    .b 4 .leaf (.cut .t 104 (.skipT 2) (.cut .t 105 (.skipT 3) (.skipT 2)))))) (.cut .t 109 (.cut .c 3 .leaf (.cut
    .b 4 .leaf (.cut .t 107 (.cut .d 3 .leaf (.cut .e 2 (.cut .b 5 .leaf (.cut .c 4 (.cut .d 4 .leaf (.cut .b 6
    .leaf .leaf)) .leaf)) .leaf)) (.cut .t 108 (.skipT 2) .leaf)))) .leaf)) .leaf)))))) (.skipS 2))) (.cut .s 16
    (.skipS 2) .leaf)) (.cut .t 126 (.cut .s 16 (.skipS 2) (.cut .s 17 (.cut .t 84 .leaf (.cut .c 2 (.cut .a 5 (.cut
    .t 101 (.cut .d 2 (.cut .b 3 (.cut .t 92 (.cut .t 88 (.cut .t 86 (.cut .t 85 (.skipT 5) (.skipT 2)) .leaf)
    .leaf) .leaf) .leaf) .leaf) (.cut .d 2 (.cut .b 3 .leaf (.cut .t 112 (.cut .t 106 .leaf (.cut .t 109 .leaf (.cut
    .b 4 (.cut .t 110 (.skipT 2) (.cut .t 111 (.skipT 3) (.skipT 2))) .leaf))) (.cut .t 119 (.cut .t 115 (.cut .b 4
    (.cut .t 113 (.cut .e 2 .leaf .leaf) .leaf) .leaf) (.cut .b 4 .leaf (.cut .t 117 .leaf (.cut .t 118 (.skipT 2)
    (.skipT 7))))) (.cut .t 122 (.cut .b 4 .leaf (.cut .t 120 (.skipT 2) .leaf)) .leaf)))) (.cut .b 3 (.cut .t 112
    .leaf (.cut .t 119 .leaf (.cut .t 122 (.cut .t 120 (.skipT 2) (.cut .d 3 (.cut .t 121 (.skipT 11) (.skipT 2))
    .leaf)) (.cut .t 124 (.cut .d 3 .leaf (.cut .t 123 (.skipT 3) (.skipT 2))) (.cut .d 3 .leaf (.cut .t 125 (.skipT
    5) (.skipT 2))))))) .leaf))) (.cut .t 101 .leaf (.cut .d 2 (.cut .b 3 (.cut .t 112 .leaf (.cut .a 6 (.cut .t 119
    .leaf (.cut .t 122 .leaf (.cut .t 124 (.cut .t 123 (.skipT 3) (.skipT 2)) .leaf))) .leaf)) .leaf) .leaf)))
    .leaf)) (.skipS 2))) (.cut .s 16 (.skipS 2) (.cut .s 17 (.cut .t 254 (.cut .c 2 (.cut .a 5 (.cut .t 169 (.cut .d
    2 .leaf (.cut .b 3 .leaf .leaf)) (.cut .d 2 .leaf (.cut .b 3 .leaf (.cut .t 203 (.cut .t 185 (.cut .t 177 .leaf
    (.cut .b 4 (.cut .t 181 .leaf (.cut .d 3 (.cut .t 183 .leaf (.cut .t 184 (.skipT 2) (.skipT 5))) .leaf)) .leaf))
    (.cut .t 194 (.cut .b 4 (.cut .t 189 (.cut .d 3 (.cut .t 187 (.cut .t 186 (.skipT 2) (.skipT 11)) .leaf) .leaf)
    (.cut .d 3 .leaf (.cut .t 191 .leaf (.cut .t 192 (.skipT 2) (.cut .t 193 (.cut .e 2 .leaf .leaf) (.skipT 2))))))
    .leaf) (.cut .b 4 .leaf (.cut .t 198 .leaf (.cut .d 3 (.cut .t 200 (.cut .t 199 .leaf (.skipT 2)) (.cut .t 201
    (.skipT 3) (.cut .t 202 (.skipT 2) (.skipT 7)))) .leaf))))) (.cut .t 226 (.cut .t 214 (.cut .b 4 .leaf (.cut .t
    208 (.cut .d 3 (.cut .t 205 (.cut .t 204 (.skipT 2) (.skipT 5)) .leaf) (.cut .t 205 .leaf (.cut .t 206 (.skipT
    2) (.cut .t 207 (.skipT 3) (.skipT 2))))) (.cut .d 3 .leaf (.cut .t 211 (.cut .t 209 (.skipT 11) (.cut .b 5
    (.cut .t 210 (.skipT 2) .leaf) (.cut .t 210 (.skipT 2) .leaf))) (.cut .t 212 (.skipT 2) (.cut .b 5 .leaf (.cut
    .t 213 (.skipT 3) (.skipT 2)))))))) .leaf) .leaf))))) (.cut .t 169 (.cut .d 2 (.cut .b 3 (.cut .t 145 (.cut .a 6
    .leaf .leaf) (.cut .a 6 .leaf (.cut .t 156 (.cut .a 7 (.cut .t 150 (.cut .t 147 (.cut .t 146 (.skipT 2) (.skipT
    3)) .leaf) .leaf) (.cut .t 150 .leaf (.cut .t 153 .leaf (.cut .a 8 (.cut .t 154 (.skipT 2) (.cut .t 155 (.skipT
    5) (.skipT 2))) .leaf)))) (.cut .a 7 .leaf (.cut .t 162 (.cut .t 159 (.cut .a 8 .leaf (.cut .t 157 .leaf (.cut
    .t 158 (.skipT 2) (.skipT 3)))) (.cut .a 8 .leaf (.cut .t 160 (.skipT 2) (.cut .t 161 (.skipT 7) (.skipT 2)))))
    .leaf))))) .leaf) .leaf) (.cut .d 2 (.cut .b 3 .leaf (.cut .t 203 (.cut .a 6 (.cut .t 185 .leaf (.cut .t 194
    (.cut .b 4 (.cut .t 189 .leaf (.cut .t 191 .leaf (.cut .t 192 (.skipT 2) (.cut .t 193 (.cut .e 2 .leaf .leaf)
    (.skipT 2))))) .leaf) (.cut .b 4 .leaf .leaf))) .leaf) (.cut .a 6 (.cut .t 226 (.cut .t 214 (.cut .b 4 .leaf
    (.cut .t 208 .leaf (.cut .t 211 (.cut .t 209 (.skipT 11) (.cut .b 5 (.cut .t 210 (.skipT 2) .leaf) (.cut .t 210
    (.skipT 2) .leaf))) (.cut .t 212 (.skipT 2) (.cut .b 5 .leaf (.cut .t 213 (.skipT 3) (.skipT 2))))))) .leaf)
    .leaf) (.cut .t 226 .leaf (.cut .a 7 (.cut .t 239 .leaf (.cut .b 4 (.cut .t 246 .leaf (.cut .t 250 .leaf (.cut
    .t 252 (.cut .t 251 .leaf (.skipT 2)) .leaf))) .leaf)) .leaf))))) (.cut .b 3 (.cut .t 203 .leaf (.cut .a 6 (.cut
    .t 226 (.cut .t 214 .leaf (.cut .t 220 (.cut .d 3 (.cut .t 217 (.cut .t 215 (.skipT 5) (.cut .t 216 (.skipT 2)
    (.skipT 7))) (.cut .t 218 (.skipT 2) .leaf)) .leaf) (.cut .d 3 .leaf .leaf))) (.cut .t 239 (.cut .t 232 (.cut .d
    3 .leaf (.cut .t 229 (.cut .t 227 .leaf (.cut .t 228 (.skipT 2) (.cut .e 2 .leaf (.cut .d 4 .leaf .leaf))))
    .leaf)) .leaf) .leaf)) .leaf)) .leaf)))) (.cut .a 5 (.cut .t 169 .leaf (.cut .d 2 (.cut .b 3 (.cut .t 203 (.cut
    .t 185 (.cut .t 177 (.cut .c 3 (.cut .t 173 (.cut .t 171 (.cut .t 170 (.skipT 2) (.skipT 3)) (.cut .t 172
    (.skipT 2) .leaf)) .leaf) .leaf) (.cut .c 3 .leaf (.cut .t 181 .leaf (.cut .t 183 .leaf (.cut .t 184 (.skipT 2)
    (.skipT 5)))))) (.cut .t 194 (.cut .c 3 .leaf (.cut .t 189 (.cut .t 187 (.cut .t 186 (.skipT 2) (.skipT 11))
    (.cut .t 188 (.skipT 2) (.skipT 3))) .leaf)) .leaf)) .leaf) .leaf) .leaf)) .leaf)) (.cut .c 2 (.cut .a 5 .leaf
    (.cut .t 510 (.cut .d 2 (.cut .b 3 .leaf (.cut .t 340 (.cut .a 6 .leaf (.cut .t 291 (.cut .a 7 (.cut .t 271
    (.cut .b 4 .leaf .leaf) (.cut .b 4 .leaf (.cut .t 281 (.cut .t 276 .leaf (.cut .t 278 .leaf (.cut .b 5 (.cut .t
    279 (.skipT 3) (.cut .t 280 (.skipT 2) (.cut .e 2 .leaf .leaf))) .leaf))) (.cut .t 286 (.cut .t 283 (.cut .b 5
    .leaf .leaf) (.cut .b 5 .leaf (.cut .t 284 (.skipT 2) (.cut .t 285 (.skipT 3) (.skipT 2))))) (.cut .t 288 (.cut
    .b 5 .leaf (.cut .t 287 (.skipT 7) (.skipT 2))) .leaf))))) (.cut .t 271 .leaf (.cut .b 4 (.cut .t 281 (.cut .a 8
    (.cut .t 276 .leaf (.cut .t 278 .leaf (.cut .t 279 (.skipT 3) (.cut .t 280 (.skipT 2) (.cut .e 2 .leaf
    .leaf))))) .leaf) (.cut .a 8 .leaf (.cut .t 286 .leaf (.cut .t 288 .leaf (.cut .a 9 (.cut .t 289 (.skipT 17)
    (.cut .t 290 (.skipT 2) (.skipT 3))) .leaf))))) .leaf))) (.cut .a 7 .leaf (.cut .t 314 (.cut .b 4 (.cut .t 302
    (.cut .a 8 .leaf (.cut .t 296 (.cut .t 293 (.cut .a 9 (.cut .t 292 (.skipT 2) .leaf) .leaf) (.cut .a 9 .leaf
    (.cut .t 294 (.skipT 2) (.cut .t 295 (.skipT 5) (.skipT 2))))) (.cut .t 299 (.cut .a 9 .leaf (.cut .t 297
    (.skipT 3) (.cut .t 298 (.skipT 2) (.skipT 13)))) .leaf))) .leaf) .leaf) (.cut .b 4 .leaf (.cut .t 327 (.cut .a
    8 (.cut .t 320 (.cut .t 317 (.cut .b 5 (.cut .t 315 (.skipT 3) (.cut .t 316 (.skipT 2) .leaf)) .leaf) (.cut .b 5
    (.cut .t 318 (.skipT 2) .leaf) .leaf)) (.cut .t 323 (.cut .b 5 .leaf (.cut .t 321 (.skipT 3) (.cut .t 322
    (.skipT 2) (.skipT 17)))) (.cut .b 5 .leaf (.cut .t 325 (.cut .t 324 (.skipT 2) (.skipT 5)) .leaf)))) .leaf)
    (.cut .a 8 .leaf (.cut .t 333 (.cut .b 5 (.cut .a 9 (.cut .t 330 .leaf (.cut .t 331 .leaf (.cut .t 332 (.skipT
    2) (.skipT 3)))) .leaf) .leaf) (.cut .t 336 (.cut .b 5 (.cut .a 9 .leaf (.cut .t 334 (.skipT 2) (.cut .t 335
    (.skipT 5) (.skipT 2)))) .leaf) (.cut .b 5 (.cut .a 9 .leaf (.cut .t 338 (.cut .t 337 (.cut .a 10 (.cut .e 2
    .leaf .leaf) .leaf) (.skipT 2)) (.cut .t 339 (.skipT 3) (.skipT 2)))) (.cut .a 9 (.cut .t 338 (.cut .t 337 .leaf
    (.skipT 2)) (.cut .t 339 (.skipT 3) (.skipT 2))) .leaf))))))))))) (.cut .a 6 .leaf (.cut .t 408 (.cut .a 7 .leaf
    (.cut .t 371 (.cut .b 4 .leaf (.cut .t 355 (.cut .a 8 .leaf (.cut .t 347 (.cut .b 5 .leaf (.cut .a 9 .leaf (.cut
    .t 343 (.cut .t 341 (.skipT 11) (.cut .t 342 (.skipT 2) (.skipT 7))) (.cut .t 345 (.cut .t 344 (.skipT 2)
    (.skipT 3)) (.cut .t 346 (.skipT 2) (.cut .a 10 .leaf (.cut .b 6 .leaf (.cut .e 2 (.cut .a 11 .leaf (.cut .a 12
    .leaf (.cut .b 7 .leaf (.cut .a 13 .leaf .leaf)))) .leaf)))))))) (.cut .t 351 (.cut .b 5 .leaf (.cut .a 9 .leaf
    (.cut .t 349 (.cut .t 348 (.skipT 2) .leaf) .leaf))) .leaf))) .leaf)) .leaf)) .leaf)))) (.cut .b 3 (.cut .t 340
    (.cut .a 6 .leaf (.cut .t 291 .leaf (.cut .a 7 (.cut .t 314 (.cut .t 302 (.cut .d 3 (.cut .t 296 (.cut .t 293
    .leaf (.cut .t 294 (.skipT 2) (.cut .t 295 (.skipT 5) (.skipT 2)))) (.cut .t 299 (.cut .t 297 (.skipT 3) .leaf)
    .leaf)) .leaf) (.cut .d 3 .leaf .leaf)) (.cut .t 327 (.cut .d 3 .leaf (.cut .t 320 (.cut .t 317 (.cut .t 315
    (.skipT 3) (.cut .t 316 (.skipT 2) (.cut .d 4 .leaf (.cut .e 2 .leaf .leaf)))) .leaf) .leaf)) .leaf)) (.cut .t
    314 .leaf (.cut .t 327 .leaf (.cut .d 3 (.cut .a 8 (.cut .t 333 .leaf (.cut .t 336 (.cut .t 334 (.skipT 2) (.cut
    .t 335 (.skipT 5) (.skipT 2))) (.cut .t 338 (.cut .t 337 (.cut .e 2 .leaf .leaf) (.skipT 2)) .leaf))) .leaf)
    .leaf)))))) (.cut .a 6 .leaf (.cut .t 408 (.cut .a 7 .leaf (.cut .t 371 (.cut .t 355 (.cut .d 3 (.cut .a 8 .leaf
    (.cut .t 347 .leaf (.cut .t 351 .leaf (.cut .a 9 (.cut .t 353 (.cut .t 352 (.skipT 2) (.cut .e 2 .leaf .leaf))
    .leaf) .leaf)))) .leaf) (.cut .d 3 (.cut .a 8 .leaf (.cut .t 363 (.cut .t 359 (.cut .a 9 .leaf (.cut .t 357
    .leaf (.cut .t 358 (.skipT 2) (.cut .a 10 (.cut .e 2 .leaf .leaf) .leaf)))) (.cut .a 9 .leaf (.cut .t 361 (.cut
    .t 360 (.skipT 2) (.skipT 19)) (.cut .t 362 (.skipT 2) (.skipT 3))))) .leaf)) (.cut .a 8 (.cut .t 363 (.cut .t
    359 .leaf (.cut .t 361 (.cut .t 360 (.skipT 2) (.skipT 19)) (.cut .t 362 (.skipT 2) (.skipT 3)))) (.cut .t 367
    (.cut .t 365 (.cut .t 364 (.skipT 2) (.skipT 5)) .leaf) .leaf)) .leaf))) (.cut .t 389 (.cut .d 3 .leaf (.cut .a
    8 .leaf (.cut .t 380 (.cut .t 375 .leaf (.cut .a 9 (.cut .t 377 .leaf (.cut .t 378 (.skipT 2) (.cut .t 379 .leaf
    (.skipT 2)))) .leaf)) (.cut .a 9 (.cut .t 384 (.cut .t 382 (.cut .t 381 (.skipT 3) (.skipT 2)) .leaf) .leaf)
    (.cut .t 384 .leaf (.cut .t 386 (.cut .a 10 (.cut .t 385 (.skipT 5) (.skipT 2)) .leaf) (.cut .t 387 (.skipT 3)
    (.cut .a 10 (.cut .t 388 (.skipT 2) (.cut .d 4 .leaf (.cut .e 2 .leaf .leaf))) (.cut .t 388 (.skipT 2)
    .leaf))))))))) (.cut .d 3 .leaf (.cut .a 8 .leaf (.cut .t 398 (.cut .a 9 .leaf (.cut .t 393 (.cut .t 391 (.cut
    .a 10 .leaf (.cut .t 390 (.skipT 2) (.skipT 17))) (.cut .a 10 .leaf (.cut .t 392 (.skipT 2) (.skipT 3))))
    .leaf)) .leaf)))))) .leaf))) .leaf)) (.cut .d 2 .leaf (.cut .b 3 .leaf (.cut .t 1022 (.cut .a 6 (.cut .t 681
    (.cut .t 583 (.cut .b 4 (.cut .t 544 .leaf (.cut .d 3 (.cut .t 563 .leaf (.cut .t 573 .leaf (.cut .t 578 (.cut
    .t 575 (.cut .t 574 (.skipT 2) (.skipT 5)) .leaf) .leaf))) .leaf)) .leaf) (.cut .b 4 (.cut .t 628 (.cut .d 3
    .leaf .leaf) (.cut .d 3 .leaf (.cut .t 653 (.cut .t 640 .leaf (.cut .t 646 .leaf (.cut .t 649 .leaf (.cut .d 4
    (.cut .t 651 (.cut .t 650 (.skipT 2) (.skipT 3)) .leaf) .leaf)))) (.cut .t 667 (.cut .t 660 (.cut .t 656 (.cut
    .d 4 .leaf (.cut .t 654 (.skipT 2) (.cut .t 655 (.skipT 5) (.skipT 2)))) (.cut .d 4 .leaf (.cut .t 658 (.cut .t
    657 (.skipT 3) (.skipT 2)) .leaf))) .leaf) .leaf)))) .leaf)) (.cut .t 818 (.cut .b 4 .leaf (.cut .t 743 .leaf
    (.cut .d 3 (.cut .t 779 (.cut .b 5 (.cut .t 761 (.cut .t 752 (.cut .t 747 .leaf (.cut .t 749 .leaf (.cut .t 750
    (.skipT 2) (.cut .t 751 (.cut .e 2 .leaf .leaf) (.skipT 2))))) .leaf) .leaf) .leaf) (.cut .b 5 .leaf (.cut .t
    798 (.cut .t 788 (.cut .t 783 .leaf (.cut .b 6 (.cut .t 785 (.cut .t 784 (.skipT 2) (.skipT 5)) (.cut .t 786
    (.skipT 2) .leaf)) .leaf)) (.cut .t 793 (.cut .b 6 .leaf (.cut .t 790 (.cut .t 789 (.skipT 3) (.skipT 2)) (.cut
    .t 791 (.skipT 7) (.cut .t 792 (.skipT 2) (.skipT 13))))) .leaf)) .leaf))) .leaf))) (.cut .b 4 .leaf (.cut .t
    909 (.cut .d 3 .leaf (.cut .t 861 .leaf (.cut .b 5 (.cut .t 884 .leaf (.cut .t 896 (.cut .t 890 (.cut .d 4 (.cut
    .t 887 (.cut .t 885 (.skipT 3) (.cut .t 886 (.skipT 2) (.cut .e 2 .leaf .leaf))) .leaf) .leaf) (.cut .d 4 .leaf
    (.cut .t 893 .leaf (.cut .t 894 (.skipT 2) (.cut .t 895 (.skipT 5) (.skipT 2)))))) (.cut .t 902 (.cut .d 4 .leaf
    (.cut .t 899 (.cut .t 897 (.skipT 3) .leaf) .leaf)) .leaf))) .leaf))) (.cut .d 3 .leaf (.cut .t 962 (.cut .b 5
    .leaf (.cut .t 935 (.cut .t 922 .leaf (.cut .t 928 .leaf (.cut .d 4 (.cut .b 6 (.cut .t 931 .leaf (.cut .t 933
    .leaf (.cut .t 934 (.skipT 2) (.skipT 5)))) .leaf) .leaf))) (.cut .t 948 (.cut .t 941 (.cut .d 4 (.cut .b 6
    .leaf (.cut .t 938 .leaf (.cut .t 939 (.skipT 3) (.cut .t 940 (.skipT 2) .leaf)))) .leaf) (.cut .d 4 (.cut .b 6
    .leaf (.cut .t 944 (.cut .t 942 (.skipT 2) (.cut .t 943 (.skipT 23) (.skipT 2))) .leaf)) (.cut .b 6 (.cut .t 944
    (.cut .t 942 (.skipT 2) (.cut .t 943 (.skipT 23) (.skipT 2))) (.cut .t 946 (.cut .t 945 (.skipT 3) (.skipT 2))
    .leaf)) .leaf))) (.cut .t 955 (.cut .d 4 .leaf (.cut .b 6 .leaf (.cut .t 951 .leaf (.cut .t 953 (.cut .t 952
    (.skipT 2) (.cut .b 7 (.cut .e 2 (.cut .d 5 .leaf .leaf) .leaf) .leaf)) (.cut .t 954 (.skipT 2) (.skipT 5))))))
    .leaf)))) .leaf)))))) .leaf) (.cut .a 6 .leaf (.cut .t 2046 (.cut .a 7 (.cut .t 1364 .leaf (.cut .b 4 (.cut .t
    1637 .leaf (.cut .d 3 (.cut .t 1819 .leaf (.cut .t 1926 (.cut .t 1871 .leaf (.cut .t 1898 .leaf (.cut .t 1912
    .leaf (.cut .t 1919 .leaf (.cut .t 1922 (.cut .t 1920 (.skipT 2) (.cut .t 1921 (.skipT 17) (.skipT 2))) (.cut .t
    1924 (.cut .t 1923 (.skipT 3) (.skipT 2)) .leaf)))))) .leaf)) .leaf)) .leaf)) .leaf) (.cut .a 7 (.cut .t 4094
    (.cut .b 4 (.cut .t 2729 (.cut .d 3 .leaf .leaf) (.cut .d 3 .leaf (.cut .t 3275 (.cut .t 2977 .leaf (.cut .t
    3119 .leaf (.cut .t 3195 (.cut .d 4 (.cut .t 3157 (.cut .t 3138 .leaf (.cut .t 3147 .leaf (.cut .t 3152 (.cut .t
    3149 .leaf (.cut .t 3150 (.skipT 2) (.cut .t 3151 (.skipT 23) (.skipT 2)))) .leaf))) .leaf) .leaf) (.cut .d 4
    .leaf (.cut .t 3235 .leaf (.cut .t 3255 .leaf (.cut .t 3265 .leaf (.cut .t 3270 .leaf (.cut .d 5 (.cut .t 3272
    .leaf (.cut .t 3273 (.skipT 3) (.cut .t 3274 (.skipT 2) (.skipT 5)))) .leaf))))))))) (.cut .t 3639 (.cut .t 3447
    (.cut .t 3359 (.cut .d 4 .leaf (.cut .t 3316 (.cut .t 3295 (.cut .t 3285 (.cut .t 3280 (.cut .d 5 (.cut .t 3277
    (.cut .t 3276 (.skipT 2) (.skipT 29)) .leaf) .leaf) (.cut .d 5 .leaf (.cut .t 3282 (.cut .t 3281 (.skipT 17)
    (.skipT 2)) (.cut .t 3283 (.skipT 7) (.cut .t 3284 (.skipT 2) (.skipT 3)))))) .leaf) .leaf) .leaf)) .leaf)
    .leaf) .leaf)))) .leaf) (.cut .b 4 .leaf (.cut .t 8190 .leaf (.cut .d 3 (.cut .t 16382 (.cut .b 5 (.cut .t 10921
    (.cut .t 9361 (.cut .t 8737 .leaf (.cut .t 9038 (.cut .t 8885 .leaf (.cut .t 8961 (.cut .t 8923 (.cut .t 8904
    .leaf (.cut .t 8913 .leaf (.cut .t 8918 (.cut .t 8915 .leaf (.cut .t 8916 (.skipT 2) (.cut .t 8917 (.skipT 37)
    (.skipT 2)))) (.cut .t 8920 (.cut .t 8919 (.skipT 3) (.skipT 2)) .leaf)))) .leaf) .leaf)) .leaf)) .leaf) .leaf)
    .leaf) (.cut .b 5 .leaf (.cut .t 32766 (.cut .t 21844 (.cut .t 18723 (.cut .b 6 (.cut .t 17475 .leaf (.cut .t
    18078 .leaf (.cut .t 18395 .leaf (.cut .t 18558 .leaf (.cut .t 18640 (.cut .t 18599 (.cut .t 18578 (.cut .t
    18568 .leaf (.cut .t 18573 .leaf (.cut .t 18575 (.cut .t 18574 (.skipT 2) (.skipT 5)) (.cut .t 18576 (.skipT 2)
    .leaf)))) .leaf) .leaf) .leaf))))) .leaf) (.cut .b 6 .leaf .leaf)) (.cut .t 26213 (.cut .b 6 .leaf (.cut .t
    23830 (.cut .t 22794 (.cut .t 22309 (.cut .b 7 (.cut .t 22074 (.cut .t 21958 .leaf (.cut .t 22016 (.cut .t 21987
    (.cut .t 21972 .leaf (.cut .t 21979 (.cut .t 21975 (.cut .t 21973 (.skipT 7) (.cut .t 21974 (.skipT 2) (.skipT
    3))) .leaf) .leaf)) .leaf) .leaf)) .leaf) .leaf) (.cut .b 7 .leaf (.cut .t 22549 .leaf (.cut .t 22671 (.cut .t
    22610 (.cut .b 8 (.cut .t 22579 (.cut .t 22564 (.cut .t 22556 .leaf (.cut .t 22560 .leaf (.cut .t 22562 .leaf
    (.cut .t 22563 (.skipT 3) (.skipT 2))))) .leaf) .leaf) .leaf) (.cut .b 8 .leaf (.cut .t 22640 .leaf (.cut .t
    22655 (.cut .t 22647 .leaf (.cut .b 9 (.cut .t 22651 (.cut .t 22649 .leaf (.cut .t 22650 (.skipT 2) (.cut .e 2
    .leaf .leaf))) .leaf) .leaf)) (.cut .t 22663 (.cut .b 9 .leaf (.cut .t 22659 .leaf (.cut .t 22661 .leaf (.cut .t
    22662 (.skipT 2) (.skipT 131))))) (.cut .b 9 .leaf (.cut .t 22667 (.cut .t 22665 (.cut .t 22664 (.skipT 2)
    (.skipT 3)) (.cut .t 22666 (.skipT 2) (.skipT 19))) .leaf))))))) .leaf)))) .leaf) .leaf)) .leaf)) .leaf)))
    .leaf)))) (.cut .t 4094 .leaf (.cut .b 4 (.cut .t 8190 .leaf (.cut .d 3 (.cut .a 8 (.cut .t 16382 (.cut .t 10921
    (.cut .t 9361 (.cut .t 8737 .leaf (.cut .t 9038 (.cut .t 8885 (.cut .t 8810 (.cut .t 8773 .leaf (.cut .t 8791
    .leaf (.cut .t 8800 (.cut .t 8795 .leaf (.cut .t 8797 (.cut .t 8796 (.skipT 2) (.skipT 19)) (.cut .t 8798
    (.skipT 2) .leaf))) .leaf))) .leaf) .leaf) .leaf)) .leaf) .leaf) .leaf) .leaf) .leaf)) .leaf)))))))))) (.cut .a
    5 (.cut .t 510 (.cut .d 2 (.cut .b 3 .leaf (.cut .t 340 (.cut .t 291 .leaf (.cut .t 314 .leaf (.cut .c 3 (.cut
    .b 4 (.cut .t 327 .leaf (.cut .t 333 .leaf (.cut .t 336 (.cut .t 334 (.skipT 2) (.cut .t 335 (.skipT 5) (.skipT
    2))) (.cut .t 338 (.cut .t 337 (.cut .e 2 .leaf .leaf) (.skipT 2)) .leaf)))) .leaf) .leaf))) (.cut .t 408 (.cut
    .t 371 (.cut .c 3 (.cut .b 4 .leaf .leaf) .leaf) (.cut .c 3 (.cut .b 4 .leaf (.cut .t 389 .leaf (.cut .t 398
    (.cut .b 5 (.cut .t 393 (.cut .t 391 (.cut .t 390 (.skipT 2) (.skipT 17)) .leaf) .leaf) .leaf) (.cut .b 5 .leaf
    (.cut .t 403 (.cut .t 400 (.cut .t 399 (.skipT 3) (.skipT 2)) (.cut .t 401 (.cut .b 6 .leaf (.cut .e 2 .leaf
    .leaf)) .leaf)) .leaf))))) (.cut .b 4 (.cut .t 389 .leaf (.cut .t 398 (.cut .t 393 .leaf (.cut .t 395 .leaf
    (.cut .c 4 (.cut .t 396 (.skipT 2) (.cut .t 397 .leaf (.skipT 2))) .leaf))) (.cut .t 403 (.cut .c 4 .leaf (.cut
    .t 400 .leaf (.cut .t 401 .leaf (.cut .t 402 (.skipT 2) (.skipT 13))))) (.cut .c 4 .leaf (.cut .t 405 (.cut .t
    404 (.skipT 2) (.skipT 3)) .leaf))))) .leaf))) (.cut .t 453 (.cut .c 3 .leaf (.cut .b 4 .leaf .leaf)) (.cut .c 3
    .leaf (.cut .b 4 .leaf (.cut .t 480 (.cut .t 466 .leaf (.cut .b 5 (.cut .t 473 .leaf (.cut .c 4 (.cut .t 476
    (.cut .t 474 (.skipT 2) (.cut .t 475 (.skipT 5) (.skipT 2))) .leaf) .leaf)) .leaf)) (.cut .t 495 (.cut .b 5
    (.cut .t 487 (.cut .c 4 .leaf (.cut .t 483 (.cut .t 481 (.skipT 13) (.cut .t 482 (.skipT 2) (.skipT 3))) .leaf))
    .leaf) (.cut .t 487 (.cut .c 4 (.cut .t 483 .leaf (.cut .t 485 .leaf (.cut .t 486 (.skipT 2) .leaf))) .leaf)
    (.cut .c 4 (.cut .t 491 (.cut .t 489 (.cut .t 488 (.skipT 2) (.skipT 3)) (.cut .t 490 (.skipT 2) .leaf)) .leaf)
    .leaf))) (.cut .b 5 .leaf (.cut .t 502 (.cut .c 4 .leaf (.cut .t 498 (.cut .t 496 (.skipT 2) (.cut .t 497
    (.skipT 7) (.skipT 2))) (.cut .t 500 (.cut .t 499 (.cut .b 6 .leaf (.cut .e 2 (.cut .c 5 .leaf (.cut .b 7 .leaf
    .leaf)) .leaf)) (.skipT 2)) .leaf))) .leaf)))))))))) (.cut .b 3 (.cut .t 340 .leaf (.cut .t 408 .leaf (.cut .t
    453 (.cut .c 3 (.cut .t 429 (.cut .d 3 (.cut .t 418 .leaf (.cut .t 423 (.cut .t 420 (.cut .t 419 .leaf (.skipT
    2)) (.cut .t 421 (.cut .e 2 .leaf .leaf) .leaf)) .leaf)) .leaf) (.cut .d 3 .leaf .leaf)) .leaf) (.cut .c 3 (.cut
    .t 480 (.cut .d 3 .leaf (.cut .t 466 (.cut .t 459 (.cut .t 456 .leaf (.cut .t 457 .leaf (.cut .t 458 (.skipT 2)
    (.skipT 3)))) (.cut .t 462 (.cut .t 460 (.skipT 2) (.cut .t 461 (.cut .d 4 .leaf .leaf) (.skipT 2))) (.cut .t
    464 (.cut .t 463 (.cut .d 4 .leaf (.cut .e 2 .leaf .leaf)) (.skipT 2)) .leaf))) .leaf)) .leaf) .leaf)))) .leaf))
    (.cut .d 2 .leaf (.cut .b 3 (.cut .t 1022 (.cut .t 681 (.cut .t 583 (.cut .c 3 .leaf (.cut .t 544 (.cut .d 3
    (.cut .t 526 (.cut .t 518 .leaf (.cut .c 4 (.cut .t 522 (.cut .t 520 (.cut .t 519 (.skipT 3) (.skipT 2)) .leaf)
    .leaf) .leaf)) (.cut .t 535 (.cut .c 4 .leaf (.cut .t 530 (.cut .t 528 (.cut .t 527 (.skipT 17) (.skipT 2))
    (.cut .t 529 (.skipT 23) (.skipT 2))) .leaf)) .leaf)) .leaf) (.cut .d 3 .leaf (.cut .t 563 .leaf (.cut .t 573
    .leaf (.cut .c 4 (.cut .t 578 .leaf (.cut .t 580 (.cut .d 4 (.cut .t 579 (.skipT 3) (.skipT 2)) .leaf) (.cut .d
    4 (.cut .t 581 (.skipT 7) .leaf) .leaf))) .leaf)))))) (.cut .c 3 .leaf (.cut .t 628 (.cut .d 3 .leaf (.cut .t
    605 (.cut .t 594 (.cut .c 4 (.cut .t 588 (.cut .t 585 (.cut .d 4 .leaf (.cut .t 584 (.skipT 2) (.skipT 3)))
    .leaf) .leaf) (.cut .t 588 .leaf (.cut .t 591 .leaf (.cut .d 4 (.cut .t 592 (.skipT 2) (.cut .t 593 (.cut .c 5
    (.cut .e 2 .leaf .leaf) .leaf) (.skipT 2))) .leaf)))) (.cut .c 4 .leaf (.cut .t 599 (.cut .t 596 (.cut .d 4
    .leaf (.cut .t 595 (.skipT 5) (.skipT 2))) (.cut .d 4 .leaf (.cut .t 597 (.skipT 3) (.cut .t 598 (.skipT 2)
    .leaf)))) .leaf))) .leaf)) .leaf))) .leaf) .leaf) .leaf))) (.cut .t 510 (.cut .d 2 (.cut .b 3 (.cut .t 340 .leaf
    (.cut .a 6 (.cut .t 408 .leaf (.cut .t 453 .leaf (.cut .c 3 (.cut .t 480 (.cut .t 466 (.cut .t 459 .leaf (.cut
    .t 462 (.cut .t 460 (.skipT 2) (.cut .t 461 (.cut .e 2 .leaf .leaf) (.skipT 2))) .leaf)) .leaf) .leaf) .leaf)))
    .leaf)) .leaf) .leaf) (.cut .d 2 (.cut .b 3 (.cut .t 1022 (.cut .a 6 (.cut .t 681 (.cut .t 583 (.cut .c 3 .leaf
    (.cut .t 544 .leaf (.cut .t 563 .leaf (.cut .t 573 .leaf (.cut .c 4 (.cut .t 578 .leaf (.cut .t 580 .leaf (.cut
    .t 581 (.skipT 7) (.cut .t 582 (.skipT 2) (.skipT 11))))) .leaf))))) (.cut .c 3 .leaf (.cut .t 628 (.cut .t 605
    (.cut .t 594 (.cut .c 4 .leaf (.cut .t 588 .leaf (.cut .t 591 .leaf (.cut .t 592 (.skipT 2) (.cut .t 593 .leaf
    (.skipT 2)))))) (.cut .c 4 .leaf (.cut .t 599 (.cut .t 596 (.cut .t 595 (.skipT 5) (.skipT 2)) .leaf) .leaf)))
    .leaf) .leaf))) .leaf) .leaf) (.cut .a 6 .leaf (.cut .t 2046 (.cut .a 7 (.cut .c 3 (.cut .t 1364 (.cut .t 1169
    (.cut .t 1091 (.cut .t 1055 (.cut .t 1038 .leaf (.cut .t 1046 .leaf (.cut .t 1050 .leaf (.cut .t 1052 (.cut .t
    1051 .leaf (.skipT 2)) (.cut .t 1053 (.skipT 3) .leaf))))) .leaf) .leaf) .leaf) .leaf) (.cut .t 1364 .leaf (.cut
    .t 1637 .leaf (.cut .t 1819 .leaf (.cut .t 1926 .leaf (.cut .c 4 (.cut .t 1984 .leaf (.cut .t 2015 (.cut .t 1999
    .leaf (.cut .t 2007 .leaf (.cut .t 2011 (.cut .t 2009 .leaf (.cut .t 2010 (.skipT 2) .leaf)) (.cut .t 2013 (.cut
    .t 2012 (.skipT 2) (.skipT 3)) .leaf)))) .leaf)) .leaf)))))) (.cut .c 3 (.cut .t 1364 .leaf (.cut .t 1637 .leaf
    (.cut .a 8 (.cut .t 1819 .leaf (.cut .t 1926 (.cut .t 1871 (.cut .t 1845 (.cut .t 1832 .leaf (.cut .t 1838 .leaf
    (.cut .t 1841 (.cut .t 1839 (.skipT 3) (.cut .t 1840 (.skipT 2) (.skipT 7))) (.cut .t 1843 (.cut .t 1842 (.skipT
    2) (.skipT 19)) .leaf)))) .leaf) .leaf) .leaf)) .leaf))) .leaf)) (.cut .a 7 (.cut .c 3 .leaf (.cut .t 4094 (.cut
    .t 2729 (.cut .t 2339 (.cut .t 2183 (.cut .c 4 .leaf (.cut .t 2112 .leaf (.cut .t 2147 .leaf (.cut .t 2165 (.cut
    .t 2156 .leaf (.cut .c 5 (.cut .t 2160 .leaf (.cut .t 2162 .leaf (.cut .t 2163 (.skipT 3) (.cut .t 2164 (.skipT
    2) (.skipT 5))))) .leaf)) (.cut .t 2174 (.cut .c 5 .leaf .leaf) (.cut .c 5 .leaf (.cut .t 2178 (.cut .t 2176
    (.cut .t 2175 (.skipT 3) (.skipT 2)) (.cut .t 2177 (.skipT 7) (.skipT 2))) .leaf))))))) .leaf) .leaf) .leaf)
    .leaf)) (.cut .c 3 (.cut .t 4094 (.cut .t 2729 (.cut .a 8 .leaf (.cut .t 2339 .leaf (.cut .a 9 (.cut .t 2519
    (.cut .t 2426 .leaf (.cut .t 2472 (.cut .t 2449 .leaf (.cut .t 2460 (.cut .t 2454 (.cut .t 2451 .leaf (.cut .t
    2452 (.skipT 2) (.cut .t 2453 (.skipT 11) (.skipT 2)))) .leaf) .leaf)) .leaf)) .leaf) .leaf))) (.cut .a 8 .leaf
    (.cut .t 3275 (.cut .a 9 .leaf (.cut .t 2977 (.cut .t 2848 (.cut .a 10 (.cut .t 2787 (.cut .t 2758 .leaf (.cut
    .t 2772 (.cut .t 2765 (.cut .t 2761 (.cut .t 2759 (.skipT 31) (.cut .t 2760 (.skipT 2) (.skipT 11))) .leaf)
    .leaf) .leaf)) .leaf) .leaf) (.cut .a 10 .leaf (.cut .t 2911 (.cut .t 2879 (.cut .a 11 (.cut .t 2863 .leaf (.cut
    .t 2871 .leaf (.cut .t 2875 .leaf (.cut .t 2877 .leaf (.cut .t 2878 (.skipT 2) .leaf))))) .leaf) (.cut .a 11
    (.cut .t 2895 (.cut .t 2887 (.cut .t 2883 (.cut .t 2881 (.cut .t 2880 (.skipT 2) (.skipT 43)) .leaf) .leaf)
    .leaf) .leaf) .leaf)) (.cut .t 2944 (.cut .a 11 .leaf (.cut .t 2927 (.cut .a 12 (.cut .t 2919 .leaf (.cut .t
    2923 (.cut .t 2921 (.cut .t 2920 (.skipT 2) (.skipT 23)) (.cut .t 2922 (.skipT 2) (.skipT 37))) .leaf)) .leaf)
    (.cut .a 12 .leaf (.cut .t 2935 (.cut .t 2931 .leaf (.cut .a 13 (.cut .t 2933 .leaf (.cut .t 2934 (.skipT 2)
    (.skipT 5))) .leaf)) (.cut .t 2939 (.cut .a 13 (.cut .t 2937 (.cut .t 2936 (.skipT 2) (.skipT 3)) .leaf) .leaf)
    (.cut .a 13 .leaf (.cut .t 2941 (.cut .t 2940 (.skipT 2) (.skipT 17)) (.cut .t 2942 (.skipT 2) (.cut .t 2943
    (.skipT 3) (.skipT 2)))))))))) .leaf)))) .leaf)) .leaf))) .leaf) (.cut .t 4094 .leaf (.cut .t 8190 .leaf (.cut
    .a 8 (.cut .t 16382 (.cut .t 10921 .leaf (.cut .c 4 (.cut .t 13106 (.cut .t 11914 (.cut .t 11396 (.cut .t 11153
    (.cut .t 11036 .leaf (.cut .t 11094 (.cut .t 11065 (.cut .t 11050 (.cut .t 11043 (.cut .t 11039 .leaf (.cut .t
    11041 (.cut .t 11040 (.skipT 2) (.skipT 61)) (.cut .t 11042 (.skipT 2) (.skipT 3)))) .leaf) .leaf) .leaf)
    .leaf)) .leaf) .leaf) .leaf) .leaf) .leaf)) (.cut .t 32766 (.cut .c 4 .leaf (.cut .t 21844 (.cut .t 18723 (.cut
    .t 17475 .leaf (.cut .t 18078 (.cut .c 5 (.cut .t 17771 .leaf (.cut .t 17923 .leaf (.cut .t 18000 (.cut .t 17961
    (.cut .t 17942 (.cut .t 17932 (.cut .t 17927 .leaf (.cut .t 17929 .leaf (.cut .t 17930 (.skipT 2) (.cut .t 17931
    (.skipT 3) (.skipT 2))))) (.cut .t 17937 (.cut .t 17934 (.cut .t 17933 (.skipT 79) (.skipT 2)) .leaf) .leaf))
    .leaf) .leaf) .leaf))) .leaf) (.cut .c 5 .leaf .leaf))) (.cut .t 20164 (.cut .t 19417 (.cut .c 5 .leaf (.cut .t
    19064 (.cut .t 18892 (.cut .t 18807 .leaf (.cut .t 18849 (.cut .c 6 (.cut .t 18828 .leaf (.cut .t 18838 (.cut .t
    18833 .leaf (.cut .t 18835 .leaf (.cut .t 18836 (.skipT 2) (.cut .t 18837 (.skipT 3) (.skipT 2))))) .leaf))
    .leaf) (.cut .c 6 .leaf .leaf))) (.cut .t 18978 (.cut .t 18935 (.cut .c 6 .leaf (.cut .t 18913 (.cut .t 18902
    .leaf (.cut .t 18907 .leaf (.cut .t 18910 (.cut .c 7 (.cut .t 18908 (.skipT 2) (.cut .t 18909 (.skipT 3) (.skipT
    2))) .leaf) (.cut .c 7 (.cut .t 18911 (.cut .e 2 .leaf .leaf) .leaf) .leaf)))) (.cut .t 18924 (.cut .t 18918
    (.cut .c 7 .leaf (.cut .t 18915 .leaf (.cut .t 18916 (.skipT 2) (.cut .t 18917 (.cut .e 2 .leaf .leaf) (.skipT
    2))))) .leaf) .leaf))) .leaf) .leaf)) .leaf)) .leaf) .leaf)) .leaf)) .leaf)) .leaf)))))))) .leaf) .leaf)))))
    (.skipS 2)))))))) (.cut .t 62 (.cut .b 2 (.cut .s 22 (.cut .t 41 (.cut .a 4 .leaf (.cut .s 20 (.cut .t 35 (.cut
    .s 19 (.cut .c 2 (.cut .a 5 .leaf (.cut .t 32 (.cut .t 31 (.cut .d 2 (.cut .a 6 .leaf (.cut .e 2 .leaf .leaf))
    .leaf) (.skipT 2)) (.cut .t 33 (.skipT 3) (.cut .d 2 .leaf (.cut .t 34 (.skipT 2) (.skipT 5)))))) (.cut .a 5
    (.cut .t 32 (.cut .t 31 .leaf (.skipT 2)) (.cut .t 33 (.skipT 3) (.cut .d 2 .leaf (.cut .t 34 (.skipT 2) (.skipT
    5))))) (.cut .t 32 .leaf (.cut .t 33 (.skipT 3) (.cut .d 2 (.cut .t 34 (.skipT 2) (.skipT 5)) .leaf))))) (.skipS
    2)) (.cut .s 19 (.cut .c 2 .leaf (.cut .a 5 (.cut .t 38 (.cut .d 2 .leaf (.cut .t 36 (.skipT 2) .leaf)) .leaf)
    (.cut .t 38 (.cut .d 2 (.cut .t 36 (.skipT 2) (.cut .t 37 (.cut .a 6 (.cut .e 2 .leaf (.cut .c 3 .leaf .leaf))
    .leaf) (.skipT 2))) .leaf) (.cut .d 2 (.cut .t 39 (.skipT 3) .leaf) (.cut .t 39 (.skipT 3) (.cut .a 6 (.cut .t
    40 (.skipT 2) (.cut .e 2 .leaf (.cut .c 3 .leaf .leaf))) (.cut .t 40 (.skipT 2) .leaf))))))) (.skipS 2))) (.cut
    .t 35 (.cut .c 2 .leaf (.cut .s 21 (.skipS 3) (.skipS 2))) (.cut .c 2 .leaf (.cut .s 21 (.skipS 3) (.skipS
    2)))))) (.cut .a 4 .leaf (.cut .s 20 (.cut .t 50 (.cut .s 19 (.cut .c 2 .leaf (.cut .a 5 .leaf (.cut .t 45 (.cut
    .d 2 .leaf (.cut .t 43 (.cut .a 6 .leaf (.cut .t 42 (.skipT 2) (.cut .a 7 (.cut .e 2 .leaf (.cut .c 3 .leaf
    .leaf)) (.cut .e 2 (.cut .c 3 .leaf .leaf) .leaf)))) (.cut .a 6 .leaf (.cut .t 44 (.skipT 2) (.skipT 3)))))
    .leaf))) (.skipS 2)) .leaf) .leaf))) (.cut .t 41 (.cut .a 4 .leaf (.cut .s 25 (.cut .t 35 (.cut .s 23 (.cut .c 2
    .leaf (.cut .a 5 .leaf (.cut .t 32 (.cut .t 31 (.cut .d 2 .leaf (.cut .a 6 .leaf (.cut .e 2 .leaf (.cut .a 7
    (.cut .c 3 .leaf (.cut .d 3 .leaf (.cut .c 4 .leaf (.cut .e 3 .leaf .leaf)))) (.cut .c 3 (.cut .a 8 .leaf (.cut
    .d 3 (.cut .a 9 .leaf (.cut .e 3 (.cut .a 10 .leaf .leaf) .leaf)) .leaf)) .leaf))))) (.skipT 2)) .leaf))) .leaf)
    .leaf) .leaf)) .leaf)) (.cut .s 22 (.cut .t 41 (.cut .a 4 (.cut .s 20 (.cut .t 35 (.cut .s 19 (.cut .c 2 (.cut
    .t 32 .leaf (.cut .t 33 (.skipT 3) (.cut .b 3 (.cut .d 2 (.cut .t 34 (.skipT 2) (.skipT 5)) .leaf) .leaf)))
    .leaf) (.skipS 2)) (.cut .s 19 (.cut .c 2 (.cut .t 38 (.cut .b 3 (.cut .d 2 .leaf (.cut .t 36 (.skipT 2) (.cut
    .t 37 .leaf (.skipT 2)))) (.cut .d 2 (.cut .t 36 (.skipT 2) (.cut .t 37 .leaf (.skipT 2))) .leaf)) (.cut .b 3
    (.cut .d 2 .leaf (.cut .t 39 (.skipT 3) .leaf)) (.cut .d 2 (.cut .t 39 (.skipT 3) (.cut .t 40 (.skipT 2) .leaf))
    .leaf))) .leaf) (.skipS 2))) (.cut .t 35 (.cut .c 2 (.cut .s 21 (.skipS 3) (.skipS 2)) (.cut .s 21 (.skipS 3)
    (.skipS 2))) (.cut .c 2 (.cut .s 21 (.skipS 3) (.skipS 2)) (.cut .s 21 (.skipS 3) (.skipS 2))))) (.cut .s 20
    .leaf (.cut .t 35 .leaf (.cut .c 2 (.cut .s 21 (.skipS 3) (.skipS 2)) .leaf)))) (.cut .a 4 (.cut .s 20 (.cut .t
    50 (.cut .s 19 (.cut .c 2 (.cut .t 45 (.cut .b 3 .leaf (.cut .d 2 .leaf (.cut .t 43 (.cut .t 42 (.skipT 2)
    .leaf) (.cut .t 44 (.skipT 2) (.skipT 3))))) .leaf) (.cut .t 45 (.cut .b 3 (.cut .d 2 (.cut .t 43 (.cut .t 42
    (.skipT 2) .leaf) (.cut .t 44 (.skipT 2) (.skipT 3))) .leaf) .leaf) (.cut .b 3 (.cut .d 2 .leaf (.cut .t 47
    .leaf (.cut .t 48 (.skipT 2) (.cut .t 49 (.skipT 7) (.skipT 2))))) (.cut .d 2 (.cut .t 47 .leaf (.cut .t 48
    (.skipT 2) (.cut .t 49 (.skipT 7) (.skipT 2)))) .leaf)))) (.skipS 2)) (.cut .s 19 (.cut .c 2 .leaf (.cut .t 55
    (.cut .b 3 (.cut .d 2 .leaf (.cut .t 52 (.cut .t 51 (.skipT 3) (.skipT 2)) .leaf)) (.cut .d 2 (.cut .t 52 (.cut
    .t 51 (.skipT 3) (.skipT 2)) (.cut .t 53 (.cut .c 3 .leaf (.cut .b 4 .leaf (.cut .e 2 .leaf .leaf))) .leaf))
    .leaf)) (.cut .b 3 .leaf (.cut .d 2 .leaf (.cut .t 58 (.cut .t 56 (.skipT 2) (.cut .t 57 (.skipT 3) (.skipT 2)))
    (.cut .t 60 (.cut .t 59 (.cut .c 3 (.cut .b 4 (.cut .e 2 (.cut .d 3 .leaf .leaf) .leaf) .leaf) .leaf) (.skipT
    2)) (.cut .t 61 (.cut .c 3 (.cut .b 4 .leaf (.cut .e 2 .leaf (.cut .d 3 (.cut .b 5 (.cut .e 3 .leaf .leaf)
    .leaf) .leaf))) (.cut .b 4 (.cut .e 2 .leaf .leaf) .leaf)) (.skipT 2)))))))) (.skipS 2))) (.cut .t 50 (.cut .c 2
    .leaf (.cut .s 21 (.skipS 3) (.skipS 2))) .leaf)) (.cut .s 20 (.cut .t 50 (.cut .s 19 .leaf (.skipS 2)) (.cut .s
    19 (.cut .c 2 (.cut .a 5 (.cut .t 55 .leaf (.cut .b 3 (.cut .d 2 (.cut .t 58 (.cut .t 56 (.skipT 2) (.cut .t 57
    (.skipT 3) (.skipT 2))) .leaf) .leaf) .leaf)) .leaf) .leaf) (.skipS 2))) (.cut .t 50 (.cut .c 2 (.cut .s 21
    (.skipS 3) (.skipS 2)) (.cut .s 21 (.skipS 3) (.skipS 2))) (.cut .c 2 (.cut .s 21 (.skipS 3) (.skipS 2)) (.cut
    .s 21 (.skipS 3) (.skipS 2))))))) (.cut .t 41 (.cut .a 4 (.cut .s 25 (.cut .t 35 (.cut .s 23 (.cut .c 2 (.cut .t
    32 (.cut .b 3 .leaf (.cut .t 31 (.cut .d 2 .leaf (.cut .e 2 .leaf .leaf)) (.skipT 2))) .leaf) (.cut .t 32 (.cut
    .b 3 (.cut .t 31 .leaf (.skipT 2)) .leaf) (.cut .t 33 (.skipT 3) (.cut .b 3 (.cut .t 34 (.skipT 2) (.skipT 5))
    (.cut .t 34 (.skipT 2) (.skipT 5)))))) (.cut .c 2 .leaf (.cut .t 32 (.cut .s 24 (.skipS 2) (.skipS 5)) (.cut .s
    24 (.skipS 2) (.skipS 5))))) (.cut .s 23 (.cut .c 2 .leaf (.cut .t 38 (.cut .b 3 .leaf (.cut .t 36 (.skipT 2)
    (.cut .t 37 (.cut .d 2 .leaf .leaf) (.skipT 2)))) (.cut .b 3 .leaf (.cut .t 39 (.skipT 3) .leaf)))) (.cut .c 2
    .leaf (.cut .s 24 (.skipS 2) (.skipS 5))))) (.cut .t 35 (.cut .c 2 .leaf (.cut .t 32 (.cut .s 26 (.skipS 2)
    (.cut .s 27 (.skipS 3) (.skipS 2))) (.cut .s 26 (.skipS 2) .leaf))) .leaf)) (.cut .s 25 (.cut .t 35 (.cut .s 23
    .leaf (.cut .c 2 (.cut .a 5 (.cut .t 32 (.cut .s 24 (.skipS 2) (.skipS 5)) (.cut .s 24 (.skipS 2) (.skipS 5)))
    .leaf) .leaf)) (.cut .s 23 (.cut .c 2 (.cut .a 5 (.cut .t 38 (.cut .b 3 (.cut .t 36 (.skipT 2) (.cut .t 37 .leaf
    (.skipT 2))) .leaf) (.cut .b 3 (.cut .t 39 (.skipT 3) (.cut .d 2 .leaf (.cut .t 40 (.skipT 2) (.cut .e 2 .leaf
    .leaf)))) .leaf)) .leaf) .leaf) (.cut .c 2 (.cut .a 5 (.cut .s 24 (.skipS 2) (.skipS 5)) (.cut .s 24 (.skipS 2)
    (.skipS 5))) (.cut .a 5 (.cut .s 24 (.skipS 2) (.skipS 5)) .leaf)))) (.cut .t 35 (.cut .c 2 (.cut .a 5 (.cut .t
    32 (.cut .s 26 (.skipS 2) (.cut .s 27 (.skipS 3) (.skipS 2))) (.cut .s 26 (.skipS 2) (.cut .s 27 (.skipS 3)
    (.skipS 2)))) (.cut .t 32 (.cut .s 26 (.skipS 2) (.cut .s 27 (.skipS 3) (.skipS 2))) (.cut .s 26 (.skipS 2)
    (.cut .s 27 (.skipS 3) (.skipS 2))))) (.cut .a 5 (.cut .t 32 .leaf (.cut .s 26 (.skipS 2) (.cut .s 27 (.skipS 3)
    (.skipS 2)))) .leaf)) (.cut .c 2 (.cut .a 5 (.cut .s 26 (.skipS 2) (.cut .t 38 (.cut .s 27 (.skipS 3) (.skipS
    2)) .leaf)) (.cut .s 26 (.skipS 2) (.cut .t 38 (.cut .s 27 (.skipS 3) (.skipS 2)) (.cut .s 27 (.skipS 3) (.skipS
    2))))) (.cut .a 5 (.cut .s 26 (.skipS 2) (.cut .t 38 (.cut .s 27 (.skipS 3) (.skipS 2)) (.cut .s 27 (.skipS 3)
    (.skipS 2)))) (.cut .s 26 (.skipS 2) (.cut .t 38 .leaf (.cut .s 27 (.skipS 3) (.skipS 2))))))))) (.cut .a 4
    .leaf (.cut .s 25 (.cut .t 50 (.cut .s 23 (.cut .c 2 (.cut .a 5 (.cut .t 45 (.cut .b 3 .leaf (.cut .t 43 (.cut
    .d 2 (.cut .t 42 (.skipT 2) (.cut .e 2 (.cut .b 4 .leaf .leaf) .leaf)) .leaf) (.cut .d 2 (.cut .t 44 (.skipT 2)
    (.skipT 3)) .leaf))) (.cut .b 3 .leaf (.cut .t 47 (.cut .d 2 .leaf (.cut .t 46 (.skipT 2) (.cut .b 4 (.cut .e 2
    .leaf .leaf) .leaf))) (.cut .d 2 .leaf (.cut .t 48 (.skipT 2) .leaf))))) (.cut .t 45 (.cut .b 3 (.cut .t 43
    (.cut .d 2 (.cut .a 6 (.cut .t 42 (.skipT 2) .leaf) .leaf) .leaf) (.cut .d 2 (.cut .a 6 (.cut .t 44 (.skipT 2)
    (.skipT 3)) .leaf) .leaf)) .leaf) (.cut .b 3 (.cut .t 47 (.cut .d 2 (.cut .a 6 .leaf (.cut .t 46 (.skipT 2)
    (.cut .a 7 (.cut .e 2 .leaf .leaf) .leaf))) (.cut .a 6 (.cut .t 46 (.skipT 2) .leaf) .leaf)) (.cut .d 2 (.cut .a
    6 .leaf (.cut .t 48 (.skipT 2) .leaf)) (.cut .a 6 (.cut .t 48 (.skipT 2) (.cut .t 49 (.skipT 7) (.skipT 2)))
    .leaf))) (.cut .t 47 .leaf (.cut .d 2 (.cut .a 6 (.cut .t 48 (.skipT 2) (.cut .t 49 (.skipT 7) (.skipT 2)))
    .leaf) .leaf))))) (.cut .a 5 (.cut .t 45 .leaf (.cut .b 3 (.cut .t 47 .leaf (.cut .d 2 (.cut .t 48 (.skipT 2)
    (.cut .t 49 (.skipT 7) (.skipT 2))) .leaf)) .leaf)) .leaf)) (.cut .c 2 (.cut .a 5 (.cut .s 24 (.skipS 2) (.skipS
    5)) (.cut .s 24 (.skipS 2) (.skipS 5))) (.cut .a 5 (.cut .s 24 (.skipS 2) (.skipS 5)) (.cut .s 24 (.skipS 2)
    (.skipS 5))))) (.cut .s 23 (.cut .c 2 (.cut .a 5 .leaf (.cut .t 55 (.cut .b 3 (.cut .t 52 (.cut .d 2 .leaf (.cut
    .a 6 .leaf (.cut .t 51 (.skipT 3) (.skipT 2)))) (.cut .d 2 .leaf (.cut .a 6 .leaf (.cut .t 53 (.cut .a 7 .leaf
    (.cut .e 2 .leaf .leaf)) .leaf)))) (.cut .t 52 (.cut .d 2 (.cut .a 6 (.cut .t 51 (.skipT 3) (.skipT 2)) .leaf)
    .leaf) (.cut .d 2 (.cut .a 6 .leaf (.cut .t 53 .leaf (.cut .t 54 (.skipT 2) (.skipT 5)))) (.cut .a 6 (.cut .t 53
    .leaf (.cut .t 54 (.skipT 2) (.skipT 5))) .leaf)))) (.cut .b 3 .leaf (.cut .t 58 (.cut .d 2 (.cut .a 6 .leaf
    (.cut .t 56 (.skipT 2) (.cut .t 57 (.skipT 3) (.skipT 2)))) (.cut .a 6 (.cut .t 56 (.skipT 2) (.cut .t 57
    (.skipT 3) (.skipT 2))) .leaf)) (.cut .d 2 .leaf (.cut .a 6 .leaf (.cut .t 60 (.cut .t 59 .leaf (.skipT 2))
    (.cut .t 61 (.cut .a 7 (.cut .b 4 (.cut .e 2 .leaf (.cut .d 3 .leaf .leaf)) .leaf) .leaf) (.skipT 2)))))))))
    (.cut .a 5 (.cut .t 55 (.cut .b 3 (.cut .t 52 (.cut .d 2 .leaf .leaf) (.cut .d 2 .leaf (.cut .t 53 .leaf (.cut
    .t 54 (.skipT 2) (.skipT 5))))) .leaf) (.cut .b 3 (.cut .t 58 (.cut .d 2 .leaf (.cut .t 56 (.skipT 2) .leaf))
    .leaf) (.cut .t 58 (.cut .d 2 (.cut .t 56 (.skipT 2) (.cut .t 57 (.skipT 3) (.skipT 2))) .leaf) (.cut .d 2 (.cut
    .t 60 (.cut .t 59 (.cut .c 3 (.cut .b 4 .leaf (.cut .e 2 .leaf .leaf)) (.cut .b 4 (.cut .e 2 .leaf .leaf)
    .leaf)) (.skipT 2)) (.cut .t 61 (.cut .c 3 .leaf (.cut .b 4 .leaf (.cut .e 2 .leaf (.cut .b 5 .leaf (.cut .c 4
    (.cut .b 6 .leaf (.cut .e 3 .leaf .leaf)) .leaf))))) (.skipT 2))) .leaf)))) (.cut .t 55 .leaf (.cut .b 3 (.cut
    .t 58 .leaf (.cut .d 2 (.cut .a 6 (.cut .t 60 (.cut .t 59 .leaf (.skipT 2)) (.cut .t 61 (.cut .c 3 .leaf .leaf)
    (.skipT 2))) .leaf) .leaf)) .leaf)))) (.cut .c 2 (.cut .a 5 .leaf (.cut .s 24 (.skipS 2) (.skipS 5))) (.cut .a 5
    (.cut .s 24 (.skipS 2) (.skipS 5)) (.cut .s 24 (.skipS 2) (.skipS 5)))))) (.cut .t 50 (.cut .c 2 (.cut .a 5
    .leaf (.cut .s 26 (.skipS 2) (.cut .t 45 (.cut .s 27 (.skipS 3) (.skipS 2)) .leaf))) (.cut .a 5 (.cut .s 26
    (.skipS 2) (.cut .t 45 (.cut .s 27 (.skipS 3) (.skipS 2)) (.cut .s 27 (.skipS 3) (.skipS 2)))) (.cut .s 26
    (.skipS 2) (.cut .t 45 (.cut .s 27 (.skipS 3) (.skipS 2)) (.cut .s 27 (.skipS 3) (.skipS 2)))))) (.cut .c 2
    .leaf (.cut .a 5 (.cut .s 26 (.skipS 2) .leaf) (.cut .s 26 (.skipS 2) (.cut .t 55 (.cut .s 27 (.skipS 3) (.skipS
    2)) (.cut .s 27 (.skipS 3) (.skipS 2)))))))))))) (.cut .b 2 .leaf (.cut .s 22 (.cut .a 4 (.cut .t 126 (.cut .s
    20 (.cut .t 84 (.cut .s 19 (.cut .c 2 .leaf (.cut .t 72 (.cut .b 3 .leaf (.cut .d 2 .leaf (.cut .t 67 (.cut .t
    64 (.cut .t 63 (.skipT 3) (.skipT 2)) .leaf) .leaf))) .leaf)) (.skipS 2)) .leaf) .leaf) .leaf) (.cut .t 126
    (.cut .s 20 (.cut .t 84 (.cut .s 19 (.cut .c 2 (.cut .a 5 (.cut .t 72 (.cut .b 3 (.cut .d 2 .leaf (.cut .t 67
    (.cut .t 64 .leaf (.cut .t 65 (.skipT 5) (.cut .t 66 (.skipT 2) .leaf))) (.cut .t 69 (.cut .t 68 (.skipT 2)
    (.skipT 3)) .leaf))) (.cut .d 2 (.cut .t 67 (.cut .t 64 .leaf (.cut .t 65 (.skipT 5) (.cut .t 66 (.skipT 2)
    .leaf))) (.cut .t 69 (.cut .t 68 (.skipT 2) (.skipT 3)) (.cut .t 70 (.skipT 2) (.cut .t 71 (.cut .b 4 .leaf
    (.cut .e 2 .leaf (.cut .b 5 .leaf .leaf))) (.skipT 2))))) .leaf)) (.cut .b 3 .leaf (.cut .d 2 .leaf (.cut .t 78
    .leaf (.cut .t 81 .leaf (.cut .t 82 (.skipT 2) (.cut .b 4 (.cut .t 83 .leaf (.skipT 2)) .leaf))))))) (.cut .t 72
    (.cut .b 3 (.cut .d 2 (.cut .t 67 .leaf (.cut .a 6 (.cut .t 69 .leaf (.cut .t 70 (.skipT 2) (.cut .t 71 .leaf
    (.skipT 2)))) .leaf)) .leaf) .leaf) (.cut .b 3 (.cut .d 2 (.cut .t 78 (.cut .a 6 .leaf (.cut .t 75 .leaf (.cut
    .t 76 (.skipT 2) (.cut .a 7 (.cut .t 77 (.skipT 7) (.skipT 2)) .leaf)))) (.cut .a 6 .leaf (.cut .t 81 (.cut .t
    79 (.cut .a 7 (.cut .e 2 .leaf .leaf) .leaf) (.cut .a 7 .leaf (.cut .t 80 (.skipT 2) (.skipT 3)))) (.cut .a 7
    .leaf (.cut .t 82 (.skipT 2) (.cut .t 83 (.cut .a 8 .leaf (.cut .e 2 .leaf .leaf)) (.skipT 2))))))) .leaf)
    .leaf))) .leaf) (.skipS 2)) (.cut .s 19 (.cut .c 2 (.cut .a 5 (.cut .t 101 (.cut .b 3 .leaf (.cut .d 2 .leaf
    (.cut .t 92 (.cut .t 88 (.cut .t 86 (.cut .b 4 (.cut .t 85 (.skipT 5) (.skipT 2)) (.cut .t 85 (.skipT 5) (.skipT
    2))) (.cut .b 4 .leaf (.cut .t 87 (.skipT 3) (.skipT 2)))) (.cut .t 90 (.cut .b 4 .leaf (.cut .t 89 (.cut .d 3
    .leaf (.cut .e 2 .leaf (.cut .b 5 .leaf .leaf))) (.skipT 2))) .leaf)) .leaf))) .leaf) (.cut .t 101 (.cut .b 3
    (.cut .d 2 .leaf (.cut .t 92 (.cut .a 6 (.cut .t 88 .leaf (.cut .t 90 (.cut .t 89 .leaf (.skipT 2)) (.cut .t 91
    (.skipT 7) (.skipT 2)))) .leaf) (.cut .a 6 .leaf (.cut .t 96 .leaf (.cut .a 7 (.cut .t 98 .leaf (.cut .t 99
    (.skipT 3) (.cut .t 100 (.skipT 2) (.cut .d 3 (.cut .e 2 .leaf .leaf) .leaf)))) .leaf))))) (.cut .d 2 (.cut .t
    92 (.cut .a 6 (.cut .t 88 .leaf (.cut .t 90 (.cut .b 4 (.cut .t 89 .leaf (.skipT 2)) .leaf) (.cut .b 4 (.cut .t
    91 (.skipT 7) (.skipT 2)) .leaf))) .leaf) (.cut .a 6 (.cut .t 96 (.cut .t 94 (.cut .b 4 .leaf (.cut .t 93
    (.skipT 3) (.skipT 2))) (.cut .b 4 .leaf (.cut .t 95 (.skipT 5) (.skipT 2)))) .leaf) (.cut .t 96 .leaf (.cut .a
    7 (.cut .t 98 .leaf (.cut .b 4 (.cut .t 99 (.skipT 3) (.cut .t 100 (.skipT 2) .leaf)) .leaf)) .leaf)))) .leaf))
    (.cut .b 3 (.cut .d 2 .leaf (.cut .t 112 (.cut .a 6 .leaf (.cut .t 106 (.cut .a 7 (.cut .t 103 (.cut .t 102
    (.skipT 2) (.cut .d 3 .leaf (.cut .e 2 .leaf .leaf))) .leaf) (.cut .t 103 .leaf (.cut .t 104 (.skipT 2) (.cut .t
    105 (.skipT 3) (.skipT 2))))) (.cut .a 7 .leaf (.cut .t 109 (.cut .t 107 (.cut .a 8 (.cut .d 3 .leaf (.cut .e 2
    .leaf .leaf)) (.cut .d 3 (.cut .e 2 (.cut .a 9 .leaf .leaf) .leaf) .leaf)) (.cut .t 108 (.skipT 2) (.cut .a 8
    .leaf (.cut .d 3 .leaf (.cut .e 2 (.cut .a 9 .leaf (.cut .a 10 (.cut .d 4 .leaf .leaf) .leaf)) .leaf))))) (.cut
    .t 110 (.skipT 2) .leaf))))) .leaf)) (.cut .d 2 (.cut .t 112 (.cut .a 6 .leaf (.cut .t 106 (.cut .a 7 (.cut .t
    103 (.cut .b 4 (.cut .t 102 (.skipT 2) .leaf) .leaf) (.cut .b 4 .leaf (.cut .t 104 (.skipT 2) (.cut .t 105
    (.skipT 3) (.skipT 2))))) (.cut .t 103 .leaf (.cut .b 4 (.cut .t 104 (.skipT 2) (.cut .t 105 (.skipT 3) (.skipT
    2))) .leaf))) (.cut .a 7 (.cut .t 109 (.cut .b 4 .leaf (.cut .t 107 (.cut .e 2 (.cut .b 5 .leaf (.cut .b 6 .leaf
    .leaf)) .leaf) (.cut .t 108 (.skipT 2) .leaf))) .leaf) (.cut .t 109 (.cut .b 4 (.cut .t 107 (.cut .a 8 (.cut .e
    2 .leaf .leaf) .leaf) (.cut .t 108 (.skipT 2) (.cut .a 8 .leaf (.cut .e 2 .leaf (.cut .a 9 .leaf .leaf)))))
    .leaf) (.cut .b 4 .leaf (.cut .t 110 (.skipT 2) (.cut .t 111 (.skipT 3) (.skipT 2)))))))) (.cut .a 6 .leaf (.cut
    .t 119 (.cut .a 7 .leaf (.cut .t 115 (.cut .b 4 .leaf (.cut .t 113 (.cut .a 8 .leaf (.cut .e 2 (.cut .b 5 (.cut
    .a 9 .leaf .leaf) .leaf) .leaf)) (.cut .t 114 (.skipT 2) (.skipT 5)))) .leaf)) .leaf))) (.cut .t 112 .leaf (.cut
    .a 6 (.cut .t 119 .leaf (.cut .t 122 (.cut .b 4 (.cut .t 120 (.skipT 2) (.cut .t 121 (.skipT 11) (.skipT 2)))
    .leaf) (.cut .b 4 (.cut .t 124 (.cut .t 123 (.skipT 3) (.skipT 2)) .leaf) .leaf))) .leaf)))))) (.cut .a 5 (.cut
    .t 101 (.cut .b 3 (.cut .d 2 (.cut .t 92 (.cut .t 88 (.cut .t 86 (.cut .c 3 (.cut .t 85 (.skipT 5) (.skipT 2))
    .leaf) (.cut .c 3 .leaf (.cut .t 87 (.skipT 3) (.skipT 2)))) (.cut .t 90 (.cut .c 3 .leaf (.cut .t 89 (.cut .e 2
    (.cut .c 4 .leaf .leaf) .leaf) (.skipT 2))) .leaf)) .leaf) .leaf) .leaf) (.cut .b 3 (.cut .d 2 .leaf (.cut .t
    112 (.cut .t 106 .leaf (.cut .t 109 .leaf (.cut .c 3 (.cut .t 110 (.skipT 2) (.cut .t 111 (.skipT 3) (.skipT
    2))) .leaf))) (.cut .t 119 (.cut .t 115 (.cut .c 3 (.cut .t 113 (.cut .d 3 (.cut .e 2 .leaf .leaf) .leaf) (.cut
    .t 114 (.skipT 2) (.skipT 5))) .leaf) (.cut .c 3 .leaf (.cut .t 117 .leaf (.cut .t 118 (.skipT 2) (.skipT 7)))))
    (.cut .t 122 (.cut .c 3 .leaf (.cut .t 120 (.skipT 2) (.cut .t 121 (.skipT 11) (.skipT 2)))) .leaf)))) (.cut .d
    2 (.cut .t 112 .leaf (.cut .t 119 (.cut .t 115 (.cut .c 3 (.cut .b 4 (.cut .t 113 .leaf (.cut .t 114 (.skipT 2)
    (.skipT 5))) .leaf) .leaf) (.cut .c 3 (.cut .b 4 .leaf (.cut .t 117 .leaf (.cut .t 118 (.skipT 2) (.skipT 7))))
    (.cut .b 4 (.cut .t 117 .leaf (.cut .t 118 (.skipT 2) (.skipT 7))) .leaf))) (.cut .t 122 (.cut .c 3 (.cut .b 4
    .leaf (.cut .t 120 (.skipT 2) .leaf)) (.cut .b 4 (.cut .t 120 (.skipT 2) (.cut .t 121 (.skipT 11) (.skipT 2)))
    .leaf)) (.cut .c 3 .leaf (.cut .b 4 .leaf (.cut .t 124 .leaf (.cut .t 125 (.skipT 5) (.skipT 2)))))))) .leaf)))
    (.cut .t 101 .leaf (.cut .b 3 (.cut .d 2 (.cut .t 112 .leaf (.cut .a 6 (.cut .t 119 .leaf (.cut .t 122 .leaf
    (.cut .c 3 (.cut .t 124 (.cut .t 123 (.skipT 3) (.skipT 2)) (.cut .t 125 (.skipT 5) (.skipT 2))) .leaf)))
    .leaf)) .leaf) .leaf)))) (.skipS 2))) (.cut .t 84 (.cut .c 2 (.cut .s 21 (.skipS 3) (.skipS 2)) (.cut .s 21
    (.skipS 3) (.skipS 2))) (.cut .c 2 (.cut .s 21 (.skipS 3) (.skipS 2)) (.cut .s 21 (.skipS 3) (.skipS 2)))))
    (.cut .s 20 (.cut .t 254 (.cut .s 19 (.cut .c 2 (.cut .a 5 .leaf (.cut .t 169 (.cut .b 3 .leaf (.cut .d 2 .leaf
    (.cut .t 145 (.cut .a 6 (.cut .t 135 (.cut .t 130 (.cut .b 4 .leaf (.cut .t 128 (.cut .t 127 .leaf (.skipT 2))
    (.cut .t 129 (.skipT 3) (.skipT 2)))) (.cut .b 4 .leaf (.cut .t 132 (.cut .t 131 (.cut .d 3 .leaf (.cut .b 5
    .leaf (.cut .e 2 .leaf .leaf))) (.skipT 2)) .leaf))) .leaf) (.cut .t 135 .leaf (.cut .a 7 (.cut .t 140 .leaf
    (.cut .b 4 (.cut .t 142 (.cut .d 3 (.cut .t 141 (.skipT 3) (.skipT 2)) .leaf) (.cut .t 143 (.skipT 11) (.cut .d
    3 .leaf (.cut .t 144 (.skipT 2) (.skipT 5))))) .leaf)) .leaf))) (.cut .a 6 .leaf (.cut .t 156 (.cut .a 7 (.cut
    .t 150 (.cut .b 4 (.cut .t 147 (.cut .d 3 .leaf (.cut .t 146 (.skipT 2) (.skipT 3))) .leaf) (.cut .t 147 .leaf
    (.cut .t 148 (.skipT 2) (.cut .d 3 (.cut .t 149 .leaf (.skipT 2)) .leaf)))) (.cut .b 4 .leaf (.cut .t 153 (.cut
    .t 151 (.cut .d 3 (.cut .b 5 (.cut .e 2 .leaf .leaf) .leaf) .leaf) (.cut .d 3 (.cut .t 152 (.skipT 2) (.skipT
    3)) .leaf)) (.cut .t 154 (.skipT 2) (.cut .d 3 .leaf (.cut .t 155 (.skipT 5) (.skipT 2))))))) (.cut .t 150 (.cut
    .b 4 (.cut .t 147 .leaf (.cut .a 8 (.cut .t 148 (.skipT 2) (.cut .d 3 (.cut .t 149 .leaf (.skipT 2)) .leaf))
    .leaf)) .leaf) (.cut .b 4 (.cut .t 153 (.cut .a 8 (.cut .t 151 (.cut .d 3 (.cut .e 2 .leaf .leaf) .leaf) (.cut
    .d 3 .leaf .leaf)) (.cut .t 151 .leaf (.cut .d 3 (.cut .t 152 (.skipT 2) (.skipT 3)) .leaf))) (.cut .a 8 (.cut
    .t 154 (.skipT 2) (.cut .d 3 .leaf (.cut .t 155 (.skipT 5) (.skipT 2)))) (.cut .t 154 (.skipT 2) (.cut .d 3
    (.cut .t 155 (.skipT 5) (.skipT 2)) .leaf)))) .leaf))) (.cut .a 7 (.cut .t 162 (.cut .b 4 .leaf (.cut .t 159
    (.cut .t 157 (.cut .d 3 .leaf (.cut .b 5 .leaf (.cut .e 2 .leaf (.cut .b 6 .leaf (.cut .d 4 .leaf .leaf)))))
    .leaf) .leaf)) .leaf) (.cut .t 162 (.cut .b 4 (.cut .t 159 (.cut .a 8 .leaf (.cut .t 157 (.cut .d 3 .leaf .leaf)
    (.cut .d 3 .leaf (.cut .t 158 (.skipT 2) (.skipT 3))))) (.cut .a 8 .leaf (.cut .d 3 .leaf (.cut .t 160 (.skipT
    2) .leaf)))) (.cut .t 159 .leaf (.cut .a 8 (.cut .d 3 (.cut .t 160 (.skipT 2) (.cut .t 161 (.skipT 7) (.skipT
    2))) .leaf) .leaf))) (.cut .b 4 .leaf (.cut .t 165 (.cut .a 8 (.cut .d 3 (.cut .t 163 (.cut .b 5 .leaf (.cut .e
    2 .leaf .leaf)) .leaf) (.cut .t 163 .leaf (.cut .t 164 (.skipT 2) (.skipT 3)))) (.cut .d 3 (.cut .t 163 .leaf
    (.cut .t 164 (.skipT 2) (.skipT 3))) .leaf)) (.cut .a 8 (.cut .t 167 (.cut .d 3 .leaf (.cut .t 166 (.skipT 2)
    (.cut .b 5 .leaf (.cut .e 2 .leaf .leaf)))) .leaf) (.cut .t 167 (.cut .d 3 (.cut .t 166 (.skipT 2) (.cut .b 5
    (.cut .a 9 .leaf (.cut .e 2 .leaf (.cut .a 10 .leaf .leaf))) (.cut .a 9 (.cut .e 2 .leaf (.cut .b 6 .leaf
    .leaf)) .leaf))) .leaf) (.cut .d 3 (.cut .t 168 (.skipT 2) (.skipT 13)) (.cut .t 168 (.skipT 2) (.skipT
    13)))))))))))))) (.cut .b 3 .leaf (.cut .d 2 .leaf (.cut .t 203 (.cut .a 6 .leaf (.cut .t 185 (.cut .a 7 .leaf
    (.cut .t 177 (.cut .b 4 .leaf (.cut .t 173 (.cut .a 8 .leaf (.cut .t 171 (.cut .d 3 .leaf (.cut .t 170 (.skipT
    2) (.skipT 3))) (.cut .d 3 .leaf (.cut .t 172 (.skipT 2) (.cut .b 5 .leaf (.cut .a 9 .leaf (.cut .e 2 .leaf
    (.cut .a 10 .leaf (.cut .b 6 (.cut .d 4 (.cut .a 11 .leaf .leaf) .leaf) .leaf))))))))) .leaf)) .leaf)) .leaf))
    .leaf))))) (.cut .a 5 (.cut .t 169 (.cut .b 3 .leaf (.cut .d 2 (.cut .t 145 (.cut .t 135 (.cut .t 130 (.cut .c 3
    .leaf (.cut .b 4 .leaf (.cut .t 128 (.cut .t 127 (.cut .b 5 (.cut .e 2 .leaf (.cut .c 4 .leaf .leaf)) (.cut .e 2
    (.cut .c 4 .leaf .leaf) .leaf)) (.skipT 2)) .leaf))) .leaf) .leaf) .leaf) (.cut .t 145 .leaf (.cut .t 156 .leaf
    (.cut .t 162 .leaf (.cut .c 3 (.cut .b 4 (.cut .t 165 (.cut .d 3 (.cut .t 163 .leaf (.cut .t 164 (.skipT 2)
    (.skipT 3))) .leaf) (.cut .t 167 (.cut .d 3 (.cut .t 166 (.skipT 2) .leaf) .leaf) (.cut .d 3 .leaf (.cut .t 168
    (.skipT 2) (.skipT 13))))) .leaf) .leaf)))))) (.cut .b 3 .leaf (.cut .d 2 .leaf (.cut .t 203 (.cut .t 185 (.cut
    .t 177 (.cut .c 3 (.cut .b 4 (.cut .t 173 (.cut .t 171 (.cut .d 3 .leaf (.cut .t 170 (.skipT 2) (.skipT 3)))
    .leaf) .leaf) (.cut .t 173 .leaf (.cut .t 175 .leaf (.cut .d 3 (.cut .t 176 (.skipT 2) (.skipT 3)) .leaf))))
    .leaf) (.cut .c 3 (.cut .b 4 .leaf (.cut .t 181 (.cut .t 179 (.cut .d 3 (.cut .t 178 (.skipT 2) (.cut .b 5 .leaf
    .leaf)) .leaf) (.cut .d 3 (.cut .t 180 (.skipT 2) .leaf) .leaf)) (.cut .d 3 .leaf (.cut .t 183 (.cut .t 182
    (.skipT 2) (.skipT 3)) (.cut .t 184 (.skipT 2) (.skipT 5)))))) (.cut .b 4 (.cut .t 181 (.cut .t 179 (.cut .d 3
    (.cut .t 178 (.skipT 2) .leaf) .leaf) (.cut .d 3 (.cut .t 180 (.skipT 2) (.cut .c 4 .leaf (.cut .e 2 .leaf
    .leaf))) .leaf)) (.cut .d 3 .leaf (.cut .t 183 (.cut .t 182 (.skipT 2) (.skipT 3)) (.cut .t 184 (.skipT 2)
    (.skipT 5))))) .leaf))) (.cut .t 194 (.cut .c 3 .leaf (.cut .b 4 (.cut .t 189 (.cut .d 3 .leaf (.cut .t 187
    (.cut .t 186 (.skipT 2) (.skipT 11)) .leaf)) .leaf) (.cut .t 189 .leaf (.cut .t 191 .leaf (.cut .d 3 (.cut .t
    192 (.skipT 2) (.cut .t 193 .leaf (.skipT 2))) .leaf))))) (.cut .c 3 .leaf (.cut .b 4 .leaf (.cut .t 198 (.cut
    .d 3 (.cut .t 196 (.cut .t 195 (.skipT 3) (.skipT 2)) (.cut .t 197 (.cut .b 5 .leaf (.cut .c 4 .leaf (.cut .e 2
    (.cut .b 6 .leaf .leaf) .leaf))) (.skipT 2))) (.cut .t 196 .leaf (.cut .t 197 .leaf (.skipT 2)))) (.cut .d 3
    .leaf (.cut .t 200 (.cut .t 199 (.cut .b 5 (.cut .c 4 (.cut .e 2 (.cut .d 4 .leaf .leaf) .leaf) .leaf) .leaf)
    (.skipT 2)) (.cut .t 201 (.skipT 3) (.cut .t 202 (.skipT 2) (.skipT 7)))))))))) (.cut .t 226 (.cut .t 214 (.cut
    .c 3 .leaf (.cut .b 4 .leaf (.cut .t 208 (.cut .d 3 .leaf (.cut .t 205 (.cut .t 204 (.skipT 2) (.skipT 5))
    .leaf)) .leaf))) .leaf) .leaf))))) (.cut .t 169 (.cut .b 3 (.cut .d 2 (.cut .t 145 (.cut .a 6 (.cut .t 135 (.cut
    .t 130 (.cut .c 3 .leaf .leaf) (.cut .c 3 .leaf (.cut .t 132 (.cut .t 131 .leaf (.skipT 2)) (.cut .t 133 (.skipT
    7) (.cut .t 134 (.skipT 2) (.skipT 3)))))) .leaf) .leaf) (.cut .a 6 .leaf (.cut .t 156 (.cut .a 7 (.cut .t 150
    (.cut .c 3 (.cut .t 147 (.cut .t 146 (.skipT 2) (.skipT 3)) (.cut .t 148 (.skipT 2) .leaf)) .leaf) (.cut .c 3
    .leaf .leaf)) (.cut .t 150 .leaf (.cut .c 3 (.cut .t 153 .leaf (.cut .a 8 (.cut .t 154 (.skipT 2) (.cut .t 155
    (.skipT 5) (.skipT 2))) .leaf)) .leaf))) (.cut .a 7 (.cut .t 162 (.cut .c 3 .leaf (.cut .t 159 (.cut .t 157
    .leaf (.cut .t 158 (.skipT 2) (.skipT 3))) .leaf)) .leaf) (.cut .t 162 (.cut .c 3 (.cut .t 159 (.cut .a 8 (.cut
    .t 157 (.cut .e 2 .leaf .leaf) .leaf) .leaf) (.cut .a 8 .leaf (.cut .t 160 (.skipT 2) (.cut .t 161 (.skipT 7)
    (.skipT 2))))) .leaf) (.cut .c 3 (.cut .t 165 (.cut .a 8 .leaf (.cut .t 163 (.cut .a 9 .leaf (.cut .e 2 .leaf
    (.cut .a 10 .leaf (.cut .a 11 .leaf (.cut .a 12 .leaf .leaf))))) .leaf)) .leaf) (.cut .t 165 .leaf (.cut .a 8
    (.cut .t 167 .leaf (.cut .t 168 (.skipT 2) (.skipT 13))) .leaf)))))))) .leaf) .leaf) (.cut .b 3 (.cut .d 2 (.cut
    .t 203 (.cut .a 6 .leaf (.cut .t 185 (.cut .a 7 .leaf (.cut .t 177 (.cut .c 3 .leaf (.cut .t 173 (.cut .a 8
    (.cut .t 171 (.cut .t 170 (.skipT 2) (.skipT 3)) .leaf) (.cut .t 171 .leaf (.cut .t 172 (.skipT 2) (.cut .a 9
    (.cut .c 4 (.cut .e 2 .leaf .leaf) .leaf) .leaf)))) (.cut .a 8 .leaf (.cut .t 175 (.cut .t 174 (.skipT 2)
    (.skipT 5)) (.cut .t 176 (.skipT 2) (.skipT 3)))))) .leaf)) .leaf)) .leaf) (.cut .t 203 (.cut .a 6 (.cut .t 185
    .leaf (.cut .t 194 (.cut .c 3 (.cut .t 189 .leaf (.cut .t 191 (.cut .d 3 (.cut .t 190 (.skipT 2) .leaf) .leaf)
    (.cut .d 3 (.cut .t 192 (.skipT 2) .leaf) .leaf))) .leaf) (.cut .c 3 (.cut .t 198 (.cut .d 3 .leaf (.cut .t 196
    (.cut .t 195 (.skipT 3) (.skipT 2)) (.cut .t 197 (.cut .e 2 .leaf .leaf) (.skipT 2)))) .leaf) .leaf))) .leaf)
    (.cut .a 6 (.cut .t 226 (.cut .t 214 (.cut .c 3 .leaf (.cut .t 208 .leaf (.cut .t 211 (.cut .d 3 (.cut .t 209
    (.skipT 11) (.cut .t 210 (.skipT 2) (.cut .c 4 .leaf (.cut .e 2 .leaf .leaf)))) .leaf) (.cut .d 3 .leaf
    .leaf)))) (.cut .c 3 .leaf (.cut .t 220 (.cut .d 3 .leaf (.cut .t 217 (.cut .t 215 (.skipT 5) (.cut .t 216
    (.skipT 2) (.skipT 7))) (.cut .t 218 (.skipT 2) .leaf))) .leaf))) .leaf) (.cut .t 226 .leaf (.cut .a 7 (.cut .t
    239 .leaf (.cut .c 3 (.cut .t 246 .leaf (.cut .d 3 (.cut .t 250 (.cut .t 248 .leaf (.cut .t 249 (.skipT 3)
    (.skipT 2))) .leaf) .leaf)) .leaf)) .leaf))))) (.cut .d 2 (.cut .t 203 (.cut .a 6 (.cut .t 185 .leaf (.cut .t
    194 (.cut .c 3 (.cut .b 4 (.cut .t 189 .leaf (.cut .t 191 .leaf (.cut .t 192 (.skipT 2) (.cut .t 193 .leaf
    (.skipT 2))))) .leaf) .leaf) (.cut .c 3 (.cut .b 4 (.cut .t 198 (.cut .t 196 (.cut .t 195 (.skipT 3) (.skipT 2))
    .leaf) .leaf) .leaf) .leaf))) .leaf) (.cut .a 6 (.cut .t 226 (.cut .t 214 (.cut .c 3 (.cut .b 4 .leaf (.cut .t
    208 .leaf (.cut .t 211 (.cut .t 209 (.skipT 11) (.cut .b 5 (.cut .t 210 (.skipT 2) .leaf) .leaf)) (.cut .t 212
    (.skipT 2) (.cut .b 5 .leaf (.cut .t 213 (.skipT 3) (.skipT 2))))))) (.cut .b 4 (.cut .t 208 .leaf (.cut .t 211
    .leaf (.cut .t 212 (.skipT 2) (.cut .t 213 (.skipT 3) (.skipT 2))))) .leaf)) (.cut .c 3 (.cut .b 4 .leaf (.cut
    .t 220 (.cut .t 217 (.cut .t 215 (.skipT 5) .leaf) .leaf) .leaf)) (.cut .b 4 (.cut .t 220 (.cut .t 217 (.cut .t
    215 (.skipT 5) (.cut .t 216 (.skipT 2) (.skipT 7))) .leaf) .leaf) .leaf))) (.cut .t 239 (.cut .c 3 .leaf (.cut
    .b 4 .leaf (.cut .t 232 .leaf (.cut .t 235 (.cut .t 233 .leaf (.cut .b 5 (.cut .t 234 (.skipT 2) (.skipT 5))
    .leaf)) (.cut .t 237 (.cut .b 5 (.cut .t 236 (.skipT 2) (.skipT 3)) (.cut .t 236 (.skipT 2) (.skipT 3))) (.cut
    .b 5 .leaf (.cut .t 238 (.skipT 2) (.cut .c 4 .leaf .leaf)))))))) (.cut .c 3 .leaf (.cut .b 4 .leaf (.cut .t 246
    (.cut .t 242 (.cut .t 240 (.skipT 2) .leaf) .leaf) .leaf))))) .leaf)) .leaf))))) (.skipS 2)) (.cut .s 19 (.cut
    .c 2 .leaf (.cut .a 5 .leaf (.cut .t 510 (.cut .b 3 (.cut .d 2 .leaf (.cut .t 340 (.cut .a 6 .leaf (.cut .t 291
    (.cut .a 7 (.cut .t 271 (.cut .c 3 (.cut .t 262 (.cut .d 3 .leaf (.cut .t 258 (.cut .t 256 .leaf (.cut .t 257
    .leaf (.skipT 2))) (.cut .t 260 (.cut .t 259 (.skipT 7) (.skipT 2)) .leaf))) .leaf) .leaf) (.cut .c 3 .leaf
    (.cut .t 281 (.cut .d 3 (.cut .t 276 .leaf (.cut .t 278 .leaf (.cut .t 279 (.skipT 3) (.cut .t 280 (.skipT 2)
    .leaf)))) .leaf) (.cut .d 3 (.cut .t 286 (.cut .t 283 (.cut .c 4 (.cut .t 282 (.skipT 2) .leaf) (.cut .t 282
    (.skipT 2) .leaf)) (.cut .t 284 (.skipT 2) (.cut .c 4 .leaf (.cut .t 285 (.skipT 3) (.skipT 2))))) .leaf)
    .leaf)))) (.cut .t 271 .leaf (.cut .c 3 (.cut .t 281 (.cut .a 8 (.cut .d 3 (.cut .t 276 .leaf (.cut .t 278 (.cut
    .t 277 .leaf (.skipT 2)) .leaf)) .leaf) .leaf) (.cut .a 8 (.cut .d 3 .leaf (.cut .t 286 .leaf (.cut .t 288 .leaf
    (.cut .t 289 (.skipT 17) (.cut .t 290 (.skipT 2) (.skipT 3)))))) (.cut .d 3 (.cut .t 286 .leaf (.cut .t 288
    (.cut .a 9 (.cut .t 287 (.skipT 7) (.skipT 2)) .leaf) (.cut .a 9 (.cut .t 289 (.skipT 17) .leaf) .leaf)))
    .leaf))) .leaf))) (.cut .a 7 (.cut .t 314 (.cut .c 3 .leaf (.cut .t 302 (.cut .d 3 .leaf (.cut .t 296 (.cut .t
    293 (.cut .c 4 (.cut .t 292 (.skipT 2) .leaf) .leaf) (.cut .t 294 (.skipT 2) (.cut .c 4 .leaf (.cut .t 295
    (.skipT 5) (.skipT 2))))) (.cut .t 299 (.cut .t 297 (.skipT 3) (.cut .c 4 .leaf (.cut .t 298 (.skipT 2) (.skipT
    13)))) .leaf))) .leaf)) .leaf) (.cut .t 314 (.cut .c 3 (.cut .t 302 (.cut .a 8 .leaf (.cut .d 3 (.cut .t 296
    (.cut .t 293 (.cut .a 9 .leaf (.cut .t 292 (.skipT 2) (.cut .a 10 (.cut .e 2 .leaf .leaf) .leaf))) (.cut .a 9
    .leaf (.cut .t 294 (.skipT 2) (.cut .t 295 (.skipT 5) (.skipT 2))))) .leaf) (.cut .t 296 .leaf (.cut .t 299
    .leaf (.cut .a 9 (.cut .t 300 (.skipT 2) (.cut .t 301 (.skipT 7) (.skipT 2))) .leaf))))) (.cut .a 8 .leaf (.cut
    .d 3 .leaf (.cut .t 308 (.cut .t 305 (.cut .a 9 .leaf (.cut .t 303 (.skipT 3) (.cut .t 304 (.skipT 2) (.skipT
    5)))) (.cut .a 9 .leaf (.cut .t 306 (.skipT 2) (.cut .t 307 (.cut .a 10 (.cut .e 2 .leaf (.cut .d 4 .leaf
    .leaf)) (.cut .e 2 (.cut .d 4 (.cut .a 11 .leaf .leaf) .leaf) .leaf)) (.skipT 2))))) (.cut .t 311 (.cut .a 9
    .leaf (.cut .t 309 (.skipT 3) .leaf)) .leaf))))) .leaf) (.cut .c 3 .leaf (.cut .t 327 (.cut .a 8 (.cut .d 3
    (.cut .t 320 (.cut .t 317 (.cut .t 315 (.skipT 3) (.cut .c 4 (.cut .t 316 (.skipT 2) .leaf) .leaf)) (.cut .t 318
    (.skipT 2) (.cut .c 4 .leaf .leaf))) (.cut .t 323 (.cut .t 321 (.skipT 3) (.cut .c 4 .leaf (.cut .t 322 (.skipT
    2) (.skipT 17)))) .leaf)) .leaf) .leaf) (.cut .a 8 (.cut .d 3 .leaf (.cut .t 333 (.cut .t 330 .leaf (.cut .c 4
    (.cut .t 331 .leaf (.cut .t 332 (.skipT 2) (.skipT 3))) .leaf)) (.cut .t 336 (.cut .c 4 (.cut .t 334 (.skipT 2)
    .leaf) (.cut .t 334 (.skipT 2) (.cut .t 335 (.skipT 5) (.skipT 2)))) (.cut .t 338 (.cut .c 4 .leaf (.cut .t 337
    (.cut .e 2 (.cut .d 4 (.cut .c 5 .leaf .leaf) .leaf) .leaf) (.skipT 2))) (.cut .c 4 .leaf (.cut .t 339 (.skipT
    3) (.skipT 2))))))) (.cut .d 3 (.cut .t 333 (.cut .a 9 (.cut .t 330 .leaf (.cut .c 4 (.cut .t 331 .leaf (.cut .t
    332 (.skipT 2) (.skipT 3))) .leaf)) .leaf) (.cut .t 336 (.cut .a 9 (.cut .c 4 .leaf (.cut .t 334 (.skipT 2)
    (.cut .t 335 (.skipT 5) (.skipT 2)))) (.cut .c 4 (.cut .t 334 (.skipT 2) (.cut .t 335 (.skipT 5) (.skipT 2)))
    .leaf)) (.cut .a 9 (.cut .t 338 (.cut .c 4 .leaf (.cut .t 337 (.cut .e 2 .leaf (.cut .c 5 .leaf .leaf)) (.skipT
    2))) .leaf) (.cut .t 338 (.cut .c 4 (.cut .t 337 (.cut .a 10 (.cut .e 2 .leaf .leaf) .leaf) (.skipT 2)) .leaf)
    (.cut .c 4 (.cut .t 339 (.skipT 3) (.skipT 2)) .leaf))))) .leaf)))))))) (.cut .a 6 .leaf (.cut .t 408 (.cut .a 7
    .leaf (.cut .t 371 (.cut .c 3 .leaf (.cut .t 355 (.cut .a 8 .leaf (.cut .d 3 (.cut .t 347 (.cut .a 9 .leaf (.cut
    .t 343 (.cut .c 4 .leaf (.cut .t 341 (.skipT 11) (.cut .t 342 (.skipT 2) (.skipT 7)))) (.cut .t 345 (.cut .c 4
    .leaf (.cut .t 344 (.skipT 2) (.skipT 3))) .leaf))) .leaf) (.cut .t 347 .leaf (.cut .t 351 (.cut .a 9 (.cut .t
    349 (.cut .c 4 (.cut .t 348 (.skipT 2) (.cut .e 2 (.cut .d 4 .leaf .leaf) .leaf)) .leaf) (.cut .c 4 (.cut .t 350
    (.skipT 2) (.skipT 3)) .leaf)) .leaf) (.cut .a 9 (.cut .t 353 (.cut .c 4 .leaf (.cut .t 352 (.skipT 2) .leaf))
    (.cut .c 4 .leaf (.cut .t 354 (.skipT 2) (.skipT 5)))) (.cut .t 353 .leaf (.cut .c 4 (.cut .t 354 (.skipT 2)
    (.skipT 5)) .leaf))))))) (.cut .a 8 .leaf (.cut .d 3 .leaf (.cut .t 363 (.cut .t 359 (.cut .a 9 .leaf (.cut .t
    357 (.cut .c 4 (.cut .t 356 (.skipT 2) (.skipT 3)) .leaf) (.cut .c 4 (.cut .t 358 (.skipT 2) (.cut .a 10 .leaf
    (.cut .d 4 .leaf (.cut .e 2 .leaf (.cut .a 11 .leaf (.cut .a 12 .leaf .leaf)))))) (.cut .t 358 (.skipT 2) (.cut
    .a 10 (.cut .d 4 (.cut .e 2 (.cut .c 5 .leaf .leaf) .leaf) .leaf) .leaf))))) (.cut .a 9 .leaf (.cut .t 361 (.cut
    .c 4 .leaf (.cut .t 360 (.skipT 2) (.skipT 19))) (.cut .c 4 .leaf (.cut .t 362 (.skipT 2) (.skipT 3)))))) (.cut
    .a 9 .leaf (.cut .t 367 (.cut .c 4 .leaf (.cut .t 365 (.cut .a 10 .leaf (.cut .t 364 (.skipT 2) (.skipT 5)))
    .leaf)) .leaf))))))) .leaf)) .leaf)))) (.cut .d 2 (.cut .t 340 (.cut .a 6 .leaf (.cut .t 291 (.cut .a 7 (.cut .t
    271 (.cut .c 3 (.cut .b 4 (.cut .t 262 (.cut .t 258 (.cut .t 256 (.cut .t 255 (.skipT 3) (.skipT 2)) .leaf)
    .leaf) .leaf) .leaf) .leaf) (.cut .c 3 (.cut .b 4 .leaf (.cut .t 281 .leaf (.cut .t 286 (.cut .t 283 .leaf (.cut
    .b 5 (.cut .t 284 (.skipT 2) (.cut .t 285 (.skipT 3) (.skipT 2))) .leaf)) (.cut .t 288 (.cut .b 5 .leaf .leaf)
    (.cut .b 5 .leaf (.cut .t 289 (.skipT 17) (.cut .t 290 (.skipT 2) (.skipT 3)))))))) (.cut .b 4 (.cut .t 281
    .leaf (.cut .t 286 .leaf (.cut .t 288 (.cut .c 4 (.cut .t 287 (.skipT 7) (.skipT 2)) .leaf) (.cut .t 289 (.skipT
    17) (.cut .c 4 .leaf (.cut .t 290 (.skipT 2) (.skipT 3))))))) .leaf))) (.cut .t 271 .leaf (.cut .c 3 (.cut .b 4
    (.cut .t 281 .leaf (.cut .a 8 (.cut .t 286 (.cut .t 283 .leaf (.cut .t 284 (.skipT 2) (.cut .t 285 (.skipT 3)
    (.skipT 2)))) .leaf) .leaf)) .leaf) .leaf))) (.cut .a 7 (.cut .t 314 (.cut .c 3 .leaf (.cut .b 4 (.cut .t 302
    (.cut .t 296 (.cut .t 293 (.cut .c 4 .leaf (.cut .t 292 (.skipT 2) .leaf)) .leaf) .leaf) .leaf) .leaf)) (.cut .c
    3 .leaf (.cut .b 4 .leaf (.cut .t 327 (.cut .t 320 .leaf (.cut .t 323 .leaf (.cut .b 5 (.cut .t 325 .leaf (.cut
    .c 4 (.cut .t 326 (.skipT 2) (.skipT 3)) .leaf)) .leaf))) (.cut .t 333 (.cut .b 5 (.cut .t 330 (.cut .c 4 (.cut
    .t 328 (.skipT 2) .leaf) .leaf) (.cut .c 4 .leaf (.cut .t 331 .leaf (.cut .t 332 (.skipT 2) (.skipT 3))))) (.cut
    .t 330 .leaf (.cut .c 4 (.cut .t 331 .leaf (.cut .t 332 (.skipT 2) (.skipT 3))) .leaf))) (.cut .t 336 (.cut .b 5
    .leaf (.cut .c 4 (.cut .t 334 (.skipT 2) (.cut .t 335 (.skipT 5) (.skipT 2))) .leaf)) (.cut .b 5 .leaf (.cut .t
    338 (.cut .c 4 .leaf (.cut .t 337 .leaf (.skipT 2))) (.cut .c 4 .leaf (.cut .t 339 (.skipT 3) (.skipT
    2))))))))))) (.cut .t 314 (.cut .c 3 (.cut .b 4 (.cut .t 302 (.cut .a 8 .leaf (.cut .t 296 (.cut .t 293 .leaf
    (.cut .a 9 (.cut .t 294 (.skipT 2) (.cut .t 295 (.skipT 5) (.skipT 2))) .leaf)) (.cut .t 299 (.cut .a 9 (.cut .t
    297 (.skipT 3) .leaf) .leaf) (.cut .a 9 .leaf (.cut .t 300 (.skipT 2) (.cut .t 301 (.skipT 7) (.skipT 2)))))))
    (.cut .a 8 .leaf (.cut .t 308 (.cut .t 305 (.cut .a 9 .leaf (.cut .t 303 (.skipT 3) .leaf)) .leaf) .leaf)))
    .leaf) .leaf) (.cut .c 3 (.cut .b 4 .leaf (.cut .t 327 (.cut .a 8 (.cut .t 320 .leaf (.cut .t 323 (.cut .b 5
    (.cut .t 321 (.skipT 3) (.cut .t 322 (.skipT 2) (.skipT 17))) .leaf) (.cut .b 5 .leaf .leaf))) .leaf) (.cut .a 8
    (.cut .t 333 (.cut .b 5 .leaf (.cut .t 330 (.cut .t 328 (.skipT 2) (.cut .t 329 (.skipT 7) (.skipT 2))) .leaf))
    .leaf) (.cut .t 333 .leaf (.cut .t 336 .leaf (.cut .b 5 (.cut .a 9 (.cut .t 338 (.cut .t 337 .leaf (.skipT 2))
    .leaf) .leaf) .leaf)))))) (.cut .b 4 (.cut .t 327 (.cut .a 8 (.cut .t 320 .leaf (.cut .t 323 .leaf (.cut .t 325
    .leaf (.cut .c 4 (.cut .t 326 (.skipT 2) (.skipT 3)) .leaf)))) .leaf) (.cut .a 8 (.cut .t 333 (.cut .t 330 (.cut
    .c 4 (.cut .t 328 (.skipT 2) .leaf) .leaf) (.cut .c 4 .leaf (.cut .t 331 .leaf (.cut .t 332 (.skipT 2) (.skipT
    3))))) .leaf) .leaf)) .leaf)))))) (.cut .a 6 .leaf (.cut .t 408 (.cut .a 7 .leaf (.cut .t 371 (.cut .c 3 (.cut
    .b 4 .leaf (.cut .t 355 (.cut .a 8 .leaf (.cut .t 347 (.cut .b 5 (.cut .a 9 .leaf (.cut .t 343 (.cut .t 341
    (.skipT 11) (.cut .t 342 (.skipT 2) (.skipT 7))) (.cut .t 345 (.cut .t 344 (.skipT 2) (.skipT 3)) (.cut .t 346
    (.skipT 2) .leaf)))) (.cut .a 9 (.cut .t 343 .leaf (.cut .t 345 (.cut .t 344 (.skipT 2) (.skipT 3)) (.cut .t 346
    (.skipT 2) .leaf))) .leaf)) (.cut .t 351 (.cut .b 5 .leaf (.cut .a 9 .leaf (.cut .t 349 (.cut .t 348 (.skipT 2)
    .leaf) (.cut .t 350 (.skipT 2) (.skipT 3))))) (.cut .b 5 .leaf (.cut .a 9 .leaf (.cut .t 353 (.cut .t 352
    (.skipT 2) (.cut .a 10 .leaf (.cut .b 6 (.cut .e 2 .leaf (.cut .a 11 .leaf .leaf)) (.cut .e 2 (.cut .a 11 .leaf
    .leaf) .leaf)))) (.cut .t 354 (.skipT 2) (.skipT 5)))))))) .leaf)) (.cut .b 4 (.cut .t 355 (.cut .a 8 .leaf
    (.cut .t 347 (.cut .a 9 (.cut .t 343 (.cut .c 4 (.cut .t 341 (.skipT 11) (.cut .t 342 (.skipT 2) (.skipT 7)))
    .leaf) (.cut .t 345 (.cut .c 4 .leaf .leaf) (.cut .c 4 .leaf (.cut .t 346 (.skipT 2) (.cut .e 2 (.cut .c 5 .leaf
    .leaf) .leaf))))) (.cut .t 343 .leaf (.cut .t 345 .leaf (.cut .c 4 (.cut .t 346 (.skipT 2) .leaf) .leaf))))
    (.cut .t 351 (.cut .a 9 (.cut .t 349 (.cut .c 4 .leaf (.cut .t 348 (.skipT 2) .leaf)) .leaf) (.cut .t 349 (.cut
    .c 4 (.cut .t 348 (.skipT 2) (.cut .a 10 .leaf .leaf)) .leaf) (.cut .c 4 (.cut .t 350 (.skipT 2) (.skipT 3))
    .leaf))) (.cut .a 9 .leaf (.cut .t 353 (.cut .c 4 .leaf (.cut .t 352 (.skipT 2) (.cut .a 10 (.cut .e 2 .leaf
    .leaf) .leaf))) (.cut .c 4 .leaf (.cut .t 354 (.skipT 2) (.skipT 5)))))))) (.cut .a 8 .leaf (.cut .t 363 (.cut
    .t 359 (.cut .a 9 .leaf (.cut .t 357 (.cut .c 4 .leaf (.cut .t 356 (.skipT 2) (.skipT 3))) .leaf)) .leaf)
    .leaf))) .leaf)) (.cut .c 3 .leaf (.cut .b 4 .leaf (.cut .t 389 (.cut .a 8 (.cut .t 380 (.cut .t 375 .leaf (.cut
    .b 5 (.cut .t 377 (.cut .c 4 (.cut .t 376 (.skipT 2) (.skipT 13)) .leaf) (.cut .c 4 (.cut .t 378 (.skipT 2)
    .leaf) .leaf)) .leaf)) (.cut .b 5 (.cut .t 384 (.cut .c 4 .leaf (.cut .t 382 (.cut .t 381 (.skipT 3) (.skipT 2))
    (.cut .t 383 (.cut .e 2 (.cut .c 5 .leaf .leaf) .leaf) (.skipT 2)))) .leaf) (.cut .t 384 .leaf (.cut .t 386
    (.cut .c 4 (.cut .t 385 (.skipT 5) (.skipT 2)) .leaf) (.cut .c 4 (.cut .t 387 (.skipT 3) (.cut .t 388 (.skipT 2)
    .leaf)) .leaf))))) .leaf) (.cut .a 8 (.cut .t 398 (.cut .b 5 .leaf (.cut .t 393 (.cut .c 4 .leaf (.cut .t 391
    (.cut .t 390 (.skipT 2) (.skipT 17)) (.cut .t 392 (.skipT 2) (.skipT 3)))) (.cut .t 395 (.cut .c 4 .leaf (.cut
    .t 394 (.skipT 2) (.skipT 5))) .leaf))) .leaf) (.cut .t 398 (.cut .b 5 (.cut .a 9 (.cut .t 393 .leaf (.cut .t
    395 .leaf (.cut .c 4 (.cut .t 396 (.skipT 2) (.cut .t 397 .leaf (.skipT 2))) .leaf))) .leaf) .leaf) (.cut .b 5
    (.cut .a 9 (.cut .t 403 (.cut .c 4 (.cut .t 400 (.cut .t 399 (.skipT 3) (.skipT 2)) .leaf) .leaf) (.cut .c 4
    .leaf (.cut .t 405 (.cut .t 404 (.skipT 2) (.skipT 3)) .leaf))) (.cut .t 403 .leaf (.cut .c 4 (.cut .t 405 (.cut
    .a 10 (.cut .t 404 (.skipT 2) (.skipT 3)) .leaf) (.cut .t 406 (.skipT 2) (.cut .a 10 .leaf (.cut .t 407 (.skipT
    11) (.skipT 2))))) .leaf))) (.cut .a 9 (.cut .t 403 .leaf (.cut .c 4 (.cut .t 405 .leaf (.cut .t 406 (.skipT 2)
    (.cut .t 407 (.skipT 11) (.skipT 2)))) .leaf)) .leaf))))))))) (.cut .a 7 .leaf (.cut .t 453 (.cut .c 3 .leaf
    (.cut .b 4 .leaf (.cut .t 429 (.cut .a 8 .leaf (.cut .t 418 (.cut .b 5 (.cut .a 9 .leaf (.cut .t 413 (.cut .c 4
    (.cut .t 410 (.cut .a 10 .leaf (.cut .t 409 (.cut .a 11 (.cut .e 2 .leaf .leaf) .leaf) (.skipT 2))) .leaf) (.cut
    .t 410 .leaf (.cut .t 411 (.skipT 3) (.cut .a 10 (.cut .t 412 (.skipT 2) (.skipT 7)) .leaf)))) (.cut .c 4 .leaf
    (.cut .t 415 (.cut .a 10 .leaf (.cut .t 414 (.skipT 2) (.skipT 5))) (.cut .t 416 (.skipT 2) .leaf))))) (.cut .a
    9 (.cut .t 413 (.cut .c 4 (.cut .t 410 (.cut .t 409 (.cut .b 6 .leaf .leaf) (.skipT 2)) .leaf) (.cut .t 410
    .leaf (.cut .t 411 (.skipT 3) (.cut .t 412 (.skipT 2) (.skipT 7))))) (.cut .c 4 .leaf (.cut .t 415 (.cut .t 414
    (.skipT 2) (.skipT 5)) (.cut .t 416 (.skipT 2) .leaf)))) (.cut .t 413 .leaf (.cut .c 4 (.cut .t 415 (.cut .a 10
    (.cut .t 414 (.skipT 2) (.skipT 5)) .leaf) (.cut .t 416 (.skipT 2) (.cut .a 10 (.cut .t 417 (.skipT 3) (.skipT
    2)) (.cut .t 417 (.skipT 3) (.skipT 2))))) .leaf)))) (.cut .b 5 .leaf (.cut .a 9 .leaf (.cut .t 423 (.cut .c 4
    (.cut .t 420 (.cut .a 10 .leaf (.cut .t 419 (.cut .b 6 (.cut .a 11 (.cut .e 2 .leaf .leaf) .leaf) .leaf) (.skipT
    2))) (.cut .a 10 .leaf (.cut .t 421 (.cut .b 6 .leaf (.cut .a 11 .leaf (.cut .e 2 (.cut .a 12 .leaf (.cut .b 7
    .leaf .leaf)) .leaf))) (.cut .t 422 (.skipT 2) (.skipT 3))))) (.cut .t 420 .leaf (.cut .a 10 (.cut .t 421 .leaf
    (.cut .t 422 (.skipT 2) (.skipT 3))) .leaf))) (.cut .t 426 (.cut .c 4 .leaf (.cut .a 10 (.cut .t 424 (.skipT 2)
    .leaf) (.cut .t 424 (.skipT 2) (.cut .t 425 (.skipT 5) (.skipT 2))))) (.cut .c 4 .leaf (.cut .a 10 .leaf (.cut
    .t 427 (.skipT 7) (.cut .t 428 (.skipT 2) (.skipT 3))))))))))) .leaf))) .leaf))))) (.cut .t 340 .leaf (.cut .a 6
    (.cut .t 408 .leaf (.cut .t 453 (.cut .c 3 (.cut .b 4 (.cut .t 429 (.cut .d 3 (.cut .t 418 .leaf (.cut .t 423
    (.cut .t 420 .leaf (.cut .t 421 .leaf (.cut .t 422 (.skipT 2) (.skipT 3)))) .leaf)) .leaf) (.cut .d 3 .leaf
    (.cut .t 441 .leaf (.cut .t 447 .leaf (.cut .t 450 (.cut .t 448 (.skipT 2) (.cut .t 449 .leaf (.skipT 2))) (.cut
    .t 451 (.skipT 11) .leaf)))))) .leaf) .leaf) (.cut .c 3 (.cut .b 4 .leaf (.cut .t 480 .leaf (.cut .d 3 (.cut .t
    495 .leaf (.cut .b 5 (.cut .t 502 .leaf (.cut .t 506 .leaf (.cut .t 508 .leaf (.cut .t 509 .leaf (.skipT 2)))))
    .leaf)) .leaf))) .leaf))) .leaf)))) (.cut .b 3 .leaf (.cut .d 2 .leaf (.cut .t 1022 (.cut .a 6 (.cut .t 681
    (.cut .t 583 (.cut .c 3 (.cut .b 4 .leaf (.cut .t 544 (.cut .d 3 (.cut .t 526 (.cut .b 5 .leaf (.cut .t 518
    .leaf (.cut .t 522 .leaf (.cut .t 524 .leaf (.cut .t 525 (.skipT 3) (.skipT 2)))))) (.cut .b 5 .leaf (.cut .t
    535 (.cut .t 530 (.cut .t 528 (.cut .t 527 (.skipT 17) (.skipT 2)) .leaf) .leaf) .leaf))) .leaf) (.cut .d 3
    .leaf (.cut .t 563 (.cut .b 5 (.cut .t 553 (.cut .t 548 .leaf (.cut .t 550 (.cut .t 549 (.skipT 3) (.skipT 2))
    (.cut .t 551 (.skipT 19) (.cut .t 552 (.skipT 2) (.skipT 7))))) .leaf) .leaf) (.cut .b 5 .leaf (.cut .t 573
    (.cut .t 568 (.cut .t 565 .leaf (.cut .t 566 (.skipT 2) (.cut .b 6 (.cut .t 567 (.skipT 3) (.skipT 2)) .leaf)))
    (.cut .t 570 (.cut .b 6 (.cut .t 569 (.cut .d 4 (.cut .e 2 .leaf .leaf) .leaf) (.skipT 2)) .leaf) (.cut .t 571
    (.cut .b 6 (.cut .d 4 .leaf (.cut .e 2 (.cut .d 5 .leaf .leaf) .leaf)) .leaf) (.cut .b 6 (.cut .t 572 (.skipT 2)
    (.skipT 3)) (.cut .t 572 (.skipT 2) (.skipT 3)))))) (.cut .t 578 (.cut .t 575 (.cut .b 6 .leaf (.cut .t 574
    (.skipT 2) (.skipT 5))) .leaf) .leaf))))))) (.cut .b 4 (.cut .t 544 (.cut .d 3 (.cut .t 526 (.cut .t 518 .leaf
    (.cut .c 4 (.cut .t 522 (.cut .t 520 .leaf (.cut .t 521 .leaf (.skipT 2))) .leaf) .leaf)) (.cut .t 535 (.cut .c
    4 .leaf (.cut .t 530 (.cut .t 528 .leaf (.cut .t 529 (.skipT 23) (.skipT 2))) (.cut .t 532 (.cut .t 531 (.skipT
    3) (.skipT 2)) .leaf))) .leaf)) .leaf) (.cut .d 3 .leaf (.cut .t 563 .leaf (.cut .t 573 (.cut .c 4 (.cut .t 568
    (.cut .t 565 (.cut .t 564 (.skipT 2) (.skipT 5)) (.cut .t 566 (.skipT 2) (.cut .t 567 (.skipT 3) (.skipT 2))))
    .leaf) .leaf) (.cut .c 4 .leaf (.cut .t 578 (.cut .t 575 (.cut .t 574 (.skipT 2) (.skipT 5)) (.cut .t 576
    (.skipT 2) (.cut .t 577 (.cut .d 4 (.cut .e 2 .leaf (.cut .c 5 .leaf .leaf)) .leaf) (.skipT 2)))) (.cut .t 580
    (.cut .t 579 (.skipT 3) (.skipT 2)) .leaf))))))) .leaf)) (.cut .c 3 .leaf (.cut .b 4 .leaf (.cut .t 628 .leaf
    (.cut .d 3 (.cut .t 653 .leaf (.cut .b 5 (.cut .t 667 (.cut .c 4 (.cut .t 660 .leaf (.cut .t 663 (.cut .t 661
    .leaf (.cut .t 662 (.skipT 2) (.skipT 3))) .leaf)) .leaf) (.cut .c 4 .leaf (.cut .t 674 .leaf (.cut .t 677 (.cut
    .t 675 (.skipT 3) (.cut .t 676 (.skipT 2) .leaf)) (.cut .t 679 (.cut .t 678 (.skipT 2) (.skipT 7)) (.cut .t 680
    (.skipT 2) (.skipT 3))))))) .leaf)) .leaf))))) (.cut .t 818 (.cut .c 3 .leaf (.cut .b 4 .leaf (.cut .t 743 (.cut
    .d 3 (.cut .t 711 (.cut .b 5 .leaf (.cut .t 696 (.cut .c 4 (.cut .t 688 (.cut .t 684 .leaf (.cut .t 686 .leaf
    (.cut .b 6 (.cut .t 687 (.skipT 3) (.skipT 2)) .leaf))) (.cut .t 692 (.cut .t 690 (.cut .b 6 (.cut .t 689
    (.skipT 13) (.skipT 2)) .leaf) (.cut .b 6 .leaf (.cut .t 691 .leaf (.skipT 2)))) (.cut .t 694 (.cut .b 6 .leaf
    (.cut .t 693 (.skipT 3) (.skipT 2))) .leaf))) .leaf) (.cut .c 4 .leaf (.cut .t 703 .leaf (.cut .t 707 (.cut .t
    705 (.cut .b 6 (.cut .t 704 (.skipT 2) (.skipT 3)) .leaf) (.cut .b 6 (.cut .t 706 (.skipT 2) (.skipT 7)) .leaf))
    (.cut .t 709 (.cut .b 6 (.cut .t 708 (.skipT 2) .leaf) .leaf) (.cut .b 6 .leaf (.cut .t 710 (.skipT 2) (.skipT
    3))))))))) (.cut .b 5 .leaf (.cut .t 727 (.cut .c 4 .leaf (.cut .t 719 (.cut .t 715 (.cut .t 713 (.cut .b 6
    .leaf (.cut .t 712 (.skipT 2) (.skipT 23))) .leaf) .leaf) .leaf)) .leaf))) (.cut .t 711 .leaf (.cut .b 5 (.cut
    .t 727 .leaf (.cut .c 4 (.cut .t 735 (.cut .t 731 .leaf (.cut .t 733 (.cut .d 4 (.cut .t 732 (.skipT 2) (.cut .e
    2 .leaf .leaf)) .leaf) (.cut .d 4 .leaf .leaf))) (.cut .t 739 (.cut .t 737 (.cut .d 4 .leaf (.cut .t 736 (.skipT
    2) (.skipT 11))) (.cut .d 4 .leaf (.cut .t 738 (.skipT 2) .leaf))) .leaf)) .leaf)) .leaf))) (.cut .d 3 .leaf
    (.cut .t 779 (.cut .b 5 (.cut .t 761 (.cut .c 4 .leaf (.cut .t 752 (.cut .t 747 .leaf (.cut .t 749 .leaf (.cut
    .d 4 (.cut .t 750 (.skipT 2) (.cut .t 751 .leaf (.skipT 2))) .leaf))) (.cut .t 756 (.cut .t 754 (.cut .d 4 (.cut
    .t 753 (.skipT 3) (.skipT 2)) .leaf) (.cut .d 4 .leaf (.cut .t 755 (.skipT 5) (.skipT 2)))) (.cut .t 758 (.cut
    .d 4 .leaf (.cut .t 757 (.cut .c 5 (.cut .e 2 .leaf .leaf) .leaf) (.skipT 2))) (.cut .d 4 .leaf (.cut .t 759
    (.skipT 3) .leaf)))))) .leaf) (.cut .t 761 .leaf (.cut .c 4 (.cut .t 770 (.cut .t 765 (.cut .b 6 (.cut .t 763
    .leaf (.cut .d 4 (.cut .t 764 (.skipT 2) (.skipT 3)) .leaf)) .leaf) (.cut .t 767 (.cut .b 6 (.cut .d 4 (.cut .t
    766 (.skipT 2) (.skipT 13)) .leaf) .leaf) (.cut .b 6 (.cut .d 4 .leaf (.cut .t 768 (.skipT 2) (.cut .t 769 .leaf
    (.skipT 2)))) (.cut .d 4 (.cut .t 768 (.skipT 2) (.cut .t 769 .leaf (.skipT 2))) .leaf)))) (.cut .t 774 (.cut .b
    6 (.cut .t 772 (.cut .d 4 .leaf (.cut .t 771 (.skipT 3) (.skipT 2))) .leaf) (.cut .t 772 (.cut .d 4 (.cut .t 771
    (.skipT 3) (.skipT 2)) .leaf) (.cut .d 4 .leaf .leaf))) (.cut .t 776 (.cut .b 6 .leaf (.cut .d 4 .leaf (.cut .t
    775 (.skipT 5) (.skipT 2)))) (.cut .b 6 .leaf (.cut .d 4 .leaf (.cut .t 777 (.skipT 3) .leaf)))))) .leaf)))
    (.cut .b 5 .leaf (.cut .t 798 (.cut .c 4 .leaf (.cut .t 788 (.cut .t 783 .leaf (.cut .b 6 (.cut .t 785 .leaf
    (.cut .d 4 (.cut .t 786 (.skipT 2) (.cut .t 787 (.cut .c 5 (.cut .e 2 .leaf .leaf) .leaf) (.skipT 2))) .leaf))
    .leaf)) (.cut .t 793 (.cut .b 6 (.cut .t 790 (.cut .d 4 (.cut .t 789 (.skipT 3) (.skipT 2)) .leaf) (.cut .d 4
    .leaf (.cut .t 791 (.skipT 7) (.cut .t 792 (.skipT 2) (.skipT 13))))) (.cut .t 790 .leaf (.cut .d 4 (.cut .t 791
    (.skipT 7) (.cut .t 792 (.skipT 2) (.skipT 13))) .leaf))) (.cut .b 6 (.cut .t 795 (.cut .d 4 .leaf (.cut .t 794
    (.skipT 2) (.skipT 3))) .leaf) (.cut .t 795 (.cut .d 4 (.cut .t 794 (.skipT 2) (.skipT 3)) .leaf) (.cut .d 4
    .leaf (.cut .t 796 (.skipT 2) (.cut .t 797 (.cut .c 5 (.cut .e 2 (.cut .b 7 (.cut .d 5 .leaf (.cut .d 6 .leaf
    .leaf)) .leaf) .leaf) .leaf) (.skipT 2))))))))) (.cut .c 4 .leaf (.cut .t 808 (.cut .t 803 (.cut .b 6 .leaf
    (.cut .t 800 (.cut .d 4 .leaf (.cut .t 799 (.skipT 17) (.skipT 2))) .leaf)) .leaf) .leaf))))))))) .leaf)) (.cut
    .t 681 .leaf (.cut .a 7 (.cut .t 818 .leaf (.cut .c 3 (.cut .b 4 (.cut .t 909 (.cut .d 3 (.cut .t 861 .leaf
    (.cut .t 884 (.cut .t 872 (.cut .t 866 .leaf (.cut .t 869 (.cut .t 867 (.skipT 3) (.cut .t 868 (.skipT 2)
    (.skipT 11))) .leaf)) .leaf) .leaf)) .leaf) (.cut .d 3 .leaf (.cut .t 962 .leaf (.cut .t 991 .leaf (.cut .t 1006
    (.cut .t 998 (.cut .d 4 (.cut .t 994 (.cut .t 992 (.skipT 2) (.cut .t 993 (.skipT 3) (.skipT 2))) (.cut .t 996
    (.cut .t 995 (.skipT 5) (.skipT 2)) .leaf)) .leaf) (.cut .t 1002 (.cut .d 4 .leaf (.cut .t 1000 .leaf (.cut .t
    1001 (.skipT 7) (.skipT 2)))) (.cut .d 4 .leaf (.cut .t 1004 (.cut .t 1003 (.skipT 17) (.skipT 2)) .leaf))))
    .leaf))))) .leaf) .leaf)) .leaf))) (.cut .a 6 .leaf (.cut .t 2046 (.cut .a 7 (.cut .c 3 (.cut .t 1364 (.cut .b 4
    .leaf (.cut .t 1169 .leaf (.cut .d 3 (.cut .t 1259 .leaf (.cut .b 5 (.cut .t 1309 .leaf (.cut .t 1336 .leaf
    (.cut .t 1350 (.cut .t 1343 .leaf (.cut .t 1346 (.cut .t 1344 (.skipT 2) (.cut .t 1345 (.skipT 5) (.skipT 2)))
    (.cut .t 1348 (.cut .t 1347 (.skipT 3) (.skipT 2)) .leaf))) .leaf))) .leaf)) .leaf))) (.cut .b 4 .leaf (.cut .t
    1637 (.cut .d 3 (.cut .t 1488 (.cut .b 5 .leaf (.cut .t 1423 .leaf (.cut .t 1455 .leaf (.cut .t 1471 (.cut .b 6
    (.cut .t 1463 (.cut .t 1459 .leaf (.cut .t 1461 (.cut .t 1460 (.skipT 2) (.skipT 3)) .leaf)) .leaf) .leaf) (.cut
    .b 6 .leaf (.cut .t 1479 (.cut .t 1475 .leaf (.cut .t 1477 .leaf (.cut .b 7 (.cut .t 1478 (.skipT 2) (.skipT 3))
    .leaf))) (.cut .t 1483 (.cut .t 1481 (.cut .b 7 .leaf (.cut .t 1480 (.skipT 2) .leaf)) (.cut .b 7 .leaf (.cut .t
    1482 (.skipT 2) .leaf))) .leaf))))))) .leaf) .leaf) (.cut .d 3 .leaf (.cut .t 1819 (.cut .b 5 (.cut .t 1723
    (.cut .t 1679 (.cut .t 1658 .leaf (.cut .d 4 (.cut .t 1668 .leaf (.cut .t 1673 .leaf (.cut .t 1676 (.cut .t 1674
    (.skipT 2) (.cut .t 1675 (.skipT 5) (.skipT 2))) .leaf))) .leaf)) (.cut .t 1701 (.cut .d 4 .leaf (.cut .t 1690
    .leaf (.cut .t 1695 (.cut .t 1692 .leaf (.cut .t 1693 .leaf (.cut .t 1694 (.skipT 2) (.skipT 3)))) (.cut .t 1698
    (.cut .t 1696 (.skipT 2) (.cut .t 1697 (.cut .d 5 .leaf (.cut .e 2 .leaf .leaf)) (.skipT 2))) .leaf)))) .leaf))
    .leaf) .leaf) (.cut .b 5 .leaf (.cut .t 1926 (.cut .t 1871 (.cut .t 1845 .leaf (.cut .b 6 (.cut .d 4 (.cut .t
    1858 (.cut .t 1851 .leaf (.cut .t 1854 .leaf (.cut .t 1856 (.cut .t 1855 (.skipT 5) (.skipT 2)) .leaf))) .leaf)
    .leaf) .leaf)) (.cut .t 1898 (.cut .b 6 (.cut .d 4 .leaf (.cut .t 1884 (.cut .t 1877 .leaf (.cut .t 1880 .leaf
    (.cut .t 1882 (.cut .t 1881 (.skipT 3) (.skipT 2)) (.cut .t 1883 (.skipT 7) (.skipT 2))))) .leaf)) (.cut .d 4
    (.cut .t 1884 (.cut .t 1877 .leaf (.cut .t 1880 .leaf (.cut .t 1882 .leaf (.cut .b 7 (.cut .t 1883 (.skipT 7)
    (.skipT 2)) .leaf)))) (.cut .t 1891 (.cut .t 1887 (.cut .b 7 (.cut .t 1885 (.skipT 5) .leaf) .leaf) (.cut .t
    1889 (.cut .b 7 .leaf (.cut .t 1888 (.skipT 2) (.cut .e 2 (.cut .b 8 .leaf .leaf) .leaf))) (.cut .b 7 .leaf
    (.cut .t 1890 (.skipT 2) (.skipT 31))))) .leaf)) .leaf)) (.cut .b 6 .leaf (.cut .d 4 .leaf (.cut .t 1912 (.cut
    .t 1905 .leaf (.cut .t 1908 .leaf (.cut .b 7 (.cut .t 1910 .leaf (.cut .t 1911 (.skipT 3) (.skipT 2))) .leaf)))
    (.cut .t 1919 (.cut .t 1915 (.cut .b 7 (.cut .t 1913 (.cut .d 5 .leaf .leaf) (.cut .t 1914 (.skipT 2) (.skipT
    5))) .leaf) (.cut .b 7 .leaf (.cut .t 1917 (.cut .t 1916 (.skipT 2) (.skipT 3)) (.cut .t 1918 (.skipT 2) (.skipT
    19))))) .leaf)))))) .leaf))))))) (.cut .t 1364 .leaf (.cut .b 4 (.cut .t 1637 (.cut .d 3 (.cut .t 1488 (.cut .t
    1423 .leaf (.cut .c 4 (.cut .t 1455 (.cut .t 1439 (.cut .t 1431 (.cut .t 1427 .leaf (.cut .t 1429 .leaf (.cut .t
    1430 (.skipT 2) (.skipT 3)))) (.cut .t 1435 (.cut .t 1433 (.cut .t 1432 (.skipT 2) .leaf) .leaf) .leaf)) .leaf)
    .leaf) .leaf)) (.cut .t 1559 (.cut .c 4 .leaf (.cut .t 1523 (.cut .t 1505 .leaf (.cut .t 1514 (.cut .t 1509
    (.cut .c 5 (.cut .t 1507 (.cut .t 1506 (.skipT 2) (.skipT 11)) (.cut .t 1508 (.skipT 2) (.skipT 3))) .leaf)
    (.cut .c 5 .leaf (.cut .t 1511 .leaf (.cut .t 1512 (.skipT 2) (.cut .t 1513 (.skipT 17) (.skipT 2)))))) .leaf))
    .leaf)) .leaf)) .leaf) (.cut .d 3 .leaf (.cut .t 1819 (.cut .t 1723 .leaf (.cut .c 4 (.cut .t 1770 .leaf (.cut
    .t 1794 .leaf (.cut .d 4 (.cut .t 1806 .leaf (.cut .t 1812 (.cut .t 1809 (.cut .t 1807 (.skipT 13) (.cut .t 1808
    (.skipT 2) (.skipT 3))) .leaf) .leaf)) .leaf))) .leaf)) (.cut .t 1926 (.cut .c 4 (.cut .t 1871 (.cut .t 1845
    (.cut .d 4 .leaf (.cut .t 1832 .leaf (.cut .t 1838 (.cut .t 1835 (.cut .t 1833 (.skipT 3) (.cut .t 1834 (.skipT
    2) (.skipT 5))) (.cut .t 1836 (.skipT 2) .leaf)) .leaf))) .leaf) .leaf) .leaf) (.cut .c 4 .leaf (.cut .t 1984
    (.cut .t 1955 (.cut .d 4 (.cut .t 1940 (.cut .t 1933 (.cut .c 5 (.cut .t 1929 .leaf (.cut .t 1931 (.cut .t 1930
    (.skipT 2) (.cut .e 2 .leaf .leaf)) .leaf)) .leaf) (.cut .c 5 .leaf (.cut .t 1936 .leaf (.cut .t 1938 .leaf
    (.cut .t 1939 (.skipT 7) (.skipT 2)))))) (.cut .t 1947 (.cut .c 5 .leaf (.cut .t 1943 (.cut .t 1941 (.skipT 3)
    (.cut .t 1942 (.skipT 2) (.skipT 29))) .leaf)) .leaf)) .leaf) (.cut .d 4 .leaf (.cut .t 1969 (.cut .t 1962 (.cut
    .c 5 (.cut .t 1958 .leaf (.cut .t 1960 (.cut .t 1959 (.skipT 3) (.skipT 2)) (.cut .t 1961 (.skipT 37) (.skipT
    2)))) .leaf) (.cut .c 5 .leaf (.cut .t 1965 .leaf (.cut .t 1967 .leaf (.cut .t 1968 (.skipT 2) (.skipT 11))))))
    (.cut .t 1976 (.cut .c 5 .leaf (.cut .t 1972 (.cut .t 1970 (.skipT 2) (.cut .t 1971 (.skipT 3) (.skipT 2)))
    (.cut .t 1974 (.cut .t 1973 (.cut .d 5 .leaf (.cut .e 2 .leaf (.cut .c 6 .leaf (.cut .d 6 (.cut .c 7 .leaf
    .leaf) .leaf)))) (.skipT 2)) .leaf))) .leaf)))) .leaf)))))) .leaf))) (.cut .c 3 (.cut .t 1364 (.cut .b 4 (.cut
    .t 1169 .leaf (.cut .a 8 (.cut .d 3 (.cut .t 1259 .leaf (.cut .t 1309 .leaf (.cut .t 1336 .leaf (.cut .t 1350
    (.cut .t 1343 (.cut .t 1339 .leaf (.cut .t 1341 .leaf (.cut .t 1342 (.skipT 2) (.skipT 17)))) (.cut .t 1346
    (.cut .t 1344 (.skipT 2) .leaf) .leaf)) .leaf)))) .leaf) .leaf)) .leaf) (.cut .b 4 (.cut .t 1637 (.cut .a 8
    (.cut .d 3 .leaf .leaf) .leaf) (.cut .a 8 (.cut .d 3 .leaf (.cut .t 1819 (.cut .t 1723 (.cut .t 1679 (.cut .t
    1658 .leaf (.cut .d 4 (.cut .t 1668 .leaf (.cut .t 1673 (.cut .t 1670 (.cut .t 1669 .leaf (.skipT 2)) .leaf)
    .leaf)) .leaf)) (.cut .t 1701 (.cut .d 4 .leaf (.cut .t 1690 .leaf (.cut .t 1695 (.cut .t 1692 (.cut .t 1691
    (.skipT 19) (.skipT 2)) (.cut .t 1693 (.cut .d 5 .leaf (.cut .e 2 .leaf .leaf)) .leaf)) .leaf))) .leaf)) .leaf)
    .leaf)) (.cut .d 3 (.cut .t 1819 (.cut .a 9 (.cut .t 1723 (.cut .t 1679 (.cut .t 1658 (.cut .t 1647 (.cut .t
    1642 (.cut .t 1639 .leaf (.cut .t 1640 (.skipT 2) (.cut .t 1641 (.skipT 3) (.skipT 2)))) (.cut .t 1644 (.cut .t
    1643 (.skipT 31) (.skipT 2)) .leaf)) .leaf) .leaf) .leaf) .leaf) (.cut .t 1723 .leaf (.cut .t 1770 .leaf (.cut
    .a 10 (.cut .t 1794 (.cut .t 1782 (.cut .t 1776 (.cut .t 1773 .leaf (.cut .t 1774 (.skipT 2) (.cut .t 1775
    (.skipT 5) (.skipT 2)))) .leaf) .leaf) .leaf) .leaf)))) (.cut .a 9 .leaf (.cut .t 1926 (.cut .t 1871 (.cut .a 10
    .leaf (.cut .t 1845 (.cut .t 1832 (.cut .a 11 (.cut .t 1825 (.cut .t 1822 (.cut .t 1820 (.skipT 2) (.cut .t 1821
    (.skipT 3) (.skipT 2))) (.cut .t 1823 (.cut .e 2 .leaf .leaf) .leaf)) .leaf) .leaf) (.cut .a 11 .leaf (.cut .t
    1838 .leaf (.cut .a 12 (.cut .t 1841 (.cut .t 1839 (.skipT 3) (.cut .t 1840 (.skipT 2) (.skipT 7))) .leaf) (.cut
    .t 1841 .leaf (.cut .t 1843 .leaf (.cut .t 1844 (.skipT 2) (.skipT 3)))))))) (.cut .t 1858 (.cut .a 11 .leaf
    (.cut .t 1851 (.cut .a 12 .leaf (.cut .t 1848 (.cut .t 1846 (.skipT 2) (.cut .t 1847 (.cut .a 13 .leaf .leaf)
    (.skipT 2))) (.cut .t 1849 (.skipT 43) .leaf))) .leaf)) .leaf))) .leaf) .leaf))) .leaf))) .leaf)) .leaf)) (.cut
    .a 7 (.cut .c 3 .leaf (.cut .t 4094 (.cut .b 4 .leaf (.cut .t 2729 .leaf (.cut .d 3 (.cut .t 3275 .leaf (.cut .b
    5 (.cut .t 3639 (.cut .c 4 (.cut .t 3447 (.cut .t 3359 .leaf (.cut .t 3402 .leaf (.cut .t 3424 .leaf (.cut .t
    3435 .leaf (.cut .t 3441 .leaf (.cut .t 3444 .leaf (.cut .t 3445 (.skipT 5) (.cut .t 3446 (.skipT 2) (.skipT
    3))))))))) .leaf) .leaf) (.cut .c 4 .leaf (.cut .t 3853 .leaf (.cut .t 3970 (.cut .t 3911 .leaf (.cut .t 3940
    (.cut .c 5 (.cut .t 3925 (.cut .t 3918 (.cut .t 3914 .leaf (.cut .t 3916 (.cut .t 3915 (.skipT 3) (.skipT 2))
    .leaf)) .leaf) .leaf) .leaf) (.cut .c 5 .leaf (.cut .t 3955 .leaf (.cut .t 3962 (.cut .t 3958 (.cut .t 3956
    (.skipT 2) (.cut .c 6 (.cut .t 3957 (.skipT 3) (.skipT 2)) .leaf)) (.cut .t 3960 (.cut .c 6 .leaf (.cut .t 3959
    (.skipT 37) (.skipT 2))) (.cut .c 6 .leaf (.cut .t 3961 (.skipT 17) (.skipT 2))))) .leaf))))) .leaf)))) .leaf))
    .leaf))) (.cut .b 4 .leaf (.cut .t 8190 (.cut .d 3 (.cut .t 5460 (.cut .b 5 .leaf (.cut .t 4680 (.cut .c 4 (.cut
    .t 4368 (.cut .t 4227 .leaf (.cut .b 6 (.cut .t 4296 .leaf (.cut .t 4332 (.cut .t 4314 (.cut .t 4305 .leaf (.cut
    .t 4309 .leaf (.cut .t 4311 (.cut .t 4310 (.skipT 2) (.skipT 3)) (.cut .t 4312 (.skipT 2) .leaf)))) .leaf)
    .leaf)) .leaf)) (.cut .t 4519 (.cut .b 6 .leaf (.cut .t 4442 .leaf (.cut .t 4480 (.cut .t 4461 .leaf (.cut .b 7
    (.cut .t 4470 .leaf (.cut .t 4475 (.cut .t 4472 (.cut .t 4471 (.skipT 17) (.skipT 2)) (.cut .t 4473 (.skipT 3)
    .leaf)) .leaf)) .leaf)) (.cut .t 4499 (.cut .b 7 .leaf (.cut .t 4489 .leaf (.cut .t 4494 .leaf (.cut .t 4496
    (.cut .b 8 (.cut .t 4495 (.skipT 5) (.skipT 2)) .leaf) (.cut .b 8 (.cut .t 4497 (.skipT 3) .leaf) (.cut .t 4497
    (.skipT 3) (.cut .t 4498 (.skipT 2) (.skipT 11)))))))) (.cut .b 7 .leaf (.cut .t 4509 (.cut .t 4504 (.cut .t
    4501 (.cut .b 8 .leaf (.cut .t 4500 (.skipT 2) (.skipT 7))) .leaf) .leaf) .leaf)))))) .leaf)) .leaf) (.cut .c 4
    .leaf (.cut .t 5040 .leaf (.cut .t 5242 (.cut .b 6 (.cut .t 5139 (.cut .t 5089 (.cut .c 5 (.cut .t 5064 .leaf
    (.cut .t 5076 (.cut .t 5070 .leaf (.cut .t 5073 (.cut .t 5071 (.skipT 11) (.cut .t 5072 (.skipT 2) (.skipT 3)))
    .leaf)) .leaf)) .leaf) (.cut .c 5 .leaf .leaf)) (.cut .t 5190 (.cut .c 5 .leaf (.cut .t 5164 (.cut .t 5151 (.cut
    .t 5145 (.cut .t 5142 (.cut .c 6 (.cut .t 5140 (.skipT 2) (.cut .t 5141 (.skipT 53) (.skipT 2))) .leaf) (.cut .c
    6 (.cut .t 5143 (.skipT 37) .leaf) .leaf)) (.cut .t 5148 (.cut .c 6 .leaf (.cut .t 5146 (.skipT 2) (.cut .t 5147
    .leaf (.skipT 2)))) (.cut .c 6 .leaf (.cut .t 5149 (.skipT 19) .leaf)))) .leaf) .leaf)) .leaf)) .leaf) (.cut .b
    6 .leaf (.cut .t 5349 (.cut .t 5295 .leaf (.cut .c 5 (.cut .t 5322 (.cut .b 7 (.cut .t 5308 (.cut .t 5301 (.cut
    .t 5298 (.cut .t 5296 (.skipT 2) (.cut .t 5297 (.cut .e 2 .leaf .leaf) (.skipT 2))) .leaf) .leaf) .leaf) .leaf)
    (.cut .b 7 .leaf (.cut .t 5335 (.cut .t 5328 .leaf (.cut .t 5331 (.cut .b 8 (.cut .t 5329 (.skipT 73) (.cut .t
    5330 (.skipT 2) (.skipT 3))) .leaf) (.cut .b 8 .leaf (.cut .t 5333 .leaf (.cut .t 5334 (.skipT 2) (.skipT
    5)))))) (.cut .t 5342 (.cut .t 5338 (.cut .b 8 .leaf (.cut .t 5336 (.skipT 2) .leaf)) .leaf) .leaf)))) .leaf))
    (.cut .t 5404 (.cut .c 5 .leaf (.cut .t 5376 (.cut .b 7 (.cut .t 5362 .leaf (.cut .t 5369 .leaf (.cut .t 5372
    (.cut .c 6 (.cut .t 5370 (.skipT 2) (.cut .t 5371 (.skipT 41) (.skipT 2))) .leaf) (.cut .c 6 (.cut .t 5374 (.cut
    .t 5373 (.skipT 3) (.skipT 2)) .leaf) .leaf)))) .leaf) (.cut .b 7 (.cut .t 5390 (.cut .t 5383 (.cut .t 5379
    (.cut .c 6 .leaf (.cut .t 5377 (.skipT 19) (.cut .t 5378 (.skipT 2) (.skipT 3)))) (.cut .c 6 .leaf (.cut .t 5381
    (.cut .t 5380 (.skipT 2) .leaf) .leaf))) .leaf) .leaf) .leaf))) (.cut .c 5 .leaf (.cut .t 5432 (.cut .b 7 .leaf
    (.cut .t 5418 (.cut .t 5411 (.cut .t 5407 (.cut .c 6 (.cut .b 8 (.cut .t 5405 (.skipT 5) (.cut .t 5406 (.skipT
    2) .leaf)) .leaf) .leaf) (.cut .c 6 (.cut .b 8 (.cut .t 5409 (.cut .t 5408 (.skipT 2) (.skipT 3)) .leaf) .leaf)
    .leaf)) (.cut .t 5414 (.cut .c 6 (.cut .b 8 .leaf (.cut .t 5412 (.skipT 2) (.cut .t 5413 (.cut .e 2 (.cut .b 9
    .leaf .leaf) .leaf) (.skipT 2)))) (.cut .b 8 (.cut .t 5412 (.skipT 2) (.cut .t 5413 .leaf (.skipT 2))) .leaf))
    (.cut .c 6 .leaf (.cut .b 8 (.cut .t 5416 (.cut .t 5415 (.skipT 3) (.skipT 2)) .leaf) (.cut .t 5416 .leaf (.cut
    .t 5417 .leaf (.skipT 2))))))) (.cut .t 5425 (.cut .t 5421 (.cut .c 6 .leaf (.cut .b 8 .leaf (.cut .t 5419 (.cut
    .e 2 (.cut .b 9 .leaf .leaf) .leaf) (.cut .t 5420 (.skipT 2) (.skipT 3))))) .leaf) .leaf))) .leaf))))))))))
    .leaf) (.cut .t 5460 .leaf (.cut .b 5 (.cut .t 6552 .leaf (.cut .c 4 (.cut .t 7280 (.cut .t 6897 .leaf (.cut .d
    4 (.cut .t 7083 (.cut .t 6989 (.cut .t 6943 (.cut .t 6920 (.cut .t 6908 (.cut .t 6902 .leaf (.cut .t 6905 (.cut
    .t 6903 (.skipT 3) (.cut .t 6904 (.skipT 2) (.skipT 5))) .leaf)) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf))
    (.cut .t 7708 (.cut .d 4 .leaf (.cut .t 7488 (.cut .t 7383 (.cut .t 7331 (.cut .t 7305 (.cut .t 7292 (.cut .d 5
    (.cut .t 7286 .leaf (.cut .t 7289 .leaf (.cut .t 7290 (.skipT 2) (.cut .t 7291 (.skipT 23) (.skipT 2))))) .leaf)
    (.cut .d 5 .leaf .leaf)) (.cut .t 7318 (.cut .d 5 .leaf (.cut .t 7311 (.cut .t 7308 .leaf (.cut .t 7309 .leaf
    (.cut .t 7310 (.skipT 2) (.skipT 3)))) (.cut .t 7314 (.cut .t 7312 (.skipT 2) (.cut .t 7313 (.skipT 71) (.skipT
    2))) .leaf))) .leaf)) .leaf) .leaf) .leaf)) .leaf)) .leaf)) .leaf))) (.cut .d 3 .leaf (.cut .t 16382 (.cut .b 5
    (.cut .t 10921 (.cut .c 4 .leaf (.cut .t 9361 (.cut .t 8737 .leaf (.cut .d 4 (.cut .t 9038 .leaf (.cut .t 9197
    (.cut .c 5 (.cut .t 9117 (.cut .t 9077 .leaf (.cut .t 9097 (.cut .t 9087 .leaf (.cut .t 9092 (.cut .t 9089 (.cut
    .t 9088 (.skipT 2) (.skipT 61)) (.cut .t 9090 (.skipT 2) .leaf)) .leaf)) .leaf)) .leaf) .leaf) (.cut .c 5 .leaf
    (.cut .t 9278 .leaf (.cut .t 9319 (.cut .t 9298 .leaf (.cut .t 9308 .leaf (.cut .c 6 (.cut .t 9313 .leaf (.cut
    .t 9316 (.cut .t 9314 (.skipT 2) (.cut .t 9315 (.skipT 3) (.skipT 2))) (.cut .t 9317 (.skipT 7) .leaf)))
    .leaf))) (.cut .t 9340 (.cut .t 9329 (.cut .c 6 .leaf .leaf) (.cut .c 6 .leaf (.cut .t 9334 (.cut .t 9331 .leaf
    (.cut .t 9332 (.skipT 2) (.cut .t 9333 (.skipT 3) (.skipT 2)))) (.cut .t 9337 (.cut .t 9335 (.skipT 5) (.cut .t
    9336 (.skipT 2) .leaf)) .leaf)))) .leaf)))))) .leaf)) (.cut .t 10081 (.cut .d 4 .leaf (.cut .t 9708 .leaf (.cut
    .t 9891 (.cut .c 5 (.cut .t 9799 (.cut .t 9753 .leaf (.cut .t 9776 (.cut .d 5 (.cut .t 9764 .leaf (.cut .t 9770
    (.cut .t 9767 .leaf (.cut .t 9768 (.skipT 2) (.cut .t 9769 .leaf (.skipT 2)))) .leaf)) .leaf) (.cut .d 5 .leaf
    .leaf))) (.cut .t 9845 (.cut .t 9822 (.cut .d 5 .leaf (.cut .t 9810 (.cut .t 9804 .leaf (.cut .t 9807 (.cut .t
    9805 (.skipT 5) (.cut .t 9806 (.skipT 2) (.skipT 3))) (.cut .t 9808 (.skipT 2) (.cut .t 9809 (.skipT 17) (.skipT
    2))))) (.cut .t 9816 (.cut .t 9813 (.cut .t 9811 (.cut .d 6 .leaf (.cut .e 2 .leaf (.cut .d 7 .leaf (.cut .d 8
    .leaf .leaf)))) .leaf) .leaf) .leaf))) .leaf) .leaf)) .leaf) (.cut .c 5 .leaf (.cut .t 9985 .leaf (.cut .t 10033
    (.cut .t 10009 .leaf (.cut .d 5 (.cut .t 10021 .leaf (.cut .c 6 (.cut .t 10027 .leaf (.cut .t 10030 .leaf (.cut
    .t 10031 (.skipT 7) (.cut .t 10032 (.skipT 2) (.skipT 79))))) .leaf)) .leaf)) (.cut .t 10057 (.cut .d 5 (.cut .t
    10045 (.cut .c 6 .leaf .leaf) (.cut .c 6 .leaf (.cut .t 10051 .leaf (.cut .t 10054 (.cut .t 10052 (.skipT 2)
    (.cut .t 10053 (.skipT 3) (.skipT 2))) (.cut .t 10055 (.skipT 5) .leaf))))) .leaf) (.cut .d 5 .leaf (.cut .t
    10069 .leaf (.cut .c 6 (.cut .t 10075 (.cut .t 10072 (.cut .t 10070 (.skipT 2) (.cut .t 10071 (.skipT 3) (.skipT
    2))) (.cut .t 10073 (.skipT 7) (.cut .t 10074 (.skipT 2) (.skipT 5)))) .leaf) .leaf)))))))))) (.cut .d 4 .leaf
    (.cut .t 10484 (.cut .t 10279 (.cut .c 5 .leaf (.cut .t 10179 (.cut .t 10130 (.cut .t 10105 (.cut .d 5 .leaf
    (.cut .t 10093 (.cut .c 6 .leaf (.cut .t 10087 .leaf (.cut .t 10090 .leaf (.cut .t 10091 .leaf (.cut .t 10092
    (.skipT 2) .leaf))))) (.cut .c 6 .leaf (.cut .t 10099 (.cut .t 10096 (.cut .t 10094 (.skipT 2) (.cut .t 10095
    (.skipT 3) (.skipT 2))) (.cut .t 10097 (.skipT 23) (.cut .t 10098 (.skipT 2) .leaf))) .leaf)))) .leaf) .leaf)
    .leaf)) .leaf) .leaf))))) .leaf) (.cut .t 10921 .leaf (.cut .c 4 (.cut .t 13106 (.cut .t 11914 (.cut .b 6 (.cut
    .d 4 (.cut .t 11396 .leaf (.cut .t 11649 (.cut .t 11521 .leaf (.cut .t 11585 (.cut .t 11553 .leaf (.cut .t 11569
    (.cut .t 11561 (.cut .t 11557 (.cut .t 11555 .leaf (.cut .t 11556 (.skipT 2) (.skipT 7))) .leaf) .leaf) .leaf))
    .leaf)) .leaf)) .leaf) .leaf) (.cut .b 6 (.cut .d 4 .leaf (.cut .t 12482 .leaf (.cut .t 12786 (.cut .t 12632
    .leaf (.cut .t 12709 (.cut .t 12670 .leaf (.cut .d 5 (.cut .t 12689 (.cut .t 12679 (.cut .t 12674 .leaf (.cut .t
    12676 .leaf (.cut .t 12677 (.skipT 7) (.cut .t 12678 (.skipT 2) (.skipT 31))))) .leaf) .leaf) .leaf)) (.cut .t
    12747 (.cut .d 5 .leaf (.cut .t 12728 .leaf (.cut .t 12737 .leaf (.cut .t 12742 (.cut .t 12739 .leaf (.cut .t
    12740 (.skipT 2) (.cut .d 6 (.cut .t 12741 (.skipT 3) (.skipT 2)) .leaf))) (.cut .t 12744 (.cut .d 6 (.cut .t
    12743 (.cut .e 2 .leaf .leaf) (.skipT 2)) .leaf) (.cut .t 12745 (.skipT 5) (.cut .d 6 .leaf (.cut .t 12746
    (.skipT 2) (.skipT 3))))))))) .leaf))) .leaf))) (.cut .d 4 (.cut .t 12482 .leaf (.cut .t 12786 (.cut .t 12632
    .leaf (.cut .b 7 (.cut .t 12709 .leaf (.cut .t 12747 .leaf (.cut .t 12766 .leaf (.cut .t 12776 .leaf (.cut .t
    12781 .leaf (.cut .t 12783 .leaf (.cut .t 12784 (.skipT 2) (.cut .t 12785 (.skipT 5) (.skipT 2))))))))) .leaf))
    (.cut .t 12944 (.cut .b 7 (.cut .t 12865 (.cut .t 12825 (.cut .t 12805 (.cut .t 12795 (.cut .t 12790 (.cut .t
    12788 (.cut .t 12787 (.skipT 19) (.skipT 2)) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (.cut .b 7 .leaf
    (.cut .t 13025 (.cut .t 12984 (.cut .t 12964 .leaf (.cut .b 8 (.cut .t 12974 .leaf (.cut .t 12979 .leaf (.cut .t
    12981 .leaf (.cut .t 12982 (.skipT 2) (.cut .t 12983 .leaf (.skipT 2)))))) .leaf)) (.cut .t 13004 (.cut .b 8
    (.cut .t 12994 (.cut .t 12989 (.cut .t 12986 (.cut .t 12985 (.skipT 5) (.skipT 2)) .leaf) .leaf) .leaf) .leaf)
    (.cut .b 8 .leaf (.cut .t 13014 (.cut .t 13009 .leaf (.cut .t 13011 .leaf (.cut .b 9 (.cut .t 13012 (.skipT 2)
    (.cut .t 13013 (.skipT 7) (.skipT 2))) .leaf))) (.cut .t 13019 (.cut .t 13016 (.cut .b 9 .leaf (.cut .t 13015
    (.skipT 5) (.skipT 2))) (.cut .b 9 .leaf (.cut .t 13017 (.skipT 3) (.cut .t 13018 (.skipT 2) (.skipT 47)))))
    .leaf))))) .leaf))))) .leaf))) (.cut .t 14562 (.cut .b 6 .leaf (.cut .d 4 .leaf (.cut .t 13796 .leaf (.cut .t
    14169 .leaf (.cut .t 14363 (.cut .b 7 (.cut .t 14265 (.cut .t 14217 (.cut .d 5 (.cut .t 14193 (.cut .t 14181
    (.cut .t 14175 (.cut .t 14172 .leaf (.cut .t 14173 .leaf (.cut .t 14174 (.skipT 2) (.skipT 3)))) .leaf) .leaf)
    .leaf) .leaf) (.cut .d 5 .leaf (.cut .t 14241 .leaf (.cut .t 14253 .leaf (.cut .t 14259 (.cut .t 14256 (.cut .d
    6 (.cut .t 14254 (.skipT 2) (.cut .t 14255 (.skipT 5) (.skipT 2))) .leaf) (.cut .d 6 .leaf (.cut .t 14257
    (.skipT 53) (.cut .t 14258 (.skipT 2) (.skipT 3))))) (.cut .t 14262 (.cut .d 6 .leaf (.cut .t 14260 (.skipT 2)
    .leaf)) .leaf)))))) .leaf) .leaf) (.cut .b 7 .leaf (.cut .t 14462 (.cut .t 14412 .leaf (.cut .d 5 (.cut .t 14437
    (.cut .b 8 (.cut .t 14424 (.cut .t 14418 (.cut .t 14415 .leaf (.cut .t 14416 (.skipT 2) (.cut .t 14417 (.skipT
    13) (.skipT 2)))) .leaf) .leaf) .leaf) (.cut .b 8 .leaf (.cut .t 14449 .leaf (.cut .t 14455 (.cut .t 14452 (.cut
    .b 9 (.cut .t 14450 (.skipT 2) (.cut .t 14451 (.skipT 3) (.skipT 2))) .leaf) (.cut .b 9 .leaf .leaf)) (.cut .t
    14458 (.cut .b 9 .leaf (.cut .t 14456 (.skipT 2) (.cut .t 14457 (.skipT 3) (.skipT 2)))) .leaf))))) .leaf))
    (.cut .t 14512 (.cut .d 5 .leaf (.cut .t 14487 .leaf (.cut .b 8 (.cut .t 14499 .leaf (.cut .t 14505 (.cut .t
    14502 (.cut .d 6 (.cut .t 14500 (.skipT 2) (.cut .t 14501 (.skipT 17) (.skipT 2))) .leaf) (.cut .d 6 .leaf (.cut
    .t 14503 .leaf (.cut .t 14504 (.skipT 2) (.skipT 3))))) (.cut .t 14508 (.cut .d 6 .leaf (.cut .t 14506 (.skipT
    2) .leaf)) .leaf))) .leaf))) (.cut .d 5 .leaf (.cut .t 14537 (.cut .b 8 .leaf (.cut .t 14524 .leaf (.cut .t
    14530 .leaf (.cut .t 14533 .leaf (.cut .b 9 (.cut .t 14535 .leaf (.cut .d 6 (.cut .t 14536 (.skipT 2) (.cut .e 2
    .leaf .leaf)) .leaf)) .leaf))))) (.cut .b 8 .leaf (.cut .t 14549 (.cut .t 14543 (.cut .t 14540 (.cut .b 9 (.cut
    .d 6 .leaf (.cut .t 14538 (.skipT 2) (.cut .t 14539 (.skipT 7) (.skipT 2)))) .leaf) (.cut .b 9 (.cut .d 6 .leaf
    (.cut .t 14541 (.skipT 3) (.cut .t 14542 (.skipT 2) .leaf))) (.cut .d 6 (.cut .t 14541 (.skipT 3) (.cut .t 14542
    (.skipT 2) (.cut .e 2 .leaf (.cut .b 10 .leaf .leaf)))) .leaf))) (.cut .t 14546 (.cut .b 9 .leaf (.cut .d 6
    .leaf (.cut .t 14544 (.skipT 2) (.cut .t 14545 (.skipT 5) (.skipT 2))))) (.cut .b 9 .leaf (.cut .d 6 .leaf (.cut
    .t 14547 (.skipT 3) (.cut .t 14548 (.skipT 2) .leaf)))))) .leaf)))))))))))) .leaf)) .leaf))) (.cut .b 5 .leaf
    (.cut .t 32766 (.cut .c 4 .leaf (.cut .t 21844 (.cut .t 18723 .leaf (.cut .b 6 (.cut .d 4 (.cut .t 20164 (.cut
    .t 19417 (.cut .c 5 (.cut .t 19064 .leaf (.cut .t 19239 .leaf (.cut .t 19328 .leaf (.cut .t 19372 (.cut .t 19350
    (.cut .t 19339 (.cut .t 19333 (.cut .t 19330 .leaf (.cut .t 19331 (.skipT 13) (.cut .t 19332 (.skipT 2) (.cut .e
    2 .leaf .leaf)))) .leaf) .leaf) .leaf) .leaf)))) .leaf) (.cut .c 5 .leaf .leaf)) (.cut .t 20970 (.cut .c 5 .leaf
    (.cut .t 20559 (.cut .t 20360 .leaf (.cut .t 20459 (.cut .t 20409 (.cut .c 6 (.cut .t 20384 .leaf (.cut .t 20396
    (.cut .t 20390 (.cut .t 20387 (.cut .t 20385 (.skipT 3) (.cut .t 20386 (.skipT 2) (.skipT 19))) (.cut .t 20388
    (.skipT 2) .leaf)) .leaf) .leaf)) .leaf) (.cut .c 6 .leaf .leaf)) (.cut .t 20509 (.cut .c 6 .leaf (.cut .t 20484
    (.cut .t 20471 .leaf (.cut .t 20477 (.cut .c 7 (.cut .t 20474 (.cut .t 20472 (.skipT 2) (.cut .t 20473 (.skipT
    59) (.skipT 2))) .leaf) .leaf) (.cut .t 20480 (.cut .c 7 .leaf (.cut .t 20478 (.skipT 2) (.cut .t 20479 .leaf
    (.skipT 2)))) (.cut .c 7 .leaf (.cut .t 20482 (.cut .t 20481 (.skipT 3) (.skipT 2)) .leaf))))) .leaf)) .leaf)))
    .leaf)) .leaf)) .leaf) .leaf)) (.cut .t 26213 (.cut .b 6 (.cut .d 4 .leaf (.cut .t 23830 (.cut .t 22794 (.cut .c
    5 (.cut .t 22309 .leaf (.cut .t 22549 .leaf (.cut .t 22671 .leaf (.cut .d 5 (.cut .t 22732 (.cut .t 22701 (.cut
    .t 22686 .leaf (.cut .t 22693 (.cut .t 22689 (.cut .t 22687 (.skipT 7) (.cut .t 22688 (.skipT 2) (.skipT 3)))
    .leaf) .leaf)) .leaf) .leaf) .leaf)))) .leaf) (.cut .c 5 (.cut .t 23301 (.cut .t 23045 (.cut .t 22919 (.cut .d 5
    .leaf (.cut .t 22856 .leaf (.cut .t 22887 .leaf (.cut .t 22903 (.cut .t 22895 .leaf (.cut .d 6 (.cut .t 22899
    (.cut .t 22897 .leaf (.cut .t 22898 (.skipT 2) (.skipT 3))) .leaf) .leaf)) (.cut .t 22911 (.cut .d 6 .leaf (.cut
    .t 22907 .leaf (.cut .t 22909 (.cut .t 22908 (.skipT 2) (.skipT 31)) (.cut .t 22910 (.skipT 2) (.skipT 3)))))
    .leaf))))) .leaf) .leaf) .leaf) .leaf)) (.cut .t 24965 (.cut .c 5 .leaf (.cut .t 24384 (.cut .t 24104 .leaf
    (.cut .t 24243 (.cut .d 5 (.cut .t 24173 (.cut .c 6 (.cut .t 24138 .leaf (.cut .t 24155 .leaf (.cut .t 24164
    (.cut .t 24159 (.cut .t 24157 (.cut .t 24156 (.skipT 2) (.skipT 7)) .leaf) .leaf) .leaf))) .leaf) (.cut .c 6
    .leaf .leaf)) .leaf) (.cut .d 5 (.cut .t 24313 (.cut .c 6 .leaf (.cut .t 24278 (.cut .t 24260 .leaf (.cut .t
    24269 .leaf (.cut .c 7 (.cut .t 24273 .leaf (.cut .t 24275 .leaf (.cut .t 24276 (.skipT 2) (.cut .t 24277
    (.skipT 11) (.skipT 2))))) .leaf))) (.cut .t 24295 (.cut .t 24286 (.cut .c 7 .leaf (.cut .t 24282 .leaf (.cut .t
    24284 .leaf (.cut .t 24285 (.skipT 3) (.skipT 2))))) (.cut .c 7 .leaf (.cut .t 24290 (.cut .t 24288 (.cut .t
    24287 (.skipT 149) (.skipT 2)) .leaf) .leaf))) .leaf))) .leaf) .leaf))) (.cut .t 24671 (.cut .t 24527 (.cut .d 5
    .leaf (.cut .t 24455 (.cut .c 6 (.cut .t 24419 (.cut .t 24401 (.cut .t 24392 .leaf (.cut .d 6 (.cut .t 24396
    (.cut .t 24394 (.cut .t 24393 (.skipT 3) (.skipT 2)) .leaf) .leaf) .leaf)) (.cut .t 24410 (.cut .d 6 .leaf (.cut
    .t 24405 .leaf (.cut .t 24407 (.cut .t 24406 (.skipT 2) (.cut .e 2 .leaf .leaf)) .leaf))) .leaf)) .leaf) .leaf)
    (.cut .c 6 .leaf (.cut .t 24491 .leaf (.cut .t 24509 .leaf (.cut .t 24518 (.cut .d 6 (.cut .c 7 (.cut .t 24513
    .leaf (.cut .t 24515 .leaf (.cut .t 24516 (.skipT 2) (.cut .t 24517 (.cut .e 2 .leaf .leaf) (.skipT 2)))))
    .leaf) .leaf) (.cut .d 6 (.cut .c 7 .leaf (.cut .t 24522 .leaf (.cut .t 24524 .leaf (.cut .t 24525 (.skipT 3)
    (.cut .t 24526 (.skipT 2) (.cut .e 2 (.cut .c 8 .leaf .leaf) .leaf)))))) .leaf))))))) (.cut .d 5 .leaf (.cut .t
    24599 (.cut .c 6 .leaf (.cut .t 24563 (.cut .t 24545 (.cut .t 24536 (.cut .d 6 (.cut .c 7 .leaf (.cut .t 24531
    (.cut .t 24529 (.cut .t 24528 (.skipT 2) (.skipT 19)) .leaf) .leaf)) (.cut .c 7 (.cut .t 24531 (.cut .t 24529
    (.cut .t 24528 (.skipT 2) (.skipT 19)) (.cut .t 24530 (.skipT 2) (.skipT 3))) .leaf) .leaf)) (.cut .d 6 .leaf
    (.cut .c 7 .leaf (.cut .t 24540 (.cut .t 24538 .leaf (.cut .t 24539 (.skipT 53) (.skipT 2))) (.cut .t 24542
    (.cut .t 24541 (.skipT 11) (.skipT 2)) .leaf))))) .leaf) .leaf)) .leaf))) .leaf))) .leaf))) (.cut .d 4 (.cut .t
    23830 (.cut .t 22794 .leaf (.cut .c 5 (.cut .t 23301 (.cut .b 7 (.cut .t 23045 (.cut .t 22919 .leaf (.cut .t
    22982 .leaf (.cut .t 23013 .leaf (.cut .t 23029 .leaf (.cut .t 23037 .leaf (.cut .t 23041 (.cut .t 23039 .leaf
    (.cut .t 23040 (.skipT 2) .leaf)) (.cut .t 23043 (.cut .t 23042 (.skipT 2) (.skipT 3)) .leaf))))))) .leaf)
    .leaf) (.cut .b 7 .leaf (.cut .t 23563 .leaf (.cut .t 23696 (.cut .t 23629 .leaf (.cut .b 8 (.cut .t 23662 .leaf
    (.cut .t 23679 .leaf (.cut .t 23687 .leaf (.cut .t 23691 (.cut .t 23689 .leaf (.cut .t 23690 (.skipT 2) (.skipT
    3))) .leaf)))) .leaf)) (.cut .t 23763 (.cut .b 8 .leaf .leaf) (.cut .b 8 .leaf (.cut .t 23796 (.cut .t 23779
    .leaf (.cut .t 23787 (.cut .b 9 (.cut .t 23783 .leaf (.cut .t 23785 .leaf (.cut .t 23786 (.skipT 2) (.skipT
    3)))) .leaf) (.cut .b 9 .leaf .leaf))) (.cut .t 23813 (.cut .t 23804 (.cut .b 9 .leaf (.cut .t 23800 (.cut .t
    23798 .leaf (.cut .t 23799 (.skipT 3) (.skipT 2))) (.cut .t 23802 (.cut .t 23801 (.cut .b 10 (.cut .e 2 .leaf
    .leaf) .leaf) (.skipT 2)) (.cut .t 23803 (.skipT 13) (.skipT 2))))) .leaf) .leaf)))))))) .leaf)) (.cut .t 24965
    (.cut .c 5 .leaf (.cut .t 24384 .leaf (.cut .b 7 (.cut .t 24671 (.cut .t 24527 .leaf (.cut .t 24599 (.cut .c 6
    (.cut .t 24563 (.cut .t 24545 .leaf (.cut .t 24554 .leaf (.cut .t 24558 (.cut .t 24556 (.cut .t 24555 (.skipT 3)
    (.skipT 2)) (.cut .t 24557 (.skipT 13) (.skipT 2))) .leaf))) .leaf) .leaf) (.cut .c 6 .leaf .leaf))) (.cut .t
    24817 (.cut .t 24744 (.cut .c 6 .leaf (.cut .t 24707 (.cut .t 24689 (.cut .t 24680 .leaf (.cut .c 7 (.cut .t
    24684 (.cut .t 24682 (.cut .t 24681 (.skipT 3) (.skipT 2)) .leaf) .leaf) .leaf)) (.cut .t 24698 (.cut .c 7 .leaf
    (.cut .t 24693 (.cut .t 24691 (.cut .t 24690 (.skipT 2) (.cut .e 2 (.cut .c 8 .leaf .leaf) .leaf)) (.cut .t
    24692 (.skipT 2) (.skipT 3))) .leaf)) .leaf)) .leaf)) .leaf) .leaf)) .leaf))) (.cut .c 5 .leaf (.cut .t 25574
    (.cut .b 7 .leaf (.cut .t 25266 .leaf (.cut .t 25419 (.cut .t 25342 (.cut .c 6 (.cut .b 8 (.cut .t 25304 (.cut
    .t 25285 .leaf (.cut .t 25294 .leaf (.cut .t 25299 (.cut .t 25296 (.cut .t 25295 (.skipT 5) (.skipT 2)) .leaf)
    .leaf))) .leaf) .leaf) .leaf) (.cut .c 6 (.cut .b 8 .leaf (.cut .t 25380 .leaf (.cut .t 25399 .leaf (.cut .t
    25409 (.cut .b 9 (.cut .t 25404 (.cut .t 25401 .leaf (.cut .t 25402 (.skipT 2) (.cut .t 25403 (.skipT 7) (.skipT
    2)))) (.cut .t 25406 (.cut .t 25405 (.skipT 5) (.skipT 2)) .leaf)) .leaf) (.cut .b 9 .leaf .leaf))))) .leaf))
    (.cut .t 25496 (.cut .c 6 (.cut .b 8 .leaf (.cut .t 25457 (.cut .t 25438 (.cut .t 25428 (.cut .b 9 .leaf (.cut
    .t 25423 (.cut .t 25421 (.cut .t 25420 (.skipT 2) (.skipT 11)) (.cut .t 25422 (.skipT 2) (.cut .b 10 .leaf (.cut
    .e 2 .leaf .leaf)))) .leaf)) .leaf) .leaf) .leaf)) (.cut .b 8 (.cut .t 25457 (.cut .t 25438 (.cut .t 25428 (.cut
    .c 7 (.cut .t 25423 .leaf (.cut .t 25425 .leaf (.cut .t 25426 (.skipT 2) (.cut .t 25427 (.skipT 47) (.skipT
    2))))) .leaf) (.cut .c 7 .leaf (.cut .t 25433 .leaf (.cut .t 25435 .leaf (.cut .t 25436 (.skipT 2) (.cut .t
    25437 (.skipT 3) (.skipT 2))))))) (.cut .t 25447 (.cut .c 7 .leaf (.cut .t 25442 (.cut .t 25440 (.cut .t 25439
    (.cut .e 2 .leaf (.cut .c 8 .leaf .leaf)) (.skipT 2)) .leaf) .leaf)) .leaf)) .leaf) .leaf)) (.cut .c 6 .leaf
    (.cut .b 8 .leaf (.cut .t 25535 .leaf (.cut .t 25554 (.cut .t 25544 (.cut .b 9 (.cut .c 7 (.cut .t 25539 (.cut
    .t 25537 (.cut .t 25536 (.skipT 2) .leaf) (.cut .t 25538 (.skipT 2) (.skipT 3))) .leaf) .leaf) .leaf) (.cut .b 9
    (.cut .c 7 .leaf (.cut .t 25549 (.cut .t 25546 .leaf (.cut .t 25547 (.skipT 59) (.cut .t 25548 (.skipT 2)
    (.skipT 29)))) (.cut .t 25551 (.cut .t 25550 (.skipT 2) (.skipT 3)) .leaf))) (.cut .c 7 (.cut .t 25549 .leaf
    (.cut .t 25551 .leaf (.cut .t 25552 (.skipT 2) (.cut .t 25553 (.skipT 11) (.skipT 2))))) .leaf))) (.cut .t 25564
    (.cut .b 9 .leaf (.cut .c 7 (.cut .t 25559 (.cut .t 25556 (.cut .t 25555 (.skipT 5) (.skipT 2)) (.cut .t 25557
    (.skipT 3) .leaf)) .leaf) (.cut .t 25559 .leaf (.cut .t 25561 .leaf (.cut .t 25562 (.skipT 2) (.cut .t 25563
    (.skipT 3) (.skipT 2))))))) (.cut .b 9 .leaf (.cut .c 7 .leaf (.cut .t 25569 (.cut .t 25566 (.cut .t 25565
    (.skipT 5) (.skipT 2)) (.cut .t 25567 (.skipT 37) (.cut .t 25568 (.skipT 2) (.skipT 3)))) .leaf))))))))))))
    .leaf)))) .leaf)) (.cut .b 6 .leaf (.cut .d 4 .leaf (.cut .t 29126 (.cut .t 27593 .leaf (.cut .c 5 (.cut .t
    28339 (.cut .b 7 (.cut .t 27961 .leaf (.cut .t 28149 (.cut .d 5 (.cut .t 28055 (.cut .t 28008 (.cut .t 27984
    (.cut .t 27972 .leaf (.cut .t 27978 (.cut .t 27975 (.cut .t 27973 (.skipT 11) (.cut .t 27974 (.skipT 2) (.skipT
    3))) .leaf) .leaf)) .leaf) .leaf) .leaf) .leaf) (.cut .d 5 .leaf (.cut .t 28244 .leaf (.cut .t 28291 .leaf (.cut
    .t 28315 (.cut .t 28303 (.cut .d 6 (.cut .t 28297 (.cut .t 28294 (.cut .t 28292 (.skipT 2) (.cut .t 28293
    (.skipT 3) (.skipT 2))) .leaf) .leaf) .leaf) (.cut .d 6 .leaf (.cut .t 28309 (.cut .t 28306 .leaf (.cut .t 28307
    .leaf (.cut .t 28308 (.skipT 2) .leaf))) (.cut .t 28312 (.cut .t 28310 (.skipT 2) (.cut .t 28311 (.skipT 3)
    (.skipT 2))) .leaf)))) .leaf)))))) .leaf) (.cut .b 7 .leaf (.cut .t 28727 .leaf (.cut .t 28925 .leaf (.cut .d 5
    (.cut .t 29025 (.cut .b 8 (.cut .t 28975 (.cut .t 28950 (.cut .t 28937 (.cut .t 28931 .leaf (.cut .t 28934 .leaf
    (.cut .t 28935 (.skipT 3) (.cut .t 28936 (.skipT 2) (.skipT 19))))) .leaf) .leaf) .leaf) .leaf) (.cut .b 8 .leaf
    (.cut .t 29075 .leaf (.cut .t 29100 (.cut .t 29087 (.cut .b 9 (.cut .t 29081 (.cut .t 29078 .leaf (.cut .t 29079
    (.skipT 3) (.cut .t 29080 (.skipT 2) (.skipT 13)))) .leaf) .leaf) (.cut .b 9 .leaf (.cut .t 29093 .leaf (.cut .t
    29096 .leaf (.cut .t 29098 .leaf (.cut .b 10 (.cut .t 29099 (.skipT 7) (.skipT 2)) .leaf)))))) (.cut .t 29113
    (.cut .b 9 .leaf (.cut .t 29106 (.cut .t 29103 (.cut .t 29101 (.cut .b 10 (.cut .e 2 .leaf .leaf) .leaf) (.cut
    .b 10 .leaf (.cut .t 29102 (.skipT 2) (.skipT 3)))) (.cut .t 29104 (.skipT 2) .leaf)) .leaf)) .leaf)))))
    .leaf))))) .leaf)) (.cut .t 30839 (.cut .c 5 (.cut .t 29958 (.cut .b 7 .leaf (.cut .t 29536 (.cut .t 29330 (.cut
    .d 5 .leaf (.cut .t 29228 .leaf (.cut .b 8 (.cut .t 29279 (.cut .t 29253 .leaf (.cut .t 29266 .leaf (.cut .d 6
    (.cut .t 29272 .leaf (.cut .t 29275 .leaf (.cut .t 29277 (.cut .t 29276 (.skipT 2) (.skipT 3)) (.cut .t 29278
    (.skipT 2) (.skipT 19))))) .leaf))) (.cut .t 29304 (.cut .t 29291 (.cut .d 6 .leaf .leaf) (.cut .d 6 .leaf (.cut
    .t 29297 (.cut .t 29294 .leaf (.cut .t 29295 (.skipT 3) (.cut .t 29296 (.skipT 2) (.cut .d 7 .leaf (.cut .e 2
    .leaf .leaf))))) .leaf))) .leaf)) .leaf))) (.cut .d 5 .leaf (.cut .t 29433 (.cut .b 8 .leaf (.cut .t 29381 .leaf
    (.cut .t 29407 .leaf (.cut .t 29420 .leaf (.cut .b 9 (.cut .d 6 (.cut .t 29426 (.cut .t 29423 .leaf (.cut .t
    29424 (.skipT 2) (.cut .t 29425 (.skipT 5) (.skipT 2)))) .leaf) .leaf) .leaf))))) (.cut .b 8 .leaf (.cut .t
    29484 (.cut .t 29458 (.cut .t 29445 (.cut .b 9 (.cut .d 6 .leaf (.cut .t 29439 .leaf (.cut .t 29442 (.cut .t
    29440 (.skipT 2) (.cut .t 29441 (.skipT 59) (.skipT 2))) (.cut .t 29443 (.cut .d 7 (.cut .e 2 .leaf .leaf)
    .leaf) (.cut .t 29444 (.skipT 2) (.skipT 3)))))) (.cut .d 6 (.cut .t 29439 .leaf (.cut .t 29442 .leaf (.cut .t
    29443 .leaf (.cut .b 10 (.cut .t 29444 (.skipT 2) (.skipT 3)) .leaf)))) .leaf)) (.cut .b 9 .leaf (.cut .d 6
    (.cut .t 29451 (.cut .t 29448 (.cut .t 29446 (.skipT 2) (.cut .b 10 .leaf (.cut .t 29447 (.skipT 11) (.skipT
    2)))) (.cut .t 29449 (.skipT 7) .leaf)) .leaf) .leaf))) (.cut .t 29471 (.cut .b 9 .leaf (.cut .d 6 .leaf (.cut
    .t 29464 (.cut .t 29461 .leaf (.cut .t 29462 (.skipT 2) (.cut .b 10 (.cut .t 29463 (.skipT 3) (.skipT 2))
    .leaf))) (.cut .t 29467 (.cut .t 29465 (.skipT 5) (.cut .b 10 .leaf (.cut .t 29466 (.skipT 2) (.skipT 79))))
    (.cut .t 29469 (.cut .b 10 .leaf (.cut .t 29468 (.skipT 2) (.skipT 3))) .leaf))))) .leaf)) .leaf))))) .leaf))
    .leaf) (.cut .t 29958 .leaf (.cut .b 7 (.cut .t 30392 (.cut .t 30173 .leaf (.cut .d 5 (.cut .t 30282 (.cut .c 6
    (.cut .t 30227 .leaf (.cut .t 30254 (.cut .t 30240 (.cut .t 30233 .leaf (.cut .t 30236 .leaf (.cut .t 30238
    (.cut .t 30237 (.skipT 3) (.skipT 2)) (.cut .t 30239 (.skipT 11) (.skipT 2))))) .leaf) .leaf)) .leaf) (.cut .c 6
    .leaf .leaf)) .leaf)) (.cut .t 30614 (.cut .d 5 (.cut .t 30503 (.cut .c 6 .leaf (.cut .t 30447 (.cut .t 30419
    .leaf (.cut .t 30433 (.cut .c 7 (.cut .t 30426 .leaf (.cut .t 30429 (.cut .t 30427 .leaf (.cut .t 30428 (.skipT
    2) (.skipT 3))) .leaf)) .leaf) (.cut .c 7 .leaf (.cut .t 30440 .leaf (.cut .t 30443 (.cut .t 30441 (.skipT 3)
    (.cut .t 30442 (.skipT 2) (.skipT 7))) (.cut .t 30445 (.cut .t 30444 (.skipT 2) (.skipT 5)) .leaf)))))) .leaf))
    .leaf) (.cut .t 30503 .leaf (.cut .c 6 (.cut .t 30558 .leaf (.cut .t 30586 .leaf (.cut .t 30600 .leaf (.cut .d 6
    (.cut .t 30607 .leaf (.cut .t 30610 .leaf (.cut .t 30612 (.cut .t 30611 (.skipT 7) (.skipT 2)) .leaf)))
    .leaf)))) .leaf))) (.cut .d 5 .leaf (.cut .t 30726 (.cut .c 6 (.cut .t 30670 (.cut .t 30642 (.cut .t 30628 (.cut
    .d 6 .leaf .leaf) (.cut .d 6 .leaf (.cut .t 30635 (.cut .t 30631 (.cut .t 30629 (.skipT 109) (.cut .t 30630
    (.skipT 2) .leaf)) (.cut .t 30633 (.cut .t 30632 (.skipT 2) (.skipT 3)) .leaf)) .leaf))) .leaf) .leaf) .leaf)
    (.cut .c 6 .leaf (.cut .t 30782 .leaf (.cut .t 30810 (.cut .t 30796 .leaf (.cut .d 6 (.cut .c 7 (.cut .t 30803
    .leaf (.cut .t 30806 (.cut .t 30804 (.skipT 2) (.cut .t 30805 (.skipT 5) (.skipT 2))) .leaf)) .leaf) .leaf))
    (.cut .t 30824 (.cut .d 6 (.cut .c 7 .leaf (.cut .t 30817 .leaf (.cut .t 30820 (.cut .t 30818 (.skipT 2) (.cut
    .t 30819 (.skipT 3) (.skipT 2))) (.cut .t 30822 (.cut .t 30821 (.skipT 7) (.skipT 2)) .leaf)))) .leaf) (.cut .d
    6 .leaf (.cut .c 7 (.cut .t 30831 (.cut .t 30827 (.cut .t 30825 (.skipT 3) (.cut .t 30826 (.skipT 2) (.skipT
    29))) .leaf) .leaf) .leaf)))))))))) .leaf))) (.cut .c 5 .leaf (.cut .t 31773 (.cut .b 7 (.cut .t 31299 (.cut .t
    31067 (.cut .d 5 .leaf (.cut .t 30953 (.cut .c 6 .leaf (.cut .t 30896 (.cut .t 30867 (.cut .t 30853 (.cut .d 6
    .leaf (.cut .c 7 .leaf (.cut .t 30846 (.cut .t 30842 (.cut .t 30840 (.skipT 2) (.cut .t 30841 (.cut .c 8 (.cut
    .d 7 (.cut .e 2 .leaf .leaf) .leaf) .leaf) (.skipT 2))) (.cut .t 30844 (.cut .t 30843 (.skipT 3) (.skipT 2))
    .leaf)) .leaf))) .leaf) .leaf) .leaf)) .leaf)) .leaf) .leaf) (.cut .t 31299 .leaf (.cut .t 31534 (.cut .d 5
    (.cut .t 31416 (.cut .c 6 (.cut .b 8 (.cut .t 31357 .leaf (.cut .t 31386 (.cut .t 31371 (.cut .t 31364 .leaf
    (.cut .t 31367 (.cut .t 31365 (.skipT 3) (.cut .t 31366 (.skipT 2) (.skipT 7))) .leaf)) .leaf) .leaf)) .leaf)
    .leaf) (.cut .c 6 (.cut .b 8 .leaf (.cut .t 31475 .leaf (.cut .t 31504 .leaf (.cut .t 31519 .leaf (.cut .b 9
    (.cut .t 31526 .leaf (.cut .t 31530 .leaf (.cut .t 31532 .leaf (.cut .t 31533 (.skipT 3) (.skipT 2)))))
    .leaf))))) .leaf)) .leaf) (.cut .d 5 (.cut .t 31653 (.cut .c 6 (.cut .b 8 .leaf (.cut .t 31593 (.cut .t 31563
    (.cut .t 31548 (.cut .b 9 (.cut .t 31541 (.cut .t 31537 (.cut .t 31535 (.skipT 5) .leaf) .leaf) .leaf) .leaf)
    (.cut .b 9 .leaf (.cut .t 31555 .leaf (.cut .t 31559 (.cut .t 31557 .leaf (.cut .b 10 (.cut .t 31558 (.skipT 2)
    (.skipT 11)) .leaf)) (.cut .t 31561 (.cut .b 10 .leaf .leaf) (.cut .b 10 .leaf (.cut .t 31562 (.skipT 2) (.skipT
    3)))))))) .leaf) .leaf)) (.cut .b 8 (.cut .t 31593 (.cut .t 31563 .leaf (.cut .t 31578 (.cut .c 7 (.cut .t 31570
    (.cut .t 31566 .leaf (.cut .t 31568 .leaf (.cut .t 31569 (.skipT 3) (.skipT 2)))) (.cut .t 31574 (.cut .t 31572
    (.cut .t 31571 (.skipT 131) (.skipT 2)) .leaf) .leaf)) .leaf) (.cut .c 7 .leaf (.cut .t 31585 .leaf (.cut .t
    31589 (.cut .t 31587 (.cut .t 31586 (.skipT 2) (.skipT 3)) (.cut .t 31588 (.skipT 2) (.skipT 31))) .leaf)))))
    .leaf) .leaf)) (.cut .c 6 .leaf (.cut .b 8 .leaf (.cut .t 31713 .leaf (.cut .t 31743 (.cut .t 31728 .leaf (.cut
    .b 9 (.cut .c 7 (.cut .t 31735 .leaf (.cut .t 31739 .leaf (.cut .t 31741 (.cut .t 31740 (.skipT 2) (.cut .e 2
    .leaf .leaf)) .leaf))) .leaf) .leaf)) (.cut .t 31758 (.cut .b 9 (.cut .c 7 .leaf (.cut .t 31750 .leaf (.cut .t
    31754 .leaf (.cut .t 31756 (.cut .t 31755 (.skipT 3) (.skipT 2)) (.cut .t 31757 (.skipT 11) (.skipT 2))))))
    .leaf) (.cut .b 9 (.cut .c 7 .leaf (.cut .t 31765 (.cut .t 31761 (.cut .t 31759 (.skipT 7) .leaf) .leaf) .leaf))
    (.cut .c 7 (.cut .t 31765 (.cut .t 31761 .leaf (.cut .t 31763 .leaf (.cut .b 10 (.cut .t 31764 (.skipT 2)
    (.skipT 5)) .leaf))) (.cut .t 31769 (.cut .t 31767 (.cut .b 10 (.cut .t 31766 (.skipT 2) (.skipT 3)) .leaf)
    (.cut .b 10 .leaf (.cut .t 31768 (.skipT 2) (.cut .e 2 (.cut .b 11 .leaf .leaf) .leaf)))) (.cut .t 31771 (.cut
    .b 10 .leaf (.cut .t 31770 (.skipT 2) .leaf)) .leaf))) .leaf)))))))) (.cut .t 31653 .leaf (.cut .c 6 (.cut .b 8
    (.cut .t 31713 .leaf (.cut .t 31743 .leaf (.cut .t 31758 .leaf (.cut .d 6 (.cut .t 31765 .leaf (.cut .t 31769
    (.cut .t 31767 .leaf (.cut .t 31768 (.skipT 2) (.cut .e 2 .leaf .leaf))) .leaf)) .leaf)))) .leaf) .leaf))))))
    (.cut .b 7 .leaf (.cut .t 32262 (.cut .t 32016 (.cut .d 5 (.cut .t 31894 (.cut .c 6 .leaf (.cut .b 8 .leaf (.cut
    .t 31833 (.cut .t 31803 (.cut .t 31788 (.cut .b 9 .leaf (.cut .c 7 .leaf (.cut .t 31780 .leaf (.cut .t 31784
    (.cut .t 31782 (.cut .b 10 (.cut .t 31781 (.skipT 61) (.skipT 2)) .leaf) (.cut .b 10 (.cut .t 31783 (.skipT 37)
    (.skipT 2)) (.cut .t 31783 (.skipT 37) (.skipT 2)))) (.cut .t 31786 (.cut .b 10 .leaf (.cut .t 31785 (.skipT 3)
    (.skipT 2))) (.cut .b 10 .leaf (.cut .t 31787 (.skipT 7) (.skipT 2)))))))) .leaf) .leaf) .leaf))) .leaf) (.cut
    .t 31894 (.cut .c 6 (.cut .b 8 (.cut .t 31833 (.cut .t 31803 (.cut .t 31788 (.cut .d 6 .leaf .leaf) (.cut .d 6
    .leaf (.cut .t 31795 (.cut .t 31791 (.cut .t 31789 (.skipT 83) (.cut .t 31790 (.skipT 2) (.skipT 3))) .leaf)
    .leaf))) .leaf) .leaf) .leaf) .leaf) (.cut .c 6 (.cut .b 8 .leaf (.cut .t 31955 (.cut .t 31924 .leaf (.cut .t
    31939 .leaf (.cut .b 9 (.cut .d 6 (.cut .t 31947 (.cut .t 31943 (.cut .t 31941 (.cut .t 31940 (.skipT 2) (.skipT
    3)) .leaf) .leaf) .leaf) .leaf) .leaf))) (.cut .t 31985 (.cut .t 31970 (.cut .b 9 (.cut .d 6 .leaf (.cut .t
    31962 (.cut .t 31958 .leaf (.cut .t 31960 .leaf (.cut .t 31961 (.skipT 31) (.skipT 2)))) (.cut .t 31966 (.cut .t
    31964 (.cut .t 31963 (.cut .d 7 (.cut .e 2 .leaf .leaf) .leaf) (.skipT 2)) .leaf) .leaf))) (.cut .d 6 (.cut .t
    31962 .leaf (.cut .t 31966 (.cut .t 31964 .leaf (.cut .b 10 (.cut .t 31965 (.skipT 3) (.skipT 2)) .leaf)) (.cut
    .t 31968 (.cut .b 10 .leaf (.cut .t 31967 (.skipT 13) (.skipT 2))) (.cut .b 10 .leaf (.cut .t 31969 (.skipT 7)
    (.skipT 2)))))) .leaf)) (.cut .b 9 .leaf (.cut .d 6 .leaf .leaf))) (.cut .t 32000 (.cut .b 9 .leaf (.cut .d 6
    .leaf (.cut .t 31992 (.cut .t 31988 (.cut .b 10 (.cut .t 31986 (.skipT 2) (.cut .t 31987 (.skipT 29) (.skipT
    2))) .leaf) (.cut .t 31990 (.cut .b 10 (.cut .t 31989 (.skipT 3) (.skipT 2)) (.cut .t 31989 (.skipT 3) (.skipT
    2))) (.cut .b 10 .leaf (.cut .t 31991 (.cut .d 7 (.cut .e 2 (.cut .b 11 .leaf (.cut .b 12 .leaf .leaf)) .leaf)
    .leaf) (.skipT 2))))) (.cut .t 31996 (.cut .t 31994 (.cut .b 10 .leaf (.cut .t 31993 (.skipT 13) (.skipT 2)))
    .leaf) .leaf)))) .leaf)))) (.cut .b 8 (.cut .t 31955 .leaf (.cut .t 31985 (.cut .t 31970 .leaf (.cut .d 6 (.cut
    .c 7 (.cut .t 31977 (.cut .t 31973 .leaf (.cut .t 31975 .leaf (.cut .t 31976 (.skipT 2) (.skipT 3)))) (.cut .t
    31981 (.cut .t 31979 (.cut .t 31978 (.skipT 2) (.skipT 113)) .leaf) .leaf)) .leaf) .leaf)) (.cut .t 32000 (.cut
    .d 6 (.cut .c 7 .leaf (.cut .t 31992 .leaf (.cut .t 31996 (.cut .t 31994 (.cut .t 31993 (.skipT 13) (.skipT 2))
    (.cut .t 31995 (.skipT 3) (.skipT 2))) .leaf))) (.cut .c 7 (.cut .t 31992 .leaf (.cut .t 31996 .leaf (.cut .t
    31998 (.cut .t 31997 (.skipT 7) (.skipT 2)) (.cut .t 31999 (.skipT 11) (.skipT 2))))) .leaf)) (.cut .d 6 .leaf
    (.cut .c 7 (.cut .t 32008 (.cut .t 32004 (.cut .t 32002 (.cut .t 32001 (.skipT 3) (.skipT 2)) .leaf) .leaf)
    .leaf) (.cut .t 32008 .leaf (.cut .t 32012 .leaf (.cut .t 32014 .leaf (.cut .t 32015 (.skipT 5) (.skipT
    2)))))))))) .leaf)))) (.cut .d 5 .leaf (.cut .t 32139 (.cut .c 6 .leaf (.cut .b 8 (.cut .t 32077 (.cut .t 32046
    (.cut .t 32031 (.cut .d 6 .leaf (.cut .c 7 .leaf (.cut .t 32023 (.cut .t 32019 (.cut .t 32017 (.skipT 101) (.cut
    .t 32018 (.skipT 2) (.skipT 3))) .leaf) .leaf))) .leaf) .leaf) .leaf) .leaf)) (.cut .c 6 .leaf (.cut .b 8 .leaf
    (.cut .t 32200 (.cut .t 32169 (.cut .t 32154 (.cut .b 9 (.cut .d 6 (.cut .c 7 (.cut .t 32146 .leaf (.cut .t
    32150 .leaf (.cut .t 32152 (.cut .t 32151 (.skipT 3) (.skipT 2)) .leaf))) .leaf) .leaf) .leaf) (.cut .b 9 (.cut
    .d 6 (.cut .c 7 .leaf (.cut .t 32161 .leaf (.cut .t 32165 .leaf (.cut .t 32167 .leaf (.cut .t 32168 (.skipT 2)
    (.skipT 3)))))) .leaf) .leaf)) (.cut .t 32184 (.cut .b 9 (.cut .d 6 (.cut .c 7 .leaf (.cut .t 32176 (.cut .t
    32172 (.cut .t 32170 (.skipT 2) .leaf) .leaf) .leaf)) (.cut .c 7 (.cut .t 32176 (.cut .t 32172 .leaf (.cut .t
    32174 (.cut .t 32173 .leaf (.skipT 2)) (.cut .t 32175 (.skipT 3) (.skipT 2)))) .leaf) .leaf)) (.cut .d 6 (.cut
    .c 7 (.cut .t 32176 .leaf (.cut .t 32180 (.cut .t 32178 (.cut .b 10 (.cut .t 32177 (.skipT 23) (.skipT 2))
    .leaf) (.cut .b 10 .leaf (.cut .t 32179 (.skipT 7) (.skipT 2)))) (.cut .t 32182 (.cut .b 10 .leaf (.cut .t 32181
    (.skipT 3) (.skipT 2))) .leaf))) .leaf) .leaf)) (.cut .b 9 (.cut .d 6 .leaf (.cut .c 7 .leaf (.cut .t 32192
    (.cut .t 32188 .leaf (.cut .t 32190 (.cut .t 32189 .leaf (.skipT 2)) (.cut .t 32191 (.cut .c 8 (.cut .d 7 (.cut
    .e 2 .leaf .leaf) .leaf) .leaf) (.skipT 2)))) (.cut .t 32196 (.cut .t 32194 (.cut .t 32193 (.skipT 3) (.skipT
    2)) .leaf) .leaf)))) (.cut .d 6 (.cut .c 7 .leaf (.cut .t 32192 .leaf (.cut .t 32196 (.cut .t 32194 (.cut .b 10
    (.cut .t 32193 (.skipT 3) (.skipT 2)) .leaf) (.cut .b 10 (.cut .t 32195 (.skipT 5) (.skipT 2)) .leaf)) (.cut .t
    32198 (.cut .b 10 .leaf (.cut .t 32197 (.skipT 11) (.skipT 2))) (.cut .b 10 .leaf (.cut .t 32199 (.skipT 3)
    (.skipT 2))))))) (.cut .c 7 (.cut .t 32192 .leaf (.cut .t 32196 .leaf (.cut .t 32198 .leaf (.cut .b 10 (.cut .t
    32199 (.skipT 3) (.skipT 2)) .leaf)))) .leaf))))) (.cut .t 32231 (.cut .t 32215 (.cut .b 9 .leaf (.cut .d 6
    .leaf (.cut .c 7 (.cut .t 32207 (.cut .t 32203 (.cut .b 10 (.cut .t 32201 (.skipT 13) .leaf) (.cut .t 32201
    (.skipT 13) (.cut .t 32202 (.skipT 2) (.cut .d 7 (.cut .e 2 (.cut .b 11 .leaf .leaf) .leaf) .leaf)))) (.cut .t
    32205 (.cut .b 10 .leaf (.cut .t 32204 (.skipT 2) (.skipT 3))) .leaf)) .leaf) (.cut .t 32207 .leaf (.cut .t
    32211 .leaf (.cut .t 32213 .leaf (.cut .b 10 (.cut .t 32214 (.skipT 2) (.skipT 5)) .leaf))))))) (.cut .b 9 .leaf
    (.cut .d 6 .leaf (.cut .c 7 .leaf (.cut .t 32223 (.cut .t 32219 (.cut .t 32217 (.cut .b 10 (.cut .t 32216
    (.skipT 2) (.skipT 3)) .leaf) (.cut .b 10 (.cut .t 32218 (.skipT 2) (.skipT 11)) (.cut .t 32218 (.skipT 2)
    (.skipT 11)))) (.cut .t 32221 (.cut .b 10 .leaf (.cut .t 32220 (.skipT 2) (.skipT 7))) (.cut .b 10 .leaf (.cut
    .t 32222 (.skipT 2) (.skipT 3))))) .leaf))))) .leaf))))))) .leaf))))))))))) .leaf)))))))) (.cut .c 3 (.cut .t
    4094 (.cut .b 4 (.cut .t 2729 (.cut .a 8 .leaf (.cut .d 3 .leaf (.cut .t 2339 (.cut .a 9 (.cut .t 2183 (.cut .t
    2112 .leaf (.cut .t 2147 .leaf (.cut .d 4 (.cut .t 2165 (.cut .t 2156 .leaf (.cut .t 2160 (.cut .t 2158 (.cut .t
    2157 (.skipT 3) (.skipT 2)) (.cut .t 2159 (.skipT 17) (.skipT 2))) .leaf)) .leaf) .leaf))) (.cut .t 2258 (.cut
    .t 2220 (.cut .d 4 .leaf (.cut .t 2201 (.cut .t 2192 .leaf (.cut .t 2196 (.cut .t 2194 (.cut .t 2193 (.skipT 3)
    (.skipT 2)) (.cut .t 2195 (.skipT 5) (.skipT 2))) (.cut .t 2198 (.cut .t 2197 (.skipT 13) (.skipT 2)) .leaf)))
    .leaf)) .leaf) .leaf)) .leaf) (.cut .a 9 .leaf (.cut .t 2519 (.cut .t 2426 (.cut .a 10 (.cut .t 2382 .leaf (.cut
    .d 4 (.cut .t 2404 (.cut .t 2393 (.cut .t 2387 .leaf (.cut .t 2390 .leaf (.cut .t 2391 (.skipT 3) (.cut .t 2392
    (.skipT 2) .leaf)))) .leaf) .leaf) .leaf)) .leaf) (.cut .a 10 (.cut .t 2472 (.cut .d 4 .leaf (.cut .t 2449 (.cut
    .t 2437 (.cut .t 2431 .leaf (.cut .t 2434 .leaf (.cut .t 2435 (.skipT 5) (.cut .t 2436 (.skipT 2) (.cut .d 5
    .leaf .leaf))))) (.cut .t 2443 (.cut .t 2440 (.cut .t 2438 (.skipT 2) (.cut .t 2439 (.skipT 3) (.skipT 2)))
    .leaf) .leaf)) .leaf)) .leaf) (.cut .t 2472 .leaf (.cut .d 4 (.cut .t 2495 (.cut .a 11 (.cut .t 2483 (.cut .t
    2477 .leaf (.cut .t 2480 (.cut .t 2478 (.skipT 2) (.cut .t 2479 (.skipT 37) (.skipT 2))) (.cut .t 2481 (.skipT
    3) .leaf))) .leaf) .leaf) (.cut .a 11 .leaf (.cut .t 2507 .leaf (.cut .a 12 (.cut .t 2513 (.cut .t 2510 .leaf
    (.cut .t 2511 (.skipT 3) (.cut .t 2512 (.skipT 2) (.skipT 7)))) .leaf) .leaf)))) .leaf)))) (.cut .t 2620 (.cut
    .a 10 .leaf (.cut .t 2569 (.cut .d 4 (.cut .t 2544 (.cut .a 11 .leaf (.cut .t 2531 (.cut .a 12 .leaf (.cut .t
    2525 (.cut .t 2522 (.cut .a 13 (.cut .t 2520 (.skipT 2) (.cut .t 2521 .leaf (.skipT 2))) .leaf) (.cut .a 13
    (.cut .t 2523 (.skipT 3) .leaf) .leaf)) (.cut .t 2528 (.cut .a 13 .leaf (.cut .t 2526 (.skipT 2) (.cut .t 2527
    (.skipT 7) (.skipT 2)))) .leaf))) .leaf)) .leaf) (.cut .t 2544 (.cut .a 11 (.cut .t 2531 (.cut .t 2525 .leaf
    (.cut .t 2528 (.cut .t 2526 (.skipT 2) (.cut .t 2527 (.skipT 7) (.skipT 2))) (.cut .t 2529 (.skipT 3) (.cut .t
    2530 (.skipT 2) (.cut .d 5 .leaf .leaf))))) (.cut .t 2537 (.cut .t 2534 (.cut .t 2532 (.skipT 2) .leaf) .leaf)
    .leaf)) .leaf) (.cut .a 11 .leaf (.cut .t 2556 .leaf (.cut .a 12 (.cut .t 2562 (.cut .t 2559 .leaf (.cut .t 2560
    (.skipT 2) (.cut .t 2561 (.skipT 13) (.skipT 2)))) (.cut .t 2565 (.cut .t 2563 (.skipT 11) (.cut .t 2564 (.skipT
    2) (.skipT 3))) .leaf)) .leaf))))) (.cut .d 4 .leaf (.cut .t 2594 (.cut .a 11 .leaf (.cut .t 2581 (.cut .a 12
    .leaf (.cut .t 2575 (.cut .t 2572 (.cut .a 13 (.cut .t 2570 (.skipT 2) (.cut .t 2571 (.skipT 3) (.skipT 2)))
    .leaf) (.cut .a 13 (.cut .t 2573 (.skipT 31) (.cut .t 2574 (.skipT 2) (.skipT 5))) (.cut .t 2573 (.skipT 31)
    (.cut .t 2574 (.skipT 2) (.skipT 5))))) (.cut .t 2578 (.cut .a 13 .leaf (.cut .t 2576 (.skipT 2) (.cut .t 2577
    (.skipT 3) (.skipT 2)))) (.cut .a 13 .leaf (.cut .t 2579 (.cut .d 5 .leaf (.cut .a 14 (.cut .e 2 .leaf .leaf)
    .leaf)) (.cut .t 2580 (.skipT 2) (.skipT 29))))))) .leaf)) .leaf)))) .leaf)))))) .leaf) (.cut .t 2729 .leaf
    (.cut .a 8 (.cut .d 3 (.cut .t 3275 (.cut .b 5 (.cut .t 2977 (.cut .t 2848 .leaf (.cut .t 2911 .leaf (.cut .t
    2944 .leaf (.cut .t 2960 .leaf (.cut .t 2968 .leaf (.cut .t 2972 .leaf (.cut .t 2974 (.cut .t 2973 (.skipT 3)
    (.skipT 2)) .leaf))))))) .leaf) .leaf) (.cut .b 5 .leaf (.cut .t 3639 (.cut .t 3447 .leaf (.cut .t 3540 .leaf
    (.cut .b 6 (.cut .t 3589 .leaf (.cut .t 3614 (.cut .t 3601 (.cut .t 3595 .leaf (.cut .t 3598 (.cut .t 3596
    (.skipT 2) (.cut .t 3597 (.skipT 3) (.skipT 2))) .leaf)) .leaf) .leaf)) .leaf))) (.cut .t 3853 (.cut .t 3743
    (.cut .b 6 .leaf (.cut .t 3690 .leaf (.cut .t 3716 (.cut .t 3703 .leaf (.cut .b 7 (.cut .t 3709 (.cut .t 3706
    .leaf (.cut .t 3707 (.skipT 11) (.cut .t 3708 (.skipT 2) (.cut .e 2 .leaf .leaf)))) .leaf) .leaf)) (.cut .t 3729
    (.cut .b 7 .leaf (.cut .t 3722 .leaf (.cut .t 3725 (.cut .t 3723 (.skipT 3) (.cut .t 3724 (.skipT 2) (.skipT
    5))) (.cut .t 3727 (.cut .t 3726 (.skipT 2) (.cut .b 8 .leaf .leaf)) (.cut .t 3728 (.skipT 2) (.skipT 3))))))
    .leaf)))) .leaf) .leaf)))) .leaf) .leaf))) (.cut .b 4 .leaf (.cut .t 8190 (.cut .a 8 (.cut .d 3 .leaf (.cut .t
    5460 (.cut .b 5 (.cut .t 4680 .leaf (.cut .t 5040 .leaf (.cut .t 5242 (.cut .d 4 (.cut .t 5139 .leaf (.cut .t
    5190 .leaf (.cut .t 5216 .leaf (.cut .t 5229 .leaf (.cut .t 5235 .leaf (.cut .t 5238 .leaf (.cut .t 5240 (.cut
    .t 5239 (.skipT 13) (.skipT 2)) .leaf))))))) .leaf) (.cut .d 4 .leaf (.cut .t 5349 .leaf (.cut .t 5404 .leaf
    (.cut .t 5432 .leaf (.cut .t 5446 .leaf (.cut .t 5453 .leaf (.cut .d 5 (.cut .t 5456 .leaf (.cut .t 5458 (.cut
    .t 5457 (.skipT 3) (.skipT 2)) (.cut .t 5459 (.skipT 53) (.skipT 2)))) .leaf)))))))))) .leaf) (.cut .b 5 (.cut
    .t 6552 (.cut .t 5956 (.cut .t 5697 (.cut .d 4 .leaf (.cut .t 5576 (.cut .t 5517 (.cut .t 5488 (.cut .t 5474
    (.cut .t 5467 (.cut .d 5 .leaf .leaf) (.cut .d 5 .leaf (.cut .t 5470 (.cut .t 5468 (.skipT 2) (.cut .t 5469
    (.skipT 3) (.skipT 2))) (.cut .t 5472 (.cut .t 5471 (.cut .e 2 (.cut .d 6 .leaf .leaf) .leaf) (.skipT 2))
    .leaf)))) .leaf) .leaf) .leaf) .leaf)) .leaf) .leaf) .leaf) (.cut .t 6552 .leaf (.cut .t 7280 .leaf (.cut .t
    7708 (.cut .b 6 (.cut .d 4 (.cut .t 7488 .leaf (.cut .t 7596 (.cut .t 7542 .leaf (.cut .t 7569 (.cut .t 7555
    (.cut .t 7548 (.cut .t 7545 (.cut .t 7543 (.skipT 19) (.cut .t 7544 (.skipT 2) (.skipT 3))) .leaf) .leaf) .leaf)
    .leaf)) .leaf)) .leaf) .leaf) (.cut .b 6 (.cut .d 4 .leaf (.cut .t 7942 .leaf (.cut .t 8064 (.cut .t 8003 .leaf
    (.cut .t 8033 (.cut .t 8018 (.cut .d 5 (.cut .t 8010 (.cut .t 8006 (.cut .t 8004 (.skipT 2) (.cut .t 8005
    (.skipT 5) (.skipT 2))) (.cut .t 8008 (.cut .t 8007 (.skipT 3) (.skipT 2)) .leaf)) .leaf) .leaf) (.cut .d 5
    .leaf (.cut .t 8025 .leaf (.cut .t 8029 .leaf (.cut .t 8031 .leaf (.cut .t 8032 (.skipT 2) (.skipT 29)))))))
    (.cut .t 8048 (.cut .d 5 .leaf (.cut .t 8040 (.cut .t 8036 (.cut .t 8034 (.skipT 2) .leaf) .leaf) .leaf))
    .leaf))) .leaf))) (.cut .d 4 (.cut .t 7942 .leaf (.cut .t 8064 (.cut .t 8003 .leaf (.cut .b 7 (.cut .t 8033
    .leaf (.cut .t 8048 .leaf (.cut .t 8056 (.cut .t 8052 (.cut .t 8050 (.cut .t 8049 (.skipT 3) (.skipT 2)) (.cut
    .t 8051 (.skipT 83) (.skipT 2))) .leaf) .leaf))) .leaf)) (.cut .t 8127 (.cut .b 7 .leaf (.cut .t 8095 .leaf
    (.cut .t 8111 .leaf (.cut .t 8119 .leaf (.cut .b 8 (.cut .t 8123 .leaf (.cut .t 8125 .leaf (.cut .t 8126 (.skipT
    2) (.skipT 3)))) .leaf))))) (.cut .b 7 .leaf (.cut .t 8158 (.cut .t 8142 (.cut .t 8134 (.cut .b 8 (.cut .t 8130
    (.cut .t 8128 (.skipT 2) .leaf) .leaf) .leaf) (.cut .b 8 .leaf (.cut .t 8138 .leaf (.cut .t 8140 (.cut .t 8139
    (.skipT 3) (.skipT 2)) (.cut .t 8141 (.skipT 7) (.skipT 2)))))) .leaf) .leaf))))) .leaf)))))))) (.cut .d 3 (.cut
    .t 5460 (.cut .b 5 (.cut .a 9 (.cut .t 4680 .leaf (.cut .t 5040 (.cut .t 4853 .leaf (.cut .t 4945 .leaf (.cut .t
    4992 (.cut .t 4968 .leaf (.cut .t 4980 .leaf (.cut .t 4986 (.cut .t 4983 (.cut .t 4981 (.skipT 17) (.cut .t 4982
    (.skipT 2) (.skipT 3))) .leaf) .leaf))) .leaf))) .leaf)) .leaf) .leaf) (.cut .b 5 (.cut .a 9 .leaf (.cut .t 6552
    (.cut .t 5956 .leaf (.cut .a 10 (.cut .t 6240 .leaf (.cut .t 6392 .leaf (.cut .t 6471 (.cut .t 6431 (.cut .t
    6411 .leaf (.cut .t 6421 .leaf (.cut .t 6426 .leaf (.cut .t 6428 (.cut .t 6427 .leaf (.skipT 2)) .leaf))))
    .leaf) .leaf))) .leaf)) (.cut .t 7280 (.cut .a 10 .leaf (.cut .t 6897 .leaf (.cut .t 7083 .leaf (.cut .a 11
    (.cut .t 7180 (.cut .t 7131 (.cut .t 7107 .leaf (.cut .t 7119 (.cut .t 7113 .leaf (.cut .t 7116 (.cut .t 7114
    (.skipT 2) (.cut .t 7115 (.skipT 5) (.skipT 2))) .leaf)) .leaf)) .leaf) .leaf) .leaf)))) (.cut .a 10 .leaf (.cut
    .t 7708 (.cut .t 7488 (.cut .a 11 .leaf (.cut .t 7383 (.cut .a 12 (.cut .t 7331 .leaf (.cut .t 7357 .leaf (.cut
    .t 7370 .leaf (.cut .t 7376 .leaf (.cut .t 7379 (.cut .t 7377 (.skipT 3) (.cut .t 7378 (.skipT 2) (.skipT 47)))
    (.cut .t 7381 (.cut .t 7380 (.skipT 2) (.skipT 11)) .leaf)))))) .leaf) (.cut .a 12 .leaf (.cut .t 7435 .leaf
    (.cut .t 7461 .leaf (.cut .a 13 (.cut .t 7474 (.cut .t 7467 .leaf (.cut .t 7470 .leaf (.cut .t 7472 (.cut .t
    7471 (.skipT 31) (.skipT 2)) .leaf))) .leaf) .leaf)))))) (.cut .a 11 .leaf (.cut .t 7596 (.cut .a 12 .leaf (.cut
    .t 7542 (.cut .t 7515 (.cut .a 13 .leaf (.cut .t 7501 .leaf (.cut .a 14 (.cut .t 7508 (.cut .t 7504 (.cut .t
    7502 (.skipT 2) (.cut .t 7503 (.skipT 3) (.skipT 2))) .leaf) .leaf) (.cut .t 7508 .leaf (.cut .t 7511 .leaf
    (.cut .a 15 (.cut .t 7513 (.cut .t 7512 (.skipT 2) (.skipT 11)) (.cut .t 7514 (.skipT 2) (.skipT 3)))
    .leaf)))))) (.cut .a 13 .leaf (.cut .t 7528 (.cut .a 14 .leaf (.cut .t 7521 (.cut .t 7518 (.cut .a 15 .leaf
    (.cut .t 7516 (.skipT 2) (.cut .t 7517 (.cut .a 16 (.cut .e 2 .leaf .leaf) .leaf) (.skipT 2)))) (.cut .a 15
    .leaf (.cut .t 7519 (.skipT 73) .leaf))) .leaf)) .leaf))) .leaf)) .leaf))) .leaf))))) (.cut .a 9 (.cut .t 6552
    .leaf (.cut .t 7280 (.cut .t 6897 .leaf (.cut .b 6 (.cut .t 7083 (.cut .t 6989 .leaf (.cut .t 7036 (.cut .t 7012
    .leaf (.cut .t 7024 (.cut .t 7018 .leaf (.cut .t 7021 (.cut .t 7019 .leaf (.cut .t 7020 (.skipT 2) (.skipT 7)))
    .leaf)) .leaf)) .leaf)) .leaf) .leaf)) (.cut .t 7708 (.cut .b 6 .leaf (.cut .t 7488 (.cut .t 7383 .leaf (.cut .t
    7435 .leaf (.cut .b 7 (.cut .t 7461 (.cut .t 7448 .leaf (.cut .t 7454 .leaf (.cut .t 7457 (.cut .t 7455 (.skipT
    3) (.cut .t 7456 (.skipT 2) .leaf)) .leaf))) .leaf) .leaf))) (.cut .t 7596 (.cut .t 7542 (.cut .b 7 .leaf (.cut
    .t 7515 .leaf (.cut .t 7528 (.cut .t 7521 .leaf (.cut .b 8 (.cut .t 7524 (.cut .t 7522 (.skipT 2) (.cut .t 7523
    (.cut .e 2 .leaf .leaf) (.skipT 2))) .leaf) .leaf)) (.cut .t 7535 (.cut .b 8 .leaf (.cut .t 7531 (.cut .t 7529
    .leaf (.cut .t 7530 (.skipT 2) (.skipT 17))) (.cut .t 7533 (.cut .t 7532 (.skipT 2) (.skipT 3)) (.cut .t 7534
    (.skipT 2) (.skipT 5))))) .leaf)))) .leaf) .leaf))) .leaf))) .leaf))) .leaf)) (.cut .a 8 (.cut .d 3 .leaf (.cut
    .t 16382 (.cut .b 5 .leaf (.cut .t 10921 (.cut .t 9361 (.cut .t 8737 (.cut .b 6 .leaf (.cut .d 4 .leaf (.cut .t
    8455 .leaf (.cut .t 8594 (.cut .t 8524 .leaf (.cut .b 7 (.cut .t 8559 .leaf (.cut .t 8576 .leaf (.cut .d 5 (.cut
    .t 8585 (.cut .t 8580 (.cut .t 8578 (.cut .t 8577 (.skipT 3) (.skipT 2)) (.cut .t 8579 (.skipT 23) (.skipT 2)))
    .leaf) .leaf) .leaf))) .leaf)) (.cut .t 8665 (.cut .b 7 (.cut .t 8629 (.cut .t 8611 (.cut .d 5 .leaf (.cut .t
    8602 .leaf (.cut .t 8606 .leaf (.cut .t 8608 (.cut .t 8607 (.skipT 3) (.skipT 2)) (.cut .t 8609 (.cut .d 6 (.cut
    .e 2 .leaf .leaf) .leaf) (.cut .t 8610 (.skipT 2) (.skipT 79))))))) .leaf) .leaf) .leaf) (.cut .b 7 .leaf (.cut
    .t 8701 (.cut .t 8683 (.cut .d 5 (.cut .t 8674 (.cut .b 8 (.cut .t 8669 (.cut .t 8667 (.cut .t 8666 (.skipT 2)
    (.skipT 3)) .leaf) .leaf) .leaf) (.cut .b 8 .leaf (.cut .t 8678 .leaf (.cut .t 8680 (.cut .t 8679 (.skipT 3)
    (.skipT 2)) (.cut .t 8681 (.cut .b 9 .leaf .leaf) (.cut .t 8682 (.skipT 2) (.skipT 19))))))) .leaf) (.cut .d 5
    .leaf (.cut .t 8692 .leaf (.cut .b 8 (.cut .t 8696 .leaf (.cut .t 8698 (.cut .t 8697 (.skipT 3) (.skipT 2))
    (.cut .t 8699 (.cut .d 6 .leaf (.cut .e 2 (.cut .d 7 .leaf .leaf) .leaf)) (.cut .t 8700 (.skipT 2) (.skipT
    7))))) .leaf)))) (.cut .t 8719 (.cut .d 5 .leaf (.cut .t 8710 (.cut .b 8 .leaf (.cut .t 8705 .leaf (.cut .t 8707
    .leaf (.cut .t 8708 (.skipT 2) (.cut .t 8709 (.skipT 3) (.skipT 2)))))) (.cut .b 8 .leaf (.cut .t 8714 (.cut .t
    8712 (.cut .t 8711 (.skipT 31) (.skipT 2)) (.cut .t 8713 (.cut .b 9 .leaf (.cut .d 6 (.cut .e 2 .leaf .leaf)
    .leaf)) (.skipT 2))) (.cut .t 8716 (.cut .t 8715 (.skipT 3) (.skipT 2)) .leaf))))) .leaf)))))))) .leaf) .leaf)
    .leaf)) .leaf)) (.cut .d 3 (.cut .t 16382 (.cut .b 5 .leaf (.cut .a 9 .leaf (.cut .t 10921 (.cut .t 9361 .leaf
    (.cut .a 10 (.cut .t 10081 .leaf (.cut .b 6 (.cut .t 10484 (.cut .t 10279 (.cut .t 10179 .leaf (.cut .t 10229
    .leaf (.cut .t 10254 .leaf (.cut .t 10266 .leaf (.cut .t 10272 .leaf (.cut .t 10275 .leaf (.cut .t 10277 .leaf
    (.cut .t 10278 (.skipT 2) (.skipT 19))))))))) .leaf) .leaf) .leaf)) .leaf)) (.cut .t 13106 (.cut .a 10 (.cut .t
    11914 (.cut .b 6 .leaf (.cut .t 11396 (.cut .t 11153 .leaf (.cut .t 11273 (.cut .b 7 (.cut .t 11213 .leaf (.cut
    .t 11243 (.cut .t 11228 .leaf (.cut .t 11235 .leaf (.cut .t 11239 .leaf (.cut .t 11241 (.cut .t 11240 (.skipT 2)
    (.skipT 3)) .leaf)))) .leaf)) .leaf) (.cut .b 7 .leaf (.cut .t 11334 .leaf (.cut .t 11365 .leaf (.cut .t 11380
    .leaf (.cut .b 8 (.cut .t 11388 .leaf (.cut .t 11392 (.cut .t 11390 .leaf (.cut .t 11391 (.skipT 3) (.skipT 2)))
    (.cut .t 11394 (.cut .t 11393 (.cut .e 2 .leaf .leaf) (.skipT 2)) .leaf))) .leaf))))))) (.cut .t 11649 (.cut .t
    11521 (.cut .b 7 .leaf (.cut .t 11458 (.cut .t 11427 (.cut .t 11411 (.cut .b 8 .leaf .leaf) (.cut .b 8 .leaf
    (.cut .t 11419 (.cut .t 11415 (.cut .t 11413 .leaf (.cut .b 9 (.cut .t 11414 (.skipT 2) (.skipT 3)) .leaf))
    (.cut .t 11417 (.cut .b 9 .leaf (.cut .t 11416 (.skipT 2) (.skipT 7))) (.cut .b 9 .leaf (.cut .t 11418 (.skipT
    2) (.skipT 19))))) .leaf))) .leaf) .leaf)) .leaf) .leaf))) .leaf) (.cut .t 11914 .leaf (.cut .b 6 (.cut .t 12482
    (.cut .a 11 (.cut .t 12191 (.cut .t 12051 .leaf (.cut .t 12121 .leaf (.cut .t 12156 .leaf (.cut .t 12173 (.cut
    .t 12164 (.cut .t 12160 (.cut .t 12158 .leaf (.cut .t 12159 (.skipT 3) (.skipT 2))) .leaf) .leaf) .leaf))))
    .leaf) .leaf) (.cut .a 11 .leaf (.cut .t 12786 .leaf (.cut .a 12 (.cut .t 12944 .leaf (.cut .t 13025 (.cut .t
    12984 (.cut .t 12964 (.cut .t 12954 (.cut .t 12949 (.cut .t 12946 .leaf (.cut .t 12947 (.skipT 11) (.cut .t
    12948 (.skipT 2) (.skipT 23)))) (.cut .t 12951 (.cut .t 12950 (.skipT 2) (.skipT 3)) .leaf)) .leaf) .leaf)
    .leaf) .leaf)) .leaf)))) .leaf))) (.cut .a 10 .leaf (.cut .t 14562 (.cut .b 6 (.cut .t 13796 (.cut .a 11 .leaf
    (.cut .t 13442 (.cut .a 12 .leaf (.cut .t 13272 (.cut .t 13188 .leaf (.cut .a 13 (.cut .t 13230 .leaf (.cut .t
    13251 (.cut .t 13240 (.cut .t 13235 .leaf (.cut .t 13237 (.cut .t 13236 (.skipT 2) (.skipT 7)) .leaf)) .leaf)
    .leaf)) .leaf)) (.cut .t 13356 (.cut .a 13 .leaf (.cut .t 13314 .leaf (.cut .a 14 (.cut .t 13335 (.cut .t 13324
    .leaf (.cut .t 13329 .leaf (.cut .t 13332 .leaf (.cut .t 13333 (.skipT 67) (.cut .t 13334 (.skipT 2) (.skipT
    3)))))) .leaf) .leaf))) (.cut .a 13 .leaf (.cut .t 13399 (.cut .a 14 .leaf (.cut .t 13377 (.cut .t 13366 .leaf
    (.cut .a 15 (.cut .t 13371 (.cut .t 13368 (.cut .t 13367 .leaf (.skipT 2)) .leaf) .leaf) .leaf)) (.cut .t 13388
    (.cut .a 15 .leaf (.cut .t 13382 (.cut .t 13379 (.cut .a 16 (.cut .t 13378 (.skipT 2) (.skipT 17)) .leaf) (.cut
    .a 16 .leaf (.cut .t 13380 (.skipT 2) (.cut .t 13381 .leaf (.skipT 2))))) (.cut .t 13385 (.cut .a 16 .leaf (.cut
    .t 13383 (.skipT 3) (.cut .t 13384 (.skipT 2) (.skipT 5)))) .leaf))) .leaf))) .leaf))))) .leaf)) .leaf) (.cut .t
    13796 (.cut .a 11 (.cut .t 13442 .leaf (.cut .t 13617 (.cut .b 7 (.cut .t 13529 (.cut .t 13485 .leaf (.cut .t
    13507 .leaf (.cut .t 13518 .leaf (.cut .t 13523 .leaf (.cut .t 13526 .leaf (.cut .t 13527 (.skipT 3) (.cut .t
    13528 (.skipT 2) (.skipT 83)))))))) (.cut .t 13573 (.cut .t 13551 (.cut .t 13540 (.cut .t 13534 (.cut .t 13531
    (.cut .t 13530 (.skipT 2) (.skipT 7)) .leaf) .leaf) .leaf) .leaf) .leaf)) .leaf) (.cut .b 7 .leaf (.cut .t 13706
    .leaf (.cut .t 13751 (.cut .t 13728 .leaf (.cut .b 8 (.cut .t 13739 .leaf (.cut .t 13745 .leaf (.cut .t 13748
    .leaf (.cut .t 13749 (.skipT 3) (.cut .t 13750 (.skipT 2) (.cut .e 2 .leaf .leaf)))))) .leaf)) (.cut .t 13773
    (.cut .b 8 .leaf .leaf) (.cut .b 8 .leaf (.cut .t 13784 (.cut .t 13778 .leaf (.cut .t 13781 .leaf (.cut .b 9
    (.cut .t 13782 (.skipT 2) (.cut .t 13783 (.skipT 7) (.skipT 2))) .leaf))) (.cut .t 13790 (.cut .t 13787 (.cut .b
    9 .leaf (.cut .t 13785 (.skipT 3) (.cut .t 13786 (.skipT 2) (.skipT 17)))) (.cut .b 9 .leaf (.cut .t 13788
    (.skipT 2) (.cut .t 13789 (.cut .e 2 .leaf (.cut .b 10 .leaf .leaf)) (.skipT 2))))) .leaf))))))))) .leaf) (.cut
    .a 11 .leaf (.cut .t 14169 .leaf (.cut .a 12 (.cut .t 14363 .leaf (.cut .b 7 (.cut .t 14462 .leaf (.cut .t 14512
    .leaf (.cut .t 14537 (.cut .t 14524 (.cut .t 14518 (.cut .t 14515 (.cut .t 14513 (.skipT 23) (.cut .t 14514
    (.skipT 2) (.skipT 5))) .leaf) .leaf) .leaf) .leaf))) .leaf)) .leaf))))) (.cut .b 6 .leaf (.cut .t 15419 (.cut
    .a 11 .leaf (.cut .t 14978 (.cut .a 12 (.cut .t 14767 (.cut .b 7 .leaf .leaf) (.cut .b 7 .leaf (.cut .t 14872
    (.cut .t 14819 (.cut .t 14793 (.cut .b 8 (.cut .t 14780 (.cut .t 14773 (.cut .t 14770 (.cut .t 14768 (.skipT 2)
    (.cut .t 14769 (.skipT 3) (.skipT 2))) .leaf) .leaf) .leaf) .leaf) (.cut .b 8 .leaf (.cut .t 14806 (.cut .t
    14799 .leaf (.cut .t 14802 .leaf (.cut .b 9 (.cut .t 14804 .leaf (.cut .t 14805 (.skipT 3) (.skipT 2))) .leaf)))
    (.cut .t 14812 (.cut .t 14809 (.cut .b 9 (.cut .t 14807 (.skipT 13) .leaf) .leaf) (.cut .b 9 .leaf (.cut .t
    14810 (.skipT 2) (.cut .t 14811 (.skipT 3) (.skipT 2))))) (.cut .t 14815 (.cut .b 9 .leaf (.cut .t 14813 (.cut
    .e 2 (.cut .b 10 .leaf .leaf) .leaf) (.cut .t 14814 (.skipT 2) (.skipT 5)))) .leaf))))) .leaf) .leaf))) (.cut .t
    14767 .leaf (.cut .b 7 (.cut .t 14872 .leaf (.cut .a 13 (.cut .t 14925 (.cut .t 14898 (.cut .t 14885 (.cut .t
    14878 (.cut .t 14875 (.cut .t 14873 (.skipT 107) (.cut .t 14874 (.skipT 2) (.skipT 5))) (.cut .t 14876 (.skipT
    2) .leaf)) .leaf) .leaf) .leaf) .leaf) .leaf)) .leaf))) (.cut .a 12 .leaf (.cut .t 15195 (.cut .b 7 (.cut .t
    15086 (.cut .a 13 .leaf (.cut .t 15032 (.cut .a 14 (.cut .t 15005 (.cut .t 14991 .leaf (.cut .t 14998 .leaf
    (.cut .t 15001 (.cut .t 14999 (.skipT 53) (.cut .t 15000 (.skipT 2) (.skipT 7))) .leaf))) .leaf) .leaf) (.cut .a
    14 .leaf (.cut .t 15059 (.cut .t 15045 (.cut .a 15 (.cut .t 15038 .leaf (.cut .t 15041 .leaf (.cut .t 15043
    (.cut .t 15042 (.skipT 2) (.skipT 7)) .leaf))) .leaf) (.cut .a 15 .leaf (.cut .t 15052 .leaf (.cut .t 15055
    .leaf (.cut .a 16 (.cut .t 15057 (.cut .t 15056 (.skipT 2) (.skipT 3)) .leaf) .leaf))))) (.cut .t 15072 (.cut .a
    15 .leaf (.cut .t 15065 (.cut .a 16 .leaf (.cut .t 15062 (.cut .t 15060 (.skipT 2) (.cut .t 15061 .leaf (.skipT
    2))) (.cut .t 15063 (.skipT 3) (.cut .t 15064 (.skipT 2) (.skipT 5))))) .leaf)) .leaf))))) .leaf) (.cut .t 15086
    .leaf (.cut .a 13 (.cut .t 15140 .leaf (.cut .t 15167 (.cut .b 8 (.cut .t 15153 (.cut .t 15146 (.cut .t 15143
    (.cut .t 15141 (.skipT 3) (.cut .t 15142 (.skipT 2) (.skipT 19))) (.cut .t 15144 (.skipT 2) .leaf)) .leaf)
    .leaf) .leaf) (.cut .b 8 .leaf (.cut .t 15181 .leaf (.cut .t 15188 (.cut .t 15184 (.cut .b 9 (.cut .t 15182
    (.skipT 2) (.cut .t 15183 (.skipT 3) (.skipT 2))) .leaf) (.cut .b 9 .leaf (.cut .t 15186 .leaf (.cut .t 15187
    .leaf (.skipT 2))))) (.cut .t 15191 (.cut .b 9 .leaf (.cut .t 15189 (.skipT 3) (.cut .t 15190 (.skipT 2) (.skipT
    11)))) .leaf)))))) .leaf))) (.cut .b 7 .leaf (.cut .t 15306 (.cut .a 13 .leaf (.cut .t 15250 .leaf (.cut .a 14
    (.cut .t 15278 (.cut .b 8 (.cut .t 15264 .leaf (.cut .t 15271 .leaf (.cut .t 15274 (.cut .t 15272 (.skipT 2)
    (.cut .t 15273 (.skipT 3) (.skipT 2))) .leaf))) .leaf) (.cut .b 8 .leaf .leaf)) .leaf))) (.cut .a 13 .leaf (.cut
    .t 15362 (.cut .a 14 (.cut .t 15334 (.cut .b 8 .leaf (.cut .t 15320 (.cut .t 15313 (.cut .t 15309 .leaf (.cut .b
    9 (.cut .t 15311 .leaf (.cut .t 15312 (.skipT 2) (.cut .e 2 .leaf .leaf))) .leaf)) (.cut .t 15316 (.cut .b 9
    .leaf .leaf) (.cut .b 9 .leaf (.cut .t 15318 (.cut .t 15317 (.skipT 17) (.skipT 2)) (.cut .t 15319 (.cut .e 2
    (.cut .b 10 .leaf .leaf) .leaf) (.skipT 2)))))) .leaf)) .leaf) (.cut .t 15334 (.cut .b 8 (.cut .t 15320 (.cut .a
    15 (.cut .t 15313 .leaf (.cut .t 15316 (.cut .t 15314 (.skipT 2) (.cut .t 15315 (.skipT 3) (.skipT 2))) (.cut .t
    15318 (.cut .t 15317 (.skipT 17) (.skipT 2)) .leaf))) .leaf) (.cut .a 15 .leaf (.cut .t 15327 .leaf (.cut .t
    15330 (.cut .a 16 (.cut .t 15328 (.skipT 2) (.cut .t 15329 .leaf (.skipT 2))) .leaf) (.cut .a 16 (.cut .t 15332
    (.cut .t 15331 (.cut .e 2 .leaf .leaf) (.skipT 2)) .leaf) .leaf))))) .leaf) (.cut .b 8 (.cut .t 15348 (.cut .a
    15 .leaf (.cut .t 15341 (.cut .t 15337 (.cut .a 16 .leaf (.cut .t 15335 (.skipT 5) (.cut .t 15336 (.skipT 2)
    (.skipT 7)))) (.cut .a 16 .leaf (.cut .t 15339 (.cut .t 15338 (.skipT 2) (.skipT 3)) .leaf))) .leaf)) .leaf)
    (.cut .t 15348 .leaf (.cut .a 15 (.cut .t 15355 .leaf (.cut .t 15358 (.cut .b 9 (.cut .t 15356 (.skipT 2) (.cut
    .t 15357 (.skipT 3) (.skipT 2))) .leaf) (.cut .b 9 .leaf (.cut .t 15360 .leaf (.cut .t 15361 .leaf (.skipT
    2)))))) .leaf))))) (.cut .a 14 .leaf (.cut .t 15390 (.cut .b 8 .leaf (.cut .t 15376 (.cut .a 15 (.cut .t 15369
    (.cut .t 15365 (.cut .b 9 .leaf (.cut .t 15363 (.skipT 3) (.cut .t 15364 (.skipT 2) (.skipT 5)))) .leaf) .leaf)
    (.cut .t 15369 .leaf (.cut .t 15372 (.cut .a 16 (.cut .b 9 (.cut .t 15370 (.skipT 2) (.cut .t 15371 (.skipT 19)
    (.skipT 2))) .leaf) .leaf) (.cut .a 16 (.cut .b 9 .leaf (.cut .t 15374 .leaf (.cut .t 15375 (.skipT 3) (.skipT
    2)))) (.cut .b 9 (.cut .t 15374 .leaf (.cut .t 15375 (.skipT 3) (.skipT 2))) .leaf))))) (.cut .a 15 .leaf (.cut
    .t 15383 (.cut .t 15379 (.cut .a 16 (.cut .b 9 .leaf (.cut .t 15377 (.cut .e 2 (.cut .b 10 .leaf .leaf) .leaf)
    (.cut .t 15378 (.skipT 2) (.skipT 7)))) (.cut .b 9 (.cut .t 15377 (.cut .a 17 .leaf .leaf) (.cut .t 15378
    (.skipT 2) (.skipT 7))) .leaf)) (.cut .a 16 .leaf (.cut .b 9 .leaf (.cut .t 15381 (.cut .t 15380 (.skipT 2)
    (.skipT 3)) (.cut .t 15382 (.skipT 2) (.cut .a 17 (.cut .e 2 .leaf (.cut .b 10 .leaf .leaf)) .leaf)))))) (.cut
    .t 15386 (.cut .a 16 .leaf (.cut .b 9 .leaf (.cut .t 15384 (.skipT 2) (.cut .t 15385 (.skipT 5) (.skipT 2)))))
    .leaf))))) .leaf)))))))))) .leaf)))))))) .leaf) (.cut .t 16382 .leaf (.cut .b 5 (.cut .a 9 (.cut .t 32766 (.cut
    .t 21844 (.cut .t 18723 (.cut .d 4 (.cut .t 17475 .leaf (.cut .t 18078 (.cut .t 17771 .leaf (.cut .t 17923 .leaf
    (.cut .t 18000 .leaf (.cut .t 18039 .leaf (.cut .t 18058 .leaf (.cut .t 18068 (.cut .t 18063 .leaf (.cut .t
    18065 (.cut .t 18064 (.skipT 2) (.skipT 5)) (.cut .t 18066 (.skipT 2) .leaf))) .leaf)))))) .leaf)) .leaf) (.cut
    .d 4 .leaf (.cut .t 20164 .leaf (.cut .t 20970 (.cut .t 20559 .leaf (.cut .t 20762 .leaf (.cut .t 20865 .leaf
    (.cut .d 5 (.cut .t 20917 .leaf (.cut .t 20943 .leaf (.cut .t 20956 .leaf (.cut .t 20963 (.cut .t 20959 .leaf
    (.cut .t 20961 .leaf (.cut .t 20962 (.skipT 2) .leaf))) (.cut .t 20966 (.cut .t 20964 (.skipT 2) .leaf)
    .leaf))))) .leaf)))) (.cut .t 21398 (.cut .t 21182 (.cut .t 21075 (.cut .d 5 .leaf .leaf) (.cut .d 5 .leaf (.cut
    .t 21128 .leaf (.cut .t 21155 (.cut .t 21141 (.cut .t 21134 .leaf (.cut .d 6 (.cut .t 21137 .leaf (.cut .t 21139
    .leaf (.cut .t 21140 (.skipT 2) (.skipT 3)))) .leaf)) (.cut .t 21148 (.cut .d 6 (.cut .t 21144 (.cut .t 21142
    (.skipT 2) .leaf) .leaf) .leaf) (.cut .d 6 .leaf (.cut .t 21151 (.cut .t 21149 .leaf (.cut .t 21150 (.skipT 2)
    (.skipT 13))) (.cut .t 21153 (.cut .t 21152 (.skipT 2) (.skipT 3)) .leaf))))) .leaf)))) .leaf) .leaf))))) .leaf)
    .leaf) (.cut .t 32766 .leaf (.cut .t 65534 .leaf (.cut .a 10 (.cut .t 131070 (.cut .d 4 (.cut .t 87380 .leaf
    (.cut .t 104856 (.cut .t 95324 .leaf (.cut .t 99863 (.cut .t 97541 .leaf (.cut .t 98688 (.cut .t 98111 (.cut .t
    97825 .leaf (.cut .t 97968 .leaf (.cut .t 98039 .leaf (.cut .t 98075 .leaf (.cut .t 98093 .leaf (.cut .t 98102
    (.cut .t 98097 (.cut .t 98095 .leaf (.cut .t 98096 (.skipT 2) (.skipT 3))) .leaf) .leaf)))))) .leaf) .leaf))
    .leaf)) .leaf)) .leaf) (.cut .d 4 .leaf (.cut .t 262142 .leaf (.cut .t 524286 (.cut .t 349524 .leaf (.cut .t
    419429 (.cut .t 381299 .leaf (.cut .d 5 (.cut .t 399456 (.cut .t 390166 .leaf (.cut .t 394756 (.cut .t 392448
    .leaf (.cut .t 393599 (.cut .t 393023 .leaf (.cut .t 393311 .leaf (.cut .t 393455 (.cut .t 393383 .leaf (.cut .t
    393419 (.cut .t 393401 .leaf (.cut .t 393410 (.cut .t 393405 (.cut .t 393403 .leaf (.cut .t 393404 (.skipT 2)
    (.skipT 3))) (.cut .t 393407 (.cut .t 393406 (.skipT 2) (.skipT 7)) .leaf)) .leaf)) .leaf)) .leaf))) .leaf))
    .leaf)) .leaf) .leaf)) (.cut .t 466032 (.cut .d 5 .leaf .leaf) (.cut .d 5 .leaf (.cut .t 493446 (.cut .t 479347
    (.cut .t 472596 (.cut .t 469291 (.cut .d 6 (.cut .t 467656 (.cut .t 466843 .leaf (.cut .t 467249 .leaf (.cut .t
    467452 .leaf (.cut .t 467554 (.cut .t 467503 (.cut .t 467477 (.cut .t 467464 .leaf (.cut .t 467470 .leaf (.cut
    .t 467473 (.cut .t 467471 .leaf (.cut .t 467472 (.skipT 2) (.cut .e 2 .leaf .leaf))) .leaf))) .leaf) .leaf)
    .leaf)))) .leaf) .leaf) (.cut .d 6 .leaf (.cut .t 470938 .leaf (.cut .t 471766 .leaf (.cut .t 472181 (.cut .t
    471973 .leaf (.cut .d 7 (.cut .t 472077 .leaf (.cut .t 472129 .leaf (.cut .t 472155 (.cut .t 472142 .leaf (.cut
    .t 472148 .leaf (.cut .t 472151 (.cut .t 472149 (.skipT 3) (.cut .t 472150 (.skipT 2) .leaf)) (.cut .t 472153
    (.cut .t 472152 (.skipT 2) (.skipT 11)) .leaf)))) .leaf))) .leaf)) (.cut .t 472388 (.cut .d 7 .leaf .leaf) (.cut
    .d 7 .leaf (.cut .t 472492 (.cut .t 472440 (.cut .t 472414 (.cut .t 472401 (.cut .t 472394 .leaf (.cut .d 8
    (.cut .t 472397 .leaf (.cut .t 472399 (.cut .t 472398 (.skipT 2) .leaf) (.cut .t 472400 (.skipT 2) (.skipT 3))))
    .leaf)) (.cut .t 472407 (.cut .d 8 .leaf .leaf) (.cut .d 8 .leaf (.cut .t 472410 .leaf (.cut .t 472412 .leaf
    (.cut .t 472413 (.skipT 3) (.skipT 2))))))) .leaf) .leaf) .leaf)))))))) .leaf) .leaf) .leaf))))) .leaf))))
    .leaf)))) .leaf))))))) (.cut .t 4094 (.cut .b 4 (.cut .t 2729 .leaf (.cut .a 8 (.cut .d 3 (.cut .t 3275 .leaf
    (.cut .t 3639 (.cut .c 4 (.cut .t 3447 (.cut .t 3359 .leaf (.cut .t 3402 .leaf (.cut .t 3424 .leaf (.cut .t 3435
    (.cut .t 3429 (.cut .t 3426 .leaf (.cut .t 3427 (.skipT 23) (.cut .t 3428 (.skipT 2) (.skipT 3)))) .leaf)
    .leaf)))) .leaf) .leaf) (.cut .c 4 .leaf (.cut .t 3853 .leaf (.cut .t 3970 (.cut .t 3911 (.cut .t 3882 .leaf
    (.cut .c 5 (.cut .t 3896 (.cut .t 3889 .leaf (.cut .t 3892 (.cut .t 3890 (.skipT 2) (.cut .t 3891 (.skipT 3)
    (.skipT 2))) .leaf)) .leaf) .leaf)) (.cut .t 3940 (.cut .c 5 .leaf (.cut .t 3925 .leaf (.cut .t 3932 (.cut .t
    3928 .leaf (.cut .t 3930 .leaf (.cut .c 6 (.cut .t 3931 .leaf (.skipT 2)) .leaf))) (.cut .t 3936 (.cut .t 3934
    (.cut .c 6 (.cut .t 3933 (.skipT 3) (.skipT 2)) .leaf) (.cut .c 6 .leaf (.cut .t 3935 (.skipT 5) (.skipT 2))))
    .leaf)))) .leaf)) .leaf))))) .leaf) .leaf)) .leaf) (.cut .b 4 (.cut .t 8190 (.cut .a 8 (.cut .d 3 .leaf (.cut .t
    5460 .leaf (.cut .t 6552 .leaf (.cut .c 4 (.cut .t 7280 (.cut .t 6897 (.cut .d 4 (.cut .t 6720 .leaf (.cut .t
    6807 .leaf (.cut .t 6852 (.cut .t 6829 .leaf (.cut .t 6840 (.cut .t 6834 (.cut .t 6831 (.cut .t 6830 (.skipT 2)
    (.skipT 3)) (.cut .t 6832 (.skipT 2) .leaf)) .leaf) .leaf)) .leaf))) .leaf) (.cut .d 4 .leaf (.cut .t 7083 .leaf
    (.cut .t 7180 .leaf (.cut .t 7230 (.cut .t 7205 .leaf (.cut .t 7217 (.cut .d 5 (.cut .t 7211 (.cut .t 7208 (.cut
    .t 7206 (.skipT 2) (.cut .t 7207 .leaf (.skipT 2))) (.cut .t 7209 (.skipT 3) .leaf)) .leaf) .leaf) (.cut .d 5
    .leaf (.cut .t 7223 .leaf (.cut .t 7226 .leaf (.cut .t 7228 .leaf (.cut .t 7229 .leaf (.skipT 2)))))))) (.cut .t
    7255 (.cut .t 7242 (.cut .d 5 .leaf (.cut .t 7236 (.cut .t 7233 (.cut .t 7231 (.skipT 7) .leaf) .leaf) .leaf))
    .leaf) .leaf)))))) .leaf) .leaf)))) (.cut .d 3 (.cut .t 5460 .leaf (.cut .a 9 (.cut .t 6552 (.cut .c 4 (.cut .t
    5956 .leaf (.cut .t 6240 .leaf (.cut .t 6392 .leaf (.cut .t 6471 (.cut .t 6431 (.cut .t 6411 (.cut .t 6401 (.cut
    .t 6396 .leaf (.cut .t 6398 (.cut .t 6397 .leaf (.skipT 2)) (.cut .t 6399 (.skipT 3) .leaf))) .leaf) .leaf)
    .leaf) .leaf)))) .leaf) (.cut .c 4 .leaf .leaf)) .leaf)) .leaf)) (.cut .a 8 (.cut .d 3 .leaf (.cut .t 16382
    (.cut .t 10921 (.cut .c 4 .leaf (.cut .t 9361 (.cut .t 8737 .leaf (.cut .d 4 (.cut .t 9038 (.cut .t 8885 .leaf
    (.cut .c 5 (.cut .t 8961 .leaf (.cut .t 8999 (.cut .t 8980 (.cut .t 8970 (.cut .t 8965 (.cut .t 8963 (.cut .t
    8962 (.skipT 2) .leaf) (.cut .t 8964 (.skipT 2) (.skipT 5))) .leaf) .leaf) .leaf) .leaf)) .leaf)) (.cut .t 9197
    (.cut .c 5 .leaf (.cut .t 9117 .leaf (.cut .t 9157 .leaf (.cut .t 9177 .leaf (.cut .t 9187 (.cut .c 6 (.cut .t
    9182 .leaf (.cut .t 9184 (.cut .t 9183 (.skipT 3) (.skipT 2)) .leaf)) .leaf) (.cut .c 6 .leaf .leaf)))))) (.cut
    .c 5 .leaf (.cut .t 9278 (.cut .t 9237 (.cut .t 9217 (.cut .t 9207 (.cut .c 6 .leaf (.cut .t 9202 (.cut .t 9199
    .leaf (.cut .t 9200 (.skipT 2) (.cut .t 9201 (.skipT 3) (.skipT 2)))) (.cut .t 9204 (.cut .t 9203 (.cut .c 7
    .leaf (.cut .e 2 .leaf .leaf)) (.skipT 2)) .leaf))) .leaf) .leaf) .leaf) .leaf)))) .leaf)) (.cut .t 10081 (.cut
    .d 4 .leaf (.cut .t 9708 (.cut .t 9531 .leaf (.cut .c 5 (.cut .t 9619 .leaf (.cut .t 9663 (.cut .t 9641 (.cut .d
    5 (.cut .t 9630 (.cut .t 9624 (.cut .t 9621 .leaf (.cut .t 9622 (.skipT 2) (.cut .t 9623 .leaf (.skipT 2))))
    .leaf) .leaf) .leaf) (.cut .d 5 .leaf (.cut .t 9652 .leaf (.cut .t 9657 .leaf (.cut .t 9660 (.cut .t 9658
    (.skipT 2) (.cut .t 9659 (.skipT 13) (.skipT 2))) (.cut .t 9661 (.cut .d 6 (.cut .e 2 .leaf .leaf) .leaf) (.cut
    .t 9662 (.skipT 2) (.skipT 3)))))))) (.cut .t 9685 (.cut .d 5 .leaf (.cut .t 9674 (.cut .t 9668 (.cut .t 9665
    (.cut .t 9664 (.skipT 2) (.skipT 5)) .leaf) .leaf) .leaf)) .leaf))) .leaf)) (.cut .t 9891 (.cut .c 5 .leaf (.cut
    .t 9799 .leaf (.cut .t 9845 .leaf (.cut .t 9868 .leaf (.cut .d 5 (.cut .t 9879 (.cut .c 6 (.cut .t 9873 .leaf
    (.cut .t 9876 .leaf (.cut .t 9877 (.skipT 7) (.cut .t 9878 (.skipT 2) (.skipT 3))))) .leaf) (.cut .c 6 .leaf
    .leaf)) .leaf))))) (.cut .c 5 .leaf (.cut .t 9985 (.cut .t 9938 (.cut .t 9914 (.cut .d 5 (.cut .t 9902 (.cut .c
    6 .leaf (.cut .t 9896 .leaf (.cut .t 9899 (.cut .t 9897 (.skipT 3) (.cut .t 9898 (.skipT 2) (.skipT 19))) (.cut
    .t 9900 (.skipT 2) .leaf)))) .leaf) .leaf) (.cut .d 5 .leaf (.cut .t 9926 (.cut .c 6 (.cut .t 9920 (.cut .t 9917
    (.cut .t 9915 (.skipT 3) (.cut .t 9916 (.skipT 2) (.skipT 47))) (.cut .t 9918 (.skipT 2) (.cut .t 9919 (.skipT
    7) (.skipT 2)))) .leaf) .leaf) (.cut .c 6 .leaf (.cut .t 9932 .leaf (.cut .t 9935 .leaf (.cut .t 9936 (.skipT 2)
    (.cut .t 9937 (.skipT 19) (.skipT 2))))))))) (.cut .t 9961 (.cut .d 5 .leaf (.cut .t 9949 (.cut .c 6 .leaf (.cut
    .t 9943 (.cut .t 9940 (.cut .t 9939 (.skipT 3) (.skipT 2)) (.cut .t 9941 (.cut .d 6 .leaf (.cut .c 7 .leaf
    .leaf)) (.cut .t 9942 (.skipT 2) (.skipT 61)))) .leaf)) .leaf)) .leaf)) .leaf))))) .leaf))) .leaf) .leaf)) (.cut
    .d 3 (.cut .t 16382 (.cut .a 9 (.cut .t 10921 (.cut .c 4 .leaf (.cut .t 9361 (.cut .t 8737 (.cut .t 8455 (.cut
    .t 8320 (.cut .c 5 (.cut .t 8254 (.cut .t 8222 .leaf (.cut .t 8238 (.cut .t 8230 .leaf (.cut .t 8234 (.cut .t
    8232 (.cut .t 8231 .leaf (.skipT 2)) (.cut .t 8233 (.cut .e 2 .leaf .leaf) (.skipT 2))) .leaf)) .leaf)) .leaf)
    .leaf) (.cut .c 5 .leaf (.cut .t 8387 .leaf (.cut .t 8421 (.cut .t 8404 .leaf (.cut .t 8412 .leaf (.cut .c 6
    (.cut .t 8416 .leaf (.cut .t 8418 (.cut .t 8417 (.skipT 19) (.skipT 2)) .leaf)) .leaf))) (.cut .t 8438 (.cut .t
    8429 (.cut .c 6 .leaf .leaf) (.cut .c 6 .leaf (.cut .t 8433 (.cut .t 8431 .leaf (.cut .t 8432 (.skipT 2) (.skipT
    3))) (.cut .t 8435 (.cut .t 8434 (.skipT 2) (.skipT 5)) .leaf)))) .leaf))))) .leaf) .leaf) .leaf)) .leaf) (.cut
    .t 10921 (.cut .c 4 (.cut .t 9361 (.cut .a 10 (.cut .t 8737 .leaf (.cut .t 9038 (.cut .t 8885 .leaf (.cut .t
    8961 .leaf (.cut .t 8999 (.cut .t 8980 .leaf (.cut .t 8989 .leaf (.cut .t 8994 .leaf (.cut .t 8996 .leaf (.cut
    .t 8997 (.skipT 3) (.cut .t 8998 (.skipT 2) .leaf)))))) (.cut .t 9018 (.cut .t 9008 (.cut .t 9003 (.cut .t 9001
    (.cut .t 9000 (.skipT 2) .leaf) .leaf) .leaf) .leaf) .leaf)))) .leaf)) .leaf) (.cut .a 10 .leaf (.cut .t 10081
    .leaf (.cut .t 10484 (.cut .a 11 (.cut .t 10279 .leaf (.cut .t 10380 .leaf (.cut .t 10432 (.cut .t 10406 .leaf
    (.cut .t 10419 (.cut .t 10412 (.cut .t 10409 (.cut .t 10407 (.skipT 3) (.cut .t 10408 (.skipT 2) (.skipT 7)))
    (.cut .t 10410 (.skipT 2) .leaf)) .leaf) .leaf)) .leaf))) .leaf) (.cut .a 11 .leaf .leaf))))) .leaf) (.cut .c 4
    (.cut .t 13106 (.cut .a 10 .leaf (.cut .t 11914 (.cut .t 11396 (.cut .a 11 .leaf (.cut .t 11153 (.cut .a 12
    (.cut .t 11036 (.cut .t 10978 .leaf (.cut .t 11007 (.cut .t 10992 (.cut .t 10985 (.cut .t 10981 .leaf (.cut .t
    10983 (.cut .t 10982 (.skipT 2) (.skipT 3)) (.cut .t 10984 (.skipT 2) (.skipT 5)))) .leaf) .leaf) .leaf)) .leaf)
    .leaf) (.cut .a 12 .leaf (.cut .t 11273 (.cut .t 11213 (.cut .a 13 (.cut .t 11183 .leaf (.cut .t 11198 (.cut .t
    11190 (.cut .t 11186 .leaf (.cut .t 11188 .leaf (.cut .t 11189 (.skipT 67) (.skipT 2)))) .leaf) .leaf)) .leaf)
    (.cut .a 13 .leaf (.cut .t 11243 .leaf (.cut .a 14 (.cut .t 11258 .leaf (.cut .t 11265 (.cut .t 11261 (.cut .t
    11259 (.skipT 3) (.cut .t 11260 (.skipT 2) .leaf)) .leaf) .leaf)) .leaf)))) (.cut .t 11334 (.cut .a 13 .leaf
    (.cut .t 11303 (.cut .a 14 .leaf (.cut .t 11288 (.cut .t 11280 .leaf (.cut .a 15 (.cut .t 11284 (.cut .t 11282
    (.cut .t 11281 (.skipT 29) (.skipT 2)) (.cut .t 11283 (.skipT 3) (.skipT 2))) .leaf) .leaf)) (.cut .t 11295
    (.cut .a 15 .leaf (.cut .t 11291 (.cut .t 11289 (.skipT 3) (.cut .a 16 (.cut .t 11290 (.skipT 2) (.skipT 7))
    .leaf)) (.cut .t 11293 (.cut .a 16 .leaf (.cut .t 11292 (.skipT 2) (.skipT 23))) (.cut .a 16 .leaf (.cut .t
    11294 (.skipT 2) (.skipT 3)))))) .leaf))) .leaf)) .leaf))))) .leaf) .leaf)) .leaf) (.cut .t 13106 (.cut .a 10
    (.cut .t 11914 .leaf (.cut .t 12482 .leaf (.cut .t 12786 .leaf (.cut .c 5 (.cut .t 12944 .leaf (.cut .t 13025
    .leaf (.cut .t 13065 .leaf (.cut .t 13085 .leaf (.cut .t 13095 .leaf (.cut .t 13100 .leaf (.cut .t 13103 .leaf
    (.cut .t 13104 (.skipT 2) (.cut .t 13105 (.skipT 5) (.skipT 2)))))))))) .leaf)))) .leaf) (.cut .a 10 (.cut .t
    14562 (.cut .t 13796 (.cut .t 13442 (.cut .c 5 .leaf .leaf) (.cut .c 5 .leaf (.cut .t 13617 (.cut .t 13529 .leaf
    (.cut .t 13573 .leaf (.cut .t 13595 (.cut .c 6 (.cut .t 13584 (.cut .t 13578 .leaf (.cut .t 13581 (.cut .t 13579
    (.skipT 37) (.cut .t 13580 (.skipT 2) (.skipT 3))) .leaf)) .leaf) .leaf) (.cut .c 6 .leaf .leaf)))) (.cut .t
    13706 (.cut .t 13661 (.cut .t 13639 (.cut .c 6 .leaf (.cut .t 13628 (.cut .t 13622 (.cut .t 13619 (.cut .c 7
    (.cut .t 13618 (.skipT 2) (.cut .e 2 .leaf .leaf)) .leaf) (.cut .t 13620 (.skipT 2) (.cut .c 7 .leaf (.cut .t
    13621 (.skipT 53) (.skipT 2))))) (.cut .t 13625 (.cut .t 13623 (.skipT 3) .leaf) .leaf)) .leaf)) .leaf) .leaf)
    .leaf)))) .leaf) .leaf) (.cut .t 14562 .leaf (.cut .t 15419 .leaf (.cut .a 11 (.cut .t 15886 .leaf (.cut .c 5
    (.cut .t 16130 .leaf (.cut .t 16255 .leaf (.cut .t 16318 .leaf (.cut .t 16350 (.cut .t 16334 (.cut .t 16326
    (.cut .t 16322 .leaf (.cut .t 16324 (.cut .t 16323 (.skipT 3) (.skipT 2)) (.cut .t 16325 (.skipT 5) (.skipT
    2)))) .leaf) .leaf) .leaf)))) .leaf)) .leaf)))))))) (.cut .a 9 .leaf (.cut .t 32766 (.cut .c 4 .leaf (.cut .t
    21844 (.cut .a 10 .leaf (.cut .t 18723 (.cut .t 17475 (.cut .a 11 (.cut .t 16911 (.cut .c 5 .leaf .leaf) (.cut
    .c 5 .leaf (.cut .t 17188 (.cut .t 17048 .leaf (.cut .t 17118 (.cut .t 17083 (.cut .c 6 (.cut .t 17065 .leaf
    (.cut .t 17074 (.cut .t 17069 .leaf (.cut .t 17071 (.cut .t 17070 (.skipT 2) (.skipT 43)) .leaf)) .leaf)) .leaf)
    (.cut .c 6 .leaf .leaf)) (.cut .t 17153 (.cut .c 6 .leaf (.cut .t 17135 (.cut .t 17126 .leaf (.cut .t 17130
    .leaf (.cut .t 17132 (.cut .c 7 (.cut .t 17131 (.skipT 37) (.skipT 2)) .leaf) (.cut .c 7 .leaf (.cut .t 17133
    (.skipT 3) (.cut .t 17134 (.skipT 2) (.skipT 5))))))) (.cut .t 17144 (.cut .t 17139 (.cut .c 7 .leaf (.cut .t
    17137 (.cut .t 17136 (.skipT 2) (.cut .e 2 .leaf (.cut .c 8 .leaf .leaf))) .leaf)) .leaf) .leaf))) .leaf)))
    .leaf))) .leaf) (.cut .a 11 .leaf (.cut .t 18078 (.cut .c 5 (.cut .a 12 (.cut .t 17771 .leaf (.cut .t 17923
    (.cut .t 17847 (.cut .t 17809 (.cut .t 17790 (.cut .t 17780 .leaf (.cut .t 17785 (.cut .t 17782 (.cut .t 17781
    (.skipT 3) (.skipT 2)) .leaf) .leaf)) .leaf) .leaf) .leaf) .leaf)) .leaf) .leaf) (.cut .c 5 (.cut .a 12 .leaf
    (.cut .t 18395 (.cut .t 18235 .leaf (.cut .a 13 (.cut .t 18315 .leaf (.cut .t 18355 (.cut .t 18335 (.cut .t
    18325 .leaf (.cut .t 18330 (.cut .t 18327 (.cut .t 18326 (.skipT 2) (.skipT 3)) .leaf) .leaf)) .leaf) .leaf))
    .leaf)) (.cut .t 18558 (.cut .a 13 .leaf (.cut .t 18476 .leaf (.cut .a 14 (.cut .t 18517 (.cut .t 18496 .leaf
    (.cut .t 18506 .leaf (.cut .t 18511 .leaf (.cut .t 18514 .leaf (.cut .t 18515 (.skipT 5) (.cut .t 18516 (.skipT
    2) .leaf)))))) .leaf) .leaf))) (.cut .a 13 .leaf (.cut .t 18640 (.cut .a 14 .leaf (.cut .t 18599 (.cut .t 18578
    .leaf (.cut .a 15 (.cut .t 18588 (.cut .t 18583 (.cut .t 18580 (.cut .t 18579 (.skipT 3) (.skipT 2)) .leaf)
    .leaf) .leaf) .leaf)) (.cut .t 18619 (.cut .a 15 .leaf (.cut .t 18609 (.cut .t 18604 (.cut .a 16 (.cut .t 18601
    (.cut .t 18600 (.skipT 2) (.skipT 11)) (.cut .t 18602 (.skipT 2) .leaf)) .leaf) (.cut .a 16 .leaf (.cut .t 18606
    .leaf (.cut .t 18607 (.skipT 23) (.cut .a 17 (.cut .t 18608 (.skipT 2) (.skipT 3)) .leaf))))) (.cut .t 18614
    (.cut .a 16 .leaf (.cut .t 18611 (.cut .a 17 .leaf (.cut .t 18610 (.skipT 2) (.skipT 37))) (.cut .t 18612
    (.skipT 2) .leaf))) .leaf))) .leaf))) .leaf))))) (.cut .a 12 (.cut .t 18395 .leaf (.cut .t 18558 .leaf (.cut .t
    18640 .leaf (.cut .t 18681 (.cut .c 6 (.cut .t 18660 .leaf (.cut .t 18670 (.cut .t 18665 .leaf (.cut .t 18667
    .leaf (.cut .t 18668 (.skipT 2) (.cut .t 18669 (.skipT 3) (.skipT 2))))) (.cut .t 18675 (.cut .t 18672 (.cut .t
    18671 (.cut .e 2 .leaf .leaf) (.skipT 2)) .leaf) .leaf))) .leaf) (.cut .c 6 .leaf .leaf))))) .leaf))))) (.cut .t
    20164 (.cut .a 11 .leaf (.cut .t 19417 (.cut .c 5 .leaf (.cut .a 12 (.cut .t 19064 (.cut .t 18892 (.cut .t 18807
    (.cut .t 18765 (.cut .c 6 .leaf (.cut .t 18744 (.cut .t 18733 .leaf (.cut .t 18738 .leaf (.cut .t 18741 .leaf
    (.cut .c 7 (.cut .t 18742 (.skipT 2) (.cut .t 18743 (.cut .e 2 .leaf .leaf) (.skipT 2))) .leaf)))) (.cut .t
    18754 (.cut .t 18749 (.cut .c 7 .leaf (.cut .t 18746 .leaf (.cut .t 18747 (.skipT 3) (.cut .t 18748 (.skipT 2)
    (.cut .e 2 .leaf (.cut .c 8 .leaf .leaf)))))) .leaf) .leaf))) .leaf) .leaf) .leaf) .leaf) (.cut .t 19064 .leaf
    (.cut .t 19239 .leaf (.cut .a 13 (.cut .t 19328 (.cut .t 19283 (.cut .c 6 (.cut .t 19261 .leaf (.cut .t 19272
    (.cut .t 19266 .leaf (.cut .t 19269 .leaf (.cut .t 19270 (.skipT 2) (.cut .t 19271 (.skipT 7) (.skipT 2)))))
    (.cut .t 19277 (.cut .t 19274 (.cut .t 19273 (.cut .e 2 .leaf .leaf) (.skipT 2)) .leaf) .leaf))) .leaf) (.cut .c
    6 .leaf .leaf)) (.cut .t 19372 (.cut .c 6 .leaf (.cut .t 19350 (.cut .t 19339 .leaf (.cut .t 19344 .leaf (.cut
    .t 19347 .leaf (.cut .c 7 (.cut .t 19348 (.skipT 2) (.cut .t 19349 (.skipT 11) (.skipT 2))) .leaf)))) (.cut .t
    19361 (.cut .t 19355 (.cut .c 7 .leaf (.cut .t 19352 .leaf (.cut .t 19353 (.skipT 3) (.cut .t 19354 (.skipT 2)
    (.skipT 5))))) (.cut .t 19358 (.cut .c 7 .leaf (.cut .t 19356 (.skipT 2) .leaf)) .leaf)) .leaf))) .leaf))
    .leaf))))) (.cut .c 5 .leaf (.cut .a 12 .leaf (.cut .t 19783 (.cut .t 19598 (.cut .a 13 .leaf (.cut .t 19507
    (.cut .a 14 (.cut .t 19462 .leaf (.cut .c 6 (.cut .t 19484 (.cut .t 19473 .leaf (.cut .t 19478 .leaf (.cut .t
    19481 (.cut .t 19479 (.skipT 3) (.cut .t 19480 (.skipT 2) (.skipT 7))) (.cut .t 19482 (.skipT 2) .leaf))))
    .leaf) .leaf)) .leaf) (.cut .a 14 (.cut .t 19552 (.cut .c 6 .leaf .leaf) (.cut .c 6 .leaf (.cut .t 19575 (.cut
    .t 19563 (.cut .t 19557 .leaf (.cut .t 19560 (.cut .c 7 (.cut .t 19558 (.skipT 2) (.cut .t 19559 .leaf (.skipT
    2))) .leaf) (.cut .c 7 (.cut .t 19561 (.skipT 31) .leaf) .leaf))) (.cut .t 19569 (.cut .t 19566 (.cut .c 7 .leaf
    (.cut .t 19564 (.skipT 2) (.cut .t 19565 (.skipT 5) (.skipT 2)))) (.cut .c 7 .leaf (.cut .t 19567 (.skipT 17)
    .leaf))) .leaf)) .leaf))) (.cut .t 19552 (.cut .c 6 (.cut .t 19529 .leaf (.cut .a 15 (.cut .t 19540 .leaf (.cut
    .t 19546 .leaf (.cut .t 19549 .leaf (.cut .t 19550 (.skipT 2) (.cut .t 19551 (.skipT 3) (.skipT 2)))))) .leaf))
    .leaf) (.cut .c 6 (.cut .t 19575 (.cut .a 15 (.cut .t 19563 (.cut .t 19557 (.cut .t 19554 (.cut .t 19553 (.cut
    .e 2 .leaf .leaf) (.skipT 2)) .leaf) .leaf) .leaf) .leaf) (.cut .a 15 .leaf (.cut .t 19586 (.cut .t 19580 (.cut
    .a 16 (.cut .t 19577 (.cut .t 19576 (.skipT 2) (.cut .e 2 .leaf .leaf)) .leaf) .leaf) (.cut .a 16 .leaf (.cut .t
    19583 (.cut .t 19581 (.skipT 3) (.cut .a 17 (.cut .t 19582 (.skipT 2) .leaf) .leaf)) (.cut .t 19584 (.skipT 2)
    (.cut .a 17 .leaf (.cut .t 19585 (.skipT 5) (.skipT 2))))))) (.cut .t 19592 (.cut .a 16 .leaf (.cut .t 19589
    (.cut .t 19587 (.skipT 3) (.cut .a 17 .leaf (.cut .t 19588 (.skipT 2) (.skipT 19)))) .leaf)) .leaf))))
    .leaf))))) (.cut .a 13 .leaf (.cut .t 19690 (.cut .a 14 .leaf (.cut .t 19644 (.cut .c 6 .leaf (.cut .t 19621
    .leaf (.cut .a 15 (.cut .t 19632 (.cut .t 19626 .leaf (.cut .t 19629 .leaf (.cut .c 7 (.cut .t 19630 (.skipT 2)
    (.cut .t 19631 (.skipT 67) (.skipT 2))) .leaf))) (.cut .t 19638 (.cut .t 19635 (.cut .c 7 .leaf .leaf) (.cut .c
    7 .leaf (.cut .t 19636 (.skipT 2) (.cut .t 19637 (.skipT 73) (.skipT 2))))) .leaf)) .leaf))) (.cut .c 6 .leaf
    (.cut .t 19667 (.cut .a 15 .leaf (.cut .t 19655 (.cut .t 19649 .leaf (.cut .a 16 (.cut .t 19652 .leaf (.cut .c 7
    (.cut .t 19653 (.skipT 3) (.cut .t 19654 (.skipT 2) (.skipT 5))) .leaf)) .leaf)) (.cut .t 19661 (.cut .a 16
    (.cut .t 19658 (.cut .c 7 (.cut .t 19656 (.skipT 2) .leaf) .leaf) (.cut .c 7 .leaf (.cut .t 19659 (.skipT 3)
    (.cut .t 19660 (.skipT 2) .leaf)))) .leaf) (.cut .a 16 (.cut .t 19664 (.cut .c 7 .leaf (.cut .t 19662 (.skipT 2)
    .leaf)) .leaf) (.cut .t 19664 (.cut .c 7 (.cut .t 19662 (.skipT 2) (.cut .a 17 (.cut .t 19663 (.skipT 7) (.skipT
    2)) .leaf)) .leaf) (.cut .c 7 (.cut .t 19665 (.skipT 3) (.cut .a 17 .leaf (.cut .t 19666 (.skipT 2) (.skipT
    71)))) .leaf)))))) (.cut .a 15 .leaf (.cut .t 19678 (.cut .t 19672 (.cut .a 16 .leaf (.cut .c 7 (.cut .t 19669
    (.cut .a 17 .leaf (.cut .t 19668 (.skipT 2) (.skipT 13))) .leaf) (.cut .t 19669 (.cut .a 17 (.cut .t 19668
    (.skipT 2) (.skipT 13)) .leaf) (.cut .t 19670 (.skipT 2) (.cut .a 17 .leaf (.cut .t 19671 (.skipT 3) (.skipT
    2))))))) (.cut .a 16 .leaf (.cut .t 19675 (.cut .c 7 .leaf (.cut .t 19673 (.skipT 103) (.cut .a 17 .leaf (.cut
    .t 19674 (.skipT 2) (.skipT 5))))) .leaf))) .leaf)))))) .leaf))) .leaf))))) .leaf))) .leaf)) .leaf))) (.cut .t
    16382 .leaf (.cut .a 9 (.cut .t 32766 .leaf (.cut .c 4 (.cut .t 65534 .leaf (.cut .t 131070 (.cut .d 4 (.cut .t
    87380 .leaf (.cut .t 104856 (.cut .t 95324 (.cut .t 91179 .leaf (.cut .t 93205 (.cut .t 92181 (.cut .t 91677
    .leaf (.cut .t 91928 (.cut .t 91802 .leaf (.cut .t 91865 (.cut .t 91833 (.cut .t 91817 (.cut .t 91809 (.cut .t
    91805 (.cut .t 91803 (.skipT 3) (.cut .t 91804 (.skipT 2) (.skipT 5))) .leaf) .leaf) .leaf) .leaf) .leaf))
    .leaf)) .leaf) .leaf)) .leaf) .leaf)) .leaf) (.cut .d 4 .leaf (.cut .t 262142 .leaf (.cut .t 524286 (.cut .t
    349524 (.cut .t 299592 .leaf (.cut .t 322638 (.cut .d 5 (.cut .t 310688 (.cut .t 305039 .leaf (.cut .t 307838
    .leaf (.cut .t 309256 (.cut .t 308545 .leaf (.cut .t 308900 (.cut .t 308722 (.cut .t 308633 (.cut .t 308589
    (.cut .t 308567 .leaf (.cut .t 308578 (.cut .t 308572 .leaf (.cut .t 308575 .leaf (.cut .t 308576 (.skipT 2)
    (.cut .t 308577 (.skipT 3) (.skipT 2))))) .leaf)) .leaf) .leaf) .leaf) .leaf)) .leaf))) .leaf) .leaf) (.cut .d 5
    .leaf .leaf))) (.cut .t 419429 (.cut .t 381299 (.cut .d 5 .leaf (.cut .t 364721 (.cut .t 356961 (.cut .t 353203
    (.cut .t 351354 .leaf (.cut .d 6 (.cut .t 352276 .leaf (.cut .t 352739 (.cut .t 352507 (.cut .t 352391 (.cut .t
    352333 .leaf (.cut .t 352362 .leaf (.cut .t 352376 (.cut .t 352369 (.cut .t 352365 .leaf (.cut .t 352367 .leaf
    (.cut .t 352368 (.skipT 2) .leaf))) (.cut .t 352372 (.cut .t 352370 (.skipT 2) .leaf) .leaf)) .leaf))) .leaf)
    .leaf) .leaf)) .leaf)) (.cut .t 355072 (.cut .d 6 .leaf (.cut .t 354135 .leaf (.cut .t 354603 .leaf (.cut .t
    354837 .leaf (.cut .t 354954 .leaf (.cut .d 7 (.cut .t 355013 .leaf (.cut .t 355042 (.cut .t 355027 (.cut .t
    355020 .leaf (.cut .t 355023 (.cut .t 355021 (.skipT 89) (.cut .t 355022 (.skipT 2) (.skipT 3))) .leaf)) .leaf)
    .leaf)) .leaf)))))) (.cut .d 6 .leaf (.cut .t 356014 (.cut .t 355542 (.cut .t 355307 (.cut .t 355189 (.cut .d 7
    .leaf (.cut .t 355130 .leaf (.cut .t 355159 .leaf (.cut .t 355174 (.cut .t 355166 (.cut .t 355162 (.cut .d 8
    (.cut .t 355160 (.skipT 2) (.cut .t 355161 (.skipT 3) (.skipT 2))) .leaf) (.cut .d 8 .leaf .leaf)) (.cut .t
    355170 (.cut .d 8 .leaf (.cut .t 355168 .leaf (.cut .t 355169 (.skipT 173) (.skipT 2)))) .leaf)) .leaf))))
    .leaf) .leaf) .leaf) .leaf)))) .leaf) .leaf)) .leaf) .leaf)) .leaf))))) .leaf)) .leaf))))) .leaf))))))))))))
    (.skipS 2))) (.cut .t 254 (.cut .c 2 .leaf (.cut .s 21 (.skipS 3) (.skipS 2))) .leaf)))) (.cut .a 4 .leaf (.cut
    .t 126 (.cut .s 25 (.cut .t 84 (.cut .s 23 (.cut .c 2 (.cut .a 5 .leaf (.cut .t 72 (.cut .b 3 .leaf (.cut .t 67
    (.cut .d 2 .leaf (.cut .a 6 .leaf (.cut .t 64 (.cut .t 63 (.skipT 3) (.skipT 2)) (.cut .t 65 (.skipT 5)
    .leaf)))) .leaf)) .leaf)) (.cut .a 5 (.cut .t 72 (.cut .b 3 .leaf (.cut .t 67 (.cut .d 2 .leaf (.cut .t 64 (.cut
    .t 63 (.skipT 3) (.skipT 2)) (.cut .t 65 (.skipT 5) (.cut .t 66 (.skipT 2) (.cut .c 3 (.cut .b 4 .leaf (.cut .e
    2 .leaf (.cut .d 3 .leaf (.cut .b 5 .leaf .leaf)))) (.cut .b 4 (.cut .e 2 .leaf (.cut .d 3 .leaf .leaf))
    .leaf)))))) (.cut .d 2 .leaf (.cut .t 69 (.cut .t 68 (.skipT 2) (.skipT 3)) .leaf)))) .leaf) (.cut .t 72 (.cut
    .b 3 (.cut .t 67 (.cut .d 2 (.cut .a 6 .leaf (.cut .t 64 (.cut .t 63 (.skipT 3) (.skipT 2)) (.cut .t 65 (.skipT
    5) (.cut .t 66 (.skipT 2) (.cut .a 7 (.cut .c 3 .leaf (.cut .e 2 .leaf .leaf)) (.cut .c 3 (.cut .e 2 .leaf
    .leaf) .leaf)))))) (.cut .a 6 (.cut .t 64 .leaf (.cut .t 65 (.skipT 5) (.cut .t 66 (.skipT 2) .leaf))) .leaf))
    (.cut .d 2 (.cut .a 6 .leaf (.cut .t 69 (.cut .t 68 (.skipT 2) (.skipT 3)) (.cut .t 70 (.skipT 2) .leaf))) (.cut
    .a 6 (.cut .t 69 (.cut .t 68 (.skipT 2) (.skipT 3)) (.cut .t 70 (.skipT 2) .leaf)) .leaf))) (.cut .t 67 .leaf
    (.cut .d 2 (.cut .a 6 (.cut .t 69 .leaf (.cut .t 70 (.skipT 2) (.cut .t 71 .leaf (.skipT 2)))) .leaf) .leaf)))
    (.cut .b 3 (.cut .t 78 (.cut .d 2 .leaf (.cut .a 6 .leaf (.cut .t 75 (.cut .t 73 .leaf (.cut .a 7 (.cut .t 74
    (.skipT 2) (.skipT 3)) (.cut .t 74 (.skipT 2) (.skipT 3)))) (.cut .t 76 (.skipT 2) (.cut .a 7 (.cut .t 77
    (.skipT 7) (.skipT 2)) (.cut .t 77 (.skipT 7) (.skipT 2))))))) (.cut .d 2 .leaf (.cut .a 6 .leaf (.cut .t 81
    (.cut .t 79 (.cut .a 7 .leaf (.cut .c 3 .leaf (.cut .a 8 (.cut .e 2 (.cut .d 3 .leaf (.cut .c 4 .leaf .leaf))
    .leaf) .leaf))) (.cut .a 7 .leaf (.cut .c 3 .leaf (.cut .t 80 (.skipT 2) (.skipT 3))))) .leaf)))) (.cut .t 78
    (.cut .d 2 (.cut .a 6 (.cut .t 75 (.cut .t 73 (.cut .c 3 (.cut .b 4 .leaf .leaf) .leaf) (.cut .t 74 (.skipT 2)
    (.skipT 3))) (.cut .t 76 (.skipT 2) (.cut .t 77 (.skipT 7) (.skipT 2)))) (.cut .t 75 .leaf (.cut .t 76 (.skipT
    2) (.cut .a 7 (.cut .t 77 (.skipT 7) (.skipT 2)) .leaf)))) .leaf) (.cut .d 2 (.cut .a 6 .leaf (.cut .t 81 (.cut
    .t 79 (.cut .a 7 (.cut .c 3 (.cut .b 4 (.cut .e 2 .leaf .leaf) .leaf) .leaf) .leaf) (.cut .a 7 (.cut .c 3 (.cut
    .b 4 .leaf (.cut .t 80 (.skipT 2) (.skipT 3))) (.cut .b 4 (.cut .t 80 (.skipT 2) (.skipT 3)) .leaf)) (.cut .c 3
    (.cut .b 4 (.cut .t 80 (.skipT 2) (.skipT 3)) .leaf) .leaf))) (.cut .a 7 (.cut .t 82 (.skipT 2) (.cut .c 3 (.cut
    .b 4 .leaf (.cut .t 83 (.cut .e 2 .leaf (.cut .b 5 .leaf .leaf)) (.skipT 2))) (.cut .b 4 (.cut .t 83 (.cut .e 2
    .leaf (.cut .c 4 .leaf .leaf)) (.skipT 2)) (.cut .t 83 .leaf (.skipT 2))))) (.cut .t 82 (.skipT 2) (.cut .c 3
    (.cut .b 4 (.cut .t 83 (.cut .a 8 .leaf (.cut .e 2 (.cut .a 9 .leaf (.cut .a 10 .leaf (.cut .a 11 .leaf (.cut .a
    12 .leaf (.cut .a 13 .leaf .leaf))))) .leaf)) (.skipT 2)) (.cut .t 83 .leaf (.skipT 2))) (.cut .b 4 (.cut .t 83
    .leaf (.skipT 2)) .leaf)))))) (.cut .a 6 (.cut .t 81 .leaf (.cut .t 82 (.skipT 2) (.cut .c 3 (.cut .b 4 (.cut .t
    83 .leaf (.skipT 2)) .leaf) .leaf))) .leaf))))))) (.cut .c 2 .leaf (.cut .a 5 .leaf (.cut .s 24 (.skipS 2)
    (.skipS 5))))) (.cut .s 23 (.cut .c 2 .leaf (.cut .a 5 .leaf (.cut .t 101 (.cut .b 3 .leaf (.cut .t 92 (.cut .d
    2 (.cut .a 6 .leaf (.cut .t 88 (.cut .t 86 (.cut .a 7 (.cut .c 3 .leaf (.cut .b 4 .leaf (.cut .t 85 (.skipT 5)
    (.skipT 2)))) (.cut .c 3 (.cut .b 4 .leaf (.cut .t 85 (.skipT 5) (.skipT 2))) (.cut .b 4 (.cut .t 85 (.skipT 5)
    (.skipT 2)) .leaf))) (.cut .a 7 .leaf (.cut .c 3 (.cut .b 4 .leaf (.cut .t 87 (.skipT 3) (.skipT 2))) (.cut .b 4
    (.cut .t 87 (.skipT 3) (.skipT 2)) (.cut .t 87 (.skipT 3) (.skipT 2)))))) (.cut .a 7 .leaf (.cut .t 90 (.cut .c
    3 .leaf (.cut .b 4 .leaf (.cut .t 89 (.cut .a 8 (.cut .e 2 .leaf (.cut .b 5 (.cut .c 4 .leaf .leaf) .leaf))
    (.cut .e 2 (.cut .b 5 (.cut .a 9 (.cut .c 4 .leaf .leaf) .leaf) .leaf) .leaf)) (.skipT 2)))) (.cut .c 3 .leaf
    (.cut .b 4 .leaf (.cut .t 91 (.skipT 7) (.skipT 2)))))))) (.cut .a 6 (.cut .t 88 (.cut .t 86 (.cut .c 3 (.cut .b
    4 (.cut .t 85 (.skipT 5) (.skipT 2)) (.cut .t 85 (.skipT 5) (.skipT 2))) (.cut .b 4 (.cut .t 85 (.skipT 5)
    (.skipT 2)) .leaf)) (.cut .c 3 (.cut .b 4 .leaf (.cut .t 87 (.skipT 3) (.skipT 2))) (.cut .b 4 (.cut .t 87
    (.skipT 3) (.skipT 2)) .leaf))) (.cut .t 90 (.cut .c 3 .leaf (.cut .b 4 .leaf (.cut .t 89 .leaf (.skipT 2))))
    (.cut .c 3 .leaf (.cut .b 4 .leaf (.cut .t 91 (.skipT 7) (.skipT 2)))))) (.cut .t 88 .leaf (.cut .a 7 (.cut .t
    90 .leaf (.cut .c 3 (.cut .b 4 (.cut .t 91 (.skipT 7) (.skipT 2)) .leaf) .leaf)) .leaf)))) (.cut .d 2 .leaf
    (.cut .a 6 .leaf (.cut .t 96 (.cut .a 7 (.cut .t 94 (.cut .c 3 (.cut .b 4 (.cut .t 93 (.skipT 3) (.skipT 2))
    .leaf) .leaf) (.cut .c 3 (.cut .b 4 .leaf (.cut .t 95 (.skipT 5) (.skipT 2))) .leaf)) (.cut .t 94 .leaf (.cut .c
    3 (.cut .b 4 (.cut .t 95 (.skipT 5) (.skipT 2)) .leaf) .leaf))) (.cut .a 7 (.cut .t 98 (.cut .c 3 (.cut .b 4
    .leaf (.cut .t 97 (.cut .e 2 (.cut .d 3 (.cut .b 5 .leaf .leaf) .leaf) .leaf) (.skipT 2))) (.cut .b 4 (.cut .t
    97 .leaf (.skipT 2)) .leaf)) (.cut .c 3 (.cut .b 4 .leaf (.cut .t 99 (.skipT 3) .leaf)) (.cut .b 4 (.cut .t 99
    (.skipT 3) .leaf) (.cut .t 99 (.skipT 3) (.cut .t 100 (.skipT 2) .leaf))))) (.cut .t 98 (.cut .c 3 (.cut .b 4
    (.cut .t 97 (.cut .a 8 (.cut .e 2 (.cut .d 3 .leaf .leaf) .leaf) .leaf) (.skipT 2)) .leaf) .leaf) (.cut .c 3
    (.cut .b 4 (.cut .t 99 (.skipT 3) (.cut .t 100 (.skipT 2) .leaf)) (.cut .t 99 (.skipT 3) (.cut .t 100 (.skipT 2)
    (.cut .a 8 (.cut .e 2 (.cut .d 3 (.cut .b 5 .leaf .leaf) .leaf) .leaf) .leaf)))) (.cut .b 4 (.cut .t 99 (.skipT
    3) (.cut .t 100 (.skipT 2) .leaf)) .leaf))))))))) (.cut .b 3 .leaf (.cut .t 112 (.cut .d 2 .leaf (.cut .a 6
    .leaf (.cut .t 106 (.cut .a 7 (.cut .t 103 (.cut .c 3 .leaf (.cut .b 4 .leaf (.cut .t 102 (.skipT 2) (.cut .e 2
    (.cut .d 3 .leaf (.cut .b 5 .leaf (.cut .c 4 .leaf (.cut .b 6 (.cut .d 4 (.cut .c 5 .leaf .leaf) .leaf)
    .leaf)))) (.cut .d 3 (.cut .b 5 .leaf (.cut .c 4 .leaf .leaf)) (.cut .b 5 (.cut .c 4 (.cut .d 4 (.cut .e 3 .leaf
    .leaf) .leaf) .leaf) .leaf)))))) (.cut .c 3 .leaf (.cut .b 4 .leaf (.cut .t 104 (.skipT 2) .leaf)))) (.cut .t
    103 (.cut .c 3 (.cut .b 4 .leaf (.cut .t 102 (.skipT 2) (.cut .a 8 (.cut .e 2 .leaf (.cut .d 3 .leaf (.cut .b 5
    .leaf .leaf))) (.cut .e 2 (.cut .d 3 (.cut .b 5 .leaf (.cut .a 9 .leaf .leaf)) (.cut .b 5 (.cut .a 9 .leaf
    .leaf) .leaf)) .leaf)))) (.cut .b 4 (.cut .t 102 (.skipT 2) (.cut .a 8 (.cut .e 2 .leaf (.cut .d 3 .leaf (.cut
    .c 4 (.cut .d 4 .leaf .leaf) .leaf))) (.cut .e 2 (.cut .d 3 (.cut .a 9 .leaf .leaf) .leaf) .leaf))) .leaf))
    (.cut .c 3 (.cut .b 4 .leaf (.cut .t 104 (.skipT 2) (.cut .t 105 (.skipT 3) (.skipT 2)))) (.cut .b 4 (.cut .t
    104 (.skipT 2) (.cut .t 105 (.skipT 3) (.skipT 2))) (.cut .t 104 (.skipT 2) (.cut .t 105 (.skipT 3) (.skipT
    2))))))) (.cut .a 7 .leaf (.cut .t 109 (.cut .c 3 .leaf (.cut .b 4 .leaf (.cut .t 107 (.cut .a 8 (.cut .e 2
    (.cut .d 3 .leaf (.cut .b 5 .leaf .leaf)) (.cut .d 3 (.cut .b 5 .leaf .leaf) .leaf)) .leaf) (.cut .t 108 (.skipT
    2) (.cut .a 8 .leaf (.cut .d 3 (.cut .e 2 (.cut .b 5 .leaf (.cut .a 9 .leaf (.cut .c 4 .leaf (.cut .a 10 .leaf
    (.cut .b 6 .leaf (.cut .a 11 (.cut .c 5 .leaf (.cut .b 7 (.cut .c 6 .leaf .leaf) .leaf)) .leaf)))))) (.cut .b 5
    (.cut .a 9 .leaf (.cut .c 4 .leaf (.cut .a 10 (.cut .c 5 (.cut .e 3 .leaf .leaf) .leaf) .leaf))) (.cut .a 9
    (.cut .c 4 .leaf .leaf) .leaf))) (.cut .e 2 (.cut .b 5 (.cut .a 9 .leaf (.cut .c 4 .leaf (.cut .a 10 (.cut .d 4
    (.cut .c 5 .leaf .leaf) .leaf) .leaf))) (.cut .a 9 (.cut .c 4 .leaf .leaf) .leaf)) .leaf))))))) (.cut .c 3 .leaf
    (.cut .b 4 .leaf (.cut .t 110 (.skipT 2) (.cut .t 111 (.skipT 3) (.skipT 2)))))))))) .leaf))))) (.cut .c 2 .leaf
    (.cut .a 5 .leaf (.cut .s 24 (.skipS 2) (.skipS 5)))))) (.cut .t 84 (.cut .c 2 .leaf (.cut .a 5 .leaf (.cut .s
    26 (.skipS 2) (.cut .t 72 (.cut .s 27 (.skipS 3) (.skipS 2)) .leaf)))) .leaf)) .leaf)))))))) (.cut .t 30 (.cut
    .a 3 (.cut .t 20 .order .leaf) (.cut .t 20 .order (.cut .s 58 (.cut .b 2 (.cut .s 38 (.cut .t 24 .order .leaf)
    .order) (.cut .s 38 (.cut .t 24 .order (.cut .a 4 (.cut .s 32 (.cut .t 27 .order (.cut .c 2 .leaf (.cut .s 30
    (.cut .t 28 .order (.cut .t 29 .order (.skipT 2))) .order))) .order) (.cut .s 32 (.cut .t 27 .order (.cut .c 2
    (.cut .a 5 (.cut .s 30 (.cut .t 28 .order (.cut .t 29 .order (.skipT 2))) .order) (.cut .s 30 (.cut .t 28 .order
    (.cut .t 29 .order (.skipT 2))) .order)) (.cut .a 5 (.cut .s 30 .leaf .order) .leaf))) .order))) .order))
    .order))) (.cut .a 3 .leaf (.cut .s 58 (.cut .t 62 (.cut .b 2 .leaf (.cut .s 38 (.cut .t 41 (.cut .a 4 .leaf
    (.cut .s 32 (.cut .t 35 (.cut .c 2 (.cut .a 5 (.cut .t 32 (.cut .s 30 (.cut .s 29 (.cut .b 3 .leaf (.cut .t 31
    (.cut .d 2 (.cut .e 2 (.cut .b 4 .leaf .leaf) .leaf) .leaf) (.skipT 2))) (.skipS 2)) (.cut .b 3 .leaf (.cut .t
    31 .order (.skipT 2)))) (.cut .s 30 (.cut .t 33 (.skipT 3) .leaf) .leaf)) (.cut .t 32 (.cut .s 30 (.cut .s 29
    (.cut .b 3 (.cut .t 31 .leaf (.skipT 2)) .leaf) (.skipS 2)) (.cut .b 3 (.cut .t 31 .order (.skipT 2)) (.cut .t
    31 .order (.skipT 2)))) (.cut .s 30 (.cut .t 33 (.skipT 3) (.cut .s 29 (.cut .b 3 (.cut .t 34 (.skipT 2) (.skipT
    5)) (.cut .t 34 (.skipT 2) (.skipT 5))) (.skipS 2))) (.cut .t 33 (.skipT 3) (.cut .b 3 .leaf (.cut .s 31 (.cut
    .t 34 (.skipT 2) (.skipT 5)) (.skipS 2))))))) (.cut .a 5 (.cut .t 32 (.cut .s 30 (.cut .s 29 .leaf (.skipS 2))
    (.cut .b 3 (.cut .t 31 .order (.skipT 2)) (.cut .t 31 .order (.skipT 2)))) (.cut .s 30 (.cut .t 33 (.skipT 3)
    (.cut .s 29 (.cut .b 3 (.cut .t 34 (.skipT 2) (.skipT 5)) .leaf) (.skipS 2))) (.cut .t 33 (.skipT 3) (.cut .b 3
    (.cut .s 31 (.cut .t 34 (.skipT 2) (.skipT 5)) (.skipS 2)) (.cut .s 31 (.cut .t 34 (.skipT 2) (.skipT 5))
    (.skipS 2)))))) (.cut .t 32 .leaf (.cut .s 30 .leaf (.cut .t 33 (.skipT 3) (.cut .b 3 (.cut .s 31 (.cut .t 34
    (.skipT 2) (.skipT 5)) (.skipS 2)) .leaf)))))) (.cut .c 2 (.cut .a 5 .leaf (.cut .s 30 (.cut .t 38 (.cut .s 29
    (.cut .b 3 (.cut .t 36 (.skipT 2) .leaf) (.cut .t 36 (.skipT 2) (.cut .t 37 (.cut .a 6 (.cut .d 2 .leaf (.cut .e
    2 (.cut .b 4 .leaf (.cut .b 5 (.cut .d 3 .leaf (.cut .d 4 .leaf .leaf)) .leaf)) .leaf)) (.cut .d 2 (.cut .e 2
    (.cut .a 7 (.cut .b 4 .leaf (.cut .b 5 .leaf .leaf)) (.cut .b 4 (.cut .a 8 .leaf .leaf) .leaf)) .leaf) .leaf))
    (.skipT 2)))) (.skipS 2)) (.cut .s 29 (.cut .b 3 .leaf (.cut .t 39 (.skipT 3) (.cut .a 6 .leaf (.cut .t 40
    (.skipT 2) .leaf)))) (.skipS 2))) (.cut .t 38 (.cut .b 3 .leaf (.cut .s 31 (.cut .t 36 (.skipT 2) (.cut .t 37
    (.cut .a 6 .leaf (.cut .d 2 .leaf (.cut .e 2 .leaf (.cut .a 7 .leaf (.cut .b 4 .leaf .leaf))))) (.skipT 2)))
    (.skipS 2))) .leaf))) (.cut .a 5 (.cut .s 30 (.cut .t 38 (.cut .s 29 (.cut .b 3 (.cut .t 36 (.skipT 2) (.cut .t
    37 (.cut .d 2 .leaf (.cut .e 2 .leaf (.cut .c 3 .leaf .leaf))) (.skipT 2))) (.cut .t 36 (.skipT 2) (.cut .t 37
    .leaf (.skipT 2)))) (.skipS 2)) (.cut .s 29 (.cut .b 3 .leaf (.cut .t 39 (.skipT 3) (.cut .t 40 (.skipT 2) (.cut
    .d 2 .leaf (.cut .e 2 (.cut .c 3 .leaf (.cut .b 4 .leaf .leaf)) (.cut .c 3 (.cut .b 4 .leaf .leaf) .leaf))))))
    (.skipS 2))) (.cut .t 38 (.cut .b 3 .leaf (.cut .s 31 (.cut .t 36 (.skipT 2) (.cut .t 37 (.cut .d 2 (.cut .e 2
    .leaf (.cut .c 3 .leaf (.cut .b 4 .leaf .leaf))) (.cut .e 2 (.cut .c 3 .leaf (.cut .b 4 .leaf .leaf)) .leaf))
    (.skipT 2))) (.skipS 2))) .leaf)) (.cut .s 30 (.cut .t 38 (.cut .s 29 .leaf (.skipS 2)) (.cut .s 29 (.cut .b 3
    (.cut .t 39 (.skipT 3) (.cut .a 6 (.cut .t 40 (.skipT 2) (.cut .d 2 .leaf (.cut .e 2 (.cut .c 3 (.cut .d 3 .leaf
    .leaf) .leaf) .leaf))) (.cut .t 40 (.skipT 2) .leaf))) .leaf) (.skipS 2))) (.cut .t 38 (.cut .b 3 (.cut .s 31
    (.cut .t 36 (.skipT 2) (.cut .t 37 (.cut .a 6 (.cut .d 2 (.cut .e 2 .leaf (.cut .c 3 .leaf .leaf)) .leaf) .leaf)
    (.skipT 2))) (.skipS 2)) (.cut .s 31 .leaf (.skipS 2))) (.cut .b 3 (.cut .s 31 (.cut .t 39 (.skipT 3) (.cut .a 6
    .leaf (.cut .t 40 (.skipT 2) (.cut .d 2 .leaf (.cut .a 7 (.cut .e 2 .leaf (.cut .c 3 .leaf (.cut .c 4 (.cut .d 3
    .leaf .leaf) .leaf))) (.cut .e 2 (.cut .c 3 .leaf (.cut .a 8 .leaf (.cut .a 9 .leaf (.cut .c 4 (.cut .d 3 .leaf
    (.cut .a 10 .leaf .leaf)) (.cut .d 3 (.cut .a 10 .leaf .leaf) .leaf))))) (.cut .c 3 (.cut .a 8 .leaf .leaf)
    .leaf))))))) (.skipS 2)) (.cut .s 31 (.cut .t 39 (.skipT 3) (.cut .a 6 (.cut .t 40 (.skipT 2) (.cut .d 2 (.cut
    .e 2 (.cut .c 3 .leaf (.cut .b 4 (.cut .c 4 .leaf .leaf) .leaf)) .leaf) .leaf)) .leaf)) (.skipS 2)))))))) (.cut
    .t 35 (.cut .c 2 (.cut .a 5 .leaf (.cut .s 35 (.cut .t 32 .order (.cut .t 33 .order (.cut .s 33 (.skipS 3)
    .leaf))) .order)) (.cut .a 5 (.cut .s 35 (.cut .t 32 .order (.cut .t 33 .order (.cut .s 33 (.skipS 3) (.cut .b 3
    .leaf (.cut .t 34 .order (.skipT 5)))))) .order) (.cut .s 35 (.cut .t 32 .order (.cut .t 33 .order (.cut .s 33
    (.skipS 3) (.cut .b 3 (.cut .t 34 .order (.skipT 5)) (.cut .t 34 .order (.skipT 5)))))) .order))) (.cut .c 2
    .leaf (.cut .a 5 .leaf (.cut .s 35 (.cut .t 38 (.cut .s 33 (.skipS 3) (.cut .b 3 (.cut .t 36 (.skipT 2) (.cut .s
    34 (.skipS 2) (.skipS 5))) (.cut .t 36 (.skipT 2) (.cut .s 34 (.skipS 2) (.skipS 5))))) (.cut .s 33 (.skipS 3)
    (.cut .b 3 .leaf (.cut .s 34 (.skipS 2) (.skipS 5))))) (.cut .t 38 (.cut .b 3 .leaf (.cut .t 36 .order (.cut .s
    36 (.skipS 2) (.cut .t 37 .order (.skipT 2))))) (.cut .b 3 .leaf (.cut .s 36 (.skipS 2) .leaf))))))))) (.cut .a
    4 .leaf (.cut .s 32 (.cut .t 50 (.cut .c 2 .leaf (.cut .a 5 (.cut .s 30 (.cut .t 45 (.cut .s 29 (.cut .b 3 .leaf
    (.cut .t 43 (.cut .t 42 (.skipT 2) .leaf) .leaf)) (.skipS 2)) .leaf) .leaf) (.cut .s 30 (.cut .t 45 (.cut .s 29
    (.cut .b 3 (.cut .t 43 (.cut .a 6 (.cut .t 42 (.skipT 2) .leaf) (.cut .t 42 (.skipT 2) (.cut .d 2 (.cut .a 7
    .leaf (.cut .e 2 (.cut .c 3 .leaf (.cut .a 8 .leaf (.cut .a 9 .leaf (.cut .c 4 .leaf (.cut .a 10 (.cut .c 5
    .leaf (.cut .c 6 .leaf .leaf)) .leaf))))) (.cut .c 3 (.cut .a 8 .leaf .leaf) .leaf))) .leaf))) (.cut .a 6 .leaf
    (.cut .t 44 (.skipT 2) (.skipT 3)))) (.cut .t 43 .leaf (.cut .a 6 (.cut .t 44 (.skipT 2) (.skipT 3)) .leaf)))
    (.skipS 2)) (.cut .s 29 (.cut .b 3 (.cut .t 47 (.cut .a 6 .leaf (.cut .t 46 (.skipT 2) .leaf)) .leaf) (.cut .t
    47 (.cut .a 6 (.cut .t 46 (.skipT 2) (.cut .d 2 (.cut .c 3 .leaf (.cut .b 4 .leaf (.cut .e 2 .leaf (.cut .b 5
    .leaf (.cut .c 4 (.cut .e 3 (.cut .b 6 .leaf .leaf) .leaf) .leaf))))) (.cut .c 3 (.cut .b 4 (.cut .e 2 .leaf
    .leaf) .leaf) .leaf))) (.cut .t 46 (.skipT 2) (.cut .d 2 (.cut .a 7 (.cut .c 3 (.cut .b 4 (.cut .e 2 .leaf
    .leaf) .leaf) .leaf) .leaf) .leaf))) (.cut .a 6 (.cut .t 48 (.skipT 2) (.cut .d 2 .leaf (.cut .t 49 (.skipT 7)
    (.skipT 2)))) (.cut .t 48 (.skipT 2) (.cut .d 2 (.cut .t 49 (.skipT 7) (.skipT 2)) (.cut .t 49 (.skipT 7)
    (.skipT 2))))))) (.skipS 2))) (.cut .t 45 (.cut .b 3 (.cut .s 31 (.cut .t 43 (.cut .a 6 .leaf (.cut .t 42
    (.skipT 2) .leaf)) .leaf) (.skipS 2)) (.cut .s 31 (.cut .t 43 (.cut .a 6 (.cut .t 42 (.skipT 2) (.cut .d 2 .leaf
    (.cut .e 2 (.cut .c 3 .leaf (.cut .b 4 .leaf .leaf)) (.cut .c 3 (.cut .b 4 (.cut .d 3 (.cut .e 3 .leaf .leaf)
    .leaf) .leaf) .leaf)))) (.cut .t 42 (.skipT 2) (.cut .d 2 (.cut .a 7 (.cut .e 2 (.cut .c 3 (.cut .b 4 .leaf
    .leaf) .leaf) .leaf) .leaf) .leaf))) (.cut .a 6 (.cut .t 44 (.skipT 2) (.skipT 3)) (.cut .t 44 (.skipT 2)
    (.skipT 3)))) (.skipS 2))) (.cut .b 3 .leaf (.cut .s 31 (.cut .t 47 (.cut .a 6 .leaf (.cut .t 46 (.skipT 2)
    (.cut .d 2 .leaf (.cut .a 7 (.cut .c 3 .leaf (.cut .b 4 .leaf (.cut .e 2 .leaf .leaf))) (.cut .c 3 (.cut .b 4
    .leaf (.cut .e 2 .leaf .leaf)) (.cut .b 4 (.cut .e 2 .leaf .leaf) .leaf)))))) (.cut .a 6 .leaf (.cut .t 48
    (.skipT 2) .leaf))) (.skipS 2))))))) (.cut .c 2 .leaf (.cut .a 5 .leaf (.cut .s 30 (.cut .t 55 (.cut .s 29 (.cut
    .b 3 .leaf (.cut .t 52 (.cut .a 6 .leaf (.cut .d 2 (.cut .t 51 (.skipT 3) (.skipT 2)) (.cut .t 51 (.skipT 3)
    (.skipT 2)))) (.cut .a 6 .leaf (.cut .t 53 (.cut .d 2 .leaf (.cut .a 7 (.cut .c 3 .leaf (.cut .b 4 .leaf (.cut
    .e 2 .leaf (.cut .b 5 .leaf (.cut .d 3 .leaf (.cut .c 4 (.cut .b 6 .leaf (.cut .e 3 .leaf .leaf)) .leaf))))))
    (.cut .c 3 (.cut .b 4 .leaf (.cut .e 2 .leaf (.cut .a 8 .leaf (.cut .b 5 (.cut .a 9 (.cut .d 3 .leaf .leaf)
    .leaf) .leaf)))) (.cut .b 4 (.cut .e 2 .leaf (.cut .a 8 .leaf .leaf)) (.cut .e 2 (.cut .a 8 (.cut .b 5 (.cut .d
    3 .leaf (.cut .c 4 .leaf .leaf)) (.cut .d 3 (.cut .c 4 (.cut .b 6 .leaf .leaf) .leaf) .leaf)) .leaf) .leaf)))))
    (.cut .d 2 .leaf (.cut .t 54 (.skipT 2) (.skipT 5))))))) (.skipS 2)) .leaf) .leaf)))) (.cut .t 50 (.cut .c 2
    .leaf (.cut .a 5 .leaf (.cut .s 35 (.cut .t 45 (.cut .s 33 (.skipS 3) (.cut .b 3 .leaf (.cut .t 43 (.cut .s 34
    (.skipS 2) (.skipS 5)) .leaf))) .leaf) .leaf))) .leaf)))) (.cut .t 41 (.cut .a 4 .leaf (.cut .t 35 .order (.cut
    .s 46 (.cut .c 2 .leaf (.cut .a 5 .leaf (.cut .s 42 (.cut .t 38 .order .leaf) .order))) .order))) .leaf)))
    .leaf) .leaf))))) (initial 13) = true := by decide +kernel

end FivePrimeRatios

open FivePrimeRatios

set_option maxHeartbeats 1500000 in
theorem OMA.solution : OMA.R_OeisA63880_unique_primitive_108_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro q r s t a b c d f h hr hs ht hqr hrs hst ha hb hc hd hf
  have hcases : (q = 7 ∧ r = 11) ∨ (q = 7 ∧ r = 13) := by
    obtain ⟨rfl,h⟩ := h
    all_goals interval_cases r <;> first | decide | norm_num at hr
  change value 3 a * value q b * value r c * value s d * value t f ≠ 2
  rcases hcases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact apply_tree (by decide) hr hs ht hrs hst ha hb hc hd hf accepted_7_11
  · exact apply_tree (by decide) hr hs ht hrs hst ha hb hc hd hf accepted_7_13

import OMAReductions.R_OeisA63880_unique_primitive_108_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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

/-- Indices enumerate the possible primes greater than 5, skipping
all multiples of 2, 3 and 5. -/
private def digit (n : ℕ) : ℕ :=
  match n with
  | 0 => 1 | 1 => 7 | 2 => 11 | 3 => 13
  | 4 => 17 | 5 => 19 | 6 => 23 | _ => 29

private def point (n : ℕ) := 30*(n/8) + digit (n%8)

private theorem point_mono : StrictMono point := by
  apply strictMono_nat_of_lt_succ
  intro n
  have hw : ∀ i : Fin 8, digit i.val < 30*((i.val+1)/8) + digit ((i.val+1)%8) := by decide
  have h := hw ⟨n%8,by omega⟩
  change digit (n%8) < 30*((n%8+1)/8) + digit ((n%8+1)%8) at h
  unfold point
  rw [show (n+1)%8 = (n%8+1)%8 by omega]
  omega

private theorem index {p : ℕ} (hp : p.Prime) (h : 5 < p) : ∃ i, point i = p := by
  have nd (d : ℕ) (hd : 2 ≤ d) (hu : d ≤ 5) : p % d ≠ 0 := by
    intro e
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero e) with hh|hh <;> omega
  have tab : ∀ r : Fin 30, r.val % 2 ≠ 0 → r.val % 3 ≠ 0 → r.val % 5 ≠ 0 →
      ∃ i : Fin 8, digit i.val = r.val := by decide
  have h2 := nd 2 (by decide) (by decide)
  have h3 := nd 3 (by decide) (by decide)
  have h5 := nd 5 (by decide) (by decide)
  obtain ⟨i,hi⟩ := tab ⟨p%30,by omega⟩ (by change (p%30)%2 ≠ 0; omega)
    (by change (p%30)%3 ≠ 0; omega) (by change (p%30)%5 ≠ 0; omega)
  change digit i.val = p%30 at hi
  refine ⟨8*(p/30)+i.val, ?_⟩
  unfold point
  rw [show (8*(p/30)+i.val)%8 = i.val by omega,hi]
  omega

private def convert (b : Interval) : Interval :=
  ⟨point b.lo, if b.hi = 0 then 0 else point b.hi⟩

private theorem convert_mem {b : Interval} {j : ℕ} (h : b.contains j) :
    (convert b).contains (point j) := by
  refine ⟨point_mono.monotone h.1, ?_⟩
  by_cases hh : b.hi = 0
  · exact Or.inl (by simp [convert,hh])
  · exact Or.inr (by simpa [convert,hh] using point_mono.monotone (h.2.resolve_left hh))

private def boxPair (q r : ℕ) (B : Box) : Pair :=
  ((((fixed 3 B.a).mul (fixed q B.b)).mul (fixed r B.c)).mul
    (vary (convert B.s) B.d)).mul (vary (convert B.t) B.e)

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
  | cut (i : Axis) (pivot : ℕ) (left right : Tree)

private def middle (B : Box) (i : Axis) (pivot : ℕ) : ℕ :=
  if pivot ≠ 0 then pivot else
  let b := B.get i
  match i with
  | .s | .t => if b.hi = 0 then 2*b.lo else (2*b.lo*b.hi)/(b.lo+b.hi)
  | _ => b.lo

private def axis (j : ℕ) : Axis :=
  if j = 10 ∨ j = 8 then .t else if j = 9 then .s else if j = 14 then .d
  else if j = 11 then .a else if j = 12 then .b else if j = 13 then .c else .e

/-- Each small subtree is a natural literal, read from the low end by nibbles.
The tag of each node dictates a terminal test or an axis to bisect.
Tag 8 specifies an explicit cutoff for the last prime. A short or extended count
identifies the first child and the rest is the second. -/
private def unpack : ℕ → ℕ → Tree
  | 0, _ => .leaf
  | n+1, z =>
    let tag := z % 16
    let v := z / 16
    if tag < 8 then
      if tag = 0 then .leaf
      else if tag = 1 then .order
      else if tag = 2 then .skipS 7
      else if tag = 3 then .skipT 7
      else if tag = 4 then .skipS 11
      else if tag = 5 then .skipT 11
      else if tag = 6 then .skipS (v % 65536)
      else .skipT (v % 65536)
    else
      let pivot := if tag = 8 then v%268435456 else 0
      let v := if tag = 8 then v/268435456 else v
      let u := v % 16
      let sz := if u = 0 then (v/16)%256 else u
      let d := if u = 0 then v / 4096 else v / 16
      .cut (axis tag) pivot (unpack n (d % (2^(4*sz)))) (unpack n (d / (2^(4*sz))))

private def check (q r : ℕ) : Tree → Box → Bool
  | .leaf, B => cell q r B
  | .skipS f, B => badPrime (convert B.s) f
  | .skipT f, B => badPrime (convert B.t) f
  | .order, B => decide (B.t.hi ≠ 0 ∧ B.t.hi ≤ B.s.lo)
  | .cut i pivot l t, B =>
    let k := middle B i pivot
    check q r l (B.put i ⟨(B.get i).lo,k⟩) &&
    check q r t (B.put i ⟨k+1,(B.get i).hi⟩)

private theorem check_sound {q r : ℕ} (hq : 2≤q) (hr : 2≤r) (t : Tree)
    (B : Box) (v : Axis → ℕ) (h : Inside B v) (hs : (point (v .s)).Prime) (ht : (point (v .t)).Prime)
    (hst : v .s < v .t) (hd : 2≤v .d) (he : 2≤v .e)
    (yes : check q r t B=true) :
    value 3 (v .a) * value q (v .b) * value r (v .c) * value (point (v .s)) (v .d) *
      value (point (v .t)) (v .e) ≠ 2 := by
  induction t generalizing B with
  | leaf =>
    intro eqn
    have cert := ((((fixed_good (by decide : 2≤3) (h .a)).mul (fixed_good hq (h .b))).mul
      (fixed_good hr (h .c))).mul (vary_good hs hd (convert_mem (h .s)) (h .d))).mul
      (vary_good ht he (convert_mem (h .t)) (h .e))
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
  | skipS f => exact (bad_sound hs (convert_mem (h .s)) yes).elim
  | skipT f => exact (bad_sound ht (convert_mem (h .t)) yes).elim
  | order =>
    have hl : B.s.lo ≤ v .s := (h .s).1
    have hu : B.t.hi = 0 ∨ v .t ≤ B.t.hi := (h .t).2
    obtain ⟨hn,hle⟩ := of_decide_eq_true yes
    omega
  | cut i pivot l t il it =>
    let k := middle B i pivot
    obtain ⟨hl,ht'⟩ := Bool.and_eq_true_iff.mp yes
    by_cases atLeft : v i ≤ k
    · exact il _ (inside_put h i ⟨(B.get i).lo,k⟩ ⟨(h i).1,Or.inr atLeft⟩) hl
    · exact it _ (inside_put h i ⟨k+1,(B.get i).hi⟩ ⟨by change k+1 ≤ v i; omega,(h i).2⟩) ht'

private def initial (r : ℕ) (X : Interval) : Box :=
  ⟨X, ⟨2,0⟩, ⟨2,0⟩, ⟨2,0⟩, ⟨2,0⟩, ⟨r+1,0⟩, ⟨r+2,0⟩⟩


private def Covered (q r : ℕ) (B : Box) := ∃ t, check q r t B = true

private theorem bisect {q r : ℕ} {B : Box} (i : Axis) (pivot : ℕ)
    (hl : Covered q r (B.put i ⟨(B.get i).lo,middle B i pivot⟩))
    (hr : Covered q r (B.put i ⟨middle B i pivot+1,(B.get i).hi⟩)) :
    Covered q r B := by
  obtain ⟨l,hl⟩ := hl
  obtain ⟨r,hr⟩ := hr
  exact ⟨.cut i pivot l r, Bool.and_eq_true_iff.mpr ⟨hl,hr⟩⟩

private lemma apply_tree {q r s t a b c d f u : ℕ} (hq : 2 ≤ q) (hr : r.Prime) (hs : s.Prime)
    (ht : t.Prime) (hrs : r < s) (hst : s < t)
    {X : Interval} (ha : X.contains a) (hb : 2 ≤ b) (hc : 2 ≤ c) (hd : 2 ≤ d) (hf : 2 ≤ f)
    (hr5 : 5 < r) (hu : point u ≤ r) (hT : Covered q r (initial u X)) :
    value 3 a * value q b * value r c * value s d * value t f ≠ 2 := by
  obtain ⟨T,hT⟩ := hT
  obtain ⟨i,rfl⟩ := index hs (by omega)
  obtain ⟨j,rfl⟩ := index ht (by omega)
  have lui := point_mono.lt_iff_lt.mp (lt_of_le_of_lt hu hrs)
  have lij := point_mono.lt_iff_lt.mp hst
  let v : Axis → ℕ
    | .a => a | .b => b | .c => c | .d => d | .e => f | .s => i | .t => j
  have h : Inside (initial u X) v := by
    intro z
    cases z
    · exact ha
    · exact ⟨hb, Or.inl rfl⟩
    · exact ⟨hc, Or.inl rfl⟩
    · exact ⟨hd, Or.inl rfl⟩
    · exact ⟨hf, Or.inl rfl⟩
    · exact ⟨lui, Or.inl rfl⟩
    · exact ⟨show u+2 ≤ j by omega, Or.inl rfl⟩
  exact check_sound hq hr.two_le T _ v h hs ht lij hd hf hT

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_17_0 : Covered 5 17 ⟨⟨5,8⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨23,26⟩,⟨13,0⟩⟩ := by
  refine ⟨(.cut .b 0 (.cut .t 111 (.cut .t 19 (unpack 100 0x1) (.cut .s 0 (.cut .a 0 (unpack 100 0x020001f01e7d0100000208140901000001e801100000168bd300a) (.cut .t 32 (unpack 100 0x0) (.cut .c 0 (unpack 100 0x020031a4e01a00100000288bb010000027800100000218bb2e09330000002b8) (unpack 100
    0x2001f01d01000006e80001d400000698ee010000068800010000065801ee00000668180d01a00050100000598b000005a8150e000100000578b0000058805100000558be220d400000005e84c0b01000005480000d701a000d70001d4f7aee01000003f800001a4e7aad01a310000004183d0be5090100000378)))) (.cut .a 0 (unpack 100
    0x00001a00001f4e7aad01000001b81a0000001d80001f01e7d01000001d814090110000015801100000158b9180d5a0000001e8) (.cut .t 80 (.cut .t 28 (unpack 100 0x0) (.cut .c 0 (unpack 100 0x03010000022800001f4e7aab0100000208001000001d8bb2e00000023805010000025803100000238bb0100000228001000001e8bb2f0000002683b09) (.cut .s 0
    (unpack 100 0x3000d75a01a0001175000004d8fe01a0001e01f01a01a01e100000004b81c0d010000048800031a4e01000004480501000004280000d75a8e150a1a0d2f0000004683b0b01000004080000001d4f0100000338110000003481d0e0001a4a01ead2e0000003583a0b0100000318) (unpack 100
    0x00031a4e01000004480501000004280000d75a8e150a1a0d01a0001f01a01e01000003e80001f01000003c8001a4e140a190d310a360b01000003a80501000003080001f01e7aad17000000318230b01000002e8a7000000468)))) (unpack 100 0x0))))) (unpack 100 0x0)) (.cut .t 0 (unpack 100 0x0) (.cut .s 0 (.cut .a 0 (.cut .t 0 (unpack 100 0x0) (.cut
    .c 0 (unpack 100 0x20001e01c01f00001e4c7faa01c01000009680001e01f700000918110c01000009080000177001175acc01000008b803100000888bc260000008d8320e01000008780001000007b801ee000007c8180c01000007580001000004780001f4a7e01000004581e0000004882a0cd6000000988e209) (.cut .s 0 (.cut .t 0 (unpack 100 0x0) (.cut .b 0 (.cut
    .t 21192 (.cut .t 749 (unpack 100 0x0) (.cut .c 0 (unpack 100 0x000001f400004898ee010000488801e1e000004908) (.cut .t 1742 (unpack 100 0x0) (.cut .d 0 (unpack 100 0x00001a4d01000076b8000297500007638fd01000076280000d7500006cf8fd3d0000076d8) (.cut .t 9989 (unpack 100 0x0) (.cut .c 0 (unpack 100
    0x0501000293c800100029368be010002935801e250000293d8) (.cut .t 18062 (unpack 100 0x0) (.cut .d 0 (unpack 100 0x00010004a4f80010004a4d8bd010004a4c80010004a158bd010004a148031000468f8bd4600004a508) (unpack 100
    0x0000b57500052c58fd0100052c48030100052ad800100052a98bd18000052ae8240e0100052a880001d701000527e8000537500052658fe200000527f82c0d01000526480001f01e010004e26800089750004e0f8fe2200004e2782e0d010004e0e8))))))))) (unpack 100 0x0)) (unpack 100 0x0))) (unpack 100 0x2)))) (unpack 100
    0x0200000003d7500036958fe010003694801e0100032ce801e010000718836000036a08420b470c01a4f09540d01a)) (.cut .a 0 (.cut .t 0 (unpack 100 0x003001f01a70000035801e140c0100000338019260d) (.cut .c 0 (.cut .s 0 (unpack 100
    0x0301000006180001375a8c01000005f800001a4c7aae01000005b80000100000538bee00000568180c01000005280301000003883051a400000388ee1b000000398270c86000000628) (unpack 100 0x0000100000538bc0001c01c01f01c0001f4c7a01a1900000053801c280e01000005080301000004b801ee000004c8180c010000049801c6d000000558)) (.cut .s 0 (unpack
    100 0x0000001d4f7e01000011780001f01e001175aea110d01000011380001d400000fb8ee0100000f88000100000e3801ee00000e48180d0100000d08730000011887f0c01a) (unpack 100
    0x000001e010001883803100017f78be0100017f680002575000075c8fe01000075b8400000188584c0d01a540c01a01a000001d4e7f0100000c2800001e4f7aad0100000c080031a031a4da00000b68140e0100000b480001e400000a88ed01000009e866000000c38720c01a)))) (unpack 100
    0x00000001e4f0100006f4801e0100006e880001f400004308ee01000042f838000006f58440b01a01a0001170100000c1801e0100000b581c000000c28280b7b0c01a00000001f400000fa8ee0100000f981b000001168270b2c0c01a3409bb0d01a))))), ?_⟩
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_17_1 : Covered 5 17 ⟨⟨5,8⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨27,30⟩,⟨13,0⟩⟩ := by
  refine ⟨(.cut .b 0 (.cut .t 67 (.cut .t 17 (unpack 100 0x1) (.cut .a 0 (unpack 100 0x01011000001b8001d01f01e0001f4e7a01d11000001b820090110000013801100000148b9180d4b09500000001d8) (.cut .t 24 (unpack 100 0x1) (.cut .s 0 (.cut .c 0 (unpack 100
    0x000531a4b01000001e811000000208011000001b8bb001e01a01b01000002080001f01e0001f4e7a11000001b81a0000001d8260b3e096c000000228) (.cut .t 40 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x501000004280000d75a8e01a0001f01a01eaadd01000003e80001a01e01000003b803100000398bd1e0a230b01000003880001e01000002e80001f000d75a0000d75a8e150000002e8210d01000002c83d0000002f8490b) (unpack 100
    0x0001d01f01000003d800001d4f7aae01a0000d731a000d731a8e120000003a81e0d01000003880051a051a4e01a0301a301a4eaadd1c000000388280b0100000348820000003e80000d701a01e01000002b80001f31a031a4e01a100000002b81c0d350000002d8410b)))) (.cut .c 0 (unpack 100
    0x0011000001e801100000198bb531a01b01000001e8011000001b8bb1e093a000000208) (.cut .t 59 (.cut .t 38 (unpack 100 0x0) (.cut .s 0 (unpack 100 0x0001d4f000d75a01e010000039800051a4e7aad01a03010000035800001f4e700000338110d200a250b01000003280031a031a4e01a0001e4a7d01a190000002b8250b) (unpack 100
    0x003001f01a01ea00000358140d01000003380001e0100000318001a4d140a190b01000002f84a00000036800001f01a0001f4a7e100d15000000288210b))) (unpack 100 0x0))))))) (unpack 100 0x0)) (.cut .t 0 (unpack 100 0x1) (.cut .a 0 (.cut .s 0 (.cut .t 0 (unpack 100
    0x000001f01e7000002f8110c01000002e800051a051a4ea00000328140c01000003082309470d) (.cut .c 0 (unpack 100
    0x000100000478001a4c001a01c7e01000004580000d701a000d701a8e120000004181e0c01000003f801c530000004880301000004f8001000004e8bc0001000004d8b000004e8031000004c8bc220e01a0001a01e700000488110c010000046801c630000005086f09) (.cut .s 0 (.cut .t 0 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x0001d01e01f01a31a031a4d0100000a8800001f4d700000a08110e01000009f800010000095801ee00000968180d01000008e865000000ab8) (.cut .t 0 (unpack 100 0x0) (.cut .t 0 (unpack 100 0x0) (.cut .b 0 (.cut .t 12613 (.cut .t 802 (unpack 100 0x0) (.cut .c 0 (unpack 100 0x0001e0100004618000177500003238fe1f000004668) (.cut .t
    2066 (unpack 100 0x0) (.cut .d 0 (unpack 100 0x00001d4f000d75a0000d75a8d0100008f280001f400008e68ed0100008e580001f400008138ed4c000008f48) (.cut .t 7674 (unpack 100 0x0) (.cut .c 0 (unpack 100 0x00010001ecc80310001eca8be010001ec980006b750001dfb8fe3300001ecd8) (unpack 100
    0x001d01000314380000d701a01db00031408150e01000313e80000d701000312a80001d7500031268fe200000312b82c0d010003125803010002f9680006d750002f928fe010002f9182600002f978320d0001a01d010002f33801d010002f1d81e00002f35801d2d0e010002da98))))))) (unpack 100 0x0)) (unpack 100 0x0000010002a408bcee01a140d01a)))))) (.cut .t
    73568 (.cut .t 118 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x05010000088803001175a3001175a8d120000008481e0e01000008280001000007b80001f400000778ee1b0000007c8270d62000000898) (.cut .t 384 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x000100002ae800100002ae8bd0001f731a800002ae8031a4d180e0100002ac805100002998bd01000029880501a5001f4a7d01000022e8000177500002218fd28000002308340e01000022080001e0100001b880001f400001818ee1e000001b982a0dc5000002af8) (.cut .t 693 (unpack 100 0x0) (.cut .c 0 (.cut .t 1216 (.cut .d 0 (unpack 100
    0x00001f4c01000036280001175a8c0100003608001000035a8bc010000359801c010000339849000003638000137500002b68fc) (unpack 100
    0x0001f4c0100004bf800100004bd8bc0001c01f31a031a4c01a130a01c1b0e0100004b880351a0100004ae800100004ab8be1b000004b08270c0100004aa800031000046d8bee00004708180c01000046c80001f7010000384801e01000038181c000003858280c)) (unpack 100 0x0)) (.cut .t 1470 (unpack 100 0x0) (.cut .d 0 (.cut .b 0 (unpack 100
    0x0301000062c801d010000626801d1b0000062d8) (.cut .t 2904 (.cut .t 2224 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x003001375a8d0100009b680000d7500009a78fd0100009a6830000009b8801d) (.cut .c 0 (unpack 100 0x0001170100009f7801c0100009f580001f7500009e98fc0100009e88000117500009af8fc0100009ae852000009f88) (unpack
    100 0x0001a4c001a01c7d010000b5680001d4a7c010000b5380004f7010000b4580001d75a8d010000b4382300000b4682f0c000657010000b4080002b750000b3e8fc010000b3d82a00000b41801c390d010000b2e80000d7005375a002975a0002975a8d010000af880010000ae58bd3400000afb8400c010000ae48)))) (unpack 100 0x0))) (.cut .b 0 (unpack 100
    0x00001f4e010000cf280001175a8d010000cf08000617010000cd48f0000cd58190d0001f701a001f701a8d010000ccf81c00000cd1801d2b0e010000cb3800017701a010000b2e801e1500000b308210d010000b168aa00000cf38) (.cut .t 8208 (unpack 100 0x0) (.cut .b 0 (.cut .c 0 (unpack 100 0x000100020e5801e0100020e3801e1b000020e68) (.cut .t 14046
    (.cut .t 12973 (unpack 100 0x0) (.cut .d 0 (unpack 100 0x0001370100034958031a4d0100034938000117500034788fd01000347783a00003496801d) (unpack 100
    0x00001e4d7f0100036dd80001f4a7d0100036db8000257001175a01df00036d88190e0100036d680001e01f0100036bd8000837500036b88fe22000036be82e0d0100036b780001f0100034ca80001d7500034c68fe0100034c5829000034cb8350d))) (unpack 100 0x0))) (.cut .c 0 (.cut .t 16357 (.cut .t 13201 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x0001e0100035be801e11000035c38) (.cut .t 15030 (unpack 100 0x0) (.cut .d 0 (unpack 100 0x0001c01f31a031a4c010003cd080310003cce8bc010003ccd8000c7750003cbc8fc010003cbb801c010003c6385900003cd280001f40003ab78ec) (unpack 100
    0x00005375a8c010003fe380010003fe08bc03002575a3002575a8c010003fdc81c0a01c240e010003fd88000177010003fcc801e1200003fcd81e0c010003fc580006b7010003f6a801e1200003f6b81e0c010003f63800010003d9280310003d8c8be010003d8b82200003d9382e0c))))) (unpack 100 0x0)) (.cut .t 32257 (unpack 100 0x0) (.cut .b 0 (.cut .t 39820
    (.cut .d 0 (unpack 100 0x0001f01d010008a80801d010008a75801d0100089b382b00008a81800089750007e028fd) (unpack 100
    0x001f7010009b8b8001f7001f001375a0001375a8e1500009b8b8250d010009b8980001f003d75a0003d75a8e1500009b7d8210d010009b7b80001d010009b5d801d1100009b5e81d0e010009b4e80001e40009a888ed010009a5b800001f4e010008bf5801e010008bd081e00008bf682a0d)) (unpack 100 0x0)) (.cut .t 45906 (unpack 100 0x0) (.cut .t 0 (.cut .d 0
    (unpack 100 0x00000d701000cdbc80013975a8d01000cdba8031000cda18bd01000cda08031000cbf88bd01000cbf78510000cdbd85d0c0001c01000c8868031000c87f8bc01000c87e801c01000c8588051000c7978bc01000c796801c01000c3e68560000c88880001f4000b3538ec720d) (unpack 100 0x0000001000d0a48be01000d0a38180000d0f68240c290d)) (.cut .d 0
    (.cut .c 0 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x0) (.cut .t 59942 (.cut .b 0 (unpack 100 0x0301000e3da80001f4a7d01000e3d880000d75000e3ba8fd01000e3b9801d01000e1b08460000e3db8) (.cut .t 59033 (unpack 100 0x0) (.cut .c 0 (unpack 100
    0x00029701000e7dc80001175000e7da8fc01000e7d9801c01000e7d080001f4000e79d8ec01000e79c80003575000e69a8fc620000e7dd8) (.cut .t 59578 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x00001a4d01000e8da80001f4000e8bb8ed210000e8dd8) (.cut .t 59841 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x03009775a01a0007175000e9e28fd01000e9e1801d290000e9e58) (unpack 100 0x000d701000ea258000d70017731a0017731a8c01a150000ea258250d0301000ea238b000ea24801d180c01000ea2180001f01000ea1880001f4a7d170000ea198230c01000ea1680501000ea02801c01000ea00801c1b0000ea038270d01000e9f68)))))))) (unpack 100 0x0)))) (.cut .c 0
    (.cut .b 0 (unpack 100 0x0) (.cut .t 61015 (.cut .t 59245 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x03000d75a3000d75a8e01000e7d0801e1f0000e7d28) (.cut .t 60567 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x0002f701000ed0080001f4000ec988ee1f0000ed018) (unpack 100
    0x3001175a3001175a8e01a0001e01f01a01eda100c01000ee5380001f01e7000ee498110c01000ee48800013751a0013751a8e120000ee1281e0c01000ee1080301000edea801c01000ede8801c01000edde80015175000eda78fc360000edeb8420e01000eda68))))) (unpack 100 0x0))) (.cut .b 0 (unpack 100
    0x001a3701000f5b8801a3701000f5b88fe0001f4a01ead01000f5b680301a01e7000f5938110d01000f59180000d7002975a01d01000f545801d1c0000f5478280e01000f520800001d7001f4abe01000f333801e1b0000f3358270d01000f2c58c00000f5b98) (.cut .t 70190 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x00300a375a8e0100115f1800031a4e7aad0100115ee80006170100115c28001a4e15000115c38210d0100115c080001d01001155e801d110001156181d0e01001153080004970100112bc80006175a8e0100112ba801e26000112bd8320dbb000115f38) (.cut .t 72054 (unpack 100 0x0) (.cut .c 0 (.cut .t 72688 (.cut .b 0 (unpack 100
    0x000137010011a0c8001a4e010011a0a801e2200011a0d8) (.cut .t 72438 (unpack 100 0x0) (.cut .d 0 (unpack 100 0x0001a001a4c010011b5680510011b548bc010011b5380010011b458bc010011b4480310011af78bc4f00011b588) (unpack 100
    0x00002575a8c01e010011bee805010011bec80001f4a7e140a190c010011bea800049701a01eb0011bdd8150c010011bdb8000897001375a00897001375ace1a00011b8f8260c010011b8d8)))) (unpack 100 0x0)) (.cut .t 72866 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x005001d01f7aae010011d6e8000657010011d6d80001f4a7e1800011d6e8240d010011d6b80001e40011d3d8ed010011d3b80001d010011cd380010011ca38bd1b00011cd68270e8e00011d708) (.cut .t 73260 (unpack 100 0x0) (.cut .d 0 (.cut .t 73412 (.cut .b 0 (unpack 100 0x00001a575a8d010011e5d80310011e2d8bd2200011e608) (unpack 100
    0x5003d75a5003d75a8c010011ec28001a4d000117010011ebf8fa01d150c010011ebd80009d7010011eaf801d1200011eb081e0c010011ead800013751a0013751a8c010011e8e80001f40011e8c8ec010011e8b80010011e7c8bc4300011e9084f0d010011e7b8)) (unpack 100 0x0)) (.cut .t 0 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x0000d7008975a01a0001d01f002b75aea110e010011ef980001f701a001f701a8e1200011ef981e0d010011ef780001e40011ec88ed6a00011efd8) (.cut .t 73494 (unpack 100 0x0) (.cut .c 0 (unpack 100 0x0001f7010011f2a800001f4c7aae01a0501a01e7aac010011f26803001775a01eb0011f188150c4d00011f2b8) (.cut .t 73542 (unpack 100 0x0) (.cut
    .b 0 (unpack 100 0x03010011f4b80018575a8e01a0000117004f75acef0011f488190d3500011f4c8) (unpack 100
    0x000001d4e7c01ddf006d75a0006d75a8c000d75a0000d75a8e010011f5d805004975a5004975a8c01a003001375a8cbaee2500011f5d8310d010011f598000497010011f5b80001375a8e01a0000df731a8eb0011f588150d3500011f5c8410c010011f568)))))))))))))))))))))))))))))))))) (unpack 100 0x0))))) (.cut .t 1509 (.cut .t 41 (unpack 100 0x0) (.cut
    .c 0 (unpack 100 0x000001c4f01a001a4c001a01c7e01000003d803100000398bc01000003883a0000003f80031a031a4ea000002b8140c30100000448001a4c0501a4a01cae01a0001e4000003e8ec01000003d80001e01000002d8e000002e8180c5609b8000000458) (.cut .t 94 (unpack 100 0x0) (.cut .s 0 (.cut .b 0 (unpack 100
    0x0501000007d80001d400000798ee01000007880001f010000072801e110000007381d0d01000006e8500000007e8) (.cut .t 309 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x00001d4f000d75a0000d75a8d0000d75a01dbe0100001d9800100001d08bd0100001cf80001f31a031a4d01000019b803100001958bd240000019d8300e01000019480001e400001568ed94000001db8) (.cut .t 480 (unpack 100 0x0) (.cut .c 0 (unpack 100
    0x000001e4c01caf01a001a4c001a01c7e0100002a5803100002a18bc0100002a0805001f75a5001f75a8e120000028e81e0c01000028c80001a0001f4a7e010000236817000002388230c0301000022d8001000022a8bc0100002298001000021d8bc01000021c8390000022e801c480edf000002a78) (.cut .t 758 (unpack 100 0x0) (.cut .d 0 (.cut .b 0 (unpack 100
    0x000100003128031a4d010000310801d1e000003138) (.cut .t 1018 (.cut .t 919 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x000003b75a8d0100003be815000003c1803100003988bd) (unpack 100
    0x0001d4f01c0100003f980002570100003f78f00003f88190c000257000d75a00257000d75acc01a1d000003f8801c2c0d0100003f58000001f4a7da00003ee8140c0100003eb8000100003ca80001f4a7c0100003c8801c0100003c082b000003cb8370d))) (unpack 100 0x0))) (.cut .b 0 (unpack 100
    0x0001000041a8001a4d000100004178ba01d110e01000041580000d70100003e8801e12000003e981e0d0100003e685c0000041b8) (.cut .t 1296 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x0000100005668bd0004770100005658f0000566801d1c0e0100005608380000056b8000137010000515801e120000051681e0d) (.cut .c 0 (unpack 100
    0x000001e01e7caf01c01000057e800013701000057a8f000057b8190c030100005788b0000579801c180e01000057580001e400005688ec0100005638770000057f8) (.cut .t 1470 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x0004370100005c980001d70100005c48f00005c58190d030100005c38ba01d110e41000005ca8) (.cut .t 0 (unpack 100 0x0) (.cut .t 0
    (unpack 100 0x0000100005d88bced000100005d88bc0001f7004775a01c0100005d6819000005d880001f400005d28ec350d470e) (unpack 100
    0x001c01f01d00001c01e01cafdd100a01a000001e4f7daadc0100005e280001f01d0100005de811000005df81d0c0002b70100005dd8002b70100005dd8fc20000005de801c2f0d0002b70100005dd8002b7000d7001175ac00005dd81a0c2d000005de801c01d3f0e)))))))))))))))) (.cut .b 0 (unpack 100
    0x0301a01000006c800100000698be01000006880001f0100000648000100000608baee1e0a230d4c0000006e8) (.cut .t 528 (.cut .t 224 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x0001000012a800001e4f700001278110d010000126800001d4f0100001128001000010f8bd1e0000011382a0e01000010e80001e400000f08ed720000012b8) (.cut .t 303 (unpack
    100 0x0) (.cut .c 0 (unpack 100 0x00013701a0013701a8c01000016f801c01000016980301000014d8b000014e8150c000001d75a8c01000014b801c0100001468220a03100001308bc340e7a000001718) (.cut .t 395 (unpack 100 0x0) (.cut .d 0 (unpack 100
    0x00001d701a8c001d701a001d701a8c120d000d75a0000d75a8c0100001c58003001f4a7c0100001bc814000001be8200d0001a001a4d0100001bb8140a01d1c0c0100001b388a000001c88000117010000192801d120000019381e0c) (.cut .b 0 (unpack 100 0x0001d01f01e01d001175a0100001c88000297500001c08fd0100001bf839000001ca8) (.cut .t 499 (unpack 100
    0x0) (.cut .b 0 (unpack 100 0x0000117001375ace00117001375a00117001375ace1a0d0100001fe8370000020080001e400001f48ed) (unpack 100
    0x301a301a4c300001c4d01cafda01c130e30001c01c7faa01c01e130d01a01a0531a531a4e531a01e7d130a180c01000020b800001c4f01a001a4c0001f4a01cae0100002018000117001375a00117001375ace1a0a1f0c0100001fe8530000020385f0d)))))))))) (unpack 100 0x0))))))) (unpack 100 0x0))) (.cut .s 0 (.cut .t 0 (unpack 100 0x0) (.cut .c 0
    (.cut .s 0 (unpack 100 0x00030100025b3801e0100025b0801e01000247b80001175000087b8fe01000087a840000025b484c0c01a01a570b00010001fe08be01a01a000000d75a8e010000304801e01000025e8220000030682e0b01a01a0001e0100000a08e00000a98180b680c01a) (.cut .t 0 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x0501000036c80001175000036a8fe010000369800100002a78be0100002a680001e400001768eb01000014d8570000036d805010000088801e010000083818000000898240b) (.cut .a 0 (.cut .t 26375 (.cut .t 552 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x0002b70100002a38001a4e0100002a1801e22000002a48) (.cut .t 1521 (unpack 100 0x0) (.cut
    .d 0 (unpack 100 0x00001a4c010000a95801c010000a88801c010000a4680000d75000092a8fc01000092984600000a98800100005f28bc) (.cut .b 0 (unpack 100 0x0001e010000bde8e0000bfb8) (.cut .t 10141 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x0001e0100028e1801e11000028e58) (.cut .t 19038 (unpack 100 0x0) (.cut .b 0 (unpack
    100 0x03010004f04801e010004ef8801e1b00004f058) (.cut .t 23089 (unpack 100 0x0) (.cut .d 0 (unpack 100 0x000001375a8c010005f40801c010005f38801c010005f0d80010005e358bc010005e3484600005f43800083750005a328fc) (.cut .b 0 (unpack 100 0x0001000611f801e01000610e818000061208) (unpack 100
    0x0001c4e01f01c010006706800001e4f7aac010006704803100066fa8bc0100066f9803001775a3001775a8c002575a01c0100066f0801c29000066f38350e0100066e6800001e4f0100066c6801e14000066c78200c0100066b380000d70100065c9801e12000065ca81e0c0100065b68))))))))))))) (unpack 100 0x0)) (unpack 100 0x0))))) (unpack 100 0x0))) (.cut .t
    0 (unpack 100 0x0) (.cut .c 0 (.cut .s 0 (.cut .t 0 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x0301000022d801e0100001d98000001f400001138ee110000012d81d0b0100001128430000022e8000001f400000798ee01000007881b0000007e8270b) (.cut .a 0 (.cut .t 1455 (.cut .t 408 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x0002970100001d5801e12000001d68) (.cut .t 772 (unpack 100 0x0) (.cut .d 0 (unpack 100 0x00003d75a0003d75a8c0100003df801c0100003d680001f400003ac8ec0100003ab843000003e180000d7500003058fc) (unpack 100
    0x003570100005ae8001a4c000100005a78b00005a880001f400005a48ec250e0100005a3803010000596801ee00005978180c0100005908000001d7500005398fe120000053e81e0c01000053880001e0100003fe8e00004008180c))))) (unpack 100 0x0)) (unpack 100 0x0)))) (.cut .t 0 (unpack 100 0x003001e0100000698e000006d8180b1d0c) (.cut .b 0 (unpack
    100 0x05001175a010000149801e01000012d80001e400000db8eb0100000ce8390000014b801b) (.cut .a 0 (unpack 100
    0x00013701a01a0001d7500002068fc010000205803100001f98bc0100001f88000100001c48b00001c58150c00001f4c0100001c2801c0100001c080000d7500001b88fc0100001b78390a001000018f8bc4b0e01000018e80001f01000012880000d7500001118fe1f0000012982b0c0100001108e8000002098) (unpack 100 0x0))))) (unpack 100 0x0))))))), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_17_2 : Covered 5 17 ⟨⟨5,8⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨23,30⟩,⟨13,0⟩⟩ :=
  bisect .s 26 node_17_0 node_17_1

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_17_3 : Covered 5 17 ⟨⟨4,4⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨23,30⟩,⟨13,0⟩⟩ := by
  refine ⟨(.cut .s 0 (.cut .b 0 (unpack 100 0x011000000e8) (unpack 100
    0x001000001d4f7eac01d01c01c01f01e01d11a011a4c110000018801100000168bc3f091100000148011a4d11000000f85e0000001a8200001d4c01fae01a000001e4c7f001c01f7e130a180d01a000001f4e7daadc01000001a80311a311a4da00000188140c60091100000168011a4d11000001087f09ed0000001d8)) (unpack 100 0x01100000188011000000d8bc)), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_17_4 : Covered 5 17 ⟨⟨4,8⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨23,30⟩,⟨13,0⟩⟩ :=
  bisect .a 4 node_17_3 branch_17_2

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_17_5 : Covered 5 17 ⟨⟨4,8⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨23,30⟩,⟨6,12⟩⟩ := by
  refine ⟨(unpack 100 0x1), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_17_6 : Covered 5 17 ⟨⟨4,8⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨23,30⟩,⟨6,0⟩⟩ :=
  bisect .t 12 node_17_5 branch_17_4

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_17_7 : Covered 5 17 ⟨⟨5,8⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨31,37⟩,⟨13,0⟩⟩ := by
  refine ⟨(.cut .b 0 (.cut .t 50 (.cut .t 16 (unpack 100 0x1) (.cut .a 0 (unpack 100 0x0110000016801100000188b9) (.cut .s 0 (unpack 100 0x00001f01e01000002d80001f01e7aad01a0301a01d7000002a8110b01000002883f0000002e80301a3001f01e7aad100000002381c0b419010000021878000000308219011000001d8219ed1100000168) (unpack 100
    0x000000001f01f7eaadd01a130000002880511a511a4daadb001f01e01a00001f4e7aad010000027800501a4d7aab2c0911000002486800000029801100000208bb2031a01d01000002980000001f4e7aadda100b2509010000026801100000228bb410911000001e8011000001b8bddd0000002b8)))) (unpack 100 0x0)) (.cut .t 0 (unpack 100 0x1) (.cut .a 0 (.cut .s 0
    (.cut .t 278 (.cut .c 0 (unpack 100 0x000001a00001c4f7aae0001f4a01eac01000003180001f01a0001f4a7e100a150c01000002e8000100000248b00000258150c620000003384197100000037821980000000398) (.cut .t 70 (unpack 100 0x0) (.cut .s 0 (unpack 100 0x2) (.cut .s 0 (unpack 100 0x4) (.cut .b 0 (unpack 100
    0x00001e01d7f01d01000004d8031a4e01000004b800001f01a7ea00000488140d3f0000004e8) (.cut .t 178 (.cut .t 123 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x0000d7001775a000d7001775acd01000008c805100000898be01000008880001f01000007e801e110000007f81d0d5c0000008e8) (.cut .t 144 (unpack 100 0x0) (.cut .c 0 (unpack 100
    0x0001f01c01000009b8031a4c01000009980001c0100000958ea110e0010000095801eec460000009c8) (unpack 100 0x50100000b18001a4d001a00001e4f700000af8110d190c0100000ae8000001d4f7c0100000aa8031a4d031a01d7c0100000a882d000000ab8390e030100000a88ba00000d75a01db00000a38150e270c0100000a18))))) (unpack 100 0x0))))))) (unpack
    100 0x0)) (.cut .t 153 (.cut .c 0 (unpack 100 0x000000d701a000d701a8c01000002b81c0000002d80301a4000002a8ec0001f4e01c01000002d80001e31a01aaadc23090100000288690000002e8011a4c200001f4e7c01000002f80001f01e01000002d8110000002e81d0c350901000002b802001f01e31aa9110000022817000000248230c6b09ea000000308) (.cut .t 59
    (unpack 100 0x0) (.cut .s 0 (.cut .b 0 (unpack 100 0x02000001d4f7aae01000004680301a01e7aad01000004382d0932000000488) (.cut .t 103 (unpack 100 0x0) (.cut .s 0 (.cut .b 0 (unpack 100 0x0531a531a4d01000007c800001f4d700000798110e0100000788000001f4a7e01000006e8140a190d500000007e8) (.cut .t 126 (unpack 100 0x0)
    (.cut .c 0 (unpack 100 0x00301a4c01000008680001c01f31a01c010000083817000000858230e0001170100000828fa001000007f8be1f0c5b000000888) (unpack 100
    0x000001d4e7c001e01c7d130f0001e4d01fac010000098800100000988bd0001a4000009880001f4a7d170c01000009680000d701a31a031a4d0013750000092803001375a01dbaec2f0a340e010000091803001375a01d01000009180000d75000008e8fe260a2b0c01000008d8)))) (unpack 100 0x2)))) (.cut .b 0 (unpack 100
    0x000001f4e01000003f81100000040800001f01a7ea000003d8140d001d01f000d75a0000d75a8e0100000408001a4d280961000000428) (.cut .t 128 (.cut .t 91 (unpack 100 0x0) (.cut .s 0 (.cut .b 0 (unpack 100 0x0501000006b800001f4d700000698110e010000068800001a4e0100000608110a160d440000006c8) (unpack 100
    0x0000d701a8d000d701a01dbc01000007e800301a4d301a01d7c100a150e01a0001000007a805100000788be180a1d0c0100000778000137010000073803100000718be01a00031a4e7aac2b000000748370d01000006d8)) (.cut .b 0 (unpack 100
    0x00011701a00117001f4abd01a0001f01d7aae010000065800013701000005f80001000005d8b000005e8150e28000000608340d66000000688) (unpack 100
    0x00001f4d001f01d7c01000007880001f01d01c01ada100e01a0001d01000007580001a001a4daade1d000000768290c010000071800001e4c01c01f01c01000006e800001c4f51a051a4c100a150e01a000001f4a7eaadc450000006f8510d01ac0000000798)))) (unpack 100 0x0)))))) (unpack 100 0x0))) (.cut .s 0 (.cut .t 0 (unpack 100 0x0) (.cut .c 0 (.cut
    .s 0 (unpack 100 0x2) (.cut .s 0 (unpack 100 0x4) (.cut .t 0 (unpack 100 0x000001f01000004d8031a4e01000004b81e0000004e82a0b2f0c) (.cut .b 0 (unpack 100 0x0000d70100000948031000008f8be01000008e8000001f4a7e010000075814000000788200b4a00000095801b) (.cut .a 0 (unpack 100
    0x00017701a0017701a8c0100000af800001f4c31a01c0100000a8817000000aa8230e00100000a880000d7500000a28fe1c0c0100000a180001e0100000888e000008d8180c89000000b18) (.cut .t 0 (unpack 100 0x0) (.cut .t 0 (unpack 100 0x00000117010000192801e01000017081c000001938280c2d0b) (.cut .a 0 (.cut .b 0 (unpack 100 0x0) (.cut .t
    965 (.cut .t 640 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x00001375a01e0100002f1815000002f380001d7500002818fe) (.cut .d 0 (unpack 100 0x00001c4f01c000d75a31a031a4c01000031080001f4000030c8ec01000030b801c0100002f084b000003138) (unpack 100
    0x30100003c48000100003c28b00003c38150e000100003c28b00003c3800100003c18be220c0100003c080031a01e700003ba8110c0100003b880002f7001775a01ef00003928190c0100003908)))) (unpack 100 0x0))) (unpack 100 0x0000100073958beec01a01a03001f75a01e01000041880001f4000034b8ee01000034a82f0000041a83b0c))))))))) (unpack 100
    0x0000000837010001ef88f0001ef98190e01a210d01a01a01a2f0b340c01a419219))) (.cut .t 0 (unpack 100 0x0) (.cut .c 0 (.cut .s 0 (.cut .t 2379 (.cut .b 0 (unpack 100
    0x02001000008180001f4000007f8ee01000007e80001000006c80001f4000006a8ee0100000698250000006d8310b5a0901000006380200001f4a7e0100000468140919000000488250b92000000828) (.cut .t 112 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x200001f4c01000009780001c01f01000009380001375a8c010000091825000000948310e0001370100000918fa0000d75000008e8fe230c01000008d80001e0100000798e000007d8180c930000009889f09) (.cut .s 0 (.cut .t 277 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x000297010000200801c0100001fe80001e01a700001f38110c0100001f180001c01f01c0100001cd800100001cb8bc0100001ca803100001c18bc0100001c0842000001ce84e0e0001770100001be8f00001bf805100001978be260c0100001968c10000020180001e400001268ec) (.cut .b 0 (unpack 100 0x0001e0100001e08e00002188) (.cut .t 1076 (unpack 100 0x0)
    (.cut .b 0 (unpack 100 0x0001e0100005808e0000583803100004358be) (.cut .d 0 (unpack 100 0x0001c01c01f01a001a4c010000617801c010000613805100005fe8bc0100005fd801c01000059884e000006198) (unpack 100
    0x001000094a801c010000948800005375a0005375a8c01000093f81c000009418280e001000093e801eec01000093580301000090b8000117500009038fe1c0000090c8280c01000090280002f701000082c801e120000082d81e0c0100008258))))))) (unpack 100 0x2))))) (unpack 100 0x0)) (.cut .t 593 (.cut .b 0 (unpack 100
    0x00000d701000006a801e01000006881c0000006b80001f01000005b80501a4a7e170000005c8230b001000006f8031a4e01000006d80001a001a4e01000005d8140000005f8200b3f0901000005880000d70001f4e01000003f811000000408000d70100000408f9320000004183e0bde000000708) (.cut .t 99 (unpack 100 0x0) (.cut .a 0 (.cut .t 128 (.cut .s 0
    (unpack 100 0x000d701a000d7001f4abc01000007e80301a3001f4a7c01000007b8170000007d8230e001000007b801eec01000007880501000006b800100000698be0100000688220000006c82e0c) (unpack 100 0x0001c010000078801e01000007680001f01000007580001f400000738ee1e0000007682a0c010000072853000000798000100000668001a4e110000006781d0c))
    (unpack 100 0x0)) (.cut .t 183 (unpack 100 0x0) (.cut .s 0 (.cut .a 0 (unpack 100 0x0301000013680001f7500001318fc01000013080301a3001f4a7c0100001238000177500001208fc01000011f8320000012583e0e0001d701000011d8f000011e801e1c0c01000010e8000001f400000ce8ee0100000cd81b000000d68270cbd000001378) (.cut .t 299 (unpack
    100 0x0) (unpack 100 0x0011701000025080001f01e7000024e8110c01000024d80001e4000023e8ec01000023d800001f4c010000210801c01000020e80001f400002028ec010000201838000002118440e00001f4e0100001f9811000001fa801e200c0100001cb80001e01f51a01000013e8031000012c8be210000014082d0c))) (.cut .a 0 (unpack 100
    0x000001e4c7f001175a0001175a8c010000113801c010000110800010000105800100001028bc0100001018220000010682e0e0010000100803100000f48be180c0100000f3800001e4f0100000c58001a4e17000000c68230cb1000001158) (unpack 100
    0x000001c4f7e31a001f01e31aac51a051a4c0100001dd800001f4e700001d38110c0100001d2800001f751a8c0100001b480001f400001ac8ec0100001ab82f000001b683b0e00001e4f0100001a5811000001a6803100001868be2a0c0100001858000001f4000010d8ee01000010c81b0000011b8270ced000001e08))))))) (unpack 100 0x0))) (.cut .s 0 (.cut .t 0 (unpack
    100 0x0) (.cut .b 0 (.cut .a 0 (.cut .t 0 (unpack 100 0x0) (.cut .s 0 (.cut .t 0 (unpack 100 0x0) (unpack 100
    0x00001370100061fc805100061f58be0100061f480001f40005e068ee010005e05840000061fd84c0d01a01a030100012608031000125e8bd01000125d80001f400012248ed01000122380010000f058bd49000012618550e01a01a0001e0100004de8000100003d28b00003d38150e27000004e08330d01a)) (unpack 100 0x2))) (unpack 100 0x0)) (unpack 100 0x0))) (.cut
    .t 0 (unpack 100 0x0) (.cut .b 0 (.cut .a 0 (.cut .t 796 (.cut .s 0 (unpack 100 0x001d7001375a001d7001375ace01a0000d7500003198fd010000318801d0100002fe80001f731a001f731a8d0100002ac801d1f000002ae82b0e01000029880001770100001e3801e12000001e481e0d0100001b88) (unpack 100
    0x0001a001a4e001f75a0001f75a8d01000025a8001000024b8bd01000024a800001d4f01a0001f4a7d01000021b80001f4000020f8ed2d0000021d8390e01000020e800001e4f0100001958000117500001788fe220000019682e0d0100001778bf0000025d8)) (unpack 100 0x0)) (unpack 100 0x0)) (unpack 100 0x0)))))))))), ?_⟩
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_17_8 : Covered 5 17 ⟨⟨5,8⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨38,46⟩,⟨13,0⟩⟩ := by
  refine ⟨(.cut .b 0 (unpack 100 0x011141914194b11000001d81409101100000198b9ed11000001483309101100000168b9eb11000000e852000000278) (.cut .t 0 (unpack 100 0x1) (.cut .a 0 (.cut .s 0 (.cut .t 112 (.cut .c 0 (unpack 100 0x001100000288011000001f8bc00001f4e01c0100000288011a4c11000002682400000029841901100000208419ec43095f0a)
    (.cut .t 49 (unpack 100 0x0) (.cut .s 0 (.cut .b 0 (unpack 100 0x030100000388051a4d01000003681b000000398419) (unpack 100
    0x00031a4d031a031a4dac01a00001d4c7aae01a00001370001d4f7a01d110e160a1b0c01000005e800001c4f01c01000005b80501a4a7e0010000059801eec2d0000005c8390d010000058803001175a3001175a8e01000005580001f01e700000518110d310000005783d0c0100000508e0000000638419)) (.cut .b 0 (unpack 100
    0x03010000035800001f4e01aaadd1a000000368000100000378031a4d01000003581b0000003882709) (.cut .s 0 (.cut .t 96 (unpack 100
    0x00013701a8d0013701a0013701a8d120c01a001a4e01a0001d01000005d800001f4d7aae1a0000005e8260c01000005b80001f01c01a00001f4c7aae01a03001175a3001175a8e120a170c34000000598400d01000005580501a01a001a4e01000005280000d75000004f8fd28000000558340c01000004e8) (unpack 100 0x0)) (unpack 100
    0x0000001c4e01c01cdf100d31a001f01d31aac01e01a00011751a0011751a8e120a170c01000005480001c01f01c01a0001c01f01caade01a003000d75a8ebaec2f0000005283b0d01000004e80001e01000004d80001e400000498ed1e0000004e82a0c0100000488d0000000588)))))) (unpack 100 0x0)) (.cut .t 83 (.cut .c 0 (unpack 100 0x01100000268) (.cut .t 45
    (unpack 100 0x0) (.cut .s 0 (unpack 100 0x00001f4d001f01d7c01e010000050803000d75a01eb00000508150c01000004e800011731a01e01a0001f01a01eaadc1d0a220d01a690000005180001000004780301a301a4eaadd1a000000488260c2190100000438000001d4f01e01a51a01d01a1600000033821925000000348310c) (.cut .b 0 (unpack 100
    0x0001f01e01a11a011a4d000d6591a0000003080501000003085001f01e01a01ad00000308170d260000003183209) (.cut .s 0 (unpack 100
    0x000001f4d7c001175a0001175a8e31a00011731a01eb000004d8150c01000004b8000001e4c01caf01c01e01000004880001a0001f4a7ed00000488170c38000000498440d010000046800001d01f7e01000004580001f01e700000428110d29000000468350c0100000418d60000004e8) (unpack 100
    0x000001d4f001d01f7c01e010000048800001d4f01a00001d4f7aae16000000488220c01a00301a4e3001f4a01eac130000004581f0d01a6c0000004980001d01f01e000d75a01a01d17000000428230c000d65901000003e8b00000004d8)))))) (unpack 100 0x0))) (.cut .s 0 (.cut .t 0 (unpack 100 0x000301a0197bac01000003480191a0d) (.cut .c 0 (.cut .s 0
    (.cut .t 351 (.cut .b 0 (unpack 100 0x00001e010000058800001f4e7000004e8110b01000004d82d0000005984193c0000006380030100000388b00000398419180000003e8240b) (.cut .a 0 (unpack 100 0x000001f4c010000062800001f4c7aae01a0000137001f4abeea110c01000005e8000117500000568fc01000005585a000000638419690000006f8) (.cut .t 137
    (unpack 100 0x0) (.cut .s 0 (unpack 100 0x4) (.cut .t 256 (.cut .a 0 (unpack 100 0x0001f01c000d75a01a001a4c0100000b58000177500000b18fe01a0003100000a98bee00000ae8180c0100000a885b000000b88000000d701000008d8f000008e8190e1e0000009082a0c) (unpack 100
    0x001f731a01c0100000fe80001e01f700000fc8110c0100000fb80031a031a4c0100000f3800100000f18bc21000000f582d0e0100000f080001370100000ed800100000e58be1c000000ee8280c0100000e48000100000b9803100000b58be0100000b4822000000ba82e0c)) (unpack 100 0x0)))))) (unpack 100 0x0)) (.cut .t 235 (.cut .b 0 (unpack 100
    0x0003000d75a8e01000004e80001e400000478eb01000004682f00000050800117010000055800011731a01eb000004d8150b01000004b8320971000000568000051a4e79a00000388140b) (.cut .a 0 (unpack 100
    0x00031a001f31a7c01e01a00011751a0011751a8e120a170c01000005480001e4000004e8ec01000004d8520000005880013701a0013701a8c01e01000005e80001f01000005d8001a4e140000005e8200c01000005b8050100000548001a4e110000005581d0c01000005287809da000000608) (.cut .t 117 (unpack 100 0x0) (.cut .s 0 (.cut .t 134 (unpack 100 0x0)
    (.cut .a 0 (unpack 100 0x050100000ac8001a4c0100000aa800001f4c001175a01c11000000a881d0e01a000100000a4801ee00000a58180c0100000a0865000000ad80001f01000008980001f400000878ee1e0000008a82a0c) (unpack 100
    0x001a001a4c01a01c0100000e880001770100000e1800100000df8bc1c000000e28280e0100000de8000100000db8000117500000d58fe1c000000dc8280c0100000d48000100000ae800100000aa8be0100000a9822000000af82e0c))) (.cut .t 192 (.cut .a 0 (unpack 100
    0x00001c4f31a031a4c010000092800001f4c700000908110e01a00001000008b8bee000008e8180c01000008a85800000094800050100000778b00000788150e1a000000798260c) (unpack 100 0x301a001775a0001775a8c0100000bd80001f01c001175a01c11000000ba81d0e01a000100000b5801ee00000b68180c0100000b080003100000938be010000092818000000968240c))
    (unpack 100 0x0)))))) (unpack 100 0x0))) (.cut .s 0 (unpack 100 0x004190000d701000011e8001000011b8bd01000011a80000d7010000110801d120000011181e0e01000010e8000001d7500000e08fe12000000e881e0d0100000df87e0000011f84198d0b950c01a) (.cut .t 0 (unpack 100 0x0) (.cut .b 0 (.cut .a 0 (.cut .s 0 (unpack 100
    0x00001d4f010000105800100001028bd010000101800017701a01a03100000f88bd18000000fb8240e0100000f78000100000d7801ee00000d88180d0100000d0880000001068) (unpack 100 0x0001d01f0100000d080001375a8d0100000ce80001a01d700000ca8110e0100000c880001f0100000b2801e11000000b381d0d0100000ae86f000000d18)) (.cut .s 0 (unpack 100
    0x000001e010004ef0801e010004d3d801e01000122982800004ef38340d01a3c0b01a01a) (.cut .t 0 (unpack 100 0x0) (.cut .t 0 (unpack 100 0x0) (.cut .a 0 (.cut .t 5084 (.cut .t 862 (unpack 100 0x0) (.cut .c 0 (unpack 100 0x030100003e180002975000035f8fe1c000003e28) (unpack 100
    0x001770100013db800001e4f700013d88110d0100013d7800001d4f0100013c2801d14000013c38200e0100013be80501000139480003575000137d8fe1c000013958280d01000137c80001e40000ffe8ed010000fee800047731a01d010000b28801d010000b1380001f400009d58ed3200000b2a83e0e0100009d48))) (unpack 100 0x0)) (unpack 100 0x0)))))) (unpack 100
    0x000194b)))))) (.cut .t 0 (unpack 100 0x0000001f01e01aa00000308000d659050100000308b000003181509340b390c01000002e8000001e01a7a219db100c01000003181f096b0d) (.cut .c 0 (.cut .s 0 (.cut .t 172 (.cut .b 0 (unpack 100
    0x00001f01e01f01a01e01000004980501a5001f4a7ed00000438170b01000004183f0000004b82194e0000004d801b) (.cut .a 0 (unpack 100 0x000001f4c01e010000050803000d75a01eb00000508150c01000004e83700000051800100000488bc21901000004685d0a) (.cut .t 105 (unpack 100 0x0) (.cut .s 0 (unpack 100 0x2) (.cut .a 0 (unpack 100
    0x00011701a01c01a0000d7500000808fe01a000001f4a7ea000007e8140c01000007b8440a000501000006b8b000006c8150e1a0000006e8260c) (unpack 100 0x0001f01c0100000a380000d75a8c01a0001a01c700000a08110e01a00013701000009c801e120000009d81e0c010000098862000000a480001f010000084801e01000008181b000000858270c)))))) (unpack 100
    0x0)) (.cut .t 150 (.cut .b 0 (unpack 100 0x00001f01e51a0100000428001000003d8bb21000000448000d659001f01a0001f4a7e010000046800100000408bb01000003f831096900000048801b) (.cut .a 0 (unpack 100
    0x000001c4f01c01e01000004880001a0001f4a7ed00000488170c01000004680001f01e700000428110c01000004185b000000498000d6590001f4c001175a0001175a8e31a031a4c01000004b80001e400000468ec01000004584509b70000004e8) (.cut .t 93 (unpack 100 0x0) (.cut .s 0 (.cut .t 102 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x0001c01000007880501a5001f4a7cd00000788170e01a0001000007580001375a8e150a1a0c01000007385400000079800011701a01eb00000688150c) (unpack 100 0x0000d75a0000d75a8c010000094803001375a01cbaee01a0001000008f801ee00000908180c01000008d80001000007a80001f4a7e01000007881e0000007b82a0c))) (.cut .s 0 (unpack 100 0x000d6)
    (unpack 100 0x0001c010000085803001175a3001175a8c120a170e01a0001f01000008080001f4a7e17000000818230c01000007e80001e01000006e8e00000708180c0001f01c31a031a4e01000006d800000d7001f4abee000006b8180c0100000698400000006f800013701000005f8001a4e15000000608210c710bee000000868)))))) (unpack 100 0x0))) (.cut .s 0 (.cut
    .t 0 (unpack 100 0x0) (.cut .b 0 (.cut .a 0 (unpack 100 0x00001d0100000ae80001f0100000ab8001a4d140a190e0100000a9803010000099801ee000009a8180d01000009685b000000b082196a000000b98) (.cut .t 0 (unpack 100 0x0) (.cut .s 0 (unpack 100 0x2) (.cut .t 0 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x00001d4f01a001a4e01a0001e400003998ed010000398800001f4e700003758110d01000037480001d01000032e80000d7500003128fd1f0000033082b0e01000031180000100001eb8bee00002108180da10000039c8) (unpack 100 0x0000000d750000aa88fe010000aa78000537500007b18fe0100007b083700000aae8430d01a)))))) (unpack 100
    0x0000000d701000681780001f400068118ed01000681080001f400067a48ed0100067a3800100060e08bd0100060df80000d750002deb8fd010002dea875000068188810e01a01a00049701000058c80001f4a7e01000058a801e01000049e82f0000058d83b0d01ace0c01a21901adc0b))) (.cut .t 0 (unpack 100 0x0) (.cut .b 0 (.cut .a 0 (unpack 100
    0x00000d701000008d800011701a0011701a8d120a170e01000008a80000d701000007f8051a4e01000007d81f0000008082b0d630000008e8000d6597600000099800001a4d01000009e80000137001f4abdea110e01000009b80001e4000008e8ed01000008b84a000000a085609) (.cut .s 0 (.cut .t 8930 (.cut .t 386 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x0001d701a001d70001f4e7aed0100002608000117500002518fd01000025080001d701a001d701a8d010000232801d1f0000023482b0e01000022580000100001838bee00001988180d92000002628) (.cut .t 946 (unpack 100 0x0) (.cut .c 0 (unpack 100 0x0001e01000043d805100003b38be1b0000043e8) (.cut .t 3391 (unpack 100 0x0) (.cut .d 0 (unpack
    100 0x0001d7010000fcb800017750000fc98fd010000fc8801d010000f9e80010000d408bd4400000fcc8) (unpack 100 0x006b701a006b70001f4e7aed0100022e0801d0100022d5800029701a0029701a8d0100022a0801d1f000022a282b0e01000229580001e400022088ed0100021cb800001e4f01000187c801e140000187d8200d01000185d8))))))) (unpack 100 0x0))
    (.cut .t 2636 (.cut .t 286 (unpack 100 0x0) (.cut .s 0 (unpack 100 0x000d6) (.cut .a 0 (unpack 100 0x0031a031a4d01000019b803100001958bd010000194800010000187801de00001888180e010000180800000100001288baee110000013581d0d720000019d8) (unpack 100
    0x000357002f75a00357002f75ace01000045a80002b7500004588fd0100004578000297001d75a00297001d75ace1a000004248260d01000042280001f0100003d18031a4d0100003cf801d21000003d282d0e0100003a680001f7010000249801e120000024a81e0d0100002218da0000045c8)))) (unpack 100 0x0)))) (.cut .a 0 (.cut .s 0 (.cut .t 0 (unpack 100 0x0)
    (.cut .t 0 (unpack 100 0x0) (.cut .b 0 (.cut .t 2222 (unpack 100
    0x000d70100008ad800001f4d700008a98110e0100008a8800031000089c8bee00008a08180d01000089b8000100007d8801ee00007d98180d0100007d680002b70100006ab803100006a48bd0100006a380001f4000062c8ed36000006ac8420e01000062b805010000319801e0100002cd8180000031a8240d) (unpack 100 0x0)) (unpack 100
    0x000000e970100160a68f00160a78190c01a210e01a0001170100024c68000437500024808fe01000247f80003575000102d8fe01000102c845000024c78510c01a810d01a)))) (.cut .t 0 (unpack 100 0x0) (.cut .s 0 (unpack 100 0x000d6) (.cut .t 0 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x0001d01f01e01a31a031a4d01000032780001e4000030c8ed01000030b80001f701a001f7001f4abd0100002dd801d22000002df82e0e0100002c68050100001e88030100001cc8b00001cd8150e24000001e98300daa0000032a8) (.cut .t 0 (unpack 100 0x0) (.cut .c 0 (.cut .t 1662 (.cut .b 0 (unpack 100
    0x00501a4e0100004618000100003d78b00003d88150e2a000004638) (.cut .t 1272 (unpack 100 0x0) (.cut .d 0 (unpack 100 0x00001c4f001375a0001375a8c01000055c805100005598bc010000558801c010000548801c490000055e8) (unpack 100
    0x0017701000067d80000d75a8c01a003001f4a7caade01a0301a01e700006778110c0100006758000002975a8eb000065e8150c01000065c80001f0100005ec80000d7500005ea8fe1f000005ed82b0c0100005e98)))) (unpack 100 0x0)) (.cut .t 0 (unpack 100 0x0) (.cut .b 0 (.cut .t 12269 (.cut .t 3919 (unpack 100 0x0) (.cut .d 0 (unpack 100
    0x0001170100012d1801d0100012ce801d01000129180003d750000f508fd3a000012d28) (unpack 100 0x008b7010002fec8000b375a8d010002fea80002f7001175a01ef0002fd58190d010002fd380001d010002f7e801d1100002f8081d0e010002f68800001f4e010002e55801e1400002e568200d010002df0800010001e4480510001e198be1800001e458240d010001e188)))
    (unpack 100 0x0)) (unpack 100 0x0000010009e5b8bd01a110c01a190e01a)))))))))) (unpack 100 0x0))))))))))), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_17_9 : Covered 5 17 ⟨⟨5,8⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨31,46⟩,⟨13,0⟩⟩ :=
  bisect .s 37 node_17_7 node_17_8

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_17_10 : Covered 5 17 ⟨⟨4,4⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨31,46⟩,⟨13,0⟩⟩ := by
  refine ⟨(unpack 100 0x0110000013801c0110000016801ce9), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_17_11 : Covered 5 17 ⟨⟨4,8⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨31,46⟩,⟨13,0⟩⟩ :=
  bisect .a 4 node_17_10 branch_17_9

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_17_12 : Covered 5 17 ⟨⟨4,8⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨31,46⟩,⟨6,12⟩⟩ := by
  refine ⟨(unpack 100 0x1), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_17_13 : Covered 5 17 ⟨⟨4,8⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨31,46⟩,⟨6,0⟩⟩ :=
  bisect .t 12 node_17_12 branch_17_11

set_option maxHeartbeats 600000 in
private theorem branch_17_14 : Covered 5 17 ⟨⟨4,8⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨23,46⟩,⟨6,0⟩⟩ :=
  bisect .s 30 branch_17_6 branch_17_13

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_17_15 : Covered 5 17 ⟨⟨6,8⟩,⟨4,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨54,57⟩,⟨55,0⟩⟩ := by
  refine ⟨(.cut .t 0 (unpack 100 0x0002351a351a4e01000005980501a501a4e0100000538140a190d31090100000508400000005b8042190100000548e000006181809680b6d0c) (.cut .b 0 (.cut .a 0 (unpack 100 0x0) (.cut .s 0 (unpack 100 0x04219400000f28) (unpack 100
    0x020000100000cc8b00000cd8150d030100000ca8ba0001f400000c98ed1e0e0100000c880001e400000b08ed0100000ae80000137001f01000009b8e000009c81c0d0531a4a01dae01000009980001000008a8051a4e110000008b81d0d580000009d8640b0100000888d209d7000000ce8))) (.cut .a 0 (.cut .s 0 (unpack 100 0x042194000014b8) (.cut .t 269 (.cut .s 0
    (.cut .t 164 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x0001f0100000c08001a4d01a0000177001f4abdea110e0100000bc80001170100000a68001a4e15000000a78210d5b000000c18) (.cut .t 203 (unpack 100 0x0) (.cut .c 0 (unpack 100
    0x0001e01c01c01f01a01c0100000db8000137500000d98fc0100000d8800001f4c0100000d78051a4c17000000d88230e0100000d580001370100000ce801e12000000cf81e0c8b000000dd8) (.cut .t 240 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x0000100000f68bd030100000f38ba01d110e23000000f88) (unpack 100
    0x0001c01d7e01c01c01d01f001375a01c01000010b800100001088bd000100001078b0000108801d180c01a00001d01f7c01000010580301a3001f4a7c010000101817000001038230d0001f0100001018ea03100000ff8bd1e0c5d000001068690e01a))))))) (unpack 100 0x2)) (unpack 100 0x0))) (.cut .s 0 (unpack 100 0x421901a) (.cut .t 0 (unpack 100 0x0)
    (.cut .s 0 (.cut .t 0 (unpack 100 0x0) (.cut .a 0 (.cut .b 0 (unpack 100
    0x030100006a380001775a8e0100006a180501000069b80001175a8e150000069c8210d010000699800011701a01eb00006258150d010000623800001f4d0100005cd803100005c88bd0100005c780002975000056c8fd39000005ce8450e01000056b80000100002a28be0100002a1818000002cb8240dec000006a48) (.cut .t 0 (unpack 100 0x0) (.cut .c 0 (.cut .t 0
    (unpack 100 0x0) (.cut .b 0 (unpack 100 0x000677010000ffb801e010000ff580001f40000bdf8ee010000bde83600000ffc8) (unpack 100
    0x00003100117eb8be0100117ea80001f400110228ee010011021832000117f583e0c0001c010005f4e80010005f468bc010005f45801c010005f19800029750005e418fc010005e40800029750005a3e8fc010005a3d801c010004a6687500005f5080001000279e8b000279f8150c9a0e01a01a))) (unpack 100 0x0)))) (unpack 100 0x0))) (unpack 100 0x2))))))), ?_⟩
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_17_16 : Covered 5 17 ⟨⟨6,8⟩,⟨4,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨58,62⟩,⟨55,0⟩⟩ := by
  refine ⟨(.cut .t 0 (.cut .b 0 (.cut .a 0 (unpack 100 0x0001000004e800100000498bd0301000004f8b000005080001000004a8b000004b8150d2e090001f4d01e010000050800011731a0011731a8e01000004b81c0000004d8280d40090100000488980000005180000001f4d7e010000052814000000538001000004e8bd000d65901000004d83e0000005584a09) (unpack 100 0x0))
    (unpack 100 0x0)) (.cut .b 0 (.cut .a 0 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x00501a01a0001f4a7d01a03100000a98be0100000a882a000000ad80001f01000009680001f0100000958e00000968180e2a000000978360d000d6590100000938000301a4d01e0100000868140000008880001a001a4e0100000788140000007a8200d000d6594b0000008b8570bdc000000b08) (.cut .t 164 (.cut .s 0 (unpack 100
    0x001f0100000a380000d75a8d0100000a180001d400000a18ee0100000a0800031a4e700000908110d01000008e800011701a01d01a0001d4a7e01000008080001e0100000758e00000768180d3d000000838490b) (.cut .s 0 (unpack 100
    0x0001000009f8001a4d001a01d7e01000009d80000d701000008d80001175a8e190000008e8250d01000008b857000000a0800000d701a8d000d70001d4f7a01d110e01000007e80001370100000738f00000748190d47000000808530b) (unpack 100
    0x00001a4d001a01d7e01000009680001e400000888ed0100000868340000009880001f01a001a4d01a0001f01a01da000007b8140e010000079800001f01a7ea00000708140d4a0000007c8560b))) (unpack 100 0x0)))) (.cut .a 0 (.cut .s 0 (.cut .t 221 (.cut .t 140 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x0001f0100000a28001a4d0100000a0800001f4d700000a08110e01000009f80001f01000008f8001a4e14000000908200d61000000a38000d659) (.cut .s 0 (unpack 100 0x000d6) (.cut .t 213 (.cut .t 0 (unpack 100 0x0) (.cut .c 0 (unpack 100
    0x0001f01c0100000b5801c01a00001f4c0100000b280001775a8c1b0a200e0100000b08050100000ac80001f400000aa8ee1b000000ad8270c70000000b68) (.cut .t 195 (unpack 100 0x0) (unpack 100
    0x001170100000d480000d731a000d731a8c01a15000000d38210d0301a4a01dac0100000d0800001d01f7c0100000d0805001375a5001375a8c01a15000000d08210d00013701a8a01dec490a4e0e0100000cd80000100000c68bd00001d4f0100000c5811000000c6805100000c48bd2a0e3c000000c88480c)))) (unpack 100 0x0))))) (unpack 100 0x0)) (.cut .t 200 (.cut
    .s 0 (.cut .t 136 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x0501000009a8001a4d001a01d7e010000098805100000898bd310000009b8) (.cut .t 161 (unpack 100 0x0) (.cut .c 0 (unpack 100 0x00001f4c0100000ab80031a4a7c03100000a9801cee0100000a88000100000a3801ee00000a48180c50000000ac8) (unpack 100
    0x00001d4f7c0100000c7800100000c68bd000100000c58b00000c6805100000c48bd220c0100000c380001c01d01f01c0100000c5800100000c38bd0100000c28000100000c28001a4d110a160c48000000c68540e01a0000100000bb8bd00013701a001175af00000bb801d1c0e2e000000bd83a0c0100000b88))))) (.cut .s 0 (.cut .t 194 (.cut .t 133 (unpack 100 0x0)
    (.cut .b 0 (unpack 100 0x00001d4f0100000978001a4d001a01d7e01000009580001f01a001a4ed00000878170d45000000988) (.cut .t 0 (unpack 100 0x0) (.cut .c 0 (unpack 100 0x00001f4c0100000a78001a4c0301a4a0001f400000a58ec170e0100000a480001e400000a08ec4c000000a88) (unpack 100
    0x001170100000c18001a4d001a01d7c0301a4a01d01cde00001770100000bd8fd001770100000bd8031a4d150c2b0e300a0100000bb80001d0100000b68000100000b58001a4d11000000b681d0e2f000000b883b0c0100000b38))))) (unpack 100 0x0)) (.cut .t 184 (.cut .b 0 (unpack 100
    0x0001d01000009080031a031a4da00000908140e01000008e80001e400000818ed01000008084a000000918) (.cut .t 151 (unpack 100 0x0) (.cut .c 0 (unpack 100 0x00001a4c001a01c7e01000009d80001f01a0001f4a7e100000009981c0c3a000000a08) (unpack 100
    0x00100000b78001a4d001a03100000b58bd110c000001d4f7c31ada03100000b58bd01c200e0000100000b38bd00100000b38051a4d110c230e280a01a0001f01a0001f4a7d01a0001d4a7e1c000000af8280c0100000ab8)))) (unpack 100 0x0)))) (unpack 100 0x0))) (.cut .s 0 (.cut .t 0 (unpack 100 0x0) (.cut .t 0 (unpack 100
    0x0000002570100001a780001775000019a8fe20000001a882c0d0100001998000d659420c470b) (.cut .a 0 (.cut .b 0 (unpack 100 0x00029701a00297001e01f7aed010000283801d01000027180301000026580001f400002568ed1b000002668270e010000255801d67000002858000d659) (.cut .s 0 (unpack 100 0x000d6) (.cut .t 9169 (.cut .t 779 (unpack
    100 0x0) (.cut .c 0 (unpack 100 0x0003d7010000440801c01000043e805100004348bc01000043380001f01e0100004008110000040181d0c00001a4c0100003eb800100003e38bc0100003e2828000003ee80002b7500003b78fc450e0100003b6800001000030c8bee000033d8180cc3000004418) (.cut .t 1920 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x030100009d580001f01a0001f4a7d100a150e0100009d280005370100009c480001f400009c28ee1f000009c582b0d0100009c180001e400008c88ed0100008c6803010000841801d01000083680001f400007818ed28000008428340eb9000009d68) (.cut .t 3448 (unpack 100 0x0) (.cut .d 0 (.cut .t 5411 (.cut .b 0 (unpack 100
    0x0001f701000101c801d010001019800029750000fee8fd010000fed8370000101d801d) (.cut .c 0 (unpack 100 0x00001f4c000d75a0000d75a8c0100010cd801c0100010c6801c0100010a5800100010048bc010001003853000010cf8) (.cut .t 5021 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x0001d0100013e080002575000139e8fd1f000013e58) (unpack 100
    0x3006775a3006775a8c01a000117500015208fc01000151f80501000151d80001775000151b8fc1c0a210d01000151a80001d400015158ec0100015108030100014df801d0100014db818000014e08240c050100014d08001a4c0100014ce801c0100014c5828000014d1803100014918bc410d0100014908))))) (unpack 100 0x0)) (.cut .t 4660 (unpack 100 0x0) (.cut .b 0
    (unpack 100 0x00001f4d01000176f801d01000176980001170100017638001000175e8bd1c000017648280e01000175d8000000d7500017018fe120000170d81e0d0100017008800000177080301000123b803100012358be180000123c8240d) (.cut .c 0 (unpack 100
    0x030100018f0803100018ee8bc0100018ed800001f4c0100018e2805100018e08bc0100018df828000018e38340e00100018de801eec0100018d0800010001894800100018878be18000018958240c01000188680001f01000173b8000717500017308fe1f0000173c82b0c01000172f8df000018f18) (.cut .t 8082 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x000897010002064801d01000205980001d01000204d80002f7500020438fd1f0000204e82b0e0100020428000717010001fa880010001f938be1c00001fa98280d81000020658) (.cut .t 8733 (unpack 100 0x0) (.cut .c 0 (.cut .b 0 (unpack 100 0x030100022378031000221e8be18000022388) (unpack 100
    0x0000d70100022eb8000d7301a400022eb8120c0100022e980008b7500022e58fc0100022e480001c01f01c001375a0001375a8c0100022cf801c0100022c9832000022d183e0e0001e01f00ad75a0100022c6818000022c8800100022ad8be310c0100022ac8cb000022ec8)) (.cut .b 0 (unpack 100
    0x000977010002312801d01000230680003b70100022f7801d12000022f881e0e0100022eb848000023138) (.cut .t 9088 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x05006175a01d0100023a9801d01000239d80501000238d801de000238e8180e3e000023ab8) (.cut .t 9119 (unpack 100 0x0) (.cut .d 0 (unpack 100
    0x03009775a3009775a8d01a000002b75a8dbaec0100023b180001d7500023ad8fc0100023ac80000d731a000d731a8c0100023a58000177500023a08fc2d000023a78390d87000023b58) (unpack 100
    0x008970100023d080089700001d4e7f001f75a0001f75a8d1b000023d082b0c0100023ce8000117500023c98fc0100023c880000d751a01c0100023c1803100023bc8bc22000023c382e0d0100023bb8))))))))))))))))))) (unpack 100 0x0)))) (.cut .b 0 (.cut .s 0 (unpack 100 0x000d6) (.cut .t 39971 (.cut .t 1099 (unpack 100 0x0) (.cut .c 0 (unpack
    100 0x0351a351a4e0100004ae801e17000004b08) (.cut .t 6742 (unpack 100 0x0) (.cut .d 0 (unpack 100 0x005007f75a8d0100026c1801d0100026b3803100025b88bd0100025b7801d3c000026c38) (.cut .t 13717 (unpack 100 0x0) (.cut .c 0 (unpack 100 0x0001f01e0100035d5803100035968be1e000035d68) (.cut .t 35518 (unpack 100 0x0)
    (unpack 100 0x003002575a80009c228120d01e010009c2080001f010009c1380010009c118be1b00009c148270d010009c10800051a4e70009b1e8110d010009b1b8000297001175a00297001175acd010009a0a801d0100099fd8001000990e8bd3e00009a0c84a0e01000990d80001e010008c6e801e1100008c7081d0d)))))))) (unpack 100 0x0))) (unpack 100 0x0)))))
    (.cut .t 0 (unpack 100 0x0) (.cut .s 0 (.cut .t 0 (unpack 100 0x000000117010000177801e120000017881e0d01000016e82d0c320b) (.cut .a 0 (.cut .b 0 (unpack 100 0x0001a00001e4f7aad01000021b8001000020f8bd01000020e800001f4d010000207801d14000002088200e0100001fb801d620000021d8) (.cut .t 2458 (.cut .c 0 (unpack 100
    0x00001a4c010000334801c01000032e8030100003108b00003118150c00029701a01c010000306801c01000030082200000308801c310e0100002e680001e400002988ec010000279890000003368) (.cut .t 1225 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x0001000059d801d01000059880001e400005428ed0100005418000137010000515801d010000510801d1f0000051682b0e610000059e8) (.cut .t 1709 (unpack 100 0x0) (.cut .d 0 (.cut .t 2083 (.cut .b 0 (unpack 100 0x0001d0100007438051000073a8bd01000073982500000744801d) (.cut .c 0 (unpack 100
    0x0000d701a01c0100007668001000075f8bc01000075e80001f4000073f8ec01000073e846000007688) (unpack 100 0x000d7004975a000d7004975acd002575a0002575a8c0100008208030100008188b00008198150c000137001175a31a031a4c01000081581f0a051000080e8bc310d01000080d8000117000d75a01d0100007f1800100007e78bd26000007f38320c0100007e68)))
    (unpack 100 0x0)) (.cut .t 1951 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x000297010000868800297301a01d700008688150e0100008668000177004775a00177004775ace1a0000085c8260d01000085a86600000869800011701a0011701a8e12000007a181e0d) (.cut .c 0 (unpack 100
    0x00002570049701a800008978160e001a01e7c01000089580002b701000088d80001d75a8e190000088e8250c01000088b8000537000d75a01ef00008628190c010000860888000008988) (.cut .t 2372 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x00001f0100009558ed000117000d75ac0000955801d190e010000953800001d751a8eb00009468150d51000009568) (.cut
    .t 2425 (unpack 100 0x0) (.cut .c 0 (unpack 100 0x00001c4f01c01000098880001c01c01f31a01c100000098881c0e01a0000297000d75acefa120c0100009848570a0301000097b801ee000097c8180c) (unpack 100
    0x0001c01c01e01cdd01c01f01c000d75a0000d75a8d01a00003d701a8c003d70001c4f7a01c110d200a250e01000099680001d01000099680001f01a0001f4a7d100000099681c0e2e0a330c0100009948000357005975a01d01000098b800001d4f01a001a4d100a150e01000098883c0000098d8480c))))))))))))) (unpack 100 0x0))) (.cut .b 0 (.cut .t 3098 (.cut .c 0
    (unpack 100 0x0001e01000033e8e00003738) (unpack 100 0x0010000c198001a4d000117000d75aca01d120e010000c168000297010000bff801e1200000c0081e0d010000bfd803010000a8c80001d750000a8a8fe1c00000a8d8280d010000a8980001d0100009dd8000617500009cd8fd0100009cc805100008cf8bd36000009de8420e0100008ce8)) (unpack 100 0x0))
    (unpack 100 0x000000137010004b108f0004b118190e01a01a240c01a2c0d01a)))) (.cut .t 0 (unpack 100 0x000001170100001b6800100001ae8bd00100001a9801dee0100001a180001f01000014380001d75000013d8fe1f0000014482b0d01000013c86f000001b787b0c800b0000000d7010000164801e120000016581e0d01000015b82d0c320b3709) (.cut .s 0 (.cut
    .a 0 (.cut .b 0 (unpack 100 0x0301a301a4d0100001f4801d0100001e980001770100001e380001f400001d98ed1f000001e482b0e01a01d56000001f68) (.cut .t 1812 (.cut .c 0 (unpack 100
    0x00001f4c0100002dd801c0100002d8800100002c08bc0001c0100002b88000177500002b58fc0100002b4829000002b9801c380e01000029e80001e4000025e8ec01000024588b000002de8) (.cut .t 1041 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x000100004a580001e400004a28ed0100004a1801d01000046680001d010000445801d110000044881d0e53000004a68)
    (.cut .t 1371 (unpack 100 0x0) (.cut .d 0 (.cut .t 1603 (.cut .b 0 (unpack 100 0x0000100005b68bd0100005b5818000005bb80001f4000055c8ed) (unpack 100
    0x301a3001f01d7aac01000064180000d701000063d8f000063e8190c00001c4f001f75a0001f75a8c01000063a8220a01c2a0d0100006368000100006258001000061f8bd18000006268240c01000061e80002570100005d0800100005cd8bc0100005cc801c0100005b8833000005d183f0d)) (unpack 100 0x0)) (.cut .t 1520 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x000001f4d7e010000667805100006618bd01000066082b0000066880000d7500005f18fd) (.cut .c 0 (unpack 100 0x0501a01e01a0000d731a000d731a8e120a170c01a0001775000067e8fc01000067d8003001175a8eb00006658150c010000663866000006858) (.cut .t 1765 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x0001f01d01a001a4e0100006ed8000257500006e68fd2b000006ef8) (.cut .t 1793 (unpack 100 0x0) (.cut .c 0 (unpack 100 0x00001f4c01000070a80001d75a8e0001d75a01ebc0100007088320000070b8000003575a8eb00007038150c) (unpack 100
    0x3010000713830001f4c01a00001f4c7aad16000007138220e51000071183001f01a0001f4a7d51a051a4e19000007138250c010000710803004375a3004375a8d01a001a4e01000070a8250000070d8310c))))))))))))) (unpack 100 0x0))) (.cut .b 0 (unpack 100
    0x00001f4d01a001a4e010000857800000d7001f75acef000084d8190d01000084b80001d7001375a01ef00007958190d01000079380001000073c801d01000073380001f400006a78ed280000073d8340e0100006a6800001e4f01000030e805100002e68be0100002e58280000030f8340de2000008598) (unpack 100
    0x000000d7010001f88801e010001f75801e0100013f682900001f898350c01a3d0d01a))) (.cut .a 0 (.cut .b 0 (unpack 100 0x0) (.cut .t 1198 (.cut .c 0 (unpack 100
    0x00001e01f002b75aec01000025e800001e4f7000025c8110c01000025b8001000024b8bc0351a01c010000246803100002448bc0100002438280000024880000d7500002358fc450e01000023480001d7010000205801e0100001f381c000002068280cc6000002608) (.cut .t 806 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x0000d7002f75a01d010000378800100003568bd003002b75a8d01000034481500000346801d240e4e0000037a8) (.cut .t 990 (unpack 100 0x0) (.cut .t 0 (unpack 100
    0x000000d70100004278f00004288190d1e0c000001c4f31a031a4c001f75a01c010000418801c01000040e8310000041b83d0d0002f701000040f801d01000040d81c0000041080001f400003df8ed380c7e0e) (.cut .d 0 (unpack 100
    0x0351a010000450800029701a01000044e8120000045081e0c0001c01c01f01c01000044e8170000044f8001000044c8bc300d01000044b80001d01f001175a01000044380003d7500004418fd01a2c000004458380caa00000452801d01c) (.cut .b 0 (unpack 100 0x00031a4d01000045d81100000460801d) (.cut .c 0 (unpack 100
    0x00001c01f7e01c31a01000046c80001f01e01aaadc01000046980000d75000045f8fc01000045e84e0000046e8) (unpack 100
    0x00001d4f001d01f7e100c0100004ad800001d4f001d01f7e01a0100004a981d000004ab8290c00001c4f01e51a051a4c01a160a000297500004a78fc2c0d0100004a680501000049d80001f01e7000049a8110d200000049e82c0c0100004998))))))))) (unpack 100 0x0))) (.cut .b 0 (unpack 100
    0x00001f4d001375a001d01f01d001375a110e0100005338000117000d75a00117000d75ace1a000005308260d01000052e800100004e58bd0001770100004c3800100004c08bd0100004bf826000004c4801d350e01000048080001d7010000280803100002668be010000265826000002818320de7000005358) (.cut .t 0 (unpack 100 0x0) (.cut .c 0 (.cut .t 8459 (.cut .t
    2102 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x0001e01000099b801e110000099d8) (.cut .t 4078 (unpack 100 0x0) (.cut .d 0 (unpack 100 0x00001c4f01c0100014d180000d75a8c0100014cf803100014c68bc0100014c5801c010001491801c01000139e859000014d2801c) (.cut .b 0 (unpack 100
    0x0301000163680006b75000162e8fe01000162d826000016378) (.cut .t 7689 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x000897010001e1b801e1200001e1c8) (unpack 100
    0x0001e4c001e01c7f01a31a031a4c01000210880001f400021058ec010002104800001c4f001d75a0001d75a8c0100020f4803100020ef8bc2f000020f683b0e0100020ee80001e01f0100020e9801e14000020ea8200c0100020d580001d7010002068801e120000206981e0c0100020558)))))))) (unpack 100 0x0)) (unpack 100 0x0))))))))))))), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_17_17 : Covered 5 17 ⟨⟨6,8⟩,⟨4,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨54,62⟩,⟨55,0⟩⟩ :=
  bisect .s 57 node_17_15 node_17_16

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_17_18 : Covered 5 17 ⟨⟨6,8⟩,⟨4,0⟩,⟨2,2⟩,⟨2,0⟩,⟨2,0⟩,⟨54,62⟩,⟨55,0⟩⟩ := by
  refine ⟨(.cut .s 0 (unpack 100 0x002001c01f31a031a4c01e01a05100000558bc01000005480001f01e7000004e8110c01000004d800011731a0011731a8e01a00001f4e7aac01000004a800100000458bc380000004d8440b94090100000418a3000000588421901a7901100000388042194000003b8e91b0b005100000378b901b110cec0000005e8) (.cut .t 81 (.cut .b 0 (unpack 100
    0x0) (.cut .a 0 (unpack 100 0x0) (.cut .s 0 (unpack 100 0x0301000004f8b00000508001000004e8bc000d65901000004d800001f4e0100000478000d659180a1d0c0001f01c01e00001f4c7eaa01a001a4c0100000458000d659300a0000d7500000418fc460b0100000408) (.cut .t 78 (.cut .s 0 (unpack 100
    0x00001175a8c01000004c800100000468bc000001f4c7e31a031a4c01000004481d0000004680001f01e01aa00000408140c410b01000003e8) (.cut .t 61 (unpack 100 0x1) (.cut .s 0 (unpack 100
    0x0001f4c001c01f01cae01000004d8031a4c01000004b800001f4e0100000458110000004681d0c0001f01c01e31a01a0001e4a7c0100000438230000004680001f01e01aa000003f8140c470b) (unpack 100
    0x0301000004b80001e4a7c01000004981e0000004c80301a0100000438ea110c00001f4c01e01000004380501a400000438ec01000004182e000000448011000003e8bc470b)))) (unpack 100 0x0))))) (unpack 100 0x0))), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_17_19 : Covered 5 17 ⟨⟨6,8⟩,⟨4,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨54,62⟩,⟨55,0⟩⟩ :=
  bisect .c 2 node_17_18 branch_17_17

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_17_20 : Covered 5 17 ⟨⟨6,8⟩,⟨4,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨54,62⟩,⟨27,54⟩⟩ := by
  refine ⟨(unpack 100 0x1), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_17_21 : Covered 5 17 ⟨⟨6,8⟩,⟨4,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨54,62⟩,⟨27,0⟩⟩ :=
  bisect .t 54 node_17_20 branch_17_19

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_17_22 : Covered 5 17 ⟨⟨5,5⟩,⟨4,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨54,62⟩,⟨27,0⟩⟩ := by
  refine ⟨(unpack 100 0x0011000003680110000038842191100000318e90110000028801100000298b9180c11a3a09011000001e801100000208b9180d650000003b8), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_17_23 : Covered 5 17 ⟨⟨5,8⟩,⟨4,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨54,62⟩,⟨27,0⟩⟩ :=
  bisect .a 5 node_17_22 branch_17_21

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_17_24 : Covered 5 17 ⟨⟨5,8⟩,⟨4,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨47,53⟩,⟨27,0⟩⟩ := by
  refine ⟨(.cut .a 0 (.cut .t 70 (.cut .c 0 (unpack 100 0x0110000021801100000238b9) (.cut .s 0 (.cut .t 41 (unpack 100 0x1) (.cut .b 0 (unpack 100 0x011000002e8011000002e8b9) (.cut .s 0 (unpack 100
    0x000001e4d7c01ddf001d01f7c01e31a01a0301a01e700000458110c01a0000d7500000418fd01a00001d01d7f01e01000003e80001e4000003c8ed270000003f8330c01000003b8) (unpack 100
    0x04301a30001c4d01f01cda100e01a0501a501a4eaadc01a00001f01a0001f4a7e100c15000000408210d01a0001000003d800001f4e01000003a8110a160d250a2a0c8309010000038892000000458)))) (.cut .t 64 (.cut .t 40 (unpack 100 0x1) (.cut .b 0 (unpack 100 0x011000002a8011000002b8b9) (.cut .s 0 (.cut .t 54 (unpack 100 0x0) (.cut .s 0
    (unpack 100 0x0001c4d01c01f01e00001d4c0001d4c01d01cdf160e1b0a01c01000003e80001f01e00001c4f7eaa01a001a4c1c0a210d01000003a80000d701000003980001f01e51aaadd1e0000003a82a0c) (unpack 100
    0x000001d4f01eac01000003d80001c01c01f01e01a000d75a0001f01e000d75ae000003b8180c01a360000003c8420d5d0000003e803010000038801de00000398180c))) (unpack 100
    0x00001d4c001c01d01caf01e000001c4d01cafde100a01a001a4c01a03100000398bd01a0001d01f01e51a01a01100000358bd1d0a220c000001d4c7fae01a00001d01f7eaadc01000003b80000d731a000d731a8c120a170d01a0001000003780301a4a7d140a190c64091100000348de0000003d8)))) (unpack 100 0x0)))) (unpack 100 0x0)) (.cut .t 0 (unpack 100
    0x000011a30001f4e11aa0000035814091c0b110000033830100000358b9011000002a8011000002b8b9180b540c1100000288004011000002e8b9011000002e8b91b0b200c11000002b82f09960d) (.cut .c 0 (.cut .s 0 (.cut .t 121 (.cut .b 0 (unpack 100
    0x04001f01a0001f4a7e01000003e8030100000388b00000398150b330938000000408000000d70100000398f000003a8190b1e0000004082a0901b) (.cut .a 0 (unpack 100
    0x04301a3001f01c7aae01a0501a501a4eaadc01000004180001000003d8b000003e8150c45094a0000004580001f01c01e31a01a0001e4a7c01000004380001f01e7000003f8110c01000003e8420000004684e09) (.cut .s 0 (unpack 100
    0x0001f4c51a051a4e0100000778000001375a8ebaec010000073800011701a01e010000066815000000688210c00001f01c7e01000006580000d70100000638031a4e15000000648210c0100000618430a0001f01e700000598110c5d0b0100000588) (.cut .t 118 (.cut .t 80 (unpack 100 0x0) (unpack 100
    0x400100000758000001375a8cb00000758150e01a0001f0100000728031a4e140a190c0100000708000000d75a8eb00000658150c01000006380001c01f000d75a01c01a0031a031a4caade01000006180001e400000618ec01000006080001f31a01e010000056814000000588200c6b000000658770bec09)) (unpack 100 0x0))))) (unpack 100 0x0)) (.cut .t 104 (.cut .b 0
    (unpack 100 0x03010000038830100000388b901b1b00000039800000d70100000398f000003a801b001000003a801be92c0000003b8380901b) (.cut .a 0 (.cut .s 0 (unpack 100 0x000001e4c01000003d8110000003e8030100000388b00000398150c001c01f01e0001c01f7eaa01c01000003e80000d70100000398f000003a8190c40097a000000408) (unpack 100
    0x0001c01f01e00001c4f7eaa01a001a4c01000003a80001f01e51aa00000388140c001a00001f4e7aac01000003b80051a400000388ec2a096f0000003d8)) (.cut .s 0 (.cut .t 77 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x00011701a00117001f4abc150e01a0001a001a4eaadc01000006480351a01e0100000598110000005b81d0c0501a5001c4a7e01a0031a031a4eaadc0100000568290000005a803000d75a3000d75a8e01a15000000508210c5a0b) (unpack 100
    0x000001c01c7f01cde010000065800001f4e700000638110c0100000628390000006680001f01e0100000588110a160c00031a031a4cae001175a0001175a8c010000055828000000588001000004e8bc410b))) (.cut .t 98 (.cut .t 73 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x00001f4c01a001a4e01a0001f01a001a4eda100c0100000508310a0001f01a0001f4a7e100000004b81c0c00011751a0011751a8e01a00001f4e700000538110c0100000528340000005680301000004b8b000004c8150c5909) (unpack 100
    0x000013701a0013701a8c120e01a0001e4a7c01000005d82d0000006080501a501a4e010000053814000000558200c301a30001f4c7aae01a00013701a00137001f4abe150a1a0c01000005e80001170100000558f00000568190c5809))) (unpack 100 0x0))))) (unpack 100 0x0))) (.cut .s 0 (.cut .t 0 (unpack 100 0x0040190100000668019110b160c) (.cut .b 0
    (.cut .a 0 (unpack 100 0x04301000007c800001a4d7aae010000079803010000070830100000708be18000000718240d49094e0000007d80001e01000007e8000100000748001a4e01000007281b000000758270d390000008084509) (.cut .s 0 (.cut .t 614 (.cut .t 244 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x0001d701000013c801d01000013880001f7010000130801d120000013181e0e01000012d80001f0100000fb800100000f58be1b000000fc8270d730000013d8) (unpack 100 0x3010000265800100002558bd010000254803001375a3001375a8d01000023b8031000022e8bd290000023d8350e01000022d800017701000019980000d7500001878fe200000019a82c0d0100001868)))
    (unpack 100 0x0)) (.cut .t 537 (.cut .s 0 (.cut .t 231 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0001e01d01f01000012680001f400001238ed01000012280003100001198bde000011d8180e0100001188000000d7500000e88fe12000000ee81e0d76000001278) (unpack 100
    0x0001d4e01f01d0100002188031000020c8bd01000020b8030100001f8801de00001f98180e0100001ee80001e400001768ed0100001668))) (unpack 100 0x4)) (unpack 100 0x0)))) (.cut .a 0 (.cut .s 0 (.cut .t 1907 (.cut .t 344 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x00017701a00177001e01f7aed0100001fb801d0100001f080001f31a031a4d0100001de801d1a000001e08260e0100001d5803010000167800100001598be18000001688240d8b000001fd8) (.cut .t 574 (unpack 100 0x0) (.cut .c 0 (unpack 100
    0x0001d70100002ed8001d70035731a800002ed8160c0100002eb800001f4e700002e78110c0100002e6801c0100002ce80001d70100002af801c0100002ab801c1f000002b082b0e01000029680001e400002688eca8000002ee8) (.cut .t 1022 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x030100004cd80002b701a002b7001f4abe15000004ca8210d0100004c880301a301a4ea000048a8140d0100004888000257001d75a0100004318001000042f8bd01000042e801d300000043383c0e9c000004ce8) (.cut .t 1337 (unpack 100 0x0) (.cut .d 0 (.cut .t 1557 (.cut .b 0 (unpack 100
    0x00017701000059480001375000058f8fd01000058e82a00000595801d) (unpack 100 0x00001c4f7d000d75a0000d75a8c01000061380001f01d51a01000060e814000006108200c0001c01000060d8ea01c140d010000608800001f4d0100005f880001d7500005f38fd22000005f982e0c0100005f280001c0100005a8801c0100005a5801c010000591828000005a98340d)) (unpack
    100 0x0)) (.cut .t 1585 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x0001170100006b580002975a8e0100006b38050100006ad80002b75a8e15000006ae8210d0100006ab852000006b68030100006338051a4e110000063481d0d) (.cut .c 0 (unpack 100
    0x0004f70100006d38004f7001f0100006d28e00006d381c0c0001f01c01aaa01c100e0100006d080001e400006cd8ec0100006cb800001a4e700006b18110c0100006af886000006d48) (.cut .t 1854 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x00001f4d01000074880001f001d75a0001d75a8d15000007488210e01000074680001e400007408ed50000007498) (unpack
    100 0x0017701a00177001f01c7aed31a031a4c01a000025751a8d01cea110e01000076e80001d01000076980000d75a8e0100007678220000076a82e0c00000d7001f0100007668e000076781c0c001a0001f7500007658fc150e0100007648440a0001e400007608ec590d01000075e8)))))))))))))) (unpack 100 0x0)) (.cut .t 1320 (.cut .s 0 (.cut .t 319 (unpack 100
    0x0) (.cut .b 0 (unpack 100 0x0000d70100001c5800100001bd8bd0100001bc80001a001a4d0100001ae803100001a78bd21000001b082d0e0100001a680001d701000014b800100001408be1c0000014c8280d8d000001c68) (.cut .t 507 (unpack 100 0x0) (.cut .c 0 (unpack 100
    0x0001c01000027d800100002798bc01000027880001e01f01aa00002688140c0100002668000177010000251801c01000024e801c1f0000025282b0e01000023e80301000021a801ee000021b8180c9c0000027e8) (.cut .t 827 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x0001170100003bb803100003b98bd0100003b880002f7500003928fd01000039180001d01000035b801d110000035d81d0e62000003bc8) (.cut .t 1022 (unpack 100 0x0) (.cut .d 0 (.cut .t 1145 (.cut .b 0 (unpack 100 0x00025701000043280001f400004308ed01000042f82900000433801d) (unpack 100
    0x00001d4f7c01000047880001d01d01f010000476814000004778200c000100004758ba01c110d010000473800001d4f01000046a800100004678bd1e0000046b82a0c010000466800031a4c01000043b80001f400004318ec01000043082b0000043e8370d)) (unpack 100 0x0)) (.cut .t 1158 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x0001d01f002b75a01e0100004c9800100004c68bd0100004c5832000004cb80001e400004878ed) (.cut .c 0 (unpack 100 0x0003b701a003b701a8c003b7001f4a01cee0100004d8800100004d68bc0100004d5800100004c88bc0100004c785a000004da8) (.cut .t 1294 (unpack 100 0x0) (unpack 100
    0x031a001f01d31aac031a01c7e01000052680500001e4f7daa01a00001f4d7aae010000522826000005258320c00001a4c000d75a0001f000d75a0000d75a8c15000005228210e01a360a0001e4000051f8ec4b0d01000051e80301a51a051a4e010000512800002b75a01eb00005108150d300000051583c0c))))))))))))) (unpack 100 0x4)) (unpack 100 0x0))) (unpack 100
    0x0)))) (.cut .t 0 (.cut .b 0 (.cut .a 0 (.cut .s 0 (unpack 100 0x00000d701a8d000d7001f4a01dee0100000698250000006b80001f0100000628001a4e14000000638200d301000006d83051a051a4da000006d8140e01000006b8000000d75a8e010000063815000000658210d52090100000608) (unpack 100
    0x000001f000d75abd0000d75a01dbe01000006382500000065800001f01a7ea000005d8140d001f01d01a00001f4d7aae01000006580001f01e01000005e8110000005f81d0d410901000005b898000000678)) (unpack 100 0x0)) (unpack 100 0x0)) (.cut .b 0 (.cut .a 0 (unpack 100 0x0) (.cut .s 0 (.cut .t 338 (.cut .t 174 (unpack 100 0x0) (.cut .s 0
    (unpack 100 0x001f7010000151801d01000014d80001d400001468ee01000014180001000010880001f400001028ee1b000001098270d0100001018003001f4a7d0100000dc80000137001f4abde00000d98180e0100000d78000100000bc801e0100000b8818000000bd8240d62000000de86e0b) (.cut .a 0 (unpack 100
    0x000000d75a8d0100000d280001d400000d08ee0100000ce800001e4f0100000b58050100000b18baee21000000b682d0d60000000d58) (unpack 100 0x0001d701a01000013b80001f400001388ed010000137800001d4f010000131801d14000001328200e01000012e8000000d7500000f68fe12000000fb81e0d0100000f58860000013d8)))) (unpack 100 0x0)) (.cut .t 280
    (.cut .t 0 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0000100000bb8bd000117500000b9801d120e0100000b880001f0100000a38000100000a08baee1e000000a482a0d5c000000bd80001f0100000c48000117500000c28fd01a003001f4a7da00000c08140e0100000be8030100000a8801e0100000a6818000000a98240d6c000000c587809) (.cut .s 0 (unpack 100
    0x001d01000011580000d7010000110801d120000011181e0e01000010e8000100000e480001d7500000e08fe1c000000e58280d0100000df8) (unpack 100 0x030100001098000177500001078fd01000010680001d01f010000103801d14000001048200e0100001008000100000da801ee00000db8180d0100000d687a0000010a8)))) (unpack 100 0x0)))) (.cut .a 0 (.cut .s
    0 (.cut .t 541 (.cut .t 221 (unpack 100 0x0) (.cut .s 0 (.cut .b 0 (unpack 100 0x03001175a01000012e8001000012b8bd01000012a8000001f400001228ed110000012681d0e010000121800000137500000ee8fe0100000ed81c000000f38280d80000001308) (.cut .t 327 (unpack 100 0x0) (.cut .c 0 (unpack 100
    0x00011701a01c010000176800100001708bc01000016f8000177010000168805100001628bc1c000001698280e010000161800013701000015280001f400001488ee1f0000015382b0c91000001788) (.cut .t 436 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x000001e4f7d0100001d28000117500001c98fd0100001c88030100001bd805100001b58bd18000001be8240e57000001d38) (.cut .t 485 (unpack 100 0x0) (.cut .d 0 (unpack 100
    0x000117001375a00117001375acc00117001375a01cfd0100001fe8000017701a8dbaec0100001fb8000100001f2801c0100001f0818000001f38240d0001f01d0100001f0811000001f1800100001e68bd2a0ca50a) (unpack 100
    0x00001d4c7e001d01c01eaf01a00001d4e01faadc0001c01c01e01fda01c130d31a01a0001e01f01da00002198140c01000021880001c01e01f01c01000020e8031000020c8bc01000020b82e0000020f83a0d0301000020b8b000020c8000137500001ff8fd260c0100001fe8)))))))) (.cut .b 0 (unpack 100
    0x0001d701000011d801d010000119803010000115801de00001168180e01000011180000d70100000e780001770100000e18fa120e25000000e88310d770000011e8) (.cut .t 486 (.cut .t 306 (unpack 100 0x0) (.cut .c 0 (unpack 100
    0x0301a01c01000015b801c01000015680000d701000014f80001175000014a8fc200000015082c0e01000014980000100001338bee000013d8180c740000015d8) (.cut .t 400 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x00001e01f7d0100001a980001e01f700001a28110d0100001a180005100001918bde00001988180e4f000001aa8) (.cut .t 441 (unpack 100
    0x0) (.cut .d 0 (unpack 100 0x0001f002575a0002575a8c0002575a01cbd01a03100001cd8bc0100001cc80000d70100001c5801c0100001c381c000001c68280d000100001c28b00001c3801d180c84000001d08) (unpack 100
    0x00001e01f7cad0100001e5800017731a0017731a8d120a170c0100001e28000100001da801c0100001d8818000001db8240d0001f01d0100001d8811000001d9801d200c01a))))))) (unpack 100 0x0))))) (unpack 100 0x0)) (.cut .t 408 (.cut .t 196 (unpack 100 0x0) (.cut .s 0 (.cut .b 0 (unpack 100
    0x000001f4a7d0100000fd80001d01f0100000f9800100000f78bd1e000000fa82a0e0100000f68000100000d3805100000d08be0100000cf822000000d482e0d7e000001008) (.cut .t 273 (unpack 100 0x0) (.cut .c 0 (unpack 100
    0x00001e4c01f001f75a0001f75a8c010000130801c01000012d800001c4f01c010000128803100001258bc210000012982d0e010000124803010000118801ee00001198180c89000001328) (.cut .t 345 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x00025701000016c801d01000016680001000015f80001f4000015a8ed1b000001608270e470000016d8) (unpack 100
    0x001f01c51a051a4d01a00001e01f7daadc010000195800013701a01c01000018e815000001908210d0001000018d8b000018e801d180c010000186800000d75a001f01c000d75aed01c010000186800501a4c01000017e8110a160d00001f4d01000017e8110000017f801d200c630000018886f0e0100001788)))))) (.cut .b 0 (unpack 100
    0x0001d01f31a0100000f3800100000f18bd01a00001a4d700000ee8110e0100000eb80000d70100000cb8000100000c78baee1f000000cc82b0d72000000f58) (.cut .t 377 (.cut .t 260 (unpack 100 0x0) (.cut .c 0 (unpack 100
    0x00001e4c01f01c01000012080001f4000011d8ec01000011c803010000118801ce00001198180e010000115800011701000010a805100001058be1c0000010b8280c83000001218) (.cut .t 325 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x00001f4d0100001548001000014f8bd01000014e80001d400001498ee38000001558) (unpack 100
    0x000d7001175a000d7001175acc010000177803000d75a01c010000171815000001738210d0001370100001708f0000171801d1c0c01a00025701a001d75a0001d75a8c01000016a80001170100001658f00001668190d001a001000015f8bd110c550000016d8610e01000015e8))))) (unpack 100 0x0))))) (unpack 100 0x0))) (unpack 100
    0x000000117010000c3b800025750000c378fe010000c368001000096d8be01000096c84100000c3c84d0d01a550c000000013750001ea88fe010001ea7801e01000116e82900001ec68350d01a3d0c4209a00b01a01a019)))))))), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_17_25 : Covered 5 17 ⟨⟨5,8⟩,⟨4,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨47,62⟩,⟨27,0⟩⟩ :=
  bisect .s 53 node_17_24 branch_17_23

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_17_26 : Covered 5 17 ⟨⟨5,8⟩,⟨4,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨47,62⟩,⟨13,26⟩⟩ := by
  refine ⟨(unpack 100 0x1), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_17_27 : Covered 5 17 ⟨⟨5,8⟩,⟨4,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨47,62⟩,⟨13,0⟩⟩ :=
  bisect .t 26 node_17_26 branch_17_25

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_17_28 : Covered 5 17 ⟨⟨5,8⟩,⟨3,3⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨47,62⟩,⟨13,0⟩⟩ := by
  refine ⟨(unpack 100 0x01100000208), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_17_29 : Covered 5 17 ⟨⟨5,8⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨47,62⟩,⟨13,0⟩⟩ :=
  bisect .b 3 node_17_28 branch_17_27

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_17_30 : Covered 5 17 ⟨⟨6,8⟩,⟨4,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨63,68⟩,⟨55,0⟩⟩ := by
  refine ⟨(.cut .t 0 (.cut .b 0 (.cut .a 0 (.cut .s 0 (unpack 100 0x0000d6300001f4d7e01000004a80001f01e700000478110d0100000468330000004b83f09301000004b80001f01e01aa00000488140d01000004682d09790000004c8) (unpack 100
    0x00000100000458b0000046801100000428bd41911000004182f0000004780001d01f7e01a01000004680001f01e700000448110d0100000438360975000000488)) (.cut .s 0 (unpack 100 0x000d60000001f4e0100000688110a160d1b0b2009000000d701000006a8f000006b8190d1e0b23090100000648) (unpack 100
    0x0000011701a8d0011701a00117001f4abd150e01000006682e00000068800013701a0013701a8e120000006081e0d4195f0b005000d75a5000d75a8e01000006a81c0000006c800001f4e0100000628110000006381d0d490b4e0901000005e8))) (unpack 100 0x0003001f51a051a4e000d75a140000006d8200d419280c01901000006a80193d0b)) (.cut .b 0 (.cut .a 0
    (unpack 100 0x0) (.cut .s 0 (.cut .t 144 (.cut .s 0 (unpack 100 0x031a031a4d000d75a0000d75a8e01000008d80000d7500000808fd01000007f80001a001a4d001a0001f4a7dde010000074801d26000000768320b) (unpack 100
    0x000d60000d7001775a000d7001775acd01a00011701a0011701a8d120a170e01000008a80501000007d8b000007e8150d5b0000008e8000137010000073800137001a001a4da00000738180e01a01d310000007483d0ba809)) (unpack 100 0x0)) (unpack 100
    0x00001d01000007b80001a001a4da000007b8140e0100000798300000007c800001a4e700000708110d41901b001d01e01000008080001f01a001a4e010000074817000000768230d01b3b0996000000818))) (.cut .a 0 (.cut .s 0 (.cut .t 171 (.cut .s 0 (.cut .b 0 (unpack 100
    0x0501000008885301a3001f4a7dd00000888170e010000086800001a4e0100000798110000007b81d0d51000000898) (unpack 100
    0x00100000aa8031a4d031a01d7c01a030100000a8830001175a800000a88120d30001175a800000a8801d150c3a000000a98460e0100000a6800001a4d001a01d7e10000000a381c0c0100000a080000100000958bc0000d701a80000095801c150e01000009380001e400000908ec410000009684d0d01000008e8)) (.cut .s 0 (.cut .b 0 (unpack 100
    0x00001d4e01000008580001e0100000788ea110d260a) (.cut .t 168 (.cut .t 139 (unpack 100 0x0) (.cut .c 0 (unpack 100 0x0030013701a800000928120c001a01c7e01000009080000d701000008d80001175a8e190000008e8250c53000000938) (unpack 100
    0x001f01c001175a31a031a4d031a01d7c031a01d01cae0000100000a48bdec00001c4f01c01a01a100d001d01f01a01a001a4d130c2c0e410a01a0001000009f8001a4d001a01d7e1a000000a08260c01000009d8))) (unpack 100 0x0))) (unpack 100 0x000d6))) (unpack 100 0x0)) (.cut .t 152 (.cut .s 0 (.cut .b 0 (unpack 100
    0x0301a01d01e00001a4d7eaa010000079800100000708bd2d0000007d8) (unpack 100 0x001c01f01a01a001a4d001a01d7c001a01d01cae000000d7001f4abdec110e160a01a0001f01d01000009080031a031a4da00000908140e29000000918350c01000008e80001c01f01a001a4c001a01c7e01000008580001e400000818ec330000008783f0d01a)) (.cut .b 0 (unpack 100
    0x0001f01d01e00001f4d7eaa010000075801d23000000778419) (.cut .s 0 (unpack 100 0x4) (unpack 100
    0x000001d4c7f31a031a4d01e01c00000d7001775acdfe0000d7001775acd000d7001775a000d7001775acd1a0e2d0c430a01a0001f51a051a4d051a01d7e160000008a8220c010000088800000d701a8e000d701a000d7001f4abe150c01000007e80001e4000007c8ec3e0000008084a0d01000007b8eb000000908)))) (unpack 100 0x0))) (.cut .s 0 (.cut .t 0 (unpack 100
    0x0) (.cut .s 0 (.cut .t 0 (unpack 100 0x00000100001ab803100001a08be180c1d0d01000019f80001f01d51a0100001738001000016e8bd001000016b8000117500001668fd1c0e01000016580001e0100001188e000011e8180d67000001758730ca30b) (.cut .a 0 (.cut .b 0 (unpack 100 0x0) (.cut .t 806 (.cut .c 0 (unpack 100
    0x0001f001f75a0001f75a8c01a01c0100001e580000d70100001d98f00001da8190c030100001d780002975a8c0100001d581f000001d8805100001cc8bc380e0100001cb801c8b000001e88) (.cut .t 608 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x05001f75a5001f75a8d01000028c80001e01f0100002798110000027a81d0d0000d701a01d01000027181500000273801d240e650000028e8) (.cut .t 707 (unpack 100 0x0) (.cut .t 0 (unpack 100
    0x0000100002e68bdec000011701a00117001f4abc0100002e08000297500002dc8fc0100002db83a000002e28460d00002975a01d0100002db815000002dd800100002c48bd2e0c7d0e) (.cut .d 0 (unpack 100 0x0000137002f70100002fb8f00002fc81d0c001a0001f400002fa8ec140d0100002f980000100002f58bde00002f68180c60000002fd801d01c) (unpack 100
    0x00001d01e7fac010000325800001d4e01f31ad00003258170c01a030100003238001a4c110000032481d0d01a000029731a8db000031e8150c01000031c800029701a01c01000030680001f400003018ec01000030082f0000030883b0d0301a01d01000030081100000302801d200c))))))) (unpack 100 0x0))) (.cut .b 0 (unpack 100
    0x0001d01000035e8001000033e8bd0001d0100003308e0000331801d1b0e01000031380001770100001fc800100001ec8be0100001eb826000001fd8320d7a000003608) (.cut .t 0 (unpack 100 0x0) (.cut .c 0 (.cut .t 1908 (.cut .b 0 (unpack 100 0x0000100004728be010000471818000004ce8) (.cut .t 1543 (unpack 100 0x0) (.cut .d 0 (unpack 100
    0x0001c01000069d80000d7500006988fc010000697801c01000067e8360000069e800100006088bc) (unpack 100 0x001170100007738001170017701a800007738160e31000077180001f31a031a4eda100c0100007708000011701a8eb000076b8150c01000076980002f701a01eb000074b8150c010000749800100006b68bc)))) (unpack 100 0x0)) (.cut .t 0 (unpack 100
    0x0) (.cut .b 0 (.cut .t 258942 (.cut .t 8521 (unpack 100 0x0) (.cut .d 0 (unpack 100 0x0001d0100037f680001f400037d78ed0100037d6801d0100035d0835000037f880001f75000214a8fd) (.cut .c 0 (unpack 100 0x00001f4e010004bfd801e010004b9681e00004bfe8) (.cut .t 144213 (unpack 100 0x0) (.cut .c 0 (unpack 100
    0x000002f750024a918fe010024a90801e1f00024aab8) (.cut .t 232439 (unpack 100 0x0) (.cut .d 0 (unpack 100 0x0001d01003b00e8001003afef8bd01003afee8051003addd8bd01003addc80510038bf88bd490003b0108) (unpack 100
    0x030001f4e7aad01003f37c801d01003f35880001003f3308031a4d01003f32e801d1e0003f33182a0e01003f30b803001175a01003f0f680001775003f0ab8fe230003f0f882f0d01003f0aa8000000d75003c9e58fe120003ca2b81e0d01003c9e48)))))))) (unpack 100 0x0)) (unpack 100 0x0)))))))) (.cut .s 0 (.cut .t 0 (.cut .a 0 (.cut .b 0 (unpack 100
    0x0001f70100001628001000015d8bd00001f4d01000015a8110000015b80001f400001568ed2d0e01000015580001e01000010e8e00001138180d73000001638) (unpack 100 0x00300100001bc80001f4a7c0100001ba81e000001bd801c2d0e0100001b180301000019480001f4000018a8ee1b000001958270c670d0100001898)) (unpack 100 0x0)) (.cut .a 0 (.cut .b 0
    (unpack 100 0x0) (.cut .t 728 (.cut .c 0 (unpack 100 0x0001f01c0100001c980001d75a8c0100001c7801c01e01c2e000001ca8) (.cut .t 563 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x03002575a3002575a8d01000025880000d70100002488f00002498190d0002970100002428f000024380001d7500002348fd2a0e670000025a8) (.cut .t 648 (unpack
    100 0x0) (.cut .t 0 (unpack 100 0x0000100002a58bdec0030100002a080000d75000029d8fc01000029c826000002a18320d00000d7001775acd01000029b8190000029d801d280c630e) (.cut .d 0 (unpack 100 0x030100002b780001375a8c0001375a0001375a8c120d0100002b5800000d75a0000d75a8d01a15000002b28210c5a000002b8801d01c) (unpack 100
    0x00001d01e7f01adc001e01c01f00001e4c7faa01c190d0100002d680001f0100002d2800001e4f7aad1a000002d38260c0100002d08000013731a8c0100002be80002b7500002bb8fc0100002ba830000002c083c0d00002b7001e01f7aed0100002b981b000002bb801d2a0c))))))) (unpack 100 0x0))) (.cut .b 0 (unpack 100
    0x0000297001e01f7aed010000306800100002ed8bd0001d0100002e18e00002e3803100002ca8bd250e0100002c98000100001dc800100001ce8be18000001dd8240d83000003088) (.cut .t 0 (unpack 100 0x0) (.cut .c 0 (.cut .t 1526 (.cut .b 0 (unpack 100 0x00029701000042380003d7500003e08fe0100003df82a000004248) (unpack 100
    0x003b70100005f580000d7500005f18fc0100005f080000d7001175a01ef00005dd8190c0100005db800013701a0013701a8e01000057981c0000057b8280c000002975a8c01000056b801c0100005688000177500005578fc01000055683d0000056d801c4c0e0100005068)) (unpack 100 0x0)) (.cut .t 0 (unpack 100 0x0) (.cut .b 0 (.cut .t 7428 (.cut .t 4048
    (unpack 100 0x0) (unpack 100 0x00597010001d0380001f40001cfb8ed010001cfa800001f4d010001cf480001f40001cec8ed2100001cf582d0e010001ceb80001d7010001c6c801e1200001c6d81e0d010001c5e803010001570801e010001568818000015718240d0001d010001390800100013508bd01000134f82500001395801d340e)) (unpack 100 0x0)) (unpack 100
    0x000001000eb5d8bd01a110c160e01a01a)))))))) (unpack 100 0x000d6)))) (.cut .t 2131 (.cut .t 0 (unpack 100 0x0) (.cut .s 0 (.cut .t 231 (unpack 100 0x0) (.cut .t 0 (.cut .a 0 (.cut .b 0 (unpack 100
    0x000001e4d7f0100001218001000011e8bd0001d701000011d8f000011e801d1c0e01000011984b000001228000100000ea80000d7500000e88fe1c000000eb8280d) (unpack 100 0x00001d4e7c0100001a180000d731a001f75a0001f75a8c0100001628001a4c0301a01c01000015b8110a01c190e010000156800010000142801ee00001438180c01000013d876000001658820d))
    (unpack 100 0x000301000016e8000137500001678fe0100001668260000016f8320d370c)) (.cut .a 0 (.cut .b 0 (unpack 100 0x0) (.cut .c 0 (unpack 100 0x0) (.cut .t 501 (.cut .b 0 (unpack 100 0x0001f70100001b58000100001ac8b00001ad8150d0001d0100001a98e00001aa801d1b0e47000001b68) (.cut .t 462 (unpack 100 0x0) (.cut .t 0
    (unpack 100 0x000001f0100001db8e00001dc8180d1d0c0000100001da801c0100001d8818000001db8240d0001f01d0100001d8811000001d9801d200c4d0e) (unpack 100
    0x0001f01a7c0001e4c01f01a0001f4a7c160d0100001f3800001d4e01f01a001a4d130a180c0100001f08050100001e8801c0100001e6818000001e98240d0001f70100001e68f00001e7801d1c0c00001c4d0100001e5800017731a0017731a8d01a15000001e48210c36000001e6801d01c480e)))) (unpack 100 0x0)))) (.cut .b 0 (unpack 100
    0x0000d7002575a000d7002575acd010000209800100001fe8bd00501a4d0100001f9811000001fb805100001ef8bd2a0e0100001ee8690000020b801d) (.cut .c 0 (unpack 100
    0x003001d75a8c01000030c800001e4f700003078110c01000030680003570100002ec8f00002ed8190c0001a01c0100002e9801c0100002e581e000002eb80001f400002cd8ec3a0e0100002cc80001e4000027e8ec0100002668b30000030e8) (.cut .t 1155 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x000001f4d7e010000527800001f4e700005238110d01000052280003b70100004d98f00004da8190d0001d01f000d75a0100004c6801d0100004c3825000004c8800100004848bd3e0e92000005288) (.cut .t 1576 (unpack 100 0x0) (.cut .t 0 (unpack 100
    0x00000003d75a8e0100006cb815000006cd8210d260c0030100006c5805100006bf8bc0100006be80001f400006a58ec0100006a483c000006c68480d0001d0100006a08e00006a8801d1b0c6c0e) (.cut .d 0 (unpack 100
    0x03001375a01c0100007608000100007588baec0531a01c01000075681100000758801c200d010000750803010000738801d010000730818000007398240c7b00000762801d01c) (.cut .b 0 (unpack 100 0x05010000768800049701a00497001f4abe15000007608210d01000075e83a00000769801d) (.cut .c 0 (unpack 100
    0x0301a301a4e51a051a4c01000078c80001f7500007868fc01000078580001f7002f75a001f7002f75ace1a000007658260c01000076386c0000078f8) (.cut .t 2066 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x00001d751a8d001d751a01dbe01000081e80001a001a4ea00008148140d3a000008208) (unpack 100
    0x0001f4c003d75a0003d75a8d31a031a4e01a0000177004f75a00177004f75acd1a0e1f0a240c01000084e800001a4d001f01a01dae01000084681d000008488290c00000d70100008458fe000d70011701a80000845801e190c0100008438390a0031a031a4ea000083c8140c560d01000083a8))))))))))))))) (.cut .t 1701 (.cut .t 0 (.cut .a 0 (.cut .b 0 (unpack 100
    0x0001f0100001078050100001048b00001058150d0001d01f0100001038110a01d190e01000010080001370100000d88001a4e15000000d98210d73000001088419) (unpack 100
    0x00000100001748b00001758150d030100001728ba01d110e2f0c01000016d80001d701a01c01000013b8030100001368b00001378150e030100001368b000013780001f7500001318fe260c0100001308000001d75000011e8fe120000012181e0c840000013d8900d01000011d8419)) (unpack 100 0x000001f0100001458051000013f8be1b000001468270d01000013e8419390c))
    (.cut .a 0 (.cut .b 0 (unpack 100 0x0) (.cut .s 0 (unpack 100 0x4) (.cut .t 425 (.cut .c 0 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x0031a01d01ea000017b8) (.cut .t 398 (unpack 100 0x0) (.cut .t 0 (unpack 100
    0x0000001f4c51a01c010000196817000001988230d280e0000100001978b00001988150d000100001958b0000196801d180e360c) (unpack 100
    0x00001f4c7d002575a0002575a8c0100001a7800001f4c31a031a4c01000019f81a000001a18260d0301a30001f4c7aad01000019e800001f4d01000019d8110000019e81d0c3b000001a0801d4a0e0301a301a4d01000019e814000001a0801d01e260c))))) (unpack 100 0x0)))) (.cut .b 0 (unpack 100
    0x000100001b8800100001b08bd0001f01d0100001ae8110a01d190e0100001a6801d42000001b98419) (.cut .s 0 (unpack 100 0x4) (.cut .t 1220 (.cut .c 0 (unpack 100
    0x03010000265800100002618bc01000026080001c01000024d8e00002508180e001000025080001f4000023e8ee1b0c01000023d800013701000020880001f400001fa8ee1f0000020982b0c0100001f98a0000002668) (.cut .t 824 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x00051a4d01000038380001170100003608f00003618190d0001f01a01d0100003588140000035a801d230e55000003868) (.cut .t 1017 (unpack 100 0x0) (.cut .t 0 (unpack 100
    0x0000001f4c01000043880001f4a7c01000043680001375000042d8fc01000042c83f0000043984b0d500e00001e01f0100004388110000043981d0d00001000042b8bd01000042a8180000042e80001f400003fa8ed340e5a0c) (.cut .b 0 (unpack 100 0x03010000473800100004708bd01000046f82200000474801d01e) (.cut .d 0 (unpack 100
    0x0531a531a4c01000047380001170100004708fa120c0010000470801ced01000046e800029701000046580001f400004628ed010000461829000004668350c7d00000475801d) (.cut .c 0 (unpack 100 0x000001375a8c01000047d8000117500004718fc010000470830000004808) (unpack 100
    0x00177001175a00177001175acc0100004c2800100004c08bc01a00001c4f01e002f75a0002f75a8c0100004be80001f01e01aaadc34000004c08400d0100004bb800001d4f001d01f7e000d75a0100004b1805100004af8bd2e000004b383a0c0100004ae8))))))))) (unpack 100 0x0)))))) (unpack 100 0x0)))) (unpack 100 0x0)))))), ?_⟩
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_17_31 : Covered 5 17 ⟨⟨6,8⟩,⟨4,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨69,75⟩,⟨55,0⟩⟩ := by
  refine ⟨(.cut .t 1072 (.cut .b 0 (.cut .t 122 (.cut .a 0 (unpack 100 0x0110000042801219400000468e9) (.cut .s 0 (.cut .t 88 (unpack 100 0x0) (.cut .s 0 (unpack 100 0x2) (.cut .s 0 (unpack 100
    0x0001f01d01e01a01000007580051a051a4ea000006d8140d01000006b83900000077800000d75a0000d75a8d0000d75a01dbe010000063800001f4e01000005c8110000005d81d0d4a000000658560b) (unpack 100 0x0001d01f01a01d01e31a010000070801d01000006882a0000007380001d01e01000006080501a4000005a8ed210000006182d0b)))) (.cut .t 113 (.cut .t
    83 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (unpack 100 0x3010000070800011701a00117001f4abe15000000688210d010000066800013701000005f80001e0100000588ea110d240a290b) (unpack 100
    0x0300001f4d7eaa01000006c800000d75a0000d75a8e120000006581e0d0100000638430000006e80001d01e01000005d8030100000568b00000578150d2a0000005e8360b)) (.cut .a 0 (unpack 100 0x00351a0100000598e000005b80001d4f01d01e01000005b817090501a4000005580001170100000558f0000056819092b0d620000005c8) (unpack 100
    0x0000d7001f01e01d00001f4e7daa0100000688200000006a80000d701a8d000d701a000d7001f4abd150e01000006982e0900001f4e7000006180301a400000628e9210d0100000608910000006b8)))) (unpack 100 0x0)))) (unpack 100 0x0)) (.cut .t 93 (unpack 100 0x0) (.cut .a 0 (.cut .s 0 (.cut .t 142 (.cut .s 0 (unpack 100 0x2) (.cut .s 0
    (.cut .t 137 (.cut .b 0 (unpack 100 0x0001d31a031a4e010000070800100000688bd24000000728) (unpack 100
    0x531a531a4d531a01d7e000001c4f7daeda50301a4d30001d4f7a01dde16000000888220c010000086803010000083830011701a00117001f4abd15000000838210e300000008483c0c010000081800001a4e001a01e7c01000007980001f01e700000778110c2f0000007b83b0d0100000768)) (unpack 100 0x0)) (unpack 100
    0x000011701a8d01a001170001c4f01a001a4d10000000828200e00117001a001a4da000008280001d4a7e210c01a051000007e8bc01000007d800001e4c01000007580001f01a01eaadc200000007682c0d01000007180301000006d8000100000648baed1b0000006e8270cd6000000838))) (unpack 100 0x0)) (.cut .t 129 (.cut .s 0 (.cut .s 0 (.cut .b 0 (unpack 100
    0x00051a4d001f51a051a4dde01000006b80000d70100000638fa120d360000006d8) (unpack 100 0x001d000d75a0000d75a8e0000d75a0000d75a8e120c000001f4d7eacda01a00301a4d301a01d7e100000007d81c0c01000007b8000001c4f001375aee001f001375a0001375a8e150c010000073803100000718bc410000007584d0d0100000708)) (.cut .b 0 (unpack 100
    0x00001e01f7d01e01000006880001f01e0100000608110000006181d0d38000000698) (unpack 100 0x0301a30001c4f7aad30001c01d01cafda01d130e3001f4a01d01edc00001a4d7e0001a4d001a001a4dae130c210a01a00501a4d501a5001f4a7dde16000000788220c01000007680301a01a031000006e8bc14000000718200d01000006d8bc0000007d8))) (.cut .b 0 (unpack
    100 0x0000001f4e7d0100000658140000006680001f4d001d01f01dae01000006681d09001000005e800001f4e01aa000005f81409230d68000000678) (.cut .t 121 (.cut .t 104 (unpack 100 0x0) (.cut .c 0 (unpack 100 0x0301a30001f4e7aac01000006c80001f01e01aa000006a8140c320000006e80301000006d80000d701000006a8fa120c210000006e82d09)
    (unpack 100 0x00501a4e501a5001c01f7aae100d501a01e01dac01000007680001f001375a01e01d01a140a190c0100000728580000007880001c01f7d0001c4d01c01f01d100e01c51a01000007780001a001a4d001a0001f4a7dde190a1e0c01000007485a09))) (unpack 100 0x0)))) (unpack 100 0x0))) (.cut .s 0 (.cut .t 185 (unpack 100 0x0) (.cut .s 0
    (unpack 100 0x2) (.cut .t 866 (.cut .s 0 (.cut .t 200 (unpack 100 0x0) (.cut .a 0 (.cut .t 373 (.cut .b 0 (unpack 100 0x0001d01f0100000f180001d70100000ee8fa120d0001d70100000ee8fa03100000ed8bd1f0e0100000ec80001f01a01ea00000ca8140d6c000000f28) (.cut .t 260 (unpack 100 0x0) (.cut .c 0 (unpack 100
    0x0001d701000011d8030100001188baee030100001188ba01e110c01000011580005100001058bee00001088180c5a0000011e8) (.cut .t 325 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x00001000014b8bd0001170100001498fa0001f400001468ed220e34000001508) (.cut .t 351 (unpack 100 0x0) (.cut .t 0 (unpack 100
    0x00000137001175a00137001175acc010000165824000001678300d350e000100001668bd0001170100001658f0000166800100001608bd260e380c) (unpack 100
    0x0001f4c001f01c7d51a31a031a4c01000017280000025701000016c8f000016d8190c1e0000016e82a0d00001d4c01f01c01d002575a01a0001f01d001d75aea110c2f0000016e801d3e0e00025701000016c8f000016d801d01e1f0c)))))))) (unpack 100 0x0)) (.cut .t 288 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x0000100001798bd001a0000d7500001728fd150e01000017180001e01f010000125801e14000001268200d55000001808) (.cut .t 432 (unpack 100 0x0) (.cut .c 0 (unpack 100
    0x0001770100001fc80001e01f700001fa8110c0100001f98050100001ee80002b75a8c0100001ec81f000001ef82b0e001a0000d7500001e18fe150c0100001e080001f0100001bb800100001b18be1b000001bc8270cab000001fd8) (.cut .t 646 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x000017731a8d0100002b380501000029e8b000029f8150d00017701000029b80002975a8d0100002998230000029c803100002878bd3c0e6e000002b58) (.cut .t 760 (unpack 100 0x0) (.cut .t 0 (unpack 100
    0x000001d701000031b8051a4c010000319805100003158bc0100003148360000031c8420d470e000100003198bd0001f01000031580001f4a7d01000031382100000316801d300e420c) (.cut .b 0 (unpack 100 0x00013701000033880001f4a7d01000033682200000339801d01e) (.cut .d 0 (unpack 100
    0x0001d701000033a800013751a8abc00013751a8a05100003388bc180d010000337800001a4d0100003308110000033381d0c630000033b801d) (unpack 100
    0x0001c4d001c01d7e01f01c0100003618001a4c03002975a8a01ced01000035e800000d75a0000d75a8d120000035981e0c010000357800001f4c01a01c01000033e805100003388bc01000033782e0000034083a0d))))))))))))) (.cut .t 678 (.cut .t 187 (unpack 100 0x0) (.cut .t 0 (.cut .a 0 (unpack 100
    0x000001f4c01000010580001c0100001018ea110e0001f0100001018ea01e140c0100000fe80001e400000f38ec0100000f08620000010686e0d0000100000de8bd00100000de80001f400000dc8ed1b0e0100000db837000000e0800031a4e700000be8110d580c) (unpack 100 0x0000013701000010b801e01000010881c0000010c8280d2d0c)) (.cut .a 0 (.cut .b 0 (unpack
    100 0x0) (.cut .c 0 (unpack 100 0x0) (.cut .t 333 (.cut .b 0 (unpack 100 0x0301000012f8001a4d00001d4f01000012a8110a01d190e2e000001308) (.cut .t 316 (unpack 100 0x0) (.cut .t 0 (unpack 100 0x0003001175a3001175a8c01000014081c000001428280d2d0e000100001418bd0001170100001408f000014180001d75000013d8fd2a0e3c0c)
    (unpack 100 0x00001c4f7d001d75a0001d75a8c01000014b800001c4f01a01c01a100a150d00001c4f001c01f7d01a001a4c001775a2000000147801d2f0e0010000146801d01e110c)))) (unpack 100 0x0)))) (.cut .b 0 (unpack 100 0x00030100001508b00001518150d001a01d7e01000014b82d00000156801d) (.cut .c 0 (unpack 100
    0x0001f70100001b5801c0100001b3800001c01c7f01c0100001ab801c0100001a9824000001ac8300e030100001aa8ba01e110c0100001a1800010000184801ee00001858180c01000017d895000001b68) (.cut .t 536 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x000001d4e7f01d010000236800100002288bd0001f01d0100002268110a01d190e41000002378) (.cut .t
    613 (unpack 100 0x0) (.cut .t 0 (unpack 100 0x000001a001a4c010000279801c0100002768210000027b82d0d320e00001e01f0100002788110000027981d0d0001770100002768f0000277801d1c0e420c) (.cut .b 0 (unpack 100 0x0001f701a01d01000028b8150000028d801d01e) (.cut .d 0 (unpack 100
    0x00001c01c01d01cdf51a051a4c051a01c7d01000028d80001f01a0001f4a7d01000028881a0000028a8260c560000028f801d) (unpack 100 0x000100002a58bc00002b75a800002a580002b75a8c1c0d0100002a380301a301a4da00002a18140c01000029f80001e01c01f01c0100002908001000028c8bc01000028b82e0000029183a0d)))))))))))) (unpack 100 0x0)))
    (unpack 100 0x0)))) (.cut .t 633 (.cut .t 165 (unpack 100 0x0) (.cut .s 0 (.cut .t 173 (unpack 100 0x0) (.cut .t 0 (.cut .s 0 (.cut .a 0 (.cut .b 0 (unpack 100 0x000001370100000d88f00000d98190d0001370100000d88f00000d9801d1c0e0100000d680001f001175a01e0100000b8818000000ba8240d70000000db8) (unpack 100
    0x0030100000fe80001f001775a0001775a8c01a18000000fc8240e001a01e7c0100000f8846000000ff80001370100000ed80001f400000eb8ee1f000000ee82b0c810d0100000ea8)) (unpack 100 0x000000100001018bee00001058180d0100001008270c)) (.cut .a 0 (.cut .b 0 (unpack 100
    0x000100000cd80000d70100000cb8f00000cc8190d0000d70100000cb8f00000cc801d1c0e0100000c9800001a4e700000b08110d67000000ce8) (unpack 100
    0x0001000010e800011701000010a8fa120d00011701000010a8fa0001f400001088ed220e470c0100001078030100000ec80001c01f01c01a01a10000000ea81c0e001a05100000e78be110c0100000e68030100000dd801ee00000de8180c66000000ed8720d0100000db8)) (unpack 100 0x000001e400000f18ed0100000ee81b0c))) (.cut .s 0 (.cut .a 0 (.cut .b 0
    (unpack 100 0x0) (.cut .t 321 (.cut .c 0 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x00000100001218baed0010000121801dee01000011e82b000001268) (unpack 100
    0x00117010000140800001d7001f01000013b8e000013c81c0c210a260d0001d701a01a001a4c110a01d190e00001f4d01000013b8110000013c801d01e230c005031a01c0100001368110000013881d0d220e0030100001368b00001378150d030100001368b0000137800100001328bd220e400c6b0a0100001318))) (unpack 100 0x0))) (.cut .b 0 (unpack 100
    0x05001175a0100001498000100001458b00001468150d0001f01d01000014581100000146801d200e010000140801d5c0000014b8) (.cut .t 366 (unpack 100 0x0) (.cut .c 0 (unpack 100 0x050001f4c7a01a01c0100001a080001d70100001988fa120e0010000198801eec0100001908000177010000175801e120000017681e0c6c000001a38) (.cut .t 509 (unpack
    100 0x0) (.cut .b 0 (unpack 100 0x0031a031a4d01000021680002570100002098fa120d0001370100002088f0000209801d1c0e4a000002188) (.cut .t 576 (unpack 100 0x0) (.cut .t 0 (unpack 100 0x000001f01a01c010000253801c0100002508210000025582d0d320e00001770100002518f00002528190d0001000024f8b0000250801d180e3a0c) (.cut .b 0
    (unpack 100 0x000001d75a8d01000026181500000263801d01e) (.cut .d 0 (unpack 100 0x03010000265830100002658bc3501a4000026580001f4a7c170d01000026380001d0100002608e00002618180c5900000266801d) (unpack 100
    0x001a001a4c001a001a4cad010000277800301a4d700002758110c0100002738000001c4e01caf01c010000266800001e4f700002638110c010000262839000002678450d))))))))))) (.cut .a 0 (.cut .b 0 (unpack 100 0x0) (.cut .t 294 (.cut .c 0 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x0) (.cut .t 280 (unpack 100 0x0) (.cut .t 0 (unpack
    100 0x0000001f4c01000011c8110000011d81d0d220e00001000011c8b000011d8150d0001d01f51a01000011b8140000011d801d230e410c) (unpack 100 0x00001d4e7c01c01d01f01000012580301a400001258ec010000123800001e01c01caf001775a0001775a8c1e0000012182a0d0001c01d01f001775a0001775a8c1b00000121801d2a0e00017750000120801d01e150c)))))
    (unpack 100 0x0))) (.cut .b 0 (unpack 100 0x0001000012c8001a4d001a03100001258bd110e010000124801d330000012d8) (.cut .t 532 (.cut .c 0 (unpack 100
    0x0501000017380000d75a8c01000017180001c01000016b8e000016d8180e0001f01000016b8ea000117500001668fe220c01000016580000d701000014f80001175000014a8fe200000015082c0c0100001498a5000001748) (.cut .t 440 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x030100001cc800100001c38bd00001375a0001375a8d0100001c181c000001c3800100001b98bd350e51000001cd8) (.cut .t 491 (unpack 100 0x0) (.cut .t 0 (unpack 100 0x00030100001f880001f4a7c0100001f681e000001f982a0d2f0e00001f70100001f78f00001f88190d0001f701a01d0100001f6815000001f8801d240e460c) (unpack 100
    0x00001d01e7caf01a001a4c001a0001f4a7cdd01a01c010000210800001c4e01c01f01c01000020680000d7500002048fc01a2e0000020783a0d0001d7010000205800001f4d0100002028110000020381d0c3000000206801d3f0e03000d75a01d01000020381500000205801d01e270c)))))) (unpack 100 0x0))))))) (.cut .t 482 (.cut .t 0 (.cut .a 0 (.cut .b 0
    (unpack 100 0x00001170100000c18001a4e001a01e7d0100000be828000000c280050100000c38b00000c48150d050100000c38b00000c48000117500000c28fd260e0100000c184e09860a0000100000a78031a4e11000000a88031a031a4e0100000a88140935000000aa8410d) (.cut .c 0 (.cut .t 226 (.cut .s 0 (unpack 100
    0x001770100000e180001d70100000df8f00000e08190e0001d70100000df8f00000e0801e1c0c0100000dd80001170100000d4803100000d28be1c000000d58280c0100000d18) (unpack 100 0x030100000dd800001f4c0100000da8110a160e0001f0100000da8ea01e140c0100000d880001e400000d08ec0100000ce861000000de8)) (unpack 100 0x0)) (unpack 100
    0x000000d70100000f58fe120d170c0190100000f18))) (unpack 100 0x000003001d75a8e0100000df815000000e1800001f4a7e0100000e48140939000000e68450d4a0c)) (.cut .a 0 (.cut .b 0 (unpack 100 0x0) (.cut .c 0 (unpack 100 0x0) (.cut .t 278 (.cut .s 0 (.cut .b 0 (unpack 100
    0x00000100000fd8b00000fe8150d000100000fd8b00000fe8000177500000fb8fd260e0100000fa84e000001008) (unpack 100
    0x301a30001d4f7aac010000114800000d701a8cb00001118150d0000d701a000d701a8c1200000111801d210e0000d701a80000111801d01e180c0000001f4c01000010d8110000010e81d0d220e00001000010d8b000010e8150d00001d4f01000010d8110000010e8031000010a8bd2a0e480c730a0100001098)) (.cut .b 0 (unpack 100
    0x00017701a0100000f980301a4a7e0301a4a01ead27000000fb8) (unpack 100 0x00001f4c01000010d800011731a0011731a8c01000010981c0000010b8280e00011731a0011731a8c01000010981c0000010b80001f001775a01ce00001088180e440d01000010680301000010980001770100001068f00001078190e001a01e7d310000010a83d0c0100001038da0000010e8)))
    (unpack 100 0x0)))) (.cut .b 0 (unpack 100 0x0000001e4d7f01000011480000d70100001108fa120e0000d70100001108fa001000010e8be1f0d01000010d857000001158501000011b8001a4d001a00100001158bd110e01000011483009970000011c801d) (.cut .c 0 (.cut .t 347 (.cut .s 0 (unpack 100
    0x001f01c01a01a001a4c0100001588000001f4a7c010000153814000001558200e0001f0100001538ea01e140c01000014e80301000013a801ee000013b8180c0100001368) (unpack 100
    0x0000d701a01c01000014e800011701a00117001f4abc01000014881f0a240e0001f0100001488e00001498000177500001458fe290c010000144800051000012e8bee00001318180c01000012d89a000001508)) (unpack 100 0x0)) (.cut .t 384 (unpack 100 0x0) (.cut .s 0 (.cut .b 0 (unpack 100
    0x030100001a680001f01000019e8e000019f8180d0001f01d01000019e8110000019f805100001978bd2a0e01000019685f000001a78) (.cut .t 448 (unpack 100 0x0) (.cut .t 0 (unpack 100 0x00030100001cc80001f4a7c0100001ca81e000001cd82a0d2f0e0000100001ca8b00001cb8150d0001a001a4d0100001c9814000001cb803100001c18bd2d0e4b0c) (unpack
    100 0x001f01c000d75a0000d75a8d01a0001f31a031a4dda100c0100001de803001d75a3001d75a8c002975a01c0100001d5826000001d88320d03001d75a3001d75a8c01d01a00001f4d700001d58110c01a30000001d8801d3f0e000100001d48b00001d5801d01e1b0c)))) (.cut .b 0 (unpack 100
    0x0501000019680001d01000018e8ea110e0001000018e8ba00100001888be1b0d010000187849000001978) (.cut .t 461 (.cut .t 430 (unpack 100 0x0) (.cut .t 0 (unpack 100
    0x0000000d75a0000d75a8c0100001b781c000001b98280e2d0d00000d7001175a000d7001175acd0100001b6824000001b88300e0000d70100001b78f00001b880001f400001af8ee290d620c) (unpack 100
    0x0351a4c351a351a4cad01a0001f01a0001f4a7d100a150c0100001c98000001375a8c001f001375a0001375a8c150d31a031a4c01a30000001c383c0e00001f4c0100001c2801c01a17000001c3801e260d030100001c08b00001c1801e01d1b0c))) (unpack 100 0x0))))))))) (unpack 100 0x0)))) (unpack 100 0x0)))))) (unpack 100 0x0)), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_17_32 : Covered 5 17 ⟨⟨6,8⟩,⟨4,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨63,75⟩,⟨55,0⟩⟩ :=
  bisect .s 68 node_17_30 node_17_31

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_17_33 : Covered 5 17 ⟨⟨6,8⟩,⟨4,0⟩,⟨2,2⟩,⟨2,0⟩,⟨2,0⟩,⟨63,75⟩,⟨55,0⟩⟩ := by
  refine ⟨(.cut .s 0 (.cut .t 73 (.cut .b 0 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x000d600001f01e0001f4e7a100c0100000468001a4c0000d71100000408fa011000003c8bc1f0b11000003b8520000004885e0900001f4c7e01a001a4c010000047800001f4e0100000418110000004281d0c0001c01f01e000d75a01c01000004081e000000428011000003d8bc370b11000003b88309) (unpack 100
    0x031100000448011a4c4191100000418011000003e8bc011000003e801100000398bc180b4700000045800001f4c001f01c7e01000004580301a400000458ec0100000438011000003f8bc11000003e8011000003f8bb580000004686409)))) (unpack 100 0x0)) (unpack 100 0x01100000438)), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_17_34 : Covered 5 17 ⟨⟨6,8⟩,⟨4,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨63,75⟩,⟨55,0⟩⟩ :=
  bisect .c 2 node_17_33 branch_17_32

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_17_35 : Covered 5 17 ⟨⟨6,8⟩,⟨4,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨63,75⟩,⟨27,54⟩⟩ := by
  refine ⟨(unpack 100 0x1), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_17_36 : Covered 5 17 ⟨⟨6,8⟩,⟨4,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨63,75⟩,⟨27,0⟩⟩ :=
  bisect .t 54 node_17_35 branch_17_34

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_17_37 : Covered 5 17 ⟨⟨5,5⟩,⟨4,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨63,75⟩,⟨27,0⟩⟩ := by
  refine ⟨(unpack 100 0x01100000328), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_17_38 : Covered 5 17 ⟨⟨5,8⟩,⟨4,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨63,75⟩,⟨27,0⟩⟩ :=
  bisect .a 5 node_17_37 branch_17_36

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_17_39 : Covered 5 17 ⟨⟨5,8⟩,⟨4,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨76,94⟩,⟨27,0⟩⟩ := by
  refine ⟨(.cut .a 0 (unpack 100 0x011000002d8) (.cut .t 424 (.cut .t 30 (unpack 100 0x1) (.cut .c 0 (unpack 100 0x011000003e8) (.cut .t 51 (unpack 100 0x1) (.cut .s 0 (.cut .b 0 (.cut .t 104 (.cut .a 0 (unpack 100 0x011000003d8011000003f8b9) (.cut .s 0 (unpack 100
    0x000d6000001f4e7d01000006480001f01e7000005e8110d01000005d8330000006583f09000d60001f01e01d31a0100000568000100000508b00000518150d300000005883c09450b00116219001162198d01000005e8000116219001162198d120a170b370901000004e8) (.cut .t 97 (.cut .t 74 (unpack 100 0x1) (.cut .s 0 (unpack 100
    0x0001370001f4e7a00137001f01e7aed01000005e801d01000005883500000060821900001f4e001f01e7d01a1100000518011a4d23000000538219320b) (unpack 100
    0x00001e01d01000005b8110000005c8000117500000568fd001f01e01d01a01000005c8000117500000568fd280901000005580001e4d01000005d803100000578bd01000005682809900000005e801100000518bb))) (unpack 100 0x0)))) (unpack 100 0x0)) (.cut .t 81 (unpack 100 0x0) (.cut .a 0 (.cut .s 0 (.cut .t 118 (.cut .s 0 (unpack 100
    0x00116219001162198d0100000668000116219001162198d120000006581e0c01000005b8) (unpack 100 0x0000d630100000708031000006e8bc01000006d8000011701a8e0011701a0011701a8e120c01a01c27000000688330d01000006586309000d600001e4d0100000608050100000598b000005a8150d2a00000061836093f0caf000000718)) (unpack 100 0x0)) (.cut .t
    110 (.cut .s 0 (.cut .b 0 (unpack 100 0x0001f01e01d0001e4d7a01000005b80001170100000558f00000568190d3a0a219) (unpack 100
    0x0000d701a000d70001c01d01cafda140e000d7001f4a01eed000d7001f4a01e01d110c000001f4e7dacda01a00011701a001170001d4f7aee00117001f4a01eed280a2d0c01000006680301a01a0001370001f4e7aea110c1c000000628280d01000005e8c80000006b8219)) (.cut .b 0 (unpack 100
    0x05001f01e01d01000005881400000059801100000538bd5010000059800001f4e1100000538110000005481d0d2c095d0000005a80351a0100000598050100000548b00000558150d270000005b83309) (.cut .s 0 (unpack 100
    0x000001d4f01e01ddc01d01c01f01e01d01c001175a01a00001f4e001f01e7d100000006681c0c010000065800013701000005f8001a4c15000000608210d01000005d885000000698) (.cut .t 104 (.cut .t 0 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x0011701a0011700001c4f7eaa110d001170001f4e7a00117001f01e7aed1e0c01a000001f4e7da00000658140c010000064800013701a001370001f4e7aec01000005e80001f01e01000005d8110000005e81d0c430000006084f0d) (unpack 100
    0x0000001c4f7ead0001f4e001f01e7d100c0100000658000001f4e7da00000638140c01000006284d0000006680001000005d800001f4e7aac170000005e8230d))) (unpack 100 0x0))))) (unpack 100 0x0))) (.cut .s 0 (.cut .t 147 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x0011621901000015b80001162198000013c8120d00011621980000107801d150c00011621980000101801d01c180b00000116219800000d88120d170c001162190100000e28000116219800000d58120d000116219800000bb8000116219800000a38120d280c540b740a01000009e8) (.cut .t 381 (.cut .t 0 (.cut .a 0 (.cut .b 0 (unpack 100
    0x000d6050100000b1850017701a800000b18120e001a0001f4a7edd0100000af80001f51a051a4e01000009a8170000009c8230d61000000b286d09) (unpack 100 0x000d600001f01c0100000c880001c01f31a031a4c01a13000000c881f0e0301a4a01eac0100000c584a000000c98000017701a8eb00000be8150c6f0d0100000bc87e09)) (unpack 100
    0x0000d6000031a4e700000cd8110d0100000ca82009290c)) (.cut .a 0 (.cut .b 0 (unpack 100 0x0) (.cut .s 0 (.cut .t 240 (.cut .c 0 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x00001a4e001a0001f400000dd8ee140d0100000dc829000000e08) (unpack 100
    0x001170100000ef80001370100000ed8f00000ee8190e0001370100000ed8f00000ee800001f4c700000eb8110e2e0d0100000ea80001370100000ed800001d4f0100000ea8110a160e0001f0100000ea8ea01e140d41000000ee84d0c0100000e88))) (unpack 100 0x0)) (unpack 100 0x000d6))) (.cut .b 0 (unpack 100
    0x000d60000d70100000f58050100000f28baee050100000f28ba01e110d0100000f0801d41000000f684d09) (.cut .s 0 (.cut .t 264 (unpack 100 0x0) (.cut .c 0 (unpack 100
    0x0001a0001f4a7c0100001218000177000d75a01c01000011e819000001208250e001a0001f4000011b8ee140c01000011a80001f01000010c800100001098be1b0000010d8270c8d000001238) (.cut .t 333 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x00001f4d01000015680001f70100001518fa120e0010000151801eed37000001578) (unpack 100
    0x00001f4c7d01000017c8001a4c01000017a80001770100001758f00001768190e000017701a8c0100001748150000017680001c400001708ee310d01000016e80001000017480301000016e8b000016f8150e001a01e7d2d000001758390c0100001688))))) (unpack 100 0x000d6))))) (unpack 100 0x0)))) (.cut .t 337 (.cut .t 133 (unpack 100 0x0) (.cut .s 0
    (.cut .t 141 (unpack 100 0x0) (.cut .t 0 (.cut .a 0 (.cut .b 0 (unpack 100 0x0001e0100000a08000001f4a7ea00000a08140d01000009e80000d75000008e8fd41000000a18219) (unpack 100
    0x030100000c68001a4e001a01e7d1a0c0100000c380001f01c0100000b3800001f4c01c01c01f01c51a001775a1d000000b38290e000177500000b1801e120c0100000b080001a01e700000ab8110c73000000b487f0d0100000a98219)) (unpack 100 0x0000001f4e700000b68110d0100000b58219230c)) (.cut .a 0 (unpack 100
    0x0000d731a000d731a8c01a05100000d08be05100000d0801eed05100000d0801e01d110c00001370100000ce8fe120d0001370100000ce8fe001370100000ce8001a4e150d2b0c460a0100000cc801c01da1000000d3821901c) (.cut .b 0 (unpack 100
    0x005001170100000d48f00000d58190e5001170100000d48f00000d580000d7500000d38fe2a0d0100000d2801d59000000d68219) (.cut .s 0 (unpack 100 0x2) (.cut .t 311 (.cut .c 0 (unpack 100
    0x030100000f780000d70100000f58f00000f68190e00100000f5800100000f28be180c0100000f180000d70100000e78001a4e15000000e88210c0100000e587d000000f88) (.cut .t 278 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x0001d701000011d800001d4f0100001198110a160e0010000119801eed390000011e8) (unpack 100
    0x301000013680001a00001d4f7aac01000013181a000001338260e0001c01f01a01c0100001318170000013380001175000012f8fe340d01000012e800001000012e8be0501000012d8b000012e801e180d2a000001318360c0100001298)))) (unpack 100 0x0))))))) (.cut .t 296 (.cut .t 0 (.cut .a 0 (.cut .b 0 (.cut .s 0 (unpack 100
    0x0001f01000009d800013701a8000009d8120e001a01e7d01000009b800001f4e01000008a8110000008b81d0d580000009e8) (unpack 100 0x0001a0001f4a7e01d01000009680001f01e01aa00000878140d32000000988005301a4000009a8ee5301a4000009a8001a4e140d0100000988050100000888b00000898150d4c0a5109)) (.cut .s 0 (unpack 100
    0x00001c01f01c01a00001f4c7aae01a00501a4e7aac0100000ab832000000af803100000a68bc4b0d0100000a58) (unpack 100
    0x000000d701a800000b78120e001a0001f4a7edd260c0100000b5800001175a0001175a8e31a031a4c0100000a5800001a4e700000a08110c3a000000a88460d01000009e800501a01a0001a4a7e0001f01a7a01edc0100000a98290a0001f01a01ea00000a58140c460d0100000a385509))) (unpack 100
    0x000031a031a4ea00000aa8140d0100000a8800001f01e700000af8110d0100000ae820090000177500000b18fd0100000b081c09670c)) (.cut .a 0 (.cut .b 0 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x0000d70100000cb80001f01c7aae01a0001a001a4eaadd3100000c78000100000c880031a400000c88ee0001f31a700000c8801e140d330a380c0100000c68003001f001775ab00000bf8150e0001775a0001775a8e120d0100000bd83a000000c08460cc7000000cc801d) (.cut .s 0 (unpack 100
    0x000301a400000c78ee001a0001c01f01caade130d01a0000100000c58be000100000c48b00000c5800100000c38be220d34000000c68400c0100000c280001770100000bd800177001f0100000bc8e00000bd81c0e03001375a8a000137500000bb8fe1c0d0100000ba859000000be8650ce2000000c8801d) (unpack 100
    0x00001c4d01f001175a0001175a8c01a00001d4f01caade01d01c00301a001775abeed030001d4f001775ae00000bf8180e0001775a0001775a8e120d330c480a01a01c85000000c3801d)))) (.cut .b 0 (.cut .s 0 (unpack 100 0x050100000cf8001a4e01a0001f0100000cd80000d75a8e18000000ce8240d0100000cb846000000d0801d) (unpack 100
    0x00000100000c48b00000c58150e0501a4a0001f400000c38ee170d0100000c283f000000c6801d0001d01f000d75a0100000cb80301a01a700000cb8110e0001f01a7a01edd0100000c8846000000cd801d5509)) (.cut .s 0 (.cut .c 0 (unpack 100
    0x0001d70100000ee8030100000ec8b00000ed8150e0001f0100000eb8ea01e140c0100000e980001d70100000df8031a4e15000000e08210c0100000dd879000000ef8) (.cut .t 266 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x0000d70100001108001000010e8be0001000010d8b000010e80001175000010b8fe260d46000001118) (unpack 100
    0x5010000127800001d4c01c01d01f01000012580301a400001258ec01a2d000001268390e0301a01c0100001238110000012580001f01c700001218110e320d01000012080001d01f0100001238001a4e00017701000011f8fa001000011d8be1f0d3a000001248460c01000011c8)))) (.cut .s 0 (.cut .c 0 (unpack 100
    0x0001c01f01a0001f4a7c01a01e01a0000d70100000e780001f4a7e180a1d0c0100000e580001f0100000db801e11000000dc81d0c0100000d9872000000eb8) (.cut .t 289 (.cut .t 261 (unpack 100 0x0) (unpack 100
    0x0001d01f7c01000012080001d701000011d8f000011e8190e0001d701000011d8f000011e800001c4f01a01cd000011b8170e340d0100001198000001d01f0100001198110000011a81d0e030100001188ba01e110d370000011d8430c010000116800001a4e001a0001f400001068ee140d1f0000010b82b0c)) (unpack 100 0x0))) (.cut .c 0 (unpack 100
    0x00017731a01e0100000e080001d70100000df8031a4e15000000e08210c0100000dd80001170100000d480000d75a8e19000000d58250c0100000d2877000000e28) (.cut .t 278 (.cut .t 251 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x0001d01f0100001008001a4e001a01e7d20000001018) (unpack 100
    0x301a301a4c010000114800001c4d0001c4d01c01c01d100f01a000d75a0000d75a8c2f0a340e0001c01f000d75a0000d75a8c1800000112801e270d0000d750000111801e01d150c000001c01000010e8e000010f8180e1d0d0001000010e8be001000010e80001175000010b8fe1c0d2e0c540a01000010a8))) (unpack 100 0x0)))))))) (unpack 100 0x0)))) (unpack 100
    0x0)))))) (.cut .b 0 (unpack 100 0x00110000056801100000588219011000004e8219eb00116419110000053801100000508bb1f0911000004684b0901100000388011000003a8b9180b760000005b8) (.cut .t 272 (.cut .t 74 (unpack 100 0x1) (.cut .a 0 (.cut .s 0 (.cut .t 102 (.cut .s 0 (unpack 100
    0x001164190100000598000116419800000588120c) (unpack 100 0x0300013700001c4f7eaa00137001f01e7aed00137001f01e7a01d110c01a000001f4e7da000005d8140c01000005c85b00000060801100000588bd0001c01f7e01d01c010000060801c01000005e80501a11a011a4cd000005a8170d42091100000568c4000000618219d3000000628011a4c)) (unpack 100 0x0))
    (unpack 100 0x0010001f4e001c01f01ead11a011a4c11a011000005a8bc110000059801100000568bd43091100000518520000005d801100000518bc241924194d1100000548011a4c1a09890000005e8)) (.cut .s 0 (.cut .t 121 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x00116419001164198c0011641901cbb0001164198c00116419001164198c120b210a0100000818) (.cut .t 248 (.cut .t 0 (.cut .a 0 (.cut .b 0 (unpack 100 0x0531a531a4d010000087800001f01a7ea000007b8140d2c0000008980000177001175ace00177001175a01efd01000008b8001000007e8bd370000008d84309219) (.cut .s 0 (unpack 100 0x2)
    (unpack 100 0x000100000a280000d701a800000a28120e001a01e7d2a0c0100000a0800001c01f7e010000095800000d701a8eb00000958150c01000009380031a031a4ea00000908140c4f0000009685b0d01000008e800531a531a4e01a0001e4a7c0100000988200a0000d701a01eb00000958150c3e0d01000009384d09))) (unpack 100
    0x0000001a4e700000988110d01000009680000013701a8eb000009d8150d01000009b824092194b0c)) (.cut .a 0 (.cut .b 0 (unpack 100 0x0) (.cut .s 0 (unpack 100 0x2) (.cut .s 0 (unpack 100
    0x0001770100000b0800177001a400000b08120e001770001f4c01aa00000b0801e1b0d0100000ae800177001f01a01e01a0001e4a7d16000000b08260c0100000ad800001f001175abe0001175a01ebd0100000a6825000000a88310c01dba000000b18) (unpack 100
    0x00001f4c0100000aa8000001c4f01c01c01c01c130d01f01c31a21000000aa82d0e031a01e7d031a01e01dac0000001175a8ebdec110a0100000a6801c01d7c000000ab8)))) (.cut .b 0 (unpack 100
    0x000100000ad80501a400000ad8ee0501a400000ad801e110d0100000ab801d3d000000ae800001d4f01a00001d4f7aae01a05001775a5001775a8e120a170d0100000b0801d41000000b484d09219) (.cut .s 0 (unpack 100 0x2) (.cut .s 0 (.cut .t 243 (.cut .c 0 (unpack 100
    0x030100000ca8001a4e0100000c8800001f4e700000c88110c0100000c780001e400000c08ec0100000be854000000cb8) (unpack 100
    0x50100000f280001c0100000f08e00000f18180e001a01e7d0100000ee80000100000ee8be0001370100000ed8f00000ee801e1c0d2e000000f083a0c0100000eb80000100000e18be030100000e08b00000e1800100000df8be220d34000000e38400c0100000de8)) (unpack 100 0x0)) (.cut .t 232 (.cut .c 0 (unpack 100
    0x00001f4c0100000c28001a4e3100000c080001f31a031a4eda100c0100000bf800001f4e700000b88110c0100000b785e000000c38) (.cut .t 213 (unpack 100 0x0) (unpack 100
    0x000d751a000d751a8c0100000e68000100000e58b00000e68150e00001c01c7f01c0100000e5817000000e680001f01c700000e48110e380d0100000e3800000100000e28b00000e38150e00017731a8a01eed2a000000e58360c0100000e0800013701a0013701a8e01a0051a051a4eaadd24000000d98300c))) (unpack 100 0x0))))))) (unpack 100 0x0)))) (.cut .t 225
    (.cut .t 114 (unpack 100 0x0) (.cut .s 0 (unpack 100 0x24190100000cb802419400000be8ed02419400000a9801d110c02419400000a7801d01c140b00024190100000918e00000958180d1d0c00241901000008a8e00000938180d024194a02419400000798ed170c380b5e0a0100000768) (.cut .t 216 (.cut .t 0 (.cut .a 0 (.cut .b 0 (unpack 100
    0x000000d701a8e000d701a01ebd01000007e8220000008080001e4d01f01e01a0001e4a7d0100000808230900013701a8000007480001e0100000758e0000076818092e0d870a000011701a8e0011701a01ebd010000081800100000768bd2f0000008383b09) (.cut .s 0 (unpack 100 0x003000d75a3000d75a8c01000008d81c0a05100000898bc2e0d0100000888) (unpack 100
    0x00001f01e7dac0100000958019000001c01c01caf01a100e001a01e7c010000089800001f4e700000868110c3d0000008b80000d701000008d8000d7000177001175acef000008d81d0c01000008b8030100000878b00000888150c530000008e85f09ac0d0100000858))) (unpack 100
    0x000000177001175acef000008d80001f31a031a4e01000008e8170a1c09390d01000008b8001d0100000908e9580c)) (.cut .a 0 (.cut .b 0 (unpack 100 0x0) (.cut .s 0 (unpack 100 0x0000d701a000d70001c01d7f01cda140e01d01a01000009f800001a4e001a01e7d100a150c01000009e80531a531a4e01a0001e4a7d01a190000009b8250c7c000000a2801d) (.cut
    .c 0 (unpack 100 0x0) (.cut .t 160 (.cut .s 0 (unpack 100 0x00001c01d7f01c01a100e01a00001f4c01e01ad000009f8170d0001f01e01aa000009f80001e4a7d1d0c01000009d80001e010000098800001f01a7ea00000988140d26000000998320c) (unpack 100
    0x00001c4d01f01c001375a0001375a8e01a00001f4c01eaadd00001d4f01eaa01d100c00531a01e7dacda01000009985d0000009e801c)) (unpack 100 0x0))))) (.cut .b 0 (unpack 100
    0x00001f01a01e01a001a4d01000009d81d000000a08001f000d75a01e01a0001e4a7d0100000a08240951000000a3801d0001f01a01e01a00000d75a0000d75a8e120a170d0100000a1832000000a5801d4109) (.cut .s 0 (.cut .c 0 (unpack 100 0x0001f01c000d75a01e01a0031a031a4eaadc0100000b4800001f4e700000ae8110c0100000ad84c000000b88) (unpack 100
    0x00001c4d7f01a001a4c51a051a4e01a050100000d5850011701a00117001f4abc15000000d58210e30000000d683c0d0100000d380000117001d01f0100000d3811000000d48210e0000d731a8a01eed36000000d58420c0100000d180301a01e01a0001f01a001a4eda100d1e000000cb82a0c0100000c78)) (.cut .c 0 (unpack 100
    0x00001770100000b0800177001a01e700000b08150c0100000ae801c0100000a883f000000b18001f01c0100000b580301a400000b58ee0100000b3800001f4e700000b38110c0100000b280501a01e700000ad8110c0100000ab86909b8000000b68) (.cut .t 213 (.cut .t 191 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x001170100000d480000d75a8e01a0000d731a000d731a8c01a0001c4a7e1e000000d382a0d0100000d080301a3001d01f7aae01a005001375a8ebaed23000000d282f0c0100000ce8000301a400000c78ee001a0001f4a7edd0100000c582a000000c88360c) (.cut .b 0 (unpack 100
    0x050100000c385001d01f001175ae00000c38180e0100000c180001e400000c18ed3100000c084b000000c48) (unpack 100 0x05001375a5001375a8c01a001a4e01a0001f01c0100000cd80001c01f000d75a0000d75a8c18000000cd8240e39000000ce8450d0100000cb8000000d70100000cb8f00000cc8190e0301a4a01ead2a000000cd8360c0100000c98b5000000d08))))
    (unpack 100 0x0))))))) (unpack 100 0x0)))) (unpack 100 0x0))))) (unpack 100 0x0))))))) (unpack 100 0x0))), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_17_40 : Covered 5 17 ⟨⟨5,8⟩,⟨4,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨63,94⟩,⟨27,0⟩⟩ :=
  bisect .s 75 branch_17_38 node_17_39

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_17_41 : Covered 5 17 ⟨⟨5,8⟩,⟨4,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨63,94⟩,⟨13,26⟩⟩ := by
  refine ⟨(unpack 100 0x1), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_17_42 : Covered 5 17 ⟨⟨5,8⟩,⟨4,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨63,94⟩,⟨13,0⟩⟩ :=
  bisect .t 26 node_17_41 branch_17_40

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_17_43 : Covered 5 17 ⟨⟨5,8⟩,⟨3,3⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨63,94⟩,⟨13,0⟩⟩ := by
  refine ⟨(unpack 100 0x011000001b8), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_17_44 : Covered 5 17 ⟨⟨5,8⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨63,94⟩,⟨13,0⟩⟩ :=
  bisect .b 3 node_17_43 branch_17_42

set_option maxHeartbeats 600000 in
private theorem branch_17_45 : Covered 5 17 ⟨⟨5,8⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨47,94⟩,⟨13,0⟩⟩ :=
  bisect .s 62 branch_17_29 branch_17_44

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_17_46 : Covered 5 17 ⟨⟨4,4⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨47,94⟩,⟨13,0⟩⟩ := by
  refine ⟨(unpack 100 0x0110000010801c0110000011801ce9), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_17_47 : Covered 5 17 ⟨⟨4,8⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨47,94⟩,⟨13,0⟩⟩ :=
  bisect .a 4 node_17_46 branch_17_45

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_17_48 : Covered 5 17 ⟨⟨4,8⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨47,94⟩,⟨6,12⟩⟩ := by
  refine ⟨(unpack 100 0x1), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_17_49 : Covered 5 17 ⟨⟨4,8⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨47,94⟩,⟨6,0⟩⟩ :=
  bisect .t 12 node_17_48 branch_17_47

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_17_50 : Covered 5 17 ⟨⟨4,8⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨95,0⟩,⟨6,0⟩⟩ := by
  refine ⟨(.cut .t 200 (.cut .t 6 (unpack 100 0x1) (.cut .a 0 (unpack 100 0x011000000e8) (.cut .t 10 (unpack 100 0x1) (.cut .s 0 (.cut .b 0 (unpack 100 0x01100000188) (.cut .t 18 (unpack 100 0x1) (.cut .s 0 (.cut .a 0 (unpack 100 0x01100000288) (.cut .t 28 (unpack 100 0x1) (.cut .c 0 (unpack 100 0x01100000358) (.cut .t
    45 (unpack 100 0x1) (.cut .s 0 (.cut .b 0 (unpack 100 0x01100000518) (.cut .t 67 (unpack 100 0x1) (.cut .a 0 (unpack 100 0x0110000055801100000598b9) (.cut .s 0 (.cut .t 105 (unpack 100 0x0) (.cut .s 0 (.cut .t 110 (unpack 100 0x0) (.cut .t 0 (.cut .a 0 (.cut .b 0 (unpack 100
    0x00001f4e01d01000007881400000079801d001365900301a4e301a301a4ead01000007b81d0000007d8030100000708b00000718150d4209) (unpack 100
    0x0000d7001775a000d7001775acd1a0c01000008c803010000083830011701a0011701a8e120000008381e0c01a0001f01e7000007f8110c01000007e84f0000008485b0d001365900301a301a4e3001f4a01eac010000086800011701a0011701a8e120000008381e0c01000008184c000000888580d5d09)) (unpack 100
    0x000001f01e0100000858110000008681d0d00136590050100000888b00000898150d1a09470c)) (.cut .a 0 (.cut .b 0 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x0001c01d01f01c01e010000098800001c4f01a00001c4f7aae16000000988220d00001d4f01a0001f4a7e1300000098801d220c010000096800013701a00137001e4abd01a18000000928240c9800000099801d) (unpack 100 0x0001c01f01e31a031a4d01c00013701a8d0013701a00137001e4abd150c240a010000090801c4b00000094801d0013659))) (.cut .b 0 (unpack 100
    0x0001e01000009580000d701a000d701a8e120000009581e0d01000009383a00000096801d00136590531a531a4e01a00001f4e7aad0100000988230000009b801d3209) (.cut .s 0 (.cut .c 0 (unpack 100 0x00001f4c01a00001f4c7aae01a0031a031a4eaadc0100000a880001f01a001a4ed00000a48170c0100000a2857000000ac8) (unpack 100
    0x031a001f31a7c031a01c7e01a0001a001a4eaadd0100000c480001a001a4e01a0501a5001f4a7eda100d21000000c682d0c0100000c2800031a4e01a000013701a8ebaed1a000000bd8260c0100000b98)) (.cut .s 0 (unpack 100 0x00136) (.cut .c 0 (unpack 100 0x0301a30001f4c7aae01a0001f01e7aac0100000a380001e4000009e8ec01000009d8430a) (.cut .t
    191 (unpack 100 0x00001c4d7f001d01f7c001775a0001775a8e01a00017701a00177001c4abe15000000be8210d00001d01d01faeda01d130c0030100000bb8beed030100000bb8be30100000bb8001a4e110d230c380a0100000b980030100000b48be3001f01a700000b480001f4a7e1a0d2c000000b58380c0100000b28) (unpack 100 0x0))))))))) (.cut .t 187 (.cut .t 0
    (.cut .a 0 (.cut .b 0 (unpack 100 0x000001375a001f01e001375aed010000073822000000758000d659350a0000d701a000d659f000006b8190d05001e01d01000007681100000077821920000000788030001f4e01000006c8110000006d8219200000006e82c0d5c09) (unpack 100
    0x00001f4e01a001a4d100c000d659010000085800501000007d8b000007e800100000798bc000d6590100000788330000007f83f0d00001c01f01e000d75a0000d75a8c01000007f80301a4000007d8ec21901000007b8420000008184e0d5309)) (unpack 100
    0x000000d701a000d701a8e000d65901000007e8230000008082f0d000011701a01e219010000081818000000838240d2909610c)) (.cut .a 0 (.cut .b 0 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x0000001c01d01caf31a100e031a01e7d000d75a03000d75a3000d75a8d120000008f81e0c01000008d8510000009080001e51a051a4d31a100000008a81c0c21901d83000000918) (unpack 100
    0x0000d700177001175a00177001175ace00177001175a01efd01a001770011701000008b800117001a001a4ea000008b8180d2b0000008c83b0c0100000898770000008d803100000888bc000d65901d9e0000008e8))) (.cut .b 0 (unpack 100
    0x00000d701000008d8f000008e8000d65901d23000000908030013701a00137001f01e7aed01000009082200000092821901d340000009384009) (.cut .s 0 (.cut .t 152 (unpack 100 0x0) (.cut .c 0 (unpack 100 0x0000d7001f01c01e0100000a080001f01a0001f4a7e10000000a081c0c01000009e83e000000a1800001f4e700000998110c21966000000a28) (unpack
    100 0x0001170100000b8800117001c000d75a0000d75a8e15000000b88250d0100000b6800117001d01f000d75a01e01a0001e4a7d1d000000b882d0c0100000b587d000000b980001a0001f4a7e01a001a4d16000000b08220c2190100000ad8))) (.cut .t 182 (.cut .c 0 (unpack 100
    0x000013701a0013701a8e51a051a4c01000009a800100000968bc01000009583c0000009d8000d6594f0000009e8) (unpack 100 0x000001c4d7f001d01d01fac01a00001f4c7aae51a051a4d051a01d7c00017701a8d0017701a0017701a8d120c210a0100000af866000000b480001a0001f4a7e31a031a4d16000000ab8220c000d6590100000a88)) (unpack 100 0x0))))))
    (unpack 100 0x0)))) (.cut .t 176 (.cut .t 0 (unpack 100 0x1) (.cut .s 0 (.cut .t 102 (unpack 100 0x1) (.cut .t 0 (.cut .a 0 (.cut .b 0 (unpack 100 0x00011630100000708b912000000718010011711a89b00000688150d00001e01a7d010000071814000000738000100000688b00000698150d3909) (unpack 100
    0x0011601901000008080001160001c4f01e01a00001f4e7aac010000078800100000768bc30090100000758430000007a84f0d00301a3001f01e7aac01000007b801c0100000788270000007d8330d3809)) (unpack 100 0x00000116001f01e01000007b811090100000798240000007c8300d00501000007d8b000007e8150d1a09530c)) (.cut .a 0 (unpack 100
    0x000116301a301a4e30001c01c7faa01e100d3001f4a01e01ddc01a010000085800011701a0011701a8e01d15000000838210c5f096800000088801d000001c4d01caf01a00001c4f7aae51a051a4d051a01d7c010000088800001d4f01e01a00001f4e7aad0100000848230a280c640000008b801d730901c) (.cut .b 0 (unpack 100
    0x00011650100000888b91200000089801d000177001175a00177001175ace01d01000008b8270000008d801d3609) (.cut .s 0 (unpack 100
    0x00001f4c01aae00001f4c7a01edd01a0001d01f01e0100000ae80001f51a051a4ed00000ae8170d2f000000af83b0c0100000ac8000001175a8e01de00000a88180c0100000a680301a3001f01e7aac01000009880001f01e700000948110c0100000938390000009a8450d) (.cut .c 0 (unpack 100
    0x000116001c01c01f01e01a0001e4a7c010000095800100000908bc300901000008e843000000978) (unpack 100
    0x00011600001c4d7f001d01f7c01a001a4e01a0001f01c0001f4c7a01e31a16000000ab8220d00001d4f31a031a4e100a01d180c0100000a880001f01e0100000a380001f000d75a01ee00000a38180d0100000a1837000000a48430cb2090100000a08c5000000ac8))))))) (.cut .t 166 (.cut .t 0 (.cut .a 0 (.cut .b 0 (unpack 100
    0x04000d6594000d6598d120a00301000006d8b000006e8001f01e01d01000006e814090110000065801100000668b9180d490000006f85509) (unpack 100 0x4000d6594000d6598d01000006f8000001f01e7c0100000758140a0001f01e700000728110c0500001c4f7eaa01c01000007681a00000078800100000738bc3309650d01000007187409)) (unpack 100
    0x004000d6598d01000007580050001f4e7aa0000078800100000788b9210d01000007683009490c)) (.cut .a 0 (unpack 100
    0x04000d65980000081801d000011700001c4f7eaa01d01a00001f01e7daadc0100000808300000008380531a531a4da000007e8140c0001c01d01caf01e31a031a4d01c00011701a8d0011701a001170001f4e7aed180c270a01000008180000d701a01d01aea110c6609be00000085801dcd0901c) (.cut .b 0 (unpack 100
    0x04000d65980000083801d00001f01e31a01d001175a01000008281e00000085800001d4f7e01a001a4d01000008481d094b00000086801d5a09) (.cut .s 0 (.cut .c 0 (unpack 100
    0x000031a4e031a01e7c01000008e80001f01a0001f4a7e100000008b81c0c0100000898440000009080013701a00137001e4abc0100000908000177001175a00177001175ace1a0000008d8260c01000008b85309a7000000928) (.cut .t 153 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x30100000a58300001c01c7f01c01a100e01a18000000a58240d30001d01f01aae01a10000000a5800100000a38bd290c0100000a2800001e4d01000009d8110000009e81d0c) (unpack 100
    0x0001f01c01e000001d4f7caeda000d75a0000d75a8d0100000a180000d701a000d7001f01e7aed180a1d0c0100000a085f000000a4800013701a00137001f4abe01a00531a4e7aad240000009d8300c)))) (unpack 100 0x04000d659010000096812000000a3804000d659800000908120d))))) (unpack 100 0x0)))) (unpack 100 0x0)))))) (.cut .b 0 (unpack 100
    0x01100000498) (.cut .t 159 (.cut .t 62 (unpack 100 0x1) (.cut .a 0 (unpack 100 0x011000004d801100000508b9) (.cut .s 0 (.cut .t 93 (unpack 100 0x1) (.cut .s 0 (.cut .t 96 (unpack 100 0x1) (.cut .t 0 (.cut .a 0 (unpack 100
    0x050001f4e7a01ddc0501a50001f4e7aad100c1509010000076801011000006f8011a4c110911000006b8200000007082c0d0020001e01a7c010000071800001f4e01aaadc230901000006e8320000007383e0d43090110000069801d011000006c801100000638bd18092a0c) (unpack 100
    0x00030100000708b00000718150d00200100000748b9010000072818000000758240d2909470c)) (.cut .a 0 (.cut .b 0 (unpack 100 0x0) (.cut .s 0 (unpack 100 0x02000d701a000d7001c01f01eaa110d01c51a01000007d800001f4e01a00001f4e7aad01a190000007b8250c56095b00000080801d) (unpack 100
    0x00001a001f01e01aad01a001f01e00001d4f7eaa01d01a190c300000007b801c30001f4e7a01d01c0001a4d001a001f01e0001f4e7a100d180c230a010000079801c4409870000007d801d))) (.cut .b 0 (unpack 100 0x05301a30001f4e7aad01000007b81a0000007d8531a531a4d01000007c814093e0000007e801d02001f01e01d010000080814091900000081801d2809)
    (.cut .s 0 (unpack 100 0x2001f01c01e01a0001e4a7d00001d4f01eaa01d100c000013701a00137001f4abe150d1a0c1f0a01000009b800001f01a7e0001f4a01ead0100000968200000009882c0c870901000009380200177001175a00177001175ace01c01000008b80001e400000878ec01000008684109460000008d8520d) (.cut .c 0 (unpack 100
    0x0300001c4f7eaa01c010000086800001f4e700000828110c301a30001f4e7aac010000086800011701a800000838120c300901000008186d000000888) (.cut .t 153 (.cut .t 144 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x00001c4d01f01cde010000098800001a4e700000988110d00001a4e7000009880001e4a7d1a0c010000096803001375a3001375a8e01a001a4d1b000000938270c) (unpack 100 0x000100000978001c01f01a0001c01f7aae01a190d0001e01a700000978001a4d170c01000009584d00000098800013701a00137001f01e7aed18000000928240c))) (unpack 100 0x0))))))))
    (.cut .t 150 (.cut .t 0 (unpack 100 0x01001100000708bde9110c10011000006e8bde91011a011000005f8bd1109160c2b0b) (.cut .a 0 (unpack 100
    0x000136501a50001c4f001c01c01fae130a180d5001f01e7a01ddc0100000768000137500000748fc4a095300000078801d000501a4d501a5001f01e7aad100c0100000768250000007880001f01e001375a0001375a8d18000000758240c2195c00000079801d6b0901c) (.cut .b 0 (unpack 100
    0x000136001f01e01d010000078814091d00000079801d00001d0100000788e000007982191b0000007b801d2a09) (.cut .s 0 (.cut .c 0 (unpack 100 0x003010000083830011701a800000838120c01a0001f01e7000007f8110c01000007e84300000084821952000000868) (unpack 100
    0x0001c01f01e31a031a4d031a01d7c00013701a8d0013701a001370001f4e7aed180c270a0100000908510000009480000d701000008d8000d700177001175ac000008d81a0d2d0000008e8390c21901000008b8)) (unpack 100
    0x0001363001375a3001375a8e01a001a4d001a01d7c0100000908000177001175a00177001175acd01a1d0000008d8290c5b0901000008986e0000009380001360011701a00117001f01e7aec010000081801c01000007e82f0938000000838440d))))) (unpack 100 0x0)))) (.cut .t 144 (.cut .t 0 (unpack 100 0x1) (.cut .s 0 (.cut .t 89 (unpack 100 0x1) (.cut
    .t 0 (unpack 100 0x1) (.cut .a 0 (unpack 100 0x0110000073801c01011a001f01e11aad001f01e11a011a4d100c1100000748011a4c340901d3c00000076801c4b09) (.cut .s 0 (.cut .b 0 (unpack 100 0x0011000007680001f4e01d0100000768140901d26000000778) (.cut .t 122 (unpack 100 0x0) (.cut .c 0 (unpack 100
    0x00000d701a000d7001f01e7aec01000007e822000000808001000007b8bc001f01e000d75a0000d75a8c01000007f80301000007c8baec320971000000818) (unpack 100
    0x00000d7001775acd000d7001775a000d7001775acd1a0c01000008c8370000008e80531a531a4da00000898140c031a001c01f01e31add031a01d7c01000008e80001d01f01e0001f4e7a51a051a4d3100000888260a2b0c55090100000878)))) (.cut .b 0 (unpack 100 0x01100000758) (.cut .t 141 (.cut .c 0 (unpack 100
    0x00001c01f01e01000007b80001e01a7000007b8110c11a01100000788bc1100000768430000007c8419501000007d800100000798bc01000007882209780000007e8) (unpack 100
    0x05010000088850301a4d700000888110c01000008682a0000008980001f01e31a01d001175a14000000858200c41900177001175a01a001a4d01000008a80001a00001f4e7aad100a150c01000008980001f01e01d0100000868140a190c5f090100000828)) (unpack 100 0x0))))))) (.cut .t 136 (.cut .t 0 (unpack 100 0x1) (.cut .a 0 (unpack 100
    0x011000006f801d0110000070801de901c) (.cut .b 0 (unpack 100 0x0110000070801d0110000071801de9) (.cut .s 0 (.cut .c 0 (unpack 100 0x01001c01f01e11a11a011a4c11a1909101100000768b9ec1100000758380000007b8) (unpack 100
    0x3000001d01d7cafde100a01d01c000001f4e7dacda0100000858301a30001f4e7aad30001f4e7a01ddc0100000868290900001f4e01a001a4d1000000082800011701a00117001f01e7aed01a1b0000008382709470c0100000808)) (unpack 100
    0x042190001f01e7d0100000858001f01e01a0001e4a7d31a160c010000083800001d01f7e01d010000080817000000818230c5f0901000007e87100000086801100000798bd))))) (unpack 100 0x0)))) (unpack 100 0x0))))) (unpack 100 0x0)))))))) (.cut .a 0 (unpack 100 0x01100000248) (.cut .t 131 (.cut .t 25 (unpack 100 0x1) (.cut .c 0
    (unpack 100 0x011000002e8) (.cut .t 40 (unpack 100 0x1) (.cut .s 0 (.cut .b 0 (unpack 100 0x01100000438) (.cut .t 56 (unpack 100 0x1) (.cut .a 0 (unpack 100 0x101100000488b9) (unpack 100
    0x1101100000808011a4d01100000808011000007c8bc000d6590011700001c4f7eaa01d01a00001f01e7daadc0100000808011a4c360911000007a801100000768bd7009011000006b801d011000006e801de91e0c011000006a801d011000006d801de901c210b11a1100000558d9091100000518e809)))) (unpack 100 0x1))))) (unpack 100 0x0)))))) (unpack 100
    0x0110000061801100000158bc))))) (unpack 100 0x0)), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_17_51 : Covered 5 17 ⟨⟨4,8⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨47,0⟩,⟨6,0⟩⟩ :=
  bisect .s 94 branch_17_49 node_17_50

set_option maxHeartbeats 600000 in
private theorem branch_17_52 : Covered 5 17 ⟨⟨4,8⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨23,0⟩,⟨6,0⟩⟩ :=
  bisect .s 46 branch_17_14 branch_17_51

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_17_53 : Covered 5 17 ⟨⟨4,8⟩,⟨2,2⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨23,0⟩,⟨6,0⟩⟩ := by
  refine ⟨(unpack 100 0x00110000006801100000068b91809), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_17_54 : Covered 5 17 ⟨⟨4,8⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨23,0⟩,⟨6,0⟩⟩ :=
  bisect .b 2 node_17_53 branch_17_52

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_17_55 : Covered 5 17 ⟨⟨3,3⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨23,0⟩,⟨6,0⟩⟩ := by
  refine ⟨(unpack 100 0x00110000006801100000068b9180901c), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_17_56 : Covered 5 17 ⟨⟨3,8⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨23,0⟩,⟨6,0⟩⟩ :=
  bisect .a 3 node_17_55 branch_17_54

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_17_57 : Covered 5 17 ⟨⟨3,8⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨11,22⟩,⟨6,0⟩⟩ := by
  refine ⟨(.cut .a 0 (unpack 100 0x0110000006801100000068b90110000008801100000088b9180901c) (.cut .b 0 (unpack 100 0x0110000006801100000078b90110000008801100000088b91809) (.cut .s 0 (.cut .s 0 (.cut .t 0 (unpack 100 0x0) (.cut .a 0 (.cut .s 0 (.cut .b 0 (unpack 100
    0x00001d01e7f01a001a4d01a05100000268be01000002580001e400000198ed010000018847000000298) (.cut .t 0 (unpack 100 0x0) (.cut .t 0 (unpack 100 0x0) (.cut .c 0 (.cut .t 613 (.cut .b 0 (unpack 100 0x00031000005b8be01000005a818000000708) (.cut .t 193 (unpack 100 0x0) (.cut .d 0 (unpack 100
    0x00001f4c01000010c801c010000108801c0100000f982b0000010d801c) (unpack 100 0x50001f4e7a01a001a4c01a00001f4e700002608110c01000025f803001775a01c010000251801c01000024e8220000025382e0e0301000024e8b000024f80001175000023f8fe260c01000023e80001e400002088ec0100001fb80000100001408be01000013f818000001458240c))))
    (unpack 100 0x0)) (unpack 100 0x0))))) (.cut .b 0 (unpack 100 0x0301a3001f01d7aae01000001d80001f01a001a4ed00000168170d01000001483f0000001f8) (.cut .t 0 (unpack 100 0x0) (.cut .t 0 (unpack 100 0x0) (.cut .c 0 (unpack 100
    0x05000d75a5000d75a8c01a010000069801c01000006880001000005c8b000005d8150c0501a01c0100000588110000005a801c200e01000005080001000003b801ee000003c8180c8f0000006c8) (unpack 100
    0x0000137010000170800025701a01000016b8120000016d81e0e0001d701000016a8fa01e150d01000016680001e01f51a01000011b803100001198be210000011d82d0d01000011880001d0100000de801d11000000e081d0e0100000be8ba000001718c60c01a)))))) (unpack 100 0x000000013731a8e0100000ec801e0100000a8822000000ee82e0d01a360b01a3e0c019))) (.cut
    .t 0 (unpack 100 0x1) (.cut .a 0 (.cut .b 0 (unpack 100 0x0301a301a4d3001f4a01dae010000016800001f4e700000118110d01a38000000188219) (.cut .s 0 (unpack 100 0x2) (.cut .t 211 (.cut .t 36 (unpack 100 0x0) (.cut .c 0 (unpack 100
    0x0301a301a4c0100000348050100000308b00000318150e050100000308b0000031801e180c01000002e8005001f4a7ea00000268140c6b000000368) (.cut .t 70 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x00001f4d0100000528001000004e8bd01000004d800001d4f010000049801d140000004a8200e4c000000538) (.cut .t 118 (unpack 100 0x0) (.cut .t 0
    (unpack 100 0x0000031a4c01000008e8001000008a8bc010000089828000000908340d390e0001000008e8bd030100000838b0000084800100000778bd220e340c) (.cut .b 0 (unpack 100 0x0001e01a00001f4e7aad01000009f81d000000a1801d01e) (.cut .d 0 (unpack 100
    0x000000d701a800000a28120d0000d701a800000a2801d150c0100000a0800013701a51a051a4d01a140a190c57000000a3801d) (.cut .c 0 (unpack 100 0x00001e01f7c01a00001f4c7aae01a05001775a5001775a8e120a170c0100000b080001a001a4ea00000ab8140c0100000a9863000000b48) (unpack 100
    0x000d731a000d731a8c01a000001d4f7caade01a005001375a5001375a8c120e170a1c0d0100000ce80050013701a800000cf8120e001a0001f4a7edd260a2b0c0100000cd80000100000c58be00100000c58051a4e110d23000000c682f0c0100000c38)))))))))) (unpack 100 0x0)))) (.cut .b 0 (.cut .s 0 (unpack 100 0x2) (.cut .t 0 (unpack 100 0x0) (.cut .a
    0 (unpack 100 0x00001e0100007fe8031000079a8be010000799825000008008310d01a0001d01f0100003c0801d0100003be80001f400003978ed01000039680001f01000021c8e000021d8180d54000003c18600e01a01a01a0005100000438be010000042818000000498240d01a) (unpack 100 0x0000000d70100003aa8f00003ab8190e01a01a240b01a2c0d01a)))) (unpack
    100 0x0))))) (.cut .s 0 (.cut .t 0 (unpack 100 0x1) (.cut .a 0 (.cut .s 0 (.cut .b 0 (unpack 100 0x0301000001380001f01e11a11ad00000108170d26000000148) (.cut .t 82 (.cut .t 28 (unpack 100 0x0) (.cut .c 0 (unpack 100
    0x05010000025850001c4f01c01a31a100000002581c0e0031a4a03100000238be140c01000002280001a001a4ea000001e8140c65000000268) (.cut .t 46 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x000100000328050100000308b00000318150d001a01d7e2d000000338) (unpack 100
    0x0001c4e01f01d01c01a31a031a4c01000004f800011731a01cb000004d8150d01a000001f4d7c01000004a8001a4c01a0001f01c01a0001f4a7c130000004781f0d400a450e010000045800001d4f010000048800100000458bd0001d01f0100000438110a01d190e3b000000498470c0100000408))))) (unpack 100 0x0))) (.cut .b 0 (unpack 100
    0x001100000118011000000e8bd0001f01d7e01a0100000118011a4d1d0939000000138) (.cut .t 70 (.cut .s 0 (.cut .t 26 (unpack 100 0x0) (.cut .c 0 (unpack 100 0x030100000228001a4e001a01e7c01000002080001f01a001a4ed000001c8170c3f000000238) (.cut .t 41 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x000000d701000002c8f000002d8190d0001f01000002b8e000002c8031000002a8bd250e470000002e8) (unpack 100
    0x00001e4d7f0001e4d001e01d7f100c01000004580301a400000458ec01a0000d7500000418fd01000004080000d701a000d70001d4f7aec01000003f80001a001a4caadd310a360e01000003c8000001e4d7f01000003e80001000003b8b000003c8150d001a01d7e360000003f8420c0100000388))))) (.cut .t 49 (.cut .t 22 (unpack 100 0x0) (.cut .c 0 (unpack 100
    0x00001c01f01aae0001f4a01eac01000001b80301a301a4ea00000188140c3b0000001d8) (.cut .t 33 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x0001f01a01d01a003001f4a7daade1c000000258) (unpack 100
    0x501000003085001a001a4c01ad00000308170d500001c4d01caf01a0001f4a7c01a1c00000030800001f4c7000002e8110d3d0e01a000000d701000002c8f000002d8190d0000d701000002c8f000002d8001000002b8bd260e480000002e8540c01000002a8))))) (unpack 100 0x0))) (unpack 100 0x0)))) (.cut .s 0 (.cut .b 0 (.cut .t 0 (unpack 100 0x0) (.cut
    .a 0 (unpack 100 0x0000d7001775a000d7001775acd01000008c800001f4e01000007e8110000007f81d0d0001f01a01d0100000798140000007b80001f400000708ed300e01000006f80001f01000002f801e01000002d81b000000308270dae0000008e8) (unpack 100
    0x00001f01e01000042980001f400004168ee010000415800100001eb8be00010000195800100001928be01000019182200000196801e310b01000011880000d701000008d80001f4000007a8ee1f0000008e82b0b0100000798b00000042a8bc0d01a))) (unpack 100 0x0)) (.cut .b 0 (.cut .t 0 (unpack 100 0x0) (.cut .s 0 (.cut .a 0 (unpack 100
    0x0051a001e01f51aad01000006b80000d70100000638f00000648190d000100000608b00000618051000005a8bd220e01000005980001000002a80001f4a7e01000002881e0a230d8e0000006d8) (unpack 100
    0x0000001775a8e01000014480001f0100000f48e00000f58180e0001370100000d88f00000d9801e1c0b0100000b1800001e4f01000006c801e01000006181e0000006d82a0b89000001468950d01a)) (.cut .a 0 (unpack 100
    0x05010000042800001e4f01000003f8110000004081d0d0001d01f01a01ad000004080001f4000003d8ed270e01000003c80001a001a4e010000020814000000228200d85000000438) (.cut .t 0 (unpack 100 0x0) (.cut .c 0 (unpack 100
    0x00001e4f010000072801e010000068800010000060801ee00000618180b01000005980501000004280001f400000408ee01000003f825000000438310b79000000738) (.cut .t 0 (unpack 100 0x0) (.cut .a 0 (.cut .t 974 (unpack 100
    0x000d70100003cd800100003cb8bd0100003ca8000003b75a8db00003c18150e0100003be80301a0100003a1803100003988be1b000003a38270d010000397800001000021d8be01000021c818000002208240d00001a4d010000213800100002088bd01000020782800000215805100001748bd410e0100001738) (unpack 100 0x0)) (unpack 100 0x0)))))))) (unpack 100
    0x0000000100006958b00006968150e01a01a01a230c01a2b0d01a330b01901a))))) (.cut .t 0 (unpack 100 0x1) (.cut .a 0 (.cut .b 0 (unpack 100 0x011000000f801100000108b9) (.cut .s 0 (.cut .t 43 (.cut .t 20 (unpack 100 0x0) (.cut .c 0 (unpack 100
    0x00001c01f01c01c01c01f130e01c01000001880001f01e01aaadc3400000019800001c4f01e01a0001e4a7c01000001880001a400000168ec300000001a83c09) (.cut .s 0 (unpack 100
    0x00001e4d7c01f31a031a4c01e01d000001d4c7f01c01a100e0001c4f01c01a00001f4c7aae190d320a0100000278000001f51a700000278110e0001f51a700000278051a4e170d310a360c010000025800531a4e531a01e7d100000002081c0c01000001e8) (unpack 100
    0x000001d4f7c01000002780001f01c51aa00000278140e00001e4c01c01f01c51a13000000278051a4e250d01a0050100000258be501000002580001f4a7e140d26000000268320c01000002380300001f4e7daad000001f8170c01000001d8bd000000288)))) (unpack 100 0x0)) (.cut .t 36 (.cut .t 17 (unpack 100 0x1) (.cut .s 0 (unpack 100 0x2) (.cut .c 0
    (unpack 100 0x011000001680001c01f01e01c010000016801100000138bc240000001783009) (unpack 100
    0x0531a531a4e531a01e7d01a00001e4d7aac01000001d8000001d4f7e001f01e7d130000001981f0c01000001885900000020800001f4c01a001a4e00001f4c7a01edd01a00531a531a4eadda100c01000001e8000001d4f01aae001f01a0001f4a7e100d210000001b82d0c01000001987b0000002288709)))) (unpack 100 0x0)))) (.cut .b 0 (.cut .s 0 (.cut .t 0 (unpack
    100 0x0) (.cut .a 0 (unpack 100 0x00001f0100000328050100000308b00000318150e001a0001f4000002f8ee140d01000002e84900000033850100000368000100000348b00000358150e000100000348b0000035800100000328be220d010000031854090001f01e01000001d8110000001e80301000001e8b000001f81509360de7000000378) (.cut .t 0 (unpack 100
    0x000001f0100000328ea01e140b010000030830100000358b9300d) (.cut .c 0 (unpack 100 0x00001e4f010000049801e01000004680501000004280001f400000408ee1b000000438270b01a01b4f0000004a80001e01000004e80001e400000498eb010000046805100000378bb350000005384109) (.cut .s 0 (.cut .t 0 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x0001f01e0100000eb80001e400000e98ed0100000e880001d0100000c68e00000c88180e00001f4e0100000c58110a00100000ac8be230d0100000ab878000000ec8) (unpack 100
    0x000001a001a4d010000982801d0100009738000137500008878fd01000088683c000009848480e0002970100008688000357500008398fe01000083882a00000869801e390d000001170100003338f00003348190e1e0d230ab10b01a01a))) (.cut .t 0 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x0001d01f01e01a0001f01e7aad0100000ad800531a4d0100000998110000009b81d0e0001e01f01000009881100000099801e200d010000089872000000af8) (.cut .t 0 (unpack 100 0x0) (.cut .t 0 (unpack 100 0x0000000d7500001798fe120d0100001788210b) (.cut .a 0 (unpack 100
    0x0002f7010000378800001e4f7aad0100003768000001f4a7da00003718140e01000036f80001e400003558ed01000034e80000d701a000d7001f4abd01000021e801d01000021182c000002208380e0000100002028be01000020181800000205801e270dc8000003798) (unpack 100
    0x0000177010000c7a8031a4d010000c78801d010000c5e800065750000ad68fd010000ad584700000c7b8530e000117001d75a00117001d75ace0100009928031000095a8be01000095983b00000994801e4a0d00001000037b8beed110a))))))))))) (.cut .t 433 (.cut .t 24 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x000501a4e501a5001f4a7edd010000024820000000268301a3001d01f7aae01a00001f4e7aad0100000278290900001f01e01aa000001a81409190d760000002a8219) (.cut .s 0 (unpack 100 0x2) (.cut .t 280 (.cut .t 36 (unpack 100 0x0) (.cut .c 0 (unpack 100
    0x0001f51a01e010000030800001f4e7000002e8110b01000002d800501a4e700000268110b48000000328030100000388051a4e010000036800001e4f01000003480001f4a7e1a0a1f0b01000003280301a01e0100000288110000002a81d0b690000003987509) (.cut .s 0 (.cut .t 89 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x0001e01f01d0100000668001a4e0001e01f01000005e8110000005f801e200d3e000000678) (.cut .t 152 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0001d01f01e51a01a000117500000c28fd0100000c1800001d4f01a001a4d0100000ad81a000000af8260e030100000a88b00000a980001f400000998ee250d7e0a) (unpack 100
    0x0010000117800001f4e700001158110d0100001148000117001d75a001375a01d0100000ed820000000f082c0e0001e01a0100000e3811000000e5801e200d0100000c88))))) (.cut .t 169 (.cut .t 73 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0001f01d01a01000005180000d75000004f8fe01a00001e4f01000004d80001f4000004a8ee210a260d52000000538)
    (unpack 100 0x30100000a880531a01d0100000998110000009b81d0e0010000095801eed01000008980001000008580301000007c8b000007d8150e0001f0100000788e0000079803100000718be250d4d000000868590b0100000708))) (unpack 100 0x0))))) (unpack 100 0x0))))) (unpack 100 0x0))) (.cut .s 0 (unpack 100
    0x000030100000e08000117500000c28fe0100000c1826000000e18320c01a0000137001f75a01e0100001518001000010e8be01000010d8300000015383c0c01a4409820d01a8a0b01a) (.cut .t 0 (unpack 100 0x0) (.cut .a 0 (.cut .s 0 (unpack 100 0x2) (.cut .t 0 (unpack 100 0x0) (.cut .c 0 (.cut .s 0 (.cut .t 854 (.cut .b 0 (unpack 100
    0x0001e01000006e8e00000768) (.cut .t 310 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x0001e01000017d801e110000017e8) (.cut .t 482 (unpack 100 0x0) (.cut .d 0 (unpack 100 0x030100002308031000022e8bc01000022d80000d7500002208fc01000021f803100001e38bc4a000002318) (unpack 100
    0x0001c01e7f01c01000035580001775a8c01000035380051a01c700003508110e01a00013701000034d8000177500003488fe200a250c01000034780002b701000032d801e120000032e81e0c01000032880000100002a98bee00002ad8180c0100002a88)))))) (unpack 100 0x0)) (unpack 100
    0x0001d701a001d701a8c01000011c803100001198bc010000118800100001088bc01000010780001c01f01c0100000f6801c0100000f3801c24000000f78300e0100000e680001f01e0100000c9801e14000000ca8200c0100000b680001e0100000588e000005d8180cd20000011e8)) (unpack 100 0x0)))) (unpack 100 0x0))))))))))), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_17_58 : Covered 5 17 ⟨⟨3,8⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨11,0⟩,⟨6,0⟩⟩ :=
  bisect .s 22 node_17_57 branch_17_56

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_17_59 : Covered 5 17 ⟨⟨2,2⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨11,0⟩,⟨6,0⟩⟩ := by
  refine ⟨(unpack 100 0x0), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_17_60 : Covered 5 17 ⟨⟨2,8⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨11,0⟩,⟨6,0⟩⟩ :=
  bisect .a 2 node_17_59 branch_17_58

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_17_61 : Covered 5 17 ⟨⟨2,8⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨5,10⟩,⟨6,0⟩⟩ := by
  refine ⟨(.cut .a 0 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (.cut .a 0 (.cut .b 0 (unpack 100 0x0) (.cut .t 0 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x0531a531a4e531a01e7d01000001e80001d0100000168e00000178180e00001f4e0100000158110a00100000118be230d01000001086a000000208) (.cut .t 0 (unpack 100 0x0) (.cut .t 0 (unpack 100
    0x0000001c4f01c01000003180001f4000002f8ec01000002e8000100000248b00000258150c47000000328530e580d) (.cut .c 0 (unpack 100
    0x0001a001f01e0001f4e7a100c01000007180001e01a7aac01000006e80501000006b801ce000006c8180e01000006880001f01e31a01000006180001f4000005e8ee24000000638300c01000005d8000001f4a7e01000003c8140000003e8200cc000000073801e) (.cut .d 0 (unpack 100
    0x000100000aa8031a4d031a01d7c0100000a880001d400000a38ec0100000a180001c010000095801c110000009681d0d010000090805010000088801de00000898180c01000007b80301000004b800100000488bd0100000478220000004c82e0cc1000000ab8) (unpack 100
    0x0030100001de8030100001d78b00001d88150e0001e31a0100001d3811000001d5801e200d0100001ce800001f4d010000176801d01000017081e0000017782a0e0001e01f01000015880001f400001568ee01000015582b000001598000177500001208fe480d01000011f8d6000001df8e20c01a)))))))) (.cut .b 0 (.cut .t 0 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x00001e4f001e01f7d01a01000001180001d01f01a01ad00000108170e001000000e8031000000d8be180d54000000138) (.cut .t 0 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0000100000608be001000005e801eed01000005980001a01d01000002e8110000003081d0e0001e0100000288e000002980001f01000001c8e000001d8180e340d81000000668) (.cut .t 0
    (unpack 100 0x00000100000308bb01000002f8180e1d0d) (.cut .c 0 (unpack 100 0x0000100001128be010000111801e0100000ee800011701a00117001f4abe0100000c0801e22000000c282e0b0100000ae80001e0100000608e00000668180b7d0000011580001000004380001000003d8b000003e8150b01b27000000448330e) (unpack 100
    0x0000001f400004d58ed0100004d4801d01000049380001775000026b8fd01000026a80001a001a4d0100001ab8000137500001a48fd0100001a3801d32000001ad83e0b01000013e800031a4d01000008e80001f400000818ed210000009082d0b0100000808ca000004d88d60e))))))) (unpack 100 0x0))) (.cut .a 0 (.cut .b 0 (unpack 100 0x0) (.cut .t 32 (.cut .t
    0 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x00031a4e01a0001e01f01a0001f4a7e130a180d260000000e8) (unpack 100
    0x531a01d01a00001f01e7daadc01000001d800001e4f01d010000018814000000198200c00001c4f01d31a031a4c01a1600000019801c250e010000015800001c01e7f01c01000001580001a400000128ec0001c01a70000012801c140e3f0a440d01a))) (unpack 100 0x0))) (.cut .b 0 (.cut .t 38 (.cut .a 0 (unpack 100
    0x0001f01a01e01a0001f01e7aad0100000088230000000b8) (.cut .t 14 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0001000001480001f01d0100000118110000001281d0e0010000010801eed3c0a) (.cut .t 17 (unpack 100 0x0) (.cut .c 0 (unpack 100 0x00301a4b010000016800100000158bb0031a031a4b01ad000001580001f400000128eb270e490a)
    (unpack 100 0x501a50001f4e7aad01000002480001e01d01f01e0100000238030001f4e7aa00000238140d2f0000002483b0b0100000218000001f4e7d01000001d8140a190b00001a4d00001d4f7a01ddb01000001b8200000001d801b2f0e01a)))))) (unpack 100 0x0)) (unpack 100 0x0)))) (.cut .a 0 (.cut .b 0 (unpack 100 0x0) (.cut .s 0 (.cut .t 14 (.cut
    .s 0 (unpack 100 0x0001d01f01cae01000000d800301a4e7000000d8110c01a0001c01f01a001a4e01a0001f01a0001f4a7e100000000b81c0c330000000c83f0d010000009800001e01f01ead01f01e01a00001f4e7aad220000000982e0c1100000078) (unpack 100
    0x0301a30001d4c001c01d01caf130a180e01a000001d4f7eaadc01a00001c01c01fae01a001a4c160a1b0d110000008801100000088bc1100000068750000000d8)) (unpack 100 0x0)) (unpack 100 0x01100000098))) (.cut .b 0 (.cut .s 0 (.cut .t 16 (.cut .s 0 (unpack 100
    0x0001e4d01f01b00001d4f7baa01a001a4e001a01e7b01a0301a3001b01f7aae01a001a4b190a1e0d01000000a8000001d4f7e01000000a8001a4d1a0a1f0b01a0001f01e11a01d11a100a150b) (unpack 100
    0x00001d4f001d01f7b31a031a4e01a0301a3001f4a7ed000000d8170b01000000b80001a001b01f01aae001a01e7b01a1c0000000b8280d000001e4d7f01e01a100a01d180b11a8c0000000e801100000078bb)) (unpack 100 0x0)) (unpack 100 0x010001d01b7f01e11a011a4b01d11a011a4b11000000682c09101100000068b9eb410000000a8)) (.cut .s 0 (unpack 100
    0x0000000d7010000164801e010000155801e010000091829000001658350d01a01a400c450b01901a) (.cut .t 0 (unpack 100 0x0) (.cut .a 0 (.cut .s 0 (unpack 100
    0x00000d701a000d7001f4abd01a001a4e01000006880301a301a4ea00000628140d0100000608000001175000004d8fd120000005181e0e01000004c80001e01f31a010000029801e170000002b8230d0100000268a70000006b8b30c) (unpack 100
    0x00000100003e98bc01a110e01a0001f0100000de80001f4a7e0100000dc800100000938be2e000000df83a0c01a5a0d01a01a0001d01e01f01a51a01d01000003080001d01f01000002d801d140000002e8200e01000002b80001f01000001d801e110000001e81d0d01000001b876000000338820c)) (unpack 100 0x0)))))))), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_17_62 : Covered 5 17 ⟨⟨2,8⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨5,0⟩,⟨6,0⟩⟩ :=
  bisect .s 10 node_17_61 branch_17_60

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem accepted_5_17 : Covered 5 17 (initial 4 ⟨2,8⟩) :=
  branch_17_62

end FivePrimeRatios

open FivePrimeRatios

theorem OMA.solution : OMA.R_OeisA63880_unique_primitive_108_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro s t a b c d f hs ht hrs hst ha hu hb hc hd hf
  change value 3 a * value 5 b * value 17 c * value s d * value t f ≠ 2
  exact apply_tree (q := 5) (r := 17) (u := 4) (X := ⟨2,8⟩)
    (by decide) (by decide) hs ht hrs hst ⟨ha, Or.inr hu⟩ hb hc hd hf (by decide)
    (by decide) accepted_5_17

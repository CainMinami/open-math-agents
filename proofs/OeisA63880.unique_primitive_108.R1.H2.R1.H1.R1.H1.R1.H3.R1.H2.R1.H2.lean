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
private theorem node_17_0 : Covered 5 17 ⟨⟨9,11⟩,⟨5,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨63,65⟩,⟨111,0⟩⟩ := by
  refine ⟨(.cut .t 0 (unpack 100 0x0) (.cut .s 0 (.cut .t 0 (unpack 100 0x0) (.cut .b 0 (.cut .t 2369 (.cut .c 0 (unpack 100 0x0001e01f51a01000032b800100003088bb050100003028b000030380002f7500002e38fb260e0100002e280001e400002ae8eb01000029086f0000032d8) (.cut .t 1312 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x03010000606801d01000060080001e01000059d8e000059e8180d0001d0100005738e000057880000d7500005218fd290e61000006078) (.cut .t 1688 (unpack 100 0x0) (.cut .t 0 (unpack 100
    0x00000001f4a7e01000076b8140000076d8200d250b0001000074b8bd000537004775a00537004775acd01000072b801d0100007238310000072d80001f400006998ed4d0b5f0e) (unpack 100
    0x001d01000094080000537000d75acdf00009408190e01000093e803100009318bd0100009308030100008508b00008518150d00011701000082880001a001a4ea000081e8140d01000081c83100000829801d400b0001d010000800800100007f68bd0100007f582500000801801d01b370e)))))) (unpack 100 0x0)) (.cut .t 0 (unpack 100 0x0) (.cut .c 0 (.cut .t 0
    (unpack 100 0x0) (.cut .b 0 (unpack 100 0x0000d70100031fa801e0100031ce80000d7010001d0480010001cf68be010001cf582600001d058320b000117010001b1b8f0001b1c80001f4000137a8eb290e010001379889000031fb80000d7010000cd8801e010000cd680001f40000a8f8ee010000a8e83600000cd98420b) (.cut .a 0 (.cut .t 62681 (.cut .t 7168
    (unpack 100 0x0) (.cut .d 0 (unpack 100 0x0000d7002975a000d7002975acc01a01c010002fb1801c010002fa6801c010002f70801c010002e6680001f400029d28ec0100029d186b00002fb5801c) (.cut .b 0 (unpack 100 0x00011701000351a801e0100034e881c0000351b8) (.cut .t 36035 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x003002975a8e010008e2c800151750008cc48fe2600008e2e8) (.cut .t 53955 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x00125701000d5f28051000d5f08be01000d5ef80001f75000d2c48fe370000d5f38) (.cut .t 59914 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x0001000edf8801e01000edf580001f4000ea0b8ee280000edf98) (.cut .t 61267
    (unpack 100 0x0) (.cut .d 0 (unpack 100 0x000e57001375a00e57001375acc01a01c01000f0ad801c01000f0a1801c01000f0698051000ef548bc510000f0b08) (unpack 100
    0x001f01c01000f4d8801c01000f4d680351a351a4c01a01c100a150e01000f4d180001f01000f4ca801e110000f4cb81d0c01000f4c68000001f4000f48d8ee110000f49081d0c01000f48c800067701000f3708001000f36d8be1c0000f3718280c01000f36c8)))))))))))) (unpack 100 0x0)) (unpack 100 0x0)))) (unpack 100 0x0))))) (.cut .s 0 (.cut .t 0 (unpack
    100 0x0) (.cut .b 0 (.cut .t 1808 (.cut .c 0 (unpack 100 0x0000100002c08bb00100002bd801bee0100002a18000117010000275801e120000027681e0b01000025d854000002de8) (.cut .t 1121 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x0001f01d01e010000503800001f4e700004ff8110d0100004fe800100004b98bd0001d01f0100004a0801d01000049d81e000004a1801d2d0e71000005048) (.cut .t 0 (unpack 100 0x0) (.cut .t 0 (unpack 100
    0x000001f01e0100005f1811000005f281d0d220b00001f0100005de8e00005df8180d00001f4d0100005ca801d0100005c581e000005cb800100005698bd370b580e) (unpack 100
    0x0001a001a4dae01000070e80002b7001175a01ef00007088190d01000070680001e0100006808e00006818180d0002f701a010000667805100006618bd01000066082900000669801d380b0001f000d75a0000d75a8d010000651801d01000064b82c00000653801d01b3e0e)))))) (unpack 100 0x0)) (.cut .t 0 (unpack 100 0x0) (.cut .c 0 (.cut .t 0 (unpack 100
    0x0) (.cut .b 0 (unpack 100 0x0001d70100012b1803100012ac8be0100012ab80000d7010000eb7800013750000eb48fe010000eb382a00000eb88360b03010000e448b0000e45800029750000bd48fb260e010000bd3894000012b280001f0100008fb80002575a8e0100008f980001f0100007d08e00007d18180e3e000008fc84a0b) (.cut .a 0 (.cut .t 6816 (.cut .t 3714
    (unpack 100 0x0) (.cut .d 0 (unpack 100 0x0000257000d75acc0100012748031000126d8bc01000126c801c010001243800100011828bc0100011818540000127680001f40000e838ec) (.cut .b 0 (unpack 100 0x0001000131d800100013178be0100013168220000131e8) (unpack 100
    0x0001c4e01c01f003d75a01c010001a9e801c010001a9b80001f7006175a001f7006175acc010001a91801c2700001a938330e01a000537010001a8980001d750001a7e8fe2000001a8a82c0c010001a7d80001e40001a368ec010001a2980000d70100018ae80003b7500018a58fe20000018af82c0c0100018a48)))) (unpack 100 0x0)) (.cut .t 0 (unpack 100 0x0) (.cut .t
    0 (unpack 100 0x0) (.cut .d 0 (unpack 100 0x000001f4c010005c9280001f4a7c010005c90801c010005c8880001f40005c608ec010005c5f80310005b938bc010005b92801c0100057c8801c0100048b887c00005c938880b0010005a1e80003570100027238f00027248190b280c) (unpack 100
    0x000011b7010006fb880001f40006ee08ee010006edf82900006fb98350b3a0c))))))) (unpack 100 0x0))))) (unpack 100 0x000d6)))), ?_⟩
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_17_1 : Covered 5 17 ⟨⟨9,11⟩,⟨5,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨66,68⟩,⟨111,0⟩⟩ := by
  refine ⟨(.cut .t 0 (unpack 100 0x0) (.cut .s 0 (.cut .t 0 (unpack 100 0x000001e4b7d0100001b88140c) (.cut .b 0 (.cut .t 850 (.cut .c 0 (unpack 100 0x0001f70100001f78050100001e88baeb00100001e8801bee0100001db800001e4f0100001c3801e14000001c48200b5d000001f88) (.cut .t 662 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x0001e01f01a00001e4f7aad0100002c7800100002b18bd0001170100002ab80000d75a8d0100002a9823000002ac801d320e63000002c98) (.cut .t 745 (unpack 100 0x0) (.cut .t 0 (unpack 100 0x00001000030d8bdeb000025701000030a8f000030b8190d000100003058001a4d01000030381b0000030680001f400002ea8ed370b590e) (unpack 100
    0x0001d4e01f01a01d01000035080001f0100003308e00003318180d00011701000032a800001e4f7aad0100003288250000032b801d340b0001d01f01000032880000d75a8d01000032682500000329801d01b370e)))))) (unpack 100 0x0)) (.cut .t 0 (unpack 100 0x0) (.cut .c 0 (.cut .t 1840 (.cut .b 0 (unpack 100
    0x0000d70100004b180002970100004658f00004668190b030100004608b0000461801b180e01000041e80001e01f0100003b0801e14000003b18200b76000004b28) (.cut .t 1126 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x0501a50001f4e7aac01000051180001f01e002b75aea110c01000050e800100005008bc0100004ff800100004b88bc00001c4f01c0100004b580000d7500004b28fc0100004b1801c0100004a583c0a00100004678bc4e0eaf000005138) (.cut .t 1393 (unpack 100 0x0) (.cut .t 0 (unpack 100
    0x00000100005ef8b00005f08150b1a0c0000000d75a8c0100005e9801c0100005e68000257500005d18fc0100005d083d000005eb8490b00100005e8801bec5e0e) (.cut .d 0 (unpack 100 0x00001c01c7f01c010000678805100006738bc01000067280001f0100006598e000065a8180c4a00000679801b01c) (unpack 100
    0x0043701a01e003d75a0003d75a8c01000072d80001a0001f4a7ed00007288170c01000072680001d7500007098fc01000070880301a301a4e3001f4a01eac01000068080000d75000067c8fc01000067b80001a001a4ea00006638140c01000066185d000006828690b00011701000067e8f000067f801b1c0c))))))) (unpack 100 0x0)) (.cut .t 0 (unpack 100 0x0) (.cut .b
    0 (.cut .a 0 (unpack 100 0x00000297010000fab8f0000fac8190d0000d7010000fa98fa0010000fa88bd1f0e010000fa780001e40000f818ed010000f7e80002f7010000d2a801e010000d2881c00000d2b8280d0001f010000ca580003575a8d010000ca3801d010000c8882f00000ca6800011750000af68fd4c0e010000af58eb00000fae8) (.cut .t 42990 (.cut .t 5345
    (unpack 100 0x0) (.cut .t 0 (unpack 100 0x000001e010001ea38e0001eb18180d1d0b003010001de98b0001dea8150d03010001c00801d010001bf880002b750001b758fd010001b7483300001c01800100014e28bd4c0b6a0e) (.cut .d 0 (unpack 100 0x000117001f75a01d010002f0b801d010002ef5800025750002d848fd010002d8384100002f0d801d01b) (.cut .a 0
    (unpack 100 0x000001175a8d0100030fe800100030e68bd0001d0100030d98e00030db801d1b0e0100030c1803002f75a010002f5680010002f358be1f00002f5882b0d010002f3488400003100801d) (.cut .c 0 (unpack 100 0x0003100036fc8be0100036fb8180000372b8) (.cut .t 38029 (unpack 100 0x0) (.cut .c 0 (unpack 100
    0x0001770100095e780001175000948e8fe20000095e88) (unpack 100 0x0000d701000a7ed8fd000d701000a7ed80001775a8d190e01000a7eb80001e4000a7dd8ed01000a7db8000001f4a7e01000a6be8140000a6c08200d000357001375a00357001375acd01000a639801d01000a6298310000a63b801d400e01000a5138)))))))) (unpack 100 0x0))) (.cut .a 0 (.cut .t 0
    (unpack 100 0x0) (.cut .t 0 (unpack 100 0x0) (.cut .d 0 (.cut .b 0 (unpack 100 0x0008970100031cd80001f400031b48ed0100031b380001f400030188ed01000301780010001f018bd50000031ce8) (.cut .t 48021 (.cut .c 0 (unpack 100
    0x00013701a01c01000392180001d75000391f8fc01000391e8001000390f8bc01000390e801c0100038c0801c01000374680000d7500030e68fc0100030e587c000039238) (.cut .t 28456 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x0010d700bf75a010d700bf75acd0100078c3801d0100078bb801d010007828801d41000078c58) (.cut .t 38572 (unpack 100 0x0)
    (.cut .c 0 (unpack 100 0x0001c01f31a031a4c01000a55d801c01000a558801c01000a53e8001000a4ba8bc01000a4b9801c01000a2358580000a55f80004f7500096ad8fc) (.cut .b 0 (unpack 100 0x0001d7011975a01d01000a8e38031000a8d28bd01000a8d18031000a7b38bd01000a7b28470000a8e58) (.cut .t 46620 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x00002975a01d01000b7838031000b76f8bd01000b76e80001f4000b61d8ed3c0000b7858) (.cut .t 47435 (unpack 100 0x0) (.cut .c 0 (unpack 100 0x00175701000ba1b8031a4c01000ba19801c01000ba13801c01000b9f1801c3c0000ba1c8) (.cut .t 47785 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x000003d75a8d01000babe8051000baaa8bd220000bac08) (unpack 100
    0x001f70001f4c7a01a00001c4f01c01ada100d001775000bb91800001775a0001775a8d120a170c01000bb9080301000bb8b80002b75a8d150000bb8c8210c01000bb8980501a5001f4a7c01000bb7c8031000bb768bc240000bb7e8300d01000bb7580001d01000bb68801d110000bb6981d0c01000bb538))))))))))))) (unpack 100 0x0))) (.cut .b 0 (.cut .t 53577 (.cut
    .t 15049 (unpack 100 0x0) (.cut .c 0 (unpack 100 0x0000d7010003aff801e1200003b008) (.cut .t 46084 (unpack 100 0x0) (.cut .c 0 (unpack 100 0x0001e01f01000b603801e01000b60180002f75000b4058fe2f0000b6048) (unpack 100
    0x014b7001f75a014b7001f75acd01a0001d4000d1468ee01000d145800017701000d12d80009d75000d12b8fe200000d12e82c0d01000d12a800001000cf728be01000cf718180000cf758240d00011b7001375acd01000cea4801d01000ce8b8260000cea6801d350e01000ccde8))))) (unpack 100 0x0)) (.cut .t 0 (unpack 100 0x0) (.cut .c 0 (.cut .t 116218 (.cut
    .t 49109 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x0001f701000c21980018575a8e01000c217801e260000c21a8) (.cut .t 89712 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x0001e01f01a0100166168001077500166108fe01001660f80310015e718be3c000166188) (.cut .t 107487 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x0001e01001aedb8031001a3e08be1b0001aee68) (.cut .t 111922 (unpack 100 0x0) (.cut .d 0 (unpack 100 0x00115701001b9c08001a4c01001b9be80001775001b9b88fc01001b9b7801c01001b991801c01001b8d68031001b5338bc610001b9c18) (unpack 100
    0x0061701a01c01001c5f88001001c5f08bc0000d701001c5ed801c01001c5eb81c0a01c240e01001c5e38000006775001c5bc8fe120001c5c881e0c01001c5bb80001e4001c5018ec01001c4f580001f01001c12a801e110001c12b81d0c01001c11e8))))))))) (unpack 100 0x0)) (unpack 100 0x0))))))) (unpack 100 0x0)))))))) (.cut .t 0 (unpack 100
    0x000001f0100001ab800100001a18bb00100001a1801bee010000198835000001ac8000001f4000017e8ee110000018681d0b620d01000017d8419740c) (.cut .b 0 (.cut .s 0 (unpack 100 0x4) (.cut .t 655 (.cut .c 0 (unpack 100 0x0) (.cut .t 537 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x00001d01e7f01a001a4d0100002388001000022b8bd0001370100002278f000022880002b75000021a8fd2a0e580000023a8) (unpack 100
    0x001d01e01f51a051a4d01000028d80001000027a8b000027b8150d00001d4e01f001775a01d01000027681e00000278801d2d0b0001770100002768f0000277801d01b1f0e0000100002658bdeb000100002658bd0001d0100002608e0000261801d1b0b2d0e420a0100002508)))) (unpack 100 0x0))) (.cut .s 0 (unpack 100 0x4) (.cut .t 11702 (.cut .t 681 (unpack
    100 0x0) (.cut .c 0 (.cut .t 1118 (.cut .b 0 (unpack 100 0x00013701000034d80000d70100003268fa120b0010000326801bee0100003038000100002c580000d7500002aa8fe1c000002c68280b6b0000034e8) (.cut .t 809 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x00011701a01a0001f4a7c01000037a801c010000373800001f4c01a001a4c01000034f803100003498bc0100003488310a360e0010000350801eec750000037d8) (.cut .t 937 (unpack 100 0x0) (.cut .t 0 (unpack 100
    0x0000003d701a8c01c0100003de801c0100003d5825000003e08310b360e00003d70100003df8f00003e08190b000100003de8b00003df803100003aa8bb220e440c) (unpack 100
    0x301000045d801c01000045b8000297500004508fc01000044f80001e01f01c01000041b80001f7500004198fc0100004188031000040f8bc01000040e8460000041c8520b00001f4c01000041a801c010000418801c01000040e82b0000041b801b3a0e0001e01f31a0100004198140000041b801b01e260c)))))) (unpack 100 0x0)) (.cut .t 1419 (unpack 100 0x0) (.cut .b
    0 (.cut .t 2677 (.cut .a 0 (unpack 100 0x0001d01e000d75a01000068280001f000d75a0000d75a8e150000067d8210d01000067b8050100006088b00006098150d0001d70100005f2800100005ed8bd0100005ec826000005f38031000058c8bd3f0ea3000006848) (.cut .t 1870 (unpack 100 0x0) (.cut .t 0 (unpack 100
    0x000001e01000082d8e000082e8180d1d0b0001000082b8bd00001f4d01000080480000d7500007f98fd0100007f882c00000805801d3b0b4d0e) (.cut .d 0 (unpack 100 0x0001f7010000911801d01000090381c00000912801d01b) (.cut .a 0 (unpack 100
    0x05010000915850001775a800009158120d5001d01f001775ae0000915801d1b0e01000091380001e400009068ed01000090586400000916801d) (unpack 100 0x00001f010000a738e0000a748180d001a0310000a728bd110e010000a7180001f31a031a4ed0000a618170d010000a5f80001d70100009458f00009468190d)))))) (unpack 100 0x0)) (.cut .t 2111 (unpack
    100 0x0) (.cut .a 0 (.cut .t 3212 (.cut .t 0 (unpack 100 0x000001d7004775a001d7004775acc01a01c010000961800100009578bc010000956801c01000092384e0000096585a0d5f0e000001f4e01000095f8110000096081d0d00001f4d01000092a80000d75000091d8fd01000091c82c0000092b8000597500008408fd490e6f0c) (.cut .b 0 (unpack 100
    0x000010000a958bd0010000a95801dee010000a9380310000a818bd010000a8083f00000a96801d01e) (.cut .d 0 (unpack 100
    0x00011701a00117001f4abc01a0001c4a7d01a0301a01d7aac010000a968000437010000a888f0000a898190c00010000a8580010000a838bc010000a8282200000a8680510000a768bc3b0d010000a758000004775a8d010000a46801d010000a3582200000a4882e0cd200000a9b801d) (.cut .c 0 (unpack 100
    0x03001f75a3001f75a8c01e010000ae080501a01e7aac010000add8003006175a8eb0000ad08150c010000ace80000d7010000a8b80001d75a8e1900000a8c8250c010000a8988b00000ae28) (.cut .t 3069 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x00010000c188000117000d75ac0000c188160d0000d75a01dbe010000c1680001f001d75a01ee0000bff8180d5800000c198) (.cut .t 3158 (unpack 100 0x0) (.cut .c 0 (unpack 100 0x0001c01f01a01c01a0001c01f004f75a0004f75a8c180a1d0e01a00010000c6a801ee0000c6b8180c010000c6885a00000c7080001e40000c588ec) (.cut .b 0 (unpack 100
    0x00010000c74800010000c728b0000c738150d000117000d75aca01d120e010000c7084400000c758) (unpack 100 0x3010000c8b83001a40000c8b8ec00001c4f7a01cdd01a0001c010000c8880000357001775accf0000c888190d2b0a300e010000c868000357001775a51a051a4d01a0001d4a7e2100000c8882d0c010000c838)))))))))) (unpack 100 0x0)) (.cut .t 3288
    (unpack 100 0x0) (.cut .t 0 (.cut .b 0 (.cut .d 0 (unpack 100 0x000001f400013828ed010001381803100013418bd0100013408320000138680010000fc68bd00002f7001375acd010000f37801d010000f1082600000f39801d350b) (unpack 100
    0x00001d01f01000139380301000138f8b00013908150d001a0004975000138a8fd150e0100013898000001f400013498ee110000134e81d0d0100013488780000139480002b7010000fce801e010000fcb81c00000fcf8280db00b)) (.cut .d 0 (.cut .a 0 (.cut .c 0 (unpack 100
    0x0001f01c31a031a4c010000fd7801c010000fd1801c010000fb380010000f248bc010000f2384b00000fd98) (.cut .t 5027 (.cut .t 4688 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x00047701000128f8001000128c8bd01000128b80002b7500012518fd37000012908) (.cut .t 4901 (unpack 100 0x0) (.cut .c 0 (unpack 100
    0x0001f01c01000135d801c01000135b80000d7500013528fc0100013518390000135e80001f7500013268fc) (unpack 100 0x0011731a0011731a8c002f75a01c0100013a080001c01f01c01000139e80001375a8c1e0a230d01000139c80000d731a010001396801d15000013988210c010001393800010001368805100013668bd0100013658220000136982e0c))))) (unpack 100
    0x0))) (unpack 100 0x0001c0100013618ed)) (unpack 100 0x0000001f01000136f801e110000137081d0c01000136982c0d310b))) (.cut .b 0 (unpack 100 0x05010001b4d80010001b468bd03010001b428b0001b43801d180e010001b3b8000010001abe8bee0001ac88180d010001abd86400001b4e80001e0100014788e000147e8180d01b01e) (.cut .d 0 (.cut .a 0
    (unpack 100 0x0) (.cut .c 0 (unpack 100 0x0001c01f01c01000148e80006d75a8c01000148c803100014828bc01000148180001000144f8b00014508150c01c5b0000148f8) (.cut .t 7019 (.cut .t 6377 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x000001d7500019588fd0100019578000137500018ea8fd2d0000195e8) (.cut .t 6776 (unpack 100 0x0)
    (.cut .c 0 (unpack 100 0x00001c01c01caf51a01c010001ae3801c010001ae0801c010001ace83700001ae5801c) (unpack 100
    0x0501a4d501a5001f4a7ddc010001b6980001f01d70001b678110c010001b66800001f4c010001b6280510001b5f8bc1e00001b6382a0d010001b5e8000137010001b54801d1200001b5581e0c010001b4d803010001afb800071750001af48fd010001af382600001afc8320c))))) (unpack 100 0x0)))) (.cut .a 0 (.cut .c 0 (unpack 100
    0x0001000149d801c01000149b800011701000149780001f4a7c18000014988240e010001495803010001490801ee00014918180c01000148b80001e0100014588e000145e8180c01c8f0000149e8) (.cut .t 7046 (.cut .t 6391 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x0001f01d0100019758001000196e8bd00001f4d01000196b8110000196c801d200e01000196580000100018f88bee00019008180d68000019768) (.cut .t 6791 (unpack 100 0x0) (.cut .c 0 (unpack 100
    0x00010001afd80003b750001afa8fc010001af9800071701a0071701a8c010001af280510001af08bc2900001af48350e010001aef80001e40001ae88ec010001ade88300001afe8000617010001a9180010001a888be1c00001a928280c) (.cut .b 0 (unpack 100 0x00010001b1580010001b0e8bd03010001b0a8b0001b0b801d180e010001b0383e00001b168) (.cut .t 7005
    (unpack 100 0x0) (.cut .b 0 (unpack 100 0x0301a301a4d010001b6e8000537010001b678f0001b688190d03010001b648b0001b65801d180e4d00001b708) (unpack 100
    0x00001e01f7dac010001b8580310001b828bc010001b81800010001b7d801ce0001b7e8180d010001b7980001d01c01c01f01d31a001775a03001775a3001775a8d1200001b7b81e0c01a0310001b778bc010001b768000137010001b7280001f40001b6f8ec1f00001b7382b0d8500001b7c8910e010001b6e8)))))))) (unpack 100 0x0))) (.cut .c 0 (unpack 100
    0x000a3751a00a3751a8c010001d5d801c010001d59800001c01c7f31a031a4c010001d50801c2000001d5282c0e010001d4d80001e40001d458ec010001d388000001f40001cd38ee1100001cde81d0c010001cd280001e01f31a010001b06801e1700001b088230c010001afd8d900001d5f8) (.cut .t 10000 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x000001f4a7d010002846800100028368bd00029701000282f8f000283080000d75000281f8fd2a0e01000281e80001f010002726801e110000272781d0d7a000028488) (.cut .t 11016 (unpack 100 0x0) (.cut .c 0 (unpack 100
    0x0351a01a00001e4f70002c418110c010002c4080010002c388bc010002c37800013751a01c010002c25801c1800002c278240e010002c1b8000010002bed8bee0002c088180c010002bec89500002c4480001e40002b238ec) (.cut .b 0 (unpack 100
    0x000977000d75a01d010002c8180010002c6e8bd03010002c658b0002c6680009d750002c518fd260e010002c5085a00002c838) (.cut .t 11587 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x000001d4e7f01a01d010002d768000137010002d608f0002d618190d0000d7010002d588f0002d5980001f40002d448ed290e6400002d788) (.cut .t 11637 (unpack 100 0x0)
    (.cut .d 0 (unpack 100 0x00351a4c351a01c7d01a0006b701a006b7001f4abd150a1a0c010002d948000497010002d8b8001a4d1500002d8c8210c010002d89803010002d8080001f75a8c010002d7e800013750002d768fc3000002d8183c0daa00002d988) (unpack 100
    0x0351a4d010002db48000117010002db380011700497001375ac0002db381a0d2d00002db48390c010002db180003b750002da98fc010002da8800001f4c010002d9f800001e4f7aac010002d9d801c2a00002da08360d010002d938)))))))))))))))))))))) (unpack 100 0x0))))))), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_17_2 : Covered 5 17 ⟨⟨9,11⟩,⟨5,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨63,68⟩,⟨111,0⟩⟩ :=
  bisect .s 65 node_17_0 node_17_1

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_17_3 : Covered 5 17 ⟨⟨9,11⟩,⟨4,4⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨63,68⟩,⟨111,0⟩⟩ := by
  refine ⟨(.cut .s 0 (.cut .t 161 (.cut .s 0 (unpack 100 0x001f01a001a4d00001d4f7a01ddb0001d01f7a01d01b100e00001a4d7b001a001a4d001a01d7b130e210a01000009d8005301a4000009a8ed001a01d7e1a0000009b8260b010000098800000d701000008d8fb000d701000008d80001175a8b190e01a05100000898bb3f0000008e84b0d0100000888) (.cut .s 0 (.cut .t 158
    (.cut .t 134 (unpack 100 0x0) (.cut .c 0 (unpack 100 0x00011701a00117001f4abb01e0051a051a4baeda01000008880301a01e700000888110b460000008c8) (unpack 100
    0x001000009d800013701a8000009d8120d00013701a8000009d801d150b01a0001000009b80531a4000009b8ed0531a4000009b801d110b300000009c83c0e01a000001a400000978ed001a001a4dae1d000000988290b0100000958))) (unpack 100 0x0)) (unpack 100 0x000d6))) (unpack 100 0x0)) (.cut .t 144 (.cut .s 0 (unpack 100
    0x001f31a01d01b01e00000d7001775acdfb0000d7001775acd000d7001775a000d7001775acd1a0b2d0e430a01a0001000008a80001f51a7000008a8110d051a01d7e290000008b8350b010000088800000d701a8b000d701a01bbe01000007e8003001f4a7eaadb310000008083d0d01000007b8) (unpack 100
    0x00301a4d301a01d7b301a01d01bae01a01a00001d4f31a01d001175a0001175a8e1e0a230b01000008280001a01b01a00001f4b7aae01a0501a01e7aab01000007682f0000007b83b0d92000000888419)) (unpack 100 0x0))), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_17_4 : Covered 5 17 ⟨⟨9,11⟩,⟨4,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨63,68⟩,⟨111,0⟩⟩ :=
  bisect .b 4 node_17_3 branch_17_2

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_17_5 : Covered 5 17 ⟨⟨9,11⟩,⟨4,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨63,68⟩,⟨55,110⟩⟩ := by
  refine ⟨(unpack 100 0x0), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_17_6 : Covered 5 17 ⟨⟨9,11⟩,⟨4,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨63,68⟩,⟨55,0⟩⟩ :=
  bisect .t 110 node_17_5 branch_17_4

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_17_7 : Covered 5 17 ⟨⟨9,11⟩,⟨5,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨69,71⟩,⟨249,5035⟩⟩ := by
  refine ⟨(.cut .s 0 (unpack 100 0x2) (.cut .s 0 (.cut .t 2382 (.cut .b 0 (.cut .t 537 (.cut .t 337 (unpack 100 0x0) (.cut .c 0 (unpack 100 0x00001a4e001a000137500001678fe150b0100001668000001f7500001528fe120000015881e0b4c000001768) (.cut .t 456 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x00030100001d38b00001d48150d0001d01f001175a01d0100001d181b0a01d230e41000001de8) (unpack 100
    0x0001d4e01f01d0100002188001000020b8bd0001370100002088f0000209801d1c0e0001370100002088f0000209801d01e1f0b0000100001fd8bdee00001770100001fc8f00001fd8190d0501a5001f4a7d0100001f9817000001fb801d260e480b5d0a0100001ee8))))) (unpack 100 0x0)) (.cut .t 555 (unpack 100 0x0) (.cut .c 0 (.cut .t 814 (.cut .b 0 (unpack
    100 0x0001000029280301000027b8baee001000027b801eeb01000026680001f01000023d8001000022c8be1b0000023e8270b60000002938) (.cut .t 638 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x000001c4e01caf01c0100002ae801c0100002a980000d7010000295800100002918bc0100002908260a2b0e0010000295801eec66000002af8) (.cut .t 0 (unpack
    100 0x0) (.cut .t 0 (unpack 100 0x000001c01f01a0001f4a7c0100002e8800100002e48bc0100002e3834000002ea8400e450b000100002e98be00100002e8801eeb1e0c) (unpack 100
    0x002b701000032d8002b7001e01f51aa000032d8180c01000032b801c0100003268000257001775a01c01000030980000d70100003048f00003058190c360000030b8420e0001c0100003088050100003028b00003038150c2700000309801e360b00001e4f01000030881100000309801e01b230c)))))) (unpack 100 0x0)) (.cut .t 965 (unpack 100 0x0) (.cut .b 0 (.cut
    .t 1413 (.cut .a 0 (unpack 100 0x0001d01000042b80001e01f01a0100003f9814000003fb8200d0001d0100003f08e00003f3801d1b0e510000042e8) (.cut .t 1153 (unpack 100 0x0) (.cut .t 0 (unpack 100 0x00050100004d18b00004d28150d1a0e00001f01e001f75a0100004ce818000004d08240d0001d0100004c08e00004c5801d1b0e480b) (unpack 100
    0x300001f4d7eaa01000058380001f01e7000057f8110d01000057e8001000052b8bd0301a01000051e80001f4000051b8ed01000051a82800000520801d370e0301000051b800001f4e700005178110d01000051682a0000051c801d01e3c0b)))) (unpack 100 0x0)) (.cut .t 1241 (unpack 100 0x0) (.cut .a 0 (.cut .t 1549 (.cut .t 0 (unpack 100
    0x000001d7010000538801c010000535801c010000525829000005398350d3a0e000100005338bd0001f01d31a01000052680001f400005238ed01000052282e00000528801d3d0e4f0c) (.cut .b 0 (unpack 100 0x00001f4d001f01d7e01000058d80002f7500005888fd0100005878350000058e801d01e) (.cut .d 0 (unpack 100
    0x05003575a5003575a8c010000592803001375a01000058e8120000059081e0c0001000058d8ba01c110d01000058980501000057c80003b7500005788fd0100005778260000057d8320c9300000594801d) (.cut .c 0 (unpack 100 0x0301a3001e4a7c0100005a080001e4000059e8ec01000059d80001f01e001175ae000058b8180c010000589857000005a28) (unpack 100
    0x0025701a0025700001d4c7f001c01f7d130a1c0e31a031a4c01000060a8030100006068b00006078150c00001c01f7e01a00001f4e7aac0100006048230a01c2b0d01000060080000d70100005f0800000d75a0000d75a8e12000005eb81e0d31000005f183d0c0100005e98))))) (unpack 100 0x0)) (.cut .t 1572 (unpack 100 0x0) (.cut .t 0 (.cut .b 0 (unpack 100
    0x005010000757801d01000074e81800000758800100006be8bd310e0001f01d01e31a01000074f80001d7500007478fd0100007468320000075180001a001a4e0100006b6814000006b88200d030100006a3801d01000069b818000006a48000117500006258fd350e9b0b) (.cut .a 0 (.cut .d 0 (.cut .c 0 (unpack 100
    0x0000d701a000d701a8c0100006bf803100006ba8bc0100006b980001f400006a08ec01000069f84d000006c18) (unpack 100
    0x0001f01c002575a0002575a8d01a03001775a3001775a8d120a170c01000075980001f70100007538f00007548190c0004f701a01c010000750815000007528001000074a8bc2e0d01000074980501a5001f4a7d01000073380001f4000072b8ed27000007358330c01000072a8da0000075d8)) (unpack 100 0x00031000074c8bc01000074b8180d)) (unpack 100
    0x0000000d7500007538fc01000075281c0d210e))) (.cut .b 0 (unpack 100 0x00001d4e01000082d8000497500008228fd01000082182c0000082e800100007708bd01e01b) (.cut .a 0 (.cut .d 0 (unpack 100 0x0) (.cut .c 0 (unpack 100 0x00001f01c001175aee001775a0001775a8c01000077280001a001a4e01000076b8140a190c01c4c000007758) (.cut .t
    2100 (.cut .t 2037 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x0001f01a001a4d001a01d7e010000800800100007f68bd2d000008028) (unpack 100
    0x001f01c01a00001f4c7aad001175a00001d01c7f01c001175a0001175a8d1e0000083382a0e010000831800001f4d01ea00008318140c01000083080001170100008288f00008298190c00029701a01e01a0031a031a4eaadc0100008248270a0001a001a4ea000081e8140c440d01000081c8))) (unpack 100 0x0)))) (.cut .d 0 (.cut .c 0 (unpack 100
    0x0301a51a051a4c01000077a8000117500007748fc010000773801c350000077d8) (unpack 100 0x0501a5001c4a7d01a0301a01d7aac01000083980001d01f001175a01d01000083181b000008338270c0001c01000082e8e0000830801c1b0d01000082680001f31a01d010000809803100007ff8bd210000080b82d0c0100007fe8b50000083d8)) (.cut .c 0 (unpack 100
    0x00017701000085b80017700477000d75ac000085b81a0e01000085980001e400008598ec010000858803100008518bc0100008508000297500008288fc0100008278830000085c8) (.cut .t 2302 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x00001a001a4dae01000090c800003575a01eb00009008150d300000090e8) (.cut .t 2352 (unpack 100 0x0) (.cut .c 0
    (unpack 100 0x00013701000093d80001a001a4eaadc01000093a8280000093e803100009318bc) (.cut .b 0 (unpack 100 0x0001d01000094080000537000d75acdf00009408190e01000093e835000009418) (unpack 100
    0x0001f01c01000094d8110d000004f75a8cb000094d80001c01f004f75a0004f75a8c180000094d8240d3d0e01a0004f701000094b8004f7001f51a7000094b8150d004f7001d01f51aa000094b801d1b0e470000094c8530c0100009498))))))))))))))))))) (unpack 100 0x0)) (.cut .t 1352 (.cut .b 0 (.cut .t 458 (.cut .c 0 (unpack 100
    0x0000100001488be000100001478b0000148803100001428be220b01000014180001e400001368eb0100001318580000014e8) (.cut .t 398 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x00001d01e7f01d01000019e8050100001968b00001978150d001a01d7e390000019f8) (unpack 100
    0x001f01d0100001c9800100001c08bd000297001775a00297001775acd0100001be824000001c0801d330e00100001be801d01e110b0000100001b68bdee00001f70100001b58f00001b68190d0501a501a4d0100001b3814000001b5801d230e450b5a0a0100001ab8)))) (unpack 100 0x0)) (.cut .t 472 (unpack 100 0x0) (.cut .c 0 (.cut .t 646 (.cut .b 0 (unpack
    100 0x000001f0100002108e00002118180e0301000020f8ba01e110b01000020183c0000022080001170100001e4801e12000001e581e0b) (.cut .a 0 (unpack 100 0x00001e01f01aac01a05100002308bc01000022f800031a4c01a0000d7500002208fc01000021f825000002238310e0010000221805100002128be180c010000211882000002338) (.cut .t 582 (unpack 100
    0x0) (.cut .t 0 (unpack 100 0x0000001f731a8c01000025980000d7500002578fc0100002568300000025b83c0e410b00001f701000025a8f000025b8190e0002570100002588f0000259805100002478be260b480c) (unpack 100
    0x0001c4f002975a0002975a8c010000284801c01000028080001000026f80000d75000026c8fc01000026b826000002708320e0001e01c01f01c01000026e8051000026a8bc01a270000026f801e360b001000026e801e01b110c))))) (unpack 100 0x0)) (.cut .t 738 (unpack 100 0x0) (.cut .b 0 (.cut .t 973 (.cut .a 0 (unpack 100
    0x00029701000031d80001d75a8d01000031b800100003008bd0000d70100002fd80002f75a8d0100002fb823000002fe80002f7500002e38fd400e740000031e8) (unpack 100
    0x005100003ca8bd0100003c9800100003a18bd000001f4a7d01000039b8140000039e801d230e00001d01e7f0100003998031a4d0100003978240000039a801d01e360b000001f0100003768e00003778180d1d0e000100003738bd0001d01000036e8e00003708001000034d8bd250e370b5d0a01000034c8)) (unpack 100 0x0)) (.cut .t 890 (unpack 100 0x0) (.cut .a 0
    (.cut .t 1036 (.cut .t 0 (unpack 100 0x000000d731a01a01c0100003a8801c0100003a0825000003ab8310d360e000100003a68bd0001d01f0100003a180003b75a8d01000039f825000003a280001f4000037b8ed410e530c) (.cut .b 0 (unpack 100 0x0001370100003d0801d0100003ce81c000003d1801d01e) (.cut .d 0 (unpack 100
    0x030100003d680000d70100003d48f00003d58190c00001f4c0100003d38110a01c190d0100003d18030100003cb80001f400003c98ed0100003c8825000003cc8310c84000003d7801d) (unpack 100
    0x000d751a01000040a800001e4f0100004088110a160c0010000408801ced010000406800017751a01a03100003fd8bd18000004008240c0100003fc80301a301a4c01a01c0100003d8803100003d08bc0100003cf831000003db83d0d)))) (unpack 100 0x0)) (.cut .t 1048 (unpack 100 0x0) (.cut .t 0 (.cut .b 0 (unpack 100
    0x00001d0100004968e00004998001000045b8bd250e0001d01e01f01000049380000d7500004908fd01000048f82f0000049480001770100004558f00004568190d0001d01000044d8e000045080001f7500004198fd290e850b) (.cut .a 0 (.cut .d 0 (unpack 100
    0x0001a001d01f01aac010000499800100004988bc0501a5001f4a7c01a10000004988000357500004958fc2d0d010000494800000137500004888fd120000048b81e0c01000048788e0000049b80003b7003575a003b7003575acc01a01c010000459801c01000044e8370000045d8430d) (unpack 100 0x00000297500004918fc01000049081c0d)) (unpack 100
    0x00005100004988bc0100004978180d1d0e))) (.cut .b 0 (unpack 100 0x0000001f4e700004e28110d0100004e1820000004e680001000049f8b00004a08150d01e01b) (.cut .a 0 (unpack 100
    0x003001175a8c0100004e680002570100004e48f00004e58190c00025731a01c0100004e3815000004e5801c240d0100004e080005100004d28bde00004d68180c0100004d188a000004e8800001f01e7c0100004a08051000049e8bc01c24000004a18300d01e) (.cut .d 0 (unpack 100
    0x0531a531a4c0100004ee80001d70100004eb8f00004ec8190c0001a001a4c01ada03100004e88bc1d0d0100004e7800001d4f0100004dd80001f400004d98ed21000004de82d0c0100004d8897000004f08000117002975a00117002975acc01a01c0100004a5801c2d000004a88390d) (.cut .c 0 (unpack 100
    0x0001370100004f6803100004f38bc0100004f28000257500004e58fc0100004e4841000004f78) (unpack 100
    0x5002575a5002575a8c010000546800001f4d01e000d75a01000054381b000005458270c0001f701a001f701a8c01000054181c0a0004770001f4e7ae00005408180c3d0d01000053e800013701000053380000d75000052f8fd200000053482c0c01000052e8)))))))))))))) (unpack 100 0x0)))), ?_⟩
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_17_8 : Covered 5 17 ⟨⟨9,11⟩,⟨5,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨72,75⟩,⟨249,5035⟩⟩ := by
  refine ⟨(.cut .s 0 (.cut .s 0 (.cut .t 1187 (.cut .b 0 (.cut .t 438 (.cut .c 0 (unpack 100 0x0001000014280001000013d8b000013e8150e001a01e7b01000013880001e4000012d8eb010000128851000001438) (.cut .t 382 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0001000018d8001a4d030100001858ba0001f4000017f8ed1e0e330000018e8) (unpack 100
    0x001f70100001b58000100001ac8b00001ad8150d0001f01d0100001ab811000001ac801d200e0301a301a4d01ad00001ab801d01e1d0b0000100001a38bdee0000100001a18b00001a28150d00001f4d0100001a0811000001a1801d200e3e0b530a0100001998)))) (unpack 100 0x0)) (.cut .t 450 (unpack 100 0x0) (.cut .c 0 (.cut .t 605 (.cut .b 0 (unpack 100
    0x0000100001f68be000100001f48ba01e110b0100001e882d0000020380001f0100001cd80001f400001c38ee1e000001ce82a0b) (.cut .a 0 (unpack 100 0x0001c01f01a01c01000021380001f400002118ec01000021080001d7010000205800100002038bc010000202826000002068320e030100002048ba0001f400001f78ee1e0c0100001f6893000002158) (.cut .t 550
    (unpack 100 0x0) (.cut .t 0 (unpack 100 0x0000001a4c01a0000d7500002358fc010000234825000002388310e360b0000100002378b00002388150e0010000236801eeb2a0c) (unpack 100
    0x0001f4c01000025c8000257500002598fc010000258800001c4f001f75a0001f75a8c010000249805100002478bc0100002468390000024b8450e0000d701000024880002570100002458f00002468190c2c00000249801e3b0b0010000248801e01b110c))))) (unpack 100 0x0)) (.cut .t 686 (unpack 100 0x0) (.cut .b 0 (.cut .t 884 (.cut .a 0 (unpack 100
    0x005001f75a8d0100002de8000100002c78b00002c88150d00001a4d0100002c48110a01d190e4b000002e08) (.cut .t 776 (unpack 100 0x0) (.cut .t 0 (unpack 100 0x00001000032d8bdee0000100003288b00003298150d0000d701a000d7001f4abd01000032581f0000032780001f400003098ed3b0e590b) (unpack 100
    0x001f7010000373801d010000371800100003508bd00013701000034d80001f4a7d01000034b8220000034e801d310e003001775a8d01000034781500000349801d01e270b)))) (unpack 100 0x0)) (.cut .t 816 (unpack 100 0x0) (.cut .a 0 (.cut .t 936 (.cut .t 0 (unpack 100
    0x000001c010000356801c01000035081b000003588270d2c0e00001770100003538f00003548190d0001d01f0100003508051a4d01000034e82100000351801d300e520c) (.cut .b 0 (unpack 100 0x00001d01e7f010000377800001e4f7aad01000037582a00000378801d01e) (.cut .d 0 (unpack 100
    0x00011701000037c800001d4f01000037a8110000037b81d0c0000d7002f75aca01c120d01000037880001f7010000373800100003718bd010000370826000003748320c860000037d801d) (unpack 100
    0x0001d4e001d01c01c01d01e100f01c51a001f75a0001f75a8c01a000100003a48031a4c110a160d0100003a2800017701000039d8001000039b8bd1c0000039e8280c01000039a800001e4f01c01a31a031a4c01000037d801c01000037682d000003808390d)))) (unpack 100 0x0)) (.cut .t 947 (unpack 100 0x0) (.cut .t 0 (.cut .b 0 (unpack 100
    0x00001f01000041a800100004188bd0100004178250000041b800100003e88bd3e0e00010000414801d01000041181800000415800100003e38bd0003d70100003df801d0100003dd81c000003e0801d2b0e600b) (.cut .a 0 (unpack 100
    0x0003b701000041d801c01000041381c0d00001d4f01c01000041b80001f70100004188fa120c0001f70100004188fa01c150d01000041680002f731a01a001000040d8bd18000004108240c01000040c87f0000041c80000d751a000d751a8c0100003e7801c0100003de829000003e98350dc40e) (unpack 100 0x0000001f7500004198fc01000041881c0d210e))) (.cut .b 0
    (unpack 100 0x0000100004538bd0100004528180000045680002575000041f8fd01e01b) (.cut .a 0 (unpack 100 0x0002b751a002b751a8c01000045680001770100004558f00004568190c00001e4f01a00001e4f7aac01a1900000455801c280d01000045180001d400004498ec010000446889000004588000117002575a00117002575acc01c01c200000042082c0d01e) (.cut
    .d 0 (unpack 100 0x0000035701000045b8f000045c8190c0002f7002575a002f7002575acc01a1d0a01c250d01000045880001d400004508ec01000044d86b0000045e803010000425801c010000423801c1b000004268270d) (.cut .c 0 (unpack 100 0x0501a501a4c31a01c010000460800100004558bc010000454831000004638) (unpack 100
    0x003d700001d4e7faa003d7001d01e01faa110c0100004a180001d01e01f001775a01000049e81b000004a08270c001000049e801ced01000049b800017700001d4e7faa01000049180001d75000048f8fd2c000004938380c01000048e8)))))))))))))) (unpack 100 0x0)) (.cut .t 874 (.cut .b 0 (.cut .t 386 (.cut .c 0 (unpack 100
    0x00001a4e000100001208ba0001d75000011e8fe1f0b01000011d8000117010000113801e120000011481e0b010000110860000001268) (.cut .t 343 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0001f701000016280000d701000015d8f000015e8190d001a0001f400001588ed140e44000001638) (unpack 100
    0x001d0100001818001000017b8bd00001f4d01000017a8110000017b801d200e030100001798b000017a801d01e1b0b00000100001748b00001758150d1a0e000100001738bd030100001728b0000173801d180e2a0b4d0a01000016d8)))) (unpack 100 0x0)) (.cut .t 397 (unpack 100 0x0) (.cut .c 0 (.cut .t 512 (.cut .b 0 (unpack 100
    0x00050100001b48b00001b58150e0001770100001b28fa01e150b0100001a983d000001be80001e400001958eb) (.cut .a 0 (unpack 100 0x00001c4e01c01f01a0001f4a7c001175a01c0100001c880001c0100001be8ea110e00100001be801eec0100001b585c000001cb8) (.cut .t 472 (unpack 100 0x0) (.cut .t 0 (unpack 100
    0x000001f01c0100001e5803100001e38bc0100001e2828000001e68340e390b000100001e58be00100001e3801eeb1e0c) (unpack 100 0x00117001375a00117001375acc01a01c0100001fd800001f4c0100001f2801c0100001f081e000001f382a0e000001e4c7f01c0100001f08001a4c1d000001f1801e2c0b0001f0100001f08e00001f1801e01b1e0c))))) (unpack 100 0x0))
    (.cut .t 569 (unpack 100 0x0) (.cut .b 0 (.cut .t 698 (.cut .a 0 (unpack 100 0x0001f731a01d010000259800100002498bd0000d70100002488f0000249801d1c0e420000025b8) (unpack 100
    0x001d01e01f01a01d0100002b8800100002a38bd00011701a01d0100002a1815000002a3801d240e0001f51a01d01000029e814000002a0801d01e260b00001000028e8bdee00301000028a8b000028b8150d0001d01f01a01d0100002888170000028a801d260e440b590a0100002768)) (unpack 100 0x0)) (.cut .t 655 (unpack 100 0x0) (.cut .a 0 (.cut .t 729 (.cut
    .t 0 (unpack 100 0x000001c0100002a880001f400002a58ec0100002a4828000002a98340d390e0000100002a58b00002a68150d000002b75a8d0100002a3815000002a58000177500002908fd320e500c) (.cut .b 0 (unpack 100 0x05002575a002b75a0002b75a8d0100002ba823000002bd801d01e) (.cut .d 0 (unpack 100
    0x000013731a8c0013731a01cbd0100002be80002b701a01d0100002b9815000002bb8210c47000002c0801d) (unpack 100 0x30100002d8830100002d88bc30100002d8800001e4f7aac170d0100002d68050100002d380001f4a7d14000002d48200c0100002d1800001e01c7f01c0100002c0801c0100002bb824000002c18300d)))) (unpack 100 0x0)) (.cut .t 737 (unpack
    100 0x0) (.cut .t 0 (.cut .b 0 (unpack 100 0x0001f01000031f80002975a8d01000031d8030100003018b00003028150d3b0e00013751a000d75a0000d75a8d0100003188230000031b80000d70100002fd8f00002fe8190d0001d0100002fb8e00002fd801d1b0e6b0b) (unpack 100
    0x00001c01000031e8ed110e000001e4f7c01000031f801c0100003198210d001000031f80002975a8c0002975a01cbd01000031d800001a4d700003188110c0100003168050100003028001a4c01000030080002f7500002fc8fc0100002fb836000003038420d910ebb0b)) (.cut .b 0 (unpack 100 0x0001d01000033e8e0000340801d01e01b) (.cut .a 0 (unpack 100
    0x000357010000340800357001d01e01f01ad000034081b0c51000033e80001f01c51a051a4c100a150d01000033d8000137010000338800001e4f7aad1b000003398270c0100003368900000034180001f7500003218fd01e) (.cut .d 0 (unpack 100
    0x0301000034583002b70100003448f00003458190c3002b70001f4c7a000d75a150000034580000d7500003438fc320d0100003428005001f4a7da000033e8140c01000033c88a0000034680001a001a4c010000324801c17000003268230d) (unpack 100
    0x001170100003698001a4c000001e4f7c31ada01c130d010000366800011701000036080002975a8d19000003618250c01000035e80002f731a002f731a8c010000345800001e4f7000033f8110c01000033e83b000003478470d))))))))))))) (unpack 100 0x0))) (.cut .t 747 (.cut .b 0 (.cut .t 360 (.cut .c 0 (.cut .s 0 (unpack 100
    0x000001f0100001128e00001138180e0010000111801eeb01000010e800010000105800100001028be0100001018220a270b62000001168) (unpack 100 0x0001f01000010e8001a4e00011701000010a8fa0001f400001088ee220b0100001078030100000fe80000d70100000fc8f00000fd8190e28000000ff8340b7c0000010f8)) (.cut .s 0 (.cut .t 321 (unpack 100 0x0)
    (.cut .a 0 (unpack 100 0x0001f01d001d75a01000014b8000100001468baed00001f4d0100001468110a03100001428bd230e4f0000014d8) (unpack 100
    0x3001375a0100001668000100001608b00001618150d00001f4d01000016081100000161801d200e0001a40000160801d01e140b00001000015b8bdee0000100001598b000015a8150d00001f4d0100001598110000015a801d200e3e0b530a0100001558))) (.cut .t 347 (.cut .t 312 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x0301000014180001f01d01000013d8110000013e81d0e0001f01000013d8e000013e801e1b0d4b000001428) (unpack 100 0x0000100001558baee001a01e7d000100001548b0000155801e01d1b0b0000100001508beed00000d701a01000014e8120000015081e0e0000d701000014f8f000015080001175000014a8fe2a0d510b660a01a))) (unpack 100 0x0)))) (unpack 100
    0x0)) (.cut .t 350 (unpack 100 0x0) (.cut .c 0 (.cut .s 0 (.cut .t 465 (.cut .b 0 (unpack 100 0x0001770100001998000100001918b00001928150e050100001908ba03100001898be1b0b0100001888000117010000177801e01000017081c000001788280b7d0000019a8) (.cut .t 403 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x000100001a48051a4c0100001a2800001f4c01000019c8001a4c01000019a8210000019d82d0e0001000019a8b000019b801e180c68000001a58) (.cut .t 0 (unpack 100 0x0) (.cut .t 0 (unpack 100 0x0000001c4f01c0100001bb801c0100001b9821000001bc82d0e320b00001f0100001bb8e00001bc8180e00100001b9801eeb2d0c) (unpack 100
    0x0001f4c0100001d080002575a8c0100001ce80001d701a001d7001f4abc000d75a01c0100001c58290a2e0e0000d70100001c58001a4c15000001c6801e240b0000d70100001c58f00001c6801e01b1f0c)))))) (unpack 100 0x0)) (.cut .t 446 (.cut .b 0 (unpack 100
    0x0001000018a80001f70100001838f00001848190e0001f0100001818e0000182801e1b0b01000017b80001000016980000d70100001648f00001658190e280000016a8340b890000018b8) (.cut .t 388 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x0301000019480001175a8c01000019280001f01c01000018d801c01000018b81e0000018e82a0e0001f01000018b8ea0001f400001858ee210c72000001958) (.cut .t 0 (unpack 100 0x0) (.cut .t 0 (unpack 100 0x000001f01c01a01c0100001a8817000001aa8230e280b000100001a98be00100001a8803100001a08be180b2a0c) (unpack 100
    0x30100001bd801c0100001bb8050100001b4803100001b28bc01a1b000001b58270e00017731a0017731a8c0100001b18001a4c22000001b3801e310b0001770100001b28f00001b3801e01b1f0c)))))) (unpack 100 0x0))) (.cut .s 0 (.cut .t 512 (unpack 100 0x0) (.cut .b 0 (.cut .t 615 (.cut .a 0 (unpack 100
    0x0001f31a031a4d01000021a8001a4d00001f4d01000020d8110a000297500002018fd270e480000021c8) (.cut .t 561 (unpack 100 0x0) (unpack 100
    0x001d01e01f31a031a4d01000026580001f0100002558e00002568180d0001f01a0001f4a7d01000025481a00000256801d290e000177001175a00177001175acd01000025082400000252801d01e360b0000100002458bdee000100002418bd050100002408b000024180001f400002328ed250e370b4c0a))) (unpack 100 0x0)) (.cut .t 582 (unpack 100 0x0) (.cut .a 0
    (.cut .t 640 (.cut .t 0 (unpack 100 0x000001f731a01c010000259801c0100002568220000025b82e0d330e00000d70100002568f00002578190d0000d70100002568f0000257801d1c0e3e0c) (.cut .b 0 (unpack 100 0x00001f4d01000026781100000268801d01e) (.cut .d 0 (unpack 100
    0x000117000d75a01c01a000017751a8cbaed0100002698000001f4a7d010000266814000002688200c500000026d801d) (unpack 100 0x3000001d4e7cafda01c01a00001e01f7caadd01000027d800001d4e01f01a01a001a4d160000027b8220c0100002788000117000d75a01c01000026b800100002688bc260000026d8320d)))) (unpack 100 0x0)) (.cut .t 646 (unpack
    100 0x0) (.cut .t 0 (.cut .b 0 (unpack 100 0x0001d0100002b38001000029e8bd1b0e00001d701a8d0100002ae815000002b080001f01000029a8e000029b8180d0001f002975a01d0100002998180000029b801d270e680b) (unpack 100
    0x00001770100002b48fd120e0001770100002b4801c0100002b081c0d0001770100002b48fc00177301a400002b48001a4c180d0100002b280001d701a01db00002b08150c0100002ae80501000029e80002975000029a8fc0100002998260000029f8320d910eb60b)) (.cut .b 0 (unpack 100 0x000100002cc8001a4d0100002ca81b000002cd801d01e01b) (.cut .a 0 (unpack
    100 0x00000001d4e7f0100002cb814000002cc8200c0001c01f0100002cb811000002cc80001e01f31aaadc2c0d01a000117500002c78fc0100002c6873000002cd8000137500002b68fd000137500002b6801d120e) (.cut .d 0 (unpack 100
    0x000100002d0800100002d08bc00100002d08001a4c110d0100002ce80001f0100002cb8031a4d14000002cc8200c0100002c9865000002d180001c0100002b8801c11000002b981d0d) (unpack 100 0x00100002ea80001f01a700002ea8110c001a01c7d0100002e880001d400002e58ec0100002e380001c0100002d080001f400002cc8ec0100002cb828000002d18340d))))))))))
    (.cut .t 698 (.cut .t 489 (unpack 100 0x0) (.cut .b 0 (.cut .t 581 (.cut .a 0 (unpack 100 0x00029701000020080301a301a4d0100001f4814000001f68200e001a01e7d3c000002018) (unpack 100
    0x0031a4d010000243805000d75a5000d75a8d01000023481c000002368280e050100002358b0000236801e180d0001d0100002318e0000232801e01d1e0b0000100002268beed0050100002238b00002248150e050100002238b0000224801e180d360b4b0a0100002168)) (unpack 100 0x0)) (.cut .t 552 (unpack 100 0x0) (.cut .a 0 (.cut .t 603 (.cut .t 0 (unpack
    100 0x000001f01a001a4c01a01c01000023681d0000023a8290e2e0d00001f01d0100002368110000023781d0e0010000236801eed320c) (unpack 100
    0x001f731a01c002575a0002575a8d01a00100002568bc01000025580001f7000d75a001f7000d75acc001f7000d75a01cfd01000024880002570100002458f00002468190c520000024a85e0e0000d7010000248800100002468bc1c00000249801e2b0d0002570100002458f0000246801e01d1f0c)) (unpack 100 0x0)) (.cut .t 608 (unpack 100 0x0) (.cut .t 0 (.cut .b 0
    (unpack 100 0x0001a001a4d0100002888140e001f01000028980001770100002768f00002778190e2b0d00001e01f7d01000028581400000286800000d7001f4abd010000271818000002738240e0000d70100002728f000027380001f400002618ee290d750b) (unpack 100
    0x00001c0100002898ee110d00001a4c001a01c7d01000028880001d400002868ec0100002858340e001c010000289801c010000286800017701000027680000d7500002738fc01000027282a000002778360e550d920b)) (.cut .b 0 (unpack 100 0x0531a531a4d01000029d8140000029f801e01d01b) (.cut .a 0 (unpack 100
    0x000001c4d7e01c01f51a01c31a031a4d01000029d800029751a0029751a8d120000029a81e0c010000298855000002a08031000028b8be031000028b801eed) (.cut .c 0 (unpack 100 0x000011701a8c0100002a1801c01000029e822000002a380501000028d801ce000028e8180e) (unpack 100
    0x0001d4c01c01d01e01c01f01a01c31a031a4d0100002b780001770100002b48001a4d15000002b58210c0100002b280002b70100002a38002b70011701a800002a38160c001a01c7d0100002a18031000029e8bc01000029d853000002a485f0e)))))))))) (unpack 100 0x0)))))) (unpack 100 0x0))), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_17_9 : Covered 5 17 ⟨⟨9,11⟩,⟨5,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨69,75⟩,⟨249,5035⟩⟩ :=
  bisect .s 71 node_17_7 node_17_8

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_17_10 : Covered 5 17 ⟨⟨9,11⟩,⟨5,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨69,75⟩,⟨55,248⟩⟩ := by
  refine ⟨(unpack 100 0x0), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_17_11 : Covered 5 17 ⟨⟨9,11⟩,⟨5,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨69,75⟩,⟨55,5035⟩⟩ :=
  bisect .t 248 node_17_10 branch_17_9

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_17_12 : Covered 5 17 ⟨⟨9,11⟩,⟨4,4⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨69,75⟩,⟨55,5035⟩⟩ := by
  refine ⟨(.cut .t 134 (.cut .s 0 (.cut .t 109 (unpack 100 0x0) (.cut .s 0 (unpack 100 0x2) (.cut .s 0 (unpack 100 0x0001a001a4d001a01d7e001a01d01eab000d75a01a051000007e8bb01000007d84000000082800001a4e001a0001f4a7edb01000007480001a0001f4a7eda100b01a37000000768430d) (unpack 100
    0x0531a531a4d531a01d7e531a01d01eab00001f01a7dae0001f01a7d001a001a4dae160b270a01000007a800001f4d001d01f01dae130000007981f0b0100000788810000007e8030100000708031000006e8bb18000000718240d)))) (.cut .t 124 (.cut .t 101 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (unpack 100
    0x001d01f01a001a4d00001d4f7a01dde0001f4a01d01edb00001f01a7dae0001f01a7d001a001a4dae160b270a010000078800501a4d501a01d7e100000007881c0b010000076800001f01a7e001f01a0001f4a7e100b31a031a4b01000006d8310000007083d0d) (unpack 100
    0x0001d01e01b00001d4e7baa010000075800013701a0013701a8d0013701a00137001f4abd150e2b0a300b01000007285e0000007780051a051a4e051a01e7b01000006b800100000698bb0100000688340000006d8400d)) (.cut .c 0 (unpack 100
    0x0001f01e01b010000068800100000668bb2100000069800001e4f01e01a00001f4e7aab010000068800011701a0011701a8e01a15000000688210b480000006a85409) (unpack 100
    0x00001a4e001a01e7d001a01e01dab31a01a00001f01a7e001f01a0001f4a7e100d1e0a230b01000006e85300000073800001d4f001375a0001375a8d0001375a01dbe0001375a01d01eeb00001a4d001a001a4dae130b180a310000071803100000718bb0100000708720000007587e09)))) (unpack 100 0x0))) (unpack 100 0x0)), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_17_13 : Covered 5 17 ⟨⟨9,11⟩,⟨4,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨69,75⟩,⟨55,5035⟩⟩ :=
  bisect .b 4 node_17_12 branch_17_11

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_17_14 : Covered 5 17 ⟨⟨9,11⟩,⟨4,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨69,75⟩,⟨5036,0⟩⟩ := by
  refine ⟨(unpack 100 0x0), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_17_15 : Covered 5 17 ⟨⟨9,11⟩,⟨4,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨69,75⟩,⟨55,0⟩⟩ :=
  bisect .t 5035 branch_17_13 node_17_14

set_option maxHeartbeats 600000 in
private theorem branch_17_16 : Covered 5 17 ⟨⟨9,11⟩,⟨4,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨63,75⟩,⟨55,0⟩⟩ :=
  bisect .s 68 branch_17_6 branch_17_15

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_17_17 : Covered 5 17 ⟨⟨9,11⟩,⟨4,0⟩,⟨2,2⟩,⟨2,0⟩,⟨2,0⟩,⟨63,75⟩,⟨55,0⟩⟩ := by
  refine ⟨(.cut .s 0 (.cut .t 78 (.cut .b 0 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (unpack 100 0x00001f4b7c001b01c7e01000004d800011731a8000004d8120b01a00011731a01a0001e01a7aab170000004d8230c01a000001f4b7e31a031a4b130000004681f0c0100000448) (unpack 100
    0x0000d60011731a01a00117301000004b8b000004c8190b000001f4b7e01ada0001f01e7000004a8110b250c01000004980001f01b01e01000004580301a400000458eb01a27000000468330c92090100000418a50000004d8)) (.cut .t 73 (.cut .s 0 (unpack 100
    0x00001c4f7b001b4c0001c01c7f01b01c100e01000004880001a400000488eb000001f4b7e01ad000004880001f01e7aab230c010000046801100000428bc1100000408) (unpack 100 0x00001c4f001c01f7b001c01f01bae001f01b01eac00001f4b7e0001f4b001f01b7e100c1e0a01a001a4b001a01b7c010000045841901100000408419ec11000003f883000000488)) (unpack
    100 0x0)))) (unpack 100 0x0)) (unpack 100 0x01101100000468b9219110901c19000000478)), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_17_18 : Covered 5 17 ⟨⟨9,11⟩,⟨4,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨63,75⟩,⟨55,0⟩⟩ :=
  bisect .c 2 node_17_17 branch_17_16

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_17_19 : Covered 5 17 ⟨⟨9,11⟩,⟨4,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨63,75⟩,⟨27,54⟩⟩ := by
  refine ⟨(unpack 100 0x1), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_17_20 : Covered 5 17 ⟨⟨9,11⟩,⟨4,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨63,75⟩,⟨27,0⟩⟩ :=
  bisect .t 54 node_17_19 branch_17_18

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_17_21 : Covered 5 17 ⟨⟨9,11⟩,⟨4,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨76,84⟩,⟨39,617⟩⟩ := by
  refine ⟨(.cut .t 88 (unpack 100 0x0) (.cut .b 0 (.cut .s 0 (unpack 100 0x0000d60300001f4e7daa3001e01d7aab51a01a0000d701a000d7001f4abe000d7001f4a01eed250a2a0b01000006980001f000d75a0000d75a8e0000d75a01ebb01a03100000628bb320000006583e0d0100000618a30000006e8af0900116219001162198d01000006281c09d8000000708) (.cut .t 105
    (.cut .s 0 (unpack 100 0x000001e4d7b01000006580001f01e000d75a0000d75a8d18000000658240b0100000638460000006680000001f4e7aab01000005c8170000005e8230d219) (.cut .s 0 (unpack 100
    0x00000d75a001e000d75abd0001d4f01e000d75a0000d75a8d1b0b01a0001f01e31a031a4d100a150b01000006185a0000006580001f01e01b01a01a031000005b8bb01000005a8270000005e8330d) (.cut .s 0 (unpack 100
    0x0001f01e000d75a0000d75a8d0000d75a01dbb000001f4e7dabda01a000001f4e7da00000618140b01000006085900000065800001f4e01a00001f4e7aab01000005b80351a01a7000005b8110b350000005d8410d) (unpack 100
    0x0001f01e31a031a4d031a01d7b01a00137500000608000137500000608fb01000005f8450000006380351a351a4b01a00001f4e7aab190000005b8250d)))) (unpack 100 0x0))) (.cut .s 0 (.cut .t 211 (unpack 100 0x0) (.cut .s 0 (unpack 100 0x00116219001162198d0100001408000116219001162198d120000014681e0c) (.cut .b 0 (.cut .s 0 (.cut .t
    300 (.cut .c 0 (unpack 100 0x0001f0100000f08001a4e001a01e7b0100000eb8000100000e48000177500000e28fe1c000000e58280b01a56000000f18) (.cut .t 273 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x00030100001158b00001168150e0010000115801eed2a000001188) (unpack 100
    0x301000012b8050100001278baee050100001278ba01e110d0001d01f01aa0000127801e01d1a0b00300100001238b00001248150e1a0d0000100001228b00001238150e000100001228b000012380000d75000011f8fe260d440b670a01a)))) (unpack 100 0x0)) (unpack 100 0x000d6)) (.cut .s 0 (.cut .t 529 (.cut .t 306 (unpack 100 0x0) (.cut .c 0 (.cut .t
    371 (.cut .b 0 (unpack 100 0x0000100001498be001a0001f400001448ee140b010000143803010000136800100001338be18000001378240b580000014e8) (.cut .t 329 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0001a001a4c01000015480000d701000014f8f00001508190e0001000014e8ba0001175000014a8fe1f0c54000001568) (.cut .t 350 (unpack 100
    0x0) (.cut .t 0 (unpack 100 0x000001170100001658031a4c01000016381f0000016682b0e300b000100001658be001a01e7b170c) (unpack 100 0x3000d75a001375a0001375a8c010000170800025701000016c80001d701000016a8f000016b8190c2c0a310e0001d701000016a80001775a8c190000016b801e280b0001d701000016a8f000016b801e01b1f0c)))))) (unpack
    100 0x0)) (.cut .t 400 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x000100001ca80001370100001c18f00001c28190e00100001c1801eed000297001775a00297001775acd01a1d000001c0801e01d2f0b0000100001b88beed00001170100001b68f00001b78190e00100001b6801eed2e0b430a0100001ae80301000019f8001a4e001a01e7d1a000001a08260be6000001cb8)
    (.cut .t 441 (unpack 100 0x0) (.cut .a 0 (.cut .t 473 (.cut .t 0 (unpack 100 0x000000d70100001c5800100001c38bc0100001c2826000001c68320e370d000001f4d0100001c2811000001c381d0e0001370100001c18f00001c2801e1c0d420c) (unpack 100
    0x0001e4d01c01f01c01d31a001d75a01c0100001d680001d01c01f002575a0002575a8c01d01a03100001cd8bc01a310a360e00050100001cb8b00001cc8150c1a000001ce801e290d0351a351a4d0100001cb814000001cd801e01d260c)) (unpack 100 0x0)) (.cut .t 477 (unpack 100 0x0) (.cut .t 0 (.cut .b 0 (unpack 100
    0x030100001f580001370100001ea8f00001eb8190e280d00001f4d0100001f2811000001f3800100001e88be000100001e78b00001e8805100001de8be220d500b) (unpack 100 0x0030100001f580001d4a7c0100001f381e0e30100001f5801c0100001f380001370100001ea801c0100001e881c000001eb8280e440d6b0b)) (.cut .b 0 (unpack 100
    0x0001e01d01f002975a0002975a8d01000020082500000202801e01d01b) (.cut .a 0 (unpack 100 0x000001c4e001c01e7d01c130f01c002975a0002975a8d01a000137500001ff8fc0100001fe84a00000202800001d4c01f01c01d01c13000001f781f0e01d) (unpack 100
    0x0001f4c001e01c01f01cdd0100002108001000020e8bc01000020d80001d731a001d731a8d01000020480001f01a01daadc010000201835000002068410e03000d75a3000d75a8c01a01c010000201822000002058030100001f8801ce00001f98180e4a0d))))))))))) (unpack 100 0x0)) (unpack 100 0x000d6))))) (.cut .t 448 (.cut .t 184 (unpack 100 0x0) (.cut
    .s 0 (.cut .b 0 (.cut .s 0 (unpack 100 0x2) (.cut .t 255 (.cut .c 0 (unpack 100 0x00000100000d08b00000d18150e001a000137500000cf8fe150b0100000ce80001a001a4ea00000c98140b0100000c785f000000d38) (unpack 100
    0x30100000fe80000d75a8e0100000fc80001f0100000fb800100000f98be1b000000fc8270d0100000f8800001a4e001a01e7d10000000fb81c0b0100000f680001d01f0100000f0801e01a00001a4e7aad23000000f182f0b0100000eb8)) (unpack 100 0x0))) (.cut .s 0 (unpack 100 0x2) (.cut .t 404 (.cut .t 260 (unpack 100 0x0) (.cut .c 0 (.cut .t 304
    (.cut .b 0 (unpack 100 0x0001f0100001178000100001148b00001158150e0010000113801eeb0100001108410a0001770100001068051a4e15000001078210b) (.cut .a 0 (unpack 100 0x00001c4f51a051a4c01000011b8030100001188baee0010000118801eec0100001158440000011d8) (unpack 100
    0x03001175a8c01000012e800001c4f31a01c01000012b8170000012d8230e0001000012a800013701a8000012a8120c210000012b801e300b0001000012a8b000012b801e01b1b0c00501a01c0100001268110e160b050100001278be0010000126800100001228be180b2a0c490a0100001218))) (unpack 100 0x0)) (.cut .t 325 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x00017701000016880000d70100001648f00001658190e0010000163801eed0501a40000162801e01d140b00001000015e8beed00000d701000015d8f000015e8190e0301000015c8b000015d800100001588be220d440b590a010000157800001a4e0001f0100001488ea01e140d1f0000014e82b0bea000001698) (.cut .t 350 (unpack 100 0x0) (.cut .a 0 (.cut .t 370
    (.cut .t 0 (unpack 100 0x000001170100001658f00001668190e1e0d000100001658be0000d70100001648f00001658001000015f8be260d380c) (unpack 100 0x000d7001375a01c010000170800025701a01000016b80001d701000016a8f000016b8190c2f0a340e00001e4c01f01c01000016b80001f001775abaec270000016c801e360d0001d001775ab000016a801e01d1b0c))
    (unpack 100 0x0)) (.cut .t 373 (unpack 100 0x0) (.cut .t 0 (.cut .b 0 (unpack 100 0x0001f700001000017d8b000017e8150e1a0000018382a0d0001f01d01000018180001f01d0001f4d7a01000017b81a0000017d8260e3b00000182800000177500001768fe120000017b81e0d690b) (unpack 100
    0x00001f701a001f70001f4d7aec180e0100001828001f7010000183801c010000181800001f4c01000017d8001a4c170000017e8230e01000017b84d0d780b)) (.cut .b 0 (unpack 100 0x0001f01a001a4d010000189800001f4d700001858110e2c0000018b801d01b) (.cut .a 0 (unpack 100
    0x00001f4c01a00001f4c7aad31a031a4c010000188800001f01c7d01cd00001858170e440000018b801d) (unpack 100 0x0025701000019380001f01d7aac0100001918000001d4c7f01c01d01000018d80001f01d7aac260000018e8320e01000018b80001f01c01a01a0001e01f01aaadc0100001898003001f4a7ca00001868140e3e0000018d84a0d))))))))))) (unpack 100
    0x0)))) (.cut .b 0 (.cut .t 245 (.cut .s 0 (.cut .c 0 (unpack 100 0x0001f0100000cc8030100000ca8b00000cb8150e00100000c9801eeb0100000c880001e0100000c18e00000c38180b5d000000cd8) (unpack 100
    0x0050100000f28b00000f38150e0001f01a7a01edd0100000f0800000117001d75a001375a13000000f081f0e0001d7001375aca01e120d3a0a3f0b0100000ed80000100000e68be000100000e58b00000e6801e180d2a000000e88360b0100000e38)) (.cut .s 0 (.cut .c 0 (unpack 100
    0x0001f01a0001f4a7e01a0301a3001f4a7eda100b0100000c58003001f4a7e0100000be8140a190b4e000000c98) (unpack 100
    0x0000100000ee8be0001370100000ed8f00000ee801e1c0d0100000eb80001370100000ed8000100000ea8baee0001f0100000ea8ea01e140d37000000ee8430b0100000e8800001d4f0100000e38001a4e001a0001d7500000e08fe150d30000000e483c0b0100000df8d3000000f08)) (.cut .c 0 (unpack 100
    0x0001e01a0001f31a031a4eda100b0100000bf80001370100000ba80001175a8e19000000bb8250b4e000000c38) (unpack 100
    0x0000d70100000e7800100000e68be0001f0100000e58e00000e6801e1b0d0100000e3800000100000e28b00000e38150e00017731a8a01eed2a000000e58360b01a0001f0100000dc800001375a8abe0001f001375aba01e110d30000000dd83c0b0100000d88cc000000e88)))) (unpack 100 0x0)) (.cut .t 380 (.cut .s 0 (.cut .t 249 (unpack 100 0x0) (.cut .c 0
    (.cut .t 290 (.cut .b 0 (unpack 100 0x00013701000010b80001f400001098ee01a00010000107801eea110b0100001058410a0000d70100000fc801e12000000fd81e0b) (.cut .a 0 (unpack 100 0x00001f4c01000010f80001f01a001a4c01000010c8170000010e8230e00013701000010b8fa00100001098be1f0c010000108865000001108) (unpack 100
    0x001f01a001a4c01000012080000d701000011e8fa120e0001d701a001d701a8c120000011e801e210b0001d701a8000011e801e01b180c0000001c4f31a031a4c01a130000011a81f0e240b0000100001198b000011a8150e0010000118801eeb2a0c570a0100001168))) (unpack 100 0x0)) (.cut .t 309 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x00030100001508baee001000015080001f4000014d8ee1b0d01000014c80000d701a01000014e80501000014a8baee0001170100001498f000014a801e1c0d420000015084e0b0100001468000001e4d7f001e01f7d01000013d8050100001388baee0010000138801eed3d0000013e8490be3000001568) (.cut .t 333 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x0000d701000015d8000d730001f4d7aa000015d8180c01000015b800001f01d01aacd00001588170e010000156800001f4c01a01c0100001568000137001f75a01cf00001538190e34000001588400d0100001518000001f70100001518f00001528190e030100001508ba01e110d330000015683f0ceb0000015e8) (.cut .t 352 (unpack 100 0x0) (.cut .t 0 (unpack 100
    0x000002575a0002575a8c120e01000016c80001c4e01c01f01c01000016d80001f4a7c01000016b803001375a01cb00001688150e0100001668500d750b00000100001688bee000016d8180d00001d4f01d01000016b8001a4e1a0000016c8000117010000165801e120000016681e0d480b690c) (unpack 100
    0x001f01c01d01a31a031a4c010000179800017701a001770001f4d7aec0100001748220000017682e0e0051a01c0100001738110a0001f01c31a01cd00001708170e310d0531a000d75a0000d75a8c01a1800000174801e01d2a0b0010000173801e01d01b140c))))))))) (.cut .t 368 (.cut .t 233 (unpack 100 0x0) (.cut .s 0 (.cut .c 0 (.cut .t 284 (.cut .t 245
    (unpack 100 0x0) (.cut .b 0 (unpack 100 0x000001f0100001038e00001048180e000100001018ba0001f7500001008fe1f0b0100000ff84a000001068030100000f7801ee00000f88180b) (.cut .a 0 (unpack 100 0x00011731a01c010000109800001775a0001775a8c120a170e010000106800001a4e700001068110c0100001038590000010b8) (unpack 100
    0x501a501a4c01000011a800100001188be01a0001c01000011680001f001175a01cea110e230a280b01000011380001000011680001f0100001148e00001158180e000100001128ba01e110b3c000001178480c0100001108)))) (unpack 100 0x0)) (.cut .t 302 (unpack 100 0x0) (.cut .b 0 (.cut .t 334 (.cut .a 0 (unpack 100
    0x0001000013580001d01f0100001318110a160e0001f70100001308f0000131801e1c0d45000001368) (unpack 100 0x301000014d80001f01d0100001488110000014981d0e001a00100001448be110d0100001438000001e4d7f01d010000146800001f4d0100001428110000014381d0e030100001418ba01e110d4d000001478590b01000013e8)) (unpack 100 0x0)) (.cut .t
    324 (unpack 100 0x0) (.cut .a 0 (.cut .t 341 (.cut .t 0 (unpack 100 0x00001d75001175a01a001a4c01000014881b0000014b82b0e300d0000100001488b00001498150e001a000177500001458fe150d330c) (unpack 100
    0x001f01c01d00001f4c7daa001375a0001375a8c01000015280000d701a01c01aea110e0001c01f01000014e80301a4000014e8ec210000014f801e300d0301a4000014e801e01d140c)) (unpack 100 0x0)) (.cut .t 343 (unpack 100 0x0) (.cut .t 0 (unpack 100
    0x000001f751a8c0100001618150e001f751a01c01000016180000d701000015d8f000015e8190e320d500b0001f70100001628001000015e8be1c0d00100001618001a4e0001000015b8b000015c80001f400001588ee250d3a0b5f0c) (.cut .b 0 (unpack 100 0x0001770100001688fa0000d731a800001658120e01d01b) (unpack 100
    0x0031a4c01000016e800001d4c01f01c01d001d75a01a0001f01d7aac0100001698300000016c83c0e00001f4c001775a0001775a8c0100001688220000016a80001170100001658031a4c15000001668210e530d00017731a0017731a8c01000016781c0a0000d731a01cb00001658150e01d3d0b))))))))) (.cut .c 0 (.cut .t 272 (.cut .b 0 (unpack 100
    0x0000d70100000fc8001a4e00100000f8801eeb0100000f68000013730100000ec8b00000ed8190e1e000000ee82a0b5d000000fd8) (.cut .t 249 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0001f70100000ff80001c0100000fd8e00000fe8180e0000d70100000fc8f00000fd80001f400000fa8ee290c58000001008) (.cut .t 261 (unpack 100 0x0) (.cut .t 0
    (unpack 100 0x0030001c01c7f01c010000108817000001098230e280b03001f0100001088e00001098180e000100001078b000010880001f400001068ee250b460c) (unpack 100 0x001a001a4c01000010e80001c01f01a001a4c01a130000010e81f0e000137001175a00137001175acc1a0000010c801e290b000137001175ac000010c801e01b1c0c)))))) (unpack 100 0x0))
    (.cut .t 350 (.cut .t 288 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x00050100001388baee0010000138801eed01000013580001f01d31a01000013680000d70100001338f00001348190e000100001328ba03100001308be1b0d500000013885c0b01000012f8050100001278030100001248b00001258150e0001f0100001238ea01e140d3c000001288480be10000013d8)
    (.cut .t 309 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0031a031a4c010000141800001c4f001c01f7d51a01c01000013e8200000014082c0e0001000013d8ba0301a01c7000013b8110e230d010000139800001f4d01000013d8001a4e001000013880001f400001368ee1b0d360000013e8420cbb000001438) (.cut .t 326 (unpack 100 0x0) (.cut .t 0 (.cut .b 0
    (unpack 100 0x001f70100001518000001000014c8b000014d8150e1a000001508260d0000d701000014f8001a4e15000001508000117010000149801e120000014a81e0d430b) (unpack 100 0x0001f70100001518fd0001f731a01cbe01000015080000d701000014f800001d75a01c01000014b8150000014d8210e34000001508400d5c0b)) (unpack 100
    0x000d731a01a0001f01d7aac01000015b80000001f4d7aacd00001588170e01000015680001f01c01a01c0100001568000137500001538fe280a2d0d0000100001558bc01e1100000156801d200b0001e40000156801d01b140c))))))) (unpack 100 0x0))))) (unpack 100 0x0))) (unpack 100 0x0))))) (unpack 100 0x0))))), ?_⟩
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_17_22 : Covered 5 17 ⟨⟨9,11⟩,⟨4,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨85,94⟩,⟨39,617⟩⟩ := by
  refine ⟨(.cut .t 341 (.cut .t 80 (unpack 100 0x1) (.cut .b 0 (.cut .s 0 (unpack 100 0x00001f01e01d00001d4f7e001f01e7d130a0001f01e01daadb31a51000005a8051000005a8bb1100000598011a4d5a0000005d8000001f4e7d001f01e01dab01000005d800001f4e01daadb01000005b8011a4d3f0000005e84b092190011641989c2000000618) (unpack 100
    0x0114191100000578011a4d1409190000005b8)) (.cut .s 0 (.cut .t 163 (unpack 100 0x0) (.cut .s 0 (unpack 100 0x001164190100000de8000116419800000e48120c) (.cut .b 0 (.cut .s 0 (unpack 100 0x2) (.cut .t 208 (.cut .s 0 (.cut .c 0 (unpack 100
    0x00001770100000b08fe00177001a400000b0801e150b0100000ae80001f01a01e0100000a9814000000ab8200b59000000b18) (unpack 100
    0x5001375a01e0100000ce8000100000cd80000d75a8e15000000ce8210d0100000cb8000000d70100000cb8f00000cc8190e001a01e7d27000000cd8330b01a0000100000c58be0001f0100000c48e00000c5800100000c38be250d37000000c68430b0100000c28)) (.cut .c 0 (unpack 100 0x000031a400000aa8ee031a01e7b0100000a8800001a4e700000a58110b39000000ab8)
    (unpack 100 0x030100000c683001f0100000c58051a4e14000000c68200d0100000c3800050100000c38b00000c48150e001a01e7d23000000c582f0b01a00001770100000bd8fe001770100000bd8031a4e150d2b000000be8370b0100000bb8b4000000c78))) (unpack 100 0x0))) (.cut .s 0 (unpack 100 0x2) (.cut .t 296 (.cut .t 200 (unpack 100 0x0) (.cut .s
    0 (.cut .c 0 (.cut .t 0 (.cut .t 211 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x0001d701a01e0100000de80001e4a7b0100000db8280a0001e400000d58eb) (.cut .a 0 (unpack 100 0x00001c4f001775a0001775a8c0100000e18030100000e08b00000e18150e001a01e7c0100000de84e000000e38) (unpack 100
    0x001d70100000ee8001d70013731a0013731a8c01a15000000ee8250e00001c4f01a001a4c100a01e180b0001a4a01e01bdc00001c01f01c01a01a100e150b0001f0100000e98ee001a05100000e78be110b260c440a0100000e68)))) (unpack 100 0x0)) (.cut .t 251 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x0000d701000011080001d01f01000010e8110000010f81d0e001a01e7d01000010b80001d01f01000010d80001175000010b8fe01a000001f4a7ea00001098140d3d0000010e8490b0100001078000100001008031a4e01a00001a4e7aad200000010182c0bca000001118) (.cut .t 267 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x03010000115800001d01f01aacda100e01000011180001c01000011180001a001a4caade1d0a220d01000010e80000001d4f01000010e8110000010f81d0e001a0001375000010c8fe150d3b000001118470ca4000001168) (.cut .t 280 (unpack 100 0x0) (.cut .t 0 (unpack 100
    0x0000177000d75a00177000d75acc01000011e800001f4c01000011c8110000011d81d0e450d4a0b00001000011d8beed00177000d701000011e8f000011f80001d01f51a01000011b8140000011d8200e001000011b801eed510b660c) (unpack 100
    0x50100001278000001c4d7f01c010000125817000001268230e0301a3001f4a7c0100001238170000012580001c400001218ee330d00001c4d001c01d7f01a00001d4f7aac01a220a0001c01d01f01cd00001218170e01d450b00001d4f0100001238110a0001d01f700001218110e01d01b310c)))))))) (.cut .c 0 (.cut .t 228 (.cut .b 0 (unpack 100
    0x005001170100000d48f00000d58190e001a01e7b0100000d180000d70100000cb8000d730100000ca8b00000cb8190e2c000000cc8380b6d000000d68) (unpack 100
    0x001c0100000e3800017731a8abe03100000e1801eeb03100000e1801e01b110c00001d701a001d7001f4abc01a180e1d0b0001d70100000df8fe001a00100000dd8be110b270c4d0a01a000001c0100000d68e00000d78180e001a000117500000d58fe150c36000000d88420b0100000d48)) (unpack 100 0x0)) (.cut .t 280 (.cut .t 239 (unpack 100 0x0) (.cut .b 0
    (unpack 100 0x03010000102801e01a0001f70100000ff8001a4e150a1a0d0100000fd80301a01e0100000fd80000d70100000fc80001f400000fa8ee1f000000fd82b0d40000000ff84c0b01a000100000f480501a4a7e0100000f18000001175a8eb00000f18150d37000000f58430bd3000001038) (.cut .t 254 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x00017701000010680501a501a4caade01a00001c4f01c010000103800001f4c700001018110e29000001048350d0100001008000001d01f0100001008110000010181d0e001a01e7d2b000001038370c9f000001078) (.cut .t 264 (unpack 100 0x0) (.cut .t 0 (unpack 100
    0x00001a001a4c01a00001c4f01caade01000010d8260d2b0b00001a4e01000010d8110d0001000010e8001a4e01000010c81b0000010f800013701000010b800100001098be1c0a210d4c0b660c) (unpack 100
    0x000001e4c7daf01a00001d4f7aac01a0301a30001d4f7aac100a150e01a0001c01f001175a01c01000011380000d7500001118fe2c000001158380d000117010000113800117001d01f01aa00001138180c000d75000011180000d7500001118fe4a0a01d520b000000d75a8eb0000113801d01b1b0c))))))) (unpack 100 0x0))))) (unpack 100 0x0)))))) (.cut .t 270 (.cut
    .t 150 (unpack 100 0x0) (.cut .s 0 (unpack 100 0x24190100000e3802419400000de8ed01a024190100000b3802419400000a88ed1e000000c282a0c) (.cut .b 0 (.cut .t 187 (.cut .s 0 (.cut .c 0 (unpack 100 0x0000d701a000d701a8e01b0100000a0800013701a00137001f4abe01000009b81f0000009d82b0b4e000000a28) (unpack 100
    0x001370100000ba80001175a8e0001175a01ebd01a0001170100000b88001170100000b88fe00117001f000d75ab00000b8801e1c0d40000000b984c0b0100000b680005001775a800000b28120e0001775a01ebd24000000b38300b0100000b08)) (.cut .c 0 (unpack 100
    0x0001e01000009d800013701a01eb000009d8150b01000009b800001f01a7ea00000988140b490000009e800001a01e7b01000009e80531a531a4e0100000998140a190b31000000a083d09) (.cut .s 0 (unpack 100
    0x000100000b780000d70100000b68f00000b78190d0000d70100000b68f00000b780001f31a031a4eda100d2d0b0100000b480001770100000b080017700001f4a7ea00000b08180d2b000000b18370b0100000ae8a8000000b88) (unpack 100
    0x003001f4a7e0100000b380005001775a800000b28120e17000000b38230d000100000b280001775a8e15000000b38000177500000b18fd320b01a000100000ad80501a400000ad8ee0501a400000ad801e110d30000000ae83c0b0100000ab8be000000b58)))) (unpack 100 0x0)) (.cut .t 256 (.cut .t 182 (unpack 100 0x0) (.cut .s 0 (.cut .c 0 (.cut .t 0 (.cut
    .t 190 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x0001e01a00001a4e7aab0100000c481d000000c880001e400000bf8eb) (unpack 100
    0x0011701a00117001f4abc01a0000d731a000d731a8c120a170e01a000100000d0800100000d08be180a1d0b0000100000d08beea000137500000cf8fb220c0100000ce80301a3001f4a7c01a0001c4a7e01a00031a4e7aac0100000c6832000000cb83e0b))) (unpack 100 0x0)) (.cut .t 222 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x0001d70100000ee8001a4e0301a4a01ead00001e4d01fa00000ec801e01d1a0b00000100000e98b00000ea8150e1a0d00001d01f0100000e9811000000ea81d0e0001f000d75aba0000d7500000e88fe1f0d450b680a0100000e780001d01f001775a31a031a4e01a0001e4a7d23000000e382f0be8000000ef8) (.cut .t 234 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x0501a01c0100000f18001a4e000117001d75a00117001d75acc1a0a01e220d0001d7500000ef801e01d150c00001370100000ed8fe120d0001370100000ed8fe0013730100000ec8b00000ed80001f400000eb8ee290d3f0c5a0ab4000000f38) (.cut .t 244 (unpack 100 0x0) (.cut .t 0 (unpack 100
    0x0000001d4f7cae0100000f98001c01c01f01a001a4c31a031a4e01a1f0d3a0b00001e0100000f88e00000f98180d000100000f880301a400000f88ee01a1e000000f9800000d701a8eb00000f68150d430b640c) (unpack 100
    0x0001f731a8c01e0100000fe80001c0100000fd80001c01c01f001775a0001775a8c1b0a200e32000000fe83e0d00000d701a8c001775a0001775a8e1c0a01d240b000001775a8eba01d01b140c)))))))) (.cut .c 0 (.cut .s 0 (.cut .t 209 (.cut .b 0 (unpack 100
    0x0001a0001f4a7e0100000c48000001175a8ebaeb0100000c1800031a4e0100000bb811000000bd81d0b52000000c68) (unpack 100 0x0001f4c51a051a4e0100000cf800013701a001370001f4c7aee01a1b000000cf8270b0001370100000ce8f00000cf800000d75a01eb00000cd8150b320c0100000cb800001f31a7c031a01c7e01a00001a4e7aac22000000c882e0b0100000c48))
    (unpack 100 0x0)) (.cut .t 205 (.cut .b 0 (unpack 100 0x0030100000bf8be0001775a0001775a8e120b0100000bd8000000d75a8eb00000b88150b47000000c08) (unpack 100
    0x001f000d75a0000d75a8c31a031a4e01a0001e400000c98eb0100000c880000100000c88be0031a400000c8801e110b230a280c01a000001e4f7c0100000c2800011701a800000c28120e0001f4a01eac36000000c38420b0100000c08)) (unpack 100 0x0))) (.cut .s 0 (.cut .t 253 (.cut .t 219 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x0001e0100000e9800000d751a8ebaed0100000e6800001a4e001a0001f400000e58ee140d1f000000e882b0b0100000e480001d701a01e0100000de8000001f4a7eaadd24000000e08300b950a) (.cut .t 231 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x0001d70100000ee8001d70013731a0013731a8c12000000ee8220e01a0301a3001f4a7c01a0001c01c01f01a01c100a150e29000000ed8350d0100000e980001d01f0100000eb801e01a0001f000d75a0000d75a8e150a1a0d35000000ec8410cc0000000ef8) (.cut .t 240 (unpack 100 0x0) (.cut .t 0 (unpack 100
    0x00000d70100000f58000d7001f31a031a4cd00000f581b0e01a310d360b00000d7001f4abe0100000f48180d000d70100000f58031a4e01a050100000f2801eea110d2d0b4e0c) (unpack 100
    0x000d701a000d70001d4f7aec01a00017701a01cbaee01a00001f4c0100000f880301a3001f4a7cd00000f88170e2c0a310d00001e01c01c01cdd01f01c0100000f8800001c01d7f01cda100e340a01d3c0b0001d01f0100000f8800001d4f7aae1d0a01d01b280c))))))) (unpack 100 0x0)) (.cut .t 245 (.cut .t 214 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x0001e0100000e380001770100000e18001a4e15000000e28210d0030100000e08beea0001d701a01eb00000e08150d2a0b0100000de86b0a0001370100000d88001370100000d88fe001a01e7d29000000d98350b) (.cut .a 0 (unpack 100
    0x0000d751a000d751a8c01e0100000e680001c0100000e580001c4a7e17000000e68230d0100000e380000100000e38be0001f0100000e28e00000e3803100000e18be250d37000000e58430c0100000e08a1000000e88) (.cut .t 233 (unpack 100 0x0) (.cut .t 0 (unpack 100
    0x0001d70100000ee8001d70100000ee8001d70013731a0013731a8c12000000ee8220e01a380d4b0b0001d7001375a01e0100000ed8190d001d700013730100000ec8b00000ed8190e1e000000ee80001f0100000eb80001f4a7e170a1c0d4e0b700c) (unpack 100
    0x0001f4c0100000f480501a501a4caade0100000f180001f01c0100000f180001175a8e1b0a200d00001d01f7c001175a0001175a8e1b000000f1801d2a0b000001175a8eb00000f1801d01b1b0c)))))) (unpack 100 0x0)))))) (unpack 100 0x0))))) (unpack 100 0x0))))) (unpack 100 0x0)), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_17_23 : Covered 5 17 ⟨⟨9,11⟩,⟨4,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨76,94⟩,⟨39,617⟩⟩ :=
  bisect .s 84 node_17_21 node_17_22

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_17_24 : Covered 5 17 ⟨⟨9,11⟩,⟨4,0⟩,⟨2,2⟩,⟨2,0⟩,⟨2,0⟩,⟨76,94⟩,⟨39,617⟩⟩ := by
  refine ⟨(unpack 100 0x011000003b801100000408b9), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_17_25 : Covered 5 17 ⟨⟨9,11⟩,⟨4,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨76,94⟩,⟨39,617⟩⟩ :=
  bisect .c 2 node_17_24 branch_17_23

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_17_26 : Covered 5 17 ⟨⟨9,11⟩,⟨4,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨76,94⟩,⟨27,38⟩⟩ := by
  refine ⟨(unpack 100 0x1), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_17_27 : Covered 5 17 ⟨⟨9,11⟩,⟨4,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨76,94⟩,⟨27,617⟩⟩ :=
  bisect .t 38 node_17_26 branch_17_25

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_17_28 : Covered 5 17 ⟨⟨9,11⟩,⟨4,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨76,94⟩,⟨618,0⟩⟩ := by
  refine ⟨(unpack 100 0x0), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_17_29 : Covered 5 17 ⟨⟨9,11⟩,⟨4,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨76,94⟩,⟨27,0⟩⟩ :=
  bisect .t 617 branch_17_27 node_17_28

set_option maxHeartbeats 600000 in
private theorem branch_17_30 : Covered 5 17 ⟨⟨9,11⟩,⟨4,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨63,94⟩,⟨27,0⟩⟩ :=
  bisect .s 75 branch_17_20 branch_17_29

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_17_31 : Covered 5 17 ⟨⟨9,11⟩,⟨4,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨63,94⟩,⟨13,26⟩⟩ := by
  refine ⟨(unpack 100 0x1), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_17_32 : Covered 5 17 ⟨⟨9,11⟩,⟨4,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨63,94⟩,⟨13,0⟩⟩ :=
  bisect .t 26 node_17_31 branch_17_30

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_17_33 : Covered 5 17 ⟨⟨9,11⟩,⟨3,3⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨63,94⟩,⟨13,0⟩⟩ := by
  refine ⟨(unpack 100 0x011000001c8), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_17_34 : Covered 5 17 ⟨⟨9,11⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨63,94⟩,⟨13,0⟩⟩ :=
  bisect .b 3 node_17_33 branch_17_32

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_17_35 : Covered 5 17 ⟨⟨9,11⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨47,62⟩,⟨13,0⟩⟩ := by
  refine ⟨(.cut .b 0 (unpack 100 0x01100000218) (.cut .t 0 (unpack 100 0x1) (.cut .s 0 (.cut .t 0 (unpack 100 0x0) (.cut .c 0 (.cut .s 0 (.cut .t 134 (.cut .b 0 (unpack 100 0x04501a5001b01f7aae000d75a0000d75a8b01000004082b09300000004380001b01f01e51a01a0501a5001f4a7ed00000438170b0100000418350000004484109) (.cut .s 0 (.cut
    .t 107 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x00001f01a7b01e01000006e80301000006d8051a4e110000006e81d0b38000000708) (.cut .t 123 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x0001f01b01000008080001b4a7e01a0501000007d801eea110b32000000818) (unpack 100
    0x000100000858bb00100000858031a4b110c01a03010000083830011701a800000838120b30011701a80000083801b150c3a000000848460e01000008180001c01f01a0001f4a7c01a00000d701a8cbaee260a2b0b01000007e8))))) (.cut .t 129 (.cut .t 96 (unpack 100 0x0) (.cut .s 0 (.cut .b 0 (unpack 100
    0x0301a301a4b51a051a4e01a0000d701000006a8001a4e150a1a0b01000006883e0a) (unpack 100
    0x0001c01f7b001f01b7c01000008080000d701a000d70001c4f7aeb000d701a01bbc25000000808310e01000007e800501000007d8bc5301a4000007d801c110e01a260000007e8320b0531a531a4b01a00001f4b7000007b8110e01000007a82c0000007e80001e400000798eb480c0100000788)) (unpack 100 0x4))) (unpack 100 0x0)))) (unpack 100 0x0)) (.cut .t 113
    (.cut .b 0 (unpack 100 0x000001b4f001b01f7e000d75a0000d75a8b01000003982b0000003b8001b01f01e01a0001e4a7b000d75a01a20095b0000003c800001a001f01e01aab01000003b81a0000003d800001b4f7e01b01000003d81709410000003e84d09) (.cut .s 0 (.cut .t 91 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x3010000070830001f01a7b001f01a0001f4a7b100c1e0000007082a0e31000006e8031000006e8bb01a0301000006d830051a4b7000006d8110e01a00000d7001f4abeea110b380000006e8440c01000006980001b01e01000006080001e4a7b01a1d000000618290c) (.cut .b 0 (unpack 100
    0x00013701a00137001f4abb01e01000005e80001000005d80001a4000005d8ee1b0000005e8270b4d000000608) (unpack 100 0x0001f01b01c31a031a4e01a01a0001f51a051a4c01a0000d701a000d701a8c120a170e2b0000006d8370b010000069800000d701a8b000d701a01bbe01a0001f001175a0001175a8e150a1a0b390a3e0c0100000678aa0000006f8)))) (.cut .t 106
    (.cut .t 86 (unpack 100 0x0) (.cut .s 0 (unpack 100 0x0001c01c7f01a001a4b001a0001f4a7bdc0001f4a01b01cde01a00011701a0011701a8c01e150a1a0b01a0001b01a00001f4b7aae01a000000d75a8ebaeb26000000678320c01000006380001b31a031a4e01a0501a501a4eaadb0100000588290000005c8350c) (.cut .b 0 (unpack 100
    0x0501a50001f4b7aae01a00031a4e7aab1f0000005a8) (unpack 100 0x000011701a8b0011701a00117001f4abb150c001170001c01c7faa01b01c170e01000006680001c010000065800000d75a0000d75a8c120000006581e0e300000006683c0b0100000638000000d75a8b0000d75a01bbe01a0001f31a01eaadb2a000000658360c0100000618d7000000688)))) (unpack 100
    0x0)))) (unpack 100 0x0))) (.cut .s 0 (.cut .t 0 (unpack 100 0x0) (.cut .b 0 (.cut .s 0 (.cut .t 1120 (.cut .t 488 (unpack 100 0x0) (.cut .c 0 (unpack 100 0x0001b01000023880001f010000225801b110000022681d0e01a0001e400002068eb420000024b8) (.cut .t 777 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x0301000037d8001000037b8bd01000037a80001f01e700003598110d01000035880001d01000032680001775000030a8fd1f0000032882b0e700000037e8) (.cut .t 896 (unpack 100 0x0) (.cut .d 0 (unpack 100 0x0002f70100003dd803100003db8bd0100003da800100003b08bd0001d0100003a68e00003a8801d1b0b52000003de8) (unpack 100
    0x0000d75a0000d75a8e01000045e80003b7003575a01efa120d01000045b80001e0100004268e00004278180d0003b751a003b751a8e01000041c803001f75a3001f75a8e120000041a81e0d0100004188480000041e800035701a0035701a8e12000003eb81e0d760b0100003e98))))))) (unpack 100 0x0)) (.cut .t 888 (.cut .s 0 (.cut .t 438 (unpack 100 0x0) (.cut
    .c 0 (unpack 100 0x03010000204803100001f68bb0100001f580001f0100001e780000d7500001da8fb1f000001e882b0e0100001d9800000117500001b78fe12000001ce81e0b7d000002058) (.cut .t 659 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x0002f7001175a01d0100002e1803100002ca8bd0100002c980001d0100002a8800100002948bd1b000002a98270e5b000002e38) (.cut .t 742 (unpack 100 0x0) (.cut .d 0 (unpack 100 0x00001d4f0100003258031a4d01000032380002970100003078f00003088190d0301a01d01000030081100000302800100002e78bd2a0b6c000003268) (unpack 100
    0x0001f4e010000377800001f4e7aad01000037580001770100003538f00003548190d00013701000034d801d01000034b81c0000034e8001000032d8bd350b01000032c8))))))) (unpack 100 0x4)) (unpack 100 0x0))) (unpack 100 0x0))) (.cut .t 0 (unpack 100 0x0) (.cut .b 0 (.cut .s 0 (.cut .t 450 (.cut .t 272 (unpack 100 0x0) (.cut .s 0
    (.cut .c 0 (unpack 100 0x000001f400001448eb01000014380501000013e805100001398bb180000013f8240e01a00010000132800100001298be18000001338240b010000128878000001498) (.cut .t 384 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0005100001918bd01000019080001000018780001f400001818ed1b000001888270e43000001988) (unpack 100
    0x001370100001c180001f0100001b88e00001b98180d0001170100001b68f00001b7801d1c0b01a0000100001a68bd0001f001375a0001375a8d0100001a381f000001a58031000019c8bd380b4a0a4f0e01000019b8)))) (.cut .c 0 (unpack 100 0x0003100001308bb01000012f80001b4000012b8ee010000126800001a4e700001208110b47000001358) (.cut .t 413 (.cut
    .t 357 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0000d701000017880000d7500001728fd01000017180001d701000016a801d120000016b81e0e4c000001798) (unpack 100
    0x001f31a031a4d01000019b8030100001948b00001958150d00011701a0011701a8d01000019181c00000193801d2b0b01a0001f01d01000018b8000100001848b00001858150d00001f4d0100001828110a001000017c8bd230b510000018c85d0e01000017b8))) (unpack 100 0x0))))) (unpack 100 0x0)) (.cut .t 354 (.cut .t 235 (unpack 100 0x0) (.cut .s 0
    (.cut .c 0 (unpack 100 0x0001000011280001f4000010f8eb01000010e800013701000010b800100001088bb1c0000010c8280e01a0301000010280000d7500000fd8fe1c000001038280b0100000fc88a000001138) (.cut .t 312 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x00001f4d010000147800001e4f700001438110d010000142800001f4d01000013d805100001398bd1e0000013e82a0e5e000001488) (unpack 100 0x501000016180301000015c8b000015d8150d0001000015a8ba00100001568bd1b0b010000155800001a4d0000d701000014f8fa051000014b8bd1f0b2a0a2f0e01000014a8)))) (.cut .c 0 (unpack 100
    0x00000100001008b00001018150b030100000fe8b00000ff801b180e0100000fb800001a4e700000f68110b55000001058) (.cut .t 331 (unpack 100
    0x000100001468bd0001f01d01000014581100000146801d200b01a00011701000014080001d701000013c8f000013d8190d001a03100001378bd110b410000014184d0e0100001368000137000d75a010000133803100001308bd01000012f80000100001278bde000012b8180e49000001358550b0100001268) (unpack 100 0x0))))) (unpack 100 0x0))) (unpack 100 0x0))))))
    (.cut .t 0 (unpack 100 0x1) (.cut .c 0 (.cut .s 0 (.cut .t 101 (.cut .b 0 (unpack 100 0x0110000038804219400000398e9) (.cut .s 0 (unpack 100 0x42190100000508) (unpack 100
    0x0200001e4c01c01cdf01b01c01a00001f4b001f01b7c100a150e000001f4b7caeda01a00351a4c351a351a4cae130a180b01000005980351a351a4b351a01b7e01a0001f01e7aab220a270c01000005880001f01b01e01a01b01000005081a000000528260cc90901000004c8d80000005e8))) (unpack 100 0x0)) (.cut .t 87 (.cut .b 0 (unpack 100 0x0) (.cut .s 0
    (unpack 100 0x30011751a01a0001c01e01aaadb0100000528000001f4b7e0100000528001a4b1a0a1f0c010000050851000000568000d6590301000004b83001f01a001a4ed000004b8170b260000004c8000d659390c0100000498) (.cut .t 83 (.cut .t 70 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x00001f4b7c01a0001c01f7b001f01b7c00001f4b7caa1f0e01a000001f4c7e31ada100b00001f4b001f01b7e31a130a03100000508bb250c01000004f800001f4b01e01a0001f01e7aab01a1c0000004a8280c) (.cut .s 0 (unpack 100
    0x00001c01f7b001f01b7c01e000001f4b7caeda01a001a4b003000d75a8eba0000d75000004f8fb1f0c01000004e85b00000052800001f01b7e010000048800100000488bb210000004982d0c) (unpack 100 0x0301000004f83000d701a8000004f8120b001a0001f01e7aab100c01000004d83f000000508000001f4b7e01a0001f01e7aab19000000488250c)))) (unpack 100
    0x0)))) (unpack 100 0x0))) (.cut .s 0 (.cut .t 0 (unpack 100 0x0) (.cut .b 0 (.cut .s 0 (unpack 100 0x04219400001278) (.cut .t 244 (.cut .s 0 (.cut .t 191 (unpack 100 0x0) (.cut .c 0 (unpack 100 0x000001f0100000c88e00000c98180b001a01b7e0100000c680001170100000c18031a4e15000000c28210b55000000cb8) (unpack 100
    0x30100000f380001f0100000f08ea110d00100000f0801deb01a0001d70100000ee8030100000ec8b00000ed8150d0001f0100000eb8e00000ec80001f400000e98ed280b54000000ef8600e0100000e88050100000e68001a4d0100000e480001d01f001775a31a01d140a190e38000000e78440b0100000e08))) (unpack 100 0x2)) (unpack 100 0x0))) (unpack 100
    0x201901a019))) (.cut .t 0 (unpack 100 0x0) (.cut .b 0 (.cut .s 0 (.cut .t 203 (.cut .t 159 (unpack 100 0x0) (.cut .s 0 (unpack 100 0x000d6) (.cut .c 0 (unpack 100 0x0030100000a88bb30001175a800000a8801b150e0100000a680001f0100000a38001a4e140a190b4e000000a98) (unpack 100
    0x0001f0100000c5801d01a000100000c28001a4d110a160b0100000c080001170100000c18001a4d001a01d7b1e0a230e0100000be80000100000bb8bd0001f001175aba01d110e23000000bd82f0b0100000b88a6000000c68)))) (unpack 100 0x0)) (.cut .t 186 (.cut .s 0 (.cut .t 153 (unpack 100 0x0) (.cut .c 0 (unpack 100
    0x0000100000a08bb0001a400000a0801b110e01000009e80001000009b8031a4e110000009c81d0b4e000000a18) (unpack 100 0x0001d4f0100000b98001a4d001a01d7b001a01d01bae00000d70100000b68fd120b0000d70100000b68fd000d70100000b68031a4d150b2b0e460a01a0001f0100000b280001775a8d01a000001f4a7daade2a000000b38360b0100000ae8))) (.cut
    .s 0 (.cut .t 182 (.cut .t 150 (unpack 100 0x0) (.cut .c 0 (unpack 100 0x0000013701000009c8f000009d8190b00013701000009c8f000009d8051000009b8bb260e01a000001f4a7ea00000988140b630000009e8) (unpack 100
    0x001f0100000b580001f01a7aad00100000b3801deb00100000b3801d01b110e0050100000b18bdeb050100000b18bd50017701a800000b18001a4d180b2a0e3f0a0100000af80000100000ad8bd0001a4a0001f400000ab8ed170e29000000ae8350b0100000aa8))) (unpack 100 0x0)) (.cut .t 173 (.cut .t 144 (unpack 100 0x0) (.cut .c 0 (unpack 100
    0x0001b010000096800000d75a0000d75a8b120000009681e0e010000094800013701a01eb00000928150b53000000978) (unpack 100 0x50100000ac8001a4d0001f4a01dab01e000301a400000a98ed110b00100000a980301a400000a98ed001a0001f4a7ddb2a0e440a01a00300100000a48b00000a58150d0001a4a0001f400000a38ed170e35000000a68410b0100000a28)))
    (unpack 100 0x0)))) (unpack 100 0x0))) (.cut .s 0 (unpack 100 0x000000100027338be01000273280000100019068be010001905818000019138240b0001f701000164f8f00016508000617500010df8fb2a0e0100010de80001e010000c00801e1100000c0381d0b0100009be8a3000027558af0d01a000d659be0c01a01a) (.cut .t 0 (unpack 100 0x0) (.cut .s 0
    (unpack 100 0x00003001f4a7e0100009d480001e01000089b8e000089d8180b001000084e80001175000076b8fb1c0e01000076a80000d701000064480001175000059d8fe200000064582c0b01000059c894000009d68a00d01aa80c01a) (.cut .t 0 (unpack 100 0x0) (.cut .s 0 (.cut .b 0 (.cut .t 0 (unpack 100 0x0) (.cut .c 0 (unpack 100
    0x005001f4a7e0100007338000100006858b00006868150b001000065d801bee0100005d38000137010000515801e120000051681e0b0100004a6873000007358) (unpack 100 0x000001002268b801e010022670801e010020f3e8250002268c8310d01a0001d010007c75801d010007bd8801d01000724e800013701000317e8f000317f8190d4500007c7e8510e01a01a940b01a)))
    (unpack 100 0x0)) (.cut .b 0 (.cut .t 62087 (.cut .t 892 (unpack 100 0x0) (.cut .c 0 (unpack 100 0x0001a001a4e0100004bb8001000046e8bb001000045e80001f4000041c8eb1b0e01000041b80001f01e002b75a0100003b680001175000037d8fe29000003b88350b83000004bd8) (.cut .t 2785 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x0003100010228bd01a00071701000101f80001f4a7d18000010208240e01000101d80001e40000ff68ed010000ff08000310000d7b8be010000d7a81800000d7e8240d03010000c8b80001f4a7d010000c8980010000c6f8bd010000c6e83500000c8c80310000ae28bd4e0ed7000010258) (.cut .t 5277 (unpack 100 0x0) (.cut .d 0 (unpack 100
    0x00013701a00137001f4abd010002db080001f40002d9c8ed010002d9b800017750002c408fd010002c3f80010001d5d8bd0001d7010001b84801d010001b7d801d010001afd82900001b85801d380b9d00002db28) (.cut .t 8304 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x00001e4f0100035d580001f75a8d0100035d3801d0100035b680001f01000359d801d01000359b801d1e0000359e82a0e01000357e80001e400033d68ed0100033a1884000035d680000100020718bee00020868180d) (.cut .c 0 (unpack 100 0x03010003d5e801e010003d1681800003d5f8) (.cut .t 52081 (unpack 100 0x0) (.cut .c 0 (unpack 100
    0x00000a375000cea28fe01000cea1801e1f0000cea68) (unpack 100 0x0017701a01d01000f285800001d4f001375a01d110000f28281d0e01000f280800017701000f261801e120000f26281e0d01000f25d80001e4000f0138ed01000f00e80001d01000ee1e8001000edfd8bd01000edfc801d280000ee208340e01000ebc38)))))))))))) (unpack 100 0x0)) (unpack 100
    0x0))))))))))))))), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_17_36 : Covered 5 17 ⟨⟨9,11⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨47,94⟩,⟨13,0⟩⟩ :=
  bisect .s 62 node_17_35 branch_17_34

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_17_37 : Covered 5 17 ⟨⟨9,11⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨47,94⟩,⟨6,12⟩⟩ := by
  refine ⟨(unpack 100 0x1), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_17_38 : Covered 5 17 ⟨⟨9,11⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨47,94⟩,⟨6,0⟩⟩ :=
  bisect .t 12 node_17_37 branch_17_36

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_17_39 : Covered 5 17 ⟨⟨9,11⟩,⟨4,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨95,108⟩,⟨33,235⟩⟩ := by
  refine ⟨(.cut .t 72 (unpack 100 0x1) (.cut .b 0 (unpack 100 0x0110000051801100000568b9) (.cut .s 0 (.cut .t 135 (unpack 100 0x0) (.cut .s 0 (.cut .b 0 (.cut .t 175 (.cut .s 0 (unpack 100
    0x0001d4f01a001a4e001a01e7d01a0001f0100000ad80501a400000ad8ee001a01e7d27000000ae8330b0100000ab800001f001175abe0001175a01ebd1b000000a88270b0100000a680001e010000098800001a4e700000988110b01a0001e400000948eb0100000938400a450d) (unpack 100
    0x00001f001175abe0001175a01ebd01a00301a301a4eadda100b01a0000d701a000d701a8e01d15000000a28210b0100000a0864000000a880001e010000093803001375a3001375a8e120000009381e0b01a031000008f8bb01000008e84a000000948560d0013659)) (unpack 100 0x0)) (.cut .t 169 (unpack 100 0x0) (.cut .s 0 (.cut .c 0 (.cut .t 0 (.cut .t 177
    (unpack 100 0x0) (.cut .b 0 (unpack 100 0x00001175a0001175a8e01a00001f4e7aab0100000b782b000000ba80051a01e700000b38110b) (unpack 100
    0x0051a4c051a01c7e0100000c3800001175a0001175a8c01a001a4e3100000c0825000000c38310b00001175a01e01ae00000c3803100000c08bb250c0100000bf800001f4c31a01e01a00013701a01ebaec0100000b982a000000bd8360b))) (unpack 100 0x0)) (.cut .t 206 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x0001f0100000db800001d4f001375aea110e000137500000d9801e120d000137500000d9801e01d150b000001d4f0100000d78110e0001f51a700000d78051a4e170d310b360a01a000100000d0800100000d08be0001375a01ebd25000000d18310bc40a) (.cut .t 216 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x0001c01d01f01c31a031a4e0100000dd8000001e4c7f01a001a4c01a00001f4c7aae22000000dd82e0d0100000da8000100000db80001d01f01a001375a11000000db81d0e000137500000d9801e120d42000000dc84e0cae000000df8) (.cut .t 224 (unpack 100 0x0) (.cut .t 0 (unpack 100
    0x0000100000e480001c01c01c01f01c01a01a16000000e48220e310d360b0000100000e38beed00100000e48000100000e28b00000e38150e00017731a8a01eed340b490c) (unpack 100
    0x0001c4d01f01a0001d01f7aac01a00001c4d01f01cda100e01a0000d70100000e78001a4e150a1a0d0000d751a000d751a8c01a000001d4f7caade240a01d2c0b0000d70100000e78001a4e150a01d01b200c)))))))) (.cut .s 0 (unpack 100 0x00136) (.cut .c 0 (.cut .t 189 (.cut .b 0 (unpack 100
    0x0001f0100000b280001775a8e0001775a01ebb0100000b080001f01a001a4e01a10000000ac81c0b4f000000b38) (unpack 100 0x001c31a001375a0001375a8e0001375a01ebb01c00001f4c001175a0001175a8e01a1b0b001e0100000b9800001f4e7aab1a0c3e0a01a0301a3001f01c7aae01a0051a051a4eaadc22000000b582e0b0100000b18)) (unpack 100 0x0)) (.cut .t
    222 (.cut .t 197 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x00001d4f0100000d0800100000d08be0001375a01ebd01a000001d4f0100000cd8110e00100000cd801eed260a2b0b01a600a000001e4d7f0100000c78001a4e001a01e7d23000000c882f0b) (.cut .a 0 (unpack 100
    0x000001c01c7daf01c0100000d380000d731a000d731a8c12000000d381e0e0100000d180001e400000d18ed0100000d08000100000d0800100000d08be05001375a800000d0801e150d310a360c0100000ce8a4000000d48) (.cut .t 213 (unpack 100 0x0) (.cut .t 0 (unpack 100
    0x000013701a0013701a8e01a150d1a0b0001370100000d88fd0013701a0013701a8e01a0001f51a051a4eda100d290b3f0c) (unpack 100
    0x0301a4e0100000dc83001f01a0001f4a7c01a0001a001a4caade22000000dd82e0d00001c01d7f01c0100000db80001c01d01f01a0001d01f7aac19000000db8250e40000000dc801d4f0b00001d4f0100000db80001d01f01aa00000db8140e29000000dc801d01b3b0c)))))) (unpack 100 0x0))))))) (.cut .b 0 (.cut .t 166 (.cut .s 0 (.cut .c 0 (unpack 100
    0x000031a4e031a01e7b01000008e81a00000090800011701000008b8fa120b2193f000000918) (unpack 100 0x0001f01a001a4e000d75a0000d75a8d0100000a180000d701a000d701a8e000d7001f4a01eed220a270b0100000a085d000000a480001e01000009d800013701a0013701a8e120000009d81e0d300000009e83c0b21901000009b8)) (unpack 100
    0x0001f01a0001d01f7aae01d01b000001375a8ebd0001f001375abe0001375a0001375a8e120d240b360a01000009c80001a001a4da00000998140b000d659010000097886000000a080000d7000177001175ace00177001175a01efb01000008b82a0000008d803100000888bb000d6594e0000008e85a0d)) (unpack 100 0x0)) (.cut .t 217 (.cut .t 160 (unpack 100 0x0)
    (.cut .s 0 (.cut .c 0 (.cut .t 0 (.cut .s 0 (unpack 100 0x2) (.cut .t 183 (unpack 100
    0x000d701a000d701a8e31a031a4b031a01b7c000001f4c0100000b38110e160b000100000b38be0051a400000b38051a4e140b260c450a0100000b180001f01c01a01e01a0001e4a7c0100000ad823000000b082f0b0001e0100000ad80001e4a7b0100000ab8210a000117500000a78fb370c0100000a68) (unpack 100 0x0))) (unpack 100 0x0)) (.cut .t 189 (unpack 100
    0x0) (.cut .s 0 (unpack 100 0x2) (.cut .b 0 (unpack 100 0x0001f01a0001f4a7e01a00031a4e7aad0100000c68000100000c780301a400000c78ee001a01e7d24000000c88300b0100000c5800001d4f01e0100000c080301a01e001775ae00000c08180d30000000c183c0ba70a) (.cut .t 214 (.cut .t 199 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x00001f4c0100000cc80000d731a800000cc8120e01a0301a301a4c01a001a4e13000000cb81f0d0100000c88000001e4d7f01a00001d4f7aae01a00001f4e7aad280a2d0c88000000cd8) (.cut .t 0 (unpack 100 0x0) (.cut .t 0 (unpack 100 0x030100000d18301a01e01aad170b0301a01e01aad3000100000d08bee00000d1805001375a01ebaed280b390c) (unpack 100
    0x50100000d5850011701a0011701a8c000d75a0000d75a8e23000000d582f0d50011701a00117001d01f7aec000d75a0000d75a8e29000000d5801d380b50011701a000d75a0000d75a8e19000000d5801d01b2b0c))))) (unpack 100 0x0)))))) (.cut .c 0 (.cut .t 179 (.cut .s 0 (unpack 100 0x000d6) (.cut .b 0 (unpack 100
    0x000001175a01ebb0100000a680001f000d75a01e01a11000000a381d0b39000000a88) (unpack 100 0x0001770100000b08001770001f4c01a0001f01c7aae01a19000000b08290b00177001a0001f4a7e01a10000000b0800001f4e700000ae8110b350c0100000ad80001f01c01a01e31a031a4c16000000ab8220b01aa8000000b18))) (unpack 100 0x0)) (.cut .t 209 (.cut
    .t 184 (unpack 100 0x0) (.cut .s 0 (unpack 100 0x000d6) (.cut .b 0 (unpack 100 0x050100000c3850001d4f001175ae00000c38180e0001175a01ebd01b00001f4e0100000c08110d001e0100000c08003001f4a7ea00000c08140d260b400a01a000013701a001175afe0001175a01ebd1f000000bb82b0bad0a) (.cut .t 208 (.cut .t 192 (unpack 100 0x0)
    (.cut .a 0 (unpack 100 0x00001c01d01f01cde0100000c580001f51a051a4c01a001a4e16000000c58220d0100000c280501a501a4e01a00011701a00117001f4abe150a1a0d2b000000c48370c85000000c68) (.cut .t 199 (unpack 100 0x0) (.cut .t 0 (unpack 100 0x000301a4c3001f4a01cae01a160d1b0b003001f4a7e01add301a01e01a00100000c88bd170b2b0c)
    (unpack 100 0x5001375a5001375a8c01e0100000ce80001c0100000cd800001c4f000d75a0000d75a8c18000000cd8240e36000000ce8420d000001f4d01eac01d01c01c01d01f01c01a000d75a0000d75a8e33000000ce801d420b000000d75a8eba01d01b140c))))) (unpack 100 0x0))))) (unpack 100 0x0))))) (unpack 100 0x0))))) (.cut .t 203 (.cut .t 124
    (unpack 100 0x0) (.cut .s 0 (.cut .b 0 (.cut .t 157 (.cut .s 0 (unpack 100 0x0013701000009c800137001f01e01000009b8110000009c8210d00531a4e7a031000009a8bd170b01a0001f01a0001f4a7e01d130000009881f0b010000096800001f01a7e01b010000089801b0100000868240a290d) (.cut .c 0 (unpack 100
    0x0001160301a4e301a01e7b010000086803100000848bb010000083831093a000000888) (unpack 100 0x0001160001d4f01e010000098800001f01a7ea00000988140d0001a001a4ea0000098801d170b01000009680001e010000093803001375a3001375a8e120000009381e0d01000009183a0a3f0b94090100000908a7000000998))) (unpack 100 0x0)) (.cut .t 153
    (unpack 100 0x0) (.cut .s 0 (.cut .c 0 (.cut .t 174 (.cut .t 158 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x030100000a583001f01a0001f4a7e10000000a581c0b0100000a38350a00001a4e700000a08110b) (unpack 100
    0x00001f4c7e0100000ad80501a5001f01c7aae01a13000000ad81f0b0501a5001f4a7e01a10000000ad80001a0001f4a7eda100b300c0100000a9800001f4c001175a0001175a8e31a031a4c0100000a582b000000a88370b))) (unpack 100 0x0)) (.cut .t 181 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x0301a3001f4a7e0100000be800001770100000bd8fe12000000be81e0d0001770100000bd8001770100000bd8fe20000000be803100000bc8bd390b0100000bb800000d75a0000d75a8e01a00001f4e7aad21000000b882d0bb1000000c08) (.cut .t 189 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x00011701a001170001c01d7f01cda140e01a00301a4e7aad00177500000be80030001d4f7aae001775a0001775a8d1e000000c082a0c6b000000c28) (unpack 100
    0x301a301a4c30001c4d01faa01c100e01a00001c4f01c01a001a4e130a180d000001d01f7caed00000c8801d1a0b00100000c8801d01b110c030100000c68301a301a4e01add1a0b030100000c68bd300001d4f0100000c58110e16000000c6800051a4e7aad2e0b400c630a0100000c38)))))) (.cut .c 0 (unpack 100
    0x00011630100000a8830001175a001f01c001175aee18000000a88240b30001f001175abee00000a8801b1b0c0100000a68000001c4f01c000d75a110e01a001a4c1f000000a382b0b0100000a0800001f4e01a001a4b01000009f80001e01000009b8e000009c8180b360a3b0cd409dd000000a98) (.cut .t 197 (.cut .t 174 (unpack 100 0x0) (.cut .s 0 (.cut .b 0
    (unpack 100 0x0001e0100000b98001a4d000001d4f000d75aee110a0000d7500000b78fd270b0100000b6800001d4f51a051a4e001775a0001775a8d01a24000000b38300b7d000000ba8) (.cut .t 184 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x00001d01f7c31a031a4e0100000bb80001370100000ba8001370001f4c01f01c001175a14000000ba8240e37000000bb8430d00013701a001175a0001175a8e19000000bb8000117500000b98fd360c9e000000bd8) (.cut .t 0 (unpack 100 0x0) (.cut .t 0 (unpack 100
    0x000100000c08001f01c31a031a4e01a130d220b0001f01e0100000c08110d00301a4e700000c080001f01e7aad1d0b370c) (unpack 100 0x0051a4c00001f4c01cad01c01c01d01f51a051a4c220e01a000001175a8c0001175a01cbe180a1d0d000001c01c7daf001175a0001175a8c01e210a01d290b00001d4f001175a01e110a01d01b1c0c)))))) (unpack 100 0x00116)))
    (unpack 100 0x0)))))) (.cut .b 0 (.cut .t 149 (.cut .s 0 (.cut .c 0 (unpack 100 0x00011701a01b01000008180001e01000007e8ea110b2a00000083800001f4e31a031a4b0100000838001a4b200000008582c09) (.cut .s 0 (unpack 100
    0x0000d701a8e000d7001f4a01eed01a003001375a8e3001375a01ebd180a1d0b01a0031a001d01f31aae031a01e7d19000000908250b01000008e8) (unpack 100 0x03001375a3001375a8e01a00001f4e7aad00001d01d01faeda01d130b01000009080000d7001775a000d7001775acd1a0000008e8260b01000008c876000000938))) (unpack 100 0x4000d6594000d6598d))
    (unpack 100 0x0)) (.cut .t 190 (.cut .s 0 (.cut .t 148 (unpack 100 0x0) (.cut .c 0 (.cut .t 165 (.cut .s 0 (.cut .b 0 (unpack 100 0x00013701000009c8051a4b01000009a80001f01a0001f4a7e01a130a180b3b0000009d8) (unpack 100
    0x001f01c01a0001f01c7aae0100000a3800001c01c7f01c000d75a0000d75a8e01a21000000a382d0b0001f000d75a0000d75a8e01a18000000a380001e400000a18eb340c01a00001375a0001375a8c120000009e81e0b01a)) (unpack 100
    0x00001f01c7e0100000a08000001f4c01aaed00000a08170b00001a4e700000a080001f01e7aab1d0c01000009e800001f4c01e01000009b80531a531a4ea000009b8140c0100000998360000009c8420ba0000000a180301a3001f01e7aab01000009880001f01e000d75ae00000968180b360000009a8420c)) (unpack 100 0x0)) (.cut .t 166 (unpack 100 0x0) (.cut .s 0
    (.cut .b 0 (unpack 100 0x0001f01a001a4e51a051a4d051a01d7b00017701a0017701a8d120b170a0100000af800501a4e01a00001f4e7aad0100000aa8200a250b6d000000b48) (.cut .t 0 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x000001d4f7c31a031a4e0100000b480301a01e01aa00000b58140d0001e0100000b38e00000b4805100000b28bd250c5e000000b68)
    (.cut .t 182 (unpack 100 0x0) (.cut .t 0 (unpack 100 0x000100000b98001c01f01c001175a0001175a8e01a1e0d2d0b0001f001175a0001175a8e01a180d0001170100000b88f00000b98000000d75a8ebaed290b4a0c) (unpack 100
    0x0017701a0017700001d4f7caa110e01a03001375a3001375a8e120a170d03001375a3001375a8e120a01d1a0b03001375a3001375a8e120a01d01b1d0c)))))) (.cut .b 0 (unpack 100 0x000001e01a700000af8110d0001f01e01aa00000af80001e4a7d1d0b0100000ad8030100000a8830100000a88bd18000000a98240b69000000b08) (.cut .t 186 (.cut .t 174 (unpack
    100 0x0) (.cut .a 0 (unpack 100 0x000001c4e01c01d01c01c01d160f01c51a051a4e001775a0001775a8d01a0001770100000b0800177001f01a01ea00000b08180d2b000000b18370c76000000b38) (unpack 100
    0x00001c4d7f01c001175a0001175a8e01a000001f4c000d75aee110a160d000001c01d7f01c000d75a140e190a0000d7500000b78fd2f0b00001f000d75abeea01d01b170c0000100000b58bdeb000100000b5800301a4e700000b58110d200b250c3a0a0100000b38))) (unpack 100 0x0))))))) (unpack 100
    0x04000d6590100000a3804000d659800000a08120d010000090832000000b88)) (unpack 100 0x0))))) (unpack 100 0x0))))), ?_⟩
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_17_40 : Covered 5 17 ⟨⟨9,11⟩,⟨4,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨109,126⟩,⟨33,235⟩⟩ := by
  refine ⟨(.cut .t 181 (.cut .t 65 (unpack 100 0x1) (.cut .b 0 (unpack 100 0x011000004a8011000004e8b9) (.cut .s 0 (.cut .t 115 (unpack 100 0x0) (.cut .s 0 (.cut .b 0 (.cut .t 142 (.cut .s 0 (unpack 100
    0x20000d7001775acd000d7001775a000d7001775acd1a0b01000008c80001f01e51a051a4d01a130a180b5309010000086802000d701a000d7001f01e7aeb01000007e8030001f4e7aaadb01000007b83b09400000008084c0d) (.cut .c 0 (unpack 100
    0x03001f01e01000007b80001f01e01aa000007b8140b010000079801b0100000788400000007c8301a01b01000007b801b01a1709670000007d8) (unpack 100 0x00531a531a4d531a531a4dab01a01a1c0000008980001f01e01a00001f4e7aad31a190a1e0b001e51a051a4d051a01d7b010000088800001f01e7d0100000858140a190b3d090100000838950000008a8))) (unpack
    100 0x0)) (.cut .t 138 (unpack 100 0x0) (.cut .s 0 (.cut .c 0 (unpack 100
    0x020013701000009c800137001f01c01e51a31a100000009c8200b00137001f01e01000009b8110000009c8031000009a8bb2e0c0100000998000001e4c01caf01a00001c4f7aae01c010000096829000000988350b00000d75a0000d75a8b01000009481c0a0001e400000918eb310c0100000908e709ec0a) (.cut .t 160 (unpack 100 0x0) (.cut .s 0 (.cut .b 0 (unpack 100
    0x00001d01f01aae31a031a4d0100000a880301a30001f4e7aad100a150b0100000a7800001d01f01aae01a001a4d01a190a1e0b65000000ab8) (.cut .t 168 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0501a501a4e01a5001c01f01c01a00001f4c7aae19000000ac8250d01a00001f4e0100000aa8031a4d17000000ab8230c60000000ad8) (unpack 100
    0x30001f4c7a01e01a5100000b280001f01c51a01eda100d05100000b2801deb05100000b2801d01b110c0001770100000b08001770001a4e700000b08150d280b0001770100000b08fd001770001a4e700000b080001f01e7aad210b370c680a01a)))) (unpack 100 0x2)))) (.cut .c 0 (.cut .t 152 (.cut .s 0 (unpack 100
    0x0001c4f01a00001c4f7aae01a001a4b001a01b7c010000095803001375a3001375a8e01a00001f4e7aac210000009382d0b01000009080001e01a001a4b01000008f800017701000008c8fa120b2d0a320c) (unpack 100
    0x0001c01c01f01e01a00001c4f01eaadb0001e4a01bac00000d701a000d7001f4abe150b1a0c1f0a01a000001c4f7e01cd00000918170b01a6f00000097800031a031a4eab01000008e800011701a8000008c8120b2d000000908390c)) (unpack 100 0x0)) (.cut .t 174 (.cut .t 155 (unpack 100 0x0) (.cut .s 0 (.cut .b 0 (unpack 100
    0x00001f4e0100000a480001f01e0100000a3811000000a481d0d000001d4f000d75aee110a0000d7500000a28fd270b0100000a180001f01e01a00001f4e7aad01a190000009f8250b90000000a58) (.cut .t 163 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x030100000a58301a01a7d30001a4e700000a580001f01e7aad1d0c35000000a68) (unpack 100
    0x00001d01f7e01ddc01d01f01c51a051a4e01a0001f01c01eaadd01b01c000100000aa8bd000001c4d7f001d01f7c01a160e31a0001f01c01e31ad00000aa8170d390b00100000aa80001f01e31aa00000aa8140d031a01d7b2c0c7b0a01a)))) (.cut .b 0 (unpack 100
    0x0001f01e0100000a380000d75a8d0100000a180000d701a000d7001f01e7aed180a1d0b0100000a0800001f4e01000009d8000013701a8eb000009d8150d2a0000009e8360b8a0a) (.cut .t 172 (.cut .t 161 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x0301a01a30001e4c01f01c01a0001c01f01caade1f000000a582b0d01a00001d4f01e0100000a380001f000d75a0000d75a8e15000000a38210d39000000a48450c820a) (unpack 100
    0x00001c4d7f001d01f7c01e01a01a0001c01f01c0001f4c7a01e16000000ab8220d00001c01d7f01c01e100a01d180b00001d4f01eaa01d01b130c030100000a8830100000a88bd180b030100000a88bd30100000a880001175a8d150b270c480a01a))) (unpack 100 0x0))))) (unpack 100 0x0)))))) (.cut .b 0 (.cut .t 135 (.cut .s 0 (unpack 100
    0x00001f4e01a001a4d31a00001f4e31a031a4d100000008581c0b01a3600000086800001f01e7da00000818140b21901000008080050100000778b000007880001f01e0100000758110a160b219320000007983e0d) (unpack 100
    0x000136031a001f01e31aad001175a03001175a3001175a8d120000008481e0b01a0001f01e01da00000818140b01000008085e0967000000858000136501a50001f4e7aab010000076800001375a8abb2709300000007883c0d)) (unpack 100 0x0)) (.cut .t 168 (.cut .t 133 (unpack 100 0x0) (.cut .s 0 (.cut .c 0 (unpack 100
    0x000013701a00137001c01f01eaa110b00137001f01e7a01b110c000001f4e7bacda01000008f80000d701000008d8000d700177001175ac000008d81a0c2d0a320b01a000177001175a01a00001f4e7aab01000008a8030100000878b00000888150b3e0000008d84a0cd2000000928219e1000000948) (.cut .t 150 (unpack 100 0x0) (.cut .s 0 (unpack 100 0x2) (.cut .b
    0 (unpack 100 0x00001000009d8bd000013701a8eb000009d80001f01e7aad210b01000009b800001a001a4eadd00000988170b580000009e8) (.cut .t 166 (.cut .t 157 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x000001d4f7c01a0001c4d01f01c01a100e01a001a4d001a0001f01e7aad100c3e000000a08) (.cut .t 160 (unpack 100 0x0) (.cut .t 0
    (unpack 100 0x000000d75a001f01c000d75aee01a1b0d200b00001f4e0100000a28110d0000d75a0000d75a8e01a00001f4e7aad210b3b0c) (unpack 100 0x30100000a5830001f4c01a001c01f01c0001f4c7a130e21000000a582d0d30001c01d7f001d01f7c01a00001c01d7f01cda100e2a000000a5801d390b30001d4f01a00001d4f7aae16000000a5801d01b280c))))) (unpack
    100 0x0)))))) (.cut .c 0 (unpack 100 0x0001360001c4f01e0100000908000001c4f7e31ad00000908170b0031a400000908031a4b140c01a000177001175a01cf000008d8190b01a0001a0001e4a7b01000008980001e01a700000878110b2c0a310c9f09a8000000918) (.cut .t 165 (.cut .t 0 (unpack 100 0x0) (.cut .s 0 (.cut .b 0 (unpack 100
    0x0001f01e01000009d800013701a00137001f4abe150000009d8210d0001e4a01dab00531a531a4eaddb100a01000009980001a001f01a7e0001f4a01ead0100000968230a280b8c0000009e8) (.cut .t 155 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x00001c4d01f01c01e01a00001f4c001c01f01cae130a180d00001d4f01eaa01d100c000013701a00137001f4abe150d1a0c1f0a660000009f8) (unpack 100
    0x001a001f01c01aae01a0001c01c01f01c01e00001f4c7eaa1c000000a48280d01a00000d75a0001c01d7f01c000d75a140e01a0000d701a800000a28120d39000000a38450b00001f4e0100000a280000d701a800000a28120d27000000a380001d400000a18eb430c01a)))) (unpack 100 0x00136))) (unpack 100 0x0))))) (unpack 100 0x0))))) (.cut .t 161 (.cut .t
    106 (unpack 100 0x1) (.cut .s 0 (.cut .s 0 (.cut .b 0 (unpack 100
    0x0000001d4f7e01d000d75a0000d75a8b01000007f8280000008180531a531a4da000007e8140b0011701a00117001f01e7aed01a00001f01e7daadb010000080800001d4f01e01d01000007e8170a1c0b540901000007c8010001f01e7b110000075801100000738bb11000007282b09300000007683c0dee000000838) (.cut .t 130 (unpack 100 0x0) (.cut .c 0 (.cut .t 143
    (.cut .s 0 (unpack 100 0x3000d75a3000d75a8b3000d75a01bbc001775a01000008c800001c4f01e51a051a4c130000008a81f0b01a0531a531a4b0100000878000100000848baeb24000000898300c) (unpack 100
    0x3000d7001775a000d7001775acb01c00011701a8b0011701a001170001f4e7aeb180c270a01a03100000888bb0100000878620000008e80301a01b010000086803001175a800000848120b270a2c0c)) (unpack 100 0x0)) (.cut .t 145 (unpack 100 0x0) (.cut .s 0 (.cut .b 0 (unpack 100
    0x0301a3001e4a7d01a3001f01e01a00001f4e7aad16000000998220b010000097800000d701a000d7001f4abe150d01a1d0a220b660000009a8) (.cut .t 152 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x000001c4d7f001f4c01e01000009b80531a531a4ea000009b8140d01000009980531a531a4e01a00001f4e7aad190000009b8250c680a) (unpack 100
    0x0001f01c7e01a001a4d0000001c4d7f001f4c100e150a01d1d0b001a01d01bac00001f01c01e01add100b0001f01e01aad001a0001e4a7ddb1c0c350a01000009d8)))) (.cut .b 0 (unpack 100 0x00001f01a0001f4a7e100d001a0001d01f7aae01d130b010000096803001375a3001375a8d120000009381e0b58000000988) (unpack 100
    0x000001c4d7f001d01f7c01a00001f4c7aae01a001a4d0000001d4f7caeda01d130b001a01d01bac0000013701a8ebdeb000013701a8ebd00013701a8e00137001f4a01eed1b0b2d0c420a01a0301a3001c01f01c01eda100d01c00001f01a001a4edd100c150a340000009a8400b0100000968e5000000a08))))))) (.cut .b 0 (unpack 100
    0x0000d70531a531a4d01a5301a3001f01e7aad100000007d81c0b01a300000007e801100000798bb4191100000788560000007f8000d701a000d7001f01e7aed01b51a01a00001f4e01a001a4d100000007c81c0b01000007a84b090110000073801100000738b9180dd10a) (.cut .t 157 (.cut .t 126 (unpack 100 0x0) (.cut .c 0 (.cut .s 0 (unpack 100
    0x00001c4f001c01f7e01a51a051a4b051a01b7c01a000001f4e7ca00000868140b010000085800001f4e01a00001f4e7aab0100000848000100000808b00000818150b39000000868450c930000008b8) (unpack 100
    0x00301a30001c4f001c01c01fae130a180b30001f4e7a01bdc010000086803001175a3001175a8c01000008281c000000848280b6500000088800011701a00117001f01e7aeb010000081800001f4e7000007f8110b37000000838430c419bb0000008a8)) (.cut .s 0 (.cut .t 143 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x0001000009580000d701a800000958120d0000d701a8000009580001f01e7aad1e0b01000009380001f01e01a001a4d100000009181c0b6d0a) (unpack 100
    0x0013701a0013701a8e51a00137001c01f01c01e51a100000009c8200d051a01d7b051a01d01bac00301a4d7b0301a4d301a01d7b100c1e0a01a00001c01c7d01c01f01a0001c01f7aae01d01c00000d75a8d0000d75a0000d75a8d120c210a4a0a4f0b0100000948))) (.cut .t 156 (.cut .t 0 (unpack 100 0x0) (.cut .s 0 (unpack 100 0x4) (.cut .t 153 (.cut .b 0
    (unpack 100 0x03001375a01a001a4d00001f4e7a01ddb01000009080000d7001775a000d7001775acd1a0000008e8260b54000000938) (.cut .t 144 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x00001c4f0001c4d01c01fde31a031a4d031a01d7c00013701a8d0013701a0013701a8d120c210a4d0a) (unpack 100
    0x00001e01c01c01cdd100f001d01f7c01e01a000001c4f7eaadd00001c01f7eaa01d100b00001f4e7a01d01b100c0001a001c01c01f01e01a100d180b0001f01e01aad001a0001e4a7ddb1c0c3d0a0100000958)))) (unpack 100 0x0)))) (unpack 100 0x00137))))) (unpack 100 0x0)))) (.cut .b 0 (unpack 100
    0x01011000007b8b9101100000708b9ed3001d01f01e11a011a4d11a011000007b8bb11a260000007c801100000788bb300001d4f7eaa01d01b0011a001f01e11aad100b150a11a01100000788bb3c09110000076801100000708bd9609b80000007d8) (.cut .t 152 (.cut .t 121 (unpack 100 0x1) (.cut .s 0 (.cut .c 0 (.cut .t 0 (.cut .t 125 (unpack 100 0x0)
    (.cut .b 0 (unpack 100 0x0001f01e01b0100000808051000007e8bb210000008180001b0100000808051000007e8bb1b0000008182709) (unpack 100
    0x000100000858001c01c01f01e0100000858170b001000008580001f01e31aa00000858140b230c01000008380001f01e01a00001f4e7aac0100000808200000008282c0b87000000868001c01f01e01a000001c4f7eaadb001a01b7c01a01a00011701a01cb00000838150b01000008184e09))) (unpack 100 0x0)) (.cut .t 137 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x00001f01e31aad031a01d7b01000008e800011701000008b8001170001f4e01aa000008b8180d2b0a300b540a0001f01e01a001a4d31a000001d4f7e31a031a4d130000009081f0b01000008e8000177001175a01d01a120a170b5b0000009186709) (.cut .s 0 (unpack 100
    0x001c01f01e000001c4d01cafde100a01a001a4d001a0001c01c01f01eda100d180b001a01d01bac00000d701a8dbb0000d701a000d7001e4abd150b1a0c2c0a010000093800013701a001370001c01f7eaa110d00137001e4a01dec2d000000928390b01a) (.cut .t 150 (.cut .a 0 (unpack 100
    0x000001c4f7e01d010000090800001f01e31aadd00000908170c01000008e83c000000918) (unpack 100 0x00001c4f001c01f7e000d75a170d0001d4c001c01d01caf01e000d75a0000d75a8d270b001f01e000d75a0000d75a8d0000d75a01dbb250c0000001c4f7e31add100b0031a4d0001f4e31a031a4d100b1b0c340a0100000928)) (unpack 100 0x0)))))) (.cut .c 0
    (unpack 100 0x042190010000084803001175a800000848120b03001175a8000008480001175a8b1c0c01a0001c01f01e000d75a0000d75a8c1b000000818270b01a0000d701a000d70001f4e7aeb01000007e80311a11a7000007d8110b37000000808430cb909c1000000858) (.cut .t 149 (.cut .t 0 (unpack 100 0x0) (.cut .s 0 (.cut .b 0 (unpack 100
    0x03000d75a3000d75a8d3000d75a01dbb001775a01000008c800001f4e51a051a4d01a130a180b4c0000008f8) (unpack 100
    0x000d70100000948000d70001c01f7eaa31a140d000d700001c01c7d01cdf01e31a16000000948031a4d2c0b000d70001d4f01e31ad00000948031a4d031a01d7b2a0c000013701a8dbb00013701a8d0013701a0013701a8d120b210c330a01000009080031a031a4d031a01d7c130000009081f0b01000008e8)) (unpack 100 0x4219))) (unpack 100 0x0))))) (unpack 100
    0x0))))) (unpack 100 0x0))))) (unpack 100 0x0)), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_17_41 : Covered 5 17 ⟨⟨9,11⟩,⟨4,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨95,126⟩,⟨33,235⟩⟩ :=
  bisect .s 108 node_17_39 node_17_40

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_17_42 : Covered 5 17 ⟨⟨9,11⟩,⟨4,0⟩,⟨2,2⟩,⟨2,0⟩,⟨2,0⟩,⟨95,126⟩,⟨33,235⟩⟩ := by
  refine ⟨(unpack 100 0x0110000033801100000378b9), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_17_43 : Covered 5 17 ⟨⟨9,11⟩,⟨4,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨95,126⟩,⟨33,235⟩⟩ :=
  bisect .c 2 node_17_42 branch_17_41

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_17_44 : Covered 5 17 ⟨⟨9,11⟩,⟨4,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨127,190⟩,⟨33,235⟩⟩ := by
  refine ⟨(.cut .c 0 (unpack 100 0x011000002d801100000308b9) (.cut .s 0 (.cut .t 144 (.cut .t 60 (unpack 100 0x1) (.cut .b 0 (unpack 100 0x0110000043801100000468b9) (.cut .s 0 (.cut .t 99 (unpack 100 0x1) (.cut .s 0 (.cut .b 0 (unpack 100 0x0110000075801100000788b9) (.cut .s 0 (.cut .t 0 (unpack 100 0x1) (.cut .c 0
    (unpack 100 0x0110000080800001f4e000d75a0000d75a8b0000d75a0000d75a8b120c11a11a011a4b11000007c8011000007d8bc510000008185d09) (.cut .s 0 (.cut .t 133 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x00001f4e01000008a80001f01e51aa000008a8140d051a051a4dab01a380000008b800100000868bb) (unpack 100
    0x00001c4f001c01f7e31a130d000d75a0001d4c001c01c01d01cdf01e31a01d000d75a260b001f01e31a01d000d75a0000d75a8b1e0c01000008d8000177001175a01a000001c4f7eaadd01000008a800001f4e01a0001f01e7aad160a1b0c01a4a0000008d8560b))) (.cut .t 0 (unpack 100 0x0) (.cut .s 0 (unpack 100 0x000d6) (.cut .b 0 (unpack 100
    0x00301a4d300001d4f7eaa01d100b01000008680001f01e31a01d001175a140a190b42000000888) (unpack 100 0x0000d7001775a000d7001775acd000d7001775a01dfb000d7001775a01d01b120c000011701a8dbb00011701a8d0011701a001170001f4e7aed180b270c390a01a0531a531a4d531a531a4dac16000000898220b0100000878b10000008e8))))))) (.cut .t 141
    (.cut .t 0 (unpack 100 0x1) (.cut .c 0 (unpack 100 0x011000007e8) (.cut .t 0 (unpack 100 0x1) (.cut .s 0 (.cut .b 0 (unpack 100 0x00001f4e01a001a4d001a0001f01e7aad100b010000085800011711a0011711a8d11a150a1a0b4c000000878) (.cut .t 0 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x00300001c4f7eaadd300001d4f7eaa01d100c24000000888) (unpack 100 0x0017701000008c8001770011701a8000008c8160d001770011701a8000008c80001f01e7aad220b001770011701a8000008c80001f01e7aad0001f01e7a01ddb310c0000001c4f7e51add100b0051a4d00001d4f7e51a051a4d130b1e0c370a0100000888)))) (unpack 100 0x20011659))))) (unpack
    100 0x0)))) (.cut .b 0 (unpack 100 0x0110000070801100000738b9) (.cut .s 0 (.cut .t 138 (.cut .t 113 (unpack 100 0x1) (.cut .c 0 (unpack 100 0x011000007b8011000007d8b9) (.cut .s 0 (unpack 100
    0x0001c4f001c01f7e51a051a4d051a01d7b051a01d01bac000301a4d7bacda010000086800001c01f01ead110000085801100000858bc11a27000000868330b011a01100000818bb110c1100000808) (unpack 100
    0x05311a01d01b01c11a11a01100000838bb11000008182a00000088801100000828bc531a531a4d531a01d7b000001f4e7dabda5301a30001f4e7aad30001f4e7a01ddb1f0000008882b0c1100000868011a4b110000082801100000848bc780911000007d8c9000000898)))) (unpack 100 0x0)) (unpack 100 0x01100000878))))) (unpack 100 0x01100000848)))) (unpack
    100 0x0)) (unpack 100 0x01100000798))), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_17_45 : Covered 5 17 ⟨⟨9,11⟩,⟨4,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨95,190⟩,⟨33,235⟩⟩ :=
  bisect .s 126 branch_17_43 node_17_44

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_17_46 : Covered 5 17 ⟨⟨9,11⟩,⟨4,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨95,190⟩,⟨15,32⟩⟩ := by
  refine ⟨(unpack 100 0x1), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_17_47 : Covered 5 17 ⟨⟨9,11⟩,⟨4,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨95,190⟩,⟨15,235⟩⟩ :=
  bisect .t 32 node_17_46 branch_17_45

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_17_48 : Covered 5 17 ⟨⟨9,11⟩,⟨3,3⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨95,190⟩,⟨15,235⟩⟩ := by
  refine ⟨(unpack 100 0x01100000188), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_17_49 : Covered 5 17 ⟨⟨9,11⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨95,190⟩,⟨15,235⟩⟩ :=
  bisect .b 3 node_17_48 branch_17_47

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_17_50 : Covered 5 17 ⟨⟨9,11⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨191,0⟩,⟨15,235⟩⟩ := by
  refine ⟨(unpack 100 0x0110000068801100000168bc), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_17_51 : Covered 5 17 ⟨⟨9,11⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨95,0⟩,⟨15,235⟩⟩ :=
  bisect .s 190 branch_17_49 node_17_50

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_17_52 : Covered 5 17 ⟨⟨9,11⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨95,0⟩,⟨6,14⟩⟩ := by
  refine ⟨(unpack 100 0x1), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_17_53 : Covered 5 17 ⟨⟨9,11⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨95,0⟩,⟨6,235⟩⟩ :=
  bisect .t 14 node_17_52 branch_17_51

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_17_54 : Covered 5 17 ⟨⟨9,11⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨95,0⟩,⟨236,0⟩⟩ := by
  refine ⟨(unpack 100 0x0), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_17_55 : Covered 5 17 ⟨⟨9,11⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨95,0⟩,⟨6,0⟩⟩ :=
  bisect .t 235 branch_17_53 node_17_54

set_option maxHeartbeats 600000 in
private theorem branch_17_56 : Covered 5 17 ⟨⟨9,11⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨47,0⟩,⟨6,0⟩⟩ :=
  bisect .s 94 branch_17_38 branch_17_55

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_17_57 : Covered 5 17 ⟨⟨9,11⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨23,46⟩,⟨6,0⟩⟩ := by
  refine ⟨(.cut .s 0 (.cut .t 0 (unpack 100 0x1) (.cut .s 0 (.cut .b 0 (.cut .t 120 (.cut .t 34 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x200501a4d7b01a0001d4a7b01000007580001f01d31a031a4b01a0001d4000006f8eb230000007282f0e01a0301000006d801b01000006b8000011701a8b01be00000688180e340a390d01a9609010000058802000d701a000d701a8b000d7001f4a01bee01000002b82c09310000002d83d0d) (.cut .c 0 (unpack 100
    0x0001f01b01a0001f01b7aae31a19000000258050100000258b000002681509) (.cut .s 0 (unpack 100 0x0500001f4d7baa01a000001d4e7f01d01a100a150b010000051800001d4b31a031a4b100000005181c0e01000004f80000d701a000d701a8b01a00011731a01bbaee250000004f8310d01000004b89c000000558) (unpack 100
    0x00001d4f001d01f7b01a00001d4f7aab01a0000001d4f7aabda100e01a0000100000458bb0301a40000045801b110e230a280d01000004386f0000004a8))))) (unpack 100 0x0)) (unpack 100 0x0)) (.cut .b 0 (.cut .t 70 (.cut .t 30 (unpack 100 0x0) (.cut .s 0 (.cut .c 0 (unpack 100
    0x00001b01f7e0100000208140000002180301a301a4e0100000218140000002382009) (unpack 100
    0x0001a001a4b0001d01b01faa01b100e01000003e800001a4b01a0001b01f01a001a4b100000003c81c0e2a0a2f0d01000003a86500000040800001d01e01daf0100000458170b0301a4000004580001d01f7aab1a0e01a0501a000d75a0000d75a8b0000d75a01bbe220a270d01000004087209)) (unpack 100
    0x0301a30001d01f7baade51a310000036803100000368bd01000003583700000039800001d4b001d01b7f01a001a4b01a00001d4b01f01a01b100000003d81c0e01a0001b01f000d75a01b31a031a4e1a0a1f0d01000003886c0000003e878090531a40000020800100000208b91b0d))) (unpack 100 0x0)) (.cut .t 0 (unpack 100 0x1) (.cut .s 0 (unpack 100
    0x00000005975000098c8fe01000098b80001e400008718eb01000086380001e0100006268e000062e8180b000001f400004ed8eb0100004ec81b0000054d801b2a0e01000040e88a0000099e8960c01a019a10d01a) (.cut .t 0 (unpack 100 0x0) (.cut .c 0 (.cut .s 0 (unpack 100
    0x0050100003b2801e0100003b0800010000382801ee00003838180b01000038080001000030b80001775a8e01000030981f0000030c82b0b000100002d6800100002ba8bb0100002b9822000002d7801b310e0100002708ac000003b38b80c01a) (unpack 100
    0x0050100001b4800001f4e700001aa8110b0100001a9800001f4e01000018d8110000018e81d0b0001f0100001828031000017a8bb01000017982500000183801b340e01000016388d000001b58990c01a)) (unpack 100 0x0)))))))) (.cut .t 0 (unpack 100 0x1) (.cut .s 0 (.cut .b 0 (.cut .t 52 (.cut .t 25 (unpack 100 0x1) (.cut .s 0 (unpack 100
    0x00001d4b01f01b01e01000002e80000d75a8d01000002c82e0000002f8419219011000001c8419219110d) (.cut .c 0 (unpack 100 0x011000001a8011000001b8b9) (unpack 100
    0x03000001d4b7fae0001d01f7eab01000002880001a400000288ed33000000298301a3001b01f01e01bda100d01a1b090100000268680000002a8020000d701a8e000d701a000d701a8e120b01000002b8000001b4f7e001e4b31a01a160000002b8220d51090100000288600000002d86c09)))) (unpack 100 0x0)) (.cut .t 0 (unpack 100 0x1) (.cut .s 0 (.cut .t 0
    (unpack 100 0x0) (.cut .c 0 (.cut .s 0 (unpack 100 0x2) (.cut .s 0 (unpack 100 0x4) (.cut .t 0 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x030100000a58001a4b000001f4a7b01000009e8140a051000009b8bb260e01000009a845000000a68) (unpack 100
    0x00002b70100011f5801e0100011ce8000010000e298bee0000e418180b010000e288050100008ce801e0100008c6818000008cf8240b0002b70100008a4801b0100007ae81c000008a5805100005c38bb350e0100005c28ad000011f68b90c01a01a))))) (unpack 100 0x0))) (.cut .t 0 (unpack 100 0x0) (.cut .c 0 (.cut .s 0 (.cut .t 0 (unpack 100 0x0) (.cut
    .b 0 (unpack 100 0x020031a4b01000008e800011701a0011701a8b01000008a81c0000008c8280e00011701000008b8f000008c803100000888be260b0100000878710976000000908) (.cut .t 0 (unpack 100 0x0) (.cut .s 0 (.cut .t 0 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x0001e0100003768000001f4a7ea000034d8140b01000034b80001b0100002c88e00002e68180e0002f7001175a01e0100002e1819000002e3801e280b01000027b882000003778) (.cut .t 0 (unpack 100 0x0) (.cut .t 0 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x00000011750007ef38fe010007ef28000c175000786c8fe01000786b83700007f008430b01a000010000f908bbe00014158180e01a030100013848001000135b8be01000135a80001f01000094a8e000094b8180e3e0000138584a0b) (unpack 100
    0x000000a7701000be218f000be228190b1e0c01a260e01a003010001d8580000d750001d818fc010001d8080002f750001d6c8fc010001d6b801c010001d05801c010001b28803100014918bc01000149087200001d8687e0e01a860b)))))) (unpack 100 0x2))))) (.cut .t 1053 (.cut .b 0 (unpack 100
    0x00001f001375a01b0100000738030100000708baee030100000708ba01e110b01000006e8470000007580001f4b01000007880001f01b0100000768110000007781d0e001a000137500000748fe150b0100000738550901000006c8b6000000798) (.cut .t 293 (unpack 100 0x0) (.cut .s 0 (.cut .b 0 (unpack 100
    0x0000100001988bb01000019780001000018080000d7500001798fb010000178826000001818320e00001e4f01000017d8110a05100001628be230b01000016187f000001a18) (.cut .t 600 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x0000d701000032680001e400003048eb0100003038000001775000029c8fb01000029b81c000002b68280e05000d75a01e0100002a9815000002ab801e240b7d000003278) (.cut .t 696 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x0001f01c01a0001f01c7aae01a00001f4e7aac01000034f803100003498bc01000034880001a001a4ea000032a8140c0100003288680000035280301a301a4c0100002d48000257500002d08fc0100002cf801c32000002d683e0e) (.cut .d 0 (unpack 100
    0x0001f01c01a01a00100003628bc0100003618031000035c8bc01000035b80000d701000033b8031a4c0100003398000117500003348fc01000033383a0a3f0b0001d701000033a8f000033b801b1c0c0100003168a8000003658) (.cut .t 937 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x0001e0100003de8ea00000d731a8eb00003ab8150b) (unpack 100
    0x501a501a4c01000041b800001c4f31a031a4c001f75a170000041b8230e0001f750000419801e120c01000041880002f731a01eb00004108150c01000040e80001c003d75a0003d75a8e01a00001e4f002f75a0002f75a8e180a1d0c0100003dd80001d7500003d68fc0100003d585e000003e186a0b))))))))) (.cut .b 0 (unpack 100
    0x000001f4000015f8eb01000015e80001b0100001488e000014e8180e001000014b803100001378be180b01000013685d000001668) (.cut .t 742 (.cut .t 485 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x00001f4e010000262801b01000024e80000100002118bb010000210818000002218240e0010000218800100001e68be180b62000002638) (.cut .t 547
    (unpack 100 0x0) (.cut .a 0 (unpack 100 0x00001f01a7e001a01e7c010000279801c010000276805100002658bc0100002648410000027b80000d7010000234803100002318bc010000230801c29000002358350e) (.cut .d 0 (unpack 100
    0x0531a531a4c0100002868000137500002838fc01000028280001c01c01f01c01000027080001175000026d8fc01000026c8320a370b0010000270801bec01000025b884000002888) (unpack 100
    0x50100002e5850301a4e700002e58110c0100002e3805001f75a5001f75a8e12000002e081e0c0100002de800001c01f001175aee0001175a01ebc0100002c6805100002c28bc0100002c183f000002c884b0b0001f001175a0001175a8e0100002c681f000002c88000117500002ac8fb3c0c0100002ab8)))))) (unpack 100 0x0)))))) (unpack 100 0x0))) (unpack 100
    0x0)))))) (.cut .b 0 (unpack 100 0x011011a41911000002481109101100000198b9ed2609110000016835000000288) (.cut .t 0 (unpack 100 0x1) (.cut .s 0 (.cut .t 0 (unpack 100 0x0) (.cut .c 0 (.cut .s 0 (.cut .t 473 (.cut .b 0 (unpack 100
    0x000013701a0013701a8b01a001a4e01a0001000005d8001a4e110000005e81d0b01000005b849000000608419580000006b8) (.cut .t 192 (unpack 100 0x0) (.cut .s 0 (unpack 100 0x4) (.cut .b 0 (unpack 100 0x00051a4b0100000d580001b400000d08ee0100000ce800030100000c68baee11000000ce81d0b4c000000d88) (.cut .t 315 (.cut .t 258
    (unpack 100 0x0) (.cut .b 0 (unpack 100 0x00051000011c8bb01000011b800010000112801b01000010e818000001138240e001000010e803100001038be180b5c000001208) (.cut .t 275 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x000001e4c7f31a031a4c010000124801c010000120800001c4f01a01c010000116801c1a000001188260e540a) (unpack 100
    0x301a51a051a4c01000013880000137000d75acc0100001338190a1e0b001a03100001308bb110c01000012f80001c01f001375a01c01000012980001c0100001258e00001268180b000100001258b0000126801b180c530000012b85f0e0100001208))))) (unpack 100 0x0)))))) (unpack 100 0x0)) (.cut .t 285 (.cut .b 0 (unpack 100
    0x00501000005485001b0100000538e00000548180e001a00100000528be110b0100000518460000005580001f4b01000005c8031a4e01a0301000005a8001a4e110000005b81d0b010000058845099b0000005d8) (.cut .t 154 (unpack 100 0x0) (.cut .s 0 (.cut .b 0 (unpack 100
    0x000100000c88031a4b0100000c68000100000c2801b0100000c0818000000c38240e00100000c08000137500000bb8fe1c0b0100000ba86d000000c98) (.cut .t 238 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x000177010000106803100001038bb01000010280001f0100000fb801b0100000f881b000000fc8270e00100000f8801eeb61000001078) (.cut .t 251
    (unpack 100 0x0) (.cut .a 0 (unpack 100 0x00011731a0011731a8c0100001098000177500001078fc01000010680001f731a001f731a8c0100000fe800100000fc8bc29000001008350e700a) (unpack 100
    0x00001c4e01caf51a01c01000011b80001a00001e4f7aac01000011681a0a1f0b000100001178ba01b110c010000113800001c4f01a01c01000010e800011701000010a8fa120b001a0001f400001088eb140c45000001108510e0100001078)))))) (.cut .b 0 (unpack 100
    0x000001175a8b0100000a680001f0100000a48001a4b140a190e0100000a280000d70100000a18001a4e15000000a28210b61000000a88) (.cut .t 224 (.cut .t 193 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x000001375a8b0100000ce80001b0100000c88e00000cb8180e00100000c88000117500000c28fe1c0b51000000d18) (.cut .t 203 (unpack 100 0x0)
    (.cut .a 0 (unpack 100 0x00011701a0011701a8c01a03100000d28bc0100000d1800001f4c0100000cd801c14000000ce8200e500a) (unpack 100
    0x001d701a001d7001e01f7aec0100000de80001a001a4c01ad00000dd8170b000100000dc8b00000dd801b180c01a00001f4c0100000d78050100000d58b00000d68150b050100000d58b00000d680000d7500000d38fb260c54000000d88600e0100000d28))))) (unpack 100 0x0)))))) (unpack 100 0x0))) (unpack 100 0x0))) (.cut .t 0 (unpack 100 0x0) (.cut .c 0
    (.cut .s 0 (.cut .t 197 (.cut .b 0 (unpack 100 0x03000d701a000d701a8e000d701a01ebb01000004d8290000004f821938000000508) (.cut .t 136 (unpack 100 0x0) (.cut .s 0 (unpack 100 0x2) (.cut .b 0 (unpack 100 0x030100000928001a4b01a0001f31a01baade01000008e8000001000008a8baee110000008e81d0b4e000000938) (.cut .t 186
    (.cut .t 166 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x000001f4a7b0100000ae8050100000ac80001f4a7b0100000aa81e000000ad82a0e00100000a9801eeb52000000b08) (unpack 100
    0x0001e01c7f01c0100000b98001a4b001a01b7c0100000b680001f01c0100000b58001a4b001a01b7c20000000b682c0e0100000b180001f01c51a001775a01c0100000b0800051a4c700000ae8110e330a380b0100000ac8))) (unpack 100 0x0)))))) (unpack 100 0x0)) (.cut .t 168 (.cut .b 0 (unpack 100
    0x000001f4b01e01a001a4b01000004581d000000478000d6590001f01b01aae00001e4f7a01edb010000049826095a0000004b8) (.cut .t 115 (unpack 100 0x0) (.cut .s 0 (.cut .b 0 (unpack 100 0x0301a01b010000086800031a4b7aae0100000838000001f4a7ea00000838140b010000080849000000888) (.cut .t 152 (unpack 100 0x0) (.cut .b 0 (unpack
    100 0x00001f4b01000009f80001f01000009d8001a4b01a170000009e8230e001000009b801eeb480a) (unpack 100 0x000011731a800000a78120b00011731a800000a78031a4b180c0100000a58000100000a4800000d75a8abb001a01b7c21000000a582d0e0100000a180000d701a000d7001e01f7aec0100000a080001f01c01a001a4c100a150e3b0a400b01000009d8)))) (.cut
    .s 0 (unpack 100 0x000d6) (.cut .b 0 (unpack 100 0x0001a001a4b51a051a4e01000007780001f01000007680001f0100000758e00000768180e2a000000778360b570000007a8) (.cut .t 149 (.cut .t 135 (unpack 100 0x0) (unpack 100
    0x000d70100000948001a4b001a000137500000928fb150c010000091800013701a01b01c01a110a160e01000008f80031a01c01a0000d7001775a000d7001775acc1a0a1f0e2d0a320b01000008c80000d701000008d800011701a0011701a8b120a170e01a0001f0100000898031a4e140a190b4a0a4f0c)) (unpack 100 0x0))))))) (unpack 100 0x0))) (.cut .s 0 (unpack 100
    0x0021901a7c01a) (.cut .t 0 (unpack 100 0x0) (.cut .b 0 (.cut .s 0 (unpack 100 0x00001e0100014e080001e01f31a010001016801e17000010188230b01000100980006b7010000c25801b1200000c2681e0e010000a55800013701000097980001f7500009768fe01000097580000d7500007228fe3b0000097a8470b0100007218c0000014f88cc0d01a01a01a) (.cut
    .t 0 (unpack 100 0x0) (.cut .s 0 (unpack 100 0x000d6) (.cut .t 6189 (.cut .t 755 (unpack 100 0x0) (.cut .c 0 (unpack 100 0x0001000040580000d7500003ce8fb0100003cd80001b400003908ee01000036380001f01e010000343800100002f48be1e0000034482a0b6e000004068) (.cut .t 1782 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x000001f4a7d010000a138000000d75a8db0000a108150e010000a0e803010000a018000357500009fe8fe1c00000a028280d0100009fd80001f0100008fa801e11000008fb81d0d0100008f68000043731a8d010000799801d010000790801d250000079b8310ecd00000a158) (.cut .t 2552 (unpack 100 0x0) (.cut .d 0 (unpack 100
    0x0000d7010000d9480001f4a7d010000d92801d010000d738000437010000ba68f0000ba78190d000117010000b5880510000b438bd010000b4282600000b5980003d7500009f98fd430b9300000d958) (.cut .t 3754 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x0006770100011e980001e01f700011e78110d0100011e68030100011da8000257500011d88fd1c000011db8280e0100011d780000100011a18bee00011b08180d0100011a088a000011ea8000001f40000eab8ee1100000eb581d0d) (unpack 100
    0x001000182c80001e01f700018278110d010001826803010001810801de00018118180e01000180b80001f0100017c3801e11000017c481d0d0100017a880004f70100012ad801e01000129d81c000012ae8280d))))))))) (unpack 100 0x0))))) (unpack 100 0x0)))))))))))), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_17_58 : Covered 5 17 ⟨⟨9,11⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨23,0⟩,⟨6,0⟩⟩ :=
  bisect .s 46 node_17_57 branch_17_56

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_17_59 : Covered 5 17 ⟨⟨9,11⟩,⟨2,2⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨23,0⟩,⟨6,0⟩⟩ := by
  refine ⟨(unpack 100 0x00110000006801100000068b91809), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_17_60 : Covered 5 17 ⟨⟨9,11⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨23,0⟩,⟨6,0⟩⟩ :=
  bisect .b 2 node_17_59 branch_17_58

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_17_61 : Covered 5 17 ⟨⟨9,11⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨11,22⟩,⟨6,0⟩⟩ := by
  refine ⟨(.cut .b 0 (unpack 100 0x0110000006801100000078b90110000008801100000088b91809) (.cut .s 0 (unpack 100 0x0) (.cut .s 0 (.cut .t 0 (unpack 100 0x1) (.cut .s 0 (.cut .b 0 (.cut .t 0 (unpack 100 0x0) (.cut .t 0 (unpack 100 0x0) (.cut .c 0 (.cut .t 4915 (.cut .t 654 (unpack 100 0x0) (.cut .d 0 (unpack 100
    0x0001f01000030080001f400002e18eb0100002e08001000028f8bb35000003018) (unpack 100 0x00004f75000132c8fe01000132b801e01000119880001f010000f0780310000f038be010000f0280001f40000e078ee3500000f088410b010000e0680001f01a0001f4a7e010000917801e1d000009198290b0100008b88))) (unpack 100 0x0)) (unpack 100 0x0)))) (unpack
    100 0x0)) (.cut .b 0 (.cut .t 0 (unpack 100 0x0) (.cut .s 0 (unpack 100 0x0000100001ad803100001ab8be0100001aa80001e400001a38eb0100001a080001f010000187801e110000018881d0b01000018580001b010000125800100001178bb1b000001298270e01000011689c000001ae8a80d01a) (unpack 100
    0x00531a531a4b01000007c80001e01f7000007a8110b010000079803010000070801be00000718180e01000006e8590000007e8650d01a))) (unpack 100 0x0)))) (.cut .t 0 (unpack 100 0x1) (.cut .b 0 (.cut .s 0 (.cut .t 0 (unpack 100 0x0) (.cut .t 0 (unpack 100 0x0) (.cut .c 0 (unpack 100
    0x00001f4b01000004d800001f4b01a0001f4a7b130000004a81f0e01000004883e0000004e80001f01b01000005880001e01f31aa00000588140b01000005680001a01b700000538110e0100000518520000005985e09) (unpack 100 0x00000004f7500008ce8fb0100008cd801b01000065e82900000a168350e3a0d01a01a01a01a019)))) (.cut .t 636 (.cut .t 48 (unpack
    100 0x0) (.cut .s 0 (unpack 100 0x2) (.cut .c 0 (unpack 100 0x0001b01f01a0001e01f7aab01a0001f01a0001f4a7b100a150e51000003183c0000003580001b01f01a001a4b01a03100000398be01000003882a0000003c83609) (.cut .s 0 (.cut .t 353 (.cut .t 222 (unpack 100 0x0) (.cut .c 0 (unpack 100
    0x0001a001a4e010000111801b01000010e80301a3001f4a7ed00001038170b01000010180001b0100000e8800100000df8bb1b000000eb8270e71000001138) (.cut .t 269 (unpack 100 0x0) (.cut .d 0 (unpack 100 0x00001d4f01000012280000d701000011e8f000011f8190d001a001000011a8bd110b0100001198000001f4a7da00001108140b65000001238) (unpack
    100 0x001e01000016080001a001a4e01000015a8140000015c8200d00001f4d01a01e0100001598170000015b80001f01a0001f4a7e100000015681c0d430b01000015480001f01d01a01e01000014680001e01f31a01ed00001438170d320000014883e0b0100001418))))) (unpack 100 0x0)) (.cut .t 193 (.cut .t 147 (unpack 100 0x0) (.cut .c 0 (unpack 100
    0x0001e01f001175a31a031a4b0100000a5800001e4f700000a18110b0100000a080001f01a001a4b010000097800100000948bb24000000998300e74000000a88) (unpack 100
    0x000100000c08bd0301a400000c0801d110b0100000be800011701a0011701a8d12000000b981e0b0100000b780001f01a001a4d01a0001f0100000ad8001a4d14000000ae8200b0100000ab8000001175a8db00000a88150b57000000af8630e0100000a68))) (unpack 100 0x0)))))) (unpack 100 0x0))) (unpack 100 0x0)))))), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_17_62 : Covered 5 17 ⟨⟨9,11⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨11,0⟩,⟨6,0⟩⟩ :=
  bisect .s 22 node_17_61 branch_17_60

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_17_63 : Covered 5 17 ⟨⟨9,11⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨5,10⟩,⟨6,0⟩⟩ := by
  refine ⟨(.cut .s 0 (.cut .s 0 (.cut .b 0 (.cut .t 0 (unpack 100 0x0) (.cut .t 0 (unpack 100 0x0) (.cut .t 0 (unpack 100 0x0) (.cut .c 0 (unpack 100
    0x0001f01000015b801e01000015880001e400001558eb0100001518030100001418051000013f8be18000001428240b01000013e80001b01000011d800100001108bb1b000001218270e01000010f89c0000015c800001f4b01a01b010000046817000000488230e) (.cut .d 0 (.cut .t 13926 (.cut .t 903 (unpack 100 0x0) (.cut .c 0 (unpack 100
    0x0001000046f801b01000042b800100003888bb25000004708) (.cut .t 2896 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0001d01f002b75a31a031a4d010000d1d801d010000d00801d3100000d208) (unpack 100
    0x00004f75a8d010003664801d0100036468031000345c8bd01000345b80000d70100020b98f00020ba8190d03000d75a3000d75a8d010001e7380010001e6a8bd010001e69801d010001dce84000001e758000537500016388fd5d0b0100016378))))) (unpack 100 0x0)) (unpack 100 0x0)))))) (unpack 100 0x0)) (unpack 100
    0x00001d01b01f01b01e51a051a4d01000002580001d4000001e8ee01000001d80001e400000188ed010000015857000000278630c)) (unpack 100
    0x0010001d01f7e11a01d11000000881a091f0000000a800000001e4b7daf01e01000000d800001f4e7000000b8110d01000000a8390000000e80001d4f01a01e01000000e80301a301a4eaadd01000000b83009790000001088509b40c)), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_17_64 : Covered 5 17 ⟨⟨9,11⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨5,0⟩,⟨6,0⟩⟩ :=
  bisect .s 10 node_17_63 branch_17_62

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem accepted_5_17 : Covered 5 17 (initial 4 ⟨9,11⟩) :=
  branch_17_64

end FivePrimeRatios

open FivePrimeRatios

theorem OMA.solution : OMA.R_OeisA63880_unique_primitive_108_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro s t a b c d f hs ht hrs hst ha hu hb hc hd hf
  change value 3 a * value 5 b * value 17 c * value s d * value t f ≠ 2
  exact apply_tree (q := 5) (r := 17) (u := 4) (X := ⟨9,11⟩)
    (by decide) (by decide) hs ht hrs hst ⟨ha, Or.inr hu⟩ hb hc hd hf (by decide)
    (by decide) accepted_5_17

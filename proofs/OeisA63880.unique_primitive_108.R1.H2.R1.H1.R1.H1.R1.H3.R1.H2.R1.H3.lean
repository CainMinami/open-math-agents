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
private theorem node_17_0 : Covered 5 17 ⟨⟨12,0⟩,⟨8,0⟩,⟨4,0⟩,⟨2,2⟩,⟨2,0⟩,⟨68,68⟩,⟨6992,17475⟩⟩ := by
  refine ⟨(.cut .c 0 (unpack 100 0x0) (.cut .t 8754 (.cut .t 7248 (unpack 100 0x0) (.cut .b 0 (.cut .t 7952 (.cut .a 0 (unpack 100 0x000310001cde8bd010001cdd801d1b00001ce68) (.cut .t 7593 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0001d010001e458e0001e4e801d) (.cut .c 0 (unpack 100
    0x00001f75a0001f75a8b01a01b010001e60800067750001e5d8fb010001e5c801b010001e4e80002b750001e258fb010001e2486500001e638) (unpack 100
    0x0501a4d501a5001f4a7ddb31a031a4b010001f0d8000537010001f088f0001f098190b0000d7010001f05801b010001f0381c00001f06801b2b0d010001efe80001d010001ef9801d1100001efa81d0b010001ef08000006d750001ec58fd1200001ece81e0b010001ec48))))) (unpack 100 0x0)) (.cut .t 7767 (unpack 100 0x0) (.cut .a 0 (.cut .t 8088 (.cut .c 0
    (unpack 100 0x003002f75a8c010001ee380001f40001ee08ec010001edf801c010001ec883c00001ee580010001e588bc) (unpack 100
    0x3000d75a3000d75a8d3000d75a01dbc010001f96800011750001f928fc010001f9180001c01f31a031a4c010001f8c80001f40001f888ec2a00001f8e8360d010001f8780002f751a010001f7880001f40001f708ed2200001f7a82e0c010001f6f805010001f03801d010001ef981800001f048240c)) (unpack 100 0x0)) (.cut .t 8165 (unpack 100 0x0) (.cut .t 0 (.cut
    .a 0 (unpack 100 0x00301a3001f4a7d0100020a3801d010002098824000020a58300c00017751a01c01000208080000d75000207c8fc01000207b800100020628bc01000206184700002082800071750001fe68fc640d) (unpack 100
    0x0000001d7500020f58fc120b0100020f4800035751a01b0100020bb8000597500020b98fb01a00100020b48bb0100020b380001f400020a48eb0100020a3801b010002073867000020bd8730c980d)) (.cut .a 0 (unpack 100
    0x0000597002b75acd00597002b75a01dfc010002146803100021418bc010002140800011701a01c01000213b801c180000213d8240d010002136803010002126801d01000211b818000021278240c9b00002148801c01d) (.cut .c 0 (.cut .b 0 (unpack 100 0x0) (.cut .t 8545 (.cut .a 0 (unpack 100
    0x00017731a0017731a8c01000211480001175000210f8fc01000210e801c3a000021168) (.cut .t 8486 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x000897003b75a01b31a01b01000213d805100021378bb01000213683600002140801b) (.cut .a 0 (unpack 100 0x000597002b75a01c010002146803100021418bc010002140830000021488) (unpack 100
    0x0049701000216080049700b3731a00b3731a8b12000021608220c006775000215e80006775000215e8fb01000215d8050100021598031a4b01000215781b0000215a8270c030100021578b000215880001f400021528ec250b0100021518))))) (unpack 100 0x0))) (.cut .b 0 (.cut .t 8582 (.cut .a 0 (unpack 100 0x000a77010002138801d01000212d81c000021398)
    (.cut .t 8543 (unpack 100 0x0) (unpack 100 0x0001d4b01f01b31a031a4d001775a03001775a3001775a8d120000218581e0b01a000357500021828fb010002181800000d7001175acd01000217b8190000217d8250b03010002178801b01000217681800002179801b270d01000217080501a501a4d01000216a8000b37500021608fd250000216c8310b))) (unpack 100 0x0))
    (.cut .t 8628 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x00001f4c01a00001c4f001f4cda100d51a051a4c0100021e080001d400021dc8ec0100021db8050100021d5805100021d08bc18000021d68240d0100021cf8000100021bf80001f400021b58ed1b000021c08270ca8000021e38) (.cut .t 8680 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x00013701a0013701a8b01a00061701a01dbaeb01000220b80005970100022058f00022068190b0001f01b006775a01b01a03100022008bb0100021ff82b00002203801b3a0d0100021f98003002575a8d0100021f3801d18000021f58240bbc0000220f8) (.cut .t 8708 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x000477001775a00477001775acd002b75a0002b75a8c010002215801c01000221080351a01c010002209805100022058bc1e0000220b82a0d70000022188) (.cut .t 8726 (unpack 100 0x0) (.cut .c 0 (unpack 100
    0x000001b4f7c0001c4f001f4cdb010002225800004975a800022258120b00001b01b7f01b004975a1400002225801b230c01a0000d701a01cbaeb010002221800011701000221e8051000221c8bb01000221b8260000221f8320c0001c01000221b8e000221d801c1b0bd2000022268) (.cut .t 8737 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x0001d51a051a4c0100022278170a0001d400022228ec) (unpack 100
    0x00001c4b7f0001d4b01fac001f01c7b001175a0001175a8d0001175a01dbb0001175a01d01bec00000177002575acdfb120c170a51000222e8000177002575a01d51a051a4c18000022308240b01000222d80001a001b01f01b01add001a01d7b01a05100022288bb0100022278360000222b8420c)))))))))))))))))))) (unpack 100 0x0))), ?_⟩
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_17_1 : Covered 5 17 ⟨⟨12,0⟩,⟨8,0⟩,⟨4,0⟩,⟨3,0⟩,⟨2,0⟩,⟨68,68⟩,⟨6992,17475⟩⟩ := by
  refine ⟨(.cut .c 0 (.cut .t 9544 (.cut .t 7941 (unpack 100 0x0) (.cut .b 0 (.cut .a 0 (unpack 100 0x000000d750001f068fe1200001f138) (.cut .t 8599 (.cut .t 8357 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0001f70100020b580000d7500020a68fe20000020b68) (unpack 100
    0x301000219680006775a8b010002194801b01000218e8000001770100021838f00021848190b01b210000218682d0e01000217e80501000217d801ee000217e8180b01000216d80001f701000214980001375000213a8fe200000214a82c0b0100021398))) (unpack 100 0x0))) (.cut .a 0 (unpack 100
    0x00001a4c01000223480002575000222f8fc01000222e8000004975a8c010002223801c18000022258240e01000221e8000100022128000677500022028fe1c000022138280c01000220180001e400021888ec0100021788ae000022368) (.cut .t 9054 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x000177001375a01c010002431801c01000242b80001c01000241e801c110000242081d0e010002418800001e4f01000240b80001f400023f98ee210000240c82d0c0100023f888c000024338000001d75000235f8fe120000237181e0c) (.cut .b 0 (unpack 100
    0x0001000247a803001375a8000247a8120b01b01000247880003b7500024718fb01000247080301000246783001f005375ab00024678150b01b010002465801b34000024688400e01000245e80001e4000245d8eb01000244980001f010002420801e110000242181d0b01000240e8dc0000247b8) (.cut .t 9390 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x0301a01c0100024e88000117500024e28fc0100024e180001c0100024d5801c11000024d681d0e0100024ce8030100024c0801ee00024c18180c73000024ea8) (.cut .t 9451 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x0009d7000d75a009d7000d75acb01a01b01000251b8000617500025158fb010002514805002b75a01b01a000497500025088fb010002507801b2c0000250b8380e01000250080001f0100024ff80001f400024ec8ee1e0000250082a0bb90000251f8) (.cut .t 9485 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x0001f01c01a0001f4a7c010002527801c01000252080001c010002513801c110000251581d0e4b000025298) (.cut .t 9505 (unpack 100 0x0) (.cut .d 0 (unpack 100
    0x00017751a01a001a4b000477000d75aca01b120c010002531803001375a3001375a8c120000253181e0b01000252f8000597007f75a01b01000252b801b0100025288260000252d8320c0001f701a01c0100025288150000252a801c240bbb000025358) (unpack 100
    0x03000d75a8b3000d75a01bbc010002546805010002545801ce00025468180b0100025438005001a4000253f8eb01b01000253d81e0000254082a0c00031a4c01000253c8110000253e801c200b0100025368))))))))))))))) (unpack 100 0x0)) (.cut .t 12319 (unpack 100 0x0) (.cut .b 0 (.cut .t 14547 (.cut .a 0 (unpack 100
    0x0000d701a01d0100031f9800100031e08bd0003b701a003b7001f4abd0100031d581f000031d780000d7500031bd8fd3c0e0100031bc80001f01000304080002f7500030208fe1f0000304182b0d9b000031fb8) (.cut .t 13350 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x03000d75a01d010003656800100036388bd0001d01000362b8e000362d8001000360e8bd250e01000360d8550000365880000d701000344e800100034278be1c0000344f8280d) (.cut .c 0 (unpack 100
    0x0001770100036988001770011731a800036988160b010003696800001e4f700036928110b010003691801b0100036838000001f4a7b01000366c80001d7500036678fb010003666801b320000366e83e0e01000365880001e400036568eb01000362b80001e400035d08eb0100035a68df000036998) (.cut .t 14249 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x0001d0100037f680001e01f0100037d6811000037d781d0d00031a4d0100037c8811000037cb801d200e53000037f88) (.cut .t 14392 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x00001d4e001d01e7f010003888800001e4f7aad0100038868000ad70100038668f00038678190d0301000385a801d0100038588180000385b801d270e78000038898) (.cut .t 14440
    (unpack 100 0x0) (.cut .d 0 (.cut .t 14500 (.cut .c 0 (unpack 100 0x000117010003880801b01000387e80001f400038798eb0100038788360000388180001f7500038698fb) (unpack 100
    0x0001b4d01f01b51a051a4b01a0001b400038a18ed0100038a080001f0100038a080001375a8d180a1d0b01a0001d01f01000389b801d140000389c8200b010003899800001a4d0100038888110000388b81d0b)) (unpack 100 0x0)) (.cut .t 14486 (unpack 100 0x0) (.cut .c 0 (unpack 100
    0x000001b4e7f001f4b01a0001e01f7aab01a01b0100038ad80006d7500038a88fb0100038a784a000038b080001e01f51aa00038988140b) (unpack 100
    0x0011731a01a001a4b0100038d08000001e4f7ba00038d08140d0100038cf8000001d4e7f0100038cf80001775a8d1e0a230b01a00001e4f01a01dd00038ca8170b0100038c88050100038b980001175a8d0100038b781f000038ba82b0b))))))))))))) (unpack 100 0x0)) (.cut .t 13896 (unpack 100 0x0) (.cut .a 0 (.cut .t 15008 (.cut .c 0 (.cut .b 0 (unpack
    100 0x00017701000367480000d7500036498fe20000036758) (.cut .t 14403 (unpack 100
    0x00001c4e7f01a00001e4f7aac0100038418051000383f8bc01000383e8000117500038308fc01000382f8000177001175a00177001175acc0100038148000137500038118fc0100038108000117500038028fc500000381685c0e0100038018000100037e38000597500037b78fe1c000037e48280c0100037b68) (unpack 100 0x0))) (.cut .b 0 (unpack 100
    0x003006d75a8d0100038a780301a0100038868e00038888180d00001a4d0100038788110000387b80002f7500038598fd2e0e01000385886d000038a98) (.cut .t 14819 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x0001d010003a3680000d7010003a138f0003a148190d0001d01f001175a003575a0003575a8d010003a0582900003a08801d380e6700003a388) (.cut .t
    14900 (unpack 100 0x0) (.cut .d 0 (unpack 100 0x0001c010003a6d80001c01f001175a0001175a8c180a1d0d01a003002f75a8db0003a698150c010003a6780000d7010003a588001a4d1500003a598210c010003a56805010003a48801c010003a45800011750003a358fc2900003a498350dbd00003a6e8) (unpack 100
    0x0017700a775a01c01a0301a301a4caadd01a000006575a8db0003a9b8150c010003a98803010003a8a801de0003a8b8180c010003a888000177001f75a01c010003a79801c010003a76801c2900003a7b8350d010003a668))))))) (unpack 100 0x0)) (.cut .t 15224 (unpack 100 0x0) (.cut .t 0 (.cut .a 0 (.cut .c 0 (unpack 100
    0x0001c010003dd8801c010003dd580000d700d375ac0003dc38160c010003dc180301a301a4c010003da0800095750003d9e8fc010003d9d801c3200003da283e0e010003d8b805010003d66801ee0003d678180c010003d308b100003dd980003b701a010003bab801e1500003bad8210c) (unpack 100
    0x003010003e5580003575a8d010003e53803001175a010003e2b81200003e2d81e0d03010003e1d801d010003e1b81800003e1e80310003df58bd310e010003df488000003e5688c0c)) (.cut .c 0 (.cut .b 0 (.cut .t 16045 (.cut .t 15725 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x000177010003da4800011750003d6e8fe2000003da58) (.cut .t 15899
    (unpack 100 0x0) (unpack 100 0x0010003eac800001e4f010003eab81100003eac81d0b01b010003ea980010003ea38bb010003ea2800013750003e8f8fb010003e8e80001170001f4b7a00a775a000a775a8b01a01b010003e7080010003e6a8bb010003e69801b4900003e758550e010003e568000357010003e53801e1200003e5481e0b)))) (unpack 100 0x0)) (unpack 100
    0x000010003f7d80001f40003f438ee1b0c200b010003f428)) (unpack 100 0x0))) (.cut .a 0 (.cut .c 0 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x0) (.cut .t 16567 (.cut .b 0 (unpack 100 0x000100040388031a4d01000403680001e01f01000400d8110000400e81d0d0001d010003ffb8e0003ffe801d1b0e010003fd1865000040398) (.cut .t 16437
    (unpack 100 0x0) (.cut .d 0 (unpack 100 0x00067731a51a051a4c01a0003b700c775a003b700c775acc1a0a1f0d01a000137010004075803100040738bd1c0a210c010004072800013701000406080001d75a8d19000040618250c01000405e80301000404d801c010004048801c1b0000404e8270dc70000407b8) (.cut .t 16496 (unpack 100 0x0) (.cut .c 0 (unpack
    100 0x00001c01c7e01f31a031a4c010004088803100040868bc01000408580000d7500040718fc480000408a8) (unpack 100 0x00001d4c7e0001d4c01eaf01c0100040b6800001e4f51a051a4c100a150d0100040b38030100040b180000d701a8abd180a1d0c0100040ae800011701000409d801d120000409e81e0c01000409b8)))))) (unpack 100 0x0)))) (.cut .c 0 (.cut
    .b 0 (unpack 100 0x0) (.cut .t 16661 (.cut .a 0 (unpack 100 0x0301a3001e01f7aac010003ff680001d750003ff38fc010003ff2800011750003fdf8fc010003fde80002b731a01c010003fbb80510003fb88bc010003fb780006b7010003fa38f0003fa48190c4900003fbd8550e01cac00003ff88) (.cut .t 16379 (unpack 100 0x0) (.cut .b 0 (.cut .t 16534
    (unpack 100 0x00001e4f7b01b01000409580002f701a8abb010004091801b01000408b801b0100040768000a37010004058800a370100040588fb01b01000405680006b75000404f8fb01000404e8000c575000403a8fb59000040598650e01000403980001e01f31a010004036800013750003ffc8fe25000040388310b) (unpack 100 0x0)) (.cut .t 16478 (unpack 100 0x0)
    (.cut .a 0 (unpack 100 0x0051a051a4c0100040b380000d7500040b08fc0100040af8031000409c8bc01000409b800003b700c775acc010004076801c01000407380001d75000405f8fc37000040788430e8d000040b58) (.cut .t 16542 (unpack 100 0x0) (.cut .d 0 (.cut .t 16600 (.cut .a 0 (unpack 100
    0x00001c4f01a01c0100040b68000b37500040b38fc0100040b2832000040b8801c) (unpack 100
    0x351a01c004375a0004375a8b01a0006d731a01cbaeb01a0001b01f01b000d75a51a051a4b01a00100040cf8bb2a0a2f0c0100040ce800301a4c0100040cb801c14000040cd8200b0100040c88030100040bd80001f400040bb8eb0100040ba805100040b48bb0100040b383c000040be8480c)) (unpack 100 0x0)) (.cut .t 16603 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x05007f75a5007f75a8c0100040f380001f7500040f08fc0100040ef837000040f5801c) (.cut .b 0 (unpack 100 0x0051a051a4b01a000617500040f88fb0100040f7801b0100040f0835000040fb8) (.cut .t 16645 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x000117001d75a00117001d75acc010004108801c270000410a8) (unpack 100
    0x002b70100041148002b70001e4f001e01f7b01a13000041148230c002b70001c01c7e01f01a1000004114800001e4f7aac2c0b01a000001c01c7eaf01c100000411181c0b01a0301a01b01000410e8000c5731a8abb1e0a230c01000410b8))))))))))))) (unpack 100 0x0))) (.cut .b 0 (.cut .t 16799 (.cut .a 0 (unpack 100
    0x0001000407c8031000407a8bd010004079800100040508bd0001d01000403e8e000404080001f400040158ed280e0100040148650000407d8) (.cut .t 16593 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x000000d75000413a8fd01000413980301a01000410e8e00041108180d0001d01f001775a002b75a01d0100040fd8220000410080000d7500040d28fd3f0e7b0000413d8) (.cut .t 16657 (unpack 100 0x0) (.cut .d 0 (.cut .t 16736 (.cut .c 0 (unpack 100
    0x0003570001f4b7a31a031a4b01a051000412f8bb01000412e8000477500041288fb01000412784c000041338000b37500041128fb) (unpack 100
    0x00006175a8b01000415e800001f4b008375a0008375a8b01000415c8220000415e82e0d001000415d8031000415a8bd180b01a00010004155803100041538bd18000041568240b0100041528000001f4a7d01000413d814000041408200b)) (unpack 100 0x0)) (.cut .t 16719 (unpack 100 0x0) (.cut .c 0 (unpack 100
    0x00501a001775abb01b01000416d803100041668bb01000416583200004170800100041508bb) (unpack 100
    0x0049731a0049731a8b01000419d80001b01b01e01f01b00001b4e7f001e01f7b130a01a00001e4f7aab01a390000419d8450d0001000419a8ba01d110b01000419880009d70100041938000137500041918fd200000419482c0b01000419080001d01000417b8e000417e8180b)))))))) (unpack 100 0x0)) (.cut .t 16915 (unpack 100 0x0) (.cut .a 0 (.cut .t 17161
    (.cut .b 0 (unpack 100 0x000001d4e7f010004282801d010004280800100042538bd05010004242801d01000424081800004243805100042148bd310e63000042838) (.cut .t 17022 (unpack 100 0x0) (.cut .d 0 (unpack 100
    0x0003d70100042c780000d70100042c58f00042c68190d00100042c3801dec0100042c08000100042ad80001d7500042ab8fd1c000042ae8280c0100042aa803010004297801c010004293801c1b000042988270da7000042c88) (unpack 100
    0x008b70100043088000e57002575a00e57002575acc1a0a1f0d01000430580531a010004303800100043018bd1b000043058270c0100043008000002975a8db00042ee8150c0100042eb80001d70100042d8800001e4f700042d48110c0100042d3801c31000042d983d0d0100042be8)))) (unpack 100 0x0)) (.cut .t 17117 (unpack 100 0x0) (.cut .t 0 (.cut .b 0 (.cut
    .a 0 (unpack 100 0x00001d4e001d01e7f001375a01a001000434d8bd01000434c80001e01f01000431e8110000431f81d0d0001d01000430b8e000430e8000177500042de8fd290e7f000043508) (.cut .t 17185 (unpack 100 0x0) (.cut .d 0 (.cut .c 0 (unpack 100 0x0001f01b01a01b010004343801b010004340801b01000433880001f400043228eb41000043458)
    (unpack 100 0x0001b01d01f01b0100043758031a4b010004373800049701a00497001f4abb01a180a1d0d000100043708b0004371801d180b01a000001f4a7da00043698140b01000436680001f010004352801d01000435081b000043538270bb4000043768)) (unpack 100
    0x00501000438580301a4a7b010004381800001e4f7000437b8110b01000437a80001f7500043648fb010004363858000043868640d)))) (unpack 100 0x00000001e4f01000438c8110000438d81d0c220d00001d0100043788e000437b8180c000597010004365801c01000436081c000043668001000434a8bc350d560e01000434988b0b)) (.cut .b 0 (unpack 100
    0x00001b01d7e001b01d01eaf31a031a4b01b0100043b680501a501a4b01b0100043b3817000043b58230d0001e01f0100043b38110a0000d7500043b18fd270b01a030100043ab8000117500043a98fd1c000043ac8280b0100043a88000100043948001a4d110000439581d0b01d01ede000043b8801b) (.cut .a 0 (.cut .t 17369 (.cut .d 0 (unpack 100
    0x0531a531a4c010004395800001c4f001d75a0001d75a8c180a1d0d01a05010004390801de00043918180c01c5700004397801d) (unpack 100
    0x003570100043d88000001e4f7ca00043d68140d0100043d580000d70100043d3803100043d18bd1c0a210c0100043d08000001d4e7f0100043bd803100043bb8bd21000043be82d0c0100043ba8000001c4e7f006b75a0006b75a8c0100043a680001d7500043a28fc0100043a1801c43000043a884f0d)) (unpack 100 0x0)) (.cut .t 17295 (unpack 100 0x004f7) (.cut .t 0
    (.cut .d 0 (.cut .c 0 (.cut .t 17358 (.cut .a 0 (unpack 100 0x000a77000d75a00a77000d75acc0100043a98000657500043a68fc0100043a583f000043ab8000257500043908fc) (.cut .b 0 (unpack 100 0x000117000d75a00117000d75acb01a01b0100043ae80006b7500043a78fb0100043a6845000043b28) (unpack 100
    0x30100043cd830051a4b700043cd8110c3051a400043cd8051a4c140b0100043cb8000977003b75a00977003b75acc0100043c8824000043ca8300b000001f701a800043c78120b17000043c8801b260c01a03001d75a3001d75a8c0100043c0801c1f000043c282b0b0100043bd8))) (unpack 100 0x0)) (.cut .t 17342 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x0301a3001d01f7aac0100043db8000357500043d98fd01a00001d4f0100043d680001f4a7d1a000043d78260c0100043d4862000043dd80001d70100043c0801d12000043c181e0c) (unpack 100
    0x0030100043e383001d01f01aa00043e38140b0100043e180001b01f01b001175a0001175a8b01a1e000043e182a0d001a01d7b0100043dd8000001f4a7da00043d88140b0100043d5890000043e489c0c)))) (unpack 100 0x00050100043e88bbec50100043e880001e01f700043d28110c200b0100043d183f0d)) (.cut .d 0 (.cut .c 0 (unpack 100 0x0) (.cut .t 17408
    (.cut .a 0 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0001c01c01d01c01d01c01f005975a31a031a4c01a000137500043f18fd0100043f0800000c570100043eb8f00043ec8190d1e000043ee82a0c72000043f58) (.cut .t 17395 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x0301a3001d01f7aab0100043f88000177004775a00177004775acb01b0100043f6827000043f88330d001a01d7b5a000043fa8) (.cut .t 17400 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x00001d4c001d01c7f51a051a4c01a1c0a0001c01f01ca00043f98140d) (unpack 100
    0x00617001d75a00617001d75acb000d75a0000d75a8c0000d75a0000d75a8c120b0100043fd8000001c4f7b0100043fc80001f01b0100043fb811000043fc81d0c0001c01c01f0100043fb814000043fc803100043fa8bc2d0b0100043f9870000043fd87c0d)))))))) (unpack 100 0x0))) (.cut .c 0 (.cut .t 17425 (.cut .a 0 (unpack 100
    0x00003d75a0003d75a8c0100043ec801c1f000043ee801c) (.cut .b 0 (unpack 100 0x00035701a005975a0005975a8b01a000137500043f18fb0100043f0801b3a000043f68) (.cut .t 17407 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0301000440583000d7001175ac00044058160c0100044038000617500044008fc40000044068) (unpack 100
    0x006570100044108006570013700df75a0013700df75acb1a0000441082a0c006570013700df75ac00044108000df75a8c240b01a0004f701000440d8004f7501a4000440d8120c250a2a0b01000440b80001b01b01e01f01b01a005375a0005375a8b01a000f17500044088fb380a3d0c0100044078))))) (unpack 100 0x0)) (.cut .t 17408 (unpack 100 0x0) (.cut .a 0
    (unpack 100 0x03001175a3001175a8c01000441e800017731a0017731a8c120a170d01a00001d4e001d01e7f01000441980001e01f008375aea110d2f0000441a83b0c01000441688300004420800011701000440380001e01f700044018110d24000044048300c) (.cut .b 0 (unpack 100
    0x0301a301a4b01000442580001e01f51a051a4b01a00001e4f7aab01a220000442582e0d000100044228ba01d110b010004420800097701000441a801d120000441b81e0b010004418891000044278) (.cut .t 17454 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x0004f7002b75a01c010004436800001c4e001c01e7f002975a01c1a0a1f0d01a00011701000443080004375a8d19000044318250c680a) (.cut .t 17462 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x0301000443d83006d7000d75ac000443d8160b01000443b80001f7001175a001f7001175acb01a00001e4f7aab01a2c0000443b8380d000100044388b000443980002b7500044378fd260b950000443e8) (.cut .t 17466 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x0001d01c01e01f00001d4c7e0001d4c001d01c7e100f1e0a01c01000443e80006d7000d75a001f75a0001f75a8c1d0a220d62000044408) (unpack 100
    0x000d7001375a000d7001375acb31a000d70013731a800044428160c000d70013731a80004442801c190b01a0000001c4e7fab01000443f800001e4f001e01f7b31a130000443f81f0c00001c01c01c01cde01f31a160000443f8031a4c280b660a6b0d01000443d8)))))))))))))))))))))))))))))), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_17_2 : Covered 5 17 ⟨⟨12,0⟩,⟨8,0⟩,⟨4,0⟩,⟨2,0⟩,⟨2,0⟩,⟨68,68⟩,⟨6992,17475⟩⟩ :=
  bisect .d 2 node_17_0 node_17_1

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_17_3 : Covered 5 17 ⟨⟨12,0⟩,⟨7,7⟩,⟨4,0⟩,⟨2,0⟩,⟨2,0⟩,⟨68,68⟩,⟨6992,17475⟩⟩ := by
  refine ⟨(.cut .d 0 (unpack 100 0x0) (.cut .c 0 (unpack 100 0x0) (.cut .t 8709 (.cut .t 7857 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x000010001f668bd0001d7010001f618f0001f62801d1c0e010001f588000357010001ebf801e1200001ec081e0d5a00001f708) (.cut .t 8264 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x000053731a8d01000211b80003570100021108f00021118190d00001f4d01000210c8110000210d800100021018bd2a0e01000210086a0000211d8000008b7500020498fe120000205881e0d) (.cut .c 0 (.cut .t 8502 (.cut .t 8410 (unpack 100 0x0) (unpack 100
    0x001f01b004775a0004775a8b01000213480001e01f31aaadb01a01b01000212d805002f75a5002f75a8b01a0001d7500021238fb010002122801b330000212683f0e01000211d800053701000211c80001f4000210d8ee1f0000211d82b0b01000210c8000100020e980001f400020db8ee1b000020ea8270b)) (unpack 100 0x0)) (.cut .t 8600 (unpack 100 0x0) (.cut .a 0
    (unpack 100 0x0001d0100021b5800100021a98bd0001f01a001a4d0100021a4817000021a680001f400021998ed330e52000021b68) (.cut .t 8653 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x00001d4e01f31a031a4d0100021e880000d70100021dd8f00021de8190d0001d0100021d88e00021d9801d1b0e59000021ea8) (.cut .t 8670 (unpack 100 0x0) (.cut .d
    0 (unpack 100 0x00025751a0025751a8d000d75a002575000d75a01db00021f38190b0100021f1801b0100021f080001a0001f4a7d0100021e9817000021eb8230b050100021e680000d75a8b0100021e481f000021e7801b2e0da6000021f48) (unpack 100
    0x5001175a5001175a8d01a00001f4d7aab01a0001d400022018eb010002200803001175a3001175a8d0100021fa81c000021fc8280b000001e4f7b01a0001f4a7b01a01b0100021f5826000021f8800100021ef8bb3f0d0100021ee8)))))))))))) (unpack 100 0x0)))), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_17_4 : Covered 5 17 ⟨⟨12,0⟩,⟨7,0⟩,⟨4,0⟩,⟨2,0⟩,⟨2,0⟩,⟨68,68⟩,⟨6992,17475⟩⟩ :=
  bisect .b 7 node_17_3 branch_17_2

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_17_5 : Covered 5 17 ⟨⟨12,0⟩,⟨7,0⟩,⟨4,0⟩,⟨2,0⟩,⟨2,0⟩,⟨68,68⟩,⟨4370,6991⟩⟩ := by
  refine ⟨(.cut .b 0 (.cut .d 0 (.cut .c 0 (unpack 100 0x0001b0100011cd801b0100011cb801b0100011c6801b0100011b880001375000118e8fb01000118d8000257500011128fb61000011ce8) (.cut .t 5819 (.cut .t 5432 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0001d010001588803100015398bd1b0000158d8) (.cut .t 5624 (unpack 100 0x0) (.cut .a 0
    (unpack 100 0x00001f4d0100016528031000164e8bd01000164d828000016538000117500015f98fd) (.cut .c 0 (unpack 100 0x0006d701000165d8051000165a8bb01000165980001f400016538eb0100016528001000163c8bb01000163b8570000165e8) (.cut .t 5778 (unpack 100 0x0) (unpack 100
    0x008b701a008b701a8b008b7001f01d7aeb0100016b98000117007175a0100016b6816000016b88220b00001f4b01a001a4b0100016b481a0a01b220d0100016b18000177001d75a0100016ae80002f7500016aa8fd27000016b08330b0100016a980006d701000169780001f400016938ed1f0000169882b0b))))))) (unpack 100 0x0))) (.cut .c 0 (unpack 100
    0x0301000180d801b010001809800001f4b01a001a4b010001804801b010001801827000018068330e0001370100018008f0001801801e1c0b0100017f880003570100017e6801e12000017e781e0b0100017de80001e400017998eb01000179180000100016b68bee00016bd8180b0100016b58e50000180e8) (unpack 100 0x0))) (.cut .d 0 (.cut .c 0 (.cut .t 6182 (.cut .t
    5472 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x00011731a0011731a8b01a01b010001686801b01000167e803100016688bb01000166780001d7500016248fb0100016238610000168a80000d7500015618fb) (.cut .a 0 (unpack 100 0x0001370100016d0801c0100016ce801c0100016c1800100016848bc010001683840000016d18) (.cut .t 5980 (unpack 100 0x0)
    (.cut .a 0 (unpack 100 0x00001c4f01a0001f4a7c01a03100017ad8bc0100017ac80001f4000179f8ec01000179e847000017b08051000175d8bc) (.cut .b 0 (unpack 100 0x0001b0100017cd803100017ca8bb0100017c9801b0100017c1801b0100017a883f000017ce8) (.cut .t 6124 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x0001f70100017fd80001f400017fa8ec0100017f98000677500017ed8fc3a000017fe8) (.cut .t 6150 (unpack 100 0x0) (unpack 100
    0x00617000d75a00617000d75acc31a031a4b01000182380001b0100018208ea110c001000182080000d75000181e8fc1c0b01000181d8000006575a8c01a0003d7500018158fc010001814829000018188350b0001b01f01b0100018138051a4b01a0000d7500018108fb01000180f83800001814801b470c)))))))))) (unpack 100 0x0)) (unpack 100 0x0)) (unpack 100 0x0))), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_17_6 : Covered 5 17 ⟨⟨12,0⟩,⟨7,0⟩,⟨4,0⟩,⟨2,0⟩,⟨2,0⟩,⟨68,68⟩,⟨4370,17475⟩⟩ :=
  bisect .t 6991 node_17_5 branch_17_4

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_17_7 : Covered 5 17 ⟨⟨12,0⟩,⟨7,0⟩,⟨4,0⟩,⟨2,0⟩,⟨2,0⟩,⟨68,68⟩,⟨2177,4369⟩⟩ := by
  refine ⟨(unpack 100 0x0), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_17_8 : Covered 5 17 ⟨⟨12,0⟩,⟨7,0⟩,⟨4,0⟩,⟨2,0⟩,⟨2,0⟩,⟨68,68⟩,⟨2177,17475⟩⟩ :=
  bisect .t 4369 node_17_7 branch_17_6

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_17_9 : Covered 5 17 ⟨⟨12,0⟩,⟨6,6⟩,⟨4,0⟩,⟨2,0⟩,⟨2,0⟩,⟨68,68⟩,⟨2177,17475⟩⟩ := by
  refine ⟨(.cut .t 2896 (.cut .d 0 (.cut .c 0 (unpack 100 0x00000d70100008ad8fb01b0100008a980001175000089f8fb01000089e80001f400008818eb4a000008ae8) (.cut .t 2486 (.cut .t 2412 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0031a031a4d01000097b80001f4000096d8ed240000097d8) (unpack 100
    0x0001d4b01f01b0100009b5800001b01b7f31a031a4b13000009b581f0d01a000043701a8dbaeb0100009b18000117500009af8fb0100009ae80002f701a01b01a05100009a28bb01a01b01000099e82b000009a58370d0531a531a4d0100009a0814000009a2800100009918bd2d0b01a))) (unpack 100 0x0))) (.cut .c 0 (unpack 100
    0x00001b4f01b0100009f080301a301a4ba00009f08140e0100009ee800001e4f01a001a4e100a150b0100009ed80005970100009ea80001f75a8e19000009eb8250b0100009e880000117001f4abee00009dd8180b0100009db8000001f4a7ea00009b68140b0100009b48d4000009f18) (.cut .t 2795 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x000617010000b028001a4d001a01d7e010000b0080001e40000aed8ed3800000b038) (.cut .t 0 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x00002f73010000b348b0000b358190d0001f701a8a0001f40000b338ed1b0e010000b328470a0003b7000d75a003b7000d75ace1a00000b1f8260d) (.cut .c 0 (unpack 100
    0x00010000b37805010000b368b0000b378150e0010000b3680001f750000b348fe1c0b01a0001e40000b308eb010000b2e86100000b388) (.cut .t 2883 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x03010000b4683004f7010000b4580001d75a8d1900000b468250e3400000b478) (unpack 100
    0x00001d4f7b01a0001f4a7b01a001a4d01a00010000b4d80010000b4d8bb00013701a80000b4d80001f4a7b1b0d3700000b4e8430e010000b4b80000137001f010000b4b8e0000b4c81c0d001a01d7e2a00000b4d8360b01a)))))))))) (unpack 100 0x0)), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_17_10 : Covered 5 17 ⟨⟨12,0⟩,⟨6,0⟩,⟨4,0⟩,⟨2,0⟩,⟨2,0⟩,⟨68,68⟩,⟨2177,17475⟩⟩ :=
  bisect .b 6 node_17_9 branch_17_8

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_17_11 : Covered 5 17 ⟨⟨12,0⟩,⟨6,0⟩,⟨4,0⟩,⟨2,0⟩,⟨2,0⟩,⟨68,68⟩,⟨819,2176⟩⟩ := by
  refine ⟨(unpack 100 0x0), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_17_12 : Covered 5 17 ⟨⟨12,0⟩,⟨6,0⟩,⟨4,0⟩,⟨2,0⟩,⟨2,0⟩,⟨68,68⟩,⟨819,17475⟩⟩ :=
  bisect .t 2176 node_17_11 branch_17_10

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_17_13 : Covered 5 17 ⟨⟨12,0⟩,⟨6,0⟩,⟨3,3⟩,⟨2,0⟩,⟨2,0⟩,⟨68,68⟩,⟨819,17475⟩⟩ := by
  refine ⟨(.cut .t 1155 (.cut .b 0 (unpack 100 0x00001e4b01f001175a0001175a8b31a031a4b01000035f801b01000035b80001370100003388001a4b010000336803100003338bb2c000003398380e77000003628) (.cut .t 1009 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x000117001f75a01a001a4b01a0001e01f700004378110b010000436800001e4f700004308110b01000042f8560000043b80002b701a002b7001f4abb01a01b0100003f8801b28000003fc8340e) (.cut .d 0 (unpack 100
    0x000117001f75a00117001f75acc00117001f75a01cfb010000439800001f0100004378eb110a160c0001a001a4c000d75a110a01c190b01000043580001c01000042e8e00004308180b0001b01000042d8001000042a8bb0100004298250000042e801b340c0100004238d40000043b8) (.cut .t 1126 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x0301a01a00001f4e7aab01a0001f01e01aa00004708140b01000046e8380a0001f01e01aa00004688140b) (unpack 100 0x3003d75a3003d75a8b3003d75a01bbc01a00001f4e01caadb01000048080001d731a001d731a8b01b01000047e81f0000048082b0c001000047e80003b75000047c8fc1c0b01000047b800010000475801c010000473818000004768240b))))))) (unpack
    100 0x0)), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_17_14 : Covered 5 17 ⟨⟨12,0⟩,⟨6,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨68,68⟩,⟨819,17475⟩⟩ :=
  bisect .c 3 node_17_13 branch_17_12

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_17_15 : Covered 5 17 ⟨⟨12,0⟩,⟨6,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨68,68⟩,⟨447,818⟩⟩ := by
  refine ⟨(unpack 100 0x0), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_17_16 : Covered 5 17 ⟨⟨12,0⟩,⟨6,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨68,68⟩,⟨447,17475⟩⟩ :=
  bisect .t 818 node_17_15 branch_17_14

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_17_17 : Covered 5 17 ⟨⟨12,0⟩,⟨6,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨68,68⟩,⟨17476,0⟩⟩ := by
  refine ⟨(unpack 100 0x0), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_17_18 : Covered 5 17 ⟨⟨12,0⟩,⟨6,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨68,68⟩,⟨447,0⟩⟩ :=
  bisect .t 17475 branch_17_16 node_17_17

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_17_19 : Covered 5 17 ⟨⟨12,0⟩,⟨6,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨67,67⟩,⟨447,0⟩⟩ := by
  refine ⟨(unpack 100 0x4), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_17_20 : Covered 5 17 ⟨⟨12,0⟩,⟨6,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨67,68⟩,⟨447,0⟩⟩ :=
  bisect .s 67 node_17_19 branch_17_18

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_17_21 : Covered 5 17 ⟨⟨12,0⟩,⟨5,5⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨67,68⟩,⟨447,0⟩⟩ := by
  refine ⟨(.cut .s 0 (unpack 100 0x4) (.cut .t 667 (.cut .c 0 (unpack 100 0x0) (.cut .t 619 (unpack 100 0x0) (.cut .d 0 (unpack 100 0x00013701a00137001f4abb001d75a0001d75a8d0001d75a01dbb01a0001d01f01a001a4d100000027f81c0b01000027d8600000028380001f01b01a01b01000026e80000d75000026c8fb28000002708340d) (unpack 100
    0x0001f4b01000029a8051a4d051a01d7b01a000137000d75a00137000d75acd1a000002978260b010000295800001f0100002858eb000137500002838fb01000028282c000002868380d)))) (unpack 100 0x0))), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_17_22 : Covered 5 17 ⟨⟨12,0⟩,⟨5,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨67,68⟩,⟨447,0⟩⟩ :=
  bisect .b 5 node_17_21 branch_17_20

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_17_23 : Covered 5 17 ⟨⟨12,0⟩,⟨5,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨67,68⟩,⟨223,446⟩⟩ := by
  refine ⟨(unpack 100 0x0000001e4b01b01f01b0100001b08001a4b0100001ae82a0a0001b400001a68ee3f0d0100001a58419510c), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_17_24 : Covered 5 17 ⟨⟨12,0⟩,⟨5,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨67,68⟩,⟨223,0⟩⟩ :=
  bisect .t 446 node_17_23 branch_17_22

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_17_25 : Covered 5 17 ⟨⟨12,0⟩,⟨5,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨66,66⟩,⟨223,0⟩⟩ := by
  refine ⟨(.cut .t 0 (unpack 100 0x0) (.cut .b 0 (.cut .t 871 (.cut .c 0 (unpack 100 0x000001775a8b0100001fc80001b01f51a01b001175a0001175a8b1e000001f082a0e0100001ed84d000001fe8) (.cut .t 790 (unpack 100 0x0) (.cut .d 0 (unpack 100
    0x0000d701000033b803001375a3001375a8b120a170d00013750000339801d120b010000338800001d4f01000033580001175a8d1b000003368270b01000033387f0000033c803001d75a3001d75a8b001375a0001375a8b01000031a801b300000031d83c0d) (unpack 100
    0x301000036680001a001e01f01aab100a150d01000036380001000036480001e01f01aaadd1a000003658260b010000361803002975a01db00003608150b01000035e80002b701a002b7001e01f7aeb01a0001f7500003428fb01a01b01000033e83c000003458480d)))) (unpack 100 0x0)) (.cut .t 0 (unpack 100 0x0) (.cut .c 0 (.cut .t 1941 (.cut .b 0 (unpack
    100 0x03000d75a3000d75a8b01a0001f01e003b75aea110b01a0001f01e01aa00004d88140b0100004d6803100004ce8bb0100004cd80002b7010000485801b010000481801b1f0000048682b0e01000047989f000004dd8) (.cut .t 1557 (unpack 100 0x0) (.cut .d 0 (.cut .b 0 (unpack 100
    0x0301a01b01a01b0100006298000117500006258fb010000624801b350000062d8) (.cut .t 1739 (.cut .t 1677 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x030100006a780000d75a8b0100006a580001f400006a08eb01000069f839000006a88031000068e8bb) (.cut .a 0 (unpack 100 0x050100006ad801c0100006a8818000006ae8) (unpack 100
    0x500001b4f7c0001c01c01c01cdf01c130b210a31a031a4b031a01b7c01a000117001775a01cfa120b0100006c68000497002b75a00497002b75acb01a01b0100006c082a000006c48360c0000d701a000d701a8c0100006bf81c000006c1803100006ba8bc350b0100006b98)))) (unpack 100 0x0))) (.cut .b 0 (unpack 100
    0x0001f01b01e001f75a0001f75a8b01a0002f7500006ce8fb0100006cd8000117001775a00117001775ace1a000006c88260b0100006c680002f7500006b58fb0100006b4888000006d18) (.cut .t 1863 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x005000d75a8e5000d75a5000d75a8e120b01a00001f4e700007668110b010000765801b01000075e85000000769800100007488bb) (.cut .a 0 (unpack 100 0x030100007708300025751a8eb00007708150c01000076e805100007698bc010000768845000007718) (.cut .t 1918 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x00301a4e3001f4a01eac01000078680000137001775acef00007808190c3a000007888) (.cut .t 1926 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x0001f01b01000078b800001b4f000d75a0000d75a8b180000078b8240e0000d75a01ebb01a0301a3001f4a7ed00007888170b640000078c8) (unpack 100
    0x001d7001375a001d7001375acb31a031a4e51000079280351a351a4eaadb000d75000079180351a351a4b000d75a0000d75a8e0000d75a01ebb28000007938340c0100007908000035731a8e01ce00007908180b01000078e8)))))))))))) (unpack 100 0x0)) (.cut .t 0 (unpack 100 0x0) (.cut .b 0 (.cut .t 0 (unpack 100 0x0) (.cut .t 0 (unpack 100 0x0)
    (.cut .d 0 (.cut .t 18249 (.cut .c 0 (unpack 100 0x00001f4b51a01b01a03100026288bb010002627801b010002620801b010002609801b0100025c8801b0100025088000257500022f58fb0100022f48760000262b8) (.cut .t 14924 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x00051a4d010003cd4800011750003caf8fd010003cae800061750003a4d8fd3d00003cd68) (.cut .t 16465 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x000003d75000436a8fd01000436980001175000433d8fd01000433c8370000436d80001f400040528ed) (.cut .c 0 (unpack 100
    0x00013701a0013701a8b01b0100043d180001f400043cf8eb0100043ce80001f7500043c78fb0100043c6801b0100043b080003d75000436a8fb01000436980001f75000429e8fb01000429d897000043d38) (.cut .t 17854 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0001d0100045f080001f400045bf8ed1e000045f38) (.cut .t 18079 (unpack 100 0x0) (.cut .a
    0 (unpack 100 0x0000d70100046d580001f400046d38ed0100046d2800100046a08bd36000046d68) (.cut .t 18155 (unpack 100 0x0) (.cut .c 0 (unpack 100 0x0001f701a001f7001f4abb01a01b01000470e8000297500047068fb01000470584000004712800100046ec8bb) (unpack 100
    0x001b01d01f01b51a051a4b0100047478000357000d75a00357000d75acb010004744824000047468300d0000d70100047448fa01d150b01000474180001d01f51a01000473b8000657500047398fd250000473d8310b01000473880002f70100047218001000471f8bd01000471e826000047228320b))))))))))))) (unpack 100 0x0)) (.cut .t 0 (unpack 100 0x0) (.cut .c 0
    (.cut .t 23487 (.cut .t 19148 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0000d7010004b2380001f40004acd8ee1f00004b248) (.cut .t 21761 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0001f01e010005573800100055028be1e000055748) (.cut .t 22799 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x0000d731a000d731a8e01000598b80000d7500059108fe2d0000598d8) (.cut .t 23168 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0010005b00801e) (.cut .d 0 (unpack 100 0x00001b4f01a0001f4a7b01a0000d750005b3a8fb01a0310005b368bb010005b3580001f40005b288eb010005b2780310005afe8bb010005afd87200005b3d8) (unpack 100
    0x0001b01b7f01e01b010005bbe800001f4e7aab010005bbc8000bf750005bb88fb010005bb780310005ba98bb010005ba8800011750005b7f8fb010005b7e8)))))))))) (unpack 100 0x0)) (.cut .t 0 (unpack 100 0x0) (.cut .t 0 (unpack 100 0x0) (.cut .a 0 (.cut .t 225037 (.cut .t 133720 (unpack 100 0x0) (.cut .c 0 (unpack 100
    0x0009d7010021b85801e010021b73801e1f00021b868) (.cut .t 206342 (unpack 100 0x0) (.cut .d 0 (unpack 100 0x0001d01f01a0001f4a7d01003425780001f4003423f8ed01003423e801d0100340a0844000342598000117500326078fd) (unpack 100
    0x001d010036f0b801d010036ef080001d010036edb801d1100036edd81d0e010036ec08000617010036d2380001f40036cf58ee1f00036d2482b0d010036cf4800001e4f010034fab800013750034f7f8fe010034f7e82c00034fac8380d))))) (unpack 100 0x0)) (unpack 100
    0x00030100fc3b8803100fc3b68be0100fc3b5801e0100fbfc68000177500ca6ff8fe0100ca6fe84a000fc3b98560d5b0b01a01a))))))))) (unpack 100 0x0))))))), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_17_26 : Covered 5 17 ⟨⟨12,0⟩,⟨5,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨66,68⟩,⟨223,0⟩⟩ :=
  bisect .s 66 node_17_25 branch_17_24

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_17_27 : Covered 5 17 ⟨⟨12,0⟩,⟨5,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨66,68⟩,⟨111,222⟩⟩ := by
  refine ⟨(unpack 100 0x0), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_17_28 : Covered 5 17 ⟨⟨12,0⟩,⟨5,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨66,68⟩,⟨111,0⟩⟩ :=
  bisect .t 222 node_17_27 branch_17_26

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_17_29 : Covered 5 17 ⟨⟨12,0⟩,⟨5,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨63,65⟩,⟨111,0⟩⟩ := by
  refine ⟨(.cut .t 0 (unpack 100 0x0) (.cut .s 0 (.cut .t 0 (unpack 100 0x0) (.cut .b 0 (.cut .t 2539 (.cut .c 0 (unpack 100 0x000001b4e001e4bdf01b51a01b01000033d801b010000338800001b4f01b01000031380000d75a8b01a01b24000003148300e01000030e86e0000033f8) (.cut .t 1934 (unpack 100 0x0) (.cut .d 0 (.cut .t 2175 (.cut .c 0
    (unpack 100 0x00001375a001f001375abb01b0100007b180002f7500007af8fb0100007ae80001f400007a78eb0100007a68031000078f8bb64000007b38) (unpack 100
    0x00297001f75a00297001f75acb01000087d803004f75a3004f75a8d120000087a81e0b010000878805010000870801b01000086d8180a1d0d0001000086f8b0000870801d180b010000863800001f4d01000085280001f400008478ed210000085382d0b0100008468)) (unpack 100 0x0)) (.cut .t 2216 (unpack 100 0x0) (.cut .c 0 (unpack 100
    0x0001d70100008d88001d703000d75a8bb00008d88190e001d70100008d8801e120b0100008d680003d70100008d480002575a8e190a1e0b0100008d2805100008c98bb0100008c8800035701a00357001f4abe15000008aa8210bb4000008d98) (.cut .t 2461 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x0000477001175acd01a001a4e0100009ad80031a031a4ea000099f8140d3a000009b08) (.cut .t 0 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0000d751a01d31a031a4e0100009d581e000009d8800001a4e700009c68110d) (.cut .c 0 (unpack 100
    0x030100009d883000d751a000d751a8b31a15000009d88210e3000d70100009d78f00009d8803100009d68be260b0100009d58000100009d28051a4e11000009d381d0b0100009d088f000009d98) (unpack 100
    0x00059701a8b005970001b4f7a01b110d0100009e980001f70100009e88f00009e98190e0001f70100009e88f00009e980001f002575a01dea110e2e0b01a003001f4a7d01a0501a5001f4a7dda100e21000009e582d0b0100009e18))))))))))) (unpack 100 0x0)) (.cut .t 0 (unpack 100 0x0) (.cut .c 0 (.cut .t 0 (unpack 100 0x0) (.cut .b 0 (.cut .t 20030
    (.cut .t 7982 (unpack 100 0x0) (.cut .d 0 (unpack 100 0x00001b4f001f4b01b0100021b680001f4a7b0100021b4801b0100021ae80003b75000219e8fb01000219d801b01000216980001f400020d48eb0100020d3801b7f000021b78) (.cut .t 16775 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x030100041d58000357500041888fe1c000041d68) (.cut .t
    18748 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0001d701000499d80001f4000493d8ee1f0000499e8) (.cut .t 19512 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0001d701a001d701a8e010004ca180000d750004c398fe2d00004ca38) (unpack 100
    0x001f701a001375a0001375a8b01a01b010004e3880510004e2e8bb010004e2d800089750004e0f8fb010004e0e80501a5001f4a7b01b010004dce800011750004dca8fb010004dc9801b010004dc0801b010004da184f00004dd085b0e00061751a0061751a8e010004db181c00004db3801e2b0b010004d468))))))))) (unpack 100 0x0)) (unpack 100 0x0))) (unpack 100
    0x0))))) (.cut .s 0 (.cut .t 0 (unpack 100 0x0) (.cut .b 0 (.cut .t 1906 (.cut .c 0 (unpack 100 0x0001d70100002ed8031a4b01a01b0100002e8800001b01b7f31a031a4b01a001a4b01a01b22000002cb82e0e0100002c6861000002ee8) (.cut .t 1546 (unpack 100 0x0) (.cut .d 0 (.cut .t 1696 (.cut .c 0 (unpack 100
    0x0301000062080001f4a7b01000061e801b0100006198031000060b8bb38000006218) (unpack 100 0x00001f4b01aad001a0001f4a7ddb01a0001f01d7aab01000069d800000d701a8b01a0001f4a7b0100006958210000069882d0d0000d701a000d7001f4abd01000069681f0000069880001f400006908ed3b0b01a0001d010000685801d110000068681d0b01000067e8)) (unpack
    100 0x0)) (.cut .t 1718 (unpack 100 0x0) (.cut .c 0 (unpack 100 0x0004f701a004f70001b01b7f01bda140e01a004f7001f01a01ea00006d38180b01a0001f7500006d08fb0100006cf80001f31a031a4ed00006ca8170b0100006c880001f01a01ea00006b88140b9a000006d48) (.cut .t 1862 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x00301a3001f4a7dde01000074e801d1d000007508) (.cut .t 1883 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x00001d4e01d01f01d01a00001f4d7aae010000765829000007678000002575a8eb000075d8150d) (unpack 100
    0x000001d4e7f01d01d01e01d160b01f01b01d31a031a4e01b000025751a0025751a8d120e170b1c0a31000076e8031000076e8bb01000076d80000d701a000d7001f01b7aee01b01000076680001f7002f75a01efa120b010000763845000007688510d)))))))))) (unpack 100 0x0)) (.cut .t 0 (unpack 100 0x0) (.cut .c 0 (.cut .t 0 (unpack 100 0x0) (.cut .b 0
    (.cut .t 5534 (.cut .t 3921 (unpack 100 0x0) (.cut .d 0 (unpack 100 0x00001a4b01b010000fe680310000fe38bb010000fe2800043750000fd78fb010000fd6801b010000fb5801b5600000fe88) (.cut .t 5252 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0001000148b800100014858be180000148c8) (unpack 100
    0x0001f4b01a001a4b01000159c8031000159a8bb010001599800011701a0011701a8b01000159480008b7500015928fb010001591837000015968430e001000159380000d75000158b8fe1c0b01a0001e4000157e8eb010001576800017701000153f80000d7500015388fe200000154082c0b0100015378))))) (unpack 100 0x0)) (.cut .t 0 (unpack 100 0x0) (.cut .t 0
    (unpack 100 0x0) (.cut .d 0 (.cut .b 0 (unpack 100 0x00061701001025c8000c575a8b01001025a801b0100102568031001024a8bb010010249805100102258bb0100102248000497500101b48fb0100101b3801b01001006580001775000fc8b8fb01000fc8a80008b75000f1a88fb01000f1a780001f4000d5fa8eb01000d5f9801b010009f418e30001025d8) (unpack 100
    0x0)) (unpack 100 0x0)))))) (unpack 100 0x0))))) (unpack 100 0x000d6)))), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_17_30 : Covered 5 17 ⟨⟨12,0⟩,⟨5,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨63,68⟩,⟨111,0⟩⟩ :=
  bisect .s 65 node_17_29 branch_17_28

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_17_31 : Covered 5 17 ⟨⟨12,0⟩,⟨4,4⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨63,68⟩,⟨111,0⟩⟩ := by
  refine ⟨(.cut .s 0 (.cut .t 161 (.cut .s 0 (unpack 100 0x000100000a08bd0001a400000a080001b01b01faadd1d0e01000009e803000d75a3000d75a8e120000008f81e0d01000008d8) (unpack 100 0x000d600001b01b01f01000009d8140d00013701a8000009d80001b01b01faadd210e01000009b8000177001175a01a001a4e150000008d8210d01000008a8770000009e88309))
    (unpack 100 0x0)) (unpack 100 0x00501000008885301a30001b01b7faadd130000008881f0e01000008680000001b4f7aae0100000798170000007b8230d5f000000898419031a031a4d000d75a03000d75a3000d75a8d120000008f81e0e01000008d80000d7500000808fd01000007f85809ca000000908)), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_17_32 : Covered 5 17 ⟨⟨12,0⟩,⟨4,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨63,68⟩,⟨111,0⟩⟩ :=
  bisect .b 4 node_17_31 branch_17_30

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_17_33 : Covered 5 17 ⟨⟨12,0⟩,⟨4,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨63,68⟩,⟨55,110⟩⟩ := by
  refine ⟨(unpack 100 0x0), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_17_34 : Covered 5 17 ⟨⟨12,0⟩,⟨4,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨63,68⟩,⟨55,0⟩⟩ :=
  bisect .t 110 node_17_33 branch_17_32

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_17_35 : Covered 5 17 ⟨⟨12,0⟩,⟨5,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨69,71⟩,⟨266,5870⟩⟩ := by
  refine ⟨(.cut .s 0 (unpack 100 0x2) (.cut .s 0 (.cut .b 0 (.cut .t 545 (.cut .c 0 (unpack 100 0x03000d75a01b01000017880000d7001375a000d7001375acb1a000001728260e0100001708490000017a8) (unpack 100
    0x00177000d75a00177000d75acb01a0001375000021e8fb01000021d800001e01f51a01adb01b01000021081d000002138290d000001d4f7b01d31a031a4b01a0001f01d7aab01000020e82f0a03000d75a3000d75a8b01a01b18000002058240d5c0e0100002018)) (unpack 100 0x0)) (.cut .t 2554 (.cut .t 643 (unpack 100 0x0) (.cut .c 0 (.cut .t 832 (.cut .b 0
    (unpack 100 0x00001b4e01b01f51a051a4b01b01000029e801b01000029b80531a531a4b01b01000028680001f400002848eb27000002888330e67000002a08) (.cut .t 756 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x00013751a0013751a8b000d75a01b010000318805100003158bb01000031483d0000031b800001f4b01a001a4b0100002f78000117500002f58fb2b000002f98370e) (.cut .d 0 (unpack 100
    0x03001d75a3001d75a8b001375a0001375a8c01a00013751a000d75a0000d75a8c190000031b8250b010000318800001f4c0100003158110a160b0001f01b010000315801b01000031381e0a000117500003108fb340c01000030f8b50000031d8) (unpack 100
    0x001000033f8000001b4e01baf01b51a130000033f81f0c051a01c7b01000033d803001375a01c0100003388150000033a8210b00013701000033880001e01f7aab01000033682500000339803002575a800003338120b470c0100003318))))) (unpack 100 0x0)) (.cut .t 1263 (unpack 100 0x0) (.cut .b 0 (.cut .t 1471 (.cut .d 0 (.cut .c 0 (unpack 100
    0x0001f01b01a0001f4a7b0100004fd801b0100004f9805100004f08bb37000004ff8) (unpack 100 0x000001f4d7b01a001a4b01000054f80301000054c80000d75a8b01000054a81f0000054d82b0d030001f4d7a01000054b8140000054d8000257500005478fd310b01a00051000053c8bde00005408180b01000053b8aa000005518)) (.cut .c 0 (unpack 100
    0x0301000055e80001375a8b01000055c805100005598bb0100005588051000054e8bb01000054d84d0000055f8) (unpack 100
    0x0001b01b7f01d01e01b002575a01a0301a301a4eaadb0100005bb80001770100005b88051a4b0100005b681f000005b982b0d0001170100005b78fa0001e400005b28ed220b0100005b1800001f4d01a001f01d0001f4d7a100e0100005a9801d2b000005ab8370b0100005a58))) (unpack 100 0x0)) (.cut .t 1783 (unpack 100 0x0) (.cut .t 0 (.cut .b 0 (.cut .d 0
    (.cut .c 0 (unpack 100 0x0001b010000715800100007138bb01000071280004375000070c8fb01000070b800100006f88bb4d000007168) (unpack 100
    0x0531a531a4b01a0001d400007be8eb0100007bd80050100007b58bb0001f400007b38eb0100007b2828000007b68340d050100007b58b00007b68000117500007aa8fd260b01a00047701a01000079c803100007938bd1f0000079e82b0b0100007928c5000007c18)) (unpack 100
    0x000001f01a0001f4a7b100e001375a0001f001375a0001375a8e15000007dc8210b01a0001f01e700007d98110b0100007d880000d7500007d08fb0100007cf800001f75a0001f75a8e12000007b881e0b0100007b68aa000007dd8b60d)) (.cut .d 0 (.cut .c 0 (.cut .t 2026 (.cut .t 1943 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x03000d75a3000d75a8b0100007ba800100007b88bb0100007b7805100007b08bb0100007af84a000007bc8000177500007988fb) (.cut .a 0 (unpack 100 0x0001f01c0001f4c7a01a00100007c28bc0100007c1801c0100007bb837000007c58) (unpack 100
    0x5004775a01b01a00001a4b0001f4a7b100a150c01a000100007e58001a4c110a160b0100007e3800001a4b01a00100007dd8bb0100007dc821000007e082d0c030100007dd801c0100007db8180a00100007d48bc2a0b0100007d38)))) (unpack 100 0x0)) (unpack 100 0x0)) (unpack 100 0x0))) (.cut .b 0 (.cut .d 0 (unpack 100 0x0) (.cut .c 0 (unpack 100
    0x0) (.cut .t 2226 (.cut .t 2166 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x00000d75a0000d75a8d51a0000d751a000d751a8d120000088481e0e01000088280002f751a01eb00008788150d5a000008858) (.cut .t 0 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0001a0001f4a7d01a00001f4d7aae0100008a08260a0001f31a031a4ed00008968170d)
    (.cut .c 0 (unpack 100 0x0002b701a002b701a8b01a002b7001b01b01b01f01b01a13000008a48230e0100008a280001a01e7aab01a03001175a01eb00008a08150b01000089e878000008a58) (unpack 100
    0x3001175a3001175a8d3001175a01dbe01a0000137001f75a00137001f75acd1a0e1f0a240b01a0000d701a000d701a8d51a000d7001f51a01da00008ad8180e310a360b0100008ab8)))))) (unpack 100 0x0)))) (.cut .d 0 (.cut .c 0 (unpack 100 0x0) (.cut .t 2242 (.cut .t 2128 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x0301a30001f4d7aab0100008878000000d75a8db00008858150b01000088380001d701a001d701a8b001175a0001175a8b01a0002f7500008788fb0100008778410000087d84d0d00011731a0011731a8d01000087981c0a01d240b01000086e80001d701000085d803100008518bd1c0000085e8280bec000008898) (.cut .t 2171 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x00001c4f01c01a00001f4c7aad01a000137500008918fc010000890800100008888bc003001f4a7c01000088481400000886801c230d6b000008948) (.cut .t 2201 (unpack 100 0x0) (.cut .t 0 (unpack 100
    0x0000030100008a68b00008a78150b0001f400008a48eb0100008a3834000008a88400c450d0030100008a68b00008a78150c0002b70100008a480001f4a7c0100008a2822000008a5801c310d4f0b) (.cut .a 0 (unpack 100 0x00001d4c01f31a031a4c01d001175a00137500008b08000137500008b08fc0100008af846000008b3801c01d) (.cut .c 0 (unpack 100
    0x0000d7003d75a000d7003d75acc000d7003d75a01cfb0100008b380001c01f31a031a4c001175a17000008b38230b03001175a8a01bec0100008b080001f7000d75a01cf00008af8190b93000008b5801c) (.cut .b 0 (unpack 100 0x000001f4b000d75aed0000d75a0000d75a8d120b0100008b480001170100008b08fa120b47000008b68) (unpack 100
    0x000d731a000d731a8d01a00001f7002575a001f7002575acc1a0d1f0a240b3100008be80001f7002575a001f7002575acb001f7002575a01bfd31a031a4b34000008c08400c01a00001a4c001f01a0001f4a7c100d01a000537001175a01dfa120c340a390b0100008b98)))))))))) (unpack 100 0x0))) (.cut .c 0 (.cut .t 2278 (.cut .t 2173 (unpack 100 0x0) (.cut
    .b 0 (unpack 100 0x030100008aa830035701a800008aa8120e001a01e7b01a000137500008a68fb0100008a580301a301a4ea000089c8140b01000089a86a000008ab80001f75000087e8fb) (.cut .a 0 (unpack 100 0x0001c000d75a0000d75a8e0100008b4800031a4e7aac0100008b1800035701a0035701a8e12000008aa81e0c0100008a8861000008b68) (.cut .t 2248
    (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0001170100008d5800117003d731a003d731a8c12000008d58220e01a000257002b75a01efa120c0100008d1858000008d6805100008c98bc) (.cut .b 0 (unpack 100 0x0001d70100008d88001d73000d75a01eb00008d88190b01a0003d731a01eb00008d58150b0100008d3852000008d98) (.cut .t 2268 (unpack 100 0x0)
    (.cut .a 0 (unpack 100 0x00001f31a7c031a01c7e01a00004375a0004375a8e120a170c31000008e08) (unpack 100
    0x0001c4b01f01c01b00001f4c7baa01a00001c4b01f01a00001b01b7faadc0001f4a01cab28000008e58340e01a0001c01f01c0100008e3803001375a3001375a8c12000008e381e0e36000008e48420b0100008e1803001375a3001375a8b01a30013701a800008e28120e001a01e7b340a390c0100008e08))))))))) (unpack 100 0x0)) (.cut .t 2406 (unpack 100 0x0) (.cut
    .b 0 (.cut .t 2481 (.cut .a 0 (unpack 100 0x00001f003d75abd0003d75a01dbe0100009768005001f4a7ea00009688140d3d000009788) (.cut .t 0 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x00301000099d8bd3501a4000099d80001f4a7d170e01000099b8330a0000357005975acef000098d8190d) (.cut .c 0 (unpack 100
    0x0001a001a4b01e01a00351a4e7aab01a0000d7500009998fb01000099883a000009a08) (unpack 100 0x00297004775a00297004775acd001175a0029700477001175a00477001175acb00477001175a01bfd2b000009b083b0e0100009ae800011701a0011701a8d0011701a01dbe1f0a240b0100009ad80001f0100009aa8001a4d001a01d7e1d000009ab8290b0100009a88)))))
    (unpack 100 0x0)) (.cut .t 2461 (unpack 100 0x0) (.cut .a 0 (.cut .t 2494 (.cut .c 0 (unpack 100 0x003002575a8c3002575a01cbe0100009ab80001f01a01eaadc0100009a883b0a0001f31a031a4ed000099f8170c) (unpack 100
    0x002f70100009bd8002f700000d75a8cb00009bd8190d002f70001f000d75abce00009bd80000d75a8d260e01a000001a400009ba8ed0001f01a700009ba80001f4a7d1a0e2f0a340c0100009b880000477001175acd01a001a4e0100009ad822000009b082e0c)) (unpack 100 0x0)) (.cut .t 2500 (unpack 100 0x0) (.cut .t 0 (.cut .a 0 (unpack 100
    0x00531a531a4d531a01d7e0100009d581d000009d78290c0001c0100009d380001f01a0001f4a7c10000009d381c0e01a0501a501a4eaadc0100009cf84a000009d4805005375a5005375a8e12000009c681e0c780d) (unpack 100
    0x000001a01e7cab0100009dd8030100009d883000d751a000d751a8b12000009d881e0e051a01e7b0100009d680001f0100009d28051a4e14000009d38200b0100009d086e000009d987a0c950d)) (.cut .a 0 (unpack 100
    0x0000d731a000d731a8d01a000d7301a301a4c51a051a4d13000009e58230e01a050100009e280003575a8d0003575a01dbe00137500009e0830000009e383c0c7f000009e6801c01d) (.cut .c 0 (.cut .b 0 (unpack 100 0x0) (.cut .t 2536 (.cut .a 0 (unpack 100 0x000357001375a00357001375ace01c1d000009e18) (unpack 100
    0x0002575a001b01f002575aec0002575a01cbb000d75a0000d75a8e01a0000d70100009e58000d7301a301a4ca00009e58180e2b000009e68370b0100009e38030100009e483001b01f51a051a4b01a13000009e481f0e0501a4a01eab3a000009e58460c0100009e18)) (unpack 100 0x0))) (.cut .b 0 (unpack 100
    0x00059701a0059701a8b001f75a00597001b01f001f75a0001f75a8b18000009ea8280d0001f75a01dbe01a0001f70100009e88001f70001d4f002575a01d11000009e88210e34000009e98400b0100009e680301a01d01a005001f4a7daade0100009e18230a280bcf000009eb8) (.cut .t 2542 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x0002970100009f28002970001c4f01c01ad00009f281b0d00297001d01c01f01c01a10000009f280001c01f01caadd2f0e01a00301a4d3001f4a01dae130a180c80000009f38) (.cut .t 2545 (unpack 100 0x0) (.cut .t 0 (unpack 100 0x0005001375a5001375a8b01a150d1a0e05001370100009f38f00009f48190d001a00100009f28bd110e330b560c) (.cut .b 0
    (unpack 100 0x03004975a3004975a8d3004975a01dbe1f0a01b) (unpack 100 0x5003d75a5003d75a8b5003d75a01bbd01e0000011731a8cbbed000011731a8cbb0011731a0011731a8c0011731a01cbb1f0d310e460a00497500009f6800011731a0011731a8c004975a001173004975a800009f78160d0004975a0004975a8d120e49000009f88550b))))))))))))))))))))))))
    (unpack 100 0x0))) (.cut .b 0 (.cut .t 464 (.cut .c 0 (unpack 100 0x03010000150805001175a5001175a8b120000014b81e0e010000149837000001518) (.cut .t 441 (unpack 100 0x0) (unpack 100
    0x00001b01e01b01bdf002575a170d001f002575a0002575a8d150b01a001a4b0100001cd800000d701a8b000d7001f4abb0100001c4822000001c682e0d0000d701a000d7001d4abb01a0100001c3800001f4d700001c38110b0100001c2841000001c680001b01b01f01b01a51a01b16000001bc8220d730e))) (unpack 100 0x0)) (.cut .t 1406 (.cut .t 534 (unpack 100 0x0)
    (.cut .c 0 (.cut .t 657 (.cut .b 0 (unpack 100 0x000013701a8b01b01000022680001f01b01b010000218801b17000002198230e3f000002288) (.cut .t 609 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x00001f4b010000278800100002788bb01b01000027682b0000027980351a351a4b010000264801b17000002668230e) (.cut .d 0 (unpack 100
    0x0301000027b830001b4f01b01ad000027b8170c3001c01f01aa000027b801c170b010000279800001775a0001775a8c01000027681c000002788280b0001770100002768fa01b150c01000027389a0000027c8) (unpack 100
    0x00001e4c01fab01c0100002908000017701a8cb00002908150b01000028e805001f75a5001f75a8c01000028c81c0000028e8280b0001f701a001f701a8b01b01000028b81f0000028d801b2e0c0100002888))))) (unpack 100 0x0)) (.cut .t 902 (unpack 100 0x0) (.cut .b 0 (.cut .t 1000 (.cut .d 0 (unpack 100
    0x0002b70100003b6800001b4f001f4b01a01b01a16000003b58220d0001d01f01a01ad00003b5801d1a0b01a00001a4d700003ae8110b0100003ab875000003b780001000038d8001000038d8bb01b01000038b801b280000038e8340d) (.cut .c 0 (unpack 100
    0x000001b4e7f001f4b0100003ba80001e01f31aa00003ba8140b01b0100003b8805003575a800003b38120b0100003b185f000003bb8) (unpack 100
    0x05001775a8b0100003e6800013701a0013701a8b0100003e481c000003e68280d0001370100003e58f00003e680001e01f31aa00003e38140d310b0100003e1800001e4f0100003de800001e4f7aad1d000003df8290b0100003dc8))) (unpack 100 0x0)) (.cut .t 1139 (unpack 100 0x0) (.cut .t 0 (.cut .b 0 (.cut .d 0 (unpack 100
    0x0301a01b0100004c080001d70100004bd8001d70100004bd8fb20000004be82c0d0001d70100004bd8f00004be801d1c0b01a00001d4f0100004b4801d14000004b58200b0100004b0892000004c280001d731a001d731a8b01b01000047e801b01000047b801b2f0000048083b0d) (unpack 100
    0x00001b01f01e01b0100004c880001f01e000d75ae00004c88180b01a000137001775ac00004c58160b0100004c3803100004bb8bb0100004ba871000004c987d0d)) (.cut .d 0 (.cut .c 0 (.cut .t 1233 (.cut .t 1201 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x000002f75a8b01b0100004be801b0100004bb825000004c080000d7500004b28fb) (unpack 100
    0x30100004d0830001f75a0001f75a8c12000004d081e0b0100004ce80351a351a4b0100004cc814000004ce8200c05001175a5001175a8c0100004cb81c000004cd800100004c98bc350b0100004c880001170100004c2801c0100004c081c000004c38280b))) (unpack 100 0x0)) (unpack 100 0x0)) (unpack 100 0x0))) (.cut .b 0 (unpack 100
    0x0301a300001f4d7eaadb01a0501a4a7b010000511800002b75a001f01e002b75aeb01b01000050e825000005108310d00001d4f01d01e002b75a01000050e81e0000051080001d75000050b8fd3b0b01a0003d7010000504801d120000050581e0b01ac500000515801d01e) (.cut .d 0 (.cut .c 0 (unpack 100 0x0) (.cut .t 1310 (.cut .t 1270 (unpack 100 0x0) (.cut
    .b 0 (unpack 100 0x0001d7002f75a001d7002f75acb31a031a4b010000508803003d75a3003d75a8b01000050481c000005068280d030100005058b0000506805100005018bd220b01a820000050b800000137500004f78fd12000004fb81e0b) (.cut .a 0 (unpack 100
    0x00017701000050d80001d7002f75a0100005098160000050b8220c030100005088b0000509801c180d01000050685b0000050e8) (.cut .t 1296 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0003b7010000518800100005158bc0301a01c01000051381100000515801c200d40000005198) (unpack 100
    0x0011701000051d8001170001f4d31a031a4c100000051d8200b01a0000d7003b75a01bf000051a8190c01a0003b70100005188003b70043701a0043701a8c12000005188220b01a0001370100005158001a4b150a1a0c56000005198620d0100005138)))))) (unpack 100 0x0))) (.cut .c 0 (.cut .t 1318 (.cut .t 1281 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x00001b4f001b01f7e01b001f75a01b010000510801b01000050d8340000051280001f01e001175ae00005038180b) (.cut .a 0 (unpack 100 0x00013701000051580001f01e700005128110c01000051182e000005168) (unpack 100
    0x00001c4f001c01c01fae130b51a001b01f01e01b51a100c01a0500001c4f7eaa01c100000052581c0b01000052380001b01f01e01b000d75a01b0100005208210000052282d0c0301000051f8b00005208001000051d8bc220b01000051c8)))) (unpack 100 0x0)) (.cut .t 1360 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x0001d7000001b4f7daeda001d70001f4d001f01d7e100a190b004775a0004775a8b0100005658030001f4e7a01b01a01b01000056081d000005638290d000100005608b000056180001375000055d8fd260b01aa60000056880002f701000055580001f01e700005518110d24000005568300b) (.cut .a 0 (unpack 100
    0x00029701000056b800297531a4000056b8120c01000056980001d700001f4d7eaa01000056681b000005688270c0004770100005658fa0001f01e700005628110c270d01000056188f0000056c8) (.cut .t 1390 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x0003b7001d75a003b7001d75acc01000057680001f01d01e01a010000572817000005748230c0001f01e00001c4f7eaa01c0100005718200a01c280d77000005788) (.cut .t 1393 (unpack 100 0x0) (.cut .c 0 (unpack 100
    0x00003b7001d75acb003b7001d75a003b7001d75acb1a0c31a003b7001d731a001d731a8c12000005778220b01000057580000d700001b4f7eaa000d7001f01e7aeb01a0001e400005728eb34000005758400ca4000005788) (unpack 100
    0x0000001b4c001c01c01cab130f180d1d0e0001f4d001c01f01dae130b01000057d800001d4b01b01bdf01d01e51a051a4b001775a260c001375000057b805001775a001375a0001375a8c190000057d8250b01a0301000057883003b7001d75ac00005788160b25000005798310c0100005768))))))))))))))))) (unpack 100 0x0))))), ?_⟩
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_17_36 : Covered 5 17 ⟨⟨12,0⟩,⟨5,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨72,75⟩,⟨266,5870⟩⟩ := by
  refine ⟨(.cut .s 0 (.cut .s 0 (.cut .b 0 (.cut .t 443 (.cut .c 0 (unpack 100 0x000001e4f7b01b010000145800001f4b700001408110e01000013f836000001468) (unpack 100
    0x000001d4e7b01bdf51a051a4d051a01d7b01a0001f01d7aab0100001b8800001f4b01b0100001b0814000001b18200d0001b01f01d01b0100001b080001d4a7b0100001ae82a000001b18000025731a8b01be00001a88180d520e0100001a68)) (unpack 100 0x0)) (.cut .t 1228 (.cut .t 506 (unpack 100 0x0) (.cut .c 0 (.cut .t 616 (.cut .b 0 (unpack 100
    0x0000d7002575a001375a0001375a8b01b01000020880001770100001fc8051a4b15000001fd8210e4f0000020b8) (.cut .t 574 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x03001775a001175a0001175a8b01a031000024f8bb01000024e83300000253805010000240801be00002418180e) (.cut .d 0 (unpack 100
    0x000001c4f7b01a00001f4b7aac31a0001c01f31a031a4c100000025481c0b01000025280001170100002508fa120b00001000024f8bbe000025080001f4000024e8eb280c01000024d892000002558) (unpack 100
    0x000001c4b7e01b01c100f01b01a0001e01b01f01bda100c31a031a4b01000026580501a01c0100002638110000026581d0b00001d75a0001d75a8b01a150a00100002608bb270c01000025f8))))) (unpack 100 0x0)) (.cut .t 825 (unpack 100 0x0) (.cut .b 0 (.cut .t 907 (.cut .d 0 (unpack 100
    0x000001b01b7d01bdf01b0100003618003002975a8bbaed001a01d7b01000035e800001a4d7000035b8110b01000035885f0000036280001a001f01a7b01b01000033e801b1d000003408290d) (unpack 100
    0x00297001375a01b01a00001f4b700003888110d0100003878000001175a8dbaeb01a000001d4e7f010000382801d17000003838230b01000038080000d701a000d70001e4f7aeb01a00001e4f700003638110b01a01b01000035e8400000036684c0d)) (unpack 100 0x0)) (.cut .t 1019 (unpack 100 0x0) (.cut .t 0 (.cut .b 0 (.cut .d 0 (unpack 100
    0x000117001f75a01b010000439800001b4f01b01a01b01000043681a000004388260d000100004368ba05100004348bd1b0b01000043380001000042f801de00004308180b01000042d8920000043b800001f4b01b010000405800100004028bb01000040180002b7500003fc8fb3c000004068480d) (unpack 100
    0x0000001b01b01baedf001e01f7b01b01000043e8031000043c8bb01000043b80351a400004358eb0100004338570000043f8630d)) (.cut .d 0 (.cut .c 0 (unpack 100
    0x0351a351a4b010000445800011701a0011701a8b01a15000004448210c00001f4c0100004428110a01c190b01000044080301000043b80001f400004398ec0100004388250000043c8310b00001b01b7f01b01b01000043880000d7500004368fb01000043583500000439801b440c01000042e8e7000004478) (unpack 100 0x0)) (unpack 100 0x0))) (.cut .b 0 (unpack 100
    0x0000d751a000d751a8b01a00001d4e001d01e7f100a150b01000047880001e01f01b01a00001e4f7aab0100004758230000047782f0d001a00001e4f700004738110d190b01a0000001e4f7000046b8110d160000046e8220b01ab40000047b801d01e) (.cut .d 0 (.cut .c 0 (unpack 100 0x0) (.cut .t 1155 (.cut .t 1124 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x0301000047383001d01d01f01ad00004738170b010000471800001a4b0001f4a7b01a130a180d0001000046f8ba031000046d8bd1b0b01a00001d4f01000046780001f400004658ed210000046882d0b9f000004748) (.cut .t 1136 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x00030100004738b00004748150c0001a001a4c001175a110a01c190d37000004768) (.cut .t
    1144 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0301000047e80003b701000047b8f000047c8190c0000d701000047a8fa01c150d410000047f8) (unpack 100
    0x3003d75a3003d75a8b3003d75a3003d75a8b120c01a00001d01f7caadb01a0001d731a001d731a8b01b150a1a0c01a0001d731a001d731a8b01c001375a0001375a8b01a0001f7003b75a001f7003b75acb000d75a0000d75a8b2b0a300c5d000004808690d01000047a8))))))) (unpack 100 0x0))) (.cut .c 0 (.cut .t 1160 (.cut .t 1132 (unpack 100 0x0) (.cut .b 0
    (unpack 100 0x00301a4b01a05100004758bb010000474821000004788031000046d8bb) (unpack 100 0x0013701a0013701a8b0013700001b4e7faa00137001e01f7aeb210c01b01000048680001a0001e4f01aab01b01000048381d000004858290c0001e01f01c31a01a100a01c180b01000048080000d701000047a801c01000047881c0000047b8280b))) (unpack 100 0x0))
    (.cut .t 1192 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x03001375a3001375a8b000d75a0000d75a8b0100004b880000100004b58bbea110d000100004b58ba0000d7500004b28fd1f0b01a0004370100004ac805100004a98bd1c000004ad8280b94000004bb8) (.cut .t 1206 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x0001d701a001d701a8c0100004bc80001370100004b98fa120c0000d70100004b88f00004b9801c1c0d52000004be8) (.cut .t 1214 (unpack 100 0x0) (.cut .t 0 (unpack 100
    0x0000137001775a00137001775acb01a00011731a8abb01a2d0c320d000137001770100004c38f00004c481d0c00011731a0011731a8c0100004c181c000004c380001f01e002f75ae00004c08180c440d6a0b) (.cut .a 0 (unpack 100 0x0000d701a800004c7801c01d) (.cut .c 0 (unpack 100
    0x0000001e4c01c01cdb01c01b160f0001b4c01b01c01b01f130e000d75a0000d75a8b0000d75a01bbc01a00001f01e7caadb620a01c) (unpack 100
    0x001170000001c01c7dafde100b150a0011700001b4d7f0001b4d001b01d7f100e001d01f01eab2a0a330c002b75a0100004c980002b701a002b700001d4f7eaa110c1d0a220b01a000001f4e7b0100004c780000d701a800004c78120b2a0a2f0c)))))))))))))))))) (unpack 100 0x0))) (.cut .b 0 (unpack 100
    0x0301000018580501a5001f4a7b01b01000017e81a000001808260d00001b01f7d001d01f01dab01a001a4b01000017d8290000017f80000117001f4abbe00001788180d510e01000017680501000012780301a01b7aae0100001238210000012882d0dc5000001868) (.cut .t 896 (.cut .t 440 (unpack 100 0x0) (.cut .c 0 (.cut .t 519 (.cut .b 0 (unpack 100
    0x000001375a8b01b0100001c1800001f4b01ba00001b98140e30000001c38) (.cut .t 489 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x0001f701a001f701a8b31a031a4b0100001f58250a00001b01b7f01b0100001eb801b1a000001ec8260e) (unpack 100
    0x000001b4e01bacdf001f4b01c01b010000206803000d75a3000d75a8c01a15000002058210b03000d75a01b01ae0000205801b1b0c010000201800001b01c7f001c01f7b01c31a031a4b0100001f880001f70100001f78f00001f88190b0001f701a01b31ae00001f8801b1b0c0100001f586f000001fa87b0e)))) (unpack 100 0x0)) (.cut .t 662 (unpack 100 0x0) (.cut .b 0
    (.cut .t 712 (.cut .d 0 (unpack 100 0x0001d70100002af80001f75a8d0001f75a0001f75a8d120b0100002ad8005000d75a8db00002ab8150b0100002a985c000002b0800029751a01b01a01b110000029a81d0d) (unpack 100
    0x0001f4b0100002c78001a4d001a01d7b0100002c580001d400002c38eb0100002c1800001d701a8b01a03100002ad8bb0100002ac825000002b08310d)) (unpack 100 0x0)) (.cut .t 781 (unpack 100 0x0) (.cut .t 0 (.cut .b 0 (.cut .d 0 (unpack 100
    0x000001d4f7b01000033080031a001f31a7bd00003308170d0031a40000330801d110b01000032e80501000032b801de000032c8180b01000032987400000331800001f4b0100003128031a4b01a031000030e8bb27000003138330d) (unpack 100 0x003002575a3002575a8b01a01b0100003308001000032d8bb01000032c839000003338450d)) (unpack 100
    0x0005010000337850001b4f01b01ad00003378170c001a01c7b010000335800025701a01c010000330815000003328210b0001b01b01f01b0100003308031a4b01000032e8270a0001175000032b8fb3d0c01000032a8a9000003388b50dba0e)) (.cut .b 0 (unpack 100
    0x03001775a01b010000353800001b4e01b01f01a001a4b160a1b0d010000350800001a4d700003518110b01000034f800013701000034d801d120000034e81e0b01000034b88900000355801d01e) (.cut .d 0 (.cut .c 0 (unpack 100 0x0) (.cut .t 858 (.cut .t 840 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x0001b01d01b01f01a00001d4f7aab01a0051a051a4baadd0051a4a01dab01000034e800031a4d7000034b8110b59000003528) (unpack 100
    0x000001b4c001c01c01cab130d01b1b0f0001b01b7d01b01f100c01a001a4b000d75a0000d75a8c0000d75a01cbd0000d75a01c01deb00010000356800100003568bc180d000100003568bc00100003568031a4c110d230b440a010000354800001a4c001a01c7d100000035381c0b0100003508))) (unpack 100 0x0))) (.cut .c 0 (unpack 100
    0x0501a501a4b01a00001f4b000d75aea110c00001e4f001e01f7c000d75a170a0000d7500003588fc2d0b01000035780301000035480001f75a8c01000035281f0000035582b0b0001f701a001f70001e4f7aeb01a01b0100003508280a0001f4000034d8eb3d0c01000034c8d70000035b8) (.cut .t 877 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x000001b4d7e001b01d01eaf001d01e01fab01b010000376800001f75a0001f75a8b01a15000003758210d000001d4e7f01000037481400000375803100003728bd2d0b0100003718000001d4e7f01000036f80002575a8d1e0000037082a0bbd000003778) (.cut .t 884 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x0000001d4e01f010000376814000003778200c001a00100003758bc110d3a000003788) (.cut .t 889 (unpack 100 0x0) (unpack 100
    0x0000001b4d7eaf0001d01e7fab190c01a001d01e01f01c00001d01e7facda1c0b01000037e80301000037d8b000037e8150c0301000037d8b000037e800011700001e4f7baa01b140a190c320d01000037b80301000037d800001d01e7f01000037b8140000037c8200c00000d75a8a01ced3f0000037e84b0b))))))))))))))) (unpack 100 0x0)))) (.cut .b 0 (.cut .t 363
    (.cut .c 0 (unpack 100 0x0000d7010000110800001b4f01b01000010d8140000010e8200e3300000111800010000117800001175a0001175a8b120a170e0100001138300000011883c09) (.cut .s 0 (unpack 100
    0x001d701a01b01000016980000d731a000d731a8b01000016381c000001658280d0000d731a000d731a8b01000016381c0000016580001b01f01b01bd000015f8170d430e01000015e8) (unpack 100
    0x0001f01d01b000d75a0000d75a8b01000015d800001b4f001b01b01b01b01f100d01b01a001a4b0100001578310000015983d0e00001b01e01b01bdf01b01b0100001588200000015980001b01f01b001375a0001375a8b1b000001548270e570d0100001528cb0000015f8))) (unpack 100 0x0)) (.cut .t 764 (.cut .t 383 (unpack 100 0x0) (.cut .c 0 (.cut .s 0
    (.cut .t 472 (.cut .b 0 (unpack 100 0x000001e4b01baf01b01a001a4b01000019d80501a501a4ba00001978140e0100001958450000019f8) (.cut .t 447 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x0001a001e01f01aab001175a0001175a8b0100001c882b0a03002975a3002975a8b12000001c181e0e) (unpack 100
    0x3001d75a3001d75a8c3001d75a01cbb0100001d680002970100001d58f00001d68190b00031a4b7a01bdc0100001d3800001b4c01b01f01c31a031a4b0100001cc8000100001ca8baeb00001b4f01a0001f4a7b001175a1a0a01b220c0100001c8863000001ce86f0e)))) (unpack 100 0x0)) (.cut .t 451 (.cut .b 0 (unpack 100
    0x00013701a00137001f4abb01b01000018e800000d75a001f000d75abb01b0100001868220000018882e0e54000001908) (.cut .t 429 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x0000d7001175a000d7001175acb01b0100001b68270a00001b01b01baf01b01a0001f4a7b1c000001af8280e) (unpack 100
    0x000001e4b7f001375a110c0001c4f001375a0001375a8c180b0100001c18030100001c08b00001c18150b030100001c08b00001c18000177500001bf8fb260c0100001be80500001f4c7baa01a00000d7001175accfa120b0000d7001175a000d7001175acb1a0a01b220c0100001b6856000001ba8620e)))) (unpack 100 0x0))) (.cut .s 0 (.cut .t 587 (unpack 100 0x0)
    (.cut .b 0 (.cut .t 625 (.cut .d 0 (unpack 100 0x0001f01b002b75a01d01a00001f4d7aab01a0001d4000025c8eb01000025b83d00000260800001f01000024d8eb01b140000024e8200d) (unpack 100
    0x000001d4e7fab01a001a4d001a0001f4a7ddb01a0001d4000026e8eb01000026d80001f01b002b75a01b01000025e80001e01f01aaadb01000025b834000002608400d)) (unpack 100 0x0)) (.cut .t 678 (unpack 100 0x0) (.cut .t 0 (.cut .b 0 (unpack 100
    0x00351a351a4b01a00001e4f7aab01a01b0100002be829000002c38350d0351a351a4b01a00001b4f01baadd00137500002c080001f001375a0001375a8d150a1a0b01a00051a4d700002be8110b0100002bc86a000002c380001170100002ab80000d75a8b01a00100002a78bb29000002ac8350daf0e) (unpack 100
    0x00000001c4b01caf001175a0001175a8b01a001a4c001a01c7b0100002c580351a01c0100002c1811000002c381d0b0001b0100002c08e00002c180001f400002be8eb280c0100002bd891000002c889d0da20e)) (.cut .b 0 (unpack 100 0x0000d70100002da8031a4d031a01d7b0100002d88030100002d58b00002d68150b41000002db801d01e) (.cut .d 0 (.cut .c 0
    (unpack 100 0x0) (.cut .t 736 (.cut .t 723 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x0000d701a000d7001d01f7aeb31a031a4d0100002d8800001f4d700002d88110b01a43000002db8030100002d58051a4d11000002d681d0b) (unpack 100
    0x05001f75a5001f75a8b120c01a5001f701a001f70001f4b7aec01a1b000002df8270d5001f70100002de8f00002df800001c4f01a0001f4a7c130a180d350b0100002dc80002970100002db8001a4c3100002d980001c01f31a031a4c100a150d0100002d8842000002dc84e0b))) (unpack 100 0x0))) (.cut .c 0 (unpack 100
    0x005001f75a5001f75a8b120c5001f75a01cbb0100002de80002970100002db8001a4c0100002d981f000002dc82b0b0000d701a000d7001e01f7aeb31a031a4b01a24000002db803100002d68bb3d0c0100002d58a8000002e08) (.cut .t 750 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x0001170100002f4800001f001375abbea110d00001375a8a01deb01a370a0301a01d700002f08110b) (.cut .a 0 (unpack 100 0x0000100002f58bc00011701a800002f5801c150d0100002f3831000002f68) (unpack 100
    0x002f731a01a000001d4e7b001b01d01e01bdf01b1c0a210c00001c01f01e01c01c01c130b01c01b01e01b01f01c01b2d0a01c350d01b000001f4c7b0100002f8800100002f88bc210d00100002f8800100002f88bc0031a400002f88031a4c140d300b5a0a0100002f68))))))))))) (.cut .t 712 (.cut .t 556 (unpack 100 0x0) (.cut .b 0 (.cut .t 590 (.cut .c 0
    (unpack 100 0x00001f01000023d8eb01b01000023b81e0000023e800001f4b01b01000022e80001f4a7b1d0000022f8290e) (unpack 100 0x00001f4b002f75aed00001d4e7f002f75a0002f75a8d1b0b01000024c8000001f75a8dbaeb0100002498000001f4b7d001d4b01000023d800001f4d7000023b8110b01000023a8390000023e8450e)) (unpack 100 0x0)) (.cut .t 638
    (unpack 100 0x0) (.cut .t 0 (.cut .b 0 (unpack 100 0x000000d70100002958fd000d70100002958001a4d150b01a0301a301a4da00002928140b0100002908500000029685c0e0000d7010000295803100002928bb01000029182600000296800001b4f01b001d75a0001d75a8b01a01b210000028282d0e630d) (unpack 100
    0x00000001b4c7f002975a001c01f002975aeb51a00029751a8000029a8120c051a01c7b01000029880001370100002968f00002978190b0000d7002575a000d7002575acb0100002948240a01b2c0c0100002918a40000029b8b00eb50d)) (.cut .b 0 (unpack 100
    0x0001170100002ab8001175000d75a5000d75a8b01a15000002ab8250d0000d701a8a0001f400002a98ed1b0b0100002a880001f01a01d0100002a6814000002a88200b85000002ac801e01d) (.cut .c 0 (unpack 100
    0x00001d701a001d70001e4f7aeb180c001d70001c4f7a01c110b0100002ae803001175a01c0100002ab815000002ad8210b05000d75a5000d75a8b01b0100002a981f0a0001f400002a78eb340c0100002a68a3000002b0801e) (.cut .d 0 (.cut .t 689 (.cut .t 678 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x050100002aa85000d701a800002aa8120d5000d701a800002aa801d150b01a3d0a0001d400002a78eb) (unpack 100
    0x000d7001d75a000d7001d75acc000d7001d75a01cfd000d7001d75a01c01d120b00001f75a8c00001c4f7b001f75a0001f75a8c1b0d0001f75a0001f75a8c0001f75a01cbd1f0b4d0a0100002ad8030100002ac8001a4c05000d75a8a0000d7500002aa8fc1c0d01a34000002ad8400b))) (unpack 100 0x0)) (.cut .t 700 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x0501a01d01a000013731a8dbaeb0100002be8240a000001d4e7f51a051a4d13000002be81f0b) (unpack 100
    0x000001d01e7bacdf001175a00001c4d7e01c01f001175a170b01a00011701a800002c78120c001a00001b01e01baf01b100a150c1d0d001a00001d4e01faadc01d160b00000001e4f7aacdd100b150a0100002c38030100002c283501a400002c28ec001a01c7d0100002c082e000002c383a0b)))))))))) (unpack 100 0x0))))) (unpack 100 0x0)))), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_17_37 : Covered 5 17 ⟨⟨12,0⟩,⟨5,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨69,75⟩,⟨266,5870⟩⟩ :=
  bisect .s 71 node_17_35 node_17_36

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_17_38 : Covered 5 17 ⟨⟨12,0⟩,⟨5,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨69,75⟩,⟨55,265⟩⟩ := by
  refine ⟨(unpack 100 0x0), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_17_39 : Covered 5 17 ⟨⟨12,0⟩,⟨5,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨69,75⟩,⟨55,5870⟩⟩ :=
  bisect .t 265 node_17_38 branch_17_37

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_17_40 : Covered 5 17 ⟨⟨12,0⟩,⟨4,4⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨69,75⟩,⟨55,5870⟩⟩ := by
  refine ⟨(.cut .t 135 (.cut .s 0 (unpack 100 0x0531a531a4d531a01d7e01a01000007b8200000007e803100000718bd00011701a00117001f4abd01a001170001d4b01b01f01a00001b4f7aad1c0000008282c0e010000080852000000838000001b4f7e010000075814000000768200d82092190100000708) (.cut .t 124 (.cut .t 104 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x0501a5001b01f7aad5001d01b01b01fda01d130e01000007683100000078800001f4e01000006c8110000006d81d0d00001d4b7f01a001a4d001a0001f01b01b01b01b01b01b01f190a1e0d260e01a01000007980001000006f8b00000708150d6309) (unpack 100
    0x0000001d4b01baf01a100e0001b4f01a0001f4a7e130d01000007183600000073800001375a001b01b01b01f001375a140d001b01d01b01b01f001375a01d1a0e010000073848000000758540900001b01f7ea000006980000d701a000d7001b01f7aee01a1b0000006b827093f0d))) (unpack 100 0x0))) (unpack 100 0x0)), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_17_41 : Covered 5 17 ⟨⟨12,0⟩,⟨4,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨69,75⟩,⟨55,5870⟩⟩ :=
  bisect .b 4 node_17_40 branch_17_39

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_17_42 : Covered 5 17 ⟨⟨12,0⟩,⟨4,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨69,75⟩,⟨5871,0⟩⟩ := by
  refine ⟨(unpack 100 0x0), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_17_43 : Covered 5 17 ⟨⟨12,0⟩,⟨4,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨69,75⟩,⟨55,0⟩⟩ :=
  bisect .t 5870 branch_17_41 node_17_42

set_option maxHeartbeats 600000 in
private theorem branch_17_44 : Covered 5 17 ⟨⟨12,0⟩,⟨4,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨63,75⟩,⟨55,0⟩⟩ :=
  bisect .s 68 branch_17_34 branch_17_43

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_17_45 : Covered 5 17 ⟨⟨12,0⟩,⟨4,0⟩,⟨2,2⟩,⟨2,0⟩,⟨2,0⟩,⟨63,75⟩,⟨55,0⟩⟩ := by
  refine ⟨(.cut .s 0 (.cut .t 78 (.cut .b 0 (unpack 100 0x0) (.cut .s 0 (unpack 100 0x000d60001b4c01f01c01e001175a31a01c01000004b80001f01e0100000458110000004681d0c4809010000042800001f4c7e01000004d800011731a8000004d8120c01000004b800100000468bc01000004584b09) (unpack 100
    0x000001f4e001f01e7c01a01c01000004682000000048841904194c110000040800001f4c7e01a001a4c010000047801100000428bc1100000418340977000000498))) (unpack 100 0x0)) (unpack 100 0x01101100000468b9219110901c19000000478)), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_17_46 : Covered 5 17 ⟨⟨12,0⟩,⟨4,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨63,75⟩,⟨55,0⟩⟩ :=
  bisect .c 2 node_17_45 branch_17_44

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_17_47 : Covered 5 17 ⟨⟨12,0⟩,⟨4,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨63,75⟩,⟨27,54⟩⟩ := by
  refine ⟨(unpack 100 0x1), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_17_48 : Covered 5 17 ⟨⟨12,0⟩,⟨4,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨63,75⟩,⟨27,0⟩⟩ :=
  bisect .t 54 node_17_47 branch_17_46

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_17_49 : Covered 5 17 ⟨⟨12,0⟩,⟨4,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨76,94⟩,⟨27,0⟩⟩ := by
  refine ⟨(.cut .t 629 (.cut .t 38 (unpack 100 0x1) (.cut .c 0 (unpack 100 0x011000003b801100000408b9) (.cut .s 0 (.cut .t 90 (unpack 100 0x0) (.cut .b 0 (.cut .s 0 (unpack 100 0x0000d60301a01000006c800000d75a001b01f000d75aee0100000638220000006582e0d400000006e84c0900116219001162198d01000006581c0975000000718) (.cut .t 105
    (.cut .s 0 (unpack 100 0x0001f01e01d0100000668140000006780001f01e01000005e8110000005f81d0d219) (unpack 100
    0x000001d4b01b01fde31a031a4d010000061823000000638031000005b8bd00001b4f01e000d75a0000d75a8d0100000638250000006580001000005c8b000005d8150d4a090001b01f01e01d00001f4e7daa01000006482300000066800001b4f01e01000005d8140000005e8200d5309)) (unpack 100 0x0))) (.cut .s 0 (.cut .t 223 (unpack 100 0x0) (.cut .s 0 (unpack
    100 0x00116219001162198d01000015b8000116219001162198d120000014981e0c) (.cut .b 0 (unpack 100
    0x000d60501000012d8000001f4d7b01b01d01f01b001375a01b01000012982a0000012b8360e00013701a0013701a8b01000012881c0000012a800100001268be350d01000012580501a501a4b01a000117500000f08fe0100000ef828000000f38340dc00000012e8cc09) (.cut .s 0 (.cut .t 537 (.cut .t 331 (unpack 100 0x0) (.cut .c 0 (.cut .t 374 (.cut .b 0
    (unpack 100 0x03010000150800001d75a0001d75a8b120000014d81e0e2d000001518) (unpack 100 0x001770100001758001770100001758fb001770051a4b70000175801b180c01000017380001000016f80301a4000016f8eb0301a4000016f8001a4b140c01000016d83d000001708490e00001f4b01000016d8110a03100001688be230c0100001678)) (unpack 100 0x0))
    (.cut .t 444 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x0000001e4d7baf01d01b0100001d080001f002575a0002575a8d15000001d08210b0100001ce800001d701a8d001d701a001d7001f4abd150b000d75a0000d75a8b0100001c583f000001c884b0e0001d701a01b000d75a0000d75a8b0100001c5826000001c8800301a4b700001be8110e470de6000001d18) (.cut .t
    495 (unpack 100 0x0) (.cut .t 0 (.cut .b 0 (unpack 100 0x000001775a0001775a8d0001775a0001775a8d120b01a05100001fb8bb0100001fa842000001fe84e0e00017701a0017701a8b01a00100001fa8bb0100001f982c000001fd800001f4b01a0001f4a7b13000001f181f0e5b0d) (unpack 100
    0x000000117001375acc00117001375a00117001375acc1a0b0100001fe8000100001fd8b00001fe8150b00001b4f001f4b01b0100001fd81a000001fe801b290c0100001fb887000002008930e980d)) (.cut .b 0 (unpack 100 0x00013701000020880001f01d0100002068110000020781d0b3000000209801e01d) (.cut .c 0 (unpack 100
    0x0531a531a4c000d75a0000d75a8b01000020a80001370100002088fa120b0001370100002088fa01b150c01000020685e0000020d801e) (.cut .d 0 (unpack 100
    0x000001b4d01bac01f01b01c51a051a4d31a0531a531a4c531a01c7d130000020d81f0b01a0000d7002575a000d7002575acc000d7002575a01cfd001375a320a370b0100002088000257001375a00257001375acd00257001375a01dfb01a0001a0001f4a7dda100b420a470c0100002068e20a) (unpack 100
    0x0001f01b7c00001b4c01bae01b01c01f01b01c1c0d01a000001f4c7daadb01a0301a4a7b01a000001f4b7d001d4b01000021580001f01a001a4dda100b2e0000021683a0c0100002128)))))))))) (unpack 100 0x0)) (unpack 100 0x000d6))))) (.cut .t 454 (.cut .t 192 (unpack 100 0x0) (.cut .s 0 (.cut .b 0 (unpack 100
    0x00000001d4f7b0100000fd814000000fe8200e0001b0100000fd8e00000fe800017701a0017701a8b12000000fb81e0e3a0d0100000f9800011701a01a0000d731a8abe0100000d1822000000d582e0d9f000001008219) (.cut .s 0 (unpack 100 0x2) (.cut .t 408 (.cut .t 278 (unpack 100 0x0) (.cut .c 0 (unpack 100
    0x0000001b4e01bac01b01c130f001c01c01fab01a001f75a0001f75a8b0001f75a01bbc01a00011751a0011751a8b0011751a0011751a8b120c280000012f8340e01a0501a501a4b01000012c800001f4b700001298110e290000012e8350c010000128803010000118801ee00001198180ce2000001338) (.cut .t 352 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x00001b01e01d01b01b100f01d01b002575a01a0002570001f4d7ae000016d8180b01000016b803001375a3001375a8b01000016681c000001688280e0001370100001668fa0501a01b700001628110e270da20000016e8) (.cut .t 384 (unpack 100 0x0) (.cut .t 0 (unpack 100
    0x0000001b01f7c001c01f01cab31a031a4b01a000000d75a8bbaec01000018683c0000018a8480e4d0d00301000018883001f000d75a0000d75a8d15000001888210b01000018683a000001898460e000001e4b7f000d75a0000d75a8b01b0100001868280000018880001b400001818ee440d930c) (.cut .b 0 (unpack 100
    0x00001b4f01d01b01000018e800001f4d01aa000018e8140b2f0000018f801e01d) (.cut .c 0 (unpack 100 0x00001370001f4c7a01a110b00137001f01b01000018e8110000018f80001a4a7b2a0c4400000190801e) (unpack 100
    0x0051a4d051a0001c4f01c51add130b01a0501a400001978eb001a01b7c010000195800001d4b0001d4b01b01d01b100c01b01f01c01d01b51a01a000013701a8dbaeb000013701a8d0013701a0013701a8d120b210a01b290c01000018e8770a7c0e))))))))) (unpack 100 0x0)))) (.cut .b 0 (.cut .s 0 (unpack 100
    0x00000d70001d4b01f31a031a4b0100000f381d000000f582d0e030100000f38b00000f4800001f4b700000f18110e2a0d0100000f08000001e4b01b01bdf01b0100000cd80000d75a8e0100000cb831000000ce83d0dab000000f68) (.cut .t 242 (.cut .s 0 (unpack 100
    0x001d01b01f01b01a01a000117001d75a00117001d75acb1a0a1f0e0100000ee80001d70100000ee8031a4e150a1a0d0100000ec80001f01b01a01e0100000c8817000000ca8230d) (unpack 100
    0x000001d4b7f001d01f7b0100000e880000d751a000d751a8b12000000e881e0e01a050100000e68001a4e11000000e781d0d0100000e486d000000e98000001f4e7b01b01f01b51a01a0001f01b001175aea110e0100000c1838000000c58440d)) (unpack 100 0x0))) (.cut .s 0 (.cut .t 384 (.cut .t 265 (unpack 100 0x0) (.cut .c 0 (.cut .t 293 (.cut .b 0
    (unpack 100 0x0001b01000010d800011731a0011731a8b120a170e290000010e8) (unpack 100 0x301a3001f4a7b01a3001b01f01b01a001a4b130000012481f0c01a00001c4b0001c4b01c01bdf01b001775a0001775a8c2a000001218360e01000011f8000177000d75a00177000d75acb01000011e800001b4f51a051a4b100a150e3d0a420c01000011b8)) (unpack 100 0x0))
    (.cut .t 334 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x00001f4d001f01d7b01b0100001588000001f4d7b01a0001f01d7aab0100001538230000015582f0e00001b01e01b01bdf01b001375a0001375a8b01000015282e0000015480000d70001f4b7a01b110000015081d0e5b0daf000001598) (.cut .t 361 (unpack 100 0x0) (.cut .t 0 (unpack 100
    0x005301000017283000d7001375ac00001728160b0001375a01bbc01000017083c000001738480e4d0d00000d7001375a01b010000170819000001728250e000001e4f7b01000016f8140000017080001b01f01b01000016b8001a4b1a0000016c8260e4a0d780c) (.cut .b 0 (unpack 100 0x00011700001b01b7fadda00117001f01d7aeb01b01a2a00000178801e01d) (.cut .c 0
    (unpack 100 0x0000d70100001788000d70011701a800001788160b00001f4b7a01bdc01a3b00000179801e) (unpack 100 0x50000001b01b7e01b01b100f150c1a0d1f0a50001f4c001f01c7d100a150b01a001a4b01000017d8000001f4d7b01a00001f4d7aab190a1e0c01000017c803000d75a01b01a000011701a8b00117001d4abb180a1d0c0100001768390a3e0e)))))))))
    (unpack 100 0x0)) (.cut .t 373 (.cut .t 248 (unpack 100 0x0) (.cut .s 0 (.cut .c 0 (unpack 100
    0x0001d701a001d701a8b001d701a001d701a8b120c01000011c8000001b01b7c01bdf01a0001f4a7b31a0001b01b01f31a031a4b130000011a81f0c420a470e010000118803010000118803100001168be180a1d0c010000115800001f4b010000107800001b4f01baade01000010582a000001088360cec0000011e8) (.cut .t 326 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x0000d701a000d700001e4f7daa110b01000014e80001b01d01b01b01f01d01b001d75a51a051a4b01000014a8300000014d83c0e05001175a5001175a8b01000014981c0a0001f01b01ba00001478140e390da4000001508) (.cut .t 352 (unpack 100 0x0) (.cut .t 0 (unpack 100
    0x000001770100001688001773001375a800001688160b001773001375a80000168801b190c0100001668500000016985c0e610d003001375a01b010000166815000001688210e0001170100001658f000016680001b400001618ee290d530c) (.cut .b 0 (unpack 100 0x00025701a001d75a00257001e01d01f01d001d75a140000016c8240b370000016d801e01d) (.cut .c 0
    (unpack 100 0x00002575a0002575a8b01a00025701000016c80001d75a8b190000016d8250c3e0000016e801e) (.cut .d 0 (unpack 100 0x000001d4b7c01b01f01c01d01b31a01a001a4b002575000016d8000001b4f7d0001d4f01dab002575a0002575a8b270a2c0c01000016c86d000001708) (unpack 100
    0x00001b01e01d01b01b100f150c00001e4c7b01f01c100d51a001f01c01d51adb31a031a4b01a03000d75a3000d75a8b001375a0001375a8b230000017382f0c0100001708))))))))) (.cut .c 0 (unpack 100
    0x0001c01b01f000d75a0000d75a8b0000d75a01bbc01a00001c01c7b01c01b01c01b01f00001c4b7faa01b01c2b0a300e01000010e80001b01000010d800011731a0011731a8b120a170e290000010e8350c010000109800001f4b0100000fd80001770100000fa8fa120e27000000fe8330ce3000001128) (.cut .t 352 (.cut .t 310 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x000001f4d7b51a051a4b01000013e80001d700001b4f7d0001f4d7b130a31a031a4b01000013a82f0000013d83b0e0301a301a4b0100001398140a0001f01b31a01bd00001388170e340d94000001408) (.cut .t 334 (unpack 100 0x0) (.cut .t 0 (unpack 100
    0x0000001f01c0100001558110b00100001558001a4b110c010000153835000001568410e460d000001b01b01bad01b01b01f01d01b01a01a00001f4d7aab010000153838000001568440e00001f4b001375a0001375a8b0100001528220000015480000d701a01bb00001508150e470d940c) (.cut .b 0 (unpack 100 0x000001b4f7d0001e01f7dab01a001a4b1f00000159801e01d)
    (.cut .c 0 (unpack 100 0x0000001c4e7b001b01e01bac01b190f0001e4b01b01fdc01b00001f4c7baa01a001a4b00001f4b7a01bdc01000015885e0a01e) (.cut .d 0 (unpack 100
    0x00001f4c0001c4b01f01cdd001f01c01dab01000015b800001f4c001f01c7d01a130000015b81f0b01000015980001f01d01b00001b4f7d001d4b100a01a001a4b270000015b8330c01000015889a0000015c8) (unpack 100 0x001a001f01c01d00001f4c7daa160b000001e4b01fad001f01d7b160a01b1e0c01000015e8)))))))) (unpack 100 0x0))))) (unpack 100
    0x0)))))) (unpack 100 0x0))))) (.cut .t 344 (.cut .t 81 (unpack 100 0x1) (.cut .b 0 (unpack 100 0x01141914194da9d000005b800000001d4e01dab01d01b01b160f01e01d00001f4e7daa01000005b8370000005d801100000568bd0000001b01b01b01bdf100e150d01000005d8240000005e801100000588bd3d0921900116419899e000000628aa09) (.cut .s 0
    (.cut .t 169 (unpack 100 0x0) (.cut .s 0 (unpack 100 0x001164190100000eb8000116419800000e68120c) (.cut .b 0 (unpack 100
    0x0000100000c780301a400000c78ee001a01e7d0100000c582e000000c880501a01a001a4e0100000aa817000000ad8230d050013701a800000cf8120e001a0001b01f01baade130d0100000cd805001775a5001775a8e0100000b081c000000b28280d6409c9000000d08219) (.cut .s 0 (unpack 100 0x2) (.cut .t 299 (.cut .s 0 (.cut .t 222 (unpack 100 0x0) (.cut
    .c 0 (unpack 100 0x0001170100000ef800117001d7001375ac00000ef81a0e01a0001370100000ed800100000eb8be1c000000ee8280c0100000ea8030100000e083001d701a001d7001f4abb15000000e08210e30000000e183c0ca6000000f08) (.cut .t 269 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x000001d4f7b01000011280000d70100001108f00001118190e0001a001a4b01ada0001f01b7000010e8110e250d5a000001138) (.cut .t 286 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x000001d4f7b01000012580001a001d01f01aab01000012181a000001238260e0001b01f01a001a4b01a130a000177000d75a01bf00001208190e350d77000001268) (.cut .t 289
    (unpack 100 0x0) (.cut .c 0 (unpack 100 0x00001c4f001c01f7b01b01a00001f4b7aac01000012580300001c4f7baa01b01c0001a001a4bacda220000012582e0e5e000001278) (unpack 100
    0x000001c4d7fab001375a00001e4d7c01c01d01f001375a1a0b01a00013701a0013701a8b120000012a81e0c01a0501a501a4b500001b4d7f0001d4f7b130a01b1b0c290a2e0e01a))))))))) (.cut .t 282 (.cut .t 213 (unpack 100 0x0) (.cut .c 0 (unpack 100
    0x00001c01b7f01b01c01a01a00001c4b01f01b01c00001f4b7caa1c0a210e0100000e28000001f4b7e001e4b01b01b01b01f001775a0001775a8b31a01e330a380c0100000e080001b51a051a4ed00000d78170ca6000000e68) (.cut .t 254 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x0501a501a4b01a0300001d4b7faa3001d01f7aab190a1e0e01a00001f4b01000010080001f731a001f731a8b120000010081e0e330a380d6e000001058) (.cut .t 270 (unpack 100 0x0) (.cut .t 0 (unpack 100
    0x000011701a0011701a8b01a00117001a001a4ba00001138180c01a340e390d00011700001d4b7f01a00001d4f7aab010000111823000001138330e0001b01b01f000d75a0000d75a8b01a1e0000011280001f01a0001f4a7b100000011081c0e4a0d860c) (.cut .b 0 (unpack 100 0x0301a301a4ba0000116801e01d) (unpack 100
    0x0001b4c00001c4e7b01b01c01b01c160d01b01f31a031a4b031a01b7c010000118800001b01c7d0001d4c01c01ddb0001c01b7d01b01c01b01c01d01b1c0f000001c4d7bafda0001c01d01faadb01c01a5d000001188690e00301a4b301a301a4bac1300000116801e220d)))))))) (unpack 100 0x0))) (unpack 100 0x0)))))) (.cut .t 272 (.cut .t 156 (unpack 100 0x0)
    (.cut .s 0 (unpack 100 0x241924194d0100000cb80241924194da00000c38140c) (.cut .b 0 (.cut .t 188 (.cut .s 0 (unpack 100 0x3001375a3001375a8e01a00001f4b001175a0001175a8e180a1d0d0100000b8800000d75a0000d75a8e0100000a181c000000a38280d) (unpack 100
    0x00001f4b31a031a4e01a030001f4b7a01a001a4e13000000b581f0d0100000b2840000000b680001170100000b880011700000d75a8eb00000b88190d0100000b6836000000b984209000001b01b7f001375a110e160000009e800001b4f01e0100000a0814000000a182009460d)) (unpack 100 0x0)) (.cut .t 259 (.cut .t 191 (unpack 100 0x0) (.cut .s 0 (.cut .c 0
    (unpack 100 0x050100000d585001170001f4b7a00117001b01f01baa110c23000000d582f0e01a0000d70100000d28001a4e150a1a0c0100000d080001f01b01a00001f4b7aae0100000c7820000000c982c0c99000000d68) (.cut .t 235 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x0000100000ee8be0001370100000ed8f00000ee80001b400000ec8ee290d3b000000f08)
    (.cut .t 248 (unpack 100 0x0) (.cut .t 0 (unpack 100 0x000000d701a000d701a8b120c0100000fb8210e260d0000d701a000d701a8b0100000fb81c0e000d7001b01f01b0100000fb814000000fc800001f4b700000f98110e390d5e0c) (unpack 100
    0x3000001b01b7cad001c01d7b160f1b0a01b01c000001d4f7bacda01a00001f731a8b001f731a001f731a8b120c210a260e0100000fe80001f731a001f731a8b01c01a00001c4b01f01b01c100a150e310a360d0301a01e700000ff801d140c)))))) (.cut .c 0 (.cut .s 0 (unpack 100
    0x0000d731a000d731a8c01a00001f4b001b01b01f01bdc160a1b0e01a005001375a8ebaec0100000ce8000001b01b01b01b01b100f01b180e0100000c5827000000c68330c88000000d38) (unpack 100
    0x0000001e4c01cab01c01b130f01b01c01a000d75a00001b01b7c01b01f01b000d75a0000d75a8c24000000cd8300e01a030100000ca8001a4e110a160c0100000c8800031a4e700000c18110c98000000ce8)) (.cut .s 0 (.cut .t 254 (.cut .t 232 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x030100000ec800001f4b0100000ea811000000eb81d0e00001b4f01b01ada01e130d43000000ed8) (.cut .t 245 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x00017701a00177001f4abb01a01e01a0301a301a4b000d75a0000d75a8e1b0a200d42000000fb8) (unpack 100
    0x000001d4b7f01bdc0100000fd80000d701a000d70001c4d001c01d7f100a190b000d70001b01b01bad01b01f130a01b1f0c001775a01a52000000fd85e0e000017701a8b0017701a00177001f4abb150c01a270a000001c4b7f01b01c10000000f981c0e4c0d0100000f88))))) (unpack 100 0x0)) (.cut .t 246 (.cut .t 225 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x000100000e580001a001d01f01aab01a13000000e581f0e0001f01b0100000e3811000000e48000177500000e28fe2e0d60000000e68) (.cut .t 238 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x050100000f28000001d4b7f001d01f7b0100000f081d000000f18290e38000000f380001e400000f08ed) (unpack 100
    0x000d70100000f58000d7031a0001c4d01f31adb001d01b01f31a031a4b130c2a000000f583a0e0100000f380351a351a4c01a0001c01b01f01b01a0001b4a7c190a1e0e0100000f0839000000f48450d))))) (unpack 100 0x0)))))) (unpack 100 0x0))))) (unpack 100 0x0))))) (unpack 100 0x0))))) (unpack 100 0x0)), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_17_50 : Covered 5 17 ⟨⟨12,0⟩,⟨4,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨63,94⟩,⟨27,0⟩⟩ :=
  bisect .s 75 branch_17_48 node_17_49

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_17_51 : Covered 5 17 ⟨⟨12,0⟩,⟨4,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨63,94⟩,⟨13,26⟩⟩ := by
  refine ⟨(unpack 100 0x1), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_17_52 : Covered 5 17 ⟨⟨12,0⟩,⟨4,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨63,94⟩,⟨13,0⟩⟩ :=
  bisect .t 26 node_17_51 branch_17_50

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_17_53 : Covered 5 17 ⟨⟨12,0⟩,⟨3,3⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨63,94⟩,⟨13,0⟩⟩ := by
  refine ⟨(unpack 100 0x011000001c8), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_17_54 : Covered 5 17 ⟨⟨12,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨63,94⟩,⟨13,0⟩⟩ :=
  bisect .b 3 node_17_53 branch_17_52

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_17_55 : Covered 5 17 ⟨⟨12,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨47,62⟩,⟨13,0⟩⟩ := by
  refine ⟨(.cut .b 0 (unpack 100 0x01100000218) (.cut .t 0 (unpack 100 0x1) (.cut .s 0 (.cut .t 0 (unpack 100 0x0) (.cut .c 0 (.cut .s 0 (.cut .t 134 (.cut .b 0 (unpack 100 0x04501a5001f4a7e010000041817091c0000004380001f01e0100000438110000004481d09) (.cut .s 0 (unpack 100
    0x00001b4f0100000858110c00001b4c0001c4b01b01cdf31a1900000085801c280e010000083800000d75a0000d75a8e120000008181e0c01000007f8000001f4a7ea00000708140c01000006e8) (unpack 100
    0x0400001c4b01caf01a001a4c000d75a0000d75a8e01000007f80501000007d800001b01b01b01b01b100f150a1a0e290a2e0c01000007b80301000006d83001b01f51aa000006d8140e01000006b82d0000006e8390caa090100000638b9000000828))) (unpack 100 0x0)) (.cut .t 114 (.cut .b 0 (unpack 100
    0x000001f4e01000003a8110000003b8001f01e01000003b81109320000003c80001f01e01000003d8001000003d8b91e0000003e82a09) (.cut .s 0 (unpack 100
    0x00001c4b01b01c01f01a01c31a031a4e01a05000d75a5000d75a8e120000006c81e0c01000006a84e00000070800013701a00137001b01f7aee18000000608240c00001c4e7b01c01b01b01c01f31a031a4c01a001a4e01a031000006e8bc01000006d80001e0100000608e00000618180c610901000005e8) (unpack 100
    0x0000011701a8c0011701a01cbe01a0001f01a0001f4a7e100a150c01000006483e0000006880351a01e01aa000005b8140c000d701a01c01a0001c4a7e01a00011701a01ebaec01000006680001f01a01e01000005b8140000005d8200c58090100000588c80000006b8))) (unpack 100 0x0))) (.cut .s 0 (.cut .t 0 (unpack 100 0x0) (.cut .b 0 (.cut .s 0 (.cut .t
    1157 (.cut .t 554 (unpack 100 0x0) (.cut .c 0 (unpack 100 0x0001b01b01e01f01b01a01a001a4b01a01b01000025180301000022d8001000022b8bb180000022e8240e54000002568) (.cut .t 961 (unpack 100 0x0) (.cut .d 0 (unpack 100
    0x050100003f880000d70100003f68f00003f78190d001a0001f400003f48ed140b01a00031a4d700003f08110b0100003ed80001f01b51a01b01a00100003c88bb0100003c7801b2a000003cb8360d9c000003f98) (.cut .t 1084 (unpack 100 0x0) (.cut .c 0 (unpack 100
    0x0031a001b01f01b31ade031a01e7b010000446800001175a0001175a8e120a170b01000044380000d75000043d8fb5c000004488) (.cut .t 1139 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0301a30001d4f7aae01000047680531a01e7aad26000004788) (.cut .t 1147 (unpack 100 0x0) (unpack 100
    0x0001b01d7f01a00001d4f7aab31a0001b01b01d01f01b31a130000048481f0e003d750000482803003d75a3003d75a8e120a170b010000481800001d731a001d731a8b120e001d731a01ebb01000047e82e0a330d00001d731a8e01000047e8150a0001f7003b75a001f7003b75ace1a0000047d8260d440b)))))))))) (unpack 100 0x0)) (.cut .t 911 (.cut .s 0 (.cut .t 491
    (unpack 100 0x0) (.cut .c 0 (unpack 100 0x0531a01b01000020b8000137500002098fb01000020880001170100001ed8001a4b15000001ee8210e510000020d8) (.cut .t 787 (unpack 100 0x0) (.cut .d 0 (unpack 100
    0x05010000337800001a4b7aad001a0001f400003358ed140b01a0001d400003318eb01000033080000d70100003188001a4b01a01b1b000003198270d77000003388) (.cut .t 864 (unpack 100 0x0) (.cut .c 0 (unpack 100 0x0001d701a31a01b0100003668000117500003618fb29000003698) (unpack 100
    0x000d701a000d700001d4f7eaa110b01000038d80301a30001f4b7aae3001f4a01eab01a1f0000038d82b0d0301a3001f4a7e01a100000038d80001375000038a8fd2d0b01a00001d4f01e01000038680001f75a8d1e0000038782a0b0100003848))))))) (unpack 100 0x4)) (unpack 100 0x0))) (unpack 100 0x0))) (.cut .t 0 (unpack 100 0x0) (.cut .b 0 (.cut .s
    0 (.cut .t 456 (.cut .t 292 (unpack 100 0x0) (.cut .s 0 (.cut .c 0 (unpack 100 0x00001d75a0001d75a8b01000014b8000117500001418fe0100001408370000014d8) (unpack 100
    0x0001d701a8d001d701a001d70001e4f7aed180b000d75a0000d75a8b0100001c5800301a4b700001be8110d0100001bc80001b01f01d01b001775a01a00100001b18bb0100001b080301a301a4b01a0001f4a7b16000001ab8220d54000001b48600e0100001a88)) (.cut .c 0 (unpack 100 0x00001b4f001f4b31a01b01000013680501000012d8baee2d000001388) (unpack 100
    0x000001d4b01e01bdf01d01b0100001a080301a30001e4f7aad10000001a081c0b01000019e80001d701a001d7001f4abb15000001998210d0100001978000013701a8d0013701a0013701a8d120b01b01000018e800001f4b700001888110d430000019084f0e0100001878d6000001a18)))) (unpack 100 0x0)) (.cut .t 358 (.cut .t 249 (unpack 100 0x0) (.cut .s 0
    (unpack 100 0x00117000d75a00117000d75acb010000164800001f4b01a01bd00001608170d01000015e8000001f4d7b01b010000158800001f4b001375a0001375a8b18000001548240d3f0000015984b0e01000015280301a301a4b010000114800001f4b7000010e8110e01000010d8330000011683f0d) (unpack 100
    0x0301000014d800001f4b01ba00001498140d010000148800017700001f4d7baa01a001a4b01000014280001b01b01f01b51a01b130000014081f0d47000001458530e01000013e88e0000014e80001770100001068001a4e15000001078210d))) (unpack 100 0x0))) (unpack 100 0x0)))))) (.cut .t 0 (unpack 100 0x1) (.cut .c 0 (.cut .s 0 (unpack 100
    0x0020001b01b01fac01a000001b4f7caade01000005c800351a4e7aac01000005980001e0100000518e00000528180c5b0901000004e86a0000005e842190100000518e90110000038804219400000398e91b0ca5000000658) (.cut .t 87 (.cut .b 0 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x30011701000005580001f01e7aac010000053825000000568000d65900011731a0011731a8e120000004d8000d659250c01000004b8) (.cut .t 84 (.cut .t 71 (unpack 100 0x0) (unpack 100
    0x003000d75a8e3000d75a01ebc01000004e82200000050800100000488bc00001b4c01f01c0001f4c7a0001f01c7aae01a01c0100000508320000005380001a400000498ec4e090001c4b01c01f01c01e00001f4c7eaa01a00001f4e700000518110c010000050800001f4e0100000498110000004a81d0c6209)) (unpack 100 0x0)))) (unpack 100 0x0))) (.cut .s 0 (unpack
    100 0x002000d70100000f580501a5001f4a7bda100d01a000001375a8db00000f08150e0100000ed800001f4b0100000cc80001f01b700000c98110e26000000cd8320d0100000c8889098e000000f6804219400001298e9aa0c01a) (.cut .t 0 (unpack 100 0x0) (.cut .b 0 (.cut .s 0 (unpack 100
    0x00000001f4b7aad0100000c48000100000c28001a4d110a160e0100000c083b000000c6800001b01b7f001f4b0100000aa8001a4e20000000ab82c0d000d6590100000a6888000000cd8) (.cut .t 187 (.cut .s 0 (unpack 100 0x001370100000ba80001175a8d01a000000d75a8dbaee0100000b680000d701a01eb00000a28150d0100000a08) (.cut .s 0 (unpack 100
    0x00030100000b48b00000b58150d00001d01b7f001d01f7b0100000b381d000000b4805100000b28bd360e0100000b180001e4000009e8ed01000009d878000000b68) (unpack 100 0x00001b4d001d4b01f01b0100000ad8000001e4b01b01bdf001e01f7b190a1e0d01a0001a01d7aae0100000a980001a01e700000988110d010000096877000000ae8))) (unpack 100 0x0)))
    (.cut .s 0 (.cut .t 0 (unpack 100 0x0) (.cut .t 0 (unpack 100 0x0) (.cut .b 0 (.cut .s 0 (unpack 100 0x000d6) (.cut .t 0 (unpack 100 0x0) (.cut .c 0 (.cut .t 14068 (.cut .t 6399 (unpack 100 0x0) (.cut .d 0 (unpack 100
    0x0001b010001a9880000d750001a958fb010001a94801b010001a89801b010001a69801b010001a0b800100019008bb5d00001a998) (.cut .t 12371 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0001e01f01a010003086801e17000030888) (.cut .t 13411 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x00001f4e0100034a080000d7500034648fe22000034a18)
    (.cut .t 13798 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0001000362780001f400035e78ee1b000036288) (.cut .t 13933 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0002f70100036ae8f00036af801e) (unpack 100
    0x0001b01b7f001f4b01e004775a0004775a8b01a00001f4e700036f18110b0100036f0800043701a800036ed8120b0100036eb80001f7500036dd8fb0100036dc8030100036b0801b0100036ae8000617500036a98fb0100036a880001375000369a8fb01000369984e000036b185a0e))))))))))) (unpack 100 0x0)) (unpack 100 0x0)))) (unpack 100 0x0)))) (.cut .t 0
    (unpack 100 0x0) (.cut .s 0 (.cut .t 0 (unpack 100 0x0) (.cut .b 0 (.cut .t 0 (unpack 100 0x0) (.cut .c 0 (.cut .t 2711 (.cut .t 2215 (unpack 100 0x0) (.cut .d 0 (unpack 100 0x0001170100008d5800100008d18bb0100008d0801b0100008c680001f400008a88eb43000008d68) (unpack 100
    0x0001f4b01b010000a9680031a031a4b01ad0000a958170e0010000a9580010000a928be180b010000a9180001f010000a8f80001f4a7e1700000a908230b010000a8d80001e40000a808eb010000a7e80002f7010000a53801e1200000a5481e0b010000a518))) (unpack 100 0x0)) (unpack 100 0x0))) (unpack 100 0x0))) (.cut .t 0 (unpack 100 0x0) (.cut .s 0
    (unpack 100 0x000301a01e001775a0001775a8b01a0001e400007968eb01000079580001e4000078e8eb01000078d8000437500007778fb01000077680001370100006aa8001370025701a800006aa8160b01b0100006a88000177500006a28fb0100006a1801b54000006ab8600e0100006908d80000079a8e40d01aec0c) (.cut .b 0 (.cut .t 0 (unpack 100 0x0) (.cut .c 0
    (unpack 100 0x03001175a3001175a8e3001175a01ebb01a00001f4e7aab0100004e580000d701a000d7001f4abe15000004e38210b0100004e1801b0100004d8803003d75a3003d75a8b01a001a4b01a01b01000047e801b2e0000048383a0e0100004768bc000004e88) (.cut .t 0 (unpack 100 0x0) (.cut .t 0 (unpack 100 0x0) (.cut .t 0 (unpack 100 0x0) (.cut .d
    0 (.cut .t 17465 (.cut .c 0 (unpack 100 0x05010002545800100025428bb010002541801b01000253b801b010002526805100024e88bb0100024e7801b010002430803100022348bb010002233877000025468) (.cut .t 14397 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0001d010003a96800011750003a748fd010003a73801d2c00003a988) (.cut .t 15825
    (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0001d01f0100040ae80001d75a8d0100040ac801d010004081832000040af801d) (.cut .c 0 (unpack 100 0x000c5731a01b01000410b80001d7500041098fb010004108801b01000410180009d7500040ed8fb0100040ec80001d7500040ad8fb0100040ac80001f40003ff08eb010003fef88d0000410d8) (.cut .t 17104
    (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0001d0100042fe801d11000043008) (.cut .t 17310 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x00031a4d0100043cd80001f4000439f8ed21000043d08) (.cut .t 17381 (unpack 100 0x0) (.cut .c 0 (unpack 100
    0x000f1701a00f1701a8b01b0100044068000117500044048fb01000440380001f400043fd8eb0100043fc85400004408801b) (unpack 100 0x001b01000443880002b751a002b751a8b01000443581c000044378280d00100044368000e97500044338fd1c0b01a0001d4000442e8eb01000442b8000001f4a7d010004413814000044168200b))))))))))))) (unpack 100 0x0))
    (.cut .t 0 (unpack 100 0x0) (.cut .c 0 (.cut .t 28231 (.cut .t 22158 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x00017701000572180001775000568f8fe20000057228) (.cut .t 25736 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0001f01e01000654e801e140000654f8) (.cut .t 27199 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x000117010006b1d80010006a408be1c00006b1e8) (.cut .t 27725 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x03002975a01e010006d3381500006d358000ad750006c4e8fe) (.cut .d 0 (unpack 100 0x00001b01b7f01b011575a0011575a8b01a01b010006d58801b010006d51800011750006d3e8fb010006d3d8000e3750006d018fb010006d0087100006d5c8)
    (unpack 100 0x0017701a0017701a8e0017701a01ebb010006e45800025751a0025751a8e120a170b010006e428000006175a8eb0006e3d8150b010006e3b800001f4e70006e288110b010006e27805000d75a01eb0006deb8150b010006de98)))))))))) (unpack 100 0x0)) (unpack 100
    0x000001e010b1a31980310b1a0368be010b1a035800013750af088d8fe010af088c80001375027c65b8fe01027c65a85b00b1a31d8670d01a01a720b01a01a))))))))) (unpack 100 0x0))))))))))))))), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_17_56 : Covered 5 17 ⟨⟨12,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨47,94⟩,⟨13,0⟩⟩ :=
  bisect .s 62 node_17_55 branch_17_54

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_17_57 : Covered 5 17 ⟨⟨12,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨47,94⟩,⟨6,12⟩⟩ := by
  refine ⟨(unpack 100 0x1), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_17_58 : Covered 5 17 ⟨⟨12,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨47,94⟩,⟨6,0⟩⟩ :=
  bisect .t 12 node_17_57 branch_17_56

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_17_59 : Covered 5 17 ⟨⟨12,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨95,0⟩,⟨6,0⟩⟩ := by
  refine ⟨(.cut .t 237 (.cut .t 14 (unpack 100 0x1) (.cut .s 0 (.cut .b 0 (unpack 100 0x01100000188) (.cut .t 32 (unpack 100 0x1) (.cut .s 0 (.cut .c 0 (unpack 100 0x0110000033801100000378b9) (.cut .s 0 (.cut .t 72 (unpack 100 0x1) (.cut .b 0 (unpack 100 0x0110000052801100000578b9) (.cut .s 0 (.cut .t 140 (unpack 100
    0x0) (.cut .s 0 (.cut .b 0 (.cut .t 0 (.cut .s 0 (unpack 100 0x000001e4d7fab01a000001b4d01b01b01d01b130f01b1b0a200e01a000001f4b7eaadd0100000ad800001f4e0100000988110000009981d0d) (unpack 100
    0x030100000a8830001b4f001175a0001175a8e18000000a88240d0100000a683d000000a980000d701a000d70001b4f7aee0100000938220000009582e0d0013659)) (unpack 100 0x0)) (.cut .t 177 (unpack 100 0x0) (.cut .s 0 (.cut .c 0 (unpack 100
    0x000001f4b7c01a000001f4b7caade0100000c48050100000c3850001b01b7f01b001175a14000000c38200e2f000000c483b0c0100000c1800001370001f4b7aee0100000b981b0a200c93000000c68) (.cut .t 216 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x00001a4b00001b4d001d01d7b01f130a01b1b0e0100000db800001b4f01a001a4b001375a0001375a8e21000000db82d0d61000000dd8) (.cut .t 228 (unpack 100 0x0) (.cut .t 0 (unpack 100 0x00000d751a000d751a8b000d751a000d751a8b120c01a2b0e300d0000d751a000d751a8b01a150e001a00100000e58be110d2f0c) (unpack 100
    0x301a30001c4d01faadb3001d01b01faa01b100c01a01a00001b4c001c01b01cad001d01c01c01ddb01f000001c4d7bafda00001c4d01faadb0001d01b01faa01b100c01a5a000000eb8660e00001f4b001b01f01bac13000000e9801e220d000001e4b7d001d4b01f01b16000000e9801e01d280c)))))) (.cut .s 0 (unpack 100 0x00136) (.cut .c 0 (unpack 100
    0x0001770100000bd80017700001c4b7f001c01f7b001b01b01b01f01b100c31a2a000000bd83a0e01a00001370001f4b7aee110a160c0100000b980001b01f01b0100000b380001f01b51aa00000b38140e2c000000b48380cb0000000be8) (.cut .t 224 (.cut .t 206 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x0301a30001b01d01baf01b100a150e01a005001375a8ebaed30000000d28) (.cut .t 216 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x030100000dd800001b01d01baf01b100a150e01a0001a001a4b001375a0001375a8e1b0a200d4b000000de8) (unpack 100
    0x001d701a001d701a8b001d701a001d70001d4f7aeb180c31a031a4e01a030100000dd8300001c4b01b01c01b01c01b160f01a00001c4f7aab0001f4a01bac36000000dd8420e51000000de85d0d0100000db8))))) (unpack 100 0x0))))))) (.cut .b 0 (.cut .t 166 (.cut .s 0 (unpack 100
    0x300001b4d001d4b01b100f01a00001d4b01b01fda100e01a00000d75a0000d75a8e120a170d4a000000a582190100000a18000137001b01f01e01000009081400000091821927000000928330d) (unpack 100 0x000001b01f01aae0001b01f7a01edd01000009e826000000a08000d65939000000a180000d7001775a000d659130000008e81f0d)) (unpack 100 0x0)) (.cut .t
    219 (.cut .s 0 (.cut .t 172 (unpack 100 0x0) (.cut .c 0 (unpack 100 0x00011700001c4b7f001f4b001b01f01bac000d75a0000d75a8e01a0031a031a4eaadc0100000b4849000000b88000001f4b51aaed00000ae8170c21977000000b98) (.cut .t 198 (unpack 100 0x0) (.cut .s 0 (unpack 100 0x2) (.cut .b 0 (unpack 100
    0x0301a3001f01b7aae0100000c9800001f4b0100000c8800100000c88be1e000000c982a0d48000000cb8) (.cut .t 216 (.cut .t 209 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x050100000d585001170001f4b7ae00000d58180e01a0000d731a000d731a8e120a170d45000000d68) (unpack 100
    0x001a0001c01d7f01adb0001d4b01f01a00001d4f7aab190c00001d01c7b01c01d01b01f160a01b01c210e0100000d68050100000d5850011701a001170001f4b7aec18000000d58240e33000000d683f0d0100000d38))) (unpack 100 0x0))))))) (.cut .t 211 (.cut .t 168 (unpack 100 0x0) (.cut .c 0 (unpack 100
    0x005001775a5001775a8e01a000001f4b7eaadc0100000af82e000000b2803100000a98bc000d6594e000000b58) (.cut .t 192 (unpack 100 0x0) (.cut .s 0 (unpack 100 0x000d6) (.cut .b 0 (unpack 100 0x0051a051a4e0100000c3800001f4b0100000c2800011701a800000c28120e27000000c38330d4b000000c58) (unpack 100
    0x050100000cf85001375a5001375a8c01a150e001a000001c4b7f001c01f7b01c160a1b0e230d01a00001b01d01b01f01b100e0100000cd80001f01b000d75a31a031a4e17000000cd8230d46000000ce8520c0100000ca8ae000000d08)))))) (unpack 100 0x0))) (unpack 100 0x0))))) (.cut .t 205 (.cut .t 128 (unpack 100 0x0) (.cut .s 0 (.cut .b 0 (unpack
    100 0x0000116000001d4b01bafde010000098800100000988bd270901000009683a000000998000116019800000888120d00001d4b01baf01e001375a01a00013701a00137001b01f7aee180000009d8240d01000009b800011701a01000008a8120000008c81e0d6e09ce0a) (.cut .t 159 (unpack 100 0x0) (.cut .s 0 (.cut .c 0 (unpack 100
    0x000001c4b7f001f4b001b01f01bac01e0100000ae80001f01b51a051a4e10000000ae81c0c0100000ac800100000a68bc60000000af8) (.cut .t 190 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x000001e4d7b01b01d01b01f01b31a031a4e01a00001f4b01eaadd34000000c18) (.cut .t 198 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x00001e4b001f01b01b01e01b100d01b01b01d01b01f01b01a0001b01d01b01f01b100a150e01a0031a031a4eaadd5b000000ca8) (unpack 100
    0x000001e4c01caddb000001c4d7b001d01b7c01b160e01c01b01d01b01c01b01c01d01b360f01b000d75a0000d75a8c01a0301a301a4caade0100000c98000001c4b7f001c01f7b01c01a000001c4b7f001c01f7b01c160a1b0e380a3d0d0100000c88)))))) (.cut .c 0 (unpack 100
    0x0001160001c4b01f01b01c00001b4f001f4bdc100a01e31a031a4c0100000a880001b01b01f000d75a01e01a17000000a38230c61096a000000ab8) (.cut .t 198 (.cut .t 182 (unpack 100 0x0) (.cut .s 0 (.cut .b 0 (unpack 100 0x0001370100000ba8001370001f4b7a001175a150e0001175a01ebd01a38000000bb8) (.cut .t 192 (unpack 100 0x0) (unpack
    100 0x00001f4b7c01a0001f01d01c01c01d01c130b01c01d01b01f01b01c000001d4f7bacda390e01a0001f01b51a051a4c01a000001f4b7caade22000000c582e0d0100000c280501a500001d4b7f001f4b100a150e01a00011701a001170001b01b01b01b01b100f01b180a210e2d0a320d56000000c48620c))) (unpack 100 0x00116))) (unpack 100 0x0)))))) (.cut .b 0
    (unpack 100 0x04000d6594000d6598d03001375a3001375a8e3001375a01ebd010000091829000000938001b01f01e000d75a01a0000d701a000d7001b01f7aee18000000958240d010000093846090001170100000828f00000838000100000848b000008581509320db509cb000000968) (.cut .t 190 (.cut .s 0 (.cut .t 0 (unpack 100 0x0) (.cut .c 0 (unpack 100
    0x000001b01f01bae01b01b130c01b01c01b01b01f01c000d75a01e01a0001b01f01eaadc0100000a080531a531a4ea000009b8140c68000000a380001a0001c01b01baf001b01b01b01b01f100c01a240e01a000001b4f7eaadc0100000a2800001b01b7f01e01000009d8170000009e8230c6f000000a587b09) (.cut .s 0 (unpack 100
    0x001770100000bd80017700001f4b7c31a001c01b01f01b01c31a130e01a27000000bd8370d001770001f4b31a031a4e01a13000000bd800013701a00137001f01b7aee180a1d0d440c0100000b980301a300001b4d001d4bdf001d01f7b190a1e0e01a0051a051a4eaadd38000000b58440c0100000b18) (unpack 100
    0x00013701a001370001f4b0001d4b01f01bdc160a1f0e001175a0001175a8d01a0001170100000b88001170001f4b000d75a0000d75a8e18000000b88280d3b000000b98470c0100000b680001770100000b08001770001f01b01aaed00000b081b0d2e000000b183a0c0100000ae8dc000000bb8)))) (unpack 100 0x04000d6594000d6598d01000009681c000000b98)) (unpack 100
    0x0))))) (unpack 100 0x0))))) (.cut .t 181 (.cut .t 66 (unpack 100 0x1) (.cut .b 0 (unpack 100 0x011000004a8011000004e8b9) (.cut .s 0 (.cut .t 118 (unpack 100 0x0) (.cut .s 0 (.cut .b 0 (.cut .s 0 (unpack 100
    0x02001b01d01b01b01f31a031a4e01d000d75a01a260901000008b802000d701000007f8f9120000008081e0d57000000908) (unpack 100 0x000001d4b01b01f01e51a130000008a8051a4d0001b4f01e01a51a0001b01b01b01f01e51a130000008a81f0d33090100000888030001f4e01000007b8110000007c8301000007c8b92a0000007d8360da00000008b8)) (.cut .s 0 (.cut
    .t 147 (unpack 100 0x0) (.cut .c 0 (unpack 100 0x2000001b01b7fac0001c4b01c01b01b01f01c160e01000009d800013701a00137001b01f7aee180000009d8240c01000009b80001b01b01f01e010000096817000000978230c8a0000009e89609) (.cut .s 0 (unpack 100
    0x301a3000001d4b7f001d01f7b130c180a1d0e0100000b380051a00001b4c01b01c01b100f01b01c51a1e0e001775a2d000000b38390d0051a051a4e001775a11000000b38000177500000b18fd2e0c0100000b0800001f4b01a001a4e01a0001f01b01a01ed00000ab8170d2e000000ac83a0c0100000a98) (unpack 100 0x2)))) (.cut .t 174 (.cut .t 144 (unpack 100 0x0)
    (.cut .c 0 (unpack 100 0x0001b01c01f00001b4c7faa0001b01c01faade01a000001b4f7eaadc01000009580001b01f01ea00000918140c000001b4c7f01ade00001b01b7faa01e100c010000096800100000918bc3b0998000000988) (.cut .t 161 (unpack 100 0x0) (.cut .s 0 (.cut .b 0 (unpack 100
    0x030100000a5830001b01b7f01a0001b01f7aae19000000a58250d01a37000000a68) (unpack 100 0x000001d4f7bac000001c4b7d001c01c01dab01c01b01c01d01b250f01b01c300e0100000ad80501a50001f4b001f01b7c100a150e1d000000ad8290d01a0501a50001d4b01f01bda100e01a00001f4b01a00001b4f001f4bda100e1e0a230d42000000ad84e0c0100000a98)) (.cut
    .b 0 (unpack 100 0x00001b4f01a000001d4b01bafda100e01a00000d75a001b01f000d75aee180a1d0d42000000a58) (unpack 100 0x0501a500001c01d7fab001f01b7c160a1b0e01a000001f4b7c01a001f01b01c00001f4b7caa160e270a2c0d3100000a98000001d4f7b01a00001f4b7aae31a031a4d22000000ab82e0c0100000a889c000000ad8)))))) (unpack 100 0x0))))
    (.cut .b 0 (unpack 100 0x00013600001d01b01baf01e01a00001b01f7eaadd31a01000008382f0000008683b090013600100000788b9120d00001b01f01ead0100000858170000008682190001b01b01b01f01e01000007881a000000798219290d5309b1000000888) (.cut .t 169 (.cut .t 137 (unpack 100 0x0) (.cut .s 0 (.cut .c 0 (unpack 100
    0x003001375a3001375a8e01a00001f4e7aac01000009082b00000093800017701000008c8f000008d8190c21957000000958) (unpack 100
    0x00011731a01a001173000001b4f7caeda10000000a68200d0100000a4800117300001b4f7eaa01a00001b01b7f01eda100d24000000a68340c0100000a387b000000a7800001d4b001b01d01b01bdf01e01a00001b01f7eaadd001375a320000009f83e0c21901000009c8)) (.cut .c 0 (unpack 100
    0x000136000001b01b7cafde01c010000090800011701000008b8f000008c8190c3a0943000000918) (.cut .t 166 (unpack 100
    0x00136301a01a3001b01f01c00001b4f7caa0001b01f01caade25000000a58310d01a00001b4f01e0100000a3800001b01b01baf000d75a0000d75a8e1e000000a382a0d42000000a484e0c0100000a180000001b4d001d4b01b100f150e001375a0001375a8d01000009c8350000009e8410ce0090100000998) (unpack 100 0x0))))) (unpack 100 0x0))))) (.cut .t 162 (.cut
    .t 110 (unpack 100 0x1) (.cut .s 0 (.cut .s 0 (.cut .b 0 (unpack 100 0x000117000001f4b7e01b01b01b130d01b01b01f01e01a00001b01b7f01eda100d3b0000008280011701a001170001f4e7aed01a1b09010000080801019400000768ed840a) (.cut .t 134 (unpack 100 0x0) (.cut .c 0 (unpack 100
    0x00000d701000008d8000d700177001175ac000008d81a0c01000008b8370000008e80301a400000888ec0001c4b01b01c01f01e31a000d75a0000d75a8c01000008d8050100000888b00000898150c4a09a1000000908) (.cut .t 150 (unpack 100 0x0) (.cut .s 0 (.cut .b 0 (unpack 100 0x0531a531a4e01a001a4d01a160000009b8) (unpack 100
    0x000d701a000d70001c4b0001c4b001c01b01b01c01b100e01c01b01b01c01b01c01b01b330f01c01e440a4d0d01a000d7000001d4f7eab0001b01b01b01bdf01b01e01b190d01b01b01d01b01b01f01e0100000a0800001b4f01a00001b4f7aae16000000a08220d6f000000a187f0c01000009e8)) (.cut .b 0 (unpack 100
    0x0000001e4b01b01bdd01b01b160f01e0100000988000001b4f01aaed00000988170d43000000998) (unpack 100 0x0001a000001c4d7baf0001d4b0001d4b01d01b01b100f1b0c01a2f0e01a000001c4b01baf001b01f7c01e01a1c0000009f8280d00001d4b01b01f01e01a130000009f800001b01b01faeda100d330c01000009d8a7000000a08))))))) (.cut .b 0 (unpack 100
    0x00531a531a4d01000007c8140000007e8419000d701a000d70001f4e7aed01000007e822090110000072841901100000748b91b0d68000000808) (.cut .t 158 (.cut .t 0 (unpack 100 0x0) (.cut .c 0 (unpack 100
    0x00301a4c0100000868000117500000838fc220000008884190000001b4c7fae01a00001b4f001b01f7e100a150c0100000898000100000858baec430000008b84f09) (.cut .s 0 (.cut .t 149 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x000001b4f01eadd00000968) (unpack 100
    0x00001c4d7b000001b01b7e01bdd01b01b160c01d01b01b240f001d01b01b01fdc01e001375a01a00013700001b4f7caa001370001b01c01b01bdf001b01b01b01b01f100c240a2d0e420000009d84e0d000001e01d01dabdf001d01b01b01fde1f0a01d270c00531a531a4eaddc100a01a))) (unpack 100
    0x00000001c4d7baf0001d01b01bafdc1c0e010000098800100000988bd0001a4000009880001b01f01e0001f4e7a130000009881f0d310c010000096803001375a3001375a8d120000009381e0c0100000918a3000000998419)))) (unpack 100 0x0)))) (.cut .b 0 (unpack 100
    0x01011000007b8b9101100000708b9ed3000001f4d7b01fde11a011a4d190000007c8301a30001b01b01b01bdf01e130a180d01a230911000007a801100000718bd6309850000007d8) (.cut .t 152 (.cut .t 126 (unpack 100 0x0) (.cut .s 0 (.cut .c 0 (unpack 100
    0x0000001f4e7c010000085814000000868300001b4c7f0001b4c0001b01b7c01b01c01b01b01c190f240e320a01c01000008684409000100000808b000008180001f01e0100000818110000008281d09360ca2000000888) (.cut .t 142 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x00001d4b01b01f01e01a000001b01b7faeda100d31a2a0000009180000001d4b7fae01d01000009081a0000009182609) (.cut .s 0 (unpack 100 0x000001d4b7c0001c01d7b01cdf190e01a01a00001b4c00001e4b7c001c01c7b01b01c190f01e01a2a000000978360d00001d4b01b01f01e01a1300000097800001f4e7aad2b0c0100000958) (unpack 100
    0x00001c4b01cad001c01d7b01b01c01f01e000001d4b01bacdf0001c01c01dab01c01f130e270a01d01c0000001b4c7fae000d75a140d000001d4b7fae000d75a0000d75a8d1e0c3b0a0100000948))))) (.cut .c 0 (unpack 100
    0x0421940000085800001b4c0001c4b01c01b01b01c130f01e010000085800001b4f001b01b01fae31a16000000858220c010000083800100000808bc680000008687409) (unpack 100
    0x0421901000008b8e000009580000001d4b01bacdf0001c01d7b01c01f100e000d75a0000d75a8d0000d75a01dbc0031a4d031a031a4dac130a01a00001d4b01f01e31a01d130000009081f0c01000008e8890000009689509)))) (unpack 100 0x0))))) (unpack 100 0x0))))) (unpack 100 0x0)))) (.cut .c 0 (unpack 100 0x011000002d801100000308b9) (.cut .s 0
    (.cut .t 145 (.cut .t 61 (unpack 100 0x1) (.cut .b 0 (unpack 100 0x0110000043801100000468b9) (.cut .s 0 (.cut .t 101 (unpack 100 0x1) (.cut .s 0 (.cut .b 0 (unpack 100 0x0110000076801100000788b9) (.cut .s 0 (.cut .t 122 (unpack 100 0x1) (.cut .c 0 (unpack 100
    0x01100000808000d65900001b01b01f01edc0100000808011000007e8bc270000008183309) (.cut .s 0 (unpack 100 0x00001d4b7c001b01c7f00001b01b7cad001c01d7b01b01c01f1f0e01a001a4d31a0000001d4b7fae31a031a4d16000000908220c01000008e80001a001b01b01f01e0001f4e7a160d1e0000008b82a0c0100000898) (unpack 100
    0x00000d701000008d8fd000d701000008d8000d700177001175ac000008d81a0d2d0c01000008b80531a531a4da00000898140c01000008786f0000008e8000d659)))) (unpack 100
    0x0000d7200116590100000848120000008d8000d7001775a000d7001775acd000d7001775a01dfc00011701a8d0011701a0011701a8d120c210a01a0301a3001b01f01eaadd130000008881f0c01000008688009011000007e8011000007e8b9180d1100000788cc0000008e8))) (.cut .b 0 (unpack 100 0x0110000071801100000738b9) (.cut .s 0 (.cut .t 139 (.cut .t 0
    (unpack 100 0x1) (.cut .c 0 (unpack 100 0x011000007c8011000007d8b9) (.cut .s 0 (unpack 100 0x00001d4b7c001b01c7f00001c4d7b01b01c01f130e0000001d4b7cafde100a51a00001b01b7c01b01b01c01f01e51a1c0000008a8280d051a051a4dac0100000888000001d4b01baf0001d4b01b01fde11a011a4d25000000868310c1100000848) (unpack 100
    0x05311a311a4d311a01d7c11000008681d00000088801100000838bc531a531a4d531a531a4dac0100000878011a4c260911000008186a000000898)))) (unpack 100 0x0)) (unpack 100 0x01100000888))))) (unpack 100 0x01100000858)))) (unpack 100 0x0)) (unpack 100 0x01100000798)))))) (unpack 100 0x0110000068801100000168bc))) (unpack 100
    0x0)), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_17_60 : Covered 5 17 ⟨⟨12,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨47,0⟩,⟨6,0⟩⟩ :=
  bisect .s 94 branch_17_58 node_17_59

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_17_61 : Covered 5 17 ⟨⟨12,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨23,46⟩,⟨6,0⟩⟩ := by
  refine ⟨(.cut .s 0 (.cut .t 0 (unpack 100 0x1) (.cut .s 0 (.cut .b 0 (.cut .t 121 (.cut .t 35 (unpack 100 0x0) (.cut .s 0 (unpack 100 0x200001d01b7e01bdf01d01000007880001d01b01b01f01a01d130000007381f0e01000007180001e4000006e8ed01a5d0901000005b8020000d70001b01b7faa110e01000002b82009250000002d8310d) (unpack 100
    0x0001f01d01a01a01e010000048800031a4e700000468110d0100000448390000004b805010000054800100000518be01a0000d701000004e80001175a8e190000004f8250d01000004c84e0000005585a090001f01a0001f4a7e1000000025800100000268b9290d))) (unpack 100 0x0)) (unpack 100 0x0)) (.cut .b 0 (.cut .t 70 (.cut .t 30 (unpack 100 0x0) (.cut
    .s 0 (unpack 100 0x000001d01f7aae01000003e8000001f4a7eaadd01000003b830000000408001e01000004580501000004280000d75a8e150a1a0d01000004083609000100000208b00000218030100000228b0000023815092e0d) (unpack 100
    0x03010000038803100000368bd0100000358220000003980000001e4b7daf01a00001d4f7aae01000003c80001f000d75a01eea110d0100000398450000003e851090531a40000020800100000208b91b0d))) (unpack 100 0x0)) (.cut .t 0 (unpack 100 0x1) (.cut .s 0 (.cut .t 0 (unpack 100 0x0) (.cut .c 0 (.cut .s 0 (unpack 100 0x0) (.cut .t 0
    (unpack 100 0x0) (.cut .b 0 (.cut .t 2646 (.cut .t 1392 (unpack 100 0x0) (unpack 100
    0x0010000a55803002f75a80000a558120b010000a53800013750000a4f8fb010000a4e80002b7010000a40801b010000a3e801b010000a3982900000a418350e001a0001f40000a2c8ee140b01a0001e40000a168eb010000a01800043751a0043751a8b001175a01b01a01b01000057d801b2f0000058383b0e)) (unpack 100 0x0)) (unpack 100 0x0)))) (unpack 100 0x0)))
    (.cut .t 0 (unpack 100 0x0) (.cut .c 0 (.cut .s 0 (unpack 100 0x0000029731a8b0100003cb80501a501a4b01ada100e050100003c98ba0001f400003c88ee1e0b01a030100003c4801ee00003c58180b0100003c18050100002e5800100002e18bb18000002e68240e0100002e08a6000003cd8b20c01a) (unpack 100
    0x00501a01b0100001b880000d731a000d731a8b120000018781e0e01000018583d000001ba8490c01a)) (unpack 100 0x0)))))))) (.cut .t 0 (unpack 100 0x1) (.cut .s 0 (.cut .b 0 (.cut .t 52 (.cut .t 25 (unpack 100 0x1) (unpack 100
    0x03001a400000298001a4d301000002983001f01e01aa00000298140d23090100000278450000002a802000d701000002c80031a4a7d18090100000298270000002d83309011000001a8011000001b8b9180d0001f01e01a0001f01e7aad01000002d8200000002f8419219011000001c8419219110d4709)) (unpack 100 0x0)) (.cut .t 0 (unpack 100 0x1) (.cut .s 0 (.cut
    .t 0 (unpack 100 0x0) (.cut .c 0 (.cut .s 0 (unpack 100 0x2) (.cut .s 0 (unpack 100 0x4) (.cut .t 0 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x00001b4e01b01b01f001175a0100000a680001b01f700000a18110e0100000a0840000000a88) (.cut .t 0 (unpack 100 0x0) (.cut .t 0 (unpack 100 0x0) (.cut .b 0 (.cut .t 5283 (.cut
    .t 2309 (unpack 100 0x0) (.cut .d 0 (unpack 100 0x00035701a0035701a8b01b01000093680001f400009328eb010000931801b010000926801b49000009388) (.cut .t 4985 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x00001000137a8bee00013a88) (unpack 100
    0x0001f4b001f01b7e51a051a4b01a00001f4e700014a08110b01000149f800001f4e700014998110b0100014988000117500014868fb010001485803001775a3001775a8b51a01b01000146d801b01000146680001d7500014548fb400000147084c0e01000145380001000144c801ee000144d8180b01000141b8))))) (unpack 100 0x0)) (unpack 100 0x0)))))))) (unpack 100
    0x0))) (.cut .t 0 (unpack 100 0x0) (.cut .c 0 (.cut .s 0 (.cut .t 0 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x02001b01f01000009080001775000008d8fe01000008c82c0931000000918) (.cut .t 0 (unpack 100 0x0) (.cut .s 0 (.cut .t 0 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x0001000038d8001000038d8bb0301a4000038d80001f4a7b170e01a0000297001375acefa120b01a000117500003868fb010000385800001f4b0100002f58001a4b01a01b1d000002f68290e0100002f08a10000038e8) (unpack 100
    0x0000013701a00137001f4abb01000177c801b0100017798000477500017718fb010001770801b010001758801b01000170e80001f4000163c8eb01000163b87b0000177e8870e01a8f0c01a01a))) (unpack 100 0x2))))) (.cut .t 1085 (.cut .b 0 (unpack 100
    0x00001000007480001b01b01f0100000718140a190e280000007580001b4f01000007980501a4a7e0100000768240901000006f8660000007a8) (.cut .t 316 (unpack 100 0x0) (.cut .s 0 (.cut .b 0 (unpack 100 0x0001b0100001a580301000018580001f75a8b15000001868210e01000018383d000001a68) (.cut .t 703 (unpack 100 0x0) (.cut .b 0 (unpack
    100 0x03001375a3001375a8b3001375a01bbe01a005001f4a7eaadb01a00011731a0011731a8e120000033481e0b0100003328600000033a80001b01b01f01a0001f4a7b31a031a4b01a000137500002c08fb33000002c583f0e) (.cut .d 0 (unpack 100
    0x0000d7002f75a000d7002f75acb01a00001f01a7baadc00001c4f01c01ada01c130b01000037680001f01c31a01a01c01000037081a000003738260b0001f01b01b010000370801b01000036e8210a01b290c01000036980000137001f01000034c8e000034d81c0b01b240000034e8300c0100003488ec0000037a8) (.cut .t 1009 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x03002b75a3002b75a8b0100003fb8000100003fa80001f51a700003fa8110b20000003fb82c0e05100003f9801eeb0100003f880001e400003f38eb76000003fd8) (.cut .t 1058 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x00001f4b01b01000042e800001f4b001375a0001375a8b180000042e8240e01a0001f01000042b80001f4a7e170a1c0b0100004298690a00017701000042480001d75a8e19000004258250b) (.cut .a 0 (unpack 100 0x0001a00001f4c7aae01a0001a0001f4a7eda100c01000042d831000004318) (unpack 100
    0x000d731a000d731a8c001175a0001175a8b01a000117001f75a00117001f75acc01a001a4b230000043b82f0e01000043880001f701a01b01a00001a4b7aae1a0000043a8260c010000436800001e4c01f01c01000043880001c4a7e01a00000d731a8ebaec330000043983f0b0100004348)))))))))) (.cut .b 0 (unpack 100
    0x0001770100001688030100001508baee1f000001698) (.cut .t 758 (.cut .t 551 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x00001f01b7e001175a0001175a8b01000026c8051000026a8bb010000269800001b4f001f4b001f75a0001f75a8b001375a0001375a8b2f0000022a83b0e7b0000026e8) (.cut .t 632 (unpack 100 0x0) (.cut .d 0 (unpack 100
    0x00001b01c7f01b01000029380031a031a4ba00002938140c0001c01f31aa0000293801c170b010000291800017701a00177001f4abc01000028e81f0000029082b0b0001f01b51a051a4b01000028d81a0a031000028b8bb2c0c01000028a80301000027b8001a4b010000279801b1e0000027c82a0ceb000002948) (.cut .t 720 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x030100002d583051a051a4ea00002d58140b01a0001e400002d18eb36000002d68) (.cut .t 744 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x0301a01b01e001d75a0001d75a8b0100002ed825000002f080001f01a001a4ed00002ea8170b) (unpack 100
    0x0001c01f7b001175a0001175a8e01a00011701a0011701a8b00117001f4a01bee22000002f582e0c01a00011701a01e01a00001375a0001375a8e120a170c29000002f58350b0100002f1800301a4e301a01e7c0100002ee81a000002f08260b))))))))) (unpack 100 0x0)))))) (unpack 100 0x0))) (unpack 100 0x0)))))) (.cut .b 0 (unpack 100
    0x011011a011a4d41911000002581709101100000198b9ed2c0911000001683b000000288) (.cut .t 0 (unpack 100 0x1) (.cut .s 0 (.cut .t 0 (unpack 100 0x0) (.cut .c 0 (.cut .s 0 (.cut .t 480 (.cut .b 0 (unpack 100 0x000013701a01e01000005e815000000608419240000006b8) (.cut .t 201 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x4) (.cut .b 0 (unpack 100 0x0001370100000d88000100000d08baee1f000000d98) (.cut .t 318 (.cut .t 276 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x00001e4b0001e4b01b01b01e01b130f01a0001e01f7aab010000121800001f4b700001158110e4c000001238) (.cut .t 294 (unpack 100 0x0) (.cut .d 0 (unpack 100
    0x000001f4c01f31adb001b01b01f01b31a01b130c01000012b80501a501a4ba00001288140c490000012d8) (unpack 100 0x0001e4c0001b4c01b01e01c100f001c01e01c01fdb01000013d80001d701a8000013d8120b0001d701a8000013d801b150c01000013b8000001b4e7f001f4b31a031a4b19000001388250c0100001368))))) (unpack 100 0x0)))))) (unpack 100 0x0))
    (.cut .t 287 (.cut .b 0 (unpack 100 0x00001170100000558001a4e01000005381f000000568001e01000005b8e93b0000005d8) (.cut .t 160 (unpack 100 0x0) (.cut .s 0 (.cut .b 0 (unpack 100 0x030001f4b7a0100000c9805100000c48be0100000c382b000000cb8) (unpack 100
    0x000d7001d75a000d7001d75acc01000011d800001b4e01b01f31a031a4b160000011a8220c01000011880000d7010000110800001b01b01b01bdf01b130000010e81f0c320000011183e0e01a0000001b4f01ba00000fe8140e19000001088250c0100000fd8)) (unpack 100
    0x0001d70100000df8031a4c0100000dd80001370100000d8801c12000000d981e0e0100000d680000d70100000d2800001b01b01b01bdf01b000d75a1a000000cd8260e39000000d38450c0100000cb89e000000e08030100000a8800100000a58be18000000a98240c)))) (unpack 100 0x0))) (unpack 100 0x0))) (.cut .t 0 (unpack 100 0x0) (.cut .c 0 (.cut .s 0
    (.cut .t 198 (.cut .b 0 (unpack 100 0x00000d701a000d701a8e120a21901000004d824000000518) (unpack 100 0x00013701a001175a0001175a8c0100000b880031a031a4ca00000b68140e01a0001770100000b080001b01b01b01f01b10000000ae81c0e2f000000b183b0c0100000ad887000000bb8030100000928001a4e110000009381d0c21901000008d8)) (unpack
    100 0x0)) (.cut .t 169 (.cut .b 0 (unpack 100 0x00001f01a01e010000046814000000488000d659301a301a4e01000004a814093f0000004c8) (.cut .t 118 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x301a30001b4f7aac0100000a78030100000a5800001b4f7aac170a1c0e01a000100000a0801ee00000a18180c01000009e803010000087800001b01b7faade010000085824000000888300c) (unpack 100
    0x000001e4c7b001e01b01b01bdc0001c4b01b01c01e01b01c01b01b01c1f0f01000009580000d701a800000958120c01a03001375a01a001a4c110a160e01000009080301000008e80001775a8e150000008f8210c01000008c8b20000009680001f01000007a8001a4e140000007b8200c000d659)))) (unpack 100 0x0))) (.cut .s 0 (unpack 100 0x0) (.cut .t 0 (unpack
    100 0x0) (.cut .b 0 (.cut .s 0 (.cut .t 0 (unpack 100 0x0) (.cut .t 0 (unpack 100 0x0) (.cut .t 0 (unpack 100 0x0) (.cut .c 0 (.cut .t 6327 (.cut .t 3302 (unpack 100 0x0) (.cut .d 0 (unpack 100 0x00001f010000d4f8eb01b010000d4d80010000d458bb010000d4480310000d2d8bb010000d2c801b4f00000d508) (.cut .t 5942
    (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0001e400017538) (.cut .t 6173 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x00035701000183b801e120000183c8) (unpack 100
    0x003d731a003d731a8b0100018b58000837500018b28fb0100018b180001e01f700018a98110b0100018a8800001f0100018958eb0001f7500018928fb01000189180001f400018898eb010001888846000018968520e0501000188d8b000188e80002f75000186e8fe260b01000186d8))))))) (unpack 100 0x0)) (unpack 100 0x0))))) (.cut .t 0 (unpack 100 0x0) (.cut
    .s 0 (unpack 100 0x000d6) (.cut .t 7499 (.cut .t 927 (unpack 100 0x0) (.cut .c 0 (unpack 100 0x03001775a3001775a8e002975a300177002975a01ef00004258190b01a00001f4e700004218110b01000042080031a031a4ea000041b8140b01000041980051a051a4b001f75a0001f75a8b0100003a580003b7500003a08fb36000003a88420ec0000004268) (.cut
    .t 3160 (unpack 100 0x0) (.cut .d 0 (.cut .t 3855 (.cut .c 0 (unpack 100 0x000137010000cb8800137010000cb88fb01b010000cb6801b010000cae801b010000c98801b4a00000cb98) (.cut .t 3681 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0001d010000e86801d1100000e888) (.cut .t 3768 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x03010000ee0801d010000ede81800000ee1801d) (unpack 100 0x00137006175a00137006175acb010000f0d80001a001a4b51a051a4b1300000f0d81f0d010000f0a8000001f4a7da0000f098140b010000f0780001f010000eff801d1100000f0081d0b010000efd800001f4b004f75a0004f75a8b010000ee4801b010000ee0801b010000ed683c00000ee68480d)))))) (unpack
    100 0x0)) (.cut .t 5234 (unpack 100 0x0) (.cut .c 0 (.cut .t 5528 (.cut .a 0 (unpack 100 0x000001d7500014738fe12000014868) (unpack 100
    0x00001e4f7b001375a0001375a8b01a00100015958bb01000159480001f4000158e8eb01000158d80050100015808bb01b01000157e80001f400015788eb010001577835000015818410e0010001578803100015628be180b010001561800000357500015258fe120000153981e0b0100015248)) (unpack 100 0x0)) (.cut .t 6836 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x0006d7010001b5c801d010001b5580003b7010001b38801d1200001b3981e0e010001b318000001f40001ab58ee1100001ad681d0d6900001b5d8) (.cut .t 7142 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x00001e4f01d010001c9e801d010001c968000977010001c77800017750001c708fd2000001c7882c0e010001c6f85b00001c9f800001e4f010001c0b801e1400001c0c8200d) (.cut .c 0 (unpack 100
    0x0000d7010001cb08001a4b010001cae800011750001cab8fb010001caa801b010001c9e80501a501a4b01b010001c8880310001c848bb010001c83800097750001c788fb010001c7784900001c8a8550e00001e4f010001c7881100001c79800047750001c538fe2e0b010001c528dc00001cb18) (.cut .t 7392 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x05010001d1080002f750001d088fd010001d078000297010001ce8801d1200001ce981e0e4800001d118) (.cut .t 7430 (unpack 100 0x0) (.cut .d 0 (unpack 100
    0x05005375a5005375a8d5005375a01dbb01a01b010001d20800013701a00137001f4abd010001d1b81f00001d1d82b0b03001175a3001175a8b010001d1781c00001d19801b2b0d010001d1380001f001775a0001775a8d010001d0e801d2200001d1082e0bc900001d238) (.cut .t 7470 (unpack 100 0x0) (unpack 100
    0x0003d75a0001e4b001e01b7f003d75a170d001e01f003d75a0003d75a8d180b001f75a0001f75a8b010001d488000001e4f7d010001d4481400001d458200b0301a301a4b01a001a4b010001d3f81d00001d4280000d750001d3c8fb3a0d010001d3b80031a001e01f31aad010001d36801d1d00001d388290b))))))))))))))))) (unpack 100 0x0))))) (unpack 100
    0x0)))))))))))), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_17_62 : Covered 5 17 ⟨⟨12,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨23,0⟩,⟨6,0⟩⟩ :=
  bisect .s 46 node_17_61 branch_17_60

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_17_63 : Covered 5 17 ⟨⟨12,0⟩,⟨2,2⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨23,0⟩,⟨6,0⟩⟩ := by
  refine ⟨(unpack 100 0x00110000006801100000068b91809), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_17_64 : Covered 5 17 ⟨⟨12,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨23,0⟩,⟨6,0⟩⟩ :=
  bisect .b 2 node_17_63 branch_17_62

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_17_65 : Covered 5 17 ⟨⟨12,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨11,22⟩,⟨6,0⟩⟩ := by
  refine ⟨(.cut .b 0 (unpack 100 0x0110000006801100000078b90110000008801100000088b91809) (.cut .s 0 (unpack 100 0x0) (.cut .s 0 (.cut .t 0 (unpack 100 0x1) (.cut .s 0 (.cut .b 0 (.cut .t 0 (unpack 100 0x0) (.cut .t 0 (unpack 100 0x0) (.cut .c 0 (.cut .t 5708 (.cut .t 780 (unpack 100 0x0) (.cut .d 0 (unpack 100
    0x0000d731a000d731a8b01b01000031080001d75000030d8fb30000003128) (.cut .t 4921 (unpack 100 0x0) (.cut .d 0 (unpack 100 0x00025701000142780001775a8b0100014258001000141f8bb01000141e801b01000140d801b0100013d6801b57000014288) (.cut .t 5407 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x00000117500015208fe12000015288)
    (unpack 100 0x001b01e01f01b01000164b800001e4f7aab01a00100016488bb010001647800017701000164080008375000163e8fb01000163d82a0a2f0e0010001640801eeb01000163680005100016208bee00016298180b01000161f80001170100015e6803100015de8be1c000015e78280b0100015dd8))))))) (unpack 100 0x0)) (unpack 100 0x0)))) (unpack 100 0x0))
    (unpack 100 0x000501000007d801e0100000718180000007e8240d01a000017731a0017731a8b0100001b18000100001b08b00001b18150b0001a001a4baa01b100e0100001ae800001f4b31a031a4b100000012d81c0e01000012b87d000001b38890d01a910901ac40c))) (.cut .t 0 (unpack 100 0x1) (.cut .b 0 (.cut .s 0 (unpack 100
    0x000001b010000ade801b010000ad8801b010000ac8801b010000a9983500000ae08410e460d01a01a01a01a0190000d701000004e80001b01f01aa000004b8140e0100000498310000004f80001000005880001b01f700000548110e01000005382a0000005983609770d01a01a) (.cut .t 648 (.cut .t 48 (unpack 100 0x0) (.cut .s 0 (unpack 100 0x2) (.cut .c 0
    (unpack 100 0x0001f010000034800001b4f7aae01a1d0000003580001f01000003b801e01000003981b0000003c82709) (.cut .s 0 (.cut .t 358 (.cut .t 236 (unpack 100 0x0) (.cut .c 0 (unpack 100 0x000001b01b7f001175a110e001f001175a0001175a8e150b01000011383900000115803100000ed8be) (unpack 100
    0x00117000d75a00117000d75ace00117000d75a01efb03001f75a8e3001f75a3001f75a8e120b210a010000162800001e4b01f01b00001e4f7baa01e000d75a0000d75a8b2d000001608390d01000015d80001d01f01b31a031a4b010000124800001b4f01ba00001218140d01000012083f0000012684b0e))) (unpack 100 0x0)) (unpack 100
    0x000001d4b7e0001d4b01eaf001d01e01fab001175a01a00001b01b01b01bde01f01b160a1b0d0100000c08000001d4f7b01a01d0100000ae81a000000b08260e000100000a78b00000a8801e180d0100000998a5000000c38))))) (unpack 100 0x0))) (unpack 100 0x0)))))), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_17_66 : Covered 5 17 ⟨⟨12,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨11,0⟩,⟨6,0⟩⟩ :=
  bisect .s 22 node_17_65 branch_17_64

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_17_67 : Covered 5 17 ⟨⟨12,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨5,10⟩,⟨6,0⟩⟩ := by
  refine ⟨(.cut .s 0 (.cut .s 0 (.cut .b 0 (.cut .t 0 (unpack 100 0x0) (.cut .t 0 (unpack 100 0x0) (.cut .t 0 (unpack 100 0x0) (.cut .c 0 (unpack 100 0x000001b01b7eaf001e01f7b01b01000015e800001a4b7000015b8110e010000159800001f4b01ba00001248140e0100001238640000015f8000100000478b00000488150e) (.cut .d 0 (.cut .t 22946 (.cut
    .t 1160 (unpack 100 0x0) (.cut .c 0 (unpack 100 0x030100004958001a4b01a000297500004918fb010000490801b32000004968) (.cut .t 9946 (unpack 100 0x0) (.cut .c 0 (unpack 100 0x0301a301a4b010002adc80001f750002ad98fb010002ad8801b010002ad080310002ab58bb010002ab4801b010002a61801b010002970803100026db8bb7a00002ade8)
    (.cut .t 17926 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0001170100049b780000d7500049b58fd0100049b48031000497e8bd01000497d801d44000049b88) (.cut .t 20197 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0001000539d8000117500053998fd0100053988000a77500053538fd0100053528410000539e801d) (.cut .c 0 (unpack 100
    0x0001b01f51a01b31a01b010005438805100054358bb010005434801b010005428801b010005405801b0100053998031000525f8bb01000525e8720000543b8) (.cut .t 22326 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0000100057848bd010005783801d1b000057888) (.cut .t 22679 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x0001f01d001375a0100058eb803100058e88bd0100058e78000117500058988fd40000058ed8) (.cut .t 22799 (unpack 100 0x0) (.cut .c 0 (unpack 100 0x0003b701000594b801b01000594980001f400059468eb010005945801b0100059388430000594c80000d7500059108fb) (unpack 100
    0x3000d75a3000d75a8b008b75a0008b75a8b01000599f8000e3701a00e3701a8b01a031000599b8bb01a250000599e8310d0001f01d01000599b8110a01d190b0100059968000002b7500059898fd120000598e81e0b0100059888000137010005965801d01000596081c000059668280b)))))))))))))))) (unpack 100 0x0)) (unpack 100 0x0)))))) (unpack 100 0x0))
    (unpack 100 0x00000001f4b7ead01f01e51a051a4d01000002580001d4000001e8ee01000001d80001e400000188ed01000001585a000000278660c)) (unpack 100
    0x0010001d01f7e11a01d11000000881a091f0000000a800001e01000000d800001f4e7000000b8110d01000000a82d0000000e80001d4f01a01e01000000e800301a4e7aad01000000b82d096a0000001087609a50c)), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_17_68 : Covered 5 17 ⟨⟨12,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨5,0⟩,⟨6,0⟩⟩ :=
  bisect .s 10 node_17_67 branch_17_66

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem accepted_5_17 : Covered 5 17 (initial 4 ⟨12,0⟩) :=
  branch_17_68

end FivePrimeRatios

open FivePrimeRatios

theorem OMA.solution : OMA.R_OeisA63880_unique_primitive_108_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
  intro s t a b c d f hs ht hrs hst ha hb hc hd hf
  change value 3 a * value 5 b * value 17 c * value s d * value t f ≠ 2
  exact apply_tree (q := 5) (r := 17) (u := 4) (X := ⟨12,0⟩)
    (by decide) (by decide) hs ht hrs hst ⟨ha, Or.inl rfl⟩ hb hc hd hf (by decide)
    (by decide) accepted_5_17

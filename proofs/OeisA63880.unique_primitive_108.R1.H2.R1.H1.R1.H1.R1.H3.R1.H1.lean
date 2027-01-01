import OMAReductions.R_OeisA63880_unique_primitive_108_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private theorem node_7_0 : Covered 5 7 ⟨⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨3,0⟩⟩ := by
  refine ⟨(.cut .s 0 (.cut .s 0 (.cut .a 0 (.cut .b 0 (.cut .t 48 (unpack 100
    0x0001a4d0001d4f01a0001f4a7d130e01000002e80000d701a000d7001f4abe150a1a0d01a0001000002880001f4a7d14000000298200e010000026800001e4f01000001d8001000001b8be1e0000001e82a0d01000001a800001f4d010000010801d14000000118200e01000000e80001e400000088ed0100000068) (unpack 100 0x0)) (unpack 100 0x0)) (unpack 100 0x0))
    (.cut .a 0 (.cut .s 0 (.cut .b 0 (unpack 100 0x00001f4d001f01d7e01000000b800001e4f01aaadd0001d01f70000009801d140e01000000880001f01a001a4ed00000068170d01a690000000c8) (unpack 100
    0x000501a01c010000058803100000508bc01000004f801c0100000368350000005a8410e01a0001e01f31a01a0001f400000288ee0100000278000100000148b00000158150e400000002b84c0c01a9c0d01a)) (.cut .b 0 (unpack 100 0x00001f4d001f01d7e010000005801100000038bd270a) (.cut .t 0 (unpack 100 0x0) (.cut .c 0 (unpack 100
    0x000001c4e7f001e01f7c01a01c01000000e80301a01c7aae01000000b80000100000088beea110c4e000000108) (.cut .t 0 (unpack 100 0x0) (.cut .b 0 (.cut .t 109 (.cut .t 27 (unpack 100 0x0) (.cut .d 0 (unpack 100 0x0031a031a4d01a00100000288bd0100000278240000002b801d) (unpack 100
    0x0001f51a7d001f51a051a4dde01000006b800100000698bd01000006880000d7010000063800100000618bd1c000000648280e01000006080351a010000059805100000558be1b0000005b8270d010000054800001e4f01000002d80001f4a7e01000002b8240000002e8300d))) (unpack 100 0x0)) (unpack 100
    0x00000100004758bc01a01a01a00100000968bc240d01a2c0e01a))))))) (unpack 100 0x0))) (.cut .s 0 (.cut .a 0 (.cut .s 0 (.cut .s 0 (.cut .b 0 (unpack 100 0x01100000058) (.cut .t 0 (unpack 100 0x0) (.cut .c 0 (unpack 100 0x000001e4c7f01a0001f4a7c01a00001f4c7aae01a0001f01a0001f4a7e100a150c410000000b8) (.cut .t 0
    (unpack 100 0x0) (.cut .b 0 (unpack 100 0x00001f4e01000001c8001a4d01000001a80001d400000168ee010000015800010000014800100000108be18000000158240d630000001d8) (.cut .t 0 (unpack 100 0x0) (.cut .t 0 (unpack 100
    0x00001d01000003d80001f400000388ed0100000378280c2d0e00001e0100000368e00000388180c0001000002d801c01000002b8180000002e8000100000218b00000228150c3d0e5e0d) (.cut .c 0 (unpack 100
    0x00013701000005f800001f4e7aac01000005d80301000005a801ce000005b8180e01000005880501a010000053801e110000005581d0c01000005087600000060801c01e) (.cut .d 0 (unpack 100
    0x0301000007080301000006d8b000006e8150d0301000006d8b000006e80000d75000006b8fd260c01000006a800001f4d01000006080001f4a7d01000005e824000000618300c0001000005d801c01000005b8180000005e80001f400000538ec340d0100000528ce00000071801c) (.cut .b 0 (unpack 100
    0x0000100000c58be00100000c5801eed0100000c380031a01e700000bd8110d0100000bb80001770100000b0801d12000000b181e0e0100000a9800013701a0013701a8e010000090801e1f0000009282b0d0100000868ac000000c68) (.cut .t 0 (unpack 100 0x0) (.cut .t 0 (unpack 100 0x0) (.cut .c 0 (.cut .t 0 (unpack 100 0x0) (unpack 100
    0x000067701000147d801c01000147b8000137500014718fc0100014708031000143f8bc01000143e80001f400013538ec01000135280001d750000fbd8fc010000fbc801c0100008288900000147e89c0e01a05003575a01e0100003b1801e0100003988050100002648b00002658150e3b000003b38470c)) (unpack 100
    0x000030100026c48b00026c58150d01a1d0e01a250c01a)))))))))))))) (.cut .b 0 (unpack 100 0x01100000048) (.cut .t 29 (.cut .t 0 (unpack 100 0x1) (.cut .c 0 (unpack 100 0x0001f01a0001f4a7c0001f4a01cae11a011a4c25000000088) (.cut .t 0 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x00001e4f01d01000000d8030001f4d7aa000000d8140e01a00001a4e7aad3b0a) (.cut .t 15 (unpack 100 0x0) (.cut .c 0 (unpack 100 0x0031a031a4c010000013800100000118bc0001a40000011800100000108bc1b0e40000000158) (unpack 100
    0x00001d4c7f0001d4c001d01c01d01cdf160e01a01a0001a4a7c000001c4e7f01ada0001e01f7000001a8110c250d01000001980301a01d0100000168110000001881d0c0301a01c01d01a01a1000000018803100000148bc290e0100000138))))))) (unpack 100 0x0)))) (.cut .b 0 (unpack 100 0x0110000003801100000038b9) (.cut .s 0 (.cut .t 14 (.cut .t 3
    (unpack 100 0x1) (.cut .c 0 (unpack 100 0x011a011a49) (.cut .s 0 (unpack 100 0x0001f4c001f01c7d31a031a4e01a0301a01e7000000d8110c01a000001c01c7f01ade001a01e7c190a1e0d0100000098000001f4e7da00000088140c1100000078) (unpack 100
    0x00001c4f001c01f7d01e01a01a00001d4f01a00001d4f7aae160000000b8220c010000009800001c01c7f01e01a00001f4e7aac1c0a210d11a011a4c11a7a0000000c8)))) (unpack 100 0x0)) (unpack 100 0x01100000098)))) (unpack 100
    0x0000001e0100000308e000003680001a01e0100000798031000005b8be01000005a8280000007b83409500d11a0195b0c600b019)) (.cut .a 0 (unpack 100 0x01100000058011a4901c011a01100000088b9001100000038b9ec2109) (.cut .s 0 (unpack 100
    0x00001100000108000110000011830100000138b9110000010822000000148031a031a4e01000001381409460000001585209610d11a0000301a4e70000018821901000001681e0000001d8000001a4e700000208000100000288be0100000278180901000001d8370000002b84309710d11a7909e60ceb0b) (.cut .a 0 (.cut .b 0 (.cut .s 0 (.cut .t 0 (unpack 100 0x1)
    (.cut .c 0 (unpack 100 0x011000000c8011a49) (.cut .s 0 (.cut .t 0 (unpack 100 0x1) (.cut .s 0 (unpack 100 0x000194d01a01901a) (unpack 100
    0x00001e0100001188e00001318000013731a8e0100001e9801e0100001a8822000001eb82e094a0d01a00001e0100002d0801e01000024681b000002d180001e010019fbd801e010019e45800065750012fbc8fe010012fbb80001d750000aa98fe010000aa885100019fc085d09880d01a900901a))) (.cut .t 0 (unpack 100 0x1) (.cut .s 0 (unpack 100
    0x000001e0100000668e000006880001000006a8be01000006981809340000006d8020001000007b8be01000007a818091d0a2209660d01a00301000008e8001000008a8be0100000898220000008f8419219340d01a3c0911a) (.cut .t 0 (unpack 100 0x1) (.cut .s 0 (.cut .t 0 (unpack 100 0x0) (.cut .c 0 (unpack 100
    0x000001f4e01000004d8110000004e805001f4a7e010000053814093500000055800001f31a01e010000056814000000588419230000006082f09) (.cut .s 0 (unpack 100 0x0000003575a8e010000603801e0100004c68220000060682e0d01a41901a) (.cut .t 0 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x00000257000d75ace0100003f680000d7500003668fe010000365834000003f88400d01a) (.cut .t 6488 (.cut .t 477 (unpack 100 0x0) (.cut .c 0 (unpack 100 0x00001e4f010000202805100001de8be1e000002038) (.cut .t 1777 (unpack 100 0x0) (.cut .c 0 (unpack 100 0x00059701000098b801e010000986801e1f0000098c8) (.cut .t 2909
    (unpack 100 0x0) (.cut .d 0 (unpack 100 0x00001f4d010000cb5801d010000cae801d010000c8080310000b5e8bd3800000cb68) (unpack 100
    0x001d7010001957800053701a8abd01000195380003d70100019388f00019398190d0001a001a4d01000192e801d01000192b821000019308000297500019118fd3e0e010001910800010001884801ee00018858180d01000185e80001000147f801ee00014808180d0100014658))))))) (unpack 100 0x0))))))) (.cut .t 1330 (.cut .c 0 (unpack 100
    0x000001e000d75ab00000428000d65900100000458b90100000408330000004680001f01e01aaa21901000004781a095d0000004b8) (.cut .t 225 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (unpack 100 0x2) (.cut .c 0 (unpack 100 0x00010000160801e010000150818000001618) (unpack 100
    0x00001f4d001d01f01dae0100003c08000257500003bd8fd0100003bc805100003a18bd0100003a0800013701000034d80001d75000034a8fd010000349801d2d0000034e8390e01000033580001e010000303803100002b88be1b000003048270d0100002b78cb000003c18))) (.cut .s 0 (unpack 100
    0x0000d700001f4d7eaa01a01d010000270805100002658bd010000264805010000240801de00002418180e01000023680001e01f01a01000021b80001f7500001f88fe250000021d8310d0100001f789d000002738000100001268051000011c8be01000011b8220000012782e0d) (unpack 100
    0x00013751a0013751a8d0100001a28001000019e8bd01000019d80003100001898bde000018e8180e01000018880001e4000017b8ed010000169873000001a480001170100000ef8001a4e15000000f08210d000d659))))) (unpack 100 0x0))))))))) (.cut .t 321 (.cut .t 8 (unpack 100 0x1) (.cut .c 0 (unpack 100
    0x001100000098b901100000098011000000a8b91809) (.cut .s 0 (.cut .s 0 (.cut .t 47 (unpack 100 0x1) (.cut .s 0 (.cut .c 0 (unpack 100 0x000001f4e010000037801914000000388000d730100000388b00000398000d70100000398f92a094e0000003a804001000003e8b9001f01a0001f4a7e01000003e81a092c0000004083809) (.cut .s 0 (.cut .t 165
    (unpack 100 0x0) (.cut .s 0 (unpack 100 0x0011701000014080001f4000013e8ed01000013d80001d01f01d010000135801d17000001368230e01000013180001e400001288ed01000011e80000d70100000cb803100000c78be0100000c6826000000cc8320d) (unpack 100
    0x40001e01d01f001375a0001375a8d01000012980501a4a7d0100001268000001d75a8db00001208150e01000011d803010000115801ee00001168180d01000010d8810000012b80001170100000c1801e0100000be81c000000c28280db909))) (.cut .t 224 (.cut .t 137 (unpack 100 0x0) (.cut .s 0 (.cut .c 0 (unpack 100
    0x0501000009a801e0100000988180000009b8000001f4a7e01000009d814000000a082009) (unpack 100
    0x0001d01f51a051a4d0100000d580301a01d700000d28110e0100000d080000d70100000cb80001f400000c88ee1f000000cc82b0d0100000c7872000000d780001d7001f4abd0100000de80001d01f0100000db801d140a190e0100000d980001170100000d4801e12000000d581e0d0100000d086b09)) (.cut .c 0 (unpack 100
    0x0000011701000008b8f000008c8190e1e0000008e800001a4e01000008f8110000009181d09) (unpack 100
    0x0001770100000bd800013701a01dbaee0100000b98000100000b580001f400000b38ee1b000000b68270d0100000b285e000000be80001a001a4d0100000c4800011701a01db00000c28150e0100000c080001f0100000bc8000117500000b98fe1f000000bd82b0d0100000b8870000000c687c09)))) (unpack 100 0x0)))) (.cut .c 0 (unpack 100
    0x0110000032801100000368b9) (.cut .s 0 (unpack 100 0x020001d01000009d80001f51a051a4dda100e01a0001a01e700000988110d0100000968440000009e80001a01e0100000798110000007b81d0d7109421949010000071886000000b18) (.cut .t 140 (.cut .t 99 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x00301a3001f4a7dde01000008680001f01000008480001175a8e180a1d0d010000082845000000888000d6590301000006d8b000006e8000d6591c0d) (.cut .s 0 (unpack 100 0x000011701a8d00117001f4a01dee01000008180001e4000007f8ed01000007e83f0000008380001f01a001a4e0100000688170000006a8230d) (unpack 100
    0x0301a3001f4a7d01a00001f4d7aae01a05100000788bd0100000778360000007d80001d01f01d01000008080000d701a000d701a8d120000008081e0e01a003001f4a7ea000007d8140d01000007b85b00000081867090001e0100000658e000006680001170100000678f000006881909350d)))) (unpack 100 0x0)))))) (.cut .t 118 (.cut .t 37 (unpack 100 0x1) (.cut
    .s 0 (.cut .c 0 (unpack 100 0x011000002d8011000002f8b9) (.cut .s 0 (.cut .t 86 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x000d600001375a0001375a8d0001375a01dbe010000073803100000718bd01000007084000000075800013701000005f8f00000608190d69090001f01d7e01000007580001a01e7aad01000007180001e0100000608e00000618180d4609) (unpack 100
    0x00011701000006780001e4a7d0100000658220000006884190031a001f31a7ed000005884191a0d0051a051a4d051a01d7e01000006b80001e400000698ed0100000688370000006d80351a351a4e0100000598140000005b8200d6709))) (.cut .t 103 (.cut .t 78 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x000001d4f01dae010000060800001f4e7aad01000005e82d00000061800000d75a001f01d000d75aee01a03100000628bd0100000618320000006583e0900001f4e0100000528110000005380001170100000558f0000056819093a0d219) (.cut .s 0 (unpack 100
    0x00001d4e01000005d80001f01e7aad01000005b8270000005e80001d01000005e8e000006081809001000005080001e0100000518e000005281809270d) (unpack 100 0x00301000005a800001f4e7aad0100000588210000005b8001f01d01e0001f01d7eaa01a051000005a8bd01000005983009610000005d80000d75000004f8fd)))) (unpack 100 0x0)))) (.cut .c 0
    (unpack 100 0x0110000028801100000298b9) (.cut .s 0 (.cut .t 89 (.cut .t 70 (unpack 100 0x1) (unpack 100
    0x0110000051801100000528b90110000047801100000488b9180d000100000528011a4d11000005081b00000053821901100000488219ed3a09000d600001f4d001f01d7e31a001175a0001175a8d01000005582e0000005883a09000d6011000004c8b9120d0011621901000005680001162198abd1f097c09)) (unpack 100 0x0)) (unpack 100 0x01100000508))))) (unpack 100
    0x0))) (unpack 100 0x0110000034801100000488b9)))) (unpack 100 0x0))) (unpack 100 0x0)) (unpack 100 0x0)))))), ?_⟩
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem accepted_5_7 : Covered 5 7 (initial 1 ⟨2,0⟩) :=
  node_7_0

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_11_0 : Covered 5 11 ⟨⟨3,3⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨15,30⟩,⟨4,0⟩⟩ := by
  refine ⟨(.cut .b 0 (unpack 100 0x0110000005801100000058b9) (.cut .s 0 (.cut .t 288 (.cut .t 9 (unpack 100 0x1) (.cut .s 0 (.cut .s 0 (.cut .t 13 (unpack 100 0x1) (.cut .b 0 (unpack 100 0x00301a4e01d01000001681400000018801d) (.cut .c 0 (unpack 100
    0x0001c01f01a00001c4f7aae0001f4a01eac010000018800001f4e700000168110c01000001584b0a) (.cut .t 66 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x0001000005c80351a4a7d01000005980501a01a00100000528bd14000000558200e01000005180005100000438bee00000488180d680000005d8) (.cut .t 109 (unpack 100 0x0) (.cut .c 0 (unpack 100
    0x000001c4f01aae0001f4a01eac010000096800100000918bc01000009080001f01a001a4c0100000808051000007e8bc01000007d82e0000008283a0e0301000007c8b000007d8031000006e8be220c9e000000988) (.cut .t 158 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x0301a30001d4f7aae01a3001f01a001a4ed00000ca8170d0100000c8803100000c08bd0100000bf8030100000a5801de00000a68180e6b000000cb8) (.cut .t 193 (unpack 100 0x0) (.cut .d 0 (unpack 100
    0x000001c4d7f01c001375a0001375a8d01a0001a01d7aac0100000d6800001f4c0100000cd801c0100000cb81e000000ce82a0d0001f01a0001f4a7d0100000cc81a000000ce8000117500000c28fd370ca0000000da8) (.cut .t 246 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x00010000108800100001088be00001775a80000108801e150d01000010683b0a0001e400000f78ed) (.cut .c 0 (unpack 100 0x0301a301a4c01e01000010880001e400001068ec0100001058310000010a8) (unpack 100
    0x00177000d75a00177000d75acc001d75a0001d75a8e01a0001d701000011d8001d701000011d8fc001d7001c01c01f51ad000011d801c1e0e420000011e84e0d01a0001000011a8031a4e01000011880301a3001f4a7eda100d2f0a340c0100001178))))))))))))))) (.cut .t 178 (.cut .b 0 (unpack 100
    0x000001d4f01e31a01a001a4d010000012820000000158001e01a0001e4a7d01000001581a09011000000b8011a49110d5f000000178) (.cut .t 17 (unpack 100 0x0) (.cut .c 0 (unpack 100
    0x00001c01c7f01e01a001a4c010000014800001f4e700000128110c3500000016800301a4e301a301a4eac010000016800001f4e0100000148110000001581d0c3e0000001884a09) (.cut .s 0 (.cut .t 57 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x00001e4d01f01000004d8031a4d01000004b800001d4f01a01dd00000488170e0100000468000000d75000003a8fe120000003e81e0d6b0000004e8) (.cut .t 88 (unpack 100 0x0) (.cut .c 0 (unpack 100
    0x0001e01f01a01c01000007180001e01f7000006f8110c01000006e80001c0100000638e00000668180e030100000618b000006280001f400000598ee250c7b000000738) (.cut .t 0 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x0000d701000008d803100000888bd01000008780001000007a800100000778bd180000007b8240e4e0a) (.cut .t 138 (unpack 100 0x0)
    (.cut .d 0 (unpack 100 0x00000d75a001d01f01d000d75a110c010000094800031a4c01000008e8110a160d0001000008f8ba0001f4000008b8ed1e0c63000000968) (unpack 100 0x5001775a5001775a8d01a00001a4e001a001a4ead130a180c0100000ae80301a30001f4e7aac0100000a781a0a1f0d030100000a88ba00100000a18bd1b0c0100000a08))))))))) (.cut .t 88
    (.cut .t 43 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x03010000035800001a4d7aae010000031800001a4e7000002e8110d36000000368) (.cut .t 59 (unpack 100 0x0) (.cut .c 0 (unpack 100 0x0001f01c0100000458001a4c01a0000d7500000418fe01a0001f01000003e80001f4000003c8ee1e0000003f82a0c5c000000468) (unpack 100
    0x0001a4d001a05100000558bd110c0100000548000001d4c01daf01c0100000518001a4d001a01d7c29000000528350e01000004e8000001175a8d01000004c80001d400000498ee250000004e8310c0100000488))))) (unpack 100 0x0)))))) (unpack 100 0x0))) (.cut .t 69 (.cut .b 0 (unpack 100 0x010001f4e11a01d110000011817091c000000138011000000b8bd)
    (.cut .c 0 (unpack 100 0x0311000001383010000013801100000118bc1100000108220931000000148) (.cut .t 32 (unpack 100 0x0) (.cut .s 0 (.cut .b 0 (unpack 100 0x0001d01000002d80001d4a7e01000002b80001a01e700000288110d01a390000002e8) (.cut .t 49 (unpack 100 0x0) (.cut .c 0 (unpack 100
    0x00001f4c0100000378031a4e01000003580001e01f01a01a0001f400000328ee1d000000358290c4e000000388) (unpack 100 0x30100000448001a4d001a0001f400000428ed140c01a0000d70100000408000d7001a400000408120d000d701000004080001f4a7d180c410a460e01000003e800001f4d01000003d800001f4d7000003b8110e260000003e8320c01000003a8))))
    (.cut .s 0 (.cut .b 0 (unpack 100 0x0001f31a031a4d01a0001d4a7e01000002880501a501a4e010000024814000000268200d470000002b8) (unpack 100
    0x00001e01c01c01f01000003d8170d001000003d8001a4d110c01a00001c01f000d75aed001d01f000d75a01d110c260a2b0e010000039803010000038801ee00000398180c01000003680001c01000003380001c01f51a051a4c100a150e01000003080001e400000308ec410000003484d0d01000002e8ee0000003e8)) (unpack 100 0x2)))))) (unpack 100 0x0)))) (unpack 100
    0x0)) (.cut .t 49 (.cut .t 8 (unpack 100 0x1) (.cut .s 0 (.cut .b 0 (unpack 100 0x01100000118011000000a8bd) (.cut .c 0 (unpack 100 0x01100000118) (.cut .t 25 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (unpack 100
    0x5010000030850001f01a7d001f01a0001f4a7d100c1e0000003082a0e01a00000d75a0000d75a8e120a170c01000002c8000001e4c7f31a031a4c01a001a4e01a00001a4e7aac2b0a300d01000002680001f01d0001f4d7a01e31a01a05100000208bd01000001f8300000002583c0c) (unpack 100
    0x0000d701a000d7001f4abd000d7001f4a01dec01a00001f31a7d001f31a031a4ddc190a1e0e010000029800001f4d01ea00000298140c01a0001f01c01e51a01a00001a4e7aac1c000000278280d0100000238a50000002d800001f4d01e0100000208001000001e8bd01a240a290c)) (unpack 100
    0x20001c01f01d01c01e51a01a00001f4d01a00001f4d7aae160a1b0c01a030001f4c7a01e01a01c130a180d01000002085e000000278000001d4f7e01000001d80001a4a7d1d0000001e8290c9709))))) (.cut .b 0 (unpack 100 0x011000000e801100000098bd) (.cut .c 0 (unpack 100 0x011a) (.cut .t 34 (.cut .t 21 (unpack 100 0x1) (.cut .s 0 (.cut .s 0
    (unpack 100 0x0001f01c01e01cdd01c01f01d01c01e000001c4f7d0001d4f01dac160e1b0a51a051a4c01a00001f01e7ca000001e8140d01000001d800001d01f7e01a11a01d11a160000001b8220c) (unpack 100
    0x0531a01a000001d4f7eaadc01a00001c4f001c01f7e01a11a011a4c1c0a210d531a01c01000001e800001c01f7e01c01c01c01f01e01a01a00001f4e7aac01000001b8350000001e8410d560911a9b00000020801100000198bc)) (unpack 100
    0x011000001d801100000188bc00001c4d001d4c00001c4e01cad01c01d01c160f001c01d01c01d01c01f130e11000001d8011000001d8bc11a011a4d11a610000001e801100000188bc7a090000001d4c7fae01a000001d4f7eaadc11000001c8011a4d11a320000001e801100000188bc4b09))) (unpack 100 0x0)))))) (unpack 100 0x0)))), ?_⟩
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_11_1 : Covered 5 11 ⟨⟨4,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨15,30⟩,⟨4,0⟩⟩ := by
  refine ⟨(.cut .b 0 (.cut .s 0 (.cut .t 0 (unpack 100 0x1) (.cut .s 0 (.cut .a 0 (unpack 100 0x01011a011a4d11000000e801100000098bd210926000000108) (.cut .t 0 (unpack 100 0x0001100000108bb0001100000108b00000118150b1a092c0d000001f4e0100000118110b160d1b09) (.cut .s 0 (.cut .c 0 (unpack 100
    0x0301a30001f4b7aae01a00001a4e7aab01a0001e400000198eb010000018801b3f0000001f8) (.cut .t 0 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0301000003580001a0001f4a7dda100e0100000318000001f4a7e01000002b8140000002e8200d4d000000368) (.cut .t 0 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x0001f0100000da80001375a8e0001375a01ebd0100000d8800001f4e700000ce8110d0100000cd800001f4d0100000af800100000a88bd1e000000b082a0e0100000a780001e010000081801e110000008281d0d0100000718b1000000db8) (.cut .t 0 (unpack 100 0x0) (.cut .c 0 (.cut .t 1293 (.cut .a 0 (unpack 100
    0x000001775a8e010000144801e0100000f0822000001468) (.cut .t 379 (unpack 100 0x0) (.cut .d 0 (unpack 100 0x0000100002158bb0001f4a7b010000213801b01000020e8000137500001ff8fb0100001fe801b0100001d685600000216801b) (.cut .a 0 (unpack 100 0x0301a0100002898000137500002838fe0100002828290000028b8) (.cut .t 955 (unpack
    100 0x0) (.cut .a 0 (unpack 100 0x0002970100003cc8000117500003bc8fe20000003cd8) (.cut .t 1140 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0005100004758bee000048d8) (.cut .t 1218 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x00001f4e0100004de8000117500004c38fe22000004df8) (unpack 100
    0x0000d7002575ace000d7002575a000d7002575ace1a0b001d75a0001d75a8b01000050a80051a051a4ea00005088140b01000050680001f01e700004fe8110b0100004fd80000100004ed8bb01b0100004e980001f7500004e08fb2c000004ee8380e0100004df8))))))))))) (unpack 100 0x0)) (.cut .t 0 (unpack 100 0x0) (.cut .a 0 (.cut .t 0 (unpack 100 0x0)
    (.cut .d 0 (unpack 100 0x0001d01f01000039b801d010000399801d010000386800100002de8bd380000039c8) (.cut .t 0 (unpack 100 0x0) (.cut .t 0 (unpack 100 0x0) (.cut .c 0 (unpack 100 0x0000011750000eae8fe010000ead80510000dbd8be010000dbc83300000eb18) (.cut .t 0 (unpack 100 0x0) (.cut .t 0 (unpack 100 0x0) (.cut .t 0
    (unpack 100 0x0) (.cut .c 0 (unpack 100 0x0000d7001d75a000d7001d75ace010014c13801e010014bee80002975001436e8fe01001436d800100080c88be5900014c158) (unpack 100
    0x0000437010031857801d0100318518000257500318118fd01003181080002975003154a8fd01003154980001f4002f7fc8ed01002f7fb801d010021b98879000318588850e01a)))))))))) (unpack 100 0x0)))))))))) (.cut .c 0 (unpack 100
    0x000301a4b7e301a3001f4a7edb0100000168000100000148baeb01b3600000018800001f01a7b001b01b01f01a01b100e01a00001a4e7aab010000019803100000188bb010000017801b510000001d85d09) (.cut .s 0 (.cut .t 0 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x000001e4f7d01000002f800001f4d7aae01000002d80000100000288bee00000298180d46000000308) (.cut .t 0 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x0000d701a000d701a8d0100000938031000008f8bd01000008e80001f01d0100000808031000007d8bd1e0000008182a0e01000007c8000100000658001000005c8be01000005b8220000006682e0d9d000000958) (.cut .t 0 (unpack 100 0x0) (.cut .c 0 (.cut .t 345 (.cut .a 0 (unpack 100 0x030100000bf800100000a08be18000000c08) (.cut .t 213 (unpack
    100 0x0) (.cut .d 0 (unpack 100 0x0001b0100000fd80001f400000f98eb0100000f880001d7500000ef8fb0100000ee843000000fe801b) (unpack 100
    0x001e01b01b01f01b01000015880001a400001588eb0001f01b7a01bde01a0001000015580001f4a7e140a190b01a0031a031a4ea000014f8140b01000014d80001e4000013d8eb01000013b80001000010f8b00001108150b)))) (unpack 100 0x0)) (.cut .t 0 (unpack 100 0x0000001d75a8d01000013c803100001258bd220e0100001248310b) (.cut .a 0 (unpack 100
    0x0000d70100001d9801e0100001d68000100001d4801eea110d0100001d08000100001a18031a4e11000001a281d0d01000019f801e69000001da8) (.cut .t 0 (unpack 100 0x000001d01000026d805100002658bd010000264801d0100002118320000026e83e0b430e) (.cut .d 0 (.cut .a 0 (unpack 100 0x0) (.cut .t 1184 (.cut .t 725 (unpack 100 0x0) (.cut
    .c 0 (unpack 100 0x0002f701000037880001f4a7b010000376803100003728bb01000037180001f400003648eb01000036380001d75000033b8fb01000033a86e00000379803100002d68bb) (.cut .a 0 (unpack 100 0x00001a4d01000038b80002f7500003798fd01000037882c0000038e8) (.cut .t 1047 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x05010000433800100004318bd01000043080001f400004188ed32000004348) (.cut .t 1112 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x000001f4a7d01000047681400000479800100004598bd) (.cut .c 0 (unpack 100 0x000137001f75a00137001f75acb01000047c800100004798bb0100004788000117500004718fb0100004708560000047e8) (unpack 100
    0x0001775a0001f4d001775aeb01b01000049e800002b7001375acb01b01000049b81c0000049d8280d00013701000049b8fa01d150b01a000177010000492801d120000049381e0b0100004908))))))))) (unpack 100 0x0))) (.cut .a 0 (unpack 100
    0x0001170100006b580001e01f31a01ed00006b08170d0100006ae800001f4d01000068580004f7500006808fd220000068682e0e01000067f80001000066d801ee000066e8180d0100006418000001f400004728ee110000048881d0d0100004718c1000006b68) (.cut .t 0 (unpack 100 0x0) (.cut .t 0 (unpack 100 0x0) (.cut .c 0 (.cut .a 0 (unpack 100
    0x0301a01e010000b0d80010000a8e8be1e00000b0f8) (.cut .t 10088 (.cut .t 4984 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x00017701000153f80000d7500015388fe010001537801e2d000015408) (.cut .t 6936 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x05010001eab80010001e9b8be010001e9a80001f40001b198ee3200001eac8) (.cut .t
    7978 (unpack 100 0x0) (.cut .d 0 (unpack 100 0x0531a531a4b01a0001f4a7b0100021af801b0100021a9801b010002198801b01000216580000d7500020cf8fb0100020ce800017750001f2b8fb73000021b28) (.cut .t 9190 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0006d70100023fd801e12000023fe8) (.cut .t 9752 (unpack 100 0x0) (.cut .a 0
    (unpack 100 0x0001e010002631801e11000026328) (.cut .t 9955 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0001e400026fe8) (unpack 100
    0x051a001f51a7b001b01b01b01f51a051a4b160e01b01000276680000d7500027648fb01000276380001d75000275c8fb01000275b80001f701000274b8001f7301000274a8b000274b8190b01b010002748801b0100027408460000274c8520e0051a051a4e01000274381400002745801e230b0100027288))))))))))))) (unpack 100 0x0))) (.cut .a 0 (.cut .t 13560 (.cut
    .t 8624 (unpack 100 0x0) (.cut .c 0 (unpack 100 0x0006d701000276580004375000274a8fe010002749803100021b18be37000027668) (.cut .t 10769 (unpack 100 0x0) (.cut .d 0 (unpack 100 0x000177010002b2580010002b238bd010002b2280510002b0c8bd010002b0b80000d750002a128fd4e00002b268) (unpack 100
    0x00d370100034f780000d701a000d701a8e120a170d0100034f4800011701a0011701a8e0100034d081c000034d28280d00000257500034c38fd0100034c281c000034c6801d2b0e0100034a080000d701000335c8031000332e8be1c0000335d8280d01000332d8))))) (unpack 100 0x0)) (unpack 100 0x0)))))))))))))))) (.cut .t 184 (.cut .a 0 (unpack 100
    0x0501000002585001d01a700000258110e01a0001e400000218ed01000002083d000000268) (.cut .t 61 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x003000d75a8d01000004e80001d4000004b8ee01000004980001e400000408ed3f000000508) (.cut .t 85 (unpack 100 0x0) (.cut .c 0 (unpack 100
    0x00001375a0001375a8b010000073803100000718bb0100000708001000006b8bb00001b4f001f4b01a001a4b001175a0001175a8b0100000678310a03100000628bb430e01000006180001000005b8000117500000568fe1c0000005c8280bbd0a) (.cut .t 112 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x0001e01f01d0100000808031000007d8bd01000007c80001f01d001375a010000073801d1b000000758270e56000000818) (.cut .t 136 (unpack 100 0x0) (.cut .d 0 (unpack 100
    0x00001d4b01b01f01d01b01a001375a0001375a8b01000009c8001a4b00001f01a7b01b0100000968170a000137500000928fb2d0d0100000918720000009f80000d701000008d801d120000008e81e0b) (.cut .a 0 (unpack 100 0x0001f01e01d0100000a08031000009a8bd01000009982b000000a18) (unpack 100
    0x00001d4f7b000d75a001f01b000d75aee0000d75a01ebd0000d75a01e01deb01a01a0301a30001f4e7aad100a150b0100000b38000001e4d7f01e01a0001f01e7aad0100000ae826000000b08320b0001b01f01b01e01a001a4b01a0501a4a7b0100000ab82c0a0001f01e001175ae00000a88180b4d0d0100000a68))))))))))) (unpack 100 0x0))))))) (.cut .a 0 (unpack 100
    0x011000000e8) (.cut .t 115 (.cut .t 14 (unpack 100 0x1) (.cut .c 0 (unpack 100 0x02000001f4e7b01a001a4b01a01100000138bb11000001282d000000168390901b001b01b01f01e01b01a00001f4e7aab01a01b0100000138011000000f8bb3c0981000000178) (.cut .t 25 (unpack 100 0x0) (.cut .s 0 (.cut .a 0 (unpack 100
    0x00001f4d01e0100000208001000001e8bd01a24000000218) (.cut .t 50 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0001a01d01000003e8000001f4a7daade01000003b800001a4e700000358110d3f000000408) (.cut .t 67 (unpack 100 0x0) (.cut .c 0 (unpack 100
    0x0501a501a4b01a001a4b010000052803000d75a3000d75a8b01b01000004e81f0000005082b0e0301000004f8b00000508001000004b8be220b01000004a80001e400000468eb8c0a) (.cut .t 82 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0301000005a801d010000058800001a4d700000558110e2d0000005b8) (.cut .t 94 (unpack 100 0x0) (.cut .a 0
    (unpack 100 0x0001d0100000668e0000069800001a4d700000618110e) (.cut .d 0 (unpack 100 0x00001f01d7b010000068800001f4d0100000668110000006781d0b0001b01f01b01b0100000668170000006780001f400000658eb330d010000064876000000698) (unpack 100
    0x000001b01b7eafdd0001e4f001e01f7d100b01a0001f01d7aab0100000718000001e4f7d01000006f814000000708200b00001b01e7f01b01a01b01a16000000708001000006d8bb2f0d01000006c8))))))))))) (.cut .a 0 (unpack 100 0x20531a531a4e01000001e800001f4e01000001c8110000001d81d0d350000002084109) (.cut .s 0 (.cut .t 98 (.cut .t 47
    (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0000d731a000d731a8d01a0051a051a4daade01000003680501a5001f4a7ed00000318170d490000003a8) (.cut .t 61 (unpack 100 0x0) (.cut .c 0 (unpack 100 0x0001a001f01a7b01b010000049800001f4b01b0100000468140a190e00001e4f0100000468110a01e190b01a0001e400000408eb670a) (.cut .t 73
    (unpack 100 0x0) (.cut .a 0 (unpack 100 0x03000d75a01d01000004e80301000004b80001f4a7d140a190e32000000508) (.cut .t 83 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x000001f4a7d0100000588140000005b800011701000005580001f4a7d18000000568240e) (unpack 100
    0x301a301a4b010000060800013701000005f8f00000608190b00013701a00137001f4abb01a180000006080001f4000005e8eb340d01000005d800001b4d001d01d7b01f31a031a4b01000005a8001a4b0001b01a7a0001f400000588eb1a0d01a4d0000005c8590e))))))))) (unpack 100 0x0)) (unpack 100 0x2))))))) (unpack 100 0x0))))) (.cut .t 70 (.cut .t 6
    (unpack 100 0x1) (.cut .a 0 (unpack 100 0x011000000b8011000000d8b9) (.cut .s 0 (.cut .t 0 (unpack 100 0x1) (.cut .c 0 (unpack 100 0x01100000128011a49) (.cut .s 0 (.cut .t 23 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x00001d4f01e0100000198031a4d1a0000001a800001d01d01fae01000001b80031a4a7d200000001c82c09)
    (.cut .s 0 (.cut .t 40 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x00001d01e01daf01d01a0001d4a7e01000002d80001f01e01f01ed00000298170d410000002f8) (.cut .t 48 (unpack 100 0x0) (.cut .c 0 (unpack 100
    0x03010000038830001b4f001f4b51a051a4b31a19000000388250e0531a4a03100000368be140b01000003580001f0100000328051a4e14000000338200b7a0a) (.cut .t 56 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x00001d4f01a01d01000003b80000d731a000d731a8d120a170e320000003d8) (unpack 100
    0x000100000458bb0301a4000004580001f4a7b170d01a05010000042850001d4f000d75ae00000428180b5001f01b000d75ae000004280000d75a8b220d4d0a520e01000004080501a01d0100000418000001f4a7daade200000004382c0b01a))))))) (.cut .t 61 (.cut .t 36 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x0301a3001d4a7e01000002880501a501a4ea00000268140d2f0000002a8) (.cut .t 43 (unpack 100 0x0) (.cut .c 0 (unpack 100 0x0001b01f01a0001f4a7b51a051a4e010000030800001f4e700000308110b01a0001f01000002d8001a4e140000002e8200b620a) (unpack 100
    0x001f01b01a01b01d00000d75a0000d75a8b120d170a31000003980000d731a000d731a8b000d731a01bbd1f0a240e01000003880301000003883051a051a4da00000388140e230a280b010000036800001a4d01a00001f4d7aae16000000358220b0100000328))))) (unpack 100 0x0))))) (.cut .t 51 (.cut .t 21 (unpack 100 0x1) (.cut .a 0 (unpack 100
    0x0131100000178011a4d110916000000188) (.cut .t 0 (unpack 100 0x0) (.cut .s 0 (.cut .a 0 (unpack 100 0x0501a50001f4d7aae01000002480001e0100000208e00000218180d360a) (.cut .t 0 (unpack 100 0x0) (.cut .c 0 (unpack 100
    0x0001b01b01f01b01000002b80001f31a031a4bd000002b8170e01000002980301a301a4eaadb01000002880001f01a01ea00000288140b6d0a) (unpack 100 0x0001d4b01b01f01a01b01d51a051a4e01a00001f01a0001f4a7d100e150a1a0b01000002e80001d01f01d000d75a01a0000d701a000d7001f4abd150000002d8210e390000002e8450b01000002b8)))) (unpack 100
    0x2))))) (unpack 100 0x0))))) (.cut .t 43 (.cut .t 11 (unpack 100 0x1) (.cut .c 0 (unpack 100 0x0110000010801100000108b9) (.cut .s 0 (.cut .t 19 (unpack 100 0x1) (.cut .a 0 (unpack 100 0x0110000016801100000168b9) (.cut .s 0 (unpack 100
    0x001f31a031a4b031a01b7d031a01b01dae000001f4b7daeda0001d01e7aab01a0001d01f01d01ed00000278170b01000002680501000002585001a001a4ea00000258140b01a00001f4e700000228110b3b000000268470d01000002180000001f4e7aadd00000208170b01000001d8) (.cut .t 40 (.cut .t 27 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x000001f01e7aadd000001e80301000001e80001f01e01aaadd1a0000001f82609) (.cut .s 0 (unpack 100 0x00001d4f7b01a001f01b01aad001b01f01b0001f4b7a0001f01b7aad1f0e01b010000026800001f4d01a00001f4d7aae0100000238200000002582c0b03010000022830001f4e01aa00000228140b2300000023801b320d01a) (unpack 100
    0x00001b4d0001d4e01dab01b01f01b01d01e51a051a4b010000025803100000238bb0100000228030001f4b7a3001f01b7aae01a00001f4e7aab510000020805100000208bb3c0a410d01000001f89b000000278)))) (unpack 100 0x0))))) (.cut .t 37 (.cut .t 17 (unpack 100 0x1) (.cut .a 0 (unpack 100 0x01100000158) (.cut .t 0 (unpack 100 0x1) (.cut
    .s 0 (unpack 100 0x00001b01b01baf01b100d01a001f01b01d00001b4f001f4bdd100a1e0e31a0001f01d01e31ad00000248170b0100000228000001f4d7e0100000208140a190b00531a4b70000020801b140d01000001e80011000001c8011000001b8bd180a1d0b) (.cut .s 0 (unpack 100
    0x0000001b4e001e4b01b100d001d01e01dab01b240f01b01d01e31a01a0300001f4d7eaad00000238170b01000002180001f01d01ea00000218140b01a0531a531a4b01a001a4b130a180d11a97000000248011a4b) (unpack 100
    0x000001d4b01baf001d01f7b01d01e01a00001f4d001f01d7e100a150b01a0531a4a7b11000001e80311000001e8011a4b110a160d11a6b000000228011000001b8bb)))))) (unpack 100 0x0))))) (unpack 100 0x0))))) (unpack 100 0x0))) (unpack 100 0x0)), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_11_2 : Covered 5 11 ⟨⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨15,30⟩,⟨4,0⟩⟩ :=
  bisect .a 3 node_11_0 node_11_1

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_11_3 : Covered 5 11 ⟨⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨31,0⟩,⟨4,0⟩⟩ := by
  refine ⟨(.cut .a 0 (unpack 100 0x01100000128011000001b8b9001100000048b9ec) (.cut .b 0 (unpack 100 0x011000001580111121911000001a8011000001a8bb11000001782509101100000138b9eb110000010844091011a497d1100000098011000000a8bb69091100000068780000002088409) (.cut .s 0 (unpack 100 0x0) (.cut .t 0 (unpack 100 0x1) (.cut .s 0
    (.cut .a 0 (.cut .t 0 (unpack 100 0x1) (.cut .b 0 (.cut .c 0 (.cut .s 0 (.cut .t 0 (unpack 100 0x1) (.cut .s 0 (.cut .t 0 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x040001a001a4e0100005b9800100005458be01000054482b000005bb83709000d65901000044184d000008e88000006b7500042188fe01000421780010001f968be010001f9583300004265801901a01a480901a) (unpack 100
    0x0000001f01000021e8ea110e160000022e8000001175000023f8fe01000023e81c000002508280900000137500002c08fe0100002bf81c000002db828092001e0100003968e91109010000210899000003c88))) (.cut .t 478 (.cut .t 256 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x00001000015b8be01000015a81800000160800116592190001370100001a38031000019c8be01000019b826000001a480001f70100001b580001f400001ad8ee0100001ac829000001b683509000100001d38be0100001d2818098709) (unpack 100
    0x00001a4e7000010680000d7010000110801e01000010e81c00000111828090001f0100001168000117500001148fe010000113829000001178350900010000123801e010000120818000001248219000d6592e09))) (unpack 100 0x0)))) (.cut .t 257 (.cut .t 128 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (unpack 100
    0x000000100000cd8bee00000ce82190100000cb825000000d484001e0100000db8e90100000d381b0950000000dd800000d70100000e78000100000e58b00000e68150e28000000e882190100000e3841000000eb8001164190100000f3812096309) (.cut .s 0 (unpack 100
    0x000136301a01e0100000be811090100000bb824000000c08000001a4e700000c68000d70100000cb8001a4e0100000c981f090100000c483e000000cc84a09) (unpack 100 0x000001f51a051a4e01a100a000d6595001775a5001775a8e0100000b081c090100000ab846000000b2820000d75a01e0100000b6815090100000b1824097a000000b88))) (.cut .s 0 (.cut .s 0
    (unpack 100 0x00001a01901000009d811000000a08001165924000000a580030100000a58b00000a68001f01e0100000a9811092a000000aa83609) (unpack 100 0x00000d7001f01e31aa00000948000d70100000948f9010000092833000000958219420000009880000001f4e7a4190100000988170000009b8000d6592a0000009d83609)) (.cut .s 0 (unpack 100
    0x0001000008880001f01e0001f4e7a01000008981a0000008b82609001770011701000008b8f000008c8001365924095d0000008d800301000008e8301000008e8b9180000008f8219270000009183309) (unpack 100
    0x042193001170001f4e7a01a1100000083830100000838b92a093200000084800001f01e31a01000008381400000085800001f4e0100000858110000008681d09419440000008885009))))) (unpack 100 0x0))) (unpack 100 0x0)) (unpack 100 0x0))) (unpack 100 0x0)) (unpack 100 0x00001100000558011000007f8b9180d1d0c11a250b)))))), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_11_4 : Covered 5 11 ⟨⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨15,0⟩,⟨4,0⟩⟩ :=
  bisect .s 30 branch_11_2 node_11_3

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_11_5 : Covered 5 11 ⟨⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨7,14⟩,⟨4,0⟩⟩ := by
  refine ⟨(.cut .s 0 (.cut .a 0 (.cut .b 0 (unpack 100 0x01100000068011a49000001d4f7e11a01d11000000681a0a1f09) (.cut .s 0 (unpack 100 0x000001e0100000ae801e01000006181b000000b38270d2c0c01a01a) (.cut .s 0 (unpack 100 0x000001e010000045801e01000003681b000000468270d2c0c01a11a) (.cut .t 0 (unpack 100 0x1) (.cut .t 0 (unpack
    100 0x0) (.cut .b 0 (.cut .c 0 (unpack 100 0x0001f01000001c80001f4000001a8ee0100000198280000001d8) (.cut .t 1410 (.cut .t 150 (unpack 100 0x0) (.cut .c 0 (unpack 100 0x00001e4f010000107800100001028be0100001018280000010880001f400000978ee) (.cut .d 0 (unpack 100
    0x0001000011a8031a4d010000118801d0100001068280000011b8) (unpack 100 0x50100005818001000057e8be0001000057d8b000057e801e180d0100005798000100005508051000054e8be18000005518240d01000054d80001170100004f8801d0100004f6801d1f000004f982b0e0100004d1800031a4e0100003f080000d7500003ab8fe22000003f382e0d0100003aa8))))
    (unpack 100 0x0))) (unpack 100 0x0000301000b1ef8b000b1f08150e01a01a01a01a01a290c01a00001c4f001175a0001175a8c0100002f4800100002ef8bc0100002ee801c0100002d68001000026e8bc01000026d801c01000016986a000002f68760e01a00051a4e0100000ac8000100000748b00000758150e2a000000ae8360c01a01aee0d))))))) (.cut .b 0 (.cut .s 0
    (unpack 100 0x000001e0100000208ea110d01a190b01a) (.cut .s 0 (.cut .t 0 (unpack 100 0x1) (.cut .a 0 (.cut .t 3128 (.cut .t 25 (unpack 100 0x0) (.cut .c 0 (unpack 100 0x0001000001c801ee000001d8) (.cut .t 134 (unpack 100 0x0) (.cut .d 0 (unpack 100
    0x0001d01f0100000e58001a4d0100000e380001f400000d88ed0100000d783b000000e6801d) (.cut .c 0 (unpack 100 0x00010000125801e01000011b818000001268) (.cut .t 1371 (unpack 100 0x0) (.cut .c 0 (unpack 100 0x0501000068480001f400006798ee010000678801e28000006858) (.cut .t 2104 (unpack 100 0x0) (.cut .d 0 (unpack 100
    0x0000137001f75acd0100008ae80002b7500008a58fd0100008a48000357500008398fd45000008b08) (unpack 100
    0x0000257001375ac0000c378160e0001375a0001375a8e120d010000c3580003d7001375a01ef0000c228190d010000c2080001d010000c0e80310000bfa8bd1b00000c108270e010000bf980301a3001f4a7e010000b50800017750000b308fe2800000b528340d010000b2f8)))))))))) (unpack 100 0x0)) (unpack 100 0x0))) (unpack 100
    0x000001000019e8be01a110b01a00001f4e01000004980001f4000003e8ee01000003d82b0000004a8370b01a570d01a0001a001a4d01000002e8030100000298baee000100000288b0000029801e180d01000002580001e0100000108e00000118180d66000000308720b11a))) (unpack 100 0x0))) (.cut .a 0 (.cut .b 0 (unpack 100 0x0110000006801100000068b9) (.cut
    .s 0 (.cut .t 0 (unpack 100 0x1) (.cut .t 0 (unpack 100 0x0000194d7c) (.cut .b 0 (.cut .c 0 (unpack 100 0x0301a301a4ea000001480001a001a4e01ad000001681709) (unpack 100
    0x000001e4f7d01000003f8030100000388b00000398150e0010000036801eed0100000308470000004080301000005a80001f01e7aad01000005880001d0100000498e000004b8180e0001f01e01000004681100000047801e200d01000003d86b0000005b87709)) (.cut .c 0 (.cut .s 0 (unpack 100
    0x0001f01a00001f4c01c01c01c01f130a180e01c31a01a0001f01e7000006f8110c01000006e803100000628bc01000006180351a351a4c01a01c010000058801c1d0000005b8290e01000005080001e4000003e8ec0100000368b3000000738) (unpack 100
    0x0301000004b800001f4e7aac0100000498030100000448b00000458150c0000d70100000408f000004180001f4000003c8ec290e01000003b800001000002c8bee00000308180c01000002b8970000004c8)) (unpack 100 0x0))))) (.cut .t 0 (unpack 100 0x1) (.cut .s 0 (.cut .t 0 (unpack 100 0x0000100000108bdec) (unpack 100
    0x000001c4f01a0001f4a7c01000002e80000d701000002c8f000002d8190c00001c4f01c01000002b8140a00100000298bc260e0100000288000001f4a7ea00000238140c0100000208900000003089c0d0031a031a4d01a00001f4d700000288110e01a0001e400000268ed01000002383f0000002b801d4e0c)) (.cut .t 0 (unpack 100 0x00011000000e8bd219110c) (.cut .b 0
    (unpack 100 0x0001e01000001d80001f01a0001f4a7e100a150d01000001a8310000001e801d219) (.cut .s 0 (unpack 100 0x2) (.cut .c 0 (unpack 100 0x00531a4e531a01e7c01000001e80001f01a001a4ed000001a8170c01000001883f000000208) (.cut .t 0 (unpack 100 0x0) (.cut .t 0 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x0001000012a8001a4d001a01d7e0100001268000117010000113801e120000011481e0d010000111800011701a01d0100000d3801d18000000d58240e0100000c880501000009a801ee000009b8180d0100000808a80000012b8) (unpack 100
    0x000001c0100006d580000d7500006cf8fc0100006ce801c0100006b38000437500006368fc010000635801c01000048b85e000006d686a0e0000d70100005fe801e0100005c581c000005ff800100001f08be350c01aab0d01a)))))))))))) (.cut .b 0 (.cut .s 0 (.cut .t 0 (unpack 100 0x1) (.cut .a 0 (unpack 100
    0x00001d01f01000001b80001d01f01aaade0010000019801eed01000001883a0000001c8501000001f800001d4f7aae01a00001a4e7aad01000001a8300900001f4e01000000d8110a001a491c0d9a000000208) (.cut .t 0 (unpack 100 0x0) (.cut .c 0 (.cut .s 0 (.cut .t 345 (.cut .a 0 (unpack 100 0x0001e0100000268e00000298) (.cut .t 81 (unpack 100
    0x0) (.cut .a 0 (unpack 100 0x00001f4e010000065800100000528be1e000000668) (.cut .t 133 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0001e0100000be8e00000c080001f400000868ee) (.cut .d 0 (unpack 100 0x030100000bf80001775a8b0100000bd80001f400000b88eb0100000b7800100000a88bb0100000a7850000000c08) (.cut .t 269
    (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0000d7010000110801e12000001118) (unpack 100
    0x0001b4e001b01e01b01b01b01b01e160f01b01b010000158800100001568bb0100001558000137001f75a01b01a0000d7500001508fb230000015382f0e01000014f80000d701a01000014e80001f400001498ee220a270b01000014880001e01f01000013d800100001388be1e0000013e82a0b0100001378))))))))) (unpack 100 0x0)) (.cut .t 137 (.cut .a 0 (unpack 100
    0x0001e0100000208e00000238) (.cut .t 61 (unpack 100 0x0) (unpack 100
    0x531a531a4e01a5301a01e700000888110b01a0031a031a4ea00000858140b01000008380001e4000007c8eb01000007b800001f4b01b01000006980001175a8b010000067803100000628bb01000006183f0000006a84b0e0001170100000678f00000688000117500000568fe2a0b01a0001e400000468eb))) (unpack 100 0x0))) (unpack 100 0x0019))))) (.cut .t 0 (unpack
    100 0x1) (.cut .a 0 (unpack 100 0x00001e01a00001f4e7aad01000001081d000000128011000000b8bd2193900000015800001a4e001a0001f4a7edd01000001480311a11000000b8e000000d8180d3c0000001684809) (.cut .s 0 (.cut .t 0 (unpack 100 0x0) (.cut .c 0 (unpack 100
    0x050001f4b7a000d75a0000d75a8b01a001000003f8bb01000003e800001f01000003a8eb01b01000003881e0a230e001000003980001f400000358ee1b0b01000003480001f01000002d801e110000002e81d0b0100000298000001f4a7e0100000198140000001b8200bd4000000438) (.cut .t 0 (unpack 100 0x0) (.cut .a 0 (.cut .t 585 (.cut .t 152 (unpack 100
    0x0) (unpack 100 0x000d70100002488050100002408b00002418150d00001d4f01d01000023d8140000023e805100002368bd2d0e0100002358000100001f6801ee00001f78180d0100001ee80001d01f01a01d01000012080001f4000010d8ed27000001228330e01000010c8005001375a8e0100000ce801e18000000d08240d)) (unpack 100 0x0)) (unpack 100 0x0))))) (.cut
    .t 0 (unpack 100 0x0) (.cut .s 0 (unpack 100 0x2) (.cut .c 0 (unpack 100 0x00001f4b01000002780050100000258bbe00000268180e001a01e7b01000002380531a01e700000208110b01000001e80001e0100000158e00000168180b7b000000288) (unpack 100
    0x0005010000cee801e010000ce9801e010000beb801e01000025883200000cef83e0d01a460b01a0351a01a01d0100000588003000d75a8db00000508150e01000004e80001e400000468ed0100000408510000005b85d0b01a)))))))) (unpack 100 0x0)))), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_11_6 : Covered 5 11 ⟨⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨7,0⟩,⟨4,0⟩⟩ :=
  bisect .s 14 node_11_5 branch_11_4

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_11_7 : Covered 5 11 ⟨⟨2,2⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨7,0⟩,⟨4,0⟩⟩ := by
  refine ⟨(unpack 100 0x0), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_11_8 : Covered 5 11 ⟨⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨7,0⟩,⟨4,0⟩⟩ :=
  bisect .a 2 node_11_7 branch_11_6

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_11_9 : Covered 5 11 ⟨⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨3,6⟩,⟨4,0⟩⟩ := by
  refine ⟨(.cut .s 0 (.cut .a 0 (unpack 100 0x00001d4c01f01e11a01d01c1600000005801c0000001f4e7dac001c01f01d01c01c100e01d01f000001c4e7dafda000001e4f01ead01f100a150c01a001a4e00001c4f7a01edd00001d4f7a01e01d100c00001a4e7d0001a4e0001e4f01a0001f4a7e130d1e0c2c0aab0a01cb309) (unpack 100
    0x00000001e4f7d0100000378031a4e01000003580001e400000308ed01000002e80301000001e8001a4d110000001f81d0e01000001c80001f01e01a010000011801e17000000138230d01000000e89a000000388a60cab0b000000100001d68beed01a01a170c1c0b2109)) (.cut .a 0 (unpack 100 0x00110000004801ce9) (unpack 100
    0x000001d01000000b80001d01a7000000b8110e01a00001f4e700000088110d0100000078450000000c8510c560b000001f01e01a0001f01e7aad01000001580001d01f01a0001f4a7d130000001281f0e01000001080301000000c80001f4a7e140000000d8200d01000000a87b000000178870c8c0b9109))), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_11_10 : Covered 5 11 ⟨⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨3,0⟩,⟨4,0⟩⟩ :=
  bisect .s 6 node_11_9 branch_11_8

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem accepted_5_11 : Covered 5 11 (initial 2 ⟨2,0⟩) :=
  branch_11_10

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_19_0 : Covered 5 19 ⟨⟨8,0⟩,⟨5,5⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨25,25⟩,⟨279,2456⟩⟩ := by
  refine ⟨(.cut .t 541 (.cut .a 0 (unpack 100 0x0001000017d8031000017a8bd01000017980001d0100001488e000014b8180e050100001388b0000139801e180d5a0000017e8) (.cut .t 323 (unpack 100 0x0) (.cut .c 0 (unpack 100
    0x0301a301a4e001775a0001775a8b01a05100001978bb010000196800001f4e7000018e8110b01000018d800001f4e700001758110b010000174800001b01b01b01bdf01b01b01000016080000d75000015e8fb01000015d80001f400001578eb010000156800100001448bb620000016186e0ee50000019c8) (.cut .t 393 (unpack 100 0x0) (.cut .d 0 (unpack 100
    0x0001b01f01d01b01a51a01b0100001b98001a4b0001f70100001b58001a4b01a180a01b200d0100001b080001f01d0100001ab801d14000001ac8200b0100001a680001d4000018e8eb92000001bc8) (.cut .t 467 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x00000d75a0000d75a8e0100001d980031a01e700001d58110d31000001db8) (.cut .t 507 (unpack 100
    0x0) (.cut .a 0 (unpack 100 0x03000d75a3000d75a8e0100002038000017701a8eb00001fd8150d35000002058) (.cut .t 522 (unpack 100 0x0) (.cut .c 0 (unpack 100 0x00001b4f001f4b01000021380051a400002138eb0001f01b51aa0000213801b170e01000021180001e400002118eb01000021086600000214803000d75a3000d75a8e120000020c81e0b)
    (unpack 100 0x0001f4b01a001b01f01b01add0001f4a01dab01a003002b75a8d3002b75a3002b75a8d120b210a260e01000021980001e400002198eb01000021880001a001a4d01a001a4e01000021281d000002158290b)))))))))))) (unpack 100 0x0)), ?_⟩
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_19_1 : Covered 5 19 ⟨⟨8,0⟩,⟨6,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨25,25⟩,⟨279,2456⟩⟩ := by
  refine ⟨(.cut .t 409 (unpack 100 0x0) (.cut .t 0 (.cut .a 0 (.cut .c 0 (unpack 100 0x03001375a3001375a8c01a0001a001a4caade010000239800001f4e700002388110c01000023780001f001f75a01ee000022a8180c0100002288000013731a8e0100001e9815000001eb8210c0001c01c01f01c0100001d0801c0100001ce801c0100001c5831000001d1801c400edc0000023d8)
    (.cut .t 528 (unpack 100 0x0) (.cut .d 0 (unpack 100 0x000001c4f01aad001d01f01a01ddc0100002798000177500002778fc01000027680001c01f01a01c01000026e80001775000026b8fc28000002708340d01a05010000264801de00002658180c0100002598a20000027b80001d01f01d010000218801d17000002198230c) (unpack 100
    0x00001f70100002ad800011751a0011751a8d120a170e0100002aa80001f01000029f8031a4e14000002a08200d01000029d862000002ae86e0c)))) (.cut .c 0 (.cut .t 518 (unpack 100 0x0) (.cut .d 0 (.cut .b 0 (unpack 100 0x0001000025480001f0100002538e00002548180b01b0100002518001000024b8bb01000024a801b01000023885800000255801b)
    (.cut .a 0 (unpack 100 0x00001c4f01c010000260801c01000025d80002f75000024d8fc01000024c83c000002618) (unpack 100
    0x0001c4b0100002bd800017731a0017731a8b0100002b38000100002b28b00002b38150b01b0100002b0800100002a78bb0100002a6859000002b58650c00001c01c7f01a01c0100002a6800100002a28bc0100002a1831000002a8801c400b01000028e8))) (unpack 100 0x000051a051a4e01000028d8140000028f8200b250c))) (unpack 100 0x0))) (.cut .a 0 (.cut .c 0
    (unpack 100 0x0) (.cut .t 854 (.cut .d 0 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x0) (.cut .t 792 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x0002b701000032d805001175a5001175a8d120a170e01000032a800013701000031a801e120000031b81e0d560000032e8) (.cut .t 0 (unpack 100 0x0) (.cut .c 0 (unpack 100
    0x00035701a00357001f4abc01000033f800501a4c7aae01000033c8000137010000338801e120000033981e0c57000003418) (unpack 100
    0x00001e01c7f01c0100003558170d001000035580001775a8d150c01a000177010000353800001f4c7aad01000035180001d400003518ec35000003548410e010000350800013701000034d8000001d75a8dbaee1f0000034e82b0c0100003498))))))) (unpack 100 0x0))) (.cut .c 0 (.cut .t 1017 (.cut .d 0 (.cut .b 0 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x0) (.cut .t 721 (.cut .a 0 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x0) (unpack 100
    0x0001b01b7c0001c4b01c01b01c01b01b01c190f01b0100002d0800025701a0025701a8b12000002d081e0c00025701a800002d0801c150b0100002ce80001c01f01a01c0100002cb817000002cd8230b00001f31a7b01b0100002c98170a01b1f0c0100002c680351a01c0100002c1801c14000002c38200b))) (unpack 100 0x0)))) (.cut .b 0 (unpack 100
    0x0000d70100003118001a4b00011701a0011701a8b120a01b1a0e01000030e80001d701000030c80001775000030a8fe200a250b01000030980001000030080001f4a7e14000003018200b0100002fe80001f0100002e080001f75a8e0100002de822000002e182e0bd000000312801b) (.cut .a 0 (unpack 100
    0x03000d75a01c01000032680001f01c0100003258031a4c17000003268230e01a0001e400003208ec01000031e800010000303801ee00003048180c01000030187f000003288) (.cut .t 885 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x0001c0100003a6800001f4c0100003a48031a4c170a1c0e0100003a28000001f4000039b8ee110000039e81d0c01000039a80001e400003788ec73000003a88) (.cut .t 931 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x0000d70100003bf800100003be8bb000257001175a00257001175acb01a1d000003bd80001f400003ba8eb390e0100003b98000001f400003b58ee11000003b881d0b0100003b480001e01f51a0100003a680000d7500003a48fe25000003a88310bc3000003c08) (.cut .t 973 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x00001f4c0100003dc800100003da8bc01a0001c400003d88ee0100003d68000000d7500003ce8fe12000003d181e0c5d000003dd8) (.cut .t 991 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x0301a3001f4a7b0100003ec80001f0100003e98ea110b0000d70100003e88f00003e9801b1c0e01a0002570100003e380003d7500003e08fe20000003e482c0b7f000003ee8)
    (.cut .t 1000 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x00013701a00137001f4abc31a01c0100003ed80003570100003ea80000d75a8c19000003eb8250e4e0a) (unpack 100
    0x5002575a5002575a8b0100003f780000100003f58bbea110c00001f4c0100003f58110a01c190b0001d701a001d701a8c001d7001f4a01ceb22000003f5801c01b340e0000011731a0011731a8b01a15000003f28210c030100003f08b00003f1800100003ef8bc220b4c0e510a0100003ee8)))))))))))))) (unpack 100 0x0)) (.cut .t 722 (unpack 100 0x0) (.cut .d 0
    (.cut .t 1234 (.cut .b 0 (.cut .a 0 (unpack 100 0x0002f7001175a002f7001175acd0100002e1800100002d38bd31000002e38) (.cut .t 910 (.cut .t 824 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x00001a4d01000034b801d140000034d8) (unpack 100
    0x0001f01000038d8eb001000038d8001a4b110d01a0001f01000038b80001375a8d180000038c8240b01a000117500003868fb01000038580001f01a01d010000376814000003788200b0001b010000375801b010000373801b01000036e8280a01b300d0100003608))) (unpack 100 0x0))) (.cut .a 0 (unpack 100
    0x0000d70100003aa8000d7301a400003aa8120d001a01d7c0100003a8805100003a18bc0100003a0800017751a0017751a8c01000038f800100003888bc29000003918350d010000387800000d75a01d01000037980001f400003648ed250000037b8310c0100003638d1000003ab8) (.cut .t 1016 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x0301000045d80002f701000045a8fa120d0002f7002575a01afa01d150c01000045880001a0001f4a7dd000044f8170c01000044d80001c010000436801c110000043881d0d01000042b80001f7010000418805100003f98bd1c000004198280cc00000045e8) (.cut .t 1079 (unpack 100 0x0) (.cut .b 0 (.cut .t 1152 (.cut .c 0 (unpack 100
    0x00001f4b01b0100004588000177500004568fb010000455801b01000044e83c0000045980001f400004388eb) (unpack 100
    0x001d701000047f8001d73001375a8000047f8160b0001375a01bbd01000047d80001f7003b75a01a051000047a8bd1c0000047d8280b010000479803010000473801de00004748180b010000471800035701000045b80002575a8d0100004598230000045c82f0b)) (unpack 100 0x0)) (.cut .t 1136 (unpack 100 0x0) (.cut .c 0 (.cut .a 0 (unpack 100
    0x0301000047e80003b75000047c8fc01000047b801c290000047f8) (.cut .t 1190 (.cut .t 1160 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x03003575a3003575a8b0100004948000297500004918fb01000049083700000496801b) (unpack 100
    0x0001f4b001b01b01f01bdc0100004a580301a3001f4a7cd00004a58170b0100004a380003d701a003d7001f4abb01a0001f4a7b01a24000004a38300c0001c0100004a08e00004a1801c1b0b01000049e800031a4c0100004958110000049881d0b))) (unpack 100 0x0))) (.cut .a 0 (unpack 100
    0x0000100004a68bd00001d4f0100004a5811000004a6801d200c0100004a380001d400004988ec010000496856000004a88) (.cut .t 1200 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x00001b4d01b01f01b01a0001f4a7b01a0001d7500004be8fd01a00001d4f0100004bc8000137500004ba8fd220a270b0100004b98680a000001f4a7da00004b38140b) (.cut .a 0
    (unpack 100 0x000137001775a01c0100004c3800001f4c0100004c08110a160d00100004c0801dec0100004be84d000004c58) (.cut .t 1223 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x030100004cd800001f4c700004cb8110d01a0002b70100004c98001a4d150a1a0c41000004ce8) (unpack 100
    0x531a531a4c01b0100004d0800001f75a001f001f75abb0001f75a01bbc31a031a4b2b000004d08370d0100004cd80001f731a001f731a8b0100004cd805001175a5001175a8b01a001a4b1b000004cd8270d47000004cf8530c0100004ca8))))))))))))))) (unpack 100 0x0)) (.cut .t 1016 (unpack 100 0x0) (.cut .b 0 (.cut .a 0 (unpack 100
    0x0001d01000041b80001d400004188ee0100004168030100003fc801ee00003fd8180d440000041d8) (.cut .t 0 (.cut .t 1227 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x00001a4d0100004fe8000100004fa801de00004fb8180e0100004f8800000117500004cc8fe12000004d181e0d59000005018) (.cut .t 1318 (unpack 100 0x0) (.cut .c 0 (unpack 100
    0x00001b4e01b01f01a001a4b01b010000560800013701a01000055b8120000055d81e0b00035751a0035751a8b01b01000055881f0000055a800100005558bb380e01000055480001e400005508eb0100005488a50000056280003100005278bee000052e8180b) (.cut .a 0 (unpack 100 0x0003100005638bd01000056280001d4000055e8ee01000055b832000005668) (.cut .t
    1407 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x000001e4d7f01000058a80002f7500005888fd010000587800043751a01a0001f400005808ed1b000005838270e5a0000058b8) (.cut .t 1419 (unpack 100 0x0) (.cut .d 0 (unpack 100
    0x0001f70100005958001a4b00001b4f01a001a4b1000000592801b1f0d01a00013701000058e8031000058c8bd1c0000058f8280b67000005968) (unpack 100 0x00001e01d7fab01000059d8000001e4d7f01000059b8140000059c8200b0301a3001f4a7b001375a140a01b1c0d01000059880002970100005978000177500005958fd200000059882c0b01a)))))))))) (unpack 100
    0x0))) (.cut .a 0 (.cut .t 1512 (.cut .t 1326 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x00011701000056e80002975000056c8fd01000056b80001d01f01000056680001f7500005648fd220000056782e0e0100005638000000d75000052f8fe120000053681e0d880000056f8) (.cut .t 1414 (unpack 100 0x0) (.cut .c 0 (unpack 100
    0x050100005a580001f400005a18ec0100005a080001c01f001175a0001175a8c01000059c801c250000059e8310e01000059880001e4000058e8ec74000005a68) (.cut .t 1473 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x000001f400005cb8ed0100005ca80001d400005c58ee2b000005ce8) (unpack 100
    0x0035701a003570001e01d7faa110c0100005e6800001c4f01a01cda100d01a00001d4f0100005e2800100005df8bd1e0a230c0100005de80002b70100005dd80031a031a4c0100005d9814000005db8200d0002970100005d88f00005d9801d1c0c53000005de85f0e0100005d68))))))) (unpack 100 0x0)) (.cut .t 1712 (unpack 100 0x0) (.cut .a 0 (.cut .t 2033
    (.cut .b 0 (unpack 100 0x00001f4d01000071b801d0100007168000001d7500007098fd120000070e81e0e01000070880001e400006bd8ed5a0000071c8) (.cut .t 0 (unpack 100 0x0) (.cut .c 0 (unpack 100
    0x05002b75a01c0100007798000177500007738fc01000077280001f01c01a001175a0001175a8c01000076a80002f7500007648fc360000076d8420e01000076380001e400007518ec900000077b8) (.cut .t 1964 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x0001d701a0100007c18000117500007bd8fd0100007bc80001d01f01d001375a0100007b180001f400007ad8ed2b000007b38370e68000007c38) (.cut .t 2000 (unpack 100 0x0) (unpack 100
    0x001d70100007f08001d7001e01f01d001375a11000007f08210c0100007ee800001c01c01eaf01c51a004775a01c1d000007eb8290d01a00001f4d0100007e7803100007e18bd1e0a230c01a0001a01c0100007de80001c0100007d88e00007d98180d0001f01d0100007d6811000007d7801d200c510a560e))))))) (unpack 100 0x0)) (.cut .t 1896 (unpack 100 0x0) (.cut
    .b 0 (.cut .t 2152 (.cut .c 0 (.cut .a 0 (unpack 100 0x000437010000776801e12000007778) (unpack 100
    0x0500001b4e7faa5001e01f7aab01a0001f4a7b01a00100007e08bb0100007df800011701a0100007d6812000007d881e0b00531a4b01b0100007d1800100007cf8bb0100007ce82b000007d3803100007c78bb440e0100007c680001e400007be8eb0100007ae8cd000007e58)) (.cut .a 0 (unpack 100
    0x0301a0100007eb801d0100007e680001f01d0100007db80001f400007d68ed21000007dc82d0e0100007d5856000007ed8) (.cut .t 2083 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x00029751a01000083c801d01000083680501a010000829800100008248bd1b0000082b8270e4a0000083e8) (.cut .t 2111 (unpack 100 0x0) (.cut .d 0 (unpack 100
    0x00013751a0013751a8b01a001a4b010000852800017701000084f8f00008508190b0301000084d80001f75a8b01a180a01b200d010000848800000597500008408fd120000084681e0b92000008558) (unpack 100
    0x301a30001f4d7aab01b010000866800001e01f7d005375a110000086381d0b01a00501a4b5001e01f7aab01000085e80001775000085c8fb2e0000086083a0d01000085b800001e01f7d01000085880003d7500008528fd25000008598310b0100008518))))))) (unpack 100 0x0)) (.cut .t 2077 (unpack 100 0x0) (.cut .c 0 (.cut .t 2286 (.cut .a 0 (unpack 100
    0x0301000086380000d7500008618fc01000086080001f400008598ec01000085880001c01000084e801c110000085081d0e01000084680301000082f8001000081e8be18000008308240c93000008648) (.cut .t 2161 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x0003d701a31a01b01a01b0100008ae80002b701a0100008a3812000008a581e0b00011701a0011701a8b01000089d8051000089a8bb0100008998330000089f801b420e010000890803010000885800100008728be18000008868240bb8000008b48) (.cut .t 2206 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x030100008bd800001e4f7aac0100008bb80001e01f31aa00008b38140c0100008b1800001f4c01a0001f4a7c0100008a7801c20000008a982c0e73000008be8) (.cut .t 2237 (unpack 100 0x0) (.cut .d 0 (unpack 100
    0x030100008d783000d7001175ac00008d78160b0001175a01bbc0100008d58000001f4a7ca00008d38140b0100008d0800301a4b01b0100008cb800100008c88bb0100008c782b000008cd8370c0001c0100008c68e00008c8803100008be8bc250bc2000008d88) (.cut .t 2257 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x000001e4f7c0100008dd80002f75a8c0100008db828000008de80002b7500008d28fc) (unpack 100 0x00001e01f7cab0100008ed805000d75a5000d75a8c01a15000008ed8210b0000d70100008eb8f00008ec803100008ea8bb260c0100008e980002b70100008e8801c12000008e981e0b0100008e6800013701a01b0100008e0801b0100008dd822000008e282e0c))))))))))
    (unpack 100 0x0)) (.cut .t 2209 (unpack 100 0x0) (.cut .a 0 (.cut .t 2297 (.cut .b 0 (unpack 100 0x030100008bd801d0100008b6800001f4d0100008a8801d14000008a98200e3c000008be8) (.cut .t 2255 (unpack 100 0x0) (.cut .d 0 (unpack 100
    0x030100008e280001f01d7aac0100008e08050100008da80001d75a8c0100008d881f000008db82b0d03000d75a3000d75a8d0100008d681c000008d880001f400008d08ed380c8c000008e38) (unpack 100 0x30100008f880001e01f01daadc0100008f680001c400008f08ed01a050100008ec800100008e58bd18000008ed8240c01a)))) (unpack 100 0x0)) (.cut .t 2305
    (unpack 100 0x0) (.cut .b 0 (.cut .t 2389 (.cut .a 0 (unpack 100 0x0001000091f800001e4f700009188110d01000091780001d01d01f01d010000909801d1a0000090a8260e54000009208) (.cut .t 2339 (unpack 100 0x0) (.cut .d 0 (unpack 100
    0x00013731a0013731a8b01a01b01000093b800035701a0035701a8d120000093881e0b01a0001a001a4b51a051a4b01000093280001f4000092f8eb2d000009358390d01000092e800001f4d01000092b801d140000092c8200bb20000093e8) (unpack 100
    0x00117000d75a00117000d75acd00117000d75a00117000d75acd1a0b01a0301a301a4daadb01000095180301000094e8b000094f8150b0004f701a004f701a8b51a01b01a1b0000094c801b2a0d010000946800001175a001e01f001175aed010000941800001e4f7000093a8110d37000009438430b0100009398)))) (unpack 100 0x0)) (.cut .t 2355 (unpack 100 0x0) (.cut
    .a 0 (.cut .t 2401 (.cut .d 0 (unpack 100 0x00025701000094880003b75a8c01000094680001c01000093e8e00009408180d0301a301a4d01000093b8140000093d801d230c66000009498) (unpack 100
    0x001e01f01d01c010000960801c01000095e80001a001e01f01aac01a0001e01f7aac1f0000095882b0d01a0000d7010000953800001e4f7000094b8110d24000009548300c01a)) (unpack 100 0x0)) (.cut .t 2390 (unpack 100 0x0) (.cut .t 0 (.cut .d 0 (.cut .a 0 (unpack 100
    0x0501a01000096c80001f01a0001f4a7d100a150c01000096980001d7004775a001d7004775acc01a01c01000096182a000009658360d6b0000096e800001f4d01000095f80001f400009578ed210000096082d0c) (.cut .b 0 (unpack 100
    0x0002f701a002f70001f4d7aeb000d75a0000d75a8b01000096f80001f005375a0005375a8d150000096d8210b01000096b80301000096880001f4a7b010000966800100009638bb2b000009698370d0100009628a7000009728) (unpack 100
    0x0003d70100009768fb003d7001f70100009758001f73001d75a3001d75a8c01a15000009758250b0001d70100009738f0000974801b1c0c01a5b0000097680000d701000096f8051a4c15000009708210b900d01000096d8))) (unpack 100 0x0000001e01f7000096f8110d01000096e8200c250b)) (.cut .d 0 (unpack 100
    0x0351a351a4d351a351a4dac351a01d01cab000d75a0000d75a8b01a00031a4d031a031a4dab01a00001f4d7aab220a270c01000097a80501a01c700009798110b01d8300000980801c01b) (.cut .a 0 (unpack 100
    0x000297000d75a010000984800001775a001e01f001775aed180a1d0c010000981800001c4e001c01e7f31a031a4c01000097b80501a400009798ec330000097d83f0d84000009868000001e4f7d01dd00009788170c) (.cut .b 0 (unpack 100
    0x0301a30001b01b7e001b01b01eaf160a1b0d3001e01f7a01ddb01a01b01000098880000d701a000d70001e4f7aed18000009858240b010000983800001b4e001b01e7f01b0100009808051a4b01000097e80001000097a8b000097b8150b460a4b0dc30000098b8) (.cut .t 2438 (unpack 100 0x0) (.cut .c 0 (unpack 100
    0x00043701a003575a0003575a8b01a000357005975a00357005975acb01a0001e01f7000098a8110b320000098d83e0c01000098980001c400009888eb780a) (.cut .t 2446 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x03000001e4f7dacda01a00001d4e001d01e7f004375a0004375a8d210a260c3d000009928) (unpack 100
    0x0003d701a8d003d701a003d701a8d120c003d701a003d701a8d003d701a003d7001e01f7aed180c2e0b01a0000001e4f7dacda100b01a000001b4e7f001b01e01fad01a001a4b01a000117001d75acafb330000099683f0c0100009928))))))))))))))))))))))))))))))), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_19_2 : Covered 5 19 ⟨⟨8,0⟩,⟨5,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨25,25⟩,⟨279,2456⟩⟩ :=
  bisect .b 5 node_19_0 node_19_1

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_19_3 : Covered 5 19 ⟨⟨8,0⟩,⟨5,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨25,25⟩,⟨195,278⟩⟩ := by
  refine ⟨(unpack 100 0x0), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_19_4 : Covered 5 19 ⟨⟨8,0⟩,⟨5,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨25,25⟩,⟨195,2456⟩⟩ :=
  bisect .t 278 node_19_3 branch_19_2

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_19_5 : Covered 5 19 ⟨⟨7,7⟩,⟨5,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨25,25⟩,⟨195,2456⟩⟩ := by
  refine ⟨(.cut .t 371 (.cut .b 0 (unpack 100 0x00001d01d7e01f0100000f08000117001d75ac00000f08160d0100000ee80001f0100000db80001f4a7d0100000d9821000000dc82d0e0001e01e01f0100000d3814000000d4800100000c38be2d0d9d000000f18) (.cut .t 251 (unpack 100 0x0) (.cut .c 0 (unpack 100
    0x0001f731a001f731a8c01000012f8031000012c8bc01000012b800100001188bc00001c01c7f01a01c01000010e801c01000010b8270000011080001f400000fc8ec430e87000001318) (.cut .t 292 (unpack 100 0x0) (.cut .d 0 (unpack 100
    0x03001175a3001175a8c01a051000013f8bd01000013e80001d701000013c805100001398bd1c0a210c010000138800031a4d700001268110c70000001428) (unpack 100
    0x3000d75a01e001375a0001375a8c010000170800002575a0002575a8c120000016e81e0d01a0001d701a001d7001f4abe0100001698000137500001678fd300000016b83c0c010000166800051000014b8bde000014e8180c01000014a8)))))) (unpack 100 0x0)), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_19_6 : Covered 5 19 ⟨⟨7,0⟩,⟨5,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨25,25⟩,⟨195,2456⟩⟩ :=
  bisect .a 7 node_19_5 branch_19_4

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_19_7 : Covered 5 19 ⟨⟨7,0⟩,⟨5,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨25,25⟩,⟨57,194⟩⟩ := by
  refine ⟨(unpack 100 0x0), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_19_8 : Covered 5 19 ⟨⟨7,0⟩,⟨5,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨25,25⟩,⟨57,2456⟩⟩ :=
  bisect .t 194 node_19_7 branch_19_6

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_19_9 : Covered 5 19 ⟨⟨6,6⟩,⟨5,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨25,25⟩,⟨57,2456⟩⟩ := by
  refine ⟨(.cut .t 136 (.cut .t 102 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x0001f01d01000007180001000006c8b000006d8150e0000d701000006a8f000006b801e1c0d4a000000728) (unpack 100
    0x0301a301a4dac010000086803001175a0100000828120000008481e0c00001f4d01c010000080814000000818031000007d8bc2d0e01000007c8000001f0100000798e000007a8180c050100000778b0000078800100000758bc220e430000007e84f0d0100000748))) (unpack 100 0x0)), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_19_10 : Covered 5 19 ⟨⟨6,0⟩,⟨5,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨25,25⟩,⟨57,2456⟩⟩ :=
  bisect .a 6 node_19_9 branch_19_8

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_19_11 : Covered 5 19 ⟨⟨6,0⟩,⟨4,4⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨25,25⟩,⟨57,2456⟩⟩ := by
  refine ⟨(.cut .a 0 (unpack 100 0x03010000044800000d75a8abe0000d750000041801e120d010000040838000000458) (.cut .t 131 (.cut .t 91 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0001f01d000d75a0100000638001a4e001000005e801eed2e000000658) (.cut .t 105 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x00030100000708b00000718150e0001f01000006e8ea0001f4000006a8ee210d3f000000768) (.cut .t 112 (unpack 100 0x0) (.cut .c 0 (unpack 100 0x00001f4b01b010000078800100000768bb00013701a00137001f4abb01a180a01b200e450a) (unpack 100
    0x0011701a00117001f4abb001170001e4b01faa01b140d01a000001d4e7f01dda100b01a01b01000007e800001f4b001b01f01bad01000007b800001d4f01a001a4d100000007b81c0b01a05100000788bb4d0000007c8590e0100000778))))))) (unpack 100 0x0))), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_19_12 : Covered 5 19 ⟨⟨6,0⟩,⟨4,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨25,25⟩,⟨57,2456⟩⟩ :=
  bisect .b 4 node_19_11 branch_19_10

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_19_13 : Covered 5 19 ⟨⟨6,0⟩,⟨4,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨26,26⟩,⟨57,2456⟩⟩ := by
  refine ⟨(.cut .b 0 (.cut .a 0 (unpack 100 0x0001a0001f4a7e01000003c8000000d731a8000003a8120e170a1c0d370000003e8) (.cut .t 109 (.cut .t 80 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0000001d4f0100000538110000005481d0e0001a40000052801e110d37000000568) (.cut .t 91 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x0000d7010000063800100000608be001000005e801eed2c000000648) (unpack 100
    0x0001b4f001e01f7b001b01b01e01b01f01b130d51a01b01000006b8000001e4f7da00000698140b010000068800011701a001170001f4d7aeb01a0001d4a7b24000000688300e010000065800010000065800100000658bb01b01000006380301a301a4b001375a0001375a8b1b0a200e490a4e0d01000005f8))))) (unpack 100 0x0))) (.cut .a 0 (unpack 100
    0x000001f4d7c01000006f8001000006d8bc0501000006b8ba01c110e010000068800001f4c010000068800100000668bc0001c0100000658e000006680001f400000638ec280e4a0a4f0d0100000628000001f01d01000005d8110000005e81d0e001000005b801eed320000006083e0c0100000588e9000000708) (.cut .t 511 (.cut .t 150 (unpack 100 0x0) (.cut .a 0 (.cut
    .t 235 (.cut .b 0 (unpack 100 0x0001d0100000ae80001a0001f4a7d0100000a3817000000a58230e00001e4f01000009e8110000009f801e200d59000000af8) (.cut .t 182 (unpack 100 0x0) (.cut .c 0 (unpack 100 0x0001370100000ce800001e4f7aac0100000cc8000100000c28b00000c38150c0301a01c0100000be811000000c0801c200e62000000cf8) (.cut
    .t 201 (unpack 100 0x0) (.cut .d 0 (unpack 100 0x00001f01a7c01d0100000d68050100000d58001a4d11000000d681d0c0100000d3842000000d88003001f4a7da00000cb8140c) (unpack 100
    0x00001d01c7eaf01a00001e4f7aac01a000001c01c01c01cde100f01c180a1d0d01a0000d751a01dbaec0100000e68000001d4e7f0100000db80001e01f01aa00000db8140d0100000d9836000000dc8420c)))))) (unpack 100 0x0)) (.cut .t 195 (unpack 100 0x0) (.cut .b 0 (.cut .t 294 (.cut .a 0 (unpack 100
    0x000117001d75a01d0100000ee80001a0001f4a7dd00000dc8170e0100000da80000d731a0100000d1801e15000000d38210d63000000f08) (.cut .t 216 (unpack 100 0x0) (.cut .c 0 (unpack 100
    0x00017701a0017701a8b01a00001e4f7aab01a0000d7500000f68fb0100000f5800001e4f0100000eb811000000ec81d0b00001b4f01b0100000e58001a4b01a03100000e18bb0100000e0834000000e6801b430ea7000000fb8) (.cut .t 246 (unpack 100 0x0) (.cut .d 0 (unpack 100
    0x0000017701a800001078120b001a01b7d01000010580301000010280001f4a7d14000001038200b01000010080001d400000f88eb68000001088) (unpack 100
    0x00001d4f001d01f7b100e31a031a4b0100001248000100001228baeb000001b4f7e01a00001f4e7aab01a1c0a01b240d01a00001d7001f01e51aa000011d8180d1d0000011e8290b01000011b80000d7010000110800001f4e7aad1b000001118270b01000010e8)))))) (unpack 100 0x0)) (.cut .t 252 (unpack 100 0x0) (.cut .t 0 (.cut .a 0 (.cut .c 0 (unpack 100
    0x00011751a0011751a8c01000012d801c010000129800100001168bc00001f4c01000010f80001375000010c8fc01000010b82c0000011080000d7500000fd8fc490e830000012f8) (unpack 100
    0x00001d701000014b801d01000014881c0000014c8280c000001d4c7f31a01c01000014180051a051a4caadd01a0001d01f01000013d80001f4000013a8ed210a260c01000013986000000143805010000127801de00001288180c880e0100001258)) (unpack 100
    0x0000001770100001448f00001458190b1e0c0001f73010000150830100001508bb01b01000014e825000001518350c0301000014d8b000014e800100001488bc220b01000014780001d701a01c01000013b801c0100001368220000013d82e0b0001b010000136801b01000013081b0a01b230cc30e01aed0d)) (.cut .a 0 (unpack 100
    0x0001d01f01c31a031a4e01a00001d01f7eaadc01000016d80001d701000016a80001775a8c190000016b8250d010000168803001375a3001375a8e010000166803100001648bd29000001688350c010000163801c01eab00000170801d) (.cut .c 0 (.cut .t 395 (.cut .d 0 (unpack 100
    0x000001b4f7c0001c4f001f4cdb01000015780001f01c01aa00001578140b001a001a4bac01a00001f4c01000015480001375a8c1b0a200b01c01b7400000158801b01c) (.cut .b 0 (unpack 100 0x0501a5001f01e7aab01a01b01000015e800001f4e0100001578110000015881d0b4100000162801b) (.cut .a 0 (unpack 100
    0x0000117000d75acc01000016480001e4000015f8ec01000015e833000001668) (.cut .t 373 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x00001f4c001c01f01cae01000017d80001e4a7c01000017b8000177500001768fc410000017e8) (.cut .t 381 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x000001b01b7f01bde51a051a4b01a0001e4000017e8eb2c000001818) (unpack 100 0x0001c4b01c01b01f01c0001f4c7a0001f01c7aab00001c4b01b01c01b01f01c160a01b1e0e31a031a4b01a0000000d75a8bbe001f000d75a01eeb1e0a230c010000186803010000185830001f75a0001f75a8e120000018581e0c2d000001868390b0100001838)))))))) (unpack 100 0x0))
    (.cut .t 344 (unpack 100 0x0) (.cut .t 0 (.cut .d 0 (.cut .b 0 (unpack 100 0x00001f4b01a00001d4f7aab01000017c8001a4b0000d70100001788fa000177500001768fb230d01000017580001d400001718eb01000016e8710000017e800001d4f01000015b801d140000015c8200b) (unpack 100
    0x00001b0100001988ed110c00001d70100001988051a4c01000019681f0000019982b0d030100001948ba000137500001908fd1f0c530b01000018f800001d4f001d01f7c01a01a00001d4f7aac01a0001c4000017e8ed01000017d803010000179801de000017a8180c010000176865000001838710b)) (unpack 100
    0x0000013701a001370001d4f7aee01000018e800001a4e7000018b8110d0100001898410000019084d0b520c)) (.cut .d 0 (.cut .b 0 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0) (.cut .t 430 (.cut .a 0 (unpack 100 0x0001000019d80001f01d31aa000019d8140c01d260000019e801c) (.cut .b 0 (unpack 100
    0x0501a50001f4d7aab01a00001f4d7aab0100001a08001000019e8bb0001b01000019d8031a4b140000019e801b230d5d000001a38) (.cut .t 416 (unpack 100 0x0) (.cut .c 0 (unpack 100 0x00025731a0025731a8b01a001a4b01a0001b0100001a580001375a8b18000001a68240c0100001a380501a01a01ca00001a38140b68000001a88) (unpack 100
    0x0001b4c01b01f01d01c01b000001c4f7d001f01d7c130b180a01a3100001ab803100001ab8bb0100001aa80301a301a4b01a001a4b130a180c0100001a8800025731a01cb00001a88150b0100001a68))))) (unpack 100 0x0)))) (.cut .b 0 (.cut .a 0 (unpack 100 0x0) (.cut .t 446 (.cut .a 0 (unpack 100
    0x00001f01d01aae0100001ab800025731a0025731a8e12000001a881e0d0100001a6843000001ad8) (unpack 100
    0x300001f4d7baa30001b4f001b01f7d01b130a180e000001f4d7baeda01a00001f01d51aaeda100b0100001b980000d7001175a000d7001175ace0100001b6824000001b88300b0000d7001175a01b01e001f75a0001f75a8b0100001b582d000001b8800100001b18bb460d0100001b08)) (unpack 100 0x0))) (.cut .a 0 (unpack 100
    0x00001d4c01c01f01d0001f4d7a0001f01d7aac01e000001f4d7caeda01a03100001c18bc0100001c08030100001bd80001f01a001a4eda100c1f000001be82b0d0100001ba80000d70100001b7800017731a0017731a8e12000001b381e0d31000001b883d0c0100001b18d5000001c58) (.cut .t 469 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x050100001e880001f75a8c0100001e680301a3001f4a7c000d75a0000d75a8e01a00031a4e7aac2d0a320d0100001de80001f01d01a01e0100001db8000297500001d68fd28000001dd8340c970a) (.cut .t 481 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x0051a001d51a7b001b01f01d51a01b100e001175a0001175a8b0100001ed8050100001e88b00001e98150b0501a50001f4b7aae001f75a01b0100001e6824000001e980001e400001e28eb400d990a) (.cut .t 492 (unpack 100 0x0) (.cut .t 0 (unpack 100
    0x00001a0001d4a7edc0100001f381a0b00001f01a7c00001c4f7a01cde0100001f38230b001b01f01a01b01a00001f4b7aae01a00001f4e700001f18110b340c01a00051a4c051a01c7e01a000117002b75a00117002b75ace1a0a1f0c360a3b0ba20d) (.cut .c 0 (unpack 100 0x000001b4c01baf01c01b31a031a4e01b01c22000001f7801b) (.cut .a 0 (unpack 100
    0x0001f701a001f7001d4abc001f70001d4c01c01f01d100a01c1c0e31a01c3b000001f88) (.cut .t 504 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x00001f4b001b01f01bad51a051a4b01a0501a5001d4a7bd00001fb8170e3100001f9803100001f98bb51000001fc8) (unpack 100
    0x00137000001f4d7cabda0013700001f4b7d00001d4b01baf001f4b01d160c001c01f01d01cdb330a3c0e001775a01a00017701a001770001e01f7daa110c51a00177001c01f01d01c51a10000001fc8200e44000001fd8500b0100001fa8)))))))))))))))))))))))) (unpack 100 0x0)))), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_19_14 : Covered 5 19 ⟨⟨6,0⟩,⟨4,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨25,26⟩,⟨57,2456⟩⟩ :=
  bisect .s 25 branch_19_12 node_19_13

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_19_15 : Covered 5 19 ⟨⟨6,0⟩,⟨4,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨25,26⟩,⟨36,56⟩⟩ := by
  refine ⟨(unpack 100 0x0), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_19_16 : Covered 5 19 ⟨⟨6,0⟩,⟨4,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨25,26⟩,⟨36,2456⟩⟩ :=
  bisect .t 56 node_19_15 branch_19_14

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_19_17 : Covered 5 19 ⟨⟨6,0⟩,⟨4,0⟩,⟨2,2⟩,⟨2,0⟩,⟨2,0⟩,⟨25,26⟩,⟨36,2456⟩⟩ := by
  refine ⟨(.cut .t 88 (.cut .s 0 (.cut .b 0 (unpack 100 0x00010000034800001b4f01b010000033814000000348200e0001a4a01eab01a0001e4000002f8eb01000002e85800000035800100000268bb) (.cut .a 0 (unpack 100 0x00301a4c301a3001f4a7cde01000003480001f51a051a4ed00000328170c010000030845000000368) (.cut .t 64 (unpack 100 0x0) (.cut .a 0
    (unpack 100 0x000001a400000478ec001a01c7e01000004580000d7500000418fc35000000488) (.cut .t 70 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x000001e4b01baf01b01000004d8031a4b01a0001a001f01a7b01b100a150e01000004980001f01000004880001f4a7e17000000498230b6d0a) (.cut .t 77 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x0000100000508bc0000d701a8a0001f4000004e8ec1b0e2d000000518) (unpack 100
    0x0001b4c01b01f31a031a4c031a01c7b01000005680001170100000558f00000568190b00011751a01ab0000056801b180c01000005380500001b4f7caa5001f01c7aab01000005380001f01c0001f4c7a01a130000005381f0b00001b4f01b01ada01b130c5d000000558690e0100000508))))))))) (.cut .b 0 (unpack 100
    0x0501a50001f4b7aae01a0001e4a7b01a0001e4000002c8eb01000002b8390000003180001f01a0001f4a7e100000002581c0b) (.cut .a 0 (unpack 100 0x050100000308001000002e8bc01000002d822000000318) (.cut .t 77 (.cut .t 57 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x0000d70100000408000d70100000408fc000d7001f01a70000040801c180e01000003e8000000d75a8eb000003b8150c5f000000418) (.cut .t 64 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x0301a3001f4a7b01000004380501000004285001f000d75ab00000428150b24000000438300e0000d750000041801e120b61000000458) (.cut .t 69 (unpack 100 0x0)
    (unpack 100 0x0011731a0011731a8b01a001a4b00001f4b7a01bdc00001c01c7b01f01c01b130a01b01c1e0e0000100000498bbec00001b4f7c001f01c7b010000049800001f4c01aa00000498140b0001f01b01aa00000498001a4b1a0c530e680a0100000478000001f01a700000478110c001a01c7e1f0000004882b0b)))))) (unpack 100 0x0))))) (unpack 100 0x0)), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_19_18 : Covered 5 19 ⟨⟨6,0⟩,⟨4,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨25,26⟩,⟨36,2456⟩⟩ :=
  bisect .c 2 node_19_17 branch_19_16

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_19_19 : Covered 5 19 ⟨⟨6,0⟩,⟨4,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨25,26⟩,⟨31,35⟩⟩ := by
  refine ⟨(unpack 100 0x0), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_19_20 : Covered 5 19 ⟨⟨6,0⟩,⟨4,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨25,26⟩,⟨31,2456⟩⟩ :=
  bisect .t 35 node_19_19 branch_19_18

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_19_21 : Covered 5 19 ⟨⟨6,0⟩,⟨4,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨25,26⟩,⟨2457,0⟩⟩ := by
  refine ⟨(unpack 100 0x0), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_19_22 : Covered 5 19 ⟨⟨6,0⟩,⟨4,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨25,26⟩,⟨31,0⟩⟩ :=
  bisect .t 2456 branch_19_20 node_19_21

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_19_23 : Covered 5 19 ⟨⟨6,0⟩,⟨4,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨24,24⟩,⟨31,0⟩⟩ := by
  refine ⟨(unpack 100 0x2), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_19_24 : Covered 5 19 ⟨⟨6,0⟩,⟨4,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨24,26⟩,⟨31,0⟩⟩ :=
  bisect .s 24 node_19_23 branch_19_22

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_19_25 : Covered 5 19 ⟨⟨5,5⟩,⟨4,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨24,26⟩,⟨31,0⟩⟩ := by
  refine ⟨(.cut .s 0 (unpack 100 0x2) (.cut .t 47 (.cut .c 0 (unpack 100 0x0) (.cut .s 0 (unpack 100 0x001c01f01c01a00001f4c7aae0001c4a01ead000d75a01a0001f01a001a4e31a0001f31a01ea000002b8140d280a2d0c01000002980301a3001f4a7e3001f4a01ead0100000218230000002382f0c) (unpack 100
    0x0001d01c01f01c01a000001d4c7f01cda100e01d0301a4e301a301a4ead130a01000002880001d01f01e01a00001f4e7aad190a1e0c0100000278740000002c800531a4d700000208110c))) (unpack 100 0x0))), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_19_26 : Covered 5 19 ⟨⟨5,0⟩,⟨4,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨24,26⟩,⟨31,0⟩⟩ :=
  bisect .a 5 node_19_25 branch_19_24

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_19_27 : Covered 5 19 ⟨⟨5,0⟩,⟨4,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨24,26⟩,⟨15,30⟩⟩ := by
  refine ⟨(unpack 100 0x000001a0001e4a7c01000001b8170000001d801100000188bc0001f01e7c01000001d801100000188bc2109550d1100000178219670b), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_19_28 : Covered 5 19 ⟨⟨5,0⟩,⟨4,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨24,26⟩,⟨15,0⟩⟩ :=
  bisect .t 30 node_19_27 branch_19_26

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_19_29 : Covered 5 19 ⟨⟨5,0⟩,⟨4,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨22,23⟩,⟨15,0⟩⟩ := by
  refine ⟨(.cut .t 0 (unpack 100 0x000001000001b8bced01000001a8001000001d8b9280b) (.cut .a 0 (.cut .s 0 (.cut .t 69 (.cut .c 0 (unpack 100 0x0501000002585001a001a4ea00000258140c01000002382d00000026801c) (.cut .b 0 (unpack 100 0x0001000002d80000d701a8000002d8120e0000d701a8000002d801e150d01000002b8440000002e8) (unpack 100
    0x301a01c010000043800001d01d7c01f000d75a0000d75a8c01a210000004282d0e0001c01f000d75a01c01a1400000042800001c4f01a01cd00000408170e3b0d01000003e8000001f01000003c8e000003d8180e0001f01000003c8e000003d80000d75000003a8fe290d4a0000003e8560c0100000398))) (unpack 100 0x0)) (.cut .t 56 (.cut .c 0 (unpack 100
    0x00001f4c01e0100000218001a4c1a00000022801c) (unpack 100 0x000001e4d01d01e01d100f51a180c051a01c7e01a00301a301a4caeda100d01a0001d01f01a01a00001d4f7aae01a0001f0100000328051a4e14000000338200d400000003584c0c01000003080001a0001f4a7e0001f4a01ead0100000268230000002882f0c)) (unpack 100 0x0))) (.cut .s 0 (.cut .t 0
    (unpack 100 0x000000100000348001a4e01000003281b000000358270b2c0c310d) (.cut .c 0 (.cut .b 0 (unpack 100 0x000001e4b7f01a001a4b01a001a4b010000050803000d75a01b01b01000004e818000000508240e001a0001f4000004b8ee140b01000004a800010000045805100000438be01a1b000000468270b9b00000053801b) (.cut .a 0 (unpack 100
    0x000117010000055801c010000053800001f4c31a031a4c100000005181c0e01000004f80301000004b801ee000004c8180c01a65000000568) (.cut .t 210 (.cut .t 110 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x0000d7001775a000d7001775acc01000008c801c0100000888000011701a8c010000081801c18000000838240e01000007e80001f010000075801e110000007681d0c840000008e8) (.cut .t 133 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x00001e4b001b01b01e01bdf01b0100000a080001f4a7b01000009e8051000009b8bb01000009a800001b4f01b01000009380001375a8b01a01b01000008e82e0000009483a0e0001e01f31a01000008e81400000090801e230bb2000000a18) (.cut .t 157 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x0301a01c0100000b380501a400000ad8ec0100000ab800001f4c0100000a48001a4c0100000a2801c24000000a58300e5f000000b58) (.cut .t 170 (unpack 100 0x0) (.cut .d 0 (.cut .t 189 (.cut .b 0 (unpack 100 0x0001f01b51a001775a0001775a8b01b0100000b08280a00100000ab8bb) (unpack 100
    0x0001c01b7f001c01c01fab01c31a001375a0001375a8b01a00001f4b001175a0001175a8b180a1d0c0100000b8800011701a00117001f4abc15000000b98210b0100000b780001f01c0100000b3801c0100000b181e000000b482a0b)) (unpack 100 0x0)) (unpack 100
    0x301a30001c4f001c01f7e01c130a180b01a05001375a01bbaec01a000001f01e000d75ae00000cd8180c1d0a220b0100000cb800001e4f31a031a4c01a0001e01f7aac0100000c5829000000c88350b00001e01f7b0100000c5800100000c38bb0100000c282b0a00100000bd8bb3d0c01a))))))))) (unpack 100 0x0)))) (.cut .b 0 (.cut .a 0 (unpack 100
    0x00000100000758baee000100000758ba01e110d01000006e8300a) (.cut .t 992 (.cut .t 224 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x00011701000012e8031000012c8bd01000012b800001a4d0100001008110000010381d0e000100001008b0000101803100000e18be220d6d0000012f8) (.cut .t 344 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x0000d7001d75a000d7001d75acd01a0001f01d700002328110e01000023180001f01000022a801e110000022b81d0d01000022880001d0100001a88e00001ae8180e0001e0100001a88e00001a9801e1b0da2000002358) (.cut .t 417 (unpack 100 0x0) (.cut .c 0 (.cut .t 631 (.cut .d 0 (unpack 100
    0x030100001d3801b0100001d1800100001ce8bb0100001cd801b0100001c1801b3f000001d48) (unpack 100
    0x00177001175a00177001175acb0100002758030001f4b7a000d75a0000d75a8b01a1e0000027582a0e001a01e7b01000027080000d701000026b803100002698be1c0000026c8280b010000268800001a4e700002568110b01000025480000d701000021f80001375a8e19000002208250b01000021d8)) (unpack 100 0x0)) (.cut .t 542 (unpack 100 0x0) (.cut .d 0 (.cut
    .t 640 (unpack 100 0x00301a4b7d301a3001f4a7ddb01a00001f4d7000027d8110b01000027c80001170100002758f00002768190b0301a01b010000273801b01000027081e00000275801b2d0d010000269800002b75a0002b75a8d01000025e801d1f0000026082b0b01000025580001f01d010000226801d14000002278200b) (unpack 100 0x0)) (.cut .t 768 (unpack 100
    0x0) (.cut .a 0 (unpack 100 0x0001a01d01000031680001d01f01a0001f4a7d130000031481f0e01000031280001e01f010000305800100003018be1e0000030682a0d6c000003188) (.cut .t 885 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x00001e4d01f002f75a001775a0001775a8d0100003908003001f4a7da000038d8140e01000038b80001e400003798ed5e000003938) (.cut .t 931 (unpack 100 0x0) (.cut .c 0 (unpack 100
    0x00001b4e01b01f01b001775a01b01a0000d7500003c08fb0100003bf8000257001175a01b01a01b15000003bd8210e0100003b980000100003b48bee00003b98180b01a86000003c380001f0100003a8801e11000003a981d0b) (.cut .a 0 (unpack 100 0x030100003c48001a4d0100003c280001d400003be8ee0100003bd835000003c58) (unpack 100
    0x003d701a01b002f75a0002f75a8d01a000001e4d7f0100003dc8031a4d1a0a1f0b01a00001d4b01f01b01b0100003d880001f01b31a01bd00003d88170d01a00001d7000d75acdfa120b4e000003d985a0e0100003d480001d70100003d580001d400003d08ee1f000003d682b0b0100003ce8)))))))))))))))) (unpack 100 0x0))) (.cut .a 0 (.cut .t 1496 (.cut .t 308
    (unpack 100 0x0) (.cut .b 0 (unpack 100 0x0031a031a4e0100001d7800001175a01eb00001d38150d0100001d1800011701a010000176801d01000017381f0000017882b0e0531a531a4e010000172814000001748000137500001358fe310d9b000001d98) (.cut .t 479 (unpack 100 0x0) (.cut .c 0 (.cut .t 803 (.cut .d 0 (unpack 100
    0x0001a0001f4a7c01000022b80001f7500002298fc010000228801c01000021b80001f400001e08ec4f0000022d8) (unpack 100
    0x000177001e01f7aec010000321800001f4c01c01000031e8140000031f8200e0001d701000031b8f000031c801e1c0c01000031880002b70100002ff80002f7500002fc8fe200000030082c0c0100002fb80001f701000028c800100002898be1c0000028d8280c0100002888)) (unpack 100 0x0)) (.cut .t 649 (unpack 100 0x0) (.cut .d 0 (.cut .t 820 (.cut .b 0
    (unpack 100 0x000137010000296801d12000002978) (unpack 100 0x001170100003338001173002575a800003338160d010000331800025701a00257001f4abd150a1a0c010000330805001175a5001175a8d120000032c81e0c01000032a800001f4c01a01c01000031e801c1a000003208260d01000031880301000030d8000137500002fd8fd1c0000030e8280c0100002fc8))
    (unpack 100 0x0)) (.cut .t 1006 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x0001f01000041580001e01f7aad0100004138000011701a8db000040e8150e01000040c80001e01f0100003f5801e14000003f68200d6b000004168) (.cut .t 1310 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x00010000560801d01000055e800000137500005528fd120000055581e0e01000055180501000052980001f4000051f8ee1b0000052a8270d6f000005618) (.cut .t 1395 (unpack 100 0x0) (.cut .c 0 (unpack 100
    0x00029731a01c0100005968000357500005938fc0100005928000117000d75a00117000d75acc01000058880001f400005868ec340000058a8400e01a0001e400005808ec87000005988) (.cut .t 1453 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x00001e4d001e01d7f0100005be80001e01f700005bc8110d0100005bb800031a4d700005b08110e4e000005bf8) (unpack
    100 0x0001f7004775acc0100005d6805001d75a5001d75a8c0100005d381c000005d58280d030100005d28ba00100005d08bd1b0c0100005cf80001c0100005c880001770100005c58f00005c68190d0001d70100005c48f00005c5800100005c18bd260c55000005c98610e0100005c08))))))))))))))) (unpack 100 0x0)) (unpack 100 0x0))))) (.cut .t 0 (unpack 100
    0x000001f01000003d801e110c01000003b8200b0001e01000003d8eb0301a3001f4a7ed00000398170b010000037800000d701a8e01000002b8150000002d8210b5b0c840d) (.cut .c 0 (.cut .b 0 (unpack 100 0x0000d70100000408000d70100000408fb000d70001f4b01aa0000040801b1b0e01b01b4500000041801b) (.cut .a 0 (unpack 100
    0x005001f4a7c01000004180000d70100000408000d70100000408fc200000004182c0e01c47000000438) (.cut .t 127 (.cut .t 81 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0301000006180001375a8c01000005f800001f4c01000005d801c140a190e01000005b80000100000528bee00000568180c62000000628) (.cut .t 94 (unpack 100 0x0) (.cut .b 0
    (unpack 100 0x0000d701000006a8000d70001e4f01aa000006a8180b01b010000068800010000065800100000658bb01b010000063825000000668310e000100000628b0000063801e180b890000006b8) (.cut .t 105 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x00013701a0013701a8c01a01c01000007080301000006d80001f4000006a8ec1b0a200e46000000748)
    (.cut .t 112 (unpack 100 0x0) (.cut .d 0 (unpack 100 0x0501a5001f01b7aac01b01000007680001c01f001375a01c01000007381b000000758270b00013701a00137001f4abb01a180a01b200c6c000000788) (unpack 100
    0x00001e4b7c0001b01c01bae01b01c130f01b51a051a4c051a01c7b01000007d80001a0001f4a7c0100000798170000007b8230b00001b01b7e01b01f01a0001f4a7b01a001a4b01a280000007b80001e01f700000778110b490c0100000768))))))))) (unpack 100 0x0)))) (.cut .b 0 (.cut .a 0 (unpack 100
    0x0351a0100000598001a4e001a0001f400000538ee140d0100000528360000005b8) (.cut .t 244 (.cut .t 134 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0001d01000009b80001f01d0100000908110000009181d0e0301000008e8b000008f801e180d4b0000009c8) (.cut .t 168 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x0001e01f0100000cd80000d75a8d0100000cb800013701a01d0100000b9815000000bb8210e0001e01f000d75a0100000b6818000000b8801e270d75000000ce8) (.cut .t 184 (unpack 100 0x0) (.cut .c 0 (unpack 100
    0x050100000d5850011701a800000d58120b01a01b0100000d1800100000ca8bb0100000c980001b0100000c0801b0100000be801b1e000000c182a0e76000000d68) (.cut .t 205 (unpack 100 0x0) (.cut .d 0 (unpack 100 0x00001b4d01b01f01b0100000d98001a4b001a0001f4a7bdd01a05100000d68bb0100000d5800001f4d700000ce8110b5e000000da8) (unpack 100
    0x351a01a0001d01f01e01ada100b000001f4e7ba00000f1801b170d01a000137500000ee8fb0100000ed80001f01e0100000e580001f01e7aad1d000000e68290b0100000e38))))))))) (unpack 100 0x0))) (.cut .a 0 (.cut .t 265 (.cut .t 159 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x0301a01d0100000be800001d4f01a01d0100000ae817000000b08230e050100000ac8b00000ad80001f400000a08ee250d61000000c08) (.cut .t 195 (unpack 100 0x0) (.cut .c 0 (unpack 100 0x000100000e5801c0100000e3800100000d88bc0100000d7805001375a5001375a8c01a01c0100000cd801c25000000d08310e64000000e68) (.cut .t 219 (unpack 100
    0x0) (.cut .d 0 (unpack 100 0x00001c4d01c01f01a001a4c01a0001c01c01f01c01a100a150d0100000e8800000d751a8db00000e88150c0100000e680001a01d700000dd8110c74000000ec8) (unpack 100
    0x0001f01e7c010000108800001c4f001c01f7e001775a0001775a8c210000010882d0d01a000001d4f7e01000010580001f01e7aad200a250c01000010380001d01f01e000d75a01d14000000f78200c0100000f58))))))) (unpack 100 0x0)) (.cut .t 0 (unpack 100 0x0) (.cut .t 0 (unpack 100 0x0) (.cut .a 0 (.cut .t 0 (unpack 100 0x0) (.cut .b 0 (.cut
    .t 1613 (.cut .c 0 (unpack 100 0x00001e4f010000343801e0100003408000100002548b00002558150e37000003448) (unpack 100 0x0017701000064c801d01000064880301000063e80001f75000063b8fd1c0000063f8280e01000063a8000497010000600801e120000060181e0d0100005f580031a031a4d01000038c801d170000038e8230e0100003758)) (unpack 100
    0x0)) (unpack 100 0x000001e0100059e8801e01000501981b00005a088270c01a0004370100010ad801c0100010a6801c010001085801c010000fe6801c010000d638051000077b8bc01000077a85a000010ae8660e990d01a))) (unpack 100 0x00000010001a068beed110b01a190c01a))))))))))), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_19_30 : Covered 5 19 ⟨⟨5,0⟩,⟨4,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨22,26⟩,⟨15,0⟩⟩ :=
  bisect .s 23 node_19_29 branch_19_28

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_19_31 : Covered 5 19 ⟨⟨5,0⟩,⟨3,3⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨22,26⟩,⟨15,0⟩⟩ := by
  refine ⟨(.cut .s 0 (.cut .t 32 (.cut .a 0 (unpack 100 0x0110000011801100000138b9) (.cut .s 0 (unpack 100 0x00531a4e7d0531a4e531a531a4ead130b01a000001f4e7daadb01000001d800001f01e7d01f01e0001f4e7a0001f01e7aad250000001b8310b01000001980301a30001f4e7aab01b1100000168011a4b230a280d1100000138) (unpack 100
    0x000001e01d7baf001b01b01fae01d01a00001e4d7aab01a01000001b80001f01e01d01ada100b01a03100000188bb11a01100000168bd1100000128760000001e8))) (unpack 100 0x0)) (unpack 100
    0x0001100000198001f01e00001b4f7eaa00001b01b7f001b01b01fae160a1b0d0001f01e7a01ddb11a011a4b11a01b11000001685a09011a01100000158b9110d1100000108880000001b821901100000108219eba70000001d8)), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_19_32 : Covered 5 19 ⟨⟨5,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨22,26⟩,⟨15,0⟩⟩ :=
  bisect .b 3 node_19_31 branch_19_30

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_19_33 : Covered 5 19 ⟨⟨5,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨22,26⟩,⟨7,14⟩⟩ := by
  refine ⟨(unpack 100 0x1), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_19_34 : Covered 5 19 ⟨⟨5,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨22,26⟩,⟨7,0⟩⟩ :=
  bisect .t 14 node_19_33 branch_19_32

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_19_35 : Covered 5 19 ⟨⟨4,4⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨22,26⟩,⟨7,0⟩⟩ := by
  refine ⟨(unpack 100 0x01100000118), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_19_36 : Covered 5 19 ⟨⟨4,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨22,26⟩,⟨7,0⟩⟩ :=
  bisect .a 4 node_19_35 branch_19_34

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_19_37 : Covered 5 19 ⟨⟨4,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨18,21⟩,⟨7,0⟩⟩ := by
  refine ⟨(.cut .a 0 (unpack 100 0x001100000138011000000f8bd0311a11a110000011801100000118bc11a21000000148011a4d001c01d01f01e31a031a4c010000013801100000118bc11a011a4d36096d0911000000d8011000000b8bca0000000158) (.cut .t 0 (unpack 100 0x1) (.cut .b 0 (.cut .s 0 (.cut .t 45 (.cut .a 0 (unpack 100
    0x000001f4d7e0100000158011a4d0011a4d79230a) (.cut .t 0 (unpack 100 0x0) (.cut .s 0 (.cut .c 0 (unpack 100 0x00001b4f01a001a4e001a0001f4a7edb01a0001f01e01aaadb01a00100000188bb410a) (unpack 100
    0x000d701a000d701a8b01a001a4d00001f4b7a01dde001a01d01eab00301a4d7e0301a4d301a01d7e100b1e0a010000028800001f01a7d001a01d7e130000002881f0b01a00001f01d7ea00000218140b0100000208)) (.cut .c 0 (unpack 100 0x0001b01f01a0001b01f7aae0001f4a01eab01a0001e4000001a8eb01a030001f4e7aa00000188140b500000001d8) (unpack 100
    0x0001d0100000288000001b4f01b01add100000002881c0e00001f01a7da000002880001d01f01a01dd00000288170e2f0b01a00501a4d501a5001f4a7dde160a1b0b010000024800531a4d531a531a4dae130000002081f0b01000001e8ba000000298))))) (unpack 100 0x0)) (.cut .t 38 (.cut .a 0 (unpack 100 0x0121912194daa) (.cut .t 0 (unpack 100 0x0)
    (.cut .c 0 (unpack 100 0x00001b4f01e01b31a031a4b01a0001f01e700000168110b2e000000198219) (unpack 100 0x00001e01d7b01f01b31a031a4d031a01d7e031a01d01eab00001f01b01aadde0001f01a7d001a001a4dae160b2a0a510000020805100000208bb01a00001e01d7f01a001a4d001a01d7e1c0000001d8280b01aa5000000248219)))) (unpack 100 0x0)))
    (.cut .s 0 (.cut .t 0 (unpack 100 0x0) (.cut .a 0 (.cut .t 150 (.cut .s 0 (.cut .c 0 (unpack 100 0x00051a4c31a031a4e010000035800001e4f010000033801e140a190c01000003180001a01e0100000268110000002881d0c62000000388) (.cut .t 64 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x0001f010000047803100000458bd01a0001f01000004380000d7500000418fd1f0a240e46000000488) (.cut .t 105 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x00001f4d01000007a8000100000728b00000738150d0010000070801dee3a0000007b8) (.cut .t 120 (unpack 100 0x0) (.cut .d 0 (unpack 100
    0x00001d4c010000085800001f4d700000818110c010000080800301a4c01000007b801c140000007d8200d54000000868) (unpack 100 0x00001e4c001c01e01caf130d01000009580000d701a000d701a8d120000009581e0c01000009380031a031a4da00000908140c01000008e80001e01c01f51a051a4c010000088800100000858bc2a0000008a8360d0100000848)))))))) (.cut
    .c 0 (unpack 100 0x0001f01a001a4c01a05100000318be01000003080001e400000308ec01000002e80501a5001f4a7e0100000248170a1c0c61000000348) (.cut .t 123 (.cut .t 59 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x00001000003e8bd0001000003d8b000003e801d180e2a000000408) (.cut .t 91 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x0001170100000678030100000618b00000628150d001000006080001f4000005c8ed1b0e47000000688) (unpack 100
    0x0001e4c0001d4c001d01c7e01c01d01c01e01c1f0f01a00001e01c7faadd01a001a4c01a01c01000007680001e01c01f01a01c01000007180001e01f7000006f8110c2f0000007383b0d01000006e80001000006f801c01000006d800001f4c010000068801c14000000698200d3c0a410e0100000668))))) (unpack 100 0x0)))) (unpack 100 0x0)) (.cut .t 0 (unpack 100
    0x0) (.cut .s 0 (.cut .c 0 (.cut .b 0 (.cut .a 0 (unpack 100 0x0000100000548be010000053818000000598) (.cut .t 238 (.cut .t 137 (unpack 100 0x0) (unpack 100
    0x001370100000ed800137301a3001f4a7ed00000ed81b0b01a0001f01e700000e98110b0100000e880001d7500000e08fb0100000df800001f4b0100000c8800100000c88bb01b0100000c6803100000c08bb0100000bf8420a470e0001f01e0100000c88110a01e190b01a00010000098801ee00000998180b)) (unpack 100 0x0))) (.cut .a 0 (unpack 100
    0x0301a3001f4a7e3001f4a01eac01a01a03100000ff8bc0100000fe801c0100000f08000100000d78051a4c0100000d5801c1e000000d882a0e0100000cb80001f01e31a0100000bb800100000a58be21000000bd82d0c0100000a48b6000001038) (.cut .t 0 (unpack 100 0x0) (.cut .t 0 (unpack 100 0x0) (.cut .a 0 (.cut .t 0 (unpack 100 0x0) (.cut .b 0
    (unpack 100 0x03010000569801e010000556800100002a58be250000056a8) (unpack 100 0x0000497010006e5580000d750006e528fc010006e51801c010006e4680001d750006e0c8fc010006e0b80001f750006ceb8fc010006cea805100067988bc010006797801c01000533e80003d750002a008fc0100029ff801c010000c138b900006e568c50e01a))) (unpack 100
    0x0)))))) (.cut .b 0 (.cut .a 0 (.cut .t 7937 (.cut .t 686 (unpack 100 0x0) (.cut .d 0 (unpack 100 0x0001a01d01000046d8000177500004498fd01000044882c0000046f801d) (.cut .c 0 (unpack 100 0x0001e01000057b8e00005908) (.cut .t 5991 (unpack 100 0x0) (.cut .c 0 (unpack 100
    0x0006770100018fe801e0100018f88000177500017688fe2d000018ff8) (unpack 100 0x00117010001f00800047750001efd8fd010001efc8000002b750001ef38fd1200001ef881e0e010001ef28000001f40001e968ee1100001e9e81d0d010001e958000001f40001c948ed010001c9380510001c448bd2800001c988340e010001c438)))))) (unpack 100 0x0)) (unpack 100
    0x0)) (unpack 100 0x0))) (.cut .c 0 (.cut .b 0 (.cut .a 0 (unpack 100 0x0000d701000004e8001000004b8be01000004a8260000004f8) (unpack 100
    0x000001b4f001f4bde01a0001f01e7aab01a0001f01e7aab0100000ad801b0100000a8800013701a01b01a031000009a8bb01a01b01000009682b0000009d8370e0501000009a8ba01e110b01a000001f400000738ee110000007d81d0b0100000728c3000000b08)) (.cut .a 0 (unpack 100
    0x00013701a001175a0001175a8c0100000b88000177500000b18fc0100000b080001c0100000a380001f4000009e8ec1e000000a582a0e01000009d803010000092801ee00000938180c01000008589c000000bb8) (.cut .t 0 (unpack 100 0x0) (.cut .t 0 (unpack 100 0x0) (.cut .a 0 (.cut .t 1335 (.cut .b 0 (unpack 100
    0x0001e0100001c68000100001578b00001588150e27000001c88) (.cut .t 570 (unpack 100 0x0) (.cut .d 0 (unpack 100 0x005000d75a8c0100002a9801c0100002a6800100002918bc01000029080001f4000023b8ec49000002ab8) (.cut .t 954 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x00001e4f0100003c3800100003bb8be1e000003c48) (unpack 100
    0x0001c4e001c01e7f01c010000536800100005338bc01000053280001c010000525801c01000052181b000005268270e00001e4f0100005228110000052380001f400005128ee2d0c010000511800001e4f0100004d7801e14000004d88200c0100004c88)))))) (unpack 100 0x0)) (.cut .t 0 (unpack 100 0x0) (.cut .b 0 (.cut .t 0 (unpack 100
    0x0000100002d58beeb) (.cut .a 0 (unpack 100 0x000100005df8000437500005ca8fe0100005c9826000005e0801e) (unpack 100
    0x00001e0100018f0801e01000177e81b000018f68270b01a00001f4b01b0100006568001a4b01000065480004975000064f8fb01000064e8031000063f8bb01000063e801b0100006108000357500005938fb0100005928001000047d8bb8b000006578970e))) (unpack 100 0x000030100011488b00011498150c01a1d0e220b01a)))))))) (unpack 100
    0x000000d701a000d7001f4abd01000027180001f01d7000026f8110e01000026e800001e4f010000266801e14000002678200d0100002638030100001cc80001f400001ca8ee0100001c9825000001cd8310d0001d0100001ab8e00001b080001f4000015a8ed280e0100001598d7000002738e30be80c)))))) (.cut .t 0 (unpack 100 0x0) (.cut .a 0 (.cut .t 92 (.cut .c 0
    (unpack 100 0x0001f31a031a4c01a00001f4c7aae01a00001a4e7aac010000026800531a4e700000208110c4a0000002b8219) (.cut .s 0 (unpack 100 0x2) (.cut .t 82 (.cut .t 48 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x00051a4d051a01d7e10000000338) (unpack 100
    0x0001e01c7d01f01c01a01c01000005080001c4000004e8ed0001c4000004e801d110e000011701000004c8fc120d00011701000004c8fc0001f01c01a01ad000004b80001f400000498ec270d3d0e580a010000048800001d4f0100000488001a4d001a01d7e200000004982c0c0100000438))) (unpack 100 0x0)))) (unpack 100 0x0)) (.cut .t 0 (unpack 100
    0x0000001000003b801e0100000398180000003c8240b290c219310d) (.cut .c 0 (.cut .s 0 (unpack 100 0x2) (.cut .b 0 (unpack 100 0x000001e4b7f001f4b01b0100000668001a4b01000006480001f01b01b010000060801b01000005e8210000006182d0e00013701000005f8fa051000005a8be1f0b01a000000d75000004f8fe120000005381e0b01aa900000067801b)
    (.cut .a 0 (unpack 100 0x0000d701a000d701a8c01a000117500000688fc010000067800001c01c7f000d75a0000d75a8c01a01c210000006582d0e01000006180001000005c80001f400000588ee1b0000005d8270c0100000578a00000006b8) (.cut .t 413 (.cut .t 147 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x00001c01e01c01cdf01e01c000d75a01a00001f4e700000d18110c0100000d080001f01e31aa00000c88140c0100000c680001c0100000b9801c11000000bb81d0e0100000b180000d70100000a1801e12000000a281e0cae000000d48) (.cut .t 190 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x00001b01b01b01fde01b01a01b01000010080000d7500000fd8fb0100000fc800001f4e700000f28110b0100000f1800001b4f01b01b0100000de800100000db8bb0100000da801b0100000d383b000000df8470e00001f4e0100000d7811000000d8801e200bcc000001028) (.cut .t 244 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x050100001388000137000d75a01ef00001358190c0100001338000177000d75a00177000d75ace1a000001208260c01000011e8000177010000106801c010000103800100000f58bc29000001078350e9f000001398) (.cut .t 279 (unpack 100 0x0) (.cut .d 0 (.cut .t 329 (.cut .b 0 (unpack 100
    0x00001f4b01000012c80001375000012a8fb01a00100001268bb01000012583c0000012d80001f400001188eb) (unpack 100
    0x001a001a4b001a0001f4a7bdc01a00100001468bb01000014580001b01b01f01b01a0001f4a7b01a01b010000140829000001448350c0001000013f8b00001408031000013b8bc220b01000013a8003001175a8c01000012e8001000012b8bc01000012a82c000001308380b)) (unpack 100 0x0)) (.cut .t 336 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x00013701a001370001f4b7aee31a00137031a01e700001708150b01a0002575000016d8fb01000016c8000117500001668fb01000016586d00000171803100001518bb) (.cut .a 0 (unpack 100 0x00017701a001770001f4c7aee01a0531a531a4eaadc01000017280001e4000016e8ec01000016d84e000001768) (.cut .t 389 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x0001f01c01a00001f4c7aae01a0001f01000018d8001a4e140000018e8200c01000018b803100001868bc540000018f8) (.cut .t 397 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x000117010000192800117001f01b51aa00001928180e051a01e7b01a0001f01a001a4ed000018f8170b52000001938) (unpack 100
    0x031a0001e01f7c31adb01a0301a4000019c8ee01a0001000019a8000177001d75ac000019a8160e250000019b8310b00001f4b01000019a80001d75a8e1b0000019b80001d7500001998fb380c0100001988000501a400001978ee001a01e7c1a000001988260b01a)))))))))))))))) (unpack 100 0x0))))) (.cut .s 0 (unpack 100 0x2) (.cut .b 0 (.cut .a 0 (unpack
    100 0x00051a4d0100000b180000d70100000a18fa120d0001d0100000a08e00000a180001f400000948ed280e01000009385d000000b38) (.cut .t 0 (unpack 100 0x0) (.cut .t 0 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x00031a4d0100003fc80001d400003f68ee0100003f580003d70100003df801e12000003e081e0d0100003d880001e0100002808e00002838180d0001170100002758051000026a8bd01000026982600000276801d350e0100001ce8b6000003fe8) (.cut .t 0 (unpack 100 0x0) (.cut .t 0 (unpack 100 0x0) (unpack 100
    0x0000010001e338bb01a110d160e0000001f4a7e010008706803100086958be010008694801e010006aa3838000087088440d0000d701a000d7001f4abd010003f1c80510003f088bd010003f07800013750003d888fd010003d87800011750002a608fd010002a5f86c00003f1e800100006208bd850ed20b))))))) (unpack 100
    0x00005010000aa4801e010000a6d81800000aa58240d00053701a00537001f4abd0100009c380001f400009ba8ed0100009b98000177500009148fd010000913854000009c5800100004008bd6d0e01a9d0c01a01a01aab0b))))))))))), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_19_38 : Covered 5 19 ⟨⟨4,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨18,26⟩,⟨7,0⟩⟩ :=
  bisect .s 21 node_19_37 branch_19_36

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_19_39 : Covered 5 19 ⟨⟨4,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨13,17⟩,⟨7,0⟩⟩ := by
  refine ⟨(.cut .s 0 (.cut .a 0 (.cut .t 41 (.cut .t 0 (unpack 100 0x1) (.cut .b 0 (unpack 100 0x011000000e8219) (unpack 100
    0x0000001e4d7caf0001e4d01fac01d01000002080531a531a4da00000208140e0531a531a4da0000020801e170c01000001e80001f01a0001f4a7d01a001a4e190000001b8250c01a0301a301a4e301a01e7c01000001680001f31a031a4eda100c310a360d0100000138d3000000218219))) (unpack 100 0x0)) (.cut .t 0 (unpack 100 0x0) (.cut .b 0 (.cut .s 0 (unpack
    100 0x2) (.cut .t 268 (.cut .t 26 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x00001f4d0100000278051a4e01000002580001e01f01a0001f4a7e130000001c81f0d44000000288) (.cut .t 42 (unpack 100 0x0) (.cut .c 0 (unpack 100
    0x05010000042850001e4f000d75ae00000428180b01b010000040800001f4b01b01000003d8001000003b8bb01a240000003e8300e0000d70100000398f000003a801e1c0b01000003680001000002d8001000002b8be180000002e8240bba000000438) (.cut .t 78 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x000001e01e7fad01000005d801d010000058800001d4f01000005280000d75000004f8fd220000005382e0e560000005e8) (.cut .t 125 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0301a301a4e301a01e7d01a0100000a380001e400000978ed01000009680001f01d010000086801d14000000878200e5e000000a68) (.cut .t 154 (unpack 100 0x0) (.cut .d 0
    (.cut .t 0 (.cut .a 0 (unpack 100 0x00001d4f31a031a4d0100000a881a000000aa8051000009b8bd) (unpack 100 0x50100000c3850001175a800000c38120b50001b01b01baf01b001175a17000000c3801b260d01a03100000c08bb0100000bf800013701a01db00000bb8150b0100000b980001a001a4b01a0001f4a7b0100000ad801b0100000a882d000000b08390d))
    (unpack 100 0x0)) (.cut .t 195 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0030100000dd8be30100000dd801eed0100000db828000000de800051a4e700000c58110d) (.cut .c 0 (unpack 100 0x0000d70100000e78001a4e001a01e7b0100000e58000001775a8eb00000e38150b0100000e180001a01e700000db8110b0100000d986a000000e88) (.cut .t 246
    (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0001770100000fa80001f4a7e01a00301a4e7aad27000000fb8) (unpack 100
    0x00137001175a00137001175acb01a0301a301a4baade0010000109801eeb010000108800001f4b010000108800001775a0001775a8b120000010881e0e00001775a80000108801e150b4c0a510d01a00000100001038b00001048150e0001f0100001038e000010480001f400001028ee280d460a4b0b01a)))))))))))))))) (unpack 100 0x0))) (.cut .s 0 (unpack 100 0x2)
    (.cut .t 0 (unpack 100 0x0) (.cut .a 0 (.cut .t 0 (unpack 100 0x0) (.cut .c 0 (.cut .b 0 (unpack 100 0x0001f01e010000098801e01000007e81e000000998) (unpack 100
    0x00001c01f01a01c0100005de803100005da8bc0100005d9801c0100005c680001d7500005688fc010000567801c010000418863000005e086f0e0301000053d80001f7500005118fe0100005108260000053e801e350c000000d70100001d98f00001da8190e1e0c230a01a01a)) (unpack 100 0x0))) (unpack 100 0x0))))))) (.cut .a 0 (.cut .t 26 (.cut .t 9 (unpack
    100 0x1) (.cut .s 0 (unpack 100 0x00001e01d7caf001c01f7d01a000001c4f7daade00001f4d7a01edc010000018800001f01d7ea00000168140c01000001580001c01f31a031a4e031a01e7c010000013800001f4e700000118110c38000000158440d0100000108011000000d8bc) (.cut .b 0 (unpack 100 0x011000000c8011000000d8b9) (unpack 100
    0x00001f4d001c01f01dae01a000001d4f7eaadc01000001480001d01f01e00001d4f7eaa160a1b0c11a011a4d11000000e861000000168000001e4d7c01c01f01d01e31a031a4c01a01a000001d4f7ea00000158140c01a0001a001f01e01aac01a01c16000000138220d1100000108700000001987c09)))) (unpack 100 0x0)) (.cut .t 0 (unpack 100 0x1) (.cut .s 0 (.cut
    .b 0 (.cut .t 89 (.cut .t 22 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0301a30001f4d7aae01000001d801d1d0000001f8) (.cut .t 32 (unpack 100 0x0) (.cut .c 0 (unpack 100 0x0000d701a000d701a8b01b01000002b80001b01b01f31a031a4b01a0001f4a7b1f0000002b82b0e01000002880001e400000288eb01a0001e400000218eb7b0000002d8)
    (.cut .t 49 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0531a531a4d01000003580001f0100000338001a4d140a190e31000000378) (.cut .t 65 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x00001e4d01f010000049800001e4f700000478110d010000046803010000044801dea110e480000004a8) (.cut .t 72 (unpack 100 0x0) (.cut .d 0 (unpack 100
    0x000001b4d7f001d01f7b31a031a4b01000004f800001f4b001175a0001175a8b01000004c8220000004e82e0d00011701000004c8f000004d800100000498bd260b82000000518) (unpack 100
    0x000001e4b7daf001e01d01fab010000058800001e4d001e01d7f31a130000005881f0b010000056800011751a01a01b010000053818000000568240d00001e4d001e01d01e01ddf0100000538200a03100000508bd320b01000004f8))))))))))) (unpack 100 0x0)) (.cut .t 0 (unpack 100 0x0) (.cut .a 0 (.cut .t 0 (unpack 100 0x0) (.cut .c 0 (unpack 100
    0x000001c4f7e000d75a0000d75a8c01000009480001e31a700000908110c01000008e80000d701000007f8001000007c8bc01000007b826000000808320e0001000007a8b000007b80001f4000006d8ee250c01000006c8ad0000009680001f01000004780001f0100000418e00000428180e2a000000488360c) (unpack 100
    0x000001d4f010000156800100001558be0001f0100001538ea01e140d01000015180001d75000011e8fd01000011d80001f0100000f88001a4d0100000f6801d21000000f982d0e0100000d9896000001578a20c))) (unpack 100 0x0000001f01e010001d0d80010001cfc8be010001cfb801e01000198680001f4000032d8ee01000032c84f00001d0e85b0b600c650d01a)))) (.cut
    .b 0 (.cut .s 0 (.cut .t 75 (.cut .a 0 (unpack 100 0x00001f01a7d001a01d7e01000001b80001e400000168ed0100000158370000001d8) (.cut .t 30 (unpack 100 0x0) (.cut .c 0 (unpack 100 0x00001f01a7b0001f01b7a01bde0100000268000001f4a7eaadb01000002380531a01e700000208110b51000000288) (.cut .t 45 (unpack 100 0x0) (.cut .a
    0 (unpack 100 0x0501a501a4d01a00001f4d7000002e8110e22000000318) (.cut .t 0 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0001000003f8001a4d01000003d800001d4f01000003b801d140a190e38000000408) (.cut .t 63 (unpack 100 0x0) (.cut .d 0 (unpack 100
    0x000001b01b7daf001d01f7b31a031a4b01000004480501a01b01aa00000438140d0001d01f0100000418110a0001f400000408ed260b6b000000468) (unpack 100 0x000001e4b7daf01a001d01f01aab01a001a4b01a0001a001f01a7b01b100a150d010000046800001e4d01f01000004680301a4a7d1d0a220b0100000438)))))))))) (unpack 100 0x0)) (.cut .t 53 (.cut
    .a 0 (unpack 100 0x03010000017800001f4e0100000128110000001381d0d2c000000188) (.cut .t 25 (unpack 100 0x0) (.cut .c 0 (unpack 100 0x00531a531a4bae01a001a4b01000001d80001f01a01ea000001b8140b38000000208) (.cut .t 36 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x00501a4d501a5001f4a7dde16000000268) (.cut .t 0
    (unpack 100 0x0) (.cut .a 0 (unpack 100 0x00001f01000002d8ed001000002d80001f4a7d140e290000002e8) (unpack 100 0x00001e4b001b01e01bad01b160f01a0001f4a7b01a00001b4f01a0001f4a7b130a180d0010000032801deb0001b01f01ba0000032801d01b1a0e0050100000308bdeb050100000308bd501000003080001f4a7d140b260e3b0a01000002e8))))))))
    (unpack 100 0x0))) (.cut .s 0 (.cut .t 0 (unpack 100 0x0) (.cut .a 0 (.cut .t 0 (unpack 100 0x0000000d75000003a8fe01000003981c0c210d) (.cut .c 0 (unpack 100
    0x030100000708031000006e8bc01000006d800001c4f01c01000006580001f400000638ec01000006282e0000006683a0e00001e4f01000006081100000061801e200c01000005888e00000071801c) (unpack 100
    0x0003001d75a3001d75a8d010000d41801d010000d30801d010000c06801d01000047d84300000d4384f0e540c01a01a01a000001d4f01aae001a0001f4a7edd0100000c48000177500000b18fd0100000b080001a0001f4a7d0100000a3801d1a000000a58260e010000096875000000c68810c))) (unpack 100
    0x000000100001ba80000d7500001b88fe0100001b7801e010000130833000001bb83f0b440c490d01a))) (.cut .t 0 (unpack 100 0x0) (.cut .a 0 (.cut .t 291 (.cut .t 43 (unpack 100 0x0) (.cut .c 0 (unpack 100
    0x0301a01c01000004380000d701a000d701a8c120000004181e0e01000003f80001e4000003e8ec01000003b80001000002d8001a4e110000002e81d0c78000000458) (.cut .t 81 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x0001f01d01000005d801d0100000588000001f400000528ed110000005681d0e3f0000005e8) (.cut .t 158 (unpack 100 0x0) (.cut .b 0
    (unpack 100 0x00001f4e0100000cc8031a4d0100000ca80000d70100000b68f00000b78190d00001f4d0100000ad811000000ae801d200e620a) (.cut .t 193 (unpack 100 0x0) (.cut .d 0 (unpack 100
    0x000001d4c7f01c0100000e880000d751a000d751a8c12000000e881e0d01a00001a4d7aac0100000e480001d01f01a001375a0001375a8d1b000000db8270c0100000d8800001c4f01c0100000cd801c0100000cb801c24000000ce8300dbb000000e98) (.cut .t 231 (unpack 100 0x0) (.cut .c 0 (unpack 100
    0x00001c4f01c01e31a01a0000d7500000f68fc0100000f580000d7500000e88fc3f000000f98) (unpack 100
    0x0010000122800001d4f01aa00001228140c00001d4c01f01ad0000122800001d4f7aac230e01a0000177000d75acc00177000d75a01cfe200a250d01a0001d701000011d80501a501a4eaadd1e0a230c01000011a800001375a0001375a8e01a031000010a8bd220000010d82e0c0100001098))))))))))) (unpack 100 0x0)) (.cut .t 0 (unpack 100 0x0) (.cut .c 0 (.cut
    .b 0 (.cut .a 0 (unpack 100 0x000001f400000728ee01000007181b0a) (.cut .t 1008 (.cut .t 241 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x003001175a8e01000012e801e18000001308) (.cut .t 383 (unpack 100 0x0) (.cut .d 0 (unpack 100
    0x0001f01b01b01000021e80001f4a7b01000021c803100002178bb010000216800100002078bb010000206801b0100001dd8620000021f805100001808bb) (.cut .a 0 (unpack 100 0x0005100002368be010000235818000002398) (.cut .t 793 (unpack 100 0x0) (unpack 100
    0x0013701a0013701a8b31a01b0100003ed80001770100003e68f00003e78190b00025701a00257001f4abb01a01b0100003e08250a00100003da8bb370e0100003d980000d70100003d4801e12000003d581e0b0100003c880001e400003a08eb0100003968000100003218051000031a8be18000003228240b))))))) (unpack 100 0x0))) (.cut .a 0 (.cut .t 1535 (.cut .t 339
    (unpack 100 0x0) (.cut .b 0 (unpack 100 0x050100001dd80001f400001db8ee0100001da801e28000001de8) (.cut .t 558 (unpack 100 0x0) (.cut .d 0 (unpack 100 0x00029751a0029751a8c01000029880000d7500002968fc010000295801c01000028180001f4000022f8ec540000029a8) (.cut .t 1049 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x0000d7010000427801e12000004288) (unpack 100 0x000d751a000d751a8c0100005fd800001f4e700005f98110c0100005f880001f01a0001f4a7e0100005e381a000005e58260c0001c0100005e080000d7500005dd8fc0100005dc829000005e1801c380e0100005c8805010000581800100005698be18000005828240c0100005688))))))) (unpack 100 0x0)) (unpack 100
    0x0))) (unpack 100 0x0))))))))))), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_19_40 : Covered 5 19 ⟨⟨4,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨13,26⟩,⟨7,0⟩⟩ :=
  bisect .s 17 node_19_39 branch_19_38

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_19_41 : Covered 5 19 ⟨⟨4,0⟩,⟨2,2⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨13,26⟩,⟨7,0⟩⟩ := by
  refine ⟨(unpack 100 0x0), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_19_42 : Covered 5 19 ⟨⟨4,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨13,26⟩,⟨7,0⟩⟩ :=
  bisect .b 2 node_19_41 branch_19_40

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_19_43 : Covered 5 19 ⟨⟨3,3⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨13,26⟩,⟨7,0⟩⟩ := by
  refine ⟨(unpack 100 0x0), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_19_44 : Covered 5 19 ⟨⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨13,26⟩,⟨7,0⟩⟩ :=
  bisect .a 3 node_19_43 branch_19_42

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_19_45 : Covered 5 19 ⟨⟨6,0⟩,⟨4,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨27,28⟩,⟨31,372⟩⟩ := by
  refine ⟨(.cut .t 32 (unpack 100 0x0) (.cut .c 0 (.cut .t 72 (.cut .s 0 (.cut .b 0 (unpack 100 0x0001b01e01a0001e4a7b01000002d8031000002a8bb0100000298340000002f8030100000228b00000238150b) (.cut .a 0 (unpack 100 0x00001f01a7c001a01c7e01a0000d75000002d8fc01000002c831000000308) (.cut .t 55 (unpack 100 0x0) (.cut .a 0
    (unpack 100 0x00001000003d8bc0001a4000003d80001f4a7c170e01000003b800100000388bc400000003e8) (.cut .t 61 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x0000d70100000408000d70100000408fb000d7001a400000408001a4b180e01000003e80001e4000003e8eb56000000418) (unpack 100
    0x0001c01f01c00001e4f7caa160b00001b4f7a01b01b100c01a0001b01c01b01f01c01b01a00001f4c7aab31a0001f01b31a031a4b100000004681c0c45000000478510e01a030100000448001a4c0501a4a01cae1d000000458290b0100000418))))))) (.cut .b 0 (unpack 100
    0x0000d701a000d7001f4abb000d7001b01b01faa01b140e01a00001e4f31a031a4e100a150b010000029800001f4e700000288110b0100000278720a00100000218bb) (.cut .a 0 (unpack 100 0x00000d701a8c000d701a000d7001f4abc150e01a031000002a8bc01000002983e0a) (.cut .t 65 (.cut .t 51 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x0301000003883051a051a4ca00000388140e01a0001a0001f4a7ed00000358170c410a) (.cut .t 56 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x00001f4b01000003b8001000003b8bb00001f4b000d75ae000003b80000d75a8b220e310000039803100000398bb5b0a) (unpack 100
    0x000d70100000408000d70100000408fb000d70100000408000d7001a400000408120b250c000d70100000408000d7001c01f01aa00000408180b00001f4b7a01bdc3a0e01a00001a4c001f01a0001f4a7c100e1b0a200b01a))))) (unpack 100 0x0))))) (unpack 100 0x0)) (.cut .t 50 (unpack 100 0x0) (.cut .s 0 (.cut .b 0 (.cut .a 0 (unpack 100
    0x00000d75a01e01a0301a301a4eaadd0100000378270000003b8) (.cut .t 101 (.cut .t 75 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x000001e4d7f01000005080000d75a8e01a0001000004d801eea110d36000000518) (.cut .t 85 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x00051000005a8be01a000001175a8eb00000588150d2a0000005d8) (unpack
    100 0x00001d4b001b01d01bae01b160f001e01f7b00001e4b7f001e01f7b01b01b01b01e01b01f01b280d000d75a01b0100000638001a4b000013701a8bb0000060801b180e01000005e80001b01b01f01b01000005e80001000005c8b000005d8150b0001b01f31a031a4b51a130a01b1b0e4f0a540d0100000598))))) (unpack 100 0x0))) (.cut .a 0 (.cut .t 104 (.cut .t 83
    (unpack 100 0x0) (.cut .b 0 (unpack 100 0x0501000005980001d01f31aaade01a0001e4a7d260000005a8) (unpack 100
    0x0011701a0011700001e4f7daa110c0100000668000100000648b00000658150c0001f01d000d75a0000d75a8c01000006382200000065800001f4d700000618110c430e010000060803010000061800013701a01ab00000608150c001000005e80001f4000005d8ec1b0e430a480d01a))) (unpack 100 0x0)) (.cut .t 135 (unpack 100 0x0) (.cut .a 0 (.cut .t 200 (.cut
    .b 0 (unpack 100 0x00531a4d010000099803001375a3001375a8d120000009381e0e01000009180003100000888bee000008e8180d590000009b8) (.cut .t 160 (unpack 100 0x0) (.cut .c 0 (unpack 100 0x0001c01c01e01f01c0100000b3801c0100000b180001f0100000aa8e00000ab8180c000001175a8c0100000a6815000000a8801c240e6b000000b48) (unpack
    100 0x00100000c780301a400000c78ed001a01d7c0100000c5800017701a00177001f4abd0100000bc81f000000be82b0c0001370100000ba80001175a8d0001175a01dbc0100000b88300a000177500000b18fc460e0100000b08)))) (unpack 100 0x0)) (.cut .t 171 (unpack 100 0x0) (.cut .b 0 (.cut .t 241 (.cut .a 0 (unpack 100
    0x0000d731a000d731a8d0100000ca8000177500000be8fe0100000bd80001e400000b68ed47000000cc8) (.cut .t 187 (unpack 100 0x0) (.cut .c 0 (unpack 100 0x000001b4e7f001e01f7b000d75a0000d75a8b01a01b0100000d080001f0100000c88e00000c98180b00050100000c38b00000c48150b01b0100000c1827000000c5801b360e8a000000d48) (.cut .t 208
    (unpack 100 0x0) (.cut .d 0 (unpack 100 0x0030100000dd8bb30001a4b700000dd80001f4a7b1a0d01a00001375a01db00000da8150b0100000d880301a3001f4a7dd00000d28170b6d000000de8) (unpack 100
    0x00001d01e7fab0100000f0800100000f08bb000117001d75a00117001d75acb1a000000f0801b290d0100000ee8030100000ec8001a4d110a160b0100000ea80001e01f0100000e380001775a8d1b000000e48270b0100000e18)))))) (unpack 100 0x0)) (.cut .t 213 (unpack 100 0x0) (.cut .t 0 (.cut .a 0 (.cut .c 0 (unpack 100
    0x0301a301a4c01a00001e4f700000f58110c0100000f480000d751a0100000e6812000000e881e0c0001c01f01c0100000e3801c0100000e0821000000e4805100000d68bc3a0e8c000000f88) (unpack 100
    0x000011701000010a80001e01f7aad0100001088250000010b8310c000001d4f7c01000010580501a01c0100001038110000010581d0d0001a40000102801d110c010000100854000001068030100000f3801de00000f48180c7c0e0100000f18)) (.cut .c 0 (.cut .t 0 (unpack 100 0x0) (.cut .d 0 (unpack 100
    0x00001f4b01a001a4b01000010d81a0c00001c4f01c01000010d8140000010e800100001098bc2d0b010000108800001f4c010000100801c0100000fe81e0000010182a0b0001f731a001f731a8b01a001a4b0100000fd80001f400000fa8eb0100000f983f000001008000117500000f08fb5c0c) (unpack 100 0x0000100001068bbec))) (unpack 100 0x0))) (.cut .a 0 (unpack
    100 0x000001d01c7fae01c01000012080000d75a8d01000011e8000001d4f7e01000011c800001f4e7000011a8110d290a2e0c010000119801c01e7000000121801d) (.cut .c 0 (.cut .t 306 (.cut .d 0 (unpack 100
    0x00011701a0011701a8b01a001170001b4f01a001a4b10000001138200c01a00000d701a8cbaeb0001b01f01ba0000110801b170c01b6a00000114801b01c) (.cut .b 0 (unpack 100 0x0301000011880001f01e7aab01000011680001e01f01a01ad00001138170b3c00000119801b) (.cut .a 0 (unpack 100
    0x0501a50001f4e7aac01000011a80001f01e01aa00001188140c01000011683c0000011c8) (unpack 100 0x001c01f01b01e001f75a0001f75a8b0001f75a01bbc01a03001175a01cbaeb01000012e8000001f4b7e31a031a4b01a0001375000012a8fb270a2c0c010000129800013701a001370001f4e7aec01000012880001f01e700001268110c370000012a8430b0100001258))))
    (unpack 100 0x0)) (.cut .t 276 (unpack 100 0x0) (.cut .t 0 (.cut .d 0 (.cut .b 0 (unpack 100 0x0301a301a4b01000012a800001d4f0100001288110a160b0001f01b01b0100001288140a01b1c0d01a03010000124801de00001258180b0100001218770000012c8003001f4a7da00001168140b) (unpack 100
    0x000001d701000013c8fb120d170c0001d701a01c01000013b8150d050100001388ba01d110c2f0b010000136800011751a0011751a8c01a0001c01c01c01f31a01c130a180d01000012b8000001f4a7da00001298140c01000012685d0000012f8690b)) (unpack 100 0x000001f01e010000135800001f4e700001328110d0100001318300000013683c0b410c)) (.cut .d 0 (.cut
    .b 0 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0) (.cut .t 328 (.cut .a 0 (unpack 100 0x0001c01d01c01f51a01a001a4c01d1c00000140801c) (.cut .b 0 (unpack 100 0x03001175a3001175a8b01000014080501a4a7b0501a501a4baa01b100d390a) (unpack 100
    0x000001d4c7fab01a000001c4d01cafda100b00001b4d01f01bda01b130c01000014680001d01c01f0100001458001a4c01a1d000001468290b0001770100001448001770001c4f01aa00001448180b00177001f01b01aa00001448001a4b1e0c01a5000000145803001175a01cb00001428150b750d0100001408))) (unpack 100 0x0)))) (.cut .b 0 (unpack 100
    0x0000d7000001d4f7baeda000d7001d01f01eaa110b01000014e800001f4e01000014c8110000014d81d0b00001f4b001b01b01f01bde001d75a01b01000014b82a0000014d800001f4e700001498110b4b0d01000014880000100001438bd0100001428180a1d0bce00000150801b) (.cut .a 0 (unpack 100
    0x00001c4d01f01c01e001375a001f75a0001f75a8c01a0000d701a000d7001f01e7aec18000001508240d01a0301000014d801dea110c010000149875000001548) (.cut .t 349 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x003001375a8e3001375a01ebc01000016680000d731a000d731a8e001f75a0001f75a8c230a280d01a00001d4f01e01000016080000d75000015e8fd25000001618310c860a) (.cut .t 356 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x0002570001f4b7a00257001d01f01baa110e01a0001d701a001d701a8e120a170b0100001698001a4b03001375a3001375a8e3001375a01ebb01a220a0000d7500001658fb380d8d0000016d8) (.cut .t 361 (unpack 100 0x0) (.cut .c 0 (unpack 100
    0x0000001e4b01b01bdf100c001f01c7b31a001b01f01c01b31a100e01b01a00002575a0002575a8b120a170c01a00001f4c001f01c7e01000016b80001d701a001d7001f4abe150000016b8210c3f0a440ba1000001708) (unpack 100
    0x531a01a53000d75a3000d75a8e001375a19000001738250b0000d7001375aca000137500001718fb200c01000017080031a0001d4f001d01f7c31a130e01c1e0000017082a0b01a)))))))))))))))))))))) (.cut .b 0 (.cut .a 0 (unpack 100 0x030100000358300001f01a700000348110e16000000358220d31000000368) (.cut .t 88 (.cut .t 68 (unpack 100 0x0)
    (.cut .a 0 (unpack 100 0x0001d01f0100000488001a4e01a00031a4e7aad26000000498) (unpack 100
    0x000001e4b7daf31a001d01f31aab010000056800100000568bb0001170100000558f000005680001d01f700000548110b2e0e01a0001b01f01b010000053801b01a0001b31a031a4bda100e2e0000005483a0d01000004f800001d4f01a01e0100000508000001175a8eb000004e8150d300a350b01000004c8))) (unpack 100 0x0))) (.cut .a 0 (unpack 100
    0x0351a351a4c01a01c01a000001d4f7c01000005780001175a8c1e0a230e010000055800000100000538b00000548150c0001f01c01000005381100000054801c200e3e0a430d01000005180001e01000004e800011701000004c80001f4a7e180a1d0d2f0000005083b0c01000004a8de0000005b8) (.cut .t 246 (.cut .t 113 (unpack 100 0x0) (.cut .a 0 (.cut .t 157
    (.cut .b 0 (unpack 100 0x0000d701a000d701a8d01000007e800001f4d7000007a8110e01000007980001f010000076800100000728be1b000000778270d66000000808) (unpack 100
    0x0013701a001370001f4c7aed51a051a4c01000009a800001f4d0100000958110000009681d0c00000d701a8d000d7001f4a01dec0100000938250a031000008f8bc370e01000008e800001c4f31a01c01000008e8001a4c050100000888ba03100000848bc1b0e3c000000908480d0100000838)) (unpack 100 0x0)) (.cut .t 138 (unpack 100 0x0) (.cut .b 0 (.cut .t 181
    (.cut .a 0 (unpack 100 0x0001f01d01000009e80001f01d700000978110e0100000968000001f4000008b8ee110000009181d0d510000009f8) (.cut .t 149 (unpack 100 0x0) (.cut .c 0 (unpack 100 0x00001e4b001e01b01baf01b0100000a3801b0100000a180001f01000009d8e000009e8180b0501000009a8001a4b01a140000009b80001f400000968eb300e7d0a)
    (unpack 100 0x0301a4b30001f4b7a01bdd0100000b3805001775a5001775a8d120a170b0100000b0800501a4d0100000ab811000000ad81d0b00001d01b7f001d01f7b01a0001d01f7aab31a031a4d0100000a8800001f4d700000a88110b0100000a78540a0001f01a001a4dd00000a48170b740e0100000a28)))) (unpack 100 0x0)) (.cut .t 165 (unpack 100 0x0) (.cut .t
    0 (.cut .a 0 (unpack 100 0x000001175a01d0100000c1815000000c38210c00001f4c0100000c0800100000c08bd001a01d7c0100000be831000000c180000d7500000b78fc4e0e0100000b680001c0100000b68000100000ae8b00000af8150c0051a051a4c0100000ac8140a03100000a68bc260e51000000b885d0d) (unpack 100
    0x00000100000c08bbec00001f0100000c58eb110c001f01c0100000c5801c140b0100000c380001f01c001775a01c0100000bd81b000000bf8270b00017701a0017701a8b01a000137500000bb8fb0100000ba830000000be801b3f0ca60e0100000b58c50d)) (.cut .a 0 (unpack 100
    0x00001f01c7d0100000cd800001d4e01f000d75a31a031a4d1a000000cd8260c01a01c01e47000000ce801d) (.cut .c 0 (.cut .t 215 (.cut .d 0 (unpack 100 0x00001f31a031a4cdb01c01b16000000c8801b01c) (.cut .b 0 (unpack 100 0x000001e4b7f001e01f7b01a00001e4f7aab01a03100000c78bb32000000ca801b) (unpack 100
    0x00001c4e7b0001c4b01c01e01b100f01b01c51a051a4b0100000d5800011701a000d75a0000d75a8b01a1c000000d58280c0000d70100000d28fa01c150b0100000d080000d70100000cb8000100000c88baec1f000000cc82b0b))) (unpack 100 0x0)) (.cut .t 200 (unpack 100 0x0) (.cut .t 0 (.cut .d 0 (.cut .b 0 (unpack 100
    0x0001170100000d4800117001f0100000d38e00000d481c0b00117001f01b0100000d3811000000d4803100000d28bb2e0d0100000d180001d400000d18eb0100000d0885000000d580001f01a01da00000ca8140b) (unpack 100 0x000001a400000dc80001f4a7d170c1c0b0100000da80050100000d58bd00000d75a8a0000d7500000d38fd1c0c0100000d2838000000d68440b))
    (unpack 100 0x0000001a4d0100000d6811000000d881d0b220c)) (.cut .d 0 (.cut .b 0 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0) (unpack 100
    0x00001775a0001d4c01f001775a110b001b01d01b01f001775a0001775a8b1e0c31a031a4b001d7500000e0803001d75a3001d75a8b120a170d0100000df80001d70100000df8001d7001d01d01f31ad00000df81b0b031a031a4bad3a0a3f0c0001d01c01f01c31a031a4d16000000df801c250be7000000e38))) (.cut .b 0 (unpack 100
    0x00001b01d7e001d01e7b01f01b01a01a00001d01e7faadb01a00001e4b01f01b0100000e380001775a8b21000000e482d0d01a030100000e083001d701a800000e08120d3100000de82b0a300b99000000e6801b) (.cut .a 0 (unpack 100 0x0501a50001e4f01caadd0100000e580001d01e01f01a01a0001e01f001775aea110d25000000e58310c0100000e185c000000e78) (.cut
    .t 235 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0001170100000ef800117001d70100000ee8f00000ef81d0d0001370100000ed8f00000ee80001e01f700000ec8110d2e0c620a) (unpack 100
    0x000d701a000d700001d01e7fabda140c31a031a4b031a01b7d00501a4b501a501a4bac01a50001c4e01f01a001a4c13000000f281f0b390d3e0a0100000f08000001b4d7e001e4b001b01d01e01bdf01b0100000f18001a4b0000117001d75acbfa0001d7500000ef8fb230d590a5e0c0100000ee8)))))))))))))))) (unpack 100 0x0)))))))), ?_⟩
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_19_46 : Covered 5 19 ⟨⟨6,0⟩,⟨4,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨29,30⟩,⟨31,372⟩⟩ := by
  refine ⟨(.cut .t 212 (.cut .c 0 (.cut .t 63 (.cut .s 0 (.cut .b 0 (unpack 100 0x0031a001e01f31aab031a01b7e01a00001f4e7aab01a0001f01e700000278110b01000002684a0000002b800100000208bb) (.cut .a 0 (unpack 100 0x0001c01f01c01e0001c4e7a31a01000002980001f01e700000298110c0100000288420000002c8) (.cut .t 49 (unpack 100 0x0) (.cut
    .a 0 (unpack 100 0x0531a531a4c531a531a4cae01000003580001a0001f4a7ed00000338170c3b0a) (unpack 100
    0x000001c4e01cab01c100f0001e4c01c01fdb01a001a4b001a01b7c000001c4f7baa01b01c130e00001a0001f4a7bdc100e150a01000003b80001c01f01a01c01a00000d75a0000d75a8c120a170e2b0000003d8370b0100000398030100000388051a4b110000003981d0c0100000368))))) (.cut .b 0 (unpack 100
    0x000100000278001f01a0001f4a7e51a130b01b01000002582f0000002880531a400000208eb) (.cut .a 0 (unpack 100 0x0001c01e01000002880001f01e7aac0100000268270a) (unpack 100
    0x0000d731a000d731a8b000d731a01bbc000d731a01b01cee01a51000003780051a051a4c051a01c7e130a180b01a0301a301a4b301a3001f4a7bde01a0001f01a001a4eda100b300a350c010000032800001f01a7c001c01f01a01cde01000003180001a001a4eaadc320a370b01000002e8e30000003a8)))) (unpack 100 0x0)) (.cut .t 46 (unpack 100 0x0) (.cut .s 0
    (.cut .b 0 (.cut .a 0 (unpack 100 0x0001a0001d01f7aae01a0001a0001f4a7eda100d01a2a000000358) (.cut .t 83 (.cut .t 65 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0001000004580301a01a700000458110e0501a4a01ead2c000000468) (.cut .t 72 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x0000011731a8000004d8120e01a0001f01000004a80001f4a7e170a1c0d3a0000004e8) (unpack 100 0x000001e4b7daf01a001d01f01aab01a001a4b01a0001b01d01f01b010000050803000d75a800000508120b2d000000518390e01000004e803000d75a3000d75a8b01b01000004e80001b01f01b01000004d8031a4b1a0000004e8260e49000000508550d01000004b8)))))
    (unpack 100 0x0))) (.cut .a 0 (.cut .t 86 (.cut .t 70 (unpack 100 0x0) (unpack 100
    0x001170100000558001a4c000001d4f7c0100000528140a00001d4f700000518110c2e0e0100000508000001e4f7c01000005080301000004f8b00000508150c03000d75a01ab00000508001000004e8bc220e530a580d01a0301000004b800001d4f7aae01a00001a4e700000488110d2f0000004c83b0c)) (unpack 100 0x0)) (.cut .t 105 (unpack 100 0x0) (.cut .a 0 (.cut
    .t 142 (.cut .b 0 (unpack 100 0x00001f4d010000075803100000718be010000070800001000006a8bee000006e8180d44000000768) (unpack 100
    0x000d7001775a000d7001775acc01000008c800100000888bc0301a301a4d3001f4a01dac01000008682000000088800011701a0011701a8d120000008381e0c4e0e0100000818000011701a8c0100000818001a4c0501000007d8ba01c110e300a350d01a)) (unpack 100 0x0)) (.cut .t 127 (unpack 100 0x0) (.cut .b 0 (.cut .t 161 (.cut .a 0 (unpack 100
    0x00001e01f31aad01000008e805100000898be0100000888000000d7500000808fe120000008581e0d50000000908) (.cut .t 136 (unpack 100 0x0) (.cut .c 0 (unpack 100 0x00001b4f01b01000009380001375a8b0100000918001a4b0000d701000008d801b01a150a01b1d0e4f0a) (unpack 100
    0x0001f4b001b01f01bad0100000a080001a0001f4a7dd00000a08170b01000009e80501000009a8b000009b8150b00001f01b7d010000098800001a4d700000988110b01a2c0000009980001d400000948eb480e0100000938)))) (unpack 100 0x0)) (.cut .t 149 (unpack 100 0x0) (.cut .t 0 (.cut .a 0 (unpack 100
    0x000501a4d0100000ab811000000ad81d0c00001f4c01a001a4d01a0031a031a4daadc0100000a882c000000ac80001f01a001a4dd00000a48170c530e0100000a2800001f4c0100000a48001a4c0100000a28001a4c00013701a51a051a4c01000009a81b0a00100000968bc2d0e58000000a58640d) (unpack 100
    0x000000100000aa8b00000ab8150b1a0c00001a4b7c001c01a0001f4a7c100b0100000ad80001c01f01c31a01c0100000a881a000000aa8260b030100000a8801b0100000a6818000000a980000d7500000a28fb350c8b0e01ab10d)) (.cut .a 0 (unpack 100 0x000100000b580301a400000b58ed0301a400000b5801d110c0100000b3801c01e40000000b6801d) (.cut .c 0
    (.cut .t 189 (.cut .d 0 (unpack 100 0x00017701a0017701a8b0017701a01bbc01b22000000b1801b01c) (.cut .b 0 (unpack 100 0x0001f01b51a01b01a00100000b08bb1d000000b3801b) (unpack 100
    0x00001c4e001c01e7b100f0001c01c7e01fdb001b01e01b01f01b100c31a001375a0001375a8b01a0001370001f4b7a001175a0001175a8b1f000000bb82b0c0100000b8800011701a001170001e4f7aec18000000b98240b0100000b7800001c01e7f01c0100000b38051a4c01a20000000b482c0b))) (unpack 100 0x0)) (.cut .t 177 (unpack 100 0x0) (.cut .t 0 (.cut .d
    0 (.cut .b 0 (unpack 100 0x00001370001175a800000ba8160b001370001f4b001175ae00000ba80001175a8b260d0100000b8800001f4d700000b88110b0100000b786e000000bb80051a01d700000b38110b) (unpack 100 0x00031a4d031a031a4dac130b0100000bf800001f4c0100000bc8030100000bb8b00000bc8150d00013701a8a01dec0100000b9844000000bd8500b))
    (unpack 100 0x0000017701a0017701a8d0100000bc81c000000be8280b2d0c)) (.cut .d 0 (unpack 100
    0x000001f4b7c0100000c5800051a4c700000c58110b0051a0001f4b51aac10000000c58051a4b220d01a050100000c3850001175a800000c38120b50001b4f01b001175a11000000c3801b200d45000000c48510c00001175a0001175a8c01d150a01c1d0bc8000000c6801b01c) (.cut .b 0 (unpack 100
    0x00001b01d7e001d01e7b01f01b31a01a001a4b001a01b7d0100000c580001d01e01f51a01a00001175a8abd1d000000c58290b65000000c8801b) (.cut .a 0 (unpack 100 0x000001c01e7f31a031a4c01a160d001a0001f4a7ddc0100000c5834000000c88) (.cut .t 203 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x05001375a5001375a8c01d0100000ce800001d01e7f0100000cd80001e01f000d75ae00000cd8180d30000000ce83c0c5f000000d08) (unpack 100
    0x0001b01d7c00001d4c7b01b01c01b01d01c190e0001c4e01d01c01c01d01c01e190b01f01b01c000d75a31a031a4b0100000d180301a30001c4e01f01cda100b180a1d0d0100000d08000001b4d7e001e4b01f01b0100000d0805001375a800000d08120b05001375a800000d0801b150d4f0a540c0100000ce8)))))))))))))))))) (.cut .b 0 (.cut .a 0 (unpack 100
    0x0501000003085001a001a4ea00000308140d23000000318) (.cut .t 75 (.cut .t 60 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x000001d01f7aae01a0001a001a4eaadd1f000000408) (unpack 100
    0x00001d4f7b01000004a8001a4b000001d4f7baa01b100e01a0001000004780001f01a700000478110b001a0001f4a7bde2f0a340d010000045800001d4f01a001a4e0100000458030100000448051a4e110000004581d0d3b000000478470b0100000428))) (unpack 100 0x0))) (.cut .a 0 (unpack 100
    0x00001c01e01cad01f01c01000004d80301000004b8b000004c8150c0301000004b8b000004c801c180e010000049800001c4e01c01f01c0100000498001a4c001a0001f400000478ec140e380a3d0d01a00001e01d7f0100000458001a4e01a0501000004280000d75a8e150a1a0d3b0a400c0100000408ee0000004e8) (.cut .t 168 (.cut .t 94 (unpack 100 0x0) (.cut .a 0
    (unpack 100 0x05010000077800001f4d0100000748110000007581d0c00001c01f7d001375a0001375a8c01000007382500000075801c340e01a000301000006d8b000006e8150c0001000006c8b000006d801c180e360a3b0d0100000698000000d70100000638f00000648190e0010000060801eed2e0000006683a0cee000000788) (.cut .t 110 (unpack 100 0x0) (.cut .b 0
    (.cut .t 135 (.cut .a 0 (unpack 100 0x0001f01d010000079800001f4d700000768110e01000007580001e400000718ed400000007a8) (.cut .t 117 (unpack 100 0x0) (unpack 100
    0x001b01d01e01b01b01f01b01d01a0001f01d7aab010000085800001e4f01d0100000818140a190b00001f4b001b01f01bad000d75a0000d75a8b01a27000000818051000007e8bb400e01a00301a4b3001f4a7b01000007b80001f0100000788ea110b005001a400000778eb1100000078801b200e530a580d))) (unpack 100 0x0)) (.cut .t 126 (unpack 100 0x0) (.cut .t 0
    (.cut .a 0 (unpack 100 0x00000d701000008d8f000008e8190c0000d7001775a000d7001775acc01000008c8240000008e801c330e0100000888030100000878001a4c000011701a8c0100000818150a01c1d0e320000008883e0d) (unpack 100
    0x000001000008d8bbec00031a4c7b01000008e8000177001175a00177001175acc01000008b8240000008d8300b000177001175a00177001175acb01a001000008a8bb01a2d0000008d800100000878bb460c920e01aaa0d)) (.cut .a 0 (unpack 100 0x0000d701a000d70001e4c001c01c01e01cdf160a1f0d31a031a4c01a01c01e3d00000095801d) (.cut .c 0 (unpack 100
    0x000100000978001b01f01a0001e01f7aab01a190c0001e01c01f01ad00000978001a4c1d0b0100000958030100000928001a4c110000009381d0b00013701a01bb0000092801b180c00013701a01c01be0000092801b01c1e0eb2000000988) (.cut .t 145 (unpack 100 0x0) (.cut .t 0 (unpack 100
    0x000001d0100000988e00000998180b1d0c00001d4c7b01000009b800001f4c01d01a00001f4d7aac0100000978230000009982f0b00001a001a4bad01b01000009681a00000098803001375a3001375a8d120000009381e0b480c930e) (.cut .d 0 (unpack 100
    0x0000001b4d7c001d01c7b01b160f0001d01d7b01b01f100c01a0001f01c7aab00001c4b01b01f01c100a01b180d01a000001b01b01baf01b100d150a1a0c001375000009d8000001d4c7f001f4c001375a0001375a8d01c240a290bb6000000a0801b01c) (.cut .b 0 (unpack 100
    0x0000001d4e7baf01a001a4b000001b4e01b01bdf100a01b180d01a00001375a0001375a8d120a170b50000000a0801b) (.cut .a 0 (unpack 100 0x00001a4d001a01d7c01a13000000a08) (.cut .t 0 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0301a300001c4e7f001f4c100a150d01a0001f01a001a4dda100c34000000a68) (unpack 100
    0x000001c4d01caedb00001b4d7c00001c4b01b01c01b100d01c180e001d01c01eab01b350f0001b4d01e01b01b01f130c001175a0001175a8b0001175a01bbd31a0100000a580301a301a4b301a301a4bad160a1b0c0100000a48)))))))))))))))) (unpack 100 0x0))))))) (unpack 100 0x0)), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_19_47 : Covered 5 19 ⟨⟨6,0⟩,⟨4,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨27,30⟩,⟨31,372⟩⟩ :=
  bisect .s 28 node_19_45 node_19_46

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_19_48 : Covered 5 19 ⟨⟨6,0⟩,⟨4,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨27,30⟩,⟨22,30⟩⟩ := by
  refine ⟨(unpack 100 0x0), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_19_49 : Covered 5 19 ⟨⟨6,0⟩,⟨4,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨27,30⟩,⟨22,372⟩⟩ :=
  bisect .t 30 node_19_48 branch_19_47

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_19_50 : Covered 5 19 ⟨⟨5,5⟩,⟨4,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨27,30⟩,⟨22,372⟩⟩ := by
  refine ⟨(.cut .t 42 (.cut .s 0 (.cut .c 0 (unpack 100 0x0011000001b801100000168bc0001c4f001c01c01fae01a11a011a4c11000001a801100000188bc3609520000001d8) (unpack 100
    0x0001a001d01f01aac001a0001d01f7aac100e0001f4a01c01edd01a0501a50001f4e7aad100a150c010000024859000000288001000001e8bc301a30001f4c7aae30001e01c01caf01c100a01e180d01a0001a001a4e0001f4a01ead160a1b0c01000002680531a531a4d01ad00000208170c730901000001d8)) (unpack 100
    0x0500001d01f7cae01a001c01f01c01e0001f4c001f01c7e100a210d01a0301a3001e4a7dda100c010000021856000000258011000001d8bc501000002585001a001f01a7e001a01e7d16000000258220c010000023800001e4d11000001d8110000001e81d0c5c0911ad2000000268011000001b8bd)) (unpack 100 0x0)), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_19_51 : Covered 5 19 ⟨⟨5,0⟩,⟨4,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨27,30⟩,⟨22,372⟩⟩ :=
  bisect .a 5 node_19_50 branch_19_49

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_19_52 : Covered 5 19 ⟨⟨5,0⟩,⟨4,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨27,30⟩,⟨12,21⟩⟩ := by
  refine ⟨(unpack 100 0x1), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_19_53 : Covered 5 19 ⟨⟨5,0⟩,⟨4,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨27,30⟩,⟨12,372⟩⟩ :=
  bisect .t 21 node_19_52 branch_19_51

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_19_54 : Covered 5 19 ⟨⟨5,0⟩,⟨3,3⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨27,30⟩,⟨12,372⟩⟩ := by
  refine ⟨(unpack 100 0x01100000198), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_19_55 : Covered 5 19 ⟨⟨5,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨27,30⟩,⟨12,372⟩⟩ :=
  bisect .b 3 node_19_54 branch_19_53

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_19_56 : Covered 5 19 ⟨⟨5,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨31,36⟩,⟨12,372⟩⟩ := by
  refine ⟨(.cut .b 0 (unpack 100 0x01100000168) (.cut .t 130 (.cut .t 18 (unpack 100 0x1) (.cut .a 0 (unpack 100 0x01100000208030110000020801100000198bc41911a1e000000228219011a2197d360000002384209) (.cut .s 0 (.cut .t 27 (unpack 100 0x1) (.cut .t 0 (.cut .c 0 (.cut .s 0 (unpack 100 0x2) (.cut .s 0 (unpack 100 0x4) (.cut
    .b 0 (unpack 100 0x03010000022830001f01f7e11ad00000228170b01b110000020833000000238011000001c8bb) (unpack 100
    0x00001e4c7b01000002d80000d701a000d701a8e000d701a000d7001f4abe150b01a00001f4e7aab01a3d0000002d8490c0031a001c01f31aae031a031a4eac01a1f0a01c270b01000002880001f01e01c31a01a01c11000002181d000000248290b)))) (unpack 100 0x0000001f4e01d010000028814000000298200b250c419219)) (.cut .c 0 (unpack 100
    0x000001c4b7f01a000001c4b7faade001a01e7b00001b4f7a01e01b100c01b01c01b4200000030801b01c419219) (.cut .s 0 (unpack 100 0x2) (.cut .s 0 (unpack 100 0x4) (.cut .b 0 (unpack 100
    0x00001b01b7d01f01b000d75a01e31a031a4b01a00051a4e051a051a4eab130a180d310000036800001d01f01d01d01f51a130e31a031a4d210a260b01000003580001000003280001f01e51aa00000328140d01a26000000338320bb60000003b801b) (.cut .a 0 (unpack 100
    0x00001d4c00001d4e7c01c01d01c130f01a000001d4c7faade000d75a00001d4f000d75a0000d75a8e180000003b8240c310000039803100000398bd01a0501000003685301a301a4ea00000368140d230000003782f0c01aaf0000003c8) (.cut .t 103 (.cut .t 70 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x00001f4c010000052800001f4c31aaade0001f31a7a03100000508be170c01a0000d701a000d701a8e01a000d7001000004d8031a4e110000004e8210c3a0a3f0d01000004b80001d01f01a01e01a0001f01e700000478110d250000004a8310cc0000000538) (.cut .t 78 (unpack 100 0x0) (.cut .b 0 (.cut .t 0 (.cut .a 0 (unpack 100
    0x0001d01f01000005380001d01f7aae01a03000d75a01eb00000508150d39000000548) (unpack 100 0x00001b4d7f01b010000058800001b4d001b01d7f31a031a4b001175a200000005882c0e0001d01f31a001175a11000000588000117500000568fe2e0b01a05010000054800001a4b7aae001a01e7b200a250d0100000518)) (unpack 100 0x0)) (.cut .t 86 (unpack 100
    0x0) (.cut .a 0 (unpack 100 0x00013701a00137001f01d7aec01a0001f01d01c01ada100e01000005c80001000005c8031a4e110a160c01000005a8050100000598001a4e001a01e7c1a0000005a8260d87000000608) (.cut .t 89 (unpack 100 0x0) (.cut .c 0 (unpack 100
    0x0000001e4c7b01b01c100f001c01f7b01c01b01000006080001b01f01c01b01a100a150e0001c01f01c01ada01e130b001000005e801e01b110c000001f4c01000005c8110e160b00001b01b7f01a0001f4a7b01a190e001f01000005c8051000005a8be1b0b3d0c5c0ad3000000618) (.cut .t 94 (unpack 100 0x0) (.cut .t 0 (unpack 100
    0x00301a01a7eab030001f01d7b010000060814000000618200e300100000608b0000061800013701a8abe220b4b0c) (.cut .b 0 (unpack 100 0x0000d701a000d701a8b120a01e01b) (.cut .a 0 (unpack 100 0x0000001d4e7c01cdf001c01e01c01c01f100d000d75a0000d75a8c01a3800000065801e) (unpack 100
    0x0000001c4b7dae0001b4d001b01d7e100c001d01e01cab01b01c330f001d01e01c01c01f100b01d01c01a000001f4d7caadb010000065800001f4b0001b4c01f01bdd000d75a0000d75a8c01a0000d701a800000648120b400000006584c0e))))))))))))) (unpack 100 0x0))))))))) (.cut .t 94 (.cut .t 25 (unpack 100 0x1) (.cut .c 0 (.cut .t 46 (.cut .b 0
    (unpack 100 0x011a01100000228b9011000001b8011000001b8b9180b) (.cut .a 0 (unpack 100 0x011a01100000228b9) (.cut .s 0 (unpack 100
    0x000001f4b01bac01b01f130e001c01f01eab01c000d75a01a0000d701a000d7001f4abe000d7001f4a01eec250000002d8310b01a00001b4f01e31a031a4b01a00001f4e7aab220a270c010000028800001c01c01fae01c01000002880001f01e7aac26000000298320b0100000268) (unpack 100
    0x00000001b4c01b01c01b100f150e31a001f01e31aab001b01f01e31a031a4b130c01a00001e4c7aab01a0001a001f01e01f01e0001f4e7a160b1e0a230c0100000268830000002b800001c01f7e01c0100000268001a4c1d000000278290b2190100000248c90000002d8)))) (unpack 100 0x0)) (.cut .t 36 (unpack 100 0x0) (.cut .b 0 (.cut .a 0 (unpack 100
    0x00501a501a4da000002682191700000027800001f4e01a0001f01e7aad01a190000002882509) (.cut .s 0 (unpack 100
    0x000001d4e01b01b01b01d130f0001d4e01d01fdb51a051a4e051a01e7b01a0301a301a4baadd01000003480301a01a0001f01e01aaadd16000000368220b01000003280501000003085001a001a4ea00000308140d230000003182f0b01000002e8c2000000388) (unpack 100
    0x000001d4b01f01e01a00001f4e7aab01a00001b01b7f01e51a051a4b160a1b0d0510000031801deb01a00000d75a0000d75a8d120000002e81e0b01000002c87d0000003482198c000000368))) (.cut .a 0 (.cut .s 0 (unpack 100
    0x00051a4e051a051a4eac31a0531a531a4ca00000378140d01000003580001f01a0001f4a7e01a0001f01a0001f4a7e100a150d2c000000358380c01000003187e000000388) (unpack 100
    0x00001a0001c4d01c01f01a100e001a01e7c01a0001a001c01f01aae001a01e7c190a1e0d01a0501000003085001f01a001a4ed00000308170d260a2b0c01000002e88200000035821991000000378)) (.cut .s 0 (.cut .t 65 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x00001d4e001d01e7c01c01d01f01c01000004d8031a4e01a000001f4a7eaadc01000004980000100000488be00100000488001a4e110c230000004982f0d01000004680001d01f01000004580301a400000458ee01a0501a01e7aad300000004683c0cc50000004e8) (.cut .t 72 (unpack 100 0x0) (.cut .b 0 (.cut .t 83 (.cut .a 0 (unpack 100
    0x00001175a0001175a8e01000004c80001a0001f4a7ed000004a8170d370000004e8) (unpack 100 0x0001d01e7b01d01f01a0001d01f7aab01a00001b4d0001d4b01b01b01d100f01b1e0a230e31000005080001d01f31a031a4e100a150b01a0000d701a000d70001b4f01baa110e01a000d7001f01000004d8031a4e140000004e8240b480a4d0d01000004b8)) (unpack 100 0x0))
    (.cut .t 80 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x00001d4f31a031a4c001175a0001175a8e01a000117010000055800001d4f7aae1b000000568270c0100000538000100000528001a4e001a01e7c1a000000538260d83000000588) (.cut .t 83 (unpack 100 0x0) (.cut .c 0 (unpack 100
    0x00001c4b0001e4c001e01c7b01b01c01b190f01c01b010000058800001b4c01b01f31a031a4c031a01c7b1f0000005882b0e031a01e7b031a01e01bac00001170100000558fe120b0001170100000558fe00117010000055801e120b280c430abf000000598) (.cut .t 87 (unpack 100 0x0) (.cut .t 0 (unpack 100
    0x00501a01a7eab050001d01f7b01ad00000598170e5001a40000059800001d4f7aae1a0b3a0c) (unpack 100 0x00001b4f001b01f7d100c01a001f01d01c01adb01a0001b01c01b01d01f00001c4b001b01c01bad130f180a0001b01d01faadc01b31a410000005d84d0e00001c4d001c01d7f01c31a160a01e1e0b00001d4e01b01b01b01d01f31a031a4b1f0a01e01b2a0c)))))))))))
    (.cut .t 90 (.cut .t 59 (unpack 100 0x0) (.cut .s 0 (unpack 100 0x2) (.cut .a 0 (unpack 100
    0x000001d4c01c01d01f01c01000004581d0e0301a4000004580001f4a7e170c01a0050001c4f000d75ae00000428180e5001f000d75ab000004280000d75a8e1f0c400a450d01a00001d4f01a00001f4d01d01fda100e01000003e80001f01a001a4e01a100000003e81c0d480a4d0cdd000000468) (.cut .t 84 (.cut .t 66 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x000001f01e7b01bdd01f01a000001e4d01dafda100b01a00001f4b7aae00001d4f7a01edb01a000001b4e01b01b01b100f01a001a4b01e01a00001f4e7aab300a350d01000004580001000004580001f51a051a4eda100d1f0a240bb60000004b8) (.cut .t 72 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x0000d701a000d70001d4f001d01f7c100a190e01a000011731a8ebaec01a0001000004a80001f01c01aa000004a8140e001a01e7c2c0a310d700000004f8) (.cut .t 75 (unpack 100 0x0) (.cut .c 0 (unpack 100
    0x03000d75a3000d75a8b01a001a4e001a01e7b01a0001000004d8000011731a8bb000004d8150e00011731a8000004d801e150b3d0000004e8490c74000000508) (.cut .t 78 (unpack 100 0x0) (.cut .t 0 (unpack 100 0x000100000508be000100000508beeb00001d4f7b0100000508003000d75a8bb00000508150e001000005080000d75a8e150b460c) (unpack 100
    0x0001b4d000001d4e01dab01b100c01b01d1b0f01c01b000001d4f7cabda01a0000001b01b7f01b01b100d150c001d01c7b01b01c01b01d01f01c000001b01b01bac01b100d150f001b01d01fac260a01b620000005386e0e0001d01f01caa01e100b01c))))))))) (unpack 100 0x0))))) (unpack 100 0x0)))))))) (unpack 100 0x0))))) (unpack 100 0x0))), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_19_57 : Covered 5 19 ⟨⟨5,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨27,36⟩,⟨12,372⟩⟩ :=
  bisect .s 30 branch_19_55 node_19_56

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_19_58 : Covered 5 19 ⟨⟨5,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨27,36⟩,⟨7,11⟩⟩ := by
  refine ⟨(unpack 100 0x1), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_19_59 : Covered 5 19 ⟨⟨5,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨27,36⟩,⟨7,372⟩⟩ :=
  bisect .t 11 node_19_58 branch_19_57

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_19_60 : Covered 5 19 ⟨⟨5,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨27,36⟩,⟨373,0⟩⟩ := by
  refine ⟨(unpack 100 0x0), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_19_61 : Covered 5 19 ⟨⟨5,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨27,36⟩,⟨7,0⟩⟩ :=
  bisect .t 372 branch_19_59 node_19_60

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_19_62 : Covered 5 19 ⟨⟨4,4⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨27,36⟩,⟨7,0⟩⟩ := by
  refine ⟨(unpack 100 0x011a), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_19_63 : Covered 5 19 ⟨⟨4,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨27,36⟩,⟨7,0⟩⟩ :=
  bisect .a 4 node_19_62 branch_19_61

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_19_64 : Covered 5 19 ⟨⟨4,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨37,54⟩,⟨7,0⟩⟩ := by
  refine ⟨(.cut .a 0 (unpack 100 0x011000000d8) (.cut .t 81 (.cut .t 9 (unpack 100 0x1) (.cut .b 0 (unpack 100 0x0110000012801100000148b9) (.cut .s 0 (.cut .t 16 (unpack 100 0x1) (.cut .a 0 (unpack 100 0x011000001e8) (.cut .t 22 (unpack 100 0x1) (.cut .s 0 (.cut .t 24 (unpack 100 0x1) (.cut .c 0 (.cut .t 42 (.cut .s 0
    (unpack 100 0x3000001f4e7bacda3001f01e01caadb01a000001b01b01bafde001f01e7b01a01b1f0a240c010000026800511a4c700000268110b110000024801100000208bb01100000208011000001a8bb180c) (unpack 100 0x30110000027801100000248bb41911000002182500000029801100000208bb0110000020801100000198bb180c)) (unpack 100 0x0)) (.cut .t 33
    (unpack 100 0x1) (.cut .s 0 (.cut .b 0 (unpack 100 0x00001d4b01f01a00001d4b01faade0001f4a01eab51a051a4d01a00001f01a0001f4a7e100d150a1a0b01000002e80001f01e01000002d80000d70001f4e7ae000002d8180d2d0000002e8390b01000002b8a30000003380511a511a4d110000024814000000268200b) (.cut .a 0 (unpack 100
    0x00001c4d01c01f01e01a0001e4a7c01a51000003180001f01e51a051a4c100a150d010000030800001f01a7e01dd00000308170c01000002e871000000348) (.cut .t 59 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x0300001d4f7caa51a051a4e01000004280501a5001d01f7aae100a150c01000004180000d701a000d70001f4e7aec18000000418240d01000003f800001d01f7e01000003d80001f01e7aad200000003e82c0ca5000000458) (.cut .t 64 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x000001b01b7d01f01a00001d4f7aab1c0e00001d4f7a01edb010000046800001b4f01b01000004580301a400000458ee0301a40000045801e110b39000000468450d01000004380301a3001f4a7e01000004380001e01f000d75a0000d75a8e180a1d0d38000000458440bd50a) (.cut .t 70 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x00011731a01a000001d4f7caade01a0001f01000004a8001a4e140000004b8200c01000004880001f01c01a001a4e01a0001f01a01ea00000488140c2b0a300d7f0000004d8) (.cut .t 72 (unpack 100 0x0) (.cut .c 0 (unpack 100
    0x000001c01e01cab01c01b130f01c01b001175a31a00011731a0011731a8b120000004d81e0e031a01e7b031a01e01bac000001c4f001f4c01000004a8170e1c0b0001b01f01a0001f4a7b01a160e0001a4000004a8001a4e140b330c580abb0000004e8) (.cut .t 0 (unpack 100 0x0) (.cut .t 0 (unpack 100 0x0000001d4f7b001175a110e0001175a0001175a8e120b2c0c)
    (unpack 100 0x0000001f4e7cab0001b01b7e01b01b100c01b240d000001b01b7c01bde100d001e01d7c001c01e01d01cdb01b01c01b01d390f01c01b010000050803000d75a3000d75a8b120000005081e0e03000d75a80000050801e150b0000d75a01e01bec))))))))))))) (.cut .b 0 (unpack 100
    0x0000001f4e7b01000002d80000d701a000d701a8b120000002d81e0d0000d701a8000002d801d150b01a0001d400000298eb01000002886c0000002e84197b00000030801100000258bb) (.cut .a 0 (unpack 100 0x000001d01c7f01e01c01a00001f4e001f01e7c100a150d01000002d800001f4e01a00001f4e7aad160a1b0c01000002a85f0000002f84196e000000318) (.cut
    .t 77 (.cut .t 53 (unpack 100 0x0) (.cut .s 0 (unpack 100 0x4) (.cut .a 0 (unpack 100 0x000001c4d01caf01a00001d4c0001d4c01d01cdf160a1b0e01a000001d4f7eaadc01a0000d731a000d731a8c120a170d01000003880001f51a051a4e31a031a4d16000000388220c8f0000003d8) (.cut .t 70 (.cut .t 57 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x00001f4b01a000001b01b01baddf001d01f7b190a1e0e0001d01f7a01edb01000003e800001f4b01a001a4e01a0001a001a4ea000003d8140b2b0000003e8370d01000003b800001d01f01aae01a0001f000d75a0000d75a8e150a1a0d2e0000003d83a0bc8000000408) (.cut .t 62 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x0501a5001d01c01faade000d75a0000d75a8c01a000001c01c7f01ade001a01e7c190a1e0d49000000438) (.cut .t 64 (unpack 100 0x0) (.cut .c 0 (unpack 100 0x000001c4e01c01cdb01f01c01b51a051a4e01a0501a01e700000438110b000d750000041800001f4b000d75a0000d75a8e0000d75a01ebb250a2a0c76000000448) (unpack 100
    0x0000001b4c01baddf0001b4d01fac001d01f01cab280e0100000458001d01f01c31a031a4e01a160b51000004380301a300001d4f7baade51a30001d4f51a051a4e100000004481c0b36000000458420c0100000428))))))) (unpack 100 0x0))))) (unpack 100 0x0)))))))) (.cut .t 69 (.cut .t 0 (unpack 100 0x1) (.cut .c 0 (unpack 100
    0x0110000025801b01c0110000026801b01c1109) (.cut .s 0 (.cut .b 0 (.cut .a 0 (unpack 100 0x0) (.cut .t 0 (.cut .s 0 (unpack 100 0x0001b4f001b01d01b01fde01b000d75a01a0000d701a000d7001e4abb150000002d8210d01000002b800001f4e01a00001f4e7aad160a1b0b01000002a80001f01e01da00000298140b1100000288) (unpack 100
    0x0001b01d01b01f01e01b000001d4f7eabda31a0001f01e01b01b01b01b01b01f01e31a031a4b250000002b8310d11000002980311a311a4daadb110000028801100000288bb11a8d0000002c8)) (unpack 100 0x0))) (.cut .a 0 (unpack 100
    0x00000d7000001d4c7faeda000d7001f01e7aec01a000001c4f7e31a001f01e31aac190a1e0d110000029801100000298bc11000002886a0000002d800001f4e7c000d75a0000d75a8d01000002c80031a031a4daadc01000002983e09b80a) (.cut .t 48 (unpack 100 0x0) (.cut .s 0 (.cut .a 0 (unpack 100
    0x00000d75a001c01f000d75aee0000d75a01ebc01a0301a301a4caadd01000003780030001f4e7aad010000034817000000368230c680000003b8) (.cut .t 56 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x0000001d4f7bae0001d4f01eab01000003d80001f01b01a0001b01f01baade01a00001f4e7aab01a2b0000003d8370d0001d01f01e01a01a100000003c803100000398bd290b8b0a) (.cut .t 61 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0000d70100000408000d70001d01f01aaed000004081b0c01000003e80001c01f01e01a0001e4a7c160a1b0d570a) (unpack 100
    0x301a3000001b4c01baddf0001b4d01fac001d01f01cab280a2d0e01a3001d01f01c51a051a4e01a16000000448220b0501a500001d4f7baade130a00001d4f01ea00000428140b300c01a0001c01f01b000d75a0000d75a8e0000d75a01ebb01c00001a4e001a001a4eab130c180a47000000428530d01000003e8)))))) (.cut .a 0 (unpack 100
    0x0051a0001d4c01f51ade051a01e7c31a031a4d01000003580001f01e01000003380001f01e51aaadd200a250c58000000388) (.cut .t 64 (.cut .t 54 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x000001b01b01baddf001d01f7b000d75a0000d75a8e31a0000d731a8000003a8120b01a0301a51a700000398110d00051a4e7a01ddb6a0a) (.cut .t 57 (unpack 100
    0x0) (.cut .a 0 (unpack 100 0x00001d4c01f01e01a01a0001f01a0001f4a7e100000003d81c0c01a000001f4c01f000d75a110e0000d75a01ebc230a280d620000003e8) (.cut .t 59 (unpack 100 0x0) (.cut .c 0 (unpack 100
    0x000001b01c7f001c01c01fab160e01000003d8000001c4f01aaed000003d8170b000001b4f001f4b01a100e150000003d80001e4a7b2a0c6e0000003e8) (unpack 100 0x001a000001c4b7d001b01d7c130f001c01f7b01a240e00001e4c01cad01c01f01a0001c01d01c01fda100e2a0b01a00001f4b01e01a001a4b130000003f81f0c01a))))))) (unpack 100 0x0))))))) (.cut
    .b 0 (unpack 100 0x011000002a801b) (.cut .a 0 (unpack 100 0x012194000002b8) (.cut .t 62 (.cut .t 47 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0301a3001e4a7c01a01a0001c01f01e01a0001e4a7c01a19000000348250d01000003180501a501a4da00000318140c5e0a219) (.cut .s 0 (unpack 100 0x2) (.cut .t 61 (.cut .t 51 (unpack
    100 0x0) (.cut .b 0 (unpack 100 0x000001d4f7b51a0001b4d01f01b51a100e051a01e7b0100000368030100000358b00000368150d030100000358b000003680001e400000348ed250b760a) (.cut .t 54 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0000d731a000d731a8c01a00051a4e051a051a4eac130a180d310000003a8) (.cut .t 56 (unpack 100 0x0)
    (.cut .c 0 (unpack 100 0x0000001e4c7b001e01b01b01bdc01b01c1f0f00001f4e7c01c01c01f130b000d75a0000d75a8e31a031a4b031a031a4bac610000003b8) (unpack 100
    0x000001d4c7fab01a0001b01d7c001b01c01b01d01c100f01b000001d4c7fabda300e000001c4d01cafda01e130b0000001e4d7b01b01b01d130f01b1b0a01e01b260c000000d75a8e0000d75a0000d75a8e120b210c260a3100000398))))))) (unpack 100 0x0))))) (unpack 100 0x0))))))) (unpack 100 0x0)))))) (.cut .t 59 (.cut .t 16 (unpack 100 0x1) (.cut
    .a 0 (unpack 100 0x01100000188011a49) (.cut .s 0 (.cut .t 22 (unpack 100 0x1) (.cut .c 0 (unpack 100 0x01100000238) (.cut .t 29 (unpack 100 0x1) (.cut .s 0 (.cut .b 0 (unpack 100 0x0110000029801100000208bb) (.cut .a 0 (unpack 100 0x01100000298) (.cut .t 45 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x000d60001c01f01e01a00001d01f7eaadc01a51000003180001f01e51a051a4c100a150d01a0001000002f8001a4d110a160c5f0000003486b09) (.cut .s 0 (.cut .t 49 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x03010000035830001b4f01e01a0001f01e7aab01a1c000000358280d00001d01f7e01000003381400000034800001f4e700000328110d350b700a)
    (.cut .t 53 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0051a001d01f01e51adc31a031a4d1c0a) (unpack 100
    0x00001b4d7c0001c4b00001b01b01bae01b100c0001c01c01cae01c01c01c01e01c1c0b01b01c01b3e0d01c4c0f001d01c01fab000d75a0000d75a8e31a0000d731a8000003a8120b031a031a4bac01a03000001c4f7eabda30001f01b7e01bda100c51a27000000398330d3100000368))))) (unpack 100 0x000d6)))))) (.cut .b 0 (unpack 100 0x01100000288011000001f8bb)
    (.cut .a 0 (unpack 100 0x01100000288) (.cut .t 56 (.cut .t 42 (unpack 100 0x1) (.cut .s 0 (.cut .a 0 (unpack 100 0x0501000003085001a001f01e01aac100000003081c0d11000002e8011000002e8bc42000000318) (.cut .t 0 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x0000001f4e7dab001b01d01baf01e01a001a4b01a00001b4f001b01b01fae51a051a4b1c0a210d0510000031801deb5d0a) (unpack 100 0x000001b01d7caf0001d4c01fab190e51a0001c01c7d01c01f01e51a160b051a01b7c01000003680301a301a4b301a301a4bac01a19000000368250d0301a301a4c01ad000003680001c01f01e0001f4e7a01c160a1b0d360b0100000338))))
    (.cut .a 0 (unpack 100 0x010001f4e11a011a4c11a011a4d11a011a4c2209270a) (.cut .t 54 (.cut .t 45 (unpack 100 0x1) (.cut .s 0 (.cut .b 0 (unpack 100 0x0501a501a4d11a5011000002f8011a4d110000003081d0b2e0a) (unpack 100
    0x301a301a4b301a3001f01e7aab100c01a01a3001c01b01f01e00001c4b0001c4b01c01bdf160e1b0a01b01c0001a001e01a7bdc100a46000000358520d510000031800001d4c01f01e01a00001f4e7aac01a0001f01e51a051a4c100a150d38000000348440b0100000308)) (.cut .b 0 (unpack 100 0x05110000030851100000308bd11000002e851100000308bb2f0a) (.cut .t
    48 (unpack 100 0x1) (.cut .a 0 (unpack 100 0x000001c01d01cafde01a00001d01f7eaadc51a051a4d2b0a) (unpack 100
    0x301a30001c4f00001c4f01c01cdd01c01f160e210a260b30001d4b001b01d01baf01e160a01b1e0c0000001d4b7fae001f01e7b160c1b0a01a00001b4c01b01c01b01f01e01a000001e4c7f001c01f7e130a180b00001b01b7f001b01b01fae160a01b1e0c00001f01e7bacda66000000348720d5100000318)))))) (unpack 100 0x0))))) (unpack 100 0x0)))))))) (unpack 100
    0x0101100000328011a4b419110000028801100000268bb2b09101100000258011000001e8bb18091d0c11000001b801100000208bd110000015872000000338)))) (unpack 100 0x0))))) (unpack 100 0x0))), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_19_65 : Covered 5 19 ⟨⟨4,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨27,54⟩,⟨7,0⟩⟩ :=
  bisect .s 36 branch_19_63 node_19_64

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_19_66 : Covered 5 19 ⟨⟨4,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨55,0⟩,⟨7,0⟩⟩ := by
  refine ⟨(unpack 100 0x01100000208011000000a8bb011000002e8011000000b8bb1809), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_19_67 : Covered 5 19 ⟨⟨4,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨27,0⟩,⟨7,0⟩⟩ :=
  bisect .s 54 branch_19_65 node_19_66

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_19_68 : Covered 5 19 ⟨⟨4,0⟩,⟨2,2⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨27,0⟩,⟨7,0⟩⟩ := by
  refine ⟨(unpack 100 0x0), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_19_69 : Covered 5 19 ⟨⟨4,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨27,0⟩,⟨7,0⟩⟩ :=
  bisect .b 2 node_19_68 branch_19_67

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_19_70 : Covered 5 19 ⟨⟨3,3⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨27,0⟩,⟨7,0⟩⟩ := by
  refine ⟨(unpack 100 0x0), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_19_71 : Covered 5 19 ⟨⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨27,0⟩,⟨7,0⟩⟩ :=
  bisect .a 3 node_19_70 branch_19_69

set_option maxHeartbeats 600000 in
private theorem branch_19_72 : Covered 5 19 ⟨⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨13,0⟩,⟨7,0⟩⟩ :=
  bisect .s 26 branch_19_44 branch_19_71

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_19_73 : Covered 5 19 ⟨⟨2,2⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨13,0⟩,⟨7,0⟩⟩ := by
  refine ⟨(unpack 100 0x0), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_19_74 : Covered 5 19 ⟨⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨13,0⟩,⟨7,0⟩⟩ :=
  bisect .a 2 node_19_73 branch_19_72

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_19_75 : Covered 5 19 ⟨⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨6,12⟩,⟨7,0⟩⟩ := by
  refine ⟨(.cut .a 0 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (.cut .a 0 (unpack 100
    0x00001c01e7d001c01e01d01c01c01e01d160f01c010000010800001e01d7f01ada100c000001d4c01c01ddf01c01a160a0001f4000000e8ec2b0e01000000d800001000000d8bc0301a4000000d801c110e230a280d01000000b80001f01a001a4e0001f4a01ead01a1c0000000a8280ce000000011801c) (.cut .b 0 (.cut .a 0 (unpack 100
    0x000001d4f01aae001f01a0001f4a7e100d21000000088) (unpack 100 0x000001d4f7b01a00001d4f7aab0100000118001a4b00001a4b7a0001d01f7000000f8110b1f0e01000000e800001e01b7f01a00001e4f7aab01b01a00001f4b31a031a4b100a150e38000000108440d01000000c80001f01000000d8001a4e01a00001a4e7aad230000000e82f0b0100000098e5000000138))
    (unpack 100 0x0))) (.cut .a 0 (unpack 100 0x000001e01c7d01cdf01e01c11a011a4d11a01c2500000009800001d4c01f01e01a00001d01f7eaadc0001c01f01eaa01c100d01a01100000078bc430000000a84f0901c) (.cut .b 0 (unpack 100
    0x0000001d4b7fae001f01e7b01d110000008801100000088bb3000000009801b000001d4b7f001f4b01a000001b4d001d4bdf001f4b160a1b0e0001f4a01eab01a000001f4b01fae001e01f01eab190a1e0d01a000001f4e11aadda100b7a0000000b801b8909) (.cut .s 0 (.cut .a 0 (.cut .t 0 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x000001d4e7f01a00001e4f7aad0100000c480301a01d700000c08110e0100000be80001770100000b0805100000ad8be1c000000b18280d0100000ac80001f01d01000006680001f400000618ed210000006782d0e010000060800001f4e01000003d800100000308be1e0000003e82a0d01000002f8eb000000c68) (unpack 100 0x0))) (unpack 100 0x0)) (unpack 100
    0x00000001d4f7e01000004780001f01e7aad01000004580051a01d700000388110e01000003680001000002780001f400000228ee1b000000288270d01000002187e0000004888a0c01a920b))))) (.cut .a 0 (unpack 100 0x00110000007801100000088b9180901c) (.cut .b 0 (unpack 100 0x0110000007801b0110000007801100000088b901b1b09) (.cut .s 0 (.cut
    .a 0 (.cut .s 0 (.cut .t 0 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x00001f4d01000001c800001f4d7000001a8110e01000001980001a0001f4a7ed00000168170d0100000148550000001d8) (.cut .t 0 (unpack 100 0x0) (.cut .t 0 (unpack 100 0x00001f01e01000003d800100000348be0100000338280c2d0d) (.cut .c 0 (unpack 100
    0x0001c31a031a4e01000006d805000d75a5000d75a8e120a170c01000006a800013701a00137001f4abe15000000608210c01000005e80501a01a00100000528bc010000051801c01000004b82b000000558370ea60000006f801c) (.cut .b 0 (unpack 100
    0x0301a01d0100000be800031a4d7aae0100000bb8050100000ac800100000aa8be18000000ad8240d0100000a9800001f4d01000007b8000137500000748fd220000007c82e0e010000073895000000c08) (.cut .t 0 (unpack 100 0x0) (.cut .t 0 (unpack 100 0x0) (.cut .d 0 (.cut .t 1233 (.cut .b 0 (unpack 100
    0x0001f01d0100001bb80001f7500001b68fd0100001b580001f400001618ed010000160846000001bc8) (.cut .t 597 (unpack 100 0x0) (.cut .c 0 (unpack 100 0x0002570100002cf800100002cb8bc0100002ca803100002b48bc0100002b3801c40000002d08) (.cut .t 885 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x0031a031a4d01000038c80001f400003768ed240000038e8) (unpack 100 0x30100004d080001f70100004ce8f00004cf8190d001a01d7c0100004cb8000001d75a8db00004c08150c0100004bd8030100004a4801c0100004a1801c1b000004a58270d01000049580001d701000047f80001375a8d01000047d801d26000004808320c0100004588)))))) (unpack 100 0x0))
    (unpack 100 0x000001e01f001175a01001260180001f400125fa8ee0100125f980001f7500124c98fe0100124c8801e01000fea080010002bbb8be010002bba8710001260387d0d01a850c01a)))))))))) (.cut .t 121 (.cut .t 16 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x0001a001a4e01000001480001e400000118ed24000000168) (.cut .t 33 (unpack 100
    0x0) (.cut .c 0 (unpack 100 0x0001e01c01f01a00001e4f7aac010000032800100000308bc01a00001f4c01000002d801c140000002e8200e01000002b80501000002580001f400000228ee1b000000268270c8c000000348) (.cut .t 54 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x0001d01000003e80051a01d700000388110e23000000408) (.cut .t 79 (unpack
    100 0x0) (.cut .d 0 (unpack 100 0x0001f01d01c01000005e800001d4f7aac01000005c8050100000598001a4c110000005a81d0d01000005780003100000508bde00000538180c710000005f8) (unpack 100
    0x00001d4c01f01dde001f01d01eac51a010000077800001f4d01a001a4e100a150c0100000748030100000708031000006e8bc18000000718240d01000006d800011701a00117001f01d7aee010000066800001f4e700000618110d37000000688430c01a))))))))) (unpack 100 0x0))) (.cut .s 0 (unpack 100
    0x00000001e4f01000010080000d7500000fd8fe0100000fc801e010000095839000001018450d01a4d0b01a550c01a) (.cut .t 0 (unpack 100 0x0) (.cut .b 0 (.cut .t 0 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x000117010000140801d01000013e80001d01f01000013b801d140a190e01000013880001f01000010e80001175000010b8fe1f0000010f82b0d01000010a8000100000b78000117500000a78fd1c000000b88280e0100000a6800001000003d8bee00000468180d01000003c8d8000001418) (unpack 100
    0x0000001f4e010000bc8801e010000bbd80001f40000a178ee010000a168001000017e8be01000017d84f00000bc985b0b600d01a))) (unpack 100 0x0))))) (.cut .a 0 (.cut .t 79 (.cut .t 13 (unpack 100 0x0) (.cut .s 0 (.cut .b 0 (unpack 100 0x0301a30001d4f7aae010000012800001f4e01000000f8110a160d34000000148) (.cut .t 30 (unpack 100
    0x0) (.cut .c 0 (unpack 100 0x0001000002880001f0100000278e00000288180c001a0001f400000258ec140e01000002480531a01e700000208110c5e000000298) (.cut .t 43 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x05010000030800000d701a8db000002d8150e24000000318) (.cut .t 59 (unpack 100 0x0) (.cut .d 0 (unpack 100
    0x00001c4d01f01c010000043800000d75a8abc0000d750000041801c120d01000004080001000003d801de000003e8180c600a) (unpack 100 0x000d701a000d7001d01f01eaa110c01000004d80301a01a0001e01f01eaadc160a1b0d01a0001d01e01f010000046800001e4f700000448110d29000000478350c0100000438)))))))) (.cut .b 0 (unpack 100
    0x0001d01f01e0100000108001000000e8bd21000000118) (.cut .t 49 (.cut .t 24 (unpack 100 0x0) (.cut .c 0 (unpack 100 0x0531a01c01a00001c4f01a001a4c100a150e01a0001e400000198ec36000000208) (unpack 100
    0x501000003085001f01a0001f4a7c100000003081c0d01a00000d75a0000d75a8d120a170c01a00000d701a8c000d7001f4a01ced01000002b80301a3001f4a7dda100c390000002d8450e01000002880001f31a031a4d01a00001f4d700000218110e25000000248310c0100000208))) (unpack 100 0x0))))) (unpack 100 0x0)) (.cut .t 0 (unpack 100 0x0) (.cut .s 0
    (.cut .b 0 (.cut .t 0 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0001d01f01d01a31a0001f31a031a4dd00000858170e01000008380001f01a001a4ed000007c8170d01000007a8000117010000067803100000628bd1c000000688280e010000061803010000035801e010000030818000000368240db8000000868) (.cut .t 0 (unpack 100 0x0) (.cut .c 0 (.cut
    .a 0 (unpack 100 0x0001170100000d4803100000d28be0100000d1803100000938be01000009283d000000d58) (unpack 100 0x000001f01000180b8e000180c8180b01a030100005d28b00005d38150b01a01a3f0e0001e0100020a98031000205e8be01000205d801e010001746832000020ab80001f0100001c68e00001c78180e5a0b01a01a)) (unpack 100 0x0))))) (unpack
    100 0x0)) (.cut .b 0 (.cut .t 0 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0000d7010000040800001e4f7aad01000003e80001f01000003a801d110000003b81d0e010000038805010000025801e010000023818000000268240d78000000418) (.cut .t 0 (unpack 100 0x0) (.cut .c 0 (unpack 100
    0x0001f01b000d75a01b01a00001f4b7aae01a0001e4a7b01a0001e400000af8eb0100000ae801b0100000a0800001b4f01a001a4b51a051a4b01a01b0100000868051000007e8bb01000007d8400000008b84c0e001000008080001f400000698ee1b0b0100000688cf000000b8800001a4e700000508110b) (unpack 100
    0x000001e4d0100002dd800100002ce8bd0031a031a4d0100002c9814000002cb8000257500002bc8fd310e0100002bb80000d701000020380001f400001fa8ee1f0000020482b0d0100001f98030100001418051000013f8bd01000013e800100001108bd2f0000014283b0e01000010f8df000002de8eb0b))))) (unpack 100 0x0)))))))))), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_19_76 : Covered 5 19 ⟨⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨6,0⟩,⟨7,0⟩⟩ :=
  bisect .s 12 node_19_75 branch_19_74

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem accepted_5_19 : Covered 5 19 (initial 5 ⟨2,0⟩) :=
  branch_19_76

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_23_0 : Covered 5 23 ⟨⟨4,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨10,11⟩,⟨8,0⟩⟩ := by
  refine ⟨(.cut .a 0 (.cut .t 22 (.cut .b 0 (unpack 100 0x011a0001f01e01000000b80001f01e11aa000000b8140d11a2c0000000c83809) (.cut .s 0 (unpack 100 0x001c01000001580031a031a4ca00000158140e010000013800001f01e7d01f01a01e01a16000000138220c0001c01f01a0001f4a7c01e01a01000001082300000013800001f4e700000108110c440d01000000f8)
    (unpack 100 0x0301a300001c01c7daf01c100a150e01a01a0001f01e0100000108110a160c0001f01c01e0100000108140a0001f01e7000000f8110c2e0d01000000e879000000148))) (unpack 100 0x0)) (.cut .t 0 (unpack 100 0x0) (.cut .b 0 (.cut .s 0 (.cut .t 53 (.cut .a 0 (unpack 100
    0x00301a4e01000001680031a031a4e010000013814000000158200d35000000188) (.cut .t 27 (unpack 100 0x0) (.cut .c 0 (unpack 100 0x0501a501a4b0100000248030001f4b7a01a001a4b130a180e0301a01a7a01edb01a420000002680001000001d80001f4a7e140000001e8200b) (unpack 100
    0x001a001e01f01aab00001e01b7faa01b100d01a00001d01e7f01a01d100a150b01000003180001f01b01d01a0001f01d7aab01000002d8230000002f82f0e0001f01d01000002e8110000002f8031000002a8be2a0b01000002980003100000238be010000022818000000268240b)))) (unpack 100 0x0)) (.cut .t 43 (.cut .a 0 (unpack 100
    0x0001e01000001580001a0001f4a7e01a100a150d27000000168) (.cut .t 0 (unpack 100 0x0) (.cut .c 0 (unpack 100 0x0531a531a4b01000001e800001f4b01000001d8110000001e81d0e001000001e8001000001c8be180b01000001b85b0000002080001f01a01ea000001a8140b) (unpack 100
    0x0001e4b01f31a031a4b031a01b7d01a0001d4a7b0100000288000001d4b01baf01b01d51a051a4b01a1f0a240e001000002680001f01d700000248110e200b01000002380001e01000001e8e00000208180b)))) (unpack 100 0x0))) (.cut .s 0 (.cut .t 0 (unpack 100 0x0) (.cut .a 0 (.cut .t 304 (.cut .t 48 (unpack 100 0x0) (.cut .c 0 (unpack 100
    0x000001c4f01aae001a001a4eac01a051000005a8bc0100000598000100000508b00000518150c00011731a01a0001f4a7c01000004a81e0000004d801c2d0e0100000458870000005d805010000036801ee00000378180c) (.cut .b 0 (unpack 100 0x000001f01e7aad01000005b80001000004d8031a4d110000004e81d0e01000004b8420000005e8) (.cut .t 135 (unpack 100
    0x0) (.cut .d 0 (unpack 100 0x00001f4c51a001c01f01c51add001775a0001775a8c0100000b080001f01d0100000a9811000000aa81d0c0301a3001f4a7c0100000a78170a00100000a18bc290d0100000a080003100000888bde000008e8180ca8000000b38) (.cut .t 195 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x0000d70100000d2801e0100000d08000100000c5801ee00000c68180d38000000d38) (.cut .t 253 (unpack 100 0x0) (.cut .c 0 (unpack 100 0x00001f4c010000114800100001108be0010000110801eec01000010d8380000011580001e400001008ec) (unpack 100
    0x03001175a8c3001175a01cbd01000012e80000013701a8000012a8120c00013701a8000012a80001f4a7c1b0d01a390000012b8450e00001375a01d0100001298150000012b80001d400001268ee310c01000012580001a01d010000116800001a4d700001138110e0100001118300000011883c0c)))))))))) (unpack 100 0x0)) (unpack 100
    0x0000030100005968b00005978150c1a0e01a01a250b00000657010000ad58f0000ad68190b01a210e000100002118beeb01a01a0001d70100000ee800100000ec8be0100000eb8031000009a8be01000009983d000000ef8490b890cb70d01a))) (.cut .t 0 (unpack 100 0x0) (.cut .a 0 (.cut .t 130 (.cut .t 40 (unpack 100 0x0) (.cut .c 0 (unpack 100
    0x0000d7010000040800001e4f01000003b8110000003c81d0c030100000388b0000039801c180e0100000358560000004180000d701a01000002b801e150000002d8210c) (.cut .b 0 (unpack 100 0x0501a000d75a0000d75a8d01000004080000d731a000d731a8d120000003a81e0e01000003884b000000438) (.cut .t 86 (unpack 100 0x0) (.cut .d 0 (unpack 100
    0x000001d4f7c0100000658001a4c00001c4f31a031a4c01a130a01c1b0d01000006080001d400000588ec53000000668) (unpack 100
    0x001c01d01f01a00001c01d7faade00001e01d7faa01e100c01000008080531a531a4e01000007c8140000007e8200c00301a4e301a01e7c01000007b81a0000007d805100000788bc330d01000007780301a01000006c800001f4e700000698110d230000006e82f0c01a)))))) (unpack 100 0x0)) (.cut .t 0 (unpack 100 0x0) (.cut .c 0 (.cut .b 0 (.cut .a 0 (unpack
    100 0x00001375a0001375a8e0100000738001000005e8be01000005d833000000758) (.cut .t 598 (.cut .t 165 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x00001e4f0100000fb801e0100000f881e000000fc801e) (.cut .d 0 (unpack 100
    0x0301a301a4b01b010000108805100001058bb01000010480001f400000f98eb0100000f8801b0100000dd8550000010a8) (.cut .t 401 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x00017701000019980001f400001928ee1f0000019a8) (unpack 100
    0x001f01b01e01a01a0001f01e0001f4e7a100000025581c0b01a000177500002528fb0100002518001000024b8bb01000024a800001f4b31a01b010000243805100002418bb01a01b2a000002458360e01000023b8000001f7500002298fe120000023881e0b01000022880001e400002068eb0100001f98)))))) (unpack 100 0x0))) (.cut .a 0 (.cut .t 750 (.cut .t 205
    (unpack 100 0x0) (.cut .d 0 (unpack 100 0x0301a3001f4a7c0100001238000177500001208fc01000011f801c01000010e83f00000125800100000ce8bc) (.cut .b 0 (unpack 100 0x03010000167801e010000161818000001688) (unpack 100
    0x001d70100002ed8001d700035731a8eb00002ed8190c0100002eb80001f01a0001f4a7e10000002e881c0c0100002e68050100002d38001a4c01a01c0100002ce821000002d482d0e0001f01e0100002ce811000002cf801e200c0100002b680001e400002688ec0100002568)))) (unpack 100 0x0)) (unpack 100 0x000000137010000e1b8f0000e1c8190c1e0e230b01a01a)))
    (.cut .b 0 (unpack 100 0x000025701000036d80001e400003648ed010000363800001d75a0001d75a8d0100003498000357500003418fd2d0000034b8390e0100003408030100002ac8000137500002978fe1c000002ad8280d010000296800001f4d01000013580001f4000011a8ed210000013682d0e0100001198e10000036e8ed0b) (unpack 100 0x0)))))))))), ?_⟩
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_23_1 : Covered 5 23 ⟨⟨4,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨12,14⟩,⟨8,0⟩⟩ := by
  refine ⟨(.cut .a 0 (unpack 100 0x0011000000e821901100000098219ec001c01d01f01c01e01000001080001f01e01aaadc0001f01c01e01ada0001f01e7000000e8110c250d01000000d8011a4c620984000000118) (.cut .t 0 (unpack 100 0x000001d01f7e01a11a011a4d160b11000000d8219280c0001000000f8bce9) (.cut .s 0 (.cut .b 0 (.cut .t 32 (.cut .a 0 (unpack
    100 0x0001f01a0001f4a7e01a01d16000000138) (unpack 100 0x531a531a4b01a00001f01d7baade01a00001f4d01000001d800001d4f7aae1d0000001e8290b01000001b80001e0100000188e00000198180b00001f4b010000018800100000188be001000001880001f4a7e140b0100000168400000001980001e400000168eb5c0d0100000158)) (unpack 100 0x0)) (.cut .t 0
    (unpack 100 0x000001a031000001f8be110c160d01000001e8250b) (.cut .a 0 (.cut .t 64 (.cut .c 0 (unpack 100 0x000001e4f7c01000002a8001a4c00001a4c7a01cde01a2c0000002b801c) (unpack 100
    0x000001e4d01eaf01a100c0001c4e01c01f01a01c130d01000003e800000d75a0000d75a8d01000003981c0000003b8280c0000d731a000d731a8c000d731a01cbd0100000388290000003a80301a301a4da00000368140c4d0e01000003480001f01d01000002b801e01000002881e0000002c82a0c)) (unpack 100 0x0)) (.cut .t 0 (unpack 100
    0x0000001e01f01000003d805100000378be0100000368280000003e8340b390c3e0d) (.cut .c 0 (.cut .b 0 (unpack 100
    0x0000d701a01a000d7001f01e01aa000006a8180b01b010000068800001f4e700000638110b01000006280501a501a4b01b010000058805100000558bb240000005a8300e01000005480001170100000558000100000498b000004a8150e28000000568340bc90000006b801b) (.cut .a 0 (unpack 100
    0x00001c01c01fae01c01000006e8051000006c8bc01000006b800013701000005f8f00000608190c0001000005c8031a4c01000005a81b0000005d801c2a0e0100000518860000006f8) (.cut .t 483 (.cut .t 131 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x00001f4c0100000e4800001775a0001775a8c31a15000000e38210e03100000e1801eec0100000e0805100000d68bc0100000d580001f01a0001f4a7e0100000aa81a000000ac8260c0001c0100000a18001000009c8bc01000009b825000000a3803100000848bc3e0ed3000000e58) (.cut .t 166 (unpack 100 0x0) (.cut .d 0 (.cut .t 262 (.cut .b 0 (unpack 100
    0x0001770100000bd8000137500000bb8fb0100000ba801b0100000b5801b3a000000be8) (.cut .t 205 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x00001c4f01c0100000d98001a4c0100000d780001f400000ce8ec34000000da8) (.cut .t 229 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x030100000f380001f4a7b01a0001d7500000ef8fb0100000ee8320a0001f400000e68eb) (unpack 100 0x00001b01b7f01bdc01000010580501a01c700001058110b010000103800001b4f01b01a01b01000010081a000001028260c0001f70100000ff8f0000100801c1c0b0100000fd80000d70100000f5800100000f28bc0100000f1826000000f68320b)))))) (unpack 100 0x0))
    (.cut .t 231 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x0001b01f51a01b01a0001e01f7000011a8110b01a030100001188001a4b110a160e01000011680301000011580001f400001138ee1b000001168270b01000011280001f010000108801e110000010981d0b010000106800000d75a0000d75a8e12000000e981e0bce0000011d8) (.cut .t 316 (unpack 100 0x0)
    (.cut .a 0 (unpack 100 0x00001a4c01000015e800001f4c01a0001f4a7c01000015a81d0000015c8290e0010000159801eec0100001558000001d75000013d8fe120000014081e0c7a000001608) (.cut .t 376 (unpack 100 0x0) (.cut .b 0 (.cut .a 0 (unpack 100 0x000000d7500001798fe120000017e8) (unpack 100
    0x00025731a0025731a8b01b0100001a68050100001a28b00001a38150b00001b01b01b01b01b100f01b31a031a4b01000019f82b000001a180001f4000019d8eb470e01000019c80001d70100001988000117500001938fe200000019982c0b0100001928c7000001a88)) (.cut .a 0 (unpack 100
    0x000001e4f7c0100001ad80001f4a7c0100001ab80301a01c700001a78110e01a0001e400001a38ec01000019d859000001ae8) (.cut .t 444 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x000001c4e7f002575a001e01f002575aec01a0001f4a7c0100001cd80001d70100001c780000d75a8c19000001c88250e0100001c580001e01f0100001c380001f400001bd8ee21000001c482d0c9b000001d08) (.cut .t 455 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x0002970100001d58031a4b0100001d3800001e4f0100001cf811000001d081d0b0001b0100001cd8051a4b0100001cb81e0a0001d7500001c88fb340e78000001d68) (.cut .t 465 (unpack 100 0x0) (.cut .d 0 (unpack 100
    0x0000d701a000d70001f4c7aeb31a031a4b01a03001d75a3001d75a8b002975a0002975a8b23000001d882f0c01a030100001d3801ce00001d48180b760a) (unpack 100
    0x301a30001e4b0001e4b01e01bdf160a1b0c3001e01f7a01cdb000d75a01a001a4b0031a001e01f31aab100a01b180c01a00001c4e01f01a0001f4a7c01a01c1c000001dd8280b0100001d98)))))))))))))))))) (unpack 100 0x0)))) (.cut .b 0 (.cut .a 0 (unpack 100 0x030100000708031000006e8bd01000006d800001a4d7000005e8110e01000005b841000000718)
    (.cut .t 534 (.cut .t 160 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x000117001d75a00117001d75acd001375a0001375a8e0100000ed800301a4e700000de8110d0100000dc854000000f080001d400000a88ee) (.cut .d 0 (.cut .t 277 (.cut .t 212 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x0001d01f01a01d0100000e38000117500000d58fd28000000e58) (unpack 100 0x0001b4f001175a0001175a8b01a00001f4b7aad01a00000d75a0000d75a8d120a170b01000011080001d4000010e8eb01000010d800001d4f01a001a4d01000010081a000001028260b00001f4b0100000fd8001a4b01a01b0100000f8827000000fe801b360d0100000ee8))) (unpack 100 0x0))
    (.cut .t 333 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0001f01000017a801d0100001788000177010000175801d120000017681e0e0100001738030100001508031000014e8be18000001518240d6f0000017b8) (.cut .t 401 (unpack 100 0x0) (.cut .c 0 (unpack 100
    0x00001b01b7e01b01f01b000d75a01b0100001c58030100001c08b00001c18150b000297001775a00297001775acb31a031a4b0100001bd82d0a01b350e0100001b98000001f400001af8ee11000001b681d0b0100001ae8ae000001c7800001e4f010000197801e14000001988200b) (.cut .a 0 (unpack 100
    0x0002970100001d58000117500001d28fd0100001d180001f0100001cd800100001ca8bd1b000001ce8270e0100001c985f000001d68) (.cut .t 496 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0000100001fa8bd0100001f98000100001f4800100001f18bd18000001f58240e40000001fe8) (.cut .t 511 (unpack 100 0x0) (.cut .d 0 (unpack 100
    0x0000d7002575a001375a000d700257001375ac000020a81a0b01b010000208800001b4f001f4b01b0100002068031a4b200a250d010000204800000117500002008fd120000020381e0b930000020b8) (unpack 100
    0x001b01d01e01f01b01a01a00001d01d7e01f01a100000021581c0b01a0001d01e01f51ada100b010000211800001b01e7f001e01f7b01b010000210801b230000021182f0d01000020e80001d01e01f01000020d8000137500002098fd250000020e8310b0100002088))))))))))))) (unpack 100 0x0))) (.cut .a 0 (.cut .t 652 (.cut .t 198 (unpack 100 0x0) (.cut .d
    0 (unpack 100 0x0001f70100001308001f70100001308fc001f701000013080001175a8c190d01000012e80301a301a4da000012c8140c01000012a800001f4d0100001178110000011881d0c03010000115801c0100001118180a00100001018bc2a0d0100001008c20000013180001f01d0100000d3801d14000000d48200c) (.cut .b 0 (unpack 100
    0x0000d701a01d01000014e80001d4000014b8ee01000014980001e4000012e8ed01000012b849000001508) (.cut .t 457 (unpack 100 0x0) (.cut .c 0 (unpack 100
    0x0002b7010000219803100002178bc01000021680301000020f801ce00002108180e01a000257010000209801e120000020a81e0c0100002008710a0001170100001d180001f400001ca8ee1f000001d282b0c) (.cut .b 0 (unpack 100 0x0001d751a010000223801d010000220800010000218800100002168bd18000002198240e010000215851000002258) (.cut .t 608
    (unpack 100 0x0) (.cut .b 0 (unpack 100 0x00001d4f001d01f7e010000273801d01000026e803010000265801de00002668180e43000002748) (.cut .t 625 (unpack 100 0x0) (unpack 100
    0x001c01d01f01e31a01a0300001d4f7eaad000028b8170c0100002898001a4c00001f4e002975a0002975a8c0100002848220a0001d7500002818fc380d010000280800001d4c01d01f31a01c01000027b800001d4f0100002778110000027881d0c001000027680001f400002728ec1b0d5d0000027d8690e)))))))))) (unpack 100 0x0)) (unpack 100
    0x0000000d7010001cb080010001c918bd010001c9080310001a068bd010001a05801d01000088884a00001cb18560c5b0e600b01a01a)))))))) (.cut .b 0 (unpack 100 0x00301a4b301a3001f4a7bde3001d01f7a01edb01000001680031a031a4e010000013814000000158200b0001f01b31a031a4e01a001a4b01a1c00000015800100000118bb350d01b8f000000188219) (.cut
    .s 0 (unpack 100 0x2) (.cut .t 256 (.cut .t 24 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x000001e4f01aac001f01a001a4cdd0100000268050100000258b00000268150e050100000258b000002680001d400000248ee250c01000002380301a30001f4d7aae01000001d81a0000001f8260c00001c01f01000001d8110e001f01000001d8001a4e140c01a310a01c390dd9000000288) (.cut .t 36 (unpack 100 0x0) (.cut .t 0 (.cut .c 0 (.cut .b 0 (unpack 100
    0x0301a301a4b01a01b01000003380501a501a4ba00000318140e01000002f80001e01f01a01a0000d75000002d8fe1e0000003082a0b01000002c87400000036800501a4e700000268110b) (unpack 100 0x0000001f4000003d8ee110c160b01000003c80301000003580001c0100000318ea110e00001e4f0100000318110a0001f4000002f8ee260c01000002e854000000368600b))
    (unpack 100 0x000501000003680001a0001f4a7dd00000338170e0100000318300000003783c0b410c)) (.cut .c 0 (.cut .b 0 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0) (.cut .t 88 (.cut .a 0 (unpack 100 0x00001e01f01aac01000004680001c01f000d75a01c110000004281d0e0000d750000041801e120c4e000000488) (.cut .t 66 (unpack 100
    0x0) (.cut .b 0 (unpack 100 0x000001e4b7f001e01f7b01000004d800011731a8000004d8120b01a00100000498bb01a0001b010000045805100000438bb1b000000468270e710000004e8) (.cut .t 72 (unpack 100 0x0) (.cut .d 0 (unpack 100
    0x000001f4c7b01000004d800011701000004c8f000004d8190b00011731a0011731a8b01a150000004d8001000004b8bb2e0c01000004a80001c400000498eb7d0000004e8) (unpack 100
    0x00001c4e7b00001c4b01c01b01b01c130e01b1b0f31a001b01e01b01f31a100c031a01c7b01000005680001170100000558f00000568190b0001170100000558f000005680001e01f700000548110b2e0c010000053800001c4e01f01c01a01c130000005281f0b0100000508)))))) (unpack 100 0x0)))) (.cut .b 0 (.cut .a 0 (unpack 100 0x0) (.cut .t 89 (.cut .a 0
    (unpack 100 0x0001d01000004880501000004280000d75a8d15000000438210e33000000498) (.cut .t 72 (unpack 100 0x0) (.cut .d 0 (unpack 100 0x03000d75a3000d75a8b01b01000004e800001b01b7f01b01000004d8031a4b1d0000004e8290d01000004b80001000004a80001f4a7d140000004b8200b7a0a) (unpack 100
    0x00001d01d7eab0001b4d01e01bdf01b01000005880001d01e01f31a001175a14000000588200b03001175a8a01bed01000005580000001e4f7aadd00000538170b01a)))) (unpack 100 0x0))) (.cut .a 0 (.cut .t 93 (.cut .t 70 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x00001d01e7f01000005080000d75a8d01000004e8280000005180001d01f0100000488001a4d17000000498230e) (unpack 100
    0x001c01d01e01f000001c01c7daedf100a0001e01f7aac01000005b8001a4c00001e01f7c0100000588140a03100000578bc260d010000056800010000050803000d75a800000508120c03000d75a80000050801c150d01000004e844000000518500e))) (unpack 100 0x0)) (.cut .t 106 (unpack 100 0x0) (.cut .a 0 (.cut .t 161 (.cut .b 0 (unpack 100
    0x00001d4f01e010000081801d01000007d821000000828000000d75000006b8fd120000006e81e0e) (.cut .d 0 (unpack 100 0x03001175a3001175a8c01000008280001d01f01000007e8110000007f81d0c0501000007d8ba01c110d01000007985c000000848) (unpack 100
    0x0001e01d7c01f01c01d01e01a01a0001f01d01a0001f01d7aae16000000a08220c01000009e800001f01d7e0100000988140a190c00001e4c01f01c01e01000009880001a0001f4a7ed00000988170c01000009683f0a000137500000928fc550d0100000918))) (unpack 100 0x0)) (.cut .t 127 (unpack 100 0x0) (.cut .t 0 (.cut .b 0 (.cut .d 0 (unpack 100
    0x0000d701a000d70001f4d7aeb01a03001375a8abb01000009180301000008e8b000008f8150b0000d701000008d80001175a8b01a1c0a01b240d01000008880001d01f01000008580000d7500000808fd220000008682e0baf000000958) (unpack 100
    0x00000100000a78b00000a88150b1a0d00000d75a001d01f01d000d75a110e0100000a1827000000a380531a531a4ea000009b8140d4b0b0100000998)) (unpack 100
    0x000031a031a4c0100000a88140b030100000a880001175a8b0100000a681f000000a980001f400000a38eb3b0c0100000a28620d030100000a580001f01d7aac0100000a3800001f4d01000009d8110a160c3b000000a680001c01000009b801c110000009d81d0d680b0100000968dd0e)) (.cut .b 0 (.cut .d 0 (unpack 100 0x0) (unpack 100
    0x00013701a00137001f01b7aed001175a0001175a8e0001175a01ebb01a00000d75a0000d75a8d0000d75a01dbe1f0a240b0100000b6805001775a5001775a8e0100000b081c0a210b0001a00001f4b7aae001a01e7b0100000ae80001f51a051a4e01a10000000ae81c0b43000000b0801b520d01be9000000bb8)) (.cut .d 0 (.cut .t 190 (.cut .a 0 (unpack 100 0x0) (.cut
    .c 0 (unpack 100 0x000001c01c7f01cdb01c01b01b01c01b01c01b01f01b01c51a001775a0001775a8b01a00001a4b7aac00001f4c01aaa01c100b01a68000000b380001f01c01ca00000ab8140b01c) (.cut .b 0 (unpack 100 0x00001b01b7d01b01b01f01b01d01a51a0001f51a051a4dd00000b38170b00177500000b1801b0100000b08550a0001f01d01aa00000ac8140b)
    (unpack 100 0x00177000001f4b7cadda31a0017700001d4c7f01c31a031a4d16000000bd8260b01a0001370100000ba800137001d001175ab00000ba8190b2c0a310c00001f4c0001f4c01c01c01f01c130d001175a25000000ba801c340b0100000b880301a301a4d01a0051a051a4daadc0100000b1826000000b58320b)))) (unpack 100 0x0)) (.cut .t 188 (unpack 100 0x0)
    (.cut .a 0 (unpack 100 0x050100000d5850011701a0011701a8c0011701a00117001f4abc150d2b000000d58370e01a00000d731a8d000d731a01dbe180a1d0c0100000d180001d01a001a4e0100000c7817000000c98230c000001e4f31aac031a01c7e01a0001e4a7c0100000c582c0a00001f4e700000bd8110c460de5000000d68) (.cut .t 208 (unpack 100 0x0) (.cut .t 0
    (.cut .c 0 (.cut .b 0 (unpack 100 0x030100000dd800001b4f01baade0100000db80001f01a0001f4a7e100a150b0100000da8000137500000d98fb0100000d8862000000de80001e400000d18eb) (unpack 100 0x0000100000e58be0001a400000e5801e110c230b0100000e380001c01f01c31a031a4e0100000dd80001a001a4eaadc0100000da836000000df8420b)) (unpack
    100 0x0000001d701a8d001d701a01dbe0100000de822000000e082e0b330c)) (.cut .c 0 (.cut .b 0 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0) (.cut .t 237 (.cut .a 0 (unpack 100 0x0000d751a000d751a8c01e15000000e8801c) (.cut .b 0 (unpack 100
    0x0001f01b0100000e880000d751a000d751a8b12000000e881e0e0000d751a800000e8801e150b4c0a) (unpack 100 0x301a3001f4a7b3001b01f7a01bdc01a000001b01b7c01bdf01a001a4b00001b01b7faa01b100c2d0a320e0100000e9800001c01c01e01cdf01a0001f4a7c01a0001c4a7e28000000eb8340b0100000e88))) (unpack 100 0x0)))) (.cut .b 0 (unpack 100
    0x0001370100000ed800137301a301a4b30001b4f7a01bdd19000000ed8290e01a00137301a301a4d01a00001a4d7aae19000000ed8290b0100000e980001d0100000e8800000d751a8db00000e88150e27000000e98330bad000000ee801b) (.cut .a 0 (unpack 100
    0x0000117001d75acc00117001d75a01cfd001375a0001375a8e01a00301a4d01a00001f4d7aae160a1b0c0100000ea85d000000f08) (.cut .t 244 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0001a001a4c001a01c7d01a000301a4c7daade0100000f680001f01d0100000f680000d701a000d701a8d12000000f681e0e330a380c6b0a) (.cut .t 248 (unpack 100 0x0)
    (.cut .b 0 (unpack 100 0x0000d701a000d7001e01d01faa110b001775a0001775a8d01a00017701a01b01a00001f4b7aad1a000000fb8260e0001a001a4daa01e100b6f000000fd8) (.cut .t 250 (unpack 100 0x0) (.cut .t 0 (unpack 100
    0x000000d701a8b000d701a000d701a8b120c001775a280d2d0e0000d70100000fc8fd000d701a000d7001f4abc001775a0001775a8d260e3c0b) (unpack 100 0x001f731a001f731a8b001f731a01bbc001f731a01b01ced01a0000001d4b01baf01b100c0001b4c01b01f01b01c130d2c0a310e00001f4c001c01e01c01f01c100d1b0a01e230b)))))))))))))))))))))))))))
    (unpack 100 0x0))))))), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_23_2 : Covered 5 23 ⟨⟨4,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨10,14⟩,⟨8,0⟩⟩ :=
  bisect .s 11 node_23_0 node_23_1

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_23_3 : Covered 5 23 ⟨⟨4,0⟩,⟨2,2⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨10,14⟩,⟨8,0⟩⟩ := by
  refine ⟨(unpack 100 0x0), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_23_4 : Covered 5 23 ⟨⟨4,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨10,14⟩,⟨8,0⟩⟩ :=
  bisect .b 2 node_23_3 branch_23_2

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_23_5 : Covered 5 23 ⟨⟨3,3⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨10,14⟩,⟨8,0⟩⟩ := by
  refine ⟨(unpack 100 0x0), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_23_6 : Covered 5 23 ⟨⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨10,14⟩,⟨8,0⟩⟩ :=
  bisect .a 3 node_23_5 branch_23_4

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_23_7 : Covered 5 23 ⟨⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨7,9⟩,⟨8,0⟩⟩ := by
  refine ⟨(.cut .a 0 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x00001b01f01e01b01d01b1300000008801b2209) (.cut .s 0 (.cut .a 0 (.cut .t 191 (.cut .t 17 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x0301a01a01e01000001580301000001380001f4a7e140a190d31000000188) (.cut .t 40 (unpack 100 0x0) (.cut .t 0 (unpack 100
    0x00030100000388b00000398150e1a0c003010000038801c010000035818000000398240e050100000308b0000031801e180c450d) (.cut .c 0 (unpack 100 0x000001f4c01000004d8110e001000004d8031a4e110c01000004b8000100000458b00000468150c4e0000004e801e01c) (.cut .b 0 (unpack 100 0x03000d75a01e01a0001e4a7d01000004d82100000050801e)
    (.cut .d 0 (unpack 100 0x000001d4f7c0100000648030100000618b00000628150c000100000608ba001000005f8bc1b0d01000005e8000001175a8db00000588150c010000055879000000658) (.cut .t 139 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x00001e4f001e01f7d0100000958000137500000928fe01000009180001e4000008e8ed45000000968) (.cut .t
    166 (unpack 100 0x0) (.cut .c 0 (unpack 100 0x00001e4f001e01f7c0100000b38051a4c0100000b180001f01c01a01cd00000af8170e01a000100000aa801ee00000ab8180c64000000b48) (unpack 100
    0x0001c01e7f01c01d0100000be8000001e4f7daadc0100000bc80001170100000b8800117001f000d75a0000d75a8d15000000b88250c38000000b98440e0100000b68030100000b4800001f4d700000b08110e20000000b582c0c0100000af8)))))))))))) (unpack 100 0x0)) (.cut .t 0 (unpack 100 0x0) (.cut .b 0 (.cut .t 0 (unpack 100 0x0) (.cut .a 0 (.cut
    .t 6011 (.cut .t 80 (unpack 100 0x0) (.cut .c 0 (unpack 100 0x0001e010000080800100000518be1b000000838) (.cut .t 195 (unpack 100 0x0) (.cut .d 0 (unpack 100 0x0001d400000d08) (.cut .t 1544 (unpack 100 0x0) (.cut .c 0 (unpack 100 0x0001e0100007e9801e11000008008) (.cut .t 2945 (unpack 100 0x0) (.cut .d 0
    (unpack 100 0x000001f40000bfb8ed010000bfa801d1e00000c008) (unpack 100 0x001a00001e01e7faadd01000177980351a01d700017758110e010001773803010001765801ee00017668180d01000175e800008b701a8d0100016b9801d18000016bb8240e0100016a68030100015a8801e0100015a380001f400015068ee28000015a98340d0100015058))))))))) (unpack 100
    0x0)) (unpack 100 0x0))) (unpack 100 0x0)))) (.cut .s 0 (.cut .a 0 (.cut .t 72 (.cut .t 15 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x0001e01a00001f4e700000108110d1c000000138) (.cut .t 30 (unpack 100 0x0) (.cut .c 0 (unpack 100
    0x000001f4e7c01000002d8001000002b8bc01000002a800501a4c700000268110e01000002484a0000002e800001e4f010000021801e14000000228200c) (.cut .b 0 (unpack 100 0x000001d400000278ee01000002681b0000002e8) (unpack 100
    0x0001c4d01f01c000001e4d7facda01e01a00001f4e7aac0001e4a01cad00301a3001f4a7edc100d150a01a00001a01e7da00000408140c01000003e80531a531a4c531a531a4cad01000003580001a0001f4a7dd00000338170c3b000000378470e0100000318)))))) (unpack 100 0x0)) (.cut .t 0 (unpack 100 0x0) (.cut .b 0 (.cut .t 0 (unpack 100 0x0) (.cut .a
    0 (unpack 100 0x0000001d4f7aae01000006e80001e4a7d01000006b80001d4000004d8ee01000004b80001000003c801ee000003d8180d01000003086a000000708) (unpack 100 0x0000001f70100009228f00009238190b01a0001170100001ff8f00002008190b01a410e01a00013701000018f80001f4000017d8ee01000017c801e010000098836000001908420b8f0d01a)))
    (unpack 100 0x0)))) (.cut .a 0 (.cut .t 29 (.cut .b 0 (unpack 100 0x00001d4f01e01000000d800001f4e7aad01000000b82a0000000e8) (unpack 100
    0x0001c4f001c01f7d01a01a001a4c01a00001c4d001c01d7f01a00001d4f7aac1f0a240e01000001880301a01a001a4e01a100000001881c0c0001c01a0001c4a7e01000001581a0000001780301a3001f4a7ed00000148170c410d0100000128)) (unpack 100 0x0)) (.cut .t 0 (unpack 100 0x0) (.cut .b 0 (.cut .t 118 (.cut .a 0 (unpack 100
    0x000001e4f7d010000020801e01000001e80001f01000001a801e110000001b81d0d01000001884c000000218) (.cut .t 38 (unpack 100 0x0) (.cut .c 0 (unpack 100 0x0001000003d8001f01e01000003d8110b01b01000003b800100000368bb0001a001a4b01a0001f4a7b0100000328200a0001f4000002f8eb350e01000002e87d0000003e80001e4000002b8eb) (.cut
    .a 0 (unpack 100 0x0000001f4e7aad01000003e803100000368be01000003582e000000408) (.cut .t 70 (unpack 100 0x0) (.cut .d 0 (unpack 100 0x000001d4b7f31a031a4b010000056800100000568bb0001170100000558f0000056801b1c0d01000005380001f01a01da00000528140b0100000508760a00001a4d700000488110b) (.cut .a 0 (unpack 100
    0x0001d01f01a01e01000005b80001e400000598ed0100000588310000005d8) (.cut .t 102 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0000d701000006a8000011701a8ebaed1f0000006b8) (unpack 100
    0x0001d01e7b01d01f01b01a0001d01f01baade00001d4e01d01fda01e130b00013701a8e0013701a0013701a8e120b210a010000072803100000718bb01000007080301a301a4e01a300001f4a7ea00000708140b31000006e8031000006e8bb3c0a410d01a)))))))))) (unpack 100 0x0)) (.cut .t 0 (unpack 100 0x0) (.cut .a 0 (.cut .t 0 (unpack 100 0x0) (.cut .c
    0 (.cut .b 0 (unpack 100 0x0000d701000007f8001000005e8be1c000000808) (.cut .t 1931 (.cut .t 208 (unpack 100 0x0) (.cut .d 0 (unpack 100 0x000001375a8c010000129801c0100001268000117500001148fc010000113801c400000012b8) (.cut .t 490 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x000100001fd8000137500001eb8fe1c000001fe8) (.cut .t 1133 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x000001f4a7e0100004d58001000046e8be21000004d88) (.cut .t 1534 (unpack 100 0x0) (.cut .d 0 (unpack 100
    0x0001c01f0100006938001a4c0100006918031000068e8bc01000068d80001f400006748ec0100006738520000069480000d7500005ff8fc) (unpack 100
    0x00001e4f7c01000078a8001a4c010000788803010000783801c010000781818000007848240e0001f0100007828ea01e140c01000077b8000137010000760801e120000076181e0c010000759800000497500006c48fe0100006c381c000006c98280c))))))))) (unpack 100 0x0))) (.cut .b 0 (.cut .t 3099 (.cut .t 288 (unpack 100 0x0) (.cut .d 0 (unpack 100
    0x0001d01000013d801d110000013e8) (.cut .t 1387 (unpack 100 0x0) (.cut .c 0 (unpack 100 0x0001f01000060f8031000060b8be01000060a80002975000056c8fe36000006108) (unpack 100
    0x003b701a003b701a8e010000c19800029750000c168fd010000c1580001d01f01a010000c06801d1700000c088230e010000c0180000d7010000b99801e1200000b9a81e0d010000b8880001770100009cb801d0100009c880003d7500009778fd2d000009cc8390e0100009768))))) (unpack 100 0x0)) (unpack 100 0x0)))) (unpack 100 0x0)))))))))), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_23_8 : Covered 5 23 ⟨⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨7,14⟩,⟨8,0⟩⟩ :=
  bisect .s 9 node_23_7 branch_23_6

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_23_9 : Covered 5 23 ⟨⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨15,0⟩,⟨8,0⟩⟩ := by
  refine ⟨(.cut .s 0 (.cut .a 0 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (.cut .a 0 (unpack 100 0x011000000d8) (.cut .t 88 (.cut .t 10 (unpack 100 0x1) (.cut .s 0 (.cut .b 0 (unpack 100
    0x0000001d4e7b01b01b01d130f01b31a031a4e01a001a4b01a00100000118bb010000010800001f4e01b01000001080001f01e11aa00000108140b2c0a310d11a011a4b85000000158) (.cut .t 20 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x000001c4f001c01f7d01000001d81a0e001f01d01000001d80001f01d01aa000001d8140e290c01000001b8001a4c00301a4e301a301a4eac01a160a00001f4e700000158110c300d900000001e8) (.cut .t 29 (unpack 100 0x0) (.cut .t 0 (.cut .c 0 (.cut .b 0 (unpack 100
    0x05010000025850100000258bb5001f01b01aa0000025801b170e01a030100000228001a4e110a160b01000002085a0000002680001e4000001e8eb) (unpack 100 0x00001000002b8be001000002b801eec1e0b010000029800500100000248b00000258150e5001f0100000248e0000025803100000238be250c01000002284d000000268590b)) (unpack 100
    0x00050100000258b00000268150b1a0c)) (.cut .c 0 (.cut .b 0 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0) (unpack 100
    0x0001a0001c4e01c01f01a100b000001e4b7faa01b100c01a00001c01e01caf01a0001f4a7c190a1e0b01000003180501a50001f4c7aab100000003181c0e01000002f8050100000308001a4b01a000000d75a8bbaee24000000318300c0001f01c01000002e80000d75a8e1b0000002f801c2a0be7000000358))) (.cut .b 0 (unpack 100
    0x03010000035830001b4f01a0001f4a7b130000003581f0d01a00001a4d7aab010000031800001b4f51a051a4b051a051a4bad01a001a4b250a2a0e01000002f80001f01a01d01a0000d75000002d8fe1e0000003082a0bad00000036801b) (.cut .a 0 (unpack 100
    0x00301a4c301a301a4cad010000034800001f01a7c001a01c7d01000003181d000000338290e0001d0100000318ea0001a0001f4a7dd00000308170e2c0c01000002e884000000368) (.cut .t 60 (unpack 100 0x0) (.cut .a 0 (.cut .t 73 (.cut .b 0 (unpack 100 0x00001d4e01f000d75a01d01000004080001a0001f4a7dd000003e8170e390a) (unpack 100
    0x0001c01d01eaf01c010000048800001e4f01aa00000488140c0001f01c01aa0000048801c170d010000046800001c4d01f01c010000043800000d75a8abc0001c01f000d75aea0000d7500000418fc220d4a0a4f0e0100000408)) (unpack 100 0x0)) (.cut .t 66 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x0000001d4e7fab01000004d800011701000004c8f000004d8190b00011731a0011731a8b01a150000004d80001f4000004b8eb310d01a00001a4d700000498110b010000047800001f4b0100000478001a4b001a01b7d01a0051a051a4da00000448140b3b0a400ecf0000004e8) (.cut .t 72 (unpack 100 0x0) (.cut .d 0 (unpack 100
    0x03000d75a3000d75a8b01b01000004e800001000004d8bbe000004e8180c000001f4c7b01000004d800011731a8000004d8120b2a0000004e800011731a0011731a8b01b150a1a0c540d01000004b80301000004b80001d01f01aaadc0010000049801ced2a0a2f0bd0000000508) (.cut .t 78 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x00001c4d01e01f01c0001f4c7a0100000518001a4c001a01c7d320a) (.cut .t 81 (unpack 100 0x0) (.cut .c 0 (unpack 100 0x00011751a010000054800001e4f01c010000053814000000548200b0001e01b01f01b01a01a1300000054801b220c5c000000568) (unpack 100
    0x031a000001b01b01badde001d01e7b190f31a210c00001c4d7e001c01d01eaf31a031a4c1f0b01000005680001170100000558f00000568190b0001170100000558f000005680501a4a7b220c0100000538))))))))))))))))))) (.cut .b 0 (unpack 100
    0x001100000118011a4b00001f4b7e01a001d01f01e0001f4e7a130b01000001180001d01f01e110000010814000000118200b011a011000000f8bb110d11000000e8011000000e8bb7e09930a) (.cut .t 74 (.cut .t 16 (unpack 100 0x1) (.cut .s 0 (.cut .a 0 (unpack 100
    0x000001c01c7fad01a00001d4c01d01fda100e01a00001d01f01aaeda100c01000001980301a3001d01f7aae01000001681a000000188260c0301a3001c01f7aae01c01000001681d00000018803100000148bc360d0100000138b30000001d8) (.cut .t 0 (unpack 100 0x0) (.cut .t 0 (.cut .c 0 (unpack 100
    0x00001e4c7b01000002680301000002283001f01c01aa00000228140e001a01e7c010000020836000000238420b0301000002283001f01a700000228110b001a01b7e01a00531a4e7aab01000001e8420000002380001e4000001c8eb5e0c) (unpack 100 0x000001f01d01000002380001d4a7e010000021824000000248300b350c)) (.cut .c 0 (.cut .b 0 (unpack 100 0x0)
    (.cut .a 0 (unpack 100 0x0) (.cut .t 48 (.cut .a 0 (unpack 100 0x00001e4c01f31a031a4c01a01e190000002b801c) (unpack 100
    0x0001e4b01c01b01f01a00001c4e01c01fda100b01c01a0001c4a7b01a00000d701a8b000d701a000d701a8b120c01a000d7001c01c01f01c01a100000002c8200b480a4d0e01000002a80000d701a000d7001f4abb01a00001e4f7aab01a0301a3001f4a7bda100e3b0000002d8470c)) (unpack 100 0x0)))) (.cut .b 0 (unpack 100
    0x0001a001a4b000001e4b01bafda01b130d01a00001f4d7aab01a00001b4f01b000d75a0000d75a8d01a0001d4a7b270000002e8330e01000002b80031a031a4d01a0001f01d7aae190000002b8250b9d00000030801b) (.cut .a 0 (unpack 100
    0x00001a001a4cad01a00001c4d7aae01000002d80001f01d01000002d800001f4d01000002a8110a160e2b0000002e8370c61000000308) (.cut .t 53 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x0000001c01c01cadde01c130f01a001a4c001a01c7d01000003d80001000003a80000d731a8000003a8120c0000d731a8000003a8031a4c180d3d0a420e010000038803010000038803100000368be18000000398240cac0000003f8) (.cut .t 57 (unpack 100 0x0) (.cut .t 0 (.cut .b 0 (unpack 100
    0x0000d70100000408000d70100000408fb200d000d7001f01a70000040801d180b01000003e8000001d4f01aab001b01b01b01f01b01a0001f4a7b1c0d01000003c8000000d75a8dbaeb470000003e8530e) (unpack 100 0x0000000d70100000408fb120c170d000d70100000408000d70100000408fc000d7001a40000040801c150d390b01000003e8630e)) (.cut .b 0 (unpack
    100 0x0501a01b01da0000043801b01e) (.cut .d 0 (unpack 100 0x0301a01a300001f4c7d01c01c01d01f01c0100000438230000004482f0b0501a4a00001d4f700000428110b1c0c0501a4a0001c01f700000428110b01c1f0d7d0a01b) (.cut .a 0 (unpack 100 0x0031a031a4c0100000448030100000448001a4c110000004581d0d35000000468) (unpack 100
    0x00001b01b7cad00001f01d7cab00001d4b01baf01b01d01b01b01b1c0c01d300e00001c4d01c01fde01c01d01c01c01d01e220b01f01c01b0000001d4e7facdb100a01a001a4b001a01b7c0000001e4f7cabda01b01c160d00001a4b7c0001f01c01aab001e01b01f01b01a001a4b160c270d350a01a)))))))))))))) (.cut .a 0 (unpack 100
    0x00301a4e301a30001d4f7aae100c010000016800001d01f7e31a010000013817000000158230c000001e4c7f001c01c01fae31a031a4c01000001382900000015801100000118bc420d92000000188) (.cut .t 52 (.cut .t 23 (unpack 100 0x0) (.cut .t 0 (unpack 100
    0x0000001f4d01a001a4e01000001c81a0000001e8260b2b0c501000001f80001c01f01a00001c4f7aae01a0001e4a7c01000001b82c0000001e8380b00001f01a7b001b01f01a0001f4a7b130e01a00001a4e7aab01000001983a0000001d803100000188bb530c9e0d) (.cut .c 0 (unpack 100
    0x00010000024800001f4c31aa00000248140b000001c4b7f001c01f7b001b01b01f01bdc31a25000000248031a4b370e01a0301000002283001f01a700000228110b3001f01b01aa00000228001a4b1a0e3e0000002384a0c0001f01c01a0001f01c7aae160a01c1e0bd100000025801b01c) (.cut .b 0 (unpack 100
    0x0501a5001f01d7aab500001f4d7b01f01b01d130a01b1b0e0031a4b0001f01b7d31a031a4b130e1e0a01000002280001d01a00001f4d7aae130000002281f0b7e00000026801b) (.cut .a 0 (unpack 100 0x05010000025850001f4c01a001f01c01aad16000000258220e01a0001d01000002380301a400000238ee1e0000002482a0c01000002186c000000268) (.cut .t 0
    (unpack 100 0x0) (.cut .a 0 (unpack 100 0x00001c4d01000002d80000d701a000d701a8c000d7001f4a01ced220000002d82e0e01a00001f4d01000002a800001f4d7aae1d0a220c6c0000002e8) (.cut .t 43 (unpack 100 0x0) (.cut .t 0 (unpack 100
    0x0000001c4f01cad01000002e8170b1c0e00001f4b7d01000002e8001000002e8bb000001b4f01bad01000002d8170000002e80000d701a000d701a8d120a170b3e0e630c) (unpack 100
    0x00001e01d7cab00001c01e7dab01c01b130f01a001a4b001a0001e01d01faadb130c01a000001c4b7f01a001a4b000001e4b01bafda01b130c2a000000338360d01a0501a4a7b0501a4a0001c01d700000308110b1c0e00001b01f01badd0000030801b01e1d0c)))))))))) (unpack 100 0x0))))) (unpack 100 0x0))))) (unpack 100 0x0))) (.cut .a 0 (unpack 100
    0x011000000b8) (.cut .t 45 (.cut .t 9 (unpack 100 0x1) (.cut .b 0 (unpack 100 0x011a) (.cut .t 14 (unpack 100 0x1) (.cut .s 0 (.cut .a 0 (unpack 100 0x0000001d4f7eac0100000158001100000128baec000001c4f7e11a001f01e11aac11a1c0a01c240d1100000108590a) (.cut .t 0 (unpack 100 0x0) (.cut .t 0 (unpack 100
    0x0000001d4f01a00001d01d7faade0100000198230000001b82f0b340c00001a4e001f01a001a4edc160b01000001c80001c01f01a0001c01f7aae01a00001f4e7aac01a280000001b8340b00001b4f01e01b01a01b01a160a01b1e0c7f0d) (.cut .c 0 (unpack 100 0x00001c4b01f01b01c01e01b51a31a0531a01e01ba00000208140c01b3700000021801b01c) (.cut .b 0
    (unpack 100 0x00001b4f001f4b01d01e01b51a31a031a4b2200000021801b) (.cut .a 0 (unpack 100 0x000001f4c7d01e01000002080531a531a4ea00000208140c2f000000218) (.cut .t 0 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x00001a4c00001c01c7e01c01c100f01a001a4c1e0d0001f4a01c01dde01a0501a50001f4d7aae100a150c540a) (.cut .t 38
    (unpack 100 0x0) (.cut .b 0 (unpack 100 0x00001f4b001b01f01bad01000002880001a0001f4b01aad100000002881c0e00001a4d7000002880001f01d7aae1d0b5e0a) (unpack 100
    0x000d701a000d70001c01d01c01e01c01d01c160f1b0a240b000d700001e4d7b01fda01b170c000d70001e01b7c01b01f100a01b01c1f0d000001f4b7cadda0000001c4d7b01c01b100f01b01c01d1e0a230e00001c4f01c01dda01e130b0301a4e301a30001f4c01daade130b1e0a0100000288))))))))))) (.cut .a 0 (unpack 100
    0x0200001c4d001c01c01daf130e01a001a4c0100000148011a4c011a01c7d11000001084409490a) (.cut .t 41 (.cut .t 19 (unpack 100 0x1) (.cut .s 0 (.cut .t 21 (unpack 100 0x0) (.cut .t 0 (unpack 100
    0x00000001d4f7e010000018814000000198200b250c00001e4c7b01000001b800001f4e01c010000018814000000198200b0001e01b31a031a4b01a130000001980001f01e700000168110b340c700d) (.cut .c 0 (unpack 100 0x0531a01e01b01a00001b01f7e001f01e7b130a180c01000001d80001c01c01f01e00001c4f7eaa01c1c0a210b5800000020801b01c) (.cut .b 0
    (unpack 100 0x0531a531a4e531a01e7b01a0001f01d01e01ada100b2a00000020801b) (.cut .a 0 (unpack 100 0x0531a531a4e01a001a4c01000001d81d000000208) (.cut .t 0 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x05010000025850001f4c01a001f01c01aad16000000258220e01a0001f01d01000002380301a400000238ee210000002482d0c65000000268)
    (.cut .t 36 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x0000001e4d7b01bdf01b01d51a051a4e051a01e7b01a2b000000278) (unpack 100
    0x0001f4b001b01f01bac00001c4e001e01f01eac130b01c01b01f01b01c270d01000002880001a0001f4b01aac00001c4b7f001c01f7b01a00001f4b7aac220d36000000288420e00001a4c001a001a4cad1300000028800001c01d01caf01c01d130a180e3b0b01a)))))))))) (unpack 100 0x2))) (unpack 100 0x0))))))) (unpack 100 0x0)))) (.cut .a 0 (unpack 100
    0x01100000098011000000a8b9) (.cut .s 0 (.cut .t 35 (.cut .t 8 (unpack 100 0x1) (.cut .b 0 (unpack 100 0x011000000f8) (.cut .t 13 (unpack 100 0x1) (.cut .s 0 (.cut .a 0 (unpack 100 0x011a) (.cut .t 17 (unpack 100 0x1) (.cut .s 0 (.cut .t 19 (unpack 100 0x1) (.cut .t 0 (unpack 100
    0x0000001d4f001d01f7e01000001681a000000178260b2b0c00001f01e7cab010000018800001c4f01e01c010000016817000000178230b0001b01f01e01b01a00001f4e7aab11a1f00000017801100000148bb380c7a0d) (.cut .c 0 (unpack 100
    0x000001f01e7c01cdb01c01f01e01b00001c01f7eabda01a0001b01f01a0001f4a7e0001f4a01eab1f0000001b82b0c0001c01f01eaa01c100b710000001c801b01c) (.cut .b 0 (unpack 100 0x00001b4d001b01d7f01e01b000001d4f7eabda01a0001d01f01eaadb370000001c801b) (.cut .a 0 (unpack 100
    0x0001c01f01d00001c4d7faa0001c01d01faade01a0001a001d01f01aae100a150c410a) (unpack 100 0x301a300001b4f001f4bdc00001c4b01c01bdf01b01c160d2a0a2f0e01a30001f4c001f01c7d01a000001f4c7daade220000002282e0b5100000208000001f4b7d0001d4b01b01f01b01d130e01b51a270a2c0c31000001f800531a4e531a01e7c100a150b01000001e8))))))
    (.cut .t 32 (.cut .t 0 (unpack 100 0x0001100000168bbec0110000016801100000168bb0110000016801100000138bb180c340d) (.cut .c 0 (unpack 100 0x0001c01b01b01c01f01e01b00001c01f7eabda0001b01f01e01bda100c31a031a4b420000001a801b01c) (.cut .b 0 (unpack 100 0x0001b01d01f01e01b000001d4f7eabda31a031a4b280000001a801b)
    (unpack 100 0x531a531a4e531a531a4eab01a5301a4000001f8ec01000001d80000001c01c01cafdd100e01a000001f4d7eaadc270a2c0b01000001c800001c4d001c01d7f001c01c01d01fde01a00001d4f001d01f7e100a150c31a3e0000001a84a0b)))) (unpack 100 0x0))))) (.cut .a 0 (unpack 100 0x01100000118) (.cut .t 30 (.cut .t 16 (unpack 100 0x1)
    (.cut .t 0 (unpack 100 0x1) (.cut .c 0 (unpack 100 0x20311a311a4b311a01b7c11a011a4b1c00000018801b01c2e09) (.cut .s 0 (.cut .b 0 (unpack 100 0x0311a311a4b11a011a4b1300000018801b) (.cut .a 0 (unpack 100 0x0311a311a4c11ad00000188) (.cut .t 0 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x0000001c4d7fae01a00001d4f001d01f7e100a150c290a) (.cut .t 26 (unpack 100 0x0) (.cut .t 0 (unpack 100 0x001a00001b4d7f0001b01b01bad001d01b01b01b01d100f210e001d01f01eab01a3e0c) (unpack 100
    0x00001d4b01bac000001e4b7d01bdc001d01c01e01c01d01c130b01b01c2d0f0001f01b01e01b01b100c01b01b01c01f210d01e0000001b4c7fadde100a000001c4f7d0001c01c7f001c01c01fad160e240a290b0001b01f01d01eda01b130c))))))) (unpack 100 0x2))))) (unpack 100 0x0))))))) (unpack 100 0x0)) (.cut .t 27 (.cut .b 0 (unpack 100
    0x011000000d8) (.cut .t 11 (unpack 100 0x1) (.cut .s 0 (.cut .a 0 (unpack 100 0x011a) (unpack 100
    0x011000001980001c4b01b01c01d01f01e00001b4c7d0001b4c001b01c7d100f0001b4c0001c4b01b01cdd00001b4d01bac01b01b01c01d190f330e550a0001c01d01f01eda100b11a011a4c1100000188011a4b11a01100000168bb0110000016801bec0110000016801b01c110d11a1100000108de0911000000f8)) (unpack 100 0x1)))) (unpack 100 0x0))))))) (unpack 100
    0x011000000e801b011a01100000088bb11090110000012801100000088bb0110000016801100000088bb1809340901c01b)), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_23_10 : Covered 5 23 ⟨⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨7,0⟩,⟨8,0⟩⟩ :=
  bisect .s 14 branch_23_8 node_23_9

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_23_11 : Covered 5 23 ⟨⟨2,2⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨7,0⟩,⟨8,0⟩⟩ := by
  refine ⟨(unpack 100 0x0), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_23_12 : Covered 5 23 ⟨⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨7,0⟩,⟨8,0⟩⟩ :=
  bisect .a 2 node_23_11 branch_23_10

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem accepted_5_23 : Covered 5 23 (initial 6 ⟨2,0⟩) :=
  branch_23_12

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_29_0 : Covered 5 29 ⟨⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨8,0⟩,⟨9,0⟩⟩ := by
  refine ⟨(.cut .a 0 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (.cut .a 0 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x0) (.cut .s 0 (.cut .a 0 (unpack 100
    0x0301a01a000001f4c7d01c01f01c01a160a1b0e0010000011801eed010000010800001e4d01f01000001080001a400000108ee0001a40000010801e110d390a3e0c01000000e80001a001a4e001a01e7d01a160000000b8220cb2000000148) (.cut .t 0 (unpack 100 0x0000001f4e7d0100000118140b190c) (.cut .b 0 (.cut .t 42 (.cut .a 0 (unpack 100
    0x000301a4a7e0301a4a01ead16000000168) (.cut .t 24 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0000001d4f01000001c8110000001d81d0e00001e4f01000001b8110a0001f400000198ee260d4c000000208) (unpack 100
    0x3000001e4f7dabda01b01a01b01000002680001d01f01b31a031a4b01a01b190a1e0e01000002080301a01a3001e01f01aa00000228140b01b0100000208000001f4a7ba000001e8140e44000000238500d01000001c8)))) (unpack 100 0x0)) (.cut .t 0 (unpack 100 0x0) (.cut .a 0 (.cut .t 124 (.cut .b 0 (unpack 100
    0x0000d701a01000003f800001f4d700000338110e01000003280501000003080001f0100000288e00000298180e27000000318330d68000000418) (.cut .t 54 (unpack 100 0x0) (.cut .c 0 (unpack 100
    0x000001f4c7e01000004d800011731a0011731a8e120000004d81e0c01000004b800100000468bc0100000458570000004e800000d75a0000d75a8c010000039801c1f0000003b82b0e) (.cut .d 0 (unpack 100 0x0001f01c01a0001f01c7aad01a003000d75a8dbaec01000004e80001d400000498ec01000004884d000000528) (.cut .t 102 (unpack 100 0x0) (.cut .b 0
    (unpack 100 0x0001d01f010000068800011701a800000688120e001a01e7d30000000698) (unpack 100
    0x00001e4d01caf01a001a4c01a00001f01c7d01c01c01d01c01f01a0001f4a7c250a2a0e01000007880001c01000007880501a5001f4a7cd00000788170e290a2e0d0100000768050100000778000100000758b00000768150e0001f0100000758e00000768000137500000748fe290d510000007885d0c0100000738))))))) (unpack 100 0x0)) (.cut .t 0 (unpack 100 0x0)
    (.cut .b 0 (.cut .a 0 (.cut .t 659 (.cut .c 0 (unpack 100 0x0000d70100000a180001f4000009f8ee01000009e800100000618be36000000a28) (unpack 100
    0x001f01000029280001d01f0100002908110000029181d0e001a01e7d01000028e80001d01000025d8e000025e8180e0001e01f01a31a031a4e01000025281d0000025580001f7500002298fe3a0d01000022880001d01f0100000b3801d14000000b48200e0100000ae8)) (unpack 100 0x0)) (.cut .t 0 (unpack 100 0x0) (.cut .c 0 (.cut .d 0 (unpack 100
    0x00501000012d8bb031a4b01000012b80001f400001278eb010000126801b01000011880000d7500000f68fb0100000f58050100000b18b00000b28150b790000012e8) (unpack 100
    0x000001e4f0100077778000297500077748fe010007773801e0100076f98001157500069e58fe0100069e4800100018048be01000180386b000077788770b01a0001d7010000280801e01000025081c000002818280b01a)) (unpack 100 0x000000100003fe8bd0100003fd800100003738bd01000037282f0000040383b0b01a430e)))) (unpack 100
    0x000000437010000a8880310000a6b8be010000a6a801e0100007cd83300000a8983f0c01a030100001508051000014b8bc01000014a801c01000013380001f0100000e28e00000e38180c4b000001518570ea20d01aaa0b)))))))) (.cut .a 0 (unpack 100
    0x0001c01f01e01a00001f4e7aad11a0001f01e11a011a4d100000000b81c0c110000009801c490000000c800001f4c01e31a031a4d01a0301a3001f4a7e01d100000000d81c0c01000000b801c430000000e84f09) (.cut .s 0 (.cut .t 129 (.cut .t 13 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x00010000015800100000158bb000001d4f7b31ad00000158031a4b1d0e01a0301000001383001a400000138eb30001b01b01baf01b01a1300000013801b220e410000001484d0d0100000118000100000128001a4e001a01e7d1a0a1f0b010000010800001e4d7000000e8110bd9000000168) (.cut .t 22 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x03000001c4e7daf0001e4d01fac190a01a01c01a0531a01c7aae01000001e800001c4f01a0001f4a7c01000001c80001a0001f4a7cda100e310000001e83d0d010000019800000100000188b00000198150e001a01e7d230a280cb4000000238) (.cut .t 33 (unpack 100 0x0) (.cut .t 0 (.cut .b 0 (unpack 100
    0x0005100000318bbee0100000308000001b4e001e4bdf51a051a4b01b0100000308001a4b0001b01000002b80001f01000002a8e000002b8180b2a0000002c801b390e01a6c000000328780d00001e4d01e01f01d01000002d800100000288be01a2a0000002e80001e400000258ed460b) (unpack 100
    0x0000001f4c7bae0100000348170d00001a001a4dacde010000033800001e01f01aac01a00001e4f700000308110c01000002f80000d701000002c801c120000002d81e0e01000002985b000000338670d850b)) (.cut .b 0 (unpack 100
    0x0000001e4d7baf001b01f7e001f01e7b000d75a0000d75a8d0000d75a01dbb01a00001f4e01da000003f8140b01000003e8030100000388b00000398150b00001f4b51a051a4d051a01d7b31a031a4b2200000038801b310eb000000042801d01b) (.cut .a 0 (unpack 100
    0x00001f4c0001c4d01c01f01c100e51a051a4d01a0501a01d700000438110c01000004180001d4000003e8ec01000003d8000001f4d7c010000037801c17000000388230e8700000044801d) (.cut .c 0 (.cut .t 80 (.cut .d 0 (unpack 100
    0x0000d70100000408000d70100000408fb000d7001a400000408001a4b180c01000003e80001c4000003e8eb01000003d80001b01f01b01a0001f4a7b01a03100000398bb01a290000003c8350c000100000378b0000038801c180bb5000000418) (.cut .t 61 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x0001f01c01e010000043800001f4e7aac010000041800001f4e7000003e8110c3f000000448) (unpack 100
    0x03000d75a8e3000d75a3000d75a8e120b01a3000d701000004e8f000004f8190b00001175a8a0001175000004d8fb1c0c01a0301a01a0001f01e7aac130a180b01a000001b01b7fae01a001f01e01aab01b0100000468030001f4e7aaadb38000000488440c0100000438)))) (unpack 100 0x0)) (.cut .t 69 (unpack 100 0x0) (.cut .d 0 (.cut .t 94 (.cut .a 0 (unpack
    100 0x0001f01c001175a0001175a8d01a0301a301a4daadc01000004a80001d400000468ec440000004e8) (.cut .t 77 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x000001d4b7f01a001a4b01a001a4d001a01d7b01a0001d4000004e8eb38000000538) (.cut .t 84 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x00001f31a7c031a01c7d01a000011751a8dbaec26000000588) (unpack 100 0x00001d01f7cab01000005d8000001b4f01aac001f01a0001f4a7c100b210000005d82d0d01a00001d4c01f01a0001f4a7c01a0351a351a4caadd0100000598320000005d83e0b000001d4b01baf01b01000005b80351a01b01aa000005b8140d320000005c80001d400000598eb4e0c0100000588))))))
    (unpack 100 0x0)) (.cut .t 85 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x00031a4c001f31a031a4cde01a000001c01c7f01cde100a150d01a000013701a01ebdea110c01000005e803001175a3001175a8d120000005781e0c76000000638) (.cut .t 97 (unpack 100 0x0) (.cut .b 0 (.cut .t 109 (.cut .a 0 (unpack 100
    0x0001f000d75a0000d75a8e01a0001f31a031a4eda100d2c000000658) (unpack 100 0x001000006c805000d75a8000006c8120e05000d75a8000006c80000d75a8e1c0b01a0000d701000006a8000d7001b01f01b01ad000006a81b0e001a0001f4a7edb3d0000006b8490d010000068800001f4e0100000688000011701a8eb00000688150d2a0a2f0b0100000668)) (unpack 100
    0x0)) (.cut .t 110 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x000001e01d7caf01c0100000758000001d4c7f001375a0001375a8c1b000000758270e01a00001f01a7c001a01c7e130a180d01000007180301000007083001a01e700000708110d200000007182c0c9e000000768) (.cut .t 117 (unpack 100 0x0) (.cut .t 0 (unpack 100
    0x000001000007a8bcee001f01000007a8001a4c001a01c7e1d0d01a350b00001a4b7e00001f4a7eab01a0001f01b01a0001f01b7aae0001f4a01eab51a250000007a8310d01000007780050100000778be001a0001f4a7edd1d0a220b7e0c) (.cut .b 0 (unpack 100 0x0301a301a4b01e01b100000007d801d01b) (.cut .a 0 (unpack 100
    0x0501000007d85301a4000007d8ec00001c4f7a01cde2a0a01d) (.cut .c 0 (unpack 100 0x00501000007d8bc501000007d85301a301a4ba000007d8140c230e501000007d85301a4000007d8ec5301a4000007d801c110e300b690a) (unpack 100
    0x000001e4d7bac000001e4c7bad001e01c01dab01c1c0f01b000d75a0000d75a8c0000d75a01cbe0000d75a01c01eeb0000001b01b7d01bdf01b51a160c1b0e0001f51a7c051a051a4cae160b3a0a01000007d8))))))))))))))))))))))) (unpack 100 0x0)) (.cut .t 55 (.cut .b 0 (unpack 100
    0x000001d4b01b01fde001f01e7b0100000108000001b4f01aae001a001a4eab19000000108250d0001a00001d4f7aae1000000010801d1f0b01000000e80301a30001e4f01eaadd01000000b81d0000000d8290ba6000000118) (.cut .t 17 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x000001e4d7c0001e4c01d01cdf01c01000001880301a3001f4a7cd00000188170e01a00001a4c001c01f01a001a4c100e1b0a200d01a00031a4e01a000001f4a7eaadd19000000158250c94000000198) (.cut .t 24 (unpack 100 0x0) (.cut .t 0 (.cut .b 0 (unpack 100
    0x000001d01f7aaedb01000002080001b01b01e01b01f01b01b0100000208001a4e001a001000001d8be110b01a3e0000002184a0d0000001d4f7aae01000001c8170000001e80001f01000001a80001f4a7e170000001b8230d4a0b) (unpack 100 0x000100000218bd000001d4f7cae010000021800001f4c51a051a4c01a0301a301a4caade01000001d82c000000218380d530b))
    (.cut .b 0 (unpack 100 0x000001b4e01bad0001b01d01b01bde01b01d160f01b51a051a4b0100000258000001f4b01b01b01b100d01f01b31a031a4b240a290e000001e4f01ead01f31a130a01e1b0b8900000027801d01b) (.cut .a 0 (unpack 100
    0x000001e4c7d0001c4e001e4c01d100f01a00001d4f7aac51a051a4c01a0001d01f01c00001d4f7caa31a01c1c0a210e5e00000028801d) (.cut .c 0 (.cut .t 44 (.cut .t 0 (unpack 100 0x00501a5001f4a7b01a100c150e050100000258bc5001f01c0001f4c7a31a1300000025801c220e340b) (unpack 100
    0x0001b4e001b01e7c01b01f01b01c00001f4b7caa31a031a4b01a00001b4e01b01f01b01000002880001a400000288eb2a0a2f0c00001b01c01baf01b01a00001b4f01baadc01b2500000028801c340e00001e01c7f01a001a4c1300000028801c01e250b)) (unpack 100 0x0)) (.cut .t 40 (unpack 100 0x0) (.cut .t 0 (unpack 100
    0x000001b4f001b01b01fad01b01000002d800001f4d7aab01a2f0c340e000001d4e7f001e01f7d01000002d81d0c0001f01d01c01a01a100000002c80001f01d700000298110c310e570b) (.cut .a 0 (unpack 100 0x00001a4c70000030801c01e) (.cut .d 0 (unpack 100 0x00001a4b001a0001d4f01d01adb130c000001d4c01caf01d100a01c180b3a00000030801c)
    (unpack 100 0x531a531a4c01a0001a0001e01c7f01add001e01f01a0001e01f7aad160c2d0a320b0100000338000001e4b7f001e01b01fad01a000001d4e7f001e01f7d130a180b0100000318050100000308b00000318150b58000000338640c))))))))))))) (unpack 100 0x0))))))) (.cut .a 0 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x0) (.cut .s 0 (.cut .a
    0 (unpack 100 0x011000000a8011000000b8b9) (.cut .s 0 (.cut .t 45 (.cut .b 0 (unpack 100 0x0000001d4b7f01ade001a001a4eab01a00001b4f01e01b01a100000000f81c0d001a0001e4a7ddb01000000d80001e11a011a4d11a100000000c81c0b78000000108) (.cut .t 16 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x000001d01c7f01cde01000001580001f31a031a4c01a001a4e16000000158220d010000012800001a4e01a0001e4a7d130a180c66000000168) (.cut .t 22 (unpack 100 0x0) (.cut .t 0 (.cut .b 0 (unpack 100
    0x0001e4b01000001d800001b4f01a001a4b01000001b800001b4f01a001a4b01a130000001b81f0e0001f01000001a8e000001b800100000198be250b0100000188700000001d87c0d0001f01000001a800001d4f7aae01a1d0000001b80301a01e700000188110d3e0b) (unpack 100
    0x000001000001c80001f01000001b8e000001c8180c0001a4a0001f4000001a8ec170e01a450000001d8510d560b)) (.cut .b 0 (unpack 100 0x000001e4b7d001b01e01b01ddf00001e4f7d01e01d01f130b01b0100000208031a4e01b4600000021801d01b) (.cut .a 0 (unpack 100
    0x000001d4f7c01000002080531a400000208ec0531a40000020801c110e3900000021801d) (.cut .c 0 (unpack 100
    0x0000001c4b7e001b01e7c01b160f001e01c01fab01c00001f4b7caa31a031a4b01000002280300001e4f7baa01b100a150c01a000001f4b7c001c01c01f01cdb010000020800531a4b700000208110c380a3d0e000001e4f7c010000020800100000208bc210a031000001f8be330bdd000000258) (.cut .t 34 (unpack 100 0x0) (.cut .t 0 (unpack 100
    0x0000001d4c01daf01c100b0100000268050100000258b00000268150c380e00100000268050100000258b00000268150c000001d4f7c01000002481400000025803100000238bc2d0e550b) (.cut .a 0 (unpack 100 0x00001d01f7ca0000028801c01e) (.cut .d 0 (unpack 100 0x0000001b4d7f001d01f7b130c01b1b00000028801c) (unpack 100
    0x000d7000001e4c7b00001e4c7b01e01c01b130f210d260a000d70001e4c01f01dda140b000d7001e01b01f01dda01b170c0000001e4f7dabdc100a31000002a80001f01d31a031a4c100a150b0100000298000001b01e01bafdd001f01d7b01a001a4b220000002982e0c))))))))))))) (unpack 100 0x0)) (.cut .t 32 (.cut .b 0 (unpack 100
    0x02031a001f01e01b31add11a0311a311a4da000000d8140b11000000b8011000000b8bb45094a0a) (.cut .t 0 (unpack 100 0x0) (.cut .s 0 (.cut .a 0 (unpack 100 0x0001a001a4c000001d4c7faa01c100e01a00001e01f7c01eda100d01a00001a0001f4a7edd100a150c51000000138) (.cut .t 19 (unpack 100 0x0) (.cut .t 0 (unpack 100
    0x00301a01c01e01a01a100d150b3010000017830001e01f7b01a001a4e001a01e7b01a1f0000001782b0d0001e0100000158e0000016803100000148bd250b630c) (.cut .b 0 (unpack 100 0x00001d4b01f01b01a0001d01b01f01bda100e01b270000001a801d01b) (.cut .a 0 (unpack 100 0x000001e01d7caf01a001a4c00001d01c7faa01c100e2a0000001a801d) (.cut
    .c 0 (unpack 100 0x000001e4c7b01b01c01f00001b4c7faa00001f01e7c01c01f100a150b01a0001b4a7c00001b4c0001c4b01b01cdf01b190a01c210e0001a4c00001c4f7b01a001a4c130e1e0a00001c4f01a001a4c00001c01c7faa01c100e240a290bb80000001d8) (unpack 100
    0x501000001f85301a4000001f8ec5301a4000001f800001d4b0001d4b01d01bdf01b190a1e0c300e01a00001000001d8bc000001d4c7f01ad000001d801c1a0e2c0000001e8380b01000001b8))))))) (unpack 100 0x2)))) (unpack 100 0x0)))) (.cut .a 0 (unpack 100 0x001100000098b9) (.cut .s 0 (.cut .t 24 (.cut .b 0 (unpack 100 0x011a) (.cut .t 0
    (unpack 100 0x1) (.cut .a 0 (unpack 100 0x000001c01d01cafde001f01e7c01a11a011a4d011a011a4dac31000000108) (.cut .t 16 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x0031a0001b4d01b01f01b31a130e031a01e7b010000013800001b4f001f4b01a00001f4b7aae0001f4a01eab01a2b000000138370d690000001580001d01f01e01a01d100000001281c0b) (.cut .a 0 (unpack 100 0x00001f31a7e001f31a031a4edc01000001380001a001a4e001a01e7c01a16000000138220d49000000158) (unpack 100
    0x0301a301a4bae301a301a4b30001d01b7faa01b100e1e0c301a01e01cab01000001680001a0001b4c01f01b01a100e001f01b01a00001f4b7aae160c31a00001f31a7e001f31a031a4edc19000000158250b5e0000001686a0d01a))))))) (unpack 100 0x0)) (.cut .t 21 (.cut .b 0 (unpack 100 0x011000000b8) (.cut .t 11 (unpack 100 0x1) (.cut .a 0 (unpack
    100 0x011000000e8011000000e8b9) (.cut .s 0 (.cut .t 14 (unpack 100 0x1) (.cut .b 0 (unpack 100 0x00001f01e7b0100000108000001f4e11aabd00000108170d00001f4e11aa0000010801d170b4a0a) (.cut .t 15 (unpack 100 0x1) (.cut .a 0 (unpack 100 0x00001d4f001d01f7c01e01c01d01c01f01e01c00001f4e7caa01a001a4d3a0a) (.cut .t 16
    (unpack 100 0x0) (.cut .c 0 (unpack 100 0x0000001b01b7e01bdc01b01b01c190f00001c4f01cae01c01c01f160b01e000001b4c7f001f4b100e150a00001b01b7f001f4b01e130a180c01b000001f4e7cabda82000000138) (unpack 100
    0x0000001d4e7c01d01c100f150b31a0001d4b001b01d01bac01f01b31a1c0e00001f01e7bad001b01b01daf01b01e01b01b01d01b01f01b31a031a4e3a0c01a0300001f4e7caad00000148170b01a))))))) (.cut .t 20 (.cut .t 14 (unpack 100 0x1) (.cut .b 0 (unpack 100 0x0001b01f01e01b110000010801100000108bd240a011000000f8bb) (.cut .a 0 (unpack
    100 0x00001c4f0001f4c01d01c01f100e01c110000010801100000108bd350a) (unpack 100 0x3000001d01b7f001d01f7b130e180c1d0a01a30001c4f01e01a00001d01f01d01fde100a150c26000000138320b010000011800001c4b01b01c01f01b01e01c000001b01b01b01bdf100e150c1a0a00001c4f001c01c01fae01c160a1b0b560a5b0d1100000108)))) (unpack 100
    0x0)))))) (unpack 100 0x0)))))))) (unpack 100 0x001100000098b901b011000000a8011000000b8b901b1b0901c01b011000000d8011000000e8b901b0110000010801100000118b901b1b0901c01b4009))), ?_⟩
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem accepted_5_29 : Covered 5 29 (initial 7 ⟨2,0⟩) :=
  node_29_0

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_31_0 : Covered 5 31 ⟨⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨9,0⟩,⟨10,0⟩⟩ := by
  refine ⟨(.cut .a 0 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (.cut .a 0 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x0) (.cut .s 0 (.cut .a 0 (unpack 100 0x00001f01e01dac01c01f01e11a011a4d01c01c250000000b800001c4f0001c4f01c01d01c01c01f160e01d01a01a00001f4e01a00001f4e7aad160000000b8220c01c530000000c85f09) (.cut .s 0 (.cut .t
    61 (.cut .b 0 (unpack 100 0x0000001e4b7d01bdf001f4b01a001a4b00001b4f7a01bde000001f4e7b01b01b01f130a01b01e1e0d000001f4b7eadda01000000f800001d01f01aae0001f4a01ead190a1e0b01000000e800301a4e301a3001f4a7edd01a190000000d8250bbe000000128) (.cut .t 18 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x000001e4d7c0001c01c7e01d01c100f01a000001e4d7faadc31a031a4e01a0301a3001e01f7aac01a00001f4c7aae1f0000001882b0d01a00001a4e01a0301a301a4eaadd19000000168250c970000001a8) (.cut .t 25 (unpack 100 0x0) (.cut .t 0 (.cut .b 0 (unpack 100
    0x00010000023800001f4d01f010000021814000000228200b2f0e00301a4b01000002181100000023800100000208bb00531a4b70000020801b140e420d01a000001f01000001d8e000001e8180e0001f01000001c8e000001d80001f4000001a8ee280d49000000208550b) (unpack 100
    0x000001d01f7c0100000238140e00001c01c01caedf01c01000002380001f4a7c01a00531a4c700000208110e3e0d01a5e0b)) (.cut .b 0 (unpack 100 0x000001e4d001e01d7f100b01b01000002880501a4a7b0001b40000025801b110e01d4300000029801b) (.cut .a 0 (unpack 100 0x0301a01a000001e4d7faadc01a0501a01c700000268110e01d310000002a8) (.cut
    .t 0 (unpack 100 0x000001f01d7c01000002d800001d4f7000002b8110c01000002a8330b380e000000d701a8bb000002d801b180c01000002b8000001e4f7c01000002a801c0100000288210000002b82d0b0301a3001c01f01caadb01a00001f4b01a01bda100c0100000268340000002a800501a4c700000268110b550eb10d) (.cut .c 0 (unpack 100
    0x0001a0001e4f01aab0001e4b001e01b7f01a00001e4f7aab1f0c01b01c3900000030801b01e) (.cut .d 0 (unpack 100 0x0000001c4b7fad01a0001c01d01c01cdf01d01a160b001b01f01d00001b4f7daa0001f01d7aab220c0100000318050100000308b00000318150b00001b01f7d01a00001f4d7aab190a01b210c9800000033801b) (.cut .a 0 (unpack 100
    0x000001e4f7d01a00001f4e7d01e01f01d0001e01f7daa1f0c0100000338050100000308baec4a0a) (.cut .t 52 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x0001e01f01b01d51a01b01a0301a4a7b1f0a) (.cut .t 0 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x03100000398) (unpack 100
    0x0001b01c7f00001d4b7c01b01c01f130e0001d4c01c01f01e100b000001c01c7faedb100a00001c4f0001c4b01c01fde001c01f01eab220a270d01b01c0000001c01c7fae000d75a140d190b0000d75a0001f4e001f01e7b000d75a170d00001e4d7f01e01d01f01e000d75a0000d75a8d270b4e0c700a3100000398)))))))))))))))) (unpack 100 0x0)) (.cut .t 37 (.cut .b 0
    (unpack 100 0x00001b4f01e01b01a000001f4e7baadd31a0001e31a031a4dd000000e8170b01a0011a001f01e11aad100000000b81c0b600a) (.cut .t 0 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x000001e01c7d01cdf31a031a4c01a001a4e01a0001f01a0001f4a7c01e01a16000000138220d01000001080001e01a001a4dd00000118170c70000000158) (.cut .t 20
    (unpack 100 0x0) (.cut .t 0 (unpack 100 0x000001f4c0100000198110e00001f31a7ca00000198031a4e1a0d01a370b0001a4e0001a4e7b01a000001e4f7b010000018800301a4b700000188110e001000001880001f4a7e140b410000001984d0d01000001680301a01e01a0001a001a4eaadd19000000188250b970c) (.cut .b 0 (unpack 100
    0x0001a0001e4d01f01adb01a000001d4b7f01bda100e001a01e7b330000001d801d01b) (.cut .a 0 (unpack 100 0x000001f4d7c01e01c01d01c01f01000001d800001d4f7aac01000001b80001c4000001b8ee490000001e801d) (.cut .c 0 (unpack 100
    0x0531a531a4b01a001a4c000001c4b01caf01b100a01c180e00001c4f7a01c01e100b000001b01b7f01a0001f4a7b01a190c1e0e00001e4f01000001c8110c0001c01f01aa000001c80001f4a7c1d0e370b5e0aa5000000208) (.cut .t 30 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x00010000020800100000208bc180a0531a01c700000208110e) (unpack 100
    0x000001e01c7dafdb00001e4b0001b4e01b01b01b01e01b160d210f001d01f7b2f0c01a00001e01c01daf01c100a150b01a0301a3001d01f7aab100a150c01a0000001d4f7bac0001c01c7d01f01c100b010000020800531a4b700000208110c400a450e))))))))))) (unpack 100 0x0)))) (.cut .a 0 (unpack 100 0x0011000000a8b9) (.cut .s 0 (.cut .t 32 (.cut .b 0
    (unpack 100 0x000001f4e7b31a001b01f01e01b31a100d01a0301a30001f4e7aad100000000d81c0b11a011a4b4d0000000e8) (.cut .t 14 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x00001d4c01f01a0001f4a7c01e01a00001c4f01c01eda100d01a00001a4e001a01e7d100a150c4c000000138) (.cut .t 18 (unpack 100 0x0) (.cut .t 0 (unpack 100
    0x000001c4f01c01a00001f4c7aae190d0100000158280b00001a4e7b001f01b01a001a4e001a01e7b190d010000015800001e01d7f01a001a4e01a0301a301a4eaadd25000000168310b660c) (.cut .b 0 (unpack 100 0x00001d01f7b31a031a4e031a01e7b01d1f00000019801b) (.cut .a 0 (unpack 100 0x0031a031a4c031a031a4cae01d19000000198) (.cut .t 0
    (unpack 100 0x000001a4c7e01adb001000001a80001e4b01f01a0001f4a7b01a190c00001b4c001b01c01b01b01c100f01b01a210000001a800001b4f01baadc3c0e31000001880001c01f01a0001f4a7c31a031a4e1c0000001a8280b9e0d) (.cut .c 0 (unpack 100 0x0000001f4b7e01b01b100c0001c4b01e01c01b01b01c160f01b01c350000001c801e01b) (.cut .a 0
    (unpack 100 0x000001e4c7d01c01f01000001d80001e01d01f01ad000001d8170c350000001e80001c01d01c01f01c100000001c81c0e) (unpack 100 0x531a531a4b01a000001e01d7fabda100c01a000001c4d7b0001b01b7d01bdc00001d4c7b0001b01b7c01b01c01b130d01b01c270f01a001a4b01a0001b01f01a0001d01f7aab160000001d8220c760000001e8820e)))))))))))
    (unpack 100 0x0)) (.cut .t 25 (.cut .b 0 (unpack 100 0x0311a311a4d11a011a4b11000000a801b200000000d8) (.cut .t 13 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0001a0001c4f01c01ade00001e01c01caf01c100a01e180d01a00001f01e7daadc41000000108) (.cut .t 16 (unpack 100 0x0) (.cut .t 0 (unpack 100
    0x030100000138bd3010000013830001a4c001f01a0001f4a7c100e01a1e0000001382a0d390b301000001383001a001f01b01aae001a01e7b01a1c000000138280d0001f01e01aaa01d100b4b0c) (.cut .b 0 (unpack 100 0x00001f01b7e01bd0000015801d01b) (.cut .a 0 (unpack 100 0x000001f01e7cad01c01f01a001a4c000001c4d01cafda01c130e330a01d) (.cut .c
    0 (unpack 100 0x00001a4c0001f4b01a001a4c100e0001c4f01a001a4c001a01c7e190b380a) (unpack 100 0x000001e4c7dab0001e01b7d01bdc00001c01d7b001b01d01b01b01b01d01b160c01b270e01c01b01d01b01c3b0f01b31a031a4c01a0301a301a4b300001d4b7faa3001d01f7aab190c27000000188330e0301a3001f4a7cd0000018801e1a0b01a))))))))) (unpack 100
    0x0))))))) (.cut .a 0 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x0) (.cut .s 0 (.cut .a 0 (unpack 100 0x0) (.cut .s 0 (unpack 100 0x2) (.cut .s 0 (.cut .t 21 (.cut .b 0 (unpack 100 0x011000000b801b) (.cut .a 0 (unpack 100 0x011000000e8) (.cut .t 14 (unpack 100 0x1) (.cut .b 0 (unpack 100
    0x00001b4f0001b4d01b01b01f100e01b0100000108000001b4f7e01a001f01e01aab19000000108250d0001f01e0001f4e7a1000000010801d1f0b740a) (.cut .t 15 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x00001f4e001f01e7c01a000001f4e7caadd22000000118) (.cut .t 16 (unpack 100 0x0) (.cut .c 0 (unpack 100
    0x0000001f4c7eab0001b4f01e01bdc01b01b01c01f01b00001e01c01cafdb100a0001b01c01f01bda100e00001e4b01b01f01b100a01e180c01b000001c4f7e001e4c100b150a8b000000138) (unpack 100
    0x00001d01f01eacdb0001f4b001b01f01bac01e01b01c01b1f0d01b01c01f01b31a031a4e01c01b000001f4b01aaedc001a001f01a7e001f01a0001f4a7e100c210b350a0100000118))))))))) (unpack 100 0x0)) (.cut .t 17 (.cut .b 0 (unpack 100 0x011000000a801b) (unpack 100
    0x000001d4b7c01bdf0001d4b001b01d01bac01b01f190e01c01b01000001080000001c4b7fae0001b4f001b01f7e100c11a001f01e01c11adb330000001083f0d11000000e80000001c4f7e01cdd01c01f01e01c11a01d11a25000000108310b011a011000000e8bb110c11000000d8011000000d8bb)) (unpack 100 0x0))))) (unpack 100 0x011000000f801100000108b901b)))))
    (unpack 100 0x0011000000b8011000000b8b901b011000000d8011000000e8b901b1b0901c01b4009))), ?_⟩
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem accepted_5_31 : Covered 5 31 (initial 8 ⟨2,0⟩) :=
  node_31_0

end FivePrimeRatios

open FivePrimeRatios

theorem OMA.solution : OMA.R_OeisA63880_unique_primitive_108_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro r s t a b c d f hrange hr hs ht hrs hst ha hb hc hd hf
  change value 3 a * value 5 b * value r c * value s d * value t f ≠ 2
  rcases hrange with rfl | rfl | rfl | rfl | rfl | rfl
  · exact apply_tree (q := 5) (u := 1) (X := ⟨2,0⟩) (by decide) hr hs ht hrs hst
      ⟨ha, Or.inl rfl⟩ hb hc hd hf (by decide) (by decide) accepted_5_7
  · exact apply_tree (q := 5) (u := 2) (X := ⟨2,0⟩) (by decide) hr hs ht hrs hst
      ⟨ha, Or.inl rfl⟩ hb hc hd hf (by decide) (by decide) accepted_5_11
  · exact apply_tree (q := 5) (u := 5) (X := ⟨2,0⟩) (by decide) hr hs ht hrs hst
      ⟨ha, Or.inl rfl⟩ hb hc hd hf (by decide) (by decide) accepted_5_19
  · exact apply_tree (q := 5) (u := 6) (X := ⟨2,0⟩) (by decide) hr hs ht hrs hst
      ⟨ha, Or.inl rfl⟩ hb hc hd hf (by decide) (by decide) accepted_5_23
  · exact apply_tree (q := 5) (u := 7) (X := ⟨2,0⟩) (by decide) hr hs ht hrs hst
      ⟨ha, Or.inl rfl⟩ hb hc hd hf (by decide) (by decide) accepted_5_29
  · exact apply_tree (q := 5) (u := 8) (X := ⟨2,0⟩) (by decide) hr hs ht hrs hst
      ⟨ha, Or.inl rfl⟩ hb hc hd hf (by decide) (by decide) accepted_5_31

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
private theorem node_13_0 : Covered 5 13 ⟨⟨7,0⟩,⟨3,3⟩,⟨2,2⟩,⟨2,0⟩,⟨2,0⟩,⟨426,510⟩,⟨191,0⟩⟩ := by
  refine ⟨(.cut .a 0 (.cut .t 657 (.cut .s 0 (.cut .t 584 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (unpack 100
    0x002001d70100002808f901000027e81c000002818001f01e010000285811093d000002868000100002868001f01e0100002898110901000028582a0000028a836090001f701a001f701a8e120000028d80501000028d8bae920001f4e01000029081109160901000028b85209) (unpack 100
    0x000000d7001775aca0001f4e01000026d8110901000026a82e0000026e84193d0000026f800001f01e700002718000d6590100002708220000027582e090000116001f659010000274816000002788419250000027b800301a4a001765901000027a8180000027e824095909)) (.cut .s 0 (unpack 100
    0x0000d60001f01e01000025b8110000025c81d0900001f4e01000025c8110000025d81d09001a001365901000025d81509600000026080200296590017659f00002668020017751a0017751a8e01a15090100002678240000026b830094d09) (unpack 100
    0x000025659002f701a002f701a8e01000024b81c09280000024d8024194000024f8e90001000025080001170100002508f00002518190900116592f0000025380001d6000d70100002568f91600000257822096109)))) (.cut .t 582 (.cut .t 524 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (unpack 100
    0x00001a4a000d659001e0100002398e90100002368280000023a802001d659002965901000023b819000002408250905100002418219030100002438b000024481509001160198901000024083b09) (unpack 100
    0x00001f75a001165900176590100002288200000022b8020301a4000022e8e9000d65901000022c8220000022f82e09050310000231821941901000023081b00000235850100002358b9340000023684009)) (.cut .s 0 (unpack 100
    0x0000100002188b000021980301000021a8b000021b81509001000021c8b93b0000021d8040011659002b659f00002208190900001775a001365901000022082191c000002238004019400002268001f659150a1a094609) (unpack 100
    0x00001f01e51aaa00176590001f01e01000020e8110000020f81d09400100002108b921911094a0000021180001f60001f01e01a01000021381400000215820092192c00000216800030100002168b000021780001f4e010000217811092a000002188001f01e010000218811094b00000219857099309)))) (unpack 100 0x0))) (unpack 100 0x0)) (.cut .t 0 (unpack 100 0x1)
    (.cut .s 0 (.cut .t 0 (unpack 100 0x0) (.cut .s 0 (.cut .a 0 (.cut .t 0 (unpack 100 0x0) (.cut .s 0 (.cut .t 0 (unpack 100 0x0) (.cut .s 0 (unpack 100 0x00001e010024c7b80001f01001e3108e001e3118180e2a00024c908001e0100415bd80000d75002f1028fe01002f101829090100199cb86d000415fe8201901a7901a01a) (.cut .t 80513
    (.cut .t 24441 (unpack 100 0x0) (.cut .s 0 (unpack 100 0x0001f701000b9a48031a4e01000b9a280001f4000add18ee01000add08390000b9a5800010013a7c8be010013a7b80000d7500119c98fe0100119c883309) (unpack 100
    0x2000c1701a00c1701a8e01000786a8001017500073618fe0100073608370000786c843090501000a36d800017750009a388fe010009a378260000a36e83209))) (unpack 100 0x0)))) (unpack 100
    0x003010002c7f8001a4e1100002c80805010002f6c801e010002ea881800002f6d82409419000100034a5801e0100033b1818000034a68000d6592b0900116001f65941900001f4e0100053f4801e01000518081e000053f58001765931094409010002b2b8c900005f7a8))) (unpack 100 0x0)) (.cut .a 0 (.cut .t 11052 (.cut .t 5377 (unpack 100 0x0) (.cut .s 0
    (unpack 100 0x0000d60010001e0080510001db68be010001db5822092b00001e018000310001e4f8be010001e4e81800001e9e82409000001a4e7a0013659010001f4181b000020a08270920029659001765923010002b2b801e010002a89818090100027a5827093a09) (.cut .s 0 (unpack 100
    0x0000003d7500018158fe01000181481c000018458001e0100018768e938000018a8800116590001d600497010001b4b800013750001b0e8fe010001b0d82a093300001b4c83f09) (unpack 100 0x000010001549800100015268be180a00256592400001595800010001682801e010001659818000016838240902419400017888e9)))) (unpack 100 0x0)) (unpack 100 0x0))))
    (.cut .t 0 (unpack 100 0x0) (.cut .a 0 (.cut .s 0 (.cut .t 5239 (.cut .t 3536 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (unpack 100 0x0000477010001300800100012e58be1c0a2190100012c882e0000133b8000100013b4800100013968be010001395822000013b582e09001163010001476803100014568be010001455822090100013b483509) (unpack
    100 0x0000005970100010978f00010988190e1e000010ad8000d65901000108183b000010d8805010001131801e01000111b818000011328240902001d659010001190812000011f4800296592509)) (.cut .s 0 (unpack 100
    0x00001e010000f3b8e0000f4d82191b00000f7084190000001f4000101c8ee01000101b81b000010308003100010448be01000104381809430000105884f09) (unpack 100 0x00002b7010000ded803010000ddf8b0000de08150e2800000dee8001165900176594200000e4680200010000ea380010000e948be010000e9382200000ea482e09000d6593a00000ee684609)))) (unpack
    100 0x0)) (.cut .t 3481 (.cut .t 2635 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (unpack 100 0x000001d7010000cb68001a4e1500000cb780013659010000ca083200000ce682194100000cff804001f010000d7e801e010000d7181b09010000d1782a00000d7f8001f6593d09) (unpack 100
    0x0000000d750000baf8fe010000bae81c00000bb88000d7010000bdf801e010000bd681c094800000be080000043750000c128fe010000c1181c00000c1d8280904001165980000c738002b6591909)) (.cut .s 0 (unpack 100
    0x0001f6001d7010000b1580001f40000b0e8ee010000b0d829093200000b1682190000010000b6d80010000b658be010000b6482200000b6e8003d7010000b7f801e010000b7681c094e00000b80800357010000ba5800047750000b9c8fe010000b9b82a098800000ba689409) (unpack 100
    0x00001f010000a598000177010000a528f0000a538190e2b00000a5a8001765900001f40000a7f8ee010000a7e81b095d00000a86804000137010000ab4800025750000aad8fe010000aac82a00000ab5836092193e00000ad484a09)))) (unpack 100 0x0))) (unpack 100 0x0)))))), ?_⟩
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_1 : Covered 5 13 ⟨⟨7,0⟩,⟨3,3⟩,⟨2,2⟩,⟨2,0⟩,⟨2,0⟩,⟨511,638⟩,⟨191,0⟩⟩ := by
  refine ⟨(.cut .a 0 (unpack 100 0x011101100002038012191100002028e0000206818090000d60001f4e01aa901901000020681e000002088002960011659001365901000020881d094b0976097b091100001da88a098f0000020b8) (.cut .t 0 (unpack 100 0x1) (.cut .s 0 (.cut .t 0 (unpack 100 0x0) (.cut .s 0 (.cut .a 0 (.cut .t 2608 (.cut .s 0 (.cut .t 2329
    (unpack 100 0x0) (.cut .s 0 (unpack 100 0x000d6000100009d28000617500009cd8fe0100009cc826000009d3832090001370100009df803100009d98be0100009d8826000009e08320900296001165900136591309) (unpack 100
    0x0000d60025659c000092f8001360001e0100009608e0000966818092109000001f4000096d8ee01000096c81b000009718001d6592193109))) (.cut .t 2319 (.cut .t 2081 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x40001f0100008ac80001f400008a88ee0100008a7828000008ad8340902002b70100008d180004f7500008ce8fe0100008cd82a092f000008d283b090001e0100008eb8e00008f084192191e09) (.cut .s 0 (unpack 100
    0x000010000875805100008718be0100008708220000087680031000087a8be010000879818094a0000087e8000001d75000088c8fe01000088b81c0000089082809) (unpack 100 0x00000100008258b00008268150e1a00000829803010000841801e01000083e818000008428240920001f010000864805100008608be01000085f82500000865831093609)))) (unpack 100 0x0)))
    (unpack 100 0x0)) (unpack 100 0x0)) (.cut .a 0 (.cut .t 2073 (.cut .s 0 (.cut .t 1890 (unpack 100 0x0) (.cut .s 0 (unpack 100 0x0000d600100007d5801e0100007d18180921000007d68001360004f70100007fa80001f400007f78ee0100007f6829000007fb835093e0900010000801801e0100007fe818000008028219002b6592e09) (unpack 100
    0x0001360025701000076f8001000076d8be01000076c826092f000007708000100007828000137500007808fe01000077f826000007838001d659390940002970100007a4801e0100007a081c000007a58280920017659893709))) (.cut .t 1878 (.cut .t 1729 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x0001e0100007138e0000716821900001f7010000732800043701000072f8fa120e250000073380031a4e0100007358110901000072d8500000073885c090030100007448000100007408baee1b000007458001000074980001f4a7e01000074781e0901000073e8530000074a8001f6596609) (unpack 100
    0x003004370100006c48f00006c58190e1e000006c684190000d6001d659c00006e6816090000100006ef80001f4a7e0100006ed81e000006f08003100006f28be0100006f18180946000006f582419495809))) (unpack 100 0x0))) (unpack 100 0x0)) (.cut .t 0 (unpack 100 0x0) (.cut .s 0 (.cut .t 0 (unpack 100 0x0) (.cut .a 0 (.cut .s 0 (unpack 100
    0x0) (.cut .t 0 (unpack 100 0x0) (.cut .s 0 (unpack 100 0x043010052f3b801e010052f098001003fb078be01003fb0682f0901001d86c83e00052f3c82001765901ab901a) (unpack 100
    0x0001360001000e4c28001a4e01000e4c08001000d9988be01000d9978320000e4c383e09000010014afb8be010014afa805100133fd8be0100133fc82f00014afe8001d659420901000bddb8970001d86d8)))) (unpack 100 0x0))) (.cut .t 0 (unpack 100 0x0) (.cut .a 0 (.cut .s 0 (.cut .t 41562 (.cut .t 22373 (unpack 100 0x0) (unpack 100
    0x00001e4f010005ada80001f70100059168fa120e2700005adb8219000010006eab8be010006eaa8180000716e8000537010007765801e01000745681c000077668280950090001e01000857b8000137500081a78fe0100081a68290000857c800001000898d8be01000898c81800008de082409001f6596409)) (unpack 100 0x0)) (unpack 100
    0x0000100039498030100038998baee1b0000394a8419000d6001d659c90001e0100046288e000473b80001000497c8000c77500048588fe0100048578260000497d8320924194954090100037ee89a000057668)) (unpack 100 0x0)))))))) (.cut .t 0 (unpack 100 0x0) (.cut .s 0 (.cut .a 0 (.cut .t 1729 (.cut .s 0 (.cut .t 1596 (unpack 100 0x0) (.cut
    .s 0 (unpack 100 0x001160301000068d801e01000068b8180000068e824090200136590100006918120000069b81e0900000017701a8abee00006a580001a4e0100006a6811090100006a0837000006a980001e0100006b08e00006b380051a4e0100006be811092d097409) (unpack 100
    0x40025659000001a4e010000652811000006558219200000065982c09000296000d659c00006668400001a4e0100006788110000067b81d0922093c09))) (.cut .t 1597 (.cut .t 1485 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x20301a01e0100006108110000061281d090002f6301000061d801e01000061b8180901000061682b0000061e8370900000100006238bee00006258001f659010000620829000006288000d6219893f09) (unpack 100
    0x000001a4e7a000d65911000005d380002b70100005dd801e0100005db81c000005de828090000100005e38001a4e0100005e181b000005e48003570100005e78031a4e0100005e581f094a000005e885609020017659800005f18001160001e0100006018ea11091a093009))) (unpack 100 0x0))) (unpack 100 0x0)) (.cut .t 0 (unpack 100 0x0) (.cut .s 0 (.cut .t 0
    (unpack 100 0x0) (.cut .a 0 (.cut .s 0 (unpack 100 0x0001160001e010002c118e0002c79818092001365989000000d7500030858fe01000308481c00003103803010003209800100031868be0100031858220000320a82e090501000343c801e0100033ab8180000343d8001f0100037ee8000497500037488fe010003747829095109af0901000296e8e8000037ef8) (unpack
    100 0x00400256590001e0100023b38e00023f682191b090100021168310000247e800296000d6594001e0100029158e9110901000250982b096c0000296e8)) (unpack 100 0x0))) (.cut .t 0 (unpack 100 0x0) (.cut .a 0 (.cut .s 0 (unpack 100
    0x00200010001cea800013750001cc18fe010001cc082600001ceb83209002f6001e010001dc38e91509010001baa85a00001df080003b7010001ea980000d7010001e7a8f0001e7b8190e2c00001eaa8001f659000d621989010001e4b85309bd000021168) (.cut .t 7083 (.cut .s 0 (unpack 100 0x200176590011600657010001baa801e010001b8581c0925090100019bd8)
    (unpack 100 0x00001f70100017dc800100017c08be1c000017dd8000d6590001f0100018c2801e0100018a581b000018c3827090001e01000191e8e000193d8001f01000197c80000d75000195d8fe01000195c8290945090100017a58ad0000197d8)) (unpack 100 0x0))) (unpack 100 0x0)))))) (.cut .a 0 (.cut .t 1478 (.cut .s 0 (.cut .t 1381 (unpack 100
    0x0) (.cut .s 0 (unpack 100 0x0001e0100005968e000059880501000059f8b00005a081509002b65900001e0100005ab8e00005ad8001e0100005b18e928000005b38340900001e0100005b58e00005b68001f6591f000005bd8200256590100005bc812094109) (unpack 100
    0x042194000056e8003000d75a8e010000574815000005768210900003b7001d75ace010000576819000005788219280904000d70100005888f912000005898000013701000058e8f000058f8001d659200000059282c094e09))) (.cut .t 1382 (.cut .t 1294 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x000001d75a0001d75a8e01000053881c0000053a8000d6592f000005408030100005408b0000541815090003d70100005458f000054680501000054d8b000054e81509320900001f4e01000054f811000005508003001775a8e01000055681500000558821090011659000d6001765901000055d816096309) (unpack 100
    0x0000002b75a8eb000051080013731a0013731a8e01000051481c093500000516821900301a301a4e01000051a8140000051c80011701000051d8f9310000051e83d090001a01e0100005218110000052380001e0100005288e000052981809001765900011621980000538812095609))) (unpack 100 0x0))) (unpack 100 0x0)) (.cut .t 0 (unpack 100 0x0) (.cut .s 0
    (.cut .t 0 (unpack 100 0x0) (.cut .a 0 (.cut .s 0 (unpack 100
    0x0000001000147d8bee0001490800059701000150a801e0100014f681c0000150b82809002b659000001f400015a28ee0100015a181b000015b885010001613805100015fd8be0100015fc822094d090100014688a6000016148050100016428001a4e11000016438001f659200256598901000161383809ee0000173b8) (.cut .t 5186 (unpack 100
    0x0421900100012de801e0100012ce8180901000122282a000012df80000001f0100012ef8e00012f08180e1d0000130082190100012de8360000136684209400000437500013c08fe0100013bf81c000013d1828090001f01000141c800100014098be0100014088250000141d8001d659380901000138987309) (unpack 100 0x0))) (.cut .s 0 (.cut .t 0 (unpack 100 0x0)
    (.cut .s 0 (unpack 100 0x0000000117500280088fe01002800780010023bae8be29000280108001f6590100204968460004cd4182002565901ab901a620b) (.cut .a 0 (.cut .t 132246 (unpack 100
    0x00011701000bdd8800035701000b7748fa120e250000bdd980000d37001775ace01000f039801e01000e6088260000f03b83209002b6590001d701001750980000d75a8e01001750780010015cd98be010015cd883a0001750a80000117500204918fe010020490801e01001d72e82909730901000b17c8) (unpack 100 0x0)) (unpack 100 0x0)))) (.cut .t 0 (unpack 100 0x0)
    (.cut .s 0 (unpack 100 0x0040001e0100089688e0008cee818090501a5001f4a7e010009d1380002f7500098b38fe0100098b283200009d158001d6594509010007fd68700000a6a787c0b) (unpack 100
    0x000421900b370100067da80000d7500065f48fe0100065f382a090100054eb83c000067db80001e01f010006be380001f0100069d58ea110e2600006be482190100067db83f098b00007a2d8970b)))))) (.cut .t 0 (unpack 100 0x0) (.cut .a 0 (.cut .s 0 (.cut .t 4643 (.cut .s 0 (unpack 100
    0x000030100011328baee1100001140800010001191805100011858be0100011848220000119282e090011659010001126860000011cb8000d600176590100011ca81609) (unpack 100 0x000013701000105d800100010518be1c0000105e8000d659001e0100010998e9010001046849000010a68000001a4e700010d88001e0100011188e90100010be82b0000112683709)) (unpack
    100 0x0)) (.cut .t 4166 (.cut .s 0 (unpack 100 0x00001f010000f7e805010000f748b0000f758150e2700000f7f80000d7010000fbe80010000fb48be010000fb382600000fbf832090017659010000f6987a00000fd580011621901000100081209) (unpack 100
    0x00001f010000edf8001a4e1400000ee08000001f40000efd8ee010000efc81b00000f0682709219010000ecc85800000f1980000617010000f40803010000f368baee1f0a0010000f55801e010000f4b81809010000f2d84a00000f5685609)) (unpack 100 0x0))) (.cut .s 0 (.cut .t 0 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x00008b701019abf1801e01019a8b5801e0100beb798290019abf28019380b01a001165901901a000301000447880001170100043a88fa120e21000044798030100049cf801e0100048dd818000049d08240900116590100042de86600004de08000d60017659010004de0816098c000054ec8980b) (.cut .a 0 (unpack 100
    0x0000001a4e7000385e8000d6590010003be0801e010003b438180901000374a83e00003be18000ef7010003e7c800010003dcf8baee1f00003e7d8001e0100042188e9010003d278450993000042de8) (.cut .t 0 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x000000477500284668fe0100284658000177500243568fe0100243558370002846d80001f01007c43b801e01007c3f08001005c2798be01005c2788320007c43c83e09850b01a) (unpack 100 0x00000100130248051a4e010013022801e0100120f3828000130258000d6593b0001815280301001bcd6801e01001bcd380510019cec8be010019ceb82f0001bcd783b09860b01a))))))
    (.cut .t 0 (unpack 100 0x0) (.cut .s 0 (.cut .a 0 (unpack 100 0x0003010002f3d8001a4e1100002f3e8000100031a2801e010003138818000031a3824090017659010002e7e8560000327e80011621901000344e81209780000374b8) (.cut .t 0 (unpack 100 0x0) (.cut .s 0 (unpack 100 0x0000116219800113398120b01a) (.cut .t 0 (unpack 100 0x0)
    (.cut .a 0 (unpack 100 0x030100094e2801e010009136818000094e380001a001a4e01000af9e8051000aa828be01000aa8182b0000afa0837090017659) (unpack 100
    0x000000657500d4db28fe0100d4db180035b750086d578fe010086d56837000d4e868430b01a01a03010020e85801e010020e80801e01001e34582500020e868310b01a00000d701a01004748380001f4004746d8ee01004746c8031003ba878be01003ba868430004748584f0b01a57090017659)))))) (.cut .a 0 (unpack 100
    0x000002570100029e4800100029998be1c000029e5800000b5750002acc8fe010002acb81c00002b1b8280921901000295086100002bbe80006d7010002d128001a4e150a001f010002dc5801e010002d6b81b09010002c6584309b400002dc68) (.cut .t 1510505 (.cut .t 26247 (unpack 100 0x0) (.cut .s 0 (.cut .a 0 (unpack 100
    0x00001f01e01000814d80014b750007e898fe010007e8882c0000814e8005100084318be0100084308180954000087388) (.cut .t 78658 (unpack 100 0x0) (.cut .s 0 (.cut .a 0 (unpack 100 0x000100183e3800100183e18be0100183e080004f750016bf98fe010016bf883d000183e48) (.cut .t 224219 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x0001e010040461801e11000404758) (.cut .t 422089 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x000007f75008ef748fe01008ef7380000d7500670ca8fe2d0008efd38) (.cut .t 597999 (unpack 100 0x0) (.cut .d 0 (.cut .t 755411 (.cut .a 0 (unpack 100 0x00097750091ff08) (unpack 100
    0x0000d75a0000d75a8b01a03100b86d08bb0100b86cf8000257500b86c98fb0100b86c8801b0100b86b5801b0100b8678803100b85c38bb0100b85c2801b0100b83a180002f7500b7d458fb0100b7d44800100b6a568bb0100b6a558004bd7500b32f98fb0100b32f8803100a98cc8bb0100a98cb8)) (unpack 100 0x0)) (.cut .t 989347 (unpack 100 0x0) (.cut .a 0 (unpack
    100 0x00001e4f0100f19b380000d7500f18a48fe22000f19b48) (.cut .t 1284585 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x00001eb7501399ea8fe1200139bb58) (.cut .t 1426481 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x00175701a01015c666801e150015c6688) (.cut .t 1481012 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x0000101699358bee0169b968) (.cut .t 1500128 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0001d701016e650801e120016e6518) (.cut .t 1506609 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0301016ffa8801ee016ffa98) (.cut .t 1508782 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x000597010170827803101705af8be1c001708288)
    (.cut .t 1509509 (unpack 100 0x0) (.cut .d 0 (unpack 100 0x00259751a0259751a8b01b0101709ee801b0101709eb803101709e28bb0101709e180001f7501709c88fb0101709c7801b010170976801b6e001709f08) (unpack 100
    0x00001e4f7b01b010170c68800011750170c668fb010170c658000117000d75ac0170c5d8160b010170c5b800011750170c418fb010170c40801b010170bf0801b010170afe8)))))))))))))))))))))))) (.cut .a 0 (unpack 100 0x00031a4e0100156db800100144138be1e000156de8) (.cut .t 503925 (.cut .t 172974 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x00011701002fada801e01002fad0801e1f0002fadb8) (.cut .t 270969 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0001e010050928801e11000509468) (.cut .t 334054 (unpack 100 0x0) (.cut .d 0 (unpack 100
    0x00049701005c4cd80001f4a7b01005c4cb801b01005c4c680001775005c4b88fb01005c4b7801b01005c48980001175005c4018fb01005c400801b01005c26880000d75005bda28fb01005bda1801b01005af80801b0100586ae801bb70005c4ce8) (.cut .t 428602 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x000310068a3b8bee0068a6e8) (.cut .t 475996 (unpack
    100 0x0) (.cut .a 0 (unpack 100 0x00001007435d8bee007439b8) (.cut .t 494213 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0001e40078ac88) (.cut .t 500598 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0002b701007a3bc801e120007a3bd8) (.cut .t 502764 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x0501007ac3180003575007abed8fe1c0007ac328) (.cut .t 503489 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x000002975007aec28fe120007af088) (.cut .t 503733 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0001d701007affa801e120007affb8) (unpack 100
    0x000d701a000d701a8b01007b07380301007b0728b007b0738150b01b01007b07080001175007b0678fb01007b06680001175007b04c8fb01007b04b80001007b02d8002e7701007b02c8f007b02d8190b01b01007b029801b01007b02080000d75007b0068fb530007b02e85f0e01007b0058))))))))))))))))))))) (unpack 100 0x0)))))) (.cut .a 0 (unpack 100
    0x0000d7010006a2d80001f0100068518ea110e2400006a2e800001000702e8be01000702d8180000725682409219) (.cut .s 0 (unpack 100 0x2) (.cut .s 0 (.cut .t 168398 (.cut .t 62483 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0031a01e01000fe86801e140000fe888) (.cut .t 102755 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x0004f701001ae76801e01001ae73801e1f0001ae778) (.cut .t 130872 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0001e010022f50801e1100022f568) (.cut .t 144006 (unpack 100 0x0) (.cut .d 0 (unpack 100
    0x001fd701002503d8000c775002503b8fb01002503a8000617500250348fb0100250338001002501e8bb01002501d80001f40024fdc8eb010024fdb801b010024f16801b010024cc9801b0100245fe801ba00002503e8) (.cut .t 159056 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x03010026d57801ee0026d588) (.cut .t 165158 (unpack 100 0x0) (.cut .a 0
    (unpack 100 0x000001f7500285278fe120002852e8) (.cut .t 167298 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x002d77010028d89800067750028d838fe2000028d8a8) (unpack 100
    0x006770100291cd80001f4a7b01a01b0100291c88030100291c58001a4b01a0004f7500291c18fb25000291c68310e0100291c080002970100291bf801e12000291c081e0b0100291b88000100291a4801ee00291a58180b01002919d80001e400291538eb01002914b80001e400290608eb0100290588))))))))))))))) (unpack 100 0x0)) (.cut .t 116777 (.cut .t 53685
    (unpack 100 0x0) (.cut .a 0 (unpack 100 0x03001f75a01e01000d95980006d75000d1b68fe260000d95b8) (.cut .t 80941 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x00025700fb75a01e010014de08001b1750013c2e8fe2a00014de28) (.cut .t 97429 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0001e010019686800115750017c968fe1f000196888)
    (.cut .t 104526 (unpack 100 0x0) (.cut .d 0 (unpack 100 0x000011701a8b01001a7bc801b01001a7b880001375001a7ae8fb01001a7ad80011975001a78c8fb01001a78b80010f75001a7278fb01001a726801b01001a5f8801b01001a2788031001984f8bb9a0001a7be8) (.cut .t 112208 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0001e4001b6538) (.cut .t
    115211 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0001f01001c20e801e110001c20f8) (.cut .t 116248 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0001001c61b801ee001c61c8) (unpack 100
    0x00c17009575a00c17009575acb01001c827800011701001c82580001775a8b190a1e0e01001c8238000001f4001c8208ee110001c82381d0b01001c81f8000016f75001c8128fe120001c81681e0b01001c811800011701001c7ee801e120001c7ef81e0b01001c7eb80001e4001c7798eb01001c7768))))))))))))))) (unpack 100 0x0))))))) (unpack 100
    0x0)))))))))))))))), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_2 : Covered 5 13 ⟨⟨7,0⟩,⟨3,3⟩,⟨2,2⟩,⟨2,0⟩,⟨2,0⟩,⟨426,638⟩,⟨191,0⟩⟩ :=
  bisect .s 510 node_13_0 node_13_1

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_3 : Covered 5 13 ⟨⟨7,0⟩,⟨3,3⟩,⟨2,2⟩,⟨2,0⟩,⟨2,0⟩,⟨426,638⟩,⟨95,190⟩⟩ := by
  refine ⟨(unpack 100 0x1), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_4 : Covered 5 13 ⟨⟨7,0⟩,⟨3,3⟩,⟨2,2⟩,⟨2,0⟩,⟨2,0⟩,⟨426,638⟩,⟨95,0⟩⟩ :=
  bisect .t 190 node_13_3 branch_13_2

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_5 : Covered 5 13 ⟨⟨7,0⟩,⟨3,3⟩,⟨2,2⟩,⟨2,0⟩,⟨2,0⟩,⟨319,425⟩,⟨95,0⟩⟩ := by
  refine ⟨(.cut .t 0 (unpack 100 0x1) (.cut .s 0 (.cut .a 0 (.cut .t 1363 (.cut .t 890 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (.cut .s 0 (unpack 100 0x0000002b701000050e8f000050f8190e1e000005138219001165901000050a83e0000052e80000100005458beea41901000054081e09) (.cut .s 0 (unpack 100
    0x00001f0100004e9800100004e68be1b000004ea8001765900117010000501801e0100004fe81c090100004e1858000005028) (unpack 100 0x00001f0100004b5800100004b18be1b000004b68000001f400004c88ee0100004c781b000004cb82709002970100004d280001f7500004cf8fe0100004ce82a090100004ae88a000004d38))) (unpack 100
    0x0000100004388001a4e110000043980013659001f65901000043383500000449802000d659001e0100004698e901000044f8220000046d82e0900200011701000048c80001f400004898ee0100004888290000048d83509001d65901000047884b00000493840011659010000499812096d000004a787909)) (.cut .s 0 (.cut .s 0 (.cut .s 0 (unpack 100
    0x00030100004198000100004178b00004188150e240000041a8301000042880001f4a7e01000042681e0901000041585c0000042985010000433800100004318be010000430822098e000004348) (unpack 100
    0x000001f0100003fd8000100003fa8baee1e000003fe800001175a8e010000404815090100003f884d000004068001f010000415803100004138be0100004128250982000004168)) (unpack 100
    0x00000013730100003cf8b00003d08190e1e0a00001f4a7e0100003d3814090100003cd845000003d68000d65958000003e28002001370100003ef8031a4e0100003ed81f090100003e682e000003f08001e0100003f68e94a000003f885609)) (unpack 100
    0x00030011701000037c8f000037d8190e1e0000037e8001d659001a01e01000038681109460000038880001762190013659f000039d81909000116000d6592190001f6419800003be800100003c5801e0100003c3818092e0941000003c684d09)))) (unpack 100 0x0)) (unpack 100 0x0)) (.cut .a 0 (.cut .t 891 (.cut .t 658 (unpack 100 0x0) (.cut .s 0 (.cut .s
    0 (unpack 100 0x02000d65900116001000033f8b9120901000032e82800000340800017600013701000034d8f000034e8190941901000034682f0000035183b0902000d65900136001e0100003668e9150901000035382b0000036882000100003748001a4e01000037281b0000037582709002565901000036883d097809) (.cut .s 0 (.cut .s 0 (unpack 100
    0x0030100003278001a4e110000032880001f01a0001f4a7e01000032881a0a1f09301000032e8b90100003258570000032f8) (unpack 100 0x00000100003128031a4e1100000313841901000031082a0000031980001d701000031b8001d70013751a8000031b8160e290000031c80017701a01e010000321815090100003198580992000003238)) (unpack 100
    0x0000001a4e7a000d6590100002f781b000002fb802001e0100003058e90100002ff81b0000030682709001f63001d701a01e01000030b8150000030d82109301000030d8b901000030684109970000030e8))) (.cut .s 0 (.cut .s 0 (unpack 100
    0x0000136001f70100002de8f90100002db820000002df80301a01e01aa00002e580001a4e0100002e6811090100002e18330963000002e880000001f4e700002e98001d70100002ed8f90100002e882c000002ee80301a01e7a2190100002ee8170953000002f385f09) (unpack 100
    0x0000351a4e7a4190100002c1817000002c580301a301a4ea00002ca82190100002c88210948000002ce8000025600116590100002cd816000002d280001f51a01e01ad00002d584190100002d1824094a000002d885609)) (.cut .s 0 (unpack 100
    0x002001f70100002ad8f912000002ae80001f01a01e0100002b1814000002b38001370100002b58f9310953000002b68002001f01a001a4e0100002b8817091c000002ba800176001d6590100002b98160942000002bf84e09) (unpack 100
    0x000025701a01e01ae0000295800256592190301000029d8b000029e80001f4e01000029f811092a0950000002a080001364190001e0100002a58e00002a6800100002a78b9250931000002a883d09))))) (unpack 100 0x0)) (unpack 100 0x0)))), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_6 : Covered 5 13 ⟨⟨7,0⟩,⟨3,3⟩,⟨2,2⟩,⟨2,0⟩,⟨2,0⟩,⟨319,638⟩,⟨95,0⟩⟩ :=
  bisect .s 425 node_13_5 branch_13_4

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_7 : Covered 5 13 ⟨⟨6,6⟩,⟨3,3⟩,⟨2,2⟩,⟨2,0⟩,⟨2,0⟩,⟨319,638⟩,⟨95,0⟩⟩ := by
  refine ⟨(unpack 100 0x01100000a3801100000bc8b9), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_8 : Covered 5 13 ⟨⟨6,0⟩,⟨3,3⟩,⟨2,2⟩,⟨2,0⟩,⟨2,0⟩,⟨319,638⟩,⟨95,0⟩⟩ :=
  bisect .a 6 node_13_7 branch_13_6

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_9 : Covered 5 13 ⟨⟨6,0⟩,⟨3,3⟩,⟨2,2⟩,⟨2,0⟩,⟨2,0⟩,⟨319,638⟩,⟨47,94⟩⟩ := by
  refine ⟨(unpack 100 0x1), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_10 : Covered 5 13 ⟨⟨6,0⟩,⟨3,3⟩,⟨2,2⟩,⟨2,0⟩,⟨2,0⟩,⟨319,638⟩,⟨47,0⟩⟩ :=
  bisect .t 94 node_13_9 branch_13_8

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_11 : Covered 5 13 ⟨⟨9,0⟩,⟨3,3⟩,⟨2,2⟩,⟨2,0⟩,⟨2,0⟩,⟨639,659⟩,⟨1030,80101⟩⟩ := by
  refine ⟨(.cut .t 3178 (unpack 100 0x0) (.cut .a 0 (.cut .s 0 (.cut .t 3752 (.cut .s 0 (unpack 100 0x000136000017750000e358fe010000e3481c09010000e1a82f00000e3d8001d6592001f010000ea7801e010000e9e81b09010000e8382a09) (unpack 100
    0x04219010000d8b8e0000da9800010000dd880010000dd18be010000dd082200000dd982e09000296000d7010000e0980001f40000e028ee010000e0182909010000de983c00000e0a84809)) (unpack 100 0x0)) (.cut .t 3437 (.cut .s 0 (unpack 100
    0x001f60001f010000d24801e010000d1d81b00000d25827092190001f010000d4f801e010000d4881b00000d508000013750000d668fe010000d6581c094709) (unpack 100 0x0001f010000c768001a4e1400000c7782190001e010000c968e0000c9d81809001760000047750000ccb8fe010000cca81c00000cd1828094193409)) (unpack 100 0x0))) (.cut .s 0 (.cut .t
    8401 (unpack 100 0x0) (.cut .s 0 (.cut .a 0 (unpack 100 0x0001360001e0100024fe8e000253881809001d6592003100027ef8be0100027ee818091d0949000028338) (.cut .t 19580 (unpack 100 0x0) (.cut .s 0 (.cut .a 0 (unpack 100 0x0200fb7010005ff3801e010005e7081c092100005ff48) (.cut .t 40822 (unpack 100 0x0) (.cut .s 0 (.cut
    .a 0 (unpack 100 0x00067701000b26c80002975000ad448fe01000ad4382a0000b26d8) (.cut .t 61454 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0000d701af75a000d701af75ace01000fa10801e270000fa128) (.cut .t 70513 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0001f701a01e0100120b68000177500113728fe26000120b88) (.cut .t 74158
    (unpack 100 0x0) (.cut .d 0 (unpack 100 0x00001f4b01b01001295d8001001295b8bb01001295a80018d7500129568fb010012955801b0100129458000357500129138fb010012912801b01001287e80000d7500126c28fb0100126c1801b990001295e8) (.cut .t 77923 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0001001306580006b75a8e15000130668) (.cut
    .t 79360 (unpack 100 0x0) (unpack 100 0x008b731a008b731a8b0100138e380001170100138e28001a4b15000138e38210e00100138e1801eeb0100138e080001e400138db8eb0100138d980001f001175a0001175a8e15000138c98210b0100138c78000117500138918fb01001389080001e400137ed8eb0100137eb800167701a01eb00136028150b))))))))))) (unpack 100
    0x2)))) (.cut .a 0 (unpack 100 0x000136001e010004f7e8e9150000508d8001d659) (.cut .s 0 (unpack 100 0x001d6) (.cut .t 49339 (.cut .t 31003 (unpack 100 0x0) (.cut .s 0 (.cut .a 0 (unpack 100 0x0001e0100080d38e00083a08) (.cut .t 41581 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x0000a375a000a375a8e01000a6e6801e1f0000a6e88) (.cut .t 45540 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0001e01000b7468031000b1e58be1b0000b7478) (.cut .t 47032 (unpack 100 0x0) (.cut .d 0 (unpack 100 0x00501000bac78bb0001375a8b01000bac5801b01000babe801b01000baab801b01000ba70801b01000b9c0801b590000bac88)
    (unpack 100 0x0035701a003570001f4b7aee31a00357001f31a031a4ed000c0ba81b0b01a00011751a0011751a8e120a170b01000c0b6801b01000c0b08000b375000c09c8fb01000c09b800097701a0097701a8e120000c05e81e0b01000c05c80001f01e7000bfa28110b01000bfa180003b75000bd798fb01000bd788)))))))) (unpack 100 0x00136))) (unpack 100 0x0)))))))
    (.cut .a 0 (unpack 100 0x042190001f0100022ac80004f75000227a8fe010002279829000022ad8350900296001e0100023b08e9150956000023e68) (.cut .t 41441 (.cut .s 0 (.cut .t 18207 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0002960000ad7500049b48fe0100049b381c092500004a9b8) (.cut .t 27697 (unpack 100 0x0) (.cut .s 0 (.cut
    .a 0 (unpack 100 0x03010007477803100072488be010007247822000074788) (.cut .t 35830 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x000537010008f41801e1200008f428) (.cut .t 38732 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x05010009b2780000d75000974d8fe1c00009b288) (.cut .t 39806 (unpack 100 0x0) (.cut .d 0 (unpack
    100 0x000013700e575acb010009dac800011750009da88fb010009da7801b010009d9980010009d708bb010009d6f800011750009cf28fb010009cf180000d750009b7f8fb8400009dae8) (unpack 100
    0x3001375a01a01b01000a1de8001000a1d98bb01000a1d8803007f75a3007f75a8e120000a1cb81e0b01000a1c9801b01000a19e8000d37000d75a00d37000d75ace1a0000a11b8260b01000a119800133750009f938fb010009f928)))))))) (unpack 100 0x00296))))) (.cut .t 35747 (.cut .t 15982 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x042194000411380003570100045808000117500044b98fe0100044b882a0000458183609) (.cut .s 0 (.cut .t 26300 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x00000137500066bd8fe120000687e8) (.cut .t 31496 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x00095701a010007d8e801e1500007d908) (.cut .t 33717 (unpack 100 0x0) (.cut .a
    0 (unpack 100 0x0001000869a801ee000869b8) (.cut .t 34528 (unpack 100 0x0) (.cut .d 0 (unpack 100 0x00005375a0005375a8b000d75a0000d75a8b01a0001f400088808eb01000887f801b0100088758000117500088568fb01000885580001f400087f88eb0100087f7801b85000088858) (unpack 100
    0x0001b01f7e002575a0002575a8b01a0001e4a7b01a00001f4e70008b9e8110b010008b9d80001f01e51aa0008b938140b010008b91800107750008b718fb010008b70800001f4e70008b0f8110b010008b0e800100089eb8bb0100089ea8))))))))) (unpack 100 0x042190100059498e0007ad88)))) (unpack 100 0x0))) (unpack 100 0x0))))) (.cut .t 27123 (.cut .t
    6886 (unpack 100 0x0) (.cut .s 0 (.cut .a 0 (unpack 100 0x0001f6000010001e688be010001e6781800001e8e824092190000011750001f538fe010001f5281c00001f7b8001f010002022801e010001ff881b0947097b000020238) (.cut .t 13533 (unpack 100 0x0) (.cut .s 0 (.cut .a 0 (unpack 100
    0x0001f70100039c480001f4000393d8ee01000393c829000039c580001e010003b6e8e0003c0181809) (.cut .s 0 (.cut .t 21317 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x000001f400053468ee11000054688) (.cut .t 24607 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0001f0100061a4803100060208be1b000061a58) (.cut .t 25942 (unpack 100
    0x0) (.cut .a 0 (unpack 100 0x0001e01f010006706801e14000067078) (.cut .t 26420 (unpack 100 0x0) (.cut .d 0 (unpack 100 0x000137010006828801b010006826801b010006820801b01000680e8000837500067d88fb0100067d780001f400067358eb61000068298) (unpack 100
    0x00257001175a01b01a0001f400069f08eb0100069ef8000117500069e98fb0100069e8801b0100069d680002975000699e8fb01000699d8000117500068f58fb0100068f48))))))))) (.cut .t 25385 (.cut .t 20230 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0001e4000500b8) (.cut .t 23170 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x000001f750005a838fe1200005bd98) (.cut .t 24350 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x00010006098801ee00060998) (.cut .t 24770 (unpack 100 0x0) (.cut .d 0 (unpack 100
    0x00001b4f001f4b002b75a0002b75a8b000d75a0000d75a8b01000619780002f7500061928fb010006191803100061828bb01000618180000d7500061528fb01000615180001f400060c38eb960000619a8) (unpack 100
    0x0017701000632880001e01f7aab01000632680003b7500063218fb010006320801b010006310805100062df8bb0100062de8000c575000624b8fb01000624a8))))))))) (unpack 100 0x0)))) (.cut .a 0 (unpack 100 0x0001f6008370100036b7801e01000363e81c0925000036b88219) (.cut .s 0 (unpack 100 0x2) (.cut .t 23169 (.cut .t 18158 (unpack 100
    0x0) (.cut .s 0 (.cut .a 0 (unpack 100 0x0001e01000496e8e0004a4e8) (.cut .t 21310 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0001f01000545f8031000533f8be1b000054608) (.cut .t 22304 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0301000585d8000e97500057218fe1c0000585e8) (.cut .t 22656 (unpack 100 0x0) (.cut .d 0
    (unpack 100 0x00001b4f01b010005935801b01000593380001f4000592f8eb01000592e8000297500059218fb0100059208000e57500058f98fb0100058f8800100058818bb7e000059368) (unpack 100
    0x00117010005a8080000d75a8b010005a7e80001f40005a7a8eb010005a7980002f750005a6d8fb010005a6c80310005a438bb010005a42803100059c88bb0100059c78)))))))) (unpack 100 0x001f6))) (unpack 100 0x0))))))) (.cut .a 0 (unpack 100
    0x00000010001b048b0001b058150e1a00001b21821900002b750001bb98fe010001bb881c094900001bd8800017603010001cdd801e010001cbb81800001cde824094193000001daf83c09) (.cut .s 0 (.cut .t 21317 (.cut .t 12293 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0001760011701000318680000d7500031248fe01000312382a0933000031878419)
    (.cut .s 0 (unpack 100 0x4) (.cut .t 19746 (.cut .t 15992 (unpack 100 0x0) (.cut .s 0 (.cut .a 0 (unpack 100 0x000c5731a01000410b801e01000406181f0000410d8) (.cut .t 18382 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0006770100048a1801e12000048a28) (.cut .t 19117 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x0000d7010004b92801e1200004b938) (.cut .t 19374 (unpack 100 0x0) (.cut .d 0 (unpack 100 0x000bf7000d75a00bf7000d75acb00c175a000c175a8b01a01b010004c2e80000d750004c258fb010004c2480310004c078bb010004c06800071750004baf8fb7e00004c338) (unpack 100
    0x001b01e01b01f01b01a01b010004d20801b010004d1d80003d750004d138fb010004d12801b010004cf58000fb750004c9b8fb010004c9a8)))))))) (unpack 100 0x00176))) (unpack 100 0x0))))) (unpack 100 0x0)) (.cut .t 17989 (.cut .t 11269 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x0000001f010002c538e0002c548180e1d0a2192500002d46800010002e99801e010002e4381800002e9a82409) (.cut .s 0 (.cut .t 15240 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0001e40003c188) (.cut .t 16850 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x00001e4f01000428380000d7500041d38fe22000042848) (.cut .t 17465 (unpack 100
    0x0) (.cut .a 0 (unpack 100 0x000001175000443a8fe12000044f88) (unpack 100 0x3000d75a3000d75a8b01b010004643801b010004640801b0100046388031000461f8bb01000461e803100045d58bb0100045d4800089701000457e801b01000457b80003d7500045738fb0100045728051000455b8bb01000455a801b510000457f85d0e0100045118))))))) (.cut .t 17225
    (.cut .t 14302 (unpack 100 0x0) (.cut .s 0 (unpack 100 0x2) (.cut .a 0 (unpack 100 0x0000035701000385d8f000385e8190e1e000038de8) (.cut .t 16869 (.cut .t 15864 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0001e01f010003e9580010003df98be1e00003e968) (.cut .t 16409 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x0001e400040c08) (.cut .t 16599 (unpack 100 0x0) (.cut .d 0 (unpack 100 0x000117008975a00117008975acb01a0003b7500041358fb0100041348031000412e8bb01000412d805100041188bb010004117803100040d88bb73000041388) (unpack 100
    0x3001175a3001175a8b0100041e3800001e4f700041e18110b0100041e0801b0100041d98000137500041c48fb0100041c380003d7500041828fb0100041818))))))) (unpack 100 0x0))))) (unpack 100 0x0))))) (unpack 100 0x0)))))) (unpack 100 0x0))))), ?_⟩
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_12 : Covered 5 13 ⟨⟨9,0⟩,⟨3,3⟩,⟨2,2⟩,⟨2,0⟩,⟨2,0⟩,⟨660,681⟩,⟨1030,80101⟩⟩ := by
  refine ⟨(.cut .t 16200 (.cut .t 2744 (unpack 100 0x0) (.cut .a 0 (.cut .s 0 (unpack 100 0x002000d6590017659f0000bb28000003010000bc18baee110a0029659010000bbd82700000bd384193600000be9842090002f60013659010000bff81600000c168000d65900256001e010000c588e9010000c4681f094c09af00000c5e8) (.cut .t 2932 (.cut .s 0 (unpack 100
    0x001160001e010000b338e0000b3881809219000010000b658be010000b6481800000b6984192709) (.cut .s 0 (unpack 100 0x0003b7010000aff80000d750000afb8fe010000afa82a00000b0080001f010000b1180010000b0e8be010000b0d82500000b1283109002b659) (unpack 100
    0x000177010000ac080000d7010000abc8f0000abd8190e2c00000ac18000310000ad78be010000ad681800000adb824090001f010000ae4801e010000ae081b00000ae582709))) (unpack 100 0x0))) (.cut .s 0 (.cut .t 5905 (unpack 100 0x0) (.cut .s 0 (.cut .a 0 (unpack 100
    0x0002f60013659000d659002563010001aad800017750001a918fe010001a90826092f094600001aae8) (.cut .t 10032 (unpack 100 0x0) (.cut .s 0 (.cut .a 0 (unpack 100 0x000256002f701a010002b6b80002f750002b218fe010002b2082d093600002b6d8) (.cut .t 13590 (unpack 100 0x0) (.cut .s 0 (.cut .a 0 (unpack 100
    0x000001f400036718ee01000367081b000036e88) (.cut .t 15272 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0001e40003c388) (.cut .t 15776 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0001e40003e398) (.cut .t 15951 (unpack 100 0x0) (unpack 100
    0x004f7000d75a01b010003f4680010003f448bb010003f4380006d750003f3e8fb010003f3d80001e01f70003f298110b010003f288000c1750003eed8fb010003eec8003010003ea78bb0008975a8b010003ea5801b010003e9e800061750003e8b8fb010003e8a8000a3750003e508fb5b00003ea88670e))))))) (unpack 100 0x00256)))) (unpack 100
    0x0002f6001365901000304e816000038968000d6590002f60013659c00028298000d6591d0b)))) (.cut .a 0 (unpack 100 0x02000d6590017659000657010001816801e01000180081c0000181780029659419320945000018a38) (.cut .t 13539 (.cut .s 0 (.cut .t 9355 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x0030100024f58001a4e11000024f68002965924000025618419) (.cut .s 0 (unpack 100 0x4) (.cut .t 13112 (.cut .t 11353 (unpack 100 0x0) (.cut .s 0 (unpack 100 0x00296) (.cut .a 0 (unpack 100 0x03010002cf680010002ca88be1800002cf78) (.cut .t 12909 (.cut .t 12315 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x0001e400030768) (unpack 100 0x0001f4b01000326c80006175a8b01000326a801b010003266801b010003259801b01000323380351a351a4b01b01000320880001f400032048eb01000320380001f400031f78eb0100031f680000d7500031d18fb5c0000320a8680e0100031d080002570100031c0801e12000031c181e0b0100031608))) (unpack 100 0x0))))) (unpack 100
    0x0))))) (unpack 100 0x02000d65900176592000d6590017659fb01000229d82a000030ea8)) (unpack 100 0x0))))) (.cut .t 11496 (.cut .t 5128 (unpack 100 0x0) (.cut .s 0 (.cut .a 0 (unpack 100 0x0001160001f0100015da801e0100015c881b000015db827092190000d7010001698803100016868be01000168582600001699841935096c000016c08)
    (.cut .t 8024 (unpack 100 0x0) (.cut .s 0 (.cut .a 0 (unpack 100 0x00501000218e800100021648be0100021638220000218f841931000021e88) (.cut .t 10126 (unpack 100 0x0) (.cut .s 0 (unpack 100 0x4) (.cut .a 0 (unpack 100 0x00050100027ca8baee11000028088) (.cut .t 11342 (.cut .t 10881 (unpack 100 0x0) (.cut .a 0
    (unpack 100 0x0000025750002a828fe1200002ac88) (.cut .t 11135 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0007f7010002bc880001f40002b808ee1f00002bc98) (unpack 100
    0x00001e4f7b004775a0004775a8b010002c4c800011750002c498fb010002c4880006b750002c3f8fb010002c3e80000d750002c218fb010002c2080001d751a001d751a8b005375a0005375a8b01a0009d750002bfe8fb010002bfd80010002bf48bb010002bf3801b5b00002c038670e010002bd68))))) (unpack 100 0x0)))))) (.cut .a 0 (unpack 100
    0x000116001f010001ff1801e010001fcb81b092400001ff28219) (.cut .s 0 (unpack 100 0x2) (.cut .t 10632 (.cut .t 9451 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x001160001e01000258b8e00025c181809) (.cut .s 0 (.cut .t 10227 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0005100027f48bee00028318) (unpack 100
    0x000d70100029878000177500029858fb01000298480001f4000297c8eb01000297b801b010002961800017701a0017701a8b010002945803100029438bb01000294280001f4000293a8eb010002939801b500000294785c0e01000292080007170100029138000137500028d48fe200000291482c0b0100028d38))) (unpack 100 0x00116)))) (unpack 100 0x0))))))) (.cut .a 0
    (unpack 100 0x00002570100014278001a4e150000142880001e0100014758e000148581809001e0100014958e94d000014a5800000100014f78be0100014f68180000150880501000154c8051000153b8be01000153a8220000154d82e09002b6595d0000156f86909) (.cut .s 0 (.cut .t 10251 (.cut .t 7666 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x000437010001e378001a4e1500001e388000310001ea18be010001ea081800001ec582409002b659) (.cut .s 0 (unpack 100 0x002b6) (.cut .s 0 (.cut .t 10129 (.cut .t 9198 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0001e400024208) (.cut .t 9761 (unpack 100 0x0) (unpack 100
    0x0010002790800100027908bb01b01000278e801b010002786801b01000276e805010002755803100027528bb0100027518031000274b8bb01000274a801b3c000027568480e010002733800001e4f010002727803100026ee8be1e0000272882a0b0100026ed8000001f7500026228fe120000265981e0b)))) (unpack 100 0x0)) (.cut .t 9896 (.cut .t 9006 (unpack 100 0x0)
    (.cut .a 0 (unpack 100 0x00013701000235d801e120000235e8) (unpack 100 0x0001170100026a78fb01b0100026a580008375000269e8fb01000269d801b01000268680001a0001f4a7b01a0002575000266d8fb01000266c801b010002665801b3b000026708470e01000264e800001000260c8bee00026438180b01000260b80001e4000257e8eb0100025498))) (unpack 100
    0x0)))))) (unpack 100 0x0)) (.cut .t 9568 (.cut .t 7220 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x000001f010001c518ea110e1600001c708000257010001d2c8000a7750001d0d8fe010001d0c82a00001d2d836090000017750001d4d8fe010001d4c81c00001d6d82809) (.cut .s 0 (.cut .t 8733 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x00031000221e8bee00022498) (.cut .t 9239 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0501000244880001f400024188ee1b000024498) (unpack 100
    0x0035701a01b01a0001f4000255d8eb01000255c8000497500025568fb010002555801b0100025408000117001f75a00117001f75acb01a00100025288bb010002527801b0100025208031000250c8bb4e0000252b85a0e01000250b80001f0100025008000597500024ce8fe1f0000250182b0b0100024cd8))))) (.cut .s 0 (.cut .t 9464 (.cut .t 8646 (unpack 100 0x0)
    (.cut .a 0 (unpack 100 0x0001e400021f18) (.cut .t 9142 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0001e400023e68) (unpack 100
    0x0001e4b01b01f01b001775a01b0100024f680000d7500024f48fb0100024f3801b0100024ed801b0100024d880002f7001d75a002f7001d75acb01a01b0100024c0801b0100024b98000977500024a68fb48000024c48540e0100024a5800071701000249a801e120000249b81e0b0100024688))))) (unpack 100 0x0)) (.cut .t 9164 (.cut .t 8395 (unpack 100 0x0) (.cut
    .a 0 (unpack 100 0x0001d70100020f48000177500020cc8fe20000020f58) (.cut .t 8862 (unpack 100 0x0) (unpack 100
    0x0001f4b31a031a4b01a01b0100023c8805100023c28bb0100023c180001f400023af8eb0100023ae8000b37001175a01b01000239b801b01000239880000d7500023928fb01000239180003575000237f8fb520000239d85e0e01000237e80001e400023758eb0100023468050100022cb801ee00022cc8180b)))) (unpack 100 0x0)))))) (unpack 100 0x0)))))) (unpack 100
    0x0))))) (unpack 100 0x0)), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_13 : Covered 5 13 ⟨⟨9,0⟩,⟨3,3⟩,⟨2,2⟩,⟨2,0⟩,⟨2,0⟩,⟨639,681⟩,⟨1030,80101⟩⟩ :=
  bisect .s 659 node_13_11 node_13_12

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_14 : Covered 5 13 ⟨⟨8,8⟩,⟨3,3⟩,⟨2,2⟩,⟨2,0⟩,⟨2,0⟩,⟨639,681⟩,⟨1030,80101⟩⟩ := by
  refine ⟨(.cut .s 0 (.cut .t 1290 (.cut .s 0 (unpack 100 0x042190002f70100004f08f00004f18190900296001370100004f68f916090100004e6845000004f78001360001a001a4e0100004fc814000004fe82009001d6592002f731a002f731a8e01000050881c0921090100004f885f09) (unpack 100
    0x0000002f75a8eb00004c0821900001f4e0100004c5811000004c681d0900176030100004cd8b00004ce8150941921090100004be868000004d380001f60001f01e0100004d8811000004d981d092190001f01e0100004de811000004df8000d701a01e0100004e18150936090100004d586d000004e387909)) (unpack 100 0x0)) (.cut .t 1213 (.cut .s 0 (unpack 100
    0x02000d6590017659000100004a58b00004a6800296594191f0901000049c83c000004ab8002f60013659000d659002560001f4e0100004bc811091a090100004ae83b09) (.cut .s 0 (unpack 100 0x0001160001d701000048e8f000048f819092193501a01e010000496811000004988419200901000048b853000004998) (unpack 100
    0x0000000d751a8eb000047b80001d731a001d731a8e01000047e81c0000048082809001e0100004808e901000047985b00000481800002b701a8eb000048680001f01e0100004888110000048981d09002b65901000048484709b20000048b8))) (unpack 100 0x0))), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_15 : Covered 5 13 ⟨⟨8,0⟩,⟨3,3⟩,⟨2,2⟩,⟨2,0⟩,⟨2,0⟩,⟨639,681⟩,⟨1030,80101⟩⟩ :=
  bisect .a 8 node_13_14 branch_13_13

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_16 : Covered 5 13 ⟨⟨8,8⟩,⟨3,3⟩,⟨2,2⟩,⟨2,0⟩,⟨2,0⟩,⟨682,730⟩,⟨1030,80101⟩⟩ := by
  refine ⟨(.cut .s 0 (.cut .t 1144 (.cut .s 0 (unpack 100 0x00017621901901000045b81500000460800031a031a4ea00004628000d659001d65901000046082c000004698380900001a0001f4a7e001375a140000046b8001f65921901000046883400000472800116419000d659010000471819095d09) (unpack 100
    0x000000d731a8eb000043d8001365921901000043b829000004428000501a4e7a419002565901000044481e0000044982a090002b60001e01000044d8e000044e818090029701000044f8f901000044b83c000004508020001770100004558fa1209001365901000045382800000459834098009)) (unpack 100 0x0)) (.cut .t 1082 (.cut .s 0 (.cut .s 0 (unpack 100
    0x00011600257001d75a00257001d75ace010000431824092d0000043380000d70100004358f0000436819090000d750000436821941901000043581f09) (unpack 100
    0x0000001d751a8eba00177002975a00177002975ace01a1d09010000421839000004258001f01e010000426811095a00000427802001e0100004298e901000042681b0000042a80001000042d8b000042e815094009)) (.cut .s 0 (unpack 100
    0x000001f4e0100004158110000041680001f01e0100004168110000041781d09001f70100004188f94f000004198000256003b701000041d8f901000041b8200000041e80001f01e0100004208110000042181d094d09) (unpack 100
    0x0001a21970000408800000d701000040b8f000040c8001000040c8b9260000040d83209023001e0100004118e000041281809419200000041382c09))) (unpack 100 0x0))), ?_⟩
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_17 : Covered 5 13 ⟨⟨9,0⟩,⟨3,3⟩,⟨2,2⟩,⟨2,0⟩,⟨2,0⟩,⟨682,730⟩,⟨1030,80101⟩⟩ := by
  refine ⟨(.cut .s 0 (.cut .t 8976 (.cut .t 2414 (unpack 100 0x0) (.cut .a 0 (.cut .s 0 (.cut .t 2736 (.cut .s 0 (unpack 100 0x0000437010000a6580010000a618be010000a6082600000a668001f6593900000a7e821900116419000d659010000a8e81909) (unpack 100
    0x0000176219010000a1081200000a20800000d750000a2b8fe010000a2a81c093e00000a2e800003010000a328b0000a338150e1a00000a368000d659010000a2e83700000a468001d6594a09)) (unpack 100 0x0)) (.cut .t 2569 (.cut .s 0 (unpack 100
    0x0002b6001e0100009c68e915000009c980000d70100009d7800100009d48be0100009d3826000009d88320902001370100009f3801e0100009f081c0921000009f4800136593409) (unpack 100 0x030100009748000100009708baee1b0000097580013659219030100009a0801e01000099e818000009a1841900256592e09)) (unpack 100 0x0))) (.cut .s 0 (.cut .t 4573
    (unpack 100 0x0) (.cut .s 0 (.cut .a 0 (unpack 100 0x00000100012e18be0100012e0818000012ee8001f6592192e000013778000116419000d659f00013eb81909) (.cut .s 0 (unpack 100 0x00116419000d65900116419000d659fb010001b168) (.cut .t 8622 (.cut .t 6622 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x000006b70100019f78f00019f88190e1e00001a108001f659219) (.cut .s 0 (unpack 100 0x2) (.cut .s 0 (unpack 100 0x001f6) (.cut .t 8221 (.cut .t 7598 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0001e40001dce8) (.cut .t 7977 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x000010001f2a8bee0001f4e8) (unpack 100
    0x0001f4b01000201c8031000201a8bb01a01b0100020158000477500020068fb010002005800001b01b7f01b01b010001ff68051a4b010001ff4800017750001fef8fb010001fee800047750001fe08fb5600001ff78620e010001fdf803010001fd6801ee0001fd78180b010001fb18))))) (unpack 100 0x0)))))) (unpack 100 0x0)))) (.cut .a 0 (unpack 100
    0x000176219001e0100012308e9180000123d800001e0100012488ea000d659001d6591f000012d482b09) (.cut .s 0 (.cut .t 8145 (.cut .t 6339 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0030100018f08030100018da8b00018db8150e24000018f18000d659370000194e8001d659) (.cut .s 0 (unpack 100 0x001d6) (.cut .t 7928 (.cut .s 0 (unpack
    100 0x000d6) (.cut .t 7790 (.cut .t 7228 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x000001f40001c3d8ee1100001c598) (unpack 100
    0x00837010001e6d801b010001e6b801b010001e66801b010001e588000117007f75a00117007f75acb01a0010001e498bb01a01b010001e4580001f40001e378eb4a00001e4c8560e010001e368000510001e0e8bee0001e2e8180b010001e0d80001f010001db3801e1100001db481d0b010001d938))) (unpack 100 0x0))) (unpack 100 0x0))))) (unpack 100 0x0)) (.cut .t
    7722 (.cut .t 6166 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0001762198000186c80000d70100018c3801e0100018ae81c000018c482809) (.cut .s 0 (.cut .t 7169 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x03010001c1e80010001c028be1800001c1f8) (.cut .t 7507 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x0001f010001d73800025750001d548fe1f00001d748) (unpack 100 0x0001b01b7f001775a0001775a8b01b010001e28801b010001e23800011750001e168fb010001e1580001f01b010001e0880007f75a8b010001e0680002f750001e028fb010001e0180010001df58bb4d00001e098590e010001df4800010001dec80010001dcc8be1800001ded8240b010001dcb8))))) (unpack
    100 0x000176219001762198b010001b3f81c00001da88)))) (unpack 100 0x0)))))) (.cut .t 7405 (.cut .t 4085 (unpack 100 0x0) (.cut .s 0 (.cut .a 0 (unpack 100 0x0002b603010001101801e0100010f88180000110282409501000112c801e01000112181809490000112d800200117010001182801e01000117881c0921000011838001365934000011c684009)
    (.cut .s 0 (.cut .t 5923 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x020010001771801e01000175e818091d0000177280013659) (.cut .s 0 (unpack 100 0x00136) (.cut .t 7227 (.cut .t 6667 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x2000297010001a6e800083750001a568fe010001a5582a00001a6f83609) (unpack 100
    0x20002975a0002975a8b31a031a4b01a01b010001c35801b010001c28800010001c1d8000897010001c1c8f0001c1d8190b01b010001c1880310001c0d8bb4200001c1e84e0e010001c0c80001e40001c058eb010001be88000117010001b9a800011750001b808fe2000001b9b82c0b010001b7f8e809))) (unpack 100 0x0))))) (.cut .t 7005 (.cut .t 5702 (unpack 100 0x0)
    (.cut .a 0 (unpack 100 0x0002b60001000167c8be01000167b81809210000168e8000001f400016c68ee0100016c581b000016d882709) (.cut .s 0 (.cut .t 6547 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x000000d7500019948fe12000019ab8) (.cut .t 6828 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x000001f40001aad8ee1100001ac68) (unpack
    100 0x006d701a006d70001e4f7aeb01a0001f4a7b010001b5a80001e01f70001b578110b010001b56801b010001b4b800089701a0089701a8b010001b3f80510001b3c8bb010001b3b801b3600001b418420e010001b3080000053750001b0f8fe1200001b2981e0b010001b0e8))))) (.cut .t 6899 (.cut .t 6387 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x002b60005100019388be0100019378180000194e82409) (.cut .s 0 (.cut .t 6727 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0000017750001a488fe1200001a608) (unpack 100
    0x001f002975a0002975a8b01a01b01a00067750001aee8fb010001aed800035750001ae28fb010001ae1800000497010001ad68f0001ad78190b01b010001ad3801b2e00001ad883a0e010001ac88000117010001ac080009d750001aa88fe2000001ac182c0b010001aa78))) (unpack 100 0x002b6)))) (unpack 100 0x0))))) (unpack 100 0x0)))) (.cut .a 0 (unpack 100
    0x0050100010068001a4e1100001007800136592192700001050800001f010001089801e01000108081b0000108a8419002565931000010c683d09) (.cut .s 0 (.cut .t 6747 (.cut .t 5531 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x00002970100015bc80001f0100015ab8ea110e24000015bd8419330000160080025659) (.cut .s 0 (unpack 100 0x00256)
    (.cut .t 6697 (.cut .s 0 (unpack 100 0x4) (.cut .t 6601 (.cut .t 6194 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0001f010001847803100018338be1b000018488) (unpack 100
    0x001370100019c8805100019c58bb0100019c48000117500019ba8fb0100019b980001b01f01b001175a01b0100019b0801b0100019ad8000977500019a38fb3c000019b28480e0100019a2800043701000199c801e120000199d81e0b01000198580007f7010001943801e120000194481e0b01000192d8))) (unpack 100 0x0))) (unpack 100 0x0))))) (unpack 100 0x0)) (.cut
    .t 6464 (.cut .t 5310 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x000100014dc80001f0100014cd8e00014ce8180e27000014dd80013659219) (.cut .s 0 (unpack 100 0x2) (.cut .s 0 (unpack 100 0x00136) (.cut .t 6288 (.cut .t 5918 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x03010001730801ee00017318) (.cut .t 6146 (unpack 100
    0x0) (.cut .a 0 (unpack 100 0x00065701000181680001f400018038ee1f000018178) (unpack 100 0x00001175a8b01000188e8001000188c8bb01000188b80006570100018828f00018838190b0000137004775acb0100018798000537500018778fb0100018768340000187b801b430e01000186e800001e4f010001867805100018538be1e0000186882a0b0100018528)))))
    (unpack 100 0x0)))))) (unpack 100 0x0)))))) (unpack 100 0x0))))) (unpack 100 0x0)) (.cut .t 6206 (.cut .t 2160 (unpack 100 0x0) (.cut .a 0 (.cut .s 0 (.cut .t 2408 (.cut .s 0 (unpack 100
    0x000116001e0100009408e9150000094380001f01000094f8001000094d8be01000094c8250000095083109000100009558000100009518baee1b00000956821941901000094f83709) (unpack 100
    0x00030100008f88001a4e11000008f980001a4e0100008fb811090100008f383c000008fe800001f4a7e010000906814096000000909802301000091a801e010000918818090100009098270000091b80001000092b8000137500009298fe0100009288260000092c832096909)) (unpack 100 0x0)) (.cut .t 2286 (.cut .s 0 (unpack 100
    0x000001a4e0100008b6811000008b98002570100008be8001a4e0100008bc81f0940000008bf8050100008c8801e0100008c6818000008c98240900025600002f75a8e0100008db815090100008d3828000008de800000d75a8e0100008eb815094d09) (unpack 100
    0x000100008758001a4e1100000876821900002b701000088d80000d75000088b8fe01000088a82a0000088e8001f0100008918001a4e01000088f81e095800000892864092030100008aa801e0100008a8818000008ab824094192c09)) (unpack 100 0x0))) (.cut .s 0 (.cut .t 3746 (unpack 100 0x0) (.cut .a 0 (.cut .s 0 (unpack 100
    0x00011600010000f7c80510000f758be010000f7482200000f7d82e0900000d750000f968fe010000f9581c095700000f9e8005010000fae801e010000fa681800000faf82194192a00000fe383609) (unpack 100
    0x000010000eb080001f010000ea98e0000eaa8180e2700000eb180001e010000eb88e0000ec0818090001e010000ed68e0000ede81809200010000f0b80001f40000f058ee010000f0482500000f0c83109001e010000f338e94609b500000f3b8)) (.cut .s 0 (.cut .s 0 (.cut .t 5163 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x0000001f0100014398e000143a8180e1d0000144882192c000014838419) (.cut .s 0 (unpack 100 0x4) (.cut .t 6165 (.cut .s 0 (unpack 100 0x2) (.cut .t 6085 (.cut .t 5736 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x00071701000167a800100016698be1c0000167b8) (unpack 100
    0x0013701a0013701a8b01b0100017c3801b0100017c0803100017b88bb0100017b7800001f4b0100017af803100017ad8bb0100017ac800100017a48bb35000017b08410e0100017a3800031000178b8bee000179e8180b01000178a80301000175280000d7500017408fe1c000017538280b01000173f8))) (unpack 100 0x0))) (unpack 100 0x0))))) (.cut .t 6046 (.cut .t
    5000 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x00116000100013f3801e0100013e6818000013f4824090006b701000142b801e01000141e81c0000142c82809) (.cut .s 0 (.cut .t 5702 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0001e400016588) (unpack 100
    0x301000179d80001375a8b01a0008b7500017998fb010001798801b0100017908000617003b75a01b01a01b01000178680001375000177e8fb300000178a83c0e01000177d80001f0100017778000257500017658fe1f0000177882b0b0100017648000002975000171a8fe120000172d81e0b0100017198))) (.cut .s 0 (.cut .t 5969 (.cut .t 5634 (unpack 100 0x0) (.cut
    .a 0 (unpack 100 0x0003100016038bee00016138) (unpack 100 0x003d701a003d7001f4abb01a01b01000174d8000597500017458fb010001744800035701000173d80001d75000173a8fb010001739801b2d0000173e8390e01000173180001000172b8000437500017198fe1c0000172c8280b010001718800000137500016d18fe12000016e381e0b0100016d08))) (unpack 100
    0x0)) (unpack 100 0x00116))))) (unpack 100 0x0))) (.cut .t 5822 (.cut .s 0 (.cut .t 4848 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x020025701000133a801e01000132e81c09210000133b80001e01000137b8e000138881809) (.cut .s 0 (unpack 100
    0x30100016bd800100016ba8bb0100016b98030100016b18b00016b28150b0501a501a4b01b0100016ab801b0100016a8824000016ad801b330e0100016a080501000169a801ee000169b8180b01000168980001e400016568eb01000164580007f701000158f800100015808be1c000015908280b01000157f8) (.cut .t 5718 (.cut .s 0 (.cut .t 5409 (unpack 100 0x0) (.cut
    .a 0 (unpack 100 0x00000677500015228fe12000015318) (unpack 100 0x0029751a0029751a8b010001654801b01000165180001f4000164a8eb010001649800001b01b01baf01b01a01b010001643801b0100016408000137500016398fb3e0000164584a0e010001638800000357500016238fe120000163381e0b01000162280001e400015f08eb0100015e08))) (unpack 100
    0x2)) (unpack 100 0x0))))) (.cut .t 5616 (.cut .t 4752 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0000100012a7800011701000129b8fa120e210a002f70100012bf80001f400012b48ee0100012b38290953000012c080003100012e48be0100012e3818000012f082409) (.cut .s 0 (unpack 100
    0x0001f0100015ef8eb01b0100015ed800100015e68bb000531a400015df8eb01b0100015dd81e000015e0800100015d68bb370e0100015d580003100015c08bee00015d08180b0100015bf80007f701000158f800100015808be1c000015908280b01000157f8050100014d6801ee00014d78180b0100014c88) (.cut .t 5552 (.cut .t 5218 (unpack 100 0x0) (.cut .a 0
    (unpack 100 0x0001f01000147f80001370100014708fa120e240000148080301000149c801e01000148e8180000149d82409) (.cut .s 0 (unpack 100
    0x002f7006d75a01b01a0001f400015ad8eb0100015ac800100015a58bb0000d701a01b01a0001f4000159d8eb01000159c828000015a08000117500015968fb450e01000159580007f701000158f801e120000159081e0b01000158080000100015418bee00015508180b0100015408) (unpack 100
    0x0007f731a007f731a8b01a0001175000158d8fb01000158c80001f0100015858e00015868180b0000002f75a8000157f8120b01b01000157d82400001580801b330e01000157680001e400015708eb01000156080002f7010001531803100015238be1c000015328280b0100015228dd000015908)))) (unpack 100 0x0))))) (unpack 100 0x0))) (unpack 100 0x0))))) (.cut
    .t 5457 (.cut .t 3408 (unpack 100 0x0) (.cut .s 0 (.cut .a 0 (.cut .s 0 (unpack 100 0x0000256000013750000e638fe010000e6281c09010000e4e82f00000e698001f010000e94801e010000e8d81b095a00000e958) (unpack 100
    0x00000d7010000e0980001f40000e048ee010000e0382900000e0a803010000e1780000d750000e118fe010000e1082600000e1883209002b7010000e3180510000e2c8be010000e2b826099500000e328)) (.cut .s 0 (.cut .t 4616 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x0002563010001234801e0100012298180921000012358000000d75000126e8fe01000126d81c0000127882809) (.cut .s 0 (.cut .t 5176 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0001f01000144680001f400014398ee1e000014478) (unpack 100
    0x006170100015508006170100015508fb01b01000154e80001f70100015468f00015478190b0001f01b01a0001f4a7b01a01b01000153e82300001542801b320e01000153880001f010001532801e110000153381d0b01000152380003100014e78bee00014f68180b0100014e68))) (.cut .t 5367 (.cut .t 5055 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x00256000001d7500013e88fe0100013e781c000013f582809) (unpack 100 0x00256001b01f01b01b0100014f6801b0100014f3800100014ed8bb000100014e780301a400014e78eb01b0100014e5828000014e8801b370e0100014de80000100014ca8bee00014d88180b0100014c9800000137500014908fe120000149e81e0b01000148f8c809))) (unpack 100 0x0))))) (.cut
    .t 5251 (.cut .t 4488 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x000001a4e7000119e8001f0100011b2801e0100011a881b0930000011b3800000477500011d28fe0100011d181c000011dd82809) (.cut .s 0 (unpack 100
    0x002f70100014828002f7301a400014828120b01b010001480800100014798bb000297004975a00297004975acb01a01b01000147182a00001475801b390e01000146b80001e400014668eb01000145880001e4000142e8eb01000142080301000138b80001f4000137f8ee1b0000138c8270b01000137e8) (.cut .t 5195 (.cut .t 4903 (unpack 100 0x0) (.cut .a 0 (unpack
    100 0x000006770100013338f00013348190e1e0000134080000d70100013588031000134d8be01000134c8260000135983209) (.cut .s 0 (unpack 100
    0x001000144a80301a4000144a8eb01b010001448800100014418bb00001b4f01b01a001a4b01000143c8001000143a8bb01a2d0000143e8000137500014358fb4a0e01000143480001000142e801ee000142f8180b0100014218000000d7500013eb8fe12000013f881e0b0100013ea8) (unpack 100
    0x00001f4b01a0001f4a7b01a01b01000142d800100014268bb0000d731a000d731a8b01a001000141f8bb01000141e82c000014228000177500014198fb490e0100014188000257010001413801e120000141481e0b01000140680001f0100013dd801e11000013de81d0b0100013d08de000014308)))) (unpack 100 0x0))))) (unpack 100 0x0)))) (.cut .a 0 (unpack 100
    0x000010000d5c80001f010000d568e0000d578180e2700000d5d82190000053750000d928fe010000d9181c00000d9880010000da4801e010000d9e8180944097e00000da58020001e010000ddd8e0000de3818094192000000df082c09) (.cut .s 0 (.cut .t 5114 (.cut .t 4389 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x02001e0100011568e911000011608419)
    (.cut .s 0 (unpack 100 0x4) (.cut .t 5088 (.cut .t 4784 (unpack 100 0x0) (.cut .s 0 (.cut .a 0 (unpack 100 0x0008370100012f6801e0100012eb81c000012f78) (unpack 100
    0x0001b01b7f01b01a01b01a00100013dd8bb0100013dc800100013d68bb00001f4b01b0100013d180001775a8b0100013cf828000013d2801b370e0100013c980005100013b88bee00013c58180b0100013b780301000138f805100013838be18000013908240b0100013828)) (unpack 100 0x2))) (unpack 100 0x0))))) (unpack 100 0x0)) (.cut .t 4960 (.cut .t 4222
    (unpack 100 0x0) (.cut .a 0 (unpack 100 0x00001000108f800100010868be1800001090821927000010b480030100010eb80000d7500010e28fe0100010e1826000010ec8001e0100010f58e942000010fe84e09) (.cut .s 0 (.cut .t 4694 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x0301000126c8030100012608baee1b0000126d803010001282803100012788be0100012778220000128382e09) (.cut .s 0 (unpack 100
    0x531a531a4b01a01b01000135d8030100013578b00013588150b0301a3001f4a7b01a01b01000135081d00001354801b2c0e01000134b8000001f4000133a8ee110000134681d0b01000133980000d7010001313801e120000131481e0b0100013088) (unpack 100
    0x0006b7005375a01b01a0000d7500013458fb01000134480001175000133f8fb01000133e800025701000133a800257001f01a7000133a8150b01b01000133880001f400013338eb450000133b8510e01000133280001e4000132e8eb0100013218050100012fb801ee00012fc8180b0100012f08e7000013488)))) (.cut .t 4863 (.cut .t 4585 (unpack 100 0x0) (.cut .s 0
    (unpack 100 0x2) (.cut .a 0 (unpack 100 0x050100011ff800100011f58be18000012008) (unpack 100
    0x00001a4b31a031a4b0100012cd800100012c88bb000257002b75a00257002b75acb01a01b0100012c182a000012c5800100012bd8bb430e0100012bc80000100012ad8bee00012b88180b0100012ac8000002975000127e8fe120000128881e0b01000127d8ca000012d08)))) (unpack 100 0x0))))) (unpack 100 0x0)))))) (unpack 100 0x0))))) (unpack 100 0x0))), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_18 : Covered 5 13 ⟨⟨8,0⟩,⟨3,3⟩,⟨2,2⟩,⟨2,0⟩,⟨2,0⟩,⟨682,730⟩,⟨1030,80101⟩⟩ :=
  bisect .a 8 node_13_16 node_13_17

set_option maxHeartbeats 600000 in
private theorem branch_13_19 : Covered 5 13 ⟨⟨8,0⟩,⟨3,3⟩,⟨2,2⟩,⟨2,0⟩,⟨2,0⟩,⟨639,730⟩,⟨1030,80101⟩⟩ :=
  bisect .s 681 branch_13_15 branch_13_18

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_20 : Covered 5 13 ⟨⟨8,0⟩,⟨3,3⟩,⟨2,2⟩,⟨2,0⟩,⟨2,0⟩,⟨639,730⟩,⟨324,1029⟩⟩ := by
  refine ⟨(unpack 100 0x0), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_21 : Covered 5 13 ⟨⟨8,0⟩,⟨3,3⟩,⟨2,2⟩,⟨2,0⟩,⟨2,0⟩,⟨639,730⟩,⟨324,80101⟩⟩ :=
  bisect .t 1029 node_13_20 branch_13_19

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_22 : Covered 5 13 ⟨⟨8,0⟩,⟨3,3⟩,⟨2,2⟩,⟨2,0⟩,⟨2,0⟩,⟨731,786⟩,⟨857,4793⟩⟩ := by
  refine ⟨(.cut .a 0 (.cut .s 0 (.cut .t 1030 (.cut .s 0 (unpack 100 0x003100003ee841920001e0100003f38e00003f4818091d09002f6001165950100003f88b919090100003ed856000003f984001f6590001770100003ff8fa12090001e0100004018e000040280029659000d65926090100003fa85209) (.cut .s 0 (unpack 100
    0x0001d6003565920001770100003e68fa12091709050100003e78b00003e880001f01e0100003e9811000003ea81d0900100003ec8b943090100003e1878000003ed8) (unpack 100 0x0001160001f31a031a4e001d75a14000003d8820090001e0100003d88e00003d9800136591f094219003d701a003d701a8e0100003de81c0924090100003d587e000003e08))) (unpack 100
    0x0)) (.cut .t 981 (.cut .s 0 (unpack 100 0x04219000100003c08b00003c18002b6591c0900100003c58000d659001365919090100003be84b000003c98002f62190002970100003cc8f00003cd8001a491f090001370100003d08f00003d18219000d70100003d48f92d090100003c886609) (unpack 100
    0x00000d62190011600100003ac8b912090100003a7828000003ad82001d659000100003b08b00003b1800256591c090100003ae832096a000003b38000176030100003b58b00003b68150900296001a49b9000100003ba8b00003bb8000d6590001f4e0100003bd8110931090100003b386a000003be87609)) (unpack 100 0x0))) (.cut .s 0 (.cut .t 1960 (unpack 100 0x0)
    (.cut .a 0 (.cut .s 0 (.cut .t 2160 (.cut .s 0 (unpack 100 0x04001f6590100008438120000084d8000001f4a7e0100008578140000085982009000100008628001a4e110000086380029659000d65901000085e83509) (unpack 100
    0x00003b701000080c8031000080a8be0100008098260000080d84193500000818802001f010000825801e01000082381b0901000081d82a000008268360900002f60011659010000829816000008328301000083a801e010000838818093e0000083b84a09)) (unpack 100 0x0)) (.cut .t 2056 (.cut .s 0 (unpack 100
    0x001d6003565920001e0100007ee8e00007f0818091d09030100007f380000d75a8e0100007f181f000007f48050100007fb80002f75a8e0100007f981f000007fc82b09001e0100008068e96a09) (unpack 100
    0x000116001e0100007ae8e915000007b0800001f751a001f751a8e0100007b581c000007b7800136592f000007bb83b09421900000d75a0000d75a8e0100007cf81c000007d1828093009)) (unpack 100 0x0))) (.cut .s 0 (.cut .t 3155 (unpack 100 0x0) (.cut .s 0 (.cut .a 0 (unpack 100
    0x004001f65980000cf78000001f40000d138ee010000d1281b00000d18827090000001f010000d288e0000d298180e1d0a0029659010000d2383300000d3a8000d65946098700000d518) (.cut .t 4052 (unpack 100 0x0) (.cut .s 0 (.cut .a 0 (unpack 100 0x0000137010001048801e01000104081c00001049800296592f0000105b8000d659) (.cut .s 0 (unpack 100
    0x000d6) (.cut .t 4748 (.cut .t 4504 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0004770100011ac80001f0100011a18ea110e24000011ad80029659) (unpack 100
    0x000257000d75a00257000d75acb01a00100012738bb0100012728001000126e8bb00001f4b51a051a4b01b01000126881d0000126a80007f7500012638fb3a0e01000126280001e4000125e8eb01000125380001e400012308eb0100012268bd0000127680029659))) (unpack 100 0x0)))) (.cut .a 0 (unpack 100
    0x04001f65980000ff580000d7010001026801e01000101e81c0000102782809) (.cut .s 0 (.cut .t 4681 (.cut .t 4473 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x00043701000118380006175000117a8fe20000011848) (unpack 100
    0x006170100012488031a4b01000124680002f70100012418f00012428190b0001b01b01f01b01b01000123e80001f4a7b01000123c82d0a00100012378bb3f0e0100012368000657010001232801e120000123381e0b01000122880001e400012068eb0100011fb8))) (unpack 100 0x0)) (unpack 100 0x04001f6594001f6598b01000112281c000012098)))))) (.cut .a 0
    (unpack 100 0x00001f7010000c5d8001a4e1500000c5e8419200000d750000c948fe010000c9381c0921094900000c9880002f600116590010000ccc80010000cc78be010000cc6822093200000ccd83e09) (.cut .s 0 (.cut .t 4535 (.cut .t 3958 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x0002f60011659c0000f958000117010000fb4800065750000fad8fe010000fac82a00000fb583609) (.cut .s 0 (unpack 100
    0x0049731a01b0100011b5800100011b08bb0004770100011ac80001f0100011aa8e00011ab8180b2b000011ad801b3a0e0100011a680003100011988bee00011a18180b01000119780001f7010001177801e120000117881e0b01000116e8050100010fd8000497500010f58fe1c000010fe8280b0100010f48) (unpack 100
    0x0002f60011659002f60011659cb0100010b58240000118f8)))) (unpack 100 0x0)) (.cut .t 4437 (.cut .t 3840 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x000001f010000f078e0000f088180e1d00000f0e84190200177010000f6680001d750000f608fe010000f5f82a092f00000f6783b09) (.cut .s 0 (.cut .t 4224 (unpack 100 0x0) (unpack 100
    0x2301000115480001f4a7b0100011528001000114e8bb00001f4b01000114a8031a4b0100011488210000114b80003b7500011458fb3e0e0100011448000001f400011378ee110000114081d0b01000113680001e400011188eb01000110e8bc092000001375000109a8fe01000109981c000010a3828092d0b)) (.cut .s 0 (unpack 100 0x4) (.cut .t 4326 (.cut .t 4147
    (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0301000103c80002f7500010348fe1c0000103d8) (unpack 100
    0x001b01f31a031a4b01a01b0100010e380006170100010de8f00010df8190b0001b01f01a0001f4a7b01a05100010da8bb01a26000010dd801b350e0100010d6800000477500010c98fe12000010d181e0b0100010c88000001f400010a38ee11000010ab81d0b0100010a28))) (unpack 100 0x0)))))) (unpack 100 0x0)))))) (.cut .t 4307 (.cut .t 2936 (unpack 100
    0x0) (.cut .s 0 (.cut .a 0 (unpack 100 0x0001d60035659200000d750000c178fe010000c1681c0921093100000c1b800001e010000c208e0000c2580001f010000c3780000d750000c338fe010000c3282900000c38835093010000c53800035750000c4f8fe010000c4e826097b00000c5488709) (.cut .s 0 (.cut .t 3757 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x00001f010000eba8000137010000eb38fa120e2400000ebb800003b750000ecf8fe010000ece81c095000000ed68000510000ef98be010000ef881800000f0082409) (.cut .s 0 (unpack 100
    0x001d70100010d280004375a8b0100010d0800100010cd8bb03004775a3004775a8b01b0100010c881f000010ca800100010c48bb380e0100010c380005100010b78bee00010c08180b0100010b680000100010918bee00010998180b01000109080001e4000102b8eb0100010238) (.cut .t 4254 (.cut .t 4043 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x03002975a8b01000109c800100010988bb0001b0100010958051a4b01000109381e0a0001f400010908eb330e01000108f80001f01000108b801e110000108c81d0b01000108380001e400010668eb01000105e8000437010000ffa80001f40000ff38ee010000ff282900000ffb8350b) (.cut .a 0 (unpack 100 0x0000d7010000fda800010000fd28baee1f00000fdb8) (unpack
    100 0x0301000107b80000d75a8b010001079800100010768bb0001b01b01f001175a0001175a8b01a01b01000107182b0a0001f4000106e8eb400e01000106d8000001f400010618ee110000106981d0b01000106080001e400010458eb01000103d8bf0000107c8)))) (unpack 100 0x0))))) (.cut .t 4203 (.cut .t 3678 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x0001d60035659c0000e8680200117010000ead801e010000ea681c092100000eae82d09) (.cut .s 0 (unpack 100
    0x2501a501a4b31a031a4b010001068800100010658bb0001b01f01a0001f4a7b01a01b0100010608230a0001775000105d8fb390e01000105c80001e400010588eb01000105080001000103480003575000102d8fe1c000010358280b01000102c80001e010000fc38e0000fcb8180bdd09010000f9d8) (unpack 100 0x0001d60035659010000f70816000010398)))) (unpack 100
    0x0)))) (.cut .a 0 (unpack 100 0x000116000010000b858be010000b8481800000b888240903010000b98801e010000b9581800000b99800136592b09421900257010000bd4801e010000bd081c0924098400000bd58) (.cut .t 4073 (.cut .s 0 (.cut .t 3590 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x42190001e010000e3e8e0000e4581809) (unpack 100
    0x4219001b01f01b010000fe88001a4b010000fe680010000fe38bb0004f701a004f7001f4abb010000fdf81f00000fe1801b2e0e010000fdb803010000fd7801ee0000fd88180b010000fd0800010000fb5801ee0000fb68180b010000fae80001f010000f52801e1100000f5381d0b010000f4b8e409))) (.cut .t 3982 (.cut .t 3520 (unpack 100 0x0) (.cut .a 0 (unpack
    100 0x0001160010000dd7801e010000dd1818092100000dd880000117010000dee800013750000de98fe010000de882a00000def800136593d00000dfb84909) (.cut .s 0 (.cut .t 3809 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x00000677010000ee88f0000ee98190e1e00000ef080013659) (unpack 100
    0x0006b7010000f7d8000537010000f788f0000f798190b0001b01f001f75a0001f75a8b01a001a4b010000f7582b00000f78801b3a0e010000f7180000017750000f678fe1200000f6e81e0b010000f668000001f40000f478ee1100000f4e81d0b010000f468cb00000f7e80013659))) (.cut .t 3937 (.cut .t 3769 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x001160001e010000ece8e0000ed581809) (unpack 100 0x001160001f4b001d75a0001d75a8b010000f5f803010000f5c8b0000f5d8150b00001b4f01b01a01b010000f5881a00000f5a801b290e01a03010000f50800035750000f4a8fe1c00000f518280b010000f498000010000f2a8bee0000f318180b010000f298c709))) (unpack 100 0x0))))) (unpack 100 0x0)))
    (unpack 100 0x0))))) (unpack 100 0x0))))) (.cut .t 3894 (.cut .t 1784 (unpack 100 0x0) (.cut .a 0 (.cut .s 0 (.cut .t 1958 (.cut .s 0 (unpack 100
    0x0002f6219010000778812000007828000001f7001f0100007848e000078581c0e210000078680001a4e01000078a8110901000078184c0000078d85809000257010000796800257001f0100007958e000079681c0e2f00000797821930100007a5801e0100007a38180901000079386409) (unpack 100
    0x0421901000074e8e0000755800301000075a8001a4e01000075881b0000075b8002b6592e0000076583a0900001e0100007668e00007688000d6591f00000771800136593209)) (unpack 100 0x0)) (.cut .t 1867 (.cut .s 0 (unpack 100
    0x001760001e01000072b8e000072d818090002960001d7000d75ace0100007368190901000073282c00000738838090001e0100007408e00007418000d659001e0100007498e92f09) (unpack 100 0x000d6219000116001e01000070b8e9150000070d821092001d65900001a4e01000071c8110000071e8002565924093009)) (unpack 100 0x0))) (.cut .s 0 (.cut .t 2737
    (unpack 100 0x0) (.cut .s 0 (.cut .a 0 (unpack 100 0x0002f621900010000b2a80010000b278be010000b2682200000b2b8001f010000b39801e010000b3681b094d095900000b3a8000001f010000b5080001f010000b4d8e0000b4e8180e2a00000b518219010000b4884300000b58800310000b6d8be010000b6c818096b00000b7087709) (.cut .s 0 (.cut .t 3453
    (unpack 100 0x0) (.cut .a 0 (unpack 100 0x00003010000d818baee110a2191900000d938000310000daf8be010000dae81800000db582409) (.cut .s 0 (unpack 100
    0x00117010000f3580010000f318bb03003d75a3003d75a8b01b010000f2e81f00000f3080010000f2a8bb380e010000f2980001f010000f26801e1100000f2781d0b010000f20800010000f07801ee0000f088180b010000f0080001e40000ead8eb010000ea68) (.cut .t 3853 (unpack 100
    0x0001b01f31a031a4b002575a0002575a8b010000efd8000497010000ef98f0000efa8190b003001f4a7b010000ef681400000ef8801b230e010000ef380000067750000ee98fe1200000ef081e0b010000ee880001e40000ed18eb010000ecb8bf00000f00821900001a4e70000e798219140b010000e6d8) (unpack 100 0x0))))) (.cut .t 3799 (.cut .t 3367 (unpack 100
    0x0) (.cut .a 0 (unpack 100 0x0002f621980000d47800000071750000d4d8fe010000d4c81c00000d51800117010000d66801e010000d6181c094800000d6785409) (.cut .s 0 (.cut .t 3630 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x0001b01b01baf01b01a0001f4a7b010000ed5803010000ed18b0000ed28150b0001b010000ece8e0000ed0801b1b0e010000ecb80001e40000ec88eb010000ec1800010000ea980001f40000ea48ee1b00000eaa8270b010000ea3800010000e53801e010000e4e81800000e548240b) (.cut .a 0 (unpack 100 0x0003010000e358b0000e368150e1a00000e3b8) (unpack 100
    0x0031a001f31a7b01b010000ebb80000d7010000eb78f0000eb88190b0001d731a001d731a8b010000eb481c0a0010000eb18bb2e0e010000eb08000001f40000ea88ee1100000eae81d0b010000ea780000017750000e8a8fe1200000e9081e0b010000e898ca00000ebd8)))) (unpack 100 0x0002f6219010000e0b81200000eb08)))) (unpack 100 0x0)))) (.cut .a 0 (unpack
    100 0x0421905010000acd80000d750000aca8fe010000ac982600000ace8002b65939094100000ae2800001e010000ae68e0000ae98000d65900136592600000b0e83209) (.cut .s 0 (.cut .t 3721 (.cut .t 3306 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0000010000cef8b0000cf08150e1a00000cf58000d6590013659) (.cut .s 0 (unpack 100 0x00136)
    (.cut .s 0 (unpack 100 0x000d6) (.cut .t 3659 (unpack 100 0x0001a4b01b010000e4980001f010000e468e0000e478180b000477010000e458001a4b01a1800000e46801b270e010000e40805010000e3d80510000e388be1800000e3e8240b010000e3780000013750000e1c8fe1200000e2181e0b010000e1b8000000d750000dcc8fe1200000dd181e0b010000dcb8) (unpack
    100 0x0)))))) (unpack 100 0x0)) (.cut .t 3648 (.cut .t 3239 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0421940000cba8000137010000ccd801e010000cc881c00000cce8002b6592f09) (.cut .s 0 (.cut .s 0 (unpack 100 0x002b6) (unpack 100
    0x000137010000e1b8051a4b010000e198000537010000e168f0000e178190b00001f4b51a051a4b010000e1481a0a0000d750000e118fb300e010000e1080001e40000e0e8eb010000e088000002b750000dee8fe1200000df381e0b010000ded80000067750000da08fe1200000da581e0b010000d9f8ec00000e1c8)) (unpack 100 0x0421942194b010000d7981400000e058))))
    (unpack 100 0x0)))))) (.cut .t 3554 (.cut .t 2559 (unpack 100 0x0) (.cut .s 0 (.cut .a 0 (unpack 100
    0x00017603010000a6a800061750000a688fe010000a6782600000a6b8320900296001f010000a8480310000a818be010000a8082509010000a77838097700000a858003010000a9780010000a958be010000a9482200000a988000d659001f010000aab801e010000aa881b095400000aac86009) (.cut .s 0 (.cut .t 3192 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x000010000c8180010000c7e8be1800000c828000d6592b00000c958000010000c998be010000c9881800000c9e82409) (.cut .s 0 (unpack 100
    0x001f01b01a01b010000de080010000dde8bb00001b4f31a031a4b01b010000ddb81d0a01b250e01a0000059750000dd08fe1200000dd581e0b010000dcf800010000dba80010000db68be1800000dbb8240b010000db5800010000d6e801ee0000d6f8180b010000d698) (.cut .t 3543 (.cut .t 3397 (unpack 100 0x0) (.cut .s 0 (unpack 100 0x000d6) (.cut .a 0
    (unpack 100 0x00010000d4f80001f010000d4a8e0000d4b8180e2700000d508) (unpack 100 0x00002b7004375acb010000dbe805010000dbc8b0000dbd8150b0031a001f31a7b01b010000db981a0a0000d750000db78fb300e010000db680003b7010000db3801e1200000db481e0b010000dae8000257010000d99801e1200000d9a81e0b010000d958c800000dc08)))) (unpack
    100 0x0))))) (.cut .t 3488 (.cut .t 3113 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0001760010000c43800013750000c408fe010000c3f826092f00000c4480002960010000c6680310000c638be010000c62822092b00000c6783709) (.cut .s 0 (.cut .t 3357 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x00296000357010000d3080010000d2c8be010000d2b82600000d3183209) (unpack 100 0x002960067751a0067751a8b01b010000d9e8000497010000d9b8f0000d9c8190b0001b01b01b01f002575a0002575a8b51a051a4b01a2a0a01b320e010000d9680001e40000d938eb010000d8e80001f010000d79801e1100000d7a81d0b010000d758c109))) (.cut .t 3446 (.cut .t
    3307 (unpack 100 0x0) (.cut .s 0 (.cut .a 0 (unpack 100 0x0001f010000d0880001d750000d058fe010000d0482900000d098) (unpack 100
    0x001f01b010000d758001a4b010000d73800010000d708b0000d718150b00301a4b3001f4a7b010000d6e81a0a0310000d6c8bb2c0e010000d6b80004f7010000d6880000d750000d648fe2000000d6982c0b010000d6380001e40000d508eb010000d4b8)) (unpack 100 0x00176))) (unpack 100 0x0))))) (unpack 100 0x0)))) (.cut .a 0 (unpack 100
    0x0000d62190011600001f4a7e010000a25814091d092900000a28802001d65900010000a4b80310000a498be010000a4882200000a4c8002565935094100000a5884d09) (.cut .s 0 (.cut .t 3414 (.cut .t 3064 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x02001d65980000c10800001f010000c18801e010000c1581b00000c19800256592e00000c2a83a09) (.cut
    .s 0 (.cut .t 3279 (unpack 100 0x0) (.cut .s 0 (unpack 100 0x00256) (.cut .a 0 (unpack 100 0x0000d7010000cd88000617010000cd48f0000cd58190e2c00000cd98) (unpack 100
    0x0001d751a01b010000d4080010000d3e8bb0000477006175acb00477006175acb010000d3b8270a0001f40000d398eb3c0e010000d3880000035750000d318fe1200000d3681e0b010000d308000010000d198bee0000d1e8180b010000d188be00000d428)))) (unpack 100 0x02001d659010000cb381200000d388)))) (unpack 100 0x0)) (.cut .t 3334 (.cut .t 2992
    (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0000d621980000bc880001163010000be780310000be48be010000be3822092b00000be883709) (.cut .s 0 (unpack 100
    0x001160001f4b010000d0580000d7010000d028f0000d038190b000010000d008bbe0000d01801b1b0e01a0001e40000cfb8eb010000cf680001f010000ce480002f750000ce08fe1f00000ce582b0b010000cdf8a30900116000437010000ca0801e010000c9d81c00000ca182809310b010000c8e8) (unpack 100 0x0000d6219010000c6381200000ce08)))) (unpack 100
    0x0)))))) (unpack 100 0x0))))) (unpack 100 0x0)))), ?_⟩
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_23 : Covered 5 13 ⟨⟨8,0⟩,⟨3,3⟩,⟨2,2⟩,⟨2,0⟩,⟨2,0⟩,⟨787,852⟩,⟨857,4793⟩⟩ := by
  refine ⟨(.cut .a 0 (.cut .s 0 (.cut .t 936 (.cut .s 0 (.cut .s 0 (unpack 100 0x04000d65950100003a0850100003a08b9180901000039c82e000003a180000d7500003a4841900100003a68001e51a0100003a68110920090100003a384009) (unpack 100
    0x00001f01e002f75ae00003938001f65900100003968001f01e01000039681109200901000039184d000003978000296219001d60013659c90100003988200000039d82c09)) (.cut .s 0 (unpack 100 0x0001000038880002b701a80000389812092000d659890100003878350000038d800001775000d75a8000039081609200176598901000038e82f0000039183b09) (unpack 100
    0x0000256001a4901000037e815000003808031a21901000038081109360000038380002b60001170100003858f00003868190940011659890100003838360000038884209))) (unpack 100 0x0)) (.cut .t 894 (.cut .s 0 (.cut .s 0 (unpack 100
    0x02001365901000037581200000376804002f701a89010000377815000003798210900001f4e000d75aea3001170001f4e7a01a110000037d81d09001162198901000037984609) (unpack 100
    0x000257000d6001f65901000036b8160000036d800356592d0000036e8000001f4e7a0001f4e01aa901000036e8200000037082c090040001f4e01000037281109010000370820000003738000d6001d65901000037281609460000037585209)) (.cut .s 0 (unpack 100
    0x000001f4e01aa00003638001d65901000036182500000364802001765980000366812090002f62198000036880002b63001175a001d75af90100003688200a25093b09) (unpack 100 0x000176001f659501000035a8b9190000035b8000357001e31a01000035b8110000035d8019240000035e830090400136598000036080001170100003608019120000036181e093409))) (unpack
    100 0x0))) (.cut .s 0 (.cut .t 3269 (.cut .t 1640 (unpack 100 0x0) (.cut .a 0 (.cut .s 0 (.cut .t 1785 (.cut .s 0 (unpack 100
    0x04000d6590100006d1812000006d9800001f0100006e080301a400006e08ee1e0a000d70100006e38051a4e01a18090100006de849000006e48550900001170100006eb80001d701a8abe1c0a4190100006e882e000006f18050100006f3803003b75a8abe180a002570100006f88f90100006f0838097609) (unpack 100
    0x00050100006ad8bee00006ae8001f6590100006ab829000006b3800001770100006ba8051a4e150a001f0100006bd80001d75a8e01a1b090100006b8843000006be84f090002962190100006c1812000006c980001d600136590100006c9816000006d1822094409)) (unpack 100 0x0)) (.cut .t 1708 (.cut .s 0 (unpack 100
    0x00003d751a8e0100006898150000068b80001a01e01000068e8110000069081d0902000d6590100006948120000069981e09000001f4a7e01000069e814000006a0800031a4e0100006a3811000006a581d0920017659894b09) (unpack 100
    0x0002560001f4e01000066d811091a0000066e80000001f4a7e010000673814000006758219230000067782f09002b60301a3001f4a7e010000680817000006828230940011659893609)) (unpack 100 0x0))) (.cut .s 0 (.cut .t 2403 (unpack 100 0x0) (.cut .s 0 (.cut .a 0 (.cut .s 0 (unpack 100
    0x0000100009e38000357500009e18fe0100009e0826000009e48419050100009f4801e0100009f1818000009f5800100009ff801e0100009fd8180940097900000a008) (unpack 100 0x04000d659000001770100009cb8f00009cc8190e1e0a001f0100009d3805100009d18be0100009d0825090100009c88560962000009d48)) (.cut .s 0 (.cut .t 2947 (unpack 100 0x0)
    (.cut .a 0 (unpack 100 0x00001f010000b8a80001f010000b868ea110e2300000b8b84193200000b99800000d7010000ba0800013750000b9e8fe010000b9d82a00000ba18001e010000bad8e94600000bb085209) (.cut .s 0 (.cut .t 3145 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x000d731a01b010000cc38000257010000cc08f0000cc18190b0001a0001f4a7b01a100a0310000cbd8bb220e010000cbc80001e40000cb98eb010000cb58000010000c9f8bee0000ca38180b010000c9e8000310000c5f8be010000c5e81800000c638240b) (.cut .a 0 (unpack 100 0x0000010000c4d8b0000c4e8150e1a00000c518) (unpack 100
    0x00049731a0049731a8b010000cb08000137010000cae8f0000caf8190b03010000cad8b0000cae80010000caa8bb220e010000ca980001d7010000ca780510000ca38be1c00000ca88280b010000ca280000011750000c8e8fe1200000c9181e0b010000c8d8cb00000cb28)))) (.cut .t 3241 (unpack 100
    0x0006b731a01b010000c9680000d7010000c938f0000c948190b00001f4b01a01b01a100a0310000c908bb220e010000c8f80001e40000c8d8eb010000c88800010000c7680010000c738be1800000c778240b010000c728ae00000c9880000010000c348b0000c358150e1a00000c388260b419010000c308) (unpack 100 0x0))))) (.cut .t 3197 (.cut .t 2881 (unpack 100
    0x0) (.cut .a 0 (unpack 100 0x04000d65980000b58800001e010000b698e0000b6d800117010000b74801e010000b7081c093800000b7584409) (.cut .s 0 (.cut .t 3087 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x000117010000c178001a4e1500000c18803010000c1f80310000c1c8be010000c1b82200000c2082e09) (.cut .s 0 (unpack 100
    0x00013701a8b010000c7b8001a4b000010000c778bbe0000c7880310000c768bb250e01a000117010000c71801e1200000c7281e0b010000c6e80001f7010000c5d800047750000c598fe2000000c5e82c0b010000c588) (unpack 100
    0x00001b4f01b51a01b010000c7380000d7010000c708f0000c718190b0001a0001f4a7b01a100a0004f750000c6d8fb260e010000c6c8000010000c668bee0000c698180b010000c6580001e40000c558eb010000c508ab00000c758)))) (unpack 100 0x04000d659010000be781200000c5b8)))) (unpack 100 0x0)))) (.cut .a 0 (unpack 100
    0x00000100009668bee00009688001f65900010000980801e01000097e81800000981800001f4a7e010000983814093c095f000009868000296219001d60013659c916000009ae82209) (.cut .s 0 (unpack 100 0x0000296219010000bb981200000c298001d60013659010000bd08160900029621980000b2e80001d60013659c0000b42816092c0b010000b1887200000c418) (.cut
    .t 3073 (.cut .t 2782 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x00001f010000ae480001f7010000ae08fa120e2400000ae58001f6593700000af1800001e010000b018e0000b058001e010000b088e92800000b0b83409) (.cut .s 0 (.cut .t 2971 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x000001f010000b9f8e0000ba08180e1d00000ba38000117010000baa800043750000ba78fe010000ba682a00000bab83609) (.cut .s 0 (unpack 100
    0x001b01b01b01f01b002975a0002975a8b010000bff80001d7010000bfd8f0000bfe8190b000117010000bfc80011700257010000bfb8f0000bfc81d0b300a01b380e010000bf9800010000bf6801ee0000bf78180b010000bf38000000d750000be08fe1200000be381e0b010000bdf8) (unpack 100
    0x0001f01b01b010000bf880010000bf68bb00000d700177010000bf38f0000bf481d0b220a01b2a0e010000bf1803010000bee801ee0000bef8180b010000beb80003b7010000bdb801e1200000bdc81e0b010000bd88ab00000bf98)))) (.cut .t 3041 (.cut .t 2935 (unpack 100 0x0) (.cut .s 0 (unpack 100 0x001f6) (unpack 100
    0x0001b01b01f01b0001f4b7a01b010000bd1805010000bcf8b0000bd08150b003010000bcd8bbe0000bce801b1b0e010000bcb80001f010000bc8800059750000bc68fe1f00000bc982b0b010000bc58000510000bb28bee0000bb68180b010000bb18c400000bd38000010000b7b8bee0000b7e8180b))) (unpack 100 0x0))))) (unpack 100 0x0)))))) (.cut .t 3019 (.cut .t
    2270 (unpack 100 0x0) (.cut .s 0 (.cut .a 0 (unpack 100 0x000051a4e01000092081100000923800017701000092c80000d75000092a8fe01000092982a0000092d836092000d659010000935812096d0000093e800001000094c8051000094a8be0100009498220000094d80001e0100009538e0000956818092001765989540000096486009) (.cut .s 0 (.cut .t 2744
    (unpack 100 0x0) (.cut .a 0 (unpack 100 0x000001a4e70000abe8002b7010000aca80510000ac88be010000ac7826093b00000acb802001765980000ade81209) (.cut .s 0 (unpack 100 0x20017659010000b618) (.cut .t 2997 (.cut .t 2893 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x0001f4b001175a01b010000bb38001a4b003000d75a8bb0000bb0801b180e01a0000013750000ba88fe1200000bab81e0b010000ba780001e40000b988eb010000b958000117010000b6180003d750000b5f8fe010000b5e82a00000b628360b) (.cut .a 0 (unpack 100 0x05010000b5480001f010000b508ea110e2000000b558) (unpack 100
    0x000357010000ba5800010000ba28b0000ba38150b0001f01b000d75a0000d75a8b01a1b0a0010000b9f8bb2d0e010000b9e800010000b9c80310000b998be1800000b9d8240b010000b98803010000b89801ee0000b8a8180b010000b868bb00000ba68)))) (unpack 100 0x0))))) (.cut .t 2960 (.cut .t 2689 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x000010000a8780010000a858be1800000a8883010000a93801e010000a90818094000000a94802000d65980000aac81209) (.cut .s 0 (unpack 100 0x2000d6592000d6598b010000b318) (.cut .t 2932 (.cut .t 2832 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x301a301a4b010000b728001a4b0004f7010000b6f8fa0001f40000b6e8eb220e01a000137010000b6a80002f750000b688fe2000000b6b82c0b010000b678000117010000b5880010000b568be1c00000b598280b010000b5580001e010000b218e0000b258180b) (unpack 100
    0x0001f7010000b6580000d7010000b628f0000b638190b000117010000b618fa00043750000b608fb230e01a0001e40000b5d8eb010000b5980001e40000b4b8eb010000b4888a00000b668000010000b158bee0000b188180b))) (unpack 100 0x0))))) (unpack 100 0x0)))) (.cut .a 0 (unpack 100
    0x0002560000d70100008eb801e0100008e981c000008ec828090001e0100008f68e00008f882191b0950000008fd80002b600031a4e01000090f8110000091181d094001165989300000091f83c09) (.cut .s 0 (.cut .t 2911 (.cut .t 2654 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0002b600001175a8e010000a6d815091e00000a70804001165980000a8181209)
    (unpack 100 0x0002b63002575a01b010000b49800010000b478b0000b488150b03010000b468ba0001f750000b458fb1f0e01a0001e40000b418eb010000b3e8000001f4a7ea0000b308140b010000b2d8000000d750000afb8fe010000afa81c00000afe8280bbc09010000aea8cf00000b4b840011659010000afe81209))) (unpack 100 0x0)) (.cut .t 2857 (.cut .t 2605
    (unpack 100 0x0) (.cut .a 0 (unpack 100 0x000256001e010000a3b8e91500000a3e80000001f4a7e010000a4b81400000a4e82192300000a5482f09) (.cut .s 0 (unpack 100
    0x00011701a01b010000b218001a4b05003b75a01b000d75a120a01b1a0e010000b1d803010000b19800017750000b178fe1c00000b1a8280b010000b1680001e40000b098eb010000b0689300000b23821900000657010000ad58f0000ad68190e1e00000ad882192d0b010000ad18) (unpack 100
    0x000256000d731a01b010000b0e80010000b0d8bb00067701a01b01ae0000b0d801b1b0e01a00010000b0680310000b048be1800000b078240b010000b0380001e40000af68eb010000af38000010000ac38be010000ac281800000ac68240bb809010000ab38cb00000b108)))) (unpack 100 0x0)))))) (unpack 100 0x0))))) (unpack 100 0x0)) (.cut .t 2813 (.cut .t
    1520 (unpack 100 0x0) (.cut .a 0 (.cut .s 0 (.cut .t 1640 (.cut .s 0 (unpack 100 0x0200136590100006488120000064f804001e0100006568e901000065281b00000657827090001f01000065d8000297001f75ac000065d8160e280000065e8050100006608bae9001162198901000065b85809) (unpack 100
    0x00000d6001f6590100006288160000062e800356592900000631803002f7004375a002f7004375ace1a0000063780190100006358330000063883f09004301a01e0100006418110901000063d820000006438000d6001d65901000064281609460000064885209)) (unpack 100 0x0)) (.cut .t 1576 (.cut .s 0 (unpack 100
    0x00001f51a01e01000060e814000006108001d659270000061182001765989002f6219002b600177001375a01e0100006268190901000062382c093809) (unpack 100
    0x000176001f659c00005f580001170100005f68f00005f7819090001f01a001a4e0100005f8817000005fa803000d75a01e0100005fe815000006008210948094001365900001f51a051a4e0100006088170000060a8031a031a4e01000060a814093b0a40094c09)) (unpack 100 0x0))) (.cut .s 0 (.cut .t 2152 (unpack 100 0x0) (.cut .s 0 (.cut .a 0 (unpack 100
    0x02001365940025731a01e0100008bd815090100008b68240930000008bf800000100008ca8051a4e0100008c881b000008cb8002570100008d280001f4a7e0100008d0822094d000008d38001162190100008d2812096f000008df87b09) (.cut .s 0 (.cut .t 2573 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x0000117010000a128001a4e1500000a1385010000a1d80001f750000a1b8fe010000a1a826094b00000a1e800011621980000a2e81209) (.cut .s 0 (unpack 100 0x00116219010000aa18) (.cut .t 2793 (.cut .t 2704 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x001b010000ae88000137010000ae68f0000ae78190b001a0010000ae48bb110e01a0001e40000ae18eb010000ade80001e40000ad18eb010000ace80001f010000aa180310000a9f8be010000a9e82500000aa28310b) (.cut .a 0 (unpack 100 0x0003010000a938b0000a948150e1a00000a968) (unpack 100
    0x00001b01b7f01b01a001a4b010000adc803010000ada8b0000adb8150b000117010000ad98fa0001d750000ad88fb230e01a000657010000ad580010000ad28be1c00000ad68280b010000ad180001f010000ac580010000ac28be1b00000ac68270b010000ac18ce00000ade8)))) (unpack 100 0x0))))) (.cut .t 2763 (.cut .t 2527 (unpack 100 0x0) (.cut .a 0
    (unpack 100 0x020013659800009ef804001e010000a008e91100000a0381d09) (.cut .s 0 (unpack 100 0x4002b7000d75a002b7000d75acb010000ac98001a4b05010000ac78ba0010000ac68bb1b0e01a0001e40000ac38eb010000ac080001e40000ab38eb010000ab08800940001f010000a8580010000a828be010000a8182500000a8683109360b010000a798) (unpack 100
    0x020013659200136598b010000a5e81c00000ab38)))) (unpack 100 0x0)))) (.cut .a 0 (unpack 100 0x0000d6001f65900356590001a01e01000088081100000882800000d75a8e0100008838150936094d000008868040001e0100008968e000089881809000d6001d659c92b000008a483709) (.cut .s 0 (.cut .t 2722 (.cut .t 2497 (unpack 100 0x0) (.cut .a 0
    (unpack 100 0x04001e0100009ce8e911000009d080000d6001d659c00009e081609) (.cut .s 0 (unpack 100 0x000d6001d659000d6001d659cb010000a4d8) (unpack 100
    0x0400010000a8e8bb00001f4b010000a8d81100000a8e801b200e01a000437010000a88801e1200000a8981e0b010000a8680001f010000a7980000d750000a778fe1f00000a7a82b0b010000a7689a0940000d7010000a4d80010000a4b8be010000a4a82600000a4e83209370b010000a3d8e400000a908)))) (unpack 100 0x0)) (.cut .t 2677 (.cut .t 2451 (unpack 100
    0x0) (.cut .a 0 (unpack 100 0x0000d6001f659003565913000009a680030100009b3801e0100009b1818000009b48001e0100009b68e934000009b884009) (.cut .s 0 (.cut .t 2600 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x00001a4e70000a2e803010000a32801e010000a3081800000a3382409) (.cut .s 0 (unpack 100
    0x001a001a4b010000a73803010000a718baeb03002575a3002575a8b51a150a0510000a708bb270e01a000117010000a6d80310000a6b8be1c00000a6e8280b010000a6a800031a4e70000a5e8110b010000a5b8) (unpack 100
    0x05002b75a01b010000a6e80010000a6d8bb00001f4b01a0001f4a7b01a1600000a6d800049750000a6a8fb330e010000a6980001e40000a688eb010000a658000137010000a58801e1200000a5981e0b010000a568a900000a708)))) (unpack 100 0x0000d6001f659000d6001f659cb0035659010000a0982b00000a5f8)))) (unpack 100 0x0)))))) (.cut .t 2629 (.cut .t
    2047 (unpack 100 0x0) (.cut .s 0 (.cut .a 0 (unpack 100 0x00000357000d75a00357000d75ace010000837824000008398001d659370000083d82001765989002f6219002b650100008658031a4e01000086381b0901000085e82e093a098b000008668) (.cut .t 2384 (unpack 100 0x0) (.cut .s 0 (.cut .a 0 (unpack 100
    0x0002f62198000098180002b600003575a8e01000098c815091e0000098e82a09) (.cut .s 0 (unpack 100
    0x002b6001f01b01a01b010000a438001a4b0002b7010000a408fa0010000a3f8bb1f0e010000a3e8000310000a3a8bee0000a3d8180b010000a39800001d7001f4abee0000a2e8180b010000a2c89609002b6000310000a028be010000a0181800000a05824092d0b0100009fa8) (unpack 100 0x0002f62190100009e181200000a358))) (.cut .a 0 (unpack 100
    0x000030100009528b00009538150e1a000009558001d6592d0000095980200176598000096f81209) (.cut .s 0 (unpack 100 0x0200176590100009ce81200000a208) (.cut .t 2567 (.cut .t 2496 (unpack 100 0x0) (unpack 100
    0x03000d75a3000d75a8b010000a008000100009ff8b0000a008150b0001f001d75a0001d75a8b003575a1c00000a008000357500009fe8fb390e01a0001e400009fb8eb0100009f88000100009ed801ee00009ee8180b0100009eb8b500000a028001d659050100009c58001a4e11000009c68001d659240b)) (unpack 100 0x0))))))) (.cut .a 0 (unpack 100
    0x000176001f6590001000080b8031a4e01000080981b0000080c82709000177003d75a01e010000810819000008128000d701000081b80001f75a8e010000819823094c09870000081c80400136590001d701a001d701a8e01000082d81c0000082f80011701a01e0100008308150941094d0000083285909) (.cut .s 0 (.cut .t 2552 (.cut .t 2351 (unpack 100 0x0) (.cut .a
    0 (unpack 100 0x04001365980000940800001e0100009468e00009488001000094c8051000094a8be010000949822093e0000094d84a09) (.cut .s 0 (.cut .t 2483 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x030100009b780001f0100009b58e00009b68180e27000009b880001f0100009bc80001f400009ba8ee0100009b9828000009bd83409) (.cut .s 0 (unpack
    100 0x001170100009f7800100009f68bb0004970100009f58f00009f6801b1c0e01a000100009f080001f4a7e14000009f18200b0100009ee8000100009e3801ee00009e48180b0100009e18) (unpack 100
    0x0002970100009f280001f0100009f08e00009f18180b0001b01b01f01b0100009f0817000009f1801b260e01a0000d70100009ec80001f400009ea8ee1f000009ed82b0b0100009e980001a01e700009df8110b0100009dd8b0000009f38)))) (unpack 100 0x04001365901000099c812000009e98)))) (unpack 100 0x0)) (.cut .t 2518 (.cut .t 2315 (unpack 100 0x0)
    (.cut .a 0 (unpack 100 0x000176001f65900001f4a7e01000091881409240000091b8000051a4e010000920811000009238001f01000092f8031a4e01000092d81e093f0000093084b09) (.cut .s 0 (.cut .t 2442 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x0300100009d48b00009d58150b3001b01f01a0001f4a7b01a16000009d580001f400009d28eb320e0100009d180001e400009d08eb0100009ce8030100009c2801ee00009c38180b0100009c080501000099c80001f4000099a8ee0100009998250000099d8310b) (unpack 100
    0x00001a4b005005375a8bba000537500009c58fb1f0e0100009c480001f0100009c18051a4e14000009c28200b0100009bf8000004375a8eb00009b58150b0100009b2885000009c8800043701000098e8001000098d8be1c0000098f8280b))) (.cut .t 2496 (unpack 100
    0x00176001f65900176001f659cb531a01b0100009be80002f70100009bd8f00009be8190b000100009bc8ba00100009bb8bb1b0e0100009ba80001f0100009b8801e11000009b981d0b0100009b680002570100009ab801e12000009ac81e0b0100009a9800001a4e0100009838110000098681d0bcf090100009758) (unpack 100 0x0))))) (unpack 100 0x0)))))) (unpack 100
    0x0))))) (unpack 100 0x0)))), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_24 : Covered 5 13 ⟨⟨8,0⟩,⟨3,3⟩,⟨2,2⟩,⟨2,0⟩,⟨2,0⟩,⟨731,852⟩,⟨857,4793⟩⟩ :=
  bisect .s 786 node_13_22 node_13_23

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_25 : Covered 5 13 ⟨⟨8,0⟩,⟨3,3⟩,⟨2,2⟩,⟨2,0⟩,⟨2,0⟩,⟨731,852⟩,⟨324,856⟩⟩ := by
  refine ⟨(unpack 100 0x0), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_26 : Covered 5 13 ⟨⟨8,0⟩,⟨3,3⟩,⟨2,2⟩,⟨2,0⟩,⟨2,0⟩,⟨731,852⟩,⟨324,4793⟩⟩ :=
  bisect .t 856 node_13_25 branch_13_24

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_27 : Covered 5 13 ⟨⟨8,0⟩,⟨3,3⟩,⟨2,2⟩,⟨2,0⟩,⟨2,0⟩,⟨731,852⟩,⟨4794,80101⟩⟩ := by
  refine ⟨(unpack 100 0x0), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_28 : Covered 5 13 ⟨⟨8,0⟩,⟨3,3⟩,⟨2,2⟩,⟨2,0⟩,⟨2,0⟩,⟨731,852⟩,⟨324,80101⟩⟩ :=
  bisect .t 4793 branch_13_26 node_13_27

set_option maxHeartbeats 600000 in
private theorem branch_13_29 : Covered 5 13 ⟨⟨8,0⟩,⟨3,3⟩,⟨2,2⟩,⟨2,0⟩,⟨2,0⟩,⟨639,852⟩,⟨324,80101⟩⟩ :=
  bisect .s 730 branch_13_21 branch_13_28

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_30 : Covered 5 13 ⟨⟨7,7⟩,⟨3,3⟩,⟨2,2⟩,⟨2,0⟩,⟨2,0⟩,⟨639,852⟩,⟨324,80101⟩⟩ := by
  refine ⟨(unpack 100 0x0110000190801100001b28b9), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_31 : Covered 5 13 ⟨⟨7,0⟩,⟨3,3⟩,⟨2,2⟩,⟨2,0⟩,⟨2,0⟩,⟨639,852⟩,⟨324,80101⟩⟩ :=
  bisect .a 7 node_13_30 branch_13_29

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_32 : Covered 5 13 ⟨⟨9,0⟩,⟨3,3⟩,⟨2,2⟩,⟨2,0⟩,⟨2,0⟩,⟨853,889⟩,⟨734,2478⟩⟩ := by
  refine ⟨(.cut .t 1414 (unpack 100 0x0) (.cut .a 0 (.cut .s 0 (.cut .t 1520 (.cut .s 0 (unpack 100 0x0000477000d75ac00005d782194190100005d5826000005dc800002b70100005dd8fa001f01e0100005e0811090100005db831000005e183d090000d60035701a01e01ae90100005e481f000005e880051a051a4e01ada2190100005ea81d094c09) (unpack 100
    0x00000d6001a0001f4a7e0100005be817090100005ba82a000005c08001f01e0100005c0811094b000005c18000177001d731a01e51ae00005c58001770100005c58f90100005c2837000005c6843090001162190100005c7812000005ce800029600356590100005cd816000005d4822094409)) (unpack 100 0x0)) (.cut .t 1464 (.cut .s 0 (unpack 100
    0x000100005a08b00005a180025659419000136219800005ae81209000116001d6590100005ad816000005b28001a2190100005b5811093709) (unpack 100
    0x002f60301a301a4e01000058a8140000058c8200900049701000058c8f000058d8190900001f01e01000059081100000591850100005938b92a00000594836090001f6002970100005978f91600000598821900011701a01e01000059b8150000059d80501000059f8b00005a0815093a096309)) (unpack 100 0x0))) (.cut .s 0 (.cut .t 1952 (unpack 100 0x0) (.cut .s 0
    (.cut .a 0 (.cut .s 0 (unpack 100 0x00000d6001e0100007ee8e90100007e981f000007f080000d70100007f88000d7301a400007f88120e25000007f982190100007f683e096d000008008) (unpack 100 0x00050100007d28001a4e0100007d081b000007d382192a000007d68419030100007dd8b00007de850100007e48001a4e0100007e281b09340971000007e58)) (.cut
    .s 0 (.cut .t 2288 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0000d6004f701a01e0100008f6815091e000008f8800001e0100009018e000090382191b0000090b82709) (.cut .s 0 (unpack 100
    0x0002f701a002f7001f4abb0100009a380531a4a7b0531a531a4baa01b100e01a000001f4a7ea000099e8140b01000099b80001000099080004375a8e15000009918210b01000098e890000009a582190001f01000096c80001f31a7aae1a0000096d8219290b0100009688) (.cut .t 2455 (unpack 100
    0x000d6001f01b010000996800100009958bb00001f4b0100009948110000099580001d7500009938fb2e0e01a0001e400009908eb01000098e80000d70100009848000177500009828fe200000098582c0b0100009818a709000d60001f01000095f80001175a8e01000095d8220000096082e09370b0100009568) (unpack 100 0x0))))) (.cut .t 2438 (.cut .t 2254 (unpack
    100 0x0) (.cut .a 0 (unpack 100 0x00002b70100008d18001a4e15000008d2821941927000008de800001f0100008e08031a4e0100008de81e000008e18001e0100008e68e93a000008e884609) (.cut .s 0 (.cut .t 2370 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x00001d70100009458fe120000094680301a01e01000094d8110000094f81d09) (.cut .s 0
    (unpack 100 0x002970100009858001a4b00001f4b0100009828110a00100009818bb230e01000098080301000097f80000d75a8e15000009808210b01000097d8000001f4a7ea00009738140b0100009708) (unpack 100
    0x00001f4b01000097c80001000097a8b000097b8150b00001b4f001375a0001375a8b51a1b0000097b801b2a0e01000097880003d7001f75a01ef00009778190b01000097580001f01000096a801e110000096b81d0b0100009688b40000097d8)))) (unpack 100
    0x00001b01b01b01f005375a01b01000096b80001f31a7aab0001b01b01f31a031a4b130a01b1b0e01a000004775a8eb00009668150b010000963803002f75a01eb000095a8150b0100009588950000096d8219000025700100009348b00009358190e1e0000093682192d0b4190100009328e2000009788)))) (unpack 100 0x0)))) (.cut .a 0 (unpack 100
    0x0000d600001f4e0100007a7811000007a881d090000257001175ace0100007a9819000007ab8250900053751a0053751a8e0100007af81c000007b18000d70100007b380001375a8e0100007b1823094f09a2000007b48000116219002960035659c916000007cd82209) (.cut .s 0 (unpack 100
    0x000011621901000090f81200000953800296003565901000091e81609000116219800008bd80002960035659c00008cb816092c0b0100008ae872000009648) (.cut .t 2367 (.cut .t 2194 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x0000d60001e01000089b8e000089d81809001e01000089e8e931000008a0800001f0100008a780001375a8e0100008a5822000008a8830100008aa80001f4a7e0100008a881e0950000008ab85c09) (.cut .s 0 (.cut .t 2307 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x0000d7010000907800100009068be1c0000090880301000090b801e0100009098180000090c82409) (.cut .s 0 (unpack 100 0x000d701000093e8000d70013701000093d8f000093e81d0b000d70013731a0013731a8b01a150000093e801b280e01a000117003575a00117003575ace1a000009398260b0100009378000001f4a7ea000092e8140b01000092b8) (unpack 100
    0x00001f4b01000093a80001170100009388f00009398190b0001170100009388f0000939800100009378bb260e0100009368000257010000935801e120000093681e0b0100009338000137500009298fb0100009288a90000093b8)))) (.cut .t 2355 (.cut .t 2288 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x501000093280301a4a7b0301a4a0001f400009308eb170e01a0301000092d80001f4a7e140000092e8200b01000092b80351a01e700009228110b01000092080001e0100008fe8e00009008180b) (unpack 100
    0x000d60001b01f01a0001f4a7b01000092e80301000092d8b000092e8150b0301000092d8b000092e801b180e01a0000137003b75acef00009298190b0100009278000000d75a8eb000091e8150b01000091c89f000009308ab09000d6000100008fc80001f4a7e0100008fa81e000008fd82a09330b))) (unpack 100 0x0))))) (unpack 100 0x0)))))) (.cut .t 2332 (.cut .t
    1859 (unpack 100 0x0) (.cut .s 0 (.cut .a 0 (unpack 100 0x000001175a01e01000077381500000775800256594190013621989350000078880000116001d6590100007888160000079080000177002575acefa21901000079681f09450000079b85109) (.cut .s 0 (.cut .t 2165 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x000116001d659c000087e80000001375a8e010000886815000008888219240000088c83009) (.cut .s 0 (unpack 100 0x000100009178001a4b001a00100009158bb110e01a0001f010000912801e110000091381d0b01000091080000d70100009078001a4e15000009088210b01000090588300000918821900000100008e48b00008e58150e1a000008e68219290b0100008e28)
    (unpack 100 0x000116001d65900116001d659cb0100008d08240000090d8)))) (.cut .t 2305 (.cut .t 2136 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x000001a4e7000085b80025659180000086584190001362198000087581209) (.cut .s 0 (unpack 100 0x00136219001362198b0100008c68) (.cut .s 0 (unpack 100 0x4) (.cut .t 2288 (unpack 100
    0x0001a001a4b0100008e3803001375a3001375a8b01a15000008e38210e030100008e28b00008e380001f400008e18ee250b0100008e080301a301a4ea00008df8140b0100008dd80003d70100008d480002575a8e19000008d58250b0100008d28c1000008e5800001a4e700008b58110b00256590100008b18) (unpack 100 0x0)))))) (unpack 100 0x0)))) (.cut .a 0 (.cut .s
    0 (unpack 100 0x0001f60001e0100007618e0000763818092190051a051a4e0100007688140000076a830100007708b92d0955000007718) (unpack 100 0x0002f600002b75a0002b75a8e01000074c81c0000074e828090301a01e01000074e8110000075081d09030100007568b000075780025731a0025731a8e01000075a81c0935098b0000075c8)) (.cut .s 0 (.cut .t 2273
    (.cut .t 2108 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0001f60000d701000084580001f4a7e0100008438220000084682e092193a00000848800301000084d8b000084e8001e0100008568e9250000085883109) (.cut .s 0 (.cut .t 2211 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x001b01f01b0100008e080001b01b01b01b01f31a01b01a19000008e08250e0301a4a00100008de8be140b01a0002f70100008db801e12000008dc81e0b0100008d980001f0100008d08051a4e14000008d18200b0100008ce80000117001375ace0100008af819000008b18250b) (unpack 100
    0x0000117003d70100008d48f00008d581d0e001170100008d58000257500008d38fe200b01a0001f01a0001f4a7e10000008d181c0b0100008cf80001e400008c68eb0100008c588d000008d68030100008a683001370100008a58f00008a68190e28000008a78340b))) (unpack 100
    0x0001f600001b4f01b0100008cb800017751a8abe00017751a8a01eeb01a0001e400008c68eb0100008c580001f0100008bc8000117500008ba8fe1f000008bd82b0b0100008b9887000008cc89309001f60001f01000089d8031a4e01000089b81e0000089e82a09330b2190100008938e0000008d08)))) (unpack 100 0x0)) (.cut .t 2241 (.cut .t 2078 (unpack 100 0x0)
    (.cut .a 0 (unpack 100 0x0002f60001f001175a01e0100008288180000082a82409001f01000082d8031a4e01000082b81e094f0000082e800001e0100008358e00008368501000083c8031a4e01000083a81b09370000083d84309) (.cut .s 0 (.cut .t 2185 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x00001a4e7000088d80001e0100008918e000089381809) (.cut
    .s 0 (unpack 100 0x30100008c083001f7002575a001f7002575acb1a000008c08260e30100008c0801eeb0100008be8000100008bc80005375a8e150a1a0b0100008ba803001175a01eb00008b28150b0100008b08) (unpack 100
    0x000537001175a00537001175acb01a0001f01b51aaade0001f51a7a05100008b88be170b01a000100008b580003d75a8e15000008b68210b0100008b380001e400008ab8eb0100008a9893000008bb8)))) (.cut .t 2224 (.cut .s 0 (unpack 100
    0x000137001f7000d75ac00008af81a0e00137001f7000d75ac00008af80000d75a8e240b0100008ad80001e400008ab8eb0100008a980031a031a4ea00008a18140b01000089f80001e400008838eb0100008818) (unpack 100
    0x0002f6000d70100008ad8050100008ab8b00008ac8150e050100008ab8b00008ac8000357500008aa8fe260b0100008a980001e400008a88eb0100008a68000001f4a7ea000089e8140b01000089c80001e01000087e8e00008808180bb4090100008738c7000008ae8)) (unpack 100 0x0))))) (unpack 100 0x0)))))) (unpack 100 0x0))))), ?_⟩
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_33 : Covered 5 13 ⟨⟨9,0⟩,⟨3,3⟩,⟨2,2⟩,⟨2,0⟩,⟨2,0⟩,⟨890,930⟩,⟨734,2478⟩⟩ := by
  refine ⟨(.cut .t 2205 (.cut .t 1321 (unpack 100 0x0) (.cut .a 0 (.cut .s 0 (.cut .t 1413 (.cut .s 0 (unpack 100
    0x0000177001175a00177001175ace1a0000057080001f01e0100005708110a160921901000056e84d0000057480003b7001d75a003b7001d75ace019010000576827000005788330920011659001a490004370100005828f00005838000d659200901000057b83c09) (unpack 100
    0x002000257003575a00257003575ace51a1d0000055b82909002965901000055883f0000055d800136002b65901000055d8160965000005608000001f75a0001f75a8e120000056580004770100005658fa120900116590100005638450000056980001f641901000056a8120000056e81e097309)) (unpack 100 0x0)) (.cut .t 1367 (.cut .s 0 (unpack 100
    0x030100005408b00005418419001365902000d701000054a8f9120000054b81e090002f6001765901000054b8160000054e8419000d6001770100005568f916093f09) (unpack 100
    0x00351a351a4eaa419100000052d8003b65902001765980000535800100005368b91f0900001a001a4e0100005368140000053880001d70100005388f0000539819090001f4e01000053a81109520000053b80301000053d8b000053e821918097a09)) (unpack 100 0x0))) (.cut .s 0 (.cut .t 1781 (unpack 100 0x0) (.cut .s 0 (.cut .a 0 (.cut .s 0 (unpack 100
    0x002001165901000073181200000738800035751a01e0100007398150000073b821090001f01000073f80001175a8e18000007408000d65901000073d835097c000007418) (unpack 100 0x000001a001a4e01000071c8140000071e8001e01000071e8e9300000072082190001000072a80000d75a8e150a003d701000072d80004775a8e01a1c0901000072884409870000072e8))
    (.cut .s 0 (.cut .t 2055 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0200116590001775a01e010000811815092100000813800000137001175ace010000816819000008188000d6592c0000081c83809) (.cut .s 0 (unpack 100
    0x00017701000089880017700257004975a00257004975acb1a0000089882a0e00177010000898801e120b0100008968030100008948001a4e110a160b01000089280003b731a01eb000088a8150b0100008888a4000008998000d65900001a4e7000086d8000d659180b0100008698) (unpack 100
    0x020011659200116598b0001f4b010000892800013701a8abe00013701a8a00100008908be180b01a00002b701a8eb000088e8150b01000088c80000d70100008838001a4e15000008848210b0100008818050100008658b00008668150ba8090100008598c8000008938)))) (.cut .t 2176 (.cut .t 2027 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x000001770100007ed8fe12000007ee80001d70100007f08fa120921937000007f780030100007fe8b00007ff8001e0100008008e9250000080183109) (.cut .s 0 (.cut .t 2126 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x030100008508300177004f75ac00008508160e2500000851800013701000085480001f4a7e0100008528220000085582e09) (unpack 100
    0x0001d701000087c8000011731a8bbaee001a01e7b01a0001e400008788eb010000876800001a4e7000086e8110b01000086c8640000087d80001f4b01000087f80001f75a8e0001f75a01ebb01000087d800011731a01eb000087b8150b01000087980501a501a4ea00008718140b01000086f87709))) (.cut .t 2163 (.cut .t 2108 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x2) (.cut .a 0 (unpack 100 0x00059701a01e01ae000084080301a01e0100008408110000084281d09) (.cut .s 0 (unpack 100
    0x0001b01f01b01000086d80001f01b01000086b8110000086c81d0e0001f01000086b8e000086c80001f4000086a8ee280b0100008698003001f4a7ea00008688140b01000086680001f001d75a0001d75a8e150000085f8210b01000085d8bc0000086e8) (unpack 100
    0x0001f01b0100008698001a4e001a00100008678be110b01a050100008658031a4e110a160b010000863800017701000085b80000d75a8e190000085c8250b0100008598860000086a8))))) (unpack 100 0x0))))) (unpack 100 0x0)))) (.cut .a 0 (unpack 100
    0x020002570100006f88f00006f981909002965900136002b659c933000007048000001d75a0001d75a8e01000070881c0000070a803004375a01e01000070b8150000070d821090011659001f6419895e0000071986a09) (.cut .s 0 (.cut .t 2149 (.cut .t 2003 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x000001f0100007d58ee11000007d680001e0100007d88e00007d981809001165940000007e180001f6419800007e981209) (.cut .s 0 (unpack 100 0x001f6419001f64198b0100008338) (.cut .t 2139 (.cut .s 0 (unpack 100 0x00116) (.cut .t 2130 (.cut .t 2082 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x0001f010000825800000d75a8abe1b0000082680000297001f4abe0100008268180000082882409) (.cut .s 0 (unpack 100 0x003d731a01e01a0000177004f75acefa120b01a0301000084d80001f75a8e150a1a0b01000084b8000100008438031a4e110000084481d0b0100008418) (unpack 100
    0x0004f731a004f731a8e01a004f7301000084d80001f75a8e150000084e8250b01a000137004975a00137004975ace1a0000084a8260b01000084880001f005975a0005975a8e15000008418210b01000083f8a40000084f8)))) (unpack 100 0x0))) (unpack 100 0x0))))) (unpack 100 0x0)) (.cut .t 2118 (.cut .t 1981 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x02050100007c08b00007c181509002965921000007c78000136002b659c00007ce81609) (unpack 100
    0x020000d70100008378001a4e001a01e7b01000083580001e400008338eb01000083180001f001175a01ee000082a8180b0100008288680000083887409200047751a0047751a8e01000080d81c0000080f828092d0b00296590100008098bb0000083e800136002b65900136002b659cb01000081482409))) (unpack 100 0x0)))))) (.cut .t 2096 (.cut .t 1702 (unpack 100
    0x0) (.cut .s 0 (.cut .a 0 (unpack 100 0x00001f7000d75a001f7000d75ace0100006ce824000006d0841900136592301a01e0100006de81109160954000006e0800002f600176590100006df816000006e68419000d60031a4e0100006f1811091a0943000006f384f09) (.cut .s 0 (.cut .t 1953 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x0002f60017659c00007a884190000d60029701a00297001f4abe0100007b881f0928000007ba83409) (.cut .s 0 (unpack 100 0x000d63001d75a3001d75a8b01a00001f4b7aae002f75000082d8000002f75a8ebaeb01a0501000082a80001175a8e150000082b8210b01a000257500008218fb01000082080000d701a000d701a8e01000080581c000008078280bb1090100007fb8)
    (unpack 100 0x0002f60017659002f60017659cb0100007eb8240000081c8419)))) (.cut .t 2068 (.cut .t 1931 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x000001000078d8bee000078e84191b000007968001365902001170100007a08f912000007a181e09) (.cut .s 0 (unpack 100
    0x2001b01b01b01f01b0100008138000177003d75acafe000177003d75aca01e120b01000081080004775000080f8fb01000080e80001e400008068eb0100008058800920001a001a4e0100007ea814000007ec82009250b0100007e48) (unpack 100
    0x0000100007fd80051a001f51a7bd00007fd8170e00100007fd801eeb01a0000d7500007f98fb0100007f880001d701a001d701a8e12000007f181e0b0100007ef880000007fe80001170100007d78001a4e15000007d88210b4190100007d58be0000080680013659)))) (unpack 100 0x0)))) (.cut .a 0 (unpack 100
    0x000100006a88419003b6592001765900001d75a8e0100006bb8150921093a000006bd8000100006be80001e0100006c18e00006c281809000437004975a01e0100006c3819000006c5825090000117001775ace0100006c6819000006c8821928097c000006ce88809) (.cut .s 0 (.cut .t 2043 (.cut .t 1910 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x000010000778800100007788be180000077980001e01000077d8e000077e81809000137001775ace01000077e819095d000007808000031a4e010000783811000007858219200000078c82c09) (.cut .s 0 (unpack 100
    0x030100007f380000d7001d75acafe0000d7001d75aca01e120b0100007f08000137500007ef8fb0100007ee800001f4e700007e68110b0100007e5876000007f480003b70100007cd8001a4e3100007cb81f000007ce82b0b2190100007ca8) (.cut .t 2030 (.cut .t 1982 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x0001770100007ed8fe001770100007ed80001f4a7e180b01a05004775a01eb00007ea8150b0100007e8803100007e18bb0100007e0800001f731a8e0100007c6815000007c88210b) (.cut .a 0 (unpack 100 0x050100007c0853002b75a800007c08120e21000007c18000011701a8e0100007c4815000007c682109) (.cut .s 0 (unpack 100
    0x00001b01b7f01b0100007eb80001b01f51a051a4b004775a17000007eb8230e05004775a8a000477500007e98fe1c0b0100007e880001f01a01ea00007e88140b0100007e680001f01e700007df8110b0100007de8a9000007ec8) (unpack 100
    0x000001b01b01baf01b0100007e581a0e001f0100007e58001a4e140b01a00043731a0043731a8e12000007e281e0b0100007e080001e400007d98eb0100007d8880000007e68))))) (unpack 100 0x0))))) (unpack 100 0x0)) (.cut .t 2021 (.cut .t 1884 (unpack 100 0x0) (.cut .s 0 (.cut .a 0 (unpack 100
    0x0200176598000077380004370100007768f000077781909) (unpack 100 0x0200176590100007b0812000007df8501a5001f4a7b01a00001b4f004375a0004375a8b180a1d0e0001f004375aba01e110b01a0001e400007e08eb0100007de800011701a01eb00007d88150b0100007d6800001f4e700007be8110b0100007bd8a509)) (unpack 100
    0x000001f731a001f731a8b120e001f731a01ebb0100007c680001a01e7aab0100007c3800011731a01eb00007bd8150b0100007bb867000007c88419050100007a385001a400007a38ee1b000007a484192a0b0100007a18ae000007ce8003b659000501a4e7000075e841914000007638003b659270b))) (unpack 100 0x0)))))) (unpack 100 0x0))))) (unpack 100 0x0)), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_34 : Covered 5 13 ⟨⟨9,0⟩,⟨3,3⟩,⟨2,2⟩,⟨2,0⟩,⟨2,0⟩,⟨853,930⟩,⟨734,2478⟩⟩ :=
  bisect .s 889 node_13_32 node_13_33

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_35 : Covered 5 13 ⟨⟨8,8⟩,⟨3,3⟩,⟨2,2⟩,⟨2,0⟩,⟨2,0⟩,⟨853,930⟩,⟨734,2478⟩⟩ := by
  refine ⟨(unpack 100 0x011000033680111000d601100003568b90000d70100003578f000035882191c0932091100003508410946094b0000035985709), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_36 : Covered 5 13 ⟨⟨8,0⟩,⟨3,3⟩,⟨2,2⟩,⟨2,0⟩,⟨2,0⟩,⟨853,930⟩,⟨734,2478⟩⟩ :=
  bisect .a 8 node_13_35 branch_13_34

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_37 : Covered 5 13 ⟨⟨9,0⟩,⟨3,3⟩,⟨2,2⟩,⟨2,0⟩,⟨2,0⟩,⟨931,974⟩,⟨734,2478⟩⟩ := by
  refine ⟨(.cut .t 1990 (.cut .t 1243 (unpack 100 0x0) (.cut .a 0 (.cut .s 0 (.cut .t 1321 (.cut .s 0 (unpack 100
    0x0000137500005168003b70043701a0043701a8e001375a190000051882909000d65901000051584d0000051980200001f4e01000051c8110000051d81d09301000051f8b9010000519839000005208450904001f659019010000520815000005268000d6219010000526812093709) (unpack 100
    0x00051a002b6590100005008150000050382192400000506800001f51a051a4eda001a494190100005068230000050b82f0900003560017701000050d8f901000050a8200000050e80192f00000510800001f7500005118301a301a4e010000513814090100005108310000051583d097c09)) (unpack 100 0x0)) (.cut .t 1279 (.cut .s 0 (unpack 100
    0x0301a00176590100004ed815000004ef800100004f08b90000d6003b6590100004f2816000004f580001370100004f68f00004f7819093f0900025600116590100004f8816000004fa80001e0100004fb8e00004fc8180900001a4e7a2190100004fb817095909) (unpack 100
    0x0000d60029659c00004de82190002b70100004e0841912000004e180000d70100004e28f00004e3819093b0900001f4e0100004e58001365918000004e680003570100004e88f00004e98190902001d70100004eb8f912000004ec81e096309)) (unpack 100 0x0))) (.cut .s 0 (.cut .t 1635 (unpack 100 0x0) (.cut .s 0 (.cut .a 0 (unpack 100
    0x000001a0001f4a7ed00006888001e0100006888e9010000686831000006898000d65902001f31a031a4e010000690817091c000006928001e0100006968e938098000000697804001f6590001e0100006a08e00006a181809000d62190100006a1812093a000006a784609) (.cut .s 0 (.cut .t 1864 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x04001f6598000075180001e0100007558e0000756818090000d62198000075d81209) (.cut .s 0 (unpack 100 0x000d6219000d62198b01000079a8) (unpack 100
    0x04001f65901000078d812000007ba80002b701a002b70001f4b7aee001175a002b70001175a0001175a8e12000007be8220b01a0000d7002975a01ef00007bb8190b0100007b980001f001375a01ee00007b38180b0100007b1800043731a01eb000079b8150b0100007998b8000007bf8c409)))) (.cut .t 1968 (.cut .t 1844 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x000351a4e70000736800001d7000d75ace01a120a1709000d659330000073d8020013701a01e010000741815091a0000074380001f01e0100007488110000074981d094709) (.cut .s 0 (.cut .s 0 (unpack 100
    0x05002f75a5002f75a8b120e5002f75a01ebb0100007ae80001e4a7b0100007ab800029751a01eb00007a58150b0100007a38005001f4a7ea000078d8140b01000078b8) (unpack 100
    0x0230100007a8830100007a88be30100007a88001a4e110b01a03002975a3002975a8e120a170b0100007a4800047701a0047701a8e120000079e81e0b01000079c8810920001f70100007858f0000786819091e0b01000077f8b2000007a98)) (.cut .t 1955 (.cut .t 1910 (unpack 100 0x0) (.cut .s 0 (unpack 100 0x000d6) (.cut .a 0 (unpack 100
    0x0000477004375acef0000778805002b75a01e0100007798150000077b82109) (.cut .s 0 (unpack 100 0x00047701000079d8004770001a4b7000079d8150e0047701000079d80001f4a7e180b01a0301a3001f4a7ed000079a8170b010000798805000d75a5000d75a8e120000079281e0b0100007908980000079e8) (unpack 100
    0x0001f01b01000079b800043731a0043731a8b120000079b81e0e01000079980301a301a4eaadb0100007988000177002575a01ef00007988190b0100007968000035731a8eb00007908150b01000078e8a00000079c8))))) (unpack 100 0x0))))) (unpack 100 0x0)))) (.cut .a 0 (unpack 100
    0x00001e0100006658e00006668002b65921900025701000066e8f000066f800100006708b941929094f00000674800035600100006788b900017701000067d8f000067e819090004f7001175a01e01000067e819000006808501a5001f4a7e010000683817094009730000068587f09) (.cut .s 0 (.cut .t 1943 (.cut .t 1822 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x000356031a031a4e010000722814091d00000724803000d75a3000d75a8e01000072881c0000072a82809000047701a0047701a8e01000072a81c0000072c8001f01a0001f4a7e01000073081a09460000073285209) (.cut .s 0 (.cut .t 1899 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x0025701a0025701a8e0025701a01ebb010000795800351a4e700007938110b0100007918000000d75a8eb000078b8150b01000078980001f001175a01e010000773818000007758240b) (unpack 100 0x000035731a0035731a8b120e0035731a01ebb01000078e80501a01e7aab01000078b800031a4e700007858110b01000078386300000790800301000076d8bee000076e8180b)))
    (.cut .s 0 (unpack 100 0x00001000078d8be001000078d80001f4a7e140b01a0000d701a000d701a8e120000078a81e0b01000078880001f0100007828001a4e14000007838200b01000078080001f001175a0001175a8e150000076c8210b01000076a8b20000078e8) (unpack 100
    0x000356301a301a4b001f75a0001f75a8e0001f75a01ebb01a0301a3001f4a7ed00007848170b01000078280051a051a4ea000077c8140b01000077a872090035600001f7002f75ace01000076381900000765825092e0b01000075e8b7000007888))))) (unpack 100 0x0)) (.cut .t 1920 (.cut .t 1802 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x00301000070c8001a4e110000070d8002b65921927000007158000351a4e010000716811000007188000137001175a00137001175ace0100007188240000071a83009419540000071e86009) (.cut .s 0 (.cut .t 1878 (unpack 100 0x0) (.cut .s 0 (unpack 100 0x4) (.cut .a 0 (unpack 100 0x00531a4e70000758803001775a01e0100007598150000075b82109)
    (.cut .s 0 (unpack 100 0x0301a301a4b01a05002b75a8abe001a0002b75000077a8fe150b0100007798000477500007788fb010000777803100007718bb01000077086f0000077d8) (unpack 100 0x0002b701a002b70001b4f01baa110e002b7001f4a01eeb01000077880000d7500007768fb0100007758051000076f8bb01000076e8690000077a8))))) (.cut .t 1910 (.cut
    .t 1865 (unpack 100 0x0) (.cut .s 0 (unpack 100 0x2) (unpack 100
    0x00301000076d830001b01b01b01bdf01b01a160000076d8220e3001f01a7000076d801e140b01a05100007698bb010000768803001375a3001375a8e120000076281e0b01000076088f0000076e8002b659a200000770800301000074b83002f701a8000074b8120e210000074c8002b659340000074e8400b))) (unpack 100 0x0))))) (unpack 100 0x0)))))) (.cut .t 1895
    (.cut .t 1574 (unpack 100 0x0) (.cut .s 0 (.cut .a 0 (.cut .s 0 (unpack 100 0x00002560011659010000656816000006598000297001f75a01e01000065b8190000065d8250900002975a0002975a8e120a21901000065c8240973000006608) (unpack 100
    0x000001370100006458f00006468001765901000064382a00000647800001f4e0100006488110000064981d090000d6003b65901000064d8160000065080003b75a0003b75a8e01000065381c0942099d000006558)) (.cut .s 0 (.cut .t 1785 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x000256001165930100007008b919000007018000003575a0003575a8e01000070181c0000070382192b0000070783709) (.cut .s 0 (unpack 100 0x00029731a001375a0001375a8e0001375a01ebb01a0001e4000075f8eb01000075e80531a01e700007588110b01000075686200000763821900001a4e700007418219140b01000073f8) (unpack 100
    0x000256001165900049701a8e0049701a01ebb01000075e8000002575a8ebaeb01000075b80001a001a4ea00007568140b01000075485e090025600116590001a0001f4a7e01000073e8170000074082309330b0100007378af000007608)))) (.cut .t 1878 (.cut .t 1763 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x00002570100006e58002570100006e58fe20000006e6800176593001d75a3001d75a8e0100006e981c0953000006eb80000d6003b659001a0001f4a7e0100006f68170927000006f883309) (.cut .s 0 (unpack 100
    0x0000d6003b659c000075080000d6003b659c00007308160b0001f01b01aae001f01a0001f4a7e100b01000075480000d7004f75a01efa120b010000751800002f701a8eb000074b8150b0100007498030100007358b00007368150b870901000072b8) (.cut .t 1864 (.cut .t 1824 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x0000d7002975a000d7002975ace1a000007228001765900001a4e0100007268110000072881d09) (.cut .s 0 (unpack 100 0x00001d75a8e0001d75a01ebb01000074680301a3001f4a7eda100b010000743800011701a0011701a8e120000073e81e0b01000073c8) (unpack 100
    0x00001b01b7f01b01a00001b4f01baade0001f4a01eab01000074080001175000073e8fb01000073d80001d7000d75a01ef00007388190b0100007368770000074280017659)))) (unpack 100 0x0))))) (unpack 100 0x0)))) (.cut .a 0 (unpack 100
    0x0000d600296592190000d701a000d7001f4abe01000062e81f00000630841930100006338b93b094e0000063480030100006378b0000638800136590000d701000063d8f000063e819092001e0100006418e911094e0000064285a09) (.cut .s 0 (.cut .t 1854 (.cut .t 1747 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x0000100006d5800100006d58be18000006d6800136590531a4e0100006db8110940000006dd802501a5001f4a7e0100006e0817091c000006e282809) (.cut .s 0 (unpack 100 0x200011701a8e0011701a00117001f4abe150b01000073c800035751a01ebaeb01000073980001f7500007338fb0100007328630920001000071d8b000071e815091a0b01000071a8) (.cut .t 1848
    (.cut .t 1807 (unpack 100 0x0) (.cut .s 0 (unpack 100 0x0001d7000d75ace001d7000d75a01efb010000736800501a4e7aab01000073380003d75000072e8fb01000072d8030100007178b00007188150b) (unpack 100
    0x0000043701a8e0043701a01ebb01a0005375000072d8fb01000072c80001e400007268eb01000072585000000730800136596300000733800501a501a4eaa001365914000007138200b))) (unpack 100 0x0))))) (unpack 100 0x0)) (.cut .t 1835 (.cut .t 1728 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x0000d60029659219f00006c88000501a4e0100006c9811000006cb8419001f70100006cf8f931000006d083d09) (.cut .s 0 (.cut .t 1796 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0005001775a8eba4191100000708800043701a0043701a8e01000070a81c0000070c82809) (unpack 100
    0x000001370001f4b7aee0013701a01ebb0100007238000297500007218fb01000072080001f001375a01ee000071b8180b010000719869000007258419780000072780001b4f01b31a000d75a0000d75a8e0000d75a01ebb01a0001f01a01eaadb010000726800001f4e700007208110b01000071f86609))) (unpack 100
    0x0000d60029659219000d60029659219fb0100006fb82a000007218)))) (unpack 100 0x0)))))) (unpack 100 0x0))))) (unpack 100 0x0)), ?_⟩
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_38 : Covered 5 13 ⟨⟨9,0⟩,⟨3,3⟩,⟨2,2⟩,⟨2,0⟩,⟨2,0⟩,⟨975,1023⟩,⟨734,2478⟩⟩ := by
  refine ⟨(.cut .t 1814 (.cut .t 1170 (unpack 100 0x0) (.cut .a 0 (.cut .s 0 (.cut .t 1241 (.cut .s 0 (.cut .s 0 (unpack 100 0x003100004d180002970100004d28f00004d381909001f01e01a0100004d3814090100004d084a000004d58001362190001f4e0100004d8811090100004d582709) (unpack 100
    0x000001f4e000d75ae00004c8800001f4e0100004c88110a1609001170100004cb8f90100004c684d000004cc802001d659000d6590100004cb819000004d182509)) (unpack 100
    0x0000136000d70100004b88f900256590100004b6827000004b9803001375a8a219001d70100004bd8f90100004b98290960000004be80003d6001a49002f6590100004be81c000004c380000137001775aca4192190100004c381f000004c782b095709)) (unpack 100 0x0)) (.cut .t 1205 (.cut .s 0 (unpack 100
    0x000116219800004a6800136590050100004a88b00004a9821918000004ab80004370100004ac8f00004ad8190941090350001f4e7a00356590100004ad81b000004af830100004af8b934000004b080000d64190100004b0812000004b48001765925096909) (unpack 100
    0x0430100004958b9e0000496802002b65980000498812090030100004988b0000499800100004998b9419250000049b83109000256000d659c000049e800100004a08b900001d60001f4e01aa90100004a081b000004a280001f4e0100004a3811093c000004a4848096f09)) (unpack 100 0x0))) (.cut .s 0 (.cut .t 1516 (unpack 100 0x0) (.cut .s 0 (.cut .a 0 (.cut
    .s 0 (unpack 100 0x00000001f01a7eaa501a5001f4a7e010000619817090100006168320000061b8001f01a01e01000061b81409560000061d800013621901000061d8120000062380011701a00117001f4abe01000062381f094109a7000006258) (unpack 100
    0x0000001f4e010000607811000006088301a3001f4a7e01000060981709380000060b8001000060e8b92001d659000d659f962000006168)) (.cut .s 0 (.cut .t 1709 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x00351a400006af80003b701a003b701a8e0100006b081c000006b2828090029731a0029731a8e0100006b281c095a000006b48000136219001e0100006bd8e918000006be82409) (.cut .s 0 (unpack 100
    0x00136219001362198b0001b01f01b000d75a110e0000d75a0000d75a8e120b01000071480001a01e7aab010000711800043701a0043701a8e120000070c81e0b01000070a80001a0001f4a7e0100006f6817000006f88230b9f090100006ee8) (.cut .t 1803 (.cut .t 1766 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x000013731a8eb00006e88030100006ea8b00006eb815090003d70100006ec8f00006ed81909) (.cut .s 0 (unpack 100 0x001000070a800001b4f01b001d75a110000070a81d0e0001f001d75ab000070a80001d75a8e1f0b01a00002b7001175acefa120b010000706803100007018bb0100007008) (.cut .s 0 (unpack 100
    0x0001d7002b75a001d7002b75ace001d7002b75a001d7002b75ace1a0b01a05100007068bb01000070580001e400006ff8eb0100006fe86c000007098) (unpack 100 0x05010000705850017701a800007058120e501000070580001f4a7e140b01a000357500007028fb010000701800013701a0013701a8e12000006fc81e0b0100006fa883000007068))))) (unpack 100 0x0)))))
    (.cut .t 1796 (.cut .t 1689 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x00501a501a4e001175a110000069c80001f01e01000069e8110000069f81d09301a301a4e0100006a28140956000006a4802001d659000d659f00006ae81909) (.cut .s 0 (unpack 100 0x2001d6592001d6598b000d6590100006db8) (.cut .t 1785 (.cut .s 0 (unpack 100
    0x0025701a0025701a8e0025701a00257001f4abe150b01a000297500006f68fb0100006f580001f01a01ea00006f08140b0100006ee803001d75a3001d75a8e12000006dc81e0b0100006da8) (.cut .t 1781 (.cut .t 1745 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x00001f01a7ea00006d380001f01e0100006d6811000006d781d09) (unpack 100
    0x000001f4b01aae001a01e7b01a0001f003d75a0003d75a8e150a1a0b0100006ec803100006e78bb0100006e6858000006f08001b01f01b51a01a001a4e3100006f2800031a4e7aab003b7500006f1801b0100006f080001d701a001d701a8e12000006ea81e0b0100006e887309))) (unpack 100 0x0))) (unpack 100 0x0))))) (unpack 100 0x0)))) (.cut .a 0 (.cut .s 0
    (unpack 100 0x00003d6031a031a4e0100005fb814091d000005fd8002f6590000177001d75a00177001d75ace01000060182400000603841933000006058219420976000006078) (unpack 100 0x00013600001f4e0100005ef811000005f081d0900256590001f01e0100005f3811000005f482195001175a5001175a8e0100005f681c09400971000005f88)) (.cut .s 0 (.cut .t
    1775 (.cut .t 1674 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0003d60301000068d8bae9002f6591c00000692800001e0100006958e000069684192191e0000069a82a09) (.cut .s 0 (unpack 100
    0x000001b01f01bae01b0100006e88000257500006e68fb0100006e5800301a4e700006e08110b0100006de854000006e9841963000006eb82190002f700003d75a8eb00006cd84191c000006ce82192b0b0100006cb8) (unpack 100
    0x00003d60001f4b01e31a031a4b01a000137500006de8fb0100006dd80001a0001f4a7ed00006d88170b0100006d6856095f000006e180003d600437004975a00437004975ace0100006c3824092d000006c58390b002f6590100006c08b9000006e68)))) (unpack 100 0x0)) (.cut .t 1755 (.cut .t 1657 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x000136001000067e8b9002565919000006808000000d731a8e010000681815000006838219001a0001f4a7e010000686817093f0000068884b09) (.cut .s 0 (.cut .t 1719 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x00501a4a219a00006bb800001f4e0100006bd811000006be81d09) (unpack 100
    0x000001f4b31a031a4e004f75a03004f75a3004f75a8e12000006d581e0b01a0001e400006d28eb0100006d180003d7500006cc8fb0100006cb871000006d6821980000006d78001d701a01e01a0001e4a7b01a0001f01a01eaadb0100006d680001f01e700006d18110b0100006d085209))) (unpack 100
    0x00013600001f7000d75ace001f7000d75a001f7000d75ace1a0b002f75a0002f75a8b0100006cd8000177500006c78fb0100006c6863000006d086f090025659001360002f7002975a002f7002975ace0100006b3824000006b5830090025659400b0100006af8cd000006d28)))) (unpack 100 0x0)))))) (.cut .t 1736 (.cut .t 1461 (unpack 100 0x0) (.cut .s 0 (.cut
    .a 0 (unpack 100 0x0000116219800005d3800136590001f7004775a001f7004775ace0100005d6824000005d88219002b70100005dd8f9440961000005de80000001f01e002b75aea00356590100005dd822000005e18001e0100005e18e93e000005e283000d64190100005e3812000005e880017659250973000005e987f09) (.cut .s 0 (.cut .t 1640 (unpack 100 0x0) (.cut
    .a 0 (unpack 100 0x00003d7002f75a003d7002f75ace1a0000066a80035659019300000066e80000d64190017659f000067881909) (.cut .s 0 (unpack 100 0x000d6419000d64198b00176590100006a58) (.cut .t 1727 (.cut .t 1693 (unpack 100 0x0) (unpack 100
    0x0351a351a4e351a01e7b01a0001e400006b78eb0100006b680001f01e700006b18110b0100006b084f000006ba80035659501a50001f4e7aab01a0001d7500006bc8fb0100006bb8000117500006b68fb0100006b5849090001f01e01aa000069f8003565900001f4e0100006a2811000006a381d093c0b)) (unpack 100 0x0))))) (.cut .t 1720 (.cut .t 1624 (unpack 100
    0x0) (.cut .a 0 (unpack 100 0x0001162190013659f000066080050100006608b00006618219002f70100006688f9290000066983509) (.cut .s 0 (.cut .t 1684 (unpack 100 0x0) (.cut .s 0 (unpack 100 0x0001a4e001a0001f4a7edb001175a0001175a8b0100006b580001f31a01ea00006b08140b0100006ae80001f31a031a4e01000069c8170000069e8230b)
    (unpack 100 0x0001b01f01b01e01a0001e4a7b31a5100006ae805100006ae8bb0100006ad80301a3001f4a7ed00006a88170b0100006a6862000006b18219000004775a8eb00006968219180b))) (unpack 100 0x0000116219001162198b01000068b81c000006ab800136592f000006b08)))) (unpack 100 0x0)))) (.cut .a 0 (.cut .s 0 (unpack 100
    0x0000256000d659c00005c68000100005c88b00005c9815090001d6001f01e0100005cd811090100005ca824000005ce8031a031a4e0100005ce8140948097b000005d08) (unpack 100 0x040001770100005b88f00005b9819092002b6598900100005be80001a001a4e0100005be814000005c08200941932095e000005c18)) (.cut .s 0 (.cut .t 1702 (.cut .t 1610 (unpack
    100 0x0) (.cut .a 0 (unpack 100 0x000256000d659001e0100006508e91c0000065180001d6030100006558b0000656815090001f4e01000065781109330000065883f09) (.cut .s 0 (.cut .t 1669 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0001d600100006878b9120000068880003d701000068a8f000068b81909) (unpack 100
    0x0001d60001775a0001775a8e0001775a01ebb01a00001f4e700006a08110b01000069f80001170100006998f000069a8190b5e09010000696871000006a380000d701a8e000d701a000d701a8e120b0100006a48000001775a8ebaeb01a0001f31a031a4ed000069e8170b01000069c86309))) (unpack 100
    0x0000256000d65901000068e8160000069a8000256000d659c00006808160b0001e4b01000069d80501a501a4eaadb01000069a80001e400006968eb01000069580501a01e0100006838110000068581d0b650901000067d8af0000069e8)))) (unpack 100 0x0)) (.cut .t 1685 (.cut .t 1592 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x04000d701000063d8f9120000063e802002b65980000641812090050100006438b00006448000137000d75a00137000d75ace01000064482400000646830094194c0000064885809) (.cut .s 0 (unpack 100
    0x03001a001b01b01f01b0001f4b7a160e001a01e7b01a0001375000068d8fb01000068c8450000069080001e400006878eb301a301a4b01a01b01000068e800100006888bb2709010000686896000006918419030001f01a7ea0000676830100006768b921000006778419300b0100006748) (unpack 100
    0x040001a4e0001a4e7b01a00001f4e7aab01000068580004f7500006808fb01000067f84409400025701000066e8f000066f819091e0b01000066887500000688802002b6592002b6598b01000067081c0000068d82809)))) (unpack 100 0x0)))))) (unpack 100 0x0))))) (unpack 100 0x0)), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_39 : Covered 5 13 ⟨⟨9,0⟩,⟨3,3⟩,⟨2,2⟩,⟨2,0⟩,⟨2,0⟩,⟨931,1023⟩,⟨734,2478⟩⟩ :=
  bisect .s 974 node_13_37 node_13_38

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_40 : Covered 5 13 ⟨⟨8,8⟩,⟨3,3⟩,⟨2,2⟩,⟨2,0⟩,⟨2,0⟩,⟨931,1023⟩,⟨734,2478⟩⟩ := by
  refine ⟨(unpack 100 0x01100002f8801100003168b9), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_41 : Covered 5 13 ⟨⟨8,0⟩,⟨3,3⟩,⟨2,2⟩,⟨2,0⟩,⟨2,0⟩,⟨931,1023⟩,⟨734,2478⟩⟩ :=
  bisect .a 8 node_13_40 branch_13_39

set_option maxHeartbeats 600000 in
private theorem branch_13_42 : Covered 5 13 ⟨⟨8,0⟩,⟨3,3⟩,⟨2,2⟩,⟨2,0⟩,⟨2,0⟩,⟨853,1023⟩,⟨734,2478⟩⟩ :=
  bisect .s 930 branch_13_36 branch_13_41

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_43 : Covered 5 13 ⟨⟨8,0⟩,⟨3,3⟩,⟨2,2⟩,⟨2,0⟩,⟨2,0⟩,⟨853,1023⟩,⟨324,733⟩⟩ := by
  refine ⟨(unpack 100 0x1), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_44 : Covered 5 13 ⟨⟨8,0⟩,⟨3,3⟩,⟨2,2⟩,⟨2,0⟩,⟨2,0⟩,⟨853,1023⟩,⟨324,2478⟩⟩ :=
  bisect .t 733 node_13_43 branch_13_42

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_45 : Covered 5 13 ⟨⟨8,0⟩,⟨3,3⟩,⟨2,2⟩,⟨2,0⟩,⟨2,0⟩,⟨853,1023⟩,⟨2479,80101⟩⟩ := by
  refine ⟨(unpack 100 0x0), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_46 : Covered 5 13 ⟨⟨8,0⟩,⟨3,3⟩,⟨2,2⟩,⟨2,0⟩,⟨2,0⟩,⟨853,1023⟩,⟨324,80101⟩⟩ :=
  bisect .t 2478 branch_13_44 node_13_45

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_47 : Covered 5 13 ⟨⟨9,0⟩,⟨3,3⟩,⟨2,2⟩,⟨2,0⟩,⟨2,0⟩,⟨1024,1077⟩,⟨642,1667⟩⟩ := by
  refine ⟨(.cut .t 1107 (unpack 100 0x0) (.cut .a 0 (.cut .s 0 (.cut .t 1171 (.cut .s 0 (unpack 100 0x0000d6419002b701000048580191209010000481828000004868020035659001000048a8b901000048781f0000048b82b0900011621901901000048b8150000048e80001d75000048f8001a49001765901000048e826094b09) (.cut .s 0 (unpack 100
    0x00000d75000047b800137001f701000047c8f000047d81d09002f65901000047a8410000047e8020011659003d70100004818f901000047e8230000048282f09) (unpack 100 0x00001f650100004748b901000047181c0000047580001e4a301a01a7901000047581a09460000047880000001f4e7aa921901000047881a0000047b82609))) (unpack 100 0x0)) (.cut .t 1137
    (.cut .s 0 (.cut .s 0 (unpack 100 0x000116002565901000046a8160000046d80003b641901000046d8120000046f81e09001170001f4e01aa00004708001170100004708f921901000046e83609) (unpack 100
    0x0050100004628b00004638219180000046580002970100004658f000046681909000137001d6419010000466812000004688001370100004688f9330000046983f09)) (.cut .s 0 (unpack 100
    0x0003b70035701000045b8f000045c80013659240000045d80000d7301000045d8b000045e8000d701000045e8f92a0000045f836090001f01e000d75a01000045e82191b000004608000d6592e09) (unpack 100 0x0241900256001d659c91200000457800002b70100004578f000045880025700100004588b000045981909002570100004598f9470000045a85309))) (unpack 100
    0x0))) (.cut .s 0 (.cut .t 1410 (unpack 100 0x0) (.cut .s 0 (.cut .a 0 (.cut .s 0 (unpack 100 0x00001162190190100005a9815000005ae803002b7003575a002b7003575ace1a000005b0830100005b08b90100005ae83d000005b180017659500975000005b58) (unpack 100
    0x00000d64198000059e800501a5001f4a7ed00005a080001f4e0100005a08110901000059e836000005a1842090200356590100005a3812000005a68001f01e0100005a88110933098f000005a98)) (.cut .s 0 (.cut .t 1579 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x000116219019b0000630800001370100006308fa0003b731a003b731a8e01000063381c00000635828090017659450000063885109) (.cut .s 0 (.cut .t 1632 (unpack 100 0x0) (.cut .s 0 (unpack 100 0x00176) (.cut .a 0 (unpack 100 0x0001f01a01e51ad000066380001f31a031a4e0100006648170000066682309) (unpack 100
    0x0001b01b01f01b000d75a01e01b00301a4e7baa01000067980001e400006798eb010000678805100006738bb0100006728610000067d8000117001775a00117001775acb01a0000d75000067c8fb01000067b800100006768bb01000067584f0000067f85b09)))) (unpack 100
    0x000011621901000066d812000006788301a3001b01f01baade01a00001f4e7aab01a00031a4e7aab01a000297500006728fb01000067184f090001162198000065e8050100006608b0000661815092b0b01000065b8aa0000067b8)))) (.cut .t 1652 (.cut .t 1561 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x0000d64190001f01e01000061e8110000061f830100006208b92a0936000006218020035659001f70100006298f9190000062a82509) (.cut .s 0 (unpack 100
    0x020035659010000664812000006708020035659800006568120b001f01b51a051a4e002975a05002975a5002975a8e120000067381e0b00177500006718000177500006718fb010000670800001f4e7000066b8110b01000066a800011701a01e0100006598150000065b8210ba6090100006538) (.cut .t 1642 (.cut .t 1609 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x00001b4f01b51a051a4e01b01a03100006658bb01000066480001d75000065f8fb01000065e84b000006688003d7002f75a003d7002f75ace003d7002f75a01efb01a0001f51a051a4eda100b010000666805100006618bb01000066086309001000064e80001e0100006508e000065181809270b) (unpack 100 0x000d6419000d64198b))) (unpack 100 0x0))))) (unpack 100
    0x0)))) (.cut .a 0 (.cut .s 0 (unpack 100 0x00301000058f8b000059080001e0100005918e000059281809002f65920011659301000059a8b91509510000059b8) (unpack 100
    0x0001f600100005868b90002f701a002f7001f4abe01000058681f0000058880001170100005898f000058a81909480900049731a0049731a8e01000058b81c0000058d80001f01e01000058d8110000058e81d092194c09ae000005908)) (.cut .s 0 (.cut .t 1634 (.cut .t 1547 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x0000025701a8eb000060d80001f51a051a4e01000060e8170000061082309002f65943000006138020011659001f01e010000619811091d0000061a82909) (.cut .s 0 (unpack 100
    0x20011659200116598b0001b4f001f4b51a051a4e051a01e7b01a0001f001d75a0001d75a8e150a1a0b01000065e803100006598bb01000065880001e0100006488e00006498180b7d090100006418) (.cut .t 1626 (.cut .t 1593 (unpack 100 0x0) (.cut .s 0 (unpack 100 0x002f6) (.cut .a 0 (unpack 100
    0x00001f701a8eb000063b80000d701000063d8f000063e81909) (unpack 100 0x0003b701a003b701a8e000d75a003b70000d75a0000d75a8e12000006538220b01000065180001f01e700006518110b01000065080001f01e7000064c8110b01000064b88700000654803010000655830100006558bb0003b75a8b0100006538001000064e8bb01000064d8430000065684f09))))
    (unpack 100 0x0))))) (unpack 100 0x0)) (.cut .t 1619 (.cut .t 1533 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0001f6004970100006008f9160000060180000177001d75a01e0100006018190000060380001f4e010000605811093a00000606846090000100006078b00006088050100006088b000060981509219310000060c83d09) (.cut .s 0 (.cut .t 1589
    (unpack 100 0x0) (.cut .a 0 (unpack 100 0x00004375a3002f75a3002f75a8e004375a190925000006388219) (unpack 100
    0x050049701a004970001f4e7aeb01a0001e4000064c8eb01000064b8350000064f8000137500006468fb5004975a5004975a8e5004975a01ebb01a0001f01e7aab01000064d8000025701a8e001375a120000064881e0b5a090100006458ba000006508219))) (.cut .s 0 (.cut .t 1613 (.cut .t 1582 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x00000d701a8eb000063080003b731a01e0100006338150000063582109) (unpack 100 0x000025701a8e0025701a00257001f4abe150b001375a0001375a8b0100006458000117500006408fb01000063f85a0000064880017701a00177001b01b01f01bda140e01a00001f4e7aab01a0001e400006498eb01a0000d751a01eb00006458150b01000064386809))) (unpack 100 0x0))
    (unpack 100 0x0001f60001f4b01e001375a0001375a8b01a0000d751a000d751a8e120a170b0100006438031000063f8bb01000063e85a09001f60001e01000062e8e000062f81809210b010000629892000006478))))) (unpack 100 0x0)))))) (.cut .t 1601 (.cut .t 1364 (unpack 100 0x0) (.cut .s 0 (.cut .a 0 (.cut .s 0 (unpack 100
    0x000011600256590100005768160000057980003b641901000057a8120000057e81e090001f01e7a001170100005808f921901000057e8280970000005818) (unpack 100 0x00501000056a8b000056b8219000176002965901000056e81600000570822090001d641901000057181200000573830100005758b92b096d000005768)) (.cut .s 0 (.cut .t 1519 (unpack 100 0x0)
    (.cut .a 0 (unpack 100 0x0001160025659003b64198916000005f780050100005f78b00005f883001f01a01e0100005f9814000005fb820092193c000005fc84809) (.cut .s 0 (.cut .t 1572 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0001e001175ab000062680001770100006278f000062881909219) (unpack 100
    0x0000d7003575a01a000d70035701a00357001f4abe150000063d8250b01a0001f701a01ebaeb01a000437500006368fb0100006358690000063e800011731a0011731a8e0011731a01ebb01a0003575000063d8fb01000063c803002f75a3002f75a8e120000063881e0b0100006368690000064087509219))) (unpack 100
    0x0000116002565901000062b80001160025659c000061e8160b01000061c83a000006368003b6419003b64198b01000062081c09660000063c8)))) (.cut .t 1585 (.cut .t 1504 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x00001e400005e18219001760029659c91f000005e880001d641900100005ec8b915000005ed82109) (.cut .s 0 (unpack 100
    0x0001d64190100006248120000062e800137000d75a00137000d75acb01a01b01000062e80003d7500006298fb010000628845090001d6419800006188000100006188b0000619815092b0b0100006158) (unpack 100
    0x0000001f4b01e004775a0004775a8b01a03100006218bb01000062080001a0001f4a7ed000061d8170b01000061b85a000006248219000025701a8eb000060d8219180b01000060b88f00000628800176002965901000062080001760029659c00006148160b01000061183a09d90000062b8)))) (unpack 100 0x0)))) (.cut .a 0 (unpack 100
    0x0241900256001d659c90003570100005598f000055a800013701000055c8f000055d819090001f4e01000055d811094b09610000055e80001000056080013659030100005628b00005638000100005648b0000565815092e090004770100005658f00005668219000d65923096b0000056a87709) (.cut .s 0 (.cut .t 1571 (.cut .t 1491 (unpack 100 0x0) (.cut .a 0
    (unpack 100 0x005001d75a5001d75a8e12000005d58001365900297001f7004775a001f7004775ace0100005d6824000005d88002970100005d88f945096e000005d9800031a031a4e0100005d9814000005db8219000d6592a000005e083609) (.cut .s 0 (unpack 100
    0x000001f4b01aae001f01a0001f4a7e100b01a0501a5001f4a7eda100b01a0001e400006168eb0100006158550000061d821900100006068219eb000d6590100006058) (.cut .t 1564 (.cut .t 1534 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x00001f01b7e01b01000061880001e4a7b010000616803100006128bb0100006118410000061980001f4b01e51a051a4b01a0001e400006198eb01000061880001f000d75a0000d75a8e15000006158210b01000061385f090001770100006028f000060380001f01e0100006058110000060681d093a0b) (unpack 100
    0x00001e4b01000061580000d75a8b010000613801b01000060e832000006168001365903000d75a3000d75a8e120000060080013659250b))) (unpack 100 0x0))))) (unpack 100 0x0)) (.cut .t 1555 (.cut .t 1478 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x0241900256001d659c912000005cb800001f01e0100005cd811000005ce8002570100005d08f9002570100005d08f93f000005d184b09) (.cut .s 0 (.cut .t 1526 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x005001175a8eb00005f88000100005fa8b00005fb815090031a031a4e0100005fb814000005fd82009) (.cut .s 0 (unpack 100
    0x0013731a0013731a8e0013731a01ebb01a00100006108bb01000060f8031000060b8bb01000060a8) (unpack 100 0x00001e4b01000060d80001e4a7b01000060b803100006078bb01000060683b0000060e8000001b4f001f4bde001f01e7b0100006108051a4b01000060e80001e4000060a8eb01000060984d0000061185909)))) (unpack 100
    0x0024190100005fe8e0000609800256001d6590100006028160902419400005f38000256001d659c00005f681609280b0100005f08680000060d8)))) (unpack 100 0x0)))))) (unpack 100 0x0))))), ?_⟩
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_48 : Covered 5 13 ⟨⟨9,0⟩,⟨3,3⟩,⟨2,2⟩,⟨2,0⟩,⟨2,0⟩,⟨1078,1136⟩,⟨642,1667⟩⟩ := by
  refine ⟨(.cut .t 1542 (.cut .t 1051 (unpack 100 0x1) (.cut .a 0 (.cut .s 0 (.cut .t 1107 (.cut .s 0 (unpack 100 0x0051a051a49003d62198901000044581e00000448800001775000044980301000044a8b000044b81509000d6590100004488390000044d84509020011659001f60029701a01ab9120901000044c828000004508051a051a49000d65901000045081b095309)
    (unpack 100 0x01100004398011000043e8b9011000044180100116591100004418120000044581e092d09)) (unpack 100 0x0)) (unpack 100 0x01100004368)) (.cut .s 0 (.cut .t 1318 (unpack 100 0x0) (.cut .s 0 (.cut .a 0 (.cut .s 0 (unpack 100
    0x00200116590100005488120000054b80001f6501000054d8b901000054a81c0000054e828090001a4a001a49000d65901000054e81e096c000005538) (unpack 100 0x0000047701a8901000053e8150000054080003d6219800005438120950001f01e000d75aea002570100005468f901000054382c000005478000d6593f097a000005488)) (.cut .s 0 (.cut .t 1464 (unpack
    100 0x0) (.cut .a 0 (unpack 100 0x020011659001f60198912000005be800001e0100005c08e00005c180001e0100005c18e00005c281809000d6593b000005c684709) (.cut .s 0 (unpack 100
    0x0001d70049701000060080000d75a8b0100005fe82300000601800100005f98bb001d7004975a001d7004975acb31a031a4b0100005ff80001a001a4e01ad00005fb8170b48090100005f8896000006028000d6590000000d75a8eba051a051a4e01ad91d000005ed8000d659300b0100005e98) (unpack 100
    0x020011659200116598b001f650100005fd8031a4b0100005fb801b0100005f682809001f60003570100005e78f00005e881909220b57090100005e1877000005fe8)))) (.cut .t 1528 (.cut .t 1451 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x0000000d75a8eb00005ad8030100005ad8b00005ae81509003d62198938000005b3800001f01e0100005b3811000005b4800100005b68b9000d65931000005b883d09) (.cut .s 0 (unpack 100
    0x00001f4b01e000d75a0000d75a8b01a00001f4e7aab0100005ef800001f4e700005eb8110b0100005ea853000005f280003b731a003b731a8b01a0001d7500005f38fb01a01b0100005ee836000005f68420900000d7001175acef00005dd800001f4e0100005df811000005e081d093a0b000d6590100005db8) (.cut .t 1521 (.cut .t 1493 (unpack 100 0x0) (.cut .s 0
    (unpack 100 0x003d6219003d62198b) (unpack 100 0x000000d75a001f01b000d75aee0000d75a01ebb31a01b0100005e8835000005eb80001e01a700005e48110b001b01f01b51a051a4e01b01a01a03100005e98bb0100005e88000100005e48b00005e58150b4c090100005e28b0000005ed8000477000d75a00477000d75ac91a000005d78260b))) (unpack 100 0x0)))))
    (unpack 100 0x0)))) (.cut .a 0 (unpack 100 0x024190029600001f4e01000052c8110000052d81d0926090000d701000052e8f000052f800100005308b90001e0100005308e000053182191b094509770000053380000d600176590001f01e01a21901000053681700000538823094002f751a01000053b8120900116591e09550000053d86109) (.cut .s 0 (.cut .t 1513
    (.cut .t 1438 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0000d600176595001a001a4e0100005a3814000005a58219230933000005a68040001f01e0100005a9811000005aa81d09001165929000005ab83509) (.cut .s 0 (unpack 100
    0x430035701a0035701a8e0035701a01ebb31a031a4b0100005e5801b0100005e083f000005e884b09001165940301a301a4e002575a11000005d381d090011659290b0100005d08) (unpack 100
    0x0000d60017659000d60017659cb00001f01e7b0100005e080001a001a4ea00005e08140b0100005de836000005e180031a031a4ea00005db8140b2190100005d980000100005cc8b00005cd821918000005ce8240b8f090100005c68b7000005e38)))) (unpack 100 0x0)) (.cut .t 1500 (.cut .t 1425 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x02419002960029731a0029731a8e01000059681c0925092d00000598800001e0100005998e000059a800011701a00117001f4abe01000059b81f0000059d82b09001000059d8219e9570000059f86309) (.cut .s 0 (.cut .t 1472 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x0002970100005d8800297001f7004775a001f7004775ace1a000005d882a0b0100005d680301a301a4ea00005d38140b0100005d1869000005d9821900100005c58219eb) (unpack 100
    0x0004770100005d68051a4b0100005d4800001f4e700005d08110b0100005cf83e000005d78000297001f75a004775a01b0100005d680001f01e700005d28110b0100005d183f000005d984b090001e01a700005c280001d731a001d731a8e0100005c381c000005c5828093d0b))) (unpack 100
    0x0241924194b00296001d731a001d731a8b01a000257500005d18fb0100005d08000001375a8eb00005cd8150b49090100005cb8000296001f01a0001f4a7e0100005be81a0923000005c082f0b8f090100005b88a7000005d48)))) (unpack 100 0x0)))))) (.cut .t 1486 (.cut .t 1279 (unpack 100 0x0) (.cut .s 0 (.cut .a 0 (.cut .s 0 (unpack 100
    0x000001175a002b65901000051d8190000052080400176590100005208120000052381e09051a30001f4e51aa00005268140930100005268b9010000524833097e000005278) (unpack 100 0x002001370100005158f9120000051680000d621980000518812090003b600356590100005188160000051b8002f6002565901000051b816093c09740000051d8)) (.cut .s 0 (.cut .t
    1414 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x00001f01e7a002b659110000058980400176598000058d81209000013701000058e8f000058f803001375a3001375a8e01000058e81c00000590828090001f4e010000590811095a0000059186609) (.cut .s 0 (.cut .t 1461 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0501a501a49a00005b7800100005b88b9)
    (.cut .s 0 (unpack 100 0x001b01f01e01a0001e4a7b001375a0100005cb800001f4e700005cb8110b01a01b0100005c68) (unpack 100
    0x000043701a0043701a8b31a031a4b0100005c7825000005ca805100005c38bb00001b4f004375aee001f004375a0004375a8e150b01a0001f01e7aab0100005c880001d731a001d731a8e51a15000005c58210b68090100005c28b4000005cb8)))) (unpack 100
    0x000001f01e7b0100005c080001a001a4ea00005c08140b0100005be800001f4e700005bb8110b0100005ba855000005c18002b65903100005ae8002b659120b0100005ad888000005c58040017659400176598b0100005b081c000005c882809)))) (.cut .t 1472 (.cut .t 1400 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x020501000057c8b000057d81509000d621989240000058080003b60035659002f60025659c91a0000058682609) (.cut .s 0 (unpack 100 0x0003b600356590100005b5816000005be8002f600256590100005b7816090003b60035659c00005a980002f60025659c00005ac81609300b0100005a78) (unpack 100
    0x002501a01a00001f4e7aab0100005b480002b7500005b08fb0100005af83809200001f4e0100005a2811000005a381d09220b01000059f86d000005b78000d6219000d62198b0100005a281c0999000005bb8)))) (unpack 100 0x0)))) (.cut .a 0 (.cut .s 0 (unpack 100
    0x00001d7002f75a0100005098019190000050b8002960002b701000050e8f000050f819092209001f70001f4e01000050f811000005108419019270976000005118) (unpack 100 0x0001000050080501a400005018e9000100005028ba2191109001f600100005068b9001f01e51a010000506800136591b09310965000005088)) (.cut .s 0 (.cut .t 1458 (.cut .t 1391
    (unpack 100 0x0) (.cut .a 0 (unpack 100 0x00001775000057080001e001775ab0000571815090029630100005758b912093e000005768000100005768419019110000057881d09) (.cut .s 0 (unpack 100
    0x0002b7003575a002b7003575ace002b7003575a01efb31a031a4b0100005ad80001f01e700005a98110b0100005a885d000005b084190001b4f01e31a031a4b002b75a0002b75a8b0100005af80000d7500005ac8fb0100005ab849090001e4000059c8419001000059e8b91e0b01000059b8) (.cut .t 1454 (.cut .t 1429 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x0029630100005ad830000d75a0000d75a8e12000005ad81e0b0100005ab800100005a88bb0100005a784e09002960301000059a8b000059b815091e0b) (unpack 100
    0x000001b4f001b01b01fae01b0100005a880003d75a8b0100005a6834000005a980031a031a4ea00005a38140b0001b01b7f01e01a00001f4e7aab01a001a4b0100005a780001f01e0100005a3811000005a481d0b50090100005a18b6000005aa80001f7500005968fb))) (unpack 100 0x0))))) (unpack 100 0x0)) (.cut .t 1447 (.cut .t 1379 (unpack 100 0x0) (.cut
    .a 0 (unpack 100 0x000001e4f01e001f75a1100000565800100005658b90001d701a01000056681200000568821921094f0000056980001f6001000056b8b9000d7001f01e002975a01000056b8180000056d800136592f09450000056e85109) (.cut .s 0 (.cut .t 1422 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x000001b4f01aae001f01a001a4edb01a0031a031a4eaadb01a01b01000059e83e000005a580013659000100005908b0000591800136591c0b) (unpack 100 0x001f60001b01b01f01a0001b01f7aae01b01a3100005a2803100005a28bb01a00001f4e7000059e8110b01000059d858000005a586409001f600100005908b9120b))) (.cut .t 1441 (.cut .t 1416 (unpack 100
    0x0) (.cut .s 0 (unpack 100 0x0501a501a4e501a01e7b01a00001f4e7aab01000059d8000137500005998fb010000598847000005a0821900049701000058c8f000058d82191c0b) (unpack 100
    0x000011700001b4f7eaa00117001f01e7aeb01a0001e4000059a8eb01a370000059d80001f7500005968fb001b01f01e001175a0001175a8b01a031000059b8bb01000059a803001f75a800005978120b4b090100005958ad0000059e8000117000d75a00117000d75ac91a0000058a8260b))) (unpack 100 0x0))))) (unpack 100 0x0)))))) (unpack 100 0x0))))) (unpack 100
    0x0)), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_49 : Covered 5 13 ⟨⟨9,0⟩,⟨3,3⟩,⟨2,2⟩,⟨2,0⟩,⟨2,0⟩,⟨1024,1136⟩,⟨642,1667⟩⟩ :=
  bisect .s 1077 node_13_47 node_13_48

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_50 : Covered 5 13 ⟨⟨8,8⟩,⟨3,3⟩,⟨2,2⟩,⟨2,0⟩,⟨2,0⟩,⟨1024,1136⟩,⟨642,1667⟩⟩ := by
  refine ⟨(unpack 100 0x01100002c5801100002de8b9), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_51 : Covered 5 13 ⟨⟨8,0⟩,⟨3,3⟩,⟨2,2⟩,⟨2,0⟩,⟨2,0⟩,⟨1024,1136⟩,⟨642,1667⟩⟩ :=
  bisect .a 8 node_13_50 branch_13_49

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_52 : Covered 5 13 ⟨⟨8,0⟩,⟨3,3⟩,⟨2,2⟩,⟨2,0⟩,⟨2,0⟩,⟨1137,1278⟩,⟨642,1667⟩⟩ := by
  refine ⟨(.cut .a 0 (unpack 100 0x0110000296801100002ad8b9) (.cut .s 0 (.cut .t 1433 (.cut .t 1000 (unpack 100 0x1) (.cut .a 0 (unpack 100 0x01100004008011000041b8b9) (.cut .s 0 (.cut .t 1239 (unpack 100 0x0) (.cut .s 0 (.cut .a 0 (.cut .s 0 (unpack 100
    0x00001370100004f68f00004f7803001175a4190100004f8815000004fa8210902001e01a01aa90100004f9817000004fd8001a00116590100004fc815093c097e000004fe8) (unpack 100
    0x00001d62190100004eb812000004ee8000136001f6590100004ee816000004f0822090003b6000d6590100004f0816000004f3840001f4e0100004f4811090100004f28200946098e000004f58)) (.cut .s 0 (.cut .t 1368 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x0205100005598b90001f01e01000055b8110000055c84192009320000055e8020000d731a01000055e8120000056081e090010000560800116591209390000056284509) (.cut .s 0 (unpack 100
    0x2001370029731a01b001f75a0001f75a8b01000059580001f01e700005918110b010000590845000005988550920301a01a7000058581109160b001370029731a0029731a8b001f75a0001f75a8b010000595800100005918bb0100005908440000059880011659001000058580011659120b71090100005818) (unpack 100
    0x00203001375a8b01b01000058e8000117000d75ac000058a8160b3209010000588841000005908020001f4e51aa9d000057e8170b00035701a003570001f4e7aeb01a0001f01e7aab01000059080004975000058d8fb01000058c84c0000059384190001000057f8b00005808419180b770901000057c8ed000005958)))) (.cut .t 1422 (.cut .t 1357 (unpack 100 0x0) (.cut
    .a 0 (unpack 100 0x0001d621900136001f659c9160000055180003b6000d659401949120000055681e09) (.cut .s 0 (unpack 100 0x003b6000d659003b6000d659cb4001b01f01e004975a0004975a8b01a001000058b8bb01a0001f01e700005878110b01000058684d0940001370001f4e7a0100005798180000057b82409290b7f090100005768) (unpack 100
    0x00001d621901000057c8120000058580001d6219800005718120b00136001f65900136001f659cb1a0901000057085c000005888)))) (unpack 100 0x0)))) (.cut .a 0 (.cut .s 0 (unpack 100
    0x00001363000d75a890100004e2819000004e480002b6001170100004e68f916000004e782209030100004e78219e00004e88003d6001e01a003575ae90100004e881f093b098a000004eb8) (unpack 100 0x000296000d659001d659030100004dc8b00004dd800116591c094002b7001f701a0100004de812000004e0822092002b70100004e08f912093d0974000004e18)) (.cut .s
    0 (.cut .t 1409 (.cut .t 1345 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0001360001f701a8000054381209002b6002570100005468f9160935000005478005002575a010000546812000005488219003d6000d701000054a8f916093b0000054b84709) (.cut .s 0 (unpack 100
    0x00001b01b01f01e51a051a4b01a0001375000057b8fb01a0001d7500005778fb0100005768480000057e8219570000057f800531a4a219a000056d8140b003d60011701000058080001e4a7b01000057e80001375000057b8fb01000057a83d09003d6001000056e8b9120b5c090100005698) (unpack 100
    0x00001360003b7001d75acb01b010000576800001f4e01aa00005728140b3409010000570847000005788000477500005668fb002b65001775a5001775a8b01a00001f4e7000057a8110b010000579800100005768bb410901000057380002b630100005698b9120000056a81e0b76090100005658e80000057d8)))) (unpack 100 0x0)) (.cut .t 1398 (.cut .t 1333 (unpack 100
    0x0) (.cut .a 0 (unpack 100 0x000296000d659001d6591300000538805001f01e01a0100005398140000053b80011659270000053c8330904001000053e8b9201949140000054082009) (.cut .s 0 (unpack 100
    0x040001b01f7e01a00001f4e7aab01a0001f01e7aab01a01b01000056d838093d00000573804001f01e0100005608110916000005618220b23000d75a3000d75a8b01a00100005738bb0100005728000177001175a000d75a130000057081f0b4f0901000056d80230100005628b9e00005638180b7a0901000055e8) (unpack 100
    0x000296000d659001d65900296000d659001d659130b0100005578340000056d800017700117000d75a00117000d75acb01000056d80001e400005698eb01000056883e0000056f800116590001f01e001375ae000055e800116591f0b01000055c8820000057088e09)))) (unpack 100 0x0)))))) (.cut .t 1384 (.cut .t 1203 (unpack 100 0x0) (.cut .s 0 (.cut .a 0
    (.cut .s 0 (unpack 100 0x0024190100004ce8e00004d180031a2190100004d0811000004d381d09003560001f01e0100004d5811000004d681d0900176001e0100004d68e915090100004d38490986000004d78) (unpack 100
    0x000001f4e0190100004c5814000004c6800100004c88b90001764190100004c8812000004cb81e093002b600136590100004cb816000004cd830100004cd8b92f0982000004ce8)) (.cut .s 0 (.cut .t 1322 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x02419001000052e8219e914000005308000356030100005318b00005328150900176001e001375a010000533815091e09400000053584c09) (.cut .s 0 (.cut .t 1363 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0003560001f4e31aa9110000055580001760198000055681209) (unpack 100
    0x00035600477010000565800477001f01e001f75ae000056581c0b010000563839090035600100005608b9120b01000055e862000005668001760001d701a8b01b0100005668180900176030001f4e7a01ad000056381709200b01000056084f09))) (unpack 100
    0x0241924194b00001e4b000d75a0000d75a8b01000055f80001e4000055c8eb01000055b83c00000561821900100005508219eb5b0901000054d873000005648)))) (.cut .t 1374 (.cut .t 1311 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x0031000052080000d731a8ab90191b00000523800017641980000526812090002b6001365950001f4e01000052881100000529850100005298b92a093a0000052a84609) (.cut .s 0 (.cut .t 1352 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0002b60013659c0000549800000d701000054a8f000054b80001f4e01000054b811092e0000054c83a09) (unpack 100
    0x0002b60013659002b60013659cb0100005538240000055b800013701a001370001f4e7aeb01a000257003575acafb01a2f0000055d80001b01b7f01e001375a0001375a8b01a01b01000055b82e0900017750000557803001775a8000055881209250b0100005568a009))) (.cut .s 0 (unpack 100 0x000176419001764198b01000054581c000005598) (.cut .t 1366 (.cut .t
    1344 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x031000054180001f70100005428f000054381909000100005448b000054581509) (unpack 100
    0x0001f01e001375a0001375a8b01a01b0100005508031000054d8bb01000054c83f000005538002f7001b01b01f01e31a01b01a000137500005528fb01a01b01000054e8370000055584709002f70100005558002f7001f01e31a010000553814000005558240b01b01000055084409))) (unpack 100 0x0)))))) (unpack 100 0x0)))) (.cut .a 0 (.cut .s 0 (unpack 100
    0x00001d70100004bd841912000004be800011600296590100004bf816000004c08220900011730100004c18b00004c282191c000004c3800137001775a003d6590100004c381d09490991000004c58) (unpack 100 0x000001f4e01aa00004b58000d65900100004b68b924194900100004b980043659200100004bc8b9e9220954000004bd8)) (.cut .s 0 (.cut .t 1362 (.cut .t
    1302 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x00419001160029659c9120000051a800001f01e31a01000051b8140000051d8219001000051e8003d6591209390000052084509) (.cut .s 0 (unpack 100
    0x00501000054d85301000054c8b000054d8150b01b0100005488310000054e82194000000550800001a4b01b01000054e8140000055080000d701a8000054b8120b003d65901000054984709031000053e800047701a31a003d659120000054081e092d0b01000053d8) (unpack 100
    0x0005002575a5002575a8b01b01000054680001f701a800005438120b01000054183f0000054884194e0000054980001f01e0001f4e7a419130000053881f0b001160029659001160029659cb01000054580001160029659c000053b8160b3e090100005368c90000054d8)))) (unpack 100 0x0)) (.cut .t 1352 (.cut .t 1291 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x00000d7002575aca000d659001000050e8b92419492900000510800501a0100005118e0000513800436592001370100005158f91209350000051684109) (.cut .s 0 (unpack 100
    0x0003d7001b01f01e000d75a0000d75a8b01a00001f4e700005428110b01a01b01000053e84300000545800436595a00000546825002575a5002575a8b003d75a0003d75a8b010000545803100005418bb3a09010000540849090001a0043659b0000535802019400005368e9250b0100005328) (.cut .t 1346 (.cut .t 1324 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x241924194b01000053b802419400005318eb) (unpack 100 0x03002f75a51a051a4b01000053b8000d6590001a400005388000d659150b0100005368450000053e800047700001b4f7eaa00477001f01e7aeb31a031a4b01000053d801b0100005398410000054084d090001a000d659b000052e80000d701000052e8f000052f81909320b))) (unpack 100 0x0))))) (unpack 100
    0x0)))))) (unpack 100 0x0))))) (unpack 100 0x0)) (.cut .t 1341 (.cut .t 953 (unpack 100 0x1) (.cut .a 0 (unpack 100 0x01100003d0801100003e88b9) (.cut .s 0 (.cut .t 1169 (unpack 100 0x1) (.cut .s 0 (.cut .a 0 (unpack 100 0x01100004ab801100004b38b9) (.cut .s 0 (.cut .t 1281 (unpack 100 0x0) (.cut .a 0 (unpack
    100 0x00001175000050282190013659000d60017659c92700000507802030100005088b000050981509001d7002f75a0100005098001d701000050a8f92709450000050b85109) (.cut .s 0 (.cut .t 1318 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x002f7500001f4e7baa01a0001d7500005398fb01a240000053c8002f751a002f751a8b01a00001f4e7000053a8110b01a2d090010000536800100005368b9180b01000053580301000052a8019e000052b8180b) (unpack 100 0x200001b01b7f01e01b001d75a01b010000538800001f4e700005358110b0100005348430000053a84f092000100005288b0000529815091a0b)))
    (unpack 100 0x0000301a01b010000530811000005328001000052d8bb21901000052c837000005348001365900001f01e000d75ae000052282191b00000523800136592e0b010000520886000005358000d60017659000d60017659cb01000052482409ba000005388)))) (.cut .t 1329 (.cut .t 1272 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x000136001765900116592001f01e01a0100004fb81409190930000004fd8000100004fe8002f659001d650100005008b91209280000050183409) (.cut .s 0 (unpack 100
    0x00001f01e7b01000052d80001f01e0001f4e7a100000052d81c0b01a002f6590002f6598b0100005288520000052e80001175000051e8fb001d60001e4b001175a0001175a8b01000052f80001f01e01a01ada100b360901000052980001d6000d70100005208f916000005218220b6f0901000051d8) (unpack 100
    0x00001360017659001360017659cb01000052182400000529800116590004375000051880011659160b20001b01f7e01b01000052b8051a4b010000529800100005268bb3409010000525802301000051b8b9e000051c8180b5f090100005178be0000052c8)))) (unpack 100 0x0)))) (.cut .a 0 (unpack 100 0x0110000499801100004a28b9) (.cut .s 0 (.cut .t 1319
    (.cut .t 1262 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x02419001165900100004f18002b659120921000004f3800004370100004f38f00004f48050100004f58b00004f681509000d6000d70100004f78f916094c000004f885809) (.cut .s 0 (.cut .t 1297 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x000d6301a3001f01e7aab01000052580000d7500005218fb01000052083509000d60001f01e0100005168110000051781d09260b) (unpack 100
    0x0001f01e01a0001f01e7aab000d75a0000d75a8b01a0001175000051e8fb01000051d8450000052380501a50001f4e7aab01a0001e01a7aab01a00001f4e7000051f8110b01000051e8410000052584d090501a400005138030100005148b000051581509270b))) (unpack 100
    0x0024190100005188e000051f80011659024194000050f80011659150b000d7010000520800001f4e7aab01000051e8002b659001000051b8002b659120b01000051a80001f70100005108002b65916000005118220b720901000050d8b8000005218)))) (unpack 100 0x0)) (.cut .t 1308 (.cut .t 1252 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x0000257500004e58001a490035730100004e78b00004e881909003570100004e88002965916094c000004e9804219000100004ec8b00004ed8001f6591c0924000004ee83009) (.cut .s 0 (unpack 100
    0x0421940000519803100005098bb300001f4e7b01000051a80003b75a8b01a210000051b8001f659000137500005168001f659160b01000051580001000050b8001f659120000050d81e0b7a090100005088) (.cut .t 1304 (.cut .t 1282 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x000013731a8b0100005148150000051680001f7500005118fb002965901000051080050100005068b0000507800296591c000005088280b) (.cut .a 0 (unpack 100 0x0010000503800100005058b900100005068b9) (unpack 100
    0x0501a501a4b001f75a0001f75a8b01a0001775000050e8fb01000050d8390000051380301a301a4b51a051a4b01a00001f4e700005108110b01000050f8350000051584109000137010000515800137301a400005158120b01a01b0100005108350000051684109)))) (unpack 100 0x0))))) (unpack 100 0x0)))))) (.cut .t 1299 (.cut .t 1137 (unpack 100 0x1) (.cut
    .s 0 (.cut .a 0 (unpack 100 0x0110000489801100004918b9) (.cut .s 0 (.cut .t 1243 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x01011a4901100004de8b92000d659891e000004e0800002b70100004e08f00004e18003b6590000d70100004e28f00004e38002570100004e48f92a094e000004e585a09) (.cut .s 0 (.cut .t 1278 (unpack 100 0x0) (.cut
    .s 0 (unpack 100 0x000002b701000050e8f000050f8190b01b01000050b82b000005108500001b01b7faeda01b001f75a01b01a0001775000050e8fb01000050d83b09050100005008b0000501800001f4e0100005028110000050381d09360b) (unpack 100
    0x00002b7001775a002b7001775acb01000050d8240000050f8003b65903100005098003b659120b0100005088570000051080001f01e01a003b659110000050081d0b))) (.cut .t 1294 (.cut .t 1273 (unpack 100 0x0) (.cut .s 0 (unpack 100 0x2000d6592000d6598b010000507802000d659800004fe8120b) (unpack 100
    0x0001f6002f731a01b01000050881509001f603003d75a80000506812091b0b0100005048470000050a800177000d7002575a000d7002575acb01a0002f75000050a8fb01a05100005078bb0100005068480000050d858090001f60001f4e31aa911000004fb800001f4e0100004fc811000004fd81d093e0b))) (unpack 100 0x0))))) (.cut .t 1288 (.cut .t 1233 (unpack 100
    0x1) (.cut .a 0 (unpack 100 0x01100004d6801100004db8b9) (.cut .s 0 (unpack 100 0x000256219002562198b0100004fe81c000005068000d65905100004f68000d659120b0531a531a4b01000050581400000507805100005018bb002b65901000050080000d70100004f78002b65916000004f88220b64090100004f58) (unpack 100
    0x0050001b0100004fd8e00004fe8000117500004f98fb00356590100004f883a0000050082190531a0035659b00004f08219180b0100004ee86f00000501800116001b01f01e01b01a001175a01b01a01b0100004fe82a09001160001f01e004375a01a11000004f581d09260b0100004f186709e6000005048)))) (unpack 100 0x0)))) (.cut .a 0 (unpack 100
    0x0110000479801100004818b9) (.cut .s 0 (.cut .t 1278 (.cut .t 1224 (unpack 100 0x1) (.cut .a 0 (unpack 100 0x01100004cd801100004d18b9) (.cut .s 0 (.cut .t 1257 (unpack 100 0x1) (.cut .s 0 (unpack 100
    0x001d600001f4e7b01a00001f4e7aab0100004fc8000117000d75ac00004f98160b3d090100004f780001d630100004ee8b912000004ef81e0b) (unpack 100
    0x2000001f4e7b0100004fa80001175a8b01a01b0100004f682e000004fb83a0900001b4f001b01f7e01a00001f4e7aab01a0001e31a7aab01a0000d7001375ac00004f88160b0100004f6855000004fd86109201100004ed8b90001f01e1100004ed811000004ee81d092f0b))) (unpack 100
    0x00004362191100004ef812000004f680501a501a4b0100004f4801100004f18bb1100004f082b000004f68370901100004e7801100004e88b9180b002f6419002f64198b12091100004e5895000004f98)))) (unpack 100 0x0)) (unpack 100 0x01100004f58))))) (unpack 100 0x0))))) (unpack 100 0x0)))), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_53 : Covered 5 13 ⟨⟨8,0⟩,⟨3,3⟩,⟨2,2⟩,⟨2,0⟩,⟨2,0⟩,⟨1024,1278⟩,⟨642,1667⟩⟩ :=
  bisect .s 1136 branch_13_51 node_13_52

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_54 : Covered 5 13 ⟨⟨8,0⟩,⟨3,3⟩,⟨2,2⟩,⟨2,0⟩,⟨2,0⟩,⟨1024,1278⟩,⟨324,641⟩⟩ := by
  refine ⟨(unpack 100 0x1), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_55 : Covered 5 13 ⟨⟨8,0⟩,⟨3,3⟩,⟨2,2⟩,⟨2,0⟩,⟨2,0⟩,⟨1024,1278⟩,⟨324,1667⟩⟩ :=
  bisect .t 641 node_13_54 branch_13_53

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_56 : Covered 5 13 ⟨⟨8,0⟩,⟨3,3⟩,⟨2,2⟩,⟨2,0⟩,⟨2,0⟩,⟨1024,1278⟩,⟨1668,80101⟩⟩ := by
  refine ⟨(unpack 100 0x0), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_57 : Covered 5 13 ⟨⟨8,0⟩,⟨3,3⟩,⟨2,2⟩,⟨2,0⟩,⟨2,0⟩,⟨1024,1278⟩,⟨324,80101⟩⟩ :=
  bisect .t 1667 branch_13_55 node_13_56

set_option maxHeartbeats 600000 in
private theorem branch_13_58 : Covered 5 13 ⟨⟨8,0⟩,⟨3,3⟩,⟨2,2⟩,⟨2,0⟩,⟨2,0⟩,⟨853,1278⟩,⟨324,80101⟩⟩ :=
  bisect .s 1023 branch_13_46 branch_13_57

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_59 : Covered 5 13 ⟨⟨7,7⟩,⟨3,3⟩,⟨2,2⟩,⟨2,0⟩,⟨2,0⟩,⟨853,1278⟩,⟨324,80101⟩⟩ := by
  refine ⟨(unpack 100 0x0110000159801100001738b9), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_60 : Covered 5 13 ⟨⟨7,0⟩,⟨3,3⟩,⟨2,2⟩,⟨2,0⟩,⟨2,0⟩,⟨853,1278⟩,⟨324,80101⟩⟩ :=
  bisect .a 7 node_13_59 branch_13_58

set_option maxHeartbeats 600000 in
private theorem branch_13_61 : Covered 5 13 ⟨⟨7,0⟩,⟨3,3⟩,⟨2,2⟩,⟨2,0⟩,⟨2,0⟩,⟨639,1278⟩,⟨324,80101⟩⟩ :=
  bisect .s 852 branch_13_31 branch_13_60

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_62 : Covered 5 13 ⟨⟨7,0⟩,⟨3,3⟩,⟨2,2⟩,⟨2,0⟩,⟨2,0⟩,⟨639,1278⟩,⟨119,323⟩⟩ := by
  refine ⟨(unpack 100 0x1), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_63 : Covered 5 13 ⟨⟨7,0⟩,⟨3,3⟩,⟨2,2⟩,⟨2,0⟩,⟨2,0⟩,⟨639,1278⟩,⟨119,80101⟩⟩ :=
  bisect .t 323 node_13_62 branch_13_61

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_64 : Covered 5 13 ⟨⟨7,0⟩,⟨3,3⟩,⟨2,2⟩,⟨2,0⟩,⟨2,0⟩,⟨1279,0⟩,⟨119,80101⟩⟩ := by
  refine ⟨(unpack 100 0x01100004e98), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_65 : Covered 5 13 ⟨⟨7,0⟩,⟨3,3⟩,⟨2,2⟩,⟨2,0⟩,⟨2,0⟩,⟨639,0⟩,⟨119,80101⟩⟩ :=
  bisect .s 1278 branch_13_63 node_13_64

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_66 : Covered 5 13 ⟨⟨6,6⟩,⟨3,3⟩,⟨2,2⟩,⟨2,0⟩,⟨2,0⟩,⟨639,0⟩,⟨119,80101⟩⟩ := by
  refine ⟨(unpack 100 0x0110000081801100000908b9), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_67 : Covered 5 13 ⟨⟨6,0⟩,⟨3,3⟩,⟨2,2⟩,⟨2,0⟩,⟨2,0⟩,⟨639,0⟩,⟨119,80101⟩⟩ :=
  bisect .a 6 node_13_66 branch_13_65

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_68 : Covered 5 13 ⟨⟨6,0⟩,⟨3,3⟩,⟨2,2⟩,⟨2,0⟩,⟨2,0⟩,⟨639,0⟩,⟨47,118⟩⟩ := by
  refine ⟨(unpack 100 0x1), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_69 : Covered 5 13 ⟨⟨6,0⟩,⟨3,3⟩,⟨2,2⟩,⟨2,0⟩,⟨2,0⟩,⟨639,0⟩,⟨47,80101⟩⟩ :=
  bisect .t 118 node_13_68 branch_13_67

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_70 : Covered 5 13 ⟨⟨6,0⟩,⟨3,3⟩,⟨2,2⟩,⟨2,0⟩,⟨2,0⟩,⟨639,0⟩,⟨80102,0⟩⟩ := by
  refine ⟨(unpack 100 0x0), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_71 : Covered 5 13 ⟨⟨6,0⟩,⟨3,3⟩,⟨2,2⟩,⟨2,0⟩,⟨2,0⟩,⟨639,0⟩,⟨47,0⟩⟩ :=
  bisect .t 80101 branch_13_69 node_13_70

set_option maxHeartbeats 600000 in
private theorem branch_13_72 : Covered 5 13 ⟨⟨6,0⟩,⟨3,3⟩,⟨2,2⟩,⟨2,0⟩,⟨2,0⟩,⟨319,0⟩,⟨47,0⟩⟩ :=
  bisect .s 638 branch_13_10 branch_13_71

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_73 : Covered 5 13 ⟨⟨6,0⟩,⟨3,3⟩,⟨2,2⟩,⟨2,0⟩,⟨2,0⟩,⟨319,0⟩,⟨23,46⟩⟩ := by
  refine ⟨(unpack 100 0x1), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_74 : Covered 5 13 ⟨⟨6,0⟩,⟨3,3⟩,⟨2,2⟩,⟨2,0⟩,⟨2,0⟩,⟨319,0⟩,⟨23,0⟩⟩ :=
  bisect .t 46 node_13_73 branch_13_72

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_75 : Covered 5 13 ⟨⟨6,0⟩,⟨3,3⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨319,0⟩,⟨23,0⟩⟩ := by
  refine ⟨(unpack 100 0x0), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_76 : Covered 5 13 ⟨⟨6,0⟩,⟨3,3⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨319,0⟩,⟨23,0⟩⟩ :=
  bisect .c 2 branch_13_74 node_13_75

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_77 : Covered 5 13 ⟨⟨6,0⟩,⟨3,3⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨159,318⟩,⟨23,0⟩⟩ := by
  refine ⟨(.cut .c 0 (.cut .t 0 (unpack 100 0x1) (.cut .s 0 (.cut .t 0 (unpack 100 0x1) (.cut .a 0 (.cut .s 0 (.cut .t 461 (.cut .t 341 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (unpack 100 0x000001a4e7a000d6590100001ac81b000001b48000100001bb801e0100001b9818000001bc8240900001a4e7a00001f4a7e0100001ca814090100001c482c09)
    (unpack 100 0x0250100001908b9e00001918001165902001f0100001a580001375a8e0100001a38220927000001a680001f0100001a88031a4e0100001a681e000001a982a096109)) (.cut .s 0 (unpack 100
    0x000025701a01e01000016b8150000016d8501000017380000d75a8e01000017181f094400000174841900001e0100001798e000017b800501a4e01000017e8110000018081d09001e0100001818e9490000018385509) (unpack 100
    0x020001e0100001588ea1109000d731a000d731a8e01000015c81c09360000015e804001765980000164800001775a0001775a8e01000016881c0000016a828093e09)))) (unpack 100 0x0)) (.cut .t 340 (.cut .s 0 (.cut .t 299 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x200136590001e0100001438e0000144800116591f0903001000014c8051a4e110000014d8000d65901000014a82e0000014e8001f001375a0001375a8e01000015281f095d09) (unpack 100 0x050031a4e7000012d80011659180000012e80001f70100001308f000013182191c090010000136800176590001e01000013d8ea11092709))) (.cut .t 299 (.cut .t 266 (unpack
    100 0x0) (.cut .s 0 (unpack 100 0x020001f4e01000011c81109160000011d80000d701000011e8f000011f80001e0100001218e000012281809350920001f01e0100001268110000012781d090001e4a419010000128814093a09) (unpack 100
    0x0000137001175aca000d659160000010e82190001000010f8b0000110841918090013600100001168b9030100001188000d659120000011981e093409))) (unpack 100 0x0))) (unpack 100 0x0))) (unpack 100 0x0))) (.cut .t 0 (unpack 100 0x1) (.cut .a 0 (.cut .s 0 (.cut .t 267 (.cut .s 0 (.cut .t 240 (unpack 100 0x0) (.cut .s 0 (unpack
    100 0x0230100000fe8b9e00000ff80001f70100000ff8f000010081909000001f4e7a001f01e01aa90100001008200000010282c0900136000100001058b0000106815090001770100001068f00001078190940011659010000108812095109) (unpack 100
    0x0000d6419800000f28030100000f38b00000f4815090000d70100000f58000d70100000f58f920000000f682c09030001f4e0100000f6811000000f78001765924000000f882190001d6001f01e0100000fb811091a000000fc826095d09))) (unpack 100
    0x01101100000ea800136591209020013731a891100000ec801918000000ee800117001d75a00117001d75ac90100000ee824094c0967091100000db876000000f08)) (unpack 100 0x0)) (unpack 100 0x01100000dc8)) (.cut .s 0 (unpack 100 0x0) (.cut .t 0 (unpack 100 0x1) (.cut .s 0 (.cut .a 0 (.cut .t 0 (unpack 100 0x0) (.cut .s 0 (.cut .t 0
    (unpack 100 0x0) (.cut .s 0 (unpack 100 0x0400017701000b4cf801e01000b4c680001f400098f78ee0100098f68360000b4d0842092190100068ce8540002a0838000067701008471d8f008471e8190e01a01a01a01a01a01901a001f65901a3d0901a) (unpack 100
    0x0001360011659200000117500026208fe01000261f81c00002795828092d090001e010003378803100031018be0100031008250000337980017659001e0100056b0801e010004fd081b095709010001b398a2000056b18))) (.cut .t 6969 (.cut .t 2948 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x00001e0100010bb8e00010fd8001e0100011408e928000011868000d60000d70100014dd801e01000147881c000014de8280931090004370100015b3801e01000154681c000015b480008370100018b1801e01000182381c000018b282809001e010001a8b8e96409) (unpack 100
    0x000010000bbe8001a4e110a00010000bde8be010000bdd818093200000bfd82000010000d378be010000d3681800000d5e8240929090001e010000d868e0000db08219000010000f90800017750000f5b8fe010000f5a82600000f91800116593900001003845096409))) (unpack 100 0x0)))) (unpack 100 0x0)) (.cut .a 0 (.cut .t 2892 (.cut .t 1383 (unpack 100
    0x0) (.cut .s 0 (.cut .s 0 (.cut .s 0 (unpack 100 0x0000d6001d6590100009fb81600000ab0800000357010000afb8f0000afc8190e1e0a419010000ae183009) (unpack 100
    0x0000000d70100009078f00009088190e1e0a001000093a8000137500009298fe010000928826090100008f68570000093b800001f01000098380001f0100009708ea110e23000009848001765901000095e840000009fb84c09)) (.cut .s 0 (unpack 100
    0x00001000082680001f70100008198fa120e210000082780011701000087a80001f4000086d8ee01000086c8290901000080d8640000087b802001e0100008c68e901000089881b000008d682709) (unpack 100 0x002001e0100007738e901000073e81b0000077e800136592e00000795800001d70100007c280001f7500007b78fe0100007b682a000007c38419390000080d84509)))
    (.cut .s 0 (unpack 100 0x0000136000d659c000064e8301000066b803100006658be010000664822093c0000066c800001e0100006738e000067b8001f6591f0000069b82b090200116590100006bc812000006e0804001f01000073e801e01000073581b0901000070482a0000073f836095809) (unpack 100
    0x0000001000056c8b000056d8150e1a000005718001d6590001f0100005908031000058c8be01000058b82500000591831092000d70100005b2801e0100005ad81c09210987000005b3804001e0100005e88e911000005ee8020001000061d8be01000061c818091d00000623829094a09)))) (unpack 100 0x0)) (unpack 100 0x0))))))))) (unpack 100 0x0)), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_78 : Covered 5 13 ⟨⟨6,0⟩,⟨3,3⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨159,0⟩,⟨23,0⟩⟩ :=
  bisect .s 318 node_13_77 branch_13_76

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_79 : Covered 5 13 ⟨⟨6,0⟩,⟨3,3⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨159,0⟩,⟨11,22⟩⟩ := by
  refine ⟨(unpack 100 0x1), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_80 : Covered 5 13 ⟨⟨6,0⟩,⟨3,3⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨159,0⟩,⟨11,0⟩⟩ :=
  bisect .t 22 node_13_79 branch_13_78

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_81 : Covered 5 13 ⟨⟨6,0⟩,⟨4,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨159,0⟩,⟨11,0⟩⟩ := by
  refine ⟨(unpack 100 0x0), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_82 : Covered 5 13 ⟨⟨6,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨159,0⟩,⟨11,0⟩⟩ :=
  bisect .b 3 branch_13_80 node_13_81

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_83 : Covered 5 13 ⟨⟨6,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨79,158⟩,⟨11,0⟩⟩ := by
  refine ⟨(.cut .b 0 (.cut .t 0 (unpack 100 0x1) (.cut .s 0 (unpack 100 0x0) (.cut .c 0 (.cut .t 0 (unpack 100 0x1) (.cut .s 0 (.cut .t 0 (unpack 100 0x1) (.cut .a 0 (.cut .s 0 (unpack 100 0x0) (.cut .t 0 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x0400000d7500037818fe010003780801e010002be682909010001b1383800003789801901a01901a) (unpack 100
    0x04219030100009ef801e010000985818000009f08240900001f4e010000c1280310000b748be010000b7382800000c13800001f4e010000d8c80000d750000cc58fe010000cc482c00000d8d83809001e010001201803100010a18be0100010a08250999090100007638d3000012028)))) (unpack 100 0x0))) (.cut .t 0 (unpack 100 0x1) (.cut .a 0 (.cut .s 0 (.cut .t
    1681 (.cut .t 747 (unpack 100 0x0) (.cut .s 0 (unpack 100 0x00000100004398be0100004388180000044b821927000004718000116001370100004f6801e0100004de81c0925000004f783109000477010000565801e01000054881c000005668000d65930100006908000117500006648fe010000663826095909) (unpack 100
    0x001160301000031c80001f400003148ee0100003138250000031d831090001e0100003258e000032e84191b090200100003b0800100003a58be0100003a48220927000003b1803003575a0100004068000257500003f88fe0100003f782d00000408839097009))) (unpack 100 0x0)) (.cut .t 748 (.cut .t 470 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x0000d6001e0100002498e9150000024e8219000136001f01000027c8000177500002778fe01000027682909320000027d83e090000001370100002968fa120e170000029d8219010000291830000002a88000d60017659c94a09) (unpack 100
    0x0000100001da8001a4e11000001db8001365924000001e58005001f4a7e0100001e7814000001e98200904219400001fa8e90001e0100002038e0000206800010000218801e01000021681800000219824090001e01000021d8e00002208000001f400002328ee01000023181b000002368270943098709))) (unpack 100 0x0))) (unpack 100 0x0))))) (unpack 100 0x0))))
    (unpack 100 0x0)), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_84 : Covered 5 13 ⟨⟨6,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨79,0⟩,⟨11,0⟩⟩ :=
  bisect .s 158 node_13_83 branch_13_82

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_85 : Covered 5 13 ⟨⟨6,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨79,0⟩,⟨5,10⟩⟩ := by
  refine ⟨(unpack 100 0x1), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_86 : Covered 5 13 ⟨⟨6,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨79,0⟩,⟨5,0⟩⟩ :=
  bisect .t 10 node_13_85 branch_13_84

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_87 : Covered 5 13 ⟨⟨6,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨39,78⟩,⟨5,0⟩⟩ := by
  refine ⟨(unpack 100 0x0), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_88 : Covered 5 13 ⟨⟨6,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨39,0⟩,⟨5,0⟩⟩ :=
  bisect .s 78 node_13_87 branch_13_86

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_89 : Covered 5 13 ⟨⟨6,0⟩,⟨2,2⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨39,0⟩,⟨5,0⟩⟩ := by
  refine ⟨(unpack 100 0x0110000008801100000098b9), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_90 : Covered 5 13 ⟨⟨6,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨39,0⟩,⟨5,0⟩⟩ :=
  bisect .b 2 node_13_89 branch_13_88

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_91 : Covered 5 13 ⟨⟨6,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨19,38⟩,⟨5,0⟩⟩ := by
  refine ⟨(unpack 100 0x0011000000b8011000000e8b9180c), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_92 : Covered 5 13 ⟨⟨6,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨19,0⟩,⟨5,0⟩⟩ :=
  bisect .s 38 node_13_91 branch_13_90

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_93 : Covered 5 13 ⟨⟨6,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨9,18⟩,⟨5,0⟩⟩ := by
  refine ⟨(.cut .s 0 (.cut .b 0 (.cut .s 0 (.cut .t 61 (.cut .t 15 (unpack 100 0x0) (.cut .s 0 (.cut .c 0 (unpack 100 0x030100000178001a4b001a0001f4a7bde01a0031a01e7aab01a32000000188) (.cut .t 35 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x030100000298000100000268b00000278150d050100000258ba01d110e390000002a8) (.cut .t 41
    (unpack 100 0x0) (.cut .t 0 (unpack 100 0x0050100000308bdeb501000003080001b01f01b01a0001f4a7b01000002d8200000002f82c0d0001000002d8b000002e8031000002a8bd220b610e) (unpack 100
    0x0001b4f001b01f7e001f01e7b01a00001b01f7e001f01e7b130a180d01a000001f4e7daadb01a03100000398bb010000038803010000035800001e4f0100000338110000003481d0b2c0a310d000001e4f7d01000003481400000035801d230b0001a0001d4f01d01adb01b1600000033801d01b280e)))))) (.cut .c 0 (unpack 100
    0x00001f4b01a0001f01b7aae0001f4a01eab01a010000010800100000108bb3c000000138) (.cut .t 37 (.cut .t 25 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0001e01d01f01000001d800001f4e01f01000001b8140000001c8200d001a01d7e410a) (unpack 100
    0x000001e4d7fab01a00001e01d7faadb01a030001f4b7a01bda100d01e01b00001d01f7b01000002080531a531a4b01ad00000208170d2f0e00501000001f8b00000208150d0531a01a700000208001000001e8bd1e0e3c0b740a01000001d8))) (unpack 100 0x0))))) (unpack 100 0x0)) (.cut .t 32 (.cut .t 13 (unpack 100 0x0) (.cut .s 0 (.cut .c 0 (unpack
    100 0x0001e01b01000001080001f01a0001f4a7e01a130000001081f0b34000000118) (.cut .t 22 (unpack 100 0x0) (unpack 100
    0x531a531a4b01a0001a001a4baadd000001b01b01b01bdd01b130f01a001a4b210a01d290e0001f01a7a01d01e100b000001b4f01b01000001b8140d190e0001f01000001b8ed001d01f01000001b80001f4a7d1a0e2f0b510a01000001980000100000188bd00100000188001a4d110e230000001982f0b))) (unpack 100
    0x0000001b01b01bad01b100e01b01d01b1e0f01b010000018800301a4b700000188110e00301a4b7000001880001f01b7aae1d0d0301a40000018801e01d140b01a0001f01a001a4e001a01e7d31a190a1e0b0100000138ad000000198000001e4b7f001b01b01fae01b01a00001f4e7aab280000000f8340d))) (unpack 100 0x0))) (unpack 100 0x0)) (.cut .b 0 (.cut .s 0
    (.cut .t 23 (.cut .t 10 (unpack 100 0x1) (.cut .s 0 (unpack 100 0x2) (.cut .s 0 (unpack 100 0x00001b01f01b01e01b01b130d01b01f01b31a031a4e01d01b000001b4f001f4b01a100e150d0001f01a7e001a0001f4a7edd190b370a010000011800001f4e001f01e7d100000001181c0b01000001089f000000158011000000d8bd) (unpack 100
    0x00001b4f0001d4b01b01fde01d01b01a11a000001f4e7d01f01e11a011a4d19000000108250b11000000e855000000118011000000c8bd)))) (unpack 100 0x0)) (unpack 100 0x01100000108)) (unpack 100 0x0))), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_94 : Covered 5 13 ⟨⟨6,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨9,0⟩,⟨5,0⟩⟩ :=
  bisect .s 18 node_13_93 branch_13_92

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_95 : Covered 5 13 ⟨⟨6,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨4,8⟩,⟨5,0⟩⟩ := by
  refine ⟨(.cut .s 0 (unpack 100 0x0) (.cut .s 0 (unpack 100 0x0) (.cut .b 0 (.cut .t 0 (unpack 100 0x0) (.cut .s 0 (.cut .t 0 (unpack 100 0x0) (unpack 100
    0x000030100005148b00005158150d01a01a200e250b01a01a00001b4f31a031a4b01e01a000011751a8ebaeb01a0001f01a0001f4a7e100000005281c0b010000050801b010000048800001000003d8bb01b01000003b801b0100000368280000003e8340e0010000036801eeb01000002b8b2000000588be0d)) (.cut .t 0 (unpack 100 0x0) (.cut .c 0 (unpack 100
    0x0501000003085001f01e01aa00000308140b01a0000d701a8000002d8120b01000002b80001b01b01b01f01b01a001a4b01a05100000268bb29000000298350e010000025800001e4f010000024805100000208be1e0000002582a0b01aba000000318) (.cut .t 0 (unpack 100 0x0) (.cut .t 0 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x0001f731a01d01000015080001f01a0001f4a7d01000014281a000001448260e0001e01f31a031a4e01000014181a0a00100001368be2c0d0100001358050100000cf800100000ca8be18000000d08240d0100000c98000001175a8d01000008b800100000708bd220000008e82e0edd000001528) (.cut .t 0 (unpack 100 0x0) (.cut .d 0 (.cut .a 0 (unpack 100
    0x00001a4d01000019c80001f400001888ed01000018780001f0100000ea8e00000eb8180d470000019e8) (.cut .t 8208 (.cut .t 366 (unpack 100 0x0) (.cut .c 0 (unpack 100 0x00001b4f001f4b01b0100001fd801b0100001fb801b0100001f6801b0100001e8800100001c38bb0100001c2801b5b000001fe8) (.cut .t 974 (unpack 100 0x0) (.cut .a 0
    (unpack 100 0x0001d01f01a01d010000469801d01000045d801d270000046b8) (.cut .t 1932 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x05010000a63801d010000a5e80001f40000a198ed010000a188051000078d8bd3f00000a648) (.cut .t 2873 (unpack 100 0x0) (.cut .c 0 (unpack 100
    0x0001b010000ed5800029750000ed18fb010000ed0800017750000ec88fb010000ec7801b010000ea9801b010000e53801b010000d66801b6e00000ed68) (.cut .t 4599 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0004370100012e8801d0100012d680000d7500011f88fd2d000012e98) (.cut .t 6213 (unpack 100 0x0) (.cut .a 0 (unpack 100
    0x000437010001a07801d010001a0580001d7500019e38fd0100019e2803100018468bd4400001a088) (.cut .t 7036 (unpack 100 0x0) (.cut .c 0 (unpack 100 0x03001375a01b010001d6d801b010001d68801b010001d5b80510001d358bb010001d34800013750001cc18fb010001cc086100001d6f80510001b7d8bb) (.cut .a 0 (unpack 100
    0x000000d750001dc08fd010001dbf801d010001d9382900001dc38) (.cut .t 7949 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x0001f01d010001f41801d010001f3e801d2100001f428) (.cut .t 8083 (unpack 100 0x0) (.cut .a 0 (unpack 100 0x000177010001fc9801d010001fc681c00001fca801d) (.cut .c 0 (unpack 100
    0x00013731a0013731a8b000d75a0000d75a8b010001fd5801b010001fd080002b750001fc18fb010001fc085500001fd88) (unpack 100 0x00001f4b7d31a031a4b01a0001d4a7b01000200d80501a501a4b01a0001f400020098eb1d0a220d01000200880003100020048bde00020088180b0100020038000510001ff58bde0001ff88180b010001ff48)))))))))))))))))))))
    (unpack 100 0x0))) (unpack 100 0x00030100011cb80001f400011c98ee0100011c8801e01000117680001f40000b2e8ee010000b2d84c000011cc8580d01a600b)))))))))) (unpack 100 0x0)))), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_96 : Covered 5 13 ⟨⟨6,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨4,0⟩,⟨5,0⟩⟩ :=
  bisect .s 8 node_13_95 branch_13_94

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem accepted_5_13 : Covered 5 13 (initial 3 ⟨6,0⟩) :=
  branch_13_96

end FivePrimeRatios

open FivePrimeRatios

theorem OMA.solution : OMA.R_OeisA63880_unique_primitive_108_R1_H2_R1_H1_R1_H1_R1_H3_R1.H4 := by
  intro r s t a b c d f hrange he hr hs ht hrs hst ha hb hc hd hf
  change value 3 a * value 5 b * value r c * value s d * value t f ≠ 2
  rcases hrange with rfl
  · exact apply_tree (q := 5) (u := 3) (X := ⟨6,0⟩) (by decide) hr hs ht hrs hst
      ⟨he, Or.inl rfl⟩ hb hc hd hf (by decide) (by decide) accepted_5_13

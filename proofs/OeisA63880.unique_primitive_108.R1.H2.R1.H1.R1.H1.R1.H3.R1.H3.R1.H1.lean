import OMAReductions.R_OeisA63880_unique_primitive_108_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
  ⟨⟨2,5⟩, X, ⟨2,0⟩, ⟨2,0⟩, ⟨2,0⟩, ⟨r+1,0⟩, ⟨r+2,0⟩⟩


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
    {X : Interval} (ha : 2 ≤ a) (he : a ≤ 5) (hb : X.contains b) (hc : 2 ≤ c) (hd : 2 ≤ d) (hf : 2 ≤ f)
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
    · exact ⟨ha, Or.inr he⟩
    · exact hb
    · exact ⟨hc, Or.inl rfl⟩
    · exact ⟨hd, Or.inl rfl⟩
    · exact ⟨hf, Or.inl rfl⟩
    · exact ⟨lui, Or.inl rfl⟩
    · exact ⟨show u+2 ≤ j by omega, Or.inl rfl⟩
  exact check_sound hq hr.two_le T _ v h hs ht lij hd hf hT

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_0 : Covered 5 13 ⟨⟨5,5⟩,⟨3,3⟩,⟨3,3⟩,⟨2,0⟩,⟨2,0⟩,⟨8191,8621⟩,⟨30439,118384⟩⟩ := by
  refine ⟨(.cut .s 0 (.cut .s 0 (.cut .t 100381 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (.cut .s 0 (unpack 100
    0x00501001c5118001001c4dd8be180001c5128001365900031001c61e8be01001c61d8180001c65382192709006160047659003b659130901001c4a78770001ca21820049659004f6590501001ccb3801e01001cc7d8180001ccb48001f659000d659320901001ca2084f09) (.cut .s 0 (unpack 100
    0x00011600051001c1278be01001c1268180001c15b824092190001001c2ff801e01001c2cb8180001c3008001d6594192e0901001bfb986c0001c43e8) (unpack 100 0x040001f01001bbb480021d75001bb818fe01001bb808290001bbb583509000c1701001bce680001f4001bcb48ee01001bcb38290001bce7800136593c09000d62190029659f901001bae88950001bf518))) (.cut
    .s 0 (.cut .s 0 (unpack 100 0x040009d701001b7c2801e01001b79081c0001b7c382809001d659000d6219001e01001b9eb8e9180901001b69785a0001ba1e8) (unpack 100
    0x0000001001b1ca8b001b1cb8150e1a0001b1fb8003b659000001f75001b2ef8fe01001b2ee81c0001b32080001e01001b3508e001b381818094409006d600051001b53d8be01001b53c8180001b56e8240900000d75001b5a08fe01001b59f81c094d0901001b1998d00001b5d08)) (.cut .s 0 (unpack 100
    0x0005960301001add880000d75001ada98fe01001ada88260001add9832092190001f01001afb78051001af888be01001af878250001afb880001f701001b0178031001afe88be01001afe78260001b018832092196a0901001ad1a8b60001b1398) (unpack 100
    0x0000001a4e7001a8588001f659000d64198901001a7fb82c0001aa87800001a4e7001aba080011659004365901001ab4282909650001acbc8)))) (.cut .s 0 (.cut .s 0 (.cut .s 0 (unpack 100 0x000501001a4c18001001a4958be180001a4c28009d659001165901001a46683c0001a63082002b659001365901001a68a81909650001a7fb8) (unpack 100
    0x0000536000d6590001e01001a1698e001a19682191b09010019f808350001a1f0840000d701001a2fd801e01001a2d081c0001a2fe82809003b701001a3b1801e01001a38581c0901001a249857099c0001a3b28)) (.cut .s 0 (unpack 100
    0x00000d60001f010019cc0800011750019c968fe010019c958290a2e09002f659010019c1284800019d708000a37010019dc7805010019d9b8baee1f00019dc8800ad659219010019d7083f099700019f808) (unpack 100
    0x00000656219010019760812000198608001d6008b65901001985f81609380001996080011621900117010019bbb801e010019b9081c09010019a0b832097a00019bbc8))) (.cut .s 0 (.cut .s 0 (unpack 100
    0x00200136590100193708120001946b8004365900000100195908bee00195b98001f0100196b6801e01001968d81b09010019566841000196b78419500979000197608) (unpack 100
    0x0000d600011701001908a80000d7500190628fe01001906182a0001908b83609003d60025659c90000001f01001924e8ea110e160a002965901001922682c000192cb800001f400193488ee01001934781b095709a8000193708)) (.cut .s 0 (unpack 100
    0x005010018c1f80010018bf88be010018bf782200018c2082190001e010018d888e0018db081809002f60001f010018ea280010018e7a8be010018e7982500018ea383109005965941099200018ef48) (unpack 100 0x0001360089659400116598900010018a42801e010018a1b81800018a4382193010018bcf801e010018ba88180943095d00018bd08)))))) (.cut .t 100224
    (.cut .t 87068 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (.cut .s 0 (.cut .s 0 (unpack 100 0x001160001e01001853d8e0018563818090001e0100185898e00185b081809001d60035659000d659130901001847d8) (unpack 100
    0x0000100180ee8001a4e11000180ef800010018139801e0100181158180001813a824090001f0100181d0801e0100181ab81b000181d184192a090006770100182ff801e0100182d981c00018300800a365921932090100180a48b30001847d8)) (.cut .s 0 (unpack 100
    0x0000002b7010017d4e8f0017d4f8190e1e00017d73821900476594000310017fe98be010017fe88180001800e824092192c09010017d2986e000180598) (unpack 100
    0x0002962190015b7010017b2a801e010017b0681c00017b2b80006b7010017bbc80010017b988be010017b9782600017bbd832095e09000d60001d7010017c9780510017c738be010017c7282600017c988320900010017cbc8be010017cbb8180957090100179c08cf00017ce08))) (.cut .s 0 (.cut .s 0 (unpack 100
    0x0000009770100176d28f00176d38190e1e000176f680001d7010017784801e01001776081c0001778582809001365920017659419b90100176af874000179318) (unpack 100
    0x0000006b70100173438f00173448190e1e000173668050100173ab8000117500173898fe010017388826000173ac83209009d6219890009d7010017508801e0100174e681c0001750980001f0100175db801e0100175b881b000175dc8270941956090100173208ce000176228)) (.cut .s 0 (.cut .t 94940 (.cut .s 0 (unpack 100
    0x002b600011701001720c80000d7500171ea8fe0100171e982a0001720d8360930100172db8001df7500172b98fe0100172b8826090100171828) (unpack 100 0x00000010016f828b0016f838150e1a00016fa5841900029701001707080001775001704f8fe01001704e82a000170718000100170d88be0100170d7818095209010016f60889000170f98)) (unpack 100 0x0))
    (unpack 100 0x000017600716592000d65989010016bf882000016dcd800436219001f659010016dcc819094900016f618)))) (.cut .s 0 (.cut .s 0 (.cut .s 0 (unpack 100
    0x000000d7010016923800100169038be1c00016924800000297500169c88fe0100169c781c000169e88280900310016a098be010016a08818090100168e187a00016a29800ad60083659001e010016b958e9010016aad82609b000016bb68) (unpack 100
    0x00006b60017659000d6219890100165da8200001679e80000100167be8bee00167de800000477500168408fe01001683f81c0001686082809001165901001679d8550985000168a18)) (.cut .s 0 (unpack 100 0x0000896000d6592190100163208190001641d8004f6419001e01001653b8e901001645c822094b0001655b8) (.cut .t 90787 (.cut .s 0 (unpack 100
    0x000001370100161888f00161898190e1e000161a88219001f0100162a2801e01001628381b090100161698) (unpack 100 0x0001160000100160528be01001605181800016071824090001770100160ed801e0100160ce81c000160ee8001f701001612b80001175001610d8fe01001610c82a095609010015ff68910001612c8)) (unpack 100 0x0)))) (.cut .s 0 (unpack 100
    0x002000d65980015a8180001760095659010015af881600015b70822090001160035659010015be881600015c9e841925096100015cdb8002000d6590059659010015d1781900015e0b8000656219010015e8581200015f008001f65925094e00015fb885a09) (.cut .s 0 (unpack 100
    0x000013701001570b805100156ef8be0100156ee8260001570c8419000001f400157d98ee0100157d881b000157f6800496592e09000a3600536590100158e18160001595880047659290994000159cf8) (unpack 100
    0x000116000d65920001d70100155ae8000177500155928fe01001559182a000155af836093b09001760013659001f0100156978001001567a8be01001567982509350984000156988)))))) (unpack 100 0x0))) (.cut .s 0 (.cut .t 86953 (.cut .t 76880 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (.cut .s 0 (.cut .s 0 (unpack 100
    0x001d6002b6590001e0100152708e001528d8180900001077500152e28fe0100152e181c000152fe8000597010015337801e01001531b81c000153388280921957090100151aa8) (unpack 100
    0x02000010014f288be010014f2781800014f438240903010014fb280001f40014f978ee010014f9682500014fb38001857010014fe9801e010014fce81c00014fea828095d0940000d7010015101801e0100150e681c000151028280900296593409010014ed48cc0001513a8)) (.cut .s 0 (unpack 100
    0x020001e010014c5d8e0014c788180900836000137010014d1c801e010014d0081c00014d1d82809310900256419008b659f9010014bd586d00014e9e8) (unpack 100 0x04000001f4001496a8ee01001496981b00014985827090013621989001f60001e010014b4e8e0014b68818090017659280901001491986c00014bd68))) (.cut .s 0 (.cut .s 0 (unpack 100
    0x00010770100146d4800100146b98be1c000146d5800676592190065600496590001b77500148ca8fe0100148c981c092c0901001469f86c000148e58) (unpack 100 0x0001f60001001449680009775001447e8fe01001447d826000144978320903010014532801e010014518818000145338001d6592b0900116219002f659f90100144308850001466b8)) (.cut .s 0 (unpack 100
    0x0004f6001365940000100142af8be0100142ae818000142c8824092909001c1701001432e803100143168be0100143158260001432f8219005100143af8be0100143ae818095109010014165898000143c88) (unpack 100
    0x0020000017750013f888fe010013f8781c0a2109001d60029659c9010013f0a83e00014036840010770100140cd805100140b58be0100140b4826000140ce83209000d6590100140368480996000141658)))) (.cut .s 0 (.cut .s 0 (.cut .s 0 (unpack 100
    0x0000001f010013cd28e0013cd38180e1d00013ceb8001a37010013d4d801e010013d3581c00013d4e828090001e010013d668e0013d7e81809200136590025659f9010013cb988c00013ea78) (unpack 100
    0x00007160001e010013a8b8e0013aa38180900356001d7010013b9580001f40013b7e8ee010013b7d829093209010013a4286100013b96800116000d65900357010013cb9801e010013ca181c09010013b9583609a700013cba8)) (.cut .s 0 (unpack 100
    0x00003d6002b6590001370100138c3803100138ac8be0100138ab826000138c4800001f400138dc8ee0100138db81b0951090100137a686b000138f3800176219419010013952815099000013a138) (unpack 100
    0x000011621901001354681200013600800001f01001362e8000100136178b00136188150e270001362f80000437500136a48fe0100136a381c0901001360085d000136bb869090053621900256590100136ea81909a8000137a78))) (.cut .s 0 (.cut .s 0 (unpack 100
    0x00008b621901001331c81200013378804002f6590100133d38120001345e81e090008b701001348c80001170100134758f00134768190e2c0001348d8001d659000d65901001345e8500994000135188) (unpack 100
    0x00001e0100130b88e00130ce80035659000001a4e7a0000177500131c78fe0100131c681c09010013183834000131de8400902001165901001320b812000132668000d65925098c000132c18)) (.cut .s 0 (unpack 100
    0x005010012eb6801e010012ea081800012eb780047659007f60001f010012f9580001f40012f7f8ee010012f7e82800012f96834093d0924190097659b979000130a18) (unpack 100 0x00011605010012ca680310012c918be010012c9082200012ca782e09003d60013659c900a760001e010012df08e0012e068180941924096d00012e328)))))) (unpack 100 0x0)) (.cut .t
    76837 (.cut .t 68804 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (.cut .s 0 (unpack 100 0x000001df70100127e08fa120e17000127f68001f6590001e0100128608e0012875800596591f09002b60011659001365913090100127cc86e000129f48006d6419002562198900896003b659219f90100129f382d09) (.cut .s 0 (unpack 100
    0x00001f0100125ad8001a4e14000125ae8001d6590001f01001267d801e01001266881b0001267e800716592e0903010012724805100127108be01001270f822000127258219000d659380901001258389f000127a28) (unpack 100
    0x0006562190002f701001243a801e01001242681c0001243b80000100124a18be0100124a0818000124b68240950094219000d659b901001236e873000125848))) (.cut .s 0 (.cut .s 0 (unpack 100
    0x000b3621900676000001375001228f8fe01001228e81c000122a3828093109030100122cb8000137500122b88fe0100122b7826000122cc8001f6594193c09010012188887000123468) (unpack 100
    0x003010011f838001a4e1100011f84800010011ff9801e010011fe681800011ffa824090001e0100120368e0012049800001001205e8be01001205d8180001207182409400920001770100120e88000297500120d68fe0100120d582a000120e98360900496594209010011f5c8d9000121398)) (.cut .s 0 (unpack 100
    0x0004360001d7010011dfa80001f40011de88ee010011de782900011dfb8350940001e010011e5d8e0011e70818091d09200000e3750011ed28fe010011ed181c00011ee682809000d6593409010011d868a100011f5d8) (unpack 100 0x000001a4e70011bb680001e010011bc98e0011bdd818090011600a3659c900616002f659001e010011d258e91c09010011b9086500011d388))))
    (.cut .s 0 (.cut .s 0 (.cut .s 0 (unpack 100 0x0000116000100119ed80001f400119db8ee0100119da825000119ee831090001e010011a008e0011a1382191b0901001197c86300011a5f840013659219010011aab815098800011b698) (unpack 100
    0x0000001a4e700117bb8003565900136001d659c90100117968300001189b8000003b70100118ad8f00118ae8190e1e000118c08419000d65901001189a83e097e0001197d8)) (.cut .s 0 (unpack 100
    0x00000d6419000001f4001165d8ee01001165c81b0001166e8001e0100116808e9370901001159284d000116938000001f0100116ef8e00116f08180e1d00011701821900176590100116dd83d099a000117718) (unpack 100
    0x00000d62190100113bb8120001144c804004370100114dc8000297500114ca8fe0100114c982a0901001144b839000114dd84509001f621901b77010011592801e01001158081c09010011500832099d000115938))) (.cut .s 0 (.cut .s 0 (unpack 100
    0x00001cd70100112318001a4e150a21901001120e827000112568000136006765901001129d81600011308822090001f01001132b800100113198be1b0001132c80001e0100113618e00113738180900a765901001130885409b1000113988) (unpack 100
    0x0000d6003b65900017600296590100110d0816000111178220902001f01001118080001775001116f8fe01001116e8290901001113983800011181801b170100111c7801e0100111b681c0964099a000111c88)) (.cut .s 0 (unpack 100
    0x0000297010010ea380000d750010e938fe010010e9282a00010ea48000001f40010ed88ee010010ed781b00010ee882709000310010efa8be010010ef981800010f0b8002b6592b09200536590013659f9a1000110218) (unpack 100
    0x04000001f40010cf88ee010010cf781b00010d0882709000510010d3c8be010010d3b81800010d4d80001f010010d6e80001d750010d5e8fe010010d5d82900010d6f835095d0900116004f6590010010e3c801e010010e2b818092809b900010e3d8)))))) (unpack 100 0x0)))), ?_⟩
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_1 : Covered 5 13 ⟨⟨5,5⟩,⟨3,3⟩,⟨3,3⟩,⟨2,0⟩,⟨2,0⟩,⟨8622,9100⟩,⟨30439,118384⟩⟩ := by
  refine ⟨(.cut .s 0 (.cut .s 0 (.cut .t 68771 (.cut .t 62253 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (.cut .s 0 (.cut .s 0 (unpack 100 0x000d603010010b50801e010010b4081800010b5182409421949000001f40010c0a8ee010010c0981b00010c1b800496592193109010010aec8) (.cut .t 68333 (.cut .t 67901 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x0001e010010a358e0010a468000510010a998be010010a9881800010aa9824093010010aec80010010adc8be010010adb82209) (unpack 100 0x000d60001f01001097e801e01001096e81b0001097f827090001f0100109c0801e0100109b081b000109c1800010010a2480310010a148be010010a1382200010a2582e095909))) (unpack 100 0x0))) (.cut .s 0 (unpack 100
    0x000030100107828b00107838150e1a00010793800176590001e0100108268e0010836800b36591f09001d6219008b659f901001077286b0001091c8) (unpack 100 0x000a362190001e0100106608e001067080001e0100106c08e00106d081809340900116219001f0100107728000957500107638fe0100107628290935090100105cf883000107738))) (.cut .s 0 (.cut .s 0
    (unpack 100 0x04219001160025659c90047600125701001058f803100105808be01001057f826000105908320900100105af8000137500105a08fe01001059f826096509010010451885000105b08) (unpack 100 0x0003564190001e0100103468ea002f659180920013659003d7010010412803100104038be01001040282609320901001029a864000104138)) (.cut .s 0 (unpack
    100 0x0000d600136590001170100101a2801e01001019381c000101a380001e0100101d08ea11093d0920001f01001023d801e01001022e81b0001023e827090199701001029a8001001028b8be01001028a8260956090100101268b10001029b8) (unpack 100
    0x002000d6590301000ffd6801e01000ffc88180000ffd7800117010010013801e01001000581c09440901000ff5e85a0001001480002f7010010031800100100238be1c00010032841900116001f659c901001001384309ad000100e98)))) (.cut .s 0 (.cut .s 0 (.cut .s 0 (unpack 100
    0x0000001000fde68bee000fdf58001d659000004375000fe408fe01000fe3f81c0000fe4e800007175000fe5e8fe01000fe5d81c09480901000fdd68750000fe6d82002b65941901000fe8a815099a0000ff218) (unpack 100
    0x0000256419000d6001f01000fce880004375000fcda8fe01000fcd982909320901000fc388480000fce98001f60004f701000fd5f8031000fd518be01000fd508260000fd6083209001f01000fdb880001f4000fdaa8ee01000fda98280901000fd2487109c90000fdb98)) (.cut .s 0 (unpack 100
    0x0000116000004f75000fae88fe01000fae781c0000faf682809000d60051000fb798be01000fb7881809210901000fabb8600000fb8880001f701000fba58001000fb968be1c0000fba680301000fbfd801e01000fbee8180000fbfe8240921901000fb8885d09cd0000fc388) (unpack 100
    0x00000301000f9198b000f91a8150e1a0a006765901000f90b8300000f9458000001000f9708bee000f97e821901000f9618250000f9d5831090007f6001e01000fa398e901000f9d581f0000fa4880043621901000fa65812094109b60000fa9f8))) (.cut .s 0 (.cut .s 0 (unpack 100
    0x004002965901000f77e8120000f7d3800025621901000f80b8120000f84581e0900596419001165901000f87d819095d0000f8f08) (unpack 100 0x00001e01000f6208e000f62e800356590013600051000f6e48be01000f6e38180000f6f1824092d09000616001e01000f7388e901000f70e81f0000f74682192e09820000f77e8)) (.cut .s 0 (unpack 100
    0x00004760017659c000f4fe8002b60301000f587801e01000f5798180000f588824092d0900051000f5968be01000f5958180000f5a3800025701000f5da801e01000f5cd81c0000f5db8280921953099e0000f5f68) (unpack 100 0x000b56001165920001e01000f3de8e000f3eb818091d0940089659001d60013659c91609470000f4908)))))) (unpack 100 0x0)) (.cut .t
    62199 (.cut .t 56859 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (.cut .s 0 (.cut .s 0 (unpack 100 0x0301000f1cf80001f01000f1c18ea110e200000f1d0800001000f2128be01000f2118180000f220824090001000f255801e01000f2488180a00496592409000d6000f1701000f2c080001375000f2b48fe01000f2b382a0000f2c183609219420901000f1b58)
    (unpack 100 0x0421900356000001d75000f1088fe01000f10781c0a21092a0900017701000f12f80000d75000f1228fe01000f12182a0000f1308000002975000f1588fe01000f15781c0000f16582809419650901000f0768a50000f1b58)) (.cut .s 0 (unpack 100
    0x000001000ef2e8bee000ef3b82190001e01000ef7d8e000ef8980001d701000efa380000d75000ef978fe01000ef9682a0000efa48360952090011600176590025659130901000ef208920000f0418) (unpack 100
    0x000013701000edb6800097701000eda98fa120e250000edb780017659003b60011659c94219006b6001000ef0680003d75000eefa8fe01000eef9826092f09370901000ed9d88b0000ef078))) (.cut .s 0 (.cut .s 0 (unpack 100 0x000436219001f600031000ecc48be01000ecc38180000ecd0824092d09008362190047659f901000ec388540000ed838) (unpack 100
    0x00013641920001e01000eb488e000eb55818091d09000001375000eb948fe01000eb9381c0000eba080001e01000ebad8e000ebb981809000d600a7659c9520901000eabe8890000ec388)) (.cut .s 0 (unpack 100
    0x0001f60053659002f60001f01000ea28801e01000ea1d81b0000ea298270930090001f01000ea4180001f75000ea368fe01000ea358290000ea4280001e01000ea808e000ea8d81809000d659580901000e97b8a60000eabe8) (unpack 100
    0x0000001a4e7000e8258000d65920029701000e8b68031000e8ab8be01000e8aa826092b0901000e80c8510000e8b7800035701000e8cf8001a4e150000e8d082190017600001175000e9578fe01000e95681c09250901000e8b685709b80000e9638)))) (.cut .s 0 (.cut .s 0 (.cut .s 0 (unpack 100
    0x004000d659003d600bf701000e762801e01000e75681c09250901000e6b983b0000e763800000e5701000e79e8f000e79f8190e1e0000e7ab8419301000e7f3801e01000e7e88180901000e792853099e0000e7f48) (unpack 100
    0x00000301000e58f8b000e5908150e1a0000e59b800116590001f01000e5fa801e01000e5ee81b0000e5fb80011701000e641801e01000e63681c09470901000e5838820000e642820089659301000e6b9801e01000e6ae8180901000e65982e09c00000e6ba8)) (.cut .s 0 (unpack 100
    0x002000d659000006b75000e4d28fe01000e4d181c0000e4de8003b701000e50d801e01000e50181c09480901000e46885e0000e50e8200ad659001365901000e50d81909870000e56c8) (.cut .t 58425 (.cut .s 0 (unpack 100 0x400035701000e3f3801e01000e3e881c0000e3f4828090001000e40a80000d75000e4008fe01000e3ff8260000e40b8002b659390901000e3ad8)
    (unpack 100 0x00001d701000e32180501000e3168b000e3178150e280a21901000e30b83a0000e3398000011701000e37e8001a4e150000e37f8001365901000e3688320000e3ae83e09)) (unpack 100 0x0)))) (.cut .s 0 (.cut .s 0 (unpack 100
    0x0000001000e1d58bee000e1e08001e01000e2198e901000e1c88320000e2258000716001e01000e25e8e901000e23b81f0000e26982b092004f659001765901000e280819098a0000e2dd8) (unpack 100
    0x000501000e08b801e01000e0808180000e08c8419270000e0d080001f6000d65901000e0e68160000e1138220900011621901000e1298120000e1588009d641901000e16e812093409910000e1c98)) (.cut .s 0 (unpack 100 0x02002965900116000d659c90000d701000e0048051000dff98be01000dff88260000e00580047659001e01000e0698e94909630000e0758) (unpack
    100 0x0000301000de268b000de278150e1a0000de31800051000de538be01000de528180000de5e82409005960013659c90001e01000deab8e000deb682190001d701000df258051000df1a8be01000df198260000df268001e01000df308e942096109c10000df3b8)))))) (unpack 100 0x0))) (.cut .s 0 (.cut .t 56816 (.cut .t 52309 (unpack 100 0x0) (.cut .s 0
    (.cut .s 0 (.cut .s 0 (.cut .s 0 (unpack 100 0x2009565900067701000dd568001000dd4c8be01000dd4b8260000dd578008b6593909003b60001f01000ddd980001f75000ddcf8fe01000ddce8290000ddda83509419410901000dcff8) (unpack 100
    0x0004f6219400296598900101701000dc5180000d75000dc488fe01000dc4782a0a000d659002b600a7659c9440901000dbbb8640000dce98)) (.cut .s 0 (unpack 100 0x0000301000da9b8b000da9c8150e1a0000daa68005365900176006b659c920011659001d659f901000da908560000dba68) (unpack 100
    0x00001000d9698001000d9608be180000d96a82190301000d9a880003b75000d99f8fe01000d99e8260000d9a98001365939090001d701000da11801e01000da0881c0000da128219000d60025701000da90801e01000da8681c092509540901000d9558c60000da918))) (.cut .s 0 (.cut .s 0 (unpack 100
    0x000035701000d85b8001a4e150000d85c8219001160001e01000d8ce8e000d8d8818092109000001f4000d8e38ee01000d8e281b0000d8ed8002f659419310901000d8468880000d9568) (unpack 100
    0x000176000d659003d60049659c90001d701000d7b680001f75000d7ad8fe01000d7ac82a0000d7b780301000d7f480001175000d7ea8fe01000d7e98260000d7f5832090001e01000d8138e000d81e8001000d831801e01000d828818093409a40901000d7128cc0000d8328)) (.cut .s 0 (unpack 100
    0x0007f62190001e01000d6668e000d670800ad6591f092001d65900001375000d6f58fe01000d6f481c09280901000d5f68610000d6fe8) (unpack 100
    0x0000656000008b75000d4fd8fe01000d4fc81c0000d50682809001360017659c901000d4c98490000d55680001000d5918001a4e110000d592800013701000d5b9801e01000d5b081c0a210940013701000d5f6801e01000d5ed81c09210901000d57e87109ca0000d5f78)))) (.cut .s 0 (.cut .s 0 (.cut .s 0 (unpack 100
    0x0000017701000d3dc80001f01000d3d28e000d3d38180e2b0000d3dd8419000d60035659c901000d3c88520000d46782001d659004365901000d47a819097b0000d4ca8) (unpack 100
    0x0000001000d2ad8bee000d2b6821900051000d2fb8be01000d2fa8180000d3058419270901000d2a38500000d340800001000d35d8bee000d3668219006d6001e01000d3ab8e9150901000d35283e099e0000d3b58)) (.cut .s 0 (unpack 100
    0x00001762190501000d21b801e01000d2118180000d21c8008b6592b0901000d1bb8410000d2428001360301000d27c80000d75000d2738fe01000d2728260000d27d83209006b65901000d24184c099d0000d2908) (unpack 100
    0x0000011641901000d09c8120000d0c2800001a4e7000d0fb8001e01000d1188e901000d0e882b094d0000d1218000d62190001e01000d1658e000d16e84191b0901000d121831098e0000d1958))) (.cut .s 0 (.cut .s 0 (unpack 100
    0x0000001000cf9d8bee000cfa68001f01000cfde80001f4000cfd68ee01000cfd58280901000cf9384e0000cfdf8000256001765901000cff18160000d01882209000d6219001e01000d06d8e901000d02982209a60000d0768) (unpack 100
    0x000001e01000ce858e000ce8e82191b0000cec6800010f701000ceea8001a4e150a0011701000cefd80000d75000cef58fe01000cef482a0901000ced88520000cefe85e090400003b75000cf2d8fe01000cf2c81c0901000cf1082b0000cf36800001a4e7000cf5b8003b65901000cf48822095d09ea0000cf938)) (.cut .s 0 (.cut .t 52859 (.cut .s 0 (unpack 100
    0x000013701000ce0c80001000ce028baee1f0000ce0d8001365901000cdf983c0000ce1e820031000ce728be01000ce71818091d09) (unpack 100
    0x0001f01000cd788001000cd708be01000cd6f8250000cd798000001375000cda78fe01000cda681c0000cdb0828090000001f01000cdcb8e000cdcc8180e1d0000cdd58002b701000cde7801e01000cdde81c0901000cdc18530000cde885f09)) (unpack 100 0x0)) (unpack 100
    0x0006160049659200011701000ccd4801e01000cccb81c0000ccd5828092d0900116000001775000cd028fe01000cd0181c0000cd0b8280900119701000cd2f801e01000cd2681c0000cd308000d6592f096409a50000cd668)))))) (unpack 100 0x0)) (.cut .t 52310 (.cut .s 0 (.cut .t 50318 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (.cut .s 0 (unpack 100
    0x0000d60011b701000cbb2801e01000cba981c0000cbb382809200976598901000cb7d8450000cbe8840083659002965901000cbe881909) (unpack 100 0x0000501000ca798baee110000ca838000d65900256001f01000cadc801e01000cad381b09240901000ca718560000cadd8000436001f6592003b6598901000cadc8200000cb5982c09)) (.cut .s 0 (unpack 100
    0x0002960001e01000c9958e000c99e8180942194901000c9688310000c9d38000596001d6590001000ca3c8031000ca348be01000ca338220000ca3d8219310901000c9d284b0000ca4e85709) (.cut .s 0 (unpack 100
    0x0200001000c8f88be01000c8f78180000c9008240900051000c92c8be01000c92b8180000c93580031000c93e8be01000c93d81809400901000c8cc8770000c9468) (unpack 100 0x000035701000c8758001a4e150000c8768000001f75000c8908fe01000c88f81c0a21090001e01000c8a08e000c8a9800136591f0901000c8648730000c8cd8)))) (.cut .s 0 (.cut .s 0
    (unpack 100 0x00000496001e01000c79e8e901000c78481f0000c7a68002f6001f01000c7d9801e01000c7d181b0901000c7b782e095d0000c7da8000d6419001165901000c7eb81909860000c8418) (unpack 100
    0x00000001000c68d8b000c68e8150e1a0a001f01000c6a6801e01000c69e81b0901000c6858480000c6a7800956001f65901000c6b7816096e0000c6d98002301000c72e801e01000c726818091d0000c72f8000001f01000c7378e000c7388180e1d0000c740821901000c72e83609630000c77386f09)) (.cut .s 0 (unpack 100
    0x002501000c5a9801e01000c5a1818091d0000c5aa800616001000c5dc8031000c5d48be01000c5d38220901000c5ba83509620000c5dd804002b659000d60017659c9160000c67482209) (unpack 100
    0x000017701000c49f80004f701000c4978f000c4988190e2c0000c4a08219001f60011659c9490000c4e180001360001e01000c52d8e000c5358180940051000c5708be01000c56f818091d09420000c57884e09))))) (.cut .t 50302 (.cut .t 48438 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (.cut .s 0 (unpack 100
    0x0000d641900013701000c3e98000ad75000c3e28fe01000c3e182a0000c3ea800296593d0901000c3a88530000c40b82006d659001e01000c4768e901000c42c82209) (unpack 100
    0x00053621900001000c2ee8be01000c2ed8180000c2f68001e01000c30e8e9340901000c2b584a0000c316800001f01000c34680301000c33e8b000c33f8150e270000c34782190001e01000c3808e000c3888006b6591f0901000c3368630000c3a886f09)) (.cut .s 0 (unpack 100
    0x0003d600356592001000c2238031000c21c8be01000c21b82209270901000c1c38410000c22480000c5701000c25480301000c24c8b000c24d8150e280000c2558001d659001360011659c901000c2438530000c2b585f09) (unpack 100
    0x0001f600256594301000c1348051000c12d8be01000c12c82209270901000c0d58410000c13580001360029659001164198901000c1548200000c1c482c09))) (.cut .s 0 (.cut .s 0 (unpack 100
    0x0000656001e01000c0108e901000bfe981f0000c018800001a4e7000c028821901000c01881e094d0000c048800000d6001e01000c07e8e901000c06681f0000c08682004765901000c0a681209410000c0d684d09) (unpack 100
    0x004001765901000bf008120000bf2f8000001f01000bf368e000bf378180e1d0000bf3e8001000bf5d801e01000bf568180901000bf2e84f09710000bf5e80000116004f65901000bf7c8160000bf9c8003b6001e01000bfe18e901000bfba81f09450000bfe985109)) (.cut .s 0 (unpack 100
    0x020067659004960059659c9160000be7680000ad6003565901000be958160000beb38000d6219892c0000bf0083809) (unpack 100 0x00006d701000bd458001a4e150000bd46800071701000bd638001000bd5c8be01000bd5b8260000bd648320900956006d659c9650000bd91802001765900436000d659c9160000be1a82209))))) (unpack 100 0x0))) (unpack 100 0x0)))), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_2 : Covered 5 13 ⟨⟨5,5⟩,⟨3,3⟩,⟨3,3⟩,⟨2,0⟩,⟨2,0⟩,⟨8191,9100⟩,⟨30439,118384⟩⟩ :=
  bisect .s 8621 node_13_0 node_13_1

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_3 : Covered 5 13 ⟨⟨5,5⟩,⟨3,3⟩,⟨3,3⟩,⟨2,0⟩,⟨2,0⟩,⟨9101,9636⟩,⟨30439,118384⟩⟩ := by
  refine ⟨(.cut .s 0 (.cut .s 0 (.cut .t 48438 (.cut .s 0 (.cut .t 46702 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (.cut .s 0 (unpack 100
    0x000053701000bc6380501000bc5c8b000bc5d8150e280000bc648219000d600003d75000bca78fe01000bca681c09250901000bc5586a0000bcae80301000bcdb80301000bcd48b000bcd58150e240000bcdc82194001e01000bd2e8e9110901000bccd85209) (unpack 100
    0x0001160301000bba18031000bb9b8be01000bb9a8220a270924194901000bb768400000bbcf80000001000bbf38b000bbf48150e1a0000bbfb8002f659007f60001000bc4e8be01000bc4d81809210901000bbec85c0000bc5586809)) (.cut .s 0 (unpack 100
    0x000001a4e7000baa8800013701000bac5801e01000babe81c0000bac68280900043701000bad4801e01000bacd81c0000bad58004f6592f0901000ba9987a0000baf18000176419001f600b3659c901000bb0e8200000bb7682c09) (unpack 100
    0x000176419006162198901000b9bf81c0000ba1680000a3701000ba4180501000ba3a8b000ba3b8150e280000ba428000d659200136598901000ba3384f0000ba9985b09))) (.cut .s 0 (.cut .s 0 (.cut .s 0 (unpack 100
    0x0000017701000b9688001a4e150a0107701000b977801e01000b97081c0901000b95a8440000b97880301000b9a28001a4e110000b9a38001d65901000b99482e09820000b9c08) (unpack 100 0x0000976007f701000b91280001f4000b90c8ee01000b90b8290901000b8e783c0000b9138002b6001e01000b9368e901000b91281f096b0000b93e8)) (unpack 100
    0x002001e01000b8368e901000b81181b0000b83d8000301000b8438baee110000b84b80017701000b867801e01000b86081c0901000b83d84709720000b86880000356001165901000b8838160000b8a080000059701000b8c38fa120e170000b8cb821901000b8bd83009560000b8e886209)) (.cut .s 0 (unpack 100
    0x00301000b74d801e01000b7468180000b74e8000d65940051000b78d8be01000b78c818091d094c0000b79380020065701000b7cb801e01000b7c581c0901000b7af82b0000b7cc8000000d75000b7ef8fe01000b7ee81c0000b7f684192b09660000b81287209) (unpack 100
    0x00301000b67c80006d701000b6758f000b6768190e280000b67d821900000c775000b69f8fe01000b69e81c0000b6a6800116592f096a0000b6c180000001375000b6e58fe01000b6e481c0000b6eb8219003d60017659c9390000b74084509))))) (.cut .t 46702 (.cut .t 45108 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (.cut .s 0 (unpack 100
    0x0400a3659200896598901000b59f81c0000b5f2800001000b6158bee000b61b8001f6590025600002975000b6688fe01000b66781c09250901000b60e85209) (unpack 100
    0x000ad6001d65900001000b5038be01000b5028180000b5098007f6592b0901000b4d38450000b52580000d600136590001000b58480001175000b57e8fe01000b57d8260000b58580029659390901000b5408530000b5a085f09)) (.cut .s 0 (unpack 100
    0x0000000d701000b40f8f000b4108190e1e0000b41680083659002f62198901000b4088450000b4598040301000b48f80010775000b4898fe01000b4888260000b4908320920051000b4cd8be01000b4cc818091d0901000b4758620000b4d386e09) (unpack 100
    0x0000006d701000b3478f000b3488190e1e0000b34e8000000d75000b3628fe01000b36181c0a2109001d60017659c901000b3408670000b3908000000a7701000b3b18f000b3b28190e1e0000b3b88000001f4000b3c08ee01000b3bf81b0000b3c682709400116598901000b3ab8690000b40987509))) (.cut .s 0 (.cut .s 0 (unpack 100
    0x002001f01000b2a1801e01000b29b81b0901000b27a82a0000b2a280001000b2ae8001a4e110000b2af841901000b2a182a09640000b2c98000301000b2f080001f01000b2ea8e000b2eb8180e270000b2f18001e01000b2f88e901000b2e384d0000b2fe80011621901000b318812096f0000b34087b09) (unpack 100
    0x0000b36501000b1dd80000d75000b1d78fe01000b1d68260901000b1b68390000b1de8000d6001e01000b1fe8e901000b1dd81f09680000b205800241901000b21e8e000b2398001360011701000b27a8001000b2748be01000b2738260901000b25383909550000b27b86109)) (.cut .s 0 (unpack 100
    0x00047621900b56000d659c9160000b1418000011621901000b15b8120000b1768006d6001e01000b1b08e91509370000b1b684309) (.cut .s 0 (unpack 100 0x00001f01000b0a780001f4000b0a18ee01000b0a08280000b0a880001f01000b0b4801e01000b0ae81b0000b0b5827090001f01000b0da80003575000b0d58fe01000b0d48290000b0db800976593c099f0000b0f58)
    (unpack 100 0x000029701000b04080301000b03a8b000b03b8150e280000b041800011701000b05a8051000b0558be01000b0548260000b05b832092001d65989740000b0818)))))) (unpack 100 0x0))) (unpack 100 0x0)) (.cut .t 45109 (.cut .s 0 (.cut .t 43603 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (.cut .s 0 (unpack 100
    0x000136003b659000006775000afa28fe01000afa181c0000afa88001f6592f0901000af768490000afc2800596000d6590001000b01a80000d75000b0158fe01000b0148260000b01b80035659390901000afdb85309) (unpack 100
    0x000001000aec08bee000aec68001165942194901000aeb982f0000af058000151701000af2a800115701000af248f000af258190e2c0000af2b80003b701000af3680006d75000af318fe01000af3082a0000af378360924194901000af1e8820000af7688e09)) (.cut .s 0 (unpack 100
    0x0000d60001e01000ae1e8e000ae25818090071600000d75000ae448fe01000ae4381c09250901000adff8540000ae4980004f6000bf701000ae7b8001000ae768be01000ae758260000ae7c8320900017701000aea08001000ae9b8be01000ae9a8260000aea180025659390901000ae628820000aeba88e09) (unpack 100
    0x000001000ad4680301000ad408b000ad418150e240000ad478219000d65901000ad3a8440000ad6c8000010d701000ad718f000ad728190e1e0000ad788009565901000ad6b83b098f0000ad908000676003d6590001f01000ade6801e01000ade081b0000ade782192a0901000ada88440000ae0085009))) (.cut .s 0 (.cut .s 0 (unpack 100
    0x0000301000ac898baee110000ac9080001e01000ac968e000ac9d81809001760013659c901000ac848510000acc180000011701000acd88001a4e150000acd9821901000accd82e0000acfe80011b701000ad098000a3701000ad038fa120e250000ad0a8002f65901000acfe84209800000ad2e88c09) (unpack 100
    0x0000136002b65901000abcf8160000abe8820013701000ac0b801e01000ac0681c0901000abf382b09510000ac0c8000053641901000ac178120000ac48820001000ac728be01000ac718180901000ac4882709490000ac7885509)) (.cut .s 0 (unpack 100
    0x00000001375000ab238fe01000ab2281c0000ab28800256592f0000ab358001f621901000ab4081209510000ab5880000002b75000ab6a8fe01000ab6981c0000ab708000d6590011641989390000abc484509) (unpack 100
    0x0200025701000aa77801e01000aa7181c0000aa7882809000001f4000aa7e8ee01000aa7d81b0000aa838270900017701000aa9a801e01000aa9581c0000aa9b8001e01000aaa08e93809940000aaa6804003d659001d60061659c9160000ab1082209))))) (.cut .t 43581 (.cut .t 42205 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (.cut .s 0 (unpack 100
    0x0000301000a9aa8b000a9ab8150e1a0000a9b08000d659000001175000a9ce8fe01000a9cd81c0000a9d38002b6592f0901000a9a586a0000a9eb800001a4e7000a9f68219004764198901000a9ea82809) (unpack 100
    0x00301000a9028001a4e110000a9038219004364198901000a8f78340000a93d800011600115701000a95e801e01000a95981c0000a95f8280900176008b659c901000a93c8490000a98e85509)) (.cut .s 0 (unpack 100
    0x0005360001e01000a8688e000a86e81809200b56598901000a84b8350000a89080000d60035659002f600002f75000a8db8fe01000a8da81c09250901000a89083f0000a8e084b09) (unpack 100
    0x002002965941901000a77f8150000a7c3800496501000a7e58031000a7e08be01000a7df8220901000a7c3835095a0000a7e680000301000a7ea8b000a7eb8150e1a0000a7f08000d659200001f4000a82f8ee01000a82e81b09200901000a7e585b0000a83586709))) (.cut .s 0 (.cut .s 0 (unpack 100
    0x00000d6001165901000a6d68160000a7048001f6004f65901000a70e816093c0000a726800241901000a7308e000a7478003b60191701000a77f801e01000a77981c0901000a75182f094b0000a78085709) (unpack 100
    0x000256003565900176001e01000a6788e901000a66881f092f0000a67e80000011701000a69480001f01000a68e8e000a68f8180e2b0000a695821901000a6888440000a6a0800136009d65901000a6aa816096a0000a6d787609)) (.cut .s 0 (unpack 100
    0x0000003575000a5918fe01000a59081c0000a59682190301000a5cd8001000a5c88be180000a5ce841901000a5c183109600000a5d880000001a4e7a001000a5f880013975000a5f48fe01000a5f38260901000a5e383e0000a5f98006560043659c9580000a63086409) (.cut .s 0 (unpack 100
    0x0000001d75000a5458fe01000a54481c0000a5498000009775000a5508fe01000a54f81c0000a5558280920011659895e0000a58b8) (unpack 100 0x040000d701000a4f28031000a4ee8be01000a4ed8260000a4f38320900136590301000a52880001f4000a5248ee01000a5238250000a5298000d65938097a0000a5358)))))) (unpack 100 0x0))) (unpack 100 0x0))) (.cut
    .s 0 (.cut .t 42184 (.cut .s 0 (.cut .t 40870 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (.cut .s 0 (unpack 100
    0x0001360001e01000a44b8e000a4508180942194901000a43b8310000a4868000002f701000a48b8f000a48c8190e1e0000a4918000d659000009575000a4ad8fe01000a4ac81c0000a4b18501000a4c780000d75000a4c28fe01000a4c182609520901000a48689109) (unpack 100
    0x04219000004775000a3ab8fe01000a3aa81c0a210900001000a3cb8be01000a3ca8180000a3d080017701000a3e5801e01000a3e081c09440901000a37a87b0000a3e6802007165900001000a40b8be01000a40a8180000a410800296592b0901000a3e58410000a42684d09)) (.cut .s 0 (unpack 100
    0x0003d6000d659200976598901000a2dc8200000a33080007f6001d65900116001e01000a36b8e9150901000a33b82f0000a37083b09) (unpack 100
    0x002000000d75000a2458fe01000a24481c0a21090017701000a2688031000a2648be01000a2638260901000a22985a0000a269800296001765901000a26881609800000a293800089600116592001e01000a2cd8e9110901000a29d82b0000a2d183709))) (.cut .s 0 (.cut .s 0 (unpack 100
    0x0000256001e01000a1a88e901000a18e81f0000a1ae800001000a1c88beea006565901000a1c282209510000a1d880000d6008365900a764198901000a1ec8200000a22a82c09) (.cut .s 0 (unpack 100 0x002000d65901000a1508120000a170800013701000a17980001f01000a1758e000a1768180e2b0000a17a800b365901000a170848096a0000a18f8) (unpack 100
    0x00001d6007f701000a0fe80001d75000a0fa8fe01000a0f982a0901000a0ea83d0000a0ff821900011701000a13180001f01000a12d8e000a12e8180e2b0a00002575000a1388fe01000a13781c0901000a12885a09aa0000a13d8))) (.cut .s 0 (unpack 100
    0x000001f01000a05c8001000a0578be01000a0568250000a05d8419340000a06680301000a07a8001000a0768be01000a0758220000a07b80035701000a0988001000a0948be01000a0938260958099c0000a0998000116002b6594002f65901000a0cb81209220000a0e082e09) (unpack 100
    0x020001e010009fc08e0009fc5818090017659000d6003b659c9320000a001800001e01000a0068e000a00b8005965920031000a0438be01000a042818091d09400000a04884c09))))) (.cut .t 40871 (.cut .t 39645 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (.cut .s 0 (unpack 100
    0x0400296590001f010009f3880010009f348be010009f3382500009f39800116593809010009f1084e00009f4d820071659001337010009f92801e010009f8e81c00009f93800136592f09010009f6084509) (unpack 100
    0x000001a4e70009e7d8006b65921900116001e010009eb38e91509010009e7383e00009eb88000001a4e70009ed682190000d7010009efd801e010009ef881c00009efe8002b6592f09010009ecb85100009f1185d09)) (.cut .s 0 (.cut .s 0 (unpack 100
    0x0000000d7010009e1f8f0009e208190e1e00009e258419004760010009e68800049750009e658fe010009e64826092f09010009e1a86a00009e698) (unpack 100 0x0000137010009de98001a4e1500009dea80001f010009df380000d750009def8fe010009dee82900009df4835090017621989010009de086e00009e118)) (unpack 100
    0x020011659000d65900136004f659c9010009d3b82700009d7f800001d60010009daf800017750009dab8fe010009daa82609010009d8883900009db08003b6419010009daf812095b00009dd686709))) (.cut .s 0 (.cut .s 0 (unpack 100
    0x0000116001e010009cc38e9010009cab81f00009cc88000010009ccd8bee0009cd18000d659010009cc8829095800009ce580000836219010009ce581200009d01800001a4e7a0017659010009d1581b093d00009d2884909) (.cut .s 0 (unpack 100
    0x00000137010009c5e803010009c598baee1f00009c5f8000107750009c6e8fe010009c6d81c09010009c5585500009c71800001a4e7a419010009c85817097c00009c988) (unpack 100
    0x0001360000025750009c218fe010009c2081c00009c268280921900010009c41800010009c3d8b0009c3e8150e2400009c428001f010009c55801e010009c5081b09010009c38859099100009c568))) (.cut .s 0 (unpack 100
    0x0002f60001e010009b938e0009b988180903010009baa8001a4e110a219010009ba1823094800009bb58004002b659010009bbe81200009bd08001f60049659c92c00009c0083809) (unpack 100
    0x000956219000497010009b0b80010009b078be010009b0682600009b0c83209006165010009b27801e010009b238180921096300009b288000010009b39801e010009b3681800009b3a80001f010009b4380510009b3f8be010009b3e82500009b448310900136219896300009b7386f09))))) (unpack 100 0x0))) (unpack 100 0x0)) (.cut .t 39627 (.cut .s 0 (.cut .t
    38489 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (.cut .s 0 (unpack 100 0x0001d6009d659000d641989010009a5182000009a9380017621900b363010009aca801e010009ac6818092109010009a9283709) (unpack 100
    0x000001a4e700099b680005100099ce8be0100099cd818000099d182409003565900136000d659c90100099ad85800009a088000b5600656592002b65989010009a0882000009a4082c09)) (.cut .s 0 (unpack 100 0x020013659001d62198901000992581c0000996e8000596007f65900116001f659c9010009976824000099a583009) (unpack 100
    0x0000676000d659003570100098c180014b7500098be8fe0100098bd82a0901000988c844000098c28000100098ca8001a4e11000098cb8008b6590100098c182e0982000098e6800017641900476000d659c90100098ee8200000991d82c09))) (.cut .s 0 (.cut .s 0 (unpack 100
    0x000501000980f80001000980a8baee1b000098108002f6590100098068380000982184001e0100098408e901000983281b0963000098458000013701000985f8001a4e1500009860821900010009879801e0100098768180000987a8001f6592b0901000985685d0000988d86909) (unpack 100
    0x000000001000977d8b000977e8150e1a0a000d701000978a801e01000978681c090100097788490000978b8001f01000979c801e01000979881b09740000979d82000d6590100097ae8120996000097c0800400256590100097d0812000097ec8200536590100097eb81209340000980684009)) (.cut .s 0 (unpack 100
    0x00001e0100096e88e00096ed82190000d7010009706800100097038be010009702826000097078320940071659895b00009733802003b659000bf70100097678001a4e15000097688003d65901000975e832093e0000977084a09) (unpack 100
    0x00001770100096618001000965e8be1c000096628000d65900049701000967b800100096788be0100096778260000967c8320920017659896f000096968000000137500096ac8fe0100096ab81c000096b084190049650100096e4801e0100096e081809210950000096e585c09))))) (.cut .s 0 (.cut .t 38480 (.cut .t 37929 (unpack 100 0x0) (.cut .s 0 (.cut .s 0
    (unpack 100 0x00001370100095e0800100095dd8be1c000095e1800000977500095e68fe0100095e581c000095e98280940013659890100095d8868000096038000116003565901000960b8160000962e80000d70100096368030100096328b00096338150e28000096378001d65901000962e845096b09) (unpack 100
    0x000000011701000954b8f000954c8190e1e000095508001365901000954783b00009561800256594e00009569800001f01000957a8001a4e140000957b800116590100095718310000958383d0902001e0100095a98e901000958b81b000095ae80009562190100095ae812000095d081e094909)) (.cut .s 0 (unpack 100
    0x00000100094b48be0100094b3818000094b88000100094d0801e0100094cd818000094d1824092194f000094e28000296009d659c00094fb8160900001d70100095038001397500095008fe0100094ff82a00009504800676593d0000951580007f6005365901000952581600009536822096f09) (unpack 100
    0x020301000943a801e0100094368180000943b8240900001f400094508ee01000944f81b09480000945380001162198000946d8120900001f01000947d80001f400094798ee0100094788280000947e8419370000948680000001f7500094928fe01000949181c000094968000d6592f000094b083b098209)))) (unpack 100 0x0)) (.cut .t 37913 (.cut .t 37374 (unpack 100
    0x0) (.cut .s 0 (.cut .s 0 (unpack 100 0x00000100093988bee000939d8008965921901000939582c000093be80000d600b56590100093ce816000093e882209050100093ef8001a4e11000093f0800000117500093fd8fe0100093fc81c0a21090000100094058be0100094048180000940883010009418801e0100094158180940090100093e789009) (unpack 100
    0x0020001000931e8be01000931d8180901000930882700009321800137010009339801e01000933681c09530000933a80006b6001f6590100093398160000935b8220900000d64190100093638120000937482001765901000937b81209340000938d84009)) (.cut .s 0 (unpack 100
    0x00004f6000d659c0009298830100092a7801e0100092a38180932000092a880400976590100092b7812000092c881e09000000100092dd8be0100092dc818000092e08006d6592b000092f08002b6001000930880001d7500093068fe010009305826090100092f083909740000930988009) (unpack 100
    0x0000001f0100092018ea110e1600009206800176590051000921a8be01000921981809450000921e80200296598000924681209000136219800092678003010009276800100092738be010009272822000092778001000927e8031000927b8be01000927a82209540000927f860097609)))) (unpack 100 0x0)))) (unpack 100 0x0)))), ?_⟩
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_4 : Covered 5 13 ⟨⟨5,5⟩,⟨3,3⟩,⟨3,3⟩,⟨2,0⟩,⟨2,0⟩,⟨9637,10238⟩,⟨30439,118384⟩⟩ := by
  refine ⟨(.cut .s 0 (.cut .s 0 (.cut .t 37374 (.cut .s 0 (.cut .s 0 (.cut .t 36854 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (unpack 100 0x00003b6001d6590100091868160000919e800030100091a18baee11000091a6841901000919e82a0950000091b680000001170100091c98fa120e170a00256590100091c682d000091d68002f600476590100091e6816095309)
    (unpack 100 0x0000356219010009107812000091188001165925000091278000025701000912e8001000912b8be1c0000912f8001f01000913e8001000913b8be01000913a8250901000912685b0000913f8670900061641901000914e8120000915e80003d621901000916e8120000918681e094009)) (.cut .s 0 (unpack 100
    0x0001360003100090968be0100090958180000909982409001165934000090a1804001d6590100090a8812000090b881e090000002f7500090c58fe0100090c481c000090c882192b000090e0800003100090e48be0100090e3818000090e8800296592b00009100837097209) (unpack 100
    0x0000010008ff98bee0008ffe8000000d7500090118fe01000901081c000090158280900656594b0000902580000d62198000903c8120900001f010009043803100090408be01000903f825000090448004365938000090538000013701000906a801e01000906681c0000906b82192b00009072837097f09)))) (.cut .t 36854 (.cut .t 36344 (unpack 100 0x0) (.cut .s 0
    (.cut .s 0 (unpack 100 0x0001f60001e010008f868e0008f898180900117010008fa080001f40008f9e8ee010008f9d82909010008f7a85800008fa18040083659010008fa881200008fb881e090000d6219010008fc081200008fd080003010008fda8b0008fdb8150e1a00008fde80013659010008fd6837095909) (unpack 100
    0x02002f6590011659f0008f1780200117010008f3d801e010008f3981c09010008f2682b00008f3e8370900001763010008f54801e010008f5081809010008f3d82b00008f558400001f750008f688fe010008f6781c09010008f5482b096600008f6b87209)) (.cut .s 0 (unpack 100
    0x0002560029659000d6591300008e9e80006765010008ebb801e010008eb8818092100008ebc82d090000a360013659010008ec381600008ed38000010008ede8beea00010008ee68be010008ee581809010008ed9837095d00008ee986909) (unpack 100
    0x0003b6005965900116591300008e168000976001f010008e34801e010008e3081b092400008e358300900001f010008e4a800089750008e478fe010008e4682900008e4b82194000049750008e6d8fe010008e6c81c0921095d00008e7086909)))) (unpack 100 0x0))) (.cut .s 0 (.cut .t 36336 (.cut .t 35845 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (unpack
    100 0x000536000000d750008d8d8fe010008d8c81c00008d90828090011659010008d7984200008d988000496219010008d9e81200008dbd81e090004f6000d659010008dbc81600008dda800176219010008de1812093809) (.cut .s 0 (unpack 100 0x003010008d4d80010008d498be1800008d4e8219010008d4683100008d55804000d659010008d6381200008d7981e09)
    (unpack 100 0x0000010008d0a800010008d068baee1b00008d0b80010008d11801e010008d0e81809010008d0384d00008d1282195c00008d2180001363010008d36801e010008d3381809010008d2082b00008d3783709))) (.cut .s 0 (.cut .s 0 (unpack 100
    0x0400bf65980008cdf80000001f750008ce38fe010008ce281c00008ce68001f010008cfc801e010008cf881b094700008cfd85309) (unpack 100 0x000ad600116590010008ca4801e010008ca0818092800008ca580001257010008cb28000837010008caf8f0008cb08190e2c00008cb38219010008cab84500008cba85109)) (unpack 100
    0x0003d6219000025750008c2d8fe010008c2c81c092800008c3080000e37010008c3780001f40008c348ee010008c3382900008c38800510008c428be010008c41818095100008c4685d090003b6000d659c0008c5c80001d641980008c78812092c09)))) (unpack 100 0x0)) (.cut .t 35845 (.cut .t 35355 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (.cut .s 0
    (unpack 100 0x04001e010008bdd8e9010008bd181b00008be08200310008c018be010008c0081809010008be882709) (unpack 100 0x000000677010008b958f0008b968190e1e00008b988000d6595010008bb5800029750008bb28fe010008bb182609010008b9186500008bb68000010008bc38001a4e110a008b659010008bbd82700008bcb83309)) (.cut .s 0 (unpack 100
    0x0000010008b5f8001517010008b5c8f0008b5d8190e2800008b608000011750008b6a8fe010008b6981c09010008b5885e00008b6e8009d6004f659010008b6e816098400008b838) (unpack 100 0x00001e010008b158e0008b188001165900000d750008b318fe010008b3081c093f00008b358000176219010008b4381200008b5881e09))) (.cut .s 0 (unpack 100
    0x0400000ef750008aab8fe010008aaa81c00008aae828092193000008ac48005010008aca800011750008ac78fe010008ac682600008acb800356593900008ae084509004219010008ae68e0008af5800136001f659010008afc816093200008b0a83e09) (.cut .s 0 (unpack 100
    0x02000510008a738be010008a7281800008a768240900436593000008a8580000d600137010008a98801e010008a9681c092500008a9983109) (unpack 100 0x000010008a218000617010008a1e8f0008a1f8190e2800008a2282190010008a36800013750008a348fe010008a33826096100008a378000256003d659c0008a5a81609))))) (unpack 100 0x0)))) (unpack 100
    0x0)) (.cut .t 35355 (.cut .s 0 (.cut .s 0 (.cut .t 34896 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (unpack 100
    0x000030100089af8b00089b08150e1a000089b3841900116590100089ac83a000089c880200003b7500089d98fe0100089d881c090100089c882b000089dd8370900000100089ee8beea00136590100089ea822000089f8800010008a0d80010008a098be1800008a0e8002b659010008a06835096709) (unpack 100
    0x002000d701000894b801e01000894881c0901000893682b0000894c800116593e0000895380006d600176590100089598160000896882209000136001e0100089868e901000896e81f00008989800049650100089a5801e0100089a18180901000898982b000089a6837096609)) (.cut .s 0 (unpack 100
    0x00001e0100088c08e00088c38419005365922000088e680000100088eb801e0100088e8818000088ec800616592b000088f98370900001e0100088fd8e000890082191b0000890e804001e0100089268e901000891b81b00008929827095209) (.cut .s 0 (unpack 100
    0x003010008893801e010008890818000088948001f01000889a800100088978be010008896825094d0000889b800001e0100088a58e00088a88009570100088bc803100088b98be0100088b88260942000088bd84e09) (unpack 100 0x0008360001f701000885d8000df75000885a8fe01000885982a0000885e83609000d6594600008871802001f6598000888681209))))) (.cut .t
    34883 (.cut .t 34438 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (unpack 100 0x0000001f0100087da8e00087db8180e1d000087de82194190100087d7839000087f88000001a4e7000880d8000d6590100088068220000881a82e09200176590002b7010008835801e01000883181c0000883684192b0901000881984109) (.cut .s 0 (unpack 100
    0x00001d600001d7500087b98fe0100087b881c090100087af82f000087bd800896002b6590100087c38160955000087d08) (unpack 100 0x00000d60053701000877980002f7500087778fe01000877682a0901000876683d0000877a80031000878b8be01000878a81809650000878e80200bf65901000878e812000087a881e09))) (.cut .s 0 (.cut .s 0 (unpack 100
    0x00004f6002565901000873e8160000875280001f010008758800100087568be1b000087598219010008751834095a000087668) (unpack 100 0x000001e0100087008e000870382191b000087098000d6592e00008717800001000872a80001370100087278f00087288190e280000872b83010008730801e01000872e8180901000872485a0000873186609)) (.cut .s 0 (unpack
    100 0x00001e0100086c58e00086c880001f0100086ce801e0100086cb81b000086cf8270900100086e1803100086df8be0100086de8220969000086e2800011970100086ef80001f400086ed8ee0100086ec829000086f0800136593c000086f684809) (unpack 100
    0x0400010008693801e0100086908180000869482409013370100086a0801e01000869e81c0949000086a18000116002b659c00086b581609))))) (unpack 100 0x0))) (.cut .s 0 (.cut .t 34432 (.cut .s 0 (.cut .t 34213 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x0001f6301000862b801e01000862881809210000862c80067659000167701000863f80000d701000863c8f000863d8190e2c000086408419010008638845000086468510920017659000d6219891209) (unpack 100
    0x00001a4e700085ab80001e0100085bb8e00085be81809219000176001e0100085db8e915000085de82109000a36001e0100085ee8e915000085f18000476002f659c000860c816093b09))) (.cut .t 34213 (.cut .t 33984 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x02001e0100085488e901000853e81b0000854b80011659000001a4e7a21901000856581700008571823090001d60013659010008578816000085858003d6001e0100085a18e915093b09) (unpack 100
    0x0001d6001e0100084d08e915000084d3841920083659890001360065659c00085128000d65900001170100085258000177500085228fe01000852182a0000852680047701000853180001f4000852f8ee01000852e82909630a68098909))) (unpack 100 0x0))) (unpack 100 0x0)) (.cut .t 33984 (.cut .s 0 (.cut .t 33771 (unpack 100 0x0) (.cut .s 0 (unpack
    100 0x000013701000846180001f4000845f8ee01000845e829000084628219380000846880001e0100084718e000847581809000116002b6590100084808160000848e82209040017659010008499812000084ae80001770100084b38001a4e15000084b482190100084ad82e095009) (unpack 100
    0x0000c570100083f180000d70100083ee8f00083ef8190e2c000083f2800496593f000083f88003565900061641980008418812090000d6001e01000842d8e91500008430800476590006b60089659c0008456816094209))) (.cut .t 33766 (.cut .t 33550 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x0000d60010008395800100083928be010008391822092b00008396800296590001360000297500083ab8fe0100083aa81c090100083a182f000083ae83b0920001e0100083c98e00083cd818094219492309) (unpack 100
    0x0001f6003b659c000831b80001f01000832d80001f4000832a8ee0100083298280000832e8340902001f01000833f80001375000833d8fe01000833c829092e0000834083a0904007f659800083518001d659000001a4e01000836d81100008370800006175a8e010008373815093600008376842095f09))) (unpack 100 0x0))) (unpack 100 0x0)))) (unpack 100 0x0))) (.cut
    .s 0 (.cut .t 33539 (.cut .s 0 (.cut .s 0 (.cut .s 0 (.cut .t 33333 (unpack 100 0x0) (.cut .s 0 (unpack 100 0x00536219001365900001f0100082d18000117500082cf8fe0100082ce829000082d2800c16593c000082de848090200001f4a7e0100082ed814090100082de823000082f0800a7600176590100082f0816094909) (unpack 100
    0x02419400082418000d65900059621980008266812090001764198000828380001e0100082868e0008289818090030100082958000677500082928fe010008291826000082968000d659390000829b845097709))) (.cut .t 33328 (.cut .t 33125 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (unpack 100
    0x0043600017701000821d8031000821a8be0100082198260000821e83209030100082288001a4e110a001f01000822f80000d75000822d8fe01000822c8290901000822384d09) (unpack 100 0x00000100081d38be0100081d2818000081d6800256592b000081e1821900a360001000820580000d7500082038fe01000820282600008206832093b09)) (unpack 100
    0x02501000817680001375a8e01000817481f092400008177841900001e0100081868e0008188800001f4a7e01000818b81409300000818e83c090000d701000819a803100081988be0100081978260000819b80029659000d6590006b6001e0100081cd8e915000081d0821096509))) (unpack 100 0x0))) (.cut .s 0 (.cut .t 33113 (.cut .t 32909 (unpack 100 0x0) (.cut
    .s 0 (unpack 100 0x0001e0100080fe8e000810180071659009565900001e0100081218e00081258003d6591f0000813082b090008b6219010008130812000081428001d6001e0100081568e901000814e81f094109) (unpack 100
    0x00001a4e700080938000100080a4801e0100080a1818000080a582409001d65904219400080c88e90000d6001e0100080d68e915000080d88001765900116419893209))) (unpack 100 0x0)) (.cut .t 32904 (.cut .t 32708 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x0002564198000803d8219005960001e0100080618e00080658180921090002f621901000806a812000080768000d6001165901000807b816093809) (.cut .s 0 (unpack 100 0x200031a4e01000800b8110000800e81d09000177010008019803100080178be0100080168260000801a83209000136001e0100080288e9150000802b82109) (unpack 100
    0x000000f17010007fc68f0007fc78190e1e00007fc982192d00007fd6800010007fda801e010007fd881800007fdb824090001e010007fe38e0007fe680002b7010007ff7801e010007ff581c00007ff8828094409)))) (unpack 100 0x0)))) (.cut .s 0 (.cut .s 0 (.cut .t 32709 (.cut .t 32504 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x003010007f6e8000957010007f6c8f0007f6d8190e2800007f6f800257010007f74801e010007f7181c09010007f6885e00007f75841902001d7010007f90801e010007f8e81c092100007f9182d090000d65010007fa7801e010007fa581809010007f9c82b00007fa88009d60011659010007fb3816095109) (.cut .s 0 (unpack 100
    0x00001e010007f2e8e0007f308001f010007f3c800025750007f398fe010007f38829094500007f3d8000001f40007f4a8ee010007f4981b00007f4d82709001760011659c9) (unpack 100 0x00001a4e70007efe821900010007f1980001f4a7e010007f1781e00007f1a82a09000356001e010007f288e91500007f2b82109)))) (unpack 100 0x0)) (.cut .t 32504 (.cut .t
    32304 (unpack 100 0x0) (.cut .s 0 (unpack 100 0x00011600117010007ea98001a4e010007ea781f09010007e9e83200007eaa8001d659040010007ecb80003b750007ec98fe010007ec882609010007ec083500007ecc841090001f60013659010007ed081600007edd82001e010007ef68e911093709) (unpack 100
    0x0000d6003d7010007e40801e010007e3e81c092500007e418001765903010007e5680001775a8e010007e5481f00007e57800010007e67801e010007e6581800007e6882409530902003d65980007e7880001e010007e808e0007e83818090400bf6598ab93b09))) (unpack 100 0x0))) (.cut .s 0 (.cut .t 32304 (.cut .t 32118 (unpack 100 0x0) (.cut .s 0 (unpack
    100 0x00001e010007ddb8e0007dde8001e010007de08e92800007de38000d659020029659010007df881200007e0581e09000656008b659010007e0e81600007e208200001d75a8e010007e2d81509010007e1f824094a09) (unpack 100
    0x0001d6001f659c0007d8182190004363010007d9c801e010007d99818092100007d9d82d090002b621980007db2800256590000177010007dcd80001f40007dcb8ee010007dca82900007dce8419380a3d095a09))) (unpack 100 0x0)) (.cut .t 32112 (.cut .s 0 (unpack 100
    0x00b36419003d659001160013659c920001f010007d4a801e010007d4881b00007d4b82709419000d60061659c93d09010007d098) (unpack 100 0x02006765900001a4e010007cbb81100007cbe81d092001765989001d6000001375a8e010007ce681500007ce9821090001f7010007cee80001f4a7e010007cec82200007cef82e0900256006b659c96a09010007ca38ab00007d098))
    (unpack 100 0x0))))) (unpack 100 0x0)) (.cut .t 31902 (.cut .s 0 (.cut .s 0 (.cut .s 0 (.cut .s 0 (unpack 100 0x004f6009d659000537010007c68801e010007c6681c00007c69828094006d65989003b6000d65900010007c98801e010007c9681800007c9980001a4e010007c9b8110939094909010007c498) (unpack 100
    0x024190000d7010007bff801e010007bfd81c00007c00828090013600001a4e010007c168110a16091f09001160001d7010007c2e80001775a8e010007c2c82300007c2f82f09219000b57010007c3e80002975a8e010007c3c82300007c3f8000d65936097509010007be98d600007c498)) (.cut .s 0 (unpack 100
    0x0001f600a76590001f010007ba0801e010007b9e81b00007ba182709001d60097659c90001e010007bb88ea21900031a4e010007bcd81100007bd081d09002b601517002f75a01e010007be88190922095b09010007b8c8ae00007bea8) (unpack 100
    0x00000010007b2b8b0007b2c8150e1a00007b2e8008965900136594003b65989200536590011659000d6219891909010007b2886500007b818))) (.cut .s 0 (.cut .s 0 (unpack 100
    0x00000010007ace8b0007acf8150e1a00007ad18001365900a3659000d6002b659c9000597010007b0580001f40007b038ee010007b0282900007b0680001f7010007b0f801e010007b0d81c00007b1082809200137010007b1e8001a4e010007b1c81f0924098909010007acc8d900007b1f8) (unpack 100
    0x0002f600c16592190001f010007a94801e010007a9181b00007a95800bf6592e092000d65900031a4e010007ab581100007ab881d0900010007ac18001a4e010007abf81b00007ac28000d7010007ac7801e010007ac581c0947097409010007a708c300007ac88)) (.cut .s 0 (unpack 100
    0x020013659000177010007a2880001f4a7e010007a2682200007a2982e09000d60001e010007a368e0007a38818092109006d60000013750007a4a8fe010007a4981c00007a4d82809004965900116419894209010007a158af00007a6b8) (unpack 100
    0x00001f64190029659200100079dd801e0100079db818091d090100079b083a000079de800716000d6594190001e0100079fe8e0007a00800116591f090100079dd83c098600007a108)))) (.cut .s 0 (.cut .s 0 (.cut .s 0 (unpack 100
    0x000011621900436590001e0100079808e00079838002f6591f0901000796083c00007988803010007991800100079908be180000799280017659003562198901000798d83f098b000079b08) (unpack 100
    0x0020301000790b801e0100079098180000790c82409001f659403001f4a7e01000792c8140919090100078fd8570000792e80000100079368bee000793880025659219002b641989010007933836099d000079568)) (.cut .s 0 (.cut .t 30974 (.cut .s 0 (unpack 100
    0x00001a4e700078d680001170100078e480000d7500078e28fe0100078e182a000078e5836090049659000001f4a7e0100078f0814000078f38003b65927090100078d08) (unpack 100 0x0000d64190001e0100078b68e00078b8818090001f0100078c180000d75a8e0100078bf822000078c2800b565935090100078a5867000078d08)) (unpack 100 0x0)) (unpack 100
    0x0000a76000001f75a8e0100078588150000785b821090001e01000785e8e000786081809000d6301000786e80000d75a8e01000786c81f09280901000784d87c0000786f80200256590013701000788c801e01000788981c090100078738320000788d820013659010007896812095409e0000078a58))) (.cut .s 0 (.cut .s 0 (unpack 100
    0x00000100077f58001a4e11000077f680065659001f010007808801e01000780681b090100077f084d00007809802001165901000780e8120000781881e090005360001e0100078238ea1109004365901000781c82b000078308001d60017659010007838816095109d0000078438) (.cut .t 30695 (.cut .s 0 (unpack 100
    0x0000100077c9800100077c88be18000077ca821900956590100077c5838000077d884003b7001f75a01e0100077e5819090100077d882809) (unpack 100 0x00000d70100077958001a4e150000779680017701a01e01000779d815090100077908440000779f82190001d6001e0100077be8e90100077ad81f000077c082b09)) (unpack 100 0x0))) (.cut .s 0 (unpack 100
    0x0042194000774980001e01000774b8e000774e81809001f60017659c920001e0100077768e0007778818090001f7002f75a01e010007780819000077828250900010007786800100077858be180000778780013659010007781835097f09bb000077908) (unpack 100
    0x0000100076e98001a4e11000076ea8000d659001765900836219890001e01000770e8ea000001d75a8e01000771b8150000771e821090011659000d60059659c94b09840000773b8))))) (unpack 100 0x0)))), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_5 : Covered 5 13 ⟨⟨5,5⟩,⟨3,3⟩,⟨3,3⟩,⟨2,0⟩,⟨2,0⟩,⟨9101,10238⟩,⟨30439,118384⟩⟩ :=
  bisect .s 9636 node_13_3 node_13_4

set_option maxHeartbeats 600000 in
private theorem branch_13_6 : Covered 5 13 ⟨⟨5,5⟩,⟨3,3⟩,⟨3,3⟩,⟨2,0⟩,⟨2,0⟩,⟨8191,10238⟩,⟨30439,118384⟩⟩ :=
  bisect .s 9100 branch_13_2 branch_13_5

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_7 : Covered 5 13 ⟨⟨5,5⟩,⟨3,3⟩,⟨3,3⟩,⟨2,0⟩,⟨2,0⟩,⟨8191,10238⟩,⟨3071,30438⟩⟩ := by
  refine ⟨(unpack 100 0x0), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_8 : Covered 5 13 ⟨⟨5,5⟩,⟨3,3⟩,⟨3,3⟩,⟨2,0⟩,⟨2,0⟩,⟨8191,10238⟩,⟨3071,118384⟩⟩ :=
  bisect .t 30438 node_13_7 branch_13_6

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_9 : Covered 5 13 ⟨⟨5,5⟩,⟨3,3⟩,⟨3,3⟩,⟨2,0⟩,⟨2,0⟩,⟨8191,10238⟩,⟨118385,0⟩⟩ := by
  refine ⟨(unpack 100 0x0), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_10 : Covered 5 13 ⟨⟨5,5⟩,⟨3,3⟩,⟨3,3⟩,⟨2,0⟩,⟨2,0⟩,⟨8191,10238⟩,⟨3071,0⟩⟩ :=
  bisect .t 118384 branch_13_8 node_13_9

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_11 : Covered 5 13 ⟨⟨5,5⟩,⟨3,3⟩,⟨3,3⟩,⟨2,0⟩,⟨2,0⟩,⟨6826,8190⟩,⟨3071,0⟩⟩ := by
  refine ⟨(.cut .t 0 (unpack 100 0x1) (.cut .s 0 (unpack 100 0x0) (.cut .t 0 (unpack 100 0x0) (.cut .s 0 (.cut .t 0 (unpack 100 0x0) (.cut .s 0 (unpack 100 0x0) (.cut .t 0 (unpack 100 0x0) (.cut .s 0 (.cut .t 0 (unpack 100 0x0) (.cut .s 0 (unpack 100 0x001d6003b65901901a01901a01901a01901a01901a) (.cut .t 22019438 (.cut
    .t 1244277 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (.cut .s 0 (unpack 100 0x0009560001e01098c946801e01092260081b0098c95682709001e010a80d99801e010a00e6181b0901078125185900a80dad8001160029659010bab68981609) (unpack 100
    0x000116219001e0105415c8801e01052097e81b0901040b536831005415cd80000d62190000597507812488fe01078124780006575073ef608fe01073ef5f837090105415cd84d0078125185909)) (.cut .s 0 (unpack 100
    0x00001f600001175a8e010364a3880310356e188be010356e1782c0901030194883f00364a3b8001770103a06aa801e0103a06a880310390b648be010390b638330982003a06ab804006b6590103a06aa8120040b53681e09) (unpack 100
    0x020001e010272c00801e01026b91581b00272c01827090017707f775a01e0102913b6801e01028956082609010256fa5860002913b8800002f6001e0102c4f8980001f402bbc9c8ee0102bbc9b828090102913b783b002c4f8b800536594e0030194885a09))) (.cut .s 0 (.cut .s 0 (unpack 100
    0x000097630101fcd92801e0101f81c3818090101e1b0682b001fcd9384193a0021b44680007f6001365901021b44681600249ff582209) (unpack 100 0x002501a5001f4a7e0101a5b618000c77501a27508fe0101a274f83209010198fd3841001a5b63841950001ba5c0800001162190101c1b37812001d124c850101e1b05801e0101dd715818093a001e1b0684609)) (.cut .s 0
    (unpack 100 0x00011600011701016cf9e801e01016a8a081c0016cf9f8280900436593800171f35800000d605177010181b99801e01017f00b81c092500181b9a80001f4e01018d03d80004f75018a2178fe01018a21682c09610018d03e86d09) (unpack 100 0x000896219000d701013dfc68051013c2338be01013c23282609320013dfc780400a7659219b0155feb81509)))))
    (unpack 100 0x0)))) (.cut .t 1244278 (.cut .t 429342 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (.cut .s 0 (.cut .s 0 (unpack 100 0x00001a4e701140d680301011cb5e8000c175011b3ae8fe01011b3ad8260011cb5f83209419001d60517701012fc75801e01012e17881c0925090101114868) (unpack 100
    0x000001e4f0100f861e80001d70100f741c8f00f741d8190e2e000f861f80067659002b659001360001e01010a9908e010be888180921924090100f624387a0010e9198)) (unpack 100
    0x0004f6003565921900496000001f400d9b148ee0100d9b1381b000da9008270921933090100cd6e0850000dfef680003b6005365941900000bf7500ea8278fe0100ea82681c000eb85680017659000d65936090100e1c91853000f624485f09)) (.cut .s 0 (.cut .s 0 (unpack 100
    0x0004360001e0100c27c58e00c32db81809000d659002f6006b659c90100c06fb840000cbe638) (unpack 100
    0x00001f0100b3d0f800100b33a98be1b000b3d108219000100b76c5801e0100b6cfe818000b76c68240900004197500b94848fe0100b948381c000b9e908050100bb2df8000117500ba8af8fe0100ba8ae826000bb2e083209017b70100bdc568000257500bd1de8fe0100bd1dd82a098c090100b2a548ec000bdc578)) (.cut .s 0 (unpack 100
    0x020011659419001f60071659004765913090100a5b5f82c000b05988) (unpack 100 0x00000d60000d701009d2fe801e01009cbd681c0009d2ff8280921901009a8a383e0009fed98002960003100a34038be0100a3402818000a3bc982409002970100a5b5f80002f7500a53688fe0100a536782a0901009fed986509b3000a5b608)))) (.cut .s 0 (.cut .s 0 (unpack 100
    0x000025641921901008baa08150008e8cd8002b6000d65950100931cd801e010092b898180901008e8cd8320957000931ce8002002f65900136590100931cd81900097fb3800116007f659010097fb2816093f0009a8a384b09) (.cut .s 0 (unpack 100
    0x000097621900010085e8a8be010085e8981809010083ad182e000863be80001770100883828001a4e150008838380001e0100888e68e0088e5081809001e01008a9cd8e90100878d085709950008af618) (unpack 100
    0x0000000013701007cd828f007cd838190e1e0007d206841901007c9048370007ed8a8000d6594a0007f6e280001f01008137280010080ea18be1b000813738006765900023b750082be18fe010082be081c090100809d685809b2000830d68))) (.cut .s 0 (.cut .s 0 (unpack 100
    0x00023010079d32805100798ed8be0100798ec822090100783d583100079d33800a3659440007a5ce8000001007b2dc8b007b2dd8150e1a0a001f65901007ae7d83009840007c0188) (unpack 100 0x000001e0100728838e0072c4d800136591f00073b9c80001f01007435c801e010073f7981b0007435d8270920001e0100767138e0076b2181809001165924097e0007734b8)) (.cut
    .s 0 (unpack 100 0x0000017b75006d2298fe01006d22881c0006d598841900051006f51e8be01006f51d8180006f8b082409003d60083659001e0100720fd8e91c0973000724be8) (unpack 100
    0x000061701006937380006570100690478f00690488190e2c000693748419000a3701006ad498001006aa048be01006aa038260006ad4a832092000d6590017659f9820006cebe8)))))) (unpack 100 0x0)))))) (.cut .t 426136 (.cut .t 118606 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (.cut .s 0 (.cut .s 0 (.cut .t 368509 (unpack 100 0x0) (.cut .s
    0 (unpack 100 0x004001165901006127481200061d5883010062863801e01006259d818093a00062864802001365901006339881200063ef880049659250900000003570100659298fa120e170a219010065636829000662188000d6593c00066e288001d60011659010066e28816096209) (.cut .s 0 (unpack 100
    0x000136001e01005e5d88e9150005e8668219000001005fa828be01005fa818180005fd218005365900617010060d10801e010060a6381c094b00060d1185709) (unpack 100 0x000001a4e7005a420800001175005afda8fe01005afd981c09310005b2388008b659000000d375005be2f8fe01005be2e81c0005c0998219006d659320005cf4683e09)))) (.cut .t 368510 (.cut .t
    322114 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (unpack 100 0x004001f6590100572be81200057b7680095659250005844c802002b70100591c280310058f808be010058f7f8260901005844b835000591c38000d6594809) (unpack 100
    0x0000001a4e700544b084190100540a881e000548c08001d65931000550f08000176002b65901005593b816000561a0803010056e6c801e010056c4681800056e6d824094a09)) (.cut .s 0 (unpack 100
    0x02001f0100521428001cf750051f598fe010051f58829092e00052143800035701005251980000d75005232e8fe01005232d82a0005251a83609020010170100538a9801e0100536ae81c000538aa8280900310053aa78be010053aa6818094900053ca685509) (unpack 100
    0x00001004edc780001d701004ec048f004ec058190e280004edc880001004f6ab8be01004f6aa81809500004f8768000d6590001760043659001e010050c888e91c00050e6382809)))) (unpack 100 0x0))) (.cut .s 0 (.cut .t 322115 (.cut .t 288422 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x0000d6004f659c004ae2e8001165900059600001375004c32f8fe01004c32e81c09250004c4d582193409004001f01004d58e80016175004d3de8fe01004d3dd8290901004cb778380004d58f8003b6594b0004d8f680501004dfd1800029701004de188fa120e210004dfd28001365901004dc6183e099909) (unpack 100
    0x0400176590013659f00471f68000a360001e0100479258e0047a9881809000d659280004806d8340902002565980048c468030100495518000137500493ce8fe0100493cd8260004955283209000029621980049e8580001004a32c8be01004a32b818092e0004a4bb83a098609))) (unpack 100 0x0)) (.cut .t 286998 (.cut .t 259511 (unpack 100 0x0) (.cut .s 0
    (unpack 100 0x0241940042ee38001d6590000d6001f659c00440d68006d6591d0900000100448b780000d70100447658f00447668190e28000448b8821901004461384100044e098002570100450b7801e010044f6081c096d000450b88000001a4e7004561e8003565901004536982200045e5382193109ae09) (.cut .s 0 (unpack 100
    0x00001e01004104e8e004117e84191b000413e180001e0100419e58e0041b1b81809000002f7010041ffa801e010041ec181c00041ffb80013701004226f801e01004213581c094800042270800116595b0004276186709) (unpack 100
    0x020301003fc84801e01003fb608180003fc85824090011659300003fece8000656007f659000d7010040a67801e01004093b81c092c00040a6883809)))) (unpack 100 0x0)))) (.cut .s 0 (.cut .s 0 (.cut .t 258365 (.cut .t 235998 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (unpack 100
    0x00000d641901003db6d8120003e1de80013659250003e4088020239701003ef01801e01003ede681c0901003e63582b0003ef028001d6593e09) (unpack 100
    0x0009560017659c003c89c80301003cecc8051003cdc38be01003cdc28220003cecd82e090006b6003d701003d72d8003cb75003d6208fe01003d61f82a09330003d72e800013701003db6c80000d75003da5c8fe01003da5b82a0003db6d836097909)) (.cut .s 0 (unpack 100
    0x00001d701003b0a48051003afac8be01003afab8260003b0a58001003b297801e01003b19e818094e0003b298800001003b7818be01003b7808180003b87e82409002002f6598003be788000d659190003c28082509) (unpack 100 0x000176419219b003a15680000000d75003a42a8fe01003a42981c0003a51d80043659003b659360003aad784209)))) (unpack 100 0x0)) (.cut
    .t 235055 (.cut .t 216501 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (unpack 100 0x000000d70100385f78000100385158b00385168150e28000385f88002b6590100384338450003898584195400038b4e80003d6219010038d198120003945a800116592509) (unpack 100
    0x00301003713e8000257500370688fe0100370678260003713f8008365939000374a18000d6590200510037fd28be010037fd1818091d000380b1800716593009)) (unpack 100
    0x0000d60061659419f00353f280001362190011659f0035be18190900001370100360b6801e010035fe881c000360b78004970100362568000117500361878fe01003618682a0956000362578000001775003666e8fe01003666d81c000367408280900004760097659c0036c3882191900036f9082509b709))) (unpack 100 0x0))) (.cut .s 0 (.cut .t 215712 (.cut .t 200070
    (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (unpack 100 0x00002960107701003400180002f750033f438fe010033f4282a09010033b8b83d000340028001165950000341828000536001f659010034303816000349178003d7010034a9f8000497500349db8fe0100349da82a095009) (unpack 100
    0x00017621980032e72841900001e01003337d8e003343682191b000338988000d6592e09)) (.cut .s 0 (unpack 100 0x0000117010031da1800013750031cf38fe010031cf282a00031da2800136593d00031f01841900003563010032759801e0100326a681809210003275a80010032a2c803100329788be010032977822095300032a2d85f09) (unpack 100
    0x000000537010030e2f8f0030e308190e1e00030ed8821900100312d1801e0100312288180949000312d28000017701003157e801e0100314d381c0003157f8000d6590049659360003198b84209)))) (unpack 100 0x0)) (.cut .t 199400 (.cut .s 0 (unpack 100
    0x00001a4e7002f07980301002f2e8801e01002f24d8180002f2e98240921940011659001d659f9200a7659004765940001e0100308f58e003099b8180900310030a428be010030a418180939094c0901002ef438) (unpack 100
    0x0001360007f701002da1d80001f4002d98c8ee01002d98b8290002da1e83509001d65902003d6598002deb580001e01002e0718e002e106818092e090004f62198002e5b680025659000ad60001002ec408be01002ec3f81809210002ecd9800176593409510901002d6b68d60002ef438)) (unpack 100 0x0))))) (.cut .s 0 (.cut .s 0 (.cut .s 0 (.cut .t 185462 (.cut
    .s 0 (unpack 100 0x0501002bdab80001f701002bd258f002bd268190e280002bdac8002565900136590083600596590001f701002c96a801e01002c8e081c0002c96b828093809009d6000001d75002cc268fe01002cc2581c0002ccb182809219001f60011659001765913094b0901002bc9f8) (unpack 100
    0x000296009765900001002aacd8be01002aacc8180002ab4b824090000d64198002ae49821915090003b6001002b45a801e01002b3d881809210002b45b821904000d6598002ba89800e3701002bc9f801e01002bc1981c093209660901002a7588c10002bca08)) (unpack 100 0x0)) (.cut .t 173412 (.cut .s 0 (.cut .t 168096 (unpack 100 0x0) (.cut .s 0 (unpack
    100 0x00136001165900010029f97801e010029f1d81800029f9882409006b6001765900c5701002a5638001002a4e78be01002a4e6826093609) (unpack 100 0x001f6000ad7010029360801e0100292eb81c000293618280900000137500295b18fe0100295b081c000296288280900051002969f8be01002969e81800029716800436592192e09))) (.cut .t 168096 (.cut .t
    162672 (unpack 100 0x0) (.cut .s 0 (unpack 100 0x0200837010028966801e0100288f581c09210002896780001f010028c17800043750028ba58fe010028ba482900028c18835090000010028d718beea219010028cfe81e00028ece8001e01002902b8e93a09) (unpack 100
    0x2002b659000010028099801e01002802b8180002809a80000e37500281098fe01002810881c09440002817885009003010028337803100282c88be0100282c7822000283388001d65935000284188002f6594809))) (unpack 100 0x0))) (unpack 100 0x0))) (.cut .s 0 (.cut .t 162673 (.cut .s 0 (unpack 100
    0x0006d621980026ada80001e010026c108e0026c788180900002b7010026ee9800013750026e818fe010026e8082a00026eea800676593d00026fbc84194c0900000100273728be010027371818000273dd800616592b000274b282190001e0100276c98e0027735800356594192209600901002693e8) (unpack 100
    0x000022d70100257598001a4e150002575a8419240002581b8200136598900a760001e010025dd68e0025e3881809002f659280940001e0100262808e00262e58180900116590000100265a88be0100265a78180002660d8000d65930100268708001002680b8be01002680a82209510979090100256988ed000268718)) (unpack 100 0x0)) (.cut .t 152857 (.cut .s 0 (.cut .t
    148942 (unpack 100 0x0) (.cut .s 0 (unpack 100 0x003560001e0100250468e00250a581809004f659000051002527e8be01002527d818000252dd8000d6592b0002539b82193a09) (unpack 100
    0x001f6419006b659000d6000257010024c41800011750024be68fe010024be582a00024c42836090001f010024cfc800013750024c9f8fe010024c9e82900024cfd835097809))) (.cut .s 0 (unpack 100 0x0001160000d7010023f80801e010023f2881c00023f8182809009d6590029600031002440b8be01002440a81800024465824092193009010023d6f876000245cf8)
    (unpack 100 0x000176219000d600010023a05801e0100239ae81800023a06824092d090000125750023b0b8fe010023b0a81c00023b6182193010023d6f800011750023d188fe010023d178260955090100234a689c00023d708))) (unpack 100 0x0)))) (.cut .s 0 (.cut .s 0 (.cut .t 144380 (.cut .s 0 (unpack 100
    0x00011600256592194000c57010022b7e801e010022b2d81c00022b7f828090061659340901002270885100022d6e82007f6594190000100231ac8be0100231ab8180002320080013659004370100233fb8002697500233a78fe0100233a682a095909010022d6e87209) (.cut .s 0 (unpack 100
    0x000000117010021fdf8f0021fe08190e1e0002202e82190071659000100223e5801e010022396818000223e6800010022485800100224368be0100224358220002248682e0900176595d09010021f9089f000226688) (unpack 100
    0x0030100217b58001a4e11000217b68000100218e680001f4002189b8ee01002189a825000218e783109001d60013659c900116002f659000d659130901002171d88100021ef48))) (unpack 100 0x0)) (.cut .t 136990 (.cut .s 0 (unpack 100
    0x0001f60001e010020c5e8e0020ca681809000004f750020cf08fe010020cef81c00020d3882809002960053659219f9010020af2868000210178002560000d7010021268801e01002121e81c0002126982809219003d6419000d659f901002113f84f09) (.cut .s 0 (unpack 100
    0x00000100204888bee00204ce8000028d7500205a38fe0100205a281c000205e9828090000d7010020677801e01002063081c0002067882809002b6419001d659f901002044188b000209d28) (unpack 100
    0x000083600176590301001ff5a801e01001ff168180001ff5b8000d6592b0901001fd35845000200fa800011701002018580001002013f8b00201408150e280002018684192190100200f98440999000204418))) (unpack 100 0x0))) (.cut .s 0 (.cut .t 130221 (.cut .s 0 (.cut .s 0 (unpack 100
    0x042190013701001f97e80001175001f93c8fe01001f93b82a0901001f6e183c0001f97f8001360001f01001fc24801e01001fbe081b0001fc258270921901001fa8d83d09) (unpack 100
    0x02000d65900001d75001f4098fe01001f40881c0901001f1398320001f44b800000d701001f4ce8001a4e150001f4cf80001f701001f5d78031001f5968be01001f5958260001f5d883209008965901001f44b8680001f65d87409)) (.cut .s 0 (unpack 100
    0x0000d6004965921901001ec338190001ee33800035600001001ef758be01001ef748180001efb582409001365901001ee3283e0001f13984a09) (unpack 100 0x000011641901001e5588120001e6cd82007f65901001e6cc81209340001e842800047600256590011701001ebb4801e01001eb7581c0901001e93d8360001ebb584209))) (unpack 100 0x0)) (.cut .t 124248
    (.cut .s 0 (.cut .s 0 (unpack 100 0x0000d600004975001e0cf8fe01001e0ce81c0901001dfa082f0001e10b80001e01001e23b8e001e278818090006d6007165901001e2788160001e461800436592909) (unpack 100
    0x020065701001db6e80001d75001db358fe01001db3482a092f0001db6f80001762198001dd4a812090000001001ddfd8beea001365901001ddc08220001deb08000d701001dfa0801e01001df6581c094e0001dfa185a09)) (.cut .s 0 (unpack 100
    0x0000001f75001d4d78fe01001d4d681c0001d5108003d6592f0001d669841900501001d7c5801e01001d78b8180001d7c68002565900001775001d8e98fe01001d8e881c094b0001d92385709) (unpack 100
    0x00001001cfbe800175701001cf868f001cf878190e280001cfbf8219370001d0a0800001e01001d0d88e001d1108001f01001d1f1801e01001d1b981b09370001d1f2843090400ad701001d346801e01001d30e81c09210001d3478002f6593409))) (unpack 100 0x0))))))) (unpack 100 0x0)))))), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_12 : Covered 5 13 ⟨⟨5,5⟩,⟨3,3⟩,⟨3,3⟩,⟨2,0⟩,⟨2,0⟩,⟨6826,10238⟩,⟨3071,0⟩⟩ :=
  bisect .s 8190 node_13_11 branch_13_10

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_13 : Covered 5 13 ⟨⟨5,5⟩,⟨3,3⟩,⟨3,3⟩,⟨2,0⟩,⟨2,0⟩,⟨6826,10238⟩,⟨1535,3070⟩⟩ := by
  refine ⟨(unpack 100 0x1), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_14 : Covered 5 13 ⟨⟨5,5⟩,⟨3,3⟩,⟨3,3⟩,⟨2,0⟩,⟨2,0⟩,⟨6826,10238⟩,⟨1535,0⟩⟩ :=
  bisect .t 3070 node_13_13 branch_13_12

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_15 : Covered 5 13 ⟨⟨5,5⟩,⟨3,3⟩,⟨3,3⟩,⟨2,0⟩,⟨2,0⟩,⟨5119,6825⟩,⟨1535,0⟩⟩ := by
  refine ⟨(unpack 100 0x0), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_16 : Covered 5 13 ⟨⟨5,5⟩,⟨3,3⟩,⟨3,3⟩,⟨2,0⟩,⟨2,0⟩,⟨5119,10238⟩,⟨1535,0⟩⟩ :=
  bisect .s 6825 node_13_15 branch_13_14

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_17 : Covered 5 13 ⟨⟨5,5⟩,⟨3,3⟩,⟨3,3⟩,⟨2,0⟩,⟨2,0⟩,⟨5119,10238⟩,⟨767,1534⟩⟩ := by
  refine ⟨(unpack 100 0x1), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_18 : Covered 5 13 ⟨⟨5,5⟩,⟨3,3⟩,⟨3,3⟩,⟨2,0⟩,⟨2,0⟩,⟨5119,10238⟩,⟨767,0⟩⟩ :=
  bisect .t 1534 node_13_17 branch_13_16

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_19 : Covered 5 13 ⟨⟨5,5⟩,⟨3,3⟩,⟨3,3⟩,⟨2,0⟩,⟨2,0⟩,⟨10239,10569⟩,⟨25663,30429⟩⟩ := by
  refine ⟨(.cut .s 0 (.cut .s 0 (.cut .s 0 (.cut .t 30089 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (unpack 100 0x00301000769080001f01000768e8e000768f8180e27000076918005365921901000768c847000076a4800067600296590100076a8816000076b2822090006b6004765900c16590100076b681d000076c98400136590100076d2812093f09) (.cut .s 0 (unpack
    100 0x00000c57010007666800100076658be1c0000766780301000766b801e0100076698180000766c824090025659010007661861000076758000d62190100076758120983000076838) (unpack 100
    0x000011641901000762f8120000763e8001e0100076488e92e0000764b800000089701000764d8f000764e8190e1e000076508001e01000765b8e901000764b8440000765e85009))) (.cut .s 0 (unpack 100 0x02008b65900001f4a7e0100075ec8140920000075ee8000896003d659c00076068160904001d659219b000762180006d6004f65901000762181600007630822093b09)
    (unpack 100 0x0000301000758b8b000758c8150e1a0000758e80011659005965940035659893e000075a980003b6219000d659f00075c680001360061659c00075dd816093309)))) (.cut .t 30080 (.cut .t 29738 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (unpack 100
    0x00029600ad659001165901000753381d0000754980000a370100075528001a4e150a3010007557801e0100075558180901000754e8400000755884c090200031a4e0100075628110000756581d0900001175a8e01000756b8150901000755b8450000756e800136219010007577812096709) (.cut .s 0 (unpack 100
    0x004000d659001000751c80001175000751a8fe0100075198260901000750983c0000751d82002f65901000751c812095e0000752a8) (unpack 100 0x00400176590100074d8812000074e6850100074f3801e0100074f1818093a000074f4800000100074f68bee00074f88001e0100075038e90100074f38320000750683e09))) (.cut .s 0 (unpack 100
    0x0001d603010007495801e01000749381800007496824090300ad75a8e0100074978150946000074998020011659800074b0812090000001775a8e0100074b2815000074b582190000bf75a8e0100074c8815093d000074cb8000136000d6590100074cb816000074d8822096f09) (.cut .s 0 (unpack 100
    0x000031a4e01000745d8110000746080001f01000746d801e01000746b81b0000746e827090000d7001f4abe01000746f81809640000747180001760043659c000748881609) (unpack 100 0x00001000742e8001000742d8be180000742f800097701000743c80001f4000743a8ee0100074398290000743d8350921960000074468040065659002f659f000745781909))))) (unpack
    100 0x0))) (.cut .s 0 (.cut .t 29739 (.cut .t 29406 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (.cut .s 0 (unpack 100 0x020001e01000740e8e0007410818090010007414800100074128be0100074118220901000740284d00007415800013701000741d8001a4e150000741e8000d65901000741883209) (unpack 100
    0x0000001f0100073d88e00073d98180e1d000073db821900001375a8e0100073ea815090100073d684f000073ed800001f0100073f98050100073f78b00073f88150e27000073fa8001f6590100073f58440000740385009)) (unpack 100
    0x0200896590001a4e010007396811090100073888270000739980005362190100073a1812000073ab81e090040001e0100073be8e00073c081809001f0100073c5801e0100073c381b090100073b3846000073c680011600136590100073c9816096c000073d287809)) (.cut .s 0 (unpack 100
    0x0000c5600976590100073398160000734280001e0100073488e000734b818092419494400007358800000000d70100073628f00073638190e1e000073658004f65901000736083b000073698000c77010f75ace01000737481909640000737680000d6001165901000737a8160a1b098f09) (unpack 100
    0x0000001d70100072e08f00072e18190e1e000072e38003565921934000072f5800006570100072fd801e0100072fb81c000072fe80047659001f01a01e01000730881409470000730a853090000d600296593010007323801e010007321818092800007324804002565980007336812094a09)))) (unpack 100 0x0)) (.cut .t 29398 (.cut .t 29077 (unpack 100 0x0) (.cut
    .s 0 (.cut .s 0 (.cut .s 0 (unpack 100 0x002f60002970100072c08031a4e0100072be81f000072c182b0941900000bf75a8e0100072cb815000072ce821924090100072b88) (unpack 100
    0x0000501000728b8b000728c8150e1a0000728e80025659003b65901000728983e000072a38000116001f0100072b48000957500072b28fe0100072b1829090100072a383c000072b584809)) (.cut .s 0 (unpack 100 0x00000d630100072748000117500072728fe01000727182609010007263839000072758219480000727d8000616001365901000727d8160000728982209)
    (unpack 100 0x0200031a4e0100072478110000724981d090000b375a8e01000724b8150901000723d8450000724e800000137000d70100072548f000725581d0e2200007256800a765901000725183f0000726384b09))) (.cut .s 0 (unpack 100
    0x0002f6000004975a8e0100071fb815000071fe8210900a3659000100072098001a4e110a41901000720682309580000720e80001162190017659f00072288000010007234800025731a8abe180000723584190100072308310000723d83d095a09) (unpack 100
    0x000136002b659003b65913000071a9800000ad7001f4abe0100071b4818000071b68007f659000d65932000071c383e09020011659001e0100071d68e918000071d8800003570100071e4800100071e28be0100071e1826000071e5821935000071e8841096909)))) (unpack 100 0x0)))) (.cut .s 0 (.cut .s 0 (.cut .t 29072 (.cut .t 28760 (unpack 100 0x0) (.cut
    .s 0 (.cut .s 0 (unpack 100 0x0003001f01000714c8e000714d8180e1d0000714e80001f010007152801e01000715081b000071538270900676590100071498650000715b8000176001f6590100071638160000716b822090000100071768bee000717880001e01000717e8e000718081809419000d62198901000717384b09) (unpack 100
    0x000001f0100071048000177009d75acafe1f000071058001765900296590100071008430000711080059621901000711081209650000711d804008b65921901000712581500007139800011600001375a8e0100071438150901000713e82800007146834095909)) (.cut .s 0 (.cut .s 0 (unpack 100
    0x00003d6031a031a4e0100070dd814090100070d2827000070df8000d6593a000070eb80000100070ef8001a4e0100070ed81b000070f084192a000070fc83609) (unpack 100
    0x00001a01e0100070b0811000070b2800051a4e0100070bc811000070be81d0921941000070c680030100070ca801e0100070c8818000070cb8005970100070d2801e0100070d081c0944000070d385009)) (unpack 100
    0x0000301000705a8b000705b8150e1a0000705d8000001775a8e01000706281500007065821092194e00007071804000d6590031a4e010007087811091d000070898290902000001775a8e0100070938150000709682109006d6592d000070998040013659800070ae812094f09)))) (unpack 100 0x0)) (.cut .t 28760 (.cut .t 28449 (unpack 100 0x0) (.cut .s 0 (.cut
    .s 0 (unpack 100 0x000136219001e01000701e8e9010007010822000070208000956001000703480001f4a7e01000703281e090100070248310000703583d0902002b659000d6590100070348190000704d8003560001d731a8e0100070568150901000704d828095109) (.cut .s 0 (unpack 100
    0x00001f010006fec80001f51a7aae1a00006fed80071659001f010006ffc8000c1750006ffa8fe010006ff982909010006fe886400006ffd8000c56001e01000700e8e901000700481f0000701082b09) (unpack 100
    0x0000001a4e70006fc08001d7010006fcc800011750006fca8fe010006fc982a09010006fbc84900006fcd83010006fd480001f40006fd28ee010006fd1825097e00006fd58000001a4e70006fd88003d659219010006fd482500006fe583109))) (.cut .s 0 (unpack 100
    0x0200ad659006b659f0006f8580241940006f988e900002560011659010006f9881600006fa58001e010006fa68e93200006fa880000d6001f010006fbc80310006fba8be010006fb9825092e00006fbd83a097c09) (.cut .s 0 (unpack 100 0x003010006f55801e010006f5381800006f5680065659001165900a36419893c00006f6d8) (unpack 100
    0x000000177010006f238f0006f248190e1e00006f268000001f4a7e010006f2b81400006f2e8200900136595500006f3180001760001f010006f45801e010006f4381b00006f4682709000d6593700006f4984309))))) (unpack 100 0x0))) (.cut .s 0 (.cut .t 28450 (.cut .t 28148 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (unpack 100
    0x00001760013659219010006edb81900006eeb805010006ef28000497010006ef08f0006ef18190e2800006ef3801337002575a01e010006ef581909010006eee85b098400006ef780008b600256590043659010006efa81d00006f0e80001f010006f198001a4e1400006f1a8219010006f1682d095a09) (.cut .s 0 (unpack 100
    0x000001a4e70006eb8803010006ebc80000d750006eba8fe010006eb982600006ebd83209002b7010006ec480001f40006ec28ee010006ec182909010006eb487e00006ec5802001f010006ed3801e010006ed181b09010006ecb82a00006ed483609) (unpack 100
    0x00005010006e888bee0006e898419010006e8682500006e9682193400006e9980000010006ea38bee0006ea580035659000d659010006ea083000006eb083c09))) (.cut .s 0 (unpack 100
    0x00002f6219010006e4081200006e48800596592500006e5080004f600117010006e5f8001a4e010006e5d81f09010006e5783200006e6083e090040010006e72801e010006e7081809010006e6682700006e738009d6592001f659010006e79812095000006e8285c09) (unpack 100
    0x02001d659003d659f0006e03800013600013701a01e010006e0d81500006e0f821094192d00006e1683909000017701a01e010006e2081500006e22800676595000d75a5000d75a8e010006e2f81c094800006e31800001f010006e388051a4e010006e3681e00006e39800716593100006e3d83d099509)))) (unpack 100 0x0)) (.cut .t 28141 (.cut .s 0 (.cut .t 27997
    (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (unpack 100 0x0004960011659010006dce81600006dd68219000d6419010006de581209) (unpack 100
    0x003010006daf80010006dae8be1800006db08001e010006db18e9010006dab83e00006db380001f008975a01e010006dbd81800006dbf82409000001170010006dc48b0006dc58190e1e0a007f659010006dc283400006dca84009)) (unpack 100
    0x000256001f010006d648000ad750006d628fe01a22092b00006d6580047659000013751a0013751a8e010006d7581c00006d77800136592f00006d7b8000d659420902001d65980006d9184190000008b75a8e010006d9a81500006d9d8002b659280a2d094609))) (.cut .t 27993 (.cut .t 27840 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x000116419001f659f0006d208000017601377010006d2b80001f4a7e010006d2982209010006d2483500006d2c800136594800006d3385409020003575a01e010006d4081509010006d3a82400006d42800010006d4d80013d75a8e010006d4b81f00006d4e82b09000d6219010006d51812097509) (unpack 100
    0x0000d6001f004375a01e010006ccd818092100006ccf800176590000000d75a8e010006cdb81500006cde80001f010006ce5801e010006ce381b00006ce68270900ad6595300006ce885f0902419001e010006cf98e91400006cfb8000c7621980006d0a812093609))) (unpack 100 0x0))) (unpack 100 0x0))))), ?_⟩
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_20 : Covered 5 13 ⟨⟨5,5⟩,⟨3,3⟩,⟨3,3⟩,⟨2,0⟩,⟨2,0⟩,⟨10570,10921⟩,⟨25663,30429⟩⟩ := by
  refine ⟨(.cut .s 0 (.cut .s 0 (.cut .s 0 (.cut .t 27837 (.cut .s 0 (.cut .t 27700 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x000616001e010006c838e9010006c7e81f00006c85803010006c8c8051a4e010006c8a81b00006c8d8270900011600008975a8e010006c9881509010006c9382800006c9b83409000136001f659010006ca281600006cae80029659001d6219010006cb5812093f09) (unpack 100
    0x00097600117010006c3f8001a4e010006c3d81f092800006c408003b65900531a01e010006c4881100006c4a8001d6592400006c4e82193309000136000d659c0006c648219000001a4e010006c7481100006c7684192000006c7a82c094909))) (.cut .t 27694 (.cut .t 27548 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x000536007f659c0006bf380001e010006bf58e0006bf68180900421940006c088004f6591500006c0d82109000001f7010006c1380310006c118be1c0a0043659010006c1083200006c188010f7010006c1d8f94f00006c1e8400117010006c2d801e010006c2b81c09010006c2682b098a09) (unpack 100
    0x000116000d659000d7010006baa80001f4a7e010006ba8822093200006bab80421940006bbd80001e010006bbe8e0006bc0818092a090001f600005975a01e010006bd081500006bd2821092192d00006bd68000116001f010006be080001d75a8e010006bde822092b00006be1837097409))) (unpack 100 0x0))) (unpack 100 0x0)) (.cut .t 27549 (.cut .s 0 (.cut .t
    27405 (unpack 100 0x0) (.cut .s 0 (unpack 100 0x0003d603010006b658b0006b66815090065731a01e010006b68815093700006b6a802001e010006b738e9010006b6e81b00006b75827090001d60029659c0006b8782190035600117010006b9c80001375a8e010006b9a82309010006b91836095309) (.cut .s 0 (unpack 100
    0x04219001e010006b458e91400006b46800010d7010006b508010d700477010006b4f8f0006b5081d0e300a0031a4e010006b5281109010006b4d8540a5909) (unpack 100
    0x0000177010006b108001773010006b0f8b0006b108190e2c00006b118000d6593f00006b1c80001f010006b1f80001175a8e010006b1d82200006b2082e0900001f01a01e010006b2881400006b2a800176590001a4e010006b32811093c00006b3584809)))) (.cut .t 27402 (.cut .t 27261 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x000b3600a7659006b6591300006ad580200117002975a01e010006ae5819091e00006ae78001165931090020071659010006af081200006afc8008b7003b75a01e010006afe819093b00006b00800007f7010006b058fe120a0013659010006b03828097309) (unpack 100
    0x0001f6001e010006a898e91500006a8b82190002b6003b659419f0006aa081909000011731a01e010006aa681500006aa8800496592800006ab2805010006ab580001f4a7e010006ab381e00006ab682a090000d641980006ac7812097809))) (unpack 100 0x0))) (unpack 100 0x0))) (.cut .s 0 (.cut .t 27262 (.cut .s 0 (.cut .t 27126 (unpack 100 0x0) (.cut
    .s 0 (unpack 100 0x0017621900001a4e010006a4a81100006a4d81d0900000d7001f75a000d7001f75ace010006a5582400006a5780531a4e010006a5c811094500006a5e85109020047659010006a5e81200006a6880000d7010006a6b8001a4e010006a6981f00006a6c82b09001160059659c95b09) (unpack 100
    0x00000100069f88bee00069f982191b00006a0080000d7010006a038001a4e010006a0181f00006a0482b09000d6001f659219f90000008b75a8e010006a2081500006a238001f01a01e010006a28814093900006a2a84190006d6000d659c0006a38816096209))) (.cut .t 27126 (.cut .t 26982 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x0000d6419800069bc800116590000676001e0100069cb8e915000069cd821924000069d083009000296419800069e18001d659001760001a4e0100069f4811090100069eb824094109) (unpack 100
    0x0003562198000697180001e0100069798e000697b818090001362198000698880001f31a01e01000698e814000069908200936090006560001e0100069988e000699981809002f659280000699e800002570100069a38001a4e0100069a181f000069a480095659320a37096f09))) (unpack 100 0x0))) (unpack 100 0x0)) (.cut .t 26983 (.cut .s 0 (.cut .t 26848
    (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (unpack 100 0x400436590001000695c8031a4e01000695a81b0000695d8270900001a4e700069608501a01e0100069658110901000695c83009) (unpack 100
    0x02000d6590100069268120000692e80000d70100069338051a4e01000693181f0000693482b09000053701a01e0100069368150000693880013659280000693e800896593b09)) (unpack 100
    0x02003d659800068e68000008375a8e0100068ee815000068f08210900501a01e0100068f6811000068f8821920000068fb84192f09000176001f01000690b801e01000690981b09240000690c80011659000a3731a00a3731a8e01000691781c0000691980001e0100069218ea11093d097809))) (.cut .t 26841 (.cut .s 0 (unpack 100
    0x2005002f75a8e01000689e815000068a082109030100068a78051a4e0100068a581b000068a8827090501a501a4e0100068af814000068b1821900136592a090025600836590001f0100068cf8001a4e0100068cd81e000068d082a09004f6001f659c948090100068998) (unpack 100
    0x000031a4e7000685b8002f6590001e0100068638e000686581809001162190043659f9000d6007f6590001e01000688b8e000688d81809400a7659893209010006858885000068968)) (unpack 100 0x0))) (unpack 100 0x0)))) (.cut .s 0 (.cut .s 0 (.cut .t 26705 (.cut .s 0 (.cut .s 0 (unpack 100
    0x2003d6590017659200ad6590011659f900029600bf659c000683e8003b659002b60011700ef75a0011700ef75ace01000684f8240901000684a83709580901000680f8) (unpack 100
    0x00025600b56590001e0100067d98e00067db818090001f70100067e08f00067e180001f0100067eb80001f4a7e0100067e9821000067ec82d09009d6595109000097701a8e0100067f6815000067f88000d65941900356001f659c939090100067ce8c40000680d8)) (.cut .s 0 (unpack 100
    0x00011641900476592001f659000d659f903000d75a3000d75a8e0100067af81c000067b184190095659002f6219893c0901000678986a000067ce8) (unpack 100
    0x00013641900256592000357001175a00357001175ace01000676582400006767830090001f701000676d80002b75a8e01000676b8230000676e82f0968090000c77006d75ace01000676e81900006770800047731a0047731a8e01000677581c00006777828090053659000d62198962090100067468eb0000678a8))) (unpack 100 0x0)) (.cut .t 26439 (.cut .s 0 (.cut .s 0
    (unpack 100 0x001360000a37001f4abe01000670e81800006710824090000d701a000d7001f4abe01000671581f0000671782b09200116590001f006175a01e0100067288180000672a8240930094002b6590301000673d80001775a8e01000673b81f0000673e82b09001762198941090100067098) (.cut .t 26375 (.cut .t 26311 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x00116000011731a8e0100066ee815000066f08210900656590001f0100066fd80001f4a7e0100066fb821000066fe8001f31a031a4e010006705817094809) (unpack 100 0x00000d70100066ca8000657004f75acafe20000066cb803001f4a7e0100066cc8140944000066ce821900001170100066dd8051a4e0100066db81f000066de8001f65932000066e084194109))) (unpack
    100 0x0))) (.cut .s 0 (unpack 100 0x0000d6001d6590071659002f60001d701000669d8f000669e81909006b659290900176000d6590001f731a01e0100066b6815000066b88210900476219893b09010006685889000066c18) (.cut .t 26242 (unpack 100
    0x00097600116590001e01000664e8e00066508180920013659419b901000663d83f0000665d80000d7010006662803001d75a8abe1c0000666380301000666c80001f4a7e01000666a81e0000666d82a09002565900301a4e010006676811000066788219001a01e01000668081109350901000665f8a009) (unpack 100 0x0)))) (unpack 100 0x0))) (.cut .s 0 (.cut .t 26174
    (.cut .s 0 (.cut .s 0 (unpack 100 0x000496006d659000d65920061659001e0100066208e918090100065fc8390000662180000d70100066248001a4e1500006625800b365900296590301000663480002975a8e01000663281f0000663582192e0901000662186b09) (unpack 100
    0x000001a4e700065c580001e0100065c68e00065c881809000011701a8e0100065cc815000065ce82109200176590011659f90100065c186d000065e08000136005965900436594219490100065e0823000065fd82f09)) (.cut .s 0 (unpack 100
    0x00083605001d75a01e0100065868150000658882109219000d6008b65900c1659130901000658184e000065a080002b60013659419030100065b58000a375a8e0100065b381f000065b68000d65932090100065a084f000065be85b09) (.cut .s 0 (unpack 100
    0x00008370100065628001a4e150000656380000d7004375a000d7004375ace010006567824000065698300900356590053600101701000657580001f4a7e0100065738220000657682e092193a090100065608a40000657b8) (unpack 100
    0x00000053701000653d8fe120000653e80011659000d65901000653b83600006548840010f701a010f7001f4abe01000655581f0000655782b09003b65901000654a8410987000065598)))) (unpack 100 0x0)) (.cut .t 25915 (.cut .s 0 (.cut .s 0 (.cut .s 0 (unpack 100
    0x0000d60001e0100065288e00065298180941901000651d82e0000652d80013621901000653181209) (unpack 100 0x0000100064fe800004375a800064fe8120e21000064ff80001e0100065068e000650881809301000650d8b90100064fc8600000650e8020006b70100065168f000651781909002565901000650e82f0000651a83b09)) (.cut .s 0 (unpack 100
    0x0030100064e480001770100064e28f00064e38190e28000064e584190000d731a8e0100064eb815090100064e085a000064ed80006162190100064f0812000064fd81e09) (unpack 100
    0x0000176005970100064c58f90100064bd820000064c68001d65933000064cf8002001e0100064d98e90100064ce81b000064db8001f007175a0007175a8e0100064df81f094a000064e185609))) (.cut .s 0 (.cut .s 0 (unpack 100
    0x0001f60001370100064ad8f00064ae8190950100064b480011575a8e0100064b281f0945000064b580002962190100064b4812000064be81e09) (unpack 100 0x00400136590100064858120000648b80001d7001375ace01000648e819093b000064908002000d70100064988f901000649081c00006499800676592f000064a283b09)) (unpack 100
    0x02001f659001000644c8051a4e01000644a81b09270000644d8020001e0100064598e000645b81809000d659240000645e8300900001f701000646480001175a8e010006462823000064658419001e01000646b8e9420000646d800009760011659c0006478800a36591d00006481829097b09))) (unpack 100 0x0))))), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_21 : Covered 5 13 ⟨⟨5,5⟩,⟨3,3⟩,⟨3,3⟩,⟨2,0⟩,⟨2,0⟩,⟨10239,10921⟩,⟨25663,30429⟩⟩ :=
  bisect .s 10569 node_13_19 node_13_20

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_22 : Covered 5 13 ⟨⟨5,5⟩,⟨3,3⟩,⟨3,3⟩,⟨2,0⟩,⟨2,0⟩,⟨10239,10921⟩,⟨7661,25662⟩⟩ := by
  refine ⟨(unpack 100 0x0), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_23 : Covered 5 13 ⟨⟨5,5⟩,⟨3,3⟩,⟨3,3⟩,⟨2,0⟩,⟨2,0⟩,⟨10239,10921⟩,⟨7661,30429⟩⟩ :=
  bisect .t 25662 node_13_22 branch_13_21

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_24 : Covered 5 13 ⟨⟨5,5⟩,⟨3,3⟩,⟨3,3⟩,⟨2,0⟩,⟨2,0⟩,⟨10922,11298⟩,⟨22191,25659⟩⟩ := by
  refine ⟨(.cut .s 0 (.cut .s 0 (.cut .s 0 (.cut .t 25411 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (unpack 100
    0x040301000640b8051a4e01000640981b0000640c8270900b365901000640383d0000640f8000116006b659002b65901000641181d00006420829090001000642880501a400064288ee1b00006429800356590047659000d6001000643a8051a4e01000643881b09240901000642686709) (unpack 100
    0x0020001f4e0100063c7811090100063c2820000063c88002565933000063d18000596219001e0100063de8e90100063d4822000063e082e0900001160001f4e0100063e7811090100063e0824000063e88001e0100063f08e940000063f1800017600836592190100063f181900006403825097509)) (.cut .s 0 (.cut .s 0 (unpack 100
    0x00000136000d70100063ad8f90100063a8820000063ae8003d65933000063b580001f001d75a01e01a110a000177001f4abe0100063bb818090100063b483c097f000063bd8) (unpack 100 0x00200e3701000638b8001a4e01a18090100063868270000638c8003d70100063908f94400006391800004362190100063978120000639e841921000063a682d09)) (unpack 100
    0x040011659000d659f0006356800001e0100063568e0006358800031a4e01000635c8110000635e81d092193c00006360848090400176590049659f000637280000d6001165900b5659130000638381f093c09)))) (.cut .t 25412 (.cut .t 25171 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (.cut .s 0 (unpack 100
    0x0001760001a01e0100063318110000633381d09000177001f4abe0100063348180901000632984c000063368001f600e9751a00e9751a8e01000634281c0901000633882f09) (unpack 100 0x0000d6219301a301a4e0100063178140901000630882a0000631980004f6219001f7001775a001f7001775ace0100063288240901000631883a0000632a84609)) (.cut .s 0 (unpack
    100 0x0001160002b70100062f08f00062f181909000d70100062f88f90100062eb83d000062f9800006570100062ff80001d75a8e1900006300805001175a5001175a8e01000630081c0a21094190100062fd8570000630886309) (unpack 100
    0x00000d7001d75a01e01a12000062d0821900596590100062cc832000062d880030100062dd83006b70100062dc8f00062dd8190e28000062de8000017751a8e0100062de8150a1a09000d6590100062da863000062e686f09))) (.cut .s 0 (.cut .s 0 (unpack 100
    0x00000001a4e7a00c170100062b58f90100062b0825000062b6830100062bb8001a4e0100062b981b0950000062bc80001f0100062c480003b75a8e01a1b000062c58002f6590100062c08380998000062c78) (unpack 100
    0x00000d70100062908f00062918219000d659230000629d800005011970100062a38f00062a48190e1e000062a584190100062a1837000062ab821946000062ae85209)) (unpack 100
    0x003004375a3004375a8e01a15000062578003d6592192b0000625f80009d60013659001e01000626e8e91c00006270828090200956590001a4e01000627e811091d0000628080001d60001f31a031a4e01000628781700006289823094192f0000628c83b096809)))) (unpack 100 0x0))) (.cut .s 0 (.cut .t 25169 (.cut .t 24933 (unpack 100 0x0) (.cut .s 0 (.cut
    .s 0 (unpack 100 0x000083701000621c8001a4e150000621d800436590011701a01e0100062268150901000621984b000062288000256419001f659010006229819000062368250902004f659006d659010006235819000062468006560067659010006246816093f09) (.cut .s 0 (unpack 100
    0x02003b659008b70100062058f90100061fb8230000620680000d60000d701000620d8fa120900ad65901000620882c0000621583809) (unpack 100 0x000030100061db8b00061dc8150e1a000061dd8001d659001f0100061e580000d75a8e0100061e3822090100061d985d000061e680241900296590100061e8815000061f682109))) (.cut .s 0 (unpack 100
    0x0001160017659219f00061b180000536001770100061b88f90100061b0820000061b980001175a0001175a8e0100061ba81c094c000061bc858090002f60013659001a01e0100061cb8110921000061cd804001a01e0100061d8811090100061d18200a25095609) (unpack 100
    0x00043600716593005975a01e01000616e815092500006170802419000d70100061828001a4e01000618081f09270000618383309000b56219000e57004975ace01000618e81909250000619080001d6419000d659f00061a0819094e09)))) (unpack 100 0x0)) (.cut .t 24930 (.cut .t 24694 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (unpack 100
    0x00000100061308bee00061318000d659001e0100061388e901000612e83900006139802002f659001165901000613c81900006147825090001000614e8001000614e8be180000614f8219000d6590001f01a01e01000615e8140000616080013659270901000614c86309) (.cut .s 0 (unpack 100
    0x000496002965921901000610e8190000611980008360501a501a4e0100061258140000612782009002570100061288f901000611b8440000612985009) (unpack 100
    0x00000d6001d6590100060ee816000060f68002565929000060fe8000001770100061008001770100061008fe20000061018001370100061088f90100060fe8470000610980017701000610d8f9640000610e87009))) (.cut .s 0 (.cut .s 0 (unpack 100
    0x00002b6006d700ef75a006d700ef75ace0100060d7824090100060d3837000060d9821946000060e180400c565900596590100060e3819000060ee82509) (unpack 100 0x00001f51a051a4e0100060b7817000060b980011659001d7012575a001d7012575ace0100060bf8240952000060c180000003d70100060c58fe120a4190100060c3824000060c9821933000060ce83f09))
    (.cut .s 0 (unpack 100 0x00001e0100060988e00060998006b659001e0100060a08e92f000060a1800001f70100060a58f00060a68030100060ad8b00060ae8150930100060b08b93f000060b184b09) (unpack 100
    0x00030100060788bee000607980001f001175a0001175a8e01000607d81f0000607f82b09001f001375a0001375a8e01000608581f096a0000608780000d60011659219f000609681909))))) (unpack 100 0x0)))) (.cut .s 0 (.cut .s 0 (.cut .t 24695 (.cut .t 24465 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (.cut .s 0 (unpack 100
    0x000004370100060608fe12000060618003d659002b701000606e8f901000605e8400000606f82001765901000606e81209) (unpack 100 0x0002f6000617001775a00617001775ace0100060488240a2909004965901000604584300006050800005970100060518001a4e15000060528004765921901000604f8350000605f84109)) (.cut .s 0 (unpack 100
    0x02003565900b36590100060258190000603080421900ad6590100060358150000604282109) (unpack 100 0x000301000600883501a400060088ee1b000060098001d65901000600683800006010800009575a8e010006011815095d0000601380400351a4e01000601e8110000602081d09000d6590100060188330000602383f09))) (.cut .s 0 (.cut .s 0 (unpack 100
    0x00000117004775a01e010005feb81900005fed8002b6592c00005ff5800536593f00005ff980006d6000d659219010005ff88190000600482509) (unpack 100 0x0000296000c57001f4abe010005fd381809010005fd082b00005fd5800256593e00005fda80000001a4e7a419010005fd981700005fe28001e010005fe88e93300005fe983f09)) (unpack 100
    0x000976000d65900136591300005f9f8000001f4e010005fa581100005fa6803010005fab8001a4e010005fa981b00005fac8270900616594f00005fae85b0900011605010005fb58b0005fb6815092192100005fbb80000176419010005fc081200005fc682192100005fce82d095e09)))) (unpack 100 0x0)) (.cut .t 24464 (.cut .t 24238 (unpack 100 0x0) (.cut .s 0
    (.cut .s 0 (unpack 100 0x0009562190001f4e010005f6581109010005f5c82700005f668000296001365900071701a8e010005f7481509010005f6682f00005f7683b090003002575a8eb0005f788000011731a8e010005f7e81500005f8082109219010005f7684700005f86800116419003b659010005f85819097009) (.cut .s 0 (unpack 100
    0x0003003d75a8eb0005f40800a3659001e010005f468e9010005f3e83600005f4880203000d75a3000d75a8e010005f5081c00005f5282809000d659010005f4d83e00005f5984a09) (unpack 100
    0x0000a763010005f288b9010005f1f81c00005f2982192b00005f2c800001f010005f3380003b75a8e010005f3182200005f3484190051a4e010005f3981109010005f3085000005f3b85c09))) (.cut .s 0 (.cut .s 0 (unpack 100 0x000116001365900176591300005f13800001f010005f1580006175a8e310005f1382200005f168219419010005f1283e00005f1d84a09)
    (unpack 100 0x00000001f010005eeb8e0005eec8180e1d00005eed8001f01a01e010005eee81409010005ee984b00005ef08051a01e010005ef3811096c00005ef580020043701a0043701a8e010005efa81c09010005ef482b00005efc83010005f038000c575a8e010005f0181f095a00005f0486609)) (unpack 100
    0x02006165900c7700d375a01e010005eb9819092500005ebb80200c7659419b0005ec98150900001f000d75a0000d75a8e010005ecd81f00005ecf8000e37010005ed08f0005ed181909000d6594f00005ed6800001360001a4e010005ede811091a00005ee08001d6592d00005ee8839099809)))) (unpack 100 0x0))) (.cut .s 0 (.cut .t 24236 (.cut .t 24016 (unpack 100
    0x0) (.cut .s 0 (.cut .s 0 (.cut .s 0 (unpack 100 0x0000d60001e010005e9b8e0005e9d81809001e010005ea08e9010005e9283b00005ea180002b7010005ea48001a4e1500005ea58000137010005ea88f0005ea981909002b659010005ea184f09) (unpack 100
    0x020013659001f7002975a001f7002975ace010005e8282409010005e7983a00005e848000116007f659419010005e8381900005e9382509)) (.cut .s 0 (unpack 100 0x00000117009d75acef0005e5e805010005e608bae90017659010005e5c83a00005e66800010d7010005e6d8010d7000d701a80005e6d8160e2900005e6e80089659419010005e6b84900005e7885509)
    (unpack 100 0x004219010005e3e8e0005e4880008375a01e010005e49815093100005e4b8000017701a00177001f4abe1500005e528001d659219010005e5083500005e5984109))) (.cut .s 0 (.cut .s 0 (unpack 100 0x0200176590011659f0005e3280000d60047659001f010005e3c80003d75a8e010005e3a82209010005e3183c00005e3d84809) (unpack 100
    0x0003010005e0d83001f001175ab0005e0d8150e2400005e0e8001d659010005e0b84100005e1082195000005e15800000677010005e1780002975a8e1900005e1880067659010005e1583600005e1d800496594900005e2485509)) (unpack 100
    0x000010005dd28001a4e1100005dd380531a531a4e010005dd881400005dda82009001e010005ddb8e95100005ddd8000b56000117010005de78f0005de88190900956592900005deb8350904219531a01e010005df6811091900005df8800003d60071659c0005e01800116591d00005e08829095209)))) (unpack 100 0x0)) (.cut .t 24014 (.cut .s 0 (.cut .t 23907
    (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (unpack 100 0x000351a4e010005db681100005db882192000005dc080013659000c5701a00c5701a8e01a1500005dc78000357010005dcb8031a4e010005dc981f00005dcc82b09001f659010005dc486109) (unpack 100
    0x004031a031a4e010005da081409010005d9d82300005da28002f701a01e010005da6815094800005da880000002f75a8eb0005da98219010005da782200005dae8000d6593509)) (unpack 100
    0x0004360029659c0005d6e8002b6590000d6219001e010005d7d8e91800005d7e824090001d64190053659f0005d8a8000356501a501a4e010005d9281409010005d8e82700005d948009d6593a095709))) (.cut .t 23905 (.cut .t 23795 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (unpack 100
    0x000010005d4b80001f01a70005d4b8110e2000005d4c8001e010005d518e9010005d4984600005d538000d659205010005d5e8b0005d5f81509009d7010005d608f9010005d5883509) (unpack 100 0x0000656419010005d3181200005d36800116592500005d3b80001d6000d701a000d701a8e010005d4081c09010005d3b82f00005d4282193e09)) (.cut .s 0 (unpack 100
    0x02000d6590010005d1d8b91500005d1e800000df7501a40005d258120e1700005d268219010005d2383000005d2880001e010005d2e8e0005d2f818095809) (unpack 100 0x02000d65980005cfb8043000d75a01e010005d03815091a00005d0582609000296003002975a8e010005d0e81500005d108210900116593100005d1383d09)))) (unpack 100 0x0))) (unpack 100
    0x0))))), ?_⟩
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_25 : Covered 5 13 ⟨⟨5,5⟩,⟨3,3⟩,⟨3,3⟩,⟨2,0⟩,⟨2,0⟩,⟨11299,11701⟩,⟨22191,25659⟩⟩ := by
  refine ⟨(.cut .s 0 (.cut .s 0 (.cut .s 0 (.cut .t 23796 (.cut .s 0 (.cut .t 23689 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (unpack 100 0x0000003b75a8eba0013659010005cdc81f00005ce1841900000257010005ceb8f0005cec8190e1e00005ced8001f6590001175a0001175a8e010005cf281c09010005ce985b09) (unpack 100
    0x02001197010005cc88f0005cc981909001f01a0001f4a7e010005cca81a093c00005ccc80000001f008b75abeea006d659010005cce82200005cd383001375a01e010005cd6815094700005cd885309)) (.cut .s 0 (unpack 100
    0x000001f4e010005ca781100005ca88000c1701a00c17001f4abe010005cac81f00005cae82b0900976595300005cb0802003b65980005cbb8000d6591909) (unpack 100 0x0000177010005c8c8001a4e150a001e010005c908e92a00005c918005006775a8e010005c9681500005c98821090400117010005ca08f91200005ca18001f6592509)))) (.cut .t 23690 (.cut .t 23583
    (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (unpack 100 0x000176006b659010005c7281600005c78800001f4e010005c7d81100005c7e81d0920301a3001f4a7e010005c8481700005c86823090049731a0049731a8e010005c8881c09010005c8085209) (unpack 100
    0x000136000004775a8e010005c5e81500005c60821092192d00005c638004004f7010005c688f9010005c6581c00005c69800597010005c6d8f93900005c6e84509)) (unpack 100
    0x02001165980005c2580009d60013659c0005c30816090200df7010005c378f91200005c38800476592509000176000d65900656591300005c46800011621980005c5280001e010005c538e0005c55818092e095109))) (unpack 100 0x0))) (unpack 100 0x0)) (.cut .t 23582 (.cut .s 0 (.cut .t 23480 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (unpack 100
    0x0000177010005c058f0005c068000137006175ace010005c0b819093600005c0d80001f701a01e010005c0e81500005c1082109001f641900bf7010005c1d8001a4e010005c1b81f09010005c1383509) (unpack 100 0x00029600bf659c0005bf4800301a4e010005bf681100005bf881d0900002560061659010005bf881600005c0082192500005c0183109)) (unpack 100
    0x0000537010005bba8000ad75a8e1900005bbb800031a4e010005bbb81100005bbd81d092194900005bc18000596002f659c0005bcb821919090001160013659002b6591300005bdd80000597010005bde8f0005bdf800896592000005be48000d65933095609))) (.cut .t 23478 (.cut .t 23374 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (unpack 100
    0x00001f01a01e010005b9e81400005ba0800256592700005ba68001d659000d60051a051a4e010005bb281400005bb482009419010005bad83609) (unpack 100 0x0000297010005b858f0005b868000d700b375a000d700b375ace010005b8c824094100005b8e8219000000d7010005b948001a4e1500005b958008b659010005b9183200005b98800476594500005b9b85109)) (.cut
    .s 0 (unpack 100 0x00000297003d75ace010005b6e81900005b70821901157010005b768f93900005b7780000897010005b788f0005b798031a031a4e010005b7c814093100005b7e84194009) (unpack 100
    0x000351a4e70005b50800976591800005b5580000d600e5731a00e5731a8e010005b5a81c092500005b5c831090200000d75a8e010005b63815091a00005b6584192909)))) (unpack 100 0x0))) (unpack 100 0x0))) (.cut .s 0 (.cut .t 23374 (.cut .s 0 (.cut .t 23271 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (unpack 100
    0x0003d6419010005b3381200005b3a80000d7001175a000d7001175ace010005b3f82400005b4183009025010005b488b9010005b4081800005b498004f6592b09) (unpack 100 0x000b36419010005b1d81200005b21800001a4e010005b2681100005b2881d090000136001f01e010005b2e81109010005b2a82400005b2f82193300005b3383f09)) (.cut .s 0 (unpack 100
    0x000176007f659003d731a003d731a8e010005b0c81c092c00005b0e80000011701a01e01aea219010005b0f81e00005b1583010005b178b93700005b1884309) (unpack 100 0x00001f01a0001f4a7e00c575a170a00716592300005aed804031a01e010005af1811091600005af3822090002f6001f659c0005afe8000d6591d09)))) (.cut .t 23270 (.cut .t 23168 (unpack
    100 0x0) (.cut .s 0 (.cut .s 0 (unpack 100 0x000001f010005acf8000b375a8e1800005ad080049659010005acd83500005ad182194400005ad6800000137301a40005adc8120e1700005add800177010005ade8f9010005ada83e00005adf82194d09) (unpack 100
    0x000356002b659c0005abc800a3659000000d7010005ac48001a4e1500005ac580010005ac78b9010005ac183800005ac8800116594b00005acb85709)) (unpack 100
    0x00001f7010005a8280001175a8e190a00a76592500005a87802000d65980005a8e8120904006b65980005a9580000d701a01e010005a9981500005a9b8210937090003002575a8e010005a9b81500005a9d8003b6592800005aa382190000d6001365900896591300005ab081f095a09))) (unpack 100 0x0))) (unpack 100 0x0)) (.cut .t 23164 (.cut .s 0 (.cut .t 23064
    (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (unpack 100 0x00004360002f731a8e010005a6b81509010005a6682800005a6d800176593b00005a6f800000477001f7000d75ac0005a7281a0e1f00005a738219010005a7083800005a798531a531a4e010005a7a814095c09) (unpack 100
    0x000616501a01e010005a51811091a00005a53803010005a588b0005a598150902001e010005a608e91100005a618001d6592409)) (.cut .s 0 (unpack 100 0x0000d6001d7001375a01e010005a39819092200005a3b80035659000004f7010005a458004f70013700c175ac0005a4581a0e2d00005a468419010005a4384600005a4882195500005a4d86109) (unpack 100
    0x000004375a0004375a8e1200005a1a8001f7010005a1f8f92f00005a208000296001d659c0005a288160900000d7006b75a000d7006b75ace010005a2a82400005a2c821900136593a00005a3284609)))) (.cut .t 23064 (.cut .s 0 (unpack 100
    0x00000025731a800059ea8120e170a001165923000059ee82190000001f4a7e0100059f6814000059f88001f001175a0001175a8e0100059f881f0943000059fa82195209000c163010005a068b91200005a0780017659002560011659419f936090100059e88) (unpack 100
    0x0000136419800059ba800001f4e0100059bf811000059c0821920090047600000d7001f4abe0100059c9818000059cb824090029659340940043659001765900136000d659001170100059e68f91d0930090100059b68ac000059e78)) (unpack 100 0x0))) (unpack 100 0x0)))) (.cut .s 0 (.cut .s 0 (.cut .t 22961 (.cut .s 0 (.cut .s 0 (unpack 100
    0x00676419000957000d75a00957000d75ace01000598c8240000598e83009000d621900b3659f90008b701000599f8f00059a0800116592190001d6000d659c00059ae830100059b08b923094a090100059858) (unpack 100
    0x000001375a0001375a8e12000059528030100059578b000595881509000d6002f659c9000013701a00137001f4abe01000596481f0000596680013659320000596882194109001d60001170100059708f00059718190900176592001165903001375a8e0100059838150921094e090100059508e6000059858)) (.cut .s 0 (unpack 100
    0x02003d659003b60053659c9400013731a01e010005931815000059338210900116592d09008b6030100059408b00059418150941900176004f659219f932090100059208870000594e8) (unpack 100
    0x00000d60013659c00058f08001d60000d731a01e0100058f9815000058fb821092a09004960001a01e0100059018110a160900716592609000d6006d6590000d700c175a01e01000590e819000059108250920001770100059188f00059198190900b565925095e090100058eb8da0000591c8))) (unpack 100 0x0)) (.cut .t 22762 (.cut .s 0 (.cut .s 0 (unpack 100
    0x004360059659001365920011659030100058d08b00058d18150921090025600000c575a8e0100058d9815000058db821090031a031a4e0100058dc814000058de820090301a301a4e0100058e2814000058e48219419260978090100058bc8) (unpack 100
    0x000097701000588d800977001f000d75ab000588d8190e2c0000588e821900000d7001775ace010005891819000058938002b6592c090000d6219800058a0841915090001f60011659c00058ad800676590083600bf659219f92e0901000588b8c0000058bd8)) (.cut .s 0 (unpack 100
    0x000017600025701000585f8f0005860819094000d659890089600017701000586d8f000586e8190900ad659290901000585886300005873824190301000587e8b000587f81509005360002570100058868f000588781909000a7731a8e010005889815093b0901000587286609d90000588b8) (unpack 100
    0x0000176009d659050100058308b00058318419180900051a4e010005836811000058388219001d659270901000582985d00005842800116219000d6590000957001175ace01000584e8190000585080013659008970100058558f93d0901000584185a09c7000058568))) (unpack 100 0x0))) (.cut .s 0 (.cut .t 22566 (.cut .s 0 (.cut .s 0 (unpack 100
    0x0000000d701a800057fa8120e17000057fb8000d6590065659001360047659219f90100057f884c00005811800301a4e7000581380035659000d659008b6002965930100058258b9190901000581184609) (unpack 100
    0x02002965900025701a0025701a8e0100057d481c000057d680000d731a01e0100057d6815000057d8821094d09003001375a8e0100057d9815000057db841900136592b090100057c8892000057e1802002b65900616594219001e0100057f88e914090100057e5831000057f983d09)) (.cut .s 0 (.cut .s 0 (unpack 100
    0x00001f006b75a01e31a11000057b88030100057b88b00057b981509219003b600000d700ad75ace0100057c1819000057c382509004770100057c88f93f090100057b5886000057c98) (unpack 100 0x040031a01e01000579e811000057a081d0920051a051a4e0100057a48140a19091e0900b560035659003b70100057b28f91d0901000579986f000057b38)) (.cut .s 0 (unpack
    100 0x000001000578380001d701a800057838120e210000578480095659001e01000578d8e901000578184e0000578e80001a0001f4a7ed000579080013659001165901000578e82f098d000057998) (unpack 100 0x002419001f6219890100057688180000577880001000577b8001000577b8be180000577c8000d659002f65901000577983c0964000057828)))) (unpack 100
    0x0)) (.cut .t 22374 (.cut .s 0 (.cut .s 0 (unpack 100 0x000656219004960017659c901000573b8200000574780030100057488b00057498005002b75a8e01000574b8150000574d82109001f51a01e0100057518140901000574685c00005753868090006d641900596590100057528190000575e800256000d6590001f4e0100057658110901000575e82b095409) (.cut .s
    0 (unpack 100 0x02050100057288b000572981509004365901000572382b0000572c804001165900bf65901000572d8190000573882509) (unpack 100 0x00300c1701000570c8001a4e150000570d8301000570d8b901000570a8380000570e80031a031a4ea00057128219010005710821096900005718804006b659301a301a4e0100057228140901000571882a0000572483609)))
    (.cut .s 0 (.cut .s 0 (unpack 100 0x0000476351a351a4e0100056f9814091d000056fb82192c000056fd8000067701000570280006575a8e190000570380001370100057058f000570681909000d70100057078f901000570085d0000570886909) (unpack 100
    0x000035600296590100056db816000056e08000d6001d6590100056e3816093c000056e98000137002b62190100056e9812000056f0800c165929000056f183509)) (unpack 100
    0x040011659004960013659c916000056b8800000357008b75ace0100056b9819000056bb80017659003d65933000056c383f090000100056c78b00056c88000d65900a3659000116219800056d58003b659190940000056d884c09))) (unpack 100 0x0))))), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_26 : Covered 5 13 ⟨⟨5,5⟩,⟨3,3⟩,⟨3,3⟩,⟨2,0⟩,⟨2,0⟩,⟨10922,11701⟩,⟨22191,25659⟩⟩ :=
  bisect .s 11298 node_13_24 node_13_25

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_27 : Covered 5 13 ⟨⟨5,5⟩,⟨3,3⟩,⟨3,3⟩,⟨2,0⟩,⟨2,0⟩,⟨10922,11701⟩,⟨7661,22190⟩⟩ := by
  refine ⟨(unpack 100 0x0), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_28 : Covered 5 13 ⟨⟨5,5⟩,⟨3,3⟩,⟨3,3⟩,⟨2,0⟩,⟨2,0⟩,⟨10922,11701⟩,⟨7661,25659⟩⟩ :=
  bisect .t 22190 node_13_27 branch_13_26

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_29 : Covered 5 13 ⟨⟨5,5⟩,⟨3,3⟩,⟨3,3⟩,⟨2,0⟩,⟨2,0⟩,⟨10922,11701⟩,⟨25660,30429⟩⟩ := by
  refine ⟨(unpack 100 0x0), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_30 : Covered 5 13 ⟨⟨5,5⟩,⟨3,3⟩,⟨3,3⟩,⟨2,0⟩,⟨2,0⟩,⟨10922,11701⟩,⟨7661,30429⟩⟩ :=
  bisect .t 25659 branch_13_28 node_13_29

set_option maxHeartbeats 600000 in
private theorem branch_13_31 : Covered 5 13 ⟨⟨5,5⟩,⟨3,3⟩,⟨3,3⟩,⟨2,0⟩,⟨2,0⟩,⟨10239,11701⟩,⟨7661,30429⟩⟩ :=
  bisect .s 10921 branch_13_23 branch_13_30

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_32 : Covered 5 13 ⟨⟨5,5⟩,⟨3,3⟩,⟨3,3⟩,⟨2,0⟩,⟨2,0⟩,⟨11702,12135⟩,⟨19538,22188⟩⟩ := by
  refine ⟨(.cut .s 0 (.cut .s 0 (.cut .s 0 (.cut .t 21998 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (unpack 100
    0x000c56000d65900a760025659c901000567c824000056898000017701a0017701a8e120000568f80013659001765901000568d83600005695842090002b64192190100056968150000569e8000df701a01e01ae00056a58000c170100056a58fa12092190100056a183b096009) (.cut .s 0 (unpack 100
    0x00000017731a8000566a8120e170000566b8004765900957002575a01e01000567181909010005668851000056738020035659004f731a01e01000567b8150901000567482b0000567d83709) (unpack 100
    0x00000d60001f4e0100056558110901000564e82400005656800013750005659821901000565881c09500000565c80000657011b75a01ef000566080000d70100056608f000566181909007165901000565e8470000566685309))) (.cut .s 0 (.cut .s 0 (unpack 100
    0x00001760001f701a01e01000563e8150000564082109001d65901000563b83b000056438000531a4e700056458001f01e010005648811090100056438300000564982193f098a0000564e8) (unpack 100
    0x0000000d7351a400056228120e170a21901000562082900005627800100056288001a0001f4a7e01000562b8170901000562683009690000562d80042190100056308e00056358004f6591f0000563982b09)) (unpack 100
    0x000116419030100055f88b00055f98007f6591c0928000055fc80008b6030100056048b000560581509000d6592500005607831090000011701a01e0100056098150000560b8219240000560d80011650100056158b91209460000561680002f641950100056208b91500005621821097709)))) (.cut .t 21998 (.cut .t 21816 (unpack 100 0x0) (.cut .s 0 (.cut .s 0
    (.cut .s 0 (unpack 100 0x000000d70100055dd8fe12000055de84192190100055db82e000055e680004370100055e88f00055e980031a031a4e0100055e9814000055eb82009000d6590100055e684e09) (unpack 100
    0x00008970100055c380089701197001175ac00055c381a0e2d000055c48050100055c88b00055c981509030100055cc8b00055cd8009d6591c090100055c187c000055cf80001f600011731a0011731a8e0100055d381c000055d5828092190100055d083e000055d884a09)) (unpack 100
    0x00200a36590100055958120000559b800031a4e7a001d65901000559b81b093d000055a080000d600031a4e01aa00055a88140900436590100055a482e000055ae83a090200836594190100055af815000055b7800025600136590011731a0011731a8e0100055c081c090100055b6836000055c2842096709)) (.cut .s 0 (.cut .s 0 (unpack 100
    0x00000177004f75a00177004f75ace1a00005581800c165901000557f837000055858219460000558b8000001f01000558c80002975a8e180a001165901000558a82e000055918001e0100055958e94a0000559685609) (unpack 100
    0x0002f60301000556e8b000556f815092000d6598928000055768004001f008975a0008975a8e01a18090100055788270000557c8004f700d375a01e01000557e81909500000558085c09)) (.cut .s 0 (unpack 100 0x00001160011701a0011701a8e01000555481c092500005556800976000d659c93f0000555e80001f6219419b000556681509) (unpack 100
    0x000001f4e700055398000df701a01e01000553e815000055408210900031a4e0100055418110000554380006d7001775ace010005543819093a097400005545800001370100055478f00055488219301000554d8b9290000554e83509))))) (unpack 100 0x0))) (.cut .s 0 (.cut .t 21816 (.cut .t 21638 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (unpack 100
    0x000136007f659001762198901000550c820000055188000496003b65921901000551b81900005525825090001f6419001f01a0001f4a7e01000552c81a090100055268300000552e8000d6004365900017731a8e0100055368150901000552d82f096f09) (unpack 100
    0x0000c760190100054df812000054e68000d64190100054e68120934000054ee80200001a4e01aaad900116590100054ef821000054f782d09000301a4e700054f88003d6594190100054f6825000055018000656002b659006165901000550181d0000550d829095e09)) (.cut .s 0 (.cut .s 0 (unpack 100
    0x00001d600676590100054cb816000054d38001770100054d58f933000054d680200029701a0029701a8e0100054da81c000054dc8280930100054dd8b90100054d6844000054de85009) (unpack 100 0x00001f6002b659c00054bc80001f0100054bd80031a400054bd8ee1e0a00176590100054bb834094e000054c1800005964190100054c0812000054c6821921000054cc82d09))
    (unpack 100 0x0004f6419200356598912000054908000ad60017659001f001d75a0001d75a8e01000549c81f092f0000549e83b09000100054a08000d65920013659891c000054a88000256009d659219f00054b3819094509)))) (unpack 100 0x0)) (.cut .t 21638 (.cut .t 21459 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (.cut .s 0 (unpack 100
    0x00001170100054728031a4e1500005473800001f4e0100054758110000547681d09501000547a8b90100054708590000547b8001160000d701a01e0100054818150000548382109001365901000547b83b09) (unpack 100
    0x0200d36590001f31a01e01000546181400005463821923090100054598390000546880002f60301a301a4e01000546c8140000546e8200900bf65901000546983a0000547084609)) (.cut .s 0 (unpack 100
    0x0000d600001f4e0100054478110000544881d090001e01000544d8e000544e84191b0901000544584f00005451800001000545280000d7003d75ac00054528160e25000054538000100054558b0005456815090531a4e010005456811090100054508690000545887509) (unpack 100
    0x000000d3701a8eb000542e8001d65901000542c8260000543382002965901000543581209480000543880000c1701000543b800c1701000543b8fe200000543c841900116590100054398400000544184c09))) (.cut .s 0 (.cut .s 0 (unpack 100
    0x0000676219001365901000541a819000054218000116001f01e01000542681109010005421824000054278006d6593709600000542d8) (unpack 100 0x004001f01a01e010005406814090100054018230000540880001a001a4ea000540980301a4e01000540b8110901000540783309660000540d8002001f659010005410812000054148000d659250000541983109)) (.cut .s 0
    (unpack 100 0x002001370100053ee8f912000053ef800053731a01e0100053f1815000053f380009575a0009575a8e0100053f681c09410963000053f88020000d70100053fe8f00053ff81909000d659250000540283109) (unpack 100 0x02002b659400136598912000053e080003b600116590001f4e0100053e88110921000053e982d09))))) (unpack 100 0x0)))) (.cut .s
    0 (.cut .s 0 (.cut .t 21459 (.cut .t 21288 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (.cut .s 0 (unpack 100 0x00001d70100053c38001d70061700bf75ac00053c381a0e2d000053c48030100053c58bae94190100053c1856000053cb8001760000117003d75ace01a12000053d081e090001f4e0100053d2811090100053cc84609) (unpack 100
    0x00000d70100053ab8000d7002f7001f75ac00053ab81a0e2d000053ac821900c560061659c90100053a9854000053b680003d600001f731a8e01ae00053bb81809000d6590100053b7832000053be83e09)) (.cut .s 0 (unpack 100
    0x00000d7001d75a000d7001d75ace1a0000539780049659001d60065659c9010005395845000053a08000002b75a0002b75a8e12000053a18219002965901000539f832000053aa83e09) (unpack 100
    0x020001f31a01e0100053818140a1909000b570100053858f000538680001175a0001175a8e01000538681c09390901000537e86500005388800059600116594190100053888190000539182509))) (.cut .s 0 (unpack 100
    0x00007f60017659c00053588201901000535b8e9260000535e8000029650100053668b901000536181c0000536782192b0000536983709040047659001e0100053708e901000536a82200005371800002f600e370100053778f90100053758200000537880013659330000537e83f097109) (.cut .s 0 (unpack 100
    0x0001f60531a531a4e0100053428140000534482009230100053498b9e9390000534a8000001e01000534d8e000534e8000d65901000534b829000053508006b6593c0000535384809) (unpack 100 0x0002560001e01000532b8e000532c8180900176419892b00005335800001170100053358f000533682190071659230000533b82f09))))) (unpack 100 0x0)) (.cut .t 21285
    (.cut .t 21115 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (.cut .s 0 (unpack 100 0x00536003b659001165900000c775a8e01000531e815000053208219001370100053248f935090100053168) (unpack 100
    0x000b3600001f4e0100053028110000530381d0900a76001d659c901000530083e00005308800003d701000530b8f000530c8006165900ad731a01e010005311815090100053098430000531384f09)) (.cut .s 0 (unpack 100
    0x040001e0100052ed8e00052ee81809004f6219890100052e8831000052f380000d60001e0100052f88e00052f9818092190100052f682e000052fe83a09) (unpack 100 0x000119705008375a8e31ae00052d58001f6590100052d282d000052d68002960190100052d8812094f000052de8000c160301a301a4e0100052e4814000052e6820090190100052de836000052e884209)))
    (.cut .s 0 (unpack 100 0x0001d6219002564198912000052b3800000d62190100052b5812000052b88001f01a001a4e0100052ba8170939000052bc8450900001360190100052bb812000052c08400116590100052c38120934000052c880000d6219002b70100052d08f90100052ca823000052d182f097309) (unpack 100
    0x040006770100052808fa1209003d6001f01e010005286811091a093500005287802000d659419b000528f8150900050100052938b00052948219180000529680301a01e0100052998110000529b8001365924094c0000529e80006b6001f659004965913000052a581f097b09)))) (unpack 100 0x0))) (.cut .s 0 (.cut .t 21115 (.cut .s 0 (.cut .t 21030 (unpack 100
    0x0) (.cut .s 0 (.cut .s 0 (unpack 100 0x000c56004f6590100052678160000526d80002b6001765901000526c816000052718220902000d65901000527081200005276800436592509) (unpack 100
    0x00030100052538b00052548001e0100052558e901000525182f000052568400ad70100052598f901000525681c095b0000525a800006b701000525d8f000525e803008b75a01e010005261815000052638210900537001375a01e010005263819095b0000526586709)) (.cut .s 0 (unpack 100
    0x0001f60013659c000524080030100052408b000524182191800005246824090000a36000d6590100052488160000524c8219250a2a09) (unpack 100 0x0002b6001e0100052288e915000052298000496001370100052308f91600005231822090000017731a8e01000523181500005233800c76592800005238800116593b09)))) (.cut .t 21029 (.cut .t 20944 (unpack 100
    0x0) (.cut .s 0 (.cut .s 0 (unpack 100 0x04006765901000520f8120000521580001d600356590100052178160000521b82209001162190501a4e0100052238110901000521e82709) (unpack 100
    0x00001f701a01e0100051fb815000051fd821924000052018000136003d751a01e010005206815091e0000520882a0900001f62190100052088120000520d80029659250000521083109)) (unpack 100
    0x000616001e0100051d68e915000051d780000b370100051d98f00051da84191c000051dc828090200100051e08b9001365915000051e482109000116219800051ea80030100051ee8b00051ef83009775a01e0100051f1815092e000051f383a09000a76000d659002565913000051f981f097309))) (unpack 100 0x0))) (unpack 100 0x0)) (.cut .t 20944 (.cut .s 0 (.cut
    .t 20862 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (unpack 100 0x0003d630100051c18b90100051bd81c000051c2800001e0100051c38ea00716590100051c1822000051c782e0902001370100051cb8f90100051c681c000051cc800596592f09) (unpack 100
    0x000065600896590100051a8816000051ac835001375a800051af80190100051ad81f0945000051b0800001e0100051b38e00051b48419001f70100051b98f92c000051ba83809)) (unpack 100
    0x0000d7001f31a01ea0005180800536591f000051818040013659800051898120900001f31a01e0100051898140000518b8000d6592700005190800176593a0900001e0100051938e0005194800116591f0000519780003b62198000519c8120900001a004365901000519e815000051a28219240a29096e09))) (.cut .t 20861 (.cut .t 20777 (unpack 100 0x0) (.cut .s 0
    (.cut .s 0 (unpack 100 0x000b56301a3001f4a7e01000516b8170901000516782a0000516d800035641901000516f8120000517381e090300c575a300c575a8e12000051788219001165901000517683209) (unpack 100
    0x0008362198000515980002f6001d659c0005160816090005001775a5001775a8e120a219010005161824000051658001f7001175a001f7001175ace01000516682409580000516886409)) (unpack 100
    0x000116019800051308000ad6003570100051358f9160000513682209020001d701a001d701a8e01000513881c0000513a82809000d659340000513e840090000d700b5701a00b5701a8e01000514081c0000514282192f0000514380002560029659c000514b81609000136419000d659f0005151819097209))) (unpack 100 0x0))) (unpack 100 0x0))))), ?_⟩
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_33 : Covered 5 13 ⟨⟨5,5⟩,⟨3,3⟩,⟨3,3⟩,⟨2,0⟩,⟨2,0⟩,⟨12136,12602⟩,⟨19538,22188⟩⟩ := by
  refine ⟨(.cut .s 0 (.cut .s 0 (.cut .s 0 (.cut .t 0 (.cut .s 0 (.cut .t 20697 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (unpack 100 0x00000d7007f75ac000511984190100051178230000511d8000356004770100051208f901000511c8200000512182c0902001765901000512081200005126800476592509) (unpack 100
    0x00001d601901000510381200005106800001f4e7a41901000510881709390000510b8000256003000d75a8e0100051118150000511382109000d659310000511583d09)) (.cut .s 0 (unpack 100
    0x00000d701a01e0100050ee815000050f08004f65928000050f28000136219800050f7812090000c76000d731a000d731a8e0100050fc81c090100050f982f000050fe82193e0000510284a09) (unpack 100 0x000301a4e7a001165911000050dd80003b6001f659c00050e58160900002570100050e58f00050e68007f65920000050eb8030100050ed8b00050ee815094509)))) (.cut
    .t 20696 (.cut .t 20616 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (unpack 100 0x00031a031a4eaa002f6590100050c481e000050c88000177001f01a001a4e31a10000050ce800676590100050cb831000050cf83d09002b62194190100050d181509) (unpack 100
    0x00000d70100050b08f00050b182191c000050b6800001a001a4e0100050b6814000050b88004765927000050bd833090000bf62190100050be812000050c18000d65925000050c583109)) (.cut .s 0 (unpack 100
    0x000117301000509e8b000509f82191c000050a08040011659800050a88120900300d375a300d375a8e0100050a881c000050aa800497002970100050ac8f00050ad81d09006d65950000050ae85c09) (unpack 100 0x0008360011659c000508e80002b600067701a8e010005091815091e0000509382a09020017659001f00df75a01e01000509981809240000509b83009)))) (unpack
    100 0x0))) (unpack 100 0x0)) (.cut .t 20616 (.cut .s 0 (.cut .t 20537 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (unpack 100 0x00095600356590100050768160000507b800001f01a01e01ad000507d8001365901000507a8280000507f834090241901000507e8e00050848000d6591f09) (unpack 100
    0x0000256004f7007175a004f7007175ace01000506482409010005061837000050668001170031a4e7000506880043659010005066826096d00005069800501000506c8b000506d80001d70100050708f000507181909419350000507384109)) (.cut .s 0 (unpack 100
    0x0002964198000505180001d62198000505681209000011600b3731a01e01000505b815090100050588280000505d8219370a3c09) (unpack 100 0x000031a4e7a0001175a0001175a8e01a1509230000503d800001f002975a0002975a8e01000503e81f000050408003d659320000504483e0900013600a3659c000504a8000d6591d09)))) (.cut .t 20536 (.cut .t 20456
    (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (unpack 100 0x0000d6001365901000502481600005029803000d701000502d8f000502e8001765901000502b82a0000502f8360900301a4e70005033821905003575a8e0100050368150901000503183709) (unpack 100
    0x0000d621980005017800001170100050178f00050188301000501c8b9260000501d8320900421901000501e8e00050218002f731a002f731a8e01000502381c09380000502584409)) (unpack 100
    0x000176000d659c0004fec8000136002f659c0004ff38160900011621980004ff880001f6001d659c0004ffc816092c09000c56219800050028000100050068006d659120000500981e0900000d7002b75a000d7002b75ace0100050098240000500b800116594193a0a3f097709))) (unpack 100 0x0))) (unpack 100 0x0))) (.cut .s 0 (.cut .t 20454 (.cut .s 0 (.cut .t
    20376 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (unpack 100 0x003010004fd58ba3010004fd88b9010004fd382500004fd98000002b701a8eb0004fdd8419010004fdb82200004fde82e090000d751a80004fe182190047659010004fdf82609) (unpack 100
    0x02019010004fc18e0004fc68000176001f659010004fc681600004fcb8220900000d701a000d7001f4abe01a180a002b659010004fca82e00004fd0800136594109)) (unpack 100
    0x020013659000d600bf659c91600004fa08000000d7005975ace010004fa181900004fa38001f002f75a0002f75a8e010004fa681f094800004fa8800011641980004fae812096a090008b6000d65900b36009d659c91a00004fb68024193010004fbe8b9110a16094009))) (.cut .t 20376 (.cut .t 20294 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (unpack 100
    0x020049659010004f8481200004f8880000137001d75a00137001d75ace1a0a419010004f8882c00004f8d838090001e40004f9180004f731a004f731a8e01a1500004f93821090029659010004f9084409) (unpack 100
    0x0000597000d75a00597000d75ace003575a2100004f7383005375a01e010004f7381509010004f7085000004f75800011621980004f7b8120904007f7010004f808f9010004f7b81c00004f81800176592f09)) (.cut .s 0 (unpack 100
    0x000116006b659c0004f6180000d6219010004f6481200004f6781e09000001f4e010004f6a81100004f6b800010004f6d8b0004f6e81509001f6593d00004f7084909) (unpack 100
    0x020001f4e010004f4a811091600004f4b800000d731a000d731a8e010004f4e81c00004f508001d6592f00004f5183b0900001e010004f558e0004f56800a36591f00004f588000c1621980004f5d812094109)))) (unpack 100 0x0))) (unpack 100 0x0)) (.cut .t 20295 (.cut .s 0 (.cut .t 20216 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (unpack 100
    0x0003d600177001375a00177001375ace010004f3882409010004f3483700004f3a8000896000d659010004f3981600004f4082209001f600656595010004f468b9010004f4082309) (unpack 100
    0x0002f6001e010004f258e9010004f2281f00004f26802419010004f288e0004f2d8180900310004f2e803010004f308b0004f3181509008b701a008b7001f4abe010004f3181f09010004f2d85100004f3385d09)) (.cut .s 0 (unpack 100
    0x003010004f0f8b0004f10800116591c00004f1580001f31a01e0071659010004f1681b00004f18827090000256419010004f1981200004f1e82192100004f2082d09) (unpack 100 0x000a760017659c0004eff802006765980004f0381209000836000d659c0004f08800000d7010004f098f0004f0a800536592000004f0f82c094609)))) (.cut .t 20217 (.cut .s 0 (.cut .t
    20181 (unpack 100 0x0) (unpack 100 0x03001f01e01aa0004ed783010004ed78b92100004ed880001360001a4e010004edb811091a00004edd82609004362190029659f9001f600011701a00117001f4abe010004eeb81f00004eed82b0920010004ef08b9e900013701a0013701a8e010004ef081c00004ef28000d6593010004ef88b93c098409)) (unpack 100
    0x000c760047659200976598900001f01e010004eb881100004eb98001f51a01e010004eb9814093500004ebb840095659894b09000053701a8e010004ec181500004ec38219006b60001f01e010004ec981100004eca81d09260904219010004ecd8e0004ed08001d6591f097109010004eac8e400004ed58)) (unpack 100 0x0))) (unpack 100 0x0)))) (.cut .s 0 (.cut .s 0
    (.cut .t 20141 (.cut .s 0 (.cut .s 0 (unpack 100 0x003d621900010004e8e8419e0004e9081809205010004e968b0004e9781509000d65921090001160017659c0004e9d84000117010004ea38f0004ea4819091e0900136004f659005965913094f09010004e868) (.cut .t 20102 (.cut .t 20062 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x0001e010004e758e0004e76800001f4e010004e7881100004e7981d0900003b731a8e010004e7981500004e7b8003b65928090001d60011659010004e8081600004e838000d6592909) (unpack 100 0x000043701a8eb0004e60800011731a0011731a8e010004e6381c00004e6582809001f60061659c90201940004e6e8043007f75a01e010004e71815091a00004e73826093809)))
    (unpack 100 0x0))) (.cut .s 0 (unpack 100 0x000013621980004e3d80002b7010004e3f8f0004e4084191c0900b5600c16590010004e48805010004e4a8bae91b092b09023010004e508b9e0004e5180013600001f4e010004e5781100004e5881d092609200176590035659f95309010004e388c200004e5e8) (.cut .t 20022 (.cut .t 19984 (unpack 100 0x0) (.cut .s
    0 (unpack 100 0x0501a01e010004e2681100004e288000d6590051a0059659010004e2d81500004e308210902419010004e308e0004e34800ad6591f09) (unpack 100 0x00011700f175a01e009575a1600004e13800256590000d6002f659c0004e1b8160900025700137010004e1d8f0004e1e82192000004e1f80006b7010004e208f0004e218006565920095009))) (unpack 100
    0x0)))) (unpack 100 0x0)) (.cut .t 19985 (.cut .s 0 (.cut .s 0 (unpack 100
    0x000001f001775abee0004df0800956591f00004df18000043731a0043731a8e010004df381c00004df58000d6592f00004df683b092001765900001f4e010004dfd81100004dfe81d0929092007f6594001d6598903010004e098b0004e0a8001165900957010004e108f92d094309010004dee8) (.cut .t 19950 (.cut .t 19910 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x001760001a001a4e010004dde81400004de082009001d6000d659c904001e010004de88e9010004de681b00004de98004f7010004ded8f93809) (unpack 100 0x20035659000013701a8e010004dcb81500004dcd80501a01e010004dce81100004dd081d094209000010004dd28b0004dd380001f4e010004dd4811092a00004dd584219493c09))) (unpack 100 0x0))) (.cut .s 0
    (unpack 100 0x002000137010004da38f0004da4819090010004da68002b65912092001165900536301a01e010004db3811091a092609010004da086800004db580001f01e003d75ae0004db780013659421949000d60000d751a000d751a8e010004dc381c00004dc58280900116593809010004db586b09e300004dc78) (.cut .t 19872 (.cut .s 0 (unpack 100
    0x2001d659000d37010004d958f0004d968000a3701a00a37001f4abe010004d9681f00004d9882b0948090065600136590002b75a0002b75a8e010004d9e81c092c09010004d8e8) (unpack 100 0x000001f01a7ea0004d7b805010004d7d8b0004d7e81509001160035659c9004960047659000d6419891609010004d7985f00004d8e8)) (unpack 100 0x0)))) (unpack 100 0x0)))
    (.cut .s 0 (.cut .t 19833 (.cut .s 0 (.cut .s 0 (.cut .s 0 (unpack 100 0x203010004d6d8b0004d6e815090004f7010004d6e8f0004d6f82191c0900001f4e010004d7581100004d7680001f7010004d768f0004d7781909000d6594109010004d688) (unpack 100
    0x00000d751a000d751a8e1200004d56800001f4e010004d5881100004d5981d09002f60001e010004d5e8e0004d5f8180921094004f659008b6001f659c91609010004d5488800004d678)) (.cut .s 0 (unpack 100 0x0000d60001f01e010004d4681100004d4781d0900ad6219890001f01e010004d4e81100004d4f800136594192709010004d4486500004d538) (unpack 100
    0x020000d7002575a000d7002575ace51a1d00004d3382909002b6003d659c9200116590001f01e010004d3e81100004d3f8001765924093009010004d3087a00004d418))) (.cut .s 0 (unpack 100
    0x0006d6006b659000d60043659c92009765900001f4e010004d1881100004d198001d65924093009010004d0985800004d1e802000d659004964198900001f4e010004d2881100004d298004765900a76592b09010004d1e84b00004d2e85709) (unpack 100
    0x0020083659001f6003b659c9010004ce682000004cee8000d603010004cf18b0004cf28150900356001d659c9010004cee836096600004cf8804002b6590001d700c175a01e010004cfe81900004d00803010004d008bae9350920013659419b9010004cf985800004d0986409))) (unpack 100 0x0)) (.cut .t 19684 (.cut .s 0 (.cut .s 0 (.cut .s 0 (unpack 100
    0x00011750004cd68000004775a8e001175a1200004cd881e0900d3603010004cdb8bae9150920001f7010004ce18f0004ce28190900116592509010004cd58) (unpack 100 0x020001f000d75a0000d75a8e01a1800004cc58240900c560017659c9010004cc184100004cc88000b3600676594001365989010004cc982000004cd482c09)) (.cut .s 0 (unpack 100
    0x02419000d3701a00d3701a8e010004cb381c00004cb5800116592f09010004caf84100004cb78000136000d6590010004cbf8b9010004cb982300004cc082f09) (unpack 100
    0x000301a4e70004c9d800001175a0001175a8e010004c9e81c00004ca082809001163001d75a3001d75a8e010004ca281c092509010004c9b87000004ca48020010004ca88b900001f4e010004cac81100004cad80053731a01e010004cae815093609010004ca685200004cb085e09))) (.cut .s 0 (.cut .s 0 (unpack 100
    0x002002b659010004c8a81200004c8e800656001e010004c938e9010004c8e81f094100004c948002003d659010004c9381200004c998001e010004c9b8e92e00004c9c83a09) (unpack 100 0x00000d6219010004c7781200004c7a8006d60029659c92c00004c808000510004c818001d659010004c8081c00004c8684000d659010004c86812093e00004c8984a09)) (unpack 100
    0x000a7621900017731a0017731a8e010004c5881c00004c5a800256592f093b00004c5b802006165900000d701a8e010004c6181500004c638009565928093400004c6684009000496005365900ef7010004c6d80017659010004c6b820093000004c6e80001f60011659019f0004c76819095909))) (unpack 100 0x0))))), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_34 : Covered 5 13 ⟨⟨5,5⟩,⟨3,3⟩,⟨3,3⟩,⟨2,0⟩,⟨2,0⟩,⟨11702,12602⟩,⟨19538,22188⟩⟩ :=
  bisect .s 12135 node_13_32 node_13_33

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_35 : Covered 5 13 ⟨⟨5,5⟩,⟨3,3⟩,⟨3,3⟩,⟨2,0⟩,⟨2,0⟩,⟨11702,12602⟩,⟨7661,19537⟩⟩ := by
  refine ⟨(unpack 100 0x0), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_36 : Covered 5 13 ⟨⟨5,5⟩,⟨3,3⟩,⟨3,3⟩,⟨2,0⟩,⟨2,0⟩,⟨11702,12602⟩,⟨7661,22188⟩⟩ :=
  bisect .t 19537 node_13_35 branch_13_34

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_37 : Covered 5 13 ⟨⟨5,5⟩,⟨3,3⟩,⟨3,3⟩,⟨2,0⟩,⟨2,0⟩,⟨11702,12602⟩,⟨22189,30429⟩⟩ := by
  refine ⟨(unpack 100 0x0), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_38 : Covered 5 13 ⟨⟨5,5⟩,⟨3,3⟩,⟨3,3⟩,⟨2,0⟩,⟨2,0⟩,⟨11702,12602⟩,⟨7661,30429⟩⟩ :=
  bisect .t 22188 branch_13_36 node_13_37

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_39 : Covered 5 13 ⟨⟨5,5⟩,⟨3,3⟩,⟨3,3⟩,⟨2,0⟩,⟨2,0⟩,⟨12603,13106⟩,⟨17458,19538⟩⟩ := by
  refine ⟨(.cut .s 0 (.cut .s 0 (.cut .s 0 (.cut .t 19393 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (.cut .s 0 (unpack 100 0x00300b375a300b375a8e1200004c438000d659000437010004c478f0004c48800296592009010004c4185300004c4c800011750004c4e84190097659010004c4d82309) (unpack 100
    0x000051a4e70004c308419000957010004c348f0004c3580191c09010004c2e83e00004c388020000a375a000a375a8e01a1500004c3d82109004773010004c3e8b0004c3f800136592009010004c3985400004c4086009)) (.cut .s 0 (unpack 100 0x00203010004c208b0004c21815094001365989010004c1e82e00004c28820025659004f659010004c28819095700004c2e8)
    (unpack 100 0x00007f6219010004c0c81200004c0f8000c7731a01e006775a1200004c138000d659010004c1082f095100004c1580001760002b7010004c188fa12090001f01e010004c1981100004c1a800716592409010004c1584d00004c1d85909))) (.cut .s 0 (.cut .s 0 (unpack 100
    0x0040053659010004bfa81200004c0080002b7008375ac0004c0280001f4e010004c0281109010004c00835095700004c0380203003b75a8ab9419010004c0581b0a2009) (unpack 100 0x0002b6002f6590010d75a01e00010d75a8eb9010004bee822093200004bf080000116219010004bf181200004bf580010004bf68006b659010004bf581c093e00004bfb84a09)) (unpack 100
    0x0000d60067659004f600c5659c91a00004bcb80001d600256592001f659891600004bd58220900002f7010004bd58f0004bd68219001760011659010004bdb816093600004bde800400617010004be08f9010004bde81c00004be18000d6001a0001f4a7e010004be68170920094c00004be8858099e09)))) (.cut .t 19394 (.cut .t 19253 (unpack 100 0x0) (.cut .s 0 (.cut
    .s 0 (.cut .s 0 (unpack 100 0x00001f51a051a4e01a1000004bb582190009d7010004bb78f0004bb8800436592009010004bb284d00004bba80001f01e010004bbb81100004bbc8000137010004bbd8f0004bbe819090101701a010004bc081209010004bb985a09) (unpack 100
    0x000011750004ba1800896592000d7003b75a000d7003b75ace010004ba6824092909010004ba084d00004ba880400010004baa8bae9000717010004bae8f0004baf800136592009010004ba783f00004bb084b09)) (.cut .s 0 (unpack 100
    0x000001e40004b918000d659009570010004b948b0004b95800c76592009010004b9084300004b968001362190011659010004b97819096c00004b9e8) (unpack 100 0x005001775a80004b7f84192001f01e010004b83811091609010004b7d83900004b8480000176002f7007f75a010004b8881609010004b8582900004b8a820071659010004b89812094b00004b8f85709))) (.cut
    .s 0 (.cut .s 0 (unpack 100 0x00006160001f4e010004b6f81109010004b6c82400004b70820011659010004b70812094600004b7480002f60010004b788b900b5659010004b7682300004b7d82f09) (unpack 100
    0x00000049701a8eba001e010004b5d8e9010004b5982800004b5e800116001d659010004b5d816094e00004b6180040010004b658b9010004b6381800004b6680013600137003d75a00137003d75ace010004b6b82409010004b68837095f00004b6d86b09)) (.cut .s 0 (unpack 100
    0x0002b600296590301a3001f4a7e010004b4b81700004b4d821926093600004b4f800000d60049659010004b5081600004b54820010004b588b9e93200004b5983e09) (unpack 100
    0x000067750004b3680010004b388b90001f01e010175a010004b3881800004b3a841927094700004b3d800000d7010004b3f8f0004b40803010004b408b0004b4181509002560067659c94000004b4884c09))))) (unpack 100 0x0))) (.cut .s 0 (.cut .t 19253 (.cut .t 19112 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (unpack 100
    0x0400176590025621989010004b1281c00004b1b8000a360011659000d621989010004b1b82000004b2482c09000013750004b26800017731a0017731a8e001375a1900004b28825090001f01e010004b2981100004b2a8003b6592409010004b2586a00004b2e84000d659219010004b2e815098f09) (.cut .s 0 (unpack 100
    0x02000d65903010004b058b0004b0683010004b088b92209010004b0083800004b09802004765900137010004b10800137010004b108f92009010004b0883600004b1184209) (unpack 100
    0x00001f6219010004aee81200004af18000d60011659010004af1816093800004af780000004f75a8eb0004af8800896590010004afe80059701a00597001f4abe010004afe81f092e09010004af685800004b0086409))) (.cut .s 0 (.cut .s 0 (unpack 100
    0x004001e010004ae08e9010004ade81b00004ae18006d6003b659010004ae3816094100004ae6800010004ae98419001e010004aed8e9010004ae88280a2d09) (unpack 100 0x0000536219010004acb81200004ad0800001d7006d75acefa000d659010004ad1823094500004ad58002001e010004ad98e9010004ad681b00004ada8009760017659010004ad9816094100004ade84d09))
    (.cut .s 0 (unpack 100 0x000ad605010004abd8b0004abe815093002b75a0017659010004ac0819093b00004ac280000177010004ac58f0004ac68001365900d36002f659c92e00004acc83a09) (unpack 100
    0x0000e5750004aa98000617010004aaa8f0004aab8190900bf63010004aaf8b912094200004ab0800001d7010004ab38f0004ab4821940011659892600004ab983209))))) (unpack 100 0x0)) (.cut .t 19112 (.cut .t 18973 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (unpack 100
    0x0003d60017659241949010004a8681c00004a908000256002f659000d600137006575a01e010004a96819092209010004a9083c00004a988480900310004a9982190010004a9e80089701a010004aa0812092109010004a9883d00004aa2800c76219004f659010004aa3819096609) (.cut .s 0 (unpack 100
    0x04002b65900007f75a0007f75a8e010004a7981c00004a7b80192b09010004a7584100004a7e80001f6000e9701a002575afa12092002965989010004a7f82f00004a8683b09) (unpack 100 0x0000476000d659010004a6381600004a6884001d659010004a68812093800004a6d8000013750004a6f80017659006b621989010004a6e82a00004a7483609))) (.cut .s 0 (.cut .s
    0 (unpack 100 0x002019010004a518e0004a56800136219010004a56812092e00004a5b800301a40004a5e8008365903010004a608b0004a61800356591c09010004a5c83f0a4409) (unpack 100
    0x000116000257010004a448f0004a4581909000717010004a458f0004a468000d65920094600004a498000001f01e31aa0004a4c80049659010004a4a82500004a4d840067659010004a4e812094700004a5085309)) (.cut .s 0 (unpack 100
    0x000043700e575a0043700e575ace010004a2e82400004a30800b365900596001f659c94500004a3880020025659010004a3881200004a3b8007f6000d7010004a3e8f9010004a3c820094200004a3f84e09) (unpack 100
    0x00010004a1e821900067701a0067701a8e010004a2181c00004a23800436592f094100004a2680421900117001f001f75a0001f75a8e010004a2b81f00004a2d8001165936093e00004a2e84a09))))) (unpack 100 0x0)))) (.cut .s 0 (.cut .s 0 (.cut .t 18972 (.cut .t 18838 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (unpack 100
    0x000136000013701a8eb0004a0081509008b60011659c90100049fe83600004a0680001d62190001f701a01e010004a0981500004a0b8000d6592809010004a0683e00004a0d84a090025621900136009d659c90010004a1880001f31a031a4e010004a1981700004a1b823094193509010004a0e85909) (.cut .s 0 (unpack 100
    0x00301a400049ee8000d65900116001a001a4e0100049f3814091d090100049ec840000049f58040049659200100049fa8b9e90100049f4822000049fb82e09) (unpack 100 0x004001e0100049dd8e90100049db81b000049de82002b6590100049df812093d000049e380006d6003565900001a4e0100049e6811000049e88001765924090100049e383e000049ea84a09))) (.cut .s
    0 (.cut .s 0 (unpack 100 0x0000116001f6590100049c9816000049cd8400d36590100049ce8120938000049d280000136004970100049d58f90100049d1820000049d68000497500049d682190100049d581c094c0a5109) (unpack 100
    0x000089600256590100049b8816000049bb8001a2190100049bd8110937000049c0800000d6001d6590100049c0816000049c580001f01e31aaa00c1751a00c1751a8e01a15090100049c48300956000049c886209)) (.cut .s 0 (unpack 100
    0x002419400049aa80000d70100049ad8f00049ae80065659200932000049b0802000d6593000d700ad75a000d700ad75ace0100049b3824000049b5841933093f000049b684b09) (unpack 100
    0x000296219001d70011701a00117001f4abe01000499b81f0000499d801932093e0000499e800000d731a000d731a8e01000499e81c000049a080061659001d6001170100049a58f9160949000049a685509))))) (unpack 100 0x0)) (.cut .t 18837 (.cut .t 18704 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (.cut .s 0 (unpack 100
    0x0000d60004970100049878f00049888190900c16003b659c901000498583a0000498e8000f175000498e821900136004f659c901000498d82a09) (unpack 100 0x00006d75000497680001f01e006d75ae0004977818090001770100049798f000497a8001365920090100049758590000497d800011600029701000497f8f0004980819092002f6598901000497c8360000498384209))
    (.cut .s 0 (unpack 100 0x0008b600b365924194901000496381c0000496c8000001f01a7ea000496d800476590001000496f8b0004970830100049718b9220901000496b84b0000497285709) (unpack 100
    0x0000011701a8a001770100049558f901000495282600004956805100049588000d65901000495781c09520000495b800301a4000495c80501000495d8b000495e8150942194901000495a8370000496184309))) (.cut .s 0 (.cut .s 0 (unpack 100
    0x0000003d7003575acefa001165901000494182300004945800006775a0006775a8e120a21901000494682409570000494a800003b600176590100049498160000494e8002f6002b65901000494d816093c0000495084809) (unpack 100
    0x00200176590100049308120000493480001f01e7a001e0100049388e9010004936824094600004939800200136590100049388120000493d8000d6001f65901000493c81609380000494084409)) (unpack 100
    0x003100049118000d6594002f751a002f751a8e01000491681c0921093700004918800001f01e010004918811000049198219007f60011659c92e0000491e83a0900421940004923800100049268019e91e0000492880003d600ad6590001000492c8b000492d8000d6591c092c0000492f838096609)))) (unpack 100 0x0))) (.cut .s 0 (.cut .t 18702 (.cut .s 0 (.cut .t
    18638 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (unpack 100 0x00017600b56590100048ff816000049018000596000d70100049068f90100049038200000490782c090000000d75a8eba001f01a0001f4a7e01000490981a090100049068360000490b82002965901000490a812095809) (unpack 100
    0x0005364190100048ee812000048f180200436590100048f3812000048f681e0900035600716590100048f6816000048f980001f64190100048f9812000048fe81e094409)) (.cut .s 0 (unpack 100
    0x0002b701a002b7001f4abe0100048de8001d65926000048e080004f60011659c00048e6816090000d6001e0100048e88e915000048e9800001f01a0001f4a7e0100048e981a000048eb821929000048ed835095a09) (unpack 100
    0x0000d701a01e0000d701a8eb918000048d08000116219800048d681209000100048d68419e00048d9800001f01e0100048d9811000048da85007175a5007175a8e0100048db81c093d000048dd849096509)))) (.cut .t 18636 (.cut .t 18569 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (unpack 100
    0x0200d3731a00d3731a8e01a15090100048bd824000048c08000256001370100048c58f90100048c1820000048c682c092003b65900616001170100048cb8f916090100048c582c09) (unpack 100
    0x0000d62190100048ad812000048b080002f64190100048b1812000048b581e0900009d630100048b78b90100048b581c000048b88051a000d70100048ba8f90100048b881f094b000048bb85709)) (.cut .s 0 (unpack 100
    0x0000d7301000489d8b000489e8000d701000489e8f92a0000489f8000836001a001a4e0100048a3814091d000048a582909000006170100048a58f00048a682191c000048a8840001f4e0100048aa811090100048a7820094c000048ab85809) (unpack 100
    0x00351a351a4ea000488b8004f659006b659220000488f80000d6003b701a003b7001f4abe01000489381f092800004895834090001360001f00e375a000e375a8e01000489681f0000489882b0920025659893e0000489b84a09)))) (unpack 100 0x0))) (unpack 100 0x0)) (.cut .t 18568 (.cut .s 0 (.cut .t 18504 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x0001764198000486e8000ad6001170100048708f916000048718220900001f630100048748b901000487281c00004875800116006d65901000487681609420000487884e090200a76590100048788120000487e800071621901000487d8120000488181e09000d641900296003b659c9010004882820096409) (.cut .s 0 (unpack 100
    0x0000d6001f01e01000485d811091a0000485e80001000485e8419e0004861818090020011659010004862812000048658000d751a01e000d65901000486681c093e0a4309) (unpack 100 0x042194000484e80001000484e80017659120000485181e0900001770100048538f0004854821900c77002570100048568f0004857800136592409440000485885009)))) (.cut .t 18504
    (.cut .t 18438 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (unpack 100 0x00001f01e01aa000483a800b56590100048388250000483e802004770100048408f901000483d81c00004841828090013600001f4e0100048448110a16093001f01e01000484681100004847830100048478b92a0901000484285709) (unpack 100
    0x000bf6301000482d8b9120000482e8000116001f65901000482d81600004831822090000677001f01e01aa00048348008b65901000483282900004835820047659010004836812094b0000483885709)) (.cut .s 0 (unpack 100
    0x00001f01e0100048198110000481a80043659240000481e80001000481e80001f4e01000482081109200000482182c090000256001d65901000482281600004825842190100048268e9320000482883e09) (unpack 100
    0x000176219009d659f000480e80001000480e8219e000481181809000496000d6590043730100048168b00048178004370100048178f92a093a0000481884609)))) (unpack 100 0x0))) (unpack 100 0x0))))), ?_⟩
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_40 : Covered 5 13 ⟨⟨5,5⟩,⟨3,3⟩,⟨3,3⟩,⟨2,0⟩,⟨2,0⟩,⟨13107,13652⟩,⟨17458,19538⟩⟩ := by
  refine ⟨(.cut .s 0 (.cut .s 0 (.cut .s 0 (.cut .t 0 (.cut .s 0 (.cut .t 18374 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (unpack 100 0x04002b70100047f98f90100047f681c000047fa80501a0190100047fc811000047fe81d0900d36419030100048048b00048058000d6591c0901000480083209) (unpack 100
    0x000100047e88000d731a000d731a8e01a15090100047e782e000047eb800035700c775a0035700c775ac90100047ed824000047ef830090000011701a8a2190100047f0818000047f580065600896590100047f4816093e000047f784a09)) (.cut .s 0 (unpack 100
    0x0002960035659c00047db80200136590100047dd812000047df81e09000001e0100047e18e00047e2800536591f000047e582001d6590100047e48120941000047e884d09) (unpack 100 0x02001d6590013659f00047cb8000100047ce8219e00047d0818090000357001375a00357001375ace0100047d1824000047d380011659400176598941000047d884d09)))) (.cut .t 18374
    (.cut .t 18310 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (unpack 100 0x0002f62190100047b7812000047b98000011701a8a4190100047ba818000047be82409000176000d6590100047be816000047c3800001a4e700047c5800100047c58b90100047c3828094e09) (unpack 100
    0x0005970100047a88f00047a980006b6001f659c00047af816090009564190100047ae812000047b380000d60190100047b4812000047b681e094009)) (.cut .s 0 (unpack 100 0x000357001e0100047988e00047998000d659230000479a8020011659800047a0812090003d6219800047a480351a00676590100047a5815000047a7821093709) (unpack 100
    0x0002f6030100047888b000478981509000ad75a000ad75a8e01000478981c093e0000478b80000d60013659c000479081609040061659800047958000100047968000d701a000d7001f4abe01000479681f092e0000479883a095009)))) (unpack 100 0x0))) (unpack 100 0x0)) (.cut .t 18311 (.cut .s 0 (.cut .t 18248 (unpack 100 0x0) (.cut .s 0 (.cut .s 0
    (unpack 100 0x0024190100047778e000477a800496001e01000477d8e901000477981f093b0000477e8000137005375a00137005375ac901000477f824000047818007f6219010004783812094609) (unpack 100
    0x000013600116590100047688160000476b80001e4a00c565901000476b818093e0000476e802000d65901000477081200004772800001f700b575aca001f001375a0001375a8e01a180901000477483500004778841096309)) (.cut .s 0 (unpack 100
    0x00011621900837301000475c8b000475d80191c09280000475e80003d6219010004760812000047638000001f4e7a30100047678b90100047658210000476882d094f09) (unpack 100 0x000176000d6590043659130000474d802001f65980004750812090003b600100047528b9120000475380002b641980004758812093409)))) (.cut .t 18247 (.cut .t 18185 (unpack 100
    0x0) (.cut .s 0 (.cut .s 0 (unpack 100 0x0000137006575ac000473a80301000473a8bae9000d6006b659c901000473883e0000473e80000049701a8eba002570100047428f901000473e8290000474380000d7001f75a000d7001f75ace1a0a002970100047468f901000474383a097309) (unpack 100
    0x00002b64190100047298120000472c800596001365901000472d81609380000472f802001d65901000473081200004734800000c57001175acefa21901000473381f0000473882b094d09)) (.cut .s 0 (unpack 100 0x00200716598000471d8000c165901000471e812092800004720800001770100047208f0004721800656592000004725800011600b3659caf93d09) (unpack
    100 0x040001a001a4e01ad000470d817092191f0000470e800011701a0011701a8e01000470e8001f659230000471082f09005001f75a5001f75a8e01000471181c0000471384192b0000471680001d630100047188b9120000471981e095909)))) (unpack 100 0x0))) (unpack 100 0x0))) (.cut .s 0 (.cut .t 18184 (.cut .s 0 (.cut .t 18122 (unpack 100 0x0)
    (.cut .s 0 (.cut .s 0 (unpack 100 0x00000d6001170100046fd8f90100046f9820000046fe80001175a0190100046fd8150945000047008000356001165901000470081600004703820083659010004705812093809) (unpack 100
    0x0000176000d6590100046eb816000046ee8000d7501a5001f4a7ed00046f082190100046ee828094e000046f180001164190100046f0812000046f580300c175a300c175a8e2190100046f681f000046f882b094d09)) (.cut .s 0 (unpack 100 0x00029600df65900100046e080013659120922000046e28020053659800046e6800013701a4190100046e78150a1a093009) (unpack
    100 0x0009d62190011659f00046d08000001f4e0100046d0811000046d1841920000046d382c090000d6019800046d68000fb7001170100046d88f00046d9800fb70100046d98f92e000046da83a095009)))) (.cut .t 18123 (.cut .t 18059 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (unpack 100
    0x00013600116590100046bb816000046c08000001f4e7a001f01a0001f4a7e01a13090100046c082b000046c383709000002975a0002975a8e12000046c5800436590100046c382f000046c68200476590100046c6812095109) (unpack 100
    0x000000137000d75acef00046ad8000d6590100046ab82a000046ae801939000046b0802001f6590100046b1812000046b481e090006d60190100046b5812000046b68000100046b8830100046bb8b90100046b7822000046bc82e095009)) (.cut .s 0 (unpack 100
    0x02004965901000469d8120000469f80000100046a08b00046a18004f6591c000046a482809002001f01e0100046a68110916000046a78400136590100046a68120938000046a984409) (unpack 100
    0x0002960301000468e8b000468f8150921921000046908000536001f659c0004695816090000100046958b0004696800356590001f01e010004698811000046998002f6592409440000469b85009)))) (unpack 100 0x0))) (unpack 100 0x0)) (.cut .t 18058 (.cut .s 0 (.cut .t 17998 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (unpack 100
    0x00001f731a8a01901000467c818000046808000071750004681800136590100046808200000468582c09001d64192008b6598901000468581c09) (unpack 100
    0x00002f6001f01e01000466e8110901000466b8240000466f841933000046718000c76001170100046758f9160000467682209000003d75a0003d75a8e01901000467681f000046788000d621901000467981209410000467b84d09)) (.cut .s 0 (unpack 100
    0x0001000465e8219e0004660800097600176590100046618160000466482209002006b659800046698001d60011659010004668816092c0a3109) (unpack 100 0x005301a301a4ea0004650814094191c0000465180000d6002b659c0004656816090001f60001170100046598f000465a8190900116002b701000465d8f916093c0000465e84809)))) (.cut .t 17997 (.cut .s 0
    (.cut .t 17966 (unpack 100 0x0) (.cut .s 0 (unpack 100 0x00501000463f8b00046408001f01e010004640811092a00004641800001f4e01000464281100004643800a365924094000100046488b0004649815092001365901000464a812093009) (unpack 100
    0x0004f7002b7000d75a002b7000d75ace1a0000463084192d000046318003d6590051a051a4e010004633814000046358219230900100046388000d6590007162198000463e812092809))) (.cut .t 17966 (.cut .t 17936 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x001762190001f001175a0001175a8e01000462381f00004625800596593209000c170100046288f00046298005970001f4e01000462c8110000462d8000d65928094509) (unpack 100
    0x04001a001a4e008975a1109160000461380029659200b565989000117000d75a00117000d75ace01000461980011701000461a8f9350000461b8001000461e800017701000461f8f00046208190928096d09))) (unpack 100 0x0))) (unpack 100 0x0))) (unpack 100 0x0)))) (.cut .s 0 (.cut .s 0 (.cut .t 17936 (.cut .s 0 (.cut .s 0 (.cut .t 17905
    (unpack 100 0x0) (unpack 100 0x0009560017659c00045f580002f70100045f58f00045f6819090003d60011659c00045f98160920035659001f6219891209000136001a001a4e010004603814091d0000460580008364190100046058120000460881e09000d600676590301000460c8b000460d80001f4e01000460f811092a093a098909)) (.cut .t 17904 (.cut .t 17874
    (unpack 100 0x0) (.cut .s 0 (unpack 100 0x0002f6219800045e780400bf659800045e98120900301a3001f4a7e0100045e9817000045eb80001375a0001375a8e0100045eb81c0943000045ed8001f01a0001f4a7e000d6590100045ee821097409) (unpack 100
    0x0089600100045d68b900116590200c770100045da8f912000045db81e0900002f731a002f731a8e0100045db81c000045dd8001d6592f000045de80001f6006d659c00045e2816095509))) (unpack 100 0x0))) (.cut .s 0 (.cut .t 17875 (.cut .t 17845 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x2419000b36000d6590100045c9816000045cb822090001360190100045cc812000045ce8000100045cf8b00045d0821918093a09) (unpack 100 0x0001a0047659b00045b88030100045b98b00045ba815090001f01a0001f4a7e0100045bb8003b65921000045bd82d0902001d70100045bf8f912000045c0800436050100045c48b00045c5815091e094009))) (unpack 100 0x0))
    (.cut .t 17844 (.cut .t 17813 (unpack 100 0x0) (.cut .s 0 (unpack 100 0x0001e0100045a58e00045a680011659419000977001f00d375a000d375a8e0100045ab81f000045ad8009770100045ad8f940000045ae84c09000256002b6590100045ae816000045b1824190100045b08e93209) (unpack 100
    0x0051a219700045988000d659006562198900029650100045a08b912000045a1803001a001a4e0100045a1814000045a380053659270a2c094e09))) (unpack 100 0x0)))) (unpack 100 0x0)) (.cut .t 17813 (.cut .s 0 (.cut .s 0 (.cut .t 17783 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x000f17001a001a4e010004586814000045888001f6592b0000458980001d600d365901000458b8160000458e8220903501000458f8b00045908007f6591c00004591800011701a0011701a8e120a419010004591824095009) (unpack 100
    0x0001160029659c00045798006d65900089701000457e80089701000457e8f9200000457f82c090000d62198000458480003d60049659caf92309))) (.cut .t 17783 (.cut .t 17753 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x03001f006775a0006775a8e01000456981f0000456b84192e0000456c80001e01000456d8e000456e82191b09001d6001365942190100045758e91c09) (unpack 100 0x0006162198000455d8000d65900000d75a0000d75a8e01000455e81c00004560800136592f0920001170100045658f0004566819090003560011659c0004569816093809))) (unpack 100 0x0))) (.cut .s 0
    (.cut .t 17754 (.cut .t 17725 (unpack 100 0x0) (.cut .s 0 (unpack 100 0x04003b6598000454f802000d65980004551812090300657001375a00657001375ace1a00004555830100045558b901000455383d00004556800001a4e7a008b70100045598f9010004556825097209) (unpack 100
    0x0051a0013659b000454080001170100045408f00045418190900001f01e010004541811000045428001d70100045438f92e0000454483a09000100045468002565912000045488000676003d659c000454d816093809))) (unpack 100 0x0)) (unpack 100
    0x0000176001d65921900b360025659c90010004526800100045288b900596004f659c9260901000451d8510000452c8400c5659000b570100045308f0004531819090017600df659c92419000d621989e901000452e84d09ae0000453d8))) (unpack 100 0x0))) (.cut .s 0 (.cut .t 17694 (.cut .s 0 (.cut .s 0 (unpack 100
    0x0006162190001770100045058f000450681909004360029659c9000d6001165900097701000450c8f000450d82191c092c0901000450086d000045108400a365900ad6219890007170100045178f00045188003b6594301000451d8b9e9300901000450f85009) (.cut .s 0 (unpack 100
    0x005100044f18001765900c16590004970100044f78f00044f8800136592009001f62190006b70100044fd8f00044fe8007165920092c090100044f0877000044ff8) (unpack 100 0x000256004f659000d659000537001d75a00537001d75ace0100044e68240a002b65930090011600100044ed8b900117001f01e0100044ee811000044ef821924093a090100044e088f000044f08)))
    (.cut .s 0 (.cut .s 0 (unpack 100 0x042190009d70100044d88f00044d98005965920092419001760065659c912090100044d3848000044e18) (unpack 100 0x00013600b56590001f01e0100044c8811000044c981d0900d360010170100044cc8f00044cd819092209000d60001f01e0100044d0811000044d181d09001d650100044d38b912093c090100044c589d000044d48))
    (.cut .s 0 (unpack 100 0x0200100044b88b90001170100044b88f00044b981909009760011659c9005360009570100044c08f00044c1819092006b731a006b731a8e0100044c381c09210947090100044b688e000044c58) (unpack 100
    0x000007f659050100044aa8bae9000d6003b659c90100044a8830000044ae8203100044b18b9006d60017659c90100044b08260966000044b68)))) (unpack 100 0x0)) (.cut .t 17575 (.cut .s 0 (.cut .s 0 (.cut .s 0 (unpack 100
    0x000836000c7701a00c77001f4abe01a180000449d824092501000449e8b9e90100044998470000449f8000d64192001f6598901000449f81c09) (unpack 100 0x00001f31a031a4ed000448d80501000448d8bae90043659001162198901000448b842000044918000136000100044958b000449681509030100044968b0004497841918090100044918440000449985009)) (.cut .s 0
    (unpack 100 0x0421900a365900116008b659c901000447b8230000448380001d6419001370100044888000d659160901000448382c0000448983809) (unpack 100
    0x00000b375000446e80001f01e00b375aea1109001365901000446d83500004471800476001f01a001a4e01a10090100044728230968000044758003100044768002b6592001d701000447a8f912090100044758320000447b83e09))) (.cut .s 0 (.cut .s 0 (unpack 100
    0x00002560013659002f65901000445d81d00004461800176219010004463812093f0000446680000d6419000100044688b0004469800df6591c090100044668320000446b83e09) (unpack 100
    0x000001f01a0001f4a7e10000044508001d65901000444e82d00004451821900116004f659010004453816095600004457800001f01e219010004458814000044598000d6008965901000445a816093a0000445d84609)) (.cut .s 0 (unpack 100
    0x0024194000444280001e0100044438e000444481809001a219010004445811093f0000444880000c764198000444c8001770300ad75a8eb000444d801901000444b826093c0000444e84809) (unpack 100 0x0031000443280001f002975a0002975a8e01a180a1d0921900116000d659c93d0000443980003d60049659001000443e800136591209220000444082e09)))) (unpack 100
    0x0))))), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_41 : Covered 5 13 ⟨⟨5,5⟩,⟨3,3⟩,⟨3,3⟩,⟨2,0⟩,⟨2,0⟩,⟨12603,13652⟩,⟨17458,19538⟩⟩ :=
  bisect .s 13106 node_13_39 node_13_40

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_42 : Covered 5 13 ⟨⟨5,5⟩,⟨3,3⟩,⟨3,3⟩,⟨2,0⟩,⟨2,0⟩,⟨12603,13652⟩,⟨7661,17457⟩⟩ := by
  refine ⟨(unpack 100 0x0), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_43 : Covered 5 13 ⟨⟨5,5⟩,⟨3,3⟩,⟨3,3⟩,⟨2,0⟩,⟨2,0⟩,⟨12603,13652⟩,⟨7661,19538⟩⟩ :=
  bisect .t 17457 node_13_42 branch_13_41

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_44 : Covered 5 13 ⟨⟨5,5⟩,⟨3,3⟩,⟨3,3⟩,⟨2,0⟩,⟨2,0⟩,⟨12603,13652⟩,⟨19539,30429⟩⟩ := by
  refine ⟨(unpack 100 0x0), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_45 : Covered 5 13 ⟨⟨5,5⟩,⟨3,3⟩,⟨3,3⟩,⟨2,0⟩,⟨2,0⟩,⟨12603,13652⟩,⟨7661,30429⟩⟩ :=
  bisect .t 19538 branch_13_43 node_13_44

set_option maxHeartbeats 600000 in
private theorem branch_13_46 : Covered 5 13 ⟨⟨5,5⟩,⟨3,3⟩,⟨3,3⟩,⟨2,0⟩,⟨2,0⟩,⟨11702,13652⟩,⟨7661,30429⟩⟩ :=
  bisect .s 12602 branch_13_38 branch_13_45

set_option maxHeartbeats 600000 in
private theorem branch_13_47 : Covered 5 13 ⟨⟨5,5⟩,⟨3,3⟩,⟨3,3⟩,⟨2,0⟩,⟨2,0⟩,⟨10239,13652⟩,⟨7661,30429⟩⟩ :=
  bisect .s 11701 branch_13_31 branch_13_46

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_48 : Covered 5 13 ⟨⟨5,5⟩,⟨3,3⟩,⟨3,3⟩,⟨2,0⟩,⟨2,0⟩,⟨13653,14246⟩,⟨15777,17457⟩⟩ := by
  refine ⟨(.cut .s 0 (.cut .s 0 (.cut .s 0 (.cut .t 17341 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (.cut .s 0 (unpack 100 0x00051a051a4ea0004425841900b56590011600100044288b9120901000442383e00004429800536002965900117501000442f8b00044308001170100044308f92a0901000442b84409) (unpack 100
    0x0000a37500044168000d659001a49006b60035659c90100044158340000441b80200011701000441e8fa12090301000441f8b00044208219180901000441b83d0000442384909)) (.cut .s 0 (unpack 100 0x0002b64192190001000440a8b000440b801918090100044058310000440d8000136002f659400a76598901000440d8200000441382c09) (unpack 100
    0x0020001e001775abae900116590100043f7822000043fc8000d70100043fd8f93f000043fe8000176000d6590001f006d75a0006d75a8e01000440181f000044038001d65932090100043fe84c0000440685809))) (.cut .s 0 (.cut .s 0 (unpack 100
    0x00001f6000100043ea8b00043eb815092190100043e882b000043ed8005960190100043ee812094d000043f080000137500043f18030100043f28bae90005970100043f38f00043f484191c090100043f0849000043f685509) (unpack 100
    0x00200676590100043d8812000043dc80011659000d6001f01e0100043e1811090100043de824094d000043e280000bf600536590100043e2816000043e582002f6590100043e58120938000043e784409)) (.cut .s 0 (unpack 100
    0x000013630100043cd8b912000043ce80001e0100043ce8e00043cf81809031a0013701a00137001f4abe31a18090100043d082a0968000043d3800001a00656590100043d4815000043d7800357501a501a4ea00043d884190100043d6825094a000043d985609) (unpack 100
    0x0000d6003565900100043c08b9200176598923000043c58000001f4e0100043c5811000043c6821900257009770100043c98f00043ca800257009775a00257009775ace0100043c982409450969000043cb87509))))) (.cut .t 17342 (.cut .t 17227 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (.cut .s 0 (unpack 100
    0x020017659000d6594001e0100043b58e911090100043af82e000043b680031a400043b880004f70100043b88f00043b98190900100043bb8419e90100043b684509) (unpack 100 0x0001d600e365921900436006b70100043a68f916090100043a0833000043a7800000a770100043aa8fa12090013600b570100043ae8f916090100043a883b000043af84709)) (.cut .s 0 (unpack
    100 0x02030100043958b000439681509002f6594001f65989010004391835000043998000001f4e7000439a800136592001f01e01a01000439e81409190901000439983f000043a084b09) (unpack 100
    0x004001a4901901000438481400004388800176004f659010004389816093a0000438b80200001f4e01aa000438e81409000257004f75a01af00043908000d659200901000438c8470000439285309))) (.cut .s 0 (.cut .s 0 (unpack 100
    0x000010004376800d370100043788f9001165901000437582d0000437984002965901000437b812094f0000437e8000476001a492301a0100043818e9110901000437e82a0000438383609) (unpack 100
    0x0000a362190100043668120000436980013659031000436d821901000436c818094100004370800000d60049701a89010004370819000043728002b60071659010004372816093f0000437584b09)) (.cut .s 0 (unpack 100
    0x0000956000d659c000435b800116590047701a41901000435e81509360000436080000001f4e51aaa001770100043648f9010004361828000043658001f6001e005975ab901000436581c09540000436786009) (unpack 100 0x024190011659000d60001f4e010004352811091a092900004353800006d70100043538f0004354800100043568b92001d65989300000435983c09)))))
    (unpack 100 0x0))) (.cut .s 0 (.cut .t 17228 (.cut .t 17115 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (.cut .s 0 (unpack 100 0x0051000433f80351a400043408e9002565900bf60049659c901000433e83a00004345820001f01e31aa000434881409003b6001f659c901000434683109) (unpack 100
    0x0000fb75000433184190009570100043338f000433481909200436598901000433084300004336800002f700ad75ac00043388003565920017659890100043368310000433e83d09)) (.cut .s 0 (unpack 100
    0x00001e001175ab00043228001165900100043268b95001770100043268f00043278001d6592009010004320857000043288020001000432a8bae900c560067659c90100043288290000432e83509) (unpack 100
    0x00001000431580001a4a79219010004314821000043188001773002575a8000431a8000d65901000431882709580000431b8000013751a8000431d80013659008b6002f659c901000431b8310000432183d09))) (.cut .s 0 (.cut .s 0 (unpack 100
    0x000002575000430680011659008b70100043088f9010004305831000043098000bf75a001365901000430b819095a0000430e804000d659001d62198901000430d81c0a2109) (unpack 100
    0x00000ef75a00a76590100042f7819000042fa841900049731a8a00896590100042fc81c09480000430080200c1659530100043038b0004304800176591c090100043008320000430583e09)) (.cut .s 0 (unpack 100
    0x000001175a002f7002975a001175a13090100042ea829000042ed8009d659200df6590100042ef8120952000042f180040190100042f28e00042f582007f6590100042f5812092e000042f883a09) (unpack 100 0x000001f4e01aa00042dd80083659219009564198928000042e18000001f4e0100042e3811000042e4821900e3659003b600100042e88b912093d000042e984909)))))
    (unpack 100 0x0)) (.cut .t 17115 (.cut .t 17003 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (.cut .s 0 (unpack 100 0x000476000d6590011659003d6219890100042ce827000042d4805005375a800042d6800001f4e0100042d7811000042d881d094000d659890100042d484709) (unpack 100
    0x0001362190351a0100042c38e00042c5818090000d70100042c58f00042c684191c090100042bf84e000042c780004f60006170100042c88fa1209000d730100042cb8b00042cc8001765920090100042c6849000042cd85509)) (.cut .s 0 (unpack 100
    0x0001f6006b65900100042b68b900356003b659c90100042b2831000042b98000716000d6592001f01e008b75a0100042be818091d090100042b9837000042c084309) (unpack 100
    0x0040008970100042a48fa120900176590100042a2828000042a880011600256590100042a7816094e000042ab8020501a400042ad8e9002f659002b7004970001f4e7a0100042ae818000042b08000d6592f090100042ab855000042b186109))) (.cut .s 0 (.cut .s 0 (unpack 100
    0x0000011730001f4e7aa000429881809001170100042988f90100042968380000429982000d65901000429a812095a0000429d800002b65923001175a0100042a181209170901000429e82d0a3209) (unpack 100
    0x0042190100042888006d659150000428b800116001f01e51a01ad901000428c81e0943000042908002001365901000428f8120000429380029731a0017659010004293819093b0000429584709)) (.cut .s 0 (unpack 100
    0x00001d7005375a000d65901000427b81d0000427d80059659230100042808b9e9400000428180000136001d6590100042828160000428580004f65901000428681209380000428884409) (unpack 100
    0x00002b751a8000426d82190017659003d6000d659c92a000042738000a76000100042748b000427581509419050100042778b00042788001f01e001375a010004279818093109560000427b86209))))) (unpack 100 0x0)))) (.cut .s 0 (.cut .s 0 (.cut .t 17003 (.cut .t 16893 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (unpack 100
    0x000296000d6594190011621989010004250823000042588000c76003b659002b6419890100042588200000425e82c0900301a4000426080071659000117006575a0100042618160000426382209001160013659c901000425e85300004265800c1600025731a8ab9201949010004266822098509) (.cut .s 0 (unpack 100
    0x0000001f4e700042448030100042458b0004246815092190100042438370000424880005365901000424881209590000424b8000001f4e01aaa219000d7001f01e01000424e8110000424f8000d701000424f8f9320901000424b8500000425085c09) (unpack 100
    0x00006762190013659010004235819000042388001760011659010004238816093f0000423d8002000d659003d65901000423c81900004240800976419010004240812093b0000424384709))) (.cut .s 0 (.cut .s 0 (unpack 100
    0x0040001f01e001375aea1109001f01e01000422b811090100042288350000422c8200b365901000422b81209570000422e8000e56002965900100042338000d659120901000422f82c0000423583809) (unpack 100
    0x00002f62198000421c800001f4e01000421d8110000421e81d0900496001f65901000421d816094d00004220800400616590100042208120000422280089659004760017659010004225816093f0000422884b09)) (.cut .s 0 (unpack 100
    0x0000836301a4901000420c8150000420e80035659001d600e57008975a31af9010004210820094c00004213800001160190100042138120000421582001770100042188f91209340000421984009) (unpack 100
    0x000001f4e700041fe80001f01e001175a01a110000420081d09000100042008bae9000d6003d70100042048f916095c0000420580241900100042088b900001f4e010004208811000042098006b6592409390000420b84509))))) (unpack 100 0x0)) (.cut .t 16893 (.cut .t 16786 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (.cut .s 0 (unpack 100
    0x000296001765900956592002b659890100041f0827000041f780001f01e700041f9803006175a01ab00041fb8150920013659890100041f883e09) (unpack 100 0x0000d6219001a490000d70100041e78f00041e88006565920090100041e383c000041ea8024193001e0100041ee8e00041ef8001f6591f090100041e9831000041f083d09)) (.cut .s 0 (unpack 100
    0x0001f600100041d88b9000d6592419490100041d6829000041dd80002560011659003d6019890100041de820000041e382c09) (unpack 100 0x05021900976590100041c8815000041cd8500b575a00176590100041cc819093e000041ce80000017701a8a0013659008b6590100041ce823000041d3840190100041d38e93f000041d684b09))) (.cut .s 0 (.cut .s 0 (unpack
    100 0x00000d600176590011731a0100041be812090100041bb82c000041c08004360190100041c0812094e000041c180040013731a890100041c2815000041c48250100041c78b90100041c5818093d000041c884909) (unpack 100
    0x00002f600596590100041ac816000041ae8007165900100041b1800136590100041b081c0949000041b48002000c775a8900476590100041b581c000041b8800116005970100041b98f90100041b7820094c000041ba85809)) (.cut .s 0 (unpack 100
    0x0030100041a08419e00041a180003d70100041a28f00041a381909001370100041a58f946000041a6800000d64190100041a7812000041aa823004375a01ab90100041a9818093a000041ad84609) (unpack 100 0x000296002b659219003560001f4e010004197811091a092d0000419880001762190065659000d600fb7004975a01000419e816091f0932000041a083e09)))))
    (unpack 100 0x0))) (.cut .s 0 (.cut .t 16785 (.cut .s 0 (.cut .t 16732 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (unpack 100 0x0000035731a8941901000418681800004188800256219010004189812093a0000418b80001d6001f01e01000418e8110901000418b8240000418f8001370071701a800041908001165901000418e827095b09) (unpack 100
    0x00400ef701a89010004177815000041798219240000417b80009d600bf65901000417b8160000417e822090000e375a5300e375a8000418081209000d65901000417e82f000041818000e36001f701a006d75af90100041828200000418582c096b09)) (.cut .s 0 (unpack 100
    0x00000d701a0100041698120000416b800177006b701000416c8f000416d81d09000d659460000416e80400a765980004171812090000053701a8a002b65901000417081c00004174800296219010004173812093e0a4309) (unpack 100
    0x000c560013659419f00041608000297001770100041608f00041618001f65924000041628300900004370100041648f000416582190002570100041668f0004167819093010004168800d365912094f0000416985b09)))) (.cut .t 16732 (.cut .t 16678 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (unpack 100
    0x0000d60011659002565901000414f81d0000415380000137003b75ac000415582190100041538230000415682f0940002b70100041588fa1209001170001f4e01000415a8110000415b8219240901000415684909) (unpack 100
    0x00002f60061659001165901000414181d00004146823001d75a8901000414681509420000414880000e97500041498001d6592190100041488230000414c8000b56001365901000414d81600004150822095509)) (.cut .s 0 (unpack 100
    0x0001d60001170100041378f0004138819090001f4e010004138811093700004139800000d70100041398f000413a8006d659200000413c82c09002001000413d8b901000413b8180000413e80025701000413f8f9350000414084109) (unpack 100
    0x02000d659001f01e004975a01000412981809240000412b8024194000412e8e900501000412e8b000412f830100041308b900ad65929000041318000176003b70100041348f91600004135822095b09)))) (unpack 100 0x0))) (unpack 100 0x0)) (.cut .t 16678 (.cut .s 0 (.cut .t 16626 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (unpack 100
    0x00301a4000411b8004f6590065701000411e8f90100041198300000411f8000116001765901000411e81600004121822090031a4a0001770100041238f000412481909001364198901000412183809) (unpack 100
    0x02005365901000410d8301000410f8b91f000041108000001f4e700041118002b6590100041108220000411482e09000002b701a800041158000d659010004113823000041168219320000411880002960001f4e01aa901000411881b0000411a827096909)) (.cut .s 0 (unpack 100
    0x00000d7008b7001175ac00041028008b65901000410082b000041038301a0100041038e9470000410580001000410580011659120000410681e090001d70100041088f000410980007f6000d65901000410a8160000410d822093f09) (unpack 100
    0x0000177500040f38419002f70100040f68f923000040f7803006170100040f78f00040f882191c000040f9828090000d60013659419f00040fe802002565980004100812092f09)))) (.cut .t 16627 (.cut .t 16574 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (unpack 100
    0x000596001a4900976590100040e681c000040eb80009d70001f4e7a00df6590100040eb81f000040ed82b0900896219000d60017701a0100040f1812091b090100040ed83109) (unpack 100
    0x00001f62190100040d8812000040db8002965925000040dd8042190100040dd8e00040e0818090000116000c775a890190100040e081c000040e38004764190100040e3812093e000040e684a09)) (.cut .s 0 (unpack 100
    0x000c56419019b00040ce800002b70100040cf8f00040d08001365920000040d282c090005360011659019f00040d68000e560190100040d68120a17093409) (unpack 100 0x000296001a49219001f60198918000040c3800000d70100040c48f00040c580001e0100040c68e00040c78180900436593c000040c880006b6219800040cb812095e09)))) (unpack 100 0x0))) (unpack
    100 0x0))))), ?_⟩
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_49 : Covered 5 13 ⟨⟨5,5⟩,⟨3,3⟩,⟨3,3⟩,⟨2,0⟩,⟨2,0⟩,⟨14247,14893⟩,⟨15777,17457⟩⟩ := by
  refine ⟨(.cut .s 0 (.cut .s 0 (.cut .s 0 (.cut .t 16573 (.cut .s 0 (.cut .t 16521 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (unpack 100 0x0200177001f01e51a01ad00040b581b094190100040b182d000040b68000136000d6590100040b6816000040b88220900001f01e01aaad920017659890100040b882409) (unpack 100
    0x00003d60095659c00040a6800596591d000040a880004f630100040aa8b90100040a881c000040ab828090003562194190100040aa815000040ae80007f600c16590100040ae816000040b1822094709)) (.cut .s 0 (unpack 100
    0x000011600c7659c0004098800100040988b9230000409980000d6006d65901000409b8160000409d8220900003b6004965901000409e816000040a080001f01e0100040a0811000040a181d09051a2190100040a181109580a5d09) (unpack 100
    0x00501a4000408b80011659001d6590013621989260000408f800001e0100040908e0004091800100040918b92192800004094800025641980004096812094a09)))) (.cut .t 16521 (.cut .t 16469 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (unpack 100
    0x00421901901000407e8110000408080001175a0001f4e001175ae9010004081822094300004083800029641901000408381200004086800836000d659010004086816093809) (unpack 100
    0x00000d70100040708f00040718002b70100040738f92a0000407480001370100040758f00040768190905003b700c775ac00040788001d65950100040788b901000407683400004079800001f75a0001f4e001f75ae901000407b8220000407d82e097209)) (.cut .s 0 (unpack 100
    0x000001f4e010004062811000040638000d65900bf6592b000040668020067659800040698120900001760190100040698120000406b80007f701000406c8f000406d81909000d641901000406d81209510a5609) (unpack 100
    0x00000d75a419219e000405880002b60053659c000405c8160900301000405c8b000405d8001000405e8b900356592900004060800025621980004062812094b09)))) (unpack 100 0x0))) (unpack 100 0x0)) (.cut .t 16470 (.cut .s 0 (.cut .t 16417 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (unpack 100
    0x00003b6004765900df65901000404981d0000404d8003d6001165901000404d81609430000404f803100040518000d659001f6000d70100040558f9160901000405083609) (unpack 100
    0x00001360025701000403e8f901000403c8200000403f84192f00004040800001e4a0011731a01ab901000404081e0000404382a09000011621901000404281200004045800256592500004047800000d7001775ac000404882190100040468230000404982f096409)) (.cut .s 0 (unpack 100
    0x000136006b6590001f4e010004031811092100004032800003570100040348f000403582191c00004036828090000d600ad6590100040368419190000403880001760053701a01000403b812091b0000403d827095009) (unpack 100
    0x0003d60008b70100040238f000402481909001f01e010004025811093700004026802001170100040278f9120000402881e090001760011659219000d601989190000402e82509)))) (.cut .t 16417 (.cut .t 16366 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (unpack 100
    0x00000d75a21930100040188b901000401682200004019800001f01e001375aea003d701000401c8f901000401982c0000401d8380920011659006764198901000401d81c09) (unpack 100
    0x00400c76590011701000400c8f90100040098230000400d80059701a21901000400d81509480000400f8005100040108419001f65901000400f81f0000401380001360190100040148120000401681e094d09)) (.cut .s 0 (unpack 100
    0x0000177010003ffd8f0003ffe82191c0000400080000d7002b75a004f65901000400081d00004002829090000a360029751a8901000400381900004005800496592c0000400680001160190100040078120000400881e095a09) (unpack 100
    0x000001f4e01aaa0035659001d7010003ff28f92500003ff38040010003ff58b9e0003ff6818090000d603010003ff78b0003ff881509002565900176219892f00003ffb83b09)))) (unpack 100 0x0))) (unpack 100 0x0))) (.cut .s 0 (.cut .t 16367 (.cut .s 0 (.cut .t 16315 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (unpack 100
    0x02419000d659010003fe281500003fe6800001f75a0047659010003fe681900003fe9825090006160059659219010003fe881900003fed8001360001f4e000d75ae9010003fed81f094809) (unpack 100
    0x00000a775a00296590011659010003fd682000003fd9800176008b659010003fd9816094600003fdb80000d6219000d7001175a010003fde81609010003fdb82c00003fe08000bf6001f01e01a31ad9010003fe081e00003fe382a096609)) (.cut .s 0 (unpack 100
    0x003002f751a80003fca8000d659010003fc882300003fcb800356593600003fcd804003d659010003fcd81200003fcf81e0903200c5701a89010003fcf81500003fd18002f6592800003fd28000e97001d75a219010003fd38190a1e095609) (unpack 100
    0x000296001f6593010003fbf8b91900003fc08000ad6001d659c0003fc38160900000d7010003fc38f0003fc48002b65900010003fc58b0003fc68150920071659894300003fc884f09)))) (.cut .t 16316 (.cut .t 16264 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (unpack 100
    0x040002f701a80003fb181209002f659010003faf82800003fb2802001f7010003fb58f9010003fb281c00003fb6828090001162190013659010003fb581900003fb98000c175a3010003fbb8b9010003fb981f094809) (unpack 100
    0x0000c1621900d3659010003fa381900003fa68000d6003b659010003fa6816093f00003fa8800310003fa9800176590097659010003fa882300003fad80004360053659010003fad81600003fb0822095509)) (.cut .s 0 (unpack 100
    0x0020001f4e002975ae9010003f9681b00003f9884192a00003f9980001d6219010003f9a81200003f9c81e0900067700e36009d700ad75ac9010003f9c81d00003f9e800116593400003f9f8040049659010003fa08120a17095b09) (unpack 100
    0x0000b5750003f898419000d6591900003f8d802008b7010003f8f8f91200003f9081e09000e960010003f918b9001365900116019892300003f9582f09)))) (unpack 100 0x0))) (unpack 100 0x0)) (.cut .t 16265 (.cut .s 0 (.cut .t 16214 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (unpack 100
    0x000001f4e7a001f659219010003f7d81e00003f8080004365010003f828b9010003f8081c00003f83828090400477000d7010003f858f0003f8681d0900477010003f868f9010003f8283d00003f878001d6219010003f86812095f09) (unpack 100
    0x002000d659019010003f7081500003f73840001f4e01aa9010003f74817093c00003f7680051a001f01e010003f78811090013659010003f7682a00003f7980000d60011659010003f7a81600003f7d822095c09)) (.cut .s 0 (unpack 100
    0x00501a501a49010003f6481400003f668001d701a010003f66812093600003f688000117010003f688f0003f698190900006b7001775a019010003f6981900003f6b82192800003f6d80006d60089659010003f6e81600003f70822095a09) (unpack 100
    0x04000d6590011659f0003f5b800010003f5b8007f7010003f5d8f91c00003f5e828090205005375a010003f5e81200003f6081e09001d659000d60025659c93800003f6384409)))) (.cut .t 16215 (.cut .s 0 (.cut .t 16190 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x0004373010003f4b8b0003f4c800437010003f4c8f92a00003f4d8001d6590017621989009d60013659000a37010003f548f0003f55819092006b659010003f55812093f09) (unpack 100
    0x000176001f659c0003f41841902001f01e010003f43811091600003f448220903010003f448b0003f4580013659219000010003f488b0003f4980001f4e010003f4a811092a00003f4b836095909))) (.cut .t 16190 (.cut .t 16165 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x0400c5659010003f3181200003f34803010003f358b0003f3681509000897001e4a0059659010003f3681c00003f388280903010003f388b0003f39800001f4e010003f3a81100003f3b81d09006d751a006d751a89010003f3c81c095609) (unpack 100
    0x00061621980003f27800001f4e010003f2881100003f2981d0900476219890004f6000d659c0003f2e800001f4e010003f2e81100003f2f81d090001370001f4e010003f2f81100003f30800137010003f308f9320a37097209))) (unpack 100 0x0))) (unpack 100 0x0))) (unpack 100 0x0)))) (.cut .s 0 (.cut .s 0 (.cut .t 16166 (.cut .s 0 (.cut .s 0 (.cut
    .t 16142 (unpack 100 0x0) (.cut .s 0 (unpack 100 0x0002f7001d7010003f198f0003f1a800356592400003f1b8006565940001f01e31a010003f1e81400003f2082009250900010003f1f8b0003f2080001f01e010003f2181100003f2281d0900c165900001f4e7a000d659010003f2381b095c09) (unpack 100
    0x000956000d701a89f0003f10821900097700bf7010003f108f0003f11800176592400003f128300903010003f138b0003f148002f6594190001f621980003f19812093509))) (.cut .t 16141 (.cut .t 16115 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x0031a219010003f0081100003f038000657010003f048f0003f0581909000117010003f058f0003f0681909040013659010003f0681200003f088005365920011659010003f0b812093b09) (unpack 100 0x00017621980003ef58001165900003565980003ef88000d6591909000136007f659c0003efd8219000e56001f7010003eff8f9160a1b093809))) (unpack 100 0x0)))
    (.cut .s 0 (.cut .t 16115 (.cut .t 16091 (unpack 100 0x0) (.cut .s 0 (unpack 100 0x000025659010003ee881200003ee98009d6590400c17010003eec8f91200003eed81e090001f7010003eee8f0003eef80001f01e010003ef081100003ef181d09400df731a89010003ef1815095309) (unpack 100
    0x001d600001f4e010003edd81100003ede81d090000d7010003ede8f0003edf819090006d60049659c0003ee0816090000d621980003ee38003b65900176219892309))) (unpack 100 0x0)) (.cut .t 16091 (.cut .t 16065 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x0002f7001175a010003ece81600003ed080025659000297010003ed18f0003ed281909000536219010003ed381200003ed681e09040013659010003ed581200003ed7800001f4e010003ed781100003ed881d09000d600ad659c94d09) (unpack 100
    0x000059701a80003ec3800596591900003ec48002b65903010003ec58b0003ec68219000d6591f090001160083659c0003ecb82190004760198ab92609))) (unpack 100 0x0)))) (unpack 100 0x0)) (.cut .t 16065 (.cut .s 0 (.cut .s 0 (unpack 100
    0x0007f641980003eab8000137010003ead8f0003eae8190900010003eae8000d6591200003eb081e090008b7010003eb082191200003eb184190001160198ab92e09000b3601980003eb880017659020001f4e31aa9010003eb981700003ebb823090089600a36592195010003ec08b91c096009010003ea98) (.cut .t 16041 (.cut .t 16016 (unpack 100 0x0) (.cut .s 0
    (unpack 100 0x00071621980003ea0800001f4e010003ea081100003ea181d09002562198900089701a0043659010003ea481900003ea68000d659002b7301a40003ea88002b659010003ea6823095309) (unpack 100
    0x02003565980003e93800116590000497010003e948f0003e9580010003e958b92600003e96800001f4e010003e9781100003e9881d0953090010003e988001365900176590002f641980003e9e812092f09))) (unpack 100 0x0))) (.cut .s 0 (.cut .t 16016 (.cut .t 15992 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x000c17010003e858f0003e86800001f4e010003e8681100003e8781d0941902002565980003e8a81209000596001f659010003e8981600003e8d8000d6590011700137010003e8e8f0003e8f801920094d09) (unpack 100
    0x00025750003e79800436592190000d6001d659c0003e7f81609000177001d7010003e7f8f0003e80800c76592400003e81841900001f4e010003e8281100003e83821920095709))) (unpack 100 0x0)) (.cut .t 15992 (.cut .s 0 (unpack 100
    0x008b621900176590010003e718002b659120900011701a010003e7381200003e758000d659001365920083659893609010003e6d8) (unpack 100 0x02000657000d75a01af0003e63819090010003e638b903010003e648b0003e658000d659001a4922090010003e6880011659006165900e56419892309010003e6088200003e6d8)) (unpack 100 0x0)))) (unpack 100 0x0)))
    (.cut .s 0 (.cut .t 15968 (.cut .s 0 (.cut .s 0 (unpack 100 0x0001164190001f01e51a010003e4b81400003e4d82009000d6003b659c9200a7659001f659001360011659c91d09010003e4886500003e548004960310003e568b941903010003e588b0003e59800656591c0900010003e5a8b0003e5b80025659219400e9701a010003e5e8120917093a09010003e5587d09)
    (.cut .s 0 (unpack 100 0x00010003e3e80301a40003e3f8e90000d7010003e3f8f0003e4081909003d6219894000bf7010003e458f0003e468190900136592001d659892f09010003e3d87f00003e488) (unpack 100
    0x0004f6000d37001d75a01af0003e33819090011659000d62190017659f900c560001f7010003e388f0003e398190921900001f4e010003e3b81100003e3c8001f01e010003e3d8110932095b09010003e308a300003e3e8))) (.cut .s 0 (unpack 100
    0x000017659419203010003e1d8bae9001a4917092419002b65900136009d659c91909010003e1884d00003e2480009760001f01e010003e2681100003e2781d090043659001160000d7002575a010003e2981600003e2b822092b09001f6000d65921900616019891909010003e2488300003e3088f09) (.cut .s 0 (unpack 100
    0x000d362190001f01e000d75a002975a1500003e108210900716006d659c9001d6000d6590010003e158b900256001f659c92709010003e0d87000003e188) (unpack 100
    0x0000136219000257003b75a01af0003e0381909000d6003b659219f9010003dff84000003e068002b600011731a80003e0881209002f65903010003e0a8b0003e0b800136591c09010003e0684c099c00003e0c8)))) (unpack 100 0x0)) (.cut .t 15871 (.cut .s 0 (.cut .s 0 (.cut .s 0 (unpack 100
    0x02003d65900b5659421949010003df481f00003df9800496000d6590010003dfd8b90043600357010003dfe8f91609010003dfa83d09) (unpack 100 0x0001360001f01e31aa0003dea81409001165900001f4e010003deb81100003dec821900356592709010003de885900003dee80001760010003df08b941950010003df28b0003df3800956591c09010003dee83f00003df484b09))
    (.cut .s 0 (unpack 100 0x000136419219001f01e010003de0800176591809010003ddd83100003de18000013751a80003de380010003de38b941900437010003de6800437010003de68f92009010003de185000003de785c09) (unpack 100
    0x0040001175a8900e9659010003dd081c00003dd2800177001f01e01aa0003dd58000d659019010003dd382c095800003dd68000b360000d750003dd88f900000d75a8ab9002b73010003dd98b0003dda82191c09010003dd784d00003ddb85909))) (.cut .s 0 (.cut .s 0 (unpack 100
    0x000177001762190067659010003dc581900003dc880017731a0017731a89010003dc781c094900003dc98000510003dcb800116590035659010003dca82300003dce82001f01e31aa9010003dce817094a00003dd085609) (unpack 100
    0x005010003db88b0003db980010003dbb8b94000d659007f659010003dbb819093f00003dbe80000c56006b659010003dbe81600003dc08219008b600137010003dc48f9010003dc1820094900003dc585509)) (.cut .s 0 (unpack 100
    0x020010003dae8b900296590010003db08003d7010003db18f91c093500003db2800002f6001f01e002575ae9010003db381f00003db5821940011659010003db5812094400003db785009) (unpack 100
    0x00010003da18419001a4900136000d7001f01e010003da581100003da682109001f65931094900003da78005010003da78b0003da8800001f4e010003da881100003da981d09000497003575a010003da981600003dab82209000497010003daa8f0003dab80001f4e010003dac811092e098e00003dad89a09)))) (unpack 100 0x0))))), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_50 : Covered 5 13 ⟨⟨5,5⟩,⟨3,3⟩,⟨3,3⟩,⟨2,0⟩,⟨2,0⟩,⟨13653,14893⟩,⟨15777,17457⟩⟩ :=
  bisect .s 14246 node_13_48 node_13_49

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_51 : Covered 5 13 ⟨⟨5,5⟩,⟨3,3⟩,⟨3,3⟩,⟨2,0⟩,⟨2,0⟩,⟨13653,14893⟩,⟨7661,15776⟩⟩ := by
  refine ⟨(unpack 100 0x0), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_52 : Covered 5 13 ⟨⟨5,5⟩,⟨3,3⟩,⟨3,3⟩,⟨2,0⟩,⟨2,0⟩,⟨13653,14893⟩,⟨7661,17457⟩⟩ :=
  bisect .t 15776 node_13_51 branch_13_50

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_53 : Covered 5 13 ⟨⟨5,5⟩,⟨3,3⟩,⟨3,3⟩,⟨2,0⟩,⟨2,0⟩,⟨13653,14893⟩,⟨17458,30429⟩⟩ := by
  refine ⟨(unpack 100 0x0), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_54 : Covered 5 13 ⟨⟨5,5⟩,⟨3,3⟩,⟨3,3⟩,⟨2,0⟩,⟨2,0⟩,⟨13653,14893⟩,⟨7661,30429⟩⟩ :=
  bisect .t 17457 branch_13_52 node_13_53

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_55 : Covered 5 13 ⟨⟨5,5⟩,⟨3,3⟩,⟨3,3⟩,⟨2,0⟩,⟨2,0⟩,⟨14894,16383⟩,⟨7661,30429⟩⟩ := by
  refine ⟨(.cut .t 15776 (.cut .t 14390 (unpack 100 0x1) (.cut .s 0 (.cut .s 0 (.cut .s 0 (.cut .s 0 (.cut .t 15680 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (.cut .s 0 (unpack 100 0x000001f4e70003d968001d659001165900476003b659c9010003d9583700003d9a80301a40003d9b8219000d6590053621989010003d9982c09) (unpack 100
    0x000001f4e70003d8980501a40003d8a8e900025731a010003d8b81200003d8d81e0900c76419219b9010003d8885a00003d9080002560031a40003d918e90000d7010003d918fa120900010003d928b0003d9384191809010003d8f85100003d9585d09)) (.cut .s 0 (unpack 100
    0x0006160000d750003d7e8f900bf659006b6419219b9010003d7d83400003d838000049750003d848002b659000d659201949010003d8382d00003d8883909) (unpack 100
    0x00004f60001f01e003d75aea1109001e010003d738e9010003d7083400003d748001d603002975a80003d7681209219010003d74828096c00003d7780000d60010003d788b90011659200df65989010003d7682d00003d7d83909))) (.cut .s 0 (.cut .s 0 (unpack 100
    0x00001760029659019010003d6581900003d6880001375a0089659010003d68819094200003d6b80002b600b36594192000d65989010003d6b8230a2809) (unpack 100
    0x0040000d701a8ab90011659010003d5981f00003d5d80001a219010003d5c81100003d5e8002f65924095300003d608003000d6219010003d5f81200003d628003d6592500003d638001d6019010003d63812094700003d6585309)) (.cut .s 0 (unpack 100
    0x0000e57010003d4d8f0003d4e80010003d508b90071720011659010003d5081200003d52801925094f00003d5380040013659010003d5381200003d5680001f01e010003d5681100003d5781d090301a40003d5880001f4e010003d5881109010003d5682d097000003d5987c09) (unpack 100
    0x0000d600017731a80003d428120905010003d438bae92005965900e9659f93c00003d4880000117010003d4882191200003d4980017659001f60049659c93300003d4d83f09))))) (.cut .t 15680 (.cut .t 15587 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (.cut .s 0 (unpack 100
    0x00001f01e001175aea00001175a8ab9219002b6001d7010003d3a8f91609010003d3684500003d3b8005362190013659007f7010003d3f84191209010003d3b82f09) (unpack 100 0x0000d60001f01e31aa0003d2c814094190010003d2e8000977010003d2e8f0003d2f8190900356592f09010003d2a85d00003d30802003b659419001160043659c9010003d3082300003d3682f09))
    (.cut .s 0 (unpack 100 0x00029600b56592190017600a7659219f9010003d1e82a00003d25800002f750003d2680002f750003d268f9004770001f4e010003d2781100003d2882109007f60065659c9010003d2585d00003d2986909) (unpack 100
    0x000011750003d138219001765900976001165900c76591309010003d1283a00003d18800010003d198419000d65900177010003d1d800136591609010003d1883900003d1e84509))) (.cut .s 0 (.cut .s 0 (unpack 100
    0x00203000d75a8ab9009d659010003d0781f00003d0b8001d7006775a219010003d0b819094800003d0d80040025659001d659010003d0d81900003d0f800177010003d108f9360a3b09) (unpack 100
    0x0020013659000d659010003cfb81900003cfe80009d7001f75aca21900257010003d018f9010003cfe82d095600003d028030011600716590010003d048b9010003d0282300003d0583010003d058b93c00003d0684809)) (.cut .s 0 (unpack 100
    0x0000297010003cf0800136591600003cf18002f659002b7008b700a375a219010003cf381900003cf58002b7010003cf58f93a096700003cf68005006b75a0049659010003cf681900003cf8800116594031a49010003cf9811094100003cfb84d09) (unpack 100
    0x020011659001a4920001f4e010003ce88110901919092b00003ce9800500e97010003cea8f0003ceb800956592000003cec8000177010003cec8f0003ced819093010003cee8b95600003cef86209))))) (unpack 100 0x0))) (.cut .s 0 (.cut .t 15587 (.cut .t 15496 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (.cut .s 0 (unpack 100
    0x00501a40003cda800025751a01abae90001f01e010003cdb81100003cdc81d09001d600477010003cdd8f91609010003cd886300003cde8001f6001a49419001f01e01a010003ce180010003ce28b92109010003cde83d09) (unpack 100
    0x040004f701a8ab9219000d600a365900176591309010003cce83200003cd380400c16590000d7010003cd68f0003cd7819092000d65989010003cd483900003cd884509)) (.cut .s 0 (unpack 100
    0x040001f01e010003cc38110a1609219001760017700137010003cc68f0003cc781d0900177010003cc78f93709010003cc186300003cc880001160000d750003cc98f900476592001d65989010003cc883100003ccd83d09) (unpack 100
    0x000035600b5659219010003cb681900003cb8800256000d659419010003cb8819094200003cbc8000001f4e70003cbe80010003cbe8b900116592002965989010003cbd83900003cc184509))) (.cut .s 0 (.cut .s 0 (unpack 100
    0x00001f62190053659010003ca981900003cae804193001175a89010003cae818094100003cb08000013600137010003cb28f9003d659010003cb082700003cb3800a77000d75a019010003cb4819095000003cb685c09) (unpack 100
    0x0000176019010003c9e81200003ca080001f01e010003ca181100003ca281d095001160083659010003ca181600003ca58000d65929096c00003ca6800002b60001e51a70003ca7811090001f4e010003ca781109010003ca583900003ca882008b701a89010003ca8815095e00003caa86a09)) (.cut .s 0 (unpack 100
    0x000013751a219010003c9381500003c9580010003c968b9430010003c978b0003c9881509001f65921095300003c998000d3600136592190001f4e00b3659010003c9d818092b00003c9e83709) (unpack 100
    0x002190000d7010003c8a8fa1209003d7001f01e002575a010003c8b81800003c8d8003d70010003c8c8b0003c8d81909002b6594c096a00003c8e80004f6000d659219006d6019891900003c9382509))))) (unpack 100 0x0)) (.cut .t 15495 (.cut .t 15405 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (.cut .s 0 (unpack 100
    0x0006562190010003c7e8b9008b6000d659351a010003c818e91c09010003c7c83f00003c83800716419219001160001f4e010003c86811091a09010003c8383309) (unpack 100
    0x02001165903010003c738b0003c74815090007f7010003c748f0003c758001f01e010003c758110900a36593509010003c7086400003c76804001765900001f4e010003c7981100003c7a81d09001d60013659c9010003c7784100003c7c84d09)) (.cut .s 0 (unpack 100
    0x040001f01e006775a001775a150a1a090061659001165010003c6a8b9000d6591909010003c6584d00003c6b8003001375a8a001a4921900117010003c6f80191209010003c6b83400003c7084009) (unpack 100
    0x00200a770001f4e010003c5b81100003c5c821090013659010003c5983700003c5d800e360017659419010003c5d819096000003c60800310003c61821900001f4e010003c6281100003c6381d09000d600257010003c648f91609010003c6085300003c6585f09))) (.cut .s 0 (.cut .s 0 (unpack 100
    0x002007f6590013659010003c4e81900003c51800176419002f659010003c51819094200003c55800006d621900137003575a01af9010003c5582300003c588000d751a000d751a89010003c5881c094f0a5409) (unpack 100
    0x0020095659010003c4381200003c458002b659001f7531a003b659010003c4681500003c48800596592c095500003c4980000001f4e7a219006b7010003c4b8f9010003c4982800003c4c85000d75a000d659010003c4c819095100003c4e85d09)) (.cut .s 0 (unpack 100
    0x0000117010003c388f0003c39800116590097740001f4e010003c3c811091600003c3d800256592d095100003c3e800010003c3e8000d6594190001175a0001175a89010003c4181c093500003c4384109) (unpack 100
    0x0004360010003c2e8b900010003c2f8bae90001f01e010003c3081100003c318001165900136592b095100003c338000010003c328b0003c33821900ef6590010003c368219e92f00003c3883b09))))) (unpack 100 0x0)))) (.cut .s 0 (.cut .s 0 (.cut .t 15405 (.cut .t 15314 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (.cut .s 0 (unpack 100
    0x000001f4e70003c2280000d701a80003c2381209000d65900d360010003c268b90001f4e010003c27811092709010003c2186300003c28824190002f751a31ab0003c2b81509000d6003d659c9010003c2883509) (unpack 100
    0x040097659005965903010003c198b0003c1a8000d700137010003c1a8f0003c1b81d09001d6593d09010003c1685a00003c1c8020013659000c57010003c1f8f0003c2081909002f621989010003c1d83900003c2184509)) (.cut .s 0 (unpack 100
    0x040001f01e010003c0d8110a160900010003c0d8bae900ad60010003c108b9001f6591909010003c0b85200003c1180203006575a8ab9001365900257010003c1582191209010003c1183500003c1684109) (unpack 100
    0x00000d6002565900df659010003c0081d00003c02800116001d7010003c058f9419010003c02823095000003c068000176003b6590001f01e010003c0881100003c0981d09003b7001f01e010003c0981100003c0a82192409010003c0685f00003c0b86b09))) (.cut .s 0 (.cut .s 0 (unpack 100
    0x00002960053659019010003bf581900003bf8804190011659010003bf8815093e00003bfa80020010003bfd8b90001f4e010003bfd81109010003bfa82d00003bfe82001f659010003bfe812094f00003c0085b09) (unpack 100
    0x00003d6019010003be981200003beb8001d659500a3731a00a3731a89010003bed81c00003bef82192b095400003bf080000b56000d731a890067659010003bf082000003bf280004375a0013659010003bf2819094900003bf585509)) (.cut .s 0 (unpack 100
    0x00002f7010003bdf8f0003be08004f65904019010003be18e0003be382191b093f00003be58000043600837010003be68f91600003be7841900717010003be88f93600003be984209) (unpack 100 0x0110003bd8800110003bda80010003bdb8b900e5700496219010003bdc81200003bde8001165929094500003bdf85109))))) (unpack 100 0x0)) (unpack 100
    0x0110003bd28)) (unpack 100 0x0110003b2280110003b798b9))) (unpack 100 0x110110003a758011a4911091609))) (unpack 100 0x0)), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_56 : Covered 5 13 ⟨⟨5,5⟩,⟨3,3⟩,⟨3,3⟩,⟨2,0⟩,⟨2,0⟩,⟨13653,16383⟩,⟨7661,30429⟩⟩ :=
  bisect .s 14893 branch_13_54 node_13_55

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_57 : Covered 5 13 ⟨⟨5,5⟩,⟨3,3⟩,⟨3,3⟩,⟨2,0⟩,⟨2,0⟩,⟨16384,20478⟩,⟨7661,30429⟩⟩ := by
  refine ⟨(unpack 100 0x01100033ad801100038368b9), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_58 : Covered 5 13 ⟨⟨5,5⟩,⟨3,3⟩,⟨3,3⟩,⟨2,0⟩,⟨2,0⟩,⟨13653,20478⟩,⟨7661,30429⟩⟩ :=
  bisect .s 16383 branch_13_56 node_13_57

set_option maxHeartbeats 600000 in
private theorem branch_13_59 : Covered 5 13 ⟨⟨5,5⟩,⟨3,3⟩,⟨3,3⟩,⟨2,0⟩,⟨2,0⟩,⟨10239,20478⟩,⟨7661,30429⟩⟩ :=
  bisect .s 13652 branch_13_47 branch_13_58

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_60 : Covered 5 13 ⟨⟨5,5⟩,⟨3,3⟩,⟨3,3⟩,⟨2,0⟩,⟨2,0⟩,⟨20479,0⟩,⟨7661,30429⟩⟩ := by
  refine ⟨(unpack 100 0x1101100029988b90110002c7d8011a4911092309), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_61 : Covered 5 13 ⟨⟨5,5⟩,⟨3,3⟩,⟨3,3⟩,⟨2,0⟩,⟨2,0⟩,⟨10239,0⟩,⟨7661,30429⟩⟩ :=
  bisect .s 20478 branch_13_59 node_13_60

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_62 : Covered 5 13 ⟨⟨5,5⟩,⟨3,3⟩,⟨3,3⟩,⟨2,0⟩,⟨2,0⟩,⟨10239,0⟩,⟨767,7660⟩⟩ := by
  refine ⟨(unpack 100 0x1), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_63 : Covered 5 13 ⟨⟨5,5⟩,⟨3,3⟩,⟨3,3⟩,⟨2,0⟩,⟨2,0⟩,⟨10239,0⟩,⟨767,30429⟩⟩ :=
  bisect .t 7660 node_13_62 branch_13_61

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_64 : Covered 5 13 ⟨⟨5,5⟩,⟨3,3⟩,⟨3,3⟩,⟨2,0⟩,⟨2,0⟩,⟨10239,0⟩,⟨30430,0⟩⟩ := by
  refine ⟨(unpack 100 0x0), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_65 : Covered 5 13 ⟨⟨5,5⟩,⟨3,3⟩,⟨3,3⟩,⟨2,0⟩,⟨2,0⟩,⟨10239,0⟩,⟨767,0⟩⟩ :=
  bisect .t 30429 branch_13_63 node_13_64

set_option maxHeartbeats 600000 in
private theorem branch_13_66 : Covered 5 13 ⟨⟨5,5⟩,⟨3,3⟩,⟨3,3⟩,⟨2,0⟩,⟨2,0⟩,⟨5119,0⟩,⟨767,0⟩⟩ :=
  bisect .s 10238 branch_13_18 branch_13_65

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_67 : Covered 5 13 ⟨⟨5,5⟩,⟨3,3⟩,⟨3,3⟩,⟨2,0⟩,⟨2,0⟩,⟨5119,0⟩,⟨383,766⟩⟩ := by
  refine ⟨(unpack 100 0x1), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_68 : Covered 5 13 ⟨⟨5,5⟩,⟨3,3⟩,⟨3,3⟩,⟨2,0⟩,⟨2,0⟩,⟨5119,0⟩,⟨383,0⟩⟩ :=
  bisect .t 766 node_13_67 branch_13_66

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_69 : Covered 5 13 ⟨⟨5,5⟩,⟨3,3⟩,⟨3,3⟩,⟨2,0⟩,⟨2,0⟩,⟨2559,5118⟩,⟨383,0⟩⟩ := by
  refine ⟨(unpack 100 0x0), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_70 : Covered 5 13 ⟨⟨5,5⟩,⟨3,3⟩,⟨3,3⟩,⟨2,0⟩,⟨2,0⟩,⟨2559,0⟩,⟨383,0⟩⟩ :=
  bisect .s 5118 node_13_69 branch_13_68

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_71 : Covered 5 13 ⟨⟨5,5⟩,⟨3,3⟩,⟨4,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2559,0⟩,⟨383,0⟩⟩ := by
  refine ⟨(unpack 100 0x0), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_72 : Covered 5 13 ⟨⟨5,5⟩,⟨3,3⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2559,0⟩,⟨383,0⟩⟩ :=
  bisect .c 3 branch_13_70 node_13_71

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_73 : Covered 5 13 ⟨⟨5,5⟩,⟨3,3⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2559,0⟩,⟨191,382⟩⟩ := by
  refine ⟨(unpack 100 0x1), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_74 : Covered 5 13 ⟨⟨5,5⟩,⟨3,3⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2559,0⟩,⟨191,0⟩⟩ :=
  bisect .t 382 node_13_73 branch_13_72

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_75 : Covered 5 13 ⟨⟨5,5⟩,⟨3,3⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨1279,2558⟩,⟨191,0⟩⟩ := by
  refine ⟨(unpack 100 0x0), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_76 : Covered 5 13 ⟨⟨5,5⟩,⟨3,3⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨1279,0⟩,⟨191,0⟩⟩ :=
  bisect .s 2558 node_13_75 branch_13_74

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_77 : Covered 5 13 ⟨⟨5,5⟩,⟨3,3⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨1279,0⟩,⟨95,190⟩⟩ := by
  refine ⟨(unpack 100 0x1), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_78 : Covered 5 13 ⟨⟨5,5⟩,⟨3,3⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨1279,0⟩,⟨95,0⟩⟩ :=
  bisect .t 190 node_13_77 branch_13_76

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_79 : Covered 5 13 ⟨⟨5,5⟩,⟨3,3⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨639,1278⟩,⟨95,0⟩⟩ := by
  refine ⟨(unpack 100 0x0), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_80 : Covered 5 13 ⟨⟨5,5⟩,⟨3,3⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨639,0⟩,⟨95,0⟩⟩ :=
  bisect .s 1278 node_13_79 branch_13_78

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_81 : Covered 5 13 ⟨⟨5,5⟩,⟨3,3⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨639,0⟩,⟨47,94⟩⟩ := by
  refine ⟨(unpack 100 0x1), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_82 : Covered 5 13 ⟨⟨5,5⟩,⟨3,3⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨639,0⟩,⟨47,0⟩⟩ :=
  bisect .t 94 node_13_81 branch_13_80

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_83 : Covered 5 13 ⟨⟨5,5⟩,⟨3,3⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨319,638⟩,⟨47,0⟩⟩ := by
  refine ⟨(unpack 100 0x0), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_84 : Covered 5 13 ⟨⟨5,5⟩,⟨3,3⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨319,0⟩,⟨47,0⟩⟩ :=
  bisect .s 638 node_13_83 branch_13_82

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_85 : Covered 5 13 ⟨⟨5,5⟩,⟨3,3⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨319,0⟩,⟨23,46⟩⟩ := by
  refine ⟨(unpack 100 0x1), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_86 : Covered 5 13 ⟨⟨5,5⟩,⟨3,3⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨319,0⟩,⟨23,0⟩⟩ :=
  bisect .t 46 node_13_85 branch_13_84

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_87 : Covered 5 13 ⟨⟨5,5⟩,⟨3,3⟩,⟨2,2⟩,⟨2,0⟩,⟨2,0⟩,⟨319,0⟩,⟨23,0⟩⟩ := by
  refine ⟨(unpack 100 0x01100000348), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_88 : Covered 5 13 ⟨⟨5,5⟩,⟨3,3⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨319,0⟩,⟨23,0⟩⟩ :=
  bisect .c 2 node_13_87 branch_13_86

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_89 : Covered 5 13 ⟨⟨5,5⟩,⟨3,3⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨159,318⟩,⟨23,0⟩⟩ := by
  refine ⟨(unpack 100 0x0011000003e8bd), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_90 : Covered 5 13 ⟨⟨5,5⟩,⟨3,3⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨159,0⟩,⟨23,0⟩⟩ :=
  bisect .s 318 node_13_89 branch_13_88

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_91 : Covered 5 13 ⟨⟨5,5⟩,⟨3,3⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨159,0⟩,⟨11,22⟩⟩ := by
  refine ⟨(unpack 100 0x1), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_92 : Covered 5 13 ⟨⟨5,5⟩,⟨3,3⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨159,0⟩,⟨11,0⟩⟩ :=
  bisect .t 22 node_13_91 branch_13_90

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_93 : Covered 5 13 ⟨⟨4,4⟩,⟨3,3⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨159,0⟩,⟨11,0⟩⟩ := by
  refine ⟨(unpack 100 0x011000001e8), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_94 : Covered 5 13 ⟨⟨4,5⟩,⟨3,3⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨159,0⟩,⟨11,0⟩⟩ :=
  bisect .a 4 node_13_93 branch_13_92

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_95 : Covered 5 13 ⟨⟨4,5⟩,⟨3,3⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨79,158⟩,⟨11,0⟩⟩ := by
  refine ⟨(.cut .a 0 (unpack 100 0x01100000258) (.cut .t 0 (unpack 100 0x1) (.cut .s 0 (.cut .c 0 (.cut .t 104 (.cut .t 78 (unpack 100 0x1) (.cut .s 0 (unpack 100
    0x0151100000598b9e000005a800001f4e01000005b8110000005c81d090200116598000005e8419150900001375a01901000005f8150000006180001f01e31a01000006181400000063820090001f01e000d75a010000063818000000658219000d6592e097709) (unpack 100 0x101100000508b901100000528b90110000055801100000568b901100000588b92509))) (unpack 100
    0x0)) (unpack 100 0x0)) (unpack 100 0x0011000004e8bd)))), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_96 : Covered 5 13 ⟨⟨4,5⟩,⟨3,3⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨79,0⟩,⟨11,0⟩⟩ :=
  bisect .s 158 node_13_95 branch_13_94

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_97 : Covered 5 13 ⟨⟨4,5⟩,⟨3,3⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨79,0⟩,⟨5,10⟩⟩ := by
  refine ⟨(unpack 100 0x1), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_98 : Covered 5 13 ⟨⟨4,5⟩,⟨3,3⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨79,0⟩,⟨5,0⟩⟩ :=
  bisect .t 10 node_13_97 branch_13_96

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_99 : Covered 5 13 ⟨⟨4,5⟩,⟨3,3⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨39,78⟩,⟨5,0⟩⟩ := by
  refine ⟨(.cut .t 0 (unpack 100 0x1) (.cut .s 0 (.cut .a 0 (.cut .t 70 (.cut .t 22 (unpack 100 0x1) (.cut .s 0 (.cut .c 0 (unpack 100 0x0110000018801100000198b9) (.cut .s 0 (unpack 100
    0x000001f4d7e01000003f81400000040803100000398bd00301a4d301a3001f4a7dde0100000438200000004580001000003c8b000003d8150d450900001f4d7e0100000458001a4d1a090100000388) (unpack 100
    0x000000d75a001f000d75abe001f000d75a0000d75a8e150d0100000398380000003b800100000358bd00001a4d001a001a4dae01000003b81d0000003d8050100000368b00000378150d42092190100000348a40000003e8))) (unpack 100
    0x0101100000328011000002e8bd4191b0911000002c82a0000003380030100000358b0000036801d030100000358b0000036805100000318bd2209000001f4e7d01000003781400000038800001f4e0100000328110000003381d0d000d65948090100000308940000003a8a009001100000188b9ed))) (unpack 100 0x0)) (.cut .t 0 (unpack 100 0x1) (.cut .s 0 (unpack 100
    0x0) (.cut .c 0 (.cut .t 0 (unpack 100 0x0) (.cut .s 0 (unpack 100 0x0030100002e48050100002aa8baee1b000002e58001a001a4e01000037e80001f4000032a8ee01000032982e090100002798630000038080000047750000a218fe010000a20801e0100007a582900000a268000d65901a3f0901a) (unpack 100
    0x000001a4e7000014880000d7010000178801e01000016b81c00000179828090001d7010000198801e01000018881c0000019984192b09010000134876000001ef8))) (unpack 100 0x0))))) (.cut .a 0 (unpack 100 0x01100000308) (.cut .t 0 (unpack 100 0x1) (.cut .s 0 (.cut .c 0 (.cut .t 309 (.cut .t 152 (unpack 100 0x0) (.cut .s 0 (unpack
    100 0x2050100000e680001f400000e38ee0100000e2825000000e7831094192001370100001348031000012c8be01000012b826092b09) (unpack 100 0x00001a4e7000009b800001a4e0100000a3811000000a681d0900001a4e0100000ab811000000ae81d0900001e4f0100000b2801e0100000b081e000000b38000001f400000ba8ee0100000b981b000000bd82709000d6595c09)))
    (unpack 100 0x0)) (unpack 100 0x0)) (.cut .c 0 (.cut .t 152 (.cut .t 105 (unpack 100 0x0) (.cut .s 0 (unpack 100 0x001000007e82190031a01e01000008381100000085841920090001a01e0100000898110000008b8000d65900001f4a7e010000096814093c09) (unpack 100
    0x00000d701a000d7001f4abe150a0011659210000006d802001000006f8b9e000007081809030100000708b000007180001370100000738f0000074819090050100000778b000007880001f4e010000078811092a00000079836096c09))) (unpack 100 0x0)) (unpack 100 0x0))))))), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_100 : Covered 5 13 ⟨⟨4,5⟩,⟨3,3⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨39,0⟩,⟨5,0⟩⟩ :=
  bisect .s 78 node_13_99 branch_13_98

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_101 : Covered 5 13 ⟨⟨4,5⟩,⟨2,2⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨39,0⟩,⟨5,0⟩⟩ := by
  refine ⟨(unpack 100 0x0110000007801100000088b9), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_102 : Covered 5 13 ⟨⟨4,5⟩,⟨2,3⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨39,0⟩,⟨5,0⟩⟩ :=
  bisect .b 2 node_13_101 branch_13_100

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_103 : Covered 5 13 ⟨⟨3,3⟩,⟨2,3⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨39,0⟩,⟨5,0⟩⟩ := by
  refine ⟨(unpack 100 0x0110000006801100000068b901c), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_104 : Covered 5 13 ⟨⟨3,5⟩,⟨2,3⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨39,0⟩,⟨5,0⟩⟩ :=
  bisect .a 3 node_13_103 branch_13_102

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_105 : Covered 5 13 ⟨⟨3,5⟩,⟨2,3⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨19,38⟩,⟨5,0⟩⟩ := by
  refine ⟨(.cut .a 0 (unpack 100 0x0110000007801100000088b901c) (.cut .b 0 (unpack 100 0x01100000098011000000b8b9) (.cut .s 0 (.cut .t 0 (unpack 100 0x1) (.cut .s 0 (unpack 100 0x00000001000003e8beea21901000003b81e0000004680001f01000005780001f400000528ee0100000518280000005883409620d01a6a0b) (.cut .a 0 (.cut .t 0 (unpack
    100 0x1) (.cut .s 0 (unpack 100 0x000001f01a01e01000002e814000000308001e0100000368e9300000003883c0d) (.cut .c 0 (unpack 100 0x0000100000278b00000288219180a) (.cut .t 0 (unpack 100 0x0) (.cut .s 0 (unpack 100 0x2) (.cut .t 2768 (.cut .t 383 (unpack 100 0x0) (.cut .c 0 (unpack 100
    0x0000d70100001c5805100001808be1c000001c68) (.cut .t 1104 (unpack 100 0x0) (.cut .d 0 (unpack 100 0x0031a01d01000051b80002f75000050a8fd010000509801d2f0000051d8) (unpack 100
    0x00000d750000aca8fd010000ac9800001d4f01d010000ab080010000aab8bd2100000ab182d0e010000aaa8000117010000a7f80000d750000a628fe2000000a8082c0d010000a6180001170100007c5801e12000007c681e0d0100007b58))))) (unpack 100 0x0))))))) (unpack 100 0x0)))) (.cut .t 0 (unpack 100 0x1) (.cut .s 0 (.cut .a 0 (.cut .t 523 (.cut
    .t 32 (unpack 100 0x0) (.cut .c 0 (unpack 100 0x003001e01a700000228110930100000228b9230000002380500100000248b0000025850100000258b9220000002682e09) (.cut .s 0 (.cut .t 192 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x0000d7002575ace01a00001f4e700002088110d01000020780001f7500001e78fd0100001e6800001a4d0100001b380001f4000019d8ed21000001b682d0e01000019c80301000010980001f400000f28ee0100000f18250000010a8310d) (unpack 100
    0x0001d01f31a031a4e000d75a0000d75a8d0100001788000137500001678fd01000016680301000014d80001d75a8d01000014b801d220000014e82e0e01000013e8820000017b800001a4e700000de8110d))) (.cut .t 248 (.cut .t 119 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x30100000f7801d0100000f080001d0100000e5801d11000000e681d0e0100000de80001f0100000a980001f400000a18ee0100000a0828000000aa8340d) (.cut .s 0 (unpack 100 0x050100000d5805100000d08bd0100000cf8000100000c780001f400000c38ed1b000000c88270e0100000c2857000000d680001f010000098801e01000009181b000000998270d) (unpack 100
    0x030100000a8801d0100000a58000001f4a7da00000a08140e01000009d83a000000a98000001f01000007b8e000007c8180e1d000000808290d)))) (unpack 100 0x0))))) (unpack 100 0x0)) (unpack 100 0x0)) (.cut .a 0 (.cut .t 131 (.cut .t 25 (unpack 100 0x1) (.cut .c 0 (unpack 100 0x011000001c8011000001d8011000001f8b91809) (.cut .s 0
    (unpack 100 0x000001f01000005d8ed0001a4000005d801d110e01000005b8300000005e8003000d701a8000004f8120e17000000508230d0011701a01d0100000668000000d75a8dbaee010000063803001175a01e010000055815000000578210d540901000004d8c5000000688421901000005e8e9) (unpack 100
    0x040001d0100000508003000d75a8db00000508150e01000004e831000000518000100000458b00000468150d56090501a01d01a0001a01d7aae010000051820000000558000100000478b00000488150d21948090100000408b10000005b8)))) (unpack 100 0x0)) (unpack 100 0x0))))))), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_106 : Covered 5 13 ⟨⟨3,5⟩,⟨2,3⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨19,0⟩,⟨5,0⟩⟩ :=
  bisect .s 38 node_13_105 branch_13_104

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_107 : Covered 5 13 ⟨⟨3,5⟩,⟨2,3⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨9,18⟩,⟨5,0⟩⟩ := by
  refine ⟨(.cut .s 0 (.cut .a 0 (unpack 100 0x0311000000c801d301000000c801100000098bd18091100000088340000000d8000001f01d7e01000000d8140000000e8011000000a8bd0001a001a4dae01000000e80001a4000000b8ed27091100000098620000001086e09001100000058b9ec) (.cut .b 0 (.cut .s 0 (.cut .t 26 (.cut .t 7 (unpack 100 0x1) (.cut .s 0 (unpack
    100 0x00001d4e01daf01a0001f4a7d01a00301a4d7aae01000001680001a0001f4a7ed00000108170d01000000e800001f4d0001d4f01d01f01d100e01000000b8011a4d2b0a300b) (unpack 100 0x000001e4d7f31a031a4d01a00001f4d7aae01000001280001f01e7000000e8110d01000000d84b0000001580001d01f01e11a11a01100000088bd1d0000000b8290b))) (unpack 100
    0x0)) (unpack 100 0x000001a4e001a001a4ead01000000e8011000000b8bd11000000a83400000010801100000098bb001f01a01d01e01a0100000108031000000d8bd01000000c8011a4b3709110000006892000000138)) (unpack 100 0x0))) (.cut .a 0 (unpack 100 0x01100000098011000000b8b901c) (.cut .b 0 (unpack 100
    0x011000000c80011000000e8219e000000f81809) (.cut .s 0 (unpack 100 0x0000001f70100058c48f00058c58190e01a01a01a01a2a0d01a019350b21911a) (unpack 100
    0x000001000006480001f4000005e8ee01000005d8250000006580001f01e01000009580001f400000858ee01000008482b00000096837096c0d01a000001e4f0100003a780001f400003998ee010000398805100001de8be0100001dd842000003a884e0d01a5609ce0b11a))))), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_108 : Covered 5 13 ⟨⟨3,5⟩,⟨2,3⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨9,0⟩,⟨5,0⟩⟩ :=
  bisect .s 18 node_13_107 branch_13_106

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_109 : Covered 5 13 ⟨⟨2,2⟩,⟨2,3⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨9,0⟩,⟨5,0⟩⟩ := by
  refine ⟨(unpack 100 0x0), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_110 : Covered 5 13 ⟨⟨2,5⟩,⟨2,3⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨9,0⟩,⟨5,0⟩⟩ :=
  bisect .a 2 node_13_109 branch_13_108

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_111 : Covered 5 13 ⟨⟨2,5⟩,⟨2,3⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨4,8⟩,⟨5,0⟩⟩ := by
  refine ⟨(.cut .a 0 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (unpack 100 0x000301a01000000b80001a4a7e0010000009801eed0100000088310000000d83d0c420b) (unpack 100
    0x00000017751a0017751a8e01000026980001f400002608ee01000025f801e0100001c880000d75000004f8fe01000004e85e0000026b86a0d01a720b01a7a0c0000001d4e01daf01e01000000880001e4a7d01a26000000098320c370b)) (.cut .s 0 (.cut .a 0 (unpack 100
    0x00001f01d001175a0100002c6801d0100002c1801d01000028680000d7500001348fd01000013384d000002c88590e01a01a0501000003680001f400000278ee010000026825000000378310d01a01a01100000068bc) (unpack 100
    0x0000001f0100000f08e00000f18180e01a01a230d01a00001d4e01f01a01d01a0001d4a7e01000004580001f01a001a4ed000003f8170d01000003d8000001f4000002b8ed110000002e81d0e01000002a8000001f400000168ee110000001981d0d0100000158a1000000488ad0b01adf0c)) (.cut .a 0 (unpack 100
    0x00000100000188bd00001d4f7a01dde0100000168270000001980001f01a01e01ad00000108170d00001d4e7f51a051a4d01000001f80001d4000001d8ee01000001b80001f01a01e010000010814000000128200d5b0901000000d8b700000021801100000058bc) (.cut .b 0 (.cut .t 124 (.cut .t 0 (unpack 100 0x0) (.cut .s 0 (.cut .a 0 (unpack 100
    0x0301a301a4d01a00100000118be010000010800301a4e01aaadd33000000148) (unpack 100 0x0001d4f01000007b8001a4d0051a4a05100000788bd140e010000077800000d75a01eb00000658150d01000006380001000004d803100000458bd180000004e8240e0100000448000001f4000001b8ee110000001e81d0d01000001a8)) (.cut .a 0 (unpack 100
    0x00001f01a0001f4a7d100e01000000e800001a4e7000000b8110d34000000108) (unpack 100 0x000001d4f000d75aee001f000d75a0000d75a8e150d010000039803100000368bd01000003580001f01d01a01000002e80001f4000002c8ed24000000308300e01000002b8030100000178001a4e110000001881d0d0100000158b40000003b8)))) (unpack 100 0x0)) (unpack 100
    0x0)))))), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_112 : Covered 5 13 ⟨⟨2,5⟩,⟨2,3⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨4,0⟩,⟨5,0⟩⟩ :=
  bisect .s 8 node_13_111 branch_13_110

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem accepted_5_13 : Covered 5 13 (initial 3 ⟨2,3⟩) :=
  branch_13_112

end FivePrimeRatios

open FivePrimeRatios

theorem OMA.solution : OMA.R_OeisA63880_unique_primitive_108_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
  intro s t a b c d f hs ht hrs hst ha he haB hu hc hd hf
  change value 3 a * value 5 b * value 13 c * value s d * value t f ≠ 2
  exact apply_tree (q := 5) (r := 13) (u := 3) (X := ⟨2,3⟩)
    (by decide) (by decide) hs ht hrs hst ha he ⟨haB, Or.inr hu⟩ hc hd hf (by decide)
    (by decide) accepted_5_13

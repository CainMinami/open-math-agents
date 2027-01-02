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
private theorem node_13_0 : Covered 5 13 ⟨⟨4,4⟩,⟨5,7⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨256,283⟩,⟨191,0⟩⟩ := by
  refine ⟨(.cut .t 0 (.cut .c 0 (.cut .s 0 (.cut .b 0 (.cut .t 368 (.cut .t 344 (unpack 100 0x0) (unpack 100
    0x00136001165920000d701000015d8f000015e819091e090001000016080017659120000016180000d70100001648f0000165819093b09043001375a3001375a8e01000016681c09210000016882190001d701a001d701a8e01000016981c0000016b800025701000016c8f000016d81909001f6594c098009)) (unpack 100 0x0)) (unpack 100 0x0)) (.cut .b 0 (.cut .t 344
    (.cut .t 322 (unpack 100 0x0) (.cut .s 0 (unpack 100 0x0001000014e8000d70001f4e7a01000014e8180927000001508000d60001370100001528f00001538190922090001f01e01a0100001538140000015580001f01e0100001568110000015781d090194409) (unpack 100
    0x0001a0001f4e01aa910000001448200001f4e0100001478110000014881d092209001000014882190001f01e001d75a01000014b800116591f0a24093609))) (unpack 100 0x0)) (unpack 100 0x0))) (unpack 100 0x0)) (.cut .c 0 (.cut .s 0 (.cut .b 0 (unpack 100 0x0) (.cut .t 752 (.cut .s 0 (.cut .t 609 (unpack 100 0x0) (.cut .s 0 (unpack
    100 0x0000100002d98001a4e11000002da8001e0100002e08e90100002d6837000002e38001f65900001f01a0001f4a7e01000026f81a000002718001f001775a01e0100002768180942000002788001f659550c) (unpack 100 0x040001a4e0100002cb811090100002c6820000002ce821904001a01e0100002668110916000002688219250c))) (.cut .t 706 (.cut .t 573
    (unpack 100 0x0) (.cut .s 0 (unpack 100 0x0000100002b280000d7001d75acafe1c000002b3800176590100002af839000002b68501a01e0100002c08110900031a031a4e0100002528140000025480017659270000025680002b701a002b701a8e01000025d81c0000025f828095f0c) (unpack 100
    0x00013600116590100002938160000029e802001e0100002a68e901000029e81b000002a8827090001360011659c0000245802001a0001f4a7e01000024a817091c0000024c82809420c))) (unpack 100 0x0))) (unpack 100 0x0))) (.cut .b 0 (unpack 100 0x0) (.cut .t 660 (.cut .s 0 (.cut .t 543 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x0000297010000284800013701a8abe1c00000285805001f75a8e01000028c8150901000028184b0000028e800100002938031a4e01000029181b0900351a351a4e01000022f814000002318001e0100002368e9300000023880001e01000023b8e000023d81809580c) (unpack 100
    0x0000001f01a7000026f8110e160a001e0100002718e901000026d8350000027380000d6001d70100002808f916000002818220900000177000d75acefa501a5001f4a7e010000222817092d0000022480000d6301000022d8b9120000022e81e095b0c))) (.cut .t 619 (.cut .t 514 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x000001f73002575a8000025a8160e1b0000025b8219010000258834000002638000001f31a700002678110e160a001165901000026582c0900001e0100002108e000021182191b0000021880003002b75a8e0100002198150000021b80011659280000021e834095f0c) (.cut .b 0 (unpack 100
    0x0001d703000d701a800002048120e17000002058001d70100002058f93800000206802301a01e01000020e81109160000021082209) (unpack 100 0x00001f01000024a80000d75a8e180000024b80002f701a8e01000024b815090100002488470000024d8020025701a0025701a8e01000025781c0901000024f82b0000025983709)))) (unpack 100 0x0))) (unpack 100
    0x0)))) (.cut .s 0 (.cut .b 0 (.cut .t 1146 (.cut .s 0 (.cut .t 913 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (unpack 100 0x001f6) (.cut .c 0 (unpack 100 0x000100003b480001f400003b18ee0100003b0825000003b58000000d7500003c08fe0100003bf81c000003c382809) (unpack 100
    0x0031a01d01000044680001a0001f4a7dd00004438170e010000441800011701000043a801e120000043b81e0d01000043686200000448800002f7002575acd0100004598000177500004568fe010000455800000177500004498fe120000044e81e0d0100004488600000045b86c09))) (unpack 100
    0x04001a001a4d01000042a80000d701a01db00004288150e010000426800011701000041f801e01000041b81c000004208280d630901000040e8720000042c821904003b701000039f80001f4000039d8ee01000039c829092e000003a082193d0d))) (.cut .t 1041 (.cut .t 832 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (unpack 100
    0x001d01000041080001175000040e8fe01000040d8000001f400004028ee110000040681d0d01000040180001000038b801e0100003888180000038c8240d) (unpack 100
    0x0030100003f080301a301a4daade0100003ec824000003f18000001f0100003e28e00003e38180e1d000003e68290d00176590100003de86e000003f9800001e0100003708e0000373800176591f0000037982b0d)) (unpack 100
    0x0001360011659c00003c580001360011659c00003518160d02301a01d0100003d9803100003d78be0100003d6800000297500003cd8fe12000003d081e0d0100003cc8540959000003db80200002975a8e01000035e815091a000003618260d8f09))) (unpack 100 0x0))) (unpack 100 0x0)) (unpack 100
    0x0000013600116590100052f681600009d568220d0023010069f88801e010069cc08000257500282738fe01002827283309010009d5684200069f8984e0d53097e0c01a01901a01901a)) (.cut .b 0 (.cut .t 944 (.cut .s 0 (.cut .t 773 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (unpack 100
    0x00001d4a7e0100003ad8050100003a680000d7500003a48fe1c000003a78280d0100003a38000357010000340801e01000033e81c000003418280d) (unpack 100
    0x0001770100003908001000038e8be01000038d8000001175a8eb00003888150d0100003858490000039180000d70100003a3801e0100003a08000100003998031a4e110000039a81d0d010000397847000003a4853090001e0100003268e000032880001a01e0100003358110000033781d09390d)) (.cut .s 0 (unpack 100
    0x000d600029701000038a800100003888be01000038780001000038180001f4a7e14000003828200d01000037f8540000038b86009000d603010000323801e01000032181800000324824092d0d) (unpack 100
    0x00001d7010000368801e01000036681c0000036980001170100003608001a4e15000003618210d00001375a8e01000036b8000001f4a7e010000363814000003668200d390901000035b8940000036e800001000030880001a4a7e140a301000030d801e01000030b81809350000030e8410d)))) (.cut .t 862 (.cut .t 716 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (unpack
    100 0x00001f4d010000358800001d01d7f01dda100e01000035682f0000035980005001375a8abee00003518180d001165901000034d8000031a4e0100002fa811000002fd8001165924000003008300d) (unpack 100 0x000357010000340801e01000033e800001a4e700003398110d01000033683b0000034182190001f0100002e88001a4e0100002e681e000002e982192d0d))
    (.cut .s 0 (unpack 100 0x20001f000d75a0000d75a8d01000033b8000137500003398fe010000338800031a4e700003358110d0100003328590000033d865092050100002e5801e0100002e3818000002e682409290d) (.cut .c 0 (unpack 100 0x00002570100002cf8001a4e15000002d080001a4e0100002d08110936000002d38) (unpack 100
    0x00001f701000032080001d4a7e01000031e822000003218050100003198001a4e110000031a81d0d0001f4d0100003258000177500003238fe0100003228000029731a8e01000031c8150a1a0d4a090100003168a7000003268))))) (unpack 100 0x0))) (unpack 100 0x0)) (.cut .t 0 (unpack 100 0x0) (.cut .s 0 (.cut .t 0 (unpack 100 0x0) (.cut .s 0
    (unpack 100 0x000000717010002eb980310002cca8be010002cc982600002eba80011701a0011701a8e010003f3a800025750003bb38fe010003bb2837096d00003f3c8790d0000177004975a00177004975ace0100052f5801e010004cf0831000052f783d0d4209c40c01a) (.cut .t 0 (unpack 100 0x0) (.cut .b 0 (.cut .s 0 (unpack 100
    0x00000d6003d7010002b03805100029608be01000295f826092f00002b0483b0d) (unpack 100 0x000029731a01005184380001f400516c98ee0100516c8801e0100257cb839000518458450d01a01a01901a01a00001e01f010001d4080010001c808be1e00001d418000d7009575a010001ee180310001e0c8be010001e0b82d09010001bca86500001ee38710d)) (unpack 100
    0x0))))) (.cut .t 0 (unpack 100 0x0) (.cut .s 0 (.cut .t 0 (unpack 100 0x0) (.cut .b 0 (.cut .s 0 (.cut .c 0 (unpack 100 0x00000d70100019478030100018b88baee1f0a001165901000183183500001a798) (.cut .t 163012 (.cut .t 32341 (unpack 100 0x0) (.cut .s 0 (unpack 100 0x00116) (.cut .c 0 (unpack 100
    0x0001e01000a2e080010008e458be1b0000a2e68) (.cut .t 76323 (.cut .t 57417 (unpack 100 0x0) (.cut .d 0 (unpack 100 0x0000d701000eb9b80002575a8d01000eb99801d01000eb898000e975000eab28fd01000eab1801d4e0000eb9c8) (unpack 100
    0x01b17009d75a01f775a01d010012a20803006575a01db0012a0f8150e010012a0d800000677500129f28fe1200012a0681e0d0100129f18000100128ad8001001289a8be18000128ae8240d01001289980001d701001183d80001f4001182d8ee1f0001183e82b0d01001182c8))) (unpack 100 0x0))))) (unpack 100 0x0))) (.cut .c 0 (unpack 100
    0x00005970100014ab801e01000144e81c000014ac82192b000017338) (.cut .t 37095 (.cut .t 15329 (unpack 100 0x0) (.cut .s 0 (unpack 100 0x2) (.cut .t 21033 (unpack 100
    0x001000522880000d731a800052288120e031a01e7d01000522680001e4000520d8ed01000520b80001a0001f4a7ed00050be8170d0100050bc800001d4f31a031a4d010004ca7801d010004c90800013750004b6d8fd3800004ca98440e010004b6c800001f4e0100042dc80010003f2d8be1e000042dd82a0d) (unpack 100 0x0)))) (unpack 100 0x0)))) (unpack 100 0x0)))
    (.cut .t 0 (unpack 100 0x0) (.cut .b 0 (.cut .s 0 (.cut .c 0 (unpack 100 0x02001f0100013f3801e01000139d81b0920000013f48) (.cut .t 18398 (.cut .t 10844 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x000100047dd8be000137009575ac00047dd801e190d0100047db8000897500047c88fd0100047c7803100046c78bd0100046c68005001d75a8d0100043a1801d010004390805100042ad8bd2f000043a383b0e0100042ac80301a301a4e010003be08000357500038eb8fe2500003be28310d0100038ea8) (unpack 100 0x2))) (unpack 100 0x0))) (.cut .c 0 (unpack 100
    0x00001e0100010508e000108b8000100010c88be0100010c78180934000011068) (.cut .t 11361 (.cut .t 8913 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x00897010002c6080001f01e70002c598110d010002c58801d010002bf680003d701a01d010002ac180010002abb8bd010002aba800013750002a5f8fd3d00002ac38490e010002a5e80000d731a01000277e801e01000263681f0000278082b0d) (unpack 100
    0x0501000294180001775000293b8fd01000293a803100028e68bd0100028e5803001175a3001175a8d0100027db8000a77500027d68fd0100027d5801d3a000027dd8460e0100027868910000294280000100023e08bee00025018180d))) (unpack 100 0x0)))) (unpack 100
    0x00301002b0e4801e01002b083801e01001b2688250002b0e5800010067f488be01a01a01a01a1a0901a01a550d019))))))))))), ?_⟩
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_1 : Covered 5 13 ⟨⟨4,4⟩,⟨5,7⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨284,318⟩,⟨191,0⟩⟩ := by
  refine ⟨(.cut .t 0 (.cut .c 0 (.cut .s 0 (.cut .b 0 (.cut .t 322 (unpack 100 0x02019400001308001365900001f4e01000013181100000132841920090001370100001348f0000135800100001368b9020194a792f090050100001388b00001398001f01e010000139811092a0000013a8001000013b800176591209000d6001d6593001175a419010000140815092509750901000012e8)
    (unpack 100 0x0)) (unpack 100 0x0)) (unpack 100 0x0011140011751a8911000012d815091a091f0911000011e82e0000012f83a0c)) (unpack 100 0x0)) (.cut .c 0 (.cut .s 0 (.cut .b 0 (unpack 100 0x0) (.cut .t 582 (.cut .s 0 (.cut .s 0 (unpack 100
    0x0000d6001d659c00002408030100002438300297000d75ac00002438160e2500000244841901000024183e090000d6001d659c00001fc800029700117001375a01e0100001fe8190000020084192c0000020183809520c0100001f58) (unpack 100
    0x00000001f001f75ab000022a8150e1a0000022b80001a4e01000022b811090100002288450000022d8030100002308b00002318001765901000022e8260900001e0100001eb8e00001ec8001170100001ed8f929000001ee80000100001ef8b00001f0800176591c000001f682809610c0100001e98ea000002378)) (.cut .s 0 (unpack 100
    0x000001f01a01e01ada001770100002208f901000021982b0000022182001e0100002268e901000022381b09000001f31a7ea00001e0800117001775a00117001775ace0100001e3824093c000001e580250100001e88b9e00001e981809640c0100001de8c8000002278) (unpack 100
    0x00200301a4e01000020e8110000021081d09001365901000020b83300000211800001f01a7ea00002158419010000213821090200100001d68b9001365915000001d8800001f000d75a01e0100001d9818000001db841927000001df83309580c0100001d28ca0000021a8))) (unpack 100 0x0))) (.cut .b 0 (unpack 100 0x0) (.cut .t 523 (.cut .s 0 (.cut .s 0
    (unpack 100 0x02001165901000020081200000203840000d7002575ace0100002098190901000020682809020011659800001cd804001f001175a0001175a8e0100001d181f0924000001d383009460c0100001c98) (unpack 100
    0x0000136000d6590190100001f3819000001f880031a031a4ea00001fa8001f6590100001f882509000136000d659001e0100001c38e91c000001c4800000d701a0100001c4812000001c68001f65925000001c8831095d0c0100001bf8b9000001fe8)) (.cut .s 0 (unpack 100
    0x004002b701a002b7001f4abe0100001eb81f090100001e682e000001ed820001f4e0100001f0811090100001ec820090450100001b98b9e00001ba802019400001be8e9280c0100001b6894000001f18) (unpack 100
    0x005100001de8001d6590001f01e000d75a0100001e0818000001e28240920001f4e0100001e58110916090100001dd8000001d65900100001b08b90100001ae81f000001b18250100001b48b90100001b28180947000001b58530cb5000001e68))) (unpack 100 0x0)))) (.cut .s 0 (.cut .b 0 (.cut .t 793 (.cut .s 0 (.cut .t 670 (unpack 100 0x0) (.cut .s 0
    (unpack 100 0x000d6001d659000d6001d659cd05010000314800000d75a0000d75a8d120a170e010000311830000003158003001d701000030c8f000030d8190e1e0000030e82a0d41901000030980000100002c58001a4e0100002c381b000002c684192a000002c88360db109) (.cut .s 0 (unpack 100
    0x00013751a01e0100002f08030100002eb8001a4e11000002ec81d0d0100002e9840000002f2800176590001e0100002a88e00002a9800176591f0d) (unpack 100
    0x00001f01a001a4d51a051a4e0100002e5820000002e880000100002e08bee00002e18180d0001f4d0100002ea80001d4a7e0100002e880001e0100002e38e00002e58180d40090100002de896000002eb8000051a4e7a000117001f4abe0100002a18180926000002a38320d)))) (.cut .t 736 (.cut .t 625 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (unpack 100
    0x205001f75a01dbe0100002de80000d70100002da8031a4e0100002d881f000002db82b0d47090100002d48020002975a01e010000299815091a0000029b8260d) (unpack 100
    0x0001e0100002cb80001f001175a01ee00002c88180d0100002c6834000002cd800301a4e0100002d480001f002575a0002575a8e15000002d18210d0100002cf840000002d684c090301a01e0100002898110000028b80031a01e0100002918110000029381d093e0d)) (.cut .s 0 (unpack 100
    0x000013731a8e0100002be80001e400002bb8ed0100002b982f000002c084190301000027f8b00002808419180d) (unpack 100 0x020301a01e0100002b680001f0100002b280000d75a8e18000002b38240d0100002b0843000002b884f0900136595b000002bb8020001e0100002788e0000279818090013659240000027c8300d)))) (unpack 100 0x0))) (unpack 100 0x0))
    (.cut .t 0 (unpack 100 0x0) (.cut .s 0 (.cut .t 0 (unpack 100 0x0) (.cut .s 0 (.cut .t 0 (unpack 100 0x0) (.cut .b 0 (.cut .s 0 (.cut .c 0 (unpack 100 0x00001e010000f118e0000f4384191b00000faa8) (unpack 100
    0x00301000221d8000137500022198fd010002218801d0100021de8000117010002129805100021268bd010002125801d290000212a8350e0100020ee8760000221e803010001f278000677010001e5c8f0001e5d8190e2800001f288340d419010001d9b8c7000024338)) (unpack 100 0x0000d6001d659c0001e9e80000d6001d659c0000e858160d)) (unpack 100
    0x00000d6001d659010003c96816000065408220d000000d701000993f8051000993b8be01000993a80003570100087c08f00087c18190e430000994084190100079e485c0000ce988680d6d09))) (.cut .t 0 (unpack 100 0x00000010000bb98001a4e110a000d7010000bf480001f40000bd78ee010000bd682909010000b8284d00000bf58590d019610c) (.cut .b 0 (.cut .s 0
    (.cut .c 0 (unpack 100 0x000010000c6f80010000c508be010000c4f82200000c70800176593500000d3e8) (unpack 100 0x00301000169f8001a4d01000169d800100016848bd01000168380301a01d01000163580000d75000161d8fd220000163782e0e01000161c800000357500014ec8fe120000154881e0d0100014eb89a000016a080017659ad000019738)) (.cut .c 0
    (unpack 100 0x0) (.cut .t 5397 (.cut .t 4790 (unpack 100 0x0) (.cut .s 0 (unpack 100 0x0025731a01a00001e4f700015128110d010001511800001e4f700014fc8110d0100014fb80006570100014b8805100014a28bd1c000014b98280e0100014a180001e0100013988e00013e88180d) (unpack 100
    0x00017701000146280001175a8d01000146080000d75000144c8fd01000144b80000d701000140d801d120000140e81e0e0100013f886a0000146380001000134980000d70100012fe8fa120e210000134a82d0d))) (unpack 100 0x0)))) (unpack 100
    0x000501000261280001d70100024f08fa120e210a003100027478be010002746818090100023e084c000028908580d000001f01e000d75a010002eb380010002cfe8be2500002eb580017659010002b6984200003c9784e0d5309))))) (.cut .t 0 (unpack 100 0x0) (.cut .s 0 (.cut .t 0 (unpack 100
    0x0000001f010000a3580010000a208be1b00000a36800010000aa28be010000aa181809010000a0c84d00000ab98590d0020010000b4d80001f750000b348fe010000b3382609010000ae883500000b4e8410d4609a80c) (.cut .b 0 (.cut .s 0 (unpack 100
    0x020013701a01a0001f4a7d010001320801d01000130e80004f70100012d78000437500012c68fd20000012d882c0e0100012c580001f01000122a801e110000122b81d0d0100011e8890099500001323801d) (.cut .c 0 (unpack 100 0x0) (.cut .t 4489 (.cut .s 0 (unpack 100
    0x0071701a0071701a8d010001187801d01000117880001f01a0001f4a7d01000114a801d1d0000114c8290e01000113b80001e400010b88ed0100010808) (unpack 100 0x00001d4f31a031a4d010001030800100010248bd01000102380000d7010000ffd801d1200000ffe81e0e010000ff0800017701a010000f7e801e1500000f808210d010000f5088c000010328)) (unpack 100
    0x0)))) (.cut .s 0 (unpack 100 0x002003100021098be01000210881809010001ea0827000021ee8330d) (.cut .c 0 (unpack 100 0x00009d70100019ac801e01000192b81c000019ad8001d7010001d35801e010001c8d81c094800001d368) (.cut .t 0 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x00001e01004c290801e010026d3981b0004c3a08270d01a01a01a) (.cut .t 93137 (.cut .t 40542 (unpack 100 0x0) (.cut .c 0 (unpack 100 0x0501000b4ba801e01000b4b5801e1b0000b4bb8) (.cut .t 68374 (unpack 100 0x0) (.cut .d 0 (unpack 100 0x00031a4d010011b4880010011b318bd010011b30800100119fa8bd0100119f9801d4200011b4b8)
    (unpack 100 0x001d010016bce80001d40016bb98ee010016bb680001f010016ba680510016b8f8be1b00016ba78270d010016b8e800001001698f8bee00169a68180d01001698e8000df7010015184801e120001518581e0d0100151708))))) (unpack 100 0x0)))))))) (.cut .t 59419 (.cut .t 2259 (unpack 100 0x0) (.cut .b 0 (.cut .s 0 (unpack 100
    0x00000d7004775a01d010000eb680001f40000eac8ed010000eab8000597003d75a00597003d75acd010000e8c801d2700000e8e8330e010000e818000000d750000dfd8fe1200000e2381e0d010000dfc8a000000eb88419000001f400009888ee01000098781b0000099984192a0ddd00000fcd8) (unpack 100
    0x020001d010000dbe803010000da3801de0000da48180e010000d998000001f40000d258ee1100000d4681d0d010000d2485f00000dc886b09001365920005100009218be01000092081800000931824090013659300dab00000e158)) (.cut .s 0 (.cut .t 5481 (unpack 100 0x0) (.cut .c 0 (unpack 100 0x0000100015c68bee00016258419) (.cut .s 0 (unpack 100
    0x4) (.cut .t 28590 (.cut .t 20464 (unpack 100 0x0) (.cut .c 0 (unpack 100 0x0001e01000552e80510004ff18be1b000055308) (unpack 100
    0x001d7010006fad80002f75a8e010006fab800031a4e70006fa98110d010006fa78000677010006f788031a4e1500006f798210d010006f7680001e40006d118ed010006d1080010d70100066d580001f400066d28ed0100066d18000437500066a98fd0100066a8801d47000066d68530e01000649e8))) (unpack 100 0x0))))) (.cut .t 21291 (.cut .t 4713 (unpack 100 0x0)
    (.cut .c 0 (unpack 100 0x2000177010001418801e0100013cb81c00001419828090013659) (.cut .s 0 (unpack 100 0x00136) (.cut .s 0 (unpack 100
    0x0001f31a01e01a0001e400049ca8ed0100049c9803000d75a3000d75a8e12000049b681e0d0100049b48000617500048a68fd0100048a580001d0100045dd801d0100045c9801d1e000045de82a0e0100044d6800001175a0001175a8e010003d368000e9750003a7e8fe2d00003d388390d010003a7d8ed000049cd8) (unpack 100 0x2))))) (unpack 100 0x0))))) (unpack 100
    0x0))))))) (.cut .b 0 (.cut .t 688 (.cut .s 0 (.cut .t 592 (unpack 100 0x0) (.cut .s 0 (unpack 100 0x020011659010000298812000002a18020011659800002678120d4001d701a001f75a0001f75a8e0100002ad80000d701a000d7001f4abe15000002aa8210d01a4b090100002a1804001a001a4e0100002708140919000002728250d8309) (.cut .s 0 (unpack
    100 0x00001f01d31a01a00001f4d7aae010000290800501000028d8bee000028e8180d3f000002938001f65901000028b85c000002988003002575a3002575a8e01000025881c0000025a8001f6592f0000025e83b0d) (unpack 100
    0x0000136000d6590100002818160000028b80017701a00177001f01d7aee01000028e800301a4e7000028b8110d0100002898410967000002908000136000d65900000d75a8e0100002568150925000002588310d)))) (.cut .t 645 (.cut .t 561 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x04001a0001f01d7aae0100002798000177500002778fd010000276835093a0000027b804019400002468ed20029701a001375a0001375a8e01000028280301a01e700002808110d01000027e842090100002768020001f4e01000024d81109160000024e8220d7709) (.cut .s 0 (unpack 100
    0x020001f01d01aae01000026e8000117000d75a01e01000026b8190000026d8250d400901000026884f00000270802001e01000023d8e9110000023e81d0d) (unpack 100
    0x000501a01a001a4e0100002628000002b75a8eb00002608150d01000025e83a000002658001d6594d000002688531a531a4e010000268803100002668bd01000026582b09880000026a8000001a4e700002338001d6590001f4e010000237811092d000002388390d)))) (unpack 100 0x0))) (unpack 100 0x0)) (.cut .t 14145 (.cut .t 1596 (unpack 100 0x0) (.cut .s
    0 (.cut .s 0 (.cut .b 0 (.cut .t 3320 (.cut .s 0 (unpack 100 0x40010000cf780510000cef8bd010000cee805010000cd780310000ccf8bd1800000cd88240e010000cce80001e40000c858ed010000c6686e09010000bd980400001f400008c58ee0100008c481b0901000087d82a000008d38360d) (unpack 100
    0x020011659010000b1281200000bd380200116590100008158120000084881e0d)) (unpack 100 0x0)) (.cut .t 3954 (unpack 100 0x0) (.cut .s 0 (.cut .c 0 (unpack 100 0x04001f010001269801e01000122981b09200000126a8) (.cut .t 10085 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x001f01e001d75a0001d75a8d01000373f80001f31a031a4ed00037358170d01000373380006775000369c8fd01000369b800001f4d01000350a8000117500035008fd0100034ff80002b7500034738fd3d0000350b8490e01000347280001f701a010002fe180010002e388be1f00002fe382b0d010002e378) (unpack 100 0x4)))) (unpack 100
    0x020011659010001ff08120000271b8020011659800010308120d)))) (.cut .b 0 (.cut .t 2830 (.cut .s 0 (unpack 100
    0x03010000ab580001f750000ab08fd010000aaf8000010000a9a8bde0000aa08180e010000a9980005010000a518baee1100000a6681d0d6d00000ab68001f659010000a3e800001f0100007b780001f400007ad8ee0100007ac828000007b88001f6593b000007e58470d) (.cut .c 0 (unpack 100
    0x0000136000d659c000077880000257500007978fe01000079681c0936000007a18) (unpack 100 0x000136000d659000d7010000a8b80010000a868bd010000a858000137000d75a00137000d75acd010000a76800025750000a718fd3500000a788410e010000a7080001e40000a3e8ed010000a2b88f090100009ad8a900000a8c8))) (unpack 100 0x0)) (.cut .t 8138 (.cut
    .t 3291 (unpack 100 0x0) (.cut .s 0 (unpack 100 0x00031a4d010001d1580001f40001ceb8ed010001cea80006d7010001c7e801d010001c7b800047750001c538fd2d00001c7f8390e010001c52800010001ae980010001a668be1800001aea8240d9a00001d188001f6590100019e8800001e010000e068e0000e2b8001f6591f00000ec882b0d) (.cut .c 0 (unpack 100
    0x000136000d659c0000d59800010000de1800043750000dbf8fe010000dbe82600000de283209) (unpack 100 0x000136000d65901000168d816000019d8805010001beb801d010001be880001f40001bc18ed010001bc080001d010001b5b800097750001b368fd1f00001b5e82b0e010001b358030100019e7801ee00019e88180d01000196e89100001bec89d09)))) (unpack 100
    0x0)))) (.cut .s 0 (.cut .b 0 (.cut .t 2510 (.cut .s 0 (unpack 100 0x200100009cd801d0100009c8800001f4d0100009bc803100009b88bd1e000009bd82a0e0100009b7800001000097b8bee000098b8180d01000097a8760901000090e802001f01000073c80001f7500007338fe010000732829092e0000073d83a0d) (unpack 100
    0x04501000094980001d7500009468fd010000945800001f4d01000093a801d140000093b8200e01000093680000100009008bee000090e8180d0100008ff87a097f0000094a804003100006eb8be0100006ea818091d000006f38290d)) (unpack 100 0x0)) (.cut .t 5956 (.cut .t 2831 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x230100017438000537500017418fd010001740801d0100017268030100016e2801d0100016e0801d1b000016e38270e0100016c68050100015d8803100015848be18000015d98240d01000158389a092000003d750000c848fe010000c8381c00000ca0828092d0d) (unpack 100
    0x40001d01000148e805100014798bd010001478800001d4f01000144580001f4a7d0100014438001000142f8bd310000144683d0e01000142e80001e400013738ed01000133088a0000149089609400010000bc8801e010000bb081800000bc982409290d))) (unpack 100 0x0))) (.cut .b 0 (.cut .t 2234 (.cut .s 0 (unpack 100
    0x2001170100008b9801d0100008b6800001f4d0100008ac801d14000008ad8200e0100008a880001e0100008788ea110d5f0901000085380200100006a0801e010000699818091d000006a18290d) (.cut .c 0 (unpack 100 0x00000100006438bee00006498001d6591f0000066680001f010000674801e01000066d81b0000067582709) (.cut .s 0 (unpack 100
    0x00001f4d01000086c801d010000868800031000085d8bde00008608180e01000085c80003100008308bee000083b8180d01000082f86a0000086d8) (unpack 100 0x000000257500008218fd010000820803010000818801de00008198180e0100008168000001f400007ec8ee11000007f681d0d0100007eb86d000008258001d65980000008548)))) (unpack 100 0x0)) (.cut .t
    4606 (.cut .t 2526 (unpack 100 0x0) (.cut .s 0 (unpack 100 0x2001770100011fd80001f400011ed8ed0100011ec800071731a0071731a8d0100011c48000597500011b58fd2d000011c68390e0100011b480001f0100011218000477500010ef8fe0100010ee829000011228350da90901000105d802001e010000ad08e91100000ae581d0d) (.cut .c 0 (unpack 100
    0x000000100009ee8baee1100000a008001d6592400000a488000117010000a6d80010000a5a8be010000a5982600000a6e83209) (.cut .s 0 (unpack 100 0x0000d70100010bf805100010b18bd0100010b08000000d75a8d01000108e80000d7500010818fd26000010908320e010001080805010001000801ee00010018180d010000fd588c000010c08) (unpack 100
    0x000010000fad80002b750000fa18fd010000fa080002f701a002f7001f4abd010000f8380001f40000f788ed2f00000f8583b0e010000f7780001e40000f068ed010000ee088900000fae8001d6599c000010618))))) (unpack 100 0x0)))))) (unpack 100 0x0)))))), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_2 : Covered 5 13 ⟨⟨4,4⟩,⟨5,7⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨256,318⟩,⟨191,0⟩⟩ :=
  bisect .s 283 node_13_0 node_13_1

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_3 : Covered 5 13 ⟨⟨4,4⟩,⟨5,7⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨256,318⟩,⟨95,190⟩⟩ := by
  refine ⟨(unpack 100 0x1), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_4 : Covered 5 13 ⟨⟨4,4⟩,⟨5,7⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨256,318⟩,⟨95,0⟩⟩ :=
  bisect .t 190 node_13_3 branch_13_2

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_5 : Covered 5 13 ⟨⟨4,4⟩,⟨5,7⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨213,255⟩,⟨95,0⟩⟩ := by
  refine ⟨(.cut .t 0 (unpack 100 0x1) (.cut .s 0 (.cut .t 0 (unpack 100 0x0) (.cut .c 0 (.cut .s 0 (.cut .b 0 (.cut .t 520 (.cut .s 0 (unpack 100 0x000136030100001f58b00001f68150930100001f88b90100001eb835000001f98400116590100001ff81209) (unpack 100
    0x02050100001dd8b00001de815090001f4e0100001df811090100001d6839000001e08000000117001775ac00001e58160e1b000001e6800001f75a8e0100001e6815090100001e384a000001e885609)) (unpack 100 0x0)) (.cut .t 1868 (.cut .t 1032 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x00136000001f400006668ee01000066581b00000675827090001e0100006858e000069581809001360004370100004ac803100004a58be0100004a4826000004ad832090001d70100004bd801e0100004b581c000004be82809670c400116590100006d88040011659800005198120c2809) (.cut .s 0 (unpack 100
    0x0030100005ce8050100005c28b00005c38150e240a003570100005e7801e0100005db81c090100005b6853000005e880000001f4000044d8ee01000044c81b000004538001e0100004598e937000004608430c) (unpack 100
    0x02000d7010000588801e01000057e81c09210000058980501000059f8000177500005958fe010000594826000005a08320902001000042b801e010000426818091d0000042c8000001d7500004328fe01000043181c0000043882809550c)))) (unpack 100 0x0))) (.cut .b 0 (.cut .t 466 (unpack 100
    0x0000d64190100001ae812000001b380000d70100001b78f00001b88190903001a01e01aa00001bd830100001bd8b90100001b982b000001be8370900001f0100001c28031a4e14000001c3800176592190100001c0834000001c98001d60011701a00117001f4abe0100001d081f090100001cd832097609) (unpack 100 0x0)) (.cut .t 1317 (.cut .t 857 (unpack 100 0x0)
    (.cut .s 0 (unpack 100 0x000001a4e7a00176590100004a181b000004bf82190000100003ab80001f400003a88ee0100003a7825000003ac8001765938000003b58219470c001d65010000524801e01000051b8180901000050080001d600001f400003ed8ee0100003ec81b0924000003f18300c5f09) (.cut .s 0 (unpack 100
    0x00002b70100004858001000047e8be1c00000486800001175000048d8fe01000048c81c09010000478852000004938000017701000039080001f4000038e8ee01000038d829000003918001f010000399805100003968be010000395825095e0000039a86a0c) (unpack 100
    0x0000d641901000042e8120000044680001000046a800100004658be0100004648220000046b82e090000d64198000036980001e01000037d8e0000380818092e0c)))) (unpack 100 0x0)))) (.cut .s 0 (.cut .b 0 (.cut .t 12563 (.cut .t 2360 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (unpack 100 0x40011659400116598d) (.cut .s 0 (unpack 100
    0x000717010001c5d80300a375a8abd010001c5980510001c328bd010001c31805010001b3b801d010001b38801d1b00001b3c8270e010001b1380002b7010001a49801e1200001a4a81e0d01000195089e00001c5e80001e010000db68e0000dfe8180d) (unpack 100
    0x00136000002975a8d010001a2d801d010001a0b80003d701000193880002b75a8d01000193680000d7500019178fd34000019398400e0100019168000177010001868801e120000186981e0d01000179189c00001a30800001e4f010000d7080001f40000d2f8ee010000d2e82b00000d718370de309))) (.cut .s 0 (.cut .c 0 (unpack 100
    0x0000010000abe8be010000abd81800000ae8800001f40000b158ee010000b1481b094300000b418) (.cut .t 4865 (.cut .s 0 (unpack 100 0x0047701000130080047700117000d75ac000130081a0d0100012fe8000117500012ee8fd0100012ed800031a4d01000127e801d14000012808200e01000126e80000d701000120c801e120000120d81e0d0100011988) (unpack 100
    0x00013701000120680002b7500011f68fd0100011f580001d01f31a002f75a0002f75a8d010001192801d28000011958340e010001183800035701a01000112980001f400010c28ee220000112b82e0d0100010c18a8000012078)) (unpack 100 0x0))) (.cut .s 0 (unpack 100
    0x000177007175a01d01000105b801d01000104e80000d7010000ffd801d1200000ffe81e0e010000ff08000003d750000f508fe1200000fa681e0d010000f4f87e0000105d80001e010000a208e0000a468180d) (unpack 100
    0x020017701a00177001f4abd010000fa380501a40000f988ed010000f9680001f01d010000f4e80310000f428bd1e00000f4f82a0e010000f418000257010000efd801e1200000efe81e0d010000eae89d09a200000fa5802002b70100009fc803100009d98be0100009d8826092b000009fd8370d))))) (unpack 100 0x0)) (unpack 100 0x0)) (.cut .b 0 (.cut .t 3293 (.cut
    .t 1614 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (unpack 100 0x001d60035701a0035701a8d010000cdb80006d750000cd48fd010000cd38000357010000ca3801d1200000ca481e0e010000c9b80001f010000c6a801e1100000c6b81d0d010000c3688e09010000ba180001d6005100008ac8be0100008ab8180921000008c682d0d) (unpack 100
    0x00003d7010000a5a80001f40000a568ed010000a5580001f001175a0001175a8d010000a36801d2200000a3882e0e010000a318000001f0100009ee8ea110e1600000a108220d8b00000a5b800176590100009ce8a800000aa6800001e0100007758e0000788800176591f000007af82b0d219)) (.cut .s 0 (.cut .c 0 (unpack 100
    0x00001000071b801e01000070b8180000071c8001e01000072d8e9340000073e8) (.cut .t 2514 (.cut .t 2330 (unpack 100 0x0) (.cut .s 0 (unpack 100 0x001f01d0100009d1801d0100009cd80001f01d0100009b1801d14000009b28200e0100009ad800043701000098e80001f400009718ee1f0000098f82b0d0100009708) (unpack 100
    0x0001d7010000992801d01000098e80001d400009758ee0100009708000001f0100009368e00009378180e1d000009538290d63000009938))) (unpack 100 0x0))) (unpack 100
    0x0000d64198000088680000d6419800006838120d00013701000091e8031000091b8bd01000091a80501000090380001f400009008ed1b000009048270e0100008ff80001f0100008e5801e11000008e681d0d0100008cb8860000091f8000003d7500006cc8fe0100006cb81c000006db8280dbe09)))) (unpack 100 0x0)) (unpack 100 0x0))))) (.cut .t 0 (unpack 100
    0x00200001f4e0100001748110000017581d09000d6590001170100001778f0000178800176590001e01000017b8e000017c818093c090219019019a901000017087f0c019870d) (.cut .c 0 (.cut .s 0 (.cut .b 0 (.cut .t 427 (unpack 100
    0x0400013701a8e01000018e815091a00000190800011701a00117001f4abe01000019181f0a2409000116001d659c0000199800136591d0902501a01e01aa901000019f817000001a3800001f4e0100001a5811000001a681d09000025731a8e0100001a6815000001a880301a4e0100001a98110936097e09) (unpack 100 0x0)) (.cut .t 1048 (.cut .s 0 (.cut .t 798 (unpack
    100 0x0) (.cut .s 0 (unpack 100 0x0000100003fe8bee00004038001e0100004138e90100003f8800001e01000033b8e000033e8001f01000034c801e01000034881b09370000034d8430c) (unpack 100
    0x0200001f400003e18ee0100003e081b090100003d382a000003e68050100003f880001d7500003f58fe0100003f4826000003f983209020011701000032a801e01000032881c09210000032b80000100003358be0100003348180000033882409550c))) (unpack 100
    0x004001e01000037e8e901000037381b0000038180001e01000038d8e0000390818090400100002e7801e0100002e5818091d000002e8800001a4e0100002ee811000002f181d094a0c000116001d6590100003a0816000003b080013659000116001d659c0000308800136591d0c4a090100002de8e9000003ca8)) (unpack 100 0x0))) (.cut .b 0 (unpack 100
    0x000219000100001828b000018381509000d60001e0100001898e000018a81809219240945094a0000018c8) (.cut .t 877 (.cut .s 0 (.cut .t 680 (unpack 100 0x0) (.cut .s 0 (unpack 100 0x0000d6000d7010000365800100003628be010000361826090100003518390000036682190000d6001f0100002d4801e0100002d181b0924000002d58219330c) (unpack
    100 0x0001e01000032b8e000032e82190301000034580000d7500003438fe01000034282600000346832090001f70100002ad8001a4e15000002ae8219000002575a8e0100002bb815000002be82109490c))) (.cut .t 803 (.cut .t 640 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x0000100003128001a4e11000003138001765901000030e82e0000031e800177010000322801e01000032081c090050100002988b0000299800176591c000002a180001f0100002a5801e0100002a381b000002a682709530c) (unpack 100
    0x20001f010000303800100003018be0100003008250000030483109000d65920001f51a051a4e01000028d8170000028f82309000d6592f0c))) (unpack 100 0x0))) (unpack 100 0x0)))) (.cut .s 0 (.cut .b 0 (.cut .t 2009 (.cut .t 1223 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (.cut .c 0 (unpack 100
    0x00000100005e38be0100005e2818000005ee8001f01000061c801e01000061081b09430000061d8) (.cut .t 1859 (unpack 100 0x0) (.cut .s 0 (unpack 100 0x001d01f0100007d8801d0100007d680001170100007c5800100007c28bd1c000007c68280e0100007c180001e400007ae8ed01000079b8) (unpack 100
    0x00001d4f01000078d80000d75000078a8fd01000078980001d01f01000077b801d140000077c8200e0100007788000100007658000100007548b00007558150e24000007668300d8e0000078e8)))) (.cut .s 0 (unpack 100
    0x0001d01f010000769800100007678bd01000076680001d400007588ee01000075680001f010000743801e110000074481d0d01000073386d0000076a80000100005ce8be0100005cd818000005d88240d) (unpack 100
    0x02001d01f01a01a000137500007258fd010000724803010000717801de00007188180e01000071580001f01000070380001f400006f58ee1e0000070482a0d0100006f4886090100006c88950000072880200001f400005a58ee0100005a481b0920000005ae82c0d))) (.cut .s 0 (unpack 100 0x000116001d65901000062e8160000067b8000116001d659c00005408160d0013659)
    (.cut .s 0 (unpack 100 0x00001d01e01daf01000061b801d01000061980001d400006108ee01000060e800000117500005f78fe120000060181e0d0100005f686a0000061c800000117500004f98fe0100004f881c000005008280d) (unpack 100
    0x04001d0100005ee8003001f4a7da00005e68140e0100005e480001f70100005d7801e12000005d881e0d0100005ce85c0961000005f0804003100004dd8be0100004dc818091d000004e38290d))))) (unpack 100 0x0)) (unpack 100 0x0)) (.cut .b 0 (.cut .t 1461 (.cut .t 985 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (unpack 100
    0x0000d6001d0100005a08000029731a8db00005988150e010000596800000437500005838fe120000058b81e0d01000058285d09010000558870000005a180000d6001f0100004ad8000297500004a78fe0100004a68290932000004ae83e0d219) (.cut .s 0 (unpack 100
    0x0001f01000054b800001e4f7aad01000054980000d70100005438001a4d15000005448210e01000054180001e400005388ed01000053086d0000054c800011701000047080001f75000046c8fe01000046b82a000004718360d) (unpack 100
    0x0002b701000050e80001d400005088ee01000050680001e400004fd8ed0100004f68430000050f8219000003d7500004418fe01000044081c0000044682192b0d))) (.cut .s 0 (.cut .c 0 (unpack 100 0x00000100004118be01000041081800000416800176592b0000042880001d70100004318001000042e8be01000042d8260000043283209) (.cut .s 0 (unpack 100
    0x0301a01d0100004f180001f0100004ec8001a4d14000004ed8200e0100004ea80001e400004e18ed0100004db859000004f38) (unpack 100 0x00001170100004cb800117001e01f002b75ae00004cb81c0d0100004c9800001d4f001375a0001375a8d18000004c68240e0100004c480000100004b68bee00004bb8180d0100004b5891000004cc80017659a4000004e68))) (unpack
    100 0x02002970100004a680001d400004a18ee0100004a080000100004928bee00004988180d01000049184f0954000004a780200000d7500003f78fe0100003f681c0921000003fb82d0d000d659)))) (unpack 100 0x0)) (unpack 100 0x0))))))), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_6 : Covered 5 13 ⟨⟨4,4⟩,⟨5,7⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨213,318⟩,⟨95,0⟩⟩ :=
  bisect .s 255 node_13_5 branch_13_4

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_7 : Covered 5 13 ⟨⟨4,4⟩,⟨4,4⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨213,318⟩,⟨95,0⟩⟩ := by
  refine ⟨(unpack 100 0x0110000096801100000ab8b9), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_8 : Covered 5 13 ⟨⟨4,4⟩,⟨4,7⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨213,318⟩,⟨95,0⟩⟩ :=
  bisect .b 4 node_13_7 branch_13_6

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_9 : Covered 5 13 ⟨⟨4,4⟩,⟨4,7⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨213,318⟩,⟨47,94⟩⟩ := by
  refine ⟨(unpack 100 0x1), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_10 : Covered 5 13 ⟨⟨4,4⟩,⟨4,7⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨213,318⟩,⟨47,0⟩⟩ :=
  bisect .t 94 node_13_9 branch_13_8

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_11 : Covered 5 13 ⟨⟨4,4⟩,⟨4,7⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨159,212⟩,⟨47,0⟩⟩ := by
  refine ⟨(.cut .t 0 (unpack 100 0x1) (.cut .b 0 (.cut .s 0 (.cut .t 233 (.cut .s 0 (.cut .t 152 (unpack 100 0x1) (.cut .c 0 (unpack 100 0x011000009e8001100000a0801100000a08b90000d70100000a18f00000a280001f4e0100000a2811092e094a000000a385609) (.cut .s 0 (.cut .t 217 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x000000d751a8ebd0100000e6818000000e88030100000e08baed0001f4e001f01e7d0100000e880001770100000e18f00000e28190d3709) (unpack 100 0x00017731a0100000e0812000000e280001a001a4ea00000db8140d000d65900001a4e001a001a4ead0100000e381d000000e58030100000dd8b00000de8150d4209))) (.cut .t 224 (unpack 100
    0x020001370100000d88f00000d980000d731a01ab00000d38150d320900116590100000cf848000000da82001d7001f01e01d0100000de814000000df8000100000d78b00000d88150d3d090001d701a8e001d701a001d7001f4abe150d0100000de80001370100000d88f00000d98190d4b090100000d589b09) (unpack 100 0x0))))) (.cut .t 213 (.cut .t 144 (unpack 100
    0x1) (.cut .c 0 (unpack 100 0x0110000095801100000988b9) (.cut .s 0 (.cut .t 199 (unpack 100 0x0) (.cut .s 0 (unpack 100 0x0000d731a000d731a8d0100000d181c000000d380001e000d75a0100000cb815000000cd8210d001170001f4e7a00117001f01e7aed0100000d38000100000cd8baed38090011701a0011701a8d0100000d38001a4d2209) (unpack
    100 0x00001e4d0100000cd8110a00100000c88bd050100000cf8b00000d080001f01e0100000c9811000000ca81d0d3609419))) (unpack 100
    0x0200001d01f7e31a031a4d0100000c681d000000c882909200011701a800000c281209170d0001f01e01d0100000c8814000000c9800100000c38bd2d0940017659001d01f01e01d00001f4e7daa0100000cc80001f01e31a0100000c6814000000c88200d470953090100000c08db000000ce8)))) (unpack 100 0x0))) (unpack 100 0x0)) (.cut .t 198 (.cut .s 0 (.cut .t
    136 (unpack 100 0x1) (.cut .c 0 (unpack 100 0x011000008d801100000908b9) (.cut .s 0 (unpack 100
    0x20013659030100000bf8b00000c080001371100000ba8f00000bb8190d001165939090500001f4e7d0100000c2814000000c38000d65927000000c480001770100000bd8000d65916000000be8220d0001f4e001f01e7d0100000c5800100000c08bd270984090100000b88) (unpack 100 0x011001771100000bd801100000b98bd1c0921091100000b2830000000be8)))) (unpack
    100 0x01100000b78)) (unpack 100 0x0))) (.cut .s 0 (.cut .t 0 (unpack 100 0x0) (.cut .s 0 (.cut .t 0 (unpack 100 0x0) (.cut .c 0 (.cut .s 0 (unpack 100
    0x000001170100007f28000100007c98baee1f000007f38000d6590001f010000910801e0100008db81b0000091182709000001f40000a4c8ee010000a4b81b00000a968001e010000ae58e937090100007a38a200000b388ae0c) (unpack 100
    0x00020000d70100005dc803100005c88be0100005c7826000005dd83209001165901000054584800000608820501000071680001f400006f88ee0100006f782500000717831093001775a010000759801e01000073881f0901000066986309bb0000075b8c70c)) (unpack 100 0x0))) (.cut .t 0 (unpack 100 0x0) (.cut .c 0 (.cut .b 0 (.cut .s 0 (unpack 100
    0x00301000043f80000d70100004358f00004368190e280000044080001f010000480800100004768be0100004758250000048183109419000001f400004c08ee0100004bf81b000004cd800000137500004f78fe0100004f681c00000506828090000137500005168fe01000051581c09730901000042b8ed000005258) (unpack 100
    0x020001f70100003a5801e01000039e81c000003a682809000100003c2801e0100003bb818000003c38240940017659001e0100004218e9180901000038987b0000042b8)) (unpack 100 0x0)) (unpack 100 0x0))))) (.cut .t 0 (unpack 100 0x0) (.cut .s 0 (.cut .t 0 (unpack 100 0x0) (.cut .c 0 (.cut .s 0 (.cut .b 0 (unpack 100
    0x0020013659000001f400003148ee01000031381b00000318800116592e090100002f48440000032d80001000034c80002f70100003468fa120e210000034d8000d659001e0100003768e901000034184e09a20000037d8) (unpack 100
    0x0200136598c01a0000b370100023fb801e01000219e81c000023fc800116592f0c01a370901a000000013750007de58fe010007de4801e01000647682900007df08000d6593c0001004e8480c01a01901a560901a)) (.cut .b 0 (unpack 100
    0x000000d701000029c8050100002988baee1f0000029d800116590003100002ad8be0100002ac818000002b082192709010000296867000002c580001f0100002cc800100002c88be1b000002cd80017659001170100002f4801e0100002f081c090100002c585809cf000002f58) (.cut .t 0 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x03010013e80801e010013e3e8001000c8078be01000c80682f00013e8180001e010000fa08e00010188180c001765901a000001f4e01000171c80004f7500016228fe01000162182c0000171d8380c01a400901a) (.cut .t 37380 (.cut .t 2805 (unpack 100 0x0) (unpack 100
    0x0050100022dd80001f400020d28ee0100020d1825000022de8001165938000027db800002f7010000b6780001f010000b2d8e0000b2e8180e2b0a00116593700000be58430c00010003802801e010003800801e0100032d58250000380382190000d7010000d02801e010000cb681c00000d0382192b0c6309)) (unpack 100 0x0)))))) (unpack 100 0x0))) (.cut .t 0 (unpack
    100 0x0) (.cut .c 0 (.cut .s 0 (.cut .b 0 (unpack 100 0x00200031a4e01000024e8110000025181d090001f701000025a801e01000025881c0000025b80001a4e010000266811093d0901000024886d00000269820001f01000027e80001f4a7e01000027c8210000027f82d09000100002898051a4e01000028781b0000028a84192a0901000026986a09e7000002908) (.cut
    .t 7151 (.cut .t 1795 (unpack 100 0x0) (.cut .s 0 (unpack 100 0x20001e0100014cd8e00015958180920001e0100009568e000097e818091d0c0000100018568bee000196d84190100017578000000357500009fe8fe0100009fd81c00000a2b84192b00000a8d8370c6009) (.cut .s 0 (unpack 100
    0x0000d7010000e3a801e010000de681c00000e3b80001e01f0100010a1801e01000102d81e000010a282a09030100007bb80001f400007a38ee0100007a2825000007bc80001e0100008468e0000865818094d0c) (unpack 100 0x02001f010000cfe801e010000cb881b092000000cff802301000075a800100007448be01000074382209270000075b8330c)))) (unpack 100 0x0)))
    (.cut .b 0 (unpack 100 0x000301000020b8000257001375acafe1c0000020c8000d65921901000020883c000002168000001000021b8bee000021d841901000021882500000228831090013600001e4f0100002378051a4e0100002358210000023882d090001e01000023e8e00002408000d6591f0901000022886309e4000002458) (.cut .t 2949 (.cut .t 1304 (unpack 100
    0x0) (.cut .s 0 (.cut .s 0 (unpack 100 0x00010000b188000137010000ae68fa120e2100000b198000d659010000ab68000000177500006a28fe0100006a181c000006b58000d6592f000006db83b0c) (unpack 100
    0x001360003d7010000a5a80001f40000a308ee010000a2f82900000a5b83509001360001f01000066d80002975000065d8fe01000065c8290000066e835093e0c)) (unpack 100
    0x00001e0100007608e00007768000d6591f000007d08219000001a4e7000052e8000d65918000005598219270c0001000086c801e0100008508180000086d84190005100005948be010000593818000005a08419270c5209))) (unpack 100 0x0)))) (.cut .s 0 (unpack 100 0x00201901a7d01a01901a01901a190c) (.cut .b 0 (.cut .t 0 (unpack 100 0x0) (.cut .s 0
    (unpack 100 0x0013600351a01e010003e1080001f400038708ee01000386f82b00003e128370d3c0901a000001170100067b6803100067b18be0100067b0800100058c08be33000067b78000d659010004d9d85000009cb085c0d01a640901a) (.cut .t 0 (unpack 100 0x0) (.cut .s 0 (.cut .t 0 (unpack 100 0x0) (.cut .s 0 (unpack 100 0x4) (.cut .c 0 (unpack
    100 0x0001f01e31a010001a2680003b7500019228fe01000192182f00001a288) (.cut .t 125897 (.cut .t 40189 (unpack 100 0x0) (.cut .c 0 (unpack 100 0x0001d701000cf8e8051000cf798be01000cf78801e290000cf8f8) (.cut .t 67376 (unpack 100 0x0) (.cut .d 0 (unpack 100
    0x0351a351a4d0100116e7801d0100116d08000c17500115a38fd0100115a2801d3f000116e98) (unpack 100
    0x00ad701001ebc8801d01001ebc38051001eb7b8bd01001eb7a800017701a0017701a8d01001eb4e801d01001eb4980000d75001eb018fd3a0001eb508460e01001eb0080001001e7d58031001e75e8be180001e7d68240d01001e75d800035701001bceb801e120001bcec81e0d01001bc888))))) (unpack 100 0x0))))) (.cut .t 31182 (.cut .t 4524 (unpack 100 0x0)
    (.cut .s 0 (unpack 100 0x2) (.cut .s 0 (unpack 100 0x000d6) (.cut .c 0 (unpack 100 0x00001a4e700012ab8) (.cut .t 14747 (.cut .t 11820 (unpack 100 0x0) (.cut .c 0 (unpack 100 0x0001e0100031a3800061750002e2d8fe1f000031a58) (unpack 100
    0x0001d70011751a8000399a8160d051a01d7e01000399880501000398d80006575a8e150000398e8210d01000398b80001a01e700038e88110d0100038e6800301a4d0100034fb803100034f18bd0100034f08000b37500034658fd39000034fd8450e0100034648))) (unpack 100 0x0)))))) (unpack 100 0x0)))))) (unpack 100 0x0)))))))))), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_12 : Covered 5 13 ⟨⟨4,4⟩,⟨4,7⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨159,318⟩,⟨47,0⟩⟩ :=
  bisect .s 212 node_13_11 branch_13_10

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_13 : Covered 5 13 ⟨⟨4,4⟩,⟨4,7⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨159,318⟩,⟨23,46⟩⟩ := by
  refine ⟨(unpack 100 0x1), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_14 : Covered 5 13 ⟨⟨4,4⟩,⟨4,7⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨159,318⟩,⟨23,0⟩⟩ :=
  bisect .t 46 node_13_13 branch_13_12

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_15 : Covered 5 13 ⟨⟨4,4⟩,⟨4,7⟩,⟨2,2⟩,⟨2,0⟩,⟨2,0⟩,⟨159,318⟩,⟨23,0⟩⟩ := by
  refine ⟨(unpack 100 0x011000002f8), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_16 : Covered 5 13 ⟨⟨4,4⟩,⟨4,7⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨159,318⟩,⟨23,0⟩⟩ :=
  bisect .c 2 node_13_15 branch_13_14

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_17 : Covered 5 13 ⟨⟨4,4⟩,⟨5,7⟩,⟨3,3⟩,⟨2,0⟩,⟨2,0⟩,⟨319,364⟩,⟨234,3776⟩⟩ := by
  refine ⟨(.cut .t 475 (.cut .s 0 (.cut .b 0 (unpack 100 0x011000011e8) (.cut .t 394 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (unpack 100
    0x0001f001175a0001175a8e15000001d38219001165900001f4e0100001d8811000001d9841920090100001d1800001f01e01a2190100001a4817000001a6800116590301a301a4ea00001ab84190100001a9821094f000001ac85b0c) (.cut .b 0 (unpack 100
    0x00001e001775a0100001998150000019b8001f01e01000019d81109019390000019e8000100001a08001765950100001a28b91f000001a382b09) (unpack 100 0x00000d7500001c680001170100001c88f00001c981909001f01e0100001c9811090100001c584b000001ca800001f01e31aaa00176590190100001cc821000001d082d09))) (.cut .s 0 (unpack 100
    0x0023002970100001bf8f00001c081909001d6590100001bd82f000001c18400116590100001c18120951000001c4802000100001958b000019681509001d65940011659892b000001998370c) (unpack 100
    0x0000017731a8eba0013659001f6590100001b1826000001b6802000d65900100001ba8b90100001b681f000001bb82b090001000018b80013659001f659190000018e802000d659001f01e010000191811091d0000019282909520c))))) (.cut .b 0 (unpack 100 0x011000010f8) (.cut .t 434 (.cut .t 366 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (.cut .b 0
    (unpack 100 0x0300001f4e01aaa001f01e001f75a01a110901000018182c0000018580193b000001868000000d75a30100001888b901000018681f000001898001f01e01a01000018981409430000018b84f09) (unpack 100 0x00001f01e700001a980301a01a700001ab811090190100001a8833000001ad800100001ae800100001b08b930100001b18b90100001ad82f09)) (.cut
    .b 0 (unpack 100 0x0000001f4e01aa000017d8001f01e01000017d8110901000017b8330000017e8000d659460000017f8002001f01e51aa901000017f8170000018180001f4e01000018181109380000018284409) (unpack 100 0x000001f4e700001a180001f01e01aaad9000d6590100001a0831000001a5802001a490190100001a5814000001a882009))) (.cut .s 0 (unpack
    100 0x0000116000d6592190100001988190000019b8001f6419001e01000019e8e901000019c822094b0000019f8000116000d6592190001f6419800001798001f01e31a010000179814092a093d0000017b8490c) (unpack 100
    0x00051a001d659001170100001928f9010000190826000001938001762190013659010000193819094f0000019780031000016f8001d65900100001708b9001762190013659f9300000017583c0c)))) (unpack 100 0x0)))) (unpack 100 0x0)), ?_⟩
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_18 : Covered 5 13 ⟨⟨4,4⟩,⟨5,7⟩,⟨4,0⟩,⟨2,0⟩,⟨2,0⟩,⟨319,364⟩,⟨234,3776⟩⟩ := by
  refine ⟨(.cut .t 457 (unpack 100 0x0) (.cut .s 0 (.cut .b 0 (.cut .s 0 (.cut .t 606 (.cut .s 0 (.cut .t 545 (unpack 100 0x0) (.cut .s 0 (unpack 100 0x00001f4d01a01e01000025b8170000025d800001f000d75abee00002588180d4190100002568030001a4e01000022b8110000022d8419200000022e82c0d) (unpack 100
    0x00001170100002508f000025180001000024d80002f701a8000024d8120e210000024e82d0d21901000024b8570000025380011659000031a4e7a219d0000225800116591e0d))) (.cut .s 0 (unpack 100
    0x00030100002478b0000248800031a4e700002458110d001765901000024383b0000024c80002f75a0002f75a8e01000024c80000d7500002498fd0100002488370900001f31a031a4e002b75a140000021c80017659270000021e80000d701000021f8f000022081909500d0100002198e00000024e8) (.cut .t 579 (.cut .t 528 (unpack 100 0x0) (.cut .c 0 (unpack 100
    0x00001f4e70000211800001f4e0100002158110000021681d090001f31a01e0100002168140000021882009) (unpack 100 0x03001375a3001375a8e01000023b80001e400002398ed0100002388360000023d805010000240800001f4e7000023e8110d01000023d82a0000024183609000297000d75ace010000241800001175a0001175a8e120a170d01000023e83e09))) (unpack
    100 0x0)))) (unpack 100 0x0)) (.cut .t 569 (.cut .s 0 (unpack 100 0x020001d01f01aae010000231800501a4e01000022e8110000023081d0d380901000022b847000002338001d659400116590100002328120902001370100002088f912000002098001d6590400116598000020f812093b0d0100002068) (.cut .s 0 (unpack 100
    0x02000d6590001d4f01a001a4e01000022a8000137500002288fd010000227835092000d65900001f4e0100002028110000020381d09290d0100001fd8780000022c8) (unpack 100
    0x0000001d4f01e01000021e8140000021f80031a031a4ea000021c8140d001365901000021a849000002218001f659000001f701a8eba001365915000001fb8001f659280d0100001f6892000002238))) (unpack 100 0x0))) (.cut .s 0 (.cut .t 1354 (unpack 100 0x0) (.cut .s 0 (.cut .b 0 (.cut .t 2019 (.cut .s 0 (unpack 100
    0x0003b70100007cd800100007ca8bd0100007c980001d400007c38ee0100007c0840000007ce800000100007988baee11000007a381d0d41901000078f800001f0100006158051000060f8be01000060e82500000616841934000006228400d) (unpack 100
    0x000001d4f010000758801d0100007568000001f4a7da00007508140e01000074d80001f01000073380001000072a8b000072b8150e27000007348330d77000007598219001165901000072189700000791800001e0100005c88e00005ce8219001165922000005f082e0d)) (unpack 100 0x0)) (.cut .t 2233 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x000117010000e7680003d750000e6c8fd010000e6b80001f001175a0001175a8d010000e52801d2200000e5482e0e010000e4886600000e7780000d7010000de780001f010000dc68ea110e2400000de88300d419010000da6800001e01000096e8e000097e84191b0000099e8270d) (.cut .c 0 (unpack 100
    0x0030100008d38000100008c68b00008c78150e24000008d4821933000008ee80011659) (unpack 100 0x0000117010000cf9800011750000cf18fd010000cf08000010000cd68bde0000cde8180e010000cd585000000cfa8000004f7010000c6c8f0000c6d8190e1e00000c8682a0d219010000c5289700000d3480011659))))) (.cut .b 0 (.cut .s 0 (.cut .t 1846 (.cut .c
    0 (unpack 100 0x000000357500005938fe01000059281c00000598800176592f000005ad80001170100005b780001f400005b28ee0100005b1829000005b883509) (.cut .s 0 (unpack 100 0x001d01000073380003d701000072d80001f4000072b8ed1f0000072e82b0e01000072a8000001d7500007098fe120000071181e0d0100007088) (unpack 100
    0x00001f010000703803100007018bd01000070080001370100006fb8000257500006f98fd20000006fc82c0e0100006f885f000007048000100006e08001a4e11000006e181d0d00176590100006d189d000007258))) (unpack 100 0x0)) (.cut .t 1749 (.cut .c 0 (unpack 100
    0x0301000055380001f01000054f8e00005508180e270000055480001e01000056b8e0000570818090001e0100005758e000057981809) (.cut .s 0 (unpack 100 0x30100006d480001f400006d28ed0100006d1800051a4d700006cd8110e0100006ca80002970100006b3801e12000006b481e0d0100006ad8) (unpack 100
    0x00011701a01d010000698800031a4d700006938110e01000069080000d701000067b801e120000067c81e0d0100006758600000069a8030100006c5801d0100006c38000001d75a8db00006be8150e0100006bb80000d70100006a5801e12000006a681e0d01000069e867000006c687309))) (unpack 100 0x0))) (.cut .s 0 (.cut .t 3214 (.cut .t 2115 (unpack 100 0x0)
    (.cut .c 0 (unpack 100 0x000001a4e700008598001765918000008888000100008a0801e010000895818000008a182409) (.cut .s 0 (unpack 100 0x00117010000c8d80510000c868bd010000c85805010000c73801de0000c748180e010000c6b8000137010000c2080310000c098be1c00000c218280d010000c088) (unpack 100
    0x0000001e01f70000bf18110d010000bf0805010000be0801de0000be18180e010000bd984600000bf88000010000b808bee0000b968180d0017659010000b6987f00000c5a8)))) (unpack 100 0x0)) (.cut .t 2930 (.cut .t 1970 (unpack 100 0x0) (.cut .c 0 (unpack 100
    0x000001170100007bc8f00007bd8190e1e000007c6800010000801801e0100007f88180000080282409000137010000817801e01000080d81c0000081882809) (.cut .s 0 (unpack 100 0x001d7010000b71800013750000b6b8fd010000b6a800010000b5c801de0000b5d8180e010000b56800010000b1780310000b048be1800000b188240d010000b038) (.cut .s 0 (unpack
    100 0x00010000b47800065750000b418fd010000b4080001f7010000b33801d1200000b3481e0e010000b2d80001e40000af08ed010000add86c00000b488) (unpack 100 0x0000d7010000ad0801d010000acb8000117010000abe801d1200000abf81e0e010000ab88000002b750000a6f8fe1200000a8081e0d010000a6e87400000ad18))))) (unpack 100 0x0)))))) (.cut .t
    2696 (.cut .t 1200 (unpack 100 0x0) (.cut .s 0 (.cut .b 0 (.cut .t 1663 (.cut .c 0 (unpack 100 0x020301000051f8031000051c8be01000051b8220000052082e09001d6593a0000052880400116598000054281209) (unpack 100
    0x0200001d4f01000064a801d01000064880000d7010000644800100006428bd1c000006458280e01000064180001000062e80003d7500006298fe0100006288260000062f8320d8a0000064b89609001d65901000060b8ac0000065884001165901000064781209)) (unpack 100 0x0)) (.cut .t 1830 (unpack 100 0x0) (.cut .c 0 (unpack 100
    0x02001e0100007508e911000007588001d659040011659800007a081209) (unpack 100 0x02001f01d31a010000a018000357500009fe8fd0100009fd80002970100009f2800100009ee8bd1c000009f38280e0100009ed80002f70100009bd801e0100009ae81c000009be8280d91090100009668a000000a038001d659400116590100009fa81209)))) (.cut .b 0 (.cut .s 0
    (unpack 100 0x002000d659800006048501a01d01000060d80501a5001f4a7dd00006098170e01000060780003b70100005f5801e12000005f681e0d0100005f08620902000d659800004f0800000437500004f48fe0100004f381c000004f8828093e0dba0000060f8) (unpack 100
    0x000001d0100005ae80001d400005ab8ee0100005a9828000005b08000137010000598800100005958be1c000005998280d0013659010000590871000005c48001f6590030100004b68000100004b38b00004b48150e24000004b78001365937000004c58001f6594a0dd2000005ce8)) (.cut .s 0 (unpack 100
    0x02000d659001f01d01000096e80001f4000096a8ed010000969800001d4f01d01000096080005975000095d8fd25000009618310e01000095c8030100009308000437500009248fe1c000009318280d0100009238a0092000d6590001e0100007008e000070881809240d0100006be8de0000096f8) (.cut .t 2261 (.cut .t 1660 (unpack 100 0x0) (.cut .c 0 (unpack 100
    0x00001000068880000d70100006828f00006838190e2800000689800136593b000006a38001f659) (unpack 100 0x0000001f4000088d8ed01000088c803010000885800100008818bd18000008868240e01000088084d0000089080001d701000085d80001f0100008528ea110e240000085e8300d001365901000084889e000008be8001f659))) (unpack 100 0x0)))))) (unpack
    100 0x0)))) (.cut .b 0 (.cut .s 0 (.cut .t 542 (.cut .s 0 (.cut .s 0 (.cut .c 0 (unpack 100 0x000001e400001f180001f4e0100001f4811090100001f082d000001f58001e0100001f68e949000001f78) (unpack 100
    0x0301000021680001e01a7aad1700000217803002b75a3002b75a8e01a00001f4e700002188110d0100002178340000021b840090013701000021d803002b75a3002b75a8e120a170d010000219834090100002128)) (.cut .c 0 (unpack 100 0x0000013731a0013731a8e120a002b70100001ec8f90100001e9832000001ed800100001ef8b94b0a) (unpack 100
    0x00301a3001d01f7aae01000020e80531a531a4eaadd290a0501a01000021080001e01000020e8e000020f8180d2a00000212836090001d01f7e01000021580051a051a4eaadd01000021182d0901000020b8a3000002168))) (.cut .s 0 (unpack 100
    0x020301000020b8b000020c80001370100002088f00002098190d3209001000020d80000d701000020a8f000020b8190d280901000020686d0000020e80520001f75a0001f75a8e01a15090100001e5824000001e8850100001e88b93d000001e98490d) (unpack 100
    0x00000d701a0100002028000117500002008fd2300000204803000d75a3000d75a8e0100002038000297001175ac00002018160d360000020584209000d6590100001ff88600000208800000d701a000d701a890100001df81c000001e18000d6592f000001e583b0d))) (unpack 100 0x0)) (.cut .t 512 (.cut .s 0 (unpack 100
    0x000116000d6592190100001f3819000001fb8000116000d659219f00001d88190d001f6419001170100001ff80001f01e0100001fd811000001fe81d0d30090100001f8800001f6419800001dc850100001dd8b91f000001de82b0d7509) (unpack 100
    0x00001370100001ea8f00001eb800100001e88bd001d6590100001e78001170100001ed80001f01e7aad0100001eb8250960000001ee800001a4a001d65900100001cd8b91b000001ce8270d00001762190100001ed812000001f38001365925000001f580001762190013659f00001d38190d4e09)) (unpack 100 0x0))) (.cut .s 0 (.cut .t 2170 (.cut .t 1074 (unpack 100
    0x0) (.cut .s 0 (.cut .b 0 (.cut .s 0 (.cut .t 1446 (.cut .c 0 (unpack 100 0x000001a4e01000048d811000004908001e0100004a08e92d000004a38000001f4a7e0100004ad814000004b082009) (.cut .s 0 (unpack 100 0x50100005a580001d400005a18ee0100005a080001e400005908ed01000058b8) (unpack 100
    0x00001d010000576800001d4f01000057380001f4a7d1a0a1f0e0100005718000301000055e8b000055f8150e1a000005638260d65000005788001d010000591800013701a00137001f4abd150000058f8210e01000058d80001000057d803100005798be180000057e8240d01000057886f0901000055a8ee000005938))) (unpack 100 0x0)) (.cut .t 1392 (.cut .c 0 (unpack
    100 0x0000001f4000046a8ee01000046981b0000046d80001a4e010000475811093c0000047880301000048980001375a8e01000048781f0000048a82b09) (.cut .s 0 (unpack 100 0x00177001175a01d01000056e80531a01d7000056b8110e010000569800025701000055a801e120000055b81e0d0100005568) (unpack 100
    0x00003d701000054580000d75a8d01a03100005418be01000054083300000546800001000052e8bee00005318180d0002f7001f4abd01000055480001d400005518ee01000055080001e01000053e8e00005418180d4e090100005298b7000005568))) (unpack 100 0x0))) (.cut .s 0 (.cut .t 1588 (unpack 100 0x0) (.cut .c 0 (unpack 100
    0x000001f0100006398ea110e1600000640800001000065e8be01000065d81800000663824090001000067c801e0100006768180000067d82409) (.cut .s 0 (unpack 100 0x3010000879801d010000876800001f4d01000086f80001f4000086c8ed210000087082d0e01000086b80001e400008488ed01000083e8) (.cut .s 0 (unpack 100
    0x000000d75000084d8fd01000084c80000d7010000845803100008428bd1c000008468280e01000084180001e400008208ed01000081686c000008508) (unpack 100 0x0001f01d01a010000813801d01000081080001f01d31a01000080980000d7500008078fd250000080b8310e01000080680003100007de8bee00007e68180d0100007dd886000008158))))) (.cut .t 2049
    (.cut .t 1523 (unpack 100 0x0) (.cut .c 0 (unpack 100 0x000001a4e700005fe8001e01000060e8e9210000061380003b7010000634801e01000062e81c0000063582809) (.cut .s 0 (unpack 100
    0x001f01d010000800800100007fe8bd0100007fd8030100007f780001f400007f58ed1b000007f88270e0100007f480004970100007d4801e12000007d581e0d0100007cb8) (.cut .t 1994 (.cut .t 1902 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x001d01f0100007c9801d0100007c68050100007c0801de00007c18180e0100007be80001000079f8000257500007978fe010000796826000007a08320d) (unpack 100 0x00001d4f0100007a6805100007a48bd0100007a380000d701000079e80001f4000079c8ed1f0000079f82b0e01000079b861000007a7800001a4e7000077e8110d))) (unpack 100 0x0))))) (unpack 100
    0x0)))) (.cut .b 0 (.cut .t 1342 (.cut .s 0 (.cut .c 0 (unpack 100 0x020003b701000045c801e01000045981c0000045d82809001f010000467800100004658be0100004648250956000004688) (unpack 100
    0x20001a0001f4a7d01000052c80001d400005298ee01000052880001000051a800100005178be0100005168220000051b82e0d630000052e86f09301000053d8051a4d01a0001d7500005398fe010000538805010000529801ee000052a8180d0100005268550901000050b8)) (.cut .c 0 (unpack 100
    0x00001f0100004378001a4e14000004388000d701000043c80001f75000043a8fe01000043982a094e0000043d8000d659) (unpack 100
    0x003001175a3001175a8d0100004f8800013751a0013751a8d120a170e0100004f5841000004fa800000100004e58b00004e68150e1a000004e88260d501000050080001a001a4daade0100004fc8050100004ef80001f400004ed8ee0100004ec825000004f08310d59090100004e18de000005018000d659))) (unpack 100 0x0)) (.cut .t 1942 (.cut .s 0 (.cut .t 1483
    (unpack 100 0x0) (.cut .c 0 (unpack 100 0x02001f0100005df803100005da8be0100005d9825092a000005e080001e0100005ee8e00005f381809) (.cut .s 0 (unpack 100 0x001d010000793800001000078b8bde000078e8180e01000078a80001e4000076e8ed0100007668) (unpack 100
    0x02000d70100007758000177500007738fd01000077280301000076d80001175000076b8fd1c0000076e8280e01000076a80001f01000074e80001d7500007478fe0100007468290000074f8350d99090100007308a8000007768)))) (.cut .t 1863 (.cut .t 1429 (unpack 100 0x0) (.cut .c 0 (unpack 100
    0x00001000059d80001370100005988fa120e210000059e8001e0100005a18e93d000005a68000d659) (.cut .s 0 (unpack 100 0x000d6) (.cut .t 1819 (.cut .t 1756 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x0001d4f01000071a801d010000718803010000713805100007118bd18000007148240e01000071080001f0100006f7801e0100006f081b000006f88270d) (unpack 100 0x0301000070c80001f4000070a8ed010000709805010000705800100007038bd18000007068240e0100007028570000070d80000100006e38bee00006e98180d))) (unpack 100 0x0))))) (unpack 100
    0x0))) (unpack 100 0x0))))) (unpack 100 0x0)) (.cut .t 1764 (.cut .t 974 (unpack 100 0x0) (.cut .s 0 (.cut .b 0 (.cut .t 1254 (unpack 100
    0x000116000d65921901000049d819000004c68000116000d659219f00004118190d001f64190002575a0002575a8d0100004e4800002b75a0002b75a8d12000004e281e0e0100004e080001e400004d58ed0100004d1862090100004bb800001f64198000041f8001e0100004268e9220000042882e0daa09) (unpack 100 0x0)) (.cut .t 1339 (unpack 100 0x0) (.cut .s 0
    (unpack 100 0x001f6419000d70100006e3800100006e18bd0100006e08000001d75a8db00006dd8150e0100006da80002b70100006c280001f400006bd8ee1f000006c382b0d0100006bc8820901000069080001f64190001000057f8be01000057e8180924000005838300d) (unpack 100
    0x0000116000d65901000065881600000698821925000006a58000116000d659219f000055a8190d)))) (.cut .b 0 (.cut .t 1185 (.cut .s 0 (unpack 100 0x0001762190100004768120000049b80013659000176219800003f380013659190d) (.cut .c 0 (unpack 100 0x0000100003d18001a4e11000003d28001d6590002f7001f4abe0100003dc8180940000003de8)
    (unpack 100 0x000001a01d01000046e8003001f75a8dbaee01000046b82b000004708003001f01000045f8e00004608180e1d000004618290d001d65901000045d8750000047a8001d731a01d01000047e800001f7003b75acdfa120e01000047b8000117010000470801e120000047181e0d01000046e86109e6000004808))) (unpack 100 0x0)) (.cut .t 1631 (.cut .t 1256
    (unpack 100 0x0) (.cut .s 0 (unpack 100 0x00017621901000060f81200000654800136590001762198000052680013659190d) (.cut .c 0 (unpack 100 0x0050100004ef8000100004ec8b00004ed8150e24000004f08001d659001e0100005008e947000005038) (unpack 100
    0x0000017701000060280004975a8d0100006008005001f4a7da00005fe8140e0100005fc8450000060380000100005e58bee00005e98180d001d6590100005e087e000006168001d01000061e8000001f4a7da000061b8140e010000618800000497500006018fe120000060681e0d01000060085c09ea000006208)))) (unpack 100 0x0))))) (unpack 100 0x0)))))), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_19 : Covered 5 13 ⟨⟨4,4⟩,⟨5,7⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨319,364⟩,⟨234,3776⟩⟩ :=
  bisect .c 3 node_13_17 node_13_18

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_20 : Covered 5 13 ⟨⟨4,4⟩,⟨5,7⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨365,425⟩,⟨234,3776⟩⟩ := by
  refine ⟨(.cut .c 0 (.cut .t 400 (.cut .s 0 (.cut .b 0 (unpack 100 0x01100000fb801100001018b9) (.cut .s 0 (.cut .t 352 (unpack 100 0x1) (.cut .s 0 (unpack 100 0x02000d65900136001000018c8b912090100001888280000018d82001370001f4e01aa000018f81809002565901000018d82e09011000016b80100256598000016e81209210c) (unpack 100
    0x002000d659010000180812000001828001160001f4e001f75ae901000018381f0941000001858000176001f01e000d75a31a110941901000018582700000188833090110000165801100001688b9180c))) (unpack 100 0x01011000017e85001f01e7a501a4901901000017e81d09011000015f801100001618b9180c4809110000156857000001808))) (unpack 100
    0x101100001738b9101100000f58b9ec)) (unpack 100 0x0)) (.cut .t 1529 (.cut .s 0 (.cut .t 421 (unpack 100 0x0) (.cut .b 0 (.cut .s 0 (.cut .t 490 (.cut .s 0 (.cut .s 0 (unpack 100 0x2000100001e7800001f4e0100001e5811000001e681d0d2c000001e88380900256590100001e180020190100001c58e00001c8800256591f000001ca82b0d)
    (unpack 100 0x02000d6590013600117001775a00117001775ace01a0001f01e700001e28110d0100001e183c0945090100001db85b000001e580030100001c08b00001c1800136000d70100001c58f90100001c18200939000001c68450d)) (.cut .s 0 (unpack 100
    0x0001765001a001d01f01aae0100001db80000d70100001d98fa120d30000001dd83c094190100001d7852000001de8000177001760190100001bc812000001be841925000001bf8310d) (unpack 100
    0x002000d6590100001d0812000001d580011630100001d7800029701a8abd18090100001d482b094d000001d88002000d659800001b8800116001f01e51a01ad90100001b881e0934000001bb8400d))) (unpack 100 0x0)) (.cut .t 467 (.cut .s 0 (.cut .s 0 (unpack 100
    0x000001d4f7e0100001cf8140a00001f4e700001ce8110d0001d01d01f01e0100001d0817000001d1800100001ce8bd3009001d01f01e001175a0100001d18000100001cf8baed2b090100001cd80001f70001775a50001f4e7a001775a11090100001b2827000001b58001f70100001b58f948000001b68540d) (.cut .c 0 (unpack 100
    0x00001f01e0100001ad811000001ae841920000001b080000100001af8b00001b0830100001b18b922000001b282e09) (unpack 100 0x00001170100001c88f00001c980001f01e700001c78110d4190100001c683b000001cb800351a0100001cb8e00001cd8000117500001c98fd00351a0100001cb8e00001cd8180d1d090100001c8854000001ce86009))) (.cut .s 0 (unpack
    100 0x0001f6001d7001d01f01e0100001c6814000001c7800001f4e0100001c48110a160d3e09001d701a0100001c680000d70100001c58f00001c68190d2f090100001c2884000001c880001f6030100001aa8b00001ab815090001f4e0100001ab8110933000001ac83f0d) (unpack 100
    0x030100001c0803100001be8bd000d6590100001bd829000001c18020001f4e0100001c480001f01e001375a31a11000001c381d0d32090100001c0841000001c584d0900001f4e000d659e00001a68020001f4e0100001a88110916000001a9822093e0d))) (unpack 100 0x0))) (.cut .s 0 (.cut .t 885 (unpack 100 0x0) (.cut .s 0 (.cut .b 0 (.cut .s 0 (unpack
    100 0x0200001f4d01000045f8031a4e01000045d800010000452801e010000450818000004538240d490000046085509002565901000044080200013701a01e0100003c5815000003c78210900256592d000003ce8390da80000046b8) (unpack 100
    0x002000d659010000420812000004368001360001a4d01a03000d75a01dbaee010000449800001a4e01000043d8110000044081d0d450901000042d8580902000d659800003a78000136001e0100003b68e915000003b882109370db50000044d8)) (.cut .s 0 (unpack 100
    0x02001f31a01d0100005e580001a01d700005e28110e0100005e0800000437500005ca8fe12000005ce81e0d0100005c985f0964000005e78002565902001e0100004d98e911000004dd80025659240d0100004c58) (unpack 100
    0x002000d6590100005758120000059a80013630100005c3801d0100005c180001d01f01a002575a0002575a8d1b0a200e0100005bd80001f0100005ac801e0100005a881b000005ad8270d710901000058b8840902000d659800004a88000136001e0100004c18e915000004c582109370d01000049d8eb000005c48))) (.cut .b 0 (.cut .s 0 (unpack 100
    0x000176000297010000423800001f4d700004218110e01000042082e0000042480001e0100004168e00004188180d560941901000040b80001760001e0100003988e000039981809419240000039d8300da0000004288) (unpack 100
    0x002000d6590100003e8812000003ff800116301000040e8000000d75a8dbaee01000040b800001a4e0100004008110000040381d0d46090100003fb8590902000d6598000037e8000116002b70100003888f9160000038982209380db70000040f8)) (.cut .s 0 (unpack 100
    0x0001760001d01000057980003b7001d75a01dfa120e01000057682e0000057b80000100005628be010000561818000005668240d62094190100005508000176000177010000492801e01000049081c000004938280941934000004988400d0100004838c6000005838) (unpack 100
    0x002000d6590100005158120000053b8001160002f70100005558fd00001375a8a01dee01000055180001f70100005428001000053f8be01000053e826000005438320d62090100005358750902000d659800004668000116001f010000478801e01000047681b09240000047983009460d0100004578eb000005568))))) (.cut .t 1320 (.cut .t 819 (unpack 100 0x0) (.cut .s
    0 (.cut .b 0 (.cut .s 0 (.cut .t 0 (.cut .c 0 (unpack 100 0x0000013701000036b800137301000036a8b000036b8190e2c0000036c8001f002575a0002575a8e01000036d81f090100003688650000036f8001e0100003738e981000003758) (.cut .t 985 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x0001f0100003f28ed031a01d7e0100003f080001e0100003e68e00003e88180d) (unpack 100 0x050100003e780001375a8e0100003e581f000003e880002f70100003dd8050100003db8b00003dc8150e28000003de8340d0001d0100003eb80001f000d75a0000d75a8d150a1a0e0100003e8836000003ec80001f0100003e08001a4e0100003de81e000003e182a0d7009))))
    (unpack 100 0x0)) (.cut .t 993 (.cut .c 0 (unpack 100 0x00001770100003538001a4e01000035181f0000035484192e0000035c8000035701000035d8f000035e8000d70100003658f92a0000036683609) (.cut .s 0 (unpack 100
    0x0001d70100003d58001d7000d701a000d7001f4abd15000003d58250e0100003d3842000003d68030100003cb80501a4a7e14000003cc8200d001d01f01d0100003e080001d4a7e0100003de800001d7000d75ace0100003d4819000003d68250d50090100003c88) (unpack 100
    0x0000001375a8d0001375a01dbe0100003c6822000003c880000100003bd8bee00003be8180d4190100003bb857000003d38))) (unpack 100 0x0))) (.cut .s 0 (.cut .t 1094 (unpack 100 0x0) (.cut .c 0 (unpack 100
    0x00000d70100004498001a4e150000044a8000001f4a7e01000044c8140000044e82009002b701000045780001775a8e010000455823096c000004588) (.cut .t 1276 (unpack 100 0x0) (.cut .s 0 (unpack 100 0x001d01f31a01d01000052680501a01a0001f4a7d100a150e01000052280001e0100005118e00005158180d) (unpack 100
    0x030100005148051a4d01a0001f701a001f701a8d120000051181e0e01000050f8400000051580001170100005018000100004fe8baee1f0000050282b0d0001d01f000d75a003b75a0003b75a8d01a00043701a01dbaee01000051683c0000051b800031a4e0100005058110000050881d0d6909))))) (.cut .t 1288 (.cut .t 1056 (unpack 100 0x0) (.cut .c 0 (unpack 100
    0x000029701000042380501a4a7e180000042484192700000430800301000043480001d7500004328fe010000431826000004358003d70100004408001a4e01000043e81f09550000044186109) (.cut .s 0 (unpack 100
    0x050100004f580001d4a7e0100004f181e000004f6800001a4e700004e58110d001d010000506800003d7001f4abdea110e01000050380001e0100004f38e00004f68180d49090100004de8) (unpack 100 0x00001d0100004de803000d75a01dbaee0100004db828000004df8000001170100004cb8f00004cc8190e1e000004ce82a0d4190100004c886f000004f08)))) (unpack 100
    0x0)))) (.cut .b 0 (.cut .t 961 (.cut .s 0 (unpack 100 0x001f6000002575a0002575a8d120e0100003bc821000003be80001e0100003b38e00003b58180d49090001f4d000d75a0000d75a8e0100003bf80001e0100003b68e00003b88180d3e090100003ab80001f60001a0001f4a7e01000034a8170000034c823090013701000034d8f93d0000034e8490d) (.cut .c 0
    (unpack 100 0x00000100003358bee00003368000d6591f00000338802002b701a01e010000343815091a0000034582609) (unpack 100
    0x00051a051a4d01e0100003a0817000003a280001f01000039880301a400003988ee1e0000039982a0d000d659010000396862000003a68020001f4d0100003b48051a4e0100003b280001e0100003a98ea110d36090100003a1845000003b585109))) (unpack 100 0x0)) (.cut .t 1237 (.cut .t 1010 (unpack 100 0x0) (.cut .s 0 (.cut .c 0 (unpack 100
    0x0001f60001e0100004168e000041881809001000041b8031a4e01000041981b09400000041c8) (unpack 100
    0x001f60001f731a001f731a8d0100004cd805001175a01a001a4d11000004cd81d0e0100004ca847000004cf800001a4e0100004bb811000004be81d0d7409001f0100004d480002975a8d01a03100004d18be0100004d080001770100004c380001f400004c18ee0100004c0829000004c48350d6b090100004ae8)) (.cut .c 0 (unpack 100
    0x00000100003f58beea000d65918000003fa802001000040c8051a4e01000040a81b09200000040d82c09) (unpack 100
    0x000001f01000049f8ed051a01d7e01000049d824000004a08000001d701a8abee00004918180d000d65901000048d85d000004a6802002f7001d75a002f7001d75acd01a0001f01a01daade0100004bb8050100004ae80004375a8e0100004ac81f0a240d5e090100004a086d000004bf87909)))) (unpack 100 0x0))))) (unpack 100 0x0))))) (.cut .t 1170 (.cut .b 0
    (.cut .t 446 (.cut .t 387 (unpack 100 0x1) (.cut .s 0 (.cut .s 0 (.cut .s 0 (unpack 100
    0x00001d01f7e51a01a100a01d3001f01e00001d4f7eaa0100001bb81d000001bd80501a400001ba8ed3909300100001bc8b00001bd800001f4e0100001ba8110a160d21932090100001b880000190100001a08e00001a1800137501a400001a382190100001a181f093b000001a48470d) (unpack 100
    0x0001360001170100001b680501a4a7d18000001b7824095001d01f01e0100001b880001175a8d01a21000001b98501a01d0100001b88110942090100001b387d000001ba80000136001f01e01aa901000019c81b0000019e83001f01e7a01901000019e8170942000001a084e0d)) (.cut .s 0 (unpack 100
    0x00025600116590001770100001b280001f01e0100001b0811000001b181d0d30000001b384193f090100001ae859000001b58000025600116590100001978160000019980001d75a419010000198815093b0000019b8470d) (unpack 100
    0x000031a4d7a419001f01e01a01a00001f4e7aad01a2191f090100001aa83a000001b0800110000195802190100001968e91b000001988270d))) (.cut .s 0 (unpack 100
    0x02000501a4a7da00001a5814090025730100001a68001a4d01a14000001a780025731a01d0100001a6815093d090100001a1864000001a8801100001908bd02000100001a88b00001a9800025731a8abd220900176001d659c90100001a683f000001ab801100001938bd5809) (unpack 100
    0x01100001a0801100001888bd0101100001a18011a4d50100001a2801100001a18bd18092d0911000019e83c000001a38011000018b8bd5509)))) (unpack 100 0x0)) (.cut .t 703 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (.cut .b 0 (.cut .t 921 (.cut .s 0 (.cut .c 0 (unpack 100
    0x0003010000323830017701a800003238120e210a03000d75a8e010000326815090100003218490000032880001a001a4ea000032a8219010000328821097a0000032f8) (.cut .t 895 (unpack 100 0x0) (.cut .s 0 (unpack 100 0x0301a301a4d002f75a0002f75a8e010000391800029701000038a80002b75a8e0100003888230000038b82f0d58000003948219) (unpack
    100 0x0000297001375acd002b75a0002b75a8e0100003888000100003818001a4e110000038281d0d4b0000038b8005000d75a01dbe01000038e80001a01e0100003868110000038881d0d390000039084509)))) (.cut .c 0 (unpack 100
    0x0000136001f01e0100003168110901000031282400000317800029701000031d8002973001d75a8000031d8160e290a001f70100003208f901000031b849097d000003218) (.cut .t 904 (.cut .t 877 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x0001a0001f4a7d31a031a4e01000038080000d7002f75a01ef000037a8190d01a400000038380001a4d0001f4a01dae01000038680001f01a01ea00003808140d01000037e83f09) (unpack 100 0x0013600001d01d7f000d75a0000d75a8d002f75a0002f75a8e01000037880301a3001f4a7e010000370817000003728230d5d0000037b86909))) (unpack 100 0x0)))) (unpack
    100 0x0)) (.cut .t 960 (unpack 100 0x0) (.cut .s 0 (.cut .c 0 (unpack 100 0x0030100003da8001a4e0100003d881b000003db8001e0100003e08e937000003e1800001e0100003e38e00003e582191b000003ec82709) (.cut .s 0 (unpack 100
    0x0001d01f001375a0001375a8d01a0002b7500004868fe010000485836000004898050100004798001a4e110000047a81d0d2190100004768) (unpack 100
    0x000000d7501a4000047a8120d0001f4a01dae01000047882d0000047b8000001000046a8b000046b8150e1a0000046d8260d001f01a01d01000048380003d701a003d7001f4abd150a1a0e010000480800031a4e0100004738110a160d56090100004688c7000004858))) (.cut .c 0 (unpack 100
    0x0001360001375a01e0100003c6815091e000003c88000013731a0013731a8e0100003cf81c000003d18031a01e0100003d6811093d000003d884909) (.cut .s 0 (unpack 100
    0x00001d01000046d80001f701a001f701a8d120a170e01000046a8330000046e800001000045e8bee00004608180d001d01f01d01000047680531a01d7aae01000047380001e0100004668e00004688180d460901000045b8af000004778) (unpack 100
    0x000136301000046080000d75a8e01000045e80001f010000453801e01000045181b000004548270d4a0901000044b85d000004618)))))) (.cut .b 0 (.cut .t 880 (.cut .s 0 (unpack 100
    0x0025600116590301000036a8300117001d75ac000036a8160e01000036880001a01e0100003618110000036381d0d500000036b84195f0901000035880000256001165901000030281600000308800025701000030a8001a4e150a419010000308827094d0a520d) (.cut .c 0 (unpack 100
    0x000001f31a01e01ad00002f884190100002f5824000002f980001f000d75a0000d75a8e15000002ff82190100002fd82e0962000003038) (unpack 100
    0x00001f701a001f701a8d01a001a4e0100003508000001d731a8000034a8120e170000034b8230d4c0000035384190031a031a4d51a051a4e01000035a803001775a01eb00003558150d0100003538400000035d82194f090100003488b8000003618))) (unpack 100 0x0)) (.cut .t 1104 (.cut .t 918 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x000256001165901000042d81600000445800031a4d031a01d7e01000044681a0000044880301000043b800100004398be180000043c8240d41901000043885b090002560011659c00003b280030100003b58001a4e0100003b381b000003b684192a000003bb83609500d) (.cut .c 0 (unpack 100
    0x00001f01000039880301a400003988ee1e0a419260000039c800000d731a000d731a8e0100003a281c000003a482192b000003a983709) (.cut .s 0 (unpack 100 0x00001d01000043080001a0001f4a7dd00004308170e01000042e833000004318030100004258001a4e110000042681d0d21901000042186d000004398) (unpack 100
    0x00001d70100004228001d7501a400004228120d001a01d7e0100004208380000042380001f01000041680001f0100004158e00004168180e2a000004178360d41901000041388b000004268))))) (unpack 100 0x0)))) (.cut .s 0 (.cut .b 0 (.cut .t 845 (.cut .s 0 (unpack 100
    0x20301000034583002b701a002b7001f4abd15000003458210e01000034380501000033d8baed4a000003468560900176001d659c901000033780020035731a0035731a8e0100002eb81c0921000002ed800176001d659c93b000002f18470d) (.cut .c 0 (unpack 100
    0x002001f70100002de8f90100002db81c000002df80001e0100002e38e00002e48001f01a01e0100002e68140930095c000002e88) (.cut .t 831 (.cut .t 808 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x0001d731a001d731a8d001375a0001375a8e0100003388003002575a8e010000331815000003338210d520000033b8001f01d51a051a4e01000033d80501a01e700003388110d01000033683909) (unpack 100 0x20001f001175a0001175a8d31a031a4e010000332800051a4e01000032b8110000032d81d0d490000033585509))) (unpack 100 0x0)))) (unpack 100 0x0))
    (.cut .t 1048 (.cut .t 880 (unpack 100 0x0) (.cut .s 0 (unpack 100 0x0200011701000040d8fd00117001f000d75ab000040d801d1c0e01000040b80001a01e0100004008110000040281d0d5d090100003f886c0000040e800176001d6590100004018160902002b701a002b701a8e01000038781c0921000003898000176001d659c000039081609470d) (.cut .c 0
    (unpack 100 0x0200001f75a8e010000373815091a000003758000011701a01e01000037b8150000037d830100003808b92e0000038183a09) (.cut .s 0 (unpack 100
    0x00001f31a031a4d01a0002b701a002b701a8d120a170e0100003fa835000003fe80001170100003f18001a4e15000003f28210d3010000403830100004038bd001a01d7e01000040180000257000d75ace0100003f6819000003f88250d54090100003ee8c8000004048) (unpack 100
    0x02001f01a001a4d01a00011731a0011731a8d120a170e0100003f08005001775a8e0100003e6815000003e88210d5a090100003e2869000003f48))))) (unpack 100 0x0))) (.cut .b 0 (.cut .t 812 (.cut .s 0 (.cut .c 0 (unpack 100 0x00013641900001f4e0100002d4811000002d580001f4e0100002d78110932093e000002d88) (unpack 100
    0x00136419003000d75a8d3000d75a01dbe01000032680001f70100003208f00003218190d3f000003288501000032b850011701a0011701a8d120000032b81e0e010000329800031a4e700003258110d01000032385609a5090100003188)) (.cut .c 0 (unpack 100
    0x00001f01e001375ae00002c18002565921922000002c7800001f01a001a4e0100002ca817000002cc801926000002ce83209) (.cut .s 0 (unpack 100 0x003001d75a3001d75a8d001375a0001375a8e01000031a82d0000031d80001000031580501a400003158ee1b000003168270d0001a4d001a01d7e01000031e80000d70100003188fa120d30090100003138a2000003208)
    (unpack 100 0x000011701a00117001f4abd01e01000030e82200000310800100003088bd002565921901000030684f000003168)))) (unpack 100 0x0)) (.cut .t 1000 (.cut .s 0 (.cut .t 861 (unpack 100 0x0) (.cut .c 0 (unpack 100 0x000136419800003658003000d75a3000d75a8e01000036581c00000367803001175a8e01000036981509410000036b84d09)
    (unpack 100 0x0001364190100003cb812000003de80001d0100003e080003d701a003d7001f4abd15000003e08210e0100003de83d000003e1800001d70100003d58fe12000003d681e0d5001775a01d001375a0001375a8e0100003e580051a01e0100003db8110a160d40090100003d38b909))) (.cut .t 982 (.cut .t 840 (unpack 100 0x0) (.cut .c 0 (unpack 100
    0x00001d731a001d731a8e120000034a800256592192800000353800001e0100003588e000035980035701a0035701a8e01000035c81c09380000035e84409) (.cut .s 0 (unpack 100
    0x0301a3001f4a7d000d75a0000d75a8e0100003cd828000003d08000100003c580001a4a7e14000003c68200d001d70100003d580001d4a7e0100003d380001e0100003c98e00003cb8180d3e090100003c28) (unpack 100
    0x0000257001175a01d01a0001a0001f4a7dda100e0100003b9830000003bd80003570100003b1800357001f01a700003b18150e28000003b28340d00256592190100003af888000003c78)))) (unpack 100 0x0))) (unpack 100 0x0))))))) (unpack 100 0x0))) (unpack 100 0x0))), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_21 : Covered 5 13 ⟨⟨4,4⟩,⟨5,7⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨319,425⟩,⟨234,3776⟩⟩ :=
  bisect .s 364 branch_13_19 node_13_20

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_22 : Covered 5 13 ⟨⟨4,4⟩,⟨5,7⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨319,425⟩,⟨81,233⟩⟩ := by
  refine ⟨(unpack 100 0x1), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_23 : Covered 5 13 ⟨⟨4,4⟩,⟨5,7⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨319,425⟩,⟨81,3776⟩⟩ :=
  bisect .t 233 node_13_22 branch_13_21

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_24 : Covered 5 13 ⟨⟨4,4⟩,⟨5,7⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨426,510⟩,⟨198,951⟩⟩ := by
  refine ⟨(.cut .c 0 (unpack 100 0x01100001598) (.cut .t 336 (unpack 100 0x1) (.cut .s 0 (.cut .b 0 (unpack 100 0x011000019a8) (.cut .t 618 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (.cut .b 0 (.cut .t 780 (.cut .s 0 (.cut .c 0 (unpack 100 0x000301a4e700002b88000100002b88b00002b981509200100002bd8b9e90100002b6844000002be8)
    (.cut .t 764 (unpack 100 0x0) (.cut .s 0 (unpack 100 0x2001f01d01000030b8000257001775a00257001775acd1a0000030b8260e01000030980001f000d75a0000d75a8e01000030481f0000030682b0d7409) (unpack 100
    0x00000d701a8d000d70001d4f7a01d110e01000030382a00000305800000d7001375acef00002fe8190d00001d4e01000030581100000306800002b701a8e01ae00003008180d3909)))) (.cut .c 0 (unpack 100
    0x00023001175a01e0100002ab815090100002a8824000002ad8001d70100002af8f941000002b080000d7500002b18001370100002b58f90100002b082a097b000002b68) (.cut .t 769 (.cut .t 746 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x000137002f75a00137002f75acd01e31a0100002fa80001e400002f68ed0100002f5844000002fd8001d01e01000030080301a3001f4a7ed00002fb8170d0100002f983609) (unpack 100
    0x20001d001175a0001175a8e0100002f480301a01e0100002ee8110a160d39000002f6845090301a3001f4a7d01e01a0100002f8800011701a01eb00002f58150d0100002f3840000002fb84c09))) (unpack 100 0x0)))) (unpack 100 0x0)) (.cut .t 806 (unpack 100 0x0) (.cut .s 0 (.cut .c 0 (unpack 100
    0x00501000033d8b000033e8000001f4a7e01000033e8140000034082009230100003458b9e949000003468) (.cut .t 928 (unpack 100 0x0) (.cut .s 0 (unpack 100 0x2002b731a002b731a8e0100003b580001f0100003ad8001a4e0100003ab81e000003ae82a0d4a09) (unpack 100
    0x0001a0001f4a7d01a00000d731a8dbaee0100003a982a000003ad8030100003a28051a4e11000003a381d0d00001d4f01d01a0001d4a7e0100003ad820000003af80001f701a001f7001f4abe0100003a481f000003a682b0d5b09)))) (.cut .c 0 (unpack 100
    0x020051a01e01000032b8110000032d81d090025701a0025701a8e01000033081c094200000332800001f001175a01e010000333818000003358001370100003388f9350000033984109) (.cut .s 0 (unpack 100
    0x000003b731a8d01e01000039e818000003a08005001375a8eb00003968150d001f51a01d001f75a0001f75a8e0100003a5800017701000039d8fa120d3b09010000394886000003a88) (unpack 100
    0x00205001375a8d5001375a5001375a8d120e010000394800301a4e01000038b8110000038d81d0d4c0901000038685b0000039680017701000039d800177001f01a01da000039d8180e01000039b80001370100003948001a4e15000003958210d01000039286409cf0000039e8)))))) (.cut .b 0 (.cut .t 752 (.cut .s 0 (unpack 100
    0x00116001f6594190001d7003575a001d7003575ace0100002ec80001f01a01ea00002e88140d0100002e6846000002ee8001765959090100002dd80000116001f65901000029d816000002a184190001a001a4eaa00176590100002a481e0947000002a88530d) (.cut .c 0 (unpack 100
    0x0000001f31a7eaa000d70100002958f901000029184192b00000296805100002998000d65901000029881c09570000029d8) (unpack 100
    0x000001d4f01d01e0100002d680001e400002d18ed27000002d78030100002d880001f51a01e0100002d3814000002d58200d2f0a340941900001d4e0100002dd8000100002d78b00002d88150d2a000002de8000d6593d090100002d08b9000002e38))) (unpack 100 0x0)) (.cut .t 911 (.cut .t 775 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x000116001f659419010000371819000003888000137002b75a00137002b75acd00137002b75a01dfe0100003888350000038a800301a4e700003818110d001765901000037f86709000116001f659419f000032180000017701a8e0100003218150000032380017659280000032783409510d) (.cut .c 0 (unpack 100
    0x00001e002975ab0000309830001d701a8e01000030b8150000030d821094193d0000030e80030100003108b00003118000d6591c0000031782809) (.cut .s 0 (unpack 100 0x00001f001f75a01d01a00031a4d7aae01000037182700000375800013701000036b8001373001175a8000036b8160e290000036c8350d000d65901000036987d0000037b8) (unpack 100
    0x00001d70100003688f00003698000011731a8eb00003618150d000025751a8d0025751a0025751a8d120e01000036c82b0000036e80000d701a000d701a8e01000036481c000003668280d630941901000035f8a6000003708))))) (unpack 100 0x0)))) (.cut .s 0 (.cut .b 0 (.cut .t 726 (.cut .s 0 (unpack 100
    0x02002965900176590100002c1819000002ce82301a301a4e0100002d48000025701a8e0100002ce8150a1a0d32090100002cb841090200296590017659f000028d80200100002908b901000028e8180000029182409410d) (.cut .c 0 (unpack 100
    0x0000d60001d70100002808f0000281819090001e0100002818e00002828180900029701a0029701a8e12000002858001365901000028382f0971000002868) (unpack 100
    0x0000d60001d01e0100002c0811000002c180002570100002bb8f00002bc8190d3a090351a01e0100002c1811000002c38050100002bc8b00002bd8150d3609001d01f01d01a00001f4d7aae0100002c4800013731a0013731a8e0100002be81c000002c08280d001365956090100002b88e1000002c68))) (unpack 100 0x0)) (.cut .t 872 (.cut .s 0 (unpack 100
    0x020029659001765901000034b8190000035e82031a031a4d01e010000366803002975a01e01000035e8150a1a0d3509010000359844090200296590017659f00003008020029701a00297001f4abe01000030681f092400000308830094d0d0100002f88) (.cut .t 849 (.cut .t 748 (unpack 100 0x0) (.cut .c 0 (unpack 100
    0x0000d600100002f08b90013751a0013751a8e0100002f081c0932000002f2800001170100002f48f00002f58001365920000002f682c09) (.cut .s 0 (unpack 100 0x00001f51a7d051a01d7e01000034e81d0000035080000177002f75acef00003488190d00136590100003468) (unpack 100
    0x0000d60001d731a001d731a8e01000034881c0000034a80000d7001f75a01e010000341819000003438250d5109001f01a0001f4a7d01a001a4e01000034a80002b701a002b7001f4abe01000034381f0a240d4b0901000033d8b30000034d8)))) (unpack 100 0x0))) (unpack 100 0x0))) (.cut .b 0 (.cut .t 699 (.cut .s 0 (.cut .c 0 (unpack 100
    0x0030100002748b000027580001170100002758f0000276819090011659390000027880001d6301000027b8b9120000027c81e09) (.cut .s 0 (unpack 100 0x001d6002b701a002b70001d4f01daa110e0100002b980001370100002b58f00002b68190d44090100002b38) (unpack 100
    0x000001d4f01d01e000d75a0100002b081e000002b28003001175a8eb00002ad8150d00001d01a7e0100002b1814000002b380001f70100002ad8f00002ae8190d3d0900116590100002ab895000002b68))) (.cut .c 0 (unpack 100 0x00000d7001775ac000026c80025659001a001a4e01000026e814093500000270802419400002738e9) (unpack 100
    0x00001d01a0001d4a7e0100002a681a000002a8800011701a00117001f4abe15000002a38210d00256593001175a3001175a8e0100002ab80001e0100002a68ea110d31090100002a1891000002ad8024190100002a88e00002b081809))) (unpack 100 0x0)) (.cut .t 833 (.cut .s 0 (.cut .t 734 (unpack 100 0x0) (.cut .c 0 (unpack 100
    0x005001f75a5001f75a8e12000002e080001f01e0100002e08110a160900116593f000002e480001d6001e0100002e88e915000002e982109) (.cut .s 0 (unpack 100 0x001d60035701000034080001370100003388f00003398190d2c090100003368) (unpack 100
    0x0000001175a8d001f001175a0001175a8d150e01000033382e00000335800002b701a8eb000032e8150d0001f01d01a00001f4d7aae0100003358200000033780001f31a01e01ad00003308170d4709001165901000032c8af0000033a8)))) (unpack 100
    0x0000001f01d7e0100003258140000032680001e002975ab000031f8150d00256590001f51a7d051a01d7e01000032b80001e0100003258e00003268180d390901000031d8870000032d824190100003268e9000001a4e700002d3800256590191b000002d8802419400002dd8e9370d0100002d18e8000003318)) (unpack 100 0x0))))))) (.cut .b 0 (unpack 100
    0x011000017c8) (.cut .t 801 (.cut .s 0 (.cut .t 584 (unpack 100 0x0) (.cut .s 0 (.cut .b 0 (.cut .t 677 (.cut .s 0 (.cut .c 0 (unpack 100 0x00001a21901000026281100000265800100002668b90011630100002688b901000026681c094a000002698) (unpack 100
    0x0301000029d80002f7500002988fd1c0a2190000017701000029b8f000029c8190d1e000002a082a0900116001f01d002b75a0002b75a8e0100002a38051000029f8bd01a32093b090100002978)) (.cut .c 0 (unpack 100 0x00002570100002588000d65916000002598019250000025b8002001d65901000025d8120000025f80029659250000026183109) (unpack 100
    0x00001f01d01e0100002908140000029180001f701a001f7001f4abe150000028d8210d000d6590001f4d01e010000293800017701a00177001f4abe01000028e81f0000029082b0d430901000028b89d00000294802001d65900296590100002908190000029b82509))) (unpack 100 0x0)) (.cut .t 696 (unpack 100 0x0) (.cut .s 0 (.cut .c 0 (unpack 100
    0x000001f4e0100002c7811000002c882190001e0100002cb8e00002cc81809001160025701a00257001f4abe0100002ce81f09280968000002d08) (unpack 100
    0x00001f01a7d001d01f01a0001f4a7d130e010000316803001175a800003118120d410a219003001d75a8d3001d75a01dbe01000031b80001e0100003158ea110d370000031d8430900116001f70100003208051000031a8bd010000319826092f0901000030f8)) (.cut .c 0 (unpack 100
    0x000100002b98000d659001f01e0100002bd8110927000002be802001d6590029659f00002c681909) (unpack 100
    0x0000001f4d7e01000030581400000306800002b701a8eb00003008150d000d65900257001775a00257001775acd00257001775a01dfe01000030980000d701a01e010000303815000003058210d5a090100002fe8a80000030b802001d65900296590100003068190000031582509))))) (.cut .b 0 (.cut .t 655 (.cut .s 0 (.cut .c 0 (unpack 100
    0x00001170100002508f000025182194191f0000025580000d70100002568000d70100002568f9200000025782c09) (unpack 100 0x00531a531a4e010000286814000002888000013701a8eb00002838150d2194190100002818490000028c80501000028d8b000028e80001e400002898ed001f01d01e01000028e80001e01a7000028a8110d290901000028885c09)) (.cut .c 0
    (unpack 100 0x0000116590017659f000024b8023001f01e01000024d8110000024e81d09000d659290000024f83509) (unpack 100 0x000001f4d01e01000027d8140000027e80001f01e700002798110d0011659001765901000027884d0000028080200013701a0013701a8e01000028181c000002838001000027e8bd3509000d65901000027d84b0000028585709))) (unpack 100
    0x0)) (.cut .t 772 (.cut .s 0 (.cut .t 686 (unpack 100 0x0) (.cut .c 0 (unpack 100 0x00001d701a001d701a8e12000002b0821941924000002b58000100002b68301a3001f4a7e0100002b68170926000002b883209) (.cut .s 0 (unpack 100
    0x0301a30001f4d7aae01000030081a0000030280002f70100002fb8f00002fc8190d001d01f01d51a051a4e31a01000030180001370100002fc8f00002fd8190d3d090100002f98) (unpack 100 0x00001d01f01d01a0001d4a7e0100002f8820000002fa80001f01e0100002f3811000002f481d0d2194190100002f185d000003008)))) (.cut .t 758 (.cut .t 674 (unpack 100
    0x0) (.cut .c 0 (unpack 100 0x00002b7001175aca001165900176591d000002a78020000d70100002a98f00002aa81909000d65925000002ad83109) (unpack 100
    0x00300001f4d7eaa0100002ea817000002ec80531a400002e68ed001165900176590100002e484b000002f082000001375a8d001f001375a0001375a8d150e0100002f182e000002f380001d7003575a001d7003575ace01a1d000002ee8290d6709000d6590100002ea87d09))) (unpack 100 0x0))) (unpack 100 0x0))))) (.cut .t 744 (.cut .t 552 (unpack 100 0x0)
    (.cut .s 0 (.cut .b 0 (.cut .s 0 (.cut .t 635 (.cut .c 0 (unpack 100 0x0050001f4e001175ae00002408001365901000023e82192c0000024184002570100002458f90100002428001f65923095f000002468) (unpack 100
    0x0000d701a000d70001f4d7aee010000271801d2500000273800136592194000001f4d7e01000027880001170100002758f00002768190d310000027983d09001f659490901000026e8)) (unpack 100 0x0)) (.cut .t 625 (.cut .c 0 (unpack 100
    0x000001f4e01000023681100000237800100002388b9001f01e01a01000023981409420000023b8040011659002b659f000023f81909) (unpack 100 0x0001a0501a400002658ed050100002698b000026a800100002668bd22090011701000026c8001a4d150901000026385d0000026d840011659002b65901000026881909)) (unpack 100 0x0))) (.cut .s 0 (.cut .t 662
    (unpack 100 0x0) (.cut .c 0 (unpack 100 0x000002f7001375acefa00136592191c0000029b80430001f4e01000029f811000002a081d09001f65929000002a183509) (unpack 100
    0x0000002975a8d001f002975a0002975a8d150e0100002db82e000002dd80001e400002d78ed00136592190100002d685e000002e084050100002e58b00002e6800100002e08bd2209001f6590100002db83809))) (.cut .t 732 (.cut .t 651 (unpack 100 0x0) (.cut .c 0 (unpack 100
    0x000001f701a8eb000028d8001a49001e0100002908e92b000002918040011659002b659f000029781909) (unpack 100
    0x00001d01e0100002ce811000002cf800001f4e700002c98110d00001f4d01e0100002d0814000002d180001f01e0100002cb811000002cc81d0d41090001f51a7d001f51a051a4dde0100002d380001e0100002ce8e00002cf8180d3f090100002c88c4000002d5840011659002b6590100002ce81909))) (unpack 100 0x0)))) (.cut .b 0 (.cut .t 616 (.cut .s 0 (.cut .c 0
    (unpack 100 0x0001f6030100002308b0000231815092192100000233805000d7001d75a01000023381600000235850100002358b9019320000023683e09) (.cut .s 0 (unpack 100 0x030100002658b0000266800001f4e700002618110d030100002658b000026680001d701a800002628120d2b090001f01d7e01a01000026680001f01e0100002638110a160d31090100002608)
    (unpack 100 0x0001f600001f01d7e0100002608140000026180001e01000025d8e000025e8180d3c0921901000025b852000002648))) (.cut .c 0 (unpack 100 0x00001f75a0017659001000022a8b91c0000022b804301000022d8b9219110000022e81d09) (unpack 100
    0x0000100002578b0000258800001f4e01aa00002558140d0017659001f731a010000259800100002568bd1f090100002538610000025b804000001f4d7e01000025c8140000025d800025701a800002598120d36092190100002578480000025e85409))) (unpack 100 0x0)) (.cut .t 718 (.cut .s 0 (.cut .t 642 (unpack 100 0x0) (.cut .c 0 (unpack 100
    0x0001f60002970100002848f0000285819092192500000287800001f01e01000028881100000289800100002898b9001f01e01000028b811093f0000028c84b09) (.cut .s 0 (unpack 100
    0x00001d4f31a031a4d031a01d7e0100002c9823000002cb80001f01e01aa00002c68140d00001d4f01d01e01a0100002ca81a000002cc800100002c68bd33090001d4e0100002cd800100002c88bd1e090100002c48) (unpack 100 0x0001f60001f01d01e01a0100002c4817000002c68000013731a8eb00002c08150d3c092190100002be852000002c88)))) (.cut .t 705 (.cut .t
    633 (unpack 100 0x0) (.cut .c 0 (unpack 100 0x00001e4000027a80017659001000027c8b9220000027d804001d730001f4e7a01000027e81400000280824092192c0000028183809) (unpack 100
    0x00001f01d01e0100002b8814000002b980301a400002b48ed0017659002570100002bb800100002b68bd1c090100002b2861000002bc84030100002be8b00002bf80031a400002b98ed25092190100002b783709))) (unpack 100 0x0))) (unpack 100 0x0))))) (unpack 100 0x0))) (unpack 100 0x0)))))), ?_⟩
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_25 : Covered 5 13 ⟨⟨4,4⟩,⟨5,7⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨511,638⟩,⟨198,951⟩⟩ := by
  refine ⟨(.cut .c 0 (unpack 100 0x01100001308) (.cut .t 694 (.cut .s 0 (.cut .t 315 (unpack 100 0x1) (.cut .b 0 (unpack 100 0x0110000156801100001618b9) (.cut .s 0 (.cut .t 523 (unpack 100 0x0) (.cut .s 0 (.cut .b 0 (.cut .t 598 (.cut .s 0 (.cut .c 0 (unpack 100
    0x00000d6500100002228b00002238150950100002238b90100002208350000022480013700296001165901000022481600000227800136592d0972000002288) (unpack 100 0x000d600011701000025080001f01e01000024d8110a160d29000002518350900011701000025080001000024d8baed1f0000025182b090029600116590013659130901000024b8)) (.cut .c 0 (unpack
    100 0x00000d600256590100002198160000021b8001360013701000021d8f916093c0000021e80001000021e8001d659219150000022182109) (unpack 100
    0x0000d60025659001360001f4d001f01d7e001f75a0100002498050100002468b00002478150d3a09430901000024285d0000024b800001d01d01f01d01e01a01000024a81d0000024c80351a400002488ed001d65921901000024684d0000024f85909))) (unpack 100 0x0)) (.cut .t 614 (unpack 100 0x0) (.cut .s 0 (.cut .c 0 (unpack 100
    0x0000d6000d7001e0100002718e000027281c09000d70100002728f93600000273800029600116590013659130000027881f09) (unpack 100 0x0000d6001d70001f4d7a001d7001f01d7aee0100002ae80000d70100002a98f00002aa8190d4509001d70100002af8050100002aa8baed1f090100002a787b000002b0800296001165900136590100002ab81d09)) (.cut .c 0 (unpack
    100 0x0000d60025659001360017701000026a8f91609260000026b800000d701000026b8f000026c8001d659219230000027082f09) (unpack 100
    0x0000d6002565900136001f01d01e0100002a68001a4d1a09230901000029b83d000002a78000001f4d01a001f01d0001f4d7a100e0100002a6828000002a8800011701a0011701a8e12000002a381e0d001d6592190100002a186a000002ad87609))))) (.cut .b 0 (.cut .s 0 (.cut .t 582 (.cut .c 0 (unpack 100
    0x040001f01e0100002138110000021481d09200100002158b9e93200000216800001f01e31a010000216814000002188419219260000021983209) (unpack 100 0x0400011701000023e8f000023f8001000023b8bd2609250100002408001000023e8bd18091d0901000023985600000241803002975a01000024281200000244800001175a800002408120d41921901000023e84409))
    (unpack 100 0x0)) (.cut .t 574 (.cut .c 0 (unpack 100 0x0110000210801100002128b9) (.cut .s 0 (unpack 100 0x0001000023a8b000023b800001f4e01aa00002388140d00013701000023b8f000023c800100002388bd2609001f01d01e31a01000023c8000100002388b00002398150d30090100002368) (unpack 100
    0x0050100002358b0000236800001f4e700002328110d00001f4d001f01d7e01a01000023681d0000023880000d7001d75a01afa120d3f092001f01d01e010000239800100002368bd210926090100002318a10000023a8))) (unpack 100 0x0))) (.cut .s 0 (.cut .t 672 (.cut .t 604 (unpack 100 0x0) (.cut .c 0 (unpack 100
    0x04001a492001f01e010000260811091609210000026180000100002628b000026384192191b0000026682709) (unpack 100 0x040001370100002968f000029780301a400002928ed29092001f01d01e002975a01000029980000d70100002958f00002968190d38093d090100002908790000029b80000d701000029c8f000029d80002f7500002988fd41921901000029783a09)))
    (unpack 100 0x0)) (.cut .t 661 (.cut .t 595 (unpack 100 0x0) (.cut .c 0 (unpack 100 0x000001f4e700002548000100002558b000025681509201949300000025880030100002598b000025a80001f731a0100002598120000025b81e09001f01e0001f4e7a01000025b81a09550000025d86109) (.cut .s 0 (unpack 100
    0x030100002918b00002928051000028e8bd00001f4d001f01d7e31a01000029181d000002938051000028e8bd36090025701a010000293800017701000028f8f00002908190d2f0901000028d8) (unpack 100
    0x00301a0100002898e000028b800100002868bd0501000028d8b000028e800100002888bd2209200001e01000028b8e000028c8180d1d09220901000028587b000002908)))) (unpack 100 0x0)))))) (.cut .t 649 (.cut .t 497 (unpack 100 0x1) (.cut .s 0 (.cut .b 0 (.cut .t 565 (.cut .s 0 (.cut .c 0 (unpack 100 0x011000020b8) (unpack 100
    0x000d60500001d4f7eaa01000022e80001f01e01aaadd260a2b090013600001d4f001d01f7e01000023180001f01e01000022e8110000022f81d0d3b0000023284709500900001d4f001d01f7e01a01000023180501a01000022e8e00002308180d39000002338219002b6594f0901000022b8)) (unpack 100
    0x00001360110000227801100002248bd18090001f70100002288f00002298011a4d001d65926091100002228550000022a840001d01f01e01000022b8140000022c800100002288bd2d09200176598901000022684609ab0000022e801100002058bd)) (unpack 100 0x0)) (.cut .t 578 (unpack 100 0x0) (.cut .s 0 (.cut .c 0 (unpack 100
    0x00000d60198000024d800136001000024f8b9120928000002508000100002508219002b659150000025382109) (unpack 100 0x0000d600013700001d4f01daeda01000028181e000002838001000027e8bd37090013600100002858001a4d11091a0901000027d868000002868030100002868b0000287800013701a800002838120d219002b65901000028183f09)) (.cut .c 0
    (unpack 100 0x00013603002975a8ab95002570100002458f00002468001d6592009360000024780400100002488b92001765989180000024a82409) (.cut .s 0 (unpack 100 0x040001d01e01000027d8110000027e80001f01e0100002788110000027981d0d3e092001765989010000276857000002808) (unpack 100
    0x00013600001f4d001f01d7e001775a01000027682100000278800100002738bd3a09000100002788b000027980001170100002758fa120d001d65932090100002718830000027b8)))))) (.cut .b 0 (unpack 100 0x01100002268) (.cut .t 629 (.cut .s 0 (.cut .t 570 (unpack 100 0x0) (.cut .c 0 (unpack 100
    0x0001000023b8219001949140000023e8050001f4e01000023f81100000240850100002408b9001f659310000024183d09) (.cut .s 0 (unpack 100 0x0000d701a01000027181200000273801d3001f01d01e000d75a01000027281b0000027480001f01e0001f4e7a100000027081c0d4709001f65901000026e8) (unpack 100
    0x000001f4d001f01d7e01000026d81a0000026e803100002698bd2190010000270800011701000026c8f000026d8190d00001f4d7e01000027080001f01e01000026d8110000026e81d0d350961090100002688a5000002718)))) (.cut .t 621 (.cut .t 562 (unpack 100 0x0) (.cut .c 0 (unpack 100
    0x01000d6001d659c9f0000236800001f01e01a010000236814000002388000100002378b0000238815092419493f0000023b84b09) (unpack 100
    0x000001f4e001f01e7d01000026381a00000264800002b75a800002608120d419000d6001d659c901000025e857000002688030100002688b0000269805100002658bd030100002688b000026980351a400002668ed250924194901000026485b09))) (unpack 100 0x0))) (unpack 100 0x0))))) (unpack 100 0x0))))) (.cut .t 611 (.cut .b 0 (unpack 100
    0x011000014b8) (.cut .t 454 (unpack 100 0x1) (.cut .s 0 (.cut .s 0 (.cut .b 0 (unpack 100 0x01100002188) (.cut .t 547 (unpack 100 0x1) (.cut .s 0 (.cut .c 0 (unpack 100 0x011000022e801100002338b9) (.cut .s 0 (unpack 100
    0x00001f4e001f01e7d002b75a01000025e8210000026080001f01e7000025c8110d0001000025f8b000026080001f01e01aa000025d8140d2d09000001d4f7e001e4d01000026081a0000026180001e01000025d8e000025e8180d00001f4e7d01000026280002b701000025e8fa120d2a09700901000025b8) (unpack 100
    0x000116000001d4f7e001f01e7d01a01000025b8200000025d800100002588bd390920013659890100002568560000025e8))) (unpack 100 0x040025659000100002548b000025580001170100002508f00002518190d219350901000024e84b000002568000296000d65943010000259800100002568bd18091d090100002518370000025a8430901100002278011000022b8b9180d))))
    (unpack 100 0x0101100002498b91011000021d8b9ed01002f6001f01e01d01000024d801100002498bd21092a091100002468390000024e8001000024e8011000024b8bd001f659000d621989010000249833090110000220801100002248b9180d98091100002168c4000002518011000020a8bc)) (unpack 100 0x10110000240801100001fd8bc1809)))) (unpack 100 0x0)))
    (unpack 100 0x0))), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_26 : Covered 5 13 ⟨⟨4,4⟩,⟨5,7⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨426,638⟩,⟨198,951⟩⟩ :=
  bisect .s 510 node_13_24 node_13_25

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_27 : Covered 5 13 ⟨⟨4,4⟩,⟨5,7⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨426,638⟩,⟨81,197⟩⟩ := by
  refine ⟨(unpack 100 0x1), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_28 : Covered 5 13 ⟨⟨4,4⟩,⟨5,7⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨426,638⟩,⟨81,951⟩⟩ :=
  bisect .t 197 node_13_27 branch_13_26

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_29 : Covered 5 13 ⟨⟨4,4⟩,⟨5,7⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨426,638⟩,⟨952,3776⟩⟩ := by
  refine ⟨(unpack 100 0x0), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_30 : Covered 5 13 ⟨⟨4,4⟩,⟨5,7⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨426,638⟩,⟨81,3776⟩⟩ :=
  bisect .t 951 branch_13_28 node_13_29

set_option maxHeartbeats 600000 in
private theorem branch_13_31 : Covered 5 13 ⟨⟨4,4⟩,⟨5,7⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨319,638⟩,⟨81,3776⟩⟩ :=
  bisect .s 425 branch_13_23 branch_13_30

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_32 : Covered 5 13 ⟨⟨4,4⟩,⟨4,4⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨319,638⟩,⟨81,3776⟩⟩ := by
  refine ⟨(unpack 100 0x0110000079801100000868b9), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_33 : Covered 5 13 ⟨⟨4,4⟩,⟨4,7⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨319,638⟩,⟨81,3776⟩⟩ :=
  bisect .b 4 node_13_32 branch_13_31

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_34 : Covered 5 13 ⟨⟨4,4⟩,⟨4,7⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨639,0⟩,⟨81,3776⟩⟩ := by
  refine ⟨(unpack 100 0x011000017e801100002218b901100000668011000006e8b9180c), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_35 : Covered 5 13 ⟨⟨4,4⟩,⟨4,7⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨319,0⟩,⟨81,3776⟩⟩ :=
  bisect .s 638 branch_13_33 node_13_34

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_36 : Covered 5 13 ⟨⟨4,4⟩,⟨4,7⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨319,0⟩,⟨23,80⟩⟩ := by
  refine ⟨(unpack 100 0x1), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_37 : Covered 5 13 ⟨⟨4,4⟩,⟨4,7⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨319,0⟩,⟨23,3776⟩⟩ :=
  bisect .t 80 node_13_36 branch_13_35

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_38 : Covered 5 13 ⟨⟨4,4⟩,⟨4,7⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨319,0⟩,⟨3777,0⟩⟩ := by
  refine ⟨(unpack 100 0x0), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_39 : Covered 5 13 ⟨⟨4,4⟩,⟨4,7⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨319,0⟩,⟨23,0⟩⟩ :=
  bisect .t 3776 branch_13_37 node_13_38

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_40 : Covered 5 13 ⟨⟨4,4⟩,⟨4,7⟩,⟨2,2⟩,⟨2,0⟩,⟨2,0⟩,⟨319,0⟩,⟨23,0⟩⟩ := by
  refine ⟨(unpack 100 0x01100000288), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_41 : Covered 5 13 ⟨⟨4,4⟩,⟨4,7⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨319,0⟩,⟨23,0⟩⟩ :=
  bisect .c 2 node_13_40 branch_13_39

set_option maxHeartbeats 600000 in
private theorem branch_13_42 : Covered 5 13 ⟨⟨4,4⟩,⟨4,7⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨159,0⟩,⟨23,0⟩⟩ :=
  bisect .s 318 branch_13_16 branch_13_41

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_43 : Covered 5 13 ⟨⟨4,4⟩,⟨4,7⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨159,0⟩,⟨11,22⟩⟩ := by
  refine ⟨(unpack 100 0x1), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_44 : Covered 5 13 ⟨⟨4,4⟩,⟨4,7⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨159,0⟩,⟨11,0⟩⟩ :=
  bisect .t 22 node_13_43 branch_13_42

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_45 : Covered 5 13 ⟨⟨5,5⟩,⟨4,7⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨159,0⟩,⟨11,0⟩⟩ := by
  refine ⟨(unpack 100 0x0), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_46 : Covered 5 13 ⟨⟨4,5⟩,⟨4,7⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨159,0⟩,⟨11,0⟩⟩ :=
  bisect .a 4 branch_13_44 node_13_45

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_47 : Covered 5 13 ⟨⟨4,5⟩,⟨4,7⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨79,158⟩,⟨11,0⟩⟩ := by
  refine ⟨(.cut .a 0 (.cut .t 0 (unpack 100 0x1) (.cut .s 0 (.cut .c 0 (unpack 100 0x01100000438) (.cut .t 0 (unpack 100 0x1) (.cut .s 0 (.cut .t 0 (unpack 100 0x0) (.cut .b 0 (.cut .s 0 (.cut .t 0 (unpack 100 0x0) (.cut .s 0 (unpack 100 0x0000677000d75a010001d11801e010001d0b801e01000166983000001d138219000d659460d01a)
    (unpack 100 0x0000017701000077e801e0100006fe81c0000077f80501a4e010000a9180001f400009958ee01000099482b095700000a938000002575a8e010000d5e80310000bce8be010000bcd82c00000d60838099f0d01a))) (unpack 100
    0x004001f01000032f801e01000031981b0920000003308000001f400003b18ee0100003b081b000003d082709570d01a020011659419bd01a110901a)) (unpack 100 0x0))) (.cut .t 0 (unpack 100 0x0) (.cut .b 0 (.cut .s 0 (.cut .t 0 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x00000001f400002618ee01000026081b0000026d800010000285801e010000278818000002868240921952000002bf85e0d01a) (.cut .t 0 (unpack 100 0x0) (.cut .s 0 (.cut .c 0 (unpack 100 0x00000d701000020a801e01000020381c0000020b800001f400002378ee01000023681b0947000002408) (.cut .t 0 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x00001e01f0100070f980001f400070b38ee0100070b280310003c528be010003c51842000070fa84e0d01a01a) (.cut .t 14039 (.cut .t 4134 (unpack 100 0x0) (.cut .c 0 (unpack 100 0x003001175a8e01000125c80000d7500010278fe260000125e8) (.cut .t 8985 (unpack 100 0x0) (.cut .d 0 (unpack 100
    0x0000d70100026e6801d0100026e0800100026958bd010002694801d36000026e78) (unpack 100 0x001170100036d680001770100036c98f00036ca8190d0002b70100036c68f00036c7800100036ba8bd260e0100036b9800011701000363380003b7500036258fe200000363482c0d010003624800010002f92800067750002f878fe1c00002f938280d010002f868))))) (unpack
    100 0x0))))) (.cut .c 0 (unpack 100 0x0000100001d2801e0100001cd818000001d3800136592b000001fb8) (.cut .t 7736 (unpack 100
    0x0001d01e010000d0880310000d008bd010000cff80002f7000d75a002f7000d75ace1a00000c958260d010000c9380006b7010000bec801d010000be580001f40000b8b8ed2c00000bed8380e010000b8a8050100008da8050100008538b00008548150e24000008db8300dd600000d09800136590100007dd8) (unpack 100 0x0))))))) (.cut .t 2438 (.cut .t 336 (unpack 100
    0x0) (.cut .s 0 (.cut .c 0 (unpack 100 0x00001f010000195805100001918be010000190825000001968000d659380000019e800000100001ad8be0100001ac818000001b1821927000001bc83309) (.cut .s 0 (unpack 100
    0x0000100008658bd01000086480000d731a800008388120d01000083680000d70100007f1801d0100007ee801d1f000007f282b0e0100007c68710000086880002970100006718001000062b8be1c000006728280d2190100005eb8) (unpack 100
    0x0000001175a8d01000063f801d010000626800049731a0049731a8d0100005ff801d1f0000060182b0e0100005e885b00000641800001a4e700005198110d000d6590100004c688d000006d68))) (.cut .c 0 (unpack 100
    0x000000100001538b00001548150e1a00000156800116592d00000168800301000016e8001000016c8be01000016b8220000016f800001f400001818ee01000018081b094d0000018585909) (.cut .s 0 (.cut .t 1374 (.cut .t 934 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x00001d4e7f01000055d8001a4d01000055b800100005498bd01000054880000d701a000d7001f4abd01000052d8031000051c8bd2c0000052f8380e01000051b80001e01000045d8e000047e8180d) (unpack 100
    0x0001000046f805100004638bd010000462805010000450800100004458bd18000004518240e010000444854000004708000001170100003bb8fa120e17000003d38230d))) (unpack 100 0x0)) (unpack 100
    0x00301a01d0100003a180001f400003998ed01000039880001000038d8000117500003868fd1c0000038e8280e010000385861000003a3800001a4e700003368110d0011659010000316893000004358))))) (unpack 100 0x0))) (unpack 100 0x0)))))) (.cut .c 0 (unpack 100 0x01100000378) (.cut .t 0 (unpack 100 0x1) (.cut .s 0 (.cut .t 0 (unpack 100
    0x1) (.cut .b 0 (.cut .s 0 (.cut .t 855 (.cut .t 266 (unpack 100 0x0) (.cut .s 0 (.cut .c 0 (unpack 100 0x020001e0100001368e000013881809419200000013e80000d6001d701000014b800100001498be010000148826092f0000014c83b09) (.cut .s 0 (unpack 100
    0x000d6001d0100003568051000034f8bd01000034e8000001f4000033f8ed110000034681d0e01000033e8030100002fa80001d7500002ee8fe0100002ed826000002fb8320d86090100002c88) (unpack 100
    0x020002f70100002e2801d0100002dd80001f01d0100002d6800100002d18bd1e000002d782a0e0100002d0854000002e380001e0100002938e000029d8180d7c0941901000026688e000002fd8))) (.cut .c 0 (unpack 100
    0x00001000010d8000137001175acafe1c0000010e8000001f4a7e01000010e8140a19092194800000116800001f01000012080000d75a8e01000011e822000001218301000012480001f4a7e01000012281e09500000012585c09) (.cut .s 0 (.cut .t 636 (.cut .t 555 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x301000027b80001f400002788ed01000027780000d701000027280001f4000026f8ed1f0000027382b0e01000026e805010000246801e010000240818000002478240d) (unpack 100
    0x00017701000026a80001e01f700002678110d010000266800001f4d01000026280002b75000025f8fd220000026382e0e01000025e86a0000026b80001f01000023880001f0100002318ea110e230000023982f0d))) (unpack 100 0x0)) (.cut .t 574 (.cut .t 488 (unpack 100 0x0) (.cut .s 0 (unpack 100 0x2) (.cut .s 0 (unpack 100
    0x0001d70100002248000177500002218fd01a0001d4000021e8ee01000021b83d000002258000001f7500001f88fe0100001f781c000001fd8280d) (unpack 100 0x000001f4a7d010000215800001d4f010000212803100002108bd1e0a230e01000020f8450000021880001f0100001f280001170100001ed8f00001ee8190e2b000001f38370d)))) (unpack 100 0x0))))))
    (unpack 100 0x0)) (.cut .t 515 (.cut .t 222 (unpack 100 0x0) (.cut .s 0 (.cut .c 0 (unpack 100 0x04030100000f78b00000f881509001e0100000fe8e92a0000010080005001f4a7e0100001038140000010580013659270000010883309) (.cut .s 0 (unpack 100
    0x00031a4d0100001f580001d400001f38ee0100001f082b000001f88000001170100001d18fa120e17000001d68230d00136590100001ce8) (unpack 100
    0x04050100001cb8001a4d00100001c8801dee0100001c682b000001cc8000100001af80001f400001ad8ee0100001ac825000001b08310d6c09001d01f0100001e5803100001e38bd01a0001d400001e08ee0100001de800000137500001c28fe0100001c181c000001c68280d67090100001a18e6000001e68))) (.cut .c 0 (unpack 100
    0x04219001e0100000e58e914000000e6800001e0100000e88e00000e980001f01a001a4e0100000ea817000000ec82309000117001d75ace0100000ee819095c000000f086809) (.cut .s 0 (.cut .t 431 (.cut .t 383 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x001d01f01a01d0100001ad80001d400001ab8ee0100001a9800000117500001938fe01000019281c0a210d) (unpack 100
    0x0301000019b80001775a8d01a00051a4d700001988110e0100001968370000019c800000100001818baee110000018581d0d0000100001a08bd0001d01f01aaa01d100e01000019d82c000001a18000100001898001a4e01000018781b0000018a8270d6309))) (unpack 100 0x0)) (unpack 100
    0x042190001000018e8bd00001d4f01000018d8110000018e8001000018c8bd2a0e01000018b80001000017a801e0100001788180a1d0d6709010000168879000001908))))) (unpack 100 0x0))) (unpack 100 0x0))) (.cut .t 0 (unpack 100 0x1) (.cut .b 0 (.cut .s 0 (.cut .t 370 (.cut .t 189 (unpack 100 0x0) (.cut .s 0 (.cut .c 0 (unpack 100
    0x00001e0100000cd8e00000ce821900116000d731a000d731a8e0100000d181c09250944000000d380050100000d58b00000d68000d659001f01a001a4e0100000da8170937000000dc84309) (.cut .s 0 (unpack 100
    0x00010000160800100001608bd0001d01f01aa0000160801d170e01000015e83d00000161800031a4e700001508110d000d659000d7001375a01d01a0001d4a7e01000016e80001a01e01000015e8110000016081d0d460901000014d8) (unpack 100
    0x00050011701a8000014a8120d001a01d7e01000014882a0000014b80001d701000013c8001a4e150000013d8210d21900116000100001588bd0001a40000158801d110e010000156800001a4e0100001478110000014981d0d4e0957090100001398c3000001598))) (.cut .c 0 (unpack 100
    0x0001160301a301a4e001775a110a1609001a4197928000000c38020001f31a031a4e0100000c6817000000c882309301a301a4e0100000c98140940000000cb84c09) (.cut .s 0 (unpack 100
    0x020031a031a4d01a0051a051a4daade0100001388260000013c80501000012d8b000012e8150d4b0900017700100001438b00001448190d001a03100001428bd110e010000141800001f4e0100001358110a160d57090100001288b5000001458) (.cut .t 304 (.cut .t 278 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x0301000012b830001375a8000012b8120d3001d01d01f001375a110000012b801d200e01000012984f0000012c8000177000d75a01e01000011e819000001208250d419) (unpack 100 0x001160001d010000128800501a4d700001288110e01000012682d0000012980001d701a001d7001f4abe01000011c81f0000011e82b0d6809))) (unpack 100 0x0)))))) (unpack 100
    0x0)) (.cut .t 290 (.cut .s 0 (.cut .t 174 (unpack 100 0x0) (.cut .c 0 (unpack 100 0x0000d600100000b08b92190013630100000b48b912092b000000b5800000d70100000b68f00000b78219000d60017659c92a000000bd83609) (.cut .s 0 (unpack 100
    0x0301a301a4d001175a30001175a0001175a8d120000011581e0e01000011383d00000116800011701000010a800117301a4000010a8120e250000010b8310d219000d60017659c90100001088) (unpack 100
    0x0000d600017700001f4d7eaa01000010581b0000010780001f000d75a0000d75a8e0100000fc81f000000fe82b0d560921900136001a0001f4a7d01e01000010e80001e0100001058e00001068180d36093f090100000f98af000001108)))) (.cut .t 257 (.cut .t 164 (unpack 100 0x0) (.cut .c 0 (unpack 100
    0x000100000a580013659001a494219491e000000a880030100000a88ba0001f01e0100000ab811000000ac81d090501a0100000ab8e00000ad80191b094e000000ae85a09) (.cut .s 0 (.cut .t 238 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x0001f000d75a0000d75a8d0000d75a01dbe01a0100000fb82f000000fe80031a031a4e0100000f3814000000f58200d0001f01d7e010000100800100000f88bd2109) (unpack 100
    0x0301a3001f4a7d3001d01f7a01dde0100000f6826000000f880001d7500000ef8fd0001f001775a0001775a8d0001775a01dbe01a0100000f982f000000fc800501a4e0100000f1811000000f381d0d5c09))) (unpack 100
    0x000301a4e301a301a4ead0100000eb81d000000ed80001f01e01aa00000e68140d00136590001170100000ef8f00000f0800100000e88bd26094219490100000e4882000000f58)))) (unpack 100 0x0))) (unpack 100 0x0))) (.cut .s 0 (unpack 100 0x0) (.cut .t 0 (unpack 100 0x0) (.cut .s 0 (unpack 100 0x0) (.cut .t 0 (unpack 100 0x0) (.cut .c
    0 (.cut .s 0 (unpack 100 0x00000100023dc80001d75a8e0100023da8001000207e8be2c000023dd8001000606f801e01000606380310004b158be010004b1482f09010001db88750000607080001e01000e07d801e0100086c681b0000e0c0801901a2d0901ab50c) (unpack 100
    0x0000001e4f010000db880000d7010000d398fa120e2700000db98001365903002575a0100011c380001f400010ee8ee0100010ed82c000011c583809421949010000cc4886000019688920c)) (unpack 100 0x0))))))))))))) (unpack 100 0x0)), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_48 : Covered 5 13 ⟨⟨4,5⟩,⟨4,7⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨79,0⟩,⟨11,0⟩⟩ :=
  bisect .s 158 node_13_47 branch_13_46

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_49 : Covered 5 13 ⟨⟨4,5⟩,⟨4,7⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨79,0⟩,⟨5,10⟩⟩ := by
  refine ⟨(unpack 100 0x1), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_50 : Covered 5 13 ⟨⟨4,5⟩,⟨4,7⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨79,0⟩,⟨5,0⟩⟩ :=
  bisect .t 10 node_13_49 branch_13_48

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_51 : Covered 5 13 ⟨⟨4,5⟩,⟨4,7⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨39,78⟩,⟨5,0⟩⟩ := by
  refine ⟨(.cut .t 0 (unpack 100 0x1) (.cut .s 0 (.cut .a 0 (.cut .t 0 (unpack 100 0x1) (.cut .s 0 (.cut .c 0 (.cut .t 506 (.cut .t 81 (unpack 100 0x0) (.cut .s 0 (.cut .b 0 (unpack 100 0x00013701a01e01000005e8150000006080001f0100000688001a4e01000006681e0000006982a09000000d75a8e01000006a8150000006d82109) (.cut .s 0
    (unpack 100 0x001f01e0100001f9800100001d18be00100001c5800100001a58be180c0100001a48000100001288001000011b8be18000001298240c01000011a8) (.cut .s 0 (unpack 100 0x0000100001938be030100001888b00001898000137500001718fe260c01000017080003100001038bee000010e8180c010000102868000001b08) (unpack 100
    0x0000100001248be01000012380001d701000011d80000d7500001118fe200000011e82c0c01000011080005100000d08bee00000d68180c0100000cf878000001318)))) (.cut .b 0 (unpack 100 0x00001f01000005380001f01a700000538110e230a031a01e010000056811093d000000588219) (unpack 100
    0x00001f0100000d3801e0100000ce80000100000c58bee00000c98180c0100000c480001e400000a38ec0100000a085b000000d48001e0100000e880000100000dd8bee00000e38180c0100000dc8000100000b380001f400000b08ee1b000000b48270c0100000af86909d4000000f08219)))) (unpack 100 0x0)) (unpack 100 0x0)) (.cut .c 0 (.cut .t 200 (.cut .t 63
    (unpack 100 0x0) (.cut .s 0 (.cut .b 0 (unpack 100 0x000100000488001f01a001a4e01000004881709260000004a800001000004d8b000004e8000d6591c0000005182809) (.cut .s 0 (unpack 100 0x000100000b58000177500000b18fe0100000b080000100000aa8bee00000ae8180c0100000a984c000000b6800001000008e8bee00000908180c000d65901000008b8)
    (unpack 100 0x00301000009980001f4a7e010000097800000137500000928fe120a170c0100000918430000009a80001f01000007e8001a4e140000007f8200c001e01000009d80301000009980001f4a7e140000009a8200c0100000978000117010000082801e01000008081c000000838280c680901000007b8e9000000a08))) (.cut .b 0 (unpack 100
    0x0001a001e0100000418e9140000004280050100000428b00000438419180000004682409) (.cut .s 0 (unpack 100 0x00301000008380001f4a7e01a0001e400000808ec01000007e8310000008480031a031a4ea000006f8140c41901000006d8620000008c8) (unpack 100
    0x00001f01a01e010000078800001f4e700000768110c0100000758330000007a8000011701a8eb00000688150c001e01000007e80301000007c8001a4e110a160c01000007a80001e01000006b8e000006d8180c4e090100000668b4000000808))))) (unpack 100 0x0)) (unpack 100 0x0)))) (unpack 100 0x0)) (.cut .a 0 (.cut .t 0 (unpack 100 0x1) (.cut .s 0
    (.cut .c 0 (.cut .t 119 (.cut .t 52 (unpack 100 0x1) (.cut .s 0 (.cut .b 0 (unpack 100 0x020001f01e01000003b8110000003c81d09419250000003d8020001f4e01000003f81109160000004082209) (unpack 100
    0x020001e01000006880001f01e7aac0100000668240000006980001f01e01000005b8110000005c81d0c51094190100000568630000006b82001e010000076800013701a00137001f4abe150a1a0c01000007280001e0100000658e00000668180c520901000006086109)) (.cut .b 0 (unpack 100 0x0110000037801100000388b9) (.cut .s 0 (unpack 100
    0x000001f4e01000005c80351a351a4eaadc01000005982a0000005d80001f01e01aa00000528140c00013701a00137001f4abe01a0001e4a7c01000005d82b0000006080501a5001f4a7e010000053817000000558230c5e09000d6590100000508c1000000618) (.cut .t 92 (.cut .s 0 (unpack 100
    0x001f01e01000005b800001f4e700000598110c01000005880001f01e700000518110c0100000508) (unpack 100 0x0000117010000055800117501a501a4ea00000558180c01000005383500000056800011731a8000004d8120c001e01000005880001f31a031a4ed00000588170c010000056803000d75a3000d75a8e01000004e81c000000508280c5f0901000004b8c4000000598))
    (unpack 100 0x0)))))) (unpack 100 0x0)) (unpack 100 0x0)) (.cut .c 0 (.cut .t 85 (.cut .t 45 (unpack 100 0x1) (.cut .s 0 (.cut .b 0 (unpack 100 0x0110000032801100000358b9) (unpack 100
    0x000011701000004c8001a4c01000004a81f0000004d821901100000458219ec0001c01000004d8e000004e841900100000468419ec2b09010000044877000000508003000d75a8c01000004e81500000050801c000d6590001a4c01000005280301000004b8b000004c8150c2a0901000004886309)) (unpack 100
    0x0110000047800110000048801100000488b9001100000418b9ec0001f01e01a01c1100000488170000004a8001f01e01a01a00001f4e7aac010000048823090110000043801100000438b9180c660911000004089c0000004b8a809011000002e801100000308b9180c))) (unpack 100 0x0)) (unpack 100 0x0)))) (unpack 100 0x0)))), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_52 : Covered 5 13 ⟨⟨4,5⟩,⟨4,7⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨39,0⟩,⟨5,0⟩⟩ :=
  bisect .s 78 node_13_51 branch_13_50

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_53 : Covered 5 13 ⟨⟨3,3⟩,⟨4,7⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨39,0⟩,⟨5,0⟩⟩ := by
  refine ⟨(unpack 100 0x0110000008801100000098b9), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_54 : Covered 5 13 ⟨⟨3,5⟩,⟨4,7⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨39,0⟩,⟨5,0⟩⟩ :=
  bisect .a 3 node_13_53 branch_13_52

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_55 : Covered 5 13 ⟨⟨3,5⟩,⟨4,7⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨19,38⟩,⟨5,0⟩⟩ := by
  refine ⟨(.cut .a 0 (unpack 100 0x011000000b8011000000d8b9) (.cut .s 0 (unpack 100 0x0) (.cut .t 0 (unpack 100 0x1) (.cut .s 0 (unpack 100 0x000000100003ca801e0100003c8801e0100002f1825000003cb8310c0000100020e38be01a01a01a01a1a0c1f0901a01901a019650d11a6d0b) (.cut .a 0 (.cut .t 0 (unpack 100 0x1) (.cut .c 0 (.cut .s 0
    (unpack 100 0x00000357010002aac8f0002aad8190e01a01a01a270c01a01a019000001f400000aa8ee0100000a981b000000b080000d70100000d280001f400000c98ee0100000c8829000000d383509600c01a0042194000016f8ec01a140901a) (.cut .t 0 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x00001000153d8beec01a01a01a00001f4e01000036f803100002ec8be0100002eb828000003708340c01a01a219000001775000008d8fe01000008c81c0000009082192b0c01a) (unpack 100
    0x04001a001a4e010001a36801e0100019f880010000b568be000002b750000a418fe010000a4081c00000a4b805100006cb8be350c0100006ca80001f701a001f7001f4abe01000028b80000d7500002428fe300000028d83c0c0100002418bb0940001e0100000858e0000088818091d0c0100000768eb00001a388)))) (unpack 100 0x0))) (unpack 100 0x0)))))), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_56 : Covered 5 13 ⟨⟨3,5⟩,⟨4,7⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨19,0⟩,⟨5,0⟩⟩ :=
  bisect .s 38 node_13_55 branch_13_54

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_57 : Covered 5 13 ⟨⟨3,5⟩,⟨4,7⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨9,18⟩,⟨5,0⟩⟩ := by
  refine ⟨(.cut .s 0 (.cut .a 0 (.cut .s 0 (.cut .t 45 (.cut .t 14 (unpack 100 0x0) (.cut .s 0 (.cut .c 0 (unpack 100 0x00001f31a7c031a01c7e01000001380001f01a0001f4a7e01a130000001281f0c40000000158) (.cut .t 29 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x00001d4f01000002080531a01a700000208110d001000001e801dee36000000218)
    (unpack 100 0x000d701a000d70001e4f001e01f7d100a190c01000002b8000100000288baec0010000028801ced010000026800001d4f001d01f7c010000026800100000258bc00001f4c01000002481100000025803100000238bc2a0d550a5a0e0100000228)))) (unpack 100
    0x0001c01000001d800001c4f01000001c8001a4c170000001d8230d000001d4c7f01000001b80001a4000001b8ec240000001c80001c01f01a01cda100d440e010000019800301a4d301a01d7e100000001881c0c0100000168b10000001e800001e4c01f01c01e01000001080001f01e7aac26000000118320d))) (unpack 100 0x0)) (.cut .t 26 (.cut .t 11 (unpack 100 0x1)
    (.cut .s 0 (unpack 100 0x00001d4c7f01a001a4c0001f4a01cad00001f4d01c01fda01c01d160e00301a3001f4a7cdd100e150a010000016800001a4d001a0001f4a7dde16000000168220c010000014800001f4c01a00001f4c7aae01a001a4c01a220a270d) (unpack 100
    0x0001a001a4c001a0001f4a7cde001a0001f4a7c01e100d31a01a0001f01a0001d01f7aae01d01a190a1e0c01000001085f000000168000001f4c7e01000000d80311a4000000d8ec240000000e8300d))) (unpack 100 0x0))) (unpack 100 0x0)) (unpack 100
    0x0011000000f8000001c4f001d01c01fae01c11a011a4d11a011a4c11000000d832000000108011000000b8bd000001f4e7c001e01c7d010000010800001d01f7e01a00001f4e7aad19000000108250c11000000e850000000118011a4d62092191100000098be000000158ca09d90b)), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_58 : Covered 5 13 ⟨⟨3,5⟩,⟨4,7⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨9,0⟩,⟨5,0⟩⟩ :=
  bisect .s 18 node_13_57 branch_13_56

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_59 : Covered 5 13 ⟨⟨2,2⟩,⟨4,7⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨9,0⟩,⟨5,0⟩⟩ := by
  refine ⟨(unpack 100 0x0), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_60 : Covered 5 13 ⟨⟨2,5⟩,⟨4,7⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨9,0⟩,⟨5,0⟩⟩ :=
  bisect .a 2 node_13_59 branch_13_58

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_61 : Covered 5 13 ⟨⟨2,5⟩,⟨4,7⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨4,8⟩,⟨5,0⟩⟩ := by
  refine ⟨(.cut .a 0 (unpack 100 0x0) (.cut .s 0 (unpack 100 0x0) (.cut .s 0 (unpack 100 0x0) (.cut .a 0 (.cut .t 0 (unpack 100 0x0) (.cut .s 0 (.cut .t 0 (unpack 100 0x0) (.cut .c 0 (unpack 100
    0x03010000038803100000368bc01000003580001f01c01000002d8031000002a8bc1e0000002e82a0e01000002980001e400000288ec010000021874000000398) (.cut .t 0 (unpack 100 0x0) (.cut .t 0 (unpack 100 0x0) (.cut .b 0 (.cut .d 0 (unpack 100 0x00001f4d0100000c5801d0100000c0801d01000009082b000000c68) (.cut .t 2350 (.cut .t 411
    (unpack 100 0x0) (.cut .c 0 (unpack 100 0x0001f01e0100001b88031000019c8be1e000001b98) (.cut .t 1376 (unpack 100 0x0) (.cut .d 0 (unpack 100 0x000002b75a8d0100006ab80001f4000068f8ed01000068e82f000006ae80001f400005618ed) (unpack 100
    0x301000092d8000137500009298fd01000092880301000090f8031000090c8bd18000009108240e01000090b800000d751a8e0100008f180000d7500008d78fe26000008f38320d0100008d680000d7001175a0100006e280001f400006d38ee0100006d2830000006e483c0d))))) (unpack 100 0x0))) (unpack 100 0x000001000037e8bced01a01a170e)))))) (.cut .t 520
    (.cut .t 25 (unpack 100 0x0) (.cut .c 0 (unpack 100 0x050100000258001a4c010000023800531a4c700000208110e01a0001000001d8001000001a8be180a1d0c54000000268) (.cut .t 65 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x0301000006d80501000006b8b000006c8150e0501000006b8b000006c8001000006a8be220d01000006980351a01e7000005b8110d01000005980301a301a4d01000004a80001f400000428ed240000004c8300ea70000006e8) (.cut .t 108 (unpack 100 0x0) (.cut .d 0 (unpack 100
    0x0001f01d001175a0100000a6801d0100000a380001f01d0100000a08001000009e8bd1e000000a182a0c01000009d803010000087801d010000085818000000888240c0000d701000007f8001000007c8bc01000007b8260000008080001f4000006d8ec420dcb000000a88) (.cut .t 189 (unpack 100 0x0) (.cut .c 0 (unpack 100
    0x00001f4e010000108801e01000010080001e01f0100000f980001f400000f28ee21000000fa82d0c0100000f18590000010980001e400000c18ec) (.cut .b 0 (unpack 100 0x0501000012d80001f01a01d010000121814000001238200e000100001208b0000121800100001178be220d01000011685f0000012e8) (.cut .t 412 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x000001d4f7e0100001cf800001f4e7aad0100001cd800001a4d0100001b3811000001b681d0e00001e4f01e0100001b3814000001b48001000019d8be2d0d7c000001d08) (unpack 100
    0x0001d01f01aae01a0001d731a001d731a8e120a170d01000020480001d01f001f75a01a01d0100001e581e000001e882a0e0000117001775ace0100001e3819000001e5801e280d0100001c88)))))))))))) (unpack 100 0x0)))) (unpack 100 0x0))))), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_62 : Covered 5 13 ⟨⟨2,5⟩,⟨4,7⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨4,0⟩,⟨5,0⟩⟩ :=
  bisect .s 8 node_13_61 branch_13_60

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem accepted_5_13 : Covered 5 13 (initial 3 ⟨4,7⟩) :=
  branch_13_62

end FivePrimeRatios

open FivePrimeRatios

theorem OMA.solution : OMA.R_OeisA63880_unique_primitive_108_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
  intro s t a b c d f hs ht hrs hst ha he haB hu hc hd hf
  change value 3 a * value 5 b * value 13 c * value s d * value t f ≠ 2
  exact apply_tree (q := 5) (r := 13) (u := 3) (X := ⟨4,7⟩)
    (by decide) (by decide) hs ht hrs hst ha he ⟨haB, Or.inr hu⟩ hc hd hf (by decide)
    (by decide) accepted_5_13

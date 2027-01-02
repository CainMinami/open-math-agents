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
private theorem node_13_0 : Covered 5 13 ⟨⟨4,4⟩,⟨8,0⟩,⟨4,0⟩,⟨2,0⟩,⟨2,0⟩,⟨284,300⟩,⟨383,0⟩⟩ := by
  refine ⟨(.cut .t 0 (unpack 100 0x0) (.cut .s 0 (.cut .t 0 (unpack 100 0x0) (.cut .s 0 (unpack 100 0x0000d6001d65901afd01901a) (.cut .t 0 (unpack 100 0x0) (.cut .s 0 (.cut .c 0 (.cut .t 145624 (.cut .t 22781 (unpack 100 0x0) (.cut .s 0 (unpack 100 0x00176) (.cut .t 38413 (.cut .b 0 (unpack 100
    0x0001f01000680480001f7500068028fe010006801803010005fe78b0005fe88150e42000068058) (.cut .t 31731 (unpack 100 0x0) (.cut .d 0 (unpack 100 0x00013751a01c0100085b9801c0100085b6801c0100085a580001f4000854f8ec01000854e8000d37500083a78fc0100083a6864000085bb800013750007bf48fc) (.cut .b 0 (unpack 100
    0x0003b70100089d88000717500089d68fe0100089d582a000089d98) (unpack 100 0x00177011b75a01c01000960b800004975a0004975a8c01000960681c000096088280e0004970100096068fa0001f400096038ee220c01000960280001f0100095f0801e11000095f181d0c0100095ed80001e400095858ec0100095808000013375000936c8fe120000937081e0c01000936b8)))))
    (unpack 100 0x0)))) (unpack 100 0x0)) (unpack 100 0x0)) (.cut .c 0 (.cut .t 25844 (.cut .t 15927 (unpack 100 0x0) (.cut .s 0 (.cut .b 0 (unpack 100 0x000117003575a00117003575ace010004dc8801e01000493183100004dca8) (.cut .t 22648 (unpack 100 0x0) (.cut .d 0 (unpack 100
    0x00000d75a01c010005d5680510005d4e8bc010005d4d80001f40005d248ec010005d23800097750005c548fc010005c5386100005d5880009d7500058798fc) (unpack 100
    0x001170100064f380031a4a7e0031a4a03100064f08be140c0100064ef80004970100064e780000d75a8e19000064e88250c0100064e5800006d751a8eb00064b68150c0100064b48050100063c3801ee00063c48180c0100063c180301a301a4e010005f4581400005f478200c)))) (.cut .b 0 (unpack 100
    0x0001a0001f4a7e01000451e80301000417b8b000417c8150e30000045208) (.cut .t 22227 (.cut .t 19827 (unpack 100 0x0) (.cut .d 0 (unpack 100 0x0001c010005126801c010005120801c010005100801c01000506383500005128801c) (unpack 100
    0x001370100056d28051a4e051a01e7c0100056d0803000d75a01eb00056ca8150c0100056c880000c1700df75acef00056a68190c0100056a480001e400055f18ec0100055f08000025731a8e010005296815000052988210c))) (unpack 100 0x0))))) (unpack 100 0x0)) (unpack 100 0x0)))))) (.cut .t 0 (unpack 100 0x0) (.cut .s 0 (.cut .t 0 (unpack 100
    0x0) (.cut .s 0 (.cut .c 0 (.cut .t 17387 (.cut .t 12275 (unpack 100 0x0) (.cut .s 0 (.cut .b 0 (unpack 100 0x0001e010003895801e01000362381b000038968) (.cut .t 15888 (unpack 100 0x0) (.cut .d 0 (unpack 100 0x00007f7001775acc01000406b801c010004068800100040548bc010004053801c010003ff084a0000406d80510003e118bc)
    (unpack 100 0x0001c01f007175aee0007175a01ebc0100043e980001e400043e68ec0100043e580001a0001f4a7ed00043d08170c0100043ce803100043618bc010004360800047701000414d8f000414e8190c)))) (unpack 100 0x2))) (unpack 100 0x0)) (unpack 100 0x0)) (.cut .c 0 (.cut .t 13136 (.cut .t 8916 (unpack 100 0x0) (.cut .s 0 (.cut .t
    11021 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x0001e010002c9080001f40002b0e8ee1e00002c918) (unpack 100
    0x0001f31a7e001f31a031a4edc01a0001175000334d8fc01000334c800100033408bc01000333f8000177500033018fc01000330080008970100031cd8f00031ce8190c0301000314f8051a4c01000314d801c010003141805100031078bc01000310683f00003150801c4e0e010002feb8))) (.cut .t 10577 (unpack 100
    0x00001c4f7e001f01e7c010002950800011701a800029508120c01000294e8000177500029478fc010002946801c01000291e8000100028558b00028568150c03010002805801c0100027fd801c0100027d6825000028068031000271a8bc3e0e01000271980001370100024d48001a4e15000024d58210c) (unpack 100 0x0)))) (unpack 100 0x0)) (unpack 100 0x0)))) (.cut
    .t 0 (unpack 100 0x0) (.cut .s 0 (.cut .c 0 (.cut .t 9937 (.cut .s 0 (unpack 100 0x4) (.cut .t 8419 (.cut .t 7501 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x000117010001df9801e1200001dfa8) (unpack 100
    0x001e01c01f008375a01a00001e4f7aac0100020e080301a400020dd8ec0100020db803100020c28bc0100020c18000100020418b00020428150c03002975a001175a0001175a8c01000201080001d75000200d8fc01000200c80001f40001ff48ec010001ff38580000201380002f750001f7a8fc750e010001f798))) (unpack 100 0x0))) (unpack 100 0x0)) (unpack 100
    0x0000010057c4b8be01a01a140d190c01a01a01a41901a)) (.cut .c 0 (.cut .t 7646 (.cut .s 0 (unpack 100 0x00136) (.cut .t 7313 (.cut .t 6022 (unpack 100 0x0) (unpack 100
    0x20001e4c01f01c010001c9080001e01f01aa0001c8d8140c010001c8b801c010001c78803010001c178b0001c188150c00011701a00117001f4abc010001bf4801c010001bf0801c010001bde83900001bf680001f40001b818ec550e010001b80800000897500019d48fe1200001a5881e0c0100019d38ee09)) (unpack 100 0x0))) (unpack 100 0x0)) (.cut .t 0 (unpack 100
    0x0) (.cut .s 0 (unpack 100 0x00136) (.cut .s 0 (.cut .t 0 (unpack 100 0x0) (.cut .t 0 (unpack 100 0x0) (.cut .t 0 (unpack 100 0x00001e01000bcae8ed110c) (.cut .b 0 (.cut .c 0 (unpack 100 0x0000d701000dc5c80002b75000dc548fe01000dc53801e2d0000dc5d8) (.cut .t 145992 (.cut .t 93785 (unpack 100 0x0) (.cut .d 0
    (unpack 100 0x000010018d888bd010018d87801d010018d5880001f40018af68ed010018af5801d4200018d8b8) (.cut .t 130054 (unpack 100 0x0) (.cut .c 0 (unpack 100 0x0000d701001fc338001001fc078be1c0001fc348) (unpack 100
    0x001f000d75a0000d75a8d010023a4680001e01f005975ae0023a408180d010023a3e80001d7010023a0e80001f40023a078ed1f00023a0f82b0e010023a0680000100239a68bee00239de8180d0100239a58000001f400234c18ee11000234f881d0d0100234c08))))) (unpack 100 0x0))) (.cut .c 0 (.cut .t 161122 (.cut .t 87056 (unpack 100 0x0) (.cut .d 0
    (unpack 100 0x0000fb75a01c01001a9638001001a95c8bc01001a95b80001f4001a9398ec01001a93880000d75001a88b8fc01001a88a80001f4001a52b8ec01001a52a8000477500195118fc0100195108960001a96580001f400154118ec) (.cut .b 0 (unpack 100 0x0001e01001cad98e001cafe8) (.cut .t 149926 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x0015170100249e28000137500249a78fe20000249e38) (.cut .t 158697 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x00000fb750026bea8fe1200026c2d8) (unpack 100
    0x00717010027561801c01002755e8000177004375ac00275508160c01002754e80301002751d801c0100275198031002750b8bc01002750a82f0002751e83b0e00001e4f01002750281100027503801e200c0100274be80001f70100273858000137500273418fe200002738682c0c0100273408)))))))) (unpack 100 0x0)) (unpack 100
    0x000301a3001f4a7d01019052180000d75019051d8fd01019051c805101904d48bd0101904d3801d01019012380001f4018d18f8ed01018d18e80001f4016a1b88ed01016a1b7803100a8c6a8bd0100a8c698a1001905238ad0cb20e01a01a)))))) (unpack 100 0x2))))))))))), ?_⟩
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_1 : Covered 5 13 ⟨⟨4,4⟩,⟨8,0⟩,⟨4,0⟩,⟨2,0⟩,⟨2,0⟩,⟨301,318⟩,⟨383,0⟩⟩ := by
  refine ⟨(.cut .t 76383 (.cut .t 2859 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (.cut .s 0 (.cut .c 0 (unpack 100
    0x04000d70100019478000117500019458fc010001944801c01000193580001f0100018e88e00018e98180c00001c4f01c0100018ce801c0100018cb805100018bd8bc0100018bc838000018cf801c470e010001873803010001786801ee00017878180c01000171e8ce090100015468dd000019488) (.cut .t 18845 (unpack 100 0x0) (.cut .s 0 (.cut .t 26017 (unpack 100
    0x0) (.cut .b 0 (.cut .c 0 (unpack 100 0x00010006e1080001375a8e010006e0e800100065a28be2c00006e118) (unpack 100
    0x00010009eb580000d750009eb18fe010009eb080001e40009eae8ed010009ea980001f010009e4c801e1100009e4d81d0d010009e48800001000997a8bee000997e8180d01000997980001d010008db9800089750008d6c8fd010008d6b8000117500089938fd3a00008dc08460e0100089928e500009eb68)) (.cut .c 0 (.cut .t 41720 (.cut .t 34225 (unpack 100 0x0)
    (.cut .d 0 (unpack 100 0x0501a5001f4a7c010009122801c01000911e8001000910a8bc010009109801c0100090a580010008eb28bc010008eb185f00009124801c) (.cut .b 0 (unpack 100 0x0001e0100094a98e00094ae8) (.cut .t 40928 (unpack 100 0x0) (unpack 100
    0x000117006575acc01000a2f6800001c4f013775a0013775a8c01000a2f28220000a2f482e0e0501000a2f18ba0004775000a2ee8fe1f0c01000a2ed800031000a2d48bee000a2d88180c01000a2d38000001175000a2558fe120000a25881e0c01000a254803010009fe580010009fe18be1800009fe68240c))))) (unpack 100 0x0)) (.cut .t 52144 (unpack 100 0x0) (.cut .d
    0 (.cut .t 62358 (.cut .b 0 (unpack 100 0x00301a4d01000d4f9801d01000d4ed801d01000d43d801d2e0000d4fb8) (.cut .t 57689 (unpack 100 0x0) (.cut .c 0 (unpack 100 0x0001f01c01000e780801c01000e77e80001f4000e7758ec01000e774801c01000e7408031000e63f8bc01000e63e801c5f0000e7818) (.cut .t 60379 (unpack 100 0x0) (.cut .b
    0 (unpack 100 0x03001775a01d01000ecc680007175000ecb68fd01000ecb58001000ebdc8bd3d0000ecc88) (.cut .t 61753 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x05002b75a5002b75a8d01000f22f801d01000f21e8290000f2318031000f13a8bd) (.cut .c 0 (unpack 100
    0x0001c01000f29b8031000f2998bc01000f298801c01000f28e801c01000f25583f0000f29c8) (.cut .t 62265 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x00083731a0083731a8d01000f34c80006775000f33a8fd2d0000f34e8) (unpack 100
    0x017b700c575a01a0001f01c7aad01a0000d751a01db000f3928150c01000f390800185751a0185751a8d01000f38581c0000f3878280c0001f7001175a01a001000f37f8bc01000f37e8260000f3828051000f3748bc3f0d01000f3738))))))))))) (unpack 100 0x0)) (.cut .t 61593 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x0001d7017575a01d01000fdb680001d4000fdad8ee01000fdab80001e4000fda38ed01000fd9880001e4000fca98ed01000fc9e80001000f0a380001f75000f09a8fe1c0000f0a48280d930000fdb88) (.cut .t 69482 (unpack 100 0x0) (.cut .c 0 (.cut .t 71795 (.cut .b 0 (unpack 100 0x0000d7010010f77800043750010f6b8fe2000010f788) (unpack 100
    0x0097701a01c010011871801c01001186e800001f4c010011864800100118618bc010011860828000118658340e00011701001185f8f001186080001f7500118528fe2a0c010011851803010011813801ee00118148180c01001180680301001169a80001f4001168e8ee1b0001169b8270c01001168d8)) (unpack 100 0x0)) (.cut .t 73422 (unpack 100 0x0) (.cut .b 0
    (unpack 100 0x0000137010f75acd01001203780001d4001202b8ee01001202980001e01f01001201e801e140001201f8200d0100120108000001f40011ecf8ee1100011edd81d0d82000120398) (.cut .t 75465 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x0001d010012846800000c775a8db00128398150e01001283780014b701001282c8051001281e8be1c0001282d8280d01001281d8670001284880001e400126d88ed) (.cut .c 0 (unpack 100
    0x0009570100128e8801c0100128e5800013731a0013731a8c01a01c0100128d6822000128da82e0e000100128d38b00128d4801e180c0100128c5800013701001287e805100128708be1c0001287f8280c01001286f8aa000128e98) (.cut .t 76231 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x00031a4d0100129f080001d01f01a01a03100129e28bd1a000129e58260e0100129e18000001f400129c88ee11000129d681d0d66000129f38) (.cut .t 76317 (unpack 100 0x0) (.cut .c 0 (unpack 100
    0x000177010012a40800059750012a3e8fc010012a3d80000d701d375a01c010012a31801c010012a2e82600012a338320e00010012a2c8b0012a2d800089750012a1e8fe260c8a00012a418) (.cut .t 76344 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x000e97010012a488031a4d010012a4680001d01f51a01dd0012a3a8170e3a00012a498) (unpack 100
    0x006b7010012a5e80501a5001f4a7cda100d01a0002b701a002575a01d120a170c010012a58800001d4c0001d4c01d01cdf004975a01c01a00017701a0017701a8c120a170d01a00000e975a8db0012a4b8150c5a00012a508660e010012a488))))))))))))))))))))) (unpack 100 0x4)))) (unpack 100
    0x02001165901000334081200005c6380200116590100012e48120000154481e0d)) (.cut .s 0 (.cut .c 0 (unpack 100 0x00001d701a001d701a8c0100011e7801c0100011e0800100011b98bc0001f01c51a01c0100011ad80001f400011a68ec0100011a5831000011af801c400e01000118080001e400011038ec0100010ce89e000011e98001f659b1000012e68) (.cut .t
    15321 (.cut .t 9551 (unpack 100 0x0) (.cut .s 0 (unpack 100 0x001f6) (.cut .t 13048 (.cut .b 0 (unpack 100 0x03010002c4e801d010002c4680001f01e001d75ae0002be58180d010002be380001d010002aed801d010002ae6801d1e00002aee82a0e010002a8980001370100027708001a4e15000027718210d9b00002c4f8) (.cut .t 10792 (unpack 100
    0x0) (.cut .c 0 (unpack 100 0x000497010002ca1800001f4e7aac010002c9f801c010002c96801c010002c6680010002b7d8bc0001c010002b3b801c010002b39801c010002b3080003d750002b048fc010002b0384300002b3c801c520ea200002ca28) (.cut .t 12104 (unpack 100 0x0) (.cut .d 0 (.cut .t 12583 (.cut .b 0 (unpack 100
    0x0531a531a4d010002fc380001f40002fbb8ed010002fba801d3100002fc58) (.cut .t 12381 (unpack 100 0x0) (.cut .c 0 (unpack 100 0x030100030a380001f400030a18ec0100030a0800100030968bc010003095801c3f000030a48) (unpack 100
    0x0001d4c01f01c01d001d75a01a0000d7500031248fc010003123800001f4c01000311c801c01000311981e0000311d82a0d030100031178b0003118801d180c01000310e80002b70100030dd803100030d58bd1c000030de8280c0100030d48)))) (unpack 100 0x0)) (.cut .t 12534 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x00043701a004370001f4e7aed010003179803100031718bd010003170801d3c0000317b8) (.cut .t 12830 (unpack 100 0x0) (.cut .c 0 (unpack 100 0x000617001d75a00617001d75acc01a03100032688bc01000326780000d75000325c8fc01000325b80001f01e7000321f8110c640000326b8) (.cut .t 12958 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x0007f7001175a007f7001175acd0100032a8803001775a800032a08120d3a000032aa8) (unpack 100
    0x00a77007175a00a77007175acc00a77007175a01cfd0100032f680000d751a000d751a8d120a170c0100032f38000001f4e7c0100032ec803100032ea8bc0100032e982b000032ed8370d00001e01a7d0100032e6814000032e880002f7500032de8fd310c0100032dd8)))))))))))) (unpack 100 0x0)))) (unpack 100 0x0))) (.cut .c 0 (unpack 100
    0x0000136000d659010000f28816000010a080001f4c01000117580000d75a8c0100011738001000116d8bc01000116c800100011488bc00000d75a0000d75a8c01000113c801c0100011358290000113e801c380e01000111180006b701000109a801e120000109b81e0c0100010688bb09e1000011768) (.cut .t 12151 (.cut .t 7865 (unpack 100 0x0) (.cut .s 0 (.cut .t
    9300 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x00047701a004770001f4e7aed0100029a180002b75000299c8fd01000299b800100029458bd01000294480001000286a80000d7500028658fd01000286480004f7500028138fd370000286b8430e0100028128a5000029a3800071731a01000254e80000d7500024558fe230000255082f0d) (.cut .c 0 (unpack 100
    0x0500a775a01a00001f4e700029ea8110c0100029e9801c0100029e1805100029b88bc0100029b78030100028e88b00028e98150c005008b75a8c0100028ae80001f7500028a78fc0100028a680001175000287f8fc01000287e84b000028b0801c5a0e0100027bd8cf000029ed8) (.cut .t 11329 (unpack 100 0x0) (.cut .d 0 (.cut .t 11749 (.cut .b 0 (unpack 100
    0x0001d010002ca680001f40002c428ed1e00002cae8) (.cut .t 11571 (unpack 100 0x0) (.cut .c 0 (unpack 100 0x00010002d7080003575a8c010002d6e800029750002d668fc010002d6580001f40002d348ec4a00002d718) (unpack 100
    0x001d01c01c01d01c01f000d75a0000d75a8c01d01a01a00011750002de18fc010002de0803010002dda801c010002dd881800002ddb8240d0531a01d010002dd681100002dd8801d200c010002dce80001d7010002da480010002d9c8bd1c00002da58280c010002d9b8)))) (unpack 100 0x0)) (.cut .t 11704 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x000617001375a01d010002e2b80010002e238bd010002e22801d3300002e2d8) (.cut .t 11961 (unpack 100 0x0) (.cut .c 0 (unpack 100 0x0004f7002b75a004f7002b75acc01a0310002efa8bc010002ef980001f01e31aa0002ef08140c010002eee803007175a80002ebb8120c6c00002efd8) (.cut .t 12073 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x000071731a8d010002f3180001f01e70002f2a8110d2a00002f338) (unpack 100 0x00001d4c7f0001c01c7d01c01f100e01c01d31a01a0001d701a001d7001f01e7aed180a1d0c010002f73800001f4e01c010002f6d800001f4e70002f6b8110c2900002f6e8350d010002f6a8000177010002f6880010002f608bd1c00002f698280c010002f5f8)))))))))))) (unpack 100
    0x00136000d659))) (unpack 100 0x0))))) (.cut .s 0 (.cut .s 0 (.cut .c 0 (unpack 100 0x02002f701a01c010000f8380006b750000f7e8fc010000f7d80010000f608bc00001c4f001f4c01a001a4c010000f5780002f750000f528fc010000f5183b00000f59801c4a0e010000f3680000017750000eaf8fe1200000ed681e0c010000eae8c109c600000f858) (.cut .t
    9067 (.cut .t 6462 (unpack 100 0x0) (.cut .s 0 (.cut .t 7382 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x000117010002010801d01000200d800001e4f70001fd98110d010001fd880001f7010001f59801d010001f56801d1f00001f5a82b0e010001f258740000201180001e40001d708ed) (.cut .c 0 (unpack 100
    0x0031a031a4c01000203b801c0100020368051000201e8bc01000201d803010001fa28b0001fa38150c0004f701a004f701a8c010001f82801c010001f7e801c010001f6683600001f84801c450e010001ef08a40000203d8) (.cut .t 8605 (unpack 100 0x0) (.cut .d 0 (.cut .t 8845 (.cut .b 0 (unpack 100
    0x0001f01d0100021db8000357500021d78fd0100021d680003b75000219e8fd3d000021dc8) (unpack 100 0x00297001175a000d75a0000d75a8c01000228a80001c01f01c01a01c01000228681a000022888260d050100022858ba01d110c01000228080001d400022688ec010002263800531a4c0100022498000a77500022458fc010002244801c2f0000224b83b0d0100022288))
    (unpack 100 0x0)) (.cut .t 8815 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x0001370100022b080001f400022ad8ed0100022ac803100022708bd36000022b18) (.cut .t 8960 (unpack 100 0x0) (.cut .c 0 (unpack 100 0x0002970100023258031000231f8bc01000231e803100023018bc33000023268) (unpack 100
    0x0025751a01a00001e01f7daadc01000236880001170100023658001175003d75a800023658160c0100023638330000236683f0d0003570100023628f0002363801d1c0c01000235e80001e01f01d31a01000234480002b7500023408fd28000023468340c01000233f8)))))))))) (unpack 100 0x2))) (unpack 100 0x0))) (.cut .c 0 (unpack 100
    0x04301a01c010000e43801c010000e3e80010000e268bc000047731a8c010000e1e80510000e1a8bc010000e1982c00000e2080010000e028bc450e010000e0180001f010000db080001d750000d908fe1f00000db182b0c010000d8f8b709bc00000e458) (.cut .t 7557 (.cut .s 0 (.cut .t 6350 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x000837010001b26800047750001b248fd010001b23801d010001afe8000310001aa28bd010001aa1801d1b00001aa58270e010001a7e86c00001b2780001e4000193e8ed) (.cut .c 0 (unpack 100
    0x00001f4c010001b45801c010001b4180002b750001b308fc010001b2f800001e4f010001ad781100001ad881d0c000001775a8c010001ac180001f40001abf8ec010001abe80310001aae8bc010001aad84600001ac3801c550e010001a588bd00001b468) (.cut .t 7234 (unpack 100 0x0) (.cut .d 0 (.cut .t 7403 (.cut .b 0 (unpack 100
    0x0001d01f010001c6e801d010001c6b80002b750001c438fd2f00001c6f8) (unpack 100 0x0001f4d001175a0001175a8c010001ce980001c01f01a01cda100d01a00010001ce580510001ce28bd180a1d0c010001ce180001d40001cd18ec010001cce8000297002f75a00297002f75acc010001cbc801c010001cb880006b750001ca58fc4200001cbe84e0d010001ca48)) (unpack
    100 0x0)) (.cut .t 7381 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x0301a010001d0180310001cff8bd010001cfe801d2800001d038) (unpack 100
    0x00117002b75a001d75a0001d75a8c010001d82800007f701a8c010001d7e8150a1a0d0001e01f01d010001d7e81400001d7f801d230c010001d7b80001d40001d698ec010001d6680001d7002575a001d7002575acc010001d5380006b750001d508fc010001d4f80310001d3b8bc4c00001d558580d010001d3a8)))))))) (unpack 100 0x4)) (unpack 100 0x0)))) (.cut .s 0
    (.cut .c 0 (unpack 100 0x025001175a01c010000cf9801c010000cf680010000ce18bc05003575a5003575a8c010000cdc801c010000cd882900000cde801c380e010000cc580001e40000c808ec010000c6588f099400000cfb8) (.cut .t 6270 (.cut .t 5191 (unpack 100 0x0) (.cut .s 0 (.cut .t 5417 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x030100016d78051a4d0100016d580008b7500016bb8fd0100016ba8000007175a8d01000167a800100016618bd220000167d82e0e010001660872000016d880001e400015798ed) (.cut .c 0 (unpack 100
    0x0001c0100016ed803100016ea8bc0100016e9801c0100016de803002575a01000169e812000016a081e0c0000d70100016918051000168f8bc01000168e800100016838bc01000168283d00001692801c4c0e0100016468ae000016ee8) (.cut .t 6048 (unpack 100 0x0) (.cut .d 0 (.cut .t 6166 (unpack 100
    0x0013701000181580001d70100018128fa120d0531a40001812801d110c010001810800001d4f010001804803100018028bd1e0000180582a0c0100018018000100017f5800100017f38bc0100017f2801c25000017f68310d0100017e580009770100017bf80001775a8d0100017bd801d26000017c08320c) (unpack 100 0x0)) (.cut .t 6149 (unpack 100 0x0) (.cut .b 0
    (unpack 100 0x0000d70100018248000117500018228fd010001821801d2d000018258) (unpack 100 0x301000187d80001375000187b8fd01a00047701000187980000d75a8d190a1e0c010001877800001d4f01000186b8000177500018698fd220000186c82e0c0100018688000957001375a00957001375acc01000185c801c010001859801c340000185e8400d01000184b8))))))))
    (unpack 100 0x2))) (unpack 100 0x0))) (.cut .c 0 (.cut .t 3154 (.cut .s 0 (unpack 100 0x001c010000c51801c010000c4e8000117010000c3b8f0000c3c8190c000002575a8c010000c3680001f40000c348ec010000c3382f00000c38801c3e0e010000c21803010000be3801ee0000be48180c010000bcb8) (unpack 100
    0x00013731a0013731a8c010000bba80001f40000bb88ec010000bb78000437010000ba68f0000ba78190c0301a01c010000ba3801c010000ba081e0a00011750000b908fc340e010000b8f800010000b568000657010000b408fa120e2100000b5782d0cc600000bbc8001d659)) (unpack 100 0x0)) (.cut .t 5696 (.cut .s 0 (.cut .t 4984 (unpack 100 0x0) (.cut .b 0
    (unpack 100 0x000001e4d7f31a031a4d0100014df801d0100014c9800001a4d0100014948051000147f8bd1e0000149682a0e01000147e862000014e180001e400013bb8ed) (.cut .c 0 (unpack 100
    0x0001f01c0100014f380001f400014f18ec0100014f0801c0100014e680001f70100014b18f00014b28190c030100014a780002b75a8c0100014a5801c01000149b82c000014a8801c3b0e01000146889e000014f48) (.cut .t 5513 (unpack 100 0x0) (.cut .d 0 (unpack 100
    0x05003575a5003575a8c0100015e980006d70100015e88f00015e98190d001a01d7c0100015e680008b70100015dc80001f4a7d18000015dd8240c0100015da80001c0100015ce80000d7500015c28fc1f000015d082b0d0100015c18000001375a8d0100015a0801d18000015a38240cdf000015eb8) (.cut .t 5595 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x00001d7006b75acd0100015f480001f7500015dc8fd2a000015f68) (unpack 100 0x0029701000163f80008375a8d01a00083701000163d8031000163b8bd1c0000163e8280c01000163a80501000163080001375a8d15000016318210c01000162e80301000162480004f7500016228fc010001621801c29000016258350d0100016168)))))))) (.cut .t 5528 (.cut .t 4563
    (unpack 100 0x0) (.cut .s 0 (unpack 100 0x001d6) (.cut .t 5223 (.cut .b 0 (unpack 100 0x0301000133d80001f4000132a8ed01000132980000d701a000d701a8d0100012fd801d1f000012ff82b0e0100012eb80000d7010001243800011701000120a8fa120e25000012448310d930000133e8) (.cut .t 4824 (unpack 100 0x0) (.cut .c 0 (unpack 100
    0x0002b701000134d80006175a8c01000134b800100013438bc010001342800100013168bc005001f4a7c01000130c801c0100013038210000130e801c300e7b0000134e8) (.cut .t 5070 (unpack 100 0x0) (.cut .d 0 (unpack 100
    0x0008b701000141f8001000141e8bd0301000141d8b000141e80002b75000141c8fd260c01000141b80002570100014138031a4d15000014148210c01000141180001a0001f4a7c010001407801c1a000014098260d0100013fe8b30000142080001d0100013e1801d11000013e381d0c) (.cut .b 0 (unpack 100
    0x000025751a8d01000142680001f400014138ed01000141282f000014288) (unpack 100 0x00137010001466800137001c01e01c01f01c31a13000014668230d01a0301000146480001775a8d15000014658210c0100014628000001e4d7f31a01d100000145a81c0c01000145880001000144f80006575a8c01000144d80001f400014448ec2f0000145083b0d0100014438)))))))
    (unpack 100 0x0)))) (unpack 100 0x0))) (unpack 100 0x0))))))) (unpack 100 0x0)), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_2 : Covered 5 13 ⟨⟨4,4⟩,⟨8,0⟩,⟨4,0⟩,⟨2,0⟩,⟨2,0⟩,⟨284,318⟩,⟨383,0⟩⟩ :=
  bisect .s 300 node_13_0 node_13_1

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_3 : Covered 5 13 ⟨⟨4,4⟩,⟨8,0⟩,⟨3,3⟩,⟨2,0⟩,⟨2,0⟩,⟨284,318⟩,⟨383,0⟩⟩ := by
  refine ⟨(.cut .s 0 (.cut .t 602 (.cut .s 0 (.cut .t 567 (unpack 100 0x0) (.cut .s 0 (unpack 100 0x000d6001d659000000d75a8c0000d75a01cbe01000025680031a031a4ea00002548140c0100002528440000025884195309) (.cut .s 0 (unpack 100
    0x03002975a3002975a8c000d75a300297000d75a01cf00002438190e01a000001175a8eb00002408150c01000023e85c0000024480017659) (unpack 100
    0x0001f01c01000023d803001375a3001375a8c120000023d81e0e01000023b800001a4e700002398110c520000023e80001f001175a01c01e01000023e800013701a00137001f4abe01000023a81f0000023c82b0c4a0000024085609)))) (.cut .s 0 (.cut .t 569 (unpack 100
    0x0301000022d83001a001a4ca000022d8140e01a0001f001f75a0001f75a8e150000022a8210c4b0000022e800001f01a7c00001c4f7a01cde01000023180501a01e7aac01000022e83900000233845092001c01a001a4e010000237805000d75a5000d75a8e120a170c01000023483c0941090100002288) (unpack 100 0x0)) (unpack 100
    0x0200000d701a000d701a8c120e01000021e800013701a0013701a8e01000021c81c0000021e8280c4d0000022085909001365900001f001d75abc001c01c01c01f001d75a0001d75a8c1e0e01000022480001f31a01eaadc01000022185300000226841962090100002188d50000022c8))) (unpack 100 0x0)) (.cut .t 539 (.cut .s 0 (.cut .s 0 (unpack 100
    0x20011659403002b75a8c3002b75a01cbe010000219800031a4e7aac010000216838093d0901000020c8) (unpack 100 0x000136000d65900001f01a7c001a01c7e01a03100002058bc01000020482d000002088390900013701000020880001d7500002068fc01000020582a000002098001f6593d090100001fe8940000020d8)) (.cut .s 0 (unpack 100
    0x040501a5001f4a7c5001c01f7a01cde0100001f980001f701a001f701a8e120a170c01a44000001fb850092000117001375a00117001375acc1a0e01a0001e4a7c0100001fd835093a090100001f189d000002008) (unpack 100
    0x00001c01e001375a01a05100001e98bc1e000001ec8001d6590051a051a4c051a01c7e0100001ee80002b70100001ec8f00001ed8190c3a000001f08460920001c01c7f01c01a00001f4c7aae01a0001f01e700001f18110c0100001f083e0943090100001e88cc000001f48))) (unpack 100 0x0))), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_4 : Covered 5 13 ⟨⟨4,4⟩,⟨8,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨284,318⟩,⟨383,0⟩⟩ :=
  bisect .c 3 node_13_3 branch_13_2

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_5 : Covered 5 13 ⟨⟨4,4⟩,⟨8,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨284,318⟩,⟨191,382⟩⟩ := by
  refine ⟨(unpack 100 0x0), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_6 : Covered 5 13 ⟨⟨4,4⟩,⟨8,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨284,318⟩,⟨191,0⟩⟩ :=
  bisect .t 382 node_13_5 branch_13_4

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_7 : Covered 5 13 ⟨⟨4,4⟩,⟨8,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨256,283⟩,⟨191,0⟩⟩ := by
  refine ⟨(.cut .t 0 (unpack 100 0x0) (.cut .c 0 (.cut .s 0 (.cut .t 787 (.cut .s 0 (.cut .t 734 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x0301a01a001a4c01a00031a4c7aae01a000100002f3801ee00002f48180c0100002f1845000002fb800001f4c0100003038050100003028b00003038150c0010000301801cee01000030080000d70100002fd803100002fb8be1c000002fe8280c0100002fa87a0000030488609001f659) (unpack 100
    0x4000035730100002eb8b00002ec8190c00001c01c7f01ada01c130e0100002e9800531a4e0100002e4811000002e681d0c60000002ed86c09219))) (.cut .t 736 (.cut .t 680 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x00025701a01c01a0001a001a4caade0100002cc800001a4e700002c98110c0100002c7846000002d08001765950100002df85001f701a800002df8120c001a01c7e0100002dd800301a4e700002d98110c0100002d785309) (unpack 100 0x001360011659200001c4f31a031a4c01a0501a5001f4a7cda100e01a00051a4e700002be8110c0100002bc849000002c4855095a09)))
    (unpack 100 0x0))) (unpack 100 0x0)) (.cut .t 686 (.cut .s 0 (.cut .t 640 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (unpack 100 0x0001f70100002ad8fc001f73001175a800002ad801c190e0100002ab800001a4e700002a88110c0100002a68) (unpack 100
    0x03000d75a3000d75a8c01a00017701a00177001f4abc150a1a0e01a0001e400002988ec0100002968500000029e80001c01f01a01c01a0001a001a4caade01a0001f31a01ea00002a28140c0100002a0844000002a885009)) (.cut .s 0 (unpack 100 0x000d600029751a0029751a8c002f75a0002f75a8e01000029780001e400002958ec0100002938470000029a85309) (unpack
    100 0x0531a01c01a00001f4c7aae010000285800013701000028280001d75a8e19000002838250c490000028880301a01a001a4c00001c01c7faa01c100e0100002888000002975a8e010000284815000002868210c500000028b85c09)))) (.cut .t 641 (.cut .t 600 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x00001c4f01c01000027080001a0001f4a7cd00002708170e01a0001e4000026d8ec01000026b84c0000027182190001f01a001a4c00001c4f7a01cde01000027d80001a0001f4a7ed000027a8170c01000027884b0000027f800116595e09) (.cut .s 0 (unpack 100
    0x2000001175a8c001c01f001175a0001175a8c180e01000026c80531a01e7000026a8110c0100002688500000026e85c09) (unpack 100 0x0002b701a002b70001f4c7aee01000025d8000002575a8ebaec320000025f800001a4c001a001a4cae01000025f80001a0001f4a7e01000025c8170000025e8230c440000026185009)))) (unpack 100 0x0))) (unpack 100 0x0)))
    (unpack 100 0x0))), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_8 : Covered 5 13 ⟨⟨4,4⟩,⟨8,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨256,318⟩,⟨191,0⟩⟩ :=
  bisect .s 283 node_13_7 branch_13_6

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_9 : Covered 5 13 ⟨⟨4,4⟩,⟨8,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨256,318⟩,⟨95,190⟩⟩ := by
  refine ⟨(unpack 100 0x1), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_10 : Covered 5 13 ⟨⟨4,4⟩,⟨8,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨256,318⟩,⟨95,0⟩⟩ :=
  bisect .t 190 node_13_9 branch_13_8

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_11 : Covered 5 13 ⟨⟨4,4⟩,⟨8,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨213,255⟩,⟨95,0⟩⟩ := by
  refine ⟨(.cut .t 0 (unpack 100 0x1) (.cut .s 0 (.cut .t 0 (unpack 100 0x0) (.cut .c 0 (.cut .s 0 (.cut .t 2093 (.cut .t 1445 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (unpack 100 0x40011659) (.cut .s 0 (unpack 100
    0x00001e4c01f01c01a01c01000074880001f400007428ec010000741803010000735801ce00007368180e01000072e803010000722800100007108be18000007238240c01000070f88f0000074a8) (unpack 100
    0x001360301000072280002975a8c010000720801c01000071b80001a01c01000070e801c14000007108200e0100007088030100006fd801ee00006fe8180c0100006eb8800000072388c09))) (.cut .s 0 (.cut .s 0 (unpack 100
    0x00031a4c010000676801c01000067180002f701a002f701a8c010000667800100006638bc29000006698350e01000066280301000065880001f4000064b8ee1b000006598270c01000064a896000006788) (unpack 100
    0x00001c01e01c01cdf31a031a4c01000065880001f400006558ec01000065480001c01f01000064b8031a4c01a01c1d0000064c8290e010000646800035701000063c801e120000063d81e0c01000062e8a00000065a8)) (.cut .s 0 (unpack 100
    0x0301000062080001f4000061d8ec01000061c800001c4f000d75a01c0100006138051000060f8bc28000006158340e01000060e8000001f400005f98ee110000060681d0c0100005f8892000006218) (unpack 100
    0x203010000606801c010000601800001c4f01a001a4c0100005f8801c1d000005fa8290e0100005f580001f0100005ec800100005e08be1b000005ed8270c0100005df8840000060789009))))) (unpack 100 0x0)) (.cut .t 1424 (.cut .t 1126 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (unpack 100
    0x001d6301000058f8031000058c8bc01000058b80001c0100005858000117500005818fc1f0000058682b0e0100005808000001175000056f8fe120000057981e0c01000056e88709) (unpack 100 0x03010000508803100005068bc01000050580001c400005008ee0100004fd80001e400004f68ec0100004ee8560000050980017659219)) (.cut .s 0 (.cut .s 0 (unpack 100
    0x030100004e78000257500004e58fc0100004e480001f70100004df803100004dd8bc1c000004e08280e0100004dc80001e400004d68ec0100004ce876000004e88) (unpack 100 0x00001f4c0100004d7801c0100004d58000100004cf801ce00004d08180e0100004cd8000002f7500004bf8fe12000004c681e0c0100004be870000004d88)) (unpack 100
    0x000d64190000d70100004b8801c0100004b680000d70100004b1805100004af8bc1c000004b28280e0100004ae8050100004a8801ee00004a98180c0100004a1878000004b988409)))) (unpack 100 0x0))) (unpack 100 0x0))) (.cut .t 0 (unpack 100 0x0) (.cut .c 0 (.cut .s 0 (.cut .t 1116 (.cut .s 0 (.cut .t 1025 (unpack 100 0x0) (.cut .s 0
    (.cut .s 0 (unpack 100 0x0035701000045b80001f400004598ec0100004588000177010000455800100004538bc1c000004568280e01000045280001000044d800100004488be180000044e8240c0100004478) (unpack 100
    0x0001c01f001175a0001175a8c01000044380003d7500004418fc01a00031a4c7000043e8110e01000043b8000001f400004318ee110000043681d0c010000430880000004458)) (unpack 100
    0x20001d751a001d751a8c01a01c01000042080003b701000041d8001000041b8bc1c0a210e01000041a80001e400004168ec01000041086b00000423877090001c0100004368000257010000432801c120000043381e0e01000043080001e4000042b8ec0100004268540000043886009))) (unpack 100
    0x0405003575a01a01c01a0001c400003ae8ee0100003ad80000100003a58bee00003a88180c0100003a4851000003b385d09000100003c28001a4c01a0003b701a01cb00003bf8150e0100003bd80001e400003b88ec0100003b5851000003c385d0900116001d659001365913090100003988e4000004048)) (unpack 100 0x0)) (.cut .t 923 (.cut .s 0 (.cut .t 839 (unpack
    100 0x0) (.cut .s 0 (unpack 100 0x000d603010000393801c01a05000d75a01cb00003908150e01000038e8000137010000389801e120000038a81e0c0100003868600000039486c09219) (unpack 100
    0x00031a4c01000035480001f70100003528001a4c150a1a0e0100003508000001f01000034a8e000034b8180e1d0a220c5f0000035682190001a01c01000036e80501000036c8031a4c110a160e01000036a803010000366800100003648be18000003678240c0100003638670000037087309))) (.cut .t 841 (.cut .t 779 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x0001c010000336800001c4f01c01000033580001175a8c1e0000033682a0e01a0001e400003308ec01000032e8590000033880017659301000034880002f731a002f731a8c120a170e0100003458000001f4a7ea00003418140c01000033e85209) (unpack 100
    0x203000d75a01c01000032680001c4a7e0100003238000002975a8eb00003208150c01000031d84b0000032885709000d659))) (unpack 100 0x0))) (unpack 100 0x0))) (unpack 100 0x0))))), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_12 : Covered 5 13 ⟨⟨4,4⟩,⟨8,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨213,318⟩,⟨95,0⟩⟩ :=
  bisect .s 255 node_13_11 branch_13_10

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_13 : Covered 5 13 ⟨⟨4,4⟩,⟨8,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨213,318⟩,⟨47,94⟩⟩ := by
  refine ⟨(unpack 100 0x1), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_14 : Covered 5 13 ⟨⟨4,4⟩,⟨8,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨213,318⟩,⟨47,0⟩⟩ :=
  bisect .t 94 node_13_13 branch_13_12

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_15 : Covered 5 13 ⟨⟨4,4⟩,⟨8,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨159,212⟩,⟨47,0⟩⟩ := by
  refine ⟨(.cut .t 0 (unpack 100 0x1) (.cut .s 0 (unpack 100 0x0) (.cut .t 0 (unpack 100 0x0) (.cut .s 0 (.cut .t 0 (unpack 100 0x0) (.cut .c 0 (.cut .s 0 (unpack 100 0x0) (.cut .t 0 (unpack 100 0x0) (.cut .s 0 (unpack 100 0x0) (.cut .t 0 (unpack 100 0x0) (.cut .s 0 (.cut .t 0 (unpack 100 0x0) (.cut .s 0 (unpack 100 0x2)
    (.cut .t 82392 (.cut .t 32506 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x0001e01000a50d80008b750007efb8fe1f0000a51e8) (.cut .t 46411 (unpack 100 0x0) (.cut .d 0 (unpack 100 0x03003575a3003575a8c01000caff80001d75000caf88fc01000caf780000d75000cad08fc01000cacf801c01000ca09801c01000c6418001000b54c8bc790000cb018)
    (.cut .t 69200 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x03010010e7e801ee0010e7f8) (.cut .t 79317 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x0001370100136128000257500135d68fe20000136138) (unpack 100
    0x000d70100141d7805100141d48bc0100141d38001f37500141c08fc0100141bf800001f4c010014195803100141918bc01001419080000d75001417e8fc39000141968450e01001417d80001f01001415b801e110001415c81d0c010014119805010013f6b80015b750013f2a8fe1c00013f6c8280c010013f298))))))))) (unpack 100 0x0)))) (.cut .t 24751 (.cut .t 12518
    (unpack 100 0x0) (.cut .s 0 (unpack 100 0x00116) (.cut .t 18376 (.cut .b 0 (unpack 100 0x000006575a8e010003b3a80001000358f8b00035908150e2e00003b3d8) (.cut .t 15694 (unpack 100 0x0) (.cut .d 0 (unpack 100
    0x000ad7004f75a01c010003f9b800029750003f978fc010003f9680310003f848bc010003f8380310003f238bc010003f22800047750003d4f8fc7300003f9d8) (unpack 100
    0x0089701a01c0100047c6800001c4f01a01cda100e01a0001e400047c18ec0100047be800051a4e700047a88110c0100047a5800017701000472d8051000472a8be1c0000472e8280c01000472980001170100044dd803100044da8be1c000044de8280c0100044d98)))) (unpack 100 0x0)))) (unpack 100 0x0))))))) (unpack 100 0x0))) (.cut .t 0 (unpack 100 0x0)
    (.cut .c 0 (.cut .s 0 (.cut .t 12161 (.cut .t 3567 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (.cut .s 0 (unpack 100 0x4) (.cut .t 10414 (.cut .t 8739 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x0002b701a002b7001f4abe0100024518000497500022248fe30000024538) (unpack 100
    0x030100028ad8be30100028ad80001f4a7e140c0100028ab800051a4e700028a58110c0100028a3800002f701a8eb000287d8150c01000287b803002b75a01eb00027bb8150c0100027b98050100025f5801c0100025ee801c0100025cb801c28000025f68340e0100025218))) (unpack 100 0x0))) (.cut .s 0 (.cut .t 8105 (.cut .t 7056 (unpack 100 0x0) (.cut .b 0
    (unpack 100 0x00001f4e010001cf480310001b918be1e00001cf58) (unpack 100
    0x0071701a007170001f4e7aec010001fa7800351a4e70001fa38110c010001fa1805006b75a5006b75a8e1200001f8b81e0c010001f89800035701a0035701a8e1200001f1581e0c010001f1380001c010001e0080510001dfc8bc010001dfb801c010001de680010001d7c8bc3f00001e0184b0e010001d7b8))) (unpack 100 0x0)) (unpack 100 0x2))) (.cut .s 0 (.cut .s 0
    (unpack 100 0x0301000160980000d701a8abc01000160680001f01e700015fc8110c0100015fb80000d7500015c28fc0100015c180001000153d801c01000153b801c010001530800100014fb8bc320000153e83e0e0100014fa800000117500013fe8fe12000014b181e0c0100013fd8d40000160a8) (.cut .t 4611 (unpack 100
    0x00001c4e7f001e01f7c01a003b75a0003b75a8c010001200800001e4f700011f98110c0100011f880006d7004775ac00011d38160c0100011d180001f01c01000117b801c010001179805100011738bc010001172801c380000117c8440e01000114e800001e4f010001119801e140000111a8200c0100010a08) (unpack 100 0x0))) (unpack 100
    0x20002b701000101380000d75a8c010001011800013731a8000100d8120c01000100b800029750000fee8fc010000fed80501a5001f4a7c010000fa7801c010000fa180002f750000f858fc3500000fa98410e010000f8480001e40000f598ec010000ef88c7000010148d309)))) (unpack 100 0x0)) (.cut .t 3552 (.cut .t 2043 (unpack 100 0x0) (.cut .s 0 (.cut .s 0
    (unpack 100 0x0001c010000d45801c010000d40801c010000d2b80001c010000cfd80001f40000cf98ec010000cf8801c2b00000cfe8370e010000ce5800010000cc5801ee0000cc68180c010000c8389300000d468000d659) (unpack 100
    0x0013605010000c3880010000c358bc010000c3480002b750000c238fc010000c228000117002575a00117002575acc010000bfb801c010000bf880510000be78bc3e00000bfd84a0e010000be680001e01f002f75a010000bcb80001f40000b948ee2800000bcd8340c010000b938d700000c398e309)) (.cut .s 0 (unpack 100
    0x00001a4c01000099b801c01000099080001c01c01c01f001375a01c01a00100009788bc010000977801c340000097b8400e01000096d80000d701000095a801e120000095b81e0c0100009388980000099e8419) (unpack 100
    0x000537000d75a01c01000086080001f400008588ec010000857800001f4c000d75a01c010000845801c1e0000084782a0e01000083d80000100008158bee000082e8180c87000008628000d659219)))) (unpack 100 0x0))) (unpack 100 0x0))))))), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_16 : Covered 5 13 ⟨⟨4,4⟩,⟨8,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨159,318⟩,⟨47,0⟩⟩ :=
  bisect .s 212 node_13_15 branch_13_14

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_17 : Covered 5 13 ⟨⟨4,4⟩,⟨8,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨159,318⟩,⟨23,46⟩⟩ := by
  refine ⟨(unpack 100 0x1), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_18 : Covered 5 13 ⟨⟨4,4⟩,⟨8,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨159,318⟩,⟨23,0⟩⟩ :=
  bisect .t 46 node_13_17 branch_13_16

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_19 : Covered 5 13 ⟨⟨4,4⟩,⟨8,0⟩,⟨2,2⟩,⟨2,0⟩,⟨2,0⟩,⟨159,318⟩,⟨23,0⟩⟩ := by
  refine ⟨(unpack 100 0x011000002f8), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_20 : Covered 5 13 ⟨⟨4,4⟩,⟨8,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨159,318⟩,⟨23,0⟩⟩ :=
  bisect .c 2 node_13_19 branch_13_18

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_21 : Covered 5 13 ⟨⟨4,4⟩,⟨8,0⟩,⟨4,0⟩,⟨2,0⟩,⟨2,0⟩,⟨319,340⟩,⟨409,4826⟩⟩ := by
  refine ⟨(.cut .t 1798 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (.cut .s 0 (.cut .c 0 (unpack 100 0x000001f4c010000b08801c010000b0680001f010000af78e0000af88180c000437010000af4801c010000af181c00000af5801c2b0e010000ae387300000b098000001f010000a9d8e0000a9e8180e1d00000ab08290c419010000a898b900000b348) (.cut .t 4166 (unpack
    100 0x0) (.cut .s 0 (unpack 100 0x4) (.cut .t 4707 (.cut .b 0 (unpack 100 0x000001e4d7f01d010001170801d01000116080001d01000113d801d110000113e81d0e01000112e8000100010a180001f0100010738ea110e20000010a282c0d7f000011718) (.cut .t 4382 (unpack 100 0x0) (.cut .c 0 (unpack 100
    0x003006775a8c01000117c801c010001175800100011508bc0001c01f01c000d75a31a01c010001148801c01000114182e0000114b801c3d0e700000117e8) (.cut .t 4583 (unpack 100 0x0) (.cut .d 0 (unpack 100
    0x0001c01d01f01c006b75a31a031a4d01a000001d75a8dbaec0100012268000007f75a8db00012208150c01000121e80001c010001216801c110000121881d0d01000120e8880000122b800001d4f01d0100011f880001f400011e88ed24000011f98300c) (unpack 100
    0x007f70100012628007f70013731a800012628160d031a01d7c01000126080004f7500012598fc01000125880002b701000125080001f4a7c01000124e803100012478bc2f0000125183b0d01000124680001d01f001375a0001375a8d01000122f80007f75000121f8fd01000121e83d000012318490c)))))) (unpack 100 0x0))))) (.cut .c 0 (unpack 100
    0x000001c010000a23800010000a168b0000a178150c000177010000a15800013750000a128fc010000a1182a0a01c320e010000a0686700000a268000100009da8000100009ca8b00009cb8150e24000009db8300c2190100009ba8b400000a4980011659c700000a938) (.cut .t 4387 (.cut .t 3691 (unpack 100 0x0) (.cut .s 0 (unpack 100 0x00116) (.cut .s 0
    (unpack 100 0x2) (.cut .t 4110 (.cut .b 0 (unpack 100 0x000002f75a8d010000f51801d010000f46800011731a0011731a8d010000f2b801d1f00000f2d82b0e010000f20805010000eb2803010000e8e8baee1b00000eb38270d8600000f538) (.cut .t 3859 (unpack 100 0x0) (.cut .c 0 (unpack 100
    0x0001f01c010000f5d8001a4c010000f5b801c010000f5680001f010000f398e0000f3a8180c000117010000f3580310000f308bc010000f2f82600000f3680001f750000f148fc430e9100000f5e8) (.cut .t 4015 (unpack 100 0x0) (.cut .d 0 (unpack 100
    0x03006575a004f75a0004f75a8d0004f75a01dbc010000fe080000d7001f75a01df0000fdb8190c010000fd980031a01c010000fd380001f40000fce8ec2100000fd582d0d010000fcd89200000fe3800001d7001f4abd010000fbb80001f40000fb08ed2800000fbd8340c) (.cut .b 0 (unpack 100 0x00010000fe5801d010000fd881800000fe68) (unpack 100
    0x0001e4c001c01e01cad01f01c01000100d800013731a8000100d8120d004975000100b803004975a3004975a8d120a170c01000100a800001d4f31a031a4d100000100681c0c010001004800001f4c000d75a0000d75a8c010000ffd80001f40000ff88ec3200000fff83e0d010000ff78))))))) (unpack 100 0x0))))) (unpack 100 0x0)))) (.cut .s 0 (.cut .c 0 (.cut .t
    2532 (.cut .s 0 (unpack 100 0x001c01f01c0100009e3801c0100009e0800100009d58bc000100009d2801c0100009d0818000009d3801c270e0100009c580001000099b80003575000098d8fe1c0000099c8280c01000098c8) (unpack 100
    0x0000297010000985801c010000983800100009788bc0001c01f003d75a0003d75a8c001f75a01c01000097582c00000978801c3b0e010000969872000009868000002570100009358f00009368190e1e0000094382a0c00176590100009278bd000009c48)) (unpack 100 0x0)) (.cut .t 3944 (.cut .t 3377 (unpack 100 0x0) (.cut .s 0 (.cut .t 3590 (unpack 100
    0x0) (.cut .b 0 (unpack 100 0x00031a4d010000ebb80001f40000eb18ed010000eb080006b7010000e98800059750000e8e8fd2000000e9982c0e010000e8d86500000ebd8000010000e078bee0000e288180d) (.cut .c 0 (unpack 100
    0x0000d7010000ec580310000ec08bc010000ebf803010000ea58b0000ea68150c0001c01f51a01c010000ea080000d750000e9c8fc010000e9b83200000ea280001f40000e828ec4e0e010000e8189b00000ec68) (.cut .t 3857 (unpack 100 0x0) (.cut .d 0 (unpack 100
    0x000617010000f40800617501a5001f4a7dd0000f4081b0c010000f3e800001d4f002f75a0002f75a8d1800000f3a8240c010000f3880000d751a01c010000f3380000d750000f2e8fc2600000f358320d010000f2d8aa00000f418000177010000f1d80001d750000f128fd2000000f1e82c0c) (unpack 100
    0x03001775a8d3001775a01dbc010000f668000001d4e01daf01d1000000f6181c0c010000f6080001c010000f59800029750000f558fc1f00000f5b82b0d010000f54800006b70001e4f7aed010000f43801d010000f3882800000f458340c)))))) (.cut .s 0 (unpack 100 0x00176) (.cut .t 3722 (.cut .b 0 (unpack 100
    0x05010000df0801d010000de680001d010000dd080001f40000dc78ed1e00000dd182a0e010000dc6803010000d6b8001a4e1100000d6c81d0d7100000df18) (.cut .t 3517 (unpack 100 0x0) (.cut .c 0 (unpack 100
    0x00001c4f01c010000df8801c010000df3803010000ddb8b0000ddc8150c0001c010000dd880510000dd48bc010000dd382500000dd9801c340e7200000df98) (.cut .t 3645 (unpack 100 0x0) (.cut .d 0 (unpack 100
    0x00001c4f01a0001c01c01faadd001775a0001775a8c010000e6580001d40000e618ec010000e6080001c01f001175a01c010000e5b801c1e00000e5d82a0d010000e5688600000e68800010000e4780510000e3e8bd1800000e488240c) (unpack 100
    0x00177001175a00177001175acd01c010000e8880301a301a4da0000e848140c010000e82800001f4c010000e7d801c1400000e7e8200d010000e7880001d010000e6980010000e5f8bd010000e5e82500000e6a8310c)))))) (unpack 100 0x0))))) (unpack 100 0x0))) (.cut .c 0 (.cut .t 2352 (.cut .s 0 (unpack 100
    0x001000092f8031a4c01000092d8001a4c0001f731a001f731a8c51a01c0100009208220a01c2a0e0100009168050100008f1801ee00008f28180c0100008e58) (.cut .s 0 (unpack 100
    0x0001000091480001f4a7c0100009128001a4c0000d701a000d701a8c01a0001f4a7c0100009058280a01c300e0100008fb8000001f400008cc8ee11000008d881d0c0100008cb88d000009158) (unpack 100
    0x0001a001a4c01a0001f4a7c0100008c580001f0100008bc8e00008bd8180c0005370100008ba80001f4a7c0100008b8822000008bb801c310e0100008b080001f01000088e801e110000088f81d0c0100008838a6000008c88))) (unpack 100 0x0)) (.cut .t 3526 (.cut .t 3023 (unpack 100 0x0) (.cut .s 0 (.cut .t 3240 (unpack 100 0x0) (.cut .b 0 (unpack
    100 0x000617010000d3b80001f40000d328ed010000d3180001f002b75a0002b75a8d010000d1e801d2200000d2082e0e010000d1686500000d3c8000001f40000ca98ee1100000cc381d0d) (.cut .c 0 (unpack 100 0x03001d75a3001d75a8c010000d41801c010000d3e8001a4c000497010000d26801c010000d2181c00000d27801c2b0e010000d0d86800000d438) (.cut .t
    3456 (unpack 100 0x0) (.cut .d 0 (unpack 100 0x00001c01c7d01c01f01d01a0001d4a7c010000da5800017750000da18fc010000da0803004975a01c010000d9b80010000d978bc2200000d9d82e0d010000d9688000000da780001a0001f4a7d010000d89801d1a00000d8b8260c) (unpack 100
    0x301a301a4d01a3001f01a01da0000dc58140c010000dc380002b7004375a002b7004375acd1a00000dc08260c010000dbe80031a01c010000db980001f40000db68ec2100000dbb82d0d010000db580000d7010000da880510000d9f8bd010000d9e82600000da98320c)))))) (.cut .s 0 (.cut .t 3464 (.cut .t 3190 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x0001f01d010000d03805001175a80000cfb8120d010000cf9800010000ce780002f750000ce08fd1c00000ce88280e010000cdf86700000d0480001f7010000c8e801e1200000c8f81e0d) (.cut .c 0 (unpack 100
    0x03001375a01c010000d09801c010000d068000117010000cf08f0000cf18190c0001f51a01c010000cee80010000cea8bc010000ce982b0a01c330e010000cd688000000d0b8) (.cut .t 3398 (unpack 100 0x0) (.cut .d 0 (unpack 100
    0x00000d751a8d000d751a01dbc010000d69800013750000d668fc010000d6580001d7010000d60800065750000d5c8fc2000000d6182c0d010000d5b87700000d6b800010000d4f801de0000d508180c) (unpack 100
    0x05001f75a8d5001f75a5001f75a8d120c010000d86800001f4d70000d838110c010000d8280001c01c01f01a001a4c010000d7d800011750000d798fc2e00000d7f83a0d010000d7880001f01a001a4d010000d6c801d010000d6382400000d6e8300c)))))) (unpack 100 0x0)) (.cut .t 3296 (.cut .b 0 (unpack 100
    0x0001d010000c6680310000c5f8bd010000c5e80001d40000c4e8ee010000c4680001d7010000bfd8001a4e1500000bfe8210d6400000c678) (.cut .t 3134 (unpack 100 0x0) (.cut .c 0 (unpack 100 0x0001c010000c6d800011750000c698fc010000c688001a4c00001f4c010000c54801c010000c5081e00000c55801c2d0e6000000c6e8) (.cut .t 3236 (unpack 100
    0x0) (.cut .d 0 (unpack 100 0x0001f000d75a0000d75a8d31a0000d731a000d731a8d1200000cc581e0c010000cc380010000cc08bc010000cbf80301a01c010000cbb80010000cb88bc1e00000cbd82a0d010000cb789300000cc680002b7010000cac80003d750000ca58fd2000000cad82c0c) (unpack 100
    0x002f7001175a002f7001175acd002f7001175a01dfc010000cde80031a031a4da0000cdb8140c010000cd980001c01c01f01c010000cd6801c1a00000cd78260d010000cd180001f01d010000cc6801d010000cbe81e00000cc782a0c)))))) (unpack 100 0x0))))) (unpack 100 0x0))))) (.cut .s 0 (.cut .c 0 (unpack 100
    0x0200029701000083d801c01000083b8001a4c0001f01c001175a01a01c01000083081e0a01c260e01000082880000100008018bee000080b8180c01000080087c0000083e88809001d6594001165901000083581209aa000008988) (.cut .t 3193 (.cut .s 0 (unpack 100 0x40011659010000b4f8) (.cut .t 3051 (.cut .t 2707 (unpack 100 0x0) (.cut .s 0 (unpack
    100 0x001d6) (.cut .s 0 (.cut .t 3007 (.cut .t 2798 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x05010000b59801d010000b5380004f7010000b4580001f40000b3f8ed1f00000b4682b0e010000b3e85100000b5a80001f010000b00801e1100000b0181d0d) (.cut .c 0 (unpack 100
    0x000437003d75a00437003d75acc010000b5e80000d750000b5c8fc010000b5b8000137010000b4c8f0000b4d8190c03010000b4a80001f40000b488ec010000b4782500000b4b801c340e010000b3889e00000b608) (.cut .t 2957 (unpack 100 0x0) (.cut .d 0 (unpack 100
    0x000001c4d01caf01d01c010000ba880310000ba58bc010000ba480000d7010000ba0801c1200000ba181e0d010000b9e86000000ba9800001f4d010000b9480010000b8e8bd1e00000b9582a0c) (unpack 100
    0x0001c4d01c01f01d01c00001f4d7caa010000bbd80301a3001f4a7dd0000bbb8170c01a03010000bb6801ce0000bb78180d010000bb38000177010000ba980001f40000ba38ed010000ba282900000baa8350c)))))) (unpack 100 0x0)) (unpack 100 0x2)))) (unpack 100 0x0))) (unpack 100 0x0))) (.cut .s 0 (.cut .c 0 (unpack 100
    0x02000d659001c0100007d680001f0100007ce8e00007cf8180c0003b70100007cd8fa000117500007c68fc230e0100007c580002570100007aa801e12000007ab81e0c0100007a18870993000007d88) (.cut .t 2806 (.cut .s 0 (.cut .t 2622 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x0001d010000a9d80310000a988bd010000a97803000d75a3000d75a8d010000a8b801d1f00000a8d82b0e010000a8685e00000a9e80001f010000a4f80010000a3f8be1b00000a508270d) (.cut .c 0 (unpack 100 0x00001c4f01c010000aa180310000a9f8bc010000a9e8000497010000a908fa120c00001a4c010000a8d81100000a90801c200e010000a8086f00000aa28) (.cut
    .t 2762 (unpack 100 0x0) (.cut .d 0 (unpack 100 0x00001c4f31a031a4d031a01d7c010000ae1800035751a0035751a8d120a170c010000ade800001c01c7f01a0001f4a7c010000adb801c230a280d010000ad887e00000ae380000d7010000ad080002b750000acb8fd2000000ad182c0c) (unpack 100
    0x00117004375a00117004375acc010000af480310000af18bc01a0001c01f01c010000aee801c1700000aef8230d010000aeb800010000ae2801d010000add81800000ae38240c)))))) (unpack 100 0x02000d6590100009b581200000ad08)) (unpack 100 0x0))) (.cut .c 0 (unpack 100
    0x000001c01e01c01cdf01c01000073b8051a4c010000739800001f4c0100007338001a4c0100007318210a260e000100007338ba0005375000072d8fe1f0c01000072c8000000d701000070d8f000070e8190e1e0000071582a0cb20000073c80013659001f659cc0000076d8) (.cut .t 2600 (.cut .s 0 (unpack 100 0x001f6) (.cut .t 2569 (.cut .t 2350 (unpack 100
    0x0) (.cut .s 0 (unpack 100 0x00136) (.cut .t 2510 (.cut .b 0 (unpack 100 0x03010000986801d010000981805010000978803100009758bd18000009798240e01000097484a0000098780301000094780001000093a8baee1b000009488270d) (.cut .c 0 (unpack 100
    0x0301a3001f4a7c01a01c01000098880001000097c80001375000097a8fc0100009798260a2b0e001a0000d7500009708fe150c01000096f86f0000098b8) (.cut .t 2475 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x030100009be801d0100009b9818000009bf800000257500009ac8fd12000009b081e0e) (unpack 100
    0x001f01d01c006175a0100009cc80001d01f01d31ada100c01a000001e4f7c0100009c78051a4c1a000009c88260d0100009c58030100009be80001f01d000d75aea110c0100009bb8000100009b880001375a8c15000009b98210d0100009b6859000009bf8650e))))) (unpack 100 0x0)))) (unpack 100 0x0))) (unpack 100 0x0))))))), ?_⟩
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_22 : Covered 5 13 ⟨⟨4,4⟩,⟨8,0⟩,⟨4,0⟩,⟨2,0⟩,⟨2,0⟩,⟨341,364⟩,⟨409,4826⟩⟩ := by
  refine ⟨(.cut .t 2480 (.cut .t 1334 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (.cut .s 0 (.cut .c 0 (.cut .t 1837 (.cut .s 0 (unpack 100 0x00537004775a01a0001f4a7c01000072a80001370100007248031a4c01000072281f0a240e0001370100007248fa01e150c01000071d80001e400007068ec0100006fe8) (.cut .t 1806 (.cut .t 1713 (unpack 100 0x0)
    (.cut .s 0 (unpack 100 0x000d731a000d731a8c01000070c8050100007058baee001a0001f400006ff8ee140c0100006fe80001f0100006e8801e11000006e981d0c0100006e18) (unpack 100 0x0501a5001f4a7c0100006e0800001d7001f4abc0100006d98180a1d0e001a03100006d58be110c0100006d480001f0100006bf8001a4e14000006c08200c7b000006e28))) (unpack
    100 0x0))) (unpack 100 0x0)) (.cut .t 2208 (unpack 100 0x0) (.cut .s 0 (.cut .t 2337 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x00053701000096b80001f400009678ed01000096680001d4000095e8ee0100009598430000096c80001e4000092e8ed) (.cut .c 0 (unpack 100
    0x0000d701a000d7001f4abc51a01c01000096d800001c01c7f01c0100009618001a4c01000095f8270a2c0e0001f0100009618ea01e140c010000955877000009708) (.cut .t 2447 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x00013751a0100009a18031000099e8bd01000099d829000009a3800010000994800100009908bd18000009958240e) (unpack 100
    0x004770100009af8000100009ad8b00009ae8150c0002570100009ab8fa01c150d0100009a8800013751a0013751a8c01a00001f4d700009a08110c01000099f80301000099d80001775000099b8fc1c0a210d01000099a863000009a386f0e)))))) (.cut .s 0 (.cut .t 2425 (.cut .t 2288 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x000357010000937801d010000933800001f4d01000092a801d140000092b8200e01000092684a000009388000100008fc801ee00008fd8180d) (.cut .c 0 (unpack 100 0x0001000093a801c010000938800001a4c01000092b8110a160e001a01e7c0100009218450000093b8) (.cut .t 2393 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x0001f01d005375a01000096b805100009688bd01000096782f0000096d80001f01d01000095e8031000095a8bd1e0000095f82a0e) (unpack 100
    0x501000097880003d75a8c01000097680301000097480002f7500009728fc1c0a210d01000097180001f01d005375a0005375a8c01000096b803100009698bc01000096880501a5001f4a7c31a01c130000096881f0d0100009658660000096d8720e)))))) (unpack 100 0x0)) (.cut .t 2348 (.cut .b 0 (unpack 100
    0x0001d0100008e980001370100008e1801d12000008e281e0e0100008de83a000008ee800001a4e700008b68110d) (.cut .c 0 (unpack 100 0x0001f70100008f080001775a8c0100008ee800001f4c0100008e5801c0100008e381e000008e682a0e000100008e58b00008e6801e180c0100008d9877000008f18) (.cut .t 2318 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x0001f01d001375a01000091e8031000091b8bd01000091a82f00000920800010000912801de00009138180e) (unpack 100
    0x0001f4d001d01f01dac01000092b8000137500009298fc01a0003b751a003b751a8c01a01c180a1d0d010000925800001c01f7d001375a0001375a8c01a0001d01f01daadc01000091d80301000091a801ce000091b8180d01000091885d000009208690e))))) (unpack 100 0x0)))))) (.cut .c 0 (.cut .t 1749 (.cut .s 0 (unpack 100
    0x3004f75a01c0100006d380002f701a002f7001f4abc0100006cc81f000006ce82b0e0002f70100006cd8f00006ce801e1c0c0100006c680003b70100006b1801e12000006b281e0c0100006ab8) (.cut .t 1709 (.cut .t 1638 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x000d7002b75a001375a0001375a8c0100006aa80000d701a000d701a8c0100006a481c000006a68280e0000d70100006a58f00006a68001000069f8be260c01000069e80001e0100006858e000068b8180c) (unpack 100
    0x0003b701a31a031a4c010000690800013701a01c01000068b8150000068d8210e00013701000068c8f000068d801e1c0c01000068686a000006938050100006728001000066d8be18000006738240c))) (unpack 100 0x0))) (unpack 100 0x0)) (.cut .t 2323 (.cut .t 2085 (unpack 100 0x0) (.cut .s 0 (.cut .t 2197 (unpack 100 0x0) (.cut .b 0 (unpack
    100 0x0000d70100008d68000257500008d38fd0100008d280000100008c78bde00008cb8180e0100008c6850000008d780000100008968bee00008a08180d) (.cut .c 0 (unpack 100 0x0001f01c0100008d98031a4c0100008d7800004f731a8c0100008cc8150a1a0e001a0002f7500008c38fe150c0100008c2862000008da8) (.cut .t 2294 (unpack 100 0x0) (.cut .b 0
    (unpack 100 0x0001d0100009068000117500009038fd010000902829000009078000100008fa801de00008fb8180e) (unpack 100
    0x00001f4d7c01000091280001f01d7aac01000091080001f01c01000090e8001a4c170a1c0d01000090c80000d70001f4d7a000d7001f01d7aec01a03100009058bc01a000117002975a00117002975acc01a01c200000090382c0d01000090086b000009088770e)))))) (.cut .s 0 (.cut .t 2253 (.cut .t 2134 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x00001f4d010000893801d010000890803010000888803100008868bd18000008898240e0100008858500000089480001e400008608ed) (.cut .c 0 (unpack 100 0x00049701a01c01000089580001f001d75a0001d75a8c01a0003b75000088a8fc0100008898330000088d83f0e0001d701000088b8f000088c800100008818be260c01000088088c000008978) (unpack 100
    0x30100008cc80001f01d001775aea110c01a0001c400008c88ed0100008c68030100008c083001f7002575ac00008c08160c01a030100008bd801cea110d0100008bb847000008c18530e030100008c0803100008be8bd0100008bd822000008c180003100008b28bde00008b68180e4a0c0100008b18)))) (unpack 100 0x0)) (.cut .t 2208 (.cut .b 0 (unpack 100
    0x0001d01000086680501000085f80001775000085c8fd1c000008608280e01000085b84400000869800001a4e700008388110d) (.cut .c 0 (unpack 100 0x0001000086c80003b75a8c01000086a80001f01c005375a000d75a01c0100008608220000086382e0e0005370100008618fa01e150c0100008588740000086d8) (.cut .t 2182 (unpack 100 0x0) (.cut .b 0
    (unpack 100 0x00001f4d010000895801d01000089181e0000089680000d701000088a8000137500008878fd200000088b82c0e) (unpack 100 0x001c01000089e800001f4c01000089c8051000089a8bc1e0000089d82a0d0100008998000001f4d7c01000089580001f01d7aac0100008938000013701a8cb00008918150d01000088f84d000008968590e))))) (unpack 100
    0x0))))) (unpack 100 0x0)))) (.cut .s 0 (.cut .c 0 (.cut .t 1670 (.cut .s 0 (unpack 100 0x001c010000685800004f7001175acc01000067e819000006808250e0010000680801eec01000067980001e400006668ec0100006608) (unpack 100
    0x02001c01000066d800051a4c0100006668110000066881d0e000100006678b0000668801e180c01000066180501000064f801e010000649818000006508240c7d0901000063888c0000066e8)) (unpack 100 0x0)) (.cut .t 2187 (.cut .t 2011 (unpack 100 0x0) (.cut .s 0 (.cut .t 2075 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x000357010000855801d01000085180000100008488bde000084b8180e0100008478420000085680001e400008258ed) (.cut .c 0 (unpack 100 0x0001c0100008568003000d75a8c01000084c8150000084e8210e001000084e800100008448be180c010000843859000008588) (.cut .t 2161 (unpack 100 0x0) (unpack 100
    0x000d701000088a8031a4c01a0001c01c01f001375a0001375a8c31a01c210a260d010000885800001000087e8bc0001d701000087c8fa0001175000087b8fc230d01000087a83f0000088084b0e000001d75000087d8fd01000087c81c0000088080001000087580001f400008728ed1b000008768270e530c))))) (.cut .s 0 (.cut .t 2145 (.cut .t 2038 (unpack 100 0x0)
    (.cut .b 0 (unpack 100 0x00001000082a8bd010000829803010000824801de00008258180e01000082083e0000082e80001f0100007ff801e110000080081d0d) (.cut .c 0 (unpack 100
    0x00001e4c01c01f01c01000083080001d75a8c01000082e80002970001f4c7a01a0001f4a7c010000825824000008288300e0001f0100008268ea0001f4000081e8ee210c01000081d891000008318) (.cut .t 2121 (unpack 100 0x0) (unpack 100
    0x000d751a000d751a8c01000085f80001d701000085d80001775a8c190a1e0d01000085b800001f4d001f01d7c01a003575a0003575a8c010000855805010000853801cea110d01000085184d000008588590e0001f01d01a010000856801d0100008538210000085880301000084d801de000084e8180e490c))))) (unpack 100 0x0)) (unpack 100 0x2)))) (unpack 100 0x0)))
    (.cut .c 0 (.cut .t 1611 (.cut .s 0 (unpack 100 0x000d6) (.cut .t 1578 (.cut .t 1529 (unpack 100 0x0) (.cut .s 0 (unpack 100 0x001f7003d75a001f7003d75acc010000628800011701a00117001f4abc01000062381f0000062582b0e0001170100006248f00006258001000061f8be260c01000061e80001e0100006088e000060e8180c) (unpack 100
    0x0001c01f01a01c01000061e80001c01f01a0001f4a7c01000061881d0a220e0010000619800100006158be180c0100006148630000062080003570100006038001a4e15000006048210c))) (unpack 100 0x0))) (unpack 100 0x0)) (.cut .t 2087 (.cut .t 1911 (unpack 100 0x0) (.cut .s 0 (unpack 100 0x000d6) (.cut .s 0 (.cut .t 2032 (.cut .t 1934
    (unpack 100 0x0) (.cut .b 0 (unpack 100 0x050100007c0801d0100007be80001d01f0100007b8805100007b68bd1e000007b982a0e0100007b5850000007c180001770100007978031000078f8be1c000007988280d) (.cut .c 0 (unpack 100
    0x00001f4c0100007c380001f4a7c0100007c180001c0100007b98e00007bb8180e0000d70100007ba8f00007bb8000137500007b28fe2a0c0100007b1878000007c48) (.cut .t 2009 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x0000100007e38bd0100007e2818000007e68030100007dd800100007da8bd18000007de8240e) (unpack 100
    0x000001e4c7daf001d01f7c001375a01c0100007ee80301a01a0001f4a7c100a150d0100007ea800001c01c7d001c01c01d01c01d100f01c01a01c0100007e580001c01f01c0100007e3801c170a1c0d0100007e185b000007e78670e)))))) (unpack 100 0x0)) (.cut .t 2014 (.cut .b 0 (unpack 100
    0x000004975a8d0100007ad80001d400007a88ee0100007a582f000007b0800010000786800017701000077e8fa120e210000078782d0d) (.cut .c 0 (unpack 100 0x00001f4c0100007b280005375a8c0100007b08000257001175a31a031a4c0100007a881f000007ab82b0e0001170100007a98fa01e150c0100007a1877000007b38) (unpack 100
    0x301a30001d4f7aac0100007dc800013701a01a0001f4a7c140a190d0100007d8800001d4f001d01f7c0100007d580001d01f7aac01a0301a01c700007d28110d0100007d0848000007d68540e0001d0100007d18e00007d580001d01f01a0100007cb80001f400007c98ed24000007cd8300e4c0c0100007c88))) (unpack 100 0x0))))) (unpack 100 0x0))))) (.cut .s 0 (.cut
    .s 0 (.cut .c 0 (unpack 100 0x00001f64190100005c0812000005ed830100005ff800001a4c0100005f98110a160e000100005fa8ba01e110c0100005f680001e400005e68ec0100005e085e0980000006008) (.cut .t 1963 (.cut .t 1822 (unpack 100 0x0) (.cut .s 0 (.cut .t 1872 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x00013701000077f801d01000077d80001d400007788ee010000775836000007808000001f400007518ee110000075881d0d) (.cut .c 0 (unpack 100 0x00001f4c01a01c01000078080002b701a01c0100007788150000077a8210e001a0001f400007728ee140c01000077185e000007828) (.cut .t 1942 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x0001d01f01a01a0001f400007a08ed01000079f827000007a38030100007998000257500007978fd1c0000079a8280e) (unpack 100 0x002570100007aa8030100007a88b00007a98150c001a01c7d0100007a68000001d4f7c0100007a280001170100007a08f00007a18190c00000d75a8a01ced01000079e84b000007a38570e)))))) (unpack 100 0x001f6419))) (unpack 100
    0x0))) (unpack 100 0x000116000d6592190100006db8190000075d8000116000d659219f00005d08190d)) (.cut .s 0 (unpack 100 0x0000176219010000686812000006fb80013659250000070880001762190013659f000059b8190d) (.cut .c 0 (.cut .t 1385 (.cut .s 0 (unpack 100
    0x0001f4c01000056880004770100005658f00005668190e0004770100005658f0000566801e1c0c010000561803010000553801e010000550818000005548240c) (unpack 100 0x00001375a0001375a8c01000055180001c01000054e8e000054f8180e001a0000d75000054b8fe150c01000054a85b00000553800000100005398baee110000053e81d0c001d659)) (unpack 100
    0x0)) (.cut .t 1724 (.cut .t 1616 (unpack 100 0x0) (.cut .s 0 (.cut .t 1654 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x00011701a01d0100006988000477010000694800100006928bd1c0a210e0100006918440000069a80000d701000067b801e120000067c81e0d) (.cut .c 0 (unpack 100
    0x0351a01a001a4c01000069a800001f4c0100006958110a160e001a01e7c0100006908440000069d8) (.cut .t 1709 (unpack 100 0x0) (unpack 100
    0x001d70100006bb8001d70017731a51ab00006bb8190c05100006b9801ced0100006b88000117002f75a00117002f75acc0100006b480002970100006b380003b75a8c19000006b48250d01a50000006b685c0e0001170100006b5803100006b38bd0100006b2826000006b680351a01d700006af8110e470c))))) (.cut .s 0 (unpack 100 0x001d6) (.cut .t 1688 (.cut .b 0
    (unpack 100 0x0001d010000676805010000672801de00006738180e0100006708340000067880000100006568bee000065b8180d) (.cut .c 0 (unpack 100 0x00001c4f01a0001f4a7c01000067880001a01c0100006738110000067581d0e000100006738ba01e110c01000066e85d0000067a8) (unpack 100
    0x0000d701a01abc001a01c7d01000069580003b701a01c01a00001f4c700006908110d01000068f82d000006938390e0001f31a01d01000069081400000692800013701000068c8051000068a8bd1c0000068d8280e4c0c0100006898))) (unpack 100 0x0))))) (unpack 100 0x0))))))) (unpack 100 0x0)), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_23 : Covered 5 13 ⟨⟨4,4⟩,⟨8,0⟩,⟨4,0⟩,⟨2,0⟩,⟨2,0⟩,⟨319,364⟩,⟨409,4826⟩⟩ :=
  bisect .s 340 node_13_21 node_13_22

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_24 : Covered 5 13 ⟨⟨4,4⟩,⟨8,0⟩,⟨3,3⟩,⟨2,0⟩,⟨2,0⟩,⟨319,364⟩,⟨409,4826⟩⟩ := by
  refine ⟨(.cut .s 0 (.cut .t 488 (.cut .s 0 (.cut .s 0 (unpack 100 0x00031a031a4c031a01c7e0100001de800001a4e7aac29000001e0821900116590100001db849000001e380001f70100001e68f00001e78000117001775a00117001775ace31a1d0a220c4190100001e284c09) (.cut .s 0 (unpack 100
    0x000001c4e0100001d8803001d75a3001d75a8e12000001d881e0c33000001d980017659500001f4c7eaa0100001dc80001f000d75a0000d75a8e150a1a0c0100001d983f090100001d6893000001de8) (unpack 100
    0x000011701a01a00002575a0002575a8e120a170c260a0029701a0100001d4800001175a0001175a8e120a170c0100001d183709002970100001d58031a4c0100001d381f090100001ce893000001d68))) (.cut .s 0 (unpack 100 0x0023501a0100001ca8e00001cc80001170100001c88fa120c2e09001d6590100001c6844000001cd8400116590100001cb8120966000001d08)
    (unpack 100 0x0030100001bd800001f4e7aac170a0013659001f6590100001bb834000001c1802000d659001f01c01e0100001c680001a001a4eaadc01a26090100001bf83c000001c784809))) (unpack 100 0x0)) (.cut .t 446 (.cut .s 0 (.cut .s 0 (.cut .s 0 (unpack 100
    0x00001c01f01e01c0100001b88170a01c001c01f01e01c00001f4e7caa0100001ba800001f4e0100001b88110a160c3d090100001b686a000001bc8301a01a00001f4e700001bb8110c0100001ba82609) (unpack 100
    0x00001f01e01c001775a01a14000001b4800100001b18bc001f751a0100001b480001770100001b28fa120c28090100001b0863000001b6800000d7001175ace000d7001175a000d7001175ace1a0c001f75a0001f75a8c0100001b5848000001b885409)) (unpack 100
    0x00001c01f01e01c31a01a13000001ac800001f4e700001a98110c0001c4f01e01c00001f4e7caa0100001ab80001e01a7aac2f090100001a8871000001ad8000d659002001e01c0100001b080001e01a7aac1d090100001ad82c000001b180017731a0017731a8c01a01c0100001b0822095e000001b386a09)) (.cut .s 0 (unpack 100
    0x000116000d659219f00001a6800001f64190100001a4812000001a88001e01c0100001a88031a4c0100001a68210943000001a984f09) (unpack 100 0x00001f01e01c001775a001d75a180000019b801c001d6590001e4c31a01000019b800001f4e01000019a8110000019b81d0c3509670000019d8000176219800001a0800136591909))) (unpack 100 0x0))), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_25 : Covered 5 13 ⟨⟨4,4⟩,⟨8,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨319,364⟩,⟨409,4826⟩⟩ :=
  bisect .c 3 node_13_24 branch_13_23

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_26 : Covered 5 13 ⟨⟨4,4⟩,⟨8,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨319,364⟩,⟨193,408⟩⟩ := by
  refine ⟨(unpack 100 0x0), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_27 : Covered 5 13 ⟨⟨4,4⟩,⟨8,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨319,364⟩,⟨193,4826⟩⟩ :=
  bisect .t 408 node_13_26 branch_13_25

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_28 : Covered 5 13 ⟨⟨4,4⟩,⟨8,0⟩,⟨4,0⟩,⟨2,0⟩,⟨2,0⟩,⟨365,392⟩,⟨874,1678⟩⟩ := by
  refine ⟨(.cut .s 0 (.cut .s 0 (.cut .t 1248 (unpack 100 0x0) (.cut .s 0 (.cut .c 0 (unpack 100 0x02002f701000053c80001d70100005388fa120e001000053880001f400005368ee1b0c01000053580001e400005288ec010000525868096d0000053d80025659) (.cut .s 0 (unpack 100 0x00256) (.cut .t 1655 (.cut .t 1556 (unpack 100 0x0) (.cut .s 0 (.cut
    .t 1590 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x0001d010000656800010000652801de00006538180e0100006508340000065880001000063b80002f7500006378fe1c0000063c8280d) (.cut .c 0 (unpack 100 0x03010000658800003b75a01c010000653815000006558210e0003b70100006538f0000654801e1c0c01000064e85a000006598) (unpack 100
    0x30100006768000001f4a7caadd01000067380001770100006708001770100006708fc001773002575a80000670801c190d3d000006718490e01000066e8000177010000670801d01000066e8000002f75a8db000066b8150e35000006718410c0100006688)))) (unpack 100 0x2))) (unpack 100 0x0)))) (.cut .c 0 (unpack 100
    0x02000d659800005008000136000d7010000520800011701000051d8f000051e8190e001a01e7c010000519800017701000050d80002f75000050a8fe200000050e82c0c01000050987909820000052188e09) (.cut .s 0 (.cut .t 1613 (.cut .t 1519 (unpack 100 0x0) (.cut .s 0 (.cut .t 1552 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x0000d701a001175a0001175a8d01000062d80001d01f001f75a003d75a01d180000062b8240e01000062885500000630800010000614801ee00006158180d) (.cut .c 0 (unpack 100 0x00013701000063080301a01a001a4c01000062a8170000062d8230e001a01e7c010000626849000006318) (unpack 100
    0x0017701000064c800177001d01f01000064b8110000064c8210c0001c01f31aaa01c100d010000649800025701a01c01a000137000d75a00137000d75acc1a0a1f0d310a360e01000064480001d01f001375a01d0100006458000001175a8db00006418150e34000006478400c01000063f8)))) (unpack 100 0x00136))) (unpack 100 0x0)) (unpack 100
    0x02000d6590100005d58120000061c8))))) (.cut .t 1536 (.cut .t 1171 (unpack 100 0x0) (.cut .s 0 (.cut .c 0 (unpack 100 0x00017603001175a01c0100004e6800025731a0025731a8c0100004e381c000004e58280e030100004e38ba01e110c0100004e08000100004d58000297500004d38fe1c000004d68280c0100004d2896000004e88a209419ae000004ee8)
    (.cut .t 1451 (unpack 100 0x0) (.cut .s 0 (unpack 100 0x4) (.cut .s 0 (.cut .t 1526 (.cut .t 1472 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x0000d70100005dc803100005da8bd01a0001d400005d88ee0100005d6839000005dd80001d70100005c4801e12000005c581e0d) (.cut .c 0 (unpack 100
    0x0002b70100005dd80002970100005d88fa120e00100005d8805100005d58be180c0100005d484b000005de8) (unpack 100
    0x0003b70100005f58fc003b7301a400005f580001f4a7c1b0d0100005f3800001d4c001c01d01caf000d75a0000d75a8c01a000002975a8cbaed370a3c0e0100005ee80000d701a000d7001f4abd0100005ef800001a4d7aae2b000005f18370c0100005ea8)))) (unpack 100 0x0)) (unpack 100 0x00176))))) (.cut .c 0 (unpack 100
    0x02000d659800004b48000116002b701a002b701a8c0100004c880000d70100004c68f00004c78190e001a000177500004c48fe150c0100004c380000d70100004b8801e12000004b981e0c0100004b68880991000004ca89d09) (.cut .s 0 (.cut .t 1483 (.cut .t 1420 (unpack 100 0x0) (.cut .s 0 (.cut .t 1432 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x0000d701a31a01d01a03100005ae8be0100005ad828000005b380001f01000059b801e110000059c81d0d) (.cut .c 0 (unpack 100 0x00001c4f000d75a0000d75a8c0100005b280002b7003575a002b7003575acc0100005ae824000005b08300e0003570100005ae8fa01e150c0100005ab879000005b48) (unpack 100
    0x0001d01f004375a01a110c001a01c7d0100005c8803001f75a01c01a000177001d75a00177001d75acc1a0a1f0d01a34000005c88400e0001770100005c58f00005c6800001d4f01a01dd00005c28170e340c0100005c08)))) (unpack 100 0x00116))) (unpack 100 0x0)) (unpack 100 0x02000d659010000567812000005ab8))))) (unpack 100 0x0))) (.cut .s 0 (.cut
    .t 1428 (.cut .s 0 (.cut .t 1152 (unpack 100 0x0) (.cut .c 0 (.cut .t 1188 (.cut .s 0 (unpack 100 0x0001c01c01e01c01c01c130f01c0100004a3800001c4f01c0100004a08140a190e00100004a0801eec01000049e80001f0100004938000297500004918fe010000490829000004948350c) (.cut .s 0 (unpack 100
    0x0301000049880001f01c0100004968110000049781d0e001a0001f400004948ee140c01000049384e00000499800001a4e0100004868110000048981d0c) (unpack 100 0x00035701a00357001f4abc01000049380002970100004908fa120e0002970100004908fa01e150c01000048e858000004958000003d701a8abee00004858180c))) (unpack 100 0x0)) (.cut .t 1355
    (unpack 100 0x0) (.cut .s 0 (.cut .t 1380 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x0001d01000057b803003b75a3003b75a8d120000057981e0e01000057783a0000057d80001d701000056780001f400005658ee1f0000056882b0d) (unpack 100
    0x5003575a5003575a8c01a00001c01c7f01a001a4c130a180d01a003001375a8c01a001a4d140a190e01000058d800013701a0013701a8d01000058d80001d4000058b8ee2c0000058f8380c010000589800001f4c01000057d80001c0100005798ea110e0010000579801eec0100005768400000057e84c0d))) (.cut .s 0 (.cut .t 1413 (.cut .t 1366 (unpack 100 0x0) (.cut
    .b 0 (unpack 100 0x0000d701000056d80501000056a8001a4d110a160e0100005688330000056e80001e400005598ed) (.cut .c 0 (unpack 100 0x000177001175a01c01000056e800029701000056b8f000056c8190e001a0001d7500005688fe150c010000567859000005708) (unpack 100
    0x0301a4c01a000043751a8cbaed01000058180001170100005808001170001c4f01a0001f4a7c13000005808230d01a39000005818450e000001f4a7d01000057e8140a0001d4000057d8ee290c01000057b8)))) (unpack 100 0x0)) (.cut .t 1406 (.cut .b 0 (unpack 100
    0x00004775a0004775a8d01000056580001f701000056380001f4a7d180a1d0e01000056184700000567800001e4f01000055280001f01000054f8e00005508180e2d000005538390d) (.cut .c 0 (unpack 100 0x0001d7010000567800001f4c0100005648110000056581d0e0001f0100005648e0000565801e1b0c010000560859000005688) (unpack 100
    0x00001d4c7f01000057d8001000057d8bc0001775a01cbd01000057b800001c01c7d01c01f31a031a4c003b75a0003b75a8d2a0a2f0e010000577803003b75a3003b75a8d0100005778030100005758001a4d110a160e36000005798420c0100005738))) (unpack 100 0x0))))))) (.cut .t 1392 (.cut .t 1110 (unpack 100 0x0) (.cut .c 0 (.cut .s 0 (unpack 100
    0x00003b701000047b80001c0100004788ea110e0010000478801eec010000476800001000046a8bee000046d8180c01a5d0000047c8301000048980001370100004878f00004888190e00002b75a8a01eec01000048580000d701000047a801e120000047b81e0c01000047886e09db0000048a8) (unpack 100
    0x000013701000046880001c01f01caade01a00001a4e7aac0100004638370000046980002f701000045a8001a4e150000045b8210c4196b000004778)) (.cut .s 0 (.cut .t 1323 (unpack 100 0x0) (.cut .s 0 (.cut .t 1345 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x0531a531a4d010000557800002f701a8dbaee01000055482e0000055980003d7010000545801e120000054681e0d) (.cut .c 0 (unpack 100 0x000257003575a01c01000055980001770100005568f00005578190e001a00100005538be110c0100005528550000055b8) (unpack 100
    0x00177001175a01c000d75a0000d75a8d01000056d800029751a0029751a8c01a0301a301a4caadd240a290e01000056880501000056a8001a4d01a0001d701a01dbaee240a290c0100005668)))) (.cut .t 1371 (.cut .b 0 (unpack 100 0x0003d701000054580000d75a8d01a03100005418be01000054083300000546800001a4e700005318110d) (.cut .c 0 (unpack 100
    0x0003d701000054580001f701a001f7001f4abc01000054181f0000054382b0e0001f0100005418ea0001f4000053f8ee210c01000053e86d000005468) (unpack 100
    0x00257003575a51a051a4c051a01c7d01a000177002f75a00177002f75acc00177002f75a01cfd2b000005578370e01a0002f7010000555800001d4f0100005528001a4d170a1c0e2f0000055683b0c0100005508))) (unpack 100 0x0)))) (.cut .t 1364 (.cut .t 1298 (unpack 100 0x0) (.cut .s 0 (unpack 100 0x4) (.cut .t 1344 (.cut .b 0 (unpack 100
    0x0001d010000529800031a4d7aae0100005268240000052b8000001370100005158f00005168190e1e0000051882a0d) (.cut .c 0 (unpack 100 0x0001a0001f4a7c01000052b80001c0100005288ea110e001000052880001f400005268ee1b0c0100005258550000052d8) (unpack 100
    0x0047701a004770001d4f7aec31a031a4d01000053d80002f751a002f751a8c01a0001a001a4caadd240000053d8300e01000053980501000053b8001a4d01a00001a4d700005388110e290000053c8350c0100005368))) (unpack 100 0x0)))) (unpack 100 0x0))))) (unpack 100 0x0))) (unpack 100 0x0)) (.cut .t 1331 (.cut .t 1060 (unpack 100 0x0) (.cut
    .s 0 (.cut .c 0 (.cut .t 1120 (.cut .s 0 (unpack 100 0x0001f4c01000045f80301000045d8b000045e8150e001a0002f75000045b8fe150c01000045a8005002975a8eb00004518150c01000044f8) (unpack 100
    0x001f6000357002f75a01000045a80001c0100004588ea110e0010000458801eec01000045680001f01000044d801e110000044e81d0c01000044b8700000045c87c09)) (unpack 100 0x0)) (.cut .t 1269 (unpack 100 0x0) (.cut .s 0 (.cut .t 1289 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x0001f001175a0001175a8d01000051d80301a3001f4a7dda100e01000051a83d0000051f80000d701000050c801e120000050d81e0d) (.cut .c 0 (unpack 100 0x0301000051f800001f4c01000051c8110000051d81d0e0001f01000051c8e000051d80003b7500005198fe290c010000518863000005208) (unpack 100
    0x031a031a4c01a0001c4a7d01a000117000d75a00117000d75acc01a001a4d230a280e01000052d80000d701a000d701a8d01000052d800001d4f01000052b8051a4d170a1c0e3c0000052f8480c0100005298)))) (.cut .s 0 (.cut .t 1325 (.cut .t 1283 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x0003b7004375a003b7004375acd0100005178000013731a8dbaee01000051483e000005198000001f4a7ea00005068140d) (unpack 100
    0x001a001a4c31a031a4d01a00001d01f7c01a00001f4c7aad19000005298250e010000527800001f4d01000052780051a051a4daade200a250c01000052480000d7003b75a000d7003b75acc01000051880001f01c0100005168110000051781d0e001a01e7c0100005138580000051a8640d))) (unpack 100 0x0)) (unpack 100 0x001f6))))) (.cut .c 0 (.cut .s 0 (unpack
    100 0x0200001f01a0001f4a7c01a130000044d81f0e0001f01000044b8e000044c801e1b0c01000044980001e400004408ec01000043e867096c0000044e8) (unpack 100 0x00000d701000043580002570100004328fa120e0002570100004328fa01e150c01000043084800000436800001a4e700004288110c000d65970000004398)) (.cut .s 0 (.cut .t 1306 (.cut .t 1252
    (unpack 100 0x0) (.cut .s 0 (.cut .t 1265 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x0531a531a4d01000050580003d701a01a0001f4a7d14000005058200e010000502842000005078050100004f5800100004f28be18000004f68240d) (.cut .c 0 (unpack 100
    0x00001f4c010000507803003d75a3003d75a8c01000050481c000005068280e0003d70100005048f0000505805100005018be260c010000500871000005088) (unpack 100 0x000d7003b75a000d7003b75acc000d7003b75a01cfd010000518800043701a01c001375a0001375a8d1c000005188280e01a0001370100005158005001f4a7daade1e0000051682a0c0100005118))))
    (unpack 100 0x2))) (unpack 100 0x0)) (.cut .t 1278 (.cut .t 1230 (unpack 100 0x0) (.cut .s 0 (unpack 100 0x000d6) (.cut .t 1272 (.cut .b 0 (unpack 100 0x000025731a8d0100004e3800002b75a0002b75a8d120a170e0100004e083a000004e580001f0100004d48001a4e14000004d58200d) (.cut .c 0 (unpack 100
    0x000100004e580000d70100004e28fa120e0000d70100004e28fa01e150c0100004e0844000004e68) (unpack 100 0x000d7001375a000d7001375acc51a051a4d01a00004375a0004375a8c31a031a4d1b0a200e0100004f280004370100004f38001a4d01a0002f751a002f751a8d120a170e33000004f483f0c0100004ef8))) (unpack 100 0x0)))) (unpack 100 0x0))))))
    (unpack 100 0x0)))), ?_⟩
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_29 : Covered 5 13 ⟨⟨4,4⟩,⟨8,0⟩,⟨4,0⟩,⟨2,0⟩,⟨2,0⟩,⟨393,425⟩,⟨874,1678⟩⟩ := by
  refine ⟨(.cut .s 0 (.cut .s 0 (.cut .t 1255 (.cut .s 0 (.cut .c 0 (.cut .t 1065 (.cut .t 1030 (unpack 100 0x0) (.cut .s 0 (unpack 100 0x00010000420800011701000041f8f00004208190e000257003b75aca0003b75000041e8fe200c01000041d80001e0100004138e00004158180c72000004218219) (.cut .s 0 (unpack 100
    0x0003b701000041d8003b7501a5001f4a7c01a100000041d8200e001a01e7c010000419800002f75a0002f75a8e01000040f81c000004118280c720000041e8) (unpack 100 0x0000001f4c0100004148110000041581d0e000100004138b000041480001f400004128ee250c01000041180001f0100004098001a4e140000040a8200c79000004168)))) (unpack 100 0x0)) (.cut .t
    1190 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (unpack 100 0x2) (.cut .t 1245 (.cut .t 1208 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x0001f0100004ca8001a4d01a000000d75a8dbaee0100004c6831000004cb8000137000d75a01ef00004ba8190d) (unpack 100
    0x3000d75a01c01a00003b75a0003b75a8c120a170d0100004d980001c01a001a4dd00004d98170e0100004d7800001f0100004d78ed001a01d7e1a000004d88260c0100004d5800011701a0011701a8c01a0001c01f01ca00004c98140e01a00001a4e7aac0100004c5846000004cc8520d))) (unpack 100 0x0))) (.cut .s 0 (.cut .t 1239 (.cut .t 1202 (unpack 100 0x0)
    (.cut .b 0 (unpack 100 0x00001d4f001375a0001375a8d0100004c4800011731a01dbaee0100004c183c000004c68000100004b5800100004b38be18000004b68240d) (unpack 100
    0x0001d4c01f01c01a0001c4a7d0100004d580001f01a0001d01f7aac01a00029751a0029751a8c120a170d31000004d583d0e0100004d18000029751a8d01a00100004d08be1b0a200c0100004cf8000001770100004c38f00004c48190e001a01e7c0100004c0831000004c683d0d))) (unpack 100 0x0)) (.cut .t 1229 (.cut .b 0 (unpack 100
    0x003001375a8d01a0000d7001775a000d7001775acd1a0a1f0e0100004b783b000004bb8030100004ab8050100004a88baee1b000004ac8270d) (unpack 100
    0x5001175a5001175a8c01a00001f4c7aad01a0002b701a002b701a8c01d150a1a0e0100004c880001f01d0100004c8800001f4d700004c68110e260a2b0c0100004c5800001c01c7f01a0001f4a7c0100004bb80000d70100004b88fa120e0000d70100004b88fa01e150c0100004b6859000004bd8650d)) (unpack 100 0x0)))))) (.cut .c 0 (.cut .t 1043 (.cut .s 0 (.cut
    .t 1019 (unpack 100 0x0) (.cut .s 0 (unpack 100 0x301a301a4c01000041180001c01f01c010000410814000004118200e001a01e7c01000040e8000001175a8e010000404815000004068210c) (unpack 100
    0x0501000040a8000100004088b00004098150e0001f0100004088e00004098000357500004078fe290c01000040685b0000040b8050100003fe8500100003fd8b00003fe8150e24000003ff8300c))) (unpack 100 0x000136000177501a400003ff8120e001a01e7c0100003fd80001e0100003f38e00003f58180c46090100003ee859000004008)) (unpack 100 0x0)) (.cut .t
    1224 (.cut .t 1158 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (.cut .t 1188 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x00001f4d0100004b580001a001a4daade0100004b282a0a0002970100004a68031a4e15000004a78210d) (.cut .c 0 (unpack 100
    0x00017731a01c0100004b6800001f4c0100004b4811000004b581d0e000100004b38ba01e110c0100004b1855000004b88) (unpack 100 0x0001d4c01f000d75a0000d75a8c01a001a4d01a0001370100004c480013700177001175a00177001175acc1a000004c482a0d3d0a420e0100004c28000177001175a00177001175acd01a0001d400004c18ee2d0a320c0100004c08)))) (.cut
    .t 1214 (.cut .t 1178 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x00043731a01d0100004ab800001d4f51a051a4d100a150e0100004a8838000004ad80501000049d8001000049b8be180000049e8240d) (unpack 100
    0x001d70100004bd8001d7001c01f01a01cd00004bd81b0d01a03001375a3001375a8c000d75a0000d75a8d230a280e0100004b88000137000d75a01d01a00017731a01dbaee220a270c0100004b680001c0100004ad800001f4c0100004aa8110a160e0051a400004aa801e110c0100004a8847000004ae8530d))) (unpack 100 0x0))) (.cut .s 0 (.cut .t 1199 (.cut .t 1165
    (unpack 100 0x0) (.cut .b 0 (unpack 100 0x0501000049d85002b7001375a01a001a4d150000049d8210e01000049a83a0a0000d701000048f801e120000049081e0d) (unpack 100
    0x501a5001c4a7d0100004ad800043731a0043731a8c01a00001f4c7aad21000004ad82d0e0100004aa8000051a400004aa8ed051a01d7e1a0a1f0c0100004a880001c01f001775a01c01a0002b75000049d8fe01a0002b701000049c801e120000049d81e0c010000499854000004a08600d))) (unpack 100 0x0)) (unpack 100 0x00136)))) (unpack 100 0x0)))) (unpack 100
    0x0)) (.cut .t 1180 (.cut .s 0 (.cut .c 0 (unpack 100 0x000025600116590100003d3816000003e980001f01a001a4c0100003eb800035701a00357001f4abc000d75a1c000003eb8280e0001f000d75aba01e110c0100003e8862000003ed800003d70002f75a800003df8160e1b000003e08270c4190100003dd8a609cc000003f38) (.cut .t 1124 (unpack 100 0x0)
    (.cut .s 0 (.cut .s 0 (unpack 100 0x4) (.cut .t 1171 (.cut .t 1138 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x003003d701a800004828120d0001f4a01dae01000048082d000004838000001f4a7ea00004758140d) (.cut .c 0 (unpack 100
    0x0001c01c01f01a01c010000483800100004818be01000048080001f0100004808031a4e140a190c01000047e858000004858) (unpack 100 0x0017701a00177001f4abc002975a0002975a8d01a00000d7001d75a000d7001d75acc1a0d1f0a240e01000048e80000d7001d75a01d01a00001d4f001175a0001175a8d180a1d0e330000049083f0c01000048c8)))) (unpack 100
    0x0))) (unpack 100 0x002560011659)))) (.cut .c 0 (.cut .t 991 (.cut .s 0 (unpack 100 0x0001c01f01c0100003d880001c01f31a031a4c10000003d881c0e001d7500003d680001d7500003d68fc0100003d585d000003d9800000d7002970100003cc8f00003cd81d0e22000003ce82e0c2190100003ca8) (unpack 100
    0x00002970100003cc800001f4c0100003ca811000003cb81d0e0501a4a0001f400003c98ee170c0100003c8855000003cd80000100003c08bee00003c18180c4190100003be88a000003d08)) (unpack 100 0x0)) (.cut .t 1153 (.cut .t 1096 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (unpack 100 0x2) (.cut .t 1144 (.cut .t 1113 (unpack 100 0x0) (.cut
    .b 0 (unpack 100 0x0001370100004688001370001d4f01a01dd000046881b0e01000046683800000469800035701000045b801e120000045c81e0d) (unpack 100
    0x0301a3001f4a7c01a100d001a0001f01c7aad100e01000047580051a051a4d010000474800001a4d7aae200000047682c0c01000047180001c01c01c01f01a01c001375a01e01a0001f01000046780002975a8e180a1d0c01000046584b0000046b8570d))) (unpack 100 0x0))) (.cut .s 0 (unpack 100 0x4) (.cut .t 1128 (.cut .b 0 (unpack 100
    0x0001d01000045880002b751a01db00004588150e0100004568310000045980001f01000044c80000d7001775acafe1f0000044d82b0d) (unpack 100
    0x001a001d01f01aac0001f4a01cad01a00029701a002970001f4c7aed180a1d0e01a00001a4d01a0501a01d7aae16000004658220c010000461800025701000045980002b75a8e01a0002b701000045780001775a8e19000004588250c01000045584f0000045a85b0d)) (unpack 100 0x0))))) (unpack 100 0x0)))) (unpack 100 0x0))) (.cut .s 0 (.cut .t 1116 (.cut .s
    0 (.cut .c 0 (unpack 100 0x002001c01a31a031a4e0100003b8800001f4e700003b88110c0100003b7800001a4e0100003ae811000003b081d0c5a090100003a8869000003bb800176001d6590100003b0816098f000003c48) (.cut .t 1066 (unpack 100 0x0) (.cut .s 0 (unpack 100 0x00176001d659) (.cut .s 0 (.cut .t 1104 (.cut .t 1075 (unpack 100
    0x0) (.cut .b 0 (unpack 100 0x00001d4f003d75a0003d75a8d31a031a4e01000043f82b0000044280000d70100004358051a4e15000004368210d) (unpack 100
    0x00029701a8c0029701a01cbd01a00001c01f01cadda100e01000044d80001f01a0001f4a7d01000044c8003000d75a8dbaee2a0000044e8360c010000449800001f4c01000044280003d70100004408f00004418190e001a01e7c01000043e8410000044384d0d))) (unpack 100 0x0)) (unpack 100 0x2))))) (.cut .c 0 (.cut .t 946 (.cut .s 0 (unpack 100
    0x00001f4c0100003ac80000d75a8e01a0000d70100003aa8001a4e15000003ab8210c0100003a88030100003a28051a4e11000003a381d0c0100003a0878000003ad80035701a00357001c01f01caa110e01a000001f4a7eaadc0100003ae80001e400003a88ec0100003a685309) (unpack 100
    0x020001f4c0100003a48031a4e01a030100003a28051a4e11000003a381d0c0100003a080001f01000039a8001a4e01a170000039b8230c6c0901000039587b000003a58)) (unpack 100 0x0)) (.cut .t 1093 (.cut .t 1041 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (.cut .t 1064 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x0001d01000043680000d731a000d731a8d120000043681e0e01000043483a0000043780001f01000042a801e110000042b81d0d) (.cut .c 0 (unpack 100 0x00001f4c01000043780000d70100004358f00004368190e0000d70100004358f0000436801e1c0c010000433858000004388) (unpack 100
    0x0001175a001f001175abc0001175a01cbd0100004438000001d4c7f01a001a4c003d75a0003d75a8d24000004438300e01000044080001f003d75a0003d75a8d01a00301a4d7aae24000004428300c01000043e8)))) (.cut .t 1086 (.cut .t 1057 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x000001f4a7d01a00001f4d7aae01000042d823000004308000297010000423801e120000042481e0d) (.cut .c 0 (unpack 100 0x000001f01c01000042e8110000042f81d0e001a0001375000042d8fe150c01000042c845000004308) (unpack 100
    0x001f01c01000043d80000d731a000d731a8c120000043d81e0d01a0000117001f75acc00117001f75a00117001f75acc1a0d2d0a320e010000439800011701000043a8001a4d01e180a1d0c0100004388)))) (unpack 100 0x0))) (.cut .s 0 (.cut .t 1075 (.cut .t 1047 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x03001775a3001775a8d01a000297001d75a00297001d75acd1a0a1f0e0100004228420000042680001f701a001f7001f4abe15000004198210d) (unpack 100
    0x00257001d75a00257001d75acc01a00001f4c7aad01a00001a001a4cadda100e01000042e80001a0001f4a7d01a0001d4a7e190a1e0c01000042d8030100004258300177002975a00177002975acc01a1d000004258290e001a01e7c01000042184b000004268570d))) (unpack 100 0x0)) (unpack 100 0x2)))) (unpack 100 0x0)))) (unpack 100 0x0)) (.cut .t 1061
    (.cut .s 0 (.cut .c 0 (unpack 100 0x0001364190001370100003948001a4e00002f75a8a01eec01000039180000297001375acef000038b8190c010000389856000003958001c01f01c01a01e01a0001e4a7c0100003968005000d75a8eb00003908150c01000038e84909af09bb0000039a8) (.cut .t 1016 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (.cut .t 1033
    (unpack 100 0x0) (.cut .b 0 (unpack 100 0x0001a01d01a0001d4a7e01000041581d0000041880000d701000040b80001f4a7e180000040c8240d) (unpack 100
    0x00177002975a00177002975acc01d01000042380001d751a001d751a8c01a001a4d1b000004238270e010000420800001f4d01000042080000117002575acdf00004208190e2e0a330c01000041e800001a4e001a0001f400004158ee140c010000414829000004188350d))) (.cut .t 1054 (.cut .t 1027 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x0001f01d01000041080002f731a01db00004108150e01000040e8340000041180001f0100004058031a4e14000004068200d) (unpack 100
    0x003b751a003b751a8d01a000001d4c7f01c01a00001f4c7aad1c0a210e01000041a80003001f75a8000041a8120d0001f75a01dbe240a290c010000418800002f75a0002f75a8e01a03001175a3001175a8e120a170c01000040d83a000004118460d))) (unpack 100 0x0))) (unpack 100 0x00136419)))) (.cut .c 0 (.cut .s 0 (unpack 100
    0x0000117001f75a00117001f75ace01a0501a5001f4a7eda100c010000382800011701a01eb000037d8150c01000037b85e00000386800297001375a002b75a0002b75a8e010000388800100003888bc010000387803100003818bc01000038085509c30000038b8) (unpack 100
    0x00001c01f01c01000037580001f75a8e01a00031a4e7aac0100003718370000037680501000036c8001a4e110000036d81d0c00256592196e0000037e8)) (.cut .s 0 (.cut .t 1040 (.cut .t 1007 (unpack 100 0x0) (.cut .s 0 (.cut .t 1014 (unpack 100 0x0) (.cut .b 0 (unpack 100
    0x03010000403830100004038bd001a01d7e01000040182b0000040480000257000d75acef00003f88190d) (unpack 100
    0x0002f731a8c002f731a002f731a8c120d001175a0001175a8e01a000011701000040d8fd00117001f000d75ab000040d801d1c0e320000040e83e0c01000040b8000117010000404800001f4c0100004028110000040381d0e0001a4a01eac010000400846000004058520d))) (.cut .t 1033 (.cut .b 0 (unpack 100
    0x000100003fd800100003fd8bd03002b75a800003fd801d150e0100003fb83b000003fe80001170100003f18001173001375a800003f18160e29000003f28350d) (unpack 100
    0x0001f01c7d0100004088003003575a8c3003575a3003575a8c120d210000040882d0e010000406803003575a01d01a0001d4a7e17000004088230c010000405800030100003fc8b00003fd8150e0002b70100003fb8f00003fc800100003fa8be260c0100003f984e000003fe85a0d)) (unpack 100 0x0)))) (unpack 100 0x0)) (.cut .t 1024 (.cut .t 986 (unpack 100 0x0)
    (.cut .s 0 (unpack 100 0x2) (.cut .s 0 (unpack 100 0x00256) (.cut .t 1013 (.cut .b 0 (unpack 100 0x005001775a8d5001775a01dbe0100003e6822000003e880002f70100003dd8002f7001f0100003dc8e00003dd81c0e2f000003de83b0d) (.cut .c 0 (unpack 100
    0x0000d70100003e88000d75001775a5001775a8c12000003e88220e00137500003e68000177001375a00177001375ace1a0a1f0c0100003e5870000003e98) (unpack 100 0x001d701a001d7001f4abc01a001a4d01a00001d4c01f001175a0001175a8c31a031a4d24000003f38300e00137500003f0803001375a3001375a8e12000003f181e0c0100003ef8))) (unpack 100
    0x0))))) (unpack 100 0x0))))) (unpack 100 0x0)))), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_30 : Covered 5 13 ⟨⟨4,4⟩,⟨8,0⟩,⟨4,0⟩,⟨2,0⟩,⟨2,0⟩,⟨365,425⟩,⟨874,1678⟩⟩ :=
  bisect .s 392 node_13_28 node_13_29

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_31 : Covered 5 13 ⟨⟨4,4⟩,⟨8,0⟩,⟨4,0⟩,⟨2,0⟩,⟨2,0⟩,⟨365,425⟩,⟨193,873⟩⟩ := by
  refine ⟨(unpack 100 0x0), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_32 : Covered 5 13 ⟨⟨4,4⟩,⟨8,0⟩,⟨4,0⟩,⟨2,0⟩,⟨2,0⟩,⟨365,425⟩,⟨193,1678⟩⟩ :=
  bisect .t 873 node_13_31 branch_13_30

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_33 : Covered 5 13 ⟨⟨4,4⟩,⟨8,0⟩,⟨3,3⟩,⟨2,0⟩,⟨2,0⟩,⟨365,425⟩,⟨193,1678⟩⟩ := by
  refine ⟨(.cut .t 410 (.cut .s 0 (.cut .t 377 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (unpack 100 0x02000d65901000018f81200000193800013600001f4e7c010000195803002575a01ab00001958150c2d090100001918400000019684c09020050100001968b00001978150c1a0901000019482900000198800256593c09) (unpack 100
    0x02000d6590100001878120000018b8000116001f01e01c01000018d8001a4c1a0901000018982d0000018e8390900017650013701000018f8f00001908001000018e8bc260941901000018d83c0000019184809)) (.cut .s 0 (.cut .s 0 (unpack 100
    0x03001f01e01c000d75a31a031a4c00001f4e7c0100001878031a4c1a09010000185842000001888301000018883001f01e000d75ae00001888180c01000018683109830a) (unpack 100
    0x00001c01f01e01c00001c4f7e001f01e7c130a11a01c110000180834000001838419430000018580300001f4e7c010000184800001f4e7aac01000018282a000001858030001f4e7aac01000018481709510000018685d09)) (unpack 100 0x011000017d801100001808b901100001818b9)))) (unpack 100 0x011000017b8)) (unpack 100 0x0)), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_34 : Covered 5 13 ⟨⟨4,4⟩,⟨8,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨365,425⟩,⟨193,1678⟩⟩ :=
  bisect .c 3 node_13_33 branch_13_32

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_35 : Covered 5 13 ⟨⟨4,4⟩,⟨8,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨365,425⟩,⟨1679,4826⟩⟩ := by
  refine ⟨(unpack 100 0x0), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_36 : Covered 5 13 ⟨⟨4,4⟩,⟨8,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨365,425⟩,⟨193,4826⟩⟩ :=
  bisect .t 1678 branch_13_34 node_13_35

set_option maxHeartbeats 600000 in
private theorem branch_13_37 : Covered 5 13 ⟨⟨4,4⟩,⟨8,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨319,425⟩,⟨193,4826⟩⟩ :=
  bisect .s 364 branch_13_27 branch_13_36

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_38 : Covered 5 13 ⟨⟨4,4⟩,⟨8,0⟩,⟨4,0⟩,⟨2,0⟩,⟨2,0⟩,⟨426,464⟩,⟨654,1006⟩⟩ := by
  refine ⟨(.cut .s 0 (.cut .s 0 (.cut .t 838 (unpack 100 0x0) (.cut .s 0 (.cut .c 0 (.cut .t 880 (.cut .s 0 (unpack 100 0x20001f01c01aae0001f4a01eac01000036e80031a01e700003688110c01000036684209) (unpack 100
    0x00001f4c01000036780000d75a8e0000d75a01ebc01000036580002975000035f8fc01000035e84d00000368800001d70100003688fe001d70100003688031a4e150c0100003668000117500003618fc0100003608500000036985c09)) (unpack 100 0x0)) (.cut .t 969 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (.cut .t 982 (unpack 100 0x0) (.cut .b 0 (unpack
    100 0x0001f31a01d01a0001f01d7aae0100003e0823000003e380001e400003d88ed) (unpack 100 0x30100003ed83001a001f01a7c0001f4a01cad19000003ed8250e01a0001f003575a0003575a8d01a0001d4a7e21000003ec82d0c0100003e98000100003e28001a4e003d7500003e080001f003d75a0003d75a8e150a1a0c0100003df847000003e38530d))) (unpack 100 0x2))
    (.cut .s 0 (.cut .t 998 (.cut .b 0 (unpack 100 0x0001d01f01a001a4d01a001a4e0100003d780301a01e0100003ce811000003d081d0d44000003da8) (unpack 100
    0x0013701a00137001c4abd002575a0100003e3800025701a002570001f4c7aed180a1d0e0100003e280031a031a4d01a0001d4a7e160a1b0c0100003e080301a3001f4a7c01a00001c4f01caade01a00031a4e7aac2e000003db83a0d0100003d68)) (unpack 100 0x0)) (.cut .t 994 (unpack 100
    0x301a301a4d003d75a30001d4c01f01c01d003d75a17000003e18230e0100003df800003d701a8d01eea110c0100003de80031a001f31a7c01e01a0001d7000d75a001d7000d75ace1a0a1f0c0100003d4840000003d884c0d03001d75a3001d75a8e0100003d581c000003d7800001a4e700003cd8110d3d0c) (unpack 100 0x0)))))) (.cut .c 0 (.cut .s 0 (unpack 100
    0x00031a031a4e01a005001f4a7eaadc010000359803001775a01eb00003558150c0100003538490000035d8001000036280001f01c001175ae00003628180e0001175a01ebc01000036080501a01e7000035b8110c01000035985d09b6000003638) (unpack 100
    0x0203001775a01e01a0001f701a01ebaec0100003518280000035580001f01a01e01000034b8140000034d8200c5809501a01a001a4e0001f4a01eac01000035880001a001a4e010000350814000003528200c4709a80000035b8)) (.cut .s 0 (.cut .t 989 (.cut .t 957 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x051a001f51a7c051a01c7d01a00301a4c301a3001f4a7cdd160a1b0e0100003d980301a01d01a0001f01d7aae16000003db8220c0100003d880001f01c001375a01e01a0001e4a7c0100003ce827000003d28330d00013731a0013731a8e0100003cf81c0a0001f001375a01ee00003c88180d3d0c0100003c68) (.cut .t 981 (.cut .b 0 (unpack 100
    0x0001d01a00001f4d7aae0100003c781d0a0003b701a003b701a8e12000003bf81e0d) (unpack 100 0x000d701a000d701a8c000d7001c01f7a01c110d01a0001a001f01a7c0001f4a01cad190a1e0e00137500003d180001f001375a0001375a8d01e180a1d0c0100003d080501a01e01a0001e4a7c0100003c681d000003ca8290d)) (unpack 100 0x0)))) (unpack 100 0x0))
    (.cut .t 977 (.cut .s 0 (.cut .t 955 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x00001f31a031a4dde0100003c481a0a0001e400003bd8ed) (unpack 100
    0x001370100003d08001370301a4c301a301a4cad13000003d08230e000d7500003ce800137301a01d000d75a0000d75a8e18000003d08280c0100003cd80001c01f001375a0001375a8c01a001a4e01a0001f0100003c58001a4e14000003c68200c0100003c3852000003c885e0d))) (.cut .t 969 (.cut .t 941 (unpack 100 0x0) (.cut .s 0 (.cut .t 947 (unpack 100
    0x0) (.cut .b 0 (unpack 100 0x0003b701a003b7001d4abe0100003bd81f000003bf8000001f4a7ea00003b58140d) (unpack 100
    0x0001f4c01d0100003c88000001375a8c001f001375a0001375a8c150d24000003c88300e0100003c680001f001375a01d01a00001f4d7aae1d000003c88290c0100003c580000d7003b75a01a001a4e01a0001f0100003bd80001175a8e18000003be8240c0100003bb84a000003c08560d))) (unpack 100 0x2))) (unpack 100 0x0))) (unpack 100 0x0)))))) (.cut .t 961
    (.cut .s 0 (.cut .t 821 (unpack 100 0x0) (.cut .c 0 (unpack 100 0x000116001f659419f0000348800001d731a001d731a8e001775a0001775a8c01000034780001f7003575a001f7003575ace1a000003428260c0100003408610000034a80017659740000034e88009) (.cut .s 0 (.cut .t 934 (unpack 100 0x0) (.cut .s 0 (unpack 100 0x00176) (.cut .t
    957 (unpack 100 0x00257001175a00257001175acd01a00001f4c01a00001f4c7aad160a1b0e3100003b980031a031a4d031a01d7e130a180c0100003b8805003575a01a00001f4c7aae01a00001a4e7aac0100003ae830000003b383c0d00035701a0035701a8d01e0100003b081f000003b2800051a4e700003a88110d400c) (unpack 100 0x0)))) (unpack 100
    0x000116001f659419010000397819000003b98)))) (.cut .t 939 (.cut .t 805 (unpack 100 0x0) (.cut .c 0 (.cut .s 0 (unpack 100 0x000001f4c01e01000033680001a001a4ea00003368140c01000033480001f31a01e01000032e814000003308200c5a000003378000d6596d0000033d8) (unpack 100
    0x00002b701000032d8002b701000032d8fe002b7051a4000032d8051a4e180c01000032b8460000032e800100003268bc0001e010000330800031a4e700003308110c01000032e82d00000331800001f4e0100003288110000032981d0c5a09419c0000003338)) (.cut .s 0 (unpack 100
    0x0000d731a000d731a8d01a000d730001f4c7a01dd00003a381b0e5100003a1805100003a18bc0100003a0800001f4c01a00001c4f01caade01a00301a4e7aac0100003968320000039a83e0d00001f4d01e0100003988140a005000d75a8eb00003908150d320ccd000003a48000d65901000038e8) (.cut .t 927 (.cut .t 899 (unpack 100 0x0) (.cut .s 0 (unpack 100 0x4)
    (.cut .s 0 (.cut .t 925 (.cut .t 904 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x00002f75a0002f75a8d001775a0001775a8e01000039082d0000039380002b7500003898fd) (unpack 100
    0x0001f4c01a00001f4c7aad01a000001c4f01c01add100a150e01000039980001f01a0001f4a7d01a0001d4a7e1c0000039b8280c0100003988000002f7001775ac00003928160e0001775a01ebc0100003908320000039383e0d))) (unpack 100 0x0)) (.cut .t 920 (.cut .b 0 (unpack 100
    0x00001f31a031a4dde01000038c81a0000038e8000117010000385800117001f751a800003858160e29000003868350d) (unpack 100 0x301a30001f4c7aad3001f01c7a01dde01a005001375a8d5001375a5001375a8d120e210a260c01000039480000d701a000d701a8e01a00301a4e7aac01000038b82b0000038f8370d)) (unpack 100 0x0))))) (unpack 100 0x0)))))
    (unpack 100 0x0))) (unpack 100 0x0))) (.cut .s 0 (.cut .t 918 (.cut .s 0 (.cut .t 787 (unpack 100 0x0) (.cut .c 0 (unpack 100 0x0200296590017659f0000323802001f01c51a001175a0001175a8e01000032a800011701a01ebaec010000329800031a4e700003258110c01000032385e09630000032d86f09) (.cut .s 0 (.cut .t 893 (unpack 100
    0x0) (.cut .s 0 (.cut .t 897 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x0301a01d01a000297001375a00297001375acd1a0a1f0e0100003898370000038d8000001f4a7ea00003838140d) (unpack 100
    0x5010000395850013731a0013731a8d120000039581e0e01a0301000039383001f002f75a0002f75a8d15000003938210e300000039483c0c01000039180301000038c83001c01f01c01000038b8140000038c8200e000297001375aca01e120c01000038984f0000038d85b0d))) (unpack 100 0x2))) (unpack 100 0x020029659001765901000036e8190000038b8)))) (.cut .t
    894 (.cut .t 774 (unpack 100 0x0) (.cut .c 0 (.cut .s 0 (unpack 100 0x0000d70001f4c01a0001f01c7aae01a00001f4e7aac010000315800011701000030f8f00003108190c4c000003188001365963000003198) (unpack 100
    0x0000d600001c4f01c000d75a0000d75a8e31a031a4c01000031082e0000031380001f002575a0002575a8e01000030a81f0000030c82b0c6909501a5001c01f01caade01a00000d75a0000d75a8e120a170c010000311803001d75a3001d75a8e01000030c81c0000030e8280c6709dd000003158)) (.cut .s 0 (.cut .t 872 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x00136) (.cut .b 0 (unpack 100 0x0001f31a01d01a00001f4d7aae0100003708230a000117001d75a00117001d75ace1a0000036a8260d) (unpack 100
    0x00001d4c01f01c01a00001f4c7aad000d75a0001f01c000d75a0000d75a8d180000037b8240e002f75000037980002f7500003798fc0100003788740000037c800001f4c01000037280301a400003728ee001a01e7c0100003708340a390d)))) (.cut .t 888 (.cut .t 862 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x001f01c01a0001f01c7aad01e01a01a0001d0100003758000001f75a8db00003758150e27000003768330c010000373800001c01c7f01c002575a0002575a8e51a00025751a0025751a8e120000036e81e0c01000036c84d0000036f8590d00025701000036d8fa0000d7500003668fd230c0100003658) (.cut .s 0 (.cut .t 886 (.cut .t 867 (unpack 100 0x0) (.cut .b 0
    (unpack 100 0x05001375a5001375a8d31a031a4e01000036a8250000036d80001f01a01ea00003658140d) (unpack 100
    0x00001c4d01caf01c01a001a4d001f75a000001d4c7f001d01f7c001f75a0001f75a8d24000003758300e01a0001f701a001f701a8d31a001f7001f31a031a4dd000037381b0e34000003748400c0100003718005001375a8e01a003001175a8ebaec0100003698280000036d8340d))) (unpack 100 0x0)) (unpack 100 0x000d6)))) (unpack 100 0x0))))) (unpack 100 0x0)))
    (unpack 100 0x0)) (.cut .t 875 (.cut .s 0 (.cut .t 760 (unpack 100 0x0) (.cut .c 0 (.cut .s 0 (unpack 100 0x0001d600257001775a00257001775ace01a0001e4a7c01000030880001e400003048ec01000030384a09530000030b8) (unpack 100
    0x000002b701a8e002b7001f4a01eec0100002fe8250000030080001e400002f98ec000001f4c01c01c01c01f01c160e002b75a0002b75a8c0100002ff8360000030180301a3001f4a7e01a10000002fb81c0c62090011659ae000003058)) (.cut .s 0 (.cut .t 854 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x03001175a8d001d75a300117001d75ac000036a8160e0001d75a01ebc01000036880001000036280001f01c001175ae00003628180e0001175a01ebc01000036083e0000036384a0d0001f01a0001f4a7d001175a0001175a8e01000036082b0000036380501a01e0100003598110000035b81d0d580c) (unpack 100 0x001d6))) (.cut .t 868 (.cut .t 843 (unpack 100 0x0)
    (.cut .s 0 (unpack 100 0x00116) (.cut .s 0 (unpack 100 0x03002975a3002975a8d3002975a01dbe01a00035701a0035701a8e120a170c01000035c80000d701a000d7001f01c7aee01a00001f4e7aac27000003588330d01a0000d701a01d01e01000035680001f51a01e01000034e814000003508200d3c000003588480ccd000003608) (.cut .t 862 (.cut .b 0 (unpack
    100 0x00001d4f01d010000355803001775a3001775a8d120000035581e0e01000035384000000356800013701000034d80013701000034d8fe200000034e82c0d) (unpack 100
    0x0035701000035d80035700001c4f01c31add100000035d8200e51000035b800357001f31a031a4d51a051a4e160000035d8260c01000035a800010000355800100003558be03001775a80000355801e150c01000035383b000003568470d)) (unpack 100 0x0))))) (unpack 100 0x0))))) (.cut .t 858 (.cut .t 747 (unpack 100 0x0) (.cut .c 0 (unpack 100
    0x000001375a0001375a8e51a051a4c0100002f0825000002f3800035731a0035731a8e12000002ed81e0c00256590031a4e001f31a01eac0100002f680001370100002f18f00002f28190c3a0998000002f8802419400002fe8e9) (.cut .s 0 (unpack 100 0x24190100003468) (.cut .t 853 (.cut .t 827 (unpack 100 0x0) (.cut .s 0 (.cut .t 835 (unpack 100 0x0)
    (.cut .b 0 (unpack 100 0x00001d4f01a0001f4a7d01a001a4e01000034a8260000034d800002b7001f4abee00003458180d) (unpack 100 0x3001775a3001775a8d001f75a300177001f75ac00003548160e01000035280001f701a001f701a8d001f7001f4a01dee220a270c01000035180001a00001f4c7aae01a000001d75a8ebaec01000034982d0000034d8390d))) (.cut .s 0
    (unpack 100 0x00256) (.cut .t 846 (.cut .b 0 (unpack 100 0x0301000034583002b701a002b701a8d120000034581e0e0100003438370000034680501000033d8b000033e8150d) (unpack 100
    0x0013701a01a001370001f4c01a00001f4c7aad160000034d8260e01a00001d4f01d01000034b800001d75a0001d75a8d120000034b81e0e360000034c8420c01000034980301000034583002b701a800003458120e3002b701a80000345801e150c010000343844000003468500d)) (unpack 100 0x0))))) (unpack 100 0x0))))) (unpack 100 0x0))) (unpack 100 0x0)))), ?_⟩
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_39 : Covered 5 13 ⟨⟨4,4⟩,⟨8,0⟩,⟨4,0⟩,⟨2,0⟩,⟨2,0⟩,⟨465,510⟩,⟨654,1006⟩⟩ := by
  refine ⟨(.cut .s 0 (.cut .s 0 (.cut .t 840 (.cut .s 0 (.cut .c 0 (unpack 100 0x0050100002e58005001f75a8eb00002e08150c240a2190001c01f01a0001c01f7aae01a0001e4a7c0100002e880301a3001f4a7e0100002e3817000002e58230c53000002eb85f0900116001c01f01e001d75a0001d75a8c0100002ed800100002e88bc0100002e783c0945090100002de8e2000002ef8)
    (.cut .t 813 (unpack 100 0x0) (.cut .s 0 (unpack 100 0x00116000177002f75acd00177002f75a00177002f75acd1a0e31a031a4c0100003458000001f4c01aae0001f4a01eac01000033e8230a280d00001a4d001d01f01a01dde01000033e8200a01d280c0100003388a209) (.cut .s 0 (.cut .t 835 (unpack 100
    0x000d7001f75a000d7001f75acd000d7001f75a01dfe003575a0003575a8c010000340800001d731a8e001375a001d73001375a3001375a8e120000033a8220c0100003388420000033b84e0d00001d731a8d001d731a01dbe0100003398220000033b800011731a0011731a8e120000033481e0d500c0100003328) (unpack 100 0x0)) (unpack 100
    0x0501a500001f4c7daade01a50000d75a0000d75a8d0000d75a01dbe001d75a260000033d8320c01000033a800001a4e001a0001f4a7edc0100003348200000033682c0d00001f01d7e01000033581400000336803002b75a8000032f8120d360cc00000033e8219))))) (.cut .c 0 (unpack 100
    0x0000001c4f01e31a031a4c0100002d581d000002d780001f01e700002d18110c000d659000d701a000d70001c01c7faa110e31a031a4c0100002d8800001f4e0100002d48110a160c4a090100002d089d000002db82001d65900296590100002d781909c6000002e48) (.cut .t 827 (.cut .t 794 (unpack 100 0x0) (.cut .s 0 (unpack 100 0x02001d6598000033680029659)
    (.cut .s 0 (unpack 100 0x00001d01d7c01f01c31a031a4d01e01a0002b701a002b701a8e120a170c01000032c8003000d75a8e01c0100003268180a1d0d03000d75a3000d75a8d3000d75a01dbe0100003268290a01d310c0100003208a4000003308) (.cut .t 813 (.cut .s 0 (unpack 100 0x000d6) (.cut .b 0 (unpack 100
    0x000017701a8d0017701a01dbe010000321803001d75a01e001375a120000031d81e0d440a) (unpack 100 0x00011701a00117001f01c7aed01e000001f4c7daeda31000032880001f01d01e31ada100c0100003278000017701a8e001f75a00177001f001f75a0001f75a8e15000003228250c010000320845000003238510da70000032b8))) (unpack 100 0x0))))) (unpack 100
    0x0)))) (unpack 100 0x0)) (.cut .t 808 (.cut .s 0 (.cut .c 0 (unpack 100
    0x000001c01f01a01e01a0031a031a4eaadc01a22000002cd800100002c68bc2194190100002c584b000002d18000001c01c7f01ade0001f4a01eac0100002d1826000002d380001f01e01aa00002ce8140c051a051a4e01a001a4c0100002d2800100002ce8bc2a090100002cc88209dd000002d58) (.cut .t 781 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (unpack 100
    0x3000d75a3000d75a8d3000d75a01dbe01a00001f01d7eaadc0100003258000001f4c01aae001a01e7c01000031e8200a250d00001a4d001f01a0001f4a7d100e01000031e8250a0000d7500003198fd3b0c0100003188) (unpack 100
    0x000001c4f001f4cdd01a001f01c01d01ade31a0031a031a4d031a01d7e130000032581f0c01000032380001f01c01e002975a0002975a8c01000031d8250000031f8310d00029701000031d8fa0001a0001f4a7ed00003188170d2d0c0100003168c2000003268)) (.cut .s 0 (unpack 100 0x4) (.cut .s 0 (unpack 100 0x2) (unpack 100
    0x003001d75a8d3001d75a3001d75a8d120e01a3001d7001375a001d7001375ace51a1d0000031c8290c0100003198000001c4f01cae010000315800501a4e700003158110c010000313836000003168420d00001f4d51a051a4e01000031481a0000031680001f01e31aa000030f8140d3e0ce30000031d8)))))) (.cut .c 0 (unpack 100
    0x0000013731a0013731a8e01c0100002be81f000002c0800100002b98bc001165900176590100002b8850000002c3820001a001a4c0100002c4814000002c6800100002c08bc2d09000d6590100002be84309a3000002c88) (.cut .t 792 (.cut .t 766 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x200001f01c7d51a051a4e01a0501a5001f4a7d5001f4a01dae19000003158250c010000313800001c01c7f01c01e31a031a4c01000030d8230000030f82f0d0301000030d8ba000297500003088fd1f0c0100003078a9000003168b509000d659) (unpack 100
    0x03001d75a3001d75a8e01a002575000030b80001d002575a0002575a8e150a1a0c01000030a800001f01e7c0100003058140a190d000001f4d7e0100003058140a00002b701a8eb00003008150d320c9e0000030e800116590017659))) (unpack 100 0x0)))) (unpack 100 0x0))) (.cut .s 0 (.cut .t 777 (.cut .s 0 (.cut .c 0 (unpack 100
    0x0000001c4f01e000d75a0000d75a8c0100002b0825000002b28003001175a8eb00002ad8150c00136592190100002ab85e000002b6804002b701a002b701a8e01a001a4c0100002b880001370100002b58f00002b68190c42090100002b0851000002bb8001f6596409d2000002bd8) (.cut .t 750 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x400029701a0029701a8d002970001f4c7a01d110e01a000001f4d7eaadc010000305800001f4c01e002b75a0002b75a8c0100002ff825000003018310d0001f01d01e0100003008140000030180301a01e700002fb8110d350c0100002f98bb000003088c709001f659) (unpack 100
    0x0000d7001375a000d7001375ace002f75a3100002fb80002f731a002f731a8e120a170c0100002fa80301a3001e4a7c0100002f5817000002f78230d000100002f58ba00301a4e700002f08110d230c9e000002fe80013659219)))) (.cut .c 0 (.cut .s 0 (unpack 100 0x040011659002b659f00002b18) (unpack 100
    0x000001c0100002a5803100002a18bc0100002a0825000002a6800001c4f01aae001a01e7c0100002a6800011701a0011701a8e12000002a381e0c0100002a184c0981000002a885000d75a5000d75a8e5000d75a01ebc0100002a9800001f4e700002a68110c0100002a584809d9000002ab8)) (.cut .s 0 (unpack 100 0x040011659002b6590100002e7819000002fc8) (.cut .t
    757 (.cut .t 736 (unpack 100 0x0) (.cut .s 0 (.cut .t 742 (unpack 100 0x0) (unpack 100
    0x0011701a001170001c4f7aed001170001d4c001c01d01c01d01c01c130f1e0a01d2a0e01a00001f001375abd001d01f001375a0001375a8d180e2a0a2f0c0100002f180001d7003575a001d7003575acc0100002ec824000002ee8300d0001d70100002ed8f00002ee80001a001a4ea00002e88140d310c)) (.cut .s 0 (unpack 100
    0x000301a4d7e301a3001f4a7d3001f4a01dae190c0100002ee80001c01f01a0001c01f7aae01a0001e4a7c0100002e882c000002eb8380d0001d01e01a0100002e8814000002ea80301a3001f4a7e0100002e3817000002e58230d470cb8000002f08) (unpack 100
    0x0001d70100002ed8001d700035731a8d0035731a0035731a8d120e21000002ed8310c0100002eb8000001c4f01aae0001f4a01eac0100002e6823000002e882f0d00001f01a7d001a0001f4a7dde0100002e6823000002e8800100002e18bd3c0cc1000002ee8)))) (unpack 100 0x0))))) (unpack 100 0x0)) (.cut .t 749 (.cut .s 0 (.cut .c 0 (.cut .s 0 (.cut .t
    678 (.cut .s 0 (unpack 100 0x001c01f01e01a002b75a0001f002b75a0002b75a8e15000002a58210c0100002a3800001f4e700002a08110c01000029f8) (unpack 100 0x0001170001c4f01e31a031a4c0100002a081d000002a280000d75000029d8fc00011701a8e00117001f4a01eec0100002a1803000d75a8000029e8120c3b0901000029c887000002a38)) (unpack 100
    0x0)) (unpack 100 0x00001f6301000029d83000d7001775a000d7001775ace1a0000029d8260c01a01c010000298845094e0000029e82195d000002a08)) (.cut .s 0 (.cut .t 732 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x00035731a8d0035731a0035731a8d120e01a00357300001f4d7eaad00002ec81b0c0100002ea800001c01c7f01e51a051a4c0100002e5820000002e782c0d050100002e58ba01d110c0100002e08) (.cut .s 0 (unpack 100
    0x0001c01f01a00001c01c7faadd0001c01f7a01dde01a00001f4d01eaadc0100002e880301a301a4e002f75a0002f75a8c1b000002e58270d0100002e280301a301a4d3001f4a01dae0100002e3800100002de8bd2d000002e58390cb6000002eb8) (unpack 100
    0x00001c01f7d001c01c01f01dde0100002e8800001a4d001a001a4dae13000002e881f0c0100002e6800002f7001175ace002f7001175a01efc0100002e182a000002e38360d00002f7001175acd002f7001175a002f7001175acd1a0e0100002e1837000002e380001f01e01aa00002de8140d5b0ce9000002e98)))) (unpack 100
    0x0001f60001c01f01d01e002f75a01c0011701a0011701a8c120a0100002e0800001c01c01fae0100002dd800002975a0002975a8e12000002dd81e0c39000002de8450d0100002db80001f01d01e01a0100002dc80001a001a4e31ad00002d88170d32000002de83e0ccc000002e48d8092190100002d58ee000002e78))) (.cut .c 0 (.cut .t 665 (.cut .s 0 (unpack 100
    0x45002f7001375a002f7001375ace002f7001375a01efc0100002968350000029880031a031a4e0100002918140a190c5e09219) (unpack 100 0x0301a30001f4e7aac01000029081a000002928051000028e8bc00176590000d7002575a01a000d70025701a00257001f4abe15000002958250c01000029384200000296800017701000028f8f00002908190c6b09)) (unpack 100
    0x0)) (.cut .t 735 (.cut .s 0 (unpack 100 0x400002975a0001c4f002975aed001c01f002975a0002975a8d180e000d75a000297000d75ac00002dc8160c0100002da800001c01c7f01e31a031a4c0100002d5820000002d782c0d00100002d680001f01e0100002d0811000002d181d0d2c0cbf000002dd8cb092190100002ce8) (.cut .t 729 (.cut .t 713 (unpack 100
    0x0) (.cut .s 0 (unpack 100 0x301a300001f4d7eaadc0100002d780501a01a5001f01a0001f4a7e10000002d381c0c0100002d1831000002d483d0d00001a4d001a001a4dae0100002d181d0a00001f4e700002ce8110d370c0100002cd8) (unpack 100
    0x030100002d5830051a4d051a051a4dae13000002d581f0c0100002d38000025701a8e0025701a00257001f4abe150c0100002ce82e000002d083a0d000025701a8d0025701a0025701a8d120e0100002ce82b000002d080001f31a031a4ed00002cb8170d520ccc000002d680017659))) (unpack 100 0x0))) (unpack 100 0x0)))) (unpack 100 0x0)))), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_40 : Covered 5 13 ⟨⟨4,4⟩,⟨8,0⟩,⟨4,0⟩,⟨2,0⟩,⟨2,0⟩,⟨426,510⟩,⟨654,1006⟩⟩ :=
  bisect .s 464 node_13_38 node_13_39

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_41 : Covered 5 13 ⟨⟨4,4⟩,⟨8,0⟩,⟨4,0⟩,⟨2,0⟩,⟨2,0⟩,⟨426,510⟩,⟨193,653⟩⟩ := by
  refine ⟨(unpack 100 0x0), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_42 : Covered 5 13 ⟨⟨4,4⟩,⟨8,0⟩,⟨4,0⟩,⟨2,0⟩,⟨2,0⟩,⟨426,510⟩,⟨193,1006⟩⟩ :=
  bisect .t 653 node_13_41 branch_13_40

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_43 : Covered 5 13 ⟨⟨4,4⟩,⟨8,0⟩,⟨3,3⟩,⟨2,0⟩,⟨2,0⟩,⟨426,510⟩,⟨193,1006⟩⟩ := by
  refine ⟨(unpack 100 0x01100001608), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_44 : Covered 5 13 ⟨⟨4,4⟩,⟨8,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨426,510⟩,⟨193,1006⟩⟩ :=
  bisect .c 3 node_13_43 branch_13_42

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_45 : Covered 5 13 ⟨⟨4,4⟩,⟨8,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨426,510⟩,⟨1007,4826⟩⟩ := by
  refine ⟨(unpack 100 0x0), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_46 : Covered 5 13 ⟨⟨4,4⟩,⟨8,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨426,510⟩,⟨193,4826⟩⟩ :=
  bisect .t 1006 branch_13_44 node_13_45

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_47 : Covered 5 13 ⟨⟨4,4⟩,⟨8,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨511,638⟩,⟨193,4826⟩⟩ := by
  refine ⟨(.cut .t 723 (.cut .c 0 (unpack 100 0x0110000125801100001368b9) (.cut .s 0 (.cut .t 577 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (.cut .s 0 (.cut .c 0 (unpack 100
    0x0000d60001c01000028880002970100002848fa120c2400000289830090301a3001f4a7e01a001a4c010000288800001f4e0100002858110a160c3a0000028b84609002960011659001365913090100002818a4000002908) (.cut .t 701 (unpack 100 0x0) (.cut .s 0 (unpack 100 0x0029600116590013659) (.cut .s 0 (unpack 100
    0x0001a001c01f01aad001c01f01a0001c01f7aad160e01a000001f4d7eaadc0100002ca800011701a0011701a8c0100002c581c000002c78280d0001170100002c68f00002c780001e400002c18ed290c0100002c08a9000002cd8) (unpack 100
    0x000d60001c01f01d01e00001f4d7eaa31a0001d01f31a031a4d031a01d7e19000002cb8250c0100002c98000001c4f7e01a001a4c0100002c481d0a220d00001f4d001f01d7e0100002c581a0a01d220c0100002c08a5000002cc8b109))))) (.cut .c 0 (unpack 100
    0x00000d60025659001360001c4f01e001d75a0001d75a8c01000028080001e01000027d8e000027e8180c41094a0901000027886400000282800013701a00137001f01e7aec010000281822000002838001000027e8bc001d65921901000027d84f09c3000002878) (.cut .t 712 (.cut .t 688 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x00001d4c01c01f01d01e31a51a051a4c0100002c180051a051a4c0100002bc8140a190d00001f01d7e0100002bd8140a01d1c0c0100002b8870000002c48001d659219) (unpack 100
    0x0000d60025659c00002be8001360351a351a4e01a00001f4d001f01d7e100a150c0100002c080001c01f01e51a002575a0002575a8c0100002bb828000002be8340d05002575a5002575a8e0100002bb81c000002bd80301a301a4ea00002b88140d400c0100002b68b6000002c38c209cb09))) (unpack 100 0x0)))) (.cut .s 0 (.cut .c 0 (unpack 100
    0x004030001f4e7a000d75a0000d75a8c01000027282500000275800001f4e01000026f8110000027081d0c520920017701000027680000d701a0100002718120000027381e0c3109360901000026d89b00000277800001f4e01c01000027881400000279803100002758bc41921901000027483d09e80000027c8) (.cut .t 699 (.cut .t 676 (unpack 100 0x0) (.cut .s 0
    (unpack 100 0x0301a300001c4f7daade3001f01d7a01edc0100002b6800001c4f01a00001c4f7aae000d75a0000d75a8c01a2a000002b38360d0001d01f01d0001f4d7a0001f01d7aae0100002b1829000002b380001f7500002ae8fd460c0100002ad8ba000002b88419219) (.cut .s 0 (unpack 100
    0x0200137001775a31a001370017731a0017731a8e12000002b58220c0100002b3800001d701a8e001d7001f4a01eec0100002ae825000002b08310d0001d701a001d70001f4d7aee0100002ae822000002b0805000d75a5000d75a8e12000002ab81e0d500c0100002a98d209d7000002b68) (unpack 100
    0x40000d7001d75a000d7001d75acc0100002af803001175a3001175a8e51a051a4c1b0a200d01a03001175a3001175a8e0100002ab80001e0100002a68e00002a78180d38000002ad8440c93000002b189f09)))) (unpack 100 0x0))) (.cut .c 0 (.cut .t 625 (.cut .s 0 (unpack 100
    0x00001c01f7e01a0001f01e7aac01000026e8230000027080001775000026b8fc00001e01a7c01000026e8140000027080000d7001775ac000026c8160c3a090001f01e7c01000027080001e01000026d8e000026e8180c300901000026a8) (unpack 100
    0x0030100002688b0000269805100002658bc0017751a0017751a8c01000026980001f01e0100002668110a160c36090100002648660000026b8020001f01e7c01000026d800100002698bc21090100002668300000026e83c09)) (unpack 100 0x0)) (.cut .t 687 (.cut .t 665 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (unpack 100
    0x001c01f01d01e001f75a0001f75a8c0100002ad8000001c4f7e01c0100002a88170a1c0d00001f4d001f01d7e0100002a881a0a00002b75a0002b75a8e12000002a581e0d410c0100002a38) (.cut .t 685 (.cut .t 672 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x3001175a3001175a8e3001175a3001175a8e120c0100002ab8000001c4f01aae0001f4a01eac0100002a6823000002a882f0d00001f4d01a001d01f01d0001f4d7a130e0100002a682b000002a8800011701a0011701a8e31a15000002a38210d5c0c) (unpack 100
    0x3001175a3001175a8e01a05000d75a5000d75a8e120a170c0100002a9800001c4f01e01a001a4c0100002a581d000002a78290d0001f01d01e0100002a6814000002a7803100002a18bd2d0c))) (unpack 100 0x0))) (.cut .s 0 (unpack 100
    0x20000d701a000d70001f4d001f01d7e100a190c0100002a8800001c01c7f01e0100002a5800002b75a0002b75a8e12000002a581e0c0100002a3843000002a684f0d000001f4d7e0100002a4814000002a5800100002a08bd2d0c01000029f8bd000002aa8c909) (.cut .s 0 (unpack 100
    0x0001f01d01e01a00001d4e7aac0100002a580001c01f01e31a031a4c0100002a081d000002a28290d030100002a08ba0000d75000029d8fd1f0c01000029c87d000002a78) (unpack 100 0x00001c4f01d01e002b75a001175a0001175a8c0100002a280001f01e51a01c01000029e817000002a08230d0501000029e8ba0002975000029a8fd1f0c79000002a58))))) (unpack 100
    0x0))))) (.cut .s 0 (.cut .s 0 (.cut .c 0 (unpack 100 0x00000d6001c01000026080001e01a7aac1a0901000025c82d000002618000136501a501a4c010000263800100002608bc210901000025e83400000265840090351a351a4c01000026481400000266800001f4e700002618110c219002b65901000026084909ca000002688) (.cut .t 675 (.cut .t 656 (unpack
    100 0x0) (.cut .s 0 (unpack 100 0x000001c01f7dae51a051a4c01000029e800002975a0002975a8c01000029981c0a210d00001f4d001f01d7e002975a0100002998210a01d290c01000029687c000002a08219002b659) (.cut .s 0 (unpack 100
    0x001360001c01f01d01e51a01c31a01000029d80001c01f01e002975a51a051a4c01a1d0000029b8290d0002970100002998fa0000d7500002968fd230c01000029587e000002a088a09) (unpack 100
    0x0000d6000001d4c7f001c01f7d130e002975a0002975a8c01000029980000d70100002958f00002968190d0000d70100002958f0000296800001f4e700002918110d2e0c82098b0000029b8)))) (unpack 100 0x0))) (.cut .c 0 (.cut .t 607 (.cut .s 0 (unpack 100
    0x04001a001f01e01aac01000025b800100002588bc27090100002568360000025d82001765901000025881209) (unpack 100 0x00013600001c4f7e000d75a0000d75a8c01000025680001f01e31aa00002548140c3d0901000025285000000258800002570100002588f0000259800001f4e700002568110c001d65901000025583f0000025b84b09)) (unpack 100 0x0)) (.cut .t
    664 (.cut .s 0 (unpack 100 0x40000d70100002958000d70025701a800002958160c01000029380001c01f01e001775a0001775a8c1b000002918270d01a000001f70001f4e7a01a110000028d81d0d220000029082e0c930000029689f0920017659890100002898) (.cut .t 659 (.cut .t 645 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x03000001c4f7daeda3001f01d01eaadc01000029080501000028d85001f701a8000028d8120c01a240000028e8300d0001f701000028c8fa01d150c010000288880000002928001d659) (unpack 100
    0x0013600017700001c01f7daeda01c01000028e80301a3001f01e7aac01000028981a0000028b8260d0300001f4d7eaa0100002898170000028b800100002868bd300c7f0000029088b09))) (unpack 100 0x0))) (unpack 100 0x0)))) (.cut .s 0 (.cut .c 0 (.cut .t 598 (.cut .s 0 (unpack 100
    0x0003001775a8c0100002518150000025380001f01e31aa00002508140c001c01f01e00001c01c7faeda01c01000025380031a400002508ec360901000024e87d000002558001f659) (unpack 100
    0x0001000024d80001f01e001f75aea110c01000024982a0000024e8219000177001170100002508f0000251800001f4e7000024e8110c00177001175a00177001175acc0100002508001000024e8bc310901000024d8710000025287d09)) (unpack 100 0x0)) (.cut .t 653 (.cut .s 0 (.cut .t 640 (unpack 100 0x0) (.cut .s 0 (unpack 100 0x001f6) (.cut .s 0
    (unpack 100 0x0301a30001d01d7f01d01e100a150c0100002898000001f4e7c010000285814000002868200d4b0000028b80001000028580001d7500002818fd1c0a210c) (unpack 100
    0x00001c01f7d001c01f01dae01a00001f4d001f01d7e100a150c0100002888000001c4f7e002975a0002975a8c010000284825000002868310d710000028a800001f4d001f01d7e01000028580001d7500002818fd2b0a300c)))) (.cut .t 649 (.cut .t 634 (unpack 100 0x0) (.cut .s 0 (.cut .t 638 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x001c01f01d01e51a051a4c010000287800029701a01c010000283815000002858210d0002970001f01d7eaa01000028381b0000028580301a400002808ed370c) (unpack 100 0x0531a531a4c0100002868140000028880001c01f01e010000283800013701a800002838120c01a2d000002848390d0001370100002828fa0001f01e7000027f8110d270c))) (unpack 100
    0x000297000001c4f7daeda00297001f01d01eaa110c01000028380301a30001f4e7aac01000027e81a000002808260d0301a01000027e8e00002808001000027b8bd250c86000002858219))) (unpack 100 0x0))) (unpack 100 0x0))) (.cut .c 0 (unpack 100
    0x000025701000024580000d7500002428fc200000024684190000d6001d659c0000249816090001c01f01e001f75a01c0100002498001a4c00001c4f7e001f75a0001f75a8c0100002498050100002468b00002478150c3e09660000024b82419497809c50000024e8) (.cut .t 644 (.cut .s 0 (.cut .t 630 (unpack 100 0x0) (.cut .s 0 (unpack 100 0x2419) (.cut .s 0
    (unpack 100 0x0301a300001f4d7eaadc01000027e80301a301a4c01000027a8140000027c8200d0301000027b8b000027c80001f01e001775ae00002788180d310c76000002808) (unpack 100 0x03000001c4f7daeda3001f01d01eaadc01000027e80001a00001f4e7aac01000027981a0a1f0d000001d4f01dae01a01000027981a0a01d220c72000002808)))) (unpack 100
    0x000001c4f001c01f7e001c01f01ead01a00001f4e001f01e7d100a150c01000027880001170100002758f00002768190d0001170100002758f0000276800001f4e700002718110d2e0c910000027a8419000d6001d659c90100002708b80000027e8)) (unpack 100 0x0))))))) (.cut .t 633 (.cut .t 518 (unpack 100 0x1) (.cut .s 0 (.cut .s 0 (.cut .s 0 (.cut .c
    0 (.cut .t 582 (.cut .s 0 (unpack 100 0x0000d751a000d751a8c01a150a01c000297000d75a01c0100002418190000024380001175000023f8fc360903002975a3002975a8c01000024281c00000244800001175a800002408120c0025701a0025701a8c0100002448050100002408b00002418150c3509770901000023e8) (unpack 100
    0x0001165001c01f01e001175a01c11000023e81e000002408011000023c8bc37092001365989110000239854000002418)) (unpack 100 0x0)) (.cut .t 615 (unpack 100 0x0) (.cut .s 0 (.cut .s 0 (.cut .s 0 (unpack 100
    0x000001d4c7fae0001c01f7ead01c010000278800011731a0011731a8c01000027481c000002768280d030100002748b0000275801d180c01a) (unpack 100 0x00001c4f001c01f7e001c01f01ead001775a0001775a8c01000027680000d701a000d70001f4e7aec0100002718220a270d0000d701a0100002718120a0001f01e7000026f8110d2c0c01000026e89c000002788))
    (unpack 100 0x00011731a0011731a8c010000274800001f4e01c0100002708140a190d0001e01d0100002708110a0001175000026d8fd270c0011701000027580001c01f01e01a0001e4a7c0100002708200000027282c0d000100002708ba00001f4e001175ae000026e8180d2a0c6d0901000026c8df000002768)) (unpack 100
    0x001160000d70001f4e001f01e7d100a01a000001f4e7daadc010000270800001f01e7c01000026d8140a190d000001f4e7d01000026d8140a01d1c0c01000026987c00000273888090200136590100002698120000027581e09)))) (.cut .c 0 (unpack 100 0x011000023e8) (.cut .t 624 (.cut .t 606 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x000296000d6590100002638160000026d8400001c4f7e0001c4f001c01f7e100d01a00001f4e001f01e7d100a150c01000026e80000d7001775a000d7001775acc01000026a8240000026c8300d00017701000026a8fa0001f01e01aa00002688140d2a0c0100002668b009b509) (unpack 100
    0x40025659000177531a531a4c0100002688140000026a8030100002658b00002668150d030100002658b000026680001d701a800002628120d2b0c2190100002608790000026b88509))) (unpack 100 0x0)))) (.cut .s 0 (.cut .c 0 (unpack 100 0x01100002368) (.cut .t 615 (.cut .t 598 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x0000001f4e7d001d75a0001d75a8c0100002618250000026380001c01c01f01e002b75a01c01000025e8210000026082d0d0002b701000025e8fa0001f75000025b8fd230c001f65901000025a89a000002648000d621989) (.cut .s 0 (unpack 100
    0x0002f6001d701a001d70001f4e001f01e7d100a190c010000260800001f01e7c01000025d8140000025e8200d000001f4e7d01000025d8140000025e8000257500002598fd310c880901000025889b000002628) (unpack 100
    0x200002b75a0001f4e001f01e7d002b75a170c01000025e800001c4f001c01f7e01a0001f01e7aac01000025b8290000025d8350d0001f01e01d00001f4e7daa01000025b8200000025d800100002588bd390ca3000002608af09)))) (unpack 100 0x0))) (.cut .c 0 (unpack 100 0x011000022e8) (.cut .t 606 (.cut .t 589 (unpack 100 0x1) (.cut .s 0 (unpack
    100 0x0200176591100002518120000025b8001160001f01e01dac01000025d803002575a3002575a8c01a150a1a0d03002575a01aba01d110c010000256854095d09) (.cut .s 0 (unpack 100
    0x00025701000025880001f01e11a011a4c11000025481a000002568260d0110000255801100002518bd180c0025701000025880001c0100002558e00002568180d00001f4e001f01e7d01000025581a00000256801100002518bd330c62091100002508c5000002598) (unpack 100
    0x011000025680000001c4f7ead000d75a001f01e01d000d75a110c110000256801100002558bd011a01d7c1100002508530000025885f09)))) (unpack 100 0x0))))) (unpack 100 0x011000023c801100002118bd0110000244801100002188bd1809011000024c8011000021e8bd0110000255801100002268bd18093409))) (unpack 100 0x0)))) (unpack 100 0x0)), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_48 : Covered 5 13 ⟨⟨4,4⟩,⟨8,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨426,638⟩,⟨193,4826⟩⟩ :=
  bisect .s 510 branch_13_46 node_13_47

set_option maxHeartbeats 600000 in
private theorem branch_13_49 : Covered 5 13 ⟨⟨4,4⟩,⟨8,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨319,638⟩,⟨193,4826⟩⟩ :=
  bisect .s 425 branch_13_37 branch_13_48

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_50 : Covered 5 13 ⟨⟨4,4⟩,⟨8,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨639,0⟩,⟨193,4826⟩⟩ := by
  refine ⟨(unpack 100 0x0110000153801100001868b901100001ce801100002338b91809), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_51 : Covered 5 13 ⟨⟨4,4⟩,⟨8,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨319,0⟩,⟨193,4826⟩⟩ :=
  bisect .s 638 branch_13_49 node_13_50

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_52 : Covered 5 13 ⟨⟨4,4⟩,⟨8,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨319,0⟩,⟨23,192⟩⟩ := by
  refine ⟨(unpack 100 0x1), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_53 : Covered 5 13 ⟨⟨4,4⟩,⟨8,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨319,0⟩,⟨23,4826⟩⟩ :=
  bisect .t 192 node_13_52 branch_13_51

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_54 : Covered 5 13 ⟨⟨4,4⟩,⟨8,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨319,0⟩,⟨4827,0⟩⟩ := by
  refine ⟨(unpack 100 0x0), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_55 : Covered 5 13 ⟨⟨4,4⟩,⟨8,0⟩,⟨3,0⟩,⟨2,0⟩,⟨2,0⟩,⟨319,0⟩,⟨23,0⟩⟩ :=
  bisect .t 4826 branch_13_53 node_13_54

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_56 : Covered 5 13 ⟨⟨4,4⟩,⟨8,0⟩,⟨2,2⟩,⟨2,0⟩,⟨2,0⟩,⟨319,0⟩,⟨23,0⟩⟩ := by
  refine ⟨(unpack 100 0x01100000288), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_57 : Covered 5 13 ⟨⟨4,4⟩,⟨8,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨319,0⟩,⟨23,0⟩⟩ :=
  bisect .c 2 node_13_56 branch_13_55

set_option maxHeartbeats 600000 in
private theorem branch_13_58 : Covered 5 13 ⟨⟨4,4⟩,⟨8,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨159,0⟩,⟨23,0⟩⟩ :=
  bisect .s 318 branch_13_20 branch_13_57

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_59 : Covered 5 13 ⟨⟨4,4⟩,⟨8,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨159,0⟩,⟨11,22⟩⟩ := by
  refine ⟨(unpack 100 0x1), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_60 : Covered 5 13 ⟨⟨4,4⟩,⟨8,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨159,0⟩,⟨11,0⟩⟩ :=
  bisect .t 22 node_13_59 branch_13_58

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_61 : Covered 5 13 ⟨⟨5,5⟩,⟨8,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨159,0⟩,⟨11,0⟩⟩ := by
  refine ⟨(unpack 100 0x0), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_62 : Covered 5 13 ⟨⟨4,5⟩,⟨8,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨159,0⟩,⟨11,0⟩⟩ :=
  bisect .a 4 branch_13_60 node_13_61

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_63 : Covered 5 13 ⟨⟨4,5⟩,⟨8,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨79,158⟩,⟨11,0⟩⟩ := by
  refine ⟨(unpack 100 0x0001100000388bd001100000448bde911a210b), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_64 : Covered 5 13 ⟨⟨4,5⟩,⟨8,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨79,0⟩,⟨11,0⟩⟩ :=
  bisect .s 158 node_13_63 branch_13_62

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_65 : Covered 5 13 ⟨⟨4,5⟩,⟨8,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨79,0⟩,⟨5,10⟩⟩ := by
  refine ⟨(unpack 100 0x1), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_66 : Covered 5 13 ⟨⟨4,5⟩,⟨8,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨79,0⟩,⟨5,0⟩⟩ :=
  bisect .t 10 node_13_65 branch_13_64

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_67 : Covered 5 13 ⟨⟨4,5⟩,⟨8,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨39,78⟩,⟨5,0⟩⟩ := by
  refine ⟨(.cut .t 0 (unpack 100 0x1) (.cut .s 0 (.cut .a 0 (.cut .t 0 (unpack 100 0x1) (.cut .s 0 (.cut .c 0 (.cut .t 521 (.cut .t 201 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x0301000013680001c01c01c01f01c100000012981c0e010000128835000001378000100001ba800001e4f7aac0100001b880001c4000019d8ee01000019b83b000001bb8470900137010000208801c0100002068030100001de80001f4a7c14000001df8200e0100001dc84a09) (unpack 100
    0x0000100000d08bee00000d680351a351a4c0100000f2800100000eb8be0100000ea82b000000f483709219))) (unpack 100 0x0)) (unpack 100 0x0)) (.cut .c 0 (.cut .t 203 (.cut .t 120 (unpack 100 0x0) (.cut .s 0 (unpack 100
    0x0001c01f01c01000009b801e0100000988210000009c8000100000a0801e01000009e818000000a18240900001e4c01f01c000d75a0100000b6800100000b38be0100000b2835000000b88000d6594809) (unpack 100
    0x00001c4f01000007a8001a4e170000007b800001c4f000d75a0000d75a8e01000007f8220000008182e090001000008480001175a8e01000008281f0000008584192e09))) (unpack 100 0x0)) (unpack 100 0x0)))) (unpack 100 0x0)) (.cut .a 0 (.cut .t 0 (unpack 100 0x1) (.cut .s 0 (.cut .c 0 (.cut .t 120 (unpack 100
    0x000117500000568000001c4f7e01000005881400000059820090001c01f01a01e01000005b8170000005d823090001f01e01000005d8110000005e800013701000005f8f000006081909000d659410920001c01f01a0001f4a7e01000006881d0000006a829094192501a01e0100000768110916094b090100000558) (unpack 100 0x0)) (unpack 100 0x0)) (.cut .c 0 (unpack
    100 0x00110000046801100000478b901100000488000001f4e0100000498110000004a80001f4e01000004a81109320000004b83e094d0900011701000004c8f000004d82190000d701000004e8f000004f84191c090001f01e010000050811000000518000d659001170100000558f9350975090100000448ec000000568) (unpack 100 0x0)))) (unpack 100 0x0)))), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_68 : Covered 5 13 ⟨⟨4,5⟩,⟨8,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨39,0⟩,⟨5,0⟩⟩ :=
  bisect .s 78 node_13_67 branch_13_66

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_69 : Covered 5 13 ⟨⟨3,3⟩,⟨8,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨39,0⟩,⟨5,0⟩⟩ := by
  refine ⟨(unpack 100 0x0110000008801100000098b9), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_70 : Covered 5 13 ⟨⟨3,5⟩,⟨8,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨39,0⟩,⟨5,0⟩⟩ :=
  bisect .a 3 node_13_69 branch_13_68

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_71 : Covered 5 13 ⟨⟨3,5⟩,⟨8,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨19,38⟩,⟨5,0⟩⟩ := by
  refine ⟨(.cut .a 0 (unpack 100 0x011000000b8011000000d8b9) (.cut .s 0 (unpack 100 0x0) (.cut .t 0 (unpack 100 0x1) (.cut .s 0 (unpack 100 0x0) (.cut .a 0 (.cut .t 0 (unpack 100 0x1) (.cut .c 0 (.cut .s 0 (unpack 100 0x0) (.cut .t 0 (unpack 100 0x0) (.cut .s 0 (unpack 100 0x021901a) (.cut .t 10943 (.cut .t 814 (unpack
    100 0x0) (.cut .s 0 (.cut .t 3350 (unpack 100 0x0) (.cut .d 0 (unpack 100 0x000117010000d9d80004975a8c010000d9b80001f750000d988fc010000d97801c010000d81801c4e00000d9e8) (.cut .t 9586 (unpack 100 0x0) (.cut .b 0 (unpack 100 0x050100025f580009d7500025738fe1c000025f68) (.cut .t 10515 (unpack 100 0x0) (.cut .b 0
    (unpack 100 0x0000d70100029b08000717500029148fe20000029b18) (unpack 100 0x0001e4c01f01c002575a0002575a8e01a0001e4a7c010002abb80501a5001f4a7ed0002ab48170c010002ab280001e40002a888ec010002a8680000d7010002a1880001175a8c010002a16801c010002a0e8000837500029e48fc4100002a1984d0e0100029e38))))))) (unpack 100 0x4)))
    (unpack 100 0x0))))) (unpack 100 0x0))) (unpack 100 0x0)))))), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_72 : Covered 5 13 ⟨⟨3,5⟩,⟨8,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨19,0⟩,⟨5,0⟩⟩ :=
  bisect .s 38 node_13_71 branch_13_70

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_73 : Covered 5 13 ⟨⟨3,5⟩,⟨8,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨9,18⟩,⟨5,0⟩⟩ := by
  refine ⟨(.cut .s 0 (.cut .a 0 (.cut .s 0 (.cut .t 45 (.cut .t 15 (unpack 100 0x0) (unpack 100
    0x000001000001c8b000001d8150d0001d01f01a01ad000001d80001f4000001b8ed270e01000001a84f0000001e80001f01e01aa00000118140d000d701a01000002b80001e01f700000298110d01a0001d01f01a01a00100000258bd1a0a1f0e010000024800031a4e0100000138110000001581d0d7809)) (unpack 100 0x0)) (unpack 100
    0x000001a4e001a0001f4a7edd010000014820000000168001000000e8bd0001d01e7c01f01d01c01e01d01f01a01a00001e4f7aad0001f4a01dae01000001880001a001a4e01ad00000108170d5f0901000000d8a60000001b8)) (unpack 100 0x0)) (unpack 100
    0x0011000000f8000001f4e11a011a4d11000000e81a000000108011000000b8bd00001e4d010000010811000000118011000000d8bd2a0921911000000a86e0000001587a09890b)), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_74 : Covered 5 13 ⟨⟨3,5⟩,⟨8,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨9,0⟩,⟨5,0⟩⟩ :=
  bisect .s 18 node_13_73 branch_13_72

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_75 : Covered 5 13 ⟨⟨2,2⟩,⟨8,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨9,0⟩,⟨5,0⟩⟩ := by
  refine ⟨(unpack 100 0x0), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_76 : Covered 5 13 ⟨⟨2,5⟩,⟨8,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨9,0⟩,⟨5,0⟩⟩ :=
  bisect .a 2 node_13_75 branch_13_74

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
private theorem node_13_77 : Covered 5 13 ⟨⟨2,5⟩,⟨8,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨4,8⟩,⟨5,0⟩⟩ := by
  refine ⟨(.cut .a 0 (unpack 100 0x0) (.cut .s 0 (unpack 100 0x0) (.cut .s 0 (unpack 100 0x0) (.cut .a 0 (.cut .t 0 (unpack 100 0x0) (.cut .s 0 (unpack 100 0x00301000003880001f4000002e8ee01000002d825000000398310d01a) (.cut .t 536 (.cut .t 32 (unpack 100 0x0) (.cut .c 0 (unpack 100 0x0001e400000268) (.cut .t 128 (unpack
    100 0x0) (.cut .d 0 (unpack 100 0x030100000a8801d0100000a5801d1b000000a98) (.cut .t 259 (unpack 100 0x0) (.cut .c 0 (unpack 100 0x00001c4f001c01f7e01a001a4c01000010c80501a5001f4a7cd00001058170e3e0000010e8) (.cut .t 465 (unpack 100 0x0) (.cut .c 0 (unpack 100
    0x0001f01a0001f4a7c01a00001f4c7aae01a0051a051a4eaadc0100001ee83b000001f380001f31a031a4c01a01c13000001d581f0e) (.cut .d 0 (unpack 100 0x030100001f5800001c4f01a001a4c01a130a180d0001d01f01a01ada01d130c0100001f0848000001f68) (unpack 100
    0x0031a4c001c01d01f31a01c100e010000216800001c4f01c01000021580001f01a0001f4a7c100000021581c0e01a37000002168430d0001d01f01000021580001d01f01aa00002158140e01a2c0000021680501a5001f4a7ed00002128170d530c0100002108)))))))))) (unpack 100 0x0)))) (unpack 100 0x0))))), ?_⟩
  decide +kernel

set_option maxHeartbeats 600000 in
private theorem branch_13_78 : Covered 5 13 ⟨⟨2,5⟩,⟨8,0⟩,⟨2,0⟩,⟨2,0⟩,⟨2,0⟩,⟨4,0⟩,⟨5,0⟩⟩ :=
  bisect .s 8 node_13_77 branch_13_76

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem accepted_5_13 : Covered 5 13 (initial 3 ⟨8,0⟩) :=
  branch_13_78

end FivePrimeRatios

open FivePrimeRatios

theorem OMA.solution : OMA.R_OeisA63880_unique_primitive_108_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H3 := by
  intro s t a b c d f hs ht hrs hst ha he haB hc hd hf
  change value 3 a * value 5 b * value 13 c * value s d * value t f ≠ 2
  exact apply_tree (q := 5) (r := 13) (u := 3) (X := ⟨8,0⟩)
    (by decide) (by decide) hs ht hrs hst ha he ⟨haB, Or.inl rfl⟩ hc hd hf (by decide)
    (by decide) accepted_5_13

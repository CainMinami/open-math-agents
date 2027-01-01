import OMAStatements.S_oeis_a086811

-- Credit: @X-Immortal
-- Refutation of the nonnegativity claim attributed to H. Möller (1970).
-- This leaves the integrality theorem of Sherry Gong intact.
-- The finite-set approach was inspired by the random prime model in
-- @bravehon8690's notes on this problem. The evaluation below is exact.
-- For each divisor d write d=m*rad(d), L=n/m. After symmetrizing the two
-- coefficients we only need a series and its reciprocal through degree L.
-- First eliminate 2 by rescaling. Average the remaining primes in batches.
-- For the large primes, two pair corrections have degree greater than L.
-- The small primes are handled by a binary recursion, with a large prime
-- moved out as soon as its interactions with all remaining choices vanish.
-- Integer words store series modulo (2^w)^(L+1). The only change of radix
-- and coefficient extraction steps use a proved absolute coefficient bound.
-- Each saved word is accompanied by its definitional equality, checked by
-- the kernel. This separates the memory costs of the subcomputations.

namespace Moller

-- A fixed-width polynomial residue. width s = w*(N+1).
structure Setup where
  n : Nat
  w : Nat
  top : Nat
  mask : Nat

def cfg (n w : Nat) : Setup :=
  let top := 1 <<< ((n+1)*w)
  ⟨n,w,top,top-1⟩

def sh (C : Setup) (a r : Nat) : Nat :=
  (a <<< r) &&& C.mask

def mul (C : Setup) (a r : Nat) : Nat :=
  ((a + C.top) - sh C a r) &&& C.mask

def divi (C : Setup) : Nat → Nat → Nat → Nat
  | 0, _, a => a
  | k+1, r, a =>
    if r > C.n*C.w then a
    else divi C k (r+r) ((a + (a <<< r)) &&& C.mask)

abbrev Ds := List (Bool × Nat)
def act (C : Setup) (D : Ds) (p : Nat) (a : Nat) : Nat :=
  D.foldl (fun x d =>
    let r := d.2*p
    if r > C.n then x
    else if d.1 then divi C 14 (r*C.w) x
    else mul C x (r*C.w)) a

def moreD (C : Setup) (D : Ds) (p : Nat) : Ds :=
  (D.filter (fun d => d.2*p ≤ C.n)) ++ D.filterMap fun d =>
    if d.2*p*p <= C.n then some (!d.1,d.2*p) else none

def mix (C : Setup) (p a b : Nat) : Nat := (p*a+b) &&& C.mask




def widenAux (w v : Nat) : Nat → Nat → Nat → Nat
| 0, _, x => x
| i+1, h, x =>
  if h ≤ 1 then x
  else
    let t := h / 2
    let y := x &&& ((1 <<< (w*t))-1)
    widenAux w v i t y + (widenAux w v i (h-t) (x >>> (w*t)) <<< (v*t))

def ones (n w : Nat) := ((1 <<< (n*w))-1) / ((1 <<< w)-1)
def widen (n w v x : Nat) :=
    let z := 1 <<< (n*v)
    let a := ((x + (ones n w <<< (w-1))) &&& ((1 <<< (n*w))-1))
    (widenAux w v 14 n a + z - (ones n v <<< (w-1))) &&& (z-1)

abbrev Marks := List (Nat × Nat)

def corr (C : Setup) (H : Marks) (p : Nat) : Nat :=
  H.foldl (fun z y => if p*y.1 > C.n then z else z + (y.2 <<< (p*y.1*C.w))) 0

def adj (C : Setup) (sign : Bool) (v a : Nat) : Nat :=
  (if sign then v + C.top - (a &&& C.mask) else v + a) &&& C.mask

def markStep (C : Setup) (D : Ds) (p : Nat) (h : Nat × Nat) : Nat × Nat :=
  if p*h.1 > C.n then h
  else
    let W := cfg (C.n-p*h.1) C.w
    let x := h.2 &&& W.mask
    (h.1,mix W p x (act W D p x))

def takeStep (C : Setup) (D : Ds) (sign : Bool) (s : Nat × Marks) (p : Nat) :
    Nat × Marks :=
  let b := act C D p (adj C sign s.1 (corr C s.2 p))
  let H := s.2.map (markStep C D p)
  (mix C p s.1 b, if p*p <= C.n then (p,b)::H else H)

def runLarge (C : Setup) (D : Ds) (sign : Bool) (a : Nat) (qs : List Nat) : Nat :=
  (qs.foldl (takeStep C D sign) (a,[])).1

def runFree (C : Setup) (D : Ds) (a : Nat) (qs : List Nat) : Nat :=
  qs.foldl (fun x q => mix C q x (act C D q x)) a

structure Start where
  n : Nat
  w : Nat
  sign : Bool
  last : List Nat

structure Step where
  p : Nat
  w : Nat
  qs : List Nat

structure Input where
  ds : Ds
  a : Nat

def first (s : Start) : Input :=
  let c := cfg s.n s.w
  ⟨[(s.sign,1)], if s.sign then c.top + 1 - (1 <<< s.w) else divi c 14 s.w 1⟩

def includeP (s : Start) (u : Input) (p : Nat) : Input :=
  let c := cfg s.n s.w
  ⟨moreD c u.ds p,act c u.ds p u.a⟩

def width (s : Start) (l : List Step) : Nat :=
  match l with
  | [] => s.w
  | h::_ => h.w

def combine (s : Start) (u : Input) (h : Step) (w b d : Nat) : Nat :=
  let v := if h.p = 0 then b else mix (cfg s.n w) h.p b d
  let z := if w = h.w then v else widen (s.n+1) w h.w v
  runFree (cfg s.n h.w) u.ds z h.qs

def calcN (s : Start) : List Step → Input → Nat
| [], u => runLarge (cfg s.n s.w) u.ds s.sign u.a s.last
| h::l, u => combine s u h (width s l) (calcN s l u) (calcN s l (includeP s u h.p))

structure Job where
  s : Start
  l : List Step
  u : Input

def jobVal (j : Job) : Nat := calcN j.s j.l j.u

def goTo (j : Job) (pick : Bool) : Job :=
  match j.l with
  | [] => j
  | h::l => ⟨j.s,l, if pick then includeP j.s j.u h.p else j.u⟩

def rejoin (j : Job) (b d : Nat) : Nat :=
  match j.l with
  | [] => b
  | h::l => combine j.s j.u h (width j.s l) b d

abbrev Saved (x : Nat) := {v : Nat // x = v}

def stitch (j : Job) (b : Saved (jobVal (goTo j false))) (d : Saved (jobVal (goTo j true)))
    (z : Saved (rejoin j b.val d.val)) : Saved (jobVal j) := by
  refine ⟨z.val, ?_⟩
  rw [← z.property, ← b.property, ← d.property]
  rcases j with ⟨s,_ | ⟨h,l⟩,u⟩ <;> rfl

def unary (j : Job) (b : Saved (jobVal (goTo j false))) (h : (j.l.head?.map Step.p).getD 0 = 0)
    (z : Saved (rejoin j b.val 0)) : Saved (jobVal j) := by
  refine ⟨z.val, ?_⟩
  rw [← z.property, ← b.property]
  rcases j with ⟨s,_ | ⟨a,l⟩,u⟩
  · rfl
  · change a.p = 0 at h
    change combine s u a (width s l) _ _ = combine s u a (width s l) _ _
    simp [combine,h,jobVal,goTo]

def rootJob (s : Start) (l : List Step) : Job := ⟨s,l,first s⟩

def pathJob (j : Job) : Nat → Nat → Job
| 0, _ => j
| k+1, i => goTo (pathJob j k (i/2)) (i%2 == 1)

end Moller

namespace Moller
noncomputable section
open PowerSeries Finset

abbrev PS := PowerSeries ℤ

-- Evaluate formal series at a nilpotent element via polynomial truncation.
def cutEval {R : Type} [CommRing R] (n : ℕ) (x : R) (hx : x^(n+1) = 0) : PS →+* R :=
  let E := Polynomial.eval₂RingHom (Int.castRingHom R) x
  { toFun := fun f => E (trunc (n+1) f)
    map_zero' := by simp
    map_add' := by intros; simp
    map_one' := by simp [trunc_one]
    map_mul' := by
      intro f g
      rw [← map_mul, ← sub_eq_zero, ← map_sub]
      have h : Polynomial.X^(n+1) ∣
          trunc (n+1) (f*g) - trunc (n+1) f * trunc (n+1) g := by
        rw [Polynomial.X_pow_dvd_iff]
        intro i hi
        rw [Polynomial.coeff_sub, coeff_trunc, if_pos hi,
          coeff_mul_eq_coeff_trunc_mul_trunc f g hi, ← Polynomial.coe_mul, Polynomial.coeff_coe, sub_self]
      obtain ⟨p,hp⟩ := h
      rw [hp, map_mul, map_pow, show E Polynomial.X = x from Polynomial.eval₂_X _ _, hx, zero_mul] }

lemma cutEval_X {R : Type} [CommRing R] (n : ℕ) (x : R) (hx : x^(n+1) = 0) :
    cutEval n x hx X = x := by
  change Polynomial.eval₂ (Int.castRingHom R) x (trunc (n+1) X) = x
  cases n with
  | zero => simp [show x = 0 by simpa using hx]
  | succ n => rw [trunc_X_of (by omega), Polynomial.eval₂_X]

lemma cutEval_eq {R : Type} [CommRing R] (n : ℕ) (x : R) (hx : x^(n+1) = 0) (f : PS) :
    cutEval n x hx f = ∑ i ∈ range (n+1), (↑(coeff i f : ℤ) : R) * x^i :=
  eval₂_trunc_eq_sum_range x (Int.castRingHom R) (n+1) f

abbrev Rad (n w : ℕ) := ZMod ((2 ^ w : ℕ) ^ (n+1))

lemma radix_zero (n w : ℕ) : (2^w : Rad n w)^(n+1) = 0 := by
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using ZMod.natCast_self ((2^w)^(n+1))

def pack (n w : ℕ) : PS →+* Rad n w := cutEval n (2^w) (radix_zero n w)

lemma pack_X (n w : ℕ) : pack n w X = 2^w := cutEval_X _ _ _

lemma pack_eq (n w : ℕ) (f : PS) :
    pack n w f = ∑ i ∈ range (n+1), (↑(coeff i f : ℤ) : Rad n w) * (2^w)^i :=
  cutEval_eq _ _ _ _

lemma pack_X_high {n k w : ℕ} (hk : n < k) :
    (pack n w) (X^k) = 0 := by
  rw [map_pow, pack_X]
  exact pow_eq_zero_of_le hk (radix_zero n w)

lemma pack_shift {n w : ℕ} (r a : ℕ) :
    ((a <<< (r*w) : ℕ) : Rad n w) = a * pack n w (X^r) := by
  rw [Nat.shiftLeft_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, map_pow, pack_X,
    ← pow_mul (2 : Rad n w) w r, Nat.mul_comm r w]

lemma top_eq (n w : ℕ) : (cfg n w).top = (2^w)^(n+1) := by
  simp [cfg, Nat.shiftLeft_eq, pow_mul, Nat.mul_comm]

lemma top_zero (n w : ℕ) : ((cfg n w).top : Rad n w) = 0 := by
  rw [top_eq]
  exact ZMod.natCast_self _

lemma cast_mask (n w a : ℕ) :
    ((a &&& (cfg n w).mask : ℕ) : Rad n w) = a := by
  change ((a &&& ((cfg n w).top-1) : ℕ) : Rad n w) = _
  have h : a &&& ((cfg n w).top-1) = a % ((2^w)^(n+1)) := by
    rw [top_eq, ← pow_mul, Nat.and_two_pow_sub_one_eq_mod]
  rw [h]
  exact (ZMod.natCast_eq_natCast_iff' _ _ _).mpr (Nat.mod_mod _ _)

lemma mask_lt (n w a : ℕ) : a &&& (cfg n w).mask < (cfg n w).top := by
  change a &&& ((cfg n w).top-1) < _
  rw [top_eq, ← pow_mul, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (by positivity)

lemma mul_eval (n w r a : ℕ) :
    ((mul (cfg n w) a (r*w) : ℕ) : Rad n w) = a * (1 - pack n w (X^r)) := by
  unfold mul sh
  rw [cast_mask, Nat.cast_sub (by have := mask_lt n w (a <<< (r*w)); omega), Nat.cast_add,
    top_zero, add_zero, cast_mask, pack_shift, mul_sub, mul_one]

lemma divi_eval (n w r a k : ℕ) (hw : 0 < w) (hr : n < r*2^k) :
    (divi (cfg n w) k (r*w) a : Rad n w) * (1 - pack n w (X^r)) = a := by
  induction k generalizing a r with
  | zero =>
    simp only [pow_zero,mul_one] at hr
    rw [divi, pack_X_high hr, sub_zero, mul_one]
  | succ k ih =>
    rw [divi]
    change (↑(if n*w < r*w then a else divi (cfg n w) k (r*w+r*w) ((a+(a <<< (r*w))) &&& (cfg n w).mask)) : Rad n w) * _ = _
    by_cases h : n < r
    · rw [if_pos (Nat.mul_lt_mul_of_pos_right h hw), pack_X_high h, sub_zero,mul_one]
    · rw [if_neg (not_lt.mpr (Nat.mul_le_mul_right w (Nat.le_of_not_gt h))), ← add_mul]
      have h' : n < (r+r)*2^k := by rw [pow_succ] at hr; nlinarith
      have v := ih (r+r) (a + (a <<< (r*w)) &&& (cfg n w).mask) h'
      rw [cast_mask, Nat.cast_add, pack_shift, pow_add (X : PS) r r, map_mul] at v
      have hv : (1 + pack n w (X^r)) * (1 - pack n w (X^r)) =
          1 - pack n w (X^r) * pack n w (X^r) := by ring
      let z := (divi (cfg n w) k ((r+r)*w)
        ((a + (a <<< (r*w))) &&& (cfg n w).mask) : Rad n w)
      change z * _ = _
      have hc : z * (1 + pack n w (X^r)) * (1 - pack n w (X^r)) =
          (a : Rad n w) * (1 + pack n w (X^r)) := by
        rw [mul_assoc z,hv, mul_add (a : Rad n w),mul_one]
        exact v
      have hn : 0 < r := by by_contra! hh; simp [Nat.eq_zero_of_le_zero hh] at hr
      have hu : IsUnit (1 + pack n w (X^r)) := by
        have hnil' : IsNilpotent (pack n w (X^r)) := by
          refine ⟨n+1, ?_⟩
          rw [← map_pow, ← pow_mul (X : PS)]
          exact pack_X_high (by nlinarith)
        exact hnil'.isUnit_one_add
      apply hu.mul_left_inj.mp
      rw [mul_right_comm z]
      exact hc

lemma mix_eval (n w p a b : ℕ) :
    (mix (cfg n w) p a b : Rad n w) = (p : Rad n w)*a+b := by
  rw [mix, cast_mask,Nat.cast_add,Nat.cast_mul]

-- The two factors for adjoining one prime, indexed by the sign of mu.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a086811.R1.lean (via LTS Wiki), @nixhound
def unitX (j : ℕ) : PSˣ :=
  if h : j = 0 then 1 else
    ((PowerSeries.isUnit_iff_constantCoeff (φ := (1 : PS) - PowerSeries.X ^ j)).2
      (by simp [h])).unit

lemma val_unitX {j : ℕ} (hj : 0 < j) :
    (unitX j : PS) = 1 - X ^ j := by
  rw [unitX, dif_neg hj.ne', IsUnit.unit_spec]

def signed (b : Bool) (j : ℕ) : PSˣ := if b then unitX j else (unitX j)⁻¹

lemma signed_not (b : Bool) (j : ℕ) : signed (!b) j = (signed b j)⁻¹ := by
  cases b <;> simp [signed]

lemma unit_cancel (n w : ℕ) (u : PSˣ) :
    pack n w u.val * pack n w (↑(u⁻¹)) = 1 := by
  rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]

lemma signed_high {n k w : ℕ} (hk : n < k) (b : Bool) :
    pack n w ↑(signed b k) = 1 := by
  have h : pack n w ↑(unitX k) = 1 := by
    rw [val_unitX (by omega), map_sub, map_one, pack_X_high hk, sub_zero]
  cases b
  · simpa [h,signed] using unit_cancel n w (unitX k)
  · exact h

def orbit : Ds → ℕ → PSˣ
  | [], _ => 1
  | d::ds, p => signed d.1 (d.2*p) * orbit ds p

lemma act_eval (n w p : ℕ) (D : Ds) (a : ℕ)
    (hw : 0 < w) (hn : n ≤ 3076) (hp : 0 < p) (hd : ∀ d ∈ D, 0 < d.2) :
    (act (cfg n w) D p a : Rad n w) = a * pack n w ↑((orbit D p)⁻¹) := by
  induction D generalizing a with
  | nil => simp [act,orbit]
  | cons d ds ih =>
    have h : 0 < d.2*p := Nat.mul_pos (hd d (by simp)) hp
    have hi := fun b => ih b (fun e he => hd e (List.mem_cons_of_mem _ he))
    simp only [act, List.foldl_cons] at hi ⊢
    rw [hi, orbit, mul_inv, Units.val_mul, map_mul, ← mul_assoc]
    congr 1
    change ((if d.2*p > n then a else if d.1 then divi (cfg n w) 14 (d.2*p*w) a
      else mul (cfg n w) a (d.2*p*w) : ℕ) : Rad n w) = _
    rw [← signed_not]
    by_cases h' : n < d.2*p
    · rw [if_pos h',signed_high h',mul_one]
    · rw [if_neg h']
      cases hs : d.1
      · simp only [Bool.false_eq_true, if_false, Bool.not_false, signed, if_true]
        rw [mul_eval, val_unitX h,map_sub,map_one]
      · simp only [if_true, Bool.not_true, signed, Bool.false_eq_true, if_false]
        have e := divi_eval n w (d.2*p) a 14 hw (by norm_num;omega)
        have eq : 1 - pack n w (X^(d.2*p)) = pack n w ↑(unitX (d.2*p)) := by
          rw [val_unitX h,map_sub,map_one]
        rw [eq] at e
        conv => rhs; lhs; rw [← e]
        rw [mul_assoc (G := Rad n w),unit_cancel,mul_one]

end
end Moller

namespace Moller
noncomputable section
open PowerSeries Finset

abbrev Family := Finset ℕ
def pr (s : Family) : ℕ := ∏ p ∈ s, p
def mass (s : Family) : ℕ := ∏ p ∈ s, (p+1)
def primes (s : Family) : Prop := ∀ p ∈ s, Nat.Prime p

def goodPrimes (n : ℕ) : Family := (Finset.range (n+1)).filter Nat.Prime
def oddPr (n : ℕ) : Family := (goodPrimes n).erase 2

lemma mem_good {n p : ℕ} : p ∈ goodPrimes n ↔ p ≤ n ∧ p.Prime := by
  simp [goodPrimes]

lemma mem_odd {n p : ℕ} : p ∈ oddPr n ↔ 2 < p ∧ p ≤ n ∧ p.Prime := by
  rw [oddPr,mem_erase,mem_good]
  constructor
  · rintro ⟨he,hp,ha⟩
    have := ha.two_le
    exact ⟨by omega,hp,ha⟩
  · rintro ⟨he,hp,ha⟩
    exact ⟨by omega,hp,ha⟩

lemma pr_pos {s : Family} (h : primes s) : 0 < pr s :=
  prod_pos (fun p hp => (h p hp).pos)

lemma primes.mono {s t : Family} (h : primes t) (hs : s ⊆ t) : primes s :=
  fun p hp => h p (hs hp)

lemma pr_mem {s : Family} (hs : primes s) {p : ℕ} (hp : p ∈ s) : p ≤ pr s :=
  Nat.le_of_dvd (pr_pos hs) (dvd_prod_of_mem (fun x => x) hp)

lemma pr_insert {p : ℕ} {s : Family} (hp : p ∉ s) : pr (insert p s) = p * pr s :=
  prod_insert hp

lemma mass_insert {p : ℕ} {s : Family} (hp : p ∉ s) :
    mass (insert p s) = (p+1)*mass s := prod_insert hp

def twist (b : Bool) : ℕ → Bool
  | 0 => b
  | n+1 => !(twist b n)

lemma twist_not (b : Bool) (n : ℕ) : twist (!b) n = !(twist b n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [twist,twist,ih]

def kernelF (b : Bool) (s : Family) (k : ℕ) : PSˣ :=
  ∏ t ∈ s.powerset, signed (twist b t.card) (pr t * k)

def series (b : Bool) (s : Family) : PS := ↑(kernelF b s 1)

lemma kernel_empty (b : Bool) (k : ℕ) : kernelF b ∅ k = signed b k := by
  simp [kernelF, pr, twist]

lemma kernel_not (b : Bool) (s : Family) (k : ℕ) :
    kernelF (!b) s k = (kernelF b s k)⁻¹ := by
  simp_rw [kernelF,twist_not,signed_not,prod_inv_distrib]

lemma kernel_insert (b : Bool) {p : ℕ} {s : Family} (hp : p ∉ s) (k : ℕ) :
    kernelF b (insert p s) k = kernelF b s k * (kernelF b s (p*k))⁻¹ := by
  unfold kernelF
  rw [prod_powerset_insert hp, ← prod_inv_distrib]
  congr 1
  apply prod_congr rfl
  intro t ht
  have h : p ∉ t := fun e => hp ((mem_powerset.mp ht) e)
  rw [card_insert_of_notMem h, twist, pr_insert h, signed_not, mul_assoc, Nat.mul_left_comm]

lemma series_insert (b : Bool) {p : ℕ} {s : Family} (hp : p ∉ s) :
    series b (insert p s) = series b s * ↑((kernelF b s p)⁻¹) := by
  unfold series
  rw [kernel_insert b hp, mul_one, Units.val_mul]

lemma kernel_high {s : Family} {n w k : ℕ} (b : Bool) (hs : primes s) (hk : n < k) :
    pack n w (kernelF b s k) = 1 := by
  rw [kernelF,Units.coe_prod,map_prod]
  apply prod_eq_one
  intro t ht
  apply signed_high
  have := pr_pos (hs.mono (mem_powerset.mp ht))
  nlinarith

lemma kernel_inv_high {s : Family} {n w k : ℕ} (b : Bool) (hs : primes s) (hk : n < k) :
    pack n w ↑((kernelF b s k)⁻¹) = 1 := by
  rw [← kernel_not,kernel_high _ hs hk]

-- Weighted sum where omission of p has weight p, inclusion has weight one.
def avg {R : Type} [CommSemiring R] (s : Family) (f : Family → R) : R :=
  ∑ t ∈ s.powerset, (pr (s \ t) : R) * f t

lemma avg_empty {R : Type} [CommSemiring R] (f : Family → R) : avg ∅ f = f ∅ := by
  simp [avg,pr]

lemma avg_insert {R : Type} [CommSemiring R] {p : ℕ} {s : Family} (hp : p ∉ s)
    (f : Family → R) :
    avg (insert p s) f = p * avg s f + avg s (fun t => f (insert p t)) := by
  unfold avg
  rw [sum_powerset_insert hp, mul_sum]
  congr 1
  · apply sum_congr rfl
    intro t ht
    have ht' : p ∉ t := fun e => hp ((mem_powerset.mp ht) e)
    have h : insert p s \ t = insert p (s \ t) := by
      ext i
      by_cases e : i = p <;> simp [e,ht']
    rw [h,pr_insert (by simp [hp]),Nat.cast_mul,mul_assoc]
  · apply sum_congr rfl
    intro t _
    have h : insert p s \ insert p t = s \ t := by
      ext i
      by_cases e : i = p <;> simp [e,hp]
    rw [h]

lemma avg_congr {R : Type} [CommSemiring R] {s : Family} {f g : Family → R}
    (h : ∀ t ⊆ s, f t = g t) : avg s f = avg s g := by
  apply sum_congr rfl
  intro t ht
  rw [h t (mem_powerset.mp ht)]

lemma avg_add {R : Type} [CommSemiring R] (s : Family) (f g : Family → R) :
    avg s (fun t => f t + g t) = avg s f + avg s g := by
  simp [avg,mul_add,sum_add_distrib]

lemma avg_mul {R : Type} [CommSemiring R] (s : Family) (f : Family → R) (c : R) :
    avg s (fun t => f t * c) = avg s f * c := by
  simp only [avg,sum_mul,mul_assoc]

lemma map_avg {R A : Type} [CommSemiring R] [CommSemiring A] (e : R →+* A)
    (s : Family) (f : Family → R) : e (avg s f) = avg s (fun t => e (f t)) := by
  simp [avg,map_sum]

def total (b : Bool) (s r : Family) : PS := avg r (fun t => series b (s ∪ t))

lemma total_insert {r : Family} {p : ℕ} (hp : p ∉ r) (b : Bool) (s : Family) :
    total b s (insert p r) = p * total b s r + total b (insert p s) r := by
  unfold total
  rw [avg_insert hp]
  simp only [union_insert,insert_union]

lemma total_zero (b : Bool) (s : Family) : total b s ∅ = series b s := by
  simp [total, avg_empty]

lemma mass_eq_sum (s : Family) : mass s = ∑ t ∈ s.powerset, pr (s \ t) := by
  suffices mass s = avg s (fun _ => (1 : ℕ)) by simpa [avg] using this
  induction s using Finset.induction_on with
  | empty => simp [mass,avg_empty]
  | @insert a s ha ih =>
    rw [mass_insert ha,avg_insert ha,ih,Nat.cast_id]
    ring

end
end Moller

namespace Moller
noncomputable section
open Finset PowerSeries

def word (w h : ℕ) (d : ℕ → ℕ) : ℕ := ∑ i ∈ range h, d i * (2^w)^i

lemma word_succ (w h : ℕ) (d : ℕ → ℕ) :
    word w (h+1) d = word w h d + d h * (2^w)^h := sum_range_succ _ h

lemma word_split (w h k : ℕ) (d : ℕ → ℕ) :
    word w (h+k) d = word w h d + word w k (fun i => d (h+i)) * (2^w)^h := by
  unfold word
  rw [sum_range_add, sum_mul]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [pow_add]
  ring

lemma word_bound {w h : ℕ} {d : ℕ → ℕ} (hd : ∀ i < h, d i < 2^w) :
    word w h d < (2^w)^h := by
  induction h with
  | zero => simp [word]
  | succ h ih =>
    rw [word_succ, pow_succ]
    have ha := ih (fun i hi => hd i (by omega))
    have hb := Nat.mul_le_mul_left ((2^w)^h) (show d h + 1 ≤ 2^w from hd h (by omega))
    nlinarith

lemma word_const {w : ℕ} (hw : 0 < w) (h c : ℕ) :
    word w h (fun _ => c) = ones h w * c := by
  have hp : 1 < 2^w := one_lt_pow₀ (by omega) hw.ne'
  have e : ones h w = word w h (fun _ => 1) := by
    rw [ones, Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul, one_mul, Nat.mul_comm h, pow_mul]
    apply Nat.div_eq_of_eq_mul_left (by omega)
    have hsum : (2^w)^h = word w h (fun _ => 1) * (2^w - 1) + 1 := by
      induction h with
      | zero => simp [word]
      | succ h ih =>
        rw [word_succ,one_mul,pow_succ,add_mul]
        have hh : (2^w)^h * (2^w - 1) + (2^w)^h = (2^w)^h * 2^w := by
          rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hp.le]
        omega
    omega
  rw [e]
  unfold word
  rw [sum_mul]
  exact sum_congr rfl fun i _ => by ring

lemma widen_word {w v h k : ℕ} (d : ℕ → ℕ)
    (hd : ∀ i < h, d i < 2^w) (hk : h ≤ 2^k) :
    widenAux w v k h (word w h d) = word v h d := by
  induction k generalizing h d with
  | zero =>
    norm_num at hk
    interval_cases h <;> simp [widenAux,word]
  | succ k ih =>
    rw [widenAux]
    split
    · next hl => interval_cases h <;> simp [word]
    · let t := h/2
      let u := h-t
      let e := fun i => d (t+i)
      have ht : t+u=h := by unfold u t; omega
      have hd₁ : ∀ i < t, d i < 2^w := fun i hi => hd i (by omega)
      have hd₂ : ∀ i < u, e i < 2^w := fun i hi => hd (t+i) (by omega)
      have hw := word_bound hd₁
      rw [pow_succ] at hk
      have b₁ : t ≤ 2^k := by unfold t; omega
      have b₂ : u ≤ 2^k := by unfold u t; omega
      have e₁ : word w h d = word w t d + word w u e * (2^w)^t := by
        simpa only [ht] using word_split w t u d
      have e₂ : word v h d = word v t d + word v u e * (2^v)^t := by
        simpa only [ht] using word_split v t u d
      change widenAux w v k t (word w h d &&& ((1 <<< (w*t))-1)) +
        (widenAux w v k u (word w h d >>> (w*t)) <<< (v*t)) = _
      rw [e₁, Nat.shiftLeft_eq,one_mul,Nat.and_two_pow_sub_one_eq_mod,
        Nat.shiftRight_eq_div_pow, pow_mul, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hw,
        Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hw,zero_add,
        ih d hd₁ b₁, ih e hd₂ b₂, Nat.shiftLeft_eq,pow_mul,e₂]

def bias (w : ℕ) := 2^(w-1)
def digit (w : ℕ) (f : PS) (i : ℕ) := (coeff i f + (bias w : ℤ)).toNat

def fits (n w : ℕ) (f : PS) := ∀ i ≤ n, |coeff i f| < (bias w : ℤ)

lemma bias_double {w : ℕ} (hw : 0 < w) : 2^w = bias w + bias w := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hw.ne'
  simp [pow_succ,bias,Nat.mul_two]

lemma digit_bounds {n w : ℕ} {f : PS} (hw : 0 < w) (hf : fits n w f) {i : ℕ} (hi : i ≤ n) :
    digit w f i < 2^w ∧ (digit w f i : ℤ) = coeff i f + (bias w : ℤ) := by
  have hb := abs_lt.mp (hf i hi)
  rw [bias_double hw]
  unfold digit
  omega

lemma biased_cast {n w v : ℕ} {f : PS} (hw : 0 < w) (hv : 0 < v) (hf : fits n w f) :
    (word v (n+1) (digit w f) : Rad n v) =
      pack n v f + ↑(ones (n+1) v <<< (w-1) : ℕ) := by
  rw [Nat.shiftLeft_eq, ← word_const hv,pack_eq]
  unfold word
  rw [Nat.cast_sum,Nat.cast_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  have h := (digit_bounds hw hf (Nat.le_of_lt_succ (mem_range.mp hi))).2
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat, ← add_mul]
  congr 1
  simpa only [Int.cast_natCast,Int.cast_add,bias] using congrArg (fun z : ℤ => (z : Rad n v)) h

lemma biased_word {n w a : ℕ} {f : PS} (hw : 0 < w) (hf : fits n w f)
    (ha : (a : Rad n w) = pack n w f) :
    (a + (ones (n+1) w <<< (w-1))) &&& (cfg n w).mask = word w (n+1) (digit w f) := by
  have hp : (↑(a + (ones (n+1) w <<< (w-1)) : ℕ) : Rad n w) =
      ↑(word w (n+1) (digit w f)) := by rw [Nat.cast_add,ha,biased_cast hw hw hf]
  have he := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hp
  rw [Nat.mod_eq_of_lt (word_bound (h := n+1) (d := digit w f) (w := w)
    (fun i hi => (digit_bounds hw hf (Nat.le_of_lt_succ hi)).1))] at he
  rw [← he]
  change _ &&& ((cfg n w).top-1) = _
  rw [top_eq, ← pow_mul, Nat.and_two_pow_sub_one_eq_mod]

lemma widen_eval {n w v a : ℕ} {f : PS} (hw : 0 < w) (hv : w ≤ v)
    (hn : n ≤ 3076) (hf : fits n w f) (ha : (a : Rad n w) = pack n w f) :
    (widen (n+1) w v a : Rad n v) = pack n v f := by
  have hv' : 0 < v := by omega
  have hd := fun i hi => (digit_bounds hw hf (i:=i) (Nat.le_of_lt_succ hi)).1
  have hc : ones (n+1) v <<< (w-1) < (cfg n v).top := by
    rw [Nat.shiftLeft_eq,← word_const hv',top_eq]
    exact word_bound (fun _ _ => Nat.pow_lt_pow_right (by decide) (by omega))
  change (↑((widenAux w v 14 (n+1) ((a + (ones (n+1) w <<< (w-1))) &&& (cfg n w).mask)
    + (cfg n v).top - (ones (n+1) v <<< (w-1))) &&& (cfg n v).mask : ℕ) : Rad n v) = _
  rw [cast_mask,biased_word hw hf ha,widen_word _ hd (by norm_num;omega),
    Nat.cast_sub (by omega), Nat.cast_add,top_zero,add_zero,biased_cast hw hv' hf,add_sub_cancel_right]

end
end Moller

def Moller.readCoeff (n w a : ℕ) : ℤ :=
  (↑(((a + (Moller.ones (n+1) w <<< (w-1))) &&& (Moller.cfg n w).mask) >>> (w*n)) : ℤ)
    - (↑(1 <<< (w-1) : ℕ) : ℤ)

namespace Moller
open PowerSeries

lemma readCoeff_eval {n w a : ℕ} {f : PS} (hw : 0 < w) (hf : fits n w f)
    (ha : (a : Rad n w) = pack n w f) :
    readCoeff n w a = coeff n f := by
  have hd : word w n (digit w f) < (2^w)^n :=
    word_bound (fun i hi => (digit_bounds hw hf hi.le).1)
  rw [readCoeff, biased_word hw hf ha,Nat.shiftRight_eq_div_pow, pow_mul, word_succ,
    Nat.add_mul_div_right _ _ (by positivity),Nat.div_eq_of_lt hd,zero_add,Nat.shiftLeft_eq,one_mul,
    (digit_bounds hw hf le_rfl).2]
  unfold bias
  omega

end Moller

namespace Moller

def uB : Nat → Nat
  | 0 => 65536
  | i+1 => (43 * uB i + 43) / 44

def lB : Nat → Nat
  | 0 => 1
  | i+1 => lB i * (65536 - uB (i+1))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
theorem lB_cert : (65536 * 44 : Nat)^3076 < 2^204 * lB 3076 * 43^3076 := by
  decide +kernel

open Finset PowerSeries
noncomputable section

def tB : ℚ := 43 / 44
def gain (i : ℕ) : ℚ := 1 / (1 - tB ^ i)

lemma tB_0 : 0 < tB := by norm_num [tB]
lemma tB_1 : tB < 1 := by norm_num [tB]

lemma gain_denom {i : ℕ} (hi : 0 < i) : 0 < 1-tB^i :=
  sub_pos.mpr (pow_lt_one₀ tB_0.le tB_1 hi.ne')

lemma gain_ge {i : ℕ} (hi : 0 < i) : 1 ≤ gain i := by
  rw [gain,le_div_iff₀ (gain_denom hi),one_mul]
  exact sub_le_self _ (pow_nonneg tB_0.le _)

lemma gain_factor {i : ℕ} (hi : 0 < i) : gain i * (1-tB^i) = 1 :=
  div_mul_cancel₀ _ (gain_denom hi).ne'

lemma uB_le (i : ℕ) : uB i ≤ 65536 := by
  induction i with
  | zero => rfl
  | succ i ih => rw [uB]; omega

lemma uB_ge (i : ℕ) : 65536 * tB^i ≤ (uB i : ℚ) := by
  induction i with
  | zero => norm_num [uB]
  | succ i ih =>
    rw [pow_succ,← mul_assoc]
    apply le_trans (mul_le_mul_of_nonneg_right ih tB_0.le)
    have h : 43 * uB i ≤ uB (i+1) * 44 := by rw [uB]; omega
    rw [tB,← mul_div_assoc,div_le_iff₀ (by norm_num)]
    exact_mod_cast (by rw [Nat.mul_comm];exact h : uB i * 43 ≤ uB (i+1) * 44)

lemma gain_est {i : ℕ} (hi : 0 < i) : gain i * ↑(65536-uB i : ℕ) ≤ 65536 := by
  rw [Nat.cast_sub (uB_le i),Nat.cast_ofNat]
  have h := gain_ge hi
  calc
    _ ≤ gain i * (65536 * (1-tB^i)) := by
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      linarith [uB_ge i]
    _ = _ := by rw [mul_left_comm,gain_factor hi,mul_one]

lemma prod_gain_est (n : ℕ) : (∏ i ∈ Icc 1 n, gain i) * (lB n : ℚ) ≤ 65536^n := by
  induction n with
  | zero => simp [lB]
  | succ n ih =>
    rw [prod_Icc_succ_top (by omega),lB,Nat.cast_mul,pow_succ,mul_mul_mul_comm]
    exact mul_le_mul ih (gain_est (Nat.succ_pos n))
      (mul_nonneg (le_trans zero_le_one (gain_ge (Nat.succ_pos n))) (Nat.cast_nonneg _))
      (by positivity)

lemma prod_gain_cert (n : ℕ) (hc : (65536 * 44 : ℕ)^n < 2^204 * lB n * 43^n) :
    (∏ i ∈ Icc 1 n, gain i) < (2:ℚ)^204 * tB^n := by
  have h : (65536 * 44 : ℚ)^n < 2^204 * (lB n : ℚ) * 43^n := by exact_mod_cast hc
  have hl : 0 < lB n := by
    by_contra! e
    rw [Nat.eq_zero_of_le_zero e, mul_zero, zero_mul] at hc
    exact Nat.not_lt_zero _ hc
  rw [tB,div_pow, ← mul_div_assoc,lt_div_iff₀ (by positivity)]
  apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg (lB n) : (0:ℚ) ≤ _)
  calc
    _ = ((∏ i ∈ Icc 1 n, gain i) * (lB n : ℚ)) * 44^n := by ring
    _ ≤ (65536 * 44 : ℚ)^n := by rw [mul_pow]; gcongr; exact prod_gain_est _
    _ < _ := h.trans_eq (by ring)

def boundPS (f : PS) (a : ℚ) : Prop :=
  ∀ i ≤ 3076, |(↑(coeff i f : ℤ) : ℚ)| * tB^i ≤ a

def gainCut (j : ℕ) : ℚ := if j ≤ 3076 then gain j else 1

lemma gainCut_ge {j : ℕ} (hj : 0 < j) : 1 ≤ gainCut j := by
  unfold gainCut
  split
  · exact gain_ge hj
  · exact le_rfl

lemma signed_step (f : PS) (b : Bool) {j : ℕ} (hj : 0 < j) (i : ℕ) :
    let g := f * ↑(signed b j)
    let h := if b then f else g
    |(↑(coeff i g : ℤ) : ℚ)| ≤ |(↑(coeff i f : ℤ) : ℚ)| +
      if j ≤ i then |(↑(coeff (i-j) h : ℤ) : ℚ)| else 0 := by
  intro g h
  cases b
  · have he : g = f + X^j * g := by
      have e : g * (1-X^j) = f := by
        rw [← val_unitX hj]
        change f * ↑((unitX j)⁻¹) * ↑(unitX j) = f
        rw [mul_assoc, ← Units.val_mul,inv_mul_cancel,Units.val_one,mul_one]
      rw [mul_sub, mul_one, mul_comm g] at e
      exact (sub_eq_iff_eq_add.mp e)
    have hc := congrArg (coeff i) he
    rw [map_add,coeff_X_pow_mul'] at hc
    change _ ≤ _ + if j ≤ i then |(↑(coeff (i-j) g : ℤ) : ℚ)| else 0
    rw [hc, Int.cast_add]
    split <;> simp [abs_add_le]
  · have he : g = f - X^j * f := by
      change f * ↑(unitX j) = _
      rw [val_unitX hj,mul_sub,mul_one,mul_comm f]
    change _ ≤ _ + if j ≤ i then |(↑(coeff (i-j) f : ℤ) : ℚ)| else 0
    rw [he,map_sub,coeff_X_pow_mul',Int.cast_sub]
    split <;> simp [abs_sub]

lemma bounded_signed {a : ℚ} {f : PS} (ha : 0 ≤ a) (hf : boundPS f a)
    {j : ℕ} (hj : 0 < j) (b : Bool) :
    boundPS (f * ↑(signed b j)) (a * gainCut j) := by
  let g := f * ↑(signed b j)
  have ha' : a ≤ a * gainCut j := le_mul_of_one_le_right ha (gainCut_ge hj)
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    have hs := mul_le_mul_of_nonneg_right (signed_step f b hj i) (pow_nonneg tB_0.le i)
    apply le_trans hs
    rw [add_mul]
    by_cases hij : j ≤ i
    · rw [if_pos hij]
      have h' : |(↑(coeff (i-j) (if b then f else g) : ℤ) : ℚ)| * tB^(i-j) ≤ a * gainCut j := by
        split
        · exact (hf (i-j) (by omega)).trans ha'
        · exact ih (i-j) (by omega) (by omega)
      have ht := mul_le_mul_of_nonneg_right h' (pow_nonneg tB_0.le j)
      rw [mul_assoc,← pow_add,Nat.sub_add_cancel hij] at ht
      apply le_trans (add_le_add (hf i hi) ht)
      have hg : gainCut j * (1-tB^j) = 1 := by
        rw [gainCut, if_pos (le_trans hij hi),gain_factor hj]
      nlinarith [congrArg (fun v => a*v) hg]
    · rw [if_neg hij,zero_mul,add_zero]
      exact (hf i hi).trans ha'

lemma bound_one : boundPS 1 1 := by
  intro i _
  cases i <;> simp [coeff_one]

lemma bounded_product {s : Finset Family} (b : Bool) (hs : ∀ t ∈ s, 0 < pr t) :
    boundPS (↑(∏ t ∈ s, signed (twist b t.card) (pr t))) (∏ t ∈ s, gainCut (pr t)) := by
  induction s using Finset.induction_on with
  | empty => simpa using bound_one
  | @insert t s ht ih =>
    rw [prod_insert ht,prod_insert ht,Units.val_mul,mul_comm,mul_comm (gainCut (pr t))]
    have hd : ∀ u ∈ s, 0 < pr u := fun u hu => hs u (mem_insert_of_mem hu)
    exact bounded_signed (prod_nonneg fun u hu =>
      le_trans zero_le_one (gainCut_ge (hd u hu))) (ih hd) (hs t (by simp)) _

lemma estimate_set {s : Family} (hs : primes s) :
    (∏ t ∈ s.powerset, gainCut (pr t)) ≤ ∏ i ∈ Icc 1 3076, gain i := by
  let u := s.powerset.filter (fun t => pr t ≤ 3076)
  have he : (∏ t ∈ s.powerset, gainCut (pr t)) = ∏ i ∈ u.image pr, gain i := by
    rw [prod_image]
    · exact (prod_filter (s:=s.powerset) (fun t => pr t ≤ 3076) (fun t => gain (pr t))).symm
    · intro a ha b hb e
      have h₁ := Nat.primeFactors_prod (hs.mono (mem_powerset.mp (mem_filter.mp ha).1))
      have h₂ := Nat.primeFactors_prod (hs.mono (mem_powerset.mp (mem_filter.mp hb).1))
      exact h₁.symm.trans ((congrArg Nat.primeFactors e).trans h₂)
  rw [he]
  have sub : u.image pr ⊆ Icc 1 3076 := by
    intro i hi
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hi
    rw [mem_Icc]
    exact ⟨pr_pos (hs.mono (mem_powerset.mp (mem_filter.mp ht).1)),(mem_filter.mp ht).2⟩
  exact prod_le_prod_of_subset_of_one_le sub
    (fun i hi => le_trans zero_le_one (gain_ge (mem_Icc.mp (sub hi)).1))
    (fun i hi _ => gain_ge (mem_Icc.mp hi).1)

lemma coeff_est (b : Bool) {s : Family} (hs : primes s) {i : ℕ} (hi : i ≤ 3076) :
    |coeff i (series b s)| ≤ (2:ℤ)^204 := by
  have he := bounded_product (s:=s.powerset) b (fun t ht =>
    pr_pos (hs.mono (mem_powerset.mp ht))) i hi
  simp only [series,kernelF,mul_one]
  have hc := (he.trans (estimate_set hs)).trans (prod_gain_cert 3076 lB_cert).le
  have ht : tB^3076 ≤ tB^i := pow_le_pow_of_le_one tB_0.le tB_1.le hi
  have hle := hc.trans (mul_le_mul_of_nonneg_left ht (by positivity))
  have e := le_of_mul_le_mul_right hle (pow_pos tB_0 i)
  exact_mod_cast e

lemma coeff_n_times (k i : ℕ) (f : PS) :
    coeff i ((k : PS) * f) = (k : ℤ) * coeff i f := by
  rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]

lemma total_coeff_est {b : Bool} {s r : Family} (hs : primes (s ∪ r))
    {i : ℕ} (hi : i ≤ 3076) :
    |coeff i (total b s r)| ≤ (mass r : ℤ) * (2:ℤ)^204 := by
  unfold total avg
  rw [map_sum,mass_eq_sum,Nat.cast_sum,sum_mul]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  refine sum_le_sum (fun t ht => ?_)
  rw [coeff_n_times,abs_mul,Nat.abs_cast]
  exact mul_le_mul_of_nonneg_left
    (coeff_est b (hs.mono (union_subset_union (Subset.refl s) (mem_powerset.mp ht))) hi)
    (Nat.cast_nonneg _)

lemma total_fits {n w : ℕ} {b : Bool} {s r : Family}
    (hs : primes (s ∪ r)) (hn : n ≤ 3076) (hw : mass r * 2^204 < bias w) :
    fits n w (total b s r) := by
  intro i hi
  apply lt_of_le_of_lt (total_coeff_est hs (hi.trans hn))
  exact_mod_cast hw

end
end Moller

namespace Moller
noncomputable section
open PowerSeries Finset

lemma inv_transport {n w : ℕ} {a b : PSˣ}
    (h : pack n w a = pack n w b) : pack n w ↑(a⁻¹) = pack n w ↑(b⁻¹) := by
  calc
    _ = pack n w ↑(a⁻¹) * (pack n w b * pack n w ↑(b⁻¹)) := by rw [unit_cancel,mul_one]
    _ = _ := by rw [← h, ← mul_assoc, mul_comm _ (pack n w a),unit_cancel,one_mul]

lemma orbit_append (A B : Ds) (k : ℕ) :
    orbit (A ++ B) k = orbit A k * orbit B k := by
  induction A with
  | nil => simp [orbit]
  | cons a l ih => rw [List.cons_append,orbit,ih,orbit,mul_assoc]

lemma orbit_filter {n m w p k : ℕ} (D : Ds) (hm : m ≤ n) (hk : p ≤ k) :
    pack m w ↑(orbit (D.filter fun d => d.2*p ≤ n) k) = pack m w ↑(orbit D k) := by
  induction D with
  | nil => rfl
  | cons d l ih =>
    by_cases h : d.2*p ≤ n
    · simp [h,orbit,Units.val_mul,map_mul,ih]
    · have ht : m < d.2*k := by have := Nat.mul_le_mul_left d.2 hk; omega
      simp [h,orbit,Units.val_mul,map_mul,ih,signed_high ht]

lemma orbit_extra {n m w p k : ℕ} (D : Ds) (hm : m ≤ n) (hk : p ≤ k) :
    pack m w ↑(orbit (D.filterMap fun d =>
      if d.2*p*p ≤ n then some (!d.1,d.2*p) else none) k) =
        pack m w ↑((orbit D (p*k))⁻¹) := by
  induction D with
  | nil => simp [orbit]
  | cons d l ih =>
    rw [List.filterMap_cons]
    conv => rhs; rw [orbit,mul_inv,Units.val_mul,map_mul]
    by_cases h : d.2*p*p ≤ n
    · rw [if_pos h]
      simp only [orbit,Units.val_mul,map_mul,ih,signed_not]
      rw [mul_assoc d.2 p k]
    · have ht : m < d.2*(p*k) := by
        rw [← mul_assoc]
        have := Nat.mul_le_mul_left (d.2*p) hk
        omega
      rw [if_neg h, ← signed_not,signed_high ht,one_mul]
      exact ih

lemma orbit_more {n m w v p k : ℕ} (D : Ds) (hm : m ≤ n) (hk : p ≤ k) :
    pack m w ↑(orbit (moreD (cfg n v) D p) k) =
      pack m w ↑(orbit D k) * pack m w ↑((orbit D (p*k))⁻¹) := by
  rw [moreD,orbit_append,Units.val_mul,map_mul]
  exact congrArg₂ (· * ·) (orbit_filter D hm hk) (orbit_extra D hm hk)

structure Tracks (n : ℕ) (b : Bool) (s : Family) (lo : ℕ) (D : Ds) : Prop where
  pos : ∀ d ∈ D, 0 < d.2
  ok : ∀ (m : ℕ), m ≤ n → ∀ (w k : ℕ), lo ≤ k →
    pack m w ↑(orbit D k) = pack m w ↑(kernelF b s k)

lemma tracks_nil (n : ℕ) (b : Bool) : Tracks n b ∅ 1 [(b,1)] := by
  constructor
  · simp
  · intros; simp [kernel_empty,orbit]

lemma Tracks.down {n lo lo' : ℕ} {b : Bool} {s : Family} {D : Ds}
    (h : Tracks n b s lo D) (hl : lo ≤ lo') : Tracks n b s lo' D :=
  ⟨h.pos,fun m hm w k hk => h.ok m hm w k (hl.trans hk)⟩

lemma Tracks.next {n v lo p : ℕ} {b : Bool} {s : Family} {D : Ds}
    (h : Tracks n b s lo D) (hp : 0 < p) (hs : p ∉ s) (hl : lo ≤ p) :
    Tracks n b (insert p s) p (moreD (cfg n v) D p) := by
  constructor
  · intro d hd
    rw [moreD,List.mem_append] at hd
    rcases hd with hd | hd
    · exact h.pos d (List.mem_filter.mp hd).1
    · obtain ⟨e,he,hx⟩ := List.mem_filterMap.mp hd
      split at hx
      · rw [← Option.some.inj hx]
        exact Nat.mul_pos (h.pos e he) hp
      · contradiction
  · intro m hm w k hk
    rw [orbit_more D hm hk,kernel_insert b hs,Units.val_mul,map_mul,
      h.ok m hm w k (hl.trans hk),inv_transport (h.ok m hm w (p*k) (by nlinarith))]

lemma Tracks.eval {n m w lo p a : ℕ} {b : Bool} {s : Family} {D : Ds}
    (h : Tracks n b s lo D) (hm : m ≤ n) (hn : n ≤ 3076) (hw : 0 < w)
    (hp : 0 < p) (hl : lo ≤ p) :
    (act (cfg m w) D p a : Rad m w) = (a : Rad m w) * pack m w ↑((kernelF b s p)⁻¹) := by
  rw [act_eval m w p D a hw (hm.trans hn) hp h.pos,inv_transport (h.ok m hm w p hl)]

lemma first_eval (a : Start) (hw : 0 < a.w) (hn : a.n ≤ 3076) :
    ((first a).a : Rad a.n a.w) = pack a.n a.w (series a.sign ∅) := by
  unfold first series
  rw [kernel_empty]
  dsimp only
  have he : pack a.n a.w ↑(unitX 1) = 1 - 2^a.w := by
    rw [val_unitX (by decide),pow_one,map_sub,map_one,pack_X]
  cases a.sign
  · simp only [Bool.false_eq_true,if_false,signed]
    have h := divi_eval a.n a.w 1 1 14 hw (by norm_num; omega)
    rw [one_mul, pow_one, pack_X,Nat.cast_one,← he] at h
    conv => rhs; rw [← one_mul (pack _ _ _),← h]
    rw [mul_assoc (G := Rad a.n a.w),unit_cancel,mul_one]
  · have h : 1 <<< a.w ≤ (cfg a.n a.w).top := by
      rw [Nat.shiftLeft_eq,one_mul,top_eq]
      exact Nat.le_self_pow (by omega) _
    simp only [if_true,signed]
    rw [Nat.cast_sub (by omega), Nat.cast_add,top_zero,zero_add,Nat.cast_one,
      Nat.shiftLeft_eq,one_mul,Nat.cast_pow,Nat.cast_ofNat,he]

end
end Moller

namespace Moller
noncomputable section
open Finset PowerSeries

lemma pack_down {n m w a : ℕ} {f : PS} (h : m ≤ n)
    (ha : (a : Rad n w) = pack n w f) : (a : Rad m w) = pack m w f := by
  let D : Rad n w →+* Rad m w := ZMod.castHom
    (pow_dvd_pow (2^w) (Nat.succ_le_succ h)) _
  have e := congrArg D ha
  rw [map_natCast,pack_eq,map_sum] at e
  rw [e,pack_eq]
  simp only [map_mul,map_intCast,map_pow,map_ofNat]
  symm
  apply sum_subset (range_mono (Nat.succ_le_succ h))
  intro i _ hi
  have h' : m < i := by simp only [mem_range] at hi; omega
  rw [← pack_X, ← map_pow,pack_X_high h',mul_zero]

lemma pack_up {n k w a : ℕ} {f : PS} (hk : k ≤ n)
    (ha : (a : Rad (n-k) w) = pack (n-k) w f) :
    (a : Rad n w) * pack n w (X^k) = pack n w f * pack n w (X^k) := by
  let d := (pack n w f).val
  have hd : (d : Rad n w) = pack n w f := ZMod.natCast_zmod_val _
  have hd' := pack_down (m := n-k) (Nat.sub_le n k) hd
  rw [← hd'] at ha
  have hh := ((ZMod.natCast_eq_natCast_iff _ _ _).mp ha).mul_right' ((2^w)^k)
  rw [← pow_add,show n-k+1+k = n+1 by omega] at hh
  have hh' := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hh
  rw [← hd,map_pow,pack_X]
  simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using hh'

lemma no_cross {s t : Family} {n w p : ℕ} (b : Bool) (hp : ∀ q ∈ t, n < q*p)
    (hs : primes (s ∪ t)) (hd : Disjoint s t) :
    pack n w ↑((kernelF b (s ∪ t) p)⁻¹) = pack n w ↑((kernelF b s p)⁻¹) := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert q t hq ih =>
    have h : q ∉ s ∪ t := by simp [hq,disjoint_right.mp hd (mem_insert_self _ _)]
    have hst : primes (s ∪ t) := hs.mono (union_subset_union (Subset.refl _) (subset_insert _ _))
    have hp' : ∀ i ∈ t, n < i*p := fun i hi => hp i (mem_insert_of_mem hi)
    rw [union_insert,kernel_insert b h,mul_inv,inv_inv,Units.val_mul,map_mul,
      kernel_high _ hst (hp q (mem_insert_self _ _)),mul_one]
    exact ih hp' hst (Disjoint.mono_right (subset_insert _ _) hd)

-- Products of two large primes exceed half the truncation degree. Thus
-- interactions of distinct pairs and all terms from triples vanish.
def eps (n w : ℕ) (b : Bool) (r : ℕ) : Rad n w :=
  if b then -pack n w (X^r) else pack n w (X^r)

lemma eps_mul {n w i j : ℕ} (b : Bool) (h : n < i+j) :
    eps n w b i * eps n w b j = 0 := by
  have e : pack n w (X^i) * pack n w (X^j) = 0 := by
    rw [← map_mul,← pow_add,pack_X_high h]
  cases b <;> simp only [eps, if_true, Bool.false_eq_true, if_false, neg_mul_neg, e]

lemma pair_simple {n w j : ℕ} (b : Bool) (hj : n < j+j) :
    pack n w ↑(signed b j) = 1 + eps n w b j := by
  have he : pack n w ↑(unitX j) = 1 - pack n w (X^j) := by
    rw [val_unitX (by omega),map_sub,map_one]
  cases b
  · have hh : pack n w ↑(unitX j) * (1 + pack n w (X^j)) = 1 := by
      have e : pack n w (X^j) * pack n w (X^j) = 0 := eps_mul false hj
      rw [he,sub_mul,one_mul,mul_add,mul_one,e,add_zero,add_sub_cancel_right]
    change pack n w ↑((unitX j)⁻¹) = 1 + pack n w (X^j)
    calc
      _ = pack n w ↑((unitX j)⁻¹) * (pack n w ↑(unitX j) * (1 + pack n w (X^j))) := by
        rw [hh,mul_one]
      _ = _ := by
        rw [← mul_assoc,mul_comm _ (pack n w ↑(unitX j)),unit_cancel,one_mul]
  · simpa only [signed,if_true,eps,sub_eq_add_neg] using he

lemma pair_kernel {s : Family} {n w j : ℕ} (b : Bool) (hs : primes s) (hj : n < j+j) :
    pack n w ↑(kernelF b s j) = 1 + eps n w b j := by
  rw [kernelF, Units.coe_prod,map_prod,prod_eq_single ∅]
  · simpa only [card_empty,twist,pr,prod_empty,one_mul] using pair_simple (w:=w) b hj
  · intro t ht he
    obtain ⟨p,hp⟩ := nonempty_iff_ne_empty.mpr he
    have h := hs.mono (mem_powerset.mp ht)
    have hp' := (h p hp).two_le.trans (pr_mem h hp)
    apply signed_high
    nlinarith
  · simp

lemma pair_cross {s t : Family} {n w p : ℕ} (b : Bool)
    (hp : ∀ q ∈ t, n < q*p + q*p) (hs : primes (s ∪ t)) (hd : Disjoint s t) :
    pack n w ↑((kernelF b (s ∪ t) p)⁻¹) =
      (1 + ∑ q ∈ t, eps n w b (q*p)) * pack n w ↑((kernelF b s p)⁻¹) := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert q t hq ih =>
    have h : q ∉ s ∪ t := by simp [hq,disjoint_right.mp hd (mem_insert_self _ _)]
    have hst : primes (s ∪ t) := hs.mono (union_subset_union (Subset.refl _) (subset_insert _ _))
    have hp' : ∀ i ∈ t, n < i*p+i*p := fun i hi => hp i (mem_insert_of_mem hi)
    have hq' := hp q (mem_insert_self _ _)
    have e : (∑ r ∈ t, eps n w b (r*p)) * eps n w b (q*p) = 0 := by
      rw [sum_mul]
      apply sum_eq_zero
      intro i hi
      exact eps_mul b (by have := hp' i hi; omega)
    rw [union_insert,kernel_insert b h,mul_inv,inv_inv,Units.val_mul,map_mul,
      pair_kernel b hst hq',ih hp' hst (Disjoint.mono_right (subset_insert _ _) hd),sum_insert hq]
    rw [mul_right_comm (1 + _), add_mul,one_mul,mul_add (∑ r ∈ t, eps n w b (r*p)),
      mul_one,e,add_zero,add_assoc]

end
end Moller

namespace Moller
noncomputable section
open Finset PowerSeries

def marked (b : Bool) (s r : Family) (q : ℕ) : PS :=
  avg r (fun t => if q ∈ t then series b (s ∪ t) else 0)

lemma avg_eps {n w p : ℕ} (b : Bool) (s r : Family) :
    (∑ q ∈ r, pack n w (marked b s r q) * eps n w b (q*p)) =
      avg r (fun t => pack n w (series b (s ∪ t)) * (∑ q ∈ t, eps n w b (q*p))) := by
  simp only [marked,map_avg]
  simp only [avg,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro t ht
  rw [← mul_assoc,mul_sum]
  have hsub : t ⊆ r := mem_powerset.mp ht
  symm
  calc
    _ = ∑ q ∈ t, (pr (r \ t) : Rad n w) *
        pack n w (if q ∈ t then series b (s ∪ t) else 0) * eps n w b (q*p) := by
      apply sum_congr rfl
      intro q hq
      rw [if_pos hq]
    _ = _ := sum_subset hsub (by intro q _ hq; rw [if_neg hq,map_zero,mul_zero,zero_mul])

lemma insert_pair {s r : Family} {n w p : ℕ} (b : Bool) (hp : p ∉ s ∪ r)
    (hpq : ∀ q ∈ r, n < q*p+q*p) (hs : primes (s ∪ r)) (hd : Disjoint s r) :
    pack n w (total b (insert p s) r) =
      (pack n w (total b s r) + ∑ q ∈ r, pack n w (marked b s r q) * eps n w b (q*p)) *
      pack n w ↑((kernelF b s p)⁻¹) := by
  rw [avg_eps, total,total,map_avg,map_avg,← avg_add,← avg_mul]
  apply avg_congr
  intro t ht
  have st := union_subset_union (Subset.refl s) ht
  have h : p ∉ s ∪ t := fun e => hp (st e)
  rw [insert_union, series_insert b h,map_mul,
    pair_cross b (fun q hq => hpq q (ht hq)) (hs.mono st) (Disjoint.mono_right ht hd),
    ← mul_assoc,mul_add,mul_one]

lemma insert_free {s r : Family} {n w p : ℕ} (b : Bool) (hp : p ∉ s ∪ r)
    (hpq : ∀ q ∈ r, n < q*p) (hs : primes (s ∪ r)) (hd : Disjoint s r) :
    pack n w (total b (insert p s) r) = pack n w (total b s r) *
      pack n w ↑((kernelF b s p)⁻¹) := by
  rw [total,total,map_avg,map_avg,← avg_mul]
  apply avg_congr
  intro t ht
  have st := union_subset_union (Subset.refl s) ht
  have h : p ∉ s ∪ t := fun e => hp (st e)
  rw [insert_union,series_insert b h,map_mul,
    no_cross b (fun q hq => hpq q (ht hq)) (hs.mono st) (Disjoint.mono_right ht hd)]

lemma marked_self {r : Family} {p : ℕ} (hp : p ∉ r) (b : Bool) (s : Family) :
    marked b s (insert p r) p = total b (insert p s) r := by
  rw [marked,avg_insert hp,total]
  have h : avg r (fun t => if p ∈ t then series b (s ∪ t) else 0) = 0 := by
    apply sum_eq_zero
    intro t ht
    simp [show p ∉ t from fun e => hp (mem_powerset.mp ht e)]
  simp only [h, mul_zero,zero_add, mem_insert_self,if_true,union_insert,insert_union]

lemma marked_free {s r : Family} {n w p q : ℕ} (b : Bool) (hp : p ∉ s ∪ r) (hq : q ≠ p)
    (hpq : ∀ j ∈ r, n < j*p) (hs : primes (s ∪ r)) (hd : Disjoint s r) :
    pack n w (marked b s (insert p r) q) =
    p * pack n w (marked b s r q) + pack n w (marked b s r q) * pack n w ↑((kernelF b s p)⁻¹) := by
  have hpr : p ∉ r := fun h => hp (mem_union_right _ h)
  rw [marked,avg_insert hpr,map_add,map_mul,map_natCast,marked]
  congr 1
  rw [map_avg,map_avg,← avg_mul]
  apply avg_congr
  intro t ht
  have st := union_subset_union (Subset.refl s) ht
  have h : p ∉ s ∪ t := fun e => hp (st e)
  by_cases hqt : q ∈ t
  · rw [if_pos (mem_insert_of_mem hqt),if_pos hqt,union_insert,series_insert b h,map_mul,
      no_cross b (fun j hj => hpq j (ht hj)) (hs.mono st) (Disjoint.mono_right ht hd)]
  · simp [hqt,hq]

end
end Moller

namespace Moller
noncomputable section
open Finset PowerSeries

def labels (H : Marks) := H.map Prod.fst

structure MarkOK (n w : ℕ) (b : Bool) (s r : Family) (H : Marks) : Prop where
  unique : (labels H).Nodup
  exactKeys : (labels H).toFinset = r.filter (fun q => q*q ≤ n)
  vals : ∀ h ∈ H, ∀ p : ℕ, (∀ q ∈ r, q < p) → p*h.1 ≤ n →
    (h.2 : Rad (n-p*h.1) w) = pack (n-p*h.1) w (marked b s r h.1)

lemma MarkOK.mem {n w : ℕ} {b : Bool} {s r : Family} {H : Marks}
    (h : MarkOK n w b s r H) {x : ℕ × ℕ} (hx : x ∈ H) : x.1 ∈ r := by
  have e : x.1 ∈ (labels H).toFinset := List.mem_toFinset.mpr (List.mem_map_of_mem hx)
  rw [h.exactKeys] at e
  exact (mem_filter.mp e).1

def jump (n w p : ℕ) (y : ℕ × ℕ) : ℕ :=
  if p*y.1 > n then 0 else y.2 <<< (p*y.1*w)

lemma corr_list (n w p : ℕ) (H : Marks) :
    (corr (cfg n w) H p : Rad n w) =
    (H.map (fun y => (jump n w p y : Rad n w))).sum := by
  have h (a : ℕ) : H.foldl (fun z y => if p*y.1 > n then z else z + (y.2 <<< (p*y.1*w))) a =
      a + (H.map (jump n w p)).sum := by
    induction H generalizing a with
    | nil => simp
    | cons y H ih =>
      rw [List.foldl_cons,ih,List.map_cons,List.sum_cons,jump]
      split <;> simp [add_assoc]
  unfold corr
  change (↑(H.foldl (fun z y => if p*y.1 > n then z else z + (y.2 <<< (p*y.1*w))) 0) :
    Rad n w) = _
  rw [h,zero_add,Nat.cast_list_sum,List.map_map]
  rfl

lemma corr_eval {n w p : ℕ} {b : Bool} {s r : Family} {H : Marks}
    (h : MarkOK n w b s r H) (hp : ∀ q ∈ r, q < p) :
    (corr (cfg n w) H p : Rad n w) =
      ∑ q ∈ r, pack n w (marked b s r q) * pack n w (X^(q*p)) := by
  let f := fun q => pack n w (marked b s r q) * pack n w (X^(q*p))
  have e : H.map (fun y => (jump n w p y : Rad n w)) = (labels H).map f := by
    rw [labels,List.map_map]
    apply List.map_congr_left
    intro y hy
    change _ = f y.1
    unfold jump f
    rw [Nat.mul_comm y.1 p]
    by_cases h₁ : p*y.1 > n
    · rw [if_pos h₁,Nat.cast_zero,pack_X_high h₁,mul_zero]
    · have ht := h.vals y hy p hp (Nat.le_of_not_gt h₁)
      rw [if_neg h₁,pack_shift,pack_up (Nat.le_of_not_gt h₁) ht]
  rw [corr_list,e,← List.sum_toFinset _ h.unique, h.exactKeys]
  apply sum_subset (filter_subset _ _)
  intro i hi e
  have h' : n < i*p := by
    have := hp i hi
    simp only [mem_filter,hi,true_and, not_le] at e
    nlinarith
  exact mul_eq_zero_of_right _ (pack_X_high h')

lemma adj_eval {n w p a : ℕ} {b : Bool} {s r : Family} {H : Marks}
    (h : MarkOK n w b s r H) (hp : ∀ q ∈ r, q < p) :
    (adj (cfg n w) b a (corr (cfg n w) H p) : Rad n w) =
    a + ∑ q ∈ r, pack n w (marked b s r q) * eps n w b (q*p) := by
  rw [adj,cast_mask]
  cases b
  · simp only [Bool.false_eq_true,if_false,Nat.cast_add,corr_eval h hp,eps]
  · simp only [if_true,eps,mul_neg,sum_neg_distrib]
    rw [Nat.cast_sub (by have := mask_lt n w (corr (cfg n w) H p); omega),
      Nat.cast_add,top_zero,add_zero,cast_mask,corr_eval h hp,sub_eq_add_neg]

lemma markStep_fst (C : Setup) (D : Ds) (p : ℕ) (h : ℕ × ℕ) :
    (markStep C D p h).1 = h.1 := by
  unfold markStep
  split <;> rfl

lemma labels_map_step (C : Setup) (D : Ds) (p : ℕ) (H : Marks) :
    labels (H.map (markStep C D p)) = labels H := by
  simp [labels, List.map_map, Function.comp_def,markStep_fst]

lemma markStep_eval {n w p lo : ℕ} {b : Bool} {s r : Family} {D : Ds} {H : Marks}
    (h : MarkOK n w b s r H) (hp : ∀ q ∈ r, q < p)
    (hs : primes (s ∪ r)) (hd : Disjoint s r) (hp' : p ∉ s ∪ r)
    (ht : Tracks n b s lo D) (hw : 0 < w) (hn : n ≤ 3076) (hl : lo ≤ p) (hpos : 0 < p)
    (hbig : ∀ j ∈ r, n < j*p+j*p)
    {y : ℕ × ℕ} (hy : y ∈ H) (hh : p*y.1 ≤ n) :
    ((markStep (cfg n w) D p y).2 : Rad (n-p*y.1) w) =
    pack (n-p*y.1) w (marked b s (insert p r) y.1) := by
  have hr := h.mem hy
  have ha := h.vals y hy p hp hh
  have hcross : ∀ i ∈ r, n-p*y.1 < i*p := by
    intro i hi
    have hi' := hbig i hi
    have hy' := hbig _ hr
    rw [Nat.mul_comm p y.1]
    omega
  let m := n-p*y.1
  let x := y.2 &&& (cfg m w).mask
  have hx : (x : Rad m w) = pack m w (marked b s r y.1) := (cast_mask m w y.2).trans ha
  unfold markStep
  rw [if_neg (show ¬ p*y.1 > (cfg n w).n from not_lt.mpr hh)]
  change (mix (cfg m w) p x (act (cfg m w) D p x) : Rad m w) = _
  rw [mix_eval, ht.eval (Nat.sub_le _ _) hn hw hpos hl, hx,
    marked_free b hp' (hp _ hr).ne hcross hs hd]

lemma marks_extend {n w p lo c : ℕ} {b : Bool} {s r : Family} {D : Ds} {H : Marks}
    (h : MarkOK n w b s r H) (hp : ∀ q ∈ r, q < p)
    (hs : primes (s ∪ r)) (hd : Disjoint s r) (hp' : p ∉ s ∪ r)
    (ht : Tracks n b s lo D) (hw : 0 < w) (hn : n ≤ 3076) (hl : lo ≤ p) (hpos : 0 < p)
    (hbig : ∀ j ∈ r, n < j*p+j*p)
    (hc : (c : Rad n w) = pack n w (total b (insert p s) r)) :
    let H' := H.map (markStep (cfg n w) D p)
    MarkOK n w b s (insert p r) (if p*p ≤ n then (p,c)::H' else H') := by
  intro H'
  have hpr : p ∉ r := fun e => hp' (mem_union_right _ e)
  have he : labels H' = labels H := labels_map_step _ _ _ _
  have hm : p ∉ labels H' := by
    rw [he,← List.mem_toFinset,h.exactKeys]
    simp [hpr]
  constructor
  · split
    · exact List.nodup_cons.mpr ⟨hm,by change (labels H').Nodup;rw [he];exact h.unique⟩
    · rw [he]; exact h.unique
  · rw [filter_insert]
    split
    · change (p::labels H').toFinset = _
      rw [List.toFinset_cons,he,h.exactKeys]
    · rw [he,h.exactKeys]
  · intro y hy k hk hky
    have hk' := hk p (mem_insert_self _ _)
    have step (h' : y ∈ H') :
        (y.2 : Rad (n-k*y.1) w) = pack (n-k*y.1) w (marked b s (insert p r) y.1) := by
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h'
      rw [markStep_fst] at hky ⊢
      have hle := Nat.mul_le_mul_right z.1 hk'.le
      apply pack_down (Nat.sub_le_sub_left hle n)
      exact markStep_eval h hp hs hd hp' ht hw hn hl hpos hbig hz (hle.trans hky)
    split at hy
    · rcases List.mem_cons.mp hy with rfl | e
      · rw [marked_self hpr]
        exact pack_down (Nat.sub_le _ _) hc
      · exact step e
    · exact step hy

lemma takeStep_eval {n w p lo : ℕ} {b : Bool} {s r : Family} {D : Ds} {a : ℕ × Marks}
    (ha : (a.1 : Rad n w) = pack n w (total b s r)) (hm : MarkOK n w b s r a.2)
    (hp : ∀ q ∈ r, q < p) (hs : primes (s ∪ r)) (hd : Disjoint s r) (hp' : p ∉ s ∪ r)
    (ht : Tracks n b s lo D) (hw : 0 < w) (hn : n ≤ 3076) (hl : lo ≤ p) (hpos : 0 < p)
    (hbig : ∀ j ∈ r, n < j*p+j*p) :
    let x := takeStep (cfg n w) D b a p
    (x.1 : Rad n w) = pack n w (total b s (insert p r)) ∧ MarkOK n w b s (insert p r) x.2 := by
  let c := act (cfg n w) D p (adj (cfg n w) b a.1 (corr (cfg n w) a.2 p))
  have hc : (c : Rad n w) = pack n w (total b (insert p s) r) := by
    rw [insert_pair b hp' hbig hs hd]
    unfold c
    rw [ht.eval le_rfl hn hw hpos hl, adj_eval hm hp, ha]
  constructor
  · change (mix (cfg n w) p a.1 c : Rad n w) = _
    rw [mix_eval, ha,hc,total_insert (show p ∉ r from fun e => hp' (mem_union_right _ e)),
      map_add,map_mul,map_natCast]
  · exact marks_extend hm hp hs hd hp' ht hw hn hl hpos hbig hc

lemma large_fold {n w lo : ℕ} {b : Bool} {s r : Family} {D : Ds} (qs : List ℕ)
    (ht : Tracks n b s lo D) (hw : 0 < w) (hn : n ≤ 3076)
    (ha : ∀ p ∈ qs, lo ≤ p) (ho : qs.Pairwise (· < ·)) (hbig : ∀ p ∈ qs, n < p*p+p*p)
    (hs : primes (s ∪ (r ∪ qs.toFinset))) (hd : Disjoint s (r ∪ qs.toFinset))
    (hr : ∀ q ∈ r, ∀ p ∈ qs, q < p ∧ n < q*p+q*p)
    (a : ℕ × Marks) (h : (a.1 : Rad n w) = pack n w (total b s r)) (hm : MarkOK n w b s r a.2) :
    ((qs.foldl (takeStep (cfg n w) D b) a).1 : Rad n w) = pack n w (total b s (r ∪ qs.toFinset)) := by
  induction qs generalizing r a with
  | nil => simpa using h
  | cons p qs ih =>
    have e : r ∪ (p::qs).toFinset = insert p r ∪ qs.toFinset := by
      rw [List.toFinset_cons,union_insert,insert_union]
    have sub : r ⊆ r ∪ (p::qs).toFinset := subset_union_left
    have hpr : p ∈ r ∪ (p::qs).toFinset := mem_union_right _ (by simp)
    have hpos := (hs p (mem_union_right _ hpr)).pos
    have hl : ∀ q ∈ r, q < p := fun q hq => (hr q hq p (by simp)).1
    have hp : p ∉ s ∪ r := by
      rw [mem_union,not_or]
      exact ⟨disjoint_right.mp hd hpr,fun e => (hl _ e).false⟩
    have hs' := hs.mono (union_subset_union (Subset.refl s) sub)
    obtain ⟨h₁,h₂⟩ := takeStep_eval h hm hl hs' (hd.mono_right sub) hp ht hw hn
      (ha p (by simp)) hpos (fun q hq => (hr q hq p (by simp)).2)
    rw [e] at hs hd ⊢
    rw [List.foldl_cons]
    apply ih (fun q hq => ha q (by simp [hq])) (List.pairwise_cons.mp ho).2
      (fun q hq => hbig q (by simp [hq])) hs hd _ _ h₁ h₂
    intro j hj q hq
    rcases mem_insert.mp hj with rfl|hj'
    · have hlt := (List.pairwise_cons.mp ho).1 q hq
      exact ⟨hlt,by have := hbig j (by simp); nlinarith⟩
    · exact hr j hj' q (List.mem_cons_of_mem _ hq)

lemma runLarge_eval {n w lo a : ℕ} {b : Bool} {s : Family} {D : Ds} (qs : List ℕ)
    (ht : Tracks n b s lo D) (hw : 0 < w) (hn : n ≤ 3076)
    (ha : ∀ p ∈ qs, lo ≤ p) (ho : qs.Pairwise (· < ·)) (hbig : ∀ p ∈ qs, n < p*p+p*p)
    (hs : primes (s ∪ qs.toFinset)) (hd : Disjoint s qs.toFinset)
    (h : (a : Rad n w) = pack n w (series b s)) :
    (runLarge (cfg n w) D b a qs : Rad n w) = pack n w (total b s qs.toFinset) := by
  have hm : MarkOK n w b s ∅ [] := by constructor <;> simp [labels]
  simpa [runLarge] using large_fold (r:=∅) qs ht hw hn ha ho hbig
    (by simpa using hs) (by simpa using hd) (by simp) (a,[]) (by simpa [total_zero] using h) hm

end
end Moller

namespace Moller
noncomputable section
open Finset PowerSeries

def addSmall (p : ℕ) (r : Family) : Family := if p = 0 then r else insert p r

def group (s : Start) : List Step → Family
  | [] => s.last.toFinset
  | h::l => addSmall h.p (group s l) ∪ h.qs.toFinset

def floorP (lo p : ℕ) := if p = 0 then lo else p

def valid (s : Start) (lo : ℕ) : List Step → Bool
  | [] => decide (s.last.Pairwise (· < ·) ∧ (∀ p ∈ s.last, lo ≤ p) ∧
                   (∀ p ∈ s.last, s.n < p*p+p*p))
  | h::l =>
    let r := group s l
    let t := addSmall h.p r
    let w := width s l
    decide ((h.p = 0 ∨ lo ≤ h.p ∧ h.p ∉ r) ∧ 0 < w ∧ w ≤ h.w ∧
            (w = h.w ∨ mass t * 2^204 < bias w) ∧ h.qs.Nodup ∧
            (∀ p ∈ h.qs, lo ≤ p ∧ p ∉ t ∧ ∀ i ∈ t ∪ h.qs.toFinset, s.n < i*p)) &&
    valid s (floorP lo h.p) l

lemma runFree_eval {n w lo : ℕ} {b : Bool} {s r : Family} {D : Ds} (qs : List ℕ)
    (ht : Tracks n b s lo D) (hw : 0 < w) (hn : n ≤ 3076)
    (ho : qs.Nodup) (ha : ∀ p ∈ qs, lo ≤ p ∧ p ∉ r ∧ ∀ i ∈ r ∪ qs.toFinset, n < i*p)
    (hs : primes (s ∪ (r ∪ qs.toFinset))) (hd : Disjoint s (r ∪ qs.toFinset))
    (a : ℕ) (h : (a : Rad n w) = pack n w (total b s r)) :
    (runFree (cfg n w) D a qs : Rad n w) = pack n w (total b s (r ∪ qs.toFinset)) := by
  induction qs generalizing r a with
  | nil => simpa [runFree] using h
  | cons p qs ih =>
    have e : r ∪ (p::qs).toFinset = insert p r ∪ qs.toFinset := by
      rw [List.toFinset_cons,union_insert,insert_union]
    obtain ⟨hl,hp,hq⟩ := ha p (by simp)
    have sub : r ⊆ r ∪ (p::qs).toFinset := subset_union_left
    have hpr : p ∈ r ∪ (p::qs).toFinset := mem_union_right _ (by simp)
    have hn' : p ∉ s ∪ r := by simp [hp,disjoint_right.mp hd hpr]
    have hpos := (hs p (mem_union_right _ hpr)).pos
    have hh := insert_free (w:=w) b hn' (fun q hq' => hq q (sub hq'))
      (hs.mono (union_subset_union (Subset.refl s) sub)) (hd.mono_right sub)
    have h' : (mix (cfg n w) p a (act (cfg n w) D p a) : Rad n w) =
        pack n w (total b s (insert p r)) := by
      rw [mix_eval,ht.eval le_rfl hn hw hpos hl, h, total_insert hp,map_add,map_mul,map_natCast,hh]
    rw [e] at hs hd ⊢
    rw [runFree,List.foldl_cons]
    apply ih (List.nodup_cons.mp ho).2 _ hs hd _ h'
    intro q hq'
    obtain ⟨h₁,h₂,h₃⟩ := ha q (List.mem_cons_of_mem _ hq')
    rw [e] at h₃
    have hne : q ≠ p := fun he => (List.nodup_cons.mp ho).1 (he ▸ hq')
    exact ⟨h₁,by simp [hne,h₂],h₃⟩

structure Ready (a : Start) (s : Family) (lo : ℕ) (u : Input) : Prop where
  ds : Tracks a.n a.sign s lo u.ds
  val : (u.a : Rad a.n a.w) = pack a.n a.w (series a.sign s)

lemma Ready.next {a : Start} {s : Family} {lo p : ℕ} {u : Input}
    (h : Ready a s lo u) (hp : 0 < p) (hs : p ∉ s) (hl : lo ≤ p)
    (hw : 0 < a.w) (hn : a.n ≤ 3076) :
    Ready a (insert p s) p (includeP a u p) := by
  refine ⟨h.ds.next hp hs hl,?_⟩
  change (act (cfg a.n a.w) u.ds p u.a : Rad a.n a.w) = _
  rw [h.ds.eval le_rfl hn hw hp hl,h.val,series_insert a.sign hs,map_mul]

def predOK (a : Start) (l : List Step) (s : Family) (u : Input) :=
  (calcN a l u : Rad a.n (width a l)) = pack a.n (width a l) (total a.sign s (group a l))

lemma calcN_ok (a : Start) (l : List Step) {lo : ℕ} {s : Family} {u : Input}
    (hw : 0 < a.w) (hn : a.n ≤ 3076) (hv : valid a lo l = true)
    (hs : primes (s ∪ group a l)) (hd : Disjoint s (group a l)) (hu : Ready a s lo u) :
    predOK a l s u := by
  induction l generalizing lo s u with
  | nil =>
    rw [valid,decide_eq_true_eq] at hv
    exact runLarge_eval a.last hu.ds hw hn hv.2.1 hv.1 hv.2.2 hs hd hu.val
  | cons h l ih =>
    rw [valid,Bool.and_eq_true,decide_eq_true_eq] at hv
    obtain ⟨⟨hp,hw',hle,hbound,hnd,hqs⟩,hv⟩ := hv
    rw [group] at hs hd
    let t := addSmall h.p (group a l)
    let w := width a l
    let x := calcN a l u
    let y := calcN a l (includeP a u h.p)
    let z := if h.p = 0 then x else mix (cfg a.n w) h.p x y
    have ht : primes (s ∪ t) := hs.mono (union_subset_union (Subset.refl s) subset_union_left)
    have hd' : Disjoint s t := (disjoint_union_right.mp hd).1
    have hz : (z : Rad a.n w) = pack a.n w (total a.sign s t) := by
      by_cases he : h.p = 0
      · simp only [t,addSmall,he,if_true] at ht hd' ⊢
        rw [floorP,if_pos he] at hv
        unfold z
        rw [if_pos he]
        exact ih hv ht hd' hu
      · obtain ⟨hl,hpr⟩ := hp.resolve_left he
        rw [floorP,if_neg he] at hv
        simp only [t,addSmall,if_neg he] at ht hd' ⊢
        obtain ⟨hps,hd₁⟩ := disjoint_insert_right.mp hd'
        have hs₁ := ht.mono (union_subset_union (Subset.refl s) (subset_insert _ _))
        have hs₂ : primes (insert h.p s ∪ group a l) := by
          rw [insert_union,← union_insert]; exact ht
        have hd₂ := disjoint_insert_left.mpr ⟨hpr,hd₁⟩
        have hx : (x : Rad a.n w) = pack a.n w (total a.sign s (group a l)) :=
          ih hv hs₁ hd₁ ⟨hu.ds.down hl, hu.val⟩
        have hy : (y : Rad a.n w) = pack a.n w (total a.sign (insert h.p s) (group a l)) :=
          ih hv hs₂ hd₂ (hu.next (Nat.pos_of_ne_zero he) hps hl hw hn)
        unfold z
        rw [if_neg he,mix_eval,hx,hy,total_insert hpr,map_add,map_mul,map_natCast]
    have hz' : (↑(if w = h.w then z else widen (a.n+1) w h.w z : ℕ) : Rad a.n h.w)
        = pack a.n h.w (total a.sign s t) := by
      by_cases he : w = h.w
      · rw [if_pos he,← he]; exact hz
      · rw [if_neg he]
        exact widen_eval hw' hle hn (total_fits ht hn (hbound.resolve_left he)) hz
    unfold predOK
    rw [calcN,group]
    exact runFree_eval h.qs hu.ds (hw'.trans_le hle) hn hnd hqs hs hd _ hz'

end
end Moller

namespace Moller

def scanTrial (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | k+1, d => if p < d*d then true else (p%d != 0) && scanTrial p k (d+1)
def pl (n : ℕ) : List ℕ :=
  (List.range (n+1)).filter (fun p => (2 < p) && scanTrial p p 2)

def asc (lo : ℕ) : List ℕ → Bool
  | [] => true
  | a::l => decide (lo ≤ a) && asc (a+1) l

def put (p : ℕ) (l : List ℕ) := if p = 0 then l else p::l
def roll (s : Start) : List Step → List ℕ
  | [] => s.last
  | h::l => put h.p (roll s l) ++ h.qs

def botL (u : List ℕ) := u.foldr min 10000
def topL (u : List ℕ) := u.foldr max 0
def weightL (u : List ℕ) := (u.map Nat.succ).prod
def gate (s : Start) (lo : ℕ) : List Step → Bool
  | [] => asc lo s.last && s.last.all (fun p => s.n < p*p+p*p)
  | h::l =>
    let r := roll s l
    let t := put h.p r
    let w := width s l
    ((h.p == 0) || ((lo ≤ h.p) && (h.p < botL r))) &&
    (0 < w) && (w ≤ h.w) &&
    ((w == h.w) || (weightL t * 2^204 < bias w)) &&
    asc lo h.qs &&
    h.qs.all (fun p => (topL t < p) && (s.n < botL (t ++ h.qs)*p)) &&
    gate s (floorP lo h.p) l

open Finset PowerSeries

lemma trial_def (p d k : ℕ) :
    scanTrial p k d = true ↔ ∀ m, d ≤ m → m < d+k → m*m ≤ p → ¬m ∣ p := by
  induction k generalizing d with
  | zero =>
    exact ⟨fun _ m hm e => by omega,fun _ => rfl⟩
  | succ k ih =>
    rw [scanTrial]
    split
    · constructor
      · intro _ m hm _ he
        nlinarith
      · exact fun _ => rfl
    · next h =>
      rw [Bool.and_eq_true,ih,bne_iff_ne, ne_eq,← Nat.dvd_iff_mod_eq_zero]
      constructor
      · rintro ⟨hd,he⟩ m hm hm' hmp
        by_cases e : m=d
        · exact e.symm ▸ hd
        · exact he m (by omega) (by omega) hmp
      · intro he
        exact ⟨he d le_rfl (by omega) (by omega),fun m hm hm' => he m (by omega) (by omega)⟩

lemma trial_prime {p : ℕ} (h : 2 < p) : scanTrial p p 2 = true ↔ Nat.Prime p := by
  rw [trial_def,Nat.prime_def_le_sqrt]
  exact ⟨fun e => ⟨h.le,fun m hm hmp =>
    e m hm (by have := Nat.sqrt_le_self p; omega) (Nat.le_sqrt.mp hmp)⟩,
    fun e m hm _ hmp => e.2 m hm (Nat.le_sqrt.mpr hmp)⟩

lemma pl_ok (n : ℕ) : (pl n).toFinset = oddPr n := by
  ext p
  rw [pl,List.mem_toFinset,List.mem_filter,List.mem_range,Bool.and_eq_true,
    decide_eq_true_eq,mem_odd,Nat.lt_succ_iff]
  by_cases h : 2 < p
  · simp [h,trial_prime h]
  · simp [h]

lemma roll_set (s : Start) (l : List Step) : (roll s l).toFinset = group s l := by
  induction l with
  | nil => rfl
  | cons h l ih =>
    rw [roll,group,List.toFinset_append,put,addSmall]
    split <;> simp [ih]

lemma weight_upper (l : List ℕ) : mass l.toFinset ≤ weightL l := by
  induction l with
  | nil => simp [weightL,mass]
  | cons p l ih =>
    rw [List.toFinset_cons,weightL,List.map_cons,List.prod_cons]
    change _ ≤ (p+1)*weightL l
    by_cases h : p ∈ l.toFinset
    · rw [insert_eq_of_mem h]
      nlinarith
    · rw [mass_insert h]
      exact Nat.mul_le_mul_left _ ih

lemma bot_le {l : List ℕ} {i : ℕ} (h : i ∈ l) : botL l ≤ i := by
  induction l with
  | nil => contradiction
  | cons p l ih =>
    change min p (botL l) ≤ i
    rcases List.mem_cons.mp h with rfl|h'
    · exact min_le_left _ _
    · exact le_trans (min_le_right _ _) (ih h')

lemma le_topL {l : List ℕ} {i : ℕ} (h : i ∈ l) : i ≤ topL l := by
  induction l with
  | nil => contradiction
  | cons p l ih =>
    change i ≤ max p (topL l)
    rcases List.mem_cons.mp h with rfl|h'
    · exact le_max_left _ _
    · exact le_trans (ih h') (le_max_right _ _)

lemma asc_ok {l : List ℕ} {lo : ℕ} (h : asc lo l = true) :
    l.Pairwise (· < ·) ∧ (∀ p ∈ l, lo ≤ p) := by
  induction l generalizing lo with
  | nil => simp
  | cons a l ih =>
    rw [asc,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨hp,ha⟩ := ih h.2
    exact ⟨List.pairwise_cons.mpr ⟨ha,hp⟩,
      fun q hq => (List.mem_cons.mp hq).elim (fun e => e.symm ▸ h.1)
        (fun e => h.1.trans (Nat.le_of_lt (ha q e)))⟩

lemma put_set (p : ℕ) (l : List ℕ) : (put p l).toFinset = addSmall p l.toFinset := by
  rw [put,addSmall]
  split <;> simp

lemma gate_ok {s : Start} {lo : ℕ} {l : List Step} (h : gate s lo l = true) :
    valid s lo l = true := by
  induction l generalizing lo with
  | nil =>
    rw [gate,Bool.and_eq_true,List.all_eq_true] at h
    rw [valid,decide_eq_true_eq]
    exact ⟨(asc_ok h.1).1,(asc_ok h.1).2,fun p hp => of_decide_eq_true (h.2 p hp)⟩
  | cons k l ih =>
    rw [gate] at h
    simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq,List.all_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨hp,hw⟩,hle⟩,hw'⟩,ha⟩,hq⟩,hr⟩ := h
    rw [valid,Bool.and_eq_true,decide_eq_true_eq]
    refine ⟨⟨?_,hw,hle,?_,(asc_ok ha).1.nodup,?_⟩,ih hr⟩
    · rcases hp with h | ⟨h,h'⟩
      · exact Or.inl h
      · refine Or.inr ⟨h,?_⟩
        rw [← roll_set,List.mem_toFinset]
        exact fun he => h'.not_ge (bot_le he)
    · rcases hw' with he|he
      · exact Or.inl he
      · right
        rw [← roll_set,← put_set]
        exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (weight_upper _)) he
    · intro p he
      obtain ⟨h₁,h₂⟩ := hq p he
      rw [← roll_set,← put_set,← List.toFinset_append,List.mem_toFinset]
      refine ⟨(asc_ok ha).2 _ he,fun e => h₁.not_ge (le_topL e),?_⟩
      intro i hi
      exact lt_of_lt_of_le h₂ (Nat.mul_le_mul_right _ (bot_le (List.mem_toFinset.mp hi)))

def which (a : Start) (b : Bool) : Start := ⟨a.n,a.w,b,a.last⟩

lemma roll_sign (a : Start) (l : List Step) (b : Bool) :
    roll (which a b) l = roll a l := by
  induction l with
  | nil => rfl
  | cons h t ih => rw [roll,roll,ih]

lemma width_sign (a : Start) (l : List Step) (b : Bool) :
    width (which a b) l = width a l := by cases l <;> rfl

lemma gate_sign (a : Start) (l : List Step) (b : Bool) (lo : ℕ) :
    gate (which a b) lo l = gate a lo l := by
  induction l generalizing lo with
  | nil => rfl
  | cons h l ih =>
    rw [gate,gate,roll_sign,width_sign,ih]
    rfl

noncomputable def oddSum (n : ℕ) (b : Bool) : ℤ := coeff n (total b ∅ (oddPr n))

lemma certified (a : Start) (l : List Step) (b : Bool) (hw : 0 < a.w) (hn : a.n ≤ 3076)
    (hw' : 0 < width a l)
    (hv : gate a 1 l = true) (hp : roll a l = pl a.n)
    (hm : weightL (roll a l) * 2^204 < bias (width a l))
    (v : Saved (jobVal (rootJob (which a b) l))) :
    oddSum a.n b = readCoeff a.n (width a l) v.val := by
  have hg : group (which a b) l = oddPr a.n := by rw [← roll_set,roll_sign,hp,pl_ok]
  have hs : primes (∅ ∪ oddPr a.n) := by
    rw [empty_union]
    exact fun p h => (mem_odd.mp h).2.2
  have hmass : mass (oddPr a.n) * 2^204 < bias (width a l) := by
    apply lt_of_le_of_lt _ hm
    apply Nat.mul_le_mul_right
    simpa only [hp,pl_ok] using weight_upper (roll a l)
  have hu : Ready (which a b) ∅ 1 (first (which a b)) :=
    ⟨tracks_nil a.n b, first_eval _ hw hn⟩
  have h := calcN_ok (which a b) l hw hn (gate_ok (by rw [gate_sign];exact hv))
    (by rw [hg]; exact hs) (by simp) hu
  unfold predOK at h
  rw [hg,width_sign] at h
  have hv' : calcN (which a b) l (first (which a b)) = v.val := v.property
  rw [hv'] at h
  exact (readCoeff_eval hw' (total_fits hs hn hmass) h).symm

end Moller

namespace Moller
noncomputable section
open PowerSeries Finset

lemma signed_map {f : PS →* PS} {j k : ℕ} (h : Units.map f (unitX j) = unitX k) (b : Bool) :
    Units.map f (signed b j) = signed b k := by
  cases b <;> simp [signed,h]

lemma unit_expand {j k : ℕ} (hj : 0 < j) (hk : k ≠ 0) :
    Units.map (PowerSeries.expand k hk).toMonoidHom (unitX j) = unitX (j*k) := by
  apply Units.ext
  rw [Units.coe_map,val_unitX hj,val_unitX (Nat.mul_pos hj (Nat.pos_of_ne_zero hk))]
  change PowerSeries.expand k hk ((1 : PS)-X^j) = _
  rw [map_sub,map_one,map_pow,expand_X,← pow_mul,Nat.mul_comm k j]

lemma expand_series {s : Family} (hs : primes s) (b : Bool) {k : ℕ} (hk : k ≠ 0) :
    PowerSeries.expand k hk (series b s) = ↑(kernelF b s k) := by
  let F := (PowerSeries.expand (R:=ℤ) k hk).toMonoidHom
  change F ↑(kernelF b s 1) = _
  rw [← Units.coe_map,kernelF,kernelF,map_prod]
  apply congrArg Units.val
  apply prod_congr rfl
  intro t ht
  rw [mul_one]
  exact signed_map (unit_expand (pr_pos (hs.mono (mem_powerset.mp ht))) hk) _

lemma const_series {s : Family} (hs : primes s) (b : Bool) :
    constantCoeff (series b s) = 1 := by
  rw [series,kernelF,Units.coe_prod,map_prod]
  apply prod_eq_one
  intro t ht
  rw [mul_one]
  have hj := pr_pos (hs.mono (mem_powerset.mp ht))
  have hx : constantCoeff (unitX (pr t) : PS) = 1 := by rw [val_unitX hj]; simp [hj.ne']
  unfold signed
  split
  · exact hx
  · have h := congrArg (constantCoeff (R:=ℤ)) (Units.mul_inv (unitX (pr t)))
    rw [map_mul,hx,map_one,one_mul] at h
    exact h

lemma expand_poly {k : ℕ} (hk : k ≠ 0) (p : Polynomial ℤ) :
    PowerSeries.expand k hk (p : PS) = ↑(Polynomial.expand ℤ k p) := by
  ext i
  simp only [PowerSeries.coeff_expand,Polynomial.coeff_coe,
    Polynomial.coeff_expand (Nat.pos_of_ne_zero hk)]

def normC (d : ℕ) : Polynomial ℤ :=
  if d = 1 then -Polynomial.cyclotomic d ℤ else Polynomial.cyclotomic d ℤ

lemma expand_norm {p d : ℕ} (hp : Nat.Prime p) (h : ¬p ∣ d) :
    Polynomial.expand ℤ p (normC d) = normC (d*p) * normC d := by
  have hdp : d*p ≠ 1 := fun he => hp.ne_one (Nat.eq_one_of_mul_eq_one_left he)
  simp only [normC,if_neg hdp]
  split <;> simp only [map_neg,Polynomial.cyclotomic_expand_eq_cyclotomic_mul hp h,mul_neg]

lemma normC_eq {s : Family} (hs : primes s) :
    (normC (pr s) : PS) = series (twist true s.card) s := by
  induction s using Finset.induction_on with
  | empty =>
    simp [pr,normC,Polynomial.cyclotomic_one,series,kernel_empty,twist,signed,
      val_unitX (show 0 < 1 by omega), sub_eq_add_neg,add_comm]
  | @insert p s hp ih =>
    have h := hs.mono (subset_insert p s)
    have hpr := hs p (mem_insert_self _ _)
    have hpn : ¬p ∣ pr s := by
      have hf : (pr s).primeFactors = s := Nat.primeFactors_prod h
      exact fun e => hp (hf ▸ ((Nat.mem_primeFactors_of_ne_zero (pr_pos h).ne').mpr ⟨hpr,e⟩))
    let b := twist true s.card
    have hh : (normC (pr s*p) : PS) * series b s = ↑(kernelF b s p) := by
      rw [← expand_series h b hpr.ne_zero]
      change (normC (pr s*p) : PS) * series (twist true s.card) s = _
      unfold b
      rw [← ih h,expand_poly,expand_norm hpr hpn,Polynomial.coe_mul]
    rw [pr_insert hp, Nat.mul_comm p,card_insert_of_notMem hp,twist,series_insert _ hp]
    change _ = series (!b) s * ↑((kernelF (!b) s p)⁻¹)
    rw [series,kernel_not,kernel_not,inv_inv]
    apply (Units.mul_left_inj (kernelF b s 1)).mp
    unfold series at hh
    rw [hh,mul_right_comm,← Units.val_mul,inv_mul_cancel,Units.val_one,one_mul]

lemma expand_low {s : Family} (hs : primes s) {q L : ℕ} (h : L < q) (b : Bool) (a : PS) :
    coeff L (a * (kernelF b s q : PS)) = coeff L a := by
  have hq : q ≠ 0 := by omega
  rw [← expand_series hs b hq]
  conv => rhs; rw [← mul_one a]
  rw [coeff_mul,coeff_mul]
  apply sum_congr rfl
  intro k hk
  have ke := HasAntidiagonal.mem_antidiagonal.mp hk
  by_cases hc : k.2 = 0
  · simp [hc,coeff_zero_eq_constantCoeff,const_series hs]
  · have hd : ¬q ∣ k.2 := fun hd => by have := Nat.le_of_dvd (Nat.pos_of_ne_zero hc) hd; omega
    rw [coeff_expand_of_not_dvd _ hq _ hd,coeff_one,if_neg hc]

lemma coeff_normC {d L : ℕ} (h : d = 1 → 2 ≤ L) :
    coeff L (normC d : PS) = (Polynomial.cyclotomic d ℤ).coeff L := by
  rw [Polynomial.coeff_coe,normC]
  split
  · next hd =>
    have hL := h hd
    rw [hd,Polynomial.cyclotomic_one,Polynomial.coeff_neg]
    simp [Polynomial.coeff_sub,Polynomial.coeff_X,Polynomial.coeff_one,
      show 1 ≠ L by omega,show L ≠ 0 by omega]
  · rfl

def pairC (s : Family) (L : ℕ) : ℤ :=
  coeff L (series true s) + coeff L (series false s)

lemma coeff_pair {s : Family} (hs : primes s) {q L : ℕ} (hq : Nat.Prime q)
    (hq' : q ∉ s) (hl : L < q) (h1 : pr s = 1 → 2 ≤ L) :
    (Polynomial.cyclotomic (pr s) ℤ).coeff L +
      (Polynomial.cyclotomic (pr s*q) ℤ).coeff L = pairC s L := by
  have hs' : primes (insert q s) := by
    intro i hi
    rcases mem_insert.mp hi with rfl|he
    · exact hq
    · exact hs i he
  have hne : pr s*q ≠ 1 := fun e => hq.ne_one (Nat.eq_one_of_mul_eq_one_left e)
  rw [← coeff_normC h1,← coeff_normC (show pr s*q = 1 → 2 ≤ L from fun e => (hne e).elim),
    Nat.mul_comm (pr s) q,← pr_insert hq', normC_eq hs,normC_eq hs', card_insert_of_notMem hq',
    twist,series_insert _ hq',kernel_not,inv_inv,expand_low hs hl]
  unfold pairC
  cases twist true s.card
  · exact add_comm _ _
  · rfl

lemma cyclo_dilate {m d L : ℕ} (hm : 0 < m)
    (hd : ∀ p ∈ m.primeFactors, p ∣ d) :
    (Polynomial.cyclotomic (m*d) ℤ).coeff (m*L) = (Polynomial.cyclotomic d ℤ).coeff L := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases e : m = 1
    · simp [e]
    obtain ⟨p,hp,i,hi⟩ := Nat.exists_prime_and_dvd e
    subst m
    have hi : 0 < i := Nat.pos_of_ne_zero (by intro e; simp [e] at hm)
    have hp' : p ∈ (p*i).primeFactors :=
      (Nat.mem_primeFactors_of_ne_zero hm.ne').mpr ⟨hp,dvd_mul_right p i⟩
    have hd' : p ∣ i*d := dvd_mul_of_dvd_right (hd p hp') _
    rw [Nat.mul_assoc,Nat.mul_assoc, Nat.mul_comm p (i*d),
      ← Polynomial.cyclotomic_expand_eq_cyclotomic hp hd',
      Polynomial.coeff_expand_mul' hp.pos]
    exact ih i (by have := hp.one_lt; nlinarith) hi
      (fun r hr => hd r (Nat.primeFactors_mono (dvd_mul_left i p) hm.ne' hr))

lemma cyclo_cast (d n : ℕ) :
    (Polynomial.cyclotomic d ℚ).coeff n = ↑((Polynomial.cyclotomic d ℤ).coeff n) := by
  rw [← Polynomial.map_cyclotomic_int,Polynomial.coeff_map]
  rfl

lemma cyclo_layer {m q L : ℕ} {s : Family}
    (hm : 0 < m) (hn : 2 ≤ m*L) (hs : primes s) (hms : m.primeFactors ⊆ s)
    (hq : Nat.Prime q) (hq' : q ∉ s) (hl : L < q) :
    (Polynomial.cyclotomic (m*pr s) ℚ).coeff (m*L) +
    (Polynomial.cyclotomic (m*pr s*q) ℚ).coeff (m*L) = (pairC s L : ℚ) := by
  have h : ∀ p ∈ m.primeFactors, p ∣ pr s :=
    fun p hp => dvd_prod_of_mem (fun x => x) (hms hp)
  have h1 : pr s = 1 → 2 ≤ L := by
    intro e
    have hm' : m = 1 := by
      by_contra hh
      obtain ⟨p,hp,hpm⟩ := Nat.exists_prime_and_dvd hh
      have hp' := h p ((Nat.mem_primeFactors_of_ne_zero hm.ne').mpr ⟨hp,hpm⟩)
      rw [e] at hp'
      exact hp.ne_one (Nat.eq_one_of_dvd_one hp')
    simpa [hm'] using hn
  rw [cyclo_cast,cyclo_cast,Nat.mul_assoc m (pr s) q,cyclo_dilate hm h,
    cyclo_dilate hm (fun p hp => dvd_mul_of_dvd_left (h p hp) q),← Int.cast_add,
    coeff_pair hs hq hq' hl h1]

lemma pair_high {s : Family} {p L : ℕ} (hs : primes s) (h : p ∉ s) (hp : L < p) :
    pairC (insert p s) L = pairC s L := by
  unfold pairC
  rw [series_insert _ h,series_insert _ h,← kernel_not,← kernel_not,
    expand_low hs hp,expand_low hs hp]

def rho : PSˣ →* PSˣ := Units.map (PowerSeries.rescale (-1 : ℤ)).toMonoidHom

lemma unit_twice {d : ℕ} (h : Odd d) : unitX (d*2) = unitX d * rho (unitX d) := by
  have hd : 0 < d := by obtain ⟨k,e⟩ := h; omega
  apply Units.ext
  rw [Units.val_mul,rho,Units.coe_map,val_unitX (by omega),val_unitX hd]
  change (1 : PS) - X^(d*2) = (1-X^d) * PowerSeries.rescale (-1 : ℤ) (1-X^d)
  rw [map_sub,map_one,map_pow,rescale_neg_one_X, neg_eq_neg_one_mul X,mul_pow,h.neg_one_pow, pow_mul]
  ring

lemma signed_twice {d : ℕ} (h : Odd d) (b : Bool) :
    signed b (d*2) = signed b d * rho (signed b d) := by
  cases b <;> simp [signed,unit_twice h,mul_comm]

lemma kernel_twice {s : Family} (hs : primes s) (h : 2 ∉ s) (b : Bool) :
    kernelF b s 2 = kernelF b s 1 * rho (kernelF b s 1) := by
  rw [kernelF,kernelF,map_prod,← prod_mul_distrib]
  apply prod_congr rfl
  intro t ht
  rw [mul_one]
  apply signed_twice
  apply prod_induction (fun i => i) Odd (fun _ _ u v => u.mul v) odd_one
  intro i hi
  have h' := mem_powerset.mp ht hi
  exact (hs i h').odd_of_ne_two (fun e => h (e ▸ h'))

lemma series_twice {s : Family} (hs : primes s) (h : 2 ∉ s) (b : Bool) :
    series b (insert 2 s) = rescale (-1 : ℤ) (series (!b) s) := by
  rw [series_insert b h,series,series,kernel_twice hs h,kernel_not,← Units.val_mul,
    mul_inv,← mul_assoc,mul_inv_cancel,one_mul,← map_inv,rho, Units.coe_map]
  rfl

lemma pair_twice {s : Family} (hs : primes s) (h : 2 ∉ s) (L : ℕ) :
    pairC (insert 2 s) L = (-1)^L * pairC s L := by
  unfold pairC
  rw [series_twice hs h,series_twice hs h,coeff_rescale,coeff_rescale,mul_add,add_comm]
  rfl

end
end Moller

namespace Moller
open Finset OMA.S_oeis_a086811
noncomputable section

lemma support_eq {m : ℕ} {s : Family} (hm : 0 < m) (hs : primes s) (h : m.primeFactors ⊆ s) :
    (m*pr s).primeFactors = s := by
  rw [Nat.primeFactors_mul hm.ne' (pr_pos hs).ne',show (pr s).primeFactors = s from
    Nat.primeFactors_prod hs, union_eq_right.mpr h]

lemma pr_part {s r : Family} (h : s ⊆ r) : pr (r \ s) * pr s = pr r :=
  prod_sdiff h

lemma enum_surj {n d : ℕ} {r : Family} (hr : primes r) (hn : n.primeFactors ⊆ r)
    (hn' : 0 < n) (hd : d ∈ (n*pr r).divisors) :
    ∃ m ∈ n.divisors, ∃ s ⊆ r, m.primeFactors ⊆ s ∧ m*pr s = d := by
  let s := d.primeFactors
  let m := d / pr s
  have hd' := Nat.pos_of_mem_divisors hd
  have hdn := Nat.dvd_of_mem_divisors hd
  have hsr : s ⊆ r := by
    have e := Nat.primeFactors_mono hdn (Nat.mul_pos hn' (pr_pos hr)).ne'
    rwa [support_eq hn' hr hn] at e
  have hs := hr.mono hsr
  have hms : m*pr s = d := Nat.div_mul_cancel (Nat.prod_primeFactors_dvd d)
  have hm : 0 < m := Nat.pos_of_ne_zero (by intro h;rw [h,zero_mul] at hms;omega)
  have hmf : m.primeFactors ⊆ s := Nat.primeFactors_mono
    (show m ∣ d from ⟨pr s,hms.symm⟩) hd'.ne'
  have hm' : m ∣ n * pr (r \ s) := by
    apply Nat.dvd_of_mul_dvd_mul_right (pr_pos hs)
    rw [hms,mul_assoc,pr_part hsr]
    exact hdn
  have hc : Nat.Coprime m (pr (r \ s)) := by
    apply Nat.coprime_of_dvd
    intro k hk hkm hkd
    have hh := hr.mono (sdiff_subset (s:=r) (t:=s))
    have hf : (pr (r \ s)).primeFactors = r \ s := Nat.primeFactors_prod hh
    have ha := (Nat.mem_primeFactors_of_ne_zero (pr_pos hh).ne').mpr ⟨hk,hkd⟩
    rw [hf] at ha
    exact (mem_sdiff.mp ha).2 (hmf ((Nat.mem_primeFactors_of_ne_zero hm.ne').mpr ⟨hk,hkm⟩))
  exact ⟨m, Nat.mem_divisors.mpr ⟨hc.dvd_of_dvd_mul_right hm',hn'.ne'⟩,s,hsr,hmf,hms⟩

def sels (r : Family) (m : ℕ) := r.powerset.filter fun s => m.primeFactors ⊆ s

lemma sum_divs {n : ℕ} {r : Family} (hr : primes r) (hn : n.primeFactors ⊆ r)
    (hn' : 0 < n) (f : ℕ → ℚ) :
    (∑ d ∈ (n*pr r).divisors, f d) =
    ∑ m ∈ n.divisors, ∑ s ∈ sels r m, f (m*pr s) := by
  let g : (Σ _ : ℕ, Family) → ℚ := fun t => f (t.1 * pr t.2)
  rw [← sum_sigma n.divisors (sels r) g]
  symm
  apply sum_bij (fun x _ => x.1 * pr x.2)
  · rintro ⟨m,s⟩ hx
    obtain ⟨hm,ht⟩ := mem_sigma.mp hx
    have hsr := mem_powerset.mp (mem_filter.mp ht).1
    exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul (Nat.dvd_of_mem_divisors hm)
      (prod_dvd_prod_of_subset _ _ (fun i => i) hsr), (Nat.mul_pos hn' (pr_pos hr)).ne'⟩
  · rintro ⟨m,s⟩ hx ⟨k,t⟩ hy he
    obtain ⟨hm,hs⟩ := mem_sigma.mp hx
    obtain ⟨hk,ht⟩ := mem_sigma.mp hy
    have hs' := hr.mono (mem_powerset.mp (mem_filter.mp hs).1)
    have ht' := hr.mono (mem_powerset.mp (mem_filter.mp ht).1)
    have hs₁ : (m*pr s).primeFactors = s := support_eq (Nat.pos_of_mem_divisors hm) hs' (mem_filter.mp hs).2
    have ht₁ : (k*pr t).primeFactors = t := support_eq (Nat.pos_of_mem_divisors hk) ht' (mem_filter.mp ht).2
    have h : s = t := hs₁.symm.trans ((congrArg Nat.primeFactors he).trans ht₁)
    subst t
    have e : m = k := Nat.eq_of_mul_eq_mul_right (pr_pos hs') he
    rw [e]
  · intro d hd
    obtain ⟨m,hm,s,hs,hms,e⟩ := enum_surj hr hn hn' hd
    exact ⟨⟨m,s⟩,mem_sigma.mpr ⟨hm,mem_filter.mpr ⟨mem_powerset.mpr hs,hms⟩⟩,e⟩
  · intros; rfl

def layerSum (r a : Family) (L : ℕ) : ℤ :=
  ∑ s ∈ r.powerset, if a ⊆ s then (pr (r \ s) : ℤ) * pairC s L else 0

lemma prime_support {n : ℕ} (hn : 0 < n) : n.primeFactors ⊆ goodPrimes n := by
  intro p hp
  exact mem_good.mpr ⟨Nat.le_of_dvd hn (Nat.dvd_of_mem_primeFactors hp),
    Nat.prime_of_mem_primeFactors hp⟩

lemma good_primes (n : ℕ) : primes (goodPrimes n) := fun _ hp => (mem_good.mp hp).2

def pairTerm (n q d : ℕ) : ℚ :=
  ((Polynomial.cyclotomic d ℚ).coeff n + (Polynomial.cyclotomic (d*q) ℚ).coeff n) / (2 * (d : ℚ))

lemma term_weight {n m q L : ℕ} {s : Family} (h : n = m*L) (hn : 2 ≤ n) (hm : 0 < m)
    (hs : s ⊆ goodPrimes n) (hm' : m.primeFactors ⊆ s) (hq : Nat.Prime q) (hqn : n < q) :
    2 * (M n : ℚ) * pairTerm n q (m*pr s) =
      (L : ℚ) * ↑(pr (goodPrimes n \ s)) * ↑(pairC s L) := by
  have he : M n = L*pr (goodPrimes n \ s)*(m*pr s) := by
    change n * pr (goodPrimes n) = _
    conv => lhs; lhs; rw [h]
    rw [← pr_part hs]
    ring
  have hl : L < q := by nlinarith
  have hq' : q ∉ s := fun e => hqn.not_ge (mem_good.mp (hs e)).1
  have hc :
      (Polynomial.cyclotomic (m*pr s) ℚ).coeff n +
      (Polynomial.cyclotomic (m*pr s*q) ℚ).coeff n = (pairC s L : ℚ) := by
    rw [h]
    exact cyclo_layer hm (h ▸ hn) ((good_primes n).mono hs) hm' hq hq' hl
  have hp : (m*pr s : ℕ) ≠ 0 := (Nat.mul_pos hm (pr_pos ((good_primes n).mono hs))).ne'
  have hz : ((m*pr s : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  rw [pairTerm,hc,he,Nat.cast_mul,Nat.cast_mul L]
  field_simp

lemma original_layers {n q : ℕ} (hn : 2 ≤ n) (hq : Nat.Prime q) (hqn : n < q) :
    2 * b n q =
      ((∑ m ∈ n.divisors, (↑(n/m) : ℤ) * layerSum (goodPrimes n) m.primeFactors (n/m) : ℤ) : ℚ) := by
  change 2 * ((M n : ℚ) * ∑ d ∈ (n*pr (goodPrimes n)).divisors, pairTerm n q d) = _
  rw [← mul_assoc,sum_divs (good_primes n) (prime_support (by omega)) (by omega),mul_sum,Int.cast_sum]
  apply sum_congr rfl
  intro m hm
  have e : n = m * (n/m) := (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hm)).symm
  rw [mul_sum,layerSum,← sum_filter,Int.cast_mul,Int.cast_natCast,Int.cast_sum,mul_sum]
  apply sum_congr rfl
  intro s hs
  rw [Int.cast_mul,Int.cast_natCast,← mul_assoc]
  exact term_weight e hn (Nat.pos_of_mem_divisors hm) (mem_powerset.mp (mem_filter.mp hs).1)
    (mem_filter.mp hs).2 hq hqn

end
end Moller

namespace Moller
open Finset OMA.S_oeis_a086811
noncomputable section

lemma erase_cond {s a : Family} {p : ℕ} (hp : p ∉ s) :
    a ⊆ s ↔ p ∉ a ∧ a.erase p ⊆ s := by
  constructor
  · exact fun h => ⟨fun e => hp (h e), (erase_subset _ _).trans h⟩
  · rintro ⟨h,ha⟩
    rwa [erase_eq_of_notMem h] at ha

lemma insert_cond {s a : Family} {p : ℕ} :
    a ⊆ insert p s ↔ a.erase p ⊆ s := by
  constructor
  · intro h i hi
    exact (mem_insert.mp (h (mem_erase.mp hi).2)).resolve_left (mem_erase.mp hi).1
  · intro h i hi
    by_cases e : i=p
    · simp [e]
    · exact mem_insert_of_mem (h (mem_erase.mpr ⟨e,hi⟩))

lemma layer_step {r a : Family} {p L : ℕ} {u : ℤ} (hp : p ∉ r)
    (he : ∀ s ⊆ r, pairC (insert p s) L = u * pairC s L) :
    layerSum (insert p r) a L =
      ((if p ∈ a then 0 else (p : ℤ)) + u) * layerSum r (a.erase p) L := by
  rw [layerSum,layerSum,sum_powerset_insert hp,← sum_add_distrib,mul_sum]
  apply sum_congr rfl
  intro s hs
  have hsr := mem_powerset.mp hs
  have hps : p ∉ s := fun e => hp (hsr e)
  have h : insert p r \ s = insert p (r \ s) := by
    ext i
    by_cases e : i = p <;> simp [e,hps]
  have h' : insert p r \ insert p s = r \ s := by
    ext i
    by_cases e : i = p <;> simp [e,hp]
  rw [h,h',pr_insert (by simp [hp]),Nat.cast_mul,he s hsr]
  simp only [insert_cond,erase_cond (a := a) hps]
  by_cases h₁ : p ∈ a <;> by_cases h₂ : a.erase p ⊆ s <;> simp only [h₁,h₂, not_true, not_false_eq_true, and_true,
    and_false, if_false, if_true] <;> ring

lemma layer_large {t r a : Family} {L : ℕ} (ht : ∀ p ∈ t, L < p) (ha : a ⊆ t)
    (hs : primes (r ∪ t)) (hd : Disjoint r t) :
    layerSum (r ∪ t) a L = (mass (t \ a) : ℤ) * layerSum r ∅ L := by
  induction t using Finset.induction_on generalizing a with
  | empty =>
    have e : a = ∅ := subset_empty.mp ha
    simp [e,mass]
  | @insert p t hp ih =>
    have hpr := (disjoint_insert_right.mp hd).1
    have hn : p ∉ r ∪ t := by simp [hpr,hp]
    have hr := hs.mono (union_subset_union (Subset.refl r) (subset_insert p t))
    have hgt := ht p (mem_insert_self _ _)
    have he : ∀ s ⊆ r ∪ t, pairC (insert p s) L = 1 * pairC s L := by
      intro s h
      rw [one_mul, pair_high (hr.mono h) (fun e => hn (h e)) hgt]
    rw [union_insert,layer_step hn he,
      ih (fun i hi => ht i (mem_insert_of_mem hi)) (insert_cond.mp ha) hr
        (disjoint_insert_right.mp hd).2]
    by_cases h : p ∈ a
    · have eq : insert p t \ a = t \ a.erase p := by
        ext i
        by_cases e : i=p <;> simp [e,h,hp]
      simp [h,eq]
    · have eq : insert p t \ a = insert p (t \ a.erase p) := by
        ext i
        by_cases e : i=p <;> simp [e,h,hp]
      rw [eq,mass_insert (by simp [hp]),Nat.cast_mul,Nat.cast_add,Nat.cast_one,if_neg h,mul_assoc]

lemma sum_odd (n : ℕ) : layerSum (oddPr n) ∅ n = oddSum n true + oddSum n false := by
  unfold layerSum pairC oddSum total avg
  simp only [empty_subset,if_true,empty_union,map_sum,coeff_n_times,mul_add,sum_add_distrib]

lemma mem_high {n m L p : ℕ} (hm : 0 < m) :
    p ∈ (oddPr n \ oddPr L) \ m.primeFactors.erase 2 ↔ p ∈ oddPr n ∧ L < p ∧ ¬p ∣ m := by
  simp only [mem_sdiff,mem_odd,mem_erase,Nat.mem_primeFactors_of_ne_zero hm.ne']
  constructor
  · rintro ⟨⟨hp,he⟩,ha⟩
    exact ⟨hp,by by_contra! h;exact he ⟨hp.1,h,hp.2.2⟩,
      fun h => ha ⟨hp.1.ne',hp.2.2,h⟩⟩
  · rintro ⟨hp,he,ha⟩
    exact ⟨⟨hp,fun h => he.not_ge h.2.1⟩,fun h => ha h.2.2⟩

def signFactor (m L : ℕ) : ℤ := (if 2 ∣ m then 0 else 2) + (-1)^L

lemma layer_eval {n m L : ℕ} (hn : 2 ≤ n) (hm : 0 < m) (hl : L ≤ n)
    (ht : m.primeFactors.erase 2 ⊆ oddPr n \ oddPr L) :
    layerSum (goodPrimes n) m.primeFactors L = signFactor m L *
      ((↑(mass ((oddPr n \ oddPr L) \ m.primeFactors.erase 2)) : ℤ) *
      (oddSum L true + oddSum L false)) := by
  have hp : 2 ∈ goodPrimes n := mem_good.mpr ⟨hn,Nat.prime_two⟩
  have h₂ : 2 ∉ oddPr n := notMem_erase _ _
  have hr : primes (oddPr n) := (good_primes n).mono (erase_subset _ _)
  have hpr : oddPr L ⊆ oddPr n := by
    intro p h
    obtain ⟨h₁,h₂,h₃⟩ := mem_odd.mp h
    exact mem_odd.mpr ⟨h₁,h₂.trans hl,h₃⟩
  have hu : oddPr L ∪ (oddPr n \ oddPr L) = oddPr n := union_sdiff_of_subset hpr
  have hh : ∀ p ∈ oddPr n \ oddPr L, L < p := by
    intro p h
    obtain ⟨ha,hb⟩ := mem_sdiff.mp h
    have e := mem_odd.mp ha
    exact lt_of_not_ge (fun h => hb (mem_odd.mpr ⟨e.1,h,e.2.2⟩))
  have ha : ∀ s ⊆ oddPr n, pairC (insert 2 s) L = (-1)^L * pairC s L :=
    fun s h => pair_twice (hr.mono h) (fun e => h₂ (h e)) L
  have hlarge := layer_large (r:=oddPr L) hh ht (by rw [hu];exact hr) disjoint_sdiff_self_right
  rw [hu,sum_odd] at hlarge
  have e : 2 ∈ m.primeFactors ↔ 2 ∣ m := by
    rw [Nat.mem_primeFactors_of_ne_zero hm.ne',and_iff_right Nat.prime_two]
  rw [show goodPrimes n = insert 2 (oddPr n) from (insert_erase hp).symm,layer_step h₂ ha,hlarge,signFactor]
  simp only [e,Nat.cast_ofNat]

lemma mass_list {l : List ℕ} (h : l.Nodup) : mass l.toFinset = weightL l := by
  induction l with
  | nil => simp [weightL,mass]
  | cons p l ih =>
    have h' := List.nodup_cons.mp h
    rw [List.toFinset_cons,mass_insert (by simpa using h'.1), ih h'.2]
    rfl

def beyond (ps : List ℕ) (L m : ℕ) := ps.filter (fun p => (L < p) && (m%p != 0))

lemma beyond_eq {n m L : ℕ} (hm : 0 < m) :
    mass ((oddPr n \ oddPr L) \ m.primeFactors.erase 2) = weightL (beyond (pl n) L m) := by
  have h : (beyond (pl n) L m).toFinset =
      (oddPr n \ oddPr L) \ m.primeFactors.erase 2 := by
    ext p
    rw [beyond,List.mem_toFinset,List.mem_filter,Bool.and_eq_true,decide_eq_true_eq,
      bne_iff_ne,mem_high hm, ← List.mem_toFinset,pl_ok,Nat.dvd_iff_mod_eq_zero]
  rw [← h,mass_list]
  exact (List.nodup_range.filter _).filter _

lemma prime769 : Nat.Prime 769 := by norm_num

lemma forced_high {m : ℕ} (hm : m ∈ (3076 : ℕ).divisors) :
    m.primeFactors.erase 2 ⊆ oddPr 3076 \ oddPr (3076/m) := by
  intro p he
  obtain ⟨hne,hp⟩ := mem_erase.mp he
  have ht := Nat.prime_of_mem_primeFactors hp
  have hpm := Nat.dvd_of_mem_primeFactors hp
  have hn := Nat.dvd_of_mem_divisors hm
  have hd : p ∣ 2 * (2*769) := hpm.trans hn
  have hs : ¬p ∣ 2 := fun h => hne ((Nat.prime_two.dvd_iff_eq ht.ne_one).mp h).symm
  have hp' : p ∣ 769 := (ht.dvd_mul.mp ((ht.dvd_mul.mp hd).resolve_left hs)).resolve_left hs
  have e : p = 769 := ((prime769.dvd_iff_eq ht.ne_one).mp hp').symm
  have hl := Nat.le_of_dvd (Nat.pos_of_mem_divisors hm) hpm
  have hne' : 3076/m < p := by
    rw [Nat.div_lt_iff_lt_mul (Nat.pos_of_mem_divisors hm)]
    nlinarith
  exact mem_sdiff.mpr ⟨mem_odd.mpr ⟨by omega,by omega,ht⟩,fun h => hne'.not_ge (mem_odd.mp h).2.1⟩

def part (ps : List ℕ) (m L : ℕ) (v : ℤ) : ℤ :=
  (L : ℤ) * (signFactor m L * ((weightL (beyond ps L m) : ℤ) * v))

def assemble (ps : List ℕ) (v1 v2 v4 v769 v1538 v3076 : ℤ) : ℤ :=
  part ps 1 3076 v3076 + (part ps 2 1538 v1538 + (part ps 4 769 v769 +
    (part ps 769 4 v4 + (part ps 1538 2 v2 + part ps 3076 1 v1))))

def psum (n : ℕ) : ℤ := oddSum n true + oddSum n false

set_option maxRecDepth 65536 in
lemma div_3076 : (3076:ℕ).divisors = {1,2,4,769,1538,3076} := by decide +kernel

lemma layer_value {m : ℕ} (hm : m ∈ (3076:ℕ).divisors) :
    ((3076/m:ℕ):ℤ) * layerSum (goodPrimes 3076) m.primeFactors (3076/m) =
      part (pl 3076) m (3076/m) (psum (3076/m)) := by
  have hp := Nat.pos_of_mem_divisors hm
  rw [layer_eval (by decide) hp (Nat.div_le_self _ _) (forced_high hm),beyond_eq hp]
  rfl

lemma sum_layers :
    2 * b 3076 3079 = (↑(assemble (pl 3076) (psum 1) (psum 2) (psum 4) (psum 769)
      (psum 1538) (psum 3076)) : ℚ) := by
  rw [original_layers (by decide) (show Nat.Prime 3079 by norm_num) (by decide)]
  apply congrArg (fun z : ℤ => (z : ℚ))
  let f := fun m : ℕ => part (pl 3076) m (3076/m) (psum (3076/m))
  calc
    _ = ∑ m ∈ (3076:ℕ).divisors, f m := sum_congr rfl (fun _ h => layer_value h)
    _ = _ := by
      rw [div_3076,sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),
        sum_insert (by decide),sum_insert (by decide),sum_singleton]
      rfl

end
end Moller

namespace Moller
def start1 (b : Bool) : Start := ⟨1,224,b,[]⟩
def steps1 : List Step :=
   []
def j1 (b : Bool) := rootJob (start1 b) steps1
def start2 (b : Bool) : Start := ⟨2,224,b,[]⟩
def steps2 : List Step :=
   []
def j2 (b : Bool) := rootJob (start2 b) steps2
def start4 (b : Bool) : Start := ⟨4,224,b,[3]⟩
def steps4 : List Step :=
   []
def j4 (b : Bool) := rootJob (start4 b) steps4
def start769 (b : Bool) : Start := ⟨769,416,b,[23,29,31,37]⟩
def steps769 : List Step :=
   [⟨3,1280,[257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769]⟩,
    ⟨5,1280,[157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251]⟩,
    ⟨7,416,[113,127,131,137,139,149,151]⟩,
    ⟨11,416,[71,73,79,83,89,97,101,103,107,109]⟩,
    ⟨13,416,[61,67]⟩,
    ⟨17,416,[47,53,59]⟩,
    ⟨19,416,[41,43]⟩]
def j769 (b : Bool) := rootJob (start769 b) steps769
def start1538 (b : Bool) : Start := ⟨1538,432,b,[29,31,37,41,43,47,53,59,61]⟩
def steps1538 : List Step :=
   [⟨0,2360,[1361,1367,1373,1381,1399,1409,1423,1427,1429,1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,1489,1493,1499,1511,1523,1531]⟩,
    ⟨0,2360,[1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163,1171,1181,1187,1193,1201,1213,1217,1223,1229,1231,1237,1249,1259,1277,1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,1327]⟩,
    ⟨0,2360,[787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,1039,1049,1051]⟩,
    ⟨3,2360,[521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773]⟩,
    ⟨5,928,[311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509]⟩,
    ⟨7,928,[223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307]⟩,
    ⟨11,928,[149,151,157,163,167,173,179,181,191,193,197,199,211]⟩,
    ⟨13,432,[127,131,137,139]⟩,
    ⟨17,432,[97,101,103,107,109,113]⟩,
    ⟨19,432,[83,89]⟩,
    ⟨23,432,[67,71,73,79]⟩]
def j1538 (b : Bool) := rootJob (start1538 b) steps1538
def start3076 (b : Bool) : Start := ⟨3076,432,b,[41,43,47,53,59,61,67,71,73,79,83]⟩
def steps3076 : List Step :=
   [⟨0,4560,[2953,2957,2963,2969,2971,2999,3001,3011,3019,3023,3037,3041,3049,3061,3067]⟩,
    ⟨0,4560,[2797,2801,2803,2819,2833,2837,2843,2851,2857,2861,2879,2887,2897,2903,2909,2917,2927,2939]⟩,
    ⟨0,4560,[2683,2687,2689,2693,2699,2707,2711,2713,2719,2729,2731,2741,2749,2753,2767,2777,2789,2791]⟩,
    ⟨0,4560,[2539,2543,2549,2551,2557,2579,2591,2593,2609,2617,2621,2633,2647,2657,2659,2663,2671,2677]⟩,
    ⟨0,4560,[2381,2383,2389,2393,2399,2411,2417,2423,2437,2441,2447,2459,2467,2473,2477,2503,2521,2531]⟩,
    ⟨0,4560,[2251,2267,2269,2273,2281,2287,2293,2297,2309,2311,2333,2339,2341,2347,2351,2357,2371,2377]⟩,
    ⟨0,4560,[2099,2111,2113,2129,2131,2137,2141,2143,2153,2161,2179,2203,2207,2213,2221,2237,2239,2243]⟩,
    ⟨0,4560,[1979,1987,1993,1997,1999,2003,2011,2017,2027,2029,2039,2053,2063,2069,2081,2083,2087,2089]⟩,
    ⟨0,4560,[1823,1831,1847,1861,1867,1871,1873,1877,1879,1889,1901,1907,1913,1931,1933,1949,1951,1973]⟩,
    ⟨0,4560,[1669,1693,1697,1699,1709,1721,1723,1733,1741,1747,1753,1759,1777,1783,1787,1789,1801,1811]⟩,
    ⟨0,4560,[1553,1559,1567,1571,1579,1583,1597,1601,1607,1609,1613,1619,1621,1627,1637,1657,1663,1667]⟩,
    ⟨0,4560,[1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,1489,1493,1499,1511,1523,1531,1543,1549]⟩,
    ⟨0,4560,[1289,1291,1297,1301,1303,1307,1319,1321,1327,1361,1367,1373,1381,1399,1409,1423,1427,1429]⟩,
    ⟨0,4560,[1153,1163,1171,1181,1187,1193,1201,1213,1217,1223,1229,1231,1237,1249,1259,1277,1279,1283]⟩,
    ⟨3,4560,[1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151]⟩,
    ⟨0,1664,[991,997,1009,1013,1019,1021]⟩,
    ⟨0,1664,[859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983]⟩,
    ⟨0,1664,[739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857]⟩,
    ⟨5,1664,[617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733]⟩,
    ⟨0,1060,[569,571,577,587,593,599,601,607,613]⟩,
    ⟨7,1060,[443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563]⟩,
    ⟨0,1060,[397,401,409,419,421,431,433,439]⟩,
    ⟨11,1060,[281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389]⟩,
    ⟨13,1060,[239,241,251,257,263,269,271,277]⟩,
    ⟨17,1060,[181,191,193,197,199,211,223,227,229,233]⟩,
    ⟨19,432,[163,167,173,179]⟩,
    ⟨23,432,[137,139,149,151,157]⟩,
    ⟨29,432,[107,109,113,127,131]⟩,
    ⟨31,432,[101,103]⟩,
    ⟨37,432,[89,97]⟩]
def j3076 (b : Bool) := rootJob (start3076 b) steps3076

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
lemma testVal1 : gate (start1 true) 1 steps1 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
lemma testGroup1 : roll (start1 true) steps1 = pl 1 := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
lemma testCap1 : weightL (roll (start1 true) steps1) * 2^204 < bias (width (start1 true) steps1) := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
lemma testVal2 : gate (start2 true) 1 steps2 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
lemma testGroup2 : roll (start2 true) steps2 = pl 2 := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
lemma testCap2 : weightL (roll (start2 true) steps2) * 2^204 < bias (width (start2 true) steps2) := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
lemma testVal4 : gate (start4 true) 1 steps4 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
lemma testGroup4 : roll (start4 true) steps4 = pl 4 := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
lemma testCap4 : weightL (roll (start4 true) steps4) * 2^204 < bias (width (start4 true) steps4) := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
lemma testVal769 : gate (start769 true) 1 steps769 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
lemma testGroup769 : roll (start769 true) steps769 = pl 769 := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
lemma testCap769 : weightL (roll (start769 true) steps769) * 2^204 < bias (width (start769 true) steps769) := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
lemma testVal1538 : gate (start1538 true) 1 steps1538 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
lemma testGroup1538 : roll (start1538 true) steps1538 = pl 1538 := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
lemma testCap1538 : weightL (roll (start1538 true) steps1538) * 2^204 < bias (width (start1538 true) steps1538) := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
lemma testVal3076 : gate (start3076 true) 1 steps3076 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
lemma testGroup3076 : roll (start3076 true) steps3076 = pl 3076 := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
lemma testCap3076 : weightL (roll (start3076 true) steps3076) * 2^204 < bias (width (start3076 true) steps3076) := by decide +kernel
end Moller

namespace Moller
noncomputable section
def xa0 := pathJob (j1 true)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a0x0x0 : Saved (jobVal (xa0 0 0)) := ⟨_,by conv => lhs; whnf⟩
def xb0 := pathJob (j1 false)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b0x0x0 : Saved (jobVal (xb0 0 0)) := ⟨_,by conv => lhs; whnf⟩
end
end Moller

namespace Moller
noncomputable section
def xa2 := pathJob (j2 true)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a2x0x0 : Saved (jobVal (xa2 0 0)) := ⟨_,by conv => lhs; whnf⟩
def xb2 := pathJob (j2 false)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b2x0x0 : Saved (jobVal (xb2 0 0)) := ⟨_,by conv => lhs; whnf⟩
end
end Moller

namespace Moller
noncomputable section
def xa4 := pathJob (j4 true)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a4x0x0 : Saved (jobVal (xa4 0 0)) := ⟨_,by conv => lhs; whnf⟩
def xb4 := pathJob (j4 false)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b4x0x0 : Saved (jobVal (xb4 0 0)) := ⟨_,by conv => lhs; whnf⟩
end
end Moller

namespace Moller
noncomputable section
def xa7 := pathJob (j769 true)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a7x3x0 : Saved (jobVal (xa7 3 0)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a7x3x1 : Saved (jobVal (xa7 3 1)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a7x2x0 := stitch (xa7 2 0) a7x3x0 a7x3x1 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a7x3x2 : Saved (jobVal (xa7 3 2)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a7x3x3 : Saved (jobVal (xa7 3 3)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a7x2x1 := stitch (xa7 2 1) a7x3x2 a7x3x3 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a7x1x0 := stitch (xa7 1 0) a7x2x0 a7x2x1 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a7x3x4 : Saved (jobVal (xa7 3 4)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a7x3x5 : Saved (jobVal (xa7 3 5)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a7x2x2 := stitch (xa7 2 2) a7x3x4 a7x3x5 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a7x3x6 : Saved (jobVal (xa7 3 6)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a7x3x7 : Saved (jobVal (xa7 3 7)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a7x2x3 := stitch (xa7 2 3) a7x3x6 a7x3x7 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a7x1x1 := stitch (xa7 1 1) a7x2x2 a7x2x3 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a7x0x0 := stitch (xa7 0 0) a7x1x0 a7x1x1 ⟨_,by conv => lhs; whnf⟩
def xb7 := pathJob (j769 false)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b7x3x0 : Saved (jobVal (xb7 3 0)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b7x3x1 : Saved (jobVal (xb7 3 1)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b7x2x0 := stitch (xb7 2 0) b7x3x0 b7x3x1 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b7x3x2 : Saved (jobVal (xb7 3 2)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b7x3x3 : Saved (jobVal (xb7 3 3)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b7x2x1 := stitch (xb7 2 1) b7x3x2 b7x3x3 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b7x1x0 := stitch (xb7 1 0) b7x2x0 b7x2x1 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b7x3x4 : Saved (jobVal (xb7 3 4)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b7x3x5 : Saved (jobVal (xb7 3 5)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b7x2x2 := stitch (xb7 2 2) b7x3x4 b7x3x5 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b7x3x6 : Saved (jobVal (xb7 3 6)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b7x3x7 : Saved (jobVal (xb7 3 7)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b7x2x3 := stitch (xb7 2 3) b7x3x6 b7x3x7 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b7x1x1 := stitch (xb7 1 1) b7x2x2 b7x2x3 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b7x0x0 := stitch (xb7 0 0) b7x1x0 b7x1x1 ⟨_,by conv => lhs; whnf⟩
end
end Moller

namespace Moller
noncomputable section
def xa1 := pathJob (j1538 true)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a1x8x0 : Saved (jobVal (xa1 8 0)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a1x8x1 : Saved (jobVal (xa1 8 1)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a1x7x0 := stitch (xa1 7 0) a1x8x0 a1x8x1 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a1x8x2 : Saved (jobVal (xa1 8 2)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a1x8x3 : Saved (jobVal (xa1 8 3)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a1x7x1 := stitch (xa1 7 1) a1x8x2 a1x8x3 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a1x6x0 := stitch (xa1 6 0) a1x7x0 a1x7x1 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a1x8x4 : Saved (jobVal (xa1 8 4)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a1x8x5 : Saved (jobVal (xa1 8 5)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a1x7x2 := stitch (xa1 7 2) a1x8x4 a1x8x5 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a1x8x6 : Saved (jobVal (xa1 8 6)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a1x8x7 : Saved (jobVal (xa1 8 7)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a1x7x3 := stitch (xa1 7 3) a1x8x6 a1x8x7 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a1x6x1 := stitch (xa1 6 1) a1x7x2 a1x7x3 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a1x5x0 := stitch (xa1 5 0) a1x6x0 a1x6x1 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a1x8x8 : Saved (jobVal (xa1 8 8)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a1x8x9 : Saved (jobVal (xa1 8 9)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a1x7x4 := stitch (xa1 7 4) a1x8x8 a1x8x9 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a1x8x10 : Saved (jobVal (xa1 8 10)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a1x8x11 : Saved (jobVal (xa1 8 11)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a1x7x5 := stitch (xa1 7 5) a1x8x10 a1x8x11 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a1x6x2 := stitch (xa1 6 2) a1x7x4 a1x7x5 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a1x8x12 : Saved (jobVal (xa1 8 12)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a1x8x13 : Saved (jobVal (xa1 8 13)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a1x7x6 := stitch (xa1 7 6) a1x8x12 a1x8x13 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a1x8x14 : Saved (jobVal (xa1 8 14)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a1x8x15 : Saved (jobVal (xa1 8 15)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a1x7x7 := stitch (xa1 7 7) a1x8x14 a1x8x15 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a1x6x3 := stitch (xa1 6 3) a1x7x6 a1x7x7 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a1x5x1 := stitch (xa1 5 1) a1x6x2 a1x6x3 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a1x4x0 := stitch (xa1 4 0) a1x5x0 a1x5x1 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a1x8x16 : Saved (jobVal (xa1 8 16)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a1x8x17 : Saved (jobVal (xa1 8 17)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a1x7x8 := stitch (xa1 7 8) a1x8x16 a1x8x17 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a1x8x18 : Saved (jobVal (xa1 8 18)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a1x8x19 : Saved (jobVal (xa1 8 19)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a1x7x9 := stitch (xa1 7 9) a1x8x18 a1x8x19 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a1x6x4 := stitch (xa1 6 4) a1x7x8 a1x7x9 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a1x8x20 : Saved (jobVal (xa1 8 20)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a1x8x21 : Saved (jobVal (xa1 8 21)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a1x7x10 := stitch (xa1 7 10) a1x8x20 a1x8x21 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a1x8x22 : Saved (jobVal (xa1 8 22)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a1x8x23 : Saved (jobVal (xa1 8 23)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a1x7x11 := stitch (xa1 7 11) a1x8x22 a1x8x23 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a1x6x5 := stitch (xa1 6 5) a1x7x10 a1x7x11 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a1x5x2 := stitch (xa1 5 2) a1x6x4 a1x6x5 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a1x8x24 : Saved (jobVal (xa1 8 24)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a1x8x25 : Saved (jobVal (xa1 8 25)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a1x7x12 := stitch (xa1 7 12) a1x8x24 a1x8x25 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a1x8x26 : Saved (jobVal (xa1 8 26)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a1x8x27 : Saved (jobVal (xa1 8 27)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a1x7x13 := stitch (xa1 7 13) a1x8x26 a1x8x27 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a1x6x6 := stitch (xa1 6 6) a1x7x12 a1x7x13 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a1x8x28 : Saved (jobVal (xa1 8 28)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a1x8x29 : Saved (jobVal (xa1 8 29)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a1x7x14 := stitch (xa1 7 14) a1x8x28 a1x8x29 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a1x8x30 : Saved (jobVal (xa1 8 30)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a1x8x31 : Saved (jobVal (xa1 8 31)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a1x7x15 := stitch (xa1 7 15) a1x8x30 a1x8x31 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a1x6x7 := stitch (xa1 6 7) a1x7x14 a1x7x15 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a1x5x3 := stitch (xa1 5 3) a1x6x6 a1x6x7 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a1x4x1 := stitch (xa1 4 1) a1x5x2 a1x5x3 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a1x3x0 := stitch (xa1 3 0) a1x4x0 a1x4x1 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a1x2x0 := unary (xa1 2 0) a1x3x0 (by rfl) ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a1x1x0 := unary (xa1 1 0) a1x2x0 (by rfl) ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a1x0x0 := unary (xa1 0 0) a1x1x0 (by rfl) ⟨_,by conv => lhs; whnf⟩
def xb1 := pathJob (j1538 false)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b1x8x0 : Saved (jobVal (xb1 8 0)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b1x8x1 : Saved (jobVal (xb1 8 1)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b1x7x0 := stitch (xb1 7 0) b1x8x0 b1x8x1 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b1x8x2 : Saved (jobVal (xb1 8 2)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b1x8x3 : Saved (jobVal (xb1 8 3)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b1x7x1 := stitch (xb1 7 1) b1x8x2 b1x8x3 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b1x6x0 := stitch (xb1 6 0) b1x7x0 b1x7x1 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b1x8x4 : Saved (jobVal (xb1 8 4)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b1x8x5 : Saved (jobVal (xb1 8 5)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b1x7x2 := stitch (xb1 7 2) b1x8x4 b1x8x5 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b1x8x6 : Saved (jobVal (xb1 8 6)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b1x8x7 : Saved (jobVal (xb1 8 7)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b1x7x3 := stitch (xb1 7 3) b1x8x6 b1x8x7 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b1x6x1 := stitch (xb1 6 1) b1x7x2 b1x7x3 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b1x5x0 := stitch (xb1 5 0) b1x6x0 b1x6x1 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b1x8x8 : Saved (jobVal (xb1 8 8)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b1x8x9 : Saved (jobVal (xb1 8 9)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b1x7x4 := stitch (xb1 7 4) b1x8x8 b1x8x9 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b1x8x10 : Saved (jobVal (xb1 8 10)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b1x8x11 : Saved (jobVal (xb1 8 11)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b1x7x5 := stitch (xb1 7 5) b1x8x10 b1x8x11 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b1x6x2 := stitch (xb1 6 2) b1x7x4 b1x7x5 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b1x8x12 : Saved (jobVal (xb1 8 12)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b1x8x13 : Saved (jobVal (xb1 8 13)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b1x7x6 := stitch (xb1 7 6) b1x8x12 b1x8x13 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b1x8x14 : Saved (jobVal (xb1 8 14)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b1x8x15 : Saved (jobVal (xb1 8 15)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b1x7x7 := stitch (xb1 7 7) b1x8x14 b1x8x15 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b1x6x3 := stitch (xb1 6 3) b1x7x6 b1x7x7 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b1x5x1 := stitch (xb1 5 1) b1x6x2 b1x6x3 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b1x4x0 := stitch (xb1 4 0) b1x5x0 b1x5x1 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b1x8x16 : Saved (jobVal (xb1 8 16)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b1x8x17 : Saved (jobVal (xb1 8 17)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b1x7x8 := stitch (xb1 7 8) b1x8x16 b1x8x17 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b1x8x18 : Saved (jobVal (xb1 8 18)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b1x8x19 : Saved (jobVal (xb1 8 19)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b1x7x9 := stitch (xb1 7 9) b1x8x18 b1x8x19 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b1x6x4 := stitch (xb1 6 4) b1x7x8 b1x7x9 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b1x8x20 : Saved (jobVal (xb1 8 20)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b1x8x21 : Saved (jobVal (xb1 8 21)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b1x7x10 := stitch (xb1 7 10) b1x8x20 b1x8x21 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b1x8x22 : Saved (jobVal (xb1 8 22)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b1x8x23 : Saved (jobVal (xb1 8 23)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b1x7x11 := stitch (xb1 7 11) b1x8x22 b1x8x23 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b1x6x5 := stitch (xb1 6 5) b1x7x10 b1x7x11 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b1x5x2 := stitch (xb1 5 2) b1x6x4 b1x6x5 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b1x8x24 : Saved (jobVal (xb1 8 24)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b1x8x25 : Saved (jobVal (xb1 8 25)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b1x7x12 := stitch (xb1 7 12) b1x8x24 b1x8x25 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b1x8x26 : Saved (jobVal (xb1 8 26)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b1x8x27 : Saved (jobVal (xb1 8 27)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b1x7x13 := stitch (xb1 7 13) b1x8x26 b1x8x27 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b1x6x6 := stitch (xb1 6 6) b1x7x12 b1x7x13 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b1x8x28 : Saved (jobVal (xb1 8 28)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b1x8x29 : Saved (jobVal (xb1 8 29)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b1x7x14 := stitch (xb1 7 14) b1x8x28 b1x8x29 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b1x8x30 : Saved (jobVal (xb1 8 30)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b1x8x31 : Saved (jobVal (xb1 8 31)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b1x7x15 := stitch (xb1 7 15) b1x8x30 b1x8x31 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b1x6x7 := stitch (xb1 6 7) b1x7x14 b1x7x15 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b1x5x3 := stitch (xb1 5 3) b1x6x6 b1x6x7 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b1x4x1 := stitch (xb1 4 1) b1x5x2 b1x5x3 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b1x3x0 := stitch (xb1 3 0) b1x4x0 b1x4x1 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b1x2x0 := unary (xb1 2 0) b1x3x0 (by rfl) ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b1x1x0 := unary (xb1 1 0) b1x2x0 (by rfl) ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b1x0x0 := unary (xb1 0 0) b1x1x0 (by rfl) ⟨_,by conv => lhs; whnf⟩
end
end Moller

namespace Moller
noncomputable section
def xa3 := pathJob (j3076 true)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x0 : Saved (jobVal (xa3 28 0)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x1 : Saved (jobVal (xa3 28 1)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x0 := stitch (xa3 27 0) a3x28x0 a3x28x1 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x2 : Saved (jobVal (xa3 28 2)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x3 : Saved (jobVal (xa3 28 3)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x1 := stitch (xa3 27 1) a3x28x2 a3x28x3 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x0 := stitch (xa3 26 0) a3x27x0 a3x27x1 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x4 : Saved (jobVal (xa3 28 4)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x5 : Saved (jobVal (xa3 28 5)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x2 := stitch (xa3 27 2) a3x28x4 a3x28x5 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x6 : Saved (jobVal (xa3 28 6)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x7 : Saved (jobVal (xa3 28 7)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x3 := stitch (xa3 27 3) a3x28x6 a3x28x7 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x1 := stitch (xa3 26 1) a3x27x2 a3x27x3 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x25x0 := stitch (xa3 25 0) a3x26x0 a3x26x1 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8 : Saved (jobVal (xa3 28 8)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x9 : Saved (jobVal (xa3 28 9)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4 := stitch (xa3 27 4) a3x28x8 a3x28x9 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x10 : Saved (jobVal (xa3 28 10)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x11 : Saved (jobVal (xa3 28 11)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x5 := stitch (xa3 27 5) a3x28x10 a3x28x11 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x2 := stitch (xa3 26 2) a3x27x4 a3x27x5 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x12 : Saved (jobVal (xa3 28 12)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x13 : Saved (jobVal (xa3 28 13)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x6 := stitch (xa3 27 6) a3x28x12 a3x28x13 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x14 : Saved (jobVal (xa3 28 14)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x15 : Saved (jobVal (xa3 28 15)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x7 := stitch (xa3 27 7) a3x28x14 a3x28x15 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x3 := stitch (xa3 26 3) a3x27x6 a3x27x7 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x25x1 := stitch (xa3 25 1) a3x26x2 a3x26x3 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x24x0 := stitch (xa3 24 0) a3x25x0 a3x25x1 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x16 : Saved (jobVal (xa3 28 16)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x17 : Saved (jobVal (xa3 28 17)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x8 := stitch (xa3 27 8) a3x28x16 a3x28x17 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x18 : Saved (jobVal (xa3 28 18)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x19 : Saved (jobVal (xa3 28 19)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x9 := stitch (xa3 27 9) a3x28x18 a3x28x19 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x4 := stitch (xa3 26 4) a3x27x8 a3x27x9 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x20 : Saved (jobVal (xa3 28 20)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x21 : Saved (jobVal (xa3 28 21)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x10 := stitch (xa3 27 10) a3x28x20 a3x28x21 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x22 : Saved (jobVal (xa3 28 22)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x23 : Saved (jobVal (xa3 28 23)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x11 := stitch (xa3 27 11) a3x28x22 a3x28x23 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x5 := stitch (xa3 26 5) a3x27x10 a3x27x11 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x25x2 := stitch (xa3 25 2) a3x26x4 a3x26x5 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x24 : Saved (jobVal (xa3 28 24)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x25 : Saved (jobVal (xa3 28 25)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x12 := stitch (xa3 27 12) a3x28x24 a3x28x25 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x26 : Saved (jobVal (xa3 28 26)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x27 : Saved (jobVal (xa3 28 27)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x13 := stitch (xa3 27 13) a3x28x26 a3x28x27 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x6 := stitch (xa3 26 6) a3x27x12 a3x27x13 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x28 : Saved (jobVal (xa3 28 28)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x29 : Saved (jobVal (xa3 28 29)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x14 := stitch (xa3 27 14) a3x28x28 a3x28x29 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x30 : Saved (jobVal (xa3 28 30)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x31 : Saved (jobVal (xa3 28 31)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x15 := stitch (xa3 27 15) a3x28x30 a3x28x31 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x7 := stitch (xa3 26 7) a3x27x14 a3x27x15 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x25x3 := stitch (xa3 25 3) a3x26x6 a3x26x7 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x24x1 := stitch (xa3 24 1) a3x25x2 a3x25x3 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x23x0 := stitch (xa3 23 0) a3x24x0 a3x24x1 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x32 : Saved (jobVal (xa3 28 32)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x33 : Saved (jobVal (xa3 28 33)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x16 := stitch (xa3 27 16) a3x28x32 a3x28x33 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x34 : Saved (jobVal (xa3 28 34)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x35 : Saved (jobVal (xa3 28 35)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x17 := stitch (xa3 27 17) a3x28x34 a3x28x35 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x8 := stitch (xa3 26 8) a3x27x16 a3x27x17 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x36 : Saved (jobVal (xa3 28 36)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x37 : Saved (jobVal (xa3 28 37)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x18 := stitch (xa3 27 18) a3x28x36 a3x28x37 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x38 : Saved (jobVal (xa3 28 38)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x39 : Saved (jobVal (xa3 28 39)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x19 := stitch (xa3 27 19) a3x28x38 a3x28x39 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x9 := stitch (xa3 26 9) a3x27x18 a3x27x19 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x25x4 := stitch (xa3 25 4) a3x26x8 a3x26x9 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x40 : Saved (jobVal (xa3 28 40)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x41 : Saved (jobVal (xa3 28 41)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x20 := stitch (xa3 27 20) a3x28x40 a3x28x41 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x42 : Saved (jobVal (xa3 28 42)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x43 : Saved (jobVal (xa3 28 43)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x21 := stitch (xa3 27 21) a3x28x42 a3x28x43 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x10 := stitch (xa3 26 10) a3x27x20 a3x27x21 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x44 : Saved (jobVal (xa3 28 44)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x45 : Saved (jobVal (xa3 28 45)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x22 := stitch (xa3 27 22) a3x28x44 a3x28x45 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x46 : Saved (jobVal (xa3 28 46)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x47 : Saved (jobVal (xa3 28 47)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x23 := stitch (xa3 27 23) a3x28x46 a3x28x47 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x11 := stitch (xa3 26 11) a3x27x22 a3x27x23 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x25x5 := stitch (xa3 25 5) a3x26x10 a3x26x11 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x24x2 := stitch (xa3 24 2) a3x25x4 a3x25x5 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x48 : Saved (jobVal (xa3 28 48)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x49 : Saved (jobVal (xa3 28 49)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x24 := stitch (xa3 27 24) a3x28x48 a3x28x49 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x50 : Saved (jobVal (xa3 28 50)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x51 : Saved (jobVal (xa3 28 51)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x25 := stitch (xa3 27 25) a3x28x50 a3x28x51 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x12 := stitch (xa3 26 12) a3x27x24 a3x27x25 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x52 : Saved (jobVal (xa3 28 52)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x53 : Saved (jobVal (xa3 28 53)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x26 := stitch (xa3 27 26) a3x28x52 a3x28x53 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x54 : Saved (jobVal (xa3 28 54)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x55 : Saved (jobVal (xa3 28 55)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x27 := stitch (xa3 27 27) a3x28x54 a3x28x55 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x13 := stitch (xa3 26 13) a3x27x26 a3x27x27 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x25x6 := stitch (xa3 25 6) a3x26x12 a3x26x13 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x56 : Saved (jobVal (xa3 28 56)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x57 : Saved (jobVal (xa3 28 57)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x28 := stitch (xa3 27 28) a3x28x56 a3x28x57 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x58 : Saved (jobVal (xa3 28 58)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x59 : Saved (jobVal (xa3 28 59)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x29 := stitch (xa3 27 29) a3x28x58 a3x28x59 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x14 := stitch (xa3 26 14) a3x27x28 a3x27x29 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x60 : Saved (jobVal (xa3 28 60)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x61 : Saved (jobVal (xa3 28 61)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x30 := stitch (xa3 27 30) a3x28x60 a3x28x61 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x62 : Saved (jobVal (xa3 28 62)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x63 : Saved (jobVal (xa3 28 63)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x31 := stitch (xa3 27 31) a3x28x62 a3x28x63 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x15 := stitch (xa3 26 15) a3x27x30 a3x27x31 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x25x7 := stitch (xa3 25 7) a3x26x14 a3x26x15 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x24x3 := stitch (xa3 24 3) a3x25x6 a3x25x7 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x23x1 := stitch (xa3 23 1) a3x24x2 a3x24x3 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x22x0 := stitch (xa3 22 0) a3x23x0 a3x23x1 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x21x0 := unary (xa3 21 0) a3x22x0 (by rfl) ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x128 : Saved (jobVal (xa3 28 128)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x129 : Saved (jobVal (xa3 28 129)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x64 := stitch (xa3 27 64) a3x28x128 a3x28x129 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x130 : Saved (jobVal (xa3 28 130)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x131 : Saved (jobVal (xa3 28 131)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x65 := stitch (xa3 27 65) a3x28x130 a3x28x131 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x32 := stitch (xa3 26 32) a3x27x64 a3x27x65 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x132 : Saved (jobVal (xa3 28 132)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x133 : Saved (jobVal (xa3 28 133)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x66 := stitch (xa3 27 66) a3x28x132 a3x28x133 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x134 : Saved (jobVal (xa3 28 134)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x135 : Saved (jobVal (xa3 28 135)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x67 := stitch (xa3 27 67) a3x28x134 a3x28x135 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x33 := stitch (xa3 26 33) a3x27x66 a3x27x67 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x25x16 := stitch (xa3 25 16) a3x26x32 a3x26x33 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x136 : Saved (jobVal (xa3 28 136)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x137 : Saved (jobVal (xa3 28 137)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x68 := stitch (xa3 27 68) a3x28x136 a3x28x137 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x138 : Saved (jobVal (xa3 28 138)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x139 : Saved (jobVal (xa3 28 139)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x69 := stitch (xa3 27 69) a3x28x138 a3x28x139 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x34 := stitch (xa3 26 34) a3x27x68 a3x27x69 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x140 : Saved (jobVal (xa3 28 140)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x141 : Saved (jobVal (xa3 28 141)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x70 := stitch (xa3 27 70) a3x28x140 a3x28x141 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x142 : Saved (jobVal (xa3 28 142)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x143 : Saved (jobVal (xa3 28 143)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x71 := stitch (xa3 27 71) a3x28x142 a3x28x143 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x35 := stitch (xa3 26 35) a3x27x70 a3x27x71 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x25x17 := stitch (xa3 25 17) a3x26x34 a3x26x35 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x24x8 := stitch (xa3 24 8) a3x25x16 a3x25x17 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x144 : Saved (jobVal (xa3 28 144)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x145 : Saved (jobVal (xa3 28 145)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x72 := stitch (xa3 27 72) a3x28x144 a3x28x145 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x146 : Saved (jobVal (xa3 28 146)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x147 : Saved (jobVal (xa3 28 147)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x73 := stitch (xa3 27 73) a3x28x146 a3x28x147 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x36 := stitch (xa3 26 36) a3x27x72 a3x27x73 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x148 : Saved (jobVal (xa3 28 148)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x149 : Saved (jobVal (xa3 28 149)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x74 := stitch (xa3 27 74) a3x28x148 a3x28x149 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x150 : Saved (jobVal (xa3 28 150)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x151 : Saved (jobVal (xa3 28 151)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x75 := stitch (xa3 27 75) a3x28x150 a3x28x151 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x37 := stitch (xa3 26 37) a3x27x74 a3x27x75 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x25x18 := stitch (xa3 25 18) a3x26x36 a3x26x37 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x152 : Saved (jobVal (xa3 28 152)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x153 : Saved (jobVal (xa3 28 153)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x76 := stitch (xa3 27 76) a3x28x152 a3x28x153 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x154 : Saved (jobVal (xa3 28 154)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x155 : Saved (jobVal (xa3 28 155)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x77 := stitch (xa3 27 77) a3x28x154 a3x28x155 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x38 := stitch (xa3 26 38) a3x27x76 a3x27x77 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x156 : Saved (jobVal (xa3 28 156)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x157 : Saved (jobVal (xa3 28 157)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x78 := stitch (xa3 27 78) a3x28x156 a3x28x157 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x158 : Saved (jobVal (xa3 28 158)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x159 : Saved (jobVal (xa3 28 159)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x79 := stitch (xa3 27 79) a3x28x158 a3x28x159 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x39 := stitch (xa3 26 39) a3x27x78 a3x27x79 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x25x19 := stitch (xa3 25 19) a3x26x38 a3x26x39 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x24x9 := stitch (xa3 24 9) a3x25x18 a3x25x19 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x23x4 := stitch (xa3 23 4) a3x24x8 a3x24x9 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x160 : Saved (jobVal (xa3 28 160)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x161 : Saved (jobVal (xa3 28 161)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x80 := stitch (xa3 27 80) a3x28x160 a3x28x161 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x162 : Saved (jobVal (xa3 28 162)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x163 : Saved (jobVal (xa3 28 163)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x81 := stitch (xa3 27 81) a3x28x162 a3x28x163 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x40 := stitch (xa3 26 40) a3x27x80 a3x27x81 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x164 : Saved (jobVal (xa3 28 164)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x165 : Saved (jobVal (xa3 28 165)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x82 := stitch (xa3 27 82) a3x28x164 a3x28x165 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x166 : Saved (jobVal (xa3 28 166)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x167 : Saved (jobVal (xa3 28 167)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x83 := stitch (xa3 27 83) a3x28x166 a3x28x167 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x41 := stitch (xa3 26 41) a3x27x82 a3x27x83 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x25x20 := stitch (xa3 25 20) a3x26x40 a3x26x41 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x168 : Saved (jobVal (xa3 28 168)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x169 : Saved (jobVal (xa3 28 169)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x84 := stitch (xa3 27 84) a3x28x168 a3x28x169 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x170 : Saved (jobVal (xa3 28 170)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x171 : Saved (jobVal (xa3 28 171)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x85 := stitch (xa3 27 85) a3x28x170 a3x28x171 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x42 := stitch (xa3 26 42) a3x27x84 a3x27x85 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x172 : Saved (jobVal (xa3 28 172)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x173 : Saved (jobVal (xa3 28 173)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x86 := stitch (xa3 27 86) a3x28x172 a3x28x173 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x174 : Saved (jobVal (xa3 28 174)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x175 : Saved (jobVal (xa3 28 175)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x87 := stitch (xa3 27 87) a3x28x174 a3x28x175 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x43 := stitch (xa3 26 43) a3x27x86 a3x27x87 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x25x21 := stitch (xa3 25 21) a3x26x42 a3x26x43 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x24x10 := stitch (xa3 24 10) a3x25x20 a3x25x21 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x176 : Saved (jobVal (xa3 28 176)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x177 : Saved (jobVal (xa3 28 177)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x88 := stitch (xa3 27 88) a3x28x176 a3x28x177 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x178 : Saved (jobVal (xa3 28 178)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x179 : Saved (jobVal (xa3 28 179)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x89 := stitch (xa3 27 89) a3x28x178 a3x28x179 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x44 := stitch (xa3 26 44) a3x27x88 a3x27x89 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x180 : Saved (jobVal (xa3 28 180)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x181 : Saved (jobVal (xa3 28 181)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x90 := stitch (xa3 27 90) a3x28x180 a3x28x181 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x182 : Saved (jobVal (xa3 28 182)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x183 : Saved (jobVal (xa3 28 183)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x91 := stitch (xa3 27 91) a3x28x182 a3x28x183 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x45 := stitch (xa3 26 45) a3x27x90 a3x27x91 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x25x22 := stitch (xa3 25 22) a3x26x44 a3x26x45 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x184 : Saved (jobVal (xa3 28 184)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x185 : Saved (jobVal (xa3 28 185)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x92 := stitch (xa3 27 92) a3x28x184 a3x28x185 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x186 : Saved (jobVal (xa3 28 186)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x187 : Saved (jobVal (xa3 28 187)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x93 := stitch (xa3 27 93) a3x28x186 a3x28x187 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x46 := stitch (xa3 26 46) a3x27x92 a3x27x93 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x188 : Saved (jobVal (xa3 28 188)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x189 : Saved (jobVal (xa3 28 189)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x94 := stitch (xa3 27 94) a3x28x188 a3x28x189 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x190 : Saved (jobVal (xa3 28 190)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x191 : Saved (jobVal (xa3 28 191)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x95 := stitch (xa3 27 95) a3x28x190 a3x28x191 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x47 := stitch (xa3 26 47) a3x27x94 a3x27x95 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x25x23 := stitch (xa3 25 23) a3x26x46 a3x26x47 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x24x11 := stitch (xa3 24 11) a3x25x22 a3x25x23 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x23x5 := stitch (xa3 23 5) a3x24x10 a3x24x11 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x22x2 := stitch (xa3 22 2) a3x23x4 a3x23x5 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x21x1 := unary (xa3 21 1) a3x22x2 (by rfl) ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x20x0 := stitch (xa3 20 0) a3x21x0 a3x21x1 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x19x0 := unary (xa3 19 0) a3x20x0 (by rfl) ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x512 : Saved (jobVal (xa3 28 512)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x513 : Saved (jobVal (xa3 28 513)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x256 := stitch (xa3 27 256) a3x28x512 a3x28x513 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x514 : Saved (jobVal (xa3 28 514)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x515 : Saved (jobVal (xa3 28 515)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x257 := stitch (xa3 27 257) a3x28x514 a3x28x515 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x128 := stitch (xa3 26 128) a3x27x256 a3x27x257 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x516 : Saved (jobVal (xa3 28 516)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x517 : Saved (jobVal (xa3 28 517)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x258 := stitch (xa3 27 258) a3x28x516 a3x28x517 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x518 : Saved (jobVal (xa3 28 518)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x519 : Saved (jobVal (xa3 28 519)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x259 := stitch (xa3 27 259) a3x28x518 a3x28x519 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x129 := stitch (xa3 26 129) a3x27x258 a3x27x259 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x25x64 := stitch (xa3 25 64) a3x26x128 a3x26x129 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x520 : Saved (jobVal (xa3 28 520)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x521 : Saved (jobVal (xa3 28 521)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x260 := stitch (xa3 27 260) a3x28x520 a3x28x521 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x522 : Saved (jobVal (xa3 28 522)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x523 : Saved (jobVal (xa3 28 523)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x261 := stitch (xa3 27 261) a3x28x522 a3x28x523 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x130 := stitch (xa3 26 130) a3x27x260 a3x27x261 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x524 : Saved (jobVal (xa3 28 524)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x525 : Saved (jobVal (xa3 28 525)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x262 := stitch (xa3 27 262) a3x28x524 a3x28x525 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x526 : Saved (jobVal (xa3 28 526)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x527 : Saved (jobVal (xa3 28 527)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x263 := stitch (xa3 27 263) a3x28x526 a3x28x527 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x131 := stitch (xa3 26 131) a3x27x262 a3x27x263 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x25x65 := stitch (xa3 25 65) a3x26x130 a3x26x131 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x24x32 := stitch (xa3 24 32) a3x25x64 a3x25x65 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x528 : Saved (jobVal (xa3 28 528)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x529 : Saved (jobVal (xa3 28 529)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x264 := stitch (xa3 27 264) a3x28x528 a3x28x529 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x530 : Saved (jobVal (xa3 28 530)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x531 : Saved (jobVal (xa3 28 531)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x265 := stitch (xa3 27 265) a3x28x530 a3x28x531 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x132 := stitch (xa3 26 132) a3x27x264 a3x27x265 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x532 : Saved (jobVal (xa3 28 532)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x533 : Saved (jobVal (xa3 28 533)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x266 := stitch (xa3 27 266) a3x28x532 a3x28x533 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x534 : Saved (jobVal (xa3 28 534)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x535 : Saved (jobVal (xa3 28 535)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x267 := stitch (xa3 27 267) a3x28x534 a3x28x535 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x133 := stitch (xa3 26 133) a3x27x266 a3x27x267 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x25x66 := stitch (xa3 25 66) a3x26x132 a3x26x133 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x536 : Saved (jobVal (xa3 28 536)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x537 : Saved (jobVal (xa3 28 537)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x268 := stitch (xa3 27 268) a3x28x536 a3x28x537 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x538 : Saved (jobVal (xa3 28 538)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x539 : Saved (jobVal (xa3 28 539)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x269 := stitch (xa3 27 269) a3x28x538 a3x28x539 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x134 := stitch (xa3 26 134) a3x27x268 a3x27x269 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x540 : Saved (jobVal (xa3 28 540)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x541 : Saved (jobVal (xa3 28 541)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x270 := stitch (xa3 27 270) a3x28x540 a3x28x541 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x542 : Saved (jobVal (xa3 28 542)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x543 : Saved (jobVal (xa3 28 543)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x271 := stitch (xa3 27 271) a3x28x542 a3x28x543 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x135 := stitch (xa3 26 135) a3x27x270 a3x27x271 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x25x67 := stitch (xa3 25 67) a3x26x134 a3x26x135 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x24x33 := stitch (xa3 24 33) a3x25x66 a3x25x67 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x23x16 := stitch (xa3 23 16) a3x24x32 a3x24x33 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x544 : Saved (jobVal (xa3 28 544)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x545 : Saved (jobVal (xa3 28 545)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x272 := stitch (xa3 27 272) a3x28x544 a3x28x545 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x546 : Saved (jobVal (xa3 28 546)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x547 : Saved (jobVal (xa3 28 547)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x273 := stitch (xa3 27 273) a3x28x546 a3x28x547 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x136 := stitch (xa3 26 136) a3x27x272 a3x27x273 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x548 : Saved (jobVal (xa3 28 548)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x549 : Saved (jobVal (xa3 28 549)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x274 := stitch (xa3 27 274) a3x28x548 a3x28x549 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x550 : Saved (jobVal (xa3 28 550)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x551 : Saved (jobVal (xa3 28 551)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x275 := stitch (xa3 27 275) a3x28x550 a3x28x551 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x137 := stitch (xa3 26 137) a3x27x274 a3x27x275 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x25x68 := stitch (xa3 25 68) a3x26x136 a3x26x137 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x552 : Saved (jobVal (xa3 28 552)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x553 : Saved (jobVal (xa3 28 553)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x276 := stitch (xa3 27 276) a3x28x552 a3x28x553 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x554 : Saved (jobVal (xa3 28 554)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x555 : Saved (jobVal (xa3 28 555)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x277 := stitch (xa3 27 277) a3x28x554 a3x28x555 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x138 := stitch (xa3 26 138) a3x27x276 a3x27x277 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x556 : Saved (jobVal (xa3 28 556)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x557 : Saved (jobVal (xa3 28 557)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x278 := stitch (xa3 27 278) a3x28x556 a3x28x557 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x558 : Saved (jobVal (xa3 28 558)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x559 : Saved (jobVal (xa3 28 559)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x279 := stitch (xa3 27 279) a3x28x558 a3x28x559 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x139 := stitch (xa3 26 139) a3x27x278 a3x27x279 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x25x69 := stitch (xa3 25 69) a3x26x138 a3x26x139 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x24x34 := stitch (xa3 24 34) a3x25x68 a3x25x69 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x560 : Saved (jobVal (xa3 28 560)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x561 : Saved (jobVal (xa3 28 561)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x280 := stitch (xa3 27 280) a3x28x560 a3x28x561 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x562 : Saved (jobVal (xa3 28 562)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x563 : Saved (jobVal (xa3 28 563)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x281 := stitch (xa3 27 281) a3x28x562 a3x28x563 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x140 := stitch (xa3 26 140) a3x27x280 a3x27x281 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x564 : Saved (jobVal (xa3 28 564)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x565 : Saved (jobVal (xa3 28 565)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x282 := stitch (xa3 27 282) a3x28x564 a3x28x565 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x566 : Saved (jobVal (xa3 28 566)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x567 : Saved (jobVal (xa3 28 567)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x283 := stitch (xa3 27 283) a3x28x566 a3x28x567 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x141 := stitch (xa3 26 141) a3x27x282 a3x27x283 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x25x70 := stitch (xa3 25 70) a3x26x140 a3x26x141 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x568 : Saved (jobVal (xa3 28 568)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x569 : Saved (jobVal (xa3 28 569)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x284 := stitch (xa3 27 284) a3x28x568 a3x28x569 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x570 : Saved (jobVal (xa3 28 570)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x571 : Saved (jobVal (xa3 28 571)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x285 := stitch (xa3 27 285) a3x28x570 a3x28x571 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x142 := stitch (xa3 26 142) a3x27x284 a3x27x285 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x572 : Saved (jobVal (xa3 28 572)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x573 : Saved (jobVal (xa3 28 573)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x286 := stitch (xa3 27 286) a3x28x572 a3x28x573 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x574 : Saved (jobVal (xa3 28 574)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x575 : Saved (jobVal (xa3 28 575)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x287 := stitch (xa3 27 287) a3x28x574 a3x28x575 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x143 := stitch (xa3 26 143) a3x27x286 a3x27x287 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x25x71 := stitch (xa3 25 71) a3x26x142 a3x26x143 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x24x35 := stitch (xa3 24 35) a3x25x70 a3x25x71 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x23x17 := stitch (xa3 23 17) a3x24x34 a3x24x35 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x22x8 := stitch (xa3 22 8) a3x23x16 a3x23x17 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x21x4 := unary (xa3 21 4) a3x22x8 (by rfl) ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x640 : Saved (jobVal (xa3 28 640)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x641 : Saved (jobVal (xa3 28 641)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x320 := stitch (xa3 27 320) a3x28x640 a3x28x641 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x642 : Saved (jobVal (xa3 28 642)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x643 : Saved (jobVal (xa3 28 643)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x321 := stitch (xa3 27 321) a3x28x642 a3x28x643 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x160 := stitch (xa3 26 160) a3x27x320 a3x27x321 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x644 : Saved (jobVal (xa3 28 644)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x645 : Saved (jobVal (xa3 28 645)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x322 := stitch (xa3 27 322) a3x28x644 a3x28x645 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x646 : Saved (jobVal (xa3 28 646)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x647 : Saved (jobVal (xa3 28 647)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x323 := stitch (xa3 27 323) a3x28x646 a3x28x647 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x161 := stitch (xa3 26 161) a3x27x322 a3x27x323 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x25x80 := stitch (xa3 25 80) a3x26x160 a3x26x161 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x648 : Saved (jobVal (xa3 28 648)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x649 : Saved (jobVal (xa3 28 649)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x324 := stitch (xa3 27 324) a3x28x648 a3x28x649 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x650 : Saved (jobVal (xa3 28 650)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x651 : Saved (jobVal (xa3 28 651)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x325 := stitch (xa3 27 325) a3x28x650 a3x28x651 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x162 := stitch (xa3 26 162) a3x27x324 a3x27x325 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x652 : Saved (jobVal (xa3 28 652)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x653 : Saved (jobVal (xa3 28 653)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x326 := stitch (xa3 27 326) a3x28x652 a3x28x653 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x654 : Saved (jobVal (xa3 28 654)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x655 : Saved (jobVal (xa3 28 655)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x327 := stitch (xa3 27 327) a3x28x654 a3x28x655 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x163 := stitch (xa3 26 163) a3x27x326 a3x27x327 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x25x81 := stitch (xa3 25 81) a3x26x162 a3x26x163 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x24x40 := stitch (xa3 24 40) a3x25x80 a3x25x81 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x656 : Saved (jobVal (xa3 28 656)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x657 : Saved (jobVal (xa3 28 657)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x328 := stitch (xa3 27 328) a3x28x656 a3x28x657 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x658 : Saved (jobVal (xa3 28 658)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x659 : Saved (jobVal (xa3 28 659)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x329 := stitch (xa3 27 329) a3x28x658 a3x28x659 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x164 := stitch (xa3 26 164) a3x27x328 a3x27x329 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x660 : Saved (jobVal (xa3 28 660)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x661 : Saved (jobVal (xa3 28 661)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x330 := stitch (xa3 27 330) a3x28x660 a3x28x661 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x662 : Saved (jobVal (xa3 28 662)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x663 : Saved (jobVal (xa3 28 663)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x331 := stitch (xa3 27 331) a3x28x662 a3x28x663 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x165 := stitch (xa3 26 165) a3x27x330 a3x27x331 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x25x82 := stitch (xa3 25 82) a3x26x164 a3x26x165 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x664 : Saved (jobVal (xa3 28 664)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x665 : Saved (jobVal (xa3 28 665)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x332 := stitch (xa3 27 332) a3x28x664 a3x28x665 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x666 : Saved (jobVal (xa3 28 666)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x667 : Saved (jobVal (xa3 28 667)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x333 := stitch (xa3 27 333) a3x28x666 a3x28x667 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x166 := stitch (xa3 26 166) a3x27x332 a3x27x333 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x668 : Saved (jobVal (xa3 28 668)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x669 : Saved (jobVal (xa3 28 669)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x334 := stitch (xa3 27 334) a3x28x668 a3x28x669 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x670 : Saved (jobVal (xa3 28 670)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x671 : Saved (jobVal (xa3 28 671)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x335 := stitch (xa3 27 335) a3x28x670 a3x28x671 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x167 := stitch (xa3 26 167) a3x27x334 a3x27x335 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x25x83 := stitch (xa3 25 83) a3x26x166 a3x26x167 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x24x41 := stitch (xa3 24 41) a3x25x82 a3x25x83 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x23x20 := stitch (xa3 23 20) a3x24x40 a3x24x41 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x672 : Saved (jobVal (xa3 28 672)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x673 : Saved (jobVal (xa3 28 673)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x336 := stitch (xa3 27 336) a3x28x672 a3x28x673 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x674 : Saved (jobVal (xa3 28 674)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x675 : Saved (jobVal (xa3 28 675)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x337 := stitch (xa3 27 337) a3x28x674 a3x28x675 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x168 := stitch (xa3 26 168) a3x27x336 a3x27x337 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x676 : Saved (jobVal (xa3 28 676)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x677 : Saved (jobVal (xa3 28 677)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x338 := stitch (xa3 27 338) a3x28x676 a3x28x677 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x678 : Saved (jobVal (xa3 28 678)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x679 : Saved (jobVal (xa3 28 679)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x339 := stitch (xa3 27 339) a3x28x678 a3x28x679 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x169 := stitch (xa3 26 169) a3x27x338 a3x27x339 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x25x84 := stitch (xa3 25 84) a3x26x168 a3x26x169 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x680 : Saved (jobVal (xa3 28 680)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x681 : Saved (jobVal (xa3 28 681)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x340 := stitch (xa3 27 340) a3x28x680 a3x28x681 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x682 : Saved (jobVal (xa3 28 682)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x683 : Saved (jobVal (xa3 28 683)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x341 := stitch (xa3 27 341) a3x28x682 a3x28x683 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x170 := stitch (xa3 26 170) a3x27x340 a3x27x341 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x684 : Saved (jobVal (xa3 28 684)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x685 : Saved (jobVal (xa3 28 685)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x342 := stitch (xa3 27 342) a3x28x684 a3x28x685 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x686 : Saved (jobVal (xa3 28 686)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x687 : Saved (jobVal (xa3 28 687)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x343 := stitch (xa3 27 343) a3x28x686 a3x28x687 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x171 := stitch (xa3 26 171) a3x27x342 a3x27x343 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x25x85 := stitch (xa3 25 85) a3x26x170 a3x26x171 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x24x42 := stitch (xa3 24 42) a3x25x84 a3x25x85 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x688 : Saved (jobVal (xa3 28 688)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x689 : Saved (jobVal (xa3 28 689)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x344 := stitch (xa3 27 344) a3x28x688 a3x28x689 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x690 : Saved (jobVal (xa3 28 690)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x691 : Saved (jobVal (xa3 28 691)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x345 := stitch (xa3 27 345) a3x28x690 a3x28x691 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x172 := stitch (xa3 26 172) a3x27x344 a3x27x345 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x692 : Saved (jobVal (xa3 28 692)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x693 : Saved (jobVal (xa3 28 693)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x346 := stitch (xa3 27 346) a3x28x692 a3x28x693 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x694 : Saved (jobVal (xa3 28 694)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x695 : Saved (jobVal (xa3 28 695)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x347 := stitch (xa3 27 347) a3x28x694 a3x28x695 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x173 := stitch (xa3 26 173) a3x27x346 a3x27x347 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x25x86 := stitch (xa3 25 86) a3x26x172 a3x26x173 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x696 : Saved (jobVal (xa3 28 696)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x697 : Saved (jobVal (xa3 28 697)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x348 := stitch (xa3 27 348) a3x28x696 a3x28x697 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x698 : Saved (jobVal (xa3 28 698)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x699 : Saved (jobVal (xa3 28 699)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x349 := stitch (xa3 27 349) a3x28x698 a3x28x699 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x174 := stitch (xa3 26 174) a3x27x348 a3x27x349 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x700 : Saved (jobVal (xa3 28 700)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x701 : Saved (jobVal (xa3 28 701)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x350 := stitch (xa3 27 350) a3x28x700 a3x28x701 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x702 : Saved (jobVal (xa3 28 702)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x703 : Saved (jobVal (xa3 28 703)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x351 := stitch (xa3 27 351) a3x28x702 a3x28x703 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x175 := stitch (xa3 26 175) a3x27x350 a3x27x351 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x25x87 := stitch (xa3 25 87) a3x26x174 a3x26x175 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x24x43 := stitch (xa3 24 43) a3x25x86 a3x25x87 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x23x21 := stitch (xa3 23 21) a3x24x42 a3x24x43 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x22x10 := stitch (xa3 22 10) a3x23x20 a3x23x21 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x21x5 := unary (xa3 21 5) a3x22x10 (by rfl) ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x20x2 := stitch (xa3 20 2) a3x21x4 a3x21x5 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x19x1 := unary (xa3 19 1) a3x20x2 (by rfl) ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x18x0 := stitch (xa3 18 0) a3x19x0 a3x19x1 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x17x0 := unary (xa3 17 0) a3x18x0 (by rfl) ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x16x0 := unary (xa3 16 0) a3x17x0 (by rfl) ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x15x0 := unary (xa3 15 0) a3x16x0 (by rfl) ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8192 : Saved (jobVal (xa3 28 8192)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8193 : Saved (jobVal (xa3 28 8193)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4096 := stitch (xa3 27 4096) a3x28x8192 a3x28x8193 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8194 : Saved (jobVal (xa3 28 8194)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8195 : Saved (jobVal (xa3 28 8195)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4097 := stitch (xa3 27 4097) a3x28x8194 a3x28x8195 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x2048 := stitch (xa3 26 2048) a3x27x4096 a3x27x4097 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8196 : Saved (jobVal (xa3 28 8196)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8197 : Saved (jobVal (xa3 28 8197)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4098 := stitch (xa3 27 4098) a3x28x8196 a3x28x8197 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8198 : Saved (jobVal (xa3 28 8198)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8199 : Saved (jobVal (xa3 28 8199)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4099 := stitch (xa3 27 4099) a3x28x8198 a3x28x8199 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x2049 := stitch (xa3 26 2049) a3x27x4098 a3x27x4099 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x25x1024 := stitch (xa3 25 1024) a3x26x2048 a3x26x2049 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8200 : Saved (jobVal (xa3 28 8200)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8201 : Saved (jobVal (xa3 28 8201)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4100 := stitch (xa3 27 4100) a3x28x8200 a3x28x8201 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8202 : Saved (jobVal (xa3 28 8202)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8203 : Saved (jobVal (xa3 28 8203)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4101 := stitch (xa3 27 4101) a3x28x8202 a3x28x8203 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x2050 := stitch (xa3 26 2050) a3x27x4100 a3x27x4101 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8204 : Saved (jobVal (xa3 28 8204)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8205 : Saved (jobVal (xa3 28 8205)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4102 := stitch (xa3 27 4102) a3x28x8204 a3x28x8205 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8206 : Saved (jobVal (xa3 28 8206)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8207 : Saved (jobVal (xa3 28 8207)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4103 := stitch (xa3 27 4103) a3x28x8206 a3x28x8207 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x2051 := stitch (xa3 26 2051) a3x27x4102 a3x27x4103 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x25x1025 := stitch (xa3 25 1025) a3x26x2050 a3x26x2051 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x24x512 := stitch (xa3 24 512) a3x25x1024 a3x25x1025 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8208 : Saved (jobVal (xa3 28 8208)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8209 : Saved (jobVal (xa3 28 8209)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4104 := stitch (xa3 27 4104) a3x28x8208 a3x28x8209 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8210 : Saved (jobVal (xa3 28 8210)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8211 : Saved (jobVal (xa3 28 8211)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4105 := stitch (xa3 27 4105) a3x28x8210 a3x28x8211 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x2052 := stitch (xa3 26 2052) a3x27x4104 a3x27x4105 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8212 : Saved (jobVal (xa3 28 8212)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8213 : Saved (jobVal (xa3 28 8213)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4106 := stitch (xa3 27 4106) a3x28x8212 a3x28x8213 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8214 : Saved (jobVal (xa3 28 8214)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8215 : Saved (jobVal (xa3 28 8215)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4107 := stitch (xa3 27 4107) a3x28x8214 a3x28x8215 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x2053 := stitch (xa3 26 2053) a3x27x4106 a3x27x4107 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x25x1026 := stitch (xa3 25 1026) a3x26x2052 a3x26x2053 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8216 : Saved (jobVal (xa3 28 8216)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8217 : Saved (jobVal (xa3 28 8217)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4108 := stitch (xa3 27 4108) a3x28x8216 a3x28x8217 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8218 : Saved (jobVal (xa3 28 8218)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8219 : Saved (jobVal (xa3 28 8219)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4109 := stitch (xa3 27 4109) a3x28x8218 a3x28x8219 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x2054 := stitch (xa3 26 2054) a3x27x4108 a3x27x4109 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8220 : Saved (jobVal (xa3 28 8220)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8221 : Saved (jobVal (xa3 28 8221)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4110 := stitch (xa3 27 4110) a3x28x8220 a3x28x8221 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8222 : Saved (jobVal (xa3 28 8222)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8223 : Saved (jobVal (xa3 28 8223)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4111 := stitch (xa3 27 4111) a3x28x8222 a3x28x8223 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x2055 := stitch (xa3 26 2055) a3x27x4110 a3x27x4111 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x25x1027 := stitch (xa3 25 1027) a3x26x2054 a3x26x2055 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x24x513 := stitch (xa3 24 513) a3x25x1026 a3x25x1027 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x23x256 := stitch (xa3 23 256) a3x24x512 a3x24x513 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8224 : Saved (jobVal (xa3 28 8224)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8225 : Saved (jobVal (xa3 28 8225)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4112 := stitch (xa3 27 4112) a3x28x8224 a3x28x8225 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8226 : Saved (jobVal (xa3 28 8226)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8227 : Saved (jobVal (xa3 28 8227)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4113 := stitch (xa3 27 4113) a3x28x8226 a3x28x8227 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x2056 := stitch (xa3 26 2056) a3x27x4112 a3x27x4113 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8228 : Saved (jobVal (xa3 28 8228)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8229 : Saved (jobVal (xa3 28 8229)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4114 := stitch (xa3 27 4114) a3x28x8228 a3x28x8229 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8230 : Saved (jobVal (xa3 28 8230)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8231 : Saved (jobVal (xa3 28 8231)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4115 := stitch (xa3 27 4115) a3x28x8230 a3x28x8231 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x2057 := stitch (xa3 26 2057) a3x27x4114 a3x27x4115 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x25x1028 := stitch (xa3 25 1028) a3x26x2056 a3x26x2057 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8232 : Saved (jobVal (xa3 28 8232)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8233 : Saved (jobVal (xa3 28 8233)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4116 := stitch (xa3 27 4116) a3x28x8232 a3x28x8233 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8234 : Saved (jobVal (xa3 28 8234)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8235 : Saved (jobVal (xa3 28 8235)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4117 := stitch (xa3 27 4117) a3x28x8234 a3x28x8235 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x2058 := stitch (xa3 26 2058) a3x27x4116 a3x27x4117 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8236 : Saved (jobVal (xa3 28 8236)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8237 : Saved (jobVal (xa3 28 8237)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4118 := stitch (xa3 27 4118) a3x28x8236 a3x28x8237 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8238 : Saved (jobVal (xa3 28 8238)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8239 : Saved (jobVal (xa3 28 8239)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4119 := stitch (xa3 27 4119) a3x28x8238 a3x28x8239 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x2059 := stitch (xa3 26 2059) a3x27x4118 a3x27x4119 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x25x1029 := stitch (xa3 25 1029) a3x26x2058 a3x26x2059 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x24x514 := stitch (xa3 24 514) a3x25x1028 a3x25x1029 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8240 : Saved (jobVal (xa3 28 8240)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8241 : Saved (jobVal (xa3 28 8241)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4120 := stitch (xa3 27 4120) a3x28x8240 a3x28x8241 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8242 : Saved (jobVal (xa3 28 8242)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8243 : Saved (jobVal (xa3 28 8243)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4121 := stitch (xa3 27 4121) a3x28x8242 a3x28x8243 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x2060 := stitch (xa3 26 2060) a3x27x4120 a3x27x4121 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8244 : Saved (jobVal (xa3 28 8244)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8245 : Saved (jobVal (xa3 28 8245)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4122 := stitch (xa3 27 4122) a3x28x8244 a3x28x8245 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8246 : Saved (jobVal (xa3 28 8246)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8247 : Saved (jobVal (xa3 28 8247)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4123 := stitch (xa3 27 4123) a3x28x8246 a3x28x8247 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x2061 := stitch (xa3 26 2061) a3x27x4122 a3x27x4123 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x25x1030 := stitch (xa3 25 1030) a3x26x2060 a3x26x2061 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8248 : Saved (jobVal (xa3 28 8248)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8249 : Saved (jobVal (xa3 28 8249)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4124 := stitch (xa3 27 4124) a3x28x8248 a3x28x8249 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8250 : Saved (jobVal (xa3 28 8250)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8251 : Saved (jobVal (xa3 28 8251)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4125 := stitch (xa3 27 4125) a3x28x8250 a3x28x8251 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x2062 := stitch (xa3 26 2062) a3x27x4124 a3x27x4125 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8252 : Saved (jobVal (xa3 28 8252)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8253 : Saved (jobVal (xa3 28 8253)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4126 := stitch (xa3 27 4126) a3x28x8252 a3x28x8253 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8254 : Saved (jobVal (xa3 28 8254)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8255 : Saved (jobVal (xa3 28 8255)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4127 := stitch (xa3 27 4127) a3x28x8254 a3x28x8255 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x2063 := stitch (xa3 26 2063) a3x27x4126 a3x27x4127 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x25x1031 := stitch (xa3 25 1031) a3x26x2062 a3x26x2063 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x24x515 := stitch (xa3 24 515) a3x25x1030 a3x25x1031 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x23x257 := stitch (xa3 23 257) a3x24x514 a3x24x515 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x22x128 := stitch (xa3 22 128) a3x23x256 a3x23x257 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x21x64 := unary (xa3 21 64) a3x22x128 (by rfl) ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8320 : Saved (jobVal (xa3 28 8320)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8321 : Saved (jobVal (xa3 28 8321)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4160 := stitch (xa3 27 4160) a3x28x8320 a3x28x8321 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8322 : Saved (jobVal (xa3 28 8322)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8323 : Saved (jobVal (xa3 28 8323)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4161 := stitch (xa3 27 4161) a3x28x8322 a3x28x8323 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x2080 := stitch (xa3 26 2080) a3x27x4160 a3x27x4161 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8324 : Saved (jobVal (xa3 28 8324)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8325 : Saved (jobVal (xa3 28 8325)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4162 := stitch (xa3 27 4162) a3x28x8324 a3x28x8325 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8326 : Saved (jobVal (xa3 28 8326)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8327 : Saved (jobVal (xa3 28 8327)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4163 := stitch (xa3 27 4163) a3x28x8326 a3x28x8327 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x2081 := stitch (xa3 26 2081) a3x27x4162 a3x27x4163 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x25x1040 := stitch (xa3 25 1040) a3x26x2080 a3x26x2081 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8328 : Saved (jobVal (xa3 28 8328)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8329 : Saved (jobVal (xa3 28 8329)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4164 := stitch (xa3 27 4164) a3x28x8328 a3x28x8329 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8330 : Saved (jobVal (xa3 28 8330)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8331 : Saved (jobVal (xa3 28 8331)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4165 := stitch (xa3 27 4165) a3x28x8330 a3x28x8331 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x2082 := stitch (xa3 26 2082) a3x27x4164 a3x27x4165 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8332 : Saved (jobVal (xa3 28 8332)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8333 : Saved (jobVal (xa3 28 8333)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4166 := stitch (xa3 27 4166) a3x28x8332 a3x28x8333 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8334 : Saved (jobVal (xa3 28 8334)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8335 : Saved (jobVal (xa3 28 8335)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4167 := stitch (xa3 27 4167) a3x28x8334 a3x28x8335 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x2083 := stitch (xa3 26 2083) a3x27x4166 a3x27x4167 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x25x1041 := stitch (xa3 25 1041) a3x26x2082 a3x26x2083 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x24x520 := stitch (xa3 24 520) a3x25x1040 a3x25x1041 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8336 : Saved (jobVal (xa3 28 8336)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8337 : Saved (jobVal (xa3 28 8337)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4168 := stitch (xa3 27 4168) a3x28x8336 a3x28x8337 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8338 : Saved (jobVal (xa3 28 8338)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8339 : Saved (jobVal (xa3 28 8339)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4169 := stitch (xa3 27 4169) a3x28x8338 a3x28x8339 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x2084 := stitch (xa3 26 2084) a3x27x4168 a3x27x4169 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8340 : Saved (jobVal (xa3 28 8340)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8341 : Saved (jobVal (xa3 28 8341)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4170 := stitch (xa3 27 4170) a3x28x8340 a3x28x8341 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8342 : Saved (jobVal (xa3 28 8342)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8343 : Saved (jobVal (xa3 28 8343)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4171 := stitch (xa3 27 4171) a3x28x8342 a3x28x8343 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x2085 := stitch (xa3 26 2085) a3x27x4170 a3x27x4171 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x25x1042 := stitch (xa3 25 1042) a3x26x2084 a3x26x2085 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8344 : Saved (jobVal (xa3 28 8344)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8345 : Saved (jobVal (xa3 28 8345)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4172 := stitch (xa3 27 4172) a3x28x8344 a3x28x8345 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8346 : Saved (jobVal (xa3 28 8346)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8347 : Saved (jobVal (xa3 28 8347)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4173 := stitch (xa3 27 4173) a3x28x8346 a3x28x8347 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x2086 := stitch (xa3 26 2086) a3x27x4172 a3x27x4173 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8348 : Saved (jobVal (xa3 28 8348)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8349 : Saved (jobVal (xa3 28 8349)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4174 := stitch (xa3 27 4174) a3x28x8348 a3x28x8349 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8350 : Saved (jobVal (xa3 28 8350)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8351 : Saved (jobVal (xa3 28 8351)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4175 := stitch (xa3 27 4175) a3x28x8350 a3x28x8351 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x2087 := stitch (xa3 26 2087) a3x27x4174 a3x27x4175 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x25x1043 := stitch (xa3 25 1043) a3x26x2086 a3x26x2087 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x24x521 := stitch (xa3 24 521) a3x25x1042 a3x25x1043 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x23x260 := stitch (xa3 23 260) a3x24x520 a3x24x521 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8352 : Saved (jobVal (xa3 28 8352)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8353 : Saved (jobVal (xa3 28 8353)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4176 := stitch (xa3 27 4176) a3x28x8352 a3x28x8353 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8354 : Saved (jobVal (xa3 28 8354)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8355 : Saved (jobVal (xa3 28 8355)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4177 := stitch (xa3 27 4177) a3x28x8354 a3x28x8355 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x2088 := stitch (xa3 26 2088) a3x27x4176 a3x27x4177 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8356 : Saved (jobVal (xa3 28 8356)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8357 : Saved (jobVal (xa3 28 8357)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4178 := stitch (xa3 27 4178) a3x28x8356 a3x28x8357 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8358 : Saved (jobVal (xa3 28 8358)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8359 : Saved (jobVal (xa3 28 8359)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4179 := stitch (xa3 27 4179) a3x28x8358 a3x28x8359 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x2089 := stitch (xa3 26 2089) a3x27x4178 a3x27x4179 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x25x1044 := stitch (xa3 25 1044) a3x26x2088 a3x26x2089 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8360 : Saved (jobVal (xa3 28 8360)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8361 : Saved (jobVal (xa3 28 8361)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4180 := stitch (xa3 27 4180) a3x28x8360 a3x28x8361 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8362 : Saved (jobVal (xa3 28 8362)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8363 : Saved (jobVal (xa3 28 8363)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4181 := stitch (xa3 27 4181) a3x28x8362 a3x28x8363 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x2090 := stitch (xa3 26 2090) a3x27x4180 a3x27x4181 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8364 : Saved (jobVal (xa3 28 8364)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8365 : Saved (jobVal (xa3 28 8365)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4182 := stitch (xa3 27 4182) a3x28x8364 a3x28x8365 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8366 : Saved (jobVal (xa3 28 8366)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8367 : Saved (jobVal (xa3 28 8367)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4183 := stitch (xa3 27 4183) a3x28x8366 a3x28x8367 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x2091 := stitch (xa3 26 2091) a3x27x4182 a3x27x4183 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x25x1045 := stitch (xa3 25 1045) a3x26x2090 a3x26x2091 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x24x522 := stitch (xa3 24 522) a3x25x1044 a3x25x1045 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8368 : Saved (jobVal (xa3 28 8368)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8369 : Saved (jobVal (xa3 28 8369)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4184 := stitch (xa3 27 4184) a3x28x8368 a3x28x8369 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8370 : Saved (jobVal (xa3 28 8370)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8371 : Saved (jobVal (xa3 28 8371)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4185 := stitch (xa3 27 4185) a3x28x8370 a3x28x8371 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x2092 := stitch (xa3 26 2092) a3x27x4184 a3x27x4185 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8372 : Saved (jobVal (xa3 28 8372)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8373 : Saved (jobVal (xa3 28 8373)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4186 := stitch (xa3 27 4186) a3x28x8372 a3x28x8373 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8374 : Saved (jobVal (xa3 28 8374)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8375 : Saved (jobVal (xa3 28 8375)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4187 := stitch (xa3 27 4187) a3x28x8374 a3x28x8375 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x2093 := stitch (xa3 26 2093) a3x27x4186 a3x27x4187 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x25x1046 := stitch (xa3 25 1046) a3x26x2092 a3x26x2093 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8376 : Saved (jobVal (xa3 28 8376)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8377 : Saved (jobVal (xa3 28 8377)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4188 := stitch (xa3 27 4188) a3x28x8376 a3x28x8377 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8378 : Saved (jobVal (xa3 28 8378)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8379 : Saved (jobVal (xa3 28 8379)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4189 := stitch (xa3 27 4189) a3x28x8378 a3x28x8379 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x2094 := stitch (xa3 26 2094) a3x27x4188 a3x27x4189 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8380 : Saved (jobVal (xa3 28 8380)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8381 : Saved (jobVal (xa3 28 8381)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4190 := stitch (xa3 27 4190) a3x28x8380 a3x28x8381 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8382 : Saved (jobVal (xa3 28 8382)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8383 : Saved (jobVal (xa3 28 8383)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4191 := stitch (xa3 27 4191) a3x28x8382 a3x28x8383 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x2095 := stitch (xa3 26 2095) a3x27x4190 a3x27x4191 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x25x1047 := stitch (xa3 25 1047) a3x26x2094 a3x26x2095 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x24x523 := stitch (xa3 24 523) a3x25x1046 a3x25x1047 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x23x261 := stitch (xa3 23 261) a3x24x522 a3x24x523 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x22x130 := stitch (xa3 22 130) a3x23x260 a3x23x261 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x21x65 := unary (xa3 21 65) a3x22x130 (by rfl) ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x20x32 := stitch (xa3 20 32) a3x21x64 a3x21x65 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x19x16 := unary (xa3 19 16) a3x20x32 (by rfl) ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8704 : Saved (jobVal (xa3 28 8704)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8705 : Saved (jobVal (xa3 28 8705)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4352 := stitch (xa3 27 4352) a3x28x8704 a3x28x8705 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8706 : Saved (jobVal (xa3 28 8706)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8707 : Saved (jobVal (xa3 28 8707)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4353 := stitch (xa3 27 4353) a3x28x8706 a3x28x8707 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x2176 := stitch (xa3 26 2176) a3x27x4352 a3x27x4353 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8708 : Saved (jobVal (xa3 28 8708)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8709 : Saved (jobVal (xa3 28 8709)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4354 := stitch (xa3 27 4354) a3x28x8708 a3x28x8709 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8710 : Saved (jobVal (xa3 28 8710)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8711 : Saved (jobVal (xa3 28 8711)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4355 := stitch (xa3 27 4355) a3x28x8710 a3x28x8711 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x2177 := stitch (xa3 26 2177) a3x27x4354 a3x27x4355 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x25x1088 := stitch (xa3 25 1088) a3x26x2176 a3x26x2177 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8712 : Saved (jobVal (xa3 28 8712)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8713 : Saved (jobVal (xa3 28 8713)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4356 := stitch (xa3 27 4356) a3x28x8712 a3x28x8713 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8714 : Saved (jobVal (xa3 28 8714)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8715 : Saved (jobVal (xa3 28 8715)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4357 := stitch (xa3 27 4357) a3x28x8714 a3x28x8715 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x2178 := stitch (xa3 26 2178) a3x27x4356 a3x27x4357 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8716 : Saved (jobVal (xa3 28 8716)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8717 : Saved (jobVal (xa3 28 8717)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4358 := stitch (xa3 27 4358) a3x28x8716 a3x28x8717 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8718 : Saved (jobVal (xa3 28 8718)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8719 : Saved (jobVal (xa3 28 8719)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4359 := stitch (xa3 27 4359) a3x28x8718 a3x28x8719 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x2179 := stitch (xa3 26 2179) a3x27x4358 a3x27x4359 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x25x1089 := stitch (xa3 25 1089) a3x26x2178 a3x26x2179 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x24x544 := stitch (xa3 24 544) a3x25x1088 a3x25x1089 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8720 : Saved (jobVal (xa3 28 8720)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8721 : Saved (jobVal (xa3 28 8721)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4360 := stitch (xa3 27 4360) a3x28x8720 a3x28x8721 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8722 : Saved (jobVal (xa3 28 8722)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8723 : Saved (jobVal (xa3 28 8723)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4361 := stitch (xa3 27 4361) a3x28x8722 a3x28x8723 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x2180 := stitch (xa3 26 2180) a3x27x4360 a3x27x4361 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8724 : Saved (jobVal (xa3 28 8724)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8725 : Saved (jobVal (xa3 28 8725)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4362 := stitch (xa3 27 4362) a3x28x8724 a3x28x8725 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8726 : Saved (jobVal (xa3 28 8726)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8727 : Saved (jobVal (xa3 28 8727)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4363 := stitch (xa3 27 4363) a3x28x8726 a3x28x8727 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x2181 := stitch (xa3 26 2181) a3x27x4362 a3x27x4363 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x25x1090 := stitch (xa3 25 1090) a3x26x2180 a3x26x2181 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8728 : Saved (jobVal (xa3 28 8728)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8729 : Saved (jobVal (xa3 28 8729)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4364 := stitch (xa3 27 4364) a3x28x8728 a3x28x8729 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8730 : Saved (jobVal (xa3 28 8730)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8731 : Saved (jobVal (xa3 28 8731)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4365 := stitch (xa3 27 4365) a3x28x8730 a3x28x8731 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x2182 := stitch (xa3 26 2182) a3x27x4364 a3x27x4365 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8732 : Saved (jobVal (xa3 28 8732)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8733 : Saved (jobVal (xa3 28 8733)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4366 := stitch (xa3 27 4366) a3x28x8732 a3x28x8733 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8734 : Saved (jobVal (xa3 28 8734)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8735 : Saved (jobVal (xa3 28 8735)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4367 := stitch (xa3 27 4367) a3x28x8734 a3x28x8735 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x2183 := stitch (xa3 26 2183) a3x27x4366 a3x27x4367 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x25x1091 := stitch (xa3 25 1091) a3x26x2182 a3x26x2183 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x24x545 := stitch (xa3 24 545) a3x25x1090 a3x25x1091 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x23x272 := stitch (xa3 23 272) a3x24x544 a3x24x545 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8736 : Saved (jobVal (xa3 28 8736)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8737 : Saved (jobVal (xa3 28 8737)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4368 := stitch (xa3 27 4368) a3x28x8736 a3x28x8737 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8738 : Saved (jobVal (xa3 28 8738)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8739 : Saved (jobVal (xa3 28 8739)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4369 := stitch (xa3 27 4369) a3x28x8738 a3x28x8739 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x2184 := stitch (xa3 26 2184) a3x27x4368 a3x27x4369 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8740 : Saved (jobVal (xa3 28 8740)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8741 : Saved (jobVal (xa3 28 8741)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4370 := stitch (xa3 27 4370) a3x28x8740 a3x28x8741 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8742 : Saved (jobVal (xa3 28 8742)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8743 : Saved (jobVal (xa3 28 8743)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4371 := stitch (xa3 27 4371) a3x28x8742 a3x28x8743 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x2185 := stitch (xa3 26 2185) a3x27x4370 a3x27x4371 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x25x1092 := stitch (xa3 25 1092) a3x26x2184 a3x26x2185 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8744 : Saved (jobVal (xa3 28 8744)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8745 : Saved (jobVal (xa3 28 8745)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4372 := stitch (xa3 27 4372) a3x28x8744 a3x28x8745 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8746 : Saved (jobVal (xa3 28 8746)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8747 : Saved (jobVal (xa3 28 8747)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4373 := stitch (xa3 27 4373) a3x28x8746 a3x28x8747 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x2186 := stitch (xa3 26 2186) a3x27x4372 a3x27x4373 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8748 : Saved (jobVal (xa3 28 8748)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8749 : Saved (jobVal (xa3 28 8749)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4374 := stitch (xa3 27 4374) a3x28x8748 a3x28x8749 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8750 : Saved (jobVal (xa3 28 8750)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8751 : Saved (jobVal (xa3 28 8751)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4375 := stitch (xa3 27 4375) a3x28x8750 a3x28x8751 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x2187 := stitch (xa3 26 2187) a3x27x4374 a3x27x4375 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x25x1093 := stitch (xa3 25 1093) a3x26x2186 a3x26x2187 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x24x546 := stitch (xa3 24 546) a3x25x1092 a3x25x1093 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8752 : Saved (jobVal (xa3 28 8752)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8753 : Saved (jobVal (xa3 28 8753)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4376 := stitch (xa3 27 4376) a3x28x8752 a3x28x8753 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8754 : Saved (jobVal (xa3 28 8754)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8755 : Saved (jobVal (xa3 28 8755)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4377 := stitch (xa3 27 4377) a3x28x8754 a3x28x8755 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x2188 := stitch (xa3 26 2188) a3x27x4376 a3x27x4377 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8756 : Saved (jobVal (xa3 28 8756)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8757 : Saved (jobVal (xa3 28 8757)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4378 := stitch (xa3 27 4378) a3x28x8756 a3x28x8757 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8758 : Saved (jobVal (xa3 28 8758)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8759 : Saved (jobVal (xa3 28 8759)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4379 := stitch (xa3 27 4379) a3x28x8758 a3x28x8759 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x2189 := stitch (xa3 26 2189) a3x27x4378 a3x27x4379 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x25x1094 := stitch (xa3 25 1094) a3x26x2188 a3x26x2189 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8760 : Saved (jobVal (xa3 28 8760)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8761 : Saved (jobVal (xa3 28 8761)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4380 := stitch (xa3 27 4380) a3x28x8760 a3x28x8761 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8762 : Saved (jobVal (xa3 28 8762)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8763 : Saved (jobVal (xa3 28 8763)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4381 := stitch (xa3 27 4381) a3x28x8762 a3x28x8763 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x2190 := stitch (xa3 26 2190) a3x27x4380 a3x27x4381 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8764 : Saved (jobVal (xa3 28 8764)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8765 : Saved (jobVal (xa3 28 8765)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4382 := stitch (xa3 27 4382) a3x28x8764 a3x28x8765 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8766 : Saved (jobVal (xa3 28 8766)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8767 : Saved (jobVal (xa3 28 8767)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4383 := stitch (xa3 27 4383) a3x28x8766 a3x28x8767 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x2191 := stitch (xa3 26 2191) a3x27x4382 a3x27x4383 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x25x1095 := stitch (xa3 25 1095) a3x26x2190 a3x26x2191 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x24x547 := stitch (xa3 24 547) a3x25x1094 a3x25x1095 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x23x273 := stitch (xa3 23 273) a3x24x546 a3x24x547 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x22x136 := stitch (xa3 22 136) a3x23x272 a3x23x273 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x21x68 := unary (xa3 21 68) a3x22x136 (by rfl) ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8832 : Saved (jobVal (xa3 28 8832)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8833 : Saved (jobVal (xa3 28 8833)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4416 := stitch (xa3 27 4416) a3x28x8832 a3x28x8833 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8834 : Saved (jobVal (xa3 28 8834)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8835 : Saved (jobVal (xa3 28 8835)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4417 := stitch (xa3 27 4417) a3x28x8834 a3x28x8835 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x2208 := stitch (xa3 26 2208) a3x27x4416 a3x27x4417 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8836 : Saved (jobVal (xa3 28 8836)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8837 : Saved (jobVal (xa3 28 8837)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4418 := stitch (xa3 27 4418) a3x28x8836 a3x28x8837 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8838 : Saved (jobVal (xa3 28 8838)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8839 : Saved (jobVal (xa3 28 8839)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4419 := stitch (xa3 27 4419) a3x28x8838 a3x28x8839 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x2209 := stitch (xa3 26 2209) a3x27x4418 a3x27x4419 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x25x1104 := stitch (xa3 25 1104) a3x26x2208 a3x26x2209 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8840 : Saved (jobVal (xa3 28 8840)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8841 : Saved (jobVal (xa3 28 8841)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4420 := stitch (xa3 27 4420) a3x28x8840 a3x28x8841 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8842 : Saved (jobVal (xa3 28 8842)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8843 : Saved (jobVal (xa3 28 8843)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4421 := stitch (xa3 27 4421) a3x28x8842 a3x28x8843 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x2210 := stitch (xa3 26 2210) a3x27x4420 a3x27x4421 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8844 : Saved (jobVal (xa3 28 8844)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8845 : Saved (jobVal (xa3 28 8845)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4422 := stitch (xa3 27 4422) a3x28x8844 a3x28x8845 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8846 : Saved (jobVal (xa3 28 8846)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8847 : Saved (jobVal (xa3 28 8847)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4423 := stitch (xa3 27 4423) a3x28x8846 a3x28x8847 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x2211 := stitch (xa3 26 2211) a3x27x4422 a3x27x4423 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x25x1105 := stitch (xa3 25 1105) a3x26x2210 a3x26x2211 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x24x552 := stitch (xa3 24 552) a3x25x1104 a3x25x1105 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8848 : Saved (jobVal (xa3 28 8848)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8849 : Saved (jobVal (xa3 28 8849)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4424 := stitch (xa3 27 4424) a3x28x8848 a3x28x8849 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8850 : Saved (jobVal (xa3 28 8850)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8851 : Saved (jobVal (xa3 28 8851)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4425 := stitch (xa3 27 4425) a3x28x8850 a3x28x8851 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x2212 := stitch (xa3 26 2212) a3x27x4424 a3x27x4425 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8852 : Saved (jobVal (xa3 28 8852)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8853 : Saved (jobVal (xa3 28 8853)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4426 := stitch (xa3 27 4426) a3x28x8852 a3x28x8853 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8854 : Saved (jobVal (xa3 28 8854)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8855 : Saved (jobVal (xa3 28 8855)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4427 := stitch (xa3 27 4427) a3x28x8854 a3x28x8855 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x2213 := stitch (xa3 26 2213) a3x27x4426 a3x27x4427 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x25x1106 := stitch (xa3 25 1106) a3x26x2212 a3x26x2213 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8856 : Saved (jobVal (xa3 28 8856)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8857 : Saved (jobVal (xa3 28 8857)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4428 := stitch (xa3 27 4428) a3x28x8856 a3x28x8857 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8858 : Saved (jobVal (xa3 28 8858)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8859 : Saved (jobVal (xa3 28 8859)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4429 := stitch (xa3 27 4429) a3x28x8858 a3x28x8859 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x2214 := stitch (xa3 26 2214) a3x27x4428 a3x27x4429 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8860 : Saved (jobVal (xa3 28 8860)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8861 : Saved (jobVal (xa3 28 8861)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4430 := stitch (xa3 27 4430) a3x28x8860 a3x28x8861 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8862 : Saved (jobVal (xa3 28 8862)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8863 : Saved (jobVal (xa3 28 8863)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4431 := stitch (xa3 27 4431) a3x28x8862 a3x28x8863 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x2215 := stitch (xa3 26 2215) a3x27x4430 a3x27x4431 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x25x1107 := stitch (xa3 25 1107) a3x26x2214 a3x26x2215 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x24x553 := stitch (xa3 24 553) a3x25x1106 a3x25x1107 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x23x276 := stitch (xa3 23 276) a3x24x552 a3x24x553 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8864 : Saved (jobVal (xa3 28 8864)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8865 : Saved (jobVal (xa3 28 8865)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4432 := stitch (xa3 27 4432) a3x28x8864 a3x28x8865 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8866 : Saved (jobVal (xa3 28 8866)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8867 : Saved (jobVal (xa3 28 8867)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4433 := stitch (xa3 27 4433) a3x28x8866 a3x28x8867 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x2216 := stitch (xa3 26 2216) a3x27x4432 a3x27x4433 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8868 : Saved (jobVal (xa3 28 8868)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8869 : Saved (jobVal (xa3 28 8869)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4434 := stitch (xa3 27 4434) a3x28x8868 a3x28x8869 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8870 : Saved (jobVal (xa3 28 8870)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8871 : Saved (jobVal (xa3 28 8871)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4435 := stitch (xa3 27 4435) a3x28x8870 a3x28x8871 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x2217 := stitch (xa3 26 2217) a3x27x4434 a3x27x4435 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x25x1108 := stitch (xa3 25 1108) a3x26x2216 a3x26x2217 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8872 : Saved (jobVal (xa3 28 8872)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8873 : Saved (jobVal (xa3 28 8873)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4436 := stitch (xa3 27 4436) a3x28x8872 a3x28x8873 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8874 : Saved (jobVal (xa3 28 8874)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8875 : Saved (jobVal (xa3 28 8875)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4437 := stitch (xa3 27 4437) a3x28x8874 a3x28x8875 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x2218 := stitch (xa3 26 2218) a3x27x4436 a3x27x4437 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8876 : Saved (jobVal (xa3 28 8876)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8877 : Saved (jobVal (xa3 28 8877)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4438 := stitch (xa3 27 4438) a3x28x8876 a3x28x8877 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8878 : Saved (jobVal (xa3 28 8878)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8879 : Saved (jobVal (xa3 28 8879)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4439 := stitch (xa3 27 4439) a3x28x8878 a3x28x8879 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x2219 := stitch (xa3 26 2219) a3x27x4438 a3x27x4439 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x25x1109 := stitch (xa3 25 1109) a3x26x2218 a3x26x2219 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x24x554 := stitch (xa3 24 554) a3x25x1108 a3x25x1109 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8880 : Saved (jobVal (xa3 28 8880)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8881 : Saved (jobVal (xa3 28 8881)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4440 := stitch (xa3 27 4440) a3x28x8880 a3x28x8881 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8882 : Saved (jobVal (xa3 28 8882)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8883 : Saved (jobVal (xa3 28 8883)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4441 := stitch (xa3 27 4441) a3x28x8882 a3x28x8883 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x2220 := stitch (xa3 26 2220) a3x27x4440 a3x27x4441 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8884 : Saved (jobVal (xa3 28 8884)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8885 : Saved (jobVal (xa3 28 8885)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4442 := stitch (xa3 27 4442) a3x28x8884 a3x28x8885 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8886 : Saved (jobVal (xa3 28 8886)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8887 : Saved (jobVal (xa3 28 8887)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4443 := stitch (xa3 27 4443) a3x28x8886 a3x28x8887 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x2221 := stitch (xa3 26 2221) a3x27x4442 a3x27x4443 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x25x1110 := stitch (xa3 25 1110) a3x26x2220 a3x26x2221 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8888 : Saved (jobVal (xa3 28 8888)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8889 : Saved (jobVal (xa3 28 8889)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4444 := stitch (xa3 27 4444) a3x28x8888 a3x28x8889 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8890 : Saved (jobVal (xa3 28 8890)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8891 : Saved (jobVal (xa3 28 8891)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4445 := stitch (xa3 27 4445) a3x28x8890 a3x28x8891 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x2222 := stitch (xa3 26 2222) a3x27x4444 a3x27x4445 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8892 : Saved (jobVal (xa3 28 8892)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8893 : Saved (jobVal (xa3 28 8893)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4446 := stitch (xa3 27 4446) a3x28x8892 a3x28x8893 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8894 : Saved (jobVal (xa3 28 8894)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x28x8895 : Saved (jobVal (xa3 28 8895)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x27x4447 := stitch (xa3 27 4447) a3x28x8894 a3x28x8895 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x26x2223 := stitch (xa3 26 2223) a3x27x4446 a3x27x4447 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x25x1111 := stitch (xa3 25 1111) a3x26x2222 a3x26x2223 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x24x555 := stitch (xa3 24 555) a3x25x1110 a3x25x1111 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x23x277 := stitch (xa3 23 277) a3x24x554 a3x24x555 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x22x138 := stitch (xa3 22 138) a3x23x276 a3x23x277 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x21x69 := unary (xa3 21 69) a3x22x138 (by rfl) ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x20x34 := stitch (xa3 20 34) a3x21x68 a3x21x69 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x19x17 := unary (xa3 19 17) a3x20x34 (by rfl) ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x18x8 := stitch (xa3 18 8) a3x19x16 a3x19x17 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x17x4 := unary (xa3 17 4) a3x18x8 (by rfl) ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x16x2 := unary (xa3 16 2) a3x17x4 (by rfl) ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x15x1 := unary (xa3 15 1) a3x16x2 (by rfl) ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def a3x14x0 := stitch (xa3 14 0) a3x15x0 a3x15x1 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x13x0 := unary (xa3 13 0) a3x14x0 (by rfl) ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x12x0 := unary (xa3 12 0) a3x13x0 (by rfl) ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x11x0 := unary (xa3 11 0) a3x12x0 (by rfl) ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x10x0 := unary (xa3 10 0) a3x11x0 (by rfl) ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x9x0 := unary (xa3 9 0) a3x10x0 (by rfl) ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x8x0 := unary (xa3 8 0) a3x9x0 (by rfl) ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x7x0 := unary (xa3 7 0) a3x8x0 (by rfl) ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x6x0 := unary (xa3 6 0) a3x7x0 (by rfl) ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x5x0 := unary (xa3 5 0) a3x6x0 (by rfl) ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x4x0 := unary (xa3 4 0) a3x5x0 (by rfl) ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x3x0 := unary (xa3 3 0) a3x4x0 (by rfl) ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x2x0 := unary (xa3 2 0) a3x3x0 (by rfl) ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x1x0 := unary (xa3 1 0) a3x2x0 (by rfl) ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def a3x0x0 := unary (xa3 0 0) a3x1x0 (by rfl) ⟨_,by conv => lhs; whnf⟩
def xb3 := pathJob (j3076 false)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x0 : Saved (jobVal (xb3 28 0)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x1 : Saved (jobVal (xb3 28 1)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x0 := stitch (xb3 27 0) b3x28x0 b3x28x1 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x2 : Saved (jobVal (xb3 28 2)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x3 : Saved (jobVal (xb3 28 3)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x1 := stitch (xb3 27 1) b3x28x2 b3x28x3 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x0 := stitch (xb3 26 0) b3x27x0 b3x27x1 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x4 : Saved (jobVal (xb3 28 4)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x5 : Saved (jobVal (xb3 28 5)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x2 := stitch (xb3 27 2) b3x28x4 b3x28x5 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x6 : Saved (jobVal (xb3 28 6)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x7 : Saved (jobVal (xb3 28 7)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x3 := stitch (xb3 27 3) b3x28x6 b3x28x7 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x1 := stitch (xb3 26 1) b3x27x2 b3x27x3 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x25x0 := stitch (xb3 25 0) b3x26x0 b3x26x1 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8 : Saved (jobVal (xb3 28 8)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x9 : Saved (jobVal (xb3 28 9)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4 := stitch (xb3 27 4) b3x28x8 b3x28x9 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x10 : Saved (jobVal (xb3 28 10)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x11 : Saved (jobVal (xb3 28 11)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x5 := stitch (xb3 27 5) b3x28x10 b3x28x11 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x2 := stitch (xb3 26 2) b3x27x4 b3x27x5 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x12 : Saved (jobVal (xb3 28 12)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x13 : Saved (jobVal (xb3 28 13)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x6 := stitch (xb3 27 6) b3x28x12 b3x28x13 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x14 : Saved (jobVal (xb3 28 14)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x15 : Saved (jobVal (xb3 28 15)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x7 := stitch (xb3 27 7) b3x28x14 b3x28x15 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x3 := stitch (xb3 26 3) b3x27x6 b3x27x7 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x25x1 := stitch (xb3 25 1) b3x26x2 b3x26x3 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x24x0 := stitch (xb3 24 0) b3x25x0 b3x25x1 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x16 : Saved (jobVal (xb3 28 16)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x17 : Saved (jobVal (xb3 28 17)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x8 := stitch (xb3 27 8) b3x28x16 b3x28x17 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x18 : Saved (jobVal (xb3 28 18)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x19 : Saved (jobVal (xb3 28 19)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x9 := stitch (xb3 27 9) b3x28x18 b3x28x19 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x4 := stitch (xb3 26 4) b3x27x8 b3x27x9 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x20 : Saved (jobVal (xb3 28 20)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x21 : Saved (jobVal (xb3 28 21)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x10 := stitch (xb3 27 10) b3x28x20 b3x28x21 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x22 : Saved (jobVal (xb3 28 22)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x23 : Saved (jobVal (xb3 28 23)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x11 := stitch (xb3 27 11) b3x28x22 b3x28x23 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x5 := stitch (xb3 26 5) b3x27x10 b3x27x11 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x25x2 := stitch (xb3 25 2) b3x26x4 b3x26x5 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x24 : Saved (jobVal (xb3 28 24)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x25 : Saved (jobVal (xb3 28 25)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x12 := stitch (xb3 27 12) b3x28x24 b3x28x25 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x26 : Saved (jobVal (xb3 28 26)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x27 : Saved (jobVal (xb3 28 27)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x13 := stitch (xb3 27 13) b3x28x26 b3x28x27 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x6 := stitch (xb3 26 6) b3x27x12 b3x27x13 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x28 : Saved (jobVal (xb3 28 28)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x29 : Saved (jobVal (xb3 28 29)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x14 := stitch (xb3 27 14) b3x28x28 b3x28x29 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x30 : Saved (jobVal (xb3 28 30)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x31 : Saved (jobVal (xb3 28 31)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x15 := stitch (xb3 27 15) b3x28x30 b3x28x31 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x7 := stitch (xb3 26 7) b3x27x14 b3x27x15 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x25x3 := stitch (xb3 25 3) b3x26x6 b3x26x7 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x24x1 := stitch (xb3 24 1) b3x25x2 b3x25x3 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x23x0 := stitch (xb3 23 0) b3x24x0 b3x24x1 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x32 : Saved (jobVal (xb3 28 32)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x33 : Saved (jobVal (xb3 28 33)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x16 := stitch (xb3 27 16) b3x28x32 b3x28x33 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x34 : Saved (jobVal (xb3 28 34)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x35 : Saved (jobVal (xb3 28 35)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x17 := stitch (xb3 27 17) b3x28x34 b3x28x35 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x8 := stitch (xb3 26 8) b3x27x16 b3x27x17 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x36 : Saved (jobVal (xb3 28 36)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x37 : Saved (jobVal (xb3 28 37)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x18 := stitch (xb3 27 18) b3x28x36 b3x28x37 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x38 : Saved (jobVal (xb3 28 38)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x39 : Saved (jobVal (xb3 28 39)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x19 := stitch (xb3 27 19) b3x28x38 b3x28x39 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x9 := stitch (xb3 26 9) b3x27x18 b3x27x19 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x25x4 := stitch (xb3 25 4) b3x26x8 b3x26x9 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x40 : Saved (jobVal (xb3 28 40)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x41 : Saved (jobVal (xb3 28 41)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x20 := stitch (xb3 27 20) b3x28x40 b3x28x41 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x42 : Saved (jobVal (xb3 28 42)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x43 : Saved (jobVal (xb3 28 43)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x21 := stitch (xb3 27 21) b3x28x42 b3x28x43 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x10 := stitch (xb3 26 10) b3x27x20 b3x27x21 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x44 : Saved (jobVal (xb3 28 44)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x45 : Saved (jobVal (xb3 28 45)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x22 := stitch (xb3 27 22) b3x28x44 b3x28x45 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x46 : Saved (jobVal (xb3 28 46)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x47 : Saved (jobVal (xb3 28 47)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x23 := stitch (xb3 27 23) b3x28x46 b3x28x47 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x11 := stitch (xb3 26 11) b3x27x22 b3x27x23 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x25x5 := stitch (xb3 25 5) b3x26x10 b3x26x11 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x24x2 := stitch (xb3 24 2) b3x25x4 b3x25x5 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x48 : Saved (jobVal (xb3 28 48)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x49 : Saved (jobVal (xb3 28 49)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x24 := stitch (xb3 27 24) b3x28x48 b3x28x49 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x50 : Saved (jobVal (xb3 28 50)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x51 : Saved (jobVal (xb3 28 51)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x25 := stitch (xb3 27 25) b3x28x50 b3x28x51 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x12 := stitch (xb3 26 12) b3x27x24 b3x27x25 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x52 : Saved (jobVal (xb3 28 52)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x53 : Saved (jobVal (xb3 28 53)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x26 := stitch (xb3 27 26) b3x28x52 b3x28x53 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x54 : Saved (jobVal (xb3 28 54)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x55 : Saved (jobVal (xb3 28 55)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x27 := stitch (xb3 27 27) b3x28x54 b3x28x55 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x13 := stitch (xb3 26 13) b3x27x26 b3x27x27 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x25x6 := stitch (xb3 25 6) b3x26x12 b3x26x13 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x56 : Saved (jobVal (xb3 28 56)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x57 : Saved (jobVal (xb3 28 57)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x28 := stitch (xb3 27 28) b3x28x56 b3x28x57 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x58 : Saved (jobVal (xb3 28 58)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x59 : Saved (jobVal (xb3 28 59)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x29 := stitch (xb3 27 29) b3x28x58 b3x28x59 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x14 := stitch (xb3 26 14) b3x27x28 b3x27x29 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x60 : Saved (jobVal (xb3 28 60)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x61 : Saved (jobVal (xb3 28 61)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x30 := stitch (xb3 27 30) b3x28x60 b3x28x61 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x62 : Saved (jobVal (xb3 28 62)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x63 : Saved (jobVal (xb3 28 63)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x31 := stitch (xb3 27 31) b3x28x62 b3x28x63 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x15 := stitch (xb3 26 15) b3x27x30 b3x27x31 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x25x7 := stitch (xb3 25 7) b3x26x14 b3x26x15 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x24x3 := stitch (xb3 24 3) b3x25x6 b3x25x7 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x23x1 := stitch (xb3 23 1) b3x24x2 b3x24x3 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x22x0 := stitch (xb3 22 0) b3x23x0 b3x23x1 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x21x0 := unary (xb3 21 0) b3x22x0 (by rfl) ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x128 : Saved (jobVal (xb3 28 128)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x129 : Saved (jobVal (xb3 28 129)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x64 := stitch (xb3 27 64) b3x28x128 b3x28x129 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x130 : Saved (jobVal (xb3 28 130)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x131 : Saved (jobVal (xb3 28 131)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x65 := stitch (xb3 27 65) b3x28x130 b3x28x131 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x32 := stitch (xb3 26 32) b3x27x64 b3x27x65 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x132 : Saved (jobVal (xb3 28 132)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x133 : Saved (jobVal (xb3 28 133)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x66 := stitch (xb3 27 66) b3x28x132 b3x28x133 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x134 : Saved (jobVal (xb3 28 134)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x135 : Saved (jobVal (xb3 28 135)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x67 := stitch (xb3 27 67) b3x28x134 b3x28x135 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x33 := stitch (xb3 26 33) b3x27x66 b3x27x67 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x25x16 := stitch (xb3 25 16) b3x26x32 b3x26x33 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x136 : Saved (jobVal (xb3 28 136)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x137 : Saved (jobVal (xb3 28 137)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x68 := stitch (xb3 27 68) b3x28x136 b3x28x137 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x138 : Saved (jobVal (xb3 28 138)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x139 : Saved (jobVal (xb3 28 139)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x69 := stitch (xb3 27 69) b3x28x138 b3x28x139 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x34 := stitch (xb3 26 34) b3x27x68 b3x27x69 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x140 : Saved (jobVal (xb3 28 140)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x141 : Saved (jobVal (xb3 28 141)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x70 := stitch (xb3 27 70) b3x28x140 b3x28x141 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x142 : Saved (jobVal (xb3 28 142)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x143 : Saved (jobVal (xb3 28 143)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x71 := stitch (xb3 27 71) b3x28x142 b3x28x143 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x35 := stitch (xb3 26 35) b3x27x70 b3x27x71 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x25x17 := stitch (xb3 25 17) b3x26x34 b3x26x35 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x24x8 := stitch (xb3 24 8) b3x25x16 b3x25x17 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x144 : Saved (jobVal (xb3 28 144)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x145 : Saved (jobVal (xb3 28 145)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x72 := stitch (xb3 27 72) b3x28x144 b3x28x145 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x146 : Saved (jobVal (xb3 28 146)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x147 : Saved (jobVal (xb3 28 147)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x73 := stitch (xb3 27 73) b3x28x146 b3x28x147 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x36 := stitch (xb3 26 36) b3x27x72 b3x27x73 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x148 : Saved (jobVal (xb3 28 148)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x149 : Saved (jobVal (xb3 28 149)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x74 := stitch (xb3 27 74) b3x28x148 b3x28x149 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x150 : Saved (jobVal (xb3 28 150)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x151 : Saved (jobVal (xb3 28 151)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x75 := stitch (xb3 27 75) b3x28x150 b3x28x151 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x37 := stitch (xb3 26 37) b3x27x74 b3x27x75 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x25x18 := stitch (xb3 25 18) b3x26x36 b3x26x37 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x152 : Saved (jobVal (xb3 28 152)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x153 : Saved (jobVal (xb3 28 153)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x76 := stitch (xb3 27 76) b3x28x152 b3x28x153 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x154 : Saved (jobVal (xb3 28 154)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x155 : Saved (jobVal (xb3 28 155)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x77 := stitch (xb3 27 77) b3x28x154 b3x28x155 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x38 := stitch (xb3 26 38) b3x27x76 b3x27x77 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x156 : Saved (jobVal (xb3 28 156)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x157 : Saved (jobVal (xb3 28 157)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x78 := stitch (xb3 27 78) b3x28x156 b3x28x157 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x158 : Saved (jobVal (xb3 28 158)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x159 : Saved (jobVal (xb3 28 159)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x79 := stitch (xb3 27 79) b3x28x158 b3x28x159 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x39 := stitch (xb3 26 39) b3x27x78 b3x27x79 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x25x19 := stitch (xb3 25 19) b3x26x38 b3x26x39 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x24x9 := stitch (xb3 24 9) b3x25x18 b3x25x19 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x23x4 := stitch (xb3 23 4) b3x24x8 b3x24x9 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x160 : Saved (jobVal (xb3 28 160)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x161 : Saved (jobVal (xb3 28 161)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x80 := stitch (xb3 27 80) b3x28x160 b3x28x161 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x162 : Saved (jobVal (xb3 28 162)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x163 : Saved (jobVal (xb3 28 163)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x81 := stitch (xb3 27 81) b3x28x162 b3x28x163 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x40 := stitch (xb3 26 40) b3x27x80 b3x27x81 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x164 : Saved (jobVal (xb3 28 164)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x165 : Saved (jobVal (xb3 28 165)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x82 := stitch (xb3 27 82) b3x28x164 b3x28x165 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x166 : Saved (jobVal (xb3 28 166)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x167 : Saved (jobVal (xb3 28 167)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x83 := stitch (xb3 27 83) b3x28x166 b3x28x167 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x41 := stitch (xb3 26 41) b3x27x82 b3x27x83 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x25x20 := stitch (xb3 25 20) b3x26x40 b3x26x41 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x168 : Saved (jobVal (xb3 28 168)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x169 : Saved (jobVal (xb3 28 169)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x84 := stitch (xb3 27 84) b3x28x168 b3x28x169 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x170 : Saved (jobVal (xb3 28 170)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x171 : Saved (jobVal (xb3 28 171)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x85 := stitch (xb3 27 85) b3x28x170 b3x28x171 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x42 := stitch (xb3 26 42) b3x27x84 b3x27x85 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x172 : Saved (jobVal (xb3 28 172)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x173 : Saved (jobVal (xb3 28 173)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x86 := stitch (xb3 27 86) b3x28x172 b3x28x173 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x174 : Saved (jobVal (xb3 28 174)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x175 : Saved (jobVal (xb3 28 175)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x87 := stitch (xb3 27 87) b3x28x174 b3x28x175 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x43 := stitch (xb3 26 43) b3x27x86 b3x27x87 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x25x21 := stitch (xb3 25 21) b3x26x42 b3x26x43 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x24x10 := stitch (xb3 24 10) b3x25x20 b3x25x21 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x176 : Saved (jobVal (xb3 28 176)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x177 : Saved (jobVal (xb3 28 177)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x88 := stitch (xb3 27 88) b3x28x176 b3x28x177 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x178 : Saved (jobVal (xb3 28 178)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x179 : Saved (jobVal (xb3 28 179)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x89 := stitch (xb3 27 89) b3x28x178 b3x28x179 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x44 := stitch (xb3 26 44) b3x27x88 b3x27x89 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x180 : Saved (jobVal (xb3 28 180)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x181 : Saved (jobVal (xb3 28 181)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x90 := stitch (xb3 27 90) b3x28x180 b3x28x181 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x182 : Saved (jobVal (xb3 28 182)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x183 : Saved (jobVal (xb3 28 183)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x91 := stitch (xb3 27 91) b3x28x182 b3x28x183 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x45 := stitch (xb3 26 45) b3x27x90 b3x27x91 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x25x22 := stitch (xb3 25 22) b3x26x44 b3x26x45 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x184 : Saved (jobVal (xb3 28 184)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x185 : Saved (jobVal (xb3 28 185)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x92 := stitch (xb3 27 92) b3x28x184 b3x28x185 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x186 : Saved (jobVal (xb3 28 186)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x187 : Saved (jobVal (xb3 28 187)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x93 := stitch (xb3 27 93) b3x28x186 b3x28x187 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x46 := stitch (xb3 26 46) b3x27x92 b3x27x93 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x188 : Saved (jobVal (xb3 28 188)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x189 : Saved (jobVal (xb3 28 189)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x94 := stitch (xb3 27 94) b3x28x188 b3x28x189 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x190 : Saved (jobVal (xb3 28 190)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x191 : Saved (jobVal (xb3 28 191)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x95 := stitch (xb3 27 95) b3x28x190 b3x28x191 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x47 := stitch (xb3 26 47) b3x27x94 b3x27x95 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x25x23 := stitch (xb3 25 23) b3x26x46 b3x26x47 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x24x11 := stitch (xb3 24 11) b3x25x22 b3x25x23 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x23x5 := stitch (xb3 23 5) b3x24x10 b3x24x11 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x22x2 := stitch (xb3 22 2) b3x23x4 b3x23x5 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x21x1 := unary (xb3 21 1) b3x22x2 (by rfl) ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x20x0 := stitch (xb3 20 0) b3x21x0 b3x21x1 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x19x0 := unary (xb3 19 0) b3x20x0 (by rfl) ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x512 : Saved (jobVal (xb3 28 512)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x513 : Saved (jobVal (xb3 28 513)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x256 := stitch (xb3 27 256) b3x28x512 b3x28x513 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x514 : Saved (jobVal (xb3 28 514)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x515 : Saved (jobVal (xb3 28 515)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x257 := stitch (xb3 27 257) b3x28x514 b3x28x515 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x128 := stitch (xb3 26 128) b3x27x256 b3x27x257 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x516 : Saved (jobVal (xb3 28 516)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x517 : Saved (jobVal (xb3 28 517)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x258 := stitch (xb3 27 258) b3x28x516 b3x28x517 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x518 : Saved (jobVal (xb3 28 518)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x519 : Saved (jobVal (xb3 28 519)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x259 := stitch (xb3 27 259) b3x28x518 b3x28x519 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x129 := stitch (xb3 26 129) b3x27x258 b3x27x259 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x25x64 := stitch (xb3 25 64) b3x26x128 b3x26x129 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x520 : Saved (jobVal (xb3 28 520)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x521 : Saved (jobVal (xb3 28 521)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x260 := stitch (xb3 27 260) b3x28x520 b3x28x521 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x522 : Saved (jobVal (xb3 28 522)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x523 : Saved (jobVal (xb3 28 523)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x261 := stitch (xb3 27 261) b3x28x522 b3x28x523 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x130 := stitch (xb3 26 130) b3x27x260 b3x27x261 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x524 : Saved (jobVal (xb3 28 524)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x525 : Saved (jobVal (xb3 28 525)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x262 := stitch (xb3 27 262) b3x28x524 b3x28x525 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x526 : Saved (jobVal (xb3 28 526)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x527 : Saved (jobVal (xb3 28 527)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x263 := stitch (xb3 27 263) b3x28x526 b3x28x527 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x131 := stitch (xb3 26 131) b3x27x262 b3x27x263 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x25x65 := stitch (xb3 25 65) b3x26x130 b3x26x131 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x24x32 := stitch (xb3 24 32) b3x25x64 b3x25x65 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x528 : Saved (jobVal (xb3 28 528)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x529 : Saved (jobVal (xb3 28 529)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x264 := stitch (xb3 27 264) b3x28x528 b3x28x529 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x530 : Saved (jobVal (xb3 28 530)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x531 : Saved (jobVal (xb3 28 531)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x265 := stitch (xb3 27 265) b3x28x530 b3x28x531 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x132 := stitch (xb3 26 132) b3x27x264 b3x27x265 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x532 : Saved (jobVal (xb3 28 532)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x533 : Saved (jobVal (xb3 28 533)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x266 := stitch (xb3 27 266) b3x28x532 b3x28x533 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x534 : Saved (jobVal (xb3 28 534)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x535 : Saved (jobVal (xb3 28 535)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x267 := stitch (xb3 27 267) b3x28x534 b3x28x535 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x133 := stitch (xb3 26 133) b3x27x266 b3x27x267 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x25x66 := stitch (xb3 25 66) b3x26x132 b3x26x133 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x536 : Saved (jobVal (xb3 28 536)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x537 : Saved (jobVal (xb3 28 537)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x268 := stitch (xb3 27 268) b3x28x536 b3x28x537 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x538 : Saved (jobVal (xb3 28 538)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x539 : Saved (jobVal (xb3 28 539)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x269 := stitch (xb3 27 269) b3x28x538 b3x28x539 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x134 := stitch (xb3 26 134) b3x27x268 b3x27x269 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x540 : Saved (jobVal (xb3 28 540)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x541 : Saved (jobVal (xb3 28 541)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x270 := stitch (xb3 27 270) b3x28x540 b3x28x541 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x542 : Saved (jobVal (xb3 28 542)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x543 : Saved (jobVal (xb3 28 543)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x271 := stitch (xb3 27 271) b3x28x542 b3x28x543 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x135 := stitch (xb3 26 135) b3x27x270 b3x27x271 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x25x67 := stitch (xb3 25 67) b3x26x134 b3x26x135 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x24x33 := stitch (xb3 24 33) b3x25x66 b3x25x67 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x23x16 := stitch (xb3 23 16) b3x24x32 b3x24x33 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x544 : Saved (jobVal (xb3 28 544)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x545 : Saved (jobVal (xb3 28 545)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x272 := stitch (xb3 27 272) b3x28x544 b3x28x545 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x546 : Saved (jobVal (xb3 28 546)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x547 : Saved (jobVal (xb3 28 547)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x273 := stitch (xb3 27 273) b3x28x546 b3x28x547 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x136 := stitch (xb3 26 136) b3x27x272 b3x27x273 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x548 : Saved (jobVal (xb3 28 548)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x549 : Saved (jobVal (xb3 28 549)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x274 := stitch (xb3 27 274) b3x28x548 b3x28x549 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x550 : Saved (jobVal (xb3 28 550)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x551 : Saved (jobVal (xb3 28 551)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x275 := stitch (xb3 27 275) b3x28x550 b3x28x551 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x137 := stitch (xb3 26 137) b3x27x274 b3x27x275 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x25x68 := stitch (xb3 25 68) b3x26x136 b3x26x137 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x552 : Saved (jobVal (xb3 28 552)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x553 : Saved (jobVal (xb3 28 553)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x276 := stitch (xb3 27 276) b3x28x552 b3x28x553 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x554 : Saved (jobVal (xb3 28 554)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x555 : Saved (jobVal (xb3 28 555)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x277 := stitch (xb3 27 277) b3x28x554 b3x28x555 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x138 := stitch (xb3 26 138) b3x27x276 b3x27x277 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x556 : Saved (jobVal (xb3 28 556)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x557 : Saved (jobVal (xb3 28 557)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x278 := stitch (xb3 27 278) b3x28x556 b3x28x557 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x558 : Saved (jobVal (xb3 28 558)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x559 : Saved (jobVal (xb3 28 559)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x279 := stitch (xb3 27 279) b3x28x558 b3x28x559 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x139 := stitch (xb3 26 139) b3x27x278 b3x27x279 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x25x69 := stitch (xb3 25 69) b3x26x138 b3x26x139 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x24x34 := stitch (xb3 24 34) b3x25x68 b3x25x69 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x560 : Saved (jobVal (xb3 28 560)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x561 : Saved (jobVal (xb3 28 561)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x280 := stitch (xb3 27 280) b3x28x560 b3x28x561 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x562 : Saved (jobVal (xb3 28 562)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x563 : Saved (jobVal (xb3 28 563)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x281 := stitch (xb3 27 281) b3x28x562 b3x28x563 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x140 := stitch (xb3 26 140) b3x27x280 b3x27x281 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x564 : Saved (jobVal (xb3 28 564)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x565 : Saved (jobVal (xb3 28 565)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x282 := stitch (xb3 27 282) b3x28x564 b3x28x565 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x566 : Saved (jobVal (xb3 28 566)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x567 : Saved (jobVal (xb3 28 567)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x283 := stitch (xb3 27 283) b3x28x566 b3x28x567 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x141 := stitch (xb3 26 141) b3x27x282 b3x27x283 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x25x70 := stitch (xb3 25 70) b3x26x140 b3x26x141 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x568 : Saved (jobVal (xb3 28 568)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x569 : Saved (jobVal (xb3 28 569)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x284 := stitch (xb3 27 284) b3x28x568 b3x28x569 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x570 : Saved (jobVal (xb3 28 570)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x571 : Saved (jobVal (xb3 28 571)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x285 := stitch (xb3 27 285) b3x28x570 b3x28x571 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x142 := stitch (xb3 26 142) b3x27x284 b3x27x285 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x572 : Saved (jobVal (xb3 28 572)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x573 : Saved (jobVal (xb3 28 573)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x286 := stitch (xb3 27 286) b3x28x572 b3x28x573 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x574 : Saved (jobVal (xb3 28 574)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x575 : Saved (jobVal (xb3 28 575)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x287 := stitch (xb3 27 287) b3x28x574 b3x28x575 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x143 := stitch (xb3 26 143) b3x27x286 b3x27x287 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x25x71 := stitch (xb3 25 71) b3x26x142 b3x26x143 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x24x35 := stitch (xb3 24 35) b3x25x70 b3x25x71 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x23x17 := stitch (xb3 23 17) b3x24x34 b3x24x35 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x22x8 := stitch (xb3 22 8) b3x23x16 b3x23x17 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x21x4 := unary (xb3 21 4) b3x22x8 (by rfl) ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x640 : Saved (jobVal (xb3 28 640)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x641 : Saved (jobVal (xb3 28 641)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x320 := stitch (xb3 27 320) b3x28x640 b3x28x641 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x642 : Saved (jobVal (xb3 28 642)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x643 : Saved (jobVal (xb3 28 643)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x321 := stitch (xb3 27 321) b3x28x642 b3x28x643 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x160 := stitch (xb3 26 160) b3x27x320 b3x27x321 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x644 : Saved (jobVal (xb3 28 644)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x645 : Saved (jobVal (xb3 28 645)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x322 := stitch (xb3 27 322) b3x28x644 b3x28x645 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x646 : Saved (jobVal (xb3 28 646)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x647 : Saved (jobVal (xb3 28 647)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x323 := stitch (xb3 27 323) b3x28x646 b3x28x647 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x161 := stitch (xb3 26 161) b3x27x322 b3x27x323 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x25x80 := stitch (xb3 25 80) b3x26x160 b3x26x161 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x648 : Saved (jobVal (xb3 28 648)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x649 : Saved (jobVal (xb3 28 649)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x324 := stitch (xb3 27 324) b3x28x648 b3x28x649 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x650 : Saved (jobVal (xb3 28 650)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x651 : Saved (jobVal (xb3 28 651)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x325 := stitch (xb3 27 325) b3x28x650 b3x28x651 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x162 := stitch (xb3 26 162) b3x27x324 b3x27x325 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x652 : Saved (jobVal (xb3 28 652)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x653 : Saved (jobVal (xb3 28 653)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x326 := stitch (xb3 27 326) b3x28x652 b3x28x653 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x654 : Saved (jobVal (xb3 28 654)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x655 : Saved (jobVal (xb3 28 655)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x327 := stitch (xb3 27 327) b3x28x654 b3x28x655 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x163 := stitch (xb3 26 163) b3x27x326 b3x27x327 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x25x81 := stitch (xb3 25 81) b3x26x162 b3x26x163 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x24x40 := stitch (xb3 24 40) b3x25x80 b3x25x81 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x656 : Saved (jobVal (xb3 28 656)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x657 : Saved (jobVal (xb3 28 657)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x328 := stitch (xb3 27 328) b3x28x656 b3x28x657 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x658 : Saved (jobVal (xb3 28 658)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x659 : Saved (jobVal (xb3 28 659)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x329 := stitch (xb3 27 329) b3x28x658 b3x28x659 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x164 := stitch (xb3 26 164) b3x27x328 b3x27x329 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x660 : Saved (jobVal (xb3 28 660)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x661 : Saved (jobVal (xb3 28 661)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x330 := stitch (xb3 27 330) b3x28x660 b3x28x661 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x662 : Saved (jobVal (xb3 28 662)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x663 : Saved (jobVal (xb3 28 663)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x331 := stitch (xb3 27 331) b3x28x662 b3x28x663 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x165 := stitch (xb3 26 165) b3x27x330 b3x27x331 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x25x82 := stitch (xb3 25 82) b3x26x164 b3x26x165 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x664 : Saved (jobVal (xb3 28 664)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x665 : Saved (jobVal (xb3 28 665)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x332 := stitch (xb3 27 332) b3x28x664 b3x28x665 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x666 : Saved (jobVal (xb3 28 666)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x667 : Saved (jobVal (xb3 28 667)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x333 := stitch (xb3 27 333) b3x28x666 b3x28x667 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x166 := stitch (xb3 26 166) b3x27x332 b3x27x333 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x668 : Saved (jobVal (xb3 28 668)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x669 : Saved (jobVal (xb3 28 669)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x334 := stitch (xb3 27 334) b3x28x668 b3x28x669 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x670 : Saved (jobVal (xb3 28 670)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x671 : Saved (jobVal (xb3 28 671)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x335 := stitch (xb3 27 335) b3x28x670 b3x28x671 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x167 := stitch (xb3 26 167) b3x27x334 b3x27x335 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x25x83 := stitch (xb3 25 83) b3x26x166 b3x26x167 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x24x41 := stitch (xb3 24 41) b3x25x82 b3x25x83 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x23x20 := stitch (xb3 23 20) b3x24x40 b3x24x41 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x672 : Saved (jobVal (xb3 28 672)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x673 : Saved (jobVal (xb3 28 673)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x336 := stitch (xb3 27 336) b3x28x672 b3x28x673 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x674 : Saved (jobVal (xb3 28 674)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x675 : Saved (jobVal (xb3 28 675)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x337 := stitch (xb3 27 337) b3x28x674 b3x28x675 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x168 := stitch (xb3 26 168) b3x27x336 b3x27x337 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x676 : Saved (jobVal (xb3 28 676)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x677 : Saved (jobVal (xb3 28 677)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x338 := stitch (xb3 27 338) b3x28x676 b3x28x677 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x678 : Saved (jobVal (xb3 28 678)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x679 : Saved (jobVal (xb3 28 679)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x339 := stitch (xb3 27 339) b3x28x678 b3x28x679 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x169 := stitch (xb3 26 169) b3x27x338 b3x27x339 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x25x84 := stitch (xb3 25 84) b3x26x168 b3x26x169 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x680 : Saved (jobVal (xb3 28 680)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x681 : Saved (jobVal (xb3 28 681)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x340 := stitch (xb3 27 340) b3x28x680 b3x28x681 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x682 : Saved (jobVal (xb3 28 682)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x683 : Saved (jobVal (xb3 28 683)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x341 := stitch (xb3 27 341) b3x28x682 b3x28x683 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x170 := stitch (xb3 26 170) b3x27x340 b3x27x341 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x684 : Saved (jobVal (xb3 28 684)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x685 : Saved (jobVal (xb3 28 685)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x342 := stitch (xb3 27 342) b3x28x684 b3x28x685 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x686 : Saved (jobVal (xb3 28 686)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x687 : Saved (jobVal (xb3 28 687)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x343 := stitch (xb3 27 343) b3x28x686 b3x28x687 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x171 := stitch (xb3 26 171) b3x27x342 b3x27x343 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x25x85 := stitch (xb3 25 85) b3x26x170 b3x26x171 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x24x42 := stitch (xb3 24 42) b3x25x84 b3x25x85 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x688 : Saved (jobVal (xb3 28 688)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x689 : Saved (jobVal (xb3 28 689)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x344 := stitch (xb3 27 344) b3x28x688 b3x28x689 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x690 : Saved (jobVal (xb3 28 690)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x691 : Saved (jobVal (xb3 28 691)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x345 := stitch (xb3 27 345) b3x28x690 b3x28x691 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x172 := stitch (xb3 26 172) b3x27x344 b3x27x345 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x692 : Saved (jobVal (xb3 28 692)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x693 : Saved (jobVal (xb3 28 693)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x346 := stitch (xb3 27 346) b3x28x692 b3x28x693 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x694 : Saved (jobVal (xb3 28 694)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x695 : Saved (jobVal (xb3 28 695)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x347 := stitch (xb3 27 347) b3x28x694 b3x28x695 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x173 := stitch (xb3 26 173) b3x27x346 b3x27x347 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x25x86 := stitch (xb3 25 86) b3x26x172 b3x26x173 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x696 : Saved (jobVal (xb3 28 696)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x697 : Saved (jobVal (xb3 28 697)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x348 := stitch (xb3 27 348) b3x28x696 b3x28x697 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x698 : Saved (jobVal (xb3 28 698)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x699 : Saved (jobVal (xb3 28 699)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x349 := stitch (xb3 27 349) b3x28x698 b3x28x699 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x174 := stitch (xb3 26 174) b3x27x348 b3x27x349 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x700 : Saved (jobVal (xb3 28 700)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x701 : Saved (jobVal (xb3 28 701)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x350 := stitch (xb3 27 350) b3x28x700 b3x28x701 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x702 : Saved (jobVal (xb3 28 702)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x703 : Saved (jobVal (xb3 28 703)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x351 := stitch (xb3 27 351) b3x28x702 b3x28x703 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x175 := stitch (xb3 26 175) b3x27x350 b3x27x351 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x25x87 := stitch (xb3 25 87) b3x26x174 b3x26x175 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x24x43 := stitch (xb3 24 43) b3x25x86 b3x25x87 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x23x21 := stitch (xb3 23 21) b3x24x42 b3x24x43 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x22x10 := stitch (xb3 22 10) b3x23x20 b3x23x21 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x21x5 := unary (xb3 21 5) b3x22x10 (by rfl) ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x20x2 := stitch (xb3 20 2) b3x21x4 b3x21x5 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x19x1 := unary (xb3 19 1) b3x20x2 (by rfl) ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x18x0 := stitch (xb3 18 0) b3x19x0 b3x19x1 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x17x0 := unary (xb3 17 0) b3x18x0 (by rfl) ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x16x0 := unary (xb3 16 0) b3x17x0 (by rfl) ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x15x0 := unary (xb3 15 0) b3x16x0 (by rfl) ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8192 : Saved (jobVal (xb3 28 8192)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8193 : Saved (jobVal (xb3 28 8193)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4096 := stitch (xb3 27 4096) b3x28x8192 b3x28x8193 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8194 : Saved (jobVal (xb3 28 8194)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8195 : Saved (jobVal (xb3 28 8195)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4097 := stitch (xb3 27 4097) b3x28x8194 b3x28x8195 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x2048 := stitch (xb3 26 2048) b3x27x4096 b3x27x4097 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8196 : Saved (jobVal (xb3 28 8196)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8197 : Saved (jobVal (xb3 28 8197)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4098 := stitch (xb3 27 4098) b3x28x8196 b3x28x8197 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8198 : Saved (jobVal (xb3 28 8198)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8199 : Saved (jobVal (xb3 28 8199)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4099 := stitch (xb3 27 4099) b3x28x8198 b3x28x8199 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x2049 := stitch (xb3 26 2049) b3x27x4098 b3x27x4099 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x25x1024 := stitch (xb3 25 1024) b3x26x2048 b3x26x2049 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8200 : Saved (jobVal (xb3 28 8200)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8201 : Saved (jobVal (xb3 28 8201)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4100 := stitch (xb3 27 4100) b3x28x8200 b3x28x8201 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8202 : Saved (jobVal (xb3 28 8202)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8203 : Saved (jobVal (xb3 28 8203)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4101 := stitch (xb3 27 4101) b3x28x8202 b3x28x8203 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x2050 := stitch (xb3 26 2050) b3x27x4100 b3x27x4101 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8204 : Saved (jobVal (xb3 28 8204)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8205 : Saved (jobVal (xb3 28 8205)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4102 := stitch (xb3 27 4102) b3x28x8204 b3x28x8205 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8206 : Saved (jobVal (xb3 28 8206)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8207 : Saved (jobVal (xb3 28 8207)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4103 := stitch (xb3 27 4103) b3x28x8206 b3x28x8207 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x2051 := stitch (xb3 26 2051) b3x27x4102 b3x27x4103 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x25x1025 := stitch (xb3 25 1025) b3x26x2050 b3x26x2051 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x24x512 := stitch (xb3 24 512) b3x25x1024 b3x25x1025 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8208 : Saved (jobVal (xb3 28 8208)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8209 : Saved (jobVal (xb3 28 8209)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4104 := stitch (xb3 27 4104) b3x28x8208 b3x28x8209 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8210 : Saved (jobVal (xb3 28 8210)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8211 : Saved (jobVal (xb3 28 8211)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4105 := stitch (xb3 27 4105) b3x28x8210 b3x28x8211 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x2052 := stitch (xb3 26 2052) b3x27x4104 b3x27x4105 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8212 : Saved (jobVal (xb3 28 8212)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8213 : Saved (jobVal (xb3 28 8213)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4106 := stitch (xb3 27 4106) b3x28x8212 b3x28x8213 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8214 : Saved (jobVal (xb3 28 8214)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8215 : Saved (jobVal (xb3 28 8215)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4107 := stitch (xb3 27 4107) b3x28x8214 b3x28x8215 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x2053 := stitch (xb3 26 2053) b3x27x4106 b3x27x4107 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x25x1026 := stitch (xb3 25 1026) b3x26x2052 b3x26x2053 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8216 : Saved (jobVal (xb3 28 8216)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8217 : Saved (jobVal (xb3 28 8217)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4108 := stitch (xb3 27 4108) b3x28x8216 b3x28x8217 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8218 : Saved (jobVal (xb3 28 8218)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8219 : Saved (jobVal (xb3 28 8219)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4109 := stitch (xb3 27 4109) b3x28x8218 b3x28x8219 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x2054 := stitch (xb3 26 2054) b3x27x4108 b3x27x4109 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8220 : Saved (jobVal (xb3 28 8220)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8221 : Saved (jobVal (xb3 28 8221)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4110 := stitch (xb3 27 4110) b3x28x8220 b3x28x8221 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8222 : Saved (jobVal (xb3 28 8222)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8223 : Saved (jobVal (xb3 28 8223)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4111 := stitch (xb3 27 4111) b3x28x8222 b3x28x8223 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x2055 := stitch (xb3 26 2055) b3x27x4110 b3x27x4111 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x25x1027 := stitch (xb3 25 1027) b3x26x2054 b3x26x2055 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x24x513 := stitch (xb3 24 513) b3x25x1026 b3x25x1027 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x23x256 := stitch (xb3 23 256) b3x24x512 b3x24x513 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8224 : Saved (jobVal (xb3 28 8224)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8225 : Saved (jobVal (xb3 28 8225)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4112 := stitch (xb3 27 4112) b3x28x8224 b3x28x8225 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8226 : Saved (jobVal (xb3 28 8226)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8227 : Saved (jobVal (xb3 28 8227)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4113 := stitch (xb3 27 4113) b3x28x8226 b3x28x8227 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x2056 := stitch (xb3 26 2056) b3x27x4112 b3x27x4113 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8228 : Saved (jobVal (xb3 28 8228)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8229 : Saved (jobVal (xb3 28 8229)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4114 := stitch (xb3 27 4114) b3x28x8228 b3x28x8229 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8230 : Saved (jobVal (xb3 28 8230)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8231 : Saved (jobVal (xb3 28 8231)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4115 := stitch (xb3 27 4115) b3x28x8230 b3x28x8231 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x2057 := stitch (xb3 26 2057) b3x27x4114 b3x27x4115 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x25x1028 := stitch (xb3 25 1028) b3x26x2056 b3x26x2057 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8232 : Saved (jobVal (xb3 28 8232)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8233 : Saved (jobVal (xb3 28 8233)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4116 := stitch (xb3 27 4116) b3x28x8232 b3x28x8233 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8234 : Saved (jobVal (xb3 28 8234)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8235 : Saved (jobVal (xb3 28 8235)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4117 := stitch (xb3 27 4117) b3x28x8234 b3x28x8235 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x2058 := stitch (xb3 26 2058) b3x27x4116 b3x27x4117 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8236 : Saved (jobVal (xb3 28 8236)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8237 : Saved (jobVal (xb3 28 8237)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4118 := stitch (xb3 27 4118) b3x28x8236 b3x28x8237 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8238 : Saved (jobVal (xb3 28 8238)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8239 : Saved (jobVal (xb3 28 8239)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4119 := stitch (xb3 27 4119) b3x28x8238 b3x28x8239 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x2059 := stitch (xb3 26 2059) b3x27x4118 b3x27x4119 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x25x1029 := stitch (xb3 25 1029) b3x26x2058 b3x26x2059 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x24x514 := stitch (xb3 24 514) b3x25x1028 b3x25x1029 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8240 : Saved (jobVal (xb3 28 8240)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8241 : Saved (jobVal (xb3 28 8241)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4120 := stitch (xb3 27 4120) b3x28x8240 b3x28x8241 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8242 : Saved (jobVal (xb3 28 8242)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8243 : Saved (jobVal (xb3 28 8243)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4121 := stitch (xb3 27 4121) b3x28x8242 b3x28x8243 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x2060 := stitch (xb3 26 2060) b3x27x4120 b3x27x4121 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8244 : Saved (jobVal (xb3 28 8244)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8245 : Saved (jobVal (xb3 28 8245)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4122 := stitch (xb3 27 4122) b3x28x8244 b3x28x8245 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8246 : Saved (jobVal (xb3 28 8246)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8247 : Saved (jobVal (xb3 28 8247)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4123 := stitch (xb3 27 4123) b3x28x8246 b3x28x8247 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x2061 := stitch (xb3 26 2061) b3x27x4122 b3x27x4123 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x25x1030 := stitch (xb3 25 1030) b3x26x2060 b3x26x2061 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8248 : Saved (jobVal (xb3 28 8248)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8249 : Saved (jobVal (xb3 28 8249)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4124 := stitch (xb3 27 4124) b3x28x8248 b3x28x8249 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8250 : Saved (jobVal (xb3 28 8250)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8251 : Saved (jobVal (xb3 28 8251)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4125 := stitch (xb3 27 4125) b3x28x8250 b3x28x8251 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x2062 := stitch (xb3 26 2062) b3x27x4124 b3x27x4125 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8252 : Saved (jobVal (xb3 28 8252)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8253 : Saved (jobVal (xb3 28 8253)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4126 := stitch (xb3 27 4126) b3x28x8252 b3x28x8253 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8254 : Saved (jobVal (xb3 28 8254)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8255 : Saved (jobVal (xb3 28 8255)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4127 := stitch (xb3 27 4127) b3x28x8254 b3x28x8255 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x2063 := stitch (xb3 26 2063) b3x27x4126 b3x27x4127 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x25x1031 := stitch (xb3 25 1031) b3x26x2062 b3x26x2063 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x24x515 := stitch (xb3 24 515) b3x25x1030 b3x25x1031 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x23x257 := stitch (xb3 23 257) b3x24x514 b3x24x515 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x22x128 := stitch (xb3 22 128) b3x23x256 b3x23x257 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x21x64 := unary (xb3 21 64) b3x22x128 (by rfl) ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8320 : Saved (jobVal (xb3 28 8320)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8321 : Saved (jobVal (xb3 28 8321)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4160 := stitch (xb3 27 4160) b3x28x8320 b3x28x8321 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8322 : Saved (jobVal (xb3 28 8322)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8323 : Saved (jobVal (xb3 28 8323)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4161 := stitch (xb3 27 4161) b3x28x8322 b3x28x8323 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x2080 := stitch (xb3 26 2080) b3x27x4160 b3x27x4161 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8324 : Saved (jobVal (xb3 28 8324)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8325 : Saved (jobVal (xb3 28 8325)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4162 := stitch (xb3 27 4162) b3x28x8324 b3x28x8325 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8326 : Saved (jobVal (xb3 28 8326)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8327 : Saved (jobVal (xb3 28 8327)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4163 := stitch (xb3 27 4163) b3x28x8326 b3x28x8327 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x2081 := stitch (xb3 26 2081) b3x27x4162 b3x27x4163 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x25x1040 := stitch (xb3 25 1040) b3x26x2080 b3x26x2081 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8328 : Saved (jobVal (xb3 28 8328)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8329 : Saved (jobVal (xb3 28 8329)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4164 := stitch (xb3 27 4164) b3x28x8328 b3x28x8329 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8330 : Saved (jobVal (xb3 28 8330)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8331 : Saved (jobVal (xb3 28 8331)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4165 := stitch (xb3 27 4165) b3x28x8330 b3x28x8331 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x2082 := stitch (xb3 26 2082) b3x27x4164 b3x27x4165 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8332 : Saved (jobVal (xb3 28 8332)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8333 : Saved (jobVal (xb3 28 8333)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4166 := stitch (xb3 27 4166) b3x28x8332 b3x28x8333 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8334 : Saved (jobVal (xb3 28 8334)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8335 : Saved (jobVal (xb3 28 8335)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4167 := stitch (xb3 27 4167) b3x28x8334 b3x28x8335 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x2083 := stitch (xb3 26 2083) b3x27x4166 b3x27x4167 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x25x1041 := stitch (xb3 25 1041) b3x26x2082 b3x26x2083 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x24x520 := stitch (xb3 24 520) b3x25x1040 b3x25x1041 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8336 : Saved (jobVal (xb3 28 8336)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8337 : Saved (jobVal (xb3 28 8337)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4168 := stitch (xb3 27 4168) b3x28x8336 b3x28x8337 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8338 : Saved (jobVal (xb3 28 8338)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8339 : Saved (jobVal (xb3 28 8339)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4169 := stitch (xb3 27 4169) b3x28x8338 b3x28x8339 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x2084 := stitch (xb3 26 2084) b3x27x4168 b3x27x4169 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8340 : Saved (jobVal (xb3 28 8340)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8341 : Saved (jobVal (xb3 28 8341)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4170 := stitch (xb3 27 4170) b3x28x8340 b3x28x8341 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8342 : Saved (jobVal (xb3 28 8342)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8343 : Saved (jobVal (xb3 28 8343)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4171 := stitch (xb3 27 4171) b3x28x8342 b3x28x8343 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x2085 := stitch (xb3 26 2085) b3x27x4170 b3x27x4171 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x25x1042 := stitch (xb3 25 1042) b3x26x2084 b3x26x2085 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8344 : Saved (jobVal (xb3 28 8344)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8345 : Saved (jobVal (xb3 28 8345)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4172 := stitch (xb3 27 4172) b3x28x8344 b3x28x8345 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8346 : Saved (jobVal (xb3 28 8346)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8347 : Saved (jobVal (xb3 28 8347)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4173 := stitch (xb3 27 4173) b3x28x8346 b3x28x8347 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x2086 := stitch (xb3 26 2086) b3x27x4172 b3x27x4173 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8348 : Saved (jobVal (xb3 28 8348)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8349 : Saved (jobVal (xb3 28 8349)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4174 := stitch (xb3 27 4174) b3x28x8348 b3x28x8349 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8350 : Saved (jobVal (xb3 28 8350)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8351 : Saved (jobVal (xb3 28 8351)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4175 := stitch (xb3 27 4175) b3x28x8350 b3x28x8351 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x2087 := stitch (xb3 26 2087) b3x27x4174 b3x27x4175 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x25x1043 := stitch (xb3 25 1043) b3x26x2086 b3x26x2087 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x24x521 := stitch (xb3 24 521) b3x25x1042 b3x25x1043 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x23x260 := stitch (xb3 23 260) b3x24x520 b3x24x521 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8352 : Saved (jobVal (xb3 28 8352)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8353 : Saved (jobVal (xb3 28 8353)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4176 := stitch (xb3 27 4176) b3x28x8352 b3x28x8353 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8354 : Saved (jobVal (xb3 28 8354)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8355 : Saved (jobVal (xb3 28 8355)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4177 := stitch (xb3 27 4177) b3x28x8354 b3x28x8355 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x2088 := stitch (xb3 26 2088) b3x27x4176 b3x27x4177 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8356 : Saved (jobVal (xb3 28 8356)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8357 : Saved (jobVal (xb3 28 8357)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4178 := stitch (xb3 27 4178) b3x28x8356 b3x28x8357 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8358 : Saved (jobVal (xb3 28 8358)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8359 : Saved (jobVal (xb3 28 8359)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4179 := stitch (xb3 27 4179) b3x28x8358 b3x28x8359 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x2089 := stitch (xb3 26 2089) b3x27x4178 b3x27x4179 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x25x1044 := stitch (xb3 25 1044) b3x26x2088 b3x26x2089 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8360 : Saved (jobVal (xb3 28 8360)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8361 : Saved (jobVal (xb3 28 8361)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4180 := stitch (xb3 27 4180) b3x28x8360 b3x28x8361 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8362 : Saved (jobVal (xb3 28 8362)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8363 : Saved (jobVal (xb3 28 8363)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4181 := stitch (xb3 27 4181) b3x28x8362 b3x28x8363 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x2090 := stitch (xb3 26 2090) b3x27x4180 b3x27x4181 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8364 : Saved (jobVal (xb3 28 8364)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8365 : Saved (jobVal (xb3 28 8365)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4182 := stitch (xb3 27 4182) b3x28x8364 b3x28x8365 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8366 : Saved (jobVal (xb3 28 8366)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8367 : Saved (jobVal (xb3 28 8367)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4183 := stitch (xb3 27 4183) b3x28x8366 b3x28x8367 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x2091 := stitch (xb3 26 2091) b3x27x4182 b3x27x4183 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x25x1045 := stitch (xb3 25 1045) b3x26x2090 b3x26x2091 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x24x522 := stitch (xb3 24 522) b3x25x1044 b3x25x1045 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8368 : Saved (jobVal (xb3 28 8368)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8369 : Saved (jobVal (xb3 28 8369)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4184 := stitch (xb3 27 4184) b3x28x8368 b3x28x8369 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8370 : Saved (jobVal (xb3 28 8370)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8371 : Saved (jobVal (xb3 28 8371)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4185 := stitch (xb3 27 4185) b3x28x8370 b3x28x8371 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x2092 := stitch (xb3 26 2092) b3x27x4184 b3x27x4185 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8372 : Saved (jobVal (xb3 28 8372)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8373 : Saved (jobVal (xb3 28 8373)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4186 := stitch (xb3 27 4186) b3x28x8372 b3x28x8373 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8374 : Saved (jobVal (xb3 28 8374)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8375 : Saved (jobVal (xb3 28 8375)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4187 := stitch (xb3 27 4187) b3x28x8374 b3x28x8375 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x2093 := stitch (xb3 26 2093) b3x27x4186 b3x27x4187 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x25x1046 := stitch (xb3 25 1046) b3x26x2092 b3x26x2093 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8376 : Saved (jobVal (xb3 28 8376)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8377 : Saved (jobVal (xb3 28 8377)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4188 := stitch (xb3 27 4188) b3x28x8376 b3x28x8377 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8378 : Saved (jobVal (xb3 28 8378)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8379 : Saved (jobVal (xb3 28 8379)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4189 := stitch (xb3 27 4189) b3x28x8378 b3x28x8379 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x2094 := stitch (xb3 26 2094) b3x27x4188 b3x27x4189 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8380 : Saved (jobVal (xb3 28 8380)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8381 : Saved (jobVal (xb3 28 8381)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4190 := stitch (xb3 27 4190) b3x28x8380 b3x28x8381 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8382 : Saved (jobVal (xb3 28 8382)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8383 : Saved (jobVal (xb3 28 8383)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4191 := stitch (xb3 27 4191) b3x28x8382 b3x28x8383 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x2095 := stitch (xb3 26 2095) b3x27x4190 b3x27x4191 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x25x1047 := stitch (xb3 25 1047) b3x26x2094 b3x26x2095 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x24x523 := stitch (xb3 24 523) b3x25x1046 b3x25x1047 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x23x261 := stitch (xb3 23 261) b3x24x522 b3x24x523 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x22x130 := stitch (xb3 22 130) b3x23x260 b3x23x261 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x21x65 := unary (xb3 21 65) b3x22x130 (by rfl) ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x20x32 := stitch (xb3 20 32) b3x21x64 b3x21x65 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x19x16 := unary (xb3 19 16) b3x20x32 (by rfl) ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8704 : Saved (jobVal (xb3 28 8704)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8705 : Saved (jobVal (xb3 28 8705)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4352 := stitch (xb3 27 4352) b3x28x8704 b3x28x8705 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8706 : Saved (jobVal (xb3 28 8706)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8707 : Saved (jobVal (xb3 28 8707)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4353 := stitch (xb3 27 4353) b3x28x8706 b3x28x8707 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x2176 := stitch (xb3 26 2176) b3x27x4352 b3x27x4353 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8708 : Saved (jobVal (xb3 28 8708)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8709 : Saved (jobVal (xb3 28 8709)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4354 := stitch (xb3 27 4354) b3x28x8708 b3x28x8709 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8710 : Saved (jobVal (xb3 28 8710)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8711 : Saved (jobVal (xb3 28 8711)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4355 := stitch (xb3 27 4355) b3x28x8710 b3x28x8711 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x2177 := stitch (xb3 26 2177) b3x27x4354 b3x27x4355 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x25x1088 := stitch (xb3 25 1088) b3x26x2176 b3x26x2177 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8712 : Saved (jobVal (xb3 28 8712)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8713 : Saved (jobVal (xb3 28 8713)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4356 := stitch (xb3 27 4356) b3x28x8712 b3x28x8713 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8714 : Saved (jobVal (xb3 28 8714)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8715 : Saved (jobVal (xb3 28 8715)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4357 := stitch (xb3 27 4357) b3x28x8714 b3x28x8715 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x2178 := stitch (xb3 26 2178) b3x27x4356 b3x27x4357 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8716 : Saved (jobVal (xb3 28 8716)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8717 : Saved (jobVal (xb3 28 8717)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4358 := stitch (xb3 27 4358) b3x28x8716 b3x28x8717 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8718 : Saved (jobVal (xb3 28 8718)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8719 : Saved (jobVal (xb3 28 8719)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4359 := stitch (xb3 27 4359) b3x28x8718 b3x28x8719 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x2179 := stitch (xb3 26 2179) b3x27x4358 b3x27x4359 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x25x1089 := stitch (xb3 25 1089) b3x26x2178 b3x26x2179 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x24x544 := stitch (xb3 24 544) b3x25x1088 b3x25x1089 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8720 : Saved (jobVal (xb3 28 8720)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8721 : Saved (jobVal (xb3 28 8721)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4360 := stitch (xb3 27 4360) b3x28x8720 b3x28x8721 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8722 : Saved (jobVal (xb3 28 8722)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8723 : Saved (jobVal (xb3 28 8723)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4361 := stitch (xb3 27 4361) b3x28x8722 b3x28x8723 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x2180 := stitch (xb3 26 2180) b3x27x4360 b3x27x4361 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8724 : Saved (jobVal (xb3 28 8724)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8725 : Saved (jobVal (xb3 28 8725)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4362 := stitch (xb3 27 4362) b3x28x8724 b3x28x8725 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8726 : Saved (jobVal (xb3 28 8726)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8727 : Saved (jobVal (xb3 28 8727)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4363 := stitch (xb3 27 4363) b3x28x8726 b3x28x8727 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x2181 := stitch (xb3 26 2181) b3x27x4362 b3x27x4363 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x25x1090 := stitch (xb3 25 1090) b3x26x2180 b3x26x2181 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8728 : Saved (jobVal (xb3 28 8728)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8729 : Saved (jobVal (xb3 28 8729)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4364 := stitch (xb3 27 4364) b3x28x8728 b3x28x8729 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8730 : Saved (jobVal (xb3 28 8730)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8731 : Saved (jobVal (xb3 28 8731)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4365 := stitch (xb3 27 4365) b3x28x8730 b3x28x8731 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x2182 := stitch (xb3 26 2182) b3x27x4364 b3x27x4365 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8732 : Saved (jobVal (xb3 28 8732)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8733 : Saved (jobVal (xb3 28 8733)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4366 := stitch (xb3 27 4366) b3x28x8732 b3x28x8733 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8734 : Saved (jobVal (xb3 28 8734)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8735 : Saved (jobVal (xb3 28 8735)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4367 := stitch (xb3 27 4367) b3x28x8734 b3x28x8735 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x2183 := stitch (xb3 26 2183) b3x27x4366 b3x27x4367 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x25x1091 := stitch (xb3 25 1091) b3x26x2182 b3x26x2183 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x24x545 := stitch (xb3 24 545) b3x25x1090 b3x25x1091 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x23x272 := stitch (xb3 23 272) b3x24x544 b3x24x545 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8736 : Saved (jobVal (xb3 28 8736)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8737 : Saved (jobVal (xb3 28 8737)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4368 := stitch (xb3 27 4368) b3x28x8736 b3x28x8737 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8738 : Saved (jobVal (xb3 28 8738)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8739 : Saved (jobVal (xb3 28 8739)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4369 := stitch (xb3 27 4369) b3x28x8738 b3x28x8739 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x2184 := stitch (xb3 26 2184) b3x27x4368 b3x27x4369 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8740 : Saved (jobVal (xb3 28 8740)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8741 : Saved (jobVal (xb3 28 8741)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4370 := stitch (xb3 27 4370) b3x28x8740 b3x28x8741 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8742 : Saved (jobVal (xb3 28 8742)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8743 : Saved (jobVal (xb3 28 8743)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4371 := stitch (xb3 27 4371) b3x28x8742 b3x28x8743 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x2185 := stitch (xb3 26 2185) b3x27x4370 b3x27x4371 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x25x1092 := stitch (xb3 25 1092) b3x26x2184 b3x26x2185 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8744 : Saved (jobVal (xb3 28 8744)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8745 : Saved (jobVal (xb3 28 8745)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4372 := stitch (xb3 27 4372) b3x28x8744 b3x28x8745 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8746 : Saved (jobVal (xb3 28 8746)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8747 : Saved (jobVal (xb3 28 8747)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4373 := stitch (xb3 27 4373) b3x28x8746 b3x28x8747 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x2186 := stitch (xb3 26 2186) b3x27x4372 b3x27x4373 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8748 : Saved (jobVal (xb3 28 8748)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8749 : Saved (jobVal (xb3 28 8749)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4374 := stitch (xb3 27 4374) b3x28x8748 b3x28x8749 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8750 : Saved (jobVal (xb3 28 8750)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8751 : Saved (jobVal (xb3 28 8751)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4375 := stitch (xb3 27 4375) b3x28x8750 b3x28x8751 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x2187 := stitch (xb3 26 2187) b3x27x4374 b3x27x4375 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x25x1093 := stitch (xb3 25 1093) b3x26x2186 b3x26x2187 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x24x546 := stitch (xb3 24 546) b3x25x1092 b3x25x1093 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8752 : Saved (jobVal (xb3 28 8752)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8753 : Saved (jobVal (xb3 28 8753)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4376 := stitch (xb3 27 4376) b3x28x8752 b3x28x8753 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8754 : Saved (jobVal (xb3 28 8754)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8755 : Saved (jobVal (xb3 28 8755)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4377 := stitch (xb3 27 4377) b3x28x8754 b3x28x8755 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x2188 := stitch (xb3 26 2188) b3x27x4376 b3x27x4377 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8756 : Saved (jobVal (xb3 28 8756)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8757 : Saved (jobVal (xb3 28 8757)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4378 := stitch (xb3 27 4378) b3x28x8756 b3x28x8757 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8758 : Saved (jobVal (xb3 28 8758)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8759 : Saved (jobVal (xb3 28 8759)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4379 := stitch (xb3 27 4379) b3x28x8758 b3x28x8759 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x2189 := stitch (xb3 26 2189) b3x27x4378 b3x27x4379 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x25x1094 := stitch (xb3 25 1094) b3x26x2188 b3x26x2189 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8760 : Saved (jobVal (xb3 28 8760)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8761 : Saved (jobVal (xb3 28 8761)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4380 := stitch (xb3 27 4380) b3x28x8760 b3x28x8761 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8762 : Saved (jobVal (xb3 28 8762)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8763 : Saved (jobVal (xb3 28 8763)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4381 := stitch (xb3 27 4381) b3x28x8762 b3x28x8763 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x2190 := stitch (xb3 26 2190) b3x27x4380 b3x27x4381 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8764 : Saved (jobVal (xb3 28 8764)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8765 : Saved (jobVal (xb3 28 8765)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4382 := stitch (xb3 27 4382) b3x28x8764 b3x28x8765 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8766 : Saved (jobVal (xb3 28 8766)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8767 : Saved (jobVal (xb3 28 8767)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4383 := stitch (xb3 27 4383) b3x28x8766 b3x28x8767 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x2191 := stitch (xb3 26 2191) b3x27x4382 b3x27x4383 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x25x1095 := stitch (xb3 25 1095) b3x26x2190 b3x26x2191 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x24x547 := stitch (xb3 24 547) b3x25x1094 b3x25x1095 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x23x273 := stitch (xb3 23 273) b3x24x546 b3x24x547 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x22x136 := stitch (xb3 22 136) b3x23x272 b3x23x273 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x21x68 := unary (xb3 21 68) b3x22x136 (by rfl) ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8832 : Saved (jobVal (xb3 28 8832)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8833 : Saved (jobVal (xb3 28 8833)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4416 := stitch (xb3 27 4416) b3x28x8832 b3x28x8833 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8834 : Saved (jobVal (xb3 28 8834)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8835 : Saved (jobVal (xb3 28 8835)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4417 := stitch (xb3 27 4417) b3x28x8834 b3x28x8835 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x2208 := stitch (xb3 26 2208) b3x27x4416 b3x27x4417 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8836 : Saved (jobVal (xb3 28 8836)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8837 : Saved (jobVal (xb3 28 8837)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4418 := stitch (xb3 27 4418) b3x28x8836 b3x28x8837 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8838 : Saved (jobVal (xb3 28 8838)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8839 : Saved (jobVal (xb3 28 8839)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4419 := stitch (xb3 27 4419) b3x28x8838 b3x28x8839 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x2209 := stitch (xb3 26 2209) b3x27x4418 b3x27x4419 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x25x1104 := stitch (xb3 25 1104) b3x26x2208 b3x26x2209 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8840 : Saved (jobVal (xb3 28 8840)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8841 : Saved (jobVal (xb3 28 8841)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4420 := stitch (xb3 27 4420) b3x28x8840 b3x28x8841 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8842 : Saved (jobVal (xb3 28 8842)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8843 : Saved (jobVal (xb3 28 8843)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4421 := stitch (xb3 27 4421) b3x28x8842 b3x28x8843 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x2210 := stitch (xb3 26 2210) b3x27x4420 b3x27x4421 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8844 : Saved (jobVal (xb3 28 8844)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8845 : Saved (jobVal (xb3 28 8845)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4422 := stitch (xb3 27 4422) b3x28x8844 b3x28x8845 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8846 : Saved (jobVal (xb3 28 8846)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8847 : Saved (jobVal (xb3 28 8847)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4423 := stitch (xb3 27 4423) b3x28x8846 b3x28x8847 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x2211 := stitch (xb3 26 2211) b3x27x4422 b3x27x4423 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x25x1105 := stitch (xb3 25 1105) b3x26x2210 b3x26x2211 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x24x552 := stitch (xb3 24 552) b3x25x1104 b3x25x1105 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8848 : Saved (jobVal (xb3 28 8848)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8849 : Saved (jobVal (xb3 28 8849)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4424 := stitch (xb3 27 4424) b3x28x8848 b3x28x8849 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8850 : Saved (jobVal (xb3 28 8850)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8851 : Saved (jobVal (xb3 28 8851)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4425 := stitch (xb3 27 4425) b3x28x8850 b3x28x8851 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x2212 := stitch (xb3 26 2212) b3x27x4424 b3x27x4425 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8852 : Saved (jobVal (xb3 28 8852)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8853 : Saved (jobVal (xb3 28 8853)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4426 := stitch (xb3 27 4426) b3x28x8852 b3x28x8853 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8854 : Saved (jobVal (xb3 28 8854)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8855 : Saved (jobVal (xb3 28 8855)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4427 := stitch (xb3 27 4427) b3x28x8854 b3x28x8855 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x2213 := stitch (xb3 26 2213) b3x27x4426 b3x27x4427 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x25x1106 := stitch (xb3 25 1106) b3x26x2212 b3x26x2213 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8856 : Saved (jobVal (xb3 28 8856)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8857 : Saved (jobVal (xb3 28 8857)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4428 := stitch (xb3 27 4428) b3x28x8856 b3x28x8857 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8858 : Saved (jobVal (xb3 28 8858)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8859 : Saved (jobVal (xb3 28 8859)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4429 := stitch (xb3 27 4429) b3x28x8858 b3x28x8859 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x2214 := stitch (xb3 26 2214) b3x27x4428 b3x27x4429 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8860 : Saved (jobVal (xb3 28 8860)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8861 : Saved (jobVal (xb3 28 8861)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4430 := stitch (xb3 27 4430) b3x28x8860 b3x28x8861 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8862 : Saved (jobVal (xb3 28 8862)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8863 : Saved (jobVal (xb3 28 8863)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4431 := stitch (xb3 27 4431) b3x28x8862 b3x28x8863 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x2215 := stitch (xb3 26 2215) b3x27x4430 b3x27x4431 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x25x1107 := stitch (xb3 25 1107) b3x26x2214 b3x26x2215 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x24x553 := stitch (xb3 24 553) b3x25x1106 b3x25x1107 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x23x276 := stitch (xb3 23 276) b3x24x552 b3x24x553 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8864 : Saved (jobVal (xb3 28 8864)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8865 : Saved (jobVal (xb3 28 8865)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4432 := stitch (xb3 27 4432) b3x28x8864 b3x28x8865 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8866 : Saved (jobVal (xb3 28 8866)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8867 : Saved (jobVal (xb3 28 8867)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4433 := stitch (xb3 27 4433) b3x28x8866 b3x28x8867 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x2216 := stitch (xb3 26 2216) b3x27x4432 b3x27x4433 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8868 : Saved (jobVal (xb3 28 8868)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8869 : Saved (jobVal (xb3 28 8869)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4434 := stitch (xb3 27 4434) b3x28x8868 b3x28x8869 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8870 : Saved (jobVal (xb3 28 8870)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8871 : Saved (jobVal (xb3 28 8871)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4435 := stitch (xb3 27 4435) b3x28x8870 b3x28x8871 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x2217 := stitch (xb3 26 2217) b3x27x4434 b3x27x4435 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x25x1108 := stitch (xb3 25 1108) b3x26x2216 b3x26x2217 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8872 : Saved (jobVal (xb3 28 8872)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8873 : Saved (jobVal (xb3 28 8873)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4436 := stitch (xb3 27 4436) b3x28x8872 b3x28x8873 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8874 : Saved (jobVal (xb3 28 8874)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8875 : Saved (jobVal (xb3 28 8875)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4437 := stitch (xb3 27 4437) b3x28x8874 b3x28x8875 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x2218 := stitch (xb3 26 2218) b3x27x4436 b3x27x4437 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8876 : Saved (jobVal (xb3 28 8876)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8877 : Saved (jobVal (xb3 28 8877)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4438 := stitch (xb3 27 4438) b3x28x8876 b3x28x8877 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8878 : Saved (jobVal (xb3 28 8878)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8879 : Saved (jobVal (xb3 28 8879)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4439 := stitch (xb3 27 4439) b3x28x8878 b3x28x8879 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x2219 := stitch (xb3 26 2219) b3x27x4438 b3x27x4439 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x25x1109 := stitch (xb3 25 1109) b3x26x2218 b3x26x2219 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x24x554 := stitch (xb3 24 554) b3x25x1108 b3x25x1109 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8880 : Saved (jobVal (xb3 28 8880)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8881 : Saved (jobVal (xb3 28 8881)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4440 := stitch (xb3 27 4440) b3x28x8880 b3x28x8881 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8882 : Saved (jobVal (xb3 28 8882)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8883 : Saved (jobVal (xb3 28 8883)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4441 := stitch (xb3 27 4441) b3x28x8882 b3x28x8883 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x2220 := stitch (xb3 26 2220) b3x27x4440 b3x27x4441 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8884 : Saved (jobVal (xb3 28 8884)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8885 : Saved (jobVal (xb3 28 8885)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4442 := stitch (xb3 27 4442) b3x28x8884 b3x28x8885 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8886 : Saved (jobVal (xb3 28 8886)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8887 : Saved (jobVal (xb3 28 8887)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4443 := stitch (xb3 27 4443) b3x28x8886 b3x28x8887 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x2221 := stitch (xb3 26 2221) b3x27x4442 b3x27x4443 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x25x1110 := stitch (xb3 25 1110) b3x26x2220 b3x26x2221 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8888 : Saved (jobVal (xb3 28 8888)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8889 : Saved (jobVal (xb3 28 8889)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4444 := stitch (xb3 27 4444) b3x28x8888 b3x28x8889 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8890 : Saved (jobVal (xb3 28 8890)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8891 : Saved (jobVal (xb3 28 8891)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4445 := stitch (xb3 27 4445) b3x28x8890 b3x28x8891 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x2222 := stitch (xb3 26 2222) b3x27x4444 b3x27x4445 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8892 : Saved (jobVal (xb3 28 8892)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8893 : Saved (jobVal (xb3 28 8893)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4446 := stitch (xb3 27 4446) b3x28x8892 b3x28x8893 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8894 : Saved (jobVal (xb3 28 8894)) := ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x28x8895 : Saved (jobVal (xb3 28 8895)) := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x27x4447 := stitch (xb3 27 4447) b3x28x8894 b3x28x8895 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x26x2223 := stitch (xb3 26 2223) b3x27x4446 b3x27x4447 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x25x1111 := stitch (xb3 25 1111) b3x26x2222 b3x26x2223 ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x24x555 := stitch (xb3 24 555) b3x25x1110 b3x25x1111 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x23x277 := stitch (xb3 23 277) b3x24x554 b3x24x555 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x22x138 := stitch (xb3 22 138) b3x23x276 b3x23x277 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x21x69 := unary (xb3 21 69) b3x22x138 (by rfl) ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x20x34 := stitch (xb3 20 34) b3x21x68 b3x21x69 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x19x17 := unary (xb3 19 17) b3x20x34 (by rfl) ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x18x8 := stitch (xb3 18 8) b3x19x16 b3x19x17 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x17x4 := unary (xb3 17 4) b3x18x8 (by rfl) ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x16x2 := unary (xb3 16 2) b3x17x4 (by rfl) ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x15x1 := unary (xb3 15 1) b3x16x2 (by rfl) ⟨_,by conv => lhs; whnf⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def b3x14x0 := stitch (xb3 14 0) b3x15x0 b3x15x1 ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x13x0 := unary (xb3 13 0) b3x14x0 (by rfl) ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x12x0 := unary (xb3 12 0) b3x13x0 (by rfl) ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x11x0 := unary (xb3 11 0) b3x12x0 (by rfl) ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x10x0 := unary (xb3 10 0) b3x11x0 (by rfl) ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x9x0 := unary (xb3 9 0) b3x10x0 (by rfl) ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x8x0 := unary (xb3 8 0) b3x9x0 (by rfl) ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x7x0 := unary (xb3 7 0) b3x8x0 (by rfl) ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x6x0 := unary (xb3 6 0) b3x7x0 (by rfl) ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x5x0 := unary (xb3 5 0) b3x6x0 (by rfl) ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x4x0 := unary (xb3 4 0) b3x5x0 (by rfl) ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x3x0 := unary (xb3 3 0) b3x4x0 (by rfl) ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x2x0 := unary (xb3 2 0) b3x3x0 (by rfl) ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x1x0 := unary (xb3 1 0) b3x2x0 (by rfl) ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 65536 in
def b3x0x0 := unary (xb3 0 0) b3x1x0 (by rfl) ⟨_,by conv => lhs; whnf⟩
end
end Moller

namespace Moller
open OMA.S_oeis_a086811
noncomputable section

def v1 : ℤ :=
  readCoeff 1 224 a0x0x0.val + readCoeff 1 224 b0x0x0.val

lemma verify1 : psum 1 = v1 :=
  congrArg₂ (· + ·)
    (certified (start1 true) steps1 true (by decide) (by decide) (by decide)
      testVal1 testGroup1 testCap1 a0x0x0)
    (certified (start1 true) steps1 false (by decide) (by decide) (by decide)
      testVal1 testGroup1 testCap1 b0x0x0)

def v2 : ℤ :=
  readCoeff 2 224 a2x0x0.val + readCoeff 2 224 b2x0x0.val

lemma verify2 : psum 2 = v2 :=
  congrArg₂ (· + ·)
    (certified (start2 true) steps2 true (by decide) (by decide) (by decide)
      testVal2 testGroup2 testCap2 a2x0x0)
    (certified (start2 true) steps2 false (by decide) (by decide) (by decide)
      testVal2 testGroup2 testCap2 b2x0x0)

def v4 : ℤ :=
  readCoeff 4 224 a4x0x0.val + readCoeff 4 224 b4x0x0.val

lemma verify4 : psum 4 = v4 :=
  congrArg₂ (· + ·)
    (certified (start4 true) steps4 true (by decide) (by decide) (by decide)
      testVal4 testGroup4 testCap4 a4x0x0)
    (certified (start4 true) steps4 false (by decide) (by decide) (by decide)
      testVal4 testGroup4 testCap4 b4x0x0)

def v769 : ℤ :=
  readCoeff 769 1280 a7x0x0.val + readCoeff 769 1280 b7x0x0.val

lemma verify769 : psum 769 = v769 :=
  congrArg₂ (· + ·)
    (certified (start769 true) steps769 true (by decide) (by decide) (by decide)
      testVal769 testGroup769 testCap769 a7x0x0)
    (certified (start769 true) steps769 false (by decide) (by decide) (by decide)
      testVal769 testGroup769 testCap769 b7x0x0)

def v1538 : ℤ :=
  readCoeff 1538 2360 a1x0x0.val + readCoeff 1538 2360 b1x0x0.val

lemma verify1538 : psum 1538 = v1538 :=
  congrArg₂ (· + ·)
    (certified (start1538 true) steps1538 true (by decide) (by decide) (by decide)
      testVal1538 testGroup1538 testCap1538 a1x0x0)
    (certified (start1538 true) steps1538 false (by decide) (by decide) (by decide)
      testVal1538 testGroup1538 testCap1538 b1x0x0)

def v3076 : ℤ :=
  readCoeff 3076 4560 a3x0x0.val + readCoeff 3076 4560 b3x0x0.val

lemma verify3076 : psum 3076 = v3076 :=
  congrArg₂ (· + ·)
    (certified (start3076 true) steps3076 true (by decide) (by decide) (by decide)
      testVal3076 testGroup3076 testCap3076 a3x0x0)
    (certified (start3076 true) steps3076 false (by decide) (by decide) (by decide)
      testVal3076 testGroup3076 testCap3076 b3x0x0)

def value : ℤ := -58989482333920978413926121079928833123988358427292290188212455540335607933680271010797560544388536622836532736719342425177902920124287625424025813908675452934467955307864878341515050816245279437935808643588966581993035909861951077475138728314030901189858983215280491466075934783120758701437611984759097268952598308612599058578755292675243370229310029763687196512103169131715572492954863400820335893947516449517064749112468603876250616400963360187675072154033004345392920920107907621577635437275407380559498379308022453423299429230239637738662018710864955491421293118853087491969665202115234239576315529714014025955019851448062333885005157316811375306191695048378414929654778638728884879265058832029233521726192037454933306431518963601267800356209100458822079955938078005855872400795694744404501418447042801049864415844205238582723969742700196841035081850773534450800604969338496769387979885302569869649989503593943004103311412233866080614802785392851528935035517251320736246778507394877315898969331085162809694996748315903416116279721468987434269271070823735094975948114177069128972754060652885423972331511170080388975360174670712920444631195570991427533167429299270316141098846330374038591897600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
lemma evaluate_words :
    assemble (roll (start3076 true) steps3076) v1 v2 v4 v769 v1538 v3076 = 2*value := by
  decide +kernel

theorem exact_value : b 3076 3079 = (value : ℚ) := by
  apply mul_left_cancel₀ (show (2:ℚ) ≠ 0 by norm_num)
  rw [sum_layers,verify1,verify2,verify4,verify769,verify1538,verify3076,← testGroup3076,
    evaluate_words,Int.cast_mul,Int.cast_ofNat]

lemma negative : b 3076 3079 < 0 := by
  rw [exact_value]
  exact_mod_cast (show value < 0 by decide +kernel)

end
end Moller

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a086811.main) := by
  intro h
  exact Moller.negative.not_ge (h 3076 3079 (by decide) (by norm_num) (by decide)).2

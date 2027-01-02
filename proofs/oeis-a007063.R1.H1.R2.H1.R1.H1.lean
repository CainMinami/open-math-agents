import OMAReductions.R_oeis_a007063_R1_H1_R2_H1_R1

-- Step oeis-a007063.R1.H1.R2.H1.R1.H1
-- Credit: @yi908478-oss
-- Source: https://oeis.org/A007063

/-!
The admissible (i,p) are finite but one path takes 653494467 updates.
The only data provided are checkpoints every 32768 updates. Each large
numeral lists consecutive checkpoints in base 2^32, earliest first in the
least significant lane. The kernel recomputes all intervening steps.
The diagonal is allowed to be crossed earlier: transfer only needs
agreement of the triangular and absorbing recurrences until the first hit.
-/

namespace Kim

def f0 (n x : Nat) : Nat :=
  Nat.add (Nat.mul 2 (Nat.sub n x)) (Nat.sub (Nat.mul 2 (Nat.sub x n)) 1)

def go : Nat → Nat → Nat → Nat
  | 0, _, x => x
  | t+1, n, x => go t (n+1) (f0 n x)

/-- One triangular update on all lanes at once. Bit 31 records which side
of the moving diagonal each value is on. -/
def tick (o m x : Nat) : Nat :=
  let k := Nat.shiftLeft o 31
  let l := Nat.sub k o
  let d := Nat.sub (Nat.add x k) (Nat.add m o)
  let p := Nat.land d k
  let f := Nat.shiftRight p 31
  let v := Nat.land (Nat.xor d (Nat.sub l (Nat.sub p f))) l
  Nat.lor (Nat.shiftLeft v 1) f

theorem scalar_tag (d : Nat) (hd : d < 2 ^ 32) :
    (d &&& 2 ^ 31) = if d < 2 ^ 31 then 0 else 2 ^ 31 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_two_pow]
  by_cases hi : 31 = i
  · subst i
    by_cases e : d < 2 ^ 31
    · simp only [e, if_true, Nat.testBit_lt_two_pow e, Bool.false_and, Nat.zero_testBit]
    · have ht := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (Nat.le_of_not_gt e) hd
      simp only [e, if_false, ht, Nat.testBit_two_pow, Bool.true_and]
  · split <;> simp only [Nat.testBit_two_pow,hi,decide_false,Bool.and_false,Nat.zero_testBit]

theorem scalar_compl (w : Nat) (hw : w < 2 ^ 31) :
    ((2 ^ 31 - (w + 1)) ^^^ (2 ^ 31 - 1)) = w := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_succ hw, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < 31
  · cases w.testBit i <;> simp [hi]
  · have hz := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hw
      (Nat.pow_le_pow_right (by decide : 2 > 0) (Nat.le_of_not_gt hi)))
    simp [hi,hz]

theorem scalar_fields (m x : Nat) (hm : m < 2^30) (hx : x ≤ 2*m) :
    let d := x + 2^31 - (m+1)
    let p := d &&& 2^31
    let f := p >>> 31
    let v := (d ^^^ ((2^31-1) - (p-f))) &&& (2^31-1)
    (p = 0 ∨ p = 2^31) ∧ f < 2 ∧ v < 2^31 ∧ 2*v + f = f0 m x := by
  intro d p f v
  have hd : d < 2^32 := by dsimp [d]; omega
  have pd : p = if d < 2^31 then 0 else 2^31 := scalar_tag d hd
  have defv : v = (d ^^^ ((2^31-1) - (p-f))) % 2^31 := Nat.and_two_pow_sub_one_eq_mod _ _
  have ds : d = x + 2^31 - (m+1) := rfl
  have vf : v < 2^31 := defv.symm ▸ Nat.mod_lt _ (by decide)
  refine ⟨?_,?_,vf,?_⟩
  · rw [pd]; split <;> simp
  · unfold f
    rw [pd]
    split <;> decide
  · simp only [f0,Nat.add_eq,Nat.sub_eq,Nat.mul_eq]
    by_cases lt : d < 2^31
    · have hp : p = 0 := pd.trans (if_pos lt)
      have hf : f = 0 := by unfold f; rw [hp]; decide
      have eq : d = 2^31 - ((m-x)+1) := by omega
      have hsmall : m-x < 2^31 := by omega
      rw [hp,hf,Nat.sub_zero,eq,scalar_compl _ hsmall,
          Nat.mod_eq_of_lt hsmall] at defv
      omega
    · have hp : p = 2^31 := pd.trans (if_neg lt)
      have hf : f = 1 := by unfold f; rw [hp]; decide
      have eq : d = 2^31 + (x-m-1) := by omega
      have hsmall : x-m-1 < 2^31 := by omega
      rw [hp,hf,Nat.sub_self,Nat.xor_zero,eq,Nat.add_mod_left,Nat.mod_eq_of_lt hsmall] at defv
      omega

theorem tick_one (m x : Nat) (hm : m < 2^30) (hx : x ≤ 2*m) :
    tick 1 m x = f0 m x := by
  obtain ⟨_,hf,_,he⟩ := scalar_fields m x hm hx
  simp only [tick,Nat.shiftLeft_eq',Nat.shiftRight_eq',Nat.sub_eq,Nat.add_eq,
    Nat.land_eq,Nat.lor_eq,Nat.xor_eq,show (1 : Nat) <<< 31 = 2^31 by decide]
  rw [← Nat.shiftLeft_add_eq_or_of_lt (i := 1) hf,Nat.shiftLeft_eq,Nat.mul_comm]
  exact he

/-- Append a low 32-bit lane. -/
def join (a b : Nat) := a + 4294967296 * b

theorem split (x : Nat) : x = join (x % 2^32) (x / 2^32) :=
  (Nat.mod_add_div x (2^32)).symm

theorem lo {a : Nat} (b : Nat) (ha : a < 2^32) : join a b % 2^32 = a := by
  unfold join
  omega

theorem hi {a : Nat} (b : Nat) (ha : a < 2^32) : join a b / 2^32 = b := by
  unfold join
  omega

theorem join_and {a c : Nat} (b d : Nat) (ha : a < 2^32) (hc : c < 2^32) :
    (join a b &&& join c d) = join (a &&& c) (b &&& d) := by
  conv => lhs; rw [split (join a b &&& join c d), Nat.and_mod_two_pow, Nat.and_div_two_pow, lo b ha, lo d hc, hi b ha, hi d hc]

theorem join_xor {a c : Nat} (b d : Nat) (ha : a < 2^32) (hc : c < 2^32) :
    (join a b ^^^ join c d) = join (a ^^^ c) (b ^^^ d) := by
  conv => lhs; rw [split (join a b ^^^ join c d), Nat.xor_mod_two_pow, Nat.xor_div_two_pow, lo b ha, lo d hc, hi b ha, hi d hc]

theorem join_or {a c : Nat} (b d : Nat) (ha : a < 2^32) (hc : c < 2^32) :
    (join a b ||| join c d) = join (a ||| c) (b ||| d) := by
  conv => lhs; rw [split (join a b ||| join c d), Nat.or_mod_two_pow, Nat.or_div_two_pow, lo b ha, lo d hc, hi b ha, hi d hc]

theorem join_shift {a b : Nat} (hb : b % 2^31 = 0) :
    (join a b >>> 31) = join (a >>> 31) (b >>> 31) := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  unfold join
  omega

theorem join_sub {a b c d : Nat} (h : c ≤ a) (h' : d ≤ b) :
    join a b - join c d = join (a-c) (b-d) := by
  unfold join
  omega

theorem join_add (a b c d : Nat) :
    join a b + join c d = join (a+c) (b+d) := by
  unfold join
  omega

theorem join_shl (a b n : Nat) : (join a b <<< n) = join (a <<< n) (b <<< n) := by
  simp only [join, Nat.shiftLeft_eq, Nat.add_mul, Nat.mul_assoc]

theorem tick_expand (o m x : Nat) :
    tick o m x =
    (let k := o <<< 31
     let l := k - o
     let d := x+k-(m+o)
     let p := d &&& k
     let f := p >>> 31
     let v := (d ^^^ (l-(p-f))) &&& l
     (v <<< 1) ||| f) := rfl

theorem mask_ok (o d : Nat) :
    let k := o <<< 31
    let p := d &&& k
    p - (p >>> 31) ≤ k - o ∧ p % 2^31 = 0 := by
  dsimp only
  have h := @Nat.and_le_right d (o <<< 31)
  rw [Nat.shiftRight_eq_div_pow, Nat.and_mod_two_pow]
  rw [Nat.shiftLeft_eq] at *
  have ho : o * 2^31 % 2^31 = 0 := by omega
  rw [ho, Nat.and_zero]
  omega

/-- Separation of the low lane. The upper packed difference is nonnegative,
and its selected flag bits have zero low 31 bits. Thus subtraction and
right shift preserve the lane boundary. -/
theorem tick_join (m x O M X : Nat) (hm : m < 2^30) (hx : x ≤ 2*m)
    (hM : M + O ≤ O <<< 31) :
    tick (join 1 O) (join m M) (join x X) = join (tick 1 m x) (tick O M X) := by
  simp only [tick_expand]
  let k : Nat := 1 <<< 31
  let K : Nat := O <<< 31
  let a := x + k - (m+1)
  let A := X + K - (M+O)
  let p := a &&& k
  let f := p >>> 31
  have hk : k = 2147483648 := rfl
  have ha : a < 2^32 := by unfold a; omega
  have h1 := mask_ok 1 a
  have h2 := mask_ok O A
  have hp : p ≤ k := Nat.and_le_right
  have hf : f ≤ p := by unfold f; rw [Nat.shiftRight_eq_div_pow]; omega
  have hF : ((A &&& K) >>> 31) ≤ (A &&& K) := by
    rw [Nat.shiftRight_eq_div_pow]; omega
  have hq : (a ^^^ (k - 1 - (p - f))) < 2^32 := Nat.xor_lt_two_pow ha (by omega)
  have hv := @Nat.and_le_right (a ^^^ (k - 1 - (p - f))) (k-1)
  have hu : ((a ^^^ (k - 1 - (p - f))) &&& (k-1)) <<< 1 < 2^32 := by
    rw [Nat.shiftLeft_eq]; omega
  rw [join_shl, join_sub (show 1 ≤ k by omega) (show O ≤ K by omega),
      join_add, join_add, join_sub (show m+1 ≤ x+k by omega) (show M+O ≤ X+K by omega),
      join_and _ _ ha (show k < 2^32 by omega), join_shift h2.2, join_sub hf hF,
      join_sub h1.1 h2.1, join_xor _ _ ha (show k-1-(p-f) < 2^32 by omega),
      join_and _ _ hq (show k-1 < 2^32 by omega), join_shl,
      join_or _ _ hu (show f < 2^32 by omega)]

theorem f0_bound (n x : Nat) (hx : x ≤ 2*n) : f0 n x ≤ 2*(n+1) := by
  change 2 * (n-x) + (2 * (x-n)-1) ≤ 2 * (n+1)
  omega

theorem go_add (s t m x : Nat) :
    go (s + t) m x = go t (m+s) (go s m x) := by
  induction s generalizing m x with
  | zero => simp [go]
  | succ s ih =>
    rw [Nat.succ_add, go, go, ih, show m+1+s=m+s.succ by omega]

def ones : Nat → Nat
  | 0 => 0
  | k+1 => join 1 (ones k)

def grid : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | k+1, b, m => join m (grid k b (m+b))

theorem grid_add (k b m t : Nat) :
    grid k b m + ones k * t = grid k b (m+t) := by
  induction k generalizing m with
  | zero => simp [grid, ones]
  | succ k ih =>
    rw [grid, ones, grid, show m+t+b=m+b+t by omega, ← ih]
    simp only [join, Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_assoc]
    omega

theorem grid_bound (k b m : Nat) (h : m+b*k < 2^30) :
    grid k b m + ones k ≤ ones k <<< 31 := by
  induction k generalizing m with
  | zero => simp [grid, ones]
  | succ k ih =>
    rw [Nat.mul_succ] at h
    have := ih (m+b) (by omega)
    rw [grid, ones, join_add, join_shl]
    change join _ _ ≤ join 2147483648 _
    unfold join
    omega

def sweep : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, X => X
  | t+1, O, M, X => sweep t O (Nat.add M O) (tick O M X)

theorem sweep_join (t k b m x X : Nat) (h : m+b*(k+1)+t < 2^30) (hx : x ≤ 2*m) :
    sweep t (ones (k+1)) (grid (k+1) b m) (join x X) =
      join (go t m x) (sweep t (ones k) (grid k b (m+b)) X) := by
  induction t generalizing m x X with
  | zero => rfl
  | succ t ih =>
    have hg := grid_bound k b (m+b) (by rw [Nat.mul_succ] at h; omega)
    have hm : m < 2^30 := by omega
    rw [sweep, sweep, go]
    have plus (r u : Nat) : Nat.add (grid r b u) (ones r) = grid r b (u+1) := by
      simpa using grid_add r b u 1
    rw [plus, plus, show m+b+1=m+1+b by omega]
    have hh : tick (ones (k+1)) (grid (k+1) b m) (join x X) =
        join (f0 m x) (tick (ones k) (grid k b (m+b)) X) := by
      rw [ones, grid, tick_join _ _ _ _ _ hm hx hg, tick_one m x hm hx]
    rw [hh, ih _ _ _ (by omega) (f0_bound m x hx)]

/-- The packed initial vector includes one extra checkpoint at the top.
For each lane, compare its computed endpoint with the start of the next
lane. The last checkpoint is compared directly with y. -/
def valid : Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, _, X, _, y => X % 2^32 == y
  | k+1, b, m, X, Y, y =>
    decide (X % 2^32 ≤ 2*m) && (Y % 2^32 == X / 2^32 % 2^32) &&
      valid k b (m+b) (X / 2^32) (Y / 2^32) y

theorem go_bound (b m x : Nat) (hx : x ≤ 2*m) : go b m x ≤ 2*(m+b) := by
  induction b generalizing m x with
  | zero => exact hx
  | succ b ih =>
    rw [go, show m+b.succ = m+1+b by omega]
    exact ih _ _ (f0_bound m x hx)

theorem chain (k b m X y : Nat) (hm : m+b*k+b < 2^30)
    (h : valid k b m X (sweep b (ones k) (grid k b m) X) y = true) :
    go (b*k) m (X % 2^32) = y := by
  induction k generalizing m X with
  | zero => simpa [go, valid] using h
  | succ k ih =>
    rw [valid, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨hx,he⟩,ht⟩ := h
    have hh : sweep b (ones (k+1)) (grid (k+1) b m) X =
      join (go b m (X % 2^32)) (sweep b (ones k) (grid k b (m+b)) (X / 2^32)) := by
      conv => lhs; arg 4; rw [split X]
      exact sweep_join b k b m _ _ hm hx
    have hu : go b m (X % 2^32) < 2^32 := by
      have := go_bound b m _ hx
      omega
    rw [hh, lo _ hu] at he
    rw [hh, hi _ hu] at ht
    rw [Nat.mul_succ] at hm
    rw [Nat.mul_succ, Nat.add_comm, go_add, he]
    exact ih _ _ (by omega) ht

theorem sweep_add (s t o m x : Nat) :
    sweep (s+t) o m x = sweep t o (m+o*s) (sweep s o m x) := by
  induction s generalizing m x with
  | zero => simp [sweep]
  | succ s ih =>
    rw [Nat.succ_add, sweep, sweep, ih, Nat.mul_succ, Nat.add_eq,
      show m+o+o*s=m+(o*s+o) by omega]

def fast : Nat → Nat → Nat → Nat → Nat
  | 0, o, m, x => tick o m x
  | i+1, o, m, x => fast i o (Nat.add m (Nat.shiftLeft o i)) (fast i o m x)

theorem fast_spec (i o m x : Nat) :
    fast i o m x = sweep (2^i) o m x := by
  induction i generalizing m x with
  | zero => rfl
  | succ i ih =>
    rw [fast, Nat.pow_succ, Nat.mul_two, sweep_add, ih, ih]
    simp only [Nat.add_eq, Nat.shiftLeft_eq', Nat.shiftLeft_eq]

def verify (k i m x X y : Nat) : Bool :=
  let b := 2^i
  decide (m+b*k+b < 2^30) && (X % 2^32 == x) &&
    valid k b m X (fast i (ones k) (grid k b m) X) y

theorem verified (k i m x X y : Nat) (h : verify k i m x X y = true) :
    go (2^i*k) m x = y := by
  simp only [verify, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, fast_spec] at h
  rw [← h.1.2]
  exact chain k _ _ X _ h.1.1 h.2

def short : Nat → Nat → Nat → Nat
  | 0, m, x => f0 m x
  | i+1, m, x => short i (Nat.add m (Nat.shiftLeft 1 i)) (short i m x)

theorem short_spec (i m x : Nat) : short i m x = go (2^i) m x := by
  induction i generalizing m x with
  | zero => rfl
  | succ i ih =>
    rw [short, Nat.pow_succ, Nat.mul_two, go_add, ih, ih]
    simp only [Nat.add_eq, Nat.shiftLeft_eq', Nat.shiftLeft_eq, Nat.one_mul]

def rest : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, x => x
  | i+1, t, m, x =>
    if t < 2^i then rest i t m x else rest i (t-2^i) (m+2^i) (short i m x)

theorem rest_spec (i t m x : Nat) (h : t < 2^i) : rest i t m x = go t m x := by
  induction i generalizing t m x with
  | zero =>
    rw [Nat.pow_zero] at h
    have : t = 0 := by omega
    rw [this]; rfl
  | succ i ih =>
    rw [Nat.pow_succ] at h
    rw [rest]
    split
    · exact ih _ _ _ (by omega)
    · rw [ih _ _ _ (by omega), short_spec, ← go_add, show 2^i + (t-2^i)=t by omega]

theorem finish_hit (m x t : Nat) (h : t < 2^15 ∧ rest 15 t m x = m+t) :
    ∃ s, go s m x = m+s :=
  ⟨t, (rest_spec 15 t m x h.1).symm.trans h.2⟩

theorem prepend_hit {t m x y : Nat} (h : go t m x = y)
    (h' : ∃ s, go s (m+t) y = (m+t)+s) : ∃ s, go s m x = m+s := by
  obtain ⟨s,hs⟩ := h'
  exact ⟨t+s, by rw [go_add,h,hs,Nat.add_assoc]⟩

theorem hit1_1 : ∃ t : Nat, go t 1 1 = 1 + t :=
  finish_hit 1 1 0 (by decide +kernel)

theorem hit2_1 : ∃ t : Nat, go t 2 3 = 2 + t :=
  finish_hit 2 3 2 (by decide +kernel)

theorem hit2_2 : ∃ t : Nat, go t 2 2 = 2 + t :=
  finish_hit 2 2 0 (by decide +kernel)

theorem hit2_3 : ∃ t : Nat, go t 2 1 = 2 + t :=
  finish_hit 2 1 23 (by decide +kernel)

theorem hit3_1 : ∃ t : Nat, go t 3 5 = 3 + t :=
  finish_hit 3 5 3 (by decide +kernel)

theorem hit3_2 : ∃ t : Nat, go t 3 4 = 3 + t :=
  finish_hit 3 4 19 (by decide +kernel)

theorem hit3_3 : ∃ t : Nat, go t 3 3 = 3 + t :=
  finish_hit 3 3 0 (by decide +kernel)

theorem hit4_1 : ∃ t : Nat, go t 4 7 = 4 + t :=
  finish_hit 4 7 1 (by decide +kernel)

theorem hit4_2 : ∃ t : Nat, go t 4 6 = 4 + t :=
  finish_hit 4 6 6 (by decide +kernel)

theorem hit4_3 : ∃ t : Nat, go t 4 5 = 4 + t :=
  finish_hit 4 5 4 (by decide +kernel)

theorem hit5_1 : ∃ t : Nat, go t 5 9 = 5 + t :=
  finish_hit 5 9 39 (by decide +kernel)

theorem hit5_2 : ∃ t : Nat, go t 5 8 = 5 + t :=
  finish_hit 5 8 78 (by decide +kernel)

theorem hit5_3 : ∃ t : Nat, go t 5 7 = 5 + t :=
  finish_hit 5 7 27 (by decide +kernel)

theorem hit6_1 : ∃ t : Nat, go t 6 11 = 6 + t :=
  finish_hit 6 11 60 (by decide +kernel)

theorem hit6_2 : ∃ t : Nat, go t 6 10 = 6 + t :=
  finish_hit 6 10 1 (by decide +kernel)

theorem hit6_3 : ∃ t : Nat, go t 6 9 = 6 + t :=
  finish_hit 6 9 8 (by decide +kernel)

set_option maxRecDepth 8192 in
theorem seg7_1_0 : go 32768 7 13 = 11806 :=
  verified 1 15 7 13 0x2e1e0000000d 11806 (by decide +kernel)
theorem hit7_1 : ∃ t : Nat, go t 7 13 = 7 + t :=
  prepend_hit seg7_1_0 <|
  finish_hit 32775 11806 16820 (by decide +kernel)

theorem hit7_2 : ∃ t : Nat, go t 7 12 = 7 + t :=
  finish_hit 7 12 4 (by decide +kernel)

theorem hit7_3 : ∃ t : Nat, go t 7 11 = 7 + t :=
  finish_hit 7 11 162 (by decide +kernel)

theorem hit8_1 : ∃ t : Nat, go t 8 15 = 8 + t :=
  finish_hit 8 15 8 (by decide +kernel)

theorem hit8_2 : ∃ t : Nat, go t 8 14 = 8 + t :=
  finish_hit 8 14 61 (by decide +kernel)

theorem hit8_3 : ∃ t : Nat, go t 8 13 = 8 + t :=
  finish_hit 8 13 1 (by decide +kernel)

theorem hit9_1 : ∃ t : Nat, go t 9 17 = 9 + t :=
  finish_hit 9 17 34 (by decide +kernel)

theorem hit9_2 : ∃ t : Nat, go t 9 16 = 9 + t :=
  finish_hit 9 16 3 (by decide +kernel)

theorem hit9_3 : ∃ t : Nat, go t 9 15 = 9 + t :=
  finish_hit 9 15 15 (by decide +kernel)

theorem hit10_1 : ∃ t : Nat, go t 10 19 = 10 + t :=
  finish_hit 10 19 5 (by decide +kernel)

theorem hit10_2 : ∃ t : Nat, go t 10 18 = 10 + t :=
  finish_hit 10 18 7588 (by decide +kernel)

theorem hit10_3 : ∃ t : Nat, go t 10 17 = 10 + t :=
  finish_hit 10 17 37 (by decide +kernel)

theorem hit11_1 : ∃ t : Nat, go t 11 21 = 11 + t :=
  finish_hit 11 21 2 (by decide +kernel)

theorem hit11_2 : ∃ t : Nat, go t 11 20 = 11 + t :=
  finish_hit 11 20 98 (by decide +kernel)

theorem hit11_3 : ∃ t : Nat, go t 11 19 = 11 + t :=
  finish_hit 11 19 122 (by decide +kernel)

theorem hit12_1 : ∃ t : Nat, go t 12 23 = 12 + t :=
  finish_hit 12 23 21 (by decide +kernel)

theorem hit12_2 : ∃ t : Nat, go t 12 22 = 12 + t :=
  finish_hit 12 22 7 (by decide +kernel)

theorem hit12_3 : ∃ t : Nat, go t 12 21 = 12 + t :=
  finish_hit 12 21 186 (by decide +kernel)

theorem hit13_1 : ∃ t : Nat, go t 13 25 = 13 + t :=
  finish_hit 13 25 45 (by decide +kernel)

theorem hit13_2 : ∃ t : Nat, go t 13 24 = 13 + t :=
  finish_hit 13 24 10 (by decide +kernel)

theorem hit13_3 : ∃ t : Nat, go t 13 23 = 13 + t :=
  finish_hit 13 23 5 (by decide +kernel)

set_option maxRecDepth 8192 in
theorem seg14_1_0 : go 65536 14 27 = 88655 :=
  verified 2 15 14 27 0x15a4f0000f1f10000001b 88655 (by decide +kernel)
theorem hit14_1 : ∃ t : Nat, go t 14 27 = 14 + t :=
  prepend_hit seg14_1_0 <|
  finish_hit 65550 88655 27617 (by decide +kernel)

theorem hit14_2 : ∃ t : Nat, go t 14 26 = 14 + t :=
  finish_hit 14 26 46 (by decide +kernel)

theorem hit14_3 : ∃ t : Nat, go t 14 25 = 14 + t :=
  finish_hit 14 25 51 (by decide +kernel)

theorem hit15_1 : ∃ t : Nat, go t 15 29 = 15 + t :=
  finish_hit 15 29 1508 (by decide +kernel)

theorem hit15_2 : ∃ t : Nat, go t 15 28 = 15 + t :=
  finish_hit 15 28 2 (by decide +kernel)

theorem hit15_3 : ∃ t : Nat, go t 15 27 = 15 + t :=
  finish_hit 15 27 53 (by decide +kernel)

theorem hit16_1 : ∃ t : Nat, go t 16 31 = 16 + t :=
  finish_hit 16 31 4 (by decide +kernel)

theorem hit16_2 : ∃ t : Nat, go t 16 30 = 16 + t :=
  finish_hit 16 30 59 (by decide +kernel)

theorem hit16_3 : ∃ t : Nat, go t 16 29 = 16 + t :=
  finish_hit 16 29 23 (by decide +kernel)

theorem hit17_1 : ∃ t : Nat, go t 17 33 = 17 + t :=
  finish_hit 17 33 100 (by decide +kernel)

theorem hit17_2 : ∃ t : Nat, go t 17 32 = 17 + t :=
  finish_hit 17 32 17 (by decide +kernel)

theorem hit17_3 : ∃ t : Nat, go t 17 31 = 17 + t :=
  finish_hit 17 31 82 (by decide +kernel)

theorem hit18_1 : ∃ t : Nat, go t 18 35 = 18 + t :=
  finish_hit 18 35 33 (by decide +kernel)

set_option maxRecDepth 8192 in
theorem seg18_2_0 : go 32768 18 34 = 9861 :=
  verified 1 15 18 34 0x268500000022 9861 (by decide +kernel)
theorem hit18_2 : ∃ t : Nat, go t 18 34 = 18 + t :=
  prepend_hit seg18_2_0 <|
  finish_hit 32786 9861 25597 (by decide +kernel)

theorem hit18_3 : ∃ t : Nat, go t 18 33 = 18 + t :=
  finish_hit 18 33 105 (by decide +kernel)

theorem hit19_1 : ∃ t : Nat, go t 19 37 = 19 + t :=
  finish_hit 19 37 7 (by decide +kernel)

theorem hit19_2 : ∃ t : Nat, go t 19 36 = 19 + t :=
  finish_hit 19 36 12 (by decide +kernel)

theorem hit19_3 : ∃ t : Nat, go t 19 35 = 19 + t :=
  finish_hit 19 35 2 (by decide +kernel)

theorem hit20_1 : ∃ t : Nat, go t 20 39 = 20 + t :=
  finish_hit 20 39 21 (by decide +kernel)

theorem hit20_2 : ∃ t : Nat, go t 20 38 = 20 + t :=
  finish_hit 20 38 3256 (by decide +kernel)

theorem hit20_3 : ∃ t : Nat, go t 20 37 = 20 + t :=
  finish_hit 20 37 152 (by decide +kernel)

theorem hit21_1 : ∃ t : Nat, go t 21 41 = 21 + t :=
  finish_hit 21 41 98 (by decide +kernel)

theorem hit21_2 : ∃ t : Nat, go t 21 40 = 21 + t :=
  finish_hit 21 40 888 (by decide +kernel)

theorem hit21_3 : ∃ t : Nat, go t 21 39 = 21 + t :=
  finish_hit 21 39 7 (by decide +kernel)

theorem hit22_1 : ∃ t : Nat, go t 22 43 = 22 + t :=
  finish_hit 22 43 35 (by decide +kernel)

theorem hit22_2 : ∃ t : Nat, go t 22 42 = 22 + t :=
  finish_hit 22 42 508 (by decide +kernel)

theorem hit22_3 : ∃ t : Nat, go t 22 41 = 22 + t :=
  finish_hit 22 41 5 (by decide +kernel)

theorem hit23_1 : ∃ t : Nat, go t 23 45 = 23 + t :=
  finish_hit 23 45 30 (by decide +kernel)

theorem hit23_2 : ∃ t : Nat, go t 23 44 = 23 + t :=
  finish_hit 23 44 456 (by decide +kernel)

theorem hit23_3 : ∃ t : Nat, go t 23 43 = 23 + t :=
  finish_hit 23 43 7 (by decide +kernel)

theorem hit24_1 : ∃ t : Nat, go t 24 47 = 24 + t :=
  finish_hit 24 47 11 (by decide +kernel)

theorem hit24_2 : ∃ t : Nat, go t 24 46 = 24 + t :=
  finish_hit 24 46 199 (by decide +kernel)

set_option maxRecDepth 8192 in
theorem seg24_3_0 : go 163840 24 45 = 242160 :=
  verified 5 15 24 45 0x3b1f0000054f600010a1b0000735f0000e6670000002d 242160 (by decide +kernel)
theorem hit24_3 : ∃ t : Nat, go t 24 45 = 24 + t :=
  prepend_hit seg24_3_0 <|
  finish_hit 163864 242160 17529 (by decide +kernel)

theorem hit25_1 : ∃ t : Nat, go t 25 49 = 25 + t :=
  finish_hit 25 49 88 (by decide +kernel)

theorem hit25_2 : ∃ t : Nat, go t 25 48 = 25 + t :=
  finish_hit 25 48 72 (by decide +kernel)

theorem hit25_3 : ∃ t : Nat, go t 25 47 = 25 + t :=
  finish_hit 25 47 30 (by decide +kernel)

theorem hit26_1 : ∃ t : Nat, go t 26 51 = 26 + t :=
  finish_hit 26 51 3 (by decide +kernel)

theorem hit26_2 : ∃ t : Nat, go t 26 50 = 26 + t :=
  finish_hit 26 50 231 (by decide +kernel)

theorem hit26_3 : ∃ t : Nat, go t 26 49 = 26 + t :=
  finish_hit 26 49 213 (by decide +kernel)

theorem hit27_1 : ∃ t : Nat, go t 27 53 = 27 + t :=
  finish_hit 27 53 9 (by decide +kernel)

theorem hit27_2 : ∃ t : Nat, go t 27 52 = 27 + t :=
  finish_hit 27 52 3851 (by decide +kernel)

theorem hit27_3 : ∃ t : Nat, go t 27 51 = 27 + t :=
  finish_hit 27 51 16623 (by decide +kernel)

theorem hit28_1 : ∃ t : Nat, go t 28 55 = 28 + t :=
  finish_hit 28 55 21 (by decide +kernel)

theorem hit28_2 : ∃ t : Nat, go t 28 54 = 28 + t :=
  finish_hit 28 54 31 (by decide +kernel)

theorem hit28_3 : ∃ t : Nat, go t 28 53 = 28 + t :=
  finish_hit 28 53 76 (by decide +kernel)

theorem hit29_1 : ∃ t : Nat, go t 29 57 = 29 + t :=
  finish_hit 29 57 168 (by decide +kernel)

theorem hit29_2 : ∃ t : Nat, go t 29 56 = 29 + t :=
  finish_hit 29 56 13 (by decide +kernel)

theorem hit29_3 : ∃ t : Nat, go t 29 55 = 29 + t :=
  finish_hit 29 55 17 (by decide +kernel)

theorem hit30_1 : ∃ t : Nat, go t 30 59 = 30 + t :=
  finish_hit 30 59 32 (by decide +kernel)

theorem hit30_2 : ∃ t : Nat, go t 30 58 = 30 + t :=
  finish_hit 30 58 516 (by decide +kernel)

theorem hit30_3 : ∃ t : Nat, go t 30 57 = 30 + t :=
  finish_hit 30 57 43 (by decide +kernel)

theorem hit31_1 : ∃ t : Nat, go t 31 61 = 31 + t :=
  finish_hit 31 61 19 (by decide +kernel)

theorem hit31_2 : ∃ t : Nat, go t 31 60 = 31 + t :=
  finish_hit 31 60 23 (by decide +kernel)

theorem hit31_3 : ∃ t : Nat, go t 31 59 = 31 + t :=
  finish_hit 31 59 15772 (by decide +kernel)

theorem hit32_1 : ∃ t : Nat, go t 32 63 = 32 + t :=
  finish_hit 32 63 5408 (by decide +kernel)

theorem hit32_2 : ∃ t : Nat, go t 32 62 = 32 + t :=
  finish_hit 32 62 88 (by decide +kernel)

theorem hit32_3 : ∃ t : Nat, go t 32 61 = 32 + t :=
  finish_hit 32 61 485 (by decide +kernel)

theorem hit33_1 : ∃ t : Nat, go t 33 65 = 33 + t :=
  finish_hit 33 65 7 (by decide +kernel)

theorem hit33_2 : ∃ t : Nat, go t 33 64 = 33 + t :=
  finish_hit 33 64 70 (by decide +kernel)

theorem hit33_3 : ∃ t : Nat, go t 33 63 = 33 + t :=
  finish_hit 33 63 5 (by decide +kernel)

theorem hit34_1 : ∃ t : Nat, go t 34 67 = 34 + t :=
  finish_hit 34 67 88 (by decide +kernel)

theorem hit34_2 : ∃ t : Nat, go t 34 66 = 34 + t :=
  finish_hit 34 66 3 (by decide +kernel)

theorem hit34_3 : ∃ t : Nat, go t 34 65 = 34 + t :=
  finish_hit 34 65 452 (by decide +kernel)

theorem hit35_1 : ∃ t : Nat, go t 35 69 = 35 + t :=
  finish_hit 35 69 1420 (by decide +kernel)

theorem hit35_2 : ∃ t : Nat, go t 35 68 = 35 + t :=
  finish_hit 35 68 158 (by decide +kernel)

theorem hit35_3 : ∃ t : Nat, go t 35 67 = 35 + t :=
  finish_hit 35 67 60 (by decide +kernel)

set_option maxRecDepth 8192 in
theorem seg36_1_0 : go 262144 36 71 = 364209 :=
  verified 8 15 36 71 0x58eb100058dba00011c2b0000a3cf00031e100002989e0000c7a10000260e00000047 364209 (by decide +kernel)
theorem hit36_1 : ∃ t : Nat, go t 36 71 = 36 + t :=
  prepend_hit seg36_1_0 <|
  finish_hit 262180 364209 8006 (by decide +kernel)

theorem hit36_2 : ∃ t : Nat, go t 36 70 = 36 + t :=
  finish_hit 36 70 1014 (by decide +kernel)

theorem hit36_3 : ∃ t : Nat, go t 36 69 = 36 + t :=
  finish_hit 36 69 106 (by decide +kernel)

theorem hit37_1 : ∃ t : Nat, go t 37 73 = 37 + t :=
  finish_hit 37 73 121 (by decide +kernel)

theorem hit37_2 : ∃ t : Nat, go t 37 72 = 37 + t :=
  finish_hit 37 72 26 (by decide +kernel)

theorem hit37_3 : ∃ t : Nat, go t 37 71 = 37 + t :=
  finish_hit 37 71 2282 (by decide +kernel)

theorem hit38_1 : ∃ t : Nat, go t 38 75 = 38 + t :=
  finish_hit 38 75 113 (by decide +kernel)

theorem hit38_2 : ∃ t : Nat, go t 38 74 = 38 + t :=
  finish_hit 38 74 3793 (by decide +kernel)

theorem hit38_3 : ∃ t : Nat, go t 38 73 = 38 + t :=
  finish_hit 38 73 80 (by decide +kernel)

theorem hit39_1 : ∃ t : Nat, go t 39 77 = 39 + t :=
  finish_hit 39 77 9 (by decide +kernel)

theorem hit39_2 : ∃ t : Nat, go t 39 76 = 39 + t :=
  finish_hit 39 76 48 (by decide +kernel)

theorem hit39_3 : ∃ t : Nat, go t 39 75 = 39 + t :=
  finish_hit 39 75 375 (by decide +kernel)

theorem hit40_1 : ∃ t : Nat, go t 40 79 = 40 + t :=
  finish_hit 40 79 154 (by decide +kernel)

theorem hit40_2 : ∃ t : Nat, go t 40 78 = 40 + t :=
  finish_hit 40 78 350 (by decide +kernel)

theorem hit40_3 : ∃ t : Nat, go t 40 77 = 40 + t :=
  finish_hit 40 77 152 (by decide +kernel)

theorem hit41_1 : ∃ t : Nat, go t 41 81 = 41 + t :=
  finish_hit 41 81 55 (by decide +kernel)

theorem hit41_2 : ∃ t : Nat, go t 41 80 = 41 + t :=
  finish_hit 41 80 57 (by decide +kernel)

theorem hit41_3 : ∃ t : Nat, go t 41 79 = 41 + t :=
  finish_hit 41 79 15 (by decide +kernel)

theorem hit42_1 : ∃ t : Nat, go t 42 83 = 42 + t :=
  finish_hit 42 83 37 (by decide +kernel)

theorem hit42_2 : ∃ t : Nat, go t 42 82 = 42 + t :=
  finish_hit 42 82 1828 (by decide +kernel)

theorem hit42_3 : ∃ t : Nat, go t 42 81 = 42 + t :=
  finish_hit 42 81 3 (by decide +kernel)

theorem hit43_1 : ∃ t : Nat, go t 43 85 = 43 + t :=
  finish_hit 43 85 323 (by decide +kernel)

theorem hit43_2 : ∃ t : Nat, go t 43 84 = 43 + t :=
  finish_hit 43 84 42 (by decide +kernel)

theorem hit43_3 : ∃ t : Nat, go t 43 83 = 43 + t :=
  finish_hit 43 83 168 (by decide +kernel)

theorem hit44_1 : ∃ t : Nat, go t 44 87 = 44 + t :=
  finish_hit 44 87 88 (by decide +kernel)

theorem hit44_2 : ∃ t : Nat, go t 44 86 = 44 + t :=
  finish_hit 44 86 4412 (by decide +kernel)

theorem hit44_3 : ∃ t : Nat, go t 44 85 = 44 + t :=
  finish_hit 44 85 36 (by decide +kernel)

theorem hit45_1 : ∃ t : Nat, go t 45 89 = 45 + t :=
  finish_hit 45 89 427 (by decide +kernel)

theorem hit45_2 : ∃ t : Nat, go t 45 88 = 45 + t :=
  finish_hit 45 88 177 (by decide +kernel)

theorem hit45_3 : ∃ t : Nat, go t 45 87 = 45 + t :=
  finish_hit 45 87 8442 (by decide +kernel)

theorem hit46_1 : ∃ t : Nat, go t 46 91 = 46 + t :=
  finish_hit 46 91 361 (by decide +kernel)

theorem hit46_2 : ∃ t : Nat, go t 46 90 = 46 + t :=
  finish_hit 46 90 80 (by decide +kernel)

theorem hit46_3 : ∃ t : Nat, go t 46 89 = 46 + t :=
  finish_hit 46 89 217 (by decide +kernel)

theorem hit47_1 : ∃ t : Nat, go t 47 93 = 47 + t :=
  finish_hit 47 93 3990 (by decide +kernel)

theorem hit47_2 : ∃ t : Nat, go t 47 92 = 47 + t :=
  finish_hit 47 92 5 (by decide +kernel)

set_option maxRecDepth 8192 in
theorem seg47_3_0 : go 65536 47 91 = 87557 :=
  verified 2 15 47 91 0x1560500003bc40000005b 87557 (by decide +kernel)
theorem hit47_3 : ∃ t : Nat, go t 47 91 = 47 + t :=
  prepend_hit seg47_3_0 <|
  finish_hit 65583 87557 1019 (by decide +kernel)

theorem hit48_1 : ∃ t : Nat, go t 48 95 = 48 + t :=
  finish_hit 48 95 10034 (by decide +kernel)

theorem hit48_2 : ∃ t : Nat, go t 48 94 = 48 + t :=
  finish_hit 48 94 16 (by decide +kernel)

theorem hit48_3 : ∃ t : Nat, go t 48 93 = 48 + t :=
  finish_hit 48 93 142 (by decide +kernel)

theorem hit49_1 : ∃ t : Nat, go t 49 97 = 49 + t :=
  finish_hit 49 97 265 (by decide +kernel)

theorem hit49_2 : ∃ t : Nat, go t 49 96 = 49 + t :=
  finish_hit 49 96 90 (by decide +kernel)

theorem hit49_3 : ∃ t : Nat, go t 49 95 = 49 + t :=
  finish_hit 49 95 131 (by decide +kernel)

theorem hit50_1 : ∃ t : Nat, go t 50 99 = 50 + t :=
  finish_hit 50 99 1656 (by decide +kernel)

set_option maxRecDepth 8192 in
theorem seg50_2_0 : go 6291456 50 98 = 4055640 :=
  verified 192 15 50 98 0x3de25800019f530051681500b34f53004dfd84001c7d370023a9cf006f053100357fa900a036200050b099005388d30071a53d0037fa6000383c69009c83d00077df0500417b1b0067ae36008c1f89009601280086a0030001c8f9001960f80094c7fc00a598b2009223e600669210000f0078004a32f8006b88b60094b671001a1476009a85ec0043782b0031f9530057d2100005a7390025a6e5000fd1170060f507005c23d300883463006927ca0065e187001c2dc2005e2e3200768609008b99fd0079244d005f7094002d417e00720b12002ba1e7004a6450005f446f00583b36006ac159003633e8007880f6004e8e330028dde30000dffd0039be6a00076bdc000485b100653073003b6813007723c40031d712005b35f800443df9004018f70028859f0066fd8d006bff7e0047a006005f620f002e00420003f0fb00490ca500638f290013710100159c310038c5e2005aa1ec004d111200158eeb0025bfd7001c826b005a78a300600f7d0020f9c600601e3c0029133a001be3ee001c988d003217e2000a91c70039eabd0001dee9004b1fc4002e92c4002fc63c00566f2f000ddcef000db445001ba54d002cb7b3003ca8ab004150cd00205b4e0026921e002ab0a300350f17003eb833001d143600049f760034de830014ddcb003b4133001d9f7500445e04001f883f002665690022ed590018f7020030193a00076bd10015c486002f26f800098296000a9e0d0036cec50032b7e80017d28c0000550f0004fabc001766a100013847000767e0001d936e002260a9002bc9e50008ccb5000f1203000a7c1a0014f84c000f40b700147b920011415d00102dec000be2ed0026f2bb0025a3ff00178c4a00134aae001381ae001a566e001dd174000dd3920012103500104d71000f0b1f001b1e48000f54ef00066c9e00046c560014ce0900138180001566df0009959f0003994b000fc37f000c9d0e000acb620007d49a0008f7fc0004e066000218f60001cdd90000b08800017e9f0008941b00011d8a000590d0000387bd0002d12500005f2d0001d59b000174e50000c6a600000062 4055640 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg50_2_1 : go 2457600 6291506 4055640 = 8010670 :=
  verified 75 15 6291506 4055640 0x7a3bae01086b5400dd02bb0000ab540029090800b1eec500c7e62701000df7005c9cb600d7900b0027c6c500fb8d58003dbb220035ec8200519a87009a1c9f00c0c7b1006f4dd0008f1cc500958294004d8ad70016b55800377cc10075aa5200f0f22000ad2877007e0a78002ed0e30025a70b00e4819700a85f410073118800392b7700cea6bf005ca5fe001cf25500d5583d0086386e008a24a8002c26ba006ae34d0054e8840061c52f008065c5007b1987006d61f90010d10c00bf8e64000dad61005a6d700060a0ac009a7fcb00ba1e81008281b20019fc8d007a4f230016e30e002a034f007df32800cbfc6c00a2eb8700b491510023818d0043a658005b36c50073f2580098510600504de300a574fc005fd34400918ce9009f949b0010fad200327ecf005eec57003de258 8010670 (by decide +kernel)
theorem hit50_2 : ∃ t : Nat, go t 50 98 = 50 + t :=
  prepend_hit seg50_2_0 <|
  prepend_hit seg50_2_1 <|
  finish_hit 8749106 8010670 16136 (by decide +kernel)

theorem hit50_3 : ∃ t : Nat, go t 50 97 = 50 + t :=
  finish_hit 50 97 17 (by decide +kernel)

theorem hit51_1 : ∃ t : Nat, go t 51 101 = 51 + t :=
  finish_hit 51 101 39 (by decide +kernel)

set_option maxRecDepth 8192 in
theorem seg51_2_0 : go 163840 51 100 = 111627 :=
  verified 5 15 51 100 0x1b40b00024311000248ce0001879200003c9c00000064 111627 (by decide +kernel)
theorem hit51_2 : ∃ t : Nat, go t 51 100 = 51 + t :=
  prepend_hit seg51_2_0 <|
  finish_hit 163891 111627 4452 (by decide +kernel)

theorem hit51_3 : ∃ t : Nat, go t 51 99 = 51 + t :=
  finish_hit 51 99 1668 (by decide +kernel)

theorem hit52_1 : ∃ t : Nat, go t 52 103 = 52 + t :=
  finish_hit 52 103 248 (by decide +kernel)

theorem hit52_2 : ∃ t : Nat, go t 52 102 = 52 + t :=
  finish_hit 52 102 77 (by decide +kernel)

theorem hit52_3 : ∃ t : Nat, go t 52 101 = 52 + t :=
  finish_hit 52 101 1245 (by decide +kernel)

theorem hit53_1 : ∃ t : Nat, go t 53 105 = 53 + t :=
  finish_hit 53 105 87 (by decide +kernel)

theorem hit53_2 : ∃ t : Nat, go t 53 104 = 53 + t :=
  finish_hit 53 104 36 (by decide +kernel)

theorem hit53_3 : ∃ t : Nat, go t 53 103 = 53 + t :=
  finish_hit 53 103 167 (by decide +kernel)

theorem hit54_1 : ∃ t : Nat, go t 54 107 = 54 + t :=
  finish_hit 54 107 28 (by decide +kernel)

theorem hit54_2 : ∃ t : Nat, go t 54 106 = 54 + t :=
  finish_hit 54 106 124 (by decide +kernel)

theorem hit54_3 : ∃ t : Nat, go t 54 105 = 54 + t :=
  finish_hit 54 105 17 (by decide +kernel)

theorem hit55_1 : ∃ t : Nat, go t 55 109 = 55 + t :=
  finish_hit 55 109 129 (by decide +kernel)

theorem hit55_2 : ∃ t : Nat, go t 55 108 = 55 + t :=
  finish_hit 55 108 50 (by decide +kernel)

theorem hit55_3 : ∃ t : Nat, go t 55 107 = 55 + t :=
  finish_hit 55 107 33 (by decide +kernel)

theorem hit56_1 : ∃ t : Nat, go t 56 111 = 56 + t :=
  finish_hit 56 111 22 (by decide +kernel)

theorem hit56_2 : ∃ t : Nat, go t 56 110 = 56 + t :=
  finish_hit 56 110 16 (by decide +kernel)

theorem hit56_3 : ∃ t : Nat, go t 56 109 = 56 + t :=
  finish_hit 56 109 233 (by decide +kernel)

theorem hit57_1 : ∃ t : Nat, go t 57 113 = 57 + t :=
  finish_hit 57 113 4 (by decide +kernel)

theorem hit57_2 : ∃ t : Nat, go t 57 112 = 57 + t :=
  finish_hit 57 112 2710 (by decide +kernel)

theorem hit57_3 : ∃ t : Nat, go t 57 111 = 57 + t :=
  finish_hit 57 111 337 (by decide +kernel)

theorem hit58_1 : ∃ t : Nat, go t 58 115 = 58 + t :=
  finish_hit 58 115 66 (by decide +kernel)

theorem hit58_2 : ∃ t : Nat, go t 58 114 = 58 + t :=
  finish_hit 58 114 113 (by decide +kernel)

theorem hit58_3 : ∃ t : Nat, go t 58 113 = 58 + t :=
  finish_hit 58 113 502 (by decide +kernel)

theorem hit59_1 : ∃ t : Nat, go t 59 117 = 59 + t :=
  finish_hit 59 117 11 (by decide +kernel)

theorem hit59_2 : ∃ t : Nat, go t 59 116 = 59 + t :=
  finish_hit 59 116 392 (by decide +kernel)

set_option maxRecDepth 8192 in
theorem seg59_3_0 : go 3571712 59 115 = 338687 :=
  verified 109 15 59 115 0x52aff005851db0028034f0064cbb8003aa10d005395a20035bb4c005d6751005ad737001be5f7004c57b4000254630049fca4004aea49001cb2eb00365277000e5cd400137f25004ac5f200049dad0010c41b002a5206003556260009145a0048022900397c8b00322623001277fb004e2362004081ac004d16e50004a1ac0014183a000e98fb001b2fa40016afac003c75290045101300177dc6001750bf001bbac00032735000403914002a3329001ca08100048417001245430005bd98003167f2000c18660033f7e8001b42bb0033c02a0010d5d4001d97a5002cef630002990a0001f7a500082773002186fb001241d60028b38a0012951d0021b3de002535a000218560001ac31c00112421000e4dc50009fdb50024efd6001229b1000917af0009ac6c000a8cfd0001d5cc001a06fa0007f06200133576000ae108000ec3e5000eaa7a000d96ce0018b9690011cbad0006a1e1001545ee000026100001c8510013dc37000aa0a800107879000d6a3e0006c55200090a7500044f9b000949a600042d3a000497050001b061000388660004e6fb00051d770001786500001f410000394600018bc4000039d10000632000000073 338687 (by decide +kernel)
theorem hit59_3 : ∃ t : Nat, go t 59 115 = 59 + t :=
  prepend_hit seg59_3_0 <|
  finish_hit 3571771 338687 4563 (by decide +kernel)

theorem hit60_1 : ∃ t : Nat, go t 60 119 = 60 + t :=
  finish_hit 60 119 41 (by decide +kernel)

theorem hit60_2 : ∃ t : Nat, go t 60 118 = 60 + t :=
  finish_hit 60 118 170 (by decide +kernel)

theorem hit60_3 : ∃ t : Nat, go t 60 117 = 60 + t :=
  finish_hit 60 117 508 (by decide +kernel)

theorem hit61_1 : ∃ t : Nat, go t 61 121 = 61 + t :=
  finish_hit 61 121 142 (by decide +kernel)

theorem hit61_2 : ∃ t : Nat, go t 61 120 = 61 + t :=
  finish_hit 61 120 16291 (by decide +kernel)

theorem hit61_3 : ∃ t : Nat, go t 61 119 = 61 + t :=
  finish_hit 61 119 246 (by decide +kernel)

theorem hit62_1 : ∃ t : Nat, go t 62 123 = 62 + t :=
  finish_hit 62 123 645 (by decide +kernel)

theorem hit62_2 : ∃ t : Nat, go t 62 122 = 62 + t :=
  finish_hit 62 122 3739 (by decide +kernel)

theorem hit62_3 : ∃ t : Nat, go t 62 121 = 62 + t :=
  finish_hit 62 121 1707 (by decide +kernel)

theorem hit63_1 : ∃ t : Nat, go t 63 125 = 63 + t :=
  finish_hit 63 125 291 (by decide +kernel)

theorem hit63_2 : ∃ t : Nat, go t 63 124 = 63 + t :=
  finish_hit 63 124 337 (by decide +kernel)

theorem hit63_3 : ∃ t : Nat, go t 63 123 = 63 + t :=
  finish_hit 63 123 3301 (by decide +kernel)

theorem hit64_1 : ∃ t : Nat, go t 64 127 = 64 + t :=
  finish_hit 64 127 678 (by decide +kernel)

theorem hit64_2 : ∃ t : Nat, go t 64 126 = 64 + t :=
  finish_hit 64 126 5124 (by decide +kernel)

theorem hit64_3 : ∃ t : Nat, go t 64 125 = 64 + t :=
  finish_hit 64 125 1605 (by decide +kernel)

theorem hit65_1 : ∃ t : Nat, go t 65 129 = 65 + t :=
  finish_hit 65 129 977 (by decide +kernel)

theorem hit65_2 : ∃ t : Nat, go t 65 128 = 65 + t :=
  finish_hit 65 128 46 (by decide +kernel)

theorem hit65_3 : ∃ t : Nat, go t 65 127 = 65 + t :=
  finish_hit 65 127 9 (by decide +kernel)

theorem hit66_1 : ∃ t : Nat, go t 66 131 = 66 + t :=
  finish_hit 66 131 150 (by decide +kernel)

theorem hit66_2 : ∃ t : Nat, go t 66 130 = 66 + t :=
  finish_hit 66 130 513 (by decide +kernel)

theorem hit66_3 : ∃ t : Nat, go t 66 129 = 66 + t :=
  finish_hit 66 129 40 (by decide +kernel)

theorem hit67_1 : ∃ t : Nat, go t 67 133 = 67 + t :=
  finish_hit 67 133 1026 (by decide +kernel)

theorem hit67_2 : ∃ t : Nat, go t 67 132 = 67 + t :=
  finish_hit 67 132 9 (by decide +kernel)

theorem hit67_3 : ∃ t : Nat, go t 67 131 = 67 + t :=
  finish_hit 67 131 283 (by decide +kernel)

theorem hit68_1 : ∃ t : Nat, go t 68 135 = 68 + t :=
  finish_hit 68 135 1971 (by decide +kernel)

theorem hit68_2 : ∃ t : Nat, go t 68 134 = 68 + t :=
  finish_hit 68 134 1484 (by decide +kernel)

theorem hit68_3 : ∃ t : Nat, go t 68 133 = 68 + t :=
  finish_hit 68 133 39 (by decide +kernel)

theorem hit69_1 : ∃ t : Nat, go t 69 137 = 69 + t :=
  finish_hit 69 137 574 (by decide +kernel)

theorem hit69_2 : ∃ t : Nat, go t 69 136 = 69 + t :=
  finish_hit 69 136 12 (by decide +kernel)

theorem hit69_3 : ∃ t : Nat, go t 69 135 = 69 + t :=
  finish_hit 69 135 751 (by decide +kernel)

theorem hit70_1 : ∃ t : Nat, go t 70 139 = 70 + t :=
  finish_hit 70 139 16 (by decide +kernel)

theorem hit70_2 : ∃ t : Nat, go t 70 138 = 70 + t :=
  finish_hit 70 138 938 (by decide +kernel)

theorem hit70_3 : ∃ t : Nat, go t 70 137 = 70 + t :=
  finish_hit 70 137 407 (by decide +kernel)

theorem hit71_1 : ∃ t : Nat, go t 71 141 = 71 + t :=
  finish_hit 71 141 79 (by decide +kernel)

theorem hit71_2 : ∃ t : Nat, go t 71 140 = 71 + t :=
  finish_hit 71 140 44 (by decide +kernel)

theorem hit71_3 : ∃ t : Nat, go t 71 139 = 71 + t :=
  finish_hit 71 139 117 (by decide +kernel)

theorem hit72_1 : ∃ t : Nat, go t 72 143 = 72 + t :=
  finish_hit 72 143 4862 (by decide +kernel)

theorem hit72_2 : ∃ t : Nat, go t 72 142 = 72 + t :=
  finish_hit 72 142 84 (by decide +kernel)

theorem hit72_3 : ∃ t : Nat, go t 72 141 = 72 + t :=
  finish_hit 72 141 509 (by decide +kernel)

theorem hit73_1 : ∃ t : Nat, go t 73 145 = 73 + t :=
  finish_hit 73 145 141 (by decide +kernel)

theorem hit73_2 : ∃ t : Nat, go t 73 144 = 73 + t :=
  finish_hit 73 144 4 (by decide +kernel)

theorem hit73_3 : ∃ t : Nat, go t 73 143 = 73 + t :=
  finish_hit 73 143 3086 (by decide +kernel)

theorem hit74_1 : ∃ t : Nat, go t 74 147 = 74 + t :=
  finish_hit 74 147 80 (by decide +kernel)

theorem hit74_2 : ∃ t : Nat, go t 74 146 = 74 + t :=
  finish_hit 74 146 990 (by decide +kernel)

theorem hit74_3 : ∃ t : Nat, go t 74 145 = 74 + t :=
  finish_hit 74 145 2719 (by decide +kernel)

theorem hit75_1 : ∃ t : Nat, go t 75 149 = 75 + t :=
  finish_hit 75 149 69 (by decide +kernel)

theorem hit75_2 : ∃ t : Nat, go t 75 148 = 75 + t :=
  finish_hit 75 148 59 (by decide +kernel)

theorem hit75_3 : ∃ t : Nat, go t 75 147 = 75 + t :=
  finish_hit 75 147 89 (by decide +kernel)

theorem hit76_1 : ∃ t : Nat, go t 76 151 = 76 + t :=
  finish_hit 76 151 237 (by decide +kernel)

theorem hit76_2 : ∃ t : Nat, go t 76 150 = 76 + t :=
  finish_hit 76 150 83 (by decide +kernel)

theorem hit76_3 : ∃ t : Nat, go t 76 149 = 76 + t :=
  finish_hit 76 149 101 (by decide +kernel)

theorem hit77_1 : ∃ t : Nat, go t 77 153 = 77 + t :=
  finish_hit 77 153 23 (by decide +kernel)

theorem hit77_2 : ∃ t : Nat, go t 77 152 = 77 + t :=
  finish_hit 77 152 54 (by decide +kernel)

theorem hit77_3 : ∃ t : Nat, go t 77 151 = 77 + t :=
  finish_hit 77 151 68 (by decide +kernel)

theorem hit78_1 : ∃ t : Nat, go t 78 155 = 78 + t :=
  finish_hit 78 155 6 (by decide +kernel)

theorem hit78_2 : ∃ t : Nat, go t 78 154 = 78 + t :=
  finish_hit 78 154 289 (by decide +kernel)

theorem hit78_3 : ∃ t : Nat, go t 78 153 = 78 + t :=
  finish_hit 78 153 32 (by decide +kernel)

theorem hit79_1 : ∃ t : Nat, go t 79 157 = 79 + t :=
  finish_hit 79 157 331 (by decide +kernel)

theorem hit79_2 : ∃ t : Nat, go t 79 156 = 79 + t :=
  finish_hit 79 156 106 (by decide +kernel)

theorem hit79_3 : ∃ t : Nat, go t 79 155 = 79 + t :=
  finish_hit 79 155 33 (by decide +kernel)

theorem hit80_1 : ∃ t : Nat, go t 80 159 = 80 + t :=
  finish_hit 80 159 56 (by decide +kernel)

theorem hit80_2 : ∃ t : Nat, go t 80 158 = 80 + t :=
  finish_hit 80 158 166 (by decide +kernel)

theorem hit80_3 : ∃ t : Nat, go t 80 157 = 80 + t :=
  finish_hit 80 157 12 (by decide +kernel)

set_option maxRecDepth 8192 in
theorem seg81_1_0 : go 65536 81 161 = 95934 :=
  verified 2 15 81 161 0x176be00007f45000000a1 95934 (by decide +kernel)
theorem hit81_1 : ∃ t : Nat, go t 81 161 = 81 + t :=
  prepend_hit seg81_1_0 <|
  finish_hit 65617 95934 24997 (by decide +kernel)

theorem hit81_2 : ∃ t : Nat, go t 81 160 = 81 + t :=
  finish_hit 81 160 369 (by decide +kernel)

theorem hit81_3 : ∃ t : Nat, go t 81 159 = 81 + t :=
  finish_hit 81 159 118 (by decide +kernel)

theorem hit82_1 : ∃ t : Nat, go t 82 163 = 82 + t :=
  finish_hit 82 163 32 (by decide +kernel)

theorem hit82_2 : ∃ t : Nat, go t 82 162 = 82 + t :=
  finish_hit 82 162 12 (by decide +kernel)

set_option maxRecDepth 8192 in
theorem seg82_3_0 : go 6291456 82 161 = 2761041 :=
  verified 192 15 82 161 0x2a2151006c053400ab38cd006131e40065ba30001478790098fb200057f0ad008559aa005ed26d000fecf80015fc5e0070b638003ecf560049a3f800598375007e6aef008a0f5e0043f66e009fb14a0077476900405d1a0002a4ba000d5b0a006f6a2f000ea4d2009d1ff2004c1dd800869713008484a50036fb1700397dec007cef29002a5b63006bbc06001a99120082f51b0067c7f300755fee0097de75006edb140086d8170088689b00827c5d0088ec61003a863f008e0999005e64ca008181da0066b4390005d2dd004b63fe004e8f9000260e58004f1ba800680daf00819093008189120019d4eb00064538003cb304000a4149004f141e00431c0f0025f59d002c4bdb0033a589006181ee0009a3730007d74f0012ccb3004a4b7700740d9f0002dac7005d4086006b3c41005e060500007b40006c9a910030892700315742004614370019f52800289ac50011cced001d1644000cd8d000130e930053044500542fdf0050691c002c8a3000097eb60056c74b00103356005bf0d1004a68ad002d193d001cad17004d4887000a7aab002002d80026ecd7000dd896001803dd000bc62d002183160023f168004b3c86004808fe00466956001e35050038b586000637d20027a0ab003eb414002e68f60028209100069e1f00286f450003888a000fbed5000fd7900010f3980043170e0042c5d6003103e8003ffb77002e521e001b60ed002fd7460038df4700295737001d5400001d31d500220acf002bdc550017c3e1001859c10029a4b6000df1eb00215d0b0012a0bc00156ca900229ea90001ceda00070bdf001d4b9b00140787001404830010f01700230f670011c9b7002391b9000ae8270004c644001c55ac001286190008dff90011bd2f000419ab0011a2a200076610000b60400001825b000ebd9c000fe74a0001b5100008eafb0014f748001486b7000eb046000d6fdd00112cd7000e82ed000331d2000a24010009e8750000739000026c250003fa55000a9364000962a20000890b000546d20001628500054e93000214110002722d000091b30000b5fe00007bfb000000a1 2761041 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg82_3_1 : go 6291456 6291538 2761041 = 24920222 :=
  verified 192 15 6291538 2761041 0x17c409e006b41f900077ce10117af69004513f800e6fb08004cba26005e8dab00c8535b00a1f4f9010207c2012f021a008fa182009746730108e05500de915700c5984001152b850091301b00788ef200bf55280158841400b248a200be2d45010bf322011c60080077a65600c7126200061e0300dfcb1200e66bef0108438f0137a1000056bf860065f7f6005ee20500ee65350024d7550108892b000757a5008ebacd00d4d07b00bb9fb700bbfc3e0070633e010a9d370142b074010d79d900aa9941002c3ee500433d27013ac278012febb00140cfc10079e9b50069827a010b5d0b00cd1d0200757d610029ea9a00a61d2e01087bfa003876860111e14d009d49d8012eda5700bcb00400e35821007290c70086858900ca5d6d0095fe76006565fa00d872cb003dd6a1008210d8009a42a900a6a9df0029db5900fadc7a0048f3d7007ad75d00fe5e7a00d9c8af002ab3a5009b8667000f735a00e1ae7c007f25fe00509b8500a6029400437004009e3f8600e34d5a01067aed00ef0b79009ca15e0016020400c595df00e9790200dd3ea200299408005ca1d4002eed0f007d63d000c1b20e00bff2d30051228600afd4ee0058f45800b876b600abaaf300024f5100ea5bfb00c7e7740056c8c5003511d500e2105100da8f5d00714ee800ffa3c300e226290063e9c600972b4700f2c06900c60eb40099b0c3005049c400c33e4f0038addf00f7255f00f52e910002b2e500889ae8007151fd00c9e8ff007ab8930063ea000046207d0013ae1700a553a000d0965e0004f5cd005213d9004df99f001868b7007e280f0075b3fa000022730062e249009a2d2f0085af0400175d01006e395b00a5857a00cd760000c3099c00a9bb1b008652ba00596d5300b674fd00a09d96009cd60300056d37004aec980065f4ed009c84d10072b4140050a7d800651066000b848b00b0ca7e0056582d005c1d09002ae30f000abfa3001cf48800b06870006ba5e1001ccf770078052b0094c0d10022f55e0066111600644d0900b2786100abd76900a640b4007fa5ca007c9e160061efb1001e7a2b002a2151 24920222 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg82_3_2 : go 3899392 12582994 24920222 = 13486947 :=
  verified 119 15 12582994 24920222 0xcdcb630116c84e000e87360192f319001673f201de507f01cc6d9b01c4d7d800be620b00d7b7a8002e71aa01833bfb000b81400000f5c801e68411013b4399016fee8101d0499201870e21014894bf018a5ac4005e497a01c947e4014be7e000c4895701aaff1701763f3c0189b0320026752c019ff57d00dfd94c00a26cef00d63d4a003465e20183a6c20015252301c25cc3011a8bf00144b805013d2fe801c6f718001464790029c6fb01613e2101605940019ce45e00f33c930141b449018c08fa00f065bb015788e5006875cb014d35bb0047f5d4001033fa0092ca7b00b9c16300f0bb2f001748840010afe50020c2a40034b6af00fe36400141e83c00aafdc900c41c1a00fb8aa5000ec38a00dec54701501c98006a316800c7fecc00991b0700fdf175002f1c070003982100cf7ce10136d470005740cf009985ce01164cc10111a546015f786c018685c20106dc980087f47300541db2010ad00500d6347c0041015f01663ddb014cda430113298e00a6e8290052147e00a2e38e013301000066f19a0018bc0b0163c3d6013af3c2006672a300d37375010a7a730161122c0002221e0139791f00a46e3a011ad6190028c85200f5e6930127524500b1972400b9979c0104dc63006d4050008be0f400f10046002abc2e017c409e 13486947 (by decide +kernel)
theorem hit82_3 : ∃ t : Nat, go t 82 161 = 82 + t :=
  prepend_hit seg82_3_0 <|
  prepend_hit seg82_3_1 <|
  prepend_hit seg82_3_2 <|
  finish_hit 16482386 13486947 27116 (by decide +kernel)

theorem hit83_1 : ∃ t : Nat, go t 83 165 = 83 + t :=
  finish_hit 83 165 186 (by decide +kernel)

theorem hit83_2 : ∃ t : Nat, go t 83 164 = 83 + t :=
  finish_hit 83 164 222 (by decide +kernel)

theorem hit83_3 : ∃ t : Nat, go t 83 163 = 83 + t :=
  finish_hit 83 163 47 (by decide +kernel)

theorem hit84_1 : ∃ t : Nat, go t 84 167 = 84 + t :=
  finish_hit 84 167 71 (by decide +kernel)

theorem hit84_2 : ∃ t : Nat, go t 84 166 = 84 + t :=
  finish_hit 84 166 7 (by decide +kernel)

theorem hit84_3 : ∃ t : Nat, go t 84 165 = 84 + t :=
  finish_hit 84 165 107 (by decide +kernel)

theorem hit85_1 : ∃ t : Nat, go t 85 169 = 85 + t :=
  finish_hit 85 169 248 (by decide +kernel)

theorem hit85_2 : ∃ t : Nat, go t 85 168 = 85 + t :=
  finish_hit 85 168 8462 (by decide +kernel)

theorem hit85_3 : ∃ t : Nat, go t 85 167 = 85 + t :=
  finish_hit 85 167 141 (by decide +kernel)

theorem hit86_1 : ∃ t : Nat, go t 86 171 = 86 + t :=
  finish_hit 86 171 31832 (by decide +kernel)

theorem hit86_2 : ∃ t : Nat, go t 86 170 = 86 + t :=
  finish_hit 86 170 61 (by decide +kernel)

theorem hit86_3 : ∃ t : Nat, go t 86 169 = 86 + t :=
  finish_hit 86 169 545 (by decide +kernel)

theorem hit87_1 : ∃ t : Nat, go t 87 173 = 87 + t :=
  finish_hit 87 173 195 (by decide +kernel)

theorem hit87_2 : ∃ t : Nat, go t 87 172 = 87 + t :=
  finish_hit 87 172 1044 (by decide +kernel)

theorem hit87_3 : ∃ t : Nat, go t 87 171 = 87 + t :=
  finish_hit 87 171 8393 (by decide +kernel)

theorem hit88_1 : ∃ t : Nat, go t 88 175 = 88 + t :=
  finish_hit 88 175 420 (by decide +kernel)

theorem hit88_2 : ∃ t : Nat, go t 88 174 = 88 + t :=
  finish_hit 88 174 8260 (by decide +kernel)

theorem hit88_3 : ∃ t : Nat, go t 88 173 = 88 + t :=
  finish_hit 88 173 512 (by decide +kernel)

theorem hit89_1 : ∃ t : Nat, go t 89 177 = 89 + t :=
  finish_hit 89 177 356 (by decide +kernel)

theorem hit89_2 : ∃ t : Nat, go t 89 176 = 89 + t :=
  finish_hit 89 176 32 (by decide +kernel)

theorem hit89_3 : ∃ t : Nat, go t 89 175 = 89 + t :=
  finish_hit 89 175 4 (by decide +kernel)

theorem hit90_1 : ∃ t : Nat, go t 90 179 = 90 + t :=
  finish_hit 90 179 1523 (by decide +kernel)

theorem hit90_2 : ∃ t : Nat, go t 90 178 = 90 + t :=
  finish_hit 90 178 72 (by decide +kernel)

theorem hit90_3 : ∃ t : Nat, go t 90 177 = 90 + t :=
  finish_hit 90 177 168 (by decide +kernel)

theorem hit91_1 : ∃ t : Nat, go t 91 181 = 91 + t :=
  finish_hit 91 181 542 (by decide +kernel)

theorem hit91_2 : ∃ t : Nat, go t 91 180 = 91 + t :=
  finish_hit 91 180 12375 (by decide +kernel)

theorem hit91_3 : ∃ t : Nat, go t 91 179 = 91 + t :=
  finish_hit 91 179 428 (by decide +kernel)

theorem hit92_1 : ∃ t : Nat, go t 92 183 = 92 + t :=
  finish_hit 92 183 346 (by decide +kernel)

set_option maxRecDepth 8192 in
theorem seg92_2_0 : go 32768 92 182 = 60028 :=
  verified 1 15 92 182 0xea7c000000b6 60028 (by decide +kernel)
theorem hit92_2 : ∃ t : Nat, go t 92 182 = 92 + t :=
  prepend_hit seg92_2_0 <|
  finish_hit 32860 60028 6708 (by decide +kernel)

theorem hit92_3 : ∃ t : Nat, go t 92 181 = 92 + t :=
  finish_hit 92 181 1362 (by decide +kernel)

theorem hit93_1 : ∃ t : Nat, go t 93 185 = 93 + t :=
  finish_hit 93 185 2228 (by decide +kernel)

theorem hit93_2 : ∃ t : Nat, go t 93 184 = 93 + t :=
  finish_hit 93 184 398 (by decide +kernel)

theorem hit93_3 : ∃ t : Nat, go t 93 183 = 93 + t :=
  finish_hit 93 183 15 (by decide +kernel)

theorem hit94_1 : ∃ t : Nat, go t 94 187 = 94 + t :=
  finish_hit 94 187 262 (by decide +kernel)

theorem hit94_2 : ∃ t : Nat, go t 94 186 = 94 + t :=
  finish_hit 94 186 1521 (by decide +kernel)

theorem hit94_3 : ∃ t : Nat, go t 94 185 = 94 + t :=
  finish_hit 94 185 962 (by decide +kernel)

theorem hit95_1 : ∃ t : Nat, go t 95 189 = 95 + t :=
  finish_hit 95 189 7 (by decide +kernel)

theorem hit95_2 : ∃ t : Nat, go t 95 188 = 95 + t :=
  finish_hit 95 188 20398 (by decide +kernel)

theorem hit95_3 : ∃ t : Nat, go t 95 187 = 95 + t :=
  finish_hit 95 187 216 (by decide +kernel)

theorem hit96_1 : ∃ t : Nat, go t 96 191 = 96 + t :=
  finish_hit 96 191 414 (by decide +kernel)

theorem hit96_2 : ∃ t : Nat, go t 96 190 = 96 + t :=
  finish_hit 96 190 136 (by decide +kernel)

theorem hit96_3 : ∃ t : Nat, go t 96 189 = 96 + t :=
  finish_hit 96 189 451 (by decide +kernel)

theorem hit97_1 : ∃ t : Nat, go t 97 193 = 97 + t :=
  finish_hit 97 193 109 (by decide +kernel)

theorem hit97_2 : ∃ t : Nat, go t 97 192 = 97 + t :=
  finish_hit 97 192 4591 (by decide +kernel)

theorem hit97_3 : ∃ t : Nat, go t 97 191 = 97 + t :=
  finish_hit 97 191 245 (by decide +kernel)

set_option maxRecDepth 8192 in
theorem seg98_1_0 : go 131072 98 195 = 82591 :=
  verified 4 15 98 195 0x1429f0000be2e0000748f0000c3ed000000c3 82591 (by decide +kernel)
theorem hit98_1 : ∃ t : Nat, go t 98 195 = 98 + t :=
  prepend_hit seg98_1_0 <|
  finish_hit 131170 82591 15264 (by decide +kernel)

theorem hit98_2 : ∃ t : Nat, go t 98 194 = 98 + t :=
  finish_hit 98 194 67 (by decide +kernel)

theorem hit98_3 : ∃ t : Nat, go t 98 193 = 98 + t :=
  finish_hit 98 193 139 (by decide +kernel)

theorem hit99_1 : ∃ t : Nat, go t 99 197 = 99 + t :=
  finish_hit 99 197 1915 (by decide +kernel)

theorem hit99_2 : ∃ t : Nat, go t 99 196 = 99 + t :=
  finish_hit 99 196 4890 (by decide +kernel)

theorem hit99_3 : ∃ t : Nat, go t 99 195 = 99 + t :=
  finish_hit 99 195 891 (by decide +kernel)

theorem hit100_1 : ∃ t : Nat, go t 100 199 = 100 + t :=
  finish_hit 100 199 180 (by decide +kernel)

theorem hit100_2 : ∃ t : Nat, go t 100 198 = 100 + t :=
  finish_hit 100 198 115 (by decide +kernel)

theorem hit100_3 : ∃ t : Nat, go t 100 197 = 100 + t :=
  finish_hit 100 197 100 (by decide +kernel)

theorem hit101_1 : ∃ t : Nat, go t 101 201 = 101 + t :=
  finish_hit 101 201 283 (by decide +kernel)

theorem hit101_2 : ∃ t : Nat, go t 101 200 = 101 + t :=
  finish_hit 101 200 29653 (by decide +kernel)

theorem hit101_3 : ∃ t : Nat, go t 101 199 = 101 + t :=
  finish_hit 101 199 620 (by decide +kernel)

theorem hit102_1 : ∃ t : Nat, go t 102 203 = 102 + t :=
  finish_hit 102 203 556 (by decide +kernel)

theorem hit102_2 : ∃ t : Nat, go t 102 202 = 102 + t :=
  finish_hit 102 202 256 (by decide +kernel)

theorem hit102_3 : ∃ t : Nat, go t 102 201 = 102 + t :=
  finish_hit 102 201 14 (by decide +kernel)

theorem hit103_1 : ∃ t : Nat, go t 103 205 = 103 + t :=
  finish_hit 103 205 656 (by decide +kernel)

theorem hit103_2 : ∃ t : Nat, go t 103 204 = 103 + t :=
  finish_hit 103 204 682 (by decide +kernel)

theorem hit103_3 : ∃ t : Nat, go t 103 203 = 103 + t :=
  finish_hit 103 203 110 (by decide +kernel)

theorem hit104_1 : ∃ t : Nat, go t 104 207 = 104 + t :=
  finish_hit 104 207 2010 (by decide +kernel)

theorem hit104_2 : ∃ t : Nat, go t 104 206 = 104 + t :=
  finish_hit 104 206 592 (by decide +kernel)

theorem hit104_3 : ∃ t : Nat, go t 104 205 = 104 + t :=
  finish_hit 104 205 360 (by decide +kernel)

theorem hit105_1 : ∃ t : Nat, go t 105 209 = 105 + t :=
  finish_hit 105 209 283 (by decide +kernel)

theorem hit105_2 : ∃ t : Nat, go t 105 208 = 105 + t :=
  finish_hit 105 208 2383 (by decide +kernel)

theorem hit105_3 : ∃ t : Nat, go t 105 207 = 105 + t :=
  finish_hit 105 207 131 (by decide +kernel)

theorem hit106_1 : ∃ t : Nat, go t 106 211 = 106 + t :=
  finish_hit 106 211 161 (by decide +kernel)

theorem hit106_2 : ∃ t : Nat, go t 106 210 = 106 + t :=
  finish_hit 106 210 67 (by decide +kernel)

theorem hit106_3 : ∃ t : Nat, go t 106 209 = 106 + t :=
  finish_hit 106 209 928 (by decide +kernel)

theorem hit107_1 : ∃ t : Nat, go t 107 213 = 107 + t :=
  finish_hit 107 213 32526 (by decide +kernel)

theorem hit107_2 : ∃ t : Nat, go t 107 212 = 107 + t :=
  finish_hit 107 212 19254 (by decide +kernel)

theorem hit107_3 : ∃ t : Nat, go t 107 211 = 107 + t :=
  finish_hit 107 211 282 (by decide +kernel)

set_option maxRecDepth 8192 in
theorem seg108_1_0 : go 6291456 108 215 = 5199034 :=
  verified 192 15 108 215 0x4f54ba003f65880002fda6002a1e70003c4506002d0fab00874dcd001c05c8008e0edc007ca33000736afd00101934008183a100219d0f00545da6008da24a004afaad00a87cb2004fc4bd00212c0e0001d37f00579376006c031f0042e55500071c250082232e0023ad1800360812009d5fdd0096ce88000b593500044f4e008015060081f14d007b03d1002e68ab001de7c700787312001851e40064a41d00346a05006022b6001bad87006f13200028e649006d2aa0000ac8d7000c454c0010e019004ba35900575a640085129d0078883e00826fbf0003862c006e0490002857bf00648e280085700f00801f84000b2d16004ea738006c0ae4003e0813007cb96f0000089300580e72002b334f00264f8a001970af005bb21c006a938f00346063000969240010708f0050acd7006327980010e2ee0069ea490033f995003e9c0000077f89003bcdb20010b7110022cb4e0001426b000d7d18002d279b005433bb002140be0034326d00055a2400051313001374660027b152002210d6004b3d6900506af400167c3700444b9f0044f4d9005747ed00047f47001826d9004b21ec00187e3c0048bec50023205000075bd2002b9a5500060a1a000c4792004d692b001b31c1001f493d002f73020046808e00294099003e6e3c000b3e64002296d700192150001067d3001d289c001dc942001b99e2001eb040003af7220011133c002b0aaf00086e9d002f3d9400366c22002a8e890038ef3d0013e33f001aec4e000db4310033ad82002b9b450002b183002afd080025d0ac0018424d0028758f00201024002d0dd6000852cd001b5212000a94850006d242001aa28e0024784b001124cc001af90a000cab68000f80da000a6a280010517500118a9b0003c38100047cc9000a16b7000b49620012a00c001a78800010c5a1000e219c000c3c860016d323000ec9ea0007745a0008aa9500013aa5000c23000007792900030cb200047d74000d2f9b0000402e000ae6ac0008efa00003985f000183a90000e158000008c80004703e00022d690001933900005661000062210000c535000000d7 5199034 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg108_1_1 : go 6291456 6291564 5199034 = 17898931 :=
  verified 192 15 6291564 5199034 0x1111db300d19318016e48d0015a82a300132a300122e26d00460650016e6d7f00d05edf004d1b000097726d00efd0fc0077f45400b9bf140153812e0145265700b34d2a00f3bf600115d763014d02f2002a62d800a8e627015b60e2005f7bfc0113332200d2ef050114aff00043391600ae9df100fa5bdb009cec5d00d9c2a0014454c7010ed6060063b6a800b378e200f4684c0078e15e00ef09fc012d37c9004055ba00b2d6b80066a9dd00f1532e00cddc200026080d00e7c1d500e19db90145bf4f00fd51090143e117012a984300d3a7de014248bc00850f1901001d5f00d15d6b00716723013e059200ee519700a097fc0032efce011d8f7900aa82f1008d1063005f8e18000f55d90089c6f700b3f27300b05349013309c1005d8a6d000a7ae600573e020030106a007729c30095e8f700effcd000d76bbe00e4b4de00eae22b0080591b006f23ed0018177c007d03ca00ebe177009b849c00c0709d0039034700e755a3000478010041113a00dbc1a700af5cbc011d5b670005275700fdedc9007e17f400df9ab600fc343c002d43be0037d8bf0102fca3006c9df500488ccc0044023f01025a7e00f02031009e899000453f260057a92f00b4d7680100a7d900ec3dde00f542f5007bb33c00bd51f000e30d4600f155e1007c2adb00818f5600f0335a00bc238c00e37f2d0051b5550048555100b039650096ab2100962d4f00b1582f0010c51b005443830002be8100e2b8d900d7d22a0069f55e00bffb9900844f0100aec1310077442b00f1d9a700767ae800d2091b00223f6200ceb6b4005c2eef005f19c1002920fb00ea8a9000d7232100553bad003c6c5800ca6cd000397a7400c3d2be0069fca5002e790300e2a00600577af70002012b00d7e8b100294106004620cf001b99e500b3cb0f00d241a800134d2e00b6a60600a6f245007c66c700479e9400bac1f70002548f00b7f32d00a8de2f00b5f50e005533fd00b4de8c0035b16000a60145001a7d8700af931e000c82570045468d002266a900c11bd00013327d0066f095003e67e300649116007ecf50003b0d64004f54ba 17898931 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg108_1_2 : go 6291456 12583020 17898931 = 28973565 :=
  verified 192 15 12583020 17898931 0x1ba19fd007b3080002fd31c00d057bf01c67b170044288801372a9b00369e0700f4df2a01da64dc011df3750081834f0181489e00ca4cf10094bfe3016d314700b37fee01b498360169064a000f5795018b3ea10091473a01853cfd0136a73501d18b160106082e00885d00014c16b201565490006f425301bf0a7101d123f100ccff3f000480b1013d54a901a746b9015bfaa20187c2d001e6d004001545850150b61201430fc4003a97de006816030171c50d01041dd301a63b0101e4832d0203378b01c0246001760272010c322400b779fb01325b8b017094400162f458016291c40056a03e01bfcf0d002c0113003ec4c501deda86014d9b7801226b1b0196c16401ae787600ebcc1d01aa38d501e1a2e10144f9fb0056dc8d0048b30c0055eed7019421c000890c3f01d402270012bd3a017468c501a224c800b2d4da010beeca007dc958004a300e01cd3d3b010db316012e5c72016b974300d9843e0108c4550099762b014f2cf800adde9d01bb07950167055d018fa8ef01ac96b801df2c3301927e3f00181d7a01ccfaa00022af6e015ad33201cd9f220084aafb00ab868900e1b9af00859c2701495fc20158e18800f8149a001d4fda00f9f27901017e8a00cf264101b380200196ec39003cbdf40053e0ff0002610d01bb7e5a00890fa400e41b40003aa10500ff73420081531f00f08ec300a23b58019be82d0178e47b00de981c00e932bd010f903900cd524c00fe1b1500d8b81f01510a2b0163ad260083df41010ecec100d01c28016c5a6300364320001e43d8018b1f32012d0b85008eb7d70032059c000449ba019d8ace0065003a0151efa00181611c00899628012b24d30154e34b00d023ec00597a420002768f00434ba001791dee013bb96c005aafc20001c83e00e2457601079a62001e73e2018c4f99017ff4db00bc8e630073980b0035ef4f0118862b0004d1bb0030a283016986a50064ac7f00812f1b0083fbe40070b5440160156b017802fd006e5fdc00b0ef2d016587a500a2f18b003346a500d2ad5a012c18610171b45b015a382e013940c9005db31e01111db3 28973565 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg108_1_3 : go 6291456 18874476 28973565 = 25252192 :=
  verified 192 15 18874476 28973565 0x1815160002c683f00ed8256003874410096868c00e72f63020a5a1a00bb73ac02a2f2cc0043edf502b40516020df3c600d734ac001b410c011707a401d2bbb101f8fca401b9d8ef0062db4e010ec4910284a96102e2d12101f8396601bf2a85007a9773008809e001a3e6fa01852a0b000418f2017206fb01ce17120198587a02798fb3020a40df0195b42201e6f7120120c2960170ed4e0032211a0182a23b0278e5e80050ae04000926e40283f41701060fe300f5357100bb8101027e577f02a1e9d9015ddcbe027afd1f02cc169b01bac33a00f0eeda00f8c86d01b7f4010068355901e4ae8a02b9e45900a4313a008c53c1022ac8dc025244c80236d44801eeffbd01f54d9000fb2ff1003a05e500926e070021e177021b0b8a00acf6d102565dfd02139f9f0115da8c00f58ff0015c8f44015e139c01908bf8024b69c80203851d01280ba200aea0e9014f4c4d00258b200225b3ed0268b6860087ab390002a61002092afa0220c77f007e4a140194ad0f00e0312e00a02530028d505f011c5a1e00c57b3201fbd62e028b04a90182693701bb0f8b01e5223b00ec64d10260b1d2025b65ba01eae34c0172c7dd00343ad800a7fae300d7898f01f5720f000f9d99022683e8022642c3005b3f9301d744c00199fafa004edd460020504d01ceedce015506a701cf8fe50041e90d0108effc00a1c981025b4bd0024c780601099b110072946301634d1a0024d58601b9eed500fdcb6b026931ae00ab7dc1016775730071181501a6b8080155fe0601ece6b401d18a85015de5df02650e9e0245b8820039ebd302692e02006362c202436eee0096481700b8b6c0006dadfe0122d5dc015419ff01cad441013d99f2020070ee016d0e340151b1c701f6bdc9004f5671009c11a8023782620002cc4201b51af101b17a880200560b0132181d00f1552b00060f6e00d2174e02386e0e007359bc011c93b4011f02ff01b6af2600d0611b00ec9ff500384ea80191d3a00132ed9b01e4059701ccac2c0085e26b01c7218301ba986f00b070be02189e4f017325a2002b02db016a774f021e93f501ba19fd 25252192 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg108_1_4 : go 6291456 25165932 25252192 = 53745739 :=
  verified 192 15 25165932 25252192 0x334184b01ae56ff01a8212c02a0206e009f92b9019efcf500d0406c02de845a0310d9c10340b0ca005d45030087ec46029348da004afff501f3e60d00f7472c0125c79a01a70696002388960232b4d700efc4d10297e8dc003d044b03184a61001ddb6b01f961bc01dedb45024c145c0235c3d2011fe820020696d40219a730019927e8013f07000010f0a502691d0501277451012c195a004a37980257ee4500979a20023ba751025cea8e01a1f9c2021ceebb000c320c03694aa00016e916006977530070f747015d1b760141816701e29194001e5d4c03798bb000b65e8201455ba6031f461b02d18a7f02356be9016474c202403e900106c116033cd996035b7705026ec8b10312ccfa018917b400c53de70225732101c614e80135b90802addcd701e065010209f48300b23eb80300f5af0269313c02e0f99f01b70419011e29380090e59c01e3209201e1c56b02cffcd00052fd9b00586b6a02d90052019d5dba008e251f010f2e370235eccc0011af2c020875f802c0c44a00b0bbe3004b8e48025a0c8601daeea602ff759e013f901e02cbce3c02a5a73f02e9f9fa00feddd50131d23601c23bf3030abc5000093cbe01e22e240347b619001d43640165866301e6ed3f009008d50328f0d800e0b570032df36c01ebf7d6016b7dac00e723dd014a1b7d0045ae5701e6cbbf01ee5f4401c8f9cc02246cb501f44d9801f6fcc701ed64f7011aac39019e44a800597cee0160f2c901dea57101b853db0116fcde016afca702343b0f0152e2e900ed6924027520e3011afa0c0157c5f701eeadb002c4689f030447e10109ee9802b0063702e8ae5b02e4942602141920006f384e0229b8ca01304ed30271cc490201c956000e31c800e61332005b34b50285a88e00df0a5001ccac100100e9e200dd44c30138990b00b6df8800aa129f01ad1b7500f2d8b60097dab600b90bb500c0a00e025ce10c00bcdf520148254e012682c400bb1abb00ac150b01101c3f02aa8977029ffaac020bccfa0149bf09016994800276c66001a58e8902afcb0202838c800149ce1a01bfa02300b974c401815160 53745739 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg108_1_5 : go 6291456 31457388 53745739 = 51467208 :=
  verified 192 15 31457388 53745739 0x31153c802f3121003022a31029acd4e036cf41102252c2b02dd659c02e67174012b87f7032d5c850215001f02140a2102fa91210346d6ba02bb966c00238dff006d7987005a4bf203895ccf021168b9003c509a0388ac2b0031d21a01fdee7f0250ef17008e982a037d155801366d2200d885a9042b3198027e800d0141247002eb87fc01858404002019770009bccd03e5dd5c02da597903c072ef03009c7903c8d4cf020f011203ffd65301c6f37d0170e2f4022c78b903954a5e021593d00149fa1800a2f9e80245ed9603c5f0a5021873d8015d4887038d38be0389201a01dff004039230e60252de740130bd63020350de03ed8d65029a8cf9042771a203bcd0fe0360ad1f02a19d1a035f2502042158790121832d0333c5bd019bc40a03590e7502915bfc0304deb601cdcab4027acefa034788c40210bf070145beb4042af2d5037342a101d3e0a401d028940289a36e0047d35203a9f4b602253abb0259e2760129817b0244c808034f5e9003aa5be203912eef01d0ae78037bfa2202397c1401f4b00400c9fe6301637e30041babf902a91f390317d963037a49960185596e03f0d6540059b8e102fc3e5e0151731101e0454c0242102101f9685e00c04239034ea9fe02b09c5901e05fb3000bd968033001240060520c0178bb3301a48e930355a07402a4b43602a48ed5036accc800dcf8f30202f62f03de73d0013b2dea00f6a92f004a241f026edc07008cedf4031a38300177314503493a8c0019e0800275374800b54d42004460fd01e961ca028f7768039be890005579a30233cc53029a2685026302e80364bb3b039714e4017e211a01cb0e11004db1d9025854820350325b0050752403a609aa01cde7bc035fe6da0335d11302fedea6004e021102c8b91e01dc9ce200fceac30248d420010e262201e148d1014473c5002b4d3b009b017f0188f421000faf4600a7cf60015ecb2a02a4dd1701cfe73402a9d93f023ed61d01529d6c02a5067103aa93f103487e9002a7ee3c039a0742031c076802ac3d4b0126054501e17cf20179409a029268f702a82f6f00f94a050334184b 51467208 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg108_1_6 : go 524288 37748844 51467208 = 62147173 :=
  verified 16 15 37748844 51467208 0x3b44a65004d22d7031a0df0019f413d042e2e7c03d938af03e9edda039fd6450088d5cf046324c503a8f0050340112b02b7afa30351912203afb36f021c540f031153c8 62147173 (by decide +kernel)
theorem hit108_1 : ∃ t : Nat, go t 108 215 = 108 + t :=
  prepend_hit seg108_1_0 <|
  prepend_hit seg108_1_1 <|
  prepend_hit seg108_1_2 <|
  prepend_hit seg108_1_3 <|
  prepend_hit seg108_1_4 <|
  prepend_hit seg108_1_5 <|
  prepend_hit seg108_1_6 <|
  finish_hit 38273132 62147173 19884 (by decide +kernel)

theorem hit108_2 : ∃ t : Nat, go t 108 214 = 108 + t :=
  finish_hit 108 214 328 (by decide +kernel)

theorem hit108_3 : ∃ t : Nat, go t 108 213 = 108 + t :=
  finish_hit 108 213 727 (by decide +kernel)

theorem hit109_1 : ∃ t : Nat, go t 109 217 = 109 + t :=
  finish_hit 109 217 372 (by decide +kernel)

theorem hit109_2 : ∃ t : Nat, go t 109 216 = 109 + t :=
  finish_hit 109 216 1616 (by decide +kernel)

theorem hit109_3 : ∃ t : Nat, go t 109 215 = 109 + t :=
  finish_hit 109 215 1135 (by decide +kernel)

theorem hit110_1 : ∃ t : Nat, go t 110 219 = 110 + t :=
  finish_hit 110 219 592 (by decide +kernel)

theorem hit110_2 : ∃ t : Nat, go t 110 218 = 110 + t :=
  finish_hit 110 218 18 (by decide +kernel)

theorem hit110_3 : ∃ t : Nat, go t 110 217 = 110 + t :=
  finish_hit 110 217 1907 (by decide +kernel)

theorem hit111_1 : ∃ t : Nat, go t 111 221 = 111 + t :=
  finish_hit 111 221 448 (by decide +kernel)

theorem hit111_2 : ∃ t : Nat, go t 111 220 = 111 + t :=
  finish_hit 111 220 5655 (by decide +kernel)

theorem hit111_3 : ∃ t : Nat, go t 111 219 = 111 + t :=
  finish_hit 111 219 6989 (by decide +kernel)

theorem hit112_1 : ∃ t : Nat, go t 112 223 = 112 + t :=
  finish_hit 112 223 105 (by decide +kernel)

theorem hit112_2 : ∃ t : Nat, go t 112 222 = 112 + t :=
  finish_hit 112 222 1568 (by decide +kernel)

theorem hit112_3 : ∃ t : Nat, go t 112 221 = 112 + t :=
  finish_hit 112 221 9797 (by decide +kernel)

theorem hit113_1 : ∃ t : Nat, go t 113 225 = 113 + t :=
  finish_hit 113 225 1853 (by decide +kernel)

theorem hit113_2 : ∃ t : Nat, go t 113 224 = 113 + t :=
  finish_hit 113 224 240 (by decide +kernel)

theorem hit113_3 : ∃ t : Nat, go t 113 223 = 113 + t :=
  finish_hit 113 223 651 (by decide +kernel)

theorem hit114_1 : ∃ t : Nat, go t 114 227 = 114 + t :=
  finish_hit 114 227 13991 (by decide +kernel)

theorem hit114_2 : ∃ t : Nat, go t 114 226 = 114 + t :=
  finish_hit 114 226 137 (by decide +kernel)

theorem hit114_3 : ∃ t : Nat, go t 114 225 = 114 + t :=
  finish_hit 114 225 618 (by decide +kernel)

theorem hit115_1 : ∃ t : Nat, go t 115 229 = 115 + t :=
  finish_hit 115 229 145 (by decide +kernel)

theorem hit115_2 : ∃ t : Nat, go t 115 228 = 115 + t :=
  finish_hit 115 228 1123 (by decide +kernel)

theorem hit115_3 : ∃ t : Nat, go t 115 227 = 115 + t :=
  finish_hit 115 227 12 (by decide +kernel)

theorem hit116_1 : ∃ t : Nat, go t 116 231 = 116 + t :=
  finish_hit 116 231 3011 (by decide +kernel)

theorem hit116_2 : ∃ t : Nat, go t 116 230 = 116 + t :=
  finish_hit 116 230 937 (by decide +kernel)

theorem hit116_3 : ∃ t : Nat, go t 116 229 = 116 + t :=
  finish_hit 116 229 126 (by decide +kernel)

theorem hit117_1 : ∃ t : Nat, go t 117 233 = 117 + t :=
  finish_hit 117 233 561 (by decide +kernel)

theorem hit117_2 : ∃ t : Nat, go t 117 232 = 117 + t :=
  finish_hit 117 232 23136 (by decide +kernel)

theorem hit117_3 : ∃ t : Nat, go t 117 231 = 117 + t :=
  finish_hit 117 231 1704 (by decide +kernel)

theorem hit118_1 : ∃ t : Nat, go t 118 235 = 118 + t :=
  finish_hit 118 235 20 (by decide +kernel)

theorem hit118_2 : ∃ t : Nat, go t 118 234 = 118 + t :=
  finish_hit 118 234 600 (by decide +kernel)

theorem hit118_3 : ∃ t : Nat, go t 118 233 = 118 + t :=
  finish_hit 118 233 1290 (by decide +kernel)

theorem hit119_1 : ∃ t : Nat, go t 119 237 = 119 + t :=
  finish_hit 119 237 27 (by decide +kernel)

theorem hit119_2 : ∃ t : Nat, go t 119 236 = 119 + t :=
  finish_hit 119 236 374 (by decide +kernel)

theorem hit119_3 : ∃ t : Nat, go t 119 235 = 119 + t :=
  finish_hit 119 235 23361 (by decide +kernel)

theorem hit120_1 : ∃ t : Nat, go t 120 239 = 120 + t :=
  finish_hit 120 239 5 (by decide +kernel)

theorem hit120_2 : ∃ t : Nat, go t 120 238 = 120 + t :=
  finish_hit 120 238 55 (by decide +kernel)

theorem hit120_3 : ∃ t : Nat, go t 120 237 = 120 + t :=
  finish_hit 120 237 84 (by decide +kernel)

theorem hit121_1 : ∃ t : Nat, go t 121 241 = 121 + t :=
  finish_hit 121 241 249 (by decide +kernel)

theorem hit121_2 : ∃ t : Nat, go t 121 240 = 121 + t :=
  finish_hit 121 240 204 (by decide +kernel)

theorem hit121_3 : ∃ t : Nat, go t 121 239 = 121 + t :=
  finish_hit 121 239 674 (by decide +kernel)

theorem hit122_1 : ∃ t : Nat, go t 122 243 = 122 + t :=
  finish_hit 122 243 766 (by decide +kernel)

theorem hit122_2 : ∃ t : Nat, go t 122 242 = 122 + t :=
  finish_hit 122 242 86 (by decide +kernel)

theorem hit122_3 : ∃ t : Nat, go t 122 241 = 122 + t :=
  finish_hit 122 241 216 (by decide +kernel)

theorem hit123_1 : ∃ t : Nat, go t 123 245 = 123 + t :=
  finish_hit 123 245 44 (by decide +kernel)

theorem hit123_2 : ∃ t : Nat, go t 123 244 = 123 + t :=
  finish_hit 123 244 18 (by decide +kernel)

theorem hit123_3 : ∃ t : Nat, go t 123 243 = 123 + t :=
  finish_hit 123 243 571 (by decide +kernel)

theorem hit124_1 : ∃ t : Nat, go t 124 247 = 124 + t :=
  finish_hit 124 247 172 (by decide +kernel)

theorem hit124_2 : ∃ t : Nat, go t 124 246 = 124 + t :=
  finish_hit 124 246 59 (by decide +kernel)

theorem hit124_3 : ∃ t : Nat, go t 124 245 = 124 + t :=
  finish_hit 124 245 111 (by decide +kernel)

theorem hit125_1 : ∃ t : Nat, go t 125 249 = 125 + t :=
  finish_hit 125 249 414 (by decide +kernel)

theorem hit125_2 : ∃ t : Nat, go t 125 248 = 125 + t :=
  finish_hit 125 248 415 (by decide +kernel)

theorem hit125_3 : ∃ t : Nat, go t 125 247 = 125 + t :=
  finish_hit 125 247 77 (by decide +kernel)

theorem hit126_1 : ∃ t : Nat, go t 126 251 = 126 + t :=
  finish_hit 126 251 22 (by decide +kernel)

theorem hit126_2 : ∃ t : Nat, go t 126 250 = 126 + t :=
  finish_hit 126 250 9608 (by decide +kernel)

theorem hit126_3 : ∃ t : Nat, go t 126 249 = 126 + t :=
  finish_hit 126 249 9 (by decide +kernel)

theorem hit127_1 : ∃ t : Nat, go t 127 253 = 127 + t :=
  finish_hit 127 253 160 (by decide +kernel)

theorem hit127_2 : ∃ t : Nat, go t 127 252 = 127 + t :=
  finish_hit 127 252 26 (by decide +kernel)

theorem hit127_3 : ∃ t : Nat, go t 127 251 = 127 + t :=
  finish_hit 127 251 6363 (by decide +kernel)

theorem hit128_1 : ∃ t : Nat, go t 128 255 = 128 + t :=
  finish_hit 128 255 9 (by decide +kernel)

theorem hit128_2 : ∃ t : Nat, go t 128 254 = 128 + t :=
  finish_hit 128 254 368 (by decide +kernel)

theorem hit128_3 : ∃ t : Nat, go t 128 253 = 128 + t :=
  finish_hit 128 253 51 (by decide +kernel)

theorem hit129_1 : ∃ t : Nat, go t 129 257 = 129 + t :=
  finish_hit 129 257 23 (by decide +kernel)

set_option maxRecDepth 8192 in
theorem seg129_2_0 : go 458752 129 256 = 239277 :=
  verified 14 15 129 256 0x3a6ad0007eddb0007d3910002391200028490000039d00007e63f000129b90001fbc700028be700030574000125ea000184390000ae5600000100 239277 (by decide +kernel)
theorem hit129_2 : ∃ t : Nat, go t 129 256 = 129 + t :=
  prepend_hit seg129_2_0 <|
  finish_hit 458881 239277 12241 (by decide +kernel)

theorem hit129_3 : ∃ t : Nat, go t 129 255 = 129 + t :=
  finish_hit 129 255 52 (by decide +kernel)

set_option maxRecDepth 8192 in
theorem seg130_1_0 : go 6291456 130 259 = 6002795 :=
  verified 192 15 130 259 0x5b986b009d143c000b80d60070d7ab007b5a2f002eb1a6002f36dd000dafe20023764600272cd1000c2b340094298800ad34d3007481480081f30300701fd10026d2a0001c754c000f50590014ea310093d1eb00a2e71e008bca9f002fc727008725d900578db7009775f500134b4a00327844005326f20076120c00a0574c0005d03a008ccf98003cca9d00501226008a28b80042b8fa0083e20d005490ad002ea32b0054005300599ff900928559000c9b6100339997002c10fb0053529e005cf54b00132b0c001605a20032cb5600207069005d5622000e629800681a9b00539b83000d9304008411b5006705200058405b002d35960058481b00609f1f0004f2a80050db9d004a766f003da31300035c6f00468752000598aa00595006001a66f70053cbe6005844f2003ec7c600040dea0012c24a005e27420045b6be000beb2500568f8200596cbd0008899f001a97500039cd6d000d399a000520a80021bf30002a64350031438d0050fad10033935e004efe75000ab77b001f946400238f9d005bac2d005785780035e71e0005f374002e8174002778dc0013520700571a56003a8f9200200b8e00428eec0042a8000013534500118c1f003674760044c121001819d30013e36a002ef95d001ecefa00254b4a0019b54100000c2d003cde1800160cf0000af62100228616000dfd31000d5488002535c300123ef9001ea8df002e10410032b0e0003afc0600216dc1002aafe400053aa100297f64001b17e7000fea1a0019898f0023cd3d001736f50011d37e0024e21b00305d44002471650002067700293c2b00103bea001c6df4002428a0000250d5000ff404001d38ca000249fc0021ec9a0008bd4900211a46001f87a7001ad6f300145d980014689500122e3000055ca4000715550015e4270000b58a0000de71001512120017bbdf0016663f0008abf4000d0f270011bb11000f72ea0003703f000293ed0004f628000cc4660000f8290000deda0001aa4c0004e5dc0005afc400071642000693e800064045000173520002bdc90003a3de00019ab90000b0eb0000538600000103 6002795 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg130_1_1 : go 2097152 6291586 6002795 = 13245624 :=
  verified 64 15 6291586 6002795 0xca1cb8004d9f9900fdd16e00e45da200ab57bb00c6a66700229bad006f04d500e0a0b900bce3ff00229a3500d5368d002c39f100be269100ae1ed600339dd1002099120056a28c00a301fc0068dd2500b5dacc006d573300cd308300872d530048826000d1b49c0087e47200c10c1b008a7bbf00db4684009f935e00384ca5005de2dc009114e40035c0de0088cb1d00d11aaa00ada083004e6e730044bd15000e5b1b0018cd58006ad33a00ad55000088e34c00bd86d90087851400bd30c700624326003878cd007e45bd0016bf9100469a680013a3c4002d0e3800c0f7540027e00700b878bc00c350a5003b704900a49f0c009ce7e8008c820c007552d8005b986b 13245624 (by decide +kernel)
theorem hit130_1 : ∃ t : Nat, go t 130 259 = 130 + t :=
  prepend_hit seg130_1_0 <|
  prepend_hit seg130_1_1 <|
  finish_hit 8388738 13245624 9959 (by decide +kernel)

theorem hit130_2 : ∃ t : Nat, go t 130 258 = 130 + t :=
  finish_hit 130 258 104 (by decide +kernel)

theorem hit130_3 : ∃ t : Nat, go t 130 257 = 130 + t :=
  finish_hit 130 257 1063 (by decide +kernel)

theorem hit131_1 : ∃ t : Nat, go t 131 261 = 131 + t :=
  finish_hit 131 261 19261 (by decide +kernel)

theorem hit131_2 : ∃ t : Nat, go t 131 260 = 131 + t :=
  finish_hit 131 260 297 (by decide +kernel)

theorem hit131_3 : ∃ t : Nat, go t 131 259 = 131 + t :=
  finish_hit 131 259 18 (by decide +kernel)

theorem hit132_1 : ∃ t : Nat, go t 132 263 = 132 + t :=
  finish_hit 132 263 868 (by decide +kernel)

theorem hit132_2 : ∃ t : Nat, go t 132 262 = 132 + t :=
  finish_hit 132 262 211 (by decide +kernel)

theorem hit132_3 : ∃ t : Nat, go t 132 261 = 132 + t :=
  finish_hit 132 261 312 (by decide +kernel)

theorem hit133_1 : ∃ t : Nat, go t 133 265 = 133 + t :=
  finish_hit 133 265 30 (by decide +kernel)

theorem hit133_2 : ∃ t : Nat, go t 133 264 = 133 + t :=
  finish_hit 133 264 18145 (by decide +kernel)

theorem hit133_3 : ∃ t : Nat, go t 133 263 = 133 + t :=
  finish_hit 133 263 1015 (by decide +kernel)

theorem hit134_1 : ∃ t : Nat, go t 134 267 = 134 + t :=
  finish_hit 134 267 678 (by decide +kernel)

theorem hit134_2 : ∃ t : Nat, go t 134 266 = 134 + t :=
  finish_hit 134 266 810 (by decide +kernel)

theorem hit134_3 : ∃ t : Nat, go t 134 265 = 134 + t :=
  finish_hit 134 265 282 (by decide +kernel)

theorem hit135_1 : ∃ t : Nat, go t 135 269 = 135 + t :=
  finish_hit 135 269 12439 (by decide +kernel)

theorem hit135_2 : ∃ t : Nat, go t 135 268 = 135 + t :=
  finish_hit 135 268 8 (by decide +kernel)

theorem hit135_3 : ∃ t : Nat, go t 135 267 = 135 + t :=
  finish_hit 135 267 488 (by decide +kernel)

theorem hit136_1 : ∃ t : Nat, go t 136 271 = 136 + t :=
  finish_hit 136 271 120 (by decide +kernel)

theorem hit136_2 : ∃ t : Nat, go t 136 270 = 136 + t :=
  finish_hit 136 270 2703 (by decide +kernel)

theorem hit136_3 : ∃ t : Nat, go t 136 269 = 136 + t :=
  finish_hit 136 269 498 (by decide +kernel)

theorem hit137_1 : ∃ t : Nat, go t 137 273 = 137 + t :=
  finish_hit 137 273 2112 (by decide +kernel)

set_option maxRecDepth 8192 in
theorem seg137_2_0 : go 32768 137 272 = 54361 :=
  verified 1 15 137 272 0xd45900000110 54361 (by decide +kernel)
theorem hit137_2 : ∃ t : Nat, go t 137 272 = 137 + t :=
  prepend_hit seg137_2_0 <|
  finish_hit 32905 54361 12257 (by decide +kernel)

theorem hit137_3 : ∃ t : Nat, go t 137 271 = 137 + t :=
  finish_hit 137 271 764 (by decide +kernel)

theorem hit138_1 : ∃ t : Nat, go t 138 275 = 138 + t :=
  finish_hit 138 275 22 (by decide +kernel)

theorem hit138_2 : ∃ t : Nat, go t 138 274 = 138 + t :=
  finish_hit 138 274 1014 (by decide +kernel)

theorem hit138_3 : ∃ t : Nat, go t 138 273 = 138 + t :=
  finish_hit 138 273 361 (by decide +kernel)

theorem hit139_1 : ∃ t : Nat, go t 139 277 = 139 + t :=
  finish_hit 139 277 176 (by decide +kernel)

theorem hit139_2 : ∃ t : Nat, go t 139 276 = 139 + t :=
  finish_hit 139 276 31 (by decide +kernel)

theorem hit139_3 : ∃ t : Nat, go t 139 275 = 139 + t :=
  finish_hit 139 275 500 (by decide +kernel)

theorem hit140_1 : ∃ t : Nat, go t 140 279 = 140 + t :=
  finish_hit 140 279 357 (by decide +kernel)

theorem hit140_2 : ∃ t : Nat, go t 140 278 = 140 + t :=
  finish_hit 140 278 1427 (by decide +kernel)

theorem hit140_3 : ∃ t : Nat, go t 140 277 = 140 + t :=
  finish_hit 140 277 1751 (by decide +kernel)

theorem hit141_1 : ∃ t : Nat, go t 141 281 = 141 + t :=
  finish_hit 141 281 530 (by decide +kernel)

theorem hit141_2 : ∃ t : Nat, go t 141 280 = 141 + t :=
  finish_hit 141 280 1056 (by decide +kernel)

theorem hit141_3 : ∃ t : Nat, go t 141 279 = 141 + t :=
  finish_hit 141 279 188 (by decide +kernel)

set_option maxRecDepth 8192 in
theorem seg142_1_0 : go 98304 142 283 = 102469 :=
  verified 3 15 142 283 0x190450001c3fa0000ecbf0000011b 102469 (by decide +kernel)
theorem hit142_1 : ∃ t : Nat, go t 142 283 = 142 + t :=
  prepend_hit seg142_1_0 <|
  finish_hit 98446 102469 28863 (by decide +kernel)

theorem hit142_2 : ∃ t : Nat, go t 142 282 = 142 + t :=
  finish_hit 142 282 25504 (by decide +kernel)

theorem hit142_3 : ∃ t : Nat, go t 142 281 = 142 + t :=
  finish_hit 142 281 32 (by decide +kernel)

set_option maxRecDepth 8192 in
theorem seg143_1_0 : go 4554752 143 285 = 1040030 :=
  verified 139 15 143 285 0xfde9e0044c80f003a2400007760740059fc790073aca500293c4e0068587400338e8a0012e8360026e9c7000b67cd006abf63004ed044005f3c4b001c2cac006b37830020d1b50076a2f50001dddb004e9efa0030922600502486001da44c00338fd7005e5d8f003b51e20042940000475cd2004ab89a00314f310053410e0017f50c003a355b003553d5001910f7004d1524004089af0012a5150005e83d004c874e00028a22002a7c27000e2ae30032d2b7000bd8790035981f004de6db002297cf001b7ccb004100e2002b69d100350161001fdca8005237600000d61a0042edbb00430cdb001f7d21001e179e000385f5001d7fd00025952d00441786000a8faa0044c5b3001a1fb10039dbf60040da400020c409002b3bfd003218130017c934002c72520033c7c4003e5d520012abe4001565d6003a5f220028494b001033d50027135d00165b1f000854e8002c6b09001c63410023bfd3001aec54000b028a00277c530009933d000d52260008d3550025be1a0010d866000b0469000c18f40020fe6100098b66001a67fb00207eea0019d3c6000cd9cd001193570001e574001da148000d2461001a09560000cab400026bb00019cc64000af3cb000339cb000a0bba000570d30009034e0010827f00121807000638a800030839000d5c6400021e16000836fc000d3e1b000e86c10001222c000355590006ae8400000f25000632a000025386000317670001a5ed0003865600018a1b000364be0000b4e10001468e0000b5ee0000011d 1040030 (by decide +kernel)
theorem hit143_1 : ∃ t : Nat, go t 143 285 = 143 + t :=
  prepend_hit seg143_1_0 <|
  finish_hit 4554895 1040030 19291 (by decide +kernel)

theorem hit143_2 : ∃ t : Nat, go t 143 284 = 143 + t :=
  finish_hit 143 284 233 (by decide +kernel)

theorem hit143_3 : ∃ t : Nat, go t 143 283 = 143 + t :=
  finish_hit 143 283 4800 (by decide +kernel)

theorem hit144_1 : ∃ t : Nat, go t 144 287 = 144 + t :=
  finish_hit 144 287 502 (by decide +kernel)

theorem hit144_2 : ∃ t : Nat, go t 144 286 = 144 + t :=
  finish_hit 144 286 66 (by decide +kernel)

theorem hit144_3 : ∃ t : Nat, go t 144 285 = 144 + t :=
  finish_hit 144 285 6441 (by decide +kernel)

theorem hit145_1 : ∃ t : Nat, go t 145 289 = 145 + t :=
  finish_hit 145 289 481 (by decide +kernel)

set_option maxRecDepth 8192 in
theorem seg145_2_0 : go 32768 145 288 = 53271 :=
  verified 1 15 145 288 0xd01700000120 53271 (by decide +kernel)
theorem hit145_2 : ∃ t : Nat, go t 145 288 = 145 + t :=
  prepend_hit seg145_2_0 <|
  finish_hit 32913 53271 29955 (by decide +kernel)

theorem hit145_3 : ∃ t : Nat, go t 145 287 = 145 + t :=
  finish_hit 145 287 1924 (by decide +kernel)

theorem hit146_1 : ∃ t : Nat, go t 146 291 = 146 + t :=
  finish_hit 146 291 15 (by decide +kernel)

theorem hit146_2 : ∃ t : Nat, go t 146 290 = 146 + t :=
  finish_hit 146 290 26928 (by decide +kernel)

theorem hit146_3 : ∃ t : Nat, go t 146 289 = 146 + t :=
  finish_hit 146 289 692 (by decide +kernel)

theorem hit147_1 : ∃ t : Nat, go t 147 293 = 147 + t :=
  finish_hit 147 293 198 (by decide +kernel)

theorem hit147_2 : ∃ t : Nat, go t 147 292 = 147 + t :=
  finish_hit 147 292 21 (by decide +kernel)

set_option maxRecDepth 8192 in
theorem seg147_3_0 : go 32768 147 291 = 14478 :=
  verified 1 15 147 291 0x388e00000123 14478 (by decide +kernel)
theorem hit147_3 : ∃ t : Nat, go t 147 291 = 147 + t :=
  prepend_hit seg147_3_0 <|
  finish_hit 32915 14478 6361 (by decide +kernel)

theorem hit148_1 : ∃ t : Nat, go t 148 295 = 148 + t :=
  finish_hit 148 295 4912 (by decide +kernel)

theorem hit148_2 : ∃ t : Nat, go t 148 294 = 148 + t :=
  finish_hit 148 294 123 (by decide +kernel)

theorem hit148_3 : ∃ t : Nat, go t 148 293 = 148 + t :=
  finish_hit 148 293 3204 (by decide +kernel)

theorem hit149_1 : ∃ t : Nat, go t 149 297 = 149 + t :=
  finish_hit 149 297 17 (by decide +kernel)

theorem hit149_2 : ∃ t : Nat, go t 149 296 = 149 + t :=
  finish_hit 149 296 115 (by decide +kernel)

theorem hit149_3 : ∃ t : Nat, go t 149 295 = 149 + t :=
  finish_hit 149 295 16519 (by decide +kernel)

theorem hit150_1 : ∃ t : Nat, go t 150 299 = 150 + t :=
  finish_hit 150 299 171 (by decide +kernel)

set_option maxRecDepth 8192 in
theorem seg150_2_0 : go 98304 150 298 = 45770 :=
  verified 3 15 150 298 0xb2ca0001ffad0000dec40000012a 45770 (by decide +kernel)
theorem hit150_2 : ∃ t : Nat, go t 150 298 = 150 + t :=
  prepend_hit seg150_2_0 <|
  finish_hit 98454 45770 6014 (by decide +kernel)

theorem hit150_3 : ∃ t : Nat, go t 150 297 = 150 + t :=
  finish_hit 150 297 74 (by decide +kernel)

set_option maxRecDepth 8192 in
theorem seg151_1_0 : go 98304 151 301 = 186835 :=
  verified 3 15 151 301 0x2d9d300012da00000fb670000012d 186835 (by decide +kernel)
theorem hit151_1 : ∃ t : Nat, go t 151 301 = 151 + t :=
  prepend_hit seg151_1_0 <|
  finish_hit 98455 186835 15115 (by decide +kernel)

theorem hit151_2 : ∃ t : Nat, go t 151 300 = 151 + t :=
  finish_hit 151 300 1275 (by decide +kernel)

theorem hit151_3 : ∃ t : Nat, go t 151 299 = 151 + t :=
  finish_hit 151 299 93 (by decide +kernel)

theorem hit152_1 : ∃ t : Nat, go t 152 303 = 152 + t :=
  finish_hit 152 303 752 (by decide +kernel)

theorem hit152_2 : ∃ t : Nat, go t 152 302 = 152 + t :=
  finish_hit 152 302 5 (by decide +kernel)

theorem hit152_3 : ∃ t : Nat, go t 152 301 = 152 + t :=
  finish_hit 152 301 673 (by decide +kernel)

theorem hit153_1 : ∃ t : Nat, go t 153 305 = 153 + t :=
  finish_hit 153 305 145 (by decide +kernel)

theorem hit153_2 : ∃ t : Nat, go t 153 304 = 153 + t :=
  finish_hit 153 304 238 (by decide +kernel)

set_option maxRecDepth 8192 in
theorem seg153_3_0 : go 32768 153 303 = 9692 :=
  verified 1 15 153 303 0x25dc0000012f 9692 (by decide +kernel)
theorem hit153_3 : ∃ t : Nat, go t 153 303 = 153 + t :=
  prepend_hit seg153_3_0 <|
  finish_hit 32921 9692 21561 (by decide +kernel)

set_option maxRecDepth 8192 in
theorem seg154_1_0 : go 294912 154 307 = 536507 :=
  verified 9 15 154 307 0x82fbb0005c2cf0000b1a80004f5dd00037c9c0000e50b000103a8000041f2000034ab00000133 536507 (by decide +kernel)
theorem hit154_1 : ∃ t : Nat, go t 154 307 = 154 + t :=
  prepend_hit seg154_1_0 <|
  finish_hit 295066 536507 4175 (by decide +kernel)

theorem hit154_2 : ∃ t : Nat, go t 154 306 = 154 + t :=
  finish_hit 154 306 351 (by decide +kernel)

theorem hit154_3 : ∃ t : Nat, go t 154 305 = 154 + t :=
  finish_hit 154 305 2113 (by decide +kernel)

theorem hit155_1 : ∃ t : Nat, go t 155 309 = 155 + t :=
  finish_hit 155 309 253 (by decide +kernel)

theorem hit155_2 : ∃ t : Nat, go t 155 308 = 155 + t :=
  finish_hit 155 308 926 (by decide +kernel)

theorem hit155_3 : ∃ t : Nat, go t 155 307 = 155 + t :=
  finish_hit 155 307 131 (by decide +kernel)

theorem hit156_1 : ∃ t : Nat, go t 156 311 = 156 + t :=
  finish_hit 156 311 2507 (by decide +kernel)

theorem hit156_2 : ∃ t : Nat, go t 156 310 = 156 + t :=
  finish_hit 156 310 2698 (by decide +kernel)

theorem hit156_3 : ∃ t : Nat, go t 156 309 = 156 + t :=
  finish_hit 156 309 627 (by decide +kernel)

theorem hit157_1 : ∃ t : Nat, go t 157 313 = 157 + t :=
  finish_hit 157 313 282 (by decide +kernel)

theorem hit157_2 : ∃ t : Nat, go t 157 312 = 157 + t :=
  finish_hit 157 312 19 (by decide +kernel)

theorem hit157_3 : ∃ t : Nat, go t 157 311 = 157 + t :=
  finish_hit 157 311 1308 (by decide +kernel)

theorem hit158_1 : ∃ t : Nat, go t 158 315 = 158 + t :=
  finish_hit 158 315 9737 (by decide +kernel)

set_option maxRecDepth 8192 in
theorem seg158_2_0 : go 393216 158 314 = 773096 :=
  verified 12 15 158 314 0xbcbe8000a3e0e000432f40001334c0000ecb2000175d70001ad3500046ca1000345de0002223e0000ab210000421c0000013a 773096 (by decide +kernel)
theorem hit158_2 : ∃ t : Nat, go t 158 314 = 158 + t :=
  prepend_hit seg158_2_0 <|
  finish_hit 393374 773096 22901 (by decide +kernel)

theorem hit158_3 : ∃ t : Nat, go t 158 313 = 158 + t :=
  finish_hit 158 313 178 (by decide +kernel)

theorem hit159_1 : ∃ t : Nat, go t 159 317 = 159 + t :=
  finish_hit 159 317 143 (by decide +kernel)

theorem hit159_2 : ∃ t : Nat, go t 159 316 = 159 + t :=
  finish_hit 159 316 120 (by decide +kernel)

theorem hit159_3 : ∃ t : Nat, go t 159 315 = 159 + t :=
  finish_hit 159 315 359 (by decide +kernel)

theorem hit160_1 : ∃ t : Nat, go t 160 319 = 160 + t :=
  finish_hit 160 319 232 (by decide +kernel)

theorem hit160_2 : ∃ t : Nat, go t 160 318 = 160 + t :=
  finish_hit 160 318 8965 (by decide +kernel)

theorem hit160_3 : ∃ t : Nat, go t 160 317 = 160 + t :=
  finish_hit 160 317 71 (by decide +kernel)

theorem hit161_1 : ∃ t : Nat, go t 161 321 = 161 + t :=
  finish_hit 161 321 1399 (by decide +kernel)

theorem hit161_2 : ∃ t : Nat, go t 161 320 = 161 + t :=
  finish_hit 161 320 355 (by decide +kernel)

set_option maxRecDepth 8192 in
theorem seg161_3_0 : go 262144 161 319 = 439176 :=
  verified 8 15 161 319 0x6b38800068f410002522500015b4a000052bb0002eb8d000013290000a2c00000013f 439176 (by decide +kernel)
theorem hit161_3 : ∃ t : Nat, go t 161 319 = 161 + t :=
  prepend_hit seg161_3_0 <|
  finish_hit 262305 439176 8172 (by decide +kernel)

theorem hit162_1 : ∃ t : Nat, go t 162 323 = 162 + t :=
  finish_hit 162 323 121 (by decide +kernel)

theorem hit162_2 : ∃ t : Nat, go t 162 322 = 162 + t :=
  finish_hit 162 322 47 (by decide +kernel)

theorem hit162_3 : ∃ t : Nat, go t 162 321 = 162 + t :=
  finish_hit 162 321 3388 (by decide +kernel)

theorem hit163_1 : ∃ t : Nat, go t 163 325 = 163 + t :=
  finish_hit 163 325 9844 (by decide +kernel)

theorem hit163_2 : ∃ t : Nat, go t 163 324 = 163 + t :=
  finish_hit 163 324 293 (by decide +kernel)

theorem hit163_3 : ∃ t : Nat, go t 163 323 = 163 + t :=
  finish_hit 163 323 4067 (by decide +kernel)

theorem hit164_1 : ∃ t : Nat, go t 164 327 = 164 + t :=
  finish_hit 164 327 521 (by decide +kernel)

theorem hit164_2 : ∃ t : Nat, go t 164 326 = 164 + t :=
  finish_hit 164 326 464 (by decide +kernel)

theorem hit164_3 : ∃ t : Nat, go t 164 325 = 164 + t :=
  finish_hit 164 325 2706 (by decide +kernel)

theorem hit165_1 : ∃ t : Nat, go t 165 329 = 165 + t :=
  finish_hit 165 329 400 (by decide +kernel)

theorem hit165_2 : ∃ t : Nat, go t 165 328 = 165 + t :=
  finish_hit 165 328 184 (by decide +kernel)

theorem hit165_3 : ∃ t : Nat, go t 165 327 = 165 + t :=
  finish_hit 165 327 2441 (by decide +kernel)

theorem hit166_1 : ∃ t : Nat, go t 166 331 = 166 + t :=
  finish_hit 166 331 583 (by decide +kernel)

theorem hit166_2 : ∃ t : Nat, go t 166 330 = 166 + t :=
  finish_hit 166 330 189 (by decide +kernel)

theorem hit166_3 : ∃ t : Nat, go t 166 329 = 166 + t :=
  finish_hit 166 329 111 (by decide +kernel)

theorem hit167_1 : ∃ t : Nat, go t 167 333 = 167 + t :=
  finish_hit 167 333 1713 (by decide +kernel)

theorem hit167_2 : ∃ t : Nat, go t 167 332 = 167 + t :=
  finish_hit 167 332 1628 (by decide +kernel)

theorem hit167_3 : ∃ t : Nat, go t 167 331 = 167 + t :=
  finish_hit 167 331 262 (by decide +kernel)

set_option maxRecDepth 8192 in
theorem seg168_1_0 : go 6291456 168 335 = 6650865 :=
  verified 192 15 168 335 0x657bf10028662b0011dda300a6cdf60010d4a50027da350020545200714cf10055989700539c89005a5aba0043454200915449009674af007b896300a67da7002687c20043f50600636f15004e07c8005568880090cf9100135bfe0072c9ee000032c900288b81004176e60010f3ca00a27a9a0029944c003dd983000a5a7d0080c59f00183855000e8c9a005cb1fc008e22a400848e43008eea760074e71b009236e000146afa00132ca0006b27d000403f49002e668a0029d7690076b78a0074856d0043981d00361cae0042c6d100224c3f004fb8f40047fe7b003c6116007d410500481543005daf81004c52a90075c03b005fcb0000481ff700757eb000032957004a61dd006018f200474fa700519563004be975000e8da1003d1e87004886fa001907e9002407570002153d002a03730019660d00355048001b198e0003640b0019b162004ecb9c001e14f6001766af00694ea3002b726d0061d586001833a5000b8c02004e1ab00018ee5100287f36002b26440057cfb7005235ef000abe4e002e5cec0023e1fd0034be1100115c47004b9df300204a6700050bf1004b55bc0010880500422dc20031acb6004b5f840001b1c3000c919f0039b10c0002da9700421e36003453350021aee80009c5ae00341bff0002c233002d4d0f0010350d003923b0002f9d6f001ea0eb00211258001eb2ca0001e25400273d6d003ad67a001d182b002ec2f40001139b00080d64000216a200394902001e6bc600049bc30033df8200054908000042020030a8ba000f6a810020e808001e42380028a7b400095f4b002d8f1500160f0100112c1500167a7800178c7a001f25b00009f68c00042e64000005fd00052efb001589ed0013916800128c230011a19e0008f544000b79d90010504f0009b69c000155ac0001cf7f0000194b00066864000d00eb0002a2d400008b8b000b9f4d001371650009b05400119f63000f9c96000e2d2f000e13820002700c000a3fe00005e1560007c5d600049f1500009b3b0003f76c0004413600022ef6000168b70001c9cf0002a3c000019fed000001890000014f 6650865 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg168_1_1 : go 6291456 6291624 6650865 = 24090074 :=
  verified 192 15 6291624 6650865 0x16f95da00d36ad5002307800130e0af012bde5900692074016f5268008193a0010e4a340143f88c0038adde00ae0ad600534fae0036775900e3a0460049f6a9007aef6400774cfe00e88a59004f2739004b91f800f29f15006c609a001452db0128686f00f24778005424cb007fd5dc01425fed00e35bec00aff7fd006563c00097fcbe00520a280136cb9e0157c43800e32f960069061e0079bfe2005e8719000d698100dbcf89011d192800bbef9b00006cb30147f766013ed778010366c200fe56b70025b15500452de700dda10d00195b0201183a7b005fadc700a3736300442dd2002920f1011ba50c00f34a93003f15c9005014d900d945f7011c715b00aa1aac00fc77ca00a2119000691c3d012a845200c52389001ab7a300e1002400e216020092a93d01244bfa007c6b21010979bd00f75398001a3db800d52104010e637300415dac002fd09100c279a000c737c30086e00b0020e8620043892e00ddd0570021bd6f00ba3205002157b40078b76e00c99b820074e47b008e63e900d5838f0001a351003485ca009cde5900ae4d2f00aa17aa00e5fbfd0109592200dc56d300a310f6010fcf8f00b33f3500eb285d00e6d5b100843f2300d2def0008bb401001a42fe0079ecb300b50448006adc0a009b653300551947009353d3000ba98000b4a88b00a40b5000765cf500d88639006b4a2100850ee700a6759f00a204b100eac398000ac09a001aa6b000d7e3da00c3756d00a5c6ec007497ad00249cd4004bd7ab000e38940009287000c65387006e901b00b5869600b669e3000ceda00009424a003c1074002dc393000f95e500c569a400bae060007c30b1000bf957003f591900cfee8d008d5007003f903c0078b7620074edd200b5e4600018e1f5008dadb0006c366c00886f8400b151df0038e7b5006aa1a5001e84c800b3559f0070389f000b612000c27a2a008da59700ae0e5b00af0bb900aa9a1200a95cdc00480dc900b33fd8008664c60070515c00a5534b0061c0910059244300bfb2c800799266004662b1000325ff000d99d800bfa52900386c6d007db5aa00657bf1 24090074 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg168_1_2 : go 6291456 12583080 24090074 = 27730758 :=
  verified 192 15 12583080 24090074 0x1a7234600a09c7f01625e4a00bc027b0061e366015ced900115f74100640983002111580015a8b8006fb17a009dc91d01260d0b0021979d0159c0d90041aacf000f60f900b9dcac013fd47800a153a600b345cf00b506d9008d75ea005bb87f01d928010138f40a00dabd230009cd630190ba57004395ec01c09ae9007db10401862fb600d2bcc600c6d72801b671ba0072f9980086f78501558dbf00b043e500ee0e9b01fcd48e018ba73200b1c0b1003b5420010f619a0081b017017aad4b0093de0600e7cec2007619ad00fa8f6500fef96b00f8079f009004ac01392c7600c0542a00b97fb301e6a9760040f1f901dfde1c00e6460c01009562015ad0b8001b57a0007c6f0c018304dc018064ff004409130040a39e00f78dee019b6de201600e9a004129e3004302f1019a366f00876c200012a4ed0089cf9c019eb4d800019e64019d63da011a35e10130d14a0128896801d835e2001f3db40139e30501ab615c01b2774200340f350052716501bcf44f009cbee9004227730001f8330128f35a00f5dee3011bd3e90066f53c00488c3400ed272700dec77d0188df5f01d26999005b05e600a16af4013dc2710028a5f40036cdd5015b4fb401074554014d8e460163b1b2000a0f68004dfe59007636da0139e07901736f5100fadddb0016ec3c0135cac5001f15b1017e2eeb00e7fb4500bf191000771bc301407603007fb4f10075519200c6521a007e5a5201a5f20c005a849a0167926c0078fd3c010ad0fe01ae45b000f7eab50133d449017b4ed800101593011afae400119cfd005d945801450ffe00b2d5700063a5f101979a5500591a9e000382a300b2a95900a2392c014dcd4300c5ec47006c3bdf00466ba7008a2e6f010bf1be00e0ea8000e48d17012b20570072a67d012150970134c3580112199d012b5dca0177f3a7010ffeeb006137f900e522a40045cfb800ef6f9a0034a56f00aaca700125e4160174a29600c390f500310eff00488935017d1855009396f0012867fb000e8928016d9d61010fe0d500fcddb300c9557500b3d8bc002c6284002b8cfd00a9452b016f95da 27730758 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg168_1_3 : go 6291456 18874536 27730758 = 37248524 :=
  verified 192 15 18874536 27730758 0x2385e0c003badbd02ea3e5300f3071f01b2089b01e0d1ef003ffa5600ddb69d009bdc59003dbfb200c0c50a016d61b3012f755b005c2e72011ee500008a067f0235c3d202bdb03a012cce8802abc39f0006c6e20116c279001a1e4e00778c62000243450211369e00efd8d300b0179b02cf26c500562c38006e219700af1dd502bf19a30078b51301167e9b02af376f01134bf101b3bbc60074f75801b4ae52013149c301f3a13701e36f80020f0fec0038fa5f008767e10040072e00d6813d012a25f001a33e4f0148e2f101f45f1500db2bcc008f41f90267d046006cce27018cb9c000d9fab70214269d01995be102170016022fabe80080949a010ff39901f0be8c0140764b0291b68c0101b0fc01cbec5c00f9c6690285c29c0021bb5700f132e900ce237f00d3838d029982a30086428601b8c005013333c301f9106b0187240e009f1312005ef4710108284a027bb86000916c7800944ec40205f817025165be00ac39b902181273012e824d006d40cd008ec24001800c58002f0f800250227401b39e9400af6fd9024ddfe6021efbb6013ca24700c7e5b10246cd7b01433b490274545d00ea9f19020fefcc011914ee00321733027f29d800d15a48026b6a7400848c2400cd0acf01f156a0016b577101f83be8009cdbd0004a1e3800047b99014fe46f000cb7290061e39f010610320190fb2a00bfcc9d01c019d1026ba53b022c300702702471016a0fd701d68a3601a8506101f410c6010239cb0105e75e0274526500a4df9f024e31d60259f55001b8fd2e0255b5ac006cc54f01b8db4b02231fd901454d450246fbb2006f5b6f022860c102168182005f247f0239b8e100dd5a8001cc129c01b3937b00f1ccf600275e5e0226a1c001e0761801bffa0c001a5c0001819d200029f3e60166696b02274920006e955f00a429330200fb0f0001f98201dc8864019c51a001c33e4a0043f936011155ee00f5432801cc63d100e8040d00d6a2c30215042f01d3dbf6004536000045542000a5e2c6024696e700868b760014973701cbb56d0119708001570fb600b7eb4800fe3cdf01a72346 37248524 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg168_1_4 : go 6291456 25165992 37248524 = 16768000 :=
  verified 192 15 25165992 37248524 0xffdc000105e56800b3d37e025b632100c3f0fa00ea30f002de818a023804a3037a8fae00520dde03913f42022af939021eebf9031752e1009052e8011bcf210065860901d827e10357dcbf020ff9590176d50200f07a24004c1e3f00c2e747011eac870376c66100b363180109194d036fd0010274277b01d81e96037e216f0237929b036410bb01a3762c00b0d86803891e510152ad620300bcd10025acab02233481031332320350cf0802774da50248f1b701f60d99023ccb7e01563d8f02c19f9d00c9c2f6030fc0af034e4d4c014c3fee01a55ddf035b3e4400cb99f20301c957028de1c800dd09fb0260bd19034f5dcc02889a1900c9b64a020d8c6f01ac3cfe022e5fb301279b1500d1aeeb0079c526005f64bc0133592500f1e1290233422301b565f20368bea4016489f7031760e20102a455008bdb6000adba490246f68302f5bc3803202eaa021c74f500df0a91021e33f50046722500564f0a0140263200d05f94023017100201c2e10215878c0046f71800bce74d01db0b510052ca2902db66530130c55d01cd543701b331c3019002dc03439e7200331120023420af0062f90602e7a73800070a930350a27a022a30db032bfb4e01f9a3dd033f08df0037a61b019f2f1201cd49fb0293141d01d64abe018caa330154d3f500992afc0110e90101ca033d00717f03022f3c2a026048e8021218ce01233e2d01dfa5bb033ebd0c01f6f48900dd8a50003b59d8008594e201a0e11f01862c1502db157f0320a4db00c0ca5101dd165102257ff101b2e9ac0231ad150171538c01a6d1e9019a612f01f417ec0182bbc200d82a7603139cac017b259000e77c7f00e69eb6012ea1610319a32602889713027adf1f00e380930164c31602a6a9d4016cac740090b84502de2d74013b15c100cdcc93009bec2102390f7201714be801c70c4f01a2bbbc0156137500f6f1d901b872a502f259cc0047b13d009c28a601222ee70032621302f7ab9201bff58202b906480153347b0198a3b8023fb6d0027c84490240396400af397a02cf79bd026c5c4601123ec502ff7b7e00db0f6302385e0c 16768000 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg168_1_5 : go 6291456 31457448 16768000 = 51143881 :=
  verified 192 15 31457448 16768000 0x30c64c9026e289902d0bd9600e6d3730367d09a0240415101014b2c000f29f20076122003d85f0103f89411007b73c503b1e434025eefa50385059f032facd601522efe026f29be037dbf890322dfa200ad9f0202a7ae8901f43a4a023bb50a0376590d002c4b9d02fadacd0341b8d90073cc07036f115e0423c99701494d7b03396cd60207c93d039112d801350aca0041548e03519481004512670311bfd60189df99025c874200d963a10338464400f9519f0010a805008669ba02b4151a030807d901b1e01303006ac102fecee40290cd5903e5afa600c0db4d02369b8b0284cc9700db4adf01ceb90b00015e310165885301ef913100c7bd9a02a7010001a5d1ce00d0a2c103f0c330024ceba7029de2c2029292a5003d435100cd82b502f17d9b026319b40309334201c3c030006f75b303b2008302c9807a0136e2650168bda801a52e72033019b6012ca5b9005920e30170a9b802e392ba0037345902b33e0301d43e810025576901ec5b0e029093a3038d50dd028c4268038a67df031190f802f9caaf0188b0cf01bd258e00cf3f84004ef1bf0115f08a03d2826b0166028c032ce63602530f0501d0b9c601a50e5a015a513901c14ac500b1bfc7003d834f016ef3cd01a341b3002dfcc803c0c9ce005f148003b2430f014418a803e0170f01efd1d7026b9afd01b3e13f02c12c0c02f5943203f9beef013191fb0287e2230024d15802a004c800de7aef0176a9c30364902501d87b480335f803020cc0b400c1aded018e54b80141384201c2cde300a4a4d5024d3b970376d661006ff26d01c85e2c02998eed001d4a3e012e4f86010baa8501ae315901ed655a0201a67e03817faa000744600201f4b301af5bc20042240e00feb08903c4ee8f03dcbca503c9250a0113880e0201e60002c5902401d5bed90155ae9d013dbbc401868b4401a968a702b99d3101743e3601a00c47034d9af101df79d70092ff9a01dad01c00adbb5b033e1e3902ba9dfc0277b5bd004cdf3903425047003ef1ce005caeb702b1fdf8000a30c701683527029fde3a029e5bee0076cc0402d52a9100ffdc00 51143881 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg168_1_6 : go 6291456 37748904 51143881 = 47399393 :=
  verified 192 15 37748904 51143881 0x2d341e100212c9e046efaf30288c03e0501fb5803b6240e01ee660a00ccd01b0480231e022e3030050b6fea025b50b4044dadda040399ff038545860063f85704c25873028ac97700af7b6703b9671b02b8c27c0442b14e01719ee502a3905104208c9e0281eef9014992ed037426df04c9a1d300167dd8023267c3018fdbad019810da021bb4ec01ddc5ca0233ad25033cf18e04a58bf5047461bb01f6eb04021c31840381d0f80085e19802aaea2c02c88658044fcd320366283f000c68a0025c3fd0028603950218e7e803ff4aa70140f78802014d560098b16504a2019b03fd0e4101c9e8180431bbd30267c26d03fc03660210c5ed02752ef202c14e1d044176b70443e4a8026a412704d2f9900355a0f100b45fbf04abd15d003a4e5900a4a7bc00bb2ca900aa0fca04adb03f03c829aa03b25cf70341402602222782040254d400b256d9047afa6e00cbe4e900baa36f040174c100f8f9b300974327011d905a04b0d288023356f80078e76204b13f8e024fd2eb048c2f1c003370de0312a4c80068cbc8015173950063100104c4893003008b39029a36630233a35b049f043104a0a74201c1c70b02cdb01501eb9b8c04bd375702e1f80d010d4eb600d00f5401e1fb90044d83eb0258b0f6006290ea005ad68a01e6fe6d02c945b703174e8e002fca7b035db1bf026c007e0464af0602ac1893006c207c013a918100c6404201ea9e1801d3e7cd01c1f04e031b7cdf01f14f220237c151004b9b08013cc83f0376a289011be6cf03d141c302b0f6fb014ff58000459db8024ae73203610e0b007ac7d3027ba14603a480bd015de11d0283b48403c2df6801df40fc00e63bdd02016b0103d400d803123933025c59f003edfd47038aa35200480bb5035f6c2903fc040a027c20cf00881cd7020a585d01360692001880890287fe990306cc2e030eab9b01decf00037a6a5201d32603040abde40435eec203c3a038031fd5c30086fe6a017c759f0032b197045e70dd01d10889018434b002dd5611029600f7043011b401f88500036d1b2f03bde13b02e8a870032dfdf50278db1c030c64c9 47399393 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg168_1_7 : go 6291456 44040360 47399393 = 12080030 :=
  verified 192 15 44040360 47399393 0xb8539e004f3e2c05809dd501af02d402d1a55705e24f9e0252ae3d02be7c2b031ab806040088e9009296f7035ad78c02a375040031bc62016a949a05d1c1b700592b9a0195d7480345204c05743ea102455f4601923a0d05e229450288869b04c3eebc01aa9cfd055d8636047de9b300a8eaa40549c0220511bf2c0559c9cd041860060506cc6c016bedd901729382007d38b0051d884504a31ce802baffdd040d75d301b0802305390671027fe6b101b26f550447a4d505102a2202e90cb600bac62e02a3cef00522fb2804650edb03cd8e67004e821904d8dfac01f242180131f2c100d4e4c5014f6ce0013ac9f6001d62ad0025fe7202c336a305a3ee6900b54516016c5146014b6024029540c20333837203a14a3c03ad1c5e0283f430021016d20169f7530424915d02a143ea05a13ca801ba808d034b78cf03d943600380a63700438bfc005c7776023128650228627204cc24b30099622c02c3c69103dfca630241eccb0017bd9400597a6e0406b9e5049fe34c058f24e601250bdc0253ec0703e266f6017f0b32055710750231ba3100c0bd4c0508729700152eb204e51ae6058e275b037a7b6805169a2e00127eaf0044daa2052d680702ae63cf0260e0a9006e58c50507da1501ff950a025e4a3c04beef69024cac6f0162c65c01a7185f00a48f8c02ee5ff3024cece101e9f61403694a1c00584a2501823b950254d5ef03635052055acecc03799ce704347a3b01900758049e3dd5002659bd0067776504edc0a100b8216d05580d370440aef6017468bf055fdf5c04adc792038e2f58043be93b0400dd9b054cb12f0103f3ec0082d8a500dcaaa9034f79b901232814029e07d4049d4c5a027cf9ac043c2129050f9f9002845cb0034cb369049869260171db4300ce895e0204746803ff23ad04e52fae0353893903c8a58203ae68060161377501706c7b042b848103d5e4300035cc9e051f2c71048a3af9008f82110504b2d100c83ce7011a8dcc02baa6be0352650104dc16d10295a79701d5869d0383270f04f61af403af9c9c03ab0cc40530599503a450ac04d7dc1302d341e1 12080030 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg168_1_8 : go 6291456 50331816 12080030 = 41699705 :=
  verified 192 15 50331816 12080030 0x27c4979052b151c0161ef0705ca7e7903b9da3302a90f060213d4b903aa315b0697355a00cba5d300b854200183d02701909de3025a2e56063c47a403210b7c017dd6cb04fb257e045ee95f04007a2f03762a430090765f0365eba00570973203cd777201edf7cb067d0aa5053c80c601458b8b059658610365e58003d673ff0522070e043399b902d4e1490678fed3062e3f1c05633e2f05ba917e03ff41f404596b10055918dd02feb0c7065b13ed052141b2045dc0500079633e034ade3c00cbfc1e0119d98a01291ce1001442550229a8fb01cfa03905abb8b10626928503b44caa055a3f85004259e303f0686c043d47b00129c48e00b9fa0503869567056c6115057ab88502d6033e053581220019881d03d6012a02218d94011bf75d0134dc6803076cdf0054524e03bd6dcc0212acb5059426c700b2ebf8057f23d9055e99b7026bc64b0169753104d86ce80250d77704f61a8400ec7a7200bf257304863a35065a36c004c614990232ce31044b92c700002dbe007a4c200499083403388c76016469dc05ab19db03b52dc5034b61f401b2ef7c02851ce304f6697d02f2867b065015a701a8363901969f4400dd3605056858d2042f6447004e3229003773f704512f790258961c01971faa005c8d54018c58380588786d0137e57f0371667d0220ceee04965db603ccb501059555af02c6c15801da7462029c3e470536aff9031543270611430b05bf74ac009842b602baca6201d71cb802d5f935036e5df904d0f9ce05b9f73d057f9c62034450f9006511bd01c81234018e7c5201e2a32d0489ec370445745503e1a25605004b82023c30f30070d2c700cb4b7f05a379ed04a0cfc7053a203604ef1eee0518758900a0393300caa61f02e15262013b167702841eff00775cfe021c235f0138085b03e3cfaa04dea3370122967300b10828039b854b00b5f1ed05c3b03204b89e32033a6be803162ad901ca59a70560576c0131b764012efb910553216c0358e809020a50f30561c83403d45046054b971f053906cf022862af04fc338802c063ec02ab773a025bb11402c7476800b8539e 41699705 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg168_1_9 : go 6291456 56623272 41699705 = 118364976 :=
  verified 192 15 56623272 41699705 0x70e1b3000716c0a0097d61402943276076967130527e842048a601c04dabd6d045d389c068efc6e064a2ebf05becf98069d65db075125a4024d01490177a54e05a11b7a04e7e82e00ff4018031cf7fb04c2cc9a0580923d025cbbfa01d39ab805ec761f0387b5f1061979c802e0b662021e61c3054a20270351630b00c4e6c3018f78a0051e737703fd0f9c0685102802e7db7205b114ef0496a07d00e9dfc1072e87e50170e46404e7bf3c02e32026037e3c490202ecdd04366e9200acc1b00530636a047e656b07085bcb0741de69010737e104a3f1ca0287dcac05fb14740593a29a05ad520e067f31c50469aee3029c745203a21fa002449aee04bbf5ee0261e19b019aa53d01934de201136348066275aa058ec23d0514a1cb01a4e41205fc1bd102b737300421ea5c050cf383057db185030abc3002bbb69e04685d7e040ad970036bcca406b34d190098257e071dd85204db23a701eac92606ab9a2b0661934802d85d5c01d9f54f0279b86104b8a7640156588c0221052405de70e1051382cc040d1c3f069ad79c03b6e1b60367d363016f6da10287cbde0612868801a117a7037bc2190633a2fe05446429012aacee00bde09804cb97d603fb6c7606f9001c05d1290c06a8080f01df23fa001d6aa503a1399e02ddeedf05cf708300320bdf04c3613806ea267302e54d5805e8b2b2012343ad02cbe5c600fc4b9c0687480904c2be5c04a317c20220ef8404d97fd100b76ddd04ccce020344c01f048f874d06179838010a33410602a3f400522a7a054f048d00fab0df032c282d068a46960589d9730021f438044d38d8016b2a650253a14906c207a0034690cd06494510064e3438030f0f5802ac3a580359c9ed03619ad703f9261f02ba38f9021d0ead034d712502b9b176033409ab0078dbbf04a9f18f06bfc3ba0126982005b0390100cf8b14031bbfd701af95ff05c8ed990695c07e059d6de705949d8b035506be060c34ef03df6d06027ea6e10548328603e255a60586089203551815042d7fed05ec1edf04a3c68700fe931f051332e706a9625602693bbb0293b07b027c4979 118364976 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg168_1_10 : go 6291456 62914728 118364976 = 16348980 :=
  verified 192 15 62914728 118364976 0xf9773404171c38015fff9305240bc104c13cd3070737f104d8d85f01fab87807caa08600531b5605fa407f037ad5f9005dcde104cb0b2f0477aa9301cf6f0b04a3146406fb1cb106ea6d4906b67fd603055d4502d20511001ced1506d6b4a300442b4f075bb7c707a53fac071913f30030e7bd0076e9e00386482c02dee752031e6c3002356d8802b659be052332c0055766c30378f77903bd9b8b02be14e0053f7c7c00c5746b02e6705f063ff4f702710d98045eeef900b4b05f03e3591400c2e88406ecd85800ae338f051f301e06feea19072069a20371090f06dd967204c987730099680c02cc1a4c0392e4eb06f3c306070c0937061bb01e017593b8005843f1061f9fa5074f429a00a2940904abd53706bac75b07e3fb8a067863ed031ab0d2069daf5207d35b0d0606da4102a0f6b002a43bec05d05597002aa002005255e001951f4c00017e150065d4c301be646b03ebaebe01dc8fe60045b06406c5df0207e07a1302d5cc99027a9c560645d01b006281d704d20132040922a702cfae1a00d5a30a0261e2e0013230550092d13a0406825b02565a7c016850c00625fbb602746ce206501bb2078b0d02065a0c810045a4f705bb45f306554331043ea347035f678403a28ada065c201403904a9005470f42036b742c056cebb903e61012068e099a01b3317601cb9d3c073e93cc01c230de069b415d012ad22f055afcc8076e165e0654a465026e2a86024bafaf073d194200f402fe00ae695d04e5ba9906e6656f02cf127402121f1805fcdac6067d82d101185f3b05a7c50200fb858404e674c3009289ba02fa1a7b0336cad9002b66980014bf2a02b49bb302fc12330063417603f5cab6041119c000ff610d063d4c680090e8f000a6d30802f17fa603458fa3074800240066c0c4042efd2106e625740614ea450123bd80048521fb0532d788064f7281005dc290014064ad03c32fa302652b2f036af7f902112eeb03fc185205e3b48401813cdc05d406db073d6f610634b37a048add9b01473c25059747be018fcb5006736c3801fdd040041cc3080164ce08072183d1070e1b30 16348980 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg168_1_11 : go 6291456 69206184 16348980 = 1883471 :=
  verified 192 15 69206184 16348980 0x1cbd4f028bfb42062b2c8d07664ce608318d4f004bcc36004992ce038decd3038989ad01a3d8b40821968b06e72bcb06d8cf1b0166995005fe7de40512649a02e0bdd405eec19908d942fd07d9e7e40000e8690398a4dc07f102eb010d31e004f6587d05e810ef07735b650771b5de052776a8069527b003582dbe049db82808675e9707fac2d5025de04908dbf091067e2ca50271c061025bab7803ed0c2e0308cccb00cfc5e1010d41f0030d1e52088e9f9507de0b2202acb418050956000443d1fb02592544030a49a704804f64052c304105b59aab05aaa292076ad72507c02f160331ff99040f88b90698b366063f30030798be6907abdbd60139c83e08a46e1c056ae06301d0a19902974973016acc860227be0907f6135f053f54b9014376a304c139f203fa5353041f3543019fbba40546015d0059692306536e3e067e6144015f65600385935f005268ea04482ecb06cd99ff05a77d0b014a816b000fcc2e03bca27d03b6287006556d3e083080ea02b1f6a6059ad851007b8f060624926c04fe85d805abb5c405bf5ba106b38d4b07ebad04030fc83506d2f3ba06c5e9fe076fb8a7043bf27a0644506105afe20c05024f1507b72afd03039a5801a3a85f07504500036f91dd02abc4fc019841b00117421a017a2f8807a83d6800ce59de07e759a402e2f672012fd7d1035f9a670157ab3b07d226df01aa83d20264f67b05dc035900e6c09506ce371b0505244303ee29780214ece202f254fc02aa9f730526aafd05f7dca30310fd80015e6c12049ff44b04890d9e06cb6e4703fe3b83014c8cab0843f93e05f225000504138a04fb6fae07b0c82c05d8582005969a20083cea8106ca9e62083aec8206ebe2d5052e3a0c07db560e033ae281036ed9e7047ed8af0279b1a00557788a0191e28807c7d987077653f904136a08030bf74003f04621070cc311068381640587168d01f9d3a706356b570264ef43040c89d705e0282603a3bed60637bc5c0144235806c1d16902daf6440381517f01e3bfa600dda83807bd604f0431ac03012e56ec06b620e904ade7ff02073cf900f97734 1883471 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg168_1_12 : go 6291456 75497640 1883471 = 100076697 :=
  verified 192 15 75497640 1883471 0x5f70c9901805272050ab6cf000aea78094f6d270024ec570527f7490722933c046e5fed0779b1b505fb6ace042abf650153fda607c0b058097ac3b102cc9439078be79306a7d80706757457022914bc05a4d58a075fdc99040bb7b30028391c0539139b0404e0c605569749045818de069a3dc907db7ba102607a0b04b6752101d42a96016d37dd0082261f080fb52b0984e9b4086dd80808bb9cfc019b18de09763e550684d11b0870ccec0783c3c5020790630123d31200192966096f5e76091689e60423bc9e0724986b049c588b066732a608bf4cdc05d9ed11090b9cf4065b6e7102b619d20519fc30060d6e6805d24c21038efa1a011762100633700d02a552f201cdbf5902e8f4d1049e2c2f03c576c1031727fe02ea18dd08532b2b02bcf1560096533b08b95002093276d4077008fe08bc47c50407bbc30884f1ec00742d85073c63c6068609fe060b2b950946772b0921b6030430d73b082bc6790682df93071378e802c2a161032297f6028b10540130dba508cc1c0d0305abf205358909056d25c605d414dc03e2cb8308833867019b9ff2015c815004d9f1d401a530770713073508aa65b401a9b92d056a838200a9240400b97f6600c008350496ada200f4954704e961700713c0a70822ac64029e49cd03913a56039028fd04db0cd0065c670b06a6098700eefee308b61b3501bf3d870914ad5406d9e6cd042e8fed078133a7024ac086037a522e05ae9f0c03404cff07913e70072668fe056caeea00cd2b240211e39a058f4e3801a81da50553a81902adcf6b026cde23008a908d01783486022b8e32088e1e0d07a629d904824ccc026e4a0a024e4ab70383427e03583a44088d27c8013298c205bebaaf078e7d330460e64f0666aafc080857a702333a3305d0d88602066d9703989255011682e508674ab70251536e014e739b003a373508eec37502cbaaa304973f8807fa899b02b45f95032ff1db06e9ef9d029f4b82051091b5063a3a41068cbb23024a2df803670d4604c806a00705240b06270f8d01ddb53a04a7f60101374188075378ef06d937ba0125354d001cbd4f 100076697 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg168_1_13 : go 6291456 81789096 100076697 = 12114458 :=
  verified 192 15 81789096 100076697 0xb8da1a02904e2600b3637904d1238f09cc8c97058bba590941dd21037cf4b601e941e407bdfad003a6bd1d03dd72ba072b82f708da0d1f06b2ebe5099ec5b7057dd883089d244d09a2304906785619015ba71505b865f00380daa404ec3c560140bb6a0084b2d509c330d9047bfc6c03fd923208469970008f048c00dc21620592ad3d01865eb902dfdfc7097201f403d521c0090889d40697b4db011aff9f09dda7ab060e879a09b5e2a302294e47057f2f180988a4e805f4a40e077daf8a01665ee5080477990184a93c03c96d010756ce2b04ddfe960300d07b08b58a3003c7549a0028f3dc0684274c027a3616072355050239c32a04d3654602d866b30760656200bcfe0f03cdcfe2082a7b17093029d7011db28802a7c73a077e4ae0056fd6930695d08e094b772d0759312a0603e78c05f3421901f88c29071865e1097f9ece047d6c6c0710dca401b8088d082cc5bb078289ee08b9e8c301aefc1d0677d9100a1776ce046391d3032f6b4007c91bf30652206b064c177f0914bb7d005996bc02d3710409c0504a048b1976089a19cc014ffc00005920f30029418b04040c1c03af554308ae210b0176a2d9095dad2301a7561d0261d730018c45a509276ceb07e18dac0452971d037f97b7053a5fe30909231c09430cd808b1d7fa0458b72401a9f140089c141d007d44770999c7ff090a4c2b02ba25ed007111b9050f4b030599217407cf7e3d026bf94903f2dcc30205f41e0320bf8706b2ceed096e7807047af2e3006832c006cb39bb007c437007948b430767f267091acc5b0511f1ff06aac19400491489085b16af0822c47c015949ff07da3cec08bf5d3307b78aa3006dac4503a464370271c770034aa1f9043f959f0363eaf307c8be3002b031e4047e461b0961ba4000c7058a00c3955d06aff404070b3a0c04eff85b0705b166052fe3d403dfde00003ae21c0035138509894e280483ed1a015519db07dd0bb605f3e03007829e89036fbfd008a94bb3009e7bc0066ee3d905596ffd05aaa05b09c05f7b01039d1406f3476b00c85f2d01f3e0a600d7cab306d4c24505f70c99 12114458 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg168_1_14 : go 6291456 88080552 12114458 = 37636395 :=
  verified 192 15 88080552 12114458 0x23e492b04aec84d03cb554204250daa08f651d404988c6c0867962c01a865ee0ada2af107fc71ec0b09973a09c5b45e00852ad208addc230690bf5f0b12d27907eb5ee20298120b035ea97a054623350a28a94c05245f8b02ee8043028c5c1c0934261a02e61c3205192a8b04f1f55f07aca9510a422dc90ac6809008c212bc015e7f44070b3613063a6a980afd53f60aa2811d0250d2a4048da02b068949480a1e6b1d01a9b74c034767f90083a5ab0262b79b053b9873082698e901d3548000b76ba406e0530a008195e70a389df904b1314c04967af30588573807255260062f635a009139a0093de20d05c99ec101ab82e90a6c244104a76a16086d554c0002f5ed07ba2f5e08a0ab3c0a8dd8310a027b91039f0a7e0a92f7420829fb8009f627390373ba1a0049ebc809e6ba6d00897a60041f2ab002027c76062b3ff50a93f90b049c5022097d759c014ab7cd01be117c03175f680269a6550863e7f708b2063d007ae53206b73a3f04866c5902baf8ee0a4189fc05bcb3e200517dc80a52811c02d058a90079e372015f2df800329328096e50af0768113108a5a44a02e91ab00002360f0216fa0f040a3b2d0129721104fd44db07c1f4ca02cbd64a083aaf3e03a0f90e017646ce03d535f70a58e3cf05f8d000000adf6e05e4794a023acfc504478b9d04d90733072a9879021c16e1069c820f04149c1503efcfdc078f2765009be72906af3d96003271d908ad84e801f7da8d071a35ca099d5f15052ada8c01978f7301f002430684afb007fc7d30024a1170062779c50a86e7520a8b9e8a0233ca430546c5270576e31a0553e1cf07a72d9e08a0b2890840f0960612289e05465200089b197f0a18796c0825b560005c567b0a7e07a603ce237c057d6e480875dcad007419b308fec33a00c3845b00559cbe01c77681092ce24d09ddb1f3056920e9031a3755051469f9009645dd04ec32e90a354cf4082cea260236e15906de687c04f688cd05ff9f4a01fe4fb30245e85406a0b9f008d245e30a7e128100c9ac5e032cb0870023fbbf0a211ee80a5878a50a2a6d9705c025af00b8da1a 37636395 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg168_1_15 : go 6291456 94372008 37636395 = 186650249 :=
  verified 192 15 94372008 37636395 0xb200e890a14081007d6bd8705efe0f200b4aab40b6dcced08fe2acf0307163503e38a9d021b29ec09f82d9d011aa7260a7c51b5015d8c48009292d0083fe37102fe97460a326bba02af7a9a09c47570073b2c92032174e2073817c608c19944069b07ba09926db8089f049b081bd66d0ab5a33705d7886f049f628806fc716308f36ad902e5061307c39f2b0ba783c30238fb1906af879305bc16720460be0c035f3c150aac4a8c069ae4f3079be75806516bd205e6dca4017b7fd1094a92ad03131de9049bc2550529defb09eb8fc702cce7920a8beb4409ff36180534af6b037b4782084380a403ef2e410500997202efdf6a0072227608d1d1aa00b5a4790191a9f805a4ee830ad922dd0722615e001a8a4d0661349b0108cb0d0268e07c0662479f0234c0440a2e65b10042856f05ed3b66016f9ec502f0eb5705cfc36f019c139d07ca3f160b505fc90b464d3704983b9d08d600930619e86f00c007980906bf8202cc2dc200879dee03d430a80a2bb3e801cf768a01e8789704d0d24504ec93880b85548c032ccf79057f52bf010035940493ef5502fcaadf0244c91b05078c230057306f050c397002cde20e06f26dc0053525f5039967440b533814060f19b10331cb1a02415e59023c9ca104b129550190481808efba590b2351c500c4d1840a4926f4042b5b9600ea0e8f0960e61704e86a3b027d15ed03db3b8d07f201eb01a666710afda265014d0c9c0a281ec60ab3667c03c7ae650683eba40b55782b04bb094a0a72753f01c22ec305570ade09e2d78306892f8e0aec6d5605d17ad504c7acf102a9cf4203f409cb0a2063260998e256092b226c093c7746085572de072484a607047d2906abbb2b0a4f142601a73cd201dc2221077006d706733e78017e9c89085c3fb8028a443f0369d16803885116000c5eaf09dfc6b40a6eb2c40a0e2ffb08be30ff063b5bf8067a683006bedebd059304af048489f007a4d40806c524a002703e1d0529f3a908fdf46701c5a8a50a744a970755d09806c42d5f0a11304607985b3805782f4a003ae59502bd4e0203d4956c09c01a9c023e492b 186650249 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg168_1_16 : go 6291456 100663464 186650249 = 11421635 :=
  verified 192 15 100663464 186650249 0xae47c30220499202f2805f0a7eed9c04109707033abe11034156d50c9d9ffd059472d0072fa890043f3ff400da8be604f61f6e00598405054b0f72082f5ee408b3a53707b25c35007a66360744268b04bcb5c5079d51730b0bc9f70a5d55ca01a2e9a707c355e505f14dd50bef1c150166263908084ce409fcbbc20a0aed4d08a6b35c06a41ee70aa0133103512a5e043154fe09238a3f04747fdf05f0c103042f8b2300b3dbb90c68fa500231a69702e417e20718840401bf777803fabeda095e2c0102a44f56044a05c80a7012a8038cef6203f46fd106e3b8db04f052e106ab731b03dc40a207b036030a0f08660279d68b0029d2b007dddc710a74851709a3ee6b04fe13db09f5b9ef09ee6a34080497860681c30a0abedaba051b20d202a8a3190bf7f4d9072964b20257df0e0b5e1e180795c0380aafc5400502f24d054b53df0c490c10029aeba20a09d8d30b56c57a032725420baa10380a3d9e5608b6495b0aa60a410ad85a7b0587dd3507bc3825007b46bf0c3fb9e3002dcd31029885c80adfb2ff025feb160b9ea695080caa890b306f7304a816f009b45d970b7d74ba02b3946f07afe3ba07a9edc002e7a3a106bae5c2041251dc04c0462006939a2c08dabbcd018f8aaa018ffc5b094c21cf0c3cbab30765b9a700c6048b008cb6950be7eea6008a0a2c08ac6e7c01a911fe08f866a00ae7e7ea0887ffa902fa5eb10590ee480957796a0827e2680587c1890865ff5b0705dbd0002486b901bd3936018393b204ec50d60263c5f30bdfe2e709cf3ee804534feb002d8de605f000be05bac16600ef9fbb06766c2b0208a36f0800866b07cf394106e95bfe067c53bb062d81200aace0250b3bc07804b55f9c083949cc020f866d0548566300ebd3e7025ec404030bb2d7069c4ca606ce11a3068d99280a8c464a052614c90694e9cf011efeb8025f2ca204d6e332054ec9060ad9360b08c94a2904a466d60945be52056294bd042527c90747b73c0177a9db0086a34408824f5006efb4f6083114e90a47a1fc0965550805f6503d057935ea048053f905a272ce0ba8faf00b200e89 11421635 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg168_1_17 : go 6291456 106954920 11421635 = 36684310 :=
  verified 192 15 106954920 11421635 0x22fc216023eed3a04eee3cc0a9d57960a6ea48e0738a3a00cb2ba4c0a3f5320074d77eb015299ff03f9b96602822b47050949b603d172d40c76a0e404b8700805a217ad0d334cf80335d86702095b7002e2deca09d20eaf05096b7f0ae8b03804e865d10bd984cb0a1944d50d17578800f826bb035aa1180d334ecf0cfd4c25037a5adf0609ec9c07b7bb9f0d2b309409852f470723ab0b07daa428027f745e088ec1c20c7b483c0253f5e90b90793603775b9c0b270b760708c0670b34b70c088f070a086fa00403cdf974083bc4e80a3153eb0c516f400110aa570b4b1608003204ac01bd2eb10d429bc302ccfcf509c567de041121e40674062c0aae7fb20505e1df09359ebb047b9016070974ae05c33d18027c62c1083b7f1306f3a9210b671e73054c852c00c095790c7427e20c1ba72f089c7866059277af0cf00596078d3f7c0b3eea7500913e170b73b4f4005d58960ad75d140b730daa023bc43908cf1aae0cc2b45906d07bef091eaf5f0b768bfa0baf86f3025793e80807572d03687f0b0abe3f1a0c9ea1590603e2c809b204fa08688c9d00e1a159038381cc09b740210bb7fd6e0b55742d05e9e08a074dbaa6062eb7520c941bce0cec40d10ac1512909e8621603b56bc0018705810a3d8bb503cf53e908589d7609a63c5f04a156d809842b5f00c957690492dffc0461c9ba0958d7bb08c16acb00d134830180cdc306c67bfb016b25be0ac232bd08e7245304ad6a8d0c14088005cfd1700ae8fc3904f0c4cc0cd5d9be0322a9d902a788720686c43701469fa2009b84e9052f770c0a9a07c407653f6b0a68a92004334a0a0b60bfb4083036df0a592a700328186b00bda2a0046e4f0b074e838c07fd08bb02a1cc1a0a768f2402dcce0b008137f207baa2650be3036d0457eb720798134e068f8b260c41cddc07bbd2d605e41ef604a825f40974dcb80b317fa10a5246220352724f0cb67fe501ec02b6055a7cc908efcc0902f059c109b4dc2c0b3a90f00b032a8e0ae65b9d09a19d360060120006ad832b062e514c0bdc67950acd1b900474ab870593724c0badeb9b00ae47c3 36684310 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg168_1_18 : go 5603328 113246376 36684310 = 42015964 :=
  verified 171 15 113246376 36684310 0x2811cdc08e17b8c0803c01c0300bac2053c2a040cf9bae90c3441410a5e3c400cc8300608212e6c007e29520d4c20600adfc8760cefa1370d235957033e8b97035ba70f0899eeb40d8272380941f7620616c9f70c3cd6c30330973f0632579306dec4d30e0fbcd407d0bfa601156bdf02bad1f801b65b670b39cf75002ef39a0d575f1b0683612406ce29b808abd46c045308fa03462345031cc1a70273dea103c7233905cd12c30483f20c0136e1360335ced30153f968049f386c01c31e4206fb53fc07ed71f905ffb4940b79e4a70a5b0b980c51ae7d03ecf21c0471df9a04b0919d0c4fac240594f16f020444e2056d75520898556c039d7cf90b4a6440018ebd8307a4e78c0c2ae43503bd7420007c99a80a2e0e3e0d711b1804ff91970bdcc2c70468262303c7594200aa1afa0d1b337a083266a20505ab670b10f5b802f26d5405f3f606050fe16c0d3841e20496f352033889b30b2dd93e07638f92009114ed095a5c2101b88d54020b309e032e2a2505f5b17d050eef6c05c2e28e0092a8020aa0587408d8c47f063714ae01d0d6030a0697e30b480d4a050355410217d56e0269fe1f0d4716ee0a36d9260c959d0d0b426edd018e4d360546f1ef034ca8bf0b722f1f08d6970800e31b040bc40a6b057e633c015b6e15056f24950ca1aa3b07f10e3100a4dd990ae77485022377840265bc67006c6f6f009a4b040ae9dbdb04909d74020d8de90d513d8705ff43be0bf35e5f08a34fb704e456f6087d3ace0a913c1f0698d1ec08f7026e0aa49fdf06f984e6086458bb0383592c0bb10e13085d48190361271d0b27e8f70c29dde9088290d405de167609a4bfa90bba355e0b842c9e002bad0605788e9505a676b90c33d8b70a87ac1703a988860bf4c95c029b1f3b0181f18a0d44229c0d779bda00c9f12401c5c2c90d0fb6de01597c6f00c5d38700fcdb99022fc216 42015964 (by decide +kernel)
theorem hit168_1 : ∃ t : Nat, go t 168 335 = 168 + t :=
  prepend_hit seg168_1_0 <|
  prepend_hit seg168_1_1 <|
  prepend_hit seg168_1_2 <|
  prepend_hit seg168_1_3 <|
  prepend_hit seg168_1_4 <|
  prepend_hit seg168_1_5 <|
  prepend_hit seg168_1_6 <|
  prepend_hit seg168_1_7 <|
  prepend_hit seg168_1_8 <|
  prepend_hit seg168_1_9 <|
  prepend_hit seg168_1_10 <|
  prepend_hit seg168_1_11 <|
  prepend_hit seg168_1_12 <|
  prepend_hit seg168_1_13 <|
  prepend_hit seg168_1_14 <|
  prepend_hit seg168_1_15 <|
  prepend_hit seg168_1_16 <|
  prepend_hit seg168_1_17 <|
  prepend_hit seg168_1_18 <|
  finish_hit 118849704 42015964 818 (by decide +kernel)

theorem hit168_2 : ∃ t : Nat, go t 168 334 = 168 + t :=
  finish_hit 168 334 1104 (by decide +kernel)

theorem hit168_3 : ∃ t : Nat, go t 168 333 = 168 + t :=
  finish_hit 168 333 11058 (by decide +kernel)

theorem hit169_1 : ∃ t : Nat, go t 169 337 = 169 + t :=
  finish_hit 169 337 161 (by decide +kernel)

theorem hit169_2 : ∃ t : Nat, go t 169 336 = 169 + t :=
  finish_hit 169 336 605 (by decide +kernel)

theorem hit169_3 : ∃ t : Nat, go t 169 335 = 169 + t :=
  finish_hit 169 335 1519 (by decide +kernel)

theorem hit170_1 : ∃ t : Nat, go t 170 339 = 170 + t :=
  finish_hit 170 339 4564 (by decide +kernel)

theorem hit170_2 : ∃ t : Nat, go t 170 338 = 170 + t :=
  finish_hit 170 338 136 (by decide +kernel)

theorem hit170_3 : ∃ t : Nat, go t 170 337 = 170 + t :=
  finish_hit 170 337 162 (by decide +kernel)

set_option maxRecDepth 8192 in
theorem seg171_1_0 : go 32768 171 341 = 14876 :=
  verified 1 15 171 341 0x3a1c00000155 14876 (by decide +kernel)
theorem hit171_1 : ∃ t : Nat, go t 171 341 = 171 + t :=
  prepend_hit seg171_1_0 <|
  finish_hit 32939 14876 18166 (by decide +kernel)

theorem hit171_2 : ∃ t : Nat, go t 171 340 = 171 + t :=
  finish_hit 171 340 119 (by decide +kernel)

theorem hit171_3 : ∃ t : Nat, go t 171 339 = 171 + t :=
  finish_hit 171 339 11 (by decide +kernel)

theorem hit172_1 : ∃ t : Nat, go t 172 343 = 172 + t :=
  finish_hit 172 343 14 (by decide +kernel)

theorem hit172_2 : ∃ t : Nat, go t 172 342 = 172 + t :=
  finish_hit 172 342 8897 (by decide +kernel)

theorem hit172_3 : ∃ t : Nat, go t 172 341 = 172 + t :=
  finish_hit 172 341 248 (by decide +kernel)

theorem hit173_1 : ∃ t : Nat, go t 173 345 = 173 + t :=
  finish_hit 173 345 119 (by decide +kernel)

theorem hit173_2 : ∃ t : Nat, go t 173 344 = 173 + t :=
  finish_hit 173 344 457 (by decide +kernel)

theorem hit173_3 : ∃ t : Nat, go t 173 343 = 173 + t :=
  finish_hit 173 343 2027 (by decide +kernel)

theorem hit174_1 : ∃ t : Nat, go t 174 347 = 174 + t :=
  finish_hit 174 347 286 (by decide +kernel)

theorem hit174_2 : ∃ t : Nat, go t 174 346 = 174 + t :=
  finish_hit 174 346 22 (by decide +kernel)

theorem hit174_3 : ∃ t : Nat, go t 174 345 = 174 + t :=
  finish_hit 174 345 91 (by decide +kernel)

theorem hit175_1 : ∃ t : Nat, go t 175 349 = 175 + t :=
  finish_hit 175 349 712 (by decide +kernel)

theorem hit175_2 : ∃ t : Nat, go t 175 348 = 175 + t :=
  finish_hit 175 348 73 (by decide +kernel)

theorem hit175_3 : ∃ t : Nat, go t 175 347 = 175 + t :=
  finish_hit 175 347 12 (by decide +kernel)

theorem hit176_1 : ∃ t : Nat, go t 176 351 = 176 + t :=
  finish_hit 176 351 204 (by decide +kernel)

theorem hit176_2 : ∃ t : Nat, go t 176 350 = 176 + t :=
  finish_hit 176 350 1569 (by decide +kernel)

theorem hit176_3 : ∃ t : Nat, go t 176 349 = 176 + t :=
  finish_hit 176 349 261 (by decide +kernel)

set_option maxRecDepth 8192 in
theorem seg177_1_0 : go 98304 177 353 = 64418 :=
  verified 3 15 177 353 0xfba20000a1b2000094f300000161 64418 (by decide +kernel)
theorem hit177_1 : ∃ t : Nat, go t 177 353 = 177 + t :=
  prepend_hit seg177_1_0 <|
  finish_hit 98481 64418 19702 (by decide +kernel)

theorem hit177_2 : ∃ t : Nat, go t 177 352 = 177 + t :=
  finish_hit 177 352 18 (by decide +kernel)

theorem hit177_3 : ∃ t : Nat, go t 177 351 = 177 + t :=
  finish_hit 177 351 615 (by decide +kernel)

theorem hit178_1 : ∃ t : Nat, go t 178 355 = 178 + t :=
  finish_hit 178 355 6368 (by decide +kernel)

theorem hit178_2 : ∃ t : Nat, go t 178 354 = 178 + t :=
  finish_hit 178 354 3332 (by decide +kernel)

theorem hit178_3 : ∃ t : Nat, go t 178 353 = 178 + t :=
  finish_hit 178 353 29 (by decide +kernel)

theorem hit179_1 : ∃ t : Nat, go t 179 357 = 179 + t :=
  finish_hit 179 357 54 (by decide +kernel)

theorem hit179_2 : ∃ t : Nat, go t 179 356 = 179 + t :=
  finish_hit 179 356 22 (by decide +kernel)

theorem hit179_3 : ∃ t : Nat, go t 179 355 = 179 + t :=
  finish_hit 179 355 8422 (by decide +kernel)

theorem hit180_1 : ∃ t : Nat, go t 180 359 = 180 + t :=
  finish_hit 180 359 19127 (by decide +kernel)

theorem hit180_2 : ∃ t : Nat, go t 180 358 = 180 + t :=
  finish_hit 180 358 1023 (by decide +kernel)

theorem hit180_3 : ∃ t : Nat, go t 180 357 = 180 + t :=
  finish_hit 180 357 225 (by decide +kernel)

theorem hit181_1 : ∃ t : Nat, go t 181 361 = 181 + t :=
  finish_hit 181 361 717 (by decide +kernel)

theorem hit181_2 : ∃ t : Nat, go t 181 360 = 181 + t :=
  finish_hit 181 360 81 (by decide +kernel)

set_option maxRecDepth 8192 in
theorem seg181_3_0 : go 196608 181 359 = 292766 :=
  verified 6 15 181 359 0x4779e0002a1b600028dc500006bfa0000db71000052a700000167 292766 (by decide +kernel)
theorem hit181_3 : ∃ t : Nat, go t 181 359 = 181 + t :=
  prepend_hit seg181_3_0 <|
  finish_hit 196789 292766 23783 (by decide +kernel)

theorem hit182_1 : ∃ t : Nat, go t 182 363 = 182 + t :=
  finish_hit 182 363 31951 (by decide +kernel)

theorem hit182_2 : ∃ t : Nat, go t 182 362 = 182 + t :=
  finish_hit 182 362 23 (by decide +kernel)

theorem hit182_3 : ∃ t : Nat, go t 182 361 = 182 + t :=
  finish_hit 182 361 90 (by decide +kernel)

theorem hit183_1 : ∃ t : Nat, go t 183 365 = 183 + t :=
  finish_hit 183 365 5588 (by decide +kernel)

theorem hit183_2 : ∃ t : Nat, go t 183 364 = 183 + t :=
  finish_hit 183 364 2270 (by decide +kernel)

set_option maxRecDepth 8192 in
theorem seg183_3_0 : go 131072 183 363 = 89247 :=
  verified 4 15 183 363 0x15c9f00024d270000fecb000007130000016b 89247 (by decide +kernel)
theorem hit183_3 : ∃ t : Nat, go t 183 363 = 183 + t :=
  prepend_hit seg183_3_0 <|
  finish_hit 131255 89247 6810 (by decide +kernel)

theorem hit184_1 : ∃ t : Nat, go t 184 367 = 184 + t :=
  finish_hit 184 367 4657 (by decide +kernel)

theorem hit184_2 : ∃ t : Nat, go t 184 366 = 184 + t :=
  finish_hit 184 366 124 (by decide +kernel)

theorem hit184_3 : ∃ t : Nat, go t 184 365 = 184 + t :=
  finish_hit 184 365 5 (by decide +kernel)

theorem hit185_1 : ∃ t : Nat, go t 185 369 = 185 + t :=
  finish_hit 185 369 40 (by decide +kernel)

set_option maxRecDepth 8192 in
theorem seg185_2_0 : go 1277952 185 368 = 2274669 :=
  verified 39 15 185 368 0x22b56d001b0bd300230983000c83b5000c03770007c5c4000ce3fb001875630007264d00169f7b0017a91400039bb100000ffd000cd88b0009984e0014cf5a00048bbe000bdd330004134d0009996f000ac5de000676ce0006e872000d0e61000cd195000850ae00071efa00011ba2000774820002c9a00007acbc0001ebc50000b42e00036dcf00019264000126c4000231bb000127a30000d67500000170 2274669 (by decide +kernel)
theorem hit185_2 : ∃ t : Nat, go t 185 368 = 185 + t :=
  prepend_hit seg185_2_0 <|
  finish_hit 1278137 2274669 13868 (by decide +kernel)

theorem hit185_3 : ∃ t : Nat, go t 185 367 = 185 + t :=
  finish_hit 185 367 76 (by decide +kernel)

set_option maxRecDepth 8192 in
theorem seg186_1_0 : go 32768 186 371 = 9403 :=
  verified 1 15 186 371 0x24bb00000173 9403 (by decide +kernel)
theorem hit186_1 : ∃ t : Nat, go t 186 371 = 186 + t :=
  prepend_hit seg186_1_0 <|
  finish_hit 32954 9403 4162 (by decide +kernel)

theorem hit186_2 : ∃ t : Nat, go t 186 370 = 186 + t :=
  finish_hit 186 370 977 (by decide +kernel)

theorem hit186_3 : ∃ t : Nat, go t 186 369 = 186 + t :=
  finish_hit 186 369 297 (by decide +kernel)

theorem hit187_1 : ∃ t : Nat, go t 187 373 = 187 + t :=
  finish_hit 187 373 239 (by decide +kernel)

theorem hit187_2 : ∃ t : Nat, go t 187 372 = 187 + t :=
  finish_hit 187 372 4632 (by decide +kernel)

theorem hit187_3 : ∃ t : Nat, go t 187 371 = 187 + t :=
  finish_hit 187 371 719 (by decide +kernel)

theorem hit188_1 : ∃ t : Nat, go t 188 375 = 188 + t :=
  finish_hit 188 375 282 (by decide +kernel)

theorem hit188_2 : ∃ t : Nat, go t 188 374 = 188 + t :=
  finish_hit 188 374 353 (by decide +kernel)

theorem hit188_3 : ∃ t : Nat, go t 188 373 = 188 + t :=
  finish_hit 188 373 548 (by decide +kernel)

theorem hit189_1 : ∃ t : Nat, go t 189 377 = 189 + t :=
  finish_hit 189 377 32 (by decide +kernel)

theorem hit189_2 : ∃ t : Nat, go t 189 376 = 189 + t :=
  finish_hit 189 376 104 (by decide +kernel)

theorem hit189_3 : ∃ t : Nat, go t 189 375 = 189 + t :=
  finish_hit 189 375 66 (by decide +kernel)

theorem hit190_1 : ∃ t : Nat, go t 190 379 = 190 + t :=
  finish_hit 190 379 2614 (by decide +kernel)

theorem hit190_2 : ∃ t : Nat, go t 190 378 = 190 + t :=
  finish_hit 190 378 6349 (by decide +kernel)

theorem hit190_3 : ∃ t : Nat, go t 190 377 = 190 + t :=
  finish_hit 190 377 7977 (by decide +kernel)

set_option maxRecDepth 8192 in
theorem seg191_1_0 : go 360448 191 381 = 28466 :=
  verified 11 15 191 381 0x6f3200032731000704470003b7590006692a000147c50004d21b00019006000096f3000200120000ec980000017d 28466 (by decide +kernel)
theorem hit191_1 : ∃ t : Nat, go t 191 381 = 191 + t :=
  prepend_hit seg191_1_0 <|
  finish_hit 360639 28466 6427 (by decide +kernel)

theorem hit191_2 : ∃ t : Nat, go t 191 380 = 191 + t :=
  finish_hit 191 380 2449 (by decide +kernel)

theorem hit191_3 : ∃ t : Nat, go t 191 379 = 191 + t :=
  finish_hit 191 379 25382 (by decide +kernel)

theorem hit192_1 : ∃ t : Nat, go t 192 383 = 192 + t :=
  finish_hit 192 383 53 (by decide +kernel)

theorem hit192_2 : ∃ t : Nat, go t 192 382 = 192 + t :=
  finish_hit 192 382 16196 (by decide +kernel)

theorem hit192_3 : ∃ t : Nat, go t 192 381 = 192 + t :=
  finish_hit 192 381 273 (by decide +kernel)

theorem hit193_1 : ∃ t : Nat, go t 193 385 = 193 + t :=
  finish_hit 193 385 356 (by decide +kernel)

theorem hit193_2 : ∃ t : Nat, go t 193 384 = 193 + t :=
  finish_hit 193 384 14238 (by decide +kernel)

theorem hit193_3 : ∃ t : Nat, go t 193 383 = 193 + t :=
  finish_hit 193 383 836 (by decide +kernel)

theorem hit194_1 : ∃ t : Nat, go t 194 387 = 194 + t :=
  finish_hit 194 387 205 (by decide +kernel)

theorem hit194_2 : ∃ t : Nat, go t 194 386 = 194 + t :=
  finish_hit 194 386 528 (by decide +kernel)

theorem hit194_3 : ∃ t : Nat, go t 194 385 = 194 + t :=
  finish_hit 194 385 2240 (by decide +kernel)

theorem hit195_1 : ∃ t : Nat, go t 195 389 = 195 + t :=
  finish_hit 195 389 7880 (by decide +kernel)

theorem hit195_2 : ∃ t : Nat, go t 195 388 = 195 + t :=
  finish_hit 195 388 20096 (by decide +kernel)

theorem hit195_3 : ∃ t : Nat, go t 195 387 = 195 + t :=
  finish_hit 195 387 272 (by decide +kernel)

theorem hit196_1 : ∃ t : Nat, go t 196 391 = 196 + t :=
  finish_hit 196 391 54 (by decide +kernel)

theorem hit196_2 : ∃ t : Nat, go t 196 390 = 196 + t :=
  finish_hit 196 390 1701 (by decide +kernel)

theorem hit196_3 : ∃ t : Nat, go t 196 389 = 196 + t :=
  finish_hit 196 389 5040 (by decide +kernel)

theorem hit197_1 : ∃ t : Nat, go t 197 393 = 197 + t :=
  finish_hit 197 393 1029 (by decide +kernel)

theorem hit197_2 : ∃ t : Nat, go t 197 392 = 197 + t :=
  finish_hit 197 392 69 (by decide +kernel)

theorem hit197_3 : ∃ t : Nat, go t 197 391 = 197 + t :=
  finish_hit 197 391 21 (by decide +kernel)

theorem hit198_1 : ∃ t : Nat, go t 198 395 = 198 + t :=
  finish_hit 198 395 166 (by decide +kernel)

theorem hit198_2 : ∃ t : Nat, go t 198 394 = 198 + t :=
  finish_hit 198 394 40 (by decide +kernel)

theorem hit198_3 : ∃ t : Nat, go t 198 393 = 198 + t :=
  finish_hit 198 393 106 (by decide +kernel)

theorem hit199_1 : ∃ t : Nat, go t 199 397 = 199 + t :=
  finish_hit 199 397 153 (by decide +kernel)

theorem hit199_2 : ∃ t : Nat, go t 199 396 = 199 + t :=
  finish_hit 199 396 10725 (by decide +kernel)

theorem hit199_3 : ∃ t : Nat, go t 199 395 = 199 + t :=
  finish_hit 199 395 425 (by decide +kernel)

theorem hit200_1 : ∃ t : Nat, go t 200 399 = 200 + t :=
  finish_hit 200 399 3780 (by decide +kernel)

theorem hit200_2 : ∃ t : Nat, go t 200 398 = 200 + t :=
  finish_hit 200 398 254 (by decide +kernel)

theorem hit200_3 : ∃ t : Nat, go t 200 397 = 200 + t :=
  finish_hit 200 397 85 (by decide +kernel)

theorem hit201_1 : ∃ t : Nat, go t 201 401 = 201 + t :=
  finish_hit 201 401 2996 (by decide +kernel)

theorem hit201_2 : ∃ t : Nat, go t 201 400 = 201 + t :=
  finish_hit 201 400 126 (by decide +kernel)

theorem hit201_3 : ∃ t : Nat, go t 201 399 = 201 + t :=
  finish_hit 201 399 217 (by decide +kernel)

theorem hit202_1 : ∃ t : Nat, go t 202 403 = 202 + t :=
  finish_hit 202 403 79 (by decide +kernel)

theorem hit202_2 : ∃ t : Nat, go t 202 402 = 202 + t :=
  finish_hit 202 402 246 (by decide +kernel)

theorem hit202_3 : ∃ t : Nat, go t 202 401 = 202 + t :=
  finish_hit 202 401 6742 (by decide +kernel)

theorem hit203_1 : ∃ t : Nat, go t 203 405 = 203 + t :=
  finish_hit 203 405 24 (by decide +kernel)

theorem hit203_2 : ∃ t : Nat, go t 203 404 = 203 + t :=
  finish_hit 203 404 14446 (by decide +kernel)

theorem hit203_3 : ∃ t : Nat, go t 203 403 = 203 + t :=
  finish_hit 203 403 96 (by decide +kernel)

theorem hit204_1 : ∃ t : Nat, go t 204 407 = 204 + t :=
  finish_hit 204 407 1991 (by decide +kernel)

theorem hit204_2 : ∃ t : Nat, go t 204 406 = 204 + t :=
  finish_hit 204 406 24 (by decide +kernel)

theorem hit204_3 : ∃ t : Nat, go t 204 405 = 204 + t :=
  finish_hit 204 405 164 (by decide +kernel)

set_option maxRecDepth 8192 in
theorem seg205_1_0 : go 98304 205 409 = 167068 :=
  verified 3 15 205 409 0x28c9c0001322900002e7b00000199 167068 (by decide +kernel)
theorem hit205_1 : ∃ t : Nat, go t 205 409 = 205 + t :=
  prepend_hit seg205_1_0 <|
  finish_hit 98509 167068 9335 (by decide +kernel)

theorem hit205_2 : ∃ t : Nat, go t 205 408 = 205 + t :=
  finish_hit 205 408 7 (by decide +kernel)

theorem hit205_3 : ∃ t : Nat, go t 205 407 = 205 + t :=
  finish_hit 205 407 1955 (by decide +kernel)

theorem hit206_1 : ∃ t : Nat, go t 206 411 = 206 + t :=
  finish_hit 206 411 2593 (by decide +kernel)

theorem hit206_2 : ∃ t : Nat, go t 206 410 = 206 + t :=
  finish_hit 206 410 1352 (by decide +kernel)

theorem hit206_3 : ∃ t : Nat, go t 206 409 = 206 + t :=
  finish_hit 206 409 4014 (by decide +kernel)

theorem hit207_1 : ∃ t : Nat, go t 207 413 = 207 + t :=
  finish_hit 207 413 11232 (by decide +kernel)

theorem hit207_2 : ∃ t : Nat, go t 207 412 = 207 + t :=
  finish_hit 207 412 33 (by decide +kernel)

theorem hit207_3 : ∃ t : Nat, go t 207 411 = 207 + t :=
  finish_hit 207 411 240 (by decide +kernel)

theorem hit208_1 : ∃ t : Nat, go t 208 415 = 208 + t :=
  finish_hit 208 415 155 (by decide +kernel)

theorem hit208_2 : ∃ t : Nat, go t 208 414 = 208 + t :=
  finish_hit 208 414 189 (by decide +kernel)

theorem hit208_3 : ∃ t : Nat, go t 208 413 = 208 + t :=
  finish_hit 208 413 171 (by decide +kernel)

theorem hit209_1 : ∃ t : Nat, go t 209 417 = 209 + t :=
  finish_hit 209 417 88 (by decide +kernel)

theorem hit209_2 : ∃ t : Nat, go t 209 416 = 209 + t :=
  finish_hit 209 416 286 (by decide +kernel)

theorem hit209_3 : ∃ t : Nat, go t 209 415 = 209 + t :=
  finish_hit 209 415 40 (by decide +kernel)

theorem hit210_1 : ∃ t : Nat, go t 210 419 = 210 + t :=
  finish_hit 210 419 14679 (by decide +kernel)

theorem hit210_2 : ∃ t : Nat, go t 210 418 = 210 + t :=
  finish_hit 210 418 118 (by decide +kernel)

theorem hit210_3 : ∃ t : Nat, go t 210 417 = 210 + t :=
  finish_hit 210 417 425 (by decide +kernel)

theorem hit211_1 : ∃ t : Nat, go t 211 421 = 211 + t :=
  finish_hit 211 421 1794 (by decide +kernel)

set_option maxRecDepth 8192 in
theorem seg211_2_0 : go 98304 211 420 = 145194 :=
  verified 3 15 211 420 0x2372a000052710000b164000001a4 145194 (by decide +kernel)
theorem hit211_2 : ∃ t : Nat, go t 211 420 = 211 + t :=
  prepend_hit seg211_2_0 <|
  finish_hit 98515 145194 30757 (by decide +kernel)

theorem hit211_3 : ∃ t : Nat, go t 211 419 = 211 + t :=
  finish_hit 211 419 8 (by decide +kernel)

theorem hit212_1 : ∃ t : Nat, go t 212 423 = 212 + t :=
  finish_hit 212 423 58 (by decide +kernel)

theorem hit212_2 : ∃ t : Nat, go t 212 422 = 212 + t :=
  finish_hit 212 422 591 (by decide +kernel)

theorem hit212_3 : ∃ t : Nat, go t 212 421 = 212 + t :=
  finish_hit 212 421 82 (by decide +kernel)

theorem hit213_1 : ∃ t : Nat, go t 213 425 = 213 + t :=
  finish_hit 213 425 16 (by decide +kernel)

theorem hit213_2 : ∃ t : Nat, go t 213 424 = 213 + t :=
  finish_hit 213 424 2950 (by decide +kernel)

theorem hit213_3 : ∃ t : Nat, go t 213 423 = 213 + t :=
  finish_hit 213 423 8484 (by decide +kernel)

theorem hit214_1 : ∃ t : Nat, go t 214 427 = 214 + t :=
  finish_hit 214 427 2195 (by decide +kernel)

theorem hit214_2 : ∃ t : Nat, go t 214 426 = 214 + t :=
  finish_hit 214 426 1043 (by decide +kernel)

theorem hit214_3 : ∃ t : Nat, go t 214 425 = 214 + t :=
  finish_hit 214 425 566 (by decide +kernel)

theorem hit215_1 : ∃ t : Nat, go t 215 429 = 215 + t :=
  finish_hit 215 429 187 (by decide +kernel)

theorem hit215_2 : ∃ t : Nat, go t 215 428 = 215 + t :=
  finish_hit 215 428 1956 (by decide +kernel)

theorem hit215_3 : ∃ t : Nat, go t 215 427 = 215 + t :=
  finish_hit 215 427 1756 (by decide +kernel)

set_option maxRecDepth 8192 in
theorem seg216_1_0 : go 5111808 216 431 = 6885982 :=
  verified 156 15 216 431 0x69125e0018dab0007b63ff0056b3f800682ce500305a71005737d500336c6600724f0d007b52d90057ea9900683e78005c002b004ffb4c0051d01e00806fa7003977e3002c857b006bcb8300394b9900055ee50021fc6500144e92007c4258007ebfa00031ef37001adf7700308758000074db004f34e20050d0ef002fd8b6000a55630005e5f80067027c005d2f57006a3bb6000fbe0300005164005116d00000351c0061f1320062ac3700584ed0002df6a10028a8df001d742e0045f18b001e47a60032044d002b58640013cec4000ba3f3002a1d10003c1b9b00263c05000d434c002d49ba0006046b002d0dfe003ff9060057a1e3000c6af6000b018c000b972f0030bdbf004e224f003ea4770035482f0037104d00457b2d0008f45f001010bb0022aef70026b21c0048804d001b3220003f605d003f19dd0019bdde00127c70003f9e45002c9ca1002645940012a078003a7b810008247300148224000da1ef000b21d4002ed9ec00379c170013fb15003042ad0024ecb30032b7ab002a39fc001513f40009614c0021db70000574cc00280194000c482600010370002e3509002357c50026cb7a00179648000ef2c7000134ae000e8c0a0014afa7001fed8800135e280024ea93002825ff0001debe0010058f001cd27e0018913b000958b40005d32f001b32a7000307050012525000130b75001dc1a7000120ea00044d99000bba3000079a96000e51700003dfe10009cdeb0005d693000b7947000eea8d0001bbb10010c47d0010ec290008c48a0009c2dd0000ea1f000938380004ef230003fec900042a59000027280006979c000661e5000519280002644c0000d6bb000175620001a48f00002e2f000001af 6885982 (by decide +kernel)
theorem hit216_1 : ∃ t : Nat, go t 216 431 = 216 + t :=
  prepend_hit seg216_1_0 <|
  finish_hit 5112024 6885982 6866 (by decide +kernel)

set_option maxRecDepth 8192 in
theorem seg216_2_0 : go 196608 216 430 = 212843 :=
  verified 6 15 216 430 0x33f6b00032bf400022ee00002580a000145630000681b000001ae 212843 (by decide +kernel)
theorem hit216_2 : ∃ t : Nat, go t 216 430 = 216 + t :=
  prepend_hit seg216_2_0 <|
  finish_hit 196824 212843 2347 (by decide +kernel)

set_option maxRecDepth 8192 in
theorem seg216_3_0 : go 65536 216 429 = 48876 :=
  verified 2 15 216 429 0xbeec00002c86000001ad 48876 (by decide +kernel)
theorem hit216_3 : ∃ t : Nat, go t 216 429 = 216 + t :=
  prepend_hit seg216_3_0 <|
  finish_hit 65752 48876 8579 (by decide +kernel)

theorem hit217_1 : ∃ t : Nat, go t 217 433 = 217 + t :=
  finish_hit 217 433 241 (by decide +kernel)

theorem hit217_2 : ∃ t : Nat, go t 217 432 = 217 + t :=
  finish_hit 217 432 502 (by decide +kernel)

theorem hit217_3 : ∃ t : Nat, go t 217 431 = 217 + t :=
  finish_hit 217 431 15190 (by decide +kernel)

set_option maxRecDepth 8192 in
theorem seg218_1_0 : go 589824 218 435 = 290494 :=
  verified 18 15 218 435 0x46ebe000c71c2000e92b600090fc000056d2d000917110002ec1f0002b9210005d09400036bcd000668250002b2860005cce700019d1f0001d8fe00001512000106e10000e13e000001b3 290494 (by decide +kernel)
theorem hit218_1 : ∃ t : Nat, go t 218 435 = 218 + t :=
  prepend_hit seg218_1_0 <|
  finish_hit 590042 290494 28772 (by decide +kernel)

theorem hit218_2 : ∃ t : Nat, go t 218 434 = 218 + t :=
  finish_hit 218 434 7813 (by decide +kernel)

theorem hit218_3 : ∃ t : Nat, go t 218 433 = 218 + t :=
  finish_hit 218 433 1455 (by decide +kernel)

theorem hit219_1 : ∃ t : Nat, go t 219 437 = 219 + t :=
  finish_hit 219 437 3386 (by decide +kernel)

theorem hit219_2 : ∃ t : Nat, go t 219 436 = 219 + t :=
  finish_hit 219 436 1513 (by decide +kernel)

theorem hit219_3 : ∃ t : Nat, go t 219 435 = 219 + t :=
  finish_hit 219 435 11183 (by decide +kernel)

theorem hit220_1 : ∃ t : Nat, go t 220 439 = 220 + t :=
  finish_hit 220 439 13644 (by decide +kernel)

theorem hit220_2 : ∃ t : Nat, go t 220 438 = 220 + t :=
  finish_hit 220 438 330 (by decide +kernel)

theorem hit220_3 : ∃ t : Nat, go t 220 437 = 220 + t :=
  finish_hit 220 437 111 (by decide +kernel)

theorem hit221_1 : ∃ t : Nat, go t 221 441 = 221 + t :=
  finish_hit 221 441 1902 (by decide +kernel)

theorem hit221_2 : ∃ t : Nat, go t 221 440 = 221 + t :=
  finish_hit 221 440 172 (by decide +kernel)

theorem hit221_3 : ∃ t : Nat, go t 221 439 = 221 + t :=
  finish_hit 221 439 38 (by decide +kernel)

theorem hit222_1 : ∃ t : Nat, go t 222 443 = 222 + t :=
  finish_hit 222 443 187 (by decide +kernel)

theorem hit222_2 : ∃ t : Nat, go t 222 442 = 222 + t :=
  finish_hit 222 442 19 (by decide +kernel)

theorem hit222_3 : ∃ t : Nat, go t 222 441 = 222 + t :=
  finish_hit 222 441 597 (by decide +kernel)

theorem hit223_1 : ∃ t : Nat, go t 223 445 = 223 + t :=
  finish_hit 223 445 7862 (by decide +kernel)

theorem hit223_2 : ∃ t : Nat, go t 223 444 = 223 + t :=
  finish_hit 223 444 298 (by decide +kernel)

theorem hit223_3 : ∃ t : Nat, go t 223 443 = 223 + t :=
  finish_hit 223 443 112 (by decide +kernel)

theorem hit224_1 : ∃ t : Nat, go t 224 447 = 224 + t :=
  finish_hit 224 447 96 (by decide +kernel)

set_option maxRecDepth 8192 in
theorem seg224_2_0 : go 6291456 224 446 = 2740868 :=
  verified 192 15 224 446 0x29d28400beb997002119870015808b0018a675009afe5d0062a9a80001cd76003b14c0002fb55100704392004febf80028bf29008b96b4007437950091448400238aa60009284d003add9d008d03430043f0e000a8d2a5008deac9004b265000a3b7a90052577f006cc9dc005cd4850051f30e0096363900648ca000506c5f002c4749009e7ee9006dfcc40066fe98004bbb64004cea2b00883fa10029451e003256c8002218e60073b1c0001e268900892a8d002a442f003533770052cd8e004f38fe0033eee600478eb10019fccd0075a0120032f8cc00268fe70052a17f0033a1770072f62e007c34a7003dd69a000e7f8e0036affe00772f0f0053f7ef000dc306004049860016cd710064be180007be770010573f005ecc710008104d00499b1c0011d5da00288ea800141d5900228fe800059ba8004a10a1001ec04b0044140c004e1664002a96ba003f75760044bef0001ef1950008cc84005a16e6005694ac001d55c50017821300043210001d399b005510510020626e005e771c00214b8b00139b1900032495004e024300419775001c11680055769000353eaa004ed5c7002ba1230013a8480011f268001db9ca002308730011e61f002076700016753b003a21590025efba00390a090030a5230019fcc30015248f001ea1b10003ff3e002770340008d7c900215f6b0039e4a8003e10a8000dfb63000bc189003e7b02002c1f2600090a0a0036ad930029734b001623a10028ec430029434e0025c80f000762a90007d9340009c6c6001fdec600071d7e000ff401002f4a12000241f800090e07002c6b81000e7ed9000ba7260008eeff001bb100000eba26001aed6300055c750024990800178e50001739d50007047b001f974f001f2817001d9b6b0017b3d20003d1ed00000d15001528430017fb750003f1df000c701b00042efb0012017b0012fe7600124bee0004a44b00043a7300078b010001b0f60005028700032f7500079e7f0001f49f000b9b070002596f00054c810001c0b70003434a00047bd90005a9aa0004df3c0001cf0e0002d21800008cb700009299000001be 2740868 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg224_2_1 : go 6291456 6291680 2740868 = 17077957 :=
  verified 192 15 6291680 2740868 0x10496c501492758013e957400a95d150163a4450140561a0093662a015361aa010bffc60158eed90096f5980127316401143a0e011aa2a3002575b300a759d4003e9a3e00c42cc400cdec6e0092c2af01094a7f0159cdf001331c2600d363bb01677e390004429601013de300e315b500b4538500eae1a200de5fea00fb78b800057bf50020fe6d00ffcbd90070d68e009b1b6e0142dcb200aaf654010c06770005846b01367efc01039091009f77780009faaa00afc2ff0063d1a700df46c5012ca47d001c02f1007f9fb4007fb7fb0120065800a3cb9700719767006e864800c283eb00f5367900a8b3cd012571a6009a77570030f53c010512bc00b104b0012b9cd500649b19006793c50120659a0105306400108ca300d51d8800061d6100dd86a000593b8400f92df0006d43900089d4ab00cd4b6600476a8f0034980000572a9200c00995005c06c400cee4b10011180800f6f57c00d39a13009ce7fa012467f3010c855f01162f7a0098213100619a76010efb0400d751ec00d77a7c010984c200e80fba010096f00097aca40080e2b6010efc4400034c76001854f5001ab39e0107d313001f123700df14e200b397130013b7ac0016154000df3ad4001cc3e20090ac480087a790001260d800c2139b00e397770108956e0062364b000ac18b002670c300fda01800c349d0007ebd39009b4dbd00bc367d00fa0968007a512a00b2091e001e17a80012a30e00db47710068915f002c585b008cc3b500f74db800d47afe0025babd000f44c4005a9cae0048cdfa00bf550900bb8330008812540066a15900842a3b00dee0e20030bb590072fc1b009bbb840038401e000aad5c00b93315000faa070053d41a00ab53c800924bb60005fe9000c6a02a00517fe30075db3b001f2ed5008e2373002dd0b5000d35380068923c00b0dcb900229eea004fe9590032e836001416c200b3d9b3007b2f1c00a9a0f000b5fca200c0e56a002a94db0078cf21006a8a0d00354e010034ded5009b0c5f009c3e26008df6be0052cb5d0042d3cb0046eff00051230c0053115e0070780d004e14640029d284 17077957 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg224_2_2 : go 6291456 12583136 17077957 = 31048587 :=
  verified 192 15 12583136 17077957 0x1d9c38b01a3f6fe00214edc018662b6006ea141022464ca0144dfe0009d263e00585c44010acb64022857cf015743d5022777bb01e4beaa0135c3f0006065b400a8fdd90128d71d00f8f02401d8ac650108266601372023022972c00078172d02202f76014c0bac021982ec01e722a90086799f006a27a10144a55b003e9447021440c6002fcd9a00501b4001c595d900d221a6003c33eb01e7f4d9017d647c0176088401dbeb07004d56440043964601c82fc50099d17701696ea80160b0c1005b84d001d3f80d01ea8833002f95c500bd14bd003ff4dd01eae044005704cb01535cb10134c104004a81be015b4ded006df2e600eef79f00d74c690177ca7700bba1ee003a9c7a005c164c01d489b7001e4913009957080089da3100a68a2a01b4f2c0009f571601cc4632003b16b900eb216200e1f081005ca170007af0e700a7da61017b9da00048cf140070c130003a60c1014334a20110603600f1e92101aa7fbc00911eaa0061e66900d890b4018a874b009c7b1300eb5d2100643c6e0029db6b01833ca600fb321e017aa34a015a07d7018091e60113d8bf010cd64d00444ebf007ff49b0020beac008ee3a701c63e3800ae7bc80056fb59009ff9040152e14101b88c84017fee71006378e201514fb801b3f1d700fe8a4800a692d9005ee6a2012b316600bdf9d7000e4c8e00eb3747001efec3018fd7090011f2ac000529e9011d4f4a010a505b0099e979000c6a5f00703d9100139b700017a87a003b0a3400d0bb1201953406014068d00168f704018b9b68014ee99a01ac56c500b24fff0073403f007fb9af0184e45c0199da1b003bfdde011dbe6a001d1665001de66b0056de9f00d39cb5015c27a100d72ebb013d612b0124fbd1014af900004abf0c00cb931b012a3ad300db9d2b0199083900f8e44e0138a75e00749776016ef5f800765a79006c40350157fb89006d145300c7505d00f8ecb300ed4ab5012b241e00bdba5100cc0b54014063b8017d3cd20040dae30147b3cf005777f300ac74ef00e85c0e01771f45004cf129013b5bba00c8df6001248e0a00b5588d010496c5 31048587 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg224_2_3 : go 6291456 18874592 31048587 = 48452880 :=
  verified 192 15 18874592 31048587 0x2e35510024a9b5d02f3f7f502b1f8dd023fd4f400be2ca8003545ca004ac91700552ebd0086aa6602e92d5301becc8102e31e9801a82116021ca7bf0299841602ecf5e30165bd8f010a14c20084dde20203b34900da0ad40234192c017210920269ffab015ee4e002cb58df0083fa0302baf15401b2abdf028f66400005dfcb02712461021a8e030245b3dc004981f600c4e63c00be1a8c00aa475902a98e0800b51ec301854bc6010bed1700cd800401f8a860015d489c022e204a00a948d602c2b7de019e851a02277e1f02709676012dd99a028327c900317cdc029dccc701976ee7027332a80140883f02051bc701c3f34c001b6a640120643400b115040066c6a6014ceb4600fd4072029b279f018fecd6020aff32017967bd00e0ea9f01011cf1009d3985004435a601df65770189a2e20241a4b300e075e901ed9eb801901095016b5aba0207a4b9016022950168970a0285c8df00538385020ab6e3024724910214878c019177c800a02caa00ae98420070eb6a026870fe00b32ae701e4ceca025cf8f30083884a0158131b01cdbf4500cb6b96026c0e4201810ecd00342f32021b639c024d7c1a0049a4e601e5f500005b37a100cc15bb01e00f41015e97b300c0bbc102582a240140f7ad0196d95e00fef9670151776f014f970e008a851c00a94310000fd6bd0037984c025248d600c2c90b00a1c99001c158e5027278a701ca1b820112a5a5007ef34a01188c230026dcac020596a401010fb90244baab001f1b15008760a00264e83f009cb27f0190d08e00e3d76001b119b9020242d201c5c13501c55b3300fd856e01cc0a9e012c71c001c0c70700ff66cf002125bd0222747800dc5aa60050abc5006ff0420062c2330010c55600c520d102130c05002be5c701035ec900660640023e3dd102104ce701b2b87c0183df6300d4986a001f0bb5009495a10001d1cd0147449401ac2e17007637920064cc1200da3c9c004c47a80043d49700c608d000e5542001528f3500acde2d0066959d0080bd18017294be012a172801d777e8013e8c0601b7ac7e0032f56f019f9b0101d9c38b 48452880 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg224_2_4 : go 6291456 25166048 48452880 = 40693148 :=
  verified 192 15 25166048 48452880 0x26ced9c008699d2008aaa71021e4cab0110022d036c35b8012ebf630355807302605151037387c90216895702f97381001bfc560010d418022c489e0228c978010961570129eaa1032bf4c9022a73a50220d63f037d07d100a80b5e01b0ce74034dafff02e9079401cbdf6501259f8301165da400245c0500dc2f60039f21a300bd050501e764a901bc2a4000f338db01db6c7e0287da8b00544c35004cee240088379c030b4648016d9a8502eb0439001dbb8d016d2d5902c9938300d5b6b501857f65023b5a9a0284532601fc516500a0dd900085380f0106c28b033e8a4703035bd703435bc70199af7e01d1f3e90280bdbc02b9d6e00284a4c2013dfc98009d1e37014d5601005c56120222d2f00109cd9002d1df6f001925c50328f32202d679e20249f1df02f87ff4018c81b6036944af0051aea2035d0f2b0160bd620332500d01136ad3005c929501e615d30004df75022cbdfa0286d261005fa72b00bb7f3f003e00e002ba44b10363fd1d0363ff9e01eb11f1017e3873002cf92a018161a100a49767012f772400e2509801634c760162f00600f9b7ae000e0d67001cd101020ee26701928c3902d4e2c202af2d81030970b300241ca30249f040024760f5019097ac0116ffa8021be1aa02d1efe801d466fd00f8aab9033ea9db0217913601b16c3402c9a71402ae8507013fc9c800f24704023d57d30019d7810043185c029f86530128b67c021a424c0049e50500f07362029a6e8b001c9b13007b426000d4936d03069842023ef2d501e82aae02bb4b4e01b7701c001e606500283459006903d20036adad02aa5c320156b51500dc5fc402eed23501e1c64d022a277f006b4051002a4c5f011e073901e9daa500ea57f102f8cabe02aac4dd0234f4820012f13901f7178200f34ece01ab588702755ed700d9a84f00a4be9b0019855b007c2c4a01e2a945017747bc0049af5d02f4c2cd0262887c023fbc5b00078aab0114981000560aa402cdf7de0307575e02367578016b6c2101a51cde011bcde6027e2e6b007c799d02acc1000138515800c0b4cb002f0ee6005abdf302e35510 40693148 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg224_2_5 : go 6291456 31457504 40693148 = 7335255 :=
  verified 192 15 31457504 40693148 0x6fed57000990370020c06e00c80c2c04356c1e01829c4b03dadc3c0003687200be934203a131b902e823b60100c7b50443ede902333fae03ce4ec10124aee20210b9c40174323900a894f601746f4c00c257cf0462d0ba019ad7b1032e9c9f024d5d730111e6cb026e1db8014ccd57002bdfd4034cd6ed007d504b026eda3602df12d2031ad8420008a135003dcc9b037de575020fb2bc01011f53002dcaa102bf10ea00ba3998025d133a01f4245f01ebfb5d0348e12d0397947c038a79f9007d80ee016ed7d501c1ea4903d6422803a5959900602c7403e0c54f03f25268031e7e930251df57010ccf38001e25ab02a25f660123769001a4e4e503d81c85003fb0b301ac90c20320bfe802cad12c0313a6b400479090019952e800db7c760293c86202e6e963039b2f740259596c03485a240220a2b802257b16013b26460363a7bb02ada2d3033422f902f28a970277167203a48518033349ba0069b0bc00255354022b2b1703bce7db0300460c010ccfe1017f37e00329499200d771f7031ff24f00495189012dd48d005bb2ec0104ad8102f32abc0349ef7b03b3769e02483ea401fac11902fc8ade03b71dfd02d0ff2702f138b703e87da604025ffa02af044403f2c9f10084180f00ce3b820198ed0002a1ed5e03a3932100007ccc03bce3e6013cd770025771cf022d4fdd01423c82016ece5500247de903a76076022058bf02624a9d0227daf4028c54f2034f23a6007813e201a2775f02fb1a7a01fe5e8a021b0fec01d7ae100307fb6e00707ffa02c91a360036318001703a96008b4ea9014eb9b6029320ec013f0d9900480065032b872703d05dc4033fc590010f9a7c03d3a85d03b0baf402f7803703a2f2ec015b27f5028c544200665ff5027ad0ae02e32bc9039d9aba00a9fb850189f0ee03ca47ac008d64610200e6e9016a293802d78ace015e9e32012957f20299b3b2017cd7c7036b608002fce9e701d36283018d0fb5008191c800647eb002ebd0f9000d0d49030d1f2a02d334c2009174b8033b95c101479022029660110004cd44036487c600cb859101ede3fa026ced9c 7335255 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg224_2_6 : go 6291456 37748960 7335255 = 24201775 :=
  verified 192 15 37748960 7335255 0x1714a2f034738b10203fc0405008ae9013975270493a27304cc2be1015fe319007dd714036d169604bc584c05284ef404d4043a032868030285e94102608e5e016123d0045502a300aeefc1010fac6a00f9470b01a7655a00e035c5001104eb01b2db9e0426a53a00dac35d00fa728701047f9502155226047ac94c0052fc4102f7917d01a0c84e011956c50206c4ee012b25ac02b6b0b2043ffaa50146a5d101e59a7e01a3e8e503db7bbb01d4375c01ba7c80014800e102b84f8600fc2e34013cd2180436aeb502a62809038facbe0023fe550260c6ca041653cb010f8484048159b70290763a04d15a66029ced6e0291919c007b2ad3014f001000aebae400ce601a0240b0c4017c1a4d0154e7ec03c3360901972ba8029698a10165ec3c031905dc0254d59c01f0c00602f07d4002305a54034a07ee01225a260186887901f6e868009aff4302a4f221043dc22900f0d5d00479286b04b4d2b8015fb86b0161c25c01c104c104c8f89900fd0977014f1e9901b92426000c32e0012df160035383ae0055729e03f890560038b99b033307fd01719f320199732503fcf4be00a1f3ca00f09e1b01ffd12c006e9ca2006baf2001b23bf300f6e3f001632c420242f501033186b103147d63002f387101e823880253a7eb034fc33b0229500a00b9d664026fa82a01a8368d00d7fc8301dcaf78028c3877042e61b200455b9f0293b89402202b3203e705ee0234bdf300cfb08101b1c16903bdc369024f54b1035857150363988800a795440448152e04778bfa03f45c3703ff65ce046ce908008f6cb000b51330039b37ba0275162f01e49e7c023182ef00c9413d0389f2020494e1560119643900fc881202a6f74701db08a103a98910019e44e902e973d6020f06230202d41900e65b8200e35f0600596c01006e4a0202d6fd02037436f603978d2101c1d176042cc3f9047a845104348e82004c6886020bae3c03bf661902200a70021ef12f023b693c02d189ce028742f3007b96170393b0eb0193d29b04078ef60213188b02d3ad65013dcdd102631390014c708d043c4d79017afc57006fed57 24201775 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg224_2_7 : go 6291456 44040416 24201775 = 22225738 :=
  verified 192 15 44040416 24201775 0x153234a04d3a0fb03ac5ef805535d900589c05901560f02043442fa0441a1fa05a7d0b505e16c2b01c0d21704024abc0262f68400531a8603a994ac043e5159036f75900051627e02b7299a03c1dfbd03231493053002120238b82801199f0101264e4500d894b901d89d720228527101b01a0303df19d301b92e1b03fd67f102203a3b052d85a90100cade02ce70fc01241d7002d68fb6036948f404b7df5d0475d390036a8e40030d49dd0043a4f9015203c2031d72c203d7406f028e635403478176052a09ea02281eca0506fdd2049da95004b5a72800debb840267934e02d85c2103f2c569059fba4004f54c4305588bfc01e678b2046415210562980102b9e28805bd4cc60523ea7104d01a4c0396e4a5041692290562bfa1008fc58f00d3d42b00f2d0190030374501c92d670172e743001487ce03e8725c02196f1100b8c64700efcdeb05499c0a02399c0704ad37e301f5132601099d3304f5afa40097406d03b017d200329fc501976b7e0114e08704cf5d7e03632d05041d1aa303acb1e70107f23104509bb0034499ac02d0f99e049ca7910171796a009bf82c04d2430b029b6191052f79ee00a1b29b0563b29502cc93a502314ed404cac7f604da262b05212211042c1d920570499902ca4a270323c0500016e00d017998430186ccc70231748f03afdd4800da858f0039292e006bead2036c522203b7dd5504ac7e61027444a701eb0c480189c1a802e6b55d053ae6c400c0b8eb000f63b300456f4a0135c99d050a28600537aabb03312cdc004a161403f06578033866c5038fdc6803754cd0030421f000a114e801beb66e0359912d0302260a032e196300ae48c50302daea03cc94f6040df8200527123201853b9e023d7b8b0069a9f2045be80c00272b7b002ceff70024281101fcf61d021991b9043795dc04521ff40536cdc700cd393a0510d02400763dbf0121875403d3f026031b583c03f6dfe104de53bc04978f02028c3f3403b7e4160498d2cb0295b3c10106c3800460f659001fd8cd046b8a0300629af2030df42f02c6053a03f7ec6003e51c0a006e45c701714a2f 22225738 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg224_2_8 : go 6291456 50331872 22225738 = 27356961 :=
  verified 192 15 50331872 22225738 0x1a16f210255c7fd01c7b95402e69356036f627a052823d2038986ed047ebd24063b98320490371c04c9e2df045463d4033ea6cd01c829e00393703e053aa4950643d77d0513cda101dc0e1200533d810028f8920416a8760206aa01051c056e0536edde0490d60c0364967202d1c0dd054c3e56029d021e021db41201720858015811a900ddd4ae011add0803252751051fb44103de81fa048711b701a9f30604f9036000ad269d0043f5d2040e0fe905432b9003ff9e9c02eb723c05e0403900b6d5d404bbf3f004d952c6034d76aa006653cd04afecc4016f6cb002edd17802517c7e03b8daed05ed62a30575a2c406026e27064d259502c9623e029116360490fcb60402fd38012b04c80625d1ce057fb5760193f11c0336cb3b05678de50482d43c01e532ca03165b720466c71a03965b12028198a103e88bfa01cc9bb4007a0bd1017928ea02db857504fe1ed501e6229f050608920077bd99022c9e7f0004dc7c041bcd1f0142ef8a035f2627006d57bb0157c60f056f2a2e05ea768205dea37401b18426032dc58c011dedae017f6bd7012ab93e0010363a0342db6f00d360d80601ad4b05e9053f0190d60905cf4c840298b53804a9f5770593532203397a58027ddac50355b6e0045e4e71044910b401af3d7402f328e302c5acc103344f4301cf32ad01e67c8b00d1404e04981f9d00c31f85016d07f60236772501b386fd05020f5003459f59047163f1045ca14f04806b5204926555047e89ba03f387ff01ad63f00036bbcb01559c37049d9bbf030a67a102283dd3056fe344037b164f021daa8d0624b3290099ade300613e4203aaf2c904af06ab05530c6300a14872051aa53b018aa66801bb330800aaf7460069461e01948aeb036dfaa3045190a204c75ff2061d4e8c04f6a1760396f698005e9e3700281b57033cb8b705d9926b03fef5f60607eba205551227014599ba05ae7b3d050d376c0552930c0403f6d70015547e01e0a77302db062202b375f4016f62e900e8094301d8f603016f37bc0290de780320e059008aa15200ee12ee04dac64704c00c6502cf8e890153234a 27356961 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg224_2_9 : go 6291456 56623328 27356961 = 63764420 :=
  verified 192 15 56623328 27356961 0x3ccf7c403fec8240595591b070401c806bd227400af512b0254376c017b178502d6c027072a91980192720502f6be2306a79988067431fa06dc818f00c3e53401a16cfd04911ea205e7b56b0641320a0069862803fba3d302eaf7ed01ab9ee700f67d8206e854d804f1abe604d6493e04ac5ce6040c21900066576c05dd0f6c031744d100f9c310039c0bf9003e910c03ae2f2a04fc40a306a19d48061d5aa405d27b4b03f05844046c4bed038195c9009aeb0d0052ab670653ac0903290db90367087d00ab37b102dba5a704401fab0379225b01414944060fee7f054ee9b105716c80028764fa04fda270002125e804e4d00906cb3812017a03fa03acca210278c1d60180011d000e919700dd0cb600b5671f01d4cf260200b67c03c958bc072156de00fbce480467cebe050fcb5204d314c702b329c605ce69b400825fe6023a551a05a153cc052bc02e015a69ab01f1e4ba01842aea0655d2260398f382033f9371040c16ed0324fd360538b735067d5649055b4ba6004be8a802814d1a028e3ef101a67ba00114c1d40331cdcf02de41ca05e64eca01a31e0f0476767905f2f034053e6b070502f60b0063ab5303d179b001a1d3a302959a2101c06937057f6618025478ff061e5e99003a43840188fc8206a5908a035ef10a00a1dfca068676d7050338300258baee0109491005a6375801ea07af06e96d06069e3c720040658000c3591900b75fea04e3d6710354e0c106b024330647810f06659bf606dd626a000d0952032e8c4b041777ed0463347a0114124d018ffc3b019dbf750625aeef0241eb1f02e3d57a010cf41d029a8bd10662bca903807bbf05936d1902010d0505df927e0586d056043c20e1006e06d6050c10f501f9f21f0673c2d104bee908062cac270367a9f302e5e7ba00371148027d9c8e063abe91055c505400ede4360566154702a1bcc006b5bc000642f233068f412c05314c7d02575d3700e62e5502aec6c9057adfac0533176b01f1075e01d2a170002e26c403fb5805010868c302adcff7012b430904538f2f046799810569090501c8cc7405b94e3101a16f21 63764420 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg224_2_10 : go 6291456 62914784 63764420 = 50092366 :=
  verified 192 15 62914784 63764420 0x2fc594e076356700685655b013f931b0283b3e40398fc6c0736ad1d04e073ce02f9caae028eb15200b6e0bf00ead35d0403d7e4003944ee045a50bb029b9afa03ac86cd05a20cdf0000861e04e3ec3505abd4e100241be5013041db048160a6023f505600026675050854800201686c080c5fc305c38841025b845002b072a005035f13042c91af02520ca00373eed003816fe005c7d9d8009dea640059fda3036ecefc041eb04600ecf07e049bc54303de9985072eca240607847c01962d9a00b63c96037fcb41054bc3f904b0ba7303dcde37036dcb99045c433f03e230ef0426bbac01694e0a0642220201a548ba05e81aba0117a7ac051101df0445a6a5056848e904517da70489f28405e9ff9600c8da1c0390961602d3f7fd043059f50755f97b045ae2930786c5820099114d064e7f6d03edec700637331b02f8abb6078ca1f5021443050691e450011fefd300831e3a002cf08f025b0c0d07da8e2e05f270f303345b4a05264e03043844e404fc8e1a029ca1f802b5c103047bda2c02e90c1706978c6200e3b46f077aaa1a05efc213040a450f04bad8da04d91f8f0431914b05b8d4730085f12a00c0ac46079d134b03fd29c3079f86d0024455fd07a0907302d8ba50005993af01cf21ac037d4e120149ca8a03a91cb3077a9e5f0078ed5302a16a47059256a106a6030a0038455706b7249006b5d4d3077ab83d0414c06202afee2e030185e70445390a06feeb0f01dd3e6802fcb7d705fac97d0128fc3405095e6302f65817066ee82500ac398503f20ba806372174049736e505dff54702b09fca04bbe9ab0264937104a8b9610442f46b073a7a4b0206f96105f1619f0339b072059e02f105d8707a02b3012b022cc80f0708219704922766075ecb6404c0cb8a005813aa03c14e39045dfc7b049ce16c079765ce05379564010db97a013987290064dfaa04d0f551032ae6fb042036f00333eee80063f37807102dd301ae34220656df62078023ac051172dd0115eb0f06811e2600bcd9da00e800e707749a1307115899014e778104c655c905c151840020ffd2010b980b03ccf7c4 50092366 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg224_2_11 : go 6291456 69206240 50092366 = 79570137 :=
  verified 192 15 69206240 50092366 0x4be24d90589ed50006dbdde00701f49013c8cce03c5e92f0852a4d1033adea7019b4b970419e342022780ed0786db9f00d7b7fe061e77ea08d64c2c0649bf640050e509066411b00587a65203837df506b18a3b0767f8dd00a6479806b377fc03f113b800795a4000902a9102f2099906ed23fc085f9cdf06d7cb3a01c1a77e01b3953a0173c3560493d70f0424e4ac0450c41006ddfee90358973a0799328f0191b1d4062ceced0181ef1307b6e0240097936004c686cc0010505103951eaa063caf9e01c7b81a0530499500d8cbb60795a9aa02b734e6060814e507a7e51e036280a1074264f900fb0ab905559775009738ed074e0aa0065bf5f50211e4b400cfe4ff086aa9d601e17349057d64c80160985f01b0d3d9042d1099040cf6cc032a1f8b00e3eb5802c475ad0803992705c3447601eca8c4020d89fa017a3fa9017018ac03fe086e0240a1dc0842c62b008614a603e629460397c84b01c736c8003d26080684c328068e496d04c54afe087db79f0599578a051131310630bc5e083f93a001d16ad201d791b0059833c7008ce5dd001cc963064bb09800986b17080fe58005b617fa061fbd3303fe89ea00d4fd8c03950c02003e825f06638c8d05acafd80537c62f005e7280086db751055f38a906d1465107a52337062c376d087a0ffa04964ba50515cd43064a38240743514004076d8e00139c48000811e10796ea910742ea570729b37c06c803c3053c423202328e1c03eaf35d0520094e03cf2819029fe98b051326c6043632320790f56c06e877dc06a8eb470384de7304eb6c9903f55ef0008c3218035743780363e1f307716ccb047de1100216a9e601eef985023e88f40217abe70100f70f01b87aa90862fe2a05b8d8360151c97e02ea0a81048adadc0084cda702a70b8c05606deb075b32350246402100f1a92f0741100501be145902886e000673ca3e016485a3006edc2f05231b73050b4391054290a40293496006c7e3ae05bc804403daf29d0061d32907253b810175f42c08410da4005087f101333ba50350c03f0758e976051d82dc0401a45803386ff502fc594e 79570137 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg224_2_12 : go 6291456 75497696 79570137 = 52332314 :=
  verified 192 15 75497696 79570137 0x31e871a013c3bb105a86c410569b91d07c6b1c006f90340039fad5f0559ff5d03d4129601d9baec01c61e45010aeff6055af18605b3e99d087eb0470750ea830389473704ab7e00088d1d1a08e9e76a027acb0705e715eb04a967a800cf9aee024c971006dd411d01efc8910240994204a4820b06c788e605ab038603f26cb801d57e62004d762906cd9f6f00697b6d0615127502a22b36075f95150475225f076cd1bb0259b25a085fd27e01fb9345005ed9ec093adcde03e8ca3b032e357505f194db09395b1604ab911503e13bb600752b4a07fa7f8806713f1f05ef799a0261c95504dc604e059eca9b087ffca900c76da408be17140100e787049614ad0757f47402cbd43f019513cd06bfc4f200c1b2e4031ecc6306f4f9720359b93e01acdc6b033bada404a9f05802b59d600368dd8d04464b3003f5ee5d07c315ba0804680207ff83d207ae4f6a06e9a64d06a4c3b0030659fc061a2f41020834f30668020202e54451002deb04000c8d440183aa81052eb7fe055f109d05555bad003d6270038918cc089b5c2d04e5b3d30950c817042c95b00043a14d03f3c8ba04b2100e03aa8c9707b1133507da361502d299180449885505a800f502bdcbcd0712ecfb04a150820197a3720946ee6001d763fd0242d20402ec639206a574140789fdd80252a93400f9e40c04f0b9ad002f80a00726655b087a98610763f8dd069081fe019c8dc702f73a7202d1651e0830dc72039254b90504d6a204871a2b03fbfb0f0370901105f13f48071faf720668baf106b2ece50776681c0668dabb07ca27f9081779210131740108609111055c5f0500edae8703ae2e4b0820a90507bc3ae0090ee187060a5e8805f0d050067606ad037bf1c20535b47605b74923021cb51d004a8abf0745981a08b0e0a5036ee81f038b93e201011495030e98f30426b05006716a140149318407a6d703031e201e032c5c8900e3a423013bfbc408c499fa004890ba01b5f1340168d00402d1a20d06568955060442e601809194089428b1089ae36707b3dc4e0499fd220181b99b033e494402f52016066ad78004be24d9 52332314 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg224_2_13 : go 6291456 81789152 52332314 = 144184546 :=
  verified 192 15 81789152 52332314 0x89814e200792e1e03fd319f06d5b40506ba67b40520a0d70818b51c020a6c170864e45a01b2763e07e50f2709e697b507450bd107563f8509b5d4e802b1c4db04379ff40192ccac0892fab1031cf7a300e3021707839b3502739e890a524a36055b94a705cc6b410869f34c01916da100e3a6740311b76b0246dba4030af06603585e8a05e8147707256f3502f572be02be45250242b5dd05da97af067b5ae20634875f052b37d908fcc8e8076c3b8801dba85c060c1a4d034f1e9c0715b253063155c502d39d7b020efdf109313fae0864b42605aa3cc104d9292b0260c853049789df07d141d60166cdc3000cff7807008a9f0201e47f0084fd5003e3dd9402b5f1b0022bfb82039b55bb0974531702ba39fb0372148b06ecc1f104d30b960079d4cb00a348a00a2da5c0068719ba03f4595304699b9c04f150dc0176960d08aa00010984ffe0080a707c0060ee430910280403d326c4077eb2ed082424a105b8dd91006408d800b8130706d232dc044d8dcf03af501a0628641607a3bc3c011d829d0066ce4e0453350200159c1e08061d64039fae7d069490220609c6bd072dddc4052ecaa902132fbe0854ca8c03581c3e098666c7031c00c2060ef0dc02ac7ded00bd0b20013d1865084cedb908c0b973066bab9d0282e2e208912aa20603224f09e40e790836a6ec066c4c5000d7a3eb00e207de058029a8052e79600003aef702f2ab5900934bfd095babbd07425a0301e076b101ab129c01e13c8708cdecd801b4f838088ab85b01e544dc0855bca907457f83049b5d6a0727681202230d75097b9c5406772b4700f5d18300108de006ad795a00480f8b0972ec0104cc9b5202eee0bc03e8980f0292a7a007654c19064bdab2095e2cf50659e68d01ae7620031df87906517d4d02acbbe102a821d607502c8608c368d50699008a08b7724c0429b46a0556b90e00de30ee0983ca2206056a3408cacbe2095093e9034d6b8c082ee557097a824a0367d21001f5e6c2034c3b71013085660410e02f04bebbc90678a9d609a225ab06e50f1100501eda0543f5bd0201e2cc096f3656031e871a 144184546 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg224_2_14 : go 6291456 88080608 144184546 = 58199678 :=
  verified 192 15 88080608 144184546 0x3780e7e0627aa7f0a499e8d09048eaf04c5b56801d65ba406fbf4ba021ca3990a116c550368df490a3dd84d03d20ec50419608f087ca2e002ab5ed0055653710253561503dfccf509e16a6208d0e27c0a54f2b108a11e2208d728710407541b0276bf380115d31c079b29bb0904cc13058363df0b15382102081595095578600aa04e68089db556083a7afa02e59aeb02e5f2be05d864db0b1846b408bbd3bc0313a30e0a19bdd502d2d562084a1121090f3bf30060aca80065c0fe054428d50a5888ed06d04ea6088b91c80afa6d3f05951d6604cccea204725d17082be9aa0061546f0994bb05095cb6fd0a0fb5ea02d2dae304fc8eda070e0e1107105ef705a17ffb07a9e4d907917bae0043fce3020240d6087c38d402b3030c0401cabb059e3a1c0831957103496b2001d9d1f7005475c30839685408f3344804565de2072a948806be3875092ef7d0054b55eb077a327d06034634032ef8f508ee569301f3be540869767a05ed3a610aa95cdc098b9cb004da2cb702e9c09e01d1a7b7050bfcab03e3377600e121c300b176bb041cb0eb06ae4316041d98350692260d0880c8f306bdeff304e7baa00317ee7e0a2557e60acffab408d6df84007502cd09bc30c902d9d2340360b9c505964b810463f24d00bfbfce0121f80507a8cdf805eea4cc098ae68904a037110a17eacd08a2901901a1a63000ef19560a902d91014879eb04409fe905e3ee2104baff2f02ea696a0a0a939c0167f068090442160a30d6fb06a9a4e50aa9fce802a277d607b957c80ab1069b05ad894e05ece312054baffd07b7524103dc224202a51a7a048835a503b9e81f0594ffee046d59bb09005b3d0588047608897fb0004ea0a00461a6af059e89e006d64da80456bdff049ff9a2046b6828096c163109ed37db0028c7b807ca6c7c065075d3053e41b909eddc8c09731cec0504cc6f00723b2c0257d2df031f3da704777bf205d2763a00c4864807f636f6026f3bac084a5029035bed1303cb41f60756426a063e77bf05b0ac42073dbf2a077e855202b2b13d048cb9c6043829fd0228e56b06ac1ffc089814e2 58199678 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg224_2_15 : go 6291456 94372064 58199678 = 192386724 :=
  verified 192 15 94372064 58199678 0xb7796a409a7f4e2046c5d5405bc83300a56f840045d3c8d0bde7af50319d8f9039dfece01f0ad5a02fed9d107e44c05082034f9019ee85000283e690023cb40092d947e0a7a59d1081c85af0afadd7309548e1d0002d7f101e0109e028a2f360929ffb00963bc91023eb8af07c80e36051d272d088806fa0585f69406dd74f5069218980446fa640642dfea0470727308389a6a03bfe4a8010c72300275b17c04734ba00986a5850ab6538405ecc40200ca8f8f04d026e8030aa68602c758370a1d79c305c5227002dd355303f3279304bf5536069568ce04e0939b04753ae20a11575f01e232a700edaaa002f5f928088ebaac046ee8c406a435c70b094c6506c169aa057d14f401309e980bb94de708d1f2e0018c041907100929004cf922001d5cb205d9a3e30934dc4d0b439a700a1eee72012411b30223ce7308d3bed30af7f059044508dd0a7dff4c090927e6094c1fd50a80fa31091b8cc201ab0c7a0b2c5be308deea880490e1670b7519a302ed742e0968755202331de5034f3d2005e177000623d89407a1200a04de5e890a1774630025c96f08f0c912056bc32a0321a16e079b7333007a83d80999f83d03c4eb26001dfa63065fadec0394bc780ab943960682bcb70692123c023af92800c3652202cdb4eb036d0c930a06e91c097134eb097c6aa302cd6a0a0b7c499a0ae41982051a6eb900dfa40900436f2909af7da002288477003c088f0093132f0010bcff093c91e3097ea7340327ace10334e81e05fccf12099abaa10a2c969a013bd972065fb2e501f525ec06a9817307de747e04d32e4609d9f9e804481180084417cf0645c25705843bbd0a71ea9107bf1b590475dcc00442f85906cf090709fc719301b5c36207cdfaf9069c75b8040a80d80974dfa60abf947806f0105609829bfc08e2f78705fa2db50b3b7bc40610ed880063790800bf5e3703b7d3540af794620b12c90b0b4af5cc00669a8103220ca200865dae0ae137b2042a27e3023a29dd0abdf5ae01c22eda00620bbd0202a46604efc3a000065ea00157c71b06a4f97c02289c8403672cee0a33e67a03780e7e 192386724 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg224_2_16 : go 6291456 100663520 192386724 = 170593379 :=
  verified 192 15 100663520 192386724 0xa2b0c63050bb5f5093308aa09092aab01f775220a13af0c0326e637009ee1d60981e0c8090b002a0771706e0af7cf8d074026ad02fe1b5f0133b0d4098f46b604c0b31a028e68710896de980b251e3908a3fd21017c238901dc46ab0090fc120b1f9a1d00dda0a60c646c7f01cf9e1c06e5651100c89cfa05ad23260beefe3609b573e006ede87407d5b3550b11a732066648600244302807e518e006d77f6300d64ace0613c9ac088da3020747cbee09c4124907bffa810c0e312b0445adb709377dc407c37318075664ba05ea5e00098ae9b80946be7804699595057733bf09ceb12701a0e708086aa6d10a0629f30604180506f2bc7a08c91b19014820e901702dad07e3e45e07330eaf06666d2e09ce4b2c0982b66107d73f190bc6118803088b64017d6a5d003900ba06d115ed093483e70873a6cd0180744b090bcb99091c35f60a819c3b0aabadc8024d831102fb6a980972ae650174bc840872f6160c0995dc08cfa4880aff7c7a0b847e0f031ef23d094b124f08ba3ac5088fd5e901a6c9fd0847567401e2eb2c08e496e602ed0d3304912be909e01bca0473540a09ea951609d9f43e087ce45701e97b9408a4cdb1034310f206270924001e59e903e6c26b00f69f1c0c1d24ac05169dbf0735f844034d04a807e4993b051fa7700556c19b084ef27704cb7776061bb157043c4f7104066aa0006f9a770b0bbe6b00a0919b0c1b5e0c0c073bb808497c800a03c6cd09712e6503ba954b0abe12c900569a7a08310ab00b475cfe00d38edf0b82bd5e0a7ec26d03c78695099071200b5c71ce0ba2fc6803e2f3fd07b527c206ca727809d7fabb03cbcd2c0112e3210a8ff24807cb828a09018a3a076bcb6a0595da38086f49fd0365338308e919dd0aae9abf08865e52005b2bd00c08572b056ba94a029c5fbf080a90450a77fe330329987c09fdd0bc08214e7e073146b6061806380524e40a0b29be480675bfab02e6daf000dcb81c0870f2490492ad26082c0ada0839153904693a8e0beffd2209bfef8206e4fb55018b9b1704e7dbb503f460fb0bfb814b018aa6ba0741e1e60b7796a4 170593379 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg224_2_17 : go 6291456 106954976 170593379 = 221444929 :=
  verified 192 15 106954976 170593379 0xd32fb41028f240300c1947d073b37be01d3c14900ce6841061b044505f759000cc3ab1f0445cd070c7c541100e035d502c625150488856b05bbf59b03c7eaed07f365de043f42a801e546b405d6dea0085ad37406e8f820078b747a0082cc2302e04a2004c5904603a9964e05620bf008c8ecd80cc07d900a89f159063cbbf10934220d01086545031321ad006103540b604cb205a1c66e084fe6910cf5d4e6074dac8207e12ce2028d692f0a78346f0700c2c8010a81480880ff990afca9e1048d245f060c0f580603f753025fd3e90c8cb10107c5a92402b6a0890527f55e0d21765605a6190b02ebc92c0b111c2d077b0ef30ce063160721de0403ebcd3a0734bfcd0ad24d2600c630950a1b2ee30200bae70ac4881203f14bfb09692742037a9dbc05c97e3700bd65cd0a1688d4096056af0786d09b02eeb4c100805af40928c96c09240e5e0cfb4cf5017cda5900a5af92080ef75700ff306208c7969e0a170aca029a926e0a2972f201a2f8a204fac372015352320816bee20909d8b103c1d874060bcb8b02cf7ae4040745f90b0c243f012017f005222ed205fe59cd05914a520d08aad808c4444301d7cbd50c5dad670117a11a039204c908864231041260c5092f561d05481d0c0b86c7ad09fc26cc03472a360156e25508a7e8d504db2d2109a72e190c2e8f3100a433ef0a51517209e6b45b01e5976f02132dac07314d7d07cc38060307490e0c408f4d0b411dba0b6290c00553786b00c7ad43099951db038619e003d445c30cb54b8a0bad478602b491f10a94048b01e8663407be20eb044d7aa605dbb2490383082f0ab5848d065ff4c202cee843042b2f4904fa847d04d55c1b00e20c9e0a892eab078e4c48060bd30c084f100e096565ce012a73a40a26a744033804df0b6a084c066f54b405d7105209347a61073c6875007b1364049f917204aed9a7007e8a9101f22b1707c938fb0bbc33800848885d0a3a9cd202b7caea09b33e6f00cca4b5054624700bd50703082c6dac032dfd3a0266bcc2016ed594078b703c0c14ee6904938a5d0844552404ab545b0b8bf7bd0a2b0c63 221444929 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg224_2_18 : go 6291456 113246432 221444929 = 187091518 :=
  verified 192 15 113246432 221444929 0xb26ca3e01b80ab20bde70800b3ffc3a038b416c0c99dec4038afd60041a351704d61fc70234456f062580d1084557720bca178a0b630e20018021fb0774f6130670187503e3ff9d0e1ee07b081cdde90c84c33d0a08ad2d085c39a80d85c576070112cc0a96db3807b5030709f4156907e230090b30e96f0c898ae20cbcc2b202a55f85043f71ba014debd70393ef3300c9184b04a8c85306f2b05408da822206b016eb0194aea101d1a38b0c031c5800af65e406cae97509d54850050720730796e7d300baa32101f6602608a1f09d022366ba0c16d84d07d6bc6c04b8dd2c0c6169ed032ea3070d1d90e8014fb2840af457090a1eaeab09385b090a74da7c0228cf3b052989f700c253d50dcd2ad5092886bb042a7d9907c75b380da18878094d003e0459001c015f3c8d047a65e70a55394e05d4879701ac44e9036a4f7d084bc7060ca2fd74086667040cbbe93e00364dfd08d1187f07dd2d6f0b7758f40793aa560943af84001aedb40759687e0a4882760507306f02742e31032719c601ea609f048d8b1e065655450d04e91f09783ea5031287f50c1479db05ef92cc0b7fa80a0ce0d4a3096ba7bc08c148090c56b9a10d3345eb08a0642d00384ee5059e64fb09e6755006397f41087052f807582d120842d09e005c2b7709311c830d5c70740ce88abf0c94965901cc555d00afaa280b2098150a0cfa1107b6a889075003c70c167bed0c1890530a57353209ec7e5c0d25329307a6a1ef08e8649e032f62c5072318680926ff3d025115600bb45eb00c59ef5503aafe68079686be03f14fbb06c775b207d50af00676088005c2c1fe0ad873510bd91c370758742c07b449c10a6396ac0928aec102eafe2305dcfec80b92811304e5084d06b72eef05cd4fcb0d387a760a15649701fb68fe0cabb7e604c955a6035fbd16008d4a660903cff1012e6f9d0b412c7603caa9670463e6af01edc8030883c65b0406024307c54dc10cf23de10ae29436067cf35b0aa1ba5706299ef808f4ef9508b34bc2039439440a826cb1049c22a70b3c978e043336480a8039850bb3223403ff11040d32fb41 187091518 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg224_2_19 : go 6291456 119537888 187091518 = 96800786 :=
  verified 192 15 119537888 187091518 0x5c51012090ad035063519480e413a8707686f550add9d420c9df96305b883ce03edddb50bcc3fba09a0a0890ced67d50b63f3b404d6e61f0091691207cb646702424dc30dda79cf080a29230955171d0a9dba4e08cef5d502d9f73508d754ce08e983a00eae476b05c672ed0bcc0ad409370889027ef5b30b9ab9ba07b4ac8f06d7f10201ed03f9088c40be032ec6f502f8e6200cc705b50a16918606b978b60b1b0e430224724f05ddaadc031bece102f5f03902fdabbd01be58b80e8357f201bb1c880d1b90a70222a2d40512194207ef8215032b495306c1c5a903eff2e30211ed1c070e26f003460524088b2030081f0b8600a6b0e7038ebe3704f38a460e0b0c430beea884018201980985b1a5001471860a51129e0431b9ef0bfc1ef00e9bd2db0c1913a40605e026038ddf5c02bdfffc02f02d6c0cd8a6e90baeb7b00dab813b0a03fae50556ab0605ec166c02f4e69c0c9e486f0b20d5eb0bf8c38504e692010be507c40d33ce050b4db7f70ad3d2790a09007807896c5204d37f4601ee02370743640a047cab630e8145f40585f16b0a7d5bef0bb60cb908c826e0040ec1670d7e459709135f1c0c3942080b4009f204cc6c330332448f0360efc2054a07510300ada208211c0908c50c9b09d975c602e1e1570826cd440620fafb06a8099f083e0ef1097103600e376e430cf4818a00eeb7fd0d86bc0d085ec6530de486c60a4d0e540780121d0e46dcb9085b1ec701602c2000e56bcb04910d560be2b6010130ce2f06768f6e07ff71eb0c1b70f60958405b08373d9500c084f00bebbb6c0bc91ab90310bc02038d3fa100a5ef4509320c110980aba60d0dea800665aced033c8fc40939899f03f97eee07871f0608d71b2205c634790da548710e00d6d403506d850541d8610ade08ef064dba7a02af4a5a09f2c36702ea67e50c4797e000583c5608e59ce40885432106ef11960b4145890b4923ad0c5fecfd08f160ac0811dba70482fd9b071d0dba013abc4b0d54fe3402694bb502ce47ed01f4a5c102b8d1e102ac57c908acb2a303f31f480a845d4d0116ae5205ae71df0b26ca3e 96800786 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg224_2_20 : go 6291456 125829344 96800786 = 110521978 :=
  verified 192 15 125829344 96800786 0x6966e7a094f08fd0cea1cde0f4b289b0de47df20d2ac2d30d262458090b68d00ac160280cbfab3b0b74289e0e532d670aaee0f40f3e5a060134de0f0f1a1261009d8efd0d47f17a073a5b100050c7120d13dfa309235134079c782608557cb108934d6a03553490005291580742bfe70233005f0ce5610a05a8e7b90ae8fa6d0ec2ec04031681370a33d81303d0aefa06fdccfe034c59f1032714f50793a39b067d209201562751033b2c8d027c1a3602973b790583694809764a9606c81bc50e069b59059121700757f6520404b0a20d164ee3079b0a7d01d763fe0d098f9d0377f0b8051e44660991acca019b0317041d65e50aa7f073020c1dad0eeaa5dd0c1cb57d018618880449d99405e88d7504f4b303084ae25605d61f4b0e57c5f704d436420aac3d7a0c7aa92f0e3191cc0bcdc1ac006ab69f0987d548063d5feb0942e6f40ebbcb8406608c9f091edda5019b34bd0a6a61390566f8b702aaf9a800a203050963b6120818449e0a5eb0bf040aaf240d7d0c1e0e320f510723e5b6095d2cb407e401f40f3790b005e9bd0c036fd5ff0649f9900de7054302cac7fe0d4fb4ce07e2a4b4007178500770105f0ce1b7070bd36c4b00672acd0042978a0990aee40e45cc480786582407a49f1e017e89d104bc09a905b9cf5c0dd1079e076d105303fe56370b74207c0594ae7e02b1cdf90d4cd3be0044a4b40c091e6909bb2add0607bab20cd11b06028384780e54d3c3070c804c0eaa0573094be8280109b383041dfc720a6835240a249ed003bb93ee0b6167a20b35f967044f0668017221730db8d54100251e01093357b301910c9e0ac8c67706270cb50ca597f908ce360b00c5ce6701a3b8fd0085b59d0847451104820e2107135ef2057cc996024b89f3057d3e6e01442c7309b4eef304f111c6059133a4041cbb9806a0e79f077fe4eb083dea7c0a6dc57e01434d2e09228c0b07c88bd8019c58cf078b39b306ca3b5606c0ed8801df5896066afc0100d867200eb2c58b0c68e61a06999f3f05780b90006ee49c0b4f0b4900781c580072bb79037f06e7043093740e2e1c5a05c51012 110521978 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg224_2_21 : go 6291456 132120800 110521978 = 266864810 :=
  verified 192 15 132120800 110521978 0xfe808aa05727b390bc9be3a00fbf9a1106db046007f4d410757a3da0e848c0607a45e870dae298904cd7503062a8c8e0ec02b4209c341ad100e6ae30381de76057b74f002e3d1120b3c50ba02f1c8020c553a1a010d0aae06509e88085cea87000063f60abf6a6a0f2c141f0b8136c905c8ea15095053770e94a8ee0486023903937d3d0154e1ea035c1b210386ab4a0174663906230aed0a018bc80fca468c02a597140a68e873099e603e072a8ba8044fc43505c2ea8308234a7f03f1ac57100537cc09a8dba30228baea03c42ede0cbe33100c40af3800bc232701ca475000aa3d160e5fe7ec0f3630f106c9d4f2019c6eae07f7a03006b24e920ab1a7510622226a0f06d49f074d32a40aef333802e5c9720e9ccfce02bc2c960571168700f781e10158c2bd0eb8403f037778910caf94320f34bf0e03c6c5eb0a30951c092c76160ccba05b082598de028d65d3073668b208d1244f067478010bdfbead082e44ce00b1e2e400eb1d8e0f0b008007d78565054479420f20104305d2ea0e00b805d70cdcb34305846c3500e6d2240ad149c0037ea3f10cc44ddb06e79ec107cd365c0a88fd47073220bf0ed7429201ddbb240cfbe49305d6e6e80bdaa3280d7548850d38af3103d0a37c0f13187c0beefecd0964643c0bc3405001f633a000b3eb290391c50603ef7d8007692b1a04ccafab09a0051d06e6cda90cfbee6508193f58003c9c1e0670971d0f6e5d7d0854bb25014bed2f09fcb03b0a795bd10871fd9a08fd8989092057f102a86d9a066b056507ae9c540914530701d4dec70e13a3e2005137f30239280205ed7e3b04dda4d00a2b78dc0a890e6b077018eb025552b70c37c07806ff882104eb33920fe2b60f01c0847803792fda01ed048b06192e92083ea65d0ed914f60ca88d53051ec7d70ab2fcbe0938e97f008d39a005712aed072f03bb0259ae3e0ec42e8105799c840e9824660e9fbf1a0aa215da05df3249056cce730d23e763016225710839a70d07844c9c0e6b9b5104941b0403a84d440c47fd3b0b30fd3f0490e4f106dc3c1e07cc1e570a3b10420a9fd52806966e7a 266864810 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg224_2_22 : go 6291456 138412256 266864810 = 105069284 :=
  verified 192 15 138412256 266864810 0x6433ae402afb9c203053b9104ffa92f0fd6ccad0e5e5ed90284e36f04f0033c060a6e4b029e1dc602fc75310efe3c4f0352e3c7057135920e41f63609fba53509abf6860b7c3f960e47d9ac09d416d502c4bbd7012cee1a01b4608904d4f1c001d56a42065664fe04dccd6800f446391049366a012420cf0a385d440a4d019c0e76712402680b7603816a6005b752230b8ec93002fc1c490693f6670b9a192b069468310812731310ec512a0004c99910a914e504d04a040688808f1096195e0470c3360570c3490622d4310d725bdf0130024810ea3fa910967471048459620ae780ac08b610a80977e9c30e28d9790f5983050072376301ac9064024f63770eeef0a1098989ea03d51b0904e7f2380eb55160103cbdd51029ae290077dc7300fcf0e50d4cb4b7053330830256cdb10b4e32700bedc56d0f92cffc031e7b0902befdb9058de85708ee78ca0488ec910b3bf0f80d13c49704770eb41090071404efc35302254d7c0c52cd9d0ca50eda0729b1110f01427704235b280b2afa5701bcac370382b1a70ac5af5202af6d0710c2abc5011b594a0d13a981017579070bae42560adcb8890bc3c4ae104ecec300762151013ef4190ada9675023563c90975c08a0940994c0cdb10f80eb5f374017aaf1d0abd1ebe0f3988e508942b230094b09905c497b401225c32074e69ae10002e0a0af3ff7a0ed484430375bf6808eae53c06a76b6c0bb0125b0270d4950b01ce820e789c8e0f5a548e0c0f674902b9c87103680987066e6f850a2f9c6c0e7dc12d107b2aed0be877fb004e3bbc0a55463704a7d4eb01887ba70fb812f603c7bb70106572c501a5b82d0e129f6208b4e27e078ca0fc0ef0389a0d45db230794255504843c070801392e0c21b1a60da04faa0e2a64a70e53a2fe087153c605e5696f081d19eb0bda88200a43fb37099be53d0c6b8f970dff11f804efaaed005cd49e0489626c08af908a0199397a08b5da690fc9f4420e35b71e059cce8c08ff38bd05286cfc0b3f88db0e7e2c830ff342900669cbc4093c251d02e46a350fae85d1048ed630072da1c80f3ebcff0fe808aa 105069284 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg224_2_23 : go 6291456 144703712 105069284 = 301954748 :=
  verified 192 15 144703712 105069284 0x11ff76bc079df9120d03b5dd0efa71dc025d807b04043e920e3258e311d5e3240982d3ab00565e67070d551e0d37d7fd0e76cb2a10b849a310b6427a02b3d3f105fd0f580ca4b51111262924093d4d73072646880d8aa65f019e62770b0df5f60c09742702eb764706d8f1ca0884b6600b1e6d75020fc6d002bd31070f6de768053acab00bc2788e08c4cd900966d29303d36766041872330ad3e8e50e5d0fb806a9bd3405fd56de046aaad905bdb3f4111bf05f0b8f17af04daadb10b86f28c037d43b9105a1fe5039ec34d03333e260ec81b95069c51230dca52f80c672e7509ed405b1073da021031bbf30004c51c0096b47107b2d2170df27a03075f86e81168e83c035a7fcd1119aafa05a0e0e508ff1fbc0d57ea61046b266707b6714b0b0400590898cd0c099a7a390f9199bb07556a410bc552b3040c12a90137a25f01b631e80b5fa2f208f911a60343e283080a553406b961a004173eb911363df30636af4b0e9490c50c2eb45f100295ca0eae6c5b098484e906ca48b50ebc656004a28fc40babf983080f8bba00d4e73f092b58a904b07c7d0052cbab02468b71052704a1106d5b30029fbfcd0f0d0a800fd57dba07d27f380c4189d00869fbd90cbf6f7f053458c70a67298c062e75d2020b9a5c0c017d66070256e2081c43980cc8ab090b36091d03eb0c881034bb230fed5a2a0d8d2201115ee2b00ba4a95206f630e30ddf4f57112e7cff04137d78096729d2104f35f108c103740c6e4c740ddfa5d10e6e348e088f41b500f92458076420e90cef27b005e9b52f0dee20720b89058b0fed3f760f95843b00fcded1055548220c0ad696041b301503659abc064b99d50b0cbb800b4b52ce02ba57250d624a7b04bda97408554b5a0c8ef3c910a237be0e70eaf0027f2b800defbb990fff5a2e0a526d35003beaa008a8dbd008b1814a0eb2cb7a0e87ac5a049864c301b56da808b50c3b022e537c057bf1120e559b260a1926af0b38e8a5085ec36d039e9fec0fc0d2031051a2aa09663463095ae99c10b52c2f06849cab0d3c4c360cc489380cb4911f09d8ac030214032906433ae4 301954748 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg224_2_24 : go 6291456 150995168 301954748 = 163947179 :=
  verified 192 15 150995168 301954748 0x9c5a2ab05235bef04e6b44702e2bedc0639d5f20deab03a116a7f220da33f2504149c3b07f9ebb90a950f7f031850310efcc2320f5c7bcc0de2705908f0d78e09644a4c0ff803e009df68d80cfe66440d70c93c01fce80809f62eee0150cab60ad60bd9062a58750eb9a06c07eb3db30215c7660d9e10290645979a0e18c52f10d064a9091a26e006b52dc70097a86a04e1c9620eb124f40f97335303c6e8411120069f0b1788ad11e8781a0cc32bc2020b86a109f312ad091c8d320080222f0c70c20a05c1e27e0256fdd210e2db2408c1842a0417f7c50bcf7f74007cc7c501a2df4e056c490507c6a6360962037e02e0a406064e77cb0b8299150b68ecd30ec28cda0bf727be090d338d079a8a3f0482538509411d5f0f4e0c960400cf0010822f701170835808e7f241073657ff07b32e0c0fc50494081ad3a9093469f60fe451cd0070f9d809c1ee660bc5aab70413f3940718ecdb0cca1aa80faab49b11d43b6101ffe6d106df82470b5150a01213742e0640cfcc0ea696c8076844f70733f8aa0f6150300006f5480c7afd71018dbeed08de4d830f3013c40f62eccf05dcf2e010cab54e071a98a904f304350a86af530104ab3f11ee49cc01833bf303ee28fd09e5a17202ed5fb30be100eb043410bb03f755740b665d1101be2d1b09fccf270028b6dc0ccacbdc1183da8f011eba92008a3205120f459207c26c1c0779633a03da8623020dbbee049e797902844c760175179a0d2c998a0ed905c10a3d546f01a951570ab21eec09fc9f9905143b4e018962be000b2028101162780c7965590ef8da3409aa7edc0bff03af0e1904ba08e72d20115b2938074ea73108c71cf409f7852d04714fa900dbb1660e3bd461093ad00f09c47e2a0e612347100be61604f41fdf0ecdc50d0bc3e8310b7ce7fe08f83a86096e2a8c0628ac6f08e3ece20997d66205423afa03a4d30203a300c00c623dc10cb4025b099af04e00dbebcf08102cda0cf3240d077554e806cc6e5606ef3c6d09e28775094039000092272006f8ba8508e9e3630b348b410004b6540a48530700dcf5cf0c0e6e8f11ff76bc 163947179 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg224_2_25 : go 6291456 157286624 163947179 = 188531646 :=
  verified 192 15 157286624 163947179 0xb3cc3be132196780f29c4f0137cb05511b89d9207f30245044c32300a580bc8109d2169022ca27f0807d4a70be3797f0026d3e30c59e9e60a30254212a6ffb70ed56e5c007758021333c94806532f2910a7d681109cf9bd12a891ad0e927bb60cabd75c001d4aca0b0bf9f611adb2661343c77301a7d84109f5b7b10d1496dc12d6b443004f521a08ff72b908e81e3b04c0409e09247ded02c7c6a405969a2b0ade42920ecdb10f0d3e6882040b645f015f815205f3a1780083f31b0df063ee1344398d12e9369107f9cf2d10771125046e2185083064a905eb3286089d4a020362fd8301555f231343d8440ae74110024e0a0201ad34a201079d411165ce75121130ce06b7800a08fa5fcf0a19f8610f0e5f8f0a82e5bc0699854a060875550d504bd1004aa1b3027e8ec30fd6465d10784f6f0bfaf4900c39a735038d63c005a9c5c2070fa95b018587d8100df207021c87ea0313116809c95c5f0e524ae403fe068d079f025707157d5404d47e1f0d16753012ef0d6d00805e3f010f6a980ef9c8a210ec40fa068d5c1206b90f990706d6ef002b4b39041c08251251cea303d05f03070f8ed30b669e5e026795ce08b4c88f0275020b04c1021c01c702270bd1871d022f69fe0c83bad0010b3ea5109ae5f0010f7e1b065c86c412ba5c09124eead20eab4f48078d918b08e7c2510741fbde09b4956908bb0d370f3515430074293a06cb55ab06416de2073e956a0e3d6f6b108cd8bb0a8b2384081467a50c87466f08a0f1700311e33c07293441006d13bb0755c89205ab447d11a630020f40589c062df18706e1841b01ea12fe112b5c8f0bc6615308be781006e111a21072dfe907a4d7630f6cc507039bf6230ebefca406ca371901acee0b0629cbd90b8cde370f66988604492c2c026f4b2f10c2e1f30233effa032f85900c94bf9a08516e8d03870bfe1009202d05ef90e70ae15fe9059e30da07e61410118d0bc40ed75b310ea65e1102a1b63204875a04047114f812285e720d0696590f162b0801897cd703b593270ec91e3e0cccdf6b04eea5010a7282ce04fdbfa60a5b63b109c5a2ab 188531646 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg224_2_26 : go 6291456 163578080 188531646 = 234091830 :=
  verified 192 15 163578080 188531646 0xdf3f536038e8ead0887de0709f708e3017008680203440c0d730c110341d8970dc6770e07375b8a1215c044128d2390134b817412750c0113b8137011b9e76310d75da4001f00f4051195bc07479f6412e2857904cb74460e32f8c904468993069e134b046a5b83071f5a5e03633beb068c88650257d84a122203f90378462e131b848f0593eb0108029cec0daa5f53030267760e0933420fc7d5ff0de8957e0b7333490c43d0eb11f0d79103ca07f701c7bcfb0e659a6002ae21580106006d04d717fd005cdbbf13a48e7903afbad0013f2a0e072c24fe0b1381aa0839540403052d300edd72c206b6216f104050f9077e43720e5370e50f5a864312cf9794092f84840313fd08084de8c0114f7aa900dc4a6a0aa2e78f0d9bb9a508f89fa700713a3a00eeac4606cc64bc037f736a12060b23100c2fb4001081f50b221a0306c254b90e8f7c0202f1a2e607c3f44d0a9f65b906090c6e1122f63c0e25e6940138a3aa086aef6800dfb6630eb30bf608a885711179f51b033607700ce66ae8014310ab0f0bb3c303113edc0e9485f60d40afa00e97b7b412f563bb12f9d9330ca8a00d0120e52900c8f9c90aee4221041d80430c7847e50a2f5b3c029efdfc05d9d63b0c8e13d513186b4f0615aca20f4d660101daa299073976820ad9360413521e2409dfe53e0f8419a312b9ddff0d93483b094b01b9016d712b0db5d9e5013a02dd07ac35140348db7707047a640f7ee0f4134bdb22079376500cbc81da0a37ecd6039873d8034d667d1108bdaa069d579112b7493a1012b899025e906b0d28b2760d49ccfd072ae634074cf05c0ac84b2f05a91f5d008dea0c126de0d20cf131ff1371548c00f147570148514100073d4d034cf5a711c8e34104003203009b3a8e05ade99e0716d24d041e9058032ed69f080450e1084e2432117ce29901c532c611662d96040750cb117015d80de6124e0ac7184f1116d59c0e2fb1d207fe64830667b16200fa8a0b0fd0e62d06b90cf012017a3404f1ba9f0e61e8fd0e72241804b8399405484f600ce5011406fb209b0c39c8a2103ef5c905d4ecc70b3cc3be 234091830 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg224_2_27 : go 6291456 169869536 234091830 = 140253834 :=
  verified 192 15 169869536 234091830 0x85c1a8a0f50259f09fabd56085403bc095d6ca005436a620f9c572e11c80c860395cdae088c3e7d097f9b450bd1d8f90b4df256039095a6048438d306639b28099afbbd0268b919105149250e34296d0ab816c1083d83c30c2a23e007a898d7109960520e0071f90c151acd13bb3bcb0ad9d48c039f4d520527356f118736c905f7cfe505cbb5e10ab7008b0484c21400682f4f080348820e49f50407d0a38f0a0669d90076403e0c3f7ff00988264f042e10cf06f24367022152a90c0612f708f7a3680a3d2232009a67910946bfe6100979c60bfb03e503c67a2507d1900d06fa8bd40a30722f14b68c6609a1b195144f5c5011d4536808e1ea480311b0591230edab002e4b8813649b900e94cfbb0c2d4cde01f2a9bf116096b70dba49ff01abbe5d06c30804036bc142128eb1fe0fc37bd312ec778001848308128381680cec65fc096fc3f3084a1eda073061270badedad0e17effb137523ed103f63b40ce6f2f80f91c62d114037f701ef06be095c9d530fde1c7a01c6546a104e781100f2844300b8f09311fbbba3099e11840cd33d8400dcebc50e25682413ae1e690e248b0e12a2986d04887af71445e73e1154b24a07e077bc0514dcd2031331ec00e9cd14015ace12003edbbd0094d352066b64ca0ec35ab50a1d36ba00e514da13a3964a02d5a3000900675f0a454a6a08577eee133617750363080a04b392f50cb92db607a10aca000b6c740fda59bb141441b500105e1a0452f3000b83d703076dfa3e0a48178104d6fdf1051f48ad0b11737c0367255c101ca385008ec48a099649e80646dd660fdad70f0fee7f8e0d19f1830d0430d903b8603d039e049901fe73f51395debd05a5497e0428ada101d2aa2001364e0b138707130beb15c0115ea0d70a92f46f1205e0670f602d070fe3d52e01ab4673111992ae0e08c02d00db6ba50e74a53207723d581202945b0206d8dd0fd896f50a4384300f351ccd08e9cfdf0514d4a40f1d3ebf0a548b3b1359cb500ecbe3220d18727d0aaee33d091e355809a01c04048dc6b001df32760d2e7ccc11018e80049d64d412bf24ec0df3f536 140253834 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg224_2_28 : go 6291456 176160992 140253834 = 269798153 :=
  verified 192 15 176160992 140253834 0x1014cb090f00668f011aeb911067beb408cc94cc149442eb0b8fb7e3138ea6ba0996ca1d0a78e54f06185df504349b45147b31cc015066a611d8050f08827fb9128a5b390be6bea115a0c05d034a3ca9156e244d135a570e04f1858505d3f64006fa1f4a06107cab03535d3d11a6868d098120d613e5accb023aab970383c2a40459e4f70358dd64131875cf0d29504e0e93745b0c7acea60565b6c8142c6529085449ec1178bb0702e2a3ae041fe06907db556a12889c7103f5156c0474c98e0b26e18d13f332d611c8ff380c2f3da20160f4f70fa5bc3904807172134ef8e71044410b14c9723c0e5e15d009685eb602f0c13a0a7554790065f45a130b0908023ee7d403edbc9e11c4efb804f8d9d1119a76e914554be00ffcf11c03eaca210241bac206fbad0109897a1201c74750066fed86133eb52803480f101432d14e0089f2cc08ef26830313dcb209c1e0600a50636e0a130d900bbc954d02805f9b09aabd87124685d5047df0e5008072cb0c0f88b60f94782d1456e07c068b9e820127e5cd0d01f6de0d231fd10d72c9aa086fb21e046b7b710ef75d3b0261fd37103ede04054ba17a0da2d5b91550f8f8016eb8631262e3850c4f2bd602a5ef7b0d380d680d4f21bf0a02108713493bb20a8e490c0fa330e91048ccac00f130d70d8640c70c117b0313089eab08a47e030d4ea5840e0d9ee0065d33490606e3600354f1000c1bebd213ced7d011d4b5f8121600680c0569a20910778a06e8f896076482f815271bd70d80ccae01e2fbba0b688737018f421207a2e1c6151ebd4a0592c986095b42390aeb996010384d1a01629dbf006914e40def3e860119a25e0d08525c0f0d203402c4c6f3031dcfa90223094203c1422106da2ee1149b22ab053784a406bae2a80d1eab01101f2fea01913126083fce0f112eef530d1328700c8770550aab581d0828b32f11507cac0a5655a30b1972da00f224ec12087bd105781e5c12aec30405f1077b05eb58ff104763f90e69a44a0d79556206d39b8709d610e90e27c4bd05f0ca9009ead1ae0f8bd8fc020bff5d088c29050c6e7f2d085c1a8a 269798153 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg224_2_29 : go 6291456 182452448 269798153 = 166974790 :=
  verified 192 15 182452448 269798153 0x9f3d546134b3bb503f3763e10fd2a03133922bd019b72090c27ef9a160b6bf8103c6e1207b2fc5f0522426b04ac43dc04fc56e5095525e614af26570ddf90d2077aad7604f8cd1b15b4085b151b75650561995e11412119143913a115d399301485158b050b2ab5026cddd4047f8d6d009b2c2c00e42da00bf4698d0b82bc7e0f4b3ace0319837b055349b30ec6ff770835cf86009e4c930f294a3612b1ca4e0cc2486a065da6f00e4973740270db220399105112235a7c1272839f1588a2ed017e729e0689a0870d18b3d115338ca3079fe3730c4f417007b9f35012b2b5fd0191d808036e53e00c68380d0d517cb105bf1d14155ff8e20f8c59a00460b9500cd4ebfe012ac93d002349050aec09af0f9c57e106eded3005ccc9b309b5100500bb7e690519fc1d0a2b5a920fc8b39a07fb2204016900530025028c10f5f988066ddb3b050338320a0aa5110146908b0786347e161caf10158b9bc8094cd2160909fa7913614fe407fbbcdc1187185306d7b42813bc4ab5089cb9cf0d6b113e0beca273001af5050f42e6c60df0dc0007fbf454099455ca0746df3c11630b5e089c4387124ed65214f26bfb030b77e813ea4e3513d19b94044dece50d6affd50659852e157870520b9e1edc086f92ca003a232f114d7f9b06eb56e705f5dfb40288824e06fa70570549f0d00a844d9601ea431a1572e6ae143b322f00b5e52905622db609f28b460ddbe91a08699dbe107beb95088603970ddb1bb60e8d3fee1012bef602c341590264f97310f1f2d2020dfabe054d8ccf0e9bd00607c4669b11f1d5a10558624d157b2a5b045f39650feebb4609442bfc0ddbddf105b27af50730bc29121d5bba0ae9cbcd086d7a7002ffe901035427100dad635007bbfe390cbbc3c6060c6fc500c9f6170ec1e1b00f93a75704ac1b1514e3776803112b8a05a095ee0ab9ed0c112256d60956480b0537b4650b670baf0051bf9d1113520d14f634d511a0e10f1414bd4500732f660ebfb3be11b9e63809d2be40112e6283009eb8960ca36db80275326004b17d2213b25c0a0db2627b100559410c95936b1014cb09 166974790 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg224_2_30 : go 6291456 188743904 166974790 = 375773433 :=
  verified 192 15 188743904 166974790 0x1665d8f9129df22211e18fc611e6c1d400c9db5906e9996d0ff483f101faec9503656c6a06a39eda05bb7a0708c584c30d8f282304cb6e09138b01fa0102cb5403a402bb05bb00e70861b76e15de91e716291fe30774a714038f9c8215ff8851132911370261cee40ea49d660cd356c8108f0d3d12ae2c7d1080de6d051ef93814adb35c1621ba3b169244aa11267f1a06d554b303bbe0a504499f9b08837c0903383dbd137ef1fe068bbc021364c7aa0b49621d06ef71931534e58a0242e51e0e0d296d13f42d3303e116a305a040dd0ca3124614e2255c08b639e113cbc81c13fd86820bbaa5570cda2dbd04d8caf208b075270d740c9108c43cac002170960b9b8b110a56c3f4013721b402c77ad510e6bf1315d6983215ca97d41287923112dee2da158fc9630680f06a14038fa8091435e90999eb96009153080eeda67a013b43d90897915e13d64c5808885d980e01cd620a02eeb51496f80f14309053145d141c069d018d0ba032c50c8f9bb8065558950a9a58540b5d64a50587c5df10600a720f486fd81341f80a10b27d1709de61cf08c655fb076ca1e60b536a04136bb3350778ea1902c756a80aa4f26b1060656813171e4a10e41406113ee253097bd37110d025ce0d9478bf03aa65df053656100adf2f3712d5bb4f0394b162072d3d4d07d32fc408eddda5167f634010cf01ca0b936527070b46430c501ced0bad8287101259030fb70463022343d80ad1b2ec097c1f1408824246034e861b0fddddce0e8a37450c38f885138ef75609ef8f890a0627d706d9138e119b65db16a935e408d20bba09d77af00615b8870c508b730190483d0f984e3f0ffd84140d67f36f0e650c5e1145f4630471208011a5250d0f49122611ee65f90ad5d79d026d3fec103bab051393ff7b0898f986069825610ec361b205d4765c022ebe8313b536d31007c6c30b1bb768001842b404a269e800a33fc70b77a5b511bf17d71599b31313d9a7db1491bb0f0a2014ed01aae44e0d596a6716785cd003fd4d400647651004baca180370b4f80f917b7602524058148c5cc60c3724481334fc6609f3d546 375773433 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg224_2_31 : go 6291456 195035360 375773433 = 170983226 :=
  verified 192 15 195035360 375773433 0xa30ff3a051b5d72161085ca0554162f08de99ec0acd2ea411146c3d03e70e45118d1db5178da34b1269c25401f7a9b3087624850789c0af14564aa7152fa7c307f52340067bbe8d08617a0115936d67026a86df1720464b16dd52a108567a081159c5c907e496a202a7312e141a04a511e709ea0ea6a59b02f3c9f4079fb7100d2205400ddbf7d70ee7af23100dbc1f075069a809930a41094c3c500e571fb70235b7580c76d5f5041a25270c2cb6d2072238c402e98eaa0ce8a87f1643a758168350090cc4f7f40967e7eb133353ba050a4e840423c2590213aa45105ba55600c1b7dc15b188bb17737cb605b22f230395e7ab084511ea0ba06dab15f1618712ef0437135e223a036204d50b3ddd4905d364b70d6b46650301982905739416171fcf040da6f7bb00e6988d0597a4280465f3160dda147f027d6712127716750a1ecf2006d4224b101812ca11a2737715c042520b28cb5112cb2c521761ad7d125a851c0fe785cd1048adf60d3472790ebcdce61276a32c125c314e103938570b25679404d3041a15d9b9940350afdc0467416e12daa1370fae82d204953c711635a9120c70bc6a1300dddf11d51cbd1288d10d01fe573510024c5203af997e0fb67fab03a9e5040a736c0804aa83911321fdf912bebae9049814d61609308602a7f6840d8ee3421117a09f0152630b15a2eb900463b725041111360a86cdf0081c76aa0a330ab80c3312ee16a32c14013ec02716537b4d0fb20c8c053b60020314715c06af87ca0a92f1bb1532e9ec050f2eb30be8762b16150cbc04475d5f03f651a90048fdc40f5f66b90f9a50ed05d7e10f09b3a1fe08164f490107a08c0f4a200c0231c3c91736718207ddd0ef13c1dce90b37aa4d075ec0be0fc26e0c05299fbb0315f718070b035412525a0209ec640c06456b5b047c150a0f3155ac02864d27170f1130130782350977648b113f949b072bca680859dc9e0f0ef4e30aac7c0b0f10111705159f330aed88eb155252b30f3f816f0c4a859800b12610142adfaf034bdba1062d33090be1d21b1025c81110ed79280569a345064714261665d8f9 170983226 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg224_2_32 : go 6291456 201326816 170983226 = 205779189 :=
  verified 192 15 201326816 170983226 0xc43f0f50af8724d09fa651f1556d9d3127d2739017f07d10de686560410e88c137defd001bed4d111d002c710fb27570bbc3e86077a7198122b00010c90abe40131adea076cdb490acc6171086991bd018dd1c618a877940a16cd0800bbeb0f02931e2d128c762616678df204bb891108e7939505c457760b43e1d211a8f9420046a6440b89e90c0279b99f1082e107082bd27c08b7044101452f13035bed691042abda00884b1f14fe2e460f3a0a2e084972f1051ffb0c072f1d9810615639053d309a046ecbac1791c38018244fdd04297cf40ad42e440497d1b51154682b008e43051147192b15f44eab086483f80f67f12602be9c9e13f6586f0c783694161dc2291517e2e505d800a003e376c004d8599c0fcac4190a305cc7093bfb4d0ae8f047024788fe0bf815d60677b1391843416b0318c8fa0b25ff4c06f1e20a12cd6e8102304a6d122550f4063fc61a05e1e51d0dd021a50c98d36e009009130e464a7705a86199005e451214d6ca9207e1b8bd04718986173d60730aee1a1613ebdbb20f1503381756957f0922a5d40a33437f0c3d219610fc17810269991c01d8752403d361a30d0727890e9a761e06416d2415163d3903293b6d020c207107afe11f0a421df50ff913d1042a4fad04975cb70ec4781c090d8ca0121cddf70f0b79fe0ce5ce96085655880fa3267b14087c2d0040f68c0d4caa0904871a460eeeb1320ab71dd610c8463506fa14bd04da325d167749730d37389b16e44304079260140921fb010871f5df00f2f1fe0432864d0f1d7dbc133c7db90ed12d3b11828ed0138e1393103ab74b11a5469f0927dffc0457db880098bcb3064136b409899f9e1710efa116a74f3f04e7f45f010a29540eceb28810e3e7dd058cd2fd0851bf3d04d0c8d60f5f3eba022de8780f4549d8022988f313b274420156421c00e60f5c0dc016f31765ce3216ebf73a00caf1b70c8daa53083cdcd105dab48b083d33830bda77ea02e0db110ecd1730123c21ff0ad621a905b69ea906d335091084db610883162604f789d50fb1dae205ff917613fedc1b0fb6ad6f13b4ed820a30ff3a 205779189 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg224_2_33 : go 6291456 207618272 205779189 = 133148947 :=
  verified 192 15 207618272 205779189 0x7efb11318820ab50c0e5414026883ab0be8d2f704c2f0f410a1825817dace9e0775e306013a06790c887f1815ecd3b51718be6e152f1afd109b76ab04b54895181a3754111d5faa032020e2003a5427087f75960165158112cd1a6604c3f948070de6e60d79c3a618f2b567040893b911ddd0761239074116c0cdfb0dfc13c0049cf02b0becb6cf04af2f7816723cbb0735927b02d5493202b9959f03758d7b015865171888148a114a11ab0c76a75c12e7b0fa029086430a1ab68404672e47076ed58c0bd92a2b0cfcbd03032942e2174c6c5507e6e33914c9df40096f808f0722d2b216cbac8c17b94b0d0cf37c6811647364137faf610f3e874202e5bf510662e02f01984675090267bb0e94dca3133e475b04ddfb590ff8578816aadaed0268c609114d71891899456f1338b385093ebb5c08bc17b50a9362071815024c001a6073015dc10a06417e240f6d75bd025e68d804bdf939126966de1419354e18cfc78807dc8886150b7a190fe384251387efc8188b015b11235de11783fc0908f1ede4092358e50fc3025d0e13837009041ac1181f24dc097c88b305ebbd430bec8b21183ffb700afed2e10dd5d776125275e0070f5aa108aa8f50164a902a1198a67216924c100586f284112f0da91222c1060d8593cb178bd87914e35e44042c008a070ee07d1889ef01102849ec0cf6eb4b15798cb200210a9c0d85e90104d0b5bf15f12a2e135c0d600025a158074b18e913cc144d119135190c65c2870e3374d8127708a30b761f7d13a41fe7174f0f181179bb580ad4d9c30b765a12132c4133069d449304fb26a00190fb17131e221b095a254f0a95506e000eea680d6d2ba2048742dc00b65f1a12faa8bd0dd9394105cea0db12130309018f32560270ebd31476d889012d784b0fd5cfee08249e19156bb3fd15c6105117b1d8a00de71a0f09c1167f07fc153d055e154c0b4e1f9b11f8e45709659660065e27500fb8bb6c0fbeef4f0fc040610d638b3713f6ee4a18b9868f05fdcb810e625da90a8c0baa16f1458403fcccab06cc20fa0e14890a0dd206f30987f074183bc0180c43f0f5 133148947 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg224_2_34 : go 6291456 213909728 133148947 = 185972251 :=
  verified 192 15 213909728 133148947 0xb15b61b05d7e48617eb023c08987fef03a84e850d27ce0f153500140ae23dae0254ce870140044c0e554e630fe9157d134e3fe20a76ef5302dd36e11541250e047bbf9e1875923307fc4ea5171872b502a21e880e3a4c4d0ce363100e5a86f518ad9d53168040680d017fa10df920ef02f6d07c191dddc90ce23f0e044ae27d0814defc1752d03e047e448c08e4aa0c1194b73d07521fc20873b7a60ef2d04b0b69dfd11369eb06120949c70487922109e617d2188906470084251205c4b3b30ddea3eb0ece33eb07fa70b502192bae099142b1069c625b1497cc2d135aac750225036a1992cbf916e45f6a10ce21420b85fc5312ddc572147c2556123c79d60b5c661a17524bd00f10cf5906971ec907b44be91100447201778873116ff522049eb6990d8dc5340004fd3c06cad87f1350320206538dcf00919f2d16e01049092d1ee20905f4c50312375209c0eb0a0aca0e4f06fd91f712eb3685040ea65d1781acc20c361bca1562f0c80f20f6f303a944d813b82c6112a871b519ace51b07fd784c0d72cefa126ea9960f96a6e60243125f083654da03f736bc0012106b0f2f115401a8cd140ee7919315b1e22200144a7c02d0ea2102ec2d0d0dd98e650f2290b810b0df9b1129298800340a0715ccfc9e117f56420bae951b0a98567504e63587016f20210e08356000017b7b021e8ace1247188309826fd80c0ba64b193a5a9b05d76e10136e1b79112e34fe05458afa13cb49d20baabf0d06d6e7460641e48c095b8d750a3287e200302a7b0dc9e9a318dc260201adedef1031a0b1025091cf069a6f040cc65221161f2c810f251bbe0c6c53c7021e30481915d9320100445e0a56c40e17b44fa2169d2e89106f6d1408062f3a11b1340210b210e81525c988158cc9ed14ca83981224c500167ac8370ebd53a414efa6e0033882e80203d7ea179445fb04ea03be088512010376195c0b044d63087cf4ac152ffacd06d849151135715f181d6105113beb48187de1650acb6cea0ded97c805f135250d6e19720d1a8aab15c07ade113fb2db10bb4e9f1408a6fc0f21bbdd03f5619a07efb113 185972251 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg224_2_35 : go 6291456 220201184 185972251 = 263462432 :=
  verified 192 15 220201184 185972251 0xfb41e20168c0012194125530fa7e25619460ea411550cfa0e7d9d8b1ad4cb9d114fb41b0750e64b107e7b6907bfc4e209d3c7b2073d5b9802d76155047242480d2939f5170df34a03f193810e811da118bc84dd073a4f100514547510857f5f07fa94260e2d942d00813a660d8b29070e9037b2046c516914d95a94146e58c9176ff31601a60f420fd88e57110f87e400c4266b03afdde10f15e61714e2c78c0af632fa19ad32bf192d45690100295411877a9400fda5ce06c8936b109a4913179201710f71a74406320af216f9d63614f3e2880602f149130ac1cb18b24b630a9ebb1707102561037946ef11548da018829a9e0cc6a52216d6df9d0c9b73d915f2cbba063e301e13580bba0b38683f176b90fa18801fcf05cdb75d0634b1d504e8a7f71279da281a0095ad046a75a31458efde0fe21d2c1900d82a04fc38f5124ffc8d094408b719b49e97079396220cf7c51a110167af07d2f1a402809fab0bf0af85060fee631a0b0a1d098d4e4b146b6857196264f500eeba7e0dd618ce0b4719d8177bd3c00056846510c078fa16adee6c09da4f3806d5eb160a76a9f30e30dc9902d5796e00b730f1040114c413e345a809d65c9811485cc508e4d9bf1889771504f415b50b1539360ceb6c77094e1b7e0fa7cecf199f04a90e4c450a058c8436120a698b19aaa90b0c4bdc881827b7831661f85601a5a73b18f8553d0f07b08702031ece193ad82914ec0a3a0d3bf6df134546a508813aa619efed581a73398c12a2455e033eab4e0edf843f1342e8ea0b8f8693100fda8a062e37e80c2197481300e1420a6ea5db070a7fa6114f896d005ddeac1664b3820b7add9a06f05490060cffc915a506b114dfc78b0360bba5182b55130a21a1670a8cddc80c75729d08027cba055c94cd111160ce1001d51e07af36d80e215be40c1e0d800a2a8e3e1745af7e01b2ff85175d977a057658c20b797bab0e630d1e161bb901162ed1041742524403e144ce0c76a247147343c41365e651009b73ba08269b4d07a53cd316be08db04ba801a0b542e5a158fa92212cc592716f14c40114aba000b15b61b 263462432 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg224_2_36 : go 6291456 226492640 263462432 = 240101632 :=
  verified 192 15 226492640 263462432 0xe4fa9001981448e080fbb0802f1cd941064337e1451f92e10cac66309e1ba790b31881116e5ca150c80e7c815abd73d15da84e9171cbc7c0a06955c1118fd5f006353a6017f2d111b904264029698f513ffe2550e187cc20942d39f0ddf2283104def431a743f28088dad1008b982be00b022240a8732d50a4ad666142eddab0aa7e8d7105ae91b171bf3ab178f55a204af87061a99099517f7067103c7fddc0be717be1224b6240f05871a02d174c010955d4f04fc979b17df60100a91426d12ba19f1094a499b015de35d072adb9c0badd7e808136bf413e323ac0cc929ac00399789054ec3bf15d84b521b599e1b177ecc6f08da2e830fbeed39141479901214acc9134514820566b6410ba02048037eb1030ffc723801a1e0d60ef156090a3c83720df7dbfd0579e1890d95a6a91061dd5114aaff810ec4482c06103ac816c2344e0f736397003d674712ba0b53097f899d1304e76714fba0d20e3958640e7a19970e4339f719d081b104a7417c0915a3a112ba0c1b175bb1b8195dd2b40f472f0703b7cf581023aaaa17d757ac02f0555b0535d4e50d2816b30288138b072b6e050e2829ab0d1d50f21764cd6b085955160791409003a035ed0bcb764d095a508a0bb678f909d61b1a19eb033c1aa98e8006b92f451ab4230e07fc6acb01e7f961007b0583147e66a01759133716c05a5e02070f561622056f01771c9b0049aaa409ffc69803715c1e12a1694b04a83b3914a4bd880d33348c05fd9e830ff4d51502e9cbb411722e960a9adf410e545413147826020ccbe953115b30ec0809803513c000e705c27b2402b223370a85ecc503d206010b866d8906fc4e0611157fe206da2ddc03a118440efa081318ed4a810eab423719056c4716c622f3155b32960ca6c59b01e3d2680fa72d930232f5c818ea67b6006a1cbb05c4061e0bb680c7118055ae029266ff077a8a270eecba5e15a174a00b1f604617f67ea51a18e1520d75baca12c7746917d83b5d1685be210f087553071090b20322f0480f80ab4919e956370b444d1b0171e7fd11b11e9a1123395017c39c710f6d38d90fb41e20 240101632 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg224_2_37 : go 6291456 232784096 240101632 = 209296633 :=
  verified 192 15 232784096 240101632 0xc799cf902ad69a404a66091154b1b9208c7d40d0c0db6a000c77a0119ddcdef1407a5fa03ff74000dd38072017ae65b149533c6147a9941112ae2a9140c44d11450a32501e58cc411238524189607ab071b79271c246c1e1797c8c8000695f00988bac60e3ac7dd185b087a194d17090ae8dc8f113620ea09662d320e2c27a1098a8ed80499cf4b1955a38c13e441aa11b1a4620a5f3ec715c4a62f190a0ca01bd5f07a12aa1f350a780279152bf9830e469aef0744cd740e67e0330097f2021b3c771a10cb7c99033bb3b30a56ef5318a0d53a05d6870f10327a760921cd8b14da89040e93fb3d1669deb40221c7ee1755d8b2087a1ece147e88f81226a7a110cc1bae1c026e5609ab5f341868b591059d5ef701e80b980d8feba21adb39aa13c0bdd30a724599141c6215058efdd9021c952b1a308b1700a0c8920ff14a55106a390e0bad996c02e1aa13079b984a1576276c0dc6097c17eb924c1462bea8024a7abd161d215b07e90bc20d78f2aa1a1e00880b968e5e134e685f0d054e4d16b87df912f02bb9172be81510e3018306231f0b0220cf4104860e4102d37f92108415f01ac53dbc06af008d114a12900b9996130f3596e91a4408271097da6910c4764017b604680e91081602dcbed00d707748181a018e15aba4b20d0d0d73030add8b0b2f1f420d96ff86093b610b0a3dc388127597790ba71a2d148eaa6716f14a5c1097234d05df498d06f2a1071645216c110fdd5a12eb09cd14537c750a20733019101ac2039704100cf35d741a2e4b5a0349781c0b1813330cd24f441a14092c0d55378401b2594b074ffee0022310c2141e69e60f440ef50ca7ef5a0760a08701c6a72814e4d2a51133da270d96c0720c5118c61a0060470550f76518758c4d09a48c1909f037640f2e839506b63b350faf099c04064574051d85810909015d026994e11bc04603178ebc500a06b6b30902d4d50f46f00a18f446e81579c616147105de0c4894f217382d111055b3240b67a5de057ba1f81a78de430a09468902248524138bdfd8070e116802b631ae0d689b75144851f20922ce200e4fa900 209296633 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg224_2_38 : go 6291456 239075552 209296633 = 19973525 :=
  verified 192 15 239075552 209296633 0x130c5950096a10e08a99c9b10cec74214f4b7d01bee370f1c3de4b20629ed4011590bfd0f19b532193d9efa06b235a51b7fdbec09659ec4131bb0a50d9b25111b927f220077d0511d1311a20a4eac7300e292a00882a2cf158617fc016132a50ac54b520241407e1b89ef021188524c0c8cd05603be40bb037185000a42090f01be09b50c07def10ec40e3c1939499e068aff9518ad96f60e6e2b20036f64531a2204b7012b5cba005d0dba0db77cb10def64990d6ef32d0aca02d60779bb3a1a78542a1296d9e2094768ea18e98236082369c7050068761683eade0c3b367b13c4334905291e0013aab1bd0b2a670a07c26f3e06ebcdce1a4176b309df70b01b4bffb1079b196509520b590c4de4e8050b841c1a9d1d3e04c3e0061213f769129a10261b41c1a210b3a0e8074bca570147eb891a5b41a1153197d502c2e8bc172dfe2d146b977008f178231c6fbe011b68b98e1ab767310f2903da0ca0b8ec14cbbf61040cb07a1c238aca1b47f9f912e8fba10bcd277e0ae7be6413653bea035c81c11b466572149b604312f1c52d0e2e48b10d80bd060fc41a00169e21890c4ce83d1650e9e3127e1615164a02e9050e6ee71928ea0508014ae3105b39f6059b5e100fbc7cd10183bd571134f0090657b7450bd258ba0976b69d1c0ea09a0466ba3a09476e02197e86271b4fdfdb0eaad0410234768e1c250b5110038b970b50b578195d5b51009f1a4f08a0489c063a345708951c20076fc1fa10b83c7b1aff34c60718c2dc00f9bbab07de7828080bbf8d080229a80590560e0ce4fd8f17b00b4f0d2f5abc125ca12e16509bf20d170ba30621cce10b39353b17c0c16011bac76914c31c5b1b0d2e850a8b0c4d0621ad021c41c17c0bc711c217e0dcbc1af41fb713d39d2b1220137703b263d60c1a8a0a1b7e2324009174ca10d26224154d9a71016152970a6831e20a2bb6d90dac0337133c291e1b2730a601bc715e1c63360a00b00695195a072318115d591537bd1d0e165f2907bfd3b01bacfd0f0003c0e3034de94f0e56fa3308aab2ea17b4c0ea0d3fe5b60922b5230cdefbed0c799cf9 19973525 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg224_2_39 : go 6291456 245367008 19973525 = 311891991 :=
  verified 192 15 245367008 19973525 0x129718171915fb2e0c28962b009f4e8c116d8736111e25c40715527d1d51d9630a34d79a07455ff8152693420b722a5616a354a5083fb69406e8cfed0d8b755e089bd1aa005e5809010710bf015fe2920f4e04c80e6c5721197f1f7701e7296405bfb2360dd32a4301355a8b154867931a28519514cb18a904f4d1b606b13b2b0c6e4a26018d791e182f87ce0ea845071126838c1a13c3b407dc36dc1a2f1daa100f005a0bbc4c2213a30be313187ae816e215700d90ab2401bf0ee91dabdf900de820d41a6773ee147446c0096d2d370c015ae60aa6508d08c422f209faa6b200b9a7ef1c7ef77d1baeee2208a7193a1bf9f12e0d73773008bd8aae04a688620bd0eabd0b1507b500f2020a1c87b5581029cb1b16cf619c1b43c4be09d2c7e413eaf14003c07bbb18a9657c0f2584f402ecda2e023f1c7515bf8fc5055824241acbb2df0689bf1315f375730ae2437c005d0af303e7eb5813bc38460d6f9d400b584520183ceb750fffd9ee0bfb421a123b214f1a5bdda712d828430f7b9ea5008c34780ebcf81b001cef990d2f6b050ab1dd53031999f80498721c0da7ab310ed09c5109dca9e60907dc03046306a30df172400a17c4a0067c12c9004d97f5156dc0e4043161df170ae61e171c6caa09f9b0be07022f1512affd6b18f93b780567d78405c697b5156efb3919076ac30a73d255095b8ae6085db2be14b21dc5134b3beb043d1ccb11de17a903d0dba10d15ac84011800d7089ace8f0c327b7e16c33cd31997730a1a7da21d03ea485d0a6f5ddb0393ed8a075fa488141ff20811c91b3f00e89cc116219fd11b5b89f507f272ec14d6d65c0f30d25e04f86ab710f2947d12537bcc04494ede103f74a317da965c02555ff5064d610112e74fa9127137450dc45a761ad927d40ec5a932027edda10d48bdff106df45e11fe4c730a3ecbb505cb149e059a729816d3d5980410539c16f9e9710d84d3940f89c5fc095a2a5e0455e7d808ffb054077ee3a409b134c804d1254200d823510c9c99a10e5be0e3041bdb06169ed2760c821fa51c1ce88106c7e68a08fa76f703ac41040130c595 311891991 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg224_2_40 : go 6291456 251658464 311891991 = 324861826 :=
  verified 192 15 251658464 311891991 0x135cff821acb8a7609fca42c13d789ba05802e02022f0ae30a404b1a16ea0fef074b68140288644e030bd9b6052ddf2e1e91f6ac1b6e3a911aeb8c61038e493d0aac35cf0e9b17b7104839560d72dcc60aad2e3b1d3a129f066aed750b76edaf1d52103108d6313c1bf315d617ea8d9c045883e60360d1e11421eec503346fb50bb40376142cb9c7072896121299f3b01aa6a4681aab88460c8862610d3c51e602b7242117c43fc2150b28a60854ecfc05d29dbb0a1cdf081d9172ab129bfe52021a255e157b501610a71f3618f29a0b01861aea1ab36a3102e7548000587e040ae5ed2c1611c1c81d2a15f20224a1390c8da60e1a6546a011458a0c0ba721991358baec1dbf586f1545d9a21201b26f10ad64440b281c19009554df1a4cd7130645c0a90ca5d81b051885f70074f70906403e7f021e22150b8b41c01ab7d1600b2527a40c22822119ce03fb1df428de059b180304255da911dceb1e0ae6eb900e58c7d001ce70d4192506ea092b9fc417d168e90bf2dea71d0e8a7810c51915066bd409073478900536c9d607b50aac0c5fc96319f9b4000848ec120b70aec70ec42ba30cfdd9fd0eeac07517c4203d163dc6810762ecf21351529811c0034608808a10007b9e2702d3c09c0a49658b12d24e400cd688ad1826a5ca034b13d800c55d671b6c8798041aae5b0111ca6703cbd5521c93872f08c911f10b6eaa3c12037c92110900571c5b55d6075453e9170846c1088a9dfc1d87a5481829396309b955110331fa040d9e651106e50926052057ff0a4e83c3136e35de17d862be08f7c3010a486b5803a511f70a40c1cf0c45498606b788c616d743a2181875f014b7ecc40328c04b00c122d8183c883d185363ca0e206ac601c9b42504788d78015841cb111c319c166bdf0a14ec11c2093a203a0bc4e1a7029c103d0462722d165a9b7e1dc92f6d0d31f90807c16d6e0fe4881b0cd8910c0a8bbdd1026eb9fc03d12c3c0241049f0b319a671dd73030120d296e11d4beb81561681a0ff01cb603c2640709313b9905fa5a7b0e0fc8921ba7931c02ed70f10403723c10c85e0e12971817 324861826 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg224_2_41 : go 6291456 257949920 324861826 = 165763996 :=
  verified 192 15 257949920 324861826 0x9e15b9c195bd81714e1f211156baab019cedaf4001dbb42157c950c1ddbfd040f8cbed4045b95820e40f70d0f0c2e2a12368d531e9043561ed8b0c312290e300f3fee500901bbbd10afcdff080ec6f415df450615ab91611f5fdb420c6d5fb2104624bc10b8c7e10da521a9021d54f81945da750a3555a11f1230df07754f860c7413c8093ae7ff060b3a63112db7f50db9e4a3190262c20be3b51a03ca6c6f1cd3cfe4010ae2cb15093014142ef38e0f29ad8615d45b551265da041d51dad50453d8c1161e88100acb9d85072ea8910ac2005d031adc9f1aee2f4612abf3100ff6d7cd1f222f021a073f960bf8b65115c005f60716026e01d1ead001f31e51145ab819022297cc1a408ac50ca3ebb70e945e1e0f3846001cd7537a04ec86a11a91a5840f0237df0a80ea85184bab65181f1d9d03c41c531b311f201f0121c212e80147189fdd4e16a658091ce88b030484573c110265d10afd65571d047bd3053f23bd1d848b6d11be96f20334417e1a7a4c9e17db54e41bcf62e3043741470e40c81815c6460b063dfb840dfec8651601329f0d0365630b2b1bdb1a3c2b78108b96a613e7efaa09fcdaac097b79c902e2f9850343a39d16b121e01a988c1f190a146810cff5450aa0bfce056cafcf160000201233c42f17a7ebe101009ba60fbc712605f58de01473e66d15fd2120072d0a6b128c24200e85b2630fb87e201078188317c2e44b1a9554e71093a8b8192eb64f19b89e310a5f43bc039d8e2a0cf834e5093b84c710a2785c0485c3e91dc41d4102585bd6110ac14400e21a6814120d0d0e1a90d3104ddffd01de7ed300a0bb2c0ad4f2971b27882e1944bcd116c007c014c33483008330fa03e4c658078784a41b3220b207a7925500d300d21d02f14e05ffc610002d44451e0d89241276928308870a710a851e960191b05f12b7b69c1ebeb3f303423814086a21f219dec4fd130cc77c1e3d841c02351c4b09940f9615a9b3540c20eea00ea48d11056b8ec80e235a33067c5b28018711e30643e7fd0b48ef110a248e871d56667c093329ed190aaf25007a5b6701054c24135cff82 165763996 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg224_2_42 : go 6291456 264241376 165763996 = 228196677 :=
  verified 192 15 264241376 165763996 0xd9a01450765740617baf25907ea5c0615f9bdc615a97e0a005edfd801e027f810a17dc309e6bf040bb7aed7012d97da159f3c2000585f370e12b81016d002b615d11a961351d03001685e1a0491a5040dcc14d90ae4f9af153c69c514371a281ce6923f0ceef49a102a084d0ca9121e11d2a2e41f3cf8950b03cdd21123101b0571543e03984e121d96315504410cfe18c6028f113ff83b01c214df1519ebb81bec94f8081012901729c9551ddbbf1609c13299038973080e0272c41fa4f28c15e74f4d1baddef0053f5e9812a6db671f2b3cf101f016fc08695d9e0470e4ae142f95da092d5215127170e4057d6e7d0f492ea90b8349731a8bacfb0ffa9805012c8abb144accb81a51285a1cedd9ec11aee0c01892432e1d707c500cf7bf461bef60ae1444661316cfec64198ef1ec0b3bce6d1a39f4480a6a0db71c91780a1e558d670860cea806e1b7120a9c3aea15936fe41e71e4eb0763e3081ca6fc5f030b1edb004ff66007810fe91431e39914d05eae135a484d0920369a1118ef8b151dbcbe00579f7e1118f2791c26528616e5a32d01accb480b2fd6f30e059b201e2035161ec921560526519004bd06ae0001240909a5b7e01cbe41fa0b99f4a90df01bf218ebe91117788f7b0ae63c79023ae7841236ad0b11f02c0f1c10c661007be8340d7d6646012bfb9b0139553c1115f4e800834f341048ba3e1f902e111058d3bb012687460c70873f1143b19e1be7602e041c40690a98aca11687b08b1a6f7162121798cd1dfc2a4f10981c2e0a318ce40301a6ab131f1f6001110c871db37db508a0e99e1beea20203803feb1e68d3e00a6be51110d8a6101aa3999918e4867705e69df10a1e588500e4409f0020880c1ef6e907188007b41671cce5189ea75d19e9d15513da4f1304b9b7d113491e620e3772eb140376bc1a261e860bfc622c1bace98e0d79da1602a94b03013233f01af304f819dc50450925851817e6e98316ce6a381c248f5e1be268fa09e09b7508f154541df77fde1d2028591ed505ad1adfe5f311a49793185d74601f2a6b96180dad2712b869fc06f28a1309e15b9c 228196677 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg224_2_43 : go 6291456 270532832 228196677 = 109674051 :=
  verified 192 15 270532832 228196677 0x6897e43032f24d11d470d7b049ab2870cd7eb0b03a38b27199411a31e99f6c90b592ca90589f331152d09a8162699ad0abd63e71b47cf1b1b27c6b7093df835062e17381d20ab200d5b987d00e06a8200060b190b05238014ded1180cb959a11d318e470d7e1a510e895a66086d6e3c1433377d0b68e962065625bc10a5317720d6c21a1cb2238a1cb1e1151eb80f4e024632fe0533a0a707bd8f440d027204073367d62043f66d0aecea42118447bf04a2aa5109982b3f18bf591c20835d1b15ab473602e6e3dd0063e97013a7e4c31d611a531bd00a17011e9f1b1c6980720a73192318a4e09003bb237c15e714430f4fe6420d3bfedc03b4845405c6395e206ee8c01b07b5520576a7471f186c71203408570e8f44d61a3d06ba14a75847176e488f0f70d3b401e431c601fbfa300b63aa471a3ecaf804b41abf0128d0a40ad8ccea190c9c2d1c46a144098297ef0af866861871e87a05fbee6e066ab66514bc49431d540fb8067007801c09bbb616bf86fa1fade0ed0fa0898f02b7976e17059f12028827641f5cebc80c3a51a919de59930b83078a1cb8838f0e9a06650796b0e30782ad0a0e095e840d77303715bd8afc16365932026e0ab50e107f8a1d2ed2a41227559f0d3b0bd410e29b8e20117d7d15b1e8611a642b3b0ddd0fbd03ae8cb60fb63812057028ec07b3c007166fc22713a996de0ac426d218d536f00cab640b0b9891201d64538b0c178397003db7d8040e380b0be44cca0d634deb1e176c541b1af8041cd8fc7710796868143f3f530a5168310ec686cb13e009f80015ba04070a539c090958f00a97861b06c9b875077a45da0d27969613fb58801086be4813bbce4617f299bf08d44b0c1514dca50cada8910dbfe8400d4b85bf0fc23e2f0b744b4d1d40a02e0e56aba70372995705ac0c8a0c47d37e0b63b6a81bb2d32d06f7748308ca4a1c067872841de2b0521d2875590ede8e30164092e60390676f10c3eaa818f84dfa118aa57105b14b130573829b15a2a7df166df4621360f6721e4eea8c0c18a2aa029997b31714d40f17a87e340eefc60f1fa3dd9e0d9a0145 109674051 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg224_2_44 : go 6291456 276824288 109674051 = 500263709 :=
  verified 192 15 276824288 109674051 0x1dd16b1d1592da3f06131ddf0b34ca0b02eb1de613c76ef921231b251bf1d52706c7d31c210ea5d309486c39044386400b38112300a31e890212ae42038da29c135784ef218c3cab215d9f400e8e1f9b20f4b9f3069ba48f14cfdaca0002046e14d35c6d20d2c8c604ad7a43085ecf2c0aa13a1a1ec757741c0105b812b349ab117abae30916ce0b07fc2c251bb0946f0fdc71c72024064011059b4006d8a6ea17c2dca30fa46b1005211510207c258b142d6d560ccb443b00a9fd9816755e2e0e15b5561d68da2608ea9a0e20c1b81a143678341a4875be0a7cf40818edf3921fcc5a521322ceb4148e7d971d6948000d3901f30f0b77030673130f1622b635169f85230b71ea9f1c2b2675113ed89a2109faeb14fd46a3022798a60aa7cad500edf9dc03609f1c18ddc68e1ee7768001f99078151bb2d4188a7ce301859ee2106e546d1a716c7e13c94cb10126e443209e9ff8018453151ee084d20b42fe1e0dfcdd3505b70b791d76579e1bcd3fea07ac8c1407af7ad51c69a58e0d6378fc1d360f0f08d3d4400a7e68850680b75806c94e2a0b0daf9a14fdab520af2e5c71a2701c915989cd710cf65a71af76a0910a28b8e0bb3209a136775db0aed094201a947ea0eb74ebf09935372152c6e3006b633751d2258f0168f25de160a71fe100bcb630c72396f129bc2611b536a9a10907cf9188629de16242deb0d86f0ab0fb1402503f85fcf2051674a01e84ee802817ddd00f54ec913753c9e06abe6f513daa90718c95ade15bffb4e1af86faf0155c8271019678d0c65626b0390f02f1615fb4c1b97391b01bbec270c3613f319c8be5c1b1079e51570857112efbeaf14dbdedb1bad82de07e2d09e12e48ef5105004800467370300189c0c0e25f3b92081b767201102831de14c920528e8f00312dce71dcd5cb00cec93b31a5b5d9307aae0160ec3fdfa0c985de91a8ab77a1752fcdd1ae3d44908a81d5102f153120279e91511b5c3ad0967ab9012482f060d2c16530536058f15242832144cc11d1b6d744a04c171660c5df65f12fa64661cd7b3841439d8c9192bb56e178c042406897e43 500263709 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg224_2_45 : go 6291456 283115744 500263709 = 29122743 :=
  verified 192 15 283115744 500263709 0x1bc60b7123bf2bd14f951031254572a2031ad5f117fc98c206dbdcf09fefc8d1f85cb740ed9ac0a0855f3741c10214a1e8dbfde10d100fd1fbf664f12b5925b134c7b8b11eb4d0002613bf221c568c61a982b530cb313661f5840660bba417e05f13e2103a1391216164af2158ed5600cf1866b16b1a41107eb14c609eaea311eb9d19f078c29771bbb3a1916db46c0205863140014da850876f894163dc711110b192a1909727a024a7fc3049c2d060966fc5c07cf96ef224caeaa1a577ea720edda5517f573de0d24f15a15dc773b1c2e80980f6c9cf8125e8f73199d3b721de013c719160ba3011501f7205bd03312318b661b9f12a7100a289f103d3f20080560ed1cceea4113c4dc9b1e2b377b04a20b3b16af97e91b8ed86d1babef7d106b7a56113dd8b5039ebde91e2dd3930f652aa510e326dc12fb4c100f6910f60a17cff302fb4dd5066b744b0ba9818113d8e6e4023316b10f3092df09bcd9f70eeee9a6176f2b8f010c2133213d987a0a4f92fe0b8d6e2d033ba71509e00bad03df7ca318825b7b18462ba61d22a40419e42898139cbc65044159f91df65a462043288b0d4555640797ac77162ca04e21cf456001dfece214e8db0b1c169556035674e9030938f41a7a9763043ec6900039b8d90acc7d1a21ad302009a3d97b16352d4b1287a7101bcf467d2095bca0058038e91d1fdce209ab248b0f5097aa19a4063315806b691f710acb1ad7e3510fe227190ad1eb311de2e0c40fafb51c19c50b8503b4295d1a72fc5b1d023dbc1e674b7a0922d465059ace59179b42ec089c12b921a8f37f21bb86fe0e72a8cd106560db0bb369ea1de096101cee07931179d1850b4b5d09057f738d0b23fc61082991280df647151d3a5351200f27ed06d1185c11b0c14b0b448eb809563ded0e6474a616c7122c0bbd9da8002ea6f721c12d690e21f73913a84a4c1a71bf441ac724da0a176cb1104683e412c06f691dd6fd5c0518866a192a6f7801e8a923087037381ece63a207e2384e07bc2bd81682990607a4cd44079a4f56020d454e1cdf44651e12ab69198ccdfe106f59701dd16b1d 29122743 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg224_2_46 : go 6291456 289407200 29122743 = 443414275 :=
  verified 192 15 289407200 29122743 0x1a6df7030308f6cb1c021c140264f6ee17b1f73e1c583a1e0858700d1994d653166cdf5603d645190e573ec403de6f9d11dedce2042e951713d1fb3c0aa028ec1772df992310bed80aa444140c1032cf041477db06f2a6b1072078141ba39ba1228bbe0112b8a8850aad826801c3b8ed1382d3eb14ed09c9097395f818ee880a1a2c6fb304a34050214c8b7c2294f77516715f8e13aee8050498cfaf2187935b190d93e22155e96c0564aa771057818906dba3d7196474d4227d16420ae651eb159caafd07a144561756690d1bc648a6023decef0dd2a5a51bc31c980a34508d1d750aab0da3570f1ed6e8fa1479944016a690c8154174eb0760040f1ed1d79e1584e1f220857c341722d45415a476eb20b573a40ba057be00e3d10203e0c0de0ccae53320648e660b06a2382273e55c2248f7cf12614df80abbb8ee1e49f58b16d772bb15d2721d1d84214b015e2811081a685b0a9b05ab0357d21107add7ae1ed7385a09b50be10c6e2c0c153738ca0026d84622283a4b0780f5f7187995b90314253804115ee30670b0ac22986768177a263d13a3dddd0b3f34601d8c41dd0116678b206b5c0e05d35d580aabb5a219fdcf5e04518bf519f87cd210f499830758ab6e05a7b1a717aa41591a1733b30dc3922e14ef918f0804c00112c0739705288bda1d0558800b58951010f756ca1533e5d621f8a8e51a5327f10a89e58221d72f2810f018ae16359e8f02445fda1c37af2f1ff5ba9d14f0530311affdfb2011c00407c1124e0b2992b915311e2319adfa19111b3dd514b54be81361ebc21573eb7b1b107b011d9f7053099a167308a7696a0fa82132077db22316e1c3bc162292b018430f4b18513274183fbaa11a90e9660f6231e022478d821e8ff1ab158518970317d8c7143d94df125253080267d80e02c9dc081ce336dd112836001decc1290fb36f220c8378af1b598a4a154f7695009d2ddf0d8bca7607a99f9714711c7802fc06731ed6606116f9f773106d128b0b16d0f9129ece3801c04a5f0aa391220d996ad21746de45150e03590fb7775d1f15692413b8aa7e1ff4968701bc60b7 443414275 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg224_2_47 : go 6291456 295698656 443414275 = 166273205 :=
  verified 192 15 295698656 443414275 0x9e920b504a0141309a5631300fd4412059b031a13db9b491ac22ded1840c6600ece088b095e9d241b73a9ca0c32e19f17451c8a1ed0066704ad2ee10266de081a92b99f1bac4751138f0e6b1896fc5f165d987407d1a02906c0f19d0c0f89ec1ccedca71ea7fcb6206105180e1801ba1c6ac7d504f145180d7cbfcd083985770088ba7913d9e59d1164b8a1198191330ddeebd01eea16f90b32ddc3082bc5e80a70e94014558114069ef11d0abeac96129691b302cb6716127c2e550fa9b7d012384e720dc500cd1f7c411021b9544202d01b7b0acd0e6a06fcf72b20dc59d10f0c485711ff39070ee6339115143b6118bb39c017c214c3198272be1fb52c8f1a14fc02150d4f631a11a5750501181416c898db0ee1aefe14ad3349196b0b7806e9bdfc0281a6951c1bba01147ec5b5190867ef042e5a6506c4b8c2235b10a31fc8f5ed1ad73b4d0cbc54c508c50a3112b12e570b97d13601d844d01e0fc7ad227822611722cbf5231618a31203edea19082283152ce6030e05a57f01c1b6f00f24613c216a195a0c5fa3221c919594030781f20b07d1bb1191b15e100e6adc0801008e230f6c3f113702151d679d240e9a55c305faad2f126f052608b50f3f058f24a319081d3218deedb01d4140cd06c4fe7f16b6d05d1c2ab8cc1682fca81af495880f0527271281b0800df2c294033a2f7211fdc4bc163afdf90001ecbb16d88fe41331e3260a7d90381cfcc4240da727b61aacb4f708be8a850ae52b93160fdafe083e49941993fcb30419baa201413cad1297de0d0a9195e71ded90f506c9ef73174e2d211384a53001a617250466794c18ca1c5909a7cf680b736d1211efa10a21c6f87b1b05707918f183e612c1cd31035ca6c90391c2ad001da4900d33f3541242863f0ad8918916aa85620a3b86180817190519e6c6ba1a84aab61a2efbe20e886eaf09e6f6f00dc9ab8205bb09560242b46e005f0a230f274c90139972fe01d30e210047e9070aab0edd129acee504c090961520deed00a1d7c70497ae9116cf400a217e8e9f1a9be625221384c91717208d14ebd90c0d82e9731a6df703 166273205 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg224_2_48 : go 6291456 301990112 166273205 = 591110603 :=
  verified 192 15 301990112 166273205 0x233ba1cb087719e8103bf2851bf0c67111b1b53105945bc52224fe0416dda17e14afeae21f7f722318e2447117edd95d05afab1a07271f5f11b2745318a20c4a025d0402014758a91778916a0bd7266104066b390fe523421f00a212124b4b22102a01ed186d7833056cedf11aee4df909ae94e20fc63e1d1d1d878417577af3230e6a671b9ecdc009047be90c755770215e77be052c460624481de61a4739c70416b4e21dd2e1590e0cdcea004af6ca12ce28b81dec559e22f7952c1fa026ee06f415dc0f2042af180d5478165b4ce801d45d540dec52132085071a03f19b7e18c131bf1d8a449b2400c1f50348dcbe15d15cf1012d12dc118e8384225ab24718f99df5076ddebe19a86d6c090275d81cd5d5b015dac56a0f92d53a0cca274c0f495aad21ffc7080be029ad0f67d4d81e7a958504aa979506db4f1a03edc1ef029e33a62131d68d210b19e816f5dc5a0b18bbcd2417bcf823d85941073387c50ab2e82311f050b81d4900142304a61020225b55183b02890ff6d14f0ccd3037183b7e410e11d466238068ca1b5fbf610a42659e222154cd1e8cff501c52d86a0ac633d60028d3f8199bb38d15e96e581cb5355c1fa40a6f201963261380456f0a6ff96d11746c7f1aef7e3a20899b9e1f020b2b036418b41e00bae71411489a00ba2b41061dc36d12678832067c54cf1c3beb02156fe4741e1dc4e0048af5d00990db3e0d0397dd17afd59108a9cb84022e4e4505ee6a2f04bf1bee1af1ebd4127d7dcc14b3c08b10d849f022ba828a15ef7cc71457d3e3237af9ff0cc77a180994727a1618dc061e027e6e14c48c3b02df60ff0215887913c9603f04d264e0140ae6ca105b648819d4163016354d2f0aeff4021a6f389812ee141512d266d81dd044271e0902641bb38a62112d0a8e177f98701d6e55aa16a014d01ad28f0018c004b4052e5f681f662b481b2f1efc075097150f8650641a6102dc15ad359417bb12a50145752f1163665721217e2803d5dc481ad5fe882136f9a40a21633410f18d2805dd1c1f04cdd3fb0f920b660ed907c007b8c0fa1db2c6280cc65efe09e920b5 591110603 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg224_2_49 : go 6291456 308281568 591110603 = 551765882 :=
  verified 192 15 308281568 591110603 0x20e3477a18b1f6d3107bf3ec11d226fb07f212c10738bd61036f49ce0fa8727400fbe76f1cfc20a00d2d99b505e17c4902c430da1cd95fe40806471e1b737885183f1e6701af88961a4a5e93038e92fb0869b6c601830b2323d051b3006f302a2149096507309fba060741da06785c5904ad424820ac7ddc145006de157466c7121ea35b1443ee02047bc9fc1e4c52d60b7bdc940ef0dc88070996f70bf15c5c173d43820ceba1c1053923471be346811a2b9f8f10bae2b71a2064881feca607148fcbc80adf113f11b4d7ea1a318e57096d82cf1dfedc8f0c086431184c3c62204716c1225607ae193cd0a2017b7b54005263ab0ce3b9b917c9d11d0249e3fb0771a86304b171911f0430a113ca911f073befbc11607fa607d2e9a30807ef090701cb2f095f637803c4adcf00f44ccd22694b2319fb1cc612d5eb3d16dc21382299e8c60001a61802bfe05b22d117c11e57a3eb250cec6c000307f008af86ca18755a2d120638a413c8f4ee087726d50f21218f19d56ccc1e491790219c770521e181f813dfcae4133a931304a8567f230f2fad22de5ee41ccab7b22294eae207ccf96b19dd1c1c06b92b37070821cb18509d811832ec0523dea9f420761adc1db1f656102940080aec29cd24bd544e0b19324b2014929d0a5c493909f0f9e30c7e3d8414ea048018a137811e01392d010b9fed012b220a005b7ae31779b96822dbe3581480704f02d24cce15290c301961ae7c009ea586056df52d179671221046fb9b09b88f3a1a2f37221244ffe9039ca8b10e23744d18f92b8c046d9d490db12c9006622dfc23cc0daf21af1f91228629651caaa642173a7d9002219a6f151ee3fb13f5a6910e242e24165e6d7e1712a211178bdfb91d9f4b1b1197991a209917ff01bc14bc0df0eaa01160f25b099264bc1b1f100411a5c28e230ac92b0ab01ca0007a5445049cea5a21f33f571ff46bea0425e5fe043b122c2226ee9917f99d3f19ba66ee16dd23ba0a955c331b2ee7901455c8cb0a1375041d923a141aa8bb9811d67971192b493b235ef51a1ac4d77f05f224812241a005085f97fe233ba1cb 551765882 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg224_2_50 : go 6291456 314573024 551765882 = 541827592 :=
  verified 192 15 314573024 551765882 0x204ba2081f00ec660ea1f06d1beec5d807bf0156256266180c9f61a4055bbe610348dbbe14883d410619bc511a42fcec12877024139a76cc2465e4bf1b4e5d560432b4a91ef34edc11a2a11f0f2e601b18a31d60047a2b3514eceaf7177ce13417dadd461dfd3f690a51345419dabed11cbe32ca101597281f3e226020e70bc411ba30272168d7d6252b01b104bf79df1d5d2954161274771c18304802dc7b7115eb2e6913b1c9ca10cf04c9193b582e12d4605e06822c33110a90cd251dc8531ef8c7e40d418ec51c13fbd90ed37ad60beaba6f201345422359110604c7cad50ff572020df54f261746490c03acf4620df9e4dc0565c2451e27215419d502e12512d55c1b47f6841804e19c2186e36605648c9b1e396afb1b472467056393151eb1f46724c822c904d422c90d468c9f04763fbf07ee07fd0ef0e38e0a2e55821fee0269213e51d30538164020b23b0724c2db441723d9101adce5b310467a7c21731d7025ab974c17bd0f9d25a0d95c0dafef33061fe08b1d628d471a12fdd5071a24ff04dc240301bed53d0b22fa55115575ed0d4da7a10ed0cbd825995cf31898dc8d1edaaaa20c742bce1712b4fc076cbc80175e6dc918cfaa3117da16ba12b60853141cfd331715805a16e9b80f15733b3c0c7809b51a961b7b216675f1247b5ba515c9eff00af72e7a086819cf1850d9262377ceff1c8d52972406916d008483311847cda00b4ecc4123edae210dcd03da24bd2d2622c0eca61e13ed81141e74990c6d871413ad157613f92d4915d4955f211c922d0a3ce4e21b73559513393c2f1f3ff81a152856c6065924a2162df3c706915dc60147aa2d21721a40128a53b605cc9a7807352890152fa8e405a9f31715b891701212fd6b110d734a1b1e41d60e0596360f4c9a6216b5165c05a233910e737cfc12436be7204fbdd52076d1ec1761c6db1ffb9b9c14ba1a312091ee001762eea80f318d7a00b04c87173f00882436894819455f901411102a0d8e1dff089e2dda017b1347203255ff14107a340a6bfda70a4658f90c04dc160dba870e13ff18bd21d1c594101187c420e3477a 541827592 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg224_2_51 : go 6291456 320864480 541827592 = 647422527 :=
  verified 192 15 320864480 541827592 0x2696e23f02f62adc0eb356f604424652014e79970b4ce85110b116f1041302b40440fb690520cc25068364d700c0153909282979194448b81813976d187d1dbc1abeb864269587a11adb2e1c25a62fb8016cf4280567e72b160e2dcd14f11b22218eacfd24cfa6182065b23f0308939c022302cb05a1d71b05bca37707da8f101f9b467522c36be11e6c08a704dca3bd268876d71907965c1b2dcfa01c2506a609e1e7a2252282ae21eac107211d837b0340c0ad0b5396b223ad505915b8258e25243b9109e0c5100c6f2157215b8948203e35f213d3219b1b254780206dc6510e1a57cf0660fe251c659bff0dda274e1a5cf4f3053600c91e14fda3181047d61507f1a72196d6450b5fa6e90833a13621b99a180f3b743c208444c51bf5301026a24d220feaa7230b21154825403295036fb2e51d2af7730eed95430898d9af14937cd90f1eb44009113905232d4bc507b5a25d15d633631041b6d30c7102f4088467900e26daa018ec0a9a0ee20b5d06ccd0fb1b7b483823cb786f265ef9bd15d0d5bf09f9ae320f61a5f40ee80a55053392fa00bebef92419b23c12802ef725aac6660ea1268f17ebd8a71b76098519e12f5824a087c713c2e37f0e80249b035696550035f3c91be1cea71f06a22a13ca207e245e6e9923b185260592d61c1e4ea3f503ba64651fc5964104fd2db0073f663c0f360dc10ad9719b062b956b092d9eda09268ff01e97d78a08461ce51bd87f8105e0bc29053591d02183691112785064191f1bcc0b41bdf1149fb4a906c20599231dd24c1d21370c14fed9291094375807f147a52415aa811ae3f7e00efd6ded00aaeb13168ad0f2048314e01dcade0c054737ca171116c9187d6b6c13d0be3602e54eb00b08ae6c0c0e5a7f0a2bf03b08bbd03103b165041c4b06621f5370891aefbde218952b5815c6b350155ff0d505bd97e818567c3e1dd2bc240405b6b212fc667a25b8121c0d11061609937f9b016ff35f24d86271212d1e5220aac63b024b5df30f534b46247cccb105622e64083a656f160685ea047c98e4024407110de03c681711d7e0261e2498204ba208 647422527 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg224_2_52 : go 6291456 327155936 647422527 = 494359485 :=
  verified 192 15 327155936 647422527 0x1d7753bd10edc85e13d60056019b04570ae3f54611284ff42195fb800e5bd44b1986f05d1851af191f8e83771a7861ea243cfd2621ae051a12e9d56c1b459fb919e22c380e39f0f600be0f820b3fa6f9212f15580558353115a072111520284d23cf9a64096aa3c40c8e1ad421ad4f2007ef8304268e01f11eb548fe1f72a9ea0267dff923dda417151ba38622824bd6092d33d3086a44250cb363130c37cd4722a601d100a0743513846d83031e64360166cdc319fb6c480798ccfb1641f4670ced4e40252596e925769feb1bd7b8211e1962911f98fd32169269d7074202430e478a5111ca2479213cdc120ab0ebb01caad18a2765e776141c6321151ce9650098c659015a10b303c0bab124743789262aa75325a780b024e9c0371877242f0c344e9d2724803b103d48bb0d8f8b1d1d44f99623793e421cc1f4eb218e225f03dad4a307a49b941ec1c31c05afe45d1aafc6a60af12657206bc83c103e86891d006e2021460df9246dc7d40fc806081a4ef35f23e7e8f41900cf9d000a7b651efd41b91377cd7c066fa1f201e270d012d4254d0e84b2c721f3d58d21b726560d5243240f4e27760b5d563104f60f2e0c80423307735ded0ceec0d2238e1c1917621d631869f6c120c4b81c26a1288b0bedc43c0beb7c0709b0754901085e6202c62263201214ad20804ef00175700d21a80d0524abc7850fa763ff22f91e130daeb46f0a0ed3dc23bb72f11c259a1d180d03581c8a4671012ebd7310c37cd124f9d2d11851479b1a7bf1151236d54a17e415a902040fb112853c2d0c06a4a8183c4d3b089d72c2109d271904a3557c21377fca153e11de0bc50115155cde78242315a700499dd1250a37872464acae1221d0160685a0281aa90f4d239f907b173162e6082f8b410fddf2b2180eb0e609f42c4f0350ba3f1d2026660d3e7691104e693d0d9d1c40235265c916ebf4821e70fc431fcfa65e164ffcbb16b200dc22ae440018067540182dcc02066e45fb26bb742801adc4120d14eb7c0aa8170d1bb2cc2e14f7656a1be1ff86162270920e9d3fdb0aa037710565c1d6253c38942696e23f 494359485 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg224_2_53 : go 6291456 333447392 494359485 = 149234865 :=
  verified 192 15 333447392 494359485 0x8e524b11c68b2f11b2fdca71d0b433907fe2b6726351a120ae1d1d113031cda06a6996c1fb550290317b7311cfbda3f03265ec409676cf01078026c05e6d3b52076429d10637c3f099590fb078c89d01c8c35bd15a2393d02e929c41542564504dc2d581b617d0013789a4d099987031b45e53b0fb970072115ce3304b054f9234c396c07d453ba276929471aa53d121f8a714e0ac4f0a50561c3f6234e3dcd2022bf5b2813b39b1d6cacdf1eb309b01b7b38c524539a260c314fa6048e6d371a69875f1422c4a507f4bcf707b24a550c608a2f22cd0aba21ecc75f16e45bca10ad9e43125884df0aa37802185828e726a556181414f0ca055b3de922be88681ff77af20fd243220e73355b025bc0ef1f45d3ab14786e3f03f5f14f1b6a6ef02566be0a185577b71268a9e304a9836b17c1174a176d2af21870277625c0af74216c64b8122d16e0158557300dc8faa10207390f10d21f0b1a5591d71b7aeb5e1f55159f1f67e71921af7c491f4e416611dc6ed125e578c023bbef8a0981240023bda1181aaf565f17657d8f1d942c1c1e25052f10d7279d012ea95c053f8c6c1e7fc5d405aec24c0c7239b80a4d273307dae4fd14fc7df30ecab99e1d29ac531c9286900802bedc0bb933690e8bf81804c0bdc6213e6f5a09c220b508b0de502750eca4215a23de23a7624013bb7f6f1b6e7d45139d08c100bfc3740e1b7cd22190ecaa05d39bcd05ced4a32253cfb002ec2c83133d7b761b6e79030fdae2a00fde78a700f59009219f5efa0c39a7d9071e4d8921dc867316d7712506685866020296e510be226923a3b8180324449d02a7f541164c8c500bf022e01a82edf622d23921274524a71ac03b520067cb6b1a0931f817691a48098777800daad7df01c02b63162203e403551ba4221936e20ebe5791001832092572f69d2644052c079db38a0e9bfca20f38308e0fe43975238296a41cdb086b21022388175c76c2159141f50b90f2ac09a4768e27af6ffb14352dc61d9c14b220f18d40053654e11a908579241132e2160297b3208c55bb1678c3b92645b9301dcafea61308971e1d7753bd 149234865 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg224_2_54 : go 6291456 339738848 149234865 = 38150369 :=
  verified 192 15 339738848 149234865 0x24620e11413c2b60d8d5a612877dc981ca872f7211e0b121a1c94e909ec76f31b0385da24814be6049d32b30ae1ea8209be9ca40ba3dd3e2314d2a60fab0799271240ab1ce1958f012b733d0096faf41f3687a516ff76ad076e7ac6237587dd07fc6861184524c119cf5c1c1112d46c131024811259e9202709cc4f021da00026f46fc117b48bc22464ab770e60aa17215245d910eb489a078bd08c1aa74fa91ea5208202d45dbd1b349b380e5f85da18cffe3104460bfd20f132c80fc1e1b404096f501717abcf0b2142380b68fe80165b0f240b9a8d7027dd787f15a85f3e26f53d90185711ea130cc4ef0508c8821821ca060f7d316e1dc5263411d1c1b606521f970d8c5eae1c70e21c136446580e207c60278114c61f5366a712e5de250e9bd31f0a84f56a1f298b630a303147037d2ab623f7e1e1158b77c825331280066e7cdb02a9e1492120181022bb6ff31deafb441f2887fe0e671cc81886924d16c76b0f2357dbeb16d6177120b2067819bbb5e705a4126e0c50545c0daeff6b1898e9cd24f732d80cd7de2222d04cb911f07d9d1e8db6c11d0f086b0b48977a26f8fbf82321297e08fc7cfc015b7fd607dd652117a143320cddfe7f0b11d943203b926d1d16930414e6f56506524432204836c2095d76010f2d11f00a65bd2b030738670bb0d3dc0a7c309708641ed008bb329509538e3b10ff43ee1d67a87f033d0f461156568f06763b7226d536bc16f2720b00ef0c40190027120dbf9b2115a21a6016ccf2cb1117f0611d993e7b11ed25c70941a7ae2646f7360f32805315d157d1269b85e9114c0dda18f6bf442062c6460e66d7cd0ab44a8b0a2c19570928954c03b1384e1deb6cb516c728fb1afcfd3c20fdcf0a224c58ed07da3630032bef4000fe6d8b286cb87601616e1c15c8bcd4057591b90b0d23242846f9352009f7fe070933161b4e94b20314e1bd1e3e6bf5103e3e6d008f69db03ea71a127b270a2110b06872865b71d27e8ab54281c6fef0bb3a9a42694cbc91ed05c8421cc4f66068fa12d042c04c525feacc6193411b41503c55201f0723c20994ef908e524b1 38150369 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg224_2_55 : go 6291456 346030304 38150369 = 479633119 :=
  verified 192 15 346030304 38150369 0x1c969edf27ef0ec70f11b391134046b6070f07de28ac6b84007754a304f9df6008cd831f1d5f400d176bd79524139f6602c598d924e6b89b12946cdb109ea0fd0d147e78028ffdd20792e47a288da3991d022ef224223aa32890b1c10d209bd30bacb84013ed55b7240d8fca2759c370017ca43e008bef8d2495165c06ff1ce61be7c5150c44ba9807f2029517cd8872016696d222f400d704d37ab80df8c53c2078ea3627f43ecc28fcc388049b478b232e6cd1274eb01e019417b824fe49861c1aa5740d15f50c131a619128319f07044378cd0788258901f971df1cf518fb048195650d593ba104cd255408de3d710f4d77dc2666225202644b4f2765c85e18a3ffbc222108c717360bef01d73d59204612bb1e722d730d1cb0f805d346a50bf666de26df8a4f21c26ff81e48001801dcd49c0e8b89b6250d35390887034702d59429152f9d25260c62800737e27b220f0fb80a9e7b902877a74b14a008ea1d9d18461ec409ee200ff3cd28c21b5315e8c0b415e68eaf059e40d7156014ee0e316973261343f5215a828b09296d3f27240ea128e44c6f009fff5a15a3eb3b024a0c260be601af1ee8204a1124a8431a51e8b90cd1b6631805927f20dd19a42483af7e1360089e0b55789e11fca7fc1d279ec5147ae37c0ed10bfb167b5c6c226348191fd2d3e6049b4ac41259157e25c086211d61e12222c45fb10f0e5072140c76e32316dedc0604f7160bddf55006ed69a71b7edb560a4a51be110003410e3131fa04fd21ff242e488b1d828b3f1dcf1c3507e856df1179cddf1cfdec9c27dfa2af17dce0e50bb4ae2526f44b0213840d6f04e14ee7277985e005a21aaf0e8903840544aeaa287120021737f5a00fc1aa4611ef8d3106a4e55725444a3e1aca5df71dea39f817bf11e600a77acd1db1c2fc1bdc9b331af6e02a15fc55d823a5323026c41d70199fc73a2246bd8b1a8930d103d18d3f21096339051de4371648097416af6262020f5a3321a9b28e05b391712434d78d103a55e61843285719cf5581179322a70bcca79d2765a34b2634cab6159cf58c17ca274e07d77748024620e1 479633119 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg224_2_56 : go 6291456 352321760 479633119 = 52660634 :=
  verified 192 15 352321760 479633119 0x323899a19b7a517048ba7e52230f77f1859c72900d0944a0531692f08754ce10bba9aff279dfaa9140e9bce1f17095503e844671b1410b10fcdbaf31f5a82192a2351e007c76edb111e6f380ff90ffb04b14dd227e060610f8c559d1328124f20e694381bd32e452320244511cd5cc406f6518f0bab8db618393c2a2041dd5b11c7635d13094da30c282682174f3df51d9cf5e910ec95151694fb9b0a5dbecf1c3e38ec0d916a5114b046ea222e52d811d1d72425c0d0ea0a00f18110052f5a094cb40109aa3bd403caac2d1e7bd5a722d089a7168e81c6105e16fc0a4be7fa1747c3ee08daa0de19e805b818ec74c42661f9812653808f21570a14208b56dc27b63aa412ea4b3a074cf1b809ed266a2137d006173edbc2072c64f213cc86a70a69f40913580f0c1903349d06aad7ac0760c180289a7148147cc579023632d110215efb026de7e52209103105ed1cf725ced31a1e4595b01b99e5560a36eaa21c16ba7d1325619a1dd3bcf604dcd9e2268323fb0ae493361246b36627faaefc1cd9811f1113ea2f05319293043d7f271b5603fb15c3de5715777b48057de61d0e538385200aa40706865f7210d4b9ea2193314a1815010314546a5c21d01d8503e004500063466e093b80651800dc2d22eeaee0242e9bf211c6d8f31b10aed20c944d910a2f5eb629d3bd2b0c10631a23df4a05295e4dab289d0e810034ecc10df8ea4c2802a319291180bb0f4d760c1faa2ab11f2bf4950690ee0f280de82f1660d27e22b947a72721076d23e6f8da1c4b25cd1fa60d0f2901ba6f237a9c5004aae2b5160dce5829aa27ee1f06fc9d1fe9387f2007dcd31b6120d400fd4f52062bd566103fee9b130a76fa1574157101370ca0211485c70cbf5dd11571639607f7cbb326deec8605f053c41b334d9f271475561900db2d20cafe3915a2c76f2710455f14adc477235db80e164b898c18e2fc591959dc711cd462fe04a0c13d28dee2e5054da9941a4c38960764487f1ada0b1005b3c0301b16eb751cc448f7038a689419b2e91714d6f1480a1315c10f9f006626e08de51698d11d008d07fa1c969edf 52660634 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg224_2_57 : go 6291456 358613216 52660634 = 167206948 :=
  verified 192 15 358613216 52660634 0x9f760241ccb64140b305ba50ecaec3723472c94190bb20d0ddff54525eeb6e307d7ed7302d4becc2288daa114afa0e917f807a919f552a40ea88f8c1faf2fe7149caa2e18bbb38a1653172c2994b0021a262dc013b0672d01c2c97118039c990b8471a01d94122d0d27eb1e16c0dc6a054e6081110794cb1e5d60ff059aca000de3347e24a5fd7318bafec50c9f8c3702f6c772200e95a4240bfc8d0a9599762a609db6085b7ef00399e04b29eed90d2b3dfae227d01d021e7c866529cdbf8b07960c13048860dd026fd08022699fc60fecc1270b6e38db14b942060ab7d0a817b065e9105163e219e32a71068800980637016c1841125e0f6cca40265ca6cd263d4667043b76b20d30a0670647c7c626dfda311f3e67790721031e02e28b4e1216125818d071680e6d4cea0352300909aaacc80ce6ed1719434a212a27279a2b262af01446a46c19183b9012bf7be212782bc50c0e907928b9f06f023c2dce0aeae371124bae141d11c0f003d683d11f4d2fe108582f1508bbe5fe1fc6f93711e59bc600b1c0a2075792b2027aeb1b070d1eff1ed1652b256c5de92413adfc19a8c57d2058456202e508561bdad9f426cc5c5c077d08f21bae1ff724ecefd405763eb00d85cb7d288236dc01761a7603e9a9a724882e8323ef3f8a02629de50f3055b1227790d501da59d3203a77852436263f2af4606b257f843b087055ca1bfabc6a1d3642d022edab6622bb03380f7f91481b6492780938e56e2597670813cda5a92666b17f14b250ec198b59951024240f18513c78038a52171609e4f10ef645af065dd562082d488109bcca6b19037b4320dbad8026ce638318338f4f0e485dd1067af3ae222a8aba1171c48d0601c37122450f560b2d209a0cdef1ef1a2753e127cebe2917917ff517bbc4a108640bc826bb62b722a6346905a763172058ff640af64bbd25f70df01639871d01a9783d1362ebd51c68ab95143de2eb01f0c5df17f9caa811d42d8a239889a11488129213f57d281530f38821991e7f01f9f8d313832313239d0630043ff84818edfe6b066b816719e967e91854c32f0323899a 167206948 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg224_2_58 : go 6291456 364904672 167206948 = 608487611 :=
  verified 192 15 364904672 167206948 0x2444c8bb194161211cb93c712a6b66a423c64ce4251d70df0a31ff5224f4562e0f15c97a28924ba702f2ac3110e922f2071cce8a06843c6f2bbf565310ce952c00a6152515399be414b2bdb801d49f442b17ad9528b824dd1e70de6b093454c406e2bd3c0fc1336f04ce447c196353ab009c5bdc10e5385e0cd30e8524b9d833032b37880d8a8dc218d5905307a6bebb16d49fe21678ec8e12bc210a0c63a02e1859368f1373c0fb1a426d2b0290e3be0a43b099223098b12197cf09272864b7256192460b3c43171edd61c10caaa65f08b6e45629f46dba0c4829fd1ad7f2ae03b0602b0819affc2a343e821c117d3426444bb81b61f0891c3aef0928db7c1116268ba623da0fe8227a82b317c9634b1835b3b40b2deebf1dc5bdad1f7d4d05037885ba0d08e6cd09036ee916e5fc03168cee3514ec6f46186666bc0ffd452a0a43d12928fd33ee14a52f931d09d2a0152a5b5009e4315e165e20d60872fd8025d5319d12ce211802663d470865ae5b1d3632ea009869142740f4922361744114a5e0f81b592afd0672b1c811402cfe00b0e25b2984e799245647bc14ba8f4a0f4fc04a27c3b78d24bfd9171274353c28b0276d0808c85a279f8eec1b6b3650050a893210b478ad1ae803f00f0592e108f0a30007923b771027f16829ad6fc0026b29250f0e7ba91a8bc74f0e6a80571e8c31361cac04cf196fde06030d92c6296969c00febb9bd157c4c720afc0f9918b49d2602c2cea00b0a243e0f41c3d025bf0093127a45f41610f42315f46ddc05d0429c0d25fd8f1594ae761c2517751c1298e119ad0b0e027a894b1ec555f71bb5726e207fa866273756d70117077e20cc86470c3afe4e1be4774d1202a53408c8e5310c6bec6c08cd48e7011d384826a096cd08fe8c061af9de6221f84c95123de37219ee0bf728f06ec504a165e0065c3f602ae96428259ac9c215895069186834631f63a5f4072038731528878a1c500db50967f0651d6e9ca500b3924121dff51e14f34a6b008a85b11070017a0e1de23903910d651de35d980156910425df2b3c11e2d22e015545d810f39aa809f76024 608487611 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg224_2_59 : go 6291456 371196128 608487611 = 675829583 :=
  verified 192 15 371196128 608487611 0x2848574f1a7c7ad420f5d45b29e8170c14e123d51f995f3902157886262f98ea09986b1e2b4ace0022ab1f6924d7df430347f17422003bc5272ee3fa029b240c1662e8331d5b32d3157ffb740c8b4e860dc585690f9cb9f21a987a4b24babbd51f35dd3d2af84919239be75910e40718288684830056452f020a1fb91a6f46912508954d23acff622c47dccd07f5e0af132d21352755f20a0a2c11131f6e100e2a5241d5276be2072574e8b9139b970b29c48a33298b78eb154307441fa02ac112c1b791077adfbe05e65545200fafd00b3ccb2a2321e1192bf05b482b9ca49928e50e611cdae905132bfb402685f11d17f8547c0cac22af216c66a007492157113a246a2ae4192e1ae926cc2b651de2279bb0af13f3a74b2590f1140cad86522414fe5a044aeead10d673c6160605f328426f42147507592a5939112877049303d23c720253959f2a90d6582308227811ca9c3c18986e630b72fdb4226164d807a68fdb18c2e6972415b63b0f2744022bd6d8c528bf60a72304f592245003a80bcdaf60216b0a6f2b22f2ab11bac263061bcd7d258f2ed929c71cca125df4b02203946c27f14af0201c249601c248c2282e54e50dc70d6d0a1a14df18f7c1b525f260d90b31c05e263302572b1c7f5a24c4324b13d499b911c5a3411ebeff45095aa065027b075f2a0e74eb14aa33861a0005fb0f8d0564265e83570f325ec41c1962610f66ee121ebfd3731aca719e1ac08d4e2461d7642bd4bb1023db5ffd1b35b8b5115451f513850f5724ff04681465fc7f0b6150c8162d30b821d079620041b36929bb23380113fbbd0af7fd9904ab128e153c5c7d2616c74504a75bf626965ba50a4028e421d912fe0f4befff2682329c0c85a3c5021882601bd583681661cc4d1fed7c10153d76551c95d1080f6c69df1ffbda5a25da47db06965eb31cd7cd732afc5a4c17a7606f04f0c01e1568053721d0630216aceb0c196dd069155ea571012b15f11220ba370333c147074f33bb23ab370e0eff8c78028b69e322a0685604695fc10b43ac8a0f896cfc172ad2890ba65404197a72572b635c862444c8bb 675829583 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg224_2_60 : go 6291456 377487584 675829583 = 138687847 :=
  verified 192 15 377487584 675829583 0x84435670c98df161e7292bf23ffdaf00b83e0940d5400050563232b1687242e07a252f602aceb9c035c71dd1db9e012237512dc16e717772556887c1feaf6f80723771c191faf54090c7b0c1755e92d27a3d9d522a769400c1e50a20d93b573278a772924adf89a0c6062f822646cae2a27acac16d0ed2f2a05ea040dfa2d75218a7cc308e3113c2d2fec250fac008b1c2511c92c9ce2d61dc040240cb205fd0f59a8702bedf8c51065c3e11344865105ec84210fb9548a1d2262e9240a8d6f162874ca115559732065585912f97cf3274ec08726ee512f264ed37822276bc70125324213ab454617c78e1c1fc61ca40dc3427e1672eb6d15e517f228e41f20017e63d615b5edd72414d3291f1cbed41b33b6b81056b93210edbc21172a88a714aab59b1da2bab5062d4c7111c57e8c01ac17ef2144307b0535bf1b0dac459b0828dc02292f88d403cdeb6e091ab163074e61c904ff4f70148299e50d5bf60a19686034079b25f7268eb3621d1877532495d870067e7d3f1cc5925c164300a30d46bb0e14a30bde134c0d900b70cc3a14a751e820c640c01f65c3ca21d29144035f0f72238f520106240ece1018c0c41d937a49113e7c8a1a95f5e702dd5e740da8c46e0a13e94315c2d4af27cf2a480658d03e28c65b580fa0c9141add709010371de10bbd977e0afb0edd2313b180172a8be800388c6d2c5d76d51ebdff600a8eb7d907cf88f30a391ea80f8b85101560146d22160b5c1131e13912b998891c71e3d90dda496a019c463723807b2d1e521fb51479c8e22a295f020eec5e9727d3449418a4a0ea1f10bcd419e98c8300d463990d320be90948f25b1b9de61c2b01ba1e28d30a5109f81a011a4026dd0e37cf8928f0245c008038db113115c61216c4d3050d650d013d0c8b2040a51e2a970e4222788ea51c694c86224ab4c6187224c62a51008a0e80233a1b9d40ae03b300e92af953792bdf891013a31ea90fb5fe911d28e8761c144760119141ee0afc07131e13d82c184fa63b215d7b7c2953ce450205c9aa1645ba250156956a18f603e10be9c019057c6ff42115eb662848574f 138687847 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg224_2_61 : go 6291456 383779040 138687847 = 116630776 :=
  verified 192 15 383779040 138687847 0x6f3a4f81760e73626e4682c09fe836803e34a652b653f3010382d2f18a8aa7411e35cdf1286e9ec07994be221cd60fa0402376d1777fcc601e34be3155cc8300c09d9e10cf1e65c25a5a52f08e3d7e4270cdadf056128f5094582a521cb67440b1811f52a8f41b82026b6cd1e339a831a9ebf4e2844a15b0fb2d1f503b373950da566b324f9243705bf20f31a117bd820b085040e99280401d67ce007c0b4290f303d4e07286f4e0251ebfd163b8cab17dfa6af1ceee9670bdeede02107614c24791221009664b102f3ca8825541909268e0bad0e0825bc0444c72a03209a1d072a40192203aab71ac5d8fe0791a817095a88281fd2f6ad284ab91e1b8662da18b2f68d1c287b2807779f292bf18b212905d52824bd55b52ddb1bd50d3e505a088fa1d32bdb02ae24e33e9f217113761daf44c525904fe20b46cf0412516aed0c11de550bb2a98a2d9fe9ee1001391b2b86cc500275c0c71e0e2a4d236d67170b61dcbe08d8f7b12a5c1fd2247c876700a5b4ca16924fc30d676bcd0370720300d13b7e064dc27d1194b53b0037900504c417290c2bccb20a15a0db267f710122f3eabf0bebe27c0a202e19279b80230305ce86040ff835044d7a1e1b550ff00d742f01005522ed12558436014b6518072f47040b7db1b21aeafd7d16d04ddf1ce74b870822a5a910fff39e2161bf380c4a9bd326f71d7a2370f38f2823a0f71232d1772dbd95dd058b02ce1f64460302a3447926f552560d3cc8de21556d2411760e0c01580abf0119d1711588721c1a16f54a29c3d40e067c98a3161079880a14313e1d6947200d6ffec51672a59e15e7bd4a161c469209fe568503766f901655a1282da8b90f262de7cf1027236f15677e510a852d6a0cbd3c7c06c9ac7302a97ee609f8bf0f2b6c2279174cae472c7f59f1167160dc0cc140811e0d756920018c6d2908c6e40f2880b218afecc80949d9e0148a3c0c06151ac826b6f4810412003624fd4a6410c94a592cea5a0d28f8bc35140c600b119b6e1022b083050c1a51f5060e85102bba544b155fae12221079a91e937fa006f3e1c020206e0708443567 116630776 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg224_2_62 : go 6291456 390070496 116630776 = 249678411 :=
  verified 192 15 390070496 116630776 0xee1ca4b0a5980710b8f173f1a1c6648166cdcb607f9e1391d5358eb0213fb7f10e806811e36534c1ce57589174efeb51ce4a4361b5854f211c6e5700b6ec30f28d0eade11e4beed22d821e81cb2e0ac02fa94f02d33a5e42a1ecb7e1cc311aa2a4bfaf02c3d23e302fe00af12e68c091f1bf3b904b7fc560ff926942d8bbcd918e3b8762a4cad6b0f6b1df0053b26d32b2babde0a1cb7410186df0c24ca1eb41755f4f52cffb5e9172c2e871d5a1b3300312f332ce7969a235927481af21e4d274e5e8a2dc6eef607ab201e044784282a0506112add81b4282eb35218ba085c0e6e1043201470b71e97a7481714790d10179d9228e1478e2023bfeb0361054f1b7ab098199233cf0efafc4a1307be5b07c373cb18b1cf55119effd30dac0a5824c01eda16efbb3313988da1158c52b82933463a19eb4ca51ac1f86d26065645240774d30f579e35148b8b9f042e57eb0b5fcd94217110820ef1c2121e1f7df00cffd7d8142061cc2bc6c3372d2ff20f1f1faee6201aabe5082a268f21425a0a220afa3827e6f15713bd1f672a6377e00242644608cae1ab1b3375340c61c4862128325f2204000122e1d6c3135d74b610090fb02d65e48b25e84a4e19893fdd0d57b4fc1804cd372c38d02502ea8acf108049571e57079913ddcb621f08b871252a8886082ce7c2271efeac1f02725b0e413263294b85ea2d0804fa1cc942fd26c29669058c5cb322e2b02f0be249901a56d79d21f4fcb3076afe1b08d93433169f7874201d019d174f314802e66d5a1ad676181accd92c2caf154d1a0d61560dc447c215e74618015493340297d79b20cc45fd24e5ac971b980a081863105c2541478c26525b1d00af3c982ddc8c161c8497ca1b5c166429c6e16529cb0257032060e326b3235f250248560787832005590c030a4c71ab23bfe6bb1915cdc70f805ae318e4b1ad1c7a6e6124adb2de09f59f951d9015ef283f1e430bde46541e03cadc103ce5052bb8b6ec14f4562f1981cfa41efe01422763225627343f9114a2089c0d793bf406f1681104bdac0f17c56dc818146ef30f15bcae2c14c45706f3a4f8 249678411 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg224_2_63 : go 6291456 396361952 249678411 = 546881432 :=
  verified 192 15 396361952 249678411 0x2098bf982fa35c5d242cfadf0881d2a51ec539161c0fab502290a07f1c6ec7da2c34086f08ac370529d69b182d6a474f1a28c1cd2aad3c760f09985a18afc65e282ab37f1176df0b2a40db5f2331334b176fe54014ceb9130048ec9629a4f93424cb0e3c2db5489516ce0521017cf9d80843e5291db6f69c29fc06d312f4ce5a071f6b3a1f2ac9650ef1ee5d08264fa91285aa012e8a761f105439850837da1e23fc2ed21a4acc26141672322d20089100209bbd2f29f79c247e58151ae30a891798cd9c0a26affb109f49582c6ac6052bfae7cf149d513e2f9f4eb42982351817d676061242a940134ef22c2ee3ce90283d64512f4a17fb09003f9d281548fe277730d30023ab9c180654a02a1b0a1921d968392d2c0b2f1ff84f9b2289fc271db0de0017c1c25026c97ba50406b2a916ba9913008b38240fe631fd104b79e11970d35a2b21e332259fa22428df1c1b11fb326703b3629b147f73751fe3047d031a8c1c2b4e07a708dccff408ba0813178e17c3074228af021626f70d7bbd451248ba031687168f275436051ad129e50e9a16d217d4198503e9c15d22ebde312488a94d1fdd18d8168e64ea0ae3430213f08a5613b890602c2908ab110094720233483b1be8ddf112132aff0fe72f7206193b1706dfbe932249128b27d63c5b0aff2a6c28485edd039cdcdb1d263cc01101b00f08a2c4951fe22ee3055a3f0c1e3b296720392e3d2ac7ed1819e2684c1953316d2ebd91fc2b3788130abfda8f02022dca2b0bf08d0b8192690649fe3315bad7070f4425b814a18473132e75c82b9c55311f044fd823f6c5a610bb5d4629f77e3807272709194c0823132e7f2a114b863d203f69540afa7f622403ab072170173f1fc86f1d27363a7f01a76d6e294f1bcf2aa408ef2aae2cac0b79779f1c4d6aaa1ef35de02e730b7d11cde9d42eabe60005a99df91e1b115e029d5d521e0110632276313d2e19f0032db96ef52b15f94b2603e4ec19bdb8500f7a33d2092408c70c39129b2d775e47218823ab29bc7fbd179996e7007cbbc721c8981d291e061c25fc26ff16f2b24221d55d3d0ee1ca4b 546881432 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg224_2_64 : go 6291456 402653408 546881432 = 718769895 :=
  verified 192 15 402653408 546881432 0x2ad78ee70715453d0465e62d0f53a2a61b8fdd7a080d677a195c580f0da8ea3e19c0de4425b736c7184f44af15cb2693055b42902dac356d3068d29524ae5d571ecfa7f5200e109e2b39407f1856b79313c9da58305294c50d57954f27fe806722a3d1c51c6b5cbb01e354c32125f82c116aa59b2b0f89f604cfebf92e133438243f16be16b38d812ed34ea018874e783067e57c21112688130f255910b88a1529229eb90ad5c8700fd09f3f0d24528505a76aa010383483277ee9642bed9a830e3d72b804d5cf3b26098bd420dfebfd19c039720d39ac501a3dd0832319dfbd124bab971c8e734a2412092510a5306d18ed0354071eafb52bb544ae0b791f202f77d3b70990825c01d516381ed98bf51b48c53f23353c992f52c55e1954f3b41c504040096f1c6f260b6add0d16c82f019c6c6e064a1640157cc32617cf182d16203a7a08acd5d812af6bbd142bb161130b7ca10c0fec721739fa73027cc2161dc9face1b865bcb1af1491e1fc4ea0e1c5f8c5520f8c8b7185675bd0304de0e0112bc91121ac33116ae440108e325a61b67b41a2b91eac01b0f1b6600007a300155b3022a0eb7351dbda6df2ddef7ce17097ee8013576e1176b976d01d64129223108c6298734c500bc00ae222193f00fe3beec1fe2ed00153f54fd289142c42c5652902da2925817d85c5524572a8304b14c6c193b10480ddbc25b2d006c47157d68271b1c9fe72c8beb260c5cc9600379e3490b1b903607190ace19b1be29186c30031355d07909aac2ce11c8e11921f5d1df0e016fc9118f269d11d885510242941006e96823181c613c01294aa8224288691692a1020fe6feb41a3003fe10fb0c6a1b20a931146900280f744e05058afb200d8658c9255bdb411bcb1c670a7eeda51d93388410ac670f16c9fba503e0b933173c121b0bcbd8670dcd26a918801ff804d98d5f08c7d08d0c514cad2856e75e21b5813c15d47a8503a24a4b280d320b08df67d82ffed1831f8332ce07dd8d6e0e40b27a29feae2820a0248915fb1a680da2c1d31bd23fde1495739209f22c062879703d1e53ec8616ef641e2098bf98 718769895 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg224_2_65 : go 6291456 408944864 718769895 = 211722874 :=
  verified 192 15 408944864 718769895 0xc9ea27a14f435fd197c33be062c9644087c67692acc7cd30faeabbf0a4f77b02667b5521971aedf2b2bcd13280112da15692fb21568684605645832099e54741ea522e20871ea0b2d449b0a087e561e2f4d144a19eded910d85abb0222515e404b2c8f40a54bb531a78c52b1395504719b0c5c21a3f3ba2236a78ce2673572821b7615e2691218a139346f90f3df118135b37aa252c84ff01301e862d37c2090661ca3c0bdad4c4279d358c305a4cfb0bcd5e8e0fbe5d871595337c29f56236128320cc0dada7a72bbcaa12262d4d201384910c22978c4e05c438d42d8557b2273b57f91a301595127c70040123f0b42e3b7c3a1fb7fd2c1c130b061a7c646a2a8490f02c8b4b56213339e40f840d250e156b3620b9f23323892ce416cd9eba14bfe2bb05491914016eec7b3092f1ae1250dfa010976c4e125ebb5f141bbf4d27180e3b24e0be5924b9f84c2f2452000a0c79ed28b5c47e1670010e019bcbf622b663702cf35af3021549570095589a10666deb0ee3a0011d1809aa02d589bb2fde571710a3f3ad1933ccd00d9fa0e103a414c72003c194173007362a303f691dd93e92012122681f51d6ff2cff89060860ed3f304b26041d055071136efec8191efea7143b988b11b9b397143eb8041d57860d03851487213b092f2f166fd03053a6830db3870014b5e08325c380ad064be7692af8b3541877103f031c9aa416521986190bd37e27106c2d2ad36fa314c3d634099a824011ab9ab820fc790a2129cff01de678f707db3af6006a003605263d6b1566e2382890c1a60013a09604b84a7b02f35ca10a38f5f4193845941b589ca725c9383f07f8ac331b23e88e0ade1122204dcf1002c8e75509e7bd5816eb7a641f843918179e55a617a69e43127ef1ca0c6d6df709b7effa2c1a9d841b126d6721882f0717f1330308ec9abc2502deff0438e7980f0c1a6123b5cceb07d8cafe220b5edb08bab227093594890706b59a0c9f370a29a213cb20bada260f1a7dad225b9bfd1037cb80012c44d61f94fdad2a4d8493217340a017a1572203dcb2b917a354bd09e93c5922bd36c02ad78ee7 211722874 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg224_2_66 : go 6291456 415236320 211722874 = 297713893 :=
  verified 192 15 415236320 211722874 0x11bec0e51efc64c812fcd8ee2bfa7f960c20d14a17f6c48c002b32df1dc5b32129539f6c2229d56e2e709d4907edba60289ddac2315e1733079a19ac183409780e5364f1090c382f15f96774012a7eea2ba55aaa185fef410f071846098e9ce50d381f83043902092ad9d6142d884cfc19602fd918aae8b90c381bf521ef72412c18070d013b993f2c9dae541dde99a12f289c9a0ad5759e189d125900fc0ab8009fc80d081d3663209dfce40b79155a1c6ae00d2a9230c621e36f58087e926423bb7ba7024e95cb0f3883a21ee0287608f869b206f030c726f61b6117773ad007122c8c0316773d1331c9341174b61f0ac3015903f4f6992fab479625a217fd0f65a960259690f52cd358c2234d3ab709b489b7311e897008144b3102525320270445351c218ec0178342b21116c89a1f51fbd4241e7f7631dd36b418fb4f6e09b0cc7724eac4bd2e78446c2e9a12be27c257093034ef750ea7a12118fa53d42e48f31b0fa88a472cdd211810758b79310fbf842b5c39391637c64c0c090e7f2ace444207021c0726b176d907d42b9510faa1c228f4b2b1154da1211193cba91a24e80f19d976481d4145bf05b5e4670e0975691e25ea3c2e4a68f9024931dd2b56d1d113b16e53101cb9da2987d2bf27f39647101439d318f0dcf427a69449099986341cb5c6a82c7e411929c88c1d2b4a44801c2cea222ca774f9229c9e1a2a88984403a7277d15778aee011264152d95a7e22bc9ca1a1295b0f9043f9fdb2632ed1c06baec7118d1cd0c1cfda77d0ce0461b25b1edc910dbed753195e2242b982aa915fa19352e529ad3091482860c5ccff8099960bf1555fd892c89f0ee2394abce22a070c1100df5b10e8648621f5b24c928d8195f01338b6c277bd50800ecb03602d1a46e020568101cbe9c6f0e03dbcb207cad7c240eb7d00eb87ac3191ab65611bd8e9c2a6affb807bd248406b2c53d26cb4e8c0e1fe68d3076ec1823c4b78a068747cc1a5575aa30be90a3299b9a131a7a058d0be3da0114128f4b036ffdd2303647331b7612b1281a95291b7eb6c814891caf02a0f3d231171b200c9ea27a 297713893 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg224_2_67 : go 6291456 421527776 297713893 = 78052985 :=
  verified 192 15 421527776 297713893 0x4a6fe791b26b55f16aaf5980018a04f0c0747d828260b540c03f1ea1b767ac824c9c7a126397cc4139c95d220f0b1b60c75037b0c4b4132148ee1ce2565bc5f128f92b80f6a7dec2253a2e40090197c243a26fb260bc3e82b5fc06a20e9cc4417dcbed626f72c662e8a79d61f308e382a30d7d81ef11b98133e93511dc2102708963fd700d867b7039bbc3f0ba46b0814275aa908b496bd31569fd72e7b00f5003cf3d001c8397c119962c30b32d4d1283e84921a4f3f452b1ef4922c8c71111a1982650493179c05ca69950b6c52840b62bd0100d798301d03017518f7f35821a0ae3b076244500d5a6a9e1e89e5c32f84ae362f2d5f5c0acac3e225e1c04c155e9b020e65348c152ec85b167c0b8913f3d82a2f7a49ff0b5d56a5175f4bcb1df9e5422e3956441ded9543100b068b07807a98050917070e7425622473e832181fa9cd0c3ddd16164e3c790c9d2ddd31eb41001cde0971118c5a88105f39581dbb0b031a9e303e30d25d722343320515dec6562ae9a1ce049941ce0252e15717af36fd289441240132b78a0ac6142105276ffd058172430a61bafc2c44e1c307496e83260496bd03007c6c2be4ac9118d744ab13cafa481327821f1d925f3e0d77a36d0d0a081822e6b9fa30996a0200b29a4d0da6e4fc2026bfec0d8dfe390af9139d209606732e8130452121406a0bdd8fbc1c330bbc03688829134ab9f318fb8d602950393d066fda002639183e2e2a18692b3248f114ddaa111f0787af2aa512350ca56c05199c57b40daa76e1089b76f625ff2a721c7f66a70be424381ad5a038077900fc11752ac201129aa91d6a0bf213cf7c9f007e5f4e005e6a9812ab8af903a3348520bf6ee2271f992927eb172d2d8f28120bf1ea6906711a1f295dfd5126d3654816cf9555128f7d412efc1c1d09a755771d2da40900afdf34137971ec296d849903401ccc075d06f414b796b21f1d72ba1bf243b621a3739127890076092101802027d17e31fca6f6321d7208233100922c79ec122d09f0ba1ff019180fbe7a770a1de959140b8f1d09486d2f200a5f9c149b1fce052bf28e11bec0e5 78052985 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg224_2_68 : go 6291456 427819232 78052985 = 685344212 :=
  verified 192 15 427819232 78052985 0x28d985d431d5c73221689b601728bcea110790932039fe7f06a73b951d4ffc5117ed32c400403fe503803b35087b69a9076053e93121ad021875983a0dd5405c05ddfcf608a09cb81486011227cb31952996ae792d9fe0e30702871b2fc4ee990b5ca34d037908ab192845030677f4962af2b70822b17f92016f98840842a9722523312b1fca04d72852aae5251e2ee207e4c00a2da3219925df24fe1e93b01c0cf8725507bd181921b3aa3c29ece34e17ea1fcf326a17f12ee2f59d2bef2e3821bc02143059aab81724e2672680fe85277029ca04d6e0832d4c0b6d2cdf691914963e9d2286c92a146b267f20b56add07ff665a2286c0a52236bc1a1f3ebbeb23039d1d0c824b4005c34f57105301370de530511ef8ebbf01a9765e048bcf8c1f1aad05045a3d9112d242cd0b5710f712d4479f074c3b531b9818bf050bd1121d82b5f102600e8d255fc425330ac683116f2cde14e814c706db1d9202afdc9b1504c00826df5b9209399c0c1ea13c8a1a26b0c12b9ea4e9097c29cc099814a20e3647af2587b1bc06eaac411e4b2d071a9aebe1080f5c2517bf7e692d906fe90069d9191fcca60c0ca0e9a0278db24906a1ab9616ab6209007efe5714f439c9025f31b4237b110a2711031a2330e94731e22d9d076966832542a07b2b3b42773295fcc829abffcb0bb98b8727dcd2e82167f2ae07306bd13099ea3629c7d4b02713d3502feef8632689f79c06ddde281b775f8e00d956d6229425e51319e50e03b57a5115ef540b1d46aa9d1f3091c6119d0e1e32174bd016393fd2053c1eab2d81338f038a8cbd279a6e8a19a9906131bf1f792fb9b0ac33210a6807e6e05702a9f9762c88fa761c110d06301dcf101193b9482b19f6b80a526acd0c8ee47c079ac3df1802963f1991fa1b2c718533319c357122c237d80da03cda1718c4f22e593ab014a644d0294cf63e015860b0264d2aa5148a2e7732500880262c3be3263871e625de75e707810c531522f3732fb104c216c5612f17464f321696b58c22f422a62523ac2f0042be0f2f377a68272469fa0081fa660cba1ee10707090204a6fe79 685344212 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg224_2_69 : go 6291456 434110688 685344212 = 132236607 :=
  verified 192 15 434110688 685344212 0x7e1c53f005dee740aa0e14e13a166980890b4421da2480c347210b11e203f9d00721e841091cbb80ab94b691a0fb03f1b8245961a6c077f0bbf531b180036210e2fe18024eb0c2c2a0b9df012693c91181f99932cea67d228325d92217f7f241c659b1231f420eb237a912b248a8968263864e20676896912064b3d0ac86c5c0a7e522222d20d5b31ae015c024ba77e1e6d9c7c1de0bd70331990fa019bd22c21f419e517ece8c92966834e14c9ead331c41466115bda2a08ddb97f0057cd2d2bc5e91e2b99f4620294357909baf2a031a2c6461b26abf8062ccc033019207325f5a9170b39469d16e01f99121de42e0d1b2ccf2830ef6c2102706d14576ade24e8205d08ba461809d67027077ddf4a19c884a329cb821516fb26460ec9450a050632d51650e478083050e800c2b87a0210f3022464fba0081373d10262740c0bfa9eda2728ad930ee0c4b316986e741ce4b3e232df52a9030749cc2f52d36d232814361715c2d8175a5ed026273b5212e76f4509ae31c308d451630c5af17b17029c9b0c1ec65716606b6633e54aaf00c3e9ba15b53eca324172460d65940c12044b7203fbf12906b4f9c31761ce6c0e328ce01b2244171e84bc340c5a80cb27c4e4500a65771c18c873fc10ade8d125ea52341ef3a4f6174a88952a9d6e2a2612d5c50d727343012ce23f2f40d332256a3a1309bfb6d02c8b2fb6166204252eb2430c2a6fd9de28858c0524fab7ad0b6a346003e9a414313bec132f629e492db008501e52d5fd1c8844fd0271e2e9206132880d466e3d30811a2825d9df4f1f9da3dc07fdc4e203d88cb2207b28f00390556919bfccc41128ea4b0181e21612cdaed825ddfdfb33e06aa902cf81b00f66ca54047d76620bb9a0052afef52d16f6f9b206b1095e1190fbaa1f70abda1339a52a169d8f3a1d8219db2d82668330eaa4b72c849fc01c6179f21326872a305e9ecc1a4d60c117e58989008e687128ee2a3a0ada83da10bc6c3a118c1eb6205d6b4b2c260a512f61a3e53106868c0b4832891b447d2d00fa137417e7781425a2b62a0495c5b12ac86ef80a99813d28d985d4 132236607 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg224_2_70 : go 6291456 440402144 132236607 = 791968598 :=
  verified 192 15 440402144 132236607 0x2f347b561935bf9a2b44ca7733f2c6df24a1f79c10d78bec2555972b10988bdc12b62f1f23272235002bb7a12966b5d02d2be66e2b79bec717df79d83238c30531c2a9241dbdad40183842c22239cadd1628b56804743aed1acc42962b8133341020898d05a7cb6a1c7cc2b50585d5dd2596df042f79bc9d02a23a931628066e109e18be283ef39c2386654911cc73a1016d2fb52872f04228c48a441428f6d02728d8ba1e7a6df11b627454157f58530a3ffefc02a6fe7532eede3b22057a8d2830570c259eb416309639461cf450822b835b141a459c772d7fd61f011ad4fb0058d9a00a94829c0114ea95308fb22c245c317b1366d8d8276200e7205f973a2da95b3f13873d150819523730e052f3059267e50058e5573051f352131dd30d325c69ad1018713730e28ad71afcdf36285d0e49243868122e2c14271b422d230506cb060171224902a8132204ab1baf34698e210c99deb0302aae12107baa2d0bbbef65068ad9212332906f245855f0162db3220d06d94f346912bf2fb9ab2c1ded8d323295fe5a31f1779f1374d5bb210ffb20161247113049d4bc1501917d23f68909332ab2922501292b027b418f1562a6da0e5aa6e10c83bc260077483200f6b5071df4efca0d4c55d4022116772f8ca8780a8005de2626c71f1d77aaf4202b1a1b2a2dc51205ce1bfc2598140a0c743f792f45c4fe13fb04270883a5981864c4b211a9cca920edf06d34b312810fde52230c5d6a2e06b9ee0f2e338dbb0a9f667217ce41530db194b515aeda97202509e21e62c08a258a4d1f055c7e7b289b80ab342185c332ce09241366395a05109d2403ba90401c6bbed3346024a513a927b50ffafe8c0c6ed1ce01463d010ce3632a14850ab62d784b4d2bbae54234779d7d20beb78917dfe3ad2e31ec0c0789e98404f8cf8b266c26801ee9eb2a16be5bf40cca12782db5834509a63b6d1ade24a90fcf35bc0bb22c3b039ef2eb14fc136634712f0b18e21c6f15d9b4180d0808b227beb4752855c02c0c3ed0f113318c2226a580a708a1414617e34ce02f1c67dc18b4ac6127e4f0ee17e051a607e1c53f 791968598 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg224_2_71 : go 6291456 446693600 791968598 = 729997206 :=
  verified 192 15 446693600 791968598 0x2b82df961196c2b5042cf16507c841fa1ab3b6833166b4061b9c45ef087973e12caf53d11260cf940b8b6b53136359160f88b0f711204d4d080b15c50fb8a5b9341b274e056f8f142358b3e309f317a0176be20114b8e98e333efc8c1dfe09f41a4da9bc1a1457fe2841e56e166795ea30b0705224acb6610d9d31c00fc0e01e26067c7f151244a80ca103891c31171e283f399d34f75b5519e3a1221e88cd092cf0eac80212120e2a82d3e410232cbe0241df2121363c6504efb783276fa1d507aded412481233304de2c992c504c0f3572650c26589dbb23f6a0a516c90976080da9d41a3682800eca2d622d1ab3ff1972665703163a0a0bb262141d9723ac251fce4a01daa7ed20e6758f009841b4189b0a8d02694cf226b403f70a76747a19bd9b19209702d22bae2fc31762736f1bf7f7691407a5ef2be219102dd7fd3b26ddb1c22825575b32c399f01602a4b70d8da84504271f1e2d5581040a1213b7357d10e116bcc5420d9ba77c31b12c8c18b7e5c40f973a2c15981c6d313f05b028e1b0bd04cd0466008028fe33db7b3a1e7c16432965909b1252320f07f67f45307c2b0b03c5613605065ec334e9a3b91e4b61a02a5f1421075be8fb28d320f01c283dde2ecf261e0c0f47a32907f7a9023fb779042d21bc0b21fbcd24245b5b0a41be9f118ef33f1e7ad6bb22725cbc28ad17e6334e38b70203fe9d256edaa20c4a987d1aa3ae5e0637e7aa2751afb721d5fbbb0efec8df0cde1bf723655778158d30da303eba2b0801a29a043bad1d15dfa19b3165550f20dd080f03a4623a070ae932206130f70453dd5102f9db1533234af21dea75de125466301435b6f8350c605e3074f2f527b3ac3104f8d574068edf991d7d331c0e40456b27b718ca2793897721248a5a23e7c5341a00b2111832304018dd356220005dfc0282759c317be5832bbc312c196dbe17146393522d32251603b619f42b9128251bcf96cc11d51ffb226bfab80a7e5bf21c25edc700fdd4630ddc81f418f042f51cf8497c28a1d9e1180b6e28174fd18c1f13a2ed1396f04f127c0cd006a428ac2c74fa632f347b56 729997206 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg224_2_72 : go 6291456 452985056 729997206 = 752904595 :=
  verified 192 15 452985056 729997206 0x2ce0699328cdaba72d6e30581a8afc191563b38d30f2f0b517a60997254c27190bd4c3ff28e898531b86c717012f4a86148d76e53555f35f202900231bbaa1421d218cb60be3b67935fcb52932a657562a7dc4a1035691373687172b1cadf10720f158140514b6400f77739800624f9428e88140132332b6307c4ec005bcc57b2f0709b434282b8925ed65fc00608edb3388e0df2d257c2320140b8403ed441a2d6a9ed500f6bfe40ae1d438313caad9356705eb33c3cd161891b9380f0c793f16bd014734c5476c1749480d01050831028183d70ed0b85d00b24d7303b077602ba29dce34e7e8c80837d8433234db5131c4af212cd2905f1277b9e62f528155291c7c930b5ce62e0435f2bc0a60c2550d19ec0332a73e1722534f6d2e6c29672295683902b5ef2c3480e6bc23797d4d104e5ebc232767fd024bfcd92964329b0712297022800ea2144d695a34e526712d4f39f5344a1c6b366006e1199190062d2db8702e4cefe51a3ab010352490d8353ec9a8115f87f307087c2124c92f1c320bdf2525e43cdd0ace50d6139c432400629b430c492f2327177509227a89c20d9cbea61d5ca8170d2aa9930cc25cdd2a6acceb025f987112b0d20c065ace6623a311d618a92b8a02cbd94e1ead3f4c0ed689ba30018ac12d6ec3090709430a26708b81301d8ab73030372f1aa4d62d214a67142bf0e1e519854ede061a305525706ae226f356550a51e65421e700232beb101c21b86e8231240f000619fea1053cc145187ce29503309d262a4affb629984226233a690910f873b9255214170a2f931f2cb3f8390fb1ca31162c75a1110ed3a82910463a17e7f0881decdfe8173b41a5338fa8a1070dd8080bef70ec1aecd6c004bcc07a184ad77810255d12095f4f3c224ea3fc158e86ac05e0c2c52b45c07511dfe5d4021c499031ffe4c32881f85b1200fb8d0c2855fe11c3403a1e0dfab11ee67c6b00294a052e9cdde8105cf6070633878a06085e9c065244c41256b1b4321ab2ea2ed7fa1322378ec319c2273434eddeca2104d9db326d259f1052cdae20dcee762451d40d34430de32b82df96 752904595 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg224_2_73 : go 6291456 459276512 752904595 = 108253984 :=
  verified 192 15 459276512 752904595 0x673d32020dd4ecb0169c42a1d38c6421ee69c322566bca33025c8bd2834e5f00cee5e5f04b18cc4062a80e21122bd380da3d7f904bba72d0bb81e6606bbbcf505a611691dab3ac313dca2b202617cc1226b01153271d1901506984607719c21311c64eb04d99dba2ffa4ef61bd0c235309969d012859cf615c9859d048d859a211d7d491bb6079327e25784070b0e0a11cb6c3211526d7e30a0663634522c2e1001173033c7880836ebdc1e195962cb1b78ddcd0eafc18f253c8d871f3eccfe0e93243f02c9589b0e9b1db22eb3e4572e62b41a213cdc430271855d1d4970e117f36cc62a3e4033182ebd0e157348fd2f108ab91c5f9d26052e5fdb19ddb936176e424d26f3c2cf1cbf30200b2a5331074a974503d90db30571e96b157f81e41e9005d31ea6e1ea0bee98c2049166b8022f84b610d36578249afbe127c7d5a62031cdfb1e78a1e007c98bca01d231460cb39e5f11c954440865cd272eb1425a1a8bcf6a3000b5c4144c1ad72c20ab630f230d4a086d06632173ce062a4029c1263c91b624a43719217ffa6d064a273933297615132a347b0fdcce5313adaa57195d3b7e12e29b9213ac48c412c1699736c6c3592c0e8e0325b39fda099b8c82062022ea2cafa4392882ccd01ce3e5c81a45f9100fd7bbd509d7e16b1c8885831b4b0e8f07396ce136046589112f9c0c168c7cb82ec55fb8120d67783598c5e82a62051335232ab1285a24f31225b88e0fe3a0362e74e37018c478e12be750db3396b64c2e26ad631eeb2a54197600ee11a195da0fb2a2d41331e444146f41d332e0005807eca942007fccf515ae309a1905211008af74881c1d23ae33b8b36a0db8280b20bb28e40fccfe6003a271302d2697d42d3cfa9c2a831f0f04cacda4043331cf252dd79a32ade4a8190f90192b8989a31afec35b0d8381cc1a170a4f1c401b2c35de8a292aa2001e289eeeb71062b08110477c4020ddfe6c270892860e37544633e5695e1008dd9a3185edb504d0a43601c8989f268def7a2582610f007731fb248c9dae2332e7d5163785d02b6a405f1ffc4ee324a177fe04edc99b2ce06993 108253984 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg224_2_74 : go 6291456 465567968 108253984 = 145064299 :=
  verified 192 15 465567968 108253984 0x8a5816b1494c44529325c5500ce1cba163ae2ea33783add030848020f1548d00b76d15134469c532dc1183822c16ede0c4a2ce2011e15c3282562d612d3edb81846349e0991d91a042de23f22fde43801f7464e01ce78132af9f75b37e9383935f6d3bf26a2b45036e67f8e0ea656ba190ce1c6091a1d15234a56c51bf6a3161dd6f55d1080955e34c09ec819334952143267aa2ecf50ef28d77ab918b1a05c13fd9e83344b3bce318aeda71e0dc5d53371cb9b36871c1927a01f551af20c1d11408cdf032046640d0c39b21d9947f117f74fe00ad0114420048c3a2586571e21931d1432edf14b0213c36e0ed860450e6f8e0132dc0d0f234c9e7e2ecb2a8f30210cdc1d9d9a0f11f4d2a2164454b30f5d4d331a9ae65314f6cf8d2302ea551ae4f8fc13e7f49e188070fa305f609e032f9ad00bc3a472180d67d42b7c6aa32723995124e8e58f25b276912809bca72e14f371377b523a331409c7222b31470ee4e2c502f6833b05af7044171186b32c4e2bc91b3e4a1505660aea2d22977d27bc5bd61138d71f1dff21b80290ddad1c385a040bac03bc2099b34228ba5d890f182d2c245471d2276ba0790367c9b834aac7a52318fcd5259daffe0c86ca7d057e9d84101d840c171e8afe001b5837136352fa24eb20f12082ab7e2b289149268f6435263ab7a61e7d13c9247c59070e509c1b2824ed310a582dca127c7fac2fa2d0a9104c37640933b5500a4fd88c0de2a1d31c98fa1b2178b03d13b0c2ba0b30f41802cf93071175504b255bceba29ce9bd23154cb300155120d046576a12c4d78020c1d3288105d7368271cdec505bf943f272e4d802c06378307ea2a6b166ddd5212c3da870b9a8f041dce9f511e465b7d36641f602b289c872679f90c178190ef1839aea71598f8df087384a22d877dfe04b40c45293001ef13c2d24e139d37ac050dece61c343d9b1298c4bc2c50c2a9096db64c2646671a2ae2dd8c2a93a1e411ff1697219551752d6f01512574e2a4088c877109065f8b36f31878200c28172609166931374cd0291d413c1aaa7d7419fdb5df29851dde2036440e0673d320 145064299 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg224_2_75 : go 6291456 471859424 145064299 = 451163391 :=
  verified 192 15 471859424 145064299 0x1ae434ff116b0b88181a5ddf08baa84c30a888d9207d96e61da217a01af5bbf1197040b114cf348517eec60e2fa96b4b2e1877701058383a04706c7a28c6a0820fd9f975221368b133974d0a1315033c25c8117b2f7238801047dd5112b492700e21089d34e26ae2371bc48f135aa3df1220282c0b13e96d3677e406152dbd52143bdf62354483ad07e63d59202b72620a29729f20b7e48a3800eb361b1332d538088b310e6ec6e504b870070f3b5c4d0c13ffb31dd4270026372e192d0919252917754311f658050ae1f0322107a3511de6e67a096635f70560b3f722183e1c0df8c22a0764c88f245ff5e9169e69e82192db860fd7852537eadeaf18559531141b5ed72b65ad2225e76fef25cd580f213a5f1322979b7805dd25ae08e23df914f65d631752abb3073ea56b0a0a8091144e27b521a733bb309089b31a9295f91c1693c200eea636276cb93705759a6d0ec2e3591cd736131ada864338400f4f00b073ef0244ec78288e01f908ed54e709b0fd722861dc491f4fa1c91dc844d31605fec21a30900f156e0ae4371940f81aabbc28230763150735f46c2f2716b0358b77e31c332a83122afda40936188e03ae5aae1053805f08b13bdd2848046105b63428042df0492649f9c71b5d5d970c8e3f7d1e80d6ce0e26daf2302229f202308be10ec9c943362ca10621791b5126cef16e19aaff27314c039127275e5b0e36e68928dec7b71312010218b598502a48520522eeb17413585cfb382da9762dc828901a38606514fcbb2a377cfde625ecaece2c75624a1073bd960eb3459e1f3451e80062a7011a012dcc385fadf72d026f66339ec1fa1ae0d44e2937df352c8dc9810f009a04194002c229541eeb163a200b36aef7670c48c401297665b8057ca53322c810f813f2bb57157c184c375f2fc924fc53e5383bb32c1bf1e43437ee7d4934dfca58191b179f1921f4cc2db348ab0e44abf132abb5d30c362f3d37166e8f2cc34ec135bfbef225720f4812229b2a0c0083963620d85911b4e77115ee0084194eae5716e3658e30490610056d6170091bbf230464c3112a46ff9508a5816b 451163391 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg224_2_76 : go 6291456 478150880 451163391 = 353532721 :=
  verified 192 15 478150880 451163391 0x15127b3100abf7b819d737fc32772cd41c9c63eb08e2f99703a4145b00bb58d936027a2720e9ec5f3705607c0cbb2fcf1a14f78f1a78e1bf36f06cf932afaed81b98b7fd377155d80f6d660117c92d81165ef60d1be6114c26dbe4ac2e8ad6040c74904d17ed3fb323dfcfa91fdff25e2037b662361e89f91e8da7370400d0bb35495631260fb91912ebbd5901d5eda21cbd35f32b1548852e45759701bb9e3334b6aaf91a39e0fc02dfab532d82fade09e242272df02bf91f0b30781b08c41a05b9ff572681711b1c0076d4260165b016f41e1d1dfc7b851c39dce420b2a766315d06e2146dc9ff1285b6440ac78fd52ffe059c09d315b71838f5181de73e9f238338e5393745471c198bf115e6a3233557bf283394c86a1f6ea1430e5969d9243ff6a7156858b203fe21bf36d5624c28e3779404fde86c09802f1d357196f610064326349d610f365ac66f072bde4d2437580c2c06a323353edfb228f50e420045e07029fe4db314f682262b9ee4222aa4caa231f9baed246e75ba0047ffb034398c8d2189918926baaea5102215e924aaa91e07132a3a2a5dc3931fc1136b017df71228a6269916a3f93a38d628482ab5ec3e26c2715a233a18920dba4a1705ba798c029573e30ce23df81450134c33f130a834a6d52124a0f40b0bb983c106f021b636cc16640ebdc35f1d49e3450fbff6ce37d42fa20ccbb96e2ecc0ee80d443fea0ddf346e0dee44be00ce4e4d2dc16e301b3d237a2c4c7e9a3477c7f9328cfcf00452e1cb2df2747f0945d90426f9b1211ef8e77400a4a3db07ace7e21be413e01ad89dc60e3d1e4b20d12e9a1639702e1c72eb5f14c761e43588d99e2f7f87212a9b63a934a4b55225007a1f233b69a12aee4d03203ca86e17501e5a08a9af6f2ee81bba2d7f4e6e1284195e011cf1d7220dd78826f229db0edfa16036e9d48b3165ee782ece17250f94b24f09cf79bc00c3b7f134f6e8f40a3097e827b3b80731baa4582bb7249632ad134e1c9028f718046aa02cdf9bd72eee6f772764636c1a685ed91553175b38e6f83a38d9b81e1dc2e263108741ca0d31fac31ae434ff 353532721 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg224_2_77 : go 6291456 484442336 353532721 = 706313582 :=
  verified 192 15 484442336 353532721 0x2a197d6e1bd81f1f1862947d0d818e0019dedffd074d174016d528330cd9cc3e1722caf411556a15084575233771e951150361ad216cadaa377a70830a8f7bff0e0ce5cd20fcc99a024cc2401e6e4a4239595ca50b8d9d802a1cc8391e7bc1102255e4fc0adaf05d0a1c219616f7854a3389136a17e8d5a80682257d200511f40c26a607242394e51228d2a52f8dd0401fcf021f0486aa7a239855bc00d4ab0809a854560a83b126204c32e2146b635d02dadb0105ab0e1611e1944135cbe3241a125bd00b6064c339389c6535a99a1a0f29bd2d02306ae420a51c67146d077027c02ac11209ed8400e1a289109f28070112384b08e9313923d197af197e1c102d4f700700880ac124d6d807093e376d05eef5a7361cdf9d2b6de13e101826bf026cef78068b001c29d74eb236e3fa2c393be93903548d162876a194290f5c8d18f1f68b0f27acba34eb3e3b2331b4c90bae2b82103145363724debd31569c2710b0d55809034172197f0f021ab22d532a612f2d2815e1f10e268efd2397a506356729250bd5672124a8196a232b38960fa4cb3b0bea5f5b25e4e93b1f1c96701b288f58348be5cf3713615104d79b1e367bbedd13ff867d2bc32be02f51ba751e203c581c247a3d35c4c76b38f1759504bf588b3486e2f813a6838836ab4d210a7cbd9333b4add01d366ab9368092ce33e2b6090a1397d015e5608f16cefadc2ebcf531107edf4009f4c3912636b6152d29683723b475801617083632669b340b45b8f30daa44ae156f36401db05027260a81b20620369902bcd07e1343a8ec340ee2f9175e48fc1906696d399e73d932a00e4316e676d208ec6b1b23ecdb5f1d4ade51320a48d30a497ee2275ac37307fd35cc122617d212207b072f1e4ae42282fa3513cc5a3e267523ec21c405c50986c96a155a8ae20dcced08220c0d352d25516214c974110738bf170a789da9313b72c637eda94703f636651dc056b02ae68c001dbb6bd125f1275a1f9182c42a8a85802e67c3371f806d3f2524159939a5ad582d6904c422b0edf828bd246c1c3d5a3636d77eca02473f9c2d4190d915127b31 706313582 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg224_2_78 : go 6291456 490733792 706313582 = 619100377 :=
  verified 192 15 490733792 706313582 0x24e6b8d91a0734631d8bd7c317aefb951878a685241e786c026897b22b87dc2c11b447040153da160c7009a526cae536345df5ca34b726530dae539f15cda4a72ab85a2419aee7f32f6e470d1f9eea100eca9443331bb063182def431d63db6c0d7ea849296778de3ad0b3b6381a3dec291613c83734e16719a306be32eb51ff2fd90e1c221a377d0c475bd333c6e37f18ca0e7925c70bd92da03189223529b21fe7accf257b4c10184496c226a06aa830165b1e312ab5c83ad3f1173166e0b92c499be30c37d28005c1fc121dda0119296e5c560deedda62f2b86ba113000ac344826de09ad94ff15d696dd1c07791e0eeecd0a0f751d7d189de45411451b4e2118edc803162d5500f5317510b3c9d035e308091dbc9fe51b01204425ed3a3a32d3dc3227008afc0a823dc906341b540ad64f2a38a47b572861f3bd1df00401382c51121a9d3d732727cda42926764a0b3c60301a830a4c1131393f0b45ea2e2758a28f2c6179811a4610cd39b3ab8814cb7c2c2bd0a09031d6bc60172cbc1b26c74908031b7cbe025ad0972583c8a41e9a6b9e2e79029512e252043110ea4135ce97420c3a4369202b4e83295a79152bdae48024b5fce927e6cb2108fa59830916b5143a23abbf093f6b7413b51f270356ed3b2e25ec1003fad70427930d1f0584d1421736e6172c96ebb2176836df037aa9ce122285c005797ebc0d99889c1f01e55815285aed29e8cab80dcab30623112efa2481e50502629ca03209f5ca0b2c07812b0f733004eb741405699f58084320da286613702ce45cdb06f57bcb26dfda110e626e79075d528b0ac35183264a91d6344265ce0cf733d41ef0f4aa29d51d902ec50ef22860096a1d858b0224b03bd22986846f240735f91c99540a1c64a24806b2deb5254ecee02f675cf11f96a2f734c8b9641299b85307cd10db07aea12405b092840db0720630670dd316c57c9a168d007805c4da6923509a3f009cb8f6263bf98a08bdcbe128a659061e5215e91a4a94bf067ace003696a2fe33768db6073c643e1478184f1a8c707e307492f21997db0937bd9d021d36a2ba2a197d6e 619100377 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg224_2_79 : go 6291456 497025248 619100377 = 759991878 :=
  verified 192 15 497025248 619100377 0x2d4c8e4618d27c8a0ed830450b51d2f911e6de19278ecd6116af0523114c55a41fb7df58127d49621974ff60383b3acc3a72f7c01ec701c408f341780547d1ce2dc35b89208dc480321be2153b68875f0988ec382f3feb5734d6c7fe23308d801eef204c34cb25ee24412d0219791b3f1684ee7f29c043ed305562451b3bc69237efa98b2a531b511e41f93b00a3fef12a9a2e51118cf9dc0abbec9e1a1004133ab2d299092c27be15cf14aa010695c231a1ca7e179cccbf2722048e0d1a32912cbeb3cc317f716f3886093d09cdfbe737ee21d2387fcaac382c4f5524ddcbdb03be4dd70493a20a1898b3df1bd856cd2feb772330d793fa1b68ab692f98350300bf60bc0c03505f3476541c0a5972ef1ff961eb32330b6031b0ab540c524a1502badfa321f9b6c93a52cebf2b932e261e6737570136cf2d1c9c3d31215ad4231fee7b172eb3e9ba31be24cf02f1124f26fd467f2488975f173d71300d68de4e05e6d53b23b8122612d5407631ac3a672a3ba4dd0d676ae50e0e8dc21597b904238a2513203ae1d208ede0280e442a3d29ac3c652596a900164ba5ce3aeb21160073862322fe173b0ca430cc3b94c5b00a91fa712560bf571e975d8f281a6da52819cbf80eb3f36b20a27aab03a08f2b0d9c1c6d25b03779142865251ebf703d2e35cf7426381a8804db1eb71b0c3bc135d55fc206125f031a6996a22495175a32241e8b05355fa6319ecc1c2fe20ded28c2a7ad37fe0260302fae1c312a3ed834b346180530fbe8352d06e03ad2dcb31d8ca3382f313e191b2edab6211bb24d18c48cd3256fb0701f9c2eea2499c77c3250a3611a10d34b01de457a04e35d8930b3199c057b56a8073e55c51b7edf9837a034f227f4dd0201bac16c26ef4df10bda41771dfa77431eb781c8120a3fcd15734ce81c2fdcc20ef907da2dcb2fcb062ce9461fd7d7ef2062750436848a370db401cb2580b8a725498d95149abed62112f1de09f0fec300d05da83a1e2b30148289dc11f042e905e170182edf13d32a7a782123c4e83511926122116e462e05b222451271064b2520dbb6302d90cd24e6b8d9 759991878 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg224_2_80 : go 6291456 503316704 759991878 = 549405908 :=
  verified 192 15 503316704 759991878 0x20bf44d41bded66c22851d3f37df4cdf2396e781091b428e1c9947fb233c069a05a65cd123bb8cf82e7bd270192b3779022f42bd0ffd4d550b8041de17fa41ee2cb61d3232b1036421b624303c8a560012a2bc091239ae6b1fd9a6ac0a8e9d1c00280ee21f20f5831e847da224b76afb245b58110ca5866035bc2dba2ee82df93c250d070af8e60a048f6ef109b069c231d9280126219c6c24223e7b36590823209df2b43c29b93301135fb327eedbc3278f620d14f5e8051eb853f93893f43f0167150a119b29a7383edb96244163800bb14da419ae2fc60be0048420cedc532239bb67098693831001d3ab25d29085399437a9151e945e178a5aeb07f95f99169338fe15d142622abdeb8f35eba40807274a0f3a93d05330ad23f91ba157832c642ec72b57d0ef1a5ff97720057daf13008c73331dd1580b7ac98b30f0b45535aa32651a174a1b234d038127b7aff5322beb321a75c87030cae212386860d3018f86532b6356601d7c142c24e870220f38cae13812590c2a1e17db1f1fd9440e73cac50ea9d7032335b2c70c3c8a05321b784730b79aa0248a2777078b3cb61b5a94f412cf2a463c07eae10d0639a3034adf2325596e7b0b371df91b23dd38323f601f17ed4d9a39e3c5f006bf787b261da4e724d6b195295cc81011c3eb7b1b92e1921980a0fe06f4f19e2ba15f55285f158527dc59e9137c8892262e493f3a7eb816379fa02717b9a4a7272f406b1db0bd68357624bd20becafd06679122311fb6ec11f8deb716f198b508da8c4d33b24936269fe9f71a5d9cdc29d68d582275c35d37599ed21aacfc4b06440b3f31f2a8072ca182c81446ede5028287c63afd974939ba9b7b2cb0d26d03184fd719cf339c2f946b7707b218263bf12b9205c39897188f22662b38875d0bc8b2df06d14bfe340afb39300068af20c9b5d637de21cd322e48880ed053ab1c1cb8c219306a5a361ec8cf343354ea0375f6f23663f32822475d320e3893430de1041a0c91789d1576a2000112534118cc761d0d44b14c100aaf733be9686224592ce11d278fa033e83af311e3d2601efd9ae22d4c8e46 549405908 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg224_2_81 : go 6291456 509608160 549405908 = 123715509 :=
  verified 192 15 509608160 549405908 0x75fbfb53ab727910d73f15427efce423c30e6fc05884d700ff379cd018fa96b256cab282cb417d234b153012037537c09e43184158d0ae5267eb5f62b07c36a2cf5773e27d45d3711b41925385ca8e72b77129a293b6ba31321df381b4731ac0d67071138b3fc2a20eb9b0e1a731ef9328b11d63bcad43314bf939e15f9ad2a25b5087c0ab37b912d652f780164980a200249571c6f923a1c3d7a6519a5f7cd095852c329f6260b37e63d932b6aaa2f017b897b18c6bce609531b9e1cb2338d055b7c13220e035b04bfad061d4d8f0e04b7c58130905c630aef8ecd3c6e675d23932ae51c4b7f08165d133223d6c9fc01f79e2a005c5c611f7c54c43ce5b3b701c28dc605a95462309a6c373bf0c39335e2427a1bb4c52d009ce3ea2b18ded31be97c49340bb10c34a36def1479f4ff001caa3f3c7551f4223f3927124d732c39a5124600851c5927a711e9391fabb203ff29d8251c562e3621e648342cca1c2ee4cc410daf88710369851b12a564ae2896a35b229ae5652a25b1542a0f274b1e2e9a2b201567ea1f846a00169685932fffcd450cc9fcc9123712401ae36f180f413e42263ec5ab36c3bb9f2304185d2813edd72d2b78b938defb52033b2d8a23e2ec32033a88803832f60b333436cf3429c5cd30e3d8b430bf09783c2aeb171c5cc8a334e0354906a3082a2dae813d2e9323400407ff7e093fbf2c30ffbc0131a4190e3af5dc22126be3dd1e8d3ff82f7a00761a5b4e6d16ead4fd13f94640285006c11d6b5aab388914bc378cce7f01a4f1812f14c4822160957901a582dd315ebd4f23db74ca38fe28780ad084870c2b9a602d2c18e727cc657030480c1122ebe3800b4f935e29f6c18f146ded7e26a5600b34c89c872d149d1011604a9221124d9c3b575dcb36eb0fe824e50ac71f76441d15645c6e2265738622d508391480688f297dedec198fffd10d7573d5132bff8716b192fd155fadbb00caf858336addc136297d592f7ae1d414a2f0e324652dae169b9fac25eace0d12c2e08338a11ebe04baa9fc185ac1f6284a720c208f46a839ceaeb91056107c3602670620bf44d4 123715509 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg224_2_82 : go 6291456 515899616 123715509 = 723155188 :=
  verified 192 15 515899616 123715509 0x2b1a78f435b8d4a700c1d5aa0c71f90b204c831826bde30c231d3c3c1d1a2cd51ddc49dc09e5791221f754c420e0176a244ab218170acb162694cd03107a35860d3babad33ec6e1c1ca34225006b84882b7e84c93807a99731be729a392b927d161709b5016ffdca1e84f07c02808ee906b103d8397af7592eb2f48924227b3c231189731109389b22bd7d690931c24a19265daa164575db1a542caa0e01072b3aa5b5d11b63b7f63569f5d02e1e4dd202e2653c1c8fb88106f8ddb73ba706c017183be63dfed5f41f56a0d20bdd91bd20f363110b1323a205fad655118481c221f02cbe010eae6c134765152b109f0c1a75d8450d85f25e3620780a2efd18e4389deba3081448c439b5a83012951a350a9f843829d2db3f2e6c5c840afb67af3976115d2276b0e61d3f021f1eb2e68d21f288b92adb64190c3f219b0b74e694380a583b1411fd471aac6d5123105c5f37c801d61ec1f26f14d492392d3f01671c1d007221820fac1cc3c6a502dbb98e0b1f11661b28a7ec1996ad6d0a836fef33736b0138ce680d3b17ec99161da57a255abb260aaa05d10d13d4231ca00a66167d61072c5120dd1c523e6e263eb7121bb851352fb9e968100a870c2821c17a1abf95a5006e15cd0593e35f26d752bb1f59067011be8f790ffc51573185fb97241727b33649fb0a23d1905a122725cc037e89783ac9833f39f3e31039c0c53d3a38f5a9287c061c3d7dda3f270198fe3ceb66eb33752e9f3a3e2b42187a497a054180073a1bfdc538f20fd304ac5ced1937bfca0293c804114aba84098f89b423cf295f3a35d3ea26afe7e60eb9943e2f956ee72fb74225023fa7221c6482fd22c45ea4335005d30333efdf0346fed932178eba3b79f98d20be937537a1e5d6053fd2d5326a6f7a37a2618002036527341c73e23944583b03217aec2392923b2889b49708086c04383c35c3010c35d5001040bc0467a20320ec062307b7179d00d06cbd101d9d0026c4cd162b824f732819d66a25e95f202c72973921e7d7d523ac9a3436d38ffa093dac243b1e453007b01ae80fd9d97b1ab8e04f070836ac075fbfb5 723155188 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg224_2_83 : go 6291456 522191072 723155188 = 433371609 :=
  verified 192 15 522191072 723155188 0x19d4b9d91ee144e00cc037813a5731440915b0283158f1390673f60b000f811404c42ffc3c8447442fafce062b65e49206ca883813a4417e208df19914155ffe3afdc7e61c91fc0e3759dabf19f30f3300f3d48b0dc045e703f8087c03ca3ef1083166712235607b2a5070d10fa182533d77a3662a26033c0b34b32728f9f13215f1e1712bc36fed0200636e24000cea003d244507d6073c01f778602c4966963c0f32c7230929e4121b74703576360b1f6f8de70419dd483b2dff701f0c8e5a2a41f7a8199914e61c93ef0b2f544ffd2a1c24a63077d5e5155c1b082b63d63f380eac2e01887ec938990a821d8fe9de0c68f8e709d99255103f411e2c482f7b043f0a0b3bcbc34a1652a7cd309ddca7186b65c004a9dc9d347e1e4e213295423e2e7d593a520de4018ff2610bc813151a1eb8d22fff051f2e21ab8b342ab0420073a5fb180817aa2d3f371a24c0ce0f3b27f9c0291bc931034ebf642adfbb9600f3ecf907ec3ed12e19fca21b1dda9820b8bebf320209eb0a50f255093521740f2c7c781bb43f8112329a0b10eda810158c00bb005ecf94206752ed209ef2f420446ca933fc012e277760490e49c365049ac2ad3bf2273f10d530e305fee0150ca041100391010726b8b51c2f0605211c15ccb232d37dd8113b4348010e33ac2858e1ea36e613ab2e89c43b22b175d9207ed8ad37913ddc091f7691055287681a84e38e3aa8b5aa021f73d91610f20f163f81eb333417c83cde5f530bc32d1b1e70243b036d09570a24864304b2c7b03bb03e6e2498301527c9668e2c391f7b2a3b4b120d2a43b238d72fc80bf9e21014b4db4209e941380f65d7500f8410ff041e577d10b832a3099af2c637b3e6a0126ea813352d619b1cf4b2200f48a12e1c70f7d6293242c91e0254b23d54bd7f14be2d331a190de60f2ab6a1176b28033cf9d1de08bde16f187e76793b579c0a193fed8e2d4a2aea1789cf562464cd14319705791bd7de5a0fe46dd9209586902d34945a21b821df182fc083145f36d937767bc22715aa3d2f62524b2b27ff37364e9d8d37cfc2253990d3f83a6b88c82b1a78f4 433371609 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg224_2_84 : go 6291456 528482528 433371609 = 1020219679 :=
  verified 192 15 528482528 433371609 0x3ccf511f0938911e15bfd60c0c7a8a3423fed8e73bbbdd88172d5a1829636e272a7282f512ee4b85329fc10b074000c131b35af310d8b3943451cc69354204b41e396b883e76828c2bb42bbb38a4977f36a7e6792430b37c2ead51db01b3b78739d8ad0d3e73434201bbb50e2dd613a630a0ae560aad57aa3621d5ed18a48a490adf71c90b0e7e1517d1150817f585ec1e22c1d01f435a9234a66a7336beca900782fb47012961411bbc9900247a887d2762c80a157295be1d368aa1070920112357008e35aaa34b299262a437e756592323b7160f412f3a333edf92039caee336c6570124227e620593e8ec024d929f1055783029ffcaef2480393d1aa71b391f72df6a0ecb06532abde7c235d9bdfd21ca434b2901bc23343bb7ec176dad2f19e3c2d6184207c13395def6260d620f1e54de710ca6dc4d03238d0d222378a32adaa82e01f776b2246dbf773ee6215a2aad571139a9c39e00a359b32cbee01a0a5160a60873fa630dee0f893d7286a71143181207f9630923d58a9037600cb42584f9523db3d4632d0985be0259c1e10f90e1b12a824822268d499a245dfbca1911b0da2092d9382685cdd13f4597c520fe62d1236091e6104508521f01e8f83ba9bcd13ad1026e27fdf21c02341b2212830bf03a9679fa18f8dbff09c6d09c0c5faf2b35705ee039758ef01d51926b014e10ba17d63af93e7719df2466a2e13bb2f04a14d168d41ebfb2b210ab3cb50f2309b119a453780d8e1c8d1ded88383b9d906311fb166a2a32e2130be625631607a91d1452ef6f0233cee115ae556112ca49ec3d282ba52f672e541809b68c089537a71765c27a2d0c50c31344342c1b51bb270c1b88a32c07da482f3a2c9919358e9b36390b4704fc50203bdbbd1907d87d4d1540f9de0454f1d7335b9edd257ac02c1dabc24a120ef3232a3f762628de0ef226c10adf30ab299e1a0818b13b4e84f00c777386026af4ef3034f8d71c5a802b30e8a35f1be3d9091867fba9372e974011d32a8a2df1b0e61ddca5cd3b718a8e337e2f8f36185e3f1c74d34206dc5c1226ba39d813e741c72d5e395c19d4b9d9 1020219679 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg224_2_85 : go 6291456 534773984 1020219679 = 563821568 :=
  verified 192 15 534773984 1020219679 0x219b3c00403cf6f13de7abfb1ed158723ebb955115ae1d3400c183bb0dfb7c490fbdfcaf2c7565da38c5d1a92cb687721b4923922a921bb815b66dbe1e0fd2b42db60cb013ab5e5a2750e9220ce10a303c63a3693d2a5784019fc7541225ae4f37b626313679c8c53eef0e593af054d03fa3644920820a1c10958dad2ba20b242b141922242ccfd9194f85863cdbbd9228aa9a3c288b36ae1311e47d378cfe442822e165274a00a8278393e905c5f4992df1803e04acbf5d3aec9c1121057a691d3b768c26ef9d240032d09f39bd9b1236276d243d02163b3a0d86042f25e4e201c6cd3b166ebf0733bd2dfc2fa3c3442f91ba5d0ba84e1e209fd7341719bc7d127c8f4914621db33a1c76bf19b4204634cabc7019c7bd6c0e28791226421d7c1f86abcd07b1af0a2989b7052bdb91bd27d788681f06aa842a9422702278f5953678bc520aa74ab802df6d192b85a67730f61baa11e1bb6b329f6c613bb6642815153629245502b419abeeec240735c7191b19922c5c5f3a2950de801ddba3602bb775c63db165a1056839df3dcba21029d5c4573c80703c10a15aa019f156d326c28dc817506d1636e2730c2ee52be824c0a0791d0778e91ec6f0fc02cfbd5b18a6016a00633bdd2b9018cb03da4e19208ab5d311aaf36c0cfc7cea304db7e830ba2ec12a78631a141dee7c14a738af04d467bf1eccc66405b09066060a94c42971814727d3d5bf1db58ccd3365251100cc74fa3ebeb60b307ef8392af8dd69095b4cbb044db6e52d547f33398505f1019d8b3c3c44861f28c3c7b4301b8178178f9263353390172323783d0ddf11e51f6f8a7f0adff2813870befe17a842dd0639df3a2ff172e901486df118face2a0d578ef419ec962a31ffd6843042cf7203ae22e2391cb9c22fbdd270199274dd0b4e3f7d027b21ba300af01d0644f88604461b0835cb46533aafc05734895ed52c3c1d870c9a01433c67c8b62bdcd1cd159b4b423afe1f013c5f9d731f62ad170ba427eb24c368a315322a0d382e1fed32a1ea680ee587522196b3dd25abc47f34fc490b3f3d576e085d74f815df75763ccf511f 563821568 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg224_2_86 : go 6291456 541065440 563821568 = 574506333 :=
  verified 192 15 541065440 563821568 0x223e455d127fd957282a0e1006448a071521d0361839cfd13eb870460789f1f002d29264294520951f5a7c3137d548d90abe15471da726af2b35912b00d831fa01e3fbe73b24be090c72175d2688643e0db03e693d0411bb3207597b3ea3a6a404fdbf540930305025ff2f03062fa77138680fe10ff23df504b1b5f00704347c2b4d0dcd25bfe9c40f58e0d62d5d0cae19f240281345154f37d2d5c540cf43011ddffcd9194883e911d70ab2037c93012df338d93f1badff2bb0911d161b6954191fdf613e5406920396c344278075a207451e3f2d3c5e7021d3cb4f23e5936b35c899b32223800b3040cb3b1064047018b240431916fd3225ea70d615311bc90c43456d3a66e79409a7fb6829edcee112fdb0ab0f9d4325137fae4c382c77633c6d887c236ca618361d88ef081150ce27e3b03c1859144a2776542b087849070c41cec203b268581670b0fe1d78233e1d545b4c1cac5ebc3a92f0a90fdb55653cbf84cd18d41b77106c495a1fb3b8e736060882048179ed2301a867396065d639272c5b038328781692b7ff10e8f1ba2d193dec0268b76a1e5fb4120d57d9742cfb58ba2fc8b34305fc1a79301252b30a4b14962a36c8912fd7187a15f9b4da0b84b6e8037776bb06eb48c215a023a104ad6d3f1cb1421a2dec26f10daf91e206e7747302c4a89403b4737d39034d2b1b8255413859f26838d02e9e26be73cd1e2818d232d4e72912856e682c04cbd937e8008627650927030ea95a0d8ab2463780736b1f7c6f59338197261baf792e061a177a320e019d22b53b4e083ceabe3be25f12401bff2c020a7f262b7d94633f2b0d6309b86fad31ad7e323a5b9af00ec1ed52025b5e333693984909d0cd301e4fd947119ed16b056996a0127c85cb38be74393d52eae115a863d43463a98236d39efb200f24fc400d7bf936dde534376d88e000023a8d0e8dc3272feaaa6d15b6b1101980c4e43bf4efb64069512632eacc7a046b759b3493e7753dcbcddf36d23c650cc2ba4e1056235c2ef7f9bc2d39d0b22aa0580c29412205280f0fb3021b9708008433e6075fae9b394734a7219b3c00 574506333 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg224_2_87 : go 6291456 547356896 574506333 = 119188774 :=
  verified 192 15 547356896 574506333 0x71aad262643f447110a2102117d07e82b15a4ac33026bf7222d54ed017d6cdf1ca12bc9008bc02022dae50412e05b3a40f8da6304cffc653ec66ba118813dbd055bc5d223980b9b2c461e7119eeda9225bb8af21e198e9712edf0f20a8fb3363a2780a6330078691bd96d8635fc3892325cb578402a89c4183dadfa3f74b1fd3a73a4c9102148a81d9a1693392ca1da22fa2ea10905ea5c132e06600c11d5a52d47bd363f1adc3e04ac9752001c1a122864747b01a58aaa236bbaa6312788f5172a684f277d0e0e35ae40080dbb35e3275f3cf003e0863e1bd24c4819d706bd094ec3893af69d7d12a36dfc3df6b31401a17c9c095f98d30bde82ec2122557a072291e623bf21c608abdebc21517a380925bc790caf524021ad23672d20c8ab31924e2a1e4239211b97ff6d2f1d7101379a8ab02330d42b095f97c924c623d90e520c7a3e7681bc069c278e160403a939b4aa610526ed1c174d7e4401815f5a1046881b105a4ad20e1b3f7b387a96d6268af3e92f73647f360cec1616e3df7e157f144416e6da62387a6ad2172af1c602bbd77f3512936327b77e5e3a28b27a2bbc84f92fbbd0dc065ad80b32492b100cc8b740275277730922910e03ba51321280534c40ff86b0346b41a03798c88e1bea4d253e1611ab2964e632370ded623032768628f984ff0b9cdc8d29d0618e37edff1b1c5b32b626e8e1b108a0fb56290fa0343f4dfab22384ea352d2c7e02040e23810cc89e9c0eafdfe839096f540fe188de3ed0af2912401e102679f2f011b6f8c30011adbf3a43cac7265f04a526317847305feecc0dc67e181b4880ff3bc0dbc60f9c74e23049439330fa39db3410bc6b13d94fe514cf49363907bb5d128c2499106896db22637af004cca0bb2c99609b3c26fd731c37bfc81efa0c89255c2071070117c81280bcc14028d9c92e6bb3e202160fbc384208bd20f6c0d029d09e172d6f3d7408069c651f37cae1361387911a3429502c18f039139ab5f42e0802a91280652321c9875d330dfe5436fb84612982e4d025a30ee21fb3ff602f53413721b4a9c51cb14e0014c4510c223e455d 119188774 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg224_2_88 : go 6291456 553648352 119188774 = 998783445 :=
  verified 192 15 553648352 119188774 0x3b8839d52ea32e26101915e336b8e49c21be53dc28a022d7125212390b981bf5054680431da05f7b00439c571277526637cbc7181c6c22cc3754def4153a55da364a7c842c7c214c0ca20b9202a79ef210fe88f323bb06f442148efb0c1bc9ce32b59f5707467a29233c698a256bcc1d178b072b215619c109d50c7517650e3614fc0f6f02c9f076147ebf67383c373e2c5bc5a40e21644a17bb25831d0959a813e04d9212c9a90239675a2500dec7ec372f6b1703e67c66331cead92475a7c228767aa802989bc901f47b5016660d611b69a088199d3392409dc07c08f437dd05e76fb02b5b08750df94324150d35f103164f17070dfef819f041131025458f24ac841f057715020eae41391d2d742e19e446ba2efc1fa10e5173461d1a821e365f227d4042a1ce2c826ea10138529e0e7931b53e040e660158508d26b00f100ed40d5923aedbcd02a10e0126256e6b12e02bab04ab3a82298f16510b631b66396a55670c3ae8252e76cc790f20f03a3fea4e332713c2960f4b56fd35fb782e0a7662ce35a52d383fbd536516fd1c1d2675c40606fd73670fd7d8fe12a029143f80edd41e5f3d88235b901341d4c1090a9f64e336c78d130ea53d4321484c581434cc5301d3557a259e9fed3208ec2130d3b0b72bfb56c908d271943aaa18d13e402a180ae2d4423f8b05e736c719d13f1ccc5340b33bff1ec9058b2f57263a37b560141692e2b10d2392c6009a98fd05a52a01216becda331113251fc5b1db147ae87a1f5c288b00e9618c343a4d9c20ce5a460dc5417b083206d724322e302ba24ca41c7b71981ea8c4d90348e52315db602630be43ea27e7af80029db11c3c8c54a431d8f70600eec90d2482b203078012132bea7afb0dbc96fe2e27db2a0d3ea10021ebb89524d0bd6521b4168b185bc6c712aa89d22c3be77c295d73261025a57132f631692fbdae471efa8137304712cd0983d2d12d3a047e1e3bc74534e5f924185233ed20ac53ac19a276051e5b0c0b0c15c7561bf5ca8533e54508177d40f729c673e32e306f300eb0a8402fb56e8d06271ee91953464719cdd048071aad26 998783445 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg224_2_89 : go 6291456 559939808 998783445 = 1122744178 :=
  verified 192 15 559939808 998783445 0x42ebb7723d0145302480a38c3cb57b8940d50042032fcfaa196d945b278bab283adf89701c32529d071c2ebf08fad2aa0e94e0d80f1b2c161ef3585a1439a98e01d9ac8f0bbec39e0ee9916925e79361398d35c110b703172209dd423495fdee318c5e5602b5b0b129a06ee434f3508b02aa01721a49894736f157d62c229f7837441b1b35f3a9ae14b0f8fc259f8e953ce39cfa114b6de20c77e42e047cb1c10ddae26a188b3dfb17b8557d169e378a00b3b51729c8fe48101fe7093313ba993eb0aafd1ddd61522fab39a21ba1fc0a1acbfa831d45febb2ad2326112d56dad2ea0ca7825f34c623a3f613b1d195b5342bb41f3315576312208dd1122a4c3e738b8e24f14aa9b7f2b8f8d391c9f3de4302d8eb8038222a91457442e16e4bc92022eed2a1725b8f7348214fb08e6bc1935571d16334f5f4a3d0da7251302f32e32d7ec0c2dc8cb0219b6a9a340d351b801f66670309ae35a076b88d52d1c0f9a0db805e90ccbbd7e35f4310531256f07269b2d733992707c37667fb3194544ae295927551717016b2adf3828086d5ec215a889d715d1d696199146e64103514f0ff1d2bb20d2c5c33f0cc091006291f50581968b002238cc0469324105e5393520eb72a604d3de9e081d7c6d09f9f76736f238831c964dd205bb3bb537a74c4b230cc3601cfce18a2a24bcc116aae1500083eb0028f99b3a0babbb1f1aa8275708f34db02a07234d21c84fa404b4d5ba3dae40f23dedfc6e40ac18370f9eb18523b4302a261e31b4356e3ec425bfc2bb3509900a2390b1d706c4f7732c21dccc416175c71d477ffa238c026b109df43f15950d7d302ca9922aaa33dc1cef219804d28c4b0a9548c33f51e6d80b690ae9358bc8e80a226114269974181474055a10d2d3b937a1c59b09b5a7092a5786a41477e8f10e01b63d275a99b3365d3bb92133ed8c339af2c033b4323b3cbf8d5401edb10a341ca0fe15e3885905ce5b992bbc56ff1974de4704ddbafd1c693d8417e0ce98343c651e0c4d647a1c45fda0110e831a0e2c3cfc0814b3292c3853662078f536282891ce3de187e33f0bcb1b3b8839d5 1122744178 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg224_2_90 : go 6291456 566231264 1122744178 = 769675965 :=
  verified 192 15 566231264 1122744178 0x2de052bd2881c7373b9b7b4601a5af971ac211062733acd2106e6ac0228772661928157e3bf6f67c280dface2daebf0b2bc62897288ea000393722fa3b3d14832290a0b82bfbc90011c6839e239b6b6739ef519010a9c7253f9ecd010b818958170d7e47125f7e55098b6c9d010262d2084f3e5d13f39d3427d664ee189b7ca7240250c00f5c9c603e312f7b3999a54115c7febd3be3a3910e4667fc30bba7fb09473bc8034a4e35148de9412c01296242f43a4915971b5b0d55e76d0907aa002b1907c2202267a81a93a2114101897e40c41a572fb322f812b361db2703da851b8b9da2323f031a33da7a442d0a5005140b38da01803ef32f3e27483bc85c71007b171134178faa23cccc913e1a1ed73b855e1513053c2a430bce071125ff4f1f8bbc210e8bb3e703bd9a9904261c502f91a0aa0b591fca1202da002b9901943fdb5aaf1d15c9ae3a7f66102329addb2b595fe8344928181019cd70279b1b95248c4cfd1168ded405beeb1d051e38d417943fc21a7df5d01b8813e708254132437d4d0c34aa1601052353c3069b587728abe9643f68396a2750c82328e555b536952b2e162f638104eb1791393e35782e26f446343d8ca6314f54b13e16e89a3b25ef0b438e68bd16f892c936eda57501dec6f2168f93de09d7580f2843c766300bfca8104913ab3e36d4d62b85d5e1392f5a8223b30a80390e2cb711b90bb513e7944f047a1d43144eb3111c5fdf441e68f97e07c6a0ab398a5ce6335b4def2cf6720507ad40ec1d8e51861ddd25c9419d52e01f54a7a62da12c0c06dbea2243a77ba5100ec9b71f676b0e21e470d03fd4707e16b16b1000c9265d3a691c123320ff8604c549892bc4481c0763bf99385f33931656cc9027164e96368a55f90e402867162090d40137ccf822e1765125cf5e76051243a2382c499c3a3477323f454da53c35199e32a2c41f3d6f65e8214fbcc823f676ca2c1122ca10d1d7b520d28c47052957dd16daf35a045e772f1bab03452a6b281a168c066a3dfb6fcd0d139af01ad8d6ae163fb06710722b58432fe77d04ef647d363bc1e8061ec9ee42ebb772 769675965 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg224_2_91 : go 6291456 572522720 769675965 = 400058692 :=
  verified 192 15 572522720 769675965 0x17d8694422b22fdd1c8cba2b0401689c1231926d359eae8b0f10a32229c77c7639198d7331281756370517c32bc979d93db9afc604cf528f3362839d2453ebe12ada57d5130273c50109d2bf38540d89397634160bb2b2d529c8ff0e382e3b1614b3f90316e51fa81e2a65d04122cb9a0db89cfa24c5dc6c40226ea619c8495e309ccd67170925583f3a6dba0724539a289c81eb15c5ea9518ef46bd3fa8773e24b9df0f1756a63d21d7726c2ac63da12e3a39611a4876700f0e3a89156376352e497dbd070997d41672f2e73f6b96eb01c26d1436f64d6e0537e9741a27625726940ecb09bab30c17b6016c14c6a5a52827c0362ad4a1c33c0f1c183c33b00836d5e2c41cc6058216f4a12a42f38176421e324b15b036da0a647a381ba3ed382f6bfb5d0cac0770234c6f030e85c10a33590c68120ad6ba29450fe14184c31940e98ac81d794741192f2439174187ee026a556e2aa56e4104abd64d281ed18a0d71327a007ab5432aef1015210d4e3b17ad8ef82035f6530ee19eeb41fddd6b3a8375750ca611c20c7ae646126f62c40e06ae6704479bd51649576037432e77298b6e760daa65b234f620841da9afd8134389460c730ca016d8842130a58e794209da6135af5d820ec021b3087a713838d295fe2bfebcb338271a662d6e53cf294df05e071225cb2f3b51402f759dac315d0ebb22e664ea0e47fb5f13f93407259e1e9f0a3188321e617b6726b5843906451f0d0b4b2ac7371a2543355896c93813928b06025fdf3ca40d6c38e1cf8b15be3ced1fe7b32f0da774743079216115608c87243424b40e4c241a3de160370ab66ec32c9b27c70fa3fd9f0fb8ecac18e6a78707243efb13d0e62112bf1bca2c1d98a51752fc3a232d50f0430f187b0210be1a383a605408f44f490ea51f3e1b8e0ddb28f2bc3e0adff47b0d61cdf73975b95f14044d582df603ba0dd0550c04e4b5ca0f5ecba30dcfe622370144f0350671150e2e8fff23137ca626af731102f9b49f2705e04f2f65b7b0109f336b0b0b430e1ba4f7d21b36576c3f0413593459e93620655e3b2954fb221a9c20252de052bd 400058692 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg224_2_92 : go 6291456 578814176 400058692 = 985736643 :=
  verified 192 15 578814176 400058692 0x3ac125c3353fe01b0e0c3e3200e72c2f2e1d227d303ee4b742befbd32b0120992b76a6494578f96d452c8b560c42264c4033eb052d0ecb0512e1d1f31ab9e57941b162b53cd8b643376f4cbc42979b7d0d236dfa0b10561a236aaf28424f2ca4262dc72309fccaee300d92b100d17d3f1cc2840342d38a9b202efade08de5432443fad6b3d7b1f911939a36028dce89c3862e09b11ebd406327da89c1f34e01236cc569b1e110a6f1cd28af20f401c6b1c97fda5244ba8ce0a3f38400f81fd711e52748a158e822f05bced2d0de1d3ec30b37bea02daef2e10a7d06b2a1d1395291de3042e7696051b99bb9507bee29d08f22af43b7bb8333a0e445907fc441231b06fb207a0276c065d1c9b22eedd262c5839c21914bc882dbb67ac1abea0cb44cde73008d9f2ce3bbf7b7d12d32f3e1d6c35c62ae759120ff758c90851fce6272c81684507b8ff3e7df69127d859cb0fa2a8e70d9d652d023b574d04e32b731766fc1314000c001f4cd05a3a3c343b294a8c291eb223ba32e14b271d0273e20b189c9417cd9c830aeccef504ebb4bc24f6303544e921b5044fce311e754fce06a8b02635a7cae6326650eb2f4def804186d983042778073b4f91c63b98aea806e70de904eb93722eb352ad06c3915400ab48fe2b5c80893e2260df1f917fce1c69b56703cc2ddb0d91161a2405af2c440868681f39bdba3f7b2dff20a86d8f1f2d9cd11df3f66b1fb828351c1ea21e22ab668235a325bc1a8c483a393a40d729a9e228123029b52fd77acc246df92226c57c742e98431e2977239b20ea21a11750c5183dc0c0cd3045c0ec3a8977241d37b67e0696eb8017150a5013478c670752a32c3d95b2ba369c73402fe3f9cf0e2f2a142ef003dc2370919e0279cc4d241c201e0c32cd1b1dc49fd514995c3b1c53722d19a4c76c2c8410161b5bb85834ad09b52e49cdaf3d1219400ad28377188a7aea101440ac0e36445d046862df2d6058cd3bb3d8f0088552a20e7c84f93212982421f01d3b3404f5101ac434a044e7589021bd0b792805115e3b0fc88a3e33c73c0ec9ddd10e2e57c1405b97c117d86944 985736643 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg224_2_93 : go 6291456 585105632 985736643 = 302373385 :=
  verified 192 15 585105632 985736643 0x1205da092ffa65fe24b558c13e4d29a61a6d971c136d15db44811fd53c13f34b0bf889880dc920e80f48f60a3daac0a534f86b543bbb21b101c8749403a57f130437599c21c7bbe8169ae9fd1a4956000a2676420f8b3f2f19fd4d3b1fed60c234072d5c3714f7bf1262eb190e39a2740bbb742309c8f4fb121c526a258846872e5087c33d61b0f110078a031e2f44142e7a60362d80a5510e6b88962f3070a51c4778883a54cf282b52d1d01fab32991785ef9f2bbfa8432cfcad6a03827b06344714093da237db3f81d4660fedc0f0295e60d1176b249042e0fc8b0d332d6d07d8e77f0271afee3ca8410d1bb9ddd40e35fb200ecd4d1f17410d863b1742f50f025f191d7e22c127622b0e180643013422919111c7bdf42208bfbf183587cc1fad74b72980604e16c4d7782527c984374614901b13633034c069da22a7269f05d77f2c37e2b07b19dfc6b910f724f906348b9600a9260d3904716803b252b4051d780c2d3ba75316949bed2464a3d505111c7122bbb41140fb0d5b25b027e9042b8c3c3ea1386f24ac9f613f6bfde94134be684566cdce0286a69311e4a9ea2ad3548a0e3fdbe611933e610b5485db247b87510fe228130310bd974118c1ca41eaa3791877291e173a8a333ffb22a9240f78ec021436b10b237e662981a5091c69db4d2369c258260364a906ca3ea230451cbf0157b3bc2a0c08e14320518234b7a15a0c9cbee32184ffb41a83bb1b1d8d6914393e974f108a6e9b1fb298244527f9592e00d1e44255eb6c38f5608f19f2b6fb11b7a9a333ca39ce1339a5eb105270fa06bd6e5b32dfd18f217e9345289bfe8e14b5653a39250fc6309e50a52d7de54402f5203a43727e4b127c87c6146c7d4e38ea7c98218d3bb917d4d50a11182fd025326d4522d53c6c386aa0bc199c16d12606a824171168b30e9ba715142290243dc922473d46ee783c97586a019a7c411fedacc542e494933db2e9d84200acf2446d13e02a18ad7f122e959b38f680e71ff3efbb1629a9ce401cdad908e931ac172dd4c21517eaed3803ee3d26e827b22266ea913c8a82ea0d2961723ac125c3 302373385 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg224_2_94 : go 6291456 591397088 302373385 = 305096773 :=
  verified 192 15 591397088 302373385 0x122f6845127650e834464af7354078281f5700a72b28e4674539e1bd09ea27762481799915fc09a40c3c383144131a5e1195d7071403e4473bc4312a4541525b3d6ebe0d3a2ff94f3a40527c3db4f0ce00f20c4724b8389b1fc2ecc20c8f1b630e36c99403a5cbc71d0d730b20e4fce523de318705bbc79f1b7bd0480a58af831b323eab215bc1890ce2b1cd276668ee185bc11a21401419032a32f808fbf9ea21ecd6bf00c13b23359fa74029a73e65290262a83bd3332126289e2c3a2aceb71550967e0015ccc835f54b7d2849fe192ec7908a4254985f1ab5021543cda2df4587e4c910f970de3b0872692153ff233e8460ec02a022b02bbadcfa11a83a9c3316995715eaff7f1195ee103dfbd7660888e5c82c508efc01c709c70f4e61a044fe97bf06d2af1c1466b2021da920f43e91b6ce1e03c385411c7c22177ce50829b2d35b0224738a233894e13914366e127d361511d992b40dd78ce10c654f860676ec553fe551870007b14143bc79ad081b40e413ee4d4f252ce6ee2433495009ec26763f42550a36519f3d36d8a19c21d19875405293eb404c7da746bab68b00ce585624418bb12702144b32aeefb908f6dd441d9a11363676df081b1450f204315150302110ea1dd2b514452384ea0a5ba5a536d7902440c6e07f1dbd81800bd516a81f12a1f1320316e5292c3d19213669f41338bb533330624d113f36c313c5cf1a352baa303720ecff44fabdc5080565ea2e54ac46298f2a9c210b8d04282d8a9a39c313af009a01853cb0e6bd26e7c31b003a833d281848ec2a8a16c01d8770673ce07500138050692696efe902252f634317d8bb02dd515619b3179d09e6611b43e65331149c84c018b136921316d2dd0cf0a5842d09be6d413b64650b2552013da5bfd42339721d26b14709152dadaa1c39efd209e9fac639c5ae100ce682aa0c3c13dd304563d420adb8e636c882d7010dc5890c8e7cab10b96ca81b5f7c680626ee8944291a2b1a660584251369a50fbc2c4c040953300717dd86360dd78e245e79f700b6a03911eed0f61fcee6ed059d0bf91ff1f711404cd2681205da09 305096773 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg224_2_95 : go 6291456 597688544 305096773 = 49853209 :=
  verified 192 15 597688544 305096773 0x2f8b3193bc37338207881a333ae0140035e9c86465565dc13999be60c0b0d5021bb300c2ef2e61a4786acee3632ebcf0986ed962c08e5083766ac2433cf76ac38db8a7814572ea7256cfd7f31110324394bbd5730f7273c1090bc7e1b84fbeb0524c6103121a18b236124e4378e19e536c32a731992a67340315c33228270bc3e5a6388207c17c4444b8c7032b8ce59282daa0d39c654d20956d84f4655949637d98bfb275da2041297b36c2d3cfc410a0e84f83a3abd6c0c7d42c42e6856390e2cf0ea1292067c2d682ec52f9acdfe3bac97a914ad566f034c57d3427acf8b265a33cb398e65be38d16d5c0aa5f2692d63e3ec0e73d6f44642322b407fcfc13dd12e2301b0aa4515e0e0582acbc3d122a4730f0bba5b403c0a173c0cb34a022c399f832473607604c6aa3808350b8c3461d64737064bcf20c27ea8055cb88c16197f97377a937146f295c8321984803ad0088133a50e961569856d338881af369c4f1f411c42120efbd87613af099f25f779bd0feeaddf081a304f45b4017c1ee2015c12f2dab900ba838244ea381c3f64f87709dd2f3f12c60dc71e6ed8b9244a7b1d1c8b20e206db660c37f6c4f72bf49e7235f68d50116ae6ca04e7697d18ae80c13a110d384298ba4a277380a9083215ec02e6a03c0b15214717ff078922adec330aca688f3eaa0e690ae038372a4b66c832a823c50055025846dcc7de1b1b39452f30cb662828baa405ea1fa8451105ce252600843b7baf970780bb0b058bab6420f984f9391c1ace22eabc283755d9f42c182f04392b57fc476876c3407bb7900bd68faf2b8870271d5cddd723961e0a42aeba4307052748137b888129e6531a1eed63d70cd395ba284813242dfc296926fe58e800779a253b1b073c230ede85368e8cd03e1d7fc202e7e1f30e3b0ae81f8adae9156b37c3093213493be956c710549714405657123e3858953201ca881f2c83d2341eae8b262fc85a208f44d22889c3eb2e4cc6192ece8f6c063bc32729a25779317c38d8140c8cc30d46d7d1270819001b5b2896235a6292365651c91af7b95f0978bd2e1bead377122f6845 49853209 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg224_2_96 : go 6291456 603980000 49853209 = 1047526389 :=
  verified 192 15 603980000 49853209 0x3e6ffbf531b5c47420cfc5263c4a1f2f030f6478150e69b3149b483b0567cb4f40ffd95a33078a56472ca2592f2d03c81137fe5a1125489d06d061820b2f03820d695a4c11fdd9b41d39eb4823bd7b6c216d3c6219183eba2bc7ce91302a2d0b02f8c9db43bbb54007b4073921a7e2db3167d1cb01fb8c37400eadcc113746702b0ce08b4353873d0eeeacc02510a28b400e421a1a09922905ac699a289fcaa93eb6491d38a933253d871cb128ca4010350f10222c3026b51e0c923127fa511531056775321ca6342e44785f3fe25889005ec5db097f8d803b1a72cb43f999fb173332c013b98f0030ab746f25e29cb82ba57c914549d33c3526f0e33cb7e87807819baa3004782c123cba1332d1f0212f9778ca3b35d48412df4f7b1f2c67aa04ea311818a383d32df5c2ba325a17033216a08f07af7af80dd28f43120b93cb05677f4a185f57332871e39b14a61aec441dedbf44a5f9f53381ef0317eff1ee3aa2074306db89fa3e857790453bc6b510d4922c1d20d2b339c5c36d0e0ba18c3aa6023f34d9026826ea4ce72c5769e0255e350b2b2c1e341a1cd9ea26cd879229e861ff4611f94c332781e414c946b51d7ec0ee1235062d02eb0d21444ba33a428a3c2909ad7ff816eb81dd38a9e97238d72975118ffebd264592d21d763f6112ae457221e8085f3c4b901934ef26503b0360a11b3038a000ae1610302b7e68271049291f18c7a025cfd4a844f33d4246a9e1f60a320079094a8ff212e9f6ce016a05113cdbea7a073588ab22dc3db012c9aff9110293dd2296e6022908e8980eae742844300b2b253c228b250563882484804d24f950b937338e2d2ea7f047398c986832e3224f3bbf4e923dbffe6d159c4b9323abc575386f4fca26da0e1413974cbc2fc9b5ad208a35351e03a0e532e7d6ba26819d5640021cc708f03fef333409ff47a5843b26a783a80005caed3a94ca9d0e0b11a140c393a518928d533472b5293ed8bfb4437b3d8708267bb916aa27002cb6438941eada2c0eabe92220beda680e58f1871082d6d407ff0c2c3a5f74803001f8221ba0d66a0a8db84b02f8b319 1047526389 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg224_2_97 : go 6291456 610271456 1047526389 = 144245869 :=
  verified 192 15 610271456 1047526389 0x899046d3c67a0b72077ada3214b24683f213b55077a48551f4fc0181c988ce52e131681425e0d261ac5ff92326ef502158d230b3666e86f1bdcb15a33c210212a7bb86c0d87184d096e797b38d4840518569b77057eb93824fa82f90f406cc713e4630f30f8b3f03a680f16232aec12028ef31f3c05f3354306cefe3d8d92913441ef0e320ad46a30f9aaba3544935d22454e3e212f8600295acb773bed79023b455bd024b96b891ecb7a212c32702f28939ee91d4e67a6237edb463e8edf003240c6881781a52c25b876ab363ab89d22636dfe1b2da58240a5b9f7360d357f06841b353c61e54a08104af50c4fc75948d17715008b9b7f14905b9047c3fa063e998a28378c363746983a0b409121b926cbd5cf021786de37615cbb3b07b05c4034ad3c3753858233429430485b0597085e5e612e53044915e4170729e67e6221f9e2eb385c24fd2e18f809252e9f470a51873223964a8805af729c0543d53b3c6fb55412ad0b1f088c067811ddfd8939bd74e942b5e894469a1af6281e5d9505a9a3ce42b6fed808ec99cf1714dcd83e10969b2ab05b8d1084ca281e2a2fdb3aa748ac076aed3503f2b88c059c131512508ea52a6c746e4836abb7446539e0225ba54b04941846385a453a24223f563335560d057cb77338d5bd8a015ab3a2265d5fba2335801d21f219020627d4512a0cc6650682bbf71b7807960cab66c548517fe8111fd7f243fe4d284601f56e3f51ee31364e7f8a47117503489dcc28253528100b903b17222ddc8d25f72fea09a90a8d46ab8244076fb50647477e4d0b7a99674802fa1530604889004f1db1168e0ce72638356f34063d3d1a0d70f412cc3b95303f29d70b26620a3956d3f339392d4d1d2d540323f61cf23dfd126c10d3307b1a81e467166d94cd2672102843d5091b456fd230387923d731a40ffb313a5e8138d260a822308456051050e21bdd860f3dfaf44e078fa7eb1fa69fe70ee9cca914a8ba4019a6963b0fa1749319324a7b2fc9588001413e503e21e2c30f2023fb09d4059512434d8206f3d1f6461a09ea1919714f0057dba62b7d254c3e6ffbf5 144245869 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg224_2_98 : go 6291456 616562912 144245869 = 205412703 :=
  verified 192 15 616562912 144245869 0xc3e595f3691a034240e738238688b781983463941de8d831025fa8d1f66475a03efb05b35c6121614f3ab023d4241441ae7325f47408d482c74407439f0d80433153791114445782cdc80e02bdde9e231dd6796364ce0ee20874549133cdea31c85828222abe0da21adfebd14cbcb0839e2ead240ffa14c4612ee73083d007e1c82da411c50e01320f42925401e490e451742c815960bc413af5025304a219a08ec931d3927be8913d277b4089059f63a0e44af42d9961b1835228e2ee3d6434277c4640b08f2350ef27f7d309cf90f326ef9862cd9adfc31104fed140a65581c44182e10adb91e0b9f3c9320646e343cdf93eb258428970b49205a3de100331acf17ad09bb6d41175453b11b35837431c8de262d2fe3e30c6bc9ce11f609bd3d16dca948b3007c0d736b6d462b560d1dcf98db05f7142b05a9f0113217ddac136fc320459b0260265fe10c106c0dbf2d0c26ba3fca05261a8704133946ded403edf73e48ce0c962472d03b3870e0ae0e2beba2436b45be2c7ca7fc2f4ed5bd3862cef719711b8e45a8563d18f28e6309681c7a07194c9543fa377c01aab3691d4dc4d91e85d3ce023b6545324a7b492b10705b1effe788018fe26d11f62f1d048840ff1be6f7eb42cbb6a11191bf3914c634e63ddb15783b65bad12525128734c8dd3f075a356a25b810c300182c8d1b242ba41d1308962694f99b13c5e7c708ea389d05eb9b733322482205249a94306558c50c2daf4d195518e229088ea01a6e85eb12761d69346fe7ad176a65e63f6982a501a8d90d43147f632f9e299904d7e0e245efb757489d20a93dac4c5840b7ec9f1487de8e2a93235130878ee03de0c9f4014feb2f2fe195393a16e8f21307f9f542b9802231c1955409a71a2c4346705c28cf2dcb400b3c42328746991e30c77031d03c580bf45fce1358d5e930f5231e2117c9ba1bbe6b2445b632a2289da86a2c3c23770f08bde2348c9ef80e1942ba14f0315e2387213b4933b3602006dd9d057725da41014a88127b9dca474ec2852f37896626a51bd72bb5fb903247f91c1953ffa6307410123d7701cb0899046d 205412703 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg224_2_99 : go 6291456 622854368 205412703 = 460640694 :=
  verified 192 15 622854368 205412703 0x1b74d1b643137bd5126263f0127a531b2f6feb451742eb0245f201644016a3f73e16c81025b5e3c62fb0248c4ac904db47ceb0ca303add5131b9cdd003e5182f0f0ab06842efa4a5222263e82972ca5e2ea2e7ed46588e880d6cfdb420aabd712609e5831fbd84c416102f071a6838823ef3ffe01060af0c357691d8472fae2c35b783f30f19b914118e267e27e59429165af7cd03e6b8243ba9b09910e3e529407b2a1945303eff2582223a1b4962271458dde017f095a92ee38d9a31fe6c2c0e3bb0d115b7458b45ae92f70df4d58617849271004ca8504a15f49700364e14328c05be114731b311e2260601645d2b2bdce7693d2ba3dc3ebfa1bb403493af333ec2a4286858c00e5f7a0823832e75466c955113c862351195647f1b64f0022296dd4d134c203324a4033823947cf93ffa2e14225fb3b4080efb170a759734465202c11f6850ce488dc185146aa4f60202c53734b753970e2e657a30e5c21f413c763c32f5711e041fb436210df0532d0aab502d1050ab09f9296713fa5c480ef30fe436e924b0203a233e3af4be1742332f643ae565680e2201af0d7da8580fbf4b2f29d327e12b9bcd213499fcb5257c988519d452422d59b57a47661ab81dc62a6f46d6e07947e617cc18fb24da0b93a1a219182b762600550a257a635f47ee912f449064f72f4987f4077c77f62c33c1cc1a50e3a32bd65ce03171741527def1d9306988183419e1981bef5751323cfe8238fe674a0c1c10140a256dbc39d00ead1906c98100230b9312ee125e1f9df1b63c769b490a48d95e15e72a5448cef092117143da11fe70a00a40f4003d1cd2d14814c13510716dde36022d09409182f308bcfcbb03d916201e2f45751f2efa59163a449f036a903837bf619704fd8eb7424993891914797c226737b521a0d1662544f4fe0ee9553c105a22a60d3eb877143b50043496793c2cf61db106a0482825472cad19bb5b5e219e94d20731bac43fdcbe8128c8637218a835c64775ba6c27b3f75d1e9513533bb15f3e2bd53260390b5e583038f1141f2b4bc245a9b97f472861740c580465137248910c3e595f 460640694 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg224_2_100 : go 6291456 629145824 460640694 = 264208056 :=
  verified 192 15 629145824 460640694 0xfbf7eb81a93ec7d04cac85412916a06446464d828e3a5ca359fdf7800dec7d40768ffed0e4392164465dbce4b38975e09f55ec414f2cbe81bf9596306ef5d213793cb2931c3b2e417c5e4af2443f5f7327625f60b0156013f974d45254c45a13b99140c46066e13064969143911a07415d55be911ee851505d526272f921f331524532c1af1845d19807a5742c5dd4c21da8d5c3e8c73e70fc9c41b2b296d0f09b72e823fd3177f164e28862300f13430acc8df3f38294640457248236b7bd50f4386ca009c951b15efb3e92c265ad2194449b72bc3a95d449575512d44352e3988b9b0001a2665209d859c223e552203a6b5270ad455f536e0922431cc270d01688d7a36dd0cc610f718431b77651c36f6f1a024546a5747688d2a498524f120dc66302ccfa6bf4747d95a0136880d32dfbb03237055f6489c46dd349c9f9b482578763633bf81271dc14a0433aea147571e72113f46520e75f65f03a7fe400f0e385b30bf8fd121c41b1a1855e72c233b7fce39ef2d1219de67f527e41bb70c1533da128fad314ad301513f4e51e41d45be930a060e0514834a5d1838e39f10829aa72e65889031f63cae02796cb33dc4975d29cbe0c1496f0ba42f0943e9306df3063f520fb02612615902fa3a8c1f97a897248f30752ea996b93bb88ff4279cb3910aeaf21d065bdecd373cfbfb42782898303abd582f80d95740a6361d13af1d56440ef925358219502a5f7add124c812d0a1a03cf427655433569a7a61cd4ad3521c1fa8b2eab7ed94b0b286b1bd0d0b33b04a7d31fa922c2071151e440e0b2780ed5d8f61dc6a37924bea6a942d8d1a3329e6e3c02ca434b48912cd7473bd9070f144dab119b4c9d26276b153cb03c1323423b394ac65fa13908525c38229f5b2d3986374892be2b1471b91c07d3f2b918206aac088b5eba3e63e73941bc9f0712506d8b1d915db223aca5040186be1f0bd10cd716c55397013bc43039f7b6b01c70ff4b10930c23245046db447f389f11dd8ff515c2e904460c8a2a11e1040215cd8b5110fad675374f2565289b14b24a59f720182f809a02266cd11b74d1b6 264208056 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg224_2_101 : go 6291456 635437280 264208056 = 94461871 :=
  verified 192 15 635437280 264208056 0x5a15faf15e06ca80058271503b70ff144ee11691f6c0c9802955589118fd7db31c35b293a87ceed2ab4c50d3bd1721601d56fd02a52086d3a2a7c95078343103705d708321e10371711c96b0df3725519d2d8d009a18ded4681bac03a8842fe047a9ce43b63692e14fa26ac47352a0a44bcddbc277ab45f28d21be50d82815242a1019e48886c984ba80bf918de83a346d6078a1641cdbb16f8516b31b333de34b97f1a3e349e833ff22ecb3ceaffc60ff7e6a93ae854790570bb48022a9ee80fced16433b22f8f0bda79f317e31db22fb9211c299b179111f2a1c604f9d58f003cb9cc17e9562b44596c702ed9ad35139b34c4419d92bb03cc1cac43c3aa3401aff0832ec5f35d0672f1e343226d4e438f893905d755453a7cafa00c1e953631a744a71eb556893a7c3ad8296c146b166af1f3495082333cd8206d1febacf831e2dccc14d33db601914be825a7b3a625c8bbd83be2de4d15e5e2eb409c49672337ba8428088bf445252ffe2739e0643c52f81b06ccede8460f30621a1baeb240a59edb20f6ba022c0f221b20cb360e4981661014c423db3e7ee52033b227e418399e0e00d5341735e52f2b24e45dd70e730d00191602b447b836753bc076c7463099500fc664ad01547dbe2b2073d71c3734bd2ef55a7f189eaebb4399a7a811f7357930ed6d813c7e6546239761ca4bdcd4dd08f5120028420fcf4a61ca560b4413b0483bbb2d05632c2d2a9bff8623e13dc13b5b01ea3d0b85b94905351713f227a024fb562a1d9541f50df5561646d6b3090af0f1de2b15f6fe0bf1dc912001d056048fecc241a04394364658b2208952a329ed3dd64436d40640d809f30e03614c37d1b8973a70819a00f473e4068c341f229f06354474f9cf330d1ff8156d0f5505e92c3a07cdbe1a32aef11422492dfc38eb8a8730feaa0d1339ccd92d133a321c17cd4421a6330f057dbd35029b44e11d9f21bd44e42ef03b27252511e8aea42e3b548614277e85185b948a46cd12943ebd6a3c2bd5e66d3ca8ee6222bdd79e35e74b1f11f0eb993de5aab601379334416069a445696f5344ed64630fbf7eb8 94461871 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg224_2_102 : go 6291456 641728736 94461871 = 859764815 :=
  verified 192 15 641728736 94461871 0x333ef84f40fdbb791609a91302f457444bb6acce0a3c4f230bd4b24c4ca53dac3cadcd49334ca40e1f6279c74911b18e446cd571097bab2d3f6da6ca1bf97ac42bc00b5a24ed21553b3ba2074397d9b43fba439141999afa34dd452928193976207b5e450c3fa8e01b39037804036e52417770a4442da76426b59f3e3c99bda447f0c385355400001ae0bc2a03fe6519365795961057c2303e783722278510472e0ab1583ddb43974854173e08972b6e2580d9b80e341f0e06cc687f252fcef83a3d194b1cd4464c33d71dd74888cbf716ebdc891b40c4b61f837bf123d496214607376f092774601170bf6946b30e0a44a41a7219adb25722eb2fcd0bacb98b3c35feef1b438056452d9c0a0cad167238bdb4b025e4a56f48d0ca9c3d676b8c2e3282a70814e69b22c5a2f80c5d0d9e358a5c22081b8c251c618ceb4b901b924c5dc5b83f8287a43ac873c113dcdb841863592a0cc8da2b4c9cf9f51d60a6883dd344f61882b1c01320feef3678e8aa25ed2e280f2b555c08d3c71417377cde25c8af0e19b82065027e5e431df18aaf003e1f7621973c3d021c8e1d2bd3f3e70c0e3a673d85321e31ef01063dd522983fd5ce8c2a5353bd125d93c91b9314303d84a998068ca9280d1ace56324361921478cdbb23b95fba045a416e189df717206e216025f3e4482e2062d20957fe252c2db7a20d91c9521aeeabdd1052f6954a83636b3ce1dfa406b013374c8d586f052fd23b0d80c916198c98d50c07534d1ca2b6b9032f19644aaf9b81409009df309f078f10476d800342952637720c4424cf90ca13d8c33b1235d49f21e88ead3483287a3b234b7d2561cf82019fae9848946a032e8068483a9e02ec4b29c43c2a6a68433b0f5bea32b9ce6a3ea8282c06dd110d36d1aa340da2f9ea17206d991e46fbe84075269748716bdf047b303512c23f2c01cfa53d1d723d672265c484050db2072e07f3941fd3a966102a0f350629191f2d64be5f4c783c3b313adf133bbb830a217b848744342d914b03b6984137259e470fc2fc2fe2deba30da7182321408ff2c6b8bdb2e76071d288bd7c505a15faf 859764815 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg224_2_103 : go 5472256 648020192 859764815 = 938066963 :=
  verified 167 15 648020192 859764815 0x37e9c41307dae8712d8ba35810a4b55a0498d4fc3939e35f4a7d80f010ab43d70e85455b2ce9bc283eec4f3b471491d34d2e4ca34c48df371cced45c32cbb6a718fe57bf33630ab14c8ad1bb115a85d93b69a6c321f7e86447b9d1cd285b7855282474313eb9fd03336c5bba27411fb741b1fbf93f79f4ce39d2187c488776be0bdc6a7b034a469d2e863fb81716a3ac40ca9e322ad35cca44c5bd1b44409b1c3471aa902b0f48ef17e5ba763a9b67682fb73aa42af4b0341392829818ff3593329ce1fb4da014fc4324f7643e29c0cc3ba56acc27c8cb661cbc76a71420434524a461a84beb268c48c675e61f35f9832e0d28233f92899a07e63c091dc220f731f259691283cee604325f9c38bf1a603792936135ee60c8022e42fa18498599379d24a92636c1d3021b5625282a48db00b9b0d43b16455c44e0c63c09551acc437341de2dd2c54c16555e73102cf9ea2194907201e6a38c3ea05f760a4b5bee42674ed325e8550a3c6d766f409b76da13d772a735c882ee453486b73b8dc384066274410d073708324db8151932f1d52b3a4ce43341211834b94ff94c42b2643ed68e3d40f44e8b4142e31c4d1ff5bc3fe7b657327851d62161eaca03c31c552d01d05b34328ef4055e7c070a53352a01a2b3de26644b1429054d6a02e5b9db0ade58d045c991741909990f1a8b3ad427ad76ab0af9c87d000947e92a3ecf212ac2d1da05af81cf0840c57a0b7424b10de79d5a2c722c661400ba850a83351a06e7e1132871ec4d2e30e59501ef3a8f02fa942e3428866738d04b8a2c06dabb212ae69824b31eef14dcf2760407e5202428533223400d3b10864345445a29e20f8c2e1437682a8b2f63e67c1bed4fb20c02bd45424964ce206e5a5e3c59a7920c7d99f4424e5d3f4a19a4fc43cb747c00235e9835a9f89029dd3fb0333ef84f 938066963 (by decide +kernel)
set_option maxRecDepth 4096 in
theorem hit224_2 : ∃ t : Nat, go t 224 446 = 224 + t :=
  prepend_hit seg224_2_0 <|
  prepend_hit seg224_2_1 <|
  prepend_hit seg224_2_2 <|
  prepend_hit seg224_2_3 <|
  prepend_hit seg224_2_4 <|
  prepend_hit seg224_2_5 <|
  prepend_hit seg224_2_6 <|
  prepend_hit seg224_2_7 <|
  prepend_hit seg224_2_8 <|
  prepend_hit seg224_2_9 <|
  prepend_hit seg224_2_10 <|
  prepend_hit seg224_2_11 <|
  prepend_hit seg224_2_12 <|
  prepend_hit seg224_2_13 <|
  prepend_hit seg224_2_14 <|
  prepend_hit seg224_2_15 <|
  prepend_hit seg224_2_16 <|
  prepend_hit seg224_2_17 <|
  prepend_hit seg224_2_18 <|
  prepend_hit seg224_2_19 <|
  prepend_hit seg224_2_20 <|
  prepend_hit seg224_2_21 <|
  prepend_hit seg224_2_22 <|
  prepend_hit seg224_2_23 <|
  prepend_hit seg224_2_24 <|
  prepend_hit seg224_2_25 <|
  prepend_hit seg224_2_26 <|
  prepend_hit seg224_2_27 <|
  prepend_hit seg224_2_28 <|
  prepend_hit seg224_2_29 <|
  prepend_hit seg224_2_30 <|
  prepend_hit seg224_2_31 <|
  prepend_hit seg224_2_32 <|
  prepend_hit seg224_2_33 <|
  prepend_hit seg224_2_34 <|
  prepend_hit seg224_2_35 <|
  prepend_hit seg224_2_36 <|
  prepend_hit seg224_2_37 <|
  prepend_hit seg224_2_38 <|
  prepend_hit seg224_2_39 <|
  prepend_hit seg224_2_40 <|
  prepend_hit seg224_2_41 <|
  prepend_hit seg224_2_42 <|
  prepend_hit seg224_2_43 <|
  prepend_hit seg224_2_44 <|
  prepend_hit seg224_2_45 <|
  prepend_hit seg224_2_46 <|
  prepend_hit seg224_2_47 <|
  prepend_hit seg224_2_48 <|
  prepend_hit seg224_2_49 <|
  prepend_hit seg224_2_50 <|
  prepend_hit seg224_2_51 <|
  prepend_hit seg224_2_52 <|
  prepend_hit seg224_2_53 <|
  prepend_hit seg224_2_54 <|
  prepend_hit seg224_2_55 <|
  prepend_hit seg224_2_56 <|
  prepend_hit seg224_2_57 <|
  prepend_hit seg224_2_58 <|
  prepend_hit seg224_2_59 <|
  prepend_hit seg224_2_60 <|
  prepend_hit seg224_2_61 <|
  prepend_hit seg224_2_62 <|
  prepend_hit seg224_2_63 <|
  prepend_hit seg224_2_64 <|
  prepend_hit seg224_2_65 <|
  prepend_hit seg224_2_66 <|
  prepend_hit seg224_2_67 <|
  prepend_hit seg224_2_68 <|
  prepend_hit seg224_2_69 <|
  prepend_hit seg224_2_70 <|
  prepend_hit seg224_2_71 <|
  prepend_hit seg224_2_72 <|
  prepend_hit seg224_2_73 <|
  prepend_hit seg224_2_74 <|
  prepend_hit seg224_2_75 <|
  prepend_hit seg224_2_76 <|
  prepend_hit seg224_2_77 <|
  prepend_hit seg224_2_78 <|
  prepend_hit seg224_2_79 <|
  prepend_hit seg224_2_80 <|
  prepend_hit seg224_2_81 <|
  prepend_hit seg224_2_82 <|
  prepend_hit seg224_2_83 <|
  prepend_hit seg224_2_84 <|
  prepend_hit seg224_2_85 <|
  prepend_hit seg224_2_86 <|
  prepend_hit seg224_2_87 <|
  prepend_hit seg224_2_88 <|
  prepend_hit seg224_2_89 <|
  prepend_hit seg224_2_90 <|
  prepend_hit seg224_2_91 <|
  prepend_hit seg224_2_92 <|
  prepend_hit seg224_2_93 <|
  prepend_hit seg224_2_94 <|
  prepend_hit seg224_2_95 <|
  prepend_hit seg224_2_96 <|
  prepend_hit seg224_2_97 <|
  prepend_hit seg224_2_98 <|
  prepend_hit seg224_2_99 <|
  prepend_hit seg224_2_100 <|
  prepend_hit seg224_2_101 <|
  prepend_hit seg224_2_102 <|
  prepend_hit seg224_2_103 <|
  finish_hit 653492448 938066963 2243 (by decide +kernel)

theorem hit224_3 : ∃ t : Nat, go t 224 445 = 224 + t :=
  finish_hit 224 445 867 (by decide +kernel)

theorem hit225_1 : ∃ t : Nat, go t 225 449 = 225 + t :=
  finish_hit 225 449 12193 (by decide +kernel)

theorem hit225_2 : ∃ t : Nat, go t 225 448 = 225 + t :=
  finish_hit 225 448 755 (by decide +kernel)

theorem hit225_3 : ∃ t : Nat, go t 225 447 = 225 + t :=
  finish_hit 225 447 50 (by decide +kernel)

theorem hit226_1 : ∃ t : Nat, go t 226 451 = 226 + t :=
  finish_hit 226 451 220 (by decide +kernel)

set_option maxRecDepth 8192 in
theorem seg226_2_0 : go 229376 226 450 = 234602 :=
  verified 7 15 226 450 0x3946a00019efe0004525200012ad700026e630000dd76000010af000001c2 234602 (by decide +kernel)
theorem hit226_2 : ∃ t : Nat, go t 226 450 = 226 + t :=
  prepend_hit seg226_2_0 <|
  finish_hit 229602 234602 3537 (by decide +kernel)

theorem hit226_3 : ∃ t : Nat, go t 226 449 = 226 + t :=
  finish_hit 226 449 177 (by decide +kernel)

theorem hit227_1 : ∃ t : Nat, go t 227 453 = 227 + t :=
  finish_hit 227 453 1458 (by decide +kernel)

theorem hit227_2 : ∃ t : Nat, go t 227 452 = 227 + t :=
  finish_hit 227 452 107 (by decide +kernel)

theorem hit227_3 : ∃ t : Nat, go t 227 451 = 227 + t :=
  finish_hit 227 451 562 (by decide +kernel)

theorem hit228_1 : ∃ t : Nat, go t 228 455 = 228 + t :=
  finish_hit 228 455 40 (by decide +kernel)

theorem hit228_2 : ∃ t : Nat, go t 228 454 = 228 + t :=
  finish_hit 228 454 45 (by decide +kernel)

theorem hit228_3 : ∃ t : Nat, go t 228 453 = 228 + t :=
  finish_hit 228 453 873 (by decide +kernel)

theorem hit229_1 : ∃ t : Nat, go t 229 457 = 229 + t :=
  finish_hit 229 457 25 (by decide +kernel)

theorem hit229_2 : ∃ t : Nat, go t 229 456 = 229 + t :=
  finish_hit 229 456 14 (by decide +kernel)

theorem hit229_3 : ∃ t : Nat, go t 229 455 = 229 + t :=
  finish_hit 229 455 4423 (by decide +kernel)

theorem hit230_1 : ∃ t : Nat, go t 230 459 = 230 + t :=
  finish_hit 230 459 204 (by decide +kernel)

theorem hit230_2 : ∃ t : Nat, go t 230 458 = 230 + t :=
  finish_hit 230 458 3445 (by decide +kernel)

theorem hit230_3 : ∃ t : Nat, go t 230 457 = 230 + t :=
  finish_hit 230 457 5875 (by decide +kernel)

theorem hit231_1 : ∃ t : Nat, go t 231 461 = 231 + t :=
  finish_hit 231 461 2793 (by decide +kernel)

theorem hit231_2 : ∃ t : Nat, go t 231 460 = 231 + t :=
  finish_hit 231 460 826 (by decide +kernel)

theorem hit231_3 : ∃ t : Nat, go t 231 459 = 231 + t :=
  finish_hit 231 459 2706 (by decide +kernel)

theorem hit232_1 : ∃ t : Nat, go t 232 463 = 232 + t :=
  finish_hit 232 463 1255 (by decide +kernel)

set_option maxRecDepth 8192 in
theorem seg232_2_0 : go 557056 232 462 = 80292 :=
  verified 17 15 232 462 0x139a400076256000d561f00038e70000cacf90005186c000988980000f8e500057e9e000311da000192d500000bfc0001a36b000064090000020100000e730000656d000001ce 80292 (by decide +kernel)
theorem hit232_2 : ∃ t : Nat, go t 232 462 = 232 + t :=
  prepend_hit seg232_2_0 <|
  finish_hit 557288 80292 22765 (by decide +kernel)

theorem hit232_3 : ∃ t : Nat, go t 232 461 = 232 + t :=
  finish_hit 232 461 1993 (by decide +kernel)

theorem hit233_1 : ∃ t : Nat, go t 233 465 = 233 + t :=
  finish_hit 233 465 624 (by decide +kernel)

theorem hit233_2 : ∃ t : Nat, go t 233 464 = 233 + t :=
  finish_hit 233 464 431 (by decide +kernel)

theorem hit233_3 : ∃ t : Nat, go t 233 463 = 233 + t :=
  finish_hit 233 463 1715 (by decide +kernel)

theorem hit234_1 : ∃ t : Nat, go t 234 467 = 234 + t :=
  finish_hit 234 467 164 (by decide +kernel)

theorem hit234_2 : ∃ t : Nat, go t 234 466 = 234 + t :=
  finish_hit 234 466 13 (by decide +kernel)

theorem hit234_3 : ∃ t : Nat, go t 234 465 = 234 + t :=
  finish_hit 234 465 1514 (by decide +kernel)

theorem hit235_1 : ∃ t : Nat, go t 235 469 = 235 + t :=
  finish_hit 235 469 341 (by decide +kernel)

theorem hit235_2 : ∃ t : Nat, go t 235 468 = 235 + t :=
  finish_hit 235 468 41 (by decide +kernel)

theorem hit235_3 : ∃ t : Nat, go t 235 467 = 235 + t :=
  finish_hit 235 467 148 (by decide +kernel)

theorem hit236_1 : ∃ t : Nat, go t 236 471 = 236 + t :=
  finish_hit 236 471 341 (by decide +kernel)

theorem hit236_2 : ∃ t : Nat, go t 236 470 = 236 + t :=
  finish_hit 236 470 237 (by decide +kernel)

theorem hit236_3 : ∃ t : Nat, go t 236 469 = 236 + t :=
  finish_hit 236 469 12852 (by decide +kernel)

theorem hit237_1 : ∃ t : Nat, go t 237 473 = 237 + t :=
  finish_hit 237 473 8473 (by decide +kernel)

theorem hit237_2 : ∃ t : Nat, go t 237 472 = 237 + t :=
  finish_hit 237 472 316 (by decide +kernel)

theorem hit237_3 : ∃ t : Nat, go t 237 471 = 237 + t :=
  finish_hit 237 471 37 (by decide +kernel)

theorem hit238_1 : ∃ t : Nat, go t 238 475 = 238 + t :=
  finish_hit 238 475 20981 (by decide +kernel)

theorem hit238_2 : ∃ t : Nat, go t 238 474 = 238 + t :=
  finish_hit 238 474 1167 (by decide +kernel)

theorem hit238_3 : ∃ t : Nat, go t 238 473 = 238 + t :=
  finish_hit 238 473 658 (by decide +kernel)

set_option maxRecDepth 8192 in
theorem seg239_1_0 : go 32768 239 477 = 24998 :=
  verified 1 15 239 477 0x61a6000001dd 24998 (by decide +kernel)
theorem hit239_1 : ∃ t : Nat, go t 239 477 = 239 + t :=
  prepend_hit seg239_1_0 <|
  finish_hit 33007 24998 530 (by decide +kernel)

theorem hit239_2 : ∃ t : Nat, go t 239 476 = 239 + t :=
  finish_hit 239 476 71 (by decide +kernel)

theorem hit239_3 : ∃ t : Nat, go t 239 475 = 239 + t :=
  finish_hit 239 475 317 (by decide +kernel)

theorem hit240_1 : ∃ t : Nat, go t 240 479 = 240 + t :=
  finish_hit 240 479 378 (by decide +kernel)

theorem hit240_2 : ∃ t : Nat, go t 240 478 = 240 + t :=
  finish_hit 240 478 242 (by decide +kernel)

theorem hit240_3 : ∃ t : Nat, go t 240 477 = 240 + t :=
  finish_hit 240 477 12 (by decide +kernel)

theorem hit241_1 : ∃ t : Nat, go t 241 481 = 241 + t :=
  finish_hit 241 481 218 (by decide +kernel)

theorem hit241_2 : ∃ t : Nat, go t 241 480 = 241 + t :=
  finish_hit 241 480 145 (by decide +kernel)

theorem hit241_3 : ∃ t : Nat, go t 241 479 = 241 + t :=
  finish_hit 241 479 2448 (by decide +kernel)

theorem hit242_1 : ∃ t : Nat, go t 242 483 = 242 + t :=
  finish_hit 242 483 102 (by decide +kernel)

theorem hit242_2 : ∃ t : Nat, go t 242 482 = 242 + t :=
  finish_hit 242 482 1147 (by decide +kernel)

theorem hit242_3 : ∃ t : Nat, go t 242 481 = 242 + t :=
  finish_hit 242 481 4001 (by decide +kernel)

theorem hit243_1 : ∃ t : Nat, go t 243 485 = 243 + t :=
  finish_hit 243 485 139 (by decide +kernel)

theorem hit243_2 : ∃ t : Nat, go t 243 484 = 243 + t :=
  finish_hit 243 484 1261 (by decide +kernel)

theorem hit243_3 : ∃ t : Nat, go t 243 483 = 243 + t :=
  finish_hit 243 483 48 (by decide +kernel)

theorem hit244_1 : ∃ t : Nat, go t 244 487 = 244 + t :=
  finish_hit 244 487 1327 (by decide +kernel)

theorem hit244_2 : ∃ t : Nat, go t 244 486 = 244 + t :=
  finish_hit 244 486 97 (by decide +kernel)

theorem hit244_3 : ∃ t : Nat, go t 244 485 = 244 + t :=
  finish_hit 244 485 23612 (by decide +kernel)

theorem hit245_1 : ∃ t : Nat, go t 245 489 = 245 + t :=
  finish_hit 245 489 506 (by decide +kernel)

theorem hit245_2 : ∃ t : Nat, go t 245 488 = 245 + t :=
  finish_hit 245 488 452 (by decide +kernel)

theorem hit245_3 : ∃ t : Nat, go t 245 487 = 245 + t :=
  finish_hit 245 487 2783 (by decide +kernel)

theorem hit246_1 : ∃ t : Nat, go t 246 491 = 246 + t :=
  finish_hit 246 491 1677 (by decide +kernel)

theorem hit246_2 : ∃ t : Nat, go t 246 490 = 246 + t :=
  finish_hit 246 490 1013 (by decide +kernel)

theorem hit246_3 : ∃ t : Nat, go t 246 489 = 246 + t :=
  finish_hit 246 489 279 (by decide +kernel)

theorem hit247_1 : ∃ t : Nat, go t 247 493 = 247 + t :=
  finish_hit 247 493 6 (by decide +kernel)

theorem hit247_2 : ∃ t : Nat, go t 247 492 = 247 + t :=
  finish_hit 247 492 669 (by decide +kernel)

theorem hit247_3 : ∃ t : Nat, go t 247 491 = 247 + t :=
  finish_hit 247 491 245 (by decide +kernel)

set_option maxRecDepth 8192 in
theorem seg248_1_0 : go 65536 248 495 = 2797 :=
  verified 2 15 248 495 0xaed0000b446000001ef 2797 (by decide +kernel)
theorem hit248_1 : ∃ t : Nat, go t 248 495 = 248 + t :=
  prepend_hit seg248_1_0 <|
  finish_hit 65784 2797 17403 (by decide +kernel)

theorem hit248_2 : ∃ t : Nat, go t 248 494 = 248 + t :=
  finish_hit 248 494 30 (by decide +kernel)

theorem hit248_3 : ∃ t : Nat, go t 248 493 = 248 + t :=
  finish_hit 248 493 2225 (by decide +kernel)

theorem hit249_1 : ∃ t : Nat, go t 249 497 = 249 + t :=
  finish_hit 249 497 2762 (by decide +kernel)

theorem hit249_2 : ∃ t : Nat, go t 249 496 = 249 + t :=
  finish_hit 249 496 923 (by decide +kernel)

theorem hit249_3 : ∃ t : Nat, go t 249 495 = 249 + t :=
  finish_hit 249 495 275 (by decide +kernel)

set_option maxRecDepth 8192 in
theorem seg250_1_0 : go 32768 250 499 = 45269 :=
  verified 1 15 250 499 0xb0d5000001f3 45269 (by decide +kernel)
theorem hit250_1 : ∃ t : Nat, go t 250 499 = 250 + t :=
  prepend_hit seg250_1_0 <|
  finish_hit 33018 45269 29971 (by decide +kernel)

set_option maxRecDepth 8192 in
theorem seg250_2_0 : go 32768 250 498 = 31087 :=
  verified 1 15 250 498 0x796f000001f2 31087 (by decide +kernel)
theorem hit250_2 : ∃ t : Nat, go t 250 498 = 250 + t :=
  prepend_hit seg250_2_0 <|
  finish_hit 33018 31087 28266 (by decide +kernel)

theorem hit250_3 : ∃ t : Nat, go t 250 497 = 250 + t :=
  finish_hit 250 497 68 (by decide +kernel)

theorem hit251_1 : ∃ t : Nat, go t 251 501 = 251 + t :=
  finish_hit 251 501 3941 (by decide +kernel)

theorem hit251_2 : ∃ t : Nat, go t 251 500 = 251 + t :=
  finish_hit 251 500 37 (by decide +kernel)

theorem hit251_3 : ∃ t : Nat, go t 251 499 = 251 + t :=
  finish_hit 251 499 1538 (by decide +kernel)

theorem hit252_1 : ∃ t : Nat, go t 252 503 = 252 + t :=
  finish_hit 252 503 930 (by decide +kernel)

theorem hit252_2 : ∃ t : Nat, go t 252 502 = 252 + t :=
  finish_hit 252 502 110 (by decide +kernel)

theorem hit252_3 : ∃ t : Nat, go t 252 501 = 252 + t :=
  finish_hit 252 501 8339 (by decide +kernel)

theorem hit253_1 : ∃ t : Nat, go t 253 505 = 253 + t :=
  finish_hit 253 505 5225 (by decide +kernel)

theorem hit253_2 : ∃ t : Nat, go t 253 504 = 253 + t :=
  finish_hit 253 504 4844 (by decide +kernel)

theorem hit253_3 : ∃ t : Nat, go t 253 503 = 253 + t :=
  finish_hit 253 503 4335 (by decide +kernel)

theorem hit254_1 : ∃ t : Nat, go t 254 507 = 254 + t :=
  finish_hit 254 507 41 (by decide +kernel)

theorem hit254_2 : ∃ t : Nat, go t 254 506 = 254 + t :=
  finish_hit 254 506 1766 (by decide +kernel)

theorem hit254_3 : ∃ t : Nat, go t 254 505 = 254 + t :=
  finish_hit 254 505 363 (by decide +kernel)

theorem hit255_1 : ∃ t : Nat, go t 255 509 = 255 + t :=
  finish_hit 255 509 31945 (by decide +kernel)

theorem hit255_2 : ∃ t : Nat, go t 255 508 = 255 + t :=
  finish_hit 255 508 721 (by decide +kernel)

theorem hit255_3 : ∃ t : Nat, go t 255 507 = 255 + t :=
  finish_hit 255 507 170 (by decide +kernel)

theorem hit256_1 : ∃ t : Nat, go t 256 511 = 256 + t :=
  finish_hit 256 511 2111 (by decide +kernel)

theorem hit256_2 : ∃ t : Nat, go t 256 510 = 256 + t :=
  finish_hit 256 510 22760 (by decide +kernel)

theorem hit256_3 : ∃ t : Nat, go t 256 509 = 256 + t :=
  finish_hit 256 509 324 (by decide +kernel)

theorem hit257_1 : ∃ t : Nat, go t 257 513 = 257 + t :=
  finish_hit 257 513 2358 (by decide +kernel)

theorem hit257_2 : ∃ t : Nat, go t 257 512 = 257 + t :=
  finish_hit 257 512 1269 (by decide +kernel)

theorem hit257_3 : ∃ t : Nat, go t 257 511 = 257 + t :=
  finish_hit 257 511 370 (by decide +kernel)

theorem hit258_1 : ∃ t : Nat, go t 258 515 = 258 + t :=
  finish_hit 258 515 257 (by decide +kernel)

theorem hit258_2 : ∃ t : Nat, go t 258 514 = 258 + t :=
  finish_hit 258 514 1378 (by decide +kernel)

theorem hit258_3 : ∃ t : Nat, go t 258 513 = 258 + t :=
  finish_hit 258 513 1725 (by decide +kernel)

theorem hit259_1 : ∃ t : Nat, go t 259 517 = 259 + t :=
  finish_hit 259 517 13297 (by decide +kernel)

theorem hit259_2 : ∃ t : Nat, go t 259 516 = 259 + t :=
  finish_hit 259 516 165 (by decide +kernel)

theorem hit259_3 : ∃ t : Nat, go t 259 515 = 259 + t :=
  finish_hit 259 515 9364 (by decide +kernel)

theorem hit260_1 : ∃ t : Nat, go t 260 519 = 260 + t :=
  finish_hit 260 519 11884 (by decide +kernel)

set_option maxRecDepth 8192 in
theorem seg260_2_0 : go 98304 260 518 = 74284 :=
  verified 3 15 260 518 0x1222c000200f70000f75300000206 74284 (by decide +kernel)
theorem hit260_2 : ∃ t : Nat, go t 260 518 = 260 + t :=
  prepend_hit seg260_2_0 <|
  finish_hit 98564 74284 29199 (by decide +kernel)

theorem hit260_3 : ∃ t : Nat, go t 260 517 = 260 + t :=
  finish_hit 260 517 836 (by decide +kernel)

theorem hit261_1 : ∃ t : Nat, go t 261 521 = 261 + t :=
  finish_hit 261 521 1817 (by decide +kernel)

theorem hit261_2 : ∃ t : Nat, go t 261 520 = 261 + t :=
  finish_hit 261 520 570 (by decide +kernel)

theorem hit261_3 : ∃ t : Nat, go t 261 519 = 261 + t :=
  finish_hit 261 519 387 (by decide +kernel)

theorem hit262_1 : ∃ t : Nat, go t 262 523 = 262 + t :=
  finish_hit 262 523 171 (by decide +kernel)

theorem hit262_2 : ∃ t : Nat, go t 262 522 = 262 + t :=
  finish_hit 262 522 3800 (by decide +kernel)

theorem hit262_3 : ∃ t : Nat, go t 262 521 = 262 + t :=
  finish_hit 262 521 1819 (by decide +kernel)

theorem hit263_1 : ∃ t : Nat, go t 263 525 = 263 + t :=
  finish_hit 263 525 443 (by decide +kernel)

theorem hit263_2 : ∃ t : Nat, go t 263 524 = 263 + t :=
  finish_hit 263 524 85 (by decide +kernel)

theorem hit263_3 : ∃ t : Nat, go t 263 523 = 263 + t :=
  finish_hit 263 523 2746 (by decide +kernel)

theorem hit264_1 : ∃ t : Nat, go t 264 527 = 264 + t :=
  finish_hit 264 527 1021 (by decide +kernel)

theorem hit264_2 : ∃ t : Nat, go t 264 526 = 264 + t :=
  finish_hit 264 526 300 (by decide +kernel)

theorem hit264_3 : ∃ t : Nat, go t 264 525 = 264 + t :=
  finish_hit 264 525 225 (by decide +kernel)

set_option maxRecDepth 8192 in
theorem seg265_1_0 : go 229376 265 529 = 165453 :=
  verified 7 15 265 529 0x2864d00011d0200046fe30000b5fb0001f386000192d10000a69800000211 165453 (by decide +kernel)
theorem hit265_1 : ∃ t : Nat, go t 265 529 = 265 + t :=
  prepend_hit seg265_1_0 <|
  finish_hit 229641 165453 9060 (by decide +kernel)

theorem hit265_2 : ∃ t : Nat, go t 265 528 = 265 + t :=
  finish_hit 265 528 107 (by decide +kernel)

theorem hit265_3 : ∃ t : Nat, go t 265 527 = 265 + t :=
  finish_hit 265 527 5878 (by decide +kernel)

theorem hit266_1 : ∃ t : Nat, go t 266 531 = 266 + t :=
  finish_hit 266 531 2035 (by decide +kernel)

theorem hit266_2 : ∃ t : Nat, go t 266 530 = 266 + t :=
  finish_hit 266 530 8258 (by decide +kernel)

theorem hit266_3 : ∃ t : Nat, go t 266 529 = 266 + t :=
  finish_hit 266 529 240 (by decide +kernel)

theorem hit267_1 : ∃ t : Nat, go t 267 533 = 267 + t :=
  finish_hit 267 533 1570 (by decide +kernel)

theorem hit267_2 : ∃ t : Nat, go t 267 532 = 267 + t :=
  finish_hit 267 532 970 (by decide +kernel)

theorem hit267_3 : ∃ t : Nat, go t 267 531 = 267 + t :=
  finish_hit 267 531 420 (by decide +kernel)

theorem hit268_1 : ∃ t : Nat, go t 268 535 = 268 + t :=
  finish_hit 268 535 886 (by decide +kernel)

theorem hit268_2 : ∃ t : Nat, go t 268 534 = 268 + t :=
  finish_hit 268 534 1654 (by decide +kernel)

theorem hit268_3 : ∃ t : Nat, go t 268 533 = 268 + t :=
  finish_hit 268 533 222 (by decide +kernel)

theorem hit269_1 : ∃ t : Nat, go t 269 537 = 269 + t :=
  finish_hit 269 537 267 (by decide +kernel)

theorem hit269_2 : ∃ t : Nat, go t 269 536 = 269 + t :=
  finish_hit 269 536 6806 (by decide +kernel)

theorem hit269_3 : ∃ t : Nat, go t 269 535 = 269 + t :=
  finish_hit 269 535 4438 (by decide +kernel)

theorem hit270_1 : ∃ t : Nat, go t 270 539 = 270 + t :=
  finish_hit 270 539 797 (by decide +kernel)

theorem hit270_2 : ∃ t : Nat, go t 270 538 = 270 + t :=
  finish_hit 270 538 49 (by decide +kernel)

theorem hit270_3 : ∃ t : Nat, go t 270 537 = 270 + t :=
  finish_hit 270 537 4307 (by decide +kernel)

theorem hit271_1 : ∃ t : Nat, go t 271 541 = 271 + t :=
  finish_hit 271 541 30 (by decide +kernel)

theorem hit271_2 : ∃ t : Nat, go t 271 540 = 271 + t :=
  finish_hit 271 540 690 (by decide +kernel)

theorem hit271_3 : ∃ t : Nat, go t 271 539 = 271 + t :=
  finish_hit 271 539 150 (by decide +kernel)

theorem hit272_1 : ∃ t : Nat, go t 272 543 = 272 + t :=
  finish_hit 272 543 132 (by decide +kernel)

theorem hit272_2 : ∃ t : Nat, go t 272 542 = 272 + t :=
  finish_hit 272 542 713 (by decide +kernel)

theorem hit272_3 : ∃ t : Nat, go t 272 541 = 272 + t :=
  finish_hit 272 541 262 (by decide +kernel)

theorem hit273_1 : ∃ t : Nat, go t 273 545 = 273 + t :=
  finish_hit 273 545 11 (by decide +kernel)

theorem hit273_2 : ∃ t : Nat, go t 273 544 = 273 + t :=
  finish_hit 273 544 602 (by decide +kernel)

set_option maxRecDepth 8192 in
theorem seg273_3_0 : go 1540096 273 543 = 1872070 :=
  verified 47 15 273 543 0x1c90c60013cc2d00250cb8001de7900023733c0013efac000ed67c00230683001113c3000dda58001b8b92001d1308000980820003f0a100015d75001304b3001412af000790110002511d000a1721000021c00013d9d5001529e60004dc1500023592000bafe800112e7a0009deca000fc9c6000518ee000cd7aa000bdef100052c8800023160000c818b000a4e35000069680004720f0002bda000074384000686f70002097a0004dcb70001ce1a000199db0001c3b300008d200000021f 1872070 (by decide +kernel)
theorem hit273_3 : ∃ t : Nat, go t 273 543 = 273 + t :=
  prepend_hit seg273_3_0 <|
  finish_hit 1540369 1872070 15316 (by decide +kernel)

theorem hit274_1 : ∃ t : Nat, go t 274 547 = 274 + t :=
  finish_hit 274 547 1678 (by decide +kernel)

theorem hit274_2 : ∃ t : Nat, go t 274 546 = 274 + t :=
  finish_hit 274 546 259 (by decide +kernel)

theorem hit274_3 : ∃ t : Nat, go t 274 545 = 274 + t :=
  finish_hit 274 545 3559 (by decide +kernel)

theorem hit275_1 : ∃ t : Nat, go t 275 549 = 275 + t :=
  finish_hit 275 549 10219 (by decide +kernel)

theorem hit275_2 : ∃ t : Nat, go t 275 548 = 275 + t :=
  finish_hit 275 548 4651 (by decide +kernel)

theorem hit275_3 : ∃ t : Nat, go t 275 547 = 275 + t :=
  finish_hit 275 547 379 (by decide +kernel)

theorem hit276_1 : ∃ t : Nat, go t 276 551 = 276 + t :=
  finish_hit 276 551 665 (by decide +kernel)

theorem hit276_2 : ∃ t : Nat, go t 276 550 = 276 + t :=
  finish_hit 276 550 512 (by decide +kernel)

set_option maxRecDepth 8192 in
theorem seg276_3_0 : go 98304 276 549 = 189311 :=
  verified 3 15 276 549 0x2e37f0000a14a0000f91700000225 189311 (by decide +kernel)
theorem hit276_3 : ∃ t : Nat, go t 276 549 = 276 + t :=
  prepend_hit seg276_3_0 <|
  finish_hit 98580 189311 16996 (by decide +kernel)

theorem hit277_1 : ∃ t : Nat, go t 277 553 = 277 + t :=
  finish_hit 277 553 35 (by decide +kernel)

theorem hit277_2 : ∃ t : Nat, go t 277 552 = 277 + t :=
  finish_hit 277 552 522 (by decide +kernel)

theorem hit277_3 : ∃ t : Nat, go t 277 551 = 277 + t :=
  finish_hit 277 551 1449 (by decide +kernel)

theorem hit278_1 : ∃ t : Nat, go t 278 555 = 278 + t :=
  finish_hit 278 555 45 (by decide +kernel)

theorem hit278_2 : ∃ t : Nat, go t 278 554 = 278 + t :=
  finish_hit 278 554 175 (by decide +kernel)

theorem hit278_3 : ∃ t : Nat, go t 278 553 = 278 + t :=
  finish_hit 278 553 5630 (by decide +kernel)

theorem hit279_1 : ∃ t : Nat, go t 279 557 = 279 + t :=
  finish_hit 279 557 17054 (by decide +kernel)

theorem hit279_2 : ∃ t : Nat, go t 279 556 = 279 + t :=
  finish_hit 279 556 961 (by decide +kernel)

theorem hit279_3 : ∃ t : Nat, go t 279 555 = 279 + t :=
  finish_hit 279 555 471 (by decide +kernel)

theorem hit280_1 : ∃ t : Nat, go t 280 559 = 280 + t :=
  finish_hit 280 559 27320 (by decide +kernel)

theorem hit280_2 : ∃ t : Nat, go t 280 558 = 280 + t :=
  finish_hit 280 558 295 (by decide +kernel)

theorem hit280_3 : ∃ t : Nat, go t 280 557 = 280 + t :=
  finish_hit 280 557 436 (by decide +kernel)

theorem hit281_1 : ∃ t : Nat, go t 281 561 = 281 + t :=
  finish_hit 281 561 115 (by decide +kernel)

theorem hit281_2 : ∃ t : Nat, go t 281 560 = 281 + t :=
  finish_hit 281 560 745 (by decide +kernel)

set_option maxRecDepth 8192 in
theorem seg281_3_0 : go 32768 281 559 = 32777 :=
  verified 1 15 281 559 0x80090000022f 32777 (by decide +kernel)
theorem hit281_3 : ∃ t : Nat, go t 281 559 = 281 + t :=
  prepend_hit seg281_3_0 <|
  finish_hit 33049 32777 20253 (by decide +kernel)

theorem hit282_1 : ∃ t : Nat, go t 282 563 = 282 + t :=
  finish_hit 282 563 285 (by decide +kernel)

theorem hit282_2 : ∃ t : Nat, go t 282 562 = 282 + t :=
  finish_hit 282 562 2198 (by decide +kernel)

theorem hit282_3 : ∃ t : Nat, go t 282 561 = 282 + t :=
  finish_hit 282 561 5226 (by decide +kernel)

theorem hit283_1 : ∃ t : Nat, go t 283 565 = 283 + t :=
  finish_hit 283 565 86 (by decide +kernel)

set_option maxRecDepth 8192 in
theorem seg283_2_0 : go 1867776 283 564 = 543796 :=
  verified 57 15 283 564 0x84c34002118d600207a0d002c1d400032eeb70008acd5000e41e50025a72b001572250019ddaa000ed50000110bf70006570d00191ce400185b160015618b00059c1f0009a75500016aa8000022230018507300066dcd00048080001672ef00172c23001b1b63000fd6f900022597001294a5000ac4280011d4fd000411de00179f5400065b9b00125dbc0012339400081722000bd98200067b1b001090c10001192f0009b1a4000d8886000ca3760001463600086db000071f9d0001cb8000016ab10005dcc400029d93000351e00001662e00035df00000e2d300018d42000003da00000234 543796 (by decide +kernel)
theorem hit283_2 : ∃ t : Nat, go t 283 564 = 283 + t :=
  prepend_hit seg283_2_0 <|
  finish_hit 1868059 543796 29462 (by decide +kernel)

theorem hit283_3 : ∃ t : Nat, go t 283 563 = 283 + t :=
  finish_hit 283 563 39 (by decide +kernel)

set_option maxRecDepth 8192 in
theorem seg284_1_0 : go 32768 284 567 = 45889 :=
  verified 1 15 284 567 0xb34100000237 45889 (by decide +kernel)
theorem hit284_1 : ∃ t : Nat, go t 284 567 = 284 + t :=
  prepend_hit seg284_1_0 <|
  finish_hit 33052 45889 4370 (by decide +kernel)

theorem hit284_2 : ∃ t : Nat, go t 284 566 = 284 + t :=
  finish_hit 284 566 42 (by decide +kernel)

theorem hit284_3 : ∃ t : Nat, go t 284 565 = 284 + t :=
  finish_hit 284 565 32 (by decide +kernel)

theorem hit285_1 : ∃ t : Nat, go t 285 569 = 285 + t :=
  finish_hit 285 569 170 (by decide +kernel)

theorem hit285_2 : ∃ t : Nat, go t 285 568 = 285 + t :=
  finish_hit 285 568 18 (by decide +kernel)

theorem hit285_3 : ∃ t : Nat, go t 285 567 = 285 + t :=
  finish_hit 285 567 1457 (by decide +kernel)

theorem hit286_1 : ∃ t : Nat, go t 286 571 = 286 + t :=
  finish_hit 286 571 2739 (by decide +kernel)

theorem hit286_2 : ∃ t : Nat, go t 286 570 = 286 + t :=
  finish_hit 286 570 792 (by decide +kernel)

theorem hit286_3 : ∃ t : Nat, go t 286 569 = 286 + t :=
  finish_hit 286 569 1096 (by decide +kernel)

theorem hit287_1 : ∃ t : Nat, go t 287 573 = 287 + t :=
  finish_hit 287 573 12879 (by decide +kernel)

theorem hit287_2 : ∃ t : Nat, go t 287 572 = 287 + t :=
  finish_hit 287 572 59 (by decide +kernel)

theorem hit287_3 : ∃ t : Nat, go t 287 571 = 287 + t :=
  finish_hit 287 571 7467 (by decide +kernel)

theorem hit288_1 : ∃ t : Nat, go t 288 575 = 288 + t :=
  finish_hit 288 575 458 (by decide +kernel)

theorem hit288_2 : ∃ t : Nat, go t 288 574 = 288 + t :=
  finish_hit 288 574 1369 (by decide +kernel)

set_option maxRecDepth 8192 in
theorem seg288_3_0 : go 360448 288 573 = 406991 :=
  verified 11 15 288 573 0x635cf000697c500081e7400056d890002279a0004f49400009c3e0003f120000260a20001616200004f7b0000023d 406991 (by decide +kernel)
theorem hit288_3 : ∃ t : Nat, go t 288 573 = 288 + t :=
  prepend_hit seg288_3_0 <|
  finish_hit 360736 406991 16613 (by decide +kernel)

theorem hit289_1 : ∃ t : Nat, go t 289 577 = 289 + t :=
  finish_hit 289 577 1126 (by decide +kernel)

theorem hit289_2 : ∃ t : Nat, go t 289 576 = 289 + t :=
  finish_hit 289 576 4303 (by decide +kernel)

theorem hit289_3 : ∃ t : Nat, go t 289 575 = 289 + t :=
  finish_hit 289 575 5549 (by decide +kernel)

theorem hit290_1 : ∃ t : Nat, go t 290 579 = 290 + t :=
  finish_hit 290 579 13561 (by decide +kernel)

theorem hit290_2 : ∃ t : Nat, go t 290 578 = 290 + t :=
  finish_hit 290 578 871 (by decide +kernel)

set_option maxRecDepth 8192 in
theorem seg290_3_0 : go 6291456 290 577 = 6093059 :=
  verified 192 15 290 577 0x5cf90300342770001f04ac002c599b001e8212002b6fd800a7029a0075f51e0000bc9b002e5fa4003aa44e006daac300a221c5007c42a50071c82e0089d67900ad930e0035dee1003b06770052ec0e0007395d009e3b91007d119b004ec36b008a0c5100426be2001fbbe5001b369f008388410052a178003c3bbb00108cb10029e6110061733f008fc6640080aeb4000f55bd008000f3003a790c006fb8c0003af3f2004f0127008de496000f1876007fb7e500399b50007a2bc3008dbe4f00729edb0039c70f000de8af00117cc70009dbd200463d480064525b00169b82001eae4e0014bdd70074c070000869ea003c8864002508e8003c470d0041b2eb005f0cb3007a8a610027cdaf000dfd3900150145002d759800498f6400142dd300659b87002927fe0034b4150058aa4a001aeba30021614c006ae182000b244b003de7ba0025e00a005e17fa005fc0f7005e1ce500242e170035542e0058ec68000c6ed40026d0e2001b625700451a4b00140aa8000fc8780040cc8300133a8900378cd400197601001eddc4001e29ff0015e0e60049751c0018d20800345809000a5348003df4bb00139cea00416af800433be90040c284000c7375004f29500036cf5b001418ce002e502e004706600030b4e600182c380010546c0007d01a00398fff00278d960014962a003f54ac00348778000fe94600097eae001335a6000ccd56000a5dfc001bf3e2003258370029b8dc0021b4be00355b2800370d86000c04510001ae7700066b61002ca7f0002987ba001e089900187878000c1ed600197ee4002ca3710019cdf40028d02b00207b6a001c5e31000cf30d0020a688000e01bc0000b5ce000794e00003c3170005f60400015dc40021e4ca0007cb21000ea638000a37ce0011a1570000ce870005c0a4000d7bcd0018ef8e0015c639000c16c9000c44b7000ff76e00069723001315da000703ff000aa4d10003bf440009e6630001660a000c1b210005b217000b3e420003d295000050620006f1c1000624ac0003cdcb0004f9fc0000c0770000b1310000ed3a0001c76c00005fe000000241 6093059 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg290_3_1 : go 6291456 6291746 6093059 = 19445337 :=
  verified 192 15 6291746 6093059 0x128b659010dd39c017345a901750b3800e6d30f00bfdb10005297c000ff9bfc014904c500a0079700012d4f00375a3a0133c4f700f2bb7f00be5a59002f511601043244015a2b2600f04f4d00e8250b00290da3004f812e0092b91400a2632f01442cce000b48ab0150e8460068e6170106993f00564dab0085494501182a7300f54044007770c700b064490028312c00bbe387010b8b900092f12b00c902f900962a5e007e9ee4004d1f4501426c690023f7f000a811c800c1b29400ffc30e0120592d00fd74c300fb398b0010c4bd00e9320b000cfe65007d92d10016fb65004a568400cea3470008803600ed9db0004f548f00011ee401181ec00096c4a500b6065b00c538a000134cd500555d6300460cc500aa9bc100c668140038dd3e002ec947002b037b011b26a30073bb8b010ac535001c9fc200008da8002ad8cb000357cd00047884004e1ba4006cc7df0091dfbf01145d4e0126d802003f044300815dcc00756c7000513275000c249800095ea1008d022600d69e02003a2d6300cc79ba002ccd8d0009a3850058ccbf0116eb4100a698ae009a632e0072d0980093a666000f635200aeef860106bbaa0066336300e0191a004e0d810044d08f0055cd6701067c5a006dc0b0000715d700186b55005c154800fa6f34002ef3f400eb36200092168d00d9f2670018cb4d009001ab00043f5c008b78ec004b2df100fcb41f00c013de009a56820064dbce00893225007e5f2d003e7a1200f8e06b00ceec0500882e8400df7e25009c19fd008590c8008f8bae003c61d60035aaf90029c91300be439700ed8d22002f2e5f00e61e9b009849a30016d37d0026d8d100742d2700ab8d8f00b6a1920014f676009ba75f002c5ac9000b38b8004e06d800990fe60018965e00d07a61005b1ed7009aebeb0064a19700d31bb70023a94c0014256a00c594570040d18900b1c5f400265dda008d918c0018010b0080b582004607f100cce1e20001d950004d2914009154f6006024fe00b7ba81005155ad0076e28a0071b93c003cf215003205ac0036d5c60053f928007d210900939782005cf903 19445337 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg290_3_2 : go 6291456 12583202 19445337 = 7719420 :=
  verified 192 15 12583202 19445337 0x75c9fc00efd9ee00444d4e0205a006022a8b0c006b5a7a003d989500208c5f00e8d94000313c9c0020e811016ba83000da57a401d691d80113503b01c84d120060a1aa02193e7000e4aaec00d9f818012cddac00975e1000a35b52010f4dcd020c50e0021237bc013608c501e4cc8a005e071800f212e100e40727009ea300020148030073ffa301621d1f0012cccc014b9f750097248f01b433a8000c240901b02b7d005ad3bb01f3d986016dc2f400c0389b015bb25401ffcc3901cc95760123082401bda75001a4472b01e693000037eeea018f4aa3018a6e47010bb9cd01c206b001e21161014a5e5401fc8fbd012a2700001c2f80019b78eb0014d09400eda0060096d841001fbcf501f0c71700f4197d0011d53200409f480199154a001e7ec100e1e1e90186fd7100af4e23018033af000b9b8c01c645470110ea790184f96c0003c562013ffbb00131bd44018688bf0084366101dba90c00c8059001be498d013bb0fd006968e00153e0b30081f7c60158cc23009e8ccc0120984a019d86d60144eeac0153b9270071a5380149d6a500a7b50a00a18f3d0118374a00302396004affb50199cbf50067f87a00f0e61b0195df3200befaeb01adec4b00d0a4d600d0ec5f0181ff8e0063d56e00758f4600a776c0017856dc0140473401b5df6301c1a42b0066b62c00518ffe019aeb51015bcafe002a77830082168e007bda090103e98c00dddd9100deca7300e2f949016ba6e50033dc1f0150092100f7b5f100030a0300901b7d012c78540107842700dd4756002d7f78017cd59e006092a30119bdae003e5c7d0020e54201270dd0000ec7f600b8b9d6014139ce00556f95005a4dea00a46a8800574c3e0151cc56003af5240108d8e0004ddb00015c26c300016cd40062a057017f3c8101919b40017b080900d19c310094469c00be418200a8d26a008f52e0001b0ea700e1c4da01242ae3013efbd500089b830077d64900c2e235003160a700c5d96600ec387800ec9917012fdccc00a52584017677e700ef4e360010227901002b25001ec9f10032da50010edd2500e498f80128b659 7719420 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg290_3_3 : go 6291456 18874658 7719420 = 17327369 :=
  verified 192 15 18874658 7719420 0x108650900b1982100ff25c9006edb0301cf337702d14451014f270400cbed0600ba922f022bac6c01b11b6402306836018d306002e75a3b020389cd0275c0ee013cd54302dc564600d6e40702c6cfcd0182274c01ca0c45026153cc0035b04901a48d9601ea8f3d02558ecc00698d800164d6530150e1570212be680013186a01e16e69025d881d00037435029f5d4900d508e90079da03003e1da6005cd5ea000f19f1009c4f130126a171006e4292029992160191e850020f8e43022a8bd400f0d284025d00700247990f0099413a001d49f5020cf93e01e297200019e10f01a55a0d022404200246afe20197f078018ad90e01cbac4c010a2a04004023b5018f96f2015fd77800332f1a0044a3000208ed7e01436c190030721f029b20ab01d1bef90229daa101799d4a0071de9802a3a7910165f85e0002b17b02956f2a0240899d00faeea2001964f800a62184002b45460092852d01e88f19017e85da022ec074011c004e01095077000f95ad01093f81013381a00188e6a50296035e020f24a701036c9e025c0e1d01675288000e65580189d898025e85a301950dcb003f57680238b5e301afd2dd0168305901342d13009996df021c5d0301bca4e8010c707a00e620360225af15011733d6010921f9021408cf013d7752002ef0f701c6e73f0193b95d0006b8270018a42b008ed11b010056b5020d831500ccc44f01347bb6006ca0c0003ca5ee01471d130198c597022f5c2c01deffd60186434e01c72465007b2749000249fe004b60690063a9f3025d8bc8021db7910188e9d6013818440083acc700af18ed019c520c00e8ab0c0263f25000e3f944008fae370079baa6003f4811007f4a1200ffc88601dbcda6005a82ce01ab5d36013f88aa0142504301dc89bf020e311c000a955200221dff0152bea3019fb1830044a18901e943c7008f0ea100879c9a01f116c1019303cc0086664201862793020a61b1000acd1a01b817320249c66001b737b200e3e49d0155542901b773d000827d46016b2e590126c86b00b9eec602168f7d00ebed960072e067014722b400b7f0480075c9fc 17327369 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg290_3_4 : go 6291456 25166114 17327369 = 3787557 :=
  verified 192 15 25166114 17327369 0x39cb250057129101503ee5035f1538019a85d7006e7d740167b63f02c0e0770205af88006a76b1008de31701d4894e032a9cac01c0e16402007f4503a0f7d200824cae02ed9bb0018b7ff000320548001b7c3500a505d50089782d0221c70a0132826c028e64ca020a94020360ead20266028101c083bb01255d4e00fe4f1200adf8b2010a09b1030c7d010055095801946ccf0104ce3100971dde0269592c006366d600d9beed029a8b230132dda902b21b7d009a9ef40066d0a200337f9e02b02fe30137eebc00a786d000f37aa7009415640227e35a000661a2037b2d6d02f55ba400e94d40000379bb015da7a80202abf101216cce01af62b802a0b065011d472d00a347e901cd17b102a67d140325ff0901309901000a25ea0219a5030240648302fdc21f037025fe0057e35e025bf46002b82e2900d56b73009fc4f800987b5002d26dbf02f5a13d00186c0402f405d20122e656020137f8008fd35600d542b1009d426a0157e01501499c23007868d30075d9480182c8c3003b97d802f1c5a90164f9b60038f286007a8d460288d98f015bece300f963d20073a3220077cdb100518a60010e134201c22486030dee6401b65e4401b32b34019a8edc024ccc9a033bb168009547bd01818b5402fde789029f6a1301f7123602159b85012c22a401bccdab02b570220123feed005d468e027730b30151bb400316555c01f4eee3025415df01dc2b270044a4ba003aaf3c0013e454005d7d4202544122029a71eb021e4b9b017999aa02000c02001b092502c2e3960201305b00a603d001020c3c026d3ba4029f848903171af202152fc600394e3101f1f34702fd0dd5009f102601c5e5ea02d63882003dfe5b00e0de890261d6ae02d5af1202fb27440193721602eb44e70238eb4502b4127e02aa8d0f001ee80e00cebe5e0091658e019b15270121559301f48595002fcf2a00d76ab301cc237f02b1faa80022adde01fd2d0602e8315a00383e110268a9f401f5fca501cc8eb2002a9293013624fb0041fa220171e36100764865023a273c0200a9f9015213b50222d994014db8dd01086509 3787557 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg290_3_5 : go 6291456 31457570 3787557 = 48069155 :=
  verified 192 15 31457570 3787557 0x2dd7a2303a741ec032bca7c022887a400c1606400a16e6e008e44dd011df9fa0298aad200ec31cf03e1718b0050f7c000bf16b20277a8cd015780c50028c4c90183d8b100d49834006a560b00504f3902d740f7003659e000a509e401cf061601addc86018c32570405a890036d71f900f4986b00808592008b8e1e023d2a7c00e26a300090a3ea028f948201efdd41045b4102028ba5990124bf6602fb574c0274d42803c886b5002a0e6a0224986c0046290502664102017d4afb00e1a083014ff16e032950a10360c5d702b286dc01b0f5300264abbc04467fa60320a8da02d011e20377d2ac03f7008b0089bb1503cf8c6e0227f9480062568d038d54ba0425ea6b021bd59e0147459c003b75ec000959c801272b4502d8b53b000616c10000e902032e04e804248d55040d918d024188e4029af31800e44cae03c790d400952ec600fb03eb019c9b5f00a1819401b53eb102c3831403d282f60235d6f8016126df03fee62903075156000df14d011a3c7500e3f9ff02b0d8ed011e37a0027b3c7900c62fe2011c349a0141e5bc011bf50101af324303ea5a8900f75d6702e902d401184ece01348f18028b242b02da3d84017aa9e1034976f3039c2baa02e7b18300d3e85d00f5becb020c8392010d140c03e0be5f01a35a7d02a4136f0194252202693655023826a603f909c900622ea40067f0c903e05f75026e237e00a1fa6202dc270901c7bc4501bf753102c8429600511be002d1d4ed01edf79103dc55dd0077e5e9028fb00102aeaf430183063700cb1b3301d1bdbf00fb448703125abc014494ea027cb76f02922cfe0088f7ef00a5c8cd0053db7b02f140c803cd2ac7015baa1903b399ed01847e2f025b43340387045f03e0373602cc873c008295dc015137c702fda057027b804b00a378a40220b119011b520502b928f20160903d0089a16503348d9d0309d2bc021f2d4b005d623a031c7a6002f9630001782f7400549a5401e3a13802373d9b0364dd9400726caa036c544700b3685701a3cbca019b724b001b1f4802b13a830331d4c60097a97f014861f300e7e6700039cb25 48069155 (by decide +kernel)
set_option maxRecDepth 8192 in
theorem seg290_3_6 : go 2916352 37749026 48069155 = 843598 :=
  verified 89 15 37749026 48069155 0xcdf4e01129f0e025eb7b5026a1bf10155ed820393963a00d16b470160e2dc00d23284024fe9f103bc8b7402e03d06004ef1ca01e7c7d300f1ccb004239caa00c5f6c702ce51f302e9ffa30499807a03dda8880113ab630262a126028fd35b01f63d8c017351230337103302b2ccc404332c240187b388041e6e1800cda748014edbcb0421ea770319189e01675edc0112a80f0079e8f90434e6a101c332d001a5434304a6829202066922016af0c204a4df4600399ed20248cb79047bf14f0287f96600867f980266380e022eddfa0470e2890025311001ba3b2f00d6e9fc01c1f90f016e5d4f0290d9340025c37400cf4d730016e3c10228a9f7019eaa0c0406bc0f013e0c3c0005d35c0464e5a400a13c8401a4075e0489ab64016c65d9007ebdc6002b196c020ec50101a0d4ec03fad5e101b98d010202c7a90238e5e501e8dbcf010245d70061cf6b0070aee50275337101345e2700e2052e010a3458004fe73b02dd7a23 843598 (by decide +kernel)
theorem hit290_3 : ∃ t : Nat, go t 290 577 = 290 + t :=
  prepend_hit seg290_3_0 <|
  prepend_hit seg290_3_1 <|
  prepend_hit seg290_3_2 <|
  prepend_hit seg290_3_3 <|
  prepend_hit seg290_3_4 <|
  prepend_hit seg290_3_5 <|
  prepend_hit seg290_3_6 <|
  finish_hit 40665378 843598 771 (by decide +kernel)

theorem hit291_1 : ∃ t : Nat, go t 291 581 = 291 + t :=
  finish_hit 291 581 6603 (by decide +kernel)

theorem hit291_2 : ∃ t : Nat, go t 291 580 = 291 + t :=
  finish_hit 291 580 18 (by decide +kernel)

theorem hit291_3 : ∃ t : Nat, go t 291 579 = 291 + t :=
  finish_hit 291 579 1147 (by decide +kernel)

theorem hit292_1 : ∃ t : Nat, go t 292 583 = 292 + t :=
  finish_hit 292 583 744 (by decide +kernel)

theorem hit292_2 : ∃ t : Nat, go t 292 582 = 292 + t :=
  finish_hit 292 582 573 (by decide +kernel)

theorem hit292_3 : ∃ t : Nat, go t 292 581 = 292 + t :=
  finish_hit 292 581 1003 (by decide +kernel)

theorem hit293_1 : ∃ t : Nat, go t 293 585 = 293 + t :=
  finish_hit 293 585 2183 (by decide +kernel)

theorem hit293_2 : ∃ t : Nat, go t 293 584 = 293 + t :=
  finish_hit 293 584 1363 (by decide +kernel)

theorem hit293_3 : ∃ t : Nat, go t 293 583 = 293 + t :=
  finish_hit 293 583 14878 (by decide +kernel)

theorem hit294_1 : ∃ t : Nat, go t 294 587 = 294 + t :=
  finish_hit 294 587 71 (by decide +kernel)

theorem hit294_2 : ∃ t : Nat, go t 294 586 = 294 + t :=
  finish_hit 294 586 2225 (by decide +kernel)

set_option maxRecDepth 8192 in
theorem seg294_3_0 : go 32768 294 585 = 31281 :=
  verified 1 15 294 585 0x7a3100000249 31281 (by decide +kernel)
theorem hit294_3 : ∃ t : Nat, go t 294 585 = 294 + t :=
  prepend_hit seg294_3_0 <|
  finish_hit 33062 31281 322 (by decide +kernel)

theorem hit295_1 : ∃ t : Nat, go t 295 589 = 295 + t :=
  finish_hit 295 589 42 (by decide +kernel)

theorem hit295_2 : ∃ t : Nat, go t 295 588 = 295 + t :=
  finish_hit 295 588 409 (by decide +kernel)

theorem hit295_3 : ∃ t : Nat, go t 295 587 = 295 + t :=
  finish_hit 295 587 32525 (by decide +kernel)

theorem hit296_1 : ∃ t : Nat, go t 296 591 = 296 + t :=
  finish_hit 296 591 3605 (by decide +kernel)

theorem hit296_2 : ∃ t : Nat, go t 296 590 = 296 + t :=
  finish_hit 296 590 1331 (by decide +kernel)

theorem hit296_3 : ∃ t : Nat, go t 296 589 = 296 + t :=
  finish_hit 296 589 235 (by decide +kernel)

theorem hit297_1 : ∃ t : Nat, go t 297 593 = 297 + t :=
  finish_hit 297 593 31272 (by decide +kernel)

theorem hit297_2 : ∃ t : Nat, go t 297 592 = 297 + t :=
  finish_hit 297 592 990 (by decide +kernel)

theorem hit297_3 : ∃ t : Nat, go t 297 591 = 297 + t :=
  finish_hit 297 591 80 (by decide +kernel)

theorem hit298_1 : ∃ t : Nat, go t 298 595 = 298 + t :=
  finish_hit 298 595 3022 (by decide +kernel)

theorem hit298_2 : ∃ t : Nat, go t 298 594 = 298 + t :=
  finish_hit 298 594 1131 (by decide +kernel)

theorem hit298_3 : ∃ t : Nat, go t 298 593 = 298 + t :=
  finish_hit 298 593 627 (by decide +kernel)

theorem hit299_1 : ∃ t : Nat, go t 299 597 = 299 + t :=
  finish_hit 299 597 7685 (by decide +kernel)

theorem hit299_2 : ∃ t : Nat, go t 299 596 = 299 + t :=
  finish_hit 299 596 88 (by decide +kernel)

theorem hit299_3 : ∃ t : Nat, go t 299 595 = 299 + t :=
  finish_hit 299 595 144 (by decide +kernel)

theorem hit300_1 : ∃ t : Nat, go t 300 599 = 300 + t :=
  finish_hit 300 599 24 (by decide +kernel)

theorem hit300_2 : ∃ t : Nat, go t 300 598 = 300 + t :=
  finish_hit 300 598 3701 (by decide +kernel)

theorem hit300_3 : ∃ t : Nat, go t 300 597 = 300 + t :=
  finish_hit 300 597 558 (by decide +kernel)

/-- The unfolded recurrence need only agree with the original one before a hit. -/
theorem transfer (n : Nat) (f : Nat → Nat) (h0 : 0 < f 0)
    (hf : ∀ t, f (t + 1) =
      if f t = 0 ∨ f t = n + t then 0
      else if f t < n + t then 2 * (n + t - f t) else 2 * (f t - (n + t)) - 1)
    (h : ∃ t, go t n (f 0) = n + t) : ∃ t, f t = n + t := by
  apply Classical.byContradiction
  intro hn
  have nh (i : Nat) : f i ≠ n + i := fun hi => hn ⟨i, hi⟩
  have eq (t i : Nat) (hpos : 0 < f i) : go t (n + i) (f i) = f (i + t) := by
    induction t generalizing i with
    | zero => rfl
    | succ t ih =>
      have hs : f (i + 1) = f0 (n+i) (f i) := by
        rw [hf, if_neg (fun hx => hx.elim (Nat.ne_of_gt hpos) (nh i))]
        change _ = 2 * (n+i - f i) + (2 * (f i - (n+i)) - 1)
        split <;> omega
      have hpos' : 0 < f (i + 1) := by
        rw [hs]
        change 0 < 2 * (n+i - f i) + (2 * (f i - (n+i)) - 1)
        have := nh i
        omega
      rw [go, ← hs, show n + i + 1 = n + (i + 1) by omega, ih (i + 1) hpos']
      rw [show i + 1 + t = i + (t + 1) by omega]
  obtain ⟨t, ht⟩ := h
  have he := eq t 0 h0
  rw [Nat.zero_add] at he
  exact nh t (he.symm.trans ht)

def Cover (lo : Nat) : Prop :=
  ∀ i p : Nat, lo ≤ i → i ≤ 300 → p < 2*i → 2*i ≤ p+3 → ∃ t, go t i p = i+t

theorem prepend {i : Nat}
    (h1 : ∃ t, go t i (2*i-1) = i+t)
    (h2 : ∃ t, go t i (2*i-2) = i+t)
    (h3 : ∃ t, go t i (2*i-3) = i+t)
    (tail : Cover (i+1)) : Cover i := by
  intro n p h u a b
  rcases Nat.eq_or_lt_of_le h with rfl | lt
  · have casesP : p = 2*i-1 ∨ p = 2*i-2 ∨ p = 2*i-3 := by omega
    rcases casesP with rfl | rfl | rfl
    · exact h1
    · exact h2
    · exact h3
  · exact tail n p lt u a b

theorem cover301 : Cover 301 := by
  intro i p a b
  omega

theorem cover278 : Cover 278 :=
  prepend hit278_1 hit278_2 hit278_3 <|
  prepend hit279_1 hit279_2 hit279_3 <|
  prepend hit280_1 hit280_2 hit280_3 <|
  prepend hit281_1 hit281_2 hit281_3 <|
  prepend hit282_1 hit282_2 hit282_3 <|
  prepend hit283_1 hit283_2 hit283_3 <|
  prepend hit284_1 hit284_2 hit284_3 <|
  prepend hit285_1 hit285_2 hit285_3 <|
  prepend hit286_1 hit286_2 hit286_3 <|
  prepend hit287_1 hit287_2 hit287_3 <|
  prepend hit288_1 hit288_2 hit288_3 <|
  prepend hit289_1 hit289_2 hit289_3 <|
  prepend hit290_1 hit290_2 hit290_3 <|
  prepend hit291_1 hit291_2 hit291_3 <|
  prepend hit292_1 hit292_2 hit292_3 <|
  prepend hit293_1 hit293_2 hit293_3 <|
  prepend hit294_1 hit294_2 hit294_3 <|
  prepend hit295_1 hit295_2 hit295_3 <|
  prepend hit296_1 hit296_2 hit296_3 <|
  prepend hit297_1 hit297_2 hit297_3 <|
  prepend hit298_1 hit298_2 hit298_3 <|
  prepend hit299_1 hit299_2 hit299_3 <|
  prepend hit300_1 hit300_2 hit300_3 <|
  cover301

theorem cover255 : Cover 255 :=
  prepend hit255_1 hit255_2 hit255_3 <|
  prepend hit256_1 hit256_2 hit256_3 <|
  prepend hit257_1 hit257_2 hit257_3 <|
  prepend hit258_1 hit258_2 hit258_3 <|
  prepend hit259_1 hit259_2 hit259_3 <|
  prepend hit260_1 hit260_2 hit260_3 <|
  prepend hit261_1 hit261_2 hit261_3 <|
  prepend hit262_1 hit262_2 hit262_3 <|
  prepend hit263_1 hit263_2 hit263_3 <|
  prepend hit264_1 hit264_2 hit264_3 <|
  prepend hit265_1 hit265_2 hit265_3 <|
  prepend hit266_1 hit266_2 hit266_3 <|
  prepend hit267_1 hit267_2 hit267_3 <|
  prepend hit268_1 hit268_2 hit268_3 <|
  prepend hit269_1 hit269_2 hit269_3 <|
  prepend hit270_1 hit270_2 hit270_3 <|
  prepend hit271_1 hit271_2 hit271_3 <|
  prepend hit272_1 hit272_2 hit272_3 <|
  prepend hit273_1 hit273_2 hit273_3 <|
  prepend hit274_1 hit274_2 hit274_3 <|
  prepend hit275_1 hit275_2 hit275_3 <|
  prepend hit276_1 hit276_2 hit276_3 <|
  prepend hit277_1 hit277_2 hit277_3 <|
  cover278

theorem cover232 : Cover 232 :=
  prepend hit232_1 hit232_2 hit232_3 <|
  prepend hit233_1 hit233_2 hit233_3 <|
  prepend hit234_1 hit234_2 hit234_3 <|
  prepend hit235_1 hit235_2 hit235_3 <|
  prepend hit236_1 hit236_2 hit236_3 <|
  prepend hit237_1 hit237_2 hit237_3 <|
  prepend hit238_1 hit238_2 hit238_3 <|
  prepend hit239_1 hit239_2 hit239_3 <|
  prepend hit240_1 hit240_2 hit240_3 <|
  prepend hit241_1 hit241_2 hit241_3 <|
  prepend hit242_1 hit242_2 hit242_3 <|
  prepend hit243_1 hit243_2 hit243_3 <|
  prepend hit244_1 hit244_2 hit244_3 <|
  prepend hit245_1 hit245_2 hit245_3 <|
  prepend hit246_1 hit246_2 hit246_3 <|
  prepend hit247_1 hit247_2 hit247_3 <|
  prepend hit248_1 hit248_2 hit248_3 <|
  prepend hit249_1 hit249_2 hit249_3 <|
  prepend hit250_1 hit250_2 hit250_3 <|
  prepend hit251_1 hit251_2 hit251_3 <|
  prepend hit252_1 hit252_2 hit252_3 <|
  prepend hit253_1 hit253_2 hit253_3 <|
  prepend hit254_1 hit254_2 hit254_3 <|
  cover255

theorem cover209 : Cover 209 :=
  prepend hit209_1 hit209_2 hit209_3 <|
  prepend hit210_1 hit210_2 hit210_3 <|
  prepend hit211_1 hit211_2 hit211_3 <|
  prepend hit212_1 hit212_2 hit212_3 <|
  prepend hit213_1 hit213_2 hit213_3 <|
  prepend hit214_1 hit214_2 hit214_3 <|
  prepend hit215_1 hit215_2 hit215_3 <|
  prepend hit216_1 hit216_2 hit216_3 <|
  prepend hit217_1 hit217_2 hit217_3 <|
  prepend hit218_1 hit218_2 hit218_3 <|
  prepend hit219_1 hit219_2 hit219_3 <|
  prepend hit220_1 hit220_2 hit220_3 <|
  prepend hit221_1 hit221_2 hit221_3 <|
  prepend hit222_1 hit222_2 hit222_3 <|
  prepend hit223_1 hit223_2 hit223_3 <|
  prepend hit224_1 hit224_2 hit224_3 <|
  prepend hit225_1 hit225_2 hit225_3 <|
  prepend hit226_1 hit226_2 hit226_3 <|
  prepend hit227_1 hit227_2 hit227_3 <|
  prepend hit228_1 hit228_2 hit228_3 <|
  prepend hit229_1 hit229_2 hit229_3 <|
  prepend hit230_1 hit230_2 hit230_3 <|
  prepend hit231_1 hit231_2 hit231_3 <|
  cover232

theorem cover186 : Cover 186 :=
  prepend hit186_1 hit186_2 hit186_3 <|
  prepend hit187_1 hit187_2 hit187_3 <|
  prepend hit188_1 hit188_2 hit188_3 <|
  prepend hit189_1 hit189_2 hit189_3 <|
  prepend hit190_1 hit190_2 hit190_3 <|
  prepend hit191_1 hit191_2 hit191_3 <|
  prepend hit192_1 hit192_2 hit192_3 <|
  prepend hit193_1 hit193_2 hit193_3 <|
  prepend hit194_1 hit194_2 hit194_3 <|
  prepend hit195_1 hit195_2 hit195_3 <|
  prepend hit196_1 hit196_2 hit196_3 <|
  prepend hit197_1 hit197_2 hit197_3 <|
  prepend hit198_1 hit198_2 hit198_3 <|
  prepend hit199_1 hit199_2 hit199_3 <|
  prepend hit200_1 hit200_2 hit200_3 <|
  prepend hit201_1 hit201_2 hit201_3 <|
  prepend hit202_1 hit202_2 hit202_3 <|
  prepend hit203_1 hit203_2 hit203_3 <|
  prepend hit204_1 hit204_2 hit204_3 <|
  prepend hit205_1 hit205_2 hit205_3 <|
  prepend hit206_1 hit206_2 hit206_3 <|
  prepend hit207_1 hit207_2 hit207_3 <|
  prepend hit208_1 hit208_2 hit208_3 <|
  cover209

theorem cover163 : Cover 163 :=
  prepend hit163_1 hit163_2 hit163_3 <|
  prepend hit164_1 hit164_2 hit164_3 <|
  prepend hit165_1 hit165_2 hit165_3 <|
  prepend hit166_1 hit166_2 hit166_3 <|
  prepend hit167_1 hit167_2 hit167_3 <|
  prepend hit168_1 hit168_2 hit168_3 <|
  prepend hit169_1 hit169_2 hit169_3 <|
  prepend hit170_1 hit170_2 hit170_3 <|
  prepend hit171_1 hit171_2 hit171_3 <|
  prepend hit172_1 hit172_2 hit172_3 <|
  prepend hit173_1 hit173_2 hit173_3 <|
  prepend hit174_1 hit174_2 hit174_3 <|
  prepend hit175_1 hit175_2 hit175_3 <|
  prepend hit176_1 hit176_2 hit176_3 <|
  prepend hit177_1 hit177_2 hit177_3 <|
  prepend hit178_1 hit178_2 hit178_3 <|
  prepend hit179_1 hit179_2 hit179_3 <|
  prepend hit180_1 hit180_2 hit180_3 <|
  prepend hit181_1 hit181_2 hit181_3 <|
  prepend hit182_1 hit182_2 hit182_3 <|
  prepend hit183_1 hit183_2 hit183_3 <|
  prepend hit184_1 hit184_2 hit184_3 <|
  prepend hit185_1 hit185_2 hit185_3 <|
  cover186

theorem cover140 : Cover 140 :=
  prepend hit140_1 hit140_2 hit140_3 <|
  prepend hit141_1 hit141_2 hit141_3 <|
  prepend hit142_1 hit142_2 hit142_3 <|
  prepend hit143_1 hit143_2 hit143_3 <|
  prepend hit144_1 hit144_2 hit144_3 <|
  prepend hit145_1 hit145_2 hit145_3 <|
  prepend hit146_1 hit146_2 hit146_3 <|
  prepend hit147_1 hit147_2 hit147_3 <|
  prepend hit148_1 hit148_2 hit148_3 <|
  prepend hit149_1 hit149_2 hit149_3 <|
  prepend hit150_1 hit150_2 hit150_3 <|
  prepend hit151_1 hit151_2 hit151_3 <|
  prepend hit152_1 hit152_2 hit152_3 <|
  prepend hit153_1 hit153_2 hit153_3 <|
  prepend hit154_1 hit154_2 hit154_3 <|
  prepend hit155_1 hit155_2 hit155_3 <|
  prepend hit156_1 hit156_2 hit156_3 <|
  prepend hit157_1 hit157_2 hit157_3 <|
  prepend hit158_1 hit158_2 hit158_3 <|
  prepend hit159_1 hit159_2 hit159_3 <|
  prepend hit160_1 hit160_2 hit160_3 <|
  prepend hit161_1 hit161_2 hit161_3 <|
  prepend hit162_1 hit162_2 hit162_3 <|
  cover163

theorem cover117 : Cover 117 :=
  prepend hit117_1 hit117_2 hit117_3 <|
  prepend hit118_1 hit118_2 hit118_3 <|
  prepend hit119_1 hit119_2 hit119_3 <|
  prepend hit120_1 hit120_2 hit120_3 <|
  prepend hit121_1 hit121_2 hit121_3 <|
  prepend hit122_1 hit122_2 hit122_3 <|
  prepend hit123_1 hit123_2 hit123_3 <|
  prepend hit124_1 hit124_2 hit124_3 <|
  prepend hit125_1 hit125_2 hit125_3 <|
  prepend hit126_1 hit126_2 hit126_3 <|
  prepend hit127_1 hit127_2 hit127_3 <|
  prepend hit128_1 hit128_2 hit128_3 <|
  prepend hit129_1 hit129_2 hit129_3 <|
  prepend hit130_1 hit130_2 hit130_3 <|
  prepend hit131_1 hit131_2 hit131_3 <|
  prepend hit132_1 hit132_2 hit132_3 <|
  prepend hit133_1 hit133_2 hit133_3 <|
  prepend hit134_1 hit134_2 hit134_3 <|
  prepend hit135_1 hit135_2 hit135_3 <|
  prepend hit136_1 hit136_2 hit136_3 <|
  prepend hit137_1 hit137_2 hit137_3 <|
  prepend hit138_1 hit138_2 hit138_3 <|
  prepend hit139_1 hit139_2 hit139_3 <|
  cover140

theorem cover94 : Cover 94 :=
  prepend hit94_1 hit94_2 hit94_3 <|
  prepend hit95_1 hit95_2 hit95_3 <|
  prepend hit96_1 hit96_2 hit96_3 <|
  prepend hit97_1 hit97_2 hit97_3 <|
  prepend hit98_1 hit98_2 hit98_3 <|
  prepend hit99_1 hit99_2 hit99_3 <|
  prepend hit100_1 hit100_2 hit100_3 <|
  prepend hit101_1 hit101_2 hit101_3 <|
  prepend hit102_1 hit102_2 hit102_3 <|
  prepend hit103_1 hit103_2 hit103_3 <|
  prepend hit104_1 hit104_2 hit104_3 <|
  prepend hit105_1 hit105_2 hit105_3 <|
  prepend hit106_1 hit106_2 hit106_3 <|
  prepend hit107_1 hit107_2 hit107_3 <|
  prepend hit108_1 hit108_2 hit108_3 <|
  prepend hit109_1 hit109_2 hit109_3 <|
  prepend hit110_1 hit110_2 hit110_3 <|
  prepend hit111_1 hit111_2 hit111_3 <|
  prepend hit112_1 hit112_2 hit112_3 <|
  prepend hit113_1 hit113_2 hit113_3 <|
  prepend hit114_1 hit114_2 hit114_3 <|
  prepend hit115_1 hit115_2 hit115_3 <|
  prepend hit116_1 hit116_2 hit116_3 <|
  cover117

theorem cover71 : Cover 71 :=
  prepend hit71_1 hit71_2 hit71_3 <|
  prepend hit72_1 hit72_2 hit72_3 <|
  prepend hit73_1 hit73_2 hit73_3 <|
  prepend hit74_1 hit74_2 hit74_3 <|
  prepend hit75_1 hit75_2 hit75_3 <|
  prepend hit76_1 hit76_2 hit76_3 <|
  prepend hit77_1 hit77_2 hit77_3 <|
  prepend hit78_1 hit78_2 hit78_3 <|
  prepend hit79_1 hit79_2 hit79_3 <|
  prepend hit80_1 hit80_2 hit80_3 <|
  prepend hit81_1 hit81_2 hit81_3 <|
  prepend hit82_1 hit82_2 hit82_3 <|
  prepend hit83_1 hit83_2 hit83_3 <|
  prepend hit84_1 hit84_2 hit84_3 <|
  prepend hit85_1 hit85_2 hit85_3 <|
  prepend hit86_1 hit86_2 hit86_3 <|
  prepend hit87_1 hit87_2 hit87_3 <|
  prepend hit88_1 hit88_2 hit88_3 <|
  prepend hit89_1 hit89_2 hit89_3 <|
  prepend hit90_1 hit90_2 hit90_3 <|
  prepend hit91_1 hit91_2 hit91_3 <|
  prepend hit92_1 hit92_2 hit92_3 <|
  prepend hit93_1 hit93_2 hit93_3 <|
  cover94

theorem cover48 : Cover 48 :=
  prepend hit48_1 hit48_2 hit48_3 <|
  prepend hit49_1 hit49_2 hit49_3 <|
  prepend hit50_1 hit50_2 hit50_3 <|
  prepend hit51_1 hit51_2 hit51_3 <|
  prepend hit52_1 hit52_2 hit52_3 <|
  prepend hit53_1 hit53_2 hit53_3 <|
  prepend hit54_1 hit54_2 hit54_3 <|
  prepend hit55_1 hit55_2 hit55_3 <|
  prepend hit56_1 hit56_2 hit56_3 <|
  prepend hit57_1 hit57_2 hit57_3 <|
  prepend hit58_1 hit58_2 hit58_3 <|
  prepend hit59_1 hit59_2 hit59_3 <|
  prepend hit60_1 hit60_2 hit60_3 <|
  prepend hit61_1 hit61_2 hit61_3 <|
  prepend hit62_1 hit62_2 hit62_3 <|
  prepend hit63_1 hit63_2 hit63_3 <|
  prepend hit64_1 hit64_2 hit64_3 <|
  prepend hit65_1 hit65_2 hit65_3 <|
  prepend hit66_1 hit66_2 hit66_3 <|
  prepend hit67_1 hit67_2 hit67_3 <|
  prepend hit68_1 hit68_2 hit68_3 <|
  prepend hit69_1 hit69_2 hit69_3 <|
  prepend hit70_1 hit70_2 hit70_3 <|
  cover71

theorem cover25 : Cover 25 :=
  prepend hit25_1 hit25_2 hit25_3 <|
  prepend hit26_1 hit26_2 hit26_3 <|
  prepend hit27_1 hit27_2 hit27_3 <|
  prepend hit28_1 hit28_2 hit28_3 <|
  prepend hit29_1 hit29_2 hit29_3 <|
  prepend hit30_1 hit30_2 hit30_3 <|
  prepend hit31_1 hit31_2 hit31_3 <|
  prepend hit32_1 hit32_2 hit32_3 <|
  prepend hit33_1 hit33_2 hit33_3 <|
  prepend hit34_1 hit34_2 hit34_3 <|
  prepend hit35_1 hit35_2 hit35_3 <|
  prepend hit36_1 hit36_2 hit36_3 <|
  prepend hit37_1 hit37_2 hit37_3 <|
  prepend hit38_1 hit38_2 hit38_3 <|
  prepend hit39_1 hit39_2 hit39_3 <|
  prepend hit40_1 hit40_2 hit40_3 <|
  prepend hit41_1 hit41_2 hit41_3 <|
  prepend hit42_1 hit42_2 hit42_3 <|
  prepend hit43_1 hit43_2 hit43_3 <|
  prepend hit44_1 hit44_2 hit44_3 <|
  prepend hit45_1 hit45_2 hit45_3 <|
  prepend hit46_1 hit46_2 hit46_3 <|
  prepend hit47_1 hit47_2 hit47_3 <|
  cover48

theorem cover2 : Cover 2 :=
  prepend hit2_1 hit2_2 hit2_3 <|
  prepend hit3_1 hit3_2 hit3_3 <|
  prepend hit4_1 hit4_2 hit4_3 <|
  prepend hit5_1 hit5_2 hit5_3 <|
  prepend hit6_1 hit6_2 hit6_3 <|
  prepend hit7_1 hit7_2 hit7_3 <|
  prepend hit8_1 hit8_2 hit8_3 <|
  prepend hit9_1 hit9_2 hit9_3 <|
  prepend hit10_1 hit10_2 hit10_3 <|
  prepend hit11_1 hit11_2 hit11_3 <|
  prepend hit12_1 hit12_2 hit12_3 <|
  prepend hit13_1 hit13_2 hit13_3 <|
  prepend hit14_1 hit14_2 hit14_3 <|
  prepend hit15_1 hit15_2 hit15_3 <|
  prepend hit16_1 hit16_2 hit16_3 <|
  prepend hit17_1 hit17_2 hit17_3 <|
  prepend hit18_1 hit18_2 hit18_3 <|
  prepend hit19_1 hit19_2 hit19_3 <|
  prepend hit20_1 hit20_2 hit20_3 <|
  prepend hit21_1 hit21_2 hit21_3 <|
  prepend hit22_1 hit22_2 hit22_3 <|
  prepend hit23_1 hit23_2 hit23_3 <|
  prepend hit24_1 hit24_2 hit24_3 <|
  cover25

end Kim

open Kim in
theorem OMA.solution : OMA.R_oeis_a007063_R1_H1_R2_H1_R1.H1 := by
  intro i p hu hi hp hx hy f h0 hf
  have hits : ∃ t, go t i p = i+t := by
    rcases Nat.eq_or_lt_of_le hi with rfl | lt
    · obtain rfl : p = 1 := by omega
      exact hit1_1
    · exact cover2 i p lt hu hx hy
  obtain ⟨t, ht⟩ := transfer i f (by omega) hf (by rw [h0]; exact hits)
  have zeros (k : Nat) : f (t+1+k) = 0 := by
    induction k with
    | zero => rw [Nat.add_zero, hf, if_pos (Or.inr ht)]
    | succ k ih => rw [← Nat.add_assoc, hf, if_pos (Or.inl ih)]
  refine ⟨1, by decide, fun m => ⟨t+1, ?_⟩⟩
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [zeros k, Nat.add_assoc (t+1) k 1, zeros (k+1)]
  simp

import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4` (p = 112).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4

variable {e : Nat}

/-- Colourings (true = red) on the cells below 238 whose cells in `[e, 237 - e]` agree with their mirrors. -/
def Sym (e N : Nat) (c : Nat → Bool) : Prop :=
  N = 238 ∧ ∀ x, e ≤ x → x < 238 - e → c x = c (237 - x)
def Goal (e N : Nat) (c : Nat → Bool) : Prop :=
  (∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 15) * d < N ∧
    ∀ t : Fin 16, t.val ≤ (if b then 2 else 15) → c (a + t.val * d) = b) ∨ ¬ Sym e N c
def Bit (m i : Nat) : Prop := m.testBit i = true
@[simp] lemma bit_or {a b i} : Bit (Nat.lor a b) i ↔ Bit a i ∨ Bit b i := by
  change (a ||| b).testBit i = true ↔ _; simp [Bit]
@[simp] lemma bit_and {a b i} : Bit (Nat.land a b) i ↔ Bit a i ∧ Bit b i := by
  change (a &&& b).testBit i = true ↔ _; simp [Bit]
@[simp] lemma bit_down {a k i} : Bit (Nat.shiftRight a k) i ↔ Bit a (i + k) := by
  change (a >>> k).testBit i = true ↔ _; simp [Bit, Nat.add_comm]
lemma bit_up {a k i} : Bit (Nat.shiftLeft a k) i ↔ k ≤ i ∧ Bit a (i - k) := by
  change (a <<< k).testBit i = true ↔ _
  simp [Bit, Nat.testBit_shiftLeft, decide_eq_true_eq]
lemma shl_eq (a b : Nat) : Nat.shiftLeft a b = a * 2 ^ b := Nat.shiftLeft_eq a b
lemma pow_dbl (n : Nat) : 2 ^ (360 * 2 ^ (n + 1)) = 2 ^ (360 * 2 ^ n) * 2 ^ (360 * 2 ^ n) := by
  rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add, Nat.pow_add]
lemma testBit_lor' (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := by
  change (a ||| b).testBit i = _; rw [Nat.testBit_lor]
lemma testBit_land' (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := by
  change (a &&& b).testBit i = _; rw [Nat.testBit_land]
lemma testBit_xor' (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i != b.testBit i) := by
  change (a ^^^ b).testBit i = _; simp [Nat.testBit_xor]
lemma testBit_shl' (a k i : Nat) : (Nat.shiftLeft a k).testBit i = (decide (k ≤ i) && a.testBit (i - k)) := by
  change (a <<< k).testBit i = _; rw [Nat.testBit_shiftLeft]
def low (n : Nat) : Nat := Nat.sub (Nat.shiftLeft 1 n) 1
@[simp] lemma bit_low {n i} : Bit (low n) i ↔ i < n := by
  change ((1 <<< n) - 1).testBit i = true ↔ _
  rw [Nat.shiftLeft_eq, one_mul]
  simp [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
def joinBits (k a b : Nat) : Nat :=
  Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)
lemma join_lo {k a b i} (hi : i < k) : Bit (joinBits k a b) i ↔ Bit a i := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit a i
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ k ≤ i := Nat.not_le_of_gt hi
  simp [hi, hnot]
lemma join_hi {k a b i} (hi : k ≤ i) : Bit (joinBits k a b) i ↔ Bit b (i - k) := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit b (i - k)
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ i < k := Nat.not_lt_of_ge hi
  simp [hi, hnot]
private lemma one_lt_two_pow_n (n : Nat) (hn : 0 < n) : 1 < 2 ^ n :=
  Nat.one_lt_two_pow (Nat.ne_of_gt hn)
private lemma one_lt_two_pow_360 : 1 < 2 ^ 360 := one_lt_two_pow_n 360 (by decide)
private lemma two_pow_lt_n (a b : Nat) (hab : a < b) : 2 ^ a < 2 ^ b :=
  Nat.pow_lt_pow_right Nat.one_lt_two hab
private lemma two_pow_238_lt_360 : 2 ^ 238 < 2 ^ 360 := two_pow_lt_n 238 360 (by decide)
private lemma two_pow_256_lt_360 : 2 ^ 256 < 2 ^ 360 := two_pow_lt_n 256 360 (by decide)
def tiles : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := tiles n m
    Nat.lor v (Nat.shiftLeft v (Nat.shiftLeft 360 n))
lemma tiles_shift_eq (n : Nat) : Nat.shiftLeft 360 n = 360 * 2 ^ n := by
  change 360 <<< n = 360 * 2 ^ n
  rw [Nat.shiftLeft_eq]
lemma tiles_bound (n : Nat) {m : Nat} (hm : m < 2 ^ 360) : tiles n m < 2 ^ (360 * 2 ^ n) := by
  induction n with
  | zero => rw [tiles, Nat.pow_zero, Nat.mul_one]; exact hm
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    change (tiles n m ||| (tiles n m <<< (360 * 2 ^ n))) < _
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by rw [Nat.pow_succ]; omega))
    · rw [Nat.shiftLeft_eq, Nat.pow_succ, show 360 * (2 ^ n * 2) = 360 * 2 ^ n + 360 * 2 ^ n by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)
lemma tile_bit (n : Nat) {m j x : Nat} (hm : m < 2 ^ 360) (hj : j < 2 ^ n) (hx : x < 360) :
    Bit (tiles n m) (360 * j + x) ↔ Bit m x := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    simp [tiles, this]
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    rw [bit_or, bit_up]
    by_cases h : j < 2 ^ n
    · have hlt : 360 * j + x < 360 * 2 ^ n := by omega
      simp [Nat.not_le_of_gt hlt, ih h]
    · have hh : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hle : 360 * 2 ^ n ≤ 360 * j + x := by omega
      have hzero : ¬ Bit (tiles n m) (360 * j + x) := by
        have hbound := lt_of_lt_of_le (tiles_bound n hm) (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
        simp [Bit, Nat.testBit_lt_two_pow hbound]
      simp only [hzero, false_or, hle, true_and]
      rw [show 360 * j + x - 360 * 2 ^ n = 360 * (j - 2 ^ n) + x by omega]
      exact ih hh
def AtBit (j m x : Nat) : Prop := Bit m (360 * j + x)
def Fact (N : Nat) (c : Nat → Bool) (b : Bool) (j m : Nat) : Prop :=
  ∀ x, x < N → AtBit j m x → c x = b
lemma fact_or {N c b j a d} (fa : Fact N c b j a) (fd : Fact N c b j d) :
    Fact N c b j (Nat.lor a d) :=
  fun x hx h => (bit_or.mp h).elim (fa x hx) (fd x hx)
lemma fact_and_left {N c b j a d} (fa : Fact N c b j a) : Fact N c b j (Nat.land a d) :=
  fun x hx h => fa x hx (bit_and.mp h).1
def Masked (N g m : Nat) : Prop :=
  ∀ j x, j < 2 ^ g → N ≤ x → x < 360 → ¬ AtBit j m x
lemma low_lt_360 {N : Nat} (hN : N ≤ 238) : low N < 2 ^ 360 := by
  change (1 <<< N) - 1 < 2 ^ 360
  rw [Nat.shiftLeft_eq, one_mul]
  have h0 : 2 ^ N - 1 < 2 ^ N := Nat.sub_lt (Nat.two_pow_pos N) (by decide)
  have h1 : 2 ^ N ≤ 2 ^ 238 := Nat.pow_le_pow_right (by decide) hN
  exact lt_trans (lt_of_lt_of_le h0 h1) two_pow_238_lt_360
lemma masked_M (N g : Nat) (hN : N ≤ 238) : Masked N g (tiles g (low N)) := by
  intro j x hj hlo hhi h
  have := bit_low.mp ((tile_bit g (low_lt_360 hN) hj hhi).mp h)
  omega
lemma masked_and_M {N g m : Nat} (hN : N ≤ 238) :
    Masked N g (Nat.land m (tiles g (low N))) :=
  fun j x hj hlo hhi h => masked_M N g hN j x hj hlo hhi (bit_and.mp h).2
lemma masked_and_left {N g a b : Nat} (ha : Masked N g a) : Masked N g (Nat.land a b) :=
  fun j x hj hlo hhi h => ha j x hj hlo hhi (bit_and.mp h).1
lemma masked_or {N g a b : Nat} (ha : Masked N g a) (hb : Masked N g b) :
    Masked N g (Nat.lor a b) :=
  fun j x hj hlo hhi h => (bit_or.mp h).elim (ha j x hj hlo hhi) (hb j x hj hlo hhi)
def shR1 (M k m : Nat) : Nat := Nat.land (Nat.shiftRight m k) M
def shL1 (M k m : Nat) : Nat := Nat.land (Nat.shiftLeft m k) M
lemma masked_shR1 {N g k m : Nat} (hN : N ≤ 238) :
    Masked N g (shR1 (tiles g (low N)) k m) := masked_and_M hN
lemma masked_shL1 {N g k m : Nat} (hN : N ≤ 238) :
    Masked N g (shL1 (tiles g (low N)) k m) := masked_and_M hN
lemma shR1_at {N g k m j x : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 122)
    (hm : Masked N g m) (h : AtBit j (shR1 (tiles g (low N)) k m) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (360 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp (bit_and.mp h).1
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)
lemma shL1_at {N g k m j x : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 122)
    (hm : Masked N g m) (h : AtBit j (shL1 (tiles g (low N)) k m) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp (bit_and.mp h).1
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 360 * j + x - k = 360 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 360 * (j' + 1) + x - k = 360 * j' + (360 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (360 + x - k) (by omega) (by omega) (by omega) hb)
lemma rawR_at {N g k m j x : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 122)
    (hm : Masked N g m) (h : AtBit j (Nat.shiftRight m k) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (360 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp h
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)
lemma rawL_at {N g k m j x : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 122)
    (hm : Masked N g m) (h : AtBit j (Nat.shiftLeft m k) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp h
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 360 * j + x - k = 360 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 360 * (j' + 1) + x - k = 360 * j' + (360 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (360 + x - k) (by omega) (by omega) (by omega) hb)
-- Shift by only one common difference at a time. With 122 bits of
-- padding, the adjacent pair and the projected cell stay in one lane.
def force3 (_M d r : Nat) : Nat :=
  let right := Nat.shiftRight r d
  let left := Nat.shiftLeft r d
  -- Compute the paired cells once, then project to both endpoints.
  let pairs := Nat.land r right
  Nat.lor (Nat.lor (Nat.shiftRight pairs d) (Nat.land left right))
    (Nat.shiftLeft pairs (Nat.add d d))
lemma project_pair {i d r : Nat}
    (h : Bit (Nat.shiftLeft (Nat.land r (Nat.shiftRight r d)) (Nat.add d d)) i) :
    Bit (Nat.shiftLeft (Nat.land r (Nat.shiftLeft r d)) d) i := by
  obtain ⟨hi, hp⟩ := bit_up.mp h
  change d + d ≤ i at hi
  obtain ⟨hl, hr⟩ := bit_and.mp hp
  have hright := bit_down.mp hr
  change Bit r (i - (d + d) + d) at hright
  change Bit r (i - (d + d)) at hl
  rw [show i - (d + d) + d = i - d by omega] at hright
  rw [show i - (d + d) = i - d - d by omega] at hl
  exact bit_up.mpr ⟨by omega, bit_and.mpr ⟨hright, bit_up.mpr ⟨by omega, hl⟩⟩⟩
lemma force3_sound {N : Nat} (hN : N ≤ 238) {c : Nat → Bool} {j g d r : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : d ≤ 122)
    (hmr : Masked N g r) (fr : Fact N c true j r) :
    Fact N c false j (force3 (tiles g (low N)) d r) := by
  intro x hx h
  unfold force3 at h
  dsimp only at h
  rcases bit_or.mp h with h12 | h3
  · rcases bit_or.mp h12 with h1 | h2
    · obtain ⟨hx1, hpair⟩ := rawR_at hN hj hx hd' (masked_and_left hmr) h1
      obtain ⟨hr1, hb⟩ := bit_and.mp hpair
      obtain ⟨hx2, hr2⟩ := rawR_at hN hj hx1 hd' hmr hb
      rw [show x + d + d = x + 2 * d by omega] at hx2 hr2
      cases hcx : c x with
      | false => rfl
      | true =>
        exfalso; apply hn; left
        refine ⟨true, x, d, hd, by change x + 2 * d < N; exact hx2, ?_⟩
        intro t ht; change t.val ≤ 2 at ht
        rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
        · simpa [ht0] using hcx
        · simpa [ht1] using fr _ hx1 hr1
        · simpa [ht2, Nat.mul_comm] using fr _ hx2 hr2
    · obtain ⟨ha, hb⟩ := bit_and.mp h2
      obtain ⟨hdx, hr0⟩ := rawL_at hN hj hx hd' hmr ha
      obtain ⟨hx2, hr2⟩ := rawR_at hN hj hx hd' hmr hb
      rw [show x + d = x - d + 2 * d by omega] at hx2 hr2
      cases hcx : c x with
      | false => rfl
      | true =>
        exfalso; apply hn; left
        refine ⟨true, x - d, d, hd, by change x - d + 2 * d < N; omega, ?_⟩
        intro t ht; change t.val ≤ 2 at ht
        rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
        · simpa [ht0] using fr _ (by omega) hr0
        · simpa [ht1, show x - d + d = x by omega] using hcx
        · simpa [ht2] using fr _ hx2 hr2
  · obtain ⟨hdx, hpair⟩ := rawL_at hN hj hx hd' (masked_and_left hmr) (project_pair h3)
    obtain ⟨hr1, hb⟩ := bit_and.mp hpair
    obtain ⟨hdx', hr0⟩ := rawL_at hN hj (by omega) hd' hmr hb
    rw [show x - d - d = x - 2 * d by omega] at hr0
    have hx1 : x - d < N := by omega
    rw [show x - d = x - 2 * d + d by omega] at hx1 hr1
    cases hcx : c x with
    | false => rfl
    | true =>
      exfalso; apply hn; left
      refine ⟨true, x - 2 * d, d, hd, by change x - 2 * d + 2 * d < N; omega, ?_⟩
      intro t ht; change t.val ≤ 2 at ht
      rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
      · simpa [ht0] using fr _ (by omega) hr0
      · simpa [ht1, show x - 2 * d + d = x - 2 * d + d by rfl] using fr _ hx1 hr1
      · simpa [ht2, show x - 2 * d + 2 * d = x by omega] using hcx
def Run (N : Nat) (c : Nat → Bool) (j d p r : Nat) : Prop :=
  ∀ x, x < N → AtBit j r x → x + (p - 1) * d < N ∧ ∀ t < p, c (x + t * d) = false
lemma run1_ok {N c j d b} (fb : Fact N c false j b) : Run N c j d 1 b := by
  intro x hx hb; refine ⟨by simpa using hx, fun t ht => ?_⟩
  have : t = 0 := by omega
  simpa [this] using fb x hx hb
lemma run_join {N c j g d p q a b} (hN : N ≤ 238) (hj : j < 2 ^ g)
    (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 122) (hmb : Masked N g b)
    (ha : Run N c j d p a) (hb : Run N c j d q b) :
    Run N c j d (p + q) (Nat.land a (Nat.shiftRight b (p * d))) := by
  intro x hx h
  obtain ⟨ha0, hb0⟩ := bit_and.mp h
  obtain ⟨hpa, hca⟩ := ha x hx ha0
  obtain ⟨hxp, hbb⟩ := rawR_at hN hj hx hpd hmb hb0
  obtain ⟨hqb, hcb⟩ := hb (x + p * d) hxp hbb
  refine ⟨?_, fun t ht => ?_⟩
  · have : (p + q - 1) * d = p * d + (q - 1) * d := by rw [Nat.add_sub_assoc hq, Nat.add_mul]
    omega
  by_cases hlt : t < p
  · exact hca t hlt
  · have := hcb (t - p) (by omega)
    rwa [show x + p * d + (t - p) * d = x + t * d by rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le (by omega)]] at this
def Need (N : Nat) (c : Nat → Bool) (j d p s : Nat) : Prop :=
  ∀ x, x < N → AtBit j s x → x + (p - 1) * d < N ∧ ∃ t < p, c (x + t * d) = true
lemma st15_need {N : Nat} (hN : N ≤ 238) {c : Nat → Bool} {j g d : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : d ≤ 15) :
    Need N c j d 16 (shR1 (tiles g (low N)) (7 * d) (shR1 (tiles g (low N)) (8 * d) (tiles g (low N)))) := by
  intro x hx h
  obtain ⟨hx7, h8⟩ := shR1_at hN hj hx (by omega) (masked_shR1 hN) h
  obtain ⟨hx1, _⟩ := shR1_at hN hj hx7 (by omega) (masked_M N g hN) h8
  rw [show x + 7 * d + 8 * d = x + 15 * d by omega] at hx1
  refine ⟨hx1, ?_⟩
  by_contra hno
  push Not at hno
  apply hn; left
  refine ⟨false, x, d, hd, by simpa using hx1, ?_⟩
  intro t ht
  exact Bool.eq_false_iff.mpr (hno t.val (by omega))
lemma need_left {N : Nat} (hN : N ≤ 238) {c j g d p q st r}
    (hj : j < 2 ^ g) (hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 122) (hmr : Masked N g r)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d q r) :
    Need N c j d p (Nat.land st (Nat.shiftRight r (p * d))) := by
  intro x hx h
  obtain ⟨hst, hsr⟩ := bit_and.mp h
  obtain ⟨hx1, t, ht, hct⟩ := hs x hx hst
  obtain ⟨hxp, hrx⟩ := rawR_at hN hj hx hpd hmr hsr
  obtain ⟨_, hcr⟩ := hr (x + p * d) hxp hrx
  refine ⟨?_, ?_⟩
  · have hmul : (p - 1) * d ≤ (p + q - 1) * d := Nat.mul_le_mul_right d (by omega)
    omega
  by_cases hlt : t < p
  · exact ⟨t, hlt, hct⟩
  · have hf := hcr (t - p) (by omega)
    rw [show x + p * d + (t - p) * d = x + t * d by rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le (by omega)]] at hf
    rw [hf] at hct
    exact False.elim (Bool.noConfusion hct)
lemma need_right {N : Nat} (hN : N ≤ 238) {c j g d p q st r}
    (hj : j < 2 ^ g) (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 122) (hmst : Masked N g st)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d p r) :
    Need N c j d q (shL1 (tiles g (low N)) (p * d) (Nat.land st r)) := by
  intro x hx h
  obtain ⟨hpx, hsr⟩ := shL1_at hN hj hx hpd (masked_and_left hmst) h
  obtain ⟨hst, hrr⟩ := bit_and.mp hsr
  obtain ⟨hx1, t, ht, hct⟩ := hs (x - p * d) (by omega) hst
  obtain ⟨_, hcr⟩ := hr (x - p * d) (by omega) hrr
  refine ⟨?_, ?_⟩
  · have : (p + q - 1) * d = p * d + (q - 1) * d := by rw [Nat.add_sub_assoc hq, Nat.add_mul]
    omega
  by_cases hlt : t < p
  · have hf := hcr t hlt; rw [hf] at hct; exact False.elim (Bool.noConfusion hct)
  · refine ⟨t - p, by omega, ?_⟩
    have ht_eq : x + (t - p) * d = x - p * d + t * d := by
      have hp1 : p + (t - p) = t := by omega
      calc x + (t - p) * d
        _ = (x - p * d + p * d) + (t - p) * d := by rw [Nat.sub_add_cancel hpx]
        _ = x - p * d + (p + (t - p)) * d := by rw [Nat.add_assoc, ← Nat.add_mul]
        _ = x - p * d + t * d := by rw [hp1]
    rwa [ht_eq]
lemma need_or {N c j d p a b} (ha : Need N c j d p a) (hb : Need N c j d p b) :
    Need N c j d p (Nat.lor a b) :=
  fun x hx h => (bit_or.mp h).elim (ha x hx) (hb x hx)
lemma force2_ok {N : Nat} (hN : N ≤ 238) {c j g d st b}
    (hj : j < 2 ^ g) (hd : d ≤ 122) (hmst : Masked N g st) (hmb : Masked N g b)
    (hs : Need N c j d 2 st) (fb : Fact N c false j b) :
    Fact N c true j
      (Nat.lor (Nat.land st (Nat.shiftRight b d)) (shL1 (tiles g (low N)) d (Nat.land st b))) := by
  intro x hx h
  rcases bit_or.mp h with h1 | h2
  · obtain ⟨bst, br⟩ := bit_and.mp h1
    obtain ⟨_, t, ht, hct⟩ := hs x hx bst
    obtain ⟨hx1, bb⟩ := rawR_at hN hj hx hd hmb br
    have hf1 := fb _ hx1 bb
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · simpa using hct
    · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
  · obtain ⟨hdx, hsb⟩ := shL1_at hN hj hx hd (masked_and_left hmst) h2
    obtain ⟨bst, bb⟩ := bit_and.mp hsb
    obtain ⟨_, t, ht, hct⟩ := hs (x - d) (by omega) bst
    have hf0 := fb _ (by omega) bb
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
    · rw [Nat.one_mul, show x - d + d = x by omega] at hct; exact hct
lemma need_one {N c j d s} (hs : Need N c j d 1 s) : Fact N c true j s := by
  intro x hx h
  obtain ⟨_, t, ht, hct⟩ := hs x hx h
  have ht0 : t = 0 := by omega
  simpa [ht0] using hct
def force15 (M d b : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d8 := 8 * d
  let b2 := Nat.land b (Nat.shiftRight b d)
  let b4 := Nat.land b2 (Nat.shiftRight b2 d2)
  let b8 := Nat.land b4 (Nat.shiftRight b4 d4)
  let st16 := shR1 M (7 * d) (shR1 M (8 * d) M)
  let st8 := Nat.lor (Nat.land st16 (Nat.shiftRight b8 d8)) (shL1 M d8 (Nat.land st16 b8))
  let st4 := Nat.lor (Nat.land st8 (Nat.shiftRight b4 d4)) (shL1 M d4 (Nat.land st8 b4))
  let st2 := Nat.lor (Nat.land st4 (Nat.shiftRight b2 d2)) (shL1 M d2 (Nat.land st4 b2))
  Nat.lor (Nat.land st2 (Nat.shiftRight b d)) (shL1 M d (Nat.land st2 b))
lemma force15_sound {N : Nat} (hN : N ≤ 238) {c : Nat → Bool} {j g d b : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : d ≤ 15)
    (hmb : Masked N g b) (fb : Fact N c false j b) :
    Fact N c true j (force15 (tiles g (low N)) d b) := by
  let M := tiles g (low N)
  let b2 := Nat.land b (Nat.shiftRight b d)
  let b4 := Nat.land b2 (Nat.shiftRight b2 (2 * d))
  let b8 := Nat.land b4 (Nat.shiftRight b4 (4 * d))
  let st16 := shR1 M (7 * d) (shR1 M (8 * d) M)
  let st8 := Nat.lor (Nat.land st16 (Nat.shiftRight b8 (8 * d))) (shL1 M (8 * d) (Nat.land st16 b8))
  let st4 := Nat.lor (Nat.land st8 (Nat.shiftRight b4 (4 * d))) (shL1 M (4 * d) (Nat.land st8 b4))
  let st2 := Nat.lor (Nat.land st4 (Nat.shiftRight b2 (2 * d))) (shL1 M (2 * d) (Nat.land st4 b2))
  have hr1 : Run N c j d 1 b := run1_ok fb
  have hr2 : Run N c j d 2 b2 := by
    simpa [b2, Nat.one_mul] using run_join hN (p := 1) (q := 1) hj (by decide) (by decide) (by omega) hmb hr1 hr1
  have hmb2 : Masked N g b2 := masked_and_left hmb
  have hr4 : Run N c j d 4 b4 :=
    run_join hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 hr2 hr2
  have hmb4 : Masked N g b4 := masked_and_left hmb2
  have hr8 : Run N c j d 8 b8 :=
    run_join hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 hr4 hr4
  have hmb8 : Masked N g b8 := masked_and_left hmb4
  have h16 : Need N c j d 16 st16 := st15_need hN hj hn hd hd'
  have hm16 : Masked N g st16 := masked_shR1 hN
  have h8 : Need N c j d 8 st8 := need_or
    (need_left hN (p := 8) (q := 8) hj (by decide) (by decide) (by omega) hmb8 h16 hr8)
    (need_right hN (p := 8) (q := 8) hj (by decide) (by decide) (by omega) hm16 h16 hr8)
  have hm8 : Masked N g st8 := masked_or (masked_and_left hm16) (masked_shL1 hN)
  have h4 : Need N c j d 4 st4 := need_or
    (need_left hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 h8 hr4)
    (need_right hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hm8 h8 hr4)
  have hm4 : Masked N g st4 := masked_or (masked_and_left hm8) (masked_shL1 hN)
  have h2 : Need N c j d 2 st2 := need_or
    (need_left hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 h4 hr2)
    (need_right hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hm4 h4 hr2)
  have hm2 : Masked N g st2 := masked_or (masked_and_left hm4) (masked_shL1 hN)
  exact force2_ok hN hj (by omega) hm2 hmb h2 fb
def gatherAcc (f : Nat → Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => gatherAcc f n (Nat.lor acc (f (Nat.add n 1)))
lemma gatherAcc_fact {N c b j} {f : Nat → Nat} :
    ∀ n acc, (∀ d, 0 < d → d ≤ n → Fact N c b j (f d)) → Fact N c b j acc →
      Fact N c b j (gatherAcc f n acc)
  | 0, _, _, ha => ha
  | n + 1, acc, hf, ha =>
    gatherAcc_fact n (Nat.lor acc (f (n + 1)))
      (fun d hd1 hdn => hf d hd1 (Nat.le_succ_of_le hdn))
      (fact_or ha (hf (n + 1) (Nat.succ_pos n) (Nat.le_refl _)))
/-- Exchange the bit blocks of length `k` selected by the pattern `p` in each lane. -/
def swp (P k m : Nat) : Nat :=
  Nat.lor (Nat.shiftLeft (Nat.land m P) k) (Nat.land (Nat.shiftRight m k) P)
def SwpOk (p k : Nat) : Prop :=
  p < 2 ^ 256 ∧ k ≤ 128 ∧ ∀ y, y < 256 → p.testBit y = true →
    y ^^^ k = y + k ∧ (y + k) ^^^ k = y
instance (p k : Nat) : Decidable (SwpOk p k) := by unfold SwpOk; infer_instance
lemma swp_at {g p k m j x : Nat} (hp : SwpOk p k) (hj : j < 2 ^ g) (hx : x < 256)
    (h : AtBit j (swp (tiles g p) k m) x) : AtBit j m (x ^^^ k) := by
  obtain ⟨hlt, hk, hq⟩ := hp
  have hp360 : p < 2 ^ 360 := lt_trans hlt two_pow_256_lt_360
  have hsmall : ∀ y, Bit p y → y < 256 := fun y hy => by
    by_contra hge
    have hz := Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt
      (Nat.pow_le_pow_right (by decide) (by omega : 256 ≤ y)))
    rw [Bit, hz] at hy
    exact Bool.noConfusion hy
  rcases bit_or.mp h with h1 | h2
  · obtain ⟨hle, hb⟩ := bit_up.mp h1
    obtain ⟨hm, ht⟩ := bit_and.mp hb
    by_cases hkx : k ≤ x
    · rw [show 360 * j + x - k = 360 * j + (x - k) by omega] at hm ht
      have hpx := (tile_bit g hp360 hj (by omega)).mp ht
      have he := (hq (x - k) (by omega) hpx).2
      rw [Nat.sub_add_cancel hkx] at he
      rw [he]
      exact hm
    · cases j with
      | zero => omega
      | succ j' =>
        rw [show 360 * (j' + 1) + x - k = 360 * j' + (360 + x - k) by omega] at ht
        have hpx := (tile_bit g hp360 (by omega) (by omega)).mp ht
        have hlt := hsmall _ hpx
        have he := (hq _ hlt hpx).1
        have hbound := Nat.xor_lt_two_pow (n := 8) hlt (by change k < 256; omega)
        rw [he] at hbound
        change 360 + x - k + k < 256 at hbound
        omega
  · obtain ⟨hm, ht⟩ := bit_and.mp h2
    have hpx := (tile_bit g hp360 hj (by omega)).mp ht
    rw [(hq x hx hpx).1]
    simpa [AtBit, Nat.add_assoc] using bit_down.mp hm
def pat128 : Nat := 0xffffffffffffffffffffffffffffffff
lemma pat128_ok : SwpOk pat128 128 := by decide +kernel
def pat64 : Nat := 0xffffffffffffffff0000000000000000ffffffffffffffff
lemma pat64_ok : SwpOk pat64 64 := by decide +kernel
def pat32 : Nat := 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
lemma pat32_ok : SwpOk pat32 32 := by decide +kernel
def pat16 : Nat := 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff
lemma pat16_ok : SwpOk pat16 16 := by decide +kernel
def pat8 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff
lemma pat8_ok : SwpOk pat8 8 := by decide +kernel
def pat4 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
lemma pat4_ok : SwpOk pat4 4 := by decide +kernel
def pat2 : Nat := 0x3333333333333333333333333333333333333333333333333333333333333333
lemma pat2_ok : SwpOk pat2 2 := by decide +kernel
def pat1 : Nat := 0x5555555555555555555555555555555555555555555555555555555555555555
lemma pat1_ok : SwpOk pat1 1 := by decide +kernel
/-- Reverse the low 256 bits of each lane. -/
def rev (g m : Nat) : Nat :=
  (swp (tiles g pat1) 1
    (swp (tiles g pat2) 2
    (swp (tiles g pat4) 4
    (swp (tiles g pat8) 8
    (swp (tiles g pat16) 16
    (swp (tiles g pat32) 32
    (swp (tiles g pat64) 64
    (swp (tiles g pat128) 128
    m))))))))
lemma xor_all : ∀ x, x < 256 → (((((((x ^^^ 1) ^^^ 2) ^^^ 4) ^^^ 8) ^^^ 16) ^^^ 32) ^^^ 64) ^^^ 128 = 255 - x := by
  decide +kernel
lemma xor256 {x k : Nat} (hx : x < 256) (hk : k < 256) : x ^^^ k < 256 :=
  Nat.xor_lt_two_pow (n := 8) hx hk
lemma rev_at {g m j x : Nat} (hj : j < 2 ^ g) (hx : x < 256) (h : AtBit j (rev g m) x) :
    AtBit j m (255 - x) := by
  unfold rev at h
  have h0 := swp_at pat1_ok hj hx h
  have b0 := xor256 hx (by decide : 1 < 256)
  have h1 := swp_at pat2_ok hj b0 h0
  have b1 := xor256 b0 (by decide : 2 < 256)
  have h2 := swp_at pat4_ok hj b1 h1
  have b2 := xor256 b1 (by decide : 4 < 256)
  have h3 := swp_at pat8_ok hj b2 h2
  have b3 := xor256 b2 (by decide : 8 < 256)
  have h4 := swp_at pat16_ok hj b3 h3
  have b4 := xor256 b3 (by decide : 16 < 256)
  have h5 := swp_at pat32_ok hj b4 h4
  have b5 := xor256 b4 (by decide : 32 < 256)
  have h6 := swp_at pat64_ok hj b5 h5
  have b6 := xor256 b5 (by decide : 64 < 256)
  have h7 := swp_at pat128_ok hj b6 h6
  have b7 := xor256 b6 (by decide : 128 < 256)
  rwa [xor_all x hx] at h7
/-- The cells in `[e, 237 - e]`. -/
def maskE (e : Nat) : Nat :=
  Nat.land (Nat.shiftLeft (low (238 - 2 * e)) e) (low 238)
lemma maskE_lt : maskE e < 2 ^ 360 :=
  lt_of_le_of_lt Nat.and_le_right (low_lt_360 (by decide))
lemma maskE_bit {x : Nat} (h : Bit (maskE e) x) : e ≤ x ∧ x < 238 - e := by
  obtain ⟨h1, _⟩ := bit_and.mp h
  obtain ⟨h2, h3⟩ := bit_up.mp h1
  have h4 := bit_low.mp h3
  omega
/-- Add the mirror images of all marked cells selected by `F`. -/
def foldM (g F m : Nat) : Nat :=
  Nat.lor m (Nat.land (Nat.shiftRight (rev g m) 18) F)
lemma foldM_fact {N g j m : Nat} {c : Nat → Bool} {v : Bool} (hj : j < 2 ^ g)
    (hs : Sym e N c) (hf : Fact N c v j m) :
    Fact N c v j (foldM g (tiles g (maskE e)) m) := by
  obtain ⟨rfl, hs⟩ := hs
  intro x hx h
  rcases bit_or.mp h with h | h
  · exact hf x hx h
  · obtain ⟨hr, hF⟩ := bit_and.mp h
    have hr' : AtBit j (rev g m) (x + 18) := by
      simpa [AtBit, Nat.add_assoc] using bit_down.mp hr
    have h1 := rev_at hj (by omega) hr'
    rw [show 255 - (x + 18) = 237 - x by omega] at h1
    have hc := hf (237 - x) (by omega) h1
    obtain ⟨h2, h3⟩ := maskE_bit ((tile_bit g maskE_lt hj (by omega)).mp hF)
    rw [hs x h2 h3]
    exact hc
def step (e g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let F := tiles g (maskE e)
  let r0 := Nat.land (foldM g F s.1) M
  let b := Nat.land (foldM g F (gatherAcc (fun d => force3 M d r0) 118 s.2)) M
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 r0) M
  (r, b)
def advance (e g M : Nat) : Nat → (Nat × Nat) → (Nat × Nat)
  | 0, s => s
  | n + 1, s => advance e g M n (step e g M s)
def StateOk (N g j : Nat) (c : Nat → Bool) (s : Nat × Nat) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2 ∧ Masked N g s.1 ∧ Masked N g s.2 ∧
    s.1 < 2 ^ (360 * 2 ^ g) ∧ s.2 < 2 ^ (360 * 2 ^ g)
lemma land_lt_of_lt {a b k : Nat} (hb : b < k) : Nat.land a b < k :=
  lt_of_le_of_lt Nat.and_le_right hb
lemma step_sound {N g j : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal e N c) {s : Nat × Nat} (hs : StateOk N g j c s) :
    StateOk N g j c (step e g (tiles g (low N)) s) := by
  rcases hs with ⟨fr, fb, _, _, _, _⟩
  have hsym : Sym e N c := by
    by_contra h
    exact hn (Or.inr h)
  let M := tiles g (low N)
  let F := tiles g (maskE e)
  have hMlt : M < 2 ^ (360 * 2 ^ g) := tiles_bound g (low_lt_360 hN)
  let r0 := Nat.land (foldM g F s.1) M
  have fr0 : Fact N c true j r0 := fact_and_left (foldM_fact hj hsym fr)
  have hmr0 : Masked N g r0 := masked_and_M hN
  let b := Nat.land (foldM g F (gatherAcc (fun d => force3 M d r0) 118 s.2)) M
  have fb' : Fact N c false j b := fact_and_left <| foldM_fact hj hsym <| gatherAcc_fact 118 s.2
    (fun d hd1 hd108 => force3_sound hN hj hn hd1 (by omega) hmr0 fr0) fb
  have hmb' : Masked N g b := masked_and_M hN
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 r0) M
  have fr' : Fact N c true j r := fact_and_left <| gatherAcc_fact 15 r0
    (fun d hd1 hd15 => force15_sound hN hj hn hd1 hd15 hmb' fb') fr0
  exact ⟨fr', fb', masked_and_M hN, hmb', land_lt_of_lt hMlt, land_lt_of_lt hMlt⟩
lemma advance_sound {N g j : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal e N c) : ∀ k s, StateOk N g j c s → StateOk N g j c (advance e g (tiles g (low N)) k s)
  | 0, _, hs => hs
  | k + 1, s, hs => advance_sound hN hj hn k (step e g (tiles g (low N)) s) (step_sound hN hj hn hs)
def diffuse : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := diffuse n m
    Nat.lor v (Nat.shiftRight v (Nat.shiftLeft 1 n))
lemma diffuse_bit : ∀ n m i, Bit (diffuse n m) i ↔ ∃ y < 2 ^ n, Bit m (i + y)
  | 0, m, i => by
    constructor
    · intro h; exact ⟨0, by decide, by simpa [diffuse] using h⟩
    · rintro ⟨y, hy, h⟩; have hy0 : y = 0 := by omega
      subst hy0; exact h
  | n + 1, m, i => by
    rw [diffuse]
    rw [bit_or, bit_down, shl_eq, one_mul, diffuse_bit n m i, diffuse_bit n m (i + 2 ^ n)]
    constructor
    · rintro (⟨y, hy, h⟩ | ⟨y, hy, h⟩)
      · exact ⟨y, lt_of_lt_of_le hy (Nat.le_mul_of_pos_right _ (by decide)), h⟩
      · refine ⟨2 ^ n + y, ?_, ?_⟩
        · rw [Nat.pow_succ, Nat.mul_two]; omega
        · rwa [← Nat.add_assoc]
    · rintro ⟨y, hy, h⟩
      rw [Nat.pow_succ, Nat.mul_two] at hy
      by_cases hlt : y < 2 ^ n
      · exact Or.inl ⟨y, hlt, h⟩
      · refine Or.inr ⟨y - 2 ^ n, by omega, ?_⟩
        rwa [Nat.add_assoc, Nat.add_sub_of_le (by omega)]
lemma succ_testBit_uniq : ∀ (y n z : Nat), y < z →
    (n + 1).testBit y = true → (n + 1).testBit z = n.testBit z
  | 0, n, z, hz, hy => by
    rcases z with _ | z'
    · omega
    · rcases Nat.mod_two_eq_zero_or_one n with hm | hm
      · have hne : n = 2 * (n / 2) := by omega
        have hdiv : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        rw [hne]
        simp [Nat.testBit_succ, hdiv]
      · have hodd : n + 1 = 2 * (n / 2 + 1) := by omega
        rw [hodd] at hy
        simp [Nat.testBit_zero] at hy
  | y + 1, n, z, hz, hy => by
    rcases z with _ | z'
    · omega
    · by_cases heven : n % 2 = 0
      · have hne : n = 2 * (n / 2) := by omega
        have hdiv : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        rw [hne]
        simp [Nat.testBit_succ, hdiv]
      · have hno : n = 2 * (n / 2) + 1 := by omega
        have hsucc : n + 1 = 2 * (n / 2 + 1) := by omega
        have hdiv1 : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        have hdiv2 : (2 * (n / 2 + 1)) / 2 = n / 2 + 1 := by omega
        rw [hsucc, hno] at hy ⊢
        simp only [Nat.testBit_succ, hdiv1, hdiv2] at hy ⊢
        exact succ_testBit_uniq y (n / 2) z' (by omega) hy
lemma xor_sub_one_uniq {x xg y z : Nat} (hxg : 1 ≤ xg)
    (hxy : ∀ i, Bit x i → Bit xg i) (hyz : y < z)
    (hy : Bit (Nat.land x (Nat.xor xg (Nat.sub xg 1))) y)
    (hz : Bit (Nat.land x (Nat.xor xg (Nat.sub xg 1))) z) : False := by
  have hxgy : xg.testBit y = true := hxy y (bit_and.mp hy).1
  have hxorz : (xg ^^^ (xg - 1)).testBit z = true := (bit_and.mp hz).2
  rw [Nat.testBit_xor] at hxorz
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' hxg
  rw [hn, show n + 1 - 1 = n by omega] at hxorz
  rw [hn] at hxgy
  have heq := succ_testBit_uniq y n z hyz hxgy
  rw [heq] at hxorz
  simp at hxorz
lemma testBit_eq_zero_div (x i : Nat) : x.testBit i = (x / 2 ^ i).testBit 0 := by
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow]
lemma testBit_zero_add_two_mul (x y : Nat) : (x + 2 * y).testBit 0 = x.testBit 0 := by
  simp [Nat.testBit_zero]
lemma eq_testBit_add_pow {S a b : Nat} (ha : a < 2 ^ S) :
    a + b * 2 ^ S = Nat.lor a (Nat.shiftLeft b S) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_lor', testBit_shl']
  by_cases hi : i < S
  · simp only [Nat.not_le_of_gt hi, decide_false, Bool.false_and, Bool.or_false]
    have hpowS : 2 ^ S = 2 ^ (S - i) * 2 ^ i := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    have hdiv : (a + b * 2 ^ S) / 2 ^ i = a / 2 ^ i + b * 2 ^ (S - i) := by
      rw [hpowS, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _)]
    have hpow : 2 ^ (S - i) = 2 * 2 ^ (S - i - 1) := by
      calc 2 ^ (S - i) = 2 ^ (1 + (S - i - 1)) := by congr 1; omega
        _ = 2 * 2 ^ (S - i - 1) := by rw [Nat.pow_add, Nat.pow_one]
    rw [testBit_eq_zero_div (a + b * 2 ^ S), testBit_eq_zero_div a, hdiv, hpow,
        Nat.mul_left_comm b 2 _, testBit_zero_add_two_mul]
  · have hle : S ≤ i := by omega
    have hzero : a.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hle))
    simp only [hle, decide_true, Bool.true_and, hzero, Bool.false_or]
    have hdivS : (a + b * 2 ^ S) / 2 ^ S = b := by
      rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt ha, Nat.zero_add]
    rw [testBit_eq_zero_div (a + b * 2 ^ S), testBit_eq_zero_div b]
    conv_lhs => rw [show i = S + (i - S) by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul, hdivS]
lemma lor_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.lor (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.lor a1 b1 + Nat.lor a2 b2 * 2 ^ S := by
  have hor_lt : Nat.lor a1 b1 < 2 ^ S := Nat.or_lt_two_pow ha1 hb1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hor_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_lor', testBit_shl']
  by_cases hi : S ≤ i <;> simp [hi, Bool.or_assoc, Bool.or_left_comm]
lemma land_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.land (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.land a1 b1 + Nat.land a2 b2 * 2 ^ S := by
  have hand_lt : Nat.land a1 b1 < 2 ^ S := lt_of_le_of_lt Nat.and_le_left ha1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hand_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_land', testBit_lor', testBit_shl']
  by_cases hi : S ≤ i
  · have h1 : a1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha1 (Nat.pow_le_pow_right (by decide) hi))
    have h2 : b1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hb1 (Nat.pow_le_pow_right (by decide) hi))
    simp [hi, h1, h2]
  · simp [hi]
lemma xor_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.xor (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.xor a1 b1 + Nat.xor a2 b2 * 2 ^ S := by
  have hxor_lt : Nat.xor a1 b1 < 2 ^ S := Nat.xor_lt_two_pow ha1 hb1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hxor_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_xor', testBit_lor', testBit_shl']
  by_cases hi : S ≤ i
  · have h1 : a1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha1 (Nat.pow_le_pow_right (by decide) hi))
    have h2 : b1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hb1 (Nat.pow_le_pow_right (by decide) hi))
    simp [hi, h1, h2]
  · simp [hi]
lemma sub_split {K a1 a2 b1 b2 : Nat} (hle1 : b1 ≤ a1) (hle2 : b2 ≤ a2) :
    Nat.sub (a1 + a2 * K) (b1 + b2 * K) = Nat.sub a1 b1 + Nat.sub a2 b2 * K := by
  change (a1 + a2 * K) - (b1 + b2 * K) = (a1 - b1) + (a2 - b2) * K
  zify [hle1, hle2, show b1 + b2 * K ≤ a1 + a2 * K by exact Nat.add_le_add hle1 (Nat.mul_le_mul_right K hle2)]
  ring
lemma le_lor_right (x b : Nat) : b ≤ Nat.lor x b := by
  induction b using Nat.strongRecOn generalizing x with
  | ind b ih =>
    by_cases hb0 : b = 0
    · subst hb0; exact Nat.zero_le _
    · have hdiv : (Nat.lor x b) / 2 = Nat.lor (x / 2) (b / 2) := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [← Nat.testBit_succ, testBit_lor', testBit_lor', Nat.testBit_succ, Nat.testBit_succ]
      have hmod_le : b % 2 ≤ (Nat.lor x b) % 2 := by
        rcases Nat.mod_two_eq_zero_or_one b with hbm | hbm
        · omega
        · have h0 : b.testBit 0 = true := by simp [Nat.testBit_zero, hbm]
          have h0' : (Nat.lor x b).testBit 0 = true := by rw [testBit_lor', h0, Bool.or_true]
          have hm1 : (Nat.lor x b) % 2 = 1 := by
            rw [Nat.testBit_zero] at h0'
            exact of_decide_eq_true h0'
          omega
      have hrec := ih (b / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hb0) (by decide)) (x / 2)
      omega
lemma tiles_one_le_guard (n : Nat) : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 238) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [tiles, tiles, tiles_shift_eq]
    have h1 : tiles n 1 < 2 ^ (360 * 2 ^ n) := tiles_bound n one_lt_two_pow_360
    have h2 : tiles n (Nat.shiftLeft 1 238) < 2 ^ (360 * 2 ^ n) :=
      tiles_bound n (by rw [shl_eq, one_mul]; exact two_pow_238_lt_360)
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) (360 * 2 ^ n)) =
      tiles n 1 + tiles n 1 * 2 ^ (360 * 2 ^ n) from (eq_testBit_add_pow h1).symm]
    rw [show Nat.lor (tiles n (Nat.shiftLeft 1 238)) (Nat.shiftLeft (tiles n (Nat.shiftLeft 1 238)) (360 * 2 ^ n)) =
      tiles n (Nat.shiftLeft 1 238) + tiles n (Nat.shiftLeft 1 238) * 2 ^ (360 * 2 ^ n) from
        (eq_testBit_add_pow h2).symm]
    exact Nat.add_le_add ih (Nat.mul_le_mul_right _ ih)
def firstPerLane (g _M x : Nat) : Nat :=
  let guard := tiles g (Nat.shiftLeft 1 238)
  let xg := Nat.lor x guard
  Nat.land x (Nat.xor xg (Nat.sub xg (tiles g 1)))
lemma firstPerLane_sub {g M x i} (h : Bit (firstPerLane g M x) i) : Bit x i :=
  (bit_and.mp h).1
lemma firstPerLane_split {n M1 M2 x : Nat} (hx : x < 2 ^ (360 * 2 ^ (n + 1))) :
    firstPerLane (n + 1) M1 x =
      firstPerLane n M2 (x % 2 ^ (360 * 2 ^ n)) +
      firstPerLane n M2 (x / 2 ^ (360 * 2 ^ n)) * 2 ^ (360 * 2 ^ n) := by
  set S := 360 * 2 ^ n
  let x1 := x % 2 ^ S
  let x2 := x / 2 ^ S
  have hx1 : x1 < 2 ^ S := Nat.mod_lt x (Nat.two_pow_pos S)
  have hxeq : x = x1 + x2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
  have hgd : tiles n (Nat.shiftLeft 1 238) < 2 ^ S :=
    tiles_bound n (by rw [shl_eq, one_mul]; exact two_pow_238_lt_360)
  have ht1 : tiles n 1 < 2 ^ S := tiles_bound n one_lt_two_pow_360
  have hle : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 238) := tiles_one_le_guard n
  have hle1 : tiles n 1 ≤ Nat.lor x1 (tiles n (Nat.shiftLeft 1 238)) := le_trans hle (le_lor_right x1 _)
  have hle2 : tiles n 1 ≤ Nat.lor x2 (tiles n (Nat.shiftLeft 1 238)) := le_trans hle (le_lor_right x2 _)
  have hxg1 : Nat.lor x1 (tiles n (Nat.shiftLeft 1 238)) < 2 ^ S := Nat.or_lt_two_pow hx1 hgd
  have hxg2 : Nat.lor x2 (tiles n (Nat.shiftLeft 1 238)) < 2 ^ S := by
    apply Nat.or_lt_two_pow _ hgd
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
    exact hx
  have hsub_lt : Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 238))) (tiles n 1) < 2 ^ S :=
    lt_of_le_of_lt (Nat.sub_le _ _) hxg1
  have hxor_lt : Nat.xor (Nat.lor x1 (tiles n (Nat.shiftLeft 1 238)))
      (Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 238))) (tiles n 1)) < 2 ^ S :=
    Nat.xor_lt_two_pow hxg1 hsub_lt
  unfold firstPerLane
  dsimp only
  rw [tiles, tiles, tiles_shift_eq]
  conv_lhs =>
    rw [← eq_testBit_add_pow hgd, ← eq_testBit_add_pow ht1, hxeq]
    rw [lor_split hx1 hgd, sub_split hle1 hle2, xor_split hxg1 hsub_lt, land_split hx1 hxor_lt]
lemma bit_lt_bound {a k i : Nat} (ha : a < 2 ^ k) (hb : Bit a i) : i < k := by
  by_contra h
  have := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega : k ≤ i)))
  rw [Bit, this] at hb
  exact Bool.noConfusion hb
lemma firstPerLane_uniq {N g M x j y z : Nat} (hN : N ≤ 360) (hx : x < 2 ^ (360 * 2 ^ g))
    (hj : j < 2 ^ g) (hy : y < N) (hz : z < N)
    (hby : AtBit j (firstPerLane g M x) y) (hbz : AtBit j (firstPerLane g M x) z) : y = z := by
  induction g generalizing x j M with
  | zero =>
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    simp only [AtBit, Nat.mul_zero, Nat.zero_add] at hby hbz
    unfold firstPerLane tiles at hby hbz
    by_contra hne
    have hge : 1 ≤ Nat.lor x (Nat.shiftLeft 1 238) := by
      have : 1 ≤ Nat.shiftLeft 1 238 := by rw [shl_eq, one_mul]; exact Nat.one_le_two_pow
      exact le_trans this (le_lor_right x _)
    have hsub : ∀ i, Bit x i → Bit (Nat.lor x (Nat.shiftLeft 1 238)) i := fun i h => bit_or.mpr (Or.inl h)
    rcases lt_trichotomy y z with hyz | rfl | hzy
    · exact xor_sub_one_uniq hge hsub hyz hby hbz
    · exact hne rfl
    · exact xor_sub_one_uniq hge hsub hzy hbz hby
  | succ n ih =>
    have hx' := hx
    rw [firstPerLane_split hx'] at hby hbz
    set S := 360 * 2 ^ n
    have hlt1 : firstPerLane n 0 (x % 2 ^ S) < 2 ^ S := by
      have hm : firstPerLane n 0 (x % 2 ^ S) ≤ x % 2 ^ S := Nat.and_le_left
      exact lt_of_le_of_lt hm (Nat.mod_lt _ (Nat.two_pow_pos S))
    have hdiv : x / 2 ^ S < 2 ^ S := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
      exact hx
    rw [eq_testBit_add_pow hlt1] at hby hbz
    by_cases hjn : j < 2 ^ n
    · have hby' : Bit (firstPerLane n 0 (x % 2 ^ S)) (360 * j + y) := by
        rcases bit_or.mp hby with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 360 hjn; omega
      have hbz' : Bit (firstPerLane n 0 (x % 2 ^ S)) (360 * j + z) := by
        rcases bit_or.mp hbz with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 360 hjn; omega
      exact ih (Nat.mod_lt _ (Nat.two_pow_pos S)) hjn hby' hbz'
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 360 * j := Nat.mul_le_mul_left 360 (by omega)
      have hle : S ≤ 360 * j + y := by omega
      have hle2 : S ≤ 360 * j + z := by omega
      have hby' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) y := by
        rcases bit_or.mp hby with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 360 * j + y - S = 360 * (j - 2 ^ n) + y by rw [Nat.mul_sub_left_distrib]; omega] using hb
      have hbz' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) z := by
        rcases bit_or.mp hbz with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle2 (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 360 * j + z - S = 360 * (j - 2 ^ n) + z by rw [Nat.mul_sub_left_distrib]; omega] using hb
      exact ih hdiv hj2 hby' hbz'
-- For one difference, find cells in windows with two or three free
-- positions and the remainder blue. Count by doubling the window.
private def fields (u b d : Nat) : Nat × Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d8 := 8 * d
  let b2 := Nat.land b (Nat.shiftRight b d)
  let b4 := Nat.land b2 (Nat.shiftRight b2 d2)
  let b8 := Nat.land b4 (Nat.shiftRight b4 d4)
  let u2 := Nat.lor (Nat.land u (Nat.shiftRight b d)) (Nat.land b (Nat.shiftRight u d))
  let u4 := Nat.lor (Nat.land u2 (Nat.shiftRight b2 d2)) (Nat.land b2 (Nat.shiftRight u2 d2))
  let u8 := Nat.lor (Nat.land u4 (Nat.shiftRight b4 d4)) (Nat.land b4 (Nat.shiftRight u4 d4))
  let t2 := Nat.land u (Nat.shiftRight u d)
  let t4 := Nat.lor (Nat.lor (Nat.land t2 (Nat.shiftRight b2 d2)) (Nat.land b2 (Nat.shiftRight t2 d2))) (Nat.land u2 (Nat.shiftRight u2 d2))
  let t8 := Nat.lor (Nat.lor (Nat.land t4 (Nat.shiftRight b4 d4)) (Nat.land b4 (Nat.shiftRight t4 d4))) (Nat.land u4 (Nat.shiftRight u4 d4))
  let t16 := Nat.lor (Nat.lor (Nat.land t8 (Nat.shiftRight b8 d8)) (Nat.land b8 (Nat.shiftRight t8 d8))) (Nat.land u8 (Nat.shiftRight u8 d8))
  let v4 := Nat.lor (Nat.land t2 (Nat.shiftRight u2 d2)) (Nat.land u2 (Nat.shiftRight t2 d2))
  let v8 := Nat.lor
    (Nat.lor (Nat.land t4 (Nat.shiftRight u4 d4)) (Nat.land u4 (Nat.shiftRight t4 d4)))
    (Nat.lor (Nat.land v4 (Nat.shiftRight b4 d4)) (Nat.land b4 (Nat.shiftRight v4 d4)))
  let v16 := Nat.lor
    (Nat.lor (Nat.land t8 (Nat.shiftRight u8 d8)) (Nat.land u8 (Nat.shiftRight t8 d8)))
    (Nat.lor (Nat.land v8 (Nat.shiftRight b8 d8)) (Nat.land b8 (Nat.shiftRight v8 d8)))
  let spread := fun x =>
    let p := Nat.lor x (Nat.shiftLeft x d)
    let q := Nat.lor p (Nat.shiftLeft p d2)
    let r := Nat.lor q (Nat.shiftLeft q d4)
    Nat.land u (Nat.lor r (Nat.shiftLeft r d8))
  (spread t16, spread v16)

private def gatherFields (u b : Nat) : Nat → Nat → Nat → Nat → Nat → (Nat × Nat) × Nat × Nat
  | 0, a, c, aa, cc => ((a, c), aa, cc)
  | n + 1, a, c, aa, cc =>
    let w := fields u b (Nat.add n 1)
    gatherFields u b n (Nat.lor a w.1) (Nat.lor c w.2)
      (Nat.lor aa (Nat.land a w.1)) (Nat.lor cc (Nat.land c w.2))

private def prefer (ones M preferred backup : Nat) : Nat :=
  let flags := Nat.land ones (diffuse 8 preferred)
  let nonempty := Nat.sub (Nat.shiftLeft flags 238) flags
  Nat.lor preferred (Nat.land backup (Nat.xor M nonempty))

private def pool (g M : Nat) (s : Nat × Nat) : Nat :=
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let both := gatherFields u s.2 15 0 0 0 0
  let ones := tiles g 1
  let m2 := prefer ones M both.2.1 both.1.1
  let m3 := prefer ones M both.2.2 both.1.2
  let best := prefer ones M m2 (prefer ones M m3 u)
  let middle := Nat.land best (tiles g (Nat.shiftLeft (low 122) 58))
  let centre := Nat.land best (tiles g (Nat.shiftLeft (low 74) 82))
  prefer ones M centre (prefer ones M middle best)

def pickMask (g M : Nat) (s : Nat × Nat) : Nat :=
  firstPerLane g M (Nat.land M (pool g M s))

lemma pickMask_props {N g : Nat} (hN : N ≤ 238) (s : Nat × Nat) :
    let M := tiles g (low N)
    let mask := pickMask g M s
    Masked N g mask ∧ mask < 2 ^ (360 * 2 ^ g) ∧
    ∀ j y z, j < 2 ^ g → y < N → z < N → AtBit j mask y → AtBit j mask z → y = z := by
  dsimp only
  let M := tiles g (low N)
  let x := Nat.land M (pool g M s)
  have hMlt : M < 2 ^ (360 * 2 ^ g) := tiles_bound g (low_lt_360 hN)
  have hx : x < 2 ^ (360 * 2 ^ g) := lt_of_le_of_lt Nat.and_le_left hMlt
  refine ⟨?_, lt_of_le_of_lt Nat.and_le_left hx, ?_⟩
  · intro j w hj hlo hhi h
    exact masked_M N g hN j w hj hlo hhi (bit_and.mp (firstPerLane_sub h)).1
  · intro j y z hj hy hz hby hbz
    exact firstPerLane_uniq (by omega) hx hj hy hz hby hbz

def splitLanes (g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let mask := pickMask g M s
  let off := Nat.shiftLeft 360 g
  (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 off),
   Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) off))
lemma splitLanes_sound {N g : Nat} (hN : N ≤ 238) {c : Nat → Bool} {s : Nat × Nat} {j : Nat}
    (hj : j < 2 ^ g) (hs : StateOk N g j c s) (hms1 : Masked N g s.1) (hms2 : Masked N g s.2)
    (h1lt : s.1 < 2 ^ (360 * 2 ^ g)) (h2lt : s.2 < 2 ^ (360 * 2 ^ g)) :
    let sp := splitLanes g (tiles g (low N)) s
    ∃ j', (j' = j ∨ j' = j + 2 ^ g) ∧ j' < 2 ^ (g + 1) ∧ StateOk N (g + 1) j' c sp := by
  dsimp only [splitLanes]
  set M := tiles g (low N)
  set mask := pickMask g M s
  set off := 360 * 2 ^ g
  have hoff : Nat.shiftLeft 360 g = off := tiles_shift_eq g
  obtain ⟨hmask_m, hmask_lt, hmask_uniq⟩ := pickMask_props hN s
  have hs1m_lt : Nat.lor s.1 mask < 2 ^ off := Nat.or_lt_two_pow h1lt hmask_lt
  have hs2m_lt : Nat.lor s.2 mask < 2 ^ off := Nat.or_lt_two_pow h2lt hmask_lt
  have hs1'_lt : Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 360 g)) < 2 ^ (360 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 360 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le hs1m_lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right h1lt (Nat.two_pow_pos _)
  have hs2'_lt : Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 360 g)) < 2 ^ (360 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 360 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le h2lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right hs2m_lt (Nat.two_pow_pos _)
  have hm_lor : ∀ a b, Masked N g a → Masked N g b → a < 2 ^ off → b < 2 ^ off →
      Masked N (g + 1) (Nat.lor a (Nat.shiftLeft b (Nat.shiftLeft 360 g))) := by
    intro a b ha hb halt _ k x hk hxlo hxhi hkx
    rw [hoff] at hkx
    rcases bit_or.mp hkx with hL | hR
    · have hklt : k < 2 ^ g := by
        by_contra hge
        have hkle : off ≤ 360 * k := Nat.mul_le_mul_left 360 (by omega)
        exact Nat.not_lt_of_le (by omega) (bit_lt_bound halt hL)
      exact ha k x hklt hxlo hxhi hL
    · obtain ⟨hle, hbb⟩ := bit_up.mp hR
      have hkge : 2 ^ g ≤ k := by
        by_contra hlt
        have : 360 * k + x < off := by omega
        omega
      have hk' : k - 2 ^ g < 2 ^ g := by rw [Nat.pow_succ] at hk; omega
      have hsub_eq : 360 * k + x - off = 360 * (k - 2 ^ g) + x := by rw [Nat.mul_sub_left_distrib]; omega
      rw [hsub_eq] at hbb
      exact hb (k - 2 ^ g) x hk' hxlo hxhi hbb
  have hms1' : Masked N (g + 1) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 360 g))) :=
    hm_lor (Nat.lor s.1 mask) s.1 (masked_or hms1 hmask_m) hms1 hs1m_lt h1lt
  have hms2' : Masked N (g + 1) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 360 g))) :=
    hm_lor s.2 (Nat.lor s.2 mask) hms2 (masked_or hms2 hmask_m) h2lt hs2m_lt
  have h_lo_1 : ∀ x < N, AtBit j (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 360 g))) x ↔
      AtBit j s.1 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 360 * j + x < off := by omega
    simp only [Nat.not_le_of_gt hlt, false_and, or_false, AtBit]
    exact bit_or
  have h_lo_2 : ∀ x < N, AtBit j (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 360 g))) x ↔
      AtBit j s.2 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 360 * j + x < off := by omega
    simp [Nat.not_le_of_gt hlt, AtBit]
  have h_hi_1 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 360 g))) x ↔
      AtBit j s.1 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 360 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit (Nat.lor s.1 mask) (360 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound hs1m_lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 360 * (j + 2 ^ g) + x - off = 360 * j + x by rw [Nat.mul_add]; omega]
    rfl
  have h_hi_2 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 360 g))) x ↔
      AtBit j s.2 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 360 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit s.2 (360 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound h2lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 360 * (j + 2 ^ g) + x - off = 360 * j + x by rw [Nat.mul_add]; omega]
    exact bit_or
  rcases hs with ⟨fr, fb, _, _, _, _⟩
  by_cases hex : ∃ p < N, AtBit j mask p
  · obtain ⟨p, hp, hmp⟩ := hex
    cases hcp : c p with
    | true =>
      refine ⟨j, Or.inl rfl, lt_of_lt_of_le hj (by rw [Nat.pow_succ]; omega), ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
      · intro x hx hx1
        rcases (h_lo_1 x hx).mp hx1 with hs1x | hmx
        · exact fr x hx hs1x
        · rw [hmask_uniq j x p hj hx hp hmx hmp]; exact hcp
      · intro x hx hx2
        exact fb x hx ((h_lo_2 x hx).mp hx2)
    | false =>
      refine ⟨j + 2 ^ g, Or.inr rfl, by rw [Nat.pow_succ, Nat.mul_two]; omega, ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
      · intro x hx hx1
        exact fr x hx ((h_hi_1 x hx).mp hx1)
      · intro x hx hx2
        rcases (h_hi_2 x hx).mp hx2 with hs2x | hmx
        · exact fb x hx hs2x
        · rw [hmask_uniq j x p hj hx hp hmx hmp]; exact hcp
  · refine ⟨j, Or.inl rfl, lt_of_lt_of_le hj (by rw [Nat.pow_succ]; omega), ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
    · intro x hx hx1
      rcases (h_lo_1 x hx).mp hx1 with hs1x | hmx
      · exact fr x hx hs1x
      · exact False.elim (hex ⟨x, hx, hmx⟩)
    · intro x hx hx2
      exact fb x hx ((h_lo_2 x hx).mp hx2)

def splitCell (a : Nat) : Nat := Nat.land (Nat.shiftRight a 1) 255
def nextCode (a : Nat) : Nat := Nat.shiftRight a 9

structure Block where
  size : Nat
  red : Nat
  blue : Nat
  tailCode : Nat
def leaf (s : Nat × Nat) (next : Nat) : Block := ⟨1, s.1, s.2, next⟩
def collect : Nat → Nat → (Nat × Nat) → Block
  | 0, code, s => leaf s code
  | h + 1, code, s =>
    match Nat.beq (Nat.land code 1) 0 with
    | true => leaf s (Nat.shiftRight code 1)
    | false =>
      let p := splitCell code
      let bit := Nat.shiftLeft 1 p
      let l := collect h (nextCode code) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      let off := Nat.mul 360 l.size
      ⟨Nat.add l.size r.size, joinBits off l.red r.red,
        joinBits off l.blue r.blue, r.tailCode⟩
lemma collect_cover {N : Nat} (hN : N ≤ 238) {c : Nat → Bool} :
    ∀ h code (s : Nat × Nat), Fact N c true 0 s.1 → Fact N c false 0 s.2 →
      0 < (collect h code s).size ∧
      ∃ j < (collect h code s).size, Fact N c true j (collect h code s).red ∧ Fact N c false j (collect h code s).blue
  | 0, code, s, fr, fb => by
    simp only [collect, leaf]
    exact ⟨by decide, 0, by decide, fr, fb⟩
  | h + 1, code, s, fr, fb => by
    rw [collect]
    cases hb0 : Nat.beq (Nat.land code 1) 0
    · dsimp only
      let p := splitCell code
      let bit := Nat.shiftLeft 1 p
      have hbit_uniq : ∀ x, Bit bit x → x = p := by
        intro x hx
        obtain ⟨hle, hb1⟩ := bit_up.mp hx
        have : x - p = 0 := by
          cases hd : x - p with
          | zero => rfl
          | succ m =>
            have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
            simp [Nat.testBit_succ] at hb1'
        omega
      let l := collect h (nextCode code) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      cases hcp : c p with
      | true =>
        have fr' : Fact N c true 0 (Nat.lor s.1 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fr x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h (nextCode code) (Nat.lor s.1 bit, s.2) fr' fb with
          ⟨hlpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_left hlpos _, j, lt_of_lt_of_le hj (Nat.le_add_right _ _), ?_, ?_⟩
        · intro x hx hrx
          have hlt : 360 * j + x < 360 * l.size := by dsimp only [l] at *; omega
          exact hfrj x hx ((join_lo hlt).mp hrx)
        · intro x hx hbx
          have hlt : 360 * j + x < 360 * l.size := by dsimp only [l] at *; omega
          exact hfbj x hx ((join_lo hlt).mp hbx)
      | false =>
        have fb' : Fact N c false 0 (Nat.lor s.2 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fb x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h l.tailCode (s.1, Nat.lor s.2 bit) fr fb' with
          ⟨hrpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_right _ hrpos, l.size + j, Nat.add_lt_add_left hj l.size, ?_, ?_⟩
        · intro x hx hrx
          have hle : 360 * l.size ≤ 360 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 360 * (l.size + j) + x - 360 * l.size = 360 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hrx
          rw [hsub] at this
          exact hfrj x hx this
        · intro x hx hbx
          have hle : 360 * l.size ≤ 360 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 360 * (l.size + j) + x - 360 * l.size = 360 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hbx
          rw [hsub] at this
          exact hfbj x hx this
    · dsimp only [leaf]
      exact ⟨by decide, 0, by decide, fr, fb⟩
def ClosedState (e N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal e N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False
private structure Lanes where
  count : Nat
  red : Nat
  blue : Nat

private def compact : Nat → Nat → (Nat × Nat) → Lanes
  | 0, a, s =>
    match Nat.beq a 0 with
    | true => ⟨0, 0, 0⟩
    | false => ⟨1, s.1, s.2⟩
  | g + 1, a, s =>
    match Nat.beq a 0 with
    | true => ⟨0, 0, 0⟩
    | false =>
      -- A full block already has its lanes in consecutive order.
      match Nat.beq a (tiles (g + 1) 1) with
      | true => ⟨Nat.shiftLeft 1 (g + 1), s.1, s.2⟩
      | false =>
        let off := Nat.shiftLeft 360 g
        let keep := low off
        let l := compact g (Nat.land a keep) (Nat.land s.1 keep, Nat.land s.2 keep)
        let r := compact g (Nat.shiftRight a off) (Nat.shiftRight s.1 off, Nat.shiftRight s.2 off)
        ⟨Nat.add l.count r.count, joinBits (Nat.mul 360 l.count) l.red r.red,
          joinBits (Nat.mul 360 l.count) l.blue r.blue⟩

private lemma nonzero_mask {a i : Nat} (h : Bit a i) : Nat.beq a 0 = false := by
  cases e : Nat.beq a 0 with
  | false => rfl
  | true =>
    have hz := Nat.beq_eq.mp e
    simp [hz, Bit] at h

private lemma compact_cover {c : Nat → Bool} :
    ∀ (g a : Nat) (s : Nat × Nat) (j : Nat),
      j < 2 ^ g → Bit a (360 * j) →
      Fact 238 c true j s.1 → Fact 238 c false j s.2 →
      ∃ k < (compact g a s).count, Fact 238 c true k (compact g a s).red ∧
        Fact 238 c false k (compact g a s).blue := by
  intro g
  induction g with
  | zero =>
    intro a s j hj ha hr hb
    rw [compact, nonzero_mask ha]
    exact ⟨j, by simpa using hj, hr, hb⟩
  | succ g ih =>
    intro a s j hj ha hr hb
    let off := Nat.shiftLeft 360 g
    let keep := low off
    let l := compact g (Nat.land a keep) (Nat.land s.1 keep, Nat.land s.2 keep)
    let r := compact g (Nat.shiftRight a off) (Nat.shiftRight s.1 off, Nat.shiftRight s.2 off)
    have hoff : off = 360 * 2 ^ g := tiles_shift_eq g
    rw [compact, nonzero_mask ha]
    cases hfull : Nat.beq a (tiles (g + 1) 1)
    case true =>
      refine ⟨j, ?_, hr, hb⟩
      change j < (1 : Nat) <<< (g + 1)
      simpa only [Nat.shiftLeft_eq, one_mul] using hj
    change ∃ k < l.count + r.count, Fact 238 c true k (joinBits (360*l.count) l.red r.red) ∧
      Fact 238 c false k (joinBits (360*l.count) l.blue r.blue)
    by_cases hleft : j < 2 ^ g
    · have ha' : Bit (Nat.land a keep) (360*j) := bit_and.mpr ⟨ha, bit_low.mpr (by omega)⟩
      obtain ⟨k,hk,hfr,hfb⟩ :=
        ih _ (Nat.land s.1 keep, Nat.land s.2 keep) j hleft ha' (fact_and_left hr) (fact_and_left hb)
      change k < l.count at hk
      refine ⟨k, by omega, ?_, ?_⟩
      · intro x hx h
        exact hfr x hx ((join_lo (by omega : 360*k+x < 360*l.count)).mp h)
      · intro x hx h
        exact hfb x hx ((join_lo (by omega : 360*k+x < 360*l.count)).mp h)
    · let j' := j - 2 ^ g
      have hj' : j' < 2 ^ g := by
        rw [Nat.pow_succ] at hj
        dsimp [j']
        omega
      have hshift (x : Nat) : 360*j' + x + off = 360*j + x := by
        dsimp [j']
        omega
      have ha' : Bit (Nat.shiftRight a off) (360*j') :=
        bit_down.mpr (by simpa only [Nat.add_zero] using (hshift 0).symm ▸ ha)
      have shiftFact {v : Bool} {m : Nat} (hf : Fact 238 c v j m) :
          Fact 238 c v j' (Nat.shiftRight m off) := by
        intro x hx h
        have hx' := bit_down.mp h
        change Bit m (360*j'+x+off) at hx'
        rw [hshift] at hx'
        exact hf x hx hx'
      obtain ⟨k,hk,hfr,hfb⟩ := ih _ (Nat.shiftRight s.1 off, Nat.shiftRight s.2 off) j' hj' ha'
        (shiftFact hr) (shiftFact hb)
      change k < r.count at hk
      refine ⟨l.count+k, by omega, ?_, ?_⟩
      · intro x hx h
        have hc := (join_hi (by omega : 360*l.count ≤ 360*(l.count+k)+x)).mp h
        exact hfr x hx (by
          change Bit r.red (360*(l.count+k)+x-360*l.count) at hc
          rwa [show 360*(l.count+k)+x-360*l.count = 360*k+x by omega] at hc)
      · intro x hx h
        have hc := (join_hi (by omega : 360*l.count ≤ 360*(l.count+k)+x)).mp h
        exact hfb x hx (by
          change Bit r.blue (360*(l.count+k)+x-360*l.count) at hc
          rwa [show 360*(l.count+k)+x-360*l.count = 360*k+x by omega] at hc)

private def width (n : Nat) : Nat :=
  match Nat.ble n 1 with
  | true => 0
  | false => Nat.succ (Nat.log2 (Nat.sub n 1))

private lemma width_ge (n : Nat) : n ≤ 2 ^ width n := by
  by_cases hn : n ≤ 1
  · simpa [width, Nat.ble_eq.mpr hn] using hn
  · have hn' : Nat.ble n 1 = false := by
      cases h : Nat.ble n 1
      · rfl
      · exact False.elim (hn (Nat.ble_eq.mp h))
    have hlt := (Nat.log2_lt (n := n-1) (by omega)).mp (Nat.lt_succ_self (n-1).log2)
    simpa [width, hn'] using (show n ≤ 2 ^ ((n-1).log2+1) by omega)

private def active (g n : Nat) : Nat := Nat.land (tiles g 1) (low (Nat.mul 360 n))

private lemma active_bit {g n j : Nat} (hj : j < 2 ^ g) (hn : j < n) :
    Bit (active g n) (360*j) := by
  refine bit_and.mpr ⟨?_, bit_low.mpr (Nat.mul_lt_mul_of_pos_left hn (by decide : 0 < 360))⟩
  exact (tile_bit g one_lt_two_pow_360 hj (by decide : 0 < 360)).mpr
    (by simp [Bit] : Bit 1 0)

private def unresolved (a : Nat) (s : Nat × Nat) : Nat :=
  Nat.land a (Nat.xor a (diffuse 8 (Nat.land s.1 s.2)))

private lemma unresolved_bit {g j c a s} (hj : j < 2 ^ g) (hs : StateOk 238 g j c s)
    (ha : Bit a (360 * j)) : Bit (unresolved a s) (360 * j) := by
  apply bit_and.mpr
  refine ⟨ha, ?_⟩
  unfold Bit
  rw [testBit_xor', show a.testBit (360 * j) = true from ha]
  cases eq : (diffuse 8 (Nat.land s.1 s.2)).testBit (360 * j) with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨x, hx, hb⟩ := (diffuse_bit 8 (Nat.land s.1 s.2) (360 * j)).mp eq
    obtain ⟨hr, hb⟩ := bit_and.mp hb
    have hlt : x < 238 := by
      by_contra! h
      exact hs.2.2.1 j x hj h (by omega) hr
    exact Bool.noConfusion ((hs.1 x hlt hr).symm.trans (hs.2.1 x hlt hb))

private def clipped (g : Nat) (r b : Nat) : Nat × Nat :=
  let M := tiles g (low 238)
  (Nat.land r M, Nat.land b M)

private lemma clip_sound {c : Nat → Bool} {g j r b : Nat}
    (hr : Fact 238 c true j r) (hb : Fact 238 c false j b) :
    StateOk 238 g j c (clipped g r b) := by
  have hM := tiles_bound g (low_lt_360 (by decide : 238 ≤ 238))
  exact ⟨fact_and_left hr, fact_and_left hb, masked_and_M (by decide),
    masked_and_M (by decide), land_lt_of_lt hM, land_lt_of_lt hM⟩

-- After a split put the two live prefixes next to each other. This
-- keeps the large natural numbers in the next propagation round short.
private def packSplit (g n x : Nat) : Nat :=
  let lim := Nat.mul 360 n
  joinBits lim x (Nat.land (Nat.shiftRight x (Nat.shiftLeft 360 g)) (low lim))

private lemma packSplit_sound {c : Nat → Bool} {v : Bool} {g n k j x : Nat}
    (hk : k < n) (hj : j = k ∨ j = k + 2 ^ g) (hf : Fact 238 c v j x) :
    Fact 238 c v (if j = k then k else k+n) (packSplit g n x) := by
  intro i hi h
  unfold packSplit at h
  rcases hj with rfl | rfl
  · simp only [if_true] at h
    exact hf i hi ((join_lo (by omega : 360*j+i < 360*n)).mp h)
  · have hn : k + 2 ^ g ≠ k := by have := Nat.two_pow_pos g; omega
    simp only [if_neg hn] at h
    have hb := bit_down.mp (bit_and.mp ((join_hi (by omega : 360*n ≤ 360*(k+n)+i)).mp h)).1
    change Bit x (360*(k+n)+i-360*n + Nat.shiftLeft 360 g) at hb
    rw [tiles_shift_eq, show 360*(k+n)+i-360*n + 360*2^g = 360*(k+2^g)+i by omega] at hb
    exact hf i hi hb

private def trail (e : Nat) : List Nat → Nat → Nat → (Nat × Nat) → Bool
  | [], g, a, s => Nat.beq (unresolved a (advance e g (tiles g (low 238)) 3 s)) 0
  | fuel :: tail, g, a, s =>
    let t := advance e g (tiles g (low 238)) fuel s
    let a' := unresolved a t
    match Nat.beq a' 0 with
    | true => true
    | false =>
      let z := compact g a' t
      let g' := width z.count
      let s' := clipped g' z.red z.blue
      match tail with
      | [] => trail e tail g' (active g' z.count) s'
      | _ :: _ =>
        let sp := splitLanes g' (tiles g' (low 238)) s'
        trail e tail (Nat.add g' 1) (active (Nat.add g' 1) (Nat.add z.count z.count))
          (clipped (Nat.add g' 1) (packSplit g' z.count sp.1) (packSplit g' z.count sp.2))

private lemma trail_sound {e : Nat} {c : Nat → Bool} (hn : ¬ Goal e 238 c) :
    ∀ (rounds : List Nat) (g a : Nat) (s : Nat × Nat) (j : Nat),
      j < 2 ^ g → StateOk 238 g j c s → Bit a (360 * j) →
      trail e rounds g a s = true → False := by
  intro rounds
  induction rounds with
  | nil =>
    intro g a s j hj hs ha h
    have ht := advance_sound (by decide) hj hn 3 s hs
    rw [trail, nonzero_mask (unresolved_bit hj ht ha)] at h
    contradiction
  | cons fuel rounds ih =>
    intro g a s j hj hs ha h
    let t := advance e g (tiles g (low 238)) fuel s
    let a' := unresolved a t
    let z := compact g a' t
    let g' := width z.count
    have ht : StateOk 238 g j c t := advance_sound (by decide) hj hn fuel s hs
    have ha' : Bit a' (360 * j) := unresolved_bit hj ht ha
    obtain ⟨k, hk, hfr, hfb⟩ := compact_cover g a' t j hj ha' ht.1 ht.2.1
    change k < z.count at hk
    have hw : z.count ≤ 2 ^ g' := width_ge z.count
    have hk' : k < 2 ^ g' := lt_of_lt_of_le hk hw
    have hclip : StateOk 238 g' k c (clipped g' z.red z.blue) := clip_sound hfr hfb
    change (match Nat.beq a' 0 with | true => true | false => _) = true at h
    rw [nonzero_mask ha'] at h
    cases rounds with
    | nil => exact ih _ _ _ k hk' hclip (active_bit hk' hk) h
    | cons f fs =>
      obtain ⟨j', hj', _, hsp⟩ :=
        splitLanes_sound (by decide) hk' hclip hclip.2.2.1 hclip.2.2.2.1
          hclip.2.2.2.2.1 hclip.2.2.2.2.2
      let l := if j' = k then k else k+z.count
      have hl : l < z.count + z.count := by unfold l; split <;> omega
      have hg : l < 2 ^ (g'+1) := by rw [Nat.pow_succ]; omega
      exact ih _ _ _ l hg (clip_sound (packSplit_sound hk hj' hsp.1)
        (packSplit_sound hk hj' hsp.2.1)) (active_bit hg hl) h

private def rejectFast (e : Nat) (rounds : List Nat) (g h code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (Nat.add h 1) code s
  (Nat.ble z.size (Nat.shiftLeft 1 g)) &&
    trail e rounds g (active g z.size) (clipped g z.red z.blue)

private lemma rejectFast_sound {e : Nat} {rounds : List Nat} {g h code : Nat} {s : Nat × Nat}
    (hchk : rejectFast e rounds g h code s = true) : ClosedState e 238 s := by
  intro c hn fr fb
  obtain ⟨hz, htrail⟩ := Bool.and_eq_true_iff.mp hchk
  let z := collect (h + 1) code s
  have hsize : z.size ≤ 2 ^ g := by
    have hshift : z.size ≤ Nat.shiftLeft 1 g := Nat.ble_eq.mp hz
    simpa [Nat.shiftLeft_eq] using hshift
  obtain ⟨_, j, hj, hfr, hfb⟩ :=
    collect_cover (by decide : 238 ≤ 238) (h+1) code s fr fb
  change j < z.size at hj
  have hj' : j < 2 ^ g := lt_of_lt_of_le hj hsize
  exact trail_sound hn rounds _ _ _ j hj' (clip_sound hfr hfb) (active_bit hj' hj) htrail

lemma branch {N : Nat} {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState e N (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState e N (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState e N s := by
  intro c hn fr fb
  have hbit_uniq : ∀ x, Bit (Nat.shiftLeft 1 p) x → x = p := by
    intro x hx
    obtain ⟨hle, hb1⟩ := bit_up.mp hx
    have : x - p = 0 := by
      cases hd : x - p with
      | zero => rfl
      | succ m =>
        have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
        simp [Nat.testBit_succ] at hb1'
    omega
  cases hcp : c p with
  | true =>
    exact h1 c hn (fun x hx h => (bit_or.mp h).elim (fr x hx) (fun hp => by rw [hbit_uniq x (by simpa using hp)]; exact hcp)) fb
  | false =>
    exact h2 c hn fr (fun x hx h => (bit_or.mp h).elim (fb x hx) (fun hp => by rw [hbit_uniq x (by simpa using hp)]; exact hcp))


lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : rejectFast e [3, 2, 2, 2, 2, 2, 2, 5] g h c s = true := by decide +kernel) : ClosedState e 238 s :=
  rejectFast_sound hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState e 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState e 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState e 238 s :=
  branch p h1 h2

/-- Bit mask of the cells of `F` with colour `v`. -/
def maskOf (v : Bool) : List (Nat × Bool) → Nat
  | [] => 0
  | q :: F => if q.2 = v then Nat.lor (Nat.shiftLeft 1 q.1) (maskOf v F) else maskOf v F

private lemma mask_fact {f : Nat → Bool} (v : Bool) : ∀ F : List (Nat × Bool),
    (∀ q ∈ F, f q.1 = q.2) → Fact 238 f v 0 (maskOf v F)
  | [], _ => by
    intro x _ h
    simp [maskOf, AtBit, Bit] at h
  | q :: F, hF => by
    have ih := mask_fact v F (fun r hr => hF r (List.mem_cons_of_mem _ hr))
    unfold maskOf
    split
    · rename_i hv
      refine fact_or ?_ ih
      intro x _ h
      have h' : Bit (Nat.shiftLeft 1 q.1) x := by simpa [AtBit] using h
      obtain ⟨hle, hb1⟩ := bit_up.mp h'
      have hx : x - q.1 = 0 := by
        cases hd : x - q.1 with
        | zero => rfl
        | succ m =>
          have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
          simp [Nat.testBit_succ] at hb1'
      rw [show x = q.1 by omega]
      exact (hF q List.mem_cons_self).trans hv
    · exact ih

private theorem use {c : ℕ → Fin 2} {R B : Nat} (F : List (Nat × Bool))
    (hsym : ∀ z : ℕ, 112 < z → z ≤ 119 → c (239 - z) = c z)
    (hcl : ClosedState 112 238 (R, B)) (hR : maskOf true F = R) (hB : maskOf false F = B)
    (hr : ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1)
    (hb : ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0)
    (hF : ∀ q ∈ F, decide (c (q.1 + 1) = 0) = q.2) : False := by
  let f : Nat → Bool := fun x => decide (c (x + 1) = 0)
  have hs : Sym 112 238 f := by
    refine ⟨rfl, fun x hx1 hx2 => ?_⟩
    dsimp only [f]
    by_cases hle : x ≤ 118
    · have h := hsym (x + 1) (by omega) (by omega)
      have heq : 237 - x + 1 = 239 - (x + 1) := by omega
      rw [heq, h]
    · have h := hsym (238 - x) (by omega) (by omega)
      have h1 : 239 - (238 - x) = x + 1 := by omega
      have h2 : 237 - x + 1 = 238 - x := by omega
      rw [h1] at h
      rw [h2, h]
  have hn : ¬ Goal 112 238 f := by
    rintro (⟨b, a, d, hd, hbd, hap⟩ | hns)
    · cases b with
      | true =>
        simp only [if_true] at hbd hap
        obtain ⟨i, hi, hc1⟩ := hr (a + 1) d (by omega) hd (by omega)
        have h0 := hap ⟨i, by omega⟩ (by change i ≤ 2; omega)
        have h0' : c (a + i * d + 1) = 0 := of_decide_eq_true h0
        have heq : a + 1 + i * d = a + i * d + 1 := by omega
        rw [heq, h0'] at hc1
        exact absurd hc1 (by decide)
      | false =>
        simp only [Bool.false_eq_true, if_false] at hbd hap
        obtain ⟨i, hi, hc0⟩ := hb (a + 1) d (by omega) hd (by omega)
        have h1 := hap ⟨i, hi⟩ (by change i ≤ 15; omega)
        have h1' : c (a + i * d + 1) ≠ 0 := of_decide_eq_false h1
        have heq : a + 1 + i * d = a + i * d + 1 := by omega
        rw [heq] at hc0
        exact h1' hc0
    · exact hns hs
  subst hR hB
  exact hcl f hn (mask_fact true F hF) (mask_fact false F hF)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem closedAll :
    ClosedState 112 238 (0x20080008000000000000000000000000000, 0x2840280200000000000000000000000000) ∧
    ClosedState 112 238 (0x80008a00000000000000000000000000, 0x20840280000000000000000000000000000) := by
  refine ⟨?_, ?_⟩
  · exact (br 116
(k 0 0 0x0)
(br 112
(br 144
(br 146
(br 153 (k 5 10 0x65d51306bea70a4ab2a764976bfddc13ed18ef73bba761dcb3afadc649769cd5c27e7ad7) (k 7 15 0xb997a314cf5e53da9ddc0c99eddea78714d4b58a67dfc5244b549bbab6a6cf539a9dbc273975cea767292988b333d4d9ed7ca30d72d4cd4e456b267a2b4c935d8a29d7715a8cb5d762ca96ab55514e4db25392ed9f3f27e9ea72add5c6b8d7ad95b4b4b355d4d9e89f9b659a9c1dd5a648cf672dd9f3b))
(br 134
(br 98 (k 7 15 0xbd32d5da8a926c8bfddda15a585b2cdd4d0c14f91b330d9338f2a8cf455d8265a7a10b6532ea341159b88a9b05232cd764f5334a55a54d715061e52d3355cbd48daf2d09f2ec224d1a8a66b2a15a352daead8d72b4c9cd9662b541c699b3f) (br 74 (k 5 6 0x599e936a715a87b3c2b67e2b6622caa92f67a55666d9) (br 82 (k 5 8 0x12d19666966934f44fd4d9ea66a714154dae64982bb25a49996a4a9a9fa22cf) (k 7 15 0x68ab43655a0b240922b493264ab4b73286c954fb551b22ecc1364a9328d92aaa7baaf4b288acd1925d45d9b72d55c5d992d95555a445956746c94e37dd57a59511669d45daaa6089fd94cb56d331972927e60b655a36456ae6a7d557a3459a85))))
(br 150
(br 102 (k 4 5 0x4649ad5462aa28cdfd0f) (br 98 (br 109 (k 4 7 0xa794f9ba66abd545a982ad2af0f) (k 7 15 0x54c5695c5392e8d1ec215129f92e5293f1456a2b55953d1b4eca4a534b54d3f2a76f2da5bccd829f15a4b96d0c1a7ada6ba6ea5a93294cd3d4f9b427d534b95327d4a9fa46bd17544557536aa26eb396e9fbf919418972dd5a4dd6729d76b3)) (br 90 (k 5 11 0x34a52b2b3cd7304d9266a8cc427eaab94648c9373d) (br 82 (k 5 10 0x1499e9f4892e4aaa9ab289ba9aa5a475594a6636533988d94a5692667aad) (k 6 15 0xa6d940caa6cc5b5646ca949659e93d8c965c2ab49ea32364c156d544cd295555aa8a33350aacccaaca55a8ca142b6aa2b5194f4ea2b5494650a8d)))))
(br 154 (k 7 14 0x222aa98b5d16254cf454d8a689734d08da4d654458a659f45d511aeafa4c4da464b954e9a851b25353d62a5468aaa98a7a6c94d62a948ca524c9b218a6ca7b531b26914e9f5aab48b1b25cab28c8d91533da991b54f365449edd51bb2859ca4bb3153e2eca73491b2a562bd15aaaa9a889339ca1ecd) (br 158 (br 102 (k 4 7 0x17127e45a373955422d515396e67a36c9) (br 156 (k 0 0 0x0) (k 7 15 0x196eb5509116ccb4f9a26d8a728c44a7d7a27d3246d62c50c52a592b288caf6aa8d14e589b2488d91b22d62952950ce25e7e8d8f26c8a9b5d713245e529baa7f552e264aaa9f5957aa50235b2488d375324a95eab46c9265e8a896259af6aab5))) (k 4 7 0xadb053f4e468a373322d51))))))
(br 134
(br 135
(br 150 (k 6 12 0x4fb14cd0a76299a5e96e971ec595356859380a669485c953015bd2950f0aa50aacdd4953d2f949294ce82a9b045466e54e92a0a6650553a1b3d31) (k 7 15 0xbd25c7b292ab9964dcbd56d4953ca4ccca6cd4b2a6b31a8a74c3ac633d334a5494d4d5b4969c097a2f6a2a904cd0a9b24c775cd6153e922b57a4bd96abb041a5651eca4b3e522c3499785dd94691ed2f3566233e6ad92669ba6a9291ecd))
(br 150
(br 171 (k 6 12 0xb3159505515dade6b95ac513f2cd76b1aab3d1466d9964d9313053f5db6456aaa2cd3f5d9af330d73657632d6614aaaacd9a35ca126d6e2953f2cd8b01) (br 153 (k 6 13 0x2e49b2b465edeb1a96a70a7b14db29c774f94f52d5a314b31dccd8097777097305314f89e3b96627d5513e96b717f94ae253d3f52e233706296e9328d3e27a7e2dd6328ceed7) (br 108 (k 6 10 0x3aa6ab9354cd093b2952978cf468cf4c56f4f5aabb1364b9026db145391e499b65d946585115267e98af45d95ac1) (br 81 (k 5 9 0xb318a539273d30e6bacf6f2ed511695292e3367e59a6301093528f64b8c559a4729) (br 94 (k 0 0 0x0) (br 180 (k 7 15 0x669aab72e55113ec518b293044a53d568a12e4a980b3c35cbbb28cb35e024dd3550d5935e522dcc59e9b480a525bd8ac18cd538b7a7aad10a66953015559e5d84c5c966458c2172ad4453a66982594609af294f4da250cb569525c8695c5665b9821766bd9501286acca462cf4d5368dc2eb536cca9dae6eb796b2a763a7a462d6a7cf5295be5e7f0bb35cc1528bb35d8a6a880a9eb33059a5b) (k 5 8 0x33d494053d16660ca4b994b61e9e61ede6b8cfb3a6e7f)))))))
(br 165 (k 5 10 0x35d010a755d773197755cd7278c15dca7c782eca9a894f60ddc60e9cd74fccd6b) (br 168 (br 153 (k 7 15 0x2ccc133c404bbbb8b35eefeafadd3f036efed78ee9f1b30158eee9721c4f49b586ee9fa9c3046290f7f4f8a7b18d98097797252a1a822f69a57d4d4a6ea58ecaaacdc40555599b69f97757060a9cd1314b7498e651976d7) (k 4 6 0x2ecaba4ad727c6c9764fcc501)) (br 171 (k 6 14 0x56cb4ac64eaca2a563176c11665bb368288860a7f2f18341a4888b069b33149536673706aaa6661965dcfdb2365833119b255ad23) (k 8 15 0x555711af2f63541a49294c5714bd5f6357a35accd353163623332829e99e9aa6e9186ba74d52937558cad9af3f9985c57d506674914d99a62aac452932d836917a4055b336bba4a22176752f4852eacca54d5988bb2f480cc66a9b82f6c33d5bc9ed26460f636aa4b935464b3cc52f49faec94abe88a62c19985d94733b1b64648b09aab4d7d654bc6496e9bacb49554b195aaaa933517fb1a7e60d06664ce4a91b34b0a86ba8d93165e9b93d5bd4d506469294d1824e99b491226099a5b9af110bb3145f64d3a5b89d6b99b6529294b66675d))))))
(br 130
(br 104 (k 6 12 0x4d52f48c4c53d9fad427a9aaa6668ca46a59175d1529a90a4d56a91a9698d44245352b666a5996cd0bb4d5525a99a44497526671b) (br 109 (k 6 12 0x4fd5719660cc4808b33067298c642cc9f15eee338b32d4cd324c12b66e314b32d4ad538a7438c1abccc56aae99957669b214e59c05632b58a58ca70ad67ce49b5a9832d) (br 89 (k 7 15 0x1371829719a67d24b785aaeea725d37a9cb48099e968679dea6b1a6f672025a54996d75352a632cb7334c19c866ce693512ce5b8c14b9771b0a7629764b59e33cbb314cda49833313366976629824b4bbcb88965f8edb8968aecf13380aaa56a32cd2ecc5306ee292915eca32d70e19b0133cc129ece2e266ccc953066e23696a6f014cc498b6c53052f3f) (k 7 15 0xb72b4c532c4b4a562976659332a29693ac52ecc912599aa2c19f864cfe929f5ac9e99a4f4cd9ca962eccd2de5a8d826d62cf27cad1b267aec9eb1a3693a56b245091256b34c19f892d26ce52501254cbae8cb334c946c5395a459364f8892b4a15dd3755c935dcfea61363d962cf26ecb3366aa9))))
(br 128 (k 8 14 0x13f13567aa4b31965997287aae99b6c52a6a67976d919e4aa7a2dd3d4f92d46d665949cc453b688a32eccf255554f5b264ad4ae89fabaa6ccea236d0f205b21b4bba5c524da4bcfca51964f95a589722744b94a464f2d91fd4edb16e5263256ace5ac513f9ea1e44539155599925898adb9995d36d4b43e322de3618aa732c2159e5290265ab4569429e8d23c9128c8a5504c5a4ace5a2e6abab73f0b59f8b3295b6a4cb51b111545419faf6a4ccc2d65a9992aa4d75524e4b30b599a328dcf4db32da2cd05d99f359c86d2956a6c99a4e4abad45565e9bb3452511668f29c96a9accd1b5985c93b39244852328dad5a2d5) (br 146 (k 6 11 0x254bd0dbaeaf64f49333cc59fad436d4999b04326665d9499499e3058b5114e6798a29d92cd2a6b399e33d3d9f9b72d14d4ee5a575573350f4e6b616b3f55c9fcb5399e93f4b50f21edb67a5319) (br 148 (k 6 10 0x3148907d316661b6c596a724b57b352cac0a76aead26c89732c4b91260af4b3286db1674996c6496a733d) (br 150 (k 7 13 0x13f27a4cd3d9fb14cd22c33cd59f99aa915d5485296ad74c4c52e5b2a88892cca12e4c599af44f4bdaa93e9cb6c544d95b58a99943350db97ad69d8d90bba7d8b352cc2cd8adbb28a1b6d9e4c455e5ebeab33f1599fac6a7a86db2b3494ee7b19) (br 152 (k 5 9 0x2a4d95d53315d3667a8ca9ad516a2ed3d36622365654f5755e854cf69687cd551) (k 8 15 0x6caf46cb1462b367f3d27a66a73352c29e8b5364c15e8b4cd56d5948527ab5364c16289eaba915fd3914ec966859d74ac9b33f5242cd6e539af356a9355949c992cda6ccc364a99a89ecd56a58cc96693d525596a8b99c8cdb289ccf4cdae935304cd4e69b1b0cf594c5365aa3349fb649fb3d4b27656c956cce49ce0d0f19e6c89da96cf36673659a83265ecd67c7f5a4b5364444bd5a897af4db6c853ab55558cc966cfd5727e4fa774b13eaea926dce67b19)))))))))
(br 114
(br 100
(k 8 15 0x68aa48d28454a8688a2aa70e64ad1557b14a1abe62ae45c98a9f12b235435796acf11a4c53957c8d8e8a986858c84b3a6e35a9f110a935dac9e9ec831872564298a1b2b62858cec7b4ad4e4c4988bd949c51d23b5f43521276c55ca8c46820ab25368a214fb211428acc453642988e32d14d9094d98a371d1314ed12485376893fa7c458a1a3115485aaa457a96a493788a5ac55561a4755b5c44c63a27d1d4548990b1572bb28690857906298b528cb12f8ea8926299a1a2973746e226521a90cf45d8d651d3d8ac3)
(br 110
(br 94 (k 5 9 0xa34cd1d2a440824d668b2bc9a91a9da56a35888b28d53292528aa06c1) (br 103 (k 6 13 0x136819669ac944dc7459a765695e4ecaf2cd632911a2f8d64781b55f2654247ac4c54d9062bd26236a14a49329a94a6b2d2bd6701080ac4a929536569065a88a9636559a06d1) (br 82 (k 4 7 0xad80a3a81b349b166252b32d4972be1ad1) (k 7 15 0xb1264a5ae69d94b4dc812631d5cd3627643a6d6213b285734fa6d322b4a1265ae4c6061335b1eccd9269b136ada06b159b042d652409722bd015891a27c934c90609b57ac5161ec9b142b15985f5672581b4427d3b2bd6224d825c9292bd0d6882a5664f95eb18093281b3413592a3a9b195629ea56146b12ce02c5))))
(br 145
(k 7 15 0xb90b1a499ea69aad113d2b4b93f8c668965534d1468bd186b1628d12fe9bab5554f66b2128aa6aa29a87f314a6cd643310c52e53590a732d11695a865eeae9d88d4d643290e22e64218b21608b12b4832e65218cc568c542c4d5315722e535909823048b468b94d6731d)
(br 150
(br 80 (k 6 14 0x57c9b4d5666b8b127d654d4bd2ed8a6ac8498ae4a921a9ace42a59e4fd254c5ae8682a59e4c91a4fa6ccd90626d6246932a32f4bb62c445949ccd454c459e5c93e27cbb62895acd9b01) (br 70 (k 6 13 0xc52f4cd0c316d88a6d8a6b92a568c529cada4a7294ac42c4b5116bb5694e2c49f295ae668a690a58a22992058b010a780901436524095aa9) (br 65 (k 5 10 0x1ae6299b0105d8f64db0cc53556aa914b286a8a96b561976629436a99ab9) (br 60 (k 5 7 0x4a5252bf212c49498a9ac049ac4481b262a511c68cd33cc5b48c5518c52f5112e64297) (br 55 (k 5 8 0x25cbb5ab5c5d99b0126c58932a4a4280b146a89b3352eb9) (k 8 15 0x13ebb4ed2b1aa62a6c35d625c87c809625c82c80a234b09b262c5588c5808a5b0cbd13680b14cd5c8d5e7d1b186a30cf334fe3391769222b554a5c314b5588d72cc61b1a5aa5d524846aad57233044b1562445324089b22ca34857224c6197aa3548f4618c3598a533d362bc9a98abb40c54972b30b9619626aa6d6a471629a98a40a22186a35c929445524c5212c501202b95a94413213689524994bb15623160218ab16b87f3149b1436198a6aad5725b0cd33cc558a0250ccd3149b5c8b324d1b186a319e5ca7b6954854a53114c5211115458a92a6294ac5012e56a65))))))
(br 165 (k 7 11 0x15a8eb3ca5172c3252a2a569ac0c35559988b935cbb30e522bc6898b3b14e93126bb808af24e3a13654b120fa9b2ee6ad130c4d9326794f61976c58897ab51526291a6697a18abb4dc8b24e024de1aa1) (br 80 (k 6 12 0x62c8525435514c51117a892e4a4a024ec8322c9a98abb1aa27cd557d823559e9b909152947d0c55893e529aaad1aa9d1ab0d9887b40c88acaaca6e662b2a99ab214e5354365737) (br 155 (br 70 (k 5 6 0x2cc7b22c6794a9b30c948c5888af40e1a0d2c54a63ab5) (br 65 (k 3 5 0x4ba6c6b4acbb) (br 60 (k 4 7 0x14a9b30c8b13588a5627b21576768197ab5) (br 55 (k 4 6 0xf6a330cd114a61a6c4d9862f576b5) (k 7 15 0x2537b1b4a326b215145193623a9b6789b62c7b61da45998651080d0c9b94a629aa57551a225253a6e221629b5797b4d53181863d5b164844d98a54c46d6959214a51140e76253115d97ab52763d916618cf4d9112bc8895e9b262c5c0d2b25281cecbb2f56a65))))) (k 4 7 0x26b112b4c51666b98b0118ab11866a98ab9))))))))
(br 128
(br 101
(br 135
(br 107
(br 100 (k 4 9 0x22c8f29d52af8c662c3543) (br 97 (k 3 4 0x2cd212969eabf0d) (br 134 (k 3 6 0xc12d4b9334b9b153d) (k 6 15 0x183352944a42194ea56689da864cabe378fedd294b52e66ab322c3066aa498a58a36a5b1c6293321))))
(br 171
(br 35 (k 5 9 0x21aa4a426d90c598f6459ac599b65a9fc549ba65d3e3d8db3f9864797657) (k 7 15 0x22d2157453c8f90a7c97a864fc34a785ebf91edb0fe4fa86d10b7c146b64982669668a89f1924fadb2f50e1a22c9b455196890d336425b55157db6771663f8ae4343bb6cc327cb3c1976270bb23d974f821b0649a7cdb324ee37))
(br 99
(k 7 13 0xdd4a4518892188b2b86693e792d54e5da944d916b188526c8ba5c146e91222c9b28c9f15ca72ed4a810a554a6a6284fe0d7ba794fb9ac627c5714a40dde96282a6a9481a1a4c82a52b591bbb85a98262a4d6b97a82304dd4fa644c4b34558a68982b1093a78e63b9164da56db)
(br 187
(k 6 14 0x565512a367bd946b98a3b58db34555a789328ec67746d5f06c9de6a1de1a59cbb68d2c26b4b46d3eafa9e4794657)
(br 59
(k 7 15 0x25e3666a94a437b60d9310d97a436b46d7358d5f21a59cad4f20a679826c94d668a957d756e92b485921826c9930d1a3051b268a9f151626db3459a1a68b7472263054a4a6a53495d4498d6539935f256db0f9355ad5959497a5a98a36a7a970526295d7c669934d33cda1bac126aa1ac4c92e6e212645a94a327ccf324a767)
(br 43
(k 4 5 0x63204d1182499628b182459269f)
(br 195 (k 4 10 0x16632452a2a549668d264c64999ea7) (br 203 (br 167 (k 3 6 0x182669929f22cd1) (br 161 (k 4 6 0x25e9ea730d11597a36d119f35) (br 141 (k 0 0 0x0) (k 6 15 0x1934d1194e535454b0d0559546f621b7bc5b072f29aac8d197dcc688cd4b6576b163632eaa68ff5f)))) (br 35 (k 6 13 0x3fdbc6b50d8323ccf116b7aa29693d234992c4cfa5860a9b2bb185a99b2bafa3622cb33452b4d58f9d99b60d8b5ec4fdcd3b978d11416296a66cad5f0cd95abf1b11a4c96267d2c68d0ecea7) (br 219 (k 5 9 0x1924f962cdd3c33d1a58d7c95c6cc4b36499624fced43) (k 8 15 0x50db35ad3e479626d9fca1abe8da9e6da4ca1a3695e0c219436ccb136cff6f33c434d1a5a36434a934656304b124d16599294c53524259a6a68ced1b4ad3e2c2b59174b2576306710cc6599175f0b16093b3bc789aa7c8b3452ba793b62d835cd6324cb13242727e5e2343151a6318a609a29f1666096a6ca4c991a2b121a5a8a562a0a8ab241ee5641696cfb393b46cb08631eede18d2bafd2c4d53e459a295d3d2f11e3453e4989f4c8d1589214ad923452b67d9f8ea714b46d4353dd35acfe47b063589f36d26314a10f6479a244b244f9a28d0c94fa64932cc68966b125659b3d4e37)))))))))))
(br 55
(br 110 (br 141 (k 4 10 0x1672cfa765cb34ad8715cd721c50d2643916c7) (br 138 (k 4 7 0xb39dc5755c689168735cc7) (br 156 (k 6 15 0x30e4324c571ab2bd3f8b90e6b89faa69595f1719c8735f0eb10af61e2e2b90e3bb3c5162e2a58e6ba7c4b5874155254d3b4ad559a93634687c330c546ce50d45555538b9174398f9b) (k 7 15 0x1354ac62a329aa8695b1c9aa57ab2778708f6795f152b6abe46d9cee8b8d122d171ad0e0c51dd26b7a958f3f135a9aaaa6a7a95a861dc8731e7f6325663a5a2cf3f5ed3e61d7463a1a05eafb0e4fa4c6b9f9875709a95c93529866799213149adea5324b3a3243b3e7f510d761c879aa562958e31c3393e930bc45d279705f6f2de8b90e639aca6a86c38ce8bb3e7f45)))) (br 100 (k 6 13 0x27c891ecc323c5498abb1125091ecf115b795150d4b57ece2648923c9b678d67715c5291a5698a4c61a6d85752d3b909878aa7f5721a6d9a24d9465daae35a1c8690ed7242aa921a6a7a86a0b17) (br 104 (k 5 8 0x8a857c5c8767849d054ab50d99aa32a1a768e96761c94b1e3705) (br 108 (k 6 13 0xcf22abb9dc5755c8735d1b2d19e1dd5735d5208796b3d4b868cf8bad404cb165a8db1d3545d4a6d99e8ac144fd05455b62b59f19) (k 7 15 0x1ad7715c6735c468fe54a8466a2a4aca96155721c95b1cd796b14a286796745969292bc62a8a9fac4c366a3a8a859a2ac51dd5b190f28aaa2a58c726d52276b1a86abc652914a599132d29b4b29a96d1463c6d1566c14295262ccafb78fe55d8645443b3c6bb0d8ab509f2bcb1469425a8cd4ac1b66794cc328d42959372d16690a2b192d58ab9)))))
(br 165
(br 144 (k 7 13 0x2a76761ca6d5c5390e5d8fe4a5264c87f24d863459eb51b2689e455cd731ca9629b28699a5aa84629355656a2c4b566c644da32176a526e3a4756a29c5721d8755cd745ca2a7d8a3149b5b453d7e1ac9) (br 141 (k 6 8 0x1ae1dcd79faa45bcbbb3b0f2b0b5326cec386b50d4ed120a067d7a4c572ed4a2851d13960c153ec7) (br 156 (br 104 (k 4 8 0x45dbb354f50d33433d5ec596a46ca46e99b19) (br 102 (k 3 5 0x536df174ac95b1329) (br 108 (k 4 4 0x4c482a948ba5645d02cf) (br 92 (k 0 0 0x0) (k 6 15 0x18e96a628bc1482c648bb0e6baae638ad26a9fac4a92349921ac33593f4ac4d6df1761cd755c8645d5331d0d4acae25317434c7498c32c4fe45d2b21d9edd1298698e2a50d31dbab5))))) (k 8 14 0x67aa6dd0c6a9b2433cb150cd75a942374b536633354ec33dba5a93d43592a1cc469d4ecdb0e63cac518a1263051b25a85ae34ce6bcfd522d42b5827715ca735c1e4da5c8dd2e5469f9a861aa64faaec109f60ddc88a83312a694abedd2bf3f868a31ba649b25ad9c234b12654e4398787958c1535310cd4f90ea1464438ae3fb74b50a9305ba8ca0a5aa4c609428e9ba5a8b94fa648c97266ac58f2d1924352b20ac76092b44b26444b54155f50e624d52b3269a31d0d4adba1799aa936761d9f45))))
(br 175
(br 144 (k 7 13 0x152599aec52ae53972ad43456a1ad914eab9aecd18a6ba1a6c9e44d65a6298266ad4d109b459a22eccf5489b5689b5a89b1579fa352b2d61a1b72d2b55528a6bd351d4358ac914d628c562cb35699b19) (br 141 (k 6 11 0x24caf1fcbb0b36296a2d59a8e92d1833b82a9c6895c3a6b34fd26415192d54e7727e6d9a37706490ac5415b687) (br 162 (k 6 13 0x5a5736499a5a9bbcb23233dbb352829a9bb314ec1624994a678662daa67e4154353d3fa4853aa66a5055355d435ae1a3246299aa72ce771828755db72d) (br 150 (k 7 15 0xa53154f0dd369b22d96aabcfc458b13348b538ae3b90f2b053b64b554cd46b8b5989826e8539b4a1e7d572d54a2d4a54c9260a660cfd6b2ee3fd0d2b679870d12b6194e55c931fcb530d9a5dcd76e98ab31922c6c52b4b10cc5b2628cb64cd1b27f5382dac6a7bb8c9d9cee30ecf5bc931fca7438649dc8f11eaedb) (k 5 12 0xa8b246e91aa1a2e50a32589b73510d648a9dbccf6ecc53b05d55153c754d4f48764a3221dbb2b)))))
(br 185
(br 35
(k 8 15 0x3667e8ab14538d63fb342654224ad2548f213e63b149d2a5622ae6b95735d423c93663b157230ccf6c84fa359b2d1326798631eaab50c0cb55d27435d574f9b68ba358a6896a8e8aba2e9f31cdb2bcc366c645554511a4da2e6889b1ed52a52d63a2772113f2b09d5351d53aae6baa453aceabb6d17628db13f213462a2ec5daa57b3149b86b2459e6a98a5a305155165e4b5314beaeb1a768b82a65f6758c6bcee3705)
(br 177
(k 0 0 0x0)
(br 15
(k 7 15 0x21a8ab14cd1426095a5895210ac5274aba3572449b24ed9a0c75296246b14d9334f32d0b12358a8e8c32c5114759a2855b1909343a768b91767986b5131639576d90d36d6f64d5718b2f4ee5a1126ccb4cd3468a4b468cbd3b8dc146384653e332c4cf9f858cfccfa290d31e2a33e36dd)
(br 5
(br 45 (br 159 (k 4 7 0x18ac9464a11427d22e67ad42199edd) (br 144 (k 4 8 0x29ab8b150d3348bad495b2519) (br 141 (k 4 7 0x14e6390e4fd4c5393e95a5f6718e97a7b4f) (br 139 (k 0 0 0x0) (k 6 15 0x1425a94d64e5a8ccd42c3535365a8e9928cd24bfb0e9aaf6a7a334115396d153d18796cc418e6dd4e5a98d5c63b0ecfaf65b5195ecdbab9355ee8b2f2cec3aff2b))))) (br 150 (k 5 14 0x27c930fc87414cf1574fd26649b6299865d95e438ac0f13e63126b799e4394e6d98e9b) (br 144 (k 3 4 0x22aaab245699b19) (k 6 15 0x829ba5acd5315a46d98f2f53d3b1ae2c54233dba5a8b564cfc2d67f5d2628ca57512329f93f2a6635726a9da5e8c8c924cb1192db33e7f4517b4f9363995f1b))))
(br 45 (br 144 (k 5 9 0x11ac5434cd1328bad49f96a86a8a9ea565c54d96b249599b19) (br 141 (k 5 8 0x5398e4393f5312d5393e95a5f671bb3f0c796a5f4f) (k 7 15 0x2d45a98ac918b1908610d5e5190e21ca3678d6dd2ce0db53ddd2f59cdddbc5498b3758e6de1ea62a4c736d1917753ab8c3aaea92ae61d5752962c719edba78629ba9f0eeab9af0d31cdb9f8c3d9ca4dbca6cfe572d1534d6ce31cd7bfa9eaba5e4b4c518aa130667ad51919edd9fd14c3aee4b67e8ca3a989355ecc54c6ce6ad1db592d2a731466ae13e6ccd48cb446eb1cdb9785a9bac73469f15))) (br 144 (k 5 10 0xa52c4a6a349a9b27925a61ad427c8562af6a8917549174d8c5aab244ad8a5a99b19) (br 141 (k 4 9 0x4f95e5dd9d8715c3b9764db1c63a1cd7) (br 138 (k 5 7 0x4646ecd497a623766b0d23282aaedb232d126296a325a9bac7) (k 7 15 0x1b258b751910d6cb2427cb16eb04aaa9eb5256cd16761c5721cd736b3e1aea94acdb6c8a95a8a724c872c44327c8296a58aed8f2d16a374b54d51996d7427f6d96a628caf7572ce1b6649ccbba9aaea7a764ad3b4d5319fd443765e375418ea6219edd9a8d731d578c87313eab98ebb0ae67976cbe4e5b45)))))))))
(br 73
(k 0 0 0x0)
(br 45
(br 215
(k 7 13 0x649425a8a1a0aaa8ca9c5725a8699a8c8b36e96ac7236a1ddca99319fa431727ed71835de5a9c8a7cb5211baaacd44dcc6a654e368b8c70fe5da1d179584ae5a8c9938325a6ed4cdb9f85aa9c5721e5f87)
(br 225
(k 7 13 0xab95c438cc6492c22f3fc1b3c82b6cc312b629214bef66ad2b9ad4c59d595565e1dc571415498a4da9c5a9bac745ea616a6ea5aa93153525a8e9bb199f84f9476713f551a28725668a9c669ba52b1e9e0b5324d1b3a5ea7a9c439afab2379714f3f45e879b)
(br 235
(k 7 14 0x272a299f65e5abfa5f4345d6f16fcb90ec1afeb3a2f532cea9a2f2b25a8d91bbb8a72b90f4f17b15e5e8babc649ba21cd796a8225aa93148767cfc4fd4f4bd571feda2d4a1334dd19f2d29f055492d30682d4d4f4bd2b9a9574acabd3d8b87)
(br 195 (br 159 (k 5 8 0x6c4394a3310f5310d455926e92c2194e6310d2ccd1538d14388f65e2ecf18a8c942db) (br 149 (k 4 9 0x3348d264b537519232db21a6eb2517) (k 7 15 0x152272a76d8a536cdd63d3c2ab2d4f5214c6a76f23a9692d4569f770c5b7aef6b06d98f4f9684d6a72d9c92d525694e4c990a6367062a9e9ebf94f43adeb3c6cd745c18b2d4c521a99ae2ee2f570a5324db538a536d8e1a26e9930d31d0f2f))) (br 139 (k 4 8 0x2633f5bd6b59d534ad21) (br 107 (k 3 4 0x14346d2130650d0f3f) (br 99 (k 4 7 0x8ca0a9f14a5aa1c3b90e4fa645a942b120adb) (br 187 (k 5 9 0x1292a25bf3f2f4b51b182b4aa296951c9a37432de53b06b892d67cfcbd92da192da7a3657) (k 7 15 0x13f147976cd4327e6b1ba5a9fc5998657b3c5d99e3fa1c9ca3620a5096a64a332f46c9ad3d2bb78669b26898b055554112d95a84b522ac9b38c918b2d555199f88934496d3d1b4ad2f13550ecebdcff8e54c96d0d8f25a8ad3caacff6ea7)))))))))
(br 103 (k 4 7 0x16319ca0a5a8c9bb3f2c2299a29dd9c9f96717) (br 97 (k 3 5 0x47937534ad2f) (k 7 15 0x1a33b2d4a15c468c14dd1764dc5c3460a329426e95c37505455212e51668a1c438d92a4b1314cd3449e9e60a2bcb323c872ed6a508576ea9423caf21c9b1fca96e96a5c98a688d110edd284b552a6421a8cc8516435313750241519375a214e6322e5754b2414e43aae8d1e65a1c49b2a50d315924fe3259d1755e0adb))))))))))
(br 89
(br 110
(br 150
(br 149 (br 99 (k 4 8 0xcf1d467a640fe5b22cdec3a1ea5132c3) (br 75 (k 2 2 0x9f132c3) (br 91 (k 4 5 0x5150f31a7f19e87a8cb495333) (k 6 15 0x304c30994653909d9e4659a6098699cdc678dc3bedc27f376793e2658a6086f973269fa665718787)))) (br 141 (k 4 7 0x142248b2294b1548d74ca7353) (k 6 15 0x4f51916e3b98e33c2c66ec13159761c51adc61ea697a8687a66c71865ba5f369b07716e9b4f519b59eca998e8b0ad465163de2c6299e15262942a516154ac4794446798a994e6a633cd73166b3b)))
(br 136 (k 7 15 0x9aab2a6aaac1232cd26e6392e28d6e5566ab695b8cce4aa99a5a8971a2b75b5199cda46696a3453d466736318795a764ad3b45d314d67f5d2b69daba4649b9cd5c9f85a94b3995a6a27b3f576328ed4435c5b417364ec61a6cbfa7f2b4b95b16e7b4ad06354609a4a896b591825aa6529af8cdd7d7b18266b144dac29eb1695d466f330cfaf8b6418c526d8e344c34b8afccc7f5b9af1b) (br 171 (k 6 12 0x1374c49b4ecc3a335b09326d5b4ef0e594952d52e4bd314a66f390adce70e4188ccfd3b9babf4525e26571989835c66e2a6aecde764c6be5ae3b15068a7a8bd7ed6ada7733136c593b68aa70f) (br 87 (k 6 12 0x256575459da7e8de6d5f16567e568692b2be9b9f96b8a8c399a773727e9de1cb1a6ea1a7656d8b22d3b9f93fa28c363d3b99c5c46d8697) (br 157 (k 6 13 0xc1314a124c61d5f4cefe56ccf2848e25cbeb70afcd53f5be9c77236af96f672be25d5fb0a7a12eafcfe32d708ce1c979c8c14fe8a4fcc199c5c264c54555fa8a8b37) (k 8 15 0x8b19e6ac6cb49223cb122dc8d294c554cfd1527e2d8879e4f64e50f4fca94593f56cc745cb74d88b5471627b534fe36930f64593f8dad6267352c49a96f652a65645ca8abf2b27e95acab8ee4772a5359e9292537109938aea45a57350f294c34a9272548da46f42356bf654d8991624c9b4bd91695acb351292666bb92044699a60aa55a26b3d46cc396e8b92e9ba6c9aab44ce6a58cac9c96a66ac6a8a3646e2a9fd97561ec8b46d6b132949622deca54cac1d4d23c945948c122d32304d54f9225497519f5f356ca9b0ac93395e066a18ae24091b2dd52adce95f43c3ba1eafa6b3d15f8da1e45a2ead15387b0eaf95f5ba2e9b16e2bb0e8bcaf1ea1))))))
(br 106
(br 135 (k 6 12 0x214b51267916a569dcb1344a9a42958f66d9212d6364591960a849d0a19a850a9f4e142a7c395f31533414a15ba6f3b13b5ba62486be62a864863357) (br 130 (k 7 14 0x5242b62a60cc53d2633b47430319a49499fcdc4566e97d8d5d27e2773f97a2e4fcb798a3b4521a5153d8885bd15153369250d1715ca757a77330a4c649b2dcc597a86af97731c6f998b52845b053d7ece770b6a1b5cb79dc6c4c5339b98e2929ea82a6cdca6cfd5b0b73b8c88da636563d3ba18499433720d6f39) (br 140 (br 141 (k 5 11 0x17115e9933ca4acb4d2ceb78b2aaa9e96aa72df0f3b0b6adebcacaaa9215aa9cb79da575f) (k 8 15 0x4453b29a9daaacd30455682ada56a18aaab7879d8795b4adb2a7a2bd3ba68bda7f4d50d635866f3912f50672b2a764e69a0cda6cfd652d66eafa3b5726a4a9065093b5a95a15aaf58d3d29a9da7450962cd0b65aa6ea6b0673450a6a83492e2a6cfcc0b6e6e2af872926dcde7629b3756d3f272a6cee6a5949fd5c9bcee5f15060d153d9ba6aad8cd565452f64d976add5c56e067e2fa6695a5ad15652c3352af3d5367619a5a95b3b5365721)) (k 7 12 0x4f66299a5e9ac543c93b3911a95b3450c8b98e9bcd93550d064d49bc3943b49772aa44a9d57243172765db5ebeb509b2ed2b4eebe4ed119a93ba18db121ce921868b11fccf0ee93cba6c9faca8aa8ad4a245791a2dd36459b69dab4c4a6b3d0c15babe9acad4337))))
(br 104
(br 135 (k 7 11 0x1e56320b5114a8b145668cd2a60a485394ce2a22b05334c52dd2495905456938f1355669381116253054d499c5692772ca33545544c182a6a2b4cd2745b2946b9be2a25cb76296b3b18a5a8a54862a5049bca61b57) (br 90 (k 6 11 0x24c77126af4ed1113ba0a528ea224748d446fa45511b49354f4cd4551d4a63226e419e429124594a60a9f07b26c7e408aa8d9112be0aa5) (k 8 15 0x1112bca89528e91162a6a8ab6c5ba568b26d3b05899b2c67f452231d1626392f1b62831595a6a3488d1529129a28f2b14759a13b35594b18ac64455394cdb64d9169d9454753d4d466c548aa6b398cd044ed1d4a5496066615f334f53b45d194a6d222257a7733ae84ce6f4d54d3b2bd825253b596a207bbd9769dcbd192f7372931d0af4ed2e2da6e41cce8a15366a8b2f2b6c2ca4b7ccc2dc33af98735cb65fd2e37cec5348d11a6da28a9ae8f24cd2966983112be3623aa2cdd3546d3317f4ba6e214c5238b65293737cec41b0e5392eaf2328ed962b05)))
(br 98
(br 140 (k 8 15 0x11ac1264cd534a2a2a9a8ad33535536762dc9f20cb5c791dc09452c529476ae16345476ca850b1428b13982312eb9304b14f8852a4b1b28c35a860a352910ab1188471cd652d47f2d22e30c4b6449f2d565ca905476d21f41893a911e45b92ec12c51a18f7b46d9e93049c767e9daca82a6a4ec8da292f4ed358a92b20b3b8d8db31d351627318e9a96365132409629f969a425cb58eaeaaa8668cd5669b374ee0a13e5acfcc74ae5a29b2d9a8b3906ad96a56d2f3fa289da52a6c1565555454b63711090dee6ec3ace8b93745c974f91b45d86af) (br 149 (k 6 12 0x2c68ea6b112bd534ec2e4995266edbb0eb398b5b85c953654349f4bcb49693261ad458b129a9524d545a49415255357d652c51b5365a2dca74be770f) (k 8 15 0xc72dc5ba5c24c852bd2e5aa1e2524c9522ec472d0f33b099968fc6921e4bab25a9528512eafe6ab40b95ba5d365a8692bc2d4c12be2e9b8289b162c70239e4974d906b729e1fa90e64991a5a92e0832352642a5c5745db65797615f052d50f11a2d90a6195e9706387a0a4badc4b96ac70af82c5d3797132454c745c57a0c8d828a931e1e264a94b96a25a5b9372ec6f28c4e8d0de5baef0545cc71625b986971324992e63ad53785)))
(br 92
(br 82 (k 0 0 0x0) (k 7 15 0x50a649d26b5925a3c94255e1f0d096aae974ea331d09f8888ea7cea4687b4cad4545439bb0e35c89176be22295214b111d4aa34c3d55158c88d204cf2c4de27ccf23a948952162319418b716f2916f1116e812aa8aac52e2a48ac6458cad422566da34aaa2ab14a61e444812356acd))
(br 90
(k 7 10 0x5d144619d43d8a144586812222159e8d11729cf627e3b98ecf8da7693042a253d3d92145d3d9d8a7484c78d9292a656a5232468fe509029f04ea7e0a27cba2841da7cea14f3743d5f3d92d55caf0b64da7d1a26c45d363da36c349846ccd5b1d44d2249d24d32c1)
(br 102
(br 140
(br 144 (k 3 4 0x4ad574ecb1) (br 142 (k 4 11 0x575894bd579fe15a50853067f755550527f45) (br 130 (k 6 11 0xa2b6c8b116a0981b5ce55b50c61d9b9ccec6155b589865b8b19f88b63cbd2909f2de764fe5e63c6c2d73746d5ba4b022de769788d244c16d98f15) (k 7 15 0x141548c2348f2609424e50f46c754b569aad3461957a0d14c498250a145b58958541a4c542777133e2a4bd55968ea4293ba2ac419531e734d46d5d4b52a4b4b14289dab7392771b4b68b110759691b4b68b29))))
(br 130 (br 86 (k 5 8 0x20d0f4dc31a5d1715b4ecd6459fc8b9176190267aa4969264ba76b7) (br 176 (k 6 12 0x1124692258d24639e5794a45256944a1a94e949492963caf4ee86af9b49489de6d87a8929af97735e8657d0f25d6f8b3325898371) (br 194 (k 5 9 0x6910d1a74a474dab88b2a92373908d54449c4a9a609512de7289) (k 7 15 0xa6d2486d952d26ebd9394a6b6458a95b45b9f44d8d8a4ccd1754d1b475374a5b629a536734907d6d673650b6a948d2dccfb5a372d4488b56d1b2d2c4a52db139b2a5a890e86dc3c6f20c536924295e96a245e2f67b22c589866796f1b18296a52db1894e54da490a52485c786f6358f2155e22e5a8920e5d3b)))) (br 135 (k 7 14 0x29aa08ea9499e891e4a13042352e9d93bab9ae29a8d5392b4ecc75f1334ac90a6695a36be7108d9dcd731d4a2c4a5a28a54aaa42b5025891b1a47b52867abe56e774954c42cad1a0d72b46d2e292afa42a9c6d2b41adc141a4aa72d4f5398da7743) (br 80 (k 6 11 0x9ed449ed0c57d9b454ee8d5543f9519ecdc5290a2048d2aa24a895f4b51b2b04f9aca54ac8b3fab44a8aaa9) (br 160 (k 5 8 0x444af524db4548b4ec448ee9e885958db46c8b4ad2e10242a35072d) (k 7 15 0xdb4ac3aa2ab11b64e657114ed291892235150d299b854a536523689af92b2566d9531d4444e4ea8a90ab1177536caa2ca52e225995e52914b39288a1952b127c349622c51d4a512108a725d466ba34b622454ac49f129588a91c67a4ed1b44a34de214954544a90a52a2a8d3c8a9205112524a52b448e24ac774090a8d41cb49ea7612946d0d5f5453d968a4cb5395470b55))))))
(br 130 (br 86 (k 4 10 0x4de7650b1e96a347521e9f26e87b0c4b8f2b1) (br 78 (k 5 11 0x55676269dc9712f1110ac7a228912e8892b19136c29128c91c969442dd3625d8644a32a1) (br 74 (k 5 11 0x26d2d4689b5788d88ea49695f9708ea251b851359d94596d844dcaf4451a8ec64a1) (br 58 (k 5 6 0x8d13546d858515225b5d2a51a8916d5751a2ea3b19) (br 54 (k 5 9 0x8795e4452d4ee6e4dd87238ae27dae444a14ee2e8d) (k 7 15 0x94cec89253114b6ba5089c8e4ceb0a24d37a52eca19a9528d11212e9b889430d25b1d0f22c84d8393bac35d25231112b095f0d469424d15e129ae8a19a9528d9d954469429d88d44b0a3168d286325d)))))) (k 7 13 0x3911a50a6446e249a9429d5c49ad64468f2b10c313e61cb51aac88d9484d91b2d1e562ad169469352562294aaa234ad3c885234ad454955554204ba429bd355fa4aae96a34aaca61f0d21a2d24993e9757d5a0a996a5d554e8972b45b1e6331d)))))))))
(br 97
(br 107
(br 141 (k 3 5 0x3fa3254b1c6a98b21) (br 93 (k 5 8 0x4150d56d31454829428cb048c96a88b5432a2e8c92ac5) (br 181 (k 5 11 0x96a3a1b30f56daf97abe60e6e3156fa589f5ee670d0b93fa862d552c7) (br 173 (k 5 12 0x4d58752d4d4a48ba6aa489e374ee16c93bd98e57c7635ccc8698f1518b21) (br 165 (br 153 (k 5 7 0x9f45cc71aa2c5176ea1e6b06b63a2e2b29a94abe5262e5b) (br 73 (k 3 5 0x2c496a1edd354c5) (k 6 15 0x16d8262cb4d961d5745c96a2d2143c96a926c9ac4c521475b20b18296a4bb0ed7b05774c54d1739ab74c5969436f))) (k 5 11 0x4dd171528ba4225c8cc3d4521b15486f68b2a6aba2ea1eac4dd2f45b566b66d33))))))
(br 110
(br 139
(k 7 15 0x4dc835dd6f54c9bb374326aa198a3042dcee47abcaae6d8b3d8cd36539358b0a9a9cb068325d375bd5f95860a853927260c4537331064da66afd5c9a935d58862b88ca6b1155cd93f89531d9e25656ab335b79590f3694e55d33450a74d926aa1abec106b3ba6e47abe674b0b3acaaccd519a5a6ea1aa652eae11295b0575256af13dada9695b666745)
(br 134
(br 138 (k 5 10 0xc94d91a5a9477359419c7f22d6e5196ad9282b2a6ac5cb4af) (br 135 (k 5 11 0x896099a5a9374bd314d6e60a72b22c9bceb1ea15949aa532d08b5b96ad9) (br 150 (k 6 14 0x3b8cec3946638a35b92e2dc97d5a6cb39ec8b11629e2c61f06d599e54ede99abf2b09ab64c9b88c594abf4b) (br 178 (k 0 0 0x0) (br 162 (k 5 11 0x36418266b24994e5420a127533734e73ac7828ceeb731d376c95b52d5f33) (br 165 (k 5 9 0x535054a452b1e53d8f5ccd969d8e5795150e6f33) (k 7 15 0x4a53550b049d444af3344ae9eaaa62d90236754225f5622ca34cd371f89ac44b6348c13b89d61f1e1ec9b22d8f499435791133d35415b3392664ce226cd742bcd99589716f5f1329cb026cddc6ccdca7b1e6751)))))))
(br 99 (k 7 15 0xd9354cd244c1222b52b49ca96545434c6362dd512af439692d8e95756e5f532621ae8627c4a696a32b6322b635a0d735bd9c6094a56d335b8fe3646b444408daa14d8a7cb4d98ccac12e5a87a663651115527e66a58811dc8319ede67a84b2a5a7d4c5365cd870a1518a156d2d2f3583f9274b45899a84c3ade97a666b11996aca7d4c65614ad9596b735) (k 8 15 0x1332ce9b9377b136c3a6eb396c6b6ac9ca2c5365a9992e4154d9bd2ca589799d6cafa5ea789726c8bcb850a2245adf4e25f0e338364af4a9f43e96429916a13166e2848dadcc199f37b384d916970dc6295c6715f4594641d9cda22c45adc99cdc41a6e1fccf60d6f9687f10e37673b8a136477356c7a2d032b55c4dd3622245a5d67ad8999dc974de9621f970d64d8ef37096d2cee0ee6bb9a6e879065bd9e569f))))
(br 98
(br 139
(k 5 10 0x4f9b61acdbb9b2e16aa2a42a124c246a25ac45362d4a2abb37958af2955b33)
(br 91 (k 6 10 0x4cd2d09e50a5a6c95e31c842b67b294974acaca9ace6365626c7b2793343cb24ac4b26c6b31c34485358a8865292e9f) (br 171 (k 5 8 0x1211199095d532a64fa5c0869b20c8e4793750c528f6add3cae1429b20d2edb) (br 179 (k 7 14 0x12b4644ac7b33e5a2c88da6ead53d2b464599088319e8f318934acaf06f24c63368933d94a83548234cb2d2b52b46449c3db625a90a362391e6d56c43ca6a54f99c2b5734dca6a6f2b36937464be3dab637) (br 187 (k 6 12 0x90ded532f699b6c0ec6b3382e9f0ad5db069989c0eef620db64f8dc4452d46c762a690d2d1b318655cc3b274a14649b23cb16d91b14d3e97) (br 203 (k 6 10 0xfc5f33c831fc4d93a9f2bc8d91b318af4465624ca12c5b64fa5c4b8be50ca63711b4b90646ca657) (br 155 (br 144 (k 3 5 0x54c67b0699dad93) (k 7 15 0x5161ec3af6a8a96a51b67b1269764c528f64bda431863969b73112b96b3c15e6309e1a4a89b294974f8b9b0aa692e9b53cad6d8a8a92a2a9454542a495e968a109d4a4bd365733095a98c666d7b5ad3e24d2d365b715)) (k 4 5 0x4b52146c97a2aadb6cc1ab72b))))))))
(br 92
(k 7 15 0x5cd292d44694aacc5412952a349d4663a14b2986895cd5295acb48a8b54663b571354756a4b496ad61b11135968ea8c8889029513599a73175a867cd46da42a52d62a1d49d22eaf8eaba982b525b114761ad903ba365a5aa1e34ab454e2a5a96f4ccbb544b3aa74322ab74665a243155090d88b24466426d83ab04a5454b533d4226d1d26a8aa1aa143cb56c93946e22d5)
(br 77
(br 80 (br 100 (br 93 (k 3 5 0x31cc14ec548d) (k 5 15 0x1213644f234ad1d4a32c4ee25db64093e54ccc4eaca5689d364c1829216a88b31c9f4862a6b)) (br 88 (k 0 0 0x0) (k 7 15 0x12d2234545449ab667976a560a830d1395284d364cf2ec434cf3baa6459b68ba35830512918f0560a2a40a74a90931ac8b126679bb2ec3aae63a2ead0896393e26e93094ee414a96cad4b4aaea5a8a2d53790860a2a829af06cba360ce2f906c7204db99ade31c9f204db4988128d9ed5))) (k 5 8 0x19e9124d192d431d5782a1e5a926c1182304ee0d6c761d57267372de5ac9))
(br 80 (br 102 (k 7 13 0x57d49414c733c99c5d2b4849795b6da568b94d2c6431929ab2a822a92a2731919e359dc3b8e4898288c8a324c8b3b88e22cd7052d4ba304976482f8d6655d455222b540aa44de42a983bd35056d867cde5627d2b4dcce4e44e96257cce2e8d) (br 106 (k 6 9 0x33d152acd444a9a6091731c9546d9e4d62b1922e9b8ee4999e8d2664993364eb628c4ea54813d90f57e36b7) (br 100 (k 5 8 0x267455942a53a5687b3051b0d2941dcad548ad5ba330509d5b91b15) (br 88 (k 0 0 0x0) (br 90 (k 5 7 0x12b3acd486a2e8ac145ba64a529656a56294e22663246d6ec1) (k 7 15 0x4b48d096ae73546b0467ab65b8714b40ab4f86a2e8d16e22ed91a55946dcc894658305045d3d974ac89465829d11a5b84696e7716f2d4ad82a5060aec8b56e6a4e91a18295276331509d8291a408154690b51b051164b9269d60aa45291731e0a234a986a2aad)))))) (k 7 14 0xcf5498e8b8cf86c146396eab9270f04f91f2d5ccaf24e0a2884f916af20ab9835a1a8b9b949bb9dd5745d1a1a45731d5724e1ec118295a365dad4265574986693b1924c8da484699f054655ed52625b946478832dc46a8c46a3cd21f957514c12334b2ea60ccca19528c96f2d3b8b7cb45491a5bccd1546d5ec9)))))))
(br 109
(br 80
(br 106
(k 6 12 0x305454851b55c872673730e418c18b9339b8ee9b13693112415192330f6094a2628b24d62c718a669922957258a9c6499a2353526d824d54aaf)
(br 102
(k 7 13 0xb73761d6745c2c4d62c4f63ba5c4b9fc830eebb8de930c12947b20b3f9b82bcdd05bbace2c47f234ee15a589ac3f9dd2e9f08ca0b8d68c88a0a8cddd8a4289f99f2d51562434289934d5ca9c4149f1a4b18c9171450520aa70f6cf468449bc5954abc1955543c94c152b2b58a5154d416321aca71129320d52c7)
(br 98
(br 134 (k 6 11 0x105053a78a54d88731d5a95cb4d90a54da9e95d44a08c196d142648d6084398ec11e4915299e3052f0f25a25d9321) (br 130 (k 5 12 0x4b4c11b2531823052929d3c5349d43d296091a6c86cb065a2354a9b2524c4a52365aad1b319) (br 150 (br 77 (k 4 6 0x31c9310f6392f3318e731334b99f93) (br 140 (k 3 5 0xb29634513eb2ae469) (k 7 15 0x27c3d93e5d8d649a9c6390e5959110a9f5399e5312e2ecd627c8e25d1e1ec7f1a43312c6b2ec0312e935394d294c1544cf298692e46099e530ed3c21c8363852d954f14a9f5392e1966f2b12e4f88363976ad))) (br 166 (k 5 11 0x182266a246c3c9d4dc46cc926529a0a42506be55e1e9b93b5963345) (br 170 (k 2 3 0x9d26d19) (k 6 15 0x21f2109ad059355d2f9f85298e9a962aba5f3f18a374513587a32c112f9aa8264db57d0ad5b5219fa3643d6d60a341ec97a2a6e879829d))))))
(br 130 (k 7 15 0x4667eadaeccf14367936af1334a61aa6a5a5cc710f64fa6d4a548ea4b55f50c712a52a0913d9269b2ed3a2a6bb93e9b2ee4faa55a4dd5721c9ccb51746d1a4e51b8cb041945dc9f35906ad5495b0af294f64fccccf4da32c9) (k 6 11 0x2349911a4b54aa6a5226aa52749aa352987b05410a5234bb9688d030a6caf5291a98cb582ad2c426c8d4668a1b4cfb285533d0a5289d30460857d15551832d4e94a9b13322d37431c61ac9)))))
(br 92
(br 135 (k 6 14 0x47a76ab906872766ccdc234a52b53d4b6ae41a6e3396f56c7f4cd0e9b04e952c51dc34932b8a52c13365a3065dcdc773066721da79da7c0873721d36cf09894b2d6298266992c7) (br 100 (k 6 12 0x25a6693a88a9ccf2ec18d5e27eae9d8cf31e5b430cd254a54551b510858a93a99af6a88836386131c85546429b18e5ecc78aaa23365a5552d90c64534999692d4e84e99f2d8890ac5) (br 65 (k 6 10 0x4554e6798e4a9524db64668d92555b27daa9cc44264cf4558a5689d294438ead933c9b27d1a33d9b2d) (br 140 (k 8 15 0x276adc552146c4b46cc558a8e8469628b98f876684d94f8745daa4714e6293629d17199154b4a2136c514d8db545395e3bb351723d7c889b22d2af3653b8aaa29c8d9968c590cdc468beaca8aa354d4f5aa96a3a08d8aa9c9f33d9a11aa721cbb27d8a6396c2aa8d2429cd353d6aa5a07d46922a72a49508d5392a54a2c2366e9f31d9a3363a4dc9bd0d8b5689113e4da358a650d52355e438fe459761dd3e5ec8b4d98e6f) (k 6 11 0x27ea723d15294cf27c4dd0a9b13a868ada098a8ea22d9272136c52b49d4e69a5463a26caf88b048a99e5793ecd)))))
(br 104
(br 135 (k 5 6 0x304a92c4549629719254962cf0839b89d59c8355d0ebb) (br 130 (k 7 14 0x5251136632a1a2f374ed350a6a9ca527cad628ad60835b055e6495f4dd77331439aa7a9da3a2ecc999d1431457b02b29b3199ba7631666314c13666b150216669ea9c77cb8216769ea9f0e2768ea9d3f19ece4ceef1b) (br 100 (k 5 9 0x13662a331510d095364698a9d5448698b2110a2d8d2445218ea7aa9) (k 7 15 0x9b4348d27c9d29ccd2a46099aad2c44cd154854e4d93ec51628894d2b5aa8e99a15a58a3a8db142ed395395ad518a4fb351a2bcbb378cd4d4588cd514c12a4b19f93ea894527e36c54552e29c9b27cbb2a49495acd41c64a1a1a335514ed8a33c628c52c4af66cfd3935466c563341))))
(br 98
(br 140
(k 8 14 0x1069322e4790ea9276498930fd5a41a5c4b92a4c98249b1c6390e8b8854ecc9cb54543d2154843a35052a5829b0439ed5b25d5260a7c23697a35ab6549699b119f88e9aaaea0b3f4b521b48cd1924ccb5216784287b49a0d05a6842b03374852f12e3ccecc91559da429aa5ed94b62aa72220934ba2aa7222cf26f0e12679324361a8969e4c934ac48889f2a4ad3689327c82aa6d2ad8a6a9d6927d1756cf615c8731c5357b4bd1ab4a9c49a5a9f8a89f2a582bb)
(br 130
(br 86 (k 5 9 0x64c54cd1822eca731cd23246232497264c11fcb429cd33b1224fd3133c8325d526093293) (br 93 (k 5 11 0xc7192a727611ac12644d9685323c5f498a529db2364c14b77654d4d5fd1bd492d152d924f2e65) (k 7 15 0x1224e848a6b9169cba93f31e377b596e62649acfd4da7a9c53d4e9733c6c9263654a9b12294929529924ca7c3ca524c88ea6db2c12ae17ca54199213f2d4ec96c442ea4cd91b2b8aaf4f13346d871fd4f9732824e9f2d55d3b3648233c5f21c4d4c79f93536a6267a9c53906e643c4cd272d0419a65b111328eb6536a9)))
(br 135 (k 6 11 0x2946c8c725d5a9b12e4db3c649224ca7c468a6a9529354f2c109f26ccf9686f3268a4edb94b5419aaa44f91e4dac49488f27ccba0e6e2392bb3896a3694ab698a576725298d5d0e4c5152958ebb) (br 100 (k 7 13 0xa91374290e54a7c21d174da94b10d9214475b2a9294b14da5c08147a14695692a4c94a15a8f21d524db3c9683da746d6ca222d831a764cb645b4b83d99e6916c94c754d54a9cab8854ecca29b8d68c4cddc85a7967346a745e56bb) (br 160 (k 5 10 0xb11e55721cd926426e2a9989b13294ab44cac419b891ad3ba7acaa927e5a97) (br 170 (k 4 7 0xc8a9ccf27c4fd3c9b1824f962b98a52c53697) (br 75 (k 7 15 0x66aa2a6a6b3f4cd1514a6793a53d4e4f94f65d622a49d27cc12c43a2a4d95691b5365618288b64854dcb4539b2958a52c5364b51b56df48aa4299840962a919e46962990651f59921c9b54af311222d996dcc294b12b5264a49da532b2d824d532d8892d47559445b36911e5290625b4f538a7958a75692d222d9215375f) (k 4 8 0x2229a9a459102792c49914ad9))))))))
(br 77
(br 96 (k 6 11 0x12d4549ba1e2955b276cf4ba3c2732d5a52e64a3282abf431154151d648a52c4874bcc44d52987a5a27c8d5ccaf24e0a57c4de668ad0d930d) (br 106 (k 5 11 0x2362a52a7ed9458f25793a274af18f334854ec9) (br 99 (k 5 11 0x25c4b49d365114bae6c920d190d94d662262c935a1a12f2d50519a1ab45694aa9) (br 88 (k 3 4 0x454af274a9) (k 7 15 0xad4350512d4861a8aa0a2744b505454d61794a1e59e99a3c4b4f24b51d6c96d4ecc44b68a9993a8a8955257b6454f475b34322a234796c84ccf2d9bd9164b4d94e90533d1557b12514d95ec8a94b33a1c355a07d4b91e2f85f2160aad29552c9)))))
(br 86
(br 102 (br 84 (k 5 11 0x4f9165390543d266b17c830f26490687d9c8299235192408aa2be0a4aa3c418c6579b27d) (br 56 (k 4 5 0x63e2d670b15386f5798f43) (br 140 (k 6 15 0x64c54d5214950d6539875cd5f43c4614e8f50c661d88b17ca72189f2588b29926390de4f9265887429caf478752c493a1ace2b069648ea6a92663) (k 4 7 0x32493a0a0a9720c29e5b5f)))) (br 106 (k 5 9 0x9d0de4ea3246abc9f10f515394863282aecb120ac7) (k 8 15 0xa0a5d1914a2961e4547d47632bb0e254a32c720aaf9198790d077578772bd9e5dcdc579775f19f0f4692d2a55f26a18c8ba19533743c3ec64a1abe2aa32548ec399168f17d2ec133ab38fa0d63ba5c6f20c4b5414752e578de2bccf9b98c4dcc6a095440a1acd8de41a368613134d9577267411374351e22c8f579062bd4e8d15e539c6be5145168647c546cc75058c8af31c9f17c1d65a57a9c8b14e4f90a8312e4794e4f9064588522c8f57c1552c9)))
(br 106 (k 5 10 0x2be264838caecc72c421cd2888475957b4355ea184699a579633f5dc639631548632c9) (br 88 (k 5 8 0x5495527f454549ca22798c888a3438c64a964b3495) (k 7 15 0xa5082a3a8d20a7f52aec9d13aa1906c74642c244abc95a185345d52c549515f0d4688aa5a8ea5632c9044aee0a0c728ac698f3d1952a8cc148d64aa44b545414754eca28c67e2340f6d996a559ea6889141444c94688d448894a83ed14752548954d843250546952234a911a958ce342347d27592449529688ea228d1e4a925632592155e488712a47f153051264fc658ecd)))))))))
(br 93
(br 100
(br 98 (k 8 15 0x1ad310b58aa6ca523a1ec79a6ab64762a4749f9894b210d625a8ca7e426d14b216322091529536534a6cb51d90a542dd2ab4ab629e62528a590e42a54da136a5a9c574dcb74fcac3286d6354b4fe9e10e6d958874d829a974f4ac9b4a8a12bd3f0d090a6d1943a761949fa431914b538ae9bcac95a6f6920a94ddcf62ee7bad8438ce53a6d2b988216568ca1d29435053692b0664fa6d4aa913abe91a8ea1a829451e4a910a57c869a274da2151d1a4af8ab444fa56365213694b17) (k 7 15 0xa957d1918232a2a529aa829a490a5654cec3696a40a3a8aa0a8698e13f43a0a86a56b523552d90b54f84ac148d4ac98ad5522a58e5b4b786c4426e1a54abc62d6742836c85aa13e4d91a854456a8e9192dc9b1662a2be1ad118e4e82158e458fa4093a9b09d9ea324daa517828a28aab2a2a8d2a5052544da961aa122a8693a5ab122aa5a474639a315156a218e68a431514d4f6423462ad547632b9))
(br 106
(br 135 (k 5 10 0x121468d73c96a35ca72dcec9093e86d5c5396a4c886a2d5a629024a8a763b64869166393e93) (br 130 (k 6 9 0xa72b6325b98ac72725698b1712215ab715a48a6c4cb162a59d7914ed75a91d60b448891d4c5826ca730d) (br 90 (k 5 9 0x1651a24fcec5ba6a226329d99eafc44435a293102d9) (br 65 (k 5 9 0x5792644a745ce7e44a2e8518e8db64534da3d99f210d963c548b) (k 8 15 0x2571b4544f93da4ac6569261ac5323cd73cd2c9ca428acdc2e69a2c44e93e8d608be13ad127cc78a8c7678cc33d4b4de426093a4f4d9274c18d8cfa28c78a8f41e50a1b4891e515274d2182679e55e11a3da55176c98e472420e247a351d4287b1379ca368aa427957939889b25112145539a68fa9ea3a15560ce569514853645c9a253c844fc551a5b06990836a7a3d9e48945672255b24545c8fb4d5b5826522a444852744593f153c9b26f)))))
(br 108 (k 8 15 0x4695250811d4e87906a9284f68a983050f695a2e4148d43da243d3163b1486a568b93f4549b24da22ca6228435d1a894c552b513246ab4314c72a65a25440b14a95561e9e843a6e8d28487902aac84c78aa3a07396d849b4f44d96e628b726d4237b1c9aa3a9998b172a60a1356b93682aa5175aa9463a325491a13546902952a4a111aad3456a0a14c4ad0de6a466ce43a54c73462a26ab51379aa2e8d595118684c88e8894a468d6a926cd1464c78e831e5a8ca2e8da860acf) (br 98 (br 82 (k 7 14 0x11506bae52a4f95a26d294083cb1c34a7694a7c5c9329550cb42049550cdc2449550a0ca908d152694a4a6a625b968792a49957d7113269b9aca1a6ae31c9f255422549f2a676136c727d270f182106a930515328c127420d26a913f154d95b05) (k 8 15 0x21e5316a489829b27e87c644ca528ec843d9832b1053c89b4aca9afe88a05321ecc12ca530d0f660c5c8291a445295aa1ed1066a9a6254d3123a1e20c97c3e2ac71723894527694cb5215086924296a36322368d8796a2a4b5284918290520b3fad84cad43696b050909b52d4da56a1988c71329692d87a351d059125224b53268c1442926b511a4660a4ca862a274538a6b51bca7a564b632a13d84d91e994a49492d134af32c1452d3746c644a50546c3c19446a6e6e2661e2528d45c998c91982a85829f)) (br 104 (k 7 15 0x2748d2b427c8d9751db38b2bc8b16ba1a3689f33c4f952b112254a8a2da54fa224cf1aec1468b3c558b2a4c14355b0516582a228ea7612a85134933d9054748544935475622c51d8a8934ed111650d679154fad41624699e60c149d2b4b54350a2b4d30f) (k 7 12 0x8d284a912d52962294b15651a14a8d2753f15094a866e4a70e14a4ca86e6b492daaa960b729d4aa113267a344593f2987c342b51b1d12d435114f96e16e8b9165493a9b22454a2e4ec6542435ae2c55b05))))))
(br 81
(br 103
(br 99 (br 149 (k 5 8 0x59d4b4fd4f2cea78d59fe6d170de41ae76b2a25498a5b93753) (br 77 (k 5 9 0x12934b14a5090b24d2ad0c596a231d11956942d912d4463add27ed5) (br 165 (k 5 15 0x3aa32ad20489255926e893629aa12d626b0cd314d5374d65b0c62859a12d92324b66aa9c83) (k 2 2 0x53d17)))) (br 84 (br 77 (k 5 13 0x82a1e37aee9ba2e4bb1445d8aa10c534a3aad364dd1bab1) (br 110 (k 4 7 0x4acb7256b392e6b4353f10e8f) (k 7 15 0x434668aaa14aa3a8290a52b2453ad416d9a5a90ab120a4b94228485648a14d48595a765aab452d2b4ee7e8bace26e4bcad3b19ba5a569dcfd4e179671d92b26e4b8b69da573f479534ecbe14f2d21493286424ed2b87b146489523ab55396e3251d4d55ad9))) (k 7 13 0xd5324cd0c514eb79586ea04f61424cadca7324ad1b4c54dc34214b52c4c9334ad4086aa053662c5c90a2e12e3b59d3f45e76192629ae962dc6c95ea763d1710f5bace53a2f6b22f9b2ce8bced5395890b24d51b26aa1ea725d174d8a11926a99a4d5bab71ba41ad4f695)))
(br 100
(br 153 (k 7 12 0x21e6d22490c54dd1124b9ba2a2974c489374974b2428ba7e5b08ec5c4bcd9492bc90a2f4b3189baf70d21ec72e294c844494b17b5a6c0ec2a6f6a59de1a4f8a5d35594a6425ec9f62e7e7b0d5a6a2e374d54f50db8826ee26366ca62dd6d54445d52c5a285cad66b2d63796e9b16dcb66c1d52e444a11d56e7b4acac152d72dc6f9faae4f4d5456425fc7735e2f3b) (br 203 (k 7 12 0xad0dcc535c26f1525e1a87886ded8b22e7e26f6b2d662a6e420fd8e4b50f18a9b2c4c795a9c5ac41a1ea74596f50c4854e5931536314265375365a1ed9b18e7e87a9e564324229c7735e1a2d68bcddc361c5b0be3b9bc2de1a4f98e90c3c37ded1613aa152454d4f6e93254d495466267d63a6cb5211373db3631cfe5657) (br 83 (k 7 14 0x16b2d4c696459364b5319dcfc6291a6696a4fd4b16c9b4c52a2b4d545cac506624dca0cb52b4be7ea6c348c93626c971f89731b1c9f89dcfec2bba6226e95a7731b5857d2c1f15a6a98a8325e9b2112b1ac7b26d4b4ee9a4b92d4ee630f136bd9370af9bcee4226d8f15) (br 43 (k 6 12 0x12e8790d45ed66b0d78b129a5ded9b54ccd8b64b0dd54a323184bc5af68b2ae4392e6b9ec4b98ebda2f2b) (br 33 (k 6 11 0x4b9ae8bd2c9b0c6c7a5e63a2f2b117a5937b366c2de42a4a568bcec2a4dd3b96e63a2f6b13150d0d56943257195c8b3aa49f13e9762a2e54c8bcec7b22daf6f) (br 53 (k 7 15 0x54d9d772ae9584bc3a5c2b4b931b1c5cb5c98a5295c5c3babc3a92aa4a7618d9b4ee563761a5857b4bc4dd31a5936bd98f9598cb2a0a4b20b3b9f9492772b19b0d8786d2264248490dac486d68b0b790cee2bab03798c4b4ee7e8786312cda3d82b4b9a5af6636159b4ec7b4b82e4c74b5ed6b1eeee2773f16f2b4354543dbbbf) (k 4 6 0x276ad26cb9314a5b0e2965bb9a1ed7)))))))
(br 106 (k 7 15 0x31ccd21a8aa424852a63adcc51375cd6e3f98b5552c0f649a84839f87936863a8479448b722c9f31e2b190a15b94a56a3429d6e2dd8e628c78ac14265954161a1fd338b83fae48f24cad4fad4455735b9354ad3b5ab74204c72549d22d4249aae27d2122e770f) (br 108 (k 6 13 0x13b5493695a428b95ac51ba82b1cb91724d9bab50a9959364587e8290e8b9174ee6e18e9b4badc20c956296a314975b95e99) (br 102 (k 7 15 0xb50695ca5d05454dd15e3f95282a249112e45845a569dc64c514e6baa67e8a9bab1152a88c6810a958a341dcdd1b47b22d52235124883167ea18fe9f20a94aa42da7717112c71ba8b58a4c4b91521a57b76d6152dd2e45492aa7958979d8832e49bb746ee1d16b705b2dc7b22dae256b72bd064792a083549225b1ed2b6295aa5) (k 7 13 0x4366e87a2c7b4d53b13226d4a22c4e9ac935bb1cad2c4b52bc5c9322564dcb495a0b111a43da4d5226d2b6392b1ecaf0963d8693591e375aea90d22e891274b58895eb90dd958f63593b444696ba653e232bd8a66b4ac7b06b20d324894e9b06b4c9229f04ba6e6635926c75b93f22296a5d1943c96c149686249b74958d627e90995196b8dd4795e9f153171634fca5a5a568ab1d62c5))))))
(br 69
(br 73 (k 7 15 0x4695a508fec10ad22582549ba3054e6b9a29f26429d82d51a26a982344d553ac4359a2224668da52ab52e8b90e334d9304d553abc6a94e4b93229c7f3754a4647f4d495304d158b1c46e0a19a60a2aa28fe6ca77059ba5a1ae7b3051a0ad2a4d110d3b9bb643febc1ad3b9be1cc76e89a98edd29cad878892b52eb7) (br 104 (k 6 9 0x8d274369aa4e8b731dba6b086b784badc9f31cd63f9f443f2e63aae9bd0c43d0537581429b28895f0d) (br 100 (k 7 15 0xc715e13a54963314652946dba274892a4b12bd425c80f5b22e6387d50c56d2d5b93e57c348f56885275721dcc7b790c6ea0a4ba2e3b917485bf12f5b2430f5b8672dd174f8ad284b9639ac0fa6ab04a94846ae3c4e9aa46e04d22a6ca10f0f16cc72d6a5b4e39cb5653b85692a4690ea5c352b0c625902c72a5b24867631c5b8895ea7) (k 7 13 0x35a8442ab53ec12a413e9dc144bc3d4aa72bc5395e46ac456d0f21e41b1dba56adc528a587a32469325093eb913eaf94a5395a5796210663b756e4851523ca15cb54414d560a1a579521426ea958e4c82ca1a4320a2f21e4ba0a305ba6b29d6ed9))))
(br 65
(br 77
(br 100 (br 103 (k 5 8 0x17253b1c615146392ad915a238b2aa8af8698b21286b598f15) (k 7 15 0x112c746c95a962fa3650d5f4bd535ad2b18e4fc6f0621c9f21ab72bf56286c746cb7cb90cc9b865af5695825886c72bede1b18ee3b0eaba2e8ca5e0f652b56424c5194be2a8d8b713ec717d6c339739ba562d4898b915254811dcd95b82590e31a5c510d95b952dd172896385a98f152a4629ecdd29457a253f330bb869516bec4ada5b9de1a2bd1168897454432258e4f86318a4e9ed52a7)) (br 106 (k 6 12 0xa145d9eaf21c9f294a70a142a723ca42489b2b70cf5092a488a1414dd5694ec718a2049f50ae42de1a2244cb74ad29d8e24ca74f88895f0d50c3a9f5a2b5) (br 108 (k 6 15 0x1354758e46ab4a74149bb0e53abc03eada365ccfc3b4ac869dda2414b246cc62350210ec52b50563adc2e4ad315a24a952a5) (br 104 (br 103 (k 4 8 0x9316e3e94a4fd5b492e490abd11) (k 6 15 0xbe1d4694b9ba4494eb71bc5790d29d6e7b1224ea044456a5ba1c5a8da4893a8d16a4491a4a95a6295e2367b17c893756e9316e628fe4895a549729916a8d94e56972214b53156ea5)) (br 103 (k 5 9 0xf242922b716ea1132a714210ac745d8aad294579228aa22b9) (k 7 15 0xc72151721c7b0996390edd069214dd6390e9bab477152a72bc0f67554a2a4c863a64a921c776ead4184935084466621926c70c72f8f65918d1713248a549f628891424fb14a75aadca522a2d4a94553e4c94ab9))))))
(br 141 (k 6 15 0xa09bb3f0ec4c8f76754c775bb449506b66a6250aa4a51215b8d16aabc5796e5a9aa2dcaf2d5a29f068a641adbaa91b262a841434f6e98a68a5d6e2d4d53453ec7) (k 7 15 0x18a689aa6b94e6396a9f2643456a6698a31d175095acf0335529f264d51a28c93eaf29d8a27d6a344a10d1436ce8b92e9babca7678990fa6a93eb52a58e5b2dc12e8bab4a72bd3e255174dc57a1c97264a129d9e27ca9638b1a433f31c9f45c6b8bf335b9ac3148d5a89f538334a562a7d5214ed527d5e35c9fa2f6322e3bccd6e7b)))
(br 61
(br 77
(br 103 (k 7 13 0xb115258972972bc2a4a1629ba2e4d5374d13bcdc9b9b24dcd55c8a920542305622e4b13b91c192d92c48d3452a2548d828a93454512e6d4858a6aa9c2348543d4e87050a147325c9babc579de1a242c5354dd688972452ab71aa5158a2bcb76ea4317) (br 91 (br 75 (k 5 9 0x314dd366670d45c15ec52af0d99b444cd452d49188899b14d1428d2951ba629a26b) (br 135 (k 5 9 0xa1294b1142b52e4435534ac6327d82dd10586b6435a1ad1) (br 155 (k 6 13 0x117354815086ac35176e92b45d2124442a2a609225aaae9f2558a434c568ccc13ac9344ee34a9c998e6cfaa6314d1374a7bda7693) (k 8 15 0xbd8c9bf8a145d3f958b109c774fccc99933a6a0a57a2e2f2b63463643086579ac4fd2d8297ba68dd8ba3693256a719253ca7142355ba5c95b649de1a314dd20a48b54b93252a3153f8b8999f499b150d53c46e0a469926ee5c278ce3ba326ea4ca71ada35f2b64994e206bfaf1355951d5dd7f53d2f82a5a9090e4cc6b4862e0d12e4c93baff3312a68a9c9fd6c36f333baf64ce57c70eed1a9e126779fddc434950eed1998e7970b999a7f17afe6c17c6946c2f629b212281344563252d414dd19cc6122588d2509b33329868dcd573991755cad86c8ee4eccc73cda37972184a9a35f2e615af75745cd621468b64649a54e47)))) (br 87 (k 6 10 0x57eae3455b45e96379dc67021a7ca921ad11ba5c9a27799cdc548a5b25972973786a9c2d49096ad12044e862a96491a97) (k 8 15 0x1ba6898a7f07c9990c6b4ec305ba5c8b51bda22d485649dcb5b664999c4bd6b99b76305754b69652d9387a1cd9af6b589999c751ac9304aad5a2433bddc43582549625c8b568888926b52858a304c56ec5c3158210d60c149752952469620473153e95a4252a1ac15a9723146b435a2152953144e90554aca21d6a7716a62cec316663068a1dc3f5ac45920953161a9090221d3b41552c908694a8aa0a9564b04d12e4930a56491a996c868a1ab513ac9235aaa7))))
(br 107 (k 5 8 0x2c4a10a18c99a9f065344a54fb14464c168a1a4093ea72f619a1eb7) (br 83 (k 6 10 0x16a3566a951dc588cd4d56a6083495ecf2658aa916a4689ba96c582852b152e3b88d25cd6d126e2d52ea58ef0d18a5b8c52dca95a8d511962952cd508712a4b52dcd13ca1e9f) (br 87 (k 5 8 0x4b8ae1f4915b89735b448c86f25da225ca6c51a28918a8f) (br 103 (k 5 8 0x6e33a2e4ba844654f548ce22ea94bb14629a2298ee1dcce4bad446c665ee6e8792eb7) (br 75 (k 5 10 0x12252b140ea4896ec54f9ba6b0b22dc6b4f94a7d0532dd3e2a582a11a277) (br 91 (k 7 15 0x344770771530d1ac7d688d14a882dcd19355420ff7b22f632c6bd97cd127c6b629631aa6692a689dc284dd4862e5fddb5e4155f8d8a129e8dab7050d75fcd8cc3745a9626ea846893ec5bdcdc35952589ba6c99b0f) (k 4 8 0xa1354c5344b52a4609a25a9dc2858a344ee67))))))))
(br 57
(br 77 (br 99 (k 7 15 0x4b519324a716eb52845b8a73199e0c1364f3051b32d16e5693e529b2dd4644996e52ad442b24cf19dcc3758a50850b053e3144f9fd5b24d6a27f050664f92ac913e49ad54e5b18a1996aa981acef6b0cd535b8c518aa72d4b73193e26b5356d9e374c51bab529d270f05a98443314751fc66a99020d63354d6e24294e6ccdd0d3f56d9e2b4b529cc697) (br 79 (br 55 (k 3 6 0x930d55a9931755c27) (k 7 15 0x18cc91ba5293f53d2f5fe0a31adc649a357192a71925baaeaeaa290c5c608c52bcb15096e8c8f23046d2951a15a50b056a24cb11fc498ce52b15ba284dd1ba52b1423495609aca7648a523453b24dd68cdc37430b2435b44308d7373b8609a26aad446582589e4c95396c6294a369ba375a30f)) (br 91 (br 104 (k 7 14 0x20acf1b26b29c224475a91a33e3224ccf1ac99b2e6791dba484b564d7c183334751b828cf8c9921f50d6edcc16a64c34499f45927ea9b17369d80d263bdb469fccd5329c9333a57370d915e3498d3b99ab6678d69725631aa6a4a76ab8a546cef0f) (k 6 15 0xc5294d93542b491629b2274972bd92375aa1826e95a6b24ca708d649374ca0ad943c6e94a60b3cd53b82385ac5324d51dcb20ef0f19dab4acc70d1516496a608218d6679ddab17)) (k 7 12 0x3042708f3726e6712a970d164932630ad649326a9a26f24c4fc31a5c275782952e8cb45824355a34562182ad2bcb169cee192ad314b1bb8c1545218bb3c649a26295e5a8af3a9022bd322d5aa48482a1e64b442bd9218b5318d2e87c359e1e4b543d26a7)))) (k 7 13 0x68cdd0f25ccf3b84f96d4e2dc5b29cbf3b12a1bb3f13c7768a1a21e9bd0c1252e9ba1eb74f8b727cd733e2e2dd8e27e5b9ba6a99a9f12e87c845396ed119f170dd41457c652ec3921af8af2d92187d6ef66b14e4a87723c87a9d3e33c5b95e2793e6b59c7716a314af4ba9da31b))
(br 53
(br 77
(br 106
(k 7 13 0xa14dc86c142ddba50e6e274b731cc18c8c782ce463b6426f3952dba46d742da6e828de4693729cc799d14325a2374c986853dcc5b63c545baee29ebbadd8f1b1151b4c18c91917cde4651a1e450b059321)
(br 100 (br 49 (k 7 13 0x374953149593f48515bd857a9e968d98f651a25498e14f4b22e8ca6e90ded1b34ddc8aa5aab8d143517998ad5550d316420bea8aa5b215a5c94f4b25d8f1d22e68886ab58e5c8dd5495e4b515434c5678972bcc753d0460a2e53a345495e9f) (br 41 (k 4 8 0xd115a608335b94ec713c90c5c9f) (br 33 (k 7 14 0x1b719e5396f3f16f53cad17143cda36c70f25495e9f2664be7ea1abe5c66e4cd5f95ab64ac9f57e378303056e6797254c34ee4f93355d43638c761d3795a2f6b0ee438815396e8b93e6392c548abcfc4f27da231642959334862f3b) (k 8 15 0x15b1828799e3793f7b13f4b0998b6c745d0e5781e29d335b8de2a53f6b1528b9026893e3758e1dd8f55c8ae0f8625c513058f55e668d92c54a568b93f3b06c8b6cf0deaf9f85796e7719e57aa481868a925481908bbaae5bcfda21823ca9cb73444e4344e982a712eb7958871944396e1fa547112a791053750e850b9428e25d22a2ddba811330ad5a53972209d58e276146674520b514862e304a92bd3e330579dc5b52e1a14f3f5492125e8ea433f09da24dcb79585b4862e04c851f48915223b4b46d5a5ca1c19adc2e4a71988a209d58e12ac12253e03)))) (br 108 (k 6 11 0x15edd0dd8eab45ca34475825c862c14691ba62c444bc758e274b940a42414dd68adc43446b456e99) (br 104 (k 6 9 0x15a4e8b72c58a869e44ea345890e46a1a5ba5c82af24e98a86c3c2156e27d15304c72def25dcc7a1a1add) (br 110 (k 6 14 0x959425695e12eaf3162e86b3c9f18a2752a8b8ee4fadc4bd3f13f1fd2bbaa1a38cdc4721c9fd5d3e1dc86cfd2b18c4ae1e9f5bb044151d5491911c44a5d0f5b887aa4b72b53ec7) (k 7 15 0x31487182a72a42355721ca760ab48babc45d8ab106527d8a09f8698ac15092e5895ab708d4aa2e4088d0dec52b53e18242a34ad1bd3258ae4468a0a3aa92bc8291aa75dc4a91a9727e95a1cb7243176288bb15621022352a54a2ec52b572cf12e2046950834a856e2848eadd822dd260da8a887608b687b153e43c2058aa127d72c7))))))
(br 141 (k 6 12 0x3144fd4e678c54f96ea914212acd4759e5b9b26a87927ea114fa4a7e97628b76eb1c4a59a4b58a6ca3a6ac8431c66a58b6468de4545b8c63b93e63c152e31dbad1) (br 165 (br 106 (k 4 6 0x4cc6794e56a1b0f15f21) (br 103 (k 6 14 0x11d2049548425d528b92ac5025e7ea2a1ea94858aa7374d9344469a2c10c51dc855492a449b26891d6e8c5364dd50982c702799d21b3a2e9b8635386326f3f45d2eaf) (br 76 (k 1 1 0xc5) (k 7 15 0x3349d1f4d7254d10a11c4751bcc125d4f34552c5262334c5609a2a701d552628fa97144812259a6e83089e69609a2ad102629ba6089768abc5395e15ecd6e8dd6893f1dd212548d6081e52e98b14d13058eb1)))) (k 8 14 0x25c6f43c4ba1f5b14f55d2e2debe37a1e07735dba971bd5f16e63c146393e6bc3eb73305fcd7ada5d2d99ae69babf8b0970d725d8aa912a6a99a68ac53e638a931d9e13e6a99edd22ed1414975789f3554e5b15e6399e22e975ba1f631ae6696e41552ae825d3ec116ec5364cf9a89f314d935cb733e2e29ac5364cd909aa454d516edd26741267056885895a20a9760a1e9f152589aac718ecf1ba3745097d2e4bcd74861eb716e4babeb77b))))
(br 77
(br 83
(br 100
(br 87 (k 3 4 0x112d12a481) (br 108 (k 5 10 0x13216d4b43d0e264874ac3421c693552b212044492a1e53240b1c1c50e4091d205056792ea9) (br 136 (k 5 7 0xc11e4a9153451526887eb50d15a90d608b55496c98a1ac7) (br 157 (k 3 5 0xd14844866ed39dc5b) (k 7 15 0xc711a43a7c30489318a6438a92d84b98c5f0553193e5b99c87d59212a4c1c78a4c3531164c5c09316747d316e6690f217d525ad942b4a4acb0d354c5348c41123ecb58e409a23f0ad474d5608c743d3a548a92bea9a970d21ec748486a9263b4f6b21b2b968b552c69cb796d7c96c3f1e2a6a5a52af8a92748d356930dc097913e2d65b31556e6454610faa92d6ca77)))))
(br 106
(k 5 6 0x2e4af2744e61a639a30515e369192e53e6898eb5)
(br 104 (k 5 8 0x4dcb731d3d5b45ba765789dbc9642350f3c9155a92e4eb148796a4b95f0d) (br 108 (k 5 10 0x628fac752c15190c718d4a25a5c8d2d42d61ab7) (br 99 (k 5 10 0x14a4f9260fd8b0504992a62b060a5b15b192e415118e5a87b054a40a5c498eab5) (br 103 (k 4 8 0x58c3d191822a6bda3ac186c148d11ab9) (br 92 (k 4 5 0x304992c45aa3262a7ca9) (br 91 (k 3 4 0x11527ca520a1e53ec1) (br 90 (k 4 8 0xc596c1511435829f21aa5) (k 6 15 0x8698ac12740595288e62a7c5443343d3f0d60c1418b0560aa4608c54f9264cab4af09582ac4629631914a8d11103e956096297))))))))))
(br 103
(br 139
(k 6 10 0x5ba76c1574314b648d44c7165446f6b7aa6ada77450af6e97216c50a447f31daa41583390ad8c92e64a3b21)
(br 99
(k 7 14 0x294c941450e5b29444314b9344dd94e6c315525b95a6c972689054550d1042b64a93650c53665a8a862a95ba375594c915648649b32d4c60b530a13155212edd5b84ca22c55c86e992a13150d56d044acbbd4d434b91b5ed6f4ff0e18a98a86a9304ad2e6971d14a5cd6ed5)
(br 91 (k 6 14 0x12f2b3040c51dd924c97256a14c195c3c910be2b4c63bc84214c1244973e93757d0f46d77a18914850f62b44bdb262188298c771424684c8790d0a1dcd16083318c5324d5e0d9206f62198d2f0d) (br 67 (k 6 14 0x96c1a365b13f486375309654e57ab25663064a7a52a0a8e9bb5329e6e98c6e98b3f54856c85354fd2a1f4c568862d4d5f53d5b5ae1b87) (br 187 (k 6 10 0x3362591b37cfc63193285528f0d1a9dfc5c9a26a9ba43d21152dd152a12e4d1648c1589dc9a8b498aa9255219f8c52c460c3c588bef64fc2e466219267710fbde8f365eed737) (br 59 (k 7 13 0xa9857dec5bcd972330a11987f83066430b1569ba4b236631824095221a54b055a1830d2a4952b57258887a429eab44095258a85920af86a8495415aa435ba474589f45920a6e99287ad70d68cdc5ef36c197b3192b139bdad70d3466fa7) (br 203 (k 7 13 0x2d625b06298c77b21f2b0a12a539bdd4c15f95abcc1294b931857decdf3f0962c4811f81f95f7b6ec436ac5b0b92387f1b3197f5ed532f6630959bead1b37896a37532a72b12cfe9709ea9a7e2e4c6344810791988e25886a911ba99fc5698d2e17) (br 211 (k 5 10 0x5c95e172a92c452f36af3791e314b12f93f0672b2f621a966317b3194c8f4b84bc34a93444f37) (br 219 (k 5 11 0x21a43505374275496c6303f22aa2b3698dcdab4b6a69da567f) (k 8 15 0x31d3daf0635499b12c6386a3c4a86368dfc43486c553923b21bd93b0de3fb063318dbf57c9e5ad3b2d2ae982a8a737b337ab26a68d2c436425fe5b0fa98aeaa2a29a34f5cd4b5eca5ce46295a86c3e5635249dec5b3538753dbf19b5789e47e4c6095e5cd4486952a19f89fc344f18c19806258863f8c625a8890a57b14d92845895edd23aa49ca1e3154324e7ed10b987139a58c3e6f57533272b12a272b92b4b1409537b019e6c4b4b8c625ca9379ab47cfc4f37))))))))))
(br 91
(br 73
(k 6 12 0x1ba7713f6094c5a97c3049e18c344eebfa437b0f8d115886346375f15e4f8b52342fb14ad284688d1204c56cb76f61dc56314864852d9dcdc2a6b2b1cd96e95a2a6c71ba8127d8b0f)
(br 173
(k 7 13 0x10d4ac9d45c6096a9512cd131c27495b64660dd19ccc0ce66cfd7d93cd882b65490ad5710cc7879dc10c8e9730e2d6a9dddc74ee1e45ebe4b99c66d2b9985e16a434cca131c8e1021daa66390d2e5f0c743e6643c8618e4743c9733899a5cbe53)
(br 153 (br 75 (k 6 11 0x17f22e4720abda2e8da565f06ca93415dc6ca231d4bef62226ca5b1d222569726e9a26cd06566312b6ca925c94f63aae4b1a255e2f3b) (br 135 (k 5 9 0x137b5c35354ac86a56d91a2a1a6ea799bbbd244f90e29a853b) (br 155 (k 6 11 0x772bc4f19d1709ec193e2584b339832986ac351734486a7e90b64af524c77b0c986af2508364c6dd2958b2b10d68858b04d93444b34a433b8a79b) (br 205 (k 5 10 0x431a23753b3b91c4b1a2638591a46122e9d2c4ee258cc6394c969421a263c148745c665f) (br 225 (k 3 4 0x2be3312d3b) (br 25 (k 5 9 0x4ac95a0a8b89f6b14c95a1c5a992184d96e98c9696a344ee2996b4ad0f5f) (k 6 15 0x344ee338bf6b0b53258a5c98d3b0870d896374516b465624349e5415dc5057786cb486a7e9aa2f052ee6aad4c608f0d45d3b46c8618c8712dbb4eca75f))))))) (k 5 8 0x2bf432362cd544391727e76b589757e36c507714d8721f36b9843e6f570d))))
(br 87 (k 7 14 0x18c9f0df9723c8ba9645c68962add2c5a972754f8de7711e3799c4ff26e18b5866299bc8f13e6304f98ef65fe9627c4f9d4a164ed6670ea304c6379de661ba609928b8ee631324091a6496227c661f90f565ac332f66318a6f07518e66379df2f3713e58a7613e90b162eaba4c17f198a6c9378a0a3a46cccc697) (br 79 (br 99 (k 7 12 0x1fc8710c63088c35436e9052958a5c87f5096c96a32649420865bcd91c648962985b16fe3a2e4714cb8b574f3f84b14c7f19c55f26639999bad85096b7f1825ad3d274b12d286662d844b2f2d16c86305270f) (k 8 15 0x222a4aaf331625c9aa4cd825b14c2d842e0c868f1bc2958a5c8b12d5ba4eda26a9fc24c8d60952588508fec12c55a0fe58b05ba16a8c94246b05721645cc347d688b518261649dc126a1608c15c8c16e85cc34b150c7d6886164ddc6e97224daa6493b5ac4ae22a4b06287664b6d7332765ae66299fc6e85b12c4360d3b629a2939b99c1a264ad6eaae8498b6a14ecaba921bacba6e7f5a5429dccd820b5235428eb04b914ac5326a25446898b3f27f371926f52e8a314d13264208924d4256b04b93467317043d78ee4782866773bf899d6c50f1eb9afec989d90ede5d6b74b12da59fc3448653cdd344ff0fab90f4ff4e2e7053744b4ddb5d5f2e87)) (br 106 (k 5 10 0x24d111329984cb051516c8949a8449b142856a62a94509b2ad) (br 76 (k 5 9 0x15242b7479284b50c649aa6a087797c3c2d4c62191ca085b21e5e52e3ac9) (br 73 (k 4 5 0xd925ec10ba60a22c516ad1) (k 8 15 0x1d46e97260d5a8ea92431413185696a771f8b52389e298693390e12eb99dc87978d98eccc284d9ba96b14e66a490210d3343d6c2394b0fc53082b16a20783f5444e8788e430bea617cc3b5eb98b51796cb7a674b16f21a670fb58238a6a9d2c432d63baa643c3c3608155cbe278ee16d113650e431a26c8a1275825a98a278a64bd1d43cccaba0a1798765d572394b66d733b897cad9b439fc66374c92d425d0fa086925d0f6f6ee43e5e1b34b8eccc2d50f99b2ec3b061b0b61748e4ba1eb790cc6a5)))))))))
(br 141
(br 71 (k 4 6 0x2a4955dc54a1ea72bc608ae5398a9f) (br 47 (k 3 4 0x2d9a2a7062b452eb7) (br 83 (k 6 10 0x41462952a10568d1052d58e548b531cd53353e235196896c258b616da35f0a5354cd33d8e4a825b1d3e90c3c4642d896c563858b14c154852b15a297) (k 6 15 0x509a24b93a13f255212961ba7b0a68b14b55284660a94b14d158b1c334c53458e31ece9f10eaf18e5b95a19e60a85523553e1624f96ea14a8549825bb1dba31d4327cb993f672dda277))))
(br 157
(br 45 (k 6 11 0xc53548122e3151733a7c2ba84d113e970c147b3c5f27e68935484d14fd3ea708c92e9f609a2548651ab193458ad7) (k 7 15 0x1519bc55214b53f22f5717b4ba2f8757c4fc3c4fa2e4852d9b8aba7e1fab30e5b8774ba1e1dc8f0c19bb0e8b92ecf0b14bb5c8792e9fadef6578ec47949354d13b821d171d97c549ba68a2e776786894a9f2a44fb15ae1829f1824b98d5f5395f4b1ae5396e2dd57afa1e21e50b5caf1dccc35d522bcd729da235e2e2b))
(br 165 (br 29 (k 6 10 0x14c6e2b94f4b8d5344ee315ae9f2fea79691853d12dae2c4633bb1c1ba2e4b98e1826395245d5a689dc8f25b3c6e91eaf) (br 21 (k 5 7 0x6a94aa70973056214c5aa9cb6c7102af10e68902638c131d17344ee16c7715a52c5d1ecf) (br 45 (k 7 12 0x12ec12d421e7eadafea7b1cb3a6eaf062cfd5368a1a10a4696a66b3d524d519314a91aa6350d8e19aa1234b50d13567f054fa9c304b5314d54f8cd3155e1ba66aa4c145d9e8f0c129ca9252b14f94d4157b2d3b3638b14ce2ed719e5f) (br 103 (k 5 9 0x2a517344c106353b1cc514e2f242969825f0668f) (br 106 (k 3 4 0x20aa6a7c5a9bac7) (k 6 15 0x34453b1c3355a3040fead66a84915496214247b356a2d48d539ae638ad45d6723ca735d8a3048935ca768a7c99)))))) (k 5 11 0x9745c909824f96a58b1c5ab3cc3a2e45eceaf13e45d9e8f1ba3160a87b5c5f))))))))))))))))
(br 130
(br 104
(br 153
(br 93
(br 155 (k 6 11 0x17d6e2a9524db3c59982a6a353d2ca4995f52d5e5e90db99b252e6294dfc989662b34d52cacd15824356a515b3113164f89ea59b757) (br 139 (k 5 7 0x1632bc16eff9b11cbb88ebfebcd7847cb9514c56d4f6ff5f1834b) (br 171 (k 4 13 0x17726d8315cbe4f88ebf98e6ddcd5f18f4b) (br 99 (k 5 9 0xcc9fb2e932fe98a5e49a777313b5bee647141baaa28dc3c67a6233ea34b) (br 187 (k 5 11 0x3db06199365fb9abf3f17b36ebe57c66d7897e6d8b46dcb60c8db6ee6a58b363d06a7) (br 203 (br 67 (k 4 7 0x7b24ee73f5fd5f2be3d896bd9b6a7) (k 6 15 0x324349369f0b6238feafb6c1227b60caf05f19a6c2fa4c0f69e97ca715eb6c199bb1a0e7ebf84d9273fafa1e0f63343d3eb7)) (k 5 8 0x25ea8a7cada7aa4cfcafae6db10f6defe34f7f4f9b7afa5e20d8362c0cee65f2b6afe9e7eb7)))))))
(br 109
(k 8 14 0x111cba5d7355caea533709f6089f6689f5793745c4725d5f598d55edc44dd66439432a535579115246296b5718b774dd3f6326209f4bcc552b99319b93230531516b255c66cde5251573a4ab4538a7bb8579b39745d5714e4f967771b2b2a2e57aae9b4b8abca5319b8bbd4460d648a8cb31b9c7418a4f99f752be62948b5a890a26ca8a9ccf54829d6a9b214a9a29498ab2450951305a711c674d93e598a7a6c62a92b327d6b9b90f0f)
(br 89
(k 7 15 0x15ab729d1716e476364f85b9ac49a369f5aeb69d9369716e67a3a4f91cb193e498b7b5806f63adadc9f29d1d3d9112bcb198f498da0c5dd1729d3e46c9b1377745e3a5b2ca81aee29cb61515d4ee60ddcf625cc118c7b4d9492847b8d9a716253b1e770f043ea29fa6eca26d5e5e8ad8197b60d63a488388b962b30f4775644716476d737)
(br 73
(br 177 (k 6 14 0x19757d1729288cdc4199e13f9713c7731cd60bf3f13c771355067e43adec7e5ccf31f3665f5e08362af2b733cc7b9d6c4bd6e20d8f1b) (br 142 (k 5 11 0x45d3726e16e57e5d3731f369b1069baafab62c4f4c75b68294a62a8d2caf8b74a72e4b98f1b) (br 86 (k 5 10 0x313044fd372195e60a6c55d8257d2d3b173a4c6c6089b57a377f) (br 184 (br 65 (k 4 5 0x6b16c4f95e7b10a4fa6c5b93e5798f1b) (br 58 (k 4 7 0x539ec5b1ac5399e5b98f5b26d1b) (k 7 15 0x13e3b94e2f9ec6b09752c3154e5b4fd6c16d3e9b13e63c6c14e63e6eb6afa6e14e9fa58b626e9f16d368d8f432a362bc51196962d89b9b8bc5e9523147b16c9b22f4b4dd3e8d92c3593e27cb6304a529cb13d85b27d369f8868d9645b95e8b94b9b96252d8e67))) (k 5 8 0x1655a5794a511222bea52a5acb0d34e25f2f350a95a49720eb6c5a7717)))))
(br 77 (br 142 (k 5 11 0xce9328dabc46b66a5836ddb5625b065473703094ab3892b3a31824c9ad6e67962d9) (k 7 15 0x811aa2e87529d0ab722a588c5aea628b8a718248b14b1b8a7c60952ac93246e522a6924a4cf2c6fead14e3d850af24de8686b6460a7650a0689206c50ee81a9d6e25e46adc7b4c8a14ed3e0c7a8a36b72a4ad314c1679630f0cf2c55219e58aa68a28b31565514a494aa28927ab15a8a29423db3cb5429494a62ac9)) (k 5 12 0x33cc716e67d44545754fd6e5a98a4b8baa7eb729d9e579ec6b07b296634fd4e5b))))))
(br 138
(br 152
(br 169 (k 6 12 0x1825fcc93751da8971636d23267eaba6c9e97a2456931d326a8af4fd5a60b144755fc3982476a27f17656b1ab4a9335) (br 159 (k 5 8 0x9b314a1a8aabaa31928aa1aaec923a9ea645c541abaeb49) (br 151 (k 6 14 0x1515a5654dd3b4f4ad5054555cc914150cc5879922f5ae337514dd578ed9c2d737abab69ea8b712a335) (k 7 15 0xb3982baa6b5b1ae6da06b5d44578da3e97b4908e95b9b6bc6f2830fb3abe4b96757d6e22d51304cbbb84baeebd926afa2ca8cedaf431874750f5cece30f3b81a92b8d5ca1abe59503a29752f55f47692062329329332e7f2eeae2cb7d6b4b2db464b76a337))))
(br 148
(br 103 (k 4 8 0x5253532caf94e4b96ebbd0c596a2a4cdd23) (br 180 (k 5 10 0x2b657a373b5445fece6baf34530b4133256d3b364cb55ecec2af7432a335) (br 59 (k 7 14 0x2ccd726eafa462f4e229cd73242c57a71158af1c8571ac8e2ad0c24d3e29cb1569ae64c645894e659266dcd427d66498b5659b67f13720d2643cdd11c3da0d66b717555f1a30491294aa56c931d8de9b) (br 48 (br 164 (k 3 5 0xde6bab485196bd) (br 154 (k 3 4 0x4ecd926cdb) (k 6 15 0x1671994657962575b3d9459519b3d441aeb1d0d1b57ece97ab6a8a9f611b6b0e3c9ba76a8e1455e868dab697aa29d8ada2c0c9bab6a8a8b71))) (br 191 (k 7 15 0x4ed1b1ed0313e649629b36c4db2c9aa76a2aec19c8731cb735d2636caedf9354eeb632f2e1973524743b79415d87c19cb731cd7498db2bb7ecb9354ecdbad8d7b78bd2b5761ba66ac3510aa33a44d916a6eb046a090b75dcd7a195b5951b5467632e9e9189360ca8aee6e4b) (k 7 15 0xa115ab12462b5629303ea151d5d95a9915a4296a60a7c5397656b6cc9182569432c45dadc9b36eca32ca19ad6f2ec8e2368ed254150f32648a12b43910a1245956ac4b19062dd1d5d95a990996698a5687d374ad4296a60a7c87a6edb3272a0c18e963d595a649af43356409264c93e64cbca1aa2a7acb61eb94150c4c982b0a87512f345e092caf))))))
(br 140
(br 151 (k 5 11 0x106ba95e62957568b721cbd4896755d777115e4dd665a57665d8c4ed262c576d727ac9) (br 145 (k 4 7 0x5ad432769320c8b2d2bfaaebb192cb) (k 7 15 0x17f53465d0cd72ec5c4c958d6b3b86dd8cd7327561b76335cc95d56bca8659ae931b665e5efe0d5a6a6a2b6837f2ff955d8ad2ecc95459f371759aa92a8a825cd77176a4cde9aabcfc5ad355366e9fa873d0c98185dd5d7b15e60d1541b39755469214fbf9ae9f1ecb19aceca68bbd8cd7a18d9526b62eca6b257f35e7656d3f4ee7b1b)))
(br 160 (k 7 13 0x35c375b2d4981334ddbcad22b6a7ad28db353da4cd44f532375b2a4cdca1aa26294a2e2b1b2b3d334dd448529aa9e9ba89bc9793c8bca7b6319b0f4c8a1cf4cd375b32f2a22ce59a6c574ada489b1feaf431b2c513eb79ba7f1d) (br 108 (k 4 7 0x1615ad4332c66ada9ecd51b0999b98946e7b1d) (br 176 (k 6 14 0x189879766bcbc9ec749fc8d3519b61d0f978d79ba465ccbb43cd79ade49ada429ea9abf6d2c6bd3354d9aa7a9f8a6cd66e8d8a1abe58d666bcdc6bcf63b49) (br 180 (k 5 8 0x50c5367691a93350d7325635c6929ec6c2c4c981aae9dacb2f) (br 184 (k 5 10 0xa2b3f3d27aa2a6f7930aa6ada9eb2423b5733e6e58e9a4dd4d9eaea8dd2535) (br 188 (k 6 12 0x2f4b787976649af2f29a6c5899ec746296f232feb19754be1e6bcd4b1987aba46a298e2d6993559d625235367a9da364f4cd5366b49) (k 7 15 0x11d10b3d6144c8556b4b5ca8d235d9a25e9ac3cbb35e7a58dba8e8cdd48bfa7b5d4fd67c8e2455cd74771243edad49e48e97a2bca12dcb16eb0a9eb245366e4dd53a2963a1957534c79f90f31c93535572eccb91aea1af3b8d8a895f2eef6a2d8c1eeeaa2aa30f1265db5e6b49))))))))))
(br 129
(br 108 (k 6 12 0x48a6f2945c48c6d2f4ec0a5a88ce60a4c2dc933054a4b9428b94a6ed72929e9829d8cb9792929c94b053d3766f0f0c2a968667982ab8cf3767a46d579f9515265f1d) (br 103 (br 148 (k 5 10 0x2d63a61d5a2d5065dd974b0d6238a6418358ee9332cb3b394e5baef43) (k 6 15 0x14532c792d4bb88332e968b951516a62b4c94767f3146c282ca94aa4a62ad3250fb486d996ad4750f46f02a8aba063d45271b1ecb55752232d8325)) (br 98 (br 96 (k 3 5 0x8d26c8ea1eb7354db) (k 7 15 0x32435c9315aa94f662324d74ee228ca369796319caf94da45aa4494962b4d742bd2206257a447a1229e91b2517448d371a4ec9da9457af4dbae8b13244ca4a912a8a936c553084da76b7324db2a4f2bad4456d692d3294454a4c88e95a93589b6cd)) (br 88 (k 5 12 0x46d5b4c4af4fc8e992a96043751d32553515748e9e44a63a56a1ecd126b5) (br 148 (k 7 15 0x5b93659d6c57dbca19361228b26d6e4c97a6d8bd64a9c5490e4b9b66595e4bd434ed375395c2bcae2dc9badade26c4dadcc92f4db539846b13626d4e136a710dab56d835b91a244a94c9b6649d44b9366588dadd4e4c88b32ca75e9b67f14a2dec66d88d5e8a92d4cd3055a4c5858e8cd305ae93) (k 4 9 0x639b6916045c6a36921f5d1e487ad4a9))))))
(br 135
(br 108
(k 6 11 0x29c6094e4ed1badadcb1252cf03ddec8b31d6e5891b67aec2847d50ca9528fe4d976246a72ed9ecb236db)
(br 102
(k 3 7 0x8daea60acc83314db)
(br 96
(k 5 8 0x13b21a8e89f21d7b512762f57729252a70a72ed96cf2a22529b2ed42c5)
(br 90
(k 6 9 0x2b691aec6d9372ed96cf136b131455ea28d8ce56ca533eea2af674ed35a2ca46798a1666d9970d27a97cd6a233a8b31)
(br 84
(k 7 12 0xce65e1d2958c589768b2b6ac93b1b6531b17667ac68dd1422d6319ed38d16946d76aca925899e62e042ed163c9294ee36292b332ec61bb29ac8a72ecc533caba775b596835d1626794e628bb2868db3ca711ab142865b3d3d1ba46ac438936a72628691abb27650b171231459a865298b3d2da9eb6a8d1971d18b0d3764a0dd59936b124659aec9db153351)
(br 60
(k 3 4 0x142bb33ca7)
(br 54 (k 2 3 0x11b24543) (br 48 (k 5 9 0x9b07d0ed59a8aea8daecdb1361ed7533d6946d7691) (br 72 (br 174 (k 3 4 0xa713ba8aecc5) (br 180 (k 2 3 0x1494ed57) (br 186 (k 3 5 0x16698aeca4b3cc5) (br 192 (k 3 4 0xa8aeca4992cf132c5) (k 6 15 0x599b62f4a15d83e97a46a1abb29d0a252acaec31a293b8dd456319c2cd768b067aecdb11d2f692b319ea229d16b1e945e94a6ea4ab093250e8b99))))) (k 4 6 0x236bb2b6a0a62b1236cf362b488d376a329))))))))))
(br 162
(br 159 (br 158 (k 4 8 0x1234bd7158d1d26edb46d5b) (k 7 15 0x3251d08ec656122589565494691dca90db4aa6bb31a9a91d2f48e9625ed45764196545a360bba8b0645b5d679d8a54d9b62959b1168ca473b36eded9149263655bd760a92eecb314651d4d5362caa8cc51d6da36cf222ceae60bd6a622b0aaebb31aa9b24d798a3635e775b)) (k 6 12 0x3745b57960ad232d3b6ea93291664a582a6aecd9059d3d4394b3c979b6a4aa73d0a5d9d5f9aa7b5b))
(br 165
(br 159 (k 7 14 0x475b22b59e4b23a9dc6c4dd26378b721cbe6b86c8b5364868753aec26ea78e8762f93e364c16b848d0ea717cd75d96ca8aca5959e9e9b24c53b48d766b067a45694ed49a8923475b21b2a4b5cc958d1d9eaca44488cd6b67b2ca9e91d2149f35c5aad263aeea205a98eb7a8aed52177354dd236c93766a0c23b516cacaad8d99ea2cae9928e8c9475494eea26c93145d1badaca9b) (br 157 (k 3 5 0x63aed7f324d7) (k 6 15 0x33c18e67b0f63498b3afe934f95a304c733d7627d966bcd4a89b2a49af432b6a8a53412931d2922d66a545492d63b3d)))
(br 168
(br 159 (br 100 (k 5 9 0xc52d42858a5a9ba9b0915d9628527a8e9ba41aa458a2c629763c8af5490adb) (br 107 (k 5 10 0x2c6f6399ec98cec276a12556e5396a58aec8b0b55d962b3) (k 7 15 0x36492d74ac9826cabaa4a337d4349aa469294d8ca62625779e93d8690d679625ee34366ba869194c4cf2c50d2f71ba90cf8d9164d9b60d94bd6f3d27a9a9f4b3b3cb12f577712ba869592a71a636d248eae638b35a82e8fa6099a5eb143e97a6098ebb2c6e29f06e5524ca32911264d976b51dee65e84896aa9566ca638bb19ab1ab9575ecc72875d336922ec5da2c9b36db31d))) (k 6 13 0x832d267d258132d3b2824bd255069e526869de6c9a96953e929da5c35e6a92ad6b7acea48d75ae82b1a9e9ddcc94a775f))
(br 171 (k 5 8 0x574cd1766bae6336e217725b1d6cd911d6cabb3d) (br 159 (br 158 (k 5 9 0x2c7491ae88a935d25eb1891a3297aed5b46dae6363ad9) (br 108 (k 5 10 0xac9b7355251d5954125e8d85c54f489365dcd632a4a775b) (br 103 (k 5 10 0x24a5bd951b4d5231b65da36b523288a9258d6a8da6b5b2caadd742b4bb58eb6c1) (br 88 (k 4 6 0x2d4c506d2d4f69da36cd) (br 102 (k 4 9 0x4bd654ed1b49a22a49b75b) (k 7 15 0x11927688a6a5051b5653546a3226288e3489192b1db4b1c35536924a6da765945b1f5494450dad897da412688da4b398911a0a324466b5b2caa6e0c2ecd7b49928cdbd6ac514149519526b75d0dbb9a768895d09f2dda576c1)))))) (k 6 10 0x5054d53d4950d2f2b2ada6a5a686a095b336932928294b3ca0a92505766b9435263a4765e9db64bf96356d7f50d3bb4a3a1af5d54d6a2ed1d35db33d))))))))))
(br 110
(br 148
(br 134 (k 7 14 0x52ca8aaf372c2b4cc52f19e4499a16e9d334a12bcbd6c941136a1548468d26c8f25493b81224579966cc74b0912cd608b7183432a593392a2ab8c9444c114f0a55ca330d121b2b2aae7b111a89834ba782756e54b646cd4488aae285b2c12bd3733) (br 154 (br 108 (k 5 8 0x43d1ab73049ca1e419aec31a457946bd18acea861c67250a32a9) (br 136 (k 4 6 0x1a95099a60ce49cac733) (k 7 15 0x4dc277423698a99a7caf0932bd1ab72f44f98a9995e545453057ab109f455335897a8109d335964995e5e8cb24cc72dcaf2f582990c333ccb59856c557a06928a6d4cd2662a7ca59166593ac3126bd60a848aa96a299a5754552d831915ab18b398ecb4ecbd4961ea18ad8d85467665d3c41077388222c883851826514a6599e9b2b672a9))) (k 6 13 0x65b0240aa42a702d4adaaaa8a6c9ae9cac5112668da72c10bd35cc56ca3221f7127d39545415498252d3b0daae94f2b55252c835b94fcb8a920db72651da8ce46c993150c5a5a5ea7c3ecec7)))
(br 108
(br 94
(k 6 11 0x2dd5252844a448f20d5e58a4c478fe2da3611e9143d164b9355846126b113154aac94b11e41a2d1b57b0c819232331d179a895f33a588323d1632676a3)
(br 139
(k 6 15 0x8ecf46bb3686ac75b4ec52d3b2a53d5b94a579826399e12f7b5bc46543d599e9eadf4b1ed87392b62734b56d869dccc116c333d6254c0c64a3a27b4323a578c954c64a5cd672cb)
(br 134
(k 5 12 0x1794dc0c7a8adcaf2a63ab2a23330b79ca233527f230b72a6732f)
(br 129 (br 96 (k 4 6 0x4db0c1168f11e9b6189b5bd96b1) (br 84 (k 5 8 0x31c9b20c43d62cb25e8d9518e828ecb394ee32acb24c5) (br 98 (k 4 8 0x236ae891285915c5699ea3aa5) (br 99 (k 2 3 0x4cd36a3) (br 82 (k 4 8 0x11aafa6a4db0ccf32cc9) (k 6 15 0x6b8106329ace436c750f35d626689ca1e6bac53a1366ba8d42c31622c53a23ab14c819e728eac53650b2ccf09728c9b58942c9)))))) (br 99 (k 7 12 0x4448ca6a4d89b1f54a28d42c312645936465234198a8e89ca1ea114266a0cc59a88c9f483316ba23a9b52d7320eceb714a20493264a54d96e4194665aa4b398a1264bb0c7322c4e61e48a6cc950996c1) (k 6 15 0x2969da8caf31449b3c4cd9262a6c25c9926c9d2855928d860779ca1e6b93ab128d9632d5e62835caab6a8a48ac4a1608cb20cc55496f35))))))
(br 136
(k 8 15 0x14371555865b9aa659929d0af284d5294bd48992cf067a44c9a8ac42bb194e82f535325224eac6a21625993d55d3aae99263d44ae962b718f359986726a4da84893242ce3645cc7324bd8c93653d199aa459f391929ca362645b9633932666244a13259ecd09948ab22769fa36918c848dc585254bd6489966b1481aa64bd559fa3692a6a27c9d5649913e892c45b849c34c7576a29ace48dd8cc99984dcfd4b1976f46c224992cd3eb1ccd8ac1)
(br 140
(br 103
(k 6 12 0xcb2245e8b328c9b58a4467206659d40af35a369328c9b32d52ad20c15266d2ccb818a5a82a1ce5453362e126a926e7f1d09fc0caf51a364d996c9)
(br 138 (br 100 (k 3 6 0x276afab3032f4c7) (br 76 (k 5 8 0x13d5d67e819675a55b9ace45e98e9fab432e6ab393781a7f63) (br 72 (k 5 8 0xb31359caf4ad17ad7334c526a2ccb24092a6393e2b49f2bd7ac1) (k 6 15 0x5ece5631665eb5c6397aad1aeb195a15c6d2bcc54face40d1632c9f5c5672dcc33152a32cc557c56c0d6626ab3a7cd72b57a2b53958cd79f8a2b06bab118a2ccad26d8241a049f860cdc834e60689)))) (br 98 (br 141 (k 2 2 0x35cc9) (br 96 (k 2 2 0x13b20751) (k 5 15 0x1228eaba64aa44a84993258c0d67575525997a638c23c93b5127654606cd))) (k 6 13 0x1655cc2ca912971d9c943929575966235cc94e6770311d57d6951606ab9399dcfc549124895d2a29d5145155d4d51b659666a96ea90b24a9669a88bce5252b57a2f5ae91589933d))))
(br 100 (k 7 12 0x60a6cb757c31d5f4daa416e9da28a91969b2de7266b3c890cb276733d1392a67a1371728e662733381ac48197a204c74dabe0cf98cfcbd5bc542f62ac51625b8994aace33ea6275039c828ccb4f662b14cc81b3cc5548cf3157a33d8f51) (br 152 (k 7 15 0x2f230aa24e8fe9b19449a2e9fa07732b46b87f1aa5e9a44915a59ac93226cb79cc54151549329f4d96e13e5ba6ccac522a629823326293632b046d2449d4c969544c1c4915275511358a9824ea2f693c899b0545bc89fcf45ea2e9fab4999aa6599e9b12a9f9614fca9a7f3d5ed448bade72266a8a7c60c742de7b390cb33e065ec3d52b1) (br 98 (k 4 9 0x15b13b5551d4dccd1b454b311d8aa96cb) (br 138 (k 6 11 0x6bac7354ecd5474b723a992245893fa193f31ca8af51a544c73f9034fcc74d8b12369dab65717b7526463cccaf9a9354fd6f39) (br 88 (k 5 7 0x5e4a913781a2e5b9172de6b3923a449034fd1d54891059c0954cd4767351) (k 6 15 0x1391439c934069619529b2dc63a2f3b55d439ca746051d9c984548932dcaf2f53b55e735115a16e7753cad9c9d450aae5e9fc435374e517498af8185ba4d3689))))))))))
(br 98
(br 140
(br 141
(k 7 15 0x20d5f2a2adcfca4d0458cd7a18c1504a1445492f6b6678bd6ccd4a0858d75693666b3d5ac33e96a4a82574d99e858aa303204a92cc6caf54936e865269f291674fcb3efd83aa8a7183672dc9f966c75d8c759efe535922ec7b40daf3b09f354a9324bd11ee65253f17b7366d0658cd7324c326d2f2f)
(br 129
(br 155 (k 6 15 0x324b2848d4515576e2b194b455064edae45592570244c935e7f115fd574c4c1a8a2aae8f44c62aae971326a2b2dd45467e8a982d9) (k 7 15 0x4d9966dd0c57d1755cb5adcfc22260dd4bacfc9fa9769576b66ca7a50d4f8acd46baaa4f64aa89933b17729d672dc4ba2ad7a18ce97aaed2e6a9e9434f551ab8ad182d732677292de152309123c923512c4b53667a94c746357d476d256d29608a930a9d2969daceabab74d2fb7523ac1a88cdced354fe2b31))
(br 165 (k 5 9 0xae93ba6a225ea8751364a8a9ab4abb3d0b4c455d2f66a9ea875b) (br 138 (br 109 (k 4 6 0x5fd5558cc927665b04d9) (k 6 15 0x5ce76578a11365d996c12c66a2bccbb889b56cbb20eceaea929f13f524bb20c9b4fa049d8dca6a992b4d55d93165af435e762b5364194628491365765754965b1c555634c982b3)) (br 158 (k 5 12 0x6349b31cb55d98d4c51d50d255a4b56d92fadd44888ba6ab64624d9489635d) (br 173 (br 152 (k 3 5 0x1695447d5f4bd) (k 6 15 0x2f418ecd1f6a25edc5495a4634b131d9b415f55d1116696a60971306eaae8cd63d426c97b35564aa97a66a4a56aae64cec5a55731dc3418b32f53b6bc8e3792f2f)) (k 6 15 0x4ec54992619661114f9b24a9525997b8d31d7627ca6a4a97aecc94c51d2f698d54d94d89131abb494c95551d4c5b65d52f4454d9dd44545b61b7254c536cf)))))))
(br 136
(br 150
(br 107 (k 4 7 0x364cb51594894a43654a98a7f3d) (br 93 (k 6 10 0xc90d554932648a9326ca6ca529b1318b97a4ed662da92d4531596a64dd595bcd99fa242a49d366a6297715958133b592667e2fea95e48932499988a9225673d) (k 7 15 0x19f4b46cdb2f29eacadf91b9991b32edecb84f5525a966db32d4bb19634dc5b20c97db94b4ed3545d6754ca59b665d8f525a533196a5d8f365a452e66b7acacba7ab1aa559c6a7ca59b627aa591252ca54f5514a47d4daa444ade9492ec14fdc4a896a679b22945aaaea5cc4cf4fe7a54d0d4fd4b2c69e165512549f4fd0d2f51205b32cb298942a921ab536536c9)))
(br 141
(k 6 10 0x2a4c13342a4ca9d8bb998c197dccb1afe4a6ab4f176a48d9aa9929b292549a52a57a2a6da2f71a6ca24c68974ea965490356d3f6c96b3d)
(br 129 (br 107 (k 3 4 0x262652253d) (br 100 (k 5 10 0x292bca758d2f49bb0b4d5b44349d4da9ea924a94ad4d9) (br 170 (k 3 4 0x27a912a294b04d9) (br 177 (k 2 3 0x1374a52f) (br 184 (k 6 15 0x27a5e8b2a7a9aa4ac6c354d2f47d48894a453b51091a4814a9f999952f4d52554a52cd15294969448eac12529e8e24bd12d9) (k 4 8 0x26a92a535113b75152a7da4b5252cd)))))) (br 165 (k 6 12 0x1374ed3153c36460dccb4a24ba891a89b260ad34f0c7a8cf6e22a5592271a5b427d7b619770dbf8256a2a6c5cbd5259333) (k 8 15 0x64a529b0a9ad8988faa6a5ea9b290d4d45b49d2bd36c2a9e44aa6676909d436b6a696953ca6dc46d96763112bb99b0497a9eac93d9b89f963adcf5595066694b644cd2f26e4cec7494a4ca1751d55bb884bd6ec641cce9e6bb34ada2e9d8bd989b29ea6e2c6bfb0ab8a93692c65db04d92e641a9ecd99d5c6c952aa8a93125c6d289524a697ac9554d792a765c4655cd3d525559b93b2ecbea6d3d979174345ceb7350a7549824d84da5c5e99aa10d66548863a6d6b30cdb33891304cd364eb7113e9f9664db16b5a0c59a1a45ccf2ceb6b594f6dd8c2a54a0b25493f3d3d841a449913aa9364b5448a926ca731d662848960aec6d93d19f175493d4967e36d6d2a6925eb266751)))))
(br 108
(br 160
(k 6 11 0x30426ccb5291d5a91d5384c942651ab3d22576db17353d3d2e895284a32df121424da953f25d324546d6a850af29b32cdb60b1c528a525d3f4caea4fdaaa917552ab660a7f17)
(br 148
(k 5 8 0x244b3d44c121a24932285829b0991c4bd639b6204db60d3c489433d)
(br 164
(br 168 (br 186 (k 2 3 0x6b99b35) (k 7 15 0x4d53d25aada069fa469ba662d32d40c96c8d5b4cd3bb595b4fe36254c92254f9788926e86990bd434c736ca92043128532491924f51d4d5325d1a58eb023e8a91f4c72f50d2aaba2951d48e5a25c89389422bb3d4d52389)) (k 6 9 0x11522a2368ab54712364da65239111d389aa6748126cd5969234cd358a94f26eeb711364cd8553d3d9f835e373b4dd354762a4beb781))
(br 180 (k 5 8 0x10d1aabadc49ae0496a6ac10c15c66697a5a1950d26d559a935434d2b1b0331e7b51) (br 184 (k 5 11 0x1127127eadb54c15d422552348fa2c9424893f56ce2294b760aeb51) (br 188 (k 5 14 0x28410328a947b25a89bb91d2e90238aeaad92d5d6475126a86a2ac1) (br 192 (k 5 8 0x26b5115199a6e5666ac156cad95b6146355dc4cfea33d26b15) (br 96 (k 4 5 0x4752d4d45563a86a6b51) (k 7 15 0x12d555150d51c50d1aa40c55239124612e2f4a9288e2919433d43457585204a152a472d23697cd53211d31ca14ccf50d4d4ba27e8b9b681942488e33d0e250cd49fa471d23b5523b0dc485de149b53eeb51)))))))))
(br 100
(br 148 (k 5 10 0x22aa891d2752d4d9124b4b556c0c65a7a51976bd0b22b4894f4de2049128536db103b4a5b0d) (br 168 (k 7 11 0x9b1948981a0440b6c4ca5427491448cabd047a8d7a8b91d5349d2852d4daa46262e9fa9b3d0fa96830a249b4f5324f49d2e91d4f52d27a5ec544567abe977122a455136a7a7a99a74d2922bd4b64a2dabd5f6eb49) (br 172 (k 5 9 0x9986f26e2aa1244a9103b4825ccc9dd94568e26acf49ea649eda65a244996c4495a62b31) (br 180 (br 138 (k 3 3 0x12d32c4b66303) (br 90 (k 4 6 0x4f55b52d3336c436b703) (k 6 15 0x6d8da9e8137254ee7e4fd035ce5a87d94aba06a5a92b8ccc56d6d3d54cc44093eb127a9121a26ccb5493132db6309229d))) (k 6 12 0x16508133cb109940e9aa5a93319983cdc4b160461cbead58da9a7ea58a91e5b95e6af319e84f5b62b49b54e064b4fecb2d1034f4da28c5892303a49032ed024c5714a8cb40d7a2929ecc4915c5b715)))))
(br 96 (br 148 (k 7 12 0x236a792d2bd369f10f4f96acb2ec4d92d879852b57665c3421f359bb0ebbace5396eb305899e93448895989ba272e13e8ea1eb721e46aaa48cdc9729d361369f2c4cf32cb356c0c5094e6583d19c4b24487a7ccf4d96627c7348c972c4cf2cd5ac712e27c99a1c9b99c974d87b9a896d3d1d2b58edb) (br 168 (br 152 (k 6 9 0x13b52cb123a5daaa9b1622449f2ed3797026e5a894be14879122aa5da6cf29a943731353c90d204954494c87922aa8a95d89f2c56665) (k 6 15 0x276ab9a4a51561e27ee22dd7648a3aaaa6cab8d2509179d9961a5593351d96a2453eb25e55953cf2434cb36d12530cb8b98e2e2ab9429b549172a5762dd6665)) (k 7 14 0x32c32a5a535995d4ad6a55253512276af9774b55487d0ed3330bb99de443cad549324489fced3352d5740ed35b2ae4fd57b4abaa58c72ce3636cb312d24ca14c9574ecafb489f43d1d54a6c4353531cdbb494c549764b4bb8b9666da242bc93226d233d52ad99d042b5790cb6dd05125e5314cc5426f6d5566692af2ad88a99ebcab69b6148aa2499ab68aab66359))) (br 148 (k 8 15 0x44af51d17b251892b4da4091d2b5662b57a63c5463856acc56b1c813c97126d0f1d44f6065e98ed7292ad36cb4929324f8671e497568ca494ad26512cd10263ad443d1baeaea14ea333e5a29ed221b25674992e3755752d4d91d43d6729c33e3a4f89787a6f2e4745ed8c48ea25a99ac0ad30f17ab3a931b11dc491dcecb69e1622f59133522988db1b50d2f4e21c4b1544911f4cd108714c4bb8904da3666a5d6721f2ea7abb25449032766595e81da440922cd149b8949a0cb55a1e5632825ea629d141aec6ca594eabc0c1c6e252563265632d9eaa4334b54f9022b58e5e8cf0acab59f2d0bb8de8926e4a38d4433d5b48d3156dd552a1) (k 6 12 0x24ad2a8a246b98e33aaa792d48795143c92a92448e97a488f2b491d43d524fd1d1356a2d44d9131d43cd796a644746d5497a96c9443d52488af2f62a50b549f8f21e5124c922ad)))))))
(br 89
(br 96 (k 6 13 0x2447f5142f2b09948986846a44d75095a46d458cca4286aaa9f2925b5115f394461a4464a45d3756ccc568915147f8cc5422e9ba2444e5c9b53e660cb311036b8ea4fac65dc662ad5) (br 102 (br 136 (k 6 10 0x2852528b192a44f91b5153f56d398ca4ab112548a72cf2724f89f3289aa44b72a61ac289120e4b33) (br 88 (br 140 (br 103 (k 3 4 0x474bd28503) (br 148 (k 3 4 0x2b71b514aa95b15) (k 6 15 0x66479244b5a773926a81da425ebead7395153f46e9281a775109dcd62a8193b9fe0c9da4697897abe8bd25034eea36f5e4a49519da075b))) (k 5 10 0x206650492a43521525a4885494a981a246ba724f94f9aa842de9263a6aad)) (k 6 11 0x4348914325137679b65b922ad09d5454540c9ac6cad508234cf50c6c63953515a55d516525c4ad126468fe9f2069aaf49b98ec32d68db3e2b19))) (k 7 13 0x50c9b2dca92725499434234ae29d4c672b491b5d8154a99ccf44e4a99ed156214950ce5695148ec0c9c9771b2363cad254ac59e31c652929ea8279103ccb5a5eae21fd4528e9235cad63a84db14e6395ab1a662b190f24e879267392d54227a999073921a44aed5311)))
(br 101
(br 102
(k 7 14 0x28cb58b98f234448cb048c892aa4994450d284ad52856a1f0336d354358243d3991ca56515a292bd2530336c819b6898c8519fc8d15a63856cdd3581c65424d4db2b583151234554245431e73238ca1ad9)
(br 96
(k 6 11 0x11910d5390e47936cf2ec50ca94649b8194355d5586ca450e6294aa25ea33151034693a2346d0db31c6d26d1b61509121ae5da34b69b463a751d8c92948d2f4751125ed48d28ece5454b61ad9)
(br 94 (k 5 11 0xa7274518e2cf0e213a5ad45714495a50c54bb10a5a9b68bc644c67a4ea5252842a8d9ea9) (br 108 (br 134 (k 4 8 0x6d939326a72d4751750d23) (br 140 (k 5 11 0x9ad2d432ba6dcde72cf05acf57d5749d8b98e9ac8d1b18e649b715) (br 80 (k 6 9 0x22ebb1ec8f26c4f65a949b6819393262ecf27a4b4894f62e09346a958e54c8c4b45d2348b4f66a4d88d26d8f15) (br 68 (k 4 7 0x40a347140ca490f61a22a91378eb6d55) (k 6 15 0x12f0aece562b0a82189968fab1a8d259321e8daaacf1352a2c725aa927264e0d65a4c8c2c5414e66b150d7237350faa1ce5295883e98e8ba6b2364d855a481b3ea2454cfa08db288cf88895454e33d))))) (br 138 (k 4 8 0x616629e942a89c427d4e679769b1595360719) (k 7 15 0x91a9b494c553272a1c348c937172249b94e60d6f52a6223323136b7a94b7cc62e14f3122606b11675dd3736d17a189d0d23d886358aa951519ca368f14ea313a42abd520eea9434a2af6a1a97174d8db24b0346e32cf056942a528a5acc4cf8193133db64c4cf86ca44f4544fa2c92a32c5d5286a32bb))))))
(br 107 (br 100 (k 6 11 0x46d4b1b35b1ac122b74492e358ad4654e22a53add3a2ddb28b10d45d6e31c9f45e32a1b0c6693b32e53c0c9f1b3178ca862970d45d0309581a9d6ea3) (br 106 (k 5 8 0x88898ce4b55a6333d0bd22d03142c78c922207194c58315) (br 108 (br 134 (k 6 10 0x25c3d95ba5ad4bb089244c16192e26a935396a30576bd1235e88d6088b1ed9a5a893224c34e89fc8d46b7) (k 8 15 0x2ec2354e529865daf50308d222bd106c2b99232c49d28cee2f5122c49728c9d29cbd2ec5da26929514aa1a6a4e8c32449d5e8c329ca3588c329ca35a85ea7f5122e4ca2c8da469fa2b355d91114a9fa475118c918e7356388dc0c8b22248af56e1174fc8d52946c329cb522e9f8da45aec444915eadc8da3b0344cf42355f2c21fd179ecd57666a06585825a82352639b1cb526a409398baed622744a8a320c7763a068d2e6716189da37032056ea11232856e5384ec0d9a2849729d825a9761dcc11b461c0d621264b16c6b455031cd1b30c1f56253aed8e1153054e5b93a931153054e4ea2c4b96ac3081444c1539265aaed7b19)) (k 6 11 0x2b456b06524a50d889031ed298ca4c83081a5319588b188a8c1352f5038cced5b46c7b589352b58315)))) (br 93 (k 0 0 0x0) (k 7 15 0xc328c8b09f49986679b6c11b6153312dd494e8276626094a9b13aa326260b0c2629b4eabe38b6c2dc6d4ed266616a96a6d5f2be712a4b7948c336c8b56d3d2dd121454b6ca94a3a9b40c5951d318c14db6d9ec9266d5))))))))
(br 110
(br 138
(br 104
(br 101 (br 100 (k 4 6 0x8b26c8c936af2844c6324dab4bd) (k 7 15 0x1292bd41474abb0eb38ce5c5ab9bb4e26b3946706274a12249b94a76b10714649b1164f9fd628723a6387f26d1d27d629315e4dd664d49bd0d190ee49a6c8758a64318f6464ee3f91d43cad4d929474a12d587498ae338388c6a1a32af26d0e26c57bbb3cb388b24e6e43843a65394a66a21e5721e8624c9f21e32bd)) (br 129 (k 6 13 0x106498b12d537671365ae1cc5cdc8ca1e5c93b9c82767756a1f194e5aa8e8d526d324647159d375eacc8c8ad28592c727641966cf) (br 89 (k 7 14 0x2a28cc8d5f1fc2d893545062b51dafa1e2bf1924c7f0b14749987a6eae4ec4899e8eaaf5f48f4e2cb9b57d0f07b8c8fe4dd5f2e770ff872ae24d161aa4fa849313e49abd574d89118756b3d0f9dcdc3f85ece56327625c3d1d5883faf5260e2b14c8abb4e1dd6c4b4ed374fa5c4caca2464cd6d6b26c7bab89322c8cafb1b5e90f13f8313e5756c9ca833324ccf9dadc4c90f6aa3ac7) (br 69 (k 6 10 0x974dc5727c36a1a5fc9759cd6b71fcc716e7717c4ed6ba18fa86887adcc727eb6b788e8664ba1eb731c9f358fe9b) (br 65 (k 6 12 0x5b0d92f56e57c6c7b2ceab93e266af55cd924d6e55cd95c843a7d6a1b23f926a15685b9925a95ea11726495e5ac347dada369b) (k 8 15 0x19e5b8e27718e5b95f1b16c4f8ee6798e48c975b923319ac12f3b58c674dd1d5b97c26e1b5ac9318cceab8633b92e12e879ac4eef69fccc4b8669ca1f5b0669ca4d6e1b2b92843f93ab1276a98775ad3b9b91d2c52eaf12e42a3a4cd9287add9e474b70b99daae4e942266331a55a8eb24b98b6d5638c72ca5797baba77372aebb8ce639339bdcc6f1630f4fa6c4f8b76795e28487a3a64adc8e92e3392264abc57a7d367b))))))
(br 148
(br 134 (k 7 13 0xa8dac8356c8b30c45ab74f18689272aaa6c55d2d8790f554cb2bd865e8b324c7b22c9b32d3e6bb0423535565554e536519ae4e50f35d86678a35eb643b896adc8d2bcc33d94353d16ad867a856518b2d364af4d996c9) (br 154 (k 7 15 0xa316acb10f20d6e12f3b46f0e20d0fb390f9b88cced1b32daeb32b65fe762b4d78d9368118632d6228aad20cd73130f5ea2c2b6b9544c19cae24ed67879aec71a14ed1a9995e5a98a1dc8d4e86d26d332bcc5588c14089b2dcc50ca4db0532314cb26c87a6ec1508b1605312059d624bfac687b05618c8519164dced729f) (k 6 10 0x474830cd6e9b21ea332c2e4d93056e678931ae8b20c9d962a332d7b5d0a332f3641a1e0b76098abd2e4b1aea7c1315caf42b47f5eb0462ac6bab3)))
(br 140
(br 129 (br 154 (k 6 9 0x3faeb3719f432c6afa863de6c32c9ba789b33e877b2de9fac6afc6c50eb24de9eafcec30d2ebb98f5b) (k 7 15 0x2f460b544fd4353d37ca9394f5314ca7667d044c72a67ddcab88dac4c9a8ab62b4d9137c59394c532b119e6aacc51abe83712776b29e9ba72b899e1512bd62bd504d533cc73645199ec99dd941465acfd5753caed0c6bd146bcee4a9e93d545712773f9688b60d979bd7caf99e182d7325719da9e5bd672ef43276cbd5d3f988b3ced634fe5b59)) (br 154 (k 7 14 0x4b5652bcd95ecbd1434dd5f53d3f4e57a6ca2cb2ae66cd6c4f6e2516726b8b3b1c6c16227d363d91651dfc6bacf43ac97111e62dfd432cf39a790f35d6faf845a7c5898e5d5833918f71adcec58c5156298c3c2f532912bac19bb0e4dd87338ad4385a93e59ac5ae18abd639b2cb) (br 99 (k 6 10 0xadaae9b22d4f46c4d8b637ae73b09b30d926b8d527667d06733f1aa5e8a330cbd648bd6cdc4266b291ae2b2a835d) (k 7 15 0x49ab35b2e6519273b26ec1ade49b2c97acaafb1250d4f5accbac835d968dab77d57d3b325891969dab7599f9374c432d6219eb127ef6ab9473f25e51a76d9326e22b68dcfecebd16b32eb2b282c57a6aa82d7196add8c33e83399f8369323073b26ccb56eae1ad6f33d473f0bd32d6235e7635eb2b3acaa0a46e2b3))))
(br 108
(br 160 (k 6 9 0x132c31964da36cf0972e2caa0d235b84dded89237434d59e16e56b129b30d4364b1c519955c48dd7d864d59e50d9303) (br 156 (k 6 11 0xcb26c4db3c9735ca330c5b99e2dccb2b4a34ca3a136b7254ad28d92c714232536a18c333d0f9ac0c2dccf9a867cd51a4bd930d12d48d16ada768d93b56e6a4ed1b28d6ebd) (br 176 (k 5 7 0x21e9933c86adc43cad55533312624c4d79aac44c6f6b58c3ada36bd) (br 180 (k 4 4 0x57498c0c63903352630d) (br 184 (k 6 11 0x17a86adc16e9963a1a9b17a8516e5ea0662b04ad3626095b3515faaa1b7519e3258e2b2adcd4c581a1a2773515a518fab73157b31) (k 7 15 0x992b4284b92b58e819a95eb04306065eac430ccf9a90f555328e96e6491d04cab4a14ab258e32535868555655152651ab45acf57b3117a40eb2566ba284ad4c55d2f58e86e4440d356090358e24b28bd8e95f35c2f6a71d43e6a18eaeccd232ea9ecd49ac36b3811355d7022f582508993251d2f66379))))))
(br 100 (k 8 12 0x6193d2b565508cb30d8258d0c31ee24aa1a9b0a13058e3061a5eadc54c9db3c9f1624ab13031533a99f0d4d90d31c9f2544a97aada184f92a81a6c652f58a31cbd9ecc45c6064a8955c58e40d7a26c4dae6c72f53d98d444ecd6ada6625a579ad33302b9acaabd6c57b3ccb868ad9534352e546e62da6c286cf4da0cada2c868c6a995718d894b551b8b0d8e4cc112713599eadd44afa7667a9f43276af8afad94399a6e0741) (br 96 (br 152 (k 7 12 0x46c7b22d0315fac85e9fcb74c94323b519c973610535b98ba91729c994af89143c87abf594c935474f243ef21fc9d5c826533b8a3ab13550d9ca6c1fc6509f58a6cc521f794c8c72f6b221a9b5cdcc57d0fac972ad) (k 8 15 0x44b5250a642aa3fa7d1d2b5364ec99599a957c9961ae4498951650d4d532474adcd706504adcd6765f4bac75355ece456e6a27c81a1b5535c9dce6824d57b79081a271213e48a66f24744d93ba7add6d29eadcd67371048a671262752bc9724d5a723a818d74b66b834345bada32d2d9adc44dd918ea4630f7d56d239a96ebd9cd8435c59d8cadca9635553254d5d40d439d935af8b8a1e4ba6cbd27eb750c4ee1ea0cd4b8a6b239cd6486859224a14c848a66f235d1dac89b30d7225a87a4735133410af40d3b9aa1a8d306d3a6ab8c742653b598598195b34f619aac4a7b0a2651db08915651d44af67351)) (br 160 (k 6 9 0x2cd592b3351676940c35d66554d74758e818d74766a8693556d3326a8695e81b3c63a062ccee72b9) (br 92 (k 7 15 0xb3a06bda2d5b46ccf4ec25d668198e9b14227650acd62b71430d306bd97a246bd595a745a762f53b4fe36adcd46795a6289e95b4314656adcc55e8bd5882b686b9af6ca54d3f1370d6a8811645b98abd8e89ba7c8da76d717b1d43e6b312764d61e2c5ae2be812f5358e967576aa2651d15b4ed1ba9b32bd9466391b56e7eb3af4bda369dab7352b29ac367351) (k 7 12 0x26a775cd3d12ead13e5999e6aa6cc52dc57cc550e7e8197a9aaa3592069fa6a27cad5549a96f0f4ce246289f32c35e7665acb35598cb4eccf316076913b16eb6dc5665c6061dd3d165155455655a9ed0d7b39)))))))))
(br 134
(br 108
(br 94
(k 7 13 0xee474b5a352f66c4de3a4692d2354e5615199c7495a3553a58439fc43dbd9745a8c458ee2358e4b89bd2c8b92e46cac41a5a8b578975c94b4ad6ac30b730cb50fa4a91e3ba8caf2ca3ba5897186ada5eaf2a4a3358a92bd1693)
(br 100
(k 7 14 0x2decb8de99abe9b92e9b50c94a6622686129234ea32a8a774dabcc512ac1063224832355e3d93a4b96519444531639d463314814d96555545459394a440ccccf51adc5966287a6696a3a565851951d9ca52a9)
(br 103
(br 142 (k 4 10 0x28d2b03ca7275234855c94654a6c51952cb) (k 7 15 0x30c7b12b32ea632eee5c55158438936991853117587351a42d4b72a4b99aa042bcb99a935a2a3440e56aaa1e98d944cd314de1e10f46cd4b51a6732903a9329b5798e2729b2bd721a56a1329b28d6f11))
(br 97 (br 148 (k 6 11 0x13795a3a6b98f5123a6bb04af03b18cc722d6e4bd723356b0f14f584ea879af2d0aca84999a8aa9c4615849aa84ea328a119a609b56b39) (br 136 (k 5 9 0x13926e9c8af57561998b52dcafc1b2a63072c58da4e466cb56e4dc5b25d4657a649fa7317) (br 142 (k 5 10 0x17127e2feb735cc799ad6a1d4454532609725ace42bd326098a5bd514cd6b31) (br 178 (k 2 2 0x54531) (br 70 (k 4 7 0x631d4999ad457d1420c78345e6b39) (k 7 15 0x853144aad4a11aebca8caf2444c449586b2a8a722f33954531586e22e36d104cd2441c59ad49235114202ae236923594c532132af2d4b91c9514c5612a2a28c260a62992284ca8c62adcb92ecd49a98a19a62983355b8c15a972690ba982d8875ceb26c4ac35145e6a81)))))) (k 7 14 0x10f1539c9335153f8e8771ae1e12dae1dd2ca58e6bd91799a1e7b046a52b2a6f3395a8a2ca97cae7e234990ca5aca6722ca55d3946a5f29267358795152d295153914355ea288a7269c5594ccc6091a62a4e3a9b0fa449a256d834da2c6b9112665665d799c895e5c939f91d0a98ecac9b2347b4be66a3)))))
(br 98
(br 148 (k 6 10 0x13354a235121eb522287b34549335d09f4dac68e9ae55e1e27d0f59996c10c2d2d1252cc943e9e325372d) (br 152 (k 6 10 0xc918287a3a889032066595e48d1499cb5929b1926513a5a95196854d152d649334b6225450332d832b) (br 100 (k 3 5 0x1b44ce5aadd0559) (br 136 (k 7 15 0x9fd6d575942b33795a4a1835bd5b4896a669832b1ae65c95359fd445bd6595a6e8bd2c6084e96b51136819aac1335722c6a8ad42456da8dd49d035a7d3649b0495b35322f49d2d4c144ccc26ccb5953e0a54cb12ac89d2d57260d445057244ad33303f5cab2b48e765958b2cacc132daf2d) (k 4 8 0x14b12b99a5abca6cb332c4d9675b)))))
(br 103 (br 100 (k 5 10 0x16e54cac7b0a3294619695ea2894cb4a154a6d0326288a729497acb) (br 136 (k 6 15 0xcd16a9493a99388f24087f448aa1ac7b2cd7231d4445d2d4e50395939ad997350cd274a395adc4ae5a4aea241899cb5519f8a09aa75266839ca3a9b) (k 6 10 0x65cb326d1d2862072b53d666186a953814b537392ca5e939548b297a65aa61e96ca45784ed94bd2bd03599452a51d15f394d9394749b49837b0e9bce50343d96d1))) (br 78 (k 8 12 0xd13255719261d9416aa13270252955496ae30d96295c5194752d4aaab6a7cd6233930a30ed63db36182499538553e96658c14d9932d0c9a79a2304c31664fb44c93d865d8641a24205354a58264e1488993732d664b44d6222b7264a506b2ce2227c9735d72c31aec927264c0c6399281a0c5b986639ae2dd92a395843d6e4448540d86b918e4690249a8429525256725068ac92a44acd219d1a4092687881488a12a592c13453733) (br 148 (k 7 15 0x2e4a915e50b3495b1c96b245c96a509a2549252d58264a6c88b021fca926e5a87a2cbd085284c9969554b5825a99ac312d5e95e5996a2959a4b58e4e5964d8a596b5730c4f8ceaf21ebd1965ea6aaa8895ace42290a5acb5826154f26cc14c8554aa234bd928b72f49f5ab0475295420cb96a84cd35c5a8da66ce4a5aaa2d6726bb062258d1d14a5ece5a293) (k 6 10 0x6aa24a9264a0ae256ec652e3ad116153c35b46965350f346b640d572bd365358345cbd54ce45f6a222f3968cc45b96335c8926539ad8892651d13569e9f39a588ea249914a619aa63ce53711))))))
(br 136
(br 153
(br 77 (k 7 15 0x8b96650b0cd502da6ec149892a6ac15448ba158a588c53055d2c5223149da2e94a4d6a9f182488f21d562344915459e3058a18ec533d3224ac54484ba6eb31acc118331182c55c9512be9bb06524c5b32b0b92c65a2c4b95a84c972c5224b160898b1db216a9ab64c168c749ab5e53d5156f364ed1755e824ad3d47427eee63a2f3554696535514766f3906cdc6064f98e4c47d13a489b2c54a9a2c9) (br 89 (k 7 14 0x35ccf24d1731456d4f4ed2b9a84718c7f4aea246d2b5b89f4e93d27e63a2f2b62a5ccdb864b8c74ad1755cfe3189d4698a6f2a222e6bd6d4f1ed2b9a96e67845e568dcb463ad4cd2049162a0c0b1cbb4f2b18296c756e23ab1c6d5bbb89ea9b2b5ae2eab93b5ac7f4adaf5f12d29a9ea752933c9694facad294972c595895b16d737) (br 97 (br 141 (k 3 4 0x4ad2d31c31efabd) (br 61 (k 4 6 0x8d4acc52dd350b74d4c595a7317) (k 7 15 0x8328c2dc5ea56c52ba63d44bba568bcd6964b5ac6b957a5d6c62977a8aba9a8b6b2ebdb073715f7f63c41cfd6f95917534bd20c1f11c8baaf4b1beb6316d66b15195ab69a8ecbda9662a2e9f894b5d3952e6a40c9f316d65b))) (k 8 15 0xa555cb5334d762a7ca58f647a56cf13a2753e5ab1caf13e5789f20d3925d6e22e5dd694a66a1da7c0d9bb98f4f9ace45baae9bc769618a9aa7ccf182d72d84fa731709f1dd6e6795ed119f033d8aba7c4d53e6396ed726b399d8b72c6b9a5ea7b1c344bd31e3b3f8da4c53d734de063baae5b98e0ee63d3c63dce6a35e7612e6b8ef0318ac7b583166e57daec798ca7e6cb798f6b9589b8be3bc0c3bcd4f6a3))))
(br 148
(br 150 (k 6 12 0xb74645b8b0b2f5d666a28c95535d8a4f54d4ef0a594c5b8b1c3a8ce17f8ca9f4b4ed3e17a8cd2d1b419af351354653932696b1abe192afd2d4d4e6af17) (br 156 (k 7 15 0xb6d958514a45c95d76da575854dd54344bd5bad45bcc7616aa5aacab884f9665b58f55aed445ecbdb6f9b6ad6320e9ec882ce5755c38aad9d7f8d955546762df2b4eeb635c5be56c2d554db49a913e63d3cce95baacac4cb469735) (k 5 10 0x13d106cd91665926c71964ad3b63cd4959066bacc5a9b2bd14d95992d1)))
(br 108
(br 150
(k 7 13 0x4e4c31868335c33d5e4192e519866b81aee24ca77ab06326586264a565e0c6bdbd1612eb7a2d032b04ba5651936c552867474c926489146c5132835b98233c52a6a2959ec35cb1c476969d8959591d35d1b4986b16fa9a8d0624cb14591b4ac4b1168d8d649b5d86bd2964ecd7498c93159717)
(br 129
(br 88 (k 5 9 0x98a5f656153d294b514a5ac7423d179ca3a98a5628daf35) (br 94 (k 5 10 0x4d5374c6969d8c759d3795916a308f20e6aaf91b62a949aa32b5) (br 100 (k 2 3 0x62a94c1) (br 103 (k 3 5 0x8bad4a531c4e94ab9) (br 92 (k 4 6 0xfe62a8c9b31c6284de0d6f31a2ec3) (k 5 15 0x18a9913609bc1b2eb798c629369945d866696f659a245c65936c563a9461ad4c1))))))
(br 141 (k 6 10 0x136b735c1633530ece439352c5ae9516e2958a6089b5cb1ca58b16b98e2bccf2dcc749af48eadeada7ad1) (br 165 (k 6 11 0x9ba6b515e53d0bd8e9a259e568bdbcaa9316353d4dd653463a8ba4c95a2f5b2ca4ad319e96f0c7bcab6b2c64b7cacb4acab6a57171368f9aaab39) (br 168 (k 6 11 0xceb39ae4ed71465372deadcfd1630ca325cd722cee22d1d40cac618cf5c98220d735bb1c4b8fe4789ccac8f4ed46399064757d57d1945926bd) (br 171 (k 4 8 0x26d6b4ec4fd1945ab69daf49c906d127317) (br 174 (k 6 9 0x57d174c51913b6bac6aacd495ada5e89720d6e53cbd2aaa0acb2b9aa2e5556d988c2cfd4153e3339) (k 7 15 0x2f4a7ab7352a6b2ab31d4f46ba7226235a6cc722cbd4ae3aaa863b2c9b4ae7a1ae46673354ad5512a68a6eb73f27aaa91d5566a8c8b6863cae6b5513b9aa9eb2c66736f0b7639398b9a36926a9f91725f5b1ed26254d131d9763))))))))
(br 98
(br 150 (br 178 (k 5 10 0x16958a2458d651919a5c4b8b326bddc3f368b531e6a2d4cd40ae43693e4aaaec9) (k 6 15 0x15518f2b474c906154f3fade9f2d48116a959592b33ca5638c75e8c75a4cd1469d306061825aae4595a66b510b14489d2d5328c8cd2d46d186bd5c9933d)) (br 141 (k 5 11 0x1af2b2332f4ed3518e81966b51b463967692744c972cd1aac1) (br 96 (k 4 7 0xaaa6b3f55c11d3725d3e5bd4481ab74b) (br 102 (k 5 7 0x56d5752c95a2ebcad2991665a8b74c9631904fa8e064fd66b9) (br 180 (k 5 9 0x2b73f55d4b0c9b8b0a40a6a5a971614812d50b511669d) (br 90 (k 4 6 0x8c9733f55d4b1194aa6b51) (k 7 15 0x2544752a4757a3d17a8190233e345553d95a5eb2a4b750b8cdd5725e065c58e1c49159902244c94aa746392a4089ecad2f193552829eb4b1d49522550bd4893210263a4632649845ccd44fd3d5b565556569da3a9ad2c4690225481284c727c519264faf44aabc1fd2e63acd224769685)))))))
(br 103
(br 150 (k 6 11 0x2d57a7f2dc9b0b33f8a32cd7f476322cd6e25536b1095cd495d7cfe28d1b2568dacd6e1b4834da84a8a6a13a509332b46d3b59863a3735618c720d1d4dae417ab75199625536c9) (br 129 (k 6 11 0x2b6a5c6e720cf6769c59b1e569fa764accb4fe4b510b9a8aea6692b475755aad22aa95d7569544cd4c94f4ae73351254e97a9dad22cf5b545659c99a21c672feb7b1c97958a8d2d3f4accb8e99319) (br 141 (k 5 8 0xa52bcbd34463a6cbbb0e3389b63b0c43b2cc396eb3) (br 165 (k 6 15 0x4ae6a8c88cd9d375b555b29552f71a4d5654dd554c6f25b67a4aeb73927268ab76926a26c8725cb7204c795d4495d7495a2ecd) (k 7 12 0x1192dcaaa7a4dd31b6a3a5955b8c93b58d4d27695d6d659ace4ad93b9fb3458e6a8c8b1a7e4fd19b7a7b2b2575b2b69ed3d3b9cd74122c32dca367cb5958ad9073f4d4b72569acdd664091d2d4855e81379b5ce7f2b58d6b4ed8f51)))))
(br 173 (k 5 8 0x1355b430e56a5a375527eaf97b252ba6690367d57a8931a589d8d919556733d) (br 88 (br 178 (k 5 7 0x2da9a8b3a8e0c4fea3951192e45cb34c9a8d7c9ca5aaba7f17) (br 183 (k 6 10 0x2626bc6426e5b5f155aecd4324c34a9952964ba1d3b4f89128cb54e51b4b57a255355ed6981aaf51) (k 8 15 0x139334914d44e66a92d448ca6aaf84f9668190f9512548a369688b6096abd57ea27f06aaf51757cff8d2724d49957c871225aaf6a25b55f5471a9312b3265ab1aae9fa369c93f4d42560659a6b5f13e8712a5aa64c291a9a8e29296abda8e5c5aa364665a9c84a9666357a8da067f26a8ea324d67e29535819358da449ada492a5b572d6a38315d8c896b5595b6abe9a93746424d964da773f52c59c6c2d5699acb45a66a57cbd92c0ea379))) (k 6 13 0x59932c32bcb51351fd329ca94b716a5ba24166c7666a28cabe45e6a2cc8f66ae45ba849ca32d513ed12be66aa2c9))))))))
(br 146
(br 140 (br 148 (k 4 6 0x1454f5350a95e95e65a771b) (br 103 (k 7 12 0x505512f459d172dd665eac421e93474cb26d52890ce2c95a3a9064d61e8108d9aa3a5e8bd2cc9fc5d6291058a748f599362749b61ae44e8a99699ac910645cb75989b0933b8beb33589d4ec9327287a6eced1) (br 98 (k 6 11 0x5eaa454d44615045ea36146bd549869127a56ca9506a25468a5456a575516690f4ad5196ac440ea22057a96b245892b43eb6c1) (br 88 (br 173 (k 4 6 0x15d515391412f55981ae751) (br 178 (k 4 9 0x13a4dd74b54ed1b22f2d4e497a8351) (k 6 15 0x4fd232d20cd9fdc559ae94f87a8a9c995564c996b2c7b26d3b46c0de7e27e87a7b5f28b2b8ea5e4fd2b515a19192b5152dac84edc59523649d7e8351))) (k 3 5 0x50468912a0b54c9))))) (k 6 14 0x1390bd9ca5615268a1c2d5c45116a752f6a2b10b168992a0cf49c8b3247392d42d6a3416889ca671b32e62cf0b530662c511b2f487abecb689331974595a2f29))
(br 148
(k 8 15 0x344991a29a935b8ab46c9972b35c68a7ac90cb95aae4ad4b5652f4dd5726f4f30345ae96555e9a1a35d9e865d2d372b2a2adab2abf3b11e6c98b4f165a5a7652e7b1b5854d9ac3cc2a8ab298a182bdae8b398ac7b88b10b3ead6fa5a7c8dd8cb0a0c2cd62b0b5c9dac6afabaa2a9a8dc3c4faca50ec6afac2ae94b586b3719a833ec2a6d2ca6a8b578bcb435e935be9652ed66593150cd59274b8d8b59c94553d4b8792d14118697434c59e695513345e9676caaf4534aa899a751b2a28d9514da1ac472cd9b650a5ebd779ca36b568824ccf556c34b1834d297575045a8abdc561346ca189a5ab2d93070b39272a1d1449986419432a4c557c7b20e963052d2a537338b8cba6eaf182bd2c65793661b6419e5ba6db25797a5995f65c6e571d)
(br 140
(br 108
(br 100 (k 6 13 0x505392062c4ad4a91740d02cc8add05525ed1495854b46c7903036648dcacbda2ae3650c55151d9597a9f8c38bcb42c52f548a5b2d5b8b97b3d) (br 94 (k 7 14 0xc70b733d5a4a8b7115525a95e2bca9468d7978a2acaa8d2e3a46d629312222c934a92e2ca9ace5454752b4b51b5797256d2b46d6ac32f627f1d48c9ccd69640ed62b67614bb2ce5034fc9d98eb3dbe56a3) (br 88 (br 154 (k 7 15 0x283715148745c8ba76b295e8eabe6553b57d17d0a4c254d11ae51b8b4e52d7f50d3f8ba77ab1368188140d8651b3c21d1735d962f2cb45a3695e5c57ca7a8b1dbce0c4c6baa2a9e28ecea18a325daf6f12b4da0661d6c46d5a2bf133d) (k 6 11 0x2f2a895b41115895f440c8122e5baa4d132d949c8688da5794739aea36969d45468aca95a9e88ba56cb33cc3b2afa22e95b2ccf30ee29512b35eca23c9326d393063ab5)) (br 142 (k 5 9 0xa8d2d2b5ac9b045a28aa32caf2de6a5c8659a56a43d0345ceacf1465a95ec3) (br 70 (k 5 7 0x2ce47ab4af136b91433166a35d0f49946b71034d92a5195ec3) (k 5 15 0xb715a5196a5c9023449d45c8128d3d5bcd4091bab12b0a1e24a73651746960d5b4f66ac3))))))
(br 103
(br 173
(k 6 11 0x25cc723c4fd354eece4ad4346c48cef3b6396e8bacc4e52b25e0659d1757b0cc3a7e8d90f9da6c636360f2d52f489244c0a76999ca1e93)
(br 158
(k 6 14 0x26aa6a76a7c6d515144d9358dcfc58cb496a0c65aca819039da869bc3c48d37b29aaa785cb45514c69b3926262a8651539545963d9652a2cb1ef164dc749fa2ec9)
(br 168 (k 6 11 0x1591874d2824ee9b756548797730d41a6b14b52ea18ec9a6d94504b130e7ebf93b8190659e1f4513948e964d866c0e5665c74958619632bb3939ae9594ed8f2d) (br 188 (k 6 13 0x52e6a6397a19da30f1d49ca448315d9ca5b7127296c74c90b3ad2b0cd5455754d9c863cee1e247453352d64a3b6f) (br 193 (k 5 7 0x2cc832762c65a9b32c9ca8a818815c4c92c65a50d6b4ee3765) (br 198 (k 6 12 0x15f56454a6243d39589932d27296a634d0932c4a3a59364fe571d57452cb5b4298a834d9c93952eba15f2b4ecba95f39a29875d61e8d82b50f19d52814c456a724e62eb13265b65) (br 203 (k 5 9 0x1472b1ec9346ccb14d585439c939a294387859cad4332e5a50d6b53e3765) (br 208 (k 6 9 0x11d09d61e1f6946c8194b9aa82a7898d969b3912b4e9659c89d8791d43d6a8dd14a6b344c899409179899245d632d) (br 213 (k 5 11 0x3bd9c9fc5c4eb1ca7ddc87a3626ac3ac34b5ad412e2a0d36724e6ba152812baaccc4b13265b65) (k 7 15 0x912eecd8d16aa7487a568e992c516727f1721d36599464bac495a629d85ad2d234dc196d12c697355055d28298d367217595a636725d170c94ece68a2757561e1e4ecc94ae360a191e59ab5528123b3115a9cac45e98ec996d944ad4b8b8c52758ebba8626f3911781d14bab0f0f2ef1b10f40a624e56264cb6cbb5))))))))))
(br 98
(br 173 (k 5 8 0x1634ed2b16227e6ab185e966c795c0c2f6571b186c912ba6a7a97a770f) (br 178 (k 6 14 0x9f40aa32d274b529a24c48b2ca31245d5e88da8abdcea6aba9315c5aaa0aa42a569184796a922b110396a8a32d7ac9) (br 183 (k 6 12 0x474bd354613244b5326aac440d326863a12651996a929a9105cb1ca2235e95d27e81e1da11756215d9223a99214c11eaeb51) (br 188 (k 6 10 0x2f532a6aea91224c914546d2d4c8a96aac5412e259a3a33a991934d3057581aba235414758e2654d0a9a6cb57b51) (br 193 (k 5 10 0x2f4c91326aac497a3a9ea5a5ad3b4ad5d4fd1b2b8caa3a99192853047a25681d3481b26eb51) (k 8 15 0x45c5eaae63854972992f51d2c607511922f4c948962a0897d353d25f2d32b1d26e9da7e2e6bfd352d95848952bd2c6ba5727aae8f49f8ff4129aaedd6a3ab17a25abd205415d5526a951649622c582504b1206aecf4ff8d1aa8e92244896a64d558a8210a1a8babd205415d44ed1b5ea64c10b34c982b1a88489022eaf541354b13071a9310312d4cac5968da8231d1d09365cfd1b02bd365663cb4b895932762ce92b6763a57d82bac0ea397))))))
(br 158 (br 73 (k 5 9 0x35551235412446ab445e9594768a474aa43cbd4a96a6a856922c4d74b527e8db366ab1) (br 68 (k 5 10 0x46d4481d0491071474992b4d54e60635d432baabce62e514b53567eb1) (br 63 (k 5 8 0x5053526ad50bdae95735d1b4de0640cbd2af2d8b91b3366ab1) (br 58 (k 5 9 0x29a990af61cd541344b7354c938a5aa5aa892a22e68d94b59c96533535568a32d5aab1) (k 7 15 0xd15444d4d73693b46e1e5aac46a9923122455a9c9ab3162c4bacd4335d636f1174d56222e9fa6ab1326de6132e6196e345aa649652ba9fd1451b5466cd5624785153558b2c8b9a281dad3b46f06570d16a992272c31039888e47a6c5eacd635b061cd5454c8d16a93f6489ca446895b46e7eaed14244a96252a32d948bb54578d55491b66cd5626b))))) (k 5 10 0x1952764397a2f4954c91d4ad82b0d147525ab51225a91d9c8792d6c365)))))
(br 108
(br 160
(k 7 15 0x35cc595936b9a87c129ea1ae6b92cea1b44515a3915b55518a1acc340c81a6f2e3450345cfe0a52c5964dcfd1b40ca2a2f394988bb2c61c6c689529b67de4638c7959574fe064ae2e26d3140da33322e55e063452b40e373d)
(br 156 (k 8 15 0x5c51721c58aa2bd3448b8b22e4b715e66ac5a22dca31257a752f217a54ac466b46cb85286a88d14d8d4989a2a8914551224c5659f82ae9575162a911459818a98b854dc57b2c70a15a9b24c1f4734d926c732c54abcb7688344ca24a2c471556d2871b2a4b75ea941373f54a2e24ccb26da228d7ab514b4dd23a19712c491b455216a4db44b13056f4508dab6ce4d8b8b0271162b9b28596cebfd2ccb68a66a8951d48b1d0d51bc8cb0d131d516a6cea1a674ba795953da92cb71304d15e6db35) (br 152 (k 7 13 0xbd97aae9599f5150c5eccf4db1614a61a4ccf659594bd9395cfca1b0e609165ad43a8951c69579e8646eb6f6ad8d2873d64e7f4b2cab8a7a5cea24f551aa867d45a16356fa5965a18a8a8797287795bebf1b18e5e89b6889ed2d574be070f27eb2a86bcaa32d14b1ecaba6e0631cd795a2e26cb51376540da333) (br 180 (k 6 11 0x4ccc56356e67dc4c8a445b992c12c414ac333cc919eb93044c982b1818b92dcc1638649c4812c55351) (br 184 (k 7 14 0x13529e3b8b15c8b15193550d9f3363456cf579055aa98a1736565535314d299a4b66aaa98a71ce89eaf45b94a689771226acaadaaa98ba51a2cd2f244cb4a1aab454c84d952512045e9c50a50c6bcad23286479af3d2065e8cd3893355ba8b72f4b12e58351) (br 188 (k 6 9 0x67575135557624cac5912eac48ba4cb44548b11964daa66a4d5991645497252b06816389aa6c8b40ccb6897b51) (br 192 (k 5 10 0x26e95aab335bc629633d22591286b3b44bd9a257d559592b54d753467a9197359d3d5566b51) (br 196 (k 6 10 0x816393f5ed2b5e8bd4f6064b452e7e95cf5522f4995553d9ad4462d434f6a2d10b72bcb52f6a2c1) (k 8 15 0x16a2aaaa5cec45cf82d4972146bd17b0310f165436573a316daa9388bd2a467552512aa91123b2adaca9674aeaa814289ae7438e54897649598f6d5f53231d030b25c92b3892b4bf524bedabd25697a46a927e63a0695cf4b3cd6eb510e244972234b99989aa563991681af6a2c10b5a889316a9b99897a1e546679d196ca52959a295150d6d9a84bea367d4965c2a7ad10c15e933408b5515a296865502c7102d6c0c4be7e4cef64be06b3863acea395af44fccb40e86b3b46a391)))))))))
(br 98 (k 6 11 0x4cd171524097ab4842d4572136b913695aa65a5a8a92d52d35563313342bd912e53653d66658a8a6ccb20665cae62c1) (k 8 15 0x2daafa6aa8d2c5987d2bd51a5b445c5a28ba7f311392256a54489609529b1a31b0a5336a21523c8cb5ad45a245c17b619ad4582648b5565556958d5a5391525e8ba196b54c9352d5829cd442d52d27f39a8d966215244b04b9325395b55509330ca357966297174fe5a5dd8f45d3f81aaf3315168a5a64a6379a0ac445e7216a994e6a252d590d5695659c8daa296a66ac5a20b19caa26b11c594486ace4cd5c9933d04caa559a8961b49652d4d59c82be772de3695acc46cb59ca5ac30a9968a8cb6729b5057220695a8c731ed1b22e45d5e43946cb2629ca2e63a6d92294d513d545237515148e34545223d1242669b40e725e9965509b32e724e6626112a489aa6d126598b34ae0654596a916626ccb46e72a0d140be93a58b717e369595121d9646c8359ad5a2cf)))))))))
(br 108
(br 136
(br 100
(br 101 (k 6 10 0x464a54c495a2e12b85908a2cfc896da0640eaac52622626bcad1748453a2e9b912db62cf48c83daa48736d8b1d0a928c4c536b5afada2a53a14e486de35d7cc1468a2cfd8b0d) (br 98 (br 109 (k 6 10 0x4dc971379ea5a8eaa42f89ecfd2d434da21c4a9529b164f608d8ca567d2449b4ba9c3d92e47b0c0f6a9264bba9e7e98912bb) (k 7 15 0xa330cbb3548d8afa5f3d2d2a8c7498a332d9facea9aa444b52112a51f67ace844aaaa2a955bb68969659154c8454977171459fab698896cc47b25d530d1522969fcc52f4ad214a61a6aaaa4c63b030bb485522d4973549d2a62e4fd2186a066d14a4745f1b48922e53a957643606bd)) (k 4 5 0x10d3344a99a52a8c86a32c3)))
(br 140
(br 101 (k 5 8 0x2d45ab6c344c15a92a4d4b566ac4669e44ad1d5556acf) (br 107 (k 5 11 0xbb30c12f9faecc35a962608c320d2ebd22e5e96ec517acd) (br 104 (k 5 10 0x4c66aa2af4a289ea8ab29f4a5a829eacb315a84db3c8b2f53b1d11d5ba365eb144997a6d92ecd) (k 8 15 0x263354f4519515ec746195e5d9466dad4235524a9624c56551b54679464bb344ed5b28cbb5e89331cb7274a36a85ecfd174ad860c723cc39faa4976d854b0cb52dc4ba8e062d636c5040a35aa4a84b51db3a6edb30d6a31c4ba06b730c5a9824b572db62a6c1f5b65e83ea0c6da35aa6689ca62db26c5ac0e3a16a66b6d033392211254a34b531d762d266a35414b53d17429edb2567e8196e7b17d31043a773f4c5b6b53042f4834ac916da5d8aa7))))
(br 90
(k 8 15 0x1355142ecfa4494b3d23a9f99ea5c342566b311465d93315240aecaf6a84b6ceab90e9ba6cbb6d88325caa9769ea5b2917717618c321cbb294af25c4baa59eb911298a1a8e9762eca3155238fa44a1a98b6ca533d72a709aae606408b92ed5244a6226b3d475414b4a96181ee7e619824ba55315889894abb25c54a6ec35e82ec7b46e7e895dd5b4c44c576ad8f70d5bb5c2cebcc74cd5150dc49595856557545336f652d319a90d4d6d2262b389b32e6f1d58cbbaf9ae1354f63aa2cc4d7a0b4430643c752b4d840cad1d539174dc53262a75d86ba3b031364752626d76d1176815b95512d959ae206aa8ea6496ca495c5d86c5)
(br 173 (k 0 0 0x0) (br 75 (br 160 (k 5 8 0x4b489344529264749155536619b6c518a68972cd) (br 107 (k 3 3 0xa32c4458f6c3) (br 104 (k 3 6 0x1366da6b0d31531) (k 7 15 0x2c441a94258762d8f6c322d0309b922b72a4a52be969d84ad3b96af4b751a060a72b1ed866db149688f5291a42a1a31c4b66635adc4ad4b4a666b78fec325adb62a6c4d9461069b24c959224b63adb2f58aa7)))) (br 180 (k 4 7 0x13f4ac993553536c6da566b9970d) (br 96 (k 4 9 0x4a98e6db150d35c3154a619aa8696e5793ab9) (k 7 15 0x5e64254d7c878eae44a82eebe9da5656176958b8bba2ebb4752b63b1409b9ba7abb4ad1d35c9dacb55075c18d79da2fc12caa0ecd8a32d522e4cb052cac994aa2e6d97ac517b0daf82ecd7bc94f65e72a0b0a2f4d7334a5b0ae426d768e9ae2f290ae6aac54366b3f))))))))
(br 134
(br 100
(br 107 (k 6 10 0x31e562d894a9d6f4ce963da8c2b5155b92e11ab72b54625d528b0a36293a459822d49d5b8a322c9754b0c2b58a4c4538ee379866d48d52cb) (br 98 (k 7 12 0x15926c5a57d5965a8ab22a125e56e928aad38128aa5adabda868191556c87c8e937114999a1e9694f8aa472930a959156949d514accb5325cc4fecb3d2972b1524aa6eea26cdb32d5a27e96a5e87aa49536dab311494f51d4c4f24dd0f339234dd4b5789eacb31968afa465668aaddd67f21) (br 101 (k 7 12 0x252a760cbb0ee43b3c595794a5152528eb051a5bd154bd6545d2a4edb4608a79896b6786d1ec95a7a9ba92cf4a4c146d7c5a93a1a4875688128515244c1469315bccf4dd0c4680d59e8da293a989293a88f5a87b26290942cf48c50e252aa9) (k 8 15 0x46952a7087d0c8ea52a9dec54d7e622beb7a66752d49529d2e3546923461484a18a8908753e8c2690fa6391450a35294759e2343b98e8a9a5829b022cc68192b5f2a5361533551d75e6250a6c6ba1a0c4594229cc725c5f2bf3f4558933d361a48726c9fac77b22c9593645e2552247612f691916a5cc4a1a1a8c538a9c3d7355494cdc53d5934aa6b591a6ad7c979374ad33afe253626c8d0ea4adf52d1594d94f371364be6c564d2a99aa46d7c98a0e86db))))
(br 135
(br 106 (k 4 6 0x2dcbb1355d9b6ad0bb56942a706730662c5) (br 94 (k 6 13 0x262add2d2b0792354e4792e8b18a2dc3c91a96b155a4a88d538a72556a48c8933d52bb09691aa91169d6b94e22d2d58cc156a4c263355698a5cb6c4b93a6295227572c3) (br 142 (k 6 11 0xb926ccb246c509b4b83292ead314b5988bb9188d25cb560adc2b43ab45394db161833748d962a4c75db3c276626796a26cc34b8cf56976db) (br 148 (k 7 14 0x15a8b07597aca16a69198d9b0497468ada6653a349d3da6c629ae3da4c18a6bc8cc146a5e3daec1069d2d4975c91e1824ba34b54d942669234558a65b0c32d6a136b51829d5c97656b6c9aa7a5ed672b36b9bac6afab62d4a7554ad5266630e46cf) (k 7 15 0x29cad1aeb5254a1d55150b74c8cb336bbaa6b7af82355360b6d23c1899d7d83619494e45d9b695d4c999ec98a677710265b0d9f3534268932b094b5266254c5bcbc5cb0eb25652140868954b9135508ad35ec268d652146e5422d832ed2b18c4392edb30c4d8b5429a2539962e9322928d5699acf9ae2418ab736c62b0d3234460ac26892333ea33546df4172c31a45b976759adc45ba2a988ad679b765)))))
(br 145
(br 101 (k 3 4 0x994a4aa9aec319f1d) (br 97 (k 5 8 0xa92d4a32745da3ac518a9511a629aa4ca84468839f8de90a2a23a5ea52bb56d6a26e7f24d2ed7) (br 93 (br 80 (k 3 3 0x33c5ba6529) (k 6 15 0x9913d4b6b2adaa28aa42b2a3496ca446c74a8a6a35c6ba9c48b14d146a3a4b65ebd1328ea5229c953457ab51354196a53972d509aa0d5a4a972cf)) (k 7 13 0x485174b45555953e4233ea2a28b0af4cf3552f9fcac1dcd63f97261da7539aa29d6f4b0a4af56108d5ecb4bfc845b35696931268e9aa4c9ec5e9025090e24248af51a5b9320975e9465799a6093237ab4d5285268b))))
(br 150 (k 7 15 0x1af6164467c84b6abf315449fad28a8ad3367299867ab4cb206c24e582272b0b3cc1a8cd4454c19a8cb40dc48b869206c2a8d946d8c336d718a861b5cc52ecad6086dab4bb32d9f2912e0fa348e220d85213046dcc55a24cdb2ed4e15a97629722ed6abd2424098233d153044d926459b6ad508a1538a148460a42b946856a858ad5) (br 80 (k 5 10 0x12f30cb7264d52a24bc8a99e8d94931456ca4553f9a8499166dab4c129cc56acdc4a56a4ddab4b) (br 165 (k 6 15 0x2dc6b95e3456e9322ca326c4c66a5458d0d24ccf63a56d3130652068c7662bb28d7ab513745c12d524b9462d8f65db5c5ea556a4d88ea5290ad58a22e9365b0c4e53398ac290982d5) (k 7 14 0x17a5ba8c67b0c930a92dd26b59868b05cc7535679869b1355694e4d98619aa730d8adb0d7b08992f4d5475821aa9b2de424d6a24c4d72b48a98267a63291436798298c75351356d9766baf498982d59b959585314d4bd356e62ab354c461aab292ab1d262b0b56d247563544d727eb5cac47557354bd90ac29a921586524d4bda8d56beb5)))))))
(br 142
(br 140 (br 101 (k 6 11 0xb19f9126095a629b68d08bd0c59554ad46b3c3459e345262a503618af29d1721db6b510a33cbb5a95a48d8ac9) (br 104 (k 7 12 0x27aa89654f6734b2ea29d6a62aec3a9768b13f5aa624e98a608569d56567a6c98862d754128662d3d492933d9f89fad565316a2db1436159e919579fd145a98a9f89d2f4c5989822622d8d63dd2d2b286db67c0c5e9b66094b50d9f0f) (br 107 (k 6 13 0x304c52b4a70f21dadd265ad2324cb7519291ad874b09d2dd26649463049728d868b2968b9ec819034b4c3baa5f2b0b5549625698e459233057abb) (br 86 (br 98 (k 4 9 0x16f3f2d296aba4b6ca94cc523504c1) (k 6 15 0x225231bc6525c356e234b56cbb42b2a53311315e898a0d831e5aa469445b9849899e9191a4bac44f4459a90a91504c1)) (k 7 15 0x30c8328c4c47536d359cb62c489acfd0f42af451b346dad45496248d46d5282919311b6a1aaf3f43d0a124afc49234c5aa60b145b9626a8d52a4bb5a898a14d53058a9b1395e96a20d0f6a96b5a5234c498974d53058aa7))))) (br 104 (k 6 12 0x711fcb7314bc98a9b19e5e8cf26da798a5233d29a0ae61629b17741afad42dcc129452b14b54d9162f4c52d57626cbb6d9970f176b599723) (k 7 15 0x12316f0f25cb505295ebd4d5768da0646d8e1aa60a95b6c51554f53123d4387a5a31cdb629aa30694b6cc55aa6c2ee1e4ba465a8db40cc72f58aa70bb36e1e4ba465a84d90f4b94edb08d20e5a91b1c64c0d8aad061c3d2d17a46b256b458f627abd22cc75da36d70a0a6eb515a9ea62a198ac92af0f6d837c3d413260621e91a358ecb)))
(br 144
(br 138 (br 107 (k 5 8 0x4ed231765e916b71c43056a87a8335162409926193b5ec645047b529866497ac5) (k 8 15 0x1466dd557f2ec53c3c6a96a43eba43cd52d55a1ab415f67a9b21e91942b70589428da09021428d4f4cd2b4beac30f6a95543d7b190956151ab0a7a5e99a5853d4c55a466733514a5e8bd17b1928446ad5235685ec64a12d57629451559c4aaa4cdb59d1b73d0db4d96e5195ead11abd6489aa82295aa4d52930d413573279136618c76d99c56b061ec50a19b959878a1a096d11a36d55314f592918c936d594a50331d8a15aa1504b52770f4e66a4ec4c55b652c2aecd4aaaaec98cb2c142ad2d5230ccab4af5897b19bf919d482934156a852309aa7ead5897b19c689ac8cb2a6b19506721b66599c2dd4a4aa2c589e4c12f61ed1)) (k 8 13 0x2b4ad98256d055d18923765505933d0d72e4c5654c96246baaa4a98b719eaf467ae25e992cd155469729e88ba1ecb668594c53d284cd689ae11ab55695543cd11828db5d7a2b4cd206595b6ae97266a34c30bb43d1a812f58b3516ab2afab89ae5c99a628b9262c4a7ec55e8c12c33f33d659acb43068ab2a6ac093f48d0f9e8da5e931969715045ecd57517b652629f9832d27291cf57233d230fa36a6291b155ad5))
(br 148
(br 138 (br 104 (k 6 13 0x2467d5b44d858a6cdb4b826d168dac4a1a33414bd4226433e3287a466941ab459d033ea6a2bcc1ae88dadccf56ad45b94e489024c94ac526a36d8a2c6322d50f5bb3420cbb8ca468796abd) (k 7 15 0x3349b294ad0b5325368c95a2cb14cb0a5335726584da958ac7185575495c996771728c90362a0440cb914381b2d5a32cb966a2c9ba1e1624c99ead294c563cd429e322ecc95691943cc31064ba8d72464814c58abd1765e94a5052f5685890e3a97aad1365288f0f4e4832d57218a5296b0f32596db)) (k 6 13 0xdb5245e99b032c69d94f878cd165819a28b986c52f466d0e973513d2f66a4c4c16299b1b2b69899e4f4cf2f4cd8dd1463a2e6d8bd315822f59f2d))
(br 150
(br 138 (k 7 15 0xa12b5191365298617657d849758ae4afa76d73146194a29d622ec8324cc930dae35498a958a286b14650f65b1c8c99615acb9a9ae9f9dc14a61aed3b9a9aa292bc94335464a4c3c9930cc9658a5324b76ba2c0c721d2abb46d3b9a8c73258a45a042b5928791a3fa869aa3257d0f149a08b3a876158cd49ac65724b8c11ab313234162b6c36cc3b0a624ec4be322b56e9aaecc36b86aab3312058abd) (k 7 13 0x65a629eaaa556e215d98ad267ac6caad0db4bd17595965cad4c518625d46305ae2cb315458abd162b0982a299a5c8cd2e55a5e8b130cbd15a20972c16b86d972c12f58a33d69b2cd431d1798931609716448933cc12fb312636527e9da2ea4cf572d5))
(br 138 (br 104 (k 8 15 0x2929ccd44d858a5ead3366a9cafaa10a516ea198850ab4cd9ad949cad49aa92526ca529972319e1424bab436d5f5255a2ecd44b8eacd2d442df5624c54512f392d40aeb733c97a86b1ac55b35b29031916a16e9309b4b88b48c973c94324d42b119b50e1e9194558542991ae24ccb5088336ccb87a46a5568ad07925c2aa855ab12d48107f2dd5aa514ac53685d466fa2b4850a1569766bac4c51aeb51ae48cb558cd7a18b526d26a59e88c9629336c8cb2d9b4104ba4c53b6cbb2ca9c88a838c96a16abb36e1e4656152646bd) (br 101 (k 7 10 0x66a85372d46193748d9e9dc3c1dd6261c644d52f8799233cc98cc0c8184c9873587858c0e3264a2c56898a6cc550d924ed6516ab11d497b2632282aaa5f3755c9bcee1edb14331646182b11be1e6d843e7643ac632c7) (br 107 (k 6 11 0x1425aaec9728c8db0c2b56e28d624dd3346d4a234ad33593031461772328d4a6191964b1c45856a3483254b1294b55d897a6b0f2772317719498972948cad586bd) (br 98 (k 6 13 0x1730fa090f989aa4bd3126cad6484693240d05355a89dd04c1324813563213656b26b2db0d532632988c9acc0c6a9314d5493061e234d58ca46c72666aa6a24632464c943e6228cdb2e240c8eb2bd) (k 7 15 0x46aec8d9375db3ca528cc31318c91925cb52b47d4f672b18b733cc387867d06aa14e51cee6f03131a0941aa8a0aca8d13153936d520446ac63210e9b33cc387b6c66852dd48b3061e918a12c4ad3343ea0632c7053b6c970f2a330c9aa0e32276a3918db30e1ebd))))) (br 106 (k 7 12 0x509933119da0a6a4c67b3f40d0f13ac119a3372ace9555e93b4bcbd11a5697b35c6935584cd2f70a4fd574e50fbe8ad336ea2b59d614bd3357d18291dd7062f54b55d03b289fb6cbd1774b45d5740d3943e7ab9) (br 154 (k 8 15 0x16d5899e6d274588e260a353d0db4693a9eae433caf1d5b65b946162488ea61cfd96cd0169654346a7a25d232dd9a12641ad49b4eb4458a465a986d71235896e6788d4bcb71ae695aab43b90627697a4cbbb7923b29314fd239e9312c446d0f98b6cc327aa35c92f4e51b43c6ba62bb68af45699a5b863a7b3f4ad0f1b4a345d030d15067e26cb52e58229d2edb469862344d1749d30d024fda156cd148c97cc57ac5) (k 6 12 0x4aabb4513a5495a4fd179eaaac914146aca3eaba811174ed2f293650e258eb44c6ca595639527f8927e81a369cdc4c99eaf4ada7a67ae235cd15e992cd))))))))))
(br 106
(br 136
(br 103
(br 90 (k 5 8 0x4743da0d265db4486a9ca30a12e6322866a26eafcacbb47552b3) (k 6 15 0x9ca74cd1525ed7223b395a5a27910d3353d0c529cb3aca9f2d1665bacf5f18e53a2e68d2c2e65a484cd9ea6b3725ab2c66561e52130460ae6aa30c37b0e96a6e41acc9e8b32f66a86a82d19c922a1))
(br 98 (br 96 (k 4 8 0x2c6aa8eb4546d1b191125c89b36d4333) (k 8 15 0x2ca999125289d5956d4f6622751d2a93d56ca53092f4c4da0dab2df58d2351d4f522c904c5374529681c351d2bf3d64aa426698b2459cf68b3727a494a0c3486ccc7d14b3d4759227e2bf3f2bd933d9b967210959aea92e6622f9124c489b494a152a5155b29873f12a44936429533127e2bea9436633d64852b2559204892cc10b3f294dab946cb41924091250a74bd15b9fa3698cf49e97a8eaa4adad298dbd65a28b34c54b0db52e7e59cf65b19)) (br 153 (br 100 (k 4 8 0xb72d29ca4227b31a2a0626ca96db44d7) (k 7 15 0x68cdd3d4950d4d45065648d7cd72e48692b476624f66e5ed35598a09a29aaecb16b88e9ae5d9135f5ed355cad424cbb5a97225663ad54e9bd2c6b8d79285856652a84c1b6858acd3f9e95f2cc959aea1988bb26ca72861a2a49b035e7f5f295773049b5da34a12dc9fac3352c5732d)) (br 158 (br 78 (k 5 7 0x10646c649ca56a12d4b123264a8a262a5c65379cabad1) (k 7 15 0xd1294911426b8d19894aa716a51a7646576272b5246622ed4ab91524649b2a4615a8a9465373c937688b54c51b50acc4b479344a1598c9246626b1365495f988be1435f598d136d710b528e7ea78c8b3b69d411b2d236b51e4d1285662d4a7244d12854a4b4a1989fc8cada464b3a28b932459a9e5a2d6ba891391e5a21375db456a35d4248a4c52d6a9b9928c86892abb24dae465722628da8566b1)) (k 5 8 0x6549fc5d3b5555f52c22f3f46d663054e2aa92a357319090c35a2c9)))))
(br 140
(br 104
(br 80 (k 6 13 0x8787729cb731cd60d74ea04992144e9fe762745d1f4f65353b57e36b314d162bd265668b05f21c7d4c6724f9ae46c6b22d5a9326e2bc8719cb731cb5569061ac934f9929b) (k 7 15 0x55d031262cca72ec67c0caf4e857a75036289f07b5997657a750a27c87a757a26d7209a5ea145ea06b4a7532830775999e1dd5e2c48b2ed3e0fa36aec9f15e40cfead4d87d1a5261b4375a50f1fcab8da3fa1e7d4e9e40fa98ce48dab4bb49843b6cbb4f83dacc93126bb4e8a0afead126aba76bb283394dad44293a1b49d5d84d932af215496d89d35cc72de06c9))
(br 107
(k 7 14 0x419864596a9f23cbb0da409065a976a312d5993e5ea9c9da363d9166283f8ee22d1ab32ecb74993a5a94ec11664fa062f47f29c874583f94eb31ec8b15b030c53066a48d8e939d903b5829e76a6accc38da841664393e479473b5ad1b2ecf20569340ca31ed6b46d425aac421e35ceca75ad4648586c9)
(br 89
(br 88
(k 5 11 0x45896309392f53ab19213a90a4861e4fa842ec8e0bd9bab49f2b8ad43c4ca7d573b96e79)
(br 96 (k 5 8 0x31e46c3a6e48ceb3917a18f3b4de422bf3b9a93b6dc3c2b94ebb) (br 92 (k 6 9 0x161504a115737a6a4dce426d3b9baae5b87f2d54e9f08b5b94e4ee6a6dc3c2be8290902988814c52143cb5538ae526aebb) (br 68 (k 4 8 0x2344c90620c96264bd568ea4fa1ea1) (br 64 (k 5 11 0xc2832d4790cf4ec992f672484ea1e4b55690a2433b56c8b8793ea1) (br 60 (k 4 6 0x56a845e99e4c9dcb0a6a508ee5710ab7) (br 56 (k 4 6 0x832d45b98e1d6c64f92d22e1ea1) (br 80 (k 6 15 0xbd2765ea9a2f74210a822d5333904eaf541264cf9ca0c909d45e93224c99568994189d3adc48517a4ca7c4c8eb6313b58c8b9aa430f) (k 4 5 0x614534834116b3121f21)))))))))
(k 8 15 0x36c992c4c10c513b9b90edb4f96e67820d32db2d4b125a57a7d76292992f587207572d4b761840cd63fade43a2d7b2df3b2ed46b90a6ce6cecea86989066489895e9f2057610a5193ac913ebb6298e9b0a33f8ea30d7a6784d9864997a9f43cc962a8450962609922ec9f1769c90652592db2f572a70ca468f22f5425890336d9225a57a92db262678a333cbb578bb30c9b36cd3212929c962b0a82908cf9ac0c4189228cf246af572ad))))
(br 142
(k 7 13 0x1414cc33e42b50b95acc429cbb33d6ad13042be62c84d19ec8ca49768198ac9135988c5909820db3ca62bd68931089a097248e72d12645cc8428339688351f572c11a2b15a8a0a722f61ea4b442ed6b68c8c22d8b91a1f214194357c2bd3681b44689c4b735c6d9a281b159315)
(br 144 (br 138 (k 8 12 0x2cd712b53515a6bb141ad352f53b9b95b41adc525595693722daf5f18a4c845ab49db5c9ace5426353946c8c9c95a918d15babe4fd762ddaeb528a98a762e4ad3444eebea1176832d56e0abceebeb9142c1468d14c435e7a68a633b66ccc982bb36e6a19c4d73279142c162c3c5d9625390d16aad4f57215a218d69b13650a8ca72ed6e2bebd90d53a6cc62e4a115e50a9cbb46829a9b2b4c3409a2af11a988db9ea142453651a849bc0d8ac9) (k 8 15 0x16649e24db26c2e65a5e8b9326caa4d7c5086ba825ea9d6b5a8b529d4ba69933316656a1e5489b98eb320ca39593748d0fbd895a7e96acc9328d6e183550a1afb12569072d4db3c324a6a6217b5bac94b895485e95ed1304c95baec54a924c972595715255917f55d4dad8ad5c6ca9ed049fa6260d2c98a92aca7b371872350896ae4d125656a851a0f233a5b3d153658793d2a45c4535d9464dabc519b6a125a9bc0d92c5)) (br 146 (br 138 (k 7 15 0xa126e1ac2ae5495643a90336d8a2b53d6b830cbb869b681d04b15cb24a6ae691843d22a2da41ac552954529d36514c56d976c914264d245a96e91a1eb9a0b444f92d569ae35d6a4189b35cc516a60c34b49836d2d2ad362b496a60cb5925055950e1f310b54b420d16359770f13b9faa7235b8306870f14260cb56d48cfe10fa1ae56d3251a324b54b53739) (k 5 9 0x1394c572cf2829cb45653245061eaea0696b14a4a7333)) (br 150 (k 7 12 0x86a1f1512b86a8486ad4cf1b65d89ed04a114b71629430bb869b681b1486b5c818bb86a7a2069250962b98ab2450eca999422eccf50d6a11762aa4bb2d592284c9609374ec5c96eb52d2a4972a11ae87976c109b2ecc1868c5305b663b262b3113550d7250e7a1422c561505234ee8629f7952561504b19aae435e1a4d523a4a624d572c11435cada6bb262b39) (br 152 (k 7 15 0x64ccc5a8bb64cfc91a1f5d10f4ae6667a7e5a992c114d99a7a67ce46750d4dd5a525224ddae6097254e72172bb2b44d682d74e56a2b4d72e5391729cad5061124c9769c9b6d117a5aa76508ceb90bd22cc3508b632b061e2729b2d418e2455e5090a9d4f4449770d4d856a6d6ed109b10eb786973bea7ab935c4f4ad68a1a6db159315) (br 100 (k 7 13 0x17769334c1286af8ad31460ac657c353d3369dae749999031365d9b7499b8a6b450d2dc8d4f4869b6c515e81a77439785dc34c7346465050d48d2facc5499a925d868976b71728d0d12e65e4358950e828da6e2b39) (k 8 15 0x19ab9142c2b142854d2066d97b0f4dc5ea6b235c96256ada9ece457a06878cf26b15508bb33d1521e12b99a1ec5455425ad04919436160c34126bb33d6a91a1e81887b14a72eccf5758205acde669329c99a1e9bb3c87a96a1cf67226b3d2750d2b49929a50e6f3918948b2a4cd374bd355c9124d672b516ea198a50e7236d419ac3c1277f43cd7a1a6a2ee73238a90f40d39acb449999e918d72ee2a247159c89ed053b26f3527b1b4e45d91650c8da349)))))))))
(br 138
(br 70 (k 0 0 0x0) (br 172 (k 0 0 0x0) (br 100 (k 6 15 0xdb06dddcc7a0a727120629d463dadc21d96419b61429d196a72bcbb13aa519657ad45ae25361294dad6da16a56a6ebe50ca19225aa9f295b55f2f4e24c4a1a9f295058a0ea9b22c4dad4bb2f56ed1) (k 8 14 0x6797a18cb71328953c5bab652253512dcc590ae494a6a2ae57a5e8243d574ce5a22cc332e46186973287f1c4c550b04315356dad6459362aea68b7316832916e196a53349da0ce45298a2956f692d3735093708b50ab42af294d5519bd8cd7af85b87f26cb735d4b410a132c52b3e833528217666cdd87abb1e65ca4bd15a6bd7d6a48454606b2aae6589957ccf32e86c2d04b698a55e6e99965a7ca42ec994a54250d973526aa1a625ca722caa2d4e422d652bd8789aa862f58a5b8975b0b7499ec5b9264fa2c5b98a5eaeca196a50b2e46d1))))
(br 140
(br 156 (k 5 6 0x2f53a4756a2c54566cf4a69658ea7a2c4b7c757acf) (k 7 15 0x2349d629af45574bd3353d14567a7b1d17a13a6697b250bd5d8cdb8cd58a4d45a98aa2c7579678d715fbab02abab6b19aea6ab2b51af5d2be32eb2add167b3f13b9499e6049499f45628a2b02c59e89ea9abdd7467a7b455e89aa8aa094f9ea5f635c4d74ad9b1b))
(br 134
(br 100
(br 102 (k 5 10 0x1dcaf56ca4a71b651b3c6793a51986b70b71eca3679c467aa494a7ad7) (br 156 (k 6 10 0x43d431525ba8687a975b18d5e6eab192543d3a4dd0f6d91155caf2f577330b5494cf2953633cbb5488933ccba18b55bca4a196f3d) (br 144 (k 6 9 0x11a9b2dc5496f3d0a533d366dccc3aca44a4cf5a97a46a248896a6595e5eaec284912255e2a4af8884ddd499a6eaf81898cfcbd112af1e5761e5b6c5) (br 162 (k 6 12 0x5698b6553457ecaa6aa46d244b52069190399862aa49f66ecb41054d059f615642bca52ecc74d93d4684eccccf4f4a50874da06c55484da965d83e9129b235b7332635b4f56b11) (k 6 15 0x13152d0358559297291970f18a678fa528c529d6a314b55d9166d996252b5152cf2526db1606878539965dad52213645aa4cb43d3b6926287adab0ab23148d266b0ab2a6a7ab5276d381)))))
(br 104
(br 145
(k 6 12 0x67d94bd55c5b932678c15eaec8b17a5d99ecb2526298257b02ab8c6d6ca8d2d26458abaca5ed448b304af5d8cf182bb65c841325eaeea25351d294bd5658a1265dd459e2a2bb33e833f)
(br 135
(br 101 (k 5 9 0xbd2940aea52f51a5094f292ec2cc9b29e6eaf89b1fcb34de86cf) (k 7 15 0x815c5591524dd5b26c4eb3d6626d6e1ec9b2854a458b314ac56d840a145b5dd944d55950935475777309f4e8a16292936c9947576142c5348a536cb726cef5718a15f4bd534bdbd591f42b958760fe4f94eb30973113acf3057629c98aed162ee2352ecf12959b148722c22e6e43aedb6bd04bd4b4dd4eb794a664c859a6c8b4e9292958a2cc8b5e857d4141cad5350d9e18a9b22db703))
(br 90 (br 165 (k 6 13 0x29a9f49ccc49d449d242c515e88ca4253115cd36a513612733315295bc0c23526bd252a893e5eaec52976cb) (br 175 (k 5 9 0x15117b5ad2b8e97b334a5030cf5999632d5b4993615b334852b6d84cd8a53a6c5ed8b8ea4d6f41) (k 8 15 0xcf2ecc55e53d4a55117699a2ea88cb94e6c5459e62a529e9bc1b6939994e6299e55e52972a290a22ab8af235572f51199866a43572431194866ca4c52af3381cdc94a0633cc54f529a0e1cabaa29ea529c91155e664cd3d8193f605112535727a62c0e6f7d242aca065752154666189665122ec9b549733329acac8503a0dcc4cd0394866ca4cf88a6a19e7514367a242e6669d112d093a2071abb2666d99e90b14caa9b7914e5d99e65d446154a9aa073d09b2ed51486ae4e59681ca68369))) (br 165 (k 6 10 0x16e6ba4c2bd265b29d2b0fe539ec53a2c9b18a4991653996122c55d8a2982c52b56e13693136c5528bb32d7aa1) (br 175 (k 6 9 0xcf136305b6182db49ccc99d1445a56294a74dcfc499b70318266933ab850656b1ccea2a284ce832b58e7e27e2a559a0cae42a1) (br 80 (k 8 15 0x151484a294b3933420d9e6296b58d6199959b2939486539b2a6bbaae33ccd5467e818a54a6726f14a6695b36c9b4fd8a4ea5c669514f4cd485325453dac85bc455220751335219493d545594a4a5516729acdc95894d06728193990e1c2652960852b2a92d06422a252cde723159b7d28228b411825dd4479484cdc4866c448d2dd52acdcc5d95b67aa219a831266d936971b65ddce6633653952accacad132bb90856c959551606295334a6724ad634f494aea2a571336ca52a8b3314a4cc8456c0ca2ce66f69) (k 6 11 0x13329d663dcac4e899acd8a4e5032bd114d54edb1b65b8fe9b272445394db3c50c5390681b148d4d5b6931219494e8b)))))))
(br 136 (k 7 11 0xb92ccc324c8b36c2449f2a566658991064fd5395cdd8a2452bafa842d260a7f37629974b0c529d422e57f418ea1b6c52cc9f8c5b4a86569c9af2d0a12e54e1b681d6c3d9973f2cd8a36d5b4ac4d567394759eb5) (k 8 15 0x23acf09154a722f4cb5a8a0aa49181897294b333e5a19ec54d4b70c328ca5a4ccb4b682b0922a9878d716ab932c12665a5b415849154c3e46274c5196224c56192b678ba5eaa4a550ca429ccf4b852a525ea5d5231456a56a9968ca8ea52a3a5eaa56a25aa98782b5514ae5a339167f14aa497215aa59492b4cb142d4c59497aa950c844e9265399e2cd8a5245496f291665e9b75b1b65999690b14cf878cf186972f4ca4a4498f6459869733e464d4c518a65a949907f2a65267af542c1))))
(br 100 (k 7 14 0x2dd5f2361f56d296424e84ea9c45d3729d4b99a365053790aec5ba366dc0cb48c257d375c67ab6a9a13d9fad4bb2151b46818ad4494ea6e8ac516a5e93a589764e5459995f33d4d1b65d96b213262facea92758b1d0d727a948d799d16be33ca689a46b14b52f6425146294a6ba62b51456294ab6a76d325) (br 155 (k 7 12 0x8335d266dccd29266aba969fb024acd72ee429ccf458c5eaecd760c4ba342c512b495298ad58a678312c55d9973f33e7b450bb90a8b350b512f2155d639ea964f68a9c8975e59e5f4499b7411366d8c5908a995ad4651315a9e45da0c6b8c55aa36671d) (br 90 (k 7 15 0x26b3326b3d11d4f552bc912c513d59e3a24ccb66895a9aa9aca9ea84bbde432e53671768ea8b319a8b1a3a9323a9b2ed8b4b282bd825d3e5899ea91257914d90a258a9a8bb33d737306597662b5298d2e6a4a59a33d4540e4b690a5cd5259585b9b667967352f5255d93159c4c4b399d063a2cdaf5f) (k 4 10 0x548b4d348da2a6a9eb149d4e45498acd)))))))))))))))
  · exact (br 114
(k 0 0 0x0)
(br 113
(br 94 (br 138 (k 7 11 0x23286973594dc434c92e6d221c9f50e66a2cbc47537bdb1a9792550d3799a8a95145474a568aa251622649733d1254f5193c912609732127a154b32ad6b9ba762ac4b5ad3ba189ea72552c8bbb9916a1) (br 134 (k 5 9 0x9992b51304bdab64f52f52e668cacf45152294a92cd832d24a5552dc4a6339) (br 142 (k 5 13 0x5447f40c99a0745047aad4b2ee663fb1aa2ad3392632d0b64596647976c10bb9e97238a6321) (br 146 (br 144 (k 4 6 0x12b612441f5265d92ab125e6f) (k 6 15 0x445610ee39af612c1b43ab60be859f4b63587d5597259976b115b1ae0699a735925a81a669527f2f)) (k 7 14 0x8c989585399ed942cb2d4fe322eb2d88a144f6229185dcf62ea522e8581e4aa3eb525c922b2cf64297a545857544517909319cab2215750feb4c45214e4c196d544f6ca4e4c1aa90a4ad3420e325b53798a924aa86a79114a51748c2ab214a6b70b5253110b41a931934490a5e4ca567b45))))) (k 7 14 0x24a14162d1a2c0c9311d649035496e599765c825d364aa5f256091d48d2942e6aa512f53d72206954bd822ec8b262c92945c94ac18ecb48925e409563c8d6254735b97610a50aac752044592e872344ce7a22e5e4a946a516e5da757228d5b1463c92d47450cf52a2853aab0f63593a8591ab7648a13244aa5ea560c5445d3a4bc9545d4a598c1202989832d16c4b93651982771825ba168bc4592445a30d))
(br 112
(br 130 (k 5 13 0x12d9fa629f5ac04c15249fa128cac4bb3450d1515da5b21) (k 8 15 0x4449fa668792b0117658945305218c8baa9b2185a6e878a890b9096b3d888b12ec4aa24c184af45153d5e96a9a8a921694a7aad0895ea94b59089ea42bd888bd485358484f8f68ccfe032d2165a9462ec4f8ee9e97a5a97f99a1e97c2e42484b58c85da52c14d42c57a971ee122364acfd3180c941472d09f2357a56852c854b6094693998bd2b4a521e99a747f26693948999269d2349b126ad14159642979294b49fccd0f4385ec8485244c1274f2a55d8b92dc958094b55d531964f8bd176931a6972113d3452654d7b2e5765693a278ee304ad4fcce170d))
(br 110
(br 128
(br 134 (k 4 6 0x10f4b455ab666ccc609125a9874b2670b) (br 139 (br 97 (k 4 5 0x2844cd427716e932668da0b11) (k 7 15 0x22250c6c7b0f73b077206221bc179de7650a6c4ecaea38d63d8de4db2c276afae6cb9dc40c44860d8fe35a1c32ea650e7ea29399d9374e6968489ea6a9bcee2a4f4952fe668b39eced4b99a7c26c9d96c6b1ed4b2728aa1ecb58a4c26a42aa4a1a7d9650d3327d6632d11111219333b4cd6aab0516764358d6b57d53b785b498476a71b3f83b9265b0ee41c6cab998d6b7)) (br 89 (br 169 (k 5 9 0x7558c6c58a9a88cb5050cb58c750925b0f23a82a129f) (k 7 15 0x2bcfd0f22a94a3a87ccd5b20a3a9564c93f5bc6cad91b4648d95c61a4cec2b73f50e368791b4b6778f0a4c55294750f99ab6524955d50520a998de1499a128793b534cd277058da3a4ed1b8cdec5494225c9509560d25622c532559334ed3f712769f91b4ee322b73b43cef6722a94a0a84a1ea18659054a692b12643bade368cd74455314b5294450f9d99b2ad3b99ab735)) (k 7 14 0x9c8d31542c4ca9234c744ee7e9c89dab699cd62a277194c60a2773f948998474c67f3b2676b2675b888a1ad73f4ce3a0b1a5a769992b2d8592d4cd490cb22e7e99a931d4150ba9a129f0c194aca8e88eac52a474c14288eac58a43d1d9a91d46ea626b4b50c5bc57a18b5a5a671d13b5b8cb58c6e7ea9))))
(br 140
(br 133 (k 7 14 0x2c427a962225c98c4f978a5a76ab9dc4f9e893132b7122abb3af45ea768b0b15265a9da2a9f17a97a36a5a8a96a2a459152453f3509da64a95a9966095a1e44255d2d54548aa288cf5675e8791264e9ad861cc9da5c7f13e872aea3b2cc3316cba4d630307596a230d) (br 138 (k 6 14 0x9f2dcbd2465244d92f3b32d664fe6a13e7f21cc325c9320aaca7e9b818932cccb21c6b46cab0fe975eac45e916136b181a250d21a8197ab920b09) (br 98 (k 7 13 0x439364bcfd0f46c94cd41ed3b49996414549e53f4dc0c5150f4b52624c813d8fe43c5c32c24d974b9fac612d516525cd67a3cfe769181ced6cba7e4dac45899aa981a129f2e426d6a5c8c68693a5193ec30571a51d4bc8723a97549515152d30d622c49116c96ced3ebd) (br 148 (k 5 9 0x49d0d4b24ab696a9aceca19435aa6a13b359dcb42d62bd0d3b9fd149aa923f9125ec6c9dac70f) (br 88 (br 168 (k 6 9 0x17a49ae6aba222f5459dcfc3349d17a40a460a46d3f92a8b03066acc9d07aa2af60a13e549f4bd2764b49) (k 7 15 0xae957a5a5a8dd1c28f059cb1a3aaea51d6a7920aa29055168f6b11b10f67a3cfc4fe2ea7a1e51e862a63691e5c2ad4b46e7e46f2e414b51fed62d5053c89ace5452770327f4b50d1ba3e0c41482a3b475159716b6b819055162e28f25515759f93f5666b792065ea2e2231b514b3d1e7e50f86cb94945d03b593917ab55d4f36f18b5268e48d1bcb84b98703526d61529ccf56729687c5c8da9687d24f365)) (k 3 5 0x5766aa0a6475))))))
(br 132
(k 7 13 0x9e8caa2a63172a50d2cc48d7a50d3758d238b8a126ccb334c12ccb981a1b1554c5198612624c8f6192ea112eb908924505658b69f5eb14111aecbd4b5e88da2a96d267a17b1b48ea6aa85767a5265ebd9291b4b523496070b)
(br 136
(br 134 (k 2 3 0x1034a50b) (br 146 (k 6 12 0x3c9733f09b62a1e9ea2f034b44b4b99ecec9dc5529276558ab5ea6a12d4d956b11fd673317a9689f25e070b) (br 155 (k 5 9 0x1172f487b145997a26e2ea9ccc27e6a59aa64562e96cec22ab15649dcf4c58b8cb4ee5a2c66303) (br 164 (k 6 12 0x5e98a429825cb53150b13062a4293252d7460899214a36294a9b2453919a13f334d51d8a8b1456733d) (k 7 15 0x12d4e49fa365ccb99dc544ee7e81a2e5c97ac52772911717ab0ab6accfd5358947332a6aca6a97c2c51d390ef1b4cc8dcfc9cd4d7a45a6a5ad6757d4709cac5375317b3b2669da7c8b8b82c56a42aba48aa22959a992628e9e42d65a89163391574bae60605093e3fb35158b915596b2334a596ac5673d)))))
(br 130 (k 6 13 0x1254753f0550f67a4a93b395141b6069a98913f56d0c1e55b75a489fd0d3b9cc548ba4a09f2f672b4c96a2a09391fd458a88b9333162b0489434a4949292b318262af64a9e9128693329) (br 134 (k 6 14 0x3b97a2b655b349b4bc4cec22ea9a96a734b2b266a1e96c8ca4a670b54ca4274775ccc49103ba74969969f9491a8e894adc9b498956190b4a57ac1) (br 138 (br 96 (k 7 13 0x1675c4cd474ba973410b1c1ace5cca52f23a292b10c232a54b216baca7eb13481fd7b59474f2256f213f45ee2b2ac55923699c76722875994a5e5ccc41d56612eb327d6216ab1818568ea35d644fa62b14bd7b25) (br 148 (k 6 12 0x17acfac4cd4bc126ad6756158946586b297cc497a244d49f4e5624de2e4c692a10a4996b35884f926b15ea2e11b492ac58ab297af49f22c91c5d4325) (k 7 15 0x40d490aabd4d42f53516954449b58429fd655508727497819174fa7e598935e9e413f653c8615a479568adceb122b59d249172ccbd92d245992a5ea7e5951da4ce44b96e4395651ae5620f224aa240e722f48717ab2a8317b49725954156692525612e53f9aac54331))) (k 7 14 0x24a5298a28e62a1665987032f56a254a52d6a2564b9525512eaa996ac44b5251594aa4a5a89b5198a6e236a5cc66616956562a5a5f314dd8a29e2995b3185b04a394b2935198a6e4d666695659e973390bd4b636a5a664cd4b3592d3a8fe4fd392652d2f4c14cd2628b3f46d2da4a1729))))))))
(br 128
(br 98
(br 97 (k 5 9 0x25a49942a4a549f14b26d1b18d2ea912d4466685a1f0d0a1a6d1b988be3d89b51d1b1ee2b17) (br 100 (k 6 14 0x24284a7c4bb451710a3992e952349b26222242cc43b90a7b1214b67688c553e65ad4a113e13a46a7e65a23172668ac356aa353420c9923d464394d4353e4d885a372d4ed112852ea922eb9) (br 76 (k 5 10 0x13b444852849728ca913e4989f24d82ada622852e26c934a88727c97549a2b1) (br 88 (br 81 (k 5 12 0x277151ec8ecc41950a4888525ce21ecfa9f0da3590a3a8f24f8fa4890e4d92ea9) (br 75 (k 5 9 0x3351d07714d19908871cd1b9fa7c9507b49915236764288db351588b44498d6a9) (k 7 15 0x122c110a3ec544b0d18da6e859cc27ec28c9a213f3b4ccb64c49612e9645cd685a4c40893214914f9092e52a0f2932148d255a27b1214f9154c62e4a9152548d689fc3b9a29fa2e1949510b3b92a50a142b14c732e6d18a6ad8ee399ed3e46a1c3c8851f47f4f89f1f5224694227d021821949f1ae7e9324552cb1825b48a91b5d4762e1f52d476421a52a24502223156893f0fa4990e3cb05529b))) (k 5 9 0x8d22294b352125450888942c14c652242c145632b50daa5a420eac1668830ea6321d2ea9152a3)))))
(br 102
(br 100
(k 6 14 0x5598250962448a15487b1acee409164acfc224b10c43f136762a48b968adced0f42cee2c4a92ad43212768d8d645899ced115b9571710b3b87e2172d348b6a4a230d)
(br 88
(br 89 (k 7 15 0x16f5ed475ac7f12543d294b6de1fc2fd58489fc2da8c4b2ac9f1bc97a382b85e7725f073b2128a8a125e435b097a3921ada865ed0f51e771b196b596f60e76ad9174153b8dd4c4f9564ecab238512aefe1acab0ee9ecee2f33) (br 104 (k 6 13 0xda3990b3f0779d8f635c543d8968d8d65ca5c9d90a439268911b4b90e8d1269d089498b6a90fa2933b1ed1b8a8754b8931ec5d215129f0938a90e4491a54adc4fd264b972ab) (br 84 (k 4 9 0x65a768d8d6771f449526c12929716a89) (br 139 (k 6 10 0x27c0e84e1889e414b28927e4fd3e559b499a364cc44c6d3f1514b4ed334991b1ec89164654fb0417315b98ee237154151281) (k 7 15 0x1224bc151d4542cb0a40881614ca204a19093f6581b6769ba3685a67214488aa67213e88da66892847d0f22c885509963e933505133fb895b50456f16dbc86ce23699a243d9133f0899fb2c7dae91d272aca13211f41ee4289a992922426c84a11f6929f)))))
(br 85 (k 7 15 0x4442cc750e636a594b9dd1ca1ac6ad95f525159da962f22aa696e5992f3342c0b6a4b451e4f8b35492e4a90c42e222ce52255158ea0a4b93465a2242a5a22b112152d998cba5a166b25a429a250a7486a2a5b92e93) (br 73 (k 4 8 0x7b22d0b4fadc9da8c25288b04895baa4cb) (br 91 (k 6 11 0x9cc6d374351526692a2a96a3448676a4ca48da6685c74161d0a92c5a7e7642a5a4ed47051668a9822cc4321cc122c9f5494711) (k 6 15 0x15c8aa5a24481284959096c508ee76254a105b46a5240a249d8d95b2433b0aeadc6d961755068f1b1118dd6d371fd3b3dacc206763da8c44aa446479204a15988e9ed979fa2ab5))))))
(br 104 (k 7 15 0x454c124287a7a8d884ac4c9304bb2acb98aa55254745b976559628d0b72acc946c3426b3b5884dac592558b11d4c149957162a8a2a60a4e3a86a74a5a161364ac542ba66c5a7c4a952b713a4793ec99d9052048d324b1267574288a912b127a829629f13e5da3c59aa6222ed3342c10c8aaee76224b199a171152d56b5) (br 92 (k 5 9 0x23a952d4990958aa3a848a5aea92cb4cb4461a12ab545642c9) (br 90 (br 100 (k 6 12 0x4751525a8895b4ccee49515268ae4e8774b6429f236474bab1e9fcb48990a541de2a9299688c5c52cab96a162d99642e230d0aead86156cda868eaa9) (br 134 (k 0 0 0x0) (br 89 (k 3 5 0x3f93b0548495) (k 6 15 0x32cc30da4ea3a968a61b54b1e49a2c8854b4e22c54b3292d2751e50a7c26ca14f82d90a9f164cb1f56245e0b350771351d4b4a14fc842763d9dc85285323c91295)))) (k 7 14 0xa34a91a4353a4cadc9d93b32d3a2049542aac11a82a54828894aa74995b82249b2149d4fc144490a9548412290a7e0a9959b0445d2164a844a8f29e8954444e8858d6774b4754ab261aa927e8b8b35253545c9f255824e51927c9690946a543b93e4a91a90b262a4552d25a954848e93f4ea6a2751d8ba424752a5748ec5c6d4d49546b060ab1))))))
(br 130
(br 102
(br 134 (k 4 6 0x12f112c1464818fed14443454a5a946c5) (br 146 (k 7 13 0xd1304792a69aa428ba060f67d4f91b3b8971acab46da21f484a32b345c38af484b468e2066534448ab652b12d264a32194ad326529d09fc0c9db449f32c9da428d93e975896a5191113f485264ba36d11e54ac5) (k 7 15 0x9fa063b9a2932427f11ba4afeb6997470cb91a3681e5c48547658bf8d08925cb3a4adabf87740cb3658b332e8f830a3a7cb76092e59de48da7681a6b6f10327d625244993eb140cbd2d5a240d9215d8b5d58315236818be46d15a4915274b52cd0640cc14d597291622c54640d962f906c5)))
(br 100
(br 134 (k 5 8 0x2754b48e7e48e1e97ca44fd0f5a93f4a642185114865ac5) (k 8 15 0x4fd2311b9d856cecbd90a7297c5422b499fb1465a925e9a3292969d92da8ab65a4792450913ba3b2f2125a84d449da5e9fa1287a235b628c551d5b4e903345499482c49da39590eccb2cf4721b5651d4f3fced2f2769fa5f5b8acc44be2aa398a2f6521978a9fc40d3f8adbc5ed494fe2a91d6c5894628cfe4eaa7471174da7ea5923adb145ad3b81a9256e7f2998d0c4557a68a2e2a655a469dc5d3f98cf45e92213e65936b52745a93aad28c4eaf58a17a9d9481f49d2b67e9f29284a543bc842752da8a53033456325))
(br 96
(br 98 (k 7 15 0x44440e4b295645942489206a3881c95219492a2c8953ca942554a5da64495354f8894a8b8aa29aca5214245692a6593b48d3e4b90996a3b31109476634f81896a3b318bac484ab2a8a821630398a7e4aa2e6889f32c8f5a9324a54b4304855a9f658bf1921e52d0f4be522c8f28c9130d) (k 5 9 0x3a91a4d9325296e93129435195696e4c936bb12ab68bd8ca3b15))
(br 134 (k 4 5 0x40d171262ad761e4b562b449d) (br 146 (k 7 14 0x58d25195944a55948a33511032f6427909892246c0d2145d624aad52d13e90923163438189f2ec975ec24c69365596e5997625e9aaa22ce7aa3ac44a646a3a3688aec48d315897a5db16122b6a3a365dc250a09b9f92ab11fd1b1364ac0c2349558976c55a827d7a52b140aa79164bb426b6b1237472075190b449d) (br 94 (k 7 15 0x48412f1598a5a15a7912e2a922992771990ac5111962629325d625d93f09162a393f4be2a9498a2d49189dc850943d11adaecada069dd1c48a93290bb90a1e84b1456d49256771598855a331510a4ca244c8952d662b1316862d515212a296a8acc67ad1) (br 104 (br 152 (br 142 (k 3 4 0x18a5dc8515) (k 7 15 0x10a5a92ab12ac62a52a526443eb6424912d58a948ada333b8a8bb2b715bf890d6c4be42aba7f475149d8b131687154a6922c4c5294be51cb529284c552aad22a9498a5d111464914a68a514b5a894b84844ad28ccee2b3d1774d)) (k 5 11 0x1f49727c1b47f5162a84881c5642ad264912d4c5)) (br 140 (k 4 9 0xfa848cb8a96a90ac45f20cc3) (k 5 15 0x4d81b55a3ca4c89264a5244454da38a5e061332d2b53d4753e6253d474994a8ad40ac4a6a5b11)))))))))
(br 132
(br 100 (k 7 15 0x66c0c9791b9eb45174348d892c6c9b1ad4b51e622f5033450db493d5544bc950dad8cb5ed1b52d5121b5b9184aa7c972b4b928e2a3db1450d1762a322a6c545e7a344a920660c864a8e85691a4ac0d178a99ab125a8e9674bd2107ba2a5b0392a2a68a7a2f52d2c41b47b4f92124b034b986c5456630b) (br 98 (k 7 14 0x2523b90e9328d171625489aca5179ba7c45d628ec650d1518ca7a991115495a45d2913128b064dd0b94a2e9321c978519887d254798a9129b13748e961deb640d1163d2f1dd3635a36975897640d231ad534bd0b52cad2465162a3f91248a7cad86351d2f35a5c508868a912bb5eb44c3) (br 102 (k 7 12 0x4d5254348926a969232cc9746c91a068dca5479288dacc972267a2074712e44cf632b10cb9ba3292865957374f525a1923ad860a7c9313e4090e46926b12de0646637151235366a40cd1aaa2a14f5fe6b235351b51d2d10651d632f9289745424c7fa692e8ac967b0b) (k 7 15 0x55ac54d10324d6297ca44c565465764c6a2232b19e9354de521833148d3d8585693e60a470b166bb1264f96646cab4bac64abd0b325cc109758976bd92a3424644aed314f57a17b2585a5442e4648e6e8cc7426e8cac66a9ea9a94a3a145928bedd6629bac4b4a36a1a2e9bcf414283474b625ca136a8b2f5e965535354752b15206166bd5da2b0d))))
(br 161
(k 0 0 0x0)
(br 134
(br 100 (k 6 10 0x42c8a98a45616bd09f2ad7a4d96c6918a4862a5ba170318a85c4440cab948ad9569d446662ac7b1dd2d22d038a83ba74ad2a43ba229722c918bd294ad4493a9f2ae16cd) (br 98 (k 7 15 0x25c891296592921c49a5e16a50cb42c7b529465ac451909f25c9352852ab685a7c9723d5ac1075215111a5524855a26c1232149a2b0b2663da164d96c49a24889a50352976d1044d451542d3a455372752e4f94abd2e4c3) (br 104 (br 85 (k 6 11 0x27424aad94a323c952cd2944993a2257612999cbc9f8a92f4544fcce16bd22a4488aab526691215da1711) (br 82 (k 6 11 0x26c48c7f81a661fc8b5ec5421ccd8197a9d04fa967f21c8b5ea2248e0647c2c48d3319b0b4558252c8b2257a93) (k 7 15 0x854449327a94a168a91542c17d1541aec8b22454d76859168f4e97223c875a899a470b1134b22d3e176259169d27d6640c4dd3f4bd3a56d2c8b4baf413e2dccd2648444ad53940cad858ad5d89340e2ab7))) (k 6 14 0xb5091af4b72b48994a4cb2a3aac88994897a08899cc2ca8a7427c8724d55496529a90b4a63a42c44ca57a4549d52b042d65285983192524089d5263a2a4949229d5e84b9170b55ae499aa64ce1711))))
(br 140 (k 3 5 0x9ea733b19b1b2630b) (br 152 (k 6 13 0x25c9327c895890f5165e0da892c4b99ec54c113626d76588bd53512b50bd8aa1449912978594db152a5392d5354f51d58a94454a9589925ea3aa6864c567ac5) (br 158 (k 6 13 0x133575215145cc548bc3c90a2b7d2434115b2f48b2ee4266a7222a49a6cab0b55167ea6a2ab996662aee6630f2158d575148ac3d4d9d85b9ec4991e4bced8b22c5aa6e0737) (br 164 (k 5 11 0x2833b4cd9a5ec5553535354740da42a9559a6afa468c15ea3a4ed534cd9b25) (br 170 (k 4 6 0x10354d4d4d51d10b64972aca5325) (br 146 (k 6 15 0xade249751d152bf5d55d4528f212be2765cb36fe5371619a5eabb3f56545536b62d4c5be8b14866e87ccc4d89bad8f6a39165dd4c2d562534cd2f62a25d8b030add7676a395f99a1f0b) (k 6 11 0xbd62c85652ed334bc3d9164d855b36662f54550677152b6bdac6ab91aa2a1e4850fa9cd40ab99a07154a5533159b4d079336671d))))))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1.H4 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 112 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use [(111, true), (126, false), (117, false), (115, false), (127, true), (131, false), (137, true), (105, false), (133, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 116 = 1 := hmem (116, 1) (by decide)
        simp [hcell]
      · have hcell : c 128 = 0 := hmem (128, 0) (by decide)
        simp [hcell]
      · have hcell : c 132 = 1 := hmem (132, 1) (by decide)
        simp [hcell]
      · have hcell : c 138 = 0 := hmem (138, 0) (by decide)
        simp [hcell]
      · have hcell : c 106 = 1 := hmem (106, 1) (by decide)
        simp [hcell]
      · have hcell : c 134 = 1 := hmem (134, 1) (by decide)
        simp [hcell]
    )
  · exact use [(111, true), (126, false), (117, false), (115, false), (127, true), (131, false), (137, false), (105, true), (107, true)] hsym (closedAll).2 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 116 = 1 := hmem (116, 1) (by decide)
        simp [hcell]
      · have hcell : c 128 = 0 := hmem (128, 0) (by decide)
        simp [hcell]
      · have hcell : c 132 = 1 := hmem (132, 1) (by decide)
        simp [hcell]
      · have hcell : c 138 = 1 := hmem (138, 1) (by decide)
        simp [hcell]
      · have hcell : c 106 = 0 := hmem (106, 0) (by decide)
        simp [hcell]
      · have hcell : c 108 = 0 := hmem (108, 0) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1.H4 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4.main

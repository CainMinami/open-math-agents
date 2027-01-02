import OMAReductions.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @jmillertasirio
-- Credit: @bigdegenenergy
/-!
Green 14, W(3,17). Exclude 2 prescribed colorings on cells 0..278.
The initial masks encode precisely the positions in the hypothesis.
When several splits qualify, prefer the interval from 85 through 193.
The branching certificates have 148820 leaves before up to 8 automatic splits.
A leaf consumes one zero bit. A node consumes a one, a seven- or eleven-bit pivot, then
its red and blue subtrees (low bit first). Blocks have at most 162 leaves.

Checker and soundness adapted from @bigdegenenergy, Apache-2.0:
proofs/Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H1.R1.H4.R1.H1.lean
at f52030a916d7656d2509e415742eed565a74b1ee, based on the Green14.W_3_15
propagation checker by Michael Siebert. This proof uses a new table of split positions.
The red-triple pass uses the padding to defer masking until all differences have been checked.
-/

namespace OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2

def Goal (N : Nat) (c : Nat → Bool) : Prop :=
  ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 16) * d < N ∧
    ∀ t : Fin 17, t.val ≤ (if b then 2 else 16) → c (a + t.val * d) = b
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
lemma pow_dbl (n : Nat) : 2 ^ (560 * 2 ^ (n + 1)) = 2 ^ (560 * 2 ^ n) * 2 ^ (560 * 2 ^ n) := by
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
def tiles : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := tiles n m
    Nat.lor v (Nat.shiftLeft v (Nat.shiftLeft 560 n))
lemma tiles_shift_eq (n : Nat) : Nat.shiftLeft 560 n = 560 * 2 ^ n := by
  change 560 <<< n = 560 * 2 ^ n
  rw [Nat.shiftLeft_eq]
lemma tiles_bound (n : Nat) {m : Nat} (hm : m < 2 ^ 560) : tiles n m < 2 ^ (560 * 2 ^ n) := by
  induction n with
  | zero => simpa [tiles] using hm
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    change (tiles n m ||| (tiles n m <<< (560 * 2 ^ n))) < _
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by simp [Nat.pow_succ]))
    · rw [Nat.shiftLeft_eq, Nat.pow_succ, show 560 * (2 ^ n * 2) = 560 * 2 ^ n + 560 * 2 ^ n by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)
lemma tile_bit (n : Nat) {m j x : Nat} (hm : m < 2 ^ 560) (hj : j < 2 ^ n) (hx : x < 560) :
    Bit (tiles n m) (560 * j + x) ↔ Bit m x := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    simp [tiles, this]
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    rw [bit_or, bit_up]
    by_cases h : j < 2 ^ n
    · have hlt : 560 * j + x < 560 * 2 ^ n := by omega
      simp [Nat.not_le_of_gt hlt, ih h]
    · have hh : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hle : 560 * 2 ^ n ≤ 560 * j + x := by omega
      have hzero : ¬ Bit (tiles n m) (560 * j + x) := by
        have hbound := lt_of_lt_of_le (tiles_bound n hm) (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
        simp [Bit, Nat.testBit_lt_two_pow hbound]
      simp only [hzero, false_or, hle, true_and]
      rw [show 560 * j + x - 560 * 2 ^ n = 560 * (j - 2 ^ n) + x by omega]
      exact ih hh
def AtBit (j m x : Nat) : Prop := Bit m (560 * j + x)
def Fact (N : Nat) (c : Nat → Bool) (b : Bool) (j m : Nat) : Prop :=
  ∀ x, x < N → AtBit j m x → c x = b
lemma fact_or {N c b j a d} (fa : Fact N c b j a) (fd : Fact N c b j d) :
    Fact N c b j (Nat.lor a d) :=
  fun x hx h => (bit_or.mp h).elim (fa x hx) (fd x hx)
lemma fact_and_left {N c b j a d} (fa : Fact N c b j a) : Fact N c b j (Nat.land a d) :=
  fun x hx h => fa x hx (bit_and.mp h).1
def Masked (N g m : Nat) : Prop :=
  ∀ j x, j < 2 ^ g → N ≤ x → x < 560 → ¬ AtBit j m x
lemma low_lt_512 {N : Nat} (hN : N ≤ 279) : low N < 2 ^ 560 := by
  change (1 <<< N) - 1 < 2 ^ 560
  rw [Nat.shiftLeft_eq, one_mul]
  have h1 : 2 ^ N ≤ 2 ^ 279 := Nat.pow_le_pow_right (by decide) hN
  have h2 : 2 ^ 279 < 2 ^ 560 := Nat.pow_lt_pow_right (by decide) (by decide)
  omega
lemma masked_M (N g : Nat) (hN : N ≤ 279) : Masked N g (tiles g (low N)) := by
  intro j x hj hlo hhi h
  have := bit_low.mp ((tile_bit g (low_lt_512 hN) hj hhi).mp h)
  omega
lemma masked_and_M {N g m : Nat} (hN : N ≤ 279) :
    Masked N g (Nat.land m (tiles g (low N))) :=
  fun j x hj hlo hhi h => masked_M N g hN j x hj hlo hhi (bit_and.mp h).2
lemma masked_and_left {N g a b : Nat} (ha : Masked N g a) : Masked N g (Nat.land a b) :=
  fun j x hj hlo hhi h => ha j x hj hlo hhi (bit_and.mp h).1
lemma masked_or {N g a b : Nat} (ha : Masked N g a) (hb : Masked N g b) :
    Masked N g (Nat.lor a b) :=
  fun j x hj hlo hhi h => (bit_or.mp h).elim (ha j x hj hlo hhi) (hb j x hj hlo hhi)
def shR1 (M k m : Nat) : Nat := Nat.land (Nat.shiftRight m k) M
def shL1 (M k m : Nat) : Nat := Nat.land (Nat.shiftLeft m k) M
lemma masked_shR1 {N g k m : Nat} (hN : N ≤ 279) :
    Masked N g (shR1 (tiles g (low N)) k m) := masked_and_M hN
lemma masked_shL1 {N g k m : Nat} (hN : N ≤ 279) :
    Masked N g (shL1 (tiles g (low N)) k m) := masked_and_M hN
lemma shR1_at {N g k m j x : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 281)
    (hm : Masked N g m) (h : AtBit j (shR1 (tiles g (low N)) k m) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (560 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp (bit_and.mp h).1
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)
lemma shL1_at {N g k m j x : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 281)
    (hm : Masked N g m) (h : AtBit j (shL1 (tiles g (low N)) k m) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp (bit_and.mp h).1
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 560 * j + x - k = 560 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 560 * (j' + 1) + x - k = 560 * j' + (560 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (560 + x - k) (by omega) (by omega) (by omega) hb)
-- Each lane has 279 usable bits and 281 padding bits. For red triples
-- it suffices to mask once after gathering all differences. To use
-- an unmasked shift we check the padding on the source, including
-- the previous lane when a left shift crosses a lane boundary.
lemma right_bit {N g k m j x : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 281)
    (hm : Masked N g m) (h : AtBit j (Nat.shiftRight m k) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (560 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp h
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)
lemma left_bit {N g k m j x : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 281)
    (hm : Masked N g m) (h : AtBit j (Nat.shiftLeft m k) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp h
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 560 * j + x - k = 560 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 560 * (j' + 1) + x - k = 560 * j' + (560 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (560 + x - k) (by omega) (by omega) (by omega) hb)
def force3 (d r : Nat) : Nat :=
  let d2 := Nat.add d d
  let near := Nat.shiftRight r d
  let far := Nat.shiftRight r d2
  Nat.lor (Nat.lor (Nat.land near far)
                   (Nat.shiftLeft (Nat.land r far) d))
          (Nat.shiftLeft (Nat.land r near) d2)
lemma force3_sound {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} {j g d r : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : 2 * d ≤ 281)
    (hmr : Masked N g r) (fr : Fact N c true j r) :
    Fact N c false j (force3 d r) := by
  intro x hx h
  unfold force3 at h
  dsimp only at h
  rw [show Nat.add d d = 2 * d from (two_mul d).symm] at h
  rcases bit_or.mp h with h12 | h3
  · rcases bit_or.mp h12 with h1 | h2
    · obtain ⟨ha, hb⟩ := bit_and.mp h1
      obtain ⟨hx1, hr1⟩ := right_bit hN hj hx (by omega) hmr ha
      obtain ⟨hx2, hr2⟩ := right_bit hN hj hx hd' hmr hb
      cases hcx : c x with
      | false => rfl
      | true =>
        exfalso; apply hn
        refine ⟨true, x, d, hd, by change x + 2 * d < N; exact hx2, ?_⟩
        intro t ht; change t.val ≤ 2 at ht
        rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
        · simpa [ht0] using hcx
        · simpa [ht1] using fr _ hx1 hr1
        · simpa [ht2, Nat.mul_comm] using fr _ hx2 hr2
    · obtain ⟨hdx, h'⟩ := left_bit hN hj hx (by omega) (masked_and_left hmr) h2
      obtain ⟨hr0, hb2⟩ := bit_and.mp h'
      obtain ⟨hx2, hr2⟩ := right_bit hN hj (by omega) hd' hmr hb2
      cases hcx : c x with
      | false => rfl
      | true =>
        exfalso; apply hn
        refine ⟨true, x - d, d, hd, by change x - d + 2 * d < N; omega, ?_⟩
        intro t ht; change t.val ≤ 2 at ht
        rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
        · simpa [ht0] using fr _ (by omega) hr0
        · simpa [ht1, show x - d + d = x by omega] using hcx
        · simpa [ht2] using fr _ hx2 hr2
  · obtain ⟨hdx, h'⟩ := left_bit hN hj hx hd' (masked_and_left hmr) h3
    obtain ⟨hr0, hb1⟩ := bit_and.mp h'
    obtain ⟨hx1, hr1⟩ := right_bit hN hj (by omega) (by omega) hmr hb1
    cases hcx : c x with
    | false => rfl
    | true =>
      exfalso; apply hn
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
lemma run_join {N c j g d p q a b} (hN : N ≤ 279) (hj : j < 2 ^ g)
    (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 281) (hmb : Masked N g b)
    (ha : Run N c j d p a) (hb : Run N c j d q b) :
    Run N c j d (p + q) (Nat.land a (shR1 (tiles g (low N)) (p * d) b)) := by
  intro x hx h
  obtain ⟨ha0, hb0⟩ := bit_and.mp h
  obtain ⟨hpa, hca⟩ := ha x hx ha0
  obtain ⟨hxp, hbb⟩ := shR1_at hN hj hx hpd hmb hb0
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
lemma st15_need {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} {j g d : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 17) :
    Need N c j d 17 (shR1 (tiles g (low N)) (16 * d) (tiles g (low N))) := by
  intro x hx h
  obtain ⟨hx1, _⟩ := shR1_at hN hj hx (by omega) (masked_M N g hN) h
  refine ⟨hx1, ?_⟩
  by_contra hno
  push Not at hno
  apply hn
  refine ⟨false, x, d, hd, by simpa using hx1, ?_⟩
  intro t ht
  exact Bool.eq_false_iff.mpr (hno t.val (by omega))
lemma need_left {N : Nat} (hN : N ≤ 279) {c j g d p q st r}
    (hj : j < 2 ^ g) (hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 281) (hmr : Masked N g r)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d q r) :
    Need N c j d p (Nat.land st (shR1 (tiles g (low N)) (p * d) r)) := by
  intro x hx h
  obtain ⟨hst, hsr⟩ := bit_and.mp h
  obtain ⟨hx1, t, ht, hct⟩ := hs x hx hst
  obtain ⟨hxp, hrx⟩ := shR1_at hN hj hx hpd hmr hsr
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
lemma need_right {N : Nat} (hN : N ≤ 279) {c j g d p q st r}
    (hj : j < 2 ^ g) (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 281) (hmst : Masked N g st)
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
lemma force2_ok {N : Nat} (hN : N ≤ 279) {c j g d st b}
    (hj : j < 2 ^ g) (hd : d ≤ 281) (hmst : Masked N g st) (hmb : Masked N g b)
    (hs : Need N c j d 2 st) (fb : Fact N c false j b) :
    Fact N c true j
      (Nat.lor (Nat.land st (shR1 (tiles g (low N)) d b)) (shL1 (tiles g (low N)) d (Nat.land st b))) := by
  intro x hx h
  rcases bit_or.mp h with h1 | h2
  · obtain ⟨bst, br⟩ := bit_and.mp h1
    obtain ⟨_, t, ht, hct⟩ := hs x hx bst
    obtain ⟨hx1, bb⟩ := shR1_at hN hj hx hd hmb br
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
def forceBlue17 (M d b : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d8 := 8 * d
  let d16 := 16 * d
  let b2 := Nat.land b (shR1 M d b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let b16 := Nat.land b8 (shR1 M d8 b8)
  let st17 := shR1 M d16 M
  let f1 := shL1 M d16 (Nat.land st17 b16)
  let st16 := Nat.land st17 (shR1 M d16 b)
  let st8 := Nat.lor (Nat.land st16 (shR1 M d8 b8)) (shL1 M d8 (Nat.land st16 b8))
  let st4 := Nat.lor (Nat.land st8 (shR1 M d4 b4)) (shL1 M d4 (Nat.land st8 b4))
  let st2 := Nat.lor (Nat.land st4 (shR1 M d2 b2)) (shL1 M d2 (Nat.land st4 b2))
  Nat.lor f1 (Nat.lor (Nat.land st2 (shR1 M d b)) (shL1 M d (Nat.land st2 b)))
lemma forceBlue17_sound {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} {j g d b : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 17)
    (hmb : Masked N g b) (fb : Fact N c false j b) :
    Fact N c true j (forceBlue17 (tiles g (low N)) d b) := by
  let M := tiles g (low N)
  let b2 := Nat.land b (shR1 M d b)
  let b4 := Nat.land b2 (shR1 M (2 * d) b2)
  let b8 := Nat.land b4 (shR1 M (4 * d) b4)
  let b16 := Nat.land b8 (shR1 M (8 * d) b8)
  let st17 := shR1 M (16 * d) M
  let st16 := Nat.land st17 (shR1 M (16 * d) b)
  let st8 := Nat.lor (Nat.land st16 (shR1 M (8 * d) b8)) (shL1 M (8 * d) (Nat.land st16 b8))
  let st4 := Nat.lor (Nat.land st8 (shR1 M (4 * d) b4)) (shL1 M (4 * d) (Nat.land st8 b4))
  let st2 := Nat.lor (Nat.land st4 (shR1 M (2 * d) b2)) (shL1 M (2 * d) (Nat.land st4 b2))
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
  have hr16 : Run N c j d 16 b16 :=
    run_join hN (p := 8) (q := 8) hj (by decide) (by decide) (by omega) hmb8 hr8 hr8
  have h17 : Need N c j d 17 st17 := st15_need hN hj hn hd hd'
  have hm17 : Masked N g st17 := masked_shR1 hN
  have h1 : Need N c j d 1 (shL1 M (16 * d) (Nat.land st17 b16)) :=
    need_right hN (p := 16) (q := 1) hj (by decide) (by decide) (by omega) hm17 h17 hr16
  have h16 : Need N c j d 16 st16 :=
    need_left hN (p := 16) (q := 1) hj (by decide) (by decide) (by omega) hmb h17 hr1
  have hm16 : Masked N g st16 := masked_and_left hm17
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
  exact fact_or (need_one h1) (force2_ok hN hj (by omega) hm2 hmb h2 fb)
def twoBlue17At (M u b d : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d8 := 8 * d
  let d16 := 16 * d
  let b2 := Nat.land b (shR1 M d b)
  let u2 := Nat.lor (Nat.land u (shR1 M d b)) (Nat.land b (shR1 M d u))
  let t2 := Nat.land u (shR1 M d u)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let u4 := Nat.lor (Nat.land u2 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 u2))
  let t4 := Nat.lor (Nat.lor (Nat.land t2 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 t2))) (Nat.land u2 (shR1 M d2 u2))
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let u8 := Nat.lor (Nat.land u4 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 u4))
  let t8 := Nat.lor (Nat.lor (Nat.land t4 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 t4))) (Nat.land u4 (shR1 M d4 u4))
  let u16 := Nat.lor (Nat.land u8 (shR1 M d8 b8)) (Nat.land b8 (shR1 M d8 u8))
  let t16 := Nat.lor (Nat.lor (Nat.land t8 (shR1 M d8 b8)) (Nat.land b8 (shR1 M d8 t8))) (Nat.land u8 (shR1 M d8 u8))
  let r := Nat.lor (Nat.land t16 (shR1 M d16 b)) (Nat.land u16 (shR1 M d16 u))
  let m1 := Nat.lor r (shL1 M d r)
  let m2 := Nat.lor m1 (shL1 M d2 m1)
  let m4 := Nat.lor m2 (shL1 M d4 m2)
  let m8 := Nat.lor m4 (shL1 M d8 m4)
  Nat.land u (Nat.lor m8 (shL1 M d16 r))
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
lemma twoBlue17At_sub {M u b d i} (h : Bit (twoBlue17At M u b d) i) : Bit u i :=
  (bit_and.mp h).1
lemma gatherAcc_two15_sub {M u b n acc i} (hacc : Bit acc i → Bit u i)
    (h : Bit (gatherAcc (fun d => twoBlue17At M u b d) n acc) i) : Bit u i := by
  induction n generalizing acc with
  | zero => exact hacc h
  | succ n ih =>
    apply ih (fun h' => (bit_or.mp h').elim hacc twoBlue17At_sub) h
def step (M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let b := Nat.land (gatherAcc (fun d => force3 d s.1) 139 s.2) M
  let r := Nat.land (gatherAcc (fun d => forceBlue17 M d b) 17 s.1) M
  (r, b)
def advance (M : Nat) : Nat → (Nat × Nat) → (Nat × Nat)
  | 0, s => s
  | n + 1, s => advance M n (step M s)
def StateOk (N g j : Nat) (c : Nat → Bool) (s : Nat × Nat) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2 ∧ Masked N g s.1 ∧ Masked N g s.2 ∧
    s.1 < 2 ^ (560 * 2 ^ g) ∧ s.2 < 2 ^ (560 * 2 ^ g)
lemma land_lt_of_lt {a b k : Nat} (hb : b < k) : Nat.land a b < k :=
  lt_of_le_of_lt Nat.and_le_right hb
lemma step_sound {N g j : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal N c) {s : Nat × Nat} (hs : StateOk N g j c s) :
    StateOk N g j c (step (tiles g (low N)) s) := by
  rcases hs with ⟨fr, fb, hmr, _, _, _⟩
  let M := tiles g (low N)
  have hMlt : M < 2 ^ (560 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  let b := Nat.land (gatherAcc (fun d => force3 d s.1) 139 s.2) M
  have fb' : Fact N c false j b := fact_and_left <| gatherAcc_fact 139 s.2
    (fun d hd1 hd108 => force3_sound hN hj hn hd1 (by omega) hmr fr) fb
  have hmb' : Masked N g b := masked_and_M hN
  let r := Nat.land (gatherAcc (fun d => forceBlue17 M d b) 17 s.1) M
  have fr' : Fact N c true j r := fact_and_left <| gatherAcc_fact 17 s.1
    (fun d hd1 hd15 => forceBlue17_sound hN hj hn hd1 hd15 hmb' fb') fr
  exact ⟨fr', fb', masked_and_M hN, hmb', land_lt_of_lt hMlt, land_lt_of_lt hMlt⟩
lemma advance_sound {N g j : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal N c) : ∀ k s, StateOk N g j c s → StateOk N g j c (advance (tiles g (low N)) k s)
  | 0, _, hs => hs
  | k + 1, s, hs => advance_sound hN hj hn k (step (tiles g (low N)) s) (step_sound hN hj hn hs)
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
lemma tiles_one_le_guard (n : Nat) : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 279) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [tiles, tiles, tiles_shift_eq]
    have h1 : tiles n 1 < 2 ^ (560 * 2 ^ n) := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have h2 : tiles n (Nat.shiftLeft 1 279) < 2 ^ (560 * 2 ^ n) :=
      tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) (560 * 2 ^ n)) =
      tiles n 1 + tiles n 1 * 2 ^ (560 * 2 ^ n) from (eq_testBit_add_pow h1).symm]
    rw [show Nat.lor (tiles n (Nat.shiftLeft 1 279)) (Nat.shiftLeft (tiles n (Nat.shiftLeft 1 279)) (560 * 2 ^ n)) =
      tiles n (Nat.shiftLeft 1 279) + tiles n (Nat.shiftLeft 1 279) * 2 ^ (560 * 2 ^ n) from
        (eq_testBit_add_pow h2).symm]
    exact Nat.add_le_add ih (Nat.mul_le_mul_right _ ih)
def firstPerLane (g _M x : Nat) : Nat :=
  let guard := tiles g (Nat.shiftLeft 1 279)
  let xg := Nat.lor x guard
  Nat.land x (Nat.xor xg (Nat.sub xg (tiles g 1)))
lemma firstPerLane_sub {g M x i} (h : Bit (firstPerLane g M x) i) : Bit x i :=
  (bit_and.mp h).1
lemma firstPerLane_split {n M1 M2 x : Nat} (hx : x < 2 ^ (560 * 2 ^ (n + 1))) :
    firstPerLane (n + 1) M1 x =
      firstPerLane n M2 (x % 2 ^ (560 * 2 ^ n)) +
      firstPerLane n M2 (x / 2 ^ (560 * 2 ^ n)) * 2 ^ (560 * 2 ^ n) := by
  set S := 560 * 2 ^ n
  let x1 := x % 2 ^ S
  let x2 := x / 2 ^ S
  have hx1 : x1 < 2 ^ S := Nat.mod_lt x (Nat.two_pow_pos S)
  have hxeq : x = x1 + x2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
  have hgd : tiles n (Nat.shiftLeft 1 279) < 2 ^ S :=
    tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
  have ht1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
  have hle : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 279) := tiles_one_le_guard n
  have hle1 : tiles n 1 ≤ Nat.lor x1 (tiles n (Nat.shiftLeft 1 279)) := le_trans hle (le_lor_right x1 _)
  have hle2 : tiles n 1 ≤ Nat.lor x2 (tiles n (Nat.shiftLeft 1 279)) := le_trans hle (le_lor_right x2 _)
  have hxg1 : Nat.lor x1 (tiles n (Nat.shiftLeft 1 279)) < 2 ^ S := Nat.or_lt_two_pow hx1 hgd
  have hxg2 : Nat.lor x2 (tiles n (Nat.shiftLeft 1 279)) < 2 ^ S := by
    apply Nat.or_lt_two_pow _ hgd
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
    exact hx
  have hsub_lt : Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 279))) (tiles n 1) < 2 ^ S :=
    lt_of_le_of_lt (Nat.sub_le _ _) hxg1
  have hxor_lt : Nat.xor (Nat.lor x1 (tiles n (Nat.shiftLeft 1 279)))
      (Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 279))) (tiles n 1)) < 2 ^ S :=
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
lemma firstPerLane_uniq {N g M x j y z : Nat} (hN : N ≤ 560) (hx : x < 2 ^ (560 * 2 ^ g))
    (hj : j < 2 ^ g) (hy : y < N) (hz : z < N)
    (hby : AtBit j (firstPerLane g M x) y) (hbz : AtBit j (firstPerLane g M x) z) : y = z := by
  induction g generalizing x j M with
  | zero =>
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    simp only [AtBit, Nat.mul_zero, Nat.zero_add] at hby hbz
    unfold firstPerLane tiles at hby hbz
    by_contra hne
    have hge : 1 ≤ Nat.lor x (Nat.shiftLeft 1 279) := by
      have : 1 ≤ Nat.shiftLeft 1 279 := by rw [shl_eq, one_mul]; exact Nat.one_le_two_pow
      exact le_trans this (le_lor_right x _)
    have hsub : ∀ i, Bit x i → Bit (Nat.lor x (Nat.shiftLeft 1 279)) i := fun i h => bit_or.mpr (Or.inl h)
    rcases lt_trichotomy y z with hyz | rfl | hzy
    · exact xor_sub_one_uniq hge hsub hyz hby hbz
    · exact hne rfl
    · exact xor_sub_one_uniq hge hsub hzy hbz hby
  | succ n ih =>
    have hx' := hx
    rw [firstPerLane_split hx'] at hby hbz
    set S := 560 * 2 ^ n
    have hlt1 : firstPerLane n 0 (x % 2 ^ S) < 2 ^ S := by
      have hm : firstPerLane n 0 (x % 2 ^ S) ≤ x % 2 ^ S := Nat.and_le_left
      exact lt_of_le_of_lt hm (Nat.mod_lt _ (Nat.two_pow_pos S))
    have hdiv : x / 2 ^ S < 2 ^ S := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
      exact hx
    rw [eq_testBit_add_pow hlt1] at hby hbz
    by_cases hjn : j < 2 ^ n
    · have hby' : Bit (firstPerLane n 0 (x % 2 ^ S)) (560 * j + y) := by
        rcases bit_or.mp hby with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 560 hjn; omega
      have hbz' : Bit (firstPerLane n 0 (x % 2 ^ S)) (560 * j + z) := by
        rcases bit_or.mp hbz with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 560 hjn; omega
      exact ih (Nat.mod_lt _ (Nat.two_pow_pos S)) hjn hby' hbz'
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 560 * j := Nat.mul_le_mul_left 560 (by omega)
      have hle : S ≤ 560 * j + y := by omega
      have hle2 : S ≤ 560 * j + z := by omega
      have hby' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) y := by
        rcases bit_or.mp hby with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 560 * j + y - S = 560 * (j - 2 ^ n) + y by rw [Nat.mul_sub_left_distrib]; omega] using hb
      have hbz' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) z := by
        rcases bit_or.mp hbz with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle2 (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 560 * j + z - S = 560 * (j - 2 ^ n) + z by rw [Nat.mul_sub_left_distrib]; omega] using hb
      exact ih hdiv hj2 hby' hbz'
lemma tiles_one_shl218_lt (n : Nat) :
    Nat.shiftLeft (tiles n 1) 279 < 2 ^ (560 * 2 ^ n) := by
  induction n with
  | zero =>
    rw [tiles, shl_eq, one_mul, Nat.pow_zero, Nat.mul_one]
    exact Nat.pow_lt_pow_right (by decide) (by decide)
  | succ n ih =>
    set S := 560 * 2 ^ n
    have h1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    rw [tiles, tiles_shift_eq]
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) S) = tiles n 1 + tiles n 1 * 2 ^ S from
      (eq_testBit_add_pow h1).symm]
    rw [shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 279), ← Nat.mul_assoc,
        ← shl_eq (tiles n 1) 279, pow_dbl]
    have hprod : (tiles n 1).shiftLeft 279 + (tiles n 1).shiftLeft 279 * 2 ^ S < 2 ^ S + (2 ^ S - 1) * 2 ^ S := by
      apply Nat.add_lt_add_of_lt_of_le ih
      exact Nat.mul_le_mul_right _ (Nat.le_pred_of_lt ih)
    have hpos : 1 ≤ 2 ^ S := Nat.two_pow_pos S
    calc (tiles n 1).shiftLeft 279 + (tiles n 1).shiftLeft 279 * 2 ^ S
      _ < 2 ^ S + (2 ^ S - 1) * 2 ^ S := hprod
      _ = 2 ^ S * 2 ^ S := by rw [Nat.sub_mul, Nat.one_mul]; have := Nat.le_mul_of_pos_left (2 ^ S) hpos; omega
lemma le_of_sub_bits {a b : Nat} (h : ∀ i, Bit a i → Bit b i) : a ≤ b := by
  induction b using Nat.binaryRec generalizing a with
  | zero =>
    have ha0 : a = 0 := by
      apply Nat.eq_of_testBit_eq; intro i
      have : ¬ Bit a i := fun ha => by have := h i ha; simp [Bit] at this
      simp [Bit] at this; simp [this]
    simp [ha0]
  | bit odd b' ih =>
    have hdiv : ∀ i, Bit (a / 2) i → Bit b' i := fun i ha => by
      have ha1 : Bit a (i + 1) := by simp [Bit, Nat.testBit_succ]; exact ha
      have hb1 := h (i + 1) ha1
      have hdiv_bit : Nat.bit odd b' / 2 = b' := by
        cases odd
        · simp [Nat.bit]
        · simp [Nat.bit]; omega
      simp only [Bit, Nat.testBit_succ, hdiv_bit] at hb1
      exact hb1
    have hle : a / 2 ≤ b' := ih hdiv
    have h0 : a % 2 ≤ if odd then 1 else 0 := by
      by_cases ha0 : a % 2 = 0
      · simp [ha0]
      · have hbit0 : Bit a 0 := by simp [Bit, Nat.testBit_zero]; omega
        have hb0 := h 0 hbit0
        cases odd <;> simp [Bit, Nat.bit, Nat.testBit_zero] at hb0 ⊢ <;> omega
    have hbeq : Nat.bit odd b' = 2 * b' + if odd then 1 else 0 := by
      cases odd <;> simp [Nat.bit]
    rw [hbeq]
    omega
lemma bit_shl_sub_self : ∀ (g h j x : Nat),
    (∀ i, Bit h i → Bit (tiles g 1) i) → j < 2 ^ g → x < 279 →
    (Bit (Nat.sub (Nat.shiftLeft h 279) h) (560 * j + x) ↔ Bit h (560 * j))
  | 0, h, j, x, hh, hj, hx => by
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    have hle1 : h ≤ 1 := le_of_sub_bits hh
    rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
    · simp [Bit]
    · have hsub : Nat.sub (Nat.shiftLeft 1 279) 1 = low 279 := rfl
      rw [hsub, bit_low]
      exact ⟨fun _ => by change Nat.testBit 1 0 = true; decide, fun _ => by simpa using hx⟩
  | n + 1, h, j, x, hh, hj, hx => by
    set S := 560 * 2 ^ n
    have ht1lt : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have hle_tiles : h ≤ tiles (n + 1) 1 := le_of_sub_bits hh
    have ht1_lt2 : tiles (n + 1) 1 < 2 ^ (560 * 2 ^ (n + 1)) := tiles_bound (n + 1) (Nat.one_lt_two_pow (by decide))
    have hhlt : h < 2 ^ (560 * 2 ^ (n + 1)) := lt_of_le_of_lt hle_tiles ht1_lt2
    let h1 := h % 2 ^ S
    let h2 := h / 2 ^ S
    have hheq : h = h1 + h2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
    have hh1_sub : ∀ i, Bit h1 i → Bit (tiles n 1) i := by
      intro i hi
      change ((h % 2 ^ S).testBit i = true) at hi
      rw [Nat.testBit_mod_two_pow] at hi
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
      have htile := hh i hi.2
      rw [tiles, tiles_shift_eq] at htile
      rcases bit_or.mp htile with hL | hR
      · exact hL
      · exact False.elim (Nat.not_lt_of_le (bit_up.mp hR).1 hi.1)
    have hh2_sub : ∀ i, Bit h2 i → Bit (tiles n 1) i := by
      intro i hi
      change ((h / 2 ^ S).testBit i = true) at hi
      rw [← Nat.shiftRight_eq_div_pow] at hi
      have hbi : Bit h (i + S) := bit_down.mp hi
      have htile := hh (i + S) hbi
      rw [tiles, tiles_shift_eq] at htile
      rcases bit_or.mp htile with hL | hR
      · exact False.elim (Nat.not_lt_of_le (by omega : S ≤ i + S) (bit_lt_bound ht1lt hL))
      · obtain ⟨_, hb⟩ := bit_up.mp hR
        simpa [S, show i + 560 * 2 ^ n - 560 * 2 ^ n = i by omega] using hb
    have h1le_sh : h1 ≤ Nat.shiftLeft h1 279 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h2le_sh : h2 ≤ Nat.shiftLeft h2 279 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h1sh_lt : Nat.shiftLeft h1 279 < 2 ^ S := by
      have h1le : h1 ≤ tiles n 1 := le_of_sub_bits hh1_sub
      have hmul : h1 * 2 ^ 279 ≤ tiles n 1 * 2 ^ 279 := Nat.mul_le_mul_right _ h1le
      rw [← shl_eq, ← shl_eq] at hmul
      exact lt_of_le_of_lt hmul (tiles_one_shl218_lt n)
    have hsub_eq : Nat.sub (Nat.shiftLeft h 279) h =
        Nat.sub (Nat.shiftLeft h1 279) h1 + Nat.sub (Nat.shiftLeft h2 279) h2 * 2 ^ S := by
      have hsh_eq : Nat.shiftLeft h 279 = Nat.shiftLeft h1 279 + Nat.shiftLeft h2 279 * 2 ^ S := by
        rw [hheq, shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 279), ← Nat.mul_assoc,
            ← shl_eq h1 279, ← shl_eq h2 279]
      rw [hsh_eq, hheq]
      exact sub_split h1le_sh h2le_sh
    have h1sub_lt : Nat.sub (Nat.shiftLeft h1 279) h1 < 2 ^ S := lt_of_le_of_lt (Nat.sub_le _ _) h1sh_lt
    rw [hsub_eq, eq_testBit_add_pow h1sub_lt]
    by_cases hjn : j < 2 ^ n
    · have hltS : 560 * j + x < S := by omega
      have h0ltS : 560 * j < S := by omega
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 279) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 279) h2) S)) (560 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h1 279) h1) (560 * j + x) := by
        rw [bit_or, bit_up]; simp [Nat.not_le_of_gt hltS]
      have rhs_iff : Bit h (560 * j) ↔ Bit h1 (560 * j) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]; simp [Nat.not_le_of_gt h0ltS]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h1 j x hh1_sub hjn hx
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 560 * j := Nat.mul_le_mul_left 560 (by omega)
      have hleS : S ≤ 560 * j + x := by omega
      have h0leS : S ≤ 560 * j := hSne
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 279) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 279) h2) S)) (560 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h2 279) h2) (560 * (j - 2 ^ n) + x) := by
        rw [bit_or, bit_up]
        have hnone : ¬ Bit (Nat.sub (Nat.shiftLeft h1 279) h1) (560 * j + x) :=
          fun hb => Nat.not_lt_of_le hleS (bit_lt_bound h1sub_lt hb)
        simp only [hnone, false_or, hleS, true_and]
        rw [show 560 * j + x - S = 560 * (j - 2 ^ n) + x by rw [Nat.mul_sub_left_distrib]; omega]
      have rhs_iff : Bit h (560 * j) ↔ Bit h2 (560 * (j - 2 ^ n)) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]
        have hnone : ¬ Bit h1 (560 * j) := fun hb => Nat.not_lt_of_le h0leS (bit_lt_bound h1lt hb)
        simp only [hnone, false_or, h0leS, true_and]
        rw [show 560 * j - S = 560 * (j - 2 ^ n) by rw [Nat.mul_sub_left_distrib]]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h2 (j - 2 ^ n) x hh2_sub hj2 hx
/-- Keep the higher-priority candidates in each lane that has any.
Else retain the other candidates in that lane. The outer intersection
makes the subset property independent of how the priorities are computed. -/
private def favor (g M pool priority : Nat) : Nat :=
  let flags := Nat.land (diffuse 9 (Nat.land pool priority)) (tiles g 1)
  let full := Nat.sub (Nat.shiftLeft flags 279) flags
  Nat.land pool (Nat.lor priority (Nat.xor M full))

/-- Prefer the central interval [85,194) when breaking ties. -/
private def band (g : Nat) : Nat := tiles g 0x3ffffffffffffffffffffffffffe000000000000000000000

def pickMask (g M : Nat) (s : Nat × Nat) : Nat :=
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => twoBlue17At M u s.2 d) 17 0
  let m2 := firstPerLane g M (favor g M pool2 (band g))
  let mu := firstPerLane g M (favor g M u (band g))
  let has2 := Nat.land (diffuse 9 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 279) has2
  Nat.lor m2 (Nat.land mu (Nat.xor M full2))
lemma pickMask_sub_M {N g : Nat} (s : Nat × Nat) {i : Nat}
    (h : Bit (pickMask g (tiles g (low N)) s) i) : Bit (tiles g (low N)) i := by
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => twoBlue17At M u s.2 d) 17 0
  have hu_sub : ∀ k, Bit u k → Bit M k := fun _ hk => (bit_and.mp hk).1
  have hp_sub : ∀ k, Bit pool2 k → Bit M k := fun k hk =>
    hu_sub k (gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) hk)
  rcases bit_or.mp h with hm2 | hmu
  · exact hp_sub i (bit_and.mp (firstPerLane_sub hm2)).1
  · exact hu_sub i (bit_and.mp (firstPerLane_sub (bit_and.mp hmu).1)).1
lemma pickMask_props {N g : Nat} (hN : N ≤ 279) (s : Nat × Nat) :
    let M := tiles g (low N)
    let mask := pickMask g M s
    Masked N g mask ∧ mask < 2 ^ (560 * 2 ^ g) ∧
    ∀ j y z, j < 2 ^ g → y < N → z < N → AtBit j mask y → AtBit j mask z → y = z := by
  dsimp only
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => twoBlue17At M u s.2 d) 17 0
  let m2 := firstPerLane g M (favor g M pool2 (band g))
  let mu := firstPerLane g M (favor g M u (band g))
  let has2 := Nat.land (diffuse 9 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 279) has2
  have hMlt : M < 2 ^ (560 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  have hu_lt : u < 2 ^ (560 * 2 ^ g) := lt_of_le_of_lt Nat.and_le_left hMlt
  have hp_le : pool2 ≤ u := le_of_sub_bits (fun _ h => gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) h)
  have hp_lt : pool2 < 2 ^ (560 * 2 ^ g) := lt_of_le_of_lt hp_le hu_lt
  have hmask_le : pickMask g M s ≤ M := le_of_sub_bits (fun _ h => pickMask_sub_M s h)
  have hmask_lt : pickMask g M s < 2 ^ (560 * 2 ^ g) := lt_of_le_of_lt hmask_le hMlt
  have hmasked : Masked N g (pickMask g M s) :=
    fun j x hj hxlo hxhi h => masked_M N g hN j x hj hxlo hxhi (pickMask_sub_M s h)
  refine ⟨hmasked, hmask_lt, fun j y z hj hy hz hby hbz => ?_⟩
  have has2_sub : ∀ i, Bit has2 i → Bit (tiles g 1) i := fun _ hi => (bit_and.mp hi).2
  by_cases hhas : Bit has2 (560 * j)
  · have hf_y : Bit full2 (560 * j + y) :=
      (bit_shl_sub_self g has2 j y has2_sub hj (by omega)).mpr hhas
    have hf_z : Bit full2 (560 * j + z) :=
      (bit_shl_sub_self g has2 j z has2_sub hj (by omega)).mpr hhas
    have hmy : AtBit j M y := (tile_bit g (low_lt_512 hN) hj (by omega)).mpr (bit_low.mpr hy)
    have hmz : AtBit j M z := (tile_bit g (low_lt_512 hN) hj (by omega)).mpr (bit_low.mpr hz)
    have hxory : ¬ Bit (Nat.xor M full2) (560 * j + y) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (560 * j + y) = true from hmy, show full2.testBit (560 * j + y) = true from hf_y]
      decide
    have hxorz : ¬ Bit (Nat.xor M full2) (560 * j + z) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (560 * j + z) = true from hmz, show full2.testBit (560 * j + z) = true from hf_z]
      decide
    have hm2y : AtBit j m2 y := (bit_or.mp hby).elim id (fun h => False.elim (hxory (bit_and.mp h).2))
    have hm2z : AtBit j m2 z := (bit_or.mp hbz).elim id (fun h => False.elim (hxorz (bit_and.mp h).2))
    exact firstPerLane_uniq (by omega) (lt_of_le_of_lt Nat.and_le_left hp_lt) hj hy hz hm2y hm2z
  · have hno_m2 : ∀ w < 512, ¬ Bit m2 (560 * j + w) := by
      intro w hw hm2w
      apply hhas
      apply bit_and.mpr
      refine ⟨(diffuse_bit 9 m2 (560 * j)).mpr ⟨w, by simpa using hw, hm2w⟩, ?_⟩
      exact (tile_bit g (Nat.one_lt_two_pow (by decide)) hj (by decide : 0 < 560)).mpr (by simp [Bit] : Bit 1 0)
    have hmuy : AtBit j mu y :=
      (bit_or.mp hby).elim (fun h => False.elim (hno_m2 y (by omega) h)) (fun h => (bit_and.mp h).1)
    have hmuz : AtBit j mu z :=
      (bit_or.mp hbz).elim (fun h => False.elim (hno_m2 z (by omega) h)) (fun h => (bit_and.mp h).1)
    exact firstPerLane_uniq (by omega) (lt_of_le_of_lt Nat.and_le_left hu_lt) hj hy hz hmuy hmuz
def splitLanes (g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let mask := pickMask g M s
  let off := Nat.shiftLeft 560 g
  (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 off),
   Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) off))
lemma splitLanes_sound {N g : Nat} (hN : N ≤ 279) {c : Nat → Bool} {s : Nat × Nat} {j : Nat}
    (hj : j < 2 ^ g) (hs : StateOk N g j c s) (hms1 : Masked N g s.1) (hms2 : Masked N g s.2)
    (h1lt : s.1 < 2 ^ (560 * 2 ^ g)) (h2lt : s.2 < 2 ^ (560 * 2 ^ g)) :
    let sp := splitLanes g (tiles g (low N)) s
    ∃ j', (j' = j ∨ j' = j + 2 ^ g) ∧ j' < 2 ^ (g + 1) ∧ StateOk N (g + 1) j' c sp := by
  dsimp only [splitLanes]
  set M := tiles g (low N)
  set mask := pickMask g M s
  set off := 560 * 2 ^ g
  have hoff : Nat.shiftLeft 560 g = off := tiles_shift_eq g
  obtain ⟨hmask_m, hmask_lt, hmask_uniq⟩ := pickMask_props hN s
  have hs1m_lt : Nat.lor s.1 mask < 2 ^ off := Nat.or_lt_two_pow h1lt hmask_lt
  have hs2m_lt : Nat.lor s.2 mask < 2 ^ off := Nat.or_lt_two_pow h2lt hmask_lt
  have hs1'_lt : Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 560 g)) < 2 ^ (560 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 560 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le hs1m_lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right h1lt (Nat.two_pow_pos _)
  have hs2'_lt : Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 560 g)) < 2 ^ (560 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 560 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le h2lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right hs2m_lt (Nat.two_pow_pos _)
  have hm_lor : ∀ a b, Masked N g a → Masked N g b → a < 2 ^ off → b < 2 ^ off →
      Masked N (g + 1) (Nat.lor a (Nat.shiftLeft b (Nat.shiftLeft 560 g))) := by
    intro a b ha hb halt _ k x hk hxlo hxhi hkx
    rw [hoff] at hkx
    rcases bit_or.mp hkx with hL | hR
    · have hklt : k < 2 ^ g := by
        by_contra hge
        have hkle : off ≤ 560 * k := Nat.mul_le_mul_left 560 (by omega)
        exact Nat.not_lt_of_le (by omega) (bit_lt_bound halt hL)
      exact ha k x hklt hxlo hxhi hL
    · obtain ⟨hle, hbb⟩ := bit_up.mp hR
      have hkge : 2 ^ g ≤ k := by
        by_contra hlt
        have : 560 * k + x < off := by omega
        omega
      have hk' : k - 2 ^ g < 2 ^ g := by rw [Nat.pow_succ] at hk; omega
      have hsub_eq : 560 * k + x - off = 560 * (k - 2 ^ g) + x := by rw [Nat.mul_sub_left_distrib]; omega
      rw [hsub_eq] at hbb
      exact hb (k - 2 ^ g) x hk' hxlo hxhi hbb
  have hms1' : Masked N (g + 1) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 560 g))) :=
    hm_lor (Nat.lor s.1 mask) s.1 (masked_or hms1 hmask_m) hms1 hs1m_lt h1lt
  have hms2' : Masked N (g + 1) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 560 g))) :=
    hm_lor s.2 (Nat.lor s.2 mask) hms2 (masked_or hms2 hmask_m) h2lt hs2m_lt
  have h_lo_1 : ∀ x < N, AtBit j (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 560 g))) x ↔
      AtBit j s.1 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 560 * j + x < off := by omega
    simp only [Nat.not_le_of_gt hlt, false_and, or_false, AtBit]
    exact bit_or
  have h_lo_2 : ∀ x < N, AtBit j (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 560 g))) x ↔
      AtBit j s.2 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 560 * j + x < off := by omega
    simp [Nat.not_le_of_gt hlt, AtBit]
  have h_hi_1 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 560 g))) x ↔
      AtBit j s.1 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 560 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit (Nat.lor s.1 mask) (560 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound hs1m_lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 560 * (j + 2 ^ g) + x - off = 560 * j + x by rw [Nat.mul_add]; omega]
    rfl
  have h_hi_2 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 560 g))) x ↔
      AtBit j s.2 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 560 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit s.2 (560 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound h2lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 560 * (j + 2 ^ g) + x - off = 560 * j + x by rw [Nat.mul_add]; omega]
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
-- Split cells in order of decreasing frequency. A short index
-- names the most common cells. The last 8 indices also take four
-- more bits. Soundness of the case split holds for every cell.
def choices : Nat := 0x9c2412000585dea078206422157fc1c1e0c8541820f78284a10161286c400e0a09e001f7ec09f61a0ebe046187f3cdca217cbc450fa782705afc0f0c45e3a0e099dee91a889daeb7a3b856e373b8864331b8b1be2e7638482dd14bd8bef2120e454cf4936c7aea228fc703b66b5c60e86434486586c12dccda478d1ace03d8f174496993dc8556ab714868250d9a85a5e9213e9b60a78a250222149ab95c15d68463b97480d93231d127869328a6bf443792ea55018098c9319a5a0cc21300d85257158e49a58319326a2c9d1868b3e244ccad599793ac5273087c985baa4ec6236af9624733ad988ab539b8e25b2a2855eb23d1c10ca665b38cabc3f971587530ad4e6bb

def indexOf (a : Nat) : Nat := Nat.land (Nat.shiftRight a 1) 127

def splitCell (a : Nat) : Nat :=
  let i := indexOf a
  let j := if Nat.ble 120 i then Nat.add i (Nat.mul 8 (Nat.land (Nat.shiftRight a 8) 15)) else i
  Nat.land (Nat.shiftRight choices (Nat.mul j 9)) 511

def nextCode (a : Nat) : Nat :=
  Nat.shiftRight a (if Nat.ble 120 (indexOf a) then 12 else 8)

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
      let off := Nat.mul 560 l.size
      ⟨Nat.add l.size r.size, joinBits off l.red r.red,
        joinBits off l.blue r.blue, r.tailCode⟩
lemma collect_cover {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} :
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
          have hlt : 560 * j + x < 560 * l.size := by dsimp only [l] at *; omega
          exact hfrj x hx ((join_lo hlt).mp hrx)
        · intro x hx hbx
          have hlt : 560 * j + x < 560 * l.size := by dsimp only [l] at *; omega
          exact hfbj x hx ((join_lo hlt).mp hbx)
      | false =>
        have fb' : Fact N c false 0 (Nat.lor s.2 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fb x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h l.tailCode (s.1, Nat.lor s.2 bit) fr fb' with
          ⟨hrpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_right _ hrpos, l.size + j, Nat.add_lt_add_left hj l.size, ?_, ?_⟩
        · intro x hx hrx
          have hle : 560 * l.size ≤ 560 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 560 * (l.size + j) + x - 560 * l.size = 560 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hrx
          rw [hsub] at this
          exact hfrj x hx this
        · intro x hx hbx
          have hle : 560 * l.size ≤ 560 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 560 * (l.size + j) + x - 560 * l.size = 560 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hbx
          rw [hsub] at this
          exact hfbj x hx this
    · dsimp only [leaf]
      exact ⟨by decide, 0, by decide, fr, fb⟩
def ClosedState (N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False
lemma active_step {off a j k : Nat} (hk : j = k ∨ j = k + off)
    (h1 : Bit a (560 * k)) :
    Bit (Nat.lor a (Nat.shiftLeft a (560 * off))) (560 * j) := by
  rw [bit_or, bit_up]
  rcases hk with rfl | rfl
  · exact Or.inl h1
  · refine Or.inr ⟨by rw [Nat.mul_add]; omega, ?_⟩
    rwa [show 560 * (k + off) - 560 * off = 560 * k by rw [Nat.mul_add]; omega]
lemma branch {N : Nat} {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState N (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState N (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState N s := by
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


lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 279 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 279 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 279 s :=
  branch p h1 h2

lemma one_bit {p x : Nat} (h : Bit (Nat.shiftLeft 1 p) x) : x = p := by
  obtain ⟨hle, hb1⟩ := bit_up.mp h
  have : x - p = 0 := by
    cases hd : x - p with
    | zero => rfl
    | succ m =>
      have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
      simp [Nat.testBit_succ] at hb1'
  omega
lemma fact_bit {c : Nat → Bool} {v : Bool} {a p : Nat} (ha : Fact 279 c v 0 a) (hp : c p = v) :
    Fact 279 c v 0 (Nat.lor a (Nat.shiftLeft 1 p)) := by
  intro x hx h
  rcases bit_or.mp h with h | h
  · exact ha x hx h
  · have hxp : x = p := one_bit (by simpa using h)
    rw [hxp]; exact hp
lemma fact_zero {c : Nat → Bool} {v : Bool} : Fact 279 c v 0 0 := by
  intro x _ h
  simp [AtBit, Bit] at h
lemma not_goal {c : Nat → Bool}
    (havoid : ∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) : ¬ Goal 279 c := by
  rintro ⟨b, a, d, hd, hbd, hap⟩
  refine havoid b a d hd hbd fun t ht => hap ⟨t, ?_⟩ ht
  cases b <;> simp at ht <;> omega


def prescribed (c : Nat → Bool) (l : List (Nat × Bool)) : Prop :=
  ∀ p ∈ l, c p.1 = p.2

def mask (b : Bool) : List (Nat × Bool) → Nat
  | [] => 0
  | (p, v) :: rest => if v = b then Nat.lor (mask b rest) (Nat.shiftLeft 1 p) else mask b rest

theorem mask_fact {c : Nat → Bool} {l : List (Nat × Bool)} (hl : prescribed c l) (b : Bool) :
    Fact 279 c b 0 (mask b l) := by
  induction l with
  | nil => exact fact_zero
  | cons head tail ih =>
    obtain ⟨p, v⟩ := head
    have hTail : prescribed c tail := fun q hq => hl q (List.mem_cons_of_mem _ hq)
    by_cases he : v = b
    · have hp : c p = b := (hl (p, v) (List.mem_cons_self ..)).trans he
      simpa only [mask, if_pos he] using fact_bit (ih hTail) hp
    · simpa only [mask, if_neg he] using ih hTail

theorem close_prescribed {c : Nat → Bool} {l : List (Nat × Bool)} (hl : prescribed c l)
    (hn : ¬ Goal 279 c) (hc : ClosedState 279 (mask true l, mask false l)) : False :=
  hc c hn (mask_fact hl true) (mask_fact hl false)

theorem opposite {x y : Bool} (h : x ≠ y) : y = !x := by
  cases x <;> cases y <;> simp_all


-- After each propagation pass, repack the lanes that have not closed yet.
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
      let off := Nat.shiftLeft 560 g
      let keep := low off
      let l := compact g (Nat.land a keep) (Nat.land s.1 keep, Nat.land s.2 keep)
      let r := compact g (Nat.shiftRight a off) (Nat.shiftRight s.1 off, Nat.shiftRight s.2 off)
      ⟨Nat.add l.count r.count, joinBits (Nat.mul 560 l.count) l.red r.red,
        joinBits (Nat.mul 560 l.count) l.blue r.blue⟩

private lemma nonzero_mask {a i : Nat} (h : Bit a i) : Nat.beq a 0 = false := by
  cases e : Nat.beq a 0 with
  | false => rfl
  | true =>
    have hz := Nat.beq_eq.mp e
    simp [hz, Bit] at h

private lemma compact_cover {c : Nat → Bool} :
    ∀ (g a : Nat) (s : Nat × Nat) (j : Nat),
      j < 2 ^ g → Bit a (560 * j) →
      Fact 279 c true j s.1 → Fact 279 c false j s.2 →
      ∃ k < (compact g a s).count, Fact 279 c true k (compact g a s).red ∧
        Fact 279 c false k (compact g a s).blue := by
  intro g
  induction g with
  | zero =>
    intro a s j hj ha hr hb
    rw [compact, nonzero_mask ha]
    exact ⟨j, by simpa using hj, hr, hb⟩
  | succ g ih =>
    intro a s j hj ha hr hb
    let off := Nat.shiftLeft 560 g
    let keep := low off
    let l := compact g (Nat.land a keep) (Nat.land s.1 keep, Nat.land s.2 keep)
    let r := compact g (Nat.shiftRight a off) (Nat.shiftRight s.1 off, Nat.shiftRight s.2 off)
    have hoff : off = 560 * 2 ^ g := tiles_shift_eq g
    rw [compact, nonzero_mask ha]
    change ∃ k < l.count + r.count, Fact 279 c true k (joinBits (560*l.count) l.red r.red) ∧
      Fact 279 c false k (joinBits (560*l.count) l.blue r.blue)
    by_cases hleft : j < 2 ^ g
    · have ha' : Bit (Nat.land a keep) (560*j) := bit_and.mpr ⟨ha, bit_low.mpr (by omega)⟩
      obtain ⟨k,hk,hfr,hfb⟩ :=
        ih _ (Nat.land s.1 keep, Nat.land s.2 keep) j hleft ha' (fact_and_left hr) (fact_and_left hb)
      change k < l.count at hk
      refine ⟨k, by omega, ?_, ?_⟩
      · intro x hx h
        exact hfr x hx ((join_lo (by omega : 560*k+x < 560*l.count)).mp h)
      · intro x hx h
        exact hfb x hx ((join_lo (by omega : 560*k+x < 560*l.count)).mp h)
    · let j' := j - 2 ^ g
      have hj' : j' < 2 ^ g := by
        rw [Nat.pow_succ] at hj
        dsimp [j']
        omega
      have hshift (x : Nat) : 560*j' + x + off = 560*j + x := by
        dsimp [j']
        omega
      have ha' : Bit (Nat.shiftRight a off) (560*j') :=
        bit_down.mpr (by simpa only [Nat.add_zero] using (hshift 0).symm ▸ ha)
      have shiftFact {v : Bool} {m : Nat} (hf : Fact 279 c v j m) :
          Fact 279 c v j' (Nat.shiftRight m off) := by
        intro x hx h
        have hx' := bit_down.mp h
        change Bit m (560*j'+x+off) at hx'
        rw [hshift] at hx'
        exact hf x hx hx'
      obtain ⟨k,hk,hfr,hfb⟩ := ih _ (Nat.shiftRight s.1 off, Nat.shiftRight s.2 off) j' hj' ha'
        (shiftFact hr) (shiftFact hb)
      change k < r.count at hk
      refine ⟨l.count+k, by omega, ?_, ?_⟩
      · intro x hx h
        have hc := (join_hi (by omega : 560*l.count ≤ 560*(l.count+k)+x)).mp h
        exact hfr x hx (by
          change Bit r.red (560*(l.count+k)+x-560*l.count) at hc
          rwa [show 560*(l.count+k)+x-560*l.count = 560*k+x by omega] at hc)
      · intro x hx h
        have hc := (join_hi (by omega : 560*l.count ≤ 560*(l.count+k)+x)).mp h
        exact hfb x hx (by
          change Bit r.blue (560*(l.count+k)+x-560*l.count) at hc
          rwa [show 560*(l.count+k)+x-560*l.count = 560*k+x by omega] at hc)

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

private def active (g n : Nat) : Nat := Nat.land (tiles g 1) (low (Nat.mul 560 n))

private lemma active_bit {g n j : Nat} (hj : j < 2 ^ g) (hn : j < n) :
    Bit (active g n) (560*j) := by
  refine bit_and.mpr ⟨?_, bit_low.mpr (Nat.mul_lt_mul_of_pos_left hn (by decide : 0 < 560))⟩
  exact (tile_bit g (Nat.one_lt_two_pow (by decide)) hj (by decide : 0 < 560)).mpr
    (by simp [Bit] : Bit 1 0)

private def unresolved (a : Nat) (s : Nat × Nat) : Nat :=
  Nat.land a (Nat.xor a (diffuse 9 (Nat.land s.1 s.2)))

private lemma unresolved_bit {g j c a s} (hj : j < 2 ^ g) (hs : StateOk 279 g j c s)
    (ha : Bit a (560 * j)) : Bit (unresolved a s) (560 * j) := by
  apply bit_and.mpr
  refine ⟨ha, ?_⟩
  unfold Bit
  rw [testBit_xor', show a.testBit (560 * j) = true from ha]
  cases eq : (diffuse 9 (Nat.land s.1 s.2)).testBit (560 * j) with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨x, hx, hb⟩ := (diffuse_bit 9 (Nat.land s.1 s.2) (560 * j)).mp eq
    obtain ⟨hr, hb⟩ := bit_and.mp hb
    have hlt : x < 279 := by
      by_contra! h
      exact hs.2.2.1 j x hj h (by omega) hr
    exact Bool.noConfusion ((hs.1 x hlt hr).symm.trans (hs.2.1 x hlt hb))

private def clipped (g : Nat) (r b : Nat) : Nat × Nat :=
  let M := tiles g (low 279)
  (Nat.land r M, Nat.land b M)

private lemma clip_sound {c : Nat → Bool} {g j r b : Nat}
    (hr : Fact 279 c true j r) (hb : Fact 279 c false j b) :
    StateOk 279 g j c (clipped g r b) := by
  have hM := tiles_bound g (low_lt_512 (by decide : 279 ≤ 279))
  exact ⟨fact_and_left hr, fact_and_left hb, masked_and_M (by decide),
    masked_and_M (by decide), land_lt_of_lt hM, land_lt_of_lt hM⟩

private def trail : List Nat → Nat → Nat → (Nat × Nat) → Bool
  | [], _, _, _ => false
  | fuel :: tail, g, a, s =>
    let t := advance (tiles g (low 279)) fuel s
    let a' := unresolved a t
    match Nat.beq a' 0 with
    | true => true
    | false =>
      let z := compact g a' t
      let g' := width z.count
      let u := active g' z.count
      trail tail (Nat.add g' 1) (Nat.lor u (Nat.shiftLeft u (Nat.shiftLeft 560 g')))
        (splitLanes g' (tiles g' (low 279)) (clipped g' z.red z.blue))

private lemma trail_sound {c : Nat → Bool} (hn : ¬ Goal 279 c) :
    ∀ (rounds : List Nat) (g a : Nat) (s : Nat × Nat) (j : Nat),
      j < 2 ^ g → StateOk 279 g j c s → Bit a (560 * j) →
      trail rounds g a s = true → False := by
  intro rounds
  induction rounds with
  | nil =>
    intro g a s j hj hs ha h
    simp [trail] at h
  | cons fuel rounds ih =>
    intro g a s j hj hs ha h
    let t := advance (tiles g (low 279)) fuel s
    let a' := unresolved a t
    let z := compact g a' t
    let g' := width z.count
    let u := active g' z.count
    have ht : StateOk 279 g j c t := advance_sound (by decide) hj hn fuel s hs
    have ha' : Bit a' (560 * j) := unresolved_bit hj ht ha
    obtain ⟨k, hk, hfr, hfb⟩ := compact_cover g a' t j hj ha' ht.1 ht.2.1
    change k < z.count at hk
    have hk' : k < 2 ^ g' := lt_of_lt_of_le hk (width_ge z.count)
    have hclip : StateOk 279 g' k c (clipped g' z.red z.blue) := clip_sound hfr hfb
    obtain ⟨k', hk'', hbound, hst⟩ :=
      splitLanes_sound (by decide) hk' hclip hclip.2.2.1 hclip.2.2.2.1
        hclip.2.2.2.2.1 hclip.2.2.2.2.2
    have hact := active_step hk'' (active_bit hk' hk)
    rw [← tiles_shift_eq] at hact
    change (match Nat.beq a' 0 with | true => true | false => _) = true at h
    rw [nonzero_mask ha'] at h
    exact ih _ _ _ _ hbound hst hact h

private def rejectFast (g h code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (Nat.add h 1) code s
  (Nat.ble z.size (Nat.shiftLeft 1 g)) &&
    trail [3, 2, 2, 2, 2, 2, 2, 2, 5] g (active g z.size) (clipped g z.red z.blue)

private lemma rejectFast_sound {g h code : Nat} {s : Nat × Nat}
    (hchk : rejectFast g h code s = true) : ClosedState 279 s := by
  intro c hn fr fb
  obtain ⟨hz, htrail⟩ := Bool.and_eq_true_iff.mp hchk
  let z := collect (h + 1) code s
  have hsize : z.size ≤ 2 ^ g := by
    have hshift : z.size ≤ Nat.shiftLeft 1 g := Nat.ble_eq.mp hz
    simpa [Nat.shiftLeft_eq] using hshift
  obtain ⟨_, j, hj, hfr, hfb⟩ :=
    collect_cover (by decide : 279 ≤ 279) (h+1) code s fr fb
  change j < z.size at hj
  have hj' : j < 2 ^ g := lt_of_lt_of_le hj hsize
  exact trail_sound hn [3, 2, 2, 2, 2, 2, 2, 2, 5] _ _ _ j hj' (clip_sound hfr hfb) (active_bit hj' hj) htrail

private theorem k (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast g h code s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
theorem closed0 : ClosedState 279 (0x40020008500000000000000000000000000000000, 0x20459642a00810000000000000000000000000000) :=
  (br 182
(br 151
(br 84
(br 113
(br 166
(k 5 8 0x3195f4d6618f7484633991f962e5a922e600e956e76cb83244c6b511)
(br 206
(k 6 9 0x3b981e3fbcec844efb808f30e3cc8ad8c2d936e2cb40b62c81bfbed0137f65ee459fcfcc0f9a7c903da2f720cef0c3fec98c8305cba7)
(k 7 11 0x49a77f169b608b6ca5229ba83dbdf1e310f34170858cdd57a33a46ed1807c61e4f9107974e7faea439974e044c5b7861e6d4c6731336c6da1a9f8cb36dd18dbcb4f97536418b6e9c3cecdaca9ba31630146202ede5bfafa81ea0507ba4860ef0d974e2d842311962f7a7dbc30b44d3e410d9e0c922d8b0b5d26c879b6862398cb73b20c2f521cba77f0ff)))
(br 115
(k 7 12 0x10e138fd0cfb213e302bb98ae778e26bf60196743168871b0e2042fd9531e0db462b9f197239c8932771fa27d211671bfb3ec9220e124321f6db1ce0c4e6c4db641c6f915c0b460c926e49911f4adf276265ea184865b5a1d9ccab3a5bc44f974aae541a6da1ba80e438d2348d95086cf9622adc83573b7f37)
(k 8 12 0x530af8984d8982947b21e28f645a0bc5460398889020af47bb96fa65ed9ba1986e12d41c0ce1a34ab753719c8f191241f5192ccc736a4c7b9ff8ce492be2853826da8c19065257cc44dcce910ca71b88813a3575fb1d2b628c44a363a704375ab371f3026b59509f21ff020e547ce16ab9d8868f730fd0fec2e11c77ba1d8c5b692538a837c1514f90ed7c3b05cc68ca4490a4b6a70922623d3c5b19a2372d9a22f7a7110e6cb5b8f11ab620445b74e37432f109)))
(br 91
(k 8 12 0x4406dbb64135fef03f4366e7beb40f0dfb7defe8d16f4e6cd98d967db030a4d8afc4d7d6cb4d906db66e860876c5f3701fb8660b3f78b918be80fad8af8356c17999cfd4768e26e639b451a871cc5fd13f5045660d7f0ef3b990fd31c16d2866e6b40cab3998e0230dd23ea0fa80b1f2c21051c7676f47072171f507f6171f5c32b41117a308e171f507312653e1bc480783759456c0f3473b09)
(br 77
(k 6 8 0x3fd696c1b8d370b66e3b61c8948c68780ad9ef2d07626219b8db432b42fa34e1d3cba26da1ad848879107e82d75ad0b5b39a6c835fc12276be26d9d103)
(br 63
(k 8 12 0x2b4d90db6cdc371b2cfde00fbaab630289969de36dd44707e8bebf5bc3370c61f502be83b02f081d6cab471373091d9e1569b227a8fd41fae60e39893a203c6898194e1116e3cab29c65b3aded9cd0c46b39c66f73070902f109d38dfb35a56e68db2d5387904416d765fc37219b7b207ceb2f1010872cdb49a7d101137af2db84960f288e65a1b3ed87f6107975ed5fa9f9754bf538d822b3086cfb7b2b61b9b60d45be8d903eda39b60d5b732b)
(br 124
(k 6 8 0xe969ad0b5e969373bc5a246d4f230a6d6dcc4c1bd17a2266cc681823c23522fdd2e88986fd15b09)
(k 8 11 0x348df561e61b1f51b6e669f4de768071b6e398e6150db7883d97d8bd30871a20edda4de1a7750620da6dc0915842020086ca306df7e10804dd8320df469498b810871a0ac07c23f96c438d2f10d20436d98b2345b95ad96ed251ecf6888d9030c21e600f64c7735ff0f502407563184434d2b0ee812738f1cdb246b64442b39c7c1d9868ec80a83375062a6f5b2b16d0c3bdfeb46cbfad96847dd086cea5210bcc074f110d9c5ba58373db))))))
(br 166
(br 124
(br 96
(k 6 10 0x54f31a6d47e6f0c60b87f838570def97d980a58803b16f9162df3bb8267162722a1b7d16d0a34e08b64e34c587d3f27f8032fd2f70a452be85caf70ff3f8bb111)
(k 8 12 0x91fad83705039681a03adb982da70225dac5f705cc4b5da143fbf0148f3fb15b07e960fd2c031fd88683b17eed4fd6c5f32d98362e6309be0db1beadc428298524b49c4c1be173f58a7f93a9c8b608b57d2493968c15f309ec5cc731961209b997e823d616da96a17a9623f616fda977e267eb652668099fa5ad82db98980a29ef16ddacd3fb106aa4e6d6936612942e63dd23c96026f5b8569))
(br 188
(br 84
(k 8 13 0x1ba1827420269c2d8480d133ad086e87dbbe2d82f175a1b5086a18ff0ac065e200626fe667e16303f4e3547c12b60ce37df22c7fc78611463c6ea870a3f8ac4b67086e5e25214946dfe00747638200e8cc44c018f988b8260d7b80f7df19f90dd3f25e2eae606e3f8ff430351fe063985b854303100eea983c6e008c514241301ade70a065e21fcfe2862f9982fe2e600e1b624303e110ce76382e57e51f9063ca219cc1d3ec17f380a2e52b7d5c7fc07ddf79cae31452440f52de54b7df7f03a38d)
(br 114
(k 7 10 0xea58c68263ea36c47089dde087a91a5d8a7045d87aaacab07af18ebbb2d97880e5b12542ebbbe175ed182ab5f323426fe27516e1407469822607abadd87de1178948691ae31da7ea0344c7ee248d58c882a46a1c278342355631a019145e2e1757d8b)
(k 7 11 0x5b0061ea58a162e340d3481a5090fb56eac3faed6342a70370903400916ee2cfdfc459fd8c68d8ed5b050d5a7c43fc01229a78dfe9c4887f85285e30621fe006178d6c244bc77d12224c4061fe428a78fb43f0feec7f5dac44e84344303fc43957f162061ea3759ca1bb26c4350ddbf92b83da2d8b7822dbf882f7e12d87e364f97f0a1dde1006d62f72f1b10d8db7)))
(br 180
(br 134
(k 6 9 0x138354e138b54e521ace64e00e3c2f54b23ec4e61a50d389801319621fe0e2283dcbc509f8b427736b8d)
(br 114
(k 7 11 0x156187742f832ac4cb59845f073fadea14a319cb58a86352b5b38064501d3ec3dd7fc5707b81507bb5b7f8d24ff02e570730f486b750f0f503deac2f03fe7ac757830ff0a60043c44d9c3760dbe26ae3c8022f290344e2631e0c1e6257b4a50f5eb750f78f)
(k 7 10 0x6ea0cbc6ead9bb1ad62956cd31e50d594e8d0267eb6286c5a4158fd6cd21bd60e354faa11ece57a1ab0f307dc0ff6f907b80fc043ff7c8fc7570010ffa7478a8a641d280ca531b7c94a23e660c54a523f1d5c451071a061eebfe05e1ea17ee9431fbe07fe6445a503d568f6e80b580304c5edea8f99830f127)))
(br 212
(k 8 12 0x871a2187b8438d1bb70cd8f03dc3e6c17d73086737d1b01700d8d8e1fe0dbebf80643ed00e121aec40c5b438db70d02ae61fcb43f398b6346c07ea45ce3c3040c3c41f81c3dc6707ba7d8d558c69622782e6fb1607ce2ccb3199663150079601b187baff86eafea184fb5f700f2cc6bfe366594a91165be7e3ba0b634e7161e206c3f0f706c370f7294313ec3e609e0b9c78a5214189952819877c210843fc3f4307e5a158b6d44d5c46818fe4f90ff0c3729430f7b727)
(br 220
(br 84
(k 7 10 0xe615c7df7c570a9d80d9485786873f4a0bf50d420fbb9b1817011cf4a766314bbe1e21782e1fe2960dbe10b7ba18c60ec5c8f51efda89ab80638ca46f80e1a187bdb8b26318c6121e08c6bfedf265806c621db886e61ee07e2b2bee015ac439652ef8788731687f94e964186e5fd1fcc68370f5c3431b7d)
(k 8 12 0x5b0fe27e5ea509a6c4031f94866c787dc3c6ac0c62696bb58d085889d0c784ba121be8d87e8d3a982b51316c03228620efa5ea85000b7aa499b1eb603be94b98b16907ecfab63490fb425aecdf0bd889d083f792d8b63c8fe2867e5ea2d9486b7f8501c036bb18db71aa92048c26342eabe8fa21c689742363f8920f70de187e2d21c69daa12844c793fc6dd8577f46c28091fcb6d4529d8160c436b29b7a7))
(k 6 8 0xab0fb81ee310ed3f4b0603ee1eee6de398e61ea830eae716fa1f8b6262844eec7f2dc287e01899384e7f1256ca6dc32df57fc7d0f3284de08a4f86297d1b00a15b5a486c430f7b7a7))))))
(br 171
(br 169
(k 7 10 0x110ddc107b9b891ed1395a122202a0f73ddb07bc61e8488c48b91f903f22a7a03fd442bba05502d503f4e72a7a6d9cf744405d48903f6d5fb7375220fc9c04ee97e9ba8e4c87add5191952043fb1f76e94a7a020feec9f25f89118d)
(br 181
(br 188
(k 6 8 0x4bc5c66e004bc403a38d0b71a695f11b760a842878d4c08395f89013d0e746428084e10c18853fb01372943eab201a84a173491cc3f09dcc4c2d9c9621b1a695fdd)
(k 7 11 0x9e0d7c89810065fad0d2beb6a1dd107020078d730d53801abc18beab24fba20c542742c5bac4f120c542d8b75948837f920cdabfe0af061bbb1abefa09d7c5f1487f81a8103f392b86db57e34a50b8aedad36e0de55121cca524c12485f04f2aef5f507fc3fd44010b4f4731ff152900439609253c401e37583db))
(br 157
(k 7 9 0x7886f75020a9ba529fcc6af80090c09babe00707025f5117c6dbc0a82f15f5750a50ad2b20a78c210097884912012053e410ac81f52183009788509cc1c0707471a0a802830ff348839f3a43f1f50fa1a69a5dd8d5f11)
(k 8 11 0xb22cd4a2415db04eea83448d2b25f1117c5f0ff378be2f87f9bca44908b4db87e56c2841a4c080f140f18bc4440183827ed7795a176dd40fae186e0e06304777b53e49cac56d4c28980801b732d6e4e1a774a73485a521fe34a36dc06c3fe35f42891a0ff87f8a94b7af81b8d18df489002531fa006fd173e28d283fea527d12034edf0227ca8cbe5197c895191abe7fce17897d842ecfe247a05524b23ef4a3490a078d23fd3e4a92f11121f50ff21439078d5f011121))))
(br 176
(br 91
(k 8 14 0x5b3983b0d038f0beb247212340636d6c243f886a2dcd4c596590240b1b2c0907d60cdb89472111f4a1cd84ee8ea62ca2417eacb18634fb178a6c7f64da58e673960a5c9b28f07d54d7e439a9b6c6decb39fd912c7390115084024840bb6fe4c80a5f91de0b32dee3bc14e6d4cb1cdb6778695abe0a061ccfc8937f2c02066583ea03dea6a20b706a646843120b4872c6ea9814430316b3344215b5f10e9c6c53a18e639bb88d3f42a1a98733f8e7ba1ab38f0f7)
(br 101
(k 7 11 0x1671e6114a018f0054cbd452a9c2801308be40acb190863a387985f94da3d2c7861470bd4054dbe4530c2a65997e3d7e441a394e6cb32ce7cc591094c472054c057e452816256736960b20ac629a39be62f5428d2409025f1f59f3fb01391523c4246c18835310c0acc2c4fe344581e8af8f2d1a71b0bc00bba9883007743473b38f0f7)
(k 7 10 0x1641ba60862c73bf81006a7665f14c2129b7c8057722dcc5b5f1502f9082da81ab3030059652d99020ff5f53513bc061ef0a0d81b8bd314ab20faa24b203025f0060fc3fc041c1b20e043f5f03d4be3bd442b0767b206f4c0329d16030286a622e04be2f9c8ef5a80e04bea2408434e5f1b058d)))
(br 181
(br 96
(br 188
(k 7 11 0x2cb68af12bea2c97d1283150bd06fa0056cfa004afc25f892101b2fab8a8a707e2f8483009788b6be433e0e62775151aa75ad2d80fb2fe87f93909e8362855c9c07ab9a480f12f284d2032147fd5c57218303c403a510a3feaeb204c6ce6027587ecb1ad2c49cb15b5fdd)
(k 7 12 0x16c7353d0ee8ae2241ff811d2b16d5f57a55c8a1249d8bc58d68beb6a104c95032757ddb7006928306d6441db86e9c42ab9642b8198e43964e2c8590f1c10a906362281d0a4fd88590f16c9ce2c1ba7042b2830872c9d5f4c830ac08e60bfbc6d6eab9f84ffb1035f7d))
(br 106
(k 6 9 0x1f8155bef5f17edc2dc0a48ed3724902be220557d6e2fa486e5f112908f900adaf88157b714f5a2fada486e10a48815b5f1185)
(br 152
(k 6 9 0x1b60d0049c0093d39584593ab7440c3f5569fc0bcec57d6c41eda041d8aa2d7c9cb4116dd080d5b138db6eb195c13d2dfe9ff9d66dbaea9ba47b76bf42795265363ea0dc173)
(k 8 12 0x15c6e45a9e24dd1d5d61a60854af1610d3ac82a60854af162cf5af8590da63591cc049f740a938dc570aace9873895687eb63993afc785a5f15c272d1baaebe1ff6e0e70641912014185a379f176f9c117c2fca89f178905c6b6ff376b4052c007745c2d2f90a0f04576c07ab8d60229402beaebd515c1f53fc491e2d5011fe0c47d088f15279537042c5bac0f44b62d89c27c1735f11))))
(k 8 12 0x7fc781ff6e0fff061fafc7e9a04830bc5c20210a491abe2202a26533647e3ecc2120400adafdb8368056d7e3c0108524ed37102b6be8d1105f8352c794ece14530a53b5f02aef671e2dd7ced2f889094848b5a144c8917c5fdd11451ccbe17e94112f97948e652b6471efb754ae62200a946aad879844a47b5d4690d73244afb36638f440ed4bc7a3aa294ed22575b5f138feb))))))
(br 105
(br 210
(br 181
(br 116
(k 8 13 0x22c047cc178d68191a521d5a206619b90e03e102e3345e3ec6e5e20329a30dc04ebf64231372f10c409cddfc047cc2f174b841fdd51a4793909bc381356ea9560ffd2e1cdc6aacab4cd0ff7564e6eea2672c8b5fd103bb012c86b42ac852dff5a4213febae694e459686eeafe6aafcbe07aa2cb53c5fd11aa9fe17eca5c21f34b010dd9ba5d5829156426e962cefdadbd5164f6a1393c3581a3cf2c09d2dff4366e8d0329627811037f1b5f0d)
(br 96
(k 7 11 0xd87f3fbb039b13a81ea3fd88d9f86936d95bef0ea721d2370f558dd82720dff7a41c6d0c03d5fcffa27a31d41c6ba78dee39750d03176108bc2f858866dbdd4418a78620117b7b8862c8bdd3d3f4444df08e10f18301736a2ae279a2cea13a19b2b61a62332b3d5391f)
(br 106
(k 6 10 0x1443a5d6ad6c375d734ab5b0ee96fe1a309583febae69966b9b868185a5b2fd3c3bbfe9af679a40acf547c0519b4b5bef35413fe6c1cbf294f01c8f93fcdad8f8075aa7816b3cd2d5f)
(br 101
(k 6 9 0x116d903d51c20fe8e4a47efc15ce537c2259482586dfc3409c56c4961bd1035f185d22f8be3fa1b292d)
(k 7 12 0x3929c6c658b46efa65855a8b7b956966e2895cb42c10c9cdc442cc9c3c43632ea05b6c6d8fdf8dc2d979a2c151363eb6088dbfaf9b65b36c7d5f7f17d6edb272d2fc6e2796d7c15696beb65ade12c7f409f6a5b09d2d7cb454a70fabe1a3632520bb37ab7f05137ab0de697e0218f775bb372701b5d6ac7cdc1f5fd10699a0bf7e522bc5a78022895c84295f272d7fd)))))
(br 166
(br 187
(br 153
(k 5 9 0x3f0ac09e64fc2f9394b2da8524319a52ca1ee14b844c09d94595f0d03)
(k 8 10 0xbd1e32a9ddc654323cc2070371a17893a191e610384e871ea9e61490c070b13d9a53842864ebf63282d4faa1f64683c465538798ffaee5581a2d295f086ffa10c3c5f45f49278b0ac4ff058a4b4139780bcd2dc9ddc558ea0b87dd2ca49e3d96d41711eca2cbfeb7e82e59164c48d668beb6425e206c348b092f8ffa86fe108c26e2b67dd0e478bce77c2dc15b3776517b51a5162746972ef0af1e2fdf1dd1e2f172c86818ca05acd2c0d1952cbc13b2c781c65430f73f))
(br 157
(k 5 7 0x31ac8c34339c2eee63b918410bfea18da03c49c84deb38f99)
(k 8 13 0x21cc82eb2571dcc4990623fe8f1ff4850c07ba183d284218c84bc4c908c3637d5902f12917b907ff12995705e778b2181cc457178ae62219aee435dc85e63d23287bf38ae071df72d64c86599578f01d1e3fe90a1d29f80deec9d94d21781e34b92e4ae921782e1f71e9d95c6bb9d710677321a0294b4590c9d94cd6905f6e1fcc82fb70fb5c8680fb2f21c68ff8ca66b487fdcd17dfc34438d2344cc7b287fd994327a50302e2cc840732760d96e925e26484065680cc4b5135761)))
(br 156
(br 157
(k 7 11 0xee162e0b84252dcb1ac844c1807bede0be5bc403234be2dad8f7234ea1e64210c098f2910c0d66646fb79dc5f70fba3dee4111035adf6f05dde240437be90221991e825d6a8899ad8901116838d1131)
(br 172
(k 6 12 0xbf4a0777f2786b459c5a68af8086b01590ef72145dc04c48b0063ca500b5984b90da17d1017757)
(k 8 12 0x1888d2fb68265aae04d5c09d68c51f57d019880801cc844358180ac8026f034d3666f854455e3c47bafc9bc46d886063f991ff18e941fcc845d4948fd7dc041a4ab75cd07b021bbbe8a3400a88a95f74185a1e3320fa88602224ede21579aea1693887a200c6e298899cd68801655fd93a3452a882dcd831fb48bee2640c7fc07a526512024ca25862c67ac58ee4351007437516c1886773fe75721)))
(br 171
(br 157
(k 7 9 0x8d1f7235451c4697eb546274be49d8199204ee6fc49967602de013025f4b024865f390354e5f1b08b2743657d0fa108049c246932af841a7a7e9aed517dfc5f5b26c864e720b6ad6f1211b8d11)
(k 7 11 0x2f8885f2917da41b8db7022ea01b48371a025b817c8fb808c501dda704f6a372340c8d139fb2869830043f990ff15edc8d6f3eaf8b60107dcdf6e0658fd27c57d810ae9fe4689c27469ff38be8d6107d5526fa2429038fc7d48f1a96f10111212743b8ff9b9d266a343d44fb7f10cee3fe21d29f86e092f81465ef5222ff1a066c80f70aeca7d8cd51771f43fb8d110117c5a8d610b))
(br 176
(br 157
(k 7 11 0x1dee7b902410b7e8121e6ad0fa13ce526107f4b23e84f7a388f07e13ce5261344d146d68b32f879bf81cc8614797c95b0211d45dc07088815f57721dc94e45b44a48b309f8362932a1c49de3903df2c7f3b8187e430f33b01)
(k 7 13 0x215e94650f7034d20693da2ca06024a4c2278189c78cd0fec571b8d3f08ede22bc1886061d4d2297f17e52b62edfcd95b8d3f1ff308ca2fc180dc6af994fc654303fd027d16c371b4e0203fc8d7f95f1648e44abe981344d6857bf5b8108ede223879edd29088e08ab843570311c01c48067213571ff13b72779b2528f4a23b085a3656c3ec3eaf963b22a30e296ed943010b))
(k 8 13 0x101bb90c179383f0193c5803bb4300f44846887f8ea01a7d987e0984b3f12ca6d404b715f9d4a568dc040c9e3c170b247770b484b3011f31167e0b21819724790f74b3011683dca54c53102222fc56cc0d59bbc788bd30b61feb716e3d7c8d1105afe3a87d6ecc8409ed4a46e09c3dcfc0ff598b2b7599aaee4e060964f6a45ad784433719ba28d156a2db5aa2c9c0c7553a2cfab322f351a4590c2956a5939f9081e889d91edb593344e8f6888b274321536599))))))
(br 224
(br 156
(br 181
(br 124
(k 6 9 0x2c4bb0fa7c683e03cc7c9eda1bd11d66d196902f103ba452720798961f60a2525e6db363eb62d8ff1675832da9e599f42900fb294b5fb0511f295f321272d)
(k 8 12 0xfb68686c5b07da6ac4332938d20313c32ca2d8fa485a94b280286346acdd10e0c9c7efc36d6a96ca0d6883e295b1dc1fab6910fb62d8d8b60332819ed04432fe8615c2151eb368bbed111fab10c9dd4dc2fcca168641b681087e050d3f41f03fae11f432701ea1a07add99453431b8d02c4227a2d3f405a0d3d16ee085d49e8bdb2349e360ff8520245a286d6ff15e0c1ea2fd97cc56438b21272d))
(br 172
(k 7 12 0x338877e03ed0e345fc6bb4b4218c2b6ce14c061f438d1acc25a9fa32b14320fadd582d2753da407d3dae34b923c04b95d83e029fa20a89b30b382abeefe5c8c3337607d7f47d0fb03f1e2a022d5b5f08fa223c785ac23b59aea01e8a18d85305aa6228f8fba3842310b51c5317b9084511fa3cc8a211c17895b150063e64f05442ce1f810177)
(br 169
(k 8 12 0x19e657c401313b42d2fbee181bba8b6723e0fb48ea0d650eb08a7a83cc7c6b6501d2d586235bad8c2f9cab83eabaf88eb57319c8c6896d8c263eb05f7f30fe8fb5cc916db31a92bc4573e80d7c4efc3032091131a5e903b87aaad1e1a9fe168362c0e7e018ad03007770e0ca3517361f61c27b9775aea075e33219ace0081cdcab3fbb425d4270dc6af88fea13dc458a43a8f683f28b7dc30218d872640c7584e431ac60f9f4070490ab8298fb8fc83f168f013943)
(br 157
(k 7 10 0x615b0c332336620c67112245c0420cb43ecc28eee0a4871ee0a2531eae74739c518f55c808523090e3d48f7b911fbe47b1d4cc9086345888c6017707ed2658f07cc33baa340ccd294359063990b5448416a3805dc6507f4241b8d1131)
(br 178
(k 7 10 0x4f5990063f991ff17dca399a50fa21a3f7e643f5f70101ff5ca7a91e559ff8e77f9c61003bf1e6307ec60fc045bbe3ff322a40cc226ae2641fe74300ec203e67178f5012905a3e6172ffcece7e05c262894c7a83ebcf4a8e558c631f4aae0c2fdf486f574a008688fa809847f46117c1d52c61bc694511f1ff2901c2d8b3f31)
(k 7 12 0xb60d563f21801d9978e75282a03d60056ecc1f77570770103598f0523f993b80101d2802ef7218403990d6523f01b32f02f99046940c35948fc2d834a44c3f148180ac9d66d005be0ff7d076644803be2217e943fe016d272e43f560aae5dd5c008fb8613b80b69f4a90040e00d491a7e3ee1fd113119))))))
(br 166
(br 192
(br 84
(k 8 12 0xb236988210522c1f686189f8054f1022623ee52178fc45f51f70223fe1f73f96d07dc3fe1507dc3feda02a9418dfeadc7fc3ef8d7dc38ddcd732219aee405cfc7fc3f012f084172c02c487fc59a513286a50bc14fc4528fe94a359b414fc63f41f9ae645ec202ae4218b03dcfc055cb5f397214ca406b22e218fc89358dc03ed7cc96be0a2c9127f21f7dd29019fd042012f184b9e72e40514218be7ec2e219166b290159df)
(k 7 11 0xbe733356c0b0e62207db54e617da03d7b59aca0fd5ce2dd4731cfb4731cfb6cc08b9c585a1303f5ed2d295f0bdd161bd41f6eb3f510eb735947c41a6be61f8b32ea966651b0fedfa2d93e61b1cbfaf9afc683e4b16ddc3fc68d84b5b01fd99ef026961f61f0fc6dfd7c45bfb9bf41f63b8d81ea8b75730d))
(br 174
(k 7 11 0x2aca09c5443a7320842f3204f722e09c7f8c3407ba784b212765b71323ded07dc173dcd0b0ca3e2279fc344f886a2c3fc1f2d8e6431f113fd563f00c1ee535cb38dc37b473218be64b6510c7c9c442b9e8ae222b80a2f724481ec7aa7988f7892fbda8368f3f0552a0287f80ade65cafbb58b8080102da80f75c8b884fc6103cc3fe15016b99b3)
(br 201
(k 8 12 0xff5981a0ff0441ef669e74a6c1ee18acf696618ac967079a26cc366028cb1e6121f683ee21858c3679a4d9841b438dad0871a46f68618db31847546a1858118d55c59561a2cc34cd59b4807f54466cc31abefe468e7da25a6cc366219842cab39868114b2d405eb9b30afad80a8f1e87dc5725a3c2d6107d0edc20e663c835ab0d98022987ea43104c16d40557b80746308fe8121f8b0a40b6aff22296429187a4c4015c8c5ba0a1f600c3fc30612cbe5ba7f3f1127)
(br 102
(br 228
(k 6 8 0x976e1a47817efa5dbaf86b3d1f880517eb0b01b3e22add7b417cef83eda4e2226584b90e4145c14b5a3c3f35889563f3ad6a6b294b01b3)
(k 7 12 0x5b9ba4e758f51e25dbaf87a3f1017ac2c993095c0507f94a054b17b323d6e1b6df743ae3c1fb7dd0d0f406253da1feda75c784e8d07e05570ffb75f1ac5bc69f880bd6162ac3d4be07d7e344b55b54e7da0077c1f6d2711cf707dc52afdb8d616529722e570fc04440fdb80200664be444fc447af84e3f3bc1f016b116d014c21fab8479789f83e136b01b36f3))
(br 93
(k 7 10 0x7c41bda05abe02d6697aad39a1697c4cd98d8b36fd03e0a435f3d58d0f51e1f71ba5b6e1f8d993817010ae4e1cc6cc899b7017323ee14e647787d82889f882fbfbfc8be1fe0f83fcfe4e17edc02d487f32231ada2b85202046942e0a00e0c7e6b99b36f32cc06996cd3c2585a9ed21f11a43477d5baf680517478f43d0b0fb86999b3cd05a52750f422156527e3)
(k 7 9 0x3e5ad076e0283ec994fe97c8883ee1795edc172941729010fd5c477c02e9a3c2d0fdb87f0f93a87c45b45294a178f54f30160c037483dcfc055c8c3325285c2a1f7016bb323c7a1f706d0159001b96d05194c4441f0c4a42605fbe5f2cb6e1734a02cc81932c217ae4b90a828b8a54ff1feac7e37ed42d6b2901b3e3))))))
(br 171
(br 172
(k 7 11 0x111c7dacd184231afe668bfa20db145afefa1d7b59a2f8b4fd40916822618d7f4700b96372f8ea5a0284636b4364be2a16807ac9b668bfc6048b4befafe521cc3e6e09185b25aea1ccdc015f691845fd98d5b00913cb5fc093b4b62ca42786b45944c8072c1f371029ecd2d6977)
(br 188
(k 6 11 0x530212280e01055b753b5a406a5b29b8b6459d4caa61d3a2ca8a122796c5b8100d7f1b7d116260146d949d7c44b683f89194befa3611d3cea1b270f4375a0f83e3f5f5b8d)
(k 7 13 0x5b23828b63283ebe8e42568fd40b63f62c0ddd5cc5a8ddd2701b8ddd0d14c8b0506ebfb694ab20a212901f395b0dc6af8d1451a23e61f9529086892c7c42d8b1f315e946d0be52179faca7882b2be80dc685b69e30d3b45b13979871f69f44e52fe691b45b390dc6af88a28c5c5e0acb6e1683a4274595143980bf5afad827afbf80f165a52377ac37169eba8b2476505db)))
(br 181
(br 96
(k 7 11 0x14c3e10c7cc1ba510c36221f7d14c0b1f02a166cd981a1f11891d4862d10eca5f1b7d7f0db6e08604b96eb6888061fb3107660bdb8860310c7c4624210fa385a0da18863efa4e3bc061a74dd81c650fa4286031f30e42216859aa752107cd5c7eb41ff78161088a181ccdaf83929d91f5b)
(br 116
(k 7 12 0xfb6a5286eae09f6bc206c44dc04bc4279fb842ec9c44de1c09938fd4e929e68261a13eb42d270b49eef6a5212c864e1e9b4d5e3568b2fa774f10fafe1d6eeb4372fb549e94176eafe273706d7c44af16a95a1cc4afa78184b0d8f8b4401bf38ce3ad449aafa2c93c4db10c7fbbe583e2218fe035aa5939b8474b27a48db592387f27212d1f3)
(k 7 11 0x1fbf1cc138196c7d2407c8402525a0b62d272f303414ad8f8b5fc36d88b62d7c590889e2d7f0bf4f8117e9f665a8343fda0852416169aaab4bb3cdad051b308a989eed668fa38160aa78b3154f102d663eee1d2eb562b0f892372cefdcc09a58cd9b150a4cd9b1f5f5b69)))
(br 116
(br 201
(k 6 9 0x7fc0645b4405dc0343057150983dc0409d2c2775572c81c78114780686b2218588e18d648e52030f48602eea607b95cdb22d4c7cc68ed83de1c2f8896721a1657c46739bb0345)
(k 7 14 0xa522b8c01294430121003ce31804e401c3457d294210122a3966531fd49ea391b4b2068a3a8291fb1b7d2ca31140203bb43211640345e3114042a645631f314ca443033fd0025e22b8047cc53291161a22dd81b79d681fa288416ea688d8d65a1082d21a30b6ed0df4739f9142953470211ff3f32c59670302b1e0b010045903457799))
(k 7 11 0x278b411166cc110b3f507e3fe6107d140b534703f816f50fd3f44ff1fea81f4f16af8062dabad07fde0881e63d0ad982dcc1e8fe52c5b82c42961f65982c557c748a57d563eb601f60696058a8b43d22c2c7ddc5f05acc5922f181626c963e8b1207b80b0102d147d1c5f25807bd5f78bf217375016e65f150160203a6d147d6c0b02ca4893e81817d24bce9575b6113eb))))))
(br 217
(br 156
(br 84
(br 181
(k 6 9 0x194642cca594dd418fdf801d587c594dc0da18ea06218fc688ab15fda0cb122c583d4651f12d0b43fdbea7893c65192ccfa6d1f5f)
(k 8 12 0x1885aae2b95a620202206b2056cc22af1e3b8bc2b5b4fa02b2225bf6a1f09ab86e15b08fcc4640071a091131106061718aca985681a6c651f307cc5903af19909efda27883eaefa0dd9c0d7c415cf77c7d6d0ca6e178c688988adab1f8ae014318c621f9ad5fa4e51434d1f5a9b991ce89630fb0e030ad5ac7328a072bee0234d0716219df6c7f32b2011816f8a2c63e63f3f9106a29939c45bc4634c944e7118f7310438b451b8cf58b5aa0c0cad3f5721))
(br 42
(k 7 12 0x1483bb3bf9560fbb8cebe9e5a82d5f0b5deb41f29cd690c22794968eed20bdc9643cd0a53d947c400d2d8aee1b8a406ca4087202c0c52ceee3e1a01272866d98a458a892db0214803678b771f00c0929650ca36bfa21683e43114b40b10e2a7e80e210427d0fb08cf89660c888863dc2d068e4be4628fc0eb8320f53c3ec6b30e2af80a3eb75147d20c4413eb191b8d)
(br 56
(k 7 11 0x1dacd1b052fe0d9d2964327b28f88778b3ab34fe2f9dd3cb433ed8097f1b36c36776502aee3fa2339dc091b5584df081ce42d295f5b03ec2207d44d6bfe3e8653ff8c80522afabe8f881ea0c915f47e47d0148bd7ba29c18d8dea1322b6602b6aff9d6d34184f6d0b0fb5f8d)
(br 70
(k 7 13 0xff365259a74b98103cd8afa085674a10acc7d442a9600e64633e828b20216d1a022a008be9e4f117c7d44e407990ae4391b443328a056644097dddc05659c1b47c14db21491dc0b5c815f48db31b0150181055dc8d17c83ccee3180604841f85d06322885914478a80d985f11ca280f36321184156b0b07c15f55c22f44ea866b9dda41f16d9dc1fab5b35c091b8d11)
(br 28
(br 238
(k 6 9 0x12c5ad39a259fc6dcd8e6fc17ccfc27229cd5b09bab0908716ce2accf02770ddf8b61b5fd110c08a2b142d6f58116d7c1ac7efa117f1b8d)
(k 8 14 0x8b6908756ea00a96ca431f1024ab3f8f88210ff0840f3b32afad2c8677bf5b35c21b3c58060f9b8ae012284836bf5603e8bd63b858574521bfd13142dd709b7f5b5f0e92f53a5fef5c0500915fc6e3418a1916daebb485a691f10d3ae32ed88636ea1dda40d87aaadd465218f8bf80da18b5d462ab83292d39a0b75c450cd1f107abab5c646e346283e870221ed82205f58d822670fbb80542fac6d7f443f559b6de675dc956758ff342cdb5587abe1bbf5bbff))
(k 8 11 0x17e1159e2da4ea1dda4342cc3cceed22d06a7804bad58ab75098964329bf5b0165fbf1dcbf16218da3f57a2228fa0a45eb84f3f87a8d8364f5f8d02f51faad4e6fc2fc5c697e21c5e891645bb8651f1db0b4395b5f0231a3f883d4343e236fe2d8862d10dbd6046507d72ceee2ded98a0fce56c5abe1f8de683283222ee1b0d0caab6906a7829bf5b02cb5bf006275610e0401b3bb97e2f44b322c4f45a7ec097c47983d53c0f57f1b8daf95fd))))))
(br 116
(br 84
(br 181
(k 6 10 0x6e5e2748de1c0d09e4b5f1bda9482b6ad16dea4245478fe1b9acbc5d2b51f11f303e75a490b332451decf551a0d93d7c43023761f34b3703)
(k 8 13 0x5959896d116e7edb43044168fb95df62c842b58cda1df19dc4477b70b33fa5f731bea2966459ac433f6f31b78c01e9855de3c0dcda1bc7e8fbbe8b22c88a9811e33b812fa8a621d316433f06e96430301eee518c7c4a465ac818b211315305fe9d115ae9bb04c588701dda1a283e600948b759ea95ace36af81c7c480f705b5b6a525a9b8620f721c63d28a03e2eefa8f052318b0c6d4454c5d87b829ad1bda83987e93f19))
(br 93
(k 7 13 0x64298910ced773109f6a0f980eec1f306c0c34143eacc34811fb82dabb34f11e7ee45bee88871a0183e20d1f301fe08f19fb88b02014034e1fb8f8d9a79aa5dc5e88d71a07c76d662bc4523e2fa206fcc3d7ff3e85e6efcafe80d030347cc2f87f81afba25d80375b50f997635da54e75b50f9bfcf68d6438d6ff06e5e22654c8a108295c021f422a6372ed14c47cca366ad4a468dd8364f0d033f3)
(br 174
(k 7 12 0x622d40462034fb05a094fbe91585a76b34643dc8b6d8fd642f88a47c45f87f8cebf81355f744310b4b747e7887f87e7029e09f4f6a478fcc37b47d03ee7d0b3f3179e6bfb86ba7fa2c5ee3e2ed1b63e2068323e27e62f3cd16413a39f2438c6011f3018069f99f914670888b673f303992dc16620372c5a37057f)
(k 7 10 0xc4063681222018c53efa4562b80a62b21f8a4061ee7288a310dc057c4e51bc39a24b36d0c7ccd106d2cbb43037f06302c5b98431f1179e683153013d28a2f96417445922532ae310046b2181858039918a98722197c624d1219ae64e91b98a285e2870440c1b1f3057f7d))))
(br 166
(br 84
(k 7 11 0x136fa015f78c6d07ddf7740d8fb83f6f315b31cc73218fe8e51bbe9ca376f32f1164b9050fcc78c440388a531d222633612022ddd7d8d80eea228674b849b070728bca3f1a1581427fb966d4c7315b08987d1b01c3dc223759c6ee6092420a011f1d29bab022b3ba37090fa2a1b0b90ff6d1aedc35f1bea483e3f115f29)
(br 102
(k 7 10 0x2585426068bf7e522fc695673751cc6b0385ac2be0a97e2617efca51b5f2bfa0a9c2265f97e0dcd2946808bab982ad35fbff1d2e11307c44b0d5f948bf1a39babfcb7f8eeab045cc8d09807fa4847acd652be5e60f8be2a0d603c2611317e343f339dcb308d59cc6b5f29b1)
(k 8 13 0x3fd6607b8221fe4dd9b99360f72cf68d39a3491e12558118bd701b376e3e0d8118db7430529608c5984468f8b66d7dfc06949d59a034a401757314e06c051888af869482f3d70dba88b3bc441e622f957ff5c49b70346c0f88afc6bfbe94e2cc7c4730d1fe9ca45be999a162b8ae3ee4c8ad987fb37688b4bb8c229086dfeb1750be7eeb30225fd079adcbe7ee0fd9bf8111fed0dffae771257f35a45db090cb726c3f3071162f5c7c33811d5391f5f8dad)))
(br 171
(br 96
(k 7 12 0xa720f70b0848a27a8be1fe0fec0f382c45b93bcd96a87d8024551117ac7eda220142c0246f9c1606cbfbada222f985b2364450d6c2b87dedc050b07c390da188d681b1167dc0d8f63f4435286f7f9cb722b68893c480f70b0897cc53906809112f8d8be390d8356c3162e040f70b2f8da2210cfcd62721b00c36b422ab87dd8a0f55c3eec56583eec581ad0dd4f15f76d277d)
(br 106
(k 6 10 0x456e5ba04be7ea044be56e248457cb708c08167fae3ad03f6e30b8c561f81045cc10a490222beb602a1f7cb1b99a5a161177)
(br 86
(k 7 12 0xf73d0148a220b4cdb10b0224fc75a0443fce5810221fe1ec08110ff0044302ff2dfe0443fcbcc07f86eda224e059fe8eb088582203859798091127e35b005bfdb0026e091766e4d84f388ada220899a813fcb7f99b620d97985c49da73068075b0e63f5bbff6ff0cb054f10dc5a17620d836b6729b6527ea5e60ae6e8a2b4da3ee56ab9086d4f101f6bfe81e305277d)
(k 8 12 0x2fbe8e55f115305abec21cc24ad13af8180551085245f110fa2f88adc9c53be925b616d7c443fcbccbf538a23f270fd40b6dad822db272f300a0b1fead9b2618901416fa7ee2a2c99ad17d0244f2d775684d90848925a4f1666b440fe88b6b44f05e37e3974b35bfc21004be16bfa13d9abe5e6b7d62f94c030921bb70b29e2fa0d96c457c143eaf9d62f87f813ce2242136b67ffed668032fafe8065f2f3e307f46e53834248b2d06c22155f7d0b7f29))))
(br 181
(br 96
(k 7 11 0x6598447c75169b2861b7d0936e01c1a060553c7c440f98340c9b1f890378fd036bea151eb5abbe938bbef14c1121431360e0d030d53ec0b644fd75fd09fae7e6098849c7eb414d85b3de2b8a62111433649b271f5b)
(k 7 12 0x77a7f8bec25f8e61f4907d7f844909b5b1f5f06c1397d6d24b4a4688f8271f4901afead0f4364ebe06054154fb9b159642f8a8b5fc6d16842113ae2b661e60fdb8598a92422de60b47e26042d07ec57eb42b0f8a6089097e2ae626d2c39cd8a8d53facd8fafad82d512b80b510fb095810b264cb51b3157769))
(k 8 11 0x5a5f20f30b6dc9b5f00736590443dc567ea468420b8f7044161bd997c83cc1f628b4b3b1b7022b35fd3145a7e605acec57eb4b702c15b37307f2962587d9362a2581c7f9b1f5f5b069b6b8fb43716e685837ed11042a21102c422b66ee2c8061ee07d3c5afe05a42455fd0b44b16c49f9d69d23911a1f615af90221f63997c548f1f5fd17cb3732f35b016b65691e0b5b290bc0b7f3e81b5a060e9bf5b576113eb))))))
(br 181
(br 156
(k 8 13 0x2d5f3ac6c43db00c775317c5bb617d03723113a7a16d9edc7e83d310be96018ddc8cbb71fe9e188eea62899493b69e203cd2ceb0874d5c7587c84253d3650daeb34c857d24eb1b190c44093f4b5445169ab9d628e99d61f63628c0c145ad876a18b4c2d1b87db6e8ca5969432862360f52a43022ded9b9031a22205d69617f842f9c8382d4b1c948dd4483408d251d35720444eb375b42ddb1b6045b0f3491f)
(br 84
(k 7 12 0x225986e2207e1c44889266f0c6401f703ce2fb700ecc1f118d05fb372f136c37218706fb6b7002976606ca4d8062607c07131a4386e6a896be37e30de240d977d4598458632018063f1a4383e2e90bdc9fe6e06cbae0921b0d1906c1f11130356a2fd87c52d94289247c59dab2df8ca6e1247c495b04ff1f16dadd94936a5a09e061a5b0b622491f8d29)
(br 102
(k 7 10 0x215f0e66eea09b1f5fe1130dc4d8f8729b0fb5f69364361fafc6892038117319750ea6eb5004e40fafcdb481b2fcd81fe1038fce636fdc02c2281317506f36d20d936231b1e626cdc1f8d07efc0aa5924365a0684c1b9b26c721fe6c72ff2dfe259241f39b107c5a132f35f29)
(br 93
(k 7 13 0x4e9766e0fddfdda8d0d2d5765d80d99022d6cdfc2f11bacfb4290be2a4969cd0dc069fbacdfcb32ecdfb4bb06c6bfcb7f86e492740fc78cfde641a32d9a780b08b6cfdc32dad9bf8b3692cc16cb9a40902891105ace357f40189976b50ee061aca0b513020f8ca1f6598abbb485f1f007660ebb06c69f98322917c5a262981c7709dab480ebb8db1)
(k 8 12 0x6d82c6d5b845bc46126ca70c115b96e4688ee96e11b91963cdc2357c44098c806376e1a0d8eb3663de3ec544b0d9bfcbfab10f3b313c072f31b6b74f3987f81f24184654215b9b7741337996ede26db7c87f85e7c7da05b6f34298681c59bb5a51a3f5ea36f345318869c2370225e5b9d872a2523efe8e0b432525f8b44c16a88b90b5707d837168587f4bb3156910216b76d82adbb36577)))))
(br 166
(br 157
(k 7 10 0xfb808433220c840fbdcbbbfe80fbdcbb858b90423686618fb528b906d0d64be427aac80da705dcbbbe8022942ca3398670fb0d77b90fb1f62f93bb7c6d39b7dbe4a505f0d39bec7d9dd3d46321873dd9b137865f277893111)
(br 187
(k 8 11 0x10c6b218183d21818a439daca6bfe3ec35948c31ea01996b91d94cffbfa8358590c0c6b6107dcb1f50e4aff2f16b291ff0ec0f909c7dc218f87dea8036121f58991f1ccfe1a2c8eeee2c17c48eed44c8a6ccee296cc7d4133eac8b6773b6be100b1496da81cc68a434277503234b614938f838bb5cbf85e229034b7de1ee1384e77568681859adc9f8c6b7d0653ff8f30c487d0fb2cd1e2a1177b53f)
(k 8 12 0x1ff4a389311ff4e989573a42907b916e4e773b0c5723eae4bb31e90bc3dc32938d6770ed125e1a067e149de310975652b65c8c5dc61f296e52317d0ef321de8d64ae0481cc4dc2f0310d2f9236ddfcb35b8aede61889e25f217dbbe9383646afbfe97609eed95dc0c7fc044ffa42862c8ee3c4335a3cfc35ac8c48f3b03053663b044c4315707a52d40853ed1eb125e06c9242033b61)))
(br 156
(k 8 12 0xae3e032ccb34a5982aee02023063d15c628618818ff9be892c91e07831e9b65911222ae86020a252e7471891e1b88abd290836573b81ff57031acd1479ad7c025d50c6e9452b586c03b5c09028307c5a5b1577010b02c098081d1c239e8033d2180978b55f12d44d5d842886f189015c80f31508cc908122d0b6e45137cae46f1890177274427720c12226214863218900feb94a3a7a8ee43b95953)
(br 171
(k 6 9 0x3d044fc7d0fa9c7fc8108d28ee4e8125f113b9f8b61bbb8ff89f62388ea23b9d11cdd5111a50b11cee3293a8e18a721ba7213bbe81b890ed121207c4da3fa20e3ec4f5a5dd5f1153)
(k 8 13 0x4714eb4fccb305d8821b31cd020ffbb858a8770b0f701f87fafacc85243094d1cb73983e1d8a8421f6beb6008dddc4447808c201ad03dc011f4705f15210582b5f2044845f8f5fd26c07a500984bcd6c8f03efe05adf095a060bcaeb6c227d62941f5010042df452b9cfc090147004ad4a484fc5903167760dc7f76425af18de75a7d0ec160ac7bb8091ea05dc8ed4e64149080b3b178187a43166ee160fc0c03bb04e7f6b1e0210c7a0b0311e43210585a017729538965))))))))
(br 91
(br 210
(br 116
(br 96
(k 4 7 0x513c5a5ed113cc09d6e1afe2793f43)
(br 78
(k 8 12 0x22c242e6ec0eb4d20ee3272a986fd108c984d3893db02f72da32ec8b0d67038722c6b2cd7d165989edc647945adc3fedaaf8281faa58285aa5b4bb90c5c814036ad616002051d8ada8d6a3338186f09531e43de3cfc53adc010b2dcbcbf3c9565a0a96498090fb5fb01527b65ee36edc17a212e54273b1f8776b1e0340c059788098e0500c7b59b61fab3c60409168fd8220463c5493db278b13)
(br 90
(k 5 8 0x178ad424d207ec382737ee28db2f75a84f8a774b14e962f31b13)
(k 8 14 0xeb5a0606bad7535cea1dc7ed5a96d36a7e12c2ad2da5ded4dc0deb80b3f4b032774b6922c67ab17ec3f6ad8f3758735c865aba801b505f19cb1f981eebe237bda86a588f0f700a8fcb00b476a9fe6e22c6c4ff2f881ee5ee07eb72a303202d69ff6a0c8b35b87dc64041ee7696263a96a6587e946c3374b8735c2fedcbedea5bb7f813567e616a03a33f1bab4459d8bdc05eebf63eae5b72f80adfe1ad7ee2ed44d2c08bb5132f30bdca335daa5afd9badbab792d27))))
(br 117
(br 151
(k 6 10 0x1bc0fa9081fd21c7cb04e6397887f484de0237a38b705c447d432e9cb62d1f5c307d41c5396c468cc48b16e5eed755d385bd15f03ee3fa0fba48541b90a89460311273b)
(k 7 13 0x812f83b011100ffdca8ce8515f50abb8b91d8088858150b0813b0fa908813b0111530425a270df44218d7fd08616d7c6db7110b0874e53e89deb61c97e371a4211cec558980e726db38fe8011f547802ee2a2362cffa36468ab0d5b5388a9b785aa71396c459163189ab49cb54e1fad83fe8da198e5f1a5e205e3fe7e030ed962fc7a305436de038fe5b8f5f19))
(br 115
(k 8 13 0x34b6435898681bde8cff66d417f04b4d35a3653f43fe96c59b21b0e0681bb577ec8ffa0d69cd10e1a17eac33c3c5969a53c2f898ce1ba32cf0e8632c4b0dbc82ec8ce519f80a795ad6831afde39ac0158d7ed2c9b0bdd367e618c644f3054b0f126054b1f0192f75fb0153de44cb49c22c3f4458daf8980fd09de4be27b269d135c6fdc500e7e05a4c0bb362438fd3c09c34fdb2865a8ffa8b072d8d)
(br 118
(k 6 10 0x19c8d0fface4e5ad904e5ee538345b8c93e59a2273b0a2deec107b962371a6e2fc0f70c86ad86587883dc64ffa4e02c0db73646086db9fcb7e8ffb8a039687f08c5834537fd1b8d3f)
(br 110
(br 123
(k 6 12 0x17d4e2d69c10eda9cbf9e21fe1bd7c931bc876c7ec8b5387eabefa17f043e8161e2dff461dfa9c138b127173a6f2ed7d3c179af835bfb3d38361fd2f84bb91db7dfad9b207ef0e2c1b6f8d)
(k 7 12 0x6cda96c519389e498420a4e3fa6724d244c271856c365fd6c3f9086421325bdca2c105b53f0921b60da8054b05fb0a82a58f876f230416d49c0158c76be22486ed56c4d7c33d3927161b917863041476276a35c1c6dc5c3a797ea75b2bed6a1bdc1e2e348b17b8211949e18211949b384228c842f0119304211b053643b059313270f))
(k 7 11 0x29cffa1df351a5fad9b89e0689e77eb6260287eb8e2f9d9ac16a7ea723fea79e39364f3b9ad12da25fa78bfab12d7d6c4c5f97ec42fe0b5d3c9b279a5e1f780d6f1bf34cd6922c4f0db7916d9cd8d1b29fa37df8ce4f30d5b1bc3fda89c6437bfec8964f690360a06dff640153f041e340cb581c06dfcc40a86dfdbf647f34892098a8c81ad96f4b5b5f3f))))))
(br 116
(br 101
(br 84
(k 7 11 0x5f01442b72d05fbe3b190761b96e5b464f34b0f28c7624c435f65fa29a4f6c2112df42316123a53e48f4f0be9e6064becbed6961a3582f71deeb6c141b8f0151e2af245a3cbf02f76f5b70f88bf716be65a22cb48f1979117466b4f11f7e5cbfa802056b0bd55a9e63b86236028764207d5ca1f76e5a0885fbe3b19a34bb5)
(k 7 11 0x7aecb7041b0e22d82961ae941b558cbcd6837ee0b481ddfd4b7041a961ad7ec35afdbfe8335af36a19c3d763383f43416bb9ff41fb6a07e802ee12169e5d2a328daeb53c4f22c0fdbb0fea3f76b822383f5e47d13cc4f674711e5f6677700b3bc74987e86b984383f57f76b213dcc591b7913d8a730d8484b1b5fd1))
(br 109
(br 84
(k 5 11 0x1a0321a9ff820ef722f1902dad19ff80bc0c356ad6726080d9c7910c3eee50d4f3)
(k 8 12 0x256aea0325e35af2478696a8756a78ee0fd731ac871a4681fa51d6a788b7707e8eead4f46d7cafe81df5da41b75b51675af208fd7b5690a3adb5750375af2ff2035dc3f63387eb98196b21c6b7f8693c8d6eb6a5a8197506c38ea2add73428c6dd52c8b21bcd6f680fbc4a7991617aa5e199c776b7328c8e06bb83f4a3ad4f09ed62dde50e343c4b734843ad790696a7934e695a9e3351c1fa02d1e1aeee607edacb7438d3f3))
(k 7 11 0x182b53a44f3b56905e8d0bcee569dd7f42f3b9f9a78bbe91dcbc7469c242e6eeb4ad690303b0d5db38192f02c32b23b0b51a0b4617b859e93ff05b865e274b845fbc33347e75a9e66185a8da3bb3341947884fcd9c3e1c188d864bb1ff44e7689e76b5a960a35ed4e63497b8bf609c876ce9619723b02d1da99a734f34b7700a3bb5085cc0f728ed49e3c874696e8f274337)))
(br 156
(br 110
(k 7 11 0x24c327985e05a33a40517d1898fe8c66102dac2105bb8aa59de0918cc205b5816ee2a014ee9646c59847f413dddb70e37fa0c9c6927af878e08421903c49d020283e43b61bafa48a66e828b64f0b106ee28c5e3723ee7d17d076660f58c8d805b58081677b9096072105a388d433b8020b6b5967)
(k 7 11 0x928d5fd681c2582a3cb577372ac4c6b13ceb40deac444c0d07f053787de19cdd0cc35181ce88f89822770bfac5ced8160890c081e3d7da09d0e35deb6121e4ce8613c68d11f131248d4fd3b81fb56676903))
(br 166
(br 84
(k 7 12 0x3b833719c835a9b85e7499d8c76265a11ef20d0ffc620e0fb9b4fa1ffd98310297d97c6e236a26e6338b40ed9d7c4595c8ef7407058703407b18ecb40d7313032dc07490dc441cf499c11a3044cbad044c57ecbf41dafd808f48fa96677c71d97888611a3830262316178823476a121471a0607883dc31a59d4450c0184c1ee7fe3160b984ff0d5a9fc11131f47311c15f3f)
(br 102
(k 7 10 0x1366598223585813661e356086963fa218fe4b90f1672483e236e07f4c7da707a7d0f1025de2a160272cb935f7d986bef117703ea537503dc2609a7ed98ed150b1240f1750d73013157319c925a09096fe25da81abf133f5f)
(br 93
(k 6 10 0x1a4bf2d176b55fd022122d3f3a705abfa07e7874e1fe0469c7ec5f968134f669ecd1a424af9723c9d783c60d8f21e2fa1606ee6ccb7b45983e236e5985f223ae1f8b46c3f5f8d)
(br 174
(k 6 10 0x430d1fc0bcc1e3c7da160be42a9f665a7681b6aef690b44f09a711622b33042c1f84dbf411c10fc31077d0d73)
(br 192
(k 6 10 0x8629edc365f2d6694e1b0313f0d538b57c1f868134f6efe08accb3538d8c13f5f02fb30f102c3ec6397e9dbc68c72f0350c0e31c3ebd260e1886ce1883d7a816e31fb73)
(k 8 12 0x108bfd634c780a163ac14b528d7212622200c2f096ff0976ad366179d6b22a444c408b48c44fb706222cd06cbe9e349320d59a79cebe57f41b1a57ca72785bdb6e59b997986b012c8c43c78c3f40462cbc2ccffdce3c036b016e600e36dd0c2d4382469cd0fc038704a78b308db822bf1a2f82c1f504d4c130d11731fb00c5f3f08b5f3f8d016b32d07ec0d4b458190e1ce310e8c2f5f097f89))))))
(br 151
(k 7 10 0x4e96dc81b9391cbdd86ad44828e62d1cc732d13176866e2d94ed217e91cb7bc56a241416d6a26e40cd310c3933e3e580e0247092130c2d1330fbc6c84e8c27568381836888fa8111f5c307d41c215b8b61311a30931)
(br 171
(k 7 10 0x3f7112f9464e01c44075193827113fe701c7fc8107d546234a2f80e1213ddcb4e95195a770730d460497c1cff9c61dc80f73f071ff0b43fa92b68c5b3ba50b1dc32487749cdd0d0269c238ee744f7238f5dc2c0300e3ea8938cec24454c5de185a2f8769e2e6261db0fbc3b2268cad070330cc308c4824eead85fbdd893b3f05)
(br 181
(br 101
(k 6 9 0x2e76c6b1ce242c0311c1ae7661fdf80d938187fec17379027b55db99b82a09cf52c360ecfc3b735b5f0776e279d68d2ad6d8edad0b1509e1d8a8273b1fddbc104e7fb31b2d)
(k 7 13 0x426e1396dcc5a017834a3042ee4a65d909f912178849d5a0605a9e696390b4be1df0f04721f65b85a5f0b1dc0717d3cd2c5f39d35107c4f305a160fd9a8a58770bc10843e721e207cef07d4e3b214b1cd9936239df04bf4697ce410bbecc6ebf2f8e37f2d4b0b150540fa796e341f373bd7c445f07c3c7e034969))
(k 8 11 0x29836854ec456659bbc78b70fd257c07fa37b4442f8aacfc491cdad9908a32fd204761dc18a65fabf604d82391507b876236a1dc2b1ed9039f858b259873892396cee3c56968a72d7f6888b752d705cc04f697d7eb6426fae46b592dd1206ad9d8e60781cb4128e162cc0fad9dc7873751fcb4752fcbe3eb64217c3ec5f15173c6470f10be2b1e002c1751fcb43c4732f8ab58e65f110b69eb))))))))
(br 151
(br 113
(k 8 14 0x2a3d4714e228f91b312b66b711302634a9e829be2894e43019111f60717bef98c0f73470dc0fc318eb41bdac4828432f880e590804b1b2d02fa4aa39b649051fcc9229f9424b537111fcca19b7311940a098b308bf8623e26d2f7950b5ae0397c4ca9e144bec12372f7df0b4da459940a9e27e9ca431f12f701d7c6040397a82f109e500c5fa5f83c60c3d8c071b84dcc31a75f431d39361e43963180fd20396cca1e79037218905b557)
(br 103
(k 6 8 0x8776016d44cbb10c27a439bf98877609c311b4206c3226e63a9831a860e2e48e421cc8414052187c40921bf8b55e8c3990c842180d6b560d5767)
(k 7 12 0xe60e04286b66180fd4ff74b3d381fa0e1246922ea184875a5a1231a0e4db3ec8184edc822325c85f700c132a238f23663281fa1203b988d0536c0f7f36d4ee40c84090270c09070156e0c97ca90911a316e5a51ad57c1119b93105a03ad3a411a9a3153465687ad6e40b45fab550ef8168c030b49e6ff232da91b43733e194e65ee318490200c3d460963adc75713)))
(br 166
(br 101
(br 87
(k 7 12 0x6e5e287308612f10b47ebec63091e00a3efdc3c570c78c57a32f9fef83ba5b2810a5b2c781fe7731e3c5e0523cc32366328fc65158be7f7ee10821912b8163c57271ab6871c465436b298e0fa8080747cfd2d988f029b8ca573f07db9d8da608fb862fa0549eedfe014dc7e7ff661f8c2dfe07f87e7fe07fb7fa7b87f82311173)
(br 206
(k 6 9 0x3ff7c0f1ea0d8c03c4e3774b658f0c6b2777d0ef2a028edfc478098d5c770280a777f72dcd99ca142afcbbe18862a6c617ec3ec5fa831f8ae05a19500f2a537311)
(br 70
(k 7 11 0x39e982d2134c2d0f16d7fd00221df1ba1f6d3637d2940a3f0570f907def8c20507db18ae0fb3bdd0afbe2b8158c06819de9db89f3993fbe950f10ae4b3f90d87c3b92cbe43b9f2dd306cdd9f0773263830eca163b70f9b307e508fefdf7c0304b180f031f8121f6750dc6831609fc80e36757311)
(k 7 10 0xfa38edc71ef98df43ecb3097672a0c2b2fab70becf7c3c47737c843990c78c6fa528420a549d89f4b2f03b9f4bb9b318c776fa62e4bdc595c96e9fbe3feace347fd59b18593ff608c5ccb307f41ee65b73b1f702fd50a5a341b4f9507c31bf7df0bc62c60629f236757311))))
(br 96
(k 7 12 0xcb0e3983936178879360e121ff8c43590d9c0d07870430f670480a43a32d030143a424466cc36100c11a1071d410be9aa2236866e05b6fa65bd9807d90edf4d660876fa617cadece3d410e996f661fdd376231fe9f2304c28b151957cf84b70885f63fe60838b7d36eacc2207460a9af6eb3182be6d7115f3f)
(br 116
(k 7 10 0x14d8c0c32d7ece44fe5166bf76a279cb6a06396d427ad7957ece55f104b6f5b5030d3f17672a3f041ee1085602e5b53f3a56a1e5198c0f5d8353c775b9d92a0d72da81c3822654776a2f7050963e20ed2edddc3f07e1e420f70ec0c00c483eb320a8954b2105b58f16f963b4337)
(k 7 11 0x168e47d1f78c1f7015b45907dc85f7741ba1812b62d7fd04c97cc187c8363ee1eaac3ddd419331e1e26ea0d1e07fd38ad996a53ca821bf7df07f45e2c619cdc4f90153ec7fe31077311751ca5a539360e1203dcab68703c760843f2c0f2f7a72b00086af8984e406af8f294e070fd043820f7873f1422f7df0fc5aa1219d85a8f21e581eec17337c3))))
(br 156
(br 178
(k 7 12 0x21c01d788144c8720c4c0737815f105b0e3a40a0f2d130062b8789843ab36c3cdf7c16c396c018f96cca0140cc20f2d1310d8613329bc0f681f32809e907968985a432ec1eca6e5ee2d855a59bb280f7730826ad052db502212589d40c0f2d0dc0787438d)
(k 7 11 0x168265604d5c0c099689e56469dc0727ad51aae06020770f136501e26563b80d89b2d981c78135901f16520cb44ddd4c2356a6eca03c4c6e5a1880e1ff00ed9580e07c1181ed0b53d6b0e0576aca6e1685a2f79503d2d9529836045f0acb58c4c3d8d0305))
(br 116
(br 181
(k 7 9 0x279a340346821b513cc0eb4fc5aafd81e5e213cc3ca31ddd96eb37913c361a062602bb5575fb17ed3e79217b8ecbc4a33a4ec0cdc2d0a83f010f8dc83e3b62ed6a7e618783e28f372104f36f3a313eb45acf8440d59a7c489e8d5ab58eeb73b0387)
(k 8 13 0xec4d0f76b50304cab0f8c3878dc12e1cbc248b61e2c867e12c45ddad7a4bb5a9e90c0c871dd2c5dad61e2c46dda19f85bbba5b44279c3a187c4826370dcfcc4218183b03108782ca794a76062c878982590c38b377133f0856a730872c4b219d9b8e9218183397d8185f6421e1e40c0053c0c3c4c43079b8423be380627898ef6a027f131e11e1a018c6b4fc211d8213b81c485f11311353))
(br 171
(k 6 9 0x374038ac4694dc2fe93d79d4a7e0444c078d03021019b8881086c44de342bdb806019b97c444c148107e431a3758c7781130fc0eebd4e94f161898489b091f80ea3038d1153)
(k 7 10 0x3d07c3c42a05bb62b820a8881acb5422b66111b2cc109b97c471c1f8de8417dd981eb2459662af21d9b9583fafe882a950edff644f3a868198237454151bb30aeff6e5b3e0e7a642099ce1689ab803dd2fb703f018a9c84292108dd98109ba184f76089b98b9108be2ba6a53f02b620aa7906ea4303118d)))))))))

set_option maxHeartbeats 0 in
theorem closed1 : ClosedState 279 (0x20008500000000000000000000000000000000, 0x40059640a00000000000000000000000000000000) :=
  (br 156
(br 105
(br 172
(br 96
(br 94
(k 7 11 0x942509892ea24dd8866b67e1094288feb84c0f9a8dd8062ff3090d9d3c2ed453f41b4147c06930e13e6d1fd703e6d6ced20847d4d134a217eb0fb01c472b5447db40bd5d2da3e5e7780c4d0022a0fbeb08c510103fa0257456d1f6b0060e3ad14074713d447cbfc5f83d56c0e07f42101470daeb1fd451f4339)
(br 124
(k 6 7 0x16c6bb13909b7f5b1aec7840f8c83f8a4dadb4801b5d18c2b602b36060bce6dec1c03ef144715014df396d6b1f4f)
(br 154
(k 7 12 0x3844d0d0a83e3d87c3e40f50fa680e23972472ff1f154f04f1f6b06be503d7847c120181ea3e0e0f8ae061adaea0ae1f30e324393cb415116ec239c84862e910eea060e1b46d47391b4ffc2769fe1c4087c8051f76d11cdf2bb154f1f43)
(br 74
(k 6 10 0x697889e0f69fcb9abb2c435943908b8a5fe123683b5b41e1c6d692d0db0e691921c076bc51b435f289f20e694d4f1f)
(br 194
(k 8 11 0x2785ee30a7a899a36a7b589f13cca26b6d7513cc1f5100c3ed69e3f60be6b79a3f881cb7b687aba8cf6217b89e6298c544bc65611b41f01e7b5a787d8ea5b21d3cbfc01e88b40f97fad806018a86b0fb17f80c3d420db4bc438a97f8811536b58fa7a7e857e6ad8722d95edbc2007c2e96d0db10da009e9c8009c9f868390772c395e29b281eabf1f07a0287035b40f85d403068a26b650ca036100dac5430f28a35e228f40c3d4657b4f6f5)
(k 7 10 0x13c542d1450c8432a78c2b62fce50fac01ba8b45fe2780272860540492d67a768877e1c81f61b62da07c5fed20187f44692d0bfd6c8716c3fc20396c8b1f39430eb0fb07c8b58b2e0bff34b6bb00c1c5410c3efac0aa1b698a152ff1f4f4fd))))))
(br 102
(br 64
(k 7 10 0x672ba687c297503ece5f15c5226809ffb59766f008026f0f51d63d015dd496a0ff58be0f80b5f093a17f5aca58da15a583a0f1750d80fb2aa5db42b04ee92e17ab86d42655014d3ac014d003d600a687d9dce354965c2da3fa2075d42a958778c2b1484c2b0ebad48212be161)
(br 124
(k 7 11 0xb13f8670f9c80f854e4521e29e002729a0993f272db63da06f4d18536dbc3624d80e720f8b4a53cbcc29954e4d27f00aec5b9a3587a960fe88da036026da906d653481005b445eb158fbf)
(br 94
(k 7 11 0x83d41b17fbf8da28a6d892c17986ff2b4b0ac43674fddd0ac0d0db3bf807df58ce7a961b0d643671fcc359590d9ce4544513cc4f2f3511ea680886efbbcd3ac2a13165a41f219484f0f9d79ca56135dcda269b78c47228a8f815014339bf)
(k 8 13 0xfcbbcd02492308bfd9c5bda5882675a780f90a8261f6db63da308bfc343090e5f340a97fdfa7e807af163da1ce68722ffbfe50de2d9b30b38bb1c99d624fed0e57601cd07e021adea1362f11ce6aff942b97f9844503e1f602d6ce9fa9a1b8b40c402720e69af176727e03d4bd4fdcd02aba3716f68d21b4029a737fca1fc84a60bcb84f348bdf92e1f0d12e5672b847fb59ddc3f17fca561497fca07091b))))
(br 90
(br 118
(k 6 8 0x6c3beb8e8878f31f03e603cd07cc063ece0e9b8773883ee9d7390a4e901f68d849762a83867393a4aa031b0935c395532c3901771fbf)
(br 206
(br 124
(k 6 9 0x26551456a6bb1e117eaa35d89c8328fdafcb5edc3005d67591e745700c05ace43fb06f1fbb5650f94a786d010539a04c0fb67465611b)
(k 8 13 0x3b8292f31b093a41bb10026b98849241b3d81246eb5ac79f28ce6ba4837a80dadff089235ed6fc528d8494b297e58a2c4f58dfa7e89e9a13ceab1ed5f96317ae5f84f9ed45afc7e44f945afe048f322d74cebf4f771f09e4fd4d13dc40911d75dc748387362bd048dc4f49d71d024124e6bc392bcd03ecb04856cf1e61593c19a39ea4c581f3390488a3e0047c12b52b06c6b3d03bf55))
(br 173
(k 7 10 0x3672481fd7006ca574d07d3c158275c9a11d247d5407d80a93024d756d0240fc381252378499981039d00c5f7016bc50028197ea684611978a52fd6e82b68cf015325fa3e9181ce80213352239d115525e0503eb1b)
(br 85
(k 8 15 0x5a8080c196642e5707d453dc009c994ae9a03eda174f7004ae4f87c5d35fcc62a68020fabbbcfcae83a12ddc7cdc6509a1a06628131cd5a2ddc7d9c5ab286d6286c040c81204054d6d134575d27c9f40afc4da3fa02ee3f7e268d7020ea3a016c47e04ab278a20fc0d8a6b6806408fe2803ab0067a0185e63edb7eaa1b490210021f6fa967a0d29a1fbf07d3c4d15ca23f62da3ea747aeb2ec0eb56d1b5f)
(br 74
(k 7 12 0x139514d0ca3dafce8d8567b0819f2ff14447499d1fc511255a8e985cc79e9932b94f79d07e040b848fb81f109c99535dc1baf4423a0e4dd108b9f477a41d06d7ed409553d0014d07d243da786d7ce42ff4b28278e98884fe08e640a7de909e3b6a45bd849269fddd41ca2836c43a63cce4529e3f1e22a9ec458a73c1747028512f306b8f7519f011fe36d)
(br 63
(k 7 12 0x390d8dc008f895742a8fb38aa1b490f436be2047c6f4d0be3e9e55ba8052ba6402564523bb84777c517c5f651b8f1134ee3bc08573945156ea26e28ca672bbb89257552b124776500c56aa12ce57cf42a97c0c5f651ba9)
(br 217
(k 8 11 0x5f2a8212ff0e4393fd1f19421394d7703e9fa4d0ff5dc1fabc5124ea0f91df146526449052f4d602729ada3acda0a1b989d24dba40ce4523609a925615a882aa88f8e2ea2485e2a80a8a6b68012b958aaa2005ae0714328ae569ea2582eae35a6f38015715d3604628ae36808fc7883e9ee0b90eae0f80a6a8bb8498122402ee17804ae9a27af867033940656aa7a04994564d8dc813e802da4617b7ca517eb031b3ff)
(k 6 11 0x18a0023e6e0fae824bea205d74be4a0b80499118040d9c6fa689a7513555b4018088e239dc5490245c806d5d6124021f6b923031b))))))))
(br 78
(br 110
(k 7 12 0x17c6d1b3888a32a9a680e5a81ca5ac4f51be5764ded01c5d5ac203e5236a053e00c1c78eb82e99288d2076f95d9378c569884c1f145be49a6529a90ae47269979423f2ac4a301290a41c55dc009494c37c948f82575618df2520e8621ed41f3ad0fd16433fb07ccd79b25e1c1c0bc7b47451b51dcbefe7b124d7511f2905)
(br 124
(k 6 9 0x4d8e55a00c3f365211e64f99b070511d9b3394bd85e6290c44d2f1762a00a6c7847008ab58620a72aa11f7e4fd4d628bf6d1f0f52c1e83edb3e1dd769)
(br 89
(k 6 8 0xc2430076aa302fca291f7b0b20601da93a6d1be4ed4d2a6addc7da4a35a916479defc7d542c8189a65290d)
(br 68
(k 7 13 0x5a80107430da9f50fc08079f501c3d43e9a038024fb68fbbb486503eee1b17297b07c340df5a7cbb150931fe1b06c2b1f63f96d05700ef8c42a729a3488e2677826b6a0c8eee07dc9ada0a622c819cbf98368fc9589239e70e51ce5148865d8a9ca886c5c00ce6ec496d1244d39013d55)
(br 47
(k 7 11 0x310766c1f2ff3089a2aca8f61d32b6828d27b1342a3aee348bc4d06ccadb1e43062a2eb17406ae01cc9521ff25c62a202ee1345777832c83a5e954061ada0b9625826829dda55c02a69dce44d3bb286c6435f3405ab692adae4fa87c2a9a3a308c2561f5549)
(k 7 10 0x3107c3b360f97f80d2b0f89a571d770ab2e53188283ac213556d20375c2f30a68e80a2f35984612b0faaa482522ce55407308144d0abb8e81a0e5344d771d09a1a2b1b58a1521a886d572c438ac3eaa6b83e154d1d498f3))))))
(br 108
(k 8 13 0x1c2ee1b02a79ec534658a072677f25f18b13910f369625b3d489f2628029b63c2ee2581995065dec4190bfcc2cefe361a0b5c4b1017a90ab3a58b5de2c0485d1f9b52b039bfe10d06c5f39bb3341b7f09666835fdfcc8b6f53f93bc52618fb1a51e6b308bb3aa83627ed43f9b66d7c6d27ddc7c1bbb8eb48329f95f8245a4da1d9e2c0c8b4ee3b9846ed59401fb6d079b5f04936876739d7)
(br 72
(br 94
(br 210
(k 7 11 0x7584b9e188af120206257a30495a7a8576905fe4d7719c3ec379c1ac04e4ce250635243571ac54f4ad1b8ac5fe104d3ddf0621f6420dc3ee0c39c5a9134d6158b45c6b3d02deb268b8d74fd830fb08c623580e2f181277479ac542b4351)
(br 89
(k 5 9 0xfcc210abf82bd60197f856d601b080a8095bb8035343)
(br 199
(k 5 8 0x2d6912cae250d03d26bfb97c9fc8f308bfc872a21b7c8e17eb1b)
(k 8 13 0x543d0aca87a153f306ca215eb057330fb8ff8512123e982f907da8c188e2aee2f88be2ae178886bf662611147a061c8d7b52b2d5c21a3f82487881f5bab7aa788033e9e8872a0f4e4367e608e2a7ee1b7f02e510fb0a81f6153f71445fa24c39fe846250bf45cf401d3ddbfc7fe511beb1dc9505ca21f615eb01f615eb3f70b424f5c39fe8032b1261c727a025d46d3c4150f4fcc3d9505a662b81f6a3060091c55dc250e454360dea486008aa8f58fc9798726bafcac0a8789c4fec2b01869868b2d1f3))))
(k 8 13 0x3b9ae0a5bd401f5d58376237ab5c6b30d5cfb289f716b84e87893656ac74d71fd3eeb710178bf948481c6d0dd44535ef455ba818321b3bd8868521d1560f57516cf8ee1d4fc788a60d818071e3c2268a2ee0c9dc7413572fef2a4ebf85bd6258b5dc3c44b35dd4772d9fe335c5f093024fa6ba9e801953fe28d618828c8b415a895c12ed4dd94b52d7714cbf031ba90b58a1901a06531b5969))
(br 66
(k 8 13 0x8a7705aee0c9dc1686ed477368fb7f85b3e0c906d3771dd7691943a0e97c81e3560eb8875854da29ed090c2ceca36ea1b46c2b2ecfdcbe6690542f02f58c28f21b68ddf8560f9af99a62c031591e1356aa31407c8e8ceb8756d0cb89d6388034b17ff5ca8499dc50dcce2b0488a06daaa1746e0f80d9da40f81f6ce0fb8c8b9b41f75c9aeaf07ce4c9ac014cb6a283e67470dc314f11a41ea36a0ea5c2d79f33807dc1a7c8fa8bb8122ac0b36759b5540c0f99b85fe6167651b0d)
(k 7 9 0x35ce2771dc4ada83eeeb12d4523baed24a8d76db13ac3c436eb9c4b41f3acdae21ca0629091b437506cee3f33bc6d0dbc2ee0762135aeda25b5c644b27889632ee3a75b140fe83eec5b44f9771f0d))))))))
(br 152
(br 166
(br 134
(k 5 8 0x532f0d206ae5c869eb030b51afa4607e667d2f07fbec2026a47e2262168ac690305)
(br 190
(k 6 9 0x4d970e40c0330898008a98cfa4e1c80c26be07f3060f903a9e1f66f96b1ed91836cb9f49c6eb1a68fabe05e24faeb03fdd31763db05)
(br 211
(k 7 10 0xc603cc446d8893242c62ff587f8706be9189701b08bc449089b7200c34d769df11571b627558f882200a6b48333e8fe0f5112723483634d0d310bdc1f1ab07c49c63088be42eb16c534f4d6906d53189f75c310fb9b4fa4e2995f2e1381a68684d9713dd7b60083eec67d75dc9522f13c1fa427038705)
(k 7 11 0x31aeab8216db1815edcf23042c66df59bada0a085d66323174210fd4ab89a623185fcf318fb845d62d93d3414028fb810c3d4f58a6319087980ebf8881d7f21d700a3ee330843fd6be2a55c6207d6c534f054d4f56913c570bc153d40040a3a9e0f8aded8d207cbf9b61d34a78db615bab022622e9855ccf31918426d4b8085e0f905272b))))
(br 175
(br 190
(br 161
(k 7 10 0x37c298bc080f996ab85ad72920407df610bd40dbec01dd803df408f88c2031f5184b454170fa81e61bdf238df55eb25ca603818d0bbbe5301f29fb600eec4f07989e3023e225c1f9df5d1f50fb3ad3e07981e7b65f4f2d63)
(k 7 11 0x548aa2d611545ac62a402d6348b584be4fcc2d9f052aa9709a782609e798c9703ea1f627666e40e074405d8d4c16cfaf41705cc6d69e2fa5e0633955169f98877516cf81d0743ece41d7502b154f30729613c454c65e61f6aba204cac318fa804e56c0b949368704d845f296fb33c110bc0d48266fb3d021f62d1505f39148e994650bc4e78f91d0a57c3ec130bc48e17292d634fdb))
(k 8 11 0x9f030abd103111441e607c2a4e550d99e28c513d454151f5391a2aa4f9699e4728e2c38fed117d6c5a0c63e6fed1c50b39e3f96d8c3cda43fba8b455bfaa825615b315d2116aa1f6bba2564200c3e157507c56c4bad89e5a13cb43cd3f40107dc3ec61810421f752d879d5866b4ad8028a5a47d3d7ca9038bc051c84a3f2561f5be5fce005651d542a95936088bca4241c80a8375411fd9aaa035fc83cd69031beb))
(br 178
(k 8 13 0x20bbbd8c1cb19eb2c2bca2aa2d8702e63551696cac010232acf44bac5cc67a0a07aa6c60663e69eaad0027a2917610df6e105d8c3ecbd3d0c63ebd95054700a2e0148d03992b99e992bf09e87fd705161991445cafc21687bae0faac6b480a5607cd3a075d07cc151c942ee883e0e0b82802b6b7dd585f0443eaac68d0ff2baed201e2ea5bab03aea1bad8b49ca9748118b5d07c220aaa566268862530f9828638b062bba2052b59)
(br 181
(br 164
(k 8 12 0x66ca84713ca88fa2aa2381fee3408ce540eb1879a788e2b5b00f8b2879ba80607cf9cac198b82e1e6a234d2a668eaa5b02887887988e669e5bd611c036355168ea08e9e2bd55cd03a960440d545a4f2a3a8b44734c5d57ac650457a3a408bd1d0fb6eba811af15aae89520f9b18bfc2b60745c19b0b9c022788bf099e1ae0664614705a0e03c39842d29176fb20d3208a0c04eb408de3122f520feb4c1f234ccd1c2525d33524c99c190e2d17634f3d)
(k 7 11 0xda21c3e4a247eb05b0f90db697a36819eee80bf51db6cc0174822af01cd99e2e473d5300d99d9b68bd1fdeb19e9e2bd3d7d0334706c5480c088b68020bdc800aaa3a04031b7deb590d103111448e2786c8d5b13ec672a229a0661e28e4ea886c0dafa8033a33116d31))
(k 7 12 0x1128d8d64623184a8ffb1b091ccf0075201a7dc4826ae6da3979e82a65dacf43f02766473d2f04d4088b69740fcba229a288563f2eaa445b40dbee2b0988eb81239d64088813eb3ad1cc581d15d59010011101e64ac67a0fdb414e795e2e7a2393a476d0c689110c61e6da67a39ed99789d470247e4187f2664f80a68bfa0db8d533a0d99b6889880fc6c0181116d5953)))))
(br 157
(br 174
(br 183
(br 110
(k 5 7 0x4a651c465453f519c6ced66b48521f9620e9789487d852c2d74f)
(k 8 12 0x2d8b75e650146d291f03c4831707ccd641c8690c0f99cd79944b07f42a2587fd44e47c0443039af21c7fa78af4b2082aad252bc1ff4335c2a3a723f20cd5e1a1fd8a241c487fdcf361342b020fb08f5ce4744439104723fe394c4e54d8a58c0226084667f3f9105c459014b1f5d334290d0a4013904272b68604ce413c4e404bc438f2cd8c61c808f981ff390b948fb3814b7e8798522e27893e65fb314dbbc449883eba522096c81d11f33909))
(br 203
(k 7 12 0xb65c2d2932cce2d024009c906ca411900c52ce1bce224046725c05a405224b2021b020a472bee01fbf2901cb07c86ce26c529e5aa20647fd3a0b4a60c1907c60ee41521a06ce0f884888134ff035066f1292180819bf16828d836cf448ca0ca9e3a3286bf98c841ce912cf318681b398636804e46d0f8804342418daf86974f2d3d)
(br 173
(k 6 10 0x3fa0a14dc8bc1b06cdf121ff3107f41e2110146d25c7c5a40fe8961e20a110d810660a3608625158c9d0e4523f22767dbc4f1450ba2627cbf4140feae988ca1f3380d1fd5d5f78101)
(br 188
(k 7 12 0x1fd1f1893113c43fee74480845270f89a40fe87fcf5a1ff786b1827893d47425ad26d3eddec627887b524da7a8df9e349be24c40e625be41cb7cd687f639ef015d1121457dd135abd0100c251c8391fd0e6a41c8f980f9f3d6b57ac6ce73837f7c49881ae1ade68939ef0109)
(br 178
(k 5 7 0x1fd01134f418e3dee46300a6b49728a0f804ba2d0055a9b6751)
(br 208
(k 7 12 0x1f726833720053400f1dcc08b3633bc0416988a4bf33de82d7f50ffcd839b300f7a781f9b007bc3544cd2d99a025049c015b3903ee4d5d5f806ce56bbcb53c01996b435cc47c402df220897bc34f4515c99e5e1af66a206e798833afbb7c8cf5a20f78cf7a02de10c9d3a218b4ad65cd2d8ad037797201090d1b)
(k 7 13 0x39cc20ff98836020e4377e094fb0e4c267814c40298872c69f7d21457e465a897e80bce1457451cb0cb18a90ff98846515f90f40a2f1180b965fae76f90b46f28ae8721202e5a7dcd8e7230339e16a8989ceb9052beea2020147dc0573a683645b919c5aa2c75a0b963008fb3de83d515c8a20d9472c14510c80a5a02aeb184d410d8395f75101ef)))))))
(br 166
(br 134
(k 6 9 0x26804bf869f40995113109f4d13ec63ee1a2680732fa4a93406c18fb8b92a220a13e1a950511e1a9a330972a3186888052f004061f1437d59)
(br 169
(k 7 10 0x61047bece254a088612189086110330b6cc8d3078c4886b20442b67be10cc2ce2f8b0c0feaccca088f21ac9cb6808a9210b2ce11084b2be3122a4841f3599910c5f3338e18bee266a484b272c6009342190cc95654eb8418d271131)
(k 7 11 0x7c9b49c634d110829a6d09ccf09daf129e5b3688828044a45c11310458c842108882da0a06dd7110501e332111b4b69a43ce2e408ebcc89a1163210bd322fb1d995263082da9a36af89a1136eb8287cb482709cbe45b4d110442f08edd98171f1135a44f6d93e172738818cf1701053d)))
(br 178
(br 106
(k 7 13 0x5d1eb19887eb21fc013fcaaa8be1bd7f604224d5b00b2a319320b3e5a0e96c31ae8147db4111bc9a113104494f63dc07db4fe5a22c7d54552fccf560f99d7d6cfe4cd104ce756d1e8da2f92f8da9a5a2fccf5633afad8146567cda1e22c894596dd32344555bc44c8f47e8a4485c17d717447056fb016349463088ca1105590f3)
(br 85
(k 7 10 0x3f36d741e64f9fda2de20e87db6c40fae8db1fbf338deb1aea3bc3d4962ec027267cd2345583ef6f447d54668c6011f5d116271f66b3855cd1147e350c1f082871a002729b1f5f0593943675b)
(k 8 12 0xbe6736d8c6d8959d0c5b58821e78623fe5e26bd8b788b66da1ce821c4ed8ea65d79903aea5b21d5b788612937320498ba87a438b02216b19e85a8d435f318461b3b18ce0943ab450159d0290cc40521ed843dd01486da4a3a58c7e188b2c6868a2343a15b11951a1d752acce115b01e7563343ba3aedb436f13e0a0252cb622328758c17228ba0909e34c4368b88d113125433d39)))
(br 190
(br 171
(k 7 11 0x2d81b033299a5b4301017cd2db4863251024d4f111d3448126a7b289e009ca1ae82a208b7362385f4674018b61ebc62385f5cbc61a086c1b139ca182e19915b4036f00c4e8d8345c7c4ef0111090da8a6919b2a5b1b09c1d7100ff1d654d4f2d03ec1b110e20ac0a786c430724f0da387dcae68bd2a90ce436fa1386c0e12abd8486b60d84c3fe7d0d8d)
(br 169
(k 6 10 0x3126311013324c81985de0fe8bf51202636d05125630084a47be2249e20217847bc894c83e7863189e2027266230b489ef2547)
(k 8 11 0x10c07acdf385a204266c5c6f84acc0c675980f31d0743ed746687996b191831ae804e4012741d635d16a780181d3d8cdf4c8048ec20753cb6236610e0c00a1efb783333c0401110045d742385d3cb4176cef369122e32a386d552d996cc173becc17eb9e6ddede470901b6d9b2cfbc05171a51cb467c182fd9b77b699e2e00a0c8c0db6b785b11b30340ff9ffc7b82f14f06d79a4251f3478d2f)))
(br 198
(br 176
(k 7 11 0x19c34af5b0e83a9d07983a4f2da6a7e85b4d71831115921d5816affc181e61ea21ce8bfe0f37d068093901e6059b048b494775c6703d5045a0833a1ea1d4f26d6d7c434686147d28143d40497c3d6740871a1ea3f235e357c431f17d13612ef5b1b)
(br 180
(k 7 10 0x5498cbcd704a1e6c64626d8c11e0a5fb364ea0fbcbc61088141ddd03e0d0f1834e98a88050053a22621063f39015043c405252f23c0a63234701f390a262259b6301ca59b112a42789c9f97801319c80e3c976145)
(k 8 12 0x510de597c8e4506c021043c42e8eb227a83fe198fea39de2909021ad8343e8f1a2384a288626516340b818df01a2a7b80424170758d748c13ee743f2331f0e89b1f69039230e47f514155490c6c2454a292e739ae8a81390dafa84f1f0686ccc1f711f66f9e76faa48c7e634c40ff83cd8c11b19be1fd0357dc0604231989e2020cc7f4c48119f7a381c97c57dc9e202ef15332068a0043331091b5911)))
(br 194
(k 7 12 0x2ea216d7c5a8e0a13d445664691ab602ca8b646a787986c5a8e5e18ecc00af883e69bc31065c073f045c51d140f913a2a8e0557419a0c045b1f18d113106263111128a08a386cbc31a38c617d60404474431a281b01813743e201478f5903ba203a2ba2ea2d0fba2cf4f8d8651fc868e33a17c2a2d651d4f10422bd1cf3629cf5b6f)
(k 7 12 0xb2189a25b1f10c4b21ca280848888e1be47d1092f9185967104f62ce88489ed15f9f6f02a2a8b6551c079a3be80fa3824bc03468242181d4f0f3635d00918430146801d1094511044ba3e836340eae99cbe8d4f2341d752345f1d4f1509d7b68af8117d8d1b0547e69f0753cb4024ce3e2fe338b53c08ae82f14709d127c9f7d8d436f71)))))))
(br 167
(br 181
(br 192
(k 7 12 0x1b368370609ea1bce1b228880d945b63d4036f90acde510dc79e587ea1b75ce9432cc38ac365a0bd5ae59390d86d6f51b47c33c2be0f8ae6516d07843ac3c4e28e1b47d14de2d9e9c8e90700c0e3f0e038d93e5700c3cc0c8f53c43f0187987aa2c1b331621e61b830d8d)
(br 171
(k 7 10 0x95474d254da2201f595472886d340b8958d0f1471521ea1697f5c1f06c6a886db6cc11268b236eb97c4f54d692f40656088d8c8b64aaa434952cd6c4d0d86df83a5b2d1bc5665485e757c59ad88b1360eff40f5950d8d3d)
(k 8 13 0x32c0fb905b4642fa08836d51b30ea4fd4d17e1e3560b91d546926f857fac708a40e362d2d4642b14852e1b50e85fe11058452b6260c84d952d74efc075b53c432be8d030692b905b46414535a4193687cd98694d05b0f1bfab2fd1aaa709a57fac7f7427c75940e96c7fc2ecf7588b122241e58eb03e3e63fa7210fac9a3d51bf1d6a2147ad54eb5b0c9061953c5c8e7abe3287147512ddb)))
(br 169
(br 115
(k 6 10 0x26c3e6af1991adbe4f12a5bec6105b409112ccc9d6ef1585622df2a566257c48d04844b375ef9283a5490c7c04e883f1a0e8da111f6ff4f7235a4bf2f89e558d1f339)
(k 7 11 0x9b66eb088798e42f887983201dc47fbe72f61966444a7a8517532879af8822045c4473d4f5144ca110f3c301c1d4f71de12a21f339db0e4110e6cc63eb17c42ff58c7666fab9cd4f48ee4686444009789573687eb4311c47770da4d8d11711f019e76315dd7124c90f867787cce4fc16825b409eb3ac4632860a267862891c029e2893d17c00e18ae721206822121f8d717d))
(br 175
(br 192
(k 6 10 0x234341ff0b4329e30e2b01f3e714ef87fc9e236438da4fbcf1b47fc1b15ef966a31ea21fa4033a57c79c01c697ce45f1bdc04b252df22c836320cb88f45f11c84e0c06e6cdee1259294f5)
(k 8 12 0x1e6758b802590713d0d8d2f82ccf868b2291b090b21a0d802590dbf2f8590d10cb236128d2f903005662a55c4bd6288b375c6c39d22c94b49ca03749597c80c8043c7ad671ea3e0ac64008450656ee0045d060b8bf6cd9e2f82e5ac67bb600422e29d0c6220dd98c8560f8021a15848883f148d852a366148522606c24be06deda0c9565507d7da4712fb78255516824ace93a42eaa004b21a03af89d7509031bebdf))
(br 187
(k 7 11 0x311cbe2891d57ac6f23806369a3d80db447aaa55706168033eb6c69f90c31018b4be18c69eb0821819f4113100cfa1998cff8d8ae6f98f380dd99dc0c448885c112545ecf6c627a321e8443d778adb4516b1477c1e818a23eee07f4f45e9ca886cc40318f6c3931088861b27c3cf7dbc0da6844db0f4c4df18dfc9c81ddb0f87983e746168221b8d7d4771)
(k 8 11 0xb611f6c627d2d0570d03036b63e80c34c634cf2b89f664719e8954b691cc57c092f82b848af1bce066107abf7a035bc570d984b45eb7af8ae47088ae08b781848ffb88297b32c6f5fbd1ecbec23af9c31a279dbcb213b523766071e036c766592b87a6218f38712b1dc3157598d97e4687f6ccae36989e8114cbb95f9c0c3d07c062b36c067b665919e5488b482256046a4f4c6f4023127a3e8dd981bb322444c406898030d31576119)))))
(br 137
(br 181
(br 171
(k 6 10 0x1586bcdb4ca8be27fb4ce8078a38f4e4047e26d441a4db48471f26c8ebe720e3e8365ea0f8a2bf363286ca22e592902c9c8081bb3155561b2b7e26c6d7c3d8d03)
(k 7 12 0x42be1080ba890bb9b94a7d0dc1b29b915cde421b8a48e3e1b5d4ee6f2553a7d1b035913f3244ab8ca571700c1bc4ab8d787108b8bf4b2a1945c3ac7c426eaf523e8e25f033d05226384b32a7d031b03e69b35c1a52871f0fbc2699f6340f9c641d328013928df8590b8e82eca0095ae9366f18c4f173d23af8034df08ac0112c4b65178737db))
(br 145
(k 8 11 0x1bc3794405dc07c3c4041f334704dc4a54a510d4888c8158c8f85642eeae2048e020f98a437808378a80f586f99218b6313c46d2a83317322207ccc420e4ac471f0177590840e0ac647a221e8cddc15908f5f415bb87769158c8ae111cb16564215d8c57770343a227b5207d74407d47ce41c6d1e888de67a387256ee0211ddcd1368de47770103e656922cac84171973c5fa93d9d31)
(k 8 12 0xa42bbb8c810cc932b2531e4c8a447acb188f39570679cfc1084e8dccc7ac8165dea63c77738cab82ba90c988182a4c4b2d22cf09080a40c6d663c31011d715d7e5457022ae9ea18f3d4b48ae7a11eafa623d5c632a18be8d8cd28164a47ec60b3c34a3d0c4b253a21883837812884728a7fc18b2512911cfc313d772100e6b1b1af9c7700db6776b3d1901f51145addcde37c54321082706eeae05206363bb78990381598f01)))
(br 187
(br 102
(br 118
(k 6 10 0xe3713c7cc5f1e51769ee18d11456bd196052b1f5143c42f863859ca411aa47cc1fcf857c4971f314bfd845e5038a4191bd64463e7be11cfc8de1229788bee1757ec8c59a93139)
(br 97
(k 5 8 0x17ad78e4c4138ecb8391d0e6bed4348e6bd540f98a53dc26917fca55062ba295f391f)
(br 90
(k 6 11 0x148a852b21c8b52a84eacf4370539574ac2ef28723e75e2adfd6a5d8acab751c9788e872372af94520deac455fe11f)
(br 139
(k 6 9 0x971192ee715626973d190233d23a7b84113395ed80e9ea7834116930dca56158fc6cc4189e8af556dae828b691a2262db050cfca1d9745)
(k 7 11 0x15cb9b81f05e1154691c90a5cfc1b32c2ece0f9c94802f08fce4051c8f98be2d290fdc2e507246051f30b4a4ffdac758f5144536cbe7a17cf4a46410d5809e51bcb8320b9527242531e098e409d7f8c6e1ab3d156348e47e4841503c67502b2ba17ecb3ca159bcb859092ac7c1b2d29772f4bd1f32a4b26e0f8365a5207dfcc1f370641f215fe1054b)))))
(br 122
(br 169
(br 71
(k 7 9 0x369dceb3b8558d6d044da320a237946b0311b1f22af19041e5c358c8ce27c68244411771de3dc436bae2cdf0703ec5fb6d629bfd7a2345fd4c508a5bbae84f111f7142baea35b4ee0ab1ad64736f7fac271943)
(k 8 12 0x43af15a5e201dd87cce10f98038f70f9dd88b7747806866b67af1990e50f9d6a88776d410ad5f73fa9f5b4ee19113117dc326b3fa9763f98bc7844b2bf28e50f9c590d9c3cc4ca08540fbcc888d6aefa1d576224117e46b1fd08b6d1b502b2de732ce06be201d0e9e6458f98576f715dfcc45a095c225e3c228904374688dd829a20701f36b0f10449eee3da044ced6599ddd6961e62895e82368644414430fe5044315074198b117dc3))
(br 197
(k 7 13 0xc50563c12c2175a182ca89a1ac3c7ac4668908798438bb60147f532af043bd234be0f3f603bd9c9886e27f29ca1f38b19c33d5c1a5cba13faf6ae1056906bed3fa95e0a57e58788cc41e58966b059f10c0a2f863fa85a966f732c2ece522759a525eb386f729709fed6a31bf0483474f173ec27d9bc57f25f7d311e7edfecbdb55d3977)
(br 183
(k 6 10 0x73a2ba9715c57713403974e4540cc15b4ee22622683fa0fe878f58d175a1908438a218732e0fe82bbed8263105cdf25218ae882110559)
(br 204
(k 7 9 0x1d6862d0536d1ec5230846d113118a1a2b932ce56218a4619b82c385d13148da0bc2b23945d8bd113da2278717e4e0af7e0a2caee8f08726b09872ae1a6b80f107da5e680aab4f6977)
(k 7 11 0x72571a27246116cf32c32acba26b221844c41530cc345ccb38c61ff5784732188fe888be21357154be22ad598a4306d31a78978aee89cbb8158f1d60a21db10c1b59e64036f9c9191e435721c7213e7d875870349c0c95b90519007a21caa83e6036732c5a671bc389a5c878844aed204464d617a87cdc239570d770563fa0fb91a5d113931e7)))))
(br 112
(br 71
(k 7 10 0x10cd7771b4ee2180631e705c4f113d044b28a32fe6229646d102224d3d311344f3ddb01559971676c276b98bbae8d70d03e629432709c1fb945286feea1880c770b2ea774d6f52adae5e61f3d10907a324f5f)
(br 116
(k 7 11 0x3bda8d7770d1b61e8cca8ab759f0d7b501b4bbe68ab75219b4218f8835ddfc06efe8642219e85a436d02f1d7259b8b5dc4510cf4649c3bb6824ba5fd10da1888a0b9eed8c975fcc0335ed452be4384d6a1dc3ddb2f1292d4f)
(br 179
(k 5 8 0x16a1f3006b57535c4559cf9051161a2c865d4ffc36a287a45195f10b2e1e513)
(k 8 12 0x35ae4641143c421d30852f02eeb20798f4eede169d44f13db187760772697894a79690e7f66b89dd4e10b61c05e252df2bb2d4f1c532592b4b1517626854fecdb3debbb83fbbb6cfecb425f2ddc97450867f62796852559fdbaedb7b80bed9e82d4736d2e2eee04eea6e5f1690a5a89565c8c79c25a79e8069f325a2813590054f3d3bed8759f30f52cc574ab394acb13a852961a121fdaec1a34eb84bd5e884b0d7f753711))))
(br 118
(k 6 9 0x156de728be21e67d2ecce068a177ca6205e263ca0c6ec31e503750bc4a46c370c587ca563b42903e6ba8e21b8d0fc59bb106ac9c0307fe749701e685e2037dd139)
(k 8 13 0x1ada4b3a87a36a28c81a36a2aa8390311cb252239647cc7d23cd2c030d1101b1c918e25d31228a85d310dc3e629230dc3e68bae0ff915667744cd052030d190344c14e68f88f63f3106742d20e68fe1b160686e0314e68ef0bd4854b24e164a5ed2c554e8ab9a1ee3cd7e960dd1773341527bf681ff54948ea413f3902aee11b68872c6f15cb2361ca281c783fb450d852030d16a03d13907)))))
(br 122
(br 197
(br 169
(k 8 13 0x3338e18377fb3ae966437c2d8fdeba51f48f9c169766f330e1b936ba03cc440b4bde708395d4ff0e7946f71c8b4cf0e7085a5f0722473ca0e44fb057fb0e77d766c5f0729b8d0959c5b2e3bb88997d37ce5742ac68b4147cd8c1bcd8da17dc5d0f19b21050840f1eb1adf46d055f11ac0f99c446da3181485fec1f3df395726c16824bf360e3680a719fb17b82d9ba51f30399b09168731bca5d8fa059b3731)
(br 175
(k 7 11 0xe4be21b839071b873cabf6620ae641ff039beba7232c125f39310e55c7cccb037673ff991a57c4372e8db960a2f9669617c1c6edee622180931e517c1c7fb5d399b0bb99029b80b970e1bc45cce6f71969e5589ebedee0695fe9ecf362e99c125982e2ea3bb8125d21cd19c133a18f14b36d5f3929)
(k 7 13 0x57770baeee223af63c2d7084a31529b9b63698de8395705c957484291744d8b95cdc3195e0f2ddceb067d6214305f4f438385a3e619aeb0e6e37b85f4f9b17ce4a6541d69e52be4d9c252ba1496875bac39b8798ba2d08e17873777db07cd364697ce47736936398d26cb4395f0705cdee0b4bedef365fa34be725235c34d22b373105)))
(br 192
(br 169
(k 7 13 0x2175b158d7472b86ec551f303c68623a56d8d7c1222d0cad265758a75b147cd8c45a183e6c67f2ce0647cc0e36c64860c90c3c7ac4d18d640521cc9fca08ef1779d1c0fca77ae64433107dd8a4bf5b18a91a3aa347e413ba8e875ed3b6365c0a9b574d1090dabe2051b5d7763316221521f399042c5a93918b183a971b62c442f88be723e6d6084da0e1fceb42d1f3a90557)
(k 7 13 0x16c38ac8e0a2250e22ca92ea58fe8c622572b2104fc08f9b79aa415645d0da0a1a38854ab90ae814acc45481c146b888a96b88828681731ac82262052b1901e66d35c643407c821a9e7cb2c80e330e2fdaf455030542257e52b23))
(br 169
(k 7 12 0xea22618f9986750710e317561dd84a4580b86820281f36318d49caf8eb294479c472a667bc150141f3c3411163e64a1b6211f36f307f6a40e72c6056cc99264fe4845d87d4da0e36d48898ae8c6a5388990300c393798f9b1dd8995d5d8ba711f35f90c6be20858ce4ef1dcde62fd2ae246d10b18f9ccd4b3830c479fb472ef29443990316611ed018ba43393109)
(br 175
(k 7 11 0x4cae5dc6d110ba8377174479c1f30475c5992b18821b8777f9b6708d483e6b2d200d9c3e60e4e5679b19c0c3e75200e0c6e02e5815089884ac6bb6a0f9a6c24ac4d8a5741c94b9c59630957e47cc1caf831395d0707cc399b0e4a4251c29164dc39cb87)
(k 7 10 0x11ddc2b57e58c2eb211ddcc41751dddc44700c1f3bd598f063046a4c41f35969152062c8c6f4252c8da62ba565e952b30e0dc410aae9880fa9885d74951c8423b79821cb771046d5fc9526e2262778dc209bc386e57b610422de6a95905)))))
(br 117
(br 202
(br 169
(k 7 11 0x52bee19d2723d8fa39e9e707d55c31c86e1f39922c55c3a5ef1ce72a50e58a4585941391f39903136437500e2c4339023df3d0f78d8a1eb8d8b1fa5e607e439a97f7186139ca087a873ae3e65987de942eaa5fdc274a8aada7f0e56c3d4393eeb89ee7d0184ed139431131)
(k 8 13 0x471ff528de0662239bc06e940d663c10c7fc2c879d2b78ac844c928a5213ba383304484ac1707cc22728e6f1b42e21f286ba7d87fce41cbe7a62ba015a78f28babc1ff0fa9c8fa172a5be72be20d8ac723e6620362c1feacddca0719663d2ea74898ba072a44f7558faf49ccd817a964366467172acab33868f637361ecb7566505e6112f87d87df44e4a40faa0b4420d583ea72de156728225154449b2cb38693626d04aa4dba7444c55a08b3a272669540f5769d79a86d1751b0323))
(br 192
(k 7 11 0x1f72b9e9880ffa951cc5c4cf2c8032e9c8acc4840068636b2158223662321c84c818c49b18c68e99b291b00cba20d49ca18190d03d43e2367389e26257cf37889194a03042471f3311d3ce031442a62188e55c52f380c47311f5071d3ce086658a0617ddbe52b79af88e55c15db45e63f2a531464c50c06f9c624639d5dc4189185fae7eb22d5d040195e64a9312f11145)
(k 7 11 0x628f108578f1ff3715c627e0849477472bae85f11cab8395d03cd85ee9b0569bcfd3faf28fc39073108e723fd865e7e8ff975fcf736524604bdb4a29484ed1ccb9ef9dde1121e6be207cf7ce55c372943e6108f447b42f30f98863d11393145)))
(br 197
(br 110
(k 6 7 0x52eb92da89b43a289eef2e0bdc05d76907cc45e52b08a05771ea79888a0f995a1c4d3b9be173d4fdb)
(k 8 13 0xbd77832f4527f36d051361f326c3e64d94c79b691831dab2c8c4d91e5ddc2b1dcdb367b4505f33d230ea31879a68c613e1c5cf41411c1bbedae80d7f37e806d4b85dc2b625da6d6c1fe6d764e861decc3f8f8834189e8841570bb93caa5832d8da9ec432ac310d12da5ddff5c2703d76c5dd5cb9ae30d5da9c26b8681888b68430f16d83cc86adfdd4dc0c5b6c45a9fe6d6cb55d83d310390f53ddb9b4f5f))
(br 179
(k 5 7 0x50ac845d1b97cf4c42302ac810845fcea45f044396d5d072c4b62d1f345)
(k 8 12 0x46166a44737964552c5482805190f111cb22315391520a232284636a2ae8231f9739528a322216462229644611b6cc5fcea4231e84b27191f3066d5941180f98fe845bcc0f908d482ed80a3208c5d471532831e8ae88a285f93f500d0f760963e20d7f2d8864bd11f3590f30b29923a288cdb2c86f305191645923228b2322a962ed6a075d01c5905193911576b50b28622968f988632ca0c414464504645435d047ce1fc3576074519113f9)))))))))))
(br 123
(br 112
(br 81
(br 98
(k 7 10 0x1f98c87e66bb6e7cb43d064fcc2d0cca8dfa6b968bed7b16d0a73f20f9b842532d77ed07a6f711c414a9bb917b65a07ec5e21e87aedb040518da85e23f535f4f04ff0521084b4359ff8bdc1888884de9feda0863c5e1794c14016576c1e271111905f6a179883e2008bc7ece14bdb0bcc2a67a114ba1f8ddc20aa22f1c65931014bbb61f013844ff3f5377d5)
(br 95
(k 7 11 0x7517a98f5407a9380c8449d825f6297f9b029a7eeb9d583aa2c7041afe022fe324e5ee192117704492322496bf8dee0c8882f3d0ca4b07562c27f5cf4108e27baa10855fdd4492d14c02179c8d62f4901afe223208a2c1a27771fb)
(br 99
(k 7 10 0x36cdb4b03e6fd7f1fc1776e549d2c0f9387c427d7084259b8fe0eabb8d5391afaa009f5fc44591aee5243fdc8846a938f8e127db4b1903e6f75136c3e1dc7d4477154b0644292109df04b42282a1617d8b5dc7cd726851056585ddee45d498ba02451bdc721e8645a96c105db4f)
(k 7 10 0x1fc647f7535cf29e09fae3375cbecc15f304edd72d296901bca5f0ff360d3ad586175d50e44f0d09fe9f821cb043161753f1a65925bba6cb6b43b9685a77c10b20b08494bfc228943d85d43fbab24050fbb37))))
(br 93
(br 76
(k 7 11 0x2648a43aa4f0ff624f1504e4b9f13f3be3a8fee648baa3c92407cc1ebb603415f4f3d0bf6217d9e4415f4f2c4c10227f6ea8baada10845b90542b49211255d8c29b6cf420878b6882fa0a09db42987c81bcec922bf93c1f897c88adbaa2232588ff7e6278275db1832c49e43a590464bb608b92ff3fbd577)
(br 86
(k 8 13 0x16c079a04847bab562709c592cc8adffaa139fc414f03c474b854cbc45328d98a28baa0a5ee13d9abe6687ecbdc4f3fd5851051fd93cd8211740644045b54c428a12ac622c98553424968456349ca8fe2a420221eaa27a12844021588a4aa2496d31093d50ba9fee74f4d0b34f4ff739e94a3f8a88ac622c990ed83f6529ff85b0842250864454909aa7a6270858408098e1e42158289a0f35d592ff)
(br 71
(k 7 10 0x7700d7f774f93045ad5b0507546aa0a584e478c9da20ea82ff3f276d07ee9216d8b2620888a32a6ef621047e622e91482309fed87e13ff55054d3c60908d5110ca98d56582484ba5fe0c416926a83d5744f5f610a241211054c05db4b0450fe59b5b)
(k 7 11 0x12d62327056c0d022330e25a6d6c053096800b92421e6b632704010586bb97fbf816e68934f3174bc6c6d42f7e10fec1a41e50629609e60fb28bba59689e61697cbc5053c1dc35fc5120e681ea9f36d21380fda7b7ba0b042d4f31fcb61697d3eec3fad85f4f419b29))))
(br 85
(k 8 14 0x1829ef63d8686a8c9ddec0f76c6d5301c59b65236ca60375d53ca7a083217dd89620e5833eeb9a0beec49c770ae498b17b8cbf82fb03312723f666839197b0e4893582dac580a392f7d53fb0193bcfcae8324f7909f937ebf88bae323fa59b69e5f61ddfc0147f5c82d23a4fec10878a66ee2f561c11cae2b8097fa7989117ba79e385fe775d229b982410ea7fed6058162a05d2816fa005645f637212ff1766e35484ad2c1ecfee9295f9b5b)
(br 109
(k 6 11 0x2d83cad4b5831674ad4f2730e4109f161eec4794f390d07d7f304939046e0fbca7fe0586e425fe615b7513c04a9976afb93f52e42f894f30bfc01775d1770e0d6b29)
(br 113
(k 7 11 0x2d5a407ba52c3cb0ba80f5393f9ca27759b24cbb6ab60226d82c9bf824bf8cb549e3b8652c7493a6d6a5b16748e9d51d203892fb2712ce95b09ffb69e3e22eda8fa6088a597fb15793987073ca0bfcee5e619354ea22ba0fd8be22fb9b3356a278b0bec593906414bdc3c7fb16cbcc5b11613fb)
(k 7 11 0xbe9e258b3ab17ba7bd95637cc8df66b6526b9b422593fb03cdc029980a5f62c9b60b264e83566030e2c56a721141eeab605ee720600cba736a821dc32f62581f36b6524780948416eb560f0697f9b8c73f502f390a673121e9e60bdce408b941efeb168a064ef169b0d701312ff5d3fb09))))))
(br 161
(br 117
(k 7 13 0x33bd84c478d834dc210580b0d05a7b0b1ba90f68d0bc7030f68e54b1d5d1e0afbe158fb0ee2a03c70b1331ea0c1eb28aa8aa371c570445b6799a9210f1cab63d8dc443d96c2c0f159097f85a7b0845fe1ccdadbbae83d5cbb8033d11adf8e5e0bc22088b9e9889b5b07c22268ea605f36822d26ccef607cdcb36b63745)
(br 157
(k 7 11 0xc6f64683b8ba79a6da70c6314a2d1a47ad85d1853766da189bcf436eba34841f18d75dda40c4c766c20ba6c141b772dad0d2deb923414771dee48d05170dea59a7844f46fc7166da0a5e0774f890b9e88d89113101e1ea8d470c46d844f6cc2d776313)
(br 127
(k 7 11 0x42d22ed541f69169be18c3370291463485845b772d670723acee0b8b0bc0b865aaa0fcd55a46907fba90aaacd99c3f3138bd7956cacb323d5c422642f662d050422e05cc85eeae4782d27217f7151a4e259c7884574c85e77c70b09eb520a1ea17821a902d1e3fe05572f50c2162103fba21058d13)
(k 8 13 0x6e421a484eeba1a4dc142ed699c6e8a069c719bbae814348b6b46e8a7e208437775d05a69291b8281f3ad338dd15446913c3b9bd0aa85ff1a0ce8d031300b965d46b480314b3bd83e67370d0146716b08f6029dda5742d05aaa563da359c0c0d5083ed26f6a1b91e8a3b8912b2ff5d0841416d684c56244daf61586cb59d856c2c18ae85b16b0858691111ad2c2429207961aa9586f1e87aa344d84028994816daaa84f3d13c3d270f5318f20d8d13032f))))
(br 154
(br 122
(k 7 10 0x114bc8709b58580845110665e11db1b42a168e27c1bedcaaa8510b6d04422b6a08c90ec12896828aa008bc6d45110d62a35b68580a3d8888a5e32ae0244c6e1140d04551544c528b2d00113e11b8a247297b77)
(br 117
(k 7 10 0xd836453702f570f0c46c138aa4d1c4c570d9166993bb9685d310d85e774733437d56f0bd160af3667033914ceb1351c22ab868a82188130f15ab8eede1afca7f615aa8a4ce8e00e6caa671ae2fb8b3fb457b1140b2ff0fc3f1b15c13c30f1d336c3452f8d)
(br 127
(k 7 11 0x453b9b8792b1dc6705fe6b15010b0396700c5a29faa813031865e179ad142ff114bcd6167f1a1f86b01379dc8e2346f125d57e1045198b0e554ac191dc176205a7832f226f62280b47026320985abb091a3ee1833c687f61fd0b8a8085b586187f7af042ae1a8846bee18d826ae5e298960b15772d)
(br 157
(k 6 11 0x5d0bcee4501551745dcd0dec237c5bca086f05088009e9bcc4470b610bcccd1b22c191e8fdbc97c69f99a791f8bb765a9e44dec0ae18773d31dbc8e9e05986de36452d)
(k 7 11 0x13231051552ff112a2c217f9dcc4516b010aaee8f31c378961145ad5c57409bc15aa9ec5aa20a01784292d158f616aa8161ac6df634fc89358ac0c27899ec7b03d0147b091554ac052c5be0204f1c5607aac4558faf7611047d8d0f5547ec107744cf61e9885a197d8b3f385d26b228aa132b03792f)))))
(br 119
(br 102
(k 7 11 0x156735bcae94505cf489a5a6d4c3114d14e91312455728095b0811794ad840b2ff124e517da8aec1336ba0140589e90975a09b93582ffcb14414b217f84ae9488a0142c493ff6b0565d010027264e08597f8ba2b00ab90b2e54c5e1580afe8b9530842c5d158087880bb1479a43901a9613f)
(k 8 11 0x2a9583a858c2a60165fe7212278bc2f18b09ad26340285d51010b073761ce6a9861e49868b8212aa0735a293243ba7f87eb168b86128209eaa722ae088d7d2f3a48a3baea985e3bc5a3c241882d3c3119490d3f3351a2e804c12882da86230816d4bcb50980a1dc777f0fd468687b9bc2a6087142f3d0c46524452e85f67f52e851bf1563414a430d14baaa561302905e1808168a11432224897f872ed775d0bec2f761dfa340126c5eea6b55d05e11f69))
(br 98
(br 217
(br 117
(k 6 9 0xae310fd27923b859038f2e54c6c8f2b8ba6206cdb1eb21923ca65d770d022cfd44ff3ff3fad390bdc4c872663e716ce0ffc9939039b45)
(k 8 12 0x1314bd8720982672174ce735fa5fe1cb08ae3fd8c4e4ffcfc069d6229ebc8186929308f2062600d8e9e66b0e514fcbc18c9862ba0bc6157132e43f11311907f0e692149067e51488bc2f62a9dc4526ceebb5a708a46e26d275884eb10ca88a2a10915b48f02915dc0c7c07a5ec72281f08314f35c9168d45168b22ca798ef724502262bad35a2c87a5e044c4019e9782927face3a798594f50b3267eb72261783d2f0bf1d3cc775d5c85e239453f53))
(br 203
(k 7 11 0x2d06b67291af85ec479df0c33948bbc2f6288264f301692ec3bc080818f8872d2d5a45ab38cf760692018f603e12f00f1193b898ee148f6243b89dca7980cb4d6ae82969c35301b19034980d4f313fc5386a65d09)
(br 196
(br 117
(k 6 8 0x3f2e87e5d3d0ff241924d54ee1a11e6e63818fc64593ba98d9368d0ce063f8b0ff0c07ccf4ce061175ac34ff3f3945)
(k 7 11 0xe104579e10306c066662c09e19ac8a3f6f27e175a434d684cb43d6380a0c89dc9140c618d93cf20f461198d0d0851e1e9787a1961cd3f530ad1969174c22f2d0c4b22f6380884e337627726b0646b59670306c6388e3dc3532f3585e06f0cba62c27e9230c14339483277e17b1c20a028a4775dad690a605b92294226015ac7945e108af22967031f))
(br 117
(k 5 9 0x5ca7fa4cc3371bc531b0bd8eb92459cf40cc3339482f53109871e7e2adbc010d5d)
(k 8 11 0x15ef84639af840c478264f38930c9e78e6b793f011312cc98f417ac8c22f57190b41969214923cee7b0425d55085b45d77690ef1e2102818f83b9e87e22621e9787e3fb2fc87a5e021a6b45917898fc770d35a131faca79e3802c58a40cd209eb26fea0093605933f5130ad4f31fac59fdc836234a5a4009c91a8f3ff03d4012f478fd99a0d4ff0d2213d8b3fc307737966b5a43bc580131613f5d53)))))
(br 91
(br 210
(br 108
(k 7 9 0xa228808a36a288f8b225b786c240b0f2d65d05116264f30ff696ba0db5ac878639c8788e9391dd2c7f437b69ce6f77110eebaa20c81aee36a607f44dc23094c1b011df1d3cc0887c9bc37d26b2f)
(k 7 12 0x130ce19c3d544c0c0e54c67144e42c1b2f5507261530bfc2c5f1a7e05e4f0e4582f45a4c689209271b06cde0bf0ccf1a3b9642f12ddc0a3fa4e1e18964ee2f0583e491dc2f8c4b01696ee2f14c5e0b6107ea26678b1fd3797d3cb40b4364bc3c103f4344901eb27717c2f04759dc7efd3c1f06c36344b609c2ad390f432920c524a62f1bcd69))
(br 203
(k 7 11 0x4c2ff03cce5d9b5b01a26065d976ce248be1c248ab8376130ee8e35acb3878bbe900b778605b38d968590bdc143c28dd86c279c4816d78244ba4088643dace78402c6c2f0fe92e848890225fd21e0c417d26b1b131ac011ad4435808685877511f1dc259dec2f1ace42f74f316a1f4f3ad0358212f5c7c530fcd9a1f378603fa49e66b1369)
(br 108
(k 7 10 0x43896e517b8787706c2c4f32f0d3f1a40d0fa381fd4f374878192c878d8983ba686d4cb1279540b1b0f07eb8e2686e24d65e1fe11d23bae8682fe91dd743c0c9fa817d236125d85fe6b010028e3e064ee1a1b0967)
(k 7 11 0xd034dc07aa91b0e061821bbb0bcd67204b3aa8a63114c64613585861dd8346cbe34fc2f1dc323b8ee324e249865f1a3603eef166199e346727c80a3044d865e771fd270f03eee2f13f43677e31641f05828920285b083eee61978fe97d3cb4c10681fbf03c3f829e07ad43e1f86c69824da481fe139cd69))))
(br 84
(br 196
(k 8 12 0x1263a42fc3550f30c360f22a341a6e07e1c35bc9543e3c83fd21a0bccf1a550f130300487f6e1590f13552b17624b5832c21e864be34755d8a63843d59a790f3903c1eacdc1304bf390d553f02f2ff7f21c02879fdc58b13c86954e4e91f98a19791e4e13ca7984257e91e4ac3c4dec53078590f29859bb498b062920b922457d0f61010e1a2895211eed8781fbaa908f828a630c05134b0f0c305551f770052bc31fd9870e61c680f4b2b8571949132f2d)
(k 7 10 0x1260bc2fe9550f01f36b6084bfcdc33c381e1f13ccd61a260601204272b21e26aa17d9e42fb1f118527d23a5d473ca03f44c00d99ac019139e15b2b1fd161c2b65667391e46e0047c052f29f09c2c715fa4561e26f604d3c188bcf430c4d4c646c4917c39265d07c14ac61828d6b21e9784257028c854964bc48b1fd13770f2d))
(k 8 13 0x1541b722606068b9550786c1a1200a3e0b55a1370920b870a65c8142cc32f1b0d00a1e02978792ce1a985e2ce185ff72054e5ac035fc9e5fe6135b385aa859530c4440a124c4b90b61064055c83fa39010b6b00a89e92270cd65f1a7e24c0b920280a3e2f355b6930e4485e6082e197477670f30c7f8b1645f1a365a078fc2118814079781f20b13d22982ee43f11a2fb870331a7e1ed626e35741f2e532010b677b))))))))
(br 96
(br 117
(br 167
(br 169
(k 5 7 0x619f97895c2c99e4825ed036e2fa1d23246b615c3fee20c91bdcd839071d282259b03)
(br 97
(k 6 10 0x230083957c75f101adee2d9c948470ffb885771c706d4cc713d45c079f58beda1905c6f7c128d85e6727e247365083f13f4a6c3c5f3903)
(k 7 11 0xe21e06404fc9b14a980f1907252a60e4a40647d21cb36a626c3c7e14a9e18e70d0713d030a54ce42b8c82c6f26d5dc43fa624711423271030e27e0d9480d180185878018dbbe5f73646088598443e6c172903cde06da394391f19b019ea99280f2f12b86f5330c2bb888fa43e6c119e83455a104fd21e0606e8d860bc43ce739e929c7)))
(br 146
(k 7 10 0x573783d013101101002030d7d910f4833780836fa62e21f85d170fd441fd7809c82de9928790936758f4055e0423d31512506f5718a883d088fc80b8a2825450aee20855c21171cb4a064a1e1748b5e1e929c4e4290573f43710d0b)
(br 188
(br 102
(k 6 9 0x27eb54aa271d21f37517c43e782390701e4203c9c64e55d8e91f1097940e7e20786cdc8caf03c941923459b)
(br 92
(k 7 11 0x1ae114dcbdc11e79bc1cd738c58d7139b8fdd4b127e81d26eea410f56d2708a06e286189362923136e23d8c4cd146c2701ec4d7589f987d374d81b3f8b7f26c67d88390cd78b6d06dae172ae51989993ca83671eb19)
(k 8 13 0x7a09dd412ba9e8784e19895557cc411b0553da107a320c8d78b038ad890ce4118c87b33451b1541eea9c8c922aaaf982319105146c3d74c20a28861910c337e2139c438a08fc9bc3d4e47119d648a1b73c643c388fc833061f108ae2388fc82319830f8df88eb2333c823222b887a8dbe81b62c6eaa22f5466847c046aa6600d547f17421ba44b22315c46321e07e623226c4c0737231b49)))
(br 118
(br 230
(k 7 12 0x26d144a4116c250ba10e22728b7b8031544e43364a1089b0f9e68e2550b1aa712ae68e2550bcf32d670f09c9fa2db38e927410d08a13acb38e5d513ad89fad51049c47713f3903d43d75e6846457d0041998be9f81a1183133457d371b)
(br 209
(k 6 8 0x26d92288943c4d87ab3422cd8a5f46cb4391295421275b0311f3148d8b223004717d31393f)
(k 8 12 0x48a07d6d23298d8fae2de2a88a58b38250f50aab681e0d710b10445104341e4e1b55dc401198466298be8d8c84a15c8e042300682721fc41eaea410d27057118792aa81baaba48c12aa8fa628a0c48a5aa6367a12905925d9d4675b0b167d52a89cb43c4127e883aa00d049ce484a10556d0b108710b1093646deea20161f21a378d59b210f2504e1a8209d6cd5138dee27e721c4a6de045e97d233d07f7d37191b4fb)))
(k 6 11 0xe41b1c8f9892251c8181a2d9c9488a31021250f16ce419228dee871912289251314d0648a2cc3272467e3360e4513121072423245c9036f63a66c390313d1)))))
(br 115
(br 127
(br 154
(k 7 12 0x3431a68943f2fdf0e5ac2207cfa2208a28223201c5c079b19e896fc18fc176ff5f497ab807338f40d11010545fe129e8460c0a845f4673f11923023d24512b789907db3874c4ab9144a5fe37b80f3637d5c25cf39fafa4bc17f589a1fd338973c39d370472204dfe74d67016b0b)
(br 84
(k 7 10 0x291433ac9189e0f90f9060fd99ba9366b2db31648a22d9a68052f228551501d7cc0d24ba8b48cf4430390835b386b672d20c07d545898b88ab31ac633688ac85e6357330bcd60144e8c0e089ad9f3c18c3ea27d2219ad9ccf072319)
(k 7 12 0x132f74d05ee0706417d227aa09aa821590c8d616ce01621b18102deb02667b16d0fc8707338c8788130bfd9ec43cf541c8725e6098e4bd41c6d17f9365e6ceaa461699e33118c82d0b53f42c16b3acc0817964bde8c0e2c8b2d6ce9a5199d54a4178986b811d63d230bfc846b0bd56705ea0e35b380b02cd85e0bf943f339170bcc7e7371f22f5135525)))
(br 137
(k 8 11 0x3480b13a1014c5450d605870fd14649c75912da3d050daa6051e9880ab20bddb44d2f09e67176b0b00a63964bc338bb5c389ad23252117ac39cbc149b05f661133456d0954d2f989528a7a358440a1ae1c8a4e22815360fd87ae72297b979ad34be328201a26e73d0884a9f4f41464089e80d3d572f3786f2f00257876b0b00bd23715c2f7059b0eb392fdf09e3e7d114571)
(br 122
(br 169
(k 6 12 0xbddd21f4023f17f31047cc4353ad0dc5eabf061c0f983d5b42681ead56d388f9ba802533acda5e3257fa1a0f08e9058870f7a71044534341672bc6d1b42c22e22507)
(k 7 12 0x14db50564161398a0b810d09e7c21ac8c16ce14abce9270708435b381c8c039f88c97a5ea68aee2163584113e90e41cbc3e43581c8c5e8f98fc402b201ca400b5de85c0c380ca0f083a66f54644f355bd22c191112e46316f42dac0b2ff676900ada01557ac2a82d99d6151c4ea0cdad55b46d40e285808816f55e17844113682878ea80a0b5785e829a179aa0e6b7119a1))
(br 152
(k 8 13 0x255ebc89827750ce3e679d5410eac50b027412f1064455253de1019413f5e99c6286401bd6b79023bd6b33da82341578ce11b5de8f984eaf078705a7a268c9024d082325e904f75410bad3d4253d551f3041192bc827baa55b569033aa551bd4c54fd314413d13467542312aa8f981900b7a169a33aada8eb55128c155af07a10478a02f16043d15e332e0c9997aaf1bd6c42d3417fd2e1f99f38c80f5753d270d)
(br 157
(k 7 12 0x19d4202d9ce425e10875a10d9c7e7204a7a45ad0dec2ce9e1fb48b389338943190a2f0e6872a12cc2fc7e11bc054829e267a4a106b41bdb507847e8af22095e16282da7ff5a3f04f3a89b68f494e51c4fc192193a7981911065842c9bd050d9c3426854e410a2e08164567114fa5789c34440360d679ead2507)
(br 167
(br 97
(k 6 9 0x710321e20d50871eb0643c517041b47a5e6460c81a7a4e13d45c6f22ef826d6e2ae1bdc422d9b688bd6679acf4941eca8de457d09b5e270d11)
(k 7 11 0x1422ab48fc19104f78409bca274f3114bdd044f508e9418710fd221d141ffa09eb59c9f82799abd26b3d3901941e987130273de922982652bb58941f515b45ea28c8e935978a65665ea29ea0f0bc81e9c5ac4c7e5789c262279475b8b59f9ff802f1c8a3fbd4d0fdc4208c89e413d274f30229fdea687e0cbd8413feb7108a322089fa6793d27e90d))
(k 8 13 0x1fd8b680f921b685fe7a1f887cc6b01c54fd04533deb0800e2de97f97a579f887ccbd016b4d04d589d5adb461135ac643f33a1b89d2252e4396712b087a552ff0e30e315a50f021c894f5aed44508a81b92bc45711f709f0252b7cd6af454d03502450f1c11c55e1153d4382189226b011bcbe46722a2648a5c88a02d6e2508e30e0d23671541eaa97c8c2685684de015b515c55cd5285544f5f2507)))))))
(br 119
(br 102
(k 7 11 0x1f8a413148c90b3f6f500a5e30c8a7e22ae8084d2ad7e864b591535bd42cbfc57be181a262f4bdaf7c3359f810a992916b584bb0a70ce514d6cd8d50e556b42a8c35501299c9fa182509a17828a09adee0bec5e6f05a4d526954eb09a1ea322685e0d08eb13f42c7c2798453f44a4955033061b5549a17829e0148e010b114627685f181bd5342f04ab9a6f03ebe6ed5f3907)
(br 109
(k 7 10 0x184d6174bfc5d6100b92d76a17c472b40454a2722a992ea56a7e08381065c627dc30d0fa223eb4dd7820e5e1780fd45432e4bac21bdc73be064e4535a0ea62c8c40a238051f5c32f05e178c47d70cbac208d85ac17ef8a40b1788d8447310749)
(br 106
(k 8 12 0x1f07a4a05b5816bb6a0f8b1d70f754ab6a9e6016d402da978551f32c5ae1eea956d5245d0177b0e00805550c97948fe1802da83d059704a3e6b5214902f6a26e68354c4daab145f6a8c8ff086082988113d9701ada0bb7c22253d0ca987a251620ceadaa5c6b553909aeb0fb0a505556d0ce08581cd9844608285b681f3c103e782394f05f782059ccd87260af8dfaa84b8a088c8f897eb014164d9085f39b5ff5aa84dcbea97eaa7a1082f142118862eb05194907)
(k 4 5 0x12405f0da861e50d13))))
(br 109
(br 118
(k 7 10 0x1c8673906cb918279741003def48472f021488d54550ae621ae21607a4e711c446360d8ea72aafa07d70c0e620cc467aeb972f0840d80884b10394cf8de0b004f4424606444de034040e17883f515f4070b7153)
(br 124
(k 7 11 0x633ac7a0c82d1864da85829648260232326ece21746d61c68c235306272278fa15396b0b0708ada19758f405b68fa7a0f436fa0b668c999be3eb5de80e06df5ac8c589d784193a9c8a6314f1d79a7917fcdea0c9be6b1f31fb7d1b712f)
(br 116
(k 6 10 0xa60c9d27a5e2c41ea5e308bca67c3ac3241beb587924df037bf8e3a77d1441beb5978c22ff2044080978b5859185fe0023fa6f3900a9a1ac202d8524450f432c722e18da196b2fbd)
(br 120
(k 7 13 0x111e864248fd845340f53c8b2314903f69a03f69ad61ea2f98562c2d545928c926218978d855eb3a419ddaa9e86431308ce022d924165e623e53d431910bcc26a86caa0fbe0980b6d1eaab5ddf181a5b07a81b162dc182dbc49318194905b08bfc1ea483dac5e5e246308329226972d60c535842c312fbd005195303d5318bc9789a1513461154f03e49a358a8c81f615550b71)
(k 6 7 0x502d3ec2fdf0365eb21f4bc2bf4b0938c20721c990fd004bc5ac8c309ac5f9a0b057e961304e91b2f02c99236b7d71)))))
(br 103
(k 8 11 0xd711628c155104646b8c888522ade97fb48f8a53e8aa421e06888d70d04bc22f42c35240282c5d9e08bac7a21250f6105d23154424a1e5feca11584c1071ae0ce0d284c4502845543c2af58572f71917f841008c888f85533308623687dc4ddd19054935cb61903eda67a6aa8b14d6b9c4bb55610ba1055071c4342c096ec83ca388bdc3427edd81938e1a0c38f88a592b89b07233545b07a93908bb2f71f26c0b128662545bb550f43)
(br 101
(br 116
(k 7 10 0xbc4c2a6062ab428749bb13fdca05f0da827b101ea9e17f816c363ca1a0bcbc46b032a61e9782d857fc156f4e49e1bd10c3bd3d0597fbc84a010bfccf51894bc23012f109e1c1182c424a2d5ca4b8e470d5b1cf03dd575f29285d1f123e9610f)
(k 7 13 0x5ebc80f3269c53d1c711c4643c62b786d7c38f2823e58702f57497ab80ec62f10e9bb8b8703d75929780e25059b19c33c2f949438897971c67471c4466702d760e05815da1d6afca8b7f5259b044b7dc42d5d220e38eae5e3af94942f123e9610f2d))
(br 127
(br 110
(br 97
(k 8 11 0x21178da4d0b35c3632488bc4defa281405084d7220297932050bcfbb0360a33b04c14fd2680a9f67eb859821b2f2926cbb2fb10f77322ec3cc9b7d5f117c57652528291817f59bc339a1f132320d95cbc35c3987368afa0a56b8127e0932ce570b7107ac24dab87aeb35c5e635b387d3dfb44b8934a7a0ff58cf49210f306b6ff59181ebadac3f4c21ebad9f361619f74cfbb211700ba59b0525)
(k 6 7 0x58bcb25d94661be939985951dd80b4367cf0c3457d05b885ee0bc4a70c459383e652ce4d886b214b95ac451ad9c6ba3e9bb87))
(k 6 10 0x95566c1c7f66a9544ece0d6aae911dd8e90f8be938432abe8ce4252ca0aa19291f692b435db49a05445c41c6bd68c1d507191f7b))
(k 5 6 0x2c395502f14d5022dffae323e2282a16005acd507197b))))))))
(br 159
(br 113
(br 112
(br 178
(k 7 12 0x1691eeb6a003566b96b56daea7721e89b97a93028051fc5b442b93a1809fd9c20290e4c0505818d21e649fd6854a5bb8577f6b92c645a548ae02870e10c963200de8e50f2b9a64dc1c95b)
(k 7 11 0x3780bb6278de05d123c0b2aea2d017a205862db059b47ada6818828bd1f66144fa4607982b781f810b65e8f4d0b6d2cc1f61c02310f13908c6d20d341704316d886faca062c61f2189980a07c83c4bdb42f47a6ab8c97a5d119ca0200a0c708789371c0b00afc81982d10685f607f2d698639871f02c46051caa228c18098851050ca518301db77))
(br 133
(k 7 11 0xc627b23c1905002d2ef6a06d0555b5019b5690e52ab69ae4d19657b0d2f21cd20c7d6462136c420aaa92000bbb3956ab6ad20ab8635ddda40575b5370c155c3046f2005dc51235539086425a8282dd61c7c434d8ee1082f441f05cdb482105e889336ea3180a0b3f10140bd14dda8310b5102c31052f017a24301c35b)
(br 119
(k 5 7 0xb68770834cd8056d744901649b56903034015b3f)
(br 84
(k 7 11 0x18bb99a4c1783ecc0f778f01e2fb30661ea317ab8c84d8f08632624791ea366079b6ba1777010326dcf00c926d879982886cf2482ef2d4ad4e5011f0866e1895c02ba1218ceeba3fa31ec26f0cb554553282e5743371862e255b0f211be7210a49d2030cf87abe51562c7c1b9886f3612018424a1ba6cbec5b390f23)
(k 8 11 0x2d82d9fa8f8c693523e80a920285da8242ba6cbec72050f01c8fcdaaa96c07bd9cab6549fd68dc049b02c5a3fb51276a4d849b8d102a480517dba9d2e5391f8726c5fe23d366eea07ba47e72b65e603ccc4d8d2eeba1dd5c3c54ccb3c7717e3818581f03057770b5d13b9e0b95f1c3c842895ccc3ba745fac108b95c05da9361e078e15f94eb496323042ae10cd96aad030525)))))
(br 109
(br 118
(k 6 9 0x18e00f1cc30b0d15f5a413c8ee1dc9db4354c1c86872295eb38a675884472e82b6648a4671c9199282120ca413f5b91047d57e91bd74009b6218739c31d)
(br 146
(k 5 8 0xdfaf18e0a5e31c8c3c64908deba120435a10bf89dd420b798242b6188037221771d)
(br 76
(k 7 14 0x4c8abd6008178eda03b324251ab8c80b89638ae325e9658fd65e0c842a60f0868c6d084ae323ac61685a42082fb062103a5702cfa1e30f8e321fa93d41dad03b5b724b892519d03ca21e20d891070db41455168128217a2ac5284fcd9aaa2d025074c690120f1555025067469314e9638aaa8b42c2b918a4c1af20869823061f5c5a411d77)
(br 160
(k 7 10 0x2983c161d8914c12084e4771c6514c772c886a50466108ed181e026640929a905e530d04853391dc7021299ca08723a31d8ca9324dfbe0253469fe1180399024a6a42fcc381e2f031dc426f63144de020eabc48211d1bea529cc95251144dfbe0253460a42c032f2986529a321c21c91dc73ff)
(k 7 9 0x14c17520494cbd515d0ad011db9174a61b83a29ad01a30120030e1e23b320eabe38df0c94e8c6d15c65d677c70054fb0677c0559890040eb6859be334675802648295c645377c71fb2f)))))
(br 103
(br 118
(k 6 10 0x678be2292367015b01a3e600f0b0c740d0838667871f0294f3ad26f0c30c849c462b928b605e246db212729670f0031bc730ee4311d55d74759181a16212509)
(br 146
(k 6 9 0x43b391b287821250ba25ad0772fba134b3918f85d6f0020fc3210b9055100bb8e8128790866215d09)
(br 160
(k 7 9 0x3265763f11dd447ca10f0322101402ee3e0770c65670f3840f70f48511dc333d7ace171202ed4770e852bd0e85a89c20ee183ece0230c5236138e0ee52144a482d23e192eb9e0059f921b2909042522ccee212717164de211b42f3d941f354a541211da3)
(br 174
(k 8 11 0x17231c30530d742317246a2121a484465aaec14a1349f88ae230d3060aa23e144eb252325c438e61828780ffdcb1c6414c3852d24ce48aec70f21a32b4120ee1863b7883a09a92902e15210f0281f2e9630f1c326a4868c618f9863a6484dca7f80851198a9010369f15c71729003525d0571c8c652d8c1691fbd264654d2b92e31511d0158e18a8821c7172b8a2a199250b)
(k 8 11 0x9eb593780fad04806ce4603fe23170571c2959eb3142528b686f3c2c03082b670ba8e83a4a5072424846f00c12ad8e81e12425985d128ff9d753321285fa42024a44bd78e04812ea2859dc2d39e162859c034a5740b8786c94248e6c31176ba19251b56950a79de80f4f3638191d5d15c97840fc55ed5760f03e1d1f307e8859eb0c8c91f3326d4c9bb0790a5d6936129681eca648fec35ed5a50e0f9b1dc305)))))
(br 115
(br 89
(k 7 10 0x1ead036a10a4342423036f43b8d94a9bd811acdd8c724d643c9c19e3fa1eb25209943751fbd8703c3e0b24c8c2658eee164a290a6c61321e23eef7ad208c6d4274b44521a458ab7514c3a8400bbb48f82310b1a489d17352ef56791bd0c7b295341)
(br 161
(k 5 8 0x99d3ad242f0bf855a0a079080da5fc2523bd6bd96a014ef535a02ad46d2fe1690b)
(br 73
(k 6 10 0x120f019091b26d821e522b86c35ece106c0549ad69036921120bc25e4d836ea0239d1f56f08c32365212820e8056397a09137607853775a2bc99bb89bd87)
(k 7 12 0x92218632921afda980365202938fb1264621a907c3bc09bc7414458a504d2a75a438248714c5e83c20e8a4458e86936d22d1a5164c94a0d6e39fa8160126c146f72f1ed0eb2028040fe8281eb2573314f3d5e2489f6f2c83fa0aa6835a1041492348053f100a7e31fabf6a609b9087290bd0784691190e4e5a94c9b0f29024595341ad00a2f69bdc74f3))))
(br 117
(br 102
(k 7 12 0x1ca62bf6c9178846251f30252f10f7281ca1918f9b3893d1219fd8639cf49ca6f08c6d4c0e44bca1aa15d0741cb39184621250f9b02cee10c2cee10c5c8f9c4dac47ccea2558b25f55c7e8ab23128f9a944d91b3b7863cda5846dee39084942ff3a50cc711cdb387877530e99d9b2319ea71e3628ccec301c929)
(k 7 11 0x1485d29b68a6eede10c87242f5638dea637c9824dfdb5bd74fec290212777c9082a602d0cee5236084a45e1498e4aee1e5a072575fb648bc6b42eaf881e935724cba62c9b5174fece906d4ca15d1744a1f364984633bbf385e6a533b794a1926f1c00bbae84621250f067770b1dc8c3236108ad17ad188f2f56701c9297b))
(br 119
(k 8 12 0xa47710e8f097a28805770c118856b7a0129d69865d3fb03901443137bd207d784e1050842107cc020b137b860b877dbbd5d871d2d4ba5aa7990e082257f7a933c3105d71258ed7a45d07c00eb80a2490b1dadee181d24908baa7c2d2144b95a82804a65256a6cb201c30dee529b02c0386ba3a5a44f31d6154b209244bd252042ee1082a580a0d34e880a02f387cc51299b1bc315143c3bd5b)
(br 127
(k 8 11 0x231493660d58e89b35c9b67231f0e44928df8a655652903e10d58bdce42e97b8ff57363ad244814720e8141d39c92ec3f42308c7c5d1d9b30459a5b284b271f297b0c333c02058b2d15596ec4582117c32d08cc31765271ec0bb3a185e2f105e346569653ccce2eca619bdcb210c5c5fd25a522258fd23eb6d740cbe8ee3e0ced8ca2921a30049b05014858e3b98f662117c31d87)
(k 6 10 0x29e900bc3050a3864182c0147a886ad9ddda47c618fa184208c0a722642c992101fda9c936f9c1627a40cbe8efb6ba0c8a2ee0cbe80177db00a430121c31d))))))))
(br 87
(br 195
(br 113
(br 175
(k 8 12 0x4987e24a0f0bc2b8983e4a7e23e82a3ecb404a7e21f23c815447c339c936261e3c8cb321b77c94265f661c81e6db0f93351f2099f8879b62f17d0cb32132f19064a21ca5e27e2129fcdb3a0f9a88f8059b0f5d1be9e203665e51f978898df2f1931a23a0de51ab2ff177456c0e62020181c8703a788140d6f8151577cf45121c51be320fa80fbe7bb72637fac348f88b4f4945b03988575fb09d57365eb961c27fae8f37ae52f11349)
(br 161
(k 4 6 0x5983b998f9257409f64f13d49db05)
(k 8 12 0x62060f0fe689319328c194936c3c141e5b42f8732405ec189dc04317924aa8248cab8c45e052d331dc5d990984b8380802ba62004c400a4ed82e78ba0185bdb0ca4828132f0fcc4511756c19490501af026a48c828c15d3c851011f310ee31192fbd021010a2ba08704b40b9ea482ed8bc010076d9302a48029312414b41ebe924379c83fa2202ba6236c1f26dbb9789a2f2487711044f404c41fd1f59407ca6a48284ff36878065e3689c0f94d4957191d)))
(br 115
(k 8 13 0x654c921f8920c9dd4eb4209fcf847e075fcd375b8e7ea1278416a983d2302a4d69286907d68ae0c82f08fdac408f83c3d2f0253d41355a50e93d20311b3794bd9a41694aee1c18bc97c5a83461799360dee5e6b1230e894b62c16b7b94887af23e66c2f743b7b9fcdd417993c3ef2208c80d9563e5aa820ec3a48debe720e064421cbba98a377124655c6b6382e639ace53c424e3c981e5399230691691a48b31e918e23d77532567)
(br 109
(k 7 10 0x1c918ba608e41ebc2f828cce34619c39c7265ac8c3c189dccc31e85ddc456ae91a99d237bba77c6083de97a2911e381b192b9be7d236b2f0f45edb1be3c656084f07395f1dc39315d00adf14484d7b6649890e5e5a13fd166b0e41cf435828bc0501c930c056b0f191d)
(br 119
(k 7 10 0x14023211ae831192f03dc5231880f3231881f72687c8f4146525a40a41c04071780e02321e8c3c9411caf8427481c8c250941c152427ded8dfdb2312aead86b039e803921ac0e7a02807275421014646d8297a467a9217a620c82e18337211b584f41608460539075f02f703a7ded8e9db2307a462f545dcbd6f255d1d)
(br 101
(br 112
(k 7 12 0xbf664d1083f889b6acab4d354febe321783591815245e330e188840454d75de0415c64299cbbae8785a272ad6cab17b84a0288d262c8b3c9cea892095b586bded394bd42fdb081ce4e55ed5a79e8bdc3128075b5f05e82651296839015d6f)
(k 7 11 0x9220af53429aebb84614d749429aea081949bdab05fb1ed2f62c72a08a4ed12416f6ac7cab438462eab87819b1002235eadb78a636be396fc076712d6227d7d956b6bb42f6179a4a30c8d87c2482832ae05eedf20e6faeb1c8c3cb41ede831930be2d0529a3042230287ca042301494f5242f52c1edeb0d59ca3bf0a7f8c75e9ebc80c9df1cfd42da329530cf9e230f65))
(k 6 11 0x28cb48f869618c8e83e17433163900a0c83c580e7208efca47dec6943b2986bb1ac028ce19fd89b190e7a4236b26c72bb5a3a0288c670770cfec015bdca4050bdcbf2992923072d0f))))))
(br 213
(br 151
(br 171
(k 7 13 0x2490856025087ad72a9c83d510e404ac1590872023ea0e0e44c6e378827a122f4fea02560f8741f3701849b32b9b0127a6bb794200958a8012b490e2792b51079d30ca10761072024912451648e87cdc2483893460608c6655ce81beb89d573b62556d0c89d06a09e849d25d0041b49231747401bd2b11)
(k 7 10 0x22014c837723207876440ac07240ac07276c1f0ac741f22421c5b59e33d2402209c68c44c233c83461580c7ab807014880364e7946ae1580c7b782604c138e9e60e427a4ba0dd5c6950b7d94403049c8380fae885b791bc7808998f038018f571f31240c2e8f83717499b2b23))
(br 206
(br 113
(k 8 11 0x2d220605a445d920d617920e82eadd787484af1ac378f710b91011c44a0e8c871191135871c705bd3058ffaa43c1d534323a059bdc4063d5c0b0ff8177a33e7416ba6897a3f2e97f8f2389e4323375459ae553907013134447ba9b86eca15c06ea03c5928019faa81f3015b15c4f10168839c86e23de51635f28087e0709e68f90f51fff287e84f36262cd44920b3443907013123)
(br 127
(k 7 9 0x37e783205c064a420963c2e640b07e16d60d6e217220200200e78c9389e6c71d06f707990de24a313710851e3f123c2c955c56bd96c2537039556b3f05ee7f5252e93626cb5859c4c2ad08f612030c226292d0723)
(br 155
(k 5 9 0x56c1212e290151908c42ff479842cdc09518de0217f972c26b0b3f)
(br 71
(k 7 10 0x14f070c2622e9185d07015b0010714bd8483107406f42f89187b670107075843111948981b0e83800a8cc41293a3ea1246362b8a64629989e80733a9b7a0818489e884166f0100e02288045e22480675848c1d1ac8d5c2e97f9865d6107a6f4d07313f)
(br 120
(k 7 10 0x7e1b8f986f361bb08aa061b86e5b3d06212e22b8c4fc0095c4b1e610b00c26749c4166e1195c627f3ff3ee7287cc379b02d84712a818553d08cfc048dd542c09719f76fb1741200463866e07e95c62613f51)
(k 7 11 0x2318d78627e5182c0c168bec742305d7846312b9f85f1d0581cfb80baf15c627e2982c0dbec0fcc54c0315e0f3ee02de1742fbd3072d846312b9fa8805899699471119f802cdf1c07015714cc44dce8451e098a41c8c24119254611a985a0bbd8587e2928c23670385e79b7d892a305fef6070b9f7031b))))))
(br 74
(br 113
(k 7 9 0x128bc252308412d980e1fa462e10e485e21378d65e978589e20386e651f3178cc918091e368f411191d00e8f9901ce5c447879286b0663e640b179291ab82f05de83d9d05ae81204a88cf9d0b2317a3f2ff178721f3070131)
(br 109
(k 6 10 0x21079b14316d1b4323a058c43b52008c41c9fd81c390d1d0045e31299f0c4012fbd0365101378c489188e55dc40115c01394f107cc5e235af895e646b03948ba073123)
(k 8 13 0x5203bd874184ae4a29072d09e0e09462294f3748bb861e9dabe5d0769af01e7f60703c148d97968e972b28360f64c580f07397b090521a188164ad212d0857c75180b312b9421b024f45c94c311932ae0049d0bb93102e164b3ff3ee05c94292317c44aaedf60c28f650d016ca1482305b6d88f80e3ad20c4460bb10c4460b55a108c2554b1c0e1636a200f3610b90928524605ace0725570f11ec302232524231074b9bd0bc937)))
(br 217
(br 41
(br 113
(k 6 8 0x109a0200d9978008c8e8164a0cb8ab8115d13216060bd441d11013123f41f8d98645c62865fc19715702c07513104c62990123)
(br 155
(k 3 5 0x2645216313f)
(br 197
(k 4 5 0x1b0702e4a313700462573f)
(k 8 11 0xfc0302e46312bc08685f3d08caf02d2308aa0742006bc7e1f82406044c4af021a0798ae9a2baf88257129e816232bc0b49320c988941f954c44b3ff4211946621182e52250b05c090180664a3310940b13579ff1b9f70fc710ba46312bc0868060e87980b575f154be7a02c8caf02d21182db6118c43d575502caee3425194c5e1f8ae121b47a17f58fc9325712d282e234cb381858db7d862010482b824ce363d41016ced20d838186b012642262573f39))))
(br 52
(br 155
(k 4 5 0x1b8c932425e8580b3731)
(br 197
(k 6 9 0x1092cc8bc230966c5c2f11b082f8901e647326d884cd2f8588ce4049902e255c7f50dd3cd460257c469dd1b838460e41c6d2f012b31)
(br 190
(k 6 10 0x36c4a0b8220322122222e012102e4a160042e260b9282e01992300380c882c61191302e644aae07de741f76102cbfc048fd4c02a31131)
(k 8 11 0xc8269912858b32526c4c3381806648c05be84423eb0c22632ae1b4b99d0b06444c4eb155b76631554e2160655c19310bca6460963f43089d28642c6c25108131f70885c4d97e85e648c231080fb89c7844655c3dbec6d02c5fd67586462759f48c190bfac6117b6858d82f0085819170222f1134c809181b0100444c47d0bfac710c88ab9582e3ac7dc1700cc8010f336864448c11f58228f2107dc891119570f1f9))))
(br 63
(k 7 11 0x1d5e4cb380317c4066401312b2e45e0440cc68c23132462f011327217b285e361586c44c4fc32484250ba505c8c2687f1272078bc44c0400dc82e9c808898c880d3d04e84091f86e273ee0067a1a1286e274227984c6dbec3f0fc0e0672c905e4605818d60cc78bc04ac0c8cf0e8cc7898117123c66243d250f57)
(br 171
(k 6 10 0x38f9092502ff09375ea79872ba04f487e0881d18a217c5d46d2a10ab425ea88be093d39070847a0097f8bd519d064025e07c4f432064dade23d01112b)
(br 179
(k 6 9 0x73383f15919c8ce091c4ac7f124785fe16478ccc86e610083c612f01e2b273881e3a322042b3d013e8bc67038ac3c8c4c75978563d0b3ac7a210f25)
(k 8 11 0x864308b8113d0e54406441b0643e43680a897803cbf4064b32488b80769078093392420a2022f890bfc5f321ad94371b291665e990240e359f8ac04e41497e9841586c7b3206488b928589b07dc090188944e57dc091acfc0e5237885f9c73789481ec2088080e9104402de22e2604f1c5c8466cbf42cf1f4c22b9030079e38789b083f1b3172503ca2338ff656067486d8f088183e7365fa1700f1eb04ff670d6d1f927d46d3f93d0da5f20f351019923))))))
(br 63
(br 239
(k 7 12 0x250b816c2c93273d720c94c536f324845d0a7460192c785cc992612f112b90b308070b51d283a249f83e656ba67832221f9ea99888f01c0f67618fb1460792bfa8fc128783d282638c48064a3feae2e82403024061a0480c1f53f393d07e5f9291885eae0381b78091b9284ace1c838c2bb42048121c81838fc6c27cdbe41cba6b00c2e57250f09536128181149312b23)
(br 228
(k 8 12 0x64021787c922045ad22075af6c04f42f0e25e02de05c4bd62f05f3d72174a6292fd0b80d93320acbcc9078adac042c290fc0915cd8758fa9c85732065fa17e43d84b3488b93ee0f0061f3992b007324cc88ba9e21ae64fce4048c0cd09bc2501a8cf4088f4943085806e54606c7a4a2fe42c3d01b951cffcfb823990bb3a191107e030b00d4cf4892e8de045be4f41c04e5920585e3fe4e82d74492303d1107012b31)
(k 7 12 0x1d6460b0c43100ae846992b92867460dc95473ee1882201cc91846ae449745b810139a105705d294c021f91cfb8eb0895c3f01cc918063f01391b0064604532ba1ff2648cc4253885e47abe91ab8032301f978cc9183ea11310644644b8ab8fc875cc91932163181012b18408c88080fa97ecd84a1f55f9230260647e625c44625570f0a3210dc2c7fc312bd282b2117a566b0b01c9)))
(br 52
(br 239
(br 171
(k 6 9 0x27cda162ce7cda11a50a2da2488908a261178322266046da1b510a6925dcf1741b0bb9124125d119d1745f04a8a8c2ff1757225610b01b6f9d308125d11533d)
(br 179
(k 7 10 0x38894f407908f584a33586b13071fd4490725a50379b3089a64718904c0e478bcac947fc03c4f3c178c8e8162f710bc1ecf85eda164b8e1440bdb71ce57dca507b3f8e9e2478acd7325c91e2fc70f5ac4c0b3ac9f3d492523)
(k 7 12 0x1e531786e071c8ba0731dfd44c8c912448c532648e6c5c2f2645e32299c5bc5c8b8252ff99178584f12fb31c9e2721581e6401eaa1b1ef5a481e039ed992918180f1086d1ea885c8ae45e31c9e25f6174fc5d4f13900cb3af2503ea2d490d91f21e2646c203c84bd0bc9)))
(br 176
(k 5 8 0x4b4a2f01e76646118365e06c90169a059e9883886c8c4d31074789a712f01)
(k 8 11 0x64a50b85ec26280a8808b58080eb580ed8941287a8c1d01913d0943f24e8014d29403d61f6c5510dc7eaf2e6f72428d7894f42c0e44d84394c8093aeb030cc17c8c88849088c83cc2f0bc649269808df58fc81159b093a02a24e8bf2060584a1ec2094fc40b19022566b03cdb64b662e0442e260e42e0e9e235cc809e918669d0473a221981b19111f96498a5280e029a0fc6d8b3aa2135441f706d34250049aa20f3a2e4041c83a8b08165fe2894c9f01113d31)))
(k 8 11 0x2008c8c21e80c88a6012f05e06c90e25e02de2640cb95299e5ec25286e3fe53171858f9228b251e638acbc3f6b010b0bc0ba50bc5167ae42d846fb1c8ad74b306444030e41cf54cb92e857b7b9c8395e712b01310bca2348d2df62b030a2160c837d6922f613ac14a3617d69ee0bc17d63d190661f25102cf6cc5c490585607512cc221460d667b3a62018990735cfb803071acfce43f512bc132d954bcc3d1d2b0123)))))))
(br 204
(br 171
(br 151
(k 6 9 0x427d00898565c944dc370183ea512b9b9d1726e076e44d842da68b62896908f4140b9e54bca0eeb83a5ee27071943a0308cba560e8482a0e8ad6c5cce805b47a1b3711)
(br 74
(k 6 11 0x75f01da43fb038b4243a83ad20e5617a1b162ff0b42b1d073f0a5211dc8cc3055130c0e2b0108cfa32484473a038084800bbb48f80a9217f82eee0bdddca96d050b37)
(br 63
(k 7 12 0x700386b600b46820039e914f508e41c0c0739452ca13d7474072d1303ea9107d70c5b894fb5eab4fca10011fdb912837533ee2482c61dc81c057ec5485e49b8168ebea8c372e8b42c2302a481d2ff397451607012b)
(br 206
(k 7 10 0x4131f96ce40b0fde45789d2a7837e51fd0846013947ebfa7917b95849232982c6c0b124890b61085743d10a98ba49230163601c4c7e9f4a07f7237c83d68dc3f07d41cac04ffc5b019360ede8997a7e1088c3f0380959422b377f7)
(k 7 10 0x3b8f44fb119d092092305ee6e3f055102e7a0188a981a2d2d8ee12945b424828b8e85807ad0bf3726e57958080e0981e6c0384f48e5130480c1b1c9fd68a517b8681636c93703b1f271168a211012b01d139b0ffa40314c02263fbd0ae115d07dca211012b0ac7d03456a23a0aeac5ee3e12994362b0b377f7a9)))))
(br 172
(br 74
(k 7 11 0x1426fa200b167e1a438dd94b10157f7376a86fa2ea03a7807050480a6eee3a1f8a4290730c528b7721cb12f9b80fbed618a5160e0a5a4a9daee3bea9562d097176b3d05cae01779f0021babf6d8816bb802576d050b4d537171d69)
(br 85
(k 6 8 0x98df44589b86877b130457134f1d00732488145c3b8eab83b8eab8145f6b01690fc564fcaac2ffc11d5b)
(br 63
(k 7 10 0x6a9b86eea284df44e5148a1b1371f86815b1255a22acdc0faaea03a78e8649be080f0d83c5826790b1070fb7545f68ef9a0144c61294ae010bb58141d3cb45288c525fa2e695840fe82e481d2133db55c37cae5529a2eaa5b40fea683c457a93b45484041d30c0f5e029ca07012b175b)
(br 206
(k 7 12 0xc18722c4c5f074f1d15a9e27bb90ecd2e4465700a7b5968650ec38dca10d652ca27a20fdec43f05ebefcaf128a7b56c1e4be9e3a05facda6b00516eecd02ec26b4f2d03b0e14898be1d37d1017afbf0042f16104602ee44912c7018f2ff6ad9ff84f1d00f16cd0ee00b5c38d60e9e5a1943b0e37d10bfd1ebf5b7f7)
(k 8 11 0xc2d170b5c5fd42d034ea6e3f01dd85f6913c7738f6969489225af0da00bb8ee72a2002a2da0054532419a60372ee4c8ee02009ba0a2e9b821ba0ada923089e2e4a3a17ace062b2d8560e0ad74bd6716c38d25b069f8ae2fb15e24521dc5c942532829b9722258694b92897402dcc191b2402b69ac05195ad34adb92b43f3682a8808b90dc165423374140f107cdcc186b054d0ad22058912e9ea5648c2ce022e374cf01b10f401771d573ffa9)))))
(br 174
(br 187
(k 7 11 0x6197e81f53f92bb799ac995c95c231214f341a1f03cc775c639ae3c052102e0a6bdb15ebaa7c20518f8f51f4bae42d8789041f55c9ac1f50b9ac14776c692d84f08ae8ea9f18420917f5a63e02f1ea3e07890a5e3c1d0157f5d6449af4f6ea40f8994822d4b1045b9a1f15e178f5b1aca68f1d15)
(k 7 12 0x5d0172f70505c951e6e2b88c0191ce848059920c8c57087e11a75cdc146f3235117408baea45d15231ae6e0a7e23e05c07326483e2d170500a21014fc4955c08a7402eba8c19b6155d230f017db05a30144600d9cb9091753))
(br 175
(br 151
(k 6 8 0xb4ca03974744c50a480e3a23da47cdc49031741f8c7ba447c08c8809229256098dc2b0709)
(br 74
(k 6 10 0x6b3d00eea65458223d69990f4141b8245c1ea4ab9281d0714c42d2009f8bd49873901c7e0929)
(br 63
(k 6 10 0xaeba0bf48fd03099d0d722fa0ba985717e806d60fa806d723d605e3ec174f10fa85fa250ae9e2176b5c82e031f56fb3d4903fed6b90e452131f50ae72292448f5713a901)
(k 8 12 0x90a3061e5305f991eb490db1ec50f76c04211f40f29b380e6f0629af84889cd8dc56ba1c8a448e38dc566b13011a20e83a3c211eafa7b8c2ba14cf5d67d13a7a1b11830d652309ad1e1e9233f62226109b58abee027ff52098ba0116d244418e265a1e2f97474c5496117c2b018f02602496b11e5f4f7185740fa97e49f60bdf9a3f4f5241104d84a90e23b8f1e0744c1d3f6b013ff1ac535f07d41d1109e3ac2ba03a5b3f58f70ad8f9e1591e11c791075ac0431584226b3d497f715))))
(br 176
(k 6 9 0x316e438b3c1c1d610105a420a144141d5718e2a0203607326380a9c789351821b10fcf31c52a8908ec88638174c61514e98e6153a500a21d35725)
(br 178
(k 7 11 0x49e48a949e4dc82df0a98bef92020de547a074dd6c4aa892a5b012d0518e1e6386e87f43cdc12a253171b55c94570ae6e2d1d3241ff54abe782e08d2d185f7c91531e61571845c095d89c371d9351324a50bfea55ca554a4c5df45b0246f71f0ad6f3c094102ab75e1689e62b618d79707371d0191)
(k 7 10 0x75866dd95751066e8ba6ad800c18a22e9a2a4041f248bf5968012d18424cc97e81d1fdc90822fe8ea796c060c1d16c3a6e49110b4329bd194c0ea09945b110106fae0893f842d9349173d0a911309e83d6b0ba3a2220875840405ea417154d8f57)))))))
(br 186
(br 151
(k 6 12 0x80246086e41440407e98569215a897e908033f100c565fa222a9ec5a07818ac5c176c1437292c22bc78d3549c55c0da49f48c446417e8073c2e0f82504e205fa1711492391)
(br 85
(br 167
(k 6 8 0xac5c578bb099229c72bc560a01c5c3fc70fdacaf2b01176297b4395e07e94b4801028baf4009eb583d05c74103)
(k 8 11 0x14ac2124842b294dcc7030b1725016c201cc81792249464223cd606610b179102c511441e0b6128c1f20f03a515e339204a3eee1068c3f149191441e20d18aa5b006827a93b6578a52e5780e94772a90858b828448ac5c42ee23cc277890b36c8915e48af2151050af0b2ff06d0b10a8c7c883ddb36ecc1f771342b510b6b010561e1746e1e49251ac653728c6b39034157))
(br 206
(k 8 10 0x41e49bc0471570d603b623c17c7770ac550f2107e21eae4a23cd6026f02208d18221ee2ae52804648087e5d5107aa90c880f9d0acde020927a4c87aa802089ad246e441b0f9663716caba601826743c3d2750636924a46448a2c9326f415a8b8b58af5ee4dc81735aa8020da845c8f99719100f5500c6e942a81cc85a28bb82d07018d86e2b01aa8b929725c8bb1c1eaa86cbfc03c57df1e74558f01b5f7c70bbb8560f6b230b)
(br 217
(br 63
(k 7 10 0xfc060dd941220818687e033918423032b8ee3d03ee7ada0204c06379117a105e32274248c2f00c0306488b858d82e0bc7e4db179e8084a1197ab95891010062217231dc2e112448c8925570f)
(br 41
(k 7 12 0xbc0f230111f1957e48e1c914c811b30fc60c12d993225835f907dc231fa464c8bf8e1c4ae24bc0c0b43c8c09e397b085e0acbc3ee35cc8fc8560bc6dacf421639ad4404030a44c032b0bc598076c14078cbae4fa467e205894db0500cbe246104c1c23128171207222e3b95436079282b1faa8ee190dbdb880ee51b85e06154ef421b094157)
(br 52
(k 7 10 0x1ba08c817250b0653a03c45c2c8c0b1782f0f1c702c5c2304b8e00c945c2c6c69918570be99287b7d832179182f170b0ee2fc702c5e2f421284a46562b8bb0d230f1f934c65bb07eaa2b96b885f7a0dc07461c8482d130197a0806018582ed30f13a2e124a7a1b8fc179582fc73f712085f7a3081237172551)
(k 7 12 0x8f35a880c882e2642e1e4a420030f084266495dc07c944dba31b6526d92878b835eda880829221902722820843c955c1b13a3603958480d1f907c8f82f3570644427bce85521d3250f2300b720dcc836828b86e053580a882b2fd308a5109b8b86e6903250b00f5e508998e0db59f82333c041c01bd2b0b54208f1d36e91b1a4792fa09e8f22d2b032f))))
(br 63
(br 239
(k 7 11 0x122b230d6462fd2900a2482c969433dbe41c252b03dac8c0c9103c8c5ec233c7fc2105d295e0b92005cf1dc0b121fa6014641135918d6610292a48a57111be80a5eae15c01dca3ec1b6483c8d28ae3e82e447fc00c164b22460786e03a30517)
(k 8 11 0x4f10ff801578908cae0ff8af1202560445f91f52308c4aae1e02e946b010d74ab91ac7d48c6c235285e0b224060c422942c1782cbf48db5bc2d208a500848accd7aafc90190942c7fe641ae446bb91c407018d9285d28a336c3c5c0fe85e48283fe174e8550f2946d249917e45fb72170b2308c36cbf4f5920a5e11814892f1bc050b488565f060140edf21f50bc0b122e018367e2b6b01e3))
(br 228
(br 52
(k 8 11 0x3780a250b19f7a01029782f4c94a4ab92fd0bc7d48c054c80a5e02d281b4917918889d1f52e67da603c5e6c23fa819286985918bc02e20ac06160197de94611a491e770102497032f41c702511879687e1187b2846561a6461e208943fa7a06d6094bd2f3d0241e00dac05dc008bf2469a576cf4168af6d44141b0f6a2e2168dc07761580ef42c48a48179e397e8581e64f100493222fd1f90bf491d33d2317)
(k 7 10 0x320b1ff6380a6f15ec25c8940cafc90ba508928afb828c21f9480f1cbc02e95840b37c94a9e21ff0fa81801e98798e5e128581f5c717dad257e48c38abcac5795c18460197e3805a5266244d4c8ff87d4a2d6024785e322e47fc2fc732405dc008c8bc00c597f6c142f00c3c4ba4c89184a248940c77324a29b2e11ea048b47ff4ddc0563878dc80f2d0483606afa50b17))
(k 7 11 0x3e8fa2e6397674bf49d1f50365a058bd567c7705d8e1c95aae98c905178c90f1b80f3c6b2305a1e028184651829b8bdd94a059b81646118843c0517842089585c3d5c15c2d170f376106b2302a480a5e1dc3655c703ff22c7170b03250232b9faa81b4f0e555ec0f1871c0b0943c5cb5c40730805a1519b83d23028bc05a30331c233718e72065d0941)))))))
(br 222
(br 171
(br 113
(k 7 11 0x17a5d2b43789050223d2886ea4040507404ffc5d17b52022f2f4ba5e80bb82eaf03c4ef7a71054b17a54c98b944268f5dc7fc93018921d37052f707cc0ff8eafd83e77a4491251bd0ff82f7a9053705a37a90dc7fc0a06146cc2e8e88946512482c9cd8014f1029bab315cf403990447a0352028047d43a8e734159d09b663d028078c7fc4b9c4049738c995a2f7055107)
(br 155
(k 5 9 0x370700b8fa81291a92107a5065b90bbd01e4c30d7c1c7e2898620838f972a90b3705)
(k 8 12 0x156046ac9d4d930166e02d7eb87e3700e03de9fa797a3f0934f3ad30c0e0a6ed2a203a4eea4b2a96c772f97a170a62fc6529aa5ef521ea5ec98a356cf85c1ded2bc3babaed2074d23fcd0fc3a4e2a5545181a097aaf690bfc775412aa6bd6ce40f51840e3a3895b5232de9f8bd8917c1c01006e44a2f8041f8c5997c02bfa0041cbcc07a5a9af09546169041c0d3cf429b28ca6e3f01653ad05ee5241a3030223201858041153091b)))
(br 174
(br 187
(k 7 11 0x2b5a63819985c0788af13066d82fe10f19d18e3fa660d67e23fab9110263fa10dd5c0f15b58a8fc98ec50b82b972f298bee54909522e0a0743c56d6a21080e5d53358172ea9ae41d03a2fb6b96be3106176f3449ac20ea822965c883b6feebfa029122e6b2f30dd49e82ead03f14dcd6afb83fe2b5c97a3ea014aea44f10170c5dbcc30c180b1517890ac1d3f6bc9)
(br 179
(k 7 10 0x84510458e4a71084ce3c428a2572c22e60c892890ae883b905d1251210500a2e7102c944f8587a887388f887871dbec0fb9460c1938a3c8f044f40cbe4a307a4a17722890d48518305c9e25133064424185c2ea42890a0c51171ff03a1651c715)
(k 8 12 0x2b427c3c840b4beedf61766449e8b8058d8e2a202494f45c192f42f26e4299e98ea2134a2421449a423fb92094ca1e510ca250f21d44bec209e8c8a2c90943cb428ee7247a1287816ed878416bed8e84bd71f51371705017375ee48a20f1758e5fa058426fb084f43c5c5485b8e16064a17e81287936a25fa2a4df2484d61466f9212878b82cc85312f53127a066f664288fb844033dc72f)))
(br 172
(br 181
(k 6 8 0x35c9a1b49419368b8e342df61085ffaa15ea534be16835c4191c4b4a56dd70f935caa5f0d7529a26c48ca576dc9)
(k 8 11 0x25598bc0b92807886c5c96cf1c00eccc7912ff07a3fe0185ea4be64c93266c52e4b5803a506c5c1bd2af724bfc06dbee2409c8887c3891704abd7921c262e033f12272586e41f4da5e3f2179acf44b0e4c7c344b082a1c87d92dac0bb6c780bd48aa2a7e217c9521e254a6be95252f085624bff24045ff35a3c5b2ff1ac968f06cbfdc463e28f4331e9f887133106e23f21fc8b4e21f3126d2557))
(br 178
(k 8 12 0x2645715c16243e40c24f12ae15c74d72249c5c143c02d191e020be3ea0e03cc4415f7241462e1e4f892a3173d152a54997e95202378946078f71751050258ba884b173d0589db01e060bfc0a1e512fd0a20fc303cbef8e2e264ae1e3d28b682b8797f87a5115c3e6c0f6189250c71d0dc9694173269407c4abbe94a528bd185f749e491eae294dd2661175102ea216ebc3a5fe31c75845485cf40bc9a3d41756afba898e0ae4c5c37a9c9070191)
(br 180
(br 165
(k 7 12 0x308c38e30c980ad74bfd4404510040085c5545b405e9545363c138786ca907933461f232004009c811011349a08223b5224c024981a08223b3e269982f6125044111903a262561009411193173d)
(k 8 11 0x1ba2ea20a0d73200cbd61113f1023520217b83eaa3c30bdc25ad07d70cfc4a912a8dbcc03104744f2d6b17053d00776dacf4041854c3e43772005043a610f4a9412a47444c78f570276d8b8780128c5f6cf414c3c664db170f905190da0a008d80ffaa66464db14da4a90bc390e032b050f92f4a62a5b4045e85c1c87009582a886615de85c08c7b80a5ef5257aa44a36c145c2b0b984077a7e205e8cbd2b14c064a0fc07d20295d4b79803016b3d2f))
(br 179
(k 7 10 0x1e8150dcba02228f0441312b08a913713d910028b9f89e82e0b9f8984892f479982ea51be40a0bdc972332e504a55c8ed49f88b9410ec48887a078f49c178449ccc2ea2572223a0289eb10ff716d19)
(k 8 13 0xbd132bc06a60b6265c2fd7d3d03716a88b83e4fa6483e46488856371716c3e62534274bf60cd617822020ffd364bc328cdc5e2400b58c29d0943ee0c7901cbcc0e9078d3c43716cf83749bd170742b0e80d24d52d9b889f89eed801c903e4fc407f4743c0f16d87c9b617b56270f16db7d8bd612f7243e624440117c71e19bc76c5c7103717650ca034b4109ee2ebd11db3f13d0f4a52fea0c0f1c703b7a0f311c97d0e27a329ae2241c905c1f70457fc9c495f3880bd48fb9bc42f1ff0f10f96d19)))))))
(br 231
(br 176
(br 206
(k 7 15 0x31c02e5299bc6c40eba9bacc5fc50467e27d0858e7dd11f5134e222094b43f33d8e5aa61b4fe5a36d88029e3a12803120fe922234fbc70b610a2ae295b44215d44a7079e058c2033f1c722438e7e380c7802599183fe41a88fa3ea38dc98ce98e33cc54c16a995eb61b8b3835d1d0177)
(br 151
(k 6 8 0xea68514d33d3e425a6783a9a710f30027d4d4e8d8530514c8ca529944d72f86e74c5b423c5)
(br 85
(k 6 8 0x2f90856bd0bfc75356c9f0447bc7711b14c052b858ae4a00d4cbdb4010076c2f1741fdc7015377)
(br 74
(k 7 10 0x1349f210433e3fb44743ea7c84b49e1e600923110fa4625c79d1b002db188620153830957253c7770949d3e9088c0208c4b3a178a2963c1d211f45e2e878ae3109230bc1489226659e478bf1c5f050b03cc2d209ede4530d29462531d1342f8c1794c340f1783123090fd4e74237d18e4632deabc4a162f9e45305a7b8a61e67d1d8f16d)
(br 63
(k 7 11 0x88e93c212d0a73201088d807624060ddc7d224071423029f4052f1845f31532640a16da0a6ee06dc53b3306389dc442fad8fa5a421f59e178a07d48d461181674fa029785d0bc0b12be678d85b6b7d805a551846052f036daa626858eec501e3)
(k 7 10 0x3ccee2e6740b4e91e285f0fb168bf8a3e8799094a2f9099e1607986cb90faaf9180b5f056d07dc118d8c203779d0465fa178feb68fa276c4947d710bfc1f96d1d0f3c7075b611ef20b6d1b0221e6e22d85e011d0daa21b0b4d14c0a17e385e318303cda69f4198eb91d01770ee9a0798a6ee2200e2816599180aee2f42d34530f36d0f5e3))))))
(br 155
(br 172
(k 6 10 0xdc7e5486ba96d44802d1b68020589170d6021f8287f733e52028041b90d4a2417b9358e8190502e0e035e224d602549ad120a19714326b97c543777b9bd)
(br 178
(k 7 9 0x15e7812770aca909319d0093106f52ee0e3bdca88244dea41c77b9152dacf2b010a909070dd26565480f3051f5192a4931f5917d0a9057700a62da014c522fa03c7e029b9390405299f0291ff529a6a905370dc5a190fcfa3)
(k 7 10 0x9110a3a911191461123a220232ae1066f9e184bc1e32149720eb59f9b6358ac543c05dc6d089f4620456c5bb60a3e3513683f066e1af6c05dc376982bcf05d3431113697832e785c7dc22548071fdd1ae9572da020798444d2f822650f36d7d1905)))
(br 197
(br 174
(br 85
(k 5 7 0x6100b6607c14dc5c0587cdd5c376386e0e07e9580aba6b01)
(br 206
(k 6 8 0xb9174c8b3612307f6637311742b37074fd5c371f8ac2b0fc569efda039127e2b390d60e2b17194652fb0fce44f29ad01)
(k 8 12 0x3085c3c232f414dc6100b662e1b9887e0e9580976250fd942d1b8e80b02d9804bb5e1ebc62ccba01af0735a7e0e89e66765370ac7e2b9a60fec1a753dfb47b1f8ace42b0beecc5a17b9b8286346fee008fc010855c626e07c42ae3887404e5312b3ffa905d7b0e825148396878d35e5e86201ad3f21c59a0c8d5c233107c3a02561bc40fa7bf685d479e13cd760b120b93e1f052f7162d229ad37d7)))
(br 198
(k 7 11 0xb30ac063c8c118fa0a53b32f01f5230bfc04530ae4e743f5189e0e24eb4ac16cc24828561f90101402014ae4e7444a30fc0a5642621895c0a699181882a68460beee785b2a9799c43d78c1f978c2465e8dcc435bc8146135d680d48232bc7ab8cbe118063c016b150f603968743c69af0483102de80e61ad3f23cad17b829beb843828b85ec213414d60257e10b)
(br 158
(k 6 7 0x24ecc0a85ff06308bfd7d6cc8c1f1fa1c0b92966461e12af4ac843107eca3d8497f8cac26b0b)
(k 8 13 0x2cc13dbd75c2d3402b93314d110839f553880a4185f3d342c02c167c1f95a246a9feb4dd02f4d062f9e48be893311f644170b9f55224a5244635215f086f279e48bead9087d84605b882b3133c2c2318d9ce862388a42d346c23d348f04f550dc19197fd99660095d340127e3d3a16b5b88f65b0247e65552ff0b0615b07e744917ff4fec48170f03cba579e0163f7557f05f9d07308bfc272fc7add980f6117c0b558f9f2115))))
(br 218
(br 171
(k 6 8 0x65aedb065c40517a74d70b4d06dab26c98111902db49d05a6ebb48230919e164a29a4e8c0bb91b01797cd4cc8463ea13a42ba20df492479e16854e78fb9346467979f53aa96d052b)
(br 179
(k 7 12 0x548881464210cf59d4888a9418f2a414668c9131cc24ba94443f136828ca49f4369181405548db8e325e00f844d0dd48151b0fb5215b117a9186d1b251b44d871d05a3622db6846d0d710b)
(br 175
(k 8 10 0xac0e1beb93a7d1507d572c72e43e8d83f1d7e4a4c70223ea6d87e22b9f360a81753326398eb96d3e80a1549e797e859e38339e1e65cb1cb30ce7bc98ecf7d5f9870871d130e45e7e1667dc7390ba3a0544cb66c3d84089f883eac7b30173ea7f6d19e7d8303cc0b1b03cdb6cc3ec198a1b03cdb6ccffea4b91bef3c534e8fa99e9e24cc88fcbd40f158c7394cc393a7d2482c6c54c72fc9fcc499b9303)
(k 8 12 0x112074a4386c5c252e69532268bd461d7097845c29b1d244a1b2fcf0339e5cc983e82f1e45722e0580391298ccc8da3686c2ca9192997d9809c0e6407e38b9281287d285e44842782e5290aded84d2d135b42c0a4c29ab62d17c926e9bcc0389b36d2f0bc2f9b34c15eb94752e16f117c3932a51c4fc45ea33cda3f19931c565fc206044fc45ec232924a32f503c078715eb82f29a0816536519e3ee6d49e1171905))))
(br 134
(br 239
(k 7 10 0x3e82f33088cab869a74249222124322771e0c45f48c1525eda678d63eac79d2311e6ba307803832f19b30bc0353006461eee27494cf230aefa4ecc8af9f0608e64ae0780c5737cf6d264ae2754f3c53b91715c0aa75f4a90a81918c257711846d19e740c94772a42a462f29c70b)
(br 232
(k 7 11 0x1f55cce95232221c444179982a3897c888cab815cf4f93e6627419248a9f889219cf15202da222a445f48c6380312194bfdf454570fb98e46119799e018f6d0b2643f1bd0846561b8b411638c8bb8b3498e7229010377)
(br 253
(k 7 11 0xbc44111900219113105e662d90619d324812499d1102b1f131e0c45f48c274be3c639a752da3e8cd1e2a088be748c010682f991ac0573a6088bdf466cc698c8bc0191878065b02ad61e026787e02a6ee05f46b958e7932b913a1f7a91f4571c8ccf0b8cf9d0ae395204e3b6b889db32773c049520732cf6d250b)
(k 6 11 0xbc655c24999f48cc731d5d7215f1c4187f5b4839d26f198f539e162e4645e0f29932b96785bb82f8f152d3a33e8bc644903ee99a923c662a1e3e979199e639182a6d250bb3))))
(br 127
(br 239
(k 7 10 0x22089211725c704a2f9e0b81619b3108c70377991374a9910e2ecdcc97e84aa56105a6d44817664204a5a9e1f7728c7e2322e0a31ca41ff0fab1c0c358223eac70302215c761390facf638fb81f56397e88cd8d6639483fd9fd4ac9dc79b2fd0770b4ee38723ff2b039923)
(k 8 10 0x1ad9e4c817c7250119ba500c8908110577e67168a80bb87d1f733c37bafc808a803009c8920fa8ccd888da770647d0f33b9b75c065b5944a3b9b446a435c398e061dea40456648c05c064a00c96cc037799064990b82e4de30b0171525210b3172577cf26467cc97e84aa5611dc321b42c3212bbf1a4c5c1467b1c7d4096a66ccf2a71d7e47dcc7678a82771cbf75c7732896a435c3856c7031599233fd))
(br 120
(k 7 12 0xda3208db432220a8cf17ceb8aecf5538b6858a618e16af063882cdc07c46a499458a8c8319928c6d0571c2d5d74c731d131e20fe95cab11a907f16568987e1fae9c8a80bb82e4542dc58a07887dc2208ed816e2321792404674c4230297d980a178789c4641f8dc5f3ae08c4b66570bf3c0aaa0280aaee216da1748c053f100e8c5e02ece06a63944c34b3818d213370b776fb)
(k 7 10 0x1b422020bc17cea87e4e7111195719e330d6022f6d1907e2320c89fba9016d11045f48c3115e8cc71773d246787d4c4aefa67811918923c8911a90121023573f151863ab8c978a95707fc44134587e2d139150177))))))))
(br 174
(br 189
(br 206
(k 6 9 0x98c59208457331187e986259a0c8c21c99d1071e549748483235103a62638ba984209e2569f06148b8539215852130f3326b4063f26f01)
(br 217
(k 7 11 0x11862162f0a306029e24d8020d944c6b41f728844dc5100726f42f0c8b451016b6f1043921580cc68c0104c065f8e07a5f65f26388308c497c9071ea3e62cb82b833113dc220f10ccc97fd32157)
(k 8 12 0x4f199042c7b32e97e8221590b1c7f421638083db307a9e2022e458a4c75f915c0b179734f6c2d0e8d34ebf959097a5d3105cae9d28821570b1794f840ff8885a1d2100b0e1781812629f60210b9f57c703fec7028fe80b6602d3ec4f85e3c48b87a80a0855c3c5e07fc84314fb0c60c1ff170b00d921718ce82ea65eadf628b240b858bc0230805465cad0045c01648f84a1287a81afc851230281d4d698051d8301db00c460128c5d4c0b0880b4d1701a7ac904601d7518331e3)))
(br 201
(k 7 10 0x5321f7003c2a30fe889bc0112842051bc067c992b81f330867c078544014c85e5334c044453478ae4234cb41410e9a3c05441f70880fb510823a225e6298c46cf6a4c74c842a20850617510e23fe8f4fb247e4716f011500b298b828073201544099d1c45a1605cf40486874454cc4c7021330fd30840aa202e66e216ae00622a6c72f6fb)
(br 219
(br 9
(k 7 13 0x572a664215100842288881ff14416cc5c0329e38ae990094454a32791fa7ea01c7c89ede63f97b863cdc7e9427f8f909a9354af5b0458e7ea2085a1dd53f97b82ea7b54770c7f09e30f50469e208c7d409a963cc932c72528c37173136c288e9082eb8c3010be64570ac858e02cdc5c17845713a7a4d0507a460442e3feae0b8280a0cd4cc8de02de64c932298b8283ea0501c32f5)
(k 8 12 0x255715f1c289094c1417d806cee90f50ac7fae4c95c03c20b41c5628b1c0f1b8b98e17058f907a4651638178cbdc09f687e2b3951862990331c14fd63dc012640f050097a86205d44140501d702e0a2f01407870c2f3259fc01cd93ec6e1b81c5c2312e387a83e21c808720fae1e95ca9990097a8482208857a93d170b3173305d34140c40a563eaa901004221283a2b0521094b3a917510142502b7d8a7c6128175c57e1c74f3))
(br 210
(k 7 9 0x4c8c932052d0743e0307e454044c8c932052d07406288f83f22a039ee26464990296851971447c1f915018fd02e0b9e9184aae0fe8512d170504352028fe93433320163d41ff28ae82e3ea10856a428cb855ac05bcc9900906215107fd32012f507d4a2df602a6437014b412a20fa80f18022a1e856092f30d87a512f7a931)
(k 8 10 0x820e87f54230f4055117144056c511784f13d289180634cf45e640788cc2aa202de60a3a9173d07c166a93c7544c4a301544192f07a51a907f922a0201544192f1b7c21e946a4510fc8a80e7b93a02a88465e0f4a352288a2c91f915018fd07a51230223fe1728ab822268b8b3a921991ac1ff0447d4bd4bf1bf081ff710b8a8172f347d480b798259d274bd49d02545bec51008a802158fd43d6f328c2e125e61e944bdc531ba9310ff)))))
(br 171
(br 210
(k 7 10 0x7754f426858c8510b1682f57028c89d35c753daa7b060145a1605a745e29a8c14f45c3d1248c5497f8a2c2160bfcac1f50701c50053a37b082d5105210663629944029d0a201d51d3d11)
(br 78
(br 189
(k 5 7 0x96b546104f41c0c49d18de3d07132f45de5018922482c640b4eae879c501072b)
(br 201
(k 6 8 0x33190a9673a01766050f937a680115074644403444bd9d5315222018b9781f2164185cc3111d3d)
(k 8 13 0xb4d074f46f1062aa20c9353a1f220c0b174f107caa4f67c400944553a1982c0a9a28aa4a91ff0bc162e7b1ee098fc565f8b4fd4b3064447b2202ac551b3088f6b451898ac03b7c8de3d4fb5e8acfd451898ac0f221440272a30b87a0b860647a3a26a4851549eced6cf88a3c51340a8e9ec1832008a88811932cc8c0a2f1ee1fe0babf6263f05e025601e6c3fe9014037a2e88d260380959fa87e13004ac00e293201004f60c192e889fab7985d131581e442ad7ec4c7e2bc32fd)))
(br 90
(k 6 9 0x8408e74446c0d88856422a0a31215212a41fe4e87624441f53dd1f61228f3d34131bc48b9e8460492484093d1f41fd26e78c312160df0c34e78395ebd2b01c5)
(br 66
(k 5 6 0x108b43617f98714c90443e4640db08bfc1b1115)
(k 8 13 0x289663d830b89a3d210424e886649a3dd70164c154e942660da68f4bd4bf45487d6b41f52a43eb5af6208b41b1e4adecbdc0b97b8561597bbd80a0dd487d6b49df4191e82c3d24d345c05e299232169ec1856692a90e7832c50b4f4111b32455169e822364e41b143d0c88d097c83305a682e7a084cce36b80b269a0b82f527a5fa1988405f1a4d3417419ee78561f50cf2b830b8323ebae0fac980c83e483ea561ba97d0425ac5324d232088d80b895482e5e113d2f9d5)))))
(br 180
(br 102
(k 7 10 0x47918231b9d05c366782a2ea21782c3e4bd6f4d0942a3fd19e469918e4a91028b87c82ff478aa89084615dbef3c1adbd42f02a5cc8d62f3095f3c27558887c8c8cf129684a4d8bef4071782e016b272b05c110b87a883c6209b623521220e022b5e1384a2f99ffb09aa27070bd0f5279b1d3d)
(br 78
(k 7 10 0x1a942a46373a0b816360586c2aa236c3cc3e42f6f4d0042f8f9183587cafc85e299e0a8e86c14c5f9ef2044bc74cf0b0f9190be7e2482cd2563485e820614eac4b1f12f82d940bf3f4c920b2d09aa61ac23234a971af222a02a2e0145c3e47ec0b8ff80c150111db1d3d)
(k 8 13 0x6434e2a898ade1685a4e7a34816f6118323d91271b0658a2d0546c6f0646dec1b06f5c230cc9939fe82f4781d1fb2d0da68846b02cbff142b81f3f117ecc8979e1f23204917dd07984ebffd34b03a9a0faafa8db17dd0798fd8165fe7a07980b6102dac0b2ffc50d23620f3c5717c487c8c80b807742d61178d22d6b4b074650eb08920b0161f23ad607c85cbc7ec227a5f3aa0a8460b0462d0f61c50111d3487c8c82a191b7f)))
(br 189
(br 178
(k 7 12 0xea3a15aa8b41a43d92323d9a71407bdaa9f9825e1498bfd1e1a46444028ff87a2e295f43cc07d828165fe8f833fd38526110663c1d0582cfea84a07daa81f0eba856aa2a129e80b7b0fe2e882b55065a464ba8ae8f088c8e80c87c9bd920a5afe03d0e5f7b01cc25a136278e2521c1c7464d4d785e211e1ea2f575370012707972b5b)
(br 172
(k 8 13 0x6d64fb00a25030f48f9f57c72747a2e118a441cc8181ff02c1ab93a449e8b97a8071497e84d4ecc8194ac2268087a2e08c9f295f903aaf3f152b087a28a68081b830a712013d3749f534d173ff09e5b9d268323d62cf87af180f91915f14194e8d8a2573da909a1f61b13e0f91f709e1f29a322765cfb8a0be244a293dd709a2e3046f5fd4d5b1346c2527d5f1457029ac1b07c978c85e012b8534d009ba5389173de1)
(k 8 11 0x17c4a3eb2924f40472534c9008251d6989e2922e7bb6375b63ea178053400a48fb992a5298887a6384725f4640cc54446b04d84f40185603973d2f15230814fc42b2f83153268f028bf1ca90fc45444655c1246c0dc192454442f0565e52855247dc1f1794a1549110221e1b7d1906487490ae92016b15c492fc701c938a6d80257a90fa9e2572f50a4db05d700c13260753cbf5b15833d2302a220a82f5b4d0a64a44979ee394601c56f)))
(br 201
(k 8 13 0x178c82e7a00217533e8932e7a0b0438ba8a689f5117a7e21f21b888791d25d245cf76c294443e41117804f40b17804a9078bee48c8280bdc46c0ffb88045444c50b134c53301f34a15111957244574c928ae2ba64940563d5cac7e40b8280f325990740f25570f900bb6548c22f2225510020a0b02ec20088c882e4a7a4217801179485e833e29de8ae0897b887a0780b6100e7694ae2fc7256f)
(br 207
(k 8 13 0x324dc91e801bd31dc44ade07dc2a6f0118e6b1549be81b9d00993714e8a8930f9191109404574d69e20b92f180123ec5f22e9e20b804008b8443d44c1725a906e24e2a7885b2707d76cbe2625150064e95a48264cf48c510ff8358a91a788fa1322a322217c1917938be3a414f10be821d0645e4e26993da9044184b44c5d2b2b4dc8fb54849e92ab81e637b886d8887c8c86ba497cbc7d298c8248753cb70600b5892220be9e3a08ad8d61f54917db3d05)
(br 192
(k 8 11 0xf4528b63fb92320a09a3fb92570324dc91e8085816078ac4ceac383ee154cc7e8c9181ff639181e63d32464142f2b952c723090bc1eed8bc3d1905c32fd1bc6f011795c009e8b6269c4b42c1695978a307f5ac35cc87f6a7246414d703c360885d9ea4515d03632d646de6268f4de3269402498b9085485cf4044206b3d13a97157104150646f0d8a97c8360d93cf9f98321b9eea85fefe1e864152ff5b2391)
(k 7 12 0x464442a97c85e0a8082a929e0aad9e8174d064011511022832f91a72e0e8a83b4a9e0548ca5255b3d5707a46de18eb7a63f8a90be480e7ab6024205444511792415010bc1749054067cca5288922e014f33d06b8f4d184a9831845ca952805acf4008a88ab8514d354f42cde00a3c1685b08a20111219f))))))))))))))
(br 78
(br 115
(br 137
(br 154
(k 6 9 0x22ae6d8641407a044ddc05898be83a209a01073902c6fcfb794bd8670c8b7a4932b00b02a58bdc4c522e0a83d5c2636b87)
(br 112
(k 6 9 0x609057cab2fbd859b69dc79355be1e32264e01cc082bb867544b208e5e44d00a5929772d87)
(br 189
(k 7 9 0x16ced202ec44c07e89a0805a685ea02261659cbe83a200a9a0dd981e6377034644c9c05a4d9c0e6d8c6a62c9be3c5937c98b21652f61664c0a17b99c93e94100a2e59bb1ac2a6349893e9592987)
(k 8 12 0xe870ef1e191342d770c82898026916640bb8c44c9c6b036b25eef6178142f7598704c5a009a744312c9666f18ddd4c8b1e60cbe0a3b8ee4d6f8f0dea9a770b7b1bdc592f7016022f3a4ceb2d70f3e522c83d312c87aeea60db9d8345bc97c1407ac3a84642f028df195715ddc1b40acc7862591dd4c593bc7836749e6850e3204de4be0a2e0f4c4b22c9dd4c1ebc8b4be0a7487a11df1dc0a3b8fca756514037a766da2b914b29a0af58990087e8ae5967778fa941))))
(br 157
(br 93
(k 8 13 0x1665c814fc4275dee42f10517172c744bb9648a022c9140f91ed98ce07229f88b313322cc940e45311bc6f08b88051f70c44408a2d98c845b32cc0a320b17dbdb411189664603fadf8e4510ee40400b7880f15c717775f7002622088e4c2d599fd49408c990d3cc1192b393627fa6dd4520fbe1e504171be64772280f090c1393005410bc44d3ccceb3023b81377639fa8599926422622088e4d145f036ee5a4a2ed367f3751483823931a4940f136763)
(k 7 11 0x1c24fb3a0859c49282f52cc4a798ee596726c419ede8e131bbe39fa89817b8bafda6c2f767b7cbd41c0d3484ff3a98e593934b3a083c9ca0838c72ca798942caf62c5eece1f8389d080071cfd44a05b1d36bd2cb3898cf6f8098e1731b7d341f441e50784290de539a79072299f0d6700ccf8d9481b22ca8012f549ef83f5996339077b))
(br 167
(br 213
(k 6 11 0xaa9b2b05f61a7e0ad640b58fa4b2268cf59192b271c4710d07d0899d605a68270f92286ecc390649b4237d9387a83e6291c85f1684e331f65d80af88bdc0c97ce63e58c194307)
(br 195
(k 6 9 0x3d3897e2d7700ebe203928af07292fc272d07b3ef26095cca3ca08c89afc82b038c8170703272564601d7c4073945db0a90083b881ff071931)
(k 8 12 0x9d03cc369a0088b662d7700177058566bb35f90456662da3b8ef8e11016b35f907e4c5b413039ec2b87e3274222cd7e4a90298b68ee19c76fb0f501c0709d5e570e863bacc1997064efb7c210cb2bf22084f6c410f45637d87ab84b2267090c1c9c41148b21a0e43d5c20ef60af6c579581c3d4295da19b7c26d97e5661e541350a1c148799dce32e00227a2358ae1c0701dec415dc387a829874321c52329044d657e40c8888ad6598560705170560a4559dbeb)))
(br 127
(br 172
(k 6 9 0x2338895c6094ae0e5ea4b8f74bc216a1825992cc8c816fab912c7228e2296b01150741b115377c1ac3c48facd104eb41d878159)
(br 187
(k 7 10 0x2e2b2b5af6c1423c22e2561584e0e32ae33d1256c70ac14116d8522ad6ee3595a5605f75b52c7055ad9c2fb0bd44c521ac54d1df3907230ac3aea59c1d0ee264e566b1f9013a9670264e5614b5c0ac8670390f5b5e203af887e073945)
(br 202
(k 6 9 0x19d668a218220977cbd4c615b32318c220be78cf32452941413ce1eb4262b19f0ecf26598aa1beb2359)
(br 212
(k 7 12 0x93913b82b56cc8997112f5acd1452a29662ddb04e2e320a02a447112a28df1721d5a3a09b88cab8864cb19065a045dd8a54b69322a0d83cfac369395437be63b3056ad9910fac27df15bc6cd631923067760c8141102b7c054cb199b3c9c24e1d9ca403c444640522bb8279c3d691626da3a08a041315932cec62ac3c46755eb2359)
(k 7 10 0x8f1122b195700dcf21c746414b32b9bf761b5bfd657710ea282299cceecad4385667130640a2e0ce79395a0451fd20224e32052b131d5910c5a15c221e87ad48720fa898a98ecc2fb8a90e861cb18c80a71b3ceb2f1135923)))))
(br 172
(br 97
(k 7 13 0x3159c4a4aab8f6361ec641caa84a37665f1c4c56f8362f76af17c978c07886c043d0dd997c394da90f50025fd115c4a4d93ed8a36f65ea4ba97840d8c8ae1b0143172324cae57cb92ba6887e7378d68a020946c8b66156ccbe22a69226b01eb05a1d4d0fd522ad3580c09422f935ec2a99cbe03a3be0761d4226411535c55c0272297b9515)
(k 7 9 0xd12b156844c3bb38ce25ad690fc402bb1341e3d655c0c38e106b6d8159ad0ee2a229af841adb605661c7407e99e845ea2a86d643286cf258aed9e84fc72958fcbb14b3bd8521d3a42fb67bb870d))
(br 122
(k 8 13 0xb20a236d38898464508d661cb96d966622296646bf27ea2088a5911c38f9826119648b0f761d68abe1183e48b660e02a44057717626204464c0444c83020ab2218b4be31d98eb4f53ae05648c16965dcaf5e8bb672b57d07ac051cd9a29f88261c4445591f592eee562b86beb23189121599eb4e133b5bbf383121c26b22201567ac7582882b3b644826d62192eb35aef021a59cdf35838ce1ad9d7c4730e188d28baf1ad4501)
(k 7 11 0xe4592fb872b1078479408792b359e84f32b35c38986b3d13cdbc56451a68faf1099a68f2fb0f51b6d618958628ac620f08ee6f1ac9713fc5e21f3052b8122acd68290bec9c15871916845751482adf395f07)))))))
(br 113
(br 213
(br 97
(br 51
(k 6 10 0x16922741662ba2a808ba1fd5d4737a2ed78160171a11b6ce1caaaf40baf0ead872bd0e91e008c4af3ee2f62bacc574f52cc574f5ed15c9db303f4045c0fda327)
(k 7 11 0x1ce932bc0534e4192eb44394de50fea2f7e525cbd45d249be405d7816e21d4d026179aaa48f617aaa80e89cb087f5751c87f57517d8e56c4e3889c238065c76b47cc17a8e5ec5d550987fecfd57a85f75a3885f613238f96f90afd4f997dd695e1d8f93f108f956aa9ece44983cbd44d366c0db6cbcc17bb5dbe47e2059274494a1135ec45bd84f45c469098e6f42fb1ee2ca313270fd))
(br 127
(k 6 11 0x2f504cf6394db67610ff6ab36b64a3db88b6133943e655cdd68e8004bef9536675b2aab447005659e7f60031eae2c95cbc417d980119570bc48d846a91cafca2b86d1d232fb9b1327)
(k 8 12 0x2f56c3a2b984239b490c3ca3fb17a23490f8766c57af56c310581fa9b234917b362b8c7947ebf544e5249ca3e0bc6b4745b2f4fec27e5aff1a292728f8e5130612fb3972d68e8bd3fb07e8478991e5f64e1de55bafd0103e184b4313f1dad0430105d781eaa85928637a6d8ead8f9826cbed6c27ca0fec7cc550744ab7ca8a2a96c7f64d83f44ef47904c340f5548aa25dd794bd486b6c203f4aa275b069f978e593678728089b8936568f986213e51da3)))
(br 171
(br 222
(k 7 10 0x68fec710020b710e9fa8e25ee0e1140a1c81406bd7a4d81c756c05ae914e203d78729b0965a5f3e510c0e792c8bdc7cc76b4388383aa20c80e0a920f58407052f0b30bec44764e8c3c83f5ca26219fd81c1dad0127)
(br 204
(k 6 8 0x38e52d0b47d4422814768c3ca682f50e83ae81dad2d0b13a220285a48c35b0f2722c9e7944c5fd3c8395e7f607c9d5e3c9ca1f3591dad01)
(k 7 11 0x1faae805b3071660e59f285a3aa26799e1181446a4231b415441906493054d074908a051da301ff67b08c819070fed8414bc11ee7ea91392459e1fa0e38b3cfec1649a778f73f50449b223ca8f3f947293abc2cf28ed6808075d0720e1f37285a3aa2a3178088ec9822460c82a4803d79fd87e074fd55a0e720b23b5a3e633d5a4e2d926bc791de50163)))
(br 164
(br 112
(k 7 10 0x399d004bc49d8417d93cd87f317d939ec1c433083e639074dad8249cb0946728e404bc41c8082301810e58c7cc2e9cb042302a4cdd68266f70b7042bdd35e4028ff646a23c964057408808c9c9aa00ae859012fb650c60a028c805633d4987)
(k 8 12 0x86071701c8c3f0f890c0f5e608e2721bdc3d269ca8995e40167822c1af11ad9785ea0f56c94e20b52a1ea19c1fa7e73a238142d3d2693b66f226864973d0043e33ab64e1e1dc040a02e780a7b71a31076601dddd6024381fa876f701c798739511c463451184e7101670ba01af139c444118b98c947c04465640ba5425633db30811ff59807af634d05c070f8d7af7acd31990e610bca926010bc0807af0b49d8cf4144ba74179c381c2f113633d2349))
(br 136
(k 7 11 0xee555b03f0e3b9556cbcc5982db4492d9e8179b39745ab6ee4a0041c2a83c3d78f217a86816f5bd8787dc40704be1775b0321e60643cead027105a9ea2f703e602b2ef5a0bcf4161c404645d16bbc38e867ad87880a4900b684ead8746b038fb6d9849813d0ce2f02e2a02b6054bec740097db9401071f7727)
(br 206
(br 122
(k 6 8 0x8f23c056649a3d64110043363b32bfad143f100e7e209b1d988345aaf59180200a0c8c0f450b402e20cc8ac603ab95a02baee2b9cabd03a38f28b0e8089a770035e2555eb0b)
(k 8 11 0x710f04b791d8703a72b617432018b0044daf1749c839861fec8ce42505f75e3092f58253917e009799cf5838585d2502cf2e2270f04505bcb8d183d22fac8c11897ac2d25543f09de45d0730ef23a11af40200604745711d849101070b002b200858cfa91e47eaaff3f105e2f20207234915c2eabf2a4c1d01732c3178b880d184e089dd1eae22c9c463ba3d5cbc405ab89446c245bac07239b0f13))
(br 122
(k 8 11 0x15c11915b4bd0e8798ae0195b3314331f9875b4e2160fc4a28e0bb250f321288d5c690995f86020145d92028ba46ae03f41c57e5015f739d9257074c3710195771545ea1144605572505d9228c3de846452e8bfa832180d7f58451b41e609b191d998a6d21858ba45174e2430121c8b34a38255d11ab8d2136180c08ba452cc8c568395bca02bee1184a135d63771155e2b8aa0f34903f4948c232289a770bbdeb5f9)
(k 6 11 0x46bd017af5838b8e2f21604b1332f28684a0e04e1a130fd4da1de4bc3cc38e8259b039ca3fb6fd0fec2f14d89bfa826f21e0e8571371a3)))))))
(br 109
(br 112
(br 99
(k 6 10 0x18400ddb5898a88a26858863216bb800b58c8d617dd6bbafb832c66184c77c181b9174921e982ee5a03ab40103e38821124b58ccb91f25d194725f622d05e4472c8493d6b2ddb)
(k 8 11 0x188ef2e791825f60e15f942fb290c25f67939131043913082f220b057c23e097d94bd8be098a42f11d47cc527fed63a85f652c24339413e7041eaea3e616948e41d6c3172808dd76c11bacbb7b92e9e63e625dbdc4b9fdbddd42fbc12930c01af1d4ca0517d820ed80e1886623e6005da5ac1292f1059012fb6a86996404bef6c2930a982e807545f60e01ea9a0e435fb0ca4d5d2fa7a8a601593139ad))
(br 119
(k 6 10 0x2b4345e038340d2701eb54c0f98ab766186b0823616b15a0223ab4c41d240b1781607e97404bfc0b0bc622305a498602c214ce50c012cc396080df872ba05a48390f55f075b)
(br 120
(k 7 12 0x1d40c4e46c34c31d3be5902c2adb6b39551540e0e4340797883f59ec40705367039caa8721a5ea03f4267481fa008ab59caa831390f98680c20fd552f5df01faaa008ab59c83dd918009c8385d3383872059dd9c3c3979550a66f989c831299cd886f989cdd8b91e4c42c312f06ccea65ea1ae20c22198868a215070b36c625e05eaa03ed80816db6149bd)
(k 7 12 0x1c4132700ca99ca08d65311e8346125821c87aa083d684123cd6534614c62df3902ca41dec148ffdacbd1183adaf89230a3d4c05b58ea878fa30c292358f71f46479854c30a481ea2f35879553dc7d191e6153a9410bca63adad2403f6749d5a6dc3879181ffbc978c2937aca1caf45ead8592e2ded97833adab48cad715343))))
(br 101
(br 112
(br 99
(k 7 13 0xb1649ea1787c82ade9a03d644d0b37b682e80b785d2ca59943ddc03c51c9a3db3004ae05191342c4d590f4a34702a961eee2c87a8e1f8a8cc30f050f461a5a380edca85d618b22fe95f90023207ac8aae42cae80372498040b87b6c6174466f9117352e11dcd62a161748c2d24828474b1de2cd603b622cd68f6d0c35d01775981)
(br 84
(k 8 13 0x1dc0a80f2a9a05fb955d254bec5dd51108c4ea0cc4619195b36d13402d50032a5f6004a4b5dd1c258c832f2268b2ee5a47859df1905d012fb00297aa2596bb87889b4d1340a11318c84bd5164bec4b2d773f337d1e05d635fb174bc55c5f3292f70bc62c31d99dd845d1689d5d5197dcdb6878025eb18a6015d0470236b1a481ea2b97a8e92f16370ea82f9cd8a40352e10a97d82af22cf3c2f51fd03d4c6152f12d3d)
(k 7 11 0x729b23cca4bdc304beca6ac193cf285a14d78ee249053794124a584294bab5b0bdc1343d7558424f48025f617d9c97885f617d83d4bdcc1ab9b0025f62f10a63f636c7ed7ccbdc8f3304beeaca44d9f88d6020451f2746148a377312066c2561204771b7664ac33d0951d8d4c570fe5ad)))
(br 116
(k 8 11 0x613d07c5c2295309d0147185a27a238f4bc47b453461689ea9bc8790f7a42fb292f17c4632f1308a54c17aac79452161a729cb9e74b842f47f2a09562e40a5ee3b9be3c010b9f03193e917a8a75a00b5e78194b3c8342f570858b94d182f72f1438e92f143e785ea2f1439185ea612502c678a8c22f77b830bcb21754c5c4abf61e63c0a97d8b42fac12eac3c4abb6176bd45d33ba5bc42f7c723290f)
(br 110
(k 7 11 0xe5149a42e9c794531781ca51c23128361dfb59ca4309cb360e17b8163652f63c84b29589e4cc309788ee3beab6f943d41f997b92c7c4770bc42f1056d8b270bcd763ca2c9c17bb3a8c2fe929870f)
(br 119
(k 6 9 0x495086201438f846bd0bca40b00974bfc2e8f88a601e503f4813bc7994a580cd5b48525d4702a5f66917557ca17aeca4f58424f481ca3b0ae85f6bf29075b)
(k 8 12 0x1446f21c43f40fde1071672ecf9f2862d79cf992732917903f40712bc9740167294704a592fb5f82ac536bc8964c85c949b575d0f0558087ea6d0f7a045b49b622adb4ee8227eafc4b2da1eaca5a428c3f40f9be10bdc118710f5010fd4db383838d7e8b80e0f7f51c4e7949b03d553b87a936c67e626c1c4d5b0ab1105b69347c2f118d27361f624d89b670726c7ef42ecd81fa0e03d5740fdab1f4169a1)))))
(br 119
(br 102
(k 8 11 0xdb29964a4359da05e929bd10c6daec3816218085124dd886026d978294e18c3bd13e556432fb0530b219c8c387ca08cc27eabb29f48fea17c8cfd435afdd804255329ad07caa17cce43d42a85906609542c06fc0b6d94dd27482f0464057ac9aaa4f930fa452921347a26aa87d3e4521c817a57c1182c5c60ba8a7b453679721f0046f7630bede18281605ef88a0085817be3e318042e00efed823df53395d07)
(k 8 12 0x1240f9a48e1871f17eaac1092aa249747c0c975dc4905a687ad0849970fc383b482ff0851298075411804fd461535fad413a4771f02cef821ea48de050fb057cc10a4b3699829ea5f7da05eeeafe617b97d829393629097c9011902f9989c87a87c1905e0af92e05b08c42fb194a4d683892229643202c5c01055db9046920041c64059dd1c19175d9700082ca964bec22808c8462a4c67a0a920f4140bdc145d4459015ddb871d))
(br 127
(k 8 12 0xf619f3ce25a2ac741f1483e3ad35a0f954148fb49160a96623df390161fa138082f729b305ee52ba3ef6728e58b02dca2f7297b2d0701e5c4bcc523b40a0f772e1398652078b9d8777b65a09c522a12c9c1f129db65007297b19da40ebed756183dd89c670394968f82902cef863e065244960d6893872e2e8b3191945aee1e2385acad5d51a7f94602aef3966470d7761705c3db1d87)
(k 6 9 0x6d9cbc877672903bd88a02bb8ee19c08a55f216d23e02cee3e34a2ee46080220b0416570c0f41524452ea8881c30139db1d)))))))
(br 186
(br 60
(br 102
(br 98
(k 6 7 0x1c247e038e9070936cfce409024092f1db2bc591788c27a4a403836ab290903f41f1e9af13)
(br 224
(k 7 14 0x1b8480b2c8bc246484e794815cb97d856ea1f9c9ca2607f3f671f37481cf25e61f93613762181e1b0929230dc266d8670f2107cc1eab18f947cac0588c422e47ab816231094849283a95908250bd24ac4c6919d56e52b1fbd3a47e069d410d14e6b427ca0dfe160f9aebaba426c10736c471329af)
(k 8 13 0x3707e72130128a875086eec8c433242f2c836162e0d91849481f2b26c242636c4212524a1f826577a0391f756083872439844c7c4876494d78261c84c0909dd918fe6909de803849c83ed201c3f5360723e2e52b61132501f1db01c7ce40fd3089d788626aacbe1b3244a1e8853a2fb6121644db75e527e60486e17c3612539e2fde822008a97c5f0247c46c8c1b0257c940e40b15c10701c87131f104c1f1db29af2f3)))
(br 117
(k 7 11 0x10c38869f8058d84b56ea2181b6da1bace84b0d688711c6ad0dd44443094e2eb1e6e09d714b1f10e2961a0de88aba1751307112838fa871072f2d0c9e92a4478200ed9f86da1ce8451e6e01c6f36038dd5c37038088e0d0d94898e2251189d1f56f156eb420d2aca110d2b56ea1e90ce514178c822639784b3a4607a93b1603d41b366739451b0341)
(br 99
(k 8 13 0x328b465169184906c2cb4a55e248079d5b6dd47ef443092ea0d65169424303594490f96918d100db6eaca430178224c59b6f25a521b6ea9210f44d20282c86ea3f7a1563eea12cea06430daf0f10366eedd081fd107c36ea86650f2520d91969798bb5c8680c8186a180b8b116fa0a85e0822b19ac3cc12f792d710358981bc813650f23ea3c92e54190d03a31941780b2aea2d04217db3d16446360d80bb63206920370536de495ab7503156ea5593464eed2431f41)
(k 8 13 0x69071b81f99c52c34490f8365e60f916ab490f17513028c0eea5eef2124bdd9ca3384bc3f40c6d8c86c771f374115e3e2480e1f5f0359d04af1f9b48560783652ca0f2493dd52583e0d7503c23491b03130753b8f9583ea30307d0cdf4410dd4dc7e0f924b407f44030d1310c7f0d68886ea6e2bc34ea7e0ea3f7a296909576292d0f10ca261e594866e069f83ed212494b4fcc0186a8c1ee21b602073f0ab75a11e832360600e0150ba9a40c7c3fa341ad))))
(br 42
(br 102
(br 119
(k 7 11 0x68810d2f0d54c374e8d58554b3f8aa1fab0d0512ff1dc548405a59244c5fdb01c248e45db6523f7e30c53b601a9786395504659491f4bfa4179485ec201131f1192422339401070b0e5140228a9adb192483e69b5d631747e1f17297a8e5d159c1)
(br 133
(k 5 7 0x2841f50898867e07c27020fbb83e134d26c1f1c3552b)
(br 161
(k 7 11 0x608b42845c2c670f00e2e3e6e01e840f2d131d2460f01c6ee5078460f0fd171241e2297ab9ca1f363016fe6d16822c7faa85442db1f1612b0462fd2923ec7aae01fa0e162f918560f211709)
(k 7 11 0x4307c5a260f0430b47179260159090ae03808a4241b508994237175265594848ba08261b9266113bb10c260f002b210a4f2424a73c3f1587e2b0ac1326fe26c247e2b973486703a6c2455038ce5e6560bcd9c1ac15d904fce401d7c45e2613915cc3ca689840e1fa72982aa1f19b130dc2d131f81e0d0d839d1ab092923))))
(br 108
(k 8 15 0x9a307547c960253445db41190be1fb792d1341f61341f7521c8a838560e58c5ea0e5e019360371208a68c03f29d0f14abc92e3fc9a04a56655d1b87d86e4daede4545a1e02b372e6509d1567259062c478bc342105e489d1117879484aa85699c0c2c3181806568b83d42a5697a8583800ca564145d99a288ae2192520a17460c8dc5a1e019160f517ac7d80b1508c1145a904652b3d20bc2f52cce918642ff0b17091b)
(br 90
(br 101
(k 7 13 0x411c5b69605d07d64ff63cc1fbf4b1563faaee0548bafd08446051f51983e3f2560f8160fac87d8498b058ad081f7707d5d049247d410a4964cc3ec0597980b038b150f0498b153d1a6774d093ab6d1f03c124d024ab0f8a4a59163e1f6304725e68b154755066921248e441187ac82a3282e065ea590b1b)
(k 6 11 0x4bb8ce2ace5161286338a4498b1b02e8077d55d203391741e45436aa03165601f6aa2cbba593436d225c067a0480c3eee6080c6c67012a3d5e1958d203c36125382aa4337))
(br 120
(k 7 12 0x94b131f10fe6e3f0ee05a2c6d2c4c34d22ac86ce2f707e994d2064bdc1fa268226c4c11f3be72560bd4e4fc6e69cd1a456105a4478483d94dc3b8145eae1bcd8492338818997b87e1bb28ba3f8b34824c5819568b9b13ad07747b29b83f68b1828b156f9c9f81e1f690462251804238a85bb802232f130fd55)
(br 93
(k 7 12 0x961ea324d5aa9e415898251f698b00f132bcfd54034130cb70421808e21e16a48f881b0d0ce7e1943c0b1b135506c3ed26096bf8aa2a994866e30554fc4790c240686e2c0d042b0aa1b4907818aa3ed20d8ac25692dcd)
(k 7 12 0xf886e05eae560bd5c061e2632a2c261fa4d8e202c9324562f86aa1943f41fe087c70d0413436aa7e0bb297755371686e3270cdb291c9f8550d0d83bb3aacaa1a1b2910cdb3b9e87a171b390341cd0361a0d82f0f022ba8e1b1312c366e2d557f))))))
(br 69
(br 108
(k 8 13 0x43b28ac30b2406fe6308a406c9e93861c4b2cc324d0f5094365eae117070ac5e95bc82f52b0183979262924cac22aa9c49316414a945410bc93592903a30268717dd0ebb37770237a4119168f85ea2511639550c8b5c41e46754961b169163932aadd84b2ab28963e2d290f0944611ca406c9db1c413410bd9253d2208555d250bcaee217a9648c0b0bc8e7fe57a97a842b2522e0c8228f559309)
(br 90
(k 8 11 0x5f1f0e42f2c9484805118da481e4919cf20a68d645507885e0daccea5d240e1c1f07eb7a9205e6aa1f5d155341f22d55241caca3078dfa4b80caa7a1b496907c1f178033ff17a85a682ba31943c3eba0f806bb1487ac841259e806ea11894bf3300cbcd5437c8c0c6d242b88c5711d4bfb81e2908c0cffd26019d252b212261341ca108c0d24179aa82f355a1218780bafba1ddc863e0ac46252f320836c9290937)
(br 120
(br 101
(k 7 11 0x8236395041a078f8a58478bd5c24ab690652a9d0640a3e2ad04ab23492ac361606ea0073a12a301f7a61e27574b2b328c17b887caa58aebb20869265d028f859931b682250515cab033191a490e1642a46063881237bb170b55)
(k 7 12 0x491840672aa0957aaa0bcc7cc7caf03751243cd18249302a4ba80967124c72f0731c0b467282125b61d4ab7a3e562f576aa5dabd7aea03f63979a324a081c380f1f11fc3436f0d24771f4109d028f8b2920b02cc11f3f716449415e894090782c5c3d70c478484a1e49655537147725181855b35250554045ab8775bd5799aab411f69))
(br 117
(k 7 11 0x5e62f5072d0bc12a2bb8570f130255105d584b0fb0f3726c17250f27d57712b550dc4503410ea229c8231b294130c7f641324060e5a30c52aa6f9a09b018a43c36aa0d1315602cbfc2236aa0d377f)
(k 8 13 0x4aaf2b1a40d242ba310cca1e60a2c7c65034dcd22d7f0dc03154ea3ed21240cb7342f05ae21140d068c16b885a65bb0f0bd552cd2e82064596841550f8b2a48aa1ba0883823e0b4ca92169968c432ec525a650f0681a3efe5eabc865795882ca07d0f712f30146f76412d09da9114fc47c572c80e54b59185905f6ea40cd68ad7a7e20a9214aec3c29015664541a301fa91763852d6592f03cd87)))))
(br 51
(br 102
(br 98
(k 6 9 0x2f8b44ca10050cdc6da19f8be03a4d7845e91b8fc173c8571bdc8603bee9390706d560d2909)
(br 56
(k 7 11 0x8d848165bc40149bf8490ca73c509b81c26039df01673a9f8d103a6dbc49b7f21849182603d842e6e0782adb10b0958ae08c1c5c24941f84e8487430269a770457d02e1aa95de89b2f70d540f99870c263e2305d464a1c170c13749c839928729af)
(br 224
(k 8 11 0x384c00b39f8029b0907e0ba6c248eec0bd84ac122b878267283cc256097f55d9289fa258687e0d9761ff808684e683ff09ab0fc8f09bf290f29fa12cf3421ea154ac79130ac2b1f75ab01fa121c38fc5582dfd0e338095e682fdd1445efebb057a24b2180dfde89612f441a258e5d6ac3faed7dc39dd488925d87cd005511f01524488b8142c028f97df88a690c6bbca07c1af)
(br 28
(k 8 12 0x243242486539e0049b09670e41c3f43dd81e048d949182630958240bbfa9b9761f11694928c309d090c87059245e0a8095de80714e68937ec112423229b60a5e3e35e0b4c909218122e521f824110d836ce520ddd918263705c240f3095928865fb3417aa8f889a0f3ab2bbd1ba0285c2efc21e1d5892119140a5e3e203e0d7bfc8006859d76460485a0921e781e46521b8240f3095928ea5287f340a85926fc30a48f88612e8f888a6307c1af5fd)
(k 7 10 0x1361206dd918260905c0a55bfa959281784df83ff09ab290d3822482e177e0b9860b575e0259c0e728980d23bb0d37e0ffc26aca41305c2417028eafea564a0444a49ab0ac5e0bfc862a0249bfbd04a49ab0bc937e09b94d207c1af5fd)))))
(br 108
(br 117
(k 6 9 0x2a8962ce88d8362c915544422aa80300859146cbfc11915563c0f508c8a5ea31ca564bc232287fe00624bd60c008a80352420083d71c4500ac98e27a918a2c9011777)
(k 7 13 0x1019480355bb00143bba59165a134170f16728839711512aa8234f51842fbecf1b070ac0309bc8bd2b21caa060e5e022b381a08a5dc872d0cc2245d9e165222a08634517b88dd184b168997a29370f25241871f1be892f1ac14554500413635901d0e55cf00f76463080c941b174f2aa0160f165ae225806365500f16792d290f))
(br 90
(k 8 13 0x3e1fa5f06d27840da497c1c1207eac430de6916ab0d6700c3e016ba49390369316aa5603f7a565d8bec0b966ede4208f88346ce3a9540b118da481c381ea4d7b486107804ac2aa4a8c2917987b2982bf0bcd7f1e6016920e0f2fc7dbc42f3124f24bc11243f7e6617e8c1e0555436921f7f06c340c0b9188f233b8467ff520525e6de214bf8a8022359091301eaa37d2292a30303c1b2aa4d090c750ad548730c05dcbf431f09408cf98865e6e255a08231b290937)
(br 120
(br 99
(k 6 10 0x388aa9b04f518e240ccd6444a440c5eec1f15526bc2a956ea3e09a16596dba8b2aa937a005c3371f184db054941)
(br 72
(k 5 9 0x57af55408cb27221aadd59d0403ba8340f1852554fcaf6910cc35537)
(k 8 15 0x370963e27526d544c01cc8042e5185d1c1f098b245033f10fc26030fc26033f13f510c136d05526432cdfa85f23888a596d01c268f3e32a0f80c267f07c267f4736c3e0309dfa9f894a6385c0c171336cdb772f55e03a0cf881ea317bfcac7c83e03099faa7a8d23f1b83ea31789c483f550184c0bef576aa09a09f880725aa95e7101d067c417aabfcaef8260340d04243f4690920f553f007c107eacf2008122e96aa6e01e6c5d02b18bd7502ee2bd4b0113c3)))
(br 99
(k 7 17 0x387c2d7107ef4070fd782496c5b06ec01995254600c87563e821a45a65491968c29196ec3c3e00eec5daf0d7f01e8620b280f715d904b4bd2f71c2c815241ea3178bdc73f50b25e8b27e207054907a8c5f1f29ea17f8031e2f910bd479e014c2920f0168c5f120b2c65491a483d46149057a027097b581833a09540c56149057ad22d1fcd)
(k 6 9 0x3d54ab4102ec955115070c10d54fc55219b8ee2f2d0bfcee01b7b88ac93306caa1a0f9540d08c6c6745034341cd017f8daa834fc0f00c521a2615686ea1f105fe36aa0d377f))))))
(br 102
(br 98
(k 6 9 0x3d78372f10bfc0e3e674cd84ba86ae0839d27483849c800d090cdc7e093358260ba47c6bf0c60837a4c1e53c801af048f885e2872855e3f0fdab13)
(br 119
(br 56
(k 5 7 0x2ed360f99870d5415cd801c387098f88fc60ba84c07cc16850f86688ba15c13907)
(k 8 11 0x6a59fc7c469c11243f218082e177e3a802611305f0eac2aa5861a7ea59fc7c41112861c349ab0162a2524df85d6317a8054b014bba2b382bfa619d40f83872ab7e61b44eb5630c72aa61ab5fdd230898f884507124bac61f97a85d4b07cf456705bfc2aa59fc25e19d4e5039ce68d23f03b9439550167249e9bf1a44b6ff0bc0701830fe3c2a97a9642f04e51f81fa61130babd558702ce501adab0f1))
(br 133
(k 6 8 0x1f887691f0aa1f374390e274203f870e861dd56fe7b05f86aa07cf0c1fa648ba2fca3e7285e010fd132b)
(k 8 13 0x10c93090c726013089817daa83e6ce370bef94ac7e1ece41c0fd3966c4c2fb0987206898fe55ba892275f2bfa0251455a10246d0edfe0fdfc3f751c807a1130f1bb0ac49b3bf90e03f59c60aacd95cb81bd587886cbeea136aa37d541cace4309c8f2e98707e82eaa958f21336265e64626cc20f1326cae07b09b861511799a1e3098c7cc49058bc570b8797a89b0f0f991e21085b63e2c25e65601e5d179b0925))))
(br 108
(br 94
(k 7 10 0x1760bcc6c34ccb38e41c2f4ade4019ff814bb2fb2f4e41cbc0d818726622cadc41c81a0d18012f1036458b0307fe73ff22c942f305cbd4bee6c2427cc3716397102f59b2b7092816a5c5896ca39bb0f)
(k 7 13 0x34817a20d0f8128210674160d0fb7e841cd0242cc94da1c7f540043c484225900c0f7e0487f5400ead06552ddc06bf88f4d79067aa235e8f86743ddaf52c5089803039c84812796a97a08c84b0fdbc8e50733a1e2cb42f503c9404b341afe0020e090b06e8b8803a5c58ab030d0240b03d1bb08b03a31d2728b09411b))
(br 90
(br 101
(k 7 12 0x7905882920bef4ce960687c558fea81e092ac7d2ddc5595936125fa2c4bab0681ba84d22d7e079798a85816058bb8b179b7e87d8038b5f88b231842cbcc55246500b0fc8a979af4ade4a31943c2f30bccca19a7e87d8ca1f14b85e6162a9201a6c252c61afc038b2b07eb5661979d08faa81e13a0646120249103d640c8d24009842f303671762f503a50b1b)
(k 7 12 0x1cb3d188b672f8f95613fd9e2cab038cd432ac359ce4243d07a0539458da48bb1159c451782d342fb1c9e4449ff8e59c04415e8ce4551ddac80a2f2bd7a160daca481c383e715783f7a2bc7c3577ce5541c55e720257a4818395800cf526f41ea4d7b4866aa8c900de8f958920f0fd08011f03a8c0c179b8986821207ead9a0d4337))
(br 120
(br 72
(k 7 10 0x124dee41f12087eebb6348f86e2ec34f257af5d61cd20dfa4b21b39c83624d5baa0818ea390e5041c87cf7c065ec39582a1b2f55f8657af5d4fc21c140f61c33703f7a0fd794649416955)
(br 99
(k 8 14 0xa3008fa9469e22b806a44f14717716ab2bd76414b892bca3412aeed7dcaf28d067c40f50982f9d059244b0d03154ea79db0f8aa752083e1b3e2096aa2a2a9d76cfdc3f42f5c8f23f2079e6741647f40c65b90a858b21502ee45ebaeda48558282a16ea3e3f65794682259fb95e518bd042a9d76cfdc3f403d784b1fbd04b551501d47721052f6cfdc750f8834f2fef872a0924657b1cbc0c2f0982f2caa8fee84522d655454028881e2f04c05676c038597a92a3b93f5)
(br 75
(k 6 11 0x1ea17a48eaf27e1e4968a492ec2cdd5400554ea7e37db0dc7c17daa81c6e69125462f410308c0d5d81c2c07490aa3e12d541c040940eaa065ea313)
(k 7 10 0x30d1b83e2751760601cdaa898266900d040d20cf88ab751052cbd579067c65426d544c821234882690300445aa80f1163a581899fa8551f0588b5517606ea920f8ea790b156ea2c82d5526bf43f0185503133f51fbad01f3553f0014505aa9b8419b132bc5605e3e6aa7e00f179b03d8554dc0dd566c4e542a904412f10106e2f36c909c3))))
(br 72
(k 7 12 0x61f3886e3fbd0b6ed5e00169490341003553f00eaa43370bc01aabb968c33f1b82ff2650c6c55a283499128dc5821f38bfd9ce40d0424550ce0797996b880b88ab2aa062aa1994553a81e038b2dbb001baa19a47ef4348f80334aaa4d781ac0a32591781a483ff74aecce07461d40cc3691f4187)
(k 7 12 0xf99ce1b8bcd883920480f04aa8b5c44903381c5b48fdeabc2dbb0738224d5a0d6843790f86dd19590c5ae2248aa751fbd0928b608190c2582c232ca4c5968ea0588d5596ec12555823f5e096cb461ac5e06654900669ab1f418707ce20fdeabc219b8b6ec01aa834178ab80f559b036aa0d031307c41b26ead544ddd869b822aa9780b55772d097f))))))))))
(br 195
(br 69
(br 99
(br 152
(k 6 9 0x34454f42fc8fa944842a8b49f25f44f48c2103a9e27a0bb604cf4bc07908424601e7bada21055902f07e3ac9421feea81afe4609a3a95d5085fc0f36d0519)
(k 7 12 0xb28611814b2452d36dae0f7367cfe0798460522ed93754645d511dc5eb3acc5a8a084228a05114ae00c7f4ae0a7e23208afa0a22afc88a2b90414fc5647c16b886b2e8280a8a59bb1e45a0b7b4fece523a4d645618c845c32d36c19135d1d0f00a27c15776c71022ba2d1d45021295d2289f0ba08ee3a0ab34622826c32a58e457f31908a562c8640de4c731dc446452d2f))
(br 108
(k 7 10 0x36a1531740e1bd7ca68c190bada7747378e93629509ca1dd4c5e528e3e3c8e5275e8fa8c191d2b00c9c839780dd6dc9140c9c83877a90e5159d4ce10383fa592908b521490b3d18182d3fb0060a15c664c1939ad22d260b432fe65d5f1064e41c231757ec5d611766c4c10ac8321fd2cbc8b25a1647cca2d5d290f)
(br 93
(k 7 13 0x1c190bad51d690f03e033268a675324a08365a0780f4533a9805192c8c525a40c75348128f980dd4720e0c8c101ba83801baeab48ea5a3a5618964320ac0cbb5d1f0478e5d06414937280ea400c8c118cafce381461018a6a4fd40c82942bb769205262bb46638cf1957032565d0519c650eae918ba2e9481711e381ac8785a14b281a6ab483c740ddc823a967035313)
(br 90
(k 7 10 0x36d77847f636d741c24d7b48299659c1b1eaf87a928224b481807ac83aba10a4b48e908c0c62927487382ba0e5614c0c657906f03a30faf82ba30787d7401a98061eb2628d22b2136c5e07d67cc1f50fb233d4913)
(k 7 13 0x708e5e4e10d8a672ce1d0fe324587f333b6ba8395806619ca0f3fb2b2d04149518d859550f06c790d05d5fb6d8b8e9836de788c3d940cbc85d470338ea326d743dfcc743ca98ce17a8afd22eafd8fea8c3cb407d56fc74bf892aafe601bc81d0fa8fa4ba0647f43cb4ac4c4903ffe103ba8e5e4299cb3824aa80c0cb68fba95820b381b481e2f103e6c193388223490313a1)))))
(br 51
(br 99
(br 152
(k 7 9 0x54f4c727a908bc0503c856401d6c1415aa81d2b5b17cc5d038fc969088e039182e548f98c3174f1053ddb02ba90771d5c159d207166b5919eba09e382a7d6b2307410b4876547d7f0e7e99b259d20eb600c3a9a0f36d0519)
(br 167
(k 6 9 0x8c0f4503c06e1039d22b618060e074ac71c345d519023131d08c455903790321e4be398602232d)
(br 137
(k 5 7 0x74e27702b5d05db00c6d1d338111d5d4500a061f88a05032708a0503411742d052959)
(k 8 12 0xc3bd218ac30cf76c28dea29725ea8822fa0885f6d74052888e6b012d03fa0a0a952228a07f6e49a1dc7e47a3ca28a8566b1728baa2202323a0288a7e2618083e65ef2b843907056c3039f882203aa32032f626119648a06f215ba40e5a0d64620a29640c230fc4de22300ac8eac334a2deb38f8bb13874c735bf98c9d25d83b0cb402ed8ae320391964c3076ed15e40166cb37612cb4ca1d135d0f))))
(br 102
(k 8 13 0x2d118397a2303c36a386c6d10b7afbd889e534d08361187968ee728a6e5393d394792e9c897568e01c5d9b5f6f20c46d20c9743c744c0385e26f9c8083c8d7a1bddd421bca08f2723a7e24cbbca7481e5d00f2e788a2f2492819e5064bc210ca480e4330c7cc06f4db36f54310c83d0102eda483fdf09ca6d741086794b474ac5d0c94472898ba521157c053e8c88aba0e3e0c88cdb3ea29785d13618ba0f982958422336cc319050749af)
(br 108
(k 7 12 0x39c80e7f6290a68c068c8e80e0d81b42a626dbc54a23808be53461b6c4ee191d13639177951c7c4c2f7947d461d2b00e020e41cbc1e517840c9c83877a11646cdf45675307941e10383652229659e8c0c2ec34fc72874adc2bb3fb3441695975464e260d6025d2711613470b4df1957710bd53639231e4ba2d09dca339e0e01efc077904e26072d290f)
(br 90
(k 7 12 0x72490e5741c07a920f5ed202149059391f30faff08deebd2c8b3461f24b3a08084026653395f08c42920e06075a4108c524e90e705741cac0f525461c8a54c230f650db0549285b6ba561c83eb20fb386fa30faf85923790143d2316446db21490313)
(br 84
(k 8 12 0x30c3c7f30716836bc86b39d503e68a495197aa6ce822083819861543c1910f54052d1d3fb10cbf55458bf6d75072b072aa228437939410196d3ba18687516a0d182d550f0f21a6a97cf22d3fb1d3f164ee3b868920d65e061a708618ca59c8e9e817bca8d945a1b6c4ea0bdb7545a771d4707711a9b28b2039198e595351818d80665064197f33c8c32f513ffa754746167a8cb43cdb3a5ca7f7f303eab7e005cf0f550047c008c8eea80fe52d2b13)
(k 5 7 0x35472671aaea56690e2a67e0920f5e2b1f80f4b1a52420b48f882af0d13c3))))))
(br 60
(br 99
(br 112
(k 7 12 0x1b47af23896978da3d0232e49b0ee5741080a996d3ff4984271c32d451f423c4d6d3411914022a02dcb6809ad98687aa45969086180dc885dd641dcf49a039adb44997134da3ebf2228fc49222992d6022a619860749210c3450124dc8f22d6b822e269854221e64d7d19)
(k 7 12 0x17a562ed78076a8c8b4130a40de4bc0314806bb14e782d1648ace068271a30ca2d0142647760ee5e66d9dc3c4b4a46a99d94e9119d39e5a4e1f4ee5ae21e1780a113e885645b1945a420280a2ecf16c8cf76c650ae051711818ca483cde8f24e560277f673c8683927179e8819e91ca0832492ede4ceea061d2cedfeaf20b4808c4d87d24e712d1f))
(br 102
(k 8 11 0x148394d8ed681b26c6d88d9ca43cb4309c9d20735f28be7929019e15f9b1d130e4292b4e5521c8788eaf42f10e47cc6b3394919f87493cd8675691824b6cb928f98fe0c6f44b9893ba80ea48887c4917de89f2861e17285e627230bc00bb63e27a924a2487eba3a7256728fc0fc7f345e52efa4e6b4c11747cd20c705d20f9a6c623e720e00272c20ff942fe92f11302617f4af80249bf29af)
(br 93
(k 8 14 0x9dd45d2fb54745f176a606d24790f28baa67537501b675324c58a40d040bc4cea606118a43a1ed2138c3e51d0d2021f248d2a6065a0c9023d238eede02728e41d7f3006f21d3f506d43769274b947295818f8ca0e51c2f10d395a4741dee4fd44a1fab381a98bf69b14d18ca15846ce063b84e3201959e90330ea8e878986d3b918f23b86b88391f338d18e21e1fc342f14101e322dc1086b15d2f8c141d5391d3f)
(br 90
(k 7 11 0x1fe103d490423ea535fe10a60d1f31cb3818670315b485d248e8391f74958c51ea497c0c1c0f9585f3c94b285e23901faa4be926c0683d9d3fcbb2f1124be67398f9164c50d8f5241f5f2f5136ce6286d241b5f3f50313)
(k 7 12 0x410395e2b053710d3f0bc53627863c8f23a3ca181cf0916299cb38183953519fa085614b0c741c1f0d53d14d46360682069624b0f04b2f127f81b94bf2979650ee963b8ee8e2e87d882b12c3ddc17aa59eea8e9464d83fca5617aa8c21065b4d377cf0f2d1327)))))
(br 93
(br 127
(k 7 12 0x116f60666da4031305922c673deeec26d54ca2c81898fc1ca2964131c8722e09e78cbd9381f39907cd360a174cf36263e8567b611ee6c3e6724611432f6e21ede465bf293955627065241360b6c4eba2189faab5b0549a32f26084be5130c3d21f33fb3243e66139d51d)
(br 115
(k 6 11 0x56322d0fd419169583e67f3178a2809422b348f85a0bc4178bcbf98f27ea56a10646c4c3d0cb4a4813a11642d771b0ee4a67690ee2165032da21265662c3f694553)
(br 101
(k 7 10 0x5b1e8b4327ea1743f991f29f88f8bd9b395d25e24dd489b932bd84a9293f5286ed2403a72babf65e98e5de52f115eb637873b63ac2075ac395d074fd4a40418c985fb4d8d25262bb46194db3b8ea386c41118193b8ec5b49ca2f1a153)
(k 7 11 0x187cae9039e5d541038e50fd7a4bf07c30868a5f8385d91978987a4e4bf295b0c20cf284a3e69203f1255de51f51916579c838ba0bc4fea7f639610e41c16938f98324ba492e5a79e51d2b053cac30e7045b1e8b4459fa87cc0e3216a881a45a098629c11644d311fed7dcd57d324df18a28c9c808e8193903272c20443267392f11c439411f30e4a54c458f988b1d389c8625929a33f))))
(br 81
(k 7 11 0x790f038b4128f985fb728e9fd958bf603d944b1d61074565e20b4766c4c391047cc527e17c1e7f6070935ed2349580f652f41e5627a2039614d8e8997a7e07b943fb6885c74612534486e54d8c1551f3bd2b0690bd3d5bc44f53f97f50a4c25d1712417a8acb2bfa0272228f4422697c65f41f883e6a23e1487cd242b2c856472c87886245bd0105af5b)
(br 102
(k 8 14 0x1c85a520e14aec0f804e41ebc9b17f361faf2b48ce9b72bf80e3fb05e31f21e4c45e27eb5fe47c8622f13f5cf91e42eaacd846ceff672562bc3f53fd919c85ea5d9e4fd44e527e1c8bc5362af957607f489b15ef8c29b89005ace49cbb0a4e4d53f88be5e3d3a214a6dfc61178a6c1cb08bc4bf58cdea9362bfa4bc7463e403d8794078a52c0f0ac0584e41d15cdbfd85787584e41f9cba4bc40e6fc9c2dbb075e45f16f49481e290564fd3367ea2fd9ca5e2729487f5e59b2f513)
(br 90
(k 8 14 0x2ec0533d219ca081ed206ce2f9ecd203672be060e1d23a7f6174e41c24cd893ca67692b2ec1f3387a4f87ccf8a0781c6f7c0f018a624076b390967a7728c1f8bd201e4ff03e90bf7d25e201cd946070785f074fb7a84479039798ca0794c0d9c109dc0c7ce63e414b280e5603d641b5f0847a92065ea698340336d95e435a6c0d9c53078a5643d5f01e42150d9b40790e28db119584223033d493f513)
(br 84
(k 7 11 0xce0e4fecac0d0e4fec527e148383947314961a0bf94726a8b7a4ac74e7878ca2d1b13014ce5040d9c0f98e4fecac22c86727f6293f1dc0e9c9e89ba3470d8a3392b174cecf26e8c3c4dfec07282ce060183802a4dfc6a8e9c9fd81cac03a3e6ca7f62a904e451e497e1a527e055030e9c9e87929184792939470c203394d9589b031b1d2063a4b4a42d9b0f133f5)
(k 7 11 0xd20e434fc1acfca4ce1485a1c8a465ac1c3fb22c078c9c83c7c87e2b7fb0265181b38fec3fb1499c17a8d1cde26ff604c7e5267af57f07f656338fec527e1c916339c8a77c29cf0701b298b608321b0d132f50722907019390731d46ce0622c720e561fd8c9104641cce7206e8c3a527e1fd879473783c36529b133f57b)))))))))
(br 204
(br 60
(br 102
(br 101
(br 173
(k 5 7 0x2e57008052103c02ee9602252122b1d2535fa2075f41e2b82a2e16048acb11d012ff)
(k 8 13 0xf55c089e988074d9e91936420c446210717f8462161084471e2a119dc5ea68595679410e81e23094c2901cf3a40e43948b8be5d248048c5474c38e98f3081c3f431119480f070c4ae237914ba56337527fe2387e4604847365fa0380fe59b024a45ca32994a4f507311ca294b17fb443f48838087e0f01f37ca2392eb1e507572f50fc244049157272b05c0b48808164dd28455c778407486441590b3f6c04e7af43a620b412422387d4a615824fcc09273d2393))
(br 91
(k 6 9 0x10c1219c24115ed795e19e6c25fed4c219babc61219f8a65905926625199c4a42125e20e8162ca9d78160886d4a6247ac8da3d0d9184f483a19c3c8f0d0997)
(br 71
(k 7 10 0x710cfc70959045c3f13a4e566895a3f433a66cb10709230ba492b0492817f9840f827e25d74ac2183e7a35a0709e6c24749b1ff90c875900ea63e62b47e8a07c9394230289a1677071faf)
(k 7 11 0x2ec1592aec3c5620439e008b959380f983e0aed363a05816fa579c23b82094ac1203d78f856048da579e1591802d9d8536564a60a6c765cbec2b06e87c1bd03ecf620df04755ed201d7646048dc943f15deabc17616373a6d1835e05dea6856bb05a5609250fef4843c4038480e7e82024972b3725c1c593f2775))))
(br 90
(br 101
(k 6 9 0x58868119ea4a0836be061e8b2360c44636018111b295941091f4927906d620d843623f31e61eafb287708c420bc53a9580583ec454ab01a1762da1082f145977031f)
(k 8 13 0x2dfe72750efaa758b1f0921c84f4877af1f608be063a2e87abe368f4e9178a18483d4906ca33d5f03d3ff2181ce4378446ca42455ba837161c4233d2ca99cb381a08ca04e3e416728c3eb220a481801a5f54f40f88754baee07d64ba863b0e1645886b381abc35565dc75a41d504242f174a1841e90970147889f29ad577c11d1a4097503074775e86d3b8e8b8970c219095655908a2230b6d751f37))
(br 174
(k 8 14 0x1307da458898686718e01530f87e818dd0400d04d2a6a307862970fcd2a61a208f80f298075413104fd74c137193825a3b5a0587c0d0f103e1a2d7102e061b8fa0825b0c7f5c3e20d208d525f09aa146552cffcc3d7c10d7c1b94bae83ff6be09686080dc8c161828f82e618090ac8ec383f325a08ca2da30b43c970d2c410c384f545309a5d74d703eca2d54b3721c265a3a0e82cea8e8988b132d1f27)
(br 198
(br 99
(k 5 7 0xb49c79a32482143084b4742e6add41649c8286423e116c12d1d0b)
(br 93
(k 7 15 0x2c8052e4b9548fc80892012ece9888fa52a4142faa7ed1eb90fed480ac8430d0f81b8681283623a8a2c882750743e86120f81a1f7507d0c048c4410c3a024b8794c8c11044054608a9989e8530d6984612812465f33a28822a62d1d6f2742d218f83920d88b4748469086f25a710261a2d0340ed36203e1b622d1d0b)
(k 7 11 0x71b84c3a898490309a087e81e2710dd070c10dd4dc2d3a898ea12968741c231893ade0f908a623228881a798f0e42f52c8984647885642108989497b822888843c431250845f0d04240741c1d3703a1fb13a8981a490fa08884a450864bce8483ca646088220253313d041433f30f82d131d2127)))
(br 222
(k 7 11 0x2ee8eb3a2cc784371043a180ac91715f41050c1f752ff05918cebaa68885a24a084b220821d11a914c951408a99460b8454eb410446a4111709313d0d342169a42d1d0775421869a4fceb4bd2bc3c4e2304b4761c2c1d087aa822085a3b0e1a6f42d251aa3e2c11d05a01825d487aa835a2185b5f6219f980b76c3c4109170241e4a96168f80935cdd0c432d1d2721)
(br 54
(k 7 11 0x1d214311e0b4d1b1c4421e60849c7d1096e28463e882a60b08d2445d689c75842a5248c16d613874c3414314c12138e92444f405b8883079be82f140b02c3ec5fe29c7a6810eb2fa4e61a0a1908460b43ca624c8d2584a329874920a0597f83a41433d3fd)
(k 8 10 0x38dc265ee209c70c1506e2dc57d3145a9a0b52c3a420fd4c921d3d2707a827105a4e710f07a4692348582143168e82ac51f8704121431bc164782d346c6f2682c5402c344c5a56b4e28494b00682691b04ed65a0e41c6e2a4461282867a268f49d0598a2d4d108414b1685341433d0908642258b441433d270162a9d314050596a684143210929602968822d433dad3fd3f3)))))))
(br 69
(br 90
(br 101
(k 7 10 0x3703867035300cbe15aed185d00d668406d8a46b2ca1e368650185e28470b2b8062f80ea403150464c8cf5248b08cae1194cba627fe00c8c63261895c067494ac848b1152ac53028841762da15d745759c51ab16ab771f)
(k 8 12 0x535d2c878315d24959822f1091163e304064d093a582ba1ea48e839aa1eaf93617894848396714d46b25187d7c3913a625929090f5240d040f819943a023b6971d5d029a30310c22eabb8eac83a2c8ae162c8298a4606930e02c3a9a518ee3a2987ae8233d492bc1e5183c3a06b2d22184b608e8d51d1f0765cbec04877a4090ee084f9c15faac7f0c12c3c74e9178849483d49078c1771d6937))
(br 84
(k 7 11 0x162491dc92592fb2f818b6ba90c24430925f65f048e8381cf087e8a31654ce59c3909410018d84a08ab01eff63e2960bd4b21f62ca04692ff604bb859084b2da04bb87d88da36964becbe3684ba8e898ca096263e24519b624b2121878776506d0486122182c9dc2a1e27621e8a2ee963a6e1587c3d49006ef463b848db3fb1dc5ea59130f2d)
(br 120
(k 7 11 0x1f01ba8e712415d457029ca08ca03e0b754d28d6411baa481c380fa0e1816ca6e0eeba3bca81eb2962580f05abd88686e0247c556068215c241f07a4692317542c0dd44c588794c119ea486d111b42c41771f69)
(br 54
(k 7 11 0x750447c44c22cbd4b431018e838c9c306c4c073941194820187da41ea487cb4098dc3e62f15705e2262b1b9882637612a45ea36c9b842d02c22da29bbac818ed682dbb5eabc1ea48863e821650c209b9b6ba493d174b2ee2d1d87)
(k 8 11 0x5a1d0dcbc42dc10b47c0b2b89a0a21083522b9985cf40c410beea1b691a4b4410035975691a4b6fd67c1d1b836d234969f985d691a4dc692d7701c820b41c2347885067c168383610a1a09f985a618a4722e58e520682ee12074862de910e5cbd1059c0c3e4b85a1dc1082cebd0336c423e0b43bd20336c423efef2a05a4322489bc1772058282d1d57017061ea491892498147d460f599f05b4625d746e2d1d0826e2d1f7787)))))
(br 102
(br 118
(k 6 9 0xe90f8e9c70390e2986b394882046f57f402bb88e01210f106e09410859c5f0c1e804a6ff60082423672f12ad7fd211abc7ce441074ac27558821a6e55867230d0997)
(br 146
(k 6 9 0xb0ac0404a08fc840860c7e161082df7a4128797e1d0b0ac271d01130ba14a03c26e3a478845120a283a021382228598321134431e2bf0556bf0b1f)
(br 174
(k 7 14 0x90253ef44008f8b0584618169eb826193d6fc1c4b93b0497024a7348f05df809c15599a05c2c4d5cc1dfaac3c48213f704778c8902ede689d3056031e01dca299b394ac97374f5a93ff0042e5ca642e09c7ca7a8e74728e642e0b80e194653046a40b8aaa4062499008022e4c85d3d41700c48497a8db29d0801272b14c97371de10042b04abf44af4b59)
(br 139
(k 6 10 0xb0049255afc2db40eabd1401311521705db0577aaf0bd42a3a169a0ad5f9a57df81a49856fcfcc820c4ad5e4e08db752151d3d0fd5e2b37d8272be10ae4c1395abc5f1d1521)
(br 160
(k 7 12 0xde119646087d8542c5f939d4dbdb4172b8052e0085d4c02a282e16082bfba2b23e9a0fe9645937813a78e6981352531100b92172a55d34411f808008b8789566f003aa5fd3411bca2008b9fc8c9050ba6b681fd32ac443cc01258b25107e4e22ea1f0fca29b2a05d448230535bd4be27a8562ea3271521)
(br 97
(k 7 11 0x2328cc4f40ba982e3053dc2efea119c8099e1da3211821603f07b65fb042d34a909a5cf460de8bf921f210515e3e20f8749c22cb80a454d254971521c1111623e20876c8a15989385c90ed812620b74e68160c447cb521082f84db93c19d)
(k 7 11 0xac26e13d04c5615f0908db2f42d341336c62ff6c95e9e85a5f2100a23490ac3a6e091108e0491a4d7e466f484783ce04e486e09319d9b1921f306f42c579823a1f0b6d3257a7a17a6e3a5e95abc840f8a5f541fab091010295e8abea9a02409235fd07454846a8f889fa3a04f6d2f567a2202d65624b2bc562c84e682ca7b97dd409411823aaf4d084af4d1fab9dd1)))))))
(br 90
(br 101
(k 7 13 0xfa4928c1e096f116446310169a152c809998a1b0d11cb10d11016490ad88cb8a3a56206091ba5024b19d024cafa026ac2c1b629567a923f8aad621adea2bc1ef4104340c12ce096b103271b58a77bf08405d8b68438a77ab1f)
(br 103
(k 7 11 0x90ac125e250886a5034443e63a0e90427a405d08241082798f9d5b6855d46fd30f55dc7704690920e20d1825d40c1d0365cbf2f44b5786439488f4d2ac3a5f8a97e86425f8460094484050bab6d751f)
(k 7 13 0x1ae132e5e978b044360892063562c7caf0f524e930794246080dd57c741c748489228c591f24f089a49070fd0360e37967857c0bc46ca42439068879a1c9d6ac498b67034109710fa57474e90f959764497a1182dac059c0f2ee8d64028598ab21e91a481c385654966bc670369)))
(br 84
(br 174
(k 6 8 0x3384c41069f85a1e1b896ca1096d19464b84d3d444b0f5cdb6aa59b8030107a8cb4744104b3f881b3c383a262d1f)
(br 198
(k 5 8 0x8c3ca6493d0867e60d248922add5626e3a0e8f8887e62c4ab7537168e841431f21)
(br 54
(k 6 8 0x21be845c41660c43337dc506d8a2d4d06e3ac51683a1f432110c435305a469201c6f5236e1c7f637431d3d)
(br 42
(k 5 7 0x1d3d6286c052d02d1d3fb14d046e25d7403010743)
(br 30
(br 222
(k 8 12 0x22964452ce18b20f90a7a842452cc48a6a30ac047380514b2109142ff597fb6f3114a30ac1cc4b20fd14b25194cc70d3d42cc1b6c433f12c8683120bfdf47a2088826410390c897a83d0898886b2078743e4210c447a0f8748402894848a1052c86b2de6ff6219143d0898886b21945a961f0b474870e3f42e894154600a8c5c1985d648ade64b87cdb2c89c483f4514c3eb229a8c0e623087a87b786218bc52e1f03d4607139147)
(k 7 10 0xa8882a4ee2be85a9a0b52c3a4210d4c921e52c74f421888ae00918c4f41f17c5a3a420027aae004927a4610c456416a587c432f8b47485bcc04c0443224891972916780e9ea1fc497871fa15a459ec31fb310b41f43597d9f))
(k 5 8 0x880a3d5c3d00444c41110c5a7a463e88622b25883aea0e87d0c432d21))))))
(br 120
(k 7 11 0x2c4344c03deabda42c9dc0c0d5589a0857869f8dc01069d44caf690dd070c218eedfa1a06f59f6aba81838dc1bc7a776703410f4eed39a046ea0186dd804c2db6ea921fbd57859031dc7c3d494187)
(k 7 10 0x1fd81c8208756821fa0dc831e2097f86e27dbc453d35485050ce90b704391059c0c1c07cdc433f0d1fd42ea31c8720d9481a0bbe6843970b7040b2c818423e3785a4216ed8862d0b06c650fba80a5a0187d0efd67c20d185a3a1a4826e2d1f772f44596ddabc3d00e8c431f410e177c10f4ee431f105fe7a43791dd587)))))))
(br 69
(br 222
(br 108
(br 174
(k 7 14 0x106210b8560f9b828a2188b9ce5d10617152c8ff8624186e0f17150dc1e4352ae6495c371703d6414cc450a26242058855c59324375117054d05129828b8a32fd1043a0ab8a7a85ea35f757c715c2f191448431530c5145717e38881b131ae3e6e0303fe031709b913a114b6a90f7a0247d45a4a048aa14875fcfe45a5e8a61ccc210585aa62c8dc145c07d9986651157147)
(br 198
(k 7 11 0x457d0cc049f981e090f508a121aaa024ba621b82514330eacd88888f02b7d857330145d1c5307d7a0a5e2764ca60d829880620999d24abd0ea2d98090e87ec439208120f3f303c3d554842395d7fc1f62f57fc1f65e07cce88f1e268b425550d82858d7025053e42b854d7114f3508be8362d519)
(br 180
(k 6 10 0x3e484b4228482f5105e668e5ea2a6845090943c8554178281e8a0b1b0a20f2105e28570f03c5e3615ccc57c70f90fa111d5e83ee2f334519)
(k 7 12 0x4c4a161c42f478c999355c3885864140e8c81d548cab8055701b256444150bc9aae084cc594d0509a9d0bb904509550246c3222621143262499642b3121324164506cc6e42f9c904ca2d0d88225b05ae413f70686c641421314cc821d0bfdc55df40597f8aa2d4d094456d82ccf1419897140f04aa84a5a42269f4150b7147))))
(br 84
(br 98
(k 5 7 0x1216a386c4c0c593860d89849b8720621259d1898d8097503f41267394503)
(br 103
(k 7 10 0x1d7edb66fa9fec2b1f3511648a311176c430c48abf6db7d1dcc94524c8a62a212084c40e158323a220c85662c206d641b310cb6c15242395c54572f50ad64862a83d422aaa1a88ff62f130e94170325faae26bf62c82e3f105114172547db0f)
(br 101
(k 7 11 0x2f51d4b2a83a1a2c8b414d260517a36514c246c3be382d171462e060a1945a2e1f8ba4ce06b2174bd4b20bc5469ea3f100a2ec72fd5fb18e3fa63978a79ab8781781ac80f17b086dd18b8bc0c145d01223261e8ff9460a62638190f8f51dc225fa03cbc4a949d1c1ab9585d57188a62fdae83ac228d74a65eadf602e250f210c42d77531500a2e2e99ac83e188481ea3652c449751d9347)
(k 6 9 0x154559709f2da91750570f0c4adfcc0f15c51312b2fb0a4ae24cacc4243abf98565f61584838e8290900b865613cdb61e7f6ad2d))))
(br 120
(k 8 11 0xae0355392bc57257503f7a651540557af5d40e1c12825db0f1f10ff721f0d07725650b20b171b6920f26c7c170d54dc4b588e2b109477714b1f10075eea5c81457250140aa4c5d1c0b5771551301e1f371240e0161c7ef407af6900a9a015b464244cd3436f54fc4641f105e6aad5336d1105e2e8dcfc4144917ab9b62f473d0a6931462e575d1300a926e0937545014bea42f911b60a92076600a074620c66050fb1a6a47c3381a986e03097741)
(br 99
(br 54
(k 7 10 0x4316b88114b256aa1f8b48fde81f69af059178140d2403a3156d22b8bc0a45031f410145c8cc9972590ef723b90b6c145c479deccc1370fc4fa08b6a2ab9822b9449ae204c7c41f7960999ce0517182fa49bd471d)
(br 66
(k 5 7 0x527107ef55e0dddc79432e4b9028b89e6ae322d1d)
(br 72
(br 174
(k 5 6 0x68bd460f154d22d1f0db05172b97a1f471d)
(k 8 13 0x5c882ae0c8f414028b8bc2c9ca4c171f88bf4163e45717b5d987a2103d035712e7a1eed828453d0742ee4fc40aa2e1772164bf42dc917828e2aefa0b4755e6dde85ae28f7ea1e88401ab87a0bb90cc196d9e829f88e2db2f482aa5c815ce172b82f052bafb972570858e59052fd8f915c0ad6fa2b80a2e065b60a570764caf2f2fd0e459c34992e0cdcb6c14fc4018764c6d828b8065fc62b89e25f736c145daecc578765c2b5513442711f477f7))
(k 6 8 0x3c8183f7a06d785ae22587c44bc112c32f23fbeb8960d60983aeee3a2481703a30ab7503348f842592286437771d41))))
(br 117
(k 7 13 0xe4741c06bfb9b835cc51cf46b955b67a1b22d988a1c8a4868e421c80ddd041d034dc790b47c4ea188e2ae1a2624c45661744a71046a4c4f41102e62573d192288a0b8951c8507b40703aea2b8c47c44c03c5c94472bb8aa8531b648a65d498dd1c10e18e515075422ab88a622d0ae1e2b8d8ba9314a38981dcac747c464df8fdc36ab5523c22770d377f)
(k 7 13 0x331b90516191189082dc900cfc41f0594cc4141d20ab86d97dd4746e64994ea5a2f86caad37ea1485aca49965a4fcc1d1b8b41d27f87d43e22d697704c712d03e4abd6906b28bba5ac413791d03a691308aa60683da328dc5a5eb483e216e08961a04eadd475fc3700d041315968921f5e905a4078dc3e62f157114d22b3101f4abd0f984584599583c1f12cdd5a47545031dd5))))))
(br 90
(br 173
(k 6 8 0xfed5e14652f612052368269030461d7b349583e60f1865645093706e2928436061208cce2b030f13)
(br 194
(k 7 10 0xde67858363d31192421b85e26ae3248437573ffa92e41d570e2561d4702c454701636059e98f1845215c86e1357a92f500e560ad42aa6fae2e42c1be4a2922454701f1e388751416ae00c12362895988a80ea3a4484cf0eb788236812ea3a8a02456a2018a256099d3193)
(br 152
(k 6 9 0x701899a42f14932b8a9cf0b6d006370e878dac509446aa56692101117252b88e6b0dc26c216158dce749818c25713233d)
(br 145
(k 7 10 0x1147012128797e9840f83c95222e4204a13a51497e9d24dbd94f9dbc3d0a8cf9d172e48ec216078139b2fd0a453078266f9c2887b080b3d3e8440e889f53dc5c8c1bc226d9bc227a133a530de153d0b31)
(k 7 11 0xb378aa4213b7206e74db9e161191411b6e38439f24db73dbc499c5bccf1c55c2c05b691be81885c8e743e9195dc431074fa49ce9183a0c6748d15b444d71f64c0f151040f159ba19084893131bc8a0609b5c86114566326121447405b68f98e9324d868a120538e162b9298625450f371fd)))))
(br 198
(br 108
(k 8 14 0x11a50448cc9b92cd72232e42263ae3e82c7f24e88a237d0ff03cb30b170e82607974fe4a34b83cba1fe529741e2a86c2c5c3a1ea03f41c120f0bec4a6faedf65c82283044648c510b9929a42023d21d2317972513101f26617c7a8bd9d48796bb087415838f8074601cad421b092448a08ab83211230f150e4620789836c928c3ca5646128e3c5315a8a5d0f51962550911174550dd980f152e4462257190793)
(br 120
(k 6 8 0x8caeaa1e5d41195de4e5040f501c7da49d0792461895542c0c888f9b8462c812461542e6c5c03dd8b2230f50301e930d0bd42a93075713)
(br 84
(k 7 10 0x8a1b01f75432a9582b2fb15c62120acbec120e3a078aa565a0e4240069b9d23091b0bb46118480355072b0320f517aa4d5c2798195d642ed483d45ea01ac91878982b510111b2308df43122a884856922b9642115c4ebec250984a6729230f37)
(k 7 10 0x3c6e691685a0643c6ace25f1d07e6d22d2c45a3a14c0d07b415a4a8c430f0acd23e1881e06611dd50ac6e588b4ea261c8861a1b8f249031b410b41b15c3c4c0bfec434ddfc228c4746e0ac1e3e226094b418958e838130f0944656aa04c6c073941d509))))
(br 210
(br 108
(k 6 11 0x1343c2ba6896420241e4205a687d8a10902c421e2aaa01cac210f2d0120f23388d893a32742421118787f20383fa42e178a0461efa15c1cd616532cc13cf2f19)
(br 120
(k 6 9 0x4b29b832d224c0e0f570bc2caa85818982ec0dd40b17aa898130d27416aa6e05cdc3d0c81a08253d69b3)
(k 8 16 0x12b273c519121325bcb203d840f032303c0eae5194c0e620e8dc5a165d5a6fd4370e8b4932cb49f986e1d169a5fcc90d806d20f98920ea32b194d21d0fd51d45a0c4ac1c6e6483414818da080e0ae261e1195aa872118da0ea8322d06ccf2b878981b55069bbf8483ac9012260490cdc342989b131b918485a59934323d41031b0ae59650428f65219b81913174dc7457186cc43212d0f0f2376509632751d01d0c3c879361204838dd540640d5c46212d2b27)))
(br 234
(br 54
(k 7 11 0x154ce3fb00c1cc5092225c844cc640b02c6d8a678ca6946530582669493da107cc4d089447c070b05d2b01888571888cad85243895d1869035333c1323388c23a1f5a198ae9a0c888234308c44f4018d8261e1b89354ab8160627422b88caf3c1f305fce088b87e826379b64a38be6390dc51072b3109)
(br 66
(k 6 11 0x361082ac50cd987898b310879b80f131bd080f131b8b41690b14111969ad146262b02a166f1098b66678c87bd80d191681d3fb164a5ec2b5086c60e78781e5d14a3898190d3709)
(br 42
(k 7 11 0x168dc560f433265969074822d34f682d01838dc1b4104c2d068387a1b41ed090f403168d81b133901e260c8e87a5abe6024dc3a1a074643603a186eaa066323d132d2b270d2422d0456605a68d80f058d8a8120f05e28666b8881636690ccb12588972574d0d197b104049346c2ac51e465ec03c162a19653707aaad21186e0f0bcd87a1938ab80b550313a1)
(k 7 12 0x5203071b81a39410ac6e068982a069e93a3d1b41ed06e1be79848829f70328c060744c4337084b73cc3c0b43c4d7cc2a899c80913194dc341307cc060fd07154866e26884b4ac9c55018ce82691a41f164710b55c33706e2a87cd81e710313a1))))
(br 246
(br 54
(k 7 12 0x6602ee4ae05e7a6846a329924550b3d154ce0e9fd80fdd74983bd80cbe934490e9e81d7d24d24841d1685b0833190aeb20ec9a6c783e2c8797f90eb4311784224f3c8e9b1e268aa421c554f4bfc094f55439414309)
(k 8 12 0x1a40c6903958d26e108373a0c90c5afa6286c5a9a1690cf7b41680c1c6e0ae329a2136caa7a820b41c0da68bedb3d41ed0913a4db904955231c55cf42ba6816493d910dcd20f55c06279f424e8540fe78cc6402e1f64632fa6483c45b923d5cc516a3a68ae29988862d0b43943830c8262d49233d0323a4100c56aa0e8dd0c849c33c8f3a7d21084169a379346c0b2d0420b4dc51343a1f00e8c6f1082c242f327887d921e2a33c7dc6654b5c2f594d2e446217d197b))
(k 7 12 0xfa2d1d3fb11c19a384219cf11cae232cbe878980cd98841d1690df43cdc07898de840c97d842c50cb48b411b3c8e570f1307cc45bb079bd68191103222229982aa36603d743fa0ac19460f590bc64214e81e2a7e79e098ac1b628643df5ec430c83a552d03a7f619d64a5ec0643623662c95c46fa15832c10fcf24cba8e260441117f879855543602cfaaa86193709)))))))
(br 102
(br 101
(k 7 11 0x72807e505ea1e03f2ab807e5015f11ca0f5703dca025e20745693e50745672c23a4ffce54b0ad842c59e840093958387e85a00d78723a17eb6c1b411d239d103918494823090d84636c944612138e8780ee5a103a792fb09fa4749383822bde52b9b)
(br 91
(k 6 11 0x10cdc1d3f36c0be903f4baa75e1c821270f0d99e29884960c214ba88fc0da99561be94109cbeab11fd23646558471e9f9afce4670fdb09)
(br 109
(k 6 10 0x139030e0d689ce474390ffc0eeb5e108c6f4309c8fa011f5853c46b0381f33ff2181c046d619900e431f307ef3886073123)
(br 103
(k 6 9 0x3c138486830b3928745f11799395cb89b03848108788bcc94abbd30400c7cb9395ba9621d69)
(k 8 11 0x1d0944e0e1d272a63aa84d230804622f308c023e64d8c4023e720f5e0bc43e7a22ff0e50c2ff6703c11b38635e720e3f80e17a89f95d42725f94bec118f983aaf11f48312288ebcbe0e0e8fccaf0e8943f1230f521f29ccd8485f61f3007e8bd584943c231f36701e1d3c97d97a1f89282fb6f90f25f67e2463e60d81f13927e99b1346d92b39835e0f83e6ea0959e1fa1f39727072cc9a5e908d2129c9f98210f3268e8970bd4dee9b0f57515eaafd093927e52b)))))
(br 90
(k 7 11 0xf54f48672002be23e2499c0cac6d1e8da433a4f424339bc09339e9c834148499c6c0d04932bd65a404948560588c6c0c2b03d2349030bc44729099303c2b0d8461e060494ac82b0d83c1a065ea260f8562a034243a6907c0d09756d00cd51d3d00c47a0848d8157d4e80d078743e220d85b68560f2104a121d3d4337)
(br 93
(br 198
(k 7 12 0x5586c2504d21d0228494c0d045b361643c108068a82121d2ff0563fa307855bca084853098080c34b11d8f06292018fd4c2d1d0743d845704e5f0f56fb0721ea114632a13869ffd496275168a84f26348b75c1c2b1e4ea04869f84e07ba8b113ba869b8b401a98108c4e4fc2903094143)
(br 66
(k 6 11 0x1e76610c741e621e99081d19110ac1d0f0d8a98b3a1b8867e2d7d05ff660760c43d32110e74348c86c44be43ff258bfc1d614d85a3f4395)
(br 54
(k 7 11 0x2890886fa03ed845fe8f4d0821d61024bfc867a11e336602c921d830b487a6421083cc69191103ac22ff06e3d34059243ac2433d2f90fa3d0f40e8b87a4a421f6c2074f4bfc4d8f1f4570b894f50c690e9061d411195)
(k 8 13 0x2ccfa4d0f10b49ce21d43c4e2270fb2acbe169387ae30608644a9129c5140710cdcc5441596ed95200de9c4fc0d88acc5586c44640eb081c867a821721187d8cbe8162a1bc6e74c5219088f196286c5a9a27c92c5a0b49db6867a0fc345a69064312b9e886428225ac45a1b0850e3dc4d09a191d0f114542db0f4421941170376611108f4943d05b8d7a83a41168226d9e8850c9e54529e81a068e9a4658a025046c5a10444169e49db61b3d432f93f3))))
(br 84
(k 8 11 0x358e8c87a3c825b50c1d272120683d5307cc34e59c0cab06849bb068e94309393f410741e0e8683117c404179cb83e6ea1286560e1941e090ec781d1687b081c044fa3603d5d4ac6d0d0907bb603d5d4843d0cdc090e83a1a0eaac1a8e17a3a96c53a85e5a560110cdda0818b4018cd18324791848d82ff308326d8f6505e29b6d1e86d08c78bc239b191d059196d0421f99e842236d0f5612d0f13)
(br 117
(k 8 11 0x2ff2180d869d63c2ac36fe6b8e3561882c6db5d50cdc9b1621a1fa097423e25586c35fc4cc10185a01bfb97c81aa13fbcab547112e18d70d0acb43f41c269b67ad53fd0556647a6884433d2f91d43f039c83659885fdca654268f421268f754ff4150233a4d1b39d427a5f200e6c0e4317fca8478daf9a8413ab01ce4130d6d0fd0a618a288494010a6627a1896464422e03d0145470547ad56f1bc9d3d3171c341)
(k 5 8 0x7ace0682071b83381a08dc0e39411269b6c4344c3f4071b84c3741c3))))))))))))))))
(br 146
(br 180
(br 102
(br 117
(br 161
(k 6 9 0x4d8aeef37042da28bf9480b4fb4789b2fd7798e4dd48b9087883e50174fd36db8394e42ba31d3af69710c993618bc86d57274548f9a89889d1f363ad45)
(br 159
(k 6 8 0x64b70c8ff8c7371bcfc1f1e0d817290f2106bca0f0e4fc41371bc5d1b0eebaa252021decf9e3d954d48219c3ca26f2993)
(k 8 13 0x17e50fc7fc0d8b83858620d8b9081f2470d42f020d872a3522891cad3c89e04362a1e4dea27810dc68082b544c6bc007ac5718c6d69aa28ab11554d482229449e4e4420d0821410f228de45771de1e356084134ba7e8b7134b8087872794527191279e2a89cd449e78299f57a14e43f0381310e7aa4a7b6fe41bca6acaa098846d3dc23f788ac620ab89710d586c455501ad8f)))
(br 119
(br 161
(k 6 12 0x701d8402d556ed2014eccb029782cac3e435014ec17020588c0a05a546a058aaa8c77217909de56b08a47c15af48cc54410ae863352302a381f3f11798c0b3145)
(br 166
(k 5 9 0xee054eedc10d58630a808760187270023b1fd004762a41b70f90223b1a9880a3e8a6f)
(k 8 12 0x3ec68a11914510b108470100514bd4108111301810620ea20225131ad45a91bdc224111440c1b7404510b07ea242731a0ec848a108a30603c43e48a81dd0116a076f71552c771e7644523aa9c858ac88011bcc351290502a1f26f0c452a2462045402a7d82b550f9be2bb501515dcb03f14a597e72a23788211df13144da3c9ad28a2289a8f8b707aa89083b8101d0a5a8bf39552b1845276a245158f)))
(br 113
(br 161
(br 88
(k 6 9 0x515b71f88175d02a884223054143c8143e6dceceb4e8056fb54b688a236308a0597184878477015b6dcbc5a8e15b9087e8b82a11a78edd6c20a926b721ef0f)
(k 8 13 0x1cb95444d8389710b0f08216118f2978b7613b021179b07c0f94a8565c3b21617787861552294463d3395ec152acd5e4211b1ca0f0fd03e6c1d9448c8a6201fbc2e52f1d88a2175878e13907ea6c7f51fa97c79545857dc0781f362e72845971f3631526a75859d61e2b50abf2df51215be5e3b610c242548eca24645319ff7f1ca275d4b84bb18c48c4bb08c514d4e574862f270d5978460651eb779a93bcc20a7608584132dc7c2797108b87b68210c4eb170b5d02e2a469391))
(br 105
(k 5 6 0x748c32e1b82c79aa2719014397781ba9315dcb)
(br 133
(k 5 7 0x51178ec0b9d8bf0c271e0bd3c762dc142e6fb519)
(br 84
(k 8 12 0x19014bd22144bc043923c6d0aeff685e17a7b85e0a9e0e4bc0a80c8da83617d90e72dee0d01fa2607e9c8fa9d8012fb03c025139cb2323c3205f79691514fd2440f92f05e010f919064443b0083c5449e5842950ac7a45452c21008771e24c06440f91904219005ca3fa1f2473848e27f2a8979c8022f14e43220083e3c6c5c45036267b4bc7832239163c18a8e580801cb228643f3ca5e3e1c0b8c4bea461ff3bf1c40c994e9715019135)
(br 175
(k 7 11 0xce1b001916598a4dfc1b0059cbec1b130f2a77f0fa9c93625da99c1119726cefe6597d819111313f4ab0f505e22b7e5687c56a18f959fb4e6c41e63e7ac79339d81cc38f8a6c49c8b3f682e054f1563237ce4510a82c78316fb0e4547f9391b506a6f96703e45435008d81fa9b51cb2f3)
(k 7 10 0x500c78032210e59dc91153942a112659c64930ff914026c9545419244a56f8f2288191205159602ce22888cb0122800a943d57eab1e36258ab32d552d44223643d432d1fbe7c3dabf3923c019123d2601cb67b135))))))
(br 120
(k 7 12 0x4c13bb03fcb05eb0609aec88086bdd450c81f52a686c1f3d96227b31e6a0397632cbed9cdc488651f6a2659d76f6008ecc4fc75b7c1c07bb18c7762264630cdc005cb5626f68208d260f130626a5b9d8ef671f3725)
(br 122
(k 7 11 0xe1291b91e728a51c4cbd1391e530e06e13231020f1d52b596aa6b622a86467cb290c3de37154e56f92c4fc40a264a09a1ef5a4550951f020d247963bd7446052526c531ea2014951e8e39536029d24a3e6c6374da72ae314585)
(k 7 11 0x263517e265203c4c94e52ac28321dc0944130f05e261ac4c5ca4004643b8f134123c1618884be140b0c85faa8d9be3cd4fce50933567e10d4e500a09f84e251743caaf840527765f66904e413f01ff80d5a0821910ca3c9f844c109d864bb25084025e1d91c3b6f8f297b))))))
(br 122
(br 108
(k 8 13 0x21d2247a053f407d7138bfe014960c1e49c94cdb43acfef3b205b344e058470f126c7839874579d53508c7905b6433270f907e211878b64cd1e6bb642d1c7913e1602e144a4f91affeb85279d908c424ea2051915d33354847914c787e69f2791baa17038a368be4e503914a70f9271909c8a0a2974e4217b9fd9a27c8685dd5270153ccc118a72c811deba0514a8928660c6291c8b0aef01e29ed7810b77)
(br 84
(br 105
(k 6 9 0x315be2866f4238f4bf56a658bcef25515d1de5fa34a494320a0661ccb62a881f31492a390e2aa7988d4f5f33d2329c231447cc51310bf672ae4a618ae72056b45)
(k 7 11 0xa1072857412c19755da10e5169c791e754131c2dac528456bec76424554c5174f2323e2964885f6bf3c8f89c8e5792a830a5e98bdc5ba7bc8f89285f60bec152e3e2e5748c2bd22bcc3812aaaf88028709f2a3e25f6184944cea0e6e884d7115fc6432cbcc2f75f339550c6323f9dc393ded314323b8f88bb220cbf97b82fbe5cb4b254197f75a72b))
(br 120
(k 7 11 0x6e0f64764d92458a19b1cf29c45d929c3fb55e766ec04d3434d22286e0f8fd9b13536406236b40e673729cac75f299db226461c9d50e09e720c9dd2c7c44d1a01efc9fad26297e4fd512451ec539d9144220c9c9ae774ba7af03e2263bb5cd78d1af8a4f935ec434dcd71ddaf7e33a7eb4819b76b84b2f777a70fed535335aeee11a3f1419a0cd47f5f93f454e16db1d925)
(br 96
(k 7 14 0x6280f55f9caa80ea71b8482a87a84a9fa9e12923020c8891fd5692a44f48bc2278bd44fbd1486813250f0a405e288a337b0e063151c0d278fd81a0cf08161e87aa781f369bac9516b405e2864c55118a1662dba38328aff0a0cd3f3d91b75f145fcfaa883059a96e33aa10ace1ea6a9aa7e62f3bf02f73947488852f7ad4fd4f69)
(k 7 13 0x6e428680667f24a7b0aaa214cf6414896b56a20d44514fd07cc06291f543c2b48721f10697a13f47c4bb148681c38121e84a563e204a52121c99c5525030d1303f69fa1483e62927f8454ffad39bf0fe473b948228c4e4fd55436140e554526ad687c53f41ed687c43d4af19e1467b10d7b50743979f6827f9b4fd46d778501e8592bfa88f4ff851484a590563ccc776a9f985515b1adbf694f)))))
(br 117
(br 108
(br 134
(k 7 12 0x22882420b033377280219a794aee58c70b228669f02d3d7494071490a03938a43441f28a40bc6ecdc7e00e0ca43429277f016838502c975c198ec032ad300c3f948b85a781f9c838fa01294119)
(k 8 13 0x28c99149c0872c8a9f2ee2843ca7ca293b5c642853e49c4d5581a15bfb93bc8322104aa2470bd7c50cc339309e3c422288a93ab23c513bd1e4c8a4e6a0620fd4d8021f3424527190843245774b123260b1463c2545033794eae8339112c9879254504f2a9d8f6d23c3fa891c2f14012282e16ee50914229397c88aee329e095752602d1e930d1751e00c942c91934f511fd1a857793d1c49998d403254555))
(br 96
(k 8 12 0x37a9d74052621cb04e6a09e841ada0d604a705a681ea0d277512eda1535c97273d05a78451ea7aa8009aae8fc6e441881cf56e0183c2c27954f64c09cfeaa1e1b2115c0b3101a29280229cf50726b71089f3f8687f01a891d3c2f1403379144f0f34f42036c41ea970bc69c3c2f120a2938413927914410f13d623fbe99e2520bcd0db84d838980bc4fcc34fb6241bc8f21ea22bf9b88a2115c63d2b53b4290d7f3f1b19)
(br 120
(k 7 11 0x4b130762658da9b9e42d49cfc258fa0e4e26ea027310197d80cae9382719128dbf9b803bb139f84e138384f272045d63b1e501898687d2707d2713370261ea0d03410bc4628081a939981c775b808ca4ed4e50653a35270e56300ae83225932f109401190fd13274453531a7)
(br 84
(br 98
(k 6 8 0xfc6e0869c6e5e2126734e37b508ac65724c8a63d203c1a1bc30373e25aac1eb2aeaaa0651e36070842f507ac88657425489228f260daf31e004bc536ef190f13)
(k 7 12 0x2ba5ad40f13c192797ead64de4250c832255fb5a948990a51036f21e4ac1f636a6e079141a7e189265fb24fbc9e27a798982bcb3bd96a247a440f25b5371748b0a1e83c8a7eaa2a8560f032029e26175268e49804ac2b8c8943c35455fb0e41e453f00712d9c644a1f6a0e53caa2ecbec1f37f1c8a52c48b2c3d53a357551a7))
(k 7 12 0x42aa842018ca080b94898fc4988e5226f20369fa6504af21285df976290d1302eca1b1948f0d2908acb5e7e3fc2aa855331161417d8e4260200914c6bc19aea4c4e98a2928321786419d34b4e926190d0638a250a38a0216534e01ea7e115272b4e62538a4caaa00a3c8f071571e1e198642fd80c8ae8915593133341ea07e84ec794d6a47b42f12a85f272290d03414f)))))
(br 127
(br 120
(k 8 11 0x4acec337114327e09435193706a327e0fc3337197de901523cb18a6d3b037273b158f0faee12cdce93381cfc9c640c9b22a6e4b6a126b23506a01df1d91e281ea0764e2a961df62dac50d0cfb26b1e1a8eeab410cc371707a95a328dc5c346a5b8cdf49c64171b21a35570326e69ef25130640d6c91e19cfbb114d44cb391a0e132332c358f2dc65042b8d65bef91b382367d92503)
(br 115
(k 7 11 0x32c3392866d4418721c17916ec462912aa96233928bfad3394b48ee0fd0456d0ac7853965b81a0f53f13b41eba6335a829e119125e08db46b960f35a8213d06dc6427c4dfc0aba60b99670fd258d)
(br 116
(br 84
(k 7 10 0x118371e4b9636a322b9762e4a2b85e22f966e4b85e212325c19b500396aa66104cb550fd173f35410e2bf80db94ba792cc512a960dcb558702798b8cd6419bc821b70f8e991e285fa1d8b85e2361274f2ae4a025171de2a58ce4f054da76f31e06dddb10d13fba0ec5f4c7f137faae552c319b63c573302f2a3d112da4f0f901791913)
(k 6 11 0x82066d5a40c8940b9f3f504a26fe0fd0d2322565bb82e95c7cc1fa821569c191329ad0ab760983f4ce52156328f132aa5d061d3c2ae583620db8c86113258d))
(k 7 9 0x8d033190cf623ca0c78985eaa4e30d5b1a5a95425134f6904625b516a46254f16275970944cc512bf81912cb800918c8944e9c631783923c51443639cb275ba1f109e3b617f2555272b))))
(br 167
(br 82
(k 7 11 0x4c56ca2081802af0fa7e1365064196f16edaa245095127d0bcc9f227a071a004667aaf06d279e89b286a93cf44c1bd90364f314bd39aa7f0f53d54ac9c6500e56064d4fcc407aa08fc56278381d0806139584e9383c63c2e88bbe4e66da3797a8e01a29a86d228252b0f927197b)
(br 92
(k 7 11 0x38452f60377ef6348d6031a7e0c4450dbd9f8bd313dc284f3d13650bb0bec9dec0d9a989f8d95d19427573f13a107e05275e8f631510323ebba58629eb109d55947b174c494ac468c8550f506d651ab74f13ebd0cbda34411de153c0cbda840f52cadd3d1b5ef9fe096c48d4101ca48dbd032fe63bdfa36147f420a78369f5e85f69e0d8cbd97641a116e9e198d4f303)
(br 87
(k 8 11 0xd2468a24e7e2344e7a3bb78d93d25364210c53d1ad2a35e1f9b43f42bb87b469f8d821e909d1a9f612a145c7dbd3d653648269036aa32b481fa829e1b40b7751378d7191b7b17a7a8734855d920f0c6818aa32b480f532b497eaa9e438fdb20040b7e1caeaa9381bd700d227707e89d3c0bcd7aeea208efcba36aaf65606a7e1e86a7e320230cfd843e87fbe0e2b23254627d051ec7b3eb687e2bdf5da1)
(k 6 9 0x412715447258d12e136c876aa4e1224a9e2793bd958d7244ee9ef648c6818f60057c4230087e89f362603a1))))
(br 172
(br 87
(k 8 12 0x2c42b5500f64010ba560357c8b48854381839911295815129e9469c031595e77870af893be28640401928a22e8ad7c8b483642aecfe4a4399ea25b9be1e27a5da1c538a80c0e296e5b9dcf40a9980c0236323095e232bc462e7e0391654f1c287245a6bc76b4a1cc53aac4340c2af09621a87658d0964f6ae284a128a93f8aaa488d4257713fd0ebb00e2c084a096453c0bcd5644d4179aee45dc2913dc2d78500eef154411eb81fa9e00eec9401919de0325911b7b)
(k 7 11 0xd2216fcd215d3a7855ad1b32e130769f279caac881faad12a9f22071a0d8bb0fd3b977229e005225eabd0c4064a56f60184389b290a43a15540d3c6907fb7c5650f46a1e8c84a00d6962fa7fc5038d10aee28a0714322146437251b214e5489fc94ac855d90ebb06404a7bc20495dc7f25954d49f35c854b27c09768551c50c8672513c8385191b037b0d))
(br 177
(br 92
(br 120
(k 7 9 0x1b89fa1feb8ebb21fcdc19479f8ddd80dbf9b8350dda9f902b70fc6db2276204cdd0424c190113e10170fd13070bec4b09ff3e6db1130bb8a2b8c91e36fe6e05f756e0d5ec07ca045c4e3c36c886b1e19333f27)
(k 7 11 0x914683d0119a3c9cd206405264883f1b193327cde818f7b0275d0d9b8190dbd8326d032667ea19a3e54c50cae939f8fe7d1156e0c99a3c9e14c50ca0407c8033e3319478d8066f7741933273d1365162aa428337af60f2ca261ab140f9197b079c50f91e544793d55272b))
(k 7 9 0x4398646347928b8431454393817aaf43f5ec131f40a797b10e31053caa83609d89d7649cac19628fa1398f48bfb70db6415ba93da89e7913c9dec2323e94270643f40447938955c193113a1))
(k 7 11 0x69138539c8464432258d0aa4e2d5540c6f4e5e5ecac2a9e5ec2a87eab4099c83646340c01a28478655c4c065ee118f2759147f580fa919282b99805746f99a0d4e472229c6c64d913c7da8832300d141b198da1))))))))
(br 174
(br 172
(br 108
(br 117
(k 7 10 0x648450192a143b08e53de22c29fcbf81ff0940c3417128db24c564a2dd89e00c940317eb1d86e0681f7c880b83e3856475d1f4723fe09fce1a06648c515c4834fa04c9408b88171d70363240e29ce510dc89147d0be4d481de4948742b35ce4174f711501)
(br 166
(k 7 10 0xe9b82f0a03076440fc2982d71d8704402992650a3b4f52b2640a8ba0c235c88c390a6ab5c75a4333e87d5f52e654440453e54bbef35e160c379c0def6d42b9577e483e855065e63052c9e676a41803835fd09e06661a0452c857f0ec1185d71d1b)
(br 103
(k 6 12 0x7f514215fecef671d868d36a16b7ed58177846766bc28fe283b0d03fc20f86b8817418686dc3764a0b83fd60b9d82fb81075a6d417a86b87be44bd2d4fe3a29c9)
(k 8 13 0x64916ec295ec3803bb91114762f4af5cbd1aca432b5ddf082b1f0ecd62bb500cbd3895838a906812075c4f998a21bd30361b06074521a4562c0d48d341a064475e9a0d023fe41a04521d1fd4ff08715d8764592c515bf012f487489c5840d031778ac90560323914d3241f184476a5e217dc8d22c90d8300d713beee45920fcbd452073bc7c51648e3036b8a02ce23857c538c288a91128e84cb3b886118b8a4494ac4cc881b8a25ef5d))))
(br 72
(k 7 13 0x15db569192025d5b2d42eda806cfdc56d405a448908c49112cbad8255d1b802ceaa561b8cfb202a336ad2060151912ce5179eb9bdab490a27c9b86b28255d065b51dc89aee1250015cc18de28fb5490dae49b85c9622ad36a0070ed30a323a00b92f584a766e01c2aa80e1ff864b7ec08ab5f4474648082e4f1d98e17eb915b09)
(br 102
(k 7 12 0x10a3e608eabc0ac94dc4195ae84525092f4643f064757ddfc049287e325782726ec074df24150fd82215ed3e8cc3834fb4fbce32057b42b5c829171f01e22a43020e836eb177dc9012bc1d5782e123e87ad484d210fd8e74d41f6836fa134842f025ea1bbbcbfeb06dde57f596257a7df9f683afa008038e1b87e15f281c045e04543b4d417252b002835d102427d371de191)
(br 90
(br 117
(k 7 11 0x15ef0033e153b0bc59e018047ec539fbebbff82a0ec543fe5f60b8c7940bc89c41cc918a290a1d03e3244e2004842e47a8bc45417e33ff07f215c5129c6dc016282ebb25489c75e04c50de4437c97d)
(br 145
(k 6 8 0x8457c51f09169b53647ebc253881c1a77804636a239fc023bdfc943100bbd03223e56102628e110fa232207e049511251d)
(k 7 10 0x1eca2b0f922061a57dc0332c38560681c8887c56480722ce9a0562b6a0427efc2ffe15995f46514e3e56488bfa176b038109ee2a0ae99fe4d700f85ffc651587c070381bf03e03da959223fb903a78a06ce02094e2070681b6a560681885c54880bf1a047f4947c0fb855028a0541f6513b5ae4895e33e828a5b045e06440663d17e31aa2f023fa95251d37)))
(k 7 10 0x8105ea56851f0bd43fd7708ba1984d0a120493faee17ff1fb0712b5d304278d541c9925f685b503f432ca2b193c60084e0440d68022f721178cad0bc09884d390e0700a8fd8cc384657aec88151fb2bd622f3ed4080da891672457481011f69)))))
(br 192
(br 108
(br 166
(k 8 13 0xb8d9480c243e20882d71b1d03d43f201f04cc090fc59aa2fb09d16d72b0ff246b88b7882d71b1d990b60d8e938660edfd921b1dc101df08bee1c428fedfc6c775cdc1d01c3a1da179c0eeb8fc95822df2e2143d48514b7f92e4e42b881ea2a4a41ea3f28341007d8da0bf886f67006428a53e41ea5f23f9052121f636fe31d52523f2ea59982fbd70014f91100c3f903d43eccc6dfc0b8d9bc19ac87e2e7f20be99de63114b1d0d)
(k 8 12 0xdc0a192550d8371024460103fe31e384b88a2ba5e0059c6e0744d745d1c43bda0748433388ba3a036b02174cc5d4191812e3d6174cc420ddc52e02760fc8437711c43abbdf220ae3e661980815ae8f908330cc047c1ff009926612e38a37814848834f11d8e99ae81f0ef9e1c1d2b1746c549fe49083e64807060f8ed921e603c604841b158ec37c9331d050362b1d0dc7c35db47e41f830d23cb))
(br 84
(br 166
(k 8 13 0x41e503db83d4078a58e83d1f102a3f9b70f8ad80f094105b58cfcb5c1a723181bce10e4800898fe9ea5808d3ee1c03aa0ff8045ca9211b1dd307c132587c343f0dc25040680d0f2e8dbf81e60868ba3762304fcba3d4b1d3308b41090f96c58b5c3f4b2b07b247f0bea95e764a584f93f2e83ec4342ec29af6a363a222c4cc971f82fb3f0d2f0666e3f09027621e0bee1c85373052e0d8b27a26960bec12370db11d65)
(br 159
(k 7 10 0xa232040401118fc81fd81002e58107f23fe01d3d516c12e50f89a6029ef6e0e89ee1e0ff8560fe703c0aa9c9005d51d1bd312eb61f0050f13f91aa1e31e20788ff5342beaca8ec09081581f68f103ee54fcec342a904fc552b0f07e0f212e8481443436fe1fa5ca83607d9d8ba971f906b3f905c9d51d33)
(k 7 11 0xa92102e4876d50049a1fa1f8011763b884974bc1988c5f30fc83b02427e037e73b330b203032e00866760ec08590104a7b80e9b908b23761953d0d51d372d5de12e20e8573308da801d3739d87ae7ef22c5933002b2c71d815d9109781210009de98bd0087dc0ea859393381eca9ef6e0cb921e090aa56851f33c5)))
(br 116
(k 6 11 0xc9bc380cc380dea8cc287a6e3a3e206614348706996588c87a081b8fec434090643d06846587824d50480a0fcb1dd1)
(br 92
(k 7 11 0x178479607e14640c389ba14194109024670669f23e06174bc17d9b97644b76999267963ba2004cbb70c9f86708d89583212b60652c0532c8c0645d2dc4bd4113674471d73943e2b7761f81f99e5833373b16e6a1bb8c097d87499cbb6a7e724887667710766632276201b0c910963f333191341a1)
(k 7 10 0x1e320744b80adc886f50ad8cf68881e8ccad54820fec906d512c823265896411933408e81f2b0cf66840f0335d65c28f8c921388499665e98cb81174ce3c47124574b26990e3fb33cbd51dd18b)))))
(br 196
(br 122
(br 108
(k 7 12 0x12b4a7aa048ec90ba5e174945e5e21e2176444a355a4666414a153e41c838a53c345d388a2a1348fe1a4a34804e70353d4ec64dc230dc4f017111cae15808290f36ca8aee28ce00f2871679b394242ecdc2802c93719cc1378745)
(br 84
(k 6 9 0x5d1748b4e2a8d5551307f5c20e0652e9cac15a3f23d194b16a27aa3a0964a1ce2ae896d519850e15dd5d9)
(k 8 12 0x5f87f84ba75f8b26b17837bf53e28c618d778495ffc050246e8a7794f8a7798c95778cfdc1bb646cb7ed3df885d58b810c513348c51334c0c586289a15544f88fdeb5a6fc2ee1c0c2f52b20614353c37e957441c4e55614031ba176417b93d0b5ad20aeb5b22e99e162cd913e4dcd2174948a19850dcd0619ba586fa2d92bda6fc132bda4d5d98b1769f24f0d0bfd16fd3453e4990fcc5ee8a374ba7a1)))
(br 178
(k 8 12 0x22b2714ef4a91c2e4a326a6441b9281532784de447466e281d276692865cd04b6a12867bc6482e593e98787b3903f2c154249c1705c44658649cf62a972a07f8650f32c2e53e48493845097bd3032563287992396584e681b8bc881f70ab18362e32205944a1bcb1d3b03affe65a9c65a5df87f8090f50191765e98121707e1f972a9605c640fcb1d270240369a552c1b354e4061fe58ebd8cbaf2d4ac19030520f1903f2c746309cd2f)
(br 206
(br 112
(k 5 7 0x12a091ed74941fa5c047b5d910d36a03c6c0fb125938453b7b19)
(k 8 13 0xba0652c97cd2b004193dcc91407a89896f66f42009065d25142ba0191351747620852f6026585d0ca7ab2ceca1065ec0422aa802f79a3f211dc45d229d84f7b01c8a4e3de6822470b964197b4b0195114453b2844e1549e1ea4b7b01d317522cb00514d424659ab8d0229d2dc6814f06e4a5fa2c0c1b97b8644e84104243d40fcdf8cb559503f2263296659a9386e0904eaa5600b9619b56500b961903cd0f))
(br 136
(k 8 12 0x493801097b01e09e9cf6129e01cbc270f03f7a7d113802f612972a0acbc34b287815dfaa89ef6139a09cac13e28942768e5b29226886e3fe7cb02f22252b3b32c278bb64ac065e38c834a87fa053d9a27cac4cb552715c762f0ae29cb5d00d1465938a405ec24341541a5612245954b2a849380e0311425ecd42c6d4610b2baae013b9112aa23b0484e2f28ae928f603ec349606d89386d2c8f98ec4ba7d1cb1d)
(br 227
(k 8 11 0x19619688e8450c8684825cb388ce4f4519ad266a099a2c8827e2d34f0d190f03ba2a1094839a4c916fccd0eb283e643d09a62af5964339a2143d4bf04b19a76e15a15653c34bc01114176c8bb961a761743c4192ecc8060e0d83f4b23245c0632cb2e8697932370fe7e290d3346a0bab425030d7104afeaad65ae8017f55680d14240ed06bb961f9751401b1bbd96196fe7e0206dfc96413b191d7b)
(k 6 9 0x450e8082886e58994f31a28d227868c8785abd87a9427b4b052f63a1c4321e22ccc91734711ed9aff62c8f983f0f50258ccbb72ca78f67f1643f634f190d2f))))))
(br 188
(br 166
(k 8 13 0x138230ab181d7b694f50d22a09ef9ee30db9e71e8a7af01c9e8409c7c065f2254b69e271504fb5486f7986c61053c4f2b72077b4018a80186f1dca784fb22dc8849f4c3c57ad89717950a9c91506d44f284e3a3f26f2e7257dc1722427151f9017a709c7457240bd49ecada8e23582b8ea91fd0547fc0e9f83ce7a9b922406d4dc9ef783f4bad8f608ac31f9ad271d1863e11ad8f602a967fad271d7f32844e3d8f815235b671c445a9096301)
(br 161
(k 7 9 0xc7c2b018785b0f284f63f06078ec7b830628a0790ca9b8313503ba2a1076e4421e1a95e3908665443098f1c31978918f4fc47d745d03cc0f371c701e6ba03b7017270f2100c8e0f544c431634509)
(br 165
(k 7 11 0xf4461b9deba7798e23b52e8e81771108628a12a2114462a313502f8e45118449b8b909d83e026be54212243f22a1587e0367144dd7dc139b84e4218855752f2b6a0e9c41d22463521071243c2a20f9ef783d97226e44207987e454ec0ebd9642a57d44d125f7b90951754c48af5b05f1e1371d5f72103fab20195e0e8fed6d49884aa58d424a71f15f4e975b04f1e2951d158101)
(k 6 9 0x2c82a020e4257a0fd4e135e318ec77242e4743e6e0fae863892e79c242258cbe42fbc0dc83f2631ee041f4f15017145))))
(br 184
(br 116
(k 7 11 0x32211142101090948200d068420dc8b2cbd1508d50cdc8849d2c3c19c329eeb04f2eb9cb0f215965e07e6415f90024f2e1e0049cecfe42f90329ea12f065960c9d826e74c34cb19703aa12d637e658c48197d52c4d34b19271d)
(br 204
(k 8 12 0x1f01296350947412a7baac963fa269a78ab2593cafc1cb2ec956c0569d2c69350e23492d38f8d21f4f0240187821a709d304b7231095962a6a0d7141b4dceca235251fd10c415004872c1b9d8d5a64ab77e13cb772310121d16d426b7231c1074094f2dcb81d388fe835cb2ff1544396fc8375b4ead6c9e4a3e1a084240a885a6129610424d4970d0c497004872c096992ad996250842515bf32ca227ab4c97547412ad8255b4f716efce103996251dd51f27)
(br 212
(k 8 11 0x2d97ed11f0210905d963f7e02e4b7e195b2787f80bc56c84acbf1ded18b6ab9197ae65b14470b92df8fd089ea13b4128b8134f83a12f904a9e6282e4a1fe5d9c44f6b92d08f83a0ff07f095b00c71094fe302e0f325a1b90d024b6316d44b55bf0134f171932c00b24556419012328204928bdc98a628d4255bbf09485c5d502a4b128b8c8f8cb3f904a3ee03f2e240492a8a7b8cb4f51457dc25891969ea28b3d7dc2502e1f97127f22f9d50170f89192127)
(k 8 10 0x74ec8520875641d5d074240300682121580e2881c28fa78457284852851f5b03fe6583fe322e04812cb9732c7d443fc0e8ccf8974f90249f29ee178cb6939420bdfe41527578eb0ff0049c2431a15b0510f30aad817250edd6b61fe0e6bce24186e2e4b421445ee3ee065962e1fe1d8021fdcb15271f05e1284ad8cb2f288e851090943228e58edc8095b0e8d4c475928350f34fa0f2c59628515d25d107b6a51271fe3a7))))
(br 176
(k 7 10 0x710e8fe862064bc0d040ebf8c44538818e21d9751284975b0243a1a9885e2d875465f8e9c45032451fd0d106025f20658c450cf18191fdb259c191fd59b9d316c5b0e8c69c352e462033ea0e8d4e32f02115c419678c6e25ead8080a4527c646286b89d88a2f57e52e3269b89788a41b89a802452e464cb38c080a38a298e3b19e31d7b)
(br 204
(k 7 11 0x4929c43d007960a7114e1259451f32c22b3845855d1b8f8210292805255d1060b963a18b1c252118d142544711e8140f8ba44078be58c24a4238a29d81205024c55d2ca29a8b911d44a73da2b88273dca8f79a2785ce21a3d9a8630aafd9647f14350345c5fb075ef5c1a875eea49fb7583af62a0eacc8865cd009b929175780bc78eb98c3fba91dcb01)
(k 6 10 0x16c6386442b63f60496c04af98f9382284a5809658854b19271f017b8ca5938e80a450bfabe64f195be3064658649c759425848192284ad8d4cb0c82ea88ec959619e31d7b))))))))
(br 120
(br 160
(br 122
(k 6 9 0x11adc6e869ecd4812684407cf88b2a6a8e15d2a814d0540d95110e32a6b2205b15812053e1b6e6983fcd9035c654d40f32045444ec7b04dd46a2adecab115beb)
(br 108
(k 7 12 0x3f5d9041c7ad14716f164716f9d0324e4138808489a0fc3441791056db4325e034f209c1c553d8a20ad84a89f0d4a9e57fccc9c64ec0a58ff27389dca876da255c497d62543cc95271132cd50f31aaf3b23c93812e3c63686795cb04dab1e7656facd5208b3b20fd4b1fe4e713bdd35)
(br 115
(k 6 8 0x3534bc6d1ba1b2a6a08c3c5e37434d72c4513a466fa2878865e20dc412c35c5b2661135eb)
(k 8 13 0x2d8d44633c6ade23cb4895e092fc367e06c04ac1b30efcdc8b34b0fbcec35118d9139ac882ddb8cefc696cc5994d91b939d8a825038b2ce1e048676f2c87d28115b179ba03ef9ac885e08ad8e24d19844d7ac1bb88b7013f0049d20404bc50e1bf7878370506f8e02e1a4e027e1b33e813bdb6c4821b4645935270fdd0ae38808396cd93886a778dd2c9c3c54009788352737004270fd070dc24b60d46c0daddb33e33b6a06c48234c9fdd3527cdd6db7270da53b13))))
(br 176
(k 8 12 0x204f64fefe586419198015d082fb279e2e89d3145af09ddf452041f86a88f6819d3e98b88485c832079e5c91e5879b21b32c3207ead6c73c3d8c8a7199f034f66682189448211af04f869edf46427c3714c5c4ec1b03362230076e8200d0c32e21a1c4c69c7d33036820db8bd97841c8b2f656e65c09c411c8b2c6e8cd346445716f932c7bd95ba0418917adc50441988e2dd40e29061778c3cc334d40c896e2d5777c8183cb510647b16e9e440104e58067b2f1b35)
(br 166
(br 192
(br 177
(k 7 11 0x670dc7f45b9ba084e410171fd2719c6d1fd710266e83ba1a498e207aaff8e227dd1c62c1dec1f8dde43713e1a276207d41b6e82ca4f83ec73a7e6495173f90dce348cc8a8f6650f31be0a9b938821b6e0ce1adf236a080b9b93807997b157101f61a37c6e4e07f2fe27e62e6edfc365403939627f0d9f1b33)
(k 7 13 0x2806118066a7e078460e5efbe07e030ddd01a062200c3d96340cc021a7e0300c7c115b00119e09f80c3d8c1f0fd6c1fde09c7c120447c8c1de3fe01f7f9e641b17dd1321e6223335911758e21c079eaf050661e460d8061a09c3c437ba31c3c436666b96036418d65848e2410d8071736938e21b06eec823693f1868e21b7b037272084b285b4d0d86309271131))
(br 196
(k 8 11 0x187c208187c041f018c646b72f00f363953502738ad654ef1f0105ad3835c41f279535910bc1b1be0f1270dca9ae58271f0681b2686a784e710f672cb134e39a3f200113df390d9f0271f9b91c5ec412e4b11f9710b94f91f907c94a7f24e1a06e1a3cbdb889c7db47b0a5170d02f73be05d9679573707f3be2b85e942b9bdc9221bdc8aaff9382e150fe1b4a098fc7f37b901c3f0d7b1b079372706f6a1fa71fc17270fc868fea1701ce439797b71953b)
(br 188
(k 6 8 0x186d23037255711c88f86d2308c1f6d2be5644136ad6c57ad87db4c4040798f96c3187986c1f04e2fba15919535)
(k 7 13 0x27c3b79096b19f350f8dfcf2c4fe5b3506a2f93f30d41d9b8fc9dfc415b17041312f162413102e96b1cb351040b9b8fec4ee7c01978c42706e4b62413b6d0bb0fc9c82625e00dfc7f9f3506c4f8fe8949c13413be30d06a1fcb0b6e3353106afe5b3b0761a3f9a8fe5b17e7e60ec4d2ce500bf9aeecfd381e1788276f22c4ec1043d53c6ea08024e96b19f0d65))))
(br 158
(k 7 10 0x1961e1f369183291894343884f9e36e938131c4dc7fbb621ada4e827c13509eb1c10d1a44e0d0969c7e04ec1e9a813c45cae0e6a529020276e21386e3e0f02409cf935907a83cf0266e1f2341c7b0971317d)
(br 184
(k 7 11 0x15c2e0f87a6d0d1fd3701c1737093b1b46d1f006c1f7c561bd6060d4864e1a90c031b0d7d2f0d40edb5f436ae9a86a1f09401150981271e42184ce87c6b4e06c430d9b4bc58b69d8da6bba0bd3c2f1db6876863504103091be304ada1f8246c6d35810d31)
(k 8 13 0x15c2e6f2a12a9e433b91037b901878f6128a01a36f606c861fa78681978573744803e6e09952f74715cec03025efad146307d1c6f89bbb2a7613777acbc372e9be5e0aa0c9a5d03f3d6020e0b8037215092547e44d43301a867603ffba4e41bd8815d0fc8175ddd2c60c3410c34dd060b95e240b82eae1aba666a1061a41c0907ba6a6234c34860fe7e030d1b0361ad30b18d83268570d5ddd0240f15d33352f7d))))))
(br 186
(br 102
(br 172
(br 161
(k 6 11 0x15e05f9431070910c18a284886118626e085543671dbae9588a133fefe2147c862284dd8123702604361b83fe215d2b91)
(br 165
(k 7 12 0x48013f218171ff0091424a9106470b83f39ce8a6c935023fe4081f981151148e23b7e043c42b1b012f53500e0101c3fe0d89a2a025ea5646088175d6fb116a42fb4317479011bd535b23c9f41c83e6aa8a807c91553c37b8130f1470704c4555e5398daf)
(k 8 12 0x2f47387887f4a20200a28870380e0286008480700a18267c0861d0c258a84489672bbd08a2890e2af29a6e97a0722a26ecdf1a228480391b862e3fa21a88bf1f2fed4456184fdc307c1235545406bf242edeced0d41eaf7561e20ac0d43372ec2422946a4cd432bcf62a02aa055cd055ece404ed2f4150141bdb3ec8010fb0ac0805dd37c042be110e63b7c04e409c133d48bf1f3365ccd554321caf01154d8f)))
(k 8 12 0x32c4a15e5e46a072c2b69a0496de9c08f2d22faf604914b2078249420849f403ccdc5cee444457a28bc22d7831453511c8804e79066b263d918afa73d90e5b780fb90854ec48a880400838a4ec7c076352b67354e51f8a6ac27b44414a1357da049575a154dc7ec5e9584114d584f6ee809130265c42a289ee763f021a3847e292f083c23f27ca4ec01083dd67089a8957a5655b840e373643bab291f0ab11554bd4d48252928ab3b00f393ab6f29097b8f))
(br 108
(br 182
(k 8 13 0x176a39402162ac78695a910cef27f122fe365512312012ca58689f5e869788a0dc185e648b3a6835b1d9e44041c0c1e42ed46712954961a19c369a07eab42f39101072b017b24d196830f332c02830f126881e1229830e17aa3e49822ea9542a818dc885845d50221aab1bc8baa1e64d093510d159765697aa2aac7867d12ad1682528ecad67790ac8d49a2ea87f0d1581faad6391c228aaa004c40681c886611451b7109)
(br 134
(k 7 12 0x84fa0181dbcbc09523a69d105f4844ea280d2f18edf8923a29988ade0058e5e317d710900d9244928710101c884a12f787f7107fbb6791030d0bfd103f53dc44a12817019103070a522176ec0b81bf8830391250c55a20c8e17550442f5273a948e0380c5f8cffc48a78fa07e8baa87a8170d278013ff2eab45d17552f571090b)
(br 94
(k 7 10 0x2f43cdf4bc9108f2a667d0901fa0fb056f20fd3fbe978474507d8442b978c5f425c44481e73e1a0372c3ff288821e63f8061fb2af25e2748464835fcc90687e9d90a48ab4719d151c44b2a8a131e6499252850d579468788454d67711fc8a4a00c569a1c64592ce1492376ca468ac943ec42a8b24671c5e4015d2b21c5fb89583822b259dc42b2509150b)
(k 6 9 0xbc26978e30fd23a44263c0baf2665e3f926189178c3f40d69c884b88488fa681fa9103f5229a16051458f0903f49107e922060e11ebfc5e245090b71154f))))
(br 96
(br 172
(br 118
(k 7 10 0x11448e892f4870f17d2f155720881823839c834c43e8feb046feea897b888e9f01ebc22848550fd5683b887f7b9203dfc45ad250075d9fa78371f00c1f84389fb6434af1bdcce65bb8791)
(k 7 12 0x1bfb88940901c892203c4e4ca25793d03d50264896dc0ff244a914fd245341fe48064b6e0195a22bf84b88aa782281c887a1ea07e0391129ac0822d7c882287894644d5344881a4a07b23742471a69827f8303717500489032bd14228488a06e200f84ad3d225141122606fe1e4a049c4d9254febf24396d42fce7641ebc4798af4595070307e034f099155))
(k 7 11 0x668550d848110f50fd30447c55088aacafa218006fe3ba5e86faa71143e8498c08767d013222a813128a6a22e206abc2142f710d750314e0e5387862178186a1821cb2bc6b2211cc4ad4571096f))
(br 172
(k 7 13 0x1b23287cc948a68a7c912db812e22a10f9257c89ba2ec892c0871ee92dbb64f4389582476ea9c60f128a68373540e46047c01c48a215012cec9a833868184aca362c82885d74024d0fb0ba4d1f151525eae12cbff8fd82f3a70247f2bbf0f256031fb17e5603244bf71093f7e307a870315e02870670739912bcd1640257e484603d7c882b1fbca8120315717d55)
(k 7 12 0x33554b155f440ba815bec58910ffa7551f00e0f069581a06179c68a3ec59160186a081a99846445e31045169c25c400c262db21c40c3409b4c6a561c4d4269dbc19a12aa1132ca8ea1a01a9a22f5437ab0f3750973f706ea21f21e68b551f0d90d33224ed0911358f)))))
(br 192
(br 108
(br 166
(br 134
(k 7 10 0x148e83a4e0a65405874be48f30bec7654fcc27428a43f31d9f0d0521235704741a82215de030d039aa9f093545f63bae1480c069f8a4cb0344e766e121fd9be990ecdc9c991be0803e970823cb1d9b9963b2fb0d1d7f)
(br 176
(k 5 11 0x118740cc343afe792093e1dd707e11208490e3baa1e66b834d71fd08a68ce4171)
(br 155
(k 5 9 0x3a2f9005b5778a921cb5ff270846b8e8287997a1c8e8bd008fc8a845340108815b93171)
(k 8 14 0x7436bcb541dd70f31823ae20f982411d3f703a82028fe994ff437c548d2211e585d8dc5474ec7e4111fcb66a2da683cb683b677f4f9710675ff7f0118ed7fdb52a2f97f4f903d56c188ee553e779a83f93b2f94b2701d3f33fa58e22f93f8463b6d4f912e4e850ebfbeb8682f3d700fae0e81c9cfdc13a599cca7fa0ed9c4b6b9fc44d7650d133ae0740e5b273f719cca7fa1386ace1135d94379c25869e479d503b39797109f2b645a5c0fd3f4b08c76f24e4282a111d0edc46523d71f92b))))
(br 158
(k 7 9 0xa65ce20293076560e1497431930ac29c9210ec1c9447fc0262e2120c64c2921056b2ba708dc5d098391662e23e00f3c1fde764aa527281c070a02b02e70103407c9159885d008f8025d0947294ba2547f4d59f013b710b)
(k 8 15 0x746c470246c498ff8dd1206f8d3506627391a3fe332683fdd5369fe0e44d4370fd261246824bc159a85609550770e1f8a724672b5b0272b5b174c93394849d2291d1bcb01f6aa0821d3f2e878b7c6e09c765d6c1bc18567e97350243f2e8743c41ddf1b912104d9108c0b966a3c81e61ea970cbd50f3268ead85e6e876440935c772c6dbcc90e32238e48a81cb8e4ca81d5ee483a15915b0031731012e21dc90744d71911b0b)))
(br 102
(br 172
(k 7 12 0x4f10fb27d7b2a03b4d009c8f28d95089311ddda1c022b5e5b84fb009da68eac11b00e769fa0022af3da3b920013b2b23079396087d84d1fd0881ea1e32a4fd8bcc8700725e456bc1b908c10fb30654369a0d83b4fb00c08a8ec89920fdc3f22b6e0fc8021e3a7bdbfce6fbbf24116f4d19)
(br 166
(k 7 11 0x1e0f31bd340ee49bfb42c774227e0fc3c582768de3b2cb4ec59c37f687f62229a0b3ba6a5a9ac7e1e21f8fe812836e1a25c223a0bcfa52e860fc2427ce0a5c1ea861a03e27677c89d213046772fcfa60fe8340105c594b1fd0d59c7e774310c79c3f1f9112b0420143e983a22004342c4fc86763f3ba1e0fedc4b0fce4cfa6048fc246a4847e427cac4fc377409254311f91d11c927)
(k 7 12 0x11c8843d9375340511879e5868ed9501dc9951bc3cc36218fc0757dc3ce5fb644591b81f5549f848173b0ef74bce76483e4360ff242243d647e41f20e8dee83607f5ba7fa01774d4970fc765566072c5283a7f2a1f87c43a049923b2b97d3174862887c86f74374fe43125f9e3c4d41b8e86a51979581912721)))
(br 90
(br 172
(k 7 12 0xb72343c4f41fb86e542ae26c8aa560dc541ba5b54f477244d074af559500e80c0f0b24076c958232b55150caaad9408651647754aa1e27a158e206372260a2c068480e34372f4ac03356f4bb0a3e103c23e2147d3f4030dd904d0e8565c5)
(k 7 13 0xcb0f31dd56bc5891658e8d71d0cec5b47a4884605cb350d194652f00775604d4ab162147c6d03d026a3a4e07955972c01c0c2e83954ac3b160dc243d1d2732c8908009d84874018381a12088761a3a6a0749c3684896751d0d310124e01876121a5ee210a3f160ac242c95a147c9c2e8c467591f0d024130f65c5))
(br 172
(k 8 11 0xc932407b895f92ab2a0ff24394ff26c454d94f81e22be467d54c901e35f23aa7a254f40783655c4388695e718791433241e194073e079bcbe75c1fd27cfe40bb58789629f3f8adb80f132ea9926f2f903cde00ccb621b3e9a068013f054ec3c008c4ff24dee232194093f73f00e85312141fd1c53ede7e760980f0a8e720fc045783a38bd1f2bc1cef84018ff7a3e10cecaf4707871fccf3fd886521ca9f981f295711fc401b8bf8037100f66c403d79f0dc5)
(br 116
(k 6 11 0x488d83fb391878365e0fedc0d09c501ea5cdbf396236589921b7904c1deea0c27b73f42869796e0d1e467ea87e299fb11b0427f92121088c036b04fba01eada9f41b73b0f19)
(br 92
(k 7 10 0x1b02479033507f091b0872a06f75b4d4c41b219786d03122710300ce5d4d938a1b787618a1437431f122ba935b9c427142086d0c07978bbd0a0b12f17f1b209b8481b10437ba11b11825e1b432c4fee6b82362416d01e762017f093f304ce410d61e2c10fe6a596720ee8d76720e98d77f7110319)
(k 7 9 0x354ab226b85fb2dec503c4ce1c9075c6408644d41fc5810321eaf0e9870707a1843a1ec8bd8706786147c03d421c93f390643c123ba1ea421e4370f5dd191b09270871f07e36132202100988d848d5030f1911)))))))
(br 108
(br 204
(br 172
(k 8 11 0x6b066713b0fd012e28e2e48e0171911124a224028ad613402ce4b1fec45008f8839900b3eac89a847c9024764a174124a068060e09710ec88d8574d2ca249f3beec520213445090087e81222a6806b4371c4fe24c4010fc013f589112e20a4067c3f4ec010023e0929174de87851aa791f19c7212e28f8a4a8548e1c800cf9d94e4894450e405762e8dc942fb0989a01391d915b)
(k 8 12 0x6440487db51400ac81503ab69a032237c2ab6771e0746c04f2ad54b0929452331fc50760e80c8891658ecb80ac8808413f91043ccbf27bafe827c939fc8465427153b8f5b211963665ad83649ad9aa8d3ce29973a121c714cb5b01066da488d807e84b8e28cb03a1e71f9e17f571f3eb676de11cdd068965883d5153120141889aa5b9791114459100122bc84cbe284745188664d4183e0fb6b440645c4c51164416d9e4c5b05cb6f35))
(br 198
(br 176
(k 6 8 0x196679973a1201396366a0eaf45b512f43a335703cd0402e58d9797a49a3c67de49a959e3519848411901e756b61b1d3b)
(k 8 12 0xcb5b2108a76321782ce285ee28e6c912017191659a8609e7541f06922f2e21e53e41f9d51e4790d4f273b19330020f874ed140e83e9e76229be026b22056454d3248b220232220080a5e339a82b109648a02448042bdf658930095b9fbcd6440045fdeb61c754ef5b1d127de31ca58c251c0aee81a0e40a4eb622375e5960be72a2f9bcad8f29f2bfe15ec8123cc4b89a80eaffeb81a44bc96c3cc0e83e61c1d4516cd5792b27193b8f))
(br 172
(br 177
(k 6 9 0x390b8bc5c52e1581f61a0704aa82912aa80e404a7253401d95b31c639343f41c4d1345c1f7d901c50be46f710c506a787c8564883b0ed29ea6f4d19)
(k 7 10 0x32510679c032f40628b2406d43f01f7c4822356481555710566e805a53464649bee4070640f3c15818560e9a378ac0714c41ca681db5097bd6c0263401ef5509a46178b8a78a8b97116c2f12ec353d34640167b6400a887888d514d3591012e204aa96c47a475409553bf64d4851490e0ba66a2e277808f8027115838397109c547))
(k 8 13 0x3cc2641c1b0909c7f1b1d04e710d9c869d998c8333b051b5231455c0101aaa5b2f474d14405f1c025600a0d46d43fef0b219dd0dd12590caff9d83ba571a39ac780e8dc88011ac8827848dd351fc3cc355427aa89c079ef81e7bb56b6771e221ab14350d9798a4e86dc4c4119784d191348cd644489b31eb6488d94a3880e2837c054a9eefea37c04e40a2596400b39be43657df0f3193b6f))))
(br 102
(br 204
(br 160
(k 8 11 0x10be5bc162605908de010590c2709970850e57808f8210f0f9bf2c379da42a20a81fac8987d34bf25c953f2193908088e011be021f4d34cde4d21004542e441303cc7c0f3368b10eda8adf82c89b681f5b5098a9397ede03cf7d2e151103ecde55b04d90d07efe7c4f85c04542c1501e69511ed0be60ba5afe82b21a58a8e73f907dcff754510974c37fa593e454232a4e6485c17d501e3b6a0b9f8173751bf213b)
(br 172
(k 8 13 0xa8033e2285f8ada8082e423a1083f1501af17b0e0f8844f85d3ccaf511501472f4075f722421a8854369b766f3100e12024c6ec9421d8856108492982510c4269a1357ebfa1733ea4d1fd1294e1e32a4263ae4134707e12372130426022a3a14a0f1a5d00825952357f4843910f05340497479014fd6c8ad784cf39f89a8a4c99e99311445d742ce782e9a44a0d4584792c9cece3c91299672a51a59390f117f4f2a20acbd43a363c9bfa0d9bd53eeb5b21715013591)
(k 7 11 0xfcb73fd3b310bb4f53503fabf6d470da3fa764a0042b079adf81f9d80454128fcb74d49c1d03c9e5f2c0b86e095102e9ee2c90e2b179521c562a020031e23f9d54686247008761f1795352715f82ab1561d7f50fce49c0103a022a2283b2f2a0ffa242e310de32a83930ac04d7b4464425c747635910d40f302a4fa4932bc56df01b500474b38374e6a4297cb6f)))
(br 188
(k 6 10 0x48846c14b823917b44e03221bbda00b9dba1527134b9dc7956270140f30f489f899246a2856138eb58272b1da8dad45310119)
(k 7 12 0x65876d31907fb9603f39602106ac310f92f01f22b07a19d8cdb8351641517c8c9d91c4c3b0ecac132e002576aef238195ff17c9aa36766483cd51bcb21182670fc86c8428908366b220d42faa7937c843b7152dd445bb7b90eacef763c0fe904ae020acc4bc1fab9d81f9897843413be301226076324f2e2dc4a9a8649cef763c23d9f6465a8996ce41e36f0d)))
(k 8 12 0x33a64e22c7c3549c7c840f8241a8e1287e8a4e09c840922c7c0644d6041c51c7c43048b121c09a8d521c08f9380f1965012762f00d621b0fd0cc41f03e8e1447f8cca778a1d86b011784d893bdd085312f27c792790c9c8277c6321b6e22cd400cbc030f35c361317a62186a12244d4912f030d6f03b00cd43b1f4514a12009a8263f22e2488568681878691a644fc46b011f1911))))))))
(br 164
(br 174
(br 116
(br 112
(br 78
(br 110
(k 7 11 0x16605c7f203021e63313cc5e3062b60cad4705eae54b27988e5c9e9788b8a60bbf35fb03240858cce3409e8b8163d19a387eecd0bc49e0d3d41389a14298714c6b03ad2f70075a00aec0043c52c4ca4058759)
(k 7 10 0x520c061441808516b05870013d37c283d0113003c20ff9460a063587c38c885438b88306429524314d8eb40f01c38c90a01d6801058759d51820259d3966010b24e964d1320cd60063c35b0c0415642f30cd602268cd0676321791ea26b9866b1501b3872fb0321e2ec3e252460669fe6f0f894a98a60f0591903e62f1954bad3f04c0fde1d38b24785290109))
(k 8 12 0x7f612eb44b16c3e0827fc2eb8b40cc3a58f88210c8170c1fed2cdfa521203f2eb404e4a1c35e187daa090e1c8c25602c3ea866649bdf41188770afd808b96425ca93486072cc911992a613a26b92c3fb07e970f96103621da5898cbd718796970e5f62152c2401b94c30e35cac618785d507f7621fe8f503ae2072c76157770f0a966e02ab41f9fde487d029fd93e17892cec4c3c210657ec5fb4f5014fec8559872d27))
(br 172
(br 108
(k 7 11 0x1922a85a52df6192534614b24240453d6844f58c09069f2c4527fea2c9b5a9192520a4044612285929615d8da83b290f152b407ddaa895172bcc44c928c1a06d75c14a168c250f03f4b137b5e1)
(k 7 15 0x1ba2df4e11fb5513e419fbbff87fa5f37d12d6303822c4dc09a71344d6bce8d76abe9344d335f504d8f4f71962e5102f77124d7ff12c9a673e02352be64d25b5e5427b91837b1331555a10965ad89b8b734149f8cb048fd92a0489d0aa81e0a9ffd022f43f686d4079987fc02134e1176b02cd2d4f0a90adab390f9629847290109d1))
(br 192
(k 7 11 0x1e8087e831e8ff8c856460f404591b8283fa11591d1814e48f4040cc5e84312b23090041d80998020fc53ec022e00e7845ac507345902ab27f24e663235b3c59330500a33830b91878820ff241e0b9e99edf1620803a113428f884ba1a704e13df8b378409c903cccf050f8319a3f1629ce0c01013429e2c51705c0229e843b0f63593353)
(br 202
(br 117
(k 6 11 0xed2ca45c27c92658c843c40ac85c598f324840407b18de020a7a49f631d6e48290f648ba98c60103c8431830f40f7338c9ea76631723)
(k 8 12 0x8c021fa21404465a076b2b513145926f05c17850a13f3413d81dd8294122cfc4f85cd6715a060978cf4596f6496a98260fc4202230fd14c6f05d4c4202236702ec94b37a313c1993ac8024cac87e89e13c4c9d9c4f0052f52c89939680993ac84d230b24e4227a9c76021fa2c6841f14f132b243276705933272d3f305cd617dd98520fd5903b015991e5887c416545cb22ccc351ca93909b8273f03ff4f1709d644cb52c871ecb1410fd1059c19939046fd258f89b986672dcd0f))
(br 222
(br 72
(k 7 9 0x5a421925d923d0107e6892e96520212066963fe0100464259b82d1858998322590d593825909ba1c7c40ca7f9561f14b19d85043c12ca5ec19c7983d403ab0f8a0841a7a884f01168c34f1f13d0a4051f1478553)
(k 8 11 0x79fbaa87a0f6d54c125d8944ff30a087a782099a98a61214e9e660653fc3761410fa107a421e8c885511e8082d3d05f6274228465962db5530ad209f84f3d2151cc3c9290105d4213c72528e0cca7254c240cd9242191ff03fc98f010654c1902787172384f926e0b461427b33bb128a74f3d94837050c9ecab07aa7a08812110211211f10b219131bcb8cf158f04c8aac85cec192c8420537a333270f4b))
(k 6 9 0x6b03fc0ff332104729230f623c29483d97164cc427e02120086642230426e0b460288c252c9e8b23207f84b02420ecdc37270fecb4210cbd8cb1d908ce3b5941330f))))))
(br 136
(br 102
(br 113
(br 161
(k 5 9 0x5c5d6302e6323079742d614f50841ec88381f834e8762a3e25e613a3e332638f)
(br 188
(k 5 6 0x9f61ff0b33c84850e809621f11353d42fb0ffafd966e32f323)
(k 8 12 0x813f9016fd2157cc4c8049c7c013533c02168b99e0fc80a01811d11a68811733e0c810fc809a85e0b91c3f2810111d066a1e38239cecb2166146a0239c5c8d9c39cee3c739d9088e1605cec2d35051029a9907672c6460bcd7e4273fb09cc3b13b4b1d90b979b384f138e86f98f2309cd4e40f9a78468e118d47e43511c0e0808a96a9b13646769ad899a4f0030600f189f9a00a0e7ef03823a2e9ca02002fe5f1676185072462e82a3c4223cffc3fb43012751)))
(br 127
(k 6 10 0x1b8641e6c7f6118944e12cdcb14d29677300fd0112ca59c0b93cd849621652c596729129682593899726b3fb1ad72259b1d)
(k 7 12 0x4f072c44e4fb1779f8427297305a9e21c025f65d271d0bb608e90e1c270d5cc9b1de1370e4258b4a53c3394a6f843fb4d8ba7213b3a19564df085a9e6a974e474172885a013d238fc281694a783970b3e6b04009c939b213b386b82860b5bdc4f70a585f6722390f03823a7e11804008896400a58b8a62308c59758b809c9e81f116a9872464293c1f51d9c80a38a6016f09)))
(br 84
(br 112
(k 8 12 0xcb0d41f94d2b09a668e2986a0a018108e6a3547c6a11e152ce43c410233d51f11da22f721a69c82399884030205cb3760730ab2027a963fa10e76563189e724b0f07d50e8e0e51c4b7f72045f9ca39fd8634759011517e2fb1f1a93a1a998a67abf61eb2cba4d8a406129ea0f60c8e5ee4a0083d198bea957180afd93d4055fd170040133470244b372103e63b4310e869a0e7547cb1278a815809fd8dd0e4fd78351)
(br 122
(k 6 9 0xd93861413024ba01850122623806147f4e409a14f40330c383c073569cad9c18c4c6b0bc29e83c8e086641f1172b2510caa33c38134e01ec8121ff85286e1bf0040103678551)
(k 8 11 0x1d838e6a635cf424d76c8d7076cb9878730f0e61e2a1cc3c0084eac081e2c849e803e100e7a5e39a981c80a38727a121640c370022e0ee61f2a9603c765607ea7c20041cac0649496670702e9f24b370f73cd21c561741cbc2af093c0bf0b990d4c230089621a9ce4f41f98095848d72584897b20269612aa0020e0b9ba5b987ce80f0925857b20e4ad54259543dcc094335)))
(br 72
(k 8 12 0x1169e55a5c2e890e00a011981fa679d076fd1f10a70a872ec5d049c84ace0fa2e61743d23809c8595d5fd7824093f02a9ee14383925dd80ece1ee657a148539608c24280b390617252b5501f622783cc187bb09e2f70713c072bad2503f51f15f113f0c1f03c5c2968151292c6fd259ce89ae03a1c546b8b41c9403b7eb5ce445d697e0e969e01d3dc21fd81c4fad2b07e5020b605bfc4f169fb89e1f90f587c11d)
(br 90
(k 7 12 0x214e6eebd4c76b990c1c53c08485f83b9807eca53c0ce56bed1e61fb39a7094b03707431036a09e037e00f683b988e1216176bcab76c297e1bf0a8806373b6145f818e3bf854f0122605c24215d1ac0614e4f400252261237164fe1f50e406151c3933c38f83f73308839259989a238a82c4743999fbbff8091b9fbf183f6c112eacd7009398f30fda5d391e2d58b07f612373f7811d)
(br 114
(k 7 12 0x5a3e216a791e2bf03cb40f954b0b40297402760e70817074f5301ea3e2c10905b160b4fcc7c43e74070025b16c101ff160043efd54d43ac1fb403f6a062c7193e151fbbf5501f915ed7182d8b81d902481b5c10b35c8740e080f5871661eabf074f1d)
(br 112
(k 7 11 0x2d8717e2d2c99a0c0115ad08e2a0022b7e239699813d50c8194ba71108e2a0025915bf164b4cdffc7ecad0962d0f508e2b7e3f603815c18705b3a8326405631640456b4fdf8c4e928a601150f53a5fc1a88af33d0069c46cc60c385a55a58962d00e0d684b2d8b08ce503a990e070502abf60e45fb4bad5901a781)
(k 7 10 0x9131f0ac4fd09026121593e15091fb0b04a5607eefe147d5453158198fda0400d9caa58025935c5c1ea59a5ce84d38253d198810789e902660aa041e22c998fca58a6438783d0f507c5820bd39f984ce8669f0293f79fe301e33bda55bb49f58c5c08590a42a890ace429da1f1ad251f2d)))))))
(br 101
(br 176
(k 8 14 0xcc5b23a681d33076532e674a59e07998e63d867029e3ab2960cc040753cb603060cd8c04874cc056419a9800df8e82a38660119e0483ccc7f564010cc151d2c540123853479b11cb33214ca46629e78feb38409ec753c9b5b0120f8f1346607993d4554c0a8e078a6120035ac34f1d174a60533c056d650463066a63182a39287e2e72247602076890153b51cc1c0539d4c35015b0f7)
(br 166
(br 120
(k 7 12 0x32f067c21ed485404018484b410f1047c0f8d79056d6405e0956b655a08664e03ea01274b27d383e2985fd617806542e8fcb1a58f88882784a086600d3822330ce3fca7151f10cc3e2ab0069c03008cc3d052c03ccd054e538f8be94e160d51f500d393956820140f13d4b1f11f07d50e1e8083de91f15b17)
(br 190
(k 7 12 0x39403c600d9df825a0da6c766ed1f15b16c3a074cc13eea6243fe1e22ccf8b61de31fb00b2d0f11a6965b41ed03a9669968b66987a87506cd3c03c0c4f09410b40316825045310424fcf4cd303c590b84a08b207e996a585a0b43d49682fa05bca1eaab025de3e2b61680088c2822c6963a0b2017ff8512e540316407bc17254442d83631f27)
(br 127
(k 7 10 0x94971612ead0407e5ec3b62134c63f37e1058ead6c0100a2e0133cbde54a92649417004fc6e7bc4cb9ccc3300aca0c152f9803563fd173b0122d4127da610c1d58ff407f664cc9f0ec5485064cb0c447e58c9c1500216876649cf6662685b0ea0b1c18318072a968200ad8c3631d11096127b34d04095b02a96411d0c69f634d04ffcd39f2d174f)
(k 7 12 0x7b214764e0447ed3c747787883b860eca47f32735b0bc4616d7cc3e07fcbc6323110a9c8737d0589e3a18c8cc2b78231928e60b49c154f1d0224e3e0022a9e13af981e356b7ce0630f8806c49e2d1d2701c00d88e87dec6118c8c3f015b1f92b))))
(br 186
(br 187
(k 8 12 0xb2428ab041e2dd080a9583c8403ecee840fed48f80a7183c42d6c1e2fce23c851fd6b0541dd48fe9083e1bc4ec7f402f85be46f1a9911703c198fe8f85d1f15b59811ac5b214ba3eb20b8b2662f982e594b05c7c3c4e459670af4b16ad87b8094b0f88b4b02fc61ea458fa7a845083c6ac5d1f15b413d06f13f307a0be323c3fc1fd1ee997981f2db78a08b88f31b7c8a30f828fe9981f58f0547fcd41711ea2e2c998fe8b27a448b61f05630f147)
(k 7 11 0x1885ec607ac85ad12d80f595d3d0762e07a3c7847739d9cea92e978b61e4213a15992100a8fcd0d487fc03aef38895240b9cce9a158ab420f3703c242b0943cb45c0901ff2f5295e96a38582b0760e208fd083c5c0f0fa39741f04a41170f2d0fc4820f5905))
(br 181
(br 206
(k 8 13 0x5d1d05a4f1d04f2a0053d6c5b005fc9e3bce5605a8c8307607880c182d3d6c169381d99939fe8e6009d9fb97e2d4f1d4705a4e4f84f96939d9fb84e7fa11cb201bf075744b09e2cfe5a9e1e03a4f620dc5a4e96138339f00133273b4b01c1e0bc5c24e3b620b4ed6c11e02bea0f316402663a1685a79fb827134029e3a2117e3b1e2e8580e278784e5fa78e99a7c89e0eac842ba13c74270f2d8b8105d5a96c3dd3ec3bc3cdc5c2ddf8dd1c0f59a1)
(br 196
(k 7 10 0xf83e3fa6301fe11fd1be43fac68e07c1d0f8fe9c83dcf4319080fe9b1c1ae8a9a109c76ef5a982e7c26e0f8c68e0ec3863252b09e8202f524e4a1e5a18cf401a10964e7304181014f1d205426aa08f8635d0f59)
(k 7 11 0x9a0f72749a4b20d99740f509b81eb207b83e0f03dc06fc15c1ae81e1f3711c0f7bf01f06ba5084a410f372f30ff04a56264943c1d16c3e1fe8efe1e83e35810823a1f5904a5618e0c3c00f0842c617d4023a1f59811cc3a318f9eae856870743e9e1389d4f410169d17250f2d8b)))
(br 161
(k 8 13 0xf48ea60b364d41f0599e990f03d7d5fc1c67e29e7a0f0172d0f11c0b17092f57080f9d058638113a3f14f3d1f4f78b02e1e5483e6433c5d321e420d4440f99232e59e47530ff0ef270f00b3717a106b420f14d1c058ec1ca60b8483dbecbd43d1d85da10843e66a41d9b81e3f15de10b423a984835115d633318c119a93216561185d11531ce18b9c7e4442e841de134e29534705d23110422f9e0b45c4247a7d8433e5d990f15)
(k 8 13 0x1a8883511a107fc81a902a593901fa90ce44c63f222ba17a2a3f218c44b267424701004a3048045401024d401a3c105d1f53528ea4a9011105f739a06a43fc0907e68c54012e99d09460fa80a39188340afa8cc2a003520b4036a5eb8217aaa44408c5c23224887fc0454ac54da811a93305c54cc80512224715a10b09a720f7259041cbe8bc4f7013983fa217a74164083e9ee029f16176247d00b1802b2278b213a844574110ba9333d))))))
(br 91
(br 176
(br 173
(k 7 10 0x66a6123da8c1e002a6127e73a5183c12fa0cfbd46398780253094b0a7b20259dec2984a0e68ba00e780a53014a71f3eb62e83edae0ba7f3762796a588f02b183703fa9786bee022a1871e7a27b0ec53cbcd1165a094f411d)
(br 208
(k 7 10 0x14e73b31ec2d399f9ce88b20ac5ecd40b4827ee1454c4101810a2011520d9a789e04a0bd8e8174a6dfa12825888212f607b8a6cee613ce4d725012376fd27a08ee689a07b808a60147a899e26f197a88f5139f3c352ff3c04548f00f08021900414098f6307c437bf2fc3fc3581435b)
(k 7 9 0x3b072d83b02876020e1459fce678d4054c0500adf182d3d8771e021dea2365be454054f140f738a23fe2247fc4d4499a982a5f50798cc07f9a902d3338f0109fbf079ad87659a7c66a201e61fd8133011d0547)))
(br 166
(br 127
(k 6 10 0x79a8213c269c095b0964e1fd9056c414f1d0ceb6e61fd962318552c1525a7dd812e765a0bd84c97887f59e31a659e962a0b9289e1993b38d34b0e9ecab5b412d)
(k 8 13 0x219ccaf21ad8418f317d84e5a214040b8a9d9b8e8391fd33904223e0dfa839a0e85a3e4e14c7c4024e47c53ec5d87c4e50e3fe09641a91045e546b0be98eb174487880ad83a0832a2e34c942e19ac92a22c6a6074441ee1682504bc25ca8c7a66985aa755878ad882111d0113eb65d80474e32d0b4f3d0c34f3997eb75e61af40083ae5475a02a645e304fa3a02d67e2a42c1f0e8083b466e28cdc61b1a98c6111739689170109c9))
(br 161
(k 7 12 0x165303a6e762988305cb3383aaf42ae80517018a605ef2d02e461233abc060f82e3a6fc2a20cc12778cdd63ea25d83dc0bf5968581727bc58176333533d00e0beb6621c7da8849186e168e8ec1477d98b40f3198e41731d584a9a381204df88673704bf8ce091f113c377302e7fee17bbb042463bc667f7590cc80a534730c9e627dd85eeeb67172d0f)
(k 7 12 0x168261401048393617a32301d0fdf83a5b060a4183f42fb83dc020ffdfc2e58241722c2b064281f8cb42c0b30a037e0fd048331d0490a09735d0022d8b106590103dc5a16660b45c1f51acf5a79e802615448c0a0e614428f81c14042140e9e5a2042a0a8ffc2a24042d1c1f81c7fd7a01dc3513705c9))))
(br 161
(br 76
(k 7 11 0x91174065a5642906191681a980613cf48ee1850bb0a0c9769c5a563e0180c8b49e9cacd50172c5a5d851d005bd95968de1ccc6a60b3d1926c1ee30d78c2313195ae8381ca9e2e7a3181cac8e460b9bc1ef798d1d4c2b0c4c706215d090165a0304ecd2d32cbbb23949e9caca71dece01cda08482d02c1219739b0b5841703070f)
(k 7 11 0x1886e07bd0913d3f11a837990b02e6e158c9db0818c4684d41639e6cc619887bd45740b9b856309bad856371d06ec21bf78f85daf02c6b360e0a0e80f7630b85a8f0a3186383198f51c254c09038569be70143799610574e23a64dfbc071723b37610240e238337205379b11f60537ef170f))
(br 98
(k 7 11 0x1f3d07e121fc90fc5a1e5383d4961fbacc02e482e1e719e8fd8ea781fe482e1e120ff241e22cfc1e7198cb27f213c3d4b21e2008ec561c77340863e27a0f1707c6bc3f321cec6fcb5a81ea9e3ab62bd6c1d805645cbe804e73b1737a1)
(k 8 11 0x3f307a87c0f9ba147c403a147c43703dc1c9dcc27c283f7a0f83c9cb40fcf4c3f10b4cdf4673bccc7c9c1f27c2d38e72b6483c7a0c4021e21737802612b85000dfda89cfc0083defc07aca90f041c0098414a143ae8f8d7ad80500e48c907cc992020b964f433325f7043c42f709d0c31c185c1c1d83b270427bbeb4c9070841e828b9661d2c7f400829327d0b9d97a0500958760b82878633e8285bb53982e9e03926f15096b614c023f6b34f1925c878fc95a173d27111d)))))))
(br 186
(br 102
(br 91
(br 127
(k 7 10 0xfe3e6cb0c79070dfe8fcd0f88cf2f30788d7b59dcced43026671ffc790c76b38383e2128ba25e50948ecfdb3612061ab41364944cabc329c3e272f68384b1f1042c3563a41c1d8b89584d7dad9672d)
(br 99
(k 5 8 0xbeccef6396acb7bc37fe687c41a9ff6b990cc30380e0997d8285e075daf)
(br 155
(k 5 6 0xe617e862e7e678434a0133e4c24a5308320a01af)
(br 176
(k 7 10 0xbc2c17cf908478f27c6a7e3fe11e3c434a0c6122c98ebf442757cc4c60e5797ae8d103b3c6a239284c98d15d2fe8511c60e434fdf055642f2187be788fe36f8c637c87d774dd8f473501)
(br 183
(k 7 10 0xbe162101c7fc05a7b8694b71087c435dd04c7d41301e36e0b4f2d6101c250384c987357a4816a492a882d9f215862e5e03fa2e4a760a05b2e058501c399725dc23581d1e9e5b9c898b8168f3501)
(br 190
(k 8 13 0x2f02f4fd5f1f50feec1ee10f3c29c1624d62e023098c610264d642ece8bac661311acc203de7c09428bae9785f6792bc3f7e57a157c142fe143c40287bb7c2f0faac9aea410a1e20b121fb58b809c80e931640abe184d6431ff2bc1d26028bd2a6f70247d57eec17c3c7b54e05d84d7565a17cbc17838587b80e05178f882dab13ab238e245cbcdf0b838b2054302885bffacea4510a90c3f890f16b014f)
(k 6 9 0x7bc787642931b226021f8ba010905a164a05401430b314990a3f006bc147317e147eefe151)))))))
(br 161
(br 101
(k 6 11 0x8f3b058b87e8a1491762e17360c3079ba5050e507310c7cb36ba07e88e359b00a3e2e9ef9301409394b45dde1e07cf4071f8958562d0f61)
(k 8 14 0x2e02a487cde0bc8958c6121520f67ef285c26e347bc35085458536563bf4425fcaf01ea0ee1a50781e370ac370b048121f362e1266a099b0b39302914ba5601d749d45091f36313a0b45311749d9326db28a05ef01e5aa1578161453699df109ca2e5a5f8921e23e256c2ea028ba5083d280a1e01cdc1e1b837029087cd8b9262841d27360fabc052b1749d45091f36307fc05a741d7404ce9ca37514531052ef8762f426e85578760f0ec1e1dcffbf81e3b1f12b61c3))
(br 101
(k 8 14 0xd639a841407ed083972072868e4c478d602938703ddbc03b7f9c2e5aba111e7e0f2e94ae707828052b00a560f1723c981e30554fc0fd0717583c20545c1efca025ea6a394f36e8f01fa67ef509e5cb565f055b0f2879686707090f20fdd5af9fa09d20ad879477829842b7780f0c280ac8e0a620e01e940c97c1f9c3b1581c04fc0020ad11f1875d00491009c80e0147023ba039ca5e3e2728e4e51c8a8b24749012b61af)
(br 136
(k 8 14 0x21824609f82e2380848ed791240083a6cc21735b3e69da1fbbf8b4e70ffc886121ef85c8e038256219da433f04dd9a9864301c87ef08015f16760a19fa08c21f30166c9b18537120047ccc29b9926c14288ff847e50114514c5fcab0ace53f726c2b2f30043c7b47c46118cc21e6170ac17357c4079b2c0b9a27aae7ce5351ca562f860148a3e6174128b361741c09453107cc35b39f81c43e5013985)
(br 151
(k 6 10 0x90866e097f0ce48814540102a49580143078134a8e048051f51140afe912b115d9a843778860709390866e09c341)
(br 86
(br 166
(k 7 10 0x121687a84672943c40500a48fe22561b87e4507fe7e248b87e23426b7601c248f5597cfd040705c1e20235a6c74a4b09583fa0f7088226a0bc031200d28b27e21e28b0a1acc2721107b82e411143dc03d0914445588801450f7e33ff022c20083dc1c891ac234a8a5ea0fe82f3f228883dd8c2f115ac016159af)
(k 7 11 0x11e94af3f0aea4013d0ac01c3d5561f1853d5d29c071b8f897c5f33c850f1013d0478f1070ff97c1eac91c077414090a3be1100e61010f1851525fd3b04807df0551c06bc117185d0730a74223f2284df20f12a5477c1ee5988ee9aa281524844ac01e848a6b7611cfc45e503dc020883dcffc07baf804bd41ebc014fc6e02014dd142f08f287fe0f97a8de2d0f507850b))
(k 6 12 0x2287e08d08457f10c04acc10f2f504b6105c161dca2d21824c13f410021e2258b8c256004fa1e28b0a10c0f820047f4920f7bf00a5d4b2141c7d431f1af)))))))
(br 120
(br 86
(br 98
(k 6 12 0x22a4e9c2479d933402ce914cc3e224826ac049f419350f95692221788358f9906b1f662e2485ee0fd4b669e565bfc10c7ce3c3e204926ac4ca745cb2f3da06438f20151e2e59490365)
(br 133
(k 6 10 0x29ca70946205dff1517a8d9056cb4ef25e4384c1ffd4854b27e9249802c995c38112c81898f8bf3380802870fcc5743f398c90e3f4907)
(br 119
(k 5 7 0x18fcba1f97465792f05d1112898f87e120082400a5b044c31ae92887111907)
(k 8 14 0x736c81f03958269c07c7806160380862015d028994e32a4e1c0b047041ee24c252c922609207193f6c85d1107b87f12f3491309303870b2327e49ec819254452c1ee065f42f0885e080311164bcd244dbfc02c923f70eca0145e2c302c7ec5c19499177c07e9f84d0eb34e6601d4e7e08a230ea7190125d176092424c78640a4d80e33175d1100a925d0f71335bb03e56096c81e04818986261092e6559b02492064ec920b17030725))))
(br 101
(br 94
(k 7 12 0x7ab2b0447b2d584f4d1a979837357f0ec3b5e87cb7c0559066dfea7114b014025d06adf492edd80683460199cba4d9b8781fb9b86e0fdd94b09ed19507e65e8d746567e44d30c1fb2a7ef561b86e03492f31f0be2c301eb1f23f30fd17be081baf8e18bdc1c764fdc008b91c3d43f52c2085d172f30f54f071740bd766c5cc62ea4cc4d103808c11fb85e1ea2e590309)
(k 7 14 0x1041f00c240fa204a3e3e241190bc0a17a080a2f1f129c0147c126e078f3004120b02f7371f05174be54028f8befcab0169d27440296aff4e478150402804126e29d24ba0107d1350dc0e1a9fe9ce5410061f93e8480537018f8f88ca58654b1950403a3c8f5ba5ca96e6302e9802a3078b2133a53a48b211478920a162a4e9fc02ce925943cc1f10a7414b950442c4149194f))
(br 116
(k 7 13 0x29c6100687490517a080b87da3de4821ba1d4e0480a922f414b190fecaf0c35e309fddd3817bc81a0a790e479b80c1ca2f170fb5f302cc1014bcc8f0f5954d0765902ca83e41f8246e2e1f6966633cba6e4a5d85d498705d6147a482787ed36ec965e7f5e618ac25ca8561f6f20282f610be3cfc02b0d3a4de89e23d26ac30cea3de43c8184a87ae9261c6e094b4155)
(k 8 14 0x5ec382eddaa87cdc2aa487cac219b848b204815be477103c3e53a492805550ac7ef47b04907172c8182504e412554dc53848aa0523a4b8812a0a96aa6e0ba0aaa01554ad26f407d40a3e431e42e87aa482554dd0404d3b6468b09de30a7c9a90c2eef8c4a50281d82d86553e41f05e880a0b5d1703fbd54dc9403bc812ef44a3e6e3e2248447f3512407da48bb88163525a701712c7c930e3e8d4054905cecbdc07e5374119c3))))
(br 108
(br 166
(k 7 12 0x15652823e03807ede44c52823e1f20883e4a3cb2958092902597241040e3e099332a285d948b8257f2fd1e432dd83fd171994a59563ca2d57c66a86ad34b3fd41ad0e6520130396a5948fe887169484d044b0b4a482ca0b92cf80b704a47f422cb4a594221fe8f23f28b417d0f)
(br 182
(k 7 13 0x22b2c458903fe7189a8e52b2ca5b34b8f05fbe470b11fc647a380b794801091047c0b02a3c7147b188707a09ff87fec1e17903c448581403c61583cbd40f03e3c470102b183fe0ff88f4a44f3c7861890b2241435c482f222443c51c0787540383dc407e08581e0a5a01e5a890b0263c0f0bd4c68e0296260f815289583c5c04c48ab66220486645954483fe91014793)
(br 110
(k 7 11 0x1e07ce87c0fb03c43f22a160f89d0f0fc5c981eca3c81c2c91de5bd0e07c164a56609c405cd92823cda58b24779410f1304c0bb521c0fd016e68e9e0e085bd9249a3848f287648a2474f1f049bf8b884bf412c8493593f505e1222c7f58202c5c944dfe7c0bf940fbe1730565f4058ec4a262793f16c107470f29)
(br 94
(k 7 9 0x3c228483c544703c94a422818ac1c59c45418b324a4244d9281fa79390137696258e516821f260781e7e645be829a30483f2016ee543d2c12e54a41ac961f2b7616346dc098f11409c912c3e3ccbd208be61f60fc8ac583f54115a9623c7ca852bd0fbab7965)
(k 7 12 0x11e2f69a740f0a48212208fc982384a58fe00c58f8999a04fd9f3f523c3f4a455a3d167ea27e87ea0bcb288e1484c3f52218d1ea20fa98d1e029d090f28273898474111dc64c73cf8befe4e87e94d181167ef282ca02b9c4c4a2cc3f48e521e3284a24535c57a26004319f239fa812fe0788713b12a248e479841e33f5fe730fd290b15)))))
(br 114
(br 192
(k 8 12 0xbd0228abe60e2afaf51747ec1ce43711c220e5621447073907a15df0051c16de520530e3707c5170aea0bcfc6e2f8cca55ebd55052bd429796b2835330bcf43a87a86a665f0f45d358b7108e3d8b1468e660a2c8143d2f08858985909248239eba81f94715715e80a1703fe3f23347359302f1f97902645c39a8b7046fd21486074d168f882207b81ee1fe03dc1d8c0a1982fce5e07b248a22be601ee0e1fe22b1801df2f0c41ff45111f9164050f13385eca0f73d7519)
(br 183
(br 182
(k 6 8 0x14a24a547fca501c1fcf1e23e94111ff0b012491ff19a964c974980e4a8a0f2de523ccb86b15318f3c22603fd45121f59301)
(br 152
(k 6 9 0x1f9198fdb340789c44b33cd0cd9f199494a0525759501f9552105831838087fc40ba93c15c4548503c53e33290bc4f05712d)
(k 8 12 0x1b2020087a8c3f74081e271ed0901f65a07a8c71011502e9f2f3dcd23c229d8810ab88087d87a5ef26680a2a1e4a4b40f1128cd0c5189a5c4a7ba60483c0f5180e4f9c4fdf8cbf60851e0999fb87f81207ed4b11e9e518bcf413cbcca57a079287a1e216b8f6bc82d97178070122a4c244bb886e4a1ea3cd9519a2d022e366cf8cdd65432979e81f2754304c2237605c605b4b3edd0f105150b)))
(br 165
(k 7 13 0xdc37490494a0bc98383c3794a563d0707979845528fa86b1e2f06a3ea1ac78bc5c1acb84dac0b05cd445c4370bc220e19a670eca19a66173f6c8060f871b8ba4907ab84354307970dc0307251bc038703fe2e1df3a946b01e113bb04c179ffb84974307af)
(br 201
(k 8 12 0x751ac7992225c81528f19fc350a8fd80b59c68107efc66483e735fc0788a8fd8280b9480c1454948de3d3f708085dcb8a61c45aee1c6f293f0be520107f41ee0626f25e004acde00a0135204cc4eec374987e371ac040626e238406266585a30062610cacdc6f1366e56c915515fc451144445593f5090fc85e10fcac178ff9cba12e3c63d1358089623cd466714291fa6b293f5084358f1021f6663f60a938749)
(br 210
(br 66
(k 6 10 0xba226b47815516482879bd2f175261204cea7e029ba4e8c931ba48095d63cdc2938c384293550525a75d90f)
(k 8 12 0x7909281e03c87240715b84d9038792e78d9039c80e9e03959893ab20c8840bd2864423ea02e5ae20b10ce8420b11334aa1901fcea5358f3b01c43d48181c83cb994521e438840eba0981ef4bc492a5ce052f0f4161785e1ee0a1f27386b1e39cec6a325487fcb967f3859ce07b182b589d3b2541416029a88805c59688b0f50583f6b34b66aa8635d0ec5f9a0bd460fcd95256740f4900b962f0b752117ade20f498920f29593f5))
(br 219
(k 8 12 0x110ad2409dd9c68c27a742226159b848714512879b214c383d5d132f01c80cb8a4265e24cd411714505638af4e77cc9158b844c49d2485a1147858cf170f0c4d4941ccd1690cdd108a81f6322144337511748a5e19d184ab30520a2e210f9510b4624cad926f2284966171087ce81911e1e2339575274b405150b0ba93154161c372b21c6e1e9203c8bbe078b8445f54791e16330f9357f)
(k 7 13 0x13076f20ca49da1647864162e5209d794a172508a964e8bde48f4905e26250b5fd0f43d5923c098b978942c3c422ce93a0ee3c8b2aea22a18599d179e8f249192f30a25e0077d14e7054041fd07bd294a011284c322e76e224e740c9df388f3ba52654a8a0b8de45df0135)))))))
(br 90
(br 118
(k 7 10 0xa4070a37a3004ba3a9b83808a29a82c0b37948355d26c068a4a11e165c0d6acdc470e5f69e4c24428dd44ed5588904429c94833a1c0f7a5637930dc45d68728f0b2e1840e5604976142b37251f)
(br 182
(k 7 10 0x98942497494260fecd780089c09bc009244d270e3aa281926003268ede088940188c9a28480e376c83e07a70246ad39562c538c26e3eea4a129241101c124a02805253e4174947c2524d3ea84a0481f043ec5a4aa8980724828e2248291f222e48a2444a447d7412491117d400afad38920704d280e097147932b)
(br 190
(br 122
(k 8 11 0x1c6128fd8392f304e2df4294be688b411584a4984841338b9640c4c132fe5c452b4062e153c9300c214e404c4ad4491c94a420819b35e0051e165c172b74dba48ab48e1e21091cb2ffe003567ee078f6f18f207d47ee3fb7e0056526042c9fa83f41f18737d3e330623fa2e1798789cbe89a590a0e4047f4a241059410315c9956673b556821093e8e198fb3eb292261091c85bb11c7d40b912575)
(k 7 13 0xec80c016537c2f3a00b58560e1b202592f9040c79652f052098b32682060b206822ec2b2d1805970425941030faaa56017890500554c48788c33eb200af51dffc10585640b02082c2b2002b2470f1057d65491279a129074c49aca488afa22978312287e86245ad0310587ef1862fa2e2288326b33a08a8e7ea1744c4b115f69c0341ad6309))
(br 94
(br 206
(k 6 8 0x99585604cac1c2c2b32d18054701823c7eebe1d947d195163f6cd2b4911c8ac908a4a932b09)
(k 8 13 0x2734093f71f43f849b705979be92f9b3f20980c450921d952c3e43f70cbaa0ff6dc16099947e4bcdf404cbe6a682f37d1b25297cd0134b214e47f493511292e0951c4f54fdc7c12e681332cfcbe99a9a0fdc0cca648495e65114243e52c2901fb112b052051fd06e0a220fd878a38981fb85970ec21512288a0547251f0f300cca32e48099707c94ca8a579261209b2a380e48b4fd1f1116e337d0fda4898dfa0bcc4c723e4a652b0fb))
(br 86
(k 8 11 0x194a7091973432978cb46538bf9a133a10acb46228832612fa2ad2cce23a082281a0c98e1511580a8e1f8a2928f85f7d0717d03215968ca76682380915c5f4a70fb4e96cd9d090ac1242b2858565f14e0fdc5c2b2a48a8450329cac2ae4c8a8224fb44549bed3849da0df34031bf6c7980566c78cc66999fbb7f812bfa44dc7f23c2d581f909a4fb422c798bcc931f97da71f21ceda76595)
(k 7 9 0x180fd3cb297802c2905968c1da52974e66a08488b41159165fa2e5e1400eac3e27ee028062c4c7c0301cac14a2d0447004170211cfd441adeda70911422cea3e8c9123a751eb7492d492016173405810b6515))))))
(br 110
(k 6 10 0x179acad0507ab7491fb15ac6099643d176105c1420879883a65bcf97849892de7dad2c22ca87c921fe24d242fea88f78cbd29dfc41ad2fd1be7e6bd890b20a38cf6dcab939f9d)
(k 8 12 0x7a260930b56258133a00b5b0a923e205e87cd587c52d1e26f2ca049940ad7f5f2921f21463c450f34d0228f4e8483c5f9583e28f65491512f0a131f55056929101eb2a5cab4c01594f5243c44d02f6e3d2267454fcc27d52e5404a5e987a929d9fa705f3d1f156262441e9c24134b92ad3193f0a59a149d4264e9e95a9195ab12aea3c9497a27da064781ed589fb4e972a07e88a0923c3eb6740287980a7a8f496541)))))))
(br 180
(br 166
(br 190
(br 102
(br 188
(k 6 10 0x20c179525c00938a6011f1133752a0097c8621ab1952021f2ea1ba832720c7c44cfcdbcd42008946a6e8be52a2f8602909ef9fcd282f00bc603863fe00a545c352a47f25e17c852133f901890f1)
(br 62
(k 7 11 0x7782986c607fcbcef05614041507d435dd0d45425d33f908901ad0287cb1b580217817bc6b17871cfa87c82ca85ff0d5a77e617cfa87cb18b82ad3528be9322853393e8bcd4a1fce983b187e2d610393f9016bdf)
(k 7 11 0x18c9c31e689c1c630b84fbec22288a1ac9cd8be4549b09da18d4c5e9e186be5e6ed03c5861eaea07ae6afc1d7fc2f01d15016b05c016b85015016bef0d41ee170cf016b1502a020bd044a2e0f70f963126450f914c54008a86a2867ec3e4353e8ab18382d256102e0f907881dbb15016bdf1fb)))
(br 114
(k 6 9 0x13ee81d27e302a3e2fa1ac5e30c3d41de4073383dc9f3f550baaff89fd05f3eea6a0bff3e1797cbabeb7a8273509f25f3271d11)
(br 78
(k 7 11 0x117a0801a08fd8c3be298a1410f941b1bc9425ff009ad41110268742b299e174f83c69c0282e021e0880a2f463194a22a62847fd3e172f414b9507e17818254e56a7cb52f4c6b1de1e25e028d7127ea09f0f72f1fb258de6259d43c4449c63029ac96298bfa0f10111ad1d)
(k 7 11 0x1f98ca1fdc3c47e6272a963e232bc8efd50654b08eacaa094e7d6aa7c43a9d2c2208eacaba92605d2e140517f786a8309f697a6c629c3a963e8bcb4008bfbc7d0f87d15418eb1bfb97c81f67f40d05426507ec2242a58eea8c201cd4a60182e039fd2f850145fdf3e3a80a2f410de70622014652f0f71849fd3ff8fa7f21ad79b1ef94a3f11107fa1e2af3174b9527))))
(br 176
(k 7 13 0x2a61179a8081a8bc7fe7c479f88be0c0087f85096c077c5b838f028ae7815cf054042d8834fada0c7984d6940fe63f7c1ee6283b1ac78ca5fbe1e6628531dc78bf7e7c2d994bcc21a882b71f0732224bc398a83bc60ac503cc1fe2fa83ccbf7df40b67f26a1fe17ce987d718e807012bd3ed6c3bc501e1d08a7f2b60701df151fc1d4f509a6b61f20ede5a6568e8762f5b8363)
(br 169
(k 8 11 0x615f717e82978a10108c623fe008c47d430ef9f8be86b3bd3edbefa0bf8cef6b074158f309525fbe1e43a9e02b0d2eb61f202214c3ef03e47404428788b75207c9a9788c49868f028079854740444ba9df866ad601e63a02079be85bc31deb673753525c0103cc0f101050764c7d1a98ba80fa8eafb85b850e8788156f90fa93c4d70e544694151a615c36b0bc15079809f4440505e22bef5e0b72e07cbaa084f0f307cb29129311a924c8c42bbca911532563)
(br 218
(br 120
(k 7 9 0x126028080ff956584601111ff12a0a1a81fe0aadd2d6c03c63c5654045c5b0145e028bc0401dfb507c0500adf788f013b890836ecd05ffb7957914eea1380a3e2079d3898f8025388a7d41fe20dbad82a655d63d4edd3563)
(br 127
(k 7 10 0x196931ac0404b07c2935ba7d87627dca8281d4f0756e4e0541db727e30d63b1ad9c821fe048752d6c045c3fbb54fe00c7965412fc8f2980594753eb46503ea02698760cbf42b12dec1365007aa3ca7a090e329a696263ade6374b7a98f3744fddbd480f1938c332e7ed04258e8fe8561d1530c3f1b9115b63)
(br 99
(k 7 11 0x35c1047c3a262979075fcb703afe95e30880a5b8b8573c075fc04112f8905ef212c7654338f8963afe0f896c3328eeab193820bc978820bb35968c5bd691fc61112ccb9e0f2024e54d6b18112f0223f61ac5ebea9603123a9e0382a411fb0a47e054b0151fb0152c06241fb2bc3a979e118bc6b0777c0554c480888272b578cb1070c7ecc34b1d635b)
(k 6 8 0x19406b4746501c11a71f07c4fe1c9948911011d270b1278889995ec25c0a1fb15010760115126fe1f125630c42f6303c405c301115b))))
(br 127
(br 246
(k 7 10 0x308fec1837aa3c9cef5b082b6358ea7c1cc8309ad6d9c616501c42618a5ad06943503eb060fa90830e6c7d60cfe5040fac1b2810a0d4b3c7f58c35ad8e46718d2c7f42d679284b2727b297201829865e7280dac63074117)
(br 192
(k 5 7 0x1ecb60fe52b064e0836e1d273f701d4108ad81132a7da4c9d7cc1049edc11a7a1)
(k 8 12 0x1182326023264fb07e32a0b9e2e6f81e6220974c71ada843cc6512cf8b84a2fd03a9f3e0393edea8f1bcc449c47a08c24a37988adc1895778ec9c4fa54e64e478156cfdc2fd09ef533e02ad926070763c9d3c794a91e6b422b3206ad35f50a91e5c88ca82ede64e1d81d8a93a599427419f33c05258a9de820fa88ad926c33bc4e869434d2a679fcc1817950ab7985ca7818d63b8fe32703cc6b03cc7d4fe4171fd00a9e2a5c88ad84fb478a841350f3a163)))
(k 7 10 0x771e1898c1ca318d4a760ff97b585bc4a967c439866435630f31539e1acc98c5407f97fe9d52a57ddf09541a304a43a087992a2a764f83bdd153503ff4ea952be8b803530bd6c0f305d4b2a3e24cef753fd3952778465ef4e4ad28a595051f17d11e4e3fd3956a7753511))))))
(br 190
(br 136
(br 102
(br 94
(k 5 8 0x2589b4f09094248b814724e30c29585e625e6802a7e8e6749b4b2773)
(k 8 13 0xb4753c13c744d0a3f159390a2b1f10042e13b1815ba9a8252b0493f683a095d449272bb503f41d2d04e0e129e05c9c4b1d1360e4ae611c8b3612b0c28561d399370a1a8bcfb4399798f88dee1592812960b8e7b2ce5a9cd0a724e15896ce3966c241d2d4fbfb14e9e05692fe6d50ac3f4124e1684a560e66c247c4fcdbcc2f3651c61050bcc4ab66ab5b26a1885a0b47fc8b0a2b04b1928c60ea7822e6128147d4635a8821d4fe5174c2050144f15018517c3))
(br 78
(br 202
(k 7 11 0x18d260176a7b8140617803632567831390c5260a039f3f514e416f31cd543f41d27f817491243e070fd07d9c12de60480944a7ba490a3eaa4e074b4168e9f98ca01a08e5132d00c023ade60253ed26015512a2e25c3ad)
(k 7 12 0x49f9e993e2093a4809cac3e48230b293e5a92428b4823e31805309ac541f2ffe1ac541f2029ae140105c3ccbf0f9634f70c2a61879427074905d5203023a3f6398b424d785e134e169941f03410fdd4e025bcc9c752c4125804a7bd3a487c2f32bcc7ec61c7987ee9c9f4a987c60070cc30f3af30f51d11))
(br 114
(k 6 10 0x1d0fccd3d51f109fd90f50bcd2c298bc3f674187220fdabf3503d57e3aea12efc179c817355403d6746f507a9a875d43505c0a399d55384721b82533a7d9361751070f4b27)
(k 7 12 0x1243e1d0013fbb79ce83bb32a0fe2ab811fc654bdc4893fd0ede6bfb503d6167dd46307c3b0217e098534c09dd6303f45f609813fd3f32d4bf678d41d252f71840b0a19c4ade6bf05c4b86fee0ea9c391f3f3954b27c3f30fcc09ab05c490f82979ce81f85024fcd2e555402a5b642555524ac2153fc35a49f9a0818614965364854b1dd5))))
(br 116
(k 8 14 0x4b0629e3a00e549f2703d46e6018f21ea32484e4e8c6b4753c43ad6540ec2a7c2f707616549c0090a06a72147c54c47a31ffc1e292006de6c30043c604753ce6960a0065ee0a6ab18896303e200d647756149c1d11292139123f63b0a03ce6462078c4b185d4b13e1ff0bae9893a28674bdc854b05954f1e41f19d25b9978aa5ad381342a984a1e12edd2425cfb54749c890632af23c8f306a7530943c892f415262f49edc0f1a7490bdb503c57a4e26871d4f61)
(br 86
(br 151
(k 7 11 0x492b0c2925a0929c15a4ea93a8177cf94e2700db28209b64965684168243d496508b6741396a4a78d967128e563090c2ce490888ccd4e938e59b30929584a41a15b0532f913de54fa0a9ab184a7d12d6c142902fba4e259d73)
(br 161
(k 8 15 0x122229fe824eaa7c471fecab7db8c456306baa77cfdf9afd8ab852f3074ab0eca9560ff8869e7cbdc0380e7c0189b665684208b54c0307986133a0269ca72d4917c3e23e299acc229a38c32217b93845299857ec053094d7f45ef5a3a9e2988a0f29ce806d90c4910307350bcc4e83a784e223ae626c7c45f4883dc9b6c8f89fe8c6de189222e02914123529b188a2987b8d6619137936d91f17f75fd01f307633081441b79422bb2318435e623a14545cbcc7281ed4e60387edb29d63795b)
(br 171
(k 7 13 0x2a674a3d9088011137e740f96faa58c1c3501ee4f17d07fcd415016300427f18029e22a0e87bce82e8521504a12243fe173f4287b9786a5f37c1d4ad48088ae8391d5084b1c8ea792210b1ee6fa178c54056d8442a88a23e17d5cc1754ca8070a5e2147c68c16c543c40e96c46a40414088e8b62dc28428aad802514f1d0f10fa2a6fce9181f0e88d48c2113545)
(k 7 10 0x74a70f82ea911950961e1f03dc767c0ff55e6964995a1045cc03de7dfec95429cc0f72481ee014f1632f30f85fc3115b14c024116c3a1ee2bce553a1f03dc3e2011d4b143520ff878a4a783fa67142b6820d43ae6a10bca617814056c3dc014632f5bbf296f))))
(br 176
(k 7 11 0x1189684e6118956c350c4356325c3096d5364bd4b35730d9df39986c6f27784a5091b18f880a2f0bcccec77eb6208dea298bd2f4c2312a7e74008381ee5eb64e8ea78987d44bc87c412eb74c8917d4f3f3a4493b5a3a9e4996402af9758c02b65ccd9df0958f0c6fdabbc3ea05178029363bf5b29)
(br 206
(br 151
(k 6 8 0xb54216a785a3184ad823ad838b7b2e616a849e168256c2704e0a9dbfd0a44eb6e69f202ffa4aa95a7831a395ad835631f44b5b050b706539d732f3)
(k 8 10 0xbe0700ad80251876753c9f3983a9e14d8cc230e9ad8e60ea78c22fb18c156cbcc4f18d6c07734f903a96551686ae657825c20f5b0742d2d8bbc30b6fc74fdc04ad874bcd3ca4944f9386ae6699e427db1979ad8610f05ac2923098d4d3c1cb989742308c202b6184053cc42fd2c5a9f27398f2492fc744b4e924811d3f71433a490e979a78026f5088029e2fdfec220f897e3a9e7ee004bf0a12c05cc00a394c0185632f35b0513))
(k 6 9 0x398224107b8053c0ea78121f508aae600a753c4cc42552caad5271043e1d4f35c6ae64a049aa6acad08569e12c14359d7393))))))
(br 182
(br 136
(br 102
(k 8 12 0x2b472e6744701c52a3cd97e8990f2151d844763530c7ca214567e6364ad547fc2b93230244737b990e6f2b8f11e3ba49a3c60cdd9d054079b1854fe40ab182b0b1e28e0e93a0f32b03fccd0df21f547dd150703cd3a15c78ecc08379eece81e6833f96f18d9e30b66040549ddbb306379a7d4793f9113031e33a40a3c4ff23c92db2ffe1e61f20207f802a59503151a90ffa957f418d2822df07ca88c2d981dd04476379ae7b401850f345)
(k 7 11 0x12f648215825542fa88a7fba68109e30249a3cff60f54249593a229fe8c61f34e4e8e845252754765fc471068ea64183e424f660e042b42a3808960ff6ca281f2124ad563e544e91903260ad563e7c07cdf86e1fa91f220fda05efd5407caff9020387ca59db3a07c9060f9ed8f7923c031cba80083879152c79092560f1755270470707aafec437dfbc9624b27d973))
(br 151
(k 8 13 0x1582b550b42d954f90ff11e16c1caa7c546e91f067fa20f64220ec7ca88f4e8791c9d819f750c2d92b20c6347088ebf88320e543fc046557d4bcc8320f54ef9f6f0ac8fcb02456c6fef608906a2452393a1181076cdb6674c28f833fd0242758dfcac83275065e7de1fe23906473f70243a004c7ba6cc19587c8a5dd811501ffdd632e40e65bbf651f06deb61d4418743e5fcdf3a20c3fc07c9799d4df3a0e1bf74151bc9d513903fccf5fb7b3c1ec8f23cbf8fe1fe2383e5d4256f8f73)
(br 161
(k 6 9 0xc3e0c7793ef64228e6302d87c1cc952c71e205d40f508a8df0f40cc80f5073080c735488e39078a94a88de2843cdd452c646274c48e063bea217e9126247117545)
(k 8 10 0x1e4b73218c8dbe48f5080218dbe63d6d045318c8c0e7651eb6022a0bd4c3c96e263c3dc2308d1f3e29a3dfc4ebc82bb22307689793ac7b98010faa745ea60a98c8c0054bbe289c73307961478cc6418adfc7ad948eaa102ab6de239bc284556dd5843996dbc07c8a8735f54717d6843907b905bc4c6f023065f52b0beb4f42ea4607f854220465542054220ee6bea0882a114f110aef5be39d4531))))
(br 158
(k 7 10 0xbd119fc83c809c802234b150011f530a99a651230519f738f2908cc47b08dcc77a9853952ddf43ff6429e786cd19fc80fa646c66103c50ec9ed4c11d09ee8e3e4c1448e4e8509527990f61015011bd4c130f798f65)
(br 178
(br 102
(br 136
(br 206
(k 7 11 0x13e129584e1212c1db2611d0ac1f10ac124e7ee0247c40927813f304bda17992c7c40fd1699ec42b049381fa371244a561d16936133ee07e824fcdbccd911e7c4a26db2561d87802a54717c3136d90fcb)
(k 7 11 0x34d3a07f674ff48a0c2bee4297ee9a7d441733d733a49a893ac61f2128b91287ce83a0b928851d05510c6170ff18c14ee057f40b6e43c561466c0fd95f700f00ece783b0f238b87f8a20ba3cc84f87cb98491fcc29589ee1110764d340a58e8288e2fd0a90fd4d878b932c24b2a1287c2509094ac07da90b724490a3b0512e18250fcb1d0f3))
(br 151
(k 7 11 0xc6170f29e057f40939ca81f215ca9798e62d7f0ff0a29d0f901d3933a7bc08814f70f311ece0b87694112743e4678103a1ea15daa8a7bca84a0927d4aa71d3fd750248a09452e61de10fe29538ec381203969b2077326db23a1e3081c39d904b2a02a39798a72312875d4d97f2b15)
(k 7 10 0x208792a8e1fe09d56bf8101ff1eeaf3950be820f7249fe81e470f37503a7fa27cfdd1c1101ec6013b0f907c43bbf81150c2170f07f170f14d1c3fc2383c5d5e60f327502515fd2653a28d4857c27faea0523bc24d984ac470ff6641840aff1ee6f1170f1525)))
(br 206
(br 114
(k 6 9 0x9101db2a2451b32a8e1133a01c7c52497498ed89b24ba58112fd449bc6744711dbc475d43e4d304ebf751d81)
(k 8 13 0x7928ff261fe7594650e80f9d24aa83a07414ca7ee5887c8091943e74654909363751d3fd7f204654b80a5a144aca91d87ba8e8ca7516a4cf81f249896cb7e2328920f933fd00a7ee812d0748a6c8744765e109526650765cac8f711d324a3d8b43b260ecb8c224874bdc1d898dd2d943ec4810930e53a5cac0042e76de6472667c3e3dc24959144512878512b0a326250f22b798990f015467c6109764490e82a3b7888f51008940f9391759527))
(k 8 14 0x472705c8e4a2443c1747930ff12c4b731261e03e63d24128143d2c9d9407fa384711dbc4149d2527d3b261f20764c472502c08176f323a4447990a24502e5ea590f23c7b902329591463476f10502f50f174c91c94110467452cfa74ff48a2667d1c9d0921d4f71109ef56779fecfa88d9cd1ccca9652a9c223b03264eea0f30450951e543643e4dfc3fc24c9895d4016551c1d4518412e549c143d944f8fdc0f8195972d)))
(br 206
(br 78
(k 7 10 0x1167423d4d3ade520498f05810535f507982a38308ea9a75bc4c110461d47378798950530db8168ba8914df3a018b65605d44de3b1f260743cd6e1ad44de2e87516741143fc9ef3a4913dc517ff1d8f65)
(k 7 11 0x4cca23e544791f3e0b02074495516db8b10f22ce8ca752ac79fe938d76501e491311e1e4965b108f93954fbad08655511c8aea8101409876c4eb3adee60c6178f811888a0163e04dd47931848f17238c28a11c242383984744721c5a2e567fa02b751f032e4e8464eef91c1c3bd4d649ddf8f6f5b))
(br 214
(k 6 11 0x2d87c84f410bc3dd1c410e96c41a1930924abad0838d243a0a1f205f133a1d450751d3d940ea08438e8287c91c318ea2cb811ce80f75ff1d4f0b31e0702fe30f79b5b6f)
(br 222
(k 8 12 0x8eaa5491e2eb61fe0c6820f70f911ec7022faa3d1dd438d448e45753114222398b44e8bad87347017054ea4d0847175b2f30ff0a55f51133c23a480aa23b1e508bee3a08e785082a88bcebac982ac7c98a109d42eb3a0172fa10bdc9d5450ce83b1eeaa20bf676040ec7a382b28810fd2385587a1e751e5b81f33a0488e931eaa4e03e4220a456e81ff6e015261f249c08171ff02e0e9b93519d0562e15e784905858f5b97)
(k 7 11 0x13c5b4b996dc139f984fb49cbad844979ad953e74930054f9d654b9bc47c088a62074071f19d00aa202c0c7c980a4dce93e31cec7b7815918560a1f2118c42b9310a564981c7415449d2663c089580e3a0b0247a75bc4d9848c111d45975b5fd)))))))))
(br 192
(br 166
(br 114
(k 7 11 0x8c0f1a83adf16050c983053797856a1079bd0c13438143199b9d0619b9d067f241b9f8cbc39f8ca14f10ff098df07bb79480098ce454920f7c30701fd790f8c38ed0707e80c0f7877503cde52867609a14435b0141c111ca28113fb1b8220f921fd8f2265b124220e562d84c1107a131)
(br 102
(br 153
(k 7 11 0x3c02050c9438fd9f81d2fb0fdf1ce64809f83a1f321d87685a90788d514051840a73b19587f426f9e8984cdd9d8140f13d0b43c76874fd5f9252028059f1a9fc95e353f100464ca82da80f1fd1142e356303dcf3e7600a7f922b394021f961587a634585c3)
(k 7 11 0x2b324572a12422570a0d42f86c904d87421789d5261f9870caca945631145e22cd987bc1a9bc46059b0dfbe649bca40ff83c53e0f31fb25e197835119c8de5200814560f37e1a1e58738799ce454b2f087e78330c52e708c077c4c84c5207e1f181ee74f1170700aa7a8b85603d0cfe1b086f010f88bee351ce3e20117c3433b))
(br 120
(k 8 13 0x6e760ecdc7c40167ced0420b549c4f9d9ade40bdcac7f6672719dc42f7bb7fa7c32dc6601d6b620cc1d2f041da58d6ff4e07c2707b101fd953b4b1f105393a5cf84fb7a8951f14b3bd541130bfe0fb791633e08eaa0861370664e1d8f889802d193c3a9c95014d73e8296ca1ad8c62c398b4f9607e431f30bcf84f21f18705eebb2f37692e9e542f0660b876b038c32f318b6a974f3e03e256115ac0e1c3b130967625e5882af2f7a7d503e21accc167f0e0587c44c2f70967ed643a77f75)
(k 7 11 0x1e603c55fc738a4ee7c1d0ca9ea56628786392459501eb705b28fe0f00b9792527ee64805c907e5856c9228ca1ed67fa4585e568d6821eca3c817c7041ec465792b01c3c4c3f30c7242c49dfdc2d3f30f291f903c3a05178c52f90154fb6294bf86fb162c8b7f299f3b6f))))
(br 116
(br 190
(k 7 10 0x2f35584118c2b3021261f7c22b190e13ed026b2091852605492f70025e21302c2a385d3915813020e8ba4509631e4be09b503aba5f1142614c74409998c424c24a60b13d128c142327ca32299a38595d312f73)
(k 8 12 0x58165a1f9805835b82e7c0b95551048712bdb4eea00f50ff2ffdb82e7c6110e0a5ef2aab4200a1f61fb5507ecb40c50e0aaa029697bb9882075745f050be3f6170a5182c4c0e8289f33a498fc94e165394ebea0ba3f63a3f266809851fb0b1529c3f732c7ec743cdd4a701342260bcde56a560bce8e1d5442d19e40bc4fecad0e0bc57614750f440cf45ac37ae90a8a14c98486b399987833b922a140fc90a14d3ce8039d0bd13b53c5))
(br 151
(br 159
(k 6 10 0x2ab9851050a9bd6e6c0ac55546f5b0754eeba202856466896dbd0c0483d640acf67333a36fc508d8a07d446912b1705439c883fc3eaa24303c512b058335)
(br 171
(k 7 13 0x24033f500e0607a269fe0f69f0c24e4174d4e46284a882e9cb04740ee19542454150e8d44435492b08a34424acd41f067a2138af6378231e8d4ad8c1a95da812124d4afbd6c3d62801c55f70cceb022498a12c60dc7c93df42027241303d08122ea8c4c11cbcd7a260907390d42e839c94613848a812a2055c48335492b73)
(br 183
(k 8 12 0x24075194e92092b1241224824de84c57b10d8a2fa82bd1153d254f604e8b884d4ad0845039b8245904924af44bdf7c049ee2c0269f457d4de1148c493d150ccea62bd89a4904e897b8a13707a058f52295af8c08ce0e89892562d88ac3d1114bdc258c508fa838e884924ac3db90124d35025c517bcc51e9066a1a8667a1e2629066aa21aa48862482812490241ece24827060e9ea3190c67a78b24168c00b886b0600964f47d411a788467167451573)
(k 6 10 0x39aa808d7d74445d41130ad81dd12d9cd0c1cc548dc40ba2f02730af7c8c4330ac9e8437308c441ef085d512b1735))))
(br 171
(br 86
(br 120
(k 5 8 0x863e24ed38463f2199a85d71b1bbce67ac50222a433bce67ac50b)
(br 114
(k 7 10 0x701d7a160382c14114517a16711444f10f708a2af980501d1407a83b88b607a8123f60e2ec29ea7880f511c7cd9211079110c6f1500a2ae2c51bc2f013d0b3900e039c8b782494f10d48a08919c64476a2ce582110b2b)
(k 7 13 0xf4dc74450908b5e2e914245d22c29fa8ba456c9de2e9142474070329c6a228fca74e27687517c60b027140fae94e127b0a7200e2a1a88b7b8e5038f83e07a73906e3b82492b056d118c1c8c0a2fea286fe304411d10ed0a0e2a1637a0c0a08a29a80a166740b022e96415e3058bc0b0a275740a45ef00f1395d05a5f0501e272ba45e3633d5b)))
(br 101
(k 7 11 0x3143d62e896c028fa80b4608cd401c502d6dbc8537806119742744d10bcde427c999393e688153c62dccf4e435164038a589cc2e83827443b01cbcd6c54c531405199ab7c807b1398aba2308156c570402c0ab62a35110d48319b996d24ac0ec1c1224d8805e897996cd10bcc1ec534544f71cf54f44902a3f2b719ae9a8120bc5a1)
(k 6 9 0x356286a43027174407b85ad8e60d57c130a1a816b605e2b7806078848bf0a216741e26f5b01d0ae67a720fd7a1662b4415737116c5f169f83a3b3705c9)))
(br 176
(k 8 15 0x466101402d2f798bce02b181cda2e23fa2ac5013b0460515079828ec744017315711a80b38b3e2a386ac50d48b3ce29f986a198c2178afe0750c6a05e2805059c4546a027d8fe98c55c4040fece85e29d809712180971151a8138a8fa208c0a0b18ce30be53ecc60203ea3fe05058fe81f51f30ed3ec051dc454118fc8ccd47a008eca60bc57314c4611ce8053b08f2c3cc2f21886761608c0a1e66a3d5b29)
(k 7 10 0x2b508a14081ee1f2319feba9022a9a08f9cc66a007a25b870b449632b0023e0c6665600c2a496cf419a4d0b584916ca83cc5f03cc3fe398fe8084f17349150b61fe20f8c1e6ea20f8c832faa7883cc55343c8493fd1fd113e2ab61869e266278af4599f15733d47))))))
(br 120
(br 116
(br 222
(k 8 13 0x3084c820799647050c266053b03cb73b124143b0b154f0f2b23b29c13905261c145ed385ba96e19825464987ac96e760d6470f53c87a8c636784f5dd199d83e68e920a03f22322309d8378701ac73c613580a1f2e7af0b5502f1461164bc2982f4451c382817014cd7b865e5786f7a4161473d1460f05998440fb705f6f960bdcc210694c6976e0b81f2178f0fc060f6b104874b61333b19)
(k 7 11 0x21d9982399b982810466773a184ed253c3cc1dce8462382a48a8689dcee28167302f444905d8849331ac2d3c0bc51aa4f6108346530592744f60449058f211a4876310b1e4921e69e08d243b0b7528c76518ec3cc2f0ccec3ec330c4762a16aa05e285e0b126c6925182c732f313d0bc3cc78bf2c164ccbc798f2dc794d165be66c2761d8873b335b8cf330b6b199f))
(br 101
(br 222
(k 7 11 0x540198c2eaa660a858f4ef14a760601b19a83347930d47a5900ec6870eac606920a81f21b8b998c64c81974ef3735054ef0085ccc49754d3b049750dc92667a1b8662f466ab0e929a8e0a018144b0100e027081c140703cf07eb6018f8013507630cf17015dd4b9900e8fdda501c06c66a0044103a531db82e6305c925e05c9c3e31e1f80c03076b333b19)
(br 204
(k 7 11 0x29c49274b3d09ca7d129da296b1350926a258c113b6754013063c493a26a6602c925b3d001075b002b160c7892744d4553e42482c49930bd198aa482a68490503e5b0105989e849059886b49053575016b602d9f1400936c433bf356f)
(br 210
(k 7 10 0x33c2ca53519016320a0483c0e01e6d3ca30de1fa0ee624b18a61287f7a380b151a8ba0a017bdce02b1b7887e714b1e05ef09c0c0b1be42a6a2e5881e3f8f0384e06c632762696c19a482c540bc500a5d2f3449e2eba859e89200ee575b501dcd74d41f80cbc0faef86ac67316e3ea333b071931)
(k 7 13 0x1fcecde2a37e2801f26647052f3490926f4f0f300a02a3a48ab1402d780b9e0c4764715235b4d0920a088df07011bf6e2d889783fd3873273311493103e5bb705c1f2660029e9203ada69d8c8050106662198636e058902a0f73101bf0b6820f74d0cc632318c07aaa80cec147114fa24619866220a62920080705631fc075b399881f54d37cd6660a8b81517633b1935))))
(br 86
(br 166
(k 8 11 0x49b903e4eccc1f14e9e73490bcc82b69a0bc9262220763131cfed380ee61d82e012ad4ec6d6b66a1cc8700c489205633d002b6538f80a920b113bce6778798773890940a054221f21f90163351323311e2b9e5ca3e24dd19b19ae580e0107e407cb187fb74d439839041fa48e62b0e18c54934e66772a124f40a678599e0fcb19a892028594e0735311bc1616f754e16c54831e6b9607e40bcca94c7ba6a058c207dd07c816de2641c7e53426785adbe0fcf30ea759333b9f)
(br 171
(k 7 12 0xf9240288c556d341f91244d4507ea75b3980ee8924d3335124164301416b605e288204ce812160a8b61fd01c3c4e45b1107b90404f4a76c856d953e884907730076ffdd5582ccb00d3ad9ac0866044542c0bc509a3f232f74141129cffc075397a859a96a730bc5a9cc7ede5342f590fd746f093d9f)
(k 7 10 0x492da5449092b32a7a08cde054dcb009950452a02493d07c925b0dea2499f09d7a41954d47003ca85c88928e16efc5b53a494e2da480b9702058bb0753a49740bcb9f115b25b2ec619107953525)))
(br 151
(k 7 11 0x379460902544710ce0404150ca49887a2f4e29a1fe27cf4bd125c534544f8832aaa430049512a0a2a92e22c925022486e832a7a6616d35bd1c050945b62c08b73ede08d347b221e9466884ce94609512482a038c83d3381013105b01134333d492b01c251ce41251cccde4eadf1431197f)
(k 8 11 0xee6454476f0762a0dcee56dc238ee7c860f313c3b23cf8a8d91842e6e766c9de6e8f2a66238810b313d024529d91c626e0168f159f23ca6050ff4906e62ba18cb7478aadb6426584ec8e6f2a6a0fd3dde730045e2d81e059f29cb72a6ac624822022d4e6b66a1040e6b3e620173335a72786ae65b93463355b01c025281e6c66a0544b4a63b721c173c9b8ce49a72099ca90e3c8386607a706b1e5783ad8265e42ec20537419f3b19)))))
(br 114
(br 210
(br 183
(br 190
(k 6 9 0x35250d64c938b0152612c580a1ac9baafa86229928a635931528c2f3112a4ccc02a999a792f05b2802879b81e12839682e390997)
(br 182
(k 6 10 0x7e31bc83789082e24e183291884923109280e038588c1b9278449638f00e92372197224418387f94a3ea1251242c607a2cbea0787f86e0909d265c836f8f93)
(k 8 11 0x972a1241f66c81654ccde5a19a31bc8fc8ea3ade0165492660b4be0a162a05e66a68f0de330fb1260e3315230761f6379a6662a6e8ffe672a0a9a02f1f969924b43ec4b169952e0280a664b92e0593cd12edf66325c1f264e1294726058175950cf496f128c7d425416ea6e0796ec8498f712512de2c603c87a305ca8165a37882d7c1454848f01f26420f27193a329998cd1f9698465303ca71ef2de052656f8f0bc5)))
(br 171
(k 7 11 0xbc17863b5180a11070fc0b1d9b83d5108839fb84d050883191a4cd5bc689e4ea3f622cd416a38103f49303ade68124297aba5e4e7a720442c0a99b14290582a0a934d5102ae20b6f0bc074bc163f6ffe0fda8c170205a133a2f5740e5e4e7a9e1f8dc5d0bcfc6e3fe22cfc09249b9996b7a16c926b266b8249182dd4552601eaeb9ab61e51626970fd07d5227127072b)
(br 165
(k 7 10 0x4788c088581e4200cd6110b3d1740601919a9286ec90de2e7335788e1d9419b2aea2d33c22b6420e8461e39d1242232f0bcd6110b3d00d0e2261ea421118a88f991745f84d65c6f33ca2421e88928908fa80fcf4c90617518f3593)
(br 177
(br 166
(k 6 10 0x4c98c841535054ccef2945c31918fc899211991e0735e72b0833f71fe932631f93501f98f03cc8393788fcb19087fa038fca69dee73358ccc3c1ec3fa65998f39cbc0a0e43c0605636f)
(k 8 12 0x2a2b1745b0e0a8440303f9cc6661589565ba8525a1e4210846052b079a9280b05198920b00f5cd13caba8279505aa81e5a42c5650832d022922a666480a0e0300ccc05839ac7e4231981605340fc82c2740caba80f57502db22ab603cde21fecd22e04b4841bc484e1833f704fba0b8843fc09c5f860cff4637382163738e721118bc7b899a905c42c610f0b788fc8060fca54de243026b2e1680a2a20e3c8305350353cf38cb4b1e0bc56f))
(k 8 11 0x4a29cf0f1907a32b22c8c989b90e70f1903c973c2c0b67a326a159025117648583d2f898668c094d4b4070d58c643c141942d724791992e72881fe1fb0749cff4552d87c82a685ea324c3e465499593205c90bf4d9b923c25d9cf39c0a93630f210a5210f1b21e1fe6cac0a90c3c99828b07e4ac60c396c3c64d48b6c9fcb65f9161abf96cfdf8cd927487358b0ff032f29d3142c8b352d8fd98a478bc64708a67ea5202a0e4cd49305484358f5bcd6fcb)))))
(br 204
(br 183
(br 182
(k 6 8 0x151e5b24a1b27ee663198286ea01c062e4c0b1093419b18f2d9dd0103de0dbc07cdd41c03a4824e411528b85a37d9066453b7997)
(br 190
(k 6 9 0x14c166182ecf070114ccd0e808d6179f72e2d82c12a4c5c0a1e42a9927465e212eb6278e8080a02a7a98e21da313)
(k 8 12 0x14b4ce544ba483a808eb780febc896791f90104ec14b9503fa0a926604c142c54074132e7fa0132e86329b32e5a0cca517971464c37050ec95d65433017bb1225f6404cba1926c66e8b4165411b794a439336417079712add17187921e20a022a420e8934b80802c905cf12e8625c7e4548c498a85124c9ba99400e4802772e2e498b40e89e920a2a6081eec11d43334d08c03ca64c84716f01ea39528c931f919657345280f993670129893011f90c655e4cc650bc5)))
(br 165
(k 7 11 0x159b81aa286a463ea11070dc1e8d41e2c1240c1c0bf09bba92837c7a68f40ea880484832187d4d64c044545a0ea18c9cf0082a22b6421ac1d11011b29f66b0b3d0870e1e7b59a8b10dc24e0e158ba01070ba0107671778764d65cca12f0f522e8072ba50923ea4635808a80601590d64c1e8594a7617665266a01e113)
(br 171
(k 7 11 0x28c9d21844244d1e8566a0e0460500bfaa68110e47404f403959a9383ff4dce84493228047d40144db36a3fb00385099c8af44c90243a9e523f6314cc0522a68027a159a93c492645046c69302c541c3794a5d0c20dbce44b969bcacd4011261f19b6c87fa0eea1a80f13901973d5b)
(k 7 12 0x24828d4250d41465010b0920a194042cfd4125347a24a24026a0a4e1bdc46a0cc42c56502a4221a68d65c10e5d346bc64e08494de05c1c4d39c2d055fd30cde60b150c6057518c5402a1a69fe908420b98c1cd65d6c0bf08e30e055c46a055c46a52de084a4064a10d34e143908d65cd165893b))))
(br 183
(br 182
(k 6 10 0xfc07b99d3d4720a2cf07b2520e48c8a620460ee2119483c940480283077101c12862d81c12521fd16ce1f2641924491121c23293b0127204842929ead91f397)
(k 8 12 0xa922a2217cc274b21805634996ca9984669a54cf1424c6f1498b4cd2412b78a4f4c3ec03e40f524ba8b4cdbc41987c9b2072d9395106a6490081f94b00326b602a4d79867cad1912632573d4c0f107e73c04128381525bc454d3c52125c07817029383ca87a84201029ba4ba4c7e45c038fc918c59333cd0ca3f6274a80a108040a2e01c7e48c552449909460227b241413cb853262e04d260e43235b4d))
(br 171
(k 7 10 0x24499a83a2b249d248029a111547e371c4020e6a56137340aa6ce924499fc6e430024e0e566a5fa0c8d4268fc8232a9d1a848bb46498902322a4e6c930450646648b8387601434d12e39450c13fb4309c0f575072b355b)
(br 177
(k 7 13 0x62cc854849a336503c940a90815752a90d346b2e528d413331153464110325e69a1289a326a0872e079146534228c9a93f1805c1c863f21185cff65c6485cde20a8869a7fb2e421290e7385cc67fb2e6a02e216335002148ff58c2e0e434d195b0159d710892a228c99811171983e40047e774c65619a2908664b8cf445b434d1147387d9bc63d720161c566f633589)
(k 7 9 0x124644905d6c64ade7a253414190658c004fcac8b126a27484930a58cd40c9a86b9e1fa03c0a9a24b24d904a6f9e1e4224cac190f35270929a29b780cd195946de4228cac536f3589cb))))))
(br 108
(br 210
(br 116
(k 7 11 0x3f14fcc1bcec64470b43276420c8125b81e871f93b219501f8b3a960631f9198b14c00c7e4ec64cc83076323f2278c22fb1334d2c45a439a478a6660992907eb79d8c89e30852552f0fb09e66b7d12444f478f4d791545a17887691b10c4333b551acb5348f35e280f6b190b)
(br 101
(k 8 12 0xd46451f3819e1039586b020a1a8833593046e79b4383a356177b7c88ef0f02d0f2903fbc2d87053bc0140e5a520151e4fde1e39c74410f871908fa502f794a99e703cba05636f3b0b42ac52dc168303deac89269c9a826858326a2a02c549a16864d704352508959886f5b1bc12e54ccde424d2d01b82cad18991b829d8b1710b1507905b3b7e284223188952f777c9852c78de2420b8923d3425836f3547)
(br 91
(k 8 13 0x5e31878c9c20f1041de702487070f190658a2d0b483350c6de207bcc8c93a77f3e29fa89d145bc4bdce27d28a6a573cc87e8a54c98c6431a9465066a2963f15fc419a91e07195b6f3b0ec2d21084d40548544a631bbcd64c778a63b4d5b16cf25a078eca64785e288f4d14b1e0e8248417123bd6d63066ade8e00a2a9a198bc0ab8858166a8e2d8b49d0542f142947e49a83230542c0f741db9ab789309c931)
(k 6 9 0x165621084b40b150c8538908e5eae10b43fce16f830c9a85a823dea2425a907de6a288090c959a9886f510a60f18e8ccf1441a88157f9521112c6ef354793))))
(br 116
(k 4 6 0x588165a2122c792983ccc6b0bc5)
(br 101
(k 8 13 0x94856c24eac7e4094a926b7066a344d51e07642b64f1d00ab6d10153c2c09e3a0a9a2d908011f93508e0a169f22a29d2c1fb1035474b0761f47b1953146baa708af442d09ec411c9d2c0f8ec9ec654076284170939aea9c3a20f9358a9e7ee0e93c2551c3cb431c5024890c712833fdd50c4634795025c26095e89aa7c9989d05884b58a00a247fa1825603a26b1600b4d4f15274165a0f212cf8a1691244a0cff75409d13508c672102cd983355b6f)
(k 7 11 0x3a0b4f108a8893332f44d416e0cd413e56c84a7351507147c50e28347489a3966a661c7142de59ab785a2107c6207a3e2865999967fbaa1225602cbd1358b930169e2d108d4350b62d211aa3c982a01058d471c93140aa7ca6a79885a048b1169fed685a8e7e60ecd409c5d131467e287e81e60ea6b151d3c070cf9f1e5399c2547210754e27d8580ed983355b6f29))))
(br 136
(br 182
(k 7 11 0x4886de42a28de364bd476b0b660c2e5a5607d42201070fc792bd916a3ac209cf2be287220b412c6084021fe768898c1c428e8f256569e4b5842dd91826e093ca1a384311816c4614505ac26089a25ca93a19085d450ba15028b80ac6e721073b)
(br 178
(k 8 11 0xcf33c2c0253dc4a89115110c220e87988f21e7886821d9510c3a21958a8082d0b074c14301e2a5a1498c254467838a2152b10c2d158501470140e8b43c133a678581dd11050cd16c90e5464a18a80e5837411fc9340539e7c02ea93dc6302968b8c24a1e6168943196f382b3718cb4157f40131b3c5294882299fb1707f4619f1845e2411046a59e23c863fa1117e713e6e2d0505cc24b2a12cdc1209c1db25621c1cc1616c968c14d1da4b179543153b)
(k 7 11 0x867e85048920741446a21180958850500e0229804173c28804145c15234701409d14782e33e788d0f2c2b0047409d103f43e28600814059f0073c43828861510de404430b17073b092218091801170b086218aa640564052b40b0a9f00200e9828a60159170173c85159148c24e992a38612185811a90220e04e8822594b0f101313d)))
(br 86
(br 171
(k 7 11 0x11a4dbc44e9849d072383056130f88a8030603dcff674143097a8542c0b24dbc61123ca07230280b15012ad4e83395563a27932b29c4d008fc81501dd01ee5ea150b45350142d07b9a82c2507bce80f703c40f1a911014f703f26a0b03ec9ee30afe97e3f20f101153d)
(k 7 11 0x2123c078809e8851c072bc3b1e0259fbcee5afe81dbf152103dc18c84168e008c64396526ade32c8c0a1ff196460be502c9283072288323092460522a39e81ee103cc23085cde448f472740b96424a114748323012467a04874479387404846107444d402a77441d8f1a81231804ac872c3d1a86a250027a35272b23c2483479de42351d4793))
(br 176
(k 7 12 0x1268e88e21c19a93e28886ce6a0c4c66a4b8600276470701dafec182efd0c393395fda28806fc8f1e058c73a2bc54044f87988900df8aa39084fb0b1d80a10c2c1e601df0a5538298efc872c5f93484168e24c1db25fa1c19a9480b00a38bf0f88741d1e9a02cd983ed07d40a63bf3513)
(k 8 11 0x18843239305a76384ec942548c9908293107e5064a14e42839107e43fbdd41a3c99a81601c9e027a114f43b21084a494056dfe6bba1e8cb2721024566b4e10c781e3bc7e4d4764c210846a1d9307a3a0b470420a7603a027a3085988981630908627a1080fc93c04f4c4a4118867a0490c847c40505796431e23a3c0fca39a82947211d930d4a5210846b2605a420a761e87a3e21f905a384f3d31133f715)))))))))))
(br 160
(br 174
(br 136
(br 172
(br 194
(k 7 11 0x6083e15e7eeede10350dffcc1768861b03a207ab041a218afb56c43868854515aa8e6035ffc3f281435b01efc20083dea4af1569cd0fc552152c45285215bd53c4232b8e685e703c544232b8fc80f7232bc0cf84629429ce45bb677b)
(br 206
(k 7 10 0x21c025657b4842dff182ffcfa8d9885cb0085117b3694f1a41fed02442a2827dfc2a880f1869c14586fdb03a2002579a6687a836d9804afb56c0f01ccb0f0310366012b0dac74f097b)
(k 7 13 0x7e640965a8ce88ffcd12cce0ba7bd99802085463fc25bd87b06b7ee89fc8d18f16a8fc090232c9f07aaa5ae03aa4f7511ecda19dc213d581990fb1b46d19843d181371033257091c6da08b52e34f330a3c60bd490e04071407d3fc2430490e6d678919a661ec89cd1f99f010a33f666a0498f9602b552b02094ff667254bb1fd3b370ae5ea36d48485285cb7b1f7)))
(br 122
(k 7 9 0x36485d13949f257a17440489a153c2f5128a50ab61b02429a41b9fbe8814aac2885ad69cd2fc0ff04d0b029e10cdc3733c2e68699807fa54d4216b52cbf55156907c442dfb4a7885ed5bb3)
(br 182
(k 7 11 0x121b8ae63097fb0510d833b0777e5918d34e705c3fe542b34851739d86c1b382b348ce2fdcf062385e54ec3734144342409668c6850d67017678941964edec731ccbe602614353c44303dcc850d6708e1fb8345e5447078095513e50c360cec9ccc4f838e7b203f6407fa5b99382b09dcc1c12aa3b44e56365565f327735bb3)
(br 157
(k 7 11 0x7f2408cd2c330fb13af667d98cdbc33c08cc65b3d9a6b98452709e0434e6d984e68c086d788e03b1fd0f317ea3948408fb9351f9c2d878341fc92a3b1859810cd148e19b780848238fb8d2669603d9c47099d3b41f7268fd0a4e09e1267297b0d65)
(br 127
(k 8 12 0x6600c0a580d07667810b27666964e0669034128a83481272b5b0954b269384b953304e9b66e61448c5702545c44a0ad44093fd9c8012b572d4e64b3e258a22ca58788a21f615c2404c092a66038a12e54b604ce8aa784e25008c82d93958a213ab8124a1a76f604ecf1500a4e3ee1d99a589e3f31a426374b9d09e1feed09f7626a0c67622794bd83ee8320c0ca58fbbfc80fb3b33270d65)
(br 117
(k 8 13 0x271f70aa05ec47954b1ef34b63184ce3f39495c1295dec0c344501c6f366398e46ae32f1c66b3c348ca431d2d9af62a4c6f61a06a22395c472b9f8ae3f1b8c6538e1351c552b2042be2a7b869186f7b0c7334b0d039d13c08dee0419a88337b15954b166e655006296701c5272f79a2695427d6b284fcd0cc1e296f73a0a5ed6c2c8789bc03fd3506f69ee00c9c573141f696f6663153c33078a5852b643810d01)
(k 7 11 0x86069ec07d934171581272b015011b9389537009986e33496ce060095bd81f6254ac540a93bdad82fea7cc528938fb9063395ce7251f74f70307393e2c19bc2144b297f97b0be6d70dd2dfe49c7dd944b1ec7b1649c7dcfe42552c9c25b2bd87d9986eaf0fd0cc507d89ee3f23f9006540c0998ba2060fba1c7a86eaf3150c27b453dd0695035f9810d3b)))))))
(br 116
(br 157
(br 112
(k 6 9 0x1fe3829130c329bf3fad06fc729090528e0a6fc5e1401534df9609d10fe42a59990ad70de981e851fb5c19048d8fb85f664848364fbf150a433014d27)
(br 92
(k 6 10 0x33cc601e390ab2318ece785170f67e850067e0bc2bf9e58164a5cc76265f61ecc72c85d040c3f804ccde05c0624fc61018e6522656964cf008b8d729478567005926391ca9592909)
(k 7 12 0x429ec718a8c9051f7056cc13a844d0a139f96a05c3c58a1f7297b334b142ce69284456491c9cfc0a6ff45da07c53ecc470d93c290a413982641a10f515a55209f99e0c84b66c61d80898b300da826152f4c379644c130a61489379f87644b18d27e61ece6490a238de470f356a59484ce8cb1fb50acc04b2c7dc0f74d7b0b)))
(br 112
(k 7 11 0x17f0a17dc3b440b29e261e4e06c9c0d9bd7f66078c853969e5f22d412c4ced6a7ee6b86ebf7f1b270070e078990e1d864a335d98997d8b58502f1013f01d681e277e0a44c253c546983c5fe41fe35c97a634ec41de9a59fb84b1f7598fe4bd31b2721)
(br 172
(k 8 12 0x1f7085372c13a2137441eeffe3f60341ee154fb31ae4f0d15c6d992f9196370d0f7027a20488c4ada99aa8ad08d54aa0c3ec2c40906a7d499a68c905d32df65ea1936a0912d1e61a6627a6d484f0f1bf4be64db52c437843c44c91299b50454d5f90d67035ae6e4c8995f907b99e58247dc8519296520f0014f290912d3e0deb7e0f54f0f11540f54f2cc024a8bb1d2ccc0f141876c933b1b5157b)
(br 92
(k 7 12 0x299d0fc52dfacb3a41f7099f98ee75fcaa40252761f8235137b24a68c4f09456dfa0cf686f460ae272c3c04c529e1fa3709e8227148d70ace07e9e5f60fd0829ece1e0085f606c5c66ce7e430cc1f74f713df4ea4a10872a0fb273dc19d82cb3d48048a32e7c0fd4f09c64107b7442920a789d9c3c1fb7681fa21f9ce52f60b2672a1913d5cf064e765f2060f7)
(br 127
(k 7 12 0x3d80107dc17332f90303c484cf13cf652164cc87098766e2e4e2a960b29e0b9da581fd49c5d2ed45fe884f3870322e1dac899384f410f503032096d654e6cb17e26373b2721d312c094f08720a787e8209f9a7b3800a78ec3f47f1053c13c9e1cd2413f3672f90307620a787e84e139f9b389ed112c9ed413b389e2c9da589876f62a03fcf7a2698fccb34b27219d)
(k 7 12 0x7e0fd2c04290454f50aa9f83f32c049c874c29047d2259484f50aa9ecfc543252ca47e433a324a41f70303c4843f324a437051507e37270147f6a68a8407e99e1d0a219b938181be486e364e425087ae9841e919cfc672901320a787e8dc2703d53d9ce91f86f4b297b5f90af12992108a2291f484f3f31bd92965205c469e13c3d4b34b7b0667e64b273f159da3))))))
(br 106
(br 108
(br 112
(k 6 11 0x2984a298cd483053c4cbec28f28bdefc6e52159465a8b8982a991042a335a1e1375c2a1b928580fb9353fc16cb078c3996593980faea60fb83e1e2420df5c37871505)
(k 8 13 0x6401d5b38b5038587c1e6e099cdde0c81ebf22d83c54ac00cc8648c0f03c646e4a598262b7fb0ccecd6c404b8b6bb385da80b33296ce0746072fc6e1b8a6dea9e21bcf86e7619025d59329ffae06ce1a0060c37008593670c3828fc29460f668cf3a07e99cd43b49627cd5b381868d5830295a1e3e820383c07e99d4c340f01fabf135b03dc0fd530def055b3d1a59379a5f83f43faa9564d4f91cabe296ce1a06428bec1fa2d8769f7e3703dc4f01670ce9ec1871f29))
(br 172
(br 206
(k 7 10 0x19a4fd13fb47794abc2d416bd0afe796608565ad7e68af018b15f3225ed0fd305164c897b40192d0b38a12f3608579a0ea84030ee6a7e86a237583a1d91a1664cd6896c97b4dc006147c3a07e895e2149f5a3b9a00e03d6118fe640f7008286587bc0b8d661f814afeb013ff5bbf)
(k 8 12 0x401e703de0cd407b9a83ea20a599280f70159cc84c87880a3ee4dcb07e8030fcc8959c26435ebbf01006071592d981ee35288420f7050fc073396268061f9912b39ffd481f6085474c371f70841ee9a1a79a420fb9343de6427b807a76607b9b92eb80fb5107c1ee9a0043dcd41fcdb96a603a9b9607ca50a0a2bee178fb1d37210dc3dc14850be474a11f09a1e22689a0ea14074dffd664214abc2280c287bcc8018bd981d8b95c84030f73725e1))
(br 180
(k 7 11 0x1d0786fa31343cbe4a30bf4b4f6687817b52fd3c7413156fd6c544f8647467144037eb6420336394a398e0a9f80b78464731928de1474f5c8218d4534ed3343a5bbf1505532fc3f1812286382ea29fe4b0628948290e89e83321b928789f51051bf9fd307fa824385cc6a29a0f890b9a4f16c9fda0fc47d43e201bf15051f)
(br 92
(k 6 8 0xfe064fdc3fc0f72987fb457a9882290de140c0cc28fe685f207fa9829bfc8fd83fdcc2f907b8850357a987f34cc0f7298af5b1f81)
(k 8 10 0x7e0f4185f21503e64a1050114c1e0f83e646ae6a841564ed264c79a3228c1e960fc80a439a1d143aa418153c7c07a581e01abd4f3453108563f00a035e2ab61084bad2796c547427cb56b5424281ee02808ff4a53c12c7c41ee52b63f7f02508339a1f82a1f3a008a79607ac9a8323a2c8339a57d08f81e29e694229e6e980f53508a79a6a0ab34740f148278e8a50b5b9aa11fbf33)))))
(br 101
(br 166
(k 8 12 0x3c00c243c3d4e609f22a560487ad84b2b27e4009d98d2c3c00908d8e9383a73508015174b4f0f0017f259483c6c749ccc5304e8231ad878271d1b0a6015b6fb30ff23f607b94c9c0f17c802a61fa109a36906676326bfcf681ee00a98be49f4c5305c3c8307b8d802536fb30d284e73780815a107dc2bce41855bcec00a687dd4227c05bd4c53258024b150055c8205cfc4940b9295c8203f24f3237153b0f7b)
(br 176
(k 7 11 0x1cc0f5a101d804556efe04d16c87450ce8d4811d8b33104298ea780a0f0085f931b6af7b45305406fd6ecc2531d5ca115d3cbe430bbd1c31f8481591fd01530b201530f70d0023b1be4d59c6704a0809632531506ae076ce096320d5c830756404541ee01e6e72930853de8e0ec7f49f0f701537b)
(br 186
(k 8 11 0x9a1501094820f8045c55adc1d083c3711c24739a80f1bd8969d2841fb5083ee4d7b5f907b868d560bd83dcd40d04d0ff0d4f01e2e45c1d080a27a2e0c1ef63e661ec7dc3b008aa74c103ec9af60f70d012f605406fd6c4e8043c43ee2fc1b529a2120c4da95f922d7e2a3f024c90611e2423b3c18057e4238087b9a9826707ba6800f1a0744815b00256f60bcc7e4554f713dc5c4f83a1150b)
(br 181
(k 7 11 0x42508a91c4d16c71a7d9d87c3f4f158103e2e0fc4021e20fe9cc9529a0b64e074fdd3e04540f707c949a13cb7022b7f660151f810102a561e02a3381171038ec6015359142660f71084e0749cac0ed2c9c3c1d1b0d4161fa11537)
(k 7 10 0x2d942a6285c47c030f01a06589ec0743061ec7c199422ae2833b05f92f570999422a161a225938ad081f333fbd879b8ef0186c8e6a23a982a0553c6c15810b204570cc371f88a8bda899612b82a2e034f1322bde1f660583cc0b3711ca431b1d5c47292304729635308e52314555c0f3ef0f31cc7570ec520b07cc836a1630309)))))
(br 91
(br 176
(k 8 13 0x16c3a5f82097c8573502008025f2008ae9c58821db30045f21a0606800d9ad9a87b9b21d3983a150c7150022ade2b77f026c9cc3abf331cc4f1d00477a3806fd6ecc39d98814720406ff45b2f935dc20feacbf86a981e0f719d4c0d09f01675bef0826a07e99d7e9607e99d7f9a07e8977e29b3868180218f1dce209560d27b380afc9cec719c04542397a800cfb3aca98481a45b34157f31d2c246e278a29615bf1d7b)
(k 7 10 0x7932170d031ec273d81c18a6018d8a68e0541733215fc0d444c8187d981d1ec7f84361fc7c341f0f370ef031087b1c2fcd4b1c1b536331c7631d9a0c8c639086639cbd4861fea68e123d83dcc8a9d81ee03eef6bf2760fb9354c3421084740081d18023306a98d81f055ec04cf1642e02a79233504b60556c3a4e17c87ca61a259044a157b0f19))
(k 8 12 0xe9cc336154c1f8087b8687393414739d83e64c901210c91d05324054c9f4c0054dbecc0f7030ac869fa99423e66158a70a14c5327d303ccc640a2b62a162882c0a3e42a983ecc0f10cc6a6121436a2e308a161287bc5c7c3b2883d02b32642c841ee6e15607522147dc401bda142c01ec878560fc28161f7b8301ee641428a60f7b1901c1e31a981e0b1045e20d8303098b25))))))
(br 180
(br 102
(br 136
(k 8 11 0x1b3db0a3781b6c59fb604aa06bdaea339d4ffc97567689ef2cb2709134ab1e764aa5a9b3db626a0595676ecb69548c571b281211f13781ea58aadecab2c767b5b49455b643d41f1708dc233080797b6143692f4c4090902516d150920a288ba6872a88bb64d49cac268d7344b1d4449a2f981379ab350f50643f91bc6f2f3756d02ecf9508db5341bdd4f2de66e8592ada6bda1d5b5a61b60534d912eac515f3352773)
(br 166
(k 7 13 0x3bf54e60890e6b56263b43c409a087c41d30adb82844cf66a1e60adde261e35673010854aed5d437d5ddf2287132707c571043f321e2353fd0f1ec5f1f15ca53500f363531103abe2aea0a8ad631117faa5f1f0043df0d143dc395dde04774ef0f50d5eeac07b9a835cc1144a94da0f501e622c736f086d293be964c17ce99b58c004a47fbe008889f056d155f6f)
(br 151
(br 178
(k 6 8 0x9c6dcc510d97e06c14dca47412005bfc693ad583b1be92b09c092920856a3054ec741702a3e26def250f)
(k 8 11 0x1d778de561e4520f1d0f2bf1b13958a85215d29422aaa03dbc6feb0eb02518edbdb46f4d3a41e39bbd649d06cd5bc353bdd1b46a0bbac9b22368d5bc37b68de6a774a03c24410ec8c079281b7f3bb51d1dbd237bc84e1e565fd08a898239bc744737b9898dfde2385fa0177b784a98129fc905bc81289bcd22fbf8a8de37a590403f64bede3f9d8af58fe2fb48795f6f357b))
(br 161
(br 178
(k 6 9 0x1e3c2ea69511445e079cc92a6d170f238990ff03c5d4d23607944293643c61778dcc83b1b0ad44370f1715)
(k 8 12 0x3783a3189954541ee1a4d91f5f907f9d0ff08ca2455f537ef9763088ec6fe6f533bcc61ee2b8a20ff81ee9f61dc18dcc86f296315350c65f33f91a81e5f506e3aaf0f71840963537514da42fd7781eec6de036d90b02cc8292fd365848c29c1876490563014810b0ec3c5c55b43506af607a041ab1b789ef80a45058d43dc41878845e91483c3cc5f079b64d47c3685edc791483f645122aa88a6f5f15eb))
(br 106
(k 8 13 0x292fe143a362f9dabf1b150462a47042367fa9a15672dfa0b2a6210f1750b2a90f108d9d3429428746c5f3b57e362ada3180b11f183651a906c54ffc3f14815176585f09a829afea68dfa752686db45f2886cd432cbcd7c55bc29a944528eeca86c1118d645117150b2a6510886ced0bcd7d7e2ada01f3924845d44728a6822972a1517e3a36420a1a854730be2b020fa89bca452a68d4557797c542a97c547e141112534511f18cd4bf15afeb)
(br 101
(k 8 11 0x888ff4115f50463b1b08c173b811501b4087890222ea0da0454846305cc70217a3a680ae50ee94072af948c2920854ab878854426d3fd0f06da911047529a03c7b57e2b03d6118579d008821e610603b25f15eb14aae77ac8ae2a2f4473ac69a1dbbc0783b29a59f0b2d9519491afc80a1dd7af42f5191b1b68b21514a6d5f94afc97fde0547d54a02274bebbe0058f3e7ba2f8a8bead30b33e7ba15a563356f)
(k 6 8 0x1a86caf366fcaf0eaf8a841590a815d9399a82a9aa61ce142cb997e3b122ce387b8ed66a6902efab06acfb2046da35ed082da35ab5f7b)))))))
(br 120
(br 101
(br 182
(k 6 10 0xe7620786e233643d5cc63998c0c9455ea9d43f8d9cc349f6a9fce64e3200f34b0d2fdd455a7e8fe1aaa1f21b2961a5fba8ab4fd07a82f54b2bdfc3555befac6e935b2730d6f)
(br 166
(k 7 11 0xf8b7d8b703c6ac1f23e200f171514c45bec19878143e49d2c110edbc7f2787c82f2c715bec1797c8ffba1f36e15c3b1705fde1e21794c45bec4b27b74ef2587e9e5f217c4fc4f037f0f92714c7f16f7328c0f93b1b0d354015fdcfe3e23f8687f0d0f9b71f)
(br 158
(k 6 11 0x761a490595e078a607c83ccec34274905b2cc8925285457bd3b03be90d2491c98730d6f0920f96e77d35218cec3f063bc77321e1b45515990b25)
(k 8 12 0xa53b9337824ba8283cc37d88de9e2a5192416369a2053f41fb71761a410f30937e0775e1e61aea0f9241f9501ea3e179a482e162a0f82cbd578761e61a1f2abd6759bc154eb4cd36f0f51544d154553cea163ac4e65413ac37d9987a80a332732aa85d8193baa4812b7f97666fe07636058edd6058bc990b9d9987cbfaa82bd3fdd2aa6f57f7500c07e80c8c4a5ea1f866ab7603e53e49ce9414f00f93337b18ca02efb10d6d))))
(br 106
(k 6 8 0x670fc37cf364d6c429f796a1f3703f5a5a97e3e0f670325124350647d3f41f2acd5ed0413f57fc23e3a47ec365b519a9fabf07af)
(br 116
(k 8 12 0x2f6d0c812efde4248193d69621b298da1ee09d2cfe3ca7818681da4b6815333f5077d605950ec463600db4bd54fcc50d81b79036764e2a0f71240c0a8342c1b0aa941b5282f3791501092f44a05f29d79e92aa6e07b855ddba8ea0ca5939040c1798581fef9d86846178f982a7692ab0e13c09559d0b1b55daa858298cd68da4ad589d55e40bd35543b1789f29e07e986c5b413e43e49c644f5899e9527c50d7b)
(k 7 11 0x530f8530540c9dd403ec9de6e07ce62a81ae60d7a49fe4e060e1e4061bb2ea4a6c827751bb64540d05e6752b1ba482554a60941c190d8324e0d86a09fc9d01d2427bf00e4e1aea0637b1455eb0767f21dca8c946097f7b93))))
(br 84
(br 166
(br 169
(k 5 7 0x6d1b45474078e8fc730f7c303a221b774032f9d30ab29a63597)
(br 218
(k 8 13 0x4d2ef209a5f4c6a06d130f790ac19a587ca89f3faff9abd800adc5cc61e51817330f9505713a30d8363dca8c64c98c2f6e261ef2ca4c9b40b7df3189808b7133b29b297c9fc18cdabfe0ff0bc173bb71332bd868036d0147c4791f808c71fc8c855480948011510828d80ac309e5f602ea83b2f53d2de44c32814045e3b1b84b1379298704c2ff8be44ea4768aefe11a5898a8570ec04c6265ea298962a21e10267e6bb70f1d)
(br 134
(k 7 12 0xc4f81a0807a5e98341379650fe4119505c421ffb14be74c3ff3500701d3026f27f359f73294660ff002c71fe96544207fe64c6c70af5b4a5f3a6084fe0203dc42a599d30058ea5359f1fc5a9adbcdc67fe2784ffafb7fad004851d8df011ddacccf8a8e806410520e137303b37b50bc0c3c87a8c4d940ff18ea52f910e98c7529acf8799f04d3c137f151d6fb104ca294d45f2211d3fd)
(k 6 10 0x77898489e060a93e6af63a8538a679ab985234c226d5f327898e817950ccda4adb87892a22026972a1d150be4da3f90ab14820ecbe227c489a5e9b2896411074c1ede5971483353fd))))
(br 136
(k 7 9 0x7300a5e45554d0492b1943cea422a14c13a60f510432a78a934328795432878253c3e5e428935d428a05d5cc8223aaa4b680f031624b2b12c0dec5685eeb5792b5511c8a0ff41f21e062c41c6d0f2bd90bc1e67a889675156f2aa8e457335)
(br 116
(br 158
(k 7 10 0x4a8063601a244189cc87c8ad0d03676f2121e51d4c0944c25954b06cb13f93c173b130d1ec19ac84a463b13790f1e47e0ecaa4f3f8719e2a530540c3f5510a88a6214725425210942523130f49)
(br 198
(k 8 11 0x2a0f711c1e421341f21af6004ec1d87c878630d18c7407cb1bca38981781868ab03238421e92018eba8288e8893f02a487b8417901f29f21a0be43e4740c3c81f29f21a9d7b01ef24921c263a2a9e04c3e4015343469a080a9af25e3c8483f08415440552a3a4aa946078aa7e73a0269f33ea2146e06fe09aa86876518ec4de46e87c9ba210f1004762a04d3c2f989bcb5c370f35f65f3137f9f11d1b)
(k 7 9 0x7c811057524c02a394555342743a9eb210e03914f510871d4f45144950f92115026550d04de49f04d3c740903d2c2f934c22fe589fc42948a20a973e3a4204a421f98ada8793713e140c9f398156f34f1304c5e09559d1b)))
(br 151
(k 8 11 0xe93c23c51cc477f350730e908d892289d8a2478a01877ba53350ff1341b6d3650600d4c8f14030761fba07a9856419dd29a9983709b981b1304c3c745283bba26212a958da35084ff462ee8860406e28833b350343adaa20774ada249081f3a0e924767fa28d6476663606ea3f8fdc1d4f03a7620ac9fe8fe159fe8b13a8e9fb8f6368ea7a88f65893cea3b020ffb219a081806130940f3bb51d1b15)
(k 8 15 0x4492ea1b21102421b1501e292249fe849755f50bc07b9787c8b2926603676f24906c7455b44f628e67f35069cc908d849130ec7f492907e28aa4f90e55a037f350ff0362a803a93c8760a0185c3c4c490ec343a521f2da29e28231d949a99882d90e8792b0243a36209de4f7b08c743c4c0e8783a36522a13fc0c3fd11e54846cca876530d13ee6938a0283d3a39824531d8bc0c3402b981e069207883e45f5111d6d0ac8a0f1140f517a87819a85604a081fb23f81eda4f1d157525)))))
(br 108
(br 166
(k 7 12 0x1a8693daa1ad5879adc35730d4ff406888d5140821a1f0eb482f0d0f874be75c33209aa291f354746a1e63343e028eb4af820878bde41d852952f9f0d04b223e1db70f909f3b178330ee7c3cc62cfb9bc84fa98a54ccf9d87986fd9f730d3f91cdae3a3fb54be01ee1e69f7917d49f3f90d73356f)
(br 182
(k 8 14 0x238b14d02fab6a7e7d49fdd795f0594b0d7308ead3fa7cecb79d64f9079672fd2658e1e6de39bac9f26c9cdbca437818251d99c34241eff26759b27fa3f89f3d61f21cc4a668e1cc343faf5be45f1531c3dc1f525793541e63cafa0b7898826a8ce9ad92c5aae6f223824792f88bf07392b559717cb5ab03faa3741e3aa9a1fdaf9cf34b100eac07ea5b98686692c3e6d4ad0705d96030d5569)
(br 158
(k 7 10 0x9f0d0cc3b9f793f9290a6f20f0580487d45fcde524a378198533ef2de0ed45fcfe47f959307c4602e6614338583fb9b38687ca453078523e368592b48530782de44f808261e5301e73e764f93473330b0d65)
(br 198
(k 7 10 0x25d7fe7c3e42c04cb85ecaf2105a41d9fab944d2f650d2744d0a85815930ae5cca14882265e8773e7f2def2348e81287c99863296f082257fb1d956d711690a43b610265ee1faca1b62378011301e29a5eca07a84a7f2fd23ca8eb4ba08049fa81a1fa82de0bccc32a5cd21fa821f33a32a7cbf330899f5654d03d4d72adf8a858296f0a426fe691d4f)
(k 7 9 0x9456a895a1d8be7c3e7ac23b288a47974d02f4d9702f4d790bc359448a7c441f227e75bc1301fa1794d1c3595353c3cc0f35da44eb783e3f3694d025b36d5a42c12aa0f82c0b9f02c131f7f0161e227e87d041f05cf87ea4437898de0fd07645a40b654d4f15)))))
(br 114
(br 165
(k 7 13 0xdc0f0e8d41dd400bcd02d3c0c1c0f3775252c40183928764c5dc3b28c51aa95540b0e908ce06d203e40b24bab681e3221de42541fb5d4aa3cec9acb89e5502c9207a8eba90e628d51cc5810d5bc0e8c9946de41907ca04de70d786a191d0d13)
(br 183
(br 182
(k 6 10 0x6c9492a4cea1ff65a4250f71a55407abb5d4418ff0c830fd0d01a1299fb5bde44c3353f55417985e3e7daea5583d413ed7997)
(k 8 12 0x4985e0a4985e0aaa9a0985e33a9ba8972f551087982537ce83dc05ba908d8293484aeaa60f705eeea3c8753c4c07abacb802ba9083a1ee03e4cc2794b780ad2499bc4aeaa604924f32e7ea498241988c4a7ea49894bdd7c49f0b8cc2fd25c31b33e175e896243f43f9013534ba78f20d550f90f226362152424979bc90a27898684a6f1d757f6d09410a482d543ca482c4c3cb2a4c6c8680e13796f05123292553c5))
(br 75
(br 201
(k 6 11 0x148683b17927ac69108d80b9d94ca41325c51daea5504c34d52ced06cd90e05e576f792f417179486899ff81a035d5b40d1b034178a2ec6f290d35d9)
(k 8 12 0x1798cd0de2756f212f620fb29fa026f356ca0d87a80e691fd6aeb130a4fecbb0de277a0c876de520a41c2f513254f30d334490139fab04cbcde59407b94c1ab786c4de465554fd026f22498a1b792f33ac321e23a9af688a510ea4a191b0f5e3042ca2bf1c8a4f1970323597329a66401b48693557cb9c8a6289786a8a59c3059c3038fa8ce07a9144df8e52348138e1183c98062983f6428949db2e6907252fd))
(br 66
(br 210
(k 7 10 0x6506825074643d4ca02894a9708c868190f5006321a656fb1b3ac1d17b6b140d35013250d035946c3e4528bc42ea07c92e6506bab684b8a4ba4cd403108da884fd32bc87404dd5b46a70b5c6413c50d6f)
(k 8 13 0x3ea6b1284a49c3825c51ab487c84c8144a162f6d0424b8a129aa881287cb6822324b894d5141a67e60798e9fc8c842b7ca98bc0f93a8eb686f967a9e29da1283dc34d5bcc707b92605928d2da349a86a3206075d4846cc51a9a60f3108d46534b68d81106f4c1e2da4b8ecd5441b25cd5141d69bad3a69a743a1e63c8343ada4e9c61e66ade178843606c26764c85c2c2900c94bc07bb78eb68a605898762521c50f2d94fd1d7b469498dee1130d350f989))
(k 8 12 0xf51d4aa07c86cdef25e621c26ea06cde26f227e994655155ab00f7294bbc8510f57512ea2aa27eb4e681ebb20a4c33230ab80427899a40c0097ab5c6f590f700325510d46d191e715bd4c3406879826f20325c060798e406c2dea069a44c8bc1ee530a0f3322f29018985fb750681ee9779873ff0063a908d8de210a54f140f74b9aa58d20f8a7ebb442a98d2061b36298064a690def22697d989)))))
(br 112
(br 166
(k 7 9 0x2b6e1074c531103fad5f154507f0f317ceb8fe9156afb785f2150be42a7ea01ee022fa997c80220af8ad697e0d21f5cbefe1f20ec022a0087b90e00d68180fd97c83f6fe1a0a8021f217c856440f03e406b7b40f0f5131b)
(k 8 11 0x1ee932b5bc1fb0be41fb15ad6524c0fdb285ff9f104c3d5bc3cc328183dcad23a44de263616459893f51a46f13910469302c160400d3cd954401b2a287e29d28b7d68aa68ca6f0fd4fe1961e446f50d846bf5a2a6b9ae4a5681e4cd2a6428940f98a6b50a87650f71fc51ad35cad752501c83261fc5f5fd6c285f70eca76afda40c911bcbf15ad1bc470bdbe7c5344d07c81f248c08adb8879101e0607ac3986b7541fc341ea66244be5940f56f03d41da7d96f22aded151b136d))
(br 116
(k 7 12 0x33c5ead00b030064a576ad20a554550348d7a1fa83f4a6d43c834298f980cfd5ca8204a8ca6b4fc07ab88e5244a446f56a83f6079a5d587c89d4d6f07f48979bc8dda8bd124a6c6012f107e80c4b3b5e4a6b44c03492ab765699c0d0fd2903492830e07c497a604ce8078d5ba858975123a482ff48a47ec14a9912067eaad0bf8a1b7f0d85)
(k 8 11 0x13f44c3f0f86829854984fd5f95cb81a07c937e0d2b0346c2b04a389aa801c53da2a868984826973f0539a099d59a1ea007e84a894979af89d2906f796d130261bad0fba80d89e98cf681913064a4340d04b1163db6a5ac296a129054fbc0a50b2a962fc54339a6297e2a160677af885eb2fd6e216fd542f35f0172302c094423454d150461f24288c545f50fc4543f10f925c51f69))))))))
(br 186
(br 102
(br 124
(br 106
(k 7 10 0x3f0dc9b1798992986e13380de1ef2fc1a02f1013ff0f7753f2acfe2f8bb6fc4ca44d1a8544d8fa87fe66cdbf87685aac5272023f0a0f8020387b9a8252480e1ee7ff5203956cd5fe188bd2c607efedc3a979b343f07caa0f707bf15af)
(k 7 12 0xc35e092506a1f451c242af0492ba9760f703f63e320735e2a0bcd56ed752107e2a1ee107b57e0df84c756f6de523d8dc748de527fe1326558e91487f8523f655c08682f8dff28ffc21f8804252f0580387ba4403bedd35391e41fb1fff2b86ad1c31b86ac1a8ee4fa4af1057af6f2179883da31d581ee67bf290edde632b835bf013f6f13))
(br 108
(k 7 10 0xdd5d88c0925025041f06acfde2a84bf879350aa6a4ddd84cb86ed20c824007948cab6c9a97a8dea1bb1e5421fbd01fff0d587e9d272d5b3824097941130ab0fd339577e263701fa79ab13ccd65b9d9f8aa1c906af8437808c203f5bcffced9fbc4d1c7da37dfdb9544b0359220a7c6a256f3ffab0929)
(br 172
(br 101
(k 7 11 0x248fd8012b0a79fb42f903dd36840357f53604811bc0f135bf03c43060c3c4d7b78c7904804a14d0f53bc07024a79c5083d9c5c35aa7943507e8388e6f1be04a404bd4791ce017350b389a60b98021a004ac3573ed49e100095dfa8554a1d915ed9bf8115)
(k 7 12 0x54bf2110c3dc1b8b82ac21cc5c73617503dcde524a07d8d435ed01700aa9adf82a87d8e60ff40f78ffbf553507caf4287ba69ffd4873290aa1b0bc22fd34c115e579fff1dfaa8ab4815aa9cf344d39f684d2b09a1c809597a9187e0084dd8e604d589a816686813da5212c730bcd3734fdc810d01f6158103535b273ed8597))
(br 92
(br 204
(k 6 9 0x1bca4d2c107b8016f0248714a481f5df01230a42487dd281f7ba76261da9adead9047261334d58f82920a183fb20a4244143ab97)
(k 8 14 0x398e612cfcc6aab4a03f5673190fc730f717d41e74a923f604e952e17d43f295a512eff21e610e5c115ce6a0497df9ef86e090d466943c6adb207bb9f681324d577c1ee2bc4e96845f92d540c87995eebf4dab0ab7e06bbe9a268d5fe4647ec6c92e9a7e609a080489978643c4190643c4134b92e13ab4d32f64e66bda01e356d91f1cc3dc1a83c47f717f6bdd36ae5c0788f83ec2f4d10b2e693555cd24c555dabd7a4113a1dd))
(k 8 13 0x2600492271fe09226212b006bc24afe8025fd0f1ab750861ee9a08569a93964c86bfa3e1084caf14cf881301d91504ce652a684bb20c8fd8764b9b93e21201e3565e1ceacd4678c2f0d2972b0d5cc1f054ec7304e84d60ca34d670e6ea290ac3e73690ec6b2e6e0abdf134b95a84e6920864c73948990a3539c8ce72997090d21e2209426a0f8c773efb754a6a1e3561ce467e273914bd34084bdd4c1357319ed11)))))
(br 120
(br 166
(k 7 11 0x2508ca8e692350972a1984524753510435111cccc20a78e666248d446943526841df12c3e6dce7ba1a26374343286db8071246a261ae6065b96e66106ac447c1a87984adf07c1a2e05e1b7a2507d043e6dc4f4d7b)
(br 86
(k 7 13 0x3ece00627561204eace69209815490fc0df803cf3fd55243c87c37ea45eb066a1788d23f1fb4955331243f03160bcd5ed203f5355624c586bda26165daf44a01ee021fa09155244c343c9243cc0f702c0d34e60252c1a17905e4231043f7c60fd99a495e2f50b5565)
(br 94
(br 116
(k 7 9 0xfcf21f60548e8c528fcec4145011159d23090fd96090bd3f0fb792f02a762ad042a4601e682760a91f18052f17e48c47f83ee94eccd244d03e49b2a094bd40b998955f5205eed5fc21f65d8bcc2f3af150b)
(k 7 11 0x370b033492b19f64097b8b03e49231c64f77b0950fb24a8998922277260462a33493d84a24d785b48046223e35090546a15c3cc1f63533498b06afe0fde54924f0d4af498b03ec6afe6620976413ff12cff3e1fd24135e221a2480101a4d48711287d9346a1ea08c3f5de39dfcc0c4d1a8086e2e5ea39c350149e102eef00a1c7ee5e613ddfc3d4670480203498b150b13))
(k 7 13 0x1b26cc59a2d90f7a205ea03b273112014a99b75c4352c4c0176bb296d26a07d816490f90ca169a19c34f249410097b9301af601a0b281f1db384620ab8484620aba4898798161e596dc7b2553a088f92416269fa01626f6e22a9e43))))
(br 108
(br 166
(k 7 11 0x134ae16e964dbb2dc0d4d41104792443534043c4c87dc3ec2fe696ef25b8687c9d896411fcbf41e41a1f60687cdb84f0d4d9f082f20cdba9a730d892f09601e8227aa1e634af83ee911e4ab07ca0f1db873a0bc8a4d29a3e374349671812975607a5c208789ea891dd4d0521a69304f3aae61c6d507695f35)
(br 94
(k 7 11 0xc24090251ca4118480fd3fcf8510d890364409473b93176850719c350bdc5e4ac0fd11447361e4d55c4729099702c41071068c7794a14821ad20fb8027ea708542f50d0b03f41a1f8ade4bc43dd81fa034107e7ea1d93e161faad29a308b76411299247290965)
(br 78
(br 206
(k 6 9 0xbe710b228463b18e012f14b85cf8e25f7f2bec9fa5ba5a541c4ee24451c4ef8e749f118f89f4d1a57c13710b0fd094e23484c7c710b91)
(k 8 13 0x2f988a3b37a0bc81f60f90b13a46451342cfe5fa066f20d2f03e407c905e4fd40fb07c81a821fa762685c48160f048130772812521a0a43ec1994af43e49a04cbc7609417947134410d03ec1f24d0b910bc2909812ca0bc265cfd40a4ce973a12ca5e45dbc86f09290d04c7dfc0f505b97822766f29094b05e13f594eca4134b89faca82f217a9045b9791276521a044ec5e9d88c4c7c3f4209da5c1f13910f3))
(k 8 15 0xe3517900ae541f666e37989294ce0224d4467ad097125c0b1318dc2d29a099a2796f2283ff07695f0040124e240c930912e1bca64c244b8532613561e61e624974980b2f64890a5960586f29e389790127ea14a5cd21fa3c8521aff2ae69641a2448ee83e0f04bf833f1afc8df4a37eec5c99165d99de4832e03fcef20497af25612266e3790f01282419283ddbc0f0480fdd145b041c1353e52e822f9cef5e51c4c45b36145f4169d535))))
(br 114
(br 182
(k 8 13 0xc819cd0fdcf81ee134704d5f2220dd4690fba0d541fe07ee2522ff207ee7ccd9104caa8fbabe244050666c4922323f8a5893ff8fd88e1fe1bf4fe3fc4a440c190f71a5573434cca50647ec24a39bb2252c4f68881a4bc580137d90e7c3ccbc482489d2a5dffc7ec348188e263ccbf684fa2494e169031124a70b4d28914491c3c40f14997cd0b069d50103cf312830c89203d5d40fc119110d20622494e169a520d1203f77dbb9e13fce03a3ef87881fa04a3d28985813473356a07695fe3)
(br 86
(br 172
(k 6 10 0x811ba2204e248e5eadf6022491fb8904e46a407ee2522066e83e69443c20debf206378124911a5e301ea047078cfdc09b7f80f505d4bc6261e3da02e1e20b87c92e6ca8032543)
(k 8 11 0x4d1c08cac88ca5f195e4bc3b378ca7917f347e40943d444255f0dd96542f995fc159b84c3f432aa902423c89a3ce84803ed13a07160954bc13727485943c132440c5d818794a2f55c2385ca4944c1fb1021fa098fdc4a440cec2524401928983f6abbe1f99619330899abe1ee5e1a0474bc601c274a21ed03d5bea50ed223fcf88e1fe0ed4aab9a66810d14429690fc7113475f0d255a52143dc7f9216549))
(br 118
(k 4 8 0x3f589033b17948684d970b)
(k 8 12 0x4b8df3a4b878130d0357cc81198452cec0fd943dc7913044672e5e4b8290d13490121a248792fce8333b496fd0fb1da4905836be43e40692444498105a6b6a78092f088110d490161e21f708ca81fb0d0585e11195241fb8687ee9107eb2caa5c7f8657909f7f93b03fcbc34198680f31fb6549335c6161f2334bc33492a42d3432a28ca07f869d85f0d0be1a1fecd1978cbc03fd9a661a108d246be1183fc3f6ca921f6aa02312910d1221a1a52408a48911708bfc86b7e87d82f0d03f22233494d19))))
(br 118
(k 5 7 0x8504a3e6e0dc7d037e04dbf85970b25c340d65)
(br 182
(k 7 12 0x12681fe103f713552b14aaad221c2489a4cacd2ab166c869981f04f6838818dc13db1249111b24a07eed9e3712fc011fb768789344c1278cbf9555003c617e920aa7c078cffc5faaf0878935a42c4280c95260a59309471309107af695f)
(k 8 13 0x5b2a6806654122c125f026562fc28f89617c3505943cc2162c7c04f688842a6b48596eca429a57c553c2f8be222f87c8ca9a1607b9b25f030d17c5f65490ca5f9d03b5f030d091bf810788ab091126826be3e1e60161e3da0343c6ac0b32a68030dd904c06d7b4afca871ed07e044d38b642cca1b84cd2be2aea03b17f187ca58e30f94912fc671b34ff4134b8798f83f160887ee1f24d3680f16902438a14ac4caf69e3150b24c26335342ad2be5192447130151fb49876555)))))))
(br 120
(br 198
(br 177
(br 101
(k 8 13 0x49ee87e2a1fa9a94195ba05460c8b9b27152a056ebe20224d5429a9527844c83cdb34a0b070160e6c869b816815ba8db2021d21aca25034645c3f41f83d27be2c99c0d41555240f919dd03cb62aa48ac383249093c23f1bda841e11fad8830589267a502f0849bb579f84e0cd89b8684e252087f784e70976b21613c7c465550649c3d403d5049c458de884e8b32aa8ed13ddbaa48750fd688aa0f5272ec82274f0649207ed791606d3f7a44955bb0dc248679c4f90f9e9277f0d03)
(k 8 11 0x3309266ea6c81fa61024921903070ac5330838490703751840a30d28c2308145437a55529e1928371504554a609d770e3701ea0d3941032ec7f68b16c190d1bc2af272f7260dcb26a58abc2c7b5b690fc12b09b86e271e6dc371b1503e42247d87e376fb0df3c2c57858a8370ba5550bb550b35cb12704554341ff9bbcbd8550b2483788cd9d046ef20fd0f762aa09da4f9270d0365))
(br 183
(k 6 10 0x4a04b280f593bcbc2482858b6248041c6377878c6134a264989407825953c07af8c08133f84b181fdef60493f650044c341f8987ed2b61ee498c6ef25094e6ef6f53)
(k 7 12 0x21624ac8b60b6901eb204d3c13730b650cf6704d242c9406d192402a4898c81988b28032600d2402320ccb622008c9180c9f887a8c190117db95e1ce6407cda9cccd944a88903256974c939e254dc1201a488928580f1cf9cc2ef1cf322303253504a129f899fa61e11d18f25e03dc13a5cf0ce4d2c89918a5cf184078e4a16398b24ddf356f91)))
(br 204
(k 7 9 0x2dd5340b0b63605837151c57af7140b06b89db78150b02a76de0dc058984b7e2928c50aa7c8440548dd534094ef140184cf676e2df260051f13f42ec4545fe7abd6c99378279e249bebc0b25c569)
(br 210
(br 177
(k 7 11 0x3f55df116537824f4cf62b6e02a264a004564ccc3dc983626dee234c133286802cf0b6fc5106de3db48a5491a74b120874bba1183253500f504c9dcf74730db7805cd41f2261a25882f20d6514a0f916cf22abfe0d77f8c3512c3e42bbaf76e07c81ab70db7873139ede47303d4371fbf8d869fc81f20dc9c56540f31d5cc2707e26030d1b493319)
(k 7 11 0x8269200826933e6c603d956462b28921ac492858460503c022491999476e1de2663dd3519044661a9353fc1341e4c35259f309aca00534cd640ad35944a5e0b03c6a0b00ee6efdd0020e0f04ef83dc05e29de6af639a9b7a39260d8162a0f70160d750d8183f029780a118a85aab28de3509c542f1a818de355319cb))
(br 222
(br 166
(k 7 10 0x1b0d18d9e4fba3146a1a1a8764a37c573dec3b07c8dfcf1565b700f13cf1645f6e3d80a83e44c9e455ccb0264f226a03e42b6e006fe1a360fe261ae60ae267b0f90dda5133521c263f9b8a939d9980a350173c0083d646ac629402b2152264e255702fba15359111)
(k 7 13 0xd4ec05d797e2cb2c77626ad201f8883d77c1fd88a9d99b142c806179e19e179603f27570042d564407aca39999e47054d6503e9a19a38032206e57333746662bd8ab8844ee4c1d9981508e5737333bb704494432abd29b9ddbe280dccd151c61066ae062395cde440d1a5ec22039a4ef2b84e062608ebf34a5737333b3525))
(k 7 11 0x1f27607cab81a698a8e33ade02b260a89b88760f84a1285cdcee24094ec4c1f9db284e281f2dbd98615c2e0fb07c9d89868cdb85896ce6321a0c882d2f64996e571933023a3078aa74029783cd8a178d868152349654d09ade3db485b1bdf8131bbf96e0c3349250132fae78e65f56326ee8277f0130d3b73331935)))))
(br 114
(br 198
(br 183
(br 136
(k 7 10 0x9a3700b09c3d5d4dc3ced058c137275b14c0f90b14d346e939ecd5e439cecb3da650849cc10d7b42d2442948fc0e094566e1d9486b3faf207cd8c4331cd89e17cfb66c2704417daeac104ce4a53d4254d98c5b290f309)
(br 176
(k 7 10 0x58383665129d80e0947eca4242d8d57c130b2119c4a17da4d97684a670d296fd0125225365dacefe1e4b2362508b06afc94b389a9807352f47e072f0a54c3dc1a8389e1ac58489e3a012529e1a0944c6cd89360d33a79483b2965797b)
(k 7 11 0x165307b38dc290e85d7c0f29ac8532fb1ecdc5b214757c07b8457c1d593c8717519a4898281e790741e6e10e6dde63084a4245310a49285359118ce170cde43b0edef74170669ea774a1da99a87fa0ff09a4927d34086af643261086e213d8781301626529ea0f3090ec058ec4e941ee2abd86817f685e4e267b7965)))
(br 165
(k 8 11 0x3c44022643c252f1ce329701230e399c51aec527d30943def998464080cb889d83a04c7ecf6ca00c4732cf37c69a511250fe4cf3b445d41f32e160943ec13c49124a19d3065348407777843080e24924a2f8d2f609c0cf7ba21930163f60fc847b4b17b0b7a621965c3ba3327973500c23128784a765788c4a5e00712b1cf11abc3080e24942c09f685f221813d8e85f1fb34fb5c67b356f)
(br 177
(br 102
(k 5 8 0x2f3970597c5f0ff03604044a54c42045a432094a5bc4c7188cbf6893754b81f7751927)
(br 201
(br 84
(k 5 7 0xd873929999444529286f2697350ea3ee22f5f4c17c519)
(br 48
(k 6 8 0x440fbdd0cc0f91aaf87f81f20fb0ca178a19844d5ec493283ee0207c8423ee6f0501f6666a03e41f7be2f9117f91243a075a52e4fb7858a6a535e3)
(k 7 12 0x3d4be650168b533f7022c340d7e45f5317c84fdc3fc0fca54c70964a44c19378446a07da2f99c192f44a336f25cd5e5ec5f3281a879248b1da502d16a67ee17c2fc58ffc34fdc3fc0fb378260c818874c6a29a5c47b41942c3e58a1ffb65166af6fe2f9941fe3c8357a07d84494e207d9af68d71a4ca1f232e2858def25e84f93ff290d1a52e6f357b0fd)))
(br 210
(k 8 13 0xc90fe866bf21993c405ce1bc2c2224999fb8050b328de667fa0940a651f70d7746f4b888226f07c99bf8be651944f0f50fd17ccafe74a5cc145a9816490ebf9fb8be06433798b2f9957dc533f70de1609c597ccafe3f7c62f8ca0d2f9fb83f43297c2fa9a9434fddfc651bc6abe3f61fe044046f5f0ccdeb2628c9623cea83337858def237864346abee0687f87e835090e81f26f79154321afef624837a60359444934b9a8d3c51927)
(k 6 8 0x4b86419b7bc924cf389167b330b17ccf18b1bcd2f66a06f4c0de9a48ca220ce4d2e6a377140fcaffb747dc02eb9ba3f917ce2e98c8294ac37266a698f38a4919e327))))
(k 8 12 0x25c3c0f295bbce92074046a8a34c646a16e5c0f0456c64048c4b864043a40a48062dcb87ac824996941416e952494013f87ea249e47ee240032a6bdab72e160a60a03c37266ab2328d48c9712594840ec486ab62886c14086247ec897b651da1f7750143e47b4d970b09a26e990807b97e98650f1f737427d34d05190d4351863ea028d615fcbf445834857f3f701b0a3f73e0697d6c5ecc83a2d874fc465d30593ea20a288bc0f2897a035f90b38d4f3c1c6a61ee512935896fcb))))
(br 210
(br 177
(br 166
(k 7 13 0x3da7b80f0d93e984ca7ab9c3ec07ec343fdc63c94a1f6d3271b331ec4ff0faa1c54b1f7c422d9fe95a53d4650ff4a21270fcc9fef61e2f94a666bb147f2f7ce699945d9fe94348300f57913df3042613fc4dfe94424e363ee0d8362943f749cc7529ce9939d8c27a5dd0d18209b053d5a57c2ba7a8ae3f21295f9decd45f328b219a977c1fe01e68681f6068775c14bce294a25357b6f)
(k 8 12 0x332f932b7803cf7c952e2217dd486dee21943ca9899009481865a507f84a5781130d14b9e0980858e2291c452020681fb3f94bcd2852cf0a4042dedbf147b0bed20a62b4c4e7b9305f0ff7f4581611007c2beea2fb4929ae5b045d65c4912e540487daa9a60b09d2714271b652101a0ff0a26ed293ca8e37507fc4929ba4197dd47b2f87fc98127377434cb3bc157c892cbdb48be41bdb7841ee93844837b9735))
(br 183
(k 7 12 0x9b792e0b0beea436f7100b7b04af2a6df8a178133393015a4490f672050d05e6aa7b79650865f2e069edbd345f0430907924947b6fdd04aea694b93adf02349951612494ca9727d3014cd62b785908790beeb2a890852494458b3ba4e0944d7c697b9317c132885879af70591679e37b6f0f2dd273d844890b9735)
(br 165
(k 7 10 0x1a6592b8440104e32ae3281e3293234d0583d9782d35bc1bf3c2216378124a935102b519334c6404841ff09bc63ca9246101c49280dee93827dd0d1bd7c137b191ba4e5f0848307eebdc9844807342c24c02560fdd2700506197b9735)
(k 7 11 0x25d253449350156433d248c0a1ce0a3ee4d010364e0279fba1a07bd9a8c84a97408054d6292e6b121609c10f365c2c5507f8aa49058fd89d95345f1bc2c0ff13b2908165f0debe2cb8cde16d22fc99a80f7034ca9a0a698cc07bb749d355c6535c271bd3211940f70d6f0360dee9399a0fd4379a1f93ee868d26f5f3519cb))))
(br 204
(k 7 10 0x4589a3b7807c9db78499725c473b6f7521b884a026e3121dc887906898129fcbc82ded1dbf1405c485305036a67b6f4ba38166f49c8a684a9725c3609c7dc0511755b05c4b1209c3b2605b78224b2212aea8b931a45f752510cb72e2d82c0f31d6f4721)
(br 183
(k 7 10 0x13a20c93ba255d4755b62af813a4e287f933297c3ec52928fe574c842483dcdebe0bca61a4965033a99473dbf7423d310c8a2f334d025dd270dfba1a092772e8b24c34cc049d87e29677b018e3f48ca49453935f35)
(k 8 11 0x926a1242fa4a6828022d8b6cec63180624d464378c884318c9a8de350d78c3f42100a3ee4d1081e1b3519270d40f72681d1f726ab83ad32114c5f2107b9a8c82990e78be7b356f89cb01f6663174c026286e64841b20e6441eea89066f85c64ccd403a49271f7124cc645f20c32f6419247f1fcbe6753f9192735e308412433ba1a5d9bd7cd56cc703eccc716f2657a2f803a606ed41eca2e25210a20cf1bdb4c4bc39bee2661447d4e26f5f35893b)))))
(br 108
(br 198
(br 177
(br 116
(k 7 12 0x22ab460f09caa133a22489b504aa8580f270669f550b3781f29f4a8324f8a82b123f202f123f3ba03ec1f2c527275078c379fc99dbbc82f703ed3ea1e43ec1f2bfe03e6c7753f6dc01f2bfe07ceedbd8d589107de7c640fdb1d70f29e03e6540f97908d898a27ac4b74f90f9192712abfe2ff8ccbdc35e7c7dc1f21617c9222707eef81f295dd11550d)
(br 136
(k 6 8 0x1e785043c4f87ea444127070649f48e28e2274f0d04e0e3386839275b17dd12f25631804395d99c5498e7c791ca386948270d0309)
(br 106
(k 6 8 0x2081e7e6039636a162a8b1b55f35156d71935ec47f07eaa868151ad88be52b62fdab6e0ceb982415f1d)
(br 101
(k 7 11 0x5f3502812ef250d4f22fad8ef0f250dc14541508f2a22088553c44b89136e6a661e7142d9e47e4541dfc24eb77916e821a1f2320497c2399cb7ab092f8125f5f9290761c2fbf91c415b63052ce252ad167941ef6f)
(k 8 12 0xc82435244b689074fdc5415155aa2238adcd4cc40c1b782b79078c8190d0513ff74869ba1c7f6048510d03677f1bc712f9a8416f21c65e43fb183ab0e3b172611c632fca89a8473509f1e29511330cc6a1d1fd6c543f8544733092517c1a8bf3ef38a558f2bf62338415f3f52dcbefe17c2c4fd20bc8343f53c20426adb2055bdcce415f5b6f104ab5b89de4b7106244e1a5b1929)))))
(br 183
(k 7 11 0x24c0997128652f25c2d3c37ad81c97058021e563482656b4d8859134f1d24c25094a5bc388a44bda4f97098116425328654d2b79338670389af826931286f07638de4a5212c6015a41a015a44a3a4d8b127a7a9484c290a671e4b633a1479416f13024945937c980fd1b8684ab61d69ef)
(br 165
(k 8 14 0x88134995808155b21132ca97044942c930ff6678900cb9a4d4278186ac2de078321a5b094de110c8e84a164b83f2264bb392e226a0bedc2f0d0e82216129a97b9462f1bc4d1455312221605e24d4328151f913499580da8650d2d8d2131d04465010b4fdf045464b89526a20ae4c0458cb8942e041d4b823378684616ca1ac9e581599cd64c0b01f2633b79a898410d0956c2b1d69ef)
(k 7 11 0x650b18d9362190a52b33c99a8f20b1a81d192706f93349a80f790e8cd6f18ca19084de350fd132050b10866de349abf8990285866de0ae4ca533b49a802335a5fa104cea36f064df26158a43ad2975b1943295b2415c9a5cca1eb26099d2e2a90e9aca161342a0a32028b652bd198a20bcf17a6729356f89))))
(br 210
(br 177
(br 166
(br 176
(k 6 8 0x67a641d0101fda5cf15c3f9dd71cc8d53f9330f307e20152ac801891981314bcd2efdb94a055f)
(k 8 12 0x150743e42ff3d4a1e20c2f9e41d2f3873eeab87980abe6a1a52e7ea0fd3f86f8561cac32c39fc134ff0f1767fa5e72701e62b5f9d3dc1f907829ab6bf3aff87997c7dc0fb0a8577912cbe43e41e6660546bbe6f85c340044cfc0b9a87dc2a1e3f25285c34d29a8546537c3c0d691f74f501f6069fc8fb9be2a0a4d29e64135e70270f4b0ae29271d0dc56877900abf1ff9e942f2b998177f7dd0d0f9b7))
(k 8 12 0x58f2de1bc6fdf4ca5c553c08c9a5d54d91a6dc934bc081593055a4058a83cc090fb65550d2223487d852133fa5cd22ab642204548b250aa3f2ca04cb8094482a032e16264c73a33c949371224be53ce0a6243294ac97e9432c2857137105f2812599c7f440858a994a405bf148306f262a079adca55941852bede06f67892cdb82ea33bc157da473848ce2a84c18555ff899735))
(br 165
(k 7 11 0x79558a1925c326a8105407665a4ca9ac506602329e4b8b60ab482aca9a008ca0b551a52eb64237e28ae2683e4046449c580139970324b82a3f202562b856021e6f130336e4d04dbebed26b6a0648b35930bc1603c64894cb79a8983215817c23f3569ef)
(k 7 10 0x12e0206b32d2654ba685b1ab499564c506a0a25cf0974d950a99e01c5005de6b121602adc39d6d356e020544a562d5df9e630f3519037bcb2a6834f787d92e65955503ecde37a6ad8079290802128784a85536f0a485652165c2f148b22e4c77c9b48b201d7d8cd92fc28ce25ef6f0048509973547)))
(k 7 11 0x751dbc0b02d341f1a42f2c21016e3127612e69ad039f98161d0fe8c88162dc17127605c8891694d4f1503f94b0fb4a5c416f04cd2971a52f96499a52e762a5199c8e1300b9e291bc0a3ad2974d5b0e2ce42ab91213de51ca42105876de1d8473b6f2945928096f116426f3b9303f9e07d1ca447850766e5f256912276238ec3b1e51c2cac3fd93d1c0b3b0997c5)))
(br 204
(br 178
(k 7 12 0xbe4a2fc09270121d95df82bcb12d7e953b273f7931501dbf0dc121d27930610566e2e2a764aea4a83b7e0a83bda1ddf876be0a0777e6e48af92b499a0542fb40a7b557a276baaf8ae268367e61fe8ea7d1c2985fd150129cbbf6f3043b1340f1150bed02a020a9d89a1512a2a7686057b472cb092797)
(br 194
(k 7 9 0xc60a2301ee1f050b6901356270861a462185cb92e4bf6882674b8680a94a4d4efdbc07c46eb2608e4c0f72982b485f8087b8be21868877ea6de6788c11a16ac34090050c9e5d1c11ac854de378431f239391)
(k 7 13 0x4a163b57dbc2bd24be0927ee764a1dc98a87625028255348afa9da2a0b75156046a59902acf6956be220fb81f7322505f9902f6afc542da420d58911d958762309ed03ec2a172e097d55906cea150bed1da58ecaae0c34094dfa7f21b2f932c56fc17f4ec541ee49a98534702941cf3b135f6f6d)))
(br 84
(k 7 11 0x2c8bc1fe754717c490ff124be2a7611283108ae986a2497d5d44515112524410c88dd353b0ff0ac4615b742322048ac11433b15076cb09077ba112b75930ac087a643961147ee1f9153bc30fe46ee5a69922a520446e8fc8a9ba114d2b044761e2602a77ba0288ba8c8cb428d4353b0ec424d003223b352b11c393b6584e9800aca6876488ecac3b0935dd97)
(br 124
(k 7 13 0x47051f6e59083dc29504ec3be77786a529db189b784f1504d046f0de7e7ee1bcffb5d4641303fc13ed04c523f613260bcc44354d407b9a9fbdf82a3509e2a7ee5e7c60fcc4d1a854fdefc0eca4dfa1a9ca7a83b990c8ba8c9b052f30ff0fec263f03dcb539af1fb052af750a59c1b338d6473913ed69)
(br 172
(k 6 11 0xac3a3637a5d344be583d4348d935ffc7ec254b84a0db7df86f128d9fbf1803df2f64364d074bf204f386bde26de2500ae582a68561d1b6903aac59caf64cb4d97ed)
(k 7 12 0x134de971bc33da0d92e9a1fe00a6b7e015346b5600b5ed2191fb0af4d15e0a6ad2364d65c5ba68cf6ee819ab6c807bba9bd2e8e4b9d94a154b9fbf1812ab064747ecd92a94aaf048fd8685204ba8c1a507b88ea6d2028594748afa80559693641dcc8d8a86429a38edbc4c3b0d92691809b26a6c9d9583bab0997ed11)))))))))))
(br 152
(br 180
(br 167
(br 190
(br 96
(k 8 14 0xba4fb7a83fc5d13e14213b1fb03cc1fe058a6212ec26aa03331fb892bc0f3530bccb23e031bd491619750a9fe08406663f6cb325b8be40fdaa8f85fa5b4490f581710aaeef0250a2f1ea368b427db68b57c4be45d30ee8f88e617781f85048b9086e97c83c41e6da079888c68ea60aa3f712915085a54b69949c0c9416a396d4203cdb4b20087e2668ea609d955e4208466bd6100be8262dd78b627851f215421dbe9d2858903050b47e03cc1fa4769af04e9e0f09123aa270397)
(br 102
(k 6 9 0x9dd40f72ac87ac4fd214e4af0e8798851f170aa3fd6108aa3e0ad209cbcc3685d57ac3c83cd8d4ce1212504e3a3f04e9e121281fe05272b97)
(br 84
(k 7 11 0x6a8ec6d9533165d40307c065387f979885169484210ea85f2da2666028daa654909526303752504b039f507606aa4f908032f9108e827878a58f880b6e0825f2b225ca87d10cf83fcec3e8843c447f97e8ba825f2c666ca13c756a97cb183fd4b0843fc039f3b10ecaa700d044fb13c7fc6617559597)
(k 7 10 0x853ac4c0f55f83e29fad20bb0e85650f708e4a02b488ecaa6048caaa4fdb827b99c4a441708cf879cb855ba8060500fad544c6a8789341297b93c035e8cd8c333b75aab28551f3bd4c550369a1))))
(br 198
(br 116
(k 6 10 0x5de882ba5091ca12397b8288e0153fc5ee108c42fd05472dd449c18a880531474f0163355a19d0844689c9e1e1f40a4e55473311a4f550b1fb)
(br 161
(k 6 11 0x8e03cd3c3e44c5d05e6bea07999385d1fb5b012ba0f8db7056ba0b4071a1e4200e840ffc68786c7507ee35442c448790a035123a980f531cd0a521721426c20305)
(k 7 11 0x22dd4db89e661f20189e1e07894239bfafabaca12245fa4e661f21cccd1c852840c07374ec1b2ddbaa20fa3c2b7a80f3dd1101f29a0f80edc5780c3e44da1dd0b41d87c81998fdc6828beaeb00a4e66a1112668e0174f33473ac66365202c13ce87eccc6c2105d520a5485a880b852fa81e2668eea0582e2799a381633a12dc3f331b8d31)))
(br 186
(k 7 11 0x854400f084297a90f90a9517301fb0f9b73fd2d13a164f96c856e085ccb71097a21515b0061ef420b2a4f98c1f56f99843121545c424f3fd04b330fe9fabf8d5516e331307b8663e0089fa672e9e4b826972b25c8921695b0f90f30d2065ba749f50999883fcfa263454a7cff4a70f35b211b)
(br 178
(k 7 12 0x330f901fe8f1a0943c65510948d0547271323301532333fd2711aa92709dbc5441709ccc4a8eea4683e43cc054c8951204b1a1e2b3487c8128149e5544991989419c682a3968972b264c65fd05fb3225c4879b4805952fea883112816551d6c730756c8d0514e730fd6dd45488a9c859f29024334f9fc69880f3024073f324fa88098d33251b)
(k 6 12 0x13999480a4280ba9a4c425c3e4145bcc96e62238970f923aa99871a84b62ea22352e4ea10572eb61f24e85cbd1f5470595002a78a6055b6902b055b970f90f30ba05311b4d)))))
(br 161
(br 139
(br 120
(k 5 8 0xcc550d858460b350cc234dc7ec2db469056761b8af7d5437348f94c69033d)
(br 102
(k 6 10 0x7edfac75a7e9080b4bb6846425ba9c17d6562dc17d70205817d607ec2db44fd7092e5642a20580b7315874846c1d0264621af12e561d6d12e211dbb04c362b2d3d)
(br 84
(k 7 12 0xf03ca38a4607c3e42a6db7007b7987c83e039f0a918066a0db6998a21582d331b239d00f96f147d93ed44d6054fc44b8e8b406de63280c5b3e467a12e56a22888c071b8b878168ba893e467a27dcc5a1d1b21)
(k 7 10 0xc51eb29aa1b2d131a7bc3f500aa21b7f850b4119e8e897189fa92e311f325c1caeb485168af01a883c36fe579945a34b840c3f4af07ad2075b1a4284c0706cf86b7587c90aa2108269e112fd01b7537098371a0186cfbf8468931c134f0897e81b8d04626030d9f0fd73))))
(br 153
(k 7 9 0xef40ab180c146386d8d51032f4070f1cc6f50fdc6818b83d2871c0d7aae16428ac632bc56aa2a18cf47c2b972ec0e2937d5cdf01c558c4c13c084e1e0ccd684244be53e4ea13d0323)
(br 97
(br 171
(k 6 8 0x211ff13a5636c0a840fa90a3ae90219d093619a76b5449d475308e40f58a8a205c08448e6a102663ea63c523)
(k 8 13 0x6c1e42014851c04c3e48e2a1fe91c848c2303ea468e0378e5106e648d39a39083e2386c848cbf4a40ad6c84488a886d40902e8405885440547735504e23b990cb88d348e62d15551cc848d348f80f0915cb87e80f9709fa9e5b138f948b8b6a107a3e6132d404cd898a813a7948f85f5c511dbe7aa646c612e7a2203ff227a230ff08ce6279d5701a1fa9138479758683e341b65d446d28868ac1fe908782088c35bcc23913d06d3a9d998d93827130da4eea6e922660b8da103))
(br 83
(br 188
(k 6 9 0x2a17d554e681055021e66a460b807260bebbe152ecbe58c8d03233d04eaa5b02fd552dcaa885b173d21)
(k 8 11 0x284cd74a64ff8bea6f87987c85f93307d454a10f314f42beb8a2383e4139cc3e41f5475f50df7f0a87c8799a8120302ec73fdad1bede6b64b84ca68ea13d2302a2e02a3f65fada204a67a3ac5c548c01af45ba71703c0f0dcc8560f170e62a8e5fa420a1545c15d68a70a0e954248c048ad74c406b381b3ee6298a26585c3c6d0aa386c8407d51cd49717c97a9e9f3d0266602407764ff751b23279d))
(k 6 10 0x31c17d4e4a1ad0543ccd48c1721142c6108b9be97573d015230f9b180fadf587337428af5b3997e909482642ede62fd21270f6840c1cd1c8485170471523632f705)))))
(br 165
(br 153
(k 7 9 0x29552ae0ff7c04064613c4722d8987e0389cc91b48020331407c380c548d9401805042fe9681e8115230af6e0b81f281330e80b6803171cc33812306787c8ab991b02026a0e84f1d3f046b600939588d27033d97)
(k 7 11 0xb91bac1a998511abac9abea1a9991988da0b9e8636f2e2abac622a85513eb234270d634ccc48c1a808aa37c049cf65c0b80f1c00c2f2aaa662d9a92e2a99f582b8700846c7033d930ff09e7aeb1887a0798a10f313eb0d4c48c17d4d48c1d1a8081d11a79031a7b2e50874272b09c0c139584e3a46818380b9bd084e3a0b87e24656106343d27039b9311))
(br 159
(k 7 13 0x25c0bcea5c032a4ac086a4ad8e4c8c14b5257265303ea10d4c295256464f9269e15827dc63eaea46931b2750ce9895e28c2817eb69383742060065307e3ae5658c28c286d272b310a1335931c0dd696c31a159eb0b63642960a30a2f5471cbf446146145663360a2a41e0a3683500455a7ac032b43e5c4d003512fd6d050b02a4f96da7ac01a685fa63150521d020f97236b)
(br 158
(br 171
(k 7 9 0x33932995aa123042a211b768428998477338d3e664634908fa846216e89e23b989ccc3fc1c19869a436004ac4229434365395999383f212147cc1b01d1c7d2ba506c0b1986cfb989f0a80854899127e2b392147e2bad334f61)
(k 8 12 0x1f9ac16358d61faad1ae848c2aa34e633d5401b50044e242c408980fbf678022666461ce7c8e990fc2687429cd1b122047a5fa6f9f9ac29c088d3f3d07c48408fdc6853471e813018ac09389f8123b999ac806109c8a40aa78064e261cc3f42103c4c9e648d8594471588981238898123c7aa7987a89638acbf43d1cccc0311d42561cc9c134717fd4f420ec62a40c5389eaa4e732b612393))
(br 171
(k 7 10 0x2ab64d1a88d199a8b6da16cd5a60419838d20b6736fbdf0735a114a6a1cd1aa126c0ed26bbe0a9cc42cdad909464dc284ea7d683b6a89461a9461435110548933118fd5e36c282826619f8353f5d0545e60ff91eaa25ef0ac213454336d14302851ba1ff1a73350747)
(k 7 11 0x2388f12284f66423a7d91a672ec21091c579cdb66c6d11a8e42c236818285081c983f57a14f414898233d856310a7a060a24c6b025e8df21fd33225266a8e018329c93a34bd4f130d21d99cc9f8ca69a13d6159)))))))
(br 186
(br 120
(br 166
(br 188
(k 6 10 0xfa1f5fd1f4d41f22e9441b9ab0f30ffe5fd831981fe7ffe713c3e406dc906e7311f94d1fc3f8685e6ea460fdd44f3f86a9eec03411b06782ed01c07330d73)
(k 8 12 0x7300b87f878d586c0fb37c3fdc69c83009b88bc1fe3f21ea105bd41ab986c3fe0c3463028bc1b38836fa1f6388e2fa960bc3c4351b05c4f3fefb887fd3f180b9d95c6c41710df0bdd86b9801295ce2e76008e6bf2460fdc40d73311f500c037100997aaec341dcd8c6f507e8d8b538d8dfa77108d0ffbf7361006360187e62e21881a06e65e66134e6ea07ed36341b9fd09bbe591c45c3ec730314f507cf1a6828e24d0f89a061c60cda17312f0b))
(br 167
(k 7 12 0x11a388144c7a02d3433737529c009a413bd4d3985ad8053887d883130d0277b4e00d7a0a225e81f602418288c20e99eb281f63e9e82586a2c4dc40faaa4c43e8c43ec7f47d3d0504a1e20d23330ac2609b7c620e246bda46d1e8dfaf3887d808170fb01c07d89b88c24a3fa231e9987111a6856549297c8185aa8032502c3f33311b)
(br 161
(k 8 12 0x66e2ae1f508800c3fe941c018fa8464c38998b952b6836711980703be7ac22940c14ec39d483fe03984cdc4c4bb489c469d380c1b330aa622a81838fa83f1172955c3b5481828070301cad84a700e1a09d3f183ddf1c45538c58ae98098d8fa99b182a8fc8a8e613d60ca55f52947e554d42aae91a150bc58c072a6455c06261e6224601c75037305433310b91606aa1ce94b917037a55539818286ebd018e60feb68e7762786c33557107610b)
(br 165
(k 7 11 0x550119902552308e4c53c994e26e200c8ce240c986271118ab266606662e20666a6229e6c062646205a6461899c9838fa800752637600c4c5569af0b0e60e1986a0f1a0c4d42a9ccbcc55a433039a469378c38df350cc821e6ae1982a0e62458340c4c8c18998668221c061e61b239311)
(k 6 9 0xda1b33056aa1ba707e9e05a9d543f1b8d007a20513c27a2ccc9d0b55071314e331a6743114e5726c6460b137062be1d378e0d6941ee11af4542c62018ae0fbb44367e20f875905cb)))))
(br 102
(br 172
(br 167
(k 7 11 0x134215f09a4fdb9fb97d7e27f041a03e6a4b37effe3f63ffa0c310f10c4a44708f9cb70789e89a5fb427da4846297cd144361196e28a6cfc7a8312909af82e1442f0a3fa2339c8e519f0104ef78c3d09a55075ea78e7c239af434bf1fbbc91af698d)
(k 7 12 0x17c943997c8c5f251a6466c87189764a768e71b220e035810ab4a58851ff9b0c421c1d34be1f217e6c4d3997c1f9c640ae966c2b148b92828b72f9e97a26809580773578365a169592b0816f3e2e07c041ee9a1f63503dccd87214469f0115692bc134044c8e44013bc2f87b87c3e5a4a51181f202560b9e91a1101534b907ba5c3e2fce3205a7a2b6107dde2b17256b))
(br 124
(k 7 11 0xa0fa81744d624c7d40e41fa46260e03f44dae4405a7ac2053b05269551a47c071a584699b132300e46621a744113b47d41fe0e34b090928fe3f83f67d136b19adea111341f2111fb07cfe01c3dcfe1fe72fc9e7f0f90ff6907ecfa3e9563e1fe7a321f87a399087d3d1901210ade151c3662523e8052503f6f51c086ac3fcfa7a261087ec03dca5227fe03a158c2f3e10ff03dc421fcd692f)
(br 100
(k 7 12 0x9b03928be36dcfa3ee88d10f10564aaa128d87f8832c828d7225c8b73b1a48c7c5782909286955a58c834978b0c852e5fa608dacb7184c42b232500262972f2ac0f9186ac3fc34eaaad2c678c4b91836422a88d69084ac3cc9424d548e440fa6bce1e607d2e7de74d1911)
(k 7 12 0x489560c496df447d43d1895e2b23610acaf2ac7c94144b87981e64607986c85222acace64a398c888e914a5c8c5ba582897236b02b6b23029286a3996eaf4b051cf5e2b10a7e29736b1908c07eedd740a0af943e2461e6bd052e609d78af5e89a5cac04bc18dba5c25058103f255154bfa0f32525d7a0f32f2317a0f32f05096ab0f312e1f24bf387e5341f17319110d))))
(br 96
(br 165
(br 188
(k 6 9 0x3bc2a83d7838c5f79f89e0d007a5570f0577111898d8480f1907fc66e227f9548c5c8c4bb0f533062ea0e690b7302ce23882dd42b88d4a1e325503)
(br 153
(k 6 10 0xd56e008d46401808730f1ce0152999fdd8a5032500ebc2c871cc4d5e4c90e260f9a1c1fbce7e19a04e709c3816d2738784d190d0323)
(k 7 10 0xe3170238d38738ca685ae2388d37eaa6608d7d4e20071697813d194d203b70467a3480cd4cc5b812afa7e308f4c388f62c01dfdbc085fa07bf38e73b171a4a262660e3ea5b82da7e32dd943d00adc0f305cf43647a601c040f0c4fc06e21be1e1e63d230e20f879a787e3eb9ba81e872d5d330348b82ec7330fb551cc713f01b6801afcaa9e8e28b2d0b2f)))
(br 167
(br 183
(k 7 10 0x84538081a2ab2dbf180a01196dc7a0f41f6aa1b21d3088173aca8b4716d02e1e27a163f8ca3f60fb87f41f62a9cdd654459fe986730fb2d18ec61bc40f18f5171fd6d214313f048d92e1b388caaf0fd5e1fa1fb553d33)
(k 8 14 0x7e4422200c7f53e6d03c4f42c07898e73f0f70b65c5db99080f192a8e27a066607991627ccc3cb46505d8edf3308834173888cdf4499878c9a64483cce2667a198d8ca2a8b4ca0d86998fdbe8970f87980f0e7cedfa1f6348f8160f35b87c8c8bb0fb00ca7af0f95510b0e42a88ca730f7510b0e69024261e5a0cc246dfc1f1a5343987a7c83287ddb803e74d03dcdbf409b292e7e9e03dcdd405b997e064383d9554334fc0ebb8706b0163e19760e1e5a04431333f1b0fd))
(br 166
(br 188
(k 6 10 0xfa9a713981cdfcbf403269ce24237de7871ce9a3fb9b48d5ad3e8ae3e91a6806e207e9f5cc3c0ddfc247f731b)
(k 8 12 0x1469078905aedc347f16ed23fb543c361f60d87fd3f18af1280fad3fea86c1ff4e0143c4091b8bd302e763100c0d730fd08c635a169cc1bad06df43fc07cda6fc0339868350d56838d22d1a41faa16b88123716c6079176a0d83dfc0d908464d08c977c1b07ac87e83b1703d65f44f51e976b51b07d6b08234d5b86c0f0d80f59119fed68023083d66243d0ca1e1e6b70dbeb59981f2166dcf4252c878e603e47ee240fad050d29a26d686901adce64d1fb896b0b))
(br 161
(k 7 13 0x666113082242019acc2162a8b4b70b4cc2d0b0f908473029acc216a2198664230858787304998dbf85a49a946209918847301838fa87a199881b07ef9182d0f0b036660b216100646d61540ce6221fa02c42a2328e41a21059e8aaef1540c5ad21bad07b2635d28143307e4bf25207c1c122e038258c8ca506a0e46620174c05332147)
(k 7 11 0x3f1689e36ba8686c21405840a2783a382c99c9817334f918843118e6606cce7dc642beab48d8c0dc280799a04163f7120686df4812883c375a0a00c1e0a018030fad1cf0e168786df48c0fed68bd1fd890b6bcb)))))
(br 114
(br 165
(k 7 11 0x46715f0d4932324cc4cc710d4cf4400f4a0384c06ed5e164381c19979abda4e90380c4c8dac04d0f76af330081333710cbc6d3027c6664609a5c62098940c2cbc719995e32039a40d04c7eddb76af0b00e4a76cb9024713711d4074b84cd29fe1a86c2a1603cc2a3f67d552311)
(br 166
(br 192
(k 6 9 0x651583c0f8888d82242cd81fca4cc6c0fd845d79cbc044137f735e70d81fa99e6bb41ea17ae49fe71fb75070d)
(k 8 12 0x118230d0ff03ee76232cb084ff0594bce462201c0c265e30866198fd9781a1fe768a90ff03dd4bc61a221a822690bc47ff18886f383c3307c4446dfcbf41845fc6ea07f330de30e3e733cd0fb17c35dc83dc1fa00dadfc343fc1be5e6b0d5c86f979ac379c0fcba86efccc0bba9ac172697858fdcf85fe3698c273e69983f7e321fb4440fc8890e3ab683526b58be7c2c3a9e4019786bfc8c2099a5ac032fe3331fb89))
(br 167
(k 8 13 0x971fd0b25c2b132300e021c43d4132f52cae8d207989918d211814a4850cc2256c210878112f3389c666bafe5fa4b8030b0179a420881ee661e6ea3296842373e109fc5f0184b7f3f7e321c27da014422a9982da42d97cd042ca02884441613e0fba92c98c9710f0bfc80f97389a5f8ccc7ee240b10a7c2100816146daf084940b2fb881f60d85c0fb050ff25f8ccd1c0521aba663287981989868661591b2aa8ca5a1b7d)
(k 8 14 0xac2b7f4f9f40700f261581005072f501e4ccc050b47224fa1a40d332f9193e050b9b0be3305cf80a0b890ca66fba21a48c970b0d21712d7960442c03d284c69032303ead2089844c2104cd246088583829850999ad2fe5fa02c5405e3dc807752107d401642c2117537044c2265f8341c3f40d8b4cc6b0885bfcf861154448401cd8039b11359842e24050dc29850a44c55072306d0ff33214725))))
(br 165
(k 8 12 0x6ce238c0c58694baa893558b06998374e099a57c34834d29281858098395881351f413813d03236b00c1998ae856295be2606e21f42be3a702406be34c08551a8186a5667265789b130910e260ccd4c4ac87651a633550ccd4b71b01ffa62fc8ec3b9f30ec3ee04f40c8c7d42e83c4c1b4045533132b01e01131561d94af69036199e918d2718985819784a691982a8199c982b89a4c24565281b885f3500c6c0543fcfb16a755231a5da0622612099580caf69e30b11)
(br 167
(k 7 11 0xb538660b4d02eac695f2f41fa7f07fb34a732be8a732be91653a5bf8d2650fd1a41599c597c5d89b28fd87daa8ca1597e85f2ab283f6ed00f8c4e2403f6aa560913155951db4592de7c2f83c42c67120982c97d319a38550e34fa603f16aa665f13066c6592a97c4bb7657d3d1a469031b)
(br 161
(br 183
(k 5 9 0x7b2638d2814048dc7d45fa0f8b8130963230660cc2675745f903ea12079d23310aba63321)
(k 8 12 0x1a9469170b0542f9a86c0c8c6902d6e712b00c6cc4231082c0b1083647521597a8549181c982a8786c4c1b8506da5fcbf41a86d3fc03bb14b6e310f43646211f50574ee20241b03b914e5f231842c5462213f50d401af8dbfcf893528fa96e3d611b4171100dac85610b1548624a50574a06ea574cce340db8552b0666b023b74c0faefc085fd3198bf26fd4c0cf9e918a22f9e90885019b4f4360181cac5f7690bad))
(k 7 11 0x5d131b8d8b99d0135f24e9f8d023ea8e1204d7c1a0605c01c4f8d1e9cac21056661a606764c8117e8030f0bf606241b7d050d22b9306d81ad3e829883f6ed4080ff332b604bf42f83eb029e351a46e7c350dbe9185697205a444a7d943348581159f696b0ac5985568871fd89050bcb))))))))
(br 120
(br 166
(br 153
(k 8 14 0x2b019f3d78c686a33c33f0338d3f019ac81433238d7789a738799d9ff4be8e6ef0e61e05dec38bb612efbd0e618331f343c6e09fdc8956916d4e563e06c1e6760288e6cbd179be3b2387162bb33ef3957a0283b1802b1bbc19a69d976e7c23983f41c351cccd3e0eef5b41d99be9f808981114a1187c69983c75465348daea02db635341b6343d47d6522c442944d8dde0fe1e22f97d03c5b6345cb697fc9a76664e04e660e69374220b0761fe6d338d04e0e03d42233270d137303)
(br 177
(br 139
(br 198
(k 6 8 0x41916ca162417100c3f20f94d0ddd03f69a37635c42c0307981f21f8de3482e20a8e907757333)
(k 8 15 0x13235374f41387d84e963ee00c05c2b767f3f900e1d7fc9c37018d81f6e637c2f862e77c2e0fb8d71331340d84fc74e3a92d947dc2c4dea1fb0d4ddd1c407cbc93d42e034d0b06ce61f8626e0bc533be596fd4f516437da65bf77c3cc1fa987e6272458345ff38938199cf84d6e868271f71e84fe34da7001868d9c44e73830df61e61a934e48d03df04fc13f8d91ae213835cc5ccc3fc1cc3d4c3830fee273dd0d24e9c068d87f0d710fc07dc69b9388d0d733327c1e64d0667e3773657d))
(k 8 12 0xd33e3ee7d1f594a738ee8e238be81e67100c6e7cda6605e1c0b0307dc1fe7d4b0e2db160a03f29a398bfe4e3ee09dcdf43d4c104ee6fb0609c7dc07fb8be83ee0d9c5f40687fa6f1d3858b6a69c4e638d3ee82e26b6858e60e6620986c077e7c7139b6932710d89903270340327736301a9e46a9dc44f1b0dc2e1abe8da064e068fa4ee61fe660e3e80e031f69f8c018fb806faca3680600c36f537743909c7c1fae9881f69f0d87ee203b9be8f23d09b1a7e7103332f))
(br 171
(br 198
(k 6 8 0x1819c68fd9f841031bcd856619b875333f610718d3f1c44e2c0882d3405c6b881bc6999381609c542775337307)
(k 8 11 0x4e71a71a800a7d38730ddd4d14ee20d77c6c2f93f87e9e4e37d84270b86bbe0ee666035569a0fc354e411b0fe5f21fa79381a1b81c9dcc4427399ba00998fa99e2c8097893ef39873335900ddd4d0fb86acf01c029a1600ee407158099efb080d53ee8a7dd350930081f8e9c7dc752594ebfe710ac6c077333639f044270dafb8b2538886e459f8220ebef1a3084e23de01d3d4e201c4d4e4e538db1811614d8661107737d))
(k 6 11 0x2e230d42345ccd5c3fc1be5f24e460d85f24eae04e665292ab8a501b985b68060a80c2e6a0185c070bbbc7303a50b03313a9003c684c9ccc690181c96955e540b9a9be73237d11))))
(br 172
(k 8 14 0x5f2a32c6ad21a72e0429c6b68298a1e92267830dd92362aa66056b4d953160401c88261aebc2bcf552f6d6500d961e9c73c00cf4464400d54f4e2761cdae7c468f58419c0da403136b8100eef0b813a5031100307234dd84ec398396c2b87307a503136b6d251c4710531674088a811733562cf80e1cc1c7eea650d41997a8e65515111785e0ed55c4144c030285d3f2f03b713f6115e9a03fb624f3f7122c239f8dc3d5547973078d6d31)
(br 182
(br 171
(k 7 12 0x1063489a7107a722c73751c473058d014e34fba00caa1b01dcd4c44151064620c1d4cdd057546805dd41b4802818982775469f93e57e8b4c5c08e3a51c69c34b1805550d9c5fc5498c9ca7551754e3645a9dc74409d480ec68d730ff0077546b98d3a239744e61a12dcc13d127027a31702095740a1f8a51d83a2c4d4c1ba63d13b1305e6a5078d716d33)
(k 7 11 0x4447220ccb269cb053750222e0401b1984cdc4ef01984ef01b1a98376118c378c0cc9c646c0d2818282b83b8c881e607994c55398a8cc3fc1129c061ffc60fca0c3486f5d139c6df89ccc12207a226698b812325))
(k 6 13 0x8c11e8b280ff04c01e884e0e7702472603fc070060f2234b5c0919ba01c07a653eecf822f440c4c6e070ff014e2f440c4c6e6915c060f02764a499260551b4e8b71317dc5))))
(br 114
(br 166
(br 192
(k 7 12 0x428f8b2862189fe86e075f32700e621a0c4313fd01d7cc9c658705e41b0835dd0fe58a07d4fe4d4cc1c31afaa545f51f707c43f5f3f91131033019fb084ebb1488c5f199f8293af480c27060e761bce0f00f888b74039d99dd8a43f98c2868c2110380fbd308c18223e230813073b33271b)
(br 216
(k 8 11 0x428740613cc4c5f85291f805cccbe42fd0f527070d43f86998b67f07a8880a291faf80386998b67f07a8880a291fafa7ab48070d00e664e560fe1a273309b890d1bcc372fd27111b0be00f9cccbc5f1383526912662e09ebc69a3499c183fe76d0d6103407e86cf96c0287a8ac331b27073b01407b19a8765f1720303666fe7600dfdba6a1b3e07844010d0d21ea5f2e4afdd0d058904d1ab486ad8333b0bf4ab9050fc0e56038d91a070f276b)
(br 210
(br 153
(k 7 11 0x160cc16d21b09ea033f52d83a851bf4a4e7037f0d016ea1a42f04d73f8806fe1a7efc617c7dc6a0ed3d43be7330059e2e53d4b9e75ff0bcd00cca1aee89ea3fc84f57386f1918752e49a1aff227ab9f8ceccc5ca7a80203dc8783c898082b73ce163f61ab4c738080cbe3ee0d801ba8384c8c1b3b3327)
(k 7 9 0x139997c0cc6cec621061a0d939db1838010b06ccc65698031b08407ce66765e09a140e3f3484e5609ccc6c2f8fb9342c869984d4f52b0be3ee368599a0d330061a00c37344f07ce1980333271b3b61))
(k 6 10 0xfd80b5858446b0cdba0fe4ef8dbd41d8153cc2f029f8766e82b58fd94a6e8287e62221a122160cefcca0d7f9014333be31fb03b18998fd8449cac006163f712034149c03816578d11910f))))
(br 172
(br 204
(k 6 10 0xd43f48e1291c00e280215c481b3e1fa5b1e51cc5843102ae28e0a04e244a19f2e256d006019735916b)
(br 198
(k 8 13 0x9125244c5d4ca68cb801ba854bf0d6261a660a4cc0e1adfd22067ee4a304fde5f8c6093cfe2fcac366626188028a928561b31bf751827ee245ac0b7f2e21562ea0a8d691e1556504c2fa9280e28d498ba807ab5e08476bbf9717d62caffe01b331304c3b03752500b7f2fc63f613e44c130a4264afe3453a0188929a29d0898ba88e35928d7961a80e23232fda128bc256b16c14b11ae44bf1787ee8807470c4bc3b1c51c149702895ac7ec3125ca647e1439221e0d118d)
(k 6 8 0x31466150b42a33423226b2e4880e019960369356b251fcc50a8fd80d1591d84952fcd03435698d31)))
(br 178
(k 8 12 0x7f8220ae5c2ba5619f251946617d6c0ff9c7dcc7121fe0884e6616b2cf83fd657d2f09f650c6769f332f00fb27d300a4e664e81c5f3e0981c6519a7985f2917c1cbf4461fe4a8e13e4b363497c9f3eb289f445f1f53e661587e1eca5f9627d7c03cf9993e2f87fd58169f42d9f0fdc7fa1f96d27330882755652b17c22315943f96d3d48ebe1fed20da5287f8b12594cf939993e7d111b31)
(br 182
(br 171
(k 7 12 0x1f4930ff00afa18d4c0a1feea24c3fda51a00eea0ff3900afa028a352630ff0d1bb9a31a4c3fda57c49aa9d4360d4681ff319586c9c1b4491c892351c0d271f906c61893b0ff01f21b075073f90da57d33047221f41fe1a468d91a2347d43fda54c449701ce48d1b0eb7e1bfd56ea03cb9395896039fb8834ea988c0a14ea4c61fe0f9a947666ea8d0d2ad9ac123526050d18cc205bf6981)
(k 7 11 0xc3022248ea623b89981403f23327810233e07e8664e5b813b0be330ff1e6051c94052f84e7d33cb2308ea602e5ac8666e8fa67260672ee2230fa67260e4089781236b0464a4684601ed971191))
(k 6 9 0xb20a61bba710e2561b1843424c9cac15b089575468386d299988fa1f43ce5c36f6c880715368db2227c3cc2a6d3b2511)))))
(br 192
(br 96
(br 166
(k 8 14 0x53994ff48c1b6149cfe0ad6132bb3545a7fa37332707e1ff4e018b62c1fb653b1ac01d62767e5baf0ec1131091ac3f3369fd3d431374ee949f71b75e4234b8d60a6e9fbfb81841610cd6ed6ca1a00a3b27d30ecccca6b9ae8b354b64fa6164764e661bec276ca721f8b48b3543f32d27d302f96b06e5f2764e6630b2c38769fc504e205d3eb21f7d7dd03c4e2661a7a0a7d71384f6e5a09d640be41e24eb26631a94d48b199181b5878d653968660374fb311f111091b)
(k 7 10 0x1829a8841a80305810de58876531800ae99b09af15641b03d321ecb8474d1e8666883ed95b416dcaf06ccc3d16cb83b870151c1e3d65212f15e4d822ae121a81b6e178da3511710397005c7d4d40c1c31cd40c464e4407d5742417aea8c0e7e1094ce2c5850070901ebc13a7c819a800e7dc4cf1434309f86611091b31))
(br 102
(k 7 11 0x226a5723260a94e0d2f9a8a72f8d90988270684813839a8bcae5caf428114d12edc34e30b4be64b87f92e97a6112715f4e579395e8530d2e3589677a611272b09a1adb92e4e56090b73b29af03b29af1acfd7c379c0ec3fc6b5b8bd3b5ffd3270856b39035dd4b0d5f3d19)
(k 8 13 0xcecbc15e28410329ca7232bcb0a735ef0efa7352b05f198fa8e2226a07232602f489ed394e1e0d09042c520938340e5c0fc2808e26bea709019ab14341c57c4c0457c4c0c6cc5076660cc3e62d54629398ae20d8d4611c64f144c62939c5d69cacc45521c42868aec5b47a1540f6d0ecf4bc0fcb21126198796e33470ed0a7a4ba1c6a8f893b16975b8d6662702b229c34932b31c565)))
(br 102
(br 204
(k 7 15 0x4b8611509e5cec97038ae23220270730c68560d024612b2797256d0cf1db6928695e8d3a3962bc1cbe253472db4142c2346c3f0d17fba77abd3f5a4c402a3eab7d104626534b94a97632b8a41c154bb09d822d10be69ad610ac1cc49407d416d3a22fc0f75f6905cb12f26045a744af08c9469310ae4c2797079135)
(br 172
(k 7 12 0xc57d4bf150ca5c1b2f818a686cbec22df057e0e12e8f19fb815b585663be06cc48f0a4be5832977ff05631b511c02c7b98c2815b58c9d8d797c63f60d81b15310c825b70d862bea128a87a32260ad34251b2fba82b4d001038ef1dbcbf687e02a883f5f87e9fa9ee12bc36dcbf558d)
(k 7 10 0x362a8d4b9286f53081cec64310bcd131b70273b5bf3827312b190c418c6a5edc00bce9a1fe578ac7ec6774340d8841bb731076050ff0761fe7a32be0be1b5331488620d64e448d2342a15cbf682a52816349c96dc528387e2b310a93d590be7a2b056b1911)))
(br 116
(k 7 12 0x6409d06dc470ff1544721122472f33cdb87d96e0ff0636e1f65ee01fba58954cc8443aa858fd9786e8cc7ec64b72448eaa2690eaa3f616d6058840c43eedc47212f08e2a8fd85e28d71ae1a0f8905f2664e3f632c21229a43aa858870fd0f2268e03c06268791b7d1)
(br 115
(br 92
(k 7 10 0x2748c0922e209cd442a6b5c31710b750e2188e323026a178c40d44b02d7236e1aeb46b910bb106b81590d1b79791188ad12b585e290a428fe241387f81e99883ba5e3f68b3b1162322047740885a68664e35ce319bc8fd9aeb111b76b19)
(k 7 10 0x3319270111fd178832824e7609906440942c27196b1021fa032667a81273b0236e0b0cc9711059e80b9749c0c8f087f0043f405271901fb0b458710be4f4cc9c64ec0bcb1ac0e03c98d633230e128250b09c2733128cb5816089a808839ac98e232044828b1325910f))
(k 8 13 0x5e3105aaa396e07a8ab16169e3580a1092a3f0827058707cc3e2e50142e9840a4e7602834051f347e12b425014c51c1ebc0e4c51c188d91d4c2c7940e8e01e444df281d1d3c1a038ba6236128199b910f130340d0706c191886889b8492211cbc141993a445b8cc9d5ed6320481c0b23a78472f10b5ec2070d0231636627e00b036e8b03d48b810b043163613a2c050b87025b7005cb33210c938918101491250fb01491818b0b0f2d)))))))))
(br 158
(br 174
(br 136
(br 108
(br 117
(br 204
(k 6 9 0x765dd3ca93a587fb1d86d881a00d9d2f442f70972c71390357c75c39018afb25d5a3cca44b2c4343f40d274f)
(k 7 12 0x3305add448a6f002314515c02df3fa0681f6a2f70163ee01806dc9905d1c02669f2a4e871a8868d42ffa8cedb802354eb789e26753be85886cf81acea70a61a00ca8473a9e66c627806ce1984a8514a7899c4d85edc160bb1ccd3d4403574cdbc5b9378e4a1f96084a40604b2a96351ce0b87faff89e213f3f193dc36dc00f193ddbc0f1585173db914e3010d7d00ce7290b3b))
(k 7 14 0x16ee1855113e0465a88185a2bae8e52e8fc96302025642885010972c4f5da159c0ccb1fd9d943f1b8ac4b2895cca252ec457387dc4b8113c44ae7b72713c9652ce06761a0d4b4ba1a80840b393c2c13d9cb473be82d026f013b030719c260cd02030aa62b576025965802592b1f406db82ccb334f0de7c25149db28149289852570763fa9525072d0f))
(br 84
(br 204
(k 8 11 0x364cd4310cd46553164ce001954bd92b334374b650f3341f8de552c2b43017098a4e50f897ece6552e9c2427ceb9fc5624313da204806c59429806c4370fe2be27e869a0076e45009d83f43099513e56227c80113b16500c021fd889fa576099dfc50e0c3409008ba0939174124a13d3f42cdf89fddfc59c6c90f5c6721bf893c0247c44d0ad910a1c84afdad69d2e5453b675c01bfb90dfc4098f8a7c1885a70182119ae94e02bf608a033f9b7174cc28ca90a7a8ba0965afe94e1359d51f)
(br 196
(k 7 9 0xaa4311c8565532148a31ad4393ec295828a5d394f3a9e215bd44728cf99c9e1a1209f4e5603d427caa5d38481a9f650f11c134f0aed415ae8062b6708e2612c62e8022b805751c6704936baa204802ba5945851f)
(k 7 11 0x26fc5f44520c091f75f31f08a3e1453a831fb72dc0e298ff8048afa01c3fea600d448c8a115444500b3be82e39df4e70108a9e21ff39d8fe8033b2fcce3e0184a883e04a8806764b6e1bc6026740120d2a1e418072a761a39c0c02452988a1206f96ce3b0f7d65)))
(br 90
(k 8 13 0x776af16e3f0a0694c0fb8378cfa12215f47e9c08a2100eac28f86a95e0c4e5c6552c24ed10a972a21c013985d51fa702ad9e147c71129d818e285090a6013902496bc360404e686e851f0950fda04fa9612206147e9c0bc69c24cd3f90b7e3e1a6615d744540808d35e4313402439a44086c2e581885bf21434242c33818d22159c342c0059e154ca74384c3c02d3ca41c93f94530a204fa960da70965)
(br 72
(k 7 13 0x2f990aff23e25886beb280f8848d2a6ca2fea7407d80c188a388d404fd404a28ca578d4e29f2032a1b8870e1f84f3809450248c091fd96407945888d5e86428fae86c080e51615545a6907c4690f04f1f185215a54d943f0fed443870dc4b32d0cfc242a848d23f0a1a6619ac487430870a739749f0adf9f90e01428ecad54871590f5ed204823129583ed443852d0b)
(k 7 12 0x98110212674e0cc04998290a4fdc26052e9c19a9b2ca80f10296134e0cc3c0f52584b2ce869331f16e9f03ee12e3c604865af07c0153850bb14d3849fbf184f8c2b2d2a121fe6603f44b1fa9484826851f14c3f258bdc25960434ed4082b2fc24ca3f6aa769da9ee264036b2abf690333f7e30bcc0f1179cef6916ed812d0b)))))
(br 116
(br 172
(br 87
(br 206
(k 7 10 0xf5374b73c1539627f32c1fa37cd69066f6a155112ce092dd3243e3e58629905ee41b51b315ebdc906d445f52687f37e9581014f0992b88d9d34290914e7f213dda5b50f9632dc2cd51648bf0f107d91e6b1958101d1)
(k 7 11 0x20c3fe07fd5d720ffcca7ab246d0953257af62674bd7d03facbc715e24cc5cc481ff573307fe64bd5bec57008765700c48c7172b9298e438ff82e330199e11927d012155c0be384f59d40dc9282e5705c215101890a14f79d1980227a8be40c7b21d31a32afb322896619cc9fc973d21f53c4ae429f8b98d48fa0085ee417251ecd340a7f8fa81d199b7))
(k 7 12 0x338b6ec13e245c3b2332ce60aa79982603250f29c0ab9aa83b65aa97b8a7046da4280948a8036fa2122982f726789501177d2c407ea78ec852f90302f037242802bfa42d8becc88507e8248537a93106e2ecb09f6663a672c0c9465bd966a619a9ee9541acea4c4831533257957d330d))
(br 157
(k 8 12 0x3180313a69641e6831928c60c344310ace2d102ce2d9d10c5a9c671690cc30620c24c5f440868b30d19e5fd01d307c5f43cc6786c184700b384a124296ceb78cd06c29923187f662c9a92160fa43a4cef61206c9e1213c24ce1a263359c6f2384c29481a7d0253e9c2d0086f204c602ce2d8b03d4facd1f44f2cdfd9c353fc00df8fe1f5378dea1701094b3f02eb22305d1c1f50b8893f59630f33)
(k 7 11 0xb70fa0229cc9a94b37324334b3f1443185d06999db734c40a6836814f79d33231a6118fe76dc259fa9ccc42d3bea28487d330fa6625b71f44a8a1f6247d1f53f125204fa613cedb9289d3ee8b3431cea7c815a98d97924e66422749d99b713a9e4fbd8549d2133230f)))
(br 161
(br 172
(br 106
(k 7 12 0x5777ae83e0f01e581f665a9b8ba67284dccb03eaeef5d06c1e63c0862ef01a8d9a7f8b5150fbbc06febee29a0c2d43e5eed1038fe9b8af08cac27be881da83c3f963bcaf6a2b8fae9420fbd831070f83d3ecdb4cd2d)
(k 8 12 0x5089e1694bd94e2d399ec1b084061e4ca2a7bbf876a84df44a1550bccffb24093c2f3a1a7038aeded3d44a76c8fe4cddbd8787b6d1b29036a1b917dd038e2c5ec03a7c8bce86644c540be38c4d517e84231510623ff6b3256863960d9321fd24c87fa1b408e33f951b31729009a716a78b30d730469903d5cbd41ea2b85f85ec4cccd909a14f63640743065c88c0adee050a14b98f7df3239a142131cda2a56aeba28764518516a0f6d5dbde58b52b334337b0f2d8b))
(br 196
(br 157
(k 6 9 0x10a73018638504dcc47af77ae95203c4c3d447632d0b54e2385ca42303d51c4763130908c5131318ef5d0781e60ff2947b3)
(k 8 12 0xb3310628a5d14e355d1309ee46351741505cc48d44a4249f1a53c5382e034f8104652e609f7b2dec69cf99a3f2a72554e2eb2c7e5ec549533413539392acb7bd312a2d279d210f034a71b9fb97e8b8100d8534ae8b451b34f1a4815a9b88a2baec2e69b215d7614118488e992b98d744c2b13a261e5a4e3887e2ba30bbc3c4298ddebb162eb49de811751c2323a243c1751297b1f))
(k 8 12 0x5c9ec3c7b1ef1c25c435450819d47530f77201834ec14227a64e0d1bc424e8ad38ba0d53a4652f61234813d3271a469b90d027a61a606e4434e30bbc08c252c1a52697b0f013d3273d84e0b821ab3f8e29f252f61fe34c9c2750d3807d12789e52f62a3d8dda47edc0a918846a0a30646215b8f8348187c5115230d21a1f07c7b1534e9db80ff14454d3a6421e1458c63c718ca24618d1c34b19187981547210c6260f40806a26f8353b3)))
(br 106
(br 176
(k 5 7 0x3d87b5135075183cbd34f3c6a00784428feac802b3153353)
(br 171
(k 7 11 0x35109060210a9800948f81f23a31522a43fa9e6b252a70041fa2d3f5333003960087e8dc5a1695fc61687dc660db6d487a8736ff2d50a5e6b1d702853f41cdc9a54ae4a351b35f713444da81d46a9b36d2d5460701150b)
(k 7 11 0x3ea7068231f588d5ec2302f3d3230f1a842b71fb3006210f63f22b463da9c2894908cd3d948a8797e1483cbb9a42bd8f9985f7af6784266118d487331ec5f2066983ec0fb5f917c8f86642a20182f9d31f34c855c3994806210076af70a361f81fa37b532ccc2fb8ff9142e5983e07e406d5eea6142e83ad6bc130f807fc06541f936d4e5dade83f527aab50abee07e502e3013b23150b)))
(br 171
(br 91
(k 7 10 0x5190812a6298d8095338868121ec240447419c6811ff38c0fa8fec080a9b79060111886cc01d0aa23e07fd52a200802a2e2230903647460483c407e97a88e04e4ac8fe8dec9150077e0fd0ffcb54473048da9999922e7243c45cf38668e0ffe48fe84f2d2fa946a92199a89164493217a9331b0f6474f0246f925aa8c0bcf44014f7b091b150b)
(k 6 11 0x12519088c2c91ccd820a72b3337a5812388f9c8a86c04a114e66a1167422a72034cf0453998da982385ea5667820ad4352ae4594e66360053c1ff07fc04ac3704d096a091b150b))
(k 7 10 0x3b0080fe9d80be94e0db90181dcf81266ba0251c635bb1c670a809db8bd99e408f73a7785fb0a3fe398e6dea668e0b53ca7d122c670d7338dc219acbd80a988e29da3a6020ba66714714e7b5f9014b002fa00a98536fb6f90e28e01156733c27c054ccc6c699a61a3d8794e7b09715713))))))
(br 180
(br 139
(br 122
(k 6 9 0x1839cc698607690024e692b3105a4e0572b13274687c85a17c9b634f4642d0fc5a40fc4f41e264e04e1e81130a41ed2f602cd205f0c087e27a02cf20637518d25)
(br 127
(k 7 11 0x1181ac9d12b22e04c9c8c271cdf47d91118e61666ca119cdbc230a5ec15c4dec5a0092a7d33652708c4e1194b98c9de32835132d270170cd5ed4df23137b0326e06644759f077325)
(br 157
(k 7 12 0x53988be66a78c809d96640393591299a27ce49f65264c64a1a6302027659949ac82a2247d40473991915e83004427f12621898c4f0b431032783253d08599128580e5691a1a236b5a614c544af0fccc850b0fc0e32c298a384a12c0bbc6585065812fbc859816b97c346392e9a784487f6bce4ce1e57d94069e4fc43d31258d054855121426ca026f27e23125736f)
(k 7 11 0x621903fc666f34865ec6f144c4571909d220ccf92b988e2f5cdf47d23cc8aa27899ee242b9e86c645d806e4018928881652146ca3526200e14038d00dcc28b69fdec94099e86c23efaa4a2622347eb3e46d692838399f3e8af121cc46573d0d8c8893d22485a91b21544c4e11cc6c033998e1faad449e9de035125b50b))))
(br 153
(br 166
(k 8 13 0x18f835631ec0fd131701838461181d18870083856009fd18d81e2138074200b757200bd96e13c181869d98e5cb1c5c030a918f65b8688d0f15bda808580fe84044c0103a30230093898bb878d35da47c3e40042c3b0a40694fb6a0fac67611d18720a92d9c731b011301fd3b0d08d170b1bae66a0e0a4041523a30301fb2f92fc685f216b6938f9e86519938010f1351a4ca461684e0601b98ca1b7b2929c1707250f)
(k 7 10 0x23e5707c5436460789a23b986f57b811f4cf5102e7fa9f81b5078011301fb8101b507c485b28098186815a841fbe319a4038d1f3505cc6764605fa078e0f4ad5101e840c0303878b85a81c0f1c0681c4ef55c1b40c7fc4f8bf542078e509be7a0f17230b25))
(br 104
(br 216
(k 7 10 0x7f399181a35931463b29869f42308dbe40191a89ab7833a303746420dee3b0d01cd4291f51232843f51284331fd17e52a29607e97c3d0f4fccbe52a214a47efe72a6620761a10ca878731cc3cc733d0d286554c0383c8c27169552a509420f037f2adcd4cd4e1046525d512389f8d3d052f61e1eb7506b7a11f25)
(br 195
(k 6 10 0x1424629803a3299fc8d64c930d48dbc1f057472656b8ca31dd0919421fd284543d11af50aa2a662067be46119d84750918f841c6869a4a2139e91c03a15325)
(br 209
(k 6 9 0x6c8c350d48ca6de0fe8c3e06e8c1ba88f918a1151bc83a1393bd454cc400c511e83919d803072844c3c2354484289891a0629231f006460ce04de51315325)
(k 7 10 0x1fd221182dcc23054ce174204e068714878a647260d43c5081bbd4dbc0b07ca10b298562982e852c54010f8423d3b05c855e8fe96a23a841c542c1fc48ed0aa6720cd6a16366218803930541a4676142a23b930275195210f06a9fea5544843b2047a6a51231f2155e3789d420623f7942473153003517f02f361b9886fde03a10b25))))
(br 97
(br 216
(br 171
(k 6 8 0x284353d1f4843b1a94aa326094ec518684f98d148fa888d9f095ccd48c69289420ccfc7f43f514b07f1a7b509c85228a860c353d2553)
(k 7 10 0x123a62a510d55c8c1e8478d1f10eedf4c6b260a21ad31a91b782e2eab81a48c682e1a8193c182e035114d6f4210876530d01e262909e733d8dd301e603733513c272909ebf1a3e464a1184652678774a698d48c0c730949c270f09cbeb70f9244833b1b170eca64f0f5cc129fed6813c19dbe80f57304c032527a16304e1e48a7c588689e84ec73355719))
(br 195
(br 120
(k 6 11 0x6a26de006ea8d0d0d297a7262986a530f80c8c9412a98d2094691988f604c067653062033b299fc868bfe0798033bb74b950264e3e57af5f4733519)
(k 7 13 0x3036464a0fca21a2b3103e0f1587c8033b29b4c6a1f3d1ec0636322887a0191928a2620a6ce398a894f47b018d8cf1828c69186f93d004352351310531914ca2629e1c8530f919287a10a89881a351447c7ee35bcc57128a228a9988ea07d3da412a88e6348cff6b4399e9bc1382ae67a6f0d8cbe80994e4c53252347))
(k 7 11 0x918019c806521b0a91b780204d8602148fea582e2367cb7a13791a7a02721185287e80c5cec8d011b190ff423470a24241a846450c691abf246061183cb71321fa46762e4a1a48412b78723512d0806a2a60ccd48101056f2348e47c54331d8666a4a2b5a49f31e66dd49b8d20c6f95f539512331)))
(k 7 9 0x15c984a1f4218985515331174571f15c3c1ccf4543d255319094690dfa6261e098072631a324c06938a35a04a392a994a1887895c93056bfe62a21880c04a3a9929a8176341f89389ab8c82a51311f23)))))
(br 192
(br 96
(br 171
(br 92
(k 7 12 0xe0ff64c3de6cf2b4403d0a2c830c82c7139998fee082738f194a29c1c082c06e3fb3e9571085ef392553edefb214aed7ae666a2205147a01e4c0f94501f2956371331c4855eb085ab83f2518861266360fd0a3985b081b3f4365)
(k 8 14 0x789020b254cd440939c1d5cca0df45b20fe2c0ff2bb041d7cf24306ed46070fc58874e1820e60dda18599684bd07b12c20186f79130ec0fee4ec986c210a19f88621e6c2a9806178898e545851f114b528a843cbda9c7d744a707f764e86120cd8c8543a3085060103fb5e03399983fa399c4730f54300cbd73610b086d1712bf5caf42ead3872b45c42471737b07390f239996ec4c333f10d9b0a1fd19a243091b))
(br 166
(k 7 12 0x6f19ae2739e99dc5835c105ce4360d45c3fc0fe86f8da606e943386a84362e1fe06d2a3dea81ae7c606a2c1b27d3633b073081a60999946f0de58fed50cec10db9868e61e9386f4c030f40401b99c79c2c1b13e7e1aca768600746b21159cd406bf81b07229ec3fb380327388fe86c378c451e86f4c9536b29d802388029a1a0789e80171a117b7201c90b6b)
(br 176
(k 7 12 0x572c59c3cc710f5328436700d441ea7b328fc87c4399a9c4717b0d4afd70f5cf4c2998453430f310c0c589fd710d3e3631b8d38a604c88ba2ed1e59990ea1196deea201d1c1fd4f9d9c80daf5035fcbda1670a73e3fec81ae64fb8a18144cc033e1a07610b)
(k 7 13 0x9023cca1985654c068cdac2c031c55e4a974d41caf0340c7c2186849c2c915e9e2332155c0901b386ac8579d838308ece6bd4caf3a4574713c532d70a3e01c866339094510edee6707627cec7f6bce46704501807561405d3e763fbb272861cb085213c47e15ac2e5c1f0483ebb21ba1d0cc2048d4039b825c4377795c51713b4593))))
(br 90
(br 171
(k 8 12 0x130383b130ecac046501b531315c481d898e60e723286926652b017902b931f518060d836f23286898370aa6b22f42c1aaf4ae4f2c4b8ea970b0d2841c2b068f9b83d835c4430b03066e20b10a732e020ec4d4e0a83865390cc6e154c0b1469c28c2cb90aca8a143ba6483e56664e1386994324cea4dd19b8a5dec391424e29630d73929054a2a1270541ff51711f5a79309)
(br 176
(k 7 10 0x40b08e33aba30808855310a521605e78d44f31ce2c6131ea99ac85780ae806196bc054c65294039e35930ba04cbb8a28262912e0286196bce33a16761943c12cf1aabe446b8495e1960436d9335d175461a87908dd07da7d0c52a6476533a160269c09cf1a87b53dc8247ba33393cb)
(br 136
(k 7 10 0x1023307824095708407af025c4ec09388a71532d78470985452bc060eebd4c131b85733f0836147c2798684813650d6ca661eb204c3443e7dd9b27b21d94a4d9af00947391163fc20fc396ed90d850b)
(k 7 12 0x781e53029170f2848ea7320f6134f3459ac3c1342a999ac80985024cd1406c9a773a61184bd9d17b6ad712409cd0acb205accc2c5d0541f0fb950ccd41ed743c12e214e2a8b713b1944e8bb3c54ef3bce7160b87fcd58177916e61f66615a8ca1090d443c59b21f6661f964589d8b4f713b9e53de8a99ebd653b5993))))
(br 114
(br 116
(k 4 5 0x792e826a6148780698a984e290f61)
(br 151
(k 6 10 0x3d0e130641e2c0c8ae5eae20981ef4459b2071fd289d80e62521a0c516e206774668b297b0dd3b711981519ecac818d9c360e763204d4d460906ea257073127)
(k 7 12 0xf25733c58476590cc21652374664e038687316024e43da982c6c3cc59bc0fd01de412661a522981c4506d4c348308a3ea630d45c08860701e2c0da9869983727da185ba98819c34ee2c0d806b386c5c3fc0d869ec14b3c5b19d80d3931070a60b31610eac10b0dc0e0366e07337506ca49d1618b041f94b384e291b0d4319)))
(br 108
(br 116
(k 5 6 0x10a0f10aa6488a43d844aa7c645533ed42c164cc9c0b290f6b)
(br 136
(k 6 10 0x15c358ce1fd9f64ec3419058726712c72670d3b071ac191683878180c83fa02e20c9a838b21655cd46b48865c43cac310c58c07e8a44e7611544d739310709)
(k 8 11 0x48ec05ece58e2c90963fa510d00c1272048d988379d839840f6b0246bb11adfc6c64185c59cae1b0a6010f2e22a72198e22b8230ab96236620ecac07a1034de35d0b387971097424e2a29c9c2706bf833271ac36c46c644c07998593337864d40498865c479308644b1c6c4f2622613a2a039998833796f0c94807e5b196e6599ec985fc77b8902ef5918dde620cb3c6a0cb89d8350fcb8b93)))
(k 7 12 0x1ab4e0d07617b2167640971058810269d4c2f72e742dd4c406e76860ec1dd4264e03b6b4b219f9d4270b1036b670d898687645b187f3f6b076e27543a71904db20dac41bb64eef46f0cb8868861db88d93bbda7116760a82a86b213de9c03f53ddab1702459b28b4f70dc3ff74c4070ed0c649e4c0f064160f6b65)))))
(br 120
(br 172
(k 8 11 0x204da76136ce2636a7cecb54fe5b79de01c68066e7799e07964a1a4dc5e8e45407258d31054039f0e238cf9d8c806cb250e6ea1f87e12366c43fc1078d1820aa7dc6c098a186ccaa04ed96224ed948127ced96de1b5026e00f440e12cb319d2f41e1c47dc2a0adb82786826ea9a09b9cf83e01a3f71a061d88c388a994044db46409a34cb46868181b5a59c0c3c17018071a2940c73171907256b)
(br 176
(k 8 12 0xe316f608e4a1e0064a1e11894e212a21c58cd938bfc8630202218734323764c54c6796e4a71811cdb2007c6dd63719f0e302096ddb4218c803a500b8cfbfc9d868236503ca64a0191a36250715d8b2447b3bb70ff0708d961c45403a53b63076a687a652b746eb1c08e22958f8dba41b7605be446f191b02a207f94a63107b27b0ffdd2dc8b73136af0dd9e32dd9631aea0e0494d438bd994231ab68f6a732cf8bd389db2ca727b8ae658331819d)
(k 7 11 0x5881e6b6503e51e5919b23647ef4e206b648d0a83919dc980663228463e2474c3c007031a6900e038d0ff91351a40f837463413279b2fe1a8f63e0f53dc038d0dd10ff0f63e13ddfcca01c686b685731de88d07931a4ca3180f4b1a072a764a0d5ec351fcec34038cad61ada06312f743463a7063571334bd9d8381a865186a1b128b13b650d6b9519)))
(br 114
(br 172
(br 153
(k 6 10 0x813dcf99a7b0cfb51fb6d1ecbb008983c010047eed6062400c490e130130115336e4f67ea648021eff3e324683c29186d41f12098f615c344c0c9195c1cfd40f7f9f25)
(k 7 11 0x62094ec62128f263031233c02761480c03cb251fcc67c3d8270209cfb780e628e1884a00406321480c94ec03e68073906c69891a00cec641701b2c943aa351c2b7f314fb9f432348d26403021fa0e6d46ebf8262b1fb7901fa1a5e87e3f76b03120687e85b505107392788d130d1160e561fa0f2ffe7b04e3435fe7c531ec27021484e7c008681cc479654761))
(br 176
(br 210
(k 8 14 0x17c8b7b194013122dec29c599407c5bd8fce6863330661500776062cca03af83223b88cdec20c8d44765314ccc0398843836e9d80bfc8ca2f8ab7401126a23b0ec047d4c2f63f2f23291abe37faac61797b0041e09d188ea717a60844a6e886062cab18ca2258b7b0f6f28d5f3506317e94edc43500c863d89f6060e76320383d4632c94d48c10c64ec65310110c3c92994c46147530d)
(k 7 11 0x5194c01c8d7c0fc928ff246f62999bc99e0fc92906dfe2ff87653d33f314ccc347b2faa0c666a1a8ec1fca98d43510dc4ee2428b88015f504cf6e23d94cccfe45310e984a6a8e28c6a472302084d46214c6a623341a419a9df187e80f4354cc42534dc4ec31358901483a9929c434d4e3ec8c8935470ff))
(k 7 12 0x7fe987a8c2607f88cb2a68e0943d4722298a70229cf80ffa311c1fea63f26201fe8ea6488a3470ffd314c31a395210874316446d615c1c270d01c1b3f221e2446286018da9f236ba30373ea6324988ec12b988919544928172ce47262547488218948872c1245123f23e623a269489bd31810642243c672c2312a385619134325fa0fc7cc9a8e3643412a389310ff35)))
(br 108
(br 204
(br 176
(k 8 12 0x46a04ce8be010b14c3cb08589d531842cfd6241a8fa81fd00a242d847382e7e743f453008d4892e67e74175a078899d0fd01e0cc3e2d8c0fd90461e09d1adcb24c162c82602c54a53ec044fecb44388d453a23f71206ba312006767c3f4ec0d3545a1e17e53a2121a614e3460b4ac0f3568491612eb93d7c1c0b1a88c46a882672677106a4e99b6b443338a781e092742c773e521d87d43b6323ed133a4af28e0a2d3250f518ec253591)
(br 172
(k 7 11 0x6218c491c38b662444cbe592e8e23a25ae1467c3589a904f29331465cd3c6633a0341e2e791965c29194bd400a24fd4cf0087e86a01ada90a81a4f8d31613540094c48594ff0f256022d428023cb28b4a465bb971762d0fd0b6b40f89256b)
(k 8 11 0x6a9472a29e693f3a12a443494988f80768848954b01f343e5c18565972648a55964a057aa15e8d3824de453a31207fca8f988070305a790f0041cac18a441c265cd41382563ad23001232c87b5893328954b1b5e43c8681dbce5c9c251264ba3127632a146b28f3c6b07f674cd640f8264c8c11a7424d90f3640e764a8e0cd941c43de438878ec34573597043a2510060e76352591b7)))
(br 210
(br 172
(k 7 10 0x4b802de470e44a6239e5cde2265c2b898a5bd1c6515944654717dbcc67477b78cb2e01d1c009df136a076f1e43238b6634340c804340e5662c20ec2bcf25066aa44a6b28cf00da90ab50395876b5134340c3b0f976b)
(k 7 11 0x764204e0e763205b3a4a69c881b5302fa5ce8dd187cc400584d61e53193306a014e848be0be533a37460093a365f530251ee5182614118047d45949ceef93a0f29f78120f24e8d8d1c1187a8c6b2224cc6d903ea1fa0f4a01c7d41938b180801018be0ea612c98b925719d3b6f))
(br 172
(k 7 10 0x4a31094dd3b0fcc62446b7a5d1c1f25c3531e325c7f250d59e625fa1a72c198d9892e3b374c7641ff18cdc482ecca24630aef08ced1e7415a14bf45aec856f3125a87eb46501e35de854761)
(k 8 12 0xf24e35000c88fb092a232cb2c25910acd212d2893791491201711f31353309d6cf19181ad90642b97070941905c941db232a5c320641c949f8c4513de75b312764981cb2054cc4a8a2758c03c9894ec8d1c1d9283597006764a0e1d86b2fb20fb0c8db876531b23f21d91e746c81ceedc945bbfc8b77f90d07e41e7a61a6c68f3a46589b2f2d35194c479d3304a66b717d479675f356f))))
(br 172
(k 7 9 0x5780d2527cec009c98bf862ef578623e8e1e425ad4f10aa207f40c94ca1a00f647e72194340e1f476122467d6a2c030fe9926915328fd8c80681bf8261181b4a2fd030fd07c0d03ad25081478516e4dad03976b)
(br 196
(k 6 10 0x6b048463103d4f20d9103a31b2f2378681a6f47530024635964468e12c8802621184b236e389924e30c88d2d6323e04b8c6543fe441c25e459cae25d90dee3311651d8c256b35)
(k 7 12 0x270039acec649f4c04e0676090d05b16271f1220e2440dadb20047e50716048d7064e6b02018273b970c86a57bbc3587e89c0cec94365e47c1f08a9e2e73b0d03e8f260f823913503e4e5782491030d3b258101a1f195f32db8d95f32806095194f4c00d468c0183b64ec30eb97caf2feca986906b740803515f356f)))))))))
(br 154
(br 174
(br 136
(br 188
(k 7 10 0x35ec7d7300d7b030a6fa35732147d9c7b398f683253707412ae48353810d03a7da735c37448b73077ae27b5c746a6b8feaa6ba78a65bb5e047641b1d886bd848a735c2bc60ff35c2bda3a3eb99ae27b5c74d70d7b19)
(br 204
(k 7 11 0xe67b006f609ef6a6e6428fb38469907f5320212c743e2e0f9881e1da9c743e4a6e02a352552dccd702f2a963a4e68896098fa78681b958e52c1c835bf40b9ca5e88510951c2e7f22552c553e9c3f90343ec278eb34540943477626af6120244b60894769c350753c0e83e6c586acd7b2d)
(br 196
(k 7 11 0x14c3e1ccd43f061582ae6398adec0787d14a6ce1ecfe453151a84e3f7e020685f92b98787cdc0fa9d3c0fcd2c49ecd7b2d00ff2d4f6885b9a08e72960b674c70ba5a7d380f8fbb8d3d9a1a2552c3e0a32a174b1147c3ec73318052a833501e4a23a28a938633f9334de5a0fb19a4a2a0ee444763357b09)
(k 7 11 0x9f6013781f271f73e87a5102d1d4f0f1000a78a8eb784f05d2c24258645a9e3a1f1f7013a2fa2882584bb53c3c4fa02744834f6f0194b270ce0f9c894253c7dc378c0f4e82f2887d86828eb87d85474950360cd45f303cb40ffca85e63b33c19a8560f0c81e1d04a28abe906419061a04baf060c8a8e9ce0f77de36f7b))))
(br 101
(br 166
(br 120
(k 6 10 0x3e7d1bc588abebd8078a98545c05c56552c01978ec63530d1bc07cc8abe8ae256a82f7170de9d2c27411f3320c0d1f709ef6a7150b)
(k 8 12 0x29c410d0754e1fe0061ba669b78820d1042a3a220bed3044f037e87da9889bfb43f8b7ebe86b981f7e30b963831ce762fa62643b1703a562586f38d5410f12c827ba6fa07c344b068963e560b4e61ea7d0b47cf404a08b7172d0f331f41f0a61fcbeb186f38ef410e8785f220a98534b1f3d11270fa1f2dcfa821a6836e330fb0e6dfa410f88868278385874991f03ec221a56208332501a667d41d30169e2a2c4410d63110f02d20c5be89e411d01ee1f6410d6f7b))
(br 176
(k 7 12 0x31c26742ea398cd403d1f9c05633b07b06c19a82a20c183dc04c47b07f4220f70d1121ef7e3d91c223ee384809d10fa67422f9905ed747b2d2f18e5e679881d5d0bd4730a4378ca715091ecb51c0f701f61a5f32588840a3b1c7f4508687b8f67311e101d4fc3066812f992c829e1a25b85cf8c089fd8ed83d3150153)
(br 161
(br 196
(k 7 11 0xf83c6353284139ecff47e0c50858030d3b17f423e04b2715a13d879b9422d4ac07a10b0ad425e035cd42a60f0c7423fa2c9f2d50153dec7d740fa785ac593dec0fb671c8e0f8b93879682e291b8ae630c66a8eba15c2e2a1e238313d1717c5a2c6a6077420f2713ec2713c1da24b170d0309)
(k 7 10 0x97f009179d4f7a71d61a006122e03dfc17158327d30d3271502e77d70207834151d09e2a3e20c3fc8115357b03f0602a7b833b370273d878a88b0af381e0d1731a98486a2f0e7ce63535d1100d16054fddda02455ecacd11debeaeb05db22af61e0d45bd62c5eda216a78ac088327bc582fd62f40eba588483f7b13715a10b))
(br 171
(k 8 10 0x7bf1d384f72f1abd86b020134e07c122af6560131703427583e9ee1afa5089ee1a93dcac35477f00f7a1a92843d45080e8eba012f58b132170f120cd7ac0e81c129e0ddcb6a005ece60e092b0470720ed57413422a16278123989ea9e0e8e06aba1a854041c5d090ae4e7b1f2b07c0e0f9b81ac1da88e830713c7d7483238a62e13421a83e6e0d504ae1203fa1f71adf82fb7954703e3ee35835d0d33)
(k 6 10 0xa1352847dd745a05404199ae383357831465086a1a12fa5c83fe01150b1708c0bbec08121e2202c417b5f916e5d0d0f70c708a5942821231dce6aba2d7d2feb)))))
(br 91
(br 166
(br 176
(k 6 8 0x3b444742983df8c340dcd22c5307b9f435cc39c58839a2790474198531107b87db7e87663410d7b)
(k 8 13 0xc6085dc9a67b08be83b273d8f83d979986639be878817eb369326607c9c1f20bddb8762f38ee5f74c07b9794c737d1f70bc01b91cdf41fb9a14c6a6221a039be868fbf184e13bee9853a58353c0f86e683e4e665c87c18c753ce6a6227a169040314cfae61a05a03b7d30b4cc730e889384a3ea081d9982e64544f2088bd878e64483ea89310573c056242ee60c011ef4ca709ce7a67b7d05a4e0fbd9989e733d858b80239be8c603b9a983a273d80b1573b911c9))
(br 171
(k 7 11 0x554415470b01b0a660e835befcc90743e0fb8542d3cb46e0670a1ccd6060c0f999e9bc29c083e660cdd61e20fb8fe81d4f150b475d0fb92199d29ee1a23ec3a3db7ba889437bda089b748684f6f64bd9cc189e038664a1a29e48b9d6198b87b074283fe1f55d394709)
(k 8 13 0x5a288440c7b1120222fa0f701df384a0f2467c18445dc72f1cc1dc08681cf8f4e2c1a1cf85ee0c33074e7027bc703ade2731ec3444040fb8e7061a068899a733302427ae82474e7021ccbd5c2f68ea61050a7b03214f706063bb7bef1cebc730e8663f0aba03e666f05a780b7313805c583bd879683e0d07cf61e6e08d3c1e07aa95a17b909c9e3e3983c05c3d3ef94630b83863c70799bd80f31100d0f3476f05cc666a627d98c830891803a8a78f61e0d17030925)))
(br 161
(br 76
(k 7 11 0x2b08ea70a0f21457061cc1c3783bd85e0b39cc6a70a323995bde1841ebc1d0f61e1d1502cc47b1f2b0bc47530e6a6139ec7ccc3db68f706162b9de1ee058a81ffe707fc3d33635311855d033b501736f60e37c280bb5188b50b7b0f95969360441c8c778c53ec568f8c4cd74555c817077b0f1ec3eb918a288e039142c27d8b88ac622238c43d1715a7e2d163335309)
(k 7 13 0x44a1215de4e6602e661205e842c0b9382d27330882c7c07f780ac20166f422b078b8096f63b5150ef5d851b87b8120f03f9c0f1708a12c603cdd86e4ef39cc20c8cd8ddf0a3bd1c190e4cd8c208894e662e12a6538df021447c5e532b42e126628adc45b913ee6417eb0b31))
(br 188
(k 6 8 0x3a020f71c63b721f82a4b6b83f6823aa62e4a63a0754c2b1fef0fa5e5303e020098d4c017d45852701a0fbb90dfa1aa60c61abe6fa07a9f4161d1573)
(k 7 12 0xb93e8737d1f71f4730f76f07dc66f05441a117cc2bc6fb4e0762e32456e41ee4e1cc3ddbc43968340d730822e0af05be40b8ff876634fb0762e023fa648ef99649fb8a8e700a287b93bee98993b02e5e621787b8830b9e87f6d3015314f42169330a4e3e054de5aa139a9c730d264318ec5cfe44fb3bf24549df4cc2d03ee7f22d334071d538aa787dc113c55cc0fc354e3fa15a10b))))))
(br 186
(br 172
(br 96
(br 188
(k 7 10 0x69e19012aa1f600c3f244f38f7923203d53c1a869a3f8fe0360e883f2aa0183c0e094f151060f1df20e94457187e454912387e41bba6a0fc3d41f303fe45890f5030061e0bcff26d407ab990ec94308b22060e7781e450364849721310c3dc27cf690a1ea7f030d75)
(br 230
(k 7 13 0x19eca1c10f61ee01a8705e401ee8ffe66fe6a2455a04bf9aea94207e4660243a8654d401f04f3429a07b8475087ab6806a13338c1fd338b00c8a2287ab8c09337f0fc0707a81e0af9aa8010f51ad7c5683836bc124f82f06f187eab400935ae440dd48704a35e0c89be2f3587e879687200f8455019c81ef0ea1072842460dc9543387a818780f7750d43)
(k 8 11 0x4a1e1e203cb4de37f04ce514d1224707159fb0a25a0061e4a2a07f41fbe71939c27229a116b51200c891cd5ac2d01ee738c8fd828d6a841c1a869a448430dad205c607beed09a8a1b50454fad12b928e11d549e68a1d0838a829ba2d00f19750f106450b6e88c107b8c8fd8550340c7f4a22841a7f820f7434d07e50641ee91247107ba4888fbbbe721e23777ca1832508ca1dd0f7352f)))
(br 101
(k 7 11 0xcd7a0707f42a1b012b0bc2212768bf3f75502236be06168472d0f1378ed408788de81253508eea19374d4440062cfdc6f23f69f4058115730125fd12f4cef20062c07bf0e8847543c87d8c8194d014229d154f00e17b783c942b2383f04b40701ff0fd4f9d028778ff97e44446dec0906438c5c64340d2e8dc1c14556080d194b07b8ba19252fa1)
(br 91
(k 7 10 0x17c0c3ad38481237430064a259d46f2d2248ee3352f50d784089bdd447449aa180387928c455cc5b8d81ee1b17a8376e13c373a13c1c1454c41fc1fa2a9e5505ede0f2d0c208c5cbc3f55a364a0bc221ac901f64a110f0fe5e111b197b)
(k 7 11 0x10a244550fd07731cd4ed9a1056efb5078242d0d85a0b412362f36310645ac20ef60486e863085a151718b99b2309bd082f3f03ee9c117319c310c5f030ac9d090ede50d84a19882f0f1245c67d1105dde6106512064a5490c0515317375))))
(br 167
(br 96
(br 192
(k 8 13 0x19a80341431bdc033907bba86c24406828603c4e4430f7750df18bd0141c8a8e06d177c35c71d45a1b4f700975390df1d385a23c79c1e68331c1f545dd350e57f091b7b045e33841bba6a00c7e7201f09b21aea0481e27e36be10c0f30c82e7aea3da9c6c3c4c70652bba3751e3cf226a6629ca7bf11140ae70f50bfce1aea01bce0a1d49bce8a3208ae76fbdd01bce1e231c3c0f06f39128abea418799a87e091b11)
(br 182
(k 7 11 0xa741f1809a3a871f75bc23a243dc1b0791c8bbe17ea448fba2211cc42297e8dfe737d1624176fd084ddf471f70047381e3f3bf121880e5ddfa137d1d8cc717e98e6c80f7e84df1cf8edf9537d351f74031be028e1f80f9c73876de201df0f9133)
(k 7 11 0x477bb709e410d87887dc4721a683eccc02e329a0fb0869a0fb9533cd01f97bb70f5bc190aa2e6d2387d8550fb95337907dc220183dc00c3cc45047b0cc22069a9e269050c03cc3d507c61eee80f70fb0fe2018fdee81ee030f51f9330fe2f96e81886030f711751ec11cfcc4f666111b0d)))
(br 108
(k 8 13 0x350d5bc0dce832048de98d4cc2243464471e44f0d0fd03c0f472f570862c6660d53a3617a98cb5bc1b1045a1b197d0b40d81868792d0037f0d1b9f1e51c0d8cbedb94811412689a11105bc3cc088694282044353464088666208e0a7c80f18b0ff40fd11cc3ecccde11d5350ae560f0d51c4891de6dcc17d0bd79416f2d130090fb55012aa0ade413aa6a26a7c417d35444641ab4d5c1ee412d97)
(br 120
(k 6 10 0x240fc9983f0d53be8ce187da70963d174d44b197d13c2584aa84be312f7466dc3412a8e174b3d00612aa2fc0403091be174b5d3529c07d9f5bf49e4b0d193313)
(k 8 12 0xc033ca6815f1d386fb79f44d2fa601a5626660204cad7485034aa26004c44b970d486757da70900c75135f03dc197d01ee267d25c3516bec5e988e0de0e13757d5f0346a08e621a068fdbff86a9f0d51c3fc7904a0607d87b8681ee6bc61143dc0f71d40c9448868868e621acbe680cba8788d5f4cc0c86a5c4b06419030d2f901a125f0c8be068c9aef80387a88a1a3217f9d060c97d7d4190f3357d1173))))
(br 166
(br 192
(k 7 13 0x4d3807ea58990c3563028688b0fe2861a6a08a122287ba88b98e7353386c1fc50d348b350d06bbe09f27f1434d11e2866302806d66a1bba3a8f44d1aa281236be00f70d838fa82ed663353308603a3077ba86cbf4c63ff3a284803231cc068a1e231a0880d4103de534309ac3c078350407c16f907b8827f1b01a827f11357b)
(k 7 11 0x21877c61dd08684d3b0f21fa6f76e15c1c865c9ec0bb098d5c3c2195e368c0b87d861358fca681f60ff0d73e917bd33b07fb1618c87c61a0d9221fe03eb58c0f1fc6c0b87d86a18030f6b8d1acad04e441dec37c262cc203ec350ca518b1c188fa83fcc7be6084d862e0f426a6614a48dcc68681a7e209ef61fa6609c61a025147f1b1834a97247743e343543d041b7f7b3511))
(br 171
(br 117
(br 202
(k 7 11 0x2e667f4f8668e0551df44589d082d2a85a154f0706caa0d8553e6dec1a999c6409033e1a8543efc61fa13ddbc662886e04b70fbf1d684f713a1df0a14f7b702bc64f77d0372a4f7331716e7de306af30203ee54cc935f47d1)
(k 7 10 0x16e1ac083517330fb4e3e88d50d39a998664b4a8de23a84ccd4352845c5f3da3be8387f88e3b07dd4436a886a5452804a121c191dbc00ef85d06666a28592821b1c63fea55b807a50d47fc1b45dd470560df47d41bf8ca235ad508230ff81e35233177d63))
(k 7 11 0x20c0fa8694a17a741f188abefa284a5470f68ea183dd294df0141f1b78be832869439c597c7cc23ee8df3067dbd2842e268051e9e048325544df4509a01d113402f6564e8f68d0ff47135074266468f2357b0ccdf6f1facf83533a1056a1832845df4688fa86b3a3783ee7c6f0d4ce841f539d3a2e837d0d3b))
(br 169
(br 136
(k 5 7 0x311d2216be8026a0e3d87b01731ecb43c9324c4bd11f52b48e16beb18aa351109)
(br 96
(k 7 12 0x6e9ae381a3747d41fe6bbe01f6867181f68e361a319ac7e436ae46b510f106c7dc9a0687dca94a0f707f87d4d636829a998018780612a2019d80ddd2941eeba04c49a888a7df00401df1f50540deeefb18e7091ce121e6268550c091b1110c7b1b1043604e38368e3ea1ec3c12c60181e861a8488c986a110042fd2b9a8386e47a3057d)
(k 7 11 0x3def88e63331ec44242751ccc89110f0c69d7b05af7be34d5d72019ccf66a275446ab9c71346a7b0c61f728e00ce67ba31745a16bd878f613be662f8c6120481342730d5ed1c2b838733d9bd18ba1e6894e8613befa00f5d7d2b034be062a80c242fd183c35097b1193)))
(br 165
(k 8 12 0x12e08d180435a680f152346c45f43ebd8cc699980b89ea8edf07137d0ff05639f08088c33036b0130fd33e88ab83d8790c199a32fa60da5c0d8b88edf57137d070ff00793b72944741c9be82e663ea1a61597076102e1a1f45f1c030fa0fc83cc344c5c8c44ec011ec2b8387d4d661130f61fe1f5937d0614703fc046b5713002f635c6cb8070ff3082e3eb266600e4c04ae806be262048e26e607fe241349c1bd8153eae8571ff8906c378cc8bf41ff570f838d1135)
(k 7 11 0x8e2951c475d1ee0dbc4708ef62388ce803a56394a17d8f1cd4130be931301e885a3180ee5ee75bc24024061fa4711275a600ce73a1a4e90c444e8d93a5af6de1e698134e4e80ef2f6018ae0d8be98684ec9ef89d9330c191c472b88950ef887060661a56f0950fb1ad28a183570b82e3547331068e05c3c0f47184dd579d89113b)))))))
(br 192
(br 171
(br 96
(br 92
(k 7 11 0x6c8953320b69b2fe2fe89a819ffb2161f21782da29ada00ebfed9950145eda4ae89ad88da36ab90a179f9c86a1eeea6c81cb983818bae90c1a5e5138bdc1cdc5f33f893e954f53a4fecfd0c43364be433f07e5e43091b)
(k 8 14 0x4a9aa380ff87de541c3dc254d4cc1f70b6d0dc2f3f2bc1c07688484119366540285b6af9e48160142c5f0e60a16ea025bc050bb1150f7920282a8e450b6d1e94e5f29cf6aa1980e097b2fd886ea28398c0a0ff9bc733d2fd5350fc0a039b514173d190130a05838150b6f03e09a705a2a19c873350d604225b4e66a0327e73358b33064874e029b3622680a2a0ad8b682a323041d0c2e842f8bef27e4294e5f3f5301b8fabde88be7b2f033372743091b))
(br 114
(k 7 10 0x6af8fb856a1150667b2f8ab7897954186404959424e1d5740f7190ddd25c838b811b48b0687c82b2706ca85e2cd06c181ec19fc8c9982f1da0f57507390de9612c1ea0eea1abe6a0c8320cb7d97a81f236bad48090cbaa18290986f9d11c15d4e476a2cea0e56a1150b)
(br 90
(k 7 10 0x5f1b9424301aea3bc60246c1da0424544e8d8a19d150b006091b136841b8495895330d35172bc3a2b1fc52134b8483a0a8d41c1a8547d41a8547d4bdc260409ef0751d5d2f96e3aa183e6a71509854702a1b7b13434118378c5ddd254cc450686d7cd4750fb843754d1843b05150b6d)
(k 7 15 0x9cdc07a70da0e1f01c8613260ec4bb55d0273b0737027073b31848073b05d8c644c95012820ae9ee2e476ae67621f24ba6b6801cad436226291504c09291b056a1151686c1b06c54a42c1b6f0268b5f1e45b0607fb12838bd507706fe718092b7ff429bbde03ff74edb4093f82f31b290362a0dec8361fe260ec34572f2a6a03dc366a418373e6d4d27d2a6d15197b))))
(br 166
(br 177
(br 108
(k 7 12 0x6304c521b5041ee1b4ff2346f291fb2f03fc1781b130ff170fd25c1fb8d8708a6f971be340cc1208e6de520e13c40c7f8d2843626296b0df2ce36a086f070a43c5436c2079154231b7c630f76f8b)
(k 7 13 0x78be3603c36660b9901e61a06f963330ff117abc607bee9fe82f72f039ac7385f743fc6e93a9c1a872a6a06886161b1bada8a9a2181e615c713e5e4fa1efb789a12a6a2586e862a4e6610c542c670fe826823f8d868dd079ea8dd12cccd44b1595036f24b9f0c243157fa7a117cc5a338ea1eede3098c436718c0f36f2287b9a82199938c161218597c6f1beec6f058b1573))
(br 153
(k 7 11 0x11456318781d1b2e43ca41f06982112b0746c4c318f63e6f98c344e8404414c30fd858f81f7f045b52a1a178418700ce41a6a7a00bc107069f8150b1346a1a074218e6a1f91978d8019a978278c288822046147dc14ef019a8fa28ce4116835dd08a6a66112e4463079c042cfc1108d1e2b9357b0f8d)
(k 6 9 0x6a05cd47d41ab9816b902c540b4d1bfce0d8b9ac6a1819e35340ac6dc85839838b9ab085ee09dabbcc93943ea8a1b0120d450dbf83fc911915b63403d92ea16069193217357311)))
(br 165
(br 136
(k 7 10 0x29c54a70685a1f2198ac683b157b024e600c6807d8c683a09d115c3ea41a3b98a8009dc680f575736d110236a3f9b4ec3b0c2db6b120487b088787f4f9046c4340c2f08c49020b99cac682f08c484e7b0bcc31611837335)
(k 7 10 0x1840ff1e9b48d1b185b253e89ec54ec3f8d83b0ff6d0ec54ef1181b0ff31c462057f43f2022a77a21181e61191f602da771a2218624110ff4e5167f8305c175aca8c21708c08c20fa92a8ec7e73b07413dfa20cc3c45f52550666a222d752a83157300c018387f9de03818fa90e03433bc0d17118d35))
(br 167
(k 8 14 0x39c955b8451c3d8cc430d0f907d4dde73503cc441987c9344a87c8588f110a02738bf5757d5b4451e34a72f85a5f733d8e62d1a8e67a261686cdd3505f756a8037521e88a2ffba39f1c7f53e1e6639ec690a0f70b41eee616bd8730f30ba1ee6a2601e0d29cbefeeea1f9ec6c7b2d0f3174d6351dbc090126a378826a5af6044245ae609ebda3f87e4735f30f5068798f43b2577420ca998e68911358d97)
(k 8 12 0x7382215470549508672a115470441fa7d87f4549528c95071547c98d06c688231b922a04c2e861b13a90c7f54e34551dbc088022a160023ee350706a6d1f74abbc7dac1539cd4dd113b0e7168799ce6bba0095cf4c7636f3742b87fe38dd1eefb78fe0798be4db1a0558c0323d11117c1fe778fa902730ce350c182ba2a3a0902abaf639c2634451e4c009ce12220f5cda2029a80973027440ae8c6889d81f8d254038d356b9745)))))
(br 120
(br 172
(br 96
(br 198
(k 7 11 0xae1f23590d34219d9ac543080c371332a061f79e0bc0cd41bb09d80381ec80307136b250a21f60f90020e2a01827c8184c541c3ed62883e49a2c6d46081b241c54ec142a9840d43370b1ed1745cbc1ddd8350cfc3caa81a79b1d931)
(k 7 11 0x1cc738b29d3c6a1d80f90d051820e6286218542780b622a129bd0c5710c54434d193b0023ee33268476107f4149e0fe985b3622a00f829a151900e2a3041d350cc67c00ec3722a00cbcd4433b04c678381b584d02ec907153b0c1071547050540558644153b0fb07dc6a15431995))
(k 7 9 0x762186cc4fc3418cfd39b2309de0ba6584ec626e0269c3bd9cbadbb20ca0418bdb64e6da0f164a1d8bcd66f028159f17d45d04c581f235330ab6988268567cda76258daae5e1cc1c269d89ada07d86a1f74b950d6b1913))
(br 176
(k 7 11 0x2f2980781352504c3d0aa746b4e0d7449d4f7b04c3da9de489d310c34943dbc8dd1987c8c27f21a333e4689f1b0631fd79151a92c09d81b14c3702f211b3e861a06c4e74a704cd18d813531)
(br 184
(br 166
(k 7 11 0x1ed8e541e0c61a265e099dd133be672a6b220df071307e6d0d53e197988da0aca8260fc69861bc680e264e664f815c730c7213df95a703e26f61be666a025a5e30bd72df337f0f92e425ee866fe1f20db0c0620e035ff4f134d9f0b1dd3d929baae178b15ff134d6d0d3b)
(br 171
(k 7 10 0x54fe763f86d3b1a99e180ccec1c410d92c267417b681784805b4cc346d0cd022a3e004cc269987f89f3026a260da0e1f01b4f76d0d3b0360db6869781b01c1bba4499b68dad181358d)
(k 7 11 0x7c0f8d4430ddd3b8d06cc68ce54616d0dc9a1fe0061fe0e616c8a9dc8815c4c811186d1987fabc69ac881989a3807018984826038d2f00913273d80901c4bd1371306e4ea7c315015860193dc071b80e54246ce19b227126600c249f035b40d39cae672a6efe1b86f024486e1bdfca998134e07c80395350d8d3b25)))
(br 166
(k 8 11 0x7fab80fc6ca8e604cbf413a595631ac01c6a19be1ff226a1780ffdf0821f2156d011ccd4c4730fc80f97f1f057a702e033fd8d7f09dccd42b8b1dd1f90d0267b20d88f855b415358570f906d34347b15c4f4d0d0624cb1839ac5ef27f21ede407c934e4347e67c3901f73205e94d4218bdc8d625b090c570c308a807350ff01a06860fbbd4e0b80c343ee345700d8cdf6e978030d6b13953b)
(k 7 12 0x2d637634bc39c19348b8104eba016d01aa7d1344e61fe1f8dc0721877b3061748a1fe020347e40fb0fca7c83b3f1bc7a837c641896d8d310c4316d0d7aa7311f44730061bdf298c6343fc0ff988a931911db6c4845c6bf88bd581244b93b6d830792f470ce260555c35ab8bc0e3644370246e266c8ae6e39d5cbfa5038d3b9525)))))
(br 114
(br 172
(br 210
(k 7 10 0xa600fc2a62a8f1a0a853098aa3b78be2d0661f2113780fb9028de222a7611a1f39e30dc8756d0a88c89286f469691a4687cb681f21987dc8ff6f7543234474fb0ac8ec214c0e8e0a2a62378de5a07ecc9311f737ba8011bd3ecec0161028b90f6b1519)
(k 7 10 0x3fd0ff6744687ca1a542511d524346989a8058900b12626b4888d0982a38a811146078d154705d1ff06e1e66308380e44948d12222ea0041f9119115192340fda36248d477504a5ea025d50c3906c687c8ea3ad490c0d8d3512247235bcd0c2b6122407470515316d))
(br 176
(k 7 11 0xd44b0207496be1a8358b197b0c64b0312468b431a7d889331e87c8663ddf07a1a224a3d83407d86f1887be3d82187bba86c18ccf8be20cd4151ac4c089d3c8377c79068870617a741bbe1fa7f9f3103a189aaf85a357b034511ee74247b0f044665f5314cc4169997cf8029d80ea69d0f31a82a01ce4157935318147)
(br 188
(k 7 11 0x178893b0d51c8d2367cbc0e8d6041d6d9197009353bd4c03fcd57c0387e86a53295d2317c03eca54d74bd1c1b55c3c5e359115c9f032753dc3d0a83fc0d9f5f01ada4fce9de610bc0cf624ec9407a2b126a04eea3a01e2ba61d916d19)
(k 7 11 0xf4bcc4078367c22cb67c16cf87fe98f21e53c6b3cb4cf40f51af346b791f99f153b3306b450964e620041e460403e24644504e33c603dcf624ec07ca81f3972f25d151c4711ce4138395989122f0979500a3a2889451064e892b0e41279224351cc403cb81e2159309d1a8925916d11d1225d1d1483138bd074703624c46b0c52e3e64ba788c2766791813335))))
(br 108
(br 198
(br 172
(k 7 13 0x1fc01c3dc3e41f1107c551e340acf81773b744624151993316069b2030f8d912513ec21284f131ae1f1a2322322e824510d81ee250d97a84a19b71921b0515290cc3206a4d5f503e46a6762190a9581f2350aa38054f1b1332403826c4e405268553c37a9353c03b10d8d31)
(br 188
(k 6 10 0x13aba49a5d142e929791a2351726974509d4f79f2388ee74e88ee73389253b0ba1903eba090cc586a1f8d250413b0d1a8323b2e064744f0c8f81f06a7b866458087980cec01359391)
(br 184
(k 7 12 0x635101fd0fde301b5ff1fd41cf8370fb0dc551c27bceb64c3127601f8d47252f07e40fb08a807130378d3e1f2320bc2f0687c6b1a4a1a8350ff070ec6ac3261d8343a40a24026b2f221b93c252b86c24026489a1be309a56c90dcf9cec9893b0643ca7d2362192b0cd1c196486c2e99a39483e0186c69783b5702495023755c4a561b3531)
(k 6 11 0x18a45e4049dd8812a3a0d1276185ce7630cba4c978900c88363718c2407db643457064880893116347fd23126266034571f0a988914118454b113c6f5b10d18c9f2f790f93b19))))
(br 204
(br 182
(k 7 11 0x1151c56c18c23cc5c49889761910629113379231a0c6246b08c8cb891378986291972463418c186291898b3fdd523427239988f2e0b1ad1409f21a1b29099980f1a23cb98ca817dfc40bb113016269f22a0c4a49113e4c44ccc3b062268ede1887925024c62431018b0c4310fd0251c11918dd1)
(k 7 10 0x55451c0fb0d91247153b01d97159107c361d8a9892e9105f3b0ed141d914f150d8881686e7c94154703a9e4e9683a3662de0acc44705358473111a8e0a12b5a780bcf838153137948de60a548b9f278a8980b1a5a00a625218862c205131b0b))
(br 166
(k 7 11 0x35876036c448affa7899231a9a6795c0b179880e1f97381f64d1ac543c0d0bb9f58b790f934c1a3676660561b2f3104a162f6b074f20d04c7e5ce1683ec9a358a8783a0d1b01f61fb7913c343e4eedc8b03dc3c835847963833f517ae72f01b06c21fa18c665e617f6f)
(k 8 11 0x1687d895331b09ef21f153b02d3301f68f1a4a0ec8e5b2e5e0ccec0a9dc983b15979103e4090687d8f21f2d0a81a1d1b3112e550d9780f8aa7954372222268b4361e6c41fabca74b4831b2513a5a026746c4d094b40e948d97a383b012af3a5a0e8d98b780a08ef84a312f1122288cc22764a3788ec20531b10398d3111a1f60ec3c562a4aaa03c54de324c4476f290624733056622a1d91dbc4c0f1888ede058d2d0b))))
(br 172
(k 8 10 0x7cf8dd1189214448681b586e0d4341e072207c82ac2134220601a061fb0e13422061ed6268862a0187e6f8187b244644647f07e0345ad324a2089922b12762883e45314d443f0f71f703dca6296147c4421838863e2a8e0a02803a19b8767f921f80a8a0f87e850704a39c8513f91c1fad8505e1230bc80a5f11c7f41cfd3c0915c3525288184d4f15c1eeea7e0180e6e3f430d31)
(br 188
(k 7 9 0x5e17a392e2f129d803df24ee52e04c069644224ec934ba3a292f226a0020a8a0095b0a321126a014509eaba428297a380ddd0060a891ce5ee8e8a07afef124a7606b646e1a8197f752f78bc0713c7a1ea0d1303911f)
(br 184
(k 7 10 0x6a620a96a3e18a44d4cc090190f178185e12f24380321c8879a8191884fdf4bc88185e1918c283231431f270430f9224d4ec0480c94bc37443e30f93b19024862684a510d606c486072206cd4031fa14bc0187e80643273b310d)
(k 7 14 0x1ad146291810431f5707cc40c4049f51e47e4ec34006455c2710e44ec7c3e403b0f97f431f152246ca397849caa24028e8a17401449ca28048fde43bb121caa0c0290c7fe2434432b4246cc44521826123f1150e4b89441a7a8bdefc3c6b218254f9790d03913533))))))))))
(br 136
(br 174
(br 172
(k 8 12 0x5d3ec0ea789f6c77b030c46d57031e501da8b8ff8e608cfdc7d0d5b02a462542bd8fc8e60741dece55b0f60e0f63ee111ec11e3154f1d02a3ab70e09afab603c5373403a96d795112687f200d7fc3ec3f23eef61bce07dc2a438ea78344a88934e704baf2a128fc8fb863eb8fb9367c1f907e75c12a7d82ec79f4f157b015b14fb2c41c15015b0f02152dae7f20b87d8e80bf187896a782d0ce0f7e34dcd134ed1f0d5b3d)
(br 188
(br 102
(k 6 10 0x850747331d88780f17387981ea1f8ae9dfd41d18c94e7233904c7fda5e5a8de0f831fa984b1d3b43f0d8503c42a3987f83bc6719799ec8c041bc76c46f158f8822f5918ce3f850d7d)
(k 7 12 0xb3094ba704aeb83edfe6be4af42cf88533f90ff10aa7da1a56a1c2f901fbd7875f72f045e359b1a980c6bf69615ad9fb2b425856b78d640474298f886f077d1da9e3ae66b81e954b02a15a5c5b5df44b6b84fbb14a157f42b298c61e33d8c26c4343992e2c26d89ca961a068541f86a5a796a1fdb9a540d63d71d7b))
(br 180
(k 6 8 0xea78961f271f47d85096542312b1a28b15b0424fb3f7270fc53c319fb8029e8a2a05e4ab60799b42f831d6f)
(br 116
(k 8 11 0x1a258b41f63bc606bd81787d8684b0fb0a8e9380f4b12c859f112dec0ec0f5c3fc87da5429a7f8761efc6964e1a01e451fb7f90a75a019147ef8c1965e17da7ac3eb81d8189a5938e8fb83697f53fc64fe688335e7dfe5ec347f90bc03c6cd1d6f0123e20130a3e214a15621b9a041a6a7bd886bd83544c3c18d3fc6d5ff4d0db10dc5f88787fa3d1d87045e34d00c8a3ee1bae0243ae72b07dcf485454b277d)
(br 108
(k 7 11 0x7b86800ad8753c5435c1ace0f703dd3ddc69a08c3bae229afc67ee03f3c0f2335c963a3f22afa15c746b8e84b6b9d81868073b094bc31978ec25e31d2b08c4a128ea2896119ae4b278e8a95c5b35c34943c7dccf20cda4a002cf9e00cecc72f2512c01151af066d251de36f)
(k 8 14 0x789bc0fbeb83ee0fb6b83ee963a9e12c7f41ee0f87881ee078a5be80f5d713fcfe960769f20f5d7430f8fb938138fba584b272b04e9a863acfa1e2428fb8fad84f09e3ee6f1fb76ad82f995ad8be63d01fd395f31f71f271ae10a3e3fabe64efa04a1214c7debc344b1284bed0f1055bc0a8b4967ee258fd8fb8e8831f01e966b81e454b1d17cdaa159152c7c7dc6a8f83e1dd703ee720e615142302614ad2df49c73808be61ea59342afa428ec1e09cfe53e3fb12c3ebfaebe709cf41cc2875147dc1d6f5be3a7))))))
(br 180
(br 176
(k 6 10 0x250e811d30e97fd3f5cd51aefb3e6b8e9aa6a1784125d30020a11178ea780e6597ad87986a7d035639b17984ed5f83aff8612f5184545b636f50ed7533c7c5f4b61d1173)
(br 169
(k 7 13 0xf9050541cae3183e4bc079a79cc44398747dc222f0820e2f234e622bef5e02ada0a44978c22f5716e730e40a6b27850bc0a6b1d1f70745f201d016d392788143cc1d7311a907d27398fb8fa221f4c7a61f72f230c20f3f108209635307dd126fb19792956759fc03d58d02415af9eaaad6c52b5b1c9c1780e1ffbec70022ad6117335)
(br 190
(k 7 10 0x3689ee051a7be2eb60590e071d006731a1acae020e82ec35b2f0067635809f4549cbe416cbc2f0b02c54074824a1fe1285d2f4d3c0e96cbc3b15063250ff15c1ff319283fd63174bd327b703aea350b6bf058a8836e9fc9ab7a85a16c945476ba8064e6a1fe0e83fe015b1173)
(br 127
(br 218
(k 7 9 0x1d09e82f65b0ff2f21f1a86a251568d2d415b4fd0f3082f220c693e410ea784a358e9056edc00a59fc015b13ec02da318c65e178097c83a31f28094fb071080a2f18cd40d7fc6307c1c4207ede4414b030b61d6b01b727)
(k 7 12 0x130bcc7ca074fb34c8463ca8827ee4f032718c5e094821593a7d838209fb9385a1520a7818c6611790db8424681815cf054944fb350fdc528aa7cf83b986b3b4f8f65b4f8b62e820d63fa3ee1513c44742d889286b17c68b65fb9f091a826a1e602f566f50b7563ee1e600d04234b62e4a3ef6e2082e960852c7dc4fb35273fd))
(k 6 9 0x1f1a85b1dab07b5ff0b0f8775c1f0e96edc0703ad6070101cd407b8e8d6065e4e03b6ef2058775c05e6f76e16568ea78250edbad86335057b5072ddac043192807bf572f272b)))))
(br 186
(br 114
(k 5 7 0x11a6a1e4d5ec79650b40f77b02f0fb79657d1f48d6096cd44432982869a03c3c4d403110b)
(br 102
(k 6 9 0x4d92c0027e836e8626ade9c69a68836ef605e1f36e03dd0d340788dac21f6838d615a589a86021e21607e421f6d58788851f024566a1e63e87fc8a21f688382048f88162fab4d11)
(k 7 11 0x2f9c5e985e0081c061f6430b0241e215147c4445e98121a88545078fea888799a605a1faad0fb0fd90c2c1f07c1afa229a0481e23e0f90c82086022f0f100c8683c603debc034121e98680bcf87d83dc0329407170fb00c02861e2176e0d44b20841d535110f3016058fdbca6801f73ef2ca5212c36141f43ec9fd30f41b77b)))
(br 192
(br 114
(k 7 10 0x1bc070ec387b886ce1a886ce0f71ae7fa3d03dd7cf4c9c052341ea3af6a2ce4ce160ec3b1ab7b8deede2a671bc3ddec53428140f6121c265eca6b8c9ed7508c3abe60e8d4463f21873c46de19e0f922b3111)
(br 102
(k 7 11 0x29dda07a8fc8884b0d0d4355ff7b0882b850e9ec61075ac47543cc15874ea3f632f34e51fd8bd8c215b590c2c6107f9bd4861a22856c66b114d1622a7b12e9c2c5346b35672086db86b45136721e9143dcd34b1d0bc244d87ece46b670d43fa698a922850f14b2b1340d79434561a9eee90a1e90e8a76cbd34327)
(br 108
(k 8 12 0x33e54cf03c8c773e3788c15088e97c87669a5854589a810bfbda92a9f3bd72086a45649ce3f32b4b5ff2703afe1a93e35290ebc8350db127d043fe78fe3a9fd71621f685044741137a081f973889aea87985ff08d88f2d77f76a811d7046c46508bfb869bc790223f26f184221b62da39c3437b8acec7e46d6f9f0bfee36337c2087b1b582f6f1ac3f2cff53412c9dae56208786a8a1ae3f90f410bd9407075143dcff40ba59046520a683ec0f7350db7)
(k 8 13 0x3e4e3f83faa1e21349c6d3f87890434451e80feaa081f04a283e7a720450f7031f8706b41030f2700d0a1d966bc1a9fa143c41fc49c35b10321b386a42a287b8861f981a086ee9ae1a8be61e220ebc586f5b10076233bfdbb5c34d56b8feb10d6fece0f70d1ac3fa0f9143dd7cc03c0f54117547c1a86824fa60a8be415b717cc1a214e7543c4c94d0b01e0243ebe61e3aa36a680d3f0481e0d03d711))))
(br 198
(br 108
(k 6 8 0xfb844a6088581d8b14c1e0b9608b4c025b8e622172213e5b13c9a4e3ee4885b639f6f0702c15bc96c1a3ee01c940d9f6f613b)
(br 96
(k 7 10 0x7600ced7fc4f9432709a776e0f81fb6a8f8fb89a268fe4e3ee1bba01e1f0510a3ed60955f1fe0b97fc7c11a2a69d93e98435b0b6e61e53034856b2de447c44dd4f83e46b1504b226b110b13f95f31682d3f34f8fb86b1f9151ac0f9111731ad0e08dac3cafc94d0b)
(k 7 10 0x56c276a1835d587f8358087f86821514c4d603da2207f915ed0478edc06f183a43ed4d0b0d63ee27c87dd0c10c3e4043b049aa3e1da18fbee802cb01c8677a64e32816cecfe4434d27d31223a35803dab6226096c4593e1dc13f7e31347938d3c5402cf8656135844be5d47ec1ac7e4de2a2d8dfeb17511ed0b73)))
(br 114
(k 7 12 0x1d8011ab2c4502e0e216f31343bc62f9ad9de9939a6351ae4e3af606bdab6449dab662221d86b0f271e594351885603879dbd83ae69e59401e0cededbc188380c020380d3ec3b67b08bc48b08c91ee6a350c5c91028bf1c4d33c0256c90047b45838788be303f6ea5bcd3d6b0b9f)
(k 7 11 0x1880e0343a9e0677ae0741e70f39d87986a159882b1f93b4d31c87cf17c8563b0edad342c009079e7183ec3f69a27b9be0f7e30f33b6f03fc0f610826a2f648ca56620acd473b19784f03ec379c252b648584a27a087b580e0181c0315c1cad3d40fb1aaac01de43a0b0fb4f0414f0fb0de701c034fb00c0f06df6f3bb7)))))))
(br 174
(br 172
(br 203
(br 108
(k 7 11 0x386b9bda99cd7ad2ecd725c2ac4359439c586e73c105e633b50e92ab33983a78bb42998967f1d0d0ecbea07dc1b4cc11511e60f50d95b11310a1de301b0a06d881a3a1f601ff00ebda83614b51d9569066b90b71fa40f70ceec94008680212ce668fee727a86c29662786ac4cd730729)
(k 8 12 0x1c7160e8b1b5618a50e0e89bee081e2d30c6ccc13499ea61d6fe1e373c601f0c7f1300efe27f297d0d134ebd3074544d052131d1503c42a074569c7edfe40981e233292d5390a199486862b904dae2a3bc64a81e2188632a3eed33f9065b5a712b3fe3a2b669e00ead1501f04748b2d21c39949f8cb0a1a07de5506548a7c21e2d30bcc3bc6568a50a2ad39a09a9c04dfc49f7620c7d9513b10da1))
(br 208
(k 7 10 0x26ae78d660fe224d0d7d02a26dcf182b669e538bb4f5886d0803608e9165a1fa14340f75c8234d638ab4e68d200cbcaf9e17ab5c63da81c548c150fb9287f2921cfed23a09a5f21d8bcae7ff521f73cbd4cf1d8d32f957e104657c715337b)
(k 8 11 0x2d6683ee4c8eccdec3f10a85a7b33e3069e14d05fa3fe3f11636a2a465c9ce9a118fb8462a5207e33257331427b9517e8a60f73d9fc8fb87b951f88a928663e87881e2278fc78d347d05fb52e70fb15e547dc34da876f600d7dc3f954f0fc46e62a3b8e2c4346781ffe3b91892a0ffafabe86b985d89d085285a705f2718a8fd827da3a9e2b8c47d0112a7e21f71f47ff3cd30fb9622a4639a5406b4afb8e84ca7a80d3c398fcc58291f90d337b11)))
(br 192
(br 116
(k 7 9 0x3f0db110633c10d7854ff1f17310bae2175c96418cec435ec58c1821ea8961e241d8c28f884389641eac2bfc8f88ee688627fd8886b13306ac2e6a7f90c05024a52c7c4cd21f5401c385ee6fae27fd88261b8281237294b1d27)
(br 91
(k 7 11 0x3410a0607831c70a3e20bd4ede3d70bedfc7407dbac7f2fe27f330d7321463b8e0c3e213f47e60d3f9337303f9b13312c7c4b54e0fcdda4fdd70265f642848b46efe214b4120088cdd2c749c0700c341822f063373533341a1e1047e4231fc5627f178302e1b6e05dd631c5d8d3fc63e707d58f96661221596961cf042fb0d7f1d7b)
(br 81
(k 7 12 0x86218447c54e4e0630a731af2c9c06b98372fd03d3cc34c861f546364c193afb8e8cdb3074354e51b1cc204c73078353a98c7210740f5a74fb0f2717042bf886b985f231c5e545d4a8f44216615de5f21e2d30ba0f2f03e643d2eac87d8860f1501e432f08a865d1ac3e6430a183fe7a5d593f92733)
(k 7 13 0xcec434589fc5da1a822143a1ae6024731dc12148277d885e272c38e86bd80d7f108c4ff078bd8831a908f8c731100646548f42d0f175ff0f50be64b2d088f881e0f4242d0f593303e9c07a97bba49f2d50065ee72cd9829fefe1181da7fc183c0a0601174c40f26d758ec42ec28ec23634b1d27))))
(br 112
(br 188
(k 7 11 0x31002267f6bda83f89bf9824c314c4f558cb91880c212f0a4045abf9b554e1413fc04bef6a004a62629631a615ec290571189d1826022a04e5409cad180d2902f2a26037217804c418c287e85c31860d09291727f0f881ac31f5630089a9a7813a317652130102713a304c0454276b9aed24200988d2049486201135373)
(br 196
(k 7 11 0x537f0d0ae173b0fc520259898520987818c401e79642e26c0629e307fe3a9a780f1314856878b8762f832f91899e0fbe387a2e0044d654c4183ec4652fca42d1889a785687898a601297f150c6a604ea7a54e3f92ca47f431fc96d55687909385321ced5a008ec5c4c54f49741ed24c80610e59784f1bdfdcd4c73afd978e6b01297b)
(k 7 10 0xa6006b40f35940ae38c706d37b00fb0fbdc8681aedd301741dc8c78d943b1721f61f7e320c3b2118c762fa6f76e0190772150c70609572062e21d302f72310f58e0549e0c0c4ce990d180631109783d0f105c43a62140e2e6b1501b3)))
(br 92
(br 196
(k 7 12 0x1626902e762629162270f0bca4a312889e92f1d8b83b1328ca56412a24bc2fb309dc188617d08639794bd80117949397c8181fd49642f4600d642e5e621ce147b1ec5cfc2fb031ece621819d87b90a215978c1fe21453c660822fe1fee601dcc9c3f0173f9630089d09621cab42e260fe1482d21898d9e01297b53)
(k 7 11 0x4a0f199542003292f9f0699f3b1f707dd3dc18c960c178ed7e43bb917d37b1064181906418fb907a7721e418c400c5e0ee68c9f03dc3c43187be997d981711d18043d94a14bc232145c3dc17194067304c9c1314bd8799e2330c5269aa4a9951317a3b901f7a9a315312172f3102f89164fc4890139c6263a98501febee1890772017f9004c7a62e3483fe01c1bfc85f27b1f9cf5311))
(br 212
(k 7 11 0x45cf8ccb453a7021332d04466ca4e01cbca61988400948b848221099875d498ccd6e2e1ef653982e65381521d181731806154c4421084ffc29538a81153632199939f98862d215943359b996a07048462504d043dec39e183d8b45c3c2b8ec843d0b43c5ccc20848bae622264e1ea1ee0c07b886ac6383b3cd)
(k 7 12 0x4589d080f70a484b49ccc1114c7dc32c025212530a7161e66f61c73e1f77b29c3ef661949c1703e64531f77b3302f9652703c5e537b1101ef6078becc150b80c072f0827f21f1008494e05c9cf54c7b0f6264e1e66082271509ee43c312f1ec4e13a0a98887aca805e5329e31f97b13f560a83d47bab007462f8395b3cd))))))
(br 180
(br 167
(br 192
(k 7 10 0x749c7f6a70fcc4b9f398680e86b98ba052293e18227187896a2081d087f6870221ea0ee6ea074be53e27cfe3a2d3f903affc666ac44e1845f61afef635c1c831f54488319cffaeb99485a7b7787be503946072e94848ff0a07b8c3d20393fc3f54227fbf83fd17c87883ccdf9f1fb3f8d)
(k 8 11 0x52410304b068ff85dbb17297b07f1a10b98259985ca5ec18885cc090c4fe3442824a5edfcbf4650061ae61fc6803991981f22ef607b81ee217310732337b3f508d0f91700c04a14a5ee641d0061f21a66ff3e07c83dc290301ac201cdb987e2107bc68b521435a4d31ac6809006df60f90d7f0833507c8682cfd4a5ee242b1740a01850ba4500c287b8056594bd808c181f33e3a224474c840720883876508c4fb4fc194819387e7b0dd077503a1))
(br 97
(br 108
(k 7 11 0x29c410f0ec0205cd4161fa0bc883b5ad2588020b4f0743b27daa7335170296a63398c24f87f89febe2df63fd7d27130ecb13535d62fb1a2599a0d0e8081fa27569a82c27d9753e46050599a27b97d29)
(br 120
(k 6 8 0x10e46be91a5382dd6d4066fa4e138682dd40ca701eaa719be9620f5259a9384e4889e02be22c4962e25ac4043f407a938020b4f030d13)
(k 8 11 0x538265a0736a0309c88075a3a07a80203bf00c1ee1a022ea1ea6bb341307b9fa86be81307b8687e81d0f55f813bb0e86c8b987d2d0341ea0d60c1eb225f83d43f5cc13098d09e2601fa828d13091d2b506a3ea0d138305e6fa3e87f99813110f5730aeea2907b8008a5f5d6d400af884ffb125cd89652263a00a9602a78e8fe27907aa087f13d03fe0dcc7d03d5cc1a3557e7a3ec180ff3b2e5f7a417e8289f3069fe3aea04696bf1d290327)))
(br 153
(k 7 13 0xfb0a0f777420f9a7df4fc1309c3f7f290c626318a5edf4873b0b5753f1fce67b1fe14a427da83cdabf879b55f113e1f85ca1393ca44c0474004fee40b9fda94a1491873034f31a7e469cc73a1e103a9e520227460b634ef3082787170fc5a30e1c75fee4e51943a730b4e71a1e609d94e666690fa7207cc4827650fe366452036a0827ead8d2b5a4ad297b0f)
(br 139
(k 7 9 0x2e4fa7b2ed0a0601a14bb1fe14ff7c196d6143eda9ecfc3f031705aa1399ef7c2d509ccf62e199ec037307dc6742830660190b721f29e73170d0b0d30542c4cb409b280f53189969383c9f7a5947d2d8d0fc3f3ef487e69b510b991a588633f35c938984a23297b0f)
(br 181
(k 7 9 0xb82e7617e8ec089883eec6fa3a04a8993818bd18c6108b87811273990a030e62a3a16348d2f617e81f5997d21018794a1f444c427508bd1cd817952843e413a845cec0193a868c1080c9c277b0f00f9891fe7c01ad4f07dc3100a79842a3009f4bf49f23271d4b)
(k 8 12 0x3f96acb2285685237d1740618829c72e91915f42463a255c273e918068a1e1fc9c290be49ce6fa2b82e620a48c62fa121887e2c71262752ae11a4c063d17a304eae01884fa461e046b5277f3982f94a939cdf439806fe4e8d0ba620bb1afe732329515f4241d0e648a78e88f4c732448af66a0ea34f6737d0f0074a450bf406462546a1d13570f422cad292645a931a39b11))))))
(br 186
(br 120
(k 7 12 0x22c3e27b33088822599846543f80623178887f1a31d8065e218445f2a67760ec5fc617ee81307218bccc031788a08691a3f92c344b035fe2c0d1fe3482226a0fc261a8d0cca70f8888bcc8c51888226a2185e590fb33bb0261aa73d809ed11417d034a5028990601dd4bcc8c611062e0a1f80c0e5e08dca3fe070187f13f8685f2ea66237600c0fb1707250b)
(br 108
(br 172
(k 6 9 0x3309a35df0bda82e0e1f434141980e5d17290ccfe5fa7d37624bc14a783fe830d47e4df3999c597634c281fa7f290d11)
(k 8 13 0x27c972a2082f093f30bd0a254bd30821e359d8412792c01e9bfcf978681e2f05e972a0525e1205e252961fa60ec1c0f6b001a5a24a4fd4259487e81cb2c061f652fe5e1a358bc8b258fa8c22f0bdfcbf44b0c61f171222ce34b07ad353300d41d30bf43486c49791a2441cdd0f04c59223156852d21a6a22022f28dc533612fe3f907341aeec7329208782e9497848524107c11768506bbab705e1f66652fe16e3309294b1da7f129410d7d))
(br 96
(k 8 11 0x328423f87ae984376a087e854f025fc34025fc2103c86fe1eba6218bc732187e9475a0fdac1c8c4fcbdfc34079e082d39c5982861fa3762c43c1ad0e6098b21bf9a9985cd19221eba60831618a7812ff46448c4bc34348e61ea48eec5812fe6a2202442904243d4440667e7825a43a70290f17f1781c1fba936fe12be6a83f1b81f6677685756501bd704fd0d0403ecceed0aea149cc5f27f8295f6b3f7f0d7d)
(k 7 10 0xd40fb05fbf3e1fe7c3fc07b9fb83f42f7f07e13bb0be147ef8c340277685a3224bc3438dfc34d444b5039120a2f03f6ed750b933e30d110b017da651941782328f887f3501c27761c635199fabf8936fe5207edd4af50fdbf89362f7f850d7d))))
(br 192
(br 114
(k 8 12 0xd446052151a2eb1c859b292f029850243a6e4e0d430273661218f61a874342684484461844cd49c1e44630cc0fd3fc370c3f8d21d94bc03d44c1f301999382e870f983f8938984f8fd97aba818691af60e0011f3019993806870d08503750b4304e5da14370c7b19c687e3742b2b09d85e1947dc840fc358486b20fcbc0b06a18b80ddd07a90a3e2138e81d139128c271d1f701eaea0d0b1131)
(br 96
(br 66
(k 6 8 0x120f51106e8603d66c189ba18493837090d7bab71acccfc3414cd8bc1784746d67ebe078292f097b)
(br 210
(k 6 8 0x9188ca9b050250a0cc7ecfcbc0f2146e32962667e76c20482d333d97cec1c0dc3d7746ac28dccc1aa719a79d56543)
(k 8 13 0x5f3272d29ca7328ceec3727031430f5857509f5c610387ed64288d88277510c0f5179b2bc8f6198d4fec41981ea4e07ac2ba84fae07b0683d47e6ffc5f22362fef2a17cfcb17b0748dc3eced84453c87f62d6ca114661e072d0f3d221430075f3f5089fe30bc83761b16507ef2872a1ad9430b2bc83742b28613b08dacfec4198781cb41fbca197c9f98073f5080f6b1621ec207ec467e852f6501ce91f9ecbc2a7a4ba3f31110929c856505e2e907ac2982bb372743d5)))
(br 108
(k 7 11 0x3c2f89d838c2fe16b0bae079387e607a9bd67c961f8fcec435941d8dc6b03efe081d12c1f7c1d03cc8dc9cd518c761fa55aa309f9dae081e1d8386231cd8e93d8839474fcd2c270d65e261779f9d88c26b7f0d1300d3f3410b56ff4f86e7e78204932371d271ac5f2076545f27e69f0d4b04f2a0121a4b277f709cfcec40912c74631af2f04ef4285f966b0d7f29)
(k 6 10 0x1fc354e350dc9c8386139040ec1c9cac7ea77510409006760e4e03d3807e9d839ac344c438dc0fb29d2cceec0152c4c6e4e27f7544b9f2365))))
(br 120
(br 222
(k 6 11 0x5ea30d6447f20a9c137b06e4aca761d8d4613a84f3c2c04cd5ac0ae385c1fe2f0fc7b076b07e37b50061ea7b071ec061ac21b86f723a81a19d9986a0580045c4f74b115359111)
(k 8 13 0x7c9981897c9388b343da79fc31208a62fcf110a62f3109e9a3f87c87e427a698c305cc6b4f3fdd8fe27f271f73f93b330d058b189a34cc1167e671a0c4443f330d7f03f3270699b99a87b3506a621fc83c6761a0d4edbc8b10c9cf60b276c66b0d746039d8bc7e42f358c46503d49cbb8b3b3f9790a62f31173762c808823fddc383c8fddd83f3f3c13d84eb12089e79bb0f51f901ea4e13c6b7f1f701ea9e9b764104c6e3fb13f93b0d339f))
(br 114
(br 210
(k 7 11 0x911086145e69e594668d43a76f6009464603e2c438784346866b084bf2ca31e4590d2f3122c4e00e4e1f613e987a8038fdbaa2cf61d4fec264e3a00f163f68d0066b1300c1c9de4bb03d47ee0ff3d9fa90a03d5d4f3761d1fb03d49e79271a65e01b08b93f6b7f0d3b33)
(k 7 9 0x351dbd86a216244e0689cd489224012fd271d3111089273b0898dbf0a33f9898b0fe4a33f3273522c43c5c4996098dcec131b98938e8761897e8620386b4f93f8f19d9381aef86a2e28cbe444c401a188517613b890d33))
(k 7 13 0x309a80a592646a708ec1b7cec429781a87b0c88148e9a8bc690f6b06380c2f6ba61ea4b0824b58da9a8263a12c9e7fe302e3902b480d7fcc70b81407a61a776e00cbc1c97b584e7f0c29ea031f9e9800e64fd41fb6a274b06b993f53f89c746113cfe1e67483c7e72030d3b33)))))))))))))))

set_option maxHeartbeats 3000000 in
theorem result : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1.H2 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · let fixed : List (Nat × Bool) := [(128, true), (129, false), (130, true), (131, false), (147, false), (148, false), (149, true), (150, false), (142, false), (144, false), (138, false), (141, false), (135, true), (162, true), (119, false), (161, false), (133, false), (154, false), (112, false)]
    have hbits : (mask true fixed, mask false fixed) = (0x40020008500000000000000000000000000000000, 0x20459642a00810000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal ha) (by rw [hbits]; exact closed0)
  · let fixed : List (Nat × Bool) := [(128, true), (129, false), (130, true), (131, false), (147, false), (148, false), (149, true), (150, false), (142, false), (144, false), (138, false), (141, false), (135, true), (162, false)]
    have hbits : (mask true fixed, mask false fixed) = (0x20008500000000000000000000000000000000, 0x40059640a00000000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal ha) (by rw [hbits]; exact closed1)

end OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1.H2 :=
  OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2.result

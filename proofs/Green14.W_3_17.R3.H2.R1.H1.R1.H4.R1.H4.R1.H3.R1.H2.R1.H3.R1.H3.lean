import OMAReductions.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @jmillertasirio
-- Credit: @bigdegenenergy
/-!
Green 14, W(3,17). Exclude 6 prescribed colorings on cells 0..278.
The initial masks encode precisely the positions in the hypothesis.
When several splits qualify, prefer the interval from 85 through 193.
The branching certificates have 118709 leaves before up to 8 automatic splits.
A leaf consumes one zero bit. A node consumes a one, a seven- or eleven-bit pivot, then
its red and blue subtrees (low bit first). Blocks have at most 188 leaves.

Checker and soundness adapted from @bigdegenenergy, Apache-2.0:
proofs/Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H1.R1.H4.R1.H1.lean
at f52030a916d7656d2509e415742eed565a74b1ee, based on the Green14.W_3_15
propagation checker by Michael Siebert. This proof uses a new table of split positions.
The red-triple pass uses the padding to defer masking until all differences have been checked.
-/

namespace OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3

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
def choices : Nat := 0x8441a2c030585c251085c2a08160c1ec180e8183c21000d3f0230209881f4157f071c4fb7c41428ff7e865e01d12bd5ecf70fbb9f232728a1e41e76891e82c0d89c46ec113a474ef180985cd875bcc42e345bc454da16991d492148adba31730e1c8dc7436c726873b451e441ab8482b81b8cdbe2f6a38076de1a32078366b25cb0422428c7a7221a14f04a682308a3e23330ea402616982b03a2253ccf44334faca488fcaad36cb24f8766b93c92bd3f9754a4d691e4a07a612d9365243270b29d3b939aaad5c95986c46314d8e982597d40542f27cd2bf65b38dc7028989647135269485c62accce6d5b9cccaa76018cd8b5332e978a22b98568a15491d5e602dac57cab562995cbb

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
theorem closed0 : ClosedState 279 (0x220000500000000000000000000000000000000, 0x59648a00000000000000000000000000000000) :=
  (br 123
(br 146
(br 172
(br 156
(k 8 14 0x158721df4cd534771e4a5443b8a4e5fc0b3b8ee6a44aac2252120523e3f634e94294a895288672c5202d36bcd47e9c589c88a6a95c10fc1a05e992a451f6b3d156d62711e360d6be6a4a3e20d8185e0906d1e0dd5b585988af2a8c9223511455195f25ca20e57d142faa8cb7ccf83ba08834f4a2f88e11359fb104e4a0da3d2f8608acc0c59b5a7d54fc8f35d54bd539dc0c47c3d508e714b878250f8a5d7c64209c81f1b17d04d53403510b01)
(br 174
(br 96
(k 7 11 0x2c424625294bba0fbfc59c83f11bb4e5e0487ea12f1fba50fc7e257a84bef47f1244122a3f147ed0ac8e6a9ba167202188312d45e98c1a5328fad731413b44d011f89a168b1f3505e77392384d39033da0183359f)
(k 8 11 0xe43906ba6dee24f4cbc9f1b5f000c1cf906826a03fce4cf208dee1bd135d34d17d3e06fac7fd671f470358b051ad35ed8311c7e22f909a51358301004620d4c67c6c5733c824fa89793e57c7893e9ee037a29a5e26ba79a76a7c17f685e7ef4a178c4123b8a4d30297c5de80fb050da3962155bdd3f62a87dc6cfc049c4f707f96627b83ff0694768a7555980ea8a7ed1dd4e027e8b1f0a316ca13dc1feb33f312b))
(br 180
(k 7 12 0x6b12a3e32136276b390bd366a120d47e75a2f1389a248c833570ad98e66c1fb6501c8ccb8bd363e19a332e9ba5a726c9b3f01f869b0b6b05e223447c9d861a99b2e1ad69224e333e02124d45e81f597011f12840facb8335a020abe205e9735053f03923b7b9257c6b3e0bc152233a6dac974888e269ab5e68be4d8484d1f53383eb36d606a82115f17c4391f5ab2f7d0b31)
(br 192
(br 102
(k 6 10 0x531e1dfb516aa05008d89ca562c7f91788fc7b49f2847e250c7897552f1ed1fba507f551f88a1b11fc7f68c4029f88795515414bc4393fc7c5de8dd29c625abe2b117c821f59f01)
(k 8 12 0x77a4c7e23bc7e2be3e2558665b1f8af800a4a7fb517aeaa1788fc43f167af83ed32885bd941ab0b27cd33c9a8a2209f880e188a22dc4b60f0f2fa9a18a2c7c41fa2c7d557c1e4d4f45f158b54070cab0fd1414ac05aafd3ed5b015865f2b07f8bd30b5163e02ad64daf0fadee0f1576ea0a7ce42513ebe3e20cba69f7d27f5d544d6e9babe05e2ab414d6e85f6f73fc83fc7d5f42c311355c3f4fd093e8a0a08212b645c33511))
(k 8 14 0x1a090be822769b58026987e02d620e0d2801491462d945680805472f50c30289ebc05b311c5aaa02be2009db824d825acfc4d8b1f2843f0105f472f58d310ce9b1f3641f31a03cf49701c3d50663f10fc4fed9c3f11341e226b7b9ad687fed4a89a1acfecc4d66c391a916be004e40f92f95416be83e5ba008c85a34d6b43ff697a05d5804e45b05b1f50b31359b1125d361246f70788ffd04671f971ac15312acdaf92e3f6ac69587f8b107b407fa9f6be3f147f69ba7f8bbd07e9fd327ce4778ca49623f2b012725)))))
(br 166
(br 180
(k 8 13 0x39870585d353f02c353f911846ad30fc49e344b89c55acd99486b710c28356721a078152b0f9c81abea680b35110030f3f0ab7d25c069a1f0e57a60575ff3f9178af8868ca83c7cfc9c3500cc366059c4e6440435958661f95878ab0b438122b48de81c4fe63cc195ff5f10cd22168701390fc13b58f82f0c216d69a193307f2be2359f95ca8be205e9afa15d3432221609e6956b2f019f839410fc6278cd4c4470ee8e23b987e201a385f13f9092aba24e023e1c91e44e30325e20311359f)
(br 192
(k 8 13 0xf26a82122e27e223c43c5ae1d7225bb2a2c20fc67c1f8e78b63f161911ae713f122441b0b88e31a72068d6ed315b41e3135c24f9f88725b0d3d70f13f9610b64d350e48d351f70384556cd63c41caf983eade21ce47e21e3ae7f2820e67c049c93e6ba646188453515e43aba09ce9d58883f458183fc03cc8c76a7cfdcfe695840fb92a0f3f90fdeb804092f45e9fc9fbc6d287e21e6824e03c04eb186943f701271d67230c12734b221f9251615eb2022c9cc3e982d209f8a5d903cca410f10533e641e1491da06298b511347e87312b)
(k 7 11 0x313fb4135c3e6062011f3f9412708d0f1139bcd7970d4fed078c4f805dc310fa6a0d67c5701771f741030721a0ac178a09a9880d39910fc4721e4fc44139911acff1891e30cc399161091395925c45a7012b037104f1a21e347c49f1823080c8f193e1dca412024ede1a9620bed1dc353be0cf8ed353d9dc127e1c86a91bd3b93e51186442c3513a442b51a7010323)))
(br 154
(k 8 12 0x1e40103214032b4920c59792d1da5e4695b8c798502bed1a889e41f0be72b2020722215e4c3030641f35cd9e849650222a87169c830c44542c852d350900b46978485e7a0d48c2d249781f6e98388085ed506b06d30891f6818e217c041caf928009caf91c2bccf8030b113c6358d46b6121cac949f489e42bd303710ab61088581fab8707115d6c48736ee68af4cdd118d07e0bd3032f0d48f391e93e1a0093e1a4fbc929960b14e7ee3f058081c29c6389fc51e791c4058403dd2f131)
(k 8 13 0x6140107a7c6c38cf828b8cbc373f864883923b8846a33f0af2488561bc3016a291850927c32488368b00cfe19221206cb14597938127703f47e59eaa2cbd45221c57d220229b66288641f066b3eba060fdc1722d5009974100774bc4055040f759c1008a2164fdc07bac9fc8a7d8599f4693e3769cfdc51d50155245a6124607ef221faf74d6c8369a8922bd07e85b914f888cd08e797a2f108cfdd848b2b29d7a83a75e1440fc73c7dc473f0606a823ee231588d08b20fd0d5118f69dec683f7111387ef2251dd2fed))))
(br 139
(br 156
(br 127
(k 7 11 0x430c801399b02b0557d14a21901071645f114a25653a180818925720d445c2b1c95c5323856e2570f14c658351044592d13c1e0aecc92b2ca8a0059c64340ca780a7f202b58a25e3ac6c0a5304f6551834329)
(br 152
(k 7 13 0x164510c9e8321a1082c5b3d084321a0fcaf1c91b7b0c24045b388e2ee0fee6a7af0bd46ae24611cb6358bc161ac7a6cb8b26b571ac471cacb88b6397f0d050ff5e3f858b83886805ac0a809986b0d1bc190b3d12e0b4d2d86404d43d0fc3888c78d80fd47b291f4e02121943f4e0ce08ae716b7707)
(br 162
(k 8 11 0x6a060701004f4171ee084e218d56c009c9140d0f156b0bc28ad89d0c0ba1d28661683cac820a465ba4e0a41a73322ab225d6c1ea985236688a4e98901dd14d328a0d94c77e783c2b4f83516510c17264a4cdfc734d83217f8181fa510c838084f0ce09ac340f0aca306009ad8272538a68a0f333d0f421b9bf87f21e9790f040c9999429eed98d69c53a188c7e3d6b291f)
(k 8 12 0x1c815b326ab94a14b2ad87e124242c2c858bee84485848c8368f1dc1116404242f048b85859010307d4bc7a6839712696e1c713f0516c1f5718c2fba0556464339c96dfc9c34a532817337f0938223d345bb56b32833117f4129cae00341d7397494f547e2687235193f858f8380083525940713c0432a78dc48b7561956c1eb2a4a980bacb069441168f8b24f01c2943490039e4f17658351))))
(br 166
(br 162
(br 101
(k 7 11 0xb6020a68401148c8f8998d029d7a11cc647f049926454d72283c018d1f6b2bc0220cc84e11ccb2ac82e22bc88a0d8373eadf64c96c2c5b27012fb1acb27305f6364fd55899277f75ff03ec223e24cad80bd7b048d561e211a5e215ece1f6461b473184f561ccaf5ec117417f)
(k 7 12 0x9fa5b13620a478c9127230045b3507039192fb488326a36ea0d5b4ca208323e7246a66cc01e25e207d81a089cbed6d1c1a8ac2b1a8cc182fb1a8c9c86a1363fa19414c80719272fb5b111663e09d643e398c7673e560d8b2f22c8697d878b62388e062f1f0e5d2178806468e5f61c91ce33f1912349f0f0bed6c2f0048d141f192b4f))
(br 152
(k 8 12 0x1aa6815d1227053f40f224cd4c0f123c5e2ce01b9e3ee1ab88c135236121c1ab893e873fb610e33e61a83d69284fd53016e2722c8242eb65e2211e7f282ab038724905dfc8c10c055616488cd245b1de863ea6f72acef435947251840b0f02c2e665e4e1c43413a0986340ceb43c41105ccd840b9993b78ab270cd849407d83aac07bb81e1a03c5127f21fb9fdc6a0887336197e90094126861492da7ea785b094887286357524413ad848b66a220350f70f974b888c974347e3)
(br 127
(k 7 13 0x14cc935940d1487a382f34d19c5e64d368788d0f70a88d22a78a841e5e4694b29581135c0f1630f5306b97c943d6ca9e589c471d7318795d980dba863270f114454e0c611384f2208aca9e3ac296559ac85e0f129b98795a48cfd73ac4108ebb88910fba8824d4f0648a22020ad774126a7b18413687c642b4d4739)
(k 8 13 0x1c67180dc46b17d8d8721ca7978e3771a8ad8c2b2ccfce90b03f16f17888ac19e9410702e660d05e345283ce341a29c3c4040bc694e024a064b6023602f671a234b7663901331667e1e2d8040b928ae371a8e864e0163f611b00c1f8a791f8d8c3a8e2664a0d89a5e56249fc3659998368e4e06616c20607c436ea1ac554a7f4fe34309256198ac2206015494fd14b067e29e11e34591))))
(br 161
(br 162
(k 7 11 0x8ef94c1a869824d8f9e822061f9c6e63d099474317dac8d858352d8683569119e8971fab385f61f516c665f24e17df183e9f9b1b010d4fe9f1c603ddd49d0d6401ef80473008d97d97886a3d091591b0300f3591b2984e0213d5a19484d8fdd2819a0d5cbecd4c1ab0bec1c97dad8d49f9b16c3526c7c5f70633a70107)
(k 8 12 0xa417222081fa76084e5f616490700c011b17883f14125cac97e919c6c414f8183e182481b8e4405868220626c041e7d140b29f8ded1b067227a18307221de0e7c0cc12442ab27f1de7c34036a925c69f0763006a20b2ce4a01b8e0ca6199d43eaf87d1c6e44005d401250b24b8c19a943e16c3cd36fe368e4e19ce4a611cea7236128cf530301e601751b839f430b25e246808b25680858af594f8a7cb29ddce63fda6087cf4011788fe590b0d17b1a356f49424d2827391f16d640412ac9fcbc424668d85e20d6b7544433e902c9c7fe30769))
(br 171
(k 7 13 0x1440a99c89569b044b293998b83829b086dc63fa382a672201a880fc0216362492ba8654900556b68e468158d2d809993a187f110f8117f912acea3886d1d470c008fcb4533aa8a4514e304e4a5e209c942771c6808ad1b1792e0f860be3c5b3f849ab0551e5c9411dcd7a2a0fdaf6245f1bda145948e4f38cc32f5b16cfe3fb985f67f1b331769)
(br 181
(k 8 12 0x65170580a1803c307cfe872205f6c1dd17070825e0d8412d80d3818fe5ff2096c9c27164bd42ae7cd0c7ea1feacbdcc609acb2023fd5cb86a3fd582b4515407ba5b01a70f12103f1b0301f2ab2318615a71acfc46004b2062771aa8d9080f2105397210f129c3610bc8faa60648f180f1fc66ca5b2f95593a1a38911700c1c8a07e172f0183e1855231fc1f550fe66d691272478c1b06d7e4009646d540c55eea3d40189f74fe822284eabdd0f103c532275b2f2111)
(br 186
(k 8 12 0xab0ae7c2b0dc884d7d1589b223f81a015b274309c1bed05b1b2743691fc1b8d1fc1e5b274d90886009682c0701c0597d88e3915014305c0becff122f1a0b83b19381f0b2a701151e5fd0c1f3fb1c882c805e50c0a87cf40889c3dc6fb5a4448b26b5ff004bf73400bc8788177d05cbf4b61e9122e1e25e03a34790f02fb01790bee82e0bbcbf8feb64e0f4dd6b1f05cb6992fb0d636797f9b2133)
(k 7 10 0x1b0b8361788b8e22f103c306c9f171a53ef24686922245fc43ec911527d5c0d8c4b958f3c61a59c34c6f184fb7c8fe34010b271b004a29100492399f034316c698d0bc446e3066d32e7a3182c34132aac601233547f231fd0c2de41325f6b6023558de40c2d8085a012b09c76d780664cc99911b21)))))))
(br 140
(br 156
(br 169
(br 167
(k 6 9 0x2303dc6c843a5c41eeea1fa983f939272501b00a0b4cd4119cc8818390e57c66d614d841ee28a284ebe5e1446d0c5112a335fd046675f126082affe2f9d3350b)
(k 8 11 0x34c092ff91452020681a023f62cc0139270e63501910d506331ce9801b3017a66aca1224a69859e9061c8fa8aeaa254d4f40697041974c9406c79a61612054344ad284e0b15d33d12ada8334c4e66a509ca2d3650725b9102f4cb326ce49c5405acd334c25fc209088f0d11229b30c63f91539012714d443c804e4fe07366022a3c8069644890b4674608ebc256b0be42e9408d286d271539d359))
(br 181
(k 7 10 0x58060098c9c346f00286160081a88923cc58d567223c8ca03c54c7cf432bc94c1b08de43c11bc9cac81e24108c7a07fe724e2ad61c86bb315591c21e74d98d43d2c9c8f82310cfc3c29b587e876635650121)
(k 7 11 0xd0d4659082c0c23793101886859a84810e59c9a72a10811212bcc42cd4f40182d440fc242cc4233c8f406420e915d30b2487a11869e484d41896924791e80c84e47900e440b10de42caa819d2593d210063d210598d98091e14c94842108405e4084e564213d16445b11443991d50f677d5072b2aa4202061c8068b350390781ea8aa2335439550321010d63)))
(br 121
(br 162
(k 7 12 0x3f1012fb0703e7a0300732f20025e060ac7cf7b403630bec2fb17c4887a62eb20041c591711a53172f02eb23105dae6c9469a24acab449f88d34c8791206ba689d17d0fc7bd943ea601c3c4558b81cbc1f9b2643e0622aa1bc790fc40634ab29cb87887e21f88883ea614c7eacbc110329)
(k 7 12 0x7e39a0bec0c4408968e4a6491f19a07d712f0b379564a220e02d4c236b48d712f035ad172589450faa61f54c2c1f4d41c2fb1741033109fa4acd1582239062652f04a7e8182e46865172f0907d110b09fa6b1a928b98a28590e4040d8c4d19e9a0600d3f7344db786b311ae6c9445559783531031107d3))
(br 161
(k 8 12 0x25c043c6a1ab783852ed03001310f1aa28067480d14018882fb3901f5253901270704e5274a2835ad1383811ed0c4d40df42c13762de7489c2c1c071c83f58839a83f5d2900b0711ed034118c8a174a5da060d80c391aa969cedc12e83a4897010d4f435030ba7217d974d41bcd4cbec09d563f413aac482fd274d929c92e6a020e01e227011f1dc03395909c0600ddc3c03355d2921)
(br 171
(k 8 13 0x9c2d1bda2d817a628c9ccc5c288781fae94d4523da48b4c0174ab72227ee9888b8180588d15096245fa61780d44043c0087a47b46987922661f45ba6226a00e441280c1ed294aca5e2233d31745017da0586c5293928b8d47580aac69d18d62fbe7173a4d4cc01f68660158fa5275b013c7978ca074ba62e0cc6f0f137b978a5d303351100c2f57662021ad896801988084e03412f46500cd74cb6fa7e0377a35d69885e578be37a62023ff68585d03490f07)
(br 181
(k 8 12 0x4a2ec606f11945f64b66022e864e00d8c538a9650c1b01f6c88651717d83846166cb4e328b611a34ab550f115c105e970f12d455d98a93b5808ab0f12ce9c0f1551564c5587891ac9080b9380bed1fc5f62f22063780c7e02ad665010bc065f62e12872356f0d40e2c1c2a919ab1a2080f727eaaebdcab1f8a09f988a3f15587897807410d4a729c04fcc1e23e1ac8819460f067d3660064c15330be255ab1f39272111)
(k 7 12 0xc407319c80d622160e626a26c841386891d503632c45788aeffe3a6cc6b5a1cace9c5f6621617d8273fb17a19083808dfa0ab5926ca1a726138a8fa805868c6d64ed348aa9220d007cfa646b20384e750d53403138a8fa8ad8d1380c8cc42f0385e424680206822c4d746b302ae7b339272fb17))))))
(br 134
(br 166
(br 127
(br 108
(k 7 12 0xcf2944c85f2cb5b661af324d1f7569c8883e6d1341ff994124a380ffa3889049a491d69a992d007b8fb87f9045ee2148be84d730c688d0f717a2b2a780158b9946ee1744f12ff80b38022f9650a56217b97cb9a48ce65165dc29734f3bc8238807ac4cbbc83a271d7b30f)
(k 7 13 0xfc461530fc5d2532387f2209847dc4bf4b8878bb842428683ee21030a6471f8809da30809fcb446c970c207cba1536265be6b4046c42ac86b581a29c0c3f91b012f20c574f72c9a6009c8c8a66bf491d3cb36987bb8f80db0b289fa27a541130878da991c4d1340c421788d9b0649a063ee11ddd375a2272168773287c18411939e92fb))
(br 117
(k 7 12 0xdfddeb2c3c593905d1645d6c3139110e41eef460b7a40f530e41fe9a2154c02e945c52ab974528fa974be556ca52ac54e4442401047b4088dca88275a944dd683f5d5622723e1668c32d64043c9b328156b01036c211599503713da6608ded11a51359e0dee41d71f1ae6b99a511390c40daee591a2097891a37da3982ab665588620545f5eca3fe2bbb8af2f5d010f2b)
(br 152
(k 7 11 0x1c8726276a8ddc10ba6347c3896ecc721f2cc1eca2083dc392f2cd1a3e226cc1eca38a3455acc1085c6d7da0e6d476e0872020d1544872e916c579c10ba6347d64cc0f298e429b0928e3d22d8e78c492d85c7111ca82f71398509)
(br 162
(k 8 11 0x14c45390a61e2ee2981e725f619564450c83cbeccc390571bae190bedd2004bece41788095879661ae5e2021e158025f672188cc5e85c025e008197dcaada08722e8b655a98e4be8c002461b1135cc60141392fb0ab016b3a4beccc55d9808d28fbaace45992fdbaea50c6ac2f1789d6af1b010f2b991244dc6f681127ea9ca8df649035141b193925c2f8d0ac00cbb38025e00c28d83455ecd4202ed030f1f)
(k 8 14 0x16c5ba30a42b3a4df6ab3301b302d8a80b585b8f31680564e40367e249951c849d25f60894255b580611bd5b0d6b67203c8e00dc60fcc2d78a3078fcdeadca83583c56f40f0139090089780d6e541bdcbc45d203392fb02a278fc83fe22725e8044700ac9661ceb91ebc3cad04018e617cde9d3760d8bfc5f366021e17886fb4e915ae24a4b8cf5a3603116140088a3401450044fbd0f2f3904c97889c90a42aff83c54c8547951f31)))))
(br 154
(k 7 11 0xac4ab892853952f14c17af80d2f11398538c089c654bc0042446730b123ca5432851485e11aa8559e97948650b124d8533d950ac64299ec28f90839158682f4dc685c2fb79950795f391e40b1786a981287bc95c2cf9da188422f979eca8662b1905761250acbc40cc5c25956103cacbc2419bc8662e0698872950cc5cf4358b83417010985d3)
(br 160
(k 8 13 0x1bc63c060d08e349c358b62a65272100dd201802b64e1394a3865388d38d06da45b215903cb78c31ab24e213f93334c07885564ca4e1186c1b8d69af89b768d8a6d3031f550360601c6853039f03c0043c5056c0d9f894d5484bee540befa42fbe38d0053e11e341f4fa3557b41a36698b2770a7065f73e06321e436de0b6662f1e15cccee062c819c7bc80c074c1a9f0a6ae5b2185)
(br 156
(k 7 10 0x12048349c590c827595b21015ecc3de4ae7c2b20c9c6627cadc4310b266d214a27b8a9cd793859334a8e74d34004341980938334a9e82a13a6d6066024e04b481ac46968c73a6b20d682be2b315b17)
(k 8 12 0xb60667ca407bc684a09c6d540dac837421640634ce5473ada545c15a9aac3ba5ccc8c00564cc6c1ed08f25d8d00155878a642ed1938880259335b2f292106c0fb581b0f72ebb81b7f70477b35c68a999291a2846d1a11c6d547c1fcac842253d11c150107d5c61ee36672a1dcf409d547c0083de9c0107bac998d8c80cdc8d82703959152e87cb85ea2c8a8c928012338f54e3044fe46e3424468c13596634ce5416cbcbc42e535ac6ce30d6ae896f0e22093f4fe444bc6b1b8d091769)))))
(br 160
(br 121
(k 7 10 0x2907d885c178d11c8d01a08472905dc6aa0b929383817270f2de8de36911a4e1e6643e03743a22843cfc49d540050532b609c36f2030f590b2015b46829084d0149cac8e0059c00b39f88b22b8fc4054c3c290a54c21809f8b284697ca08c2274d399f)
(k 8 15 0x1c9086116f494c4d2b9f0b37700d1a52148569e184aecc067c01bb8236b2cbc8032b32c554bac8d8090879c60291f760819f88033f11387803413905256006ee9a729f3e320e566028a79c5c0a6cc722e0238c172729104008b9392838659692b48172705e6c0fec3c047f1705213309f6f790de2f1a1c81e109c80a7c0c03190f4974d93e05f2ab152e95c3c049c1c2e05e453e064a085e44315ba4e9218d0b2429f030500c511380813d997a84e2f1a1bc9dc629818380a399f2947))
(br 154
(k 8 12 0x1672a567e0a72a7e3a4e52a1638dc4e3192542474b78bc14950011f7610b0661fa2e4b1262004bc1787d4c99799500622530720e0232056632a01056466700f01079715f31a012345cbe24e91f892a012b99052102b0e4853c14719c8c85b5e8b85b59829a88c88217509717908287a89d2748d72bb30f00770bacd60cad3911086075301b4e732b4f0354d034067e3060380ce464184c42eca29479bd0f2b0d77902c5d94fc40b80a56034d132b33129566f2171139959f)
(br 162
(br 166
(br 91
(k 7 13 0xdef2f125e256e93f30add2061a99639770bc6f427e86a825e32e1e20d80dd200c3ea03a24e0ef4a3f6019a80323038bc0317bb85168aa84e03571b011d2159789fddeb7982704e361efa2078f082b0ad9c3b8386f53ff2b0f1970c4ee012f2f108e350563602ae1dc020e658dcb81d98e9234fe5045e008cb0d1addc9717c809f88382f4027e32e7e61f8b38013f1271bef)
(k 8 14 0x1391c138d8391b0f90f713f46b8fb9597883327e90ea1a88c8811e8a386201b30068e02c0c04e41f8b8454666a0bc401970f10059c5925c040e5504528068e01390d662790bc0b0301959934419d18b88e295d48eb24c8c41f880d7d40454e417036d66207d7447e2032a4eb616e6c592f1649c07475109be7330075f509cfed1c6b2bb045ce5fc00d1c4e009980393de84e02b72a19a0cd41f706e6c58bbb2c0c07d4041c011b273919))
(k 7 11 0xfc40407d49c056c0024f432a0b179008fa938ff368e4a2f55cba26d7b967207ec33d09def60e7cbd2f72e5465c18a7625d351d4a60b0bd0f5507e21ece7ea3383f1550f197718d11f5218773903cb72a7e24e023211ad3361a402b61604e8eb67f250b24e29472aa598d9517))
(br 164
(k 8 11 0x138dc4010938c06320047c2b9f2544a85d583dca858095615bbe7dd768e4e4a1c91c510e48e1c9993848252711a4e372a2e018956514c531f10788a72a47b32702d44419a91c005844ea72b3e52078052a0fe5c060e1c94c23cbf4b481700216186ccfc3c6d44350bc52ea63f109e279af661f2e56e90bc0097b8034ac2362b8c21613d34334e0fdf640b3883fc7dc0f2e073e4f8a3665585ce41c96eccccab1667e9f1b1765b5980858785b59858730d80cf88d1b179505ba7235cc940b032553e2997472705)
(k 8 12 0x1c6e211c9c03c9d1d74358aac46b1a99cd9280451c9c004463f8ce4e395091c6d58d0b6aa0446c9c1c8d84e0ede738275b2e4ce8c119f980427e7398d091c6617104e36b62d8e42d9cf191e4e139ab7a0b1c46d8636545c410d5342f155a989a169073ee2531aee256cd85e271613926cc2b608f718d178d684fb39104d584941a9f91a35234e67c56c68bc45b3087e8ad8d0e35a1f72f19b172f1101c076ff035bc4950085c8c11c043c479500e8eab392523c52a7eb0817393fd5979386a1e6c4e41fdc6cf91a6f17e905)))))))))
(br 117
(br 136
(br 127
(br 91
(br 59
(k 8 13 0x1107cb069a87ea0680ca505577700a3f503a0a632d77590d6cbbb03603070bfcba5e37a2c42f1cb2d3531086e245318fd416b88ae0e63bb064866315c1ddc2ea340cf24b9625e2621797437a977ad5c1ef4dc1bbc85d1bab8395e2372e818ba499b9882f2b9740c5537e85f5f257070dde4089b974c53fc973540c219384e03cbbf887d8050196ab8d50d0dc480a5e01aebb8028d8fa069fa3e93846ec1d2ec3f3931f60cb4193694cacd41e7a5fd44f117af3122f370075e2ff1dc03af3f51fd6501)
(br 72
(k 7 10 0xc6537e91d36dd2a20fcc7e401808c44fe8098c4e6403146ae590d13d41e6479a89c196806070aa06871300c266897c1f0c1ffb0c1355034530c791f5540d8c730c8378e6bb642f1740df5543b9786e1c14ac8509406865e874150ffe0c041c39d287452b69945983010500e023706802321bcaba28f136327)
(br 202
(k 8 14 0x2140485016028a1450a02861388d736f91555e7359630d02d4f7632e97a45319b8d51745ed5772d5c32f8607eaf7a77430ef6a6c89d558c040c2bae91437235cd8c1c4bcac062f40d0c0681b180d0fd15ef61405e406c0d0c32f4c281b6909d0cbc4748e8b40dcbc6f4e6568a6217aae6e0e9c43f5589d201beabde8a66a620e095844fdcd0b7a417de84a0219450de2d57d13f584874b8711ec04bc40caf0c74968f25627850ebd2531e4aa56478250187eac50a87d1276313)
(br 228
(br 20
(k 8 13 0x3034f2c60e98c1403f46a0a630d115e5cc369a9cc6303415dd74032181a8a0680d8c6d1b55c1cdc7485a5c3505034653701a28e21780ef403352f1311e42a2f2e9d6ae188545e5d1e49909c540c0eae9fe3190c5d05731643f38305d03cb9901c5d036d7709eec2d158561153350447315144d45eca0213cd5cbf27489fa2deb7113b0a4982857862173d32138aa7a85ad124fa4c361eb010798752d1585685533514c56276313)
(k 7 11 0x1d05318688af23c80d893489d8c57d298c733b8e82ac8e61a8fc85477575d0cea52f7ad5c5d83b69b83f0b1d2ae359712e6e0d01a283597050ba0d8943ec3511572f43a35b104f922ded28d405228eb9978989762f665fd41f9de8ee6709eefad7fc1121cd15319d7cac97272f71321575f48459412eaa0f0a13a186a3b85627976ff05cb01))
(k 7 10 0x1f11fb818069ee020ac4ec642a7b898cd2d1589c00818020e31b0c4e3c55401ddcdc62139dce935012144e276a10a26324290a2645311106aae450dd8c5a8dd3fcee350dc3faca02138de257ff095aa6e2f022de25851379)))))
(br 161
(k 8 12 0x69fa27026cb831c80d591b8e8390ebe8178aff8e86827eb8898fabb394a26d0abe04e1536223e0923624857a66c749b0e694075d8224fd9b1f01b4e06c9dde0c0385e6374e035844eee0ac7c220af4cd8e8f983613dc6c2b1f11f0af5413c1842c1b649ce4c115c4bab8f9aff8374e3a1ace026a89e2cb8300a36278818ff680a8f958391f07f2730622338a62b74808e9a8af0d4bc4ac1f74a243915aeaf80fc2a9892564d807c2b5e91d1740fb2e8370fb2ecfeb7eb348501c5d033fb04ebc130380d57049c1a8589b018380607855315a8a56215bf485c127116d)
(br 154
(br 121
(k 5 8 0x18b5c2ebe113902f8511530ad17b9f8545f236d2b)
(br 71
(k 5 7 0x1e91d0ebd20d5cc4d8f980a9b1fd0111390d426329b6da36a79ac5cc208fb9bec1d49012b)
(k 8 12 0x4a0b95c5e8b969b8bd2d0463ee6a2616f689d1f70823e6d1dcb412c48266acadf60bcc74e96549010ed16989b93a1ab28b44d3cfac08b686d2b9d0d4e41886822e908e144c416381968116d0da82721b40439139d046020d00c1a62318d44cb47f6c42b0ad7c517499e56ca0b80cb44c9b48c6d873b60c4421db4ace710e56da220040c5f91761fa73571709406625a9ee1bcc0a2e5b42365030db3665170105c639f88c0fb465094b416c38898f5825170d57723dd5e7e230317e411cdaedb47307eb28b808639f85e4607da1691a0365311fdad)))
(br 112
(br 61
(k 7 10 0x70b97a2615a745d27576d002a14bfc4d94d400a365fead312f42ff2f10b9b80a11c297a9e62618a6c0a61af44c37899d3366517592d194651f33043eda08d0eda09a6e64ca5a0fc03238500f0c1f10b46d657b0dacbd20b5a619d2851ff4923627052ff01)
(k 7 11 0xda1687fb5c6a1b6740085db401350075fdaca0b8dc17ed0096802a6c7c042ded30c1b05734f7ad0cbceed02ee6da00a36037d749695e5e87f8cbae3a4b45e3fc05dcdb43e13336029a44c5cb53dd6401a14ac015b4ae743105c06070280bb4ed09e23ee901596519a0605e6da02b2808360331ad0720ff0100e940317592d1fd))
(br 175
(br 121
(k 5 8 0x19dda3e13f44e31b9b3bb59408a98adb46d1a4170082b098e273fd2d)
(br 191
(k 7 10 0x1616cd97bda170920786073625e09e27eabea7499e57f5b09fd87e8438fb9787ea2bcbc7eabea7487ea16d7b09fd87e8b828391f738562767185ae1cccb6829928ae89e93fd072eb013a45e64b614209c892563699c9c9d133d227892d63)
(k 7 12 0x1da1b9ddda2489c05b429b29a80fd47b6c3f29f64c98ec23ee429396831e0af4aeda31f6986715e9685653354f3eb056276d0ca566a0889c71079ab82763730acd53cc13f79cdaae1393f40465355f5151b425019d30a5a2143cc3696b186d1135b51465a399909c6d39d709fdaf519467fa992d1c8fe84e9d09db4388043fdae353915b1)))
(br 182
(k 7 11 0xe80a5603ed54f273271dad20d828882caa968ad0176958294b47c4146226c140427ca6c06b3da233205474ad2d3b44af6b48ad253a46ced2f0511002734f715c620176f585f501154a93da831b93b462871cc5e23b5a41b0511bf159005da13aa84f6a139788ed690bc360a23d610e241f08ab80a692f9504eb9730ac9fa27011561)
(k 8 12 0x395b6d88673927eab8620185d64b456958821109b1fd4f12eaf9c82b5f40f0d3f40418b490d86164b46a21b0dcc5c2d7480656c60b8da2d338c32f44c7fac836030680d6321b0cbfc0318d6f585e5d950acc34fd150139c2f108b685fb2531df4225a1db7a4a0d3b42ee6ce00cc413a180807da5d8365fe5daf5645c013381a172f51a887017705eb17403310d414731ccceb22e19d3f44e022a09c0c1b694289fa274304ace7305955761)))))))
(br 115
(br 169
(br 175
(k 8 14 0x881ec1bfaad4311e8fc968312f71265a3f2168af4a178347e60c7f41fa83ee7f6c22dcd84a3791c2803390ef8339110a71f96da7d8de051f71bcf56c2509614010307bde5e5b626d87f5cd5b0a72f70128d5c25014bc011781d896afa8a80fce954c44ca36db56c150b52f7a5112d950bc118d2364c03f454069c65054b6ec05c291e0a460bc14e98d69091360311277a40aaa836d2c23455446698519b066904469e9af33fb00adeb109411031f5015864981aa8f4e9696f307f6c62a494693785c28234fb39c2c519303a733)
(k 8 12 0xc28510695efad0053f1b3987e8dbd0903385569e85ee184b4b62a122146695569e851e7007ba00c0515f44612cb4e02285330fcd2a33650df3648bbcbc19b8b748b0a2a7a07d5b116d041456e8e861112473482b62a3e886030ad15ba513f7234159427044999830a16946142da998459b0568a5e11704932ff85153d0b6da5290bb60bdcbf74ae71876ebc514f16508a3a668c22230a0ad8a84b59ba1d1465a9ee169b66d8feb2d683a0476cb654393748a3a4285703dd16346c25a2a36e4c611510b2601d380685233ff007badee693331))
(br 99
(br 175
(br 211
(k 7 10 0x19a038699b25114228fea3c14bc4437b181449cea6d2e0fd2187aac2619c4c3d511a08c65d2942a63ba3a64c0febea0b340f6e8883818a55a81e2cd1f9411b6d234979823766a97bba811a501fd2f3571eda8ee230581f253251f9931463fa47baf47e60c068fe953a20897aa3a9cd1585)
(k 7 11 0xd22799e842a2889062334f48fe90a08dd7a7443788a5e22e98f10b52c3cd14e2fd033486209456180634822deb3e601fa570311748fea3c143ba280c07e9850b14f26bb1dcaed224654667a57b2c69619960d855725ddc7f4e91d31a070301f21625856f50517d30818a233e93a40ba985d118461b080c45d31e3186f5033aaa6148520a286185c3cdd5))
(br 167
(k 7 11 0x8aa6a911634850525c45029781e61250d8456ebf9851ee98454dd23d84bcd5c17bc98fa821e067e2b4ae2206c06ae5d82abb5753849cef41f50eb570f07cb37404de85e75b3ea4aab55c030bdeb4151f4bdef43f2fd0f010b014151993dca5014568ce2216a5d32e1e3840d440bdd963fad103dd023112f14c943d851847d410345b1)
(k 7 11 0xbb57004be22bd5c2c542401dc8c685ef257b4f44283807da2882a02ed05514240301c33ed3d3742f70a80bb42f17b8551426969c2883861229447efb400cfa9ba1ea2d79d27f30f6bc2feef5fcd5e16116bf547ec27c808510122ea845bd009f97f84b2803817a43c4e92883e746e88b34bcc302b08bb1e8490665804f43c0d0080e7b622bd440084ee96c3d0f3f035d)))
(br 92
(br 108
(k 7 10 0x5d09936e1050f45384d294a128347e425068a8987fe9b709887feaf70ae819da024bf0c70f7bb41476e081f6107f84c42fd00ae819f80f8eba283d1f3b69c319ee081e1fb1e8980f100ee93e5740c0100632ba3459a322652802dfa2d8673413b13dc3d5)
(k 8 12 0x2d897347d1bccc230755f4e458878b34397d5b354c27d19d48a570be986716ab0a8818a93900626b60b30ca2a90e42430998b5d15b00c61a93913d58503eeaaf98064eeaeb8853db5a50140609ea82d841517404eb8ab0ad832214542401d28de030fd428990a033107cd461ff04ed40197ba0e9435848c46ff5493dc4c56c400e14048507045c1151159424070040d7401806ff74a6187e806c3b1428ca1f92145704038f13d53911))
(k 8 11 0xc209ade6809ade6d48c23a8e845cd1c584cc61215d56fa4194d8755b090c26639312a430baaa4e4755b13110c43151006625281ebb3a76914a703fa07dfbaca2280fba22a63760c185b4c4742f7175b401aec1879ba1e8df031784a2b295809a50f89fd6d41aead811a2cdb0c5b0a6234a29d4ce91d2d8f8a6ca121d32e2f145d2063a22b74ae398780632663086c452f3040c44c40ccc40c60ea86611dd11a2b0c1b02206e90705130b7d))))
(br 99
(br 163
(br 174
(k 7 13 0x450f30b8595f50fcb2f74a2343cb62d914438d6f50f70c4011f05e2c22d9cf32234a008023f0042f13f1fb1f35572b2130674a0bd43cf625eb31cf30028d59099d225316f55714aa218ab8a55ed8898d5a54f93546692b548d14bc0f35183c9b2da3dc04d3966bc3fa35ed2e285e60f14acaa22c6bca33f5b0bc6307135d)
(k 8 13 0x148a4603ed8c863183cb8860706e871babd203dc2e27e88c4f1ad211a46228a01f2274a178a34fc991763c9c14bc0504eba3100420a649e94c72e1e2bcf4d2431746e0e2c82ad86321ac8e66209e6bdb527088015ea1b09bc68461787996287bd04eae589ab5f62e827236a87d9fb879b49528d01e24b903aeb1898be63f49aa468bc8c4405438bb8917afb0a2928b60796c941cc8d062d7aeec9e3413c7a341e64b96c598d0f70bb482f556e44c1643ec9cc31ac6399d6b2063d77a2c88d774a145f44e63b080af8811a503c61510187051b))
(br 159
(br 175
(k 7 12 0x14e3d6f02fb1278f03c0f7ad3cc121e87ea82f00c78e2013db1030871b8f09c870f33892b48b1003620f1e13802de609d6230c3809fd87e8286a87ae3721edc4b1d50113cc20d2ea8e201b10703c30a33d3a44fd65fe1e8784a13c78067b2a29cbf24a01c963c033db163)
(k 7 11 0x1d89cc057717fce63fe0fcd643e17bd283f375e58a8120280a5ee62e62181f3972b8287e2bc381bb80adea7b8bdc1f341cfbad8080303b883f30f63094c71b01f5463039bde8038fa8a8051bc71e843612bcb6bd3b81ea8dc040181dc4030287a0f4a0a9ccb6036272008142f131b88ae63a4ef44331815cc3c03978dc056107a0e01035b95))
(br 175
(k 8 11 0x1f501250bc2b9cc2c6c059367ee1e643b892b4811889782f170bc0495144b84e613fb2508c25d7cef61c6c47938c22207ec1f22247939fd8d2088fa8370fde5e0a5298e2331c3607118282f351d8eeab8461ed5d62ef31d0e7f60a58ee97817570bf4f6021cd898e0bac48d145715c5c17bafa946397bb1dd150305e0311037460fe9016e2058b8682bac57d43ccb12bb882fb1170f42fd87012585)
(br 169
(k 7 10 0x94bffad2a331949ea3f60077a671d0077a12b9d1d88dd651cc1565390e808034680d0357610b1031287e8712c43f40e9c1f92b9a28850b468a7b110dcc942bd381ee8ff8dd25045adbb00c4b4e02572f41573a3194139fda9dcccc450280a366e9149457037ba5)
(br 187
(k 7 10 0x10e4c848999b4f7344df61ff3746fb450ff0fce945432de822259beb04485468eb9b094bcd5d848503f9b2503dd9503f9b17ff58fe64497f849bb2a0fe6128a00ec41639a6cff74547427e92e1f64a229338afa1158afa52822e915264072f71f7f3bd04a8612a292eef32c7cc15cc00a3603bd6597b8051b0cb7d1f13d818f6cb25ebbb0f)
(k 7 10 0x39a6c749b39d288a4f5054e60aa1c26940589f30efe6670f0bc4e903b1bd1622aeb02a3f6759cc05f58555c7fc01eed88e81f30a8e99c00ec5fcef40bc57e57f7d77602b987e586917aae0ac21a40ae61edd0463d11428e2b12507c4b125034595))))))
(br 95
(br 163
(br 169
(k 6 8 0x18bc018cc134b5e510360327887b84b120889cbe3446ea80fd11a788181ee5d90e2494cd07fc457a732f45)
(br 134
(k 6 8 0xd2158298c0d80c15441b1883625691723603631300fbd4f113c43dc1b8906c0a63c58d0a5c52545)
(k 8 14 0x630280c09e9424030e69e32e2953c6bc3c03955b05e121575446068a04e0a5e2da348a4a4b98c9507a281856a28ba9f207aa821288a3e217c68ba0609406b62556c2e8f880eaa2187b80c3e5c2613c43dd1234e2c685611f498a068ba2254940652a546327c8ba061f2e130062f73f1e806468afa6e07e67e1e008673fa0e7b66617848b21a4bc2461339fda50c25ee3f30c25ee3f39fd0faf033be97b9d27e61f7a0fe82db3ac87f429c06bc2fbd09a50e75b6103cc01b7a8676b114ddbf43fb4afae90f4f13546297712c24a2a6342645e9eb49)))
(k 7 11 0xc6158387a164047a721eca926c71e8781831be818f4070292e0600d2e7e64b80d3c427ef00ce297b97d013f02a729500f961541cd234b989830cbfc3f44355bd24d8e4b84d54bf401cbfd3fcfc043cdc6198c510aca386630300c971b050100163036020ab72a0f454c30902654026f43fb012f2e58c0081e183625690f1387))
(br 134
(k 6 9 0xb935a0c4e36354e226138e22636d2158d538ad818012b13c303788081ad80987d8d93b182f0038e06308dad830808d8ae132f2b05)
(k 8 11 0x5893fef4ee1396c430877a07724b8b6078a0210c947a070dab607da006577a1ff00602cb7709e202b627e82a4e018c66927cf5006722b1ff00ac267f93815af18d643f009ff81add885607fcee31899c83e69fa2953fcac515b03d5410627f6188f6e5da0364eea531f93b45b011f3072b63595b68da1e87e4073459a26db721e87e42501b6f68e6073185397ed064e663de808f9be80e12b1b0c3d3685e9c96d3fc7e4011f3034104fdcb13f4032b4ffbd18dcc634a80e03015b1bc06c30d39a6181cd362bea3780d87de31b0c4fd69b9131537))))))
(br 146
(br 163
(br 172
(k 8 12 0xd48dd517c0a12ebe3e225f842dd59788580f88fa9edf4d5d755cd05e2f65b270b4374d9045ab602956bc8b4f86aa52d57112f08d2f9fda7b8d155be85ebeaa2b42cbc48d1557cac7f0788bc8d37156448bbfcd88875c7de832458780819c4bf8b939280205dec0dd953eaa9e25ea0162e4f80bd8177f4faa802e6c5dfc255c5ebf88b653fd797a4580ab9788b010fc7c650b4823f4e2696f044b867845e216889889a199f3503)
(k 8 13 0xb9468b92897011a813c65e2234c400a09c66a2d3d03f0b1f554942b20c68497827e86a8220cb978f187e4bbd81188969247fe3091c6460889d0403c4444f4ac22b8d2f0511abe63aa82422d5c7e826a1a8fe4f9aa7d9825e95c1ee358d08dcf1115c7c4a74bea80aa8c135092327c4d00ff111f50237a0f759231447d4d1f5ae23ab9e1aa7ef4a67946f428ea80b085e20f70b6f45701c70cbc62bc59589b07e8a7ef4a29d140b45ab808df22d3a2c1fa2916ae166a2c82445eb0c43f5d0fbd412f03))
(br 169
(br 115
(k 8 13 0xe23ad01234e63980848360ddc8360e8d3d02585013541c19ee944b6124a837726a8380fd1448c04088979c12a2be88c1c25969c006022f112a68a92a19d284a114961454f41596db46617f8dd9326d7b284a0b62205a683818170a2a13820941c230388dad1b01511134940405706bdaa0f0a7a1981e2e30bfe15942516c9b4d1b1ba450b8515096b0a22882b9a9b5b3e06eb4385346f8c0b4445493a71ecfc0d8bc5f4bf20bc4362a337b4d0302c36115babfa4995a6b4d3ff258531)
(br 127
(k 5 7 0xe28c28226b0463fc391fd00c7f855906c4525955f)
(br 119
(k 8 13 0x16249b5a4433a6b1ccc2bf3889e7330674a15ccf9dac36d28e616c5466afcf226e128850392af80725918b11657cd997ac9b2db68428ffcf88031283d890a2bc1c1b3f9b6b1510a1bb90cb326721454345ff35c6803110949d0a0e720b4fc57608fc3f5ff4f500d0a1b0fd7fc42dc8347f3e23fe21406072304e0e4b6203a145ff1c8db5d190a0d88ee40daa85fa57238d04e2d86b8f9b16d540b12d3888a9aa25930444a460e00e4a4e0d89ea4a9fa07d95c9b155b3fa509)
(k 6 8 0xd8f66606dcc731169c7fc1ff52adc88dd911bbce6e8ff84801eec898825850397c0a9c958a2dd09658b))))
(br 172
(br 127
(k 7 10 0xcd2f1ac572f8515c256b17ca71f6f6c4a71f4237aae5e3e8cd4d250b444d4c41a9284a1c5ac5107de97bc8aa1c6c4bc340797e8bfdde2c6a8d8ae062f0950a26944be4c8500ddc1155134ad512f1f114970f0c8191b1540c2785571de744509c3cbd7c0629afa060bc069b9a28c288a0c9c85e034d113501)
(br 115
(br 155
(k 7 12 0x22004c4b41f65d94621f2b02d0311dd0af3d008750642b58a83d009f98079a128f2017185651366b00c07340195406147c05818162b8223ea065e369ac1ffa0806f6168fa809298a6800b2ea812019e9ac0f011f51)
(k 8 12 0xb1a72f29c0cd5058c87b4d003a74bea82d045883f5f4e5b0a0369b9a134053622134053606dacfdf4e1688e4d1214e5ac2b0d715391588d28721fd7816d63e117559504452bc05d78fd8f82ffbd57b2968485e012aefa06269281b0100a5e1e819264d25b12d094111b0560da6be82212848bd5b1297996f682067e428155b0bc497340bc47d4bc2f0317c6b4d1b7d00c1f52f0063ea2f4246c548507d4bc04be81a09ba8d054034d572d110b31))
(k 8 12 0x4858250926d7a5f621c4bc2fbd95244150917aa79f71e45fabd1f32f24415448482203df47c42bcd96b4e4a5e82014bc0f09488d8b1390bd4e3af602006e6d242404cd9bb58e85e88936fa1272fe0dc2f3132af8622a9b958bea06e5fa7b5f54f175abc7c7f92147fc04855fe6c178ac3e1e023a022270d045ddfc32822fe137a0c4bc56271dc4b0ad601f11dd268a82b650bcc47b358f87809c85f6500125310c3552b370f958b)))
(br 166
(br 180
(k 7 10 0xfdacbd7f03ad60e404b41f53419110b718b655b8534fcd4c4951243b809f8b6398035ff578095c387826be81e827e104bc78cd574731cc00a7e878bb8bb3b9755c21d85c5cca51361c047c4d359f)
(br 192
(k 7 11 0x39978836c4bd951c58e0238c5ef19c84bf85e968a53fbe3390fc144e37a070e1eba2bc0c3a03c0e54bd05e37a1232bc9622ede8ae710103398b05d7d41016120489a62ae10425151a22018fc03079462cac2b16c8a83c66a0c245413908d352d0ae1a398d634e4440de67f326c24e1e41f018b082c75777039f)
(k 7 10 0xef3e07887c6347f0b12d779f0de31222b591742a8fc580818350906b3e0084b782c80c58ef3e06460cd849d56a085a8b4f81e9f1fda088c9c3081e29fb1a024b53e354103f94fd8d0625a9f2341926989aa0cb8c2c713831350d67d05bf8c45b08cc5d174033eee008482ef18191f7114135032f1)))
(k 8 13 0xa52346384978de85b296c57a5f2a5e88509489c81563848e80842b8c247409397f0e238dc4150bc108dae6c1d07282b67190a332d85b582a17d39c628ccd05ae9414e026b41d51f822850b1f10bc66e8030a16ca121f4945e207d034142d8968178bc5040cfc1788807ddf4bd040c209ec28587103104e31a35c1f77d412f1e331350710103215e4428bd7c71844bc4e28535319f)))))
(br 140
(br 115
(br 156
(br 175
(k 7 10 0xde1281a01d5030d131ea9725cbc95263624a1283400e8ea81968b907b866a60a8cea494251624a1fa2303170749cba8c2e95305a2a0fa9251221f75c9288c390aac61e0207163b8bc0fd3b86972054350464951540fd0d5c97c8b86b2513ed621a29836c14fbe9310b)
(k 7 10 0x2bca71f6b2100d413a4542c242500d2511d89684a1e80908063d2c4342cc419405e4030d00c5a01c58532501909eb184184a0b1dc11505fe2a95652540bfd969c676b02f0454f40b02f045380b069405808161aca124a8162a0195a4a0b2542afe6bfa10846060f88342dbdc011182c7f101e69a1f293253ff3117))
(br 171
(k 8 13 0x65354161621e5f1602f0474998c10b111317030af6f3f0b866750b012c5a6878a253116d10f199bcd9e9afa063784a1fa2dbc3c4094deea33a79d1de1e3303e903f327edbddbeb40b3787f64b3a0fa8175629c79785a169f8c1310b3045ce1748625b1606220e2080fc16621e2699be818410f2b08d0f1411980e6ac693a4aebd20d67f1a308fec358b979294ecf705b7d15c1031145)
(k 8 11 0x74806820bd1454c788c0c5c006221f34e1ff8fa87ff261628ac29a621941cf200d945c3040d8c568f88a30894d1ad5365213d094ad210940c088191a03ad07d41b10daa55fd172545012bea68180b129787d4fb304bc0c441cc4088398c0705d5429d04c42e4a06272a00c8a6200c0e620440c4c0181cc4038189be8581289a28223782fa41c5d01cc477344770dd51f5d2110b1303410626b3d07cad6b16c03115d072119)))
(br 119
(k 8 11 0xcb021e718b98b8c607538c6aa0b81c1693b1c98ce0f03cb48c4c274d81511452348d04428f78797818931d1988b1d1123d26bb1183fb6f377aad543c1c4c0380e4c8d2281c062a0594a4a294941c8aea178948a2c4262a0604e4a0e0556c4e4fd03a511170905a0b6af4a393702c4b160181ff1d5285848b82aba9186307993928ea3d8949dbc770d8734e06198c40d090b1385)
(br 155
(k 7 11 0x3ccaf5e978785c0c1945c3a22378943a555bcb1251263ea231edd2aa06261e0e0683e060680cd63a068150103390ac72519dd22092d016031d006c6723e0bc138fa98972c64a2e5fc402061e26054e40489f384a3ea048060b591ff224091d086b272ca2f0a1b803311b838120bc0cac4c048184d435300e2212a19cb282142c88424990c1291034fd2d95)
(k 7 12 0xb1031312623a51709c8a111d77644de87ebb450f090861e2f43c0491392c4589282cbc4c069790c132d87fe445e14a90458501a680e499fe88cfa222287d93034fd2f03ea02bd15a3f6bd450913f50c21018420342a280092e68de528188838589281a144e46544901e2ca7e05562490f08d20ea9243c0c4c159dee41307195d))))
(br 134
(br 127
(br 166
(br 108
(k 7 9 0x3a026ca22cec2e78d71f4e99eca0c8e2c23b8e0e88a19a50f9bb4138b0e199a50eb6889160373a02e62152e02263c9cc1d8b0f6022f13b11cc2f135d32c38eba968c23dd5d742606c5e2dfe8f701eb0bdcca1f31d770f)
(k 8 11 0x389298e4229c288d21182270a26871cf07f888b24b80b0818b209abbb4e62893407fcc8fe4445107e3808d84ba14043485131cc4dac8722a9507808db58f81345888ae8b1ff2e81a0fdc74e22762104e209e38881a1385930ae08e79898130272622b2951ff05771130f636165ec4c047d44d08ae8f9780df4ba85a05a36390ebfe8f843278e08406a23e9854c7596877a43c38877a4c703c6d4cad1655b46105c43c417a0b1c2f7193391177))
(k 8 12 0xbc1b036aa771721e56e226210261840c511b551f00c260db8bbb182b231789c45f0bc4e2564a8a01b01a9aa8f88abe2297ca83a0bc43cac420530f30e9c4942aaf8d89b482103cacbc514768fb18c85f158222b0ad85c45c0d03263058be2ba70d010175505cbd7c673683cacdd14272e46c190b0029e27789c3dc49572505bd25300b0119112e4272304e220d0b1a44e4abeaa0e44ebe0b9c4531392c9b58360221ef6063382ada3c87929581589ee48c15e3ec1a621617c3fc5c8e97203be3cb88955f0f3252f1385))
(br 99
(br 163
(k 7 9 0xd9081e60987bb488a63c706c1b19bd8d263559500c52ac8046c1ee341fc808dac84ccc14484a58d1945107f21e21eb20236ee0a31c234fdc3cc02460a2b202360a2e46c253f705723250f36909)
(k 8 12 0x4a8ee0209590518c38dec4a6390444bc140d3bc6f8906ae47c8900564d503ed13721eee090390792bc827dc7d888aebd25052f851325417fc6ddc0317836ee3895e3612020bc2654140be55a4c600dc43651803410d87978289ae8252e41106858a33f70f31f60d7128f7c9614004f4260d85452541e529c8eb394a8015d0e796011ff0f1f163965eca8c211164ae3fe428f663a7988d889d182978850dde80dd2de8b67306c5f7a027216c0463a3ec1f53fb2f4286ef654850411171429c8897195450931))
(br 95
(k 8 13 0x498ac2f06c089446c243c42f93184062f2b0100f095b950500a121a42493158092b2f050f03c6909951300d0a950950ba561e02064a848289915b89445c15b880695630512303082722b2f051ac77010e6e43b8e8b209390d00aaa1c8897c289c5845c501e242178895171c0061b55531f036d21546d8d7c8933950a5079e2975a42420e298e07b93c4acbc4257180c8c4f1448268d0f70242e9587de81587cb87f31a1982b5d0f51011b05ed)
(k 8 13 0x12220a5139768c60ab39112f0504f35789e63fab2eb0a8e8be41055125597889cc28982b711098613dc8257b3107b25792f8500d2a0184e158c17825ac55179dc2f09591625e25c5e5e25605e37a7212621ec0c1f725056f61592856225e260a03612d20120236468320bf5c4246c774a87ee71092569132558c03012060195b882db0a75ac537685b0f1017701e200b0ad8442475abdf42ac7893dc3f921614e9961fde9c45501032b1b134223fa8af01254af011f51b083f9612081341ab0f15b0aeee00f15b1baf01004ab0f1132b2f055d0f))))
(br 115
(br 156
(k 7 9 0xb50fb5909c621630b4a25b0f833b503c7dac1c0542dacb138dac14240d02803cbfc05940f45534013b8f43dac1e2c3d02c6f90ff3c81603114d0b6931f516ca2461681f56f90ff3c88f01b89163ea229a0a0880a8884a2379b12d082221612806463d214531)
(k 7 12 0x11408c4dda314531a0828ec514c4b418536d7da0f514c48471f68e9750ac061eed4315eca2bc5fa2a0d8469c03f183616aa0cf8da44f0c2474b8ca651650242ab62d38d3445a69043f04c0df48b16b09da31210f0b5216b1ac24614993421233101bc626661983fac1a50b47ce322b282d71b484a2c469185e4d08416468a620945e2a067362a4da085a2c69e3131105))
(br 163
(k 7 12 0x14a6318e4c1f54e95a403d658c0887889c2290cd27ee2cb1b0d2968420185e032510c43161e31ab401b1ac96e38eb3a84f175a487b282dba83e94b44907ef4a0f3650224a1fb07996b4848a5758b2eb0488803c5b6935e10e5d28424509f599b2857aca8c3cc090b63fa09110d2b2674a5a17a0155b089c94491b0ba8606458b23135c984f15b458f8cc4b8d89fa1b8d77210f05)
(k 7 11 0x128b05b08b1c1404c2914048082989680224c220a2c809076b164061594131f8b3908a10ef4172c050cd1404210433a1081a1325610027e21036301fb2e1808aa24b48984807880ac4b4653b8037700e4c04fc5b09a483e01faaeef96420aba1aed70a63164ee0905015ae81b181a0acbfcb56b1883c2803430b25d0393050107155090564a0563138b0f)))))))
(br 105
(br 139
(br 152
(br 171
(br 186
(k 6 8 0x2f3365c17ed83cb474ce9564e8e870c21fe09f394a653ff786547079847af5ed293a48bd2f107cabc5ed37)
(br 166
(k 7 11 0x2e7ea3ea1c82548fc87ec1e5e0b9243f8b866925e4e05c9c271053a27309fab788829d13887716197e9294ca52994a34fb1f924852ba8f9a8c1e24fc621c0443d38f8e3770a41fcb80d38c50fe7404525feca0bd5c4460fc8695243d780ac8af7311ee60fd0d2bc7e52fe165c45e2bf7ce971aa919c6008bc5c2f870fd1385)
(k 8 13 0x922f11c6e98513f45c6c628d80eb9d550e74822fe4e362e05e32e4e863fafc0200a9c6e13bf94802005947eca5a704e52fe0f0b1e2741c1b888464e0dc474e0e0fdf453d7918fe1a362e1b8e2fa972bc520dd24048c2903f65a7011b83c2b7837a70dfa4092cb4e13013b9726f39c3f4a77137850925207e47ec92025e1245eae227e8083f227d5c69c1e07e95524a4d51f85fa3f37071bc30029ee3887f8e6b51241e5f9a2483d2e4bb09aa249faa5e74c537e91bc0085e758a360b979382f931694650fd75e38d)))
(br 166
(br 175
(k 6 8 0x1721e5dc6126fcee57b8b2f600aab98e221efc3f43614215bddd28e09efd24bf872538c292ac3cab330b0270fd42ac802c133170a985330e785a911872f)
(k 8 12 0xca1f8f8bedbca705928097e77a11240050d245e4e25cffa443508bf8c00802827f20bfb4e30123218d2744e1a8c25f64207f1af59732f0333f9c1164be345c0103d5c19c13285e58864d486fe2a4fee94f17fc3cbec17d9960cb517d85f65a12f0a86ca3f207e9c638e5e150d7e03dc3f4bed9d643417909d24e1082c85ab043d24f4e05e0257b9d38e99d3089dc62fc1652ac5a0f10c0f2fb51bcbf21c28bd9564332a87385430e71ee199cc7e4afa72f7f29))
(br 161
(k 8 11 0x3d1843f21e06b38833386842e343b51827a0d6cc92c107a50165702c043405ab83872638d6ccf42500216ed1b1e80bb307a7002d0c9ca4858e149da293d03f4e08f82510e082973768d81c0a5557c73430a4d435fc006fc6c124d43f543925546f0c27757a449438d86bc71a0974fbbf25d541d7b1b03af600aa8552fd165ec341a88802abaa3db9c2858cd0d614609499a3a1c35492513)
(br 156
(br 172
(k 6 10 0x1f1fb029330125c9e64f004ce9405808fd386afe004efaa24928770f2746a66162607e84f31f19aa8dfed12fba6fc0ce7c43ec2fa87ac55cb1c57737)
(k 8 12 0xf550ee1e5fac8ee520d404ffe1f330b0af333d0af333d010bca4840b216360209ca65e1643dc6c39a39d41cc3ddf47d718f8af8477f278f2acca7f1b928731f3f8ae00ea9cd64628055c0171370b29430dc131ba7980d0b04d525e430990ba903e616a37eb20af7e6e9e09817e8589cc8398bc2c4ebc13036df7e17d486e0bebc5fa7b130b01330da0d739b802354044373a7016862f59650e65e13a3c990b437f2917))
(br 136
(k 7 9 0x58809d26e094dcb21a2346c4925094878de9136309dd21846fd31a09fa4c57389d2497b41392829a717d9648d371b43354038c31bd21448c2907276f02c63e6e1a34bc2fb15cdc09d791a0debfc46aa0266291b17)
(br 181
(k 7 12 0x371b00cd841e27ea37551b130372504e37330dc7c6d54137704a2272aacccbfb41b088bc6a00f827309cfe5bc7f1b8d8ca7f2f331706c5e3502f651cc2fc17f1b8b85e7a66427189402cdc847f0f8cd4f251446c9c3297cf1a383fd678586e61250fe37552746efa611b0fe4a4e1fdcc5114552ca7fc11fd64002163eaaac137213343)
(k 7 11 0x10f8c176f0dc2f1709e19da719da36be0d884cc17882c1a38c2c5c84bec06e162e4206f185e20138c2c6d0c37b1b0ce343c75901b555f1a8ab0f13108efda18f3436863085fda66a1e3855df126bc370704fbe14ebcbc4020b212184e1fe643e1f61244cbc72bd8b213afc5ed3325)))))))
(br 137
(br 166
(k 8 14 0x491f30f0d44f04f1925b419968023302d5612ce21c2424b38b6fed564473640f33e3a4b8c0919866da17ec20f11b0181e25e1f0e26278426619818e36d090ee9e06c0409e7e6cddccc1d7289a54ec80fdaf87012a487113f09a701292e305e66023825e130e260e35229c33b0aad7acd0e9266037b2937e01f5af4971ec93454925c75f0e12b34a0278c9a8303ce9bf10bde412a43fc24a93387650cc870f1560b29049a8d60913c660987e90ef854715c091f93f0123f2ab0062f130f87c71f)
(br 124
(k 7 8 0x274725631f44e0b18efa2725430360721949d21f8a30e3613860a50f9e999286e15506179e998f949084204ac8090b038578584acd28199e8380e0f484a69c0d0581c1f8f484a5ac7c218242c218f9489e33073785)
(br 110
(k 6 10 0x63823b9484c6664a10949da0700d368a41e18274963bf14a2f7c30926c17e02b2c60600c0452808584804d2d39aca5370785)
(k 8 12 0x134a1f0a475238486b490f3f08459630d6170a7a318092931c2c385963c706e136d0127e214ccf40987a50a442a3848130eca02158242bbf18f1c04ac8de1485166fc12352178c63c71b0219ba79661424a78c6b37e2bd6692c73306e86c3092b2378509016706a520dd0c6a21f1a38066190c0436a90a4d6fc0715827b294a180603df94a6635816293743510038869ca47cd61401cda14130cc7d8c6d9ba1e3c180e2125f0f862100b0f41c26178c084cc05c2b0c2694d485c711))))
(br 112
(br 124
(k 6 10 0x6d0c1f8d81c492389e10c3ea61efa170a0c266c72388e7e071b03619858081e170c03c2f72744f063e8e521916ab24187eda6e1e81e943317b84729831f8521)
(br 110
(k 7 11 0x658c474331f0c0ff1f0d84bf10d1ccf63b080f167998868ec71b41e1fbf7d030866600d0efc9c078a180f1431943e6652078072fba50062943038012fb1b1f1921043211b02e0f949f85a4707df4040c11cf47c470d0134a3851c7cfc752381ee29cf010b09c4501be838a54900217612d3640fe783c6706c77d2f85)
(br 89
(k 8 12 0x1144e08e3e3261df8183287d1ca4a50528e3e324209899394bf23e52420701c650068e3e527e238d4361401f0c1fa3a18274721292945f61fa7410bab088e4e3e320180b3f09e350efc3596484215f94c837070f46e2b94908f8161a5f801a3948f9fc28d873908f93a270ca1f2103fe06274329470c2362181e388a01c177103c3182593281a1df80f9ccd94a4e32198666e043292d590ccdc7fd6a04ef42cdf8bd28619d50ca40fd5654e869eca038074e5e9b806bea330c8216b02d430b09c7a434e038c31f71f9860b5700c16c3a74337291f8501)
(k 6 9 0x234ac065bc1fa400f363e32420a51d8e1c70c877e063e80c2fe834658c17d864bf239f85812198d4310e370131c8e7f8609b751f19211b))))
(br 162
(br 166
(k 7 12 0x883a9e0f074ac078a4ba4ca7f00418525534a0cbfe0938a9a5328c1a733bfcc998197f064fe3a6a02f823f06bf80119199a83f06bf93800b6a783c0f99363f2226a11c1f95a87cc44649b0b8353dfc742f03837d2066ae33ac8bbfcc97d8320cc5393a7ec8bec7308c0ed632fe118fd0e0097d84db58041c9b398046c67a419936362923ab1f)
(br 161
(k 6 11 0x156010ce0209b014111356bb52645600704b28635a503a6a1b0a6adfc0754e0e22530740d0e8581c6c598d434e31a838097d88301fa404353f8d90a07531f)
(k 8 13 0x364e993a43a560b81ba5014314c67012fb0bed3250b347c55a19382e1eb394a2acf4ab171f9c12af9c54d28087f1b023a7590bec045e64ab1f33250fe3f93a195609eaf347cab1fc9c7f9905f5604e8e27aacd56af65063e66158d53227112905341948ea0de0d3c050c55f38d1a50133035df110ac66351b0d405045594d0c4f07a94ca56351d09e02c5d64653f94a18a53feca1cce6417c8da0c1e878a54c0704743830bdcfca40f0036629333dab1f85)))
(br 102
(br 172
(k 7 12 0x12411e5f6fe222e12156176641248c892718cb183200556664a860042d664914a9fc60a00b4b661714fa43060ca74a937e0ffc9d555f2fdb23ff2687799379c602aa530314fa40aafa1ea67fab1c6ca71b58114d7f8f85)
(br 187
(k 7 11 0x198937e2e2acd11caca3872320074a937ec6129d419c96a4cc52a4df82fe0e9524a5e347431ac722978ce3471fcce32f92a6953ca933432a427e9869526fc140486609149b866090cc126ece3f2025ac095fac81e2bf6db5124de6d119c5983bf0cc331f713c664b534a0e9a25f52a4853c67185ea594024321687e91f85)
(k 7 11 0x5c1b11c941f8d8c81fc1a494efd8c5f824bf838f05f28e1fa4b8c6ca68624b8c06e9526fc608fd242f952f1a182814c242c5582fd0b1b191304c09650aabe097f17851561b2511d5652478fe362e862c8ab2501c28fe1f195fb196a1f93506ca048470f3078a1bf88e3e2fb050d)))
(br 97
(br 172
(k 7 11 0x428821fc7294ff6217afc5597956af0a3a42c06a1f182a7817de3a08b43c110de1408bf8fe6afa0d58f6a2fb3295617d88bfa086a5a07e41423c6122ba746a1a9f9aaa50d65ee3e19cd4beecc850980fc889a97d956117f41014267fe319)
(k 8 11 0xe31e9c71e5e20094c65146b0f9fc55a7a898652adfc2c247f1647f090b5f8bc28125594c94bf170bf0a534507dd56028606b8ece38dbc59671b3a54d56c61fd3c32065fc5f77ee0f981e5f62783d941938c5e9eff1ee07cc7c4f65011646d89e3ee0fc72fb01f8ecace059157e1a87f63a787f8fb8063fc290ae31f118ec23efb22fc0fd09c74386a3203f40cbed0443a783c71a08444121f84bfd961c72f1f90508bd2e31c686034658c6cce18efd4c17ca1d3a438be587a44f0fd8434f0be3058d))
(br 92
(k 8 12 0x44328a22a3c3500464010059c7f11090b01602070a018de2c818091a36ab6300dc607ddbd2e03711785607e81df98ea106dc6036f320c03718c97cb1817d9846c5e03c70063f3d2e3870c76b1f10e1fa2663b298efe31c7e506b30a0a0066a836305e238600317e388e19480188a29566388e1848063780d8c045bc05140d5bc4405898d8220786320ac04237e0c86a020d505899a808d71ece5a87e0c7f0031f91339dfcd4461435178add21f81823c6378163f1b17e182fb178ac066b7e008fe1f35850507)
(k 6 10 0x31c6c02ab2fce9050ab9f927aaac2885090c8531f90f3f06d0653559bbe82f9e906e5f267c7004c6c75310b8e367349a6757667487e506532d))))))))
(br 143
(br 121
(br 152
(k 7 11 0x2e97670162e5e05d9c028b86717b301504bc444b87884680828012f176721046df8bb786f1705c2c6c02d980a8204c142c942a8b80f0105216107c0ba7a84800828580a420bc245c7cc04de819cf8a7aa945c171302f050b04a0e01c9414fc4682908de2f17016701780828587a05210f271524fd1b4aa4cb8858b8da13aa932e2c6208033200aa8a5270907e3)
(br 162
(br 166
(k 7 10 0xc262d6189f92e11ad66225c75e4bdcc19c6dbec1e058160f613fb06c4fb1f8838991b0387885d1b619701c41790cef35e0d81d8e1f8a09847d4bc0b06c163ea2c8fe5c0c17c8f8d11b03d280daee887827ecc83ea7f2c2039f8803230391a971bd1672701)
(k 8 11 0xd77cc47a05e3a7aa64c84a3af205fa7b0feebd64041f8a981f900c7ebd742a818f62bc3c72ab2e027a4c8740f01002ce0e87acbcb18f23703eaf203f1671f5273f010dc6b0bebcf4032eebc2f1b80c3f168938fa8ce2f90fc54e5c0554b105d1f8cbb3b8c431f893808c83879350371d7907eaa367a1e8559f50b0076b489ff923aa0ddbec7a1b8589c9405b6816ceb23ea359aaaa598d0117))
(br 172
(k 7 11 0x363cd02f0040c5f7407e4d6cd1444018883511450be47180dc44acec605410827d1100a56cd7f514c226e1f54c0bee888180a0dbe9227d218a68a052b00317dd1f514459c7467178dd9a3388a6e56174f4051303f63672e814040c7c011f82981694241e05d5cbd090bc4a02ce860fc3c0bb8d541bab8a13f0125676327)
(k 8 12 0x4fd14cf28a3345d0c611fe88d8c1790e4ac20a0361213f59c045c1b1cc12861842a410b19c5c0b0ba180828a506c4d9c029f878171f307f5ea90031f370bdfb38038700cfc25370f016327027254306e4a41298062f03c03354111451bdc57008180f876101b876107e02063e1780c0897802070e820793829881b6fc445c368d45c142300a2e5e029581a8b888140d1433958364e2e94c0167036391))))
(br 115
(br 161
(k 7 10 0x9f71140a620284c341b7180b07210106c4d8290a885d071377a0a228215ff05098688a37b80323e105310673102c3514423843f571eab782c1c6f705e22307e90f08280a08216702cce360047e8a0181c844430b84fa17bd99f806e90b31c3f201a6c44e16721051d)
(br 166
(k 8 13 0x7dc161fdb13a4222a10ba43c4708423acc447f6c436cc4308b8fc888ac883fa3e82fd26d8c21642667486c61210f510f22e0b9f8340fcd198812bc966a3771f902f46b33f0e11f9b30103f3661847e68cc6c407e8687e1f8353cc0d03f4057d410bc8fcb301b11f90bc5c208a29a4c454058b9d207e68d84c405b582f6fb03f42c5c34e930809985eeb30ced61a07e4b4ba5eb398821af90c20339b1010f412ccc70df7c222822c66dd43099d0467210611f9b12d0f1d)
(k 7 9 0x228ded20ea2a3a1f5bc068248962319a454030f41470113145318af00b3908020589b4999281e0fc8345400d8c1c1169411141b43510031fdb10d21a004d22e3f22b2200c699b151dbf)))
(br 109
(br 166
(br 91
(k 7 10 0x3c84c090698f70fcab898f82609ab97a1234886c4742eb59625d0fd42f0979bd3100317afcd2836201984090f938582f518705faaf3ff84ef603d78da827bd0bc40f5eba27a83f3de0a93d47ccc7b31f2101)
(k 8 12 0x742c31875ad6242162e74a02a4f272105427a93a7858f89128d281790b7d87dc0330858f8fe808172703e4071880627012f90b093a423a095842c20ea44018bc048491004853edbec7300ec40274885bec4f3bd1c7e47dc58806024219e3b3bd2084742e4880b0858161701559808585c0c8090ba96213f484046b008ba783fb2f977a393b6810ac8269452ac94aae2e1647dc090b1301f94fb26c061645cbc7dc1732529882f210e14f0a8fca7d93627819847dc610b1db12d))
(br 171
(k 6 10 0x38510b138097c80e175303a6fc2c1e025f274a987d1d11450b100938384c1b0363a7a369bc018d271769)
(k 8 14 0x2ea78d204ec6bea48d8808ab68b1152d04c21b105c9eb1011fd07834b68d25a2e1fedb41e1084ed201abc406950ec6b22283603b7b482d4fb1a47dc153d07d011f0be4743c940985da400b185c85671c008b801914504f1a1b49e458c1708329b683c9c050c1e84a022a00a784e43b118c3c1c138381b09c944d8c06c4a6e028605ab22612d8cd80a93b683a5a2ed37e14cbada14c740d8fc974c43c5e988463686e1ec6260bf674218584a424ee3070119)))
(k 7 13 0x47054145b4ce7e122e028a22f4a318270b0531dd20dfe4f521c71f3a42153270420a0c6ce067482e3a082f317bde97e050be4253c544043c04b480569a300ace4c9684e13b484803f251107218149cd2134a2e014262a06c267305ec415b4590060b621a5644cb413b48220504411276917091d7f))))
(br 115
(br 137
(br 167
(k 7 11 0x4d6391d0c33f69096233aac411133452505e03070020e861201622ab0d1622205d5816027a0944762f203ea4a2c494ffd7c55a68eb8e3d6f0184d675589a22160f0a1997a6087c12d63daf4040d88816ab41a71503c0f7f30cc308fc99c3f6448888e11155a08a9180b11219560588c2a685ec297a5ea920044a0d85b171962bd0c25e21b6b21c705)
(br 175
(k 7 10 0x17948498d091297e46848920b259b15652004f37f368a718493323928924706f8ca401a38c20349bf63054560306ce35f105949b202dc42fd008391a55538d8a9c6d2138604a2f11748a82200d36222a06e6c062f7d0b26c068e2fc82638d80d8524631c52e2f69e305)
(br 171
(k 7 12 0x10a82497185581602528602ca70c6102d56820a2ad0c1f9481f0c0883c288271a15d4c20ad62a1a7b41171828c315ebe7505446141c55a19a7b427de3ddca1e611f0a9a690045444169c38c1f0c0f4441e1423b8e3dc720ad74a19c856b1b30d0b56214a5a46b3080dd285051f)
(k 7 11 0x4266114238cc22524263afd8c57041a484a47c1e6fc54663084b36e36326cab08949082a14b981e2aecccc2129b501c1e291f856b234060234a660386c062aaa009ac4db597f8c21e3bb04614db59992835d299805b5b04047e2a0a1085ed271a182206198821fa0a018d205c10bcc032f7a71f29ed))))
(br 146
(br 122
(br 96
(k 7 11 0xa52e8ab538a8982609978266b073d0076b3d2e8360d8941c0b136ffeafb12f13e700efe0a9e85ee190bc544c7405f9c290385c7e4f401c4c7e60c3d1c74a12048e823038981e2e309e715c1012d61c6d6a709a502e1d2967dc25fc00f9ca574fc038480e00c1c241f901c36ff2667a42817ac78187e01d39287e0b2f0728c0305838d8a80e1b1931)
(k 7 11 0x4e748f14a080b13148aa17c8583af88e0daf82ec1b79836715f4102a5f217e799e3897ca3876c7b3a0c295d417d031560fa17565e0e769e4ba06188a40bb882c4c0589806620e379a03e0e7a3caac4c0b8d99d56630a4e98306599af067e20dba87a768a96a1519c0a831f91306c0a625d41e3))
(br 112
(k 5 8 0x17417a48fc45d4718e14ea83f29715dcd03014052e8bb06065685)
(br 167
(k 7 11 0x6700a06677d054048dbe85803052d00c1b851706c5fd1ff82f1885ab07e0b03050abaf02dac1c1f8fd9ac140b131b1f06fe32f1044bc0597838078f8508533858385f17d4694e539785899c685171b02e0bbc8e17d8f672e9ce1362a5a038bc785f4440c4686c392f1e3142709f8d832c71f97881956006110ba7152c5c69a71e382f12d054fc41b2c43ffbd03e13f2f0541)
(k 7 12 0x3580afe1203f78c4c019e8ab1f909024853d05ee9b3f6090a7a10a2213ce2ad60440281e08fc80acd8b42c478140ec79c4c33b0454338cf822a1688507fe7445f5fc249b02b36160899cb44c74031ac3236355ae1420924ce361582893561219cac0503ed2bca56697a8552b1546d0abe2579f59a850b131f07))))
(br 136
(br 159
(k 7 10 0x1662d00d1ccd088e7293f03eea5a47691662d052cc832d2381a88832900cc25a01a3c884e8389d072b013aa5f860343ec20a23c6f9ed7d881f9af00fd293d078f9f8320654e3f1f91fb1443c0070f341fa513dd50341)
(br 175
(k 8 12 0x2c04360523cf2018078668c2808060a00d868f6730ce62f1830c3830c8fc9862a22044ffc3e63a0d2414350401b0c01858320c822d0b90a2a81a482a8803e182d20978288824b0828d8416719aaaa9830281fb1f91e82c440c11044790dafc8235fce1f06c0bb0828684501d89a22ed50185911ce5a02a0b340f9468248fbb08292824b0c687ff17cb0b342c6c66859fe403f39a17aba202e5e0a365342d861447e969)
(k 8 12 0x3f00a880fc9e826bc7e07e49212199e80c8809510667a0fc92426441ef386fb1847e42401868c2d27a821b6221266906064d8945e3fd81889ec88113d1d15c100aa20dc882e492087d239264694010e43452b9c46449b36e14ce3a2a1261a14850703c9b428a8e96aa209b02754bf0c4436238a511418bc2c89eb591a050147ec916fb078a71b29d820692248410a8590a0349010d6360ab0449a701670fa150b2f452920a07ec7e41e49690902c4285924046b1ac6c490a80b380729831db4e66ba40b851fb693d1f)))
(br 140
(k 8 13 0x851901c2f210861410cae08a8950cc8d28218510a02323e7a07ca4018f8cf68208883a14850390a00c47064485608e8a83f0089f701a7002c545c440f0646940d1140ec12143401889fc884503888ebf8850114e02038db3aac7c2400d040943f6f0714486751ca4748034111070901a063780c8474b786f9d2107e52060e32ba044bc2088818089788ac2104440e541126904cc94178ba11030702a1608969560188a0a28481145038ba0632688be4f24890444010d99c1fd11178531)
(br 87
(k 7 12 0x5ee23c194854410aca84247024bdc2f915418fd802ab84c022a11c7ec10e391d74a41318ca85a470fd848fc812428a8432adf6048298501425d42904a385f267215a6542c18a0867312f70ce622a042692504a1401086f4b33f05311f90f)
(br 122
(k 7 11 0x120e34511028486314a54f429f0c440a122b82254f46703f22a45006144425ac01b88023663095c6d20897e4390d1a23ee030a261c66939c84440fc8fd8f51ca41e8890c242d10caae8d205884d24a228489a410547091909c2616911050be220153edbec11348fd82e05db8531)
(br 112
(k 5 9 0x16c4034144c07b06438e475d2918e0a120269442c183f20a42b489885693133)
(k 8 12 0xf7049538c2f21295d02a1a4a808983a85c28164a0089414c4084570438d1ca57423e68052f128880bc606f0c170a2631ec42a02d36545f3331e719c109e888c3428840418c94127a1a0284214895a4f4c30284e08a80a428179c093561404c3022170a6385414340500a3f23f63d03495010b691301238c5ea179f9483f23d0907c30e3179e94b480a05ede6cd3f1a47f26a979e9490ae80092b382f091288884185d4be4ad2308572ee317867e12109f62f6169050d10147b384463b08281e0b69853141))))))))
(br 119
(br 146
(br 122
(k 8 14 0x2ac15111c6228a7182848090738c14e4059500e3a5d0e30507ea72f729c544415ab1d092905a3639c44e7ab3704ffb593d4fc358d828070aaa8fce10a87cc8c2f7118569c441b42d58e87e0507e03e08a88d2848b85204474252a558a50916d3ec80a5d1ceac1cf9e941f31d1101255ab97980e853ff0123660d587eaa8578479d5c0d8e84d38a80245474442714a2a220a4606dcc0d8e848c8984714e074a2203d58ab2f05ed)
(k 8 11 0x922d137682bb891c6c0a3b7340985ab0702a3301c245c1701c2e0bc1fb6940aa9c122e722276ae85201a128e2639ccce619c3467a309fa073fa509171b031e7571c65ee6ed01a2e3906c6207a509052704daf87c544c620547db40544c44b423b58a41b83a344c551f8aa07f9f8387f1a2e11c9c07ec691a3e61787ff18282a2d0fec018386fbc07a70ff162132d7186b8d17f51eea707151f31108e1a4d85f7d8507ab091d))
(k 7 13 0x44110709214e421128333c98c281b55938361322a23234a00c4881a142c4e22ab1d091712222739c97410a162711558e849485580e1711e791002c0c45562e08a2c89561f9049b1d110709011171b245e40722d598ca82743234271b21043572a00e44ab2e909492217664ab1f0709ed))
(br 159
(br 91
(br 137
(k 7 11 0x3ed0ad8c01a49284309406c676964847c633b4c642578e18e01894fd0c24c6802ab2569ed10e360046c57a492b48983fc339774d20e1206c00586bcbe1c862491fe6b3f01b0187771ca7e2acbc511b87090f11de1781206fa018bced2161c71f052cc031844e1c43803bd1ca7a8090f4a6180d1d4400ce99d9a2b04ac621c6c158418cffb4870103c7bf)
(k 7 12 0x13d40504371f0702541b16ab4df8af0840462821a404c64e0982155630bc2f21051f8718e8631d0f9c00a625f956397810b08bc14ac0d8bc15861282062432a5f049380ac7a80a3f3d21a5065405f0e0a6200d0d860e184bda41881c946c9d4bc143f2921c71fe5))
(br 99
(k 8 12 0x76807185a6fc9f27231d3cb10f564120281591bf1b649af09a503e69f67da5f814638287e4c71f71eac8bf2f700e05b100a7b8a80aed15edf60212738a05e52d20087c630c29a3d019105e221eb0b4df93e65434c884888e190c249124444244358428a1cb922061f82951870043e425e9e0a38f143e00d0c12a20a40a3614a19420f228e00e09e700a08cde705406441082a1f2df61f91f95e5)
(k 6 9 0x438485904e8e13cfda10854127213c4c3af0913cb20935f4a13da049ce28c71531c017682a788ec729e50bf3d4cb9da43d13e57c12bf410dc6987108f8424f95f82663872795)))
(br 163
(br 95
(k 8 12 0x210493e4514c81517b4f3df8424f902e4e095844ed37f2a10ca46941164031094a885e510d2664e1a4949f21782a098822052549ca218eb2952f01495251504e00f1bb9c6864ab1cbca5a79c239493e40313852420a0293e71c0ab384ed32a3fca3183642693a412454d35e664a0075eb2288a66949a509e2921f7e1c69e2e54f2fc3c24dfac82cb4d787769e5330506c0febc040c3f05053808a97c839016743024b8c06941fb07892e3a59fdaf03cc49014f11cb4848434754944e9248cc078a4807d2e34708f3822473901e2d28f70d23f602830f29c5)
(k 8 12 0xe76900191671bb22227384c3ed32a0052f69591b8718bda5640402a232269372444c41c883654a54bdc6d2b3ce27c861956900a4f951831fe50077e3b8288605125a42452a9a0c24b494ca505a71f11c665e867677e34848860fab95a4a4dc00d78860a625f8030100e0cbf63a9845142969c44475311c6c8401c786c03831363603536301636090e57b33236fcf5a4210249417a918198e1fb0847dc1e52a4978be207b91c91bd211b0559c5))
(k 7 11 0x396e8851f49fa4ad24503f617e9ffc047c1407e47c14240183d1d4500b2f910711dd0039107e4bc153e65403c281485229220905b10911129c2853854503fc3e617e8726f07ed78483ab3910c7afb3330501c5)))))))
(br 114
(br 127
(br 136
(br 154
(br 166
(k 6 9 0x8d1f7612271c4b92a18de254d80c0300cd4379ce8be7c936032f719446f5a2674225fa460747dc131288e240b0022fd13235185)
(k 8 15 0x155c40c86085750f70139d854baa82ede4607eebe7d552508c4a4deac6816cdc6d6c488d4310c0426094590b851551b5a2e05cb22af6d688db52a8081c1806ef085752389107aa6a80c8c11989aa1291cdef82e11cd846635b1a2207de149b03f4310347c50cdcd924c173f89852510cde2034dd37ab1a638b17f311b9e7e7aa8503530b33a274e5cc1d02a3a1ac56747f40423456748d01b1afb9820ab9ad43fa56ce9a803630dd0c03128558923850f79))
(br 166
(br 97
(k 8 14 0xbe50f2fae4bbbc3c011383736031910a9d4691267b847cddf2e1e018061b971913ec6903cba34854ea34429fa7684e133dc23e6299166501a1387be5c3c6f0186a9b9719af58f533d122d5dc7cc0fd118fdcd2272d45b320a40584273481c3c2d1cd6a1fdd722c0b1380b086545939a40e1f5eb4206c9d362c8a15537c809ae21d0b9cbc686a35afb8771acb83f1b9b01192f726d3a06e1cea01f0eb80fb757081b97891df2e4ed0eb878363b9d49c1ff4c8bec0c1b9b1900d8587fba84fae4b82f9871b898d1f1)
(br 115
(k 7 11 0x1476d945a1848929879f881e1a43c545944dc68ba32220291fd9351174621e5b66168291365391b6a24283c611f14cfcc44610c27fe154fd42900d6f59f98c23e7e210b3e60789fca3c3cb60c8d168ac37ac98ac0f1499d7122b4fdc6f70b7565519d)
(br 160
(k 6 10 0x3e3083261b3184e49c09a34e6748b18624738d0e44d9409da8268d992d0139ffeb0ee731fb5884e8d5e1dd5c0da1468368d0f75791ad6b1b30f)
(br 169
(k 6 9 0x9d17d6349d0b33b121173a2a368b53ccb272260ae2bd3f3817f84d55bcdb6740fe80a2c6f27b9b28de4f2d51)
(br 187
(k 7 13 0xff1f0260e8d9d05fa0f1992d13c27abae64b46549162268d9d8905fe2936a7814f5c18e1eb4f2d0dfe13f2d3d7444f5cf1b4154be5947f75c24cdfe3f155650aacb162d36f5cea88eb2d278732b1f8a488ba19d0f0a33a24e645a28cee78268d0cb7d89d32e8a7a842c98892eca057154f3bae08994a74da2d3d41163e226516b7cd7e91a3783f4b226199ffeb39)
(k 7 10 0x168ad2d5ac68648b01b1fb09ca564b544772e82346c7eddd65161e138852739116a20186e851aca1b516a28d03e867411a86070dd9938ae50afba2c8908a843e7459bb889ed0c4e61f42398e72e768dc69da8b51651fbd7))))))
(br 160
(br 182
(k 7 13 0x1b96aaf3c80d79afa87cdda2181c362bb33b40c88cdc6941b98ee6f59b30e72e399281f6616f20dbc5bf439d98e7da3e27e6679bc4892b12f1269610fd10602b507d4df5e1b8a6695f720fb6cc9b0db99e68437918793f9075c58407dc4806f5a0c3fd891d611b87)
(k 8 11 0x133bc270fb308d8364c80e1e3e210a3af24b89c386e1bd084d4c6501c3c264286d849e3c20c3cc24e01c3c9313532504daa711394c1847dc4e3c270344e8089c49a42743e849d1389bc918191f111fae75cd0641e2752e3ac30e360647f61fe07864262b865be47f76a0dc53a10f0cd99421d6744de41dbc50a1a3c0dee4021ef209836f58ae3f3b8fcce87ae81a4c81a7d0fa10983a32a601e3a2def03cd9eef6cdc8ee00a183f51e0e0390d0a61278303))
(br 164
(br 182
(k 7 11 0x23c7303c5dbbe1bc4be4631ee164e6521720fb47c54c9b37889b930dce60b64c7c4fcc9ba124cc2a3aa976906ebea1684f556507f37a610ca4f68d823afb058de27ee01da8362bec6cfd4069baf02f9651a8d81b271b80ef46a9fb8364736aa5c8711fbae4bfd3c1e297301)
(k 8 12 0x4ec2ae6a9aa1f1750d30abee22383e2ea0fdd543e2be1ba9814b2eb93d08be53388a1276104e3e206e85542725d4c1c3c9413b68b40fdae9a871096f41fb1383e5d741c531454307da1dc3ce27594f060fa101f06a20206064a4061b8fa0228802325f2363ad84a20f7908b145ccbdc428fbb88eb511f12903801a1544c2ae078a72f70f894d083632018530ae203060080350a5c1c3c0119530b))
(br 156
(k 8 12 0xf2098d82e284021e0f1e03800a7dab57c178771002f2176113af22997a9755070f04971690f27fe4e1697c4eaa01e0d4d0e264a06c6451170a6ae0d988dc1c234b87e97bd264c251a70106c22530640fd0783130307fc014f0382fb8c8e80fb954647404be4098085171098b8e114554041e0c191331f24c87c8fb8be661270020f710986a320e2209397070f20c4c15c741c0f2719530b)
(k 7 11 0x6ea15d0a203360440465bc3111fb4098b8175503c7c5d4374e9857c2b8bbb61e3c0c8380e8c80cd86551176f1b3b4530701dc40d9881c3c3176b08472faaa1c9b531325004261846c30b28b65c4937ed2b4ad354261b8dd79afabb45c1a80674011d02359992d9b8d))))))
(br 143
(br 166
(br 180
(k 6 9 0x3aa347c4623aa88e6468f883f46baa8b180fb889c85f739a78e78e30a7444744f07eae01770f8703c732cbf80f9d30ab9120f07cc443130862510ff17cbac68571d1921)
(br 164
(k 6 9 0x46948473fb478e6e21b2e224b1751fe9c896f39d07de5c0ff1fc8b12946b1939283ee308641fde2703)
(br 196
(k 7 11 0x264e8683bafa86205809dc77733fb8dad15a9b022de6a79d7909835bc0f24cfeca71a51a7f73a58cd962008b8223bafa89b39a79dcfee36b494006c416ea0f04ad2263bd543fb0f9c386cb8088fb87f83ff0055517bc6f300ff0fd8f9450bcc0f65874103)
(k 7 11 0x111bc1fa3f9411bcdf25c70a6de0303a9e0f03cfe584254681fa6f468fba080f0fd4787f71a561dc52de109040cb103d5a1fa4b8ec602e3980c68a6b422bc830a087c58ca4318fb89b781d3fb06b4e469fdcea6c8d2347c4172fd0d42e835a27250fe56a2bc89b2fdafa9363e61ac023ea0b805369e7f71a421a2cf215503a47eb419aecf110ff0323))))
(k 7 11 0x38b78ad355ec682e12b48033c91ad24c9442d0f8329433ac8d75949a4792344c430303c941ac6807c27311a5af25306c68e1bc5c4a17cea62030b4113123450de0345210b453450b4bd0f2943084210b4721deb791bda4078ec485a1d5363c706a1b0d4050c0302602464345003b51d16a371200c754c03836319))
(br 139
(br 108
(k 8 12 0x741c29838c81bc712e363386238071d19210f2890754f1c53196304f6526c74a19dd703a0eb2a7b0855010748c1163b8a287207e9c4c22294c0c6b38cd8e8c871d70e29e8e2796366c61c40e8a2d298e87828550704c0c0055584827d184325f2364781755618dc48425f0861c8b3d842aa0622114320981c3c754c03ee3a9dd713105843f2a88d141f83aaa1a130f0585)
(br 185
(k 7 13 0x5683803889c807011d1911c070e8cb48360741f1c004d282724d80c74670c0a7665a569c83e3b8e112827206ed40f138f8e8cb1807d993d9407a796a75cc8c61f665a0f99e126223e021267f6794124c45c7ac63b281ee7111d7019874113b183e8e720fe8c71fd16ac8c1b5192d45a1e4d9953c0189cc19b191f1d05)
(br 94
(k 7 11 0x9b2308c1c0719032378601baa8df685d1c0b8d8371b7183e38e307196900c0c80269151d1302a3a2e298441c9b072021fdad415b323c44741dac1136a0366064066c05474658626031c42608bf8b8711516a2a021b80426d2530042e1ca775c2f91d11075585)
(k 8 12 0x1c66cc444103e632229e720a80d11ca4153d94448461439059d18c0dc290ac6348c898328511e3f278ff5b0a37360771c1d191a40b1129c28384f6511e74473191a19013913c1304e6c541e191d05007c3c702f911390d22601c0437363a3204c064601b885f210888385f20be454324217c83fe1c6c141443202051b09e02191cc14340509c2a4f5680818190f709c540a8fa832152f91d05f22b3a261b85a11710be4223a0a95cad9d010785551f))))
(br 134
(br 108
(k 7 10 0x211c09f587948d8088d949088e76807ac1f2678889e6b8883e77b6a381ee77a3d474078f7a38a2021e3611d943e62895b1ada3ae64a25a3ad44828d0f710512e8b0303de42e09504530d8fb8f372261847dc074021f424211dc4c20f410585)
(k 8 12 0xde2110f130a7414109488230b882b48261c82c2842bc84e3d1a2791cca9d05630196315c1f0a2601f0a26184fed2f1a3982a568fe83c046c1431c6cd2016023234e1c289871226144c718d19e0200918a2e206165ae1ee1fc8e91c7371132a2089847e27f207e8808d82aa8f8128981b0f1296933c821b1481b0b6b6842606b8e381e32c600c299faac9743c132d06fb446b193a61719318c309285b2ee23b40f01eb0e6ca0f16ac8d87880fb81b182646378a5dc4468e8023ee6fb1325b5a0f1b1f0577))
(br 156
(k 7 10 0x22ca113d44050c51350d40b57c56020ac06866465158d5441c4ba2c0c61289a80e289a9fc851070a26a0ad60e805b9b8cc83a570d2bee2c20da9eca39804b5450ca407e9360fd550106a020601faaa0e43370b46a1a0863fa022c8ac865a0088c3992805d40115357945)
(k 8 12 0x158d6851a4208d0709b4cc876b489ac83615a0e03990d5470c8d2100c018d1c6640d60cb41b01b2a8a194a39da76928260e2114252863988610c747cc05da0894cb5171c470511fd650108fda8b358f87ec711e4c3649915c408a2918019d005943a2896b4bb813712d4a20e1b1451c8d0031a136915a0e4691a2889a83a235bc43538cb84e97250dba80227168028b1d4f11635a1062b1710b686641b51474305))))))
(br 115
(br 137
(br 175
(k 6 10 0x22a091c38da7b48b01f8ce33300d1f0ca40d80e058d8a8030793c3006f0ed4cf8c8ed212235a48b7e0e439b1470cc159b018580e238b01c9769e305)
(br 167
(k 7 9 0x15bba136421e85a2999ca01ee849ca08c84199e85a2c28014342829cb80f741c2984685110b45bf0168ae53951a3ea1ff80eea10b8e340feb28b4129c4ffcce9c11a2a3e7207c543fb66dfb265f81f28e33185ca45112305)
(br 95
(k 7 10 0x6016020f0a0851f756b5949083f2900ff2329c108a163f01050140e419ac4182a88110705ff0687ba531615a0e1f81df866451c6671a0a02807ba21a2822918288e878212ed58d01a18fd94f6812667c76a618d00a460176e4c47695102206046bee290b85dd09)
(k 8 13 0x22ca446cc2162ca408e2e15c6123a02805235a78c248521484f4cc14914f410ccca4e505091ba8e6e8616902c699f683a3099823f6c188a3a4d91bda3084998fe882208887402f69c612676ad62a01e14c1055ac1442908d60a520380e050a1056104196c282f280307dda7298b01c0fcc06226e8168b0a42527a00cdd47291ca4511238288a8dbfed007ba61053ba148221605e585091f))))
(br 136
(br 97
(k 7 13 0x18414c2e15f43db3458db5ac288a8dc11507ab33f08301068120efa388a8589b3d53968630d3741e2c7c0b1b6122e03d0a0f16ca035f49d07f67e66615170351a5a5f6053072287e0a7e72e22cd80547ec1e0a7e1703fa5f211298581916067b6463d170a67a190b8531)
(k 8 11 0x3082914fc40fc879687fa0148b2f62428b9982d0885a2c4506d1a0b66238b401eeb5e0c196b77429888167e2322987d9966098a7bb16479d071f00e329ebb75419c68b85f639e741b429fe8981f6ef0f879686b9f9c6a3b485d2d00a6202ae9f887a2247f43debad0bbce1f22cba7e6520f6501f982c5acd94434da14068e1c32e0a9b4282670ae8196c180fc80a5f65d932d0868575471bcc5546eb817d15981fe2f94775659d017e8980a5f6317d0b2742fb7d47034e7011c47e46207f5840534ce97d8c2ca17c9a6d45c2c41624317d2d3351))
(br 140
(br 156
(k 7 12 0x830b07dd720165f2ea8329ec8a9299282f1e054242e240b51094010311e2a00848023216821a2980c29a7d85829c492889ad19858b8231714c22168a6200c0b0194c581b298682206bee0e8540ffba94d9405a298c0305948f9e80b892982253453121)
(k 8 12 0x635a0e234ea0e8217d82fb9d2100c74310c64d06061af314531884bed04cc007163a41070bdc0f9f9aff90484210de0e21410bb66218ba2fbad8301c433aa28e0bec742fb05dc41e2a223d1b268300cc65f68266520c29d8d451440c6f12f76330f10cc458f904440c1b11c6611a755ce8384820a28ba061a019885d6f0de031f3f03ede8e098c4ad4e80c7c2c1c2e83882c217d853075d9d0520711032119))
(br 133
(br 112
(k 6 8 0x20cb614ea00c6c2e949085d034320e142d1767419498069d42c18f82a38313fc490b0624c1626310533)
(br 92
(k 7 13 0xa230170c0cc4cba0ac60657dc08bf8110b1f09022165d8289c280a05814051f853106401088151424c7bc62237a743397718293a124bb8c0044cfe66479d19c32a447808265a1605a2b4e3540465078623f8c8f0b0ee010fd33e3e2c16141c4e99861838894837ae838c8055bd4fa3e7f2e9f9866c20c4cc5bc62341fabb3a0a01a1b0fd11afba2c05318521)
(k 7 11 0x66fe07e0a1e2741c4574251090c330501602d5e463fa670a6211e1416ba9121f88ac143c220240c03434722c56045d40b05ee231726832d20c834988a3c28385a1901b1c27e60e0b5a1482b6f5050311036174023e20f5a06ca411f08281a380a88afb801070874e53163185211f)))
(br 143
(k 8 11 0x389890cc61143ebfbb0c48c682420f58c310b66c4da4cc28b180b23a8a181289b181843f444671a2e7191d0da4a40e81a1bc048d051446a8b1884642d0c504218682f1a3a0523f63411681b3317234868ea20746f53a99d88290944ec4b44320a395a6f17690c31a46985a4288fe83f960c49457fc46c4874a23e200c31cf71fd234fe47f1fc0c338dc141230646fd750fe198928904cc3f90f1b2105)
(br 97
(k 7 11 0x840ff3a9b7508e1914243fb48fe2a17b8c2d23f8ffc62aea0a9a4cc1400422822cc067405e3b500e450b718980710829a5fc00c459e423e32004643e20899fc1916a8226368f9fc446908cd20f9ef58463d04da4241e8084cfe1f1975104db653f9985a87f405ac014501c07710d20480daa08981a697f1585)
(k 8 11 0x2661656902288dab2a08611117c852473f308a190734886147c208c8b541150559415184a48e05514c30a1081d4e0689b11076b191fb30feea110ca2389f3b48b51304d0a309488a12ca7f411d609750daca8ea20e4a6ea03dad85284a43f31921111451c7e7421514c2ca064fcdfc4e8fcdfc73a747e6fe428210a2e267f0053f361274133f37f411ae2605e4dff9da434f382e021f91a5fc211a4246985655133)))))))
(br 119
(br 133
(k 8 11 0x13278128ec71d10c07c317dc84cc11c7c1ced21eb10c63c718c770983998421983d686184878215518c4246108c998c3108ee38dc48072118d7c1691c1c07c30903e8e2396a1ae88a09e148a1a229883a93075126609c061201e191401b0d1e147c1c14bb48b073b5dc850a49dac7c768b624cc84440d22c1ced0a62c842176842ed09aa9981b8d03abee1a76927160e03e4c5683f690bb91a071c60f861180fd412881fa4e1a0d83f246621f8dfa0ac7e95c2c1e1424038f91a0745916623a1991c932d514305)
(br 139
(br 152
(k 7 10 0x39a385e63e288528eca03cc654f0883c9e7410a9ebe8e920981a170990a0ebe03c1771d1828260e120480d7317984c14bec740906e7f62e0dc5c050902e123fe5ea0486e2e1485c123ff4e05e253a0f94b288e790488d210a51c1423388375e2ee61f991a06dab1b1e61e2054528e1799073e0aa9f987cbf4172fb1333)
(k 8 12 0xc30658c318e82c68058e83a230a6311c2ac29383203fe1424471f17d8e8286851650f8133a4902f87f9821feb41711e58c5130e245ccc0270cc63e8fa0d02dacbe6146cf20670c0920b8d14191163e62b0a22719163e3302d623f09051d0711c2207444854e8323a0a05f21ee36238744409d3c3cc8e4d8e82aa8f826c748c4d8e8d8297d81d111da1ee6315e462e3605c071d2514bc80bee358e24428f8dea7541471363e21ad1f33665411d053321))
(k 8 11 0x3c998038d8482329e4ccf9c5c0d9091a199094823f58384f681301fb4f20380e12bbd608ca4073884c488e221e10a262345c1707091b0122a04a248de4292157c66235140a93916060e12223a0283405690d2666d0d2265a014841799133666bb2de7170211b1dc3e71a0d0504f1a0d0bd57ad252028341392815a44c3c0d828174302e860a1a228f2c64d97d4173fb0f982c684d8d828398d82e585a2e423c84a12b1898122e11a25136329d7a73468950ca40bce87343270731ff41612346b259b05691d2fb)))
(br 125
(k 7 10 0x1c1882885110739e502431024429b8f83f2878062372e0305ed04225c060e13dbbaca1c80999ed01272261a4243c274281e13ba0123e0e10f68211382aef296809650128e0486909e76511cb45c13048438e1882ed20bfee7ad00c690829c80084a280634928438ec60040331b106286160349c065584fde027e00f2c1b0121050f2fb)
(br 113
(br 139
(br 95
(k 8 11 0x309980295827ac5f219c4a08661518ebebfb52fc0700484ccfcc7461061bf630c37e0b1a2fd8c5a80c28988e0a803266631a349307bfdd27184214702609c3109988b7e0384485ee84c28130935cc26606e34264521436c37e0b8a5f8660a19afc378120272e2c20487a7e61e824bfc0edab587814b09981b0ff17c8367161bf2741e208be6d46a94b084c6812e3a157c0776c293f373169984a309fd81b8d3f500e0b2e02c2df81fea916a74448fc983d625dd58e8501b5091369)
(br 71
(k 7 10 0x598e8bfb32700b1a42ee8f20545c53143a0eb14cc03c298a1d2b0758a66aa0eb1431bb43ced0bc6b4df8d234979849b830af91c66d23983202b0b76cc9c085cd7b1add22e28bfb51ccbfb39d1d6b01c1a049137e022fcfcc04ce8b79c9d024b43404ce8b46602d20ca14717b358cc2d00958073490b5ef1ea039a5c401155a4dc247402ce93a3f333c513)
(k 7 9 0xfed985e65fee9680941035a42f30ccfcc03df968e879821d6281a1d0f0d3ce1d06968d2c50ccfcc690f0cd7e39e2424b47e44c4e8986b475f8ccdc1b9ad04069bb487866bf315641983da44cb47fc0073709aac2af8e62247e4b26d03f2d21d0f13091664e05c126e3a22c743c3181e24d262ac88969132dbfb5)))
(k 6 11 0xa54211ca5dbba0289847394584309036d37e052fd8469130025203a38077fba00afc0a8bdaca0628a721d2d))
(br 109
(br 139
(br 87
(br 152
(k 7 9 0x370f0c812774ff0dc851bbb80a19a71ff214c25111c431aca3195c05712fc0b1a0169c610f98cd3382038bf67a4286b58cd990a42a390baa26512155c43de161c12b19278617d94f3d4154d6e386631ff3713)
(br 166
(k 6 9 0x9e29ca0f16468321a04c5472c2c9e280acc86404a709f28385815c7fd6665410d3955a0d0484f161c234cc0091aaa1c33822fb15b1a196b21)
(k 8 11 0x8a31c1f0c1921012199d084a42702c1c0181d548456140c8398a6383e18190ff5ab18130b01cde140ccd994840cb1f0c074387a190b850330a425f23618c424a090846407c701c87058d642368f10e0c85939448b6a99e160e07e88c0c9e81d54840616240cc283404e1e28bf150c86e8a0c9c48b38f5875cb863964c321cabe6710b14fcb162b0a0e1987a23290463d0122f948b0a0d76635cd808c90888630d30d0b8a18ecc93639697e858b070f4520d81c6419852153)))
(br 95
(k 8 13 0x6e875c499a898a971d6220663f197e31564eb297718a02130b322643ac5091d6297717d8d2c5091100a820734e38d2c5bf0743ed4098064c7a04cbf01931e8a88962f5856b4850558a561a444138523b1ddc23714d20b7eb20425eadea3e9d7269e2758a85f7121e34884dea0e8c2d22a08494210501c071385890140501017b40513c5330842162f58bfc534886f405e1b88c302e28841369471160e051080949f991208a0212825100b7e09c59d)
(br 71
(k 8 12 0x145f8244e14eb44b18376300ae6028de6c05131d8d014fe68b09813851d77ec64e015ac02c0b0a2612821a215ba0242afd8c028021226319368b016b4122c2ac28ac664284898e83855332c800532236a9d9319b584a191371a26e34f246008d8297d9090a2b19afc73090cc33555f824dc112ced46e8881675ac04e1812bf0513c5009591bb88334e17d8249ff7a5f8c29d0bd47f400a664cbf6ad76604b0a8e42ea88509e32fc11c284c38666b17dafc0109371369)
(k 7 11 0x13c7e4dcc52f9043a9d13084bec24d04bf0a4f076fed41d0fc81a1f90841f90db55903f23a1269e3b9f98fc869b8c6510e83a0e0fc8688e1f9c38dda44c630280ad2212fb0f2cc87639a5dc5134b147fc00b147fc3310abe6299aa80d03c2bb80f7e3f26e36869bf03eccd273236da87fc5f8d2eeb21f99b5ce4483ee64cc7e44c5fb1814128144da49b212fb2d))))
(br 143
(br 162
(k 6 10 0x23c70c807804f4958c194cc958e2e0fe6340fe5040f2b8d6301e00a2bc82e0103004bea4d9fd9363e71a460043c5e9697a1e7309d3a031a008c8022d002eebd0f571b05)
(br 152
(k 7 9 0x6315a3d71171b05286185c41ec66a8048baa8d89c78c210ca4c61e0dccc6236962589fe96cd89928330cc244c1e4defc8ec6274245adfb6936132d178d04c1e0fcc3c0987a08b6c44688c24516f1705)
(k 7 11 0xa0bf6d197343026da0f6318c8607c1e410b15aca2e1c65c07878a746e1c154439a6d0c8721db4475f814b4870f63001174508e52048ba188e270ccf4871e4dc3d8c1703e1c1845f2aa731b0b051d02e8a6312e1b8705518d2fc470ba18250fd2347305d9495c48d05c950c196391a285a076fc23cb80d0c2c09968b92e0300c8c031b870531)))
(br 137
(k 7 11 0x8c142181d0a53ba06f0a090702414210290ca735c294f2806c301c144c2b6fc1fd470104805bf037bf0710ca7745f83b0c0705138b0247584607d76f71dc0a096ff113741fbd713ea991fd3748a0582da8099826dd47ed650860702f285fee8387199288287927ab8874151980a2988dd639bb7e7284838a2e5055d18e1badee22b75bfd94cc040534b751c8be5ed2d)
(k 7 10 0x28090531086524211c22523048414124e8a4991540456141c13fc86f41590b9805174851f29210dcba006146e5d1f0710a0e63161e01c4c2104c428894e0a3e0f161541443095d2d))))
(br 99
(k 8 13 0xae2b82d9842808390a1ff09a718a63030b9863142c1ff018522848770d0248777c50559214660cc855407770c51ff850937014058d0370a43828680a3b8158955850713087b3050a41ff09a70ee6610c7fca401e9c7fc24dc02a880b8ab20281c4fb40380e2ca1c1a3811070923c13010931f071102eb2010bfda1948181cdc27070a62885c5109495a850700c43010af0985c55901c4c162c108560e144a50d1c07e83806561f98ff78a23a8a18288b07314511b0506c134583e198a5143095d)
(k 7 10 0x3a6e07e4dd7f5136d06e1d0703a6e4253accc313c51501443e1a88631b02c680ff85c281213c30c17709c382e28008c861abbbc2d989dc3055670a16318ef0a6e0e2145229c04641c730023629a705211f))))))))
(br 102
(br 119
(br 146
(br 166
(k 7 10 0x620d6f0bc4494587991617ea963e44fc6834fdcfe4bc035dc0d3f4468f89223bcfb78919f0338c9f0ff30979193f63fb0fd161f64f8529108c24ef162203aa54fdc58893e1f40e2c7c41a5e0e27c3c312e968ee03c4344c17a69897abaae0fe49f4fb613942e7e218978b983f6b238625f11fde87fca4680fd6b0d17091b)
(br 180
(k 7 12 0xdf1d06849491a2343eaa2f15645740f245cc64625c85ca397a8de3472dc86848980bc0cfcc4729691ce53f090225fe1caae3e72848f89b83826088626608c8ab81a311987f322e635ae45dc784a113f070d67f20fe4943ec4fd1ac1c7f2231a07fb8933dc8989e676b0d0917)
(k 8 12 0x3742e27e87ee2fdd1be264f8b9222fed23110ee9fa769da5e3baba4f89f06207be2613e7f24a4f918b88c28a5728665f1725124e52d395de0fb8b22c0fb091707e8b0fb2f214e52f2f5ca1725678f017090a62e3c5d846bb1f18b1165fa45cdaa978994daf6949f09b8f1f38b1d7288ba70bf16098f172503d4a37eb049f0bc78154997ee3e2cbf4170d7528aaeceb73a964e3e2e648b9b031107)))
(br 140
(br 156
(k 6 12 0x16391702475824bef46390c4bee090b1703462261f813d65236084a4310962c5c731289bc80b13116722e068c203212911)
(br 171
(k 7 11 0x18858758d059781fc8e949562e4a0880ec581a2e231e0445c2a9f8a3e341fcff8b45f6163623c3c2ae2c3d5445d5ba829ab2ea394a0f22c7445bc05cfc46ce55d075ca728a51c470dff4a222f1e05cbf4de0bcd8bee0e8b97dd592838171b3c80b1b3c8039ff2ae8787ee0798c42c53d282e4d94a13a78b1d071103)
(k 7 11 0xed0358c0d3185dda422ad8c2f1127165d8f03eac1c03ece41c790dafb8362e863180eff20b8c6260dc1c35cd8dc857dc5431b98b11767168170700ef242bef260b98c2d04c3c175f7072fb33250f2c604ae62a861b87917deadcc55264212972172786d0c4592916de0e1750c4f055b23f56428e079803f4ab320611955be2c1c91055423e07b80e4c5f733211129)))
(br 139
(br 156
(br 152
(k 6 10 0x1a06c738f1282d0ca4731944707983f56e6520bc6bbfd9bc63dcc341455b39941c9d066e69fe0dccd9c2901df4222786b28b8550fd118bc37251ac33550bc5955990b13)
(k 8 12 0x69329b070263e05a18193307f21686424780cbe0e02c6415084161eaa1a10e7cb5394133bbeaa8393643d64d98c261705c841709869ca0ece360264a0b0d07f1e4d8587ede0cd3a5fa9907e6edeaa0e13a52866c8547c193321ab04c2e0b85fa990b0d00c52198b908129ff8d71549aaaf8153ffab135266ff22d364d17ed329b933ff8f02a939901612de060e220a5ac8f2f08e52860e6662e08dac5e52420947d455030a45fe258f02c428bab0703f47739c78168f4d1dc2ff50b99f8361713a39675901517c7ea84aee6774f550d05))
(br 152
(k 8 10 0x338120d7319c25074343eca38d0d56e60a0dc247303e6fa161ccbd04420a1e0b83603b7894240b108c83fca7e87b89fa418f024bc42361051104c0bb284c431bc5c175590b994801f0439b3d78bb784867178f8829410b8ab0b2ad04bc14b085e2463cd590b98280e4305fb562a0e65f62ff43372943a0e879a48731495616f2318d909299886068a4432310cbc421b9c6909da02df50c0b192345ea122aa3c1652360ceac591ff5de9e861089fe14b297f8bf4330f31b2547)
(br 162
(k 8 13 0xe63611022e69e088359c21bcaac1f488d82e0388aac08dcc5c6b9b1b10d56578b86e0ef2664a07c6c2ad0c151b733300e239311290a707111360f560ab2943731b190070dd08a48b4d97f8f8525083922462c8d8032300c1c591b9fb0aa3e2fb07644bfc440ab4fa11f1363e67336b178339b1e59e440bb3a6cbec94650d0951a14a34bc2f2f1064910be47c07b97cb94cd545f63603f9a51d4fbc9ca190cc5c6d1a2f1237305)
(k 8 12 0x36e65586836ab2340e664a27c7e36324f8309187e364b1a35a4458a7bb868286e2346c0705c6cf20ed592ba8161705ee6522689fe672305e341bbc82f560e4a660fd3e39a6c2c6c640b9281af2ab0199fb919c3a7e0d0e62a570643de346d1c1b1782ff077d27c7e22c7c4bc9f1b1f0bd76864ef1a361997b991a0bed3c60a7d78d293e17dba80e8d4fa78f880f6205e340e664a0fd94ee0bc47c41f9a79781e21f11b730d0543))))
(br 133
(br 156
(k 8 12 0x349080cc60359c3486968b833d5ab83847888ef560e0fc1f2f2901c52ee0b16036ce348d3ce6773330111f570703f97345c88731b2c41e1a5e0a6206e441a02eac22521540c031107e0fd2ab7d580d3fb0163e0d550ef4a231e0e07862149dc1cbfc239183623d103f4ab56188fc0c7c48f730521eb10d0509033998fec2c3fc0706aa8058fb3b987325062e6550bab05ee62a91c4d2a99868285e0aa2f33730b02d3323b992b481f8b07f9cda0c4e55207671113)
(br 152
(k 7 10 0xe6ed02818978287922769481444097b4aa3e1282612f69ac2f9551b5f06c4b228e03cc41547cb44c6516832929f83ee07178dfe36160c46c847fb654630385c0500ace1e05e4a5e20bcbc415ccc42539c050bf52a4acee61285c2f052d1306f4e4484a1f2965037251f1303f25a1f042375e0296237253173ed33)
(k 7 11 0x1c7d22157da466606fb42e0701c2e1cc8fb6b41b0b81d565473038c9561b06fb4ab8b0bd74a4235cc8d2212956e65e046525e0383e46ef162d444910fddc94312448d2faf73036aa0bcfc1b55d94994e3b97f8ab1b178b9918ff68731b22c731b9103e7ebb4997ae828216c9569a4a19154ab0ce5a37232a199dc8b910563)))
(br 160
(k 7 10 0x1e4e6558f97447290ba73e70aa3ece04cae3e10ae87ca8731b190148f8ab8f91a295d27c30c69084236e60a099566e04ccc04c3ccd7e4b40753e0a5a348d26e5d0fb106f2a3309f1f956727cb43706e9eed202cf86747071087ab89f294d8cb35a7e349f290508ed28d137325)
(k 8 11 0x11230d8b119070fe48201a7e84fb9bc84a2e46238b1771d070e6d61ddac9903ff472c3dc2d196ee1e3f6171b050240463403a392848980e52234252a4711e52c684888b8460d1cca40ba7e904c22085eacbc39bc82e1a421848c8f070fa164123d59282b48320907995bd1e474792ea38090b254dc3c9ff81f6aa8f564a034241620f56124a2e2549ff7a1692a125885abfebd0f2f30b411da4779c9f4ff27d1a3a91c2c9f257f373290349fa70588eab0120e1617999e9c07bd27dcc9414852fa162d4f85cbc399f81a2e9f1b0543))))))
(br 127
(br 146
(br 172
(k 6 10 0xb4191f8ca81892da9346bad6452a2676891250119391225a83d7c9400d084cbea412c692a4a808981547c6c4a0232926d8021a03ec5e85011f51)
(br 180
(k 7 11 0xb41f0893fc83eefc3c0b816fd225a7e32a0fc6478c155d801050bc6934011919ee8e338b6f4951700899c85d130b80a170980a1709b6826068bb3ab82ea14697a17137302e7f20c948308f8283e915f8c85c7cc0c2aba20a9102e7f2d1bf670149)
(k 8 12 0x3b4492f10ba7f6174497f1bf2f14fd004ee37c5e2825e3ee24413bf17047915f8be0c23da460a51e47c9f88fb80c0f13ea7e8a96f0937e71bba0828df81a7e97883a5f80852c69fb9fc849234fde943917886bc7d8af1e6c27f202825e14316732c4a2c1130e4a224946fc139104c7c05bc5384c04ee28dfa440c07b87d984921fba8979182824d542e02245bc872faa8db7b3987bbc83f7010077cdfa91e5249401031385)))
(br 136
(br 156
(k 8 12 0x7d0bf64a0d4f0f80d630b92602ce922ec0fb8343a98780f98e9954c0a62cbee24d8c950167496115fa5da7b8c605039fa987d08955318c950118c15013fd01407ae36aed84e48320a24be2c60c3e8907997cff40ab397d120f361491303d898d81dbc0340524098361c86a61624814afb84d260c220b5c1835f7079b54c0c64791846c0e3084f1b430b0f34a459cc5c04c7c7d4860211883d11b0f7051b4ca04cb4653c954060c0d6b83f63f7d530351)
(br 164
(br 186
(k 6 8 0xe402b9805240f349a98312555ce4051bf40431056955c1b029d64f01a1496122468bea243f0f3530f0c31224fac75ddb39c895d10aa734fef534d)
(k 8 13 0xe69f3164fe413d447c4a45d1343272508652452b4534324bd0a98e64b85c2eab9cc3dc5f101d103dc2e07899e23e20252a20a0686773069bd67ccdb1da01bf32f93c7c8f9238692a23af99dabe7713f449614f733f903f358f8ed8bee28ab868ed2840524a23e24a5453630080107bdf982b9e8c684d39142c292079a29aa71e4a883193916b1a610b20a32926b8ce6d1900b0fb6fd4780fbd72e5f7443d4c148146d3280f58792a80c19de7d535103))
(br 166
(br 112
(k 6 9 0x4d2f100f0fb2309b2f11f88083b785507118191f203c54cea9fa3fd8daaa4d2b0aa020e3e8fa3e273232f05c7587b85c031f880948ed39d282ef59687b85c16b7c81ee2f15f101d11b)
(br 113
(k 7 10 0x2303846551b0825e1b0bc37af1a27e89fb6ad7130a5ed1f10365e2037d0b5b35f7338681b011f191cc3e0b98dfdc5f776a2c8d731f43e5ff012f72087f5eb09fa390105526c6ce5fa13dcc1ff593c2a4a1fa561)
(k 8 11 0x3388b289a174bdd84b41e134b4338b4670f411662f32d2841f3a51f4d952b1261fa0ad28611b06ebd344d308c25e184fe46e341501fa5ffd60d8b98c4c1b190e71a338986439f387cc5a9b2a09864369590536ece41789780c3f11a29a5e20bc53494060bec3c9a5e562c43f74a2543c0339011b25e23f10640c741c3f12345e26b9f89fc83997baa83f54252059836739135944d2d05e2020f70fd11b53)))
(k 7 12 0xf27f28f490c31a1f741009809e5243ec8c0a6bbdf1e2543ecfc41c49185040fb2300fbd11f51f8a3c1c940b50149832e9dea60e0668803439489a0f38f06739328b54c1946a4e887f87206fd1551934635243ec8d1c84fa10e76627c4c3a4b08d86112e7e20f7d11b0c226e88dc78534d01b66c24a14c47d98a6aa0e1bd71e584530f032b))))
(br 134
(k 6 12 0x1788c8a2290397717d8d8c86117c8d846298d97dcab189218c2e92ae2987852320064552a023eaa2f491ac5ea62b1385)
(br 143
(k 8 12 0x2e14e220fc4754c360fa84a7e202320e14c008a637a32e1e0953f91b17b0c681f88e8386c64a20a2885e878beeeaa639190ce4a1739c1f0f29952a426836738d0ca7836194765c3d4c06c7c672501005b6008f8024a1e73952882a18a65106f3006955d34db0ac7c61258d4f0612553288782187a98bee4f39191a28f673c8a20a28b8e0d1c250f87973e703e5f2057a2617d04c6fb6308fa98787b184955ce639b28017b04c3f101250f06e1357398c157011f679563)
(br 139
(k 8 12 0x1b1448d1c2b0048c00c88d89b1d0719244512b128a606894511f390ad24658c06e0c1b295103bdabaa981a1f23825014f39001b527d98595300b3a48ca18468d1229ec20f03ed62b06e44647706e44d7134c29e0fc743cad8c4f049731bf58473b54f8d0252bb79a953d343919d24640e65ee39d28ea987a1828398353d241e29802a7a4b08a61f42049155f7b01552536b124a65e125522a0f551301a11299c8014349191b4ea654494c1f06c060b43835185)
(k 7 10 0xc20f05129430be50617c9230652256347023d78d075841e3087c368b53c530f7748b1892512382680d48c29222d24ca2d514f1443d0c1449078250d018a64905125ae0f29a100d43055185))))))
(br 121
(br 143
(br 91
(k 7 9 0x4a166209725073700107250b4303e3f50484a689a5f4391f010b051740346c384a73c6803f380f2e4a026e1f4fcc37db07d017b0077d0125670f9fb18312e9fa87f212eba37a2020fd2e1f88c808380133bd8b20d81c05740140576347d0f8943d5da16321)
(k 8 13 0x1ce07e6e604202236a3e606e0209015cd3fc00dad9f39c8b51f32d45482b9f38d243091d0c402c6f381db51f9810b09f9ad6a401ebcfcc54aead6379c042995ebac63091da4f44684da4259421a381363108058d0984a7a802d9a9a1c01ee0b1a1901211f30b3616bc68e606ee69feb301190651f9c7c00b1814084041c00ebaca038f80b1d09b61101400b097cc9405111cec6055d650be64a048d22fb602888e83d63028212b011f8d0011b46828a5cb0483a2f8f80838c8730940425650e807471f631367))
(br 99
(br 133
(k 5 8 0x1301086241332828053f107e4dc26129f5943fda01d8c42695d)
(br 146
(k 7 9 0x142604e1415be82808a500a680125130711a028903f1f0105ed00e4a01c941f109a024a37d63e89a0997a8fc7c268db9828308fc456377e30a851a015cc4a265f12620acbc04e2cbc14050980a2bcf44c1337011b5d)
(k 8 14 0x99f69080dae898020f323f6b4806fb4bab2f676975558c09826c643010029a03ea4a02260a0d84d2501002cec60798ca1f010534f689a09c280b9f9916024a134961624128461f513b5015c0497ac7d4573f6107e43c0799287c3f115c483e2ecca8b0125eb4d050bc1639c781301005e887ff1e02c2924ad262038ff40180814035083626c669610c6694105ee027e21e06d8c17ba236620a0c405458092a1825af5e8552537b18bd09af884a6f8b01074d5dbf)))
(br 95
(k 7 11 0x24a7d01c4303d7a68c200af9803a16fc05f442df88898bfca2a494a95f0cee6319280b52c2089f8823494041c0a9f207c84476907d8e1c690bebf64a2f8bdf421110ff2f680df684fd2513693185e008da7c8430110c4d0983c5a1efc214997c691fe55d)
(k 7 11 0x2bc2695ca729b84c42218050dc1d3e4ac03da96412a5c1cdc11214b533839289df808e5370142402cbb95cc02b98a6fa114f2ac730556ed8db089f890ea76a6207aa61f0c4824586664ac841b4f900ec6690312f70a809b8098290c04af09a0a020d101552563078bbf0ab250db498c633f1875d0f))))
(br 125
(br 143
(k 6 10 0x25945e8c00dbf2396ac8545ecc1a402c77e050877e1884c210105532fc471082a88780f250480e4311c1f010bb4869009b85d8efc11c4cb4095a8b4211f0f0539)
(br 99
(k 7 11 0x15a7c9ba5a93f54c612685f03dd2b014064692d4df86131377b4578574692f5dfd4f3875df9889f20211d740c4bfeffacdd4fedb30261f405250131bf1da631d662037ea61e026a40527c8215d472be507c05130dd1501ed00ff5de91ceb0a8b81f602be83f2152513d4178b7667ac7c06fcc447036029f2318029a00ebe201d880ee812b113bf5d39)
(k 7 10 0x13e40500dfa880531df93e44c04e149f3d6004153c0709e539214429887f9400838153e4430024a0e8500431053928801318390c138553bf0f13e426e50256637577ac4f901c010301e024b7f520146c3484ed84f902a78257544eb031dbebbf174dd15472cc2ec6b77ac05e54f2bed65)))
(br 113
(br 139
(br 71
(br 175
(k 7 10 0x17140347809ce1d214dfa4287d80bd8191b017f80b7dfb1869af11ebe6020a014461901857300b1a0703cc61a56910a6e3a18417141bb182fd57aa9ee14076ec78c63dc2e680928bf6301fb7e0a0d2beaa2f97afc0509850d)
(k 8 12 0x3727f81ae60fc024a1b86d984a06ac8590d0cc35dfda92d98bf5a92de817fafd8b25a2fd80801bfb52511c35941e42ff2c8ddfb188400b5ccc1b470be6377e862fc125fe06805ac0fd0d7cd6415ce3443038a4670a48c1b19c0554039098e9c940a46c1b19c04950c0f90945286428e034022e0b8383f9011cc4b1ec623c9406805547e36877e148364206e2f1e1a03447a1b99b8dea2fc5c171eca030bba15e011b730e69fe13fc36cc0f167590141e606b78730d0f101a2973016b19))
(br 95
(k 8 13 0x2943c4674718b7a17314052180948034a9e2350c178518414cc49df866b5130140a5831bd77e336111c44b1893014303df92667ba5f926675a89867eb278d1a533611137e3323eeaf992868ac824528e1a02842a884ba82e76f593c1fd7acac5143290d2a2dd094705c472923430b48fc826ce530927893dd12612a26e8c56f61250248d09f3875efaefc04dcc7e42e146bf9c2973b140528426d383d60c24a056f3186fc74cf6c0280b7fae214241d33130063fd27df9068e33dd7d)
(br 79
(br 186
(k 6 9 0x1d459bf001ebbf13043c127da89fd733059c26be632098129301645d42fd8080b829e59889086037f8262e8b399b08092798209a2c07aefc4fd10efd1c8930464679333dd)
(k 8 11 0x17e215d6d4093f3130334e048644c02603d77e4719acb391685048a25fa17769c4334a140b823381e8cb3a2e9c02e089bded88500eff740380f0464306fc6909025fcc4d665fe458320f4669cb2ce0e80b8201564590901137b7d10c190517e1e84c65ec53b490c51850975064217645f33a128e048095f3014f0374e33b6c7e40985da46db082e080902d380912448797f3bfdb1d3373))
(k 7 10 0xdb129165a278a8433dd67067ce075ec2fd07892b683ac506b386e5f8e725332d2fc3209074184dc7494cd9c7e44c0657cd9c0ca18a21d09751fcc19b31462c251322c02c5ac8c60175899683218e35ba6e214c7ba318163400e08cac872eb1367bfb5))))
(k 6 8 0x2963bfdd098938b0664a6ed9809dd004264a3751d77afb59419b0866a202a637e3a30944bfdd392d))
(br 109
(br 139
(br 87
(k 7 10 0x6127828c77e3949e0a31824520982a386e0398f74473189df9f98459fe80ac2ea5f210c630297aa3861691850c2c636e9b9ca61148d60a4daccd63242661082421190437d6885916430a1ba1c8b8311686a669bf51)
(k 8 12 0xbf577296885e5670780f198659c0512834b417a8dd16ce0481405264bfdf4057312834b5fd44c7380ae611e4494e77d2d2fb136fa2f9b38517d33813eb2dbf0faa21e0678c46d409809a459098282602b9861bf198dd2f947255f30c20a1f99ba3e202d8df8c6436ea38b30dd859ccc3ec01b18328609b4be805099090115436144c01405f46910888ce730022f5670860ae6d6130d19e317e852143df5c7ff57b16f442b98ce4a0fb04df42104c1c13851101a915))
(br 143
(k 8 14 0x6446d40405731f32fc094dcba9e01444676aae1b80511b52cd740400b1816469082b9f382e1301c2e860b82848e70eba9ba8e0a9443987d9f4ced400aea6c6323415cd3db418cdc427e6105dc31a089aced4014127e65f816d5f4215d510ba4a6905db329431bc4ac60951c160b561e5f844cccd86999130518c3117f22510fb0573073a9634bf1305912523d512537d17a470506e52c6ba5a31814108c8612105750d26e004142efc0534a38d2430264a870264a8ec60582d58438d8846487090240074484143c0910ca42105331a48605bf511f)
(k 7 10 0x1da29dd098422e8265fae9f9843a96721423051f8b0f0bb1a29414c69a2e8bac6eddd7182ecc878cd44b4215d49e0a1740b272202a16ac6702e8295824871fab8b0f2941984afff32262444c7c02d287e2c475d2de5)))
(k 8 13 0x34a1c7d4469a90a718cf4959c3ebfa84a2a5cc4a3f2ce263144cb34f00902e295782a642d4b3d2869171094594871086947910098d8cb498c6885c2885447d7dc47048650d0137d0f99a88094f1f4cea61447718071f614cea4141441d3e40701e0d1e0380c281252ac856ca131d64727a88f82c5806dcc3ed20912998916947029a7651040ed20a01ea48300e060f9782a8a7cf6854a783c142b7180e6991475d2d)))))))
(br 108
(br 127
(br 136
(br 166
(br 186
(k 8 13 0x1f70073ff03dc02be28f4fb001bb2dada10fc50e21c06b636648f4382f15f117fa824e9fb87e8ae3efb243c6b091e8d11e8d892321c6f5893e8fa89531f74523cce611ce6c77b64d6740f944bbc0ba287fe5e20f77d2f12e5e203dc3ff2f17d2f7fd0a52d1c8081798968b82958d99ab7d81b1788085a2e1fba358c3667475c7e9becb6ec2d95a51d74a179d98e4d99d35ad4d162af2543de945f99788e93a1d1847e87490bec7f2a4a8e63aa602235cc8db36323dc449788ea74892254c4d7db3350f)
(br 174
(k 7 14 0xbc3ff4781a1fa82768044781a1fa822f61046ef6c8f89de3287f9781c2f4786a1fa2341d7a10414fb6fb0d76c9226248826a368d4535f71d190bc4460ee23d7074ca1ddfec45f554bd144387880e4100f1e55efd701c8203906843503d984963aaf7be81f12306213a10fd28426abb21e25cbc4872f21c41d73eb65c21fa1f47c42f107cbd919c27d5551)
(br 210
(k 8 12 0x2d0e85e21e0d81ff1a769788ed8d01d1b426b948f8ed80e2a8d8073ff2f10025e2631f10bc461438bc46cbfdf42f0a21fa124bdcbca48f0735c9b1a0bc4c0ff8d0ab1e20ff1b3b4025e2f611e020e005360e5e256c680fd0707ede23f11f70fc50f1a365fe004bc41f8978bc4a4d78d21c6c7c47c0fd1780be5058487510fd1441f74d2f2909a6a2c4d417eb7c97c56202625e20a5426bf687e8c2872f14c3a269a97882f11fb249fc82fd721fb49a3ef1ae61683c1fbd701e1fa8d632ec720643d24b19d01105c24d03c8f520b3eb91ea3997ba980273491d0c431399f893620055566733f7350d)
(br 192
(br 78
(k 6 9 0x1e2d0475a2e8fb83d34870ce9a5e231cb4cec2ae21c3f43f002365e2aa3087e1ee0ec387fb8b2f13ffa103e44c07dcaa3fa13c7ddccee1a1345)
(k 8 13 0xe67f28a878d1eca109ae86ba086f18da57fb114267f6e71e0270fc20271e82e1d73854c870aa8f891551e87d704f84bdcd728784bf404e3f5ca109f0a0c78a7d91a4909a1ee5fa43d2813e11fba1d3ec2347ec922c5cc7dc3ff468268d1f7af52f735c2e352fd384ad0fba6d2cf987c82687c91a5e2269f89861fedde3516242687c855a1469f89428d870351a8bae15d44870ffc3e4df58f1a11dd17847c40f71147c42fb5d8bbbe6ffa03c3e273db2e91ae1df19f31863ff012345cc3469aa094a0f70e41e0217870f1))
(k 6 11 0x9c387ea3c29099186ca257c50e43af9a7d83ee4f9c687c8531f7439a2878d0a28d732757422be21e22681f20f13f51b21e34625443f1d71b25f30f4d9d428f88510f71b23ee518703ef5a9b2f17d1b)))))
(br 158
(k 8 11 0xd0359c041953070dc8f0d8504c1623ee022630a1c8955792f1002ad89299e6344c86477aa8780863b387bc826195d0654c1f5411404010e73a2dad89298b85d29879441c334877db921c7c48b03df555c51af25e0983438be81e3e07868d5ad115242f102772ef550f6701045670f0c61e6e6d85efabee07edf40f0d01790bdc0387e3aec2fb8e80e1e32a60a25a3f609ed8da2896d68352f10ae5e201bd3b8aa2f1130f5d03)
(br 154
(k 8 13 0x3fa630e5e28d0857d5546818fa5f05c622f111c38209ff9deaab2385048c0c258d11a62128bc7b38232b555f44baa81ff98cb9788313ff05d54957c4dd682e9bd50635a4b1b122f8471a1048c0c07cb5e346b919f40cd4444391a342aa1c8e147d05d7d0e4a13fcfdc178aabe8c61a3859ca28d23037901b1a2366c3f63224cf1f785250abde172aafac6157bf540c0fb988733f1717a73310ba6e347d46936aa065e01bb4005cc4f3bd2f1f4266ecb4191d0643e265cc43e97a3497899b2f153)
(k 8 12 0x380e3603cb86e1b531346730aa89aa64a07c83c43e201eb4948f07e292360386c3e65e348d0c8ce2373d4c3c8d17c88f6ff679701ea603d74a61fa2e94cf27fe17c94db26c8f880171b90021e0eaafa6b802c2009b28d530f0d03013491b01d32610a60e1f1e14e641e5261d840f701c92be870fd0ea61e4a00e01c3e2aa5f2fa360f881b1e0aa1e9202ce00bc804cfdc3f65de07e832aa0ea6055713f7ef03c0fdd74103f40c87e832aafa0d07110385))))
(br 134
(br 156
(k 7 11 0x640303de4a42e1e48c792545036018977c744c6bd98e417b9ae83420cfae8226451d0d96bc7a8e878282e088988a1305bb0023a094046452ce97c6737c0401cf1d610ce0233bc93a3e8e82a285213017c878b98fe87c17c80be8287a486b8284c25456504c8a5a1480bae17898523224d9e4a8a3a00c1f705d907fb8f5052f0a40bde4523a0105210f53)
(br 166
(br 192
(k 7 11 0x5a6b88ad7931d0078b8d6cc875d6a4e953439d7bb2641d6101fe0feb88eebe383eb84b5441fbd7234168fdabd285c01be83c40b97885f777398680f846508ebb88a147a91a45af7116954c753c07e2bbae33badf5241fb07b804d71d530f)
(k 8 12 0x7dc4763a08e19d05eb536422382120ab8783a324d03c8ea2061c2a24da50e83b8e528041fdec8e8794249904fec9a8f2e1789af3a0e85c4d472515d42131ed440c8c8d275ffc1f1208d9498d3fb00fd93f73647c43ee1ceee36b43f131ca2f20fb898732fba78308ea77649d41c70d9707dc2dbb07c43efb2239ec4cf0b65af8e822ba74baa206e2078934528ea98736d0ca2da536db6ec0ff7a4a393237da683aa63683f25aa227ea4a783ee211841dd741c70671dd90ce3aa64ea8852005f4be4735f307f603015d490f1b))
(k 6 9 0x1b190032e8b178879712f0f252131bc7052611e43f1c2fb9788c9084d889788f22983fc06b3a0802425e200842f21123c745)))
(br 139
(br 166
(br 113
(k 6 8 0x26ca098e88a3e20780f677b25c1b850197fbe81d4513d8432338b23fa1e4a04d941ec10fe9ae610c8b21ece1a13a654f6103fa5f24f05f253615f30f73)
(br 109
(k 6 8 0x1bee1a7d9304d8d03514329e0c9351e447110a3ee26191263a08c5e23b12119c75d14ad4dc7)
(k 8 13 0x1220bcc3f1c23e3b289e531341f6debe38c74f3f989ec22854a9e9a0f2db302ae60d0544a0a8691c17a288c8ce80601a3824d64bd1444228f886c4a01d14c242309340d3c47a28339e49a383f608434fb26db4fe311425018c88a191103f32f4280c1f89780ebd63d4133997b8ae5939d287a980181e15149a0f0649a4b80c3c2f101d7ac7a893ef2147dc0e0365c4b125084cbcbdc031fb8ae0e018fb9ae5ee23089f6be603f51e21b2e03ee0fd670d0881a0867190b43c9a1788ae0e03451f1c71d)))
(br 156
(k 7 10 0x1cc0e1a8b1e01d5586125f41a0604c490d5561c481d7d0030d1dc70c2fa92ce0219544c30290f10f7d490be8f550180f878e361157c0e83818882db314a068aafac61e924784c279f5806b28a1904c8f070f1d53)
(k 8 11 0xdc69aa7d06818948d0be4a44a8600d451a42288a70d1c618cf1a020a8d88d01e301c061119c3d4c17c88d9167010829e36113901e2365306c01ac6b21ea612834059d24640f01f624a2683c0c2abe94c5529928ce8b01c3e2fa3c94c340d8c2325c1c230941d7c034ca4b66137424a3aa614e5c01d558c3446068a03af2e2054b23a491301c07d525c0d14322987d1f11b0ce921d790fc3c7)))
(br 143
(br 166
(br 162
(k 6 10 0x116bb44114a97898634a209eaaee0029eee5e246978ee7323450d43515c1b01671d1906b1231e752a338b475bcc3b8387e237de0b4752a3e63182d7735b30f)
(k 8 11 0x11e522f112ae71a0f885e27e8d1b01fb079f805ec3e2060bc42f130e78c98029f6469843252ac536b400d987928ef031c457388640c26866cc969c469fd88d4f2f7309e2787ab8651a365d86a2dc71b4659896a78e72a339946a6b9626b661f2e860380775f1c35c406c487cc0db32f11344d29a75ffc0f12691261533fb2251e03a9cb91a23178d692865bb87e02aa00107550fbbb97887d550069dc4189f84cb1772303074a6569a80d00d382db177035cd3c739504c1f770f2f45))
(k 8 11 0x6383b2a6385314ef43e54094754c641c398084a037903e206360771d2aa6524684a00836060fc4754c641c841d14c3c0188d258f673ca38328b41eaafa12a983e250d4992d07be81e383e1af2230beb38e8fa13fc0c077d670064f34ff17226faa61f2ac64b843972b4957c0d0359c63790424622060eab403cd6cc3a4aa602e731d6714db41ad9de43cb18987ca88d29c0c4403eb84abe1ac6808670f0c61f2a018375287c4bc45707671d531945))
(br 156
(k 7 9 0x73551180f7d8f7903d8fa955f4040c2886b730f790898f5f06ce3868631d7e48606520180180d0cc800968198ea1d102202be1e510718e35790342379126f2aafa0aa020e1ff867c755795f0f24a31c041d4c231b816debcac8a70d08c53557d15446a711010345)
(k 7 11 0x8d03679290a4845d0be41f31a3c9740d8c0d8365f253868e01e0e4a2925c557d2983387aa8610f5325055a10021bb372004d1550f0715ace8206c6168290329b0807550a40c63530f2108607044711190e24957c2b4d4591d2f10372d2507530557929cb8b2550d1e42111230345c7))))))
(br 115
(br 137
(br 87
(k 7 11 0x5a8609e1821053213f32f0848a06522201a6cc3110a60d1c8f018532507a7e8b036314c84033545a215345c73b48d01806a6c609a6c3fed18a280909c7e1df88a0c4aafa23c8a5aa6c35f1046523100c038a43d4cf48403022158f7283c1c01d4dac53a7298b85)
(k 8 13 0x3eb0dfd4ed7303c24048e8aa8d61c18fe8149090abf633d2fc01c194f683a138206725c7006530fbf6300386d543c240f41dfe18988617c94062100d171c1207d0f4945bf00c5314c944783fd66fa250881838be12a980d1614c4db219b78622f0c3f300e2dda4209110def5a0318c1b4311aad0188a0c8403c32900786128e357b40318a2801c1be806a6c60a82707877e05fe2a1a10948290308f2a97f8083c5816a6839880329098565))
(br 112
(k 8 12 0x17dce9084d052fbc2809428182d108297d8784ba1852431ac305f33a02ff1ff1f298320c8685e5033845a00c18425f60a8e174bcd58d0e11f0713e65a70a48e15d8b2097828d50fb1e40bb60e10f9478308fc20a3e0a5c4490a62cbd740d3e41365e28aaa03e5163479304ca3e8f80227061b306820527e01834f95d0305e3e87c0e0cf2002e22f13f2ec8b16c197aee183105ffb65f65db31c23fa384bc067e822240f9b34d0023f386c47f40fbe85e03e129832d07f45c178cb8e11f2e97c5809098c76c1a0b40426317d35c1fde11f4905bf)
(br 97
(br 143
(k 7 14 0x17e050145fa2814c4018c9141cfccce17e5fe294a8731f9193f3031951f90aed99c22c683208a283ead98089f98320c9fb38182286784fccceb1054131c22eddf80301fa067e60f9cee09485fd2f0185fd2f01ed99e545c451171c18a2df97e5882879686119db6ab2a0543195450fd4b12d338782822008bfc0383404fd445733f30060d451ac0f0107671921)
(br 139
(k 7 10 0x638fe98e12191f9049db096531c2d2cc5a212ffeb04817b9fd9884647c2101e9c214047d94428bdce28a0821b0a3fa428f88a468828a9e22286fd7120808cb3b582283e3802451148b0107851315)
(br 136
(k 7 10 0x8a1a8d11bb6235c48209676b0321a0086d4e0e0140e6ba263524240283c1e2c7c0914c020eca1154c14cbd16343f7006c429a29f88add170300d2e0c936bd44d1f88aa12f4280cbdc17ce25141e1f9a148d2f01eb9169a3e207e45f2c22d1425e031f4e1d7973f3092c20f67410531)
(k 7 10 0x7d0040c0186af86223514243110c2878005c44c0c42098538531451100626210f205c7c54d14c6541701424114945c4c45a683fa676b07d013f3650b42283d2425163e2683c07d89680fb16bd91a79254903d2a2d8b130701f12683af8173fd8d03c2e07002fa8a0638c06362089a0f7b2f05314f9))))
(br 92
(br 167
(k 7 14 0x3e24d074f904f989250bc44f9251f1450be9f2044bc4a8a1290c6811450021e47b08228b7e25cfa8b0f4f92fcbfb30e222721c44657740c4aa29c2a51683ea69841e5a07e7c2613f1f95003e100cfc75ce10953dd86cc3083cb43e721c25e03d70fb4a2d1f8879b21963b0a4df81f97a285e030f00d353e40fcd98736f775879d6150c83d9c391f881597e103f21e15611fe505)
(br 177
(k 7 11 0x11445429ff8d7115f97ec61290c683208c051f0a1097d81385dd07a3e2c47e437d83e0c544c5f607b63babb7e0600a3c0f5841f062a008f832bb8601fa42ba0544c3f5dbf08357064ae3f23e20c72262a1fb1d957dc338320f3f3b30643feb9d2fb05)
(br 162
(k 6 10 0xc81f838c97d80185dd0670c089482e978a3844644511f649634650151fb609788fa2c1f83f4bc574473943222bee3091403808c82ba5d620fd1fd010f2fb05)
(br 87
(k 6 11 0x59a0f1c2217cdae2e87e189a00f875c16fc05228be04c030611028ca788be054d2cc221e9f23848a8505e5)
(k 8 14 0x9f21e0627cc68bb860bee0dae0269f3069a09f3069ae5670cfae02f28fce098253d28becba2e8fa252e93a0311a57f7187aa01814941282b0c44bf5d1f93f08e1f65fae8e122829af866b81889ca5f93e40a61ea80605250fb20df42fb35e9444bf5d670baa54d07b94b41100c8a5f626842d29ca775c3911a03d93ec187df80f29d3694ca5889a7c8fe809ca1353e5ca26b9706944507b280600c0a1f6f65fea89f22f12509f206c300cf62505111307e45052fb3f3)))))
(br 87
(br 162
(k 6 10 0x458511c536b888c83200d16147fb50a14a77408a220f26652b50a3b46d55f51a35c44311b0a4232ac280832295d0300fcce4475e4c30ebb283706418d70311e105e5)
(br 172
(k 8 12 0x18e0528a26e3866ccfc5a215362c8d0fa1e0601c28a1d70046450809743f0c12e03312ed99f95a0f0bc4e2cd70bc47e21e920b7e255242f8b01b13471aa8ebe60bf2e8e7fa32168150909a4a285e6151f8872b3930266b1f93382f95f0263c413550c6cc05243c0d97c51daa20d67da313f022060182c5a6a7c83f333a15f42d23c682ed991f545d31914314f93f07785112e89f208a0e14062c0c85036be28e1f4bce159cb88e0db5ecc0cfcbb0017b034f90ee0103858b05e5)
(k 6 12 0x14033ea291c058b053494513405e9a5b2ab33f4584530968c27e217c87a482df83f452fd1607ba4682617f681826df978e53f1b054f9)))
(k 8 13 0x1107b041ef297de944a86106e754f1ce105e55d03d2a14c1c64450c81fd0103f4343c14bec451081f0a1ca3e28a01c94369f2be42821a1496cd345a4282fcfc96cc928a729087a982111115c4451092afce34f98d1b4e5b30db956d1b63e675b38db27cc7f97e1f317bbfa8bec7f4db15b34d0845d19c97db309f886cc33dfa48789f23f983cc207fcbdc399f98a9d66707ff6eec2f7b34dbf2d0531))))))
(br 139
(br 113
(br 95
(k 7 11 0x1f4851f41484c7028691a3e81a1c468aa1dd636055268ef21f4e41ece53c51f4114bfc122a29878685fb0d054665300e668aface0bf616eafd9fc94c359991a029784a2ed8e81080d1d0a1a75926f283db51)
(br 79
(k 7 11 0x3285165820a5f83c3d8290a084f1919d822281473191280999da4fd47910b4ab3f32af04093f0bfd50fb2157ee63fb8fcdf405440951433a28ce78028e037452f3db0d75fb182bf60253891ec6e2fda7e564029081e9d159ccc33acc05738d0641efc094840fc954c1cdc07130f1d)
(br 71
(k 7 9 0x232850283235e75068e00b4e73098099c88739d0640103515c59c47a8fa0d7167590072d0f2ccbfa75ea29b803879691e2f71ba28f617b84a745a0687fafee711bb380898e8fea1fd084294373048731ff5989e2115f43d9d64c3468862142ee843013ca29b8c7276fd8cd5c313c5)
(k 8 11 0x67660058409284cd14759ceb0137e3a5a1cd441a19cfa5a33a28e8782ac3ecfaa21ec100e1e19c3cb474670253f33387d986630399df43f14336d894530941a8a1e3143c191994c0f19a28eb3801510fa1e3a5a3f226129ba512d0668a5feeb38a20d0f20c516d0828a5f91f759c02b1833c1a39571242035e556a201807da0065ea736379c50f590667e62c8cd9c5a03ecfaaf51068bf67c50f131ff))))
(br 109
(k 8 13 0x1d1503a2a323e823e4c746b41150d850324272e2a38866338d0e8a0f8262a6505114063282a087e61f98a9945a3281a1fd1144454747283e2c551140c56a283f0cdc7c1c070543e863e8be4a036301f375f01a1d17171c2d17d82501068a87c17c8fe66f3042025f29e2a3204d9c0f8ac4632197c808ce2f91b019216fb085867b0600834145472828fa38132d04d9c29c27aa46b0c0ae63fa0863401030287d842fa2a6188445091f4946bd991c423210828f99c88fa21624b417d84fac3cca2fc19bef58d8c385890fb0abf831f51)
(k 7 9 0xd0e2a3190c8a3f8a6282a14c76940069c147c86ac1d3290e2ad065219211f5103f24a1308221c119c7694228e88621c500b4e13011500319b32388645370063205211f9101b0a470070aa2112a509087124a6610606868e1982fa71f1162ab21305912d)))
(br 143
(br 121
(k 8 13 0x8802808fea0800a08fe99807229fcc243e63a0210107e415047f42cc8624ccab1840539af980a1f66e8268a220e61331450268a0e217d3f31d6d00200c4803324231814610886e0d8145f6e343e90c0b320889457d5450700ae60108aaa253d211d670bd45371f474029880a0e820dcbbb62e80a1eb197997a8c76618802809fa8dcfcef44cb186e3a5f904a3a7a1541c97050167210f00b6647001036302c88079f8287a031ba298801b30026797178c601033f0c6068e2cc3c0107a18a68a6e0e11a0ae614c3c0e07ecc6a68a7a0641c8d0501211f)
(k 8 13 0x5001624b4c4a37e2e16822946741406cc0bd0e8d4503d2e03e1c07c3cb80852d68cc1f9be87c39782a88178cb8bc110312a281780e1c7cb12c6ec5897a896829880040c12c780e351d8c5580d1c164412c69065d0312e258d01a181904be97c258d01a281f707cb91c3683d041f70796d8828391a251171c07192940fca7d8031f9307cdf60f996b47f404516d17a174522544b4630e91c03ecaeee3fa07cddd663e020f800c6ae87885e21b7d510f052139))
(br 99
(br 133
(k 8 12 0xc643004119118f140c4f929807d460c229f207e0cbb11850307003850714ca4842c8ff8074a09e3e060207d3cbc04e9cbc593f91052011f3285e01c28983884144a90b14002069f3062c84cca106068e3300d3c7c15444f91983f628ffac8478300b14dc260440c8b10828fc8f6800e440351474aa198c1451ca52a420fd2a4391014c3978bd45accfc0d3d4403aa90f1a07e841b010687e81b470525e1481fa0f5a9e0f3f21055d)
(k 8 11 0x5d0108a623a4484411ed087da0718ece11453108447075f84581e3b1ae9c87209b7f4a1baba1a72822109939056e826417ace413415ee94029c8f80ab31144d05a589bf31bb05d0f0ba0a1f4d0700c8d23406228a26861e11d0bcc20f07fd35042f13dfcc1e6102f171ff4d8905310138b0700aed2eb0c881b5f09a371a2e8181b61638fc20a246c892f4d05314f90840da340723da1097c27c82e4525890468a231a0f89e4708e88a4fd91110331dd95))
(br 95
(k 7 10 0x428baa2063253306c035d470a68b7fda9207f1ca24283a087b4071085203163f8e19a89cf289f2104a26e8f809c80951130390105e51644f91097e0561dca0a62824182f73051323fa13e40c03054f5d51edbb)
(k 8 11 0x156278064982c890e13c747e2178882d585d084147fc4f0a41c42038fca1c8096b14ca4263a9202a0fca14414074f9184048389946fc10a220a6221026010507e539bb01ff310500605310c403028f908080521ab0850b2ce06038e21e144209e1d5e280630d9c4c213114c7d240070cdc670980361d2b6cdc741b9486fca420957c2510a980c250fd5a3fa72848bf2f17305319505599210d9053e90e386310e3e289d2504a0081b1e3839f6a181b13c309490639900c06fc1bdf8f89f2621871c7d1f0320a82007a38e018c8d101559921955d0f)))))))
(br 115
(br 137
(br 156
(k 6 10 0x3283994b2a38b4010380188b294c582a03d2848390531e50cc290bf6a1eedb58a83ddb01df4018288f6b0711a50345202c58259405a3ee22061ef6cdb118f01607db05314d)
(k 8 11 0x1a03431b6de03630633d085ac54629fad1069a04f6c745a1af953e218d3caca1b63786268e087066932f698669133300e03816362786508471a3b597948444a435423db1a01b1aea470d78d69234163666867281c354936f110701c9208858d89e1849ca4d06266c20cf5dca1d58e869a135d48e337bdb1344d2397f833e5268f8be89a2d0b71c8316a384d3107e26155548999868130708c3630d08d7189186e3414c583f65ed06c4663ca42026e21f50f91be3c1c812d69f7161691105))
(br 146
(br 127
(k 7 12 0x1140d888c8b42e8186c2d054d03622670e21bd722ed8051c44c1b8dd70041367194707703c7118e65d1b054030d8cb3a69d645047da0186d7534b60c45175fc1c60c4d1c14818731b1706ce239974bc41536746d836227e20444cb4740feea8059d730b5744ea39ae36daa0be90a1b00c2f057f00c363217a28461b8d1139)
(k 7 11 0xca7a1fc44653fea8481b2ff08ce21b7b132144d098146c0cc72be68a023667e2331ceb808d299a6a090a2f11140a228f8ed81bdb7d006260531d0a8a223a6235c733e8451504105f40c7305710ed11130fe1f63f888291826114440e143f11fc5c7f291ccba0a43e6a7df11131b91))
(br 133
(br 122
(k 7 12 0x21106ba86690bbb6174fcc61ae8fec1a7461ae96888fe6189998071103d331bc30cd0c2437a68c2432d175b68e098c430e08c5cc0b0d331b646070d8e22083a2829058d81f0c37c7985a444140044c01d9d1d760c06d751e743ace9c8338a809fc1b31816d2263498998c80114c582a60d281afe1203554057301f20a03111301bdb59a68e46fb333185)
(br 92
(k 8 13 0x12a4ee388d02b488822b53f11740286212234a0a3296511b503feea029d4fb8e0ff9fcca44b84ea3f2233a72016be61690023f3738c431731a7559c3ec67418c5f41f8e18028a04ddb1e02b0b4805ed184f48411694c2ce62220544c05313fa740aaf80a4502c4c12fece1a664a80a7f10ad2261f60a4138685015a475b29fc844421048141ee19a4432aba028ff0a2148f0513330d2d)
(k 7 11 0x1c861956606db76d36147091444050225d65954296908952d1d46d9563a681f166c6831db0b472745fb110050f937888df8e6dcaa680a099765413852d890fe1b6ca5382bee0732965a704253827a02e141107029886619cccbf4830e46411330100bc38503414b44cad4a88d07190db834ea3821112d295de769)))
(br 143
(k 7 11 0x36e7d8c0440d04399f4517cded2348847f229c8ceb44510833214101101f6dc535a65403f51a3d110705a0f222ea443923cfb188e860ae3611f541687e88c68b8de8d6303e29a7f08ee6d50b0ce350da4a401a453ec60cc0423406825e2498388a288e39044868a0cc34ba0fc8063ee9311072119)
(br 97
(k 7 10 0x218008a83a29a4133f827d6069b62d7504c44541406ac5fc348465fe27d601a9ad67f1a41e8397f898ac280a0e76aea86014340711451f4223fb480b1302dfc3614247d08882ce3483d1f5234e67d08a080da86f0100614114501602d226348b539117f19)
(k 7 12 0x32722221754fa4781f74d031f4063ed481514441901405c7450fe722d26c28690a1fc147f1911214104c650550415e7194011ac34560c07df390a410610f905e7119d4d1b73a04e0c1ff9de74710a26926a84f987ca5c4cfe1a01504130cf3889cb48190de9a2d05750a5b31360c14440cc1a747f394791))))))
(br 127
(br 109
(br 146
(k 7 10 0x263a20b1dc41403ed3b41686a3458f5964bc1417e186c0d809c4143c5dc85234820a6183e28d05770c244e39ae7d41052f931849304e0d043e81827eb38b43415c439829182603850642e39828ba73131b91)
(k 8 13 0x50a5d78e2e80a2224c1585c411c23260b1a6392293051304258a1886528e17d140322a1e38861fd2c43ba097c7c5f46700886361a01c2c03bba28844464ad04416ad15ae26377a309f6df60b431d48e07f5d48ee60d910e61f621869f403909dc11404e3d61d1175cbc464c14098580d7f098281a9b035b888c78710e927ae22aa0ebe3a806c3fdf42d7d0e157dc319a463348feea8294331b989fd632558ed2457d05c0e3881dbc168bc68071945254011921112fb))
(br 106
(br 143
(k 6 9 0x5e20707d29830e73a02073719902d3675e50c1f406545a33800acea9cde6747d83630e72a2d418130445d6443299d69)
(k 8 12 0x434d042a187b88652fe1f50e65940e686e28d992689a5b060353c997d0270a05a340d0543930a5590ca181315855f18c8600732ce320353db61105911d0036313416440f22973719902d350e74a56d94a3fa3446949bb8d2be0e2e652873221a6b280a2157c2fbcfe82a3a0ae5c88598ba39910d36743bd680ab2290a477598d00aee27a1b88d214a1a696e281f1468289e338ea0c3882bbc9841cc9687f170444c1b051d04c0a1c4142313999d914f9))
(k 7 10 0x6da18425f6015dc86229a57c630a4746321b88ee432fb09371402d1813c302bba7c8eb79339a4694f114635914d997d9684888b1414088e8c82173950c32d417acb4710d9da0d9627345b88297d1802ce80a3b9e03415c4068540f9111d1b914f93f1)))
(br 119
(br 133
(k 8 12 0x1d01f9e7690d2be8201411e773048e99832038090745110330369f22e6012e69e330d244447414fc429168cc3694b9c5f79910cb40fe8e6fbce66d23385d4334a140f310dd414b64403b0c4222244123fe13c7e68c146d0157dc5ad23a8e2248444be9743311188121a179dc664282069f51210834fa0a0542cbe39824cc5f773c9888e847428d9747305911b41304c357dc31ed6939)
(k 8 12 0x39d3a34998b8420a444da09693901fd9123e62212199880b848d8a7091102f11b09050d1d0d7448d8e80f33307d1b111d472945a52a7e80a3a92065d43a015d674234fd39914f90017229e0d08828e9f8814ccb482134842699f70b27e8ea38cf3a8ea48e26318c34051f4220e3190d0a13e4c14347423a198c1d0682c880573014342f17d88908e74c875f4652644c340b0e25e0a02848bec0b5f1169395f7))
(br 139
(br 109
(br 96
(k 6 11 0x1268219794278a02504328481544c7cc54741c0902a13cb8b0a025040facb52820e8a769bc72c28d615190b0e2e50bc4e8c06b5824712f9305690a400d1f3598a8cb5c9807192fb21)
(k 8 13 0x1211ab22a1305428474331da409b4c281d1f89046441c7238d30a3fbaa24c142351d0c131681f18d008a82c888685c51220a1ac5f62a3242e601277854111e44218141532c2f284f142fb0996a13672749da75e832ce026144c544280a1226428179595a5f40fc89932488c8dc190489b3843c7428ce4e8b5661a4659cbd4432298c93057345ac8671905919672f50151a028cb9b588555358bd22016830a12262a10d1c4302e38264572c290a4509650d))
(k 7 10 0x34a348888289143108be06a1b4a380fb8d01f71a861853f436e350c16edc8ba828260eb38914fd1ec26593a8e8a8c8452188abe3b0a314b4228f983e6860381a8b260b43415db5f1dc749))
(br 143
(k 7 11 0x2e4f996947084fc47305c02223682e136773b4803145a9111fda500242ce82660c8a93e88a281131c8d118945310648b2211654324202c293543e20e3e8d507116f05ccb887523ea92aba0245c52231a0c23fbaa04b5416fa11136939)
(k 8 11 0x28841cb4f687e2bb0e0cc4c61011b5ed8d0245d051339c517c5f471f898a673147f4291dc860bda028878eba721480b8a1a40afa114133e51a422c9889612691424c49f207584015743101575c664290440f11c64d741584e714038885188e2a4414050140e21113900b8a006230b2221470041088a0805c5489f88730531444e4235640ad28fda488439330c2422720a10543c510da4618146c090283852054391475de52d))))))))))))

set_option maxHeartbeats 0 in
theorem closed1 : ClosedState 279 (0x1020000508000000000000000000000000000000, 0x259648a00000000000000000000000000000000) :=
  (br 139
(br 112
(br 89
(br 108
(k 7 12 0xd113c0f915e100d3b1b96b241501d9032e59e1082a7e0337a2f4f0ab3c07840a9f99e1501d9c30b4a5010b4455bcf06a5a2a2941ea7e07a8687be83f3fc8b43c1ff794a05eaae12cbd49bcb2ff3f374ff1527)
(br 164
(k 7 11 0x273e80b02f07bc7d21042a63654d840580d6471c30f900f529c33ad642efa5b9e0852c4fa58faef211b02965c10960bef016b6fa1952c9c86c43270437a20dbebbba87d2d1340107993af981a1a9684e43622a618b98f110ba85bd96b9d584214f8b4ca4d0f90a5c14d0dd6c0f53ac7c4ff9f2d7d4f)
(k 8 12 0x5332ffe038d175215f914c34279f06b159b09d9e2e0b43e475ef0ed84551d4840f0ab993a585aef460841cef2780e032d7705c0e212f13fde32a7807cdd6743e5de07c9390801ec8796a5c986bce8299f10b28fa4101eaef865b9e1f66c7d07096de0721751ae824d1f4b407c9eb28194dbfb9ae5ba7f9b938a81f62687c807de4a684f5772d7d4f1f01ea05c421f2cb9e0843e4490b2ca2cb44ec87bcfaea1d9347d2d1535)))
(br 81
(br 103
(k 7 12 0x1864f927a2ea0c4a73b808182e317524c0601662499087c83c5d73ec8c213792786499340c8924c1f20f1d105286939f753fd186039301f28e0ee170118919a7443115750b42e9a9fe10a7c0491865b216155956e770301f31e0ca58841187c87b809231dc642c3feaaf440bddff41e3a3d26155750d)
(k 8 16 0x13a3848c2f3d92d01b767084b2194ba91b28179a0958151ff055329fe5a11efade0b4d13409236b80f9af337b8090b87c91bab0d96249d2d805c070e4d9432554de0ff83c3e16fa9b56011c5b1efa1ee1ce7f0c9f00b042ca4550d4313e5a06b28b81b915f5540117b783feb50b4543e0343e5942c24b50341755beaa8382d328a9021ee04a04ee6fa19493e06b2ce81db82a03e52e741b2587b8ca03c595d41096beaa86107cba8230903beb78013b8387fa208b79cd697863081706b285a9a1f2136041b437d0b69))
(br 93
(br 162
(k 7 11 0x218abe8651ff751d2ea3a5d46e24024042e46218d886166890dd23ff9bc3e52da41f70d1c0b89fe322a4f561bd66482064550d159304e6f707880b190f92326c5e65b6b01f21607c8aba20e03e42c7fc35d4ecc901e3261e2ac25ef82d0fbc218ffbea38db4310c7fdd50f97553)
(br 171
(k 8 13 0x1f3f817753b0462900cb86f751b2ac76165594c068a9daa86f05d594c153baf4f7096d64514c19ab0b1bc1f328022a176e1c70c3f0306d920191b78b200918ab97388ab7fb193f0b3fb0de020b30c151d8597a87a539f88f6c64b78b7150b6baf33c1de89f5d45bf581756069d8aaa87f899a5027adba38f98f9fc51bab3d94172582ea3ab016d76e2ae61dadca61d94cfc05db94c37744b0d88c694494d24291723c73550d0f5)
(br 180
(k 6 9 0x26443d90d43f811a4323e14df45314f67bd0d1cd96b81fe21f78de1e64e0f9560f98107d43fe86fa2a4092c02c047e3f361f8b8d1550703e44b1f503e40b7d1ff4375)
(k 8 13 0x1ae8935d34018f82f0268b5d2c9c4b0187880e5baaf2406fa05cd48f0580e0406c7852161cd1c0d0c070040e6a0ecfc02694b0f43201eb85e05bc3e4064af3d9b0b858a7925583d453734b0d403c782e170209f73b7299491e1a863981ea76534b2f50162e08e16520d4311e4553c903e082f170385e81c909b0b865d4eca696dfde33c5c17a30eca6960b834d4372dca4b70faac45c3b0d432d))))
(br 105
(k 7 10 0xca4ca096e1e68e196dd560c5b41087d8dfde7d0f3012290f16553cf0dea351f90a6dc52b7a8a54ca516435191486a2909990426a41a33b751024b1f90ca8f6e6c86e3e98b6996ac1f53fe0449169f68c324245a965db7837bb2c90878a99c2a33b0f)
(br 113
(k 7 10 0x75bb5bb69040490c21db88757de8e2270c1ff07fe244ff0ffd5addf4ac3c25f870c09118a65af586b083fd2265f0c1f9f5836014ff2243dab0d7500deb3d53ef24c1514ba8eb098927650530f50f112605ecc48da06b28b3b2935317ec09a769cf01ea120fcc7d4ff3f3703d4348929988784e04be8fad2b703fe478053fcac31069a8ca1f41f3be6a2f77c7e014ff0989152d)
(k 8 13 0xef0431f471b04879360d049d860a1948061a0a9bc4612ca3b852860a9bc0123092d01bdb938f8b77d09e2b751be8849c3eb489e2a621826dd1c3c170685ad6d182e3a869f9c481a176907e6523d0b87fa02e048c240a9f980b09016122b5960f586dbb2851bae886175410293b837be65b68e4c9467e13988c2270d153bbb1461f09ffde2aea2240b1bdb8a80a4fcc7c4ff150125ba9382256f9efada448ec55347503609b744851ebb09d8aa08891b44b6926a4d4f3ca30686e3ad4e370109b7152d01a7653318321bdb976b70deb0f39))))))
(br 127
(br 161
(k 8 12 0x2398276068c4b22ddb4ac00297d22b3fd069da7827f8882117a88a590c08a2453debea7067782cb394a4bb70f2b16ebe09ffde2bb73387a3827fafdb87db7a504296438327490022201dc427f8a89ff1202be112dabe4108958525926c050c0d148c47b0220cbd55a0345eaceb213d5b7aa70566c052ce4cb15c7a1e8ff97a8215332c025603e49f2e3ff4e1641f33d7b072362bad14c892b2f304f1139238acc9534ffbd32cbd57884f4239082253238d8a7152b019b33)
(br 140
(k 7 10 0x431505ccc9c085d52c41829069321d72f443198098c9c8314834a3069269e62008ada306a5cdaf9c8d95516e0db31c924fc7a32d0c0f3d03c347786c428652198bc1a9818d69261a1e00aca1a2a3917c3e9b80a7a318687a49b20b834546b9f5948d269e44862249485c542793332b)
(br 154
(k 7 13 0x353d7c92006c3b5e4cbc0f9168849e660f41baf022209e5e0201ab27b0c53c043fc030bd43f60107d75f3902780af89e22721082ac986a79d81a499796f4883ef0b41c42779deca2dcf14672038860c44210f062011e9066e4266a601e5e75ab719434113915a623708c7d43c986a783d06e789e155f1f512a53187a489311988dc0840faf96493d332b)
(br 91
(br 203
(k 7 9 0xec4b2de91de4ff4913fd3c3d084dc1a5e64081a876e8e01b06de620cdc520d3fb0bcc5a17990d389fe1987d6a2dad09ff061b66a62b4bcc5bb696f269e4480d2f305016dc39b09f43db5534913cd73192eb4150db32b)
(k 7 10 0x769e1896f495fa18deb5d4a05a7ea7291ea5a9829b652ca4d7319883192eb6cc892954d24f49324897661a561ac53056ddcca410a493cc415bbd24f433a49269e1a8e09e76068c4b7a42d034529e028520d43ef470114ff6f01c5e3605f066e0becc34525aa61798ca038c41b269e1f46c03b70347a0a17853b2a692759de41d7b32b71))
(k 7 12 0x5b86f0a41a362b664e1df48223783fe2f3598d9465a66a60a966924f0bcc1755005892f30ff39815ad27d99995803028527793c9b1b155f39022361c8ed3fa400f91f70ff6c99ab85a110b4ccbc1f10cc7dc432f2953052b365166ca3b150340ab282a79466caa9cc0bcf54c4f3b0ff35ca766665606e6ccb310622229e5d4c7317aa784353830734743b7299971)))))
(br 102
(br 161
(br 167
(k 5 10 0x1bc4a16c5c0ef603fe73e85ea5f1231b6f06c0c0dd6b042e0423038de025eaac89010b09)
(k 8 13 0x25cc889c802113ac18832d908343c0b25812171492c8499048de993f712e0c1c0901072cebb0d1505bcca3ce90e2b831656c0725824015900207b7c149a5002e67701c03361cdd87a4c80db88e3ea0c6c4b0580424012b1cd7603cd90d386619ccd6e8e20c9ee5fb6f91b54e7e73823e03896422d868290d730cc0d0f70cc3ec0d9d1bca704df1185c0e11a582c245b19cd115739994b3a1283e5f1b06c124604b79a2967202fe0090ee3109fe81216cfc3e25cc908b60246038849b018300496393b803361492c4b0bbb19c04362b23e732a35b0d3b))
(br 140
(k 7 11 0xb66e52861e8a4141cb78dc37362d82a0f352a2524242f82466161b9496683b7170e407a9f82e8cb64482c5cc40fe5bf6626c54e4040b0287a8565f0122baf389171fc921e6055d2d52501b1868666f804536ffd50241ee1f218e8c920d0cc5fa4090337c0f31b0ea8339014321)
(br 119
(br 162
(k 6 11 0x156079ae518679917c87c7ece9ae5dc7e9c868a551ce8cc5c395283cd2433a083cc52848883bd121ba8a30f3335b)
(br 171
(k 7 10 0xa317195240d804be5563b01c7222b628c5c1dba91ca51c88ad8d23280a48fa8ee4e88f761a196745c471347222b602a025f20534a4c7e81b008180e0d00858010309f6030f3238285b994d8042f7c0b26cee079ad8291877a324823295b6faf)
(k 8 12 0x3a849010e434540a41a871e0b134d2960b84a0b0d0ae1a965ebde1885c0e0351c05490cc5c3e43924dae096e0b6b73bc0948283badc046f020602252b6493116c291bdb9241c1b47f452b640cea8c662ede198fcc189dcfe8c0dc54e481bbb7146ea472c881472911ccd6c2907e02378118a48a5492d9033aa3094cc5c00aa8abbe5c9541ee0b23054d20bdd8c69b02c04290f3238fd0a42a0f570d1b)))
(br 203
(k 7 10 0x19a9883152ccccac895280298a04370d15b349066a60036706332b4d2dc1f8d8b4434601a876e8e5a87e87598d8b48321530c42a331661b06561e1d8c44c9d866623607e4c47605c0e220fa5ef03d333128cec1b8fe9641f4a420bfc622079a95d4430fb55b)
(k 8 13 0x66a62ce0c1e332b0ec026dd06026315390020a148b8c4408c5bed400a58df3d1480e6e0de052cbd440828c5bfbc3f0e6ca6b1bc08523301022520f19988d8075f901cfc0469e94719e8fc46cb021d9954a020e444c424390ec259d9ca95d4390eca51c660789ce5592cfd02a61e420fe83c1217c1222750e43d640f98871199090776f170bd50e12b34a03c3dc520a4247e56a621bd46ee0a6657c4ca3a184799093baf5b)))))
(br 152
(br 161
(k 7 10 0x424b7176f23128e3810730e219f87242020cc84536f171b0a63bc39283f1b0d4120220bbe181a80ea89b0ede0e6088131097ef47431b14c331a9835e9a17ab04441c31409ccf608e3e67827a09e76ee81164d4342c5323842048851c7c0580bf811210351c6f413b0391129908efe102c440b214713d4e98fd0fc9a392f541594b)
(br 119
(k 6 8 0x1ae7282e90827605ad80487fbe86e09014375ce444090b80d071885c2c17068241534218681386034c433170b02c95d3d2c342f5090547)
(br 105
(k 7 12 0x9046d5644b0b81c4304b89024357370070f530cc9e9a07a0416226200e0510ac868360d3103baf11c7e47edb618c084cc81aba93d34431855602894162ca5a1e7a99c28703fc9672351101a868104804b68169e9a5b87983d3c41ba18e2165c51e0a4b099d21c0a2c859aa3f78123504209476501e028856434127610824dc3786e040597aa1cd403b78460105093141)
(br 98
(k 8 12 0x12434f12d0e2bcae2e1602e2186cef78b40b91f6f3a122593a048ca590d2f57111e1a07ca5aba782a383d18824bcc07fe5c141616d98681f20579dbc07a85ce873b7d7998b805868287a0e0b42c07af3b78bc19a81643e42c816f0d4e30e0e1dd6ede120961c1ad693dbc4f068598835df378b29623d7822610092f51130cc90e613ea0817a8ac090c6bdee20a720692ee218897c10715c5c2c0390f04070dd0cb494238481f2570265cb52c07049ce89176f53)
(k 8 11 0x38366214d0ce929838113929859ef2dc729e8e1ca8c6a5a0a1a43a4c089cf18873b044e7a487530e408cbd416dd1c24e9096759d2cc440be796a980b414413e849c8884f050ec7213d20b55c11264ccbc19c39242e0485c390586969a82e0ff9bc26754dc5846b9c896071881eaab2584f48623d0b4421a0281c9612a61e84b2112c14340d3112c251c16f483606908965aa60352c623b87d020a03436fa02f7a1a3ab8049bf5ce41682932438f85ea8213d2036166205ebde2d0d05039111504674251c18b786c0d189685e9d0953710f)))))
(br 157
(br 92
(br 166
(k 6 9 0xa9c8561582a72e2c213c38878f7a383fe0f10d7978f6f2b0f00dd27fd5abf9de3513ce46f2b4d0e1bb43b28099908cbfc1e62b9ec0470dd935bcc4b57f5b)
(k 8 12 0xde2d94e523f9c8181701825c46f190b07d19388580f7d030645b6b0be32fade361596da206b58219700dc431608c8584b81ede8fde06e0d1ff648795c78019bc3cac1907a385f0c85832de1b81ad8db38722d4d5343eb795c488f0907b8e2608c8b647090b08e5b090e4b76a1c96d3c292b03b702e6490be8b60396c4de7042722b6ffd716cd71a9cbeb78b60046a72fa163785c38b7a5c24239885c474bba45b6f090b10c3860a1ce6d407f9c91d3c1ca68721e5b2b0311))
(br 82
(k 7 11 0x1580a662980e210fc14ac07af48210f553294c6015243d4ae5c3c06e43d266044046a7212424332153092be0f08c0a66568a0cc1f7a4a62b33a71f01082fa4cc7f040d4e57c3782ce444171bf24110b333119002c3e704c90bb78de0b02c8c24bccd4318c6d4093793c54e40242e46072ef25bc8f052b4d)
(br 72
(br 110
(k 6 9 0x18449a1c45140fce8c90ecf16f3a39474d012291ff06fcf0f32f8be8711310f44c888c89911092dc8a6f4a0bc244729655b)
(k 8 11 0x4f1567065ae4bb75f06f15670962b6e9a06c96dfe269d50e1fe3521f5c44e40516e050f37519c3d0cdb99f56be4d0fcd661fc65764d7d4388ad85993d14b6ca1ca6847beb7a1cd943934143c2db284f5b07a4af95872b70c4a45bd28c402e76dc7c640b3287205c56cd7dfc31528befe07ede4f529655b02c0b1cc7816224782c8f6f05192124323c8f6f05b74d0960b47888876e2f83dcc90b0c432de361e81aae07aa59c28f6f050f47))
(br 87
(k 8 12 0x19c3c4fb3e900e67037d72643fc56dd7c43eb90e5e2cc15e3d7072cdc6048eade2a0cc387f8324222720642c060c838220387cb786c17c38480d450c90a98320c8321f2de1b27872b706c12fe2dc249e9a1cadc1b0b19134320c83e5bc058c8d8329e3ee1fe5b80587c676dc2419078323ee364fd919d560646c9e03fe7426dee44f3f83611298c90a38056cc5f4f6519a2864b31996e9e9a13d34a601487533f3330f2b)
(k 7 13 0x268ca7fe900aa7b3add7c27b3a68278269c364b1ec9e021fe439fc0927884575c44e432be85ea0db31bc130e06864854c6f0d811654f03e43616ee2ca9e019bc0a5c5953c310c5fc323607e86446123e21fe2dc244e8f88d93f645b848ca9e1f5fc323772069fc32428e03287110917c22d61aca42f90894c25946caeca45d8884bf8de17aa78523f1b14c2f1109315b)))))
(br 162
(br 92
(k 7 12 0x12d1c29014c41a5618cd96b818d903d143958760682a3cb800a3b384b470504b0d39110961a76fe35ce412f7c15a26c8361fed103f58c0cac7d3a9120211e9dd0ac33158d8662b010161fe00e79d20e238d77c44df00c8c358302c34ec64e1688565f203c3515a3b38da0c090af847b0481a1c1437c3c4123515a39d807bbebfc8fad70333f84df87115b)
(br 82
(k 8 12 0x20ccd4c490fe0cab0d2b0870fb67aad4c14836acae5c6b9c811f0829586585dd43dc1992405540ef6554350b89e02ea17d274a9ee83501bd60288f5c6a722207a3eac9034090fd13ec8c2dd43b1240b0d015508c0d5505e90aafa1197c40d55052b1bdc1b96e78561e01c7b962c8c46e921bc199a9a28e9299d800848d4e4441887c8e461808ff4fa059548fa402ef43ef4808fa9998008f99844ab0f2b19)
(br 77
(k 7 11 0x5b750cc0c85ee6c8f886c98450d01a3e232ea77d235d560ec34323e22fde9009bdeb06f5c06bf8652c35a1e4c04e4258247e4e10b55ad888930155c3417a94976230d7f0340509044093b5594ad8df5900876ab292ac2211834ec2c651c091484b9f994e58af17a94c19565dabb74cf0883d1434330b296520584ad89da72c8c4149994f3a3e27a80b0d473b1953)
(k 7 11 0x5214a28ab08a6e17849762329114f2fd05614a9cb9d26b9f4ac330f43c52a68b962995ce91594f740d4e4443be90040a561483d4d146b8891dfc34470ae293301f4f3aa632c1c161c80896188f72c439c8082cfe439c112c6a522211dbfc7fa499d48d060d3b19))))
(br 167
(br 82
(k 8 13 0x7fa6afa782f04a789e27849682d0d87b814456e8642ccfa44d0b49b6604dad0b2f31ba17460fa1216320c9345cccd4b303236091699a983f3179a8ecca30c8324d17330fade0b82a79597ad73181ad6abcbcc8705a7a680a7581bad069a85ee85a2b0561b84d69799961ad6d189a1be58334d5dd6a78c6350d4503656b79a86f0117a02089a85848c9c83303d4ac15b18d9299587acb8784ff0ff8d57c4ff1bc161fe6632168cc092797a650c22a6a5abe17623052d078bd6d23c8f6f155f2b4549)
(br 92
(br 166
(k 6 9 0x1a33178b67fd21cc3de6e934b65a6a59946397126b74688e4528eb6168d78f26b787958198e4bcc9f5a1bb77be1a4937cbb6f37c7e476239347187115b09)
(k 8 11 0x13c356f14e062496c3216123780cac2d848b66a3303cbefa4782c342bc782c4f21d6dbdac6c2fa786ade689585bef17d3c5b0795c788e3311c630f2b1b670df38c3c78711181f5c6b9c8c26afa06d1e1dbc2d9c85c3507030bc3921d1c24ef05e69a5a6a16220242c0b03016295b07202379481216dff2e21c1643836dfedeb6d60561f5a56d185c09190ac12b64617d0f1e030bcdf090b0d3b))
(k 7 11 0x155f089c83723999a20714c568a1587d98a6bb02a2273475a1982b333f351e585e63f30d42943358a62b2fb30155f0521fe2f11079f993c4e43413dc226a7205998c8471b2b4141d43fc87d73903fdde8e22133963fe5e95a0d1be597989a0db33b4f)))
(br 172
(br 87
(k 8 13 0x2ba689a220290f5bc5b06ea598884116c18aa69a8ea0a83c870a983068a19d6e2afe1ead41a84d782f97d1bf8d54657c05665c49303455fc1ec046e2a3d450bfc6411911390dc453f87633821d7445f241088d8823b1dc32660a8884806825c664370f2de906e1e438c86c4d21c67040cc38485214848523704a2934372b8796a983d0a4ddc4ae056cc2f3330560c972ba7a68373d15a0231e58aa6f926784453b8804541e7e8a09ebfc630c07243587192b)
(k 8 15 0x156fb2f8ec5f010ba945b0ed34d4e90ac76327f0ed34158c9fc1aafad9123b4d3fb0ff06a6b15529fc2b3b035359c8a9fc353b8f107f392d8ec244d2d054ac3febc0d4eefa83028e21ab200835ac19c123cb27707fa942e048b6be2b01064d4fec2b1c4fe0356464e5be4164d62a0f392d81a775f6a3f8beb64d01a1e57660d70c1ab7b7f9ae0d5f5fe41bf5ce46a2b6ff8f017a4278b5dc1b16a586b9cc7e9942416a69a9ae4d2b0311))
(br 166
(k 7 11 0x592688f07eb5802b32e15ee8153f07e86a0bd63cc24571e008122b1ac79acb882fa30e48e3e07e8eee22f0f1061ef136d47728d64b5c5ba6a11e5c8fdd0fc3fe9b28c1e5ae257be12e71bb5905eae31e6f85b2e0481e5a2b713f4b08e0b43c4eddc7f1da588e3e77ad45a6a0a87c0f3b2b57)
(k 8 14 0x4181e2973b08c6fcd9fdba58e2093a45e3c048127e25c248c3b194b18c3191dc817718f0092f55885c8c0acd824fc3296be3e218d7c0f50bc792e194b0f706c13d8c12462d8646ee4178f8706a0f54d1fe5c17af78b436e217cbc714b37459713517002ee06d64d40daca58c8021cc487247b70fe720d4e5f447871106408a7d8223e2e221c465cec242c1cac8ed8211c726f14b4f1683887e8b9063b632b03))))))))))
(br 146
(br 172
(br 102
(br 161
(k 6 9 0x946a9572cf45bbb8481a6598cd5bd25013aa0887e818250d8fa81f11f75f06c0d2c874faaac83ff03e2be3eed54b27c2bcfafb5457875501)
(br 203
(k 7 13 0x94df0dee40125928bd370086d5744b90fc5bbf96c7d4945bbf87eb6aabe00826af887d47c52c25805fe489d155d512c02258069d26bb1e84b35a2c7d5263d5d8f886a8bd5163ea3f15498520dbb3ff04b7a633452c02ab1e528368e69a9c368b4b34c377a2541b4e6abb808192a4d07636d35b87)
(k 8 11 0x932d37c9612126720f151de9827fe88781f20ae8d991283a52b17c438967eb2779b8d839591be98760fe94413911092947617d0e36b20d9886984454e4753b5284d7ad91e0eda7aa4face3daca35bc58036aa5c181e8055754ef3bdd44745c9c79aa075e0044b009feafe9465b6b34c76b78b0560217803aa374b831f55107e6201954042ade91c55010907e621cadd64124780caa02f60d965161d81a2212965b8b6491a62255b71f5377f)))
(br 96
(k 8 13 0xe5fd561174d16b30e67c3547872354555beaa84dab134574bc7aadf41934c0ae9d5a687c8587235238ff31e3f87c8fe0f48b591b804574eaf0c1c91e5c02f0ff9f013920cac6a8a13cfcd393072470d5b8abf86592ce67c9705a38c81502cc665a611c6afb22b6be037a5915b07c52beb5d04199f392645a650bd6097e8053c37008d8b47dd1c0916cb4d4910f8a57d412b2749f5709adea1ca943e439d7150b53e8b35d303)
(br 108
(br 134
(k 6 10 0x13233c1cc788f883c44abe1bfcae1e36bbd26cf354dd30044d2f20402ae228fa83190d1adb369a0d34d47c4f0d48eb612ae4641fc1a68472f937db6417c87be916250f17141)
(k 8 14 0xdc3d143500a3c1b87d587e37451f0192687c8b94d7d1f20cd14dd308f50f2dc1935045900464311051cbd40f43c3d5b0c94a154d41b112e254d8b0ae9a3ca29b8f88921f5667e8b1b8faaaf81f5552e03a23ec784987bea26ac0265c3c4ba0ad8657f0c0d9f97ab21f80859b10f6623d2f424fc958b1141b713714eaab3019f12041b87acc044ba2d04ed5c010fec59b33f459666e52004fa2cc1d889a518b3503))
(br 94
(br 72
(k 7 11 0x1974c1e85c1a69241e65c970b0958b4d1f109b162d5524c0b16a6ed8329322c829a3ffa67607c9f41f507864fe1fdabcf29a3e20f8f29a3ff15cf6172e8e0d4fec3baf2543135790c43c97a86cdcab098113c48735d35b)
(k 7 14 0x225a241394f16c24412d21c87105c52e1e1e9a2aa076024a17caac3a289f390ab0e413b1910e6ab7a6002f6793911272238b2725ea9e0e48fa215e5519389c9328e0de456cbe40c934e4350c6bc37795b411b16c8e17ca24e4241c8d624b5f4268b4d445c88fe191f0d45ea1e80514a7199f3902afe05abc649a8e0667c0ce89d8199f331271605e8a689a932dd30f9))
(br 98
(k 7 13 0x11eacaa25eac2c57a3c6e42f9e9aa9a624c0489ab392383e68e996b126a3e30e07edc350fc181823c5542ecaeaa5785af9a3c47c483004b231d3253587ef08f56238fa8d34bd51a21d926d135d325870d135d31a6ae1a80ff35d3af1f10699fb87fe895ef27561a6af6a2b8f6bd67aa1612cd30ffd1144b507fe9c98187c8018fa3818c0c4904e433aac0ff831f02c095589357d)
(k 7 13 0x34d13ae1e3aa1c43c4392dbe8181f223c060b0f92ac061e276650df3b0f12cd860b0f92d106061db4c3c5040f10588f0f9c3891560b970f8800864ef5445acceeac3c43cacd94970dce28f04f7fd4bd51f13555616761f2eaa217cf0c198705b6e1b0300c51750f916eab1f0362d03917d3441f22be3d561613ed2c1268aac7f0c1987ef47))))))
(br 157
(br 174
(br 112
(k 7 11 0x9f4e3067404ce9249eca1f22d84f2d9fea441b4e27bb8124f2743e65d7403e5953b8213837274ff2743e5bc1859404c91fae8b61c57a46ca6e9e384526e6f9c574acbd3551ec9118084616136e24dae0af0b289c154d023df0f141d3)
(br 102
(k 7 11 0x13fdb788c3fc19d10fe1fed1046de1e61ee0363fa290ff06e361e62b86e33a296176bc017f025a61e8966f6e327ee5281eae1aa3f5d1beb83cc07d8fa86e956c4aeb83cc731bd28c85b86c3cd3dd6a09fed30f3fd117fdf)
(br 92
(k 7 11 0x11c52ef9585d39344a718ef959a28f2e1e09f32613923872294c81b39b799225bbed38795b882b0dc7df7c47670aedc2bd301f7cf32c967ee07df5f7ce444642b0d456ce35c4fcf12e2eb79fb87f9c8886ba69a1be360b310a46708b4c3c950c82ae36e6e37cfc4b94b78914befc781b29715d5b)
(k 8 12 0x72221a87cd1d34d0223e8e16c38cf9caf8351cccb4d3443cc958b74d4f97600a7d3c3f058dcca38b7159b88e2b2dd340414ae88e2b0729e1b4d01990ba113923cf89f5f02c6e9ba63ee1fe13fa65b5f0d5a69a0d89e388fa0f90f31b1f10d14d0f93f7471341c4c4ba37d30f0361e3e57b21747e529b87807ce7ce80db8be87a387247024711b7d07eb6259cb0af837e95f56c0f471191))))
(br 171
(k 8 12 0x117cb89c0fa6f728a0bde65e1c2f4fdd725ede124b96f9f8dc7c44971972004677cdd54472bd341ca8eb492fe1befad7e155ad8bd3f37cdc65bc6c0fdb785ba523b583251012dc1937809fb8e323cdd577c2f89c6c1989294a7011ae98aa23b7dbdc9180f9472a82f0f12a823471defe118ca48f8af828a79a7f8ff419e748857e984504e748a3ebb78790f905293d657e985b0f1c888ae19b7274b01f21a92ce4d35b5f03222864d6256e008326ba69a384c2ea0028aca1f2a20d88f731452fc36e8e16e19011a92ce441471a65e1f4fdc3e3de415b110b)
(br 167
(k 7 11 0x43b79490e7a370238200b7822d31bd04f4012798dfce23be9b8580b02f048702d35bebc1f6e42bbd8705a287e4d0440f0fd6d7c3dc1607ba3dbc1108e9e1e5b0045e9b0f2f92124325b1851e4e1c5be7e375f1f10fa975f0b6fa19370b1c2ab5b16c7d455ad9f8e15b3d11366689a8e49e1a2fb1e60fb05ca956b69a388fe4ff64fb1be4e111f5196f1b)
(br 173
(k 8 12 0x3dc3e48f040faa588dbc3608dbc6f354e60d65a712f92d61720f8a687eed5a7151449aca464b9172704040de58b60f4ab9866a5c10b6461b6b1bdaa4771b28470f228dea33e7a21ca47a21c3bb7a6d7817a6c3cbe48ea1795c4f8f8b8af8b62b699387a4d11e1ceaa0a7c3d0faa3eb8ae24a7c7d49dbd2c47388292f564ad9929a36ba35dbc07b9bc8c34c3dcde466f8dad8fa83eaae154a70f72241f2de4603ea9ade36e207b85169aa83dc516f234537)
(k 7 11 0x27dbcd53fab404059bf845f34c364eaa2d91c56226e34c2901230167a07315c13f9180ba702dfd2c043980802960088a01d30b37190d25c6e438080f91387b9bc2707b9bc2737c7ebf89a0f63c9d0e1487b87d43ad89a5b4a83dddbebcdf07b89b0e3b8fa87296f975dc9)))))
(br 178
(br 127
(k 7 11 0xc21aa24ec603ee6f161510f4e253a8ae81892249284e5e61799258404ac3a6309caf91dc41c88872bfba07c9064e419682a0f0723e22775d3124d7139de0f975836f51790de522a8395f06c9c7df2c7a0bd60cb74f29d6ede0451c0d391b0444fa6b22dd24271de99b8475f072be276f111c225ea9c9dbc1cb084a3643e447ef1f11549d7c6c538d57ca727d30119)
(br 122
(br 174
(k 6 9 0x5db139149336e15edfbd3b024e424c7d42ffdf3b291c41b378366f3719b73f0474f24878c22388bf8222bdd1bd5b20f95101)
(k 8 13 0xbf0c619f87c8190fa83b27cd6fbcc2aa26dfc3c8ffbd6c37698c87baf9289320e88478f1e11bedb2c2064443e407da38289df7e8803ff4d04e584289d8e43b0c824fc47010f9750d6290b43c5b37cee3c43b238f87f3b1045ab64bde2d81512c7c9a2158f1396103272118656237010ec121d8c9f87caf8f8834d84e50419347bc1f28e0f404393f0af15a71e8767e127903ecc26a809be3ff374223ea7e32eade0243c176bde4399b0e4256c5b92673361d9a27212fe0deba591bdc80dadc7d5640447d6dcdcfc29524b7371f516fdea70f718c55d1d5011927))
(br 117
(br 187
(k 7 11 0x2894a0f2bf449c0f26c1541d39cd883b9b0ec64fc1ad78a2722556f367e288764faa5a0657c2b1de7eebe1e921d9ac0d0c8791e19b73703ff07bd793b0f2416e954d579b0b74ddd578486a8aa697cd541190b)
(k 7 11 0x57ae8b25b9b8c839591acd95e878c945d79caebc86a11916b27222c475e13aadb8483daf0958b6b2556e6e255ac951ace6bcad35db9ecd8ad5b8896fba5b96fb62b05516d75e120a75d2c87859c9459cd79928b6b792f0dc0ab592b165b9bcd96e5b9b8c8af6b15ed672127e2e8d6760b57417ea08b5647f8b390e2ba9b165ba5709b70d))
(br 112
(k 8 11 0xde523daf03daf3b15eba733657aacaf3b09132d6739173252139bebde4159c873560dcd736190645baf093b3f1745d2915e710cae9c85a57e5806b3026bca4d6761a1becc3509e1f3661680b0db30ee520b4f3b1ff0799d0ae0cd4af27b9e42b830a4169e7603c40c4e09e6dbc4272b1aaf29b6fb3d10761a1dce9569207607b29e364ae0c3c411844e2d930f86f751387883b272b3901)
(k 7 11 0x7c57c068e0c96e6f1031061e3b376dd7cac67ac8069add004b26aae8c8bae27214adc3902a049d85aba729a1daddfebc291fedd5c3259992d53925437b30bcd1c295ba4ab89b03dcfc68daea9c83baf08a3872418fdedd2464036743c0ca4db892c9397f0127)))))
(br 160
(br 177
(k 7 10 0x9c978732c3dc35c386b879727d546c7725cef0e077394f80dc8f883b2727d93ef61ee08a779603e27eed5390105fa4f3eaa460922b0f05a7f6553b0ab9672be35774011927c46cbaf27c553b572725)
(k 8 11 0x27479aa46438dc6c35919743959254dc2320f064413998d52209ccc6a91230dcf8c14b8f8982b1147555413998ac6a14755ddbc3790695c1b11224faa046be3e26f439bc780bc8791baf9ba2ed79390e17d0f726ec7938084f3f9210f5a0faa1dbca4913706e4e35c39e8de0a4dd7c17a94852df37272511e4e0b67a1eebe25d7c4d3587c91beb94793897358784e3ea158c856354d6f12ebe0d6b68210512deb94d35871b31))
(br 181
(br 167
(k 8 12 0x270bc975f144c1dd270f725e1c8721cd4976b1575f64b87b97b780887b97f4bc5b569a8270f7558b66f969a97a87635c1116be270977141872b0e3160fd122ea273f96f2523c2f186448f2707f22def9f8dd7c7c404eb6d6be09104ac793587374e25b05f6648ad9f81f555ca96d34488d47d4642b1ac3b78d83e8912e363ea5cbd41107c5a113f9c1352ac3bdd25c44bc4f1e8ae978f090b)
(br 171
(k 6 9 0x2305824bf809391e09c7c4de466a8af1def9f81839ab006dc0087c9d85a89be0fdfec1f5df1b05cefa38d47c401006e5bc8c0768e7e01df0391)
(k 8 11 0x15ef8093a7c4be185edea208c37223f919032839f0df17476e27e6480a89582eef80545dc3787dc1fa1ee0082b473fdf07f67e5b8ecddc42eb051c02ee07e87fbe06d827ee21bc36b237191bc0111cff7d757d6440c570af7464bb82d833500792563786fcf1ce197a8800878023fe6e078c116c19aae846459790782013b910e2e6023ba5183350776e4901b35dd288362d71839106dac3784e1efba06d7dc439512f9f79)))
(br 154
(br 167
(k 7 10 0xd6fa26ba8570e13e3e287711a849791b80af80a979443dc090057c77af934d45ee995c3e492248e586e110df4ef4cb2453c3dd3a4808181a1e8fe4d411044029e34d7cc900a6dc9de65889d9784a9d9e835ac009c819013b064925b35090b)
(k 7 11 0x9182c2fcf8b2379103002169105a4ac397e980b3b02edc2c9c81676021b360376495808181c8ed7c563501d30b23b010025a2ca48a7013723910226a9101a87c9ce08b40365c074d7e7de406ad6bd00c380f2407fb0bbc1dd5992020c9aa68438f8c48bc442c16e5a4964808183bd93a8591d8087c85a883f019109))
(br 187
(k 8 11 0x13b0cac26e989d7f243913816a202d074c510ac940f72305868552703755275f0de55272b1c6446e6c2b11c5722488ad442709d546f93945dc20e99ba4e3d9dd44ac1477d7d40ad477dbce45740c0078217b7a8c984ebe0e704476f910370f9115c9c3703dc5ecaa256f2058920c9cc8849dd0c93856056bd340b1914a4fbba62a9bd926ab24372327455118a9fb8ba15df03083261f0b5109)
(k 7 11 0x7bac86cd8c19103dc34519f7901dd74fdc238f9a9c3dc66443b81ee1fda9cfde4574fc1a060a21b362acab2fd314434242c24461a8979e91e0f72a82c366c9f0ac8e619d4ee45e40f60d515d2b0821ee3e9440f9479d910371))))))))
(br 140
(br 167
(br 166
(br 169
(k 6 9 0x1ec7dc915d8fc56e59ecf43f40d15c6c27dab9eb88861607dd341f87b87df2c4d1e8b60869a2a727ef64a1a69a2b09ccdec139992a56d617c6b4d656a7d8663b7b9123)
(k 8 12 0xda2c239f043b3013f02423350b17c4238b0a4fc7ff17c8d6356f0ba302c720dcf8167910c9f2b1b0f502c7e022ccfc168b2094a7d684d251ac8c6b218d4a42308c84913f0826a1606158d4f72c5de586a42128f67c0f50b472e27e082c2cb350b0d012761cb58a41cbd824430b0541e21d98e4fc042685884d56c350f54c109e8124603609e1413f2b0b40b8b02c7c11c586a1712185ac1f509414d95))
(br 154
(k 8 12 0x144792b0ad22220ed443317f4842911bdcbc45d4211e491117d01191289183d1121756f0cc1bde25d4ec0723780f7ba9da884f8913cde198de6a1f3a69a1f43575210246b121bddd4bc442c3d9583b0109144221bc2d34d40fa021e561b85d34350d5c446440c3b0ef151a8bce67c30bbce4175b910cf39013be6a1712be13cb4c905af8294487dcf2f6509e5a5fd93f03c72388decc3b07ad8bf2a7a1787e4a0ec2e3fe5f0fa123e97a785a6806109286a090b1440121c91953)
(br 169
(k 7 11 0x790f709c8c1387ea489ace486ea1ee36159d274b88fe40d45f13d21eeea3183ff1f5219fc8c60f30f72701ee323d1ecfd4c94659965691a7d9a80adc83dce64419cf8c9008a9cbd819a6738c876d31995a1b5f6b14dc20f71672633e914c010d9b89aaebe5e69ab456e79355c56a7d919a81b571a69abb37430b)
(br 181
(k 8 11 0x159ff9221fa1ba54c68959d2ea48a98362f52d9387b9d22184a2fe95337c113a8b64e4a1d844bc2db669d76191b0f7210ea761ea984892ef8fe46f8dbfdb0841d73e9be632709afa75d1244a2270f91f514c4e3ee88425113a443e42997a44112be10f7007b9bbc918df0fa8461ee6e3f1b04ed62fc95f6f1341b3fd8366f5f7483dc612f9fc9a80d0bf53fa4e113fa4cf6faf87b9784f4ac7b8481397c8d8b628a79d87e4d53430b)
(k 7 10 0x2988c3704e1ee659ad7f25bc65804069c8cc1ed64e74a9928891a29e1e561aba419f487bba81a0dd1938e907b9fa986b3c918339f2527c7e364a81ee5fcbc96f0a72a29b7da79614e540b42a76475a12134a72a09a6b1e62fad1b0226ae92981ff11d30d0b0f5)))))
(br 160
(br 162
(k 7 11 0x3f5c20a1643901d51f43f40c5cb54394103e9096de7d122f2d304f930f93b031bc460aa26b8325155404f2fa1646fa624ce5e41f47d5bcaa02060a47ba20f4fa1fa063787a1fa23e1052b0cc0be4964439330f974922551983d050ad22f2489bd7255010f032700d1fb7387a7403550ee298b14e1e0207d4941f56f00c3f4de0c3f88966f957247ed3a1e12c063f60f9cf3d53)
(br 177
(k 7 11 0xaa8831445712d35523122a637f82b0f61749392832cb29f6e91f76aa9a582b7104e1fac21282b41714fb0502ce9e89a922171aa28a40b5a6b36234d646e48955772c1b959489e25a44aa5a1b97255c92b0bb5fa6021e354040b9739202f64b164bb9603f72c0215949b9c87216a8866a6270647a552b9f03)
(br 187
(k 8 12 0x1f1a8cc3cb7814d90f5040cac6492d540bc78284fc10d4b4550e53c6ca0a4cfa1e56060ac6af26aa581f54b2a9dc0dbd4417258142ea78187b13cdc0dbc43e8945c0a4193e2686f26729e0782029661b9c883b11b878195c881e23c5c198ae3f2461478283d8a9c8561e06da0a53e3582ef6722a0a4e4cc1bc781415c7e485a2b030f4f72711e4b23dd392a632494338f2727c9f0945c7d4350bc7828177b06e9627cf48f370bbd8a93e10755929f3d0b9a837394f8f6770f5d03d3)
(k 7 10 0x2e47e4938ee3bae84d35078e564393703094f24b1744522c2e72b222827d33937030394f8f0dc7a29928b9161e8b8283745148cb414585c2ca3f2c526e720783220b40c8f0f4140f94b01e2827d035106f2912cde0c2d3d53037338f2440c9c032b2372b03324370327b90e46f0f41406a20dc72664e1a86e19335302e2a0c9986e290ba783d41952bc19f))))
(br 125
(br 162
(k 6 9 0x288ac044d4f4120a0ac22760f8ec121584564d420845646e7296028861ee179dc137a1d99e990f88a5876113529012288ad64141d84816b237d317)
(k 8 12 0xb8582e4b030d405564e4ac14598e45c9c1b816528607acd87605db84809e702f045c1b8370329430961eb3607a84856090d8b8294f12dbc7080c7c863605c522a5607a85c2414fc259c80a6a41814ba5202a0c5c0280dc42f6e1aa20286b4b009a341053b01296053500a7a37015743892cbc26dc09296c93f9b10cdcad2495a493f090f52947602cbc08c54ecfc2451d782ad61ddb877b90685ac8279d07e2a761ea00edc0d0b3717d3))
(br 174
(br 127
(br 178
(k 6 10 0x54342a88c3404538c9b846158ab992a7a03eb1f061baa88c32109eb68520b9e5cc158fb884f41594cfdd220a54e0cdf6c51298458faa083ea688fb9c4153f75f2bd9)
(k 8 12 0xa6be29c880279122a65113e5a183643f2d74ac2a8086691159b8222b3d0447608ac81ee6e32044d456118f645e51439965e4710d03dce232e94e3222947ec1ee712b2b4b10d659a9e82b488d4f47b791ec7b550d01052f4020c87b066a088adc40114dc4490c8cf07dc3e5bc3621833509fb2192b5f9072be388363ee21531f5444e289c4ad0ca43904e92aa398575313aa998570abd8570ab6aa9582a2f99844d436998a29e044678221cf9117))
(br 162
(k 8 15 0x1dc7739b107b2b5e0166a3907e54f4590584de8591d9ee583b9181e6cf550f33ce4230b011652a049d867ac9a8ef44cb01ba60feb44769e5b010fc3b1ade8b237cb7fb0cfa70103ea1f7cf59af0f04407c879b3d4c2c0d9b9b41e47d4531f7591be79ca582b95164d415ca8d6f491cb126cf51088c9118ff9580a283f0b0ee55119c82c04396c9a23ce0e7ac81fa048cc2c9d244aa2a726e2e20c7682110ac4e1da087f81f2b0ed07449303ea964315384a61ea238544d9273543eea61e6015440dd2c7dc441f753cf29)
(br 122
(br 169
(k 6 9 0x240216824090d80bf8ae1cc58ee038227800a68fa982aa236d34c22abe0e7ac9823b5981fa8a0082a3fecf39182014f1833b9e008b20fdc115b737)
(k 8 13 0xba03621772c2ed7809f8780200d8802cf3f1de2ce4689d837cb0dc1fb95d780878011b8ff81f2d3cf394b07e7a0ff2c6ab25e9b8f22d93c9362d51f8dc0514cb06e1b8591e9fbae9fe5d287e4502de8220887b9163e844de75c4370686f153f4b1e4b3d51f82e95878bf9e922e854dc06dc2fe78962b04a098209d5458cf6f0375ee158247d52cfc5c8087d0ff14c569eae206c7dc3782a367e011f54b3729))
(br 117
(k 7 10 0xe5749509050ec37951ca586e150ef96bb6e609641dab848b896259c8966a3892edc7f1b9645c3406a2c6e960ef96bb6e3b99eb2159dcdc5ee45705c09b71505cd4218aedd74b902a9a1fe0789a2aa212c3f09150541e9a823fe2689abe6b903c544e16bba4350f141cf0562a4a84d15350b228bb6e7489c711246ec9d12b0fd901)
(k 8 12 0x3f702b6e1e607ec839c105cee1ca5a780473db23ee965a003a2710f02e4b3f7175c47fcac4e1a1a93c372e8784b391a8ba5238db8ff8b70ba782e352dcf0ac295b8ff96fb614adc760eca45db71ff05c65aedb87653b69e0dc775dcb176dc090243cc2b0da594878ba0b8a54c14a7872172d04828876f9e7e1347dc562d8ff82d431a82457b21d2deb26078f08b6fa0d82456da04926352d20caf643cb7078e40f30b5f415412dc77263e9261f29a3fe0485a862bd94f194b6218ba12352dcf0151)))))
(br 181
(br 76
(k 7 11 0x90b0286f5f225240502e166f5f3910c0504a0b83431f7094de5ea73e0263c0f925c252c5f0f703c4c1250523c0a4b304954c07d6dcdc1b91bc8b62fa484849c1008fc15be447d23c094b531822e60a1801b729848586fa1858fb1e60918285309325e4058088fdf025bc477258fa9f82b7a887d0b706027907d4460aa2e91ae053974888e941999c2e91101f24383655321)
(br 62
(k 7 10 0x285f530d1050f2f95cf80f94b07b8144f0ac3d4e440969e2e118489a3b430b10c7e07d65d2c430b012fa460aa206ecc1e0f30361ee250506f808da180212164e0ebd27607814ac3eb841e61ea60b6ea76b308706e90f2721)
(br 69
(k 8 11 0x9a4782d0c6f0c85c0b4307616122e82414fc259ff81bc1a187b86e6f84b784e6fb935479219b84a2f8204e2b430f73781e3b053f910435f351d8beb30799381f202b281b43275100a0da1c18f2378a18f4bc79218647b8205d7c378a789636867ea613896a60b90c96250f71e5bc3d608fc14ae7c3e9d44e6b89cef7c21813c1a1886321ee6e363a9bc4ef20ae2c23091444e2b3d0511625b7cde0c320f9d21f5df3d5321)
(k 7 10 0x1602cdcde7f2025243cc09df0242e05a18430f737886090b05c1405444b005bc8326a1896b96084a022e05f0416446f06f014b190961f2259c8a64a2e09e4cb71909c275383430de27a17b9184e538305c6b821e88c04167ce902c4f0641a98430b086321ee36058725b7516c9c1927e0d4c046f87dc3ea7a25914111f5230521))))
(br 188
(br 76
(k 7 9 0x449c817395f02c5e02c48de054d02e17d3a60e415c21ca29121112c2e088085f4908054d03e41722be849796f5f911f405e3df5547d07cb7896210491e1dcb43e45c2c1aa45e41683e404427a10a584201090551)
(k 8 13 0x50e45c090b847db848162e0585c1405444b0485c3a89c5ee49b0176e1205828498d42dbf5a28f1701d306e020509202b70934c68828fb1e022f221642b014b1141b0117d2e6c138acf41451014be560fa97d1e4e2f3e1a611754b1a2361c872dfad1011705615a7df082b3d45052101eaf2090b82e3700a1ea17093f01eaf20592c240a07a8dc5e07a816127e2fa60287137b706ef22df0424829f8487a9a607a9f8bc88495f05c17d3270b44ea24d9e45f1705cf23d052b9f0f4f23a5d52c058d8b83d04a889ce12b0521db))
(br 195
(br 76
(k 8 13 0x6afabee90b02825ef8fb1e0f98304f170b89086090bb723c0bc784f7d45c905c2c6f16a5a9896124242e022192c163ec78682a885f29c782e4a14c5c0f92a94c24796f4b23d16493045c16440057ca614d14350c5314d15e4534780fbc787c8a2537d0b14c945c058a2418f0d0d4f4167c326f54c2d878e40405809e45c79088df2aa181e3eaa6962587a4b0f70170fd53450521)
(k 7 11 0x136e05294722e4d96e121c9345c0485e3d925ba0d0c3202a22dc243d00828b773ae57e44b5cd783625c11ec6e022f22197066e03efde7a0a648f66c12cffc3e4830aca61993aaa182755418f4e41fcaa8a63ea4a2f3e3277c020894d2c253053e3607e886aa022e2a82e4b0541e950f72bd9617453d0521))
(k 6 9 0x204e1eaba11404672417e7cd35934d3e6e3296268a22b26eb832a8aa86405e9a6ba83915cfaf84a1b0b7157b0102c368f372717))))))))
(br 145
(br 125
(br 112
(k 8 12 0x54d32334cde5aabc37550701c651d8bd19787e69b05643f5d05c370701c9823a7d9a7d20a030f17706b3d06828b5bd38838f8036509e27b4c3c0cdc4d01a063b8fc1595760403cfd02522c869922ca2c34291948e1a5ea9e09f1e1a059489e4703c13241ba602c3cc0b472e83e21ea36860170565cf01406410dd953c3b081dbb300c0d05e165472b0142902902161e6709c20587f9fd9cc0f1d992376555bd0ca167d0ee2c9203cc2c0357c447c20a1181a0b88763874c1aca2e059cc08e041acbc28e06c46d2014ea76272f0f509)
(br 117
(k 7 11 0x185c48a192f4e21707aa689a530371516bf9387982d5315d283ad4e12372d5301a6e0f5270f012d04430f3150dc3ca3757f2703d3403fdfdc20f9b0a582401b08710501f0a0809992d113b)
(k 8 12 0x25d7a5c048788b5c4e42de90251c26829582d4b0760f7faf0560aae4e7482c2b048282d4b11c242686574ac0c738c82d937f270323886ac82b450c875d3968343cf47f3708b7a4b0e40fe971091f070143fa3a1896320c9fc5c3f8b87a8fe3f83864dc052580d0f5701ac3664151c4b537114c374b19096901f4a1f11d940ee9e729a7f5d01c0ad05c40c0300df446326e11d9426505c4e4650e2fa23370f0981)))
(br 174
(br 76
(br 159
(k 8 12 0x4726dc87e0e01d4c8e3643c32573e29935d2079580a57a5c042b710dd16963ee0657c9b721585a220caf9341f4c7701f711d34b07fe0fd4783848fe478fc8f3d5b03ee229b028208272477f2f496266751c6425804e48e9a1646f4a472581fd787d4ffc1fb78cb80adc883befb24811f7015031e1e613dcfed5ee11dd03668e5c8ef6a0ff7d921f7e11debef43b97fabc773d07fe56af4b9f90207dc9a44df47958fa8085a7b0ffc7a27d8ae3e043dc7848017b0077ca7cb437151)
(br 181
(k 7 10 0x12258247c1cc15c8243fa38ac7c2d84a0c084743064ae7c04ad8325b3fa393e1f2b911bc3f0b2de0207d40705dcc1005be042c8f2df01c14303d067081fe473fb3cb2958a71bc78e6791f50951)
(k 7 12 0x11d0216cf85a9ca6c8812a2409447d0e4b6bf222896891005ec6e23a615eb20e02c474e2d9bc0882d348944042448944043911ca21f38228969d24d244474c20c08b20e0056e44a2133e22a02423b78247c1c11c7dbc9e11c7c82130223cf822af94a154d390256c4d0ca3c88724d08e984087e4dd3e654f69801432d03fc81054ca02f2120b48e2a650f9519d)))
(br 62
(br 71
(k 7 11 0x6c9d3e0364ebeaa05a1a829f0b4364e26e9a587f0111e7da607f96ba07b9c5643d87f89a9fe02a28601fe615b5f13d1c1b036befe1927077821f8dc0236d34d9101fae8dc6da6b6698e637008d9384d9d2787a0fb808466e368f024e86e591374ee4af2a83827ace83d1c5d1badc08b613934ff4c92bc8e3f451790109)
(br 106
(k 7 11 0x6c9e2d07d44612034a70140a783cd3b243cac0ca78b43ec9f03e041587c890207a1a8bfb87b87f1da8a7c3b0f802377fb30dc917f03e7c6f879c4fe191f730fe02814fbc948b60c9c4191465c51716f9e101e920fc03be4b5b0b42b0f99af1721fef87e86a281b35d0e21e04ad8e6b33ca88815d5283603848fa680938706443781199d)
(k 8 12 0x820e0f96e042d15cf8bba617c9aa62b1fcb2489b9756c2f93644199f3b0ec0490ca4435d2d0765259aea68aab3399e675453c4f168a236090f2698ac35643f0682b9f813d09c28a196873a725ca39256022046c5ad3079a7712b370f7049091f1da7c0969ac85328aab8566009c5e4de7409036b2409bd98378102405e44b27c1f76f9f8d824371c67cadcca45927dc4020c81281711443228cb81281716f9e11dd024bb300401b134c13aa03f72c02409ecfb249116b4c07e9dd3dcacfebc15cfb4c2b910560e15ef83cc19d127555d0f)))
(br 69
(br 172
(k 7 12 0x1481f6290ec2ae592cdf4e9fad0efbe6fc13d0161fa6fbb8290adac791e7755090e27e08a713f3fb0ff02a9f601f63ea7e960a4fe04ef6609ca22a9d55370f6812a92f2c479027e7f625d9948713f1fce2aa6e07f036613aa816ef92e3c25a0b889681cbaf3d5d)
(k 8 12 0x159b81b4303cc1e02a3bbae86e151c5740a848dc1ba5b2d76e74c4d0ec242965ae8bf2238fb4cdc0a97a526e528e10f475d3f03d1b85cec543b598523e26946751f06445d1e8a647174adc43d4505c525d1b8f5444b14e8655cb2b41f41e09e82be117d54dc667c158781b7312a3e654ee09e811a38f852ca288514d0fa38a848079c6f47e7a2587ede5223b7c96ee268868f51cb5d04e517d09e7e3a4821e7a1c5753a9a4e8c84e51153f708e1fe38a081ee9d51230b69e470e2de2510f913781))
(br 83
(br 127
(k 5 9 0x11c3d2b0291153238ba56e20dc7aa62b4509c8e2e958c922698b50c5d2b51)
(br 157
(k 6 8 0x1929e2026484812ca07e36d3ad3dbf8aa1dc03929a34f559237d89e85b1b16d3c07d79c4acfd746f01f69ab66b9f54411a8a45141f9fb87b224e91b880f74e9fb83f6b1231937)
(k 8 12 0x1bc5609590a596ba7387cdc59054dc26deaee980fb07c8fb82eef8fb8d8372e9c91d3c5d2b06e21aea786e07ae95a886e2c8dc54192bc14e2bba67e0a87a0f35d174b60531f28f3f26955fc9c7f1a69a26ade881e0fea643fc5b26e89fb823adae886ffbe4e8a5c6440f11344e7fa3089c1e23ee650a43d5eae95a880829011e81c91c7c7ec241f522c7c40caa8fd8966faf03ec6f293f50bf55e6f09134328b7b590123d84a3ea0db4c7de444d13945545455328e23ef3a293702419269581b4b048ac9da615a88b67f03ed344751915d07)))
(br 112
(k 7 12 0x70ae8ba3e87bf59c220ba64c4d748f5f404e13e87989a6b87b86e0f3266f3a1b824a48f1faeb882d93268798ff22f71045a65932680a780232d74e66986c5a02861b8f44d0db05cc4d18594060440b05c4793280848a84f294e84985404ba5a008d8ba9dc14313e44e12e89a2bddc784a4ac010947)
(br 122
(k 7 10 0x24ce4a640adaf8762e9ca687f392d87d309c8fa04b0adaf8615f528ec7d01f35e7361394d150ac1eaf815011b8f6956c173b110d341d5174fc2b4912c19a5185c24e85695c4dc3c0a8f4a570b887837048a856093d5b13cba0883c9e02fe07ddbc360fa770412324987afad14d47)
(k 8 12 0x7482a1feb90484db95d14c92b914c9a1fe3e1c4dc150117411268a8710c9b8047dc3fc07faf936e74c1594d842b450ccf824d757c9922e4c474c0f5164c321593a0fb474d1f070dc5d3f0ba1e15014f8ee0e48e26b78a789a5a0a83f4d2c2eb895868ba14958011ba6bb996478fc046e26c58f52c770dc3f51e120e09e698aa686e327f037e10f74e87abae2720047eba279bad89a1487e3d5d712b8141)))))))
(br 181
(br 62
(br 173
(k 6 9 0x4b1dc014b094964e0e10c17052f0578602a207a83609e7012760f5990084ca79de0c88fe37810b25ea4e8361eae2588e2bc3710368605519f)
(br 151
(k 5 8 0x572251170764715c885325d32561f3e0ec2f24dc4b70d450c0b09)
(k 8 13 0x265c712465d4d2c1b10dc70c0ccf8130221825442c2393e972e0a09ca260c88b84b530b5827fe0db070c1c1f106ad3a586b788021fae8d8b25ea2c986288580e0a19022f06cfc812f51643421a3e08285106e445c06cfc1ac1910f6041407ce086d021ff05dc2d0fc1f7591b4b071bc49f28ae84b8d9f923823881f2e1ab2258164602875eb6612c4e05a884a4b914f8b824810feb625a3c882dc31fc2d442b238472587ab8a62b09e1e8ee21684f2d0b519f430a25fe0fd2c4b430f41fa259f87bcb81a8110c973eae450573)))
(br 76
(br 112
(k 7 13 0x132e41bec781f97ab05c48f0725f2407d63df5d205eae2017907acb97e1800e0a191e23090b2043f60a1806a5d0d225ea35e5cac06d988e17736f1204263c2f8e09182e792f0502c5e1184846f21f8bd03920bd03661ebc8387e2047f1e1f54720448c787d51dae3f61fde9823f17056f)
(k 7 12 0x5f04ad85bd22d9dc960908aa60ca3832563e0e11c571e1f8dd2c01e7ce3c96a60c871a708cdc242c0f3258fe8e0a298ac5d0f4bfeb90faf7ad80e0c8f87a1926f7a3b7c08a66b9582b0f570868e1783ee02cb4bd0d4cc32b7101e56333e0333a27bfa380ffa5b0c0a5ea02a781115028488e3f81217155f6f5b0430fc32b09e2b0f044be5b835391))
(br 69
(k 8 12 0xf230c3d50c3e4b8641587a8b8e60a619861ea867e39d7e44311c266413848f88b990f9780f5170561ea8639829f8925102b3a1f4705404cca39de0c888b1f1fc23c8ae83f913723c24fec1e8f87a5d0bc966e7e0af226e229ee0d98913779070ef43471ccac3b158de5f488ac1fb9a187ab89115bc81e0e3054c8e2b437100a560388e0b2230c3d4150b60dcd0d44258acdec1e110cfec667c43028ca6f11583e64febb780565c13d12c0fdbecc1c0dc781f54d11b7bc9b99225f25bc9623d346f3d05ff667e0aba0591e233c9b81f232a687a231f470981)
(k 8 14 0x2b8864b1903d43e08c2411c7b0c16860205ee60a619c27307aa79de2dbe89c6c5d07a96986052b433f5107f6f011fcfc4f0046c5686164ba7f3f05047722688c04264415a181fb9a1ab84715a1b881f1f8bc142b07ee607a9797a9063686a23842296333e1be5c259b8c8e64b92d750c0de8e9a3f5d0506e3e11c6f1e1b91a684c081b11c4ede2d158c31b0f42f53f6fdf9b31bcee811640cb7ae8dcac8f093fb11daa4555856475f1107))))
(br 188
(br 76
(br 166
(k 7 8 0x4fa442887abb9226940a591660c895ec1690ae7d02f2488ac22c8e086f916916383027a37874a0a8979a6c11ffc2f5c17110c512da7dd7b48de35d784724d2ab81f56f13a2f5c18f3718109)
(br 198
(k 7 9 0x1a45e4f87d4b2027b36005453e3884f2cce80c88020fa9bc0bc860b8c89a43f70588f72125843eae30234a24239453c41e73a1b978084807ad78fc390f45eb60322578fc0f31780a884dd73a88901226e42dc7c97afe9856519f17)
(k 7 12 0x34c5c69dc82f5790485d04008485e463c05f4ee4179145045ec904220f5570242e5fa607cc8a58a22b047a4e9753a4694884d09158dfe6f52d518f0573e15c88563c85cb54515f40908a573e0b93a57b90fdc3fc74efec8bc07ae485e274c391f56e457d544b0b45fd39b2193e3ba89d3a62e2d874c49040573a6006e42fbeba5060444be85a650f951090b)))
(br 69
(k 8 12 0x3207a8b8be2d97848375b054825f3b03cac1b9f81205c147913a43c9dc7a09050256d3421858ae3d1c55e120a8ed20bd46e095b0dcac3719407fce8f84a3c0807f49d8790f0ca388a190dc7a1e573e3882d15be82b7d450f705a2b7d05a2b7d4555081b13043d5e471091f46175176f1027a11e04242c3b8de246c705e43d46960983027a076ffee207a8eebc172f11e04492751caf2dc1090551)
(k 7 13 0x1586e6c279c89eb62b170df7237808480dc13ce994d3902e4b591b8256c21858120a8ed21b8491f11cb6d63782cdc260437832be0b8f414ae7c1caf824c1fe2a1f2729a110140ff68af95e980489a2edfae16ccac2ea0163736378865a2b1701f1fb6f0584be8591b204f407ad795e5e81090551)))
(br 195
(br 76
(br 112
(k 7 11 0x38bc85c38e183eaab0c363d0c0bdf63c00801d50fa2beaa8b94ba1e19bf247105cbc3ff2a8436910dd2aae203d77e3c34df0b23eede17c585d2e27a0a07fcde7a21e49021a0017140ce96c549d1f090b)
(k 8 11 0x1c44b04cb9c84bd3a58256c7fe90121f1ba58209e848589674904f416042182296095b096430b12e25abc784def430547134591bad9aa612196a9b482e1c70d0c00bc8a617c55122dceb78b9284a6f103e52e1217d6c56aa2d91c57861288f2ea63c916121f8bb7a591e21a3d2c1f23887888f4b114f5bc0bc782e864a0b22298ac298ad85c4490865aa6086e2f21e8295878862f005f7c1af8860b9796a98050f2b459f))
(k 7 12 0xb60bbf8640906d0cc91e8247c05e48142e7e0dc5c13a1e486bdf378480a8807aa5cd87a0a2fc8b20f5af04b6f5907a9f8de022e1552c4b2f23caa0213224d8388f9e8281ea27f38ee1b03d52ebc0d87a9f86e6f011702e3d051244d0fa3a584b488f1e8483d096b1bc08228561e7a0a325466c51179f))
(br 171
(k 6 10 0x4b1507c44e2f74c2c8f13992de2bd6437570b8f30275947a58faa680200ae80eb2709b8c8ded203272be488fa729a2b0014ca68b5f544a52faac578f2755)
(k 8 10 0x4552c8baee3f95c0411e7c04d30ae7d6413aa9b8ca5802002a25fe3bd78c33f26cbae815af857c256aa809a65117c5627553719c904a0ca5ae855929a696bab20aebefe4511d5617d348a1fe7f60aede7e378ae06cc2b1a6febe0adf51756698ad1554dc1c5109c1b510f534d3e13ede9634c9cde4a5ea649a635d78652eb564708367f64faabd809222789ebf3ce158372202159467c3917f3c154dd33717)))))))
(br 154
(br 117
(k 7 12 0x2e6e1b848810d0b9b4110acf3722f109b8cf2b19e2ebe33c7dc5e9a7a4601f079a8ed34567b76008dc01cdccc37809aa68ef01c3c4044ebc9bafb18cf65078950907c4de0f98101e88dbc543fcf26a9a07f9e45b1c8253fb3c9af78461a928bc3c57c27f3d94354d0bd2f4f5f1af2e1e56058161fbe4f784a23210ee245b01aff607b7f88c7fc1705d7a1fe0e43fcfdce2ab6f72f1131)
(br 127
(k 7 9 0x779bdcda047121ff9e72085cc279bdcbcc444c90b8171f7324873c03b247c6a3080efa66c617a046a0953c0b12f7af98a980a792e4c9210848f3c2305dcdb427b282a4f5f088179f9d686e9e490f312b)
(br 157
(k 7 11 0x2b015390d7305772da0a994a44912473822101439cf35ca577de0c88d763e7a073121f008179ee6bb1ac2df7a2594a424730e4b624c49488cdc0247ddf2a4919ccf890fb1233f7a691213dbdcbc44e402c5e3e1208f7816c94f5313c1225f246f0bef5b08c2fc905f92071f00197c9ef2b31)
(k 8 11 0x1e83ca62bbb07b01391d9344ae0a9b1817af9c84f6b00eae12005961e27ca97a99de570a81e0f52f2b076535f2cc3d04caa68acd4490225e2f57c7d4d02d9e2212721783e29709531debe04823956f4d1c692952d3589310ec07dcc463139110039218928625e1541c31aae481f65f120023763070dcbc31250026e178940155cb0d77f247d4c0f515622278798811315d8726487a83ea2301cf1f2b21))))
(br 161
(br 181
(k 6 9 0x78ed044e9f0b21a17a9882f5af9f16484d40dccc5642084226619a0cd67cfe42c90bb800b798806213781)
(br 160
(k 6 11 0x1cc09f6bfde2a93ef809a68137c91be9f010d4c46c2f89c053e2bcd4c44098e48b202e7f20fba7d9a89a270ed7d54041dbc076351f590700735591be9835599f0dc37d38103)
(k 8 13 0x6421646e16d21b8177602d646e07a60080e7c1b1293e561d80b4d57884e6da6a620dc37bb06e0265b798e486e1bb9812c11bdd808b798220aedbd3cc00a0cb9e8ad6fc915d4e09e9a7273ada799b9885816659c44f0485d3857be0fdf644227530c4cb0581fa60d3b89e94e772798e21a6fa607022c835591fe8121aacf38af354086dd86f608f86da63b0e73b770ec2c7d1b090573e3b34cd564090b2826aba06378945f025342c008fddbc35253fd012162506cb20480b7f38360ddc8940084a040ff356f7d3107)))
(br 105
(br 157
(br 167
(k 8 11 0x1cc20d384918370764827d323b915cc96b009017d0517ccd31f105609417d34c9c8e3c23008412b15e8212d371004d323bd10412e6061180f0f3bb0dc46011ff03c23db15d5edb7a0091e113491b980f373bc4e4129636f1bc5a60902941e16f0c914889a5bebc4f6987e009a79dbcd30884ab8581593f24122f844a664112f83f4c00a3c3194b7e486a470bef08c0b34c8e543c918d27a0894b79a6090a57d403ad014197)
(k 7 11 0x481aec6d34cef20cb9e9765d83f652de07fc45a64612ca19417068ab18233d82ee6da10b18d30fbb3d052236d056ec25ac3bdd88f3d324040537bbb180d4bc7814f22e4ef97c903b7948523b8055cd315ef8df07bb8c697296f035d1e4423c9186bb9071be9e623030635f34c3cc7fc3f0f0240b03f7b4e9403b698c4f6981f3ab82b04424796f4101c12e7d37137))
(br 181
(k 7 12 0x226207e0137b5d98e75f900bc80d9bcbc12bb5e0c672b20bd65cc6e38c7e7612421d8d45e0055dac3b090d0e4760f0ec42793515a3ea0d894ad6f7103c7b2ed625cec71112f0be2e2211c5e40ff38888162307d5bebc24c5046b01c422ed7978d90110bb862010ed5c3baf0927)
(br 169
(k 7 11 0x3718863de0041ad6038dee22ec1e3c15d1590e3ce0081ae2726e0358d76760ed7c391d958479bc4bde8e6a62822c8b3ce3f008c4bb1886216070fc6346ae2c854663684d79385d849d826e89198d76d60d546396d03f11a3bb59022e20739dac6d39370445607fcd69ebe3531d3)
(br 160
(k 6 10 0x1c57210f1034771ba3cde0e0d802de4e0e43c5d95d35f037270f0de54cc0c22a9ba600cf202210ba020091f5eb20e2e82ab21a13ecf6020e455ac234781e151baf314135)
(k 8 12 0xbd0798d40282425db484d3d13425762c9742b0103d3000a09d80a80a09c9581374c82d6388bc177a762bc8c6b57abca8012bc5ee282721234d341c80872d90e5bdef42b5c4052ad6826a621b84e048e45784ca812330b2af0f2b010023d5d1b564d5040c41026f437049cdd80917a54777a07f8fabe1043cac040592ae2d72380b5f01416b135a600894164f70ded76679013ce1d8ce2ad67daf41353107)))))
(br 98
(br 217
(br 117
(k 7 10 0x1645c0f5b63e225050da2a591d8b9183b410ec5c0f9e97604d122e4d9e0e060d41d0217bb03c008f4d481004d5ac544a9e8047c368cc1e6a1f02e0d35155906d41aca54ef0f355d63)
(k 8 12 0x106528bb6823b18048a9c8d73d04342e5f4d4069ab3827b8a9a8ae0c76198ac9c06c1dab84ca81803379ab1aec7c1c05cd4121ea028090b9a91e780e39ccc23351702e4612dad21a85601cbcc1a448b9ad982e5f1582404115ad072f3068ce2e6a720f88e149c9b6761236835b6f783904093246d1b0f505adb6f078907e6360db18126f17c46c1c7cd654c40a41ac90f59d1c8ef4719d124a8eacf9def01c16030f93512a2a14989ce0863791dd742b48c527262de0465e68e0b9a80f535330d6a715528c4e42914c2c3523950906272332b81))
(br 203
(k 8 12 0x350d58c2e1d89ca43409ee2b066a3b0ac9c13d8d767635012061bb1ca8f8380a171326b9e00e120079c5cd5b5a40bd981e1c664ed3c00e3e8e07fe64ec240fd980ab6c48030d8a8fed9b7326b2a62198099d198696607a85674662e02c0e00dbc0309531f199b6ef00c123e6b2a0443c0f2b03ff32ef448063ea69f0213cec83350c6545d9d8d41a9e4c6541c19831356d95046033718a7c0836b5da9ce13ddb4d45408cdccc7fc3100617b6bb3b17d3)
(br 210
(k 8 11 0xbb0d4a40d88cd58c03d40b2a6a0e444953b4114c13ca424e42cca4c90db5a361eb2a6b12620480d06e54d4c40373cd41e654d4c415a42081879353101a7639196621e72d2a021c9ac34d58f4c324c40b092308d92208180862029e8626311bc9a607963c8ba06ee03d5e456e488e3929310e2461c48cbf4253c1880d4c5a83e5bcc93cf78524485849a83684d28734f3139004230918cf43531d3950520b6488c079e2edd872d3630d81)
(k 8 11 0xec0ff998559e6a0523fe22721d9f45618d766a3e0e0ac44953b00795351f07d093901f237b96ca9ac49881f20493c3e8953224890f9112fa0f96f01c230b0935112fa049bc09bb018828931113900c0e1f006228257020b8241a82881049c8d48f3c08e542411f386b122eda2381220444bce407cd988961953531691121e60380e0647b1c980306c086a4084a2e3fed61a86203810151ff3b2d4aa6a2e160d4c57637b1c4b0803e79a82a720299e0e1e561881e060ec2c72891701662038111d3))))
(br 91
(br 210
(k 8 12 0x427903623690928c53264ad3c5f3bd1c0dcf95a498842109e8241a5dc26ec00cf8cb3b9590818568d8bc7c12093de8e6a279b2ef492b31050043ca3cf8844732436be62c61a87227a4af8474f4aa08cf3659f12a66b87feeb57cc95908be0854ccc492b0315f4919e5a5383359f2934c77989c84f31024cfa45dd28c4440900f4c0364a78a7032ef24854c03ef643104a0a7800c782c14013c8c6df93de8e0ee0ae63c8248c07a90814a42f003724627e4988d72103c42f3d74107d3e31d9032b81)
(br 196
(k 8 11 0x37c085e81292058c690d7d23982ce9158469c8e042411c735395ec88e1195a0c081803010567b3e398f43d2e81806539184c08cf5d8e9a723096905024491b23ca76f08ce61fb856474e067485c094e25058d6365206ee58c1a96823a61b2bca735abc175a1212764cb412b053133c93094df9ea6471bc8e8206272be0b4139ea6fa00cc6df600412662dd900c03050f10dc127d1b25b0669b5c98d3390be60f1d3330247d419a96e7f483660d04a4279269c36620d9677a4181ff1f7da7032b07)
(k 8 12 0x1b4f0ad24c40221646121bae4496f0242cc46fde8043b80d7f8775d5fd0448c0e0401c08165693c6cc46dc18a63b95a792484a440818de8f3103b030df499e1f0da990b185187c6a5a33e934d3e3527ccc0fd178943c4d31dd3e04635d8c43b90818fa980977d19de9240a7a393e679193e520923ef3e81103be826f90818ef13c37b29262560a2ec07a617c9046c421886e77032b09ef5e5daa86e427e2991c577ea018a4471a98928530ffbe966621e9dc6ec6bb1f12421698b7a45f18c6a5aa61250602352bcf07)))
(br 196
(br 77
(k 8 13 0x14cf8ba4a80c081831c9907b63185e535b3e11e741187a998e605e42306b230569006160451c562ec44e48e0424bb01376038107a8a48101eaee8203f5040c0f51cdcb1868351b00aa09ca7cac16d6a54d4af1a95a721d8e65424141c919e46503810ac04c49d87a859822735b46598e434391dca93e2d104bb0ff889c856093b4f293106a3b0d3b86b6f159483540868d681295d0dec63b94808351c8eeec0103148485214e58352f32bd67475a17a8b5f391da787d5f953107)
(k 8 12 0xd456179466a06bb3152795a086516a9c498803d41313d266066654f895315c083be92ec3b3153693a4678284a17b79e4a44f310158c03fdb2666a06a60ab3c5f4905c41054f2cc05cf332b9f06a121a82a869acf818763531224761daf8069aa7c7dd12a6c6006ca0188a989f652b03509230358c06670206a89654ea9867cfb2959461b8ff86a1f35ccf9980631318a311bb3b17d3))
(k 7 10 0x1c08b9cf171762e761a666be6a27ccd241aa042c9ae999862d33be906d17d300702171b5761ea19b1a49383114928bb678b89e11310b0a4810b2077c0c9f1486a814f818c4140d82807dc3e4ce7c0c40c489e3d8d4c310ce7c310f534d3e2e2080667022089c4f9f292b)))))))))))

set_option maxHeartbeats 0 in
theorem closed2 : ClosedState 279 (0x1020000500040000000000000000000000000000, 0x259648a08000000000000000000000000000000) :=
  (br 139
(br 105
(br 103
(br 102
(k 7 9 0xff41e208413328e0f1460fa7f90eb3b5a1146ee3b9a20f7e2aacd2c6c99519a26897c8f908924700eab0e0721fece99519084ba871af8be5241887884602ca078b69360f309efa21e2ea37d86baff1a1cff40d628125257d1994f)
(br 112
(k 6 12 0x11c2d35c2b0ff0a3b6a645481f5cd7470dc12324e51a83aa9460ca78d73296ffa5187e6b41e6b82f467a518327fd4f0bd175)
(br 97
(k 6 11 0x1871c8e07f6c40d1bac81a321684962068dd640d190b424215b9140ea37fd1fb03edc2a3084be42c0907d46427aea438565f4f512b8c6d1f4f)
(k 8 11 0x620d8b40bafa78688e03edd4757fd1fb6d848094728c0b3501f65096439237fd1fb033a21612ea421420a1683885d475128bcd3c368314f767750953f6431c3564b74f284a66714021d9b36107987802787446fb0f34717c1e69f3203cd3c70879a3b681e2d71b366c20561fe05ec8bcc4d23961c1f871c471680987264b43fcd7024430ec20127a520ffb5c1ff0e5f2017b20242ee4c43d690afa104c39ca6e6c8bdcb41c04bfe85ee628d47e6b4a102453b2190b35c3c0f05ef5a09293d21d1751f))))
(br 152
(br 183
(k 6 9 0x4b094c40dc7b0c2b9ff9525e6134b170ab86250e257e706a58381f923046ab1e388bc5507c30e213e718ba27fa96120a4cc0faa84ae3e61487fa1e3e334b21)
(br 171
(k 8 15 0x1e65e39c79521fa3083cc7370a0b8828710b8aa0f1e210ee0fd087e8ca1f7118aca1f8f057b19c13008fc8a707e808a484e1399563c1fdcc38abc3ccd1413087e95e71a71244d9c0da1e7bf42715783fdf2a898fc8af278799c20ff475fb05231ed6a4e80e3f63e1dc14c50700f8a9d1780838be8169ca594fe002aa0e2aa5c6c4f0c7b5a81e0fd247e56a260534e423e2092429477f164073f1b4925ea20978492ff53948da49c51d421479d654b)
(k 8 13 0x23292ff1eb28e71701c2e02fe0b994050bd41c2f6ab205c525e0dc080e1c81c6decc40591f52b94a59080f9fd5ca41471bf8b89625e68b42a92f0c6c4dcc2c8386204d5c1c94098c8b213174b0b24b3d95d3c5a0a164e696421a2dc0e0203ab80a213d011a594908520a5983d3852148f4140eca339b42592b8ed406a58c37d068383f606bd82b2ac84213c34520a13d5c1dfc149783f43c7852070581310aa2f2fcee467b0fd2c141b1240f3f4bc313a1)))
(br 110
(k 7 12 0x194421896a6e33eccbe5a65c503c26079886dcf3a8626783856421f6a03fc9795be87b28e8da650daa3610843cc3c9c2b0ffab5a10fc6e3633c1c5e122b7d0641fab84e6783bfead68433638d86e576630942090f3871b39e5a3a8ab04b3f914ceebb085ee1e61e2edb25e6cab8bb3729cf211f)
(br 124
(k 7 10 0xa39233db484c52884a36a673ed564330743c618faaaa2276d3709c61b6a8898ce19b684e1e62278fa2728878122f71e8510915a06ed1d8eca09ccc139f5b4bdc1e954cf6407bedd88e7dc71f)
(br 145
(k 7 13 0xd082c56707e40bdd05ec92cf6ab2288ae67c536c9e035044e03827159c0903878fc8092303cf58f6a6e31c3404e381c744e07a8898be2597c342f164b54f0d1d13c9c070186605fc291e85c0709d098e3d118698e3d07302155fe7148c2594651981e868295a11a7cd87a0e27a8ea6e125ee14302060f46f8b363148c243d2a83ec9022903e702079d191f)
(br 75
(br 180
(k 8 13 0x1993b023fb8ac7c264c4ca9e0f638e8c27506f7e1e78a3888e1fe13c74be1a97c2dbcc11f3c43fc477117c214713c3cdac5f13c3cc2b13c34d92147df1ff00a0b21c340b81364851f443110d180ff750e8de675b32f8394633034621887dbf887282b7a97a81335868f66237ac087b8dfe1d0e20731e50799787a08662758a13bf60be5a33a497281ef6feeb5164236528dfc179ac8c397b0bd77cc439374f27)
(br 187
(k 7 10 0x3219968cf32b1c743798e8ccd147412b0621f1fd0c81fd41cf2046a1f7516668a3b3d043e66423f8866c72f394da6a08e8216494081fe4f3a2d4dc6265c509046820e8821f6fe2115044e1ee08a05411391b1cbc119898e2337c54f)
(k 8 14 0x131fc341328424fc1786821179ff84a3ea0487ed09880d04ce925642084882561943ebfa6fd24909e81a13194fc538fcc70fda13104c2b03f4843471034421fa0709592d4563287e3e427af6206ed8e109e8125087d484fd2c07c302415b987b42165cc99a709810ac5a1f89f67ee2717d0952af1be552af0fd0584988310326d2c454d9e80f31fd26c1e6dfad12855f321242465081a3150a7b881410f0dc625a0e87c037451c660f412b1ac0d592058a6e70acc813fb314f0d63585a089c620e52c1d7285e28e52f983fee45e2d43cc9c7341810f64b5507098f)))
(br 68
(k 8 12 0x2043ee1fe15ad45ee40dd88e4f87412ec9c1ad08241c5ff9943e7a239d6ed0e4204c62822c84c199084f021ea1f14dc199e8650e62da065768247b8168109034649e3a0798162968a393bf8c71cefc4a4398ea78cc1d01c1a822393b142594c735cbe64a1cd43aea1b99843a0d998a3a0f34f1f1b07fc06475d6d43101fd573121cdc7e4411ff21c0919b56d084738ff64328231c249e618c8e8324efe10821470798123bbe1eb1d2c4f2758a12f6ca0c9bd46c9993c03d98cab875190fe8ce7443848ae326a63b640b648852d86086855cc737291f01)
(k 7 12 0x820e10ec21fa1c3ccbc0e0c61c7a421eaec9c0d4bdcf407887dd81ee3517c380d09408bf1d077c2f08fc703cfc35044e1e90a580fc0b143fc628799781fa10496ae61a8bc3f717d095e12628206c1202c5270821f01027def8d988f684171eb9a6c0ff68942af0f32641e7be1242460677fe7a0e8b23109a0866ad1f8709e0f16a081ead1fc757))))))))
(br 99
(br 133
(br 177
(k 7 11 0x1d7549a641cd243d43b9dbf9afc8123b13c77821302409c1098dc773b6f91f903f275cc8f84c993b57104438ea93550737c46131200f278a43a0888891390e286d6ed077cbb2aa582827e2c9a64ed6404b380e84ac87eec07e1216551b02898091d8fd8ae262d5328202fd895599c5593515)
(br 137
(k 7 10 0x73b802d38f83d44f3b29ad007160f83d47653426492c05aa80aaf84a66174e2e0580c77870223b9355073703f4e2307cb23f21461eaee4ff07ff59153536c1182c987fbdf0b1ff8910e1781e4ddc28d6454d4442f8837be4b0f515a2a0cc7e43f15a7376709)
(k 7 11 0x27c98662e1cd4e9e1205c047e13c248f1f816022f120b9da8817591d84f291f0bba71f03a222742164261fa32792437cfc4cee0fdd8e8492622a094445a78f83e3a6e0e279243b1769e3e521709e520f57306d4f1f03d40974e5ee6d4f1f8ba103a3e0e84ff89490f50937a24d39d8483fad12c44a484c983a5607e42a9e1d1f055891b0888933a781ff894901333721)))
(br 112
(k 6 11 0x9f12691265e2bb70aa11e1f2d9330b12667871227425a4d40abe8371502a090193b70cbd66389012217d12c9c259c4270da4e4c51c913326c9b2060a87fa8b4fc33144f3927933b)
(br 140
(k 7 11 0x129208cd415490ac3f7601713264e478fc0b896136a0fbb410d0370b2f026ec2b494ad068242e24d4c49b13cdc4b0d033170aa020b09894918c2e110ddd8ad310483fe2e06eec4658aa869a908535f17e12aa8345537171be16131205434a7118b20f50d1706d5a0d3128ca31fb09350546e08eb4c4e43708c4fad1b9885c010b821754b9b3bc5)
(br 91
(k 8 12 0x1205e6151fbb54e82796389d8681a0ea28b7189a41a82e26e17993c8920c98620247ecbdc048721a3f76a0355ca13fd18c3a3ea34835c4dc7eec098c6e4091bd380a8987a80f53303d4ac841ba86fcbf0f30243d4c624310681e60f52f026bf21b9f9421a960fc8c425040d0486e31bf1f512563a925b94626ad0ae9e658985e63421183b1fe08cbcd7d4179ab8f9b89e2f70c44f572f300e4f1fbb0d9f)
(br 154
(br 77
(k 6 9 0xbcc6843b83cd96e1a8e848ee049f9623f3106abb1fb1dac8683b83cd9761aae4d936fa4dcb855395d86e5831a14d8593b5b81535010d23)
(k 8 13 0xa9722f2e45e3a1182c532f893117e2f310bc17145f8fbae4932f9f03412048be25e6202524fc1baaaef241baa919085f8beb4c4593b87c3a21124c424c7164ef763b821c50eacaa8680e132ed5a6263aec355c49031c53b8fac987707550c40f8e6e0348489014bcc48ed404a486a1a0e43407a97afc1292620aeec0ab6dd4d40d0dc2524745098912d90d1b276ae4d889bf17989180d3b37c50340db11461ab20bcc4311187ecae1a37ad9f7f3))
(br 77
(k 7 11 0x3b8ee0d03849360123f76a0abae8c34e40d814344e848155fb1fd86b49aa7c0d5a4599f171633e17d53c663e816c41e6c074d58adfa0bf4ee0e3bb4b147ec241f28ca33ac2b6a3f649e59c92633a081593693506fb21c3ff164cec35c4592784f9371164521e2225661e2930fdd9962f3518b51dba8639e3a32ad4778a6a12ec462131972619716fc054b299fa1)
(k 7 10 0x3f2ea068a8e836bad3cc767c091945ccb86fd4171150d390d22e4e99e678fcd08e8096903db85b8fd84882e101ceeebd604a7e45707150dbb0050d410acc75f1d02abe008fa93807dc4df92cb90969490ef76490343a51afcbb1c924be24c4369c8b75f49271121dbb0dce402df80a5e50a5805259f88c2525a42f2581a721b5d69e6591d9f3fd)))))))
(br 93
(br 171
(br 119
(k 7 11 0xb8058685c84ec6799a087c3e995a4084aa0b93d101bbe3f153b5103c9e22ec269ea4f1170c92406a643e5c69e2043cd33464e0a9240f3946905bfb2f51a4769ea079c6212700a1f8097c82a223b0b6b06bd63bdb1d)
(br 113
(k 6 9 0x1a41a09881890e8787a8260e43ab213670cf2b1d0fb5072ddc53749c6e83d646e66898e8a8dd09f388add8965)
(br 115
(k 7 9 0x2365810f95b464ca04dfd368d207409e8f8c86928f383b32c9842173211ad41ea6eb2c08b80f50fd88cbcc1dccac88e111a451a300ea29e2eaca1a1336ab205e76a1f1dba9e83e0de79e7541b56d1d)
(k 8 14 0xc51ff1441ffc51503ff8a3e03a5ea5e60f98559c1ff144bce9cec5a8780227289d8c50b77fd27fbaa7a96e6e3e63e04ed44d84c658a3eda6281eeb83c7cd7078e89c0ffb48176e0bcc34ed45d400b15440c809398a3f2604fac1ff2f918444b530946dd0454450b775498aa8b29c96e076acfc13f384f325b8f82ca7a8ac0555b58a8e838b70ca262f323882e27ce5b8f9461f30f8eb48ad0bf38175932cc946191f07a1ea2c8a87c74840742eb20fb52dce507cc75ac6b1acfc59b713150747c23db8b7474f1650dbb))))
(br 189
(br 127
(k 8 13 0x8e758d8443db7076ea274387b25b38ec0d8c6d08b1e8f99eb53dcb714e963db10f43d4bad1fd3247a09918da5f50f9b8da7f4beb0469605e4a7cd81600f5c1e6b9fc1f5eb660fc2c8f03439fd81d0b2ec0c44010452ea41c1ea581a1e9784e97267583c52ad1f0020600c3958a7110f446370242408bc15f5b884ec64707c56bf1d01d160d0654f3eb079644c0e95a04f5ec36e09cc271b482561db53143a3eae0a4aa2f1f05fa422f20958292f717edf8e6291e86e048c2a9391e5e2a9083a47694b05)
(br 119
(k 6 8 0x20806e89da883249395d69e719320f321a32706411f58d81f211f582976608046444bf3b0140e13691d)
(k 8 13 0x62b386781628ff8262f3628f810b38e8ce3fe0e83c159ac342b1d67b516e7e612ca66415a786b2813c48a327510ebab3c5b83433660c8e88807fd84854c3c7eec376259c131b8783a02f96c95e78eb3867958e87da837e04ce259524408c9321a2881933bad6476d41e87cc340f9ba9b4743d428982e3179c0e5875baa886b28212907a8520f52cd175a5e6a3194bb291943d43436f583d474ad15c04d6038869c647cd4931982f31f032ea0bdc9eaea428b23a881e90ba8e9a86e0bdc84b7729be88672f5328f4e5378735d328e12c844b058bc53b)))
(br 183
(br 162
(k 8 12 0x52c2b1987e8810d230aa871f1b2aa8733c91be224087c6c4de29d94c0ed2f14c51f14e067d774630738a960093c3aa224875fcc5116aa4b2fde51f5126531f12a4ea530e593c5069def8236b40816aa1e97a8661f40866812f54fab385681b31fc66e75a07e81fb3ea64835cd36028a06b140f1d05ce507dc550ecfff7c352c26cec358ad7264f9fe04491d8db3e561769ee2f30d01e5fa0d1d628f892c53357)
(br 108
(k 6 11 0x249040544c8ae51d10fca3e0e24c083b0361a8845491ca0e722982e2883c99de28da3b088ae4d84db5ac032310e03570d9f)
(br 180
(k 6 12 0x2b83f491337434a4a7c4ebfc4f87d545ebf00e043317afc7f815fd1a466555f8ff035fefa05e3c160323025b4e1898a29f62cd9720b314132fd56aa83b581d0bbf82e0733e5)
(br 90
(k 5 8 0x7f1f32f8e97e5f0ebc5d9448033ff1fa8c99d902c533)
(k 8 13 0x176337494408fee23fb955c5ce50708c4c2d8603a288100c961ac625afcb709bda045c03b58ad071f03b9e498882e07755f27d407ab397aade043f838262f7f836a00d3b632de040c3b29c813ff71b890e3ff71ab8b8870d314022295c3b7f0d9b315020d0b27f0d7289b7b2371394408591ab8b90e5501fa55e51f5389141d3ec6e83b23459f53748b6a39e7c76aee513e761d7fc1314d20eb14690d1f303b5115c9c34359de28576b9f930343a02b26778a05e4e7cd2be248af3e0ebfdf8e5c5330e5671f3375b49f57812f54f)))))
(br 195
(br 162
(k 7 11 0x323e1968c0f532a58ca56518747eec0f43d43c53dd0ca4859b50a8191f30a8f8750aee91594e419041113aacda852191f1440d450f511594d4110443ca208c347a8b3e03c9c2f91d03e4cc1d117f)
(br 180
(k 6 9 0x1ae7caff3e9ada413396040c4f89a041ac604d021e8697a81a810b204570d3f051a5022042c8c81e5055230b0d191953e2fc7dccafe1af193e4a0fe7c0d0f51a46469331317)
(k 8 12 0xab29b199232298164b0f97182a26cf1707a0d1d0aa264e0a27c0a7a014a44fbd928b8190b394fe57050d03ee516b17e48058f9df832095a4cdec9f6b014bc4c2b88c1ea1e2105323b9e05c0a4e53034261a8b86475d40e9be1a0a3faec5c7f1911b5c10ae0a0ba5957923f816326315c14344fa04a43895e7c5c2bcf8d22582bf82a721a5ea5a83d4ca5aa667c0509c44d2ff829e0bf3e35470fe3e63fd18febe351d0c3136933cd12437982a086a49812254439c521c13c32dc220637988b66a7059f2b)))
(br 177
(br 207
(k 8 14 0x8e05d481470fc477e2b88c15ed67c3e3b1973ea239ba225fecb5a114bbdd67264d4473744595663fc9f3f87f1e97a8bf23d353b06a3e1fb2c471ee1a9d9483db7ed4d4452d774fece33acc288f9a64d4ed641799d9767f1f2ec6b6b5a9ee126d43e3b17e460dbdbf8c834a4c7ccd4926ca4cd2fe1ea0edfcc3b15c7a6a5e60ec266a3e60fccd59409ad59cca93d6092b36a0f5328179aeed55e7c2f34c994ec139a57c1dbf7f4f)
(br 63
(br 203
(k 6 9 0x24826593509e011d08bf80aeb00adc1327224b3055b9583a2b119f13e5e63fd982f6e13dfd8b160749e63d75353b)
(br 188
(k 6 10 0x2eb47fb102d5a1dd89e8396522c65458fd9be4ec459f019750a93cec21117f01032020d97e898058b98d3c692f50d2321d84c5dbc436162ea6a0ca58161b812159)
(k 8 13 0x15a328f6b0d576b200c6b1e92b180fd6b03f5646b2f50015503439586c1c6b4788a7a0dac8280fd6b0588b5507e80863dd228452b408d6bc564877c0103ee05b5554040b00e16aa1f76b191ae3c670364241193482e05c42de2064e449132f50f7049392f507007af72f51092aaaca58130b04c040587ddac640589887250642dac3f44582c044383b5c788f05a88d60bdd0bc168a193d00b2e4390492ce439580b07cd0ec67894732624afa7892412b2f501632636f10725ea0c858330e360acbd48b5d82575679ad7880b1914f740b456721597b)))
(br 87
(k 7 12 0xf42a0f2ff1483d4011e95c649f438aebe235e482a0f2b84c7a7e098f413190b4ff3250e4b478143ae88be422161f202cbf43ac5554fc0b64808ad11aa832f67a1557c47b2a9fab8520f50783a149c8ab5bfe81183216f6cb3d0468ae53f83f632020d47ecfe45cfab8520f5078722a02ecc6a00cd8cb59080543c99ae470e455940f532b)
(br 75
(k 7 12 0x3d53e13bf8087f8f6489632d66e8468a23f49dfc7b1959116023189632b20cb5b788e53f865ac7b0fef6be09dfdba194b592f51b2893b07cc77347f0c8f4478fdec3f64ef80f3f4b6b0fe0a02c7e9632b207b814230b09cfeecd55131b03f3ff250fc3ee160fd0977ce5cb165cadd0550fb85b58b12ff85ac8ca581ea0cb593e7f59811bab27f35210923a2494e244f1412b)
(k 7 12 0xe91c933b0921e1041454ca1464cecac07e23754b05e3c7c46908d2d1e1ee0382f1e1d744595f14b55394330e1e8af0e1577cae4b3f051b1550ea907476de20e8ecbd404cfc3e6968102a5f92f50b936133fbf03aea6a3627cbf7f010975e2078567d5c190ed5dac2b87cd2c658104c9f573fdf8fe65351b06a3a17baa4ef34079d9ba191fd3eae9632c08fe0f535215fd7f5)))))
(br 207
(k 6 9 0xc859ba19cbc91763e08f64327628cf82301075ac7efe365d833c53b1167cf405a88190b072dc4f3eb9f13)
(br 162
(k 6 10 0x18a993b4f8195680bf835e29da7c6b7f13f963d27c0415f14ecfe9f6baf11fd0644fb584e02fece00e96ae3155a568ca58663fd68db583a0d7aa961b19010a735d6d78026b193d1f)
(k 8 13 0x9f4b0398a27dac1c9f011fd00ed60380b398a27dac1cbd49f00803aa250ecbc3b0edfdcc54f8fe97f87f09cfb393e0edfdcc54f8fe97f93ece5ea628773ebfb9a1da7cc54f8a2c54f97fbfa98a9f67061288acf800cb8bf5ca20e3e566285f56b0f6b67c3b08e7c04008fd458a9f0fc3f9f8387602c52b67c7f57f40b8fd458a0acf83e63595cec4fb147ed60b8fc047a2afee1fca27e1a808a38a00827156b9f1fd2ff0260ec504e7d9c02cfd4456864fc1d8a04ed62aad9f1f1b))))))))
(br 87
(br 171
(br 115
(k 7 12 0xe441a319e0bdc2dd5f5c63a2598bb662cd98a718eb96841928d338a718ebd807770e464304c4ffca1a72e286d7d1ff8c767fe7e42b79464dd04797143dbeb8c75be40d0c8cb8a1b73c21751d4f50ac1906f2946722b797145ab7e8b5751fb3682f70b7b1d15)
(br 109
(k 7 12 0x28a12d7f4231fb192b41a77e51cb3f2228dbcbc675b5c4fe5d106e666d32be83233aef953d6240fdb944f377d0456e8272c39781a728dd3ca406da8b7b57b728dc56837ac5f25d99624ce2b4dedee419069cb5b920dedd4672a7d38a80abdcc83fe67e5c5)
(k 7 11 0x220e9e2ee0a8e82a30f24ad0085c48c81d671568e02f443787891ffc503ace278875dc2f06fc61be8c48ee525e67613d464e09eaa29e055468d947d4487b6fd0c842372fd02d921a2a3b761f47427a389c660d39a9f1131ec1b761bcd8e8a84e330d2fa5cb245474bc2ecca9edfa370144f11e5297f)))
(br 189
(br 115
(k 6 9 0x2f3046ec0ecbceb4ee07a868223b19b308fb6a312653338a22dd48717b90e2f72ffeb0bdcca6d10e219f92262dd43d47514cea6d01191d)
(br 119
(k 6 10 0x1d69e13f943c3f3d8dedd460f98eb2fd1d068640097b9ec6f6efee518d234938cceb59b94453c01029a4c734bfb8eab8e13fb8e89e1d332f06b0aebf6374b4f470056b0852d3c9c193329)
(br 125
(k 6 8 0x5180f34129a649c1bf59746522d6cc4f551a8a7b28e11113cbe429bfb89e7f75fb571c29e0f385fdcbc372dc6417b988843d47d0f05f2cae14f891d)
(k 8 13 0xaa6482c4721a71669f2632604073709c38038106f660e0be42cc71c0da631607e6cc6d8bad06a789e331d003d38c4dc318bcb3b834bcc19cccdc9924d3c2dc311094c9a7a7ac580e13c66bfe2797b9080f10c4da5f92f74f8b0eb6d4f19d36666fa209e2f3d100b263ffca0ffb456fae2dd3c664594cca385f9887a81a3d27fddd160a1df941e1f14ec116538b321e89ee195b8f98571999b31173208c333656c5b6a79d628f5c9334a8a7b28533a8f99b4ca1aeea3e633b68ca329b75c6d13eb4f30dbae9e5b8bdc3c6d191d9f))))
(br 177
(br 109
(k 7 13 0x197583c055b8a899eb0c9d619b5c11947a0fd80adf609938f454eb375ca2b5a394c4a40b64878409542c8c96323614865c221c44374587c988711413ad9400c46b51e1b074040a2a5614cbe6078ff852152f9dd3ac1e2a8aa28520f0af2839c09192c6484358743fe728e6321ee4997a247e44f52ced5ca3e62096a225ab96bcc8f51d154f)
(br 103
(k 6 9 0x39413ecf9784191be4bf257e52f3061c707d9a9842a306a323a15cbcc3f29eea07e189b979f28179dae080e5609c441e43660e559dfbab97982bd9f28fca7c9819c10646c424f99)
(k 8 12 0x8a9e15cbcc5313c1e19c71f313d94b53281f8e2a3a13dc9e4e03f75a293f30ebb5514f6513c1e01efeebfa2984f5757f7eb5713cbc2ff06c641e70a7c496e09a7984e5fe19078a8edd807946295b96e2b94a7b879a793899179f2843660a55dca5b97ba7a380f71907517cbfb87b85f2ae2f4f16e9e635d669f69e088be5164217cb1d1e36058d9550100444d21fdbe68a8ebf803346b5b31153052150cf2a3828c55077fcca560bcd4cca0667e56a4f57528d6a5aba946b57f151d35)))
(br 165
(k 8 12 0x1bbfdb80474663b1ad960bf6d65e3f80a58cb3d8a2193b6b23caa020e619c4aedd229fcdd3c28864f41a858bc4c3f9442f243f8642d1e0e3240f1e75ab41ea191985e685707067253f044501eec325b4758a6a1888b1beba1c0a0e72064444f0c9d83d4500464767cac0c91816fe05804393f5110e3f7b0fd5c57b1c785fa3fd68642cc409cc9443215aae16377f076295a658c8008fd87af660e58c8e8011e88c64ec368fd83af6377f9f1b0d489558ed441ca5ee819e2ab4f51415404757612dac4672189acd46408ab53c011903236051d7f21)
(br 81
(k 7 9 0x316aa568d2bb2fd570fe8721087748b924fb14457295e041b114ade51122cec840c1547d4aea217e91602710bf65fa01577f0faaa8a0cc5e656d9aec3f43faa80649aa8fa95aaf17ca0e2ccdd8b392cd16febb31)
(k 7 11 0xe509998151d07706d40a8cc77341d026d6e5331b007b7629c85fb33e2adcccc1056dc5303d42abf7760cc2a8a0af2b38ebd80a83d6ec74b70743dfc1588454211587916c529390361f221158eefe087a7c918e580eefca667e61981e33775bb1407cf96efe3bb6010c9e2d99d9fc4500f9a217f022d9909660f8bca665b821dd0ac428ae5c539ad))))))
(br 81
(br 183
(br 103
(k 8 14 0xaaa24527c3afe18874939f3748b8a27dfdba510f6628b9f6461440451310e8512f31b20ff2f30cd3d4ffc9b108669ea6c9799fa843be0851497147f2b83f26d0bdfc18a6dc48a57bfb5f51369e64991bd87f9b6b9f3fd0fe4e5117e4e51310e82528ab8293f56fd0b77162c24c9584a22fa4dfc24dfe7c3a0ab273e4d8aa8b88c9c7126f6772326d551434049880ffc9baa8801932717c663a07fccc1092c3e4d92f393c5e5)
(k 8 12 0x27d1c4e0541e3e6729b42a561b41ee2079b43e7421b4056e8b3e3a0894f503e53c716cc5e6192236f911302c5a71f931454a711b1cc59ccc44af9121e1a43d1c448a9cace72f3999ca4e922a406820f112ce0047454010bf4c47d79493042020d188aee803835047fc7f216e822a0228cdb88aac74983a80a08745514e420944499f471261e65f07938510118893ce662b97e2a718d85717e3aecbf038a8885511cd85e5707b70e25e57691d7f))
(br 171
(k 8 14 0x5ea0f56718a4f53f56f8bcc5447164015059cc417b687a89ea0d69ea1fea33f528f7c5474b5369ba452887c80ed1afe81a316fd0bd42a2f37e247ed3d596ec34a8833a087946ca11d943e5c64e07d8542f507d8bc9b5d8a87cb3c051382a17c63afe02f17ab6acda87b67065b4c420875440119037945a8fd96af6e55907ecf6e531153906665c503115331ba9eacb1208ece620f53f9120f6541003ba19728020a43cc3e5c6fe4e921521fe164463e326420029253f2909ca07a85e7ca926312508640c88c3e423e37f0dacfca4e0543e4152f3015752f3e502a4272a20543e49eae31d3b)
(br 177
(br 103
(br 75
(k 6 10 0x276b930d2d6550e51555cb001191c45d548cd109c6287fc98abdaf91e43988ab9621c321fa8f22d55ecc1114c48efc1d449584db594316aa02c049f6b8f0fe02461a4327f201594b)
(k 8 15 0xbdfc04d658a7c42f39f0bcd32d6ae0fe1fed9115624f32b8fccf83bba918750ff6caaa88237f2b938ca151d0aeaa233b85965a3092ae7fbf1fd160bd8a9f61fd97a885640f10bd5c55e4dfd422cf8743b8197eea5f27ca3524607f8748b2b8029e6b12242e07599f02a654f55124c8554e54cc3802cbb2adceed2fee7ea07ea3c93078bb857550891ff7bef11a49f71aabfbaf8929901646257fbf194af0449a4a644fa1dacbcc49b58936b2f528c6ccf89e4ebc6cc45389244959bfb285717b715446038c65c3d97e4bdc1e34247a932011f10aa96250f1578b21cc5b377b5))
(k 8 12 0x1476a3f219d6a823e60af1c322a27885ee1e0bdc3dc4a3042ab968a21d3d449bfb99ccb732f72dcfee676080ae74742ca13e5ee8e2716a5ab3854ac7425093a10f91297b8f60e8fd821510f912da87337c976a3f61fa9cf2d3d596ec51878677b5a8a346ca096d42f722c176b7e2ded57c693b9956f463afe01f93947cc3ed5643db2dcace622788641f3b59f05973a3728623dac832e56bb515391043ac3e7c05412b0670f9f09f674b40a0a38ca5772b74151901e6965f7f2749))
(k 8 14 0x3113396a3064547b26433963e60191f96b008fe837820ac974219676d9f1983236996ce622891411e58ccf9c8b73b85c742dd7d7e7b1d2f717db5fc9f1acaf8a15ca16bc50231fbad08c0436d095afe258cb5cf8c90be299649809427f12c65ae7d7f47f41ddfc04620ad4b648fb9960ed6118095a633e0164636c915c1f14fd4c5007d8fba5b2419076b9f04bc345aaa3c058d9180816058db24c59c1553fc0a0e1af640505918d83223c9c13b))))
(br 75
(br 171
(br 97
(br 113
(k 7 14 0x2bccc62ae5fe43fc130fcdcaf592b37437457284d7ec02d3dc9e23fad1c482afe203cc8a9e25ea72e28012fac48a75604df44f7272e2df88370082d1462acee863ca135fb7b0452ff651d87ebd31114dc3f3489ed8132f0368f05bd8b5cfdf11c48561f3150d08431d053ccbfe17ff7cc455371f918ebb75ac98a622a9bda833893b23c0a3def8c42f62a24bfc2f1365a1)
(k 7 13 0xacdb68159b371947db51b455ec304d61aa1055eed42b6d284dc8917d1dd82aa302b6af6098dfdd09afda6cb50f43d6840f504dfd47db50abdb69a82a760fc87cc07a8eded42da058337a2f500a8376621f816bf62fdbdb6c0b0d15e5))
(k 7 11 0x490f1244c7b2dcec059d85c17b9d8c9086639819902f3e53b05d4602c4633ca661883202350c794e4e50623f2153300505f2989d82654ef826f62365498902f70f32dd88e921a8ad172b46794549780204c7e7962524cd0428c3dfc078a8c3eeca306794cca37289632721da24ff253096ea410f102772a11d879a493807a92685ba2843d462449bf299831e539c5))
(br 177
(k 8 12 0x394fe3749d244988f037601c3f2d90df6f5054100ac6ab72c495a48780b29e25eef61653c72eec1587a4b280aafde58c7453707cc4f33d8ada81f3532d41e8265a30dc1f381165d6190a95dd89f51a58cb025adf85e37c16240073512f61f3152b492d4829932c54d474eb0c81b87f9a57c4e7586706d447fac82659eb16454320f1b12c0f0cc08d4843297e7c5f89124ca3a5672728e575d91247f06b4bb3190ff0ea3ab352d2567b33e125143224c9263cb1272a849c195081f27f71b0362b6a1a90cc822470af1ce5151d3b)
(k 7 10 0x6a01c62566583d2b10b69a81f3370151f92b6d3ac8919a39f1d04c7b0672cc4fe662f89c6d1d02a4e0ccf8d8071d2b1140eb6863963242724489c3a75854118d8216b4b199f374109ea28eb9fa1c53b)))
(k 8 15 0x463d37eb2dc64cb150dd7efe7583d42f715351d3144208704c4377f33144151d075fc0a866cc190a8ecf9d80aa380d132702f51fbb8131fb174f15ba8d96ec11329466632854371f90dfac75fc110a2a336e2b286fe2b68a207a997168ccc3e8d62b6a325f45a8fc908fd82f77d0abd8e9a82a03f5e8fc97984d6e2a3a4490413276d08e82239385ea6397b142a3aca920bcd2432a4939443b8bcf966405ec2ca92151d3b09db)))))))
(br 133
(br 99
(br 159
(br 137
(k 6 10 0x49a5887071be124b736d0256e4b2e41f3417d54df430480b2c0a2a8241c3664c7d4cf554b03)
(br 112
(k 7 9 0x13386009725e6185f534e2a0288b29c30051e008fa81c9801e79a92c031a8c96fd4b2180952548a80a07dd5a9329c3cf2f8300c54829784994e181417ad699e3ee0bd5c5bf2606860e75a9e5b093f)
(k 8 14 0xa4380b762ec940abf26a1bf760a120267e870232f4e520520597a7a904c5705bb2f02f8acb0e5e9d7696087cf1f74980b5a18687cf590fcd4683eb07a7d9a8b9870283ccb94e1aa4bc4794897c3a921ee4241b34ebb973647d6a52c2f8c780be21fe7289bb75550dee0ff01ff139f730e1f83f43e78498957bb0503c478bc35437603f43eedf2678fecdf36a0931213c24487dc44a70c70a4cac6c8faa58b65cd6848223047dc56879355031f070aa0627b6aa4499789e1220a4d2c1ca90ea4f09bb0d27)))
(br 151
(br 177
(k 7 11 0x439a63144792580ba9094130d9e058a241c3cd31c980fd0903f4ee420db19526379d9a722403f6248735520a8eaa82c94504bdc1302489a3a74902409df1052dfc25aff94e1309153f154052f01f37167ca086389337718652a90987)
(k 8 12 0x3a1202986051f51870641f3986053f3a70155412e2d9386548280809c306c960a7ea21061da14b1439239a5bb99253a1805c4a1d69cca41fa59061b1539645a480e49b80fd2a4da7e9e2e4527389490567e3a12420245fa3a219461d792dc0b0e95a3befb6c484dc80b01b895bdc82d7c4c305ef92c25cc3b06f24f216f260fb82e0e8436a7b6d075a8608416224787e6fd385c48a70bb70929c5))
(br 155
(br 137
(k 6 11 0x240148c2410eb4db09e708305a1048ff9482bc8c2417047c0701e0c07110120314e7874156429ca71ff4f2900c4f36664a6b4ec0183fd8182e0ca50c08edc22521228893031f50737)
(k 8 11 0x1b43a3695a0e848a829c32b5260b9e278dc14a7d08060182d6808ad0dca60c4982adc930fc1e78962585286061d84a784f0e848a9fa88293bc98ac6a20ddc30cbe9ca47c0185fa03551f00caaa21292c3bc1a4c0c7d4dc00c535a9e20829891f4900c1fbbb702aaa3f0156f763a120e32cd4020909e5224a0eb44b1242f78329a1048090500e08f84f0ebc83a22279243a0afe096bfe9e20c7c3a520525fe14d3c18022194a7d689217b8e849d82aab9442fd569dc7d41c2f048ad83432903a761572c4f2fd014b3721))
(br 119
(k 8 12 0xee0e2c886522c9465112d06c454055b99868f249938f2820e96e3e0e0e87c843b00edd44dc3b08c140e828ecfc0ea7a83f20bcc87c3b1fa248776c1c0e9d80fd3bab882991247c3a460a60a643af2422ecbb1f9050057f909ea2e130fd41671d88207f8e88868487e64f0930314838f81e60fea41c0663515a9a704b04b3d49186a081ff54a78676ea236899b71f99244ff33add3f649c13c3477092316e1a09151d01)
(k 7 12 0x24ca42916c7c7717bcc90893296d9b49c6d0549f26a216cbddb20f98a8e82a010b2821f0702c2e4c9d87c840731211a3411d8bb08d776a11aec5505643e1a0221fa7902c0a4652028f84644e680d6714891ba2a366188952266a61c99bb050245d82844345b418f8386615434543b33c164c7383511335)))))
(br 115
(br 159
(k 7 11 0xb658c989632875d8ea0f324442901a38bb0512653862d852389323eb728f0e820e0727e60251f93387c3ada09761911cb70e3e6203c714783a388343a0adc085c8ca4c5694a040307834751)
(br 171
(k 7 13 0xd330ec843b4081a6312179a8c1e28dcc09c39a2179a13dc36a46266820ccc714289ded83b9939c17c144c081a06966d40fc86899fd045d82a2476a33a0188aba9da8802cc454be411a1cc59d056c0a9081c08c14849f92788bcc1ddc518bce7e49ea044bcd462a1a29c44764081c6c0591808c88e498544714338a8ce050bdcedd4156d5b1f)
(k 7 11 0x8b41ba9d90e18b16629897bc981094c5c1a386087c862c00a8a044c00a044dce74330233f33341146743e2d59a824488ea22a4043605419d164520d8c80541088a8f898820ce2433416f70173389046193341af126bb2906c640508878052b088a8f988680286a09440ad9d0415b38be5cc339180f4187a1315b)))
(br 119
(br 87
(k 8 12 0x1d6e6e03adc373406cc3659a92ceb70f330c431570456e52014c427e796e0ab3e6808686708ab96e5218822421ee6e1180d3e2338440aae13c1a22521214adc0e0f062818f18fd1041ecd4f512aea38461911c1e7260267dd46da16e825bc98108094e8a38821fb2498d151aeaddd41e62087dd938e60918e638567dca415139d41c3704a2808010d006841180848280222d7ec2f345a7dc04a450824041c0104a282a1e224580ea10162a230d01b71d)
(br 93
(k 7 10 0x120031f1093b21208090501ff15092662ced4451aebac6d5f2ec3cc27ec9d8ba11a90421f6d10f2702436af89e15638f980801a13989ea07e5bcd421fe638547cc24140a8497c4422c3fc151f3093b1d)
(k 8 13 0x66204210f470627ea570bdcc0266822a4cc1bd60466421e4e0fd43ca72a8967ee6078334113b39883a60d3866e6398783aa707ea3b6e138963ae63e6152668227670100173b39988b3b511b2be6caa4cc9c5f1ccb72df9c04cc74dd3c03cd4423e4d1c220f273b01f90508de4763e63a0ec3418aa4cd043b034321e4ece0ce0f4719ccd04459da885ea6caed5c492f01e601490785e676524e0f982a19bd1c64e028042c1e1ff085c63f0c9c61afe6e60887fa2f505bb0525eb163a9e1204b4f47410934f3b5105fd936aa53c36a79d8d94f0f275d)))
(br 103
(br 171
(br 167
(k 7 12 0x5e6228f6576f82b3816451900ace2707e8721ef54e5e615ebd9c0f364c58fa491645ed83224e38559c748b03fcce2fc597a805538ff85ea27ad397999c3405a28c8d92f3459b31236b649d253c0a8e89c3a9f8ea49d901e1c57885d429e1c71f5b)
(k 8 13 0x21f341fe1948c72b668db43d7877575593088190e6d0148c06ed9483b819b64630765b653a7948f89b65ef3221db4461dcb73a5e8990777570300b9363ab9dc05ec9b4fcdf028009faec8591948f909320300d2399db044126f53cb602216d2702cda05b6c7b37bb6918934702c54a43303f268e668a81a8857c718effb1602f30b89c719f19326d0a221d9232746403fc7f8407e43fd3c3eeb8e8e224bcdb6224cc89c76749007c8ff93cb61feea449146dc59483e616425c80c1ce7338ce5b1f30d151d))
(br 159
(k 7 9 0x10e6d1498c22c04ac0c01fb21ac607c88e074f6d27083030107e9e318079b071622d3db5440701db403ab84b598b01c040f140f89c948721cbc265ec0cac1c12b5b190e4c958368b430531)
(br 155
(k 7 12 0x758a10cc9212918e166201714426498806290100489c9314232b69c842f359894d7a97b88313808520501e280ffa783d2c0f0303f9c7576488ca484148098f9262bfe00f14493253cc43c47c070963e62b3164c843664c9c49ecb3544005bf2606218860631d924f3714439597c753c0a7150c019583829cb62988c52faa78921ead07a8a707fd3f1443ad29211f37)
(k 7 13 0x2008f80129319b81e19c7404342299892c508abfeaeda17fd243c1d3250f96218a524041907832020ff81e645116c59c490f2243e1d1ce0f2f359892cfb210c2c7fc053cdca704c7c99057a70fd7fcbcc7c3c6891c92bf20148a1e0163cca745331ac655c12816d62f5f219325762ce1a07c3c278084f1f6d0ea491f0fa10ac0b43375b31))))
(br 91
(k 8 12 0xa4c5247e840e5044e1d4f13c1dbb01cab21491f370dc3e4b028078a4829883a279c9241c240907c743716e82124e15956069580d891d1f491423a2a83b8e0c4bcc679b3bee67e74e1a0e67e61ccfcddc1a42279d03b9f9909b831733b8bcc671da12dc3a1207554007659a7e62f30ee3868f9987a9b2070c504029884f5f02a0803d91f50e01ec8ff9b39222ce662023e56548631f070ac02a7a081ff4f1f31139c803d910f722f00f64c4c733dd41c0250652630700a87638110f1e0a813be0a23c4b0e0482c7a91e12c38120a3f2628241902096d275b5d)
(br 87
(k 8 15 0x841899242e60a848e80d010214b40a381a3a0847ccc90db693b98295ba39764e3984d76b71d0949067375704c523110cdc2261c74521a02188ab0d2b80a4386ac8c79c0211bd966c48771c0d886261c3f3831f33150643881109f9c1d0b6b991224b15b42261f3c44a4b6b980b0fac9b1ca4620a9138e3a12661384e97eadcdc12014848931a11d16e1498883292103a39b6090248941adc0253423a01312ea04a39129e4e92148152b2dc07cb4f5d01c9d2b004846782a3a1ff9f50faa79b892b713fc0ff9fce8d61ff7bc509398b)
(k 5 7 0x9e923153ccc2ed3c9d740789f893a1049098a0131424772784306c573339d)))))))
(br 137
(br 127
(br 154
(br 99
(k 7 11 0xc4e6499b80ff010798d4311e43cc6a9ef6207997e023500c00e7918f2e71fe006310ff712fc3cc6a9ef5a0a7460dce77e3067fa6799423668c64ccf837f304662170ac6af332b22848c0d572dc2bafa8b874dc175103a6217994f02e6e0b9e6e4299e90c2ee61e834068f4ff72c4379310f5)
(k 7 11 0xa3a0f5569e81d3d2181c1ed6818cd36b28ce66809b4ec7303f63f26fb10c2c04753cdc1540cf4cd350b73be74f194cf3900c6276ce1a1e89705808f43403af80cad0085846790380edcdc030ac022e7383acef2e73a00a92bc8eb983d1d002ce7662089555f2b06af23d1d09e023d3b239b))
(br 112
(k 7 10 0x676ba459c2da0d2da6eca9e1cf3c931e857165ff3e6873e7142862b8b030e70247f8e69ff7e0187884b279330cadb67444b341e21f5b405931fdbf1c3069901e6862b6d0144bc39347104da02c3e64c1aac86e5210c5386050f583cf26c6e51b98438300a47261b9cefc67d45d39cc80ffa194a8e8434b6839a7fa1afe0c0b858da960593574f2d)
(br 189
(k 8 13 0x3ad9c766cba1d92402ac80a1ea02948e8f825f583d62cda1e61c0a2c818fece84e9d329b2cd369d867370da97363a9e0bf547831f03694bac1ebb63e36a7b2814c5852da9e763386d671b53e6c39948dc2904ebfe6397ea5c58527a3e3a0076e1d8b3384e07f4730f5cb12fad028e1d6d9dd709b2ea581c7379b122c659698d688145ce81d052596ac8078c59d88e6a29c7ec4b10d5c0465224d4c443732d2999)
(k 7 12 0x12c5c3d41481884369d8da3a9e075b5cf3a6e277ac0ba499a769e1a1386d2b9d0010318a79dae801ce9b8343b5d0db3a01aee09b2db368746c3a928773401df93b9e2e8db3a2a5626cdc374fad883b3683ace6eae19c34c306c0cdd360224875cd3c24efc793531015b740bc8812317f9645c219489e2e5ae60160e6225b9cd831070d80616b9a58ad03015d9971))))
(br 115
(br 171
(k 8 15 0x6975208e80fc8850fb625b387a86bdbb5330cc3a651b454670fa083ff6799c382d310a32d1fb3d8292d791536d9473578f8151720b8d0e0a5e414c48fd96daccb88411d14641409099f0e660c443b387aad4ccca6da8c3a3fae19c5a623fca4d0eca57a04523f334208d7ca62114d2c1714818750ab669c0eb9aa8531d3d067124617ba0dacba602aea3a03d5843175330d28e1565db1123f60fdd195c29792d5110e5f2ab07ecb57b0a5e4da2a4c8661a475d6d4b515e82b57b3c8aac802e7a099a348e8a5d4d32ac0ad6da3e578f65ee14815b42979315b)
(br 167
(k 8 14 0x49a1c336f72c80b459b1ba10a286899ad28d6493014f405232921ca30e9e87ad08f893573c88c0ffca7622115c2e4dfcc234d8970702ca403b7bb3c16b4290d0ea33930ecf22a8a198765343322c41a2e0ed96161ea1e88cae0abca2ee8cf1d8580ca10682a89690e210cc1700e173fb0ff05de5c6640524cae2e0287ab08651682a880b0f502c5f741526c0f51f3d044b1151991a2e980297ba09b46d4715a293d1be7905038a61dd46d330e6236d0ebbe7602bd88f43a088a057579155b)
(k 8 14 0x69833e6625063b2d19477a6a20062fa7ba0af1f594b0ec9301443063e534216802968b6f6043a7ba0e79d4b5e566d45b5a8795b7334c6fa8968f643829d9833abcadac9a6115e4b7045434cb6da462934cb606760148c65d0818f603d7b2c541b4148ccb03ad00a4608b7af6cb035901d90d6ad8a71d4a7be421082d0948f9e8e62900b2983430299a1f0d05094e181544b4173c833172fdd30f5)))
(br 103
(br 167
(br 136
(k 6 9 0x4583c411858530ee200c0a928b03d4030ec206e028b4f699265aa2019a607a9685ee8008aaccdc4f03d74d242300b127a932d45)
(k 8 11 0xd9252988b070b81852078721c698b8b60e0b86e2a49455f0dba69b07a2a22a4b399bd85d4f07f47a0aa1db517a62fad84f559ab845ad149e805298b1f6b1bba60f51166e458f8b42d5b2921c510b0706187712881e3425b05364a607d64c6487b8929b0f859ebaa29780a169c23ee1b29e7fe1282dd55c05018fac987fee1094370b750022d6f722c37011ff1509c061b85ecd381616c2ca48a69a84148c0f301684b6028ead90b45c743))
(k 8 12 0x17370aece01144b40b9e4dc740b9bb6dc8da284847c7912786a25a520022d557519c5abe03c38b14b6485b87076d057374b038574b03e58590a9edb81b0721efc040d740b8148c0610d3c4f0d29096465b818a4029196e061b8060520c847ca75c258e96e0613cb43e5236878ccd0812f4c5ada05e6dc9361705ada0a46668a1433709f86052d290b469a59a6862a07edf4b9301c52565b86e52869e06a23242f7204f5f4b9b26c5c8c43096569b908f9484b1502f6e294f03dd8b))
(br 99
(k 7 12 0x75a61645ce7741b454e5444f12c0aade68a22b4dd6c0edc4b12c4b736d015015b6e99ea20672ba2f74dce10c06cca14d8860914ad8e83cb7bc997e098711806659e415441985e2a2fba028a56cbf1a616054317c493752997a29c988620372c12dcbc83a6e188a4be1db50ddfcc25b980921b9c48b7091ddd490f5)
(k 7 11 0xe8125d57024bbba45025dbeea489629391ccb7090426e5d04ab84b0584ee9141ea2cc74c3d47c01454e416c048a9c80818ff849b7cd0e5b46d2243a1249ee91412424bf463a61ea0ab27ba0c43d40ff818a39b6fa64e842d3dd398b65)))))
(br 145
(br 127
(br 99
(br 164
(k 7 11 0x1e4520744ca0d5ca684239b0a27f4f0743c340479029cf27c1a894e570af0652790f2c4509c69c8ff57299928dfdcc4b0bf4e20f20d44fe52197b21e06ba07f1d5df5a798659d11c571d4f72ec0623ebb111c0b7129163421753d4962c76d761e6286c475fec8a5f0f13)
(k 8 13 0x14d8644829866183899290eaec146c9faec7a06bf2112a6991d04eec063c899b11308c062667764238903a281ee5701d75fccf07a87af8064dbfb80b125d8d90f035d1f550f25d00b880a118b81d1441817279ea20759ebe399768c5713cdcf326fe148021d0703a6e2fb9bc878bb0e83abbeb4f308c1d4f728faec4791e82c0a520083cc3cd18e8789978292e879012ed084e64731b81f50dd3dbd43dc3739804bc1ba7ab91eba0fd8ecf2571b94bf8e65d07b760a076845f73790a62e8df0ca5760e0f41c835da09c219c1f7be8f541d9030f4b))
(br 117
(br 91
(k 7 9 0x8605678c3130bf41f34430f42f13a314c7c532b1d0234b1920429d0a58288b4b0704d0eec110ca56f6118e20f33d81175167080a18270a6c3b233a0d79c22296679b23fd14f3cfdc26734ac1e629e7bfe93265d15503)
(k 7 11 0xfeb21a019b82b1d1300a89d49d8760a946029597f1c759d5c0e8f8464e89b284e32924759c650861a0dc8e6c4b191d1f30107476652847c19075bcc09b29763f4e11874766500c463f423fa37984603a7e7006ca3b1144b191d1f33d034030745c006d4ae3a259d86bf8430d01a881d4b12c1407422747f4430ff58760feceac93a3b15138b))
(br 93
(br 91
(k 6 8 0xcf0eaed3c21dd85fd130ec8d926812fe6867eca49b32629dce64ac2b2ef852607a8b2f7b566ba8bf7730ef84051119c5f9737999a1)
(k 8 13 0x796ffa1a72845094d39647c3d8b843c1792e847362a50b296a2faafd9026795b798c215a8d399e4707c81b575a103b6a2b32c52734d898c32f408ca56a260b34568a0ac138165195763e1d5bfc03259e53fc464092c16d6847f4f44528881c104d745f375739f380113c188601651126f30aee5cc2ba7902b343320ac15b9ac99a2b3203ae62b6a26132157317d5c742a8280cad159c3b014ac2f0f982860bf0c0a032b5119a2a293accd150d131d60f5790524b2f050b55f507a804a40fb9477c0c238fb88e27b94b43a18b))
(br 159
(k 5 7 0x1383d66fe2d60c2b1391c7c03d73cd9cd2b0f4909661e69481e14c58f40c4fa93b)
(br 165
(k 5 7 0x731f492a4ec0f80832118f9e82b2fd0f24923010ac79a173671d)
(k 8 12 0xb34185aa18f98e657a308ab20f50aaf845c707958e8575a8eb9c1d8cb4207e4755d843b453fb38259dd08074b0ed0dfe2c2b8ce0e9faac852020e2ed64e60a5a8ce0e9faac83a020eb9a1878020f01e564b40818576717004114bd40c07e81b0ca43c1cdd3c0163e63a0201d14f40e9edfc271601c741bbb0bdd26bb4f0f0a40f0f60452065d8a41c4f12cfabf225808f464dc0300f34008f464035d874143dc09a183d23058904c0e09a2c14bc1b808760ca49e81ea5914e86e61b808e6cb1bafc83997bacd24f43c08d240f5cb438b29a11f))))))
(br 119
(br 187
(br 97
(k 7 13 0x9b0c916372f284a4b54d9821b01d379a6e2a3e0546d9a5a8321b8ae68f9ad82fda87c341f37304149ecae1b6a27dbc83e3337e707811869ecbdc0586da85f0d0375516f24d81c5f79371f34f0feeae22c838e232f0cc3e61f60f88b1f127049b0c9b8f98ae98bf13dfdd5c07919a45fc72f07d98e50835a4a406dc8b9371f0430db5249e44b371f3152d)
(k 7 13 0x35028216a88f649d307c3313a79ceb6219e4b4198b6cc8109fce4ed35f05ee274f698f25a1e07b20063f0216e841186a7846072d410cc01bacffc1f25aa217d541603d3cf30c520a818b65c8bdb23f0219e3e3e6670ff93d48130ccecd042faa866148fe1b48495f03f3492d0fd300f4f6516a8e680699b38a2274f09d6c0a93866a2692da9))
(br 155
(k 7 10 0x6e5a2e83a5a5e2e817ad0960a8e8fa9b968384f09e965a820ed3c49d993cb544a927aec9c4b0f98070baadf9320f35f00e431f35f82abe5a1f1d0d2e405231d60f2dbb15486771421d8682255370f4b0300e431f30bd7c151f1dd3)
(br 99
(k 8 14 0x9b0b84b172a414340d7907911829782fa1070473603d241f35cd1b9876493cd0b487ea50afe806057048d2458919d8664f360a6d5f4c19a7a8ff20fd05452060557faff20a9f982a29031fb01fa5e279ac4557f41d0537faff20fd57a3007a61d3b0d130fc03d30527621b0ec4bb570d11c960eba0f35f65e2e407ce23d31e44b17690571db91482a060ebe838660ff0b6260580dc43cc19a8a38bebf198b94e178a4fd4e609dbe422ae965f97c151f1d0d37)
(k 7 12 0x2089e4e00cef4c06782608b9274c4c1a7356c0a8ee98520e8ba6c0e9e6e5d0665b412ec9da6ceae16ca2334454f371d06f11e4bd53cdf9c3313b38682626c74dc0ba6cdf9c3767697303fe8d88a0f3cd1f0340e9e6e33d3c51cd5d00ed189a081d134901c150337d30f))))
(br 117
(br 155
(br 91
(k 7 12 0x372d024c3072fd01ea509b848372fd2b0dc7c741302c240a4605e3e4b07218550884e1ea5e098384f72137607e87eeaa0b3540fdd6543b227554b03f65ee3b0ba266e7e37c4ce1345552ee404c7ef5c3a4b0703dc24dace8862a1e82f77b3f04e075ce899ed93f7555d0103)
(k 7 10 0x10c13ba0aa8812370127fa9224d45333a12d3cc1eb6a260eaa403d6e424074212c5c0b17848024b03dd00d9a2271c2a3a03c456a44d941d4cb5c03dd01c0a0a81a88bb0ece81d750742f0907ae7a482f0907a87e0497e8a9b898f863dc8e80b0903c45c0a460592c753f054264242c0fd9243fd2dd6e6a4366653c0915033b))
(br 151
(k 7 11 0x240594090f0121e512d0aaea0121e922d5f0242ee435d2c1612208285a2e02594090f04c6e5a5fa1684e24aa82c242d17b91d004a2ba8a8c2920484b7ff0147ecf594151e8161e979fe8868a1f8f774a25b520dc24248bcf48f12c17721b9784b284313017722f090fbb)
(k 7 10 0xb900d522e08e9c4b11dc952033708c53d49781c1db90b150151d7500e4ca9992d1723a030d22a890ff4675b7530d4a4804a7ad88dc9202524ec3d8fc38869b87a011b27ee7fa258065c0a92061e054070fc35c8020343cdc09b10543d0f3f03162093d0265e4b15a905e1e658da9d732ddbb2d5d)))
(k 8 14 0x16d480247c5a26dd0f51d0740240c3c4e03ca4090556ff0f012591c0c7d741d0ba131f0e87c583829669261fec87e8f41030f8103a960e828398247c1eb984ba90e9fe9689866b9ce83a5a090f0f569034491b9e89d4724849320ff44dba4e072d01db52d41c4c074241c4302c246e1689868780fa109c3a260dd56260e0dce4039b8ea88fc583e0e83c09652f026091f0141f090f690f5bb))))
(br 134
(br 127
(br 161
(k 7 12 0x7a784a07d30740ee686c17eae4774c4c02f4c4c152e9a6a157076b1f07ee2edc898a44115c741e0e5609804508355c1c7b00e13d3571ac1a6e16027a65d0f1e8bb96370263e06b3b4d5c0efc03d3cdc1a045b4bb0dc4c3f4e040b91303e9879583e8e06a6c06ab807099fae580e137bd31d35)
(br 175
(br 117
(k 8 12 0x6d6be58519785b7e811465a2d73c74d53dec463116f6372fd0bf47e1fbd8dee400a2c7fc8c1a8e8ca1a36a4a798650d0d4749363d61d9863a5cb0b5c07706bc1a1a97eda8d62fd08d73964bb0d260217c587b658e9a97f83b0d248b5351db1150171212b485b726f815725e40afc9c1a97f8e736bfb9fa83a3e0e82a76cec22faa841f7030eee75d642b1a82b92ae8352b13bd8be60707e06bb97461a8a32daf31d33970612f427b35054da563a0db7e761d33c79cd2b490f)
(k 7 11 0x1063902a6a0a958e835158ecd818efcee0c2b495d00e86da8a876136aa2f011dcd03cba0bf4766c0eab86a010d4bfc54731aac868d936758022a1a561947408c5fa3bd69e61ec7492b2175243e847c830d474069c85e2b1a8e85ce79a8c65dbf174be0cff40ed885e533205dcb3533efe0c370bc350f7a11d0f2d))
(br 189
(br 91
(k 7 12 0x264db3a1880a073d0f366ba34cc4575d2fd00e7a312ee5d183193e9832f3de4d4b60c4edf8ac3d9e58cb1050387d4125f3cb4999d351163e603f080eea3e3a19cac1d15e98932b9d00e6e5d00affe5d039e8fa4881292fc52373104e0b29c86072439c0818ba37164a6c96b074f)
(k 8 12 0x3a1ea5619d250602b2df8db0205f2eacf1d350d44e279de8807ab3b9852630743d62c3ac141ea3e0eb3cac3b0edf808562c83d474d53c4a31e60c1fd2740d1f0f5148e89b1b06a7b5836ce958ca6c87e751c17c98ac631f3b0da0f907adb9e560f999efc5faba9a69dcf350d4071f70bf407376fb1061ebb60fe964050f53d1f1dd705a8b4f01c1a8ebcd885a2ed18795d45c180e3145a7d680bc162c6b3a03a625ebf2d2999))
(br 91
(k 7 10 0x10627b9803810d4793fb0f98287a0ebd8035a0fa600e92836700e3e2b53e06ecdc1ba78f2038300e052b495d05e67a27988f232cc4f25ae60bf4257b01c375a6224ab4f74c2fc8cc44979039b84a0d895e435c9b3c6b2b0717e81aff004fdc0c0d5b46c7a0abae20bccf4f2310ac6c8ea0c9e5ae60e807023c80d8c1e47a017b1f305d319a8e5f9d8a31e60cd45ebf2d5d97)
(k 8 11 0x2e9e0ad7e2eb1d014c63e0ea7868633b5d116760f8d4741dc59b46a573a0189f021a89e3a0a0a82a3fe2f919d169e2fa6158158bce86d738ba79b8c6738d6741d8db3456ce15d9d3c342b18c0a76ba18807024797e06c6338023d651a8281bb699d5c49b3808f4153517d317e353115a2e13dec671685a6b5a63a63c8523ff0ac945c292d7301c07010d85acb2782d7983295d9971)))))
(br 115
(br 105
(br 92
(k 8 12 0xced32ff01ad32ff03406d419c3c676a1789f6f27b155900cd3631f0d36d15072dab2038f8483fb1a5cc34456bd7ed5c699a6be8c3493debce6da02812d236e9da8b96328f34a30a83c75e44c633680e36ef9e51c519e58cd3205a7beda1eba17b9a2da4b8268c1b4f332a31f91b4be46cb44ad9d1c0fcd19466c97bb3878d36fd180971688e7beda3799c76603ab412bf610d1ab8072f701e3a2da10d1bd80927d8fc9a6df60b68eb42d0f791531)
(k 8 14 0xd32e84704c5734151f054741e93d44a130f0a3130f0277a09d18122e2b9a0c4ba130f0f3d36d0260b9151e5fd7444d874ccc335a44cba3318405f346d2279a2a04ad25f20f347991744207edb6811318b480397ce698c689d988f81fe184c426d23b0077fd1b0d2073db51a40d07cd2f91d01fabff87eea405230858cec3e03ff4f5a93b0f84807a931ae8051197846d20be6a4c60e3da3ec17b4b641ff2e118488fb1b53ccff41a07f918fddc89802ced467f61fe01ee40ff0b04c0e4b52319080540ef84c4a397931d375))
(br 175
(br 117
(br 101
(k 7 12 0xc2059549ee79cd11241052331807fb08fb81c4f5519b36a82060077b553ce6a4c5fb08f326e21e724b5018103fcf26503fcf2fea3aa4ed4bf43ca7aa8d6a83723496a6b87d838a3076880f907cfcd33c1f7124c89975b541a9)
(k 7 11 0x9924cb4eb652d4165dc4f70db52d1030627bad5b44bdaa08ee784f54cad4b40f9fe946a96107f516c1b51d1731ea02c045a0f37118c3c4169723f63f23d0bc0e175276ea2d504b528d04ac58d19467fa28c36d4b45cd7a82e0d7118c061e203f63f230858f5d6a4ec0083cdc45ae0b34bf5520fea37dbfce0daa08e8a84cd1968b51900e0c3ce58bf68cac5ccb8651fd66bd8f2b5a11d0f))
(k 7 11 0x2d17604334ce6cba2e4cc243fd0a9833fd890bb0512c9cc96b4828c24a301ed434cd9c17ef2cf2034568e640d34666679c86da96a08cb2d0f6129b19f6aa30d390320e81831f204a12d0545309741b5150039a66ce1045402a094c25d3ed04544175b533cea7fa5a1a0286c620db484a0b079b1d))
(br 161
(k 6 10 0xb23b4d8735aac8ee743d8257b6bb51de980b810398c7c5a838674ea0b4d64764087d035d838f848f63d943963e1b5964bbd8e82505ba9de99880f904ac762e44a821f47075d)
(br 189
(k 7 11 0x42661d91c7c33d31946600e5f23eea5f81f3c743b13a8106a0b4ccc14a04f46203f2eb3a0d8f87a80d0f54f101a1ead63ac24185a825193a5e63e32cfcc310281e8c54aec1e98629d19463a63a8f8e8781a0daca5e60281e8c240f8380e07b1e98078f64c0ae8cb2f32b68c1a1d3199)
(k 8 13 0xa4342f351d696858868a8a32dadd30020db10c61a0083d69be068c72cf252ba3c8521481eb68c6903bb8bea20b7990207b90d194762e122043369090ec41330cc624e87c3d47434075520b1ee03415ac2e034ed74094eea4f2620299e2e13a60a3050be99d8412140813a66607c340d87acd9d633d31d57610312d736987e64ff4e805a3d30b5a706ba2b4bccd3a30902409811741262048313cdcb18ba31812242ee58f982e9cb831d31a61fa309570f)))))
(br 117
(br 155
(k 6 8 0x127e2e13c3a633ba10011f30055c01a1050041c3c3b20c3c170903c173b930ec1e560686097eab82a0f371d1f13)
(br 159
(k 7 13 0x548b9179fe8798138916c3ce04030057a0e2f4c5520a2fdb424bad480eb903131dc5c8996efd8cec65de8a9cb0517392051977a7103810941d8afadae0f328c4e5b15b6dc9ae0f3a909371071d77a0f3025c4fc71079dc81898bf13325739a5e9885c89a49c2b6770301e617b0add480800ad8f3977e5cbb847d080cf2375b81630f)
(k 8 11 0xf0468c4c121334626248743efc03bd833cff82e03260fc9eb1200ab8fb5836028385c5901a9e6b1151243c4cbc0b6e51ec609e24ff0f490c808152843d241a1913bf2e43891858b606152e2d6249dc2f5b0104f561a9bd051c46b879aeb77a5480838ae2baaabc192aabdb45f99555f72462e55c0c3bde9c42f01a91304c136d16c0fd132315c0c7101fb0ff755b0c9122f13a917093b)))
(k 6 7 0x520e89978721204e057401a3a263e0747c121f1607a3a3e0e83a3e1886342cac214650c48e8f8980e8fd08426e2384f5727090f0f5))))
(br 140
(br 115
(br 117
(br 86
(k 8 14 0x3104c5c8c2a8085501178aa47620097c8aaef92318048b28da21887f9a3122e3e201eaf362196df2dd9c918c27160be6b5262f722a48a38b7c4cb477588b9784b98d692e1e03e2f6c67a824a168006a62c7445dc9d867d48096ec916a200ae4bb458347c42da9414b0647b1702fa95d88c241ff84834c6c409153161de88a92f5c96832bb4113770541dd9056240122b2504be42cc91dd2cc91ec2c65bb01f77589fb89f6161f12306b251f115adf1adec943dd8cf40b5d83e20b2309019450bcfc82e45b13121)
(k 7 13 0x89c912c1323172ec1f140919088f930c4442273cb461026df4798ffc542d6f8073d0477642c61067aca5c7a08171148554178fd70ce99410c68221936f524c0902f3c65f7987c4361e83b206458175517feaad90b890d9151d1b22a47cb673cb466835231866c2108888b108e85187ec803a3832dcf53))
(br 162
(k 7 13 0x5b09629a108cc60f9486c58c10df5935da868cae73a05cc712410c175591d8e9696c06d1e617b225aa85087b8fa80ba102c347fc258f882dddd4cf531f3d05c14868f81a632c41aad172d1f499751dad9885391a58961d52c8d54258ea9800ea83f51496060ea2422075d4ec1d530b09)
(br 157
(k 6 10 0x1422a84e48c93243ddf4048b811aac4907257ca71e0a553422084a58118996c0f50c868d8261918d086619df474b6548a4c9239d090b)
(k 8 12 0x2f1efa750761216143061d1f0fa065a5b01016364792c9d0b0905d165602a12161483d724155d88c7a2e2248c7b176a3e9d4cfd914c05e79321f6eb125a05b12161f60c0d44632ed2c419ffaf82f88ffcb49497521686408ef976f61216175ed823cd08c94587958f2770d91f7a74b2d03410d08c3ff07be49b25089f62f2d02e5a3e2ea01d75892da90654c9400573928a130b45c0c1f2d9b61f2d849463b0ec8c508e85d5c5fcb2d0b31))))
(br 119
(br 117
(k 7 10 0x2d518b84f020f50920d124040c2d7503d47763270f33417230585e347364c631508cc624c5cc765d4632701551cd0898424808b64c0cec208a8022fd842f640aaaeb89e612705e7fa0ff03fc3eca322c5aaa458b48f641f30fa8eec048fcb6c4e0f05c23090b15751d)
(k 8 13 0x33ad96608878091f117b804ecbaad9d908422d9b29347811f2ec3ad984f010f2119c2201aa45f9311cb7b34e2e844fd761a6ca4d770282062ae73049e42076442aa025f21180485ba909d82f9af979040fba90888e83a2f8ec011d0741d5f6f30b09e6f3e739d7c6f97c844742116c04eca4d9085028e021df1b2f91d1dd1863250ec2ea409168c6c25da081d0927888793813571b43a0208c2c06120fa93a4fa70248c2d0f9792e80354e68159d1a3b2154f751dc2e00764ee174f933b51))
(br 117
(br 151
(k 7 11 0x29a48e812426ee243a8eb73baa5a8d48824909c2f975151d650c7122993f25fd8ba8e82f750ab1275252c42c3673d041d754ba92d0aaea056e4742763065ec875d42cc4cd4484f0aa4b087ed91e83f20052cf417ceca241fe162aeb52760aa022fc91764f1e4fc97431c4a98c241a918c9c940767e5d4a630802835296048c41f8e8c5ffc314f0b0f)
(k 8 12 0x1a1705c86bf3918c3c4304afc74055d42c4b08489010b230bc3a8bc5c1544808585115144fc612f4ba904c2e211b22a02060b81610802170b75d118c2fdbfc9feea8a118ced62e2a4990c120edf96989d87e079b85f819d865869297e77030f6317f525cb182d3f03d24068ef721e6e0626448e41f02ba0f61e0607ce476ee1d875ac651b89e4f10d1ac7427bb924a91d3b1dc3a07ed4e2ab10d394b0571f1d1d856931dc5eb061ec05243a31972060b2e54e961a1e267380913770ff8eb0a9cb28750ff1589e75933b178b))
(k 5 8 0x5eb624220984727815d012ca0f03c5d652f07c648584f1e123259576040f310f5))))
(br 127
(br 117
(br 174
(k 7 12 0x379b081700af83a005b532560e97d4cfdf640027faaabe0e81a57b3723873468aaaf8e10fd478fe1909aae781ea9cb87acb1b97d4379c7994dec3f467879fe3c35f3f54710c86ecb133f75511070e165610ec5a35d5415e165cd5101d6ce0a3e0c616d27)
(br 167
(k 7 11 0x790689e6e1ee461181a3e201f453e6be5093926a71e57fa3cd93ff1388a1fa4c3d4c941d0476adf24795c15a70b4fc1b8e8c8192b9b8348cfec0d1e87a85e4b8389c442c671e59407889a86a171305)
(k 8 15 0xb5541619c6a9625a185c0a00e7f2008de3c011506a1bb2aa1b8b41e7e1bb48370b258c97e8e8009dba80e795f06e0e058490cba89d544db41a8c83575791db91128a0ea58172c5e5149b064bdc5fa961f108a7a68808190b9aa6dffc9e355e6c555d4098ba3c6caaa2af83a0c84db49c1e8043401130be26861fa8d47a114329e5f019b0ead913bff93cd95f170b1e5361166c041f3509e82e4da8401d16097e89829197211a3c7c44492a3c96a608c4c3ff0995e32968f2703fd12270563)))
(br 99
(br 89
(k 6 9 0x6bac7359149fe8711333d766418c06ae230ff04c631186c4a29b6508070fb0d1d09eb96a3cf0f3347085be8936d2719e5236b3c8c1423d5c466d8ff5bd734e17d0351)
(k 8 13 0x6d5aa644c0ff450fadaa21880aa20f03c0f0f9966b5a5e64d9322e87e58999b01cc4713dada30cf0f53046fe62f775144630f930db305e60bce65fe4fc33dd4342e36a65fe4170697b918dad20691259829f986e00e7f6b9011bd6834bcccfa3939d2646d7f1c2fe18cc918da6d9b4fc1b5fcdc7f73232f71f43e22706efe0e02a8c9865988df6c2fbfb6b4a7912530f5d450f08db17987db3dd43c07f919a5fc17b98807599b991d))
(br 159
(k 7 12 0x1fc0d0c9d88e00f659a4981e51cb0cb69da78064733414c5a799a458348b04cf4bd58ed4ee0c6d308b583132880632723c8aa0e06dd9b93992652be27250c6cd751b49d2c36948562763050da7e4cec80d0f151835a2783039d)
(br 165
(k 7 10 0xec4922ceecc22864f43cd0c599679351d0ec92159c80b99266848a258c8eb38721198d241ea2b341ea2864ac7f0c8d8fe0ca4d08e8f916cd1647ec60363feb250c5816cd158fe36024605b3456095e49742e73a1880c87b9b86f62da1881b190283296154dd148c0412c8dfd431607514fea1734f)
(br 93
(br 195
(k 7 12 0x5507836a0b8153d9a2a958521500c0aaf30f075fc0bba82c06055136514fec1446d0c2906828fe4579b3006c6037042906a78aa36866686c56f3723c80cae0f09eea6507fe0d44ff4e0184e1fcbe5c234ba8ea18a26905164930f79a1)
(k 8 12 0x2c84626ce08a46ce0286c1e0d8159c4d5c93419a826a71b2ea9307fe0cd4453fb380883510edfcdf0089c585e6130261e48d159ec424d984f0d2f30bcc93ce3652526ce47817231b34b6ab8790f3683c91a29fd3eace668a2daca1245e61f4e1b43fa6587aa89809b8ca00e9caa3c8dca313232041ea249bab8c61d01670d957b31d449d949b389224affb2c4c3c09d187428a3c19a80052c740b294318c3397e91bc83a29058ba1))
(br 177
(k 7 12 0x3f8130080c8ffd39ea2cee0ccf390023e60df3a2c33cad4c761e921fca38335003426303c58e8fe364ac4e06d8c62769239032923a248e46cb881fe0cdfabfb8ec1b381ffa70fee7ce064dc193107449315707404493fb9b3814cdcbd4375ad39798ae70989b34ece4994eccd949a0dcc3c3b0a61e1dbfcb8010f3f802534b05c631eae0752c6263a18b4f)
(k 7 13 0x1903d169e0294f53d18e2cec6b060964e25a98158c57030327a02c594a480a349480a7a06a9602323a1c85094a181c323a306d467a102c29031b14cad240380206fe73944730e6da67017f0a662030f710ce02599943e840108c0c628a01e921d19dce77b205d55a4189dc9ab80f2f3598463fd67194f37)))))))
(br 115
(br 117
(k 8 13 0x3e401f34be37fe8f9a90b79bb20e972189781fea3626cae4be42fd189c4a20eea24c1499a933d26a608d1f217826467ee0a039a52dd403a594d5224c1c0f54072599ea612cbc0ffb903baaf88cf2f0a90e8c6c4cf77750ff28855cd2a462ea93070b2d01333d108cb40a8c4250348c4ec43209848621ea32b4409e595cb57d57ec0c9883d4bea194f41ea009a44c635fede611432620041a4624c0554d2267f60d2ea46630341625a9018662d31a717)
(k 8 14 0xd50a62c030b0990796d9806c580e17663e6207a17360762f775232d0633623cf4241c0aa0c1541d89687a6ca0df4832d03b0147e68cf07fcb914e2ea2a160c48c573d170a69941d0811237f8b0d1d01204a582e868052c3ddd4753eaa87d2d126cdd947a385c0c7d33e4c6787404622e189363b160a1f401751f4ebd60f9050b6ea761683e3e969e81b7133d9ab6270616a23549653132eb5218aa43a0a5a01c7c4968e046e25775034a9094b1fc2d5703f45e2313051769))
(br 119
(br 97
(br 152
(k 5 8 0x11f2be0040f50ffc047dc01495f25070b9879d4a581a732845a020b88f961490905)
(br 161
(k 5 6 0x2a13a6398170305848d85510c7dc2c5504415d30b2300b1f3154b01)
(k 8 12 0x37d3024793700c0a020e0b9e41a399b81b1613e2c922d0be5f4044586805ba8687f80ff75510dc2fd0180838a8668097c91676016ea2a49d3d955007722f1f544730162c9b0101c252c398080e12f601d54479485202066e018147fe54af88be7d550021b0b06c02d30315c1785fe41122c127602812020e1da89ae024bcc0ff5b4dbae98a86102cbe46c4f3b00b7515185274f64fc05ba844753e8799c27087f8fb8763ae9dc8fa5f1637ea24a043fc2aea1c21e605425d4fdcfa0a5e016eba6cfd90058ae9e680afa57e8ff59e00a04010b0ff755123)))
(k 8 13 0x3656c00a3d7d5205029099ff9543998c7afaa4189682f3b483496a2ecc27924043c5b022160347811f02eb61a4142e0f52d0aa5a8107a8e75b198d25a2ebe054dc754905fa3248983d4b43c2aaf82c01858a807acfb926ee5ed6979a8cb65a0988c00bab185e8798291ed95f24db2ea626c81a49de98ad3b85d94cd4989334d9be9680269878fa5a663664c27d4b09b2a901e680ae682b533a0aacc0b474f753b51))
(br 151
(k 7 11 0x2ee409b2d488ac60eaa44507858a8313d048b839c757d52ca13fced5c54b2861a93b130741d6503d0b31319da2847af88f8953630952e0986988d92525d487a49521885e167fa05a281206b2cc4a32a52506261e512d)
(k 8 13 0x114118687f499591981e6a9151302a26721d0bd490119f2ca3248987952009ba86866a4075add6bc2c5411076bc754cd496813230657a3a03096ea0f3080abaad87ec2022589d4a497a6586404cb069961d0b150343a5a2283d7a0bcca93f1be88463fb548581bbadaaa5c27ee0218c020f367054b4630798789a4989d86d3b1540d030f0da760696c3c54019f82557b1264b6762644ca25b390fcc13a32d81ffcb830f2d5d)))))))))))

set_option maxHeartbeats 0 in
theorem closed3 : ClosedState 279 (0x1020000500200000000000000000000000000000, 0x259648a08040000000000000000000000000000) :=
  (br 146
(br 159
(br 178
(br 127
(k 6 10 0xcaf85fc72896952388657c06c5a89d8193b1c88822e0cdbae0fa1035fc00c5a88e7b71927)
(br 155
(k 7 9 0x15e2bd65421212a85e41ac0f5779955b87a4acd96e12254ec950f79af2f0bce2156847103b70d15eaa13ced2a3f9ccd85c9ffa6e48278b7c3d5c689dadc7295354576aec92b7a3d0faf0301)
(k 8 12 0x13fc1a1e8ee2b9dc6404ec771ddad061396e44775386878b5af03de422a9350026b48834ec1935a447908c19a80ffc18369d7a1f621b4a95b8a84d8c80e89d857008340c775b83402321e6e03e0cfe0060e84a1164eede1ad64ef720d4fcc091e8a9783ff4d07e66b06035f921520276032bf6e831b25640adc88b60ffe5804343d24372842417f756f5e4391075e6a2be6cd5799507a7ee1ea79db978772bdb86854abe6ec4bd2566c57256bddf544dc9012d)))
(br 160
(k 7 9 0x4592a813727c6b42409ebc8489b9893e1543f2c3494379540401658687f61e806d4c49f254b43d21cfd43c6af23625d342fdc90240c7ec793aa416d7c354d97870e4d62b165426a4786a1e87ac8df3da1810f71dc3b8b3621f023a8a14d87356fc9)
(k 8 12 0x1e3d0305f36034ac0dc407a5e5b36090ac28e19e8b93ff4dc90b52e0fddbebefe0acfdf74e2078243d1fbba881808de1abc8241bb786f2b9b92aefbe1a97a350fcb09a39972b8080f37009620f4a9eb88187a2dd65421beac5bbd092acb72977ef4f428b75ec516eef80b28014d5dbf87a6bac42f5579e87b8b74d13424d73f513459df3dbd1dd7a372ddec043c3f303e9b2a274597b1dc4d5979af831b483795b35c981)))
(br 155
(br 169
(br 119
(k 6 8 0x8c9d7708c57773d87d89a17ecec3a4e3daf9289e3d8fe84b222b93d62960ec2c24342d53a3a4e0bfc133a724f8b417fa5a440709153b11)
(k 8 12 0x4b270cf590d0896812cfdc3e40b2ad2cfc44119652c34ec2b02b5fb0d10412caafed9d9520eea57ec65168594b3b0d04a77b6c2e200205e096454d41509e2120102c1c440491869d8311b43a2a6a038091f10b118233f0081c441fb91869dab85a4491215db0b2961a7615af61f1db2540f9152535714d055549c4a92ff654f93e1f7aa0460b3b0908f2ff2c9d85ff3e961aa20489a060b94d3bdb7b0fc13dca6801654f8fe85a9f0fbd502c3f1fbb3c0c444b0b296ca28cf8681a13dc835a94fbc868a68e4d42d45febf6ea0b3b7b03f53b3f2a6e49f0d4b25dd))
(br 172
(br 119
(k 7 10 0xe444089de683b110ef34d54d0b01f29a15c7734009d8e4440c044eca30f8ee6e192602444a376023563e29aea07f4343e0033a72068b4ec457c0d2f5dc550123c0203406745e960756e3ea6e0549a1e0355e114b009d8154f3a81fe11931d5727)
(br 112
(k 7 10 0x1a85bdabbb2a7ca90022a0f4f9387dea8760bfc2f590bcdc3c1cc98acec0437168561ef08017b1baab28e21d3bb7072973e1a708f75e66eb81f270e691e25587881dab0f91f1752dc3d4f808183bb8aaedc3ada87a2fe101c31f)
(br 98
(k 8 12 0xc17261f201b84890faf8065f35ef06b0e561dc0c013bd483d009dcd449855a21f22dc7cb75eedf7855848a889dbd86a755486bdb5f79972d40f02c023db5964d4542c812967b351f00b3d025df6c75bd8f9561a9690444eebc21cac43b44549c3c1d03ab36a4a9fd4c495095b63a2a07404013bd78f9a8aa5f30696e06d9395370ee3e2137a0de55af6c077ac9e023e558b40341113b57)
(k 6 9 0xe44a87d7cec5f0ee1cac2b0acdc3b1c8ac34c307ec0207ec05e4342f9582272f72e094ac012707cec1da59dc246dca92ad64a81f5252fd010abb611b73707ec8fb724c03c7010d570f))))
(k 8 13 0x3f944e21aa5e0d1d146ac241ba84fc28bd8234202284ae3eed50d0390343c040d1fb285ad946dbd834ec13ca81db10943e84b115c23129c6c4540e804943c367de40fb58e52a350d67e012a402be61f088af2b80869dcd859af286dc0bf5ac74fc07c53cdac923597e83b26dac76bcddb72f1fc0bd1e76af6e1a12964a8a30d53e1f6f6488ee5c9a918a1b900a5eabc8d65f379426b0eef55e1387d8be6f1f7b04f73aa376e4a90125c902fd487855253c8aa465cb552ce404548fea1274b9f0d63)))
(br 127
(br 179
(br 177
(k 6 10 0x1f33d88ad68107f43e62d2f50c6a2191d6668b4e5e63183c1680545c5baa103c3e811acaa668aca03a0e631f40dd8089788a515507055453317b7)
(k 8 14 0xa25a07cf7c7ee3c112cef0f9ef8fdc66e01c2e66811a80e030ca59fa835179998de3187b9a2614b2705c1711f02c6eb0321f22f34b2707ea96767592c0be0d799edbd81faa59d8a93f57199881718fcdc1740e096add3f52702ea25a064cc1a969aea933513240e508652c9c3ecc716a3240ee9385e60bb280e17b7511fdd5002320ce040c37c9557ce12aa8838f85e079a830a2af9c89605d157cec611847c457afaa624549e56a02314117998c60ca5939282e152dccc970f2040f424084ead17dd15a723b0631218a08bc1f0733450763046e3e6676e351911))
(br 187
(br 177
(k 7 11 0x662a2d1ecd62ba58f985f0f9d8964e0edac196ea5affb387b0aa740b1565cbc1c1547cccc5c43846aa66c650b752d9413c47f47ec0b8f9bfb819228fe8665a5e61c9fdc392fd6707c279d8e57c0c9d8be7216a8a586e1f0fe8b4cc7fe9c0b4372b8f9998b8a7936384e515507b7)
(k 7 11 0xd6234b1c6663517082757b50bc84ec90386a2e198d5e42593823171897a3579337b0fb02ed614e4e32962271d522941ed65ec1939994eb72ddb43fd4b968f2191fd5f0320c8feaf9a9286b070652cb75f13d061fd16af433c8c5d9433c8c5c6d0392c66dccc3060de4076e8b864d44403f4bca757071546a20e9d6e354b191f))
(br 167
(k 5 9 0x370beda67878d41b0fb7b0cc1e2d064d4443301cbc2cb3b585a6a4a2f8cc2e630d)
(br 183
(k 8 11 0x2f56e7601a0f9888bdb8b711bd064f20707fc5e9ccc06b6c0d6d87d5cecdd0c90254a5ab93b3881030645c112f0222f120649cb7330fb00c452883d886b0479edc810306d7ab7070cc33db0816f2716e3e666222eaeda14e1ee06894bd4a75baba580d4b09c2302061c57b02f209e04a94b630be4a034bd4a92a844bcfd45ef38ff27ee4ab596e1aae0e1e274ae0e2c80deb6a998b8a50e8397857045fca20e08894570d174b2d)
(k 7 10 0x271fca20e15c6a0e0ec57272515c6a3e368d4452c6457144d4c60b444a1254b04605e4289a860b68ed5c5a35113745a352517284fe19076ceae1761e2c91fd09d9c259287d5c1397b924767ea1e0e4a7034b2d0d)))))
(br 119
(br 187
(k 8 13 0x2cef34934d3a8d13b2dc74724e16837490b8b5542f2bdaaf833cd0cd3403ab93af9816154dc8c6b096499a4d138380e310ee3a121c866b71d177b0038e93c882e664a1f64dadc27bf9124bc16af82e76278e83d5c22abcec3a339c8ee1f3a03d5c1d078a95e1d874720f559d5f30760a8e8f982bce0e96afd8a2390ae379b5b8e8eeb70f0fb0d0cc770f09a66268b546dcb7718b422cd82b6e923a391f0e466268662e7e60f9b9c9d3926c07f85a59920b07024099b173b16e2e5be4938a8018fb87fa444fc60e82e073b2d11)
(br 171
(k 7 10 0x17a00b1d156b0e4334556c3fd16889dde838179da46f41b80e162ad6960352d7a06454dc12c8cfcc112697a4e2b922f4778c01e69d4be5293a4c083f2308dac11b587fa1c875adec3ec4f887d83fcd138d6234d15172164db599a4d07575b08a39810e46d6b3f0ff43f9108f27058ab5838884b592e4039d9fc9ae3c463582a9d3b0b0d17)
(k 7 12 0x15c1ef4d664c080d5717033b79b10215734236e2a0e2dc343587dccc44b62e5296e2d8b9d8488a9dd8b38228ec081f62fb70925b811145c1517dbd88078102a0f6e2d8babb680e01c74073b170b12f070345edcb41622a321d24c081503011b12f0bf48a2d5707b70f37)))
(br 115
(br 167
(k 8 12 0x438035765859423c83a5b7b97c90068715a7a79b12500c113d0b09425791475a438e8876b5b7bc9451e435c38d8bea916e1f258c00d53625a04a8b53920882aa91562a2d11570b0940063ec129a5b09a4adfe9e601e2be4d0953dcfec25790ea4b527fa0f95247bcad81ed3dd9cfed524ad70e0e3c84a7fe07ca44d6b25196c450c9e5964abfa0169a2222b7497040db7b833b5929ff835a2b746b19255fd7b17)
(br 171
(k 8 12 0x21ddee40abd80e48977712eef726f8eef602162bcb5921ab475a17e82b5e3a648be5a415b2f0156fd056bc7432029600ebcd5358c81654eaa0826a7baa75451a688876b65a0442d9ed7e189745a9c9013c536bc7c64af5b16cca2d9d8059fb9aebc7dee1c1cc138cdfa3a35422b202e1c7c642ad0edab2b7020b29eea91377426b587dea8234ddb0a56d591dad8652cc088add0100b1519154030b4d071117)
(k 8 11 0x2e1ac2c35cda5978c1150e6940b8abd8320ca598c791ac8add7b17251045a0ca2816dd0c8c9119fba28b8880b190b5920c85a598c7c042d5ec0bda9faac84ae88197ba7031f02bd36547c22067936c451117c18100b4d1512e9aa50d69b6baa2883bad60a68651da6ea82a28b28874d3b7bdb16ad607eed56476b61f987eac16487ea162a304e5045b2a4069a5a220957b152bcb42c6aa5f0f247b064026bb500baf72f89cf1e69a35a0d78659ec547b8f34d55871f07)))
(br 167
(k 8 14 0x1ac02364be4875011baa94171b59295224af8ae21d5ca25b4f305f2f4124cba7f815e1c92bef615ef402120592471872f3fd0b68249911c2004ae4abe820c8ae4a0495d6e1dac1c06a56c40781acf6206ab805f0869ee58e3439281a160fd43c0b090b6f67b92d63582f2b8feaf8ac0669d37c2dd1f21cad0246454440514128023d7b331587a2b3fd0667a1a0b63fa7a06c4a7eac16d1ecb62515c359dacbd2dc88b8b6630352a488398ec42d8398ef4910752a3e110108a5b91172d)
(br 169
(k 8 13 0x2d14892ba68a94d1c936773f510d67fba0ee234db90fd42b85a6839125d8a8ee5dd3ab9fed84f10c89e2ab456e8089b151120b15dd0c9141182c1feff6ab1fc8467eeae7e2ec37450ae9fe552ac2d34541c44071f89a0e48e7c459134dc1c2317f964236b08c5fe54b5bf886b4b11cf89f8a81b11a680b27a9fa8b20b4d0701c1b05952474e1193e25f517f8db59fabad814e469b6e5baf14e168a29c8c8f1b570d)
(br 145
(k 6 8 0x308f61a579aaae452f1d0b022822b8dc0aad8fdd285700c556ef44883454741c190dd5c15f9c2c1c1a1855cdfdd2f4b)
(k 8 11 0xbc579fb874578ad585b58770369f240d1b42fa71f0bd56df110b012ac871b832578fdd2805f08a8e82dabc38162b56d62bcee9a35a885a220dcbce1169250eae5689a17f9fb7e8b20baf155bbd15fc2a91143224a1d54c33dd78f8972aa8864974790eaaf61a0c88a19151688808380d2dd39362ff0669c9b538f8322d0645444d505868081105a5eb69e60556e46f416c320d4f51f936ae068166f5b2f412bd5a01c2c642be6cbc9b3f2adc20eb60d156b4b)))))))))
(br 134
(br 115
(br 118
(br 105
(br 86
(k 8 12 0x3d9fcb443f96887ed642a3d87ee941918454ecd11c9a2b2a50c22a6d13d4fd44c87da69d848c60504acd2f935d4a1f637f783ae8160aa7981469179180b1782e076f1ac96bf5fc41d1c9ac9b014083bad3ddea7b8de22e4816050ff5bc1ca117bc8347ec64b1815032e0ab8c1539093101a161281625ef0172e05b78943fee42e4161fefe213ec3c44a9705185dfbe5e1647f5322f92659bde5287d83846078a5c1468e685a9b970b6913)
(k 7 10 0x344cc07dc4cda1e20f027b2049b2261f6528d2261e2661e61757ea7ea2e929326d079321fa8d212da2a369fd42a66279a20cff4174f412136d0f009cd6d418ab082677807fe887dbbdb43487de680ff3b17cc7f20ffd161154d))
(br 159
(k 6 9 0xc21e04adf60158426193d753b0ff40509b0882a33be0c3cb403b78940a2e495021bc4bde0660f341c031282e78a30fb0323e63cb2ccb7f583ef0f4d)
(br 177
(k 8 13 0xa60fea08722656a265a1885a83130bcd9aca9b9e5a994653927c2600da968d10f113c45a1f639d463f202d7ee6584edd42286fba3132d04f1cd41345d4a3009411ff28db762bf6c27605806a70642d2e7a4b82c24388b8aa0f16185ec3dd881c3ee1fb7fd2c5c6df62bc08f7b6269a2a2c8ca3368c54244519a2a3b4d3d28cce7187b0f30fbdb1a2ea0fca04d7db0f30f132c762f980f4e69a3cd1333)
(br 186
(k 7 11 0xc8f2064cc5c0460bc87771070bc589b0848d1477051143223173d065a6cb828f28a0e83a020eb581f3960e0c8b988fe29703ff0fd01ef50cc3d9ff9967b2fd011fccb2623ee14e4dafb1ec2c3cce277ef978660f1e46f87a3ec0f7f17b4f736c33ce0be1ef32f72668623ff5cba9ce3ee3343e407dbabf88582a33db13dc0fb7f10f0713)
(k 8 13 0x79131de263a04d6835d059e2f9cd0b43bde279603d2f30bcc194f113753b024518bccfd5c67a00e2f750bc3cc3c4151b546feb9a26660786f1bf3db41e07bfa9887a13b51d85e5185c8c0c9e8d20f9130b154d045237904819bb918ee162628eb413cb22ddc1f543eca13b83b4d01f5422998ec3b4d7b3d0ca3b170905eb06198e8f2ee0cc830f3f560e5809679de1e0bc5d962a9a07454ec0599a4772070f2050fb2f0bc460b69337b13db)))))
(br 173
(br 167
(k 6 10 0x2a3a05cec3edec1d0ec170544c7704098e85d9c0565804265a4a0b65574052c514340257e5433b8c541e82146c22a9a23ffbc1cb78943c4673faa3fc0fb778aa680e39e3755b)
(br 160
(k 7 9 0x3edec0150ea8362c47a684d8fd53576c11a286826b3b589ab2b67a0cdd5461bc23b94d0fb01c009641dbc6d8461f69b73aa0081c593d8b34372b62613dec45b5901e544d1bc1c4db90f5d)
(k 8 13 0x27c262e92a2e87cc84a9f33002120d80e4a262b9a055aa25dd56c19af934db3082bdeea4a26077c9450912a0f075d06c5e055343ec0fe83ec1c2fc9d52845a0d9ce5e7eab64a83d7419ed93e075fc988b56458f72e1e4a279b720687f4135b04c1a0944c7f404ee5343ef3c1e8993e1a01e264a22868fe8821f60bd7269135bcd022af99934f4121a4fd45ca6ea8b93f560928665cd8bd89ed9181a5327c5b59050b93e5d8103)))
(br 162
(k 6 9 0x1f5b0cdae188c8314109735142c9982a0aeb8621e282048c5d56f8c07e786263615301a5b6c81a189be46b7ae820384a2345cd07f20a6ca0a4c07cd0f00e81a10c8531f0fcf2b)
(br 63
(br 175
(br 213
(k 7 11 0x660940e9b2a0ae9a4a32345356c151c62b1fd1d98783723a3f8b9c1792829185603e41c32cf07a6dd8460081fa1a0a192234d0ce9abe69f611cbdc83620918020c96d641dbd8c1043c4ac078fb81d4c02c063cc01410d1af011f71fc4ab7268bbd26cf074d03)
(k 8 13 0x5b0ba321cfa29ab6de3456c8c0d2ecc6ee1dd8d76de269180fdaf094642c97a9920fdaf6f6183e5b236d5fd00c7706972076f635d82e0d233b064a16097e972056187ee17e9dd832ede4a9dc8cbfc630e80c2fd6d08e6c6d37c8475f42b64b8b619e74589b4d23d509f697b901b0c3bb1aedbd74008c962ee0eacb0c01a697c8c347ec950ca6d8200efe536b61180f54072ed7232c12ee6c94035d976033fb2ec4603af0d57))
(k 7 11 0xe321702a3a1a068020a185c42506a68b80d07b88ee0d036bcbb01aba683c58068641eec771dd2e02062d80e0d01a680d4d7b324a1076f635d26c0d1703414530bd023fd8380f9e0f4dbb0254d0501a254d2d8b9182b808280f4d8115e9a0e061de3c0501b7c819068fdaa8062db54bb1f5e25d348c15e029a06006074daf8f08c978f457b633d))
(br 206
(br 52
(k 8 13 0x3c4ac308c2c6ca3319fde3aa60ae264a0982513b91d04c3689848db6136c3c45c8ccb115ec1ec1c4dbd8d7c06dec4c0d82dec240d8981d7cc3e2032f657132500daf98ae4a27723a778940392e7dd845038cf075f37b4b8260010fb7b132e83b7b181f1128124089ed826b609824a3750a8fb081f3d03cc6f3f7090813f76f130fb2302eb184ebe8c726ba4c566595d9e15ef07034d)
(br 41
(k 8 14 0x789a672c807db6a6e085a00edf2597b164359c039c53704ec2fba80a44b181d347cf41fb0b69aae1ac6d594d1501f122dc99a0e9a76136048a2687bcdb95d80c1c7c242ba98ae7c01c08145b1edc4012c8c83853712d8ee3d2ca6b1ae87b5b1140e764485a1d752646d2e55cfea660ff4ccef378c7b2b9b4cd1198ced7c6d0fd9ec0357530c11f08d7f5b415174bdc5d6d1fb00ede44919d82fd37c8a964178022f8f30465fe3ee5ee7a007016301833731e62c8b202119e8fbb6bd8070d034c11f8101c15d15b574d13)
(br 30
(k 7 12 0x68ba84a660262a0f6d19ad8991d86889dc8678589b499e685a0eadbaf19ae179861fb07cd2b1854c1ec13cbcd2fd1ce2604d85b43b1ce263684ab8131fbcbcdb90d1136923197de0fdb9c1d8d7c2ee781f6738273ee403cf36fd4bc6b87d8139e0e054090f0f33345d0f2f83687854bf5bfc1c5d3a83c7b15631745d81cfef4d)
(br 108
(k 6 8 0xda9a04ee45e6b8b7a20f9a2a3bdb43a03fd5f3b9133447fa0f9a1e09a07de268241926ce8ba0d1fb07cf)
(k 8 12 0x1fd3476c4ccc0fd898256c8919f323b0d1b92e5a40d071333cd00e660e9b56dd78c1d0b62e826e41c2d8d11feed99dc8bf44f3406c493a93070b4b7dec6be6783ec6306477bd4c44b7b9fe4ffa6799f722f0b62522c1b22dfc44decbba2094bb1f9e0f9a0dec603f459f72be65d98e246d22c54099299e45f7be6dc99e0fbb0d167bde6802136f63070fb0be65d0f01c04c3c1cbf7343a0dfe0e1e0600f6d137b03d758c408060faa2500e5fa815dcfef4d)))))
(br 217
(br 41
(k 8 12 0xe358b436db537041180d9c07c13b204030707ec00e2b1e9af6c63e7a0da9a5b1509b9a23019d8076f0770d83e6dc88c07031f0905d360d9f05a2a1180c3a3e0247c16c55163ef65ee2982d0f8aa6d189a30535ec60a6ed9824a04ad81245bd89b823eda104b6da17b96c839abb0410b092300e414d033b1300702166e5761594c9a060e518ecb96d1316cb91647a7b8f1dc07596f4d635d)
(br 52
(k 7 13 0xfa983e9a07c0c098182626aeb1e5afd8b63788c7c098f9772c4d2d83e3af65ee05b6341e30754c5607455368c04ee47430a681aecec4d09a7a090cc4f6c119e8cec113250ce261653406269184ad9160f71ec626819e80e0311848754a80189537444dc1157f10546c230180898f9d6195d6d)
(k 7 13 0x2d04c7cba0ffa7c0ee08245a2a17e80e3a23018f82d5d0bf44f2d7ec5d1ced1750a8f8131f00d772c1509aea0f03adb4d151f7b2f7003a6869827a091500e1203c58fa7cbb1340c4d635d054412b00d4c1bec1f39a2a9a274619d353edb0cec1132504d6c3181cf4070900e9a5b67a544d15131f01e9a5b5d6d023091709a060e16c1f90fb82d06e40aa0818b90923133b)))
(br 52
(br 228
(k 7 13 0xebe1e2e3158778ea98ac642b83af6262098a288218bbc3131878af8ca5f19a98be573238c310f1413a86677baafad8311f04c5731db36c3e4631326d1f310fb18ccb2b818da576598f78db13331763447db43ec930b66217deea03834250681f6d6b15e04608e92ec67781bd898478d88db4061207d8dbb65b068d6b7b2cf65ee0bcf45b5463e622a1745fa81efcf4d)
(br 213
(k 7 11 0x263107d9744d1f0ba0fe89b28ea951f2943eaebf6158ca36c3a2a3e9a18ad97b8335315cac22b0bbcba115843ec0705ed83a1884c54319e84e547d340904d3adce8898ea62b6da0622e1883f7226d62e44c2d7e2f895db4d073b)
(k 8 14 0xc8f88f974755b00c404265fe3e016754d31252e80274454ea9ab6de2ecacdb02a1f6b64a8fa691b6803988bac6de16cc42e13233b0242e00c1c2fd130140e5fe1e92a123e23e17e26465f81ad8119e8281c070c85fb36264aae006620cab4950cd09e803179faa844c3d1f10973d25c4c15723180e62de5fe3e00e9a19311d6620bf52e62239b08c0fac9dc9fa89928076301cc4bf035dcb)))
(br 175
(k 7 12 0xd2c582ee16c24ba3b8368c7ec330645fa17a84a5fade234d3356c2f55e802232fd1fb0329e611de8bd57f5b4008ef7212c10c415590d3b05fab60b662d62fda42fd0c98a7d928075cad80faa120ee9bab820386c4619a9f63a0cafa9280c355c151347c0aa6d182a2c8486259014597b8665b08cb2118498260bfa87d5c17304bf40535b44508b9bc6078af857950bdcb641154d3b7b)
(k 8 13 0x1a020b8341f1626834b61b4d636aca68a89a1b40502b201c07b9cd5d80c81231fb09b9abb11b58f832452d88a074d3b09034ee0f18c77714d2d865741ac96b41b5904b5a0cae80834358d85b2eb68ec0401115ac95bc0f1c5348a36ad91807d87a684503baad81e0bac5368c2d91894192dac88a5b016d16c2519229dbd85a19095142b0f36c151f01c941a9a079a046d075b5731)))))))))
(br 127
(br 175
(br 213
(k 8 11 0x12a190cc5c4f12d43f12198ac5474198ba5417b8fad42b151d010642fa803dba719a27dbb93357e703e5fa310ac3e3a0ca543b15570926203cc9cca4a9ded889c74a85476c59c27158e42fca9dc5876330cd4ca30755cac2fdd54250ff3fd0761fec20cf05161fdb5270ec6d878b34db0fb33a9265de05b48625e0e9583a953ac3a32763ff8bf40fb8b9180ccc311180c9c45b4138ce542b491a21ee388c85693d616aa3db3328d2a765195eb87603edbccc950f25ddba31b577064e1e603ecccbf1e5bc061faa93b183fa930f8c254e699857db2b1d0f)
(br 159
(k 6 8 0x65f530cdb91240c3cac00cbfb90f36d18c3c9c0f065b5520f466ec13df8198cec5caf9725e5d80c2763bf2d)
(br 177
(k 6 9 0x765380f3cdb933124df119d94e6e054755d9c230463e118ae58491d8f8bc3bbf6701164595f15ccc11c495efcb911962625e5a1d95c572f8b)
(br 186
(k 7 9 0x5ca7883aae08c7dcd200c04931d070579a01ccc9c0f70dd5d7ee55407fb88b919188799728b1e8b8b55719d3c493151d6b07ea0bf4fd6fe45407d87985cbd4c157bf146337ff5d8cb9b310fdc0f7a715f60f70f35f523152f265b7cfd47937b92f)
(k 8 12 0x74376303bcdb911af8e203ae45e3a5649924249fa87889551796824d7b2c8c05165fe0bc8c11e091342118234fb07d097828178e85f2cae24db5ce6e160de040c0aeec5fa035500b7605988ae077e3cc087665dd8bfa2d15cfd4c4be3ec2f0b41e4607862360b41ef217236f06c466588cbc14bfc4411c489cd20714c03111f01e08b699846631f6b01e0188cf4cc3087998c9e0400c3cc03632700c46fcb92fd5)))))
(br 154
(br 179
(k 7 11 0xf79224a547cc1188821232518c7dfcef4318f8660fb06653631f7b0bd21230bd4c494230c42cc60f982cc65ea318c69c34bcc318f8319508c5c4423250c431970c69cc61aca1186217918885e154cd5a461a37cc4bd359192cd8cf2bbb)
(k 7 11 0x7ea07eb2e1ef7921365ebebf15928179dd88b4345f15811892f4bc0718d8b68bd53909e40e310f00e3e2f01c1a6604622637e5a39c1767a704af2738bdeab9b8660f21f667aa1e6e46683eccea4a74d98929360cc5c2c790f1114e630ce481c7c150f98b911cb8460b31affb38c6ca4782a198f991cd82b07f4cf34c6a9a70d01))
(br 161
(k 7 9 0x319762e2e838061bb18c6073f50f037c901c080d592e83d8806022166e1b172ec2f55d8c59c1d5c018e20e632f34d8765fa049c57767a03802efc357fd9c3b1b8331fd1ff18d9e9c079b01)
(br 91
(k 7 11 0x2262791e40b5e81c08021edda2c14bb0fd9163a45808358f894dc250fbd92abb7a0e044c43dac80c2edebc81ee24de9ec08f267809763e603c4afbc1404279d96166e3b1cb8620ac0e04c605ea6226c95828a6cd1ac1d8b2b07710ca620ba31bdc901c08661387d993aa5d14c7d8c2519d76bfa1b9760c631899576d60e32aec2b8b05a1)
(k 8 12 0x8988ce063c83f62ede81c083a00b3a2c14330fc8b3f533def6ccf22d7d54e0fe57e1f2cf1f31119c360cee69d161a2e05e2b25172e8571701dc58b88d688b257b2e98817a701c60ab4445e2c04030ae199e81c098c6545916bf6408adbcc53158f9829167b2748b2f250f42b8b0d03e65e2f9d8cc445d85c42d2ea2c32ca808620300e041eb299d1654808561f19dac3d45a788e828ba13e88029e206b5b1b080a328060f9088ea980186838338687c7414ac4d83404653d33d7a1)))))
(br 155
(br 175
(br 103
(k 7 9 0xbc468408af8acbd409077ac31ae87bb88fb2f0482f15250bdd61785e5fe2a02c8d7212f62e3d9465e7708217baa7bac81655175dcdf5c82cbfac230900206552e4bc0b11848a869322e8625f461885d031ecbb72ee2af34625f261185f720b062aedb250945e225d5f00c1123038bc5db90995)
(k 7 11 0x2b1d4a82267aa5ec6e6d390ac571462a563a36946f6069b9c8f83a950573fd1d1f1461f30ad4742fdcca9794651ac8b9252ecabb82f03f5872e20f3092d0461215bd87b0bd76be0c2b1d0f6be118bc26540905faa25372d52a256d60d46f6018045eb95d770f))
(k 8 12 0xe2760dcbaee1ef20d004ee0615874539503138bd878229a723149b2e1aeb5c54208c8462044c4bde4009585dbd00bb818ee118c65424ec147735a541287dec15e2ae8083a9503ad60de549977bd009d85d0f0f809153143c03953baf4d03e7203c57c56761c80393668db95e33b4d14c93cd04a6200819587b88393a1cbd806848a823091136c770bc121f2049f8883413c7c76c091101c35355c091ddec3df59282ff7b0d034069197f801c9a0a24312f3f52241a2f0911713b17))
(br 159
(br 91
(br 160
(k 7 10 0x6584c13bf01572ee1def477950067977810075279cb1726e77133f5081c923c1e842ddf9cf026f62286bc799707f7e771c59702061967eee2dc0829e8032707cda4904ef61dc4dbd3debc132bd6c6f77b51bea413818065e83b78ee1e89bd82703038060513cb5501)
(k 8 16 0x1dd7a29cb8197203062d636558711ffcba72a409eaeaf27f96cff7345ba95fd2a4af38819fb80092d4b5de8380e0f6f401046f46cc4771de543bab808bd4bdf802ef96060a062deb9bd1732f920f4c4141b8aeef7a710b72e020702036d60e03e180e4a2d9464e5a9582a6d0945eae6b83cd571e21922f5fd3fd16f9c576b550b6be4de10fd425b106c492f5779cdb92fc17b08467cc128d60eb79a6b9dd48ee3b8ee7a7e5284acbbd388384e2bb90f41f9dd947b1ee0a8bf3f6d07dcaa7adfe3b8547a5a20efd027757010313))
(br 103
(k 8 12 0x188275b030b9096b0085bcd5d80c3f49913c3598aa6553436a798a95fd0eada9e67fa04f3862d6b77a0e048075bbd0243dbd0045bbd1b3117a5e18425c6a45b025c40109fe5fada081ef55c0c140097f2eb61b9965f9589697e7a3296cee02e2255625a3d3ad2a0342c600f7e6af2a8482a5a0c8a3277532c322ada05a6d2fa30452abe529c4192d8bcc06fcc91784d483209465b4770c9e97e772d01ae2a1034bcee1376008152d36dc81fa0ac6004acee5c8da3d41033ce0d27bf004b977090313)
(k 6 10 0x1125967a24848925b0263fa0996c5449eb011ce2a24f59e8b624bd84c0862630f6a44e5b9501292124256c17d882fd6d2b8485e2b4630934a35b952d)))
(br 167
(br 99
(k 7 11 0x2367907cb60e548b13d112a43b115f01dd388e586f7a011f451be417fe580b2863ecee544430655e5964a142df23e2563ecbeb46b6023d6be0468ec4344c2db8a542d92f2a8a05bd254224a80a72b60212026a63e04c1fe7f60084ed4011960227524a0e72ca31c898681e078082f391da28a3cb0da772a0d1311bf)
(br 171
(k 6 9 0x3217a3e7b0057ab67fa0c9ec07fb7adb5838e20b1ac032e3d8717b0f4bea8fb575bbd0500471478bdac52b59c47b01970046b00f085b2f110b45)
(br 136
(k 6 7 0x2f42612836c4192287ea0cbd89b68194a899c21788a29e84a046f7ac110f3318783f50dc7c444248f98a22f65697fcca4a9269ccb132501)
(br 192
(k 7 12 0x3f52b8046ca91ac3ce2a11e56c1c05b897a19cfd6d5c5c2ff0844589e8365c1acfd2e1e65ac4f4cb01a745284177b023edbc46547f4f4a90172dafebd87cb14ae080168ec4b22e0bca9fa88b6858b7c9e71c06c98ab38b609654bd5b3f50beab6497b0f13)
(k 8 10 0x112ea111fd3d08913116d13fc46098681e2ea0ba7b38248998c8c127ac4cc72e1e37c1e260944c01974501c57053f904c13390ff40a0e008034e04a23411513450145b130f7b2b00f6f1303cceb60d01ee571fd25ed409ac9a59c94590683fa0ab3ad8a36d0788958de8f01f17105110680e15cffcd2264b264a895629fa8785bad2b5ec0419065ec1a37c93d6b4f46282632f60d571f6b)))))
(br 125
(k 7 10 0xd052ac1c1fead8ee01dec5f53babad82de805ab9f8225e2faa48eb2fabd80f1ee323acb6a35716cbddc4ffa7885e22abf58689807db6a8d6c09ad85b3f509868a813a30a35728cbd34449f87ee05059789b68db4d1f31117)
(br 118
(k 8 13 0x3ac4d62d81f6038bd6c4c0708c5e0713d71fb16c02ab8be542d82b58220d1aa7b3bd38145b8f7571789b88a10fb03fd752687dad817bb8882217b0ad82811952480e3797ad89de8d50fb088154f70d08c077f12f475391514a0ff750889a13612f5b0102646134264627f8144d231f1db0bc0bc4dfec3fc0c87f9fb8d22a97c47fe5ee2221169c2f130d05c9fc5d41c461f600e1e2ea09e68440ff4d150f43a97d3d49a9eae03fdd471611c40fd0ff112f5b17)
(br 174
(k 5 8 0x2008f67e2604f6c222f41c0bcf882341bf9015b154e82ddc8995e5c858b82ebd0757)
(k 8 13 0x2d146b13cef41c279d407fa68aad8b8c90fb6a92a3e07f8541b572bcbd6c4c792ac1be48d9ab0b6b02ae12a858840514034b756d6bd070341c22a3e69ab62e3f89560e03f55c6c57178d21782dfc4571b4f7af0bfc575b0680d1b0fe29f60ef6aa0586c1b2ac1dfc4069ac1c0fd1b5715cbf844f34045b56c0843f56c3b8fded8285e008580d55254ee0de157dc816b91dd5e1dc2cde2d8ff8799fb82f7715ebc1a3f671db03fb089fca83f891795c920bc3cc2f015baf6d130161a1128d6c02c444c2b87e95e262b85adb6813a309b4e5c89d787eb90bdb1723)))))))))
(br 145
(br 155
(br 174
(br 159
(k 8 11 0x7f7aee590b237bd0703f0f2b1721eee1287b8773f0f3131646e2a8b2f6562ca18f63d09711aaee1fa1856aa36886a22743cda5649df15ebd5501fb0f6f1776f07f22172265fabd553709e6591f1d7ba28879b284e51154de3ae0f31263ea138ad540fb8acbdcfc9515a6b7f87bd8085a9b43c04b2154041129ac802594d971dc4d0921eaa02fe3d81f50f2fd3782fd013bdc8985eaa9b80783de9e8055363ccec1114f8453390f59714b)
(k 8 13 0x3f617bbd92594068934296010f05c59046852cec0f35e8767b1703daa1f84d55b9250767e220ed3c1e1a960b23e65f92541fb597b6500d7b4f3b01a06ac8dd2c3d3c4bd42876c513f8694228808fa78be2b36c7b1f00401430d6f50f0f716a1e1f94209d57764cb5368dd35941bca97cc1a113b0e44f3b14209a7124d7079bdac878fe28651fd0ac7c250e2761a9e2d494e16e81d2f75dda869bae11f0f09f135f126ca72233a071373b910041300876b21a3881cdd2c3d80813aca5982597113a7b511ec9c04350c0dc0e77b61f0267107110915))
(br 118
(k 7 12 0x444e9d0ecf813495844e86218247cc0504972274b04b2f73f11a1878806974bdc4c9abeca03d44c0556a55dc0d0285c4d5d4b14296128b80f1d513054350c1352c0d0bb9092d02a96142960a089744c0abdab45cfc092581edaa9a132a1b8234d0915db0ea04dec545c9404c552d76e4308882e058489686ea05d2c5885848967143150d3b)
(br 125
(k 8 13 0x945c1f87e7a0a389c23aab07015ac7c0ec344a2e2886efe0e059c20a26038a27f1728407a9dbd89d183da878414e137faac1c7cbc186743b3e6793c7c113b2b01a3eeb928426ba0f7427e04684bc142e0ddfc2c868e257370f074b009decfd734296170c3a1d52e8762e6845e1ef62613943861a86026de6e04dbd644b8f07622098f858e213016fcc0def5563eaa0ac7c3d44c984ec27298788979ae1dba807a87ed9749ee40738809d0aaa58113b0b0d09)
(br 188
(k 7 11 0x98962e52d7c3405ea813750bd7c941c5d4be4b5a368beca3382a4f6d35c135fdb3b7b096ea0edfc26be04d7c2c345c27a582f2e4ae1a1f14b5f0e3ae5f2e52d542f5cb783e203d764bf721680f9db669d8685848a11304809f087d4508ea7d978098917cfd8885e1f877b69f60bc4dbdec3d048f89821c45cfc132f2505)
(br 202
(k 8 11 0x25259382e138fac9826128b8773fb57839f80f15f0a14b5d1293aa803b7eb8ba25752f804968a9561e4e9a1b8072ff0f88f8c7c302b264faa04d7c2e432502d1f14b895d43253d8e76be2f987c42197f1e5f0c2aa58dc9c347431c75240b10c3f86a209adfae34535d40fa88960791c30d1552f73476526be761f8be1fa7bd7b744b129921203c5ed0c3d42ad0c0fb61b868ab68a5ae812cedfc430fd1255527cd)
(k 8 12 0xfc07ad080802178aa02bb922590c096ba025a03d2caf0c4c1bcbd2c246dea8447b251705a9ee09c5aba128270f5dbf70b53dd540b61f08441c0907a0a156de1f12f091f0244b43d500f54d63886aa960b84f0c343701eb8e0f0a87fc702454090f0fbd53646f9303d4491bac85e12ea0982407370f0a8f84b370bd822e09057370f0ddfc1c1ff85e076f704c3fa17fbe131d84144450a581437070ff824b17252fd1d))))))
(br 127
(br 179
(br 174
(k 7 10 0xba2943c190bbae12d287af8220d3303dc2a9d19632ba3eaa175b432950a7960f3284df0fe587b8565371176f43cc1032226e0d3381055aa298f8941f97a833ce07b93c4fd4ef53d68533f70288e84445e8035e1e195d4b)
(br 188
(k 6 9 0x7dd55039250a58259faea89471aa868b9aa252a4de5e548323e2960759baed90cea40d0648a22beab361429f6224d9823e63e22505)
(k 8 12 0x7dcd21f11f096d7aa2288a2e30828680cc4d2f540b0286896ba066de4b0147c444198582697aa0652d742baf832660558432964affe0bade45c917c2c0a3087c49bd5065752c7eea42f2743e235ea895bc2f40ab8253fd359b8ddad0143d413fdb4446401dbfe5dce050f4b07c4bd5068762d5d6f100e1f11f18407284178444258c83f4b1704c1f5458828e20e1a25bad620f50caebfd8508feac4b2034bc961e0e3bc3e61a25d0829021faa5853111f191fbbb)))
(br 187
(k 8 13 0x12c138ce49321fee88987b2517154c95d0c84a0d1732455130c8332e0945dac1906eaa7b130945c7b175541cff4bf7340ccb87b176b07c0b85888f637253fd015191f0960bc705eebeaa1ade20be4a1f1904ad62e09d5443c70db91d019130645c942a8991433926485425d54d64a32660984b922a86a1843a16e83f0687989827112e8ca5d483f74b81e1a0681b3a1589d7765544b87b815b687ae9f88606998a81817330b405ec9523fa67aa609ec2b1912e6c7c2595a2a9b8daf62e115549736662f958882b07cccd54334b0ac553d998b95203430d23)
(br 203
(k 8 13 0x2187ea67250fd4452c642e199762ff1fa878bb3b670d5906ca9032db42960d5d05ff6d6b06753ce0592c337b0330b259fb89e3699b58337b0f891ed8e72fd0bc8c44230d170ab7206dd839b82e8a9d8cd6d91aa4cc549d802a4e3854759c25dc82b0dccf6c8c08a5dd9b6cd38433dbc71d0f087d6174bb0d5f50f4a825069199968336d84623aa1781c4b358c9282fd2537184be5ced8db2ffb9cdf346739cdcec5c99e8bd80cddae5c4194b5d6d13)
(br 99
(k 7 9 0x12c2e0ff46cb3f5588682657e52e8596ba0ed963e65998766f6588cbc0e9c77c460343cf2d0c330bb4e1e2798bf4a7cb3f50fd96bf296265488a449747c3f70683f517233355011ed998b97e4230364ec4bc3f00f9c3f0d4b37)
(br 91
(k 8 13 0x632b2044145fd36d9c0c8183a4bbb1fd032061d14eec7dec4c05b2496324e819b8bb01c6e928da229632176f65d80c7ecbdc1da31d86ac9964b03e110f7030bc1cdc0197c8f6de2ef7c2bd1d704616218bcfdc03384cbdbbb0f70f31c3122f710be463653c42c8c954461ee06299464f76961b865db70bd8e8986e1301a562704cbf7341f97b9963fd90966e25e58c81ae9fa8030d00d74176040c3f77383881030d37145a20af475c2b71007021e61d13b1)
(k 7 13 0x2743a4e4981abe760683a65db2b01cc903cd823dd1700e4b0fb448c8691113cc08a79d089e79617c7f564bcb95d8177b5c8be5e47120ec44d1330fb1307c220445cbc198b866244f4a84e3208c4cd119330fb3732dd61ba784b3712f2c65740c8380cc95d204060737057d636cadc4812f87982988c98ac115f1d13b16d))))))
(br 151
(br 125
(k 6 10 0x5c1295c5d9c2fc8927ea261e124142e0d66e3b172f3d0233b1708d244b370baca688897b0fb2e92e23db3b0c951751fb906e2ea4b282b491f06f7a088b9c202eda095abd493b2f09)
(br 118
(k 8 12 0xd2e8990c04053547e2f068b9e811344367422889b9b65d490902a26171c6491305c20ea8944d9d5c5d0bc7122868b9220a7a1a6844d324342c1ea082643152f2bc9509b73b6f666904c3aa110691849d86e3d0bc24bf2590c691e88c24170bc276c1e8592c57d8b8248c3ef540285e462e43250b51326914cc4d05e2609993b110968600e4805133f0265e7aba264cabe1fce642b7e11848cb008ffb8c455f330d2d)
(br 188
(k 8 11 0x5ec2c1b874ecce2486e491f0101aea5f224fd40d012d9b0db7b3b0223d8e87ea37db3b00abded9db3ab81a2a8265e767a6c822ea05e8a132504c8a1abe5a2e057170f8a5af8c95f1c79a752fc7aa83e27b2e7541f12e5edd47b0f85a22bede0f8892021ecec3426ec81abf7216120887a4a0247a3e1d8b444608985c7a4a3a3d8fd42bbd898a1693d0413b111240b0bab8f8849697b09db05)
(k 8 13 0xbc7e30c6e1243ded740724690164b2d3f0d54b05e180898252d1705f92179a52c24d505b241b86e5a2580e4ae99203f30abde49243c61ae9689a18ae06968b813a582e3c7b4308aaac70dd372426e4e735a44488fb9ac7f7b0fb244171f115c12f7b605e120f49168547c3097d04093f8a81fa012d0d0dc0df0c0401c76089812a484c6e5a2e12da402088923e5e125fa11ea71cd4b0490f00bda180d2d1702fd1f115def6c71ba97c7c550d09b91d))))
(br 119
(br 187
(br 174
(k 6 9 0x249fab341983f341be6a7882f7cd04f5f079adecb7a87b8177b3357f26e0fd9ec6e1a2a0da9e7d636ac93c511c8a83da097b851416d23c7e6e490f5d)
(k 8 14 0x12c19c93444c2dbd8b8261707b1306a194a2e2f83e3c45f0dd921e9eeaa17d6f8427dd0dc3730d7724258221786261ff822161baa8bf860e16c4a6e19bd8b97ee6807b9b8c8c32a97838f6199b8b89b150bc37155b0aa5e02c5c862a1a378379b1ec5c2c3edbc407d8c8267186a1825370cc2ff6d0cf9dec0cd5dbf4330cf9dec345ee4740f834b7b20b82edfae0222a27a83e21fe93d42ebe4d61f63a0d64f55b0fb6d7505a2216868b51bcbf3c2dcd5b5f23))
(br 183
(k 8 12 0xd2d83dc1f6244ec545e17b9ce2ffeb0bcba9e07d9746417038079100e04542d8445cbc1789891bd075db16d0bba200c035fd4124f0b7401a08886492c3dc640d07c221ee06bf2045865d1308f815d03006ba089783d88787ea01aff82e076480c17038ba06bfa7fa054745d03e70061db10d1622e465a07976b9c316c1a198d23a5fa034cc8e6c232e446f6178664fb95b069e71d5d88c445da588c345c1102d0a88f38e8e748b689106aae6dc87ee0dbb0757)
(k 8 13 0x7f58208cbb0eafe8feb045c1d918235c8fe867823bc6490ec331b67646aece07d8150545ebfa3fa0ab3bd80bff624f35fd1fd0ed9ded5cb12c7ac04505c63fab230cde1f6327eada0823fa67b103f0319ec4ae821a03f1fd03412495c40e49240757f5047f4cf62f65c8227e600677c2dd0ec4504927ea1e6089e74250bac1e335f90921e333f51dc232fb1044664f304a9e7829b16376230d572d0763f3589241fa092459b1030f0e320725dc5c80d7d4c924d7ac9fa80664d0942276204ee576aeda026db72054eeec77032d5d)))
(br 159
(br 99
(k 8 12 0xaabe00938be278f09caa962597e0ede1f8b60f5508e199207054fdc4d970042713134253cc4b1bc3fc3e16e83fd5f294024b2755cdb9013c9c33247713250867e1f97828295d4556c27fb9c027ac20084f729a97525f854571ea84252bb0ca117a589a7997f621bdc4614b09bb14c9a0065c01135f07ec30112a4f301cb43004cb3d0f4659e80d883d3f72c434dc3682601154f30787a0165d89fdf81f30104e55dc011969e6538797e40232e549e67baa389ba58ee01258ee016f0903)
(br 91
(k 8 12 0x1862a0e1380ee71bcfdd2fa21bc24c30115c90915b752f8aae1c349025d113039228204f0cea5f490bfa7fa13f3a5f240aeaa962607d5541c1d89d54540c93744378484e022b926c87ee7fa033c2bf2e00496b722939b722056201e7004340191000e68ac881fa3f035620155130c99601ddd10f63dee8f72e03926487a6e658047a7e0e4765b6ff970f67e0a165347e268083fbf40d88cb813b9e8697a4b528dd378b680c8a081ea58057dc2008be6c959fb9fe84b0f4057e5c658fcf41414cf69459048f52c0bdcfd6c132b01914903)
(k 8 11 0x9eda1ce067a2a14ada7fa0244f9c03549767a2a67424eb27b6e8803206a40428bd848ae48031fd2ec27a86819e8961447f5ec241e8fc15b50428848033d2a415030114a1300b7849fe8033d294241524a97184a051242a960963fa8249bb01f3419512c540cf455126ec64a5d484bb91641c0c24c9054bc15054fcd107bb17a3d0713d620a9e9f8188229525d49e12c6f13570975ebd0915b96d3b)))
(br 202
(k 8 12 0x3403db170e8271357c2c061fe649b62e1bf3471b7b680f5c3a05838a68a8bc788be17c2c741185b680c3febc08d7cc1e211e683a3e2be719d4bede31cea5f1d0b858b29d16c540f8417134dce36886e172484e2bb6f61bb8c5a491f03ec5e66ab84e0990cd14dcd155b38c5a2c93eaae2e1aaa2c88c0b02c8c430162647aa1f61dc4682431dc469a3b9423b8991ea811a08544c0588c5535ef6c1fc48c3ec24a582d5c1b54aea925e26886ea3453401ac9ec9e62643cd1cf4e1bc3fc8d84556c4b0da9)
(k 8 12 0xa91c40a464e8186faf1455408a58ee0b7617d2ea41aaae7ee716f03e22e9603c4debe247d88137b1ace2571f11705236903fc6be8aa80bc2168882e354f7b670b349a275b03f48f337ac888aa740c1c5787c7c4155b04faa1f02d92410c2ea052d11bb02ede4b0511f3170523184614f507c90c0b25ea807db6ba8a5185b5d52421ba8879a11b08aad8c22d1145446a4bc0282ebcaa1c617710502af6164ba90130b152a5a26100fdb1051ec2f85040f30e807ed882ab92cb6ec0af1e62e960576d120b42a9f6269711e62d89710b230d)))))))
(br 136
(br 127
(br 96
(br 174
(k 7 11 0x16384a7aa298580a04c35c43ea37a832a7ab1e615e7be0d54dc4ffc37da99afbe7094dc5540d6bcd7fe6f5531f53f7ef38416f0b7999a16f0b7a81e479aeba086a2ea86640a9586a1ecb976ae5dd0a98782abb7f2ec6a32419aee24a808d44c1cdb5d9ba136d27)
(k 8 13 0x26c6dba94cd402c3e46949af99e68371e8383d078f1281907a981e4e9603ce1195301ec24e161394c1f20983f67fb3de1034ba2843c168fbee9ec782dd81f8dc78933ff0ffc9c07dcd21ef9e229ffa99295a0c9b87ea0c9b8da2d6ff4f30952d5683a7eaae16e5cb9ac1fb1d85b96370d0b06d953748a2eca0b898a50e878b6ec453080d978f35053108a0987cb84144507c4141a9aa7a660f73ce5bf5cb50dedfe37b3514691fce243e4cc4116b84ec1a8e9cba82505b487f93f71be3e6257cbb0267bb604c640f9dd6d2723))
(br 102
(br 159
(k 5 9 0x25403830cbbd0f4bd7744b192f318e6c6d0554b6db9032da064a92b06c6261e832da2dbb)
(br 177
(k 6 10 0x11939c5a1697aee97982353d08025f32780763ba12ec4ae01196706125dd0ccd8d1b16c82f918fed3ddba55cd0c64bb1db1303a321859d5c30a0ec43c0ed89685a0f3dbb)
(br 186
(k 7 10 0xce1f6891e462ae5d97abb0fb1e6843c1ff9557c1e8bda9061e1ff97c4e755611339c09e08ddb43fd2d09217a5014465a3fa37d84790bea90c790b8c6263ea1f60f4034a47955857cc370dc131b96afc862133f5014c6173ddbdd)
(k 8 12 0x1b506393746f1f50f90ce3abb36a1b445c83eaaa960b07a136d6f61006023d1767bce31b58d741498323789e8918f23458c4c55070c39a038e85846046023db5af26c3d4f218cfc233180aaa587dea819371ba19370b5233cd89bab53f51300ca13f374fd43048dbc06267baa098dd3702a2f3f5136d0c4370966e7ea8602a0d623f8b9cfd44c3cafd1fa8fcbb0f907f4bccb507f5ce7eac1133d7bdb))))
(br 108
(k 7 12 0x1304cfd5b41446546261e351b4130f3d7b04c3702a7ea261e00cdc7b135704cd423254d14913007b2233701c9632020280b7602b180e508282a35037b3d1f023d9030c3b20a531540f53f1e8f2130b83d48d7c941047c767a3528c9e00d04135f196d06409819fe832d6050f5d033b08e97c612f87a483a0f5303c613d331760a07886a5fa11a284602060e92e0fd03c3410d)
(br 110
(k 7 12 0x33ddb0ae3519228e8ce6f1094c406be1a4a39e5a00f3c6ac9b3cb4be1e26d826450781625312d0e13fb0f98872e7090e843c4b10dc21632dd0bd14743ec451886a063381a294f40d014f1026ffa3f75d035f0941a116258c0607b128b765a069b60b03d4f5143f41825313180cf7746d03ec1ace35191def)
(k 8 12 0xc27a6d0046206405af9e00232bada3087a3e4d868e9c80d311e8620e0ca544c6c98895031f065741a07fe4a62778c28206dfe02669b403034c51449174642f2eca8987984d868082d37008f51474ec29d427af60ffdb2620311426466888934aa9fe81e7b39a00e3c019feaa8f3b2c24a1e8b43d610f20e03d746243d49af9803b39a1a661b504bd0320d13711761e5d9e9b52c6d03e320186e6809d81aed8c5d411c487d800437640d84cc05f340cd71b5d43e203c4f46af7b6008f47d9405619c2cd032d51)))))
(br 99
(br 159
(br 183
(k 6 11 0x3be58b61d42ab60ae2deb2cec63009522ff5131430d4ad835c40a80ee9c80d279f581a2a2fa8fccb61e26628261a1ea24454139395)
(br 211
(k 7 12 0x15434264a034d42f13050267a2bcf4040c25684020e030bf42f3f132ec3f033d6f1762844ea41c3d098040f0c4a838155b07a54042540c045e00e8c944d5c0bf404bb54d0e180fade80a863c01cb98c391ddeac80f1ad7a558a01952036fd0bd47ed6cf52c2581ea45487b758c1e82894c42bb094435dd07fc83350f03cb)
(br 197
(k 6 10 0x18c0f56c1c3aadb1414ec3b82aae760fcb0078a5b1dc155b3932c03772d87808010765e6a3eb2ff32c28c0f2fad3cc3d00d5c3c3b2b8489809b9096a43d630f5)
(k 8 11 0x1bc554b276184b2761dce68c32989c4eec77a98659292c4c9d8c0796c1c3d6f01c263d2503c0113219dccb15e2602073d4ba90ef5e2587a0f7a57c9ba0f5ff2b80e7b961547b965cbb898cbdd20ef4af2bebe4b22d97a48d7b0ca9e80818258fdca8189e829729615d65424a8b6727a0f7a048f43d403d2c0ebfe12c3d5c313dcb0695c93b0f34c63bdd886096bc1fb950bf2cf49577a9135f1))))
(br 151
(k 8 13 0x23090242e6e0fe6c7a0f6a4a91391848a91707ff2c4ccd1241317a90f424d48997a8471225b187d8371709c17bf88934e69a9130743f1ed495209939184edea80598a982309098267abe3e0121a7544c2c0f30a5d4896090dc6a2e460761f1230b3111005724318c27239b091dda909c8c5c3d162175f04c9c8c0fa89e598928c6129aa9752338d4745c8770c1075774a232e0d86a46318a98ff855063d5dd08c4c9ca64a03dcfc0f7234b08d36310b02c2e13c3b118c8a130348883f42cc4c79605e18bfe05d169c459b1624a0b13235f0d)
(br 167
(br 186
(k 7 9 0xe248ca80d573515a7a1fab43d9b570a791931f9b808919506952922c5248c3497e8355c4cad0a35fd24afad8893dd3f9b8b87f64c806c214e5d26370f110c2be35202a93911f5122b29bb1ddcb)
(k 7 11 0x231b8cb5302fdf0b74fcbe20a5fe1a57c7c47c2f94e3c4b8387a379c9c889fe00c888c7c40c5701e7ec691f1114261867edbfd3cc17a87dc93955704c0f972e3487c48c2cbd5884c1fb03e4450f10f89d9181ed19a92e4a9d96250de84e8e3ec5e9d8d47c55c0712a27820382e872c144402d7e4ae13196bf23f52b8b8ff8228ff8b81626be0bc14374ae1fa2e118981823130bb10d))
(br 119
(k 6 8 0x1220e2d84424e7074245c511243c0d08c2ab6760bdcfce12303e4c61e69d454740417af89d5fa31243c00c44beb6179a3dd5ea30d3b13)
(br 115
(k 8 13 0x7d6a05f055c288fe58a3076d444595b2c4b1150d02c6303ea8f8fd8a9410155ba9753b0b2650747ca50f9522b463f606ce8a31504694af1f570440556dd5335276120234f70300d57346180d0355cd510c37603a440c4477b181b76a63058417c5847d49103250d115cd10dd483615b02bc1aed841503b10d0150db53343c0d2deb9b9e41167bc414487dcc99a1dbaad8159161d5a913)
(k 7 9 0x3aadd485b41499ba5b6d9516c3f9716e442487944155b072a45bbb05bd05e7aa6d87d246d952a469572a4bc52d78aad811d8a586898da54a75125ee0f99b45387b74b65ee4644c98b60d1501))))))
(br 113
(k 8 12 0x2a4f41f962a59c0d0f878985f1f1849748af92808514ba452c01ad8295e17f6c8c57031ba4f7600f1755ba525d4898dd57b6936651d1aa1f63097d6ea404240043c4ec3a004ec30ec8026107cba8ea88579d87449abaf98083a1a1f0d9033180adafbf8761f1e41a01a3b3631aa44f9c0766c7c79651fd010c42604cf7b6318c49594311f3d0130d04d77b6762e4273f09c558a2fdb650cabb0bea7e2fd9b1d1f0903ba929804ced86a4a6f61f60c352f217f8be7ea624a5d84c7c188fd463a71ff3445f3b130d0f0f5)
(br 92
(br 115
(k 8 13 0x89d8ac1141586032b0ba06b706032ba0186894ec11ba80d6c068195e8805069d8835d30c34ac0687a0206b6c2018cf030f10c461a3c440f5c0f130845d407d40fbc22055d586a4e437aa4e4331c8683101aa4e4440a84ad82630c7d8548fb89cea4c945c089183083c52c7c4631183c00919eb7bab0cd919adea6683dd11d8263d390f16f3911bcc07d71103044d136584ec6e87a27de6139a9d50130fa3c6bf3430ba8886eeae880c0be435d5b23961a90b)
(br 119
(k 7 10 0x3a6701078368081681091d5b01e2de607882b0cea61976ea1b41e2606222e83bde36ac47e1e2be7633c3c41f600f3c751d1133c3a1201e211031ff0bdf3c3a1e1bec55265f6d393640e8f983cdac2259bc23051c2720c834ec0c3c41462676126dcd51)
(br 151
(k 7 11 0x2f958173d0253cc0e9e825ac3d144248d9408f55e41a098347f40d016620d098fe82318834bcc7ccf408c7f4bcc3a0986848c262a7f9263d911148c58cc826c211a286b39d8a93b04b13a95d84b1289b19383a09869b8bd0930cde267e1d97631270b0f)
(br 103
(br 171
(k 8 12 0x46261b48c0411808018c8fe8982f1189832033ff3f208d2d7a068640400c8c641a262a0188dc2dd12c2301790023a1e88e56a53d425b592a11ad86404118c846ee266e1e9b54e0289ba94b6b006b63b828b6977a01803a53f72540377bd00dc423256a495034b1309d5a17983a2a3fa54878064f713debc220cd4b6809f81de4446062600c8c040f2d8341c2edbdd43cdce18464e08f56a4010065c464a96e440d2c089799dc1a0040d6c5b308e82d880378734be273fb00c2723af0064fba0742395d500436a4478198403e1110b)
(k 8 12 0x6419b100cfc018a833620c9b8f99b62db758c95a95d8020c898fcdd5a946c47f4328bcea4dd631f33d2640f4267eb1cba31443dddc507ab2518e4556c2a52dbfc65b4009c297521dd2c3d131b27a0204c34dc5bb1027d60f316c04fc0c930041a7a28ea4fd8c3c5e80807260040c7ec131e82209586a5b41951a543cfc2317c4f1e5a8264e30a443f3ffa92512a0d3ff08c1bc2061772d461ee28741a0b621b41e220ff64943d0d0b31))
(k 7 12 0x9ea25b814a8a91fd16db4e429411d73686e009fac47fc0cc600622ef6f53bc7f6a4e423d7c0ac61bb9601099f81958196b8198cd118c4cc7c81e7a899949c258058fd707987a37eea8dc6d3f01030f3063cb546e7a3f635b0f)))))
(br 169
(k 7 11 0x4e4a1441189bded8262218929e8179bed8442407cc44040ab9c12227223e409151106ee733808257d6c0907d83545fcc102564830f50726e92bd988ca5b045bcc2b1a444fec36a75bd9618bdf7898613301a620f51d0959432ed8c179a5032332dd2985b4463e40263084e6add48b6a22b022929884ccc135b152ea72222a0996c669980fb9a7344d6ea46502b9ab6a22bd135)
(br 183
(br 64
(k 7 12 0xe5b495e70ea5f5b288ac4e1e36803bd0704eaa1ed4a581e509eb1855133698d526e95c06aa89818088a0f974dd250131153aa44ed801194a8f82a25abad849d86f619d836879bac0f7633b1b4c672be1c8c3cd3a9da8bf862b295813652704f70d0f3303d2f3cb62823130d3b0f5)
(k 7 13 0x4af392a7a068cd13194a83fa51c89540e6b0ad878cb45016222501013cb2bac5b4952d8785b633d0078acb068963202ba1723f1316c046424ec139459404d3c43457228e8798a09869d87a8008e9d85b1d5d847b7eb876ea461d8e4b606221d84d87cba89be1cd1d517f))
(k 7 11 0x9cd30ad9a9c27087d8b79a18837805d56c1a12c2761c83d430d49d4d40f900c1f39a00dbd4afd0f9e100d09bb1187ea1ee08241a62ea7622064b60d09070e68e84bf80f9750b69ef9a6aa2184444a0d0d60119364eb5e120277443130f527)))))))
(br 140
(br 151
(br 118
(br 186
(k 7 12 0x7613584b436584b4a60047cced2c10755a23577da2c25a07b883aa07a3ea0f7cdd13b911b60fb0f02e79db1345ff230fb2d331de8a199340bcd06ea5a4def078e88330f30f9017753b05d34244f43ec0b1eafd974b584d40edec5c0b8fb88b17b94b22c172d0fcbf4013ff3700a9a304b46a0102f4e1f53ff07d427a7b9837943)
(br 177
(k 6 9 0x3541943fe054635610b07b6ba7df083d8aa69244fb536104cf2169f8510f33091eaa585e198d724352345)
(k 8 13 0x331a886e109d843c03fd84549203ee97c21792a96c28211802962185e89d830918486f237905f5a114bc573f093d0161225a19b84e1a8e81e353322c7a091ab2845a6846f243b905cbc4305424fcedef6c23127240f320725bc090b3bc0f10f30ed041a2fe20f965511683e668c89de6a58461fa8d413921e41392de0b8242c1d168cc610d1913fcd3b4bdb08c0909b782e1e88c242c331239a68ba87a3f413b0fcff2345d6441d4a8c292025a961f7aa03dc81d5c90f42072c81493d6f055d)))
(br 125
(k 6 9 0x8205cd5346f1b61f4b07cbadeea05e043d12424fd3e0aa2378673f0f67c14ac7f00b09153b0f67c09b260486090f27)
(br 160
(k 7 9 0x8b4b648a2de114ef6f4d0961f245517501a308fa583f1e3083dc0d1f14892a986b09eab2424754131f50f90cd84940541f0233791aa5d81c98f270ac271347d43e409624ac25268fae883d89b79b61f2308c3ea4a6c94c9a414b611ecf22e83f7b253d8f05)
(br 167
(k 8 12 0x1112f92a61ae2c799f0f73e361be7fbe10f43ddef25bc069f9967a1e684048880865d6889e83d4fb2286b884588a85e47b130f67e2d4f9eb782e0490cfc6c8b1344e0bedbd85684c58f81dc896a7c1abc86189098b11230502da1568268c1782454ec231848636049e8f8805bbf46223f61ae5868583643e5342c03e64444d92b06a3ea05cd51417434d0503a221d861b1245bcd535d44d0b7654c2241eff21ee6f83cd843c9fc8d60b0f3432725)
(br 188
(k 7 9 0x3ed34244cc144489017644fb7eb88911750947f9d5017260f38f01a1fe0f361271d144159475d5451244a3aede23c3cc9f34750591e0b2712c1ee4fa2c51756f0bc8b8f3793bc84e3aa59bc111849c2c243d02c2e8bc504c13820245e041315c8b7b093f05db)
(k 7 11 0x4bd755193aede12938689d886a2ea1290c9ee4036864f1e6f0c24e1604c3ddb7b016261f8d8f63db79e8f84fb3f07e81fac24513e6be69713c786828058f2182725791bc25051f528c9251b2c93b21594cbdd54458b4bdc927e209c2618b4d2fd0264e6b86aea15d9d164e2e6a89aea1363c1f5252779b91d))))))
(br 127
(br 96
(k 8 14 0x13458fc128b92c27261a8cb340bc483fcb853ecdea0985c3e624148919e0a0f51554875c36d16240ec7a81f21e642ea2076cda4e460142f10a59d807f4f78414ac07c093dd86107bb786a160dcc2e10b1708c1702448e2231c446251f50f933d84394081fa23225c4af841447cb8414331aba858979e84232a68a620841413b684eaa661fb91f26b9fb9ae82e2562a9bd42123d075c0660fbccf2153350058fb8531f73f78f507dc3cc8f31fb834709fb8a71f23eee3de35dc5046b8f8fdc298f8a71f70f90f3214b03)
(br 102
(k 8 12 0xc217c981e5605a18da03e48c1603d50681ddf1b45cea83ddbc3cc94cc0e8a89e0f2b0024a0d3304a0d1d0c5520301430505f2618a191e2524cbc0d12958598b0b23aa90143150a32612958028b434f07eada2d03ec3fa02662e184948f1500cc2308a9b6610f2b03fa157543ec04cd8c67032156dbd827aa09aeb684304f543ec219b84f6cba31868780b3787c9840febd834ba2a19577be130f3d81)
(br 108
(k 7 12 0x6a59147b04c194ff458f975bcd76c80dd70977b6307d52f65042b8f517b634504941a31aee680abd8f89e1a5de1030c631b0879c23aa61e8263d7b003d94118c47124a38474664f13c3c34010697623131e8f84f4101ac6030f5d05)
(k 8 15 0xda30f06d8ea0dbe4610fd05e7b283174bdc05d4b434734ea6102ac218495d47cd2c8676448d1194187883ee890f93a90441ea85a1a0bc0be8c4aa92e69986d7500a030f1410cd3ad1a5a4cef4315a19751f3b32c56ba93c5c3506b5a7bb62a5b61e2cd22c6a2a6fcc557cc151ff3341e36210c044b8b4f0d0350649003169e3eca10c34a34187969121aba8e719498789ae11d487d99a8889610861f2f73f03c5b61f3d03fedb6354c182f741ba87a21eca0f3cb436b086163833300a8645087122107fba83cc12a1e783e6a303ed123e35ef1d53))))
(br 115
(br 155
(br 160
(k 6 9 0x18f02a9ac20a288ac51d78e437af787a6818c22b404030d15a9012ecb08784d61cf5304a0f104b5277a6e883e7544b1294cb94d6175)
(k 8 11 0xa9614fb5f30c43e4d10588dbc2e6a5e40377d84c4945d118120d570eeba317b030088f891952f6162b6a401f29a2b52f654919284a068455cd9288448c6508a54651d8abd818b89a0c23aeb721082c30ec844a2ea460f82ba2035342c67ac9c8590d0f031427bb90122621ac86d4a585fa088f60221231842eb080d48bd0fde28b242548f6720206129263ea0041624c7d49584860947d40d340f901822a961233105))
(br 169
(k 8 11 0x6b65872f6058257b25bffd49977647b2c8f35495ed8c4a9625feca19c555ad612ac84983e454fd4ec8c0303e41e203d52e4940300f5454bc92e080b17cf980bc14fb0bc30d4dc928dbb90081bd8b232d657cc592f91ecaf621a2607f4a32d112d854afebc80b5fdcb2501b050182c443f883e44cafdc9afe8268fa82bc92e080b6c68d5c330a806bb11ace5868c11508c23cf16f70bc03232b5260abf992afe82101919a2548a929ffbd9880617d48c22fd12c17520add98206ae12c610ba91820a6dc881bd87555548c20a1347c4423ff9dc3e42c21032309)
(br 162
(k 7 9 0x3080511bb194453b68918761d8281fa889423eb296062440cea3287d4d8c02a06ec0b258148c02c7ecb20a166bc1696061200c250581f3d6f750647b3d534501f5110f904a6f3d11a286f5110302514dbcfe4767a23610531)
(br 99
(k 8 11 0x17603090046fbd0b611ad28c36c4c4a90fdac405aa4bc792a4ec041a1296007246587818cb030072432c040c030db13d1964a62c632cc401182ee6f3d07a4501b798859820d07602c116434f40d5d0f44fb0302c4612018f5761a63620a2ec6f02f04c406220583c43180ae5bc08e081ea8f22f5c876b90debf263420752a765718c5fd31cb153aa3bd8bce0928af8303c12eecb5d197aa5d0b33a1fb17c55ddc231643f7462cce80a0357b10d13)
(k 8 13 0x2db09440f9225d4441bc8c14608292c0c0cbd8197b06d88197b6f1300c6fdb07c40606d4b084825c10bd615b2b5a20cb08f884834c53453159069a44888560628aea0311548a81df7ba86f078baa8837ba80d53de9a0195e8e484b750c24b520c51418ef98d84141f74b8bb061c89a620a2683c4ba078ad8464407ee88264b390d0300211e02cb3d6303c9176965d98dd41cf784ac35200a83c041e2f67ac64b004a9910e4344c0f54308284d0503014062600f44a96109344d100a4a0ddf61310b41)))))
(br 119
(br 102
(k 7 10 0x2f4a0b9d8437510c547436d28ec0110c5c93131d0bb173b5280190c564c75bcc2c2f4260406c583f2309170ccaf0b83a1a2a2746015938b1d013b1008ab69c8d60124401ecaeddd8c11aec8451dda08bb0d1581174d95d9b27e6ee3d8e88627887423a3030d130f)
(k 7 10 0x2b181e2062a9301989d7d1816f45d4edac319d87e6817a50e83ab649a44bb4108522bb02522062a761042a3e60c43bae1e018c43ac98ec59c889b20fb07c85a1e26c8bb0503c72061e28207c86f2588c1439030f1933446b6f04c8a098781e681885cb9bc651c8788451dcd176ca3b0f97551))
(br 155
(br 169
(k 7 9 0x3904f9c112255239cf31f504a26ee25412260a845647fc891824a24868ea54796083417f8a8232af672ca01246162a6549e4782c55ecad08c5e120129a169e025340b54ea816a97b95db2a4a94b1ad524602d3c41950fd4db54da8862b67157b25112e22d094c43903113b)
(br 175
(k 8 13 0x6e31ce868752a015e1a316412ae491d13ccb2723e034095d088568c4887dd422026bc1a2a3a08ca9682ef5825dc22152a4a97b24cb917bded972372e5ec940311953b0232a0ff544aee006222540f54fc245cb79b60c65eefea7217d1bb82ff7757c18113b36cae5492f615e029201ae41bc0cfc3b1849ee68c13dcc1bbae952162a70e5ed8f5494161fc53c4372c5ec5453b1ce802ae2e4dc017b5d030d0f)
(br 178
(k 7 12 0x2c9943e3718c861647ddaa061a10d64298fb58e85a659512a6e1b87837250886e1ec547ed621aca2c8dc3701074c6d63e72314549e0166b4d54b0ca89e955f300526c3a3e29a46029d58c6681fec32b521f61ecee1acfc24bd359bcaed8014f0f6c60081878f80103113b)
(k 8 12 0x7c474089dca9186b009184a049198bc81d9f806a41fb5e8778a2b4f63e02467a2784462ae878c12ede9c8763195076f615cb57b0f1115cf63e1c8ee3bb798a34555dc92f61eba02064887c06e880501aeb095874488a93c910bb8aee1e314efa2023143cad628ab59d84a3143d22014061eeeba1e8dc7c034548f01af6061e564780687bd81c88050af90f7b035d77010ba1ed67219a77222b9563))))
(br 159
(k 8 12 0xc5644b419607222a7632465ea86929931e1dc737a07fe443f77cb244cb168fd92ee02061e0127a0047f4fcec652d97a04b28d6b601bb9f8785b011da4849571df2c629def4433be59d8de219df2ce4b414491c80ca0ba8daa300c640949153b014cb75a79ac41f8c603559117828f2c0d3cd0c5451b784968636f18c942754836c96fb91c465a48aa7737b90dc92022bb2c7733cc7228215ef60248e5a48dcfc0c3c4c0f4150427012b6df9254a48d507be4813e4b1c787a49050f81)
(br 167
(br 99
(k 7 12 0x54d950b8cb25068a925058b95253198a63e8a5e03dc940fa92a0db1251300ff87b8265b1f5a9250b752062e1c4de0fd3d17d46f6fa7d9f89f6465e817251307f2c2b63ea0a01f6ea41345856c1a0f4de7111828e206228b2204c2effe0b81725051f504c3f52b8b8052503d6c047fd0c2d80879010509)
(k 8 10 0x1f09c94029588b920b60212e5a29b8b615a44945f44058287a2e37814cb0f45f6dec058b9ae48baa287ea09058136d17051100409058298c1b644875fa339f8bad8d605099623d633241637010f66b2319ec4370fd4ef6023adecf45c945406406f6179ad224a26095ac0180c88b856048bc2b04a79a7f9b2759702c4ad601c8a28259103f3f51b03eba26fb092b58951f115c01155b090023eabb004f43d24c96c4011e8b8e10109a2ace0f3f7b0541))
(k 8 12 0x285c05b58bb01de828a915c0ef40c8ab5a5841248322af608dbc07aa00cb4444c02bdaec4ba900b157b2455c0c26829520629deca71f10b23173f1528a11823d5a94b0177625d488c5cbc0188c1426dac8c06965d81fa0b0307f5e4da9dac110b2317211aa16450142a2f02c0b12462182a0592c3ef547f11783a17155ba915e110444e0fda9dfc41d0169a3f179f15b150301))))))))
(br 167
(br 151
(k 8 12 0x363d19249139343c66b782e8b053b0096b6522ccbc90fdb7b0d6de05058420b1b18f43921ed96ce13f63f74265d69ecd422d6a84a112515eef4f47c184d45b461bddbc6f76782c48ab4d0b194210bdd465a6a51b262c3cc90bcc569ec7cd4f514440bc9847421e86b461eef9ad84db6c82e8ba306a5a8bdf35886169a117429ee9322c172e1e6486a2e5686af67a8a4a02ca202f84c205af87cb823cd534353d0505b881deff585a6f82e2e8c059ee5d08339d9e849970f244b405a68f40b2335450d)
(br 169
(k 6 9 0xcd1494a311694441a5a0355cc1304441a4594e8b2522c364dc406b399406b3d3a29d82ba687a8a221d87f40220a9a5fe2a15cffc116f7337b11433570d35)
(br 154
(k 7 11 0x32c218a9c8c6a59504456834e6c429c7ca70de10f63e2531c7a1a421688e580f044f5044b878ad1f3d216b16a792517d472b61688809d8227904d889e834269288de6c4b4208885808af91e4825150140646168adbd1f3d2135)
(k 8 12 0x42d1abc835a7b9fdad4946b08f240f168b66af2de01f961d8d5ae84841362d94092d05a9b2a2482f978265d225a4a95a3780dec062c3c057013ff255f1231eab10517ae1e85a9abede022be5e6b0b116f606760de0305a68e305a6a7b9fd84af20543cb63782c2d034d11350709a5a1e5965a7216c5bbd2d00c13161e045c448d8a08b191219695a7b03f2d7a922f55c1ede9ae8484038b3b32cf60b5340ecae5a9a9ee7f60fa905c6f222d842d0f2d8038b7199edb2d4d110c2ae5b1967a23a1213505))))
(br 151
(br 160
(k 7 12 0x943e9c53df2bc1684ba960edaa2508d8ef74250aee48208f64a2be2d2c3e84a23d89514298258fa87aad0914840b58684a2094b5341f0f716be65d0f053d045cb2d08ac9249db6dec352852f542852cb575e401534750288b4b5f0f9708ff0f8d77fac22e7ff7cd60284696bff460789072e841058415c4298dfa10f72c02ab922e4c9555f23450d)
(k 8 12 0x37108161a0dc425d551fe480368cccd4512d171ac027114e3dc587a5848173c9d8790fdb01f6db75618435127d501e4d091f08a2e1381f5e457925013d79683de59217fd954e12ba04a2c0f5ff285ac163ca286dc89a26ec8116fd708a1a1f08af83283f46848907a8938161a97cc3503d7cc343e115f009331105cf03d2d0ae1e2d5ff672c40f0584b285a2fcb817d7028d85f330242e9a166a09c3c450d0d4f60d514345c170965b62f205c96be0793972716f0f69a16134e09c5b420b4242e9a1e834208f62f74da3090f8bdb23))
(br 155
(br 160
(k 7 11 0x2580f9dbd9e80fb7b05abeba0215404343fb0343b0780da80701002f67a0d550779512c5a808187ae87ebd34008186b1e230352d4437839aa1aed4945c00ef85d017b0337c061ae232496ba07bacd6018fec035501e3e437a763587b1faf35a1)
(br 174
(k 7 13 0x2ed78221d8f895775dbd03bab886f61eba020ee1eba0dc7c2c878e576f41777c72aa02007bd9aac8f8763bca8953b03efc23bc7dc569ee3699a771e217d57f457c97b93c5eed43c0576bd2c951dc3b37bd2b4f61a99a769a1aa88117b164344b95d54bd0f6bd2c5eb7fbdae8780838391aac9940d3b17)
(k 7 12 0xaf5d03e5455352544d3507054ca2e0d74286210d67212135dc6e0e147544a2e1d85d3b6b0ec50a18255409af108784d351d8382d153281a762f9b72068af369dcd855354a8484e425083e3b3d0226a120a1d8760b26a2a3baf4d16404b5b28edc40d511723)))
(br 159
(k 8 12 0x1921e0b4921e0e0d1912d248795e049c83db424879961ddeb683dc8579c877cb1dc043cfc07a763c8b75e1e822f4e41ca6ca801775e8796ea81eb89c9ba58092d4a80236de9d97a412f4fc921e0e0601ffcb592d01052caa7a65bb9e534b6543d0a8793d410052417a9eeeab22c52c544d952d3b06d5baf09762f20f554f21ff0056c659e805dcb401f34baf5b014925d5e3d256c42b3d897554b01c90f63)
(k 8 13 0x1086f0590a287617fb583bcd5917304116d3076c1421085142688b8c420a1d87ea1f1ef3d641c0c035bf43f657bd998b607bd8b63f6b22696caf60818b65ab5b041454db1ec94b74a0297c0fb2dba9d8f610b58591fb03c2c818abdd78e34d07e58fb18961730c50b79c61fc307258d6af1352c7b2b8bdce68162f8a2162e07c884616d05f6c148c4b1645195e9cb20f5e08808f65717030935))))))))))

set_option maxHeartbeats 0 in
theorem closed4 : ClosedState 279 (0x1020000501000000000000000000000000000000, 0x259648a08240000000000000000000000000000) :=
  (br 139
(br 105
(br 81
(br 137
(k 7 11 0x5b8f813d4a55c123e04d2d38121d11c3aca0214729835b8fb58078116af6497284ac8872f901d9c72c097c44c41f00e9ee09670a40f7fa23edbc165baa8be2221a1007694f702c10e0c7ca51c41bfdf380f6eae0136e0223948fa816058f883c44a1881dbc0b039036e29037137)
(br 181
(k 6 9 0x374cb9d0da42f84a08ee1cc1aae37430ec0d0ec05fc249d025195a096d0dad616989d94e10b58c7946b1be6b469730d6761aae1d886d2408020d4383371f)
(br 203
(k 6 8 0x2e3705c6e421dc5da40381102ad031ac6ca937312043e0080aef36159dd03422053c4dc1c371881f9a37f395463e0e8b7432f938d6071f3b0d)
(k 8 13 0x728dc761a1590c12620dcc4cb024083f6a710dfc046f9ec35ac0e83821a693808350253b48482343284df212620d2123a1d86837e84460a0b093107e4cb025ea9e23490c1218a96045387ec04d609188f80d1b8f846a50fc08163481e3c0b01ef8168f37104d22123099f10426909218a13107e4dd4b025ea1f605d7c37430dc561ba1909a42089dbd456359646e860ec048f56865ac6e3e1a00a9c0d6b0ca1ab207dbd47f2c737810f7))))
(br 171
(br 96
(k 6 9 0x134e5c7a5c50e87f943cc9080a1b79c3a996f690e16bd7058141a83fcbd4ca0603fcee1d040b00e3e6a38f0bd47fa52b28194b0e5f27)
(k 8 12 0x339ae763e9a19c77721e60799a56e6b8740d62879b390e2280d0f5e0180f0fc276838e029de210f30ded2be0280a8f6707edcd2839e4c9b40b0198ade34414270b3fb1ec4d6faf0ff3144e6973314d3c2264dbb2e1214710da2872940853d6be47c02ef88c296f6534405df1b97a056f1f9692941f3368f83f1ea316947e6dc05078816fa23c14164e05908421b02b797c8015044e1e62f54f107d8e12fc09044e9917c1ff471f9d2648227a8f9a80705bd8bede7097f7ce537c56775))
(br 161
(k 7 11 0x420883881670850269351a411212841ed5643386898111ed9cd4c40106d9c81b703a81b51117da5fc3113862219b1048e11a11fd42b778fe8417b670d3b07635ced041e62bc717c0337a0e796e69158060b1b0c5bc68ecb84851c05f78d34229c2c6c0734b78d28321751f)
(br 181
(k 7 13 0x106ae10c054eca10c84ec6f102de1b10abbf8810537cde0e1190b586a5ab7e924e71aab8c71f3b3107c2c862595f93540836216bdf0428646018ac421a8863e36158fe475432d570d0d4109a9fc9ac5abf9949d1a55c7e06840f4b243be1080a6b2cc0b78260860c263e34bfabb9810c184e7611c2da50cb31a447831f8137)
(br 191
(k 8 13 0x3d7b6716810ef8062f50d8ac42f6ce1a218d25ea40b78b40286a046c81217310c5681371a4622d4fe5a3023486a62022de050781a1205cc3b3fa9de4cd086cfd44eb2b99065a07fe74491d919421b15885ed9c34572067481c5378ff2d435311a36b020c57c560149203bdb3c0d08992d124760ff8ec93be7788456f6ce1a1084c1a8ff9fc34029e83605cc03af8ac8618b4a673f968c09ba7b86f1762884028dc0869172ccc439e0c07c5a53fc0d68f62d159920b018ac5ade2639068e1103fe6a7f751b0ce3fe7f1d908689d5f1590c4eb1694c56781371fd)
(br 201
(k 8 10 0xae0df23e7a760349d5ac080bf856038f90c6f92b806077f81370168607682ce228e47cd4375ac098834af90641b7e8bf1e839e1a594696d314d29a1c8d637d1834707c2d0fcb494a1b8fdb8d63718b38ca529b9decf0df447e0dd43f9479038a2f9386a82231fe01e61bc1c0f788e3688902ea4e18818b39abf835c7089da08b500f034a6e4098e2841cf1b49a834721db20d8af5f1c03b7906b72d0941e203b789c6cd121751f1fd)
(k 7 10 0x803de0083d6bef6f004b4420423e7a1373086ae05805ec3b2f5086ae5a3f9083e561a085ac9d5f0b43a8090a1869ef044d2de0890c08ce62c18ecacdc15cb4341086bf8670d3102dc55f2198a565285ea0fb4eb159e04dc1d8c66c673f9de761a40902dea2de043dc310ea055c158ece9022bc5371fdb1)))))))
(br 99
(br 133
(k 8 12 0x1dc771707c243b89c771de2c7eb42b3b9b83e11090701c251710ca455730a6840f9590cdc0bab4442484db06e86070b83e1312398de0c1a92942091f0501272014a42e093511c51cc3e194297317350e60aee03d4351f29094250f859ba1b490e098ec51b4ac9a810815a4d4fe43b0ec5c3e05624ac6504c540ae2ac9aaa80a1b09a185f95503d4152f53984cfc555907e413590fcb22abe21084e1646120ee64ad049647e4c565770d)
(k 8 12 0xea0e3a5b874e410da76d24439f0830bddd474d425089cca30d39069552509c43690d493fd086770d20d1fb09391a4a34e869a80d0fe8ea5f1f02444e4024754369730d23b5f3a90434d5c431c341f6db0f9ad0cc83e31108fe665cc8680d310866e09068e90524479641c493107c8221074926202b12fe620cc86ef8620886ab9a81d83af90c2fe395cfa2820c7c1c6256834759d05d5a0282c360da4082062346568634228e5ca3710dcb1d4a31157c5354d))
(br 93
(br 115
(k 7 11 0x3e56225069a448eba812268f874442b0191f3975033328e01914448401626378ba6ba84483132162e194701f61f75238de2212d22643e8e1105fe3e3a91dec44809a75422121581184a6ba89a220323f06058a6651dce0439158e53f9c912128f616d29aea0d8244521224827604a6888328fc08e575268590b9969470d)
(br 109
(k 8 10 0x1ec12022a111ccb7091722a1bae1e88400b5838262100e05cc03058d22123354e6de120a87c760557cf7c346449eba24cf03fdde2abe1ae2b021f5c45f32788080515d7094101a37811ae8212228a33f5c4f7d102084347f5c441f0e80d159f5f019211f0847467ef20ba84f0687ef5cc609a6c74750d7269e26cbfd3e05338a8093bf8420ac1cc54337054fe650d0320e3990809a08a8689315c509e5)
(k 8 13 0xe04175f0a50c05a189b980381a19947143ae4993c0515452b13c4340893750a93f444f9f0ea151b02d187981204bf980697c8abac222621c58221f0490e6c746919c54d74988afbf81d0f9b87b210901d208ac985eb3215b2868048e8be090d152643a2f9a28fd1af5c9c353c270936f3270900793275f117f06e278ce2a1a8a0353c86054457dfe7cec3fc98fe7508b6e2abe05464d10e83ccbefe4e0546489452b49)))
(br 87
(br 109
(br 171
(k 6 10 0x351fb315ec6d2dcee0e69068985601f5c447d6ba0912408aafa2803058060b230d5bc7ec763213c151aafeb680d151abd8ddfc0be47682ffa0770e82df601c42232607cc041e29927e5)
(k 8 12 0x157f00a023d450cb1b15130043eb780246dfa0d8360b355bc476a0dd18fd807273b324011b1fc46a0f96321086c15a093c193f8dd184f450c9d87f09d183276462782a4f31313c2a8a7f7b0291b13084152b45cb3049e4395a0b5f138d815652b05215651a832e643ca1a034540d4f31483a01db81ab70f714bf82a2920eb48b4fe51123b2b2084f10eb8884097f89f5a2a295f4537))
(br 103
(k 7 9 0xaa9eda99a10573706a7a296eb32cc341b06804c96b1ecd8c8321799dc33423455c345f1d0360cd41d063169e0625e65201e0eb4ee6e0e85e69e1213c49f321c29f663f21f31be43f5f90a46a6214806324f572f30de5)
(k 8 11 0x4f16ba3849a7855149b192b1d05e6b31a53c34f2cfb9480d2f327e883b3e069ecda4d9bdb9ca10c3fc2f7d10148b29086036e1e61dd5e9403456dcd2be9e4d8fee1ee26d3d5c1f65b83e7362a3a4efe5998fca0576c895f1d08a1b061ca1bb65f41829e59f70ff869e541e8a38305ee0c1c0703d59c01f143aeb126288d09461a664d1a3c50d2be3a1220c2b5fb572643a15b060f2c4100f1e05d7a313d5662243fd662a11e50d4d35)))
(br 81
(br 177
(k 7 13 0xac7407f93eb79327d7c7405ef269e2518a8e93bf8154505464fe0a8151d67e53902b65e53fa48be1261e61121990565fe589055666528c02ebb664c07f457657dfc7426c641557c86092f708c3c63f41fd577f2cc3395b2f2938c70afae4f155450aa0b93191bf4321baa8157b03dcae15555f0aabe27437f9f3b)
(k 7 11 0x8a561b4744301d7c9dfc2f8e80e4e648327f259f3b064128c8d8774504ad6320e72229245aaf844811f6d5040e8af29c849a0e7d140110cc43bca763b84f9a57ec94697d0d33e0c40f261527115f09d3e05b4a1bf9b8723b125cc1fd04e4761f60fe4e920c4e5151a5fd04151d397d0151d270524e4489f94ec991d832e51507482277f391109))
(br 75
(k 8 15 0xdcbd4e40a8ea481d4917cca0543fd6a3a720e4743edec3d8bd474491cbe83a1f7aa0e8e4650547525cc0e9d8ade505e75a6e62bd9c88822958e881b37f04d313ff2809e58ac180aa6e58e9a81900989c70af299ec70aa28ea49322709d2663c48e8fe4572b28811a9088913f284888fedf04d46f622e58fe6e3f994c50e8af2af9c83fa108a8641fd0c8990e97ab34362a552241b668abdaf8414485794ac44e392e1b154309e20fb0745449897b1428f0597a80be589df004e24485918493224a081937d171c058c9144571151d353b0d)
(k 7 10 0x158befe0e9a89f2506b662f8e889d82b1d27d7c2b01df50401c02322a4e038c53e2111390868e0c854ac09e4c75fc015069b8a00e0a9a3a6a005058681e4c740442a1a0a838e9a96631c64b5151d9f3bdb)))))))
(br 133
(br 115
(br 159
(k 7 12 0x23cbe87293191e5c99f1e12ae5ff42d1f92e64e1c014a63c25736e48f63870554dc7238440c7c1c8f10d0e0a0b64b0e1259cb71e8201e1ccb0300d0e0a3e6201e3c1e43dcaaea0985396795f2500e1f50ca385207110311eea39a38298f018882c891e01fb823c97aafa1c941557c29872513001c3d5053871e0539b9e0a4b5d61c1da4508380e1b050041bcb0381)
(br 171
(k 8 12 0x3f301508da3107dbd98a81d50e4912099b994a39110c4fe3b17ce4343f868220d2106b7f52d6a4e442b9641123171fc647f0d819d18ae602b9b8a22679123b1fc76bf611cd02a83521a5a294670898e28bf2219cc45a392fa0ad85f5fbaa8776a2101db402e7842dae6408148c111c8b40710e8922be522e6048fd9101484eb338ec220e060d80a02d7c1b87029fd86f058dd787f80ae602908be3911311f)
(k 8 11 0x66cc1f9e099e681a3e1222ee60cf359e1b3a1cc5c4927b8696829c50031f088864a5242478530e088183814e296821817144321291fa18b041cee0872022399a665b2a40bcd02d7e4b5a4058b864b702e616e1c0321ed4223e008523f220cb2a3e5b81a10d29ee02f34056337c0d541b02816d2e60b73d9a03110052d410142d0b69a90d1318a2f3249498bd62682f34ddb0ef444d5f04a770f2a2383ee0b4d1c82505d89d9a205af999a2451c87245150e564451917ca47c341b108227f53392a3f42589652a33735b31)))
(br 119
(br 99
(k 7 10 0x1e6176441709b4af8d202a1abe3a074549e01c0c1d279488c89d829770060593038e8121f10c7484058150da4d104e8c49818394622f65b61ff4f01103931d29914713c27809b6a3268687980d331b53d7c4981b6c0914652ef9a13d46525d6d4701f7260e60929934f1261f2b7751d27)
(br 171
(k 7 11 0x3b09c2f33b1c9259c48ea80fb9110b982b40cee444e09dcc2903c58e8894e0ffb980531670d4f03a7224c74ec05f2b5179b5888e93ce85f21fcc04262207e414ba1100a5d130737f25d046fe652031e31fa1384e727fa0343a0a238e5740d24b3a7a80d670723214a7872271d116b1f)
(br 159
(k 5 8 0x18c780caabe430368e00f9ace6d3b3bc36732281)
(br 177
(k 7 11 0x5b9b8263e0cc4d3a5b80a1a43d4ccfe4aa2dcdc1ead69e0e89cd2551547f9dcc3319a0bdb852557333218b73f52dcdc1156e66aa6b731f34f0665ba78e8115b8e88f9bce3e021d99a261bd43dc2a9d37188d60198cec33130ccc55c03d4ccfe4198983d5543913b5b984f03027330cc7d1c033bcd0167)
(k 7 13 0x1458268b9f1066261ee03ab8eb5ba3924918b290ec0e80a2c9c489c8d20e8093b9ce80e05da57ce70c5cc1d338aa0fb16e3a23ce0266430521481c8ab757e70c59c1d948de0f160183e603adf9cceae0187b85f9e7290191102ce1f8762c1d019d00e226708462e65bc582a0cc740883a797eadc0f74e886523200f3c4f1cdad011f37)))))
(br 103
(br 171
(br 167
(k 7 12 0x744417fc7f4bcc353c02c643a225d02c8a050d670340fd432a1fd787e1a5e6bfe1ec1bce06b380a871ffa712424d093c497b2f31b32a9ff7a24c58f89e0f32087097987cd341f9c7248f84e876d5b)
(k 8 13 0x5a1a0f980eae5d448f870a1c7c1d22216d084b705868059110b69180702c847c3f2fc8e11f738b69c21570d0274f0d18627d130f84be3f9a11e9a0f89cfd0e0e2dc924f1f2dc883e5b216d29053b26d037b7cffccd2564c3f6bc1dd5d359aaa111f07132225b0ae7707364140fab7cfca47c84668a83e6d473548b5b8f96d3c6d6688c8818b9b722884450fcaa060e17bb646c8f834e7119316c0b0d152d244499264f1e2c85b59150b0d5f1d))
(br 155
(k 7 9 0x2794c881110c94a48427c89dc1c0e80829912d0072200c865242448be52623f4200e3bb611052424883ce82b2f8e8564e038c407229e0065242310ad6fe14395a7703071f37029250296e0722158389295315d)
(k 8 12 0xf20047c098a5b4b684790b486d20132484dc7b074ad22087343a02075546314c883aee5a1a4a849576713c5120589402521eef55db41115d9c2f92844040c94814d38cab8f9b8131f06401e5886462184ebe4a0bb1670d1226e2786f62ce244fd5b4290522e6e02b6623180c62318c40d0380ec60aa3e91070301cc55d9c0710cc40f1916d01cd22482706318a56e44b401644d6432909c15910300c5b0531015d)))
(br 99
(br 159
(k 7 12 0x63c90e41240456dc0cd22700605c53499a0e5b18c06723e0551f030719e5503c52b00cd2862a44e1a6691e5213d480c1c005b407cdb90040f14240718c4e0398dd63c3458e248e3911c9c219e4a57c94248e40fd47a39483ea1b47b1828395f088df0507fbe5207470391)
(k 8 13 0x1dc3e3b83e56159b844948f844241c090142b821824b5a73650865208839b82194808060a3e4216e3e123287cb712a1822128e04424e4373980301250f95e291224dd52415390261f0500c451e4421035a433049381a0538af2629a4141f521771be0b2202f546947a86ece4a86338275ce2db844251c34949e413730012519a45e454c49a50cdc3f903f12aa1a398022b716dc7c09c48684a480a4495a02b9afd92879c510ed9123e438871d050d2b0f5))
(k 8 12 0x18c03810a4c5b16d314053100e05cc47314e4ad3d83fa6d1f0e59d2401e7aa48115efb0d6c04124c407c55d33c44a7938123a14801ac8a4ad7437f799e152b10802b74f3718ab70ec98055bb69392424e47e2c0134618827451c0104958f80eb38689e3179e75cc732a425b404d2809339580680842e6d204db862ce8fa23e6622c1a5d651924e03a039245899b8891f30891d1f3010d16ebe5b9990e6d6c938b75f1d091f490f5)))))
(br 137
(br 105
(k 7 11 0x887405391480115048127227b879633906e150481db96ae82b87eca47c5a9983eb5398ab58a1b524815b57b02975b50abcac8290fd8f902b202b5848877507990e3cc08a441052f90795f43d781639051e604b33c91f5e095083b380e168280e065f113135)
(br 98
(k 8 12 0xf4775b848f994051740c0f95f0050f52ebb806863684a386dc4af80cacb40f5081d1330e84889039881d590667a096bb59b0438d988381ffcb003db2fe5b8807cb14ab86805291065241ca9e8ce89089888f0d9890c0a1eb4201e94895f0db1269d1091f1b71283088f208d28c6291f003a379593d0a311cd0905cf21e76ca4433ce680ac61ea112af398457ed5c36c54db958900c472c44d9a6411db79312d35)
(k 8 12 0x1e43317086e65a0d9e66c1b5d9f02511af82d732e81cf9580dcf806caba458226201ae969c8391f03e41f5f9b072ce1c8f848860c72c0f579ad0c41ea1a1e5d4061880d890f587016e61883d4343e47f43e0ba2ccb3c98889cb3c87aed969a80da8e123e1ea086555f2d046c75f2b22c696d122bf2029fc829250580c0a865a8f3e3380a62e0d1c7c149883d40f50d0058ff48805d43ec3111396790f5db0f969a8049b51c563e07d161f30e65d9d33c1fe3eda8e368f4661d19c1f2eb6ce95cf80d67007043163d2983471f35d7a1)))
(br 145
(br 127
(br 99
(k 7 10 0x499a4cdc77f18ebec3284148a1cd14db0f976657e4ac9539c9d734d9992a333fd0f3421989cc9b23b638ad1463af8cdfd54731fe9528a0981eb42224acdb36a3b9852bb321e4468e277f43)
(br 103
(k 7 12 0x3700d7413d49e32a269b08a3e3fa79b9749b36d76c5b40222e9e6e5d01cbada18e8a7f0d2eb3ab802c648f6cba6b83fa8b3a1744c034526c55a1191f3d04a658fca44c7f0d099471f022533a4fa18b)
(k 8 12 0x26198322cda13c3eda3afe146ceba1b6846d194c8f84f0feba647407cb3454736d04f678324486db42007221a7bd0dcc14ae8596736b98985927b39b68666746d22c376d4f1166d4f22cda3e3afe8e1e83d5f6d0994f5f08b264de3a676c7436e7827d0b6eb850c59b73c9ec79906d3dcf63a2ce958fe738011703a28da0f9b240464dc0643dc7f29371f29473973ae73b25736ae6260047a6e0f6a456e68b3a0982a4ed487f0b2301025b5a909405ed8c919e83fb64898568a7f739b33)))
(br 119
(br 187
(k 8 12 0xe73303ada4e5db5001c8af89ce4391986b38f2e7368275f11c73220747cc291ac571107ddaf3999b8572fd9b8391f333bc86a783327874dc148eb684f37b68daf61b53c0c87b8a474dc9c2e874dc9b2eb69c84e03e7362a3a07ce6ccd247c31c347421afb48330f31b57c5f0f8e93968362d0cf22198362d152d4f29fb206092bed202bde07020bede461257c0e473c3715c536a2d03ec1bdeb64547cc7413a189a3786c5427d9916d5b)
(k 8 14 0x37057374f2d8f9b983b430fc58364ec557cee09a19681bb9b585aee820755c1bb9b3806438b13c662a8e969391601874031388b151d555f06eae660dcb5dc1c39cd8865a2d80b739b17c865a260e7369e1f39c5a663982e5ea368bd4f168eab8a57cdda4372e936149b87eba2ed8b69322d8e8199bcd9740b81cdd6f9c5d06b3ab81f471c8266906ad8379b2e8034f04c6d6f9c431740c5b691744f5b3f6d0dc390e51c4d9dcc038723b0d4f0a41a371f2ec5c886f5b1deb6576781))
(k 6 10 0xfb487a8a94d02d89d540d741c4d692d0e2472901f555d14a471f09030daa909693b01c1fe87fa5b075d2d03a126905644ec2d5a83fd1f910e6252d26c123b0f8125b6ad2450f549)))
(br 134
(br 115
(br 152
(k 8 12 0x68c4ba198e45a120babe751b04823049b736679a094297566a48745f1479f9a4181a3aeb32128c114a481a3aea3882fd5507cd3fd2d130ec9d331905415d90a43c411cc804988381625131504ccd7c3bc7412b214ae92e0d928981282fbd7cef1d2098baad8931d0743e9336c3fa2478141625efafd017a2548387d89b8307c09ed807ef668fcd8e8ef31098256c546d6681a1304cc99a821d3305a5b0ec7dbdc1f04fbef311dadb68745b04c63365ddb954d)
(br 157
(k 7 10 0x564aa6811414f5ce743cac802260f509a1eb3a41814191244c047c34330f6230103414f33a124040a3e125aa74923a904be409882b2cef2025647931052860d6c0701684261720eea954d12b6a795b5d)
(br 162
(k 6 9 0x6a0998620d814761eb32038c8090703b7b89c903cc16eca08f39a4a8a00e2a19c153b3d054c764630ecc43c5041198862ce83755b)
(br 167
(k 8 13 0x5ddb954d0db954d4c9680d673ad12992d19c5d3d97b81e2da0a99de41519c122d0f13b5b4131c796b31c63098abd80722bccd8499fea29b60d992d19c76b63a16c14190700514260546c767b17403cad0e58da491d83a5b57074b6397b01c27967f61fe17c80eba3b0bdcda2f96d24761fe4484c9b2e8de120e00812768a9ef5e2272436249ec362644a2839414482b988a24e841c2bb25146f6583a7d80d57658edaecc99112509dcaa68898f029420d3b450f51f)
(k 8 11 0x268c62696c14009ecd62a8a7a1682d99a1274ce9a0288905df18de5143d4449d84a0305809de89052e43ee36261282c8a22a7881e99b387c339dd7076ce1f0ae741307a8260f5770496cc8ce24c743ef6091aece669a018263a0186d8d6d041e833a9099d0273207da696876091b44d6c2d2698e755b5d0ba4786c24090c313955dcdb90767a2edc8a15d16cf63c5089b7b1867eba0b342ea0cd13b954d031f01fa118c3b030d3d0951f2dd0855050175e17eaa8d81601aa808683cb7b1815792fd9b131d07)))))
(k 7 11 0x115247c3d40dd6d759469188ee093fd0c5149a5b2d084620f9b88945bb9696c030c63e0e6918ae82a59c035b4100ff52d7818f838221f03cc4e36a0ad908236d01c4752d20bd1f2653e3ec44ba10414bd52838da99295b31093b))
(br 127
(k 8 12 0xec0b9dc8a0473ab9cc29013308a064a8741b0099898271304f0207423e0b80133450044c3c80d1c198bbf8173c99a28f2cb0f2662e2051c0dd799c189b986a1984d8c1a99bcd0ce89e318c6aa3e13ce47f09914ee444713c3673021e81de8917347c014f330d00189864d60c9104e66749d3f9386b48899d8c9019bc6d41900c4c6ce574131142755331fc732e898173cd6a29a8177f094062645912d)
(br 119
(k 7 11 0x358be88091d29024e40108866093b03a3b6b1c812524e1a024cc5b3504c5208a28f8722927310063e0f8359c00c7c040193848d8030ff13888291c81aec0986148186630dac52779a19c04ba378dba81c9280c3967012e806363181fe52764e6f88f1b1199e1a92677be0652451191)
(k 7 13 0x26ba16c0e042b0ba76d601c09881213114230d80c4f040b8c81ee031322808ded10296f05adc7839c4802dfd93e85a285b1316c01094503310c4d14181806450ca8408818df0587b9141b0373139d04c62b611674925b00c8a7200216030dcee884838bcb2c5b1a3de414ddf035d8135))))))))

set_option maxHeartbeats 0 in
theorem closed5 : ClosedState 279 (0x1020080500000200000000000000000000000000, 0x259648a09240000000000000000000000000000) :=
  (br 183
(br 87
(br 181
(k 8 12 0xedaecf07983d4c085d4ec2d10a984b752094eec6f058868f3fd14dc23eed21cafb9e7292c7e621beba8437315d4e43ae00656861f4ac4307bb590a3c1a8807b704f0f3239399e04a393d7da5fcd110c061fe0582f316f10c1fa07c20ec04e14700ca61e67f6618be4d7619d8620753b30518334a1b9e382761e881fe13d0dcc6fe14703fd6a2383f841282d0dcdf4c31586c6f0589456625383f41ecc6d1879e67a894e8f0620f3c2f70f5321ab)
(br 116
(k 7 11 0x1a1e01a791e550913cc4f356825be47e469069e81e0110c83038109e8a0f0d2040245059887b8620140807a240835ac310c53cc66408c6b42c8100c340b310f00c7d5507571ac726693c66090b12c261e558faaa0e5e1ae3c06358e52c18d6a280650a798cc31ad0485806269d59a7d5507c5)
(k 7 11 0x560485a205bd51efa1ea604b3cd15b85e57074f365ae660f00eb7330241a310380b03ab9087a9d58da750eb3a1210998b74f209d4ad1f45a210f532f70eca776368426607816074f572d41f33684816433ad23a803abe79d6b4cf0875cb715c219dd17d3330c81324841a1ee3e9780606b5806166183aba7c1a8801270cc12ce03d581a2fb70e41619ce8074f57697f)))
(br 137
(k 8 12 0xd96b8022903beb699ea60a5a56e0f30d2b74755b681e609ccecd9c05add1c815f82466a61f894864e006fc8a0190c1216070960b09b75fa502f34f5f09d0ced243d1f80b0901918ab56379540e436900381158fa869e3e99c182309198fad2530fa8633832d1c28e0f103c486ea179986869e761d94c0769086164503c1d2a88d253088870600e6766228798563ace01cac47895d4060b433b00702b700c868a18a6c8650848580f9e6aa8166f1285a7d031107a5c7)
(br 97
(br 93
(k 5 7 0x5f1b4ac3b045fec429d283e67607cc45fd64a51d87d117f090a63e62b0f)
(br 192
(k 6 11 0x136ac72558ed442cdbc4a1590812fb9e52888561ea6082b2209f424442fbe8be829efe35d9a220ff03dbe072bc7)
(k 8 14 0x2782428b6df8a2531f30ce3611558eca65622869091a53c7cc69bf7f0723e62b1140dbf590e47fbf4f2fc561e1ee2dc724f31fd0e5649e0f00e392798fe964394f31ca61e962283d0c23059631e6b5c95455119081618c79c3725515416425ea122c93c529141ee3fa5927c088a862297210aa85876d65c8d64503aa88a165ea121fe1b544ff7e1f610902010b0acbe0e3691c217f2fc0e9ee03dbd8862214081b7e369fdce0eb7592ec21b6a880f8e2f81b7efe9e29afc532b0f57)))
(br 112
(br 103
(k 6 10 0x15a593bc3c6d0909feda03c43cc8283db2901e25583fca5b54b3ee1de862b8352852da20e9cda21aba7808520b158060b43311845f90fbdd41f315f0862574f0d)
(k 8 14 0xccf44702024563323011f82130bbcea470f319a9801551e8feac3fd13c67ce40824861099be8de2123690847d2b0ad1c158085e81db91e053cd13e99c181a408798437087987d30b843cc7e5a4cf70984408f99c2214731bea98c27d1587e7788efb023f2b58308436948216d0f120cacfc2b21868fa0b31ab0f1b4013338586d902486337d69298fa6c9f4ac3e8099c19680e3e8787e0b9898e0218efa1f02a661a3c1601cfc0281570cc816d9d6908a3e959f84f43158fa660201c1e7e9d8183a5))
(br 102
(k 7 13 0x418799cda2d41219a0486421ea60f983f18d68ed6e690449e02da1894a026610c850203884fc3b0d0d1432ba780c1d48ef04f9c3cd6623fc3cdce278cecd9c2517c127e1482d0cec4092c0e093f09e3301189297e0b4309d2a486752852da8e0474ae76d208fa9a2236b6ccea575086621355c3414a180a78ce00d28d24de7337f)
(br 92
(k 7 10 0x788b4766d0e40d3b2b1d421c30cc6281068187d0360c3cac0a4312f2d694181a76be9201cd20681e0cd7110f0c40f07997b38620d3bc71b5b618a059c03c0b5803810ccbe62467d17f5a59204a4314f084cc4f5fe70065fef668845f4f0d7f)
(br 152
(br 67
(k 7 13 0x172581ca9290a66f084127e9613cc125e1982674040fb336741c12a1824431feb492023140948fa81a1541686096f502c861297a1662092f01c865484ce82d5f0c4875254836be6f7f297104b3f0f1986d3f0914898be811866f7106c04bf54a5862162f83d68de0d18ac97e2982d0d02523f81e65f494f0a69621098be0e2981e0425038843481310f57)
(k 7 12 0x7d4e2125229aa486094b01e96260443c4a5bf2f8387f0b048a68f05a18a6b90593a6aabb783c091e368124310c2cecfe524790cbc7f1feb4133a2963ec54b892dbe0713ec2d3cc434f57010e28117b7a3c5fb9128fe23c090c2cc45494d2c2f83928840094c5ae2130b0d))
(k 7 12 0x7fd3a4d5355887a911418bb11419340897c3ddbd40f3089343ec112697cbd3ace2faed8e6731edc6b83cf1c44d77298c1e673dac1878419591c2f941afa48be114e93506a60182c1f78f4a17ce1113f07da511bb6387d114d7f))))))))
(br 171
(br 103
(br 162
(k 8 13 0x2aef87ede17aa746a1fa0a6f8f41d1a87e8fc1c06ef94e6b1f29cd67e9637c143f0746a1fa0e1c81f56b37e5cfd2d64871ad0e1f6358443fd35a1dd4d41387e952ab13d3ce8087a14e07be07d77daa4ccba582ffbd4bb79f9483e4121d3c61815050e225e21839218caed64190fd1a2430793c9c22aa01fac245219add48e113f0343a391acfc471f3d0b04e9e6b893b215f0a3886a909629510f110c5293dfca3a24e07d8a55214a9d360b51617507332058721fedf411123)
(br 92
(br 96
(k 5 7 0x34993903fcd73a83e386da68f98e21e20187fbf8da2f335)
(k 8 16 0xa2375011884e63c3814c70b0d04ece993a801673686b321e29ee3388e750fb138076f08c0c0a1e21fe6f85e0700cb82c23870020a876f25c46df03274528e6f9df2e14b7b35d423cc8a23e010e5ca2931014343c41f0a4c45f0282c343c07880d0f12f54f101a3580e391ca21f69d00e7e1186804050598949fdf080b348351c231eba8996da39d5fc118f77c3d2f30bd5b67e9205b0c3d0048c0d4403c380f860a43f4df2f0514445ef145842c0721cbc1f82cc4a5bc05814c40e078f5e014160f0a216057531dd))
(k 8 14 0x1a3f00a48961482a3801970fc6f0105069681187168228f320bcd207872381e1a838bd009a8350b29312d1f02c1f69d0d4b474059bd9a37878ba805808347eea2e03c5c2ca0353f340f10bcc3c9e1e6007bc4f0f103d119493c43c7841f8043c694a551b0baa48d90f33640f16cccb85859a5a052da993ad7b740f107d8166f0194f0a3a8800bfbaa1c6d4c8164c94bfa380b08ca4c451a95d4fc4f0d19d4a4f014927)))
(br 87
(br 124
(k 7 10 0xdb9e0a4d7478e0f6d7c21e29b3c9e3de3858becd68816c30165e5103b7bee48051cd2c178a369481fee19d4717200aa8382d860082cc7076f870d6961ad2c0f426f9ac0e0201c02de4b2f12cb9c312e7a3f9fb79487e3d0b21)
(k 7 14 0x3501e0f3413bd1c4387981df71c369f84faa21084ff47d2f89d942faaf4534e008a4c44743c087d51639eafd8214387eed4c71ad1852356d1f9690990f9ce8c9a6dc7f016875f351f71cbe46897d32750c5342b6d3511dfc07fd180e0598f2e3b386903968850e1f82d0e219f1628e12f98e3f76a3899287108fd84297460b73db4bca311db4a407909f50e479d53))
(br 119
(k 8 11 0x2397c5f23b38df5611efada3ece88824a5af95e01c3124010dbeb7b485f26711c441121204fa2123b4cc8a3038b8846d471a4a3ab1b445f47418414de51afb48056d2f97c831a368b3c7d0f303ed1c23059ed46bece0eb3c1d67b683b3a228202e0b1cdabd9560fb19d565e29a307ccab0ff51804110fb1794601296d146a56901e746a52f903cd9d244c94a0266750fb4a39119d27)
(br 95
(br 93
(k 6 10 0xcf2384452a494a08b3eae07bc294c22353320459f5639c51ce0f3491ca0868a4d2aa49c3a9194ccfab33c61756951)
(br 137
(k 6 10 0x871a545b40082d3c45105c0956520382c530e0d8a73f4b0fd1edf038ab6e021f83f425b98869ca5a469338fa2cafdb8e1a7292349)
(br 181
(k 7 11 0x260d40804ab310a27e28b89020d29cd67e96171444f57461a44cab810a213d5b584eab133f09c8709cfdac0428b7eacc5b43f068d20fd1f88c047d7380f355ef88e04511c557be02a5d2c467e739ce46034e348b9693f06898050f3558210f355ef81e601233149)
(k 8 12 0x12d044e2107af64b11c08c6d4310687e31e9557be37cf47e97029203cd044e638e896010b81a01b755a88272ad447d1db50ad56a902d6e69516d096d213af4fc53d080f3df731fc08a1df1182cc524bd53c4b729843565b872225333c1f5654b1ca204c16df7dab6fdb51536e54888faa609c3adf7d10d5851a5014261e6108e882214b0fc16216f92ead7f471258a21e61d0423f05817befb56dfb460744f5613d48a6a2da3e8fabe12c02be12dbebf03de01e39e309ea9a8904a527492f))))
(br 79
(br 167
(k 6 9 0x54809ec34a889e22fa91a40b11356d144df1f82c3ec5fd09b5a3f65e35a321c2685d090e2685de98e513fe50a6a20143c0e5085e287e432749)
(br 175
(k 6 9 0x7008bc0bab5101c4724a1c049c1b76c4e2e4ea38b41abdc3823af7380a4b438093a2f3f4969)
(k 8 11 0x13d78fc51810bc6b33460f998a68f399827a808ff9e66745131f1794df1022f00a9a89022a43ccbfce179b7c05a41d60403be4e2dc8c57979843bf424788c043def9ee285351275a417aba9385f2217083ff14fd2462b9ccc17af3cc83f5ff21c5ebce5b84687014f36d2ac009a5b73cc910952c74f515ef8ab29c085a876914f15347ecc51f8566d470ff44b0382cbd4564213b147f0ef6638744e511be071342f1f1794df1f83f535104f58100ef90c2f921dd4fc9c1fe8be9ebbe2a9be7a23cf05f33eee53fc54959)))
(br 167
(br 63
(k 6 12 0x10e5124aac06af63c5e3277e8416232ac46df08d0c5e63f20fd9ecc72987982164b782eaeb43c0ee48724d871090492ce0e8521e631c92de23012d)
(k 8 11 0xea02f1c6a82a324b381129aae8dca386ad243c269a86a29692990e35111bc1756da19e8cab2af7cf6204166aab672acab05ef816461fbd80b694e0118e82cfca3fe1f829a3249ca73aecd2925e636b94b15e979ca2d36949fb781624aa404389495202d23886a16221aaa453ac43cd24148c35064bee3878ea02f1d059f9467104c3ce378e72797abe8ac3d242f0421e6ab291ad188a031a50c69d102eac231e9a42b3f9fb1246aab1f16ddf1f9))
(br 175
(k 7 11 0x226a0d42c17c65c3f2f8efac83f414341706ab21631d04fa2d0731ca63531c6a0e3f23a0bdb41f8343d4c1fa756a1e008de7edb56a22483c0700b680b2483834036a4e1f48c491f86baa2aa5c6f0c4e8d5c4971387e8bc3e89ea46a4923051c57255238da5a4903c2f56d3f4b69)
(k 8 13 0xaa0fd118fc817ee2a043c7cc0eb15f50e079d48463b3a09e8816284e512af142df4433eb4484c513c386a51416d15f0200a8882514f1204a2ab2f09e6af012be04d40d6291ee6fd58091ee3f81264c54cb3956816d12c3e7fe7471008a21634a38a20442cd5041aaaf7c5355b595616058090bd98a08a094794750be66441264833ace145d405be8850ea6394e5043ca92ad4456548e4a21f61445c42414397886cf1cce872d1356d0d22087532c511298fd823ca5a6f90c298a67a23c5cf49b559))))))))
(br 195
(br 175
(k 8 14 0x119980b1b119bc640b00cae23bf3580a5e0141ee03594b15c1a8fdaac16b20d8c8561e3a1bc59aa112caa0b1b590c8ae52298793868bf0f8acfc1a17eb229079f8346c1f068bedc0ddf8368607a58961a0d8b4bd4c0b10c967e0597d58653301511247d0b014962c8f632161ec47bf218d42c5c83dc16b20f4b06494bd7bc2503355c30cdecaebb00266ca161242e660f4bcd1ec49550660f4724a5d080f4b1ec9457dbd892aa4bc317c86bb0cc52ca13886faa6163610ca42194b28162d5ca3f23f6b20583ee0b5928c3c4329572d69)
(br 119
(k 7 11 0x124a419b78b8be3eda8fb4606c4674b75701ee1fafa5832165ba840c25d087e3626a782a08410bdaa8d3a13c5d5ca349270d07d431bd420a522582c4f050d09acd274bd52c2717c4e160642cfc6c4b6f17690cd5ac900464278f90c1cac82246589fa58680b4308c6708aadec945c08ce8863f490d2863f572921)
(br 95
(br 181
(k 7 12 0x841faac8410a584356bfb4609c3f511703414ab0acfc879413d4aac0ac368e86559a47583211ce7e2ea33a20c8421ef92c3410b257e466678f980b143d8109f783db40a8cfc2f07a4205df0bf0c031eb24108ac3cfd2e9c1f90a044b04e97061ac55949)
(k 7 10 0x7c723f2749286248920a3155ab24296568463fa13b81842811461d211260440a485ff467e1e1089302667a0ac433a5485e1086e7546b4268845e011fb4f19e99690479e43811ce92e52a67404cc5ca306c42d66db9d463f651b941b108ae74058d886fc564472a5be9272b58a92f908947563f69e074723f60147ecbdc211423f62ff3fa3014231f90f285e4328d2cdf81490f0d))
(br 87
(k 8 12 0x2dc641fb266c47b24c76f9ad0d03592323f20696e323e60183225816b4355c0b1cadc0514c843c210854cd2b71916f3a667a0fc144210a593a57030fc42c99b066690515e66427a0842c0877c16064e8dc08046402b480aa10fd92362b9d7280ad5058078a02b48511b144b4567eae14c358307cd07573ae51066a5314d324fab572129a705e9629648290cafc9be4349b0c8321a2921017020d144a6ab213d6b)
(br 79
(k 8 10 0x4b02c5c2be389e920606c66644929835192a4ce6484378664f4b0d8b833e73d6904b210673a0352018f43f172040232924e1e9520b1712c175600a042ea612c847e0112c1fab9253a07023442d520acfefc5e0d4405e0cfc268fc4d1fb78bb480b032bcafdf2bc3a4a28d2c567e7a0fc0599a90d486162e420fc21df5b84216965187f3a1fbd80510ef81637829fa49e89d210f616862582cab053f1b8159)
(k 8 13 0x36c41e29064520d035fcdbe48714724148c90afc9020d03c84f48319d069219d2532248d5060447b8680f140290c2f8e02c347b5212c179a1345dbc362d356920496ab264d40d6bcf41b817b1324085c53066aae204ab29c520d052484066ac7d834914e743345621cf021df47e7bec19a84906c196a898e4904487053531c99351d1249c4186a88871a8525a0a4333c861aa68bb4b14058c81687248289286135bc5e0414d579e251ca58730220c3d9e56052a6830f3aa1822753521b559))))))
(br 177
(br 203
(br 87
(k 7 11 0x13c1744530f0a6325203f20fc70523d4c1fa5a019ba8e639fca7662996ea8a303d6836071900f8e9f0e0031fb07ad00f8e531931c2d59a987806cd168a6560647c40a36527e0677cd6071fc0e6b4f14c3c55832830f71b2ad0653972921)
(br 99
(k 6 15 0x4e727a647e473dac180ea53691f9b341f781ee12f31076d4677874a29e1fd49eec559148a2a94f993b05e350506c220fd293128c992640506b2219483f2830f13)
(br 103
(k 8 13 0x962547804bf43acc929e4785e68359f793cbd456209469226d9d084a432103a270bd989925870bcd04921290c86d4709799dee1b302e293135d188347439253c872088249ef7088249a30949b660ccc93ed413a780c8f9d9a8c9e0c93e65adfd57f405c7ce74248f9878b70bdac18cd15f08210fef2f30441e83107844110b0ed88213a1afc560fe9a83a26a089c7cecc179a088293464d8171b21c8f42217f5992ff0e1b351a65640bc1a8d675a2385c7f21b4b9498a1e045668e172661c29494f3f5)
(k 7 9 0xab190991fd832655a4c8fcdaac8991f90a5fd4c41f93fa80508a0926d44c4189283b5591247eab50a6b4c44120d244c3c20da96eb273d696a6ad086c42520db448e491a56e1141108fe869268b884268b8868c69494f7f))))
(br 188
(k 8 13 0x2918c3f67aca338822709cbdc929e022be270b1b04485fc210ae74274901ee9601058d84b210842da443b7042ca10da856655ace8b53ea889d260c2d4568232158b856350ac6b3aa32111590ac41138d80b1b508b5a40f14db824ac8d8ac5b0602c068227111310f720f7058171e12a3c16d20a48a5e22620848a177b2b5628614978410f113863dfa1092be434f07e960b1b18406352190803412b03ace28a7a8c4f2fcc96ac84215d8849a115b885c210b3d1d41e2270168e494f05f270b1b10c0621ac968a25613eb443b1578b24f7b21013b)
(br 178
(br 191
(k 8 15 0x3fe6a24bf897b313cbd5424b909d9060ff878929d7f11c2e4910b2946990a636a115d98690c886033fb3470b827b351a483f2a8da5c84ecbfc07b82f46ca03d4682f632f2811472650455284567f667613aaca63b07fdceb383493f50640300c2d04154bd4de21613170ed565334aec1110dd4a6aa832109c32bb6396706936a146fec71aa08722f75190819064bd7bc32a38da845602c65ba0dd08ea5397219d04e99b309c3a8e6f8567e4d413b007033aa089d259c0e47e5a4a65188823ca29a0d241290c9a9ee47284fc4fb07b8bec603108a22143973b2d)
(k 7 11 0x320c954ee8f3b1dd946a8c93a5fa1092554ee8f7f0761f6f90324f1d7f0113b773344f1e0a594fe7e0fc3ee76328e08a0c0a8f1fcfc1f8fc822fe328207dc641955194fe7e42d61f8011f8221682491910492650f13))
(br 208
(br 191
(k 8 13 0xa5f0eecc5f470ee1c5f40a49920b12f92b94783217de4782c49674f6f100f6e03892111247e1fa0a0d6cc924a76088641fafafc6a7623f55623f7b205259e841aaf88867e0fb954be2c9252046a163614c3c43924fd594b33b00a5341a4a1c5343e4da98a1d8e847229a21e20a82ce5603ddec922ad9e7486328ec9d1db39582233ba9a9080705b494ca31104794921aa8c0b0289442c25f97fbc5120878844412b3b2d)
(br 175
(k 5 8 0x5e7e778ac3f1b190ac5ab50b68d3a490f0bf46b0fd0ace52d3f29)
(k 8 13 0x4f0c8323f258962c9108324f1fb5f93b18e9e0079221292ff6531cd21906684361d9253c0fd2a90bf8a11c80cf61e1907e8f7b1785e3f6ca2be8421ad056e22fb1284362118cacfcb1108083fa192d43c3e3f6767a038771e8567e0e2f082220c846844f17e65c07251407ea38195507ec390ed95c8560f924a0aca425df7250e9f1e07e841138f4bd443b1470451e0fd1ec38ca7f3f0504a324387e94201551e83e7e42d638a3c5e0d9c4531392b185658ab4d45e0a568bf625685b626a16589ac558d526b4058443fca0fd58926abfa0bcfd40fd6b3b2931)))
(br 213
(br 87
(k 6 9 0x4cd6008f754039c4d6324f8701b1913008327a16329ac5087b8bcc407059acf4fc059e87ed60121)
(br 95
(k 7 10 0x1ac02248841f82c6cfd40e8d88456ce1f9244221c1636a13f5284491b108ad9e3fd64270585ee8e40a48070282cf58e824090c843c712c4e20e0b188051890f1e9a10a1b581621479dc6b43014f)
(k 8 13 0x647cc0f3d14c0bab126b56e10c183987208564249670ce4f741248674110cc9a96e20c180283350168e49264844941671ff5903c4931cc7b7418783a27209259d644c991248210904935a1e2388435410b9259cc43a93c744e27cc84f991089e2fa22799c5f82d66651c59067518f9a0d326a9a33817bb395e3944fc078c1a8d32728228cfc27250050d24ec3edab6c1fd0839f6b3a248761b4110d1869008ed666400c350b41ef06684590c8d8859c1701c16b220885ac67086d47649014f7f)))
(k 6 10 0x5e350a4292f2fd02c970597d88861482cbcfc2f1282c25178a417561dc1611651dceeb48713c7b581f3f35898b565168d4b5168fc8562d1a94681014ad96b4353b59))))))
(br 165
(br 167
(k 7 12 0xad08dac29928671e7a0be221ad1fef821ad19b58d82f5310444768a1ec951e231983f07d77c6b5711908d8084a06a36de2519198985e970ecf643ab929423f3d90e3f578f09e572b3250e6a333247e872f6f0715c4f0cab47c4f56a189e1d95eb4bc0106c7632208eec41bad350a6b36d0d556ada3330b)
(br 175
(k 5 8 0x3782caa36321685a665e0581632169980b2fdbc64cd3327010b40106ade16323307)
(br 199
(k 8 13 0x64cd01792323e7e06636160fd2c56858d938082386a8203c71c6b663fa64a79d9923d1a8ae279de38fe281d8e804531f19076a2aa418449d0891c9ead3b231fc3e7e0c8ec298c8cc7cf4df118a6ab0655a3f3b4bc91fc3e2ac7d3c1f331b212741935064478ed8acdb419571667d1d1383f1133a0bf8270c93eccad0ca09d8190b1bcf61aaad5e1c50ef876ab6fc906a3242278cc320cabd9857193f1f07)
(k 8 14 0x5c0b52cec0ca58f9f8ad279d816378a032767f0f8fe1f3f0fea456bf85a581d0f8ff7c1636424cb140b97f9f8b413cb5dc2d3f3b1aa0161c7eddc2ceb4323f67e3e1fbf83833c50858a762b4fd8a02c6466423e7a0b55c1099ce8bf03ab8433a1cadc11858846c108c8ccf4772b8ae7e0e3f63e0fc7c0b1fa08118d858662e4e2a8fc1123217f05a1e909fe86a0a1e85e0c0b1e85c0e9e62b8ae421a8961b0ba889c42df2368fd8173f05c8c0bb7cc1c7fd688e044ff43523c189646423207c2c5712c8c8407174f3b01))))
(br 189
(br 175
(k 7 12 0x559f811352ad445bb794b5e990a61e7e4e0fc3cc91f9fd8c63503eaebc7c2d0ac6a2d590bc3e4e95878e838f66b0cd9c6b178284a050fec5fd35816bdbc17561788e497b5305a5e351466a822711310da5a259f8a2249399808962f0eebf474383f65ab212ae4162f29274ee5501625772a8bf7c464b8493f054b0f15552439253fc1fcd13346492d3369)
(br 167
(br 213
(k 6 9 0xf052f50d42b0f01d3435250fed5e3f0e14c6c8a1ab3c35250d47c141e9980908061fb8bd43321df0040a02838a6079e17c9c9524070081b675906c0e321d856ce1f0f3f)
(br 199
(k 6 9 0x420be2de570b071730e119082c6c25d148721df1187643efa9d56df9200bbe570701416591b3f29c2129f277c1a838a57c4549089c8c43866cc7e2f55725)
(br 192
(k 7 12 0x5df15c56c79ef85856aadbc2f246f80866167a408746fb38ed5653b314ea429dbf24df07edbcfc16220e559a54e016bd2f302d7a3efe22fe803ca3b8fb015fd2ede17a93cc212ac2dfc4fe279a9cbe22f597df1a47609c3dc21df112329)
(br 157
(k 7 14 0x47aad921f8d8078709a691eb694eada372858a711298b357920f43dc5925c0a1f6dae53f07a692f31a73c593f496f0a6a7070d40c1b5463f6fa17aa9f94a31bf94bff24008d5b433e50b0bfdca6d3f06c675927882279fb00a365fe93be0fd0435549259c1b124a5a4c92a4fc448c0380d2456839f8034382852d25300ab41fcab40222539fb0b57)
(k 7 10 0xa2a90b68cc7e50c2a227491244200556521b1e85ab82bc1dbc29ef9bcfe7140103ab8215703f52ede28853211f3f9292b0140202d180a11455490e43b790ebe20e568ceab088c98e3d26998581967822ab4d2643a4a148fb78521f16abafc83d6780e9a14a643a4ade1481c160386cb55c990e9477c1d8c81621291f3f935)))))
(br 179
(k 8 14 0x4d8133caf00efa890201129349c490cc8714144bfcfc0219c3c538a17e5f5197f8fe80221191d3b2043a0c6fa052ff3f05fe1fb8119c04cd94511eca76f1041604b7028e8cf8a038f6425a87ecf6014bfd6a13b3a4c08d22f0388474124bfe956a2f55e92cf8bbe2d47b678162a687b24e29283b0727987ba532946760a4092c814912c7d070ac15ed9cfd64215981e7e650a669008c9020134828c719d98381e4e9993a572921a72bd6e1920f5eb30beaa6421e598a64232331fb1f)
(br 181
(k 7 12 0x9e7926487e96261e483f5944b0870c21087947c2f0bf0c194b3ba7042c92ff324423efe2040216d50333e201408fe484028086a6aa58384c87da4466287e9d2c84ec02c1604d5072043e42feae086bc070d4866427a49be4d3bc50432e23124ae0b02b20041425aac039287071fc3e37f261c1f008c8c51123216b)
(br 161
(k 7 10 0x1c0465fe7e960e839d810a9858d21d94c852c531d838f80fdd260407bc0944fc2308ea497df214b09c49109fe835b533be83ac8539f87c8437c08760ed590e486a1d2983a764c8a6c91dab076b03f8eb5ce821058e9a89705b5ab8fe3b0edac289a954516bc3c9124b7538f84e0e9aa75fc24accff4ec6a82ecca22703eb7aa7216b4b01)
(k 7 11 0x309fbf923f85fe56bf85f2531f0317f45fe09f6621a71f2b466fe0eae118fc0894d5643920df57920fd2b8650f3f076b18e7e31d24653f1527e42965594c8712c2ffdf3f21c914d5219f7d6e10d3a3cffcb947c38ab29c39ca7e29adce5a74d6f31d0e4d0cfbe6f3f050759))))))
(br 167
(br 203
(k 7 12 0x3f44a590508c5c020612a3c2b050095e17d48b9e80110c16bc210bd4be23f0500ef8d82f05dbcf497010de055f10b85e7e362c5ec5e4a0e0b5021da18185e2985c028636164b82c8f058420be703e6a2b050766b2e7f21f82e040f8c785a3f58928464227884011b0b4329)
(br 213
(k 7 10 0x152588fc2e4b808380e0ac42220b9d91894109187e2197010303f9250fc2f1e1ee03cac661fc519c3e6a0085cbcf401d7d439bd21c0b5ebe2298720a1c80908052f3f1043503dc6b475e07171b)
(br 188
(k 6 9 0x3e178d504432706b460d5b435a36fd0bd259c02c6e04279486d0c5ed215841356d1044135a31107c15a09444e2380bc7b31f6b052011f56e914bc238f806a227433b)
(br 208
(k 7 11 0xbc91e9a2361aaaca41f8d82cab104d4a68c1bcbfcb90105e480c08a09442f929aac7c0fd02c0abe33f60fa9f52e052ff1b1fb035413d25ca4163247ede1fcb85ea5f11f828be23f05cfd8db7e8d23d17ab3c51495836348f504d401145de270b0141636860146cbd242ff789ca217dac5e339aa083517c3816294702c4a01014a4b4412694ecc2f3f1f3b)
(k 8 14 0x7e521f8dc0952662b09469290d9a816359e8075f50b82d5e6b1b0d4943f06c3cc2e439a4d41f5ab29a3134d62b02d9302326f4c91b058f8362b2ac7c670f9ab68162fa9ac6c1f8d86a16388d65ca68dbf40fd02c0c0fd4b9565e5585e48d2178d6ff47ea6482c7c2f3f0d61ee2f1a9c8d8fd8d23d1587acf129a8533fd00e362285be8e245e70fc14bd244117cbc02a09588220a6894d4290a4a32d599a84206dbe61c8e2694ecdacc72f1f3b)))))
(br 179
(k 8 11 0x9c040702e28a2a3158d48400c3872a3158d4842501e5fc5df49591a473929083321c53148e12908fc3f0fc9c10928fc0510efe2a4acd280e0bc3c52129990843ce1044e512ff3f1645fe17f99ccc059421144fc510be6b3b8fead4ce4e02368bcd4a66884eebf158fe835b324886d41a828859f14ec07603923f510de871f82e29a42a9faccd51bf269cd564acdac1c13d5d48e228a48e0292c521edf276259140e1794d3875298de4f583510cc1e29ab6b211f)
(br 187
(br 119
(k 7 10 0x12c66d419670843629038ce2e0852c0b171bc160fded23693dce1aa04bf6a19807353592c646fd68c0b3a080a036488605690388e423e084394e8ca58ae060715c9a3f0848ca42508d0d02331727)
(k 8 14 0x1b24bf201b2432da5700c5b9147f242688d3c662e1080c36c9007513f9198b801ef87dd2f920fd1f80a2123292ff6506d920852c0e3211892511ab795c5c6297f9ec175701c6f288ba4d2896c905fede2ecab208566da065be43f6e504252da3e084479264884a595ac0b144a91c9ac9d2c1ca8e481c515486a16071705e6ca07e8fc46da62ab8c74303f47e5705046864e1f88d443f1190b7c842c96b293b))
(k 8 14 0xa27e05c08513f3b0fc0b817f2040eee058532f3419f82b3f050a27e0600cfdaa0e13e0ca6420b50c1f8f838a3218acfc3e42125662896a18058fe39246a0a070d48714ec05014df0207204ab1f217f2918a1f071aac92c417142382c090e4b9bf241c43e488c84a5ac210a2967e12443ce3f0704207af1cad207ecae5ea2d04b5ede0e0390f382b259083b2d513f170a905e68ac176f105dbc0ca5c5fef657214b14a5fe08445576a03dcacdfcb9200ede0fd829f8537b2103dc6ae50b1b8159))))))))))

set_option maxHeartbeats 3000000 in
theorem result : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1.H3 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl
  · let fixed : List (Nat × Bool) := [(128, true), (129, false), (130, true), (131, false), (147, false), (148, false), (149, true), (150, false), (142, false), (144, false), (138, false), (141, false), (135, false), (153, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x220000500000000000000000000000000000000, 0x59648a00000000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal ha) (by rw [hbits]; exact closed0)
  · let fixed : List (Nat × Bool) := [(128, true), (129, false), (130, true), (131, false), (147, false), (148, false), (149, true), (150, false), (142, false), (144, false), (138, false), (141, false), (135, false), (153, false), (156, true), (123, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x1020000508000000000000000000000000000000, 0x259648a00000000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal ha) (by rw [hbits]; exact closed1)
  · let fixed : List (Nat × Bool) := [(128, true), (129, false), (130, true), (131, false), (147, false), (148, false), (149, true), (150, false), (142, false), (144, false), (138, false), (141, false), (135, false), (153, false), (156, true), (123, false), (114, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x1020000500040000000000000000000000000000, 0x259648a08000000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal ha) (by rw [hbits]; exact closed2)
  · let fixed : List (Nat × Bool) := [(128, true), (129, false), (130, true), (131, false), (147, false), (148, false), (149, true), (150, false), (142, false), (144, false), (138, false), (141, false), (135, false), (153, false), (156, true), (123, false), (114, false), (117, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x1020000500200000000000000000000000000000, 0x259648a08040000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal ha) (by rw [hbits]; exact closed3)
  · let fixed : List (Nat × Bool) := [(128, true), (129, false), (130, true), (131, false), (147, false), (148, false), (149, true), (150, false), (142, false), (144, false), (138, false), (141, false), (135, false), (153, false), (156, true), (123, false), (114, false), (117, false), (120, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x1020000501000000000000000000000000000000, 0x259648a08240000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal ha) (by rw [hbits]; exact closed4)
  · let fixed : List (Nat × Bool) := [(128, true), (129, false), (130, true), (131, false), (147, false), (148, false), (149, true), (150, false), (142, false), (144, false), (138, false), (141, false), (135, false), (153, false), (156, true), (123, false), (114, false), (117, false), (120, false), (105, true), (139, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x1020080500000200000000000000000000000000, 0x259648a09240000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal ha) (by rw [hbits]; exact closed5)

end OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1.H3 :=
  OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3.result

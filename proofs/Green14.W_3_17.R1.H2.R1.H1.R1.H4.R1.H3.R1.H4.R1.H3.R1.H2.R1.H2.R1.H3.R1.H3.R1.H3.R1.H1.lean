import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @jmillertasirio
-- Credit: @bigdegenenergy
/-!
Green 14, W(3,17). Exclude 6 prescribed colorings on cells 0..278.
The initial masks encode precisely the positions in the hypothesis.
Each round reflects only the cells within distance 3 of the center.
When several splits qualify, prefer the interval from 85 through 193.
The branching certificates have 88716 leaves before up to 8 automatic splits.
A leaf consumes one zero bit. A node consumes a one, a seven- or eleven-bit pivot, then
its red and blue subtrees (low bit first). Blocks have at most 159 leaves.

Checker and soundness adapted from @bigdegenenergy, Apache-2.0:
proofs/Green14.W_3_17.R1.H2.R1.H1.R1.H4.R1.H3.R1.H4.R1.H3.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H4.R1.H3.lean
at 8f2290c13ec0dd27234bae7203073cf96614d209, based on the Green14.W_3_15
propagation checker by Michael Siebert. This proof uses a new table of split positions.
The red-triple pass uses the padding to defer masking until all differences have been checked.
-/

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1

variable {e : Nat}

/-- Colourings (true = red) whose cells in `[e, 278 - e]` agree with their mirrors. -/
def Sym (e N : Nat) (c : Nat → Bool) : Prop :=
  N = 279 ∧ ∀ x, e ≤ x → x < 279 - e → c x = c (278 - x)
def Goal (e N : Nat) (c : Nat → Bool) : Prop :=
  (∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 16) * d < N ∧
    ∀ t : Fin 17, t.val ≤ (if b then 2 else 16) → c (a + t.val * d) = b) ∨ ¬ Sym e N c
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
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : 2 * d ≤ 281)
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
        exfalso; apply hn; left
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
        exfalso; apply hn; left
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
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : d ≤ 17) :
    Need N c j d 17 (shR1 (tiles g (low N)) (16 * d) (tiles g (low N))) := by
  intro x hx h
  obtain ⟨hx1, _⟩ := shR1_at hN hj hx (by omega) (masked_M N g hN) h
  refine ⟨hx1, ?_⟩
  by_contra hno
  push Not at hno
  apply hn; left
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
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : d ≤ 17)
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
/-- Exchange the bit blocks of length `k` selected by the pattern `p` in each lane. -/
def swp (P k m : Nat) : Nat :=
  Nat.lor (Nat.shiftLeft (Nat.land m P) k) (Nat.land (Nat.shiftRight m k) P)
def SwpOk (p k : Nat) : Prop :=
  p < 2 ^ 512 ∧ k ≤ 256 ∧ ∀ y, y < 512 → p.testBit y = true →
    y + k < 560 ∧ y ^^^ k = y + k ∧ (y + k) ^^^ k = y
instance (p k : Nat) : Decidable (SwpOk p k) := by unfold SwpOk; infer_instance
lemma swp_at {g p k m j x : Nat} (hp : SwpOk p k) (hj : j < 2 ^ g) (hx : x < 512)
    (h : AtBit j (swp (tiles g p) k m) x) : AtBit j m (x ^^^ k) := by
  obtain ⟨hlt, hk, hq⟩ := hp
  have hp560 : p < 2 ^ 560 := lt_trans hlt (Nat.pow_lt_pow_right (by decide) (by decide))
  have hsmall : ∀ y, Bit p y → y < 512 := fun y hy => by
    by_contra hge
    have hz := Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt
      (Nat.pow_le_pow_right (by decide) (by omega : 512 ≤ y)))
    rw [Bit, hz] at hy
    exact Bool.noConfusion hy
  rcases bit_or.mp h with h1 | h2
  · obtain ⟨hle, hb⟩ := bit_up.mp h1
    obtain ⟨hm, ht⟩ := bit_and.mp hb
    by_cases hkx : k ≤ x
    · rw [show 560 * j + x - k = 560 * j + (x - k) by omega] at hm ht
      have hpx := (tile_bit g hp560 hj (by omega)).mp ht
      have he := (hq (x - k) (by omega) hpx).2.2
      rw [Nat.sub_add_cancel hkx] at he
      rw [he]
      exact hm
    · cases j with
      | zero => omega
      | succ j' =>
        rw [show 560 * (j' + 1) + x - k = 560 * j' + (560 + x - k) by omega] at ht
        have hpx := (tile_bit g hp560 (by omega) (by omega)).mp ht
        have := (hq _ (hsmall _ hpx) hpx).1
        omega
  · obtain ⟨hm, ht⟩ := bit_and.mp h2
    have hpx := (tile_bit g hp560 hj (by omega)).mp ht
    rw [(hq x hx hpx).2.1]
    simpa [AtBit, Nat.add_assoc] using bit_down.mp hm
def pat256 : Nat := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
lemma pat256_ok : SwpOk pat256 256 := by decide +kernel
def pat128 : Nat := 0xffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff
lemma pat128_ok : SwpOk pat128 128 := by decide +kernel
def pat64 : Nat := 0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff
lemma pat64_ok : SwpOk pat64 64 := by decide +kernel
def pat32 : Nat := 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff
lemma pat32_ok : SwpOk pat32 32 := by decide +kernel
def pat16 : Nat := 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff
lemma pat16_ok : SwpOk pat16 16 := by decide +kernel
def pat8 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff
lemma pat8_ok : SwpOk pat8 8 := by decide +kernel
def pat4 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
lemma pat4_ok : SwpOk pat4 4 := by decide +kernel
def pat2 : Nat := 0x33333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333
lemma pat2_ok : SwpOk pat2 2 := by decide +kernel
def pat1 : Nat := 0x55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555
lemma pat1_ok : SwpOk pat1 1 := by decide +kernel
/-- Reverse the low 512 bits of each lane. -/
def rev (g m : Nat) : Nat :=
  (swp (tiles g pat1) 1
  (swp (tiles g pat2) 2
  (swp (tiles g pat4) 4
  (swp (tiles g pat8) 8
  (swp (tiles g pat16) 16
  (swp (tiles g pat32) 32
  (swp (tiles g pat64) 64
  (swp (tiles g pat128) 128
  (swp (tiles g pat256) 256
  m)))))))))
lemma xor_all : ∀ x, x < 512 → (((((((((x ^^^ 1) ^^^ 2) ^^^ 4) ^^^ 8) ^^^ 16) ^^^ 32) ^^^ 64) ^^^ 128) ^^^ 256) = 511 - x := by
  decide +kernel
lemma xor512 {x k : Nat} (hx : x < 512) (hk : k < 512) : x ^^^ k < 512 :=
  Nat.xor_lt_two_pow (n := 9) hx hk
lemma rev_at {g m j x : Nat} (hj : j < 2 ^ g) (hx : x < 512) (h : AtBit j (rev g m) x) :
    AtBit j m (511 - x) := by
  unfold rev at h
  have h0 := swp_at pat1_ok hj hx h
  have b0 := xor512 hx (by decide : 1 < 512)
  have h1 := swp_at pat2_ok hj b0 h0
  have b1 := xor512 b0 (by decide : 2 < 512)
  have h2 := swp_at pat4_ok hj b1 h1
  have b2 := xor512 b1 (by decide : 4 < 512)
  have h3 := swp_at pat8_ok hj b2 h2
  have b3 := xor512 b2 (by decide : 8 < 512)
  have h4 := swp_at pat16_ok hj b3 h3
  have b4 := xor512 b3 (by decide : 16 < 512)
  have h5 := swp_at pat32_ok hj b4 h4
  have b5 := xor512 b4 (by decide : 32 < 512)
  have h6 := swp_at pat64_ok hj b5 h5
  have b6 := xor512 b5 (by decide : 64 < 512)
  have h7 := swp_at pat128_ok hj b6 h6
  have b7 := xor512 b6 (by decide : 128 < 512)
  have h8 := swp_at pat256_ok hj b7 h7
  have b8 := xor512 b7 (by decide : 256 < 512)
  rwa [xor_all x hx] at h8
/-- The cells in `[e, 278 - e]`. -/
def maskE (e : Nat) : Nat :=
  Nat.land (Nat.shiftLeft (low (279 - 2 * e)) e) (low 279)
lemma maskE_lt : maskE e < 2 ^ 560 :=
  lt_of_le_of_lt Nat.and_le_right (low_lt_512 (by decide))
lemma maskE_bit {x : Nat} (h : Bit (maskE e) x) : e ≤ x ∧ x < 279 - e := by
  obtain ⟨h1, _⟩ := bit_and.mp h
  obtain ⟨h2, h3⟩ := bit_up.mp h1
  have h4 := bit_low.mp h3
  omega
/-- Add the mirror images of all marked cells selected by `F`. -/
def foldM (g F m : Nat) : Nat :=
  Nat.lor m (Nat.land (Nat.shiftRight (rev g m) 233) F)
lemma foldM_fact {N g j m : Nat} {c : Nat → Bool} {v : Bool} (hj : j < 2 ^ g)
    (hs : Sym e N c) (hf : Fact N c v j m) :
    Fact N c v j (foldM g (tiles g (maskE e)) m) := by
  obtain ⟨rfl, hs⟩ := hs
  intro x hx h
  rcases bit_or.mp h with h | h
  · exact hf x hx h
  · obtain ⟨hr, hF⟩ := bit_and.mp h
    have hr' : AtBit j (rev g m) (x + 233) := by
      simpa [AtBit, Nat.add_assoc] using bit_down.mp hr
    have h1 := rev_at hj (by omega) hr'
    rw [show 511 - (x + 233) = 278 - x by omega] at h1
    have hc := hf (278 - x) (by omega) h1
    obtain ⟨h2, h3⟩ := maskE_bit ((tile_bit g maskE_lt hj (by omega)).mp hF)
    rw [hs x h2 h3]
    exact hc
def step (e g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let F := tiles g (maskE e)
  let r0 := Nat.land (foldM g F s.1) M
  let b := Nat.land (foldM g F (gatherAcc (fun d => force3 d r0) 139 s.2)) M
  let r := Nat.land (gatherAcc (fun d => forceBlue17 M d b) 17 r0) M
  (r, b)
def advance (e g M : Nat) : Nat → (Nat × Nat) → (Nat × Nat)
  | 0, s => s
  | n + 1, s => advance e g M n (step e g M s)
def StateOk (N g j : Nat) (c : Nat → Bool) (s : Nat × Nat) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2 ∧ Masked N g s.1 ∧ Masked N g s.2 ∧
    s.1 < 2 ^ (560 * 2 ^ g) ∧ s.2 < 2 ^ (560 * 2 ^ g)
lemma land_lt_of_lt {a b k : Nat} (hb : b < k) : Nat.land a b < k :=
  lt_of_le_of_lt Nat.and_le_right hb
lemma step_sound {N g j : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal e N c) {s : Nat × Nat} (hs : StateOk N g j c s) :
    StateOk N g j c (step e g (tiles g (low N)) s) := by
  rcases hs with ⟨fr, fb, _, _, _, _⟩
  have hsym : Sym e N c := by
    by_contra h
    exact hn (Or.inr h)
  let M := tiles g (low N)
  let F := tiles g (maskE e)
  have hMlt : M < 2 ^ (560 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  let r0 := Nat.land (foldM g F s.1) M
  have fr0 : Fact N c true j r0 := fact_and_left (foldM_fact hj hsym fr)
  have hmr0 : Masked N g r0 := masked_and_M hN
  let b := Nat.land (foldM g F (gatherAcc (fun d => force3 d r0) 139 s.2)) M
  have fb' : Fact N c false j b := fact_and_left <| foldM_fact hj hsym <| gatherAcc_fact 139 s.2
    (fun d hd1 hd108 => force3_sound hN hj hn hd1 (by omega) hmr0 fr0) fb
  have hmb' : Masked N g b := masked_and_M hN
  let r := Nat.land (gatherAcc (fun d => forceBlue17 M d b) 17 r0) M
  have fr' : Fact N c true j r := fact_and_left <| gatherAcc_fact 17 r0
    (fun d hd1 hd15 => forceBlue17_sound hN hj hn hd1 hd15 hmb' fb') fr0
  exact ⟨fr', fb', masked_and_M hN, hmb', land_lt_of_lt hMlt, land_lt_of_lt hMlt⟩
lemma advance_sound {N g j : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) {c : Nat → Bool}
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
def choices : Nat := 0x888782b087fc4e14148640608f90141823150d8360e0c0704024ef81061eafe7ebc02cfa0cbe04100133f034f6123dc7efb1488c66f312bc5d62117b85be2d13ba83eee790dc44e9180b9b02b140b1d8e70e0a9c6f47692476501ab888ce418b9870db1e10472d91b1219a456f394aec71d339a2d2742347ce06a8c98c8561b75ae9722224685a272657e406812ce6836b12902da6413da6ab3eaf8a6552132db85b6610c7aa337161a8cf5e2dcc87e5c2b8d067391bc8e69649dce8b260984a4903f9b5444c58af4ba924fabd6a9b289712aa83d2794e59532b4c0844997d725e611c0ea62269ad549c5db28ccc5602d152c450a9160715d150c6b3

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
def ClosedState (e N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal e N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False
lemma active_step {off a j k : Nat} (hk : j = k ∨ j = k + off)
    (h1 : Bit a (560 * k)) :
    Bit (Nat.lor a (Nat.shiftLeft a (560 * off))) (560 * j) := by
  rw [bit_or, bit_up]
  rcases hk with rfl | rfl
  · exact Or.inl h1
  · refine Or.inr ⟨by rw [Nat.mul_add]; omega, ?_⟩
    rwa [show 560 * (k + off) - 560 * off = 560 * k by rw [Nat.mul_add]; omega]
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


lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState e 279 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState e 279 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState e 279 s :=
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
/-- An avoiding colouring whose pairs inside the pair `(139 - q, 139 + q)` are equal. -/
lemma not_goal {c : Nat → Bool} {q : Nat}
    (hs : ∀ i : Nat, i < q → c (139 - i) = c (139 + i))
    (havoid : ∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) : ¬ Goal (140 - q) 279 c := by
  rintro (⟨b, a, d, hd, hbd, hap⟩ | hns)
  · refine havoid b a d hd hbd fun t ht => hap ⟨t, ?_⟩ ht
    cases b <;> simp at ht <;> omega
  · apply hns
    refine ⟨rfl, fun x hx1 hx2 => ?_⟩
    by_cases hx : x ≤ 139
    · have h := hs (139 - x) (by omega)
      rwa [show 139 - (139 - x) = x by omega, show 139 + (139 - x) = 278 - x by omega] at h
    · have h := hs (x - 139) (by omega)
      rw [show 139 - (x - 139) = 278 - x by omega, show 139 + (x - 139) = x by omega] at h
      exact h.symm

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
    (hn : ¬ Goal e 279 c) (hc : ClosedState e 279 (mask true l, mask false l)) : False :=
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

private def trail (e : Nat) : List Nat → Nat → Nat → (Nat × Nat) → Bool
  | [], _, _, _ => false
  | fuel :: tail, g, a, s =>
    let t := advance e g (tiles g (low 279)) fuel s
    let a' := unresolved a t
    match Nat.beq a' 0 with
    | true => true
    | false =>
      let z := compact g a' t
      let g' := width z.count
      let u := active g' z.count
      trail e tail (Nat.add g' 1) (Nat.lor u (Nat.shiftLeft u (Nat.shiftLeft 560 g')))
        (splitLanes g' (tiles g' (low 279)) (clipped g' z.red z.blue))

private lemma trail_sound {c : Nat → Bool} (hn : ¬ Goal e 279 c) :
    ∀ (rounds : List Nat) (g a : Nat) (s : Nat × Nat) (j : Nat),
      j < 2 ^ g → StateOk 279 g j c s → Bit a (560 * j) →
      trail e rounds g a s = true → False := by
  intro rounds
  induction rounds with
  | nil =>
    intro g a s j hj hs ha h
    simp [trail] at h
  | cons fuel rounds ih =>
    intro g a s j hj hs ha h
    let t := advance e g (tiles g (low 279)) fuel s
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

private def rejectFast (e g h code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (Nat.add h 1) code s
  (Nat.ble z.size (Nat.shiftLeft 1 g)) &&
    trail e [3, 2, 2, 2, 2, 2, 2, 2, 5] g (active g z.size) (clipped g z.red z.blue)

private lemma rejectFast_sound {g h code : Nat} {s : Nat × Nat}
    (hchk : rejectFast e g h code s = true) : ClosedState e 279 s := by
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
    (hok : rejectFast e g h code s = true := by decide +kernel) :
    ClosedState e 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
theorem closed0 : ClosedState (140 - 4) 279 (0x42008100400000000000000000000000000000, 0x12410840410000000000000000000000000000000) :=
  (br 116
(br 112
(br 164
(br 90
(br 99
(k 7 11 0xfd406e225489bfbd98261e9f20fcd4c3f30f16c12f72a0f887a0933cc20fcc9674cd6c9d27d907c175309c6a00832a612bf61fa826098e9e8020143e54c26441f10c4a038489e280bec918a65e2999e277e17d6827bb0170f72f3091d3300217899799241fea3ddca5cd987584b91197226b30e9798b93a5f05119b)
(k 6 10 0xb8888626f776275ec15e407b36264e62d481f987cd482928cf09938d41287d3e48b05f4e4a264f93fce71e9297dd4ba81287c8282f7d900425910462fab339b3109))
(br 98
(k 5 7 0x3a84ff53bdb2a7829ded0d941398b3ad8c201dfc469a78fcd3815a79503)
(br 170
(k 6 9 0x7e2360626e1f5b0242117c9b19ab0f7254f627e503cf02fb133506424019a85f6127fa0483fa3f326cd414f1c4c22d927030f705)
(br 186
(k 6 10 0x635067df89819883e1ffd9e9e62f925fbc4c2e416b63f462540c4a818f99e8b4a82e4b8bfbcc44efc1711a7)
(k 8 13 0xb6ce028480535002150fd05c2b722481444177199ad8983e17a81415cf1302a17130f172339b5305c4bcd8288819ade792e0bb2061a836620a66ce293936530f7647f40c1e87ca6dd9d0642e1f0f904d7cd414790c46c0f94c260643e175f30f90240b29e3ce8110b3384d7cd414116c8d9311625335056702286658f8580f8df745f23a374142f8e0977ce30b8f8defc4d6c05efc4c751f136be26c152444c9198454c298cc24273dd903a72f)))))
(br 170
(br 94
(k 7 9 0x90840cbb532a465d31941e804840e6c7c0902404394573d965400c643e204ad80aec07b8282715cf65d90741914d1a331d9f06632370d47f1c1feb94273287b8e817cc9cbcf440f705c71703ddca02803e5cfbf06c5f30517cdcb9f8e0e8bfb8eb93f1513)
(br 84
(k 7 12 0x33432133616d524a0cbc83212ae07a439b26c03b207761a80f79b03750352fb5f31fe805888bfb21f350f7650dd6f167cf89f0b006be62b7e06f10f909f3cbe061eed12ac4a0a9ba2e06be78e00f9030f76f16785ebe4096c0355f382703cd0d6657cc4416e1103cf5f30442e5fd3fd3f13)
(k 7 13 0x7d41efa2063a8119b0d19b0f9344bcc4db2950319eca689af9e0fab5cf72a06be73e1ef440bcc4744059ca0f717988e882a179937ca0f711cf9fd023a20456f3d7cc0c1100d7cdd4086b79ebe6ca5e086b6ca2ad52520547fd3413ad87e6d3abcf03c9)))
(br 176
(k 7 11 0xc019d47de7c15e5e74141f703eaf3e26c5f6ae4f8983ee4dd3cb82dc8ca0301e23e0b6221e2873e5215c7c148fe38bb430ea3eae07df444f5a700ca44efc1c0501ee0a223f2e4ea258054abe1949496751f06a09c504dd42f8569435e71119570133507bb44157604dfe44f04cff3378a1103008829ad38a59427015a3524f75432f)
(br 168
(k 7 11 0x965ea0a026965ea620452c311dd109e3ee5d822073e53989480fba6818ea2681cf97e538e988ea27c1d9b0301006229638cfc5b87c97efc3f1d130559194650113c5da22c7d5a07897716cfbfb3588296881ee0abfacf11430c5653d022b667b280ec8027de4d1f705593f2f)
(k 7 10 0x589721e0103c9f01292c4310289ac81667d7e022fc0c27049887899d207a966fc0e89cf9e83807d4bc44a41f52340200a350c2ba940d7c144d4a8bc9b6ca5414036ca54c45d64fc5c828c404e3ee9a063100fb9bfa707044569ecc8088187b8be8b0473e9d0cbc32ad87a0f17f4b717a827d20e2f43032915)))))
(br 132
(br 164
(br 98
(k 6 10 0xb5ad7b1ec4c99a90264880b32c5ad7b03f8a21ccd4b2a04812db39a695244a51b955fc53e6c8fcd681e0288644d9c515502678e6985305308bcda76a4cb16542fd9a303)
(br 90
(k 6 11 0xa370a655d903a7b864e0613dc75520daa848b6a90c209988c23a4e17d80a5ff52ba098263a1e018265b313712ab662d4aa928a3153460a7fe548bed3dca9952a40e828dc0c1d136179)
(k 7 11 0x648a81230898b8b6310246c1a67fa4e62138d85c97dc5d84140ef43c8def41b98a54ffc53ca97992a0ea8d2a3c82703934e5f86c94c0f268c810d83fa629b2664e060d83fa2703c9c70f7052f16c360d8a30ede818785b312f40cdc3b0127ea79579071922daa6f46ca33b17b461e4240b9fe819fca8c29505e7e1fe8ef78e305e1ef929503324bd9509a30523)))
(br 170
(br 159
(k 6 10 0x9482045bcaa121fa041f94886425740d8482fbbd2458a2ff088292d48bd0f1481f0b0b8d1679282444156c1dc48a40fe55460fe97be3c099f8b992610b094863505f6be60f709110565)
(br 109
(k 7 9 0x62886b6449548410db8422e0b09bba1fd678882801112343f60b84416640b93f25fd11053f30562012a90ae83f8904e250919ae82e6ecfaa83303dc24551fa182888982603dc14441ab795407b8288a188def1cb2a2e0b0260f705113f2f)
(k 7 11 0x373ccd8991fcdae81f38908fcf44f8297e42a614d0c715f9082a7e115b07ef289133ba61e5ae87e224cb0c4a1e076f43f2f0767c29bf0537e21cf8bc440c4f858c36e0fd3ec22e018862643c864ef2810b6a9e709f349481375545d3f09110513)))
(br 178
(br 161
(k 6 10 0x192619524a2dab8f2960d88d0ba584cfe57e077a0481296618944c27ab89d3f3278752c1d2a82e7e26060a0b6264a13c04b94b1261f23f130331)
(k 7 10 0x4a58160113e16967a02d740f9551306caec9898093d275940664130051713348591e02c982c04fc6715424961280bd3828a604053f04b261f550b570a606093287702c3c477a565290fd32f214c7e06519bc7e0fc4c3ca2931658907e5e2b8de961305014652969110f22501898a92d9287af2d208b2d2c052db047b77655543))
(br 166
(k 6 10 0x1340c364e790133d05e3886220a04cc45e690704c128241503690f23c047480817e913348381eb48b82c3c4328aa26196340312899e8b8654309195e97780c789a050b2fbd)
(k 7 11 0xf57e0f562963a02652035a006090107d2cf41071cf4554b04a621e260e17ad21e34972bd13070ad95518450cbc3d013bf030f02295030ef2a1788b2a1948a8ae2be393e0508622d20455c348887dce8817c4ee4145709832878a188cf8ca810790da4018798a3483c4450c6540abdf9482aa583c2913bf0715464b1c236608aaab809e3aa8aa3511432f0b)))))
(br 102
(br 196
(br 99
(k 7 10 0x13c6e752747ea0b3610ca423069bad813451185e61a3253bba2197c7cc0f726674640d539f50bdd6a22b34fd502ba4e3240f218fa938a421cf802432f115a49b0d2f30be6b2d114982430f705a9)
(k 8 13 0x2d8e229351e41240886f26884b4803a1bc82436d404c13cd04cfd409c79a7cd4928165702d521a5489bc8b505e63543a94f50d3a216099384829a913c08283e05afa6c675b0460b1f05e16bf52048272daa82f0b0fd4929561381496044c0f0a42c1f33a2b48a7a90a52f0b5f1524a3e0aa3b4e29670d410374ebd8b527ad4d5a183e10e754c9d5b0873a3f270049d430fe6861788c521a3f526b761fa81abc904666c3f1547eba2a886999d192775))
(br 164
(br 202
(k 8 12 0x67b24c45f60beed4060ffcfc4c4549f88c727940bec0b8e02e491863b273cbcc5a9aaa4825f607c4f8e179e4829787b82f32a463de7fe0bc4c3fe099798bee2f4418e264e4a6789d128fd4896649389bc84e079559c554304e626e123245e6179b25749c0a1999c3c2701c2ab66e077a07c269f66c81b9d4c53ec5f2265e623d7bc5f204d7c3e9f65f603d53ec19a311e73e24f3ef0705ebdc907ff6a2fb09c58a81e75698ce03fbc0fb9138b17a7)
(k 8 13 0xc9bf2a5021eced682ae38bab4638f8542aaa47eb4a6e4a30643e03c4c3e0faa8be39182f9c9207bc1f92ce943d3709f79217dc5aadf82eb9324be4fc0b899e41f751b996d916c2e26aa4088264d4aa97d9a6c92902fd8fd496a5037a4f83f03170f703df24171c14ed43e6865f364dc2daa99e039d014c42fd2954bb523f465e03ff1497f79de5f90062713e98bbf2e4fc1bcd86f6a1d6747531324525da91fa307))
(br 176
(br 84
(k 6 8 0x52bd17252231787b85f64098b537a0788be1f2323d4bc3debd71c0aa819f713fd0861f2f0f710ca91f29c9)
(k 8 12 0x1e3f31c8c2103fc5dc40fab8551307d5d0429032ac82277503e43071c4465f62f90ca45751878de8572187883e54a194e4df80fa0b88e3160877a9ef460bf6bb1f21a7a83e43bdc710c291f08c537e01c7c878e6a822a0aa8f90dc7267c34ef592aa139920aeb641d3bd790f10aaae5f615cbfd8a2be4948ae3f13c4e86ea5e4589ee5fa10cfc3c43f2f1d41721aab881f21a7b8863fc92969))
(br 180
(br 220
(k 6 9 0xa1b9880f9c6a4140979571147114a1b48265ed568752649a88a3f4c86e0f93a181dd8712708c7a439b75)
(k 8 10 0x2f1260e2197852477e3aa041fa27daab887a0140c3e460f09cbd03431d2b41491df843bd1796413231d17c5543718f900f21de8865f7e1645e860f0d22fa703c877a2dac898e91a671141ebfa23d49e62f5553aef81e74a189b8c587a1f90c464e1f855bcd497e06877600e6c675b08c1e3887d0ea55c219482f54322b8b4837231e8ce189b8781d03de8a4315906e623f234313c7))
(br 156
(k 7 10 0x6e2ae7500a17998e3898ba12dc426aa0e2ae4b098480c3d9c0103d030bd4c44c1c0e80e0e99e389919b8028c5743104d0554944b7904caa0fd4620e713d04e325d15427313d23751f)
(br 192
(k 8 11 0x8651af82f07db33f8e3ad19e807c7031a78b0171c744c04da663de18863a7462b84c0789989b21f03caa260b8e462a81e622f40b520798863a7de548aa62156a77c75d3a314e5e690ff40788bcd169cc44307dec58461a40a753d1d44d14751db963bb2c4d550c050b913251d40cc43f1dc4079d4d93898e264e6200d465e232c828a95f504a264e1549cc705364e219898783f5137503bd3f)
(k 5 6 0x5fc7d1086932f0a6dcfc324a50c451550e7c1572d14750fca4775543c771)))))))
(br 92
(br 99
(br 147
(k 6 8 0x56a4b44186b52421d18a948114304524519ba221ee8a5e078221343108110f74507092cf029891eaa013e99fe988bd183ee30e890213aaf283e2270f71123)
(br 167
(k 7 11 0x182753d044531eecc2d2c25c49d66c13b378b1237899e139b05090143a814666c131360eea7a149a69b754b4f11abb7b28c3fc90882b2813c3df0c1427e1847366181ef365eea05e167a8d4b0220a3080a1ee2e1fc68997e02c0f5b8607b7e161e83831bfdd1f02c4c0f711bb270f6aa448a40a7e224539223cc7dda229119d112299f615b)
(k 7 10 0x3a80f711050a425a7896b60a234cc8d0f04c5529a4853a53f4b27670a44b099387e57248971a12c264e5eba8b8fd89d2584c9f140c57e4e5fc4a2dd8499d4d8bd9d30c3dd374616454179212e753612f0c3fa350f711055f)))
(br 109
(k 7 12 0x224e13a7a184210ca4232c976537e3ee760fb54554309d1fda9ed0ca56c490580b432f9f8bd2c9f81ee468f07e865f150c32fbd0ba303a3f043a31510c2cbc3dcb22194e4902138865f0b0f813a7c8d50cbe618f9787b856cea197d642757d44f9a943291105)
(k 7 10 0x281392d7d044b1b813a5ce97ac286b6522798617a8752eba2052ceae0a70c2703fe7e52ce9602d0eed6e2c5b15c0b0522a0bc905e1ee5914888982c082fb2da08c417dd4ba8922a6f42d4627552ae07b80b0f7a913110525)))
(br 127
(br 99
(br 77
(k 7 12 0x453c5b0463411a5534301b8790da6521fe0281c462e219540f488454c53331d0d06414c14b68d1b8e9025b468b9986111430152e828846e198bd580f9378124c170bc47486a71a1e2604d3c2ad283ff1a1e13d6c27a184e34a581534b)
(k 7 11 0xab0f8821b78828dc170983a170105c343d4c2342e623fd0f0fd4bd47d83fa3ea1c45c3a7fa9f20a0283ead30f10931fd0f8d294b0190503b568d0f9b01fed29faa04a55f80a2f1a1e96821541e5e62905c410fe8fa83fa25eb05a900aab208521fe829a809b20348a0a4a2786fb29bab07fa0a6a6613d375626c14d50c4907f41304c766c5953af53c144f294b5b))
(br 93
(k 7 12 0xa274ccc413988b171058117a2e0bbfd8198bcef74c38876f7ac076f52cff524c3124c45ea1b48aa5e9f83fd18af7150d2c1d076f4349c6f16092c295411b21a0267fa2eaa34ccd24c44322886d22282c86ae0d0a7113f518a540692475844c149425a18134310c7d7bc4b0374c25a1e187f8864b1274c4bc39329)
(k 7 10 0x22c5209c5c7fa123505513410cd172731125a494d305283860a775899398c081f507d42e3ee0e86a0892d24884e6662127605c7fa6a758484ea90712c8993988132754e8928068be9d7a592fb04b4154abb88291f54985c25bb5040f7271d138105)))
(br 107
(br 84
(br 192
(br 42
(k 6 10 0x2d822711fb0c73f2318474311f81702e218bd89bb4a3638449d18ca848221c71c227ea3bdc58e119d31cc41faa3fc4c0ce7d6f640687e26b69f2c23289dd15b9503)
(k 7 11 0x2a744a707b823a9d11129da2c253af5a32a3b4063ee2fb3bcc403590445e048c2263a09bb45917f78224bb0858ae228981300ad87dcb8d3827310110b7b022b6073a16c4cf623dd4eb606c208c7a2627cdc813552ff13fc2fb2ff0f53e5d41a5c5140d29d16e40d2311a9d18fb1849500c76f4614aaf5c43095222950359eb))
(k 7 12 0x2fdd100c26b21840c6113710231e604cd205febee261ac27687e7525f7a27793aa9111da134904c35869ced0531f08a7c8b665d90300a919c6bd71c33d6cfd45f622089de1a4961133fd1d184069500d61a71d2a4c2549840c3fd314ab8827c0d147c114359eb2f409d4e885953ad952061144753a22229d6c0f7538188a23d1610e2236503e16ae13951f5))
(br 90
(k 8 13 0x71bd348e262179524101868ee5b6903492620b6061a6904910899380d2f3125856cc4ff47402752ea032f09c2fba901d136104aa50447ba9d840c3401b082352d20661a751d46391834bcc92264e62068c3616908209f0ef5844c690901ee4e9516e745b01d0d270131d0d5b5fb61030c2b617d4f4f6e527013615b0305e609ca9384989fe8b805ea44d0407ce89d363144ea40c272f45f608af9d4ba811a902c9b4561691f5)
(br 99
(k 7 10 0x4ead8e80ed386b08a72709b1ff6793d58bd1701a2ae98bd3a0834837ae9ea62ca77586e3ea0369c3f14ebd1feb156d547dc5e5434c9c5c1396f4f3c4a8b80993c59852bd60dd8ab61c514491327d3a70dcca1a43c4133714fa66117271243e04c74dc07ca871e561175b3fd31)
(k 7 11 0x3a8a7755ed4c5a545753884571e87a265394f2a12ed548ba089dcf05c2f54e122e82659507289e9e294e0e94e2fcacf0fc44e099b94e2e1266ed05dda0279530918aae22e53849d3cf1ca2e49611d133fd315b))))
(br 137
(k 0 0 0x0)
(br 99
(br 77
(k 7 11 0x10c518423a3e7a2a8d91923084f41143bb03a420ea182a1883892458a8e878211d031ddc7088b918985e0f6b7ac1182608afe8d9982aa2e198665f1f31b356990c424641987c0fba0fe083c4fc8ec9e81ecdee9869bb30f7043d3744c3c3dd95d1d0d)
(k 7 10 0xbd261e9d44514c3292020f881ed93d0ff56c34743da19d45b298420ea29e80843008cd6c1d3d0d1701a06df8920d49d69482e0e014150bd48a92620da700d5b8b18816f477ac60a7823054a813a33612404263e21e90c33088081e43135b1f5))
(k 6 9 0x5d8ea218875a7506bcbd835bb0762c43075d41af39e0e9d48b04e1e435bc3046c213aa8863510c531d774f49c75e4079ba8b3d278113034138688127133109)))))))))
(br 96
(br 184
(br 92
(br 158
(k 7 11 0x7c5fa0730d7e1f2303eab0f5590ffc1f707b82a38b20c97c2c2b1b80c3cd107fc3eed6164143deac3857d648e961945fe4f519165120223878448fece91c8f94be406482beb25dabdc0a8e17ce527018b2ed1f5fd7f93154261d1ac1c1b8fe84c56462a82c3f5134711)
(k 8 12 0x87a1666c044c65339181904ccd648f03d41e21db10103f6289230a559bf0648c528f875a55f0f10385ab82ec3d5bf049b0706f5b6201d7c65c1010067204d89188132af89b17db28daccc80a1b12ce114808967080c8b388e0441407882c8919c87a1970c991101d2226462e02d4a9619785867a3f91c61878949c2b202bed53f0dc37205068e1d53fcb637079d04737834f6a89d091596b02751b0f))
(br 132
(br 161
(k 6 11 0xc36700282121070c2591c4e26f2275040723b48491a051b81888062080c47690933026f201da4240fb4e8d24e073203ef2a0e04a5c8e02028c447411b3440947696d)
(br 164
(k 6 10 0x2405df9a804828f2828e029047441231b026c158918a5940f35af6cf07e0b05094701235531d0267a33826948c041b0580f768a9cbcc0f7e97912e1eea7e11b95a0b2907)
(k 7 10 0x73d0080905b280b05032308c012f8645f0ce2846258be021e222119c4712f87c3c4cc2d5c47006662949f143581c89e872c9b881c8e0214a12ca02818ae65898b8127900c9c758480f109cf0591233f304066b3e5273ac1ee0aca12052cb5a3859424071f8184cf423f086a01ead6ca1312c10199)))
(br 122
(br 164
(k 7 12 0x9c6008e9ce0ef626123c6008e82848e3012941d9c1aaac22bc86dec4c0d829059c2747dc1ee0a12ffe05301b5671c6026b8d9144f9401466fc3b808e803625f8043c6738c3a26298c83e78bf3514a2a172c41fc6024500abfa3ac1417d75f71b03cea291c6023d0f32454c2f31d07ad01c4503af875071f070ddf180852cffbb803c77e37c3fcbee2fd450e74fb7507190b)
(br 84
(k 7 10 0x33a0db422d486dd4412781ececfc33ac454c9384cf5d6ce8997b13dd40f03e6676a40f6776922990743f3de4016187ebe64f992a6bef0642c4e879227ebe61fa0d9ad522455e56943f05c6e1e573f50fca90fad09)
(k 8 12 0xe81e5ea0499c3d42093679a9eb06cfc5ffc03c8bd3d75a026a7b5794082794748443f3cbb3a8709f8086e464503706750fe90467e0f228070f22cf98d2bb3af2b3c475ceb2ecebca2ec9913791f71aa1f06588ea7e1d405aa690f19d5e3c9704e2702229763ee6979116100f19a9104ea122bb380f070bf45f2024513013e13ca0aec0909babff96218427a77587e81e7ea27de5d9d475570b8b)))
(br 102
(br 164
(k 6 10 0x3e75abeefe17d87fc0a7288a0a67b953d5ac2f33947fc9eb4e3a0bcdae1ea451d7ac1b88a4e754f56b2641d4bd44cbcc234e2599c3fe7ff29070cf370907c4c5883f1c11a56723)
(k 7 11 0x8c11f2bf8e57f04cce0983c6564676783e27e5230ca757b194357f41d48241abfb38ff80f228386b0f51d0320e0f87a81957078eac8520ff2811a5cf234f51508ad603cbd4ed457f17c3e1ede6a4ce520593201a96787c04ab8fc1eceb233cdccf058f9182803c3d476f7a28e85ea2b87a9141e9c1d73c757b5f0d4ea3e1055c330f67598b))
(br 82
(k 7 12 0x2fcdf9423cf07f86787a8088c690f1d114452c848048787a9648a29ad09c06650dc27947fcd5338e53380e04ca22c20021e45376a86a096705152cf0495809e50242284ce801090f9ad679b80907024040535670d)
(br 62
(k 7 10 0x3f9160048a060ab255aa41136bd83a17092b006953783a46b88080975070f01f5259b049d07ca2c3c0c708aa2c2514dc0d19824039f8352c08d396c0b0500529933f014821a021b80e4f4a8881d013306e02da1eced5)
(k 7 13 0x1158233014041a81824456d0021e04a2ce86a72a2939bb540386809016a87b384507819c212032eb5207818a70f099d01c0440c3d149daa1ed1459010040187a29bb55b4590080e1a0691811076a86ddd098087b38b2ef166b4ac03048070f01ee207459d0fe8a4ed511459010fe8a6ed56d0fc0737426021e0386b38591529da3163f8ce09070d2b9f317)))))))
(br 164
(br 127
(br 186
(k 7 10 0x6cd64a879b520b0a3afc820f5a39460dc587b95ad7d21fa54470ec58f20f29cd647e11bd19798c248882b52ff62d1948eb4b82f734e2908c52d62747ea930da9d60e84e9c7961414711)
(br 202
(k 7 10 0x5314e44029043520c8e3a2cb511c148222362f8ccab294d4a7095323ec5a4a300b721ac881e66c2249d7724788a705b9478b14a0ddcd39cad6186d4a7413ace3a7054711011044e0165cd402e38fe051109d9)
(k 8 14 0x15a38c33ad088297e802d9930c2114a828d327d601605ace30b7c6b9c7054177ead392e46ca4ad0520a370ff0d223d66b013b22e5c85c3514d695a5fd0025309b9111b7f0e4016c8b817c7104446c8c298f2c2a9004fed4210d87fd20d9483cb087e82101a3004367e0daa88a089134e381b0134888166cd1830aa40654d223c614e740042c44a7520da5556fc1abc81ee122aaa46eb447916a3e3088098e111b3f0547)))
(br 113
(br 122
(k 7 10 0x3c3e22a8ab190b078fc552ac04190b117535c95a703617d7e903617d7244325c82e769c450462d48aa3f2b4ad05e3817473ba67194f1e25386ee4190b8b14e026c93a6b7e2c4a73a00d4b4819550082d140f71725e6be6362233d4f3a53d4891a73f9505)
(k 7 12 0x1ac3608cc49900bf8b86b8306dfc6b0d93a29e64db57a6623a17d9b4d13f81c5c073fe980e08bf8d83a2288845119d679ca7ed6861b31ee10fb138fea79d1b38e11888012fd3f9b23a079f31708c0e07b9fce5a71dd303a11232b5fc6c03e59fa63a0081c0e91e7b94440c83a028a55ac43d6b5acdc00ba74e163a6cad63a0eba546950728c7280b22173f952339))
(br 99
(k 7 10 0xe13a80e4e3049f140a039aeecbb0280eda3a811eb2714c220a5d94b5a187a4d8095227c115a1d010f0222e47d8abeb0f7538e9ac1c1e9b47c435e103a66569e93ec9b8c2729185e7a218a0565276b2b4163731c0119d69089681c52939)
(br 169
(br 50
(k 7 11 0x6b431c8750147e308c5c4711f4c1795bf06b1c9497eae4d34a81b97c94b0a3d6815918b865293908c6c831541ec3245e41b87c0da9d51f1ceb36823172b08dac3fdc9722f5231b035bb971d46cb5006a4c2f21a86f565a93c0a388856471c85f64911fa4e911c041e7f3a63691c271a9d46ce917de9e388e6b11c9c5f649610dcda5589c6a561a5e5028e5589ea4e751b111d)
(br 78
(k 6 8 0x88388c6c721ab44138d4ac111ba720dac742ad685f9a9599b2558daae38aa1b2a5662ada555e444830446c558d81ed234ed41ee6135791d47)
(k 7 11 0x4365804759b1d4c4c54b08e7e6757910c1e05603c62386f1f2d3623c5d58d61b1e51c5f93134d2a8b0e4363aa3e38da548d91c46cc1707c2c1b02d1cd917c71fc390d948367947ad1acb91b0ac457947115507f35b6896011b5f08ce4038883652866fac58610d23c6028e7e218dba20dbf8f275088362b8f10ac111bb9a7358112b2af0cea7581bb9a779471d7b)))
(br 176
(k 7 12 0x721c9483929b901ba31f0a6b41c5f06a02411f18e11ab0233af2320f844076101f2ff79369d445116e446cc179b6802562282202f2aa3ab6408d2977c6027ef6088f39602202f3161d4641e369d47911019ba947)
(br 190
(k 8 13 0xd603d5d6d63a27b9842b3a8d802558d54c430ed8bca38fe08b58a43ccda383f20fb1d66c7f440e884efe2ade5068e11c04ca1b29e51ac8e29949ad48721b05c73a20746c1c85fadb18ac74cc23acad63282e00dd958dc13b28acea36fe195ac5db5959266e12a7e8634e747c6c17fa65e4097cf4762ca72520bcc6b0514c1856751b03caa2e86e1e025287c1701530dc111bb179477b)
(k 7 10 0xdbc995540111022f21e2acac9d55bca98518441c6c0708b583cc7b8c30bc83d197e1571e38751b003722fdf8539d077911470551ebc8d9943f989c6c3c796185602b6d589d7935530ad8665d91dcf)))))))
(br 144
(br 166
(k 7 11 0x1304808363d1ac56148d8082d7c458be22038a64d2c0a4168c5c8e8a85207ac88a7b91d111fcd60294c980b3b5402c711c4a6dc168c5bb8ca517262e404075c8780e72b5f4836932915037ca01e5ea75dc8ed385eafe32b9402b2f5b586b611ac931ac2c3c5720a5222860450c020b07b8865c80f26021720e121e0ba71ec3f10083f9408d11274365eb6b39)
(br 176
(k 7 11 0x339266a91c45142a8459c01e20a8f4611192cc115508e82239a9d68c7c03d18457d5c5c83c445aa0e5ac0e0170d1c643c1d47ecc3947b7916aa154e51ee203c51c07698a81fe078a3b0a2c1551ee4530028e291f0f11adc4168c0acf88abc62fd072522a4615b7f91aa3dc852b30f27ea03550bec294f0fd0f10770114d4852a930d18296b6f39d967755711143)
(k 8 11 0x86220e07203324514b1e007d6e52f51bca44413b381d1109b143710390e80cc914111540bd4746444550894a9bb50c1cdc836fe071ac7297a83d42b1cdcd38e92a1d256b4b161e38c35b0ad9d7905a32041f109086b6057911470f1500f1113f877a9a1b8f5830878c785414853dec2223ea28c54499487f432f52288b5833ec809140900b46154788d0c97a88a9bb50c2b0f1d49)))
(br 114
(br 180
(br 92
(k 7 10 0x1f939626f3387983fc5030ceaa2ad680f78f07a8e80a1b3f314751b5da7b9fc83ee1e8041e1ee1f8d50f90fc06c4590788dbccfa66286d3de8c13f4fd5227eb4e7714eb27e8861ee0a21dd81f2351b11)
(k 7 11 0x89763ea6b1763ea6b1ff023d60a0027e862183d9f4c3fc18b8fca218878a051eeeeb74e4c08f59acc71ff3ac142b015ffd5a2ecadabcba63a23edd75a4abaee4c709e547fcd52e59c143f0e8b2378c516b42fd0e83a47cba62e04c4322806b5ec60b2a0456138d47fc811a82d48029d0fd0c241183c021235671b))
(br 188
(k 6 12 0x32c0b80a9813628627a543c0f21856675723044656100c1267d30e5bf9d03de8c304a77e1d51cee986a65111958535240a4050c350520a02ced53f)
(br 196
(k 7 11 0x670d878b70a406a43a5501e65ea14f783772de8610cbd44300b081e17c6e1ea029a9210c1e5ea03dc6c5b878a69480d80a687a9f82603e4d5410267722621808b807c81e2026e9a92154dc6f437145013ca3384e12363acef6b09c6c24141703727e51f505c6fd677b5b08ca0d9f8ca532f89b4f52fa809da3f5261066090f92b8de3f88be4dfa6049bc7f465dd019d4d23)
(k 7 10 0x38a28fc1c71d147e078fced0491d18286ccc83e8c8a06f4cc21fc88d2a9fce9984be42343e4ba47467e9a01802ce0cfdfa6610960167a305002b78e83bdfa6116b43ac2009864c231b21f2373d3643c960dc8c1fe99857dc03dd66fc462e6ca3456671d01a34d49))))
(br 104
(br 180
(k 7 11 0x2c268e2c83fe8f5a3585c36e23591c17d87ac8e8ed0142d1c10c5d642910fa51eb44310c8b5a13711ac8e04c3d64774c11c37d66b4f51ad343fe29c74e2086f6525901ef68f5a2383e6f5f91858054735a6e9d18538ec7d8523ea03bca460becad6421c994e98e907fcbed642fb3a45f7ca46275ed52523633fa4d30ff9493aa90547c7)
(br 156
(k 7 13 0x98e8260b712b1b8168e0ba124b008131d0f2b0678b58e918d6e26e1182c231d4703ea006b45922b888c16d6560748c6b71370460ba9473ffef29c376b238561b01256376b02d1cffe8c48bdaa49a1ac13231d0020600c684dc4dc6c85813231d4761)
(br 188
(k 5 7 0x184d572e98add3059485f808795d1c0f15c728482c050dc402d0db3762399574475723)
(k 8 12 0x2fb01591186b1d0d61184603ca3ac292358b247086b247add3308581e15ad6b28603c3352091ac0c02ac9ad348c2c8b874cf56b58611f70743ee27ab0903a6d69a9229c5c03c4be56ebf436b09dd3431b05c010f2195d1c5f8fb805232fc3c5ac3aab83d1d342e8c03d0d841a6d69b4600107f2b596474137161490bf6b239ff8525923e98415903d1d3421ac89d437115a1e5747610b93))))
(br 94
(br 188
(k 6 10 0x6090eec3f4b2b8398d01866ce388480843bb01eceae03a59ca1ce88ceb2029e0255c033386e1203b24b857670050c6e132a002f603b6a18ac713965)
(br 180
(k 6 10 0xfe500f71e52f501ead0cb8a281ee04c3c034f72098041300a18125600b380e6b8fc4f67fe15c6426bf2051d4025589f48dac8b9170e8e902e78c7e9e51b23)
(k 8 13 0x3c047287898593f388e203d6421bd859430119c3dc4ed048137247460a01d14e31607813431833229a1808e56d0f7139170ed1d38f780f008e9c79469bac74eb6b2c85ea71359640050c4e0084f791d18282e6a914762d2413209d4ab548260b808495813713ac1c7b4500e261e1141c72cb81e212e20206c6bef071ec12e51704c748cdc12c9f94039739004cab6878550783a58096d016721)))
(br 84
(br 122
(k 7 11 0xbb055ab135db69d46c33ab92c61364fc4f0c4e80b3c4f00676a4218e1064467405eeec3f22a583abd8599d5c350259faaa8fd52f63607ea5144de405a28232a82d15742a444847e548e1a39d0b01017953f4b0543a0587b9b295553652a7eae1a81ee3a3d9b356aa005ec374d9ad49b2013f1309)
(br 98
(k 7 11 0x7e2608a5b39aa2044cae05a5b3c9893376a80b5709802954b67eb204058544ed480c0b0ffbdec450d95ac6ac09462588b54a315b3ba607b8973a2286ca9a5696e1940c2622463ca047b6571002f28115c86ca2b886cb7e1672003275ab70d53ac1ee87727e2a50dc41376918884365268f352671503dc71d303dc9dd3bf0b1b)
(br 82
(k 8 12 0x9a1e2bd99ea92365271eccea94091ee058448c2315ab23f0580b23117b43653501e608088e0411d181ee81d31143f0d5bd6207bcd9188b2a680b0fc16f60f04b08406b417a6bef1ee086cad5d3000a1b2db8570bbf111c657ac0e88a28150fce29613435907fa605cfe542dc2f66e30101686af464cac5aa750eb269c83facf43650180886db0fe6c4c5f8c99e3f4357112309)
(br 146
(k 6 8 0x1a65181efa6ca9a049a604f5b6803de8d2595350c010d60412ce05f1550f4efc2c1d15017a60be617a74695171b)
(k 7 10 0x1aa01aa45f63de9823d60452bd7d22e00881d34a9ce81a300cbf0b032ba4080848122622ca722ffac2e05ff58884b29c8160a82f1c3ad9e72218584888d86a09058ca7fe3560403090d4390965114d0f7024d32e7acdcb925f4c5b973261101eb670040957098137b2c42594e41263eda72e45002453733b57ac779ff88a223909fa2222c5f5892cfd3bf1da7)))))
(br 214
(br 44
(k 8 12 0x1e48b2a41ee223a3caa843c50e4871a210d4dc10b398a21391c26c83c7c424dc040c0ac3c862607b388616108180947012de726c8361ece82ae07c1e451e58603430b19c9a9200c4f22049e40632709e47c852c21c78431d02c86362a210d64e2490ca5344c8082c1485a18162108616211123396500932a6a1821790541600a7484251c358033a124d84cf3526e088432f702e74549d211b75)
(br 103
(k 5 10 0x8808b8789a67215aa582767084e404aac04dc0c5f6a84672ca0169abe37bb)
(br 175
(k 6 9 0x7d5eeedb4171c81cb84ea3a080f8809b818219d21ba848958f6b9d605a3c58e5e415054178fd3108593668d3dda6358a44534433881652233965)
(br 85
(k 6 9 0x6736904175380113212750c4503febea026eea1211c4405a3c58e5e427b8d6219488a6886233965)
(br 193
(k 7 10 0xfb6987d4216b23c2a0b47194e40a74c2911654d09b76750e42fb4d650427212404dc0d3dc090252c7bbb025d4d51cb2821390e2026e065ee29c42089b843a3135259402e8d1c6eea02012ce2b0f194ea86960021eceae3591c653cbd80c654dbb9d)
(k 7 12 0x1563d936ec4d750e4d64d0307e3a639043a34f71d453a61188a6b28920092c0c4f76984e22ca27bb4d1612d0c8e22ea4c92415478f62287764c83c7a11c241cbd8249aca70a354e21024dc0c040dc848c0367935243d9900cd30a9ae22f64d43bb001710f23c922685a1a580887b3934329e4bfcea110b57a39d))))))
(br 156
(k 6 10 0x12190272e8112c04406a53aea128e001651123011030109826960e7203e212020275212ea004463d030044eecdc0180871088082655074b67)
(k 8 12 0x2fb88d23b7a345a48239f8066523a302584e7ccfd1e2c04c8cfce45c11c674d14cdfdfa669e3918ae2ba98ce0ee21648fde00c6896655b11eecfe3c3f2b81f80c681e01370303f51a3c688e2e4eaa4ddd428c043f1343234e59401e8d3445371cbd6568fa8ad1fb2b59350c8f762a1491c4745096bb473f01c8bd7adac43292ed1cfc4745070871a1ad0eec6e17710ea6e11c4eec5deb8ca723280665074d172311))))))))))
(br 126
(br 132
(br 109
(br 98
(k 6 8 0x27a041421b97144c4b60d498207a964202c150d3c0c2b84cc199010738285aba59327a04c0511b3015541531437b)
(k 8 12 0x7b235b1380675939ca17987e9ea5e6ad60bcfc35233f10352fa70bdd6d60bcc357f327ded7cc8c1f98548c9916c8e1c469f98542f133fbd9501f90c256c40979ad382710c7e6a02cfd04bc0b025c7adac0be3cfcb10fc3c43f2f8710e1e263a1cbc2ef41fb69ec0981a07ac812716d028273a059e2fb3502403272087b8c21b4240ff3874d68c7e03fe12da1f819323f3587bd230514f720fc5c79447804fc7b1a8fc50cbc218aa1c132191a13013fbd31))
(br 99
(k 8 12 0x11b227a374242786ef60e7b326f8672a04a6466de0331a119be480cca84cc809bd6d070f1e41206e0e1e434f10c03bd90c4383878917f317fded3646132a0c5024e0fd913046ded902c878a1182c14025bc8c1e42ae218070b388781671214b13c6a16c7f46f0f4b736838613d06048d10bc8108ffe88871ff4e992518fd3dc372dc3dea6810ae8ffa7405e993b0f7a0a3d808cf919feb444df58bdac3f08e1c11d1a1c153f9dbd950901)
(k 6 9 0x4088d7b7904e6180505e5025ea54244c0588c2502ae10c16c043db424588388d9d36808620b43031710121794b)))
(br 112
(br 109
(k 7 12 0x9d06004b22387356107f430bc0444358034e5e01232019959870026866a234e5e022f686b21603dcd417091322e439f01ee1207b9a88918287a00e2f7be90ca18868301ca72f0934c2197829a8081d311072a3fe138242fb07b9a82918a8d60163d7b190161735015903e4e004642405352321)
(br 113
(k 7 12 0xb118c9a81bf08fcd44c03f2f0105354b3552a0052691b680ce82321132f63f10089ea952305353105412a1f6022a5e5927426e117cc7fb2ad9238307c402936d6033a10e6c6b04f52f6b02cd8080a4626c15ecd44308c0f8918c90dfcc3f0050c4736108dc0990a6464110aa1bd8174d108462a1f2a0466e4d89c3e232261b8211f11901d903)
(k 7 13 0x9c064048eac067648c7a4b0f6234f430969a0fc873756024182780a6a587ea4f0792c3d07c1bd9b24e13e47b24b078be278c80d580fa5887993d7b0194f991f80821d135cc40a466bc20612e744f6abd84f7b6ac192ad5271060201a78a70395ab07e21fb1320c21317b019abc801ab1b27a6c879384614e0b52026ad581)))
(br 137
(k 0 0 0x0)
(br 147
(br 158
(k 7 10 0x1348b750438482855874d6d7f0febda92f4fe9a21d34712113454260c1d27cbae20c90caa175348c4493358e59d40a68a8ea43074f419218de7af61c5743c518476c83ab011eb0526cf9186fa3388449f1d01171ec320caa870a6d343d4f4172cd348c11a68e316150f8703)
(k 8 11 0x3889841b1c3c4831d8f1d6068304ca5c4f47504cea3644c0206120d44c03020b8011771027b23b06463a86a0183b64243540843a7c1d3c0544c9f640c831ec13d903093d9904d03111460a30cfa2c178040c440054c0e3dc401d665303bb098245d9a8060c550c2e62dc42e424063c025c4048438c195a020480d0220c773d16262a1360c039503c4e2de09c12060e04e043d0901870f))
(br 167
(br 92
(k 7 11 0x12db4234e89dbb0313dd429ddab5465e8e95462db0625862d18b16ca4038fe87b4f3d0ea9ebb9b258310722938c20fecd803808fea7ad81e18ea130fd2c00cec18621fe557a7e0054c03a587896019b9d0309)
(br 82
(k 7 11 0x7b1484e1149f0c0c0bcc0414152547b35045145b0105030913e1161007d60fcd5ec138d44e9abd8a5c4293f11002da0306451ac8265e026a31422f64f290b053252a0fc4c74c3fe0c89b045ecd4047b29051565)
(k 7 14 0x8375618bbcf2ec56cec185bc906122ecf4bb9b0bd764e0634e3c69c18a806c200cd412099b304416dfa66a317b056505981cc594bc6503a588d4b3297a295b0125400cec186a073264cc4541fc699e03bb074547fc833f896259a9144b2f56c04240b82a3a1ee5182a13dcf4617a60ae487e249f58a44674153107d40109f59fb28297675018299d838b6d)))
(k 7 12 0x184c5c03bb4787fc035d85307161721d0661c0664110596e960fdc3bc68d013f054168a0a002eada13c5c265be4a30887a4b6f5491708a2e25a4c68fd8180097fce899bb6d2a46d7f11ba80a2c88eec0e0c8b09ca40fc15767a02aed2c0f0cc1115b28227814d))))))
(br 131
(br 147
(br 164
(k 7 10 0x1b8136aa873b68da043d009759e18d492d68551550266b62a8d933067b2aab7ce21807275f172b6023e6364ab56115b24f0215764ad27c74056d740f505e6620e01eb41d1f06627d9559f3d03002422f4c52a0e06c3e6953d03a071f3018705d016d13f42fd2f353caaa8551ac05152a0180f0088d74146c441199813a0e3e662b60239d6d54ad0cc07c91d3dd909)
(br 158
(k 8 11 0x1b5021281b6d8d7b05b1eddc0894fe9a206ecea12bfd482e152b4e242085c6148b0dba89afe12235b412008860109190123215425747c4430ab560934c431a321030a1e04aa846558d5d270641912aa8ba190121402046141508885c5743ea407981ea0f36eaeaa8ba2e9be143c0887990a3e645ae82108828bcf74056c0b89f70f4615a626f170c48b9b879301c5430a2c3d48b079f03ebf38809d41f85213d03)
(br 161
(k 7 10 0x86f49e0e0a97a23211b04b5a478544212020b71ada2561c1087d842a75b71098302212fe1b42483a9750108db65c57445ae8231a53a548d4fb7234e23d0711ae2df0e10a1c5b6f044e20ca341cde9e22c0739870e34e2a3781f2e24211888dc28099b03e6123e20a4bf48d31175bea49b468422f330d690a71b95b0103)
(k 7 14 0x11b763d0127a048c808b61c46524850031b555d16c1103c5c57412d482464048c25071a9011be1576062140ceb1a5d9d4038a5bcaa038a47c01cde017f12f31ac72006f52a3ea1e214c7b881cf871850832f4c7bdc40424f48400b88922146c022a2f32fd0b602c20a6b6021556c8f8503036077675071d41396c25a91b136a9194f031143))))
(br 167
(br 119
(k 6 9 0x31b06236da0da782901a79e80a8aa160bcd553a2232364e0166102dbd3c058c80c1d4835e781f88fd816de33a12da008a47e114d01ada31024160a0fed4114f4d1b65)
(br 109
(br 175
(k 6 9 0xd608979ad87e217919da03290541bca5fa47845da190040f33b97858fa872088d8f605846d535bc03c78b23f038a834c45dca80a16039ac44074fd01c050b0e40a225e604a6b5b71619f)
(k 7 11 0x518735a711f858071f8a8fc80e5dea46c061f893217c6bda686d0d80c8c0a97805640fa9bea41fa7ca6bf8128588cbc1a1293405ac143f828034d0df52008bcfc15ec0193af6a9051a73a9a9e09e0a028561291115a35888286118445ac0c4eaa4c24a05e6220a616b5b011059d6d1bc6f592b58400ac8a427aa4c326fe3f8047f2f6b114d49))
(k 8 12 0x250184a011a90fd253f30150f310f31b40c8795422136a0381e11450b61e54888d8224907ccde1e9e070a06ed40613f523645052480dda8489406aa1a09e069204a9bb402c1822530900a12cd250941b2903a90088e84828123b45c098f0a878a4c43882c3c71490e24a074bcdb5560c8d1fa87c2902adf1f30fb51be110fd04775540d6c0445a48a41573a324e1faa4a49d006a524530caab68275502c228349015a91b2903bb)))
(br 132
(br 161
(k 7 11 0x2ac2c155ec0e8fd96e752e346c106162f0c312501fa363683f43a080e1db51b0d090740b83e5bf0e011be153c3f51e9b24d8c4056c9403f736df7a16e1e54246d2f4bd05648e96a03cda69522f66cf6b62d5b2ba4e2a2d896de3d4f1b03)
(br 164
(k 7 11 0x53096b4211f81802126d8940216132da36103de1f31b910063e66889fe811bef0700c17b221c3a365f61f846ca29ab43d030fc26440bd92b43f1d01055d07bad058d95302252b416ca328cab51b093645e8e88c141d2f30355)
(k 7 11 0x4461c015548cc701474e27a1745502445948c7a02408aaca0a5942707ce252067a9603b62389eae8442355852105d011ec281913eb4a42e8d8220a461482311108280b2cc80da54bcd943d42801ae9eb2938468511e5e1785822870223a815d236508f1e870586b651101053f)))
(br 137
(k 0 0 0x0)
(br 122
(br 119
(k 6 8 0x3ee2c2643ec17f809326a0b520683d3e0c4f0f4994dad43ec9c264666d040d0344c908ce78451193c6936270b6d1b)
(k 7 13 0x452706c4a0a619491ac312a043c04494141b55000adbdaa41502208146eb40f22c12ae8da08078db68551f174be3f62dbdaa494142c34568431a362de1809ed4da37522d86d36052c551493251908550b0d05204b656a34190b6d0f83016460d0882285a349d065aaa46d745226d520a0161a3623532364e0fc6c15743f2911a995a88a0d7b1b556d0bec3f2981bb))
(br 177
(br 92
(k 7 11 0x6f008160f9176b2ba0597819566fc5e2200c647407641f106c0aca174eb5a7a00b0ecab332185d402ae81ea07752ac380e591510eba750b09fa1ea28dfd84160e87f9302e0b477e36c3aca4a28ca499e81b21c220aca0200c452c0d949b22580822c365050b3f)
(k 7 13 0x1959e209942c1eb28a51e9f9361a628150a8a4e0624849cfad12411d10fc16340fb037444503411490341907ca4d1cea1c22e4c09b2013f050b01a8b27124810b088ca7e0a06da05e230343807267e05d6d0f9b64fe8c2c09c7e070e1f85c583fad0aa8a009f818ea1fae858a806194066426d042c0b270160aca7e223299aa5270220a368449ee4110237e5e070b0d1b))
(br 107
(br 192
(br 161
(k 7 10 0x19b412a40b5b8313612a97f09cb60092a5fbca0050ab636d48fa8ba29977648506db24f2fd0f914cba599fb80cd818024d1b6a43f52e56c0c0387a53d90d428d90386a143e4915d174b95b010931)
(k 7 12 0x1a531fc115c43e43ed9033d0121a08d77340886a98025528acd11230a6220eae868080b451093e0b0d02cfc2c82d140b0d108fd74f41427cf5943d012140b5d3f1ac5fca9ff8120f7640cc43554018f9540867c163e7a14c7a1a268b63d035dd920cfe07baa4c22f7030530bdb0db46111f52a586d917b52da166fc1945119f050149))
(k 7 10 0x244f43d850f40484084f49c059e8283dadb28b6270355450d900adc189afe0f515b2016a44dd985fb1fab0cfad808183d031fec9f3d0507a9e2eb27c056d95242a8d8da116b174ca0d80a3b9e138620b535a2a81b2f050b1542ee68f49c6145b6c6b9f14e5fa213105030d))
(k 7 11 0x14c0da90511035660342e1c035ec9cc400cc8021b52ba2283555b42aa68221fed042c140aae89fa911991527fb3dae88d2d9ceff682aa42089555a0b0d650ba2a8a4f4842082811cd1e8b63d55274505dcd1e938681818a79e873a0aa8f5143d0d0f4321ecc6b4238d9975))))))))
(br 141
(k 0 0 0x0)
(br 146
(br 76
(br 127
(br 114
(k 5 6 0x9c014179006044b1389a95410312b6ed90082e874525)
(k 8 12 0x14e21bd1267c0d47524e1089f9141470c8b2466620857a10cf818c707568011d4931084012fe9f83522888023a920d665ad9280444459f0b05130833ebd05cc4479f80fdc8fc8111010b0557002b60020a6a5a02c1d495b02c58015b0bec260b02014b40d2c3327c820084a8a0a26008f21e0292ab81fadc5a052c294055c05244d470c8809f802f089954930e83d5251424d38231a228280511170f0387))
(br 167
(k 7 10 0xe2ae01030ae0726419fd3438d283c67c3280f1a30100493653f90505c5f209db896de01830b46f0b4ea3f46719f0b1c41d38a58268c81e217460230d4c751f004015309e2023e3a1798073a8b719f49194651972432a68fbcf8357915202132500200bd9a93e4aca0a1953452037f11)
(br 122
(k 6 10 0x4f803c5c9fe9b027945c3805a1c4c9420808017b3504c168af20a07a8a2e0ba7c4f8982c38ae5387d4a305450b83)
(br 117
(k 6 10 0x8301194fe3102c012124c19284270c3802924c84600a4a6cf87f5a5d95c57830b04396330849202266a03e44c0085ab8027e960844c2e3f8266283190f)
(br 112
(k 7 12 0x1d5182bd182858497f007fae4fe42c0435230511124250097c82f9518082c380056e0cfe058292816490ad835b0290b289f990588cd903c4052411c881c114f8090818f8ca7901402ab8583fe9f1569e0b0e0099427d9490ca4f9f4190818c816490dd4d03870f66a1384a23351c202d91ac7984fd6060a19535fc006641f0e0055c2c8727c75242678403d99f238317)
(br 107
(br 192
(k 6 9 0x3f5d00822ab9ec1451bdc1858794f829fc228fac1d486283024cf8fbb28e11f7835b08bc2fe9a4392afe629d4c44907801218fb3d9560c650fcc04012bec8165f38404873d450503)
(k 7 11 0x7eba2480816ae24c38788aeee13c8a060330f26111300257a302657009fc889266b870b0520d264f8442c4fc383ea9f004142d5c02a7e1c9f126115ff4f87d4142d140b1167c115b0195d00ec978805a7e8c2202870f1490eb7a709c2060ff7156e0c75310d6ba57045491d56898d60ff0105211f))
(k 4 5 0x2ebb651764e0fa9769217e103)))))))
(br 81
(br 84
(br 127
(k 6 9 0x22c68787e4303e1c3f0787cbf8824300c3c4aae07e228609c0c3c4310d6ccb0c939289882018947f4352a4b686522ac0c4a3202052026a6d0ab29018106419eb208321e29034b)
(br 107
(k 6 9 0x21cae6ca043e260b50e1622d2a7e26f6168653f438b42d34ab244f44f927004864e8fad89d9f2ffb28180b1714a16860584c7c430f8430b10c263d1f3ff9f0029f2f20261622951f5a9)
(k 7 14 0x35e103329d43ae4aa4ab3a818930045401111303f9351c380113152ac440c3aab9bea5009f858d870a589c061e89f296f6ca9abe368111b0306dd40081bc85e601af803113f28da627d34eb921323fa4b4d119d65431e51c81002da64aa4d5d41c26a023ee1fd0ea461a80e682755f0936759ef85d4640c3f10fe9d43f1270f4211fa58163f437b652d)))
(br 92
(k 8 11 0x4a1283e86ca0fc170cc39fe879060310d9425ce8264b3f12e1c441319e1c3c9c8b0025706158d80106c3d9c4b5f0312d978425afd3eca23c167f7a0a82a8f089fbf85621b29887f0db391ac50daf932491f872920c65314b6070e32a7f80112c192c0f81686b621650439f0b0be5f30e46a4801492641f0e3f1703e190b088e113ad21031f70658700d247ec1f8b84b0e49c57f2d)
(br 100
(k 6 10 0x6787cf324cf41b2467bd1d3fd015249589906165e8c59f4c5ea0c0f87a747106920b0074f0e5a09c83920b2f40f31151e45a4cf0803190f871b)
(br 156
(k 7 9 0x6a069507ca4b42d09ce1413a8de48d71bbd1d4548087c94a327bb24ac8e0e8d64607efc2c4c8084eb4b60c09ba82f37089958264b00b383a04c753e46008271d63898380f13ad2d31)
(k 7 11 0xfece52004aece6202ecf01ad006340045f47061603e402fe14abb398e810c4743321804fc4c541299ca407ca8ea4904c3e0c3fa0c3fca30accf0f26522a3fe11e0c40858ae99871b0831b0b20c370e5a1e6541723c19c275078d8a92a07e6a957f019687e3a8328203871d4079207c4cce037f1b11d7)))))
(br 71
(br 156
(k 7 12 0x24b0c5d42aae83a55570629da3046ccaa0201506aa4193e0b5209dc38a6d04dd4c47c94292a5345287c03522b806760cac0502e0c2a84c1c13151542c6d1c188981202929e55c062daaa3696ce0f4ae0fa444c966a2b84c163607c8c7a2fc7c2d947508c16ae0186a62260e08907de06205170f9a80b2a1e2298f4ad8325832173a47012d)
(br 84
(br 112
(k 7 11 0x1744301a315c02131105f2632c864b5f384966501113f1a613bf36402225f8cb8a098042fb09b2dc8260104cbf4f8bf9d94450c194028600af88a4cfc2c3cce813b212c1f132f5351742f09af826078cf8f835113867c05952432f3a94de0f0651393244ca12d7c0444fc790487a17cd4040919659987)
(br 107
(k 7 11 0xae1315231a345a56e44a97ecfc012bce87fe3f54a99e3f55fb31910264e18b2916179cad4e284ea932ba84e00d49942754995fe44532ba82632ab83d09f0a29c213339fc8c387ea09ca994329f88a65875fb3844e21b297b8ea0106ab6ae4fb2ce8027514a020ca2ab8439f650eee7432f8453f71f13a911)
(k 7 12 0x2cf4451f8452d942a8fc0c2705bc8874b65195d422a644ba918b28f8d8088d818098a8262236120443202058446de41fd2954550b02fef934f80fa680d1a48135f1c6747e2a316a4b34c80c4d013f07c062680ce88b2a18018309b411b75154320aa1c190b1b092644cd4809320c80cebca38552b84c09858d84811017967)))
(br 92
(k 7 14 0x3287d8ca172b4ff04c8b9e80447dcbecbd0d9421b2895fc328fb87d51a708b45c0c652b1fb04afe0b7840c4b2bc50ca035f1586f08a48a50eec15c18054223ee5286ca3285f7064a1250e3fe01886ca3ee5ab6118fc5faa858aa0f154534609804015d3f150a455c50a645330e17d89c0332e4852277f111b)
(br 100
(k 7 11 0x2b09296ceb63fe07d882c941ada7f8565ea1c63d617a82f24187d97a835b471250e5b4e1d53d59215efc0c90cbe4bc439f0b006752f406758f51ff0321e990444d3ec5884c744b00af81e992644c64be405aba667e1c1303cf2ae75151b)
(br 180
(k 7 11 0x7d4c52a0adac8f061fca47f95094cf3fb6988565f23c1e98067905c8f07ae00e544e97db45b0bec5c94e12b23c1926523fe438a9111f50eb0e196a444fc45f17c751f41c90ba4e2191d54670f950233a3fa0d547f3f03e46010c83e1c3ff31d701f65b2567cd5414afd485755079d67429079d4fc7fc110e8caaa044040b579d147d26202d5c2601294120b5d3fd31b)
(k 6 9 0x478321cb42d15d330e363c85a06019040184d3ed3f92438fdfc6c442919cc52a0948f2a291ff8f))))))
(br 61
(br 112
(br 156
(k 6 9 0x58ae92c0f9182d5c07d22466a00c3e46360fb281f31071315632126fc222e022d605351f01)
(br 196
(k 7 11 0x1fcd4360d81807160431f75b653140cc57f4d19ae313004558c8055c2680a1858196507cd40580cd40524031f883c1ab386aab03013f00f9aa6b294a120de23f34f937a8121f3d6328d43dc356b032305)
(k 7 11 0x8cd43603e1c0f0c8052410c8c33ce2be5858248cf583e4c10c042c2b8b90c8c650fc4d409d9499f0500b46019f98a1a994142c1f37afc7f09ec80601afe7c1ae2d1808b60082b2a481ff0100e54232b802933f3516c0acb0e9a6c93e02004142c0287fc0425009a87e0f1b878b)))
(br 102
(br 184
(k 7 12 0xbec7e204ebfa2f517f2ca83fb03c907e4e0fddf84ea0f1ff00cf2e13a83c5707e667c752643e82078188eb83f4c8449c4ca0895e44500e6784130fba8321f160f88a0ccc8449c09774268a2f9ba2e01c89f8060999e109c061e9a0594a3209882013f156061ece15d323214a5ebf078d1844057c27208d499751f05)
(br 166
(k 6 10 0xf14303c57c14a30312fe128c15345c7503c0aae03ccc4c3352805172fd580ccb5292ae86fb711a06a31d011500c0201f48ce432f979ae13a6bf809950042c43030511)
(k 8 11 0x4215024cf46098249c21458221505032ac0910c2cbddbc0788583f8e05b787111909c20f151d024214cf08860b75a302c4c90d3d67c432f3f83e0b10c021d59818288ce8a323047460a3862ca3050b1c4464b03e460ca942d5c710f9462e023847c4c8412bc8055709ae827c20084c3c541f8c5976034f500f240793455fc3529424060a235228ca3234d052ae8e8f809f09d47c1ce21e88c5c8409ba83c1907f1cc764a2c757e401b888747d207c7419a3051531)))
(br 107
(k 6 8 0x8316e543120c133115d312a83151ff09505c06a60c95312107ed8a3c83ec0c50e5e3d6074f160caff692018783f6210456c03c5e14d)
(k 7 13 0xc1f8804d4159412c020aca796d22c09a280431013a6119d650504e3579075a901833287d80315088a52486a22ca0ad6195241e13a921de74459415350c098282f16690e320b163ac1854d3c593a350579470b10082bf8b60982c580c005062ca943ca8020af2ce1e4126209d953410c8c0209878a9924213803c20f4d8312cb5628489ca7358b2b))))
(br 156
(k 7 11 0x9503e16718a8010b1711444010059dc4058b8b435470268a01673f90507a0e04c1f1c2b127929167710cf922d234ce7f23a620b83e1632454923a15b8c18ea0584c2281824572a858b928265602c6d1c13248021f0c859681e248080a38aa83616ae408b407311367bf)
(br 180
(k 7 12 0x190fc2c01130d4ea3e006cc452b8c87e160c8044cb30c82c01131f0b35c828180f195c8487e162e4a02c32ae1c4224a088c97819154941e36261f844ca1fc46a4050c3f81eae1241858860d87899585e45c38451abc82827068e018530781c38ae1306af25c9280828132504c6402ab84c3c64ae68c051d01310c435054a86a932902482351b7f67)
(br 188
(k 5 7 0x183c0b3f0241545c142d5c0b2b0140b8b47)
(br 196
(k 7 11 0xb40c2d79950554127a9784101cfec387efe36325241046c417ff9f502cbe49f6492f09fd1b2f90bc7e9f649878b1e4ca6b1e51c131946a92009f832010b2d1e5026c81852218b67e026ace1b23a45031c455870907efe57670a601493881dcf007be1c4c2f9f90c656cab8673532b644c1903c41fe3e17450b2505)
(br 100
(k 7 12 0x184c94930eb385e5a082c95eab90c937e518325f25e238b60c16df843bf4f307d7e15d1c5a5f4604cae3fd922c982858ce930ac0288a3a9e6015164d9fac0f84cd4b42d83ecbe4352282a38670cc78976033ac7a84104cc8fc1e9f6488263a5f03d3213192f91b87)
(k 7 10 0xcfdec9013b25a92128253f93f3245b7e160d59c09c8962ca05a292c382b849281ece1c6e514673f0125a00b3a4822928c86a1147fc21fa1fc8b3c385a0092ad9255704a2e12af9f895e765a188725450ba3))))))))))
(br 151
(br 71
(br 179
(br 196
(k 7 12 0x606e06120b4247c46433a085a2ff0f8b6ae84abb1545ada374dea3f71707c464254c670a714ee8c2ba064993a8a4e9f993a6a0a4a0b59c6e12b61a9b43717756352d030d47f6d018480d053f8053f52d8192f083504868378ccbdd9160594b4829269293a3f169abf9584d0e87b8567096c95840c87e7c0b87c324a3eaaa1c97cfca501f7ca2d8166d626a092d65)
(br 97
(k 7 11 0x7d5a4c87e8c9751b24745306ea6b62b01e0dad00e9ee41e98e85e747c33a1bb8417e8697986e4c915743522827841c299b9098810c19ba8a0f85adb342b298216f53b8c8489f3345cbbba1b879864efc2aa719243e7181692a670996643b817c61a1789f69fa213442d26fc4901c3474b447179c3262eb857c5d0e49a0de11d3f)
(br 163
(k 4 6 0xb7840c5fc3048be3903f461d2d65)
(br 218
(k 7 11 0x342d9284a56aa03472675b0e594a50fcde6a56522996c5a9a56cac3c393380d1f9a9598a0fe83d6c9784154551404aa908ad31025543f141b247434dc5381c1e2a0b2fc84e30b8a60e16c7e8c0f51d0d17c0d1d3f2d)
(k 7 13 0x390892165a04aa8ce3707e555c437598caab5a38ab445068371f494fb114e11b86838be0151bc2a52a81e29232160f8126e048acca3243460686e92068675b00cdd253ec3716838e82b1d1257cfc0325bc206c30c2315b2503f0b09816de6a5602c324a2b15452721f874b594c313eb14f90b66cac1a9c88d352d657f9c5)))))
(br 161
(k 7 11 0x75241747b88e21d1505c18ba4700c8d3f0fc2ce40b2b6909425ad04a2e1609174a6ce1c8532a824b49125171227a6e061a2ac24064245c72061582eb615c885605ad8892ab89916cdc24372b0641fb8ca34dc0c6d06e062651a7206854dcc49c578613839315b072b6da2a87f15b31104e2b0906e17273d912513)
(br 173
(k 8 11 0xd3901f212445c34b46283f32910d3701d0309131134f37c304c03b22061a2aa64551bc59e3b22266e120aa3e361621f5d211543a1a29715227e7083a315d9939032108f84e090fcbe440ca55881a3f8a01a9f072127c262f325aca16d742eadb282e3713073868f8180fcdad90603275d0551f0b29431309fe47eb40fae8cb28df6cb13c50bfe125d3281a6f504e65551901d171b8683a5d219f0304e7209cb4ba13aa8b8312737139125)
(br 113
(k 7 9 0x551544c150dc44ca0e8aa2e4c8cab80caa8551937210fc052d2a88899182614d5c262e1555c5513190b04d6223cdd54b10b83125915308f1db105d54a74a7084c1d530dd572c0dcc4072d1337d4aa60946f3e07c4dcc401b9cefc21f1ab55190d)
(k 8 12 0x59afa4932260b4bc260f82366ae16265942b5713222371311a6f7646299c2cd1f4c86846aee1856a507085ceab8f8dcd72c15608f0ae95c65545d2a898196503e5519570190729996aa42151fc5b051113230aa923f03cc321c5260d74551fb486909c1444b30cae82e1955130b65a0caaab85866938981f650a64ebb4a0983e5db116256018c4211bcff0aa9c200f854b22708e81de117530f307c57531ce5a03856cc4ce10cbc262ab55190d25)))))
(br 76
(br 107
(br 99
(br 185
(k 7 10 0x134fdb4f85a379b05d9aca06e1a132ed580dad0846f3e1b899eb349c0f118027e05c44173f084b94f8b8e86f081a068e97a0380113711f901ba2037440b7a3a720378c4506cf8f827c8c844c070e869b81a0f127c1c010fe46b9f0d1d0041a9f23175b)
(k 7 10 0x52d85a3c4f918463f04dc42c174f67d145c2705f84b603c69c6693b845c390b83d6cff6e43f503f840f9639c40709c5c4c2e908e241914745c27379f3d9114c272307c53098b8587f230273e7f4509dc21a322ac9dc207c9756c3c014fd784355b0111154ca708c8b61f816920ca2f08081713059371fa4d9fb8b6623840ea2829545c1d109248a3e379f3dc5))
(k 7 12 0x2d82ab87182a386892572f87c07e88bb483f56f309f342715c08270aa2e83a20cd224e0a7a1e914161b99ad89e1fd3c4fa20ccc506695be5130ae4618868022386d68920d11898be418147c2f3c2bde856628306e46228b98a92fe9a0fea69e0341400a0bff080e8683a260a4e14c342e89e580b570980264ed63a0a1a661147572028881d0533015b67))
(br 95
(k 7 13 0x2646499012b013a78165d1c37810460a3965092020b452021657922380b11c195872cb9e408470611b2a68008a594e40d009b852069189e4fb280968181587fc2021b88e539ac7414365c16c040c050d2d67)
(k 8 12 0x1022d8190219f840cfcc0dc4e04ca0dc13069fdbfa8293904cdcfcc177ac527206968198e8684cdf6c0c20cb627860dc4e0409834e4045c492260d373381879384599c3f0c278109d1e1f95c8a0dc1c3a1bd6069482ec767c1a5a044211d9f0983a1a6e460229b8ca7f096c043909d9c6e1e07561480785c5802149ec08661485b28e13d3840413e187819c80b05418a43d13c0a380083e2c53864680a7f33174b60fcc3f34f97e101036741)))
(br 66
(br 176
(br 197
(k 6 10 0xc7325177e1788892c70bc4406f09240d0f15c1a23473a07b78092b07d5564aaa05e570bc4cd4142504c19940706b49112f032d)
(k 8 13 0x34d20a6044a0a3f600b02839215efcd21686835470fdc4520ace458128e014240f032d01101092b03f8b4122c5a020187b386281979177a20822061a2a8221ed203ec2407063885dcb36cf41f5091759cbfc2fd3309f971eb228268e220a4a2e04c94349f9987e7a04efc053f03c4cd2f11015f05533819950415ce85c8680969a806328073b660faac5542b89e1a06652d251f))
(br 164
(br 127
(k 7 10 0x7e0196ac4270dd6c0756c96c4cc658cc94a30d474643f0e878a851839885e00fbc19a3072fc5c12818896819350b60a31251d530923a0ff8ca50706ca5709a96c743f4e33305bc614e8c7e0e170b476e438d73461d9d1f847052d1101)
(br 113
(k 7 10 0x5c70885e1d7ff14c02228bccfbc0129956e4018781ea1997ae494021a81d310fb03a6206028261503ab192d00e62188b8013f717eac4c916988e95816c0e881e36458019b589a82a383a03a6601039b01433128040cbf41507404e10caad584a8f00d880e178013ff1683df8150f47866b9011d3137)
(k 7 11 0x1586aca03a5e624a00366028e954b9310020e8bccecd722e4a384b6b9250664a015c8b84f2513cd43d278549c9bab192d0b3330c8a81925551c25bb9011e9b81837350d472ca1c84e6f02004d4ac17f87e8821e93c88337229889026f31e86eb6664d83d272d9b862188fc5b362e0603832372f0b42d311dcf2513)))
(br 161
(k 7 11 0xac15573fb381d054226e0bf40e6207ac18b808228f0acce2aae23b48480f900f78aa322a806cd7200454b400eb612026e127c202ce0605c0b26389c8fe05ea3a923f08a7f2e20a225e8a4bd14c98292fd1267ee25f83862411d2f501c41818e87a8d27f053162d31b91513)
(br 179
(k 7 11 0x3941194d4248ce785f410b46e1b844acd415089241508f29289815e100565352d0c56484526acdc0e8aa3c49099c2338a099987f727096c44940c1a8acba2e45423c27e1a85b350fd08a823f80a7f2d351149670fc920a8ce0a3a04c541796a48c821b91e80511130b6646712a48b81c724f47113210051f120c62b61fa11493709)
(k 6 11 0x480c928182554075749524129549242338550525111319434938d4491092818ca1b81c68d2121c82a03854e43f07edf672978ae924e555172501202a0c9331252137133d)))))
(br 161
(k 7 11 0x88063786f4687e8c8062e16d2338ce0a8c9185367710a62e128c85ab91a0b3386e1f60ad9ca41bb2467bd0305da4332298838081b1905c2c0756c36722ac945c3d37030563637066062ece1a07c44e062b0da7e0fc0e4e6386158de04558c89c560dc2f227a20cb4333f5b2513)
(br 173
(k 6 9 0x5aca18b6c2d3f31485a377f50319302c30e40d041b8083713813505b9e00a68211b8e8fc0d058423586cf968183f4908e420fa83b3e2e5a0cf6c8191371325)
(br 179
(k 7 12 0x812d8491704c926ea61bc3e607c2619362ecb463c206320dc49034b59d4c6703f207caf81cfd8bfc16b38fef082904e7edfdc773797f8a63fa564180c971d384e13f72ec06de1d0f706f372b01f84c46b818920d672d193504c0333998333f71f3158fee1fd0b4cd9403fab6065a06924754ca5668c928296719c14b3ad8f99869b193289d1c8186f0367e141)
(k 8 12 0x2ec4a6098ce0300c3dc0526826426201969182652a9868032d0b00296ab858ae4600d4c34088382c371d044070d00a22165a264a32026521607d4c261a067154a2b8f8dc8c0642d5c0288899283388898110b1f30cb85072c0325a37bb6d0b4520629c090265410ceb60f8dd4c069b82d1b86b38c9a832978ca19570b459f3888dc4c8c3488805572d0b0a401938ce0a22019b826cf339565b032d0d2533)))))))
(br 156
(br 81
(br 179
(br 147
(k 7 10 0x1e968924f85a3246a637885b9e16a389847856f1243a8c8f8418c8db3e46a74611c1a0abb3a80e23031101a0b436e7448507034336ea344ca6b4558fcc3c7a24c62061a896a43f43398906de220ea435419897983d4541ced185641bc80dbc038171)
(br 197
(k 7 12 0x3c9d49252d681f99374b88a5534c94b5a128c552e206a1552221fa24a955a4ca9446cc65248565200cd556f2de1284b4a196746212d480ca40441e2dea774fb1dd4c990f5321e206889fbbc84a47750359712b3a4d19066d2ac7cc7181dbd4a5771fb8f94b5a0d744831a918da14d0a0a6a8f7e1a92c0d47112d)
(br 187
(k 6 10 0xad1e4ea14d68f2750a6b452a9827ba2352bf2248921c88f527b3ead1254a174608924495b14c974b66195fdc353f76f0161e21a8380d11266b4a419f19bc53a51e9194a3d472d)
(k 8 10 0x11a168ea7e718889816eead86256078f2812da08f989749078b52c2052c144b2d00c4a810f91670b4ad388788574a01efc6f710f09b0ac9094ce0a221022252258d4b43d00ccea74a0187c883d7b19d0438a956c7a4a3f27230dbc495305b725e87881e2d0728c132d47bf0340db92941e0e0f1ad115725c88e7dd2118280e529191c3444028190214e8c050fda9251580f4b677117))))
(br 149
(k 7 13 0x713fb0f678d23433a9866071304f2cae33c6d580ecc01a0f670353006cee2019ed28ca01e078644c7bc2720609c8206cfbe5b8ca3b621e85785588f43c54a3c818bd94b283100e75045237c200f661d13053661d37c288807ae891dec568682cc785292d1f)
(br 161
(br 169
(k 7 11 0x12819150deb41287c8b84a418cc0e441391cdc0d0cd583fa4c8f4e232064092df8d837290489ba9ee82c8c17a8a7ba4e33056c3063b6e0948dc36730c4a8e8a1280d52810666f8589c0cb4850686f7a3a05b267e6451020f93705e6437c3273107)
(k 7 10 0x711e8182c198ce196f230decee20b5703303059c95a378675a0cd4ecd1a066e65856de5367132f2752ac7a4a23474de70a64de72116359c0b0448d4e292d0319850224600e440ba9df803531d088dd1dad1b0df528ca984ca940c64ce226fa14a60bad070d))
(br 173
(br 169
(k 7 9 0x463a0638504996f939c91c18afc80e11df9688e0d86a5bc2491d1f2441985cfdc3329c887c823df968dd491d1f1277c94472448c854f846620e6fa45c4dd01f3c35e10b51efc252440fdee12383303c8835231fdd1d37)
(k 7 10 0x5a060b01f8d04a2dbf19750f905307a301c7401e8c7c2c34378f81d378d0b4de3c80c4a3a330a0191c118e9c4e46f0e8ca5a3e0f8ad40f75e88c71290337003370701d22a60370307a309149031d1f0d01f1a8a6f6066f763881b23d1847070951474072d1f759f))
(br 164
(k 7 9 0x2981f1315b0b322983a2d132519016aeb1245c6450389e5803afc647c168c856640c8a8320e11ecc230396832dd1d1f137509465128c82c25064b53253030ac6e0dc8c912935195d439411143707102bfe9b91251333)
(k 7 11 0xcc1119032e285990851130c3fc39612998990f9a8924a32261c2a528c5aea3eae1668f519e124898585d9ab2cc733855880bcb02ccc333781f208afe84a75bf1f195707c251ce223e384d4dc640cd5b0c111d71c7c2d8fc9d429828892e580f9489969107cbf89292366088f8819137331323))))))
(br 71
(br 179
(br 178
(k 7 13 0x45192501c32ce3903c123d3707c56671b8ce370dfbc82361798ac20829c88a8337610cfd21a9b8ce1e9ba2988530f87a324a3c8a4ac0f3cb384b2932de41e721a87a8a0cc1832126f3b4607c49192b1e59c032e60c126ede1b99c9113e7a194f1065dc4b1e972bf498cbf8ce8ce8219c6f265e8172a2e4982ce43c41748b2e3d540481f30593393f)
(br 196
(k 7 11 0xf5015140d4b81bb7c28343d4194785c169b85a2e1b73a212cb40d8b4d4963e0ab5a0a85392906be8c79dc82d359703e1935259481a854507029af882e2ddde3065bcd45d6e8de328a29976334a0145b22028b9a602afd88a6f0fb3788c84918f202cb8da2908506ebe88a64b0c82bcce9760ceb6228486829a879413a80da9051b47)
(br 214
(k 8 13 0xb94a8ba988e261191c7c1bfd20e2699124190f11f03e46bf2621e4ea02d4846623e0460b226d5ca9d181e25ca4449195311c4c6523cc8495b528fd982fb3c9599c790ca390a6ede1b47d447831b45f69a0b83e46471340b1f3a6489d56a0ffa0c31d303c48e7fedb46024dc72118d8f28f9206e1e21b82afb823093903c5722f2aaa33c4b05ce99e05cedce89720273c3d4cf97070a72238d4cdc42b784c7183c43ed76a6325294a163e463680ab62156cda3fe35472d)
(k 8 12 0x1f0f9bbc454cb590a0d063260de507a8aa0f984cb6e7446b0d893217bef48a62b304c3eaa0983d5d65a0e04cb41f31544ce43537295323e5203a3c1f95685a3e625b3c985a02b380a8f227e097becb12c5c2284a646554a60deb4338dee5bc911ba9872672295a6f2a5686ea6dbde0fd5a723794c5f0c0b039bc07991f8f982306b386591f18549907191243d2283cf9335a378753f7450b1fa3))))
(br 158
(br 122
(k 6 8 0x163eae215bc3c0486616641f0378e11b30c31a09744360e20f84ba111f1d13057065183f8e3a888d86e3a92c7de40982a0ca9752555)
(k 7 12 0xbcd3a4ca0bc8621eceba8ae00a3bc2263a868f08cae85d3acf9e8163c8cab80885c8c310701461311de1131f251bc3e1bd5c3c261949432928faa95807c6d2d54078d9e419255707cdf0f8e832c178495544d9c1e84607955c60d740e33e067b76025e11d550d0ba121901e6190955032de1d3d044e23ca0c5b036f0f8537))
(br 149
(k 7 11 0x623e5980dd1188fcebc838562d952c403d744525a3e6a11a0632148f966099577c0f55e8225f151a44a47d62720f83f6256ca154e45309a3409e3819abe755b30f4aa1fb8d280fd9fab680f093ace87207be569c432d68fc8ca2b1db11ce1652b9c343a859e85a73b1d544c65b11f1b)
(br 173
(br 147
(k 6 9 0x77b7c280e550d01c1d37c297435bb19468e2079a0c1d3781c280e1a018d6ec290dbacf8123749407099520c120e87c049883ee8d83e386454c1fdd3513)
(k 8 11 0x5d03a1a8509bc93a1198ba9222455574ea1fb7cdd5513174a92a8350a162e994eb3e2a84942ee8e898f9297601a657499267bd3e0b0d1ba3a4c8941c4c53026478e6f2640f51d070264a2981df8c82609bc90a0389819d407588230e89eeb28f9681fc906665221743eca0740c1a86c7426443f024741c34039f9262eb843e6a2f4142476140905503099500699090c4946c13838ba1fdd651339))
(br 161
(br 102
(k 7 10 0xb41d38c184608aa82c6f71570070ed68a8b9174894a3aa6569bcc17488880bee8e91efd543447064471d6f5244dd238e9798df4c8c88e3a0e032aa1dc706664e326026b4a629c68bb327100dbcde142d024c4250184998bf88397983723038773c82128dc25588ceb337c701e677411af26e25a94713)
(k 7 9 0x19d5c049bc29be4c94c3468ba8f282049886e070a1284a16027a2f28e327441b8fa9884de83871910cede01c8ab8091c60e4431071314c2ab914c8c1cd18c45a0e1a00c4a320c4722d09378595))
(br 164
(k 7 11 0x41a9494d114caa46120647d320647c4c0c8fa983e990984aa5539135264260446554529294a12a62947d320a898cbe711c65542552a9df8269915c2641cb264a636845541be3a644c242775dd1b15562750aa72120747c0e8f898031284aaa6465940543b4a3e5306e1d190acc87092879966048d48e3a32cb1307)
(k 8 13 0x6558819550326a2ab150a4a32ba8fab996658b80755659d47c32aa8c898cb855d8ca19474df0b620246c73b84641909655d8328798649437b2c7437190985195d5540baa8de67524491db6e848e34aba095bed67961623a528b84b7812b2aa94ade320a30f30b253a865751280ebf39dbcd4647d5c5511c2aadee97bc2e71f1546e4880e6fb61232ba8aa1a82eab662cc2473d99a9b835c718a6bce3e3209654251b0ba0ef0928c7e11f35cb1323)))))))
(br 179
(br 178
(k 5 8 0x181f58302d48b883a92b1262641d489f47a99261e066e1e7240f0339)
(k 8 12 0xb11b786ea601c2eaa531146fdf2a0382c7cc031e4a6cf861180e069167ea437032459c75659142c7c24c1ce413673f07cc3e0fb0dac2510425e55f707a8722d12dce88316b01b7245d1204f225bd071963e390cc6a6e535a00c726a5c88c47b74a88e8a5ca5447453f90a446475fd0502f720391d1414fbcdca591194060517294299ab78c91cf9264989a8a0e499480b465bcd41ba6a29189a3522a3c282e2b08cdc019a968d6ce132266735470d11))
(br 158
(k 7 10 0xea0c9e8089c40e143c07c091a0f859321f13794710a1e5044f2c034b1e42aa591a2637a36140c3d9c0b388715d00ce30a1e0eb963e7a2395a06859973e3e066159d545b1e4b75f216f2c028b87a081dcb1dc1d38828b817d108805b3659dc747f8407507441d05471325)
(br 109
(k 6 9 0x35819a8c8a40f9a9d48c09a6464294b2b02d3258904ccdd589e83258a096252967201c4d62033baaab107c66770ccc71fdd13231662627f75541fb10b07d36b13d25)
(br 95
(k 7 10 0x4c4d898032553264a60b4644a260e1a3c99cb12b16a58f241a04cf09bca380319149680fe594c6453388063b1e29370e21f8507d36536589929e80ce3c286e2ed4c651a7ab12443e07dbc655c370f83a088f9c202a39bdb8e71100c4aba017bc8ecf37911323)
(k 7 12 0x3d15c1c81c287806962b8ae33a598857231e92e7c470061e410f4974403298519c4c8794c373d030d0ce04c3cde04338967262338967203f1d1f45e43d02dc40de100cb66381a3ba2264b7a0e20cac4b1346e1e06338f4ab034262e429b87807394b7906f0a1f9961f2313001a9aa95c264609a143c119c44cf644410340b850309c173331072595)))))))
(br 161
(br 81
(br 127
(br 179
(k 7 12 0x3680340c28066e3e61990a7ee4792405e303a18a5033700681a59103e4311bc40ead023743edbc5d4c715a87e661d59894efe5601b178655b682e0bab8bea2fae1a08938d3f303e100d0204e047f016f40d840d81917020e00c2d1e0230b1f222ae04710393294b)
(br 149
(k 6 9 0x3687181a5ab14c6f431bce71d48956325590ecc851bd2413388b8de1635889fdc691a03a354c03e4926661171a503)
(k 8 13 0x1c40549234a62202c7837c9d88070b87c81fa0754c449b1399d28a61930c271f9f087e9b4451c69416231a070e1280aa29b84f86621c3968dc358a08a62987c90c1fd904431fd938229fdb78d58cc681c283845cfec3e51a2049c940387c9c39670c6e181db710b260f6209cc429d591a4e066e2612803128b9c219a96fe1cab1280c446c0cc38cd1429e183e76208a1e941cb114bc2062acac03e1c36f57214a62984ab1e714e946ca542986a5170651ea537070d)))
(br 197
(k 8 12 0x20ca7058d86e0d852a783ab2b0cf39c4eceac0f93a8711709c860e273207c9d4ab13377907ec05b7b89cf20a1fceac8b271b264ea860280f4e3695736ea35dd4057b036460583d580e4fc25a5589f29d271af36ea6e061c9b4614a80e6644c9cc40af2558d201cc44c9c37858de8e83162b84c6e07c95cab132b1a4de8f063847ec052711a4e861d4f5362341c9cdc0f0ce700f9034f9a51beea488983e4f457158064e098a70f9039bab25)
(br 147
(k 7 11 0x1d40110202070d0f5d6b4011870e01833ac6801e94f56630cf6361c1a2980ebd0c23e6535a378dea76629c6c2815290f41ca92d82e8553b946808184a3bb7c0f51521c34c706888d887610df938729103c66f9e8680838a7e81503a711a9107c90bba06c2de2089873edc473a8a649902663e616aa503ba065582f345c99f990c0d27310713)
(br 167
(k 7 12 0x3f42c8d2cd4c0cb53a80e14298182234a985ab8da0188822c30f9ad85283818b3170b532b408b48df061656021be6f0b2b002163884635e4534691aea06960380f2601ce6dcc718e5e65fa0e9c4712fd6124cfc5f83ac74f38b2fd8e721f83f64c1c5c1f301ddce7df0b1265fa638585ea49949278e7e0d862ee0e2a55932f2751cf664a308ff0ce74c96c4b8d031113)
(br 192
(br 99
(k 7 10 0x11696831381ad61f981bae270711a43a15bf848c4d13bf846368dd0f90ce649c4c717283dc61bdb908c0e02b8859c8161307bbea54f90b63ddf9d14b526f8056ecc73ad9ba3885a9891133d0f925)
(k 7 11 0x1284ac2129d43ec75128960d08e1a02f60943ec0e9b5a1d4b63401e177c535730c4a106752fd3c92d487c9666f0ac4a9a368ac41a992d4808586d0fccac046d15cc8df5989a1f2575600e624e139b51ccb20cfcc83ab3d95e181fd9fc70c3d6fbcb1dd220227cb0d03be2bed841ac7b31849a11c165fa79a90f92513))
(k 8 12 0x361b5a0571c110a83984010056c271b0d1311e150041b070dad204eac38d00f62068084e6dc300a221501c021a4a262151e098a8261a020992c8a38960a90e460678e3a2314c282338828e25301c056c071b1220e53385264bdf378b6670b7206558014cbdaade401f7c9c0c470550e21586dc930fc8393e181f81da6f48201f266b6065b90a71110f61c14944c1b0d31656005ed4af201e2f0c0322da4a905250b39))))))
(br 144
(k 7 12 0x5482259ae7840cad08859a2058cc34330583a8a22263c8115b25430957941a2c523218a2c7445898b9582b830132754e8826b64a16d53a3022d8a40b02ee5ad0770c0e8b898680b8798982c4744074344c088b8582bca380bc30264e061c23a060b00c270502f448501ccd6c4c942510a3a061f81d2f5874290a5c8b83899a2290b7939)
(br 158
(br 196
(k 6 11 0x90c6e6723886371ad9c79473f904c6e029e423524744607036713ec2e3c82a3c39022081494670151de4710e90c193702e1da768b381c2820b3bc84113b38dc0ce1257f)
(k 7 10 0x51d8702382898e81ea0719c6712898ec39c45c1703a260b0263b0e8e20cff5a338de1d34be40b15cc3388cfc2022e0151c6727d8ce0e2e0f987b86713787a30141f65b0dc41139fd9c0c0ba4e066e09b3c0801c39b84ece428c3050b13fc0b6182e27a202f0c27130587477902609b88b875050b1c61470ba881271e96c67e185872593))
(br 88
(k 7 10 0x2ae0cad8605cb47212282fece37032ac5a09e459c0288a182d0fa9f983ea4e6e1584e6e034fe4ece2e018ab4b0e36e036e41c9c4ce5e408898730e0cc871e119c4e6141b8222e1a208c41f98b8dc86070a0e21811ad372e46685088b808830fdfe3c2948dfc4417089c31f0a27d8e427238288e3f91fbd72ad170d9125)
(br 179
(k 7 11 0x338f8a0906409bd4c17469e88e96f233958431b89a2f5a8d10c2c4d1b81ad83a9284a07523fa0cac250960c199281ad8ff84b0338803338ff8ce0b1e19cfc67098e80a37ad0d0ac4ff02b38e249899b84683c98061ea730e1b83f0f124c1ea3ace920ac743fd68ce3b860e898372181b88adc303b0e261ea3c90f867109838b8b90521ce2723c8ac855b430275a71170bbd)
(k 8 12 0x10a33a48ce371c8ce3e61ce1b861c2b30d9c87393f12d0e238e6142c05d2cc44b3a89317234e40e1c408974456408956c8d0599de4478446f53c96c5f4452070a1e59f5a0b33881738b8dc0c341361cbe43386a7f90e01868ff82f95181e60997ac9c39722f91c63cc756972e3270a00cce3e6c339d32261a2e6181331250340c6de143f507ec38991d0d137906e1a03f71a5b1be4a661c0fd96c4c6e4d850339bd07))))))
(br 167
(br 98
(k 7 11 0x6d09a2e4c4284ff2f92f4d1a62c0025f461e20eb465f4a0a160060bd2194dea5b851f90e2022fa58f11bd23382d5c710f9c283e6020053c4271f92dc01e3e9131500667b519db402bd82ce95287a3f2072a038ee0fcefd685f25e37a976056b0663f2b7c6261a2693fa5e12d5c4ff0faadc28934d7f13fc348b1ad85a465194965e635069255b930941fd656b0511)
(k 7 12 0x12c8bbb0183f111a6b280081e18ae012509a3fa2730d2af6256500c27c300109d3802d6b64a2fca4c256b65110500c651fc8fd2f6068ca5e473f9f880188ab84c8c07cf8c341f3150fe5626b2888089a035ac0386d381802538ced6260a09bf92969ba32bfb80d532b802265fe099e8ca13272c4a50101a5bc8056d04cc413058d84e0085a6846250375))
(br 179
(br 177
(k 7 9 0x5225bc856651252db403056b51a2343c54a163e63c924eb860ea0a5f23abb82f2f9494689802929d6a47f2b02dcaca24852dea54b1103fb560186dd419c14bfc3fa3d3500c4da32964c03114be1)
(k 7 11 0x1a11e3248982238c4c3452d6805e31e89a36451c0d089e42588968969203835116106f08a54b0066bc3220b46d099485a3694eead82d149a9594a2d1bf52438878826922d8144411a5294b0ee6a6fa44296f411dd2f864d9c25338ca22539acb42b3294c7af2558ce6a37b8073a6741e139))
(br 149
(k 6 9 0x24899228e14ecc07aef898b94a38b784881d2a984d9c0f5023965207a996538a33d29c215d5ef80d0889d887f6b336cf64106ca77c1b598112967a5035f)
(k 8 11 0x2b8a61a0457c2c09858268e04c34a5297742d7dd45733a3411130bece489c60e261a3356e6917104ea17b4af85e58096cd7c0c11671d45203a44944c7501a3427670fec1748d98991822a5069255b6710a0d47118b885b734af8599801f084e4c245ec46061a5280f96fa94bc2c6e9fbb2dbe264a0342c25134711b0e0a44a0ad261a3417260d5f194de0683803e16937c69a50b1c3be2513393d)))))))))))))

set_option maxHeartbeats 0 in
theorem closed1 : ClosedState (140 - 4) 279 (0x4000a100400000000000000000000000000000, 0x12412840410000000000000000000000000000000) :=
  (br 166
(br 132
(br 179
(br 96
(k 7 13 0x33cbd2eeb00997026e41c0b013910fcda9561fd04d9c391f628bfb82444bc3dc7f705f56410b1e75c632899cd49510674ca134e07a813d61fdc6a38848897b580d1d1d25ac9c3b18d249c3b891e388276b0e17c12ae51234ee26225fca088225e00c276b0e00ed414790140c05090d47)
(br 111
(k 6 10 0x1981928ca1ad7c0cd43300c24ab3c9acc8339982c12da6b84fd71f9d295666319c42c06b584818789a178cd6c35eb8e2162f2accc5f090313)
(k 8 12 0xb64a0296c0c65066b64a0d66a22319c42c0c353286799ccd6c969c189280a5b6503cbe06f7b21ca2f1cab6c5bd31250c5e418928241341364d5945ff04f141307ad8be60f73581687bd05038900b21cbe4150a06791e467048d8f2338246dbf47f4790470e078581b08060ef326a620d68212628d40c6c1c169a9b40909bc811c136b3f7e30501e140c3405ba87e60b41036054d09654f)))
(br 161
(br 144
(k 6 10 0x10e0b02f1a07e85b596a3e8664a2609e5c65a349c677a06091d04a26468a527b50304838729dc981ca51ca77270e1c60a3b870b63)
(k 8 14 0x5fa44d0a00cbd091d238680bc899c0c23c140d5c032398c24f7dd40485c8c8e52b181a78090301e207277b0e3688f23e443b7a070ade2f7a4620edd4472f69417230c52abd2f52f64c0e1c4b98c2817031894a8db50c57c4312d0d0700c7d128331d2391a0e061bb21bc546b11888622e047a41c03ed3c0c12ae11d7a3fa073e8090187d803a511f7f1c0e9f0a17f45fa8e2311c46118b88f26de2388cbd9307871b))
(br 155
(k 7 12 0x1d4131d4ae12ae87d8479b4212912f200c825fa67094c44686a15e4d4570ae1f6cda11b9100626018255c35a846dd5bc379768447989061448818437a1b1314611438d8edd41a8417912de989432a048d52a761a0e1dc672e3b9125b3325d9)
(br 173
(k 7 10 0x10f220ec350e0e03b488706c890e0d071c5a7bc037ac8e0f5a6302c0b2f0bc258d0942da412c682c33208186ec81f9a78f2f63ca08f8419107b419165c332c0717c8827e309e448d0f9861f917bdb07e43e3db2c9f22820e918180e05e62cb127d2513)
(br 170
(k 7 10 0x27420be9a0bf6c4dd42997d3c2413330138950999124f09dd65142ea03e8206750871f92fa784ab81201e69e061b75136f0758d87234340d9901741cb07e42e120245e9a1b750442f17331307)
(k 7 11 0x1d4bc25870368236d940fa08dba85f4f194d27612ae0ca761ee440c2461e5923be178fa08944c2f2b866014cc95a7640ea94ae13091e44a04ab8a60e879cc9a8130ec247405a37341f8ba9044a265eca02433990cc4c74092f6900c2aa34bc4682a392806352088d2f239299ec80333104469892e68760ee94240ea099cc9b61983b4abca5f2d04952513070d))))))
(br 162
(br 188
(br 84
(k 7 10 0xcf653244a88ca3d6c9b26f364b165b51fc6f65b3512f0ccb7134fedea23787c3804b7a88096f0f57024290fe88e09b79fd07e6352f10d412ca9fa3687ee9133cd88e3f319cf26a3f209b5029775b0bc4ca0f8a4c6a53cee2023687cb1b705322b79537c3e6a6f936712f1638a46c3329522a63d1b44d138fcd889f23d1a8fb281f9df308366d2f103f29a27b6b296a7129014b)
(br 184
(k 6 10 0x4918a9e72bf9d8eb1b096fa3ee1947dc1f707bbf86dffc1b4fb01fe0265491263287fa7e8036e769a2dccc771dd5c047f0d8666fa11fced44198094a336f0f0b6ca1b4b1ff)
(br 194
(k 7 9 0x57da9d81b5f10049fa1bb33f10ec573f8da96be21fd44021fdb43697672a1d80125af898f667e27287a4b5f1144023686d2ece547fc1e8ff87a3286d2c7f32a7eaf880d8ff83df4c1f7950369e0fbbee4da87f32a886f19cda24043b0ce6c3f2894bb34d)
(k 7 10 0x34c3fe16ba602761995c090125ca832a7bb4d2a02298fa02969a06c040d8083d5c57036a6964a86c7d291f53407a7240782d5c292c6dc0fbacb9491299503f658bea6b28b2291b4b2549530f28259526d34c2b203fc7e5127129017f))))
(br 180
(k 8 13 0x57c383ab7131260cfa694379dc7c247a684cede1d440bab8580703123be2ddfdd32a24d54b73264f7c6c4c912e5b291df03926deae498528f897a8050d81c9b78df93528383797e83395279bcbd77d4b6f0e1e5bab4932dd5bd39228e4c1267ef1f2deb903cbf5d20cd3207b797eae4fe6dc1419a956452fe2b7a403ccbea034d1bc1e6df05b501f5e4c0fdc0f0f36f4c87f81e992fdb78701)
(br 212
(br 84
(k 8 12 0x1ede330747127ef1832f5a5cfe4c36e020074c01c92f11a550f03c13613312cdf31e444cf45c1f45cbe0247ec27b56bc68791a468b825eb00c4ad75a7a1481b0187e98fb926635dbf47d2f12a96e5202d211a9ed212ca44a348787981b0f6fab8d93301fd0f18544fddbc3bcc36edfbe02160ccae162957c665bd8a58ca6f510dade46b7ca5b700dbc6ceb29564b529690f2cc0f16f0a5dc036bd694a07b7b9edc225de641e130f301fe9fad7274ce6db5df0187)
(k 7 11 0x650065c4e9953fc3fec9298739417a8b8036e3fd297f001b717802160f4bc331ee98aa3da302c7a25c88cd845dfc7d052ea360cd6e96510099e16ca3e89e37921bc3c516502e1ffe51b0bc0ff29017f874d))
(br 92
(br 220
(k 7 9 0x16e020fe7a9625978b85f1dc045f1dc06acd900ed96e0fb8be6de7014b2f0b1941e01d44074b2f1ae361797c81e3221615ebeb14b07db80b1781efeb66238fab22fd702496149b43c4f9038d5ded452879be9699b70187)
(k 7 11 0x1fc06dc2892ccf0fb9ac04b4bc19a58965e2e2b8599fcf1adc0414f1bf8cd258f9b600a58f985a004b63e44b28804fe5bcbc2c134c9326632962589fc8525a5e58dba58a519cd9ec6517adc6742a25792c5350a883eae16296840e6f5b8784714f195a1696afbc7d2295235a48acc5bc6b26d9ae1e21f794893e93c7dcb4bc3fc8fa3e27ee3e88ef6890f3b70187))
(k 7 11 0x7802920e93f90bdd36a71693d173a434a59783c71f4877b51dc4be7b32f018737c2fbb6c1e1480bbb7e1c07b495c0a5a5c43cc5c6cda894bee6ced8d2d95f117cb57735d6bce025e161b6963e21c3c0f4b5f0e914ccb48f6414b12cbcf40592c7c5e71b9c25f1b9cfdc0f0f3870ee0f3b309f44b4fdf01b7)))))
(br 177
(br 164
(k 8 12 0x230ef583f6d60a4d49e5a128249617f5fd722f024743b21c0d1e54169789fa5d00b4e5a3a470b4a4d64403e93e308f5948d6149aea130afb8bbf8ba5e0484c3b671d6900985f58b6e493358b5fc461c611054f045c6768e03ecc7d6700a227d047114fd2e9d8482d35131d01234261d99c3b135f102776ba004673201a5812148ecfa96ce1884c9414a782900819da3d98297d0173ff3ff9882a17034f2d07)
(br 180
(k 8 12 0x4b485dd9330a5a15d01bb3350038d85ecd3c255c1f1d413b626463fb643a8f83ee6f33a8ea3fb62608c14fe69570b21c1b01207b2075706c2cebd981bd7ad1b436120b690f04a162c9a91c1fb82aec4d7d0cc12bf8583a59356fd1fd02c2d269a82d052684b280287f858260b2301fe16355923823f49a47fc9a23adcba0b72525b852d9afec989952d98261e7d206c1e130f3b90701)
(br 196
(br 92
(k 7 10 0x29594bc26098b30e0149465af2f1b24a09d7bf8580932ec974af007a54f095700e1e637e589918070dab87887314fa3ee060129e367d650071a27e286cc41fd0cc2f90b610be42f90dbfb927ca5204b2bf86fd1fd09f6e5204b282808ca1dbb80e2e25402ff8a1a85202148059414618fc7a41e0be5940e5235a254ac3017d4b)
(br 84
(k 7 12 0x25529b237a9ac4f2c996c998fe29364264a162b8c75c8be4df9626465b94a2decd4af7d229035969aa5644ef05b2dbcd22386ad76e1ea96214a5871bea54f4bb76c85259690f09435013352d129b47f63d42504b35592d2384a356102cce59898feb7e80e84cb4d4359684b281611ebf6dce35d2901)
(k 7 12 0x6a7e21a8fe69036b1a5761f4f6dafe1f49413c7dc244a5a4703951fc7f6d239d9b2351fc173b6d03c94010d5640f00ec969895e57858ae07011fc620d21f7ca061e018c44f7f231b0041e4b5c801d907ae494018d08c961a92c8e0226118ae1e018d40455818d52d9c47429a4031d83ea2d297f0b61)))
(br 212
(br 92
(k 7 10 0xf17fb74b03c56e1d010654fdef5b8d65a5e2c96e5e17964c4131bd2dfc5c4b164098051cb27f20a07d5c75132f4615f707cc3c405fc2c0081e2b80afbbf81b5f74701fca16adca400eb81605b7bd0f10529616809781ff6494817a8ffdbde8384b6f5987)
(k 7 13 0x4cc44b7f428ce1312c26fe03c28b801a58059c270e17a1e30e14c281fb1694bf8581334e59d629331a55ad93d1a42e334ca06379a43d7ac2d7b19cfc4529621eddb212b48787f238a61c041fb078857098fd8b51c12b4a1c961359002da1b128c51fb297f0b05))
(br 220
(k 8 10 0xa52c1e0792c02920f4462fd9096095917b48b81e018703c0223a5897720051c1b23a5d6802d9078da9612078049d11e1d2d9edc0792c1fd01e71a42f571b4291b4b2ddae029e006b58e25db9a45d23d42f6e5f960fa9ac29008946dfc2c1fedd2c1d5b808239fedd2c075b978b896568976e25de9fc96e57365744687aab41e202fe05f643ae6802976e5e1612c2c2585c887a0e01c3c474bb70a57f5b30bc5917b7e81f5c5291d7dc5e07b701874d)
(k 8 12 0xff6e967481e21db7013256e03eeb2f600b59697875130b20a5bbfa58d93f92c826965e2e258022cf8c1eab7164b44714e49fc828e30bab8b3e307aab40f25878808c51f73799d44dfc6d92c7c4b6f6b8651f7078af88ea00ec8ea2607ebc02976e365eccf00c023ee9e7d2d2f0b08f6e149b6afb716978074f30df40f103db8ad09db8527d2d2f01059de8788960f6e1e2384b29002960fbd0f10a41325db83ee7d2d2f0b097222945a5e5999b28e3568bdecb3a5015987))))))
(br 187
(br 155
(br 102
(k 8 12 0x178871521c7719414451e3344ca56e8d5747787159b5902a213101ea29157f06b9a3a87d99479290505441aff0149ad7572d8ca7f028ffc39d81f54abf8bc0a2b96eba5b89a1484132dc1ea5b83d74ca5014fe1eb46955d428a86f5742805712f8f04cae08c4cc48d23574bd0a226b81ea8f04c07897cb79dc8d342f479ba6f0f503ecca460a0bd469a03fedc54af932dc776f8f1ff87a1)
(k 8 13 0x970579303d08d5e41d86a0af28e0c2832e215843121791763a478ff8761a0ccc50a5da163c5d0d0cc2726c21a8a484214d652b026f66b04edc2244cc4823c8183c8289db9a80604c9c5e04c84d4c41c7744808267b09a1e2b2184c40b120bf34429fdb9c4c42c88be4ce85943fae86677010931998bb86ec928070d25431029a81d0d1183d595ec6511a1abb8288ac84a188fc45b13666624aca0287ea793135890046d0d1b42703bbd92d))
(br 149
(k 7 12 0xf200a54054ba7818f24e8292d89935ed9479278f60a6a04dec035ac0506f59ed3c3d448842de9e5213c44040cb40a53c2cad05c4c411485c982b8582f0b098ba7826870a42e85344f0294f4db313c775a1782eb2710b8f2b40f55b89908d80029e0a6a5a0d69e6a3b9709edafe0d58476a1002de37e68cb0f50876c02269e060a66a6681a789ee10a3fbd4687a11b67)
(br 169
(br 179
(k 7 9 0x2f2dc2c5b97a48bd3fbe9c67705125864c770948e17c96f1868dd4996f72ee11cbc5241353f4052d351991f8c44771966c477b06c8e7600a6a5b120591c01a3ba8770f3354f02c660d81a052d357d15)
(br 173
(k 6 9 0x4a27968872f14690e2e9a21c2f222485dbc0e3e8fe2f6ec20741c35238065a05e84fa4b221a01a47911711f8c930bd6441a9686c310292ee8e8079874350b260eb721)
(k 7 11 0x1f454421123022ee7d44858078917a6afa1a1bc2f0369e8fb6466d8c5508db78580edd0d750dd150bc1bdd11230b49a4d8d8585a1b5e24844112310e2f911fc290510a6ac3260b21fe2f517c88885891071a78c372c49854bf485b90bc4e324888fa1788d8aac81ba13eb740b888847d508ab79182d2f9095a46d9a9427d25910d33)))
(br 153
(k 6 10 0x1290e9a468897805292140897a150f9682365fc6d8293594940305e9aca6b8aec24686d35febc2c0a4b4d42daf0ce030714b5a19e941e71a05f6c05670bd9250d)
(k 8 12 0x80115330661a4780e1a7a0a9127b5d01ad468065d1983ba79a8ee8202ce001e69a9edeeb6667231bc4f13d36cc4f67012bc0f35d0ce02353a8375eee16ae01a1e606bb928d2230581e6770daf0ce3382c3cd047b6d5d841670542dbc351059ddc040541e616d24788cbc245ce4a062c4be403208bb3868ce02f9c54ee02664784a1a0bc0cca3287984a831a2e80f3170d0b3dd9)))))
(br 192
(br 127
(k 8 11 0xcf65fc334cb489a993f95c1b132301499b4ec95eae0d852d2261612a6437de5898cb19e681e6cb1307029cb136904b1a12ae8069909694b50940ecccf64340d0a4261361c618514b6a2d0d070070a026cd4aaede9e006665089427038d0dd90062a552984c1ff6b816149900e94057f329c38d878fa659d8a60994c1ca56f4f00c1329ef9a87d0507f0d610294b48060b5187f28751a68843f8fa8fc403058f1b4b)
(br 107
(k 7 11 0xcb1a4601e343485068589a0cd35fc3f85ae8933d69018e6c6bd87a4691a7f6225378b66660614e6266121bb200f2a1b85012638663fe07b21a198246b01566b430bf8581e6308b20ad73f90067ef671ad21e19833dd2301c21dd06243227a2cda43c3b8fb227a0f550fa1e63303cc2c7a1cf22d21fbe0f6440e0294e05313501405a11b122330d69cb13)
(br 117
(k 6 9 0x783d8a8349a1f5a1a41a1e1601756ae26878318f10934951d86cc8480dcb0fb56a13303586df3d30cdf0372e841489e4c126fa442cdf33ab0f13)
(br 112
(br 99
(k 7 12 0x261a299552c038685f76b213d0347a14d3d2c99258e921069ebded805590a63d4f6b0169c472cf58266c9e92dec3d4cd09816ea3e998d90d3d374de5d84c3d09a7c8a59499a3a831076e8fc9ba03e5938987a0699ec9180a873f89a2c82c9836d90388809db82f505a4f7d4ab36f4f6c8a88e072ac95e5d90d0f)
(k 7 9 0x9ba8275e6c998911313d5c0684ecd5d98ae04878af8b4a098ea7d1fb1d49c090fb12c43848780f9113ab0960287d48754f01e96fa9a0784ceef81e13d343d7bad03e342126842621183c14029a89ea7310d0999))
(k 6 11 0x13751e83d3c4b95030760503970969e029abc90a3a8cd14a781828d8439d86f5c259d8bc0fb9dc3a6807eb9d868759dca86c4eb7adc570983e453c0dd90509)))))
(br 127
(br 212
(br 179
(k 7 12 0xd00cb60b4e0983c1b6fd17a9a0e2344c340507fc078f79c6770b057112e0b6a019694a780535b686bab030960ab63fa69a64d12c7fc6f707f5ac14a5f46b3f8661307a7c89fa1fc475c057155038057134ed4a48d3e90e46888994a5b330d3b01a0b434769c3102b580a8e2d4346213ed414a407fe9ca5fc21d3ec934e1ff1f4f29fe05bd61)
(br 149
(k 6 11 0x855dbc03b88370b963783fba1288876f501dac0742ad81b0f2c27996c2c5914c38420fbe26308ec1ba1295f4cc213e8420e0a5f5a47d1b55)
(k 7 12 0x154c99b48113488d1148c3e586581a84bc4a1df5899898ae1872277cb0d43602b4ef89858578395fb31a2be346903e5898509f44da429455625f212be8117181fa55f1bb2661a428661a06dbd5c7907b6f1ec2520b5c8829a876a11b13510070a42898a50313c4c03576f04c5ea6c381ff298532d1a1a0e04a1281c686ec94a77468a51546818d6260ffc28036f571b0f)))
(br 207
(br 149
(k 6 10 0x2ad8a005aca73a761de181b3b0053db400222b25a3b14c6cd4079058405109d8cb0f0d7962652a98a613014f0306b6927948d22ad4d3c0c3647956034d017d)
(br 161
(k 6 9 0xa5034f0d81b15088986f151bc44090246e3d5c146fe9a1628cec7f7d01d3c547d11c120a038dc780b1b0a40e9e2202096344f234ecfa02024fb6a2d070d)
(k 7 10 0x1b2fe4cb48439871a2396331304afe34ec833150d6c3cb111300a76ae1609826120d44f2c1323764cc343d8487935034254c091ed05dc025dd3d5c2c8a61ce30d10e76374d4129e7d1506a0a7d0d49ed6c311130116a06a0998356c869b2358dbfae87b3b0106c026f571423635879057b351351)))
(br 164
(k 5 8 0x855326562665d02d155899ec83ef1a143c665d011acbd4bb08d65398968d6473b07)
(k 8 11 0x25896014912c030116e5d01a34d0377a31002a34d00585fc5706d2ca31fd8404163c27a93fdaca1234029e62728363ea6b7f164013f942802fe2597202d2c20cc4c85512143c694b16cee3fa9c8e3e22c85e34e6a30954df46b8c7f5ac0414440fa802760053d34c43b0d87fc1b28c0535fc28cec3fe02d2365441342878b95b888b40414542f44d0aa21f406de0714caa851b4b21))))
(br 122
(br 207
(br 99
(k 7 10 0x1b0292a1a828ae6586ecd389a2a84c145d03d551bb22590bd80a139046e84bb1089a5e26c381ffbb109768d10e586a951509868799d6c96a6a95053b002ae0681b9603d4841a7a0113085cb131e81a8f530133a029664af409e38a4141502c28028536e342d050d0f4f)
(k 7 11 0x1484a292b09e521f6149b46cb6d561a7509928292a07b35bb519705e8706a08c39d750bd0e4a9ac36ec35034024b9d3ae541424ec2901b6a410f73b76761eced7a275ecd44b00a782bc8ea1d8ff81547dd92d4c0084802d08aa88a1050b571b))
(k 7 13 0xffc78369a03eb2a4d07fc6e3c09804fe454258d90de82a21850bb1e15108498788c541a97c8072a1b110263c4b3a54485bc8d2bec85a6d12876aa610102a260f40d746101002bbd22f0061ef0b6e0a13fc3fed6950420653849d83682a782d67545e49d03049d808a21d848760503d90d))
(k 8 12 0x5704bca35010f40200cc80115268761a1f5a0781b9601093df0f1e81a34c9e59381a5e2872c328a83404d41a584444bd0ac4022a2100434cc4c4d1861432c781342d08a836437a1d876508ed3d454a14d0ec8442928de28f6523e5d84c43286e3c27198abf80158ec8129890b09b2070cd9684653f9d86a88fe278ecc42b84c02620dbf802d21fcd2769ea2a08cc484310edfd34311f88fe3cd3ca94e6b3b0d09))))))))
(br 151
(br 164
(br 202
(br 113
(k 8 12 0x94c07aa85703530946e7b221e99c8e0396cc83b8080aa66a25c14c45703110ac5a92e0241d1776d06e2d830b40c109587a6e629e274d46b031adb5f40b44eac6d4ae542d0fb83136672f74e819cd82969a9ca2b906ac250f4dc05470f4a61e854ccb66c0c4b9b85ae9c19585e05453008882cb9698d3835a7b85ef2a3fe318660137d31768f6647db4c56673191d3f46d0114f56b371581b81aecbdd1f44552c4cc7a359599c01c0c651e4147213b)
(br 99
(k 8 11 0x1c606a3e322a07aa8bb191ad2e4a5104e76570f68e02a0b3601c2a5e3b64f2e1ea61684a8a014772e8e36c184f0f311eec9d12e69a8830ff688c21299cbdd750404488377b1f94f095041e7a1390412e2a5c129084a5e6d6fa00a5a2a4ae286aab0fd4632f7256b0ef6b1ff18fc60be4b454220b2e2398cce834e06a256b19d047c03a987ea410127c8e5c2087ec94f584009a87ea6dab176e78f0c83c9c83413b33)
(br 127
(k 5 8 0x19b582969f42b14f6a413b3e833350597082b67f05a216b01fda73150cb80161410525)
(br 155
(k 6 9 0xee0376f63b6d035bb00562832e2ec3ecb630a09b60cac30998665a108015dbb2b6516241aea082a1e5894c025880505dc3b808ef6202dcf5ba7153325)
(k 7 13 0x6b2b8312a56ca07ec9507ae897981c424a1a872ca8301c53199092830a39a86a561db684e357d0315d3509c3135396511c1bda882ba5706419944191d8504231798928b502b68652731066b66d832d19cf016d399cb819d589df4ca76104bcc0e19794edb44b8da5a024b8b4ccd4014825fa5e6071049705a703c588fda08829733612563)))))
(br 112
(br 196
(k 7 11 0xa0944f1781a3c880084bb89f2f4b999b84607004235ca98120e5617e8ee461867c1e5c3501c255c468291b3e49079846a7fcfa8ee0a3f932b14f9f532f1900f0304ab831092b171766d510a4b61ef15b6bc0fd998079a3db69284f3119b3667050cd194f03351f)
(br 208
(k 7 10 0x3217238d03217033d01f1a5d19858292fd3182fd1923150f471828843317230cc6d5c87a8843389152ecaf12e68cc2c7c19956da4a7282f561e0646f3177b00e9c255417e8c8b91f07d8c2c17e44f12fd1923224190b63150b19f191133e3e5c9b58cbc07894bc4031f1753)
(br 214
(k 7 10 0x17856342b0a8896d770109e067a178f48901cc74e2a660126e63e30ccbc65f18bc646307a1e061bcdec31a709175501c332f04aa507910560e129454a5ec60ee3d239f234bcaf2953c1c640a85fe6d6fb030f494022ea600c173082c7f4cc09c0c941fd35cd5d95e3380392079819aa791257a78ca037b6d1f)
(k 7 10 0x3f88c543d407d8c2c18654648e7c1ec68da0f04aa84e669a8ff1855468798774f8ca983d4550a8b919533bc3d69c3687c325f2160a8aa29da23263532f9892f1dc011e8f999a3248802c603dbcc8d0f3668c87c83d2f50023d4f0f3007347c3b8250f32897b184b2213b3c014f1f1dccf29e3f60c3d0aa5c248e0a962994f2f195307))))
(br 175
(k 7 10 0x58803251f01222178138e12826b57dcdc07998821192b1fc2504979bc983303006d63b0900fad7b049580f7b05e660635aaca7310925170198182ca4bf4019e8666d252f390b1412b1ec94ab1041ef6559d818da2b818074e5880641ab3b094738c588c9785fa0a84a5f5619cfdf81e60db56b119091562e1f8e3b85e31daca624b1066fa09ab3bad63)
(br 94
(k 8 11 0x15a0705fa61fe149fe4c615680617e788b580ad9d69a2a70907c7a0cc7c2b660cc7dff40c5c0bdac641503cc04775308411d1bb8fa880088d38849929c045c24ac36896341dc7af64b5a1e81125330300e0cc7a5e1ffa6008cc7a2e01f24891798eeb4330088b5849b823115692e0e044bc33045ffac3fc08bf81c468ccbca707d3931843bad0bf48d2f25c1c4622d64580eb3ad0a6fe0707c8c445d9c0cd85920e15298c927d8ed125e0199462b09283d185225ad39)
(br 76
(k 7 11 0x17144ce0e0327ef363182e17b611cc6173e095059c7c3185c8cb93185e383f61702cac6e12a3852071191cfece22008ee6600cc8ee00e6816663e0cc8c630b0c61619918fe3865018f8466e0388cfece4711b301c192b04622076707f8fe1b852ce0f260a66a14c99141ce405958970519d04951c0380962678d02cb17726d3eb1191f03e53e5c9221ff1e075363a3)
(br 211
(k 7 9 0x6b1f881429c0e5f244731c592e15012da76238e664251fa30a4c96b45847a3459dd68d6172c4dc2525c0d1c444f70cc33921780e33461ddac0f3b802322a005f447093bad0666e2ba5c093b67094bb02866072e8e223e80c010fa9b3303251f9d)
(k 7 12 0x7c847f03e1656bf96229a359c3e1e9b97e987f97a7f0066e672993015a268979814c140c7ec8301dab469c832119c0601c19ae21093b470ce7607be841018f94c94e40107ec3bd706403a23e0eed436828da761fe5384a0e3bd15363)))))))
(br 159
(br 176
(k 7 11 0x2b830d55e3607d046a060f83f4606abe3639112bc6b3b66011ab030f578bb190457cd415822be6aaf0787e8c6473384ec194316824d9a95d1b082b41156061e1be1ec61928f563212aa00ba7d59ec0c3d5e09b4f0302af819110655e3f9a6a014d4061a81105037b1c401530bc1905114f092d)
(br 170
(k 7 13 0x2f179906c3460183d40e4185a06c33e1665f318b36f19a36383a246541b0c780c8d99c7416a7da7e8de1f31d66be168c8380482aecb624542e425bc7a378f45c3e578a56f3258a3e6a01874aa1232421682b508d995341a83cb400a5a326abe060ab31004d4990081968c8020286c0d7c244107abc1b096711)
(k 8 13 0xaf0de2a712a819155f0919c2cd56be060c848b804ccb3b88096f2aa640e84af8a926074bc090fd03ba34db90742f3538127661a39917172de0c972df462e5325e3a2a3786f3504d192e6501424763d8c04018b80300d72022e8f6302403190b3ab0901db3ab2cc240d7c2945c91df0caa806c724efdbc01bf8eb18a8a1670fcc8a830319c8f19c46ac0daf8184b8878212b0185f650859e5620818c8c911e173fb91030428f0a8e82e152d99093d)))
(br 179
(br 162
(br 144
(k 6 7 0xde550cc33b32a8618f6f7101403cb9c84ac23a0ec7fca71d9c8093b0502c1ee558b02c2b3561a3)
(br 114
(k 6 11 0xc22e0b05c1626d12611d8b81f1703dcbc2d368c05a6876c32603617ae4482fa30b4d0664a03619f0165a59d685917ca8e87b4d16a9a36ebac80fbce8b53624d73ba315)
(br 109
(k 6 8 0x548f0aba7244d1c85a2b7e1683b625e30833352d1841f0b1f50bec4141d2a83539028569a5a02c663e2b619f)
(k 8 11 0x11682092adf44ed980a3a4b93a15b0dc8cdbcd47298a9d6f3512e3289ab3245af6da028a3c90756e8f1cee2160a059840730edcfcb91e05a8d1639bf0756e174782c14368cc94cf350c28a833e3e5981f21f3648b3ad49828892c82c667e8c4b96414740b51b2437dcc5807235c96df8a8896f016156f0de2a5b7e2a8cddb3399b3f3a09ebb9f192f9686d893744fbcf0b6fa30e4cf0ffa691e154f50ec33a7051d2f03))))
(br 168
(br 196
(k 7 12 0x11c19c6e063161009192d00c190937338550c81a382cb87f18a684b8c9a82d84ac00b1fab202b748cd40281a38036f6689f6fb0bf76d75140ff08cff7e598b43c42c7c0f52280f54d0c43fd642f86534192d2300a1ea064148c0c91848e8a8311acef4c0c96c584a1299f4c670be3a4ad60be40d1c0e8c97cb4145f0be464bea0b17c6e2f15d8f9766f6697c0a9bee6c9dc519034d2f)
(br 202
(k 6 10 0x4785a2a338ad343b1a934194e8197f819cf0ac4aa200a6a5a47014c24a060944f2d034dc5024034702ad6972d00d9c573210609d315012760a27e8564f3eaca24833b4d6d)
(k 8 12 0x13a314d03fb6b78c5353dc3382816892ca6e482aaca6c583e15e28ce2b0fd0ae65840a818321f05e2a1fb92179164d0b1bcd71402d34ad2e3f8ab69688b3083e2f2d9f3245a2ac586e2b61937111c560c9e8b22a0acd467411f006cf250d4b4594d03e068e0c85a47268fbfce28120c97c351f2d13a068e27876126e28824ac048c87c3b18505bd9c3f404b38068e0c95cc87f4d0289a410a8ad64052f344812473b6da3)))
(br 158
(br 196
(k 7 10 0x1b89a5607b954c2ca19c3e178ccc8613307dbc15334bc648c1513e823eaa065999a054ee46b1199d3083eaafe3b836bbb3882092b9904a1ec7e504e4093705fa62b19b104a061b84aa867012326ef6612331)
(k 7 11 0x17c732e2b13eaa3e0c42f15d9cc8318b04a06c2e21eaccdf5a1c8c33e3a0c29a461dd045732185344f2f81824f68c5c35a6873928b01cb26f07726aa1fc2c7217b3ad02e39136b29a06c732a2ca6bfad9836bf85a254e0f6da033ea686d675c3708cb22e568b2de5519b5a315))
(br 163
(k 7 12 0x3b8c33e024148920d85368c1705c3e09e6a0931197711017092b0ef461d03b8c88eb8120a27c598b380a7774f353167019c81dd3e5c56221ecda0615848b96b88be0b822be0bc0fae0bda82e03afd9d1ce8a728c5d9c671f2cca302446e49317d6af9720fca4c1ce4c4892e69c198f809b95f112d006095f16a125617881d9cbd189c8074f01ded12a72d1d15)
(k 7 10 0x320b083045edb46483048ca663a2a0b85e220644abe2a0de3e448e8a8ee1f3748e2f19115123022ce019c8ce5c848b86d172fa5c419fc5cac2c0880b292fd2c8ff722e05813722e6ceb57c331b60c55091d150f)))))
(br 144
(k 7 12 0x19ccc12025c4f41d848d6048e9785f67cb0be4a15848c86f670bd7c2c412f8acf524af2c4bf1e17c94b109190ab5a478e9980a2ac589f1f61067665537b88093b0243e2f4b828ab1615b0d185b18be16606aa07424ac059b3172535c6c0d7c0eca43a0703391503f47a22cc22e5659af80fd291ac158fd80ca6fce42c598123abe1592f46163b94a93c755630f)
(br 129
(br 161
(k 6 9 0xab1698c2fd588e63054b6fc2409c4f19110451e8e47b1cb8d6468cd8c7b32c07db270b6ad7c540c51145421f228a845f99bf2b)
(br 155
(k 6 9 0x6607aae8f8a816b8a34645d1c453939691c647d240c6841887c85b7ec21a83cc61bf772fc1e6de3e4605e4611a48322a0b1f019156f8d17e1d153363)
(k 7 10 0x37a38a50fb7b1946930aa28626f06f2e2b530fec6edf5f0c47c8c0c2166a920f86215b08611d23cb86cd48f2c9902d8c26c540c6f1886397613503ac682466614c2f5f4905a325f00d8c2c0ed340f95f8aaf817854640c0442a3276065ec0cdd55140c97f7c25cb4645319b1811970aaf818155f199b8a633992309)))
(br 114
(br 194
(k 7 10 0x318c616319922d4fa498e3158e8c2c144511a5fef1447a5a920b4be40fb83dd8e8c2d3411a9a16920cd9a0f97d25348c0f9183f6204a6e1f4d55451109a1d0f4b525320336233670655abe174505a324c8de5e24cbbb3a885a28818aa28b7858b35a2c81ee6b0316654742922944765917c2e8d0ba36315)
(k 8 10 0x28d34f5142681f4d61a32307b261e828451f0b52620d868cf5352419dbc5a0a0f5bc4f2d4d1bce2c705a7a1f05cae8d842c491c5140f0b07c12b380c208fa6b083e5a46224c8be8a6305eea22ca248c7405a49146d510061201a8b1b78892ca88ce528d85d140b8883ab289233104a463d28968a815990f48d03e9a2e16922ac820613504a256054226207c4419155525455d))
(br 109
(k 8 11 0xfdf9c5242caf07b1955254503b5a0b05c3a921c48d1d25016823e420c83b5b327a18a626d0150c484f562826d1d2b00ea0909e81d410c5b5247d444918c3e4628c22336218e3c2b318a8e4392c58c142ca691ea3134453d4a336d63a611888287b8e83d92cf8320919d8aa82a0c964050b1ea480b19cfb1866a25a06c2d050acc8448e85c549a17c44148c0657c543d9e9ca285f0ae3f4c25164b414594d49312f)
(k 6 8 0x2b1c4031d25415887121094067a02c9555141e8180aa0a895cc8412506121412b02cb2516d49))))))))
(br 184
(br 161
(br 117
(br 196
(k 7 13 0x33824024ed05763101023a517294647f930fe9a39b714a2e4ca94640bef89932b110a634ace0e11c4cce090580a78fe0e91c040b8f8b780997aa949c1247079502fae19d0417318b105763105dfd35140fc4834e278b2682e5f1fc823119d7067418b268cfae1e60b1b35cd745679320e999143993131fcb2120b69)
(br 174
(k 6 8 0xb83a3ca71508e3233c982f907348ce8a3a378930722b38bc5814a78177ade45a5493310700f7a296939)
(br 97
(k 5 9 0x10835b0155a7802012bfe022e5b22c6cec7f20d0801697d)
(br 163
(k 7 11 0x308c2a127948d2348fd84f3103a260969a70091d4fbb8b002c22ec15771d0c89a2e9f0600809011702409ef67d381217156124d1dbb3b029abbb34be8b20702e4f265a89c67418b032eeb12fc787a53c98a71d07151b)
(k 8 14 0x8b268834120eac4ac20983c41fb775d83f6411349c6e841fb14a0120c036282459f9aaddd76268da78d2fa01f7174e009a584176588fda089f0e2d06588da78d2fb920ec3ec41b0986b13b4132cc30106ec53c0b29cc24e229d86c611fc61594d83ab04e3f3291a62c29038dd097f88ba71176afa2896a419d18d6a3107c56a41146ee76acec55b788238af6ac040b31b4b088a33c9a4e0b148d8df13157bea56369a133)))))
(br 96
(br 162
(k 7 10 0x13b2e0a0653e1802008bb0df450d781b03dd3a0b561219eac34ce93be813a765c14277d03330046def80f62014b22c588042415a40d14405ab50bb8a201157f2341faa747fc14fa06da115344f0fb01405093eb684ff538020a1200bece8157f32ae3c49d511b75)
(br 132
(k 6 9 0x12e7d11c2401cb816fa090730c070902409774ff2d80300a382a780e00c0a128f2a14fa23a3eaa40609076916afa11ce282121c4531e251751b)
(k 8 12 0x4681499056cc0e59808b8b222805ffac0713d3a0217e0ff2f949bfa2a68da75274593881eac246c04808e2388383304ce8bfeda02674db1f6022e0c31a149fc153c3fc9b7814b8c98123a020a9c41fac36a740402bfa7a6828a09fc246bbfb68db386d3aa7830a78a71d9db5277441c6d1d4da9e20c123a4b967060343fd66122f3a02044eb865d8a7b515a2e5fd705031340a128a049aeb5751b47)))
(br 110
(k 8 13 0x1a3918c72b612828456700a8a8e039c8180568e180a4a0720f3a1cde8c68a06c20062e4a01405031d0145d9c1149c4a1fa1a494ccdac601ef4318a415a4e5f4030141fe30a2c3fd051d3bdca2281cff4b3528048a079f3176711612118a41ff0b8381969165b3691629c44160a068e0db638582818c38b03fb8d09c3e54a0105030fd00db58c131b42cc9458c70c6d6701424291882f35bcf04f0ac230844712f8010fd630b0503394f)
(br 159
(k 8 13 0x19c8f86045634d1c89e8e1053d9f0c2d2151cc908a159c262c071d4b475478319c691c8fd84d6ba798416b0ba89526b5d3c6922b0888ea11a71713c893085fe0b8fb85eacdd737ba787e82d4f7519c5a220a1c8754f2d5b11402a7a38b403d47e4329e730a0601f6fe63f3216ac2455d9a75d4112142ff3a8463c63dc8b02917aefe6531be190b0881f240c428bfc82061c8c73a3187d80305d98c80bb35f75a11b)
(br 89
(br 162
(k 6 11 0x30e1807ec3f53f0e2c50ba8d89dd1184ccea4a50b6829f0c15a206291162c4534a54942cc58de381ba71140202dbac80226a2d1624954589ea11b0715)
(k 7 12 0x1841fbc6a941f2019b04c2a77ab134c44506ed41b0ff68825010d813b6006b427364b30c12036f1700c0e07ca9532364b03f64fc36f194705c1c45d14140bc58146c02928c34f8b13d4236ee05e9cf60186e8435e2c0d3c559c11d3ed4e227e881fbbd2ff8328d9b338187168c5848023441ef52a34585a49405ba846a509018a735c2f1c0715a11b39))
(br 173
(k 7 11 0x541cb40300e065a42928b82d03f407994d0312af8fa250041742b78fa850703391bc18839683627818010381968ea4a2e00a94a103f44fb0f9066640f6c593100f5b62be1280e01d3584074f0339d7024478302542363a89e321fb8754f1714a9e328e0051b1206664029e725294a0105f6c3e57c0c17468c30a75259b)
(k 8 12 0xda00c6e9c4187d814062fc8c65993064c60e374223a2c07d81c246c756d06c1ea1191c444731d394adf00ac81c0d3c591c84659171fc07ad5f1c4378186c8c1b592941c64a729402b23a83b1be813a7e18055da78488f0601c24ea049d5641cbad08d81fa1f106c4cea3aaca24941b1ffc3d44d111d44f4e528c6192f107294323f91c7f23bff87a8322200474b34731d380231d283a782d2558e941d3180a662402b38b3a55f00433a56359039b)))))))
(br 146
(br 163
(br 173
(k 7 13 0x36375d032374fb770325e277024266e0e08232362d05d191b23802912d050329e0c85d040f93b8657c16a78bb36129b460b88e7601c0cd316077bf48b89746c8e2d0504eca2e89e2be17034d930ba760da7d9a45f06575be63c00d14048183a685aa79f534ac0153cdc49b5d07f5c6c09824612b4f30042fba6838fb80207d72d9f)
(br 117
(k 6 9 0x53ed94e272d483463212195351632c7869ab285053c458a08f9981f5d1994cee0d9dc4d44a304f7735208f81984cd477418ba701)
(br 187
(k 6 8 0x32a881b0332d786203329a8cf3182832ba3386dc4ec02db91cce458ce9b58828da08a204e4dd46d05cee82023aa85fd433b1d7)
(br 194
(k 7 12 0x6f5c0323806352d0121ea2fc7812320126ebc6c14190257c1381b191c032d8b1fc2d034d1b6197b57801472cd6e0163a308e00b1da9c63c338d81b13dab191e2c01026013f9b559a69d8051b2d534015ba3858a6803ae7f2b76341)
(k 7 9 0x662386c9a0dc0e4c4c476b8171f10642ef366b7530d703930136e718f166021904d1af8f2199176a02db8f3aec61980a8b090c2d779016706c8e29ed58c23da96a9a5f20e212322680d18190f30246741a70ccb5388c93c98121d6dd7c02718f3b77)))))
(br 155
(br 162
(k 7 13 0x4904b16023b9bec401aec035dc581e27705a32ccef1e0ccde770b2cc067c0111eb8f83d8588e845b8f88cd701771bcef628200836fe0cd3594ac7f0df1eca00eb8530b588a614e3c6fa32f23ddc06d4b1498ee199dec63edcec330ee1ab78f94c8c0ed9966762d5dc6fb39b166322cd15dcb36f7b0115)
(br 171
(k 5 7 0xec1c021fcec0141670046d23ccd94ac741d8d8260e3c824dade0cd6cf26d0137)
(br 169
(k 7 12 0x1964c22d9a68b4ab35c4f42360ff8ca35610d437163d97d4de6a101e68ae3b34d1d2b1b601151d8ac4a86c54762b1904b067b9147314b60d4541449e28441ff1e5ee45dc2f0eddc2a36ce0be526762464c489a86e7cf41b0c4d4ac912451d2620c1c023a3b8d8a9b82a4f82aec418b4d4dc16ad85a6a0292bb8ee112867c6f151b1f)
(k 7 10 0x6c5dd09b83e372464c1ba691c373eba123426e2a5abb85d0a9582d076ea0c2ba5190041d1513e0e7a6e0ee2ed08ef369a9f60df46ba77050de9a378ef36362a3e461147c2b03e8bd726004dcce2e958e82b1147d743b2ecca3e2ed1402652bb34d1066f3501583b3010771607a82a2a3966dd178f4652b2d49))))
(br 153
(k 7 11 0xce26966671500445191f49118008aaf82577178322ace0099c110a8d98a5a005dd9606402ee7dc5251f1311682259d425d180826552d5ae0282ee579044a2a8068cb34d04a03165e2580403cc2ebc320ec0f1050b4b0b5ae03461984c5da686a0a06a0b6e82d70b2dc5ad7019f1f03e6fba8943cc2fbad284a5b9bdd46450ef87d4a66279f4359b2686ada25011563)
(br 162
(br 149
(k 7 10 0x363686c1426c6ecd340c806ce2c0146d1766b713e37ae3e07c2c4f8f899164d0f836ee026b80e01b55bd8a08022cce352dbafac4489b4143bdaa680d186f89ac6d4db0644cdb5f58ebc99c60f103c45efea5881f9db195dc06d4771dc0461b1b78f3b)
(k 7 10 0x24b1331b4042ac04cc0c6b80dd8332b18a5a5e158321680978323339c8a1af180a79c58660c9669a5786414be4c00bb801332b06402509f4cc7e7c37adc3cdba0bd40fb65e1d6cc37b7190351f6f3327c47198bed49f0e8becc1797c966bfa2fdb7011513))
(k 7 10 0xfaa809473d02b660103212d99df144b06424ed54712e84881c989107e818a8c91615ad11cd71b0f7ae00da8df2ba9b3e7a6e24c7c936703124c0e83d7165607c140fb7a83eb7163630836539dc5806128eddc9f3d27c7c151c619e99cbe30e44b3190677cb3012b0bb2624888bad79f1f4d13)))))
(br 126
(br 159
(k 7 9 0x7f05026ec090034bc300c25358c006ac0cca0bc472a65090114c97d38992f118280113c64bc1f0c91e29a96827a58968201802c66aca02f1182969a80f75e97a1e211af4be4140cc53b0939)
(br 96
(k 7 10 0x345c7feb08afe9a01dd61a13d66061ffac9a128a6e194350480cc8394bf594a45e027441c34e42c5940e1a034640daf451d67201a6837096d013ac650bc533a32f59c84ff62f293934588487205656d4b63)
(br 89
(k 6 9 0x1dd3514659963e8a2e04c1a3f9a0088c3294993a2050d39033772315466016dc7c2c2f095dc044d1149c45251300aca8b0f32a8b149c9b4294d4b63)
(br 75
(k 7 10 0xfe68073d01dd61a0eeaa019ea6a29b8039e83e0c9780cc84609994bcd1070d2d0044600cca7b3217e802461e80a29652f0a5a20e1a72196bc4a197342516899a81394b2a583b99cc835230d4044c5432e680723156da01a680cc89a4536c344d0113196c41c9488f36d148284f16008fbca294d4b2f63)
(k 7 9 0x2330d032330d0b4356301132bc45330e40664039b8e4bf03968091349f070337451fc0e0120e066e1382465019a9ccc89f3707f9f374d0dc722d0d02e2281d34dc0103968020739991f73d)))))
(br 111
(br 163
(k 7 12 0x184403230e45a1a05c721a0798648c243b750328a0d7740d88df8361585535148ccc35178cf2e1a958674bbb82d26af99cbc670bd7c54099a8f8bb092b1135c178985ebe0cbbd583bb184e7edba1787c56326a0ac64be5314ddc241c0400d3c48bd899382d133504891130090337024e66cf23d8a4a5230132a32158e4067c1c09b13d)
(br 153
(k 6 10 0x63302a1f9d01630069d01026023e5a6a08cbe6315016c676ea00416c61799cb35289a02c67614a322967974b08cc60708a063e00d9f14658044c3f5039725)
(br 169
(k 7 11 0x320ccb839072f0ea0e4636d665e5305fc671070104a0a1598c373e1582e4a0b8d8eac7160ad3f4c23b08c2cd127cff41d3435c7c949767134ac451400f580e450541202ce12e7fa3a22f592245114046a2e4a0099401b52b16a13896cc25d1076300b29010ec520e720a4052595329663c85e239b1f352d0d)
(k 7 12 0xf42f8a8be761984f9f073d034507a8a2f8f41c5f3b8cc12021a27c9f073d3380dc59341d7c0ecbf4a43a0a4e45a5e17d9c3b149c83868010b1dcbf622957c390123402674da9a02161486e666d530da9b627601d7c74c89b54d62278e48b6d0197634b))))
(br 96
(br 176
(br 162
(k 7 12 0x11aea325287ebc75269b43602048b35f2bc12ef8a334fdc1e2104055e09779100f1b35f037aeeeeaae0253c1f6539c75027153dbdc62a7923cf3a5793d9c62a9c0aca4e2d916d747bc688f70f70a6131e60ada16a9feca0143dc25345aa6a2c17c79807897d187b828da581b91195bc2b36808360d8deca0afe23d940f749a3c6d341de4c051402b2893051baf51)
(k 8 11 0x3f9581a039c4079357670a45722bfa681f07d444c7103a282f0380b26048e28322ce0280e5d4d01ee83ae3e2cc3c40ebeae360025e00839444c29d94bc8d5396a520e1a0d8be1e20267791b501e323665e04c4104bbc8b8ab9c830c88643fc0cef97e81c2281c643bf3b8c043400869348a1dc0e3e2edee444d445f0c8be09c5176325f2eba87a288ee09011dc3fb8bfeaeec66cc0f15d915747))
(br 171
(k 8 11 0x1049a1bbd85f1bdb81c2664072d2072f04e3bbd825a63caf184cb1f6ec6960499c0129b463ba34e4bc5f7538974602cb8a577469cc988e091b52c671ec6020a4e4c615af6093936d1ca56db1838671d024e41304a388e0919b180868360086ca71946cac1d43d46c6d01471d0240e951e4ea367220cfe366f0c5060e04866f204a0db404dc1f90054c3adb8dae30263c05dcc53a91edade01bc62d83f2b34f38f01336351)
(k 8 11 0x5422a249009b3011e8455c014e44b1bc78081c978971e02da0ee4b1bc78099b18a229c759c01470c6ca0e8ee3b87fb18099807516d007671714ece3a148123a25839c812008980e968e0055ca54b63910d08e65038481d039c81319473500e6e1707b774f3c8c8f6239a898174887f8ef6e127a0151b468edb80f51d04c641d4455848071b0cc6a091d0066a09176705ad39a8e81ce47b026ac0903b3af26a8e014e45e03fc3c409778f630199)))
(br 176
(br 159
(k 7 10 0xda8b38513932c6d89a893e053d479131817dc3fddf7406dddd40dbba0e599a07a88c4c3cee905dd4466852ee36963e294f40face3c038d87a836038bd376d2d7c03eb84500b1eb23be3a80a1b351f0ff16c1f770eb4adf1b5d06c1c83fa0a36ea28d7cf2bb35b319)
(br 155
(k 7 10 0x289707390f626014f42b13471cc881b9f028ee2e838681b26bf8568e2f11c9a1b2f4e41c4c52b7a84c076f07f0d97ca6814413977231f0105fe47f347cc20c6976752956e823eee2c5052e2ecbb77c56b94a823ede530de918f3363)
(k 7 11 0x7390d162328fe28c3b1411840b2ec60ac65be2688c1b070151c7c03f591c721a2615ec71a2444c13119c82301fbba6f2f12d4aef1ac6820158c63119ccb817a580edf5b8c8deb962601fac07390d0529619a96bc0303fc05b74119631fcd)))
(k 7 10 0x66571d466c600f5b327a00e5eb71963d8d2c630747230b197c8ce25b2c471ced89896a563070d0662f9017c797c99b1b286561b70cac6579bb783d3683682dea0ac746e260bd8caf936f0751)))))))
(br 178
(br 156
(br 158
(br 94
(k 7 10 0x119040f03332122ec65443b0b8aba7195064e32265604874849ebd8f2033ac5d9ebd848c8019edd919b8320f258562604abb383d09bd86513410994179328c83ce40f5ecc30a1222e7a2b1325)
(k 8 12 0x49e9b8820939030ac3ea185049672f20c2822604d85d4940a8fe27a062584c7957670171e5fc40cf41183c0d5c1af0c0c1379274c2ca82720f61430a08f44c94143905c6e390dfa47dc091ad2c02c25ace414ec289de320fe53dd462e0d69efdea31d2b14e760b874f43d0c206ba1ea5b59bc18ce17d9069f6b1319c6e2159282834f76f01e51850f41e962899d5e74850f52c129c819832b1308d5e0f57a900afa3b551b))
(br 193
(k 7 11 0x51051049e9bdd8190347809419587c28019e8c801a0824f4e493059dc2315670091af4a4cf4dc1911812933d01749d5c18786e6659ac42cac4c049e8cea200e4d06090f570dcee03d9d5c0a40c126e7a1f4b)
(br 186
(br 161
(k 6 11 0x13310c46183170c43ac57bd5109f7c18e9583113429c8363b13c362bde98b387a6b2ecac03572d)
(k 7 11 0xf8580e864ac3ea3321065ea509ee4cac83054bd4153b907b726b24b3a40e95c982b9363ac92f2c05a321d512b3318566550a57e832d0b13144132504c57a32a8a1511df262f50bee3ea1ffe9131d2b27c14cfa5814c998899c87b312ec643ca594376a22c8855d98de896bb299f36c5ea6d8664c1d2a8f61f70c98f4899b9d609ac9d28513cc409bd816a54f9f292d3d))
(br 207
(k 7 12 0x130b42d130b057062515c2b132d51024bba320c4ac20a45c136b1cd481325310fd49e0905ea29170625ea32265a7a05a261602d5c12aa829032d133d062563d96a8b280458e9331168c8995e130b02d191351107522d09e126228825311689bf8851850129eae094c45a26df27a104570a1c9541fd311689806a1570f1b)
(k 8 13 0x1860d44ac4b3908c358184a7b313d2d01483610ecc23a065444c958266e7a098582604cdcf5641f032266e46d6119c829a892cf423570ac161b9e86e4615846d632265a6a1d9ac0f08c7a0f1d9d17a0a1dc1d483ea3b310a223078e876aa032623ea3b03d19e917dc1f7a7b8995d2595e8c5e829ae05310ecfaab8e04c63367d01909046d66b520783e46629f9203c19139b03df408daf254eeb4f2d1b)))))
(br 161
(br 179
(k 8 12 0x418073b098f0051d8f12e120b228573b828e8881594a786214829dc9b39260af260a163f84e9d9788a4c20b1ec6489b40482e74b43d250ed9c1299e8c5a1281656c32636894576720c62571615d9c53848c216571e15c2a82bbb3809313f95888b83142c990a8a00d2c12394c64c30828ce628a2e31876ce098f01d120520b3a01989d806c36e0aa7f20a2a8b40361bf0b39)
(br 158
(k 7 11 0x3b0127601cba58ee07131861402c980e6f390b15ca36388525619306285d10ce0a8306cc50b4f160c22605ab8280357099880f0a722e04d0a563f8c40d98a142f1604d0b2e57056704881ab9fc8c45715a5e14e44463064110c69d9e1409006a16f6701e6a56f635715)
(br 102
(k 7 11 0x164b98b17e6f050b930766285026776e15efc2ce40f91be4a17763a0831bb429580e0382e855cbb1bcb1c74b1d55cee3c2b00662753f87c8762b134292604838120b915711031133b106063582e8393130ed5d0b22165ac03930ed5d0ade02e4f393a72e452777e18c9c06288798c6ae5e8b26283130715)
(br 186
(k 7 11 0x314182b7e3392e729605a0d5c30c78e614089da2c528a861171cc7df81c81b5b443916c5e492e1692d26530a04e5629c24b62c13259c9881523c5cac152d834f05b5da14ae3c09958a8b75f8992cb78539bd)
(k 7 11 0x2580a47b0b18770ef1c142ace024c43fed704d84ac03258c3260288854b41dc2e0a61a4cc44c368465d2c01b0c29c81647b38130b39011570a8182a322b81993132b32436a595c140302ca5fd8c13428ee962950a2a8f2952622aece0ee179305898ee9600c131e294c45d5c1185394f6f)))))
(br 146
(br 163
(k 7 9 0x672f9242f19da4670117a32dc328297822ba828bc98011f1587d2b0db48012d03746009682856c22f3e029a4014114a411b13e361b806ce0ad65e004c4ca008029e2a3692b1102b4f931194d276458d8663486cbdfec194bcd2760b8dcc43307fcbc69091b6f98f)
(k 7 11 0x338155500b3e153d370aa310a78b312b111301530b28655b0d8981398d0aceec2d86d94261184c0149bb1d2b0de0d988b44d9c0a9191a45dda48f801235883b1580a485e1103a0e6f15133751))
(br 126
(br 158
(k 6 9 0xa9308b899287a00dac033b110a9b9160bef3ea377050a34b2b82858ae2ac6185920604d062c0b0fb80199425acbcec13166262e2b85e9f131115426570b0539)
(k 7 11 0x6515176923e5a02d151335370293d0700e2e1a824e40664014d42cbe00a6a120587612ca72ae0a62aca728309db2f58479ab7949e807570b0a4ca184ec32f582db96e24c153e1602c7b788f324c33e520e961462d8f35382b943f9d81630c782a2fac051fceee41dc145c28d2e74c31e0ef3a96570b290163))
(br 111
(k 8 12 0xce7d262613e691307589e82c0594828ddc04de0a1c8a6b18f693b1cabee4797a8728feb016de2d01cd2c2527a038c202ce80cba587a013f83d170f40107589c80163004e42c55338027222960b8050b9302e7c0be581c6f2a859c855671ac138d632d2767245958889a2817888c84511231843a2d5890a691ec35299f073d02451ce984032d3527cb73947838ee2b110199)
(br 96
(br 176
(k 7 11 0x3480a26720fa881863c222e563c8254600aab381304d98260955395701ae8edc8a3087701a31ddbcfe52c13f346ee024507efd5c14617f0de728f185163aedc290f105a328ca38f576963)
(k 7 11 0x995c090ce638fb30131e17888e9063180cce6a13c0b3a1347320123a04d1cc82a34c7b19e85cd1802611a6ccdf1ec6963781b991fd8e3c22a203b321234b182de8c618f69634b1260ef3a971ec60206f8f0dc467404ca0962f8f08ce8a78f0bc44c46d44395b8370c84944543f8c8094b3f9b8e51313a552f09391145b1))
(k 7 11 0x8a8f0f4634b01cdea33a0cb0c9ece44cce8a0c88a1b671bcdd44c41312d8c229ba8b08725ec580563037ae3182a88670512ecd5e7437a8872261cabd48562b9c820a5c9cd6965763610b)))))))
(br 175
(br 111
(br 149
(k 6 9 0x670b81a216b0846c10949c81a0581d140bb38dc07390fd9706b1b8a7c5359c88a2835a29b8d61ad952a52722d0d2f0070e909c81321373d)
(br 161
(k 7 12 0xb8d216229a444690d0ce26bb06827636902c2b5a402c61aee761080e00b1da8c6069a4fe4130c92ac76a2106cb5ac0c9722e5f7f2c81c0d2fc91ad0163d715003172504e06ce11402060982da4e40d31da58e5c031289c31938036391015631c8186c4bca5fa04aa41fb036f3d1560217edd816636b84eabb5692b)
(br 169
(k 7 11 0xdf1c372f158c30fe583ec50f29f1f1bc8bd9e80d0358e54b1558be068a11447563612228d65b1d93594ab03366b10fe28dba83d0340a0f4fd40e46546300c6b05211b196931982c35a45687c64971587eadd1fcb244911f3303f3e7a8a4a0345c2a1599c3e2d0b02c0b0d0dc5631eb8165a2b5a0486715a4835140d331d38d9a33956561f451101)
(k 7 11 0x368251404010d6228afe048084ec141903090f4fe0325451dc661df4424043427c046b7f25016058da022ac6eb9a348457f5d872a50c82f19450d091b40d3b0bed65e15750eeda3cd582a2b3142f7ab0aed5dc24045d836125fa0c64f760dc0c36133e793d99))))
(br 96
(br 161
(k 8 13 0x18da241908ce28c5445dfa8c5d8c04c882a3a08e1a2e68c56cc5c518a82ee30d639d010c60551c01633f9051880b2591f0c150e48426fc1d31831d584c886815671598dfe54ad0914731df8584731abab437a382f100b7b1df8a83a039c8030fbdf82a0a8e228a24c13598e9598603391175a5185b1b48be2271d664757f318d6a058ea2b66219d1d401c575d662109166b515108627f112bab1b)
(br 179
(k 7 10 0x8f0eed759b18a95606848dc2d4542eeeb363890c79a0e4c28b11e56fc2397e83f722f11130132a6145833aebd8136633bbd1815aebd81e22fb319ddc455c2c5fc8924ad0c8ee3a048b82e048eab8681a264db5609a36353)
(br 149
(k 6 9 0x96757248373d0dc732a14b291ead20c1c6c8423a982f396505e72d21a01c178e04233660ce581362084dc8e109cbdd6809932685e72471145)
(k 8 11 0xd0ad144c33d881a228366415d889d5998132107f0d994655c2c10bd94c3118ec594340dd7439174dc85ec6617617f8687a9be5956770226f9668932375d2645d056ecdc85ec132b83a1a63872225f62328a120093931d8b28420ab1ac8575898d9457588d85842108f722059c87cbe1ea0ef221f472c58d0515d41598d04ea04a9421757700c6f965300684cc8d24503899c82699630210995043760d45377b3d))))
(br 126
(k 8 13 0x1e06127204c964211ab809390f02c078184b186305848037b3d0da0f5ec0c852c2b9562a061f232a0795c961e9061e4b1061e63099501e2b7a0e2ac0c07ce864247900cda127202b2a04ce819e4dac6048121a6e07f340b8a8792808f202a1ec60272c3d1ac25ecdc628f6d61272060dc243fb9ec25ac82da05422fe178683ac70823e22264a8a1680f78a1a628f484ae52722d4b02b9685ad6f6066d092085e16c06d641132565)
(br 146
(br 71
(k 7 10 0x212398c0fb028423481602ce348058d05dc0509a8a1a62d8f148b2398d04bc00e682521094444c09908220b454b1f08b760104a8a3180e68022601c4cd23180878a83290968072105514dc329a64c1315633d)
(k 7 11 0x2e361e4263044170598d05dc2298e2c116b116ce4716316c6825e1152c137504c9422c2c1311453181b1321411f0920ba302e2d1e2597e1d13213d00433a298f346731878c60c898d21f8e098be170f11032011320c1300a0878e8a8215883d9cc63289405a3821256705d8d05dc22a59d402f144c940944ddc1089e5ac5047c1b98c0c31c844c910f253d61))
(br 156
(br 71
(k 8 12 0x2b3c86e120ae0c168c85c8f0ac8c74240742434094248f831d3d02406250f06e0697232a15cf4852b8787a96118039f1882e1d833d02f7e850f0f43e972a0561e3d9101e3da30a71e4c3d258f82b0f20c4a7a3b7a0e046261e60482c1f2b918c8075f825dd1d130e664f41f4b6509a313582bd1844c90e4c50b8e0fa32611c0d060992c8811e3e587a112171d755a0060a834715190d6ee3d2b89a832b1d1e47a7500cf296044eee74f8c90a11cb251f45)
(k 6 9 0x304c9463948f37ade0ea3e464b18e260dc0c13259f3d00c85250f0703c82830ce82f2105dc133d1dd62638772c7c95143a9c8ac588f8f43d772565))
(k 7 11 0xce348d3a24a19c34a77449505dc318182e0bba91e1705c8929e82941e1839318fd814635b0e61407dca9a45c0d5c0292839bd2281cb9562502d0ade4284c1c63058080d13318528b0b692b))))))
(br 169
(br 202
(br 156
(br 158
(k 8 12 0x1c8ac921582f1cb25170f4562b8af2e1402928ec6f8b9e8620f72b331be7a2b904d6419da38251871d04313b132f60fc8652282253d390f21e5871d0403576730c61cae58662ba0c641f32509ed44ac1c418392406a0c620ef60da0c83eb19c56f61ea20d446519c0c9c837b0acce6a3202a141b3141918c20c3a272471859de43daf88ad950663af40887b8c66c07ba7a867c6d04bd4181435d098af6620b66205c51977e0cb2ddc9f05410c49f056b61251f)
(br 186
(k 7 13 0x3412d3c365f7311ae0c6b0deb03dc41d3f597a816e8c28169e92dae0c61168efa735ca8687a906419e8c21a1860c6b1d86a7952368e12c1212ca84aca077d34e27ab58d8d4c44f711c56c22d4ac1ac89a314c44f3359ff8e91b0ff9d29a358ae0d3dfbc749887ff1c0c9b99c563995067939f1127a38e6b61bd)
(br 109
(k 6 9 0x7ba0866463147c2c8d61a19b748c7d84943d07c661a19919c8271aa0cf4189aa0d4458a84fec1ee6656055447a0d0340d0f56b2b5641ea9a342a1f07dbc57288339b1fdd232d)
(br 102
(k 6 10 0x144c70f03fa19a12fd6e0f53757e5ea7a18a0d7a1e18a0d645451142ae0c958796e4a87a9ec28668d0a87c629ac15f401ef87a6e0d7745ea3e9e4189ef7e07c7f415196fa123)
(k 8 12 0x5790ae0c2171c3c1f3d0543e320610f73591c0c140931056c3076e9e0a8173d0a84a661a0542b33b907a81215c191b7830929882bbd850ae0ede540f60afa4c84b580d3b01a76f208d860d1c1dbcb381f7d01a2361832b00b525e97e460feac988332b03435df918f83e35b15bcc327ac24a2143d41f230dc15510f8c815330bd42a853d3145607ab586c8815510bd41ea15429e83e150d27c4054f30a822c56b23bf2d35)))))
(br 146
(k 8 12 0x13e0700f16c6348016b06ac2563f8147c8c44004b45f00c59785e8d1e89a0cc58deb722b08fc9802f7800b582968331600915847c458532f561913d9f004451143fc26988ca1a9149415ac7c012f114904a5e128c875470120c31671fd066901ec402561e00b363b473380a094d4c5066e20c1cca56314235203f362205311b5106c45a553d4bc1b02655fc00c596ea995056315)
(br 126
(k 7 11 0x5ec62301185e033e0ac6014949a03dd4e26b5829ca28b8451f05a5f3e92134bc2f2300a728a221dc0e5ea2f07a86a3281ea178c9a9697a720644a6a6ea200cb44a1e5e8832d0f51164a2db905b2a3932864bc043912934b7378639b012d2315)
(br 111
(br 164
(k 7 11 0x4a19c4a66d2094cd145eb462c3715896541c338965c673b0edac352b010251f1102b8b1dd3af4d612e883d48355336c0412a284a4e1285625d1351f0941587894bd45f11aecc2b04497476c1c271c99c073709c6a5615a5c94cd8495329a209403374e29d9406056b352d)
(k 7 12 0x10ac23b0383b4505589ced14e41c15a283e15a47f11431b484b0a9e71603cf842b090a1e4fb03a29c8b85e17c5802cb0f43e4c22b0cfa4836c3d45e0292185ad2e2f2325c97179c92ece32958250500ad6ea3e8a22088f45e838359911010765e839382bdf58804ccb5090f15))
(br 161
(br 96
(k 6 8 0xa834244e01d140506849c80ada8282b060d4700c31096718c11492dc220e025a4fe831501c996901356b5010d2b)
(br 76
(k 6 10 0x941c81895ac0fd99f4506338186903e3845d17725411060eae19c738611414940d2f417453903970d24a5e9a62c490042d070d832b)
(k 7 11 0x150885619a2a7c84a13f4546c7f415b48692e09cc4ac6b4b862563f60ac36636ab705717a20e0d95658a646416c586dbdc4e1225d1c0c49e5ce70c4731c0e0d910965a3220cb41537c1ce40a8c8340e8e3f62365c39069e8542d0727030553201003e8a0c5e1813914165c0d9c0ae3811532c4546445a0c0434114c415bd8b05a2a0d83072b4f)))
(k 7 11 0xca18838aa880e03b4924578661445141597c83325691b63e33450bc4b60c894dc1c344c8a8b72f5100827048a299350cc04ac270489900da9ab384e09390326a01470d0b55b8d99454328a8699363012dc2f94908a28370719da402464e4048ca38ad1423ed88e2a33010db13b))))))
(br 196
(br 112
(br 81
(k 6 11 0x7c59118180e0291206460b190056cc64848cb2120f842460b07d65d40847dad2e960bcd4019abe9641a8fe68357d0d01116127d0fcd565608c8e0797030f)
(k 7 11 0x560388c841f594481e4b0bcd77f0292be82305cd80fab3abe8d80e23172629798a46621ac956e244b7d0216b628facb28075101c34028f9185c81c6544070d00a3e46f608c145e1956c108fb818f666cd828f8ad640147d640518a62051f0655c8c4c8286b05628c91a3e1ac34dcbe242f8648c992f06b052315158320109c1f73f5004333606750bcb223051f7d35))
(br 193
(br 177
(k 3 5 0x3f960fa582a0257)
(k 8 14 0x1f451a106ab262578426b5230c0603c0d86def222843f4210319186a10fd018fa381e0580e1f220bc2d0a151441c6401a59d40c20617426180e244500c8c85047ce405e586aab3337d62122c46404192ac58a0e1a843f4038490a07454fb0f2b002b137c022e3f8164ed44f1d806fad61d9f493598b027de180d3c3c0f91908150f306c7d64c4190f89627d5822e1c5a5c28d0bca092e6a1fa4281d3ec20a5c76f35e3e8972ba78781b0b3896036b22a075137))
(br 94
(br 211
(k 6 9 0x1c97802af3d8381a0947d168408c5cac721e096520ac644a8a0e04bde1b1f01c5c8c843582f6b35251cc48119a9b8352292846363e198041e61149423351f2b59)
(br 247
(k 7 11 0x8a5e17a988a0e0540e2ac029e2e564a86cc301a7b3868a2839c8781594825772b8ac3d8c8947d141c228b8dcdd3779c25451f23210dc11b74662f1f01a231f35251cc481b1f032560c8f9083e07987cad240799581b991f230bc4f4d05e9e0fcd8d8662f0ff1559)
(k 8 11 0x214852dc84a4bf4069483e0f457f056e4972241f2129064e90798845c12908fa28384206a451f216b17c22908fa6825454488a422e4600ed6ee06c646e5f151960a8c93866010ca788421e6561ac9aca084d48a4a1b1f590048a07c4f1945a1172450045cac61839c942950d99661c68053d9c3c149be128fa28386e038b85092a28f91908034463e4a6b120097c0c909b8071780eee820cd3c4070f32b01e014f156722c109a91494231b1f590fd)))
(br 85
(br 211
(k 6 9 0x1446a6e4a9a40345391ac3a81424f2768e1127dd71f254d22a0f9a46ad64a02419009add9fc5907b49581e02d08d60947e6d6402c644612029282a02fa228192f0b3b1b)
(br 229
(k 8 15 0x2451bba019b0788d257d37c029e146440f8d1f77c594483c053e4cb00419dd1672e6c094f00c4a1e1b8043f5257d0be373b0041e56002ef360f235f49effa1a86c9e3f206e6c1e4f2ac6a257d6b4f96fb1be513901e0256009bda8726900225776583cfb2a4fc304a821b9d891cb2b0450705c8817be8def04ad24f1a872363f22284ad2350db5d085e7f2380292a2832374212c4916229288a36b21446c02a29290802068021945257d1f)
(k 7 9 0x11c722f9d88e039c816760380216d6ee2fab80f3114641c2887cb2c69df0b03cc0b0ff02ddc04ac0f17c045906c0c720b19152bc4d9a8c8f2a202c6c1b35215172c794b01652b90ec428e3f84a1b05590ff1f)))
(br 76
(k 8 14 0xfe05e5c13a6c7ea0622bf8d60a61b28f9282335370cc5935164fe165602ee445071148ce43b1581f2e8e4282c588781a960e068081a3f9648e160f8048c8511c341e540cc7d19bb209583e411ac149421015659c069d964428e6a01fb290b2b02e1a4a39690d20e3c918f28e1dd052e1f40cfe3582821cb50ac5047c941981cee825702c1e7d970467f0b00d64208149484257d1f67450fd)
(k 7 12 0x2c285d43ad09f49c11909a8f8d802c49f40532d08f928451901cbe170f34b84a329a8f9580711964d4dc3b0ec6c06814ec069d90964d4014ec2c420f4f470763600972163140c8d3c010589aa123652e403231782f3b074539))))))
(br 208
(br 112
(k 8 12 0x558160d0dee27df15034f08c3d6302c1b038a8782f4f3058166a58b286be809031722315950462a2e4c52f119886b282305cf8c602918a98a6b0befcb902e05b32f910d358922d64ad428571594dc86b0199b2ff12816f60a6a8e5f8635ab2428c40a0c8bf23eca0c86a3f7e0055b351f2cca21f196f231a227ab58186c11e88b24f564b59a90a1983e173e5207d647b23310721)
(br 193
(k 7 11 0x238582e11d843fb391c142e4c630b8ce0f8d91c2e7c8912217070f1123b411490a1e1672448a21611d44196359006724700766322af7c19b12b13d9c3c5401a08d459ac46465a08d47cac1ebd8644b293700faa2a08d5e4121141c0b5907c8c6d9c03878bd074101e663ea58bd610b293902306617447602c467ee85057900c03a11b4721)
(br 94
(k 8 11 0xd0dc73120559c0b9236e0e721e03293671b8aac8b21b85c8c32d1446ce0951452720cc8cdc1c840170f450739073123380e721e34c9ead61b5915077620f448681735ce41c3587d6b412b586c1d640b87a332b1cb286e39072904a32b58f88a2e4642bf2164423e164038ee478a423e1943403919083c5c942443c5408c65dc84ac0123307232122434dc0adc9125e04b7aa2450739b3)
(br 85
(br 211
(k 6 8 0x34108f9181f2185144348cac891df0bf556321e2a0540f914706ce4cb5f005254500a6a02928d8f85816af04eea250f327c4239cb0428e395127c42394b07)
(br 229
(k 8 11 0x11a07c88a225cb14421039b8cb7d256f31440737b52345f0be58420f0bc2c2f0791a11f41e158972c12879f40f3ea7cb7d80f471bdce4561e9bda84e1b128ae86fc403ab8420b0e442b7079101c160581c877c5904a373d2107c6f789e07b2e44c511c3606079f4940f3ab153e5bec511bda88e079c87d70c318e49c39014846ccb3a8947d6847e47d2587d9f55b7e86e2564cd87d9f2598a5fa12cd9853e49b0943c9e7d5f51149f860fd8958a4186c6f9252ffa16b)
(k 7 10 0x1e9083cb7079110a0c85ae846590b232d62a05c84b739070f90173e0782ce40581ce46e42244f40b190e4c61e2bbe1586c0d10a381614839ce5845892c88e1b1c8583a87aadcf4751287992c0d08eff2c84590a4840dac80a21470b0ff1f)))
(k 7 11 0x3e3644d223066430a0c61ed208f2d145c1be8e6a2c495157448a38e435105159f2c2c1705e7c850bc984a2910b6e1e723c872372910494841c48c69ba69488f8b909594d21a451702e47212303c2b1c91c8614358f8ac1da2a3852721602e7c37239080b293907b3)))))
(br 190
(br 112
(k 7 12 0x9307834160e1e80e2a059580f070aca4853c13c7c5642b20d6068b00e069a1382c96529e5589cab1392ca40b17816fe0525950960580a68ea4b296509c0fab084a46c06838290d210bc521659357d0b26a13894b92c9a8f81ea593d2e4544918cca191517ed6650d2f89)
(br 193
(k 7 10 0xbd242b23858894917c56169a01e56172601df512599f01d12238bc51290b3922423dca4c3c19033c61b87987f8370f39331ac8be03d464432162a01cee156702aa23ba59b99658a84ccb10f2b21)
(br 94
(k 6 10 0x56034170f07a10bd2283f780e294f210541a0699c3c42760a4dc069a928e62402c99262a0ac451fef0de5485642105210a28382ab3a64496724729da244259955f9)
(br 229
(k 7 11 0x1d89edfa6fb2c0b91a12245944cd996cd068a6847c893ee482b7d01a21993b07689095f57d4372887d078a80da89e7d1f4bf47d1dafde18fc89e7d073127d5fb164257d9b1f951f4760675e8428afa8fa0fb5508fc89e7d22415599b036a235a11f8b0340d0f03624b2008a11fb01a8ba15d1f0b0dc512b05fb19071f21ef)
(k 6 11 0x1d47548d081659108f8163906887bc0b02ddc0d1c9e842892c8a88359449f47f242e433be0aae405236a65805238610842ee069ef784210bb81a7a01cb23201151f9224b2211f95)))))
(br 112
(br 156
(k 7 9 0xa868250c82859aa380c8f85ac82ecf82c640d66a9f7c63a8a8f9185911e280f91150dca25600c3c16235718a4a08c178aea37a88f84f6fb2447b190d406bf6de66f9443537b509c4a7b0641ea23351f3d07)
(k 7 11 0x4a80215d580d9700f226715034f0540d611242a9f60a8462f0d0f50020f150c252654a83ee14d39a86838cbb31225f151580829cd4bc1ab5838a4347c2df4459789f1f01b9f1f510b5907a2f170bd248b0b23f3e390b0351f070036b6507c3eed762866c56b352f0d00f56b0703301b963034a2012f1589))
(br 193
(k 8 12 0xf161e2e0d91c514d0b2242e00504ea4528544910f0b3905617967c6b292073240a4fe5929a9ee0f856672397b8529ef16158fe3e9def59c8303f4be0a8ec217262883923b08f8010f85be83300b1c481f490ac23b08f85accf80128c48a21600802ce24c06a1df28c8878a8370f8fe8465e2651063ee17fb15ac0b039d8464887c2d0a074f7ef08c235bc28321f0b0a83ff9307b226d8cf483e484607a88c160f2a02c64351f0f4dc796708ce4c306e6a5679476121)
(br 94
(k 6 10 0x1a0682ace0ac342a2e0b8543265c342a0e721e0349435869b8bd070bd942f153989017ca697a4ac80a9b86b2686edc7c8ce93a7ac74de97a83d93593bc321f230721)
(br 85
(br 211
(k 8 11 0x1595c5e150ac2b9201c290b2b2b80e0b2f0041e2b160382c3901c16765e2fab8170b0163251070095816510083c55ff43902c059c979d8beae05c2c0b28838160257de058542105e29d40382d34753902c9a059c83407213ffef165127dc902e498384a16ee0595b0b5805ef095844714c595e353a9d8cb25115d425017d017269f590dc72014bfd8a4b1201c647523184059525211f)
(br 229
(k 8 11 0x2c1a0382ce48d08c7c6ff4839080b054f80e0b3901c348d0ec1c1a8c88c4a3e427fe0dc3e4200e3642b2893ac7e20f00bee48b20a884ec4d1e4e6240913aac6a2fd8191eafd8f92beca806f4838158683854ab170f0e44b1259004017fd0b21fe1fb6b9362886685747c2e2c391284e373b1f44ad65701c794701e2117250842107373d0a20f0707e72c0d05809584905c0e1b12590e44a6badca15d2fd0b3ac751a8c8f28211e0cf24602c2e8a0725211f61)
(k 8 11 0x2105ae81a0bcb17dcc62e0782c54591081a290b1f02c1a0581ce41f0390f78b20f909961f0b034420e10a245724df008074f501c2efff6a02c5c57070f9016ba02f150a2e2b8427a0e1c85cc62affa429722e06a7c1c21078a8fc8323d084f39610a5842590587f8fca8211442d74851d42f2c0080216ee0851cc67a2e3b95c17acf9e8380f5058fa218fd9b0947d4f2058852c212c89f470b0ff1f61)))
(br 76
(br 229
(k 7 12 0x859f1240f1086f18418f908430a03eb3262149b70634589108668d09456021e2e03c5c149589412c7eca5f4631cc4868175f91ff90838a2158082b01ef0fa72288046a562e92b58a21478c9745cb2ddc61703ddc059c3fa949fc29070d51c3bcfac86712f587d4d60ed3f5ae4e4a9a425451fba1095f42320d1c5f925211f0b)
(k 7 10 0xe2f8582e0b00e1a490e42f6e5c1cbe83c078045c470b3b0022e06a4c1c392385b5bb82e2385ab82e03908b29205c3ca216560688a1389435f4490720e170d892c84fd097e4924a2f40b428e094eb4272162588e6a75214eac525211f))
(k 7 12 0x3593ca5a20541a396ff02dac0b108fd082f0b1085e1a0083c54ec591085f0fb285a681700e2f3b0b3906807059d9096e01c5e76160d108922105a6a7bf780186d3c84b210855f51392248457d4483c5c01078a872470b8b))))))))))
(br 163
(br 202
(br 161
(k 8 11 0x20c390305d1e364186c393391c0c5407118016d0d0840b41c0c34f420c3d404d203868ab58120186d1c8500b3a085f453f83641a3dd88317248ce41a38a808363969024349cb2a1272024059c01470d3b00c0353c0cb40900e1a5ec2819c8120081a38621140e14048cc040e1acf2e01c0384dfdd831418fe9840e0220c84078b20d86144285425a404a987d1d84b485d9f73eb4535109d9c8b3e8ec241c671f49d3b09010d2b)
(br 146
(k 7 11 0x16232331ec78be7717d3e3eea2fac41fe4f33b892231f00e427aba162cb1e450195f65492f03220812771ec6498049dc7b1af82f09056123292d20776318e7c143bd18fec641a2a68b8563b918886a33194be3c29b7506471f032becd2f4901)
(br 156
(k 7 11 0x1069e6755d150ee820c95c2819d5c64ba0d482323f0a8a0ae0e5d0773520d04647e14090cd16c4026440eba33150a209070259411cec571eaf0ee762b2b8c9aa986818e981a6f9958f0b41c6d8381a5ea0c1adf31fde01bdd02646f63c2f50f6d68a158f6737a0f3e0ae3c0addd741c7b85511dc3e5347806752093e31299f424a13d9f4a6f23c82d7b097707193d)
(br 126
(k 6 9 0xe651500f5910b5945d07153d0b4724613e7a2e8a055ac154d00ada3fa6b1806bd08c1462720fcc12189ae28152f6b2d01)
(k 8 11 0x32978f417c788e09490109d092b09c65019a80a12724a91e19350f26aab3d824051c008b812239a82b3868be415781a662698cf408a28331a4370719cf3388a19a3d3f4ab0ddfd6cc07d11a5742434eec45f016818c9a8d6ea23ccc530ac1c642434650223212750342f06889991812329a885b7b12142d0d073d0ca27819a8321586848670cd58ea65334be066a1dc56320d09111568a334be066a5bb456abd0907017d)))))
(br 220
(br 161
(k 7 11 0x453f80ec24ac5c0aa2afdd95a151dd261ec881f2775f13fc0196a78c83868760c8be15092b0120e038a9cb481503092228f08e762a228380715936705409114132246862ef260e721722a228f5688a09075f047b91502459af818613167451701)
(br 146
(k 7 9 0x8ae8f8095d0131e33620f9a45ea6025a45ebe1145e5d17478208fd8098fb563693d0ee220199c5f3ba68b8771f0ce2ba5172307d0647491241b482fe9a14cbc7a69bb828b85f3b9a91cb32f8f6301)
(br 156
(k 6 8 0x15228a6238a80f8caee04ab8ca983868177794423ab847530d1901ea456f30a54c370fb8721bd72f59f073d)
(br 126
(k 6 9 0x1215ebc57190701907090d66e3906b19072d350d0af155f450ca3e3c9c82ac6a2358b3154d1b404cea6b1879ab034799d189a824e42f18a6a3e08ab8f61b425dc075f152d01)
(k 7 10 0x11c178b8793504c7b180804b3b580907390326a2ec1d5a028e1a2281b5e2698cf4025a58c03e799c1c8384869dd886b1c8b4340d0917c8a0f91ba832a7938246a139d4136218da4168c868d2755dcf839e80300d8cd41dce849ae22d58ee168ac642f5f352a43f9dce84889563aa695666baeb9146697dd4ca2f819a9525aadc77b39d0907017d)))))
(br 196
(br 211
(k 7 10 0x65349981907032668a0687d88770345e320e158bc2b17cf899918178cbe83e142b0ae3239890bc67024adddf497025dcab2b0f0101f2e07972070d772baf85c8b9982e46510175ddcaf8231701c7fb95f7d011a52234972022e2e5a4b9015f0f15)
(br 112
(k 6 9 0x449f6447d14c841c340bf14ae0e19be9182f4907c8d640253e5c03c2834ac3c6b8253c2f07c8d6436d7807562b85424278f95c23178a9ac481515d581503357d01)
(k 7 11 0x1f47c0f8503d7c51078a8776713c4ac893e8f80972b1052a2452100447122ff9a53a1589701670050a729e159722a361e0be014f12b066922306c047d6407f8688b621cc482a0d10a0e8a422f86b492f046363e1197c0256b20a897850552e02ce4280e2a72005041204ca8325f271c8ce09972b0f7fd31)))
(br 190
(br 112
(k 6 10 0x35ac842914c1c2f31082a084642e1a0e1e594f00e1a0341cf485068782b1701c342a02fa06ad63d6506b0f50d071722f150189)
(k 8 13 0x40d3d108b2213f9085121eace481e598b0f4021e8062442a882a1a4200ac8153b1583eaab5f0059c3c3f4212c88f5f70a4b21fe2cc98e4292c9fce98b232c4e4817072cc584f12a56673b0f1141e420a4e624b21fa62068b25e0e6c4be010dcbe06938020d17818020d39073625f18c04fe74c4906c58018f10872470b86ca9d97685004e43b0788654ac930b8428a44a881cafc48082e470f15b3))
(br 211
(k 8 14 0x5ce42b4b8ee3c1a2102e7211c79121a0354c8674851641ebe2c80d48150f523c47153b00439318ac496415212240e24a69123b39224348521ef4f700d077d2142a4215ac839318ac4e48b289054849f4780641c5e17533b0d1084200c482e1e2b3a428b20f5f0340400c482e1e2b532a3ea24150f2c91224ac82a1f5244964c62c1b97e3c5300e1abe00d7c045c650022e76ee3e839030f970a61a2300ab8a22c8091e850f2b61)
(br 229
(k 7 10 0xf484214791f2a8b5911e478ca782a1c8ae3c10848bca91e178b0f004151e806245111cf4845f1a4f402b20beee19070ae3c2b1e8012b0a8f6546715c58b87d487a010f51e07891269f170ae3d64851e9080c86838192b8f2349a0312e2b0167170f61)
(k 7 11 0xe41c0f9183e2b49591dc32039e908720e434420e0645f0ff2b1ec791a5f2dd9c540199d8516008f42b2a2e1e00a3c2a47ac8473d2107a2e8f19c543c470860c0d108572423008f29f3d6111e024f9e8c62b160e2c8840387f4d0dc7aca272403ce41cb3163384f917bb3b5892214d0290d073961315f9)))))))
(br 202
(br 159
(k 6 9 0xf46f123661e3d1523c3d2f0971f220c31e0372c605a42049db28040905c0c35049d806018490c88122d0259c4434288c872150880e010d0f0f447e90a24b19b92185)
(br 161
(k 7 12 0x2fcd20d017c0e96eefca5850350a5e336034540109d06470ddb3b02292850c6d228824c667010d21431b486e381a691500463690c6d219c5c0428f38fa5ba5070ddb9700d0084c883923818732f0a7a0121f231826feec111c9064206d2b4a2b0a0485aca90b7b4a0e1a5a8f75a6304b486361038f6632899c4f090d012b)
(k 7 10 0xac8c7a1786b7647bfb1800e463c8423d66458c3d13eb22f6300e65213e86b5845b4be86333be86cba582f0112c1f014925c8c129a22d356b4b863339a9d86e68194bc56c47f05e76021563054da0abf91221650091856254f4652b21850076b194ac8463174ee023b9b44711073b0d51)))
(br 220
(br 161
(k 7 11 0x18c571505a9dbf0b04a032d0c71e11610c71e1156ce868be17011bf2bbb25d2edc2b0630b974b18d5dbcdf259225f5701f2be630bc4a23255b6c4a46978c8868383383924470b9119cbf419fc2c5c7480b722e0b858aee93fc795a1ac6021d95a0903c42cac720a52f920484e9703910ac9d976d6369)
(br 159
(k 7 11 0x84f4511e87602c62586a3905a6ac71201c0791470ee0e5cc78bd8cec023bca8dc8c8390868ce17b1b247f178881f31b28b3172f95e3f7e19c5c3e0372578645c9d8088e630043c4ba1ed08858425abc03662390ce835892d910b)
(br 155
(k 7 12 0x2c4009b802321b4fe36b2ae8047c8c008473b1dc841c64358e45b12039d80e423e1a27ccd2f0b02c276d45a0a1dc79662d152f650042a0d85bf86d3b077721db685a58d735c48b5073b0d63)
(br 153
(k 6 10 0xf7665e16961720a6a5ca58bc4bcf8da5e160200d2e9606a163e0292128048c1f48806323e9292e18e247c473199c07033b4b03efa3b010d)
(k 7 12 0x7a08e2f170bcff1e02c603e3707059e80e17a5c4701d9cec64b91791a0ebe4b8f4019c91cce772200e42239dbd84f39238b40c4f671f0d02c0b01a0b9177017926d2f6b07c7dc90bd5d6058163ee52276d45ab3227a02c059d03585f65c8f309bc8f0b97c402c783400c782c1abf7677223d661ee688f36ac20082c1a1e6d63e76446d8025ede13404d17b9d6d3b634b)))))
(br 193
(k 7 12 0x28924164167b3e288ab195c02f6cae2e36c2ce4578f0170a57150f03c23d2e4437853d2b90892178b23481fe5e771ec6158f42a1f5a2b82a0582ba53902c56143c0b1c82305bf8a8ae4b12da458af88655125d997c7847c89e88c4b0b9f630373d4b2b8e90c9e97274ae644321e238521c70479a510040f88ac28780f855711)
(br 112
(br 196
(k 6 9 0x847d95448c0047f35244b87d2c89510d1721a0685e1712ae00e069e0bf7e0685151fcabbb05c04ac07570f)
(k 8 11 0x1658c48a14543c0103d4010b03be86b650081e243406b580d0f2b21034c60543c85211122a1ae2434289488c85977405ab89f0b6302d0a1e2e62425018786c880f15b70460f150470a420f8e12d8c019a92c34096173ec6495906a160af3e16288ab19245cb1851352f15c1c36240597c90a57390571e8b808722b97c8022e0e1a2ed132a1b177be177220e069e2a1e0d48c1947c3544962ecac3c1be4897220648e14f43d0326a1a0b5721bf))
(br 211
(br 208
(k 7 11 0x4b21b103e14212305ed6338b85e721a0430a4628834b6a463d2d8c2dc5614d21e429441e03e442d5c390658c4b1458f742bdc8960f63910e41da5b1b486ce8570b118ae119083e146318e4463690d61)
(br 214
(br 76
(k 6 11 0x71f39238682e1dbb81a0b1f634b1240fa589437341f1958c1f0d510026942958790a3188f79470d003221ad0884170f0b57)
(k 8 11 0xaf1e2b83ce43b210143424a68460b3908d0a421f886a7b8f625897030f4f12df46b89c90024b630ac2a1e4290acf5085ab88e630d8b08c6b1c8688f5723c42560b8a879882315c2ce4578f214ae421981f2e5cab868574d15c1e722595c846b1f8a0c353dc0b03c965712c1e9e4210ac896fa18dacaf13921093e156302d5c109591e0b5717cc62a1e509f4392106d4f17db2d2c630f3b0d959d))
(k 7 11 0x68bc51078a8ac318c61a06393b13e078a8841ad60795e482f63078473b0d8b215ae2b0018f632487274b1869d82a4f81e2a2118c35ac0f2bc902a25c7b1885150f054d603fcc6173311db40f913b0d959d09642490782e390d31)))
(k 7 11 0x3a41cf43d078a80adc87c2842461c85e5f291348681e46546c4920890f31f512300ed63387f85707170d01707296445701671c80a81d2af801672889e12561e222483459119091e1503464155f19d722e25c1c15b9390f0513d078a80a87dcc2842465c88c371c490842a1e0b8e436b42ba143c5949057071712e0ed61a07c370ff7b58be1f4d23115f9)))))))))))))

set_option maxHeartbeats 0 in
theorem closed2 : ClosedState (140 - 4) 279 (0xc0008100400000000000000000000000000000, 0x12412842410000000000000000000000000000000) :=
  (br 129
(br 162
(br 164
(br 202
(k 6 10 0xfc52a0bec54922e404920c8cc54bf69c29d58a7b61183e929f606e6646168085aa6554f3610021337053b568cb878ef28cb968381996cb8d41a9392e5a0cfe7335b0c9b81853c11b73)
(k 7 12 0xb0933a24b0d995f021ce66cdaf2d056152d0bc06008cf8e044c07a34921787fc0815a72942c2f0a8191a3e5aa638c0a96f297e802199f30482e6aa00fab8d1308f0ff81025565aa605c3c199f55c705b5e02e7c3513b98c9540783e3207a973ced40f2ae88a58f1787f804cf8c81c5e5aa7460094cc227456cc290a62453488a666c30260985127355ad))
(br 180
(br 112
(k 7 9 0x494b5e07305030903f3b5e461b56c0e99907721228cdd1d9d1fd78081fbf1783eaf6f0e6b6009cd94cc118bd43e4339f1123a5e32a2074040ce3874333f1301c0b1714f2c0b03e6b6530333bf0f)
(br 175
(k 5 7 0xc85832450642c2417c65141782011963ef297e82ecb0c8fa8c9bf730f)
(br 166
(k 5 7 0x144b701e93f83787d9b4062451098de02926586626010f)
(br 103
(k 5 7 0x19808fa5c03d4d641983d4e240c6f28d641d518080a830cc0f7e1f4e298de920f0b)
(k 8 12 0xf9014646e1b414034d0062e245fc58781617aba417928b325175a09e38015f0783e3346004646e8907ced99060518a9b050b20ad606358165c53964168c00566241f2a5998e3e05eb92c70503134231b564168c3dc5300d063219804dc1914c3246510da3202925f92e95830f9d1d0d55e22e844f717b94d29168300c039d4d00206d657b6c481605e489ee7f25fc580a2c93ebf0b4da3490e2665906456af01376f)))))
(br 188
(br 166
(k 4 5 0x920b96d126616f245b050f)
(k 8 12 0x20e25bc37d283c2c6f5f05ebe185a2bf217b7833294483ecc06b4510781e4f8660f8361b305b3f70f8106e578aca405bdc45f1ce4d5f0240217ba7054c0e60b2e068b0f9d03c7317cfe40f00afe8281394a08ada58415af8d23f71a45fb6a7021b9242987995c6d0105205420ac04a492d22248c161b83ec52025edf462991202a0c3dc48905f12b207e83ccae1ebe09e60ab2014bdcc07b82a0e248c2987d83682aca4866b90f12f924b828c3066e16415062f89011d))
(br 176
(br 116
(k 6 11 0x3f93482d33299be7c0fdb8ae2e0b87c3c4173f93481f2d3043eab3e168bfc37d295714be8ce70ff4527f207883da42ae6979f98a578d5ae411f1841b55c10caaa2d57bf)
(br 100
(k 6 9 0x1864e5b15a08516f0b66653ab290553337ad8de560ae1f756a6020ab7e73e29505bca5248ae5b56320f994c5ff18a62e298a7b61f3360c87cc8153ab0f)
(k 8 13 0xcf0d96882aa1af7e37b8c187f538a5d24aa057ca7163c196cfb088171065540f03cccfc556f184812d15e661929b8853a52ae3cf85e1703e32539f0af1fcd0066d0f307cfdc64c104a98fa88d388c8321717a9d582f5f05c5ea73625d24aa48d2b7d182837aa8fe74d921fca492c2158570f8fb8b81cdb0055ede5e5a064deab2614d24615515caf1f2d9f03e03ee45dfc24b78de0e16b5c0a2a83c7dc5efc3794e94298641fe3e920caacf86f552fa34d)))
(br 168
(k 7 12 0x7f0740f7183032020f8591fc97f907ca61fa999f0b23fd30ff2407804fce2c21c58453599f12e4ca79b083eb2009fd18280ea4d3f1203e3b3eb3920be24b43f8ff2611cf8e82e46c9802008fcfdfb083e4f9fd8429e08463f123054c0ff0b823bfe34f8facd1a68be07ee3261e0107c010ff1f8bd662c6917cbc5f2987c2343cfcff43f40199154515f03ec9a2d01c573)
(k 7 12 0x2f9546f2fa8851db94954040385b05459fc98783359aa81371450cc8d1989816cfe64c7d4c17355106059320e2ce6e21e0c2673e736380f550fd19186fb70c3821fb30e7a20dd12df6e078061f89b309b722f4f9ccb6fc2d0b67ce63a172c32617e85a0e30a2e267cb97371064de19465fe46114c571605b7e3ee7f4db902f2d53990b2894d6da30117))))))
(br 147
(br 161
(br 103
(k 5 9 0x7c4b671849ad4f54d002a6009825ca36ad766cc15b0301f18bab1338c4f2b09)
(br 117
(k 4 6 0x1399a113483135b0033a0111f9019d5b09)
(k 8 12 0x5ef2e0563684151d80993adcbe183b1f10313bab25c761f75e0068ed59dce8e2490a8e2490f90442a26624e0e33bb60e20a220d97002719dc11c44ba6e74b4556c244e9380a0d9b0be7127db0a6460263ec32014bdc9dc51e2349ca6920b444db1d0d9700a0d0920a0d2f71d26c1faafa349c735b6105b13b88a64622174a6e31e638246899532ff234264c9bb1abb3609864990c635749c37883b1e8b311691a019d5b1503)))
(br 164
(k 7 9 0xd543681dab9b1ba3ab606021cd54090123f20ac247ce740edc844bdc046455b68d50203a324655cf26c731aaad6c4e0607cc740fc83f4748c6e83e71e3a2a27ce6b6aa1266154240e81a0481090472f71d30a04d4cc024ae04471d0113)
(br 158
(k 6 10 0x1824048ad7803f40c12b6af330110146d1809334687e874648c0324e07820c8324215095506ee0adabe3425c463400c3fc440464049380927195f49)
(k 7 11 0x26b4ef07cb8a640904cbc53cb1921109190c10353098215b9667464074ff206321a89e291a136d05e8d2bc5612de5305612260186f9d350ac2464440524af075e0819831aa6307241f9c530438a99a8aa121fa0b47e4035311194913e06578494c0fd07c81f9a3013040fb0184aa81d35531910240b6cd4cc020cd6c561909132123))))
(br 177
(br 117
(k 7 12 0x1820108c92a24ca85021e2482c0b26c98a20b6b8929a22608242d0ea88a8d7125344451048a2094f56b9029a2b1fa3ea05a16ad4d02d07dc32c2929b46185264c992055a2cd1875263c078ea045a2bb60d44ca160a684911bfd8467ea0882f116b02a0f0732a201e2b4e3b03ef0424c4c30a4041906d0e8ca48a404d43dd69340c8da82921782096f)
(br 109
(k 6 9 0xc4494d350929a00968488d4c8282a0fc4fc8a0a362288a59494dc101fe4d4900a60a6a49325ee3a60b082e844566446493108c164ba480913025246b99152d51)
(br 77
(k 7 13 0x517d01f568d146640c5102b7e1e0ed342a8a120788a0f5f103c490a85e1f0ec55b54665740fd65c0c517d00c24510fcd4120575c156b60818d82743e2f110aa88180f14e81849694214524156087ce85e01e0823bf15454d132661182a4d45c16de704455450bdc3e646aadb5242f717e0f9091f30f1cea2091319)
(k 7 12 0x8f04030f13212c10814d16818781697b80f473f5031360400d594440a48ff05b574bfc99658938202f0c6580fb6c1bf07c818781303d360405e085fe60a48dd2f0f80e2b32a2da0081649c105445491242b32a240b1c7e150fb83c4932cc55143c0d766c0588f0460c08790201f56120083cdc60785c0a68125a3e6048127d50a68b4002de82c1496d191f1))))
(br 122
(br 197
(k 7 10 0x926a60aadb416955b4249a982da13b2e0612a65fe4e8a34916b686f559dbe89d3b091f107cc10f03b1a9207cb4049be3f26d331d230c2760b40c33ab97130420d2fd0247d4099f552729412008025ee04aa946248e954ffe7c008e812abca1848306091f502742550048bc1496f2b)
(br 117
(k 6 8 0xf1303d4c132e82640a9878583785e0aa87b0b098024187a693a034440532122e078120687a989240878081e09551d01a60e4858029a511f)
(br 181
(k 7 11 0x15d8216068fc80b8103d8207cd81876121f603705b403034242043d823f607936133a3f201f3606014ec0b4041e7ee5fe121f6004d40dc16d1d0354a2a81a5a1215502030dc1006810b0065fe408f8881039b0d0f910025fe284348149c11f)
(k 7 10 0x4802132442e045511afa4687eaaa061e0687e16024fc9f1d232a99803a340c3c1b7bf220ea2154ec03c34765c0b819f998981351017ca1e04caa660583eaaa1e0605a0e33130589f0355091f32703e060fc08552042f05b40f8587e1f011221f0b810a2160f8920d1d016d9b0ab820fe3544131f9a83a25c745a260b0743ee05a353ccfcc15503275d))))
(br 117
(br 197
(br 193
(k 5 8 0xa95c049095c8c0113182aa1f0bdc25cd4bdc099d113043f77b6d0149)
(br 94
(k 5 8 0x8d342351a50c29211a6846a2284d44dfeccf0c24613515b01e2480ce8710fc109)
(br 72
(k 7 10 0xb45323c2ae21e5287f41b0d19420a878e812512d2302a3a05b08a25a26276cc086760c3f889d8e89ea12d0d252074e21fa00e2c1b0a4873858710b4911917041defc535709ad878b5c10955)
(k 7 12 0x2ff0265ffcea50174e61185349d7b5b2742449124bdc0108c26a25a08c8b82aa04dc449135868c09d092e8326a48e80baf0484649512d0b5c109553ff9f14a2209b8826044e27ee93660111f299184e84088a878c20f94f6c4bad824fdd247423058010d0a8e81611d2924442304c92a20f712d19e0f127e3f049d0955e5))))
(br 187
(k 6 8 0x175669202234d059490130449af530fc089b40525bc2c188a82a1a0ff82ad673816e2b67e5ba94a5711845a16014951)
(br 202
(k 8 12 0x29868aa0f7b05d5980a488c24d687a68aa034b44c918340292a605fdc8fc8aef954036777c9d07dad7040d99530220a836e47e40d53010f090bf1f91511ee39601124495f118ab635e71061f7321f9324e2653cc3f5ba30fc43f5b97150a55b4916c3c4b91f061f6a199715d51024990348b435e25d245a0201c9c1383854b41500a48a11383855754411024513e938a812830d0f13)
(k 7 10 0x41b41878de2985ee9b2987849016f7b0b005d0e5d795e0209f94f61e260029223e303e5407899382280b7892a61320cfe1e169a0bfc0f110221f3bbe14c3f042d0aade5ca98b9e3058788808922d16b2a270f9909))))
(br 112
(br 197
(k 8 13 0xe2a21f5c43cc70d1b47293819f48c54368081f2319e3e1a03e4544ebc138a81d150d054151f23106271520c4e3e92a38a0062aa20545ea2920a8788f3179984442741824848c1ffcf83a0f8bc47942f0ad586b58923d9199e29f3e74a7510d14594af33eac0d008464906a8bdb680d00d585fe2484c9d445b04c0e227cecddb07e97b938781892088543c2756eac34006756c6f903f6c0dec6d81853df00cea784cb82ad3a4662a742d6ebc0fb0b76a2f7ab0957)
(k 7 10 0x14818065b230fc2c1304e26464087eda175e1ada21a2740c035b37d335e6523091b55e408539d0fb0901024090d73a061ac9df4545584ab88b0906bf2988149c0cfc4883ed3a162754d365b03810f00d204da922dab8fc2ebc0a868b67e16ebdbc36994542d8583a2a1a0ab745e0b3f0294f31f8b29b41d179262f715b495d511f))
(k 6 9 0x5d1505406640882a116f512300ca2058789542d4cd6c276509ebc440aa880439ad85ae9f8e6a502c0b3304f3a3253110323a8111b8246a8804fd7427550d)))))))
(br 109
(br 112
(br 164
(br 169
(k 7 11 0x5e071906202b9978b8153f701e7c15736300b7f0bf22a4629974bc64156326d3e17b98be38560ad2f32e714f1c64442f03835335783fb033d0462f3125173f15e252f0538fd87e79eb64a66396545112d3c181b0287b9420318b58b1a118d39381293632b67d06402574e29dadfc9f0066c19b9b18216b4b8c829a836053993c19a7091d)
(k 7 11 0x1ef15b40ce7824c6661b48d4faf0cf9700dac643587c9446b4be7b184a991a13827cf190cf1f8fc8fc682d3c254680e16666783e42f31ad4e7e2e127a15e3f9e0f8583e6292861538f9a818466b09004a500a984aaf1f63cd))
(br 179
(br 196
(k 6 9 0x354d5a504daa0af2826d53f32f2bc2d9fea88d131194a8d3f253309a259b065ab3e162651abe11816af9a054562e1f8ac57c159de64644cd42f325cae321fea8360e8bce323055f09)
(br 166
(k 5 9 0x5e0bc164c5f73490e60a160f908633f708c03a7d9c67efd3920fe474143ea6bf8265f3115)
(br 178
(k 6 8 0x418835b0fa266b3e0583f70b931644bc7b85cf8280a6aa483fa1317731c83e0ac4c122e4b8ac093d1921)
(k 8 11 0x6697c2d5c0b97c544c4f82c84be108f9180cc7dc5ee62e3999b3e16098e79a2ac607c1fb926682fbf513c576889058ab6a48cd3358c5c2991908669198c3e4635517e645411c18be6a1184a48be6aaa82f63533353e6a8c79b363e17461cc1787c9f58c5c2c8289b0f527d6534810a7053597314bdcd2489398992f11d7c839919880a39a9cc4bc2d8169e0f3c83014d405095f0d66afa1184cb18d4c8be7a1183d4a72f4951151d))))
(br 194
(br 176
(k 7 12 0x31d18446b0fcbfe8d13cf6b67d1f70b67d1f7cf4d0be3ffdb0c7460c97c445fa0997f6e6c31d184e223ea045344e17c45eec43d0983ec136ab7881e27d28c7bcf8287a7205c4c0901ee0a4abed573)
(k 7 10 0xc617cfc440d60a12be92b20457c26089991a3985422264a0fc5ca63db7c0525046c57c2408998731713af2302699132e6460c5347214b95ccfc5c1289a64544d0a98ae63f18ae6018a8ea49e81ea591fa7c2c8e8fd34cf2c41f0657d247e2f9182888661c4644daa07af6367d5f1551))
(br 169
(k 8 12 0x9754cc1f405138243d4557c108adc49218a6a33e7074314d53c5c56c546544151c4e40a2ba42e20a3d2420e14474546417a83d4740240c4b22394971532e22e7a0cce2c79f13e19e38c81e8e8667e628317210321d270fe3a41e3afc82fd218e17d8ee7aca80525e34b8c5353a47e6121f999818fc8a80189ccc5c3300bce99352642464448c0abf80e0caa87f9b0667d771c11cf9fc446a8fee843d04818490f96780abe4a51bf03d211915c7a3f17710b)
(k 7 10 0x516aa683f3300a9a164a07fc544de4829427d4d3505938a48fc2c4c9997d9a7a1257daaa2ba17ccd334d55e1280c24cc8c07f34cc810c89f33cd250941fcdaf0cc3201af8485815014eb488cc0c719917090cc0f15f0b3d57)))))
(br 175
(br 137
(k 5 8 0x228f3f0e616c657891f4a925e058987eacd52877b53f324ca56320d2463cdc501)
(br 173
(k 7 13 0x7d46282cd1985f56f5199ce02cfd574211fb0f36682f2b84c7d4ad3108e7c1fe68cc2f10bdbec4d741371122122e83b3e6616cfc4c845c94770163ea3102c9b3e821380faa0e1bd98a10c8928995842ad058608967d48d911fd770ff340303f6078267934c103253300c199fdb0c9cc5488b61fb33251339)
(k 7 13 0x5f19ac62b010c6198a5dd02d7c4bc7ecc50798cccf01b309202bb9a0682cb93682e22022b81d5b3f318ae599f8b9987f667f38662f174433f22bb1774d2415b19130925e2302f1545468c8cd7c945d11a1fb5f13887eaae5d5fc13342633ed41fb5ae696a71136308c1299ab8223db041298af88fd88a19712f5f09)))
(br 166
(br 137
(k 6 7 0x9804ba19a3c7fc0cc44c4fec2009ca5217d0a6801315880fb25095fdccc128fa8581fd010905)
(br 177
(k 7 11 0x88286d82a484b0400a4e26220b12f0511090bf048c2907d4e60a36d2424570e75f1112f01e2be2bb82162e83f14d11059828488918691103c5742ccc398e4bcd21c87216ba7a0fb122a236248108c24099905e9fb1a0a226080f17f527e9a81105094901)
(k 8 13 0x1a5d0090dcd3324433ad1745d91628425d338d0149239878866ba167a0e28d230587980fcc69fd8890ef3d99986fb19c6873c52f10892105edf6ba9e63f1913d1301aba02ebf342107881b4a06ae9e8da330515d016ba7ea62a787982e0b28999e852c6868a12f285742f34947c4d04282a20b12473a88f49c28644f45c4cac05e682533008982e1823f25e478ec682cc31302c478e8665e35d684a260f85ae8285d068175d2f8d0cc5e27127a72004a51205e6849011363)))
(br 94
(br 168
(k 6 12 0x2265e5187413c53d13e1ed6e68f80a00ab26139e288d510023e1535048bc449423cc91d51ac83597c978882a6af89a08504615f510842e26560f6224d39978122f01d5)
(br 126
(k 5 9 0x19a109e82abe0f44c17e997b5a110d17256a80840c26e27a0bcf42f130d39)
(br 98
(k 6 9 0x1ccc85111130171fb0263f63f202bfa8891806018b8ac130263f23f65d390d028888995908510992821512b6a8133d3971)
(br 91
(k 7 13 0xaee2109187a5b9183d1fb0d051d3308e9db46e34a1e8420dad0541a3a2283427c87abea260fd710228e9e908721a9efde0541a3a1e836b40aa3d4410a88eb888a085144c05c74098eb8909e8665f902722331d0def066720aafb563e74c8f0391e15868e82b1c86d691e2887e82e8f1d716102bc54c9e8368d745f1aa8b6228877b88ea2898561a158a2bed52311)
(k 8 11 0x2fac4c50d9182b530d0728a2f918722bbf714c325f51130a2be22d88334504256a226099442fcc8a81cc74e45cad15450150ae3ef4741371213d039a308978518d8f8e41caf1287a133904cac743574590343d17250e27a72d502e8a1657c5429ce474342104206513d17e6419d985e331d13715d17c5135516c42f8a80128d9802511d7105d144c179286815130f809570bd457c45d5231105)))))
(br 103
(k 8 14 0xa20f152974f44d1127a12135044c26944f47c9413aea240b2907a4e13504944ce40f109e240fd998014901624254c09c4a8312491363144513d094a151132b01b15510d2a25b80b18c6012b96e1fb2bd087891e0cc1494013989016015704c6917d8a88887a46a88a22636ce6ad23ce63a110ff1cd5a1cf4d923a11b7389781d08d99321d51846dc0524170184cad24802ae1607891e228a8da8aeaf8536317d248d5d07f7422513d5)
(br 76
(br 202
(k 7 10 0xc6ae691a43d0d35473356c58c16947f348346906938be131cb5414443d13e0e04c145d1435546c5320a256323313710062e00cf426722b0d5d08a230533e0c23d503d0309a29c8011747b1c48fa244f42e9eaf88d5f668f9281fa2fb347d82c60fea84ec11a8425b832b49)
(br 220
(k 7 12 0x1fa93cad4c41174c5490f300c9a2e07989f4d1700b41278fa82e879a0d88c958715d149c9e8ae15c2c920d1f1c80fb1280b1e698224b48321144ab9067f51253f4040b02c3c499248baeaf84901d5)
(k 8 13 0x1742d5c461c869240ff630c61a18ca43c42b8581fe1b4a18c3624ba6aa48f8725bb1cc8460b084a4b11ed287a5f890345f6a85ae8461c868be24787fb1a9e387263158c6515f6ab883e0fe68e45604a16ae2b9189a92be2491754440b02e940b5d17c271209b542b60af8bed51f491ab625f01a528902d747c3303a240705ae89e380fa9cca512c65f0580d29036245f6aaed88fe6349ad0c63913093262ec7afb55c4390d4ac059289d8239ac4d57c45d511b3)))
(br 202
(br 58
(k 8 12 0x1ff83545534ffe8d92c715cd247834d50541b9b461e8371e968405cf4842889947322a0062e4a099c8ac35743b023a3638b8c71e08d8c54162426938274d0f30180bc7e844e9a0d5820a3b02f058f4fa69ff85e730b1052f8f0143443a7de1d8630ff0a8ec353ff050bab2029da6d18056d0853725242f99a5f011502f511522d8851008a8983e09958692c4bd4435015f6aa484f500416fc019f13d41f052f2302e4a2b0d11)
(k 7 12 0x31ab9a44787fe2a5e690cc341e9cb54356c4ec9b58ac9cd8c1694116c4465e6906846690693846396a857235f05110722b2111ea24510d882a608d87a722b990033d391586ae814414957daa33c067a7214e5f1e2b8e65e20e6ce6022ac7121e98a028883fe60932a20adabe608039a144325e029cc057d8c0aaf9586b2fd549))
(k 7 11 0x1745f491749226148c65f1f399092da355244c89355247c44b689226998f9c90130b0694a24058991ebe17e8fa4f7849631247214b18be3931c7ce4d681f00e69121829a0292be165241a2fccaed186a5884d74034460ada319a80a0d3b8903423356c4be1f23195c1a3e06619bf89fab9d1a3f226538e3347c56099c82f2324ea9322b858b27f492fc5705235f11))))))))
(br 169
(br 117
(br 94
(br 196
(br 158
(k 6 10 0x1453e41d93a84bc426504a28b2722e8465c48b04aee458c974a7512703f4d706d393c425390e65e841c4155)
(k 8 12 0x5165d099e4a7ea6592461a843ca2e2b603447c607945c6042336c321e0e43342a33200223e38103a02de0065e642fe58231d5129c0423198fd0de992326544bd4d438a8827070b61727710f097a7148386897149f9829a7350193027813b01e0e008dc64990392e021a9e1272e0adc80819150f00f2eb90da7091445f14464b10f31441b1e2360085aa20f31c97c81a0125c290cf3a8bb84a01372f))
(br 178
(k 6 10 0x1f734e07b08bc98598b24d867c0f3908c1b178a892214cc9e96e1941832123262e4c3c542305a1f23f0a504f41b9a824042e8e8922d195121)
(k 8 13 0x38c848c1b97a488a078b402550d170779baf89425a1a3a5272e1e97a88c841c2f038a59214fd20e298b00451a153968a89349125347202704f5839e80e8a232101c07a7a9f240f9529cb45403878b54203f252a25c1cb69c13cc9b52a76051811297a938d506c21a3a248b22a2551676418fe2903c9b0868290d2290d68b7e703a0e628b9e837878a8520205cee1e0e2880e1e3b5220e7a4f260057c0696924742e6a288040d05c543c9255090e4550d2f3f)))
(br 104
(k 8 12 0x1f8e07ca86e492100e0137248686e0a86e425eede0340b1e94485741e01fae2138eada480103df8255b00406a397b9a8e81f28b71376104eba187144213ada48b61e459bc0812ad83ea06d8a0d38c32c71505845b315868204b6bdaa8511ecdcaf28e2ad80bc51b84f1be9f14be8b01289a80b0b868165c81e9c571c77b3ca76287c8a7c53da8ad83d1181a021f25f08c6d7b51351d0539a816b6c32630cf8545121712d)
(br 114
(k 7 10 0x5a2faa48922d0b07e2d0b029170b61930b44905a69867c02cd4b4aa0482cfc2a8b48c8a105545a17ae0322e16c2220ab2a5e03c6c24e34a85a2894d39a82f1c50d82d4d170b1503d04a0aa80b35089683d173f0245d248dca72d351d0d)
(br 89
(k 8 11 0x1c43513ad8290738cc8210a8c81e0e1d86821190441e0e2e83c921a5ee138d4359712b08e8160105e3205e5d0974458c8020b290d416c2925a8293f3011f664bd34d09ae470642c8b45c30f6f0f4a20f248de65b084f4123ea01f423fda8b798a2b62884b38492f06d883d00a4847c30f6f3f07b421ee19863b83cc0409094f6fce7c35cfee843fb0787f62f1cbc330c45c5016f0472b94e18947d4d5b155)
(k 7 12 0x352bc7aba12aa82e1e168f55e2c5325a120456d421e122374c939e83f13f326416edd0938785a81af0992d191ce992d01265b64cf29e9a82d9907b2d19b10117b5396808486da81f572c086a7e2881a40a8938a20d204de1652222bc34af0b1e83a81515d0c61d5b0f402197d49095545326c1c3f0e8a83f409f990255279303a554086a387695090a40e470b0f69)))))
(br 125
(br 137
(k 5 7 0x8a3f0585419989fc6125d020a8a220165e342b1128b6250149)
(br 162
(k 6 8 0x1ad3023f19e1d6386968059f398022a408b43624398b881e32371c3416e78fc543c150543c8a4685434671280d3b6d0149)
(br 127
(br 112
(k 6 8 0x188d83742315fc7b50829280503e714bc0500b2f7050f91500da77f3f3518a6a0507e1a73315b)
(k 8 13 0x2c82889280d5d02a4a1e4ba492e1381a28b882848e2153081a710ad3928881ad364984456692f1a5b0b74e126acec24443f40d01c2ba661056b4070a845052d86c642480c98231517115f931076da0b6920f3b090165ee1442d741e3602cbb7824bf928021fe847f2911248a17f0f933f0ed2e2525e840cb88541a144546928b8834c4c20a1284a970d09d4574044ec244a02cba481bab508049d82b689705250f1d))
(k 7 12 0xd21e95d85022047a1a950bccd2c271a0445570a8898836184c56c8f117925fcfc570f4ae2077c05996f1ef17e2ad421a2d91e3af99bc7740a93936a1253687c8b62846cb6622ac95fcfc3142751b55b0ae3d6f12c403ba2d8b61f12f72ae6c4e1f26a07c945364a0285b518307c4b64a06cb6624f42014441a628ff362a976d192d))))
(br 113
(br 93
(br 147
(k 7 12 0xfcd56358ed2e3a1da5c7aaa033359b3d3581188cdcb968288b0040fc8777432479e5a64867e48ccb66cf4210f5bcaa4d96b587b55001a733dee6cb65c0c248bcec2105e221d0d970d6a70880f99b1d2d08c84e22a0020366cfcc0cf792333d31)
(k 8 13 0x116def6a011aca79702a0b6f757ab26c6b0501f25ee1ee566cc494359384b87b97efcf45b7fda8f625c2a029e2179b3c966cda0609cdb56139b40c6b2a8d62a83e54fc1ec483d2a2288c23bf7113126c5e6029f96928b86d490546d0d0f03dbc02879f9a20cb88da558cdaaa8018c8064b3622cdee3229ccc9ed40566c0db4b58c358ecc4718e8c4712c9f8287617bb78c451009fa487e5715736359a809d3e69dac94146b312d67))
(br 173
(br 147
(k 7 11 0x9c711f101c028d4f074fee07b798fc4350576caa320649b1d030051b02ff21fb9ce4e4082a063e20382a07010340f1a9e1fb920c49c3d98a784906c684f21070b42dbf05b9e7d1d15388184f9b01c2e4e37b8947c606440ffc753cc03388fb8e646a449434cc07b031d0721204ee3ea2d3c5c6f569c47d1d1599)
(k 6 10 0x3e24f0f07c554491361f131408783e2ab22332641ccfee6c4e0626e444f33250942733d1627b5094bf38c884f933606325a064211f90305fa2645e6c343c91490cd27035547))
(br 181
(k 7 10 0x2a1e238889225c342a1e0ed1c4bb68ed9c44bdc0f0a223115f0bc920f12e0a2aca222764ece6203d1c00a4916c70f6319602a888afc0817108196a7b27828f64f5396ad627cba049c029ac540b5714e0605811f106c368dc19a20a8d988190103a1b6251052440e86b181f70f008b8a2be0543e4022f119039b2d)
(br 197
(br 61
(k 7 10 0x6e054df1c02858be37031103c6e018889208b38928e01a156b03372f71d0c71217ba483c03376f02a1e8904622be1780676118365cb31081ee22a6e62156370668815ab1b310e2590ed88dc27cb823c715ab0506c0d370113f70500e1a6e2790cb863859fdab85e66919c40f92f8e81e0e868df63723c715032d)
(k 7 11 0x340cdcfa0dcc4aa029683d9ba9cfa06d62a189550402b68de55631251c18a483d9cab17d40faca822d65ee066e760b45c230a8aa160a08cb4855c6b4b811411040e1d998762a5ee3a0a8150f02a0a22ce08af85f53b0365c2a6e620dc7c5ce22af956251bbbaa8e201b582103972d27))
(br 77
(br 213
(k 7 12 0x248b11f88384ab10dcfc6343458969542c1100b11171ba7981f98929f891877554502a461685ed81116b382d1508afa887724cfc5c161dc5dc405c5844770d070070208cb803933f8d07e24a6708d6f8fb81b18a8785a550840f0d1d05a0ace074358c59d58239143cfec0c0f244aa7f6b325170843b4b95625810d3733)
(k 7 14 0x8d32ca2923da6c0312a7855472658c6e762a80f321cc36340bcd3ff4f320433206674c37c91685b8e1680e2f3140889867e13c0c7667094160f170661ec6079ba7980bcb288c63733bf91f70546907288c6370d3f10661a2fa8d882f71d17cc4632faa8c65f8145))
(k 6 9 0x18c07b181e8f220bfc66c60582a1e2ff224aa7187998b928165100af84907988b59c0d01e01033b01e0e80818a8070f1540e020d8137))))))
(br 137
(k 7 9 0x3f8223616ad8db0660b576622ef84682889540b179052405f40500b22821e82cbc419ed9165fcb04e6624a2d5d981967e682228bbf020ccfc161f8a8297f18e6638858280b0545110c408a285e160a0b4bd5a1d834925)
(br 153
(k 7 11 0xc804d40c8f887ea5302b6659f38fec649c940168a8c81b39a827cf08c17ba0682f170b3f0550fc8fe87e83f20a9dd577404c50fc1d0f99743f42f31fe28b9e805419685e6cf310c70cdd0b73cfec64956c3d0de3202c308c160fc920bc4fd740f2d9c1707a7e1e8ea48322705ee32b6220bc70c05c5e2167f965f8c47e0fa8c4e63a7aba2e81fb173d552541)
(br 93
(k 8 11 0x1432369560ff6c0c9d8c558c9b46d818151d5155939c83b4b999b64e6e02aaa3f2702e8a0c85882045547e0e23222632e4e7212e624e6f8607f6064e0dbdf39cfec0c6902e193b1845ed939bc081a06854c4811049c8a0b5fb2040b3f0321683156d0062e390773197409049c311ca2823388b85888e30d408724140e382e39c5cfed5c738398c59e3a341fdacc0c5b9fdacf979c5cfc8137981de70107fba0fcfef9e340bc6936ba3fc87c4a76be7b3153325)
(k 7 11 0x1c40e551d8fa0680631118d970064a631f4e4ce2a0deeab05c30fd5564a7e0df249a5581c080b41dde643eed8e2072ac55df9c378a8f8a6c64250dc3f674097f872371287ece81270fd0201aad027383e4671a4b36ba4d8ec3906cb8330449c54c45a0dc44371504e03170d8153)))))))
(br 164
(br 125
(br 162
(k 7 11 0x408b449054165b9a006cc0087c0d680227887e40f3077ce8f230a9ce090137330ae478a9992e021e3a2d40a61a323dce4ba48e992831ac144937c3ed6048d0d98f06358da6a0a014a314f2e3ab7ce8d07cfe251c7b52d53)
(br 127
(k 8 11 0x1768449e985cd41d988fdb4108622e0bc4663a63fa885acec240e9d9b429c74ec090531970c4a762bf8d735bf8625e4b8bad63a0a4a07866ba02802904d574743dc02888dc1f3a01fb1f929332e83cfc3f888bb426b8daba6e1987e570a8487988d829dad6cd407e9fe66b6520d5ac02a6b4e665e0a0d9425202a3f1fb0fd3ccc1fcd357f0660ae6801110ccfe3fc7e4cd054cc7cccd0fcccbdc398112fa70953312d)
(br 147
(k 7 9 0x834f06c5a4c83b4b97bad8e9987a0bcc42e45eba62379f5a308663533e844a0a992663daeb69886635369dedd7b066b619b6e796c688d150c45a168e8083b2325c041687c9363b1d153302f30b675fc40103cccfbc318f1d3d09)
(br 117
(k 7 10 0x7711248b47a0588177515d01e60f0b0312d5313201310f091706c0f7b0826d5d02d98a993a0c3d444c968925a89da7312d530013f7e50066c2f4045cada9d39887848e86d5b4c8b52d09099092d3d062826d5d19)
(k 8 12 0x179a4083f327315311074a13f0da4ea13114605743b8dabaa217fc3ccae1fa9b575ecbd418141182974928931cf0c20a02a3dad3101f1a7ef602924ab15d4e621e044c624245c941f8787e0fc3dec2cd14182268a9c742f119f98807ad38e833a72f11828485d6d6685d6d1983e69bcd0b0badaa23e1079e9e12eb625cf330835b12e7e681fded77152eda1de0f92f72f0d7352f736a6c8c0fb8307a5ee17ba6d5cc41ee88464bf7ceb3cab0f9b509192d)))))
(br 117
(br 161
(br 127
(k 4 6 0xeae8a94a160441f21d0901294310953)
(br 94
(k 6 10 0x2f474b9118c8a6298c81f60abb86c08a99b56c7544250b90111569b80e231c623722e0fc6d5a213b5fa3f29b29a78ec13f297a2797a71d09)
(k 8 12 0x20c1651004aa5363255a2125a8121d83ee3fc3f4ad004247e45b18c01091f92d41f62a82e043f4bdc31ae71c191112a368109cec115b1d5320c7b04dab68093fb68a4a7832fde5002739934aa6c60094d44ad1022ea6160e82e160ea881d0101c2ea6c6bfe168c70237c322a28808a213a0d8d4c77976c2b574541b2d85c2c0f90887ef5a288b53f7091d011321f6a105a84ca8e8d8b5630136a831d5b18c2d0917539b)))
(k 7 11 0x631026240ae862522d5101d31511444a1e67ea099191f914a021e66a24844953c7b265026a50e0b681d0b9885b3e884752400894840cd893a02c1b5552747e20398c3a17010221701264fc69c52817b90880dabd968482d4f05e62823b9049f57bad0922aa08b1293f50f30b0012d1d1b84a491683e26f220ba9c2f13799093d))
(br 113
(br 181
(br 162
(k 7 11 0x1f6a0787f85ee0ef9446608eee42f7970f25d247407fa484e1f10f1acc705898115a73b1f3ded41dd6a2cad17d18b1bf1c7d11dc192ff05ee0a030bded56d7c5545b103a21b1acae53cbadda89f2f05d5ccf538a81802253d82e5fb1c2e9d1273052d)
(br 192
(k 6 8 0xff108e85e8112a1e111d2f484949d4080a688840c0300daaaa38ae067be252fc714ed18b29c0e6b9d14e0a8f7e13a54d135818819da71d2d)
(k 7 11 0x1e8109d54038440cb51c168423b054f306c97051dce96a35a5c760b62084544b828883c9225c14b59c74139881fe4bda8847449124971d828e8b57755471ad4e2756c2f10095e6c15178f89884729e5c74154b918252f107c8d63e24cab978281f127d892efe60d6c43d019d12e3a2fb31c56aed40ab7c8f62f726674f4df007016ffb55711a1f20f67c04152f19b032d19)))
(br 173
(k 8 12 0x1f8743f9074864439aa998231787c81788087e8ea64029281f30766c0e44006ff25e23253309e1f30fc8ecc8b9683b0f03c1d48aff97e85a2abecf8331db11240b9f9323a1e0cc0cb66d1c0700e637e0bf24232ff9cc2d9fc705e8fc919dfaa86239cfa862079c0cc8e68f33ad07c4d10107e67b1f326f2c0396808183e21bd4fd43f22fe67cdea3e6072223c7e43d818f9cc8231288105730f31364a0fc91817cb07ce45cc0ccc188394a66010fd1d37)
(k 8 13 0x8d0948d1f32702511998ae025a19b380100474b58d6c0f718802271144924970055c070047454b464373182f7033ff0fc3a0f92a8223f18d547dc40888747e7fe9e608cc56a7e26582a6607c8fe34ab3a0c617330b03a662a1cd8d54198595463304dc040e9b98c547c47ccb50540c31411548204a2eaaae56874547c40b566668d230580fd1d159b190072e08ccc0eae150d766d11a2ae3f35968b801c10a9b8b5046665ee3a2b802151d2d395567355635b0f)))
(br 153
(br 93
(k 7 10 0x32d04e0e8781b0ce419878c10f0eace747d6116b18169982882185058c7ec2bce8ba7ef618d7fc0e98c1482e62347c1d1931cf13b960b6742f72eaffed8923096cf8c207ce8c59d2d7318b3a0f987a3a7e0b4773cc40c94019993a1685a32330335174a61f9072c5d15cb4640320a9429819683fb35d332567)
(k 7 10 0x4a3e8668d252703f4250624a4e3e6619461d679b191363ec303f6ff1fae785ee064a4d924a307cfc2c0786474559d741ce183f5cf1240c94f41f01e06661281d18a0cd8fa0c40c949c643d9283e17002063a3102e1623c69fe08622343cfd9d743b04a3e63c104e1e3512807823a1ec94ce622d536d))
(br 93
(k 8 11 0x1064d81928060395a0b7b1b4230e9987399abb06e40c945c0b8a4bf5725191a7e0e094cc054cc95445ce09a26b39ef4cc0c74e43d2d4ba2a0a9eeb440d6846343340859998e8a8f40898a04011e8ee0819b80b8f9aa81f33f70ca985ee2054ce3551f30ab860f9c0bfce483a06454c7175530481b553b9077e355206b4398a7364a73c08e9980e8382e5c76810abce05e2be2e71d53c16d63)
(k 7 12 0xc62a18c2fb6ab0b6596a0587e1d15033302e16632040d5403729ca032fd0dcc4cf01d599e34990b4ab1a4ca366c468a8f88c82385fa2e7f1a1722e220bd69823a0205eb4272f7047454638d87f1a39cfc5c2d740ee381d6b0947c45409c75f65c1701c271f163810741d3903e43ac63183a810317c153))))))
(br 144
(br 161
(br 162
(k 7 10 0x2540816551911f02a61f9023f13abe3e64e058c80ec7cb95c63c7c0a9848a62a87e1609e05fe7240baa87e17722aa0c3f090fc2db425c7404aa1cc94b7013f335b1466f1f858810fb129b406bc14e6c0105b7c58b7071bc7e1672298a3016f8f2b)
(k 8 11 0x16c0c8d093f0af11572e4547a22c22730f13f0b09cd19b07a1f60a8c8d80603f45464175d02c8b81974554db57c050581d0ee7414599bc142c251c46aa83588b24671a7e378447e1601c9c1749e34fc6f1cf2e15111f85b69c8251506c0d8abdd68192f85d27418e8aa881705d640e1fd43f64cdae98e8a848611cc884a07face7464be14a2c8b090df2214889ce6f6d7b170b2b))
(k 8 12 0x7e2058c473d264991faf888281d3b2051ca347a5c018163014f40fb03b1f120ce8c8532f50c464be41fd0cc6afa48090b18c92090103a2a63510c641cb12824490b07e632924808ba6324a8af81638cc872090e42cfc590f8c28b0f1025f524f4ac6f2e82920482335d0b570290b1f002ba054e65266ce7e0a2308c8b23ab65606d3b096f67490c26602d4c674200153a3185c63c0082dbc66e65201e7021601234a2308a36d050b0121fa6d016f4963af))
(br 159
(br 113
(br 112
(k 8 11 0xbe010143dc4018365b3126c14648c028788e2f5c808fc18a0c0a1e399333e7ae2088220a205360ae6462e2988c2f52382ee21c45c331d233d2107e66cd2f8c69301ce2632f50c6e43c178c9e8c61f8b822014467e40188ee8e61f23226c6c73175f231507ae21e86554b50140541d38229edfe1fa032e6660320ae61fa5ee006be129987c866e203523178c8288cd8190ac2e913f3df27c2e19011020a4a5a8be199b03530b)
(br 161
(k 8 13 0xbf8b3983f330500788fa8ecc4741f9fb9bd1c008d8e20ace03f474e2535f05391074cc158e3c630641967033223363051723a38ad58d6c19b197c3fd30724ac6c544d02c4a320aca662ce4d8ac018d8154d7c4423818715304a9e7aaf0c50612828f881f6810197f87e8bfbd3f87fa637200e8c3d3f9156cc29928adc6445b5794cccb501afc29928282b3f90fc332f91856e33f26229abc4d2b7f1117)
(k 6 8 0xc8a82c0b0c63a675e0e91cf45314d9c535f1100cb185a981f191198163b473d02101531e95aa8223ba68538f6389)))
(br 125
(k 7 12 0x19ad919685611cf8250239a4f2d23194d0e75289427cfad9984b9a5a03c81052503f666028780b9a5a2e094a440928281fb330b55b1f34de6968f8588203129332d5b061297f03cc4308b42c14959c0105802168a81f2d0bcd02a3a408fca4158913e161f88c162a5a662ac839d5b3249d832741604175c9079641a991e1533250f63)
(br 117
(k 7 10 0x18c041605474aa0bd08b407cd0420d0b7a68c8910f30b3d0815d16858aa3199c544111174221636088320885a699c5d7c153045c418a864ad8a97e11174d190e215a72846c00b7a945d9c8320c3664a0d6c541021fb065fe2ec61168164dedf80b88b08521b4d7f14d8e71830b0f)
(k 7 12 0x160c4320e77105110b251702c0b25033829d02c310ff6f6e4940ce4059862a40bfce48bf1f713a0793722a93b024182e5f85829299b1867151542c0b3780600e1cd8c819338a8aa3381f3050f8929f85ae81605c2c94f402ce47ec0b02a0b0f63c305c239f0c8052d1065a2ac6044170fd1b083e5d3f14ac6005745c3eaa4186611052d0b250168c85a3f330b25675bcd))))
(br 179
(br 94
(br 168
(k 7 11 0x9734044bd7c5f0c8f896c97530dc0e9be49e8481b7140997192d1343b1e849b829c14265d9ebc22d9c210927cd353c4c9b424ec1ba686ace51612b25c498fcc96946687494bd064585e970509ed)
(br 156
(k 4 6 0x23095322e1c724dcf4024448c093d2b)
(br 180
(k 6 8 0x1327a4c94e29cd4b57cac37918ce049ba291229024da5b3207cb4febc09b09732d23cd2bc07391b856be2c899a31fc46e45c46db88db7970cd64024734e7f27fb91d0f)
(k 8 13 0x338782b93354bc2995cc872182bab604d79b8ce092b0f2c4aa1c95e2b370f4511457969aa0aa20bf54bf9a46172b61e03e4c6f2e8fd7817c683e74a4a2a84f685a2694867a5608243cacfc441682b2d530918206670565f7eb5e85772121e19ebc448b5cc16b9806090526d1982239a465787a6e2dabc4d2b1e87a28b82b9919c093719d74677719c2f74db572122e1e0515b390f5785b0f2b3f8f))))
(br 104
(br 202
(br 180
(k 7 13 0x49a74fb2ca2427ad396512269129ea318f80d3dc990adda1f01bfb85953a48a7b5635b5885644d794e590f9dd33f901e9a53964594f5165129b922b43c230bb1e21ea93a74615409896316a0169ede743e540715eff120bf4bc1ea0beab79e07a8be547fc0f505a72d)
(k 7 10 0x631168c141685a5f2c607a2a6846578addb2611cec5a3b63c5853e34cc31e2cf4fd1828592d08d842d30c981fec9225842f0f9697c97a590c36a2d9f12f4b21fe2c9dd1a6a4809288791247077a74e6aaf5852425f4cec0f074482b9761638f))
(br 220
(k 7 11 0x24090f09b9a464c8f41e8a07c782fe691914024f623a6b68b8785912669186e55450deda1e0ad7e6454168dcf41b5ec12a65608cb42d17024debc846d0db3e60a85e98439215bb4ed6d550196dcd0dc255e6786e17092b9d0ac5f09813545176817234d2b610462a049ea5c09810ff49e592b2d49)
(br 178
(k 6 8 0x6f5b638f6d0421723d8d4c373d09010968b8de6e12308c33e00a1f6de618f63af00b6193092c33e0781ec71e2885a3709212b)
(br 190
(k 6 8 0x66a242b0a8780f2b61043622fcc83c159125f1e15636f2bc5602c5c3e044507ced156355)
(k 8 14 0x920f0840b05e931e1788cc62ba617cc62a21c903c0b1264d1e1185ec62ba6124dc5289c9024292b8b9d02a523718e248f18c543d3ddbcc335a748f0a885b48f0c62a8f3f9d323c37318a887244931c5aa8635b14c2453b1d7876318269c9e5702318b79ad53546e63af23c162103eb63710a495b08150f15e42462e67c178122b8b2f90ae7c2c2b016df5e2ac613c242b0496e3356c543f72413dbebf15da015fc52596d492d)))))
(br 114
(br 180
(k 7 11 0x36829f54e07fa4c3bc60315455ad0e80582b680c531f3922253ade55274aa3a3257cc602a2474fe5424a24412fb3b0d76d0f44ca80f2abfd8d5c53ec4a687f5b30fd74d3b52907a1222676bc631ff682d199a090ffb44c92674d53faf03c29a70a7140f1b2b1104f4d1ad784f352b0a52a050158a7d4d6d2d)
(br 196
(k 6 9 0xf17c2e16232bc568a57b54fcaf064a6af0976828760fc9456528101b082e5f3348c2b450539d095782d171b95a487d12827b41f6ad798a1b2b3f4d)
(k 7 10 0xc2c603ca4159f96858168b8befc6484abc563a9203ddac607a282e0f01e5f2520b968595e2b02e372b6d49114af76b183b1f84a4831a98486f668fd787fda160b462240a768ad858c0f0fca45a168295e2b610b1b4648b43f4af15b6a6985264c2b0f5142fd2bd64ed89630a3269858d5415b1968c60b58efc452958e8c142c4c856da9a61499f)))
(br 113
(k 7 11 0x370dd7c0051d494f100fd1d49379b12408e6c54b734642ab1802b6b182ac1370f5b0923207982922e5f8bf0b3063c14c19f2245a5ec6a62f8dc0f1bde85f1ba483fa2e0a0425a3207e4747ebe0e9b8e92123892be1c484dc3f7240f00a2e1f12d993d)
(k 7 10 0xa5fe64af4c1059b2052e37a07054c209f4e4b919b18c1393058db42fd936666dbd1b40533630c3822e4a20514153305ee3a5cb7a0704dd6c0287c4942f918a403dc166d242f8782517495d0938a124643f4f5040f4940b390f1545a460886a5a9207954252d635bcd)))))
(br 114
(br 189
(k 8 12 0x769f95e92354fc1e163b4f4af15a482b491722e1e2bc7cbed52bc1e2e7e169a0c27a8a0151405cad843c2c2b02cdfd18ba3534af05499306ab09ea286a82a2858c520d78ad267c1595e7eb22f924c1710f0775e208ad5ed53f07eda05d849a561e1602ebc56d545111bcaa144ac51af990bc42daf15a491a3335544af1aa3e378b97e859f8a36757846928b816ce39d322ebeda02e9c0b1b2b0f15)
(br 199
(br 180
(k 6 11 0x670957b54991f88867af15d083faf158288ccfebc1fb8958fc8af769f889480ccd82e7d1f15f57b56241f57c2402a359ebc56926a87ad52895827a699c8c1651af2d)
(br 196
(k 6 10 0xaf15988b43c2b0b2c51417c5f9b312984833770fd7805a6879591812af00b118b8dd34ad240583cac0f02c5c3f5eed3f)
(k 8 12 0xad7ca6922bd242b0f0674a490ac3cfc2ced07ebe3d0907e3d094900f67af7681e121601e7a7e1e856be4614c7a121e87ebc118f45c6e56920ed2f630bd282f8b9583e378bd7a491a3685a4ff2b170f0b4da317c76a29da7e7a1f83c405a509eec93f168142b610f0b00b191e848ce2daf03bde46856be02edcf68c1ed78acb5341e97cad85264c3d118632d0b3342d3d0f4142b61499f)))
(br 180
(k 7 14 0x1257b544484eece9f42b510cc2b5f1ab3a37a89da095f051333a5f1714634d57d354be18c2c151a26674be2e6abe87e8f8892630ad5ed5af102499af0fd3555e097f135544d57db5063531e848a23d2b0a63d9d024daa35e5e20bf121206768f4552b4fe74c4d6b8aba7464495654991625519451141)
(k 7 9 0xc6168587e2a94d8ccd0f6bd241558f1c3f1db4a76aab1d1858285191b19145f2bccca33d3f0fc2d0be4fe943b68d8ced05e8cfd542c2f95b3446b78f6bd2534169f8aa8a0650453090169223af0167fda0a012a62fe6918aa8a57a483305f69aa468fd78ee5f2b3f4d11))))
(k 7 12 0x6e1bc9a51412b0be16144165643620b871612c88e0286f1ce2173e57908af6f2a8aa283d104bea25628d7cc80b6d2d8512daf01623965345c41212b01dc5811285e478e8b902258dd549015d1d680dc433c14594da302f7e1d38c9a48192f8da03268bd190215b0c9858471d01c2c15a8b8c78255b5786e16a041d170d8dd7db4ad058365b512b150f)))))))))

set_option maxHeartbeats 0 in
theorem closed3 : ClosedState (140 - 4) 279 (0x40008180400000000000000000000000000000, 0x12492842410000000000000000000000000000000) :=
  (br 169
(br 166
(br 196
(br 144
(k 8 12 0x11a5089ceb05b912c1a1ea0291a5ead63a0e6e4d60e3586673a18051db705f580be5a583f2db079a19b6165ea189da4b0500a27eba70ec37cb72e2394bd41eafe308020ba4c3406f791726860e0cc860e038fa8761392c143ea1fe0287d64c6a9982c8637720052c6d83cc8f1e7e936c1e65ea02dca19720ff0b712917425008256c330c25286012b1966230948d7a1148dd78b60e9acbe4030296cbc4e36fbe80129774b59)
(br 116
(k 6 9 0xcb5d00aba126594413988150c1689cc40a12b60060ab20fb8f6174f29005e36f9dd641da183ea05930b94ada58360d8b452b603d42fee5b03af)
(br 102
(k 6 9 0x3c8247904cd8fe1f8988e787006c4553f1412b0f6b23b21cfe0f9880e86bc10c7c160bda0a5040613d42661ecfc50ca709315b)
(k 8 12 0x1e4303802edc0fd0105095b0cc860f0fec36e0790c1c41012b196033fb1b742b703ef8de3e00df44237e85f2520a01ad80a587b7907b05091ec2e23795d00cfe3baf0128208c029ea731135fcac00a78a2a10080a9e65ee3f80a5af63b884004bd0e5f20ad63881c5d2cb52080c51018df3ba58089b6b1ac5a002b25b1ff4f6e0ab66a2d801417d0a50209c529ada257f1fc0b4bd0ac421ed8f8040b2505d5))))
(br 168
(br 116
(k 7 10 0xa612014fa6185c0d0405cfec0c658a7b607be4880a7a598a27b81ea93d33081d78048e98b27964985944025799833b71bfce0f5170bc7142e58047465e2829cb85145420bc72c02df0333934b5b)
(br 212
(k 7 10 0x1e5440f2b5785b613e8da33a14b03cdf4b0cc1e6fa5dba78af33658fe050b289be0bc5bd6f96966a2bccc8b0b32d0e65c5a5b49621fd503f74f05108dafa2b5783f74f0bc3a7f9c91f49eda0a53c03e78cfddbefa66b62d87ee1d7ded01)
(k 7 10 0x25e1d03d43a1fe6a85e1d01b5005aa5a1fcb47f61b70bc172d45a5f2212cbd46959009aa012f1d00a5a0bcb6441fe1703dc2f130956f4612ad38e87ac580f53338c1ea162881e9e696adb891e30e8870ff1687a80fcad948bc6dc0454b701ea6aa20121)))
(br 161
(k 7 13 0x39234fa1a1c95e6195c9b78432b128564b6fb06f034b00f90737a4684acfed3c2b06f343978858e684af0312816378a8ba1aa23603f3938d25d500d86618486f05e340ebdcc4980bc616234ef270e7186856ed1501)
(br 189
(k 7 12 0x860b691a4e40510da421bda6c6c050cc8602a88d886d27619a36a22446cd2073301cc76943a16a8a92203d58fba04c88d80e07aba475a48d2bc20bc8ae446c0e31d0c667903b8f5ed3421a039964616e3a9135511d2c707016dd0c840eb1d0c0be5a083156283423616ad8cb2713ccde65ba103af0b459050973)
(br 175
(k 7 11 0x734332c024310c03ce1cc240243dd5b0d396509982969431f404ac458b82c21b482e4c0115ed1c65f138d0e4c9300b27c6161694ebd148d29e71605a435b2907c69a13f1930e282149c56dcc5c0a78da4e61a17ab6e60387d93e301214b)
(br 112
(k 7 13 0x860e0185601a171f4f4b91085bcd4024c56c56108352d5e36d50174f02c2eb6962dd7b9801c907f7425103406d41b3982b2d80a79884ba13549473510f25e21fd0680828867932c02244856fbcb00a7a581f4815d09a8095310c12b60095a78860958ab6120cb17035b4b57b982533d51f9)
(k 7 10 0xd52d56f0e12e1c2f165b85dcc38808714b170fa9625b988716d3266a9440257bb4cced286bce331d936eb6862a13ce63f657da8e3af2da18681a10edd3c028a834d42b2dabc6c57a1b48428d066a65be7010cc03a9a180c232443453432532c6943c301c21350e46d441a9d9f4534f01e979)))))))
(br 184
(br 141
(k 4 7 0x154df0fe47051f07d251425096c415010f)
(br 161
(br 81
(k 7 11 0x3bbac449dbc68f65700562126d0139639edec49c7cc05cfdc3fb61bf89df2cae0da0920b6c9dde6464374c80423c68b71509f6e6402da4c804254c204fec0c0232e813fb038d1dc45c0ed9b8e71d0b83fce303a231a468dc1f6c4088bb80a584161e58de37a59b8936fb10ccde1fd91641db770fec853bed8ccc8963303cc4b7773838a4e70d012b)
(br 102
(k 6 11 0x3b6d04802904edb412ba5fe06504ab20b6828a09d84cd801414b28436829dd796a2896a7e682044eeac0ba12b)
(k 8 12 0x496a560ac96fa7180d2e76da07fa5cee26584fa56268c2722fe9c4a7079acc9b781717cc58564d1e456c3260d25c56720f7a1f505ba0b239968d4b0483b110ac76724ca344ca349f742f1330ec2456dc029f65cee1512c1256020ace46da146423171102455be5411a77051d1845c01815a2822b2f98b1f51604e82f2c22091a77812b82c981d0bc582b7d4d0971d0bbcb081d972b896af77051145)))
(br 146
(br 180
(k 6 8 0x321e5a4051b3315e5e330086f6ec607c67342996c566a238ba373c8eca87947044ba07aa48e89326d25b81eaba2eb78ba19711b51)
(br 196
(k 7 11 0x678d34e5386cbc2796a68459f2488e1d690fb85ad6c21846177411160457825a48aae4087c09571f70d419258dee346d78f812ae0fe95e6aeed63357f473af802af8d8f51ad6a66db8b4be4bc14408283702c7aa68450527d9a64c0547254cd352d099190915877053d85e1fa1af1bd7)
(k 8 14 0x17a48ded42f15968052f0bcf5c0d9d86f8e2fb531c1b2f2d00e3a288043231998e2523f238aa8026e1986574159a96a79c58695ab5cfe42a8db8815f5b488236ba2d036ba2d4d01c4b4f2dcba2d3522b080daea0861411455de419ad8ba163b938487b209787c37774b0ee3f22d07d24570faed782c983366944d4d71b22c1bd715c14159a856664b2906c810f8acd4b47e42281b8c7d2b05b5e3e9207c01814b12cacdc0716da42b0f9a8a2571b5d9f)))
(br 111
(k 7 12 0x94272096d4409c6469535125c941f1094a24e2284a51955b41791246e01fe021a51022de2323e23ca985fb953484a128ca293876415b0901994a8b48a26580554920d828afdca984a44504ac510acb4004fcd8796924881cc3cb550916da88341cdcdb3b99a669bd46549e24544dbdf05e1d050145114b)
(k 8 13 0x5649d7a88067f2bc1418e839b963331cde03682bee23cd51036bd74330c83296aa39c1fcd11d14bf44523244dee72f0db2fd0643fe4407f82c9b8888580e0c75d091587a9275ea20acdc33490ad5e22022bc13320481c091b2644cdf88f221fe6eae9a8686e962e86a1bb70380f55d08b4a8837e700d0ff5bba4771179993440d0ff49015303969034d402c98346d74230bf9c489788f35c671110b3b)))))
(br 202
(br 156
(br 149
(k 6 9 0x1b0e2071b0b47dac018061b55c70fa08fa01cdcaa365611a070f9a100c22a0d0978873b703e43cdc5303a88e6411f81)
(k 8 11 0x1d88a82810ae3b7b0ec9c22ab9280c829d9a89503938368e0c2a2b6118c9a828f3938a2b61456d32328a82f210c1f6a10eac51271a9886a3c81e551b45412b03440b9938460a869a8150515c0d0c1e50744364682a2d796a256f41903c1cab923246c76950d411142ae3a095c539a86d2a2a07b9d8a3020a16dec9e6b408b6821386ce6397ae54ec0797996282512b3109))
(br 116
(br 89
(k 7 10 0x1b034e30e882845d10348b4e4e3348c0284a89960dd780a121aba044bce25d08a23a2aa1fc83fda768c5897db0d48a3ec20bf4406cb8545f4e229204ac3270f898eba1205c0c03c34b0f)
(k 8 13 0x28d3969a8280ced00ebcb51840c4593988c9759896ad855168b88aa7064aae2231112d242de5ac434bc0501803af3115c500caf04b494e0f7050a727032d80af5d589c24c4ec1b9a83fe530b81b543b0149203e4c43ceb014ff6840ebe5c64af56c139db485b4b5781853939d86c9e13ad988511fa8069a96a7a5822c7308ba539686d7b540d69c440369cd4b453c7090581))
(br 146
(k 7 11 0xe31607f85500c59788ddb1922d05459795e3f260f83e320f8091a8b00414be7d246906c7f61230bc2fc929cc43140b484fb5978d245570bc4ab020ae20143fc561a80a8a3e2688a0a5e9222006954f52f00f1b4101e492a07ba6bf822952685b1b8b312543fe1e54479438b692bc1210c32d2018b2dccd350d95e048cb48883b31950515)
(br 141
(k 5 7 0x619f1162c5c2f4f85e1f934925c5b4325c3082c0a2888430515)
(br 161
(k 8 13 0x1db88c30a25c56620e2288a0c28a0a3142a79c58454fb0381403a2988c20785391708d0bc4076e4d241fd848c978528476360088c0c9f41516e2308de330a074f0c4008b9c414992b8c3022b1865e151444330ad8e3629abc719995808fa0b9f4008cf9c33992b0fd0762b5f116ed838682d3e8e5313b951042b7d1fc0a20989d8d8a62711c4eda29864247d104a7318b2b4f15)
(k 8 12 0xcabc16d7868530f50c8325617916bd441e46454922bda434069b81a2208a4808093910c5438b48191503a185e49010c48c44138d6d49974a192427264c26a1380e01b55f1004d21b0ff21888c7e95d0d533b08651271456c16d144504204fc52ea2250ec9c990f884528b09392a02a2ada0bc82a06f48dccb29a48b6aa208bdd022212168a73588b486111412b01aaa0ad2f166db0a4801815301a6e0e006040d950053c6106b05018145114b7d))))))
(br 175
(br 208
(k 8 12 0x83964305fe5bcb0fa4e5b250764e86f205914663ea1958823dac9627b2c46cec2d8297a10ca86d05f42403282374208ac8690d35ce28a0882c2907437d05fe321d86dec0bca8fa8a315ecfa0cd08da090a5809950851410a293882a16187106c85040d2cc317a1b2f1ab03682310722e0d10ded0958781e2adb4b687aa0761f5933541e38a58b8214b1b41017411f10c4764e4b0932c55832f66212d508242961926203c5435b73)
(br 196
(k 8 14 0xf8f2c24207c9c963dadac81f4b03e962b4fd014bfe849105e962b930f82b4d1fc2f05934fd7d0ac423dac82f119c882069fc2c016180c3c5c41473b1e4b62b0bc1907a8fa588e0c8ba0d08120b814824e5b05cac0ca44bd2df654024c4591da0ad9423106f19245168504ac6c00a0894864b1f4ada5aa12c241b1742f7106c3eba3262e4a45d2312f44e22e82188541698978a7313b4082e22c9a081909575b73)
(br 178
(k 6 9 0x7dbd18904d21a5e4730908212b605884addc1587ab8ed1717e86165e00513c5c9878e6074315)
(k 8 14 0xcd41cb19856861787d2e844924c2d642506504412b082f6121047d2c8465a081ba101c0b2497ada5882152b82f9677097302409272046164a0ad8866580504ac03958160d2f4b7d0540bbb807e71527258de378de7f74237e18f64102c2a17ab012b0f07c4315ed10c8a0b10d6c5b7681a0b858852c7c7306849bf5c93ec774897c85978125d03cd27327024320121adbb4544a86cd2762f4429610a08de1f42016214bbd1842195417d2bad))))
(br 112
(br 196
(k 8 12 0x2b108f25b5903f6565b25de6842b7d031ab2b578b212363f832af055880e47119087b05016bc2982bc89b4082ad8b6313f95ac9a887aa0192e092dbb445ac87e6ab0f2b3135c56ed7f04a355313871238796424b6ed051c48637e5a349737d81857be1c43cdc2c8a42c423e38924814b9080a5a780255d6ed435048121394ec975a1e2ad9880b0126a81a72f2e45ea2f4bb89641414cb8864b5b0373)
(br 208
(k 7 11 0x73b4851881ea0a1e2e0c41c540f0d0ae0db506c6afe030655e0a0af05352bc6dab42ba11c143c2c0701e540492eac6c159883d84a3828e2966a420aeb76a049567b09dcb8ab66201ee1a5e68a9c2f4bc7cb882806949c65c4b5b0373)
(br 178
(k 6 9 0x58162fc2c164c0bc4320a173e0389e16720781c54579de5c5e57ab8622883c1455cc270142c1587c944d451092044f9732cde012b4b21)
(k 8 13 0x108160d2f3540d05eb9da03686bc3102adb58f84b033f859731789841a0b02036d40d7f0b2214f312b0620e029fc2c42318a5cc549f0d8d4950d8af05354f12482b0dd08a627049029667a2cad3c3c6ba05e456faed005350dcf93eba07c5e9e0f8bcd525644b95c2c3c9aa3801ad15e0a16b24f854156f0c78c8c0489e56620e42408575bb502413b97156cc44b8581a5e5c8bd8cb20a4b8864b5b0373bf))))
(br 193
(br 196
(br 76
(k 7 13 0x57e89fee4450330ff295fd04994999143fc33228f97e8af1f59490d22bcb65220a5d1c14bf49f348142da0a380a6929b91a40ab2499adfc2c0f51488afe478524c34d095ef28a0e1921f7bf0667d0a825781821ad8850a21cff780797acfca7c5cc43ef792a45177f23)
(br 94
(k 6 9 0x1186c5ff0dd08124595802389ba5a78789306515c407a28394246423bb2c1e0d9e4b6f60fd089627883cc3e569eb225896095b00a5b931c4462e508dd7b9902a1ed)
(k 7 13 0x1fe1b0fc42f51182c5e77a604b29693b3906a1bc91d90835d11fcd2760325650d7a080c6f5c348bcec1452d04a436e60ec56962c81c52d2030b20f2b13d6d062c07e8481eba04ad87d4102ce276974b7685e151fcd6293b4bd78286e27e487e2296909e96af0301faefe16df49e1443e960dd7d0a08fe2f0fae25963c7d83ea08d69e96ed2d8fb95e4b290581)))
(br 208
(k 6 10 0x15039082d85a88730b2bc850d74513700e2e5cc730a2e0bc4a37e852e4142c146fc2c4987990c1c2323c29087f57f100b293191c14bd51606cc4470509150f)
(br 178
(k 6 9 0x6484515d002426e398541924f6c8524172dce457324e4570a604140b3b95e2e4c05c8864951fc8b87f25e81463de2be4c99083233324318b93150f)
(k 8 12 0x1c841091842a201c850c508c23e863d9dcaf2dd0a885ae8b20092c84dc1981fe1fb722cbd6417e989a21c91662c4f8c983e5fa0facb085a481ff9b7d20e420cf8c235864edd242b998042f507170560f93fb36cbc407ff185c49dcbb809442c0b17a846471481e3e42f504e48132a1481e2c543c28807214b370428624d0c3da86fc935b510b5d3b42f7310842151785a480bec2b294d2162c0a165f21fc0a1726056c3a25924c1c840b0a5172619150fad))))
(br 103
(br 238
(br 196
(k 7 12 0x59151642c6b23869aa732300ddb1f48bbc1c01ccc5407dc91cb207efcd25216149ac8e3591c1c379c39998d2735106ce61e2fc6ce629b48681e23038d436438e09de44d87c44ea61234958e75f3207a81eafe471ac5e21fd1ac1fec2b2920df42e5858eedf019300f6b1180942359383c88c24ffa39be330fba203723f919a20e2e07ef429639966bc05ed1f45)
(br 208
(k 5 7 0x28834b128bc8735103442966e0ec4273511a4e61aba3983458a08a8e61b210f)
(k 8 13 0x169f1c96ee6029080ff170d062420e0661a4985f18536e3188c542107016152f505c2a0b2f118c340b4c81a1505f1a84a4fe40ff12416ba02ca6dc2338c1c87bf4c21768420f4f08416077d0dc52e7920b834bd278d5e42b38d2cdc231442d740d0588a2e1e2dd64c692c21c96ee6039080a1a0ff97a9a14b981a39949fca7b829731cc344205416212f118c344d070356e531f2508ece611cec34593982ca4fe74c29004966e0595e1aba0b8841a1e4961ad)))
(br 256
(br 196
(k 8 14 0x236a8fc8a211848361e1a9cd2cdc2b57b5496cb06cd257b9a884602be258b24703878041a2325dc60300c9c4705f78e711b26dfabfb80a1181c7d442948bc05590ff0153469474f31abd6348d5aa1fe4d12d1c7dc238781ee22306c34fc40b119cc88470d1c6b21c83ead203fcae5e27705b90b428592869d3f56e5d6890a0d21070456f52bb575c8518b9825b7a96edc021dd2c3e68ad5057193)
(br 208
(k 6 8 0x4326a2288511506948fc81b0d0427393515d1426583e40cfeca20c60b27621e1cd44214b00636730f37)
(br 178
(k 6 8 0xe442732f11cca4931c852e7de03cb22a3900b264273c912472489080fb72dc0e662f150b20f1508a01052193d3)
(k 8 11 0x2c80e42069f4b2009081a155b948fc821231442d7407068e393488580e992de3401e3150f001072101c34118a4c4290515370bc0596eb21ffd60aadc5e3ea354a4b22f4d38c5e07dbb1a480b390e60a1a2c9083ee2f1068e6520a5cc3fe5ea6f7a7b85f6bd1ccc431086f53415108340d493b1641bac9788c61a0a1cc7ecba1cdb94e98492f1038a47311cec362c01148966e0682d740d0f03fcb7634961ad))))
(br 229
(br 196
(k 8 13 0xff5103fc3c9f006fcfe690b354e64608c026a42238d2d60f8045c343307843962443cdc21244377c0fb10ec936939a8e38398d544910f1503c3534a8859be29c88a2d203d74420e1bce12c0425a787821350d9a417730d8d0420210964d45969165cdaa9204607391f9196160715ed71a0fa0a0387b580c880e3e80e420209e7f696af00d6e364c616b84b9f14737c668d0fba203726f8048c0e2e1cd429601686bc07ed1f45)
(br 208
(k 6 8 0x1cbea2288c65106948fc8b10d284e6a2ba0971a7f6511140f621e1cd440d10a5836730f37)
(br 190
(k 7 10 0x3ee249788693b0d1cca41fcec7dc012e924bc43f9d868767329d30423fe01c85342fb14b98722eb98e61a03909ff85e94b98e61a01564874fbc2e924bc4521377ba25d07142167311cec362c35034a40113d2cdc0b2bc35744524c2c420d0f1fcb7634961)
(k 8 12 0x2f0dc933e32e44332eb2e7c6fa48bc43fa3994dbafa8077d278497d01d3cbf40524a7e81a079b1f301c390b2c8bae67181c84078b816390687f8920b5d0e6dc71918e771f48390e980b054f816720b816bab77303fc34472c88c370783909fff78425b9485627a59b8462885ae8e30b5b88a2e1e4f86693e318c5c3300a34ed1083d7d6dd25840f02e1ebe27682c49590ff01e2e4902e1e17a20543c510b5d8b))))
(br 196
(k 7 11 0x14da453350d8350500c6e6dda579a405109ab558431028965894d44ab01696a87f024154cd4ec4b145a436d57d025aa37b80ccc961b962dee45d58ed41250f14c56078852c053c4b0388c02d792d64272bc9f20ae2258b105af2973)
(br 178
(k 6 9 0x3b3e9ccbc473290842973ef0ba398f997a96225be97882a732901e49730040f93bc990f7e98169f1c81e59150040e4214b9e4866248082c0164c2c2a279272201170f8b)
(br 190
(k 7 10 0x769b068a40d2f4a4049d834525fa028366f4c4d1d85f629730149e109d809055eb980d059b3ff01a731fb03edc735d10e9f78527303e356273b0a53c2c97897a0e0d9b8b0960f770966e76b8d740b0f18d276caf6a804d50f0ff61)
(k 7 13 0x4239802426e2c8bd24ed5d02ee62106878170a82c925ea2e8b2925e207868b273769484206802426e0388a2e1e10a48421181dcd77bf4c02cdbb42107a791a059981df40f0a40ebae79239892b2ed02c2a278b87c58027681ca44b3708c510b5d016330087f8ed33db4916e665d0841c45170f61)))))))
(br 94
(br 238
(br 196
(k 6 10 0x10a214bf4a4293b515fc0d0adc81cd39ae5c39af98721b05e5e9cd68a769cca41c1084521ef6b00d344511485da68b98b91814a79147d44115a686a4f6b1ace716ea65bb9151b59)
(k 7 12 0xe30b8420d0708d6e150382e0683f7e984203ac9cf24230841c07170841e2b2a08f8c49b70b85e8a4e4342f55c8b83b08520aac8b273165ac563b08476734f708a0e59d3ef084b273164ee5410bb84a293c8f85256c35a3b4e67ea5b01b155910bc8421cc36b22a5c86ae81a6e08dcc720d046258ad141c849500eb23673150fc7))
(br 229
(br 196
(k 7 11 0x46f20ac832a1e0248c04cb9868204aacac3d3c57a2846422ff93c361f4201c472a025fc0e0b91a788255848d9d8c555b6894b7da228078d83d386a1ba11ac4b2da08434f11143cc3e569eb2768cd03af06d041b1d8484593e2852823b5b73)
(k 8 11 0x964c921034b20241c840196dcca47e4151644642ba2c8022321370c9e90709307e30d5b807ef20a2c5c45a79cc0795150f01e5fa2f24c8b2f5949057424f3985e593b0429e10d085e41731df78e62c9dca8074f50964e63b8b042ee03486ba491f06af2292b61ad0845908c845939948fc8e62856454423986ae8232137046398e41c5c1a14c8c4b1df2e4e5e9265e6120e420ac4e9e73150fc7))
(br 196
(k 7 11 0xae54179a2e5cc341156828b2b4f02a977b08ae24b83856469e421183c02071e4d19701a1fe0388c5c2654536910417b888c246cec772546a3ba28565b1ba7002822f0abd8ae13a08434f11c43ccad3d65da03dc4469704e0f417706c725e578a95e5b5773)
(k 7 11 0xa4297708b2f49590ba46024dc139ffba5e41c85da0691b6e06838ae2e0ad3ce62a1e2481eee1081a7609c6af229612b1ccbc3b398ad682798bc58e42aed0362ab203ce48b1e6541e2a760543c3b4ba4b980b8798ef07930f0ac3ee024dc930f070108a01792ad32090f192171))))
(br 196
(k 8 13 0x11efcbf1f7648530a1491c36d44516efc791f7648970a066a81c59451ac1fe3923df88e6b2c84e79bf1f717f47914dfe484622a391acd298505c4629358b63b470d4112e1052e1773a2068e61606afe8e60db9290940b068f22d92a2a08bf0b069d9aa3ca2cba38f2b20a02c0bb9d10340d097ce165fa0e42e1772521ad141c759afbc2d8587fac84a7947692dc4d0bca8173585b4b5479457f)
(k 8 12 0xb2229082e0d290192135158072106a59b846288a243e76685ae8e30d5b80e00f185801e74c8fc432056537215839c92e8a2e1e5b9da59017178c9db8d73e163e259a402352b03e5d24491085f2930d0ec05ae83d05dc0d085e46e0682d744505a48f807a0c586af23f9495d695e252888621c288c1a5228842966e1cc3410ca85b41029a9cdaa16ba0145785170ee7dbf0e61447050b08af2420d0fc7))))))))))
(br 166
(br 97
(br 149
(k 8 13 0x1f3486c40978808282f33f98f80a03da18a9afe07cbcc520f1b7b03faae2ea8b60fc60415a41f8828d9d8865517a0a27030b70f4d379a70ca20bd4d7fb4907849088fe954140fe829480be98a4d3162c2fd9b7c291f0810529011137c389480a481bf2ecc0c8f2aca4043d3c3f9a86a69a1c0593478841ff8bbd6f09a21cb63ff177a0ed50340a75af45316d24585541050aa820603574aa0f11f1ba1)
(br 144
(k 6 9 0xcc0109993a4aa5d1481d532e8680f94f682825792a97a595d0aca62c6bd78fe29ed1143)
(br 164
(k 6 9 0xd4cbe014ed42bacd03e532515080c3c0cb35a15dcd0e416030f91334cd1f93344466d0ae80bc47522a76a5d0f070f25553057888d9dae8111b0a6368546a7856537d0f01)
(k 7 10 0x14de074f35c6c3c3e88f05a1d4c143c35c0a391b3b264294307a7988080fa13e80b05ed023a9a78781814a184e1e9e630a6484ed50d8fa84f6a86c7d63c6b14869deb24a63c7fc13c3dac3613daced1b11d701628c3e68274f0d82229c380878861285f6829426683d3c66d09a95e43af49e1e0210ca4ab00aa80b010fd54d7f))))
(br 115
(k 8 12 0x10c14eea4311a50c79575309e792fa1958e6035cc242bad9750f34398246f795d09ef2a63781c857304802f35210b7ade20861bd12f0a9e620e02d044331012b0f22ca11483e4c8b0acb6531e2a8761e22c0614add09164d7dbd070225237aa8be32cfa22de92428143c3fe2c8b6fb7a020180541049d883163b822de5f0bac28252d200509149d83f3cd03a909a0fa94818a10f7149d8079fa97b9a0603cfd4a4150403b7a0a4d030937b161347f4cb41295b734b)
(br 178
(br 149
(br 116
(k 6 11 0x3fe2153c7d40c17aeb814ff3107d4a56c3fd05d643f1648c7940f14a0f11fd2a90a0f437a0b9a4a46c0faf28a4638479452d272989d81131af99d67fa63de83f50340903526493abe6825b2905)
(k 8 12 0x2aa090252d2b73b4041f36c1f6e0a4aa2f1490bd4530ede21524064c0064c2e7605326178a7e808be0f00db8297d17c0302d20a2207d4a43f10a47d46c1b75836073f13b0fe761b3548769b25bca47fc0f6a8aa40948089e04a079c7d40adb782c78fa5b0a7e97b1f88be554118ca5a411178882a9551a69e520201f0e5c88d381d8f0bde8fa520e1482c2e2f55452921fe80f4e3494889420fb954141ff298f6f8b11ede0b48505930121))
(k 8 11 0x11efe21b4802791ccb55d4c43144694301e6f21c8847f42d09015300414b48050ca20a53c37d5906855cccac29808015d37a883998c280419f4852e63788b4a182101192bd297357af0375e01408a787cdb8badefe1177a0e508d916af0554d3ce70a159cc19d7974a60e294adbd5c478254c73af03ff1e391062cac043c07828220144404c4458090da4310542705297fed))
(br 187
(br 149
(br 91
(k 7 11 0x3c289ea6ee05d04534f2f56c29d2b4adccc3f502f960b94cd60401e6d049e0b9faf395e0346c9b734127d2af85381d505ed7a68d8360ed50bc0e112dc0e2e178157a16e79a32c44aa47c282e5b0b1cc8f1564f4c8f10f78b50e3988af98cd85b56f)
(k 7 11 0x290765a8d6229e52334141cc173466cfd853cd4f13f33353e53cb4d414e28b5291b07b3539a896ad855272ccba523f9687ea1f9a089f29e0b02014c29b591d85f26f36a419b4a0b368200bcd5fbcb29a6d6dcc3589beb208cd9b0fcc3fa9f2e74a0a089a63f6045bd0ca5b52904eeb0f51480429732d4f03))
(k 8 12 0x869e21bc97c511a402512d403326a01a6900cc9474c3eccdaa09985d2305a794f0117c665d0d073415d1fdbd4400a7802f206822d23c809980613ca4f202de285e5750c20b986e8fc9994d3c4f2d0a69ef2af5e0684da8a0ae8199a869454c06d2b2c570d574b7535115c735d43a900b738510c0ab9a8ab85d070d5b09e1b7f07916a783f25da10d070f2a17f6f0c48214a840dcebf348f004c43ca1b48f2257fd5))
(br 196
(br 61
(k 7 10 0x21b481a432bd7bb4cc4c80574562bd7bb57c0d9cc5d20838682ea08dab86a1b7f05d4133218333fbaf03cd0361a1655c14ed01636ba82004e639935ae375e0600b540b1b7f0f05e16cb0bc56639a8ae82e34b5524cccb07635ab014ff4203b30d356349ce847303a55f1c65a3f8074a03f4bc4596fde3051fcb2165863d4032db7e85b1f92f149014b)
(br 79
(br 193
(k 6 10 0xf15c571ac043cac01ed0860a78d2e02622190a1e0669264d50f0a50dfebcdf03e1c570520e870a2c8bc2c1fd165847d29014b)
(br 217
(k 5 11 0x350011a40286574faf332bca203a1e683981d7809012b0f2c7b42ec28cca5014b)
(k 8 12 0xb13b496666fac574b10095eed259980f915db30b7331dc064c0f910f92c51a7692cccb15d0021e67692ddced25998f2bb6615abe64b11a4e6ba2bdda4b6f31a49766667692c04fd413ccebdda00a58021b349cd74bddbf40087987692dbcc573492ecd0c4b017723449b7a932ee021e668a20177025ec1ebb52016ee0480a58077746e699ad55d09f5e4b330a5074f0d896e6d52944f09010f0fd)))
(br 52
(br 193
(k 7 12 0x7980cd55d0b210c3c4435fd232bdda5e62158075eed7f013541e57a1c28008795ab80e6a90cbcaf5969214297f014febfa2fe9a4fe014fe5ea93290f114abe011a42d6442d985f036f517c03de7785f2d6165e0be848529074b)
(br 217
(k 7 13 0x686b60d282012895ccc1b0087958ae2b8be86cd07818aeb708dcc11ab8e74caf81f1a1a0e2783c04c442a78864697f746c07a780bf886d35e10d62fe69ed0bacb851ccdf355f00d1ea5014b)
(br 73
(k 7 11 0xbe85069a4af57003432f16f86943b15d05e160b9994abe963481e6572e805fc061a866010157e0406976615bb48101a5836736a8b2d33eeaa096aa2883d744b01912c44b6aaa8ee025b9a4770133931aa4b551baaa070f173b455a94030296be1f203d0a82030865e59690ac1721d7bb5fc3b1485bcb034b0fd)
(br 229
(k 6 9 0x188e34acc594a8d2d8839a3f96d080a693fb081e4b01cb22e2cab8a52b579199ab65890c03aa6214286665f2bf3401d7802561e17cd4e645b481c5b014b004be43d52f7)
(k 8 11 0x7b7db545969034460e2e2141b9a4b2dc0e15abc043c00d7bb4b7038052cce4c016a9a4118a4c41d0c29507b4432b01a0131348d2ff5e00f434a2ae04b703d082e6b66014b5f00c0180793660196c58be0f768665f2a8052e0405349fc05349fcfe584178384f2f7f1cc4b4f291a45f572589602b22e836735738c048cc403dbedaa2cb481a23071702c0e6a81d544b011a402ed01c0296672657bb42b5d0d52d0c2b104075e2ae94a5014b5f2f76fd)))))
(br 217
(k 6 11 0x3435b062660f2b01c362bb989e0f01086665f6689e730f0319a362780bf85d3ba1b4d7963da43996df852f8065b014b)
(br 229
(k 7 10 0x13c14d52d89e5b9212c14fe03a11a4fe0325ce84b0316452d234b55fd84079581f5e27a599ab6d53116c562c4cc398187d7bb4279a866b6965ee0d56c009a4ccac6683cc40f7faf7686a294a5cb4f034b3f5)
(k 8 13 0xd26637981e1f2bf5e0cc3e41e7da0d9a479d55d0cc930b97c3e52c05174965f32ac0803259fc80abe73a6a95f3212c14fe7f2c2348b6ae0325e49da4b066b10f30185f19d7ab97496de657cc98813c0c62665faf1a403da2bda5745100a597bb7e856078d2675eed02b432f16f9ab62ba1a80d2ced259da4b9f75504b0f33b96e691dc04ce4c6a92d54070f1712c0f28aec89da4b5f0f93f5))))))
(br 223
(k 7 11 0x4310e9439868e6ae5a28bc855ab9990cac29976642953ccc075357034d2069a4ccde1e685750ebc1aad8a2a61aae80abfb781a0f5f9a58ea8165d3561ced01c36570a0ae3ce6428550e0e159270e158ab7ab82b910ac1b09070d0f0de59b7d742cdf11e86de5d8537c49a50deb6a26613c67be510d2c691a5534b)
(br 181
(k 7 12 0xfb9683c14c29fc2c014904bb70588e461c4b3f9230e12eddaa0250ca54b691e412020b46048df2ff648a55b334b7303c12720181b0f5714afa094b056ded506c0a02ff1e024046f04a5908120f024f2d203c74040790e945d36c3c33a51d07132124b0a4061b0f910d)
(br 193
(k 6 10 0x1e478429886e3c721e562890a69430050a1f5e58f691e47c38522100e3e145d07858421fd25c5ac21dab67d9329014b)
(br 217
(k 6 10 0xdf589aa4b2890a86ba6a81b9a0687c6857258b96f0e09652d32625b98d57f35614971e3494a0e25c8869982b0f28d2e034b01)
(k 8 12 0x1f5e2bc1edfa07d4ae84b77034960333355748d12c1e027692ccc795d234ed0112ccc730bae97b8028d3b4a54b332ecdb7e9622583c04af7680696663540e011d0cc1ecd04c8ae9fa80f8d12c1e0207aed4d980480a591a010f32c46a94a18294b01770865610d329ea1af37c49010fa034a966666b557439b557442db81a0e6603c696e3c8263c0d1f4371e3a42a3c1b5a1dcc9a59387010f0fd))))))))))
(br 178
(br 149
(br 161
(br 116
(k 6 8 0x278180514e629e072e028c4eca13440a3bc303f5c755002a5576f034103605a1014040faa0853525eb24629e0bea9ea9c7050381)
(br 179
(k 7 10 0x3913c44421f4844f1fd09f26111a69f1e5302278226d3b0ecfa14a7c0ed86f4106c76810709f023ea094bb80359044ec24e04a53d5c9b0fc8ab2f12a9564f296f0fa520fc8438387c9579d3cc39db6d2b)
(br 158
(k 6 9 0x2e162c82e4c638280a162172c1643a141c5e2c188380e2e0b3924c7d171c857031dd1b020a4fa81485391a74e2f16220adb437cb8185652a08d8de8d0072617cb8121)
(k 8 12 0x2cbd05a798760b390ae162bac8ee3c42d585f682420721119db065dc3902c81a705014ef1edc02ce4220c90a784f1fd00a9e530207fe3c720c90958fa3b0721129a1052060c926526e9fb6089425e2498a541158ee3c2252ee1d83fa29a10074a9eaede102363b0ac29811d8ffc78a1030d9f4528de052e9e13cdc0453ec8517a70ffd095862873b8b062762946e9f2e07fc5e3420c68694ace464e8a54bd1b1d81beb06d657a97312107))))
(br 167
(k 7 12 0xaa1dcbc45bc6d13d4652b788869110776911b305e22de36aa859d84f3a71d876a6116de92049bd542c23c4f776f292a83835a7b78ee021c8387614b5b488be85e1f4bf680105da56e24ade4d3e0a0585e9316056d316012d65e5705115900c0188ab80881a7cb80369028c4ec07e5da521888d183e3a2841c3f55494d9942070b71e6a1296f0fd4b60955c573)
(br 162
(k 6 11 0x52661e21a4a4921c80e6f34c7a99d8761a53ce2c8739478d20147a98148087880a921610e6f160efa2054c03da01437e28ce9684974900b02972d0828169028818fc92973)
(k 7 11 0xe11768379b8090805a51bc0222e6083967b59044190b03682434232d045e06d04b63ee60f6da39815071c468897beaa85aa10448137d08813788948525ae6398478d8deb6b2217b044294cd6c1b415923c86855400ae8aa0700998ba0f300222ee2e169547c2d5c08be82b8b005b634804bc1564658ce0411db730320cedb7840a5c7dc1f9378fe92e321fedb012149))))
(br 159
(br 161
(br 117
(k 7 10 0x116de2a2288839114469c3c46f5c8a5a114c0644873f852b7a78de8a62222e228721169e2d3e141705cde07151647f189dc7803d2a4e9c4f1d87982c446c14ade368240992377a529144f093121)
(k 7 9 0x2941650885140097fd48a5950dae9026f530043eec72ad5403cd80e011cc4323526f5d095865123c4202a6120182a36008228a0a06c54149280c153c07008c7051b3b01c8a4080908559d988a5a9126228bd59881814d581817bd0fb0221724c843ecbdc7058173af))
(k 7 10 0xb22cae851009226f008882851009d84a4ac7acbc81b5901462e65aa62c8114310ca201095314c559042e845b13d4236b26656005745d0b0bb1e10da40222a635de45a29888ee3d8dae96653588ba160ab20580e015d2101b01d4812620443ed8f020a5986702522d8051b092d73af))
(br 144
(k 7 14 0x5dc094f3da8b621023b1d31a98c6492b0de5fb105e06d741e31e1506c46c4ec03fc3a0a92b20d83602b1c0b9d7a885d59003021791eb217809da98fa0097c1d33592b99008ce8221e6013b530a12f107985202a6561a61b8f0a8178a9d48c444ec0c4ccde06e75e0f8521e601ed43)
(br 114
(k 7 13 0x1741101533b01be98a22a0090c454cecac37d88a200a182c87008378f0a845bec4eebc002dad61605c08ec0b02e04873b932045607f8de01773b8f1143bdb06bb74a8163635a28289faeee0ef5cac443ea281ffb7379161cba2a1e1b50c4784a22ee150fed)
(br 99
(k 7 11 0x210b36613cf202a7320df0ae6861cebc015cebe0441368313b01606bf6c0360573af810391f329a79b4398bd7cb8a714a786f9d73158500b0202cb8054f1509cec1f325c2a325d00a8a4eda0229e0a0168604053b04fa55f15af870f)
(br 94
(k 7 12 0x8b5e210095121d7b9bb40f28a4e0551464baed4100fb02b9d78e7db022f685da68815cc2d0fa8a6729f2e0fab5c8bbd0bd0725e9ce4bd2290807bd8b4f2b0f0108f8cc9d84210a7809533b2b00a760490d32e75e0f8abcaf8103b08b2e42123e239d7ed876358e62f5eee0673a760a60709212ac2941390fce2d3cac3c43ed01)
(k 6 10 0x990e75ea215ae452409385540dceb8ba37959992e31dcc748e90de848086bdee744050e612d71b45de87327299307c5523994a2263908546415ed06ca78b2b450f)))))))
(br 175
(br 149
(br 187
(k 6 9 0x590839a16768cd03334deb62f40b42da1686208160d8161c03115919a06413456dcd1419d09cc343dad87b5b6f103422172c45a16f41083427b6d21)
(br 159
(k 7 9 0xf20484015085852d08bed047cc0eeac2462bdad810a0878185281a0d0ca8421ed6c06b202654ec694ad08930badb98883b16dcecc1dd482e1d5b532a401b4584760bb9a08786f411f98be6faba1c3)
(br 194
(k 7 10 0x22e608bb46288b99da5fac9aa73114900273096680e5d6f05cd71b26b685a180e1c93436979b58888b490746bbea688ac85953b4445cd140d8d2a676016da3611a22dad208a2be81241730d)
(k 7 11 0x2c105174c452a03c4283861d80382c437e87bd7d6d08afa30d2a825eb690841c32ad42da1e1081103a181fd6dbd08505f4c31f6acbd08506843c3f4ac0742852730b07d950dd58226da11b40c21398420f861e11cec6d7d07cc10a3df8d808a0beb49cc345907882be24382c9311d730c590388d98078b5d683697072145c7))))
(br 141
(k 5 7 0x23ae1e12e870a6200b1c6d2f05e2017d3ca1b48150f2046b85b6b18016d437f)
(br 161
(k 8 12 0x197fbc9b41147cc35c423e6832af21bf4ab539514c44428fa2101151f30931c04ca91455b47c4054068b0e00e5c22908e610a28f9a0c282a10a09cc349c34442830a398690a0042d0e117f7700c738506ce61a3c862ee3b8f987d6de701150137e11094f21284ca84a37bc8761386af52254ab5088b0cd768836430a0092a6d1b0d4125453ca86cec1b61d09888a1dca956a11b7f2b)
(k 7 9 0x1f103622aeb20f8be81157730e61a010050c3dac87b95009d8c7c302c037e117357530023f86d7d69435304e04bf904ecfa66563e90a5dcb08afa016b6aee6229fc2dd2abac928299ed5d64fa2fd861157730902701adb987da97f43cd))))
(br 161
(br 164
(k 7 11 0xda11c040ef2579b4113985f69b368087fc08461d2bdcc2382474041d2381081a99384e090fd07971740e8708e2f7e2e80f26008b88e0791ad17436ee8677e3616b52af2e9d8081f329976d41c09731d1517cb553033b5bf1b0b453212e904270483a676a0e0243d4c301efe94a34b888662d644767d091d012b)
(br 174
(k 7 9 0x3fa6c09579b60413b09cc1f113abd3c6d022e75e072e0397c810e8ef520205c7c5bc092380ff1110a2827c3cd862d7a97719126956139aea08c208b09b530c9714df92e22029e620d81d4387e811a56f4f2f4520df869e95a561412b)
(k 7 12 0x3b8f089242a2a44eee0ed34c2560765407adf8446c8a2a14c3b6d57ed8762bc3352a9df8a553114f150387104156d1370208b7e2e8f0144405879701c1f92915af03b091f121c0e038a456a403fc4422888bcb89e2b5e02e774fc301c420841cec21610730e15a7bf12ac2084e421974f00f10ebbc38545307a7112b3121c15c38568a228f01f6293b157f01)))
(br 125
(k 7 11 0x37bf8340a9740a91c3bf95c3f8c44449050103a0a8d17c5c0a444146c354c794295c0706a3a3c83a9869081a15c6c313b0905f69b058104f291b838deb308c850694a780d330357e6c4402e529e022489e521aa606e60f9663ca985a9e20414f206021b46ec39a8f8a70109c3f0e5605a9a05872497bf8198097c5c293cc783323111e4026557c330105875759)
(br 153
(k 5 8 0x142434a24280e1afa0ba82a2432b8570903a22821ae607e1c095759)
(k 8 11 0xd732c80d41008b23e23e61e504ae15d647c4642f01dccb2ba0051f13b010025d3b7f0b3021256417897b9750c49013b691f402c0b985e13bf84e6225c748e23444ba5e0a761a1e4ece647ac8f2731e4ec055d4c0f90e2ec7845fc173bb495d647d09e24b495d3c4012b887291f525047d64cc0d0c404697d07935138681b0d009884f351384e12fe1a8f2122714b49d94e0fe8f95cab0489c8f357f23d0e496959532b))))))))

set_option maxHeartbeats 0 in
theorem closed4 : ClosedState (140 - 4) 279 (0x80040008100400000000000000000000000000000, 0x12492842490000000000000000000000000000000) :=
  (br 117
(br 131
(br 161
(br 113
(k 7 9 0x366218a0cfa4185f637575218a0db40d122070d009888b87068060c3897b2a2e0346c2fb3b458eddce84dddc584e0e85eec8f08bf8271d0d1b01d0bb7ccb8a74a97b87f39503afe6224e366884fb0a8e85e9e2cc44fd06c7fa0e210040e5e60bcc5c3217a62958b1da783b5)
(k 7 11 0x6d061920c5d1b5bd7d40e3763fe8b1b2709101055750c21458e8218308517760d3f8bca8fe459174e0d938e61466a4bb418290dcaad5fc8705cfe271cc28c90643836fe1bd3c370abea5d9fc9c30886ec1b7f95ad4d1b421dc60e747f0683d1d0350ebf772a419fcab0ab5f9ba154dd8325f411b51))
(br 98
(k 7 9 0xad0fe3f33e9e7a10e7eec2568586fe00dd8277d105fec5f17d0c4f0fd9ed0b2a681530c18020a8dbf8153310f6f62184ce7d94ab0014fb619fbb63194651fb195b4652150ebe821fc5f6d54ca8daa91b01fb1f2fd08c65fc565bb51)
(br 91
(k 7 10 0x51971042f727904c41741d46ee2cb51884f4d7f0340aa89343d41e93c7813aea898c8eec6f144ccbe823621465524da7d8c0463a4e3dbb1052e666d88262bea217db3cbb4f513c871fb17c8a3dbbeb09fe9e198fd87b767e2414d65)
(k 8 12 0x6c254c0ddd8434d0c545957c478ca1ee611661d346d32a88da12379b41237824f4431182a037752049045a8486836fe45853a6c26d421c788ea46eec26af89b76ca4eba0c90ec612b068b36da848123d106eea48b0060c41368af520269ed46c412d53594bec19daaac825dd4bfd8bb4503d09b520aec6cbb2fb293aa8665d9077ade2ec9eb46318f86d83970112e0b8047e0cd4199a99ea93b13d43e10e663eff6274d6549))))
(br 111
(br 129
(k 7 11 0x654d27288aa3b4084851078fe87a0f2703c241e83c9c125fbca048860a27e28f11889993cd886090a4e21d0861d270705d2e1f11330a491065274de767839e94e7c0104b789a088b41354878d819cdaa49c33a13b0a3428129ab)
(k 8 12 0x9d5624916558d878487a049bd56b10f2ad621a0ccab5100888029258aac0155b78789a088651008527a5a904a209330deab090f086330a4640222729bc81ab0f136916a0f97a1534330fea886f5899a08548b4444c27c444d4413588273e7a7284d9e01ff9f1fba15123dd0e1321e842d0ab9f24f12f43bfaa699938664a8be9a198a32a19ab4be9a222f92a834b42528bea213290264e098764d331f491b47a5f1449a664a81ff9f27132d3565))
(br 146
(br 187
(k 7 10 0xc8be1ecf95e3352085740213abc0141190673620d0845009982d873d4f9f4d03f8ba1d368c2189e02a63d05c9200c399cf81b1abf994d31ec6508fdc50998babe1e200908025d77510dc3bc3c985d1bc39267c07176b484219386611d09dc0153350434277411113)
(br 77
(k 7 12 0x1c4847122c9b4dbf8705cc387124616bc3cf8371e136369a22fe1e49f773d0bb1e2888af805c3c4ba494dbf3888f510bed6a9a9e266ca1887fc0d88eb8323ba898d843ae4ceb1d0646cc41b794fc5b4819870330ca79c3c58920c9849b0f261ddc4921e86e663b8cc3cf8e24f310c32ee1990d3c4440cb88675a10c7dc8a16a798653119072113)
(br 66
(k 6 9 0xa21387063412880e1909878b10e261a54413461a5441238a1c4e7dc440461ce2a245848ca69638f002a22b849d21113c6fc1d711321)
(k 8 13 0x478846910595843f30cead5e19866a2834213cc3c38a79ae91efe284f55c0baf81e7ad206c3d378701c844c212c4130f1b1a58406c3f66756af0cca2834217c66fe0db48331e8dab86e269e9e2bea07a84c2186a4120b5424187aff93fd345c6bbc9ae4da11b21cfe6e03352024204d170f8701f0e0dafbf879509eab81b5f22cf5a57d4653483604909d8a2af0483e6c5f078325141a14f5a3))))
(br 96
(br 156
(k 7 9 0xe87c83a8e25cc461831566283e551029651f7104c4328c8222614d6868359fff78293ffa311d860ea427adf8d661834d0349d1566e27bf04f561b763aeb44ad58033bca621c47ffdea38309)
(br 161
(k 8 11 0x176068d81a691920c3cda9383671ab06d045d91636bea950dc3630a2eec9eb6a423c188a1b7f4d0691d0d0a84e394b88976952eda40d1bcf0e534694a83f3472180d1b34c9a7882e7352262541543b4d38835f28476ec438357c32418640e2e868e8da880344c9cc4da3c8225e60993695bb27a90becda1f60bec9e2bea27d18d71f9d483ed574e3f9a49e0414e22713101069a4138beefcd7952dc23d71129cd6e571bb9d09)
(br 181
(k 7 12 0x46221e8a8221a8d24e3a1a03602698f11e7a34a180dbcc780a7cb19d6af008ca696309d5e260369c11154221a363719cf013271a9e956099a808655d94abc69630770db5328771101190dc1d111343a90666aaf09cf4652e82226bb430bec52029a2ed2a395397d81b0d4189d1b7f349380680674c5e42409824f2008bad2ee1c63c3c69c7f4185d09939887927651b51)
(k 7 9 0x8c6ca328c6095ff1707aca690cd447909a7002be279e93614a78a342663610ea427090ba4e290523665a151bb00488978c70e6604c4514038c95e261b84e36121a0d8dc9a190af1ec6093db1))))
(br 91
(br 161
(k 7 13 0xd51a544e068c8715f501a364e19a909c138da0aec13ca9b4951b7f4d13a6245dda547f04e9507bb09d2a1a36214e419974550a2ea98e8855d20aed7da54442df86185ad388c28b0715e3270e0381d073f32191c8a4281ce249c3afbd3843af3948a43ab11d0654149f9916827220cb8690bb3ffdb588c41e2c08a1da4a40742f0e0e08884070d191b2713)
(k 7 10 0x1c744c340daf02259c3a686f8763045140701c4c34cc0e868cb5a21eb40ca0cfa68fec67a1521bc5d34f48506a1d68693d630ca6d5301e21b65331ba5b84fba3e08c9e457406b584e3fe6776a27e208432908e6a32afe510c7b52026ca8600e851d9f0744cf5340c8a44c0e89a086b01c34cc2ff208325226cabb5121))
(br 81
(br 161
(br 169
(k 6 9 0x1a4a78b09062fea2fa9f9a084f0205f51d834110682450611d316920d16810ee199f5084bd9383310727c324c322f3679040b8381a611d69ab)
(k 7 12 0x3a1a22ef41c0d10614642920c66a42ed060e29ad0467f872d4830a329a1883ec1b45803a99ac462200b89882fbbf1ac168391eef5f8ed3ca8a70771839d01c5f65d863462200aedc6040860ca710bc87d8a70dea2e62022681fa8253c1c294ed218dd838179c19057a3a1a348421b0d22c8ba71ca5c411bd5e20fd7f5958519b509))
(k 7 10 0x105a293d008022943ad0d27a169e4873f9a4a4058c0cc449c06da968022bc78e4018b2543329da86bc8486aaf176863d0a405343d5f8413d8501d0c9ebcab833298e87a53070d13a4e8fed4b4065dcf46603c486193153790109004110e97982249411321))
(k 7 10 0x4314c32021de7cf405a3b3e7a2080a695e330195d35299e85e6474304492022613af262bb0826a169741c1f01830676614a9b2a885db8a88261c544ab408983de83b8842e277a1c546740454944332189bc8518f05c3443072a54902a208833170d13690f)))))))
(br 125
(br 147
(br 173
(k 7 13 0x6fbb21958318ce87b0fa9090317b9d18ed5e4592794c1f11d66ec4d4a344884b522443362cb7ebd96a03c496ab21bdbf4853c1ced421b9cedd96b0ea67780d1f39d01a3e64ded90f4b5a1e065daa4072c8bb1f32e8ccde423d90d4c0cb5084797b0850c0c640d5d9fc1b1ec86e6075a63a1)
(br 110
(k 6 9 0x16b1a633681b421d8480d214e28a420393a07428353c08856ed0a8a1e0349c8506cd807dd93da8b51866c15a208c280f1d0d9d7303)
(br 180
(k 7 12 0x9db3bb2f974017cacead5cc0eed4c732e887030e60776a646439746303e41dbc5683afa286d8910821030499966be1a5d8762fa141b36060484617e6c745f7103b32fc2217a8373c1d8f8d10e0e2906b1bdd0dad0f)
(k 7 11 0x3eec24332f8be1f20d03e1c0c1c43eec2687c38061b425d8030f8700c35b40d0be1b12590340901a2206e621866461986c496714530e607330febb8f5323045147f5901bcf04d8869d979622c4cc11532301c46afc48db621a2f86d1b75076d76d7f591f))))
(br 112
(br 91
(k 7 13 0xbb068075f1c40e8663151c426953d106f213dd506311b2256259051f00ab20d9f863a7026364e2f90e545451b884c05953d0d45d9387f46c068d815944d4f1f6b14409c4826428608c1a03a1c4ac465592f146e21304e54f42f9bdfc63bb3f2d48939898e7761fac4b227aecdb12ca3f8a18dc43cb2aec7c328f89c4e041cc42cb9e1ccc744cf0597)
(br 116
(k 6 10 0xa90903d9459f2fa36af23a80b521e6cc795327da9a830898461a0b02314c42789e7bc5318918a624d13b023de29a8281f7357965)
(k 8 11 0x343d1920d76654312ef20f610f6364385d3e0ff5c45fc1c4c66b4e18a6acaf60ab200d9d093d4b8d63a9947c7a18c122eaeb2068042567424f497430f4ae32421a8b54d650535a148654d06bfc682ac6da7e9e29e544e98a55e5020080e1763fefe64f01c540b68152b918f409ee827663fa98680a831b552fede034c5060e36827663ca993c04d429f160c1f8e2b68057b1ed06068149f14c46b3c83d1f714e13023db5829ba31d88126d7bc5356589)))
(br 162
(br 146
(k 6 10 0x13e02934bc77a8cbc53573bc6d26d1808b80d865fc05015b49a1b652f066da024486d5e3c1b6b984358264e1380db4bc098dab96e2dd7cdf4658cf8f82813b31fc0565b54d87)
(k 8 11 0xa31f9293c84f7a3750022e11c3946871529c0a28cbd0e371e3ca9492e6a61e9241f87b10df0e431e88715479cc7521ca4929e027e2cc7e8621c7c8c15450150e04a04148ff8dfa65982b28ab591abb698538d5d803a62a10c02a623cbc8326d9456cc15b4019b5fd0640a0c1c59c089b0314db6742fe6c05b53681a780881d3308b3238735017d307cd7f361300426bbb503734d89))
(br 167
(br 97
(k 7 11 0x342a2ee3fbd2a00aec1b46029bc1eea9176f66222002133b150f0bd1d152104c020d0f6620df1a17b3c5035acbc4e8c4447c4ed980e0287ba7474052b41d0b899bb1ba6419fd34c45624071be3c195357c440e8388d116f0ff436eba00e846f4f851d48d0885443121660e06ad46a7809ba08874042f888a65d1d070d3f)
(br 102
(k 7 10 0x79045946a32974260da10ea0e01831d71f19a079b150c4ec45cc01a755209d08a878298e9e813a9174263a2a422a5cc3db29d84688978230a0886a78117f0df1e3a99444bc0fe9a543d9788c2807110da13f)
(k 8 13 0x449a98a3ba183048c5112243f62b9e9a544fa1043ae50e28ec013fb5002bb8905dc4ce986f60c0fc7b7a3a0547f7a0e0114f903988a8fc8c11038fcbdce6c0c3d1088d02aed4c42760185e767eca022ca2a074443400c05423b150f0342a0349d15030904411038a30898978682f1d28c22622acb12004543f8083b4d2f1101c1f305c459434fc278183d0a81827430601ee3f9b036740c242b4a62406a5f6c7e098a88833a15d65216b)))
(br 177
(br 102
(br 116
(k 6 8 0x7e0fcfe7bc45a30ba0f718f13671a3152cc7e1774d923a2ed18687e0aa8809a913e742f03cd8085e3f5903a1fe3f014534fb2f0d11)
(k 7 11 0x150102e221a10e062a069f8788a0444c340d6d8f4bb2e8ba0d1c40f0e062a1e01c3c08c6869fd08260a8be1c5d03fc5d07f97888682a4504411130486d88020d3f04401438a8a2090d0f3b05e1f0bc3ebf60c9887a1f01e2a2192fa31741f099bc405319317ca6c385e0675c28eb8f835afe8297c3803cd15cf69a7e222b80284b28ae2f19878f59))
(k 8 11 0x164bc013f25c175d9d801db0047c32ac97e9c7889bb03c5c54079d8076cc54041545890874081ed86a69c9811876b2f062ca3eb20a0fe840e87e2efe014745ed635839d8d61ac4eec039f80e2f6b8d0bc0e2f121a399621275a2e7e7a0a53c2b978fc0ee62ec1336d9bf99a25da78977673602a7c48087a0045c4d81dd8a8fe7e1d984e626cda060f021e0be5fc7f170ca5e0444c3fcba92019aeb38100cdafe2cc5c5d056587594d))
(k 7 11 0x1b5a8d01b9e4d0987a1741c5ddd0d0b7cd2701c1baea27f421ea343abda8544791aa045d09836854c8d0373c9a174344ec4ec034fcfe4056987f1e2e86f79767952902a15d17742eb466b89e9b010bc0e8a5c8740e2b94cbc34188c862a940899188b991a9f0ba9a2c427261c6841ea4f158cf82c394a758f0d787132dcba0c84f5c8c8d3f1159))))))
(br 109
(br 177
(br 167
(br 166
(k 7 10 0xc30dba30539db82f4d3a4e4428be54e2e62e2b7a474826cda4ba599d35a022a17875661f880e027309468691a0693417c6af894827b04251a7e2234344eb5828272f4d01ce5efa404afe81e64d84e781e60a934fdc7f45cc4a6f7404138249b6617c68b22fad7311)
(br 196
(k 7 11 0x1ac0eae434eddc7d0f65ae69707b0fbd30fa81a364d3b064920c86b59782f148c5ac0d1b015b42f0be1537040994ae4099f89785eb90d2e20701ee42d2f7b2258253d25c936fac1011d22f077315)
(k 8 11 0x8f068dfbb002bf7b17150020d3b3981b1382013d20f103554ec3922a3c1a098f2c65fd68ac482f5f82b5ac6179a4c0de92a8e85aa52ab8b9bb8c13746bbf158906b2ec17302ad60ad682a0be4643474150be3dc45d11ee2d20d0c41fd3da797d19da984d398e6e22e17a4ac8215c4e6dc51a690a7269a8426e62e74874c1bf215c63c74bbacc1addfa54b7e3a4ed823a1a0ef9214a77e95595bf2f52e0992b1edb3997a8e85d1d2b4748083fbe92f6377a31507)))
(br 146
(br 92
(k 7 10 0xa52e85e7e8f02f2f93300888010be4bc2f326fd471e6083c43f00cbcbe44414608085a5efa006ccc119174902f42551469422288243f118e0d980f1050f4bf19170fc7636ba13cfa3ee6b2d87)
(k 7 13 0x3652b196e3f228b802923bdac2e1741e2a252974646c009a9de71092d07935011e4658e1c631b4fc569f8b8276d03d4325a920d40c1adecb69c0f50c93c3c9828f20f9c41f17c38127e0fc4026a092d0325e17b88fc6c14440521c9c3b1f495c5d301276c1056d2fc28824ec5e0a2054412e20143c54ac6371e00ad24e0120a7e024fc5c81492d73))
(br 155
(k 7 11 0x118d11ec60a056cc0293988d88f2f10f4a2a10e6ade06855e41c0b4d4662a0b5e4de5e22fa01d3401c7c2a225ae62ec540342a6ad6812d8910e4e2fe142a0fa480a950fc380e2f114d13c41e20a8350f4a0a8e31eba3784e62223602a87bd14805bd4fd0f51741c43ba8de92378c574ec050fa9bc0531116dc1)
(br 173
(k 7 11 0x7a81f056200a9b86713f08747d89d89b8216b987313de43887c10f521ce2ee38d8816868eafd0e174e5c41c641fc9a3c2a4796e0f8fdba82aba9a2e83c45d07148bae2720fc5d0e398a96d68731a4e6dc3a6245fd2ba5cddcbf178e3d20e2a0e2eeea0f105e3a71898f63)
(br 179
(k 7 10 0x3c9ab953fd36220b7a54a168380e14a68125a22e61b7947d350de310fde6c142d7303f711053a8b53c24fc6d0ba7235b68e56b2d350053b39015b481359684c48ad7b67876122b5ec2ea0e78ea123627e95af60ce78ea890284b693627e8fa96ee6c624844492f5d408e987f5fd43fc4da553c1bdd3c3e2eadb66294220a291869e73865b5d6dc6d5d4dc1)
(k 7 12 0x18c0e2a17730db39b72b456c41d9ca1c31848ac48ba0e4245717a94d37503d575345c31828aa5d4d87166122a976b4e939b18ae08448e4972d19350d65197e78d6749fc68393b03b62896b13750369fa368fde08ea2d0c452cd8c54c05174e42a846cc139fbae8dd89d8d63916c482ab165427111b0ba5e076dc105e072d73090d))))))
(br 167
(br 173
(br 166
(k 6 7 0x1dc4f031d8ba9a176dc5d8f510a37303e7d31e5e5ba4da58c0a614ba2e37cefba4983868e9778fad)
(br 156
(k 5 7 0x320d30cbb1f9f0702e4d8f0bd52e0e03acdf80983f485a2ca6b985d071905eb4ebd8f1d)
(k 8 11 0x30852192fd0635a6323c24ec39068c6ad150c63b1f120bf6b4ad2f0e9c4131462a8f2f34b1b991e518e65a2e5683a2e1a27ce97317224690f18f63017d1f49d97f12388742d2f73155313c5194f4877256ec541a308e41a2f120498a66bb2241e29f825d9e47fa1cf3e528f3311e9a0b67cde529e168e46f4fa6f4be85253af43ec14d68f346722f6844285d3dd4529a0a7152e5ae60e4f8ba711349d7315473a369631759)))
(br 169
(br 196
(k 7 12 0x27c47c5e060bcbb1503b30344d09dac0c74035dc1d1f6b6106cb33b0524227ecdf41f596ba91ac358685235afcd681f5d031acbcc390bf35ad6be7ba5687611b5f4e79a41d8d9123d8a485ad44c44289e0ef6231cc46892f19ee639be8a80e2300e4237bebb8fa2a3e97b5806bd8384e7b73972d)
(k 6 9 0x2c884216bad1644210b5a5c740fa2e76154f1750b45e168a8ee1cbc9df48533bb9964ad0647c2a42ba0d63596d6868ee168ee5e7de0bdadf45c369ac746b310741d6b2d1589))
(br 153
(k 7 12 0xd1e4e79f150236b2f0047c35005ac54441558c5c1a178757e2a2ab0c3e30c547415bf0701c0b48c522a2fc508cec45cc0707d4c65e1dc5e1ad601c340d11889dc4802230025e1f495905e855fd827a69ccbf7c2697a16845c1448d748d398ad5546a6978732f14c28882214c29d274d09cd7454288f8e6ba074be4addd294ee0e2a0bd7414d6f480edd118d0d3f)
(br 129
(br 181
(k 6 10 0x760fc777fa5fe0454a5d151fee8762b4ec42d61e60d934119ec529ed63fa4b84f033f04f6b7b0187b0517d87d9d848074d0223603cdfed36a47b6dc1)
(k 8 12 0x8d039ded89fb072f0053f6dd77002428f1ba06227ef6448ee4261844fc24311ed52521b2d534ad6dc11127f7771cc5993c4cd87e8913c41fa1210a24e707e823ba7e4e9e0d6524d1fd001cf94b58ec3597cadc0e7e4efa0a7142cd24aa9b6a4eb15b704cc211f8211f93ee88d2704bb8ad77076ee2b7bc227fd2108227e468e75aee62f61d80a52312d46c3d93ad5347b6dc15d))
(k 7 10 0x89151fb04151fb04fdc7ec9700c497b13c49227889c4674ec89169fa796a9d1a84e27bdad46abf65a8d4cc2782e187e0bfc14ec8367979123b398687dbb806076bfe1fb350fed406dfa0540f0c3db5a5c7b3b0fb5d)))))
(br 162
(br 173
(br 188
(k 6 8 0x35730fb1dc732c85e7f224e0fc7dd41c4ed4c2b9d986c43cd1875643c427e87f81f0be54747ec09d852bd6297189)
(k 7 11 0x7483becf8ad73588287252b985939d68fa5ab983c98596139cfb486f1f70b5fc749f86993bcac829461668c148361932240e2d5841f2d599f0147569a843ec5f8fb8260a0ffbc1f79512a3ee05a32f014c2d24e4aa7c590500b465e5ae62e4892238802232d890ab2a5a9c68c519796b9bb8e67fd3a6454c7fd1123f6b5388e67d2d3fb14a9e5dab97ea3e9910715))
(k 7 10 0x8f4396aaa00a480fdc797a1c438280c4801890bdcc87592d2243f510730fb6080a983f5100a4d6dc133bb1d473330a74a079ba8598733230399f99a48337d2983e7e2aa23e97e1f7305c051cc3c489b3521d34e62b8a5351f9f5901cd0ea8a3a91912449184f18724ac998077d03e5ae6590e46d15890113))
(br 132
(br 173
(br 197
(k 6 10 0x224aa797b4516277413c8ba0ef48981d04c1fa48910878a953c9c6f1f504f26a4483b7729f48891d570213b75226953c2403c5d54a9e2d5344f3b09c1)
(k 8 13 0x1cc741d7fd1c4711d3fb0fc215516a26441d0e62e1dfa4ae52a78e82eca8ebfe87d8e2388b85a8909c330fb5d1d3fb14c7e5d01ae65a0689f0f1323de11809910f83809c144c3847909ff43ec4d049fd8dd2111212a6c1911747c743053c3ccf27701825c67cc31c4ffa1f6039c4293881ea2907170870687ab58e9fd85214a088af2331fad244071f0ba891d0baee89109fd8898700e53e91d912713))
(k 7 11 0x55919d30476da0e2760a2d4487d8890704eba1daa8e65a3a1a0fdc9c89014ec3ec3b60b6912853046c295dced82439f82c883b829db04648c01cfc54a60b91aea39a2473170053b730ba77132212460480e23730761312039a1388c5701a3a3e8a079864190d0191173005193b8923091b6068103a2311411147d23753308a2275077896d090113))
(br 112
(br 197
(k 7 12 0x69655d2e09d447d449a8890d1644689112f0117d4d029121a0fa6a1a01770923a2cc384e03f666fa6a223ed65700535731c4865c4ca30b20a3ba5dcdc44fc49269f598701d73771f54d62449f41c347483859071d1d26a3a44e0c0f10971213d)
(br 187
(k 7 10 0xb12983e5ba7d130b2d6ea1127d133501112ba09dae841399be81a1382a674201e633c53513e1ea4efb9a3e94c2c80e42d6bf23d9f45903d48684a63a87042f6428854cc5085ae843599be8889a892642b982e1a01d0a42a200e423a87130b2e20020ab30e1f41c3471219f3d)
(k 7 12 0x893986912732309006133514c234f09330537b20624e61202048077d130733dd6839bfb93cf73a3f09bfd0fb12a9a09d2af75a131ec9d4f093fb002b8819349c7d7b0b23f4f04273ef770fd3e44964e7dea612138e7de0f901de9357d13913d)))
(k 7 11 0xa509c9a22144fdc62bb8214c199fd09644393bea8e68b2408047d2ca88890e1098ba8983a070f2a2134f10591fc9a3c599f0507e3f643da87f6e9a1e22681fe1b4a1c484c1109888213595d3d))))))
(br 129
(br 173
(br 162
(k 7 14 0x24486f60bc5ce91523da4459e7443614a7fb3e7c1c2f28c5a16b7990c3a2a0ec785527690bc0de1f736ea3609df54213e19484e0ecdbcbb84300cf25ef6095373254a60703cc2f574ca94c358185ee995071500e3b1f1209b1d752a8d8a41547c0e081f3932dc3482c9a2c053a5a4557497b98b80fb898f3f)
(br 169
(k 6 9 0x73246849c10e0e4f423e5a1081d27076443d1c5ab98e60b6d536fa0e5aa98731d21430150683c486d9e41c348b238a8780e179b3d3c1d952102e6203b781b5a6eb3c278b1d7337)
(br 155
(k 6 9 0x9e84fb822d01e2a03909425fb787cc153061e6e4487108fa398238878bf388a8a50f87a10c107a26fc545287c3cdaf8c11bdf6d4093e9123f1bc3a420613c41cee6f799b43)
(br 190
(k 7 12 0x3654de61f30133a1cc243ec072704efa0901a38b87e60875033f1b168f81cd145c1f8280e9b0f461c43c7e42839a4c38793304770f987c782de9305740fd1de6c2d1f30f155f11206f4bd86f7d61948773f8f1d4797b1bfd361217ba6c9dcd0c03d4520f121e412ee5317a2a0e8b4341dccbf5b852e624e1c931503e63adf0d071cd0e15450f37)
(k 8 11 0x2d6444e1f2d1f4a65f874850c0704e0f120fa83a717f10d60f9e426e03873b54a87cb401e1e24426e2d4219b030a76a3acdbe82240e6c9e270710e1a1a68e61c6753c13cd8271d26e45f51c0fb2782d03b50bdc9c10ed9cd1f368603e71e3bc38791e7121371cc891097e7173433ac314abd936e626c0d03126f3e2756a9e7300f919b274271d48bea382d1f8f99bc43a6cdaf8f61ec876d1e73430873b01a0624398ba3d0e1e1020f7e03d1f2a3a712137ef09)))))
(br 181
(br 167
(br 85
(k 7 10 0x3e9cc7d39cd8a8420446df5acab085ec3fa093f1e42ff07d58132ff0780d8d0f3cab7ad0f37b036fa3fa61831a36f901e622a34f522c234e0151e5424ec6e8021e6da07f554920f7d00a0f1b09c1)
(k 8 12 0x3fb6a13c7f53a062acf61fdb57907f49f860d7123b60d5b68e50fe81876f20763fa064586b151f8184da84f13c0dac791e4243ef0c35c48ec3f2540676f631e0b697f84f55be8977b791138225f75edb4151f83f3fbee82a3f2ff02a92891b99831151f87d58793b3982a1e6ccec7e5fe0547e0bba4b8547e1ef60aa5c473b1f8fe8181bb501e37561d86c9a01a020a890bc415070f6b03099b))
(k 8 12 0xe6c646168798f470e6c64612238736323c12a41203fb3f523e3c9f42e1d9f6446dc105c1f60f2773b22128e4e89b893987d82f896d0e33a23e24e61f61207d89f4787dc08898f6dc1630107e9d0900c1fb136073a3f2038043ec090180601a047ec0304ce8fc89b030487d8e801826d4bfc811f107d4f3520480ace8fdec0e6e451c470479b03b30f68ec1ad20c8ec18d157360ad484af83601cb81379408a54f245665fea92acb9a59b0315370f))
(br 189
(br 61
(br 167
(k 7 11 0x8c5e0f81381ee8a8383b093cbb82a0a888127977890075be40f74547300bb908030fd1e4310eea425dc1356822ada915a13311d150f30c063522236124f88422db823c8c16d8d1b4f2a20d8481e23745644b708f38e6010fcc2bba0f1d033f)
(k 7 12 0x517573004188fdc3ec826d51c108ae6034fc03150f6080128c481281c100307150f4d01b41a8e0b6af8a201146840aa283e024202a8a4e0087d8032717e5fedd0087d8e83f85008564412207422a3f5f0f0a23604636a2da81c14708c236eba804a2c4812e6665583fc04b890226ee04a04a52cdbe4dd8d03150f37))
(br 85
(k 7 13 0x86213b44802430ec84018917c86e6fe63162421909122390d98a8228051c6e049e50c84e6ee2f8da867ef6036793a8fa8d08ab5f1b881370627686ee2451c16818e2a203d68e366be28c2276861d9b8a88e08a19f8786d1b43f028e41836da0c4a70c8315a31111b0943c1)
(k 7 11 0xd0c240487d81e6f8604812130f60c087b1ecfcec0efd286f71203e36a382da14426f23050c240a8fc372187e878181b5101f1b6ff0983e13dd75a101e6e0847ec53bbd83d8287863d8a3423d90887120f71a1ef759ea1511bc16d27)))
(br 85
(br 221
(k 8 11 0x1183f0e77e2ac60a8fa463ea26087ec6288f808753f1865249092028575c14307509df47d443e8faea3e0207c4477730223e42862606b1b0d02d15ab3783be8155101e6950fa68b4062445024043181c55440e8442d3a838a8fd0dcd7c0097e8151f501c2a5fb222b4bf8d098a9b861839d80208c6e09867e099f5862e4028d1109818aa19560450fae317730cfc2fc440c11b314a6b11510a44307ad155f0f)
(br 205
(k 7 10 0x2fd29d58260a291a63124de3e1ddf57d44305047c26025f57c043f2dc54071dc04131701c2a8f0451e03228e2b4262a6e1bf7247d99455aee05ecd5a093f37c12047956f66ad155f0f)
(k 8 12 0xc10469115318737d37803bfc9397c44c7c15115cc11034bf17ba4541df57d4409a3912c1631f4ea3ba0b047c035de240d35c3a0efabe02034ec5e1f04c54269d81f0aaf89f882646220a81789938385fe4e93bbb98151321154be079b79f83e0111a1e6df82864e87e4e1e45c138b9fd89d171f90fc0315914703156ace1c1aee239f822b3045442dad155f009bc9da05dcdc1559803151318782089f87193158d430f)))
(br 205
(k 8 12 0x70f0261e0cc843680beb043300878e8a2010043e451c3f06d0133c163012130f370ea0989007151f80be81a95204893a845b4046d40a2e08a24e92f02121ebe073dd5f7517f042876c5f8f070091d3773330735f750fc442054dcc6e66636e0a28661f1258c22c480e0dc78311b11c15f5106ce6a10267419ce8099d17156451c01c4e5c18898a9b85587e8189103a16184f969a6c0c068e9c42d07099d5f0f27)
(k 8 12 0x2883f038180eda86398db820d18c06838fc73118d4302f06cdbea8af8e6232285f0fbea885a16889861e66d860e3ea6d8622e60a8e62312186ee1f0721431309d9b790630450dce6c0c2110e8b12da1185c511f1457c39cd807236d437d330e6dfe2897b886265a84c7b9b790268637c32d4218ded5865ee06e43b59710c544c2365cdc0547415b708c6a187e155f9b030f))))))
(br 113
(br 173
(br 61
(br 147
(k 7 11 0x785ee1f12f12e90e3d8d6a44ff811303242078768939978974347b1a899881a978c7835fc458eea403834ed3c3f10868c726aea21c4f7d04dcc1c2ec3ac86e8e868df0a388744c8427c2946488e8684f5fd67c386f0a81f6c7b91130f03)
(br 132
(k 7 12 0xeee6c10506c7603271a41a3d9080d05019a4ec03a788d20e86bb94c42834740fd2035dd75cc13068070f10fcb4bebc812a3b6a363b0d032361307b1d1b0d410eda435c14ec5e8eb99b6014f030f1020a01ee0abd1d1f802078703890ee3f72716a368b3749e4e075463e6719d1f923d0c51b781e07871975)
(k 7 11 0x872e828061e0a8070f1221e8c2a0d09d747323d64faf24e8320f9030f1b1d4190d006ba47baa680609bc8428f04dcd748f751b4304ed203e5a42617a8b2b11920c1c6de44a8aa3e24896091e7eeac63c817478bb0e060a00c3cf210ba8d7a90b20fbf9d4a829d89fe2bfd05e4038fc90c2119757d47)))
(br 85
(br 88
(k 8 13 0x72398a88419394bf43ea10988728310bc9ce7dc3903d122a3eb041e1a1c46484e71fa0e4e62e8714c5457211df220711efce61b4a398c421798f001cfb6f5005dc390f4490a3d899b84f832d13a0fb530793a0fb4f04e26faf2fe2459cc29f483ce62a211c8373110de410a267ce61b9886e4379bff8f02a212fd305133e730dc5a620082686f2fe20ed065fa60a267ce61b8b4c443799f70fe83e5085133e1f53983b37169880239a1bcc7eb7c8431b23cd2c64706c76722dcf)
(br 115
(k 5 6 0x29e44f830e4830e4fffbc39870729e73a33b)
(br 169
(k 6 11 0x2f17903d741ff43b5f65e21bee9beddc0f10c6f4e3b9e49d7dc13b190c21c3d40d0f1b374f102d77271dca6861e644884e6438823b1d0f39)
(k 7 11 0x164e6a71ccd27277b245aad1468c7cc23c1a7ffde0685724d116582bb0e398b29fa53a3bf10c8e1046d167201d3ce65a1c83a3f8b18c47c90c65ea518ba31cc9e5a3e623df88e03c6c0f8b3c9c89e732defb5042732d22c426e1cc5c2ac61a4ffc694f93922c422b9a5cc39b49c8e6318a88469399ffaf31468b630bb067f01dd4dc4f39968ea69396f971))))
(br 79
(k 7 11 0xca791cc13eb19827d3907e9e27a8e53fd9e06ded827d3baa81bc13eba83f439c8780b804de07217b1dc3f6e601b3c1fd9d21c1a7e9e5adfe085ec1bc1086bfe036829579914ebe879409c98c0d2d7327)
(br 115
(k 7 10 0x3581bdb146f72fa083b9500c62e61f60ea9a02b1af8ea8604cc4ea099bc0cdd3c031ed041fd3d87d875433180681391d443f587f4317b03374f6ff07607da79c9623dbad3cdc7c444b05152a06e39dd037310cc601a04e41d4c47cc8713374f27)
(br 103
(k 7 11 0x4f6ff1a49c5f601fb1fe2f7299381fb2faf981fb0fb13e9b7f88916815bfc032093c7bb887d2793898d20d1a41b4a0541a3e65f62449e27c7e938981563084dc72e2009a41a0547ccbec370558c72e21f49e4e273ff5e62dda41a2b4357e5f61b8fa4f27134ff)
(br 88
(br 243
(k 6 11 0xbfe410dcfcc3f53e3fca62f701fb1fe2f70bdcc4b70df5c86fe168bdc39a7912217b225f477c38043dbc0dbc4c16fadc41a7968f881b8798043ec014f1a904109b86b4f2d036ff)
(k 7 11 0x193d1fe2f713c9c4f17b8c62d531f1054421b8b434168681a431fa1ba263dbfc3d81a3fc5ee03f4a6bfe14d3cfcc5ee3ca09386e2d17b8c62d531f12241fa1f32997e218847ceffc0fd0d43cc0207a087b2d1ecdc0e3f40f313c0482168dc0e7ddbfdbe429df8a63f1f30021f64f0182d10819a5bc403278f8b782d214840c35279122d036ff138422d1f19f70bdc448b40dbfc2d1f16f3cf))
(k 7 10 0x13c3d8d8ec3ec4f33dec0c16a78f88070d349381d46c3ec82356ff01a3a478568c7cc0794c3fc068799d50efcbec0ec629e0fb3ff13c1f6274f91bfc4f37f8063121cd2764e7fe2789edfe13c0c9d3e43907fe762a21af39ff006d64f23fc5ee1f61b8f88f61f89a876314f0e5044f921c5abe62fb0fb6ff07f4f3b0e504d331276f971)))))))
(br 181
(br 61
(br 167
(k 6 9 0x398f20e054bc6d47b398187d1503c5e36a0e80f3f4f01c540da40739876d206cc43b06ba2e43a0a11ceda5063b9be4f24f311e43a4d25c073f4f03012a48b1dcbf21d113113)
(k 7 11 0x132fda88ba1e9a0df356ba09afd91e2e86d88d80c818086a1b0d15c3f035900c47864343f01057d0f2270313a025721c4c15691226a1b34832021a0a768e34a1c592893a02f20063d0f12119d28f01496310a3340c04460a0144ea2015d00c1db4a8811c140e74041f9008cc321af207e02060cab80e1b1203f1bb50d348d202c3a5c1b428a80e0d3f030f39))
(br 85
(k 8 12 0x7866d40f8d5ad574ae5a8d44cab5a89e33a020084c6097d84e0437ba7c802fe66a00ce81ca883c7e401910cdaafd81705cc67ee4e0091c51118058c723f21c91c772744e1e6c1230e43c9d01913f300547014e4ec056dc3072953b254fcc28c0b06d43b9db0452945dcfccc1b52547c4bc48510dfc59690c4f2730d0f30fcd6810e4867620d0f05740280aee7631c08867e0150f0404190721e6190d02e8f6301570fb)
(br 77
(k 7 11 0xc037d1a469b17b20c624b8fc0f0c070e276d217ec672a5f9c4fcc3f46f91f987c4bc40ed8236fe0d9cc343890ceda43cc11389b40e742187dc036f73f06dac7d9707f706d4538ec6c0fc5441e76d217cc79fa077318606134f81)
(br 69
(k 6 10 0x12a40a753c3c890125c5957191029a6d5f0da817d1e47969029da38d20ca3d6487231122e7d0b917d18b9831e9f0501630449ada8681907d80ab89e109da24fa06014ec3b0f6939)
(k 8 12 0x3d818869e087124abc8187d89e002c65fd30fb8100666c30ec3ec7f01bdb68790fb079807c883f41e61f67e6112ee1f61a83ede404014fd026b1fb01e7ee19cd112550787daf871054abc81ce81fb018b98c4f2380f00968b802c61cd1272078045cfdc3ec3eb045cc144b1b6835231cc34448b48f6c7d60803409cc48082a3f2387ec1390f911dc55571f65d82322e93c4f00e25ac7f348e61a7ec143b5)))))
(br 189
(br 177
(k 8 12 0x18239b049cb1078020f893984f83020bc2a3f3b0020f81890341ef746dd40aa2a547c4589bdd4bff05b41bc48aeb239889571fbf9d98ae2bc48aeb237434866e809fbd83b0b8dc54850d9f87d485c82868370db100d8e8681c541b3f0f01485390bcdc2f078fc07a080c1131071b7321c2a0d23c3c400d987e1e2e03454de2421c6d5c07d181e227eb23681fb378a0b14912bd581741811bc19b)
(br 161
(k 8 14 0x730c8131fac8da34939da3936a9007705066c6cf2191fb16a5fea90fb06c260d869a41fcd819391206c547e1ed04eaee7601c5a8d8e8681d0f71faa5d705b4e40fb0fd836a07e1fa09bbb06d4c16d270fc07e8a88318bd9061f6ee76084c5078352007ab3b7701fa6283c100e62188e8a811478e934b9153f9b43073810ff1b52e0df357363886c7f95a93b1375702ee0d91f120e46c4d818c654ec03731537)
(k 7 10 0x3991c2bc49cc136ea364601c1390fc591bf4fdec00c49cddc311f80a313fa0ea7050c2ca3866721651c89396d1641dc75528a722d19224e6232c9b842178422af62c833120eea4319b73774313)))
(br 197
(br 161
(k 7 10 0xd3a1a6747c4753480e26469243681afc3cd81a438990e1a68c69a97521c4cec07ecdaa43e9ec9c9d3dcda382f79b26e1cd7a93941771f47609a785a16da8fadb6d1f104c13349d8133710e06729f372e0e61c6d1d50c10f36a91b413985c1)
(br 177
(k 7 11 0x4544b047d6080db13eb047cc596f9d36c58be9780275c16d30459b884f3eac4bd823e73a2ca2417d8beb05b49c03844ec59dd1640e0368c45f4892cd655c00c482608ab82282e63c9d411130b55d65dea40d01a220fd07901112f3bbe8377715c45cc0980cec0d578921c26771ba065e3cabac80257c19b)
(k 8 14 0x60c2a181a1366d11bf332fc17a6888385b0e460882208cdb9839bf08c48c639c10122457b51127d2f6d0e208838df48acc39785958bd90efac321ed5dc9c45838770100c1c440467ccc1bf7a2c0d110701cfa17d880e01772f71d1de8b0dcae2f111e4bdc1ce91b92401918065ee2266016f25c117700e769737310dc77110e6243759879b224b203845f4ae02e3f2117105a5f72704654720e4489acff59870236e6fb0177a913)))
(br 205
(br 85
(k 7 11 0x73438501e6438d0d004010397886011502a0ab9a1805dc4c1ecbc440177034031203cc7b4f12f59004110d0043e5f475218e61a0443404fd7c012f826010e40706afa085f0f901c4c03025b954be0380826e276ee0ee028782068075f1c81ea93178517c04fc011d4027f63a8043ec0d00d68be4fb8e614df0d17c06e40f55b834390713150f)
(br 69
(k 7 11 0x6838019108a0db13e939127b36ec44480beb68dc4c09ca8269e01c4d0a01066262e42806451c915a80634834ee743f1f4540dc16d39007139700e262a6e1e13c04016e803671227ac8154500e1ea1b6206805f4008a82e7e0a8fc3bdb6d00c620ace81a69009fcd8d2010040e1b021e01b3a76834090a0d00a1e75016dc15f)
(k 8 11 0xe70a860fc6c0e730d1a41a60c09827b6d01b3a228e61abfe1f2619f4eb39cd9ec0c6b07ca1459691f431c13986a08c13e9edb47d1146f12ff8de0cebaaf873111ec9e2890c67363b8ee5fe5ee3a1b8e64f2cceef686622d114451f71441c730d811317c10ee454035f690b9331501ec417551deb9410540d7c341fa05f440f287f7ae60fc3e4060fd7d053c23c2e11415fc18502a5e2074543440a79022d7707130f)))
(k 7 10 0xa8b2ee34c881a6903e26bbbb6ba9c82a6e084540393bb81f222cb181a2310e07770f3902a1e6e261cd4475279f40789005111b16b9868224487d8772e48e7e221a2ac62ea2d07011d5d64115dcc2ba7ec7ac88506a083177750221a07010f5f))))))
(br 105
(br 173
(br 162
(k 8 13 0x2c448979623f03ba80287dbb86d5c3baf8071b23ce8531b015dc3ec063c3ab9875773e83807132ba98a8533f722c3f0507d43f05734f125c132777077a31f877a31faf99784f103116eeea3ee2cc189fd730bfb7c89e20fba0c1c7e225fc8934dcdd473137704c0fb57537f127cea14e740439a989f38b84e04eb273771fb11e0f1b1027a3175904f27173f050fc8f590e23f1f920694aae6365894cb23f2394a1fbd94ce43b81c5354dfdaffb4c3fa13277d69)
(br 169
(k 7 11 0x840c9ce6d0c3990fae97b535d2f42812d00efa5901a151fb0178793068549c3c153bcc22e0c9041e3a428e1c514868913c44521bba240fda0be83886a609c1c228fd88a4ee242438323f65b85a2e03ade1c0705e44749c3ce42dc54ecb20deef0e171bc543c388542f7e42409bc15ad0842a48868eb987e621bd8d5063d8439e13c59880f3f33d8d40c9b750737)
(br 155
(k 6 10 0x153490a421d8215d3acd94220d48ba019b5f11e7e531750a423e362148407b887e1cb41640f930520e2e1c3edf8a80e85214701e7d10da86943dab798219b1d5f485531f39)
(br 190
(k 7 11 0x1ba78a7a840166d1c4ded84f4a6e1e0dc863fa1b8de36a1bcd9a847218ba146e4ea64d97a362d1d4070d3726c15069da3e789e2b1114862ff7709c0d208e8867e2d1f30bec37b561b786e436187237b50dcec3921cdc87aea60623f1f1b01a5e239819d4dc03a29ccdbd80f751be41e61f1cbd819079a99ce1e07cad4eaee4e3a872f61a4e6bfecf27e50c21e11c14fc7573b7a9)
(k 8 11 0x210854ca104f6aa65a07f54d1214dfc484e42789090ea66e108421b4310c3e272d0ea426e0eebfae6891d484e6a40b473377ba130c452381d37c2a1cde6c3c2142a3ccfe16a78078708614dd4c0f983e6068f908388c21034dc23038d81a0390a3df82b838479b85210bc020f88e3e60e14d7c4862390df868e81f1b03cb28e2d87cf021b501d28a6861c810a2d28051d047711df4470f750e41b7fd508362d830dc722d217ba919)))))
(br 161
(br 197
(k 8 12 0x27362281ea51c13144f73609ba462d7a9391a4ad17c74d1108386839950dc920dc0e34035feb08a062f0e588363707131b413270f76a3da08f6ea038730e2736106f627b511d044323ba8721cb88730e2752ee760180184c7f4f7b60fdb513a6d0304cdaba5fe05a47a14e9b76c475aa743f47c40300c38b7d8e322276a0f626eedb6d2733c3723a94db13a18188ea25e8268a697b9b97)
(br 181
(k 7 12 0x41b3a6947136066901c4d0c4704e06be04cdc69470ff812d43e25104f0210c7f4f6279b06f7e00b887e89b7b08f366f11fd11cbfc4f27db030724e6d1b82286272e0fdd1d22238b85d5101af8488744c1d0c598188f0a0381e722b713371514abe5a80d1c69433f)
(br 189
(k 7 10 0x4ed49ce4be2888a061c8986147810ff069270b90a1391472140d8d03d939dc9899c8ad3b4377091a1244ed1c49c697ea219a4c4ce4288d845ad175f0260e862a14b22725f01a368e0463415ad433f)
(k 8 13 0xa22890e0628b7f87e80d8d1a544469c8dc0e6c1ec363422c3834d206da5aa040776e341d0b99cb9260b80e3a662a0b8dc86ee261b90e0d5f05f8706c68bf5a368dc862613c08475f417708f2200a957c867e09847913682ebe3e2388268f2617d455a2189838ad4866a9138855f1b8853f2dc56a4694290b9e2127b911c1537034b185270fc0d008a87f6f535a3692e3d8a9b8077711c862b5205cccdb2dd26ee0e24c5c170e998471d071527131f3))))
(br 169
(br 197
(k 8 13 0x5682354b78b4450e0e6211f1b1144daa515dce407c45f41d212ca3a08e617037170e2386c340798d889563517f842371f100c75209ccd96a4fb60d8750d9168f521e61aca87b549a51c03a8a290ce41ed84633618da8395121d493bb80d0700d615f9ad0845d0d248e806cd87b80ede13904eb52139888a1c7cec59238b55cab1a87c421399f49c34beb6886169a8a25fe11d447c684010227247511f44e39bda18da47359b97)
(k 8 10 0x7d440eacced0c752187982ca380a081da2ed87d35204da9e6607c845f0fbea881fd71ce5c1d3b432711427330082a0876c157727431f306c1b5f2396e721c998739b0765fe0e8b49ddd0d7403cdb4d42707e4e46d8fe83cc5bd9b6c9d7c6b8798473f1271f510031d3b2cc1f8cd8e8fe96a2ff548798398aeb8e72e2d4c552764e8600207360547f45fea2219026f560f8b44d8fb680530cda39a876b503e6b361b944513581273353))
(k 7 11 0x10db44300cce6c07c3544035209ccc2c81a7e4e863e6398360095a861647f36a2dfaf63a8399b51b30731f5100e3f9b43a15d0af122bac8222bc4966845f0682e1b2f4b95ecc13ba88e829700e1a3efa32076570d00ccc18cee74da31cd809a83f870fc0eb9c1c33011f0d01a7673155153))))
(br 153
(br 85
(k 7 10 0x7988684395004011f903ed747e0c41e0801470f07ef6008780c80c1e0a1e1800cd9cc2387d4473864450c4c140d04f9c08cd9cc650421b689b27608d8020450f9c0d088c9abf8474126c9b0739938470504c9c1f2d35037d)
(br 97
(k 8 12 0x1689a1b04c1166dc23609646c1b27df41dd400c720eea0357f04430370403704b206adcfc6c06f6c341dd49c7cc41e080d21c5b3efa10a871b75c1270396b178021b3b7501d120eb462181978039d1f117d12407a0c28040d938e5d7066c640bfded0c1e44821cd8d9fba8318301a150041af75a1882a7ff478cdc685f6438621a3a4d8c455446f05740de226035103ea235017d0011f3da341b510d01b468783c153)
(k 6 9 0x8efa4d8be26ea61828cdbe9d49c7ccc30ea3e6132701f860181a11438dba84d6323887111b7d9b190275a82707d864e66c6dd447c35d)))
(br 131
(k 6 10 0x138c8423b0286e0c5f57501c01548b92b228d01d22a21a2e80456aec18beaea861766c8320d7d52a971f113af80c8d8bd1b318500eae8da886826d446d755210a879b1b197539)
(k 8 15 0x59ab4547e0c50eee324d9367e1d85a3dcd9cbbae8519fcecdd73a78a8fea45489e4e2a09c150a7e14c03270be77dd7387f6a4542ea19fd68d2278867e1cbb8efcf5209ddc451b85ea8736ba1ec0d4e3411e1d4c279884f2ebbc3938761d93c56a44c13ff6e5c1db4bb8ce183e2270264685a27ce4e37447e76fa9394dea62a10eb406a98fdf9421a9b79f83a9cb79ca1a5eec49dddf41dae92e20c8e5fe06a65588ebea5581d4806893e83481af9d80d034f2781)))))))))

set_option maxHeartbeats 0 in
theorem closed5 : ClosedState (140 - 4) 279 (0x2000040008100480000000000000000000000000000, 0x92492842490000000000000000000000000000000) :=
  (br 116
(br 132
(br 113
(k 7 12 0xf7a932423025b32437bb284608979387b8184a037b8bde9f8280b9fdea9d05e403d3ddbc7b551bdcbe7582f7a867e072a02a04056507fca1fde811050f7034d01ee6f54a098a3f50f6540c414a805c518a0aae6384506a49744891b8ca2547c405a95fb9110c6e5fe10e246f8a179a40f705113b)
(k 8 11 0x2181fd6f757208186f75717acf3141251d8113f55ab24538e3924e632e0a15b75031740882d499e3f20ad92e683eed700f7036493c081fb6129c231787be4a087ed709c5e53a2a0ca83aeb9e83a8bff1c23520fdb0a0e883d7b5590475d4ba9dbc816190625e0ecbc8c3117ced14179d85ba83d9dba80875e50581d214503f05032683f2f039c4c49cf45087a9e9a2da84943f50a549a029882e9f956458a07b889dbd92e03dc1542952684f3d313f274365))
(br 107
(k 8 12 0x3e21058a0b520c417b8bed546208d4a0e898e5488862e8d4ca828486120934c5310565014821f9045cc6029d50c228e9344d54b945cc64bb150d94638b98c05189fe8050fdbb7a41178514e0a679024e625393504443f20ba8780fc7dc141f9aaa0ca8138fb9045cc4256c1734813aa4f745d4952549530ad8fbb5c1430ad83f9530e781d8b17a7e1f9aaca8482e6308afe60fd101745a795a94179)
(br 147
(k 6 11 0xb9ba3a632e6ec0938270f00eee81a2c9cf41ea786e9e8193859cb93ada1dd8270f219d640939ebc82783c0cf41f12d9d80b02120f502f207f147600e4e6203aacb89a27815b4b)
(k 7 13 0x2a84b291562f1403d294b3cb087e8d1bf38aa92ad105fa217d3c58ea08aa16c3c765c2f3483d29053f0965230b2416044a9847dc0a0f49c122a1780f72f8b30a48756501105651149c2449089661fb044eb6e7e96be2787d5527024ca37b88ab814ada582703458a6ec138a77805a94981c44ec0ea960f0312c850f295b04e06050921461750f6271f711653f434d))))
(br 109
(br 167
(br 166
(k 7 11 0x521f51ec52763aa68724d02e721490834fffbc1aca47fc293b0a46b1cbd82e383daa975122a42909d66b0d1d2c755449cca8720d5e82ec749aa81b12358949aeac21fe82505eb0a4a1251f50620e0969cbc052339084149da7a8e43494b08231fd08fac520fffac5e61f77b056b0fe6b050ecfa3fb87ddeca44ffa10d61f77b274d11)
(br 111
(k 5 9 0x1ed54358fe822de0e5c52db58fe8c508b5bdaa94808b5c6831c172fd9129553d27)
(k 8 12 0x22de2cf7554308121ee220462f6b116f38c69b355009111d533b0d64d11079772de783ad22ab21e5ec509ecc4de52184a414b5bd86b14bdaf9ee8460708c7429ad00e520f94c8c441ae7f1c4fb588ee83d888c7075f93102e460708c0e236608c45bc231def2f31ac4a0fb8e5ec13818fd48f3c841487b3931c501272760e822de14a5422aa0441a52c2035841786f78f62911316b89)))
(br 107
(k 6 9 0x52405a6ba87e2b0a45622adb093c842b2dac802dfef9c0b5b19017550b0141a7e0b909ed086129184c4010347a4e005b42455073b67e16450589)
(br 132
(k 7 10 0x8cba1186554ec6d819b40ff6c8e54088c82c1a6d919dc48896b1d9b658a0a283b1bd076c321609e7e9a0bd0e166d86424ec8dd45d1f5542690877412443ef676ea16c3dc89d8483e48b7ba08624f127a114f222c4a087e5507b6d9517cda77121210a24395ecbc2fbda28be6d093b7501)
(k 7 9 0x12c0222008a8ea1fab352c359d84868059dba8767d010113f7d0ea5f2113b4b4d03459224b21232268836e0d1843b4d0ed121a3296064541a2c8fd34551f939e809c50a6443b75015b4412c8ec493f4d01631247d3d949e4214fce84fa0fca4f220c8555ec3f135f45536cf63e424e7a09326116110b420fd243f117d4d068821ed54022e2a87b55291f214b2b))))
(br 81
(br 161
(br 117
(br 164
(k 5 7 0x5ef80fd9336d963a191e8383a0e81fb27c63d01)
(br 186
(k 6 11 0x18f72108fc8dea1f99309a5f2309a23fd8b932c5be431520c843111ad03139450597a6918c991615834fb0d3726d1ff032770e72eac1f98bfc079c6590cfcc43ab6f0fd)
(k 7 12 0x2dc2e11710461c0f902a874fb0547ff7d3e41110c21a990fbe1c47b27971ea38a1c225eb6e38c2ffe70fd05c1772110102c6597ac98931fb17fd5916833f36f6103f421ad0ff88bdf451270e6f8ab4883ab22c936110a0b7e38b321ad82bce419ce860b0f487e793b702e727388a2962cb0442af6428bfc931fbab6f19)))
(br 93
(k 7 12 0x36897208ea1c7e812702401a0a5c7ecda0fc1f56498cb939c897065047ec4e6d472f46b752086155ac61c5b8faaacfd020a4a2049c12408547a408c76c1c096f3718e07150887e776b1d8226f2f40a7e319702ad26f0de3253075743)
(k 7 12 0x373c9b43082e7e86409b97f8622503cd6edf2ec13b66e7a1b86e25090dc4af2234862a3f07e846f3bdbba05b6a440a390ec66382a87e7390547e860f4f2c20fd0c6e631c97a8d637318e71c972082a393d19b708746f381711199740817cb05e35be7a8a25c823a559e5630e3f40881043b67a6e39310727)))
(br 117
(k 6 8 0x427a1f887a42509482f2128fe31432711091213d0f4de866e2d8c24505b78943083504f48305864210d0149)
(k 8 12 0x431240513506249412adba8837501893909e9b8192707a4f1201ba846378c9ba1dd882251567397fa18954c0ff677d63db6ba9ae4b5204b1a82812710c7b3703f631939672824e6b90494f5e41f829348e00a7712790f31232721f87e721fb193847224e47c43d8047b753ba90fc9d7c35d48624e13bc87eea0016b005340c767e3189430953fe905b3f05110fd24135a35281058925034860696408cc41c7b6f213d3709)))
(br 144
(br 161
(k 8 11 0x5b05d260edb43f6b11076da36822b6d62a861f8ec6d0fc9e2c0709d8425b69d86b1840be98463b69d868774140a5c0496c648676221f476da1dbc805a11dad8aa381d3182e9e629c9e4e2c1497eae447418e8ab17ff39bc6463ad8b7ce862a05cfb56810ec00dcb0ad868615b1579c8503b78ab0fd431ae8ba12e4870397a82d845c53c588647611d112b1e4975b00f1656128ac13a08ade5842349db4560165d6df45b158bfc476d3b39)
(k 8 11 0x2d822be216564a0b652128b6527e568605256160a56cc66d043291106863298b2b3f4b05641010f27202a38480d630451d2c0d074545d2a8a4fc5f88fc6aa16048f20915bd8bb6b2911433b0e456104ac04270a414d5aa9584ef286029115b6b082926d1249d8c038689720a28b6810d11471548b1122c550d292b4b7d04a0125996011d11464ac8e094491900c5b182715c581d5d2a9e454314586b6129114359))
(br 158
(br 111
(k 6 9 0xf2860f1e506a40f135056cbb3c9e82721d358c0bdca450a4b905b4814b88a3a584e26dd8ab3dda81f7a96412b)
(br 161
(k 7 9 0xf230ad916778b7ba424b8ec450c0bc586117184770f26c60840c0a6888316057904a81615b10c056d3b4700c761db68638749cf5e44bd088212abb08ed6ce48b3d92a4d2f62e847b3695641113b2b)
(k 8 12 0x560f819112b4b0e48b2b0ac942c25904ac1702a381a0257fc14e416db4be0147c4b632120451d2c5762760f86b2f30f6ba79dd4300a761d48276f2721ecbcca1412b0ac05a100fa0e8bcb0816308b8123a068171c050043444ed1c841e41c22864591692c63c807213b18476b68e22d7492458895ac91621b590e432fa683e3d87dac4d3b408873182a0b68308ed161bf2e5505e42a8181381a68160435829d849c82c50414248b792589)))
(br 88
(br 179
(k 7 10 0x21a91f61c3b3ebc8867b2c8722b239d896238ad05f4440724396c255904bf6761f96439217b0daf6ab0ad05f55421a683d81849c87b0fd348296629ec25b6240b8e44b636d2d40bab1b5ecac36a5aa43ed5958210adc8c207115b430f)
(br 193
(k 7 9 0x420b2b07636c49186eb2121c8dc7b2b3d0ac3fa090ac32f68643887894d087133e1b908029fa384256370a43705a14650c452c5b0e464a925cd6b6865492eb66e1b90c1ca08eea4210fda596db420dfcd928217f8fa3f7563f96282837b2b0f)
(br 207
(k 7 13 0x2b284b24a014190d059d8371e4767247121bac848164778eaa3c9f87ea65fe3e9e4124e0ff427dab2b052767da94304f7610684ac590dcec0f881c4848fa139b8ac4a0ee83127d39793d027297d06e427388bd82b7b0aa3f7b0aca4ffd3cc3f0fc441ebe86852423ee08954641591c6e7631c487acd7d874b)
(br 200
(k 7 10 0x37091284a0dcec391bc4849184a161298c7e158e41d37213d08407aaf8859a2296088842b6100a293b09df6a43c8a485126205624e70c50a42ba7380a9e6138fb84ab6227e861f86e18a18563a421591ac66e9b81f71ac0eb67e862a058744b049b8971df783b9e7d16ce2e73f43113748609390f)
(k 8 12 0x595942592506eb21b9d839238909142ba8907c4a1095aa8126e158e44af27a09f03890920cac0cbd93eab29bb07e19eb1547e462912bc912148957ec277f33d98a183f174383f173361c0b2261d34be421be8c7133e0a432862238c446e1a1ec7c3a430a4dc852c09e6aa3f8b1c8b818e3a1874311721086aa3f086aa1dbf418c454308fb94e6218f4a1444192f48e3a07e9ea3434370b815daa697c87a8d0d08e3a631505c32220ec24b14739870f)))))
(br 74
(br 179
(k 6 8 0x218ac4945a7c15bd8aac835ad9b50c1f154886b64a2d9cc48434d1c91c0f149583d87f5352c4b416d7d)
(k 8 12 0x8517134be4214ae1c310ac86f22f261b8ac3418ad82bd1793910c9317ca7e1c438748f4e2ab23a8567a06a584b5b3c8b656863c92eb616ee4da8517f9587d08293ca184355034dd2c6d0963a172b10e0d4b370550cab3c9c87be82192c62d61a438873e438aa689a16c3cc4e624891d42cb23d0294d05693267e962247e2e065f47915d0873121686238ac3e9856c569a3690c6e5385b610b2b930b28937150db525086b43615b0f2c27d2b390f6f))
(k 6 10 0x9496056c27b212ac2b4b7d5511cb2159567b6d3b09656477d4916dd405c2ab68607e96b72561edf43bd496c5676da1e0214d4b6d3449a3b0989))))))))

set_option maxHeartbeats 3000000 in
theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1.H1 := by
  intro c hc hs ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl
  · let fixed : List (Nat × Bool) := [(128, true), (150, true), (135, true), (143, false), (130, false), (138, false), (148, false), (124, false), (118, true), (154, false), (160, false), (157, false), (145, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x42008100400000000000000000000000000000, 0x12410840410000000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal hs ha) (by rw [hbits]; exact closed0)
  · let fixed : List (Nat × Bool) := [(128, true), (150, true), (135, true), (143, false), (130, false), (138, false), (148, false), (124, false), (118, true), (154, false), (160, false), (157, false), (145, false), (133, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x4000a100400000000000000000000000000000, 0x12412840410000000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal hs ha) (by rw [hbits]; exact closed1)
  · let fixed : List (Nat × Bool) := [(128, true), (150, true), (135, true), (143, false), (130, false), (138, false), (148, false), (124, false), (118, true), (154, false), (160, false), (157, false), (145, false), (133, false), (151, true)]
    have hbits : (mask true fixed, mask false fixed) = (0xc0008100400000000000000000000000000000, 0x12412842410000000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal hs ha) (by rw [hbits]; exact closed2)
  · let fixed : List (Nat × Bool) := [(128, true), (150, true), (135, true), (143, false), (130, false), (138, false), (148, false), (124, false), (118, true), (154, false), (160, false), (157, false), (145, false), (133, false), (151, false), (127, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x40008180400000000000000000000000000000, 0x12492842410000000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal hs ha) (by rw [hbits]; exact closed3)
  · let fixed : List (Nat × Bool) := [(128, true), (150, true), (135, true), (143, false), (130, false), (138, false), (148, false), (124, false), (118, true), (154, false), (160, false), (157, false), (145, false), (133, false), (151, false), (127, false), (163, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x80040008100400000000000000000000000000000, 0x12492842490000000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal hs ha) (by rw [hbits]; exact closed4)
  · let fixed : List (Nat × Bool) := [(128, true), (150, true), (135, true), (143, false), (130, false), (138, false), (148, false), (124, false), (118, true), (154, false), (160, false), (157, false), (145, false), (133, false), (151, false), (127, false), (163, false), (169, true), (115, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x2000040008100480000000000000000000000000000, 0x92492842490000000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal hs ha) (by rw [hbits]; exact closed5)

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1.H1 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1.result

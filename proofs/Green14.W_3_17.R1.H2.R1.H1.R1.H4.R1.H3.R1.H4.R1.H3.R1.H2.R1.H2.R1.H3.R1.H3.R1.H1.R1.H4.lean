import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
-- Credit: @bigdegenenergy
/-!
Green 14, W(3,17). Exclude 5 prescribed colorings on cells 0..278.
The initial masks encode precisely the positions in the hypothesis.
Each round reflects only the cells within distance 3 of the center.
When several splits qualify, prefer the interval from 85 through 193.
The branching certificates have 79705 leaves before up to 8 automatic splits.
A leaf consumes one zero bit. A node consumes a one, a seven- or eleven-bit pivot, then
its red and blue subtrees (low bit first). Blocks have at most 166 leaves.

Checker and soundness adapted from @bigdegenenergy, Apache-2.0:
proofs/Green14.W_3_17.R1.H2.R1.H1.R1.H4.R1.H3.R1.H4.R1.H3.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H4.R1.H3.lean
at 8f2290c13ec0dd27234bae7203073cf96614d209, based on the Green14.W_3_15
propagation checker by Michael Siebert. This proof uses a new table of split positions.
The red-triple pass uses the padding to defer masking until all differences have been checked.
-/

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4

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
def choices : Nat := 0xb83e000a8543e120c0cc1c2b050dbf04afd1404210f80e04c22fe1005830f9110683a33108bc581e133b9e8247b88e061f173c04e2d7b385d4fb788c5f4ef1b0c8543c71bb1e4297a8e474e56f3cc6eeb360c06ae66f8fd8eed232a056406e0edd234223a17ee71c205b6457114090856c109283e2b939ae414233936da6812d26c666234b2951eb50e67f29a49bacb6b33486892a9259ee43d129b2544ba79a6d133a7122d54c9edc0c3262f8b46327b21405f2c348fa7e3b2dc8e564e974dca25799170b955a1968ba26a7d4668481d154b15d9795c652e314e251651dd06bc379854266523017aad369d4d2c93e180e06b2dac960c129298e4a73130966b65aaa5889a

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
theorem closed0 : ClosedState (140 - 4) 279 (0x200000000000040008500000000000000000000000000000000, 0x1008040001108800000108040201008000200000000000000) :=
  (br 66
(br 96
(br 188
(br 92
(k 7 12 0x61185060fb5d060e4e00fae4e5100faebdaf2d1561583939083c95f08e102c44ae3cc7095de856c20f804c7c7b66d8013195e387d1413f4471c3e04cf8983130a9de4de02e7cc2d5630c5aa098067c5400e093fb34809b401189b40769274fd0ffc07276dcf93e3ff61112f)
(k 8 14 0xbc110ff6481e6421785e1b4bc443fc0f99b58c2a6b8883e66d5f70443e60f3472d04c5f9237e9b484fc46f1d8451f30b42f216d1109021f08446fd872f0d77f31958c2a72f0fca2b39b605844dbe10498ade5e1fe009b43181f5c9c019f01c45635109c038451c05d42f804db3e468254601112f0019736876e127d7af2d36c5e3aa28079f01f5cc24e42f21cc02560087eb942b51914e65f0855e01f5cac9c17d81cad5e02138fc53ec2f21fd7cc22bcecfe11011bbf))
(br 180
(k 8 13 0x8a17de812aa6797e4f0f11e68c9c049785e42da6d8317f088241f922825e4be9c5513d4cf2e0b8997e17db02cda048268e775e37956767f0ec140e1c4ed1c55b140a5a51112109cda13a38da0e57ae076be553684275052d012225e2fc225621024bc05751b421051745364d93b364420a11544552b1788edea87e2750441e22f84c3d51c5fbf0732b451ccbde61c6d09c7ec6d1147cc5c117287cd1c1272df9961f0245c7fe9e04e3f7e451476c4b95c3856451ff80f46092f7961)
(br 196
(k 8 13 0x1453e51c444f438bf3b5abb876b50eefc14bf6f730271f8a7ca04270f15f704e1e3ba1384daea70025e03c4bc9c26229e0280bc64529c9efc545a8457dc11dd01e222b5471d0118d047a45c1780822269e22b6d422f84e1c6d0988ee81082f189e8b7e36154026d2d13d143bdb17c03958bc04216d1bc76288389cf836b7814b43bdb2293e4f13d70bc0b4e0ea025f08554da5a15945140b109b4bc1f3278176c17a78426d9f131109)
(br 148
(k 7 11 0xc27e221cc21eab5171853c30dabc81843d4c5e5a4b51b444e63085e23ba3a43984871fd84221fd848d11dd1948d116f31fb01151131b4b4612f045145c2f099b6c2e34f1b0db36378175c6d11056511153985143fb08a34e11db09)
(br 176
(k 7 11 0x2f5e87fe05610745f63ff0285e8ada4685c0577874244c010bd845f0bef408e7b080509130bdc6033e0bf55360b8ffd85cc0bd84fc417b082a273e6a82e3ff6173dd36d3ee3002228a0397a011104754bc260067cdb179f88ffd84fdd3c2f8045c9f4dbc8021200df897638166cbf048120baa0288a2906452fcb579e38775)
(k 7 13 0x10fba05f3e9e279506113ca9fb80a770aeeb487457029d43f13aee8482fd07e805451d8b824b42fdbf1157e168768af336a700a5fa376fd6af30e1082b054d986fc0387e484a22b0765a5f99cae6d4e17b0bc938072b719142600e4e56211157ae3db9b1b2092fa701519d8cb4bf541f0bca22e3ff614f73))))))
(br 180
(br 105
(br 104
(k 7 13 0xef67889921f88bfc4e7511395ff74318ed644f319815fc34a09d42f3a80ac7ba229e1d88592014edfc31858ec9a211a504451c0f98151496089ff6c241cc7f9465ba86626b98fa7df9ca8105fe3608b68f918753b2890c3f95cd107e110d3cc26839b9c23b731f79)
(k 8 14 0x814785eea2f784432f4f0dd5436c084e9e02b3c09678628e6e27750d29e03b6d1c12aa0bfd541f889806aa274f2f41f639b896aa27751544f1e3e22201eae90fb683e227028f011708f94411432709c262197b788b53150c9c3160c0e1e221a38879e263e29e348fe2088878b7427878a387612ab2600ae6ea558140e27ac80bb24724c0a122383a77d14188e0e03ed88aaea8274091a3c0387c4c708447c1143274fd706f1e22ba8d5475587))
(br 114
(k 8 11 0x1ae46118463e26482447af5e0bfc7c42ff235106c870f888e09d7af35e44db1b64c24f3c6c7c4093687cc093f9d7511706c9da3d78863c1f103a9ad90283c7746cc083f61e28e4996e96d90284aa8db51084230fca8c980e06c8607c9fd93ec7cbc3181f1c9303e283f2450f8ba88f88e50f8220e43ae9e0223e674b3c6c5cc93f847740fcc781f9e907e4733b0f5172ac1751718fa79ca4b0764355b8c7c0f5174f4719c0fca7a48176fa7a891849a78b8da1b1f0961)
(br 87
(k 8 15 0x278f1af5e2ddb64436c98db4ed751231ae7f2bd3685e4e9e0ecb4439dec82208ea978fe111d8bc1f94d259b485542f0319bcb89caa5a210c6c52d638c6a28a04a04271f12f111147972854be9c732aeaa1dd410b6c8ace2287e5c29207e46d3bdbe325c791f0b87f21dbc8760b1b3691a88a7790881c08aac7c6c2304b786d11d57297992230ee6e123b98c33071101c5e17794b61)
(k 8 13 0xaf1475d0f1e0880fc993a88d727af17a783e04f27024f25f5ebc2042d066e1be4daedb2209c44279309f5d448c26a188e0913d53f54095bb546db383e5ae775e378447608a596eab03a69b40a420fe45c8e0ef647f2930f98481f1116a98a1f934f51551545e4183b41c0cb9c226a0cdc7c42268bc47679bc88e119d8ec5451f20dbe0c47d9c4f518a88831f21e292d8f2e3e22207c5546fb5f8768e79e38708a226c8e69a760eda45e4d05d575))))
(br 144
(br 90
(k 6 8 0x4f12d8406e76977ed9af09e9631877793b0ec44e37fdb5103bc7ab0b7756731ced2c7f5113c0a791f921)
(br 114
(k 6 11 0x36220a86e7d3c6cebd780a875562f1f1102a9fae0247c414f9f2101f3116b8373e2e3f844410dcfa7a881707d3c6c3a27a089f4f0961)
(k 7 11 0x51278112f10aa849117502f113fa4b0806c6fae9f518f0555e4f86911275117a78761104504516a81447279db9841471d13e7607cd44422212044112fd691dc0a1703a380a1f303849baa83e0d80c37018498e2890e5c0325c2497691f1f1110746e125e49e360316e6e030ec440e133e19edc763c81be31f11f8708a8d63134ec3a1b0a80a3b09d5752d)))
(br 72
(br 196
(k 7 13 0x5fe2604c655513b8c8305b8dfcd3d40881c3ec6f03a69aa177626b8c2aea858221f6bb44d90b3bc716aab0e5610227225506c0b154f2f03cc0a6f04c4e3fa43b578c6bb784b2db76a8580955098dc9e273baf0bc6e0ba3d3e17f80e36154f1307425dbb94dc03b552dca0509550141e64f2721)
(br 164
(k 7 11 0x231a26469183bcf1e4461ea4982b1f7707c1e3584108fa4493af35cb7910f9195e2291cd8072d579ca5e4b022071ff12c0a3ee42aa03e6fe6470edca3ffba3ff8ef1a4700a575f70b87a97e87dc7925f7b08482709ebc433625c5f222b26ebc8c93038455e2197822dd239261242aa07fd9e47dd2fc467ee0fc8ac962f2fd6169)
(k 7 11 0x21553943ac2042aa32f6d84262f09022aa2c84585a53c3c8e9c2111db49382487f87d84468987fe9f61004108be4d3e2607c5e7f29f61dd4f1b1baaa38c5efec209ebc796169044930897abc11dd779ca2591655dec2120450e56af3941f10be0cdae31f611b1f3)))
(br 216
(br 188
(k 8 15 0x9c060d808de593f87a8fe111d0a8370a9082a2c8ae4d07372d00c3a15115f703a735903a5ac61506c3a1511dd06e114b185b4240ecb544672b0ad370e1781115eae3b03b7a82207152d0116e072d370679b08968849dd47189d5e1fe2b6179027510debe3c01de4966e0ade49e6c3705602272dcaf0737790d8024d9ba5ba8432b0ecfe36c37e0b2e6762c809dbcecd66358c220e16f0ec86167ee4e6ba9c2b6107e476099b73790bc2f7305e161107e4112b0727036fe1113154f)
(br 196
(k 8 12 0x27c9d84dd55a9b24d3b7713447d5134ec1468a7cb78d14f901611750129c4f112700b4f81131509f2e64f8989c4f91b68e8a217234110f103c422078abafb8afba078a39091a2c95c3c48d171a2b25bab8510f1075f73442ab7dd00f02b507cc0e1e28e5a2880eea5787992efcdc028edd425ba8084b7537368174b4f8b703b28142e9e0852c4b0ff01daa565fe0ef643b08a58141dec8223b4b36814bfc3b0edb40b3e02c0a2e074f2d550bfc110281c110397f9ae28a7e8ba789e519f1309)
(br 164
(k 8 15 0x8730897360fcb455c570ed34754d84338b455c9a2e5fa1353dc3b2b936a57dc874dee9ae21c396a0f98f8cda39682b0ac9e6c688f884b9bbd7512c5e05d2e6c56c2f203ccaf288ade4b74b9b30df846ba9682b9687ab3c118d03b0f567a34b422de62e4995c2bba96847749b038eb0e258bd85e43b0073c15b0c6df8d8af3f9085020daa2df29f17131ae0297fa7cb44b02a7c8554050842e96c2039de362dc0e5af20529cbf3388497179b4b7509)
(br 148
(k 6 8 0x2d0f31b2a2163090ed49b309c41628888e81680ba9843fb0ee8ea08b08b8e6288991a1143d5fc8d11614f1b)
(br 176
(k 8 11 0x19b0980a07f808f23ac2015d50f897b9af4279bf81405cf38c423281534763ceeb983b02832337f0f501e34fdd84151ccec15039ce341db98482a730cb3e28b7cc9ee83fb081c3d49303c69fb89a780ef081408a7afc9b79cfbd02b653745754bd871c2ca0e824ec091d82cdb98a19f088977196c38791187acd9c6718b848083b51718bc4ba5cd83b730bc044b1787e412ca05490424f651dcec837f13c42221ff8ccaf2052b6175)
(br 184
(br 124
(k 6 9 0x510b1d83b596d0295e2126cb43cc8f1ae5a6b95a79d41d95b085a2b00fc2a20b6bc563ba89dcdbc80fc90db8b28615884ee593b4d)
(k 8 12 0x760be4d6ed510ced64b50edb20ffa69e6a4ab6aadc0f5469de8bb96e16ea8294ed5150de15e12bc42610f3014ee02a6eaad4131e4b2c276194613b770edbc3b6a8284e080a3442d5cd1079886163b593c81187a87fcf3a25b8c2760a3574476b29a7ee0a81eade53adc86160aadc861e6154b41fe08c1eab237abc80a1ddd9b5384b15ac856f2c276168b296319ba77b22c8b43cc23158b41418ced642b770ac5a0a9baa25cc2761dbc8760a0ede4b705dd0975))
(k 4 6 0x4c2a80a1713094f00b2a1d27)))))))
(br 228
(br 188
(br 92
(k 6 9 0x1b558f20fc204c6d3cc2d16436767931b98693b04ea243111fc1e6159455e7600caedb4517888d808e608808e1070ac5e224e08b5c019f1315)
(k 7 12 0x751b188442a268c21e66d5f70b4731bac85ac9109881e6de0088a38de1b0dc02d21384c021ea398c47f1b004442bba1b9cc2abee1680f301394dd64e507998896de0acdc02228e3e22a98408a5ba8483181cb54457cdc388a271584e1fec223412e61442a07995c6c0e112d010225a2127757906e279b0dc4e210dc035f1e115cc4e12c44111b017500e312b7282b011b61bf))
(br 196
(k 7 11 0x4427ca541f9d13b09baa3b051a2473b11d35dc0f31db7b98572cca80113b495c44078a8dd44e130bc112709a7b88a89e179143b26b989e28cf899b48c39a2df8d8028edd5cc26d4e7611750113db4109b444215b828da3688b7aa94e1101c3b114f08456519f1309)
(br 176
(br 92
(k 7 12 0x2688979142288a6cfe48dbd05ee3d51166dcc178388a2f114d808fe0501c7f1d844f2fe62af3ccf74b9b7a9b6118f97f95956af01c03b7362ad140c9df08bdc65581cfe2f0fcb287fb08519f0767f1f014fe02c20ac3f2ca01042b207aab80a9a4609070af1a091113)
(k 8 13 0x368066c2638cac2637c8bec261fec23bc251e47c380f51dedf29f0917130423e21701de48dbf03d41317c982f0fca7995cbf4e65f887bc25849f092838f40b08c22125ebe6c4bb09027e29fbafb233704c0043fc7c41217611f3007e103fc772b81cad940ac25f807795fc6857e1328760a479e1e476d226de7a4268ef3c05e923054f23b8d1940a3b09730b17906445a45fa4abcbf4fd8d17e23611e44736872fc1c3d4110788248153dd8542070f5090175))
(br 184
(br 92
(k 7 11 0x466217b8b8412268243b5a814de8e079b84120fae0142a274e0ec3b77384123b6f0ff18d6a3b0ed7a833381e7c4ac31028b2dea26c23784e3ff4338edcdd00bc64507e40ac2122fb877b1cf29fa4313b8151dbd46136afda4ee6cbf3a461473ff3643b598d156174d134bc8c15b28c2760509d5)
(k 8 14 0x3f42e10f222ff231b45c4c1343c7954215f89722cf891cd8079814ec9a8e4dbc879649d97e9a259e5ca423fe11afda5842b289847cc554d80755309085115cdbc8c37e03ccda3e5123270ec016c43102a39dcd87615875381e63c87d8f22300a687702bc82702cd846c28e761889b118f8afceda487154f911d92d907c48c05bfa30ec3b1ff51da8621db78142426968ee2bd90bf6fc1687992e9a461bd2db20509d575))
(k 7 11 0xde1102aa8054b6d91584240ec224ed23684c3e613263085c8730ee8552d10a38568730bc8a39b1455f1e61bf1ae912896926178387f842619b184620503d576472683959195e210932b814f92e459b2301ea2e728160403a8cf8989f2d27c855457038bdca1f30211ff07abb8420e9605610937)))))
(br 240
(br 36
(br 188
(k 7 13 0xc20d8087887f610987a93e6100c619302c9e6d5018e8547c57dc088b2110175002b2315508422c2188442a27ba0ec2293131385111014706d9f2d1084cea10b0848023713986fc2bc5ada3781c36262c9bc0e4f260ed64360f8a25a308bd0c512711014f)
(k 8 12 0x9184269fba01f9688643fd840e8158411017504c3f10067c1f17c9b0a7ee8d8dd6901fec20221fec3ba3624d542287fb0848f99261116b0ed509c4474489d445aa2a002ebba4f5f8d84b751448a017552c0102926070b2d096ca0b0290aa89f5505aaae34f6d0a33e2612065f887dd21cd1075f75f80e46063090fba00e6cc37e4098457cb89cc33646d20460448abc42473603e72677839680e42aa6e83d442ef610937))
(k 8 14 0x9ed24e1843d42f2280387a9fbb081ea02ea361d40f5170a22674a341eac29e360960e935525584247cc17eafe34110515901d3422c6d101cc48c0c4fde6cc37ed224c0f1a499843d424dc00ed3a26e150e800ba89e2627110dd6b0ed52fd2d51c6d0dc4b01751aa96394deb70b368ecb46d329ca6e05215527c112ff13090301e20f575096aa61098224e8e309d424930b40449858b2218bc4405fcc016f50449d3c270044e9e0089dd41b61bf41))
(k 8 12 0xc2d22708d3608d5cd559357753c8711c42236ccd9bbaaeae6187a411cf022d54f00222d575047361d8194f110ff61dd1b10f5e511cc36ea3e61d57dc51476488e42187746c130965faef610917e5fa88866c2d088bf44096a39c645bf7503fd85a4dc0084d4427899090e07c60442c913af12ce3371786e731cd3d14239693d7e02ea13c09215fcd89e2606eadc6005657e09af0ff6141))))))))
(br 176
(br 162
(k 8 12 0xbc1f9724ba89e21e5c8128a28225eea0029e3e2008bc2ff1fbd408075a9b9acea2ec21fe0dc5c1fb9bc08173d28cf9ce0f537d89f3d0130424931fb8fd85e510ff4f1307ee730089a1c519f19eee013711402823b914029e2584080cb9684bb14b47c575145759b114e617809b40117914bd0995e0881c325e029e7ee0e6267627c4c7e43f9ccbcea8a13e7a26579683f3b62347ee225e02821dceb9e3f76b25)
(br 182
(br 114
(k 7 12 0x9b2fd19476e6934f83f20ec0b3a7f24b8867f2028b97e93a019f0141f93b734fc103f361466e7c2fd49c091a17e87a85fa731f7173713e3a0ed3dcf9c08bffba49f068219f2ff3a45c1717f82e9e9f254f90ffc2520c7ca22e1445cbfc288bcf8ca07d8882e769f8217fa053e4f1b24f33b250f103)
(br 119
(k 7 10 0x37fa5c5c3fdd42b0229e9f490f0ac811ac6e1f3170ff610733d1fd5c0aea0f40ae63a8ef38ee05008511f7733719637fc189a213697f906511775039b07e29f0105dcc41809cdd4d6308447cc211ea846d110325)
(k 7 13 0x78170fe12d2586f94f968494b750c1039b4fa7f83e605f040c95b441ba851bf4ff0da0125002ffad119ca283174ff0040a370881bcdc185cedd4b421a7f8921d92405d50ed0e6dd52e5c3d017731fc9d49f826b01c0a17ec687dc1e26e3f9f3df98eaf4b8054bcd83fc5c0ff3d4b6103fc0ff610a22e9fe0440508e1a487ec8107ec7c925a1e0081e2111252f)))
(br 122
(k 8 13 0xaf2d2583e561d9b6fea20de6c1d814430127c3eca56af4f27f84127f8092de89635d06ea561d8ee2227f945fd7c9343844ae27f9d4a29a0fc9443cdc2512c56ea12a7f80cb8411267c3c029ccdc21107565655a8cfcd80141a0928009e959453c41c0883ab0a3063f21fe2503b3fc19e8ff2e059b75451ca256702e4a7a07f8ebae13ef47fe3e418965cac1283fc5d44088ca9b56134ecca3f21d82876017f4961)
(br 232
(br 92
(br 196
(k 6 9 0x21c176aa1cbc4ff17915cc3a93fcb487345224ff0b88978d10d07ec3c5140441b1494431f104542871fb0953f27fd0953ce7ccb6fa6c114f51713)
(br 154
(k 6 11 0x21d36b27f08e08d27f284169a113f7a915c1f95595d26b20beac446127f8225effa22c886fe02c34447cc2c9d81ea157f0861536c94fdc168f92486250f11141)
(k 7 11 0x5e451fc8826087cf3ef4be0563e25bd0955702176117c8a3f95e8b2558890efec20565a3e432889b7d8111955d262b8cc310d7f0165e2a03f2163bd118b99fb82215044e207e86bf8fe117719415aad943d4654d57065590fb1db9e08be610224b7a0b97a4a263e71a092220d02aae59732f2281fb8897a5d7c249fba7cc4d2ad64ae7f274190d11c11568a837a41a7c3e513f90f)))
(br 82
(k 7 13 0xa22884524b50e614d89f0f5468986d2044e7c0c0f9444c648443fd846502914052d438ee050c807d28d11251f304400cda58228a08936d508a2936d508cb96ba8df62f4c21ea0d3ff045271a184ed56050f0443e020983ef9e0d185a4770280a23d23ba4e3402dea17bd20f5069ff8e13b49846341daf995c2050f07c07046886b3cc92b87a8b2118d3725c1f113034ff)
(k 7 9 0x6f99b0492f6f90f26cd10ff2081fe9b1f36126c1fe1783700c0cb96ba87f5583e666783d5dc97039b4ff03c260f55f0227c031f2d0f0fc584dc2bc4e6ce54091ee3ff1f611f310c0f9f25c26611f4ff1fb)))
(br 242
(br 92
(k 8 12 0x5f5e82ec20ef64074d03f20e1fb8a81f9651db9ac82a0fc8ad955c131785f0e0acbc260e709145e82ff1a1940a3bd91dc0e054d0769e6e107e5940a02a2ac96a65104555c1304c8a8236c7a260e8701fe3e5124b0bfb7d87605015346502ab8451532815642f0fc53f7a17cb8fe5fc3c1dcec0a02eca680aae0683d405708ecbfccf194de3b8db30ee6c82b207a87a2f870388627996845c115417f01)
(k 7 11 0x1c0a573f802871243e7c3f10fe1fec2184fc495ac493084c4fbb8066cdc514381fe9b611b4653f93a8d1113438228a4a3e6044bc1243cce2208cb96808cbcda580a570f5646d30bf81a0cf488a2ba87fe64b447f8d1f0143c11185fc0a763f8fc87f4b9283d3b1f014ff0153f104585ac0f3707a260f9f26cc93943e22c23e61fc82e0f9f4ff1fb))
(br 167
(k 7 10 0x8a424e9d9045f03fd867d42082642bd1f71a41a7eedf62744d072be78be0847dc347cc069797c076115d14fdc0d3097d063497068fe40d33f041512cf988a837a15d9f824103f4927eebe1e33d1a251f313fc0fd268ec1e4a7ee4689a6d87ce85ee169c10b49fe334ae8adb254101)
(k 7 11 0x3c20508293bd099d8163bc935ca243344078d01c060c13179848a4209a1d264eb09d90e0749878026136d265e4089f25bd07a2a0bf87620bf876e60763ef3a06b9d3dd9eee070cf7739978048d1393094153493029948a25c8b5232e88cae13f30f0d18d655aa4d34651a27ee2a70c985845154157)))))))
(br 154
(br 96
(br 188
(k 7 11 0x1b2b31b69f3608ab29ebf631145e29c3f27a0390cb4e1219785bc83d1785e0ef22a0865af2bf0bc2d3d15a79b6b26d9025a09c272ba39785ee1db4f0325ef215df838562d0b45e8602cb41f2f070911)
(k 7 11 0x19cb45c12079df85a795fba83b472c8246f17abf473b6f50dfc20916413093bc1016f2058ed64fdd3c3c858247cdcc03cc767ab21102c87591a25e688ae449fe178b9b653b44bda4453c058edcd1c00e9e1f32d0b45fb26c87ccf5bc1e89922e101f5cb48a0a10cbca91d45c3e6d1039680ad913110903))
(br 131
(k 7 11 0xc68e5abf3c8712d2695cfe1e8bde43727f9c2d1f305a9e4b03096f09a5a63abc7a2f790b0acfe399ce12372d7724c0fb84a744b158bda4dc1fc5e12158bc1c308bc1dbd60479038247dcdb17b4a08d212dd4692b4703e65a07ed3cbc754b090311)
(br 166
(k 6 9 0x3bc11e40f31de0ba83e9fee62c9cc60a8c8da45728c3f70be8c3c4674dc4ff01e20dc127fa78184bbf05aeaf20220f824ff4f41)
(br 151
(k 6 11 0x1f903cc1f90b059db17579d9e8ea0f49e239b01c3f21ff02024140359494b0144d20a58415723934736f2c8143cc772c9d9061b9040675106052c03208dc411bc0806419f910b2d)
(br 161
(k 7 11 0x399044ff090ea04a7fb9904bdc091cddc7320ac87a82b596900f147591b22212061e4220a39b7803110c26e2581b78481ebab98d16db49b95e8213cb496db139140d652420c7c1e01ba968830ba7f88c08c185c4cf44f6788204904b420a793c1994ae7ce70472d773495e2d093702b079d42cdb592d03fcb35e823a93c8e1692caf13090381)
(k 7 10 0x1b8243fa4d07ccab1781e4d2d372f70f3c21ccb43cc3d41781e5a6e73a54267c0b8881f64d4713db24d090324c471348d7e168bde4222c81f76096a68684b0f503e61eb46e703c1eb82258fb849b817058891c4b1d49e5a1067a5fe4f13090381))))))
(br 187
(br 188
(k 7 11 0x3a8bec46d4f3091cad9e137c9845d503cc8a4685a780f31f9355151d7ec600fc2bf22280c138189424bcc4f03ee124a0bd3cabc7437285888069d1bc3d403475f82d6387ccda1ea031b47dc24dc2d13e1bc096ba9841f922cd8090241d444504a1898369680e5e3fa9c4c24e11f90fe1f970b7a292bc82b27fb98e65e370941f9044ad3c9c15a7a28452507e48a2b4f1315)
(br 196
(k 7 12 0x2736885dc055ab9816e71c4421168ce822d220d3fcb71fb0f1370dc271b9f98d52f6ca1c2c547304484734d1cc13950543c42c08b5b68711a536a415d116fce1e26e46089263588ea93e43688926161e2b505a0fc90db816860f994edaa26e8e2294e1636c99943f338534dade095b43f3095b6c40f9b94bf4e50387885888435be382d551f3369b80893e49a212dd53841107250509)
(br 164
(k 7 12 0x13a093843f29a268f3c21ea20d22119d03d42604689a38e42a70fc80fcb45364433689087a165b6e05609c70b009c7ab2103ccf255a9c243d50c0f51b4f2d63789ab168838336f0cda20f3e36c08e16f3441c3d67470a9c3d4a71f709012bf11d5b84db5f81fa474ed2a20799a2118788d1230f59d15)
(br 180
(k 7 13 0x3d64d4e53ca8de9a3c855c428895e40f158a1c5479a705e8670a9d464c2c25184aa198fb8166d2fc097e7911b485413df9e4943c445078c2472a22308e5bf3c87a8c30207ab3c9e72df9e496d4930bc8a2a228ccda22044b41754185fdbcf23683ee470ffd881e2660ff858882dd50509)
(k 7 12 0x242a04a7f80b6a8e8f20509e70220b2d79d2a3a69048f992a37a87cc4e70b579c7470f3822159442d54e1276910c3e60149f04264c271bc0a9fe03cd3e402e0b9c247dc5103cd3e405a787cc054ff9569144b25abb814de1ea03cc1f95385b19bc0a3694e1ea9dbd49c7ee1f37900b82228f984928c66f124144d378146f094153cfdc23378920bcfaa07982c0f30f51573)))))
(br 198
(br 196
(br 182
(k 7 11 0x3280ae60ffdccbcbe05fe9f2d9b03b252d118bb68de1b45cec2107cd7dc20385888760a1585ff360ff24a5aa8961d8fededa07e5bc7cc213782a282aa6c7ccdade0072117928f98896e0a4e07f53fcd99f139b21b41e22205072ff0223b0297e83b4f54f368b8d96f13cd733ec9d9b2108425eda221d82e070b0ec220721052513)
(k 7 11 0x355641fae6098a816c93556419bb8142a222e13e5cc3a6b5a8b11d0816f56d078b5888220f337b88761d205ad46d5078ad42c828e6b884de3684f442f2284c4e205adb444d1044846d6f711ac6dd535503460f10b23))
(br 180
(k 8 13 0x3b0ed840e3fd389ad9d51d403c0b542a1fe4ff08a7e2751387cc94443b05724399da4c0a9a5e83b45810abf9c270814ec25772f4e11781604ac1502a288862b5184ed4e538a80f73d56f34f14e0788cb97c4d02e7525054513c1fe502e4a0ac20943f49efc02cda4a1dc0a083b8882c763fe1e21d4c2761149eaa381fa088da76d21cced26050f500f0f13f9179144e2a023467f208a4c34936d02cfe3b07fb0c09181102929aa8e3689cab265b8c2ee930447cc49154c22725051ff09)
(br 188
(k 7 11 0x4530b551c25bf3b1b20f54f31884f35bb99d80587df344e0e221238564d531238262709930ea610ff1844e459b03d403a8cf95e4381131c2185bd3cdfd6e02dc23f20e22876450fc858453696b845e178fcb7b992bc813228625efe6d8660b2f76cbc8a13138881e4ff2289efc750bc0897a29289e8107f97a9f25137915)
(br 148
(k 5 9 0x573498b5029bcb2e69e49a3802b9da844128fc85bc8229283d5cc9b9509)
(br 160
(k 6 10 0x2f45e550544c733480f1534a78264647034120f502e3e2b3e63491c13231542613829fe2c81ea62b510ca222109a56e430927)
(br 184
(br 124
(k 5 10 0x653797e095b828431f7348169b289b47ee2281e60b1f91ae16eedea1466c2495e4a715)
(k 8 13 0x12189bc47050ee34052c878133b028492876316905c0fd2f0b65d7baa1e68c590f1506205c301c0a9a1285423d55913e56af27ee1dcca1282a689ebf11ac8b536cd96ad50fd47095e4269653c46bf3c9fb8d50aa78e24d18a3802cda2df845369d9196af208b37aa369284e0ba80a0286fc137a9da3802a68249f304f06c4252f704bd2ab7aa39d9e847650124a0a368e15904d884a36e09bd51cee6c0bac824279d83cc0b7ec2154ff))
(k 3 4 0x3f71509f9f3094ff)))))))
(br 77
(br 96
(br 196
(k 6 11 0x6d1384c051dad445098a8b82a89c6f6d111db58763a415aa384b8bdb5c222088280a014845e224e0feda1f302b7a2850a9cd7b1773b1b5b2de4eb95b210b6888b56f051309)
(br 188
(k 7 10 0x112f3689c260aa281988938761d8e89836acb1845151c1cc3a26761988848c245bf09e6e13696807b107e412e60e83a12038fca7983a1f9e11307e4125e5387e4fe0f5bd3cc311385e3a1f9634579)
(k 8 13 0x175e96afcbd8d0bc3c45098489a3b079fb8093c85c1fa8a2f02555d42c8b45c3b16a380a1d81704240bb0dfa7f88e27ac81fa0f302df9c2b5084ede4d11887605c10927074c92c992594f2d42131473c85e4509731f31b43b089383e68a044bc11450237a4e9e08afe621b5dc2136a28426622368ee05078939da3876050224e6d2d4386d1170979066d10a2bc8aa0f9815141d8b938487902a29840fd27bf6b)))
(br 166
(k 7 14 0x5189da40c53cfdc4e1a1784cbec117d3fe548304cec1e02707463b07e08f20bd2e1fe2bc1750b29e4e4ff73146d27301e7592182461e11b49464b87ce888e6695937011a38306e46790f509fe75e12f89cec16afc47c25f13a23112f0f6b01d1151c182676178789fe0989d3c2b09e225e1e5fa0627f97a08979144e01dfd9211134f057c22722df8457513d020ff137941)
(br 146
(k 8 13 0x708bc09054ff930d11f75900a3ee9a4709ab27ee05a629a119b564b7043360a13820a2b27ee0ed1c314d03d6413829ee60c5ccd91d0562d08cc5ccd9118ea68b7310e8420a13ce3b844b2398748c1653dcc4ff1d470da2f22bb8210d2f8ee0755b68884ff2105090302a96a3825bc4704afcc42f22aca08627717c2d6d07784ec2cf0c984d0796829260537982f9302848db5527f8daea6147116b)
(br 86
(br 180
(k 6 9 0x6111afc0f2a968752d0fd0b52411b6846dbe122896456db08116f2f0ff0f43b0298cffae025544510c25d49e3691888da2f025564c11d58c6dbdf612b)
(br 188
(k 5 8 0xb2098ea5a3a3fb64752d4704d3c259bdf8c20b4ddfcc3f14f87cdbfc24431d4b413af79)
(k 8 12 0x1de708cd2134220e6904a7c9813179e674d2228f2263a22848f98e20785d640f526a38970f01d36fc2c87a80e9a465587e56e1113479b11b423c14708bb97ec93c9b60511310ea5a6d8143f24611bcafc1e74bf3c8c607310280a2201cfdc8e93596901d6e050f988a579584c5bae098b47cb7a50ed0c24dc2c9b9a43a1b803969b875541d13470ee072c9b8748c2b168052d5510cbc1fd41a28dfe17130903)))
(br 76
(br 188
(k 6 10 0xde268e0984afc1d8e96eb21b9e4c61107114473c9bb84dade5a2f9545e4509a19362284d0c7901d6e1ea5a6ff310569e04aa8129fe159b663519b27)
(br 196
(k 6 11 0x5a9a46fd078e83b81d34b26e368e918370eb686d07044763a1e209c76d51c4ff178da460280a2f4b9b876be6d2d22886b71d938862197f89c4f5171309)
(k 8 13 0x273c96e38634663ce8838a94708f0426d08428e112fd7717e9a118883b3696afc46214726de4c4dc134e28e2316b36f3ce27f83cf223951d136f2950764f261b48d7e0acec1428cd93fc566218d4564dda49b2a9b426015a4935b87e6d10ffbbc6821d4bff9a51c6f5b90da21ea0ee071ff8d00e3ff3a0b4860f993cd85d1c9b0785c3d704dc198149c0b89c1cee05371f70da054ff0f9ca8ca79028ec0505d1cb702ce9b821551f3e709)))
(br 56
(br 196
(k 7 12 0x26caa9fe089649c044b26e275514e3e3d2aa7f8fd8497517154262a938aa2a9b66d3fc16a5c8a6d9b114da491775470d10789bcd91817f89cd9d43b9bc07111d814b4261947686962f0074b43215509)
(br 188
(k 5 9 0x10c74270f5155a4378eeac5a271846d5513b4a39360fbaa848c27579)
(br 180
(k 4 6 0x3e1727f82ec2750423b36a39261f30955)
(br 148
(k 6 13 0x3a6907dce50e9a4bf47ec2c8fbb045fa931b2c92c86a341eae69d348b8c2754726cea61791854625c0a699bc109)
(k 8 14 0x9553089bbf0873610e6f051c650287fc253fc550b81d1f7369e4593c9fb8c255229b7066dd404aac9893bf066771f760a38e5592fd134590387a9182dd34db828e7905c595398c3696d4a3896e514536fc12e2e43a907e4b70fc8ffe8cdbc8fb9ca27fa385c461eae629c23074d1ae4bcd96a38c2f2218888e2891b2407790f59d16e432fd2a41e3463ac7a8239b2ae084e4d9245c3d47349936131705dd405271f70903f4119d58443979b0da8e1384aa8c251176937)))))
(br 46
(k 8 13 0xc2279b0b55fca0983f40988eac5a1713cd8f83b20a78ac1fa1680937171e4764f36a20dc5e7083a88136e208826b39815354e049b9da48923a97a9e5627898e641017614bb9ba8b2c93c8c21205d848cdc11b99e4124f361ea0fd83f44f0445fa470ed2612aa56288437515cb87509551b62332ef9bfc370f98bb09b623279b6904e3e213cd8929b1fd0279b1f1752781f88feaa8b55536a78459b16ba84d1c1448656aa115d44f36120989c0fd6d2303)
(br 36
(k 8 12 0x2f41f103cffc1fbd0ff13cc20f1fb03cea230fd17a9e0f3a985242708c239d0bfc4e126e0486eb52fc4609a908c13a23ee118279dcc04b9a4c6d22ba862590493a0cd8431fb0aaa2561946e110f03e23e43550ff1d41e230fd1d41e554907cc2373328821db9d5809551cd150cbf105ce1223279b6905513cda7f8aa27750b2e69e164dcd21d1fb03e1fa0989e6c8c1240741551f11ff8aa1fa07c554218f88344cda0fd83a3e24f368e04f6f064901c424db7a8807550793cea862a89c8a131f0903)
(k 6 8 0xda279b07fb944b184aa76922bc4e2a97f87f817612289e6c7c0ff044ac174ff36c09551d5142b279b43)))))))))
(br 44
(br 220
(br 96
(k 6 10 0x881fa061157ec1fabd7303f57ad69e015b2c911565cc4e8fe9ade6476b17005836c93c1fae608b062e0fd6bbf04c8a108bc4145730bc17456b79)
(k 8 14 0x1269d1e504235fb982ebf3cb58b2730e86e730e9187fe1fb12e5ef36358b83f51c0c0ba7f92ed72b18522217298ec54319262593c8d92b111f18b7e79519b0aca21fa118b37e791444525a4176bb1c562787e82e4ba7afc134b2e69383239b2fc0bba80c8c93023314d2cb9822d69e93aa07ecbf490f0111f4ff07c7ec510fd0bd253c5403c460aefc460e6f3a1d08c219b08c0503a4efcada40f2782a2e2303c56a8e063c8422bbf419f))
(br 209
(br 96
(k 7 9 0xf2dea5f82e22afda7e0803eb96afc2d1785a2f6f579271b27f093141597bf0ec13178fc915e504228b897bf0ed1cf2e65f8bf69e11cbdc12046768c5c9dac9f02a5e9d5fb0545c0fd2d45d1c62ebb2c422fda783f24529f2c2f7c5170903)
(k 8 12 0xb71d2e6382e4da38240d0c07ec883f60fd354ad3c41398434b108ada416ba843c72115818410195eacdc186ba5c5d3fc5613d71dae03f2d20335406fea2f06365a42d6c81823ab8b3641a5c3f5445103c7ec209687e82190e382722c18429eaa3360487ec4ef3936837e2310427934f2b9f13a733b0b6dc0e1b80e02ce8779c9d951bed96833e0890c1f96c9d8976ed217e1705d3dcf041d2380a13ce4124daf5400eaa752d091d51c0f170ea2f039685c6f274f2bc5fe270b91818d70f1549))
(br 96
(k 7 10 0x795f97e9fe2880e5a3c909377e4e17ee7cca728dbd49c18a69643b0284e0a781fa228b97e2fda7809470233b462e4e6c93c4d02df8768e51bcb9b58139145459734f044241131854e77e1d87ce11f92285a4517b9bca080fd078a80d151702e1d115aa38369684c8a22050903)
(br 166
(k 5 8 0x104069e2783c7ec750fd02cf0a7b641e63e9fe08dd42f0f49)
(br 146
(k 6 12 0xb58e182eae72080e6c2d15a7c18552795cf8ee1d318062217c9a885f85c4b988153dcd27820e69a0a1d014279c31410ab26756b09e23110349)
(k 8 11 0x3fa1fb03c3f404c9846e7739b047360f3a926863083cea23b74903e693e505a3e49b72f70ee3108c2f833a930f262051e4463a1b8141ea13ce0e9ce0f5099505a43473cafc04968869ebf0f5419f042d927958614b57846d92b10a482149b70f2112f43084461b98d2697bf0ef6445790744e17c988a8b48ee0503a8622728936e461b60b071105f945a96926dc5908926110d1dc176a868e0b4dc1782c1c44089684f942db709eee3287cdca9d11430903))))))
(br 209
(br 22
(br 96
(br 196
(k 6 8 0x106c50fe8982a2e028ec22b5470223b6d05ffaeaa32c07d72d0ffc849c1745106cb0bdf153fc832712ebf6174f1309)
(k 7 13 0x262f1f91580509450bc3c0526964fdc551789a1eac824f28aea0787fe0f175f87fe8e0420b82129fe238634dbf32d64121445f46168845edea3f7792708a4f18d6a8e09025e5cc7cc4507cd3a4e1581fa8a0f4f0ac05453081fa4f7e09c5c228ecc22e0fd2f7244c27fe8e10915e413ce88a277735c308bb5c841425ac0f2286345184ed1c45bf0c42709984ec243ff04cec3f2457941))
(br 81
(k 8 13 0x48e69d1cc243a76104e6760b8c2279b0907e4370f118826b165ccec97308c20e133e21ea06e6b0f98bb083c1b9ccd62eea074d63f6399ac5c8e09c7dc2554bdc1f92186211512dc3a70829db48221bac8740feaa84e9e17bbaa380f981d54b43b10939142417044df2e451391818b21d98c0b82931bcc61082ba8e61d1d51c0509e70440a06279d5040708415af5411ba85e9e0f15)
(br 101
(k 7 10 0xfe93c1ffeb8e72e0465dae9ea9fe6ba5cac4f507c827c711e63f2450f2631f97f5178336cbe6d2a84c4101a2e2cd906970fd0fe43ab1c7f47fe9ea17f8fe53ec3d367846345178060aa7f956770558cdc4efeb0663abc3e4d92d423566c9fd56de6a8558c6343970ff)
(k 7 12 0xc56398e8a4bb5d8e9ea0bff1cac3faebb2d2e12eaa6127f83c7ec3a83f1cac0f0fd32ccb3d154c38ec54b87fa197b80fc90e38ea963d09e3d4889a5cb497098bf94049cd3a073b87a83fe5ee158bda44513c4c0d0c4da58b40ff27f81211115666f1cc74b9581fa0ff2fd583))))
(br 81
(k 6 10 0x28ed4e0712c0388959880e1144e46c6a22bc1ccb57828d723d9e100a12792c81fe22212f04b22acb1b6c4d0f31f902751230ef6c422f7f)
(br 96
(k 7 10 0x106b2e60f9b6c3b276b0d6fe11115653c1d2083bd97318c2b03e5968a2208984edad1c610149c65a0d842b270c69a8ae66d9844e4541bf0562f196831721270761f90320898ee7f0f98de2105450901f9411307e4841f92f03f27a31e39960f92f4579)
(br 87
(k 7 12 0x8824f38e01d3ec0ed581f84457f13ec7e44fb2f8116e634d0380fc27f3547e60c0fc9e83f208f0958be7c3f91ae7f29f6364fe3d0fc8b854d7109bcc756559fcc64f066387c8d93f9e422c6439751)
(k 8 12 0x10cf67c3b87e4f60c831847f27f5d74ba890618a7bae83814f85ec7a527c0fc9ec1a7f8fd83f40f9628e5cb204872e7287e60cf44b1095e213b0242259d521e3817f8ffdfd75cdb22e283e41d9dcdb318fc9145c21ab044fe4f06a336649963b86e410783bf08592d94700a7731eba5c03814ee63bf074626323834d0c7075598f5c9fcb1465c0f98dc07363d08c3f78e4f83112053e3b81c770287a8863b730471c624f90cd90610cf9ae83811fb092b)))))
(br 162
(k 6 10 0x6f02461fcaf53ce1228bdd44f80e41810ff13042513b14496211f90e66e46208635169459b0bc411314e311db8422d617b84e14f3410edc241734525)
(br 202
(k 7 12 0xac3f2230b930460e5902256230fc992231098ce81e264839640cdc05aa89c10cd9843e21187a84b72cd8461fb7e5f8a2a91891c09bb4992215f85e550989e4d049301e2161289d34110d03045ca12eca08039b04e044a3e63a118ec811fb07ed3fc555e87ec8f717bb543f4d52ac0958c6269b806816a888d955309d87f80b0500a8a20998884e053b256b)
(br 112
(k 7 10 0x112704e22058c534340689c0c7418e181a0f526f5564051458c3a03b54c535cc1881f0c6905a9d42158bca20e9a019a4440d3480d64dc7f0c46f860dc761feb21884e613b01cdd342f7018270f106b48880730844ac3b1b93a4f110ff816b)
(br 122
(k 7 11 0x62056b7f03137690966e0a858c50431858c40ae618e74630f102b5e18931b86a7413c98561f079bb49b24e988c22707410fe63038788c2279d02b588827358566e0e318c5cc4b1e9aa560a9a2883c3e028fc89a054559)
(k 8 12 0x1416359db246b0546282fe3798c0a9a01f261a9d04f26d21144e2a8204e665f1f3845e27029580a8ad6221653a6e0eda2b2e6044fe1fe4ff134e10889e743e64ad60a81476c91042722b5bf82f1f1cc2a3f24507aca782a1d324154088b58fdb7983a7088276163785e0a9a18e48935090475fc10979c29109e16a24b02c0a423f225944ec1e399aa064145590b21a2c81a740bcaa9fe27930ac1e6ed20f98e8861513827154f41112fd)))))))))))))

set_option maxHeartbeats 0 in
theorem closed1 : ClosedState (140 - 4) 279 (0x40008500000000000000000000000000000000, 0x201008040001108800000108040201008000000000000000000) :=
  (br 66
(br 210
(br 96
(br 188
(br 92
(k 7 9 0x7f6f0360e1641d56e60d96404ec2f0f99cc1b010da5a179c20b2b270ec63b60ef2058560e6f0aeda12164560e2c9d808b218b785a59071d85adbd57363084262b002578e06c0f9a1fbab80cbc591d8c2012bdb11)
(k 7 12 0xf981b3b31836fe1107cd7dc1f3473f103c42d1f8b682f22bf866223e61239411990f10053e270fd17ce60ac44046efc16af9b40586c0e5a021b4e617d81c7602562f9b4c35e1cc6c676f03979f886201398f983b15c6c5711010bc8a8773751fc59b70b45e5f884adbc3397884712d084ce560e1599c19398740e5a3f9cc3a07213b2779))
(br 148
(k 6 9 0xc931730c461b51b44474169fc7ec51419847f6d171853c4d0b25e2b6d111b0636d071975c378adb4446108a28c211db09)
(br 196
(k 6 9 0x3c4547f6c9fe8da3a0b93dbabf1b157b2c9075fcb547d7076e61d04f7e7fa1b070e63fdbf8711c9f0f140ad4176d0be377e06c04da134f11)
(br 124
(k 6 10 0x74289840ef203df97f2a01c76f23a17e1fa9a3f8bc3cc0bee7ced5e51cff46d0ede438b840396884ede75c1d9653c3b796173)
(br 92
(k 7 12 0x22694a8a82408af804ab61054ae073082a2615c443b07cf01c4d07aabafc05bb3e0bec44fe044cc5f62a02c44c2ae5e85ebe6d80984260e7ee3602c621b049684c108ecb427820fc877b7ae0eccac70f82a1882d8cbc6d3ff2d18c77b7aa0bdb62e3ff6173)
(k 7 10 0xd913154c2130b368ee1d15c3a088ecfe8ada3f9b2328ffbb94211570a8744c6c790f28a873fd17af23b8440aef5941efc0480ef25a875f0576f5791070e55944560e1588df808d8367906efc0ddfea83b1897e8763679877375))))))
(br 92
(br 144
(k 7 10 0x44348882d0709dbde5043f9aa3b77dd208223e6121e41c1324b7841093c9d82d631deab98d50249a0eca3b81de4072585b56221b60ea2fe2799fc2096bb9cc1311edb513a96839d8d83c95cfe360ed50963b1b1115)
(br 72
(k 6 11 0xb24e045542f6109862761dee848aa610ec9da405ec286123e60bd4e02e044c540c00c1c1995886b23b9300c444cdd0f99573e3ff611b)
(br 48
(br 228
(k 7 11 0x183b9d80a088a15d943b4f36112c5e08904aca120968093e030082a509da798c2114fb2898d84e010c4121b36d0cdf6deab28414336f558c430ff86de404965fcc30ba97f85c4e7601d4ede6d51573)
(k 7 11 0x1309076d24e3c854760642c0f30f502c653b093f7730576109ad4fdc6c1444c6c7cc150304caa6d0edccdb36dcd0c631dd78e7561d876f24e8203b27699301cc201031072bb084cfdc6115c4c7cc6c060b463b6930055cab1e43b930b0fe1155a180bf981336c985749a180b7a8312ca19bc793b27418f5))
(br 36
(br 228
(k 7 11 0x882653938a8431dcec050403b5595c2038447e28f1167ef432bb81d840acf80c9f00c1d9400cec2a0e9e626284ab57611424f3a92849e7a20e08a0808d8366f0241b04908f2821384cec55118f24e3e20e188540241cacee9c6f1d8763fe1db485fe36c2218b4623b2ac46ca318ecbfc2315d573)
(k 7 10 0x2c3b69271a22203b082a2b8769e72626366a86cab3b0ec3b632ff354540f307a93b9802e044c4e2a061ff3c431d886f21d8510779277341076da1db480c03e780401dd00e26063605f26c20ce4c4c57c9b683b932704424dbd4d2228621aac4701a4dbd459273b0b486ab1b01418f5))
(br 24
(k 7 13 0x1c277a708b54540c2180a081f34f308ccb9e0390426839047e332026b91ec22b80d1e2226361184e56328981b04918ac0f3211d904bc41d8d8575c310acec4f915a7132c63b0ad942baae60709fb8393a0843167558cf26bb55bc3c886b22c93958b22676e601c3e6c207cd941157131aaca3b731b13e41ead504c0c131b151f7)
(k 7 11 0x25ba349387cc0600b3f7072741304820f9904777a2addcab571942b3b07611b03cc41e11c4b2e1558d80df0c9816c6a23464c25d58165ac60e2ee11acbf98165fecbaa2ca6465319e4ac03b2a4c4105b196a18366a858a809145643fc0901de413e890564ac1f1219b7aa6a9be272f1512d3b73))))))
(br 100
(br 168
(k 7 11 0x364365e18a584e38c855f0e30918f23f84f309ab1b45156de558db95aa0580e362a5e1fe0570ff61024aeaa16178f2c2e610c44113f8d8080e090bed1c2fb732095e066e01efc3b79272b0e7ca2ac62421b82c6246026ac092086cc52edc311ceaf54c93247c41212c1d4e2b888245ce553dfa1862008d90ed50b1599)
(br 144
(k 6 11 0x84796c9564332178f206c1356228a3fc387f83708b49cc08b49cf7411170746e8e549aa2b88ee8222e363982fb87088963b071b790dc7f3c9de6e3b0706c77aa0665c3a5711092d)
(br 48
(k 7 12 0x7235f8169fb8385b98cb45c7dc24dce117914073704d5096925e44196924962bbf0120492049077e790ff611b0761d1b1e42e12270f261d1539b87cc316a8f2360d98cf212239e46122849de0b980237138222e5a8dd1c372303024006052c011bbf0b7012d076e11f277941)
(br 216
(br 24
(k 5 8 0x42230dc12708dc452409319e4223708c56641db98dc20bc908373ca08f2e77e232b)
(br 36
(k 6 11 0x3c811bf2bde40504113c97e792ac44493b6115d821f32089e627995d24576797d89e657af6f5011b01cde6311cec41791e4791d90427bdcc0303bd9dd3cb98a81dbcb983b794127)
(k 7 12 0xa83b5904a580b630a812dd3bd90ec3bdd04bc8bf3b0883a15dd0788187ccdd5f97e29cbede5cc0f103c6fc0cd901cb43f9bf471cc99171345f6075bf7849b8425971a942c826adc33207a80e9e61de89586883ac86e127f088593f8eccc7f3cb88b279074f33841342ffe1b8420b650cf84613baf02b6508b081279730b2e30ff12e6456020b7343f2b7372fb1b)))
(k 7 13 0x1e50409209b223a743b55cc00a085703b2876794f30ca4601d96fc073855de73cbf11942410389e6572b4cd48412bbc88c5703906fd2437df9e6bc046c1b024091f106d841b87057543ec0db29aa2a792111c1b6cee836f2093b06c577941730246a8a8180779046fc093c8ef7ec21fc032b88ee9e43330846fc046c31844f2c22706c8e0ddf80e1b7901418f59f1)))))
(br 104
(br 124
(k 5 7 0x1321fe83fdb799079919337e178623847dbcac39d38c5c2a2082731f2b3b79)
(br 164
(k 7 14 0xbec0f9aad6e9e617aae8411afd3cc18a6845dc4d08f7998591f9046acbec17dbbde42250ac846297bd94914c8463e629a0e36038c6070fb0ee36134423e0e3b12edd94b70423eee630ac960e2f430b70ff4b01c23b7990bf47ee361f3ab16e9a3b2dc87bc240de09de795f8fb8ff5cc039592c5e038bd0c23af096c6073169024f2bf41)
(k 6 12 0xb755a798131f07fbb822ae1d9f107e45eab1fb1b0ab1b013696ee50b3fd06d9217c24e6f23e61026210afeacc95f9e6bcfc4c9036624306cdb56426dbc82b1bbf9f41)))
(br 94
(k 8 12 0x2d6d0e876d53fd05a221b4b4ca3a3fd0af3fd5f707409ab9feee97f81873499683bd70ff41c311dc99093862498da223a36b75a428b6b8c03989bc6d111ff24da4247cc3b97d95e270711c12cec86b23eee605a8eee64a9c2c394b64d4eb2110b43fd5f723838182bd664c225fadd05a3e26c83f65b028ed26c914432f32422965b83f69f0749908220fc81f35110db838d3265a126e2186f2b17bf836cf8f88d53f107de7f740f34707f3181d443e73e125a5581d1e02357320387985aab6d9f2141)
(br 112
(k 8 13 0x368d81b01369fe8457303fd8147959263fdaf6d0547fa1b130363fd6d9f030620f31f0e63fd1f955856643cb99027faa24e0380e124981da403a680f421664c0e5f60391c5f61b0ab980707a8fe85157cf8c08482257c989a8e088248e4d4c8381fd99afb69c11443e911443f4655795e2b6901c0a7e825ccdb8935b8362b2249b5ebe04590380e3169048222cc98562f071b1f1fb02fb1ff01e051c136ac620e3603e33f320fd4080e4eaf033fd37)
(k 8 14 0x480c111b011510fd8d8f99324e488111f3512ff0121bc7369c61feb3b5e642f9b8244fd1b2642b8f88d9b4ff5467c4983b6ba9c0e07b22640c44dc4e0062ea201b5ebcbfe043fd1b35e4ccf8193282022ee538583eaf5911c1c0c82325b23e217730e693af2dd9412c1d4f6fde126e1fd441e699271fd13104312882f12daf38d32426e4c932830e2086e8e1b8b859089b81181031fb130840f30e6f2a207682f35e99bf278f)))))))
(br 96
(br 92
(br 184
(k 7 13 0x270ccbc0b1d809b405092d36412262fc12c63b11c12de179143f23b794104e6daf0ed56050fc90b6c03dfb241257ae07ff5e5a210ef6c051a58cde6db64ecae6c36b8cb433559783ffe3dbd51b25e6cedd3833c7b8f8122e3ff61)
(br 196
(k 7 14 0x6c2a22888111d9bc246f456d0de1a4440899a846c111507d5ede5e25adb06cde8a1a44419888d881111518a22de5e020a222d21d8767fd75385e349588b58fe1c40aa72f11152708ed63280e0a03b78487607208d871a7208a83b1b3172c379781d5682151113)
(br 180
(k 7 10 0xbaabe038148ada130236608a6815846aaf95edb29c225f7a20915b4a713bf717c456d0982e2f613f1022da30ed9c6a7451fc22263e61d9e4e11d838ff4e26842f27fd71fcf2c203e4bd8ec509ad14c8f9a38e3181e20e05c52b1127)
(k 8 12 0xd5055a42fd090c2123e601404288bc44547f1d8142654057d20e05651238393b4888762b888482f228f983f2c61b4b5b61d938380fce29b74e3b0b01791149fbd0444c1d8a20ef22acbc56220202eccae18b854e3b11476a2f2178ac449c55041d9157ccfbd0243bd10c9040426179142137c825ebe17857b77a6d9568ac207a80fd2bf70fdc244c090ef4469190de1269c12080cf84f97af8072f20809b6c27e21040405db2288a01131f31b))))
(br 162
(br 188
(k 6 10 0xe50ff38c6f7153b3978760581c034e0ffdb1bc07191bc0e120ec9c451d825cc3b017500401db318760ea2384659200b8d79681f97164827398047e427073b21)
(k 7 13 0x3685ec26d9fe9ba17f74ff443af8039d968bc8b7a011b0bc0288ae33b2d9b5383bbf5ac3b9ba8213b0e802eba6da7742101cde5e1080e5e8e7fa038072d7107e41422a899e9c2d0a3ae4276e64e16b74d229f6c8a121dc0b6a1684b98f9836e1085c47600e76052d014bc44db1fc03939d814875c1cc5d44072fa733ce70e2894ee32f616b))
(br 122
(br 180
(k 6 10 0xa847854e1e202b27c74c839cd343fa9c77c63995ec83b3faf9846c2b10822159d7542b1b830adbc2b1083856213b05)
(k 8 14 0x1840280a8f7a012f402366c83cc9905014990ac175431378161cbf42297b8240236e6ea022ae538ec0a16268394ec70798140f30297e80e050f107ef480b2a7fa07985a2b057327014d21506f3c02cda1dcc1b0ac448387538082acf2f82b0b14e167fa0901014dfa0fd732ff06c1b5f00a2a288ac6c067c1fea6807210f302207216d80e560a4e0615e9c2bf0a9c54c6110ec0fd31089bd3461e50022a3b2ac012b111b41))
(br 182
(k 7 14 0xe6008dba83ba10ecde05071b5b2051106c0a0708ba8be0d8080e0a10945b67c0c08b6a080a0ef640aaa02b6b58be6d0447f43695eb8110151194c605e31f31de3f70e8d94e110360508f48223ba1145be7c0c01814454e616b18c761141130ecfe3f8d876a73fb6a64111bdfc7cd1405014e31f37f1080aa7708066b3bd9db)
(br 72
(k 7 12 0x4cc211d846fd13369fe8d23f84411473fd2715426028442a3fd5f7324421107aa7dc13b50bc26216fd9f0b5052d03cdfc02a0cbc56224e066e8fe11030dae32d33c1eafe1786656223623857b2d23e600baa71c39683e61b7f0b436d58dae205539780f10ff9a59e47d365854ac4443b3b8c5a2f1aaaa6d2bd96b)
(br 82
(k 7 12 0x61f36904c1fa6d3a86d7f01c449c61099d43b1085e224e8e368717f0893ca8112704c029093daa04276d033fd0d74899c14da028c47ccb41f3d907cf25cc3684c6d2fd08ada1330eecf808a8898bc512d045147cc1daf80408d58ed15d46c0507cc0a6ab69683fdab19dc20aa7144ef64b5014ec611b7f31c0f9a2a8836b501754bc26d59c41b3b029683781cbfa407cf6d116b)
(k 8 13 0x7f874d6fec904c0608a09ac0f3044149c84030f98223b6bd905e1787fbfb245ac387663028575463110146d6b57eb968c50ff3383f42f62cfb5c841b08822660586c22567188506ee099fe9b6213bd90146b399053457210da7fa6b7f0ff41f336b5a540a96818da82220e9aa3b6b1fe80e3b73d95f70d6fe1d9ae22399ac3f49171a0c14732087996a3e65a39e481e6997280755ebb7e9aab50fd21473f1)))))))
(br 105
(br 180
(br 86
(k 7 13 0x4cea17f8fc43181d2c1103b681554014dc7c5d4b46109bf83f6c70ecfc42f10f8899d764bd1fc224f30fc40aea4983e6071141550447f07126de434f324c22826b8a8985e7f614f02f175bd014defc02a9c0e7f20553c0f883a4c6c4c055389a0e0d9bc764d9300a4d6f47370772611134ae0eda13cd3c83756123)
(k 8 12 0x223e6d919a03116d245ae1888b85342a04594da29f8f64190e8c3567f022bf657083a69d8384772611134f00e6eea5f88c237f611b0bfc090f8aa80f89b98e4e471e07c4222a77501c7fa709c453cbf3fb0a8803a4d3c9303aa9d4b423c78961f326aa85a0ff75066c6570cc1d3c445e9841dd99349ce69f7e8607ec8e050881d1fb23ec80a12aa5fb08e6470881d1f881557641239dfba88e6d0220e77499b60aaa0291d26c22684d6502c14bf3b47734fd5))
(br 168
(k 7 13 0x4caa5fe2ac05315539436416111cf80c4ae7f22ffbf9b1046f0841d5e312ba382554730493e8ec20191c8cdc7f0c74d02cddf83b1f2891939aa810142be39561fe220dbf837030dd1ce7b2c91f1086270b09c1cae028050b039fb80a4fd20089c0cd501455ccaf06d5c4e2b8aa0df8c20115e574737355cc8c0d98836ae430975)
(br 72
(k 7 13 0x3e6120243a76150315c4f32b8480c1f301cdc7dc6c0910cdc648450213a78a8183ff1b080c611f30220723156571f613713cdc6bf0aa78d9980f50e8247cc07dd54571f093739413a78f8930889822ab0206de058442a1b6e8764e07703814b4ec652b88aa8044e0621b65923e600731e38c6fe6c050491c09930b48e0e1898c4554812318c231f613769)
(br 48
(br 228
(k 7 11 0x3623b9803d5218ec2403398154f03d6fd04414713e41551cdd43997fa780365219c27f03ab87f84b78235f80a15054c4769ee61b022088aa782a01bf411040139815d415c0cbfd3c27a40da69c2ae209dcc63b08c2707374700e3b652195c241500eacae271169)
(k 7 12 0x8269750aee6089fcae361055cfe20888aa7827731b876570892c111b26a0df83b0edd44ee61384e2a06460f98d26e1d93a386e3986c37b295c0c432b9b97f848031d0069e361b87606120ae6e1f3094a81d232381f652b848197e1895c248e82de0dc252a0543a46470313d7e0923a09982747084c210ba8482b815d4c26e27bf1a231372307cc0657aac6282274f698f5))
(br 216
(br 171
(k 7 12 0x3236176cd0320d59fc5f819041c44185d49e363700c9ee220453d7e82ae138dc7f0280a192d2195c6c829a1383e63a1db98052d10afdb26e8e27c3739baf78052b9b9de570306c6e73752ff09)
(br 186
(k 6 10 0x1c46d2611c1cdc2a0cc2c23858241ce24d6313c278df670c9a21bbc24398df649a8e761d7546eb6442234d23824ec1411d581c13bb95cbec3713a38c26d13a79aa150511)
(k 7 15 0x6c9d818e80526ea90dcc731350c761df7849a23b1d5de1236088fe11045446c08814b405abd501d20ed81c030e9cc3ec730eb7a8ea37ef2d1cc4d1b11c76ac730e939d8090729d5cc626824ec570388a180dbadf88c0309c2282734f153310465028475441431de061b40c744f73209d89302a6824ab04c9e0e051113ceafe3606d5e057515c71059044107114f15e9)))
(br 228
(br 24
(k 6 9 0x49aae60245fe154f1b00a06018edaae608a084615c22829e2a0bfcd5088aa78df48414704f36813adf8ea123a918366ab984e15414f6f)
(k 8 12 0x6a81dc45f657018d886d5730e7aa019d9b6861204f570f51b1b42a060ed1dcc0f9f7a547527b98da55030907c57e0aa786e274700ce61282de1aae20627cea4630df82602b08fe112683a78d8272300aea27bf036c29b137553dccc902a229e39806fd044108e7c050080ae6ea0d9cd3c27a4372084475398fc774d54086e3e28e4f81102818dcbfcc2089840a1680ba8486e27408e6ea61bf0026ab9ba89cd107a84e8e6e460a8026d138882a82008d80ed5734f69))
(k 7 12 0x37093540c5713c0c0503848d92a779b81ea17f3ec24f3aee8d80e678d854151d8e818631d00e768e091dc361530dfb247717dc8e0e1511413306d2a0f8a7c7e24981c3d49b0390a1c0c64afb93d7e018484e8e82de07403ba184247cc688580a12048149e473b1b44e22062bc257e13a393d0424cc605bf9b08212aa02b0807d1233769)))))))
(br 99
(br 180
(k 7 11 0xe2a2b71f90c40e5bb18c6118cc1c452c0f900e115121e2b8c08bb8220e97c21bb6401cdd440bb70a918860b93c42a2178f83e46235612c0e2587e60f5411a5db828454f0148615110c3aa4328df85fb215c374d0aa88ce4bb723a7)
(br 168
(k 7 12 0xc5540a809b48c3fb6bb0886151304c1b59ca22ee3570a8190e132bc7e29f612aa0809f1a9c2690d5862976e08e0e620988e4756a2e50636e12edc1cae866e25b24c93978d5cd93948405db8e7aa1b23ab0136e7480e8e2584ea9d2cf1b3100e22c95f94e128617b2455d471886dc2f432fcf21d2470717235127)
(br 162
(k 5 8 0x9e75144960229d45dc2f1f0976e13d04547e4e153a284bb71cc4e375123)
(br 186
(k 7 10 0x3155b181f911c475616258244bbf15d56460e6488a1f9bf3043f646626e70b64aec9153245713824847292d9c730a8fcdf85e4b55adc15e523050141891e490e0280c1fb3723ab01c0a238149f56434b11)
(br 198
(k 6 10 0x2dc12048dbb8c9319317e4f11ea81b033b8044609b7053946203a18863a21a080e0521aac6c443f10b84e75bf0d5737513919b2028834eae29cbc4423c94f15)
(k 8 13 0x62016ac3a1b234d03f205e3384375123014855c05016ac51708aec83123c907427d58746ca702aac5444630a34ec95786e63e35700e6e1143083aa070446cc424070c59211410e8823709044d9dd048eb7e4f1b045922a325cc3611848219b84812231c76415c97316e43bf64844c915413bc0287a82205090eee82282379eadf229e4cb703b19b225a9efcdc0a21889c2bf0154eae02888a8fb812324222a060f982a9e360a82623258d95e4309371fb33))))))
(br 90
(br 101
(k 7 12 0x364f24f4b0dc25abc9e5e202089bc3e61db983e682238aeb70937552d27c3e66127ed8227f0aeeaf262b1db69e8a0379e8a610623b18ead15cc2ff4f93d7c2b9cde467825dc0e3618abd2cdefc0834e2fdcc67413b79db0dc631db983b730071f3b41792d27)
(br 107
(k 8 13 0x236009fe876e52dc76e50943afc72aa97cda1df1cf818121c60a122f8e8180522de8ce096112c044b5f1b031b74b06d6a6fab0629a4731c24f2760252c5a33db82b98ce55e38cec74b06276431cc076fc67faea184be011b12c3f2ab1db9a78c25fcf8226f5f82401797527a081bab047c7ab041077905a0e31472acca314d01c252edc03a5a19c62dde40a5a38c5e36e960151c071886d340702bc8ca138e7601c7c9623e537)
(br 103
(k 6 12 0x3f20dd876e5b88c2406d2f15fd07f83db90de5b2961b90402c88165502c466e00c2c8202976e11ea8620df08f9690e23c9)
(k 8 15 0x4f39425cbdb9b81b9e605064f32497c5154ed9c0083b7937815e9b21cc6e273b796700209de5cc77039b9dc18f809c6f024f3b3f50ed14648147c4821389faaa76ce649b2193b02c1e3805d5196cf6e430dcd9730d8f23a0d9cc14ef8cb41faea89ea3f5b721841b1ea9b36e43e306e5ad90767ea1cced060baa119b21702efc469a0649aca3982bc802a6b28760b02968c426ddca55992793108202c19fd8674fd02c7e8fd4b5bc10412c65ac943974b7501b3c9ff8f6c5b90de422c94b61))))
(br 114
(br 101
(k 7 11 0x1543fa08b242ff554f8e6038440c823fa3e20df23e302258fea385fe55308af371fd06e7c2406cdc1b2ff8107fa6e3fa0ff71c373e4611ce64e1b67c0c12c24bf40384b69b86f96d6b1dd3e61024fe0e27c0c446c7f088f98b811410ecc66f73062767f088d8110320822362a538fe5e21fc5d8427116b4f)
(k 7 14 0x418cedee506c1b111f0360209434f364e36392edc86e50621d35844edb26d0d8f8110300c24028ee4cc10483b98051dc98440901ba41c6c038f88bc43bd76b0366b049d9bc2a5588a0a79083e64f02f0e2f12105b8296aadca6e35dcc369e35e056ed647221883cc4b6f1c23fb2718155c410fadc8612c9af07c5e2672596e3b648760f993c6c6b217fe361))
(br 87
(br 104
(k 6 12 0xbc3f20fc879e106dfd45c437c8d44ec0b1d93411413987cc3591b68749ac7fa46a23f844bc6eace11b76e1b7f0f3b677c63582e230905dc217883bc80e0387483562296e5)
(br 100
(k 8 16 0xec4e0ed9d544272944bc0f305b243c9fa91c9e553b3848cc92f0ec84e101cd66e708a98cde238029e6b3b0ed145e1d90a097881bd5a890d6e06cb4ec0ecfd57caa23108bc1c37008843b10a28bd067cc91bcc7563f81cc6761daac8cab211c556e52f11104d62ac3f28a5597b9831f18d6093b2d5f041399acecb557546710abc00b3cb9221daad9d7c1f155228e6370ed7cd63fde387)
(k 7 10 0x17c2f14b9b89d441ba5d7a1cbd016025e2e3022be1be4bc40544211780e1151274f1fc0f33b0829f5637824ab114b7284b079b545704b796b26bc6b4f8229ee51043e69f2ad3dbcbd5405473d52f4f07e496ab35786bc370e69faab7910db3e39a78e66d6b0449c55eb8ab259788384dab11375123)))
(br 117
(br 100
(br 146
(k 7 8 0x88120aaa0aa0823018cf3c6c150381405bd156220e81cec3b05556b074031b01476d60d8447619d06420a12be0481e6626c8a8964b87d358c096f096d9470483a9a76042ceaa25c8c13222b934138e4189a093be30573)
(br 76
(k 6 10 0x48f98110097c543a1d814240c0881f3c0527808f26080c257c6c0f501e2bf1f70311c0a23af9be5a4e302849b8aa278098ee36f91e4014f4fd41)
(br 118
(k 6 11 0x1bc872e4b99d54070c8359ba6d58ce0a4391002878e0ce7ea0dda43a1b01828f2d76e43e312ec571648aa33cb8d9733586ef4ec1b709cc6e0daf836796be31f)
(br 167
(k 7 13 0x1d9faa0f1cc51bc86961893d5441fd9db94878f2e0d9ac6f41135a4049ac82035fd62b8b2426b589a367089d044f5033b1f06c62a887c864bb1cedac1daac7c138fe2b1c6f04cba09d21d1183a6b470481a7e98e972883fa3c97a36763ebe625c6f03c8c0863a118885444d082f21f326b8b24770393ed4a633b1f2f1)
(k 7 11 0xb72dcdc18dbb18afe11e46454509e4d2320ff095412760ede49a4704b7837b7378546f54189ba2cf3b6b14420aab38430111824272a9de3876648eef4aa07eaf2764e3e1099d22e531c2080c8c0876270dc821b01510367606cec043c9d939921ad346b793b371f2f107)))))
(br 94
(br 101
(k 7 12 0x761107cc743653e4f11378187cc2403b180e27279db98ee6f11c1c2383b98b72bd08be0e120ae0e122fa3b49b804b1b692c09088f9876114f410ecfe470ed0437104ec1daa07cc0ee2ab1d8c6074b116b)
(k 7 12 0x9024d326354c1074f731cad5053b844c50ec7c12de063b88e0e2fb91dbc1f77301405dd23b480e05093701e73e089bc113783a7a080fc81ced569a6d00f6e96056b01202b9a780ad6188450dca2ad923e6762b79792604a08e23e108961641b70df946b2080c4b0de9e6b0509d5af))
(k 8 14 0x3e1bc3f180779271044e3700e4ed6a21443fae0f978d7c783fa8f09c9301f5cde047336802b681cf801e04bc5ae9fc10fd803814fd3709303854de05ae44138184750e093f4dc1b89e051e1535c3f5ad448cbd1788e61067d7c209ccbc405446f1a4822d716dc03b88de770881cec7c84b7af0de1be7ced040b1cc82760e0ec7d56c511512709c27030fe450e0808d85e2936b81e613f644ce5faae635cfe44e6d6b234f)))
(k 5 7 0x9e17882372155085d44611984614b0464f1f2f1fb)))))))))
(br 108
(br 76
(br 82
(k 7 10 0x4424b5004262a060440b70ca83d5a4330584c996a091d87611275ce12be01044b75e83f744cbffb9c242f28da859fe87adb1457cc1f0fd5445edb671440418db85487326e27e43e26ff3f517d7a614c87fd75287e463c65f6024e3bd9f90c47c44cbd099566e61b51b)
(br 89
(k 6 10 0xdba738464b71d849563b1fd4c262422dcee5f624cbed5c3b5b98c243b31a3968360a86f3d061dcc6764e97d86f6dfd9218926b577318779d370036e5ad596aee7f1bbf)
(br 94
(k 6 9 0x4213ab07eac5211d2c90041cef5c2103cc7c46f6d3246d073b672d01f921b71d9380ec7d9cb4b717c6e331f2131)
(br 85
(k 6 9 0x8c0f331844013b2d0160eb71d9382107324167fa63088eeac1f4c8ae64db8473707213101e7e21fb15)
(k 8 12 0xe92b805321449d560ffc7c4540ddf8250c3fc384f5927f43364bd07009c2bd01cfd43cb40dbf8a8bd309ea66af5c0b67e4fd416f0a64becbf609c6e012f72fcbfc3f4138bfdb44317f89c24211fb04e313717cc2377e7fe338260ec9308264985437c2088257c670c46d326e867081e617d8daf8713f52f986cdc1d8627ea3ff670db68708cced9c039d8d899683f55f07ea5ada612ff01e6ae0edb41e6ce99271f11f)))))
(br 146
(k 7 12 0x1e17b392e5ead4f4bdc36c469e3e20b75cbfe315c2259c727de85924c24fdd3257084b21167550ae675536d3c3f77c279fc81be11fb09fb4fe12fafd8e70df089ebe0feb68f881fb0f896aa81a6d05527c21fa3e278bfc368f88fe85e6d0fd5103f61e5fb0be9e3e2179b43f43d3a8bc5b7a5583)
(br 166
(k 8 10 0x3fab6c3d1f10f47ecdf170acce2f9ff82e0fd0f885e7ffbe9e089fc178684cbe734f164ff6f061ff81e3ff07e918113febb8c3fa3e20f57ec1fa1f10365e7fe9e01f84761784c9399590f54eae4e9ae36fe1d83c445d44a704ceca1e11c27a9353ab84613837c2371f10c4766cf08b836256cc37c29eb20c4341b1fc9261bc20d8080ebe0689bf83ff0dc3c7ec5f274066e3e20fe7841b130097d3c1fc837840d1300836be3717111f)
(br 56
(k 7 14 0x38cd76395c62e3e507ec17f8487ed54a709efc3f60d8dc8c3fd18c7631730a718b3b6afcdc019bdaa387e85a275f8061b1fb3ff084d710d58110bc1d9c365a5b86f8c0859cecde4e3e23e03fd39ab8f88fe85e3f90dc8c3f41689c7d8e7fea2007991fd1f107ec3c11c2c1a7fa3718c321f123afdcc3d3a8dde81f10ff06c7cffc2f139de0f8ce87fe0647370fd43)
(br 176
(k 7 11 0x5e9e0f883c973ade83f45581d3cffce30ffcf45c499ff8c2e0b83f43e23ff4fdf430ae31b72dce13d0c4bcfe0ec629e0e870607c53c7fe0fd2bc3f231175107ec18a7afd8415a8c53c5fe3e22fd845f009853cffc2313f7c2014f0fd1cc730eddd84ab3886eb207daadde77421fe9de760e64886e1593bcee4c06f4bbc3b4f7528880e110ec2f599331171f)
(br 186
(k 7 11 0x15c4c8799c1707eefa185e1695c636e07ec3c3e20fd2ff45d0e0c169fc87ecbf617f87ed543b03cdbc6e53989b2222e558c532498be6d11571f109fbbf1c3269e1fa718c293cd6c8370f504d38bdfe8bf62bd9d32498455c7c67c47c15c7f47c41fd0f07e876110bfe4c933f904e5f4fdafd1ccbe371f11751)
(k 7 11 0xa08317484e31593b29c092c839858dcc0f88feaf47fe6e0bc024f3ff17e877b2605f5cae0b4af6f063b844ae5a80e7137b7074597305fa459013b0ffc3e201c3cc9e2ede3e07c47f47fe0edccb5069fe86fb100a64dc5d445f87c47f43f61fe9cc993717076e69e8600857b38fa0c21cba78f88bfc338f883c014f3ff01f2d219ff8860da7fa3e07571f11fd9f103)))))))
(br 114
(br 166
(k 7 10 0x1fb811b0a23d17016119d08c223702017b29d08c11171b819f032749c539c684a73303b2403068880f577818461fb0d593700b030d87a8312c9fb811058c818e61bc10d0361f88fbd7d85e2f14fd2f8b85964b9a4c9f6e8c46ef40223216064f893f43b311b814f)
(br 176
(k 7 11 0x1e88e0466c99ccee0b88c1d8417164223f71e0fe591f288b8f98468f2bc493d1fc22a22e03e35e5107089061183806ef173d812ff0ca2bb09bef74328c6047ec57189947703b0848ae6518919327795c62a21febbc1f9573d179f0b221b8dfe4c20968198f8a0a1888fe773a41c7f03a19d8fe01cac7f7107e5647c77039db2893cd24d5c2b28bf85e1d8fbb83f76507314f)
(br 86
(k 7 11 0x1d844241d9384fd090384e769f2628774229300e7617f888e81812231b446065b8223b058180b18db81c2d3be79f2dc0e3b273fd0629e1263e29e860f88244e1eabcfc427558c53ced04e518ceed964806b24998c24ec64bb8c4a10187fa8e16588f4be69909b7192110fdc34822c8440d7dce72080c2d3fd4724c0f13f704e7abe6670fc6642451230737)
(br 76
(k 7 13 0x86b73bddc10d58b4224307044c4b5195deee648444647071de3eeb2066e188b5ca3b8b24e30d58c4ec4f022934f1f1434104486e5376dc7607ecec22063a0ec7dc4fd3f76096fba5f1de3ee827290c0f11fb90582ef070f5336e6e03d4df9c2411188c24c8ba1856511e984ec3d2d4863199b73fd)
(k 7 15 0x1045bb1809c7dd653cedcc3d1cc7f4c26e5b83199079838ece51f305fa3f705fbc24a117d81704d08bef0421d08cc5f69eeef732dc17070d0993697d934240f8aa8093fd1747ce8ff80e9d398243d4dc0907aa097b8761fb07c43f65fe0dc863b1fb06e3fd08a897f8ee1101cb2b57780e0ba7370eca27fa5ee2e0fd88c171197bc78e5214c8b73b81cdd447f410e4ddc93114f03)))))
(br 72
(br 99
(k 6 11 0x1564981cc44b29d56539891db90c23150c20f431f310c2a4e17b6c420785c8e7c6907cc1f140c984807aa0fcaac17ab9dc0e623602c2231930d8275903154f)
(br 105
(k 7 14 0x11e6caa8c73c8c98c629e278065598f9e7f54c707a3c07fe4e5f73cf848e12cc9b4854150300e62369e864793e1b1ffb08061b2fd8061b3ff07ea7876d5551f1261d81aa88c1d9e844319303b2d555f88c1cc26e2f9b26ebf1195423619f0de09348564c36034f81)
(br 117
(k 7 11 0x8f08170cf89c4181e60f026e7a0b893815b8549c2c41e04de448c0db68360746d7c0c0917c3b6d3fd0bec926d9ff8df3831088e96e12022be3e491b1f315f0200e852626838447c3d0246326110bc1d24dc3c3b0dc6f038192611691f16e6e12cdc1e04e119cbc3b219f6aaa9aa9d1bc22708440089c64ee4da43b0887607930f9848062a1dad43e6578bc2f07311b4f)
(k 6 11 0xe1e3578ab039eb081aaceaa0e3163d590861ab7082aab3f9e918c24f4b0221b1f0d217dcf3e81090da7a18034f152f))))
(br 78
(br 168
(k 6 12 0x2ff13b540595c63bb3eaa0377396ee9ce17d9b8bcf8785fe272046d1b87cf9182d37007812d010ac57058ecb4239f702aab0ff0ec625b060ae793e2e8a01e04819f6a8162a5e2775)
(br 204
(k 7 12 0x8e5aea4f5f862b7232fc8e17e8e6f3a38b75c2bf691d41e188860e6f4f03efd067c11b18765f9fcf28634b2bb88e9309d05bc4149988ea5f9592c4f2f0314d239b9183c089e2395dbc2ba78857e63aa17e5705dfe7c3c03fbc633e4608d5c237f1040e6501cc40727b87e462aef2ea2695c417f4f1b)
(br 48
(k 7 9 0x9f0f0433e2727c5d54168d89f2d170dce68e3a462411b797502769930540c273c80504138760fc11510583aae6307842f0d05f82e6bd104046d3c07c9dcc07982c540c690680c31c13723)
(k 7 15 0x1d4540f1197bb5400e110d96ba8f8ea2a97fa88797511c0827008dc36564fcabddd67cfd40de7c3c9f0baa81b1bee9e5d41b019197d9266ab98ea6e8e27d56d4272fdabfc138ab540a9057eb52736cfb7da7dd3c3a93d2c75054369e5e144ed56423a93c8c1508c9f0206ce69faa0af28461cf542a9ede11dd4460d8e627154f1f72bafb))))
(br 48
(br 105
(k 8 13 0xf8f88d5bd6127c3c3713813b3a8b54e59f470a21f696a83e73e12aa0ff406168c46c0188abba88218d262583aa984dc0395f9c0737208fe1d039ceae36ea124f98400a08ff43fd189bbaa381b06c0441318c4ddd6fc059b527ce36818073fd31926626e47024f8d52ff08231935a84e1f33284cfaa87f22f15fb05e38ed71f120c1b0acfde85700a08413f10fc8c2070a9e8c241571b004aa061955457e793814f)
(br 81
(k 8 12 0x85b605d2ec2554b03f2632b83756c22128a28655581e61b088aa7978ded50543cc1537f08e155b79c22f070a9b9184f89d1c9f1712c25542701cdc3e6c2044121e0ba5885d4e1559fce15700693653855c442ba09cd2662178a8cae1228feab18978da79567f054de1de10dcc48e940de450246288844fb5502de1b07f454bd3c171072e4197c0ba93e409f886e3e24f8b8736f4f1d50228cfb5425547506e46bf0bcf82f9317c54bd1b4f0f2d)
(br 87
(k 7 13 0x178a88b94b025e2143ba83c271955e27472045c4f9092c25542ff03686d5bd09c6e1f30026e1f32f70eeab5a9b87cc6c5c2292cde05849707817c1a5d5c43011845e971b1f107daa9f5527ef44ba58ca152f814f0ffc17f8164e0558d4e6ea22e0daa22f3e034da062deacca15378123)
(k 7 11 0x7f5026e0485e7c3c2727c5c270867d1c270f9a05aa10cf84aa93ec70fe88e6a84aa81b514f8b9aa071bd043f5b1107a41dc0e623e4bb1b3816058ec1c820203ad46e05d41f15e88e770881882218ec267c31b9a4f540349c08e63b82c0c54170f8af40ee3ebe0175811b4f))))
(br 54
(br 81
(br 144
(k 5 9 0x126e271f8b553eaa6b8422f3d4f81b3f13cc3ba80d8f88362e220884876f2bf61)
(br 168
(k 6 10 0xc22ff08c1b6137204aa61271543c88f9c6337619f076e6011ba7c018108c3d174f818073701c22ab3f808d85e271575)
(k 8 15 0xf98bfc4e0257ed21501ba81b0a9b9192637209cc6107ee84b5507984241baa83c7c4613abc89f6106ce6eb7e139d4153723002ea2704e0d154981c0158835bc3a1b031bc27b106805040db28047cc36c7c412aa319b6230761378f59f101187da6825a40608d34ae20984242303105263ab0c0b542082584eb3ede11a042369018e94e49986053ed53123cc22ff0aec33e005bcca7f01c07a13b751be7)))
(br 99
(k 7 11 0xbf75432885f81ba89e04431043e6119b97dad481af10c81af5a8216c8f882475bf27c8cbef067c41fd21b54189ba884f0204836f23c826d42319424f2312fb9fe7096237512c7f40bc5dd50daa0b955445fbac08435bda823312fb9f3fd)
(br 105
(k 8 13 0x1fe97bb548f2f5d50c558318ed7750d52ff6707c71d547911c7a883b7507c63c1f104aa8aa7fe0be6521c76bb8cab6bb8c5755e3b08471e3647c412aa5f60121b6147812abce1e584aa7fb6b3e18c8c318ff4dcfc43b08d845a8186cbe0086cae7fa2241b5c11e29faabc1c03df86f21cf8b9c7fa5f6af417507fa22070fc445528f8aa87fb7e232ff00c82371e57c7fa1d8ca5707e72fc465f6b59f81)
(k 8 15 0x154ea7ea28a7cffc0dd45541b75b55783fac706e1e6aaa9ff8820dba8863e6309b97d8eb6a08e06bcb7219441b87954ffc1fd1434e60fc92d944b6df08466e5f635436c36a40946bf048318d263751047060ec6eea2351030bfc83751b6a846270bc46ea2ff8117e1dbcb097e093c9085f6473fce288a27ea3ff03f2c221258c2a25f6af5f0aa5fe1846c2381371385e728182e2ff1b0ec362a06cf25e238175154b57503babb5619f3fd0ff))))
(br 81
(k 7 12 0x6e0f8ed3cea0243e2d27099e7d540d8553c2f10cf8781de118c0e760e95cc584e1074bec611092c5ee26d8bc1c2fb3136c424b33562712f6f044c6ab0b4a21f93b0c23bc27f12dc22f07354219f3098d0a7a86a84874449f6a9887fe438b8039f0f1b03c57a41397ba7c0bcf8790e9f712c5e0e17751d4ab9f613fd)
(k 7 11 0x5793e1e0bdd453eaa0fa7dd41d90e7c3b08b4b54ab3f9dc0e360c81fd22a9e38496860847e45e3e07e5841f92117cf89e0f1ff85d443fc4b6a8962f430bc7ce117d9aa1b0aa7cf8aa088ba8cc81e3c83e23e19c7c47fea2d58f027675155022d22b81ca21f1b0a822630aeaa78c2bd2a8bf3cb083caa5f62a9ff8039bde504d227505ce122087cc6236154f9f2b)))))))))

set_option maxHeartbeats 0 in
theorem closed2 : ClosedState (140 - 4) 279 (0x40048100000000000000000000000000000000, 0x800400000000000000000000000000000000) :=
  (br 124
(br 151
(br 117
(k 8 12 0x2117d87320b787981e65b162a2213fd070ff024f125c63f07dd027fa9a0ace80b1d4c291b1490fc39e1a05878c3ccc41fea683fd4dc70ff42a05d989f3fd4d4f2446f17da8ec821c51893e813fd0f35903575412bc512f14f838513fd2dcd821c703fdb105ce90269e74f02f643fd358799f86a6b0d281c7e709f5f34f3b4438e9a0f30b3da3be1ceb09d95e1d60c0f367071cc7339025d491af9b04983313b47ea63c19d83cc0bcf87f5ed078c1c883f38f706306669b11c760f3a5e36105)
(br 109
(k 7 10 0x249c55c71230c242214ff43cc24b8c3ccc410a7b641e6e2fe118ce0e03cdfd8414079904bc46c9293e7c0799cb080f339147641f12d82c5b0587c816922df1a79fac816119fcc42cda8b27f5b21a7)
(k 8 10 0x9e7fa758b63f4d230b66a426d8767e03b1c3f03a78e3b242094d9365075cc2424287f29a7787989a38cfec9ff1bf82fcb2778e3ff19f81de3bb84d7d1fc0e7781d371d6c869c189371c3f10a787e0967dae3fdb0e3ae389f90ec83fda9883107d371ce718c7fe718c3e9a069e1086f76791a6ccadd397e18d337e0d6321563d93f054035897e3fe75b2310a073fd00c0eb629d3c3fd959213b51)))
(br 166
(br 127
(k 7 11 0x5b18390e51c1c39112d09e3896494bc05a78e4392f63072423f118b03e492b08cea409c9687105c0978287e0fd441e68b03e41ff2a921088e443f1fd83e41fe72116728213e2dc43f254820e1e65efe278d24a3906925490af55551a522ce4840592834cade8d2929e4c81f245b4d89c9f8d6512317a9e7510251b1392d3b)
(br 157
(k 7 10 0x17e0ac818b21783ca87e332798bdac08e7c739e6d8ff0c3b088c839412f8505adbc30ea5a236d8c9165e0a01c9446488e4b4950f40e924200f2b1e6ff12a9e0c8032b1e01cfece4bcd3e7e09283813d007a8f8ca906041c3fd35a14e3a13f2f0f3)
(br 167
(k 7 10 0x42f490a07ce415a4428733aa201fb1e460398d3c727e039699de12742311ce5a4147dac5ea4494475fba8ae274bccd20e7739410ec3b18c69074fb33845ea2d0f30e44f1c9f839691798f97e07f8f88692bbd259d95)
(br 177
(k 6 11 0x1dcec95e1017c25e058166e8df207391187e93f84772541cee740b1dc285a2f228731645ad8562d96a2cbec8b0b05)
(k 8 12 0x1da7413ce06bc31389790203e25f02720e1e601ea3e723a87503359cc08280b0e677841cce83207853b3849e6192541c3cc1e8c902396905bae160a0c61e65ea0f88573e266bc3e0f81f1cfc0f33d3b01c7736c1e741e7c205b5e2b9f00e562dd736c5a2b114e4f4170efc0be750b166502c8b9527c413d0e62e77843f17846210c4fcbd4234e4bd3e20dac0e7bc20e604a69f104f431389f9687981fd470b54c239f05e41f087d80e0643ce0c3d4b67a1a47c5e2d8b0557)))))
(br 161
(br 157
(k 7 12 0x7402074fc946b1f7104b61d4fd87d40798e87ed7621bc1e63a0202e1ea4767b589a7fa01895023b2a9201c3206018642540ca8e99e0f508ca25f9f818c2239fc0b5c7825ef04b1e128fec40c3bc8e5ee3ee47b8bdc3d407a83c45ef1e2885ee7f62060ff85c1e2169ce7e8f02d6722151cb62c5ce3fecf6bb5)
(br 169
(k 8 12 0x1627895a4721ebac3d11130e40f91e9f6941e87e8e5a40b4787b4b3e1a8063a2388e1ea1e81b5806134ac644da55307a1fabf69492303a30b5f780b473706fcb1952a687a11a9585a46587f2171a4071d8435c79c9964de38a5013d751af6235d1e3cce1a51c6a035f0214b368f2b0a501479e86b96c26583cd7f5f3e0d29e9b47958d35e5a82f11f569751ac4769022d2ce359ae11698f391f2d)
(br 175
(k 7 11 0x1e872264f6947c8c8f5a8e47d1e929097e590888439e11c37ed9e301dc62f1072211f67073a20885e397a89d23936fc5f50178e5222fa1a823ce2fef4733a18c1f640cc789e672b54d3d3f0d46901fad23e1a96a8f02019a43e1a4448e009ac0e3f3841358d69e3e10e3a691e359c8ce010bde3c7c619f9d1c6ea39d92d)
(k 7 12 0xf8cd9f81ac0ba9688c59135a55e298d426a996823691ced27a22321080f33d0f86a4faf016938e5a1a6546a460e26ebca20f494843503a3e2359b17ad29e7e2891ec808722c87a4fcc888392beb130355f99f017b35e278f43d28df89a45cef583d2f113e9f161ace5476464fc990d427e818d5cea601d243ed652a3c74ac47b87a8ce069f3d1871e39512363))))
(br 111
(br 157
(k 7 11 0x188ff4831fcc283fd7500a783a3fd0f30ff48f1cadec83fd1f718c1e61fe8c6552407dcc5cc816b3649eb71e359cc255b39062aedb024c7ea7c586306c60f32f0709a0d78cb5d77104f0f56b0f3630ae9a4d87fe73b2135cebf62d45f62e73ff27f3d3d6c0c6b399b216b8c7a1e60ea6ca83fe4f303cdb3636a22f644f358a68feae30f3196f)
(k 7 13 0x365c6d5c21a4f4058384fe74e817b2d25a064f49d690397a888b235084b36a03e75e702e75a4469ddc03879809e16f064196f038de6091ce9f021baa3354fbd6911010e4710cec9b202cd53c0b0d4b60b71b897a803cc3d4b64d3967288be9c2d8b22fd8c84a782f773578d6092d8c9cc5818079cb82e9c0b2f504d83511343ccbc12ec81fad93907fb3eaf4f8b0763))
(br 171
(k 7 10 0xf404a5050b202079b8439064f53414b4391689e391310c59b66df082d414f44e2c7f009345abf87987f0f33a8e7643587a8b509ef03eeea390307ee6e3080b48296c09b603cf8c7a422280bb7c202809053900a7a26218b251fc639d18c4a9636b661ea6bfa781040e540bec0cb5b632b57fd951)
(k 7 11 0x102220216c6e7235c398b3d31c1e75e2641817ae02c17876ca73f9084fe10670fd527658c6cb1bfc587f1d0d4dc3cc0f316dfc84bc08b1831497f022c73a0882139084bdff1c110b65e3f516c85fc528988c04c789d4b25ec69e049251cc5b1861adc782310ad9c88b632f7fd95107))))))
(br 127
(br 169
(br 109
(k 7 10 0xf40412d1dd46703cccd543a0e458070f3058361485c5c08070f305a48a80f3058381e67a1c8962eb40b0b4faa50f3047398f88e73e1e60e258aa52cf98b061e67b6e025dbe30b20c25db4b09472198a40e18d360d562c0f51278c57ba968df41be8e70f49230f3d5)
(br 113
(k 7 11 0x3aa87a071d47d6dc08e731f5b919c1cb2d360c77348faf1ba8be645934fdcce158faaaea8aa2b51e6c29555342aa602aeb7209b4a0b2f15507069e3751f4ceabaa9217a37e30cc3b72ea1e808920b0069b6e066be6fa8b395525)
(k 8 12 0x6d8b7237d16a23ba8aa3a0c9a46a02f67a132af488082aab022a92c584199c476c076b429a394ab53507c46a3a76aa0c87c3488d68535f72384d65cf9a9d80bd8b99f02c0f3088a839dc879b8f5423a98fe23838a9dbadf829cd9d8772e1da44cf320352f1493b26eb467d555232b054ea3d93fc378edec9fe5e20fa7c0f4893e7af61a6053fef404db03e0d8246b3e02f6479c82a1edb81ad2875e19a8ca99d8db4901539879a7ba7a816679d8c83ea9f7dd575e32d)))
(br 157
(k 7 10 0xa82a820798382dc79f86851150e20f39fb703cfdcc118496cb773116821b72a0e22118bdc455940e889163f6f0761ec46772a3b1e164541145b7c890251168def60243a224618cdf2ee30763c6f0a876f4fc64152f01)
(br 161
(br 154
(k 8 14 0x1dcdf52cec73f19e3f60cafb91c1927d24d5ec1251e3f15f71a4a68e02e7cd5ec0a6cb9a928f2308e357b26c8e94ac27cd4df61fb7b25c8c298d23f6f606e549969238f11c4642964fedc0e94d543523bdd2a88ee3b82c7a9b47005978a4945540f8a38d495045153094fd2c02e5cfc6905fa03810b4ff8b25c9f4792ea20c91cf5ecb70f6f53fc47b487ab71b0a8df21e9acf94ab71ff94a7a8fe30f2d)
(k 8 11 0x1d0562c0a8463a0e4b03b024b8b5502d75770352d751d05a1e017ba5aea2a119dc1f8ba88c748b1599051037b00ca2467712407a51501fb7b12ca246928f1069a26b38560e51a51d55530d499718477b5503294e32a81bb803df88b85dd23cb84774e780c2c1fcb866693d2c53206720cd4c0e2aa3d28a9b852aa8183611a5db8b72300f7e0388d4b2e032b458722087203d2a7b9ff89251970e40cd5b74b1565))
(br 125
(k 7 12 0x9fe6e2a06997193f02c4bc09447e329fe022256801aa9c8729fe1c73c68ac818b250b4dc55cbc5594ad244720b1511e724ff074955a1c874738f0355b29819cee62c8eaaea815ab99824ee95c2c641d0191ca1577134c6e0b59152f06e17a642c541d39c780a87b88150f19013f63)
(k 7 11 0xd5212884f5db3887ad5210fc2edc6882cfcd5910fdaa7107f6e398dc1daa9aa2c607a2363b701f22040e0dc6c67e1e60043cc6a8ab2805e39b6a2ca0841e7aa5f6e14c6e2a1fe8bedc01ea894730ddb87105e181e60b0732e3ffcf02f6d1c55941d2c2dc57ab8061d1e81eaee22a1e65e03c540ade8883d1f80bb7a16f1a469bd1159012d)))))
(br 151
(br 109
(br 157
(k 7 10 0x73310c43110c7331db9d830ed21d138d3486055cce34d07427f8fbb9f38a7ed27fce98e393a39c21035b230aa78128e8683ee389667dcc1d0636207aacb99fe8e21e998a87980ea9f6cc41d1f5cc7d3d0c41d23610f305)
(br 177
(k 7 13 0x546c0a1cc7ec61e60976c869629d0b06c7047bb98bba82e4a356e43ff5a92aaa58a717095aaaa26421f82d81aa873d5154b390540306c044c013f4f0c53f3548581b15431cc41e2828798e615312d0160a12c2c1b21651c4620b15122167780c911d20dcd358c4b00c01a68e8dea078186baa0f573630f323)
(k 8 11 0x2952c14d530862057502a53b998ab9c8772d8ff42425857011b652dd39080b15c6cc639c0ce612dccd56e9c258596c1b02eb40f363096e6b66a0161e7627153ab8653183cd244cb2a5a69885b310580f05b08f43cc4b05848ce4ca5a449f6a8fac2419e879a6829187fa274a4079859cd241d03cdcc2bc6621c7b6a5311ab2208e62c22c51f578c2c0738cf40b61063c63981c3d4d5205842d1c20ccc3efa20d8411c1ea9886183a54d0f3052d)))
(br 112
(br 113
(br 154
(k 6 8 0xe048fa84da7038d8568483b78541f10fe82c9a4c8d2c23ea1347dc094703c182859690d8d21b353b)
(k 8 12 0x14e0713ccd5171cdd465a6838294e0f5342ae600776ef3f913412357526c135cc7d69ceb26ea8b82cc803d68e80ba6adb99320eab60c25c7f336550703f5d4674c8ba491ee3f93a84d99171f505612a44731016120e0146336067174d05035177331d533c6a1b02e0b8191f9c2435015be9ae74f3214e9a59030a82d819a89e6074d735505c17090251c739fc84d052d81a8bcc98e19aa1f571736165))
(k 8 13 0x5802767e06cec26b9ad9083890b087e132e6b6434e02fce557593664052d8388799981475841b06cd404edf40501e626fe0fe4d7a50509ad21a8d809d9e84f13135941329ae6108db298c1371c4d32135cc06135cc7c26ccf798d956e9c3bd6c36ca0e8994d1b013b510ec0b00ad21d1646a36765e21220a1e60f46cec4c310029a763f9644931016331d3b0f303a6b3b19c3d830f3134163487f216059360c730f0f39105612d))
(br 100
(k 8 13 0x17e7600b6d7f4e02bf80e809d8085dd941c625c84ca6c19e828481feb9b08e6ca1d85404050142a027a4f1c60a0bef72e6ca72b20a9cc2e755ccd515050c46adc8385596fc074ec2c39c5f544d09baa3a9d3fd05eb4b0ec16398e617b19b0e61e61dd0ac4f40e9fb83a32150c41641b6d35cf5405f9c6b6a0133e0a7fa1fe87fa0bf383ea8135051d0636a05f9c1f535050d40fd0909fa9fb0f517ba7daa2e7fae6c201e6e339acb78350f303a6a160a0e82e415900ad21d353b012d)
(k 7 11 0x2fdd60483a58aa2580afc028ef59d8028e9cc5c029cc5c4c09f0f350f3050549f27ef42661353b012d01d8e8798980b9e898b415fc094c22e1bc840a094f564040384a7ab2eb554b086b2059011b652d90afe9c00ae62e02c7b080a025a18e9a854eb9818aae38998eca01de36131057fdb))))
(br 154
(br 112
(br 156
(br 169
(k 7 11 0x3652a6f08366911194698f03e435d7a53b0710f9d37474089fb81ebde0581fa763d83c4775a407abbd340f11fb87dcd49d34888dcf8550e868e15701d346c912fb23c4da53b01c2c9d0ac5ad22306046743618cae1e088d8aed3a6308d3a64e97e97b86913dcd584059a8a5e125a68391c9d34da4472c0d1869a0788ce8074d03c45a43f4110580f11691549)
(k 7 10 0x59b6960e0d98c1b11f063201d240c8dc7b48897a80705b780f100e1e21f3a0901e320b1b11e1012220ec78121d9117bf80b5df0e3c77a50587a0c81fa0f9d110f4d46c26a3c641603d28e8039abb8e7070371e3d7711693b))
(br 111
(k 7 10 0x3b0f5530ec6d3c110fe1e6de0e9d80b111d8dcd8760b1ce1b193bc1ba7951b65704888eda5240d81bbe23ee1cd85be5cf1e1fa1fdbc2f0d47d53ea60b40e22d24e9a47f079b982f5113fca8a8765986f93d49111b0f)
(br 101
(k 6 10 0x54772e379e86f0dc788a61e8d87e856544b8f5b6223b6939c3b088d8593b01fbce22d214c7d4d203c1fa2236078acac78ae633fc882b8db298c1b152f)
(br 91
(k 8 12 0x3ccb495e101c03ca8798fe5f603e74d203ca888a8532cf09bc0397a82fb21115369d941f106a17ac87994a0f8a0c67843d40f4bc3cc7397a94b2379b04d7843c1e9787a8a1ea9e4534140b29a0a5a115369c116953424d287f0888d8f66fe68742d05264f41b0e8351b0a8381f23f51901d08f38384d0f30569491a469e701107690aca89911265346e3c1de6469738280a362203d79c1ff1d348051e8799c6d341ecc81f2d7022fa2d830535a53b)
(k 7 11 0x3e2aa254d23e24a8788a61ea1fa03cec405709654c95071de3601cbd654443c00a5adf2d21a47ecaf6f91b02dcb0b00afa3da53500ad207a874d20441c565417d8fb80e190f50e80a0288b4f38191114a6f3d4d1b0f59a668f40a3ee1eb340a1ea1d03a0e051b01c0f056935493b)))))
(br 109
(k 7 13 0x15aeea70288b0756b181b1531845ab8d8362a0a1f8798d21f8c61f858a818065999a57a74581d944f8cd664a2fe917663e0a369eb20a80e128dd394e0a81fb80c94d425091b07054538f9444a36b2ca4203f0b4f1506c4307053e114dc4658783ab8a87984fd0f086a59b4b0c3cc05ba803570f15083573d15c16c35a0a5a15a4309079b18e20a08b034f7112a0e3f0f3157f)
(br 115
(k 7 10 0x441c4286c469c18425bc9d4288bf85a7f10c2aad02e4a4e878d888fe0e80e2a1b11958f01437f08e325055900737a7211bc0a5a6e8ea6a4183c5c25055d5243a97a89b4e1f6044bc3964a82a2e409ed1e3c45a4708b808a1d3908365906f841a8760414b42c05f84441b638dfc2089021fe1052da5)
(k 7 10 0x2825b28394a764215dbc0a91c6a0e1e6299dc4f8793c9f611dc3aea6a7601e6cb353b0541e6927083cc098b01e6d2529a9d88e27cea766a1702036a7c20dc58133a9a9d8f82968153f0147e2d4aa486f0a9680f31f1279fc782a6f917f))))
(br 157
(br 109
(k 7 11 0xe208dac3a1e6c65b18e0f31d20d161fef0873310f33f0c6319d16c576d9889a5b1245262c78e1fe96d3d441c631ccc4611f8c2131fa68c607e52c6633b8e0ff6753c6b0e87307310e6ea1d3fd0f343071059d0c255c722c1474050856c62475a0396ce203904e236dccc674105ccc4e30a15d427115d4263160a0380387be9e87a4603f3c410399ee3c21c872230f733f0f315)
(br 112
(k 8 12 0x51098613b05328620730f153f0f32f52bc3d1f02a1e67fc201803e16b0e8dee60556b0f32f51578456546d87c0a9fcbf0954568fe0cbd40edac7dc06ced6b08ad0af0954731d8aa079b98a81a55ad2f50e67e07d5acec0783f676b5870c03398e61d1f53843987997a95456563c510dfc27e03d43f0fe11509d05610223f557022323e6fe1ad910ac30b58c35a2a8aa48133095807152f51f04cc703d55a1fac2a20a80fd7361098d7c718e0c150f32f53f39)
(k 6 10 0x94731f70145410d85cc4ea197a9940a0865ea655595491350a17a80f115e19d13b5a15050e69a17ac29c33a4e8222a0b86075350a2b42a5ea568578676563c43b5)))
(br 163
(br 112
(br 109
(k 7 11 0x9a2da786306288ce0f0f303cc5b05d38160f359033f03cc6205ac8a80b0f304d610f31842c142682c74c6b405a996c12304166a0aee61d350f30ffc3a0902d5f9c19ec452922b4d311cc3a2682c22a68c417073a13416069e00d4c35730f35916c1f703d79dccb2058480e9cc3ce0c0e986e61e6ce454d05d5)
(k 8 12 0x91133f114453f01413292cf4aa6767a03cc17aa058c70385ea8281d0779cc30c82c02c1a6b9ea8175a620594a495303e4ce294141706aa275acb63da754ca5478eb084cecac4d0e20e2984f195bd5a70979526432958f533b5103cc8a4b8f5443b0aca81183045442c9d93a0f3159502a220a9883a2a985ace701a99de1c78033f08e036b3b16ce62a7215e0f5a17899a07c73f0b2f5))
(k 5 7 0x17a8ad27454bd45c750869ab2274bd4ad05113d017aca7bf))
(k 8 11 0x7834c84a97c2188b49617d82f841405097c220cbec6e1b8582dfa382a882a73a118df08624501e5a0c9ef082ab89608c3f495058ac070614c2f3d0f118d8179e92a5f0816c94bd140f4bc6f845f60b05590b4190ac336628e0c820b2e4aa532951f461f3a23c2e1e03e748c6f84b30420f0a23c3c46363a81f18f5eaa81bee0e8e3c3e74bd46906ed20c8ead3470677ad8324ed282937690f1a48e9d0b0511)))))))

set_option maxHeartbeats 0 in
theorem closed3 : ClosedState (140 - 4) 279 (0x850008100000000000000000000000000000000, 0x840400000000000000000000000000000000) :=
  (br 157
(br 176
(br 169
(br 109
(k 6 10 0xe9a84f32f9451d2321ac62266a0d890d4351901166321662ee3193f0b3161ac64fec42253031dafaaf16d0e5b87cf47dce91f47c441f5333)
(br 118
(k 6 11 0x17d8575b05d29572f9450276a5d8901eef1f01ea1e3fe1766c488e47d6e5d0f0f107d22b70d2d461acdfdcb548cf8cfbd0f1f14d2abab66605f6193f12c88523f15c25330f55f01)
(br 100
(k 6 8 0x3ac663a0103c4330def0661e20d1d21f63a1a87e1ea02dfe00fb17e91a8e86a033e066a61ea0fc6434004fc64535d350f)
(br 112
(k 7 10 0x1848a06832260baf8826170f9004cb6bf73e7cc3c7c5b0681f6132d97986b5b05c340fe789a7c81ad6c7d3e45f61e9e62e4610f0f10645f6b62c8cc349152adc4fbc350fc64068c8c1291acac780f1f01eae7f22a501)
(k 8 12 0x1164a890728a2287b80f2d05207a799c89a987b0a44ed62c7c2555c8b3f7170e81f29f0a43f3c1a87e4bec53331ff0fc429898fd83dc61098bf785a0663ea6260cd4d753cc124fe542d0d4fd7d4a035e079d6453ac3f451ff170267fe3f16287e7f204c94453f17ef027d60cb0c0c1f23d832273e05219eb0b4ce7cc1900f0c2d331ff0f03cf60647eceb1713ef1f1ec0c89832f63e250643387a48ae191bfcd63c19913f013d)))))
(br 174
(br 116
(k 7 10 0x10e720ffccdd6230332f5df4b8ffcd8034100ccc0e78e1d5d6c3500c7fc078a355e1c3501bbcffc3511aae0c4bd73407833a1145ea43f18be3f40fdc382d2f5235787f83f635bdcf0f0e233e30f71e5e03f44e333758721fb2baf13)
(br 131
(k 6 10 0x295d4391f9154a7a1e89f9e1e81f9b456cccbd8dcf3908aae33b58703c0f971c4a5333d2f)
(br 111
(k 6 9 0x801cd9d0ae1ff0f115d6262b809a85f8d0d0be42f87c686a27c86a1ebe0252005ec17ad9c8b32f2f85e5f8fd0f03)
(k 8 14 0x43d4cc82294a6744f30bfc5a5ea07a285eab3047de0fd1047de0f4f30a4134f304c137f70f91141894b449e6261fe0f44c8a1897ab8c3ce73c7b0bd4b4169ed04199f9b456c2d0f9103f29e6031da26450f913cc621fe0625ea5a1e73864d829570af0e66b677833388fca7988dcf0cda30eae276a0753ff0f2d3d8394f8020d0ff07ec3d5e1d7c7b03cfc4e3972744f32fd018d615bde7c7966853d2f1f))))
(br 170
(br 189
(k 7 12 0x2f5220bd55ce61c1930c32fee26099ee7c43daa3c13229c87f92a17ae188a321e19c3fc1ac64f6f459a081c74bc3d1785e87b521c1057dc74bc64947b579220bd4ffc2f557114c27a730e5e874bd0c21f3cbccf135d)
(k 7 11 0x192b8196f11aae1f929130d1c30c8f8598db70651401ac97868d1b10c83f22353c720fcafb8983f217ded472ae8a52e60cf291f3d118470e0e47d0eb121d3cc22f3c7c469cc394ab8ae17a1c340c8f83e462f0ed1fd187cf592f508c238f5281f8bb7997dc463217db447e0fc5eb23862f05f96179285e7e32b2148bec119485e1d0fc81eaef3d5f7196f01))
(br 171
(br 154
(k 6 9 0xa50037b5f707fc6019e87d807ab9a74f44f907f194af83d3f33feac40f5718921e532a438fc2f1490fdede62fb88608f7b79879621ec39de2900c493d5f73f0f519)
(k 8 13 0x1e4383f2822603ee40eba8727b7a0eadc13cf5feef41107506e4bc2dc3c3c4411d610ac1de3eeb14fb0f507904f443da8521ef78c8321c8fb9df636fc626660e90e1e8b82e58b44e4741d16425b18d0f2f0e4391d07a722f0f450ef3d190667b6e26e60e8f4450723a5610474bf449d0ff93a7b14878874cc1ec3c66c2fd8788795e3a060cc333d3f30cc333d7fd10fc60e978f6c48705d3e4870f298d5f))
(br 167
(k 7 10 0x29634458ca28325e1581e7a07a280c8f9e898218caf9ba4bccc5d2490e05a1e07b25201a5e0617998c85e228bc34072f3174ccac078191422c5c0c664a17814afcc2c69140f331f3d5f0bccffa0695cac0fbb102f437f1588c80c9f8424a7a1295c2852a19e81e56661e8be114f4650415d98b197490f07b2e458b2901)
(k 7 13 0xfcce898139d8d0bc741f918194b87874bc3447c4c578d87cf0c23fe148bd634874e9360329316479e053163f2ff60fc8ff96e11c5a1e344d3cc2f505f1ab2228458f8fc89887398d29730741d2f915e2f130ee880f290b11d352f0a61e357c2f22c45e1e7a8fc826af2448fac14c381ee1e07b87a83e492fadc61a497c5e888a2f21d1617aefdfc852594f111487c32b8d0d))))))
(br 171
(br 178
(br 193
(k 7 10 0x612c43de32f04bba0a28c0c04037307fc6229588a5e26904f41ff18ac812f204171780494f57dc9c4571839453d02f397450b6448968c5c04bd0c05104074de7046457d1e88a1f81a24bec5ac11fcf1ea5e39cfdc7db14531)
(br 200
(k 7 11 0x1ccbc050fd8da3ee1541f3e5de72d1360fa9c9f97458f185f762c48e86049c399781f23f31cc03c60508ec4b41ff18bcc592f10ec4a105af0727e5d0f4012f81270fb057ce50d88459f73311848e2c40c2f9ccfc7d4051791604e405236b)
(k 8 11 0xf69bba0ad35044d2c5079c410cec4bb4d105a219d882721a9a6b79d2820899e822d12f0474f94168d788a2c53e40dac68ce84d2f4131245023d0e5025e2b275f1ce5e3457c4133e31e82d33590263faf0ccf40cd7debc337b18978b6c427cb582db80151cbed429d1f700a5f605ef66f5475899ee8536b4e962664683f2a743ce11ca69a0ccf4fccffa14cbc4d2b14f8eec0a5db64a12fb103b5)))
(br 170
(br 184
(k 6 9 0xb1a10ac7a2fd3528032d229a67e1486f32fb949ea1ca86881d88611f901b44a6dc2f07e514ef468bee8d0ffcf8438d2510c3d4f4430319)
(k 7 11 0x300c1945e7114159293a799764d01ff39b503536b34423cf88ebbce530725314d3e644b70fb89584950ce884e869e68208db41901002b70f1299763f31b44f62065a00db402532b14c018c9632a027a08c564e1f47206da2680d4ce910f9c3d9509f8206025e0e148294701da8644a0bd1c2fc9697e81588a09396a06ba2bf8c192f14a8e5a8185e29193d4333))
(br 174
(k 7 12 0x143d43d0287a05d32f1157c01c280609f799da81ea2849a030f1374cbc01cd8e6410440c3d7d6a7e178a5c62c4bd4ab53d4303d4199ac3d53482277749de735905bcc0bd35ac0ad3cf9ddf0a1ecee98450f3bdba02be00e14229ed1cced604cd274833601e247de030f0145e20a778c272b130570a9d17c49bb533475d)
(br 184
(k 8 12 0x36ba4950f1ff105ba20b79ba44c0f57dc65a207abef3e1e8ff80e54043dee9ba951f5072dd208fa8fb8bedd1721f2a6ea092a3fe1ef747de7c2fbca8187e3d0e4bee9736a7c8bebd1b45f743d01adcdd199b4bee32824b1a0fdc6be5b9896e27c87d96ea5a30ed252f6dd105f737a9280d7c2958dba0836bffcf80e551cdd4890ca50bfc3e009faf86894f1816dd7e40112a7e1e06438320c979fa2802dd2c4d30048a134f9296706413d53dcfec6441cc688a2e0f2947b1901433d0f5)
(k 7 10 0xfba382f9b4977459471717e6c6f307e47bba26410064f300c1ff01ca9421ea0a48a04871ff07d5020881878af878256ed3cc45257aec49c0307a90213c883fec29a0a01afa38455f2dc07dc7c4ac23f29e66987e9f20f505136b)))))
(br 151
(br 170
(k 8 11 0x6ac85ea0968415ac2fb868265d6d164bc099e8bcbd4175620d592f50f8d05a39d794e880ed0966bc5c85259677b6d17a8e3210847ece4e285acb10710cce0d592f0305ea1eb0969ec0a5cc17a8fbb597d82f51f778429e6ae263f207dcbd56203006da01868385ea0539c9e60d072c49e62f557a10bb2a2347dc342f50bc1417a8fb8681ac8494f309f2ce612f503d433a7c81828308fcbdc17a8ff87dc7d68c3f17add91607030d6b23)
(br 169
(k 8 14 0xbe256409f7835c40d0fc5e1f078ff8267482f3afef473373009ef763ea891ff950be3fe1ea01a241ea2253e5342f710f10f046893887888b810ce44e21ea260ce2e5e1c43d4cc2f894707d459284b24383dc7e3fe1f760be1cc314c582e50aff8dfb767f120bd1c1ee06528644397ad49986b592a0c6041a6a15f421e508f917761ad34e238d0978187103ece20da1af0509a86c58fcbe243d0bd1caf269c41b426605c4d1f5f103f17762841a7e255cf021f7612f231d)
(k 6 10 0x3f2266d116266a0682c4be2db4d15f351d08703f36b16269e62c865121f903fe3125c716260ff8ab1207fd24b2465f761a0357f52a30cbc757dac2f01acfaa978785a2fd10b48b131f973)))
(br 131
(br 174
(k 8 12 0x1687e19bd9e8870fbb08fc004673e7af79e228b4633d10e3ee3187c0f870f50c6b6079e0f41f2d1f80f57452f5d3390f403ee67c75f0e439d4b4453f3dda85a229ed28452d03ef0e3f0741d457517bd600ce43ebf8c15dce41873901f9a0451f71f54da383d5c3aea5eaba228044500a7b81987a87e78024e17a81c391f71d05563529984707013d0b21e07b38c1738743ec4597b1ce1fb0f06786c15501032f)
(k 8 13 0xfc2f52d00cbdcc17e781ca287ade80601e8c1ea41330d07e5ea1ca287a1f819787b594a0c9785a0e4f51445271c42788b8c804b462e02326a0320367425e3a17a0f3d4509cbb388680f3d332f6b1100b5a39775297d450d70e3a9f97a8e66b1740e3a5e6205f32f5391842f539dfcf1c68a2545dcf07ddcc3987a8ba3ee66725eaae1f87fc64e1778ebc0324a667214a661480b096802f6009f8a5610ae5212999ca29e80e03d0806d61c8721f2e30fcc6b193d07dcbd4cc018683ee0333592f5b))
(br 126
(k 8 11 0x5e06b88286d470fc343f1304ca4c411cbc2f130f50bd405e2e3c0bc58197868cf1308b8f1317869881c40e1b1e0e22e1a065e2203dc3c40f10bc3d44c438bef40f5134707f1e1f8c9174a1f82e06119521917b32f0d056b1b407f435f6a0d1c4210325f16179f86d98b5211f81798d6847f6b5e5f60a0a5057d014ac8c0bb59ec06a481a3e4a2845c068145daca17b1ac050c9a92d98190d072f111d)
(br 116
(br 170
(k 7 10 0x12a330ae5ea77d8814af11cb4cd644a84efe215e8856226677a9838ae2b8cc82e73bc574153d139ed4138384e09e548d5c44a4478a7b29e09ded1c1387884fb27214cbe427d914c4e3f6299b47dc07e72303)
(k 8 13 0x3126c266a1697c4e0705ada5f0ac9c0c2315f7637a83ecbc0c1446b88d4c4740ac3d60405ef6272b4d026561ea1183ec64416926c42bf7ac8571f77395e88272b8bc272b95e985e4f70b55c4f82e207dc6a56579ba38d1959144707dce5bb1b7a23cae87035d10f1272b09c389faa043c48e6c1f1ce319ac7abcac4c37c87ec8c46aba080f12315dbcf9c4eb3c3c41f8bd8ff9a879484e810adec0ac9c237b1ff9b03f6ff62c6bcf63fe1e0d5ec13d8af84e7bb51d0353))
(br 111
(br 196
(br 174
(k 6 8 0x386b51181f15f11cd86cf189ed43d5f7b0bd40f711c8811cf0441b825e03d4d4d90f75f0f07a2da7c9fd8813d364c64e9a0e96cbc910f39)
(k 8 10 0x30c3203e542f0d730810be443d43c458b8461e1ad60f56b0a5881a8a069382e1e87afb588a58938458b8c8085a169c87a4a1c93af8e88823836bc0f2f0644e2f286bc7fdcc2f0bc344d03d4bc1a2e078aec3fe06a842250934329f25e1ed62f83272af0e42e4e3149cb5afbb064115f010324a26864470207d934e435ca81a321e5e3a0a0043c23138c807b878082e4f1e05c9c472213da8b30647494232c9ac3cbc1797a9762f0501e2fc5730bc465927395b))
(k 7 11 0x17c3d011d07a7313138b171c79c7220200872465eab60748c377a40d351d01050b1758ac9c48924440f5b019507a731305e6564e0f56c0464139ac03ed62027a3a220081ea1798695a9af87a14e3c7a1d16c5fd5314c76ec3c5b16c34d3532300fb67af1286713272b04e128e8881e2630cf427ab653012f07))
(k 7 9 0x8e1917858af8bc35cc19a385615af8518c999786b584e0a58c0c9ab8b985e5f1d3110a5e1904c1a80834bcbe3a0061a5e11ccc23834bc0d7dac444f3006721e82207825e158c65c9e97239032f195b))))))))
(br 133
(br 126
(k 8 15 0x9b814b75a8988bb5059b89797a8710701150ae279948584bb712ce25e0e6e12c5cd204e2ed47b9103b45ecc94b3550bc47e2d4e00ce3720e5e0a6a1b80e0a1b9176a2609e6521631105bc05885a4152fac4cabd940d8580d35b5050de023d9724aca0176ff07c868043575b4a7802bd5c9282a587b80bd341c8e0f76f08f17c58068bcc9543ddaca715e2c1ee361a49b368b1d0500b4e09c5821a75700b99170f7150d29d0b02e2c2bb482e9c0d348d2ae05edc176935073723)
(br 151
(br 164
(k 7 11 0x428265222c0e2e0f4d8710b0f4e20e266a052168e348a41c1b4d8f48e8b2146929075708e16138e22e0e6a460d19b1e984a56c66148829ade2c4a4294d0fa7a8e2aa6c5892d540c553d35072d07ade0bcf7c63d836267a6606a267ae23495c23099ed1c0f45cbc464b1c45fd3d133507d9)
(k 8 12 0x309683dc0728ed64f5a1c66776309483d2f0613d332d4d014b9899e827bd410d626274d1cc38b9898424e8fb20f76f05a5ea03de140f7310d08c0f51cb4239eec978832c4d41b57239e80d9eecc589998e23484ca41e89a38133d0a62d5c34a648c3dc2c540989c1c30b98c4270f4bc1cb42f38c0d3d130f45ea17a8fa87a3097a49183d072d4d0a4d97b04f32958938c25ea5a24852162f52338c322f522cc2520bd67c1b19038610b293d13575b))
(br 156
(br 112
(br 81
(k 7 10 0x554084d0d1ca057ec14d34340f53914c3a03d54da44d4586c08fa84d61458b8693113407690522c16b0863229aa73613cdce17869880e6f074c436ca07b82f0d34b0829322f1ce555703535a4c517e1a98784ca79a980e5705134bc0d657531f539214af379e284dee0a038c20a9a2298461555769018f39ad85340557195b)
(k 6 9 0xc66c2e308a6070d55064992a82ec2d31e0c66c7a1ed886414fbc0f360b22079789b014664403d54d1c191d079c823a9a69784d5301c2e2f0514c8b0d150bc0d07316981))
(br 117
(br 102
(k 7 11 0x1540175d1c9c056106203ad9384d2083b2869571bc4f3574d1a4ae621783a98a6d74d89ac20a921380a27d709e6c13999e86eb473c0e9395403238778ed5345e0f03c063f94789add2ff69531f)
(k 7 11 0x4e2f2510641e19c4c41d34828073d5b610144e0fe71d1e3496c5d866c189ba5a87ba9c680f7209881eea61a678bc07d7754ed47403a08ae21209354c5714c1cc430a68dd5307bf18074f91281ee3e420ad2014072fd6914c03c887c84076117a680a299593e4261575b550148f61185061f02ec2932a17a84955af154ac0f700b625b1761690f4c21c53e0e3d352f0f))
(k 8 13 0x5e44a129daaa81d050534de32f41f26b98534147ce416a0d250507c5b64bc18815543083def45094d5c1ef6a2f079083749a0a7113c469551f11f09234828fb08e71f3d570711a4a54cde14ad81e12b4828f87b9ca2802f5aa8315300fb2ca75829c8b929a38a6d24e8d22ec229817ac105bd94a7b3020aab9170500eca1a45c143dc01ea3207ab48b82f5807379983a070d8ed196f65d9254b)))
(br 166
(br 132
(k 6 11 0x16922e0b8677a1987f8bd2d99d386653691f3902169552d1a40394c3fc536949004720cef5723482c045c952c0282c5c244347d42f024609632ca0b7b)
(br 127
(br 81
(k 6 9 0xb157053b132ab80f13258594802105ac3aca1485fba17a3858c8d24ab282c37205943d09c2637810b02d4d1c17868dc07a9051702ca533507)
(k 7 11 0x1c968b9911cbd8563d0674e72265c8e4392312372397b0563783f1296f93d0b29c059f89e9c898238584b45d9a9998a711d4ecdc4191c4328ede3e8827234eec1ea06d09a8397c084b3307a26321552da403dc6266653b29c84112dac41e18d998a7b37103347716f0826637068a781389067a6a0e5e178cb37a3dc9f4179e9c8264b290b25))
(br 187
(k 7 11 0x29c65c08663e7a2607cf514c3348d203948581c8997a9160a148e5147c8438aa83e202f51fb0f390e47c47d4c158f924f4010260987a4ca8560fd83a6aab2201d55a67cb448dd81e6914c2e745cd78ac1c03e9d1776098aa1f3a155a46502ca8a6290b074923)
(br 192
(k 8 12 0xe366005c400835c63df4cbc02d9e1802079b835a40a54cc40e0bc4c8ae22a83cf6390c3cb2f13051f04c071663d07d32f00571b30e88267860eb481e078661bf43e544e3c0f9107a6614ecdc40a0cf66e20e5e0f89a4530f391f06b87ad0828551c84c1d0f53312c417e99a54c1d24b48f03e440f5c89c267203d4c0fa704cf5165e05e8c0d0b84c3d41789c586e0c47ed4c69038d2a63e20bc1cf44517c589907d70f4923)
(k 5 7 0x15e3d133d85e720cf1e261c4bdec1e979c8f85ea911f45ea5e6904133bd3925)))))
(br 171
(br 86
(k 8 11 0x29958a11d09cf631532f04e72291a684821ec2ce22953039299e898393d7b0f45da484c1db5532f4d06513858e8dc271ba08690f51c65e9a1391ea1f77b0b5347d906953231a40b34a98052c6111cd2728a1ee017c625c2cac19059eec81387cd7918320c819e333271484ef1da89f60f913d78c2ebc35c2ebc397b1895898370b0bb0b33af10469050fb06c23859b948af0b314beb)
(br 96
(k 7 10 0x1c5f5a402d0da805279b5874e4691846f6a04f5c7a613947344377109c39130d2e74212c4c166941dd0c12f05b885c839788ed1c999ea6d2d1f645c98402961a6f56a239a4e5143dcb502dec0b016e35e5a99a471cca42cf44c388c20ad211cced4b4028046437b5184aad2308d21ee1493cd041b998c23a9b470b4beb)
(k 7 11 0x13cdac4f35300ace712f19ce32a1c8e31a02a9b4805a107406a76a0a4fd417a48a469056703d2fd34a9a5c43713847979a4e4f6a76a8e2d4725a5a865ec718f46453b513d90a65a30807dd85fe9ad623b29ca287b80749ed5ec530d8360d9cca87b71958c81d0ccf47dca76a2604e543887873c601dc555a453b52deb)))
(br 176
(br 91
(k 8 14 0x1e0676bd60f70e2333732ecbd8720147a2d83d84e55c16c5d842d8b60bbe2d8c9c87ba2814d3ccc6d429a2e3e41414816d4611e8611ee7a87c87a30ef8ac3fc1f1308f43c2132d39cab8323729d9429ab864e36bb201e9f0505cde3c291421f26b9843c14e4299887a8b33b5eb130e6010e54d6c6e01ee5604d3ecae7a2f53f300f532f516cf74c50f586a9e629abf1998c403d4cddc41b978383d8084dbf43f6149ec1335d706b2a0e19ed2722b99e6a1ea60f7052d)
(k 7 10 0x187ac1ee667301592ccf670c0d12ca72f01c4f64072d3504c5aaeca19867ba108b55c30a2ca402cf6c51667d62b82e4e89d88671605c869c2d22c1e2dd304c13210b0735370170d0084c8409908c25aae0b45c3dc1a43dd2c0713eb05))
(k 6 9 0x169a809c7b84d0f1396bd3035d6730b03526b896b48285534829710b3506ad25a0e2260f1171ee4199e99a84b389a858973569d937)))))))
(br 117
(br 169
(br 91
(br 186
(br 147
(k 6 8 0x6a4d0f2bc1b75bd0f50e5ea1c872489c6f6bc489f91b6b8c9127ba84393798cf8a2353034b3710755)
(br 154
(k 6 8 0x15e549a1a86a1ea4d91054753fdd0da8e4d1ab886a458a854e797ec52ce7e1a6e81f67e614ac81ff0f351b)
(br 196
(k 7 10 0x2b83ed6c2abfc9b6547d30d8d342bca8a61d0e79c634f94d910af2a072ab0e2f4db515aae0f717d40fb03ed1f7c174da7c9b82f5f507dca7be1d0aadfa174f94ddd30c1f72a4be534ad03ecfc6091a9ab8af550f70d19ea9599b51c6a2cd521f72f94d71)
(k 7 12 0x1f8727a1f8f41ee46134fc0f77503c572fc934e4f43f50367ecd73f901ee3d0f1ca2867269f8e79fb1bc39780fd0fa9fb69161ca461c1eeaa465f206d71394709b0e269e89b425a9c51cbd423039ce2d5baff6cfbd36a3d6836dd038ef598ebd3ba8e5206197ec387fc3c4279abb0f3c6c3a88d9fbc1beebc5eaa07eeffc5fe7207bba83ea47ba134bfd66711f75333))))
(br 109
(br 167
(k 6 9 0x74593f033c3311c6a4545980c0d0370cbe534b32cea586e25488e62675a1f6843ed4998d81f6b319cfa31a907)
(k 8 13 0x7ac8834e65a834768429ee96e1a5996f436a662546322419ed9c1c29a54a117cacf05862a2a705bc87ad043820ee23884f308f0c5467a79b0c6d4c0f3f001007743fe3f37115076dc008fd826ba37420de2fa36310c4b36367023a159e09772ae20e6a00ec6ce3786d3ed6441db80e53ad2ddbc42127d9bc5c40d6074f930c36b433b7312b40ec6ce54866b70398873b703ab58e445b9983ee5303b54d))
(br 98
(k 8 13 0x5654be0d6ec5503b711f2a03f65ea4383dd559c556fdb70d026c38f04c8a725f2e857392f853575d3f5254becee237e90e3f619ca875335f00353cf5d12a665981e34259a7c8bec0d640307e602335f2a6dc019513dc7e61997d85f64f3198ffe79a99e1ecaf580154a7d807b9fa9f98cf538a1f98029e20080f3c467ae21cccc70c6c2a91826958f04c8a720cc0636be07c4aa46ba22129be43d1f89a99e319e8fd90e2e0fe4f45eb7cc39c8263f43a6c3f93d2391)
(br 164
(k 6 9 0xd006ba6f5909bb50337addcc0330c54dee211c0d35b711cb6be0e21c3ff360d152af337589891c3011b)
(br 76
(k 6 7 0x76dc0edbee8be5d1117cbae2009cc015307ec7b171d0aa3f62aa796e95175b910beb61d03ea66eb130d5869501eaae355f011b)
(br 197
(k 8 13 0x451139186c636ebc884f6a067e5ab7831c34a9160fb8181f7393d99dad68139566c26a600ce446b600ce4ea4d918eae8d61d0341db5330c64e03aa81db8461283b5a37ab774ad710b75a227233c74e20e96c4574316e8c6310db72b46b8f47387393a998aa074e42e4e076b9f609ed522073783a035ac3b869503a0603a4e727b33b5ad02301cd84d4cb60380c75743a998d61d23b73fb)
(k 8 13 0x1b915a8aebab717a522eb19429ee9f60131b6b254351b1da105413008dab92207aa55bc41cfcc11be8535e630e652a116c2a1b575f906c29b55baff95e5f03eedc1d9c0daf8376a1a95d74290aa07436f1600af43e256b682a0721007361d5d71036b72322c7e8a4ab0facc44d96d745d5f0e61a1bb72ec8a2d81829af3a99da8054367e631c3912f831388ceb4131bb500e0633b704c239b5d3fbef)))))))
(br 111
(br 154
(k 6 8 0x37361e8783d0f06f0e3c0395f1cc33d9100f351b1ed0e2b8d43c1d7c37ac883b133839784a1283aea23174d849af244f45e1e8769)
(k 7 12 0x2e4a390738a359a6de1c128e5b6bc6357978e3489eabc5919d34bc17b7e9bc2f912bd84189649a5e1b761e0cf8a1e391e867489c9380be3c8b680d9c9a71ca1069ced36ec22485f2fa0c4fee0d225798d9cbc8c62919d449488693f9719c9e89ee0366a6931cd17cc5f37d6298e840bb58063a3080c5f2d29a5e8a02e9ee0babc884e723a89f1422a4a44f461afeb))
(br 116
(k 7 11 0x453911e4f1c8e3378a56158d3d6450451b48844d43dd44704cac092a607695535c4fac758da443ebc9f14c2208aaa286a1a8381b355305f3454900c6706221e5e2d89611c7d41ea6111f1458916d0691f5cb00e3eb8e0fae2aaeb8ea15a449c62b1f5ccb91559b23)
(br 96
(br 151
(k 5 6 0x5498cbc37eaa8aa2f5e22ebc17c1b399801c1a44bc35af0f)
(k 8 12 0x378187847019c80e6a560e51c6a8a0380e1b3501038e28c4d4bc17959141e721e8661a80978d90e3d0221e452fadc311ce20300df44700f4f91d03391d2b61d0788870f0300c046d7c05eda8e5186b88ef575b05e6a3a374063ade178ea87179986e06376a2fdc5ee7a9f52bd06579488e2911eb407aa39c9587a8a5787998563d0ce0f6d06aceab5e229221e672f0311c1b2901ea8e1ea6be8bd40f50686cd4049b438c2308e20f5fe27d94d78b1c50c22e3619b7871d7073deb69))
(br 151
(k 7 10 0x218721cbc4f9163eaab5e1d78d22af0f4e37583184373e2682f5e0be4429af1f51d45f06ce664f84f935911529a590d03fe6a360d644351b10e3eeaf0d6447d4612a4342789a8dc19993e2c87a6b2235b083f60f47ec0f7554901eeaa3ea1b761e1daaa76b0be9178e1561c33bb5358644245566c7a0f701a690f1356d852413075761e99b08c23d2f8323)
(br 156
(k 8 11 0x3e542fb0f70c3301cac8a9437554662a987aebda42b22835070f2f02b2f300f8e9a7205f1d8a4602da6938b60f34b09ce3c389eed73e8bd719ce29e859822612f96b10e5f2d29a2f99bd66661343c560e5f0617831a69e8bc3d0d4beecac1e9c89f2f0f01ef3fa08e2aaa28112f0bc1c179c85e1e3ee2a91434b887e2818171a41d8a7a186542969afeb05b550bd29de4d07e18c25e09f23055435344d5b0300eaa61eb692349)
(k 7 12 0x2f0bc3d01ea1d06a98f4d6ec3c1c81eaa7761c81e6b46560310f112f04c727a8a3d83c950701f2aae2ccd45997e7b0c0f43cd655c407b2a6a1ed202519ae1ea3bca4d2b6088f411d70f23)))))))
(br 181
(br 109
(br 177
(k 7 9 0x1b87e1e20f87f67e0600d6d4f4415c182b8310d883e4530e47f52d167c507ea48d8836d10f90dc035b678f501e1f22d87edece835e0017f514cae45348f0fc043e4010fd7ecb77b0d4723f416763)
(br 192
(k 6 10 0x6801ebe38a220653b103ea063181e065e23181e073e56086faa5151076203c025e6333f3110fcd8cf43049404462486e11031263c7a1e23cbc53e3d2b124562718c22063d1f71)
(k 7 11 0x3099c14dbf46ec435298cf452b798dc46f528a6621ff54d8cace91d3a666269d28d39c675a419c9f9958c537d8788567f20fed24074bf57c4079fdc7fe2819067b620343a063a5f404150e81b5b1ae2221187c01b78a7a2ce0064ace2dd1e4693622448c633e809e823f5f494044650b443db3a48f47dc41f0f71a3ea2447c865d53568c23d392b47)))
(br 159
(k 8 12 0x2b271748c5f11859112703046ba25822575a7f258aec23134aeb48611aea98662e91801eb9f5243c45a492d4a57b203cac2b0780f8d01aeeb5241657c0ce24a056a607b89a86a53595daf122675fb3d84f3d706e723515d4c1f99a95efcf4c6209f5d34ac2e81bd326819a80f34ca934d326819c84d5d535904c0de34d446ab80cf673a65ffa3c4bf600a3506540dab91c1b352a4457c4d69711f)
(br 189
(k 8 12 0xaf8e31db85d8f35bd78225787c81baf8b0be3eb76704675c7094bb5f638a1a644bab701a9563350dcd70fe283192976bc3e4e41b98d754d646ba94d715efcf4c57b133e385f25d90be4a09aed78275d34422be34c8872530e5a262b5cfcefcf4c5d2fc58f95831af9281b91aa84d752c458c7a63e12cc2d2045f57c94bd06b4aaa11caed2a56108e575b1fc44a223fb83fd8d7d0c099858c3537b73d)
(br 199
(k 8 14 0x2b8d5d60a96ede1bc8dd67f22b8dcde0637a9a48860314f9391f57b38b7677f50066a472b9fa8032bb48076e1f20b6d25faf00edcb7613ac345f1b492905503354b03f58b35d347c6914854de1395cdcaf22c9a3edf61e206e15270ea38de9a004555cfe409d5c274d5b0556935370302a924309d5eba68a2c622789fdc019f9bfee987b5d34a68fa9958078ab8d28e6e2549c95571571)
(br 209
(br 59
(k 6 9 0x9c1d2b89cfe4138884e6e06219754c2ea98ba260fc3c56be1194a564fb22f8fc2b07aed787f20d4dc8c3703b7)
(br 49
(k 7 11 0x1a54a2f9827234f72b9fc8272f888d26e061653dcaea62485d3f91754c5d0391d90be7e06e06d24a2a83d76bc5f0d4dc372309c353703b70fd0612d065265a0cbcc83bf37f70935e4b10e963e44348c7896ea56f3d)
(k 7 11 0x1751b402030546e7f21f8aabaa6478e0978e670114b4f54912645543f15b685627b2118ac0a9bdfdc06021c63d6e2dd540c2a6a0dea4009a27e66e68ad94ab8a62a8187e5d3703e4cedeb22b9bfaebc1b494ab5e0a6b235af07e9ea37dd9e8785e64f704f5a25d906abb5e10e45067a5617987f5e298fcf404175bebc693deb2f1)))
(br 69
(k 7 12 0x2a4d4ad14cb22563d6e389e9a87dd8a615a396744ad0be69373517d4c0c4add8691f71eb1c40052dff42ed78f434c8b4c7dc51c2b07a3ee29a0f8060229958b66f2987b87a9b762eadc5d53004fd646f1e9c7ad7e475a94fcc960026ad2e22691c55355286daf5d2b2f3)
(k 7 10 0x15ab83e2bb4c881babb486d030dd5c4fa672a51c45b271642938aba982315938567157375d16c6e4b2cdb8622fadc3e4110bb5e6ae24b15e552f818745d272b0be0dc8edc3e41280a58be5d2b09aaa615281e251faf89a23b73d7f52f3)))))))
(br 177
(br 151
(k 7 8 0x18c3407db1b981a1d0bd40d1d5b1ce343c26b985897b9b780d270739e0d2f55b030b65ea0bc5eab61a460bc3ed8611c2f1f77ff0625e1e898ed3157b0c6b7820b9c681ee41350f41a412f56333)
(br 163
(k 6 8 0x119b2026b85fb2061b94c4729819a20311e575333695d07ce303cbd434ef99ba83900cd2a60797a999e81e078fb866d23485c4f90f032f43)
(br 187
(k 7 13 0x196bc7a2f8dccbb202ff59a9af84ccc0094d6c6fc607d846b65ea00da2a641651f0d21f62d78f64fce317a8f50c629181eea588cccb5e1948c531b9943f642d9986600ccd6d4c1197a8ccdc018696f1d153651f5d)
(k 8 12 0x1e07b78fc0d87ae8110103d747e07a182576c684a721cc3c027ede00f11530fca6b6ba6927400888a6b606360b67f7a2006221f8a8609f63e19804e63eb1a15806ce1f390d10f731a404fdbeccbc1a8080f2f2f8181eafc93ddcc5f71818f81e959c8088fac68a42fc99994e47dbc19a98de3a1c8723e368b6aa13cd918be370fd522178886d4c3c0d741b83f8c0e83a061e5e0221b0f2f013fd9))))
(br 173
(br 151
(k 6 7 0x5e29134520a58f478c2918763a22fdd878491313918bbaf18f1c17d8e281f3fc9fc8c27517f6855bb63e333)
(br 163
(k 7 10 0x208266b1ea65b0671e570471e7ed22345212654d53cc08a492a111f1f86808878ae6923491766a5dab8fa980be3f3c4e571f331510423690468e0d3ff1b42f5230ccbe3c33228bd55c118ac349eb4228bd40d3ff47ba82b8f2f43)
(k 8 12 0x29c18fcd4223f105349351d0be61130a48927e4608837d89f8a493e3fe306f3f14971450328bd9d24d417a49186f2f1ebaf15a6f04d751ced0922aa66a1ac835a58b7806c7c4f87a18ea08248e8aa99a819938747c1fad21962de8e5e9e61fd4ad4f3490cc8a14c5445adbb056c195e980aa991915247e22a1d8e38a62b6ecac61d6b891eac32ed4ccc62b8a280f15569a78c154543fadc52f51f57)))
(br 185
(br 163
(k 5 8 0x19e8e9e60d48f9e663e0895c0d36a3d688705f2667a2f4703dcf350f436b)
(br 127
(k 7 9 0x49650bf207b8d5d947c369d602d21a4cc5d81b298bc63ede0f4bc1d692f4e39103ce47c07b81ea69e63fbaed944addf19765e922a35d36366f0543a2215cf63e2bf5936466693b1e1d0fd4cae3570f535d)
(k 8 13 0x2fce797d8a5755aa63285dc5451110e6e0088c0f108e361d946c2f51948b8a30da6a7764a88d535d5f91502bc60d8722a8a7a0d88e2a08d1c2f1eb6f0678f8044e2e89a38aa7981b371249514d753cc540bba6a62a0ad243e5d1b6557af0225f20d98611154903c5308a2a1800a7b8888a1f494051dbc09c531d15474f3082069a402a62087a3a07a884baa68e2a0086933305cc5d0fa98051dbc1bc7d529f65690c1d5f554e28430115a6f5f345086923d1f7d11b32f)))
(k 7 13 0x8d747a1a2baca3ea6118d1bb3fa8f8231fb2e8faab8e10df4f56d5c1e8d86c8aefabe364a18cf4830fc7ad6b425ec85355af5d03d371bb70535d1d50c433d07a361a23d43395b072e9d322ea41b3f3151f5710c9e62a456ccbc1eab886068e90e3d2a4d46c56dc2eab80fa87f9163f6e072b78747436b11e0523fa2aeba008ea3d470baea39574353632f533))))))
(br 125
(br 127
(br 181
(k 8 13 0x2e801a58acd45d591b0343f7307eda5b8980bd89a964bdac059f9754d8c3315cb31e6578acfd45f0a6dc2fd3671642f490fc2f252bd11f55a68856c617819f827178182fad3ebacf494342b866b2263604d1cb296b634adcb707e56cfa6059031eaf86ad24a0ccf6dc3404ec4d45f591b033470ccd4952cdc0e85e7a1593a384e6509c64d207ae81e1ea04acbcd4653497416ae2a32814cb868cc643732ae8560965cfd7c1f8784925b912e83252b2f11)
(br 177
(k 6 9 0x9f180b132e57c05c46e4bc945ad88378f5af18030cad8dc2481b1858361283c0cbcfc0f9283e251fd78533f5408442f1b0f5d)
(k 8 13 0x220bec0f57535d0ca6917b58aea62a0bc4437175955c6c010577607819420ad247e520216052068e1f8a6ec7d1a2e31fa8f83616521f684290b3f575b1a4068188c1e1f95b581fdd80dac11db9a85b183f17d854740a40d7c1fd087f19729011b111904d1e3742296be2f04c1e89af8f812e042ef4350d494bc544b1eef47b8f0af125b30ae0cbeb4578bf147d17d39a2810bec3e37c60361d3ff254b5d0dc06cf44c352f15b733)))
(br 112
(br 151
(br 197
(k 7 12 0x1786a4b098c0b8695a1a584c4330d1d11cd2348b93e9ec08557d674f903c48fa6189763e97ca7b86435ac140147a5893cd24341cdc050140517a97fe985eba2039a42f5d10bc423dbb0bd434a7b8297c85202b585ea2f0bfc4f7ed5569030d39cd60fd9ac7d4039480a2f56b1f70343eee735d685fe39cd6aa87ed1240a2f51769615b)
(k 7 10 0x6d6b630a84706b5833612ab4828196b0963d073705ea3d33150422f49259880d070a8260d6b0346c2f3687d15556915e2e0a8c45d87c83c347cb976978e829a80594ad8b1491e9b82f5150bd47a6e661381e5ea469f56c059eb18c80b493157))
(br 116
(k 6 9 0x7c08cd9391e328224f372e27a04bcac2f13d7817ba9cd80afa03ea3a5b0ff2f550bd47ea2a82a0f11bfd3e54e0415c7cbd48a2f1b00a8a2f110f)
(br 111
(k 7 11 0x2cd78221a5842f51f571d61197070d2c20f634925c5ea0bd47d5c0c8ae5c1d5e05ddb2eaf15832ad34b0b182e054af2e2c95ebc04c757b19be34b38f9022107e282c784099cac1f512469ed17618f1646111338f8d2348fa8d2018109c3607d444544c3383e5bf407ccb93fa923217a8c77c5d3c76afe99c18f6a682a06524c444ed590f2f)
(br 126
(k 7 12 0x6e1f0284fb070f8ed5532c2c0898a1aab4a0a420a84401e3e5c005a5547b9b37e3f2c140bfd572d2ec617a9246d09c78f958290515c1c0285a96e48f6daf03ea8107d5ec028b908f8678f1960b0259af00aed329b80388b28c4740d434140e8341c45aced428630d3515552f)
(br 156
(k 7 11 0x1d0be576eb0d185a42b8f1726105a505f3be02844634db32e49a11072f00a5ea6147a9403f63d84174f1e97c18c2032663482b089c050c97ac78320ff134bd40447d5ecacbc7c0346a9e634b19883d270f4bd4310c534225e321d616656102c9c0f062c2318c435340d112f0749)
(k 8 11 0x280e2b84501111949066ae008cc4457371738617d9482fbcb3eab8d40b89ae45eab20b1e028322bdda9f2df055905cb97b112f15c3eabb4801c065cac27a9e89c78aa2292a0d55099a8453d11a52143119a98262b0cc62070ff352f1142aab97a85ea138f235962b0cc0e1fe7683fc188fa9588978f8ae1a58c2799a9798865110cb2a06d4c5216ae09c3d13953490242a84f4bcd41c01031cb07fa79804d4b10583602ae428351b0111194915))))))
(br 132
(k 7 11 0x17a491512984421322e4a962d80a362d98c0b05ad0a83e9983c16ddec17c94014042c4b12960f94ab5891c6620782dbbd82b573340fbb01fc62b57310e69e25a8532fb5f5b81ebfb76002bfa6448041e16ae0a12a1f1eb5593faf)
(br 147
(k 5 8 0xae5c15cb8ba224e0e03b5a56888c8192e88838b55d0396a1119871f0640ead3d)
(br 167
(br 97
(k 7 10 0x15a1417b92f07c7b15be85f72be0f6be2f070bc14178b8661a80bd8c80c86814665e4682e062599af928d86e0bcd4520207cbccca50505f0a0508a520200f7a2f2508513bd178f998c8a85335b180aeec34665e0e0f76a2f330d8332f528383f62b6b050565e051ec072f3319ad)
(br 109
(k 8 11 0x1e2c9295627341666aab12538f828df64fb07c4a060e165241962566ccad0db4c352c86ecc641984ab25fd8d0b24b72328ceb459159a8387f827129f8256b07194031861a0a4a3603cc40c868d60a4a65ad0560e19acc0fcda70cc02323581c15c187ccc14553c07464b24a06474056b0323a6bb38910b4e198290a322a09a33056bad03330c369c0159cd33401e1d08cc1406d98c8d9025681b0a064b05e6660a094d40d851fac80d490061a01a9035640333190717)
(k 6 7 0x555a01d7c0f8bc79f81f2b0b6569eba07c555a016b6d40b8c8144abe1395c15cb8381f994f5d87)))
(br 177
(k 7 11 0x2978018397928fc5ad782a819b86a2f5052f890fcba4487cbb0e035694b8901f1e7e0d80eb6bb5e034fc0358c0a7ed204e6f86b1814fc19dcc1ac65b25071940681804146cbd3c17a7e85f7202f722f5330ae008cc656c57370671e22f5051f1b3d)
(k 7 12 0xda49139a5e44db9884baf124894b2f05e2a7a0e0da8c2bd9c3eec094df6aa3a5a8b5251d348ba6c0f10953e4361e061f808ed0fdb9ee4aa0781fb0bd77c5c944b13f43554be24140f9f8556e028b93e828fade1c12a2416bc058380325053d57)))))))
(br 129
(br 147
(k 7 10 0x432d90e5d0664d875b072861761c475a620cf4133da6b61c647c4308666b6193d0df231f0160fc78fa4d18a4918830fc8c3d6891878909c27a1023b3da5d4c44ea62d81f3169875d05)
(br 177
(br 109
(k 7 13 0xba064341d078835025b270320a636b3f0306229b2ae8b325014c6d6313f691943232e68b31992994146c670f8ca01e7ece1f634f06400ecc66cec67a860f714961761a4625aa40d6c89398a90321c673d336b63b7)
(k 8 12 0x2dc691365672215d18e004d3be34e3b1a7856727e03e72ba0171c4d1f3141b81e38c733a68f9c9f8849c034ef988faecc80ab74b0ce3e2455c01c88298f1cfc3f0fc143f21b1843630dcd3c7198c55c0de399c147c1a414b6cf6e730e067d35b3f04bc75d01f267c73f05017fb4e39fb18339fc7802b39f9c857c718cc5747c35cc98e673f03f0dc76303fa96707ddf8eb76e460c80c99c39281a4e58ccd0c1de4dd73199898c65b23b70cfbe2b0cb34194d3f3d))
(br 112
(br 187
(k 7 11 0x1c8c2923e1e8c53ec14e1fe1f23e3d264423f03e443b4a28c2423e63be249bc52e24e58f42ea28ba423e0adbbe84d1f1e83e189f8361e8acac7831269f85382c480531268fe583126f387aaa92d26f8922d83c7c543103edfa926829f9c8663f134f6dd9c69935243f5d0cc19158575e7a61766457627ea2dccc0d40a685d871e8ff4d3ec07cce647e1f209a7e72b767c7)
(k 8 12 0x667a3219db99a1914ccca71eb8978a803c569cbc53b594ccd8c1b0e8ca15690d34e3fa929c673f07ece4bcd0d67e27b93cc4f72fb53d3c70029e22487d6ece6287c84008a9ebe94e2ea999869a708381153d03e4ce7e5e0a0fcbc5d2b43736a712e518fe19f8282f1a70c69673f63310b60611f4f30cd69897813c2addb83d4902ed23e02e3e3e85f26306c25e53c48538138ae86b3db704e6bc7178138feb80fb1f31673f054d))
(k 8 14 0x54139b8062b66e2312f07ece310049c1fe6934f4010c41ba7892f050667a067be860df810f998a89a2d8b6c666867a8a0754e10cae6dd57403e47f1cd1018ad9c4568ba8f4fc159143d1b5b928c72b37d1574152d816d3c4cf7dc6c60795e65591c702a6fad999ea183100c159c2bc73f08a0ac70ce062dc6be80a0959d6d340d9b81421b4c3d4362a01f2e3df0544ace861f53c4672ff1b5b3304a97cadb486c534692a1b3315311f870622b4c49c7c7d3d2157))))
(br 153
(br 127
(br 166
(k 7 10 0x32b58ca32b5e38175c47da6cafa06c64007021ea25df344bfe2f900f4c6fb3d9a4b8978d10dcf41c9593a381e06dd8ca0693c69a8fa32ca8cad2ae0e072069614e4472261e8a606278e49cbc258966e27099c8b93d0189cbc941304e4471c389f63d71bd86f12b1e899c8f8ae275d33)
(k 7 10 0xd1068261a97b58fa03c06e609c5fa66672b61a8ca1e9f4cc1583cd4bf4cd26e3284cb92f0bc0c4b12cdc260184403652d9799803bd9b846ca15c1c3937dc6579133131f1b2c5c601c4c5b271bc78e3c706f2e0e7206c817183c0d644fb06e8ece0e5e7e03c0c079a9a41c3715c06ca3601357c73e8f8d29b2300657e30f53094f6275b5d))
(br 109
(br 167
(k 7 11 0x1a2dae82d93a990ad67e060cab2060680d259dcd09e0064ab62e1a3203624358796c1a0617ce0c74ad8f99828d81fd8807a70a710d3331b0cc51a786c28c86223e98331b14cc409a8dfde160c03f4e14410be5c50aa6920d4c41307c29fe681a6b0c8c1438854dc6cc00ea5ac4bc185bd30b7a63661a992aa3311f330515)
(k 7 12 0x3707f429c087a8a837150551c5c1b234543c2e83c55a418a48531505d983da7e924dc2a0e0d34207152e8068ab486e24148416d746b1be9e1a1869e1a0a069b8dfd35b3f0308c078ad3c3139119fa25a4298358c5083ec341406e081a65690d21f60dd33705c4e5d2eda2031992ad8380d070663200c341d6c46b34060eca16c1a062f9acc731f33051b59))
(br 97
(k 8 11 0x158660660a1ee1145029d3050b61ca28299805592b838f8d80506c47348f1115a43382a4402b395ce4338289dc71e069a1a869055706433e282ac839f833452c82599ac83833573710e66039730e4cd6d143dc0e61ccd658c1ace54a6657036663222860c82fb05d3057853715d4c1a8d9a417341b895bb053501a0a6957070bd00b7a0fad9ca287b81e250f8453952b185b4534e14644443573315)
(br 112
(br 85
(k 7 10 0x2103c170983d24211f150ae6e04c8456242d958154b550d2ca152bcc8b64eba1341c156304e6d0db222113b1064bb320d29aa9370b570b9138fa8922e8e1b442ae4d13011034d5b1b44d6169053f)
(k 7 11 0x150716cd26234925132e0a63016ae4d1120e1fcb8622d8b2576907c5224ba3fdf0507ece33b2c679707630690509c1e3c4088295c3482988658f0295c4e0e9f648974621220ad29a2b8aede632815341f7c7cac3f0fc4cae8d3139602e6a42358335b1b110627eaf8a0a084d49a2d8362232084d41917d8ba6622299ac6b32b4a68287e21571f7d))
(br 124
(k 6 9 0x3958c73f04d0cd6c7c1cac3f06e0e2383e262a56ae720e4fc16ce454ac44c705dc703050ba3ec70721)
(k 8 12 0x221f41c958871d7444e39fab8420f7070d25739054440aa287bb187e0fc342e221a4ac8a7206d143dc0aa268c2b63dd908280c47f7d8e7e00f2ed25d1f869e31f2b07c5d0dc131b89c7210966f95b18189c9f88432837c672563e17457029f9c8ae448290e3ac833175f40a86ce4535dc7570ac298ae3b18179107c158f8a85ce3819f9c8fac75d051100cf7c96868ac609ac67d451f0452539050f787))))))
(br 113
(br 177
(br 109
(k 7 14 0x1cb781c94990f4e50c16d0ce4350bede0f896d54e4940c182dfda0881a0887d839a92808ba4600874b32490e4116c477c239dfd2d101f7d2669e204407043d0e80e35bc2103ecf5a22bea45be9330b6322de08183928068283ade05ad81db8af33072b606877201a470e1088887b9118b9991288c685e221acc2507113589)
(br 181
(k 7 11 0x6c894f90be4a890ff0cd0c44cab48050eca8d26e3496e02b48680569950fb03943030746e4a0dc8e268c7f4015a6244482db90866198864692b98256901630391d336f086d26e0d24a89af0d24bb2ca822e48cb14c95e0a7e0cebc7a86198720a00a7d8020600872667a4ab6028dc862985e26e1482d78690ed78234f7c7655d)
(br 173
(k 3 5 0xde22446d2c6b7)
(br 189
(k 6 9 0x32ec9775e337640a02c0b5e17fbf65bc9402d7c4865d91bc5343efd7ae8633d37c7a03ec82cedf14c5d374fbcdaf43)
(k 8 12 0x1fadcd43f5b868b665abc3eda4141fec8033497c8ba521a4070eaf3f050460b6e2e864892eb18871e8175e7e0588624235d0502cb61182dbe9e38e34306e866f1fa8873244f1d7adca30024a892100289690fb050b7b10296fc7de1fadc345d0df8c3aebcdc2c44974dc0b4a88da414a71c89226cc894901f71e5d778dc4480415a4fc01f602eb253d6c80beb02e26bdbd6e22437ebaf432f1cd)))))
(br 181
(br 167
(k 8 13 0x1a8230d1fd002dcc48e9b91a809290802b61940a2a0cc028302084be24009ea185e0bd06051217a1af89122da1e0d280b918a82f1fd0050604013f04f923051046faa9097c48890097a1ca80fb11c06825b3307f42268c7f474ad0ea0b2852129a86a7381f66a3a3fa0a4f5040ba187a4ab6023204a063a094746e3fa0f4fc009ea181dd9004bc1c999e92a08199e92adaf8724395a2465235d)
(br 192
(k 7 12 0x2ee4be12808150280ba843129988625013d155722b00a1eb48389788f45c05552f25011366e2a82f1b7b9050bf6388b928e203550947c4be24843718c6f7207f454106e464370b250dd74cc810dc94373f2bd90aa0a370551f14d828dc1943c41a175a07d68c170f5108aa482f07a8f89725507c4bc7f43707ee1b5a17020a81f1cb338841410cd9bc48aa9b5d23)
(k 7 11 0x538d0540b050d14c2a02118fc4c818667a4a004f50d6c1082806108281ff2f0e0a8170201666248c0107f45f4f1671241f58f17c179a030ff0b6be0bbb10d7825b90541fd2da18c25f25331187e3796d0c9b25013d174130dd7c942f0be4a66ce2f84cac371791817eddaca6c6248fc7b32c0803730eab495bc3f23dc0b332537016951d15b9d947)))
(br 173
(k 7 12 0x125be0b5ab79b2325c697501692460cc54349fc380d2d9a5248c145db063c434485f432fd27ba799139a118cc0d34c482d787b8151fd054ea8209ae8660a8fe884235d0500a2aad1755a023cd530297c8aa48ba864e88232de5e220de3a162b4754c05b7b9865a4a245c2f8a4e283f69751123fc7870e233d3204a434859df42925082ce3693faf05eb)
(br 147
(k 6 11 0x1fd7b481487db481a495bc7e7a059325569af2f1cd00b3494926b40f743c487275438a90baf3fc71247e249d72c065bc947e7afa0d35ede0db0c320fba848ed24a57c4853af5d33)
(k 7 11 0xcfae33cd8167a124bec9e644949f4af1fd483f0144e68bc843d00a243fb127bc210a43eda4712bda6a59c44b586c2169c715a89230024a3f3d7d02dd792a259c691a78c691a78c695b253d330f70fc1d3581510976cdc6a42e8d8ba2f31d0bbbe4971cd054ba15236224bb52e3bf662245f3151d16dac150d8c82a4490975c524bc2eaf998c522fb3311)))))
(br 109
(br 177
(br 111
(br 112
(k 6 11 0x248d231dbf681a07d828195b318320a02b7f681a0c82efb58ba5dc081f2de2ddb90233a445c0c9c4fb0030687606bfc1fdcf0f91661f61bb3db4b6cf5e378160db731)
(br 102
(k 7 10 0x6b2bdbc1b044b61703b91021f23783ed9c1b6880f8c7c095ce346b03086063a10c7dc5381014e64a3581dd878039fb3163c491b2bd6634b1b38494f71886e38f01c9c0a039a4746b031f52b)
(k 7 10 0x4881e5f13fb01a32051f00d8c0f07f61f2c525b3081719280902560fd78c3e2089a9c61faa48b87ec887031584e00c45c66703ec260523c0928086fe31cd0c49358b879e8de1382e0772138070d8d09c1a063e33c7d50209c1c362656468d61286819d47329806b7761e006bef5e348223612818685b0327014f)))
(br 126
(k 7 10 0x18cf87ecb70e8b702a7da78dc827b82839aa140dccabc06b586d1a858723005a90ca7d98c230b81fb175fd0379a8f152363703006ca3b731a0340c370683c280fb7b0680e1082b58c40d433511)
(br 116
(k 5 8 0x538d2111a53134f09f438d94d3c3c4fd0539d23978827139f4f2b0223e28723)
(br 151
(k 7 11 0x10e036698739332bcde310827ff37aa38358c0eb780b875b03b901b0e8d04163189c998f8c61ed5e0e3d130f49e3586ce61c3c11c2c1ac60d6549a0d0515e0a3a10f5e0a3610a1b1a035b23)
(br 131
(k 6 9 0x3e72cd00fb94f19c1e720618c323e0f02e0f2d81dc9e81f5c8acf44706a780601dc8ac3392a040e07d51c3a3ee031f3927)
(br 171
(k 7 11 0x27e21f1251bd436578afbb3f12be844fbd810fec1919a7dabc94010047c49e40a388f06e4d1086bcd134ebc1c31009ccca326c81d08a7d96ae2031edc8e6b5348011119ed258d0031db91583c1d1a43a7e257d08c48c0e83d8d3305c0ee4870f21cac94191884e9fa1a41c7c43113b08f433818ce1b05871f39)
(k 7 11 0x2234cdc07888e8d37d30c889a86e1b83d2701118503434465058c330f57dcdc3d5b0051a3597c47c16f518a7a035ac82c64686a029f6ffe16c64be0696f040c46e40b888c23e438790e561e89c8387673903c35011be66214f4044c051e817b900efc38530a6b70e061788218d2337c0c7a0e0cccb01110cc1ee580ad8c887a90730e4391d784f13319051f1b)))))))
(br 169
(br 167
(br 181
(k 8 11 0x6b608c47894d15256ddca89e2391e08680683c57c6a44711e3c23e08789799821d069828e5f206d63e95a159799e8132d958053c0a8081bd34ac48bf496639d3dd9ab34f1054620788341d4f7a30be21a65254be22a0207881d4982d311201c18fd0025e24f15ff03c4238a87a3b46565e63342518d894a314d5f105192b8a383c74c068d89a0f6b1743d0f15c12f9350630f1d301a0f1cd54af88037791f4cbcca90fb33)
(br 176
(k 6 9 0x2e97c8bb866a5980c311f9884ba6a00f0ca918ca8ed080a83ee840c77ad83ec6a02323a4d35f38301f6ca191881f6d37d1f33)
(k 8 13 0x3f3ed08d474a901ff35a9711f535ac1d06a3a118472f31a8bb5c48508c93854bea6b59f8180d18a98a30d11c1aa6e20bf6870f10f05c2695dea39762ce8ca9bba12ccdae22a60c31548f99846476185f34a9a1a548a9034d19adb5d682f9007cb9fd19baa32f9c3350c359d19a8c87e350186a035dcad08035b2a43edac2a74ca611e8cc60ca307d847d37d2992a623e66548a9b32268c425ddf28c1a9888a7e61e5d2cc8524df0c8a92f959be84728d76ff3862f9311f7115)))
(br 112
(k 8 12 0xaa2a055f5741b00604cb11dc6ec42578c4c6ce0e1ec1f5ab7004263e878a9e862578c67f49fd058646fb33cc2f95dcfea482b0da331c31e82bc350b39f835a7cc09c4a63b47b1f7102efa16eb513722e57f7b644632b4c59e1c3ddb84e7bad3d1a469811bd40fab58fb9a6dc23b596ce703f731832f96914b760c60cbe4170c47d68c76b5841d34833da0e938031907d42efad6359a40d6fb15a3b462b4d2c26749313f4d)
(k 6 11 0x38914af06ea40c38c4bfca49de0d9c456cc04c031e64a7d1a4366e6f91f036022bdde6b06c48788b18922405c41a4bcdc4011b03070fa1b1f2ea98faa53d)))
(k 8 13 0x1c5433e531c41c32b880f0923ea0f1f11553064ce1b4670c068add9f837b08de0e37b9bcfd7f42ed7cd4c81339f85b20474d2de518b61dbbad61490038760eb58407319f95a69188537ce80d8107021d08be5f67433630da1a0e1423a06e86750b9a03604c60e93620ceb42a4781a4e1d072b07d30c5f292a624868a819a3d68cf3315631ac3a0ee208e0d41ad00fb9533d04cf13d1998a866360d807dc683b2837420fb8fffce28d9445b18d6f1d1911)))
(br 173
(br 103
(k 7 10 0x3f0e58807b1d103c87767e07ed27234b1ac80b0fecd8ce590d20a0b573f230baa656cda1ce3059f85d53438527e0a0144e13950fda42ba9853353482ae8d2810529f61a910b07eb0160292a261c349b4695f570ce0e75948b66957053f0f7)
(br 163
(k 6 8 0x2bc38ad0d2701a4e9e221f87e9b27164ad0a8d20eaf0e7215da47e038a602b4d6a242fcb9fc387b81301c2ff695357034a65b0bfda4143f2723)
(br 169
(k 7 9 0x39a9082a0e838880e8fd687ec51747c1fac8913c9b211cae8eb9703dc738a7eea06c0f999a55ce45d16c3969adeb0947e11495121c9fe387f2e1ef0e03d46c351514c27098aa38361502eb4343f2541c741515c614dad5b0c26fcd8ffbc37c5fe9ee3f0e0be5347397cab855dfeb076923)
(br 181
(k 7 9 0xb53578711e9ee4d984740b02cbaa6ae460897e4573f9039bb5775a99380eb2888272f109e67ac991353ccca463e17427391107b8368c9744429d1b453438c6ab9180b8714c16462b4fe4e25327eb97)
(k 7 10 0x439c8ca332780ae19387f88837afc93f584e0db082697871f8361d112302a7f2017a7062b66d247e462188cba229fba82a05d682656dd9677c21224bbbe1982c0f74583d308c69393f8726c7e0e6b43f152701b533375813e3210d25f2130a9cc38990d279822660a833df6953231f57)))))
(br 181
(br 112
(k 7 13 0x4c4d1ba389a035b2440a869d6351d4903a15494f908940c7926ffc3e43596d27bc2d875ad36543508444894da516c1d6f2c41f24d290dcd42c368224eb61d5d06dafeb1955eb213e4150db10b60f54f90fc2a1ace0ab538a2abeabf4d5c630c3bed60053dc870f1654d69)
(k 7 12 0x7a86a1e25b34ccc269f8b60b078c38189ee27dd49f45d5284f71f074038a4e29714a5713d3521036ba128fcf43f2ea788e15e9f26903b103cd32a01a69cac8715d528ba2d93a785d470631f4d27254070e72738bea8e439227f2a0b6c67ebea53d1104c1a494e61caf19e3d2209f1434b3d79c9f85b0dd789d77ac338be393d0721f22fb3d79f8725f870f7))
(br 197
(k 7 11 0x8f13d63244464d8e49c7c910b7be730e3a87291876903188abad82333530da272316e1c0ceb118973911c3b4ae81ee07bc383a438fdac8e240f9c869633d184ca1847dec1f27231c4d605f272d65705ad82f93907bbac46d30f5a1190e0f713d50e472e033d60f72f100fbeb2f13eeb8f84e251d50e1f6b3d6f)
(br 189
(k 7 11 0x1f3d0690f52d9287ccf7278aec3843ae9cac8ba0db021f3d438fb80f5810f9754cad449751c8c25ca6bc46718f1c31d69ea5e0c69d48652e2eb1ef8393708c3e47c442307cd271857ad5bb52f85b2539870f7)
(br 213
(k 8 13 0x10e211be1f870f70cbb1830f8fc8d5c10b2c01018f9963fb157084ba07c8baae3ee2220d46c716f0943faf69eb0570ff2aed21a1b0f70a4148dab888450f703e57833920c8c421a47c421489eaaf077e615c44230f71acd2590e442af0e9f7a6023572c85d5711293f52bc4929f62c82ff23578309c86c41f95ce442eb0d21b871f87bf1e380f76957811ad2726cc23487b918d203cd2724a898706a116b348b3c5318735eb218f1c439c88f1439af573f67)
(k 8 13 0x290fda43f4700b6f0fb892e3f0f8cf5871870cee387009f87d5c11001948be61e0c233f57112479641a044a3f3d02357177af7c1faab9fd7869eb0426a112904fb3d0f7088d7d6327584442e21fa0c5d0f9174469f60090ab8f8af27bacb0c0472e947597982ebc77836ea6a73023592f92bfada53dca41087b8d661847d6d29ee9e610e9f667af07eb5e6af21c35054ba5222109fe2afa811c19153d55e0f9d4eb874fb4f7570fd411830067241918f6bcc3d1ac36692308c1eeeb874fb19c7d3))))))))))))))

set_option maxHeartbeats 0 in
theorem closed4 : ClosedState (140 - 4) 279 (0x800050008100000000000000000000000000000000, 0x800840400000000000000000000000000000000) :=
  (br 109
(br 181
(br 131
(br 92
(k 7 11 0x36660257c0933178d01ad1de999ac128e02b46665f0cc3c4a328cccbf1a1e0491a09650ee07a068c126a415f06aee090b7904f0624cad744fd5caf48f0ae4c7d5540c57ed7b730e02a3face128f84214824060a9985dc8b83ea871bed667e178a4d743c343f0538a3d2d2e46f40bea581e879692cbc4628f4b4254b1701)
(br 180
(k 6 9 0x77b1074b60e87af9120b21e21e06ca1683d02bb0f22f70aa6a5e27b122788d40f718a4ca5dccd0fd85e28e0f7030d04f70fb28c7f4821a0f43c43c3d1393dc39035b33)
(br 59
(br 224
(k 6 11 0x1f4c300ea4d40053f494777d09c21311687c948722fe8b8b46403ec9ee1f252990970fbe9798fa52bfae21c8b4ac019b97c296680c3a1a1c93ac8561fc9)
(k 7 15 0x2820b2d83fa1f408190d0f032fa1f40bf9b7d90a395f301f25259210543f1090346e01030521b2644a9475543500c3a3d8065ca5c41a80c1a0fb07402820b1656c7d210f90049dc2d01254fd351f8eefb8ac903dc5a392ba901201253e9131e44804579a22434740127074b6010b7d271108b81a382d351f9120f7d066bfa322b2a72403494d4723f595f1))
(br 48
(br 202
(k 6 11 0x1d45c25be80900928cb717d3f112e5f34171b81725010305c724e0def409173c86592a5809e82f9c8f90256891d)
(br 224
(k 6 9 0xdc2fd848686a40848ce723a0f6041d32cf554040d4961c3d81024e5e41a9b83fa2a0924c40f499c243406bba2412f20fa2474750f43d4b250117)
(k 8 12 0x9651981f66e2f1a3798b2330cc938d6f31700636930f70162e123b8cc588b849a8688d1f00d1a568930dd28d17c1a6ae7091d01aee891745941097901235169e83d37bea5808108bc691a054cc5c018da4c3dc1fb87fcccd400d557ec1e9082c5c243406c4837059abb8165d2084bc889bb468be0d031945d0d05848e8270ee283f833d084b43d1967a4a4b996973d7d4b01a9)))
(k 8 12 0x468367e42d07b83e2e3ea03c5cfc1d138714f500ddf14562249ea2e966587c1fb1e67e67d45e20bee023e22a8fd824bdc970f8b9ebe893c91087e2034987b8c925cb89c0d931440c5c12ebf7a4211b196960207ca5e64f6e40b9e92a41cd1382e0672072063367054b60949c24170e4f6b607723d8e4ac872e5ec12a58b808420e8245c5e86882027b1205d020fb84b7d03250105c7b124284e3ea159c47afa391f05c99008ea872fd3d05446b0454dc7b09cd07fc2a4e1ec247b5b03b9af547)))))
(br 107
(br 97
(br 96
(k 7 12 0x2c8a5522e57d71459b381f63f0a0ce531e65c978a58350480c141a87d90a2600c6a2e4e03a604c146e3ba24121a3e8b22cbfc9fd803748f891c12352f704cf6552f1010120a049b8049a979912095f50d01f66f0f90124e2ca5b7e808be095229006b4290e91a8ba7ad4dc8174b7d0b)
(k 7 13 0xab12005244a808f2350d890ab13be2a2e54427aa144c7c059494a1b5a4ea55d2029a80fbb936b5807d8d99c3cb91337c8f13e97baa9d434599dd3d427aaa84fa406879d407c8fd898d99ca6245c3e8f80a80ee44d449c2fe84d3256a4e281fa134f505fd0fd39d262614897d7b))
(br 185
(br 179
(k 5 7 0xa90fabeaa9050928915224033a5f55a3501254b)
(br 207
(k 5 7 0xa4c4254b18b5214a5d98992498865a482a585acb09c951a82d9e2afa8a289a5)
(k 8 12 0x1451200b79965f35f52f9224016f00b12078121a46aa406b57d53dc35378a41a82d4d98de2f302e5e616808009fdafa826012f3650316c0f9235259412e297f4b349018f1443e189f43e45f32a6cf149c2788496bad125666abea27a9523e5e60ba603403be0982405ca42417c8bd68175f56b0d0d4352f33780818036b0a82517f47cbcc4f75f50d2c4dc1503f6b43525018f02f70adca88ee01250c47c9c1a8b6cc0788012544849a85a7de92f305c1)))
(br 196
(br 177
(k 6 10 0x704251a8c55101227bade092dc98a3170c94e4c3855f50c329b10a4174281729b9c10dd118af627015620d251ec512e93afc8ba392d097861fc41b7239a9655f1)
(k 7 13 0x3fb7b1ed7e5be2b62d9412d49f45d0fec94b41fd96a4d881ac105b2cee01fa2f77f913f45c344985c3655865285a481457d436546503f40fd3fb17b85c3704161f25207d9943157d494be62e98a4abe203ef05a65f11f2f70bcc290b428beabe62d8357c43e1fa42aa43ec49742ee292afae582889650a49265c48b865a49725e229c304c148b868cb1701c1124fa290b254b))
(br 207
(k 6 8 0x10a310b493620c52477c5292c49f60a57d5a38a00c2ac801250077c5d12c79125c928ea585d0495a025c8a6242954a147fa465e28cbc532d263f454d991265a4af8b390a311f3505)
(k 8 15 0x6c98743524c2d8f49b10930d9505948009ae99528595592252c598161f252448164a96008dc66af8b2ac84a8f962e9250102e6b120a03a0093d9885275f1590952d7e53ec56c7a4c49b11f48f0751e7f6934902f78f13a4f040d9508c12178a52068924f7037453d40e89eccd35f1c5592244a96092035a3e8f812d7c4d4042f89a84929727d05ee15c1258905039275107c0f1ca48a8f60fde91e050fad1ee25bec0537fb7c1f289380a4b254fb0f1)))))
(br 123
(k 8 12 0xbb204935a1ec483d173d8f8921f2d0cb761f1ec0349b289eb40c8aeb43e5a02ba381150ac0d2d918aa035a0b063d827ab08b8248bccbdd680feaf5545c5e99d559407f8036ef7d245e65ee2401665ec2067e6ed8e24c3dc2f7aaa1187d3c562c390155432aa85c0547bd8058145c8c55243de58230d1ec06b48f0e801cb02d7ccf4230515810f6fa07f48c04b7c5dee640b8feaac4a581905ca71c836383af66293dd8ca7b225721f3cb1c5e2c6f8a9944f53cbd8f2c7174b51)
(br 163
(br 96
(br 81
(k 7 11 0xb234dc022cab46a00948681633868077c412143401351c40d1ad88f60f70094a7b9179b2e2e68c41068e7441a9b8170797886c68ad1a97887c4063c1481a068a405659c04a34362cf403c48f466a19d1346010d016c3350905085375f70140f1469bf7982850d0b60a13c2f821ad65181b825f02dfe40f00b681a5b172903)
(br 185
(k 6 9 0x5f0fb80d2381b580f151808473713404448247f49a1b8207d9521a166a00c4f751a0c686e0d47f4ba1a0340d6f044fb0b29)
(br 94
(k 6 8 0x5c07fa59f88823535c7829c50bdc5e25617dc04090d5932d320ff4b0332c1ac79ab473067a2d86a120240917c10d05)
(br 211
(k 7 11 0x519593a3506bba2437068486a09a081914e2916572e2f82c8514869e97e856970dc1a7a9ee082021a9bac83700ac80d0ff294bcd0b229d1035dc352c848561a90564049c0043c47900849a8350b0d05)
(br 224
(k 8 11 0x428d415c1948b22e9486a008256407bc494dfd9fd85615cb89c0a624383c1213a3de41ee258140f962ac85ad92b3f19108e013f16d0149e22d06a0d050cd486a8d23a74335af04321a7783425642583e43fedfa2396c60b38693a27e86a788035f1ffdf6c8b632522e4e80401a757dc7c400635048709c5429010d006753c4107806b61ee005040b9d37db25d0d79002b206998497a17ec3ea1b0e02de42f10181314961789e89912bd0f35bfd)
(k 6 8 0x3e46456234cc6e00d3c04676283e435646586b7d1e068040d2c0e43c40c35090ce014f0d05))))))
(br 166
(br 124
(k 5 7 0xc8a4019d1a823a31996c032a165bd4de21fd0d)
(br 97
(k 7 10 0xc314a0802339511b4651af9826e61a5404d4b31798c12f707f45ca434008dd473a03ecdcb1a33507f1350119ca81acad4ac4cb004feca4791165f3831a1afee2583fc7e56c18661fa0c04fec8b9919c9656c5e5e686a0b0d4dc1f70a5043a9568cd404472b53c1f7790891fdc1350d7f3)
(k 7 10 0xcc5282004a4a3339508e8da301f46be23a34dc410a5632a026a19a14b3589a82f91799894868492922dc456006b52c0b1986a95208083dcc9d4aa2e4f0ddfcd146c313e6c4d41fd0d03466010feca86e519aa54491fa2c3634469161a46a387e81b5a2dcd0672a0a40466820086e011fd07b86e17c3e8e34d48507f4d4498d4581fa2d3f0d2fd8f)))
(br 124
(k 6 9 0x207e8680ffa753c4d741304d3d42a5c4521a622e44c72f2a20082e05f06cc130bbf9a7a8a30d310934f6705e461c170fa8273e5d793f)
(br 117
(k 5 7 0x51f6711a411f910b2053503fc491f290d645743d1341400a783c3e41f2c99ee1f05673f)
(k 8 12 0x1a93f0434f209a34024d415e41ff03fe4702024d452ba890935523ad0d0294f0d035e77cc402414d413e5e4d46d1bce8033f5b290da8e5b6b13f5726385262791f50071ee19ca2925ee2c9bed6633a48fa8df217de5bed661183d2604fc8b1180a193fad04d1f7790353f70fbbc85952292449923099d5c4924587f5570624345c5cad93d46222e040d668fabc81a87f8faae81a0527a3e914fd0240d6b234dc7d4069b81ad605c3482f208fce0d1709b9891821a00835040107d91a1a3109ad7b)))))
(br 99
(br 203
(k 7 14 0x27fdd22adf6034662a313f9324e9199ad2ce50f21a2ff48cc54c12fbd894631a3ea068cc4b6b748961289d3c0af48950d59490cc950d6b4f10922a189fcb9634590961b83565444b893f91169f02e5c1b9062a2e5104d659198a9c83212e4806b11b81facff8fb647f61ab27e17e57c1a310a32f62189580337588c1030d5985)
(br 211
(br 213
(k 7 14 0x2e50a029a912f228c141a068177dac3d028e95f28c15ac4b468d7723f1aa1434940508d2cc5b91c83d8d5dc283f14b7d7b02c1a1466ae2191d295011b82e3c0b3d2fd37cdf8f337c3f7340d1d12bd2519a8161a0a2a072358f09f772391d5901f2091d4b0126a0aca1581f20a0eaec4fbdf5927)
(k 7 13 0x3a4d335590b3163232895de128483d0d00d6a583c896156432ac8c84a96a2358bccdfc30c8049a8bfedf2fae1a4b952c358bcd2df5c413ed3c4cbd217c994d40f11e4823e09a86b0532f4ac8ca32338ca28a441f22a9719cf4bf4649f88246b0987c8e89c5d8ac3e4ce0abea2486ab20b9054f1df0fcd97a421e5c7a5fa6182afa865478f4bf40fbcd173d23505c14bc5))
(k 8 12 0xfb2f919962324572e77c35f53e85633192ecbb314ccfed960270c0fc4d43ec49328570cbe487339705426ee961287af6153283307da7d9f76407d848ace903ec1a1fb828653f707d849a97c807d97e9a99cb9dea415ef835711732e1f0564d48c9973b8c9973bd48a91587c92f92beb8a38a0cbb1987c3e5f4a91581f60b0a1dcadcb0b1bf9675c1225ac510cc410b60c4bd802ad0fa867724a9602bc3b10a9a38105747860a6a0d2741ff39da6c379469a95f2334d409e7c10d71312f3)))
(br 91
(br 211
(br 169
(k 5 7 0xd53dcfae2068290f97d03e53d407cb287e6910959c7d0f9df4fba9)
(br 124
(k 5 7 0x3387a2903f49e3d07f95c581fda30259435239b882350159)
(k 8 13 0x1fc3e4a4a971648ca0d19324196497b9921fa64afa7b86707c8987b2b8b13d41f242b3a49be09a2dec5a0046eb2c9458b8928b254f78f0362557e5462abe3d9b832850d02fce06a1212a0d4a1432be05d7a4a42bd9b952856490a29190d7f307b5fb4381b8d048baf8f66e17ec9427aafda1dec17e87e8331a0daf8b86a7b9e85f6b3288b0117e435a33591652be0cb28190041252fe22f8547f761a2e16404ca0987e2bb17ee586a820fb8d45435ec671f49eafe62fbc96885c3034640f901a29178b5f251d)))
(br 203
(br 19
(k 6 10 0x42c593fe3106e7f7c301c295833390661e2c38d1900337199c833c38d03615640fc90625602ebfab2a220cac17498b64872250e49c01aa973d249170f929)
(br 35
(k 6 10 0x6f1917f4a4c4292c8b38607c8cb941e5659d92bfb3fe6181f5054be7f2ce47897f4923f0f929052920fc5c721f2320181d035f09b86c1371990201f24a52061ab2c93fb)
(k 7 14 0x832b0393fbdf0e47f3feb220ce43fb41862bfb1a3207f43e7242fecff9929ea3117f59235a2c261f233a49fd9491602f0a7ea2ecfd4bfa37e87f4fed9c0fc36ec620a8ff0433c301f6bb8505f97f31d019fdaf87c948521ce0b869fd948cc3e41498afe8c8230fd93e2cc32fe87c8df8b064c60cac030084703371990218253761f7030d5909ea1f23f5c98fb)))
(br 219
(k 7 13 0x1207d868547ec301d09315f21413d62d3dc1f57e0ea4a43e87ca0c858b3f33d04d310f903d7d7b1681d8130eecc32931832a414d4a7a8c41edfaaee162caca93e9ce20835ec4e9483bce6086c798b882e48d3eea50a26989a61f9a7d8c485134c6fcc7b0627ba1463163e8e91b2d84a125fa00e8dd27e748a8292fd428c70c0fb38af8ef239f9a14477480ce901e5d48c74c3e414a9c9)
(k 7 12 0x711828f53887d949881953ed6593060c60d7c40a68cc90319c187d80f9292c9c5ca2cb240329837f1a91a6bfa18a886269b2c186232d340b5963441b95fd9104741331343141e71945a31a3832f90f473e98e96519b9eed521f2196ed5216e8c65bb29837f1190bf24a0ebd8c614c1468c1a33243eea5ce196a4c933e91c43332ddca8e710634c4640f9294f7))))
(br 171
(br 67
(k 7 12 0x17de55d2160103abe622242ccd013586e63be03e4123a1fcb94318138cb84eba6048c8f540c4c984b0fe83e4a40c5c4b1d2094bcd02c6e013d052163a008961637037b0248274a7b8979a2f82c1e2048060474049b829090b03fc9fd8bdca52c04f41621f23a2384af81fc7056c0245f068ca41f602649b82f70b94858192803bb13dca49303e474644f70c89a06b20c83302713165)
(br 59
(k 7 12 0x195fd42c885a5f52c4c60c0a401bb498318b62596484e5da35ce01d8878caf89fd8be22c8ad921ec4ebea2d18af882513afab7c5a1598c7dc1af98925fd0b27f7220b1030f1185a029269ac46257069ee27d9442b910ac2d0f493450acfb27480c2fa8c68dd22b03181a37487c9622d204c524a43128c1f249230a45a0218958c982192341262e2c997)
(br 43
(br 95
(k 6 11 0x1840325170891d173c8030fb1884af8816f49957c56605c7b735ea128b47a448e837009282ef606274fd4701703b917cca1e896b04f7204ab606029e13f6350a3945c4b723f13)
(k 8 13 0x12ca2673140f491f4923d0f93f1a2008c8c5442505e24a359245dbf4251ac5c7f45c978b141fd4f57b4b09766ce1fe06494620638a52716702d2a713045a3129344643e59237f8612f703e43fa2a751704cb9497b4b9702e9fa4f0a5244285f1254b0319b38490a9fc8f627813343a27090ca8e1333074275b098dfa7b1703b93147a32b58c997338f44c2d05e042d3d0b40d243c3d0940fb23a8cf53f40a56c0d3c2900d645a26051ac53dc0c94f623fc9ee062e526507a03192d490183))
(k 8 12 0x27a8fe8f65e2bf54b17f644313947a9ea248f52c64a7a9f47b3283d01254b18c7cc18178a587f902259ec181287a2e961fe04b1e1e20752e046727a9f4967b06314f479128e89e463e6cc124b12dc505702620c46562fb06be61f4ce9ea0ac7a9ea4b12df60cb93ec8ec84d2b06256c5672c42b3103262064b6c7160c191689e251589a1e621f207d93dd5392204ca316ff112fa39df12502f617b9d44ab068cad0b15174b97))))
(br 179
(br 67
(k 8 11 0x3ed62c302f16521481f2beafa1584917291924c710509eb2e520d40104f4868c92f71932e2e524a32474e53d2ecfa4f5057b01af2208ad2f901527461a520a47ead3d0040f92b05e9151c596a42fad68b62fd72a24a4026a42f3cde900b526a00cd43ec8907a7f9013fb004125ee0e80c5ca4940900a2404f49526a1a224d43ec4972a24009fd8bdc94a5ec276b70c278be8462ab7c06b7a406a54be40d74d1a240d770f4e9050129154b)
(k 8 12 0x15d69627e290bcc66293f3324563b82bad1c8fe5f1424ec9920bb88f6253945ca65d3d6a4c909ebb29729d11b35233148c829977d0a429d106629254b3e87b1300f797290a47e619ad250942a727d0f0972949288190552c3feb47d049171ec18c2091249f5a1fe964a0241b940697d4ea2e17e99a1d01a09d5ec0313d41fe5fa04ba92208e66be21fe824a13c7a452d12b4cc552ee42788ccfa2e1e8962f2e04a82154b0ff893fb))
(k 0 0 0x0)))))))))
(br 166
(br 169
(br 91
(br 195
(k 8 12 0x38a9d0a25474ab71a90a9c30d0ce54c4313890a3107fd0a1d1543fee352ff242007741d0f13bc1ff351dd77821a078952b3c10c70c8477a7c86cef0f105fa35c30d0d45de086ee879f98e23c86a3b2a00c4c7779dd19e4638dd833a90def9ea9317f92a4bbc12a577867e61aba198bb5ff03e48567a99ff0fe2ce33a7881a950fb92a46bfe520fea471191c5f4b56c37bcff86662094fd51e26f7298b0e90eaff8cc6401f29f2064fb4f100782195ff8519c9ea429de03710d61d03294fba90ccc40190806330f97d0fb)
(br 211
(k 7 10 0xa70bf1595ba9068292cd38951b3b966a4d45487ca2c6f76986a37bb6ca57fc5ba91b06a295ff548e8c8698187d847116be23a07ba006dee9e23754632bfe0fcd7c4a35ba90d85064030037fb195ff850a3957911dac0d05fb46070a1f9a543f30d07fc3f30da335a971)
(br 227
(k 8 12 0x28c6769d382ea8ea5dcc4d428c5d6d162ec7434a728ea4626a5230c3bc054752ff228d1c7eebb290d11c3a548a4341f6070a1773dde5495231c30d1765dd1d4ca83f32dd48d4d385030638607d976a51dc41ff33c34526180d4fd44b7c71bba9032ec39529f43c49f5678e377532a428c4315f30c68c2d8fd9763fe5d7147330278a7d9f99c4638638a38b3de2d8b67f211aee9851b78c18b62ff8c68c3e4558b2919)
(k 7 11 0x14c597cb0c8530d6c298b03ec6a0ee626b8603e4ce31c307d99edbfc8bb0d7481d0fcc36a41f60654aecccef07daa4645486a6242188333142b3ede1af88078a3948175df752aa329351a64f911c3bba070a3a43ec2d8191c3c45b0c51e8c1f43c552d60ff91cc654ccef1bb9e2df783cbfceeddf482a5e5fe6ee54a510bbaef37ea77ccdd77c7d83a5bbb03712f3))))
(br 211
(br 115
(k 6 8 0x259521eaff87c99c2540b788fc4533802454490a486707818423d8902c2f185013154e4b7783)
(br 107
(k 7 11 0x42885df0d35ff85497107416125be1b0a24b7dc437e8ff906491fb1dd13be5d1fd1db06448043577df55a917413d5dc024a89df2243a058691201035dcd4278ef8521f654aa9740e0c0527f7763f6df2ea4e28962cd399a0ba788df3f3258583f34f12ff8768429058687e6229dd3c5a63baff9ae281da1254d43b57fc2c36a4493e8ad0fcd466bbe49a9718f9)
(br 75
(k 8 11 0xfd8b69e25505c3ec5de2829cd00117254f14b0b152523a4a47e605e24023c91d4858685d1b3581d0300ac80f2e8fcf744f11f986bb9a8dd350bfe022ff8a467a9a33bdba2ffaa6fd6ec3413c5bdc3ec23875bdf7407b92aec340e140521b42868083a148da16257fc02c00928da58b953225f221452bfe17fd25bdd8a8a322ff98200a0513464a8342c0192ad976a4850fccbe43542aff8354b33d4a495285e571)
(br 99
(k 7 12 0x2f94f169942bfe3203ed9c0685aff9d203d3850590b0684f159354b538675d81c291fa0d734be4855ff196f7142324b005be4985710d41a429c5fe4675d03fe6a0d564797195214368c591acee71a142ad90a0c90a1b3fa3a52f7c2ea40b0694651bb9a8e55f506bbf52e20aabfe4f15b2e83ee845497c896915ff19c5)
(k 7 11 0x13c5add2590b69e23153c7a5f40cfcc14e693c52c6fa789645ff41948c80301a035ff9748bfb9c6140a7349e2962b44b290da909e3d25905ccddd29193a4dd0d001a306929a776070a096fee33864978a9e21256c831f87d8cebabfe8b1740eca8ce1e2715ba9a1cb)))))
(br 115
(k 7 11 0x11207c083d0f93b48494cb629f412a2e3a5cb9676f100421891986bad06466a62e9bab1a3352f90070a009961e6a07b99e98ce3304a1eb9770084a551ec48167f92b2983106211590ace062e842aff9290c48a15908614148680c2c04252795515240f1f983fb4fb11880f4f0f90020385673f)
(br 179
(br 196
(k 7 11 0xc305e68e61ad8074c25a7880f106a7897c87d6b002fbd259146030ba70630d629e2163064b4f12f90194f1e9065658600c2e9a48cd58bb81f2ed1facb8850f9066c517967e3a5f40f85e50924212d3c400bee997fe0c8b09e24a97da03614fa67ca580f97d20c92971f7962c53c40f1d3770979a4592d3c4df54280fb17195ff9729)
(k 8 12 0x5f2d685710be48a8900d0a3822cfa87ee022a52452659fddd0942509f80252332a0f39a4721c640d8c97c918cd69a48a514519184c8e28c748e2f126990b9a6e8c81f9be69ba327e6257370c7ee021ba7e6e948cbbf4986a912f52097869e22f8d497cc18c342dd97fc4ba91869e217c52ea4be52477e510acd6181f3532e61bb8bb850c99353967e4580fb0fb8caff85f245dd90abfe4599a971f7965493c4a912f368ca92f91263207cd4affcb8195ff77290d))
(br 123
(k 5 7 0x818f92077c4517c4852485198668521466be27f60cf4d7cc148e852d685cb83)
(br 107
(k 6 9 0x3b97981fdb2c0e850a1dcd401007a4070ba706006c3cba121403a12174d7c5246b428a16b4287ea0c70c5e6a18f98fbcb1ba6a04b1f218aa60f3c0dc1a17729)
(k 8 13 0x3916962317d25cba92249dc0fb2e9bec932e523392407a49fd87de924cb87d6fb74bb9f8ce0959c3ecb68b16d165d6f10ce068911fa678b38190a02bb16ddca42ebe97cc18032eca56d244f109e2dfa195b4589e235d00289e90fb3fcb0ee6a3a4fe14d372b88d383729983306431332f9832487d710b25f23269c2832d321427d97c8cc1925cb1f796458660c4ccbe60c92e597035068963119a3830063583d3776f70063397046ba067d32e1f65f21196d248b22485bb0927eb1f79607c98acf2e773fa199)))))))
(br 145
(br 194
(br 92
(k 7 15 0x3352e14a14f4859337463b62fd90ab9130b8462b0fdc1ee990ddcd7abfd82307cc81efa1183c4c0c97e49e2df034b8f4859305fb4987dbb90f9042925a1bf72b20b8d10b932910406a659904d15dc980e143f4119760cb93ea185d079f98028242b442d26840fa93f52627eedaa83ea1e598a5763887ab25f21fdcc8bfa49af98bfa1f52f18f131f)
(br 112
(k 6 10 0x1f42ca4195318da2b285042c11707d73c8ff086cf377c0fb8d4bdc62288263e0faae524bc4490f78f084850b2d83c28a0d8d0a267a0a42c510640fbb1f8593)
(br 132
(k 6 8 0xfa85e2491219261c6d80cbe27ea05e25720b93f47ea41f5ca4bd83e2a60c3fb120c5047d0b4955)
(k 8 13 0x1d4aa3a90f722e5eceadf68e15504425d10e3fb5fa0ab427a2a90b7d9a8126f4f61c6d9b6ffe7ea172b2856f3084d6a41fd49550b2856ed4833c39ea4878870f36c5f33d551243f1e263f607a3cea07f7053f40c832930b293761407948fb847cd2241e5fb82df23d84d0ebe22554108f898897ff5490e921e3f61650a7a2c82f343a42c990e4fd21d241f132fd3051ee4590e99b46334fd41f62ad18fe8773d213517))))
(br 154
(br 115
(k 5 7 0xd1215914c10e9acce9044b1439a297d0b0a59a548179a0f72f7335620f72f185)
(br 97
(k 6 9 0x29508527ee219f9be805b7e680b6f294b042e22c9c6869c77208ee1f0b68e359f71f9b0dc6a410d7e443cd5f31da99cd970de43a1e6e5841a903eccf715f91f85)
(k 8 13 0x1ee4a4f19b970e03dc940f1fb1bc3f69ebf607ec4c9e0583e236059130b4628c1f70a9f211c2d6c945c2511846f605dec0ce587c7b07c40b5b17b32532c4fb3870308ca32481fa9f960ce2149085f74c38a168c422791c2c821fa2db3cddf2140b290bcd86e230d7c59e32016fee523fbb899e329e22386aeecf17c43207521054c19508d8a3178503f542179b2e08d249e178898a13f51090c0b818f9f98cd69aa60c8638a48853897e8fe18060991a2929d1ce852821099e822c9de8cd41385678f)))
(br 179
(br 195
(k 5 8 0xf6810dc5c89bd470fd48e1ee248a923a3b88d1226209ba951ff25474190e4464f7d0f10f)
(br 65
(k 7 10 0x216cc4f1d1030db49a78ce809a58d6fa9e2076207654893bf49128e379646f1f7748bccbb1feece140dc4a30ddcf23d19ddc4890743d041d07346cf5b1461e21d0f2041e7b13032910c0b92948b91711cfb88907c98295b09818de291d3f919)
(k 8 11 0xcca93a190f10f2d8cd9d06655d2262273c74b06f4b917a347041551c88ef63a1722e39035b08d122da04f7722622a24b91702e39035b02ef620aa8e912233a6e44ebd5fec4711d0466b1b44cd7d9d0b229d113c4a629ac8a324c194b181e5b7d03003c11cac94c01bef484716c8e1303832919d31473a0cca819e9172ff611e781ad86e00cdc5c28c0ee56c51958ba8a89bd470fd)))
(br 174
(k 7 10 0x27ce8030fb28ef51c6e9466a3ba0aa88ef611f74619a80c3346723a1180c0fe6067463189a8668c7701a0838d38c47c844c5d9779a8211b7abbcd9d3747d0f10e836dd8da13bc823227c882dd1d030f)
(br 164
(k 6 10 0x18a3d1472f4cf0fb1097635642ed48ba26ee3b807e0d098ce81723f485d8d3504c5d878a343c0dc44741)
(k 8 12 0x85254f93d81801b890c68b9461c47cee425d1308ee20d8cad8719513e4858d0d63e25d9c8788187808514945c234bf6543ba7c83e3466aaa16d14e44aad8981246e8634a19505c721c85cbcd620bd181878e92a0784c0c290ca086c2368c3f92eca80fa303191468e133559082261761e342177461e2061ed62c81fd1209483ee21bc0f91fa906d9e9529a134542209467f25d6f191d65))))))
(br 193
(br 173
(k 8 12 0x509466a468262363c3d3e48da34a86c0b83d3e4cf22c1e9f207c5b87466a2eca8eaf81d689a81ff0f1b208260ffa343c0fe4e4463ee688be42316e19a8ed1a98de634d1d040f5f323482aa0d63db61bcca4a6351302fd951fdcd6f4951a87c68dee3fbaf8853868f46661a2468d5317651e8e09a31ab2779decf2f90835f1531f734634cc7ff0983a923750c37b8f83f4f430f3f33bdbaba03b068f1715a2e29ab53c3f239907b8a6ad2f9a304f1f751a9a0e183eebb30cdefb607ddbcd47a237b823a32f963290d)
(br 125
(br 194
(k 7 11 0x4694c31d4817770a3456468acc6ab41f7346354dfdc08c3eb28ded5699a91532f914c09545fed1a01a788062ffd1d4c2d98461384c1e9e02fa49301c29645cfc668581d1fd11dabfecdb30cb230b1bdc7e4c8552acc0fb007342f7401b76141d0747ecc0e8fe8a9456ca83ecdd07d8ffe7fbb3cd0b1729)
(k 7 11 0x7eb3ed07ea6c6a51bb0a1b0e88d590106ccc3fb488bc54c7c278984a2f17b13c461e2f80f03011703c1b0120c1b1f3303c0f3fb0269e0f2f10fc3f22a67e60783f5901214cc51c28035a659f858460f17b94e2b9113c465e2a71f73ee0750a3e07e78360dc2998b201807a61fec0ece144fd0fa8a3da5207d681e7e1604c7c13230fc3d4cfe4278f90a66768fd5a1607c4c230f535d))
(br 177
(br 101
(k 7 11 0x1d008347f48334c663fa1f62e65401035b04d74034a93a956f07b858d305dda9e3a24c8fe83df1c0d2e80680eea542de42d82ee41e0bc49917b98fb03cca33c32e81f200d8d323fa28d8e340b0f70d25)
(br 113
(k 6 8 0x1a2482e02c0cbdc94044ca4918526f37cde27ec192883a32d926030b490160d1743b90a46a51932290bb989)
(k 8 11 0x5fd6285f38f6da4c19be1f9116c3d0f4fec1585807741f11c2e4e0c07f47cfcc1f3f914d7646bcf4c0bc63c0b9313c45097c90cccfccc51593ee3f93dd3830fccb6f195463eb318d6637bacc7cfcc0b198adbe6f14cca3fa7229f62fc9ffc1d138660b933f90661f649d1e186dc1bfb8a47e1a03e8e3fa0f14c7affe11c538d0fb04c1f460723e66b628d1c5b030b3f9d30264936d3dbfc0fa787b89e832d8498f0f8d3b449278f87e1f3f51fd3f30f9)))
(k 7 14 0x490fe4bade2fe8bfb223e3743dc1a34385fd1fa1432141f7128c3c27b78b4ce2821bc57fce2b15b05e29eba06f742e284cc148f81a06c294d8c65a106ecd7fd3ec07d8d9670a53b10a71f616ccca67f229aee9c1863d30634fb58bfb8c7a7063f13ec53d31bddc47e44198d817330ccdd290d770068fb010c746665980317630d8517576c75351a7))))
(br 205
(br 173
(k 8 12 0x1e674d1519a92a0ade43a0e879aaf828ca40f8dd306f38d17098a3379c687e0ce88e820988ad14716586ef50886df6de9c69a9b93a2f68d1c23130d42b411d0755dce8ff86f39d8d0e87a9860979a98a710eed0424a1b8e182b38968efde6a0be4fcc231f9a48fee43105252d4f4222c8c43bb152ff3a2459763408f046aaa5d17c4433197c95d1ac8eedb306847711e5e611b7bd195a1fd0789faba412f963290d)
(br 177
(br 163
(k 7 14 0x12ad3235bcc28aa8ac0945d0e02e4ace9e3be37d9cacc30059c492194435547f40b81a9e3be37d9cac3303c402060059e746a3bd9c35560e8c4b2885503d31a7060fea887e858559fd157b489158077e2c02ca7466e80ce8d46087ebbc343ec1a8691206819fd8bdc79dd5d)
(br 183
(k 6 8 0x28c0d7c01d186c2b0743f754c37a807962669aecd15f18d37049bcd1ce91c47030b0030b07de98924236e3ecb36d9fba8801e8d1966db0fb6701)
(br 113
(k 7 10 0x14dda3903ec424e80c1a17723a4cc4f5030b9c10b9d017721b1fe1dc02e29d1993a5f10d0d41a198360c0d198043ed165d8ff8f314c37899984921b388c21b90d2e4212501ef0ff2ba8b01e2de430ba1)
(k 8 12 0x17c566a221acd9cb3710351fe8f30343f45f1ef1de6a6d998435f10d6702ca305d9b8e28de0b3b8de435f107fbcf100b8d9a7d8b38b0ef322990b6ddaa20fddc21db670391a8194c841463e57c4eeb3ed4f502ced144857c476a78b4ddc109ad9906b1085445367dbc50cfb6198a28b0d8ff0d4278a3fc3c43427885818080d8ffbb11692338cf8a0d54c674581a4c183303dc37b5457c4fef444e87e8b36703e2f454237f2cee3be8a848b003becf6732db03ec5d4921a7))))
(br 137
(k 6 8 0x20bb8ee0687d9f68820fb25cce6407f68c82ee54a143d0cb96f8742bbd06696df8ff08c3f40fad0b)
(br 153
(k 8 11 0x386d341021b349711993a07d9a66a41011831e60fd0d082020d0ff97684295b65f30629331b020d0a4b29a62cd25c54c291299b58db9fd28c1e21085b6de25251904bbbe36fbd42208377ca1b30cc1a5220e9c18827eee006a6275d2264ea8634dc77d183ec0704208fcc41676320f6c59c1924870c35146410104c02ff27f659966925e207eee78135304cdcdf04a81a38328c82214901d385)
(k 6 8 0x29a58a6fee511494a5298d1449210be400d4d9a194a25d44cb290b10a33512145f292c6148290fd56d480b03085da99a385b38b71)))))
(br 211
(br 177
(br 196
(k 7 12 0x1d2ec3ab61463e2607887e7621ad18e80f10d6c5463a1ebe03b466aca2345c1e27c91c27cc2bfda344cdc46899ba3aa63ff8fdc7e6108519a9f9a44973c1be92427e6078c584a4fa306f5f94707bade0b0c8d2982151ef9a84238d1c2e9808498727a8b64780802132e56ebd5fec1f993c516025b0fd0c53f30ff6e30abf2098044b5b4f10f91738253176df0185d30b)
(k 7 12 0x6e88d13371ba3a29a248529dd8a7468d00a382ec3e43c42e55c45f1b9de0dc6a98068485298040f2241e2ef4dfdc2cf407a987e610d3a149603b6098049e74379e585d2f47f68d1ccf3465458e599e58af8a547f68c7407bd18bf40f10ed83fa4e0fee78092a67809a6285a77a0fcf378d35))
(br 185
(br 141
(k 5 7 0xb601878478f019b8ee428185814a14bf65c061d0d)
(br 125
(k 7 11 0x6aa1016070a0f87bda5200e158a4b2fe8298fe083f9f4e0f98a3d25f69485f20f70463cfa109ebda1f3b43e7f6523391af69985495f90065e60a67a93422340e174c15cc81a3e0a47d3f4cb125bf32158922bdf1f1f502eb40fe792a0d0beda9)
(k 7 10 0x7c9d2a4fe987da174fedba539e1e86a22a39380d2a2580fded0fa88a21f2490e7afc81b521bf9613b7e643ece0fa284e43a67689e862100242228050cfcc2967ea54149f9e785dc11773f4cf3f35f91bf4df42eaf84e07834039ebf2d36303ee3e01868ce2101a92d)))
(k 7 11 0x76ddb46144290a6e0ded0347c3ef68ee03cb0b29e508d3700e98bb656b2759e458026a00a08d9aca4208d54c272850420d49b7a66a021486bb8dd5185ffa30dc313a6f826ee799264bfb87f6997681a3ea37628f3ec4a300d4c0bc693ae91fec0c4cdc33c789c2137b8cea206084bdc212f1db01d385a7)))
(br 175
(br 173
(k 6 10 0x414e9467128c1307e7948526e6a1a86a411306e34cc589994f4207e71a663881f2b3f335c3084108ffb3c4c2fd6097607e7bfc81f71ff1fbb3cfcd3c06a5fb863fe3f75d9a263cfa3290d)
(br 177
(k 7 12 0x19fd228d7c0e68ea4a93710ec5c40cb135d080187a9946033a19e025233ea5c4a3d1353a51a46d18030f0f104b54c681ad99837bd3962c6778d41f21c69f99988661d18a731aa8783f38d14ad94e4217b962c32f130c53bababf20a57d54e14782cf296303ee06cfd14f10d)
(k 7 12 0xbfa3e430cc374340f9030b29e52744e8d4061e4e9044d4c34f6c4f3a61a85041fd482a8fd194882a3d3350128562394bcd86e209f82cf5f90d4bdc2e33dc774a43412a84f435208363c2aa8f0c0fdddf06aaa3d3db0a441c32703c41a30c3fc96df5b0301351bfccfc85e6a12f1cf33a7)))
(br 163
(br 177
(k 8 12 0x1a834530083466fee519741fb62980fb351fd2563419c681a3fa34e8d1afe67a2e9071bb68e6181b1a0074c00e991a66fee7a2e8666e80b7f83dc51c183e376c330093ce8336b0ce5451b740407dac4dc671a6a07f445c6d7f9a81e22c1f1add01e8b8d35551fb03de42b0f856b95505e31e3d0f4f0dcf1a6c74389404c10d04c02548687101304347f68c135d345623304c12ef80e98585319e989e2dfd10cc022f89bf821b5316548a406c3803429f2890f03)
(k 8 11 0x2584133284036794ad819a897982f9cf0be40ea4472b48d8503d38b711a73a33001e9b3d4ca401b3d540367d199b582947001c12950818036799b5b88660ff3ec401808061a00c5dbb8617e4fedbb9e5236c4f3a03e3441146ce1f60207a70b4e1482933d2ccf2ba32a9988dd1126c4520dc1a37b83ee8ca76c29279d11a19a3c78524e4a8521a1985f28a079531edf8d35cf7131))
(br 217
(k 7 11 0xa149264cc19b7f285099b581306805be06109e89e169c148d34900d46145142af890896de0f485270ce4d1ca9951a782291247e7e6306e52cdd85030b04e13d48680bcf90be21b524cbb4b91443c853c44281e27fb290bd303d107b063f0f44f100f4c4b5f93fb49a159)
(k 7 10 0x728426b042366b29093a70b4e6d89d931391821350f5b74202cf44e28ed868086f13d42ca46f12c2ec4249092e840d64249e84e462644921379e89c045102c259fdd0a49bc05928877c0dc46f1bdcb7ac7509ca6da88c9d10042f7cc96f2533)))))))))
(br 156
(br 154
(br 169
(k 7 11 0x28432c31f01b8766d37109cf61ef9e3c0fb74853ce6199e543f0ded8509c7b13ca83f0fb1481852cb02e921fa2ec5cfc342c77998b369f38b3c369f7b8a9865197bccc3f707ec2e5991f78c84f1187e8fc3402cbf43c4ca0787af6bee0d351b)
(br 157
(k 8 11 0x41434d10ccc8504f520fa68ccfccac6f0061223db61b0a93761de746f218df8a6601f607427709b10499d1b276149d4a85fa228f49d458187ee08773d6d8ce07a612006db67d34a812c7d8fd83ec4f42aae1a09484e91d4c475b05fa5eecb00c4e1fa138212484c5430258f4c09d0f150b86e2125549e166a1c5092514cc50fdd47028b093f11ec7b12818869ef2e0d9041f219f9882218de1827be18d86c7886778c65243c3043491b049fb90aa531812861a7a2194c129845d027b092719)
(k 6 9 0xc60497ee0864bdc0cadc688621d30c7a666e1886328202f34c60b9ec4e05e680d0963710160486c345c0487f91e4600c245c9902d42927af60594c7b0927198b)))
(br 170
(br 169
(k 7 12 0x343f461f797e8fb94ed00cede72fd142c30d0fd142c3ef28c372ecda6e211c9c390348fb414b4fa40bafa82e7e1b770a0a543464f9a3dda0be58465ee42e99427f76278e414afa8ffb40fb9191e3c0dac0b8f88e5ee0fb0ed0d358f8a43f4dbd33316612958d61f8691d1829e74a885b30a57d4173f0dbb3b87b30c943ec1a1c887491f91b582317bb2d7d423d329030b)
(k 7 12 0x1764f733d90ed47f383416e36610ea54aee3790c0581e230d1702c0f05c7c34940f70bc48c2ef63d83e2e4f16320c34d14a981814f4c0ca413a381e20742120f5769a0f6a60652820a5c33d13f784694a8705a6c3471ce07b86e081b88527389ea935dd818862fd09ee531a3790d051ccc4680d4c3610e85c41ee8452a61210c3ec6f2933197f))
(br 98
(br 194
(br 190
(k 6 8 0x1920197c404c980d24bd5da785f7c360b5bf87f207bc78bb3f12510a523043f51ae20a6cc8d4919178b)
(br 82
(k 6 8 0x16c980a5dc9926beb962fa8bb498b3340605890fd19a2ec664c26341ebf99b922ec2c3603fedfb1259a4eedac1409193f)
(k 7 11 0x1fc0a12772bea3f9cb0936ff3f11fc87e86ff8f2e4fc42d3f93f06b3f1b90b97f20c14bdd7d4419f888c3f45c9f88127f202c79fd7b84f76d8c8140663eec820903006128d024fc030c8d4190f7417f306406051fc0a5ee0d806bb6b049f8ffafd8c2118b57cc24a19e8d61c40c32121fcf5263f818f624f682afae5817cc1989b60349a181ee23ed0fd03131e6814c9988c84c68037f01ee4f19314155)))
(br 210
(k 6 9 0x168c4274b5c4410d85212fe334321241316d0246230c9f34f310c42464e2ca1fddc14a2c642436105dc411931330653a11819970f7ef10c1b47968a319316ff0fe928b7b53)
(br 218
(k 7 10 0x7f029fc8f66f99f1ecbb6b8f024509fcb583535c786a099f0243f6b3f9af71ff02903091dc323681a08d673a98ff80b02d1883ce049adb5fcd7ec0cc59b6937f06a366b0587324332514d0cbd2d9d)
(k 7 11 0x19a821c40a9a3319b86822ed045543d18cf790e4f91eeec0c4a8bf65541cd0333d1964c0b2eaaeea5464328f652739b5fcd7ec37fe0aa8c90b065945c0c240d7627ee21f3848672a3342c5f72efbd4dce833a064a14f9ef13e40c51c29ba02d1b8f380b950717f2493d0f76740a4639b420599a66320cb34d403f4cc66540c859a6673a0a5fc3272858feda5303091ff))))
(br 194
(br 82
(k 8 15 0x5dca249d185ac8c01a4d3f49361394217f3d0903205235d819270664c2471136144d0c858185f21ad0a0b93bb4488b6b0309c0c9c53f40c31148664c257d72c45dc80c309be0fdd92c5849060290a2c8c2306dee241c674320519aec8d121c62c0a060e2fe420b1c4c1198b09bf113a41a2dac8c11b5c48934fd308fe7a2cdc4331612bea1fa19219253084851b05ac159219324035d8285919f859ce8d8b3191173a193d0664c190fe9b4198bcd098d)
(br 74
(k 6 10 0x554f2387e8f6822ad191627ae8fe6583f41555149d175468e7b2aafc466aa91d9e826613b9a4998aac68055589)
(k 8 12 0x8e7e2092506f9b9254f17d47e47020251a411fd03203090c48c3f5ec0f7049da2f7189181ee189187a030900a8a029187f3d0901e584fd2301606125eebea07f4ba131a03ddfc193141550f63fe470ce1fb118298206aa025549300d4c050168c1182dd89fa8b036b36d2672a2c0c257d72c0909c097b0ff0124a31df1160642c9dd8312389012ab7e242806a60bdc6293236b36d263f8184afa87e84acf03326530bb9a12ab1a00cfe6bf606495122e4fc5ef3c3144a38193133d66037f55411f5)))
(br 82
(k 6 9 0xcd3a0ce55ac71042ff6234dc432ca0a4bf463d30fe9a716664585f56994bf99a62da120d83d7f334c424063263212ca0eecde91b24d3a18e4c7a32cd09338d)
(k 7 12 0x5aee498cb9a1ae798a08cf331b1de6666b3d0407ba08ca984f2d12ce802917a61e2d6204c418cfb83c46181334128c6165092e41fd2fa83fba6727689d7618ef8a32300c257d4272fd1c486270c77f4e054c02b8a153a0d3a3469580a8ae221886be66eb885d43a333531129f23681e22f94544afa8a54d03c45f28a8919e9b582518b688d3165062a338b18197f6f3341bd47))))))
(br 176
(br 178
(br 169
(br 192
(k 7 13 0x8e042e0c70c32003521a164a0983c188370dec148342c2907e6ee1b864a05c8c369347dec1798f879741dd373c32134a463860682e52164b961345da1ab329623be18685e6531e25fa05c3cbabe0da17e8594bb8247b17dc5c040cc184a3110efc4975caea04b5219291423f8d99dabe3521a313f)
(k 7 11 0x5f21612836cc036cc164b722f30b3170d3fe90b94b251f9662f818489ee5980f79f3cd752ccfc3427cd25bdc6e8bf4942c0680496cc64a45297e8774f17d14846173f03e5e6169ff48032a06507ddca7886507dc187cbcc525fa07cbcc52be09e21f64a2d3f03a1))
(br 173
(k 6 9 0x234c33517982535cf0641929254ab8da101ebe60bcca556425897e524d57cab0ef864b588bb566a3348404e6a4948685f678348252cd65)
(br 145
(k 7 10 0x1d2355090a10d06fb439a50a153458f48c8be62128421cd0caf89fa8a1d1346143781743a27d17c170b9a33e140fbfb83ebf3a24f7292846797c9a99f0a1f986f75ff0f928948ca48e91ae787e60f42e92213f701285945d0d5040f704ba8683d810b81eeb93e8930a1e395fa9)
(k 7 12 0xb05c34a17b06ce894858b3851662e521a4a02f372406c28ad922cc34863d95a681a4d086926a6fb11866a06a4a02bee7487d8a559c2868c832e3843b332bf89b6cf00464942f87c8f486a47b0fc5c76d981a0bafe892c599e30c940477688699eca128422ebe262f809689a926dd4165344348b22c5c416d1fc774415b0149297f))))
(br 154
(br 169
(k 8 11 0x33018bee6a3d8df1775092b3351491868a11981859493e84959c10d00b5f7031825fa1a092919a4dcf135940f129142136a6cd9c7b078b2751f13f75f70ea3fe10acf3ca110e08521fbd495366161a6a4a1485212168f62d5f30a594cc2a536ac67a6b28c35997e964341fb979964a4d4292f88be6dee14d09de0d164a6cc647c22c66cc0a40c6b664a50968170b50819290fcc0ba935b30d3f)
(br 145
(k 8 13 0x861f00c12084fdccf6735250842300632cd5f333485ffcfd4cd018cb3ee3b9439a598840cfcc33cd5dc3520e6887b90d4121725032cc64fdc28e682e1fb032cc6436a4dd178891258711a27c8094fdc103251713419410942e053c8501e524d9d166d1593743685c941effe0ba794835d11a2be30a9a6fa26a40c29f4c433f36f121534d142a8835d12869c5f767c2b3e699e278199e4be68172505d3c0cfdc59c29660b290d1949)
(br 157
(k 7 10 0x428cc8510a3e7e6560ca3e5133a70d43790d7cccec40359e6b6619907bc68a48927a03cfecdb9e1b5276e747b0793c36e0b3c9f26087f8db124a0652345664a13c924a7e204bdb66d1379ba17439710c7e621e18beec10d8f1bc2d529bc86be616c354d43493d19)
(br 177
(k 8 11 0x4b250de4a9ee37c0b4b2505268ef892ed4b254f70305b1e30c976c2d21d948f5cbd972ed27e85f16733cfdea4171305db6df06aca293fb4f2503b30b3149f98299dc307dc4f7c10d8f0b4f6149863f75f70fdc9f25f10d25031bcef06af98a2927a321ee24458b8b4fc3d90a884ba9096ff22f10ba482e9e2690a4214a5e18b1032929b0605d252c4f0ba8868423797c4fec6f5f33b5be3f11fdd987e2dfcb6725cd)
(k 7 12 0x2d4250d9948b83514e0a1d42f6321f887ec66a486b6614316321829e2191f76d9948b86a2907ca23210e6bd99aca149a65f9030a442e9aa44f2903b3034b3297720c1e5487da1496d09fb6d367a08498521cd03ec5258e1816b30d1925a7)))))
(br 114
(br 82
(k 8 12 0xca743f0d00a320bf46434148c89f317c4bf464341fb683674be624068c93b1e4e8664f44029279a07d8346f0f948cf49980a069081ff6b1ca5fa3f0d24ca7a5dc305fec3feda37df04be13e63c07d8282f040c8f80acebefe61ec2c934f93f5b5fefa44f95b04f96b60918294f707d8bccff627ee097e84f91f448429343dcafb868188f1121f6d069ece99a0a5fe764c5f17cdcca33254bec10d038d)
(br 190
(k 6 9 0x2c8cc5f711868d14931ed01eba2c8f96853ed8731fa21e94fb6ee7499992db12cf4189a8e63e34768fd93c6d390325)
(br 214
(k 7 9 0xd119816ac81a639b2608cbe4e9330cced2929e88c86a0d624be42f9647ccc141980a6a1a169baf66e929480535499b5ac1a9098bb9721fb06fdb9230d052fe05650b23e5a7b17fe9f356e9ba3f64fa3dc915fb4f015ba6d392503)
(k 7 12 0xe7bc0d19122ca7b0cc1e20d2503019351ec4a061e21a8069e230d04a071afe6bf60a633a20c9986ae907e9e2303fc359829a86bb872231944abf63bcca0d0974cbe9f21297d2e3dc0c3b9a8ee671a3fe03f6230f1cf680fd8780a594f1f2d1dc89050b98f74f00a7f6dd39032587))))
(br 170
(k 7 10 0x1a2a6820d33c2995778cf290d01abe667f4998c8678f81abe6e9330519e410cf485fadb02d088d06af98294f70a73fa4cddc07b9284617ecb9cf250f77b06b5317ec353e43cb9298679e12b69c8749ac2ce933cf08c724f53005b90f70fd93c361c6b198390f70cc1772ff61c8660f71c92b684ac135982b30f70d1703)
(br 98
(br 126
(k 7 11 0x60818b8411fb172bf61ef9e458b229499d13b727fb1b8291fb1fc0a6a4ba4c35050f7cf0f133c598b8933acf6d1dd3a6f1a00a7e26a108fd8ab3f10f72e46a0f700a03491fb870411fb5f7048033f10f79d059a7b9e9839b3a2e4ab469647ee54abc10305fb9a3f705382061f9d98288b2900c1f71f98879a52594919170d)
(br 74
(k 6 9 0x1046659924673c4f094e674050673d3a0c9dc59d1032be665331f0cd5659430f11dabf6171069eba064cc2fd7743032052fd274abcf0a46504b23e1a19a4c33770a69e499d8d)
(br 100
(k 6 10 0xd47f35fb0d4339e16ce8fe60286a18a7bbe78d62307b8df26ff4f9d0fc5c341722f9acf930cc7ea4f7713c8fd499d8d0330d4ed88644915829cba48c988313fa70ee1a19ab062a13f051ff)
(br 230
(k 8 11 0xbf63e25cf0079eca0c82e3f965ac198b035f0123229c323fe06a61f888c3f11fce7a1c1642464ee5c81afd8b3193b83f3290c89eeb2062e1a0626a531ff04a321e23fd8d412d98c848292fd0123eb21427e7667e1a0a0be062e052326b03cf14c533f06412be3fe33c1419530330ebe1e233d043be79ac687e6fce79730e2e494b33f5fb1243e02864940cd99f8b86c7e81206aee438caf8788bf1a065140fe43f47fc93028b84a341aa78143f6b770dafd)
(k 6 10 0x24b90d0661e20d41052ee05034640f1035f0a9ab538f8a9ab0be9e4931438d01bcdef3a639a051bc31a1194904f52914c65fc0aa7b33f)))))
(br 194
(br 82
(k 8 11 0x55a682c5914c58183e0a588c34d4f71dca105ef07f3e62fd284160a77cd1bdd4a4303ec23448fb858cf481fd10180624d1fdba3061149460e686624671f6d1fc2ce8a8734d1198b0325f20ce8859cd0539a7ee0616920064b0a07c94a41921c0eac2240633163b80c2e9c12497b4868f0248646832fe63e7a1281bf83a42c943f720324bda1f291d4d405d4852327e0b6622446d1164c129090293d66e0c6ce8140a5fcf413dca494c31f05770a243c4dc8c14f90592fdc14fd250321)
(k 8 12 0x2e8fd8246b45918ea175161223af77b032031665fa3f05256d1ff04a1ee230064ada3d9d455e08c48e273c0fd2643e0fc8dc83f605a0c3dc961c468211f0f7005250f789cf2249f3a308828d014bf4053510c3e1ef7213f6fdc450fc6887729f0f7a3a877351742418ae88b05a28168bb9254f2acc13f1508c48e040bdddcd41ee40894247687e91bd817b9e87d237200b727b4187b87ec94b90149d0295625037f93fb1724b220ff9742919314f875fb))
(k 7 9 0x6621f364c33cdcd40f90d7cccfe9337710c21af89fa8a6924f9d11666b29982ae1494f606be598b3a92ad2534c35494e595f1212ce2cdcab096a4cd8b0ee03250f90803a90962ecc2ae74dccdb1496d17)))))))
(br 171
(br 116
(k 8 11 0x4381855030908c3736f9c24534f9d0dca600d4c122995625379d0f8d0855f70320806a614d7ddba0fdb79ce8988d190cd71334c4de75e44a8668211f38c82712a783f6462fd954240d6c095b43f40fd2fd9bedec0ca09033af23c93a6e5b1ed4ef4272f8dc811f5ed4c7d48904e9e8f2b1fd563e268e064c4133eabd5db56079550c0469fbceaa29878aada5a270bfbdd4ab7c8196505832a63ee0cb2557cef60c8ca0b11467740cb283eabe0b4105e6be3697eac5f5903251d)
(br 77
(br 157
(k 7 13 0x7b12853a5074c4a5a10f6a7a23d8c61526ec18a49ac10c0e842467622988d00f042483a214cbf770b5606b04bf98d6fee7a20824d7b693ef176d61eb6c245f414714c01215fdcf44376eda4e74010cc7b53b50da128084e08476b04af81882328065401a9da80b9b40c824a5080fb17031ff5f1d29)
(k 7 12 0x3a37f893db3a14c29a11d071d36d10a8dbb1481f6e26e69a9cee6989a200ee52c9d310d6063718206ca0095b03c101b30c1a303198126b3040f449d310046e6d99a5e6ac8419b41f65e39a1af04035f2905f036b182061269ce85f2941d10c13729ce988a62d80962cd95052cd035f85ab))
(br 220
(br 196
(k 8 13 0xca9a1953435a153526ec6b2ecbf30a125ec3ded3041d5f0f95129065a3268e83a823207d80f5f6b04abe191db116c1602f445dcab06a405ad8b64a32a2004ca329a4482e1d05216b77202e524a0296b23d885832b066440482f340b54a14a441194fb18285a92147d0b2917605a8c9474643e4078c9ac12106beafa17622d90a016b63205c2cfcdd8843944a7a9120b9392a89120e8dcbe27885dc80925014bab05cb60cea49e6b0fc9)
(br 126
(k 6 7 0x1a24b5983b9a059946432b59624a949466d191d7f0748235875b44e879268e668a4742c9501ab)
(br 96
(k 6 9 0x1ac12cd1623309c7fc240901470ca312da08c8790b19862ab3716406745596504290b02c294691bbf6821f7191d)
(k 8 13 0x118f25b344747c024e904b60fe8432411d13a1e11464740fd0f45c6b39cbe3a1efe0083cb951274323f563fe5ee668826b471570aa107c5645411d1ac820c80b0f22a08e8fb8476b049d24d2adcb425594662323a3fe3ea2743c6b04812371f5104456bbd470633af2142b2509ffeac24041b48c7ecbe2fb5805bfdba6540b41b906426bfaaccb1f97cfc6ecf21572a9e229a127451f38c988ff80b1909f29529a1345047dc2955831e702e54640f36956174205ce8b231417ff1d81))))
(br 64
(br 196
(br 118
(k 4 6 0x2e130865f229d89ec3ce55b)
(br 195
(k 6 9 0x1636982168d17162c92caa8f6723a25a44f6262183ef6b6324be45f78f325ec194ba44550245c951d7db10f)
(k 8 13 0xf628c251a2e2988e2c878b58989a0b57a85951648489a3e0caacb21f23a1c9542468c7d45cb90cc7ded6c04a345c078b58b37107fec4243c58b59c416b62fa8f6524313595920967b96834890a298c8fd5ddb7888d1708617551b5ec74b63d92c4c8902c743c7b086aa393d8e8f6b6559ec4c433d8781e890b2ca331b97c7c5eeca311c5c531fcff6121e5bc13f10ccbe14858476b0496f0592588a4b1024a704b128b26edfc5f058befe617e54510bbb05c1e5bc1ab4f5)))
(br 126
(k 5 7 0x1ac738dcc40bab02dae746b06594dd0b1955631e71d)
(br 216
(k 6 8 0x20823a6b5c981303eb468e0f53190c5ce51aec2c0f47a9817b5339d3341615777a25995631bb29410b27e5d94a368420dd9641047c1f77562ed0453a331191d)
(k 7 10 0x821ec251d260f25f27b411917cc1ef3a0243c588bca8192f90faa08e832470e8323cce8270b20a3819e709e5419411d5f31261e224c4e828e11d0432d1ca8e8fa9ee0423b5871b366ce84ae6988e846b7446a6a8f9c74c46419a9833ef0914251a6f789a8ed60ce4e744d0c89a4eb7989b2a738fc466ec0bf2ad69a738c9892a07896c23a3e7a11d7f1ff))))
(br 246
(br 38
(k 7 10 0x490527de3bc27347107dd6c4080849051c28cb7ceef531268e82320de61ebe6299e43dc05c083c06744e8fb99a290a481b1a10634633ce07902dea408b89e5459149563119411d002a2b12c83200acb2804d883dc021e8658962b24e03c091f52f907413622d8743dc0f2780d580123a98720f70e37f295b95b7b03)
(k 7 11 0xcd462120f78778480e683320bf85b7101472c40109c72f3a545ec6845914a08e9ce79099037a0f702469d182e04067405a386d05dd8e96c5b0f709c81ab07f2c87ca4474b62f62208da059b4be122e298993e0cefe43395b95b7b17c3f84e084fab0b0103))
(k 8 13 0x480e680959498890920bfa380b63ff62a3e70fba568418dd9647f1894a08e8de6368b84a8923c5d1c6d058e818a09b82de44f2ace231490f04eb2ab019d1ba1f8ff65f7290ce3504941d20c48162fc81702451d2f54c2c8ea08fb8c8bb306cc65149829ea9ee13c6cd9ba2196e472598179a529628c74515b19591937621994640268c095b17d0544a41484d8bf8853f5518a29246816b6014f0b64629ee83a2c8590e1d415f713ab03))))))
(br 141
(br 131
(k 7 9 0x1526b0f1d16c5b0f8b9524f035ac3c0cb91590a03476a49e01a4dac3f3404949c400df4a54c66fe5184f3313ca53d4712e4fcf141768c9e6bcd0ba9fa4f358ba7ea52fa0a5f49eab94b77)
(br 75
(k 7 11 0x1dca733015c40d13d54e6635874a5bdc2ec0dc4255d99805712f3992e4030f14c3afe03c0f34037347fcaf91ac1ab2062e94bbe883a47f8fc412062c4850fb030504f16bcd0120d034120317a30982ed652ee16019a23e00dac3c13105addc031dc94dc01bd812033b94806d61601ed60603fbcd66a5dc28284a2ddc87c460eb3cc263eb586a85050f0db3)
(k 7 11 0x1dc588780f0d250f40d02bebde58092cc0c3f57700c7ea01e586877cd029963f036b1701a17b94bb80f033fb0a40333452ee1b964a028fd4668199a2977cb7b0b0077207868029f8781703b9252e405e6acc74c53e82bdcc83f0dc66521f868b82e02878be0d02c3928050fb0780605877b13ec1a68bb89eea9052d1f)))
(br 131
(br 196
(br 177
(k 7 12 0x907b860aaa1d4ca9097f910a60a9aa9788f6391041a0657c54c2f12c546531caf887376beaa3a2e5ec09551cad8b154acdc4a96718c329a02434069f8a8442a69f21721e2160d890bc42fbfd834240d5b49dd8850d2985abe3a1e0420b473702c60d182d1c33a668c161a120685abe3a2cc2c190d5b17)
(br 145
(k 8 11 0x2514d7edec3349a7f69f55f391d09407b9494dec72b610a1f8849e93e043d16c949f0e2a4927a3e90bd809723907402fa2d9029d09125523a5249824a9518ec285f50fe43f47dd30b2e41fa1a5f6b36ce787530f39c5b770a328c6494041a13af8e800bed08026a3384a027b290909e3721fbbe8589c65df6842788c89e3624d699a83187e8fb96bea0e824bf463d3290b24c0f3342c24012f84b960652a025f1f1d8517)
(k 7 13 0x3e422d8fe8029e1583f51f71b8f805ec07b8063f46be717c743c29a68cca1bb1ac03ec0424a6008ed08cc1d0781b8aef622d8020f5301ee1ed603c03020345c06e087817c101c50900d25c50346ed480ca8a617b8aa5fa3f0db51d2901a0103403024981a2f8a120099600c68fc5c74640d0d30f1678343daca10c8e866b61f98c1290d01717f)))
(br 216
(br 177
(k 7 12 0x18c5319034a6034753a19bb0f3344eb3d661ec6188c80d630cc689d2098866ecac298c8fe246988958ccc170fa816372ec34a40d1b9a8170d3f890b61a8eaf8b6661a904dc3192d9c3e8127a980f72f72c5865e2dd09c4f11d170d77)
(br 173
(k 8 13 0x4e85c6b064cd1c6daa85d4f81126531ddad344229aede83203feeed69a5d33d047d437498b868896307137354e8425d0d777901aee2b4480d7744908455540a25743b8e71f14555056730206c4a08e8ee9d19b3a278ca999e07fe8c1b3a33c35ddac0d036764c1057c290d7705f3f535e28825610594a620a857d273446d0d58a33f507f6be25081a5f2fa0a71abb3fb5f549191d0f)
(k 8 11 0x8d0923a330f0c69ea1f2b01e3acd0c98d14cf3076a49eee0c8cc16cf4cdac00d8841450362420d492404a4892281f64101191d03401075261a03484b61f25214d344193494cc35a6886c44e9ad34425b293d7716c89228eb8bf8715302e2d9ca2a2410735f49619010b16c63226743dac22a25c48d0835202208fa1b76520026a39a901b1202ec47e602fb4203c3dc722242c1e2e323a05d9e1c85d3de5c5b5a9ae3c16c5d2cf401270fb623581b6a5228c5c64104d404395fa91d77ab)))
(br 211
(br 177
(k 6 10 0x4a5d1e43b020e83a1f7610474a6378d03c1d074f2fff0202cf5b619c5c9c3a4a0eae8486b208d57c79372853e812ea9bb847104859d790b1046a633789)
(br 157
(k 7 11 0x2c40ed886b04876c5f553420d61a533d1ac4953ab4d082a611cbddaca92d400a6a496a1f2fa3773d2a44dae28e8a62e8689ef2a328070424a4548029222402927f646801a3352279c5c29dd1d01e924f07ec7a5ee068077401068b848c83a270d495290d1f46a04874a404c50c99ec17d5371)
(k 7 11 0x48757c2847fc7d40f5d2345235250d03dcf6a609edea3ea619ffe7c3525010b70a53225ac71097342434d1d1b7a334245ccd29912d61f3a2db740917192a46b8f052c63b4a52c717d0dea4f45b277727c4a0fc734898f6d87b81a92938b80b812982581414f01ab)))
(br 157
(k 8 13 0x73a38c49d17c93b464ec68ddbd3305eedd9f0ffa04054c198783406c4a3b5827b87bff974c50e42ede620c3ec825d8147095b10d00ce81e33298045d07d868c848530f2d8a309013752604a4e8c934f24dac1735b75276a1aee07e1a8d0f035ce15504ba358797c80f812ecfa85de78d450e2ca07b8fc36244ab2b9c671083cba1a1273aa41a8788de61ad6739cedd0db5770d48267a54335250833864f749011d)
(br 145
(k 8 14 0x532db181235772f41e019d07c89352279c740f2d8040f71c8ecfa8391ff1727a049cc09740ea2832121fb99c04940103a1a013d890033a3e8e474c73ea002133a23ad489491d2258dfe4fec771041277b1812357702674e7358d47412bd8030200c4a39e90e00c487b97b853bd0787d53048081e01238736a06806a4777444de8741d048343e4c3bbe8ee09b9074091ff1f51f67d02004d4094e9b9281d0b008751d0d8917)
(br 173
(k 8 12 0x6707bce81a3a208121a228dca60cf96972f92543dc367441036ec5607974828a06c485de7174342477341d01a03474a6de6921e27ae8468353c53490f11abb491d410531f54701ee12530f13c2e0ff87b86d18c806a7c08a61e4b84f462083ea0f7a34f71e4970d2f9450362467868e28e66224344d28c3e742f9335bdc9ee831ac604a3403ff466e0ffaf9a8a3379d791bbce3a05c1ee1e2124d3c5d10da89a216b02f023359ed64a5d01eed6931ffa30d77)
(k 6 10 0xf498fb319dc3b5443fb67852588525e5897b79a449139644ed8254487c91aa34fb1f192041e2091c6e1e87b461b1206c6b18792d8757c35370bddbaa6176d65ee1713c3db5dd0d7759)))))))
(br 126
(br 201
(br 82
(br 178
(k 7 13 0x750ea1a0a4584c1ab68485fa6b17f29f31ff3522f74ed0fa94423ee1b86007744591767da2c8fa9434643ab680575e70b2f60fb83ee0fb97e8ff92812ea1b6a01f830d02dda846215415341f1e9ce2cc08b21aab1665806c5816cfb41ff38347c3c8d2c90ca89765942eb56658950f3f07dc833f775050b)
(br 182
(k 7 10 0xe74a93a6081d89ce037b3353a6081b393a0300a6eb97b274065982b38ff8e7770c81ff354a82bc8320c9e9cf9a5c86f83271a1ac063a80e8ee47519c95b46719dd4f7ce8e07d3dc27d87d77c0b97cd29c55078962d625c93f5ec0c22fb6cc76afa90a94160a1086f925e93383e2bdecfb4af7217b3d0d)
(k 8 12 0x5ef8eada05f3a384763164143418964312cd1b6c98169d0852fd050160a3b8b20b05bf9df07dc712cdaa54590b1fb1c4050be722c0fddfccf59a1fb82858c86bc83fe3b817a47707ef0a59050d16463d30580b6a0618ce9b85a898ff84aa7c82bc9ce93126da6183e63d3054f9470ea8f4f70b22cbf9bb8a56f39d37d1cf43f0c746b39a1fd7d47e05ac818b30187fe5401aed3e43ee3f9d18ea528857d47ff0c6fd18f7c7555c1007462ae09be553f71be8e6f31ff0b050d6b)))
(br 173
(k 7 10 0x2fe8ca7b81d06aabb802c09172e840131f60b960eb3424afa82a7b8a17d0ea5e7daee420fc741f979bb9426f71907e5e60a3e3340a04a743afece1db76cd670ff01af220d54743dc33a280b8661b44055f5ed21db1e4cf23b588e82368de7419cfc0f87790d63)
(br 145
(k 7 10 0xca1407be682b3d470b0473d0bb51064c36878846261b43dc34bd057022513476b08e02aa868036700ace7a01a4c0a1ee1e12368bcc164f502c6f7688f80f70d04b740ff6f1dbbb07f6dd105b47c01db1042c943f50f41fe67db03fc55249ee587e6cb0fce3482591fa11d)
(br 96
(k 8 12 0x2c8dc068187f0d351d01d3501ef06061e121e41609a70dc1ee98080616b204bf80d371a8350f116434740309051653a068e8129d371a61202858160d1b80564d431e683a162c8ca0dfd9fd8010f7004167a04d380d6b1861a3afe358240ffa6813460b350501a01350db015941004ddfe41d08e1db5350db59010ea08414eafb8166a0937bfb2f703fc97059fa81ee4fd6323ccfa3e5e87484b30069c0d4bdd7d4092fd3a82812ffdada1b82402c64ef4e59790163206ac8da0d7f1ddd)
(br 110
(k 7 14 0xb20588e1af207f88cdc4709014757f0041ab23a02de47939d1dac5916414767d404bf83a07e9d424141da7a16321b8321609a701a3a097f0160f710be83c358243f4f4677505bfb0d3056b014767d4fec41048050d0351dac59035fc10be9da213d051d2f70ee03370ef4e597911c24593f8eee80f0d404dc5ea3b581e120fe86a238f1d6d)
(k 7 12 0xc62f73686ac87d0f91954ea0a07e80fd71cd2cc16076cc3d0bdd190ee3fb6ebc89d0f09a702428a2c07b97e87cdd88475fc3f3a8b31d058bb1d05bfc9fd8853704874bdc1d6d050661f81e752f70d7f0345ca3cf47907b87996aabea3f19dd415afb453858790d065056411c7c8c477500d541900d2a0a1e1203cea0a1421e273849161aaa76878dd0f8d3abf9b621591d65))))))
(br 211
(br 145
(k 7 10 0x1a8586ab22168d522ca487b81a1b51d1a0ba1c3614b2164f40d170bb508e02aa8686d73c2a343527e8f6753d0d17215521ea48060a1e12428d40b0243c7fc0f70d44c3c4e726904090b0122eda8e268871701ee230bbf10fd0140b4f550ba86a0f7410d6b)
(br 180
(k 8 14 0x75b4160d1946197b89a179b89789623d1d5c45c35fc3f33c470b355932c170f91652c659aa15dace0124a1a8bafa8ebda422174c26bc812d3470687e9647c118214f17d179856093503ee15ec0181ee3d0d8505e2bea048341ee679fd35251524a8353c447c1b903ff2a2fa8681a126a24c28b8470bfb0a1a1fa214349aebdb0610e21bd2f5ce60b68ba399e951d0a3859533d466a4d7902e05bea7880b7535016bfe1d5bdd3c475a9850ddf10a33d4f684d4f9518260f951e4248554a54a90b0d173f05)
(br 159
(k 5 8 0x1d38468cbf8142412aa38d197f028e8002f23a82038d59)
(br 110
(k 7 10 0x59fc0ba70d50a2683c47403074d42414410de34255cc28120b368dc026ab203b0a927f002834e21437009aef86abab2bf21650459029b8fe5921414247f2c89585051d0fb2144146b88851a8490a589a8ebf81d4f12d4b52fd1dc17966f8167704c1ba9a82fd3519f2c173c8dc3f4497585050054a866140fd0b79a70d)
(br 194
(k 8 12 0x1e402f480b42fa1623afea72d43b9c70d6abea0e9dc1796750535092e232c75fc3ab2cd4140c93bbaf34f0a42824d4c2b8835428ebf807b8e8253c4f22f889e21fd4859c44f17735012fe3fdabe43d1fa4aff8929e207e9d47f530a0a00d5485251b80c9fdb76143f12a43f40a16f34fda01fa930a2143f5c42c4327a123a8fc75fc05bcd3805fb73d2129e2049f851e1d0824e2134213f31ff771d47e166a1763a097f12aff617ddcfdb5f2a720c4292bfe339fd1f21b8260cf23ab7ba788ea3fa9850517)
(k 5 5 0x2d423fa9cd4050de9e1400506140b1b8674fd013559))))))
(br 145
(k 8 14 0x1327d4b1659c1342f2e4431a345c03a650824d60b2346ab22672ccd5487e89a675937d80a0be98503f4b203f5ac05c3ee4270465d0be80bcb2c9a8a11d8d2f91f40935e0a3413009ae9c184a0f02c6f13f302f4c6585b6cc69b063e82e4a345420b0f70f0f932db6028358d9d243591a3aca04c1ed607848b23a0a0488ed665a34823ada21424591d165ac343d89474047c1fd07e8177202ee48d2c80b59859f9bb0e285688f98c590b4f502c26012551)
(br 180
(k 6 11 0x1a03c48ec7a6e21c594661f8510fd1f8b86bf81725162a926a49825f2bea05f22e1a1fa0d412131ff04c3c41347d30260fed125d22e7e0a05c34058345cfccf3559)
(k 8 13 0x14e053785048fe051d10e663f8034e0f8fc1614412c83fca481fa3e7e2008fd83de14940ca9c0c84bf986a92a5240fd1f03ed76a93f0585234851d2e425645c345290a160f8358dc406848fee3a3206a020d1d03425fc0906a5f207d8f8e806c29b81a1206a5f3064901f65fa3e3b960487e813a60a048323a1bc68375f92e44a1b0a004dcbf26ab2f603424051d17dc0bcc886a564388644706dc84e080a5e61b8e2191d8d65)))))
(br 116
(br 201
(br 91
(k 7 10 0x93134f2a85a1e079020f5ecff9fb85b0eb7e8424fbd04a274f13e9116271e0629fa6f12d0df68eb50987f94414c643fe2c1fd5e801a7a89cf80a030fd217b0c437887b181e7e03f5bf44fdbd0ff00b0e5b0e83d7a4a138df25a37c9281fef6ed1367)
(br 98
(k 6 11 0x1064b956167ea156251f53dc199c834585e58ceab3d91fabd2516b18ce558953f6c45ec88c3f2ded)
(br 105
(k 5 7 0x658cf7658fd59c09c4d3c4b06c613e0c5ea78df318167db)
(k 8 12 0x1d553d8ed832889faed1edf4843a494ab0607fa88bd7d099097bbb806e3ea1fef607d43fe05d40fc346603636da79da3b5dc31db03ee351f52db187f8ab16b7e8c6217b7689aa8093880f2cb3ed108b628c35dc5b036325670940696c7d53c015e59c028c5e4b69f0e07f9f4672503405794f8100487f93c7d4344f5b0d41887f8425a9fa24928eaaa280fa8fe05d41f507ea79da08b1d1f7074d47d43fd54835087b55c19da96162a956790fd217d23))))
(br 114
(k 6 11 0x15502084d63c8105a7b358f10649670b47d54169a879da3f408ce3ea4a7e2035530ebdaa86e0fc59c27eb38f8e9285a1e3e207e3c2d0f07d5da4a3f61aa4c3f5b08f7671594e591f27534f)
(k 7 14 0x13225278106a6e537b07e3dc2848b2154fc51e4f5313c2a84e0a7e87ecbe21424947d43419cfc4940d47d5941087d3f43ea5a19c7f4bf61f507cce5fb0fa8f892aa8596507ec9d56258106a3ea0340aaa6d257b1d2ac4a128fa84b0e07dcb44aaa73895ed6c00a5f2fa125651605996508dec4f4c906fb5631bb41fb1f2d0246e1d250f)))
(br 177
(br 96
(k 7 12 0x56d901e1ee3903e53ccb0f9bec6ce5099e2786e8802175e69e2158247f6dd3685fb4f9103e47237ec78d90cad827045c026168477d136db2175e6024341cafdad9828f010edfed183ea43a0404d913033421be882c5fa416c88295b0e8de7dc2d8589c6e14809fb8b6008c81e0109004af0ca70b60a37009a6cf4f1df1586e010967b3)
(k 7 10 0x409181ee1e18c14023716c2c048fa9becb9490d170c60a0486812160c6120a346ec2c6ca4868b87287df6b00fa8bc89190e9e3905ef1fa1d0f2d2441fd51244cf420b84c729ea04c39af304fa6ec3b8e13c2f22678727))
(br 169
(br 180
(k 7 11 0x1c875bf42dc38e41d815fb19e6786a784702871b4e47d447c0867254f1301a4a4099d24a1146b617d204ab60d016b60d4f1df19c3edce2d91c26cc5c0b9280bed0ba49da43874940917b30f)
(k 7 11 0x2303dc3c2ec2d670a01a6f0a3b6cd423a090e4cb1faa79ce1d0f0b291701e3a5a01aa6069bc28b61605d3c72122044c723a4e0df17373a46faec3dca56c2c06b7cde14010161a0341f702030a0042d6652264010b17e9090e5021c99c7d62d79a7880fb8509cbee3387dd0d181f63507ee1a0fb8522c1f26729b301262e1942320b17e91d25))
(k 8 12 0x1207858345c4f2701d0f0f7278290b172500f290ce085119bb0a47a4a2ee140bc294916322f30322e2d12d98f8260fdb13456b101b0a322982d8368c5daca58c6b008b41d009283f5c519cf49e85fc0a56c0d09170e4870f21f7c60b68342d836cc2c5dac5b1b4876fb0021f54f09d9a98b6130b60db3176b2709f0a6982cdcb62788025fba300b6d1b81f6022fd21219db4170b02f820b0d6b25a7))))))))))))
(br 115
(br 145
(br 116
(k 8 14 0x26c4a993ac2f14d195fc0526514c524178a681b3542bacc46522bf9581e00a121ba3846090d0eba8be1e2f8fd431053290cd8bd8f07d57a9e0f25cca0c4d4520b3656419246332ce2a8ed4f5d8c44a1e0dd54be3393cda88b61b4866c04b28780b6f0741f420159ca45b17c3e3d4fe432816a405312a46fcd14bfc9363287c7af69124286e37d62d9186e0d87594be1ebf2264343a0f810dab61f50866c5f0f037d)
(br 126
(k 7 11 0x1328a564018504dac758ce6b42009285f6623a005040500a689a0f01e0a01bd18c7ca8bd2648a92da0eb28c8654d0566b4f3ab6da815c10ac55009e875352f14d124860050f340787c90f4df4230553c14a491e27a4cfcdd8133d25510b)
(br 131
(k 7 11 0x323c0413da80fcd26af82fbd8191e26af8083d7e4bc40f03c0c5f0917c065c02f11dc3018f5a8ce10a88149fa90beafd88b60f450961fe13ee14f449154ac1aa14f4bc5344f125db762510a88120139ad3552b078018d543620194afc9d2a1588a74c6f12ca54285cd017d0b)
(br 166
(k 7 14 0x22994a305008620503d94020178878fb3a0c425a3128e1c78a24508a034107a98034165190420f7d0051f210056f127d8052fb14e859c7c3cb42d83c943503cbec85457c6f12924079fb83f76f8100525f4018041e4a21510b)
(k 7 11 0x42925e8344da4af54c649b03e5ec7d11b7a29d0884b43d7c0925e29a00be8582942bf8b40f00cfddf57c9400494421603c8442cd92afa88ca1fc446a0a8e5d62a600d05946410be90a1919d7e4679719c677d657f0422b1ebf89e079fbbe9282f1bb03a1941019287697d82606ca42a2be6b92c852503e49603cfdc95f4192e4573e3727406190f510b6f)))))
(br 153
(br 116
(k 6 10 0x1e1a94cac094683c0a9a93ccd0c80c24340b02adaa8a228818a22b32118211f11be9449b2b270629e27a88278691ef4b67903fc874f0f7d45)
(br 166
(k 6 11 0xac20c867a665e231638ca275107d3a6301e211b0108a01099096c82932a1789f58e5116d2413ec5e27a66c734c660a504b61afb7a324197aa1336398e7951a5)
(br 176
(k 7 11 0x114c21a130d50a020d4ae029a02ad8ca050cc7b9f513442ffa50978808ea028ff8273a10cbc4070e3c07896ef4250510d4c1e93c1ef7a299a2b6099153524346451a52740a1915c33be10cac149290cf4cc33005371c752f61c0f9d0520a5703febf36602fa04e745701510b)
(k 8 11 0x9a494781608afa4ea885bc93a6e128dc0586994240c3e9442c31002fa1d4346341510b790577d28859b832a51440ca8ba858494c4803590dc030a3282f1850101202932a1ff54c6463025120157012fa2da88c800bece8bb4d19b186614cfe41a02ae191f71769a1566c14b745e37602922d8063c0c1a94cf49d2f1006524e9d475014d08a019d01e9be83d2509f3af22151b30b43))))
(br 157
(br 105
(k 7 12 0x1383aca21c9c8a10e82a6078487594a57425359946b00494ca0618894d604b294c4805198b6d611434a605312ff144b4050097c940026b669a33c47e7665210e52bafa618a4c44da5651b17618a686232a617ca418a98c90a316bd7ccb8ba5f4509c2d8c92998be0eae8823594d369403e347427a0a98cb2b78ca2d9b46421078da31878cc78cb4a369149b275dad)
(br 97
(k 8 13 0xa6de2f8d821daa94346f5f3f32243e3787c3e4a23207684a5770de030a2970c5f6f00c2501853f35f906c891690e3f401318876aa52fbb80d9ad345f61390e859ca510d8ddcbc416c9a9202368daa63218c0d136a28d28011b5f7f5b10b6de3684c6c0d90404a93195a433f314e18c61f3a8cc785b6fb5226942502ff01251b5f330364a2da18876a0946d7d140cfda3ebd8b47c26af8b6324a36338844a00bdc48022152a031ea5ad05)
(br 81
(k 7 11 0x16202108f82fb14b68052e1edb4212fa9406c4212e8ba21bb08600a6bd8baea5e909484632ca2683e42eba8da77aebdb383e0121057d0030a00948533446208dee157e6ecbc45f17c665c1fa6813231ec7e75b9530257c5b2953406c45d364528d80a6821756c804a441196551)
(k 7 10 0xca010caa38628d28511b5f0f60f1950c0f457d0459f9bb0cc8a65c75103c0fbd83df41309ccb1e2dda836bea21f2321bc47d5a6b9f8755d224439d575bc4a4891d574bec0f174bdc2ecff81efea1fa3384214878daf85d670fe5bc4bfaea3e268be5d673f7d05))))
(br 169
(br 117
(k 6 10 0x2f9ae950ca946f10fa1e9f6152de27d0f675f1f0b62a4fabe420cebefa1e3e0a56c42922a0c84a07f2de24d5f0fd72d437d87afb39f81b06d7d4bdc2a3fad)
(k 8 13 0xd7c73384e251f49f610988ca3bd0e639b2767295d0947db319c31a7d9f4ce6253121347c6b1f55c8f03574c4bfcc727d9f4624a360cd6cd619b289c69e39f4664a2381e1a635a3e8fa0063cbe5d67a92c49f6174d50acf9a57887c5d52c1998ba622a16c64165f10e920eb47060b811516c3117e97b8b601cb21c0b0115ad2640cf36ea5208dd4becc4148465f6eaca153ac957417d8cc014d2f1334664d670a4cb0aa49880b017d894b))
(br 173
(br 113
(k 6 9 0x568beeec29634a8a60fb0a6de1b4d14c8a17d9bd95044cc4b68c8424497d9375a0ce759a368cb7da80fa86874239b55133362657fef4dc1583fc4632ca0ae3caa7508421759b6d5d)
(k 8 13 0x630b17731e2e1c78b36a147148f5e87c80da69054cda04b2a48c8831520c8ade07a18ca0a6de1b4d132455332a08dead0db68ca480f40dd82ac603feef8a055d42963cd5de18524094dbc8607a88cc78274d1080d9bad2759a228cd5c53196fb519c33a5c67b113f4464f339b2713c976710b6906519908632ca07d43fc4a13f43fe041e02b7a8e086291f55ea7e97cc34f20f4f455d2b))
(k 8 11 0x5db285515c7093320b06c8900456cc0b6f17c2b0b432f1cd04e97c8af7c2c6fd98659401095740189065bc63432f14d0aa4a12aec0092afc9788f2259909a3e25d6513c4bf22fcb34dc860a744569a16a20577c892e97d87597892b78eb5c92a88a68d21c3dbdb94333144008fac680215219a82f878a90d4c7e5a9fa821e1c78876a03c5486bf624784387129a886a6665a88632019a8431953652d))))))
(br 97
(br 169
(br 111
(br 73
(k 7 13 0xcb6704bcb8107ca4445258f88582bd4b380791af512c1f65b38f8ad8cb272bc65c2603ecaecf3306168ce3f17f10b70407bb32c724ada1fc5b069103ebeb94ce485a9615d33ca1f23255c3f9096e72c64c79b2c73324ba3cc7d9c7f40f93383f93900c12befe60b8cb0b1516d188a9241a445ccfe8aede3920f932d9ecc3c06fd138f48d4b38160e7d0536a0481e13035f7f21)
(br 45
(k 8 14 0x259144b02eaece1f643872073a87c74265d43e5f62b8a8c60ef22483ec81a3012649a1cbf99d65fe7599333d213a5cc999a3171fd0df2994f325237217fa3c4a038ac329e2647a7c008f88df2df63faf622bacb99139122675731bac4b99175b0af6a25af896098742ece727590a07633a45feaea1916d19d923397d92fe67598e8c2b98d9d243c18c1c3e59202aef523be68c6774d4b0b)
(br 31
(k 7 12 0xa5f41b4640c0fd63957c50e010385867ed578884b9870081d5c190bccb9577d1f067b3ed0befaa7210afda2187122ae2101026ce210cf668a3efe108c9cb05bac437ee172136757247ac33dc84fb4135c90c381f207c9922ddab3ab8ee749255c6719d2ecfb5d65382696422e7589765a5858138f2f9080842c907c82f13fa92edfafaa7671fa9)
(br 157
(k 6 10 0x25173aa1c01a10030632d2487b30f0656d5c4899c8ab622878f8855397d83e2b8081908018307c3c1343803b52f8b8be02427e2438034243803963aa1c035e2ae228f96a5f211fd)
(br 213
(br 38
(k 6 10 0x632b8186d344f53182e074b2f10844d07cd38ed770572d2f1ceb1085b0703cb606c62d5dc7500e5a5817c40e55ac1257a7670372245259680fb030480f574f5e5)
(k 7 14 0x5cc384f96b00cdc891b40c242105868b8cb071b47c1dd2c946d7b171d12c07c733b944c10c7842be07c99696160237f9ca2e7b114b43c5739c17350d358ce52e510a575b03c2ed75a2b80f99b078f81ec62dc38392517008ae170f90a6b034b6af0e0119d8f3ec0266c7fc020486872095bef0302bcb2bdd81eea8719c7c991702c04543255e7fcfa16d9d8ccb4b071fd))
(k 5 8 0x3e63034d72833948f29ac60e01d2c3201d358cfc416a5a9c02ca467c307631fd))))))
(br 141
(k 5 8 0x90fbea65ec428190a66265c84c8c333b8138b23a5)
(br 126
(br 113
(k 7 11 0xca94527681bbd19116523e8a41c2c3504da8d74a0d96b66072d54a525fa5ee2af7c55d4d98bec4d0062c015597e948b9a92a5f405afa9483e58d604b739621290cfad644cc7a454a1dd1652070b15)
(k 7 13 0x2e42a198a7b62c3fa28356ff06a294fd18d32a55fd2bc43f722e05a3c031ada928155fd198a52fd29454a7b62c4c0cde8262b58e66d40a7b44e3dec794391445ab90a7d0b528a9223389a1c8b5602d14949118c8b0bcb20cbd8b1f22e65ecac7b3f82e15a701c858b912a45254e981c2c253dda829ed34c5f6070bdc92df2917a521))
(br 156
(br 166
(k 6 8 0xb87b11f7868b9873d8eeef3901c254b16aaad88a1e3d8b4254b12aaea50a423e90b2b01)
(br 221
(k 5 8 0x2948412909ee2c5b37dac4dc1938531acd872b61a80bd8875b252b)
(k 8 13 0xf53092023630c5730dc4be47c7b1683ad8962d08e0dbd248c81e226868589211c0d282b35b50009a878ba46c0b4643c0247531eca957016075f72bf490e0396832ae8e138e25bce5a85f233deb65fa5ee15d9c9604767522f925a688afe01ae26b1f8b12c5500bd8385b2707fc1e012dbd97e8837d2d59c963180534457f0f70235c1c58967b075f5cb114a5210fa62949088c017b8b0044ab5a38df6b129ed6c0972c421f528f75fe9a12847061f20f0d2b0fd)))
(br 166
(k 8 11 0x8b1322f2c0fd70961f60057e2e6409c595e2561dca52c2c1180e29138ba5096b62100459f7806f4642b0a52c29215f045179ebd19de035b390a94b7721cac14bea2859280301c0484d308735140b2b85767a92cc179a0855c290b5283959daa508a229543ecf5cb524072dee668a2134c1fd3314a1be9a7d9c41f20e566ba94290657e4a3330a6390f5ff4fb072b6e20bdef395b0fe9ae1bc44e448a1e7e65a0277a32065eced4289af8ed13a58b1f)
(br 176
(k 8 11 0x43ad8875b0845f87572ff02717da1088b8f9478898b88b5607c90e9a210fabf16f6418b66d35d227e6de204d7b0609ad9b40e44d64ea5f0f4fb0359122d49231e29a066454a09afc59682609dc84b030b437ac0687fc1ff014b05eecb1ff13351ae5a4504ceb4b8f1d69645bd1904c17c4d405d614bba59d659b4cd4870d404a5142c4b17989652b92f42efabe03c44c36ba97c7475f785913035b3925)
(k 6 10 0x12ee5d60612e8c0e81bad3e45f52f89d63fe1e26a1692ce70c0194ba42b04b010f1518e84b013712c24d42c0cd6d1c15adf49de1213e4744b09035f)))))))
(br 179
(br 141
(k 7 10 0x99ef340c7b1ef34cc548a42466ae0548c619a8139f50b9481a55ad031ec9625928131b2e4561ccc264952c557b09070878617986b866610dae7d3f303615871ac263fe17983a58274b9a1843feea52946960ed917e1c02e3ee1a0f10712e1cd7d9132977)
(br 145
(br 181
(k 7 10 0x860fec4226a2219f9e28422b08c5e6ebe90acd475bd9130e289194eb8eb43118eb308e50e1c3acbdc4e8625217d00fb25619a8091dcbcfa4721624a0220c48b12509357fd0bcc2535002bd0053d604012544b7be99623204b9250907d4328cb8860be4bdcffa4b96024b87d0109e5c48120497e812ea1577294b)
(br 197
(k 6 8 0x2960e8fdd1400a588c21455105e76622ef88a2c89a8c48032277e1c530373a1c81d3a15147fd004074e1148f177c7294b43)
(br 205
(k 7 10 0x928a431d689197d64ade306e4a665f5a1a5912108cb814b6f0048097b92e99897b3ac970a4de85cb01871977665f5a5a1be823290f6b211914a58c232292e4f503fb44e144f50bcdd65e227abfe9764f5294b51)
(k 7 10 0x84926f0032f744bd81fd9097bc386aa125ca52d0c61acd6400a38bcd7612e3c4281bdd9b886b6210847ae3bd38461322c281bc70c3da4a0da7aa594a8831948a90c2b1080197a8e5ee897b03fb2f7990945ef96588ae77298387437d0a404cfed3d44211ebafa80981ac8822284c0ca58c1ba751d3))))
(br 153
(k 7 9 0x6545a614cd6ae9a0decc513b8795163291f4550fc4d455e240fc5c34517b0fc8a4a2a5ac1a03404a5dc14a881a1480a6ab8d801ad89a370e009f826cbbe84aa28a1e51422a8d48452921c0ccc5986a740180a983ee2381ada6b18013f00ca61f94be87e1fa8d48062980a681b87335743)
(br 125
(br 181
(k 7 10 0x12029f0520292f62708c5cbac4c5c5c89939ed44d312edf24ba48837a568ffa6a29cb7b893a400f4d685613086be4a510b7f87f489cb20492897d29150fec7b0992c3fc5cbac4cf72e5cbae642925812eba93a44f5297d2125)
(k 8 11 0x1d60ba28c8451951004530fa0252ae6310b7600e158d6404eed44cc11ac9f40f8501b6607f83d24a2a63b44c8725c043fc23229da02fee1f5da921e52322a288018a8a224d986b8b1840939184e99144a114a480bd8cd6824beb888520b4c179b5d981b5a19ab50a2ae2596304c230986829131712c2cd98a44c942308d55324503f9ed2942898a86313092c732288a49749017b1989))
(br 181
(br 131
(k 7 10 0xcf327e84a030aa52ee25df45b39333ff0fa2f94818e97fd3a6a4976594bb8cee40fe9f664659aae4cb7d55892a474bfeaa4665e63a5ff5527e0685e7d23302a2f7971fd4034adde5b7be844a7bfe89e663a5dea4d40ff0279f8c0955f72c9b07fe9f7724497a6f92f77d972901)
(k 7 11 0x3eafa9d4993f2245fa751f9487d56c094432dbec04fc0fe9fc4bd85211cdcef1e6149d27d14c48ee7e7e2255bdd233004a23f449487c83bd492a9e035a2a03ecd40fbc3012de024fd5bd20243ecd5ff406849dea436954026a65953bfd207db7be856e68695a2a0fccbcc3eccc8f03fc7fe66749ec24cb891ae0ff632ec3717997b9fe44f09bfee58084227e93c267f62a86a0213cb772925))
(k 5 7 0x1f81a68660cd443fc0d4d1450c645da1934433363))))))
(br 119
(br 145
(k 6 11 0x276f6374c4ada720b94272852a47ca2be042a3a635dc439292d17f34545106bb91a8a30a9b221fc4ed62407959856a0fe85c1ebe078feb6408945f1b4d3943)
(br 157
(k 8 13 0x7c420947c5f1cb18840c211f8212ff00466528688b295f1730439bd2d1f01f6d391b516215f251b021b5052434a2e086d4962400b181ecf570251f5b3916c5501a5ad03329ab8f80b47d5c664406cfecfc1b1f05c4f02253927ca64f8956ed44f50b51f2be25f30525a3e0a6017f3bd16f04892157a515c148f84d17816b1383a358fe8848741255f6f0520da9b0ad54a2f50e1e10e667f60dbfead88d33173943)
(k 8 10 0x860b67286c621886ef6216d0c2a21bbf485f6301e2a320200c7c4a29472825b1517b4b5a2a83c3f33943570541b0aab8b5ad0ab4a2a096d54a2a94a562aaee2169444a17a1a4b120d8d4fa15d321b0a01e46921f28a98a8cc589a890664da5432159a083a6953952998a80f998a82a890854695dc1f0e50c07cb7b8360d94d0d377c152f10723e186f47286fa0250cf2255119a7)))
(br 189
(br 118
(k 7 13 0x184b41c95bfa2c5702a27066b827da5efca2d5ca061c97c168c8bec9575f32f4bfd21c97d7a5fe360a522b58bad106912d026bf16c9151f02a2601d2ced8b915ac489d6f104de458a8968b1b5f1da279208e41615b0b41b33a5899c928612d25ad5921382ff1b613943)
(br 114
(k 8 11 0x20d2bf883a72654b162a2942dbd508d85a18ca1196f113f4bded8d8b151f2d46f31af9174a2941d4e528562eec2d8b89c5297f8d8a5a7458ae3a893a358385483571dc5e8aec9320efe24c9174a4183c8376c583ee035b57bb14e879463104656a0ad2803a580f162e458a803a5a2c5c8b15cf9bd02b4e069acf6150a42a6bed8bbb50c484b1b05b061471a3f162a0a9d60e2583716331e458599d6fb5117dabe4c82e77ecf6e4833b798dd6a241b5cb4d7365bcc6eb4b3925)
(br 113
(k 8 13 0x295320fca3d85604632941e240fea34025b773183fa5b07430a507510017d5c8aa720e878e055441c83a18aa8120d022e5b0654a5f013f1144a5814f503fa8610c5455ad8301e24068b9ec86458ac0debf88993bf28156375a95444c8b8de997b18c45a9d28ac08a56d1ec2a031217cc3da01d3dcbe6630ff004c3063bcca1dd86f8144b941fc9d42eee87423addc990d5558c01db41761c3390e437ac8869907bd190deb36a4c9df24009bc4f72f9a1838dfb2635f25)
(k 8 12 0x4317a86fe2f404da7f8932764768c23f1ec902f3071f5f0335ae50191f57318a835238fa65d60f7b160c2271f8b02b1722396484580c0a26948c75c183fa0f431af1e37c18393f101c337a4b8737bae3daf62c7c2f872aa4f8bdd84fc46303602fe034b6be0f7a8617c3d45fc4530d8a639150bef64fb09061f3943a1004c2758da331e3adbd5b6a21af91a0268cda711b4e2558d172f4d76d35c9c17615b39252d))))
(br 99
(br 141
(k 5 7 0x7ba117c02683774ea6ae2e4c53f5f03413353707)
(k 8 11 0x3f21e6843010860239c301f63eaf50c04640ac4842792a4050e94b91528602be0e002863210c674c0f90e59ea441842922a0a672ce7e00a1e6d383904c96be2a10ace7d7b0e61c3bd482fb3d0e6a5a1821258e70c2480ca8260cf868696be0f5601b6a52ab8035a5283ebe2ae23d8be4a2344c532b1f47b124bdc3da4bfea9808a8531d6a149017bad2147b6d04c497b01891909c248687b49019516609f58695a3df5808c889212244e94870ac54b9255f078b))
(br 79
(br 144
(br 219
(k 7 9 0x7c432d10c1316a8d583f6f0291f1307cb47e36fe1dca48757e50244b010fe3f4259f85a7f6c6324967f9604e042d2512c5aa3ae02e025a0bdc052d0c45c3851ab45898fc21a45c4a28b2d1f07)
(k 8 14 0x4581f8b870514f5159497f48bed144e44c5172802869607c6c1f150043dbe8e41d0cb42a55f940de089f6832550bf9f8e50b6acfe5219394e5ed11632064fa5f2a9073940e03bd8517f1b291fb31162b420a80fe9a9683b19560740c020e0ac4c510a59cfdfdbc01c2417b8380a58ee148096a1bf8851130af927e1c8fc0d83c380e1b131fd16f63e2587ed70fdbc86ce1f93636a2c5dec8b131f0fc3f870f030a25a0c9f8712d43775f9))
(br 137
(k 5 7 0x3b89fab9d70d50aae10ca59a3b44d5d4c2184ba30994bb8de430737)
(br 158
(k 5 6 0x946dad0322614c66b62c09dec96875609817273f7f)
(br 193
(k 7 12 0x8a601146b475a9805bcbd02b7a02861d7624e5eb68eb910835a2db7bac5b43bd01072d1f429a1a69469c912187e436f103f0143a105a024a0982da18096de82d6d043497b531bca2144fd0c0d8835a5b7a02fe22186f21809682180a49fd8bf82b16d7c81f2980454eb01c06b40189bd02bda169120bd6bdb6846898aa982a14f5a84290a83507637f101498b)
(k 7 11 0x3c180f1626ac43f9f8b50c79588076321badfc54407029eb077f18b011c4150739d624e22dc4ad37a68eb02b82876fb1070102f31f4d1c4555a146ae273c7f02d2f31f2be562c616f583e1c887fb110d4eab007626d0475a018da9bf84375d887e1692b68434b0c63e5a6e0f860dc542b8d8569c1b9b46c2b5656836ad530263ead6d7fcf39)))))
(br 69
(br 209
(k 7 11 0x21dabba686fb52fe682180ca864154050e94511bcfc01b79283fa83435f0704377710198348f58a34a0e5a0274a0fca04f4a46112d627a5130feade00a1968630d024ee4e31812debe219bc2d2183ecb742027e012debe09d440b938039dd3f41d049ffaa80a1d290bf90aa1318a3d600696bede07f45f834b43ab)
(br 219
(k 6 10 0x1fce21a4e0369e2fb7f10eac0410d8e9c43ab15ac6288f83f01437f10c43ab1697632c050d2c1f0c003129b562583c8851002a2434b07144874e085440090a1bfd28fe07c9)
(br 229
(br 154
(k 6 9 0xa561a1838378cb885f43247ac35146b6941cb4528a90e9c1fa18f6911bd7c8413007285dd550c8695fc10e85871e039be44435fab)
(k 8 12 0x2941ca5150b22a5283b39123f8f07dd6217b1423eeb108d94e00f4aeefeab0427ee118fe3c217b0d2707f220b6443fc8d08f83f4beb2d48489a56d087023fd681e2a12ed5923fd2b383f0b6847dd672d287f55898b5be3c0c898d8098fc6956c90308486ee55f5bda98432c86cdf5655b25dc10d2c5b4a0e6e0b47f039f81b7f0c82d131bdec1c7e340643cfc960dace0f8f07c6c4c5f30871e3f90f1bc6f7f038647dec0c2887f423e16d287e8621775f))
(br 144
(k 6 9 0x2a1f83aec0cb78e22a3f8dc68de0d47e866f0701c3236121ca6a2606d44865aee0fc5caa9b00e7f3f0f03e2e0f7b1651a0ab94d40fa8c28fe073f1303)
(k 7 13 0x700e6a85151cb4ace72842a51503f483f495ab25ec269fe2441e68a81e3c14695fd923653aac5f333a3dfc56da8ff4a2193ec3fa539fe0e3c349c55c485b5a56864adb507e9434528d8feab8956e7b68861ff10e047fad19a262a394437fa5670646c559fed592f62b5b4155592cf62d5517ed364e378547ee5138f5307e0e10c5ab2abb55284307c937)))))
(br 209
(br 49
(k 8 13 0x12a46443a51b5721290c0443095f0418cf590d4a0e5a2f8b676878986ba0c3ec1e6e10e0c21c187d96c1ebe0e006b626afca0fc073194819dc5b0dc684608d7cd3a6343aa8633f13530fc211fb38425a9f8494aee1f919385296d6a25b41b18c23b58741c0c358dbb85a3a81e21173f095f03d8b4bf51a3f499505a8641893227e321bc42a207884fd7c23098a24321a5017f)
(br 134
(k 5 9 0x2945f25070ebd7072441ceba941eb47e5a0b57c5f0744d580096d682921897f)
(br 144
(k 7 11 0x64e22a5290c1ce507f4b60e0f2860e04d46ac57e50f8d15455a6956422609958ab9b0845ee43f1683f6261e0639425074b10cb4728b8ae433f93f0907fd2521838a5218396807052cede4a378854487560fc120e04c7412de15c846dfc04130c67efe295444d432d77)
(k 8 12 0xee507e0655c4a69921e3f90836150fdddd62c81ad8e5759def42d0f16cb2ab0467b0a2b65b5a437f15f95542d55857ede513530841e0380fca0852eaee4558788b54b1682a2544dec68ab038fe88434c90f5501c528396807252d546ac07c91337021528b8324a1f63c7da543070861e5b2c8d74935d071e7595e454a0e5a0390c139548d585a211f886168fe563c2d28483435ff0f63f438fd190fc5b2204c5c5a03ff67552143a57f01))))
(k 7 11 0x539fd221fc9c45bf80ca94e04c7c1094a890dfc1f1445a4e459b83f3211682a2d8b10d2c041e94d7052ee1bed0ae524faa1f354c1063c360e6f920f812573b8ef9bca1f9b946b04b78ae45e68025200a68dbf835ca44d447e6ba9724512683e433f32d07fe1218c947b2aa180a58b91ff6147b7d1f8b075f)))))))))
(br 127
(br 141
(br 114
(k 6 10 0x12e3596ec40d9c94970f14a76c5918ed970f9115c7694d543f17638188c6ff3d87e4a27db5c6f1c5ed0f99016ae205541e4f4fe9160b2ff150fc53e8f7b2b)
(k 8 11 0x548c7b511ecac3143cfc07ce88060fc57b03e47b0a97983c8e640348cbfdda26d44570595bd81543d5d742b9762a1e4601867a52ee9ca15de2ab98a3af732a612e1e2a01a640797250aa99255d1162e305722e4c878a919b81e0a81e4a5601f32ae255d087572ff2c453da2652e1e2a3ca04723ccd8032cca65c3c9415c94240b7701fdb374928181d01b7d8fac5b30f173f5f))
(br 145
(br 116
(br 196
(k 6 10 0xf03cdc39084a3362887af8b608e445b00b4f59f09519b270e4395b047223ea1c87ea4336da0e56c289199c7d4510d50acf361259ca21f320871c1e2671c912d1f24442996713)
(k 7 11 0x1c9fca0467ed0737a0e6f4dc0e9caf87d1cdeb689967138d132fa511da5a51d103607370ffc150dcb8723abe168cefa0ea8b2c68786e0d81e1606c3cde642badb68e75b27231da1a3506cbf41486e3c5f3684cfff3c36a646d5c738a56c9c0d4bccbec0b291d771b407bea640f8f53f91624ba926737b47d01e66046f0aabe25df5b4513e93d8a64573788d5707657109))
(br 166
(k 7 11 0x71c40409a08262d0f04c8594970e82d5305a060201c2d1d0f04cf682ca92320394c6e0c87e23ff5f92674c064428e0c1d1fd109420e8c80c3d94e428a598e071301fae2d80680d94ffc3c7cb57c133e8520e1c83a2481bd8069323510b)
(br 171
(k 7 10 0x48be867132b0179a2f856090b074b02b6d3289602321080e96be12c1c034392df42c940c918fe677b09f6567f3389865488c968f8b60f058160082c8c977602c8c0e80c2ded3d47b1692839272151)
(k 7 12 0x9ce4be0b016ce41e3e5abe1192c2d3d44c86a290b23c7039279509c2c8404b28642d2644c96be048061d04948ee09350b2512256338974781a04adecd72d0120101af806010b4b1b5320ca0e7f4933bd87b010e5b46b9caf968f807af969324623d2eca24cc821b9017b511b))))
(br 153
(br 116
(k 7 10 0x194e4273f04e446513908ae198135206151dc0f33e687767a92fb9904d223f19e0631cfc4498f0f15c29ab8264e2a4d84c0c7e662c0cdb494131500d952c0aa9817da9ab856642511d5db403049360f1b650cc1cad9182fb5b77277d)
(k 7 11 0x1620662e64994a802198f04e6dc7390300157329184c7f45bd80104c0c1339cf04c64942b808da3d95c04640b808663c36e39c9f8d82bb2804d60cac9df1c950c84627d37d013251be563f22a533036020195d9409e7c882b17e47c4c66098bd1f99530563dcca4857993f01198b15))
(br 125
(br 116
(k 7 10 0x264524b265c44b3b4a27fe6609e6cf69900771991ffaa8481649e6d446292e92aaf61a2de2b22f94c713749991f18a4e0fa9f413c8cdaa9183b665f47d1eddb32bfae232865c72feccac8d1059983f131907cfae38a0fc13531b9dabf2e3d858faca4281a018a9a2cab23b4ca065d8a8653507711dabe0a8583f115531999490f)
(br 156
(k 6 10 0x13ca84b0ca270f12d834ac2c1c25859984b0adedb402e5c8c997b0102c990f90cd320b2b2719)
(br 166
(k 8 12 0xef0780403eed645707650b2260104ccc55099641333cf9100c03b32741a053a2854903bb0950fbb1240c49017101e520e0a494a2661603ca4962b003130f15ac9321f0081f130f13366572b7104c564b335f03e260faf8bfea60d808a617fd4c1f5f14c065dfc4468f89c07c8f83d4c1f8faf87ea02bf204d7c0fda48ed1302e927ebe3d8fd4c3c532b0922624bd857493f019904c961592d7c250573e0f1fbd330462b0f9004573e299322b1f53e9ba173f0f0b19)
(k 8 11 0x132321490a560d67b490b5904a121d1423a537f101ea6bf207c8977b49990f6259f26849170f0b19030cd22650c80fd23125ec2cbe0c85e6995f04e49192584e5603c5cf627290b3f09332330ac2b1f0fe657c084a524094b0529231cb958592838be02c1c66fee4b04cd119858511f87849258192af9482881e20d25035f00c51cd0b5904c0f2d25d1ef6511fc4bf23dcc8f6167e02c6626016928f036d04c7e4b5f25191b))))
(br 157
(br 105
(k 7 10 0x4f5a2f838534d14c65bc56b181e4d6f01f36617c1d8c2f9493401298cb7bf8cb836bd8f8dab50fd7d4b061c97d4aa22f9ec3f569389484bcc1447c6c9109d8eb4288c97d4ade660869411a524dd11f528d8191f1083235a681a0f4b5a34654be104a46635a6d280f91d196f65)
(br 101
(k 7 11 0xf6052ba9ea5a04292460032938dc90d28530eaaaeb283a971ec7e32169ec331e095ee4423925ee94040845c29253f03a4aba078e20794a7a894b57c19b78de212fb0b13fb4f914a5ee5f074127e5e61c9754bde52817b91c9087c94837f7e28461f23231a944209554729b5d7127)
(k 7 11 0x9c846f066b48c0a4757c6291938077108cd70f49655d04abe273f05f7ae6b9f81336918043f50f492c436d8a49629724eb83e4a40d9bcfe26519a7d80f490da01499131493af621187c8c808c1f627bd75d712d)))
(br 117
(br 181
(k 7 11 0x9c63389b80637b8b28ca590dcca921b42b373f5199aeca73a61b4ca96139b4ac1c59524652bd30564e258a2338fb88ad9706945d198b256959384b6f057834acb2a19863c718c95b45f91fc4bf3ce37d88565133272cc138a875bd94646ba9459158f9fc81798fe8856aea50303c3eb32b8a34ae2179a5c5133635f)
(k 8 14 0xbc467ae198f8a4315dccbae328f85314c7d9744c607cbc45333a1035d06542013031f65b31b01965d7051196519832331f76e8833d7a10cd8c542fc808bf2cdb1245da129c9981f39656f18a00ed57e4323e2516c5fdf16657395287e65b2ccae1ebf8a25d25be1c81ebea5c55f92c450adcb9946454cd628322f30da06bf27ea6298a4aa1330322a24943ae0c8f81b298a2319896492912d8a196f0727e207d5453d4c52503975d71))
(k 8 13 0x319f9443706cb90ff1ca2069a163782b8e2e75d45940b0323619465bd343f0fc6cdf9a0fedbcc6d7512f10bec0b51244a2de662e89425331b819928cb6826ca80620cb8cb78153ac0812235d28d2b28a2df0cc5428d2803834bb7b29ae03aaa06de1580c66c64abe1f8a25254952199fd979934ee0d4665e61f617206092f326806ee524a1fb7ca2f603e4745410d180acbd1918cc0bcc7604247107d97d407426525e6825f03650b07)))))))
(br 124
(br 145
(br 131
(k 7 10 0x1c85bb5677b1d6ceba0c45c1fe2d9ca88124f1c80b0ff1cbd958a25e9585b67289ca280e81da97400be8ac00be8aa392b7f52f30fabe5d0fabefeb620e806b6010076a01af8bcc851c55387701ad8ef7a3b82517ba7ea7c0c5c87017d0b21)
(br 116
(k 8 11 0x3904a8f3ad544c098f83aaa7207fe06738e1dc746f1dc0652b6fa420941d1f56d547775899089d130b26e0947006b2b605201bb8faf8e9c968fa0b47d412968e89e235b5501f5f1d17d6ce45b0f8b6ee278be7213360e71c76a78e4063e1a92e52ee26a22d9ce2dc7a9fc826472d8770c3f96f16c5b16e3d4fe4976589a2127d9447f0c5b63229486ff0d4dc5f1acf8486d04cda39361a131cefa2788ca405e5964e56c391d032b)
(k 7 11 0x39186560f89703d7392d0cad6628c5358f0cace73863a5f42c8421118460945c863c4c82cd4852f7265642e53c4c5a832211c126a6b02e3c4b2721c87c5b7b03ea3999104b63e26bea207ee070b250d3391f2d01931530182103252b16c019510412ad8a68233223909ea2617b9648c5f3210b16c5b130041703215f516f)))
(br 105
(br 181
(br 91
(k 7 14 0xfd43fd74be5e69917a1fe6604f7688fb87352c3e70ba46289cbf8cb8bf320748f8630d1c3a0d5d0357cbcc470e82594c4739ae517f19707f49aad1866e01a69cb29a68b28998410a87eba67216ce44707ecd8154f054e44d74d74194694395f2f32d0f2dea7d0fe83fb3e2e8e4dc5f0f904f7d3391f4626317b1e3aebaa54d05)
(br 79
(k 6 10 0x947e318714709ebae81961c784722288fce43f5f00d7904f58f22c59c358d74c411c7a44be31bad762c5105bd73923d7a419c8c97c94eb00ceb71d70f20fd9b635d2d)
(k 8 12 0x14a5f511281d8f5d08410a8d280fd93c5d0902de66e7c793d8e63c12adaab1ef8d11c4bccbe2be632d994a3f50959466ae2c6454a019086ff3eaeaf98392f8e2babea177ad3227d9c486a6cc10928b60d1c4068eba109fab828439b07f87206852b679dfd6f505b0d53af336badfe0955a024be3f1ff5d9b1fd63c51740fab69c8eb39085754a1ca943c42110ca34b871f221944130be74a43395d3f926421d1bae3d4214ce1852a7b97c483575d054fbc7)))
(br 157
(k 7 10 0x314210131859e2dd81a5bef16d8c2cc7fcb32bf7e281a5b87026a65b63295d03fea22d87574510a38b76ef024040c19ad805141fc9df8a0151315de875d536f072a6090243c40266f150e8e659061fa3f0d024046f294325ee0fd4bcc5705d315cfc093890e0157cb5bad)
(br 169
(k 7 12 0x63cb0d3217d33a2f148b1f19c438e21f1cdf0b7a70633a2cff14131f32cef43e38090247fddf965da1d5c3163c521d3e65cd86243a7d9087dd326eba2c7ca574870072c8707376875d166420b07376ae7f8a0fe96c5e9cae82ebee98e257312125433163e2a0730e01c718c0396136aeaffef04639831f87ca7f145d1697a424d918155b391fad)
(k 8 12 0x1bc34dbd95c4288cc569c29d685465199c4238fbbbd4dbc0ff1c9750cc404ceb9b5d0308c330ffad2cc562c218fc0c2ec294c541fc8bb3a8715310642eccc562c2e819528b198ad38de9900d53bb2f30551ea5333311f5707c5d07e51c72a4663e2b4e02f31f5d295686a790e90e2ef0c7c3454c5dc8b024260de2d4e1a53ad879067061a6252ba0fb80c6286175c4cd0e544674e8b2544ab3d8a191f353c9165d0d31150099b8b0245508c7ecb9b0d31ad63))))
(br 117
(br 169
(k 7 11 0x95f03baf908b637084b6ee723e2a184bdc3915ad0ed1f9b0eb17ec2557143baa9d6263e420460f8e108ef67d7c501d775f0474d3f711d9d646ebb8a8f9cae801ece458c0700e7f6be26b885dced10abe39ae2eb38be5d6f13fa82e420ba6c748bc789e6442845f73f6576f1003572b4073f722d74d11e23f5311358d9ce47c0491e5d03250848a6739c53f)
(br 73
(k 7 11 0x1c86f31510450fe2c64011ff4bcc5197085943945711f570451f390e4fc56b896411574feca5458c10ae8710318dde52ad00562196f5104539b13f7f033cdae9f8389fa8bc562ba422f85b09aaa6d749ba5510a22b849ff88c3feb006dea631bd4fb2ece0fa99c65198ca9f22f33fb0b27147371f3907)
(k 7 10 0xd7c3392fcb8395afe09a22988f9c872913f045311f510a2fe1f8632518cc5465c1cd68ff1c3e4641458f7c2518d465c31ef8bb2e17e4323283a88ee01abb7c45190cf2e6507391f5fd7107e07c706a018cce41c0ab19a2630709b2251197f51f59)))
(br 125
(br 181
(k 7 11 0x42515e858f628918841182864fe3c0b2fe8478a590318b884478a7e0a0ff14664404fd1707f8fa88983ef607d1f05173f5f0fa460b0fd8c1fcbf58597f525c5e633c508c147c1c65fac051f995d)
(br 156
(k 5 8 0x2f32513f8a27f05c463e0247c3e43f28e28c835804fc5c0b67e2e9b912316c2e012105)
(k 8 13 0xfe00819cb23c47d8b22298257c1437d658c2553bf89e0e816122e320b97b177d096d40e8245d7c2505c863c098fb36462149e31e25fd37d64cb7d17910503099191f3f83e26c7c8c1407f88e6c2987f93c4ca75702475cc8fc34265b633bd76637f01f994f1f48c140c5108aa719e289f07fe28a74e3211828f94ae87e23144974c8cdec3fca701197991715c40ff191769c7d5c176647e9e236307e21c513c42231f0515)))
(br 101
(k 8 13 0xb6722a2ed8eb6795d054ba174547d5c1de2901ad8fae801c7026ba391f157707c6f9c8b6ba060e5150c5d16ce4558c2f72092e075f08c6f451143322e3afe8c89710838ba18af9afe85d195a96a5fa5f0020e82feae20054a2d9ca18635b5da708465086e40c5d09084048a026434a09ae97b81d0cf3612babe0e4de2604e9472424f873dea75d410bec01070055c313184802451c88c6434d1e6093fb2f30727f7de0bcf90ca46ba73fc57f)
(k 7 10 0x3155a007150dec03f7148d740df8aba433945065c502c1801c52500b8480697150c87028465ea2e2ae908670c87ea4365886c7141759f2c018b90829f8775d10e644304c467700a720555c4c7d748410ae8ee031dc3f4611d7980642727e005391f211338a16ce47c22e2879771e4147c857416ce514ae7f43002e581858ee1f5d3f7da7))))))
(br 118
(br 169
(br 91
(k 8 13 0x5f0e4ba8a229f8a91512372993f0fc32391da25455d7da7648d7419747ec1fd07f644ba4627d81b4d830956cbd5d390314fb13ef1cbfcf603e41b0a9bdeef90958f20106c1fd1b818780d87891d7c078a8de24d1b01bd054020feaf82a1b37970b7caad002424abbd6c1fb0f1555091134e5640f5f1b0de24f70f17c72422a265a0a95a1b0974cd32f707e8b91b5925456456a3d987244f11ae8d6e52e8563c85dec354a81e2061e2a03c40c2d011b5f8b)
(br 79
(k 7 13 0x597cac16c88e41581af8d83b5f48e2c7701aea46963381fa75231d4be7256ba2662c962b89023912d03cb6562652c5b2b2d4b44b1ec4a5616c656a5a5fa5ee0e4ac3f6b5ca1692c2da11165a375525f2290385d6745d7895ab8562dd70727d4b0e4ac2c23338925d4b00f5d4f0bc5cc8a839118727595d759cac0f70b93c72962f8e4b41a95ddcc503c93f)
(br 85
(k 7 11 0x4f702c15c7c8fec857c400968ad5c019c8d6be018587201af82c549100d7c5cad9c8d92856488e4942b02d6a5ee0e4af4c15de8ac18560aa5a4d682b10af842aa084ae64ab15a2ae8d72de504212a58ac4c058869c3fb31872ee9633884aee46799016962b453f)
(br 73
(br 187
(k 6 10 0x45488aab91142f9038ce54d89487267d3833f52b3b45d07ae48a7ea7e19cae642b0b6b47d3f448797d5d21)
(k 8 13 0xcce22fb241cbcc491fb9684e50b015492f901501be85e9b9435d325f2d31b1065f2d3ad2645d212fb72c7daf98457d2580b832b109223f0595a07eb07f4203224bec0e431f21984bd7a17582c01a48fc1b2fb224060e427f6be20586c2b128562d83ad4485641beaeb940b75c3c4a9b0adcb7275885f5327eee1f45bd63ef687e2b25826552dd71f449ad1fa24ba42124564fb4b15296ab670cebaab7d99b3))
(k 7 10 0x158ba4208b67ae27b8bccad44d99088a334485f488d80ab85a1f97401ccc4ab52c892441d5a56c7be35cb456990e366df00c027f64203c5ac035b17c162a0597c6c9448a58ae246f958aa452cc6207996715532fabae5ab)))))
(br 79
(br 145
(k 6 11 0x248020b150bafa0605838436763a281601914e5ca5d44a580583891012f87b81e724a890dc5f1b9caeb94ac2d4dc039be4404be4ae52d)
(br 181
(k 8 11 0xc55fc9047c3370371a0d5f24c6392563d9922fa4b089261016e2197b7d01549230154923719111e20ff4919cfa5fd0029e448bbad25c66405f58923dae87fb240ac89748cae2c00494ac239b9c815c880ca97a13082de4365125220232c90fd5ae12b18373c8fe806828b1f5f2d324430999886105bc863206aeb2843391e41aba6e56815919511322320200cfc2b5d5f112ca47fab4231597e81b262a1fbd8b93344952ee01430b4b)
(k 8 11 0xa610df69c651ec36a621b8969121ed4eb41998a14a62a005240ff5f1b8b14f16c929d9253b273fd7e48b538bf93be02ae316c9193174f8a16912298a5662a2e8a69214c6a1febe37163208a36560a8a62c1f8d8569c2be5c75708a33155680f4514eb4c70c8bf9a2a560a8bead21b8968860671c569c358d7671200416e20094c66b40b016534902ca65f20594ecc64562d8c1504a72b52f88aba522d50cba965a97c1ca1b8968174e0998466af9f8ae0b2b14ccd0b4be577)))
(br 187
(br 145
(k 6 11 0xca4a05d83cb394ba7eb620bb07962e9fab2889837285958030b155748489112fa004fe4a636071f45dc703439919c495d44861c74345)
(br 85
(k 7 10 0x2e8a75a299146cb1199145429d895a662f839683bd8908325a974a51416c6d5b625a15b0666652b514adfc3282c1c250a974a4115247c2a5d198b0535d2fb1740c21488032a458c87e165d1b07907ccae8ad387ea0bc9)
(k 8 13 0xfc2ba716b9417c1cc40398ef899158b16b18422980400be801df002fb962fe29597982fbe90d89fa98a628649fac1a477caccc56968c53f5108ba89cb2b651be56a24bb8afa62b2c892eef95a2bf871649694ec98b05331c517c02fe0081abe0e1b97c03be5622c032d3083226a6092e316a73729d2219015f93241eca7154ec98b05fe7fe2a9842617f8b6f4fc448dc83faaa2db0ef95998388365d537f2b0320190b896b294e00e92e2a7054531b198b99064c50365d19498b451f)))
(br 160
(k 7 12 0x1680d4504cce2c4b7286e21b2a7b8ca0bcb0178b16999947c1cc90314b169b84c8b8a199143f2ea58b5938eee568620583a58b405d6c5b180d8c8ad14066b42b5d413585d2b1b657f0ba6e0ca24baca03c41c43c70031ff0f10c3c5f42c228c82dca4c9150c6f95d0dab)
(br 196
(br 145
(k 6 9 0x561bf360f2b3f50ca012507d0b43210724ae52bb92440592a58ac42261599d8e8a32d9c437d1f45d073fb05d19c71f6a431b3e685dcb07df99)
(k 8 12 0x115f45a0985f099f8999143defccc5826098be99df4f70430b32dc84c2a85a677f2c9917cb59212954430942ee52cfec2d4585f8bb902b5f2f31925a2b330bee2caaa17c1b392d130bfbf323e0e325f45607266265a09914452f84cfc403a5b94132f969fde282645016594b53b24fef1ddcdf0ff1c2ca69be66338553fbc702d33be0e96244265f332d016aa13228492e9fd89e17df998b63))
(br 205
(br 61
(k 7 13 0x195329ee25b972c07fd985796159fa842ca3e8fa9612f2cac2c890046c17124ba0b0d008a81617c165db33f90070ceb00b883cc8921bdf2c152ed9b3a2d582b2f804bcc6610cb4562e90b285f30644371b37d15a2bf85a1980216960c60c660b2b0ad1425838968b15032718bad9963)
(br 70
(k 7 10 0xbe13228074b0ce4a56c61095ae537958453295e591ee3797c57cc5f22bb8ca45b3c57f10c4221884fec6522e5856211fdb2c1c45258fc4230915bf422928febb8965d568960ec78e0fa1696211ae6bd998dfd4be672e5958924345ab)
(k 7 12 0x2f84c8a0c52e6427d99cc49927d80799674b0933316c63e93e37aa958fa22994af2c12af84c3790df51715fc2b0b5546bbb5542e0b556fd6cc156326499bf5c50fa2d9f0cf3245171144510a66cf14fec4b1082a6f7295914493eccaf9807a49081a1300a58010792a24bae52bcbab)))
(br 214
(k 8 12 0x458265a174451b9d06c66ac4512dca2dc50be4b1598a9dcb8e06d0c451592a24bb56ee12c5a892e94ab58c5f084217f5b104c027286d7cfd4ad06125168f95998d60e6f46d948b07c86fa1f95a2bf8362186e9c5a0621feeb9922c584ccdce912228d8cd585f00979886324bcda256663586d948b07c4216ce50c710cd9be8ad15fc2282e242b11574a40ad4dfc3331ad63df)
(k 6 10 0x1ca4304cbe21b28388a17cac0095999941c8b04cb4647c2922eb42f9692c1d8c56968ba4217cfd46610b5d94ac2b457f31c5d12d7c0109856bf62fea174acfd44b10b2892c745ab))))))))
(br 112
(br 145
(br 116
(k 7 12 0x6e0dcb43c050163ef2615076b39f4866c5f15884fdc10bec0e6a3ea5a6e1a1d23eee7055b013360f0248e0f07d4779b07868e7035b0b01e01a4c1ae78dcd8696c140f394a1738d40e6cde640d836931f50d18e5a6189fa065614e1fafa42b6da0e56c0121bd7292d0f45)
(br 126
(k 6 8 0x1881e3e64659789f46585838c644951b63c09a6996db223041cfa16560081f50d0084c130083fb916f1bb11e02134f50b51)
(br 141
(k 0 0 0x0)
(br 101
(k 7 10 0x78d9262a04c0c65196541709836150f0b93194070d9d22a167fe920585749e08c41c058b8d82667ef80b133ff02e4c56446500c2c01b282c1c5b1b03c0fb079b81eca0273b2604f0cdf2ec9ea7f67f206162a7206e0e078aaa86e1b01a2e0f15993092a0701a3ee35042e32a2a1b018f)
(k 7 10 0x165b01e5b55099686b968c43d14170fb321e1321073066d058658385a5891b9008398304c2cac8a2b020db82a12d05c1e228c821010cc78622d10916440b43cb68a72362280f650081e0b2a1581e5b22329140f25406b60a720b45e226998f151f)))))
(br 157
(br 111
(k 7 10 0x49979b078c9ed08b49196486899223953a285c81e27df8a0eba8bb6bd9a84648696d5c422e0981a7f35fb03c279e1bed631bb0b57c4744a8656cc92f88e892c90d171f050b42d2b8c857064345c5b1e0322eae2d9101)
(br 100
(k 5 9 0xe54a6f194268cc8a8b951211634e725c0a6a368d83ef2614a98682902995548a6d1d5d)
(br 78
(k 7 11 0x65065090b54d746d175142e818a32ea63fe1e17594da0b575145686d94da2f1a15a56511903e3689116335b1ec9114aa61a507c04b294d54da62a2ae8688a368d88aa22983e0a45ad006052d2285adabab62b4aca20dca95a108dc791209242fa2bada501)
(br 210
(k 7 13 0x194642b1f50f6392b00c6d57a71b7282e0f12556b4a5890b48a07d4b5b41d07b2ae8a2e50ac65478a672a2e51f50133964a891e3915e9d923e36009146547a9592ab5a328571e32d2c483ea2f9b2856da62a9d15777fc06e441b3964a8a243f903aed7b8560099544ad0ab5a3322c9053c155a51b41e01d8a3eaaaba008bada138f2f7)
(k 8 12 0x84e50d0361a3b47c74c403ae8563eca2aa2c4207c74ad012b7b11e07c88f80555075b574b4512b64422cb6a322158026551491964912e5a505a8a6d006e75b194f63a10944d71ae3eaa25a1aaaba2895b2207caca204d455b22194acad2d1954524646f0aa035a89a56486d5b194740fa93f5543574bf4bdc16878aa6d02ad82d1f1303e56204ac3f4a06c7d5b22036ca5692024d95a174b54c3c2eaa814dab66285a3e2648a9404bdc64a88ac01df0ca5605c7af7d3)))))
(br 169
(br 91
(br 117
(k 7 12 0x5502f228f1b2e855ad0046cba5ee03c0236368b6aaba1fa2844c2daeaaac8011b15575d40fa83c62879ca284d00c368a72da7e04cb361805540755426be2012f30e4ea55ef3fb175dc170084cdc3788981f59164aa81fce2874e41f149450f15)
(k 8 12 0x56946715cc401aba69f82a5d108ba7efa07a9724a735d34071788bafac702a3a625fe2e831a791154845d884f2d615074f29b310f9df1a6fa2543e41c17887c82f13f18323c75c429a05474f265cd98bd9594a197365fa0fd1f9885400c4857022e85554bfc52b0855c9155743c0dc78862575f8e596463358c4ae7e2a81e262b23da03e70c323ee495b4a76826b91fe39363f1b83615a7df91171b4c21bf46ee4b9c9136aaba32d841555a57b8b))
(br 73
(k 8 14 0x3eaed133ec8c58b9394b2947483859580b10958625282c1d2c0f2d490729605958394ca58ac5b0601adfe2df7a58b526b403e31ea59901e452c1fd36884ac1daaa422ba501da62f701c07bf169e58aa76898ac8c5c48fa0de20f557d8b06fcdcc988552c99369580f452846207e3aa96ae832eed55f406aa88b3fb09c8d28b45799e50a42acd15cc46b0a95c57317d1acb9098a8c621312b11e5d0f01f5810ba286b176d0bfc4f1ed29c5c4e462c130ae62bb99c90019cb683149450f2d3f)
(br 85
(k 7 14 0xfd816a51f5133ec8c592c5615d4a5a2b0163ea0102c422e96920e52c5614aaa394b168ae0c0a969362d8ba5a4d6817008d9de630b818422a6b884ac14e7d178f9918b063179102eda0db09c969f8ca1503fbc2d1e43a521b0aba8562aa594a5a0e76852072d635d02efa4cd28aea52de5)
(br 79
(k 7 11 0x2e440b394b02cac2b0e9070b4b490ac2b0552e0c02f2c0b154b49ad015013181e443181e447bcb016022a963193d41f53ebc95c4816b04fc4eb310dde41c2b16b1801cc66cf296eabae5062562e8571f161c9689ea31c93f)
(k 8 13 0xea0100c5cfc4c8b8e45b5502e040d2d80424ad89a1a2f5a2aae80bdc805f403dcc8831915501501cd18805dcd483ccc4a58f6151248f1c9759f345d1fbe87bad18c03129a779d4c662059075a0e5ac2a313f2554a3d85c48379b075b5741cac24606b421158fa5c9f6ec152b80966c63eae41e4624ba1582efa0b82e3205c150157a715cc4571788ad8e44fe2c911f8faa599e5cb)))))
(br 163
(br 117
(k 6 9 0x732e4b88a067e0bc48a45cba48263fb0327f6ae8f0a60119971f15064c24500d68034c41e6c0d41cc1290d1654d545b6d057c571455d)
(k 8 12 0x15a0fe8a9744ba880b5735e39742ba8c48661fe384ce2b1c0cae00c78332ea22b4e188295918c480ccba9d6851330ba0bcd59174c45417b8f2b21e404563c568bc980136d89125d9905e582e2a8ae380b3c8b8f2f63111e05a4808acb83a58d604dac6e2a915742cb59f8192e188dad65fe4b892a2059f8b8a2f60e298161a4500d6815c64172e02092321e8a288ac970185fe7111a3292ae0fc7c889862c8898ac350c9146e0101e20d195305a48a191158938e1fa555158b))
(br 175
(k 8 13 0x174c4ac2e989ae2ecc8e9150b074b0720b51a70963f127a85e482136e18da725d05d972b2d0bafa2ea8d380f531be48f82e989590205a882d555d4b0fcba008ad38a5371442f271c6d1b4e4ba2e899c31c9754a3a4542c1c36ae98a58d631004543fc708abafa2e8063a8d85a8d385e29704cda3204e3cc6d97229ca949b05f61a0bc5654d54556d036291f15dc51574b4970b45d07a98a216aa13c9c5)
(br 181
(br 79
(k 8 13 0x2b2652c54f60684c025a00655922585125948a85624a5bd85a7a86e0f0b44c0b2fd83c2d130d1942aa04552c5a0224491c502a16fb16054dc058a8085ee3782c55952dbc422d2404ca16995759202afac91ecac2b3e94c58cb7b328022a96169eb821d63e8594a4b240b4b3acb71c5d0c55129158522eb8be858021c4dd74b4990de02320345a6eba225ecca150b4b7922c32c90de3225aeb68096f6511c1a5f10d70c6fc93731)
(k 8 12 0x58650b3ff294d62d295940c259085a65a58f2c4ca32858e8151989932a53736842a5650925d21041aaa5b2d2c7ca7b8ba81728ca9905ef8ca02c34a565df033946d5d1d29502e5085d632d2a7b89281288dabae58fb93174a225a7d89702e58f5f330c328643f290b8b2945e2154542d2c99e5cb02c32ca8d1078a481e38a16522c524b456c95705e6da499b82f31d6523c37490571e5d3fa979809986ee3cce2c0921eca019baa8079cc99223fa87c789832da5a01b268f37c91f))
(br 187
(k 8 12 0x54ac451480b3f2e88a0980d4945bb01b4514c521692022a33160991a024c80b17030046cfc6d2aae8492104c49558b2e8ad380f5302f3b19d3a85f28711754cbcc470999824a28c8c565314332e0e4bb8a8ae25a175c4008d8022a3214c665c294544b9baeb89798a52eb887687ae81a011b08d0f530a6ffa850d15194506456671614c0c3684c481e28d0989a9552864046c2100413338b152ed381e1562c990f53c91f)
(k 7 12 0x1061fe1072e9953368cc3e405e21e2a1b1302af20045685c419899b46f6501e928a625a1499453144cc569c2981836151d4787b1f882a3a0a8c63d4c0db68040d8563c153d81a9afc97880fc346db43d854b37f13f105684150d98a98521506c2aa147bf880cb8133f14ba4c0adda84150d98c7998060065a1eba068c46c53c8801490f15458b))))))))
(br 100
(br 117
(br 79
(k 8 12 0x48047910ef47c6f2183ea394d8f8471f51ca071f512cd9ca2f47062f97aaa0dc7d4e42f68c544a2e3fa0647dce26f0040e808c886be0e0170c435f0340232369a0a91e3f81ce70c055554c394511ade158ab291e915e808cb2504391e427e852121aaa048be3a1ba39c8fa8470ea34e53e08a37394711474115d6fa628f9cc68f8de8a6198e25309651462f704c18090c47c51c077967379b5d)
(br 119
(k 7 10 0xfe48a9454a5430be6bd0a47d4346fb1283e23ea3aba55802beaee28558159c7462b8815e45582a0a3e37a3e720568cab4d108b81ff81454363e17f47e44558d81d518c8aaf824d453c057d1fc3ff141ff815be42fea78ffc0d050fd1f0141fa1f5c75d0f)
(br 94
(k 7 11 0x21a52f8940ca8aacb50c8fb7837028ff283f532e280f1f512e3992032a6015f93f515ccc1583892146371465947d0c5e8f97b465e87402822f47c397700909920e83ea6abe1e2a078a64987c68afd350d49fa9e24cae052fb18c1c108294848686a091dd4c2c8f8ab1fd104b283509051d5d)
(k 8 12 0x1743c432b08e660654f441d4783ea1e2ac7c4e6347c0a906331e0323e1f22a50191f1b3780f19150650ef4040fa80af21983e27f68f02de8f802908d8083a79074fd415e345702a38ee3a3e1747d7cef4e47700e1b3f50910c2a108d808b86603e2fa3eca375ce091f0506c2a5dbd2ac0ce78f9561798f8e80c8f8d854ab38aeab87e008247c14fd459f6884c60cb3c158f0e9420a3e5e21ebe084c7beab3940d878c90f5ff43c761))))
(br 113
(br 169
(k 8 11 0x6bd636bb8da123a02c5c3402c5c426a021aae52218d9772721caf8e901a2e6a02090b0717a7210864162e02c052405e8e0c0e68e647f417022a0bec9a07cb1371c0483bfb818cccb8011500422ef8bcfb80b1502c6c7d72ea419c9f025c9c8c62f8e268eb1d0b8046c0b15cb8f1054008d94221058ae68508e8346c5f66202c245f05c2c041f14fc1e4559b6709052ce19ce474f20d7713c23de9af2e7256eb5d)
(br 145
(k 8 13 0x4b9c8347d414c5436861cae8821b2503dc348112974451547bd02a6a1b094240a9a9ac128e1150dca7d3940b43b90d17043728586c0e560594fac1a9b94c36298ff872974bf65d1ecf0d770be0b431339a934bae84cd80b85a88076787dcbcd0b0257d1e861040d81e3cd63cc124a02174bcc9a430d452ee3f8b1c5331108de07395bfc0583a6996974310dca0594bbc7fc7980b2fa1b09d62e81686e577a10be4a5d0364adfe77062be0b43091d)
(br 163
(k 6 10 0x68a2034c4a44500964623ee8633cba663bf35641ba3834c45406c98013506e018f49c7fc798da3caff783f1f702f3a2785c3605843310dffc4a5d0907)
(k 8 13 0x2180200c09fd817960540965a51950c010b8f90f61ee390b865779c958e52e90ef4cc05c2c5f05c2e3fe3cc172f50d84040b10c163ea1b0790fb5f05c1ca7aa185c08439b5d0997394479c7fbbf7c6d22804790680f1e618848439922f7efe68020a8c401078ff50c781b174d9e4a10d9326462e51d294168f055640db6914c40b478320b9307c70542eeba64150b070f217ca0081a2f45c042d920e514173731439777))))
(br 111
(k 8 12 0x7cfd45e24519c453997079572ff19c360725084ce2a7598c8a0f396aece629098829580e86431e6874a57f1407af832029207d7c58afa48be588082e8a3206d5c50b3e5b5c671f057d01d5f02914c401252b7f0e4ce25d3c2efa4ba891e1b6c4199906c2d5d2e024bec0b848046c2a0b8f4e00bb90c65ddcdc0f8381efe1e4632e0b775f0347d142e91aaf81da103cd40b0db9c57705c9)
(br 119
(k 7 10 0x1490ddc104bbbe2a1777d2e52c61882a33c4ef82843390863ea074e6f44f0f5d17f4a52ee2a88391d16a53122883a0d5d1b15c1d2baf98afbe976f2b7f0867202ae82e8aef90cac3ff4ba8d38433911c990d0bfa29391d5d1771c1d01eba36188a80faefa7c4862c707f4bace86564897c0f5d51ab)
(k 8 14 0x3b8142f97202a2fe12eca0580a8912085fd44028fe4d2bd9927597ceb37ab0051fa764d283e0e8737a36b1c539fa81a1d55679bab2101e6e0bc66c1ebe1f43c4d9093c34211d55510bd4739095e44f1af1a1d390ced73997650f30242836084141cd437eb29cdcc8f237f878095fd3e84f31530bfcf20ff0148408fa71f6cfdf1bfc153cd66c04bca6c4707c0a3b7a72be0e8cf4e9c874ab12a3de82ff392792e0386c520a120073f52107f8487fe9e1a00f8681ab479b6d2b5d)))))
(br 116
(br 107
(k 7 10 0x6a62bb83a3e05336ce770e47c6704f17af0c650b61d390a46afaee2d829673ecd8483ff47bb817adc40bec52cf360b4ffc3f54c8520aceee27b91eee05c9817afb409874d42503bae510759ce4bec0e8b64a13676382d8777f5c57c52d2945)
(k 7 11 0x1d6069b97c04cb61d6739450ce3e910c67d1f48802bbbac970284b8ebbd8b6aff1b8154500a451dd777392d3ad321a8748d09759ca583a0ffc4c370d0e9a8ca1213d44a6a1946e9ea25092d027ecb9ba4c4c2d1d1f101f51f71a93f434269e06e6f30f8ad6744ce75b0355f771d3951))
(br 113
(k 8 13 0x264390c97ce903b966a164a4b8e24a01c2c1d5f816f0178e180c78093725c3aa76a03eea6258d390bd2fd2f7208eb07dc05f4638fba68125c9f4041f2c2c1d0481ff8becbc73435071093c057d0dca5e83682cd43fc9f1e05d4646242509e320f881fd419a978e1c78a32206a0e02bec905ca135ba53c451293954c07f85c04e9508a5ddf42c086f63483130d42f9b7e8788877a375dc7c4746b5b3915)
(k 7 13 0x4199c54678972807252100f3bc7983e46ec2884639fe3a3b525220a9cc9922c9054e4ffc18b78721caf839060f159751130a267149589203fc0b4f495a9585b1f5129ca198e01e9e56211c988210742cb672a22a8a17d3d442065c5864a1444a32dee500d5115d18014947a45043baf8418f0102ad8d776a49443ff1f88f87845390ee72a20ee0abe391f21152d)))))))))))

set_option maxHeartbeats 3000000 in
theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1.H4 := by
  intro c hc hs ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl
  · let fixed : List (Nat × Bool) := [(128, true), (150, true), (135, true), (143, false), (130, true), (152, false), (116, false), (156, false), (111, false), (147, false), (174, false), (183, false), (102, false), (93, false), (84, false), (75, false), (192, false), (201, true), (57, false)]
    have hbits : (mask true fixed, mask false fixed) = (0x200000000000040008500000000000000000000000000000000, 0x1008040001108800000108040201008000200000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal hs ha) (by rw [hbits]; exact closed0)
  · let fixed : List (Nat × Bool) := [(128, true), (150, true), (135, true), (143, false), (130, true), (152, false), (116, false), (156, false), (111, false), (147, false), (174, false), (183, false), (102, false), (93, false), (84, false), (75, false), (192, false), (201, false)]
    have hbits : (mask true fixed, mask false fixed) = (0x40008500000000000000000000000000000000, 0x201008040001108800000108040201008000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal hs ha) (by rw [hbits]; exact closed1)
  · let fixed : List (Nat × Bool) := [(128, true), (150, true), (135, true), (143, false), (130, false), (138, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x40048100000000000000000000000000000000, 0x800400000000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal hs ha) (by rw [hbits]; exact closed2)
  · let fixed : List (Nat × Bool) := [(128, true), (150, true), (135, true), (143, false), (130, false), (138, false), (148, true), (155, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x850008100000000000000000000000000000000, 0x840400000000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal hs ha) (by rw [hbits]; exact closed3)
  · let fixed : List (Nat × Bool) := [(128, true), (150, true), (135, true), (143, false), (130, false), (138, false), (148, true), (155, false), (167, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x800050008100000000000000000000000000000000, 0x800840400000000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal hs ha) (by rw [hbits]; exact closed4)

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1.H4 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4.result

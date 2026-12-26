import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @jmillertasirio
-- Credit: @bigdegenenergy
/-!
Green 14, W(3,17). Exclude 5 prescribed colorings on cells 0..278.
The initial masks encode precisely the positions in the hypothesis.
Each round reflects only the cells within distance 5 of the center.
When several splits qualify, prefer the interval from 85 through 193.
The branching certificates have 83381 leaves before up to 8 automatic splits.
A leaf consumes one zero bit. A node consumes a one, a seven- or eleven-bit pivot, then
its red and blue subtrees (low bit first). Blocks have at most 168 leaves.

Checker and soundness adapted from @bigdegenenergy, Apache-2.0:
proofs/Green14.W_3_17.R1.H2.R1.H1.R1.H4.R1.H3.R1.H4.R1.H3.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H4.R1.H3.lean
at 8f2290c13ec0dd27234bae7203073cf96614d209, based on the Green14.W_3_15
propagation checker by Michael Siebert. This proof uses a new table of split positions.
The red-triple pass uses the padding to defer masking until all differences have been checked.
-/

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2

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
def choices : Nat := 0x3e0c178900a040d843ec240a0605826fd82864370408405f4f807078390a0ebdc2a110c3c200f37c89844ea7abfdde2810bb84ae77a3d8668d0d3a1e21f178a9daf2163f1c6e515b7c4e3d3cb8040eb148d046de188b5a4ec120d5c830311bd8cdd3f3a5c2dc1c119b2e61b355b6893c23c7ecd6b1210eda4810064d75fa186e3a270f17a3e22b408857713505cb028255063b3b32072d134924d04a6732c86d32e93cb67c6391cbc544db60b2b7361b4b08164af994a84eb3ccac357304aa673bab574cc301c0826e5a94d40c2622a498724c24cf4a621158c29a5d934c8b45e1ad464b4a300bea13aa78b89f6294504ab2d2bd727152aa964b658998fe5231ae144b3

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
theorem closed0 : ClosedState (140 - 6) 279 (0xc0002100000000000000000000000000000000, 0x2000111206001020408102000000000000000000000000) :=
  (br 90
(br 188
(br 113
(br 154
(br 117
(k 7 10 0xd51e2a7d054cb5a888b83d1fb5885cb1150f045161e81cac01c7c4fa85111709c220ccec333ccfc5c787925e2c3c48f42867622242a5df497a355751543de587b19818fdc783f6891d8c41e7d3501)
(k 7 14 0x328120bbc8392e2183867d481f4243071e5bd2e12024860e56045bd2fb2061425200cc85e5c2c0883809070f0121e37b74d46f4b888b9e80fe88b1fd22e3dbc6d2e37a5e2404458ac86be970acbfc5454a8d2f16459f5462ff146761b6f4b8481e203a5df4ac72b990b3a399342b856f13ab7d997117555))
(br 100
(br 129
(k 6 9 0xc21c4dc54607b2852039942444c40783a2262079d80e1fb195ac137303010241d21c222643954153c650220e65559bb981e270fed3a09115f15)
(br 159
(k 7 11 0x51b9873110aee83fc3ad38e6fa0e2e6223a6e01dd5023a8445c0ff088e9842ace8a8478087887d0fea3c06040c14026a546221592e224b868aaf8030ee9e6a022fea71cb038b97808d1ae5bd2e0b9f41d541ac3a0231278a683a9750af9724d730d13)
(br 179
(k 6 11 0x1fe4030ec06cb04dce3c1ad3eb5461a3e875460ed4870a7d1899a9780f951c48e606aa0fc9543e8140c05018ec3c41f90481f12318107e67c7ed9603cc437098181e76e61d07)
(k 8 12 0x2114a162e551cd4a6fbcab4c956d597827150445c1e13cd408d28b9794a090553c0caa0e0f243cdb7c345c079d8c413030be7f2188553e9f1e07621ad4f0d1cc75236e83fc61133514b364529408a7a9725ec099872c435a2e5e088fa060f00e84e50a824340a8183c222e0faea1d2f0bc8a2e0f0ea312f0bc5c1e266a0eee01954152f0150d170c203e5086941380d3c54bddc158c43c370a82a1a0a8b8882a0606c175f15550705))))
(br 124
(br 96
(k 7 12 0x171d83b0ff0c6354c4c955d49f218b02abac594807559782cc40f374c26a761483a022130c3a088b0ff02f2ac5f083f4a74a459a821608062c3f9079802deec2131205cc49910cf80e049ccbc971cc6d54040c29108761483c1cd4211daac090799013124b8edd407f5a4c0e02aa1dc88050b0bd7751a091711)
(k 7 12 0x3ab790c4760081c184f448e64d110f513c0fd73ab2f3645e17e185342058e64dd9991cc9a2e2ac05565c27de8234f092841383c14ec8102474110f3103c0fa11a84fad558be13331203c237a5293c245d4c0bd282e9a27c8b314101fabe2a9e5e0b8fa0fb70d3bd2b07ea4c12048420f8bb74f01737a73e80316e606448122e13c9a2e29014edd404876241b03015507))
(br 94
(k 7 10 0x2f9029730d0f51185ff1a154a72975154730d210140d291561f226206812cf07ec88a90e8d0482c5cdc048f20a94b2c357c3b1e802aa0b7317fd08130f504417136f00d130f5730bdda1795404458a81a550ec5c44a57c87059541b0ec586f172a888295f0d0597)
(br 88
(k 6 9 0xec1ee1da0ec4645bf95431a1bc0dda01c880b8b2f8eb4e1d293700ea15313dcaa10d2440e1d8885507030431603376f05)
(k 8 12 0x37838525ea068520e02e214d0d0bad123a61cc34a6110c4425e602e1a9b1a1eaf206a357a48e98290d37858150b8dd73290d0f57b02b220da7c1c0183b7d5821a10de0f5e502e0e569725c5fe05afd0948c20d05e5ddc0f504ec21ff07af28616f2b00d0f43221840c388885c061953d56830381ea1a2b22035c4c2a107a942615f2937090354ca84041c65802052fad3d8e54d0174c10878443d5e40f55080e02121a9723))))))
(br 108
(br 124
(br 162
(k 7 12 0x1ba07e588dcb6ee980b2f9248920b1f103c3631056e9320f108162f018b06597c82a2c544207c9971602ffa058245e89109961f6eb62986c17450472c394c9542e66de06e0c661f10043631a70be5f4cbdd0162f018b73)
(k 7 10 0x2a17833891ff4be2a17160c42e16d145f34d7b2f2ac0ba2d781e07d7c180f150be2a2e6616221788a57c1858483ffb708a33110433e2abe20c6616e645a686912210b89b79198251110c18155f7a59902a52448175b1533364210a92c185862264ab4a09890b8ab5b157b53))
(k 7 12 0x1181603d4bfc21517c45dc24092bc2e221085d4c171c424af0b88bd85e43848367c170d82a1e310b1c426050302c1c5ba620a0652860a4bc8d0582a120557ce61a0542e2c451988bbd18253315e032900c5c3328c6c3ddc035f7006022f8a85b150c45c1e22c12f69f15baa287500928062b0f33062171101e622196c040c2f52b4d2f49))
(br 110
(br 124
(k 7 12 0x3c82a67329f07309833c8e600ad9981c89c20557c9a73a109f335f727817064d0fd3a45f3987f8243d4340d299340d2980dcc3fee1012a69e298730ff0d1cc0329a78487a93a5f0253c9b9e0e9976e03c6396be0d97a31cb7332c1e550240c09534f2687e82a05c54241711045540fd32c66120b83c761b45035b07)
(k 8 12 0x369ba4a18b02a1a53016522200ba60e060c414284040d6c1ee0c57c54e008594c58060183d4c2a12907b849b8060c42ca4488183f56ccb30a849b1cd965b075094807221226048f4aa2d8126e5e1883344af84c045b050ba31265e01dcc5fe120120e1603a10bc0f0a8585e448542e2c3d02e0f150b28c89008397848150b858aa17071101b0107838ab134483c55012f035b49))
(br 107
(k 7 11 0x468eccb43006122d9d87b8aa06cc23a85f2d6c08e5a183a491a3b044bee0f18a188603a7e8c04750112bc11705ceabee0080272af004d423a16345cc4610f492f03631430529ff8bfcdfc217f8553d0c154c210861a72af03c0487b0812a61bc254637a186a175b1b070254608a9f360f18a180f6111f3e8a535b2f77)
(br 117
(br 102
(k 8 13 0x86a91c4145ca1b3c1fa1dadd166107e48b291132cc2262e50d5219d18a9ffaf852770de8c310ad480f5a95303d49ba3cb17d84a35497286feee61dc8c1987a8a4dc9b1164445290e261398997ddd0c22a18666f46728ac7732cac0765cd8ee074543050ac1583d584a7361d41cbd2b07ea2d4a79ca32439cb9b1dc290283a2a197b80620e0bca3500671132943385d2749583f4890f5a94d)
(br 103
(k 7 12 0x2a4924f87e41489804c72407e40cfdc09cf1d53e1f92b6111aab008220eb891a0a019105ca4090744717a5073106286090241c05711ba05430317cdf1aeea60c53f525487a89fa9ab1ac3ea1de35d40300df4a92a40a0e220284dc4c4079f4302f3e2396a47130786a73013102f1a23b8a7dd525340981a242e0b80f74a30907e523564485e340fab602060b9d67c0f2b4933)
(br 86
(k 7 10 0x4c149246a9813710fe512fa0b24764913a4c41cac01c56e2263883c02926a2483956af9bd872ad24764ac290b1524935148291a9fe82fca620e220867c131c5ba0a62489dc2498d588d02988384a559b0103)
(br 77
(k 7 10 0x26c5c757d07872af31014155f39805e16f0c4159f01a7d499603ba95e625218a24389888f3e2a18a7c5c1e0aaf6071109e0e392b754907d439559de08e48398801d58a85c3b3f220ba24731ec56034f01c162b5b152444110c7cf97a038e53f360f7577)
(k 8 12 0xd62aee10854398180cd8061d9a988a577294720751884a50b9b29442295dc2c9f3a87e41cacc1009828f9f0fa8212b1abae4b08be6e12f4f6123d97a0e223d9fb8927d0582b461245402120e8551205809a8e20104ca43b448542e0a46a488cd8019b0c40153cc5ec890b871135b27cdbb802751d42e22922345cbd1256e24620e5796528a41f500c894a8d01aac750a8ea157d056468d0488bdbb8bd4f04f71394014f11bd9b0c43f372448c43117a50753)))))
(k 8 15 0x920db2e340085c1e924310c240c04c8c380346a180b87ad49be7b43234241d4c0185c435a1cd59caab00c8e0f0f57903d5434617e8461e50900c031ffdb815075f22c1605c6c1dcc0d8a42f869f7688a0e9e4d34c155f00dcc9b4217ce6250853410939d2e69f7a562bc529dd30557c0b01b986f79b5ca79343d6a406e7c0f36450cb5e9b359172c6b0a4069f45ab114063ac73365632e6c91386f4bd9b45074f0266a018160313294d430d))))))
(br 202
(br 180
(br 112
(br 163
(k 5 7 0x59488d8918f71cf8364d9a41b07053127c0c829841c1130b8ba8331fb2dc36b57301)
(br 127
(k 5 8 0x1909cce246b3981808433e4d8649f00c78c2064a57df4610f0d8a899050081a520731)
(k 8 13 0x2a4c47d1386c55c41e81cc4310d8a8284e310cdd4a4913a9f4423a948993e83c48a78d8a8e6b701032dc5ff12039dc422907a770d8a8c2b701030ce274e9ca9032ea316f9122a95180b48899f0e652ea0a107328cad4a4c4bc49100c04b20653d127513e7c0c8098d4db8e23b804c4a32c948881fe1386dc4a32ce98bdc00a468417cc64360f529e2a03fabe23eeb938593b81d224e2a5082ff070320e9e571213c6c4f9f03e83c1d233a9e02061380ca475c9c049d75296109)))
(br 124
(k 8 13 0x590aa0e3205b49060442a1fa2f0d034070b69063560905462172e418342fab2246201c1a1fa2a167febe2dc071572827bd2b0d045310d815092700109b7024ac3c75550719114f227c620e325e048610d849541b188583845748243f435a53c2a835d44feda818566e89d1a111788680e16004656a5e62e600b07cb590433e1540e1784eaa1f2061781f2ab12020780e00d59782cc4185dcbcaaea074a40189244c444644c8161f20200624622911976f)
(br 94
(br 108
(k 6 9 0x70822150097c86209ca454156ac0f3b1906466094647a33690b015f2ac761d82cc40bc50d22f70b1505)
(br 84
(k 5 7 0x1a40a80465541daf9ccee1a064d202310b076029f0bfc0eea0ed7c5407313d)
(br 68
(k 7 11 0xea015513e75072f00ed919a78bc0c41d3e9eee1a1d42aaa06bb819750a852010298832919f2f00a5ed356112029f3b4d2620c8049f912c8aaf848113b8680e0296764aa7a36475331905e2d939ba8c41c013ab8c1530c7cf979d80a82a78629306c0d9789882b7849868c8bc6f590a45501695f0b)
(k 7 11 0xcb78bfc15076ea0102cc5bcbe44f9782900988192c87e8ad59129f044c40c87e8a8483d9f0a8c42f01cf404ec1103455c6064540d312906407690133c5ee0fd590b5f0bc7a058680b5f30645fc2de0a0bef42f8a858aa59348bc013d3b93))))
(br 88
(k 6 10 0x5e0ec06188ec2a1a0a3201505056843464055ca85a4a4188ec64d3220623280a4465bc3ac683212f232f3c0097a64641c0f4c82f703188ef0c3739508063103606312f7af3d59)
(k 7 12 0x488ea525e1da916f2f5190c402009d4a4ab1beb7a5a42f8bfcdef6790de323dab590155fa1055642ff0557d84308c8a12907bb483615b0836750f4c4bfc0a806c27a308560cbdcdeb26e12769dc5e15a09070042252324d8020e5e01863420507cbb475610ac45dc34312fb942332e3083dab0497b86218c7891c5f207b722409315f05796db6f5923)))))
(br 196
(br 170
(br 154
(k 6 10 0xf4781342aa320c9b6162b5903207839382da41f41e33b62b16c56f251831078391e0f335b692f1541b2111c270feb0879e88fd901e1b0ce3c2d6c0086c84290f064661b8f2797)
(br 124
(k 7 12 0x3b868bc2f204428f110d8cb070f2f301e6d0717a5cdb3d88f3e370d1021083702da0c8781e5e0e36c1c6e1a9e066388d515b45e0eb61203c1d22039dd2e1a27f649f5b01c9cbeac578d41c3b948d2770f1dc84332f0d03702212bc3c14e58ee335b8f970b)
(br 82
(k 7 13 0x361e2cb7103d846da1055071913cbc085020f0719a12d8cb1997a328c21a11465e17c7b88b6a16177038868cd18716d51ad8ac2a83c64190da10334609b8cb9484ec7b0803adb6b8821dc53c64b74621c1e32691020edb432232ce11e8cd08ac372f7196db073fc83da30b01cac01375b59)
(k 7 14 0x5e7601d66ac691a684692c819072fdb03252779719632690bcd2b60a5225e0bc04529119db004532f5625c341493aa8b613cb979d82a83b481a5e591643947955a56c34b2c041929970ba30ec178382805d1a8464a4db50acc9891149c4715b691c42717c7b092e028520f47b09656c2db4910695bab5937))))
(br 168
(br 179
(k 8 12 0x6d02e8c2c919b413d58ec690b02e5cb746179540caa8345f561791e27550cebc2ea43e402965b406555a455cb16c4e5e920bcd4c1e09c6554972a92f5e658cc1c2c1d1397d4db84c82c3c0f2a8bc9ccc3fc952aa3f64c93e49c64a9532842f07d784f92755016de333978a4c83e2aa2ab8cbcc3f21fe47ed32551798a62f2a436ac1fb1fe45ed2070b0bd25f40f416191fb0cc1fe0f9275f101f22f33fb02c0b69065247ec7c43c1d718bfc1d2f348272f498f61)
(k 6 10 0x38c1f2c55b91ec2ee16e0a5e92265b4b7138680b050e97d48b401c5e7603858b499b70531))
(br 171
(k 6 11 0x5e6260d2360d8cb9a48086100898368f059f07e48f28d524fae0097983f227478581e8f13948ec5a93a488871284b6c2ee23c4ebe25197985e070b012d)
(br 163
(k 7 11 0x119947a449101c6652da7180b1e5e008c11831ebea17ddb81fb4f9c53109d8a020a5184e52008593b8fd93b088878aa2a9e8321a71a3c4e5e34d0829119700e7a01c053e5eb64896c019717d684179685222e208ac82f06b888f3d5b164ac0d03cf685842491178a4018f09e0e38ad93e01a1616d13)
(k 7 11 0xbc4158bd241b304bc497b7267142c144bd48cb01d22d212de232d7c4a454d5829a3549642c931e220f4290097d5899010a68469590be2222d71090b1a3368293202349645906a852f460925c0eda5216261888d262675c0f2641997d72905271311300d7748b8946715b11ec256a12d091d)))))
(br 148
(br 170
(k 7 12 0x711b0e436a67a6d8381bab6ec1ac942dd029428f4cb8b483081ac9a40d85828b269717fd5b184488d8d203b680b885e690501eed26d2f7d716c348d8283dc1918436db223081b2f353b58a73d41938050df283f7743d03a0cbdc91479236a008154c0f47b08553763cf4f22a83891ab831b5b599d)
(br 171
(k 5 7 0x73064751b404a453ba98a02b22676906068c9488807894ba81f1190123e7c9f1b05)
(br 173
(k 6 9 0xb7baa70be340c9b43c044c829882f8700e622352078bc1ed5c381e1c5861c4d64284b21217966ac6d06d38980e2f0681e356078ee81e34e0a1bea447b78280e0d711129)
(k 8 12 0x73912a40f7dd111e45ecb01e211071ed385e03b48f774910f5640f10883d58b20d83858280d2f01a5e39b680417d382c141c55979b6441a8371e1f204b48da0b4d591300a5a2ce2952592714e2c85828d9221f9138f43eac20d8320698948db220c80e9a378d33a36b2260e60e148680f9a90d41dbc642740ab60ea96935c1930b7934693087a5ee4d0aa32ded62ae0c613d2707a6a349371402e6c1d06059eb0adac80fdb089e749a736d0103))))
(br 108
(br 184
(k 8 13 0x1d82ad2e5abe244444c0a1c3e24c957042906524771e0eccc295328f2c00eac7c502321e2a8ec42360253a34a91334e8da38706419ab0da33baa7291b4193ff9c68cec0c978ad25d417dbd87401810681fd0fdd2ad4e4528bedffc548581b40ce889fd816618e63c0ba106a788783ec19058167205d08161a5255892a936afc802890eeb9c419a30e41f61732018ad1abd0beac935e62548ab05d19b4bdc14dedc5da29cc80c4c988aa8f1b0b5b15)
(k 6 10 0x320648d465b36ac9466d7716e025bba8b62a9247a840b990055405888010304462010bb75b00401391d4620580cc802aade002ab4aaf4da989))
(br 124
(br 168
(k 8 14 0x2f695560e249b356f22cc18014f81fa5eaaf6c1c32ebc0e02163a6f4ac34030043e4c253831070bb769007a28384831070b6d00442992a80204aaedc3c653c6915e021f20aa4eea0781e2f3fb4795405840955906690b1102cd200d25e50611614db199c8da0b7707b75b00097a485f56f283143560f17802aa0e5e863561a1b45e0231af4d195364d0246a04ccc186200a48d631ab79132224d934eeea07a640a6203c1c5e5501196f)
(br 184
(k 8 15 0x345e9e2a478643642039545e13c1c35d417988842f150042a07560340d83b68bcc40c98878840d0c41c5519750770db8add3c8303ad8a8193101c1aea4f9080706a78d2b62b7a0c80c07894ba93e420bd3c2f5b15abdd02fc83864c43c2f03835d4750be7c841b45e0e3b86a78d2b62b4e23cbc3c81e0ea60d074bcc4071a23ddc551b0991357e41d0619310f0053e1b210d27723c42369e1a4e4ee1b5b150b)
(k 7 12 0x236dc362dc251a6216e614f0d184deb20381f2de320320e3305dbb685b0f90645b33b723d84bc040c1936818b68646d1b0701c6b012f126074bcfec1c770db74f26c03830a51997d5bc8330b6d5b1535)))
(br 204
(br 76
(k 7 12 0x2c3f218a26bd32308312f153514c1508a24260d64029794c08ac848153a97a4bc83b249dc0a9a8760a5f460c6bd1e3523c3547a64c72c478282a6a3609b0ac94cf41e8bca6108542c15a4010983a3b8760eea010020fb071b150c4ea110a8770d8ad381b150b0ccec1461896d)
(k 7 11 0x248b24602615089e97f802750a822d717fc497cd1a4c2c8348c690680e0d4f14dce4c348595e7a2f35c340c8680b112f4f0bdce8c141ecf20a46090c22615184ee5989054290b26cec15b4ac4881c64b2039e8260ecbfc55b42496400b0b6ebc4842449887a1db6ba83d02e8dcc5fe5a00db483b6eb83b6d2ff1505a1))
(k 7 11 0x17463259124f40b6d350da02498911292064bd435232f90b26a0bc593fb49895b1063d7b022b2b61d4bde40c4be34ea0f1091828018541d8407a12c8ee17f96c9e77615082d83b08be56624039ca6c5e179d9362f0b056d2b)))))))
(br 195
(br 168
(br 179
(k 7 12 0x57c78936647acc448f062db666a00eb219032980eda5e61883424e5c7805cb11087961d01f2be622fadc0610f2dc5f4d4bc5781fb2dcd838bc2f9ae5be82497e5c78593219a6c2c2ddfd4075232198cb0ed4a8c663d5465846320cb2e9c3fc922741fe06992742c14368bc2ca65187ec6407fcc8b61796be1e032863a03c17bb81ff2f1e160a02d3c42f98f1327)
(br 154
(k 5 10 0xd29705827130297cf92e55066612fb2d1c77659a80a4e5e25c5666610f15)
(br 119
(k 7 14 0x38c17851a91c130ec149c02818d460cda391ab70f2d01396cf0128d179b5b8098d2711030b6a3853dbd48787f811ebe3c2e2fd710e74b60865f3a4e0a15a5c07cea196c4c2f09874c14707af8a80bc68883c110451dc465a3cbc5f08a3832cb0fa711eb311071110747234221e10f2cb65e088ec2f8d270531)
(k 8 11 0xa84f3e0d57d46625e0444e138aa18c81f51889cbfc69209853c451980bef18cdadb688d274d807270072e3683861052097cdcf87d4179c8152e29c3edc60888329fae778192f0e9a80ecb4707af8a8530291b82f20194c5b29b68388a530440a9a5e0444ea702838c98d489f0fa8c4979b2f02b961f51895629c6cfbc81e1521f977a36aa46d04cbe120285adcd815e5936a415d49b414c41caf04d1a12049680a2a1f518c18c21a8468c0923044a702988355f15a91959))))
(br 180
(br 161
(br 117
(k 7 11 0x2a43cc6d5487e87e21916ad68c070ee44074653d96eee26e87d111aaf96a1ae58e94848a2866acee0700c4ee23bbe8da0789c343b35a3050be121dc0e06861ae0a07561fbb2ccb078d01)
(k 7 13 0x4b8640c80879558cc8c39521bc25b2b20648b5221828381801c6c0241fa9eab074565d4b482f35f4680a07034380e1e321660ebe8d0140c4e6580a5a8e32e34195f0287bb86821c8b646402804525fe01e33229ef209465dc05195363207f8a43b050097f9521d9f881505008d88a14ec89c050f194f076d))
(br 163
(k 6 10 0x6a038443c1508bb805fe0a6a322a11b5778a92f0c207882979a8ee91472478e7c1dc351c197687859070b2a81a91c541c9103afb847072ff6d1b)
(br 162
(k 8 12 0x190aa7c6d1b054a40c871071b29c0f0d87fb76dce62b520366a418bdebe742346db819090886d3edeb22dc741e114f86c0f0d81fba1cdf6a47d02c0e360a2aee1a45f360f0fc9523201fe328610c675c746287f81ff3a1c4fc436c5d77d1647717918074f6d0aa2f6b39b2ea69c3b9b47d2f431545f4e21c1fd27191546f5c6bbe8ef1e07f8786c2c14830c87d072f24caf4c83ac8fa0f778d01)
(k 8 15 0x9c8701fd19d7270101fdeb50911987010865e5936922291b41c649cb491349b46d593b86d913b87827052f8087d3507e28f050fc69d1c1782c149e7c5882d7c8e3b8640f95f350779102c64149ca42faa9a4da06596be5e0589c4f17f94232db2df600979868d57c64a4693680087a9ba430f91b4010921afa7aac66447906abe3283590bc0c86f76dc419986a91190d81b96bf530e2a09c190187017c6938081617e8c34daee5a0061c01279f21))))
(br 196
(br 170
(br 192
(k 8 13 0x4f82e8c9f0584869220151cf218948380c4368a9e22ad83d4b6801430ee3a3e808beacb0ee861f21f8eb89b889f038ee9b0b43051e4b611f3e8a87460039686920ccac3bbbd14660e19858033f525e1582c41b2c6c620c70dbcc3a0eb23680f2a81c2427848ed560bdba3142a3291e506ab911141e0e12826e2488a4034636c955603a78297a18839103c1c7903a0e9eab2fa919)
(br 182
(k 8 14 0x488da9725c64a49110d2e52bea064316d2910c6f222d852cb47a1bb88f29066441747bb89b882f43058dc0b1beb92e38a5da44c147921816712d8dda4da11f224e8be60d7129430043ca7a0d572202cab3a7129db190bc1a5b7701a55190082f1905bbcbd1805edd18561fdad84ac855b2c1c6e190fd2c40b839061620e44670419013fb0cd060945c665c3fb0dc348365e9831075b0dea1ddf882c3e45b0372e7c4cf2d978d1b8d48cb310bd2e5618b881fdadb490633970b49)
(br 177
(k 5 9 0x6596771974f5206c666e01cdd654f41aac6644330c817960249)
(k 8 12 0x5953d7d48d8a11820f1710d1901243558cc88993eab538b22f0b02c3355b6465bec65b8a7c590b164c127834bc4355c88cbfa828539736816b204a1a527f919016fa068c9786619aac6644061c0506404013fc8591b0b6f301929132446c0b1b8097980a489246c6d20d645e0788a46405fd5540b07e416fea06d97521a48a98a624a467c3f2cb2f1265c9113aa107312467db4039887e506cb590345306d88a647b6946090d9f06c0d8f0b7747))))
(k 8 15 0x11c474303fd82c50f3100ff0f311080828351d8867c0f9108089835131dc02420061c8d5aade148d5ba38e968190b233af820dc0419437d007c8caa80c780143469686e1327147071786fae12178913b84abd1c19004be3c0c91933ae528623a3e3403a9877538d8925e23b8154d3e40283932af5915e1f2ef96658bc01193bc78798802a18c8a31901cee12af0b126dc7b46a6446979641c2fea19dd5205199b02c0a493f71241f22483e5c42f32485e6e3328d311706c3f207a3c0484313b11))
(br 192
(br 112
(k 7 11 0xa6203e4c4b43c0150c05dd311d04db08b8ee7c1dcd89cb44c3bb08ee261e46c14179e75c3ba8437afba198b6ee19137100ee60cdcc9403d1438eb9cc6c3b19074f08a0e03814cd6ea45454adc4354eb818540d864e22a0381836150b051c426a18189952548bc0c634e0bfc64623e8c44d19431d01)
(br 113
(k 7 10 0x37d48468d32c150c5bd49534e17c68aa0710cbc14043b0435487cc68795305310f014b7139480a62138aa3e97818c4911787f61c0474430ecb40788bcf82f430dc074303011302f0bc1d3c17bb8edcd0c2606c1c7d06f76dc0e812060e2f73a915)
(br 114
(k 6 10 0x6e092b6e201d483ea01024c4dde40d8c40b9b5b0240aa488c26b65632d6c64ad959940f18a68311d092b62b37520086c0f3137070125616c0dc41507d090103a983)
(k 7 11 0x10d1a4901d4c18886360e06158a31504e06020a8c4744fcd8042a27130b4621e861f4046ea34c474310f0470deba794e7d58815bae62b521a0a41118829b81e018080a01376dcdd7315a907d53e24a340446925dcc5e48d028c413cf87d44c015dcc4742d152491151988789b189d85ee0688b529eab01492b6ee2a0261f23ebb8a89b8f0a64d16cdbe8185a0f93101432f))))
(br 184
(br 112
(k 8 11 0x62188e62b520b24e2ae21880f55b15970049b004213fb2f2b04402178ab88ee19970c401d7808b62b534e188623fb2b0447315a91dc660a8ccb8220bc0e4e2ae27617b82a017328415a94f005344501ddc012a454cc159b5b0b0af77039c85a3ba6922ad3b8620e8a02a9f5a07192f0641622934b6ee0c4025fe047bd922d5b079b0c432055c53219910a49e5b7701b9b5b077943)
(br 108
(k 7 11 0x628198a433e0780642362996a062bc3c5461e621084905ee7520b5f562818087f67114e740300d0d46e617a82f5dd388161fe06b62a54816b65496a29430325f25efae628fec72550a45dbc151d8a6e2e715bb51a4182a66cb0b154cb17199d11)
(br 117
(k 8 12 0xc5e4465b062f210919fd89b2d03b9d113102c4e578b4c20602055dc01075182a07809081e010a85a788621d108041dda85b77af0c4025fe2209e7c32139d84eee2a7f686168860cd582c54d73788822312327c3eb0a6e1866c3ea0ec44c43129c16378888f776103010274f2dbb8328f1881a4e762b5209c265a32e6c4e1f5188884e0889c8c042b0c80c09e58889c09d3c5ee865b7711e0d273b1571)
(br 113
(k 7 11 0x152436c82c155500e6e004551b6fa91550c0c54ec886aa05c86376f0b1110613e4d420e00b7d4891246ad1af2508450a0f0737002159106c8a114282a4e0f0743532840a93a1508eba79cc2d088f31a16eea69b822872a82c008c44ee600a69488707954e69e439541e9af203cc4070d9dc572d0c346f3c8f24600f4fbd070363bbd17ab7d48ad3cc88114f07432b)
(k 7 12 0x921e02a860ea6045c5461842b154f184229a2848e271500b9d4885228188a224d85862658a8a49c311680ff734e8aa395e1e861a00c015506f568d537901e578da6c2c5b2b09b5237530714ca92d95c1ac806004360d8040c1711070b284073720ca107a95309a00b9d481505423ae9e4d370d69)))))
(k 8 14 0x81f5590e8da03ac8ff207190161030323a217311a3a0c908438a2205a0eda194886d02c7162c38c80948062d00f14093680206e2b22601cf2cb010bc8f2203dc0653691221e130e8c8130b51ac81d2386c6539916d61030a3c8b6b9922013984d83ac802d2b78a00611695b074590fc89ce80609c069e322f0030e4893b6ebb88b20e86c2c9b5851e741bd7006326d73dd1537))))))
(br 168
(br 124
(k 8 11 0x3206bc8cc9906833010a9c8789f790c8b906054e65c1bb20fb06452a6c65d43c83a663202aa0da6a00844378c4db684e3332062de5f369a8de222e008c42a0a88c3ea9e055fdc461f5a105446110d0f03c139af4a320e8151b36ea03c6405541c00b782abe028748e018f10a0a071708e622354e0a1d9f0cc335b0d53404e42b03802be00a686832199384f1a0c849332701552f)
(br 154
(k 6 8 0x190040c3acc83ec2e0c9843cf40cba80919015508f3e0791c54218b65672557504f1e2dd0cd42755012f)
(br 114
(k 6 8 0x121d86113095b0b61216e6c7ada563c8b67b420448c174c8444c3b53828131b2e05e0a0f311b41d2383c2454479783c2755015f)
(k 8 12 0x1917d182f92b2f85b9b3b6d26c6165afb8c2450bf4a2ff11c22b736da4f81e1883cd4e41a5e823362e1d66d54bc2945c442a1783caaea32860988c279596d42da0145ea6ce4d41a0766d54bc3a8fd89d9617d5474650c2d0be1e2f02a0f95f5519a301011973921c1e32e3444088c85f359f0d170f41a238f4d446a197c052f9fd8865f350f026753507a868d1129ccb8d0f170725c6d04af817a75b26d7a2f81500afafd9a8344d83a7c5c0f2966cd6bd39432f77))))
(br 196
(br 170
(br 192
(k 7 12 0x90d0f3226e80a8e50948380b9f88b6226981e1fd7784ee83d4b680e7a0055449dd2463c6d0e7461a21a8c1ca4656c81e0f52321582c01548392669848cac81900a1826064a68602e201c0b3ec7a8170713430502564090596c4fcd8f48a128ca1d188e19808033e14cc4ef4fac45c1ea4a90081e0119492f)
(br 177
(k 7 11 0xca188e0261243192901c66038cd4b7d843910bea86ee590640f522210ddc1e8b9541c9ec7ac8650719a0ea42c770241666549522e07f5540252322a45c6c373fa86eda0d61a312e16009942f3d1949)
(k 8 13 0x5a8089c5a806440113868884754804a9009c8a94700869785ea1162fa4713869484e29952016d27c351e440114aab98011fb3fc81987292d4022d44c030f221246c7f90a5fd40554fcc0c8996a361646d540d8381b690b374364baa4fcca973190072f10f12d4a5ba6e8db8888b805aa805bcc0ed4c049c2a50c925e2ca454c5f71e833a92f02ddc342f1e6444d8ccbc2db51c1d0d8594748988012f491dc6602c0464a4b117118f)))
(br 178
(k 7 11 0x8c888f272f0bea22012902cb10eafa80e0b25c643c47a03c5dc2f851acf8b822068f48f6d351643cec3d024341486afb81ad21591e2235590a4799103b68011383ce4075a8064465888b8016d09c162fb1b88c78ee911c4a434015a8d34306e59460582964bc4790241c01432d352f31)
(br 175
(k 7 12 0xc41383cc50c1961bba1e0dcbe3c00bc86e54ee83c8832b51f98199701a326d179beb92239a3c79710d06557742f369220d772441a6baa8ca19487a2b1bb624d8b37b960e29536aa8529412beab71e8c9531a2e221dcb31e23954312f7323c23b6b9ee86d290e632aa07c98400888028e55732f4310e2708c89dc1e4fcd556448bc83477432f8d2d)
(k 7 15 0xb6c8fdac464070bec1f2015546c4512bea3c07a5190f1164936e1641c0f90d9f4556cd2a3c666c593b81cfdc0ca49e81a4b20f62fa6271a3c043f71e82928ca359cb113b05907244b2072f10f322072c80f52a63ba8d5203ace58896e1d97886e07cb06e221e8470ff070b5305310f))))
(br 184
(br 170
(br 117
(k 7 13 0x124171e09d0c16e603892562d9cea4d424ba84e3a2180b895201ea69c009c8272ab99c46a4d8645c1d0c239c858352b38a4b7882fdc78e42e02e3c27731a82e6b82e3c0b733fb0d44e3a89d3e5bae29e861e40e9f524785c438040e86a9352d5c56ddc3897b82e035b00752a37397)
(k 8 12 0x22b64538eea486a63c90e1c772a4ec34a71d80e3900de50c0d83a9c77522d437ba3b716d9114e7d0f63f5c3d0f4e4766a1b4cc9b479e819432a4ec1c9c038f69c3d432487a761e4664b2e8e01dbc4761e9c83325970b9900e8a3c867641653a3cf40ec1db445773646403d4858496e8ee6c327a6a3b9e432549c41cef479e888593ba5e7c7b0e2e00d83a1cdb684307036873624bc8c86eb29755))
(br 165
(br 182
(k 7 11 0x2d9b41e86524fec65978f4469abb8de379a8c8073f3308072f154610719a51dcb12f32c9a6f193517f9fda18196f4e8325f21e8ef96658cd287acb2fb9701c2a8ca18cb0376ee831070b46835073ba901c7a01c761f9e5ce8776e5f63571)
(k 7 11 0x71186147d871acf94e8f15eb1e8d1d1a853a354c1c05a99e9527710d1a0f961e621e8f20e2c8430701cedb4a303c54e6f30765979360d4694e03a18ec64f4d43d2a51a0e1e95219076fb0f4a95e97a320e1e2368368c3c1ec68dcbd2366c1c24bc87b266d01d0cd7398765e261a3195575))
(br 163
(k 7 10 0xe30b63cbe44888b891e13cc8080d1b7640d039ef180e16e0f52a3478caaba8113514c3fc6d1eb08866d2b1b4ee378c80d3682ede84590c9b4acbe408ce8ea11164be6de5c8d03ff141ad8819359d110da199d6114c1a0397d8071935b7a90f)
(br 161
(k 8 14 0x137474010fcc8e3a723f60047f41d2389dcc340d3a80b1fb01350270f445ec6c938d67c27397512ef6058dce44c3ba6d0c2708c68ec79783ec793b8865e16bba4346818373f3478880e4e5aa38e8352f10e1c4e1de3d1c4e440d1e40ea61141db40fb10c43239c839e82617320380e2399443072f14d164ee0bcdc6d06a1839688d79059dc8e3c8080b593d2a469afc82c220587fa182f4354c683a99527737c8abd07cb0f)
(br 162
(k 7 12 0x910710d9fe34c847911b04403a467c48b8968378f11dd0b26ea98d06c48cf87d5842209c1cb50c742c8cb220641a6e36866841943072d274443c0649c7a0b992649d0d11af221c18867a720fb0dca90b46832860e1e2a69d1a36a1c88831eac886da12cb8434d4b93a658fea3c6c65548d249c44997234175214e748fb50de73072d432f01)
(k 7 12 0x1a6e06b8807839646f2f3701a5ee31a01a392f770e6aa3b9426f190f07430bcaa0d00e1f4e07954372f8d0008c8519ccd67e6cbddc5ea6d1a0780979b4115365ee61a0730f185351420d0f10d87954641d0c38a34e48d354287135e8e7d1b1e0f4dc37a70650c598d0f086328d558775))))))
(br 192
(br 178
(k 8 12 0x135240ba32f18546da2482a02322480d310ab282c310ad1bb81797aa48b2b66d164a31902db6840b41db47307f98546492f07d2b058be600afdbd9785adf468ea150d32c041ddc750a85e0232865f20ea312f290c20e1897866443d03e76cc23a8c80979039693564dc17a1876da054bc3b3d05476dab60ea5e861d50db40550cbc310b8c22a7a0542415436d5b4f10f403acba82f43151d97f8da36afa8021f228c01432f2d7371)
(br 170
(k 6 11 0x142710163b00e169e2b610c16198f50321746e63c8120e1b4327fe1dd1c9f1b51c76fea120fa0e0b470dc7adb8161901b076d0c84b9eed48551903ecf43e8095243472f49)
(k 8 14 0x761d83231a92f916421be8c8f5240c8321e2ed18d4ee86fa98d03fc2a8c9b45e8654858322197a480ff092a42ca90b43fd0c5917a4a3847ac9b80e2fa9a706437590e2865e15464732fa98d00eb219368f4ec040f43e26e492a7742ce5c691a2e184928601c333a0cdbd49d88886178f20759372d0f29c538eea4be406556a77487372dca654acc68da46978376d2910ce20bd0e35dc8d0028d0737592d75)))
(br 148
(br 170
(k 7 14 0xbdc407bc7a647f94881c5ee29e0d98407b8fec53a12aa451e8e5382e647d02e65ff7142f04cf5c56c0138922261569c0f13073223ac211eb2913f305d223756555846c245843d1e8f3a00dee83d4822d481ec247073cc8b680f2ac881e11070441e55dd190a5190728ce27205c1c3339a92f73)
(k 8 13 0x2f0f0089d1d3aac848ceac8743cac8aa91190103eb3a179643ea3ac2065482f311d008079baaa320c8cc52314d978e9d4025ae605e3d3100e3d31dd0f2651e7338ce654c78aa0d4794ee91ae2ea178322f4346831a9031076d01c664407034bc55478c94ee8e8882f291843d0c27a731eb203c642d189785a616d91036d085c1c5e52148b64d030bac8072f01db647141fe4241ad26d0340c80b681a5e5217862010889db644308b424da3d597113))
(k 3 5 0x202fbae2228d)))))))))
(br 83
(br 202
(br 112
(br 163
(k 8 12 0xe0a078542ff014485fe1081e020e0041e27568459355842ff0392ab26a01ce407294d82958022900fb69b004072729348292203e44aa0e01c9c35842b0ccbfc290a8682ff39184150500b4802520f42158366107595f03647988984427088292747828129b348d8a88e0707d9225202e20383407068280e4a86b08310e654310d805cc1c4f0d27c63b34601d223671cf80e713101c5fe034203d84831b5941)
(br 109
(br 129
(k 7 10 0x113c73e0890a82038adaab504d351cc44298944d92049c0347151b1024e11c546c1c9aca701c146ec48e53c098878360d9581ce39f056dfe4e158811cc48c413af905441c15289b8411b030f01)
(k 7 11 0x9f2f51cd08cc0a456868c0dcf882060846c6204879bd7857818d84a00ebc4a1e020435e373e1343c5262b218b8c8f0d90827190940622a098948011885882061904a026e1e1a0b4042f9080464549845a4e1c8724a508c808781ac08691aad8180200c0b8d442d9c90a7b85f9a10820600a8a78c8d81a96a3804191e46c2d0146da41b16d425a721e079a44539813107))
(br 127
(k 7 11 0x15eb27182a360c3522a1e311541e144949c51730102741150948262521a028afadbe8085b03005446c138ab0c0fd27814523980c18024a224c21202b4ad878050f052a90084b9d466a004a4056a8b43c340fa13107)
(br 199
(k 7 11 0x314d9ed78cc190d04e3987808842087882362a13c9ca939e6cd2b7121a43cc41c309b9c41b818792259007056914b88a8029f210075b01ec24727d5002d213a3b8c48422dc5fe4f121842ff1b072c818a5074c27584621e188993e42274e29e2a07854d401c0584b213922595bd50042a11711341883c1d6ea6242102a2cdb8bfc9e24b71235259150021ec206294109)
(br 82
(k 8 13 0x6c62e21546c1ec2159068c2718885c61086bb81387e862e62a97b815355b002061503e2489314f0726c1e13c1cc436a49f00c6c014480c3c0d8398ac8711303c0c27d6d7c6ea21c4b6d913af8a8070e35f0727010641841d7c9c3e2418b993fb2055c40361274191184b2a92a4d42106b522a00c4af84200c9ce6612c809b801d840624039f43fa362ae201d2219010045346590488fe938ab8852c283ae055c42101ec22a6e054a4157141dd)
(k 6 10 0x68ad481b157102a4e10cf81e9f188540c10cfea8620a49c362ae20a2a542590f18454dc0340e620a0a92262e2138b50d312941))))))
(br 110
(br 148
(k 8 13 0x3495af04f26ca868a126ca9eca15b0b04c82120e1e0d8c45903ee1218ad8384e02a9cc6543c55578b2a102c1d6cd75393809071f738d1e578343e54040ce303416e3410780eaf09c8e0f0d01d4c7a07d80f1f7070b015100d8194c2d8d8583c082d8dacaa83ecc100a9c00434955f2a1477430a8802bf2a008bec2b60e1e2a2bc5b070903c360dc18f433560293fc7ba038f69c06939147a0f41a021b0f9521)
(br 124
(k 8 14 0xc307d816032520ce4aab2448150499c395473824cc0e440926812720a9464439624253c0f56af68427ad8b61206042154f31b188a15b254129e1e7a72801891020f5f154f03c151b03cc4e4408a4046342160185b0189550710415013060ad0bfbaf862037300f2a06c1f62950b6e0c4a16ab510a4a7150deef612056f412abdb10404c483f2a78a23f0841409894d0d01fabe510120e2ad2a36069e0893109074daf)
(br 76
(k 7 11 0x307a92952ff07d82117c2a1e920043c4b2a0a92a30e0c2c04a47dc3d2a87a0a2a87dc251e85afac824814cc541555438098304c92053303911c4493f228f444848ed4606c552554890a41e2a07f5c67e155427e1e07c48360f154901e2a0ce84054450863861e15050b07)
(k 7 13 0x2aafed8071e9557caf039fa7e89157848a98f416a22a82c4c1d7c185341c5fe03a48dd07512bc07a4806a20e9fa7e1c57c6d87f96545042405b793f4550f4aab2092beaa2f53d86160eafdb02f8a9d92554290520231070ba1a300d5082b880b2902a92aa28c880f10828b49f5115456857c0d0de9224a8f28030f0e8842a48a8d09f872a12a83403914193))))
(br 109
(br 102
(k 8 13 0x1c601410a4dde33f13f47300467afb087e35208aa885f51014bd4296b4f2b1ac734346728484f26802110aa85c4147e0a4740094878524208414c229155f0015903d8542be309fa88c207e586cad418ca0c981b0a4040c0118878792d004a53e4247a048f210373a5f0f150a5c602a4d6b1caca840544dc31145dc210d47ea2361484e47912bc4a00f18df2b559344a9f6ed0f6b23c510a8846c293102f731070078c31129353ed06ed0f39a9)
(br 94
(k 6 10 0x2c9fa01ef5e073d0621e1483d1e2a00a88731216b61c87e40784ce42e8450829356b59166441f9054df0384802520c2be2a01510f1f72b)
(k 8 13 0x289b8a2b62d848729a97a250fc9ca841d220185a1e1e54c121f9210b47407bc8245400d080c1e1f9511f79300f71a7a9a855e003120786c554e440f1483f2f526a89da0a804010f49091f72b01248c9a089e0c42a9e6ca8e78240b4da93940118a68010303c02a21593370f4578580e7a53cf01d5ed94d0161376d78310fc9c87dc1c256c4d2982c3f2579fe4727b420269e12027d29e7489e12a20269e4a189c24f1baf03e456f3c7f96f8cb0f2509e120846ccb0f5baf01b310f916b2b59)))
(br 107
(br 114
(br 185
(k 7 12 0x6b62796cde561db748e797101e06210ad48a203b082ae200eb62a51a9350474791ec2061e478c44c4203d1e02a218674a24e9c56dba2a6e0f2922a47988ec60804f2610f47885c6a2be0875c16a729c0f3fb0e5ae07d85c79387651dd0254e3bd941)
(k 7 12 0x3138c3f22d91a3b1e3caa407076bc245117b93c015b390f23c3f224c6ede1bad876be02d7c6e35510f0f3613043f20a912231e016c2d66e8a83b61110f18ed8e3c14782a370f5301d01553fc9b2070f1ac1f11049d1e2247cf8df6b012119))
(k 8 13 0x840f15288384f0717f9584706504a202d3ea45b13ea427eda845f95b5f73907093b603a8464bfe8c0f188065127c846c0f45224420f2d1542d4f86c841683e78217192555ac49769fe418ed86c890296839cafb8188483bb809072a8ff201b21a301556b1903ec194f90809212b407d484c49441d4dbc0f70394c0d9081ddc16f1851e3c10840110dec782a80819c6a21527c01b58069fbd27c275c058d6e908d8c4399ac2c030e60c6e8aa7de81b228b5bc1516a7848df6bab0fa90d))
(br 114
(br 101
(k 7 13 0x6892a46ea201b522a51dd1520654c48c201518d00d934dc3f44de5508694c1555ab14255a32d9d82f809422aaa92112e2b6039fe5dadb5f00e1946c482a0752289b6be0dee80752820054401031881bdd153709)
(br 99
(k 8 13 0x421593518240a844ec0ba3155b2920a2020d83c547dc257f6c65b6c0a8587e4052f879cd183a210880cd3278a8bea3260de6b1f293055121d5782a6a0a8fbaf849582b1a8036108854364c1d86836310ba324c196d8ad7c190dee84a089f0324e020f8901827015102c4e1b1125f4f0f1500612078684e1663520de02060d81e02a23103ee0d83f742454dc5f91a82a3eeaf124760d8c41e12d9030350103005442bc6e041f630878a81f50089c3c6312161f90d53081a24041b15555b)
(k 8 13 0x433e07988557b0e84a21018fb891870fc91203556b01105522207b81e1b4100624060d8545f2080a88149bbd80a058ed7c8346208dc243703c3a210517d445f11144215f1500442288ee441d188442a528326320312923004621537ab17c2b41a31046e12ee1a1064d5237104dd37d30dc018a83ec42008c4a4370f0d0842a292d82a6ea62240602ab5607dd7c5f6ea4dca27eda08beb603c3f2a2188040cab3753cb62a6e12448841b078a81b155506c5b01034979)))
(br 113
(br 102
(k 7 11 0xf22a83c010794bd9b84200949180a14d389ea113c0fb77a1eca42c07928aa0f411081cee8c0eca40c03148780e2fb74a4746f4d8026b0e949085fd3278a8020a4427ec2a21540e02288020f3b91076023114454a5064c07083462f8fc6e4107010fcbe371469e6f419100710edaf842b93704e0231412909)
(k 7 13 0x28cd991124090300546aa5585692090f1f728c521068e460c049540a53d53e42148e8922a1247dd42a2a7263cab403d253e4c0f4881e3ee125613cbf266248247dc3f219aad183842156ac557b4fd2e4dc1d10bb49b52127a43f28553c2a6038853d7254a6c981ac851202aa1f905d186e77489bdc099bdc883460041e7e4883c4256920e8031221a9096f))
(br 103
(k 7 11 0x2361c06de0254c1c2a5ac8e450311c3129109b87eed084dc0e12094840f1a1a144041b108025200aa8a3010fab0a61021bdf358795808aa0f518ac552401912aa288be921e02288529151856929e5b15091f7)
(k 7 11 0x1393c1c05d7886b400a08fc0f1084f7681e31036b29a9062522123063020a8270151910660252055f51e1b2137ab234252b0fb95e1492858250b1d9b77a0f460c50430a38188fc603dc075e1e2a4fcbe099b8157d078c504a40abe88e36139143d36422f9045113c8e2a6f221883c5f208dd529e4d0709))))))))
(br 188
(br 109
(br 102
(br 166
(k 6 10 0x23c6aa3989483f20fea3d1c0427d18bd493e524e8584850383f2426fabdcaa1498182800817041f1028d8193e6a0a69f20ff1b4f9387e78c40988af21488d8731ee3a9)
(br 94
(k 6 8 0x1205f440be8828d10f5f6108e0a07a0d7c541897b83ee9e088c2cb1487af8290b23e88981e08d38290f08af8160f1373)
(k 8 12 0x12984e31d0a42a0979084060b80de43a10904c20301f122101bc8750e3427e8e9e41487f9c429610e84a4d794313004420f0a82a1fe0aaf80f8910855e4313b43c76a40b8a58429533440c278bdfa45ea2a01f2c530184713e98a8b95f06373a2264a00f94030c44ca5350c44b080c2b520a20401028798842028781ea9208731e02064783a620047c43ca4350181b810f1737)))
(br 120
(k 7 11 0xa84c13090a29a28c990c28a6ec8a2562c56d1a009b8e3615109030625200a881771a88a68c078c41c4ad21b944b6121601e520a7186d44091b88e270509d4454470dc0a1e02a61f9)
(k 8 15 0xa67f90628a1ba98364d8b9e87e4e443299280fc9ca850f6416cfdc2543048ac04a1ec8188e2709c3647d10062915d08510315a380a9c887a1ba987e41f907851531fbe795207e78c3b0f435fb3501671a7b8d860e589c361612a987816621f93938c1d190063fa018d78c6c621f90a6860954ce41334755a453158643f2661f421381fd548da38790915878361d91c054e444d0486965878128e063d06c6216658f236a62e0e288adb20f03c031b81c6cf4161f9af)))
(br 107
(k 7 13 0x21a8ce4bfc29c288407b9dc5ce4ff20fb00752aade3b5bd46518c94c0fba9d901ee325308417079cbb8018d9095437184242a1f521a06c1eee1843c210a80c6ea6bcad1bc24211478c2f261085d0c299a552361f90c836175f71fd0322e3487f78054129e3752278c9583f231076c21e10d46ee144d6a46c0f194118400b79260961530016f20a18c9a489a95507)
(br 110
(br 102
(k 6 9 0x16ab394a7290a9da6e519309fa0e27936440594a45440f7370903e604ee49464156881427223a4940911795341d0c27e9ba43987e93c3fc03a842d448309e4d0fd0709a9)
(br 127
(k 6 11 0x4480d5524499ed463252de1f70063b28f182d9280be80a0fe898eca2151b07f4c4ef0086c25310b77a6587d4624a722f68c0192add08123ee0aaa8782d92be83dde1b3bc1125311707)
(k 8 12 0x7dc21c184a6722af04f28d09424f5ba90706e3ee03d7dc00c8898dc915154d78f20c8044c6124805446ea907090f20543f4cd5e54d395e86099187019d15f0861f41c24644c10c122a272201912be29c0c4c040183d48d117dc0dbc0f005f4151b074955000928c868a192bc843253309251a183910fb8a2052aba292de248dc27e7851bda1a92e5ca1b8174c371345fe68b782f49a23b3445c3fccb3442a4e92862a53c0ed487e82751e5090753)))
(br 113
(br 102
(k 8 13 0x6b69bc9220594bd8bd47b3c918526f0261529d30de34209bc441e760b82517290ba30534e0aaf8079d8a584dd1d819a61da78a82876467288ca6038d06b2229519309af20ae59dc6f012e43592bc826825c905be445cb980c68b094c2a03051cc2abe2081c39dc9282101f098210afa1ee5bc314d1329430840f070aa0f07010543e609854a20e4184d0407221c5cc06022eede30e89344c03511a23e60b8441e0e215f2909)
(br 96
(k 7 12 0x49e95cc997f8df7b24aa424aac98160a5540d0d3449285524993017051485293a21d884018283fd1a3ee730e80a1a980994924449278404491155002aa174603caa0e00c1e0eee144260ff30838be13b90d11355a329224a24389c88764101e24422a81d4922088b82b070f037a201554909)
(k 7 12 0x1462982a87268871500a992a18492b2ff14652156ac27c88a425e40900ca50c7dc09024aa125e44900a88a2492954a9c99263ca9934210b918c2496997e49a2884c23a908d253c24ac0497e4cc090273ca90499aad18124261e9a560a454cb03c2e1d0994a6aa87e461cd912150bbc83a0b9283a014d295300c1e1f9294132f72953554a5268bdc7dcd317b81e554de5094307)))
(br 119
(br 102
(k 7 14 0x6211cc4510284c6c0c0dc3f183128d5862151dd180686144dc5103099104a358ccdeac055ac6356bda90ec174607b8163741144260612719041303432928c370dc0c2403431ac4a162e1c85c2281a1c8e277d10a0627238d908212bc2a068605b468c8d13f4862601d484878f2244629a862f5724a4fa30c4456f878265139444914707a7922314d0907)
(k 6 9 0x4843d112a9c885217108946fa98243c091bd0c0c7dc07dc618d915bc4d22a1848190a0da2892488d85d1c029131a86490f5307))
(k 6 9 0x533b41328c88b7ba1214463222441e023129ab27c6203c1c0404c040c06a398c8835aa91c5f0f0102606625286244028e5500262890f05fe0701038d))))))
(br 112
(br 99
(br 76
(k 8 13 0x18418a389ce418cabca6c02c973cf603c621b35a93c8010f0d87662721d82e6d64054021fe0ed7fa426727ee0d8e4449686c43d19b230378600a6cfa618d8c44f70a879c8159f3079831254fa106c622e3440dafaa4551c150f916927c5526a8445a1fa710beb261005c744310021e9e61883ebc9b188b88f2312009a2130a805c4cf009bdd84008d8be6230f3dcb36b218624010306c1b5f15a93509)
(br 121
(k 5 7 0x208868e9b0628e0f10c824e7251d48c2278d50415448366141910354f15a909)
(br 81
(k 7 10 0xa878c80f1503f4704171443fbc02d4904e209942353b2d0a7449c34982729b851f4890ae0a3886029d93cf8513e85879288e6543c43099449c040196868a787aa8c73e9690b5861fba28764e1d87ef4e1e7268804238a42705e91539c05e9034331)
(br 101
(k 7 10 0x324b20a4ec1614804e2126cacafed88e188882a1e06862154f0507207af862014f098928c030a912be00b98760344a7849ad48729b04c28c887a9641361090b39ea303973e50bdda61fa0a806021b04e36629e13520c41e760d85831290081eb2213b68201e2a032988c3d4399504e5a138a8e6627600c6d869b0ba1)
(k 8 13 0x7787d44e0127c0200878a2288595201091d8de181046c032a09510e22a2e13c482a77221d81273d529c0201854146c951c427449502a0a765484a29880c475ba123bc337f6431451a4a9308042409790f374765480282126e8eca49c640aa39423927142362727f8043c011a42739053117c6a1709c010fa1190628e6d8c2121e10f6ce9390c2828909459111e64ed99b2ff)))))
(br 114
(k 7 11 0x10d86b4d8580b394d9fbbb8362783100802f66e9a5b097909c2b0715baf0b1500aa29bd101e6e129584a5b015340cc4488949c250b0101b35d906c629b8504c0a4127244311046ebcc11892a3cfca872090270c0168812e21ad48090d578d5040c15244911880ce424413b7b83)
(br 129
(k 7 11 0x20c37209fb8f239c560c413f70f501a334e01fabe2a1ba886a5f3889856a92dc489e8341090c418a7c0f521d7c64949f2ff1504c2212e88b8be68a0984a15308fa2271304c9f00af84c4a180d84c826a42b64441e32760d82a4131009310da0a283602988360498ec88817d118c280298e89a2150547f4560da0cfa39a2190f22441150822a894709942a91b80a0141512795)
(k 7 13 0xcd19be30c26bddc4128cde5400c2a36d63ca54c6a4774a83195a100463529a086eb518860b1dd08c94aa43b3440216ee688308be0cf81e024f80dce620786227291995250be4102e84a41cd0ca829092240f0d8a858af1b008c40ea60c3400cc4a319290628a4706c63b212938f21e238511b1893801090faf952ff))))
(br 109
(br 137
(k 0 0 0x0)
(br 177
(br 179
(k 6 9 0x6220b140cde9c01bcc685fe370589a792b20c34143c834c40d2982e257c1bc41c2c1f74886ea107532245f6a9b8681f72507dc1c3f9af2b51)
(k 8 13 0xb9fb9baa71534437156f303430a242fa22d0dd4e2b960284c13028dc45a2288a8c87883701a7eea26e81a2744cf5b968a928952be322b820140589cb12441511501406ee8ac05d537504613751d10dc831046fc71a13344e341ce8bfc14b49c130b80a031ba5fe302a88a2dd49d104e0a132d0a282099b85895a4af8a8d85fe1f76c882a91b8495e06c9b5209658cb5b28e7ac84d091f72b03b523c88346be510a25f0ff134bed1a7372a46e3f72798364d03050d31))
(br 127
(k 6 8 0x15088be0815089a21159171908e2a0645c44255780c78390d13dcd6b2d9054cb1738c011fd510b6060fea885d3dc1c04cdc4d05030bd49a5b09eb3365483402136b51af1b)
(br 122
(k 6 9 0x6c088a8231e0382a51911b4527c489bcd062a37b260a3cd10a922b668bc9a24881c5414d1511b47064724dec80a829446c320e6896c0a3734402a24a1520a37154483601519127)
(k 8 12 0xa132f80a134317cf20a82876a4479489e4d68854c4dc32c55a22d271a213105442b233e10d46be3c80e3b5214a884a5f3b934760a623442b46a905c422a41c5414d120a888226368e0b87dc47071348f5e0628672590fb854a38d864620e0d8131b1893d78493e2898826051b1523a2a41d5e0a2083752a206ebcdc9c8f1dc9a622880eaf051b470d04a7ee188950cdf128fb82e478c494340e4942e6211c5dbe360e8a12a6c8f0b8c85fea92a4a37a194d8d8b20d26bb4438331d903)))))
(br 113
(br 100
(k 8 13 0x2094e5807ceb542b9c36f94a68150f726c0402846be22138c5045fd10082ad10089949284acb0486fa681948fb81606b08010d131da9a3b6853675827d2ee1a060fc954063b804521b72344a54c3baa4045f0044ca425bc0a928152553013123b0764a2aaa298242a1e4484c04d7c94561e44450149c17448441b852283a0a8293a989f1886c00be8c436de786128629a8a0fe83b052527030344d2b0042aa654a4402121e1f907)
(br 99
(k 7 11 0xa30ee4c5f1b8482a01115b22268b3d370a568765193144249d4ca93c86ea9ad1523720c28768d272f477b3262085261009b86b5212062f41b4632e3cd7a1b947ae4c8d790dcc22f8de4491a906e3ee02121e1f9)
(br 102
(k 7 11 0xd35689104ca5da9af66e03e69a527b3c918735f32ca26e055a2534e1bd044b7a0543c151705da25216148aa0f413ba31448dd10524a0aa114e0b1d82a35c405014a4290b1cc211132c53a215a71bca31a6e0569d22108082a008549442520887baf8021dc894e0b1d94a0c9826004857c153ba44210107cc420081949b8df619486e13912460c18c886252016f4109)
(k 8 11 0x551f3026ab4205c2c968c1f9122299326a982a8097f9260fcd1928d9914d8d0aab21f7036aa0f1ae1e46acdf0ab564d6f8870fc82aaa6e9eb2489376425e4d9049b26a5514caad9a12847dc09054a2a72306154170b7b1657356156ac00a9936f4557ba902e689480476aa1f9002d21485f3c2e8c3b0a603051ad486a110054d7c2c9a844010337164290341930b2be3b8a41391411dd2268b3c6252518a5222aa444c04dc488883c4e006825a2f88e78c49101a9096f))))
(br 110
(br 127
(k 7 11 0x3583ec72251541f6008a4960c00f185c150b804940113cd82a1f50953602fa1046e06124035bc31506e5f6aacbbc82a216c545c6c168b62a360128cb609831529e6f659a6e5354bfde0296adde8e1a30050c0074784490fd5b250f07)
(k 8 14 0x248dc7dd5e13cb7520e0fbabc43208026e27d48384818c289e79419c8ec071ba90e60aaf876894d17c26a4443721891274f84d658125a0e62038dd4a3906791521226a1838786806bc81b06720692abc09904052099cfc8c3802152fb87214a6c9421e8c8bc84a0a82943d191830f2922f8480528de826a4bd4db0c1e03d4145f68817a4950cbd4d8024a00879b83a99524926cb42446c831f75f1b8a8371242606f22fc180815a31b92201130541b0349d155))
(br 114
(br 101
(k 7 12 0x1b460383d5ba121181b460380ef612bfb6008141a81a88090349124d14480c3b1300d2425c403f45543f228a9afad8ff20368f44063b292f2ab1256c0e84a317dba0f50a21ea16b477794d107a80f6c25040f05ee1218a383c225ec254c1c10426bc18c68363b0520868621b3503a9)
(br 99
(br 137
(k 0 0 0x0)
(br 177
(k 7 14 0x72796193de4c0b06d184fcf0c596721b8fb8480b80c631a490c402a2189bc983ee3933c72161c86d18492b05c3ee390b5b250340086c2d6c2733c6c5b011884d781d9332c7216c9e721685f2cac1b461443acb5f196beb60c69cc20137090e4893506d4de85b144045f20aa4a9390551c6c2ca9530dd524d0d7b)
(k 8 12 0x2fa364d46a917c243d98813360c64c957a8e0949b2623ad83625268688e9b3e81f78504c9c0d54a38d91a689043b0a28939523747310906c1a1f716c5f640c4702e00a8c992a6c3442a01932508f26099b7d06ea97b08f26099b0146e23a8de8da9851010b80217250044f360a9dc3ea4d80be82e0b9445b1500e18051b8b9963923a880ef42d8b80c0151af24c28a7bd986af5b9b1b0b)))
(k 8 13 0x1b06f8c4a1b819469f13a6c02018da0800b456c945141019fb8a30f0dd4c3905c2b5101d7858139184768949bd581637a3104be239b8486bb90e552987e41b878628e12935b20617e4c0137872a4d1009ba9802aa1f98d0dc2508e0f3791062d6521a548360f37530d6021b55ab04c6b0fb9ed7c870fcb95b6823744c76b59ed7d6c1b05402a65504c5b15870c4021e1f908e363100819b8480f7b4f80f5bd10256ceaada855206344a90301554979)))
(br 119
(br 102
(k 8 13 0x43063561baa424d10385d0c442a6beac310da191e1b3e84818171105c0ecc0a86c0c1baa455da228a0fba21b3448262060d85f4683988122e230a01a3c0e3b23c157d290445c0145ca21044ca20503af1b0b1827dd111ec19b2d304541fbe8952cb558a8d80e9103fce2a321aaebca3253147053a2077464b825e82201258f14644050dd522b20a88ec6c911c44305af024860e624e548262f8ad182a8604d05523453cc26155f090f)
(k 6 9 0xdf025bc0e9201fbe251f701bc3239141e120e06036d6910b6926fa1878947dc0dc2914d10a86d1c490480215430f0753))
(k 7 11 0x4881cc436002360092838a40a8d806454c9f092050706a3a0510f44a4c418e1894040150c920e360602f97fa48a8d801e1be86c899112494055476927bc9102924c40490e440aafa48d8a23e81524518d22453515f010f)))))))))
(br 76
(br 188
(br 110
(br 99
(br 82
(br 124
(k 6 9 0x2b96451e8c38b032a889188595417bc58fee0f3c30c5cc373ee981d099206c542cc94581836aa1fa3248945034f)
(k 8 15 0x55b3c3101004c31250a18151f7004cf615c82a110f5e50cb198180d09b81969bc341b16840c05d0ae547160202cc4a406e2c2c1ed08187e78c0b1f44a1f948d88161f9e341b0a88360f0fc83eec232c3c62520c4abd322508f43f203f4e4334f186447d188fb9783629550113099030795412c191462172e00a659600aa862132f196157d0782a361c85cc42f9403c36314d8085d09120786c629b0132401132f0fd49))
(br 72
(k 5 10 0xfdc2e840f55089a8c151451607521d436aa0d8c41e1726c36d11887f8a42a162f49)
(k 8 13 0x545cc7ee2241f169206e2c542cef03f24cb8b2f0fc9161354996d10da4aa81e09a8c9227c59788b49550fc815a30c3aaa2490b4fd0a1388f20ba66e07a45a1d3a9142e59f3278037209e2730f3a127d4c59522f1e87e40098852017d1320261028d85c3ea6c04361f9e30b5100fe858d9f4047d0de8831b171933061e922ad14553d13e31ab1f404bc4c0c09b882f29a302c1e3122ce49e058b82aa417f281731114661e52154911)))
(br 129
(k 7 11 0x2b4bd2a2242aab06005440fd1c8a801d102e273e5e09f1325091449f1513e12261fb0e0aaa825508981404808788260545b880939114124afa01342260a826a4d1490fd03330260204c38018092a9843015579)
(br 109
(k 6 11 0x3fc8c3531e87e4e44a5fe128f43f20b6f066a61f91bc7251a0c942c7dc4f80c4c0bcd80b9b8f0fc83f248f078fe84d87e41e724f331840a496f02c3ef471664b2d5a4fd58d69b39252f)
(k 8 15 0x933250b2d44f898497850cb9563ef060487dc01a1cbbc92e1626c635603ef466880e6c4ccc4d894628618d5d69794826c720083e840de4393d2ff01578c99c39b266b5e4992ac1a98ad250aa0092d0c18581e0fb30d54f65c0183f494bee3441b035583006aa7ade1293ed1a30e4009c9578c40b8ce401809d42b1e172ae1803252a89cd91e0fa06d1013aaa80301189d4e40317ad2f490037901fa0a859299812d0858a60912cc80f049c81e60925038397a9))))
(br 108
(br 122
(k 8 10 0x2e0ff771192a0107ee1eab904b074252a21e4258343058431f705852210be8bb9862505c7f4f205a8ca828089987a81528d5a0c510b9321715330b0c42e512ac55ec079884192da8a4042f51503a90aaea2a8a8551571083310f0a4045699a0c542c41878832930cbc3d41aa80818f2129980b510a9d6b4013af181e0a804960e64810cd061e718a6844187b8d3cc1e9e5061fa23b88a2471485cc8521555d149)
(br 82
(k 8 11 0x32c0c2e2605a894a02d442f139507de8c04154585ea22e54206d10fb8994815b902e84d1055a2860a8fbd1a2c1502e2d449f6893e08b8b44f41705c73a2689c5ecb9268fbc389bb8031d4f57dc6982e6887e1a0c2ddc454d8069f00473a2265e921e807063841b0f33d0aa1e68a0e031c9073d01d341883a1ccb03f240e0ce40f01c448315000e583e1b4c8b8303cf09a2aa28388a4dc30c903076c89a7225837ba9)
(br 98
(k 6 9 0x14612828229206ebcd525510b1ebb8521e8287a92bee1dc4c29b91a2ee09ca829861985802059fa3344d10fd089861303492f)
(k 8 12 0xebea4f456a4978835581bb40897dcf4332f492f53b40183aaea7848c0287e6545c81a497f80042d45cc5f72a895055c97898510b0761728859a2aa1fa004a2171605c2c452418948312903a54bee1c654bc4c3cafb8629b0c6b4bd24b92541492a2069a05572ee1986649d12bc2ac321cafd5139f2f2f5561c9d9c21143354ed8b08a49e801130a92554399442f519c5dc85e92248550528a7c88a2a494cc4407da29320f338b150ba3))))
(br 107
(br 122
(k 5 7 0x4907d8c395248fdcad61a1978008441e92060b6f)
(br 94
(k 7 13 0x2641b8b9a844ed0f27d7dcbfc1f602c31090720b998888ef6a4397702f92555f7070c55a0e4fe41fa078c4d43507e9391e1718b8898178f18e1809249c85c172fb8c70f444a8b82e4a9c989b849c3183aa263338c5f76089b080feb04d44cc1e3d19f05cbee05c4c3c3931072f)
(br 98
(k 6 10 0x61117109cca97f83f913289debc0784236ee24afb8397261028c2050701fa2ee0e4c41e23781c44d10fd492f)
(k 8 13 0x4979da09af01b4f230729e120e0c41e925fe0360130a881103050220a6113951320701ca97dd24b9ed0766645006bee1e64585ea9fa079dc5e5611e020fa9030f1152060d9862c564200ea40f0ba48891809b0ca9dc023d20ebee2f4903d12008188a3311a917dfb425bc1f9078c35697a49dc02f48030504406272a078912750ab8a497f85fe3b8df71492f01e923be9893c6036e211492846aee0c4bc22210113070943))))
(br 109
(br 122
(k 7 9 0x3fc9e4a1029fb94a7f94305c721985c9b39e30353f92bad002758f0fce19782a83072f2ab3100503289980c880151418ea288a316665c8620af32600842c23c8162151052b0022105431f7)
(br 137
(k 0 0 0x0)
(br 127
(k 6 10 0x5288fba68cf1c97a66de0548958b0afa1848331cb0cbc511bc53721a2c2be00585451612115064a07a3e2c547de8c1284a72718051f865e073f7)
(br 117
(k 8 14 0xe924ae5bc334310ccf244cc0cc7fc7dcace1124c2b9e96f8639e65c7842110143130915a394fe44d86860293e75008c44c7dd3451044141149094399be3004013aa4a44398fc305d1e0e98872332709c1db0924d43c48f21056074911133f707dc4d9ca68636a489982b9665a441e03d4e66f8c10cf80439754da441f53a8063f0c1718992ab13c2f964899958d555804d4189c863564fa23041eee3103ccc7dc1aba85d223a85f04172ae14c67c67a299f96330713a3)
(k 6 8 0x1983815a345814263ee066de120cc24114504c13093f713e8a865fe14534510c40fd3313091f703)))))
(br 103
(br 120
(k 7 13 0x997954ed00531913ba982617b7e829150fd14455078a83691078c44cae8eac2b00515e10c243828a8c2151842adfab9132ba305c420a8c644488c414a54d0c308c3a2148a8a130852e300dcbe88415a3435f1b9420042b0f46a221ee49105ed625a3330c4eeed452e5479e0781d2200dcbb40781e63be6ba32b1309)
(br 117
(br 154
(k 6 12 0x22a81e72ea2041e72623a8c41c0998886070c4add5c42d44cc4409881e7d33010306b022381e67d38a8d5b02620f155d475e3d1004ea4085c018f3ae182e26e39f)
(k 7 10 0xa2a63f7344a2371ad220113a30fdca619a7e8c750fcf187ee4d51e187703a44fdc3919a7e8c4eac510047739a30689fcbba44fdc68bbb781895b886233371ac67a29fa3130924431290a402be03a443f70ad1828530182f18a64d0ac0e189bd1d680f18bb8021f518c884509063ca9a0e18862563b8040131d10c41c359fa31343))
(k 4 5 0x10c1c3b426461c2553)))
(br 79
(k 6 7 0x19a7802923b8027549230a41591004ea92a61192226044fe5253407184dc6a0fbf080e220ff892233f92ba3)
(br 178
(k 7 12 0xce33619ae40040c4efa7108cda484dd9136ac04b882a0fdc0c05f4ce44e10567f27ee1ca682271244cd3600a7ebc25dc01114660a8c72cc25fe2e4921ab0f4b7c7130e79a2cb1998404241f707fcd4c348a6f947d08856e2629a0e062ee29370fb9c209025c26b3e04a7f13f924401255ff3307cc313f9d91963139244cc919fab2b13e31c927c628a3307a3)
(k 7 11 0x29cd8af1ccdbb9d24d26c8c1c02f483fe449b0897c4605a307d53e22407360215baa48920b0c4397d1fec733632df4d131af770890abe8e205317705403221d5c422009d42afa92009d4620a81435499fa3ab1a21500c88170ae58042b74babe9922b3107c3))))))))
(br 112
(br 99
(br 176
(k 6 10 0x1841c95a0c74b4e9c1736b2148a2b24a82c14c27ee14754891fdaf85201a10530608b94977b9b5922402310a80226dd711c5842402f4a2417c260c253309ca10b9b0169)
(br 168
(k 7 10 0x6212ee830f639599b10605cdac846008c536b393aa349524f8564425140a84a9b01090024a9b693305f09a9025a42729cc51cb413cf80f330e24f06771502f3830f488080089b8884220b9b61)
(k 7 12 0x1fb964c40ce643c1b0b0106c02260cd1c1e238d8a831290179707e8488ea41b590c4171b71110541fe08ac82a13a12d072663ca280a8b69fa66c09855c40efa66f940fb00d0b4831c90fc8acee8302a31a7023d2760b9b5901ffaa28f2a5cfdc146a9840fb3089cf86c222d0a97301848fdc1b16ac988595f0ee1b097106c3f11dd84711b09a9150b4028d8185a1b310135)))
(br 119
(k 7 12 0x7b0584aaf9f1c4af0502687448907109335a98454622240426059f01371308742472a5c3a0a7efa25e1d8e212792180f5d13f791023cbcfd7809d1831361607a82f44fdc39072123b832b59)
(k 8 11 0x3341802cb8a92fa21782c066c831c422093443d5e4c419813072e05f1c8a9120212665f525784d186df7b9b09793240200f647201944521ebba0aaf6f2009c839d1325ef64241b189dc1ac8d9435780f5218eeb4431d8c97b09d9344e60c130a8125600cc8a238ee9123143d179911b2339f1e4664d8853fb29f62287f9799b06b0fd0887a83f21e63587e42ccdfecdf5684f2f3327c154d8d8110531d9c9192621f90af1b0b9b037867f912263b30635817361f9333995)))
(br 109
(br 137
(k 0 0 0x0)
(br 127
(k 7 11 0xd108e5a7dc60dc5449d11251712689a202a24e1c8d144e585957e89cf1cd82a01d440415088be0823bb8cc99cb1505c42221980c78c330d1d1e9bd90a215cbaf30c1fbbb8cd3dcd600ebe6ce40040ca215cb09f77a6638ef5870645071b02a2d05ea2d3901ef4d636661cbb80689224445a308ae58ee83198258307010f)
(br 122
(k 8 12 0x3541f748e280a8842dd03f14e22a2653e109321e02a20ee3ee9f470dc3c557c168784fa4af857520db88a82a03013512e624b8a81e0217a2c8e17938043713878788024b85fe2f351384e1b8b157101e02420a05cb218ccaf8592b050046218979b8894204b88612f2c9b83ee970474c138fba5e3d41f74b97a8285221094834d9cb65640f1897863223c82a8e294dcba485e910fb8272935525c6010fd00fab592ac7dc17970f151d1)
(br 117
(k 8 11 0x3c3ea1a83cb53093bb91e0fcb150cc3ea23c5c031387e5889829b183962e109380571e580a4e1fa209a440509e08e6050146e1db889938611310b478e7c9b1a24a4e072664f2232c13d127c10219b03067124f1e01867a207116664e1e022bd36ee64bc9221f7ab3241c67e5b25367228ce4648e68c9aee0ac9b92f207804220568c220a2f8dc0ba3566483e980a01167445f028dc378b11ad31)
(k 7 10 0xe07deac549e7241cc4070102a3ee2700998251f757bb816a273d672ca907dcac0f01cc514345275435a92a4b26e1fa41914179b07a3c3703ee5645051b210560a13014dc891a816a44421cdaa4b210cbfd2e67a6d06b21223c4a5fe8a013cfcb592b7103)))))
(br 110
(br 99
(k 7 15 0x7eaa4c49c418c5d481bbd0c494618dcd9b805ab4480a18c4d4a28008143c377a0881e2a4a1f50021e0786c2f7a1392998050be03c64a015cb16b440495f461186a492d1009511aa131215015f0b4143c010ab440a3706055f4368a0024e4a00cef51168de18efd1e39b0b01f9648cf8660222e7c17ef0e4066c8b229a336625e1f9)
(br 103
(k 7 11 0x3f2a900d44550fc80c4c6e548a723ba7189b550100462535614a450c09404095c44cbe129bcdac84bcd808c4a41f7910907dc220fb8a899970fb8283ee91d101b5f388a82ba2aa0fba5c8a00c48d559004c39b97d10349)
(k 8 13 0x310c50eb40dda35a5e3440366390b9b03c0f014f87e4010e6b4c49f344c4033756128095102624bc0041f600cb928584a6f0024b2eaa08b4417078a844aacd85f154480c9404bd2409f447d012f2904b2f522267c890117c540fdd10273e010241fa2b0e0ab4554388a802150514403a2a7226600ba1971f4623ee5202e5c53018fb871afe89a2de26f465d552401cbd48aa00ce4245303d56ad64010a849d1559183)))
(br 108
(br 176
(k 8 12 0x5d4c38bb8487ee590ad1801f1a38bc5f290b25f4e4d9c48359dd230442f0305452a60a8234e0a85d1828bee2caa87e49b3b8a42f3012f13001a32f1c6b2055314602290fdca60a1fbac85a88d551148c3774184829834daa872552bc3ee556f303c629ea5e18944de794d9365e1fb85e622acdea9363171030ef562695a8af200227510a8a494cc6f04812238a9c8625306055554200c436a290a9c81215c39b5349)
(br 168
(k 6 11 0x99782c0393adc792ccd81cf8a9091150613a2c07367e22a62c0666548172c549922c060a6216414330272ea444cb2a89bd5658ccbc774190796330b01)
(br 184
(k 7 11 0x5e768047ee162a82c542f0fc8b2162c84d3e42f2a82c578431008fdca705ac83f20b730025e0085a4ea8763107e45e0b158b164ed1b0f28a2f310925e65a0c661602548a8193e079894e0b0a5258a022b4ef56116ade47b0e684c3d912c1825493baa4cc03125c66c554c030fdc0653430e22a0981d385e034901c067623c844945a8c5433170b11)
(k 7 12 0x52622654c5c94e2cb2250b01510aa1f9011307e50e551158adb4185952079068e92a6058160209b88a60788e8f1b0b498b1511e8607e4375e8f212a4059fda48a9da9931264ec0b17115f))))
(br 114
(br 101
(k 8 12 0x11d962317c4d5251225420380ea6f4d110854a90328ee8620c41cd42a6cc3829d15513207ee8a8a987113003aaa21ad481d5851d51c435d53443631d90300431018a744a11510a985f154483606aa921a83606044420a5f5305554ec44a491268a88350349d500231896885501e8a48221516807a226e20040c61439962d3081c4d4839389581c298084664ff2ed07e4009ca9852e355d15f09)
(br 99
(k 8 15 0x2517cf87228aa412d9030e4bcc7241704e72cf8929c0a621121886cd4ac3c40c4366a561fa01b35232b110625630c25b39ee20613fc3c052f98978c12502a014ff7d07ee72448b42b9e1e018c3cf151b0bcb0137aaf02ad10f1b624e1bd9b672625e0a3824a7d00a5fa28e09aa4e1e28abc150adaaa37a3616ee2f5927261e78b31757857b8e7e184817cfd90442136c26239e07e8447dc303f44911177b1f43b31392f144f639045a2147ac05f4d100f181528e1b8d5e3617361f9)
(k 8 11 0x12e59a2210dc0e6c39002d19b0042205689885f0168e193e27565e0a221370a24af6a634415689bd58d17d08bd97842116886e2a003865e6880495442ddc372883f226dd34406771ac373e00452a6088040ad12f31186a60daacdd5806d1006cf3dcd898d15126c3f226be10e5501b58062a87ebdcd9b8482a4caf8e20a4de8831d14f978d19b5507d4021b1aa714d6798802110c5c6afd100baa711b9b034979)))
(br 103
(br 117
(k 8 11 0x5153268e60fa8044e8c51099fbb7403c55dc38b45dc040063dde7c3f2148040a1481402d1a331ab06252008c644d11b8e226ee188d1312906e2a6898bb8e218cf827a203461218868b886a0a63220d15fc931290d17d078a822088e3a2be1a84414c5dc0318625a25181c3107bb8282a530fb81da29f045a262be028603cada21f508f1ee39f23c01e8be8066a89e6d527cafe887808535f00ebe1511078042b388d52b4f87dce2be0a489dc020d5f43beaa39221f71ffc9f26abede603d13149)
(k 7 10 0x12514008c524ac10c142657da24815ab0550e1c0d8a8c312c180aad1862124c4ac150d88728c3dac4a02662a8a5da8a12418c4521aa0a5f01036e20091c1ebe2a1082a212e4c7a47d6a81e8a4a9803dc277c7dc4507092135e042920541e21492b0541e21431f75377))
(br 154
(k 6 9 0x13898867c6203d7c270501f2fa5f01226e26a2a6a814a33e9a97c042738831710c41d7c0b8c4ac31070040cd4443e83cad316f303c629ea0c44442578d5f4213eea83ea317103d1)
(br 184
(k 7 11 0x15008c43314c2ae27d9104c3900462154f0c47f43108f7a988f3e8c70c267eeee009de2b15004629a0e3478468cd805846101c02222615dc87f2353f703fa4f1fb9a80e22122667e2b51c7441da788ee3b3fb612b15a3)
(k 7 10 0x220898406249b1887ee270766c62523e80e88713b8a84428e469dc661016c20766c634653a26e024043f718947221880835231fb94e88d121c042430c7fc26e41fe36c243f15ab44ac2930c04d68c543128c317177062e20222be0fa9473e3472ca42717c6a2a13e88be354491ee222ee0189f155f0d42a1130c484e7dd10113))))))))))
(br 107
(br 94
(k 8 12 0x768dc5c31110dc0e1e0b865badee082e37cdc781f608839882e37aa8de07351b114661b3080f961f52088921e0de232e048d4225fe2e05c441e420ec2edeaa0250c6f05f2f3c1c64e305542debab8f042113c0a49851913d2a4f80c78ea1d23c14921aa3c194f8fd809884f2b13c1c6e0092464e3d10f2f1531a0442b52a1bd0e66fa90927c0aed3b1bd4208cba482a038281e07d881e2692e3435f7)
(br 100
(k 7 11 0x298ff9cc3a27984ea0c53cbc2aa9b7828610950817613703c741b07805c6f2044065fe0b2a38c0c1e210865c089883cbc27cd9ec563783fe5f1844d3c241ddc152e49e460d07106c1e420e9e1082c06116f09a905feea00eaa36098b8befc60980f621e1e213d4c4f0906cea5fee23792e6f751149)
(br 98
(k 6 10 0x5c4e5495e917a81ee772303a0fc804c2a237951440f10e8bbbb424378ac1c0f2fbcb9c60f2f49)
(br 102
(k 6 10 0x1dc5f92880f70fd67a874c0f739ba572036f3719e2b7776918379502c0eee37f6848bf2ab2874ca117a97b8310f327c3c41fa0b0244414c5c6c85bc9f1ecbdcbd2b4fa9)
(k 8 12 0xc74ca9b80f4fd49768ada9530ede50935a9fa0194c1e6eda94f15253abb913e03a92f5231dbba1dddb1f23beef286bafb17c3cc16032d6be43423b8a25f711a482fda9fa3bbb4dc4527a83cc0f20844079e0c97a836313902e191110b5d48484f02108d497ab791811839c65e9e079b2c32de1217a83a9783d2424bfcac29f4942b9a90f603d25e6e48c0ffb646fdd491bea4bd437b44a2ee0b86f3917c4c3c1b2fbf1a483957aaf4c0f3044079e01864bd431396fa90997)))))
(br 109
(br 137
(k 0 0 0x0)
(br 127
(k 6 10 0x32c5c32128eca2034df3e378cb2c5f040b8572c031e034641de5e083257b58cc043c1f705e9a861c872174d6f0523ee2fa32641e170d1922e390731)
(br 122
(k 7 11 0xea938d17ea42b03ccc390749011495f0136e5f087441085e4cbfe35e40aa26a417a5cac3907498b00c811e5b2071cd885f5a621c8627507108b9b862011d47585235620be88787882e1b00a2c0dbac2b88750f05c64191b2109f6e078842ebe034ad2e374d17f8882881310d80eea0100a620cccb8c81016fb06c02750f102e321b2151)
(br 117
(k 7 10 0x10ba8a20304bc68575c148833013ac783985478519c8fda3c046581e147424aa4d4490fd135c449a32c4390711813101e2358ee8f2c19b580807b1759ac725199ba8b1810cbb181a3310f)
(k 8 13 0x18a29dc14ba80e620284c5c6422c0551211b042a203626f2659b81fa215109026f2659b842a21a5e614534194f90262108d848171886ddc07190d8500fb8e41e04c479658a21fa71014445c420bfdc45111ede0a42368a1146636311c43b1106c8467640c1886d14006341b1379032026e0dc584996012a34f07192bddc2041c31aba31f72b00e75451149b960fbaa44d43770290180885e5b2658a4010907190d0f)))))
(br 108
(br 124
(k 6 11 0x66228cc9a22618e41a5e057040a99c782a217d32c3c15192ac04a68398858461504c38171113312148798804e18341dd45115532241e210bd5720472c25bc0d512e4e3097303)
(br 154
(k 7 11 0x121901c369f0fdc290b9a21e12ee2b424640c14a68628f0784829a3048c858037903c2e7507364663a8621b3a9c839323979b111f320c949d6b4039e66c0b33e353102627500a7c7527c754dbdc7e19723f72ad4a1255d181e4d8081262754d392f)
(br 94
(k 5 9 0x32049e556148c866148c86878bef0e14852321607f8a24098da824330cc32311f7292f)
(k 8 13 0xb0c81fb82818ab7d10a982ddc730a852061081c52a610eef565f73f70f514c1e1f90de0652a987e415da460c84c0b5123c4206c0d0e0be31f442111782c81108090e0f0882f8cd126b889bb90a2f43942060c8c42c0f17dc4568bb818bc07bb8f617310b2841a322652120243c161f9034753ca98280297818fdc1a05c434a15531bc9a07a1c22be689bcb94d130977032ea01688fdc2a008c40c155f21c01030f662190b132943))))
(br 113
(br 100
(br 99
(k 7 12 0x4f37a983546074895f4f00dbc241495954550185223d69f4d1149a1a84aa45f3e948aa4697c7ec031f70104a93d311835462a94c069a0a9f209526a60d51862294d0c41d8924848aa1f933c9a5e0d33b108aa6152497d0903034eb19a79787e6b4a303ee24a8dd26a5e3a8fa52aa9a028044f0046a9a521a089542a9492784a33b9847d07a49a8f261010913)
(k 7 10 0x108687d088844cbc58822265ef60693609bdb78581e550deaa1080c374c04b783427a9424bf0c3780212aa04978212908406021a26f20fc82c1a018a42f3b4fb07dc1a0a9d4527e6410ec2a148ed3ecbec40a49482030d034d127d180f0314a6978999814818fb8521a148ea76212fad))
(br 102
(k 7 11 0x59483f21ea569a62787abc95a07a803010b2976bd9b8ad77769181ea6107dc2f726f282a44071ecd628e7d694bb64c1bc685215078e6221ea6c8cef4ad1989e56a13b0a40b94e59bc2e8cd10614f26e7838420dee9f9e0eee3cb655b2239b440f54d0dd7c035109e6fcf03d40f5e54d132909)
(br 96
(k 7 12 0x53137a5ed2402ded35db52364f29224aa535da5ea5c80692ed02d3405548d692a7265e8ec9224979b2cf14aa1497b0ba30bd424affb58212900d2764010a25261045273c1c9154a7c889289243ee0e9f09f7b224bcb59521795525eec40840602a23dd480daaba8557901132ea038b88a4e285205b645f794909fa5eee910069e0183cd42e00aa9ca2b1f7071309)
(k 7 11 0x90032249530129e0aa0f2f5492ff2b0290924aa84f092497d1800898066e126789e66e50142f3849a0653e51f7931269e23493265fe15249933ca79183b24c9a68492ff0bfeeb13dec4279e9e006a22f898ffae47dc24ac33014523ee0ec02051b8fb9780a131b8658b89e7852a93355a307))))
(br 103
(br 117
(k 7 11 0x2349aa427a989e56228cc347714a44fdd461ea2048129314f80c41d22574a021fb8949e1af449f456f77092948a19928ea010f48992394f88ac58131ab01e078abb87d403a440c1d890fa0f3329011ac4aea47cf8faa30f79238a8f448b8622d692229008998a18a3d10d181317d718621e0cd0c0f18958fa0f0d4c4fdc04294e4ac2795b891e0f8d15744e39f7549)
(br 119
(k 8 13 0x218268d091aa616886c1d2401c8cac433f7091513f713d0c13125bafa1b6581e1b456f09030867ee10c7dc4565885bc261c1580271d5a18fb9ca6787dc09392b0750abe8c4378638d3c3d0c1c03c1d24d103c2e218d0919e450710a1b7a98be0453c4c0310a89a24f00d47745105c1e216f07a807a71a1f4621b718184421870786b2107a2d5839b9394228707b5b3ce567a28483e65880bc627b444c0c3e86c0c6b87079088a33c129eab0f07430d)
(k 7 11 0x2f84ca200cfdc45198694f741324544870191684079d4a403013704ca35f2b090053444ca3ca7ee4f82605312b2441e6676862528b562243ca6768a2030e038d0625645053a507014885331006628a332943)))
(br 102
(br 119
(br 91
(k 7 13 0xc1be30519be33a89b3aa79163c757d18978062b4265e860928c88013a9163c153a915f440e898948ea3aa7df43e84604c403718d839c6754793e4fb5be88522818d9083611a28810d8380ba29f23af188609130f)
(k 7 11 0x213707a99e10a2d78109bcd867537a0ba441b188428b5f5a32f3d725481ebca9a395349ed6208360f031f4360f214503d410c3cf8cb2f109b83703d5478c0f5508981bb471e59342e6c26f29a630d7fd3c9b9e0e121fec725e1f307cc84031f4bc1e0b33031390167c02062286c1e435e1142b578243d3c1487a6c62188f98ea9b2fb86c090f5ff4d0743))
(k 7 11 0x65812a332c9a173635d6862cb0fc9a23f7658023e94e1853c66889cd9522b4c4a516ac00a180143290042b1bb44a68c71bad499866450fb86131d40ea180a7f8e6c3f232c3a2f94604a451e58081e81053107))
(br 178
(k 7 12 0x13e04af9cc5fe3b8029f9b18da85fe278bff25841197ce69e6f0729fd927eac0e5fe8a3a4bfc7513c568c3508802067ee6603ee56709ad18ee120861c060ce8cd4fdf4447a4491330ec420fc5a2fa8f039b010faa7c2ff049a252689c4d5d40f1c4926a3dc78f61d29314d)
(br 79
(k 5 7 0xa61add4d10e5d43a629a0fc8c514391d4943f29133)
(br 189
(k 6 10 0x26c04ea1f94f8381e6b00d122168cdbb93e4fbad48020cdf5d4a44d8cc048f9f022669f7549)
(k 8 12 0x57bcc101870841d8280c783f27717c1fb9982808783f60bfc140401890a88452fa234faee29304297d1de3c15d4609d414892129a5331771d452189d5245198c8ec8ea1f903a9e6483cbee72620e2482d463a804943f2913302c27e486272ee3a852013a9284951808787e522663a87e43931079ffb117fc720b1f416f626d4aa63de48463f751a293e689893eea9b56004212496252eafa0e822a3813107c3)))))))))))))

set_option maxHeartbeats 0 in
theorem closed1 : ClosedState (140 - 6) 279 (0x40002112000000000000000000000000000000, 0x101286001020000000000000000000000000000000) :=
  (br 155
(br 102
(br 104
(br 166
(k 6 9 0x17a7a0bcf57fc0bcf44115333bb587e469a8e8625f81d1d0f9626cef3210a7b5b7e234cc12999323e757221997866230727)
(k 8 14 0x1304cd4133f04e249b15b269b3d038216b6590a4f560a30a35161323c41f265c9a091e208e8dcfc265c98295617fcf47ec4d9e84356d61fcd40bed0a4b56070503e756ad3ba093855ab038895503cde5a7eb82ad69dc66d60f88c7f44a9938ad1f048e81213024a68229ae41423099f97b83e0701c1ffaad6cd8216b65867ad3b93d5a7ce956070144e04c7c89233fe101cc40f9d583e60e2a8215525ad9b4d26d9677062d62ae597e0f9aa93d587e9b332ac0f3092fc1f355ad3d6f))
(br 97
(k 7 12 0x9956d59e49b19c0b6e07c8e4bdc9a667701cf22b9982e07770cfde790bc2f9b0bd5ccc17775ff1fb0a755ad0bde40a2670fd9b2f330a72387e423e62eeed67587ccbfad03e7360e04ca3224895c59d09fedf83fd91072098f987ecd979980eee4e72a341267234cef25395b7e28e6cbcccee1befa0fd0bc866c1c74772b4ee0fc0d0fbe3921038ad9b0fda55433bfcb)
(br 90
(k 8 14 0x37b9988acd27d4ce6ccb229963bb2c3d40f3608d416f70387e802abfa275f30f93fd105bdc3d4cedc695c8614ff6db2e6c3f87eb6ccc6117445310ba1f207ab0cda080b87c8cec33631154fcc133938987efe0e96a07cb23d222127153ff5f029c3ab038ab77b90e427ab36f2da43bd5a280f503bbcda784611b0821558d1d4435d10c59ca1781cd6248b7087fa4e3f188420fd9b7f04e7fa1ff086b793107faeb3ff038aa2f5ff9b134d)
(br 174
(k 8 14 0x22a6c9a1e87abe63f61e9e4eed60b48a7a3a0ab568a9bcb12e9a6f0bd440f51da343b9281c5edf6bf21353c0a97ab9c9ebf626879eb825330bde6c19a9f38bf422b427369e0994d35c415c3cc4c0799e9186a67138c48d570666b357299cf54c3f4509e934e53393c0dfa5349e26438acd90f586ad51970a619b4fc6dc5f02968214d06a1f237e90fc6e44827d74e93c4d4853f0f94f0de7a359ed343cc4cb728d7c542f03f5aea39b03a5e1781c6cf48c0283cc350fd6fb108ad3dbf53e1)
(k 7 10 0x10c13ab1d8821889885ac7706cf4791eaff81b3d6b1fb021779b34e58c32fd236b43db11f50a263a1557f5a4dab4f428cbd14210bcd895e45d1348a52108a5ac4ce697404d7c869c9cbfcbab03899114a4d756070d46fe10fd9ac17a28ebc88a55cb15a5ff1fb021ada72ade5acad1d3ddf67)))))
(br 117
(br 95
(k 8 12 0xfdd33d224fe3fe981226de056fcdb1ff4c267b466d5b1bd7e0e425b59407e9937f46578a18130ad1b6a58d35b2e5441ee2827a51e8574d4c352442e5ee4485c6ab61eb784dd84f711852230557ecd4290557edfc1b2e9c87e1517790758b3396e5bc29fc9a85b1534edc5bafde283bb7857f020e7e9db9c85f9b0a8bb689ee2ec285214c285ea35ada957ecd40d6df4c0714ad85b5fbc5035b7d32d966df0afe0a82f55b3f17bf1f)
(br 103
(k 8 11 0xcf6f2681e7461af843a8aa8e7fa1fd9dad4c7c4582a6a3e2d81ea3f9559dad4e4c1ad3e4ccf6f172de22d9d3e8cb74d2d04b6b2dc9a8c14b580553a51f0fe4b3fd0ea7e2dbf99e94c9538ce52d69a2e0e852a7c989b460ba8b4622c9efb38a3451bf3dfc37a6a5861b3a7a8c3700e365d350d68e27ec580c5d35676f650141dcf0bec5207e9aa699e4d6b0fe2bedc4bf20aa62fc83f5369489037160321188a6e123a2cb7355d651f23)
(k 7 11 0x7f9316dd8338b4a40ce52bfe47ba05fb23a7a5274302dd3d28a48e5eaca51483a1fc7e96140ff9227f27ef148ce5ded84cda3a5a07cfbc5207c7fcb74a2e0bf29b4a9b230724cc50b82629bf8c2ce4611a4e969c29e28ce7f2d0b8ca09ad919274a0b814c9dfdbc8fafbc2ed88febb2d0b6656f218357f338fe676ffa3231d3d)))
(br 105
(br 122
(k 8 11 0x1084282032ad44608f932960aa96ec4b2ab387f2952e5d76509127f551f0cbc219de4539edf8a4a1e47afe005a51f796717082528f79d2c3fad83f95b4b6900fd9d2d882054fabbb16e5f1ff27a1833b2f0852155059f3c33d69eb7968b6274d3857f33d95bc1ca585174a5d083fecf03d6856db4ad39c0fd2db9c9e942a00a41d3e73dbb1745b4b264528e1ac283e60f997e73ec893fa3c45d353fd271225f1fd6c9c0f51fd6c449fca44ffa76f4a123a68237916b61a89d6fa6ff9e151f33)
(br 90
(k 7 10 0x1fc9c538b97a2fcd6b346b91853f330b3cf27694cc489981a58ad21018a5b3224bac5e1250840fd41195fc07263cab47f33d28baa827b285c1ccf11e4e0ecbd4556c02938557c7f4c81eabd5b0bf74a678ff4b3214b43827f85d3b7336d)
(k 7 10 0x3389f085689f0ddaa9b4ad34de57619e26156d2b99a58bb850b6c2bb2edfca506eb59c5c8b085de5f7f01d5f20aab3968be515d90a075b333d12c55aa8aa977219cf43d4b1702f75f0fe41fab6965a22caf72150fc17670393026b65295c3f40fd019e81501adb685cc98da572740d6c7fc032487e9b6ade74b3369)))
(br 99
(br 112
(k 6 10 0x4f651a79e96709ce9365010944947ff3d2d76a60266619b3ad99576122b4641d6504f5f30ea9aee9467a953c1ff5f26d6c5c0bf796c272d88f30ff5074e66dc5097d87f447175f331f)
(br 107
(k 7 11 0x6619d54b403066ce3392d775e7ba338ff976b62e2ec33e7b796976662f98412f969764b851d93531be4b2d8b87f33aa968ce8c338fea2c44a784effde74ae90a2701908338fea2dfdc753389e3ce64098e88921486b475826b4746c098eae94e1d675519cbe33bbcef2faf9ee8ad1b2b7bc7fc51a7f86c5abb5b1723)
(k 7 13 0x5ee4f13c7ce16f4b8484b3849746329757005e123197c2099b0497f174d10c0b9f92c240b44f3e8c1d1fc77e59f8b8f8c82d3d848a54d8b8f83ef0c4804c7f44a4f1217ef00fd179b1fb38e13f2123bb551bc9a1f2dc625710cde1c36e46331f066de1faf3dd0ce4b4308c7c7fc552652c746411f082e6791bf8cf2307fc5d2e5c7799ca20f1a50cdc228d2938541731bb53)))
(br 129
(k 7 13 0xfc3f61c1289ab807ebfd6a9ad817614ff42b0e04d1c3612be8135d8557650273f114c07ba7faa501426ae2976c2752a6caf5bce961fc2a170be4e02906dc0fd3f858716e7fa02d285f5b15531f336900a92a9d58e7378487c255887ce70fd28554cceec850b804d1a5998121fc3f482a6de12d770a224a296bb215fccc813f8b88b1b22c14537f2de73d)
(br 108
(k 8 12 0x10d69e5540308f1e52298150503990b799891375a422ede57554531e61c531fd5ca40a99d4d0f32448ce298284c840d7c23ef2baab8a4a2254c3d138ad4b0e4f61c3f032100ca470842a6fe019f8ba19c7abbe1299080c14074fd143fbb012be2587d771f3625aec2f1025856cf625548c6b0d8421f894734e0f9f7cd856aacde58f69b7721ccf0966c17c4f54067eaa5709407ebfa683fd19dad4a0a3ea6f21bcada34d8bb0ccda58f982ad6a59c8813f8367f0e031fca36757df3d17)
(k 7 11 0x7082e0853ec8cfc1f1121fa47361c82e3e64c8a6ac1d6505b6e0be78217d274422e7ef2322eb14212ec74216719c1d33a9bf96809d38f99e406e9c26b45c1d5680f1172e8ca3a1fc5cbb0a3e616e6a16afbf91f121fa0e80ace060480f8879ef8d8fe5a029fccea630d941f86f7c27c3adbb21233d)))))))
(br 147
(br 149
(br 169
(k 6 9 0x5f8bb0d5285bc503c5ce66ac11cb8ca11d2df8ce1af20195c04d592ecf1f49e280512dbbe81fa5733844d570d3f5)
(k 8 11 0x118363c06ab86c3f5271fb3863991f86dccbf4c85a1fab9818de2d0fd5cc645fd2823dd297666432b65bc7ea3207ea7ea5730b6dc0d04ec3f1cc1a233b08c1ac65f8fd4410fd5ec9cbf1fac687ea325a3a09cec2fc9f9d9c24db8debf27992dccefa024098d1d0d206ce5a09f9c048ebd876992dc3f5452043736ce061b121f8ce33cfd634439262c5f969042d896727e70733f6f1cc1d2d3f5190140d19dcc65233f0321))
(br 158
(br 113
(k 7 11 0x1304d1e79cae7385769e86109c63a5ca8c17c77ac3d1f333f64252c09bb3a40a57fa4e14fa301fe0a218ea9bfb783b2c474268629cf59e04d7f85bc5c93c89094333c2f89f0b7a685704a18aecf4b693f5)
(br 107
(br 99
(k 7 10 0x6e630c7de1bd387829fbc1426fe07c563dec62e0fe2fde0788e57e4e1b3b18c5f078fe6317ef1773a0297e2c437f10d8c6c20b794e8d1d826742306826dc10cbedfd7c9c7453518d95329c250c6f15a3627a3bf09e862dd18dfcf01d2fb2704c6d944f9b6f2367)
(k 7 13 0x3a6718c1ffaf9cc35d6b8dbd9c53b382f20b3bf83c7f3194ece421ff8cec20b78416fb719d7c749f9c0998d1a2e068717327a182475ec0e9169d1b3f500ade02938a741162de0a36ce06046fece0f19c671b19fbc5c3f506846fe0ffc345cd684c5f1c849de27236fa72137))
(k 7 11 0x420e038dc31c680c6fc21e21b90cda1faaecda7fa0dc06de6de1b7076038ec683a44b381ab8ce33d3b64e32ec5f6d071d15bce04839fa938de0d0061b4e03ec8ca8d195ec65031b41c74f20695d8e93f3807ad68ebd8426c8b9b860f28c69e866d3ac04a7a19eeec1fbe6c1bd946f04e8f3c2769bfcb)))
(br 152
(k 7 15 0x4483a761b41c5c0c75a5e1a97139ecba076b5b2790302f36868e9e41c1d448ec398e818019fa91aeb28d81d170e6a53b1ec3f1a55a86c5e3411c483f50d036ce46760d8a6354983e7bc5c1c0358474670b846278b98e8d818a306918f23f5b501a7ea36ba7a28c5c030d10d460dbf05dce14c5c1c072f960765d931fcc62e0e05d0c0ba1a684b73693f519)
(k 7 11 0x3787f2910efe8910e2842e64a03e7e523981c982599c0dbc07d8c5b8e9483dd8291f0063eca2dca6ec7b7e0396e6f0397230fe521087c694da59366f9eb381868c61f8b38bb318ca943c410c1c072e378e16cb78f8ccd81a6f18c1d67073d03d3f10241a1f9b0703c40c97134120482649e11f6f193f17))))
(br 159
(br 152
(br 111
(k 7 12 0x5e5fa3251d667e2455d02ada0d0701c4301e2065dab451c48717ae80dd70d4e6dee0666ea0bd744091d140c4d07310e60e973b4198384a1840d591e66062f4cc1c35dc15626671dba81e6825334b8e62fc8448c391d8730f07094319)
(k 7 15 0x761e1cc0c4c0c838e86bab03b34046730f117071925f2c0c57401b7b6e9d75030cd5b2c8365823171907e1670ee3301a335ff1d462d756ba128c8194d073330d26f58532f70353c134de1077f00199b4c88bc03bf00e5cbf4b9b41d6c7f023752ffbccceeba034440d0ccec1f86d5ba8195617191342306466e7460e2e64ff330d0763))
(br 161
(br 117
(k 6 10 0x1ed5e05e67d00d76ce041d3dacd928e8a206cc42c9791354a2181e27b40b98f2975b45ab00d7b4d16f3c05d350c171fa507)
(br 102
(k 7 13 0x1e409818deac0e5581c006d39622b5d581f7d9c55ae81dfc1cacdac2d5a60c8a3ea048e0f15ab5d581c00a0637ab69cb00fdb26d78dd3983176ac0160402b9c5ed9341ddc7c3d97435b48476b3f37ab32cc965bd83dd80e41d37242383eaddc6f3018c3ab476b0070200dceac6f36483c039147453f5)
(k 7 10 0x97064fd408e5eacf20d41e1e23257adf64eb79c08463f116a39faa285d84839d2dd8647c1db40dc7dcc5a7908c3cacdcc01d59185c14173f971063e074644f186e63f77265d9687f33828ce7f5d9a8791f3f170753)))
(br 170
(k 8 13 0x990ec6d06af82fa5355d7683e2041f8ad828fb694cbb0957a7ea1a0e0eccd56298385d86d597603575da3e663683dac183f500c76f79aa7eb803ab00cec03c58d7bc42b62e9160a3f8ecd6dc204d5740a1a9020676e6ea0a61ed90707612873f51901cccc7db40cdcc7d4c1c1f0485b14714e64a1753971b21cccdb47c398185f336d093f5114fe229da398181cccfd4530e606ed4500e0f573331f012ab5d073330907bb0d77007dd83a98f65d838731f030dcb)
(br 173
(br 134
(k 0 0 0x0)
(br 188
(k 7 11 0x731cec41d32399b8dd370f0b1330701a666e5e32cde1ccb0de67facf03e64bf19d8838e1ab0cc1c640fdf8e64d0d0e63e0e6ea63b9bc1dc7aa2edc1f1223e660def6e3e5bf086c28ce4e8496f907dbd89620e126de0419217d019b78486e1a7ea0cd969232c0f0ace0be6c4b117c8984a41dd3b1f7303)
(br 206
(k 7 10 0xd424461f7088866712ad4a24c441f119a99ae81a6e5e498120c8f9983406998827ea470e2d8224101c147cc600f185ab5d2ecdc3b8cc7c1d5f81a67760e7fa0d5fc5d1779c070cbfa83e26e0bc2a6398460d631c74a8203b0d11f0b38767ea3b88c0391d29967fa429cca50ff3b1f3503)
(k 7 9 0x5e17d890217b3ae90e2f3707c339997a1c070e60e5e318fd61cd70d6740ecd47dcc0e957d45b05e0e3e369fa87ea3b558398fb683e1aa69783d280d0301cdc6f3188808eac19076703350670646f16a75614fbc53670705e10f1))))
(k 7 11 0x9705d0e4b8181bc21e212e46065f80f10f0725e954c45dd9fcce01f086db8e6870063e972ec1d4c5d839067f370cee6061a7f9616e079629845a7868190553b77f0ee1e220ceea76f7633dda5e191b4c103773f52d1b4195316e821d0cbb61c086ddda220de7ea9709298263e108de731317c47667510d3f03cd)))))
(br 163
(br 99
(br 158
(k 8 13 0x1a0645d7e02474e6740d03506ecbf0b815f74f45fbc0643c7ac911b0645d7fb205d5c03412442e0a05d5c731113af8e85b173367039e75d8734f43532ed34131197ee61cd5d3e8c391986b183919d183d1d1997817fbcf4ee2ebf034cd1c2ff3834e623110e6c611828781fe7190bde3993b18e79d08c1397b87fb782813df9f485f93b787fafa9bf83d230bd3472b688227afa188217afb784809330d3f5)
(br 161
(k 6 8 0xa62f368f86d1f01d5341850a65fa32a947cc939739307b87a6dcd8730ee4a680bfbfae6cbb1776c9aee3e0f5741dc9390d)
(br 173
(k 7 14 0xc8f93606c8803a1069084112bb87f587a07b88ddc2f44b360be6c7c341e8bfbc718949c1e3d7723eb81364774f50340f23eb1b2141a0f7118e8e639e48ee4a07adf6855717ea6f117eb8a389a1535ef170474b7e026ecd9178f85b07e978731f6d2f54dfc5b0fd08fe079b45e3e00adb9cf4cd426ec345d94724bb252ec3ebf0af78b81e1507c250d3fd3f533)
(br 152
(k 7 12 0x39118c63f53303f5b50d9e9dc631fa998c13d3b8c63f5337f71fd0321e231da8811918ed5821e608676ace1220f0bafeaf88746531998de487ea1fa8c809cfd434cddc94119fa87eabe0b8fd45b1fa99b3ae8034ccfd4199fa8d86ace3fa0fd4ccba0d4cd9e144d8f50c3d1fa918091ed0834bd3f533810d42319d0a4418e6d0c661bc613fc7fa3f10d9e8093f533022ce639b17ef)
(k 7 15 0xbc711b7320473b50e25d731b12c5b4d97812a33def1717433b505ddc0343e4dd5d17ef03dc5d171b470e7461babe2e06cba6a41731f0813f10baf9d209730d110ce1e2c101ff6e07fb98d8181a0687ccc0f7068be73338f30745d86f5afc1fc7ea3ff39b68f85e120fa997a1a67de718e702ba048bb330d252715)))))
(br 111
(br 134
(k 0 0 0x0)
(br 113
(k 7 10 0x2d0429a1064c24ef2947266171f1110c97108d417485bd2e22127a195b213ec244fb328fafdd39dc1689ea253309cd87027cdb9cd0c3d1fb7848733325b494a3b9f8e79a398a8f818969708c5a254357)
(br 162
(k 7 10 0xa70fe2ae155d304f412974342a2d771741707141d7731506f4ec78288f3d412d1b11f61d40a28a557bd382d0d9110b56ba7a35cde52dbd382aba661b7b21a36c8a1a86230e68a3e0a8d4cdddd4431b4cc5b94a52dbc29987ea5731f09c7357691bfc6ff45204095bc605addce704b12129fe9385ea7e57330dcd)
(k 8 13 0x1dc620121a22449061f341f024f405dd401dd3b73385cd1f6d0255c6d18801185b71f336d43e6ccd28620f5d4621e2ddd4626a05c7c4406dc8be730910c8d5c43db8228d8e714da633219b0410968ca3d0943e66bf74e2bbb8b1610682158b087e1c58b09cd5cdb9a4fce11466e1270668e2a35914c412afc7c1a04e3e2a10b9a751fa5336d03681313282a665e06b26461685f6f0f303e6674a121164c6bab6180f9c9b9f3869e8660493a46861e8935f335a280f54f5330d575d))))
(br 95
(br 117
(k 6 9 0xf5760d15c3d43907c34090f8346c1cc7c35d40c068e46dde5f8febe4e5f90c13a586ab85d0d0961a2edd9fea1ca77190abb7eebceed)
(k 8 13 0x963f1658baedef3a8e40376996751dd764e1e5d8da2a5de6cc9281445ee96ee5ff031c6ae3de776ec8686dcd1b45425d18963e335b666943aa98bba7719e8ce63573059b32628cd85216c42533617174c0ddb02296531f01adeea50b4f4afc64fce28c52d98fb691e6b3532ec3e1a16dfce7635d9eae86967328736906b1871f3b4807aedae49457a115f9c352ce314a6aea29533b2a12dc373473151f03bf))
(br 119
(k 6 10 0x257326c1fd9179710e3e35a5803ab00e6c73bb66c5f7c0bb587c0f109ce66b81ab1da9ea964a0ab9cc31cd8c0bb5a583f1af342a9e03d49482e63e06edd90d)
(br 107
(k 8 12 0x3b4bc1744f57cf7e034e522136090d3948affae64069c9365e910ed3932a1922df6f2452c913b4be6fac742ffbc3cc2ffb0c740c05cbbdeae29c3a5e913112c17bb05c4bbfef26c75d47f2344e3a05cbd2213dff796f3bb47cc4b28c16d1f3c89424b0d25a23ab172992e8b88c8d2e96d1dfd29224982446305c6df670e36197abab18681803570e1630d7518cb79c32edd9)
(k 7 12 0x4b738960673dd84b2643ce4018a54b0f1992504606118230a1fcbfad65f6068df183f030c8782200f343c40d1b99d903e73601867645e5c0fa98cf52a995c0d0b54cae4fce06956d973a954e641f30963f4a38ca5cd1fd903bf))))))
(br 131
(br 165
(k 7 11 0x1de7a2bd283f3199d4e64047bf4622364461cae321f98c0c28cf4a71a0cfc6a7327181df8431d03f62bf1b3811bb7b8d2ec0f53f33cc8990f9f89b1eefb3818680cd1a5d5cbf1fcc72e30cbcd0a18878a25e82a3dda987f7708e13761a4c8223a2643ace7f2643b1e63fa0c4ea0b6e212223b92057611d672d0fc01446747f7646925fc536303c2a2dab8232fb1167ef3d07)
(k 8 13 0x99250848c0c6ccc83f03210d085320d0424e0e8863439b1cca98851d5710ace471b2ce425b8c667271fcc81df8771e92c340252c8c00eb52ce44b26405030154e6fbe1a4201d23539907c40a2918194e1d0bb4bad3c86eef020140c77539b908ce3c9dd2c793b8f83e777321b5e5d8f4f21e87a425a0e44d1f771e95a0ea65eeec341cc42bc0c32462ecfe4213c7c1f8481e65b87ad3a581804b64578c09538787f08faf7416f18483ebba721370d87))
(br 171
(br 111
(k 8 16 0x4b1136c0c15018c8071b3a8377503364072ec98070caf84889e832072bfe7273b811a71382fde325a1b9023277758706f2d652247e322ec61a18c918b61cc9134861f770124608d264953848882a3729c240c6f8e69c3c652c26e48debb652f135b40e5cd3401d5aec089b97535ac43d68394d07006d756ee1a126e60769cdf5d2d01c92a71709065558cb9d0cbb174b5bc8c090649c83ded0817bd93006d7561a7a6205a96024c434448b0681b8a03a12325b0e028e67e0f703cd)
(br 119
(k 7 12 0xfe720f70b46d471b47a188fc0a962226c7c0c5c1c313e89453018075301988320315179702a12b65d51c2346cfc0c02c09fc7e221fcc65a758700bc2271fe683701a583a4f7003ab6b0ef086e3e3be09f6be62eb99063abe227dbe88e2f5e6d8129a6f9777a3e0e2bdfc1503d6bc7c2ac0aa687376339310d)
(k 7 10 0xeef01dd4032154c643b66c33de4dbac38039714c6703bf13606ed0dcd0ba07c641d4c37e6c5a9cb5b48686ec932979881ee0dcbc9f759df8277f0d2d0220e0fc46d47f0a8497f1f88f78c6018abb46c02888c60625a3ba8b8724c8e48c990c80c5c390ddcfbe1a018bbade71b9782ea30b43f170918ceb430d07313d)))
(br 175
(br 107
(br 161
(k 7 11 0x1223f50bc7ea176a65e19576820e049fac2c980fda78e4fe5e049fa94609912d0727f2f04101b2a180601b2845bcfd48c1fa8187ea49aee18729b07eb0b5bce2b4bcad3f57b024f6214e5bedb43070d17c1914e35fc75ee822ce8d050811fee849b6b10d48e2686044a7a6732fc68224f12bb3b887e14cd4aee201a266a57a3a717)
(br 165
(k 7 12 0x1f80ec20c8cedd61064fc3c47307c9b7aa399991a2750cce1f24e98f75842583a9f7876ef9f99c7329bf80ec6039fadaab8223380767610f10ceae6319d7ed4090120ebb024fd674fe6303c1bd841c459fbcb447d3902ef07fbae6124e896811fb9a187ea47a580d5bdfcd1e97023f8d75)
(k 7 11 0x175da0688edc150988d7c3f539edc16f49da1fe235f1da9e276b7a741f31faf79cf6fa74e1681ee30b5db1eb78b00ddaef083cf6e1fe0a8b57c3f50688c1ee488827ea5bba0cbb42da76942de776c783216f3dbaf8848460f72fc5e0bf63ce193f52d43)))
(br 111
(br 161
(k 7 14 0x3ca2832965a8bb4a006ed43455791a97928e115bc96324ee03c514eede4b09dd174ef1a3b94a1e22ebe81fb090a88a1922cd0653ec4b379e49de042f02f5d450db53910cae0fb020f43030b407ba1ab89d64a19bc0c24da07eec673b4ba12de5eca14a8613194bd3449994bc00c5c652c7c71104b4258c85dc3659307b8489a770d07)
(k 6 11 0x1fe9783864238da0eaeee11c1dd4193251c5d0098f5d48938860b50ec5dc048968762327211817ae841b119018496b2c380f75743828976055d0e7203dd5c2d8765cd))
(k 7 10 0x65d9578188bcb95e3b6d56226abd06621e15ed4622e1a7203e61c083ce4345707eea1d78cdaaee60fd5d7c1112d5fbc40e48b43ce1c287e538fda043c8e0f871eba7468240d434b311707)))
(br 183
(k 7 9 0xf47eaea03ca2408fdcc540f015cc1fc692545d45c019285b81ec8690e1ceac0cfd7340d07b2e39868b803d47c34e40e5cc36aebc1252ecc8e06d2c730dab1e9fa8097b1b45d531f07b96617c6cfbc1f29bc8b89a091350c73390d0731)
(k 7 10 0x3439af007ba1e0460636069c8ba3723c0cccfd61c0d03e1b5e1ecbed862686bab0d4f50a3160da081abb027ea578fd40f71683879881f5dcb8256c8ba723ebb00ddab34b0d10c368fc256c6d3c8f81ea0921a58b6511882ae7760e4682517a92c343d41eee9cd0c1b327bc622eaf8be1573093f517)))))))))

set_option maxHeartbeats 0 in
theorem closed2 : ClosedState (140 - 6) 279 (0x40002910000000000000000000000000000000, 0x101286001022000000000000000000000000000000) :=
  (br 111
(br 161
(br 90
(br 102
(k 7 11 0x745247c90b6500766c32cc21370bad15b866982469c9b96b4dc1d60b9286748ffda674a6d69594ead07450ad4f57300ae69e3fb9349fae25cffc9abe2b4ac4d32859926fa64a6d95a6b6dae5a46483a28160700f5117536c14dd352c27abf99fc407ad3af80f52b27d6e47f1453947f1b97f773172860f54d11ee56e1bf9871a705bf88dee0f5d74f7b)
(br 127
(k 7 11 0x33ef4478ed29ad2cf61321d456f3c806cc0a82a247b19d4a96020195c453d86b6752a595b9dc97a59bd88e038e8ce088e94a28b97a7b02ba664b983a415eb7a28120e63cc0fc9a70c98f45734b9300ae90061cf686001211f1eb324e4f6960d6bf602cd7925)
(br 97
(br 130
(k 6 9 0x413d93986708247f464413718c4519004dc3c0cafd81e9922b1ab84788635334a56934dc93228c8899e30474ad811121e27108d3a28e66f7703)
(k 8 13 0x13824cfd837e907aeba68a51b9ffafb4c37326656c372053222fa4a0e83a6f09325d452afd9e44ac9a79322c6a092e566560dc3b24ccd98d245931104c1e19b1a71b91d57324423ba39823a0aefdda64a17ed928b260e95cbd6982dc81b987595b88926e4c8dc378b334c61f21e132e63987ccfc8b9719d570648b09b88b301f953634819906fde54d371133ceb11a6a925639b494a52b4b3e4cd32d92824c7d28e75e67b90301))
(k 7 10 0x7195bc072f4b3730b8a75fb3283fe2f511236f4501911232ec941395a3286498a703236f458706519430388d79b304a0ce4a181d155c452b4f2453d8495d80d7d98c3791675e450f43800d78e6d6f207724381e8743252b))))
(br 178
(br 102
(k 8 11 0x5c872b9250bdcde0e8dc1c240240dac86076504a0893cd247213715a34a590a5c02a1bac720f885dac942c128492c1c415144f254300a86ad049c83a6808a29724f7492a181f3328e90b25950950c2140d15e44fd47890a0bc100d141a81842162f5ad656478048e00c284d4fd279283a7049d4f2b0b23a082f70904a8e0483d4442797b83d44fe52746a9fa169a0e17b89e566f037b)
(br 82
(k 7 12 0xde219288d38a19bc846f9711a711d3d8e569379b8384f2b0be3a01c392a2d376f04a0e72a5b483a094afa42b0b5c61d0c850181c27eb97c95ef3cc002bd2572b48d32e964e8e4f65607ce144205cb86e060dc852e0d47fa606727b6f1f43a094afa416b8c384af6877eabb)
(br 86
(k 7 10 0x430f2b04a22353493a3509fa22d22b1ff044492103b7a58e5452749e56975710c561ab7801790050c00b7c28f9827eacbc8ac3513a9fbca06b3bae9e864a3950c396f2105dbe4b13f4219e45c149413d0c14df2a12bd838257484557b943094a56b79970b)
(k 7 11 0x8601e68a061040ee5bc0f35c8a21aad9ec2881b58ff8f60585a079ede7093c4fb943c704f7b0b578e15c818f43a6573cf616de358d6b60156c5b0f3a42c29c8eb606568942dae54f656b209e16f60583abc01dc897255b1729fa8b1a9722d03cf4b69))))
(br 200
(br 102
(k 7 11 0x234c8724fce1029f610517ac41109cc9812234d3719439084b904cbb5a68580f9d69e40b85f488b8d22c2ee41442eb565acacad258241502944e41c01335324700c298e328ac2d0409f61ea9a9fa4a228b2094d077b)
(k 8 13 0x6f1bc24ae0456413f495641cdaee65d34cf0124fd1c8e5177b594d0127b2d0b8124ad20e1357cc4aaca7e82289096f0b02d0949838429703d78461082c45358884b79e8074d092421204cb8df8e094d42da4d244412f284b2e12d29621c1692095acf6e91449d730862ee41085a4a68256b1ce8408a49cc7fc7301c4292de122d9ac72094749287cdae54251c8385972933d592b))
(br 79
(br 162
(k 8 11 0x1745af19eb219c0a5a1769071ce12808b5a52c1f8156ce6079a886b730902e7a115ae5564ac1d0b4145c958d67a1fea2ac88705c74d4873f05a7f2169789b8488253802927e0fcfe45e26e14e427a3747514148dbc014399c539ba2c74a242886346f2887e356f11441c41088d674518d7ff14e28c0b7c8670ee1da80530d9e043b3a076142fb3d99a01c3811085e34015a5cc9e0e5fa0969d0e1bb387346a08e26a3a3785ab5730504b0229518fd0d)
(br 127
(k 7 12 0x1fc82fa0bb382a03895fe9c853386cec170265c27a91ee4f57b0adac7f47b8f0bfae649179d165040f8a7a85ce708bd8494b13d4adae14044a939ac7d53837a73eaf89c8057d00ad6110118c0a370de3f45fae63e23e8146c051721)
(k 7 11 0xd70f305d0ae20746e120ddbc8c1580ede970909442074d012022d694b03a05070744208534bc4c13f900f54d499189a12e26e1a2201256259d10c39dc83a12570a970731d09075704f430d2740142a69582342c7e9385f6006070c210e83a7b011fd0ac94640ac08043a08c2b4e49213787)))
(br 68
(br 222
(k 6 11 0x19642c0b4d79024a53d9ed787a349642c2d05a25693d8580c241c065148d8e0a80a06d2962c95816129b8ac39070d)
(br 233
(k 7 11 0x1c21015c4128386a383a630c8094b06812592b8d034dc3c10b88de1c2307c9c4086e63a7b0911c6ab80d0501c0544dcc5912123c8340eb2458d41a2a16076347337051478b46c4869931ac34d41ed78d2962b08b264b0d0503)
(k 8 15 0x2b0c11fd478e91c021e836047b851f32042e1c85c3c7512c160f5019d05cbec0f08896030a4a0adc423af98c9c318143c231a12c34dc790552c2c848d04696320b970242d1664cf4ae0e4f61d2d1645c2c1b8490c721a0e0e94438869b8460d890d3260d350d2962b07345932586828191215e3517724480d4d112262c24690dcbe120d1500e2b06af82e0d355921cae0c8dc448c28c688d0d371a41b121a64c6b0d35037ff)))
(br 57
(br 233
(k 7 11 0xd084e21edc4351c08e346e961b868098b2c88d43732b0f1ec7d12c04642137870cd00dc824471a191cc1d090757002219bdcee43e8050c9401202d296070e69a09432d0030a679341c0921930f46fae41534ca1a1605b67a5b48577202428b239d2da4064c0eb98df1a34829681f848f429456f2305ea691fc4e64c0100614cd817b0d03)
(k 8 12 0x66816fa139f48e33b1c1109812d0494b690f456b24380e161f8184808571ed787ade01a5d2c8c759be7326038dc24669299a296fa08120ef61a668931285be8148eb399b1a05be91c591c42407025a17c094d1ed3dc4990580f346701c74a43464b78803814c8fd81aee0194918b94b0428705a4a68061a1e92c8c2b98e347e8901e1e2814b91a719d11c3b0a2f90888566f0309017ff))
(br 222
(k 8 14 0x228169af2268453d858483812119ed78a74502311093d37c8a7b0b6f1bc11811233f907e07160dc44b5bc24234d6388212be803cf04934e55b2d0245b0301694b0de0602d17729a058638b0f0886e06122884ab66b1c9ed64ac498469a6e0b03972592b016a240c3bd868104dc0e1a2a1bc458e694921c5fb0ad3f40a24b2a56d616b207ede6e02e380ab21f8b60ad20600ebc210f453879a281b7806194b23d3)
(k 7 13 0x6b9c41685c1c2fb1144a0e1a8e04232960dc1c341c9adccac3c108cc3823195702b251081d647f10a4835071513f5ce15b586309ee12be3a355729a0a860e8346ad2e6161143401745795ed0825a41c09af034096783ff26d29617a8e4a52557fc07ca97db5958e6892040ff470763504871b8ca467e679a873d507f81a232f1056f03))))))))
(br 149
(br 162
(br 177
(k 7 12 0x57168aee62b8fc271ccb6ae3fb110a733f8b2fde59c29e74a7b7411fc396a00c495d440f87f8b32a1f95dcc1f0a3d64f2b0e612d202c609d0b01398f8206c654169ee2912caece1a1bdbe40d37f09a44f90f8ae0183612749d812dc705)
(br 105
(k 6 9 0x36400a886a1ada8764ab3802273ab65616d9ee74b690eab60eccf270a0eecdcc2ad9849b32b193866f4b011f12a0a10a888358814a326760a2cb2679670d)
(k 7 11 0x67adc853f752366400c08e409bdda81ab71d5ce34750f616033b1e4a0cc3fc3f2bb995e020425f70a1f95dcc05d780b5893732bd0602578cfaf2b950997b478a7a4cd21b8636095d437ccd9c33753b037862501026ce19e15d41f117986c05541be66aecf670127e06ccf0a2dcf750124aaf0d95e5e603022c46c1339b788deb706dce36640097986c1b008281a1f3f214b)))
(br 127
(k 7 12 0x953f0b73c3ae049404111070c4a9f8792a07fd2e1f731b07b18398ffa580a410f2d1d12e411b128b60d828c38525c731f1fd1d4b3b1f44bc783fad641e18d83e6970f8792e068fa589900c7802877d0d61e270c08792c48254d41972c72cd780092b4a592a07929587095a08020f250d51)
(br 92
(k 8 12 0x923fe1084849011f1bdc7e010d001b919b187e6412d3a88427708ce1da509f4a27018955096084029a4b4a258424b9e04c3e96099d4024b621f70c198fa584217d9d9293c389d632c51aa228a64088b676c4633f03b860f9896c4b9c50f93b7b84109814a4410296826a3c204ca45a4eb19720965565473c3c27ae43c025ac3d7e048ffc29122358f72a27e617f0a2fb3b18ea21e4a1cc50b987b189d013b21c760ceb78a660d13a266701891f57)
(k 7 13 0x2dcecc6960f0113b448fab83b0eab8c60ec4885541f268253b44abccd28014b0787639b1ab81a06878c6aa07c74a2af1a0121f8b63288c63b110ec510f0d07345878758d54b1448ec970f8e9455c0048372108487d2c01258727e711296082fa5a7500625540f8eab83a3e92c4b0253495d423c9437121d27877b))))
(br 157
(br 113
(br 179
(k 8 12 0x56c087c4e4852087c06f6258814b39205ec40a15ec3907c48439814b9f74f50093983568ad816fb073064987c575a06a370a2140a5cfbe18f20ed6851eb2955a3a17b9bca272961fe147e6410547dec7f44b12c8300c9d2f8fa5f5de87a2f88ec4ffa7046bdca7c94b390f00184b7de9e4268250c563fd5ed680b0f9c28fcc061f7b170491f795980f8afda947ceb3dc180b9a855bf50c2c1c9eceb81831ff5ce71430907212bb09e4dbb0263e521bdc3c43f4fb09432b25)
(k 8 12 0x3255a0494c18ac0e484444128845d45f288a85fb56bac2c989ea7b22c122a03dd45115930a41fc0ba8432915257d07f0640841b743451e8df62fb07a5976930250c114e16da59ffdb8f8bbe52c87d34441d258c153c4a1ab918fa1a9ae0a029bd7c1d3ed287884d37ce93a9704dbd7cfcad3d0b161430115f433c8fab91f677148a8b8025a6852706395a52c04d3c24ac091dfae9e08bbc429a07814836e1182612be861082f8234d7ee9ca5776f2d))
(br 97
(br 162
(k 7 10 0xb71f07c54511af4ebf653b1c2999c2106149c7e110a86892085bd6f4e14ab63e52b78891861090448f1219f8207fb5e9dbd04c731e7414b4af09eb0a4ec0e0835c3578d86ec330c411fd8986208fec67ecfe463b90f01)
(k 8 10 0x4b6244906e43a8844425890914fd6bd048893fafd8850c8c892095c4101004447c4108202857d29c410163046229347d0c25091104a12c70943407a8256c5700a68fb8bd8091ff0a38e079d402124a1d494a73303c047c146e71c2129c024a121990221011f270929a00494241d7149466012b73a4d011f712b002d2008f8eb07a8fee81f61608422b5a5d7ae02120085413b02d24a478fba82a11214937))
(br 81
(br 209
(k 7 14 0x18788fe0fb7224fead272244483edcbe01ce80ec7f14ac6e034fb3f1f42e0f15b8524fc22385e9444a5206dc26e28f6e211818291f11c604dcfc8116e8240889493ba81109c4c1e560b85ab9662749af61a13a7e4e9a818489da50073a4d7b022de24d144073a4e6285c1f62560a41e200e0e07ac7f7b2b5924ff170b01)
(br 177
(k 5 8 0x75538041514e2a1e214ba8818301030543aa0c2404dc3fd03e28101830b)
(k 8 11 0x7e24275a708437ef3aef90629c849c27d8f89edd6b4153bc2127111de661f175292042e3308502174ff086167fa1c47c5d48502e060c0e4671fe1f1290263e2420be3dfd641d6c0938087521394754d8fb1d69c3942c54135edc47b17d87c49c1f1408ccddd4a4090aaf64e08424dc750e484ac3fbd8580be84e751d40bef09ceb5b1f61395c05f24fc44e22de2228ad810f8bad3802f28a8210b87a8c5210b8f82e8a222b60406a6bd876b13375298f)))
(br 73
(k 8 11 0x108890253bdba9189ea109c94e77779d5ecb4149382fb7503330220637858b81300d04b41d9688c1e8187a16ef1711006378110246f600e3dbe66ea012e2f63706f350905cf40c578b8580e08236f0f8236f0ff58e40902a123e6605ebd0633cb402de29d8222150a54eea0133031bc4080c18587801025c5ec608b9064b87ebc042c379194e6641812660fc247a0baf01031b)
(k 8 11 0xa402170645811c8ee03f2fb1f20ba9480b41017b1ec4e9353d4ac163d8ac16829708c2e1505c81af0103102859d08dbc4ee1ed1caa37c3447023f60097105c28038123de167ddec0340d780e18d804a7984cb23fe0893dc023e6618f893a7002151f20c84214f70070c24dc538ee4c51c727512630b183013f0907e7631a24013f090071d3dc23014b4af01c303000e7a7fd785a01830b0f)))))
(br 147
(br 158
(br 181
(k 7 10 0x4edf0b11d0745029451d027071d0fc3009a55f5086dc02158dc161ed6738426e030cc33c107bd0fe3f31ff0ad041d2129c0bc10081846005a4463a0e961f9904a700908ae60c4904230503bf)
(br 175
(k 7 10 0xc117c07b10044c64110bedc41ed88cafdd46f2181343075f93843135f91a1b93a065fa3047fcc15381d894e01134b8f234070120e6bad2dc3f301c37ff0e6c6035fd7c278931d04bf42f839044df4df609627e60de9c84c14130c0539809b739e984f865fa29fbc4e2609ebc2fd60ef8122fd97e422634345b1070f)
(k 7 10 0x23c0c041e3581a23bf2111c259342409238d751f4fe3e9087d7f008b80e218ac0f4e2348482021ec63e84e2fe751e06024e98c077f0f31d1fa1199846592fb5fba81ac715d8e0d731187e60c83ac88f01031705006025f9089d63108788fd0099afc4181750f42f3010df6263ce82803878be8de22f3015f1713)))
(br 152
(k 7 11 0x19c5f8647c1387838e8026711e9d011181b1f731d056038fb988c3d8c53b391e270d8e8731b074262f4cd1e3c4b5fb3808184e118780187f868864617c6d1e023a004cc790e86886008f91b3c48520f0b3b11f7f234045e806b7627901c8d9c0387afc228f8c8e8060d1cd3446038e71a2d9cc0c250aefc2c73191f0517)
(br 179
(br 162
(k 8 11 0x3a8664e11c945e661abcaf2fd674b0d6ce339389f2130fc4676b1f2f302c1fa4ba89ca55eb397edf83a2718c0a2e320176d5a5f9bc0288ad8f9b6ad01411139b8fb98eb6e1e92ca5bf67c117a7b0d412679f7c318c6705172f4f77e0143c402dc88e9c734ea7e476bc6c19ec91fa54b03e24a04dee7cdbc47b12da8323ddf85b1f069281bb0c7d6c0fd2b7a5ce81f4b33dbc4733bd8f)
(br 160
(k 7 10 0x9b3a5986b4d0b12cb90b6fd8b0f459348728985a6a7c8b26913bcaa14dd54fd39cb3258f81eb325a68884b8510a5c270c8f80f4ff03c9c08ef7ac6c1d19070903a6612c7ecc8912e14b739909044f47883e2f3b72048963e4d252b)
(k 8 11 0xd85a34129d66b4b094647c57e6e116fea320d9f42e2402939c44e8f81c826e2480f97d132fd9dfc09ebcd6fabf0c8e9484a0e8be1d02bfa8c8191d01d097b09e092f90e958981a1350d8e560ae23c85f23e21edbc45f2be6717c0906ce8197b2f9032f60647c9a4af22603ef6323a0f86b5f0d9583e32184e7a6e906c812fd17989a682858090f93674e60853c4216f074473a7e08d240f88c8bcc3626be08564461ac329a731f058d17)))
(br 173
(k 8 13 0x89cc7c41581ec47d11c6c480641c08ec41706957d44680f620a7a2b46291c94320ee20853c4216f015833b1a7e2e1bc40e3a6704b47db387427be25d68320e8d83b88e6890463f60d839fa48238d224ad3f492f419d8a152d7ece234ce82469b8ee0818fa3eea86f8a20867233509a23b10504c821182e7afa8251cc0c826e3e9cc460b6e048823a5fb3916593980e7b23052703a670f3065c40eee924ce220273fa1ea7fbf124735b8ff67f4494d31c92fe977d3f29)
(k 7 10 0xd8dc2308c741182a9c3d8c11c786c1be087a3611938e8665f92c348f0f46c37c4e091b38182d694493f0cd7e4efafe4783fc107889df4740e9381d7d0243ee67e1e524791e7d6f3005b142b386f5f1dc113a37afa48160a0641c02be94b06943c4df0745bdfc1568118db06f4320e7a19c155a0c8388f3e858fa1d19291f40b0517e191f1d2fc23bd67c13f17)))))
(br 165
(br 152
(br 90
(k 7 9 0x4b1b32fd6c4627452222cec5fc0b2c6cc058c5b065e4452367007453587afc21a28c8e82a0ae875c63bfe88a2bd75b0cfd28d1184a19d74d067a1610aaf966d9094320f450957e190b7305)
(k 7 11 0x640e8ad915a4b97a190712d8a185b2f90e6c667b100e030f0c8e95848a28d0480e0292b080e2892b980911888b1732c5858c191d20a4a168604879c53a41362c20386456a185b9cba68bd330b6510fe586e41219c3a055b01e7820130a8819582a878e08a0e0327f8782b0781b5815d8b6c0efc2308a0e019ccac1460879982bf2bf51250d))
(br 127
(br 179
(k 7 12 0x1442b3d8dfe4d1e8aebc6dac024dff9e3daf0363fd6905f28ac8d8a3839e0f7a1fe8fe6c91441f9d1fd6b4788158b7f93fc3ca69fe9624291ee6ff9d1fd2148592d65e62c45f7f30feb5879132883fa0b4a2883e0b93824a67a4c561cc9434e10149d6339958f81673b4af27b0d7677a3e0220b7b26d37e10c9443ad0359d04cfcc0489c2a180a2cd644dbdec27ebd89a1f257919)
(k 7 12 0x4330401d64060a5fb9e17c742667b84143c4ad039e92a291f883b8204c132924af83e130500afa470ed28788e11f0de121f450de1237ac80e291cd3a6fc11f2b24c732d8fb4803a3c94fc40f0a4de6fad61bca464ad0f80d9d13076946b0ca7de0a69f8b22b40ec23d96c5b0e9f966bf82127a220164c05af23eeb40949ca9027d0fccd41e5206ef445250715))
(br 162
(k 8 12 0x234039eb0844079985e65fc283cac186c5b613af024acf40461304f41d28afa8de0f116c4916c4782de7a22150b32f31bcb22585238483bc1037621dd997997e58b5c28360f9472b11e37e0de86467bf3d013519ccfc103c45b379e88932472fe99c190dc08a81b1ac37665299e148e0f2b15b1ac71d95ace7a020a04b0451086b41d91cbe47d843b23b880a2a6081f5b9d3991e338ef0467056f1104612608b54f90981b6bb32f300a518f3274a3670a0f274a28e562380a514f911cde26ad3d013f)
(k 8 12 0xa308b73c05098262347c278205113f00a5199014a31a1ce749d63b1010bf820517f0a04c0a4a5e60215071130292afcfc1c4fa4abf089f80e2a1925e64a028e0fdcf3207cfc58ce80958454f7014941c3c345f809de59070190647fc06141506404fcc58808b2ef1b02446320e6a0d209817041ef421bf0deb2315cc2b5f00366de123222304031a008023e6564287cc005bc265c640e84864470021e2efb1bd070f3d))))
(br 159
(br 152
(k 7 10 0x2fc7c5414052fc04ec235f8e8038e8cafd9c1108a3efe0583efe0047c5414ce25c54014ea5c0c4c0525c062601809d80b191d8f0e6c61d03a63e799094731f2b074463216c46c60512a670508c334a84dbb1c741cb707e741f2cc461d0973030f)
(br 127
(k 8 12 0x4791e0f23cfc6540dc849c2c84cfc3f141f8781d3f6718cce3b27730927e2720c2606833263e3afa03cce2fdcf082031d0f119c2c8287db8423b014823a4e5a10c640d0147efc3b084143b1e0fc74a21e07c4422c6b6abe2601d7c74a20b51f7f3507c4415f4541ec6415ac94ab31fbf270f77a295ec940223f0766159a409ef6cc7e96fe3c8320dec322053d47f7b25356fc1f9a5d7c7e41074446a409443baad6fa1443e3d6128b31fbdbf016cfe4bf23f670623ec7c41e24aaf6b0f01)
(br 162
(k 7 11 0x17e108763c19dccfc3c16c7c1a22b7918766773270748f051503cce01e3a4e820783a0ae743c9c14b42ce3cbcc1798643bbf2b0746e0be4458c249c4a8c605c70147e7656162e6c6121e021bc23b711005cc0088b18630e99c9c671db9a0801132fc7423671ccb6199197e3a766a068bf0d3f103c041f107c44cce599d8671f37733f75)
(k 7 13 0x410741f0df4210fdf802db97986f1e1bbe8bf3b27251049799104011f909b81f8e8dc244512a183805270dedf202dbe798e2fec4ecfc04b98c51bdcc24590f8739d074fecde129f67ee1110144582f080b9e5a094375f1eb0ccfe3624a8c78f66023064a413b012b0f))))
(br 177
(br 179
(k 7 10 0x264320b6f50c63e218cacccb55ddfc2828c6ac4ac593985a08965fa154e4e2897e855393822bfb12b04a563d258c81fbd2fc942e741040b82016fe74c61fe08ca28207c4be4fc3f3191ff3a0b6a4480460c7c4be4fc23630903)
(k 7 11 0x8c4e192c4a23183f7e0a565888cc63f030bf0a2329cff4774aa9c8511f0816309ccac05036f72718a8513ad414030272b0a27de288f04fc3988e9cf4441ccae9c30474476e821045facce9584a410b027b59d12a4ece060a5a30494c1185831a0e6c74e08aff049f9c25191cc3e2570408aff054e4a1f9d29c17db5aff0614ac2f89fc8124a069681a28e383a5b092b0357))
(br 201
(k 7 12 0x8523504010ac351c95074b4568d8828527e967cf7e528e80858b617d504733fb117e82631d1047e46118744109c7414b4dd2ccb65f21d35c1f730515066bf050e81d02dfca7e818d6cccbe4330512c74fc42f91046b62318ef39060d1e918081801391986c1b0a84c31f380826012f9b309a5600133252bc731403011f5b02f11f1509828011f230657e0052e3fa954b1d57)
(br 185
(k 5 9 0xa5c82004461d28c6872d96f103002ae00858010b97035010b411fd00c051121)
(k 8 12 0x198186616ccec40580cbec1401510bf4428584704752c08c7c43bbe08c7ed825f63223ed83be9507c338501bf0cc0b1fd0cd32210cd0a1447c667049460b7d8424a15c01608899816c11d1fd1440a80cbf43e3a5f6960e90a214f50460127a8f8b7d800c28f89289eaeb0e97d8c88509311855fba702b650d9500b1f9d4c8933497e81f19cc6065f2697f307cca5b3c18501bf2717e222fcfc0c0452d7e560747a22321282fb1f116ca2661d4b07c43a3218504673f1649d2b35bf038575))))))))))
(br 105
(br 147
(br 160
(br 186
(k 7 14 0x2e4255c8f800f3958113703f5fe8cf4e739c9e006037ba6560953d728600c23b71103a7fe3f907eab807c87f4dea379d36c1ea7f67fe02ae4fe4b9412acf27b0fd011f530296cded6e3e2250a8cb914c1faf6285e4a57b031f0169)
(br 206
(k 7 13 0x3c3a5601cb81600818647c7388804331183a0f2d234ffe0ff80a4144a7a7c9138a02561a63fe0280a829e5a86738eb03d5e9982eb5b9701e4a01c44cc03889180305b7b9a601adf581c308fc0c1b0b4f011f5302487c06b666220476cb92da7c89253c509cb90b35cb98b031f0169)
(br 216
(k 7 12 0x2acb24336c1913a3017d414c256a6593482faa0814c2a63e0230db6132b2d4f03713eb0b4c200c04454c00a9cb87b4604e224630c9cb4c302f142602b20449c08edb140313016903327112b856044146ab0dc858dc1388859b96103011f5b)
(k 8 11 0xf6d20035742b2056ae462c9a40405f796802b396802e997e83095a99a53e4260154c7c075d3c2302f2eae448f60318a467a1fa03cb8880fef0b20ece184f484b45393a641f57858920b078660bbd8f14f4a0b210077a08c9c1d9c04230fea60bcbab9de5a01fa2656a3017732e0987a1195b08b45e95dcac806d2029e20b59c4207d5c5c1c5874c4fb0143d02b0e9a7c8438a348987f67b14c1411031f01d75b))))
(br 181
(br 122
(k 7 11 0xb9b08f6407e848d734a1181dc36d96b29160acb42e33051b807890b833855381806752923bd22403314b403068b63e4146e2640f12708023e06475605ead3031f6c82bc488d5700818fdc82e2dcf0fe5a03c498606ed81a2b918f81b2bc87508dfca407c04cc0047cd4013f2303022169f014308fab982013f031717c03052d5b)
(k 8 13 0xd9331f05b9b03230e7b6130745c030d03a2e0990c0fd6f0843a565a0dfce934b0fc4f354b86a3f6f5b03233d19e0a4482d0b82a253c53c16a7ce82b2323e447560340c5af36e0b816072d5f007260099587c44d4d93f03230ac060b4f87a222e00e1512109120e678ac2d7cb56d646fd087300818f9ce650b73d2c69e7d1912008dc0eacb912c1300c7c3f47a66b60b8825a22dcc3f5b039369))
(br 174
(k 7 11 0xd26e9f0533306cf833750370a13ce80a4c480f880a4814b117e8e80a57008786e62a48927e0298a924e02c155c3dadd3d59202fa00db13f130230fdbeb8538f103ee82925d4a4dd2f84f862fed81a693708c38a1a99641413f847b460d2c9a44cb40ca182d1a2341602059d53e7e260dbbc71dd27c3286708dea71a2b858287a1a97c042fc28d21f9d3f4917)
(br 188
(k 7 11 0x1260d014971314c14e7f6743d4530fc2a4816431d291621f1d06623751338a4c8f80a4c48469a4323e021cca5237502f3690c8f80a4806c7e741798fc780828698f808de1a379183ee6260638a7c4682c143a3da8c4f7c01ee8130349056b23a5a60aa616b605a34059489d8d1bc2c044c01b48a57919493751a295bc07fa9ad82fd5fb184a6d6115f0b051f17)
(br 104
(k 6 9 0x883a490982700a9a5c15d4a41313fba14e750c145c14c14273e14e7cea0cc9c8b99014989)
(k 8 13 0x3d0265a24c481a80a48361a808981b4849890344969030823a27c6f8d005ba00694442c145c238084e9ce9d1a026e0233a7301051cdd6004169c088295c2c7337c68e8180211118234313e57a58d1d1d4030149891fc11cea33d06e5a098191292d204cb406078863b120dcb4db62a490b287d130286f111ba48371316258eb8465e77a430652f560a2950c0380858e948b70ff1a8674a02c755c993a832029312087341d1b09d6eea0dfc2320b6926a376901031f8b))))))
(br 165
(br 160
(br 152
(k 6 11 0xbd0c873b8e1ca8b95100c38ac42f5c533316bc2d6c86a601c6db98c91d185bb3066b616398c83f30a78fe35dbf4672f5615b2f4867b73531f)
(k 7 12 0x1d4295851bae46ce830d8a34ad44041a6742754d6c7c0a6b6d2662d852deada99589e028fcc2b63f0a02161e87a5a2987e7346958a6730b010f234c23f0b6a61856d64d21856ce613ac2b63cb9858f80f97346871533f39cb2428fb095808182982c04033f23dde7a12e16024b9eebad814cac690f85808060b3d5b9d3143db102d363f08fa50b011f7311))
(br 104
(k 6 10 0x1f8044ac7ce543408cfd1c008568cd4a307eb646227a23674a208ca37a28bd892515b3509d012b3882b3200c682b3e0a015c51a145ece35b993f53)
(br 174
(k 7 11 0x1a8c9de088e839e8513883f620e1e89d429a80c6885350acfa982a0d03486a61cc147d5c6f18366d31f25c02ad8343e6f53330ae0af0d19a63e3207cc1f7b011ec7b1f156902db0d1f3803427b3d0b)
(br 181
(k 8 10 0x28fd443ff37af869d2d08becff9b5ff2953671ec97b8531ecdb665c0157cdf9fa330795f37a9cb8060580844191e54d5dcc7c3c8a6dfe5e608ca6af0a0a8a619570f076088ed19e8d615f3de42bf38af420a95f3e8c3f01454af2617be6c8a56c83d64ac9b03f7c42e1d286b5ea383ccc03d953046225ed883a23875c5620e428740c51abcc9e8030a9788d22999eb8a26c8cf5dbe4078c7f8bf5821e25cde1995a98663f3a070b5b)
(br 188
(k 8 13 0x28d5c690d077467a2341499511da98b249b4834590a84e8c2c1d9252a560ec167b464d82c6c8189f600a02bfed5d30b2b07732032bc22150b3d59028d1ac9240fd150185b48492b0a32a3b1bc526641d829a6c371a8818e9c50025fa9f6c32bcde28844af4c2d4d6c190e7b2060d1cc32ae006b60199cb8d508af9cc0fd5b69037f0af9285e82af9bf4c642c066b60ff0beb7a6168d0508d018288ef4035b3b531f)
(k 6 9 0x1b0b133a80b03a161e34a6ccd8881da9d983c1d8983b110dfaa11135f0a66a52ea83fac56b0b65eafd28882858082208816e63a053010ba50557))))))
(br 159
(br 122
(br 76
(br 177
(k 5 9 0x22c63187e1eb3211667270508b3f9953f2b18c013f03156022d0b05a4e3f00b3a510137)
(k 8 12 0x661164e678a29556160201918b4004ad8c24959f9d649d904a7e7f0b18c0b4a9fe193ed900f0c03f076602951685cf9b788761a8fc74116302c753fa788c68bd70dc3b2b2544a2d0bb7050543f0151b50ffde2cd0a6085c7802c280d8c9c040310a033f3b1b815c79fb1827c29582ba85fb32a94664ed967bd0a26a0024ec6221d4cc4295ca8b40e476564e338580828162504f4fb6195ca8512b01999f9b61f0167c690b7f9d))
(br 91
(k 7 12 0xc61f4fc3f0ea273fb13b04e03011ce4efe7389e56eac7660fe03351d5059c27806e63e1cc04ad8c8c0ed9cfe5a018684f2707ca86a22ee5bc3fbfa8aedc45dcb9c7c83f1513e4efe75b30025607002ce06460a07363010f0e63e1f806edd4dc3f96ec513b3cf87e2a03f969cf13d3256c6bb0151)
(k 8 12 0x50cb8b3e7bb3305f3675e528fc4f0079d9ec60ee94b325bb07e9e09ece9594ac3a62c657d11b39d2c61c80eca3a1967c630f8583fd1fc9d941c52dbb4c9e560a8602a248edfc9fbc1beecc306cc7c2e3c7f2bc512b1fc7d8c9c043b08f8b1f366ecfe0a27b1ba80448edc23736303f2bb71fd16e607f6227939580c6f3a0a510f1870a077874a28b283b8f3332706e66070f0cc5723d967bd)))
(br 127
(k 7 11 0x19e17ed43064ab91f4a8fedf0047f004e67f2a127929b25bb4c577327e4c98f8c92628495263e03f901089fad87c4ab14058cac004fd6c014042ab63e1049c7ec79eb201e2215932d956ce3d94212add58e125a37f06fd09f84e101add580b189306888e63ec584afe2a11f4aabb90e67f2a11ff84941a1f5ac053e8df71f065ea0f043fde8bf706a527b3011f69)
(k 7 12 0x2e43e0478463012338462b180ca82d670224e04674a202c60ec952617e426b72a7eb20469e3e16ac808f08bd1f012301af0938059c1109c058e5451014953f07f2a0891804d56d64ac0c6500fab672cc25abbb03f2b1b80c3d96547b027ab671f8181f818de4c990fc0c5137ab0f690d02707b38b673632b06827b38e6c65631d180f15b648c7c642d9985bb31f9757)))
(br 163
(br 127
(br 181
(k 6 13 0x954980866db2a61f4314c3e694b49828964dcaa4c744b5124c11d7ed4cd2662cca80a5ab637d1e64b930684f2dcd90bbe5a0110ad6df33a3)
(k 8 12 0xd0156a47d296659ea8ccd404a514cd40687b7f61fe2363dc66c86c3d3dc39a5034a59529466026b8296718d234d1a5825690cd4c950464d656c47808b6990d4e67f2a1251ce4c399fc96f42660d1f3f0846f19909ef323603fd6a021e1a4b4249a57ec9fa1594a3e69e7018f6313e22fb6f11086901254a501c1850a5853327c454b102889ce03c6198e62a02968af55fb27e90bce031e608b425010f7f))
(br 87
(k 6 10 0x571cc7c462b80c6415998b41a0bdce65b11233d0b407e56b6462d3d068044fc8d6c0d6466d9852cb87d2c1f15ad9982b0501ea96a21a1c73e031582968a5990194a9b2b2353)
(br 95
(k 8 12 0x570b6dee1e5659868470ffc03011f970bd854c8883c4286a647206d29600d32b601806e7004aebc43c990023e6390e78d324e4680d321f1e63049c77b7886e64c13077d364c80899c558cac7d980e74cad0469958340c58f3cb8a24ef493ab7c65981feb63e96a61a41a06338277f068f98967212c0c33adaece300a593c28c539889760333ce4c8e4394c84b4704403830b460d2b3d)
(br 71
(k 7 13 0x8e3f3183fd3288b333c2a64721131e35854ce1adac8069610adee472b5187d5c00c14468e235d20a5b4b1c6212723d2c7419f0d664b032567c24e192c8fb38d142022d3048c9b124ae544a8637f3012f908d270c15ca8b52c58b165402c1b3278512d6732a6027ad592d7ee15322ec970a99b9010c67f852d18c10af48f9d5b2b0030a99ab233d)
(k 7 12 0x34a64b8512ce401c78ca9b8507d987a034ac843d00c842d0f1d1cce301808abc309ecc1b719eb78896b306cf6345700c043e67ac298349c4286cf88523ecd4c352ec34f4ac27d4c070a29936650d2713a567a0445a561e3a20d361a055775661cda98f423e6f0cc100caf1e2993d98f45d868619fd5a98f67cdbc4b34291ec147004f634c12b8c6c1010f991f3)))))
(br 155
(br 122
(k 8 13 0x28806a1a54762423f18a88415608f805210936e2f71c74adf120687c546d86a881b1d3a8a5898f01aa252c4f186e0952a734a433a38cb4ea074b799a58901bc69951c14b07d62c4932a34a1c33b1226695449c27458add92a4a821aff1968e8278a868b72a0a72fd478f3748ba7e32d05069e33333e541aa2fe2642ba88578ccc15108680b510fc454a59902c8654410183bc6212d67)
(k 7 11 0xa7339321f3ab156cab23cca81aa665565b205b86529cb4a58676519da41d3cca86818150fcba555c1f075f44ac49446c7f076249b0e99c563c338e8028fc580a493f0cdfe243499a54690d512ac0d0fe28cefa0359cfc4578c52b483906b484a50c98347e2c3ec9a541a7e7f0b41a9567210b))
(br 162
(k 7 10 0x7f0a0c1673f857515c23429f8790a3654b0aea20814c61f4e12ccc4b478c61ef22959c532958ca5675b0cef219d4e947c350d4cc39a54b85010f2ce12a8500bcb38294a57835e42306ec9f9089224c58b739b4827829637924fcd725402b635c06c42b878d202e6c6069c24b04d6e54797314a4e3f236799)
(k 7 10 0x895b4eb1945641ce658c1a58f9c561e9628868512b06a5d5c0e8218d672d05a3a234b59c9926654270149891d43a3ac7813b7b89f9e561e03d6dae73996301b1a6790b4a5c83634a5272b5153)))))))
(br 99
(br 161
(br 165
(br 127
(k 6 11 0x559025cf59095a42144c74c599df045d3591f3f0b61f4518a35c13047453bece3e88409bd8081f451a47af63afe00634014ce2b180764cc5e57b3d1c2452569c7)
(k 8 12 0x3904d0c191f00a67c307d1414d89e408af8267e051d0f0151c3422c08691148e3f0234b388b8e6a3b88f320fbc9f818c73398c2407914647d5c58cc8a4f21e4961436def1c791f47074794f96d87c290e84af3621e0a43a79e16fb1c3e8a4c97c477eb18f321a814a6c45798e8a86205bcd0af63a125ec861f79c3530bd01124a3035a1efac8e31cc6dfe1f3b19908fddb17e807620489e4872563998c810511c7f115f2d144955f591d3d))
(br 177
(br 75
(k 7 9 0x1620bceac1b31606c6644a8f8aac0f1b11457c4a431c0bac5206bbd383194e0ad25a3f92c3409ac9b63fd27f995a4944b628fe63d30c69a9f613f5344e542c19115be4b0d0b70234a587309d3b180afe5a209645a2d9160ce9b282d6ff037252ec40913951d)
(br 90
(k 4 5 0x509633262289679690091ddf770d)
(k 8 12 0x1658b26164940431ac9685b1b8263a1217993e44bb15315e7f4fb07c4361d1359950744fdb1e4796314c1422868c7452d1965474bf46318c0531a7dc086c27968cb2a3b6213cb40f898e3a8a1a268614c75bca583e262f58592942af014d437029e44d6796d3ed3e41957e441d31d27dd88a10bc517ed5e05a789ca8470b1421650f58788130b04fac7f4fb1f140882051040b62131d2d0ce16017be9f63e2811e46c26ef98a1325eb13ec8604afc8862ff5957e6c465131d0d69)))
(br 183
(k 8 13 0x7a0458d831fef60f115c57631b079c32f38114c75b4a58697b0b14c969f016d2f75ea0c54ba73151e053e09a8469c37b7fb0012f3a72053d44b3912deebc940963e06571902d64259c9d6f67b262984a7969164e4578e8df25e99cd880b6902c7a738a1673c72058f5a44e544b639b6ffeb118e8a26097857604ef875c09d73e4a96d237dfc9672135fc027c216fe4b026eda4215befe16eb3d01faeb059e8df6185cd9171dec0fd1591422a09e5a44b771f0d)
(br 159
(k 7 13 0x1be656ff1a70c2ca547514039853f1dc2585350919435bfc1a848d21b860ced25a02556d21a0e41bbf2a8a0633806cfbe89830d94578e1a951d5704a3e237e15bfcbb2c85a2569c301ace4aef87d154c1fc9564338053fd7f2d0727ec73f92b48129c9f84f5a1670729a07594054d697f950946707cd23bbe329c265697b0d0b)
(br 195
(br 175
(k 7 10 0x1f35e0895c7f52c690f406532bf28a61a6bc0f4cb430d2c64396183e75e7b260183ddf0f41cb7dbfd2ebec427ab7cf4df57a5d6ca8c357a1896258f53fc67c3ad0be862289a975a009c70dffc01a7d88e86572fd1c4df259c98ef6089950ec44b11445d327e38df4b771f0d)
(k 7 13 0x2f3255142d0e49402b48689a450e446552c95014940bcd3fc35140d1bccb4298292a581a9515c225a7b4e1044b01530884b530a2a61b882a206df7426fb0c00b7f92a79827acab3944d43d2b8a2a6fe006e26e2ba886c2d6825691a40cae6192a6a12d0a4a957f0969f67baf532544d2280a22029440c2547690d7912c5a299283e430d77))
(k 7 12 0x7dc4341d09ea1daf3f90a02d3874e52c7129d1a0a370142fc584e853f713f8e86888777d08e4fa5d382825d6c287b4e773708fd69f7912c0a14b5e96e24abf8ea980ac703e6e0682c58367e061ce2c5e627238c600a7363eba111696c70d00bcafe3e27598696361ff7c74371a47a1f8b0754e053f0b44d956304b6a157f390b))))))
(br 165
(br 113
(k 7 11 0x3bc227e31808d9b10e9de1d0a94aeb5687404d40e84a8c18cbe13a6518c6125ee46227a63802ce234ce3e56e3828ce1bd9c14c7513f1cca2c6060e36191b3f083a7f14646cfbe0bdc254611a6b18878e398619d3985f5dd0e64679d76702a78f29a3eae31812fa1f98e8c2bd5625fd1fbd1c23e860a1769a86692947de41a66f3f1f5d98c240903c47d0c39c71d55)
(br 89
(k 7 10 0xfa98028fa18680e9455c8e1b8e38554574d06869f0a1a98e3230997075bce79ec3ea6182b6ce00b0436a2063187ebe0c65f6c1ebef00bded90e83ef2ceaab216cccbe216ccd1c08918cc02b8a3411c119cbe202a397df78672fb144cf820897985f68f33d615c23d63ad5406570125f1311c11d3d)
(br 81
(k 8 13 0xfebb15f1c7f01702b60a95f1d141fa985fd3f55751140d2ba38c729550af8e169fe348ae0597ea7f8ae8a2f84275132942a0a3aa892e5902da56cfc551454eec854c86617ea7f9d4695d9fe80833228d28e1603152be3845110bf47fa0201bab197981677962165fa015fc51c73bc02c67fa2551afe2bb18af8e8a4e802a231d8ba8784e9f81802162c80b4f7528b2b67e3bcfcaefebb0aa70858095f1c147503c5f1f858092ac757511541e01ba899078d28fc44551935e24ff0b010eb4d975763c1)
(br 73
(br 209
(k 7 10 0x16c239d04402e617b8c29e308d23d115b07a220173b100c010b1303daf5a307a22012bd882695011550195ac8ebef3d23670b181009543c42a97ccf5b0a16554eb56ac4f7bc16c0bbcc71cad23e02160a07a060f0cc2c04955751)
(k 7 10 0x5899847338511c518d1b2ff63de18c0a31a29d6c4a44ff20401b11fe97e858cf551c4f455057026fc28cfde7b5a047de7bb22fe87a1ec798fe87a560f6c4b10f1551a4ad2bd59c63f599d1cdf27fd89ef79980a511440b02348f87afe4b964d2c6005a4013dc70b1b))
(br 177
(k 7 12 0xe40f9b2704c91baf15c5f158ba9d6792f8867623619c3c409ef1fec4ff77c7f0def2ce1a59c12953cef869091a59d2ab6588771d142b8e8361607f4041ed182cbf4b10e82f047cc63c90a43a0b5f9053620895c74110a85ef9de992f89328e60a64536218cf43d112b8ea2a7f817ea7f816375e1fe87fa5fa4c8d962ebbe3ba644ad89496a5a9684474e17945c3)
(k 7 11 0x2bd782a572fd4ff0fc2a1f854bf4ff42abdba81fbf82a1167e1164d20b2bad85f591f054af8e8a00cafbe3bded1c2bf7aa8c7af0b6d2c77b0b0e18505d68ee790599f5b5e059dc6385e495475cc8c65f2885ac8d2f2f6154ae3d85214595fdd92c5b228f5cc9dc6979dfc31b))))))
(br 159
(br 177
(br 175
(k 6 9 0x2742329c8b0f13fdb712b061148d0b624e02612430d06439c3953f18e820464ece0a7624efe0a5a39841e386af820cfec357cc9733f1525c8361ca863231957)
(br 95
(k 6 10 0x12e950ce5f606878f592e9518ca206818dfad7c463a7b87255bd17e44ab2b7cdf73e3a7b8ab7b9e6095bcd7abff622f898e4a054ae72afbda7)
(k 7 12 0x46c60469c14a2138b4aece19cb42b1942e5403029440163250421513028aa11ab8258b0163005442d67eb0f107f052d008ce7f16f4e0298ec5d42a02ef4053ec31ba87f052d01ea4abd01eb1f10a38e138c7ab05be80b4efe02b160ae39627e261f8294411db87fae66388d2aae3eaad6202c61e20985420d8eac047c4254c70d3f13288e6398887e7d01635f139)))
(br 113
(k 6 9 0x74270db231a7c3aea014a302048e9385a1d40302048ea7c8d9c130a8cefe71914c7718fecf0a2dcbf41fdad271d570169cf8e4c741d7555)
(k 8 13 0xfe0200a885708c66aafe4b9a40d9c3398d4c2fb55750fc415bb0a20215c7017ce38a8282080e3a88031080b1938aa02e398dd463802fe75630980b0151c125156430d0371c3a8ce3aaa005ec2d642a968161ad215bc2c7530755c172a5d83ff49f97642e3828dc756327d454cc72558efeae1eda457c72ec33c775550d2f620454385eda5fd6c1cbf8694f51c8ab287b012b8d28315c70b257d)))
(br 155
(br 147
(k 7 12 0x3389631f8c6474c10cbf82318e363a1fbace85a236703046599b1287e27076ddd4690680fd9b2c918d811a597d8599b1fd61896bb257d8900ff4ce75cf23970b5a52c231b1a53602826d24afa0fa7f2601237e31d2d1921)
(br 162
(k 7 10 0x32ea0344c42b289e60d1aeba88d8321b6704b2735c6d444aa58515b918cb3cc836339f8462fa90a7e360a42458147e1bd2c2319672241b01a97823a2552c231967b70340d0ff1958e296541a970a01604ce03e26a560d3f2351e3)
(br 152
(k 6 8 0x346d323081abeefe300db72dcbf5dfc63a06702dbbecc84b0c8cefb6e4a98e1abfc62a31c6c1967254236708d2a3625d2a96c77d990658e08edc0ac795e351)
(k 7 12 0x79e14b3847d15250fa2a519b02a96145f66c5da892cc8bb25384db154b0be2a519be303bc6992284ec795085b715b2a4f8636bd0a215bb3f9287d02c481e2a228e78ce23be8a83eaf938257db701392bea7ca8869db945f45664068e9fc1f6dc270f1e10e6962444b2835b77d5103cc2fd6501b16fa2bc614a397d3f13842aea386dc6c1b8508cce512b47fa51d27214b53))))
(br 158
(k 7 11 0x4e3aefeb671d4118eb3867294748cbed2cef538ce4b1d0f01e0a0e83a5fcf671f4396787b1ac87f3389fa1f31eb1878ea1d07881203cf16cf4130266e1233b040c052da430474ea674b12c21257d0f41e8e9c8161d6905bb10e9e9987e38630f03cea1b90863794fb1f114eef0f3af58e421bf84d3984b18d2718debf62778e94252c092184f70939c71d19)
(br 160
(k 7 12 0x1c8cca3230f06c1b3312e463a398733d3325c58a9c24f48c3c44193389a9d7d13a735ffe193a731fd2eebc6c9d398782bbd274cf3619fa76e3ae6d6e5c1b079e918adaf25cce058ddea6c1e66348d25e619027ccfcbfdb98e13c4ce885f4eb1e47c472330f2501)
(k 7 10 0x3631c94460213a7f690c80832226e094cc2711732277d19c6c04c7078c70d118e8233d67578909d398d8e9820cc3d231b671104a7b0ea5864428ce3a7a0ce14fc6dd40d859348db3ad9366918726323e2f46c1d19c725c37919e83ee5190b7ca25694b0103)))))))
(br 108
(br 155
(br 147
(k 7 11 0x8901ad97a449fc947c6c82e897d6b08c2ed903e2e23c39b0067e0842e3ebb3f8285b084fd76fa264af207e260f828b8c87e274fdfc34be83437c8fcf3c8c842519834709f81b0fd23d86fb3647120686f3f23034b)
(k 8 13 0x12c8f3f9280b0f85ca7b85a9a59987f872240c8c07c95dc5109c0a5ee961a0c803eb1051d2c5f26944153f9c6a2a60a80afe51570050ff8108cfc0c96646ca152c4b12c0e5a52df49434a58684b39950b014233f030643af14bb7d25790343f3759a4952e1c8412a54143f0307426ae4a859484a23a98133f01a7efe12b651c07cfc4c2c87cfdff542c9b07e16667087d763238c13c12579871bed9670cc335100a423c88d9dbcfc0c790f8fc5102bf86679675717))
(br 127
(br 165
(br 160
(k 6 10 0x4a32954d4304a12ad8f84a9af201fea64a3388836ae6643825532f314c3c511856c0c510672f5c55b16c243f9856c7c62a9b7c2f51f4d5705ea592947c12b60256c1ff1f4d11af)
(br 90
(k 7 11 0x2a4a147a75a1be1c57192120a847857ce105a325191b2556b015efdfbd00402ad8a92998528e989bed6102ee4080b594b824af20b74a4d3f1026702ad8a84a73172bfa60457cc337e82ad82d8f99f8b637ede82a68085c82b9867e55e83e6b99d5b17ba62f54d57af)
(k 7 11 0x2fd78cc545f110e8c530aba88ae518a82839d185eade37a6888056f0f68cc40e4f68c2561bc8452697a8d35304e7851c56baf0540294715c6a666b67e1e9e5b230c570786daebd6c0f0af46323c98efb3857098543cc088664d0d3f0e746afd20c7540fed8a0a70b157e8c4564952189af213ec57d3335b537f)))
(br 159
(k 7 11 0x34a3069283ea292d5840bf98c3f9fc8d74200aa8e47c94645980834026858c99508347c531ad023efe4b0606accb630406f4151ac043c04a7f82a7d00ad816d3fc7c445810501f8a0abe8061c7c96bc430e4fede19e6b5b3f3af95)
(br 147
(k 6 8 0x3e66ce033cd891f0be02ff0e068af19ad96e19b3a580818420f304ae01eb63e4dcd330d2d3b71a56ceb4d0163)
(k 8 11 0x314fa16c3f82021fc943047c96bf8c204febe2a3c8817f330be3e147058ebc043c068a82f3830cabc04840d12ccc19a581e2008547c4e50a9992cc872709286b1f1264cc043c950681a673f8a909d84b3b0020625a885700c49be00ad92d4606bc890264a0630494ee641cc14333f032bcce67a5a88333933cdef5e0a79f8a73132d2024ac61f9a12d1fe7235806a5b49c87879250254b69392131))))
(br 113
(k 7 11 0x2edb20bdc8f7e8c5c963645c961e12b6462290b81831929d8a32529073630bd77e8c3e2eae0960f1480822467250852fe4a7098d760483f6fd91f178703e14be928bb2943fd94d8f8895c5c025bc86a32503a3e6a5027ae6c0531d5887eb0e4c31da54b0155)
(br 162
(br 160
(k 7 14 0x19a2114802aa15474270d8aa7e1123d312c0bcd92d9c42029842205ef4fe3c334024e1b1302802c2118d202173f4f103e691315c147fd12801550bb38173fb8f11d7334522247e02ab6eb60041f9a290a6662ea20780f396c8024b322b804a4333c8b80d89cc94e0119c57a7990fcd73)
(br 188
(k 7 11 0x37811d083544a104b98950900f33d090f4bd48dbf7c1473d4cd2288a21fa1a0edcc236f094b08c7607255d3010b9d22f5236f1e43c87aba44c233b731f1445ea149547cd21798ec1dc1928525517a87cd26602014a2a61c84ca804b78ccf469b3bc8b94e3b09801210bd7367ecad6c8cd3c455084eedccd51235b)
(k 8 10 0x469589254d219a554c1441ad9bc05730142943c182e4daabcc083b14c18172ac683d5e7047c0166442621083f34752dc055419b643cd9188731302e6cc846db8eaae08e65126414af1e41420816bc74c4a7029061c752b846018f5baac0a58f25b1e4171d71066175b2f93640100302635e3c84619874052d562411e689931af1484b75554112cb91e4963ee630a88a64b708963ede154cd2a0c211c379175b0567)))
(k 8 12 0x259d8c61c9884a761e3adb2479904e52c840cd4c1b2a5200a6cc6aa06672d90f096426215e544df79e8b8c6aa0a6624203a62220083e22a63f98c3eae2e09b1f79170058d5696340b92811179b254c41e45e6c3b18c5c94794a98ab9547a1d8af1d310c6341f34862a7ca96063ab19a98c6af2a4d9e825311d7b215ccc94ec63554be70c40e9d8885f5b9d82e314703b733f0c57c3c347f16e733b289f8675f28c482205c475c0f02445cca2c6a6550f599)))))
(br 114
(br 107
(br 165
(k 8 12 0x8b7ef9f86f15efb3b1c5e8be51df3f0de2bdf670af1c15c683616318ca7a9f986f1931cc6672b063338cec83a99df2fb0c672d905f1905d18b656124fcfedfbf0a1fa35a6cc70d423be33c61bc08adb8a64ac1b37cc42c1bf7c44aa324218b640ed79471c08adb392a0b01baf5b28e38b60477dbd9c148f0175e9e223cce315b046220298efb79bea27e072d92b04c235eb6516303)
(k 7 12 0x643618cac161e721c60f1123d90010b003828f0046c0c9be3af01daf6c8186414ed65a01af0b0f04656168042c32430e074ac163f98c0688e8c7f6f0a7232f92495ef9082d81bc83881c08847463835cf5b0399af3105ec78c636064603fdf2f56c8c0dd423c051f8dad8180621396758c04673d80c3199ef63c630f2ad8e63192d55))
(br 103
(br 147
(k 7 11 0xfdec6d3dc00be818d35ec046f0c02e3f4b1a29cb59a010b16c21652247e7c2d00878016787ea34578085889b702e9a7f3e2d99ede0636d6498fe63084be7e2e3f98cb413d41faf661d28f808c8c6439c65afe0fc483e2e0fe7c1d0da7c2c84d3214011b5b039b)
(br 165
(k 7 10 0x18216b0b5b0d6163e0682c05a6b190e0b0169ac7c22992a16b60e15f19012354c7c9467318e12da28320b4d3f16c5412bd89ee16018ce793e199bd9067994fa983f9f8705eaa633a283167036ce0a124c44222b39fb78c6189fa881821116051e52e09280ac0b58782237844fc5f288a8c8851d1bc5833221310bdf)
(k 7 12 0x68499f9fcc42c059886b0546b7180c085c380fb14bec538102decc4539f99132a60d0546b314f85909281b069140c00cfd6c3e630b0340d819ed4cc407a8181f7d18cb440885c6b635903363e02170f5e019ec11dac3c2c168c8651fc7df41a2d0b8700c12be8065a28918d69b0de30fb0e19f3cd61f0b219fd9)))
(br 101
(k 7 12 0x136a62658c3cac084fc8d0a6c8c64b32060318180cc878759d63e332064a13206461586ec9d8030c8795a4a31c74ad0e95d78468503b235b2b08c4af638cb467661c0b356be92c3bd81f53002009392c387205b8e676b0ec2dc739b10b43e39270f2b2541280c38c81e0c8c616cfecfc3e546719c14b42530e3c87190fc0a630f010329)
(br 109
(br 102
(k 5 7 0xf9b3f093e1acac1663be07839039b0a4af1c0a5acac290b65)
(k 8 12 0x7e2e06b853f5b29451be7e0173f31dfcf0c4b618bf9c858b64c8a22b73d86a55b03530010ae7ad86b0f650ad5b31e78b851cf27f81f33f31299e06b607b2e685d787e6f0fd6c294f505c53d60f98780b31284840b1083c635e56863250b170c431030ca63250b0c6671f31621331650f296b0c69e6fa88053f90141ff51355b04b322900e87f9a8171dbc0b8dfb5e7e264946fdaf355b030ce620bef99b5e05d3ff8ae318c4c942c1942c94311f304b567599c7cc2565290fcf2b))
(k 7 13 0x1cc3cde3827c3cd80dc083dc70e1294b7bb280ce05ad17df0bddbe650f928582663552ad660ef64052d0a40419f64145c0c0fe5214be989293e319304a52021c822310092821339f81f3f11d9170b0010b858ca524a0587b0129390052dc70222e3fb30e00e4c3f4d83fc70ff47f645c1f0e43e6f601d58083a07ebf80305c72d556f19)))))
(br 102
(br 118
(br 127
(k 7 13 0x13a4d9280c144da7876e6820755452175f00c1e168e8350f5114471d781e5f2dee10299af9b4f89cd03f336b09eee09e736a09219b1bc42554b9f007a7ab592d5400333171b4f7258824181b580610c3cdd78872a85ccc35c18eb87215327617ab6cd62e66feee10ee6c94044b4d8847328a64427628c386577126fa07facd61f06523b8f4359b75e2079fe92998b8a8522531)
(br 162
(k 8 11 0x1322e249320c15772f50504229831e83a1302bb86ff72a0836313530c930f33d82eba780fd6d9ea0c2103a059b177707a831d0cd0f83330842eee5ef3a05d14399b26d2c8b3080231350750e82439f8d63917a82bb9b2084061c07809486a0082825853fcd836f062520e8b8aa078c4a50403ec6ccce133f0a661011882be92796942db0f8a82b99c60f1dc5c311f94896f615f364b2f312f04570f03d5e171b3907efee3a684cde761299cedb0f33351)
(k 8 12 0xb3b104df4732f8e94457188623a18624827615ccd442bbf8628238cbec28b890948f3209ca89381d310e7461d3b01e05d855ee546379c0e8715a92c3948550fd3d01d2d43aaa5bd95e07c5e6c2b9987c940b8250f296b951a673e90e6515f9b93d14421871c621d9129d857250dee721e5306561af640ee1c8fc6210148e108133b0e2f361cca817cffca2ff66fd91127e57554b9f)))
(br 107
(k 7 10 0x140e6c17d900736aa6c95455eb7f0aa171b21c2f36018795e1729c84c47b1b821310b7f0372d1823606aa00c36d61a6f207362e1e605320140c5cc59f7c04c38ec08e6cacf62e15a3e62eaf31bb)
(br 109
(br 159
(k 7 12 0x2ef0df435b29be02c06d6ca7e7f1acca15c37019fb58f9b387801b29c8420fd19c7e07be03dfc4851940dbcc0509908f998815188058dc3dac729f3f0c60594029454c371f87dd93e194c5c216377f25)
(k 8 12 0x1a580b4b3b07cc4b0f9c29046503310ee7929c2cc4770fc2cec0befacb162c08e4c4393b02662b53ad347d04cc5bfe7e6494359d86e4fb11c178a1bd683e26b133100c173e3280b6975a59c96e151d4367e2586e7c02c9816d263be4210857762888406963c83e6031d2b456dd994ac111e43cdc32d88975a070203b7656032ec966e42076ec9732635e228169a568945ea6b2b26cad1ac8af3bece4f82dfcaf07cc1891bb928232badbb17))
(br 119
(br 97
(k 6 8 0x62df23acc53e27f6c1ea3e1d8993b0f3325043e39f27c4fcde7ae080607ac38510b739d84a2e4ff4d7c73e8fb200d5c0481c38c900702216b4731af)
(br 90
(k 7 12 0x2f021d094ec07ae984a0b8eeb41d090a462051dd5b98ab04ed903ca0866c3d53c0c268764b5a13ebc4f9b432b02b5e1949b5e83c300215290b879171b0fc02438a87b58520a8145c764a13db22790c3cd84a11c866cc42cc3365ac27f18844eb5d3c9a43af8bcd93226898f2ab05259f)
(k 7 12 0x1c84f2b084d3048bcd97a93e3705b58170b15851790f5331363e605e6ce427e6cd617b21bb9c6b0b251e557be0866c4bd6fe11cc40860b9baf871df18a20302e1c76310f0ac23989b81281024fc0c8421958dc0f03eac0c1044afa05463163f0f6b0b2965031ad55d786e9f6b0765598958dcab9f27dac372f50a42e9f3325bb)))
(k 8 11 0x6f90e07a7a9285682e1c764a01f3285e1be86ebb1d82c940b00c2433e1d58794c180598831d39303d4162fbe00dad54019880f5311faf13eca7f03d47c43a7dfc438dc3d47d3d455ed90c1ea9e4af20167fa314d0edc21042cc402e4c2f7094fb70909c8031bd69e464cf8c42c3718276310b0f0ec6d829446ff4f53199250f206699a75a7987084a75fb0e60621ad1a606f20e5bfcf332635e4386e06e102f79d26cf9f8410b0e5134d374387e370301554b)))))
(br 113
(br 158
(k 6 9 0x718e9c6138b03f442a30e31deb1823b4a60ec84a588627d3843e93853e8dfc41104be3a02e12be262783a010305c7)
(k 8 11 0x438a49403124864c4d049fd7617c0aa50f13643b36528537a7f10bfa7fbb27e3e2e01a1c25290261d3f1775074090ac123e93c508512fa31cff9e9b1fc7f4900c1462ce8f242267e2f3e017a31324f08494d09426ec248de1c06961c872598f9bd8075600e1c0f31319f662b224033fe14925c722412bfc3956252905fba5932ac97720e6f4940c5ea1d464a1c90202afe8f9bd8f62579171f01))
(k 7 9 0xea1b23210212337870b86746f380b91b3958214b3f9b96808cd919ae02888d8495b04842116f919f8231108e3c0891cd9be1d538db399e529bf5a2b5d43f901e70820501b9234b033d))))))))

set_option maxHeartbeats 0 in
theorem closed3 : ClosedState (140 - 6) 279 (0x20040002110000000000000000000000000000000, 0x101286001822000000000000000000000000000000) :=
  (br 111
(br 186
(br 90
(br 127
(br 113
(k 6 9 0xca27b1d5b4a03ca1ed0c6552bc9285eb793d943b108ca7fb01a50149627c19e7264c00884796fd8b16a97258281872c92bb9)
(br 77
(k 6 9 0xc94700ba664a58cac92dc180f31f30ff823cadf26028e4ca64d59285d8b0183aae6495dc812dac1847b93dc76d40ee6974edbc0ee497a8f757882faa178df78e98f7b507b3)
(br 86
(k 6 10 0x3e697926b1bf41782ab94a6b17e500f5bdc90172101406b5ac4f650d1ec2b6b16e0ecc2b6d402d610d3d2f4a6511f20b924a1bf62cc90d324ac0b808f664a58e942971357b9)
(k 7 12 0x279fdc6b00a864a07f20b729656084944f0056ece0c2b52827fb0decd69ebd650b3dd358183a6b053dc180d6b00543252b17a0292f58c3b31d0b7662d92b5c1e4da800b4b58379ec3cc5bc9b38309eef6bd00e3f63a3b0921e47a90a2f4f11fd00e3c05946c01002d656035ac4aca0e994378a3eccec12ae844d622d74226bb30183cd))))
(br 117
(br 113
(k 6 9 0x5c1c672e80a5d2fd81204ca19405a593071d074467605eb404476964c01cff9052e724217c4446d9a95e340774e4c574f0445dc4489ed5c2f9110f904f93a5016e435db0301)
(br 104
(k 6 11 0xed3dca5011a8351706a4c3b04d98381ea097b0f6261aa4db49c0135414b72faa0837b7c879adc9a6b1a097243b45025267b653acf65986ba63b4aba27b84f659337)
(br 185
(k 5 6 0x2e45d03a681a648e6e4ac7b24c34b327b79260eca01c745d3b45)
(br 203
(k 6 9 0x3cdac08ee2f3720850c972446e48578d0d4aee34a9a0d61d3d879a78726bc96516716251223a294101c7256c945)
(k 8 12 0x1d031b8471d1dae82e3b1b602f28698f663a0e1a8458683b889c458457c0d355d4d234066483994274967fc6a561a8c92b0741dc44e45802ae729ac6a688e250a50456c9453f10bb72650344a34de4b772564ff84a6a5c844b64f7701c9ecbb602e8e07cc0948b3473284f0d31ecc1c74073b4504c4904c0a8b0706fd05431d924adc44e25cdebe1d924d5742fb15ebce5358d4dd5)))))
(br 112
(k 7 10 0x6879da80e36ca00f66365601f3ca0e03b7b80ef4ecc1cac1da58bd69d9839d2e50bbcba65ea786879a29ce396f4410f57f71837a2f139c1eb6e09d046e2a3181ea6e23a65bb546eae89d046e9f76388266a970bb3bb32b2d94a2ba11426e570f54d)
(br 152
(k 8 13 0xa6aa391616ae2fe17f6d43cb57505264470468a2ae7f6ced40c4ca42591a2c45cc9c48b8d6310b1a990cacd9d2cf540c4c5a9582f38db303c4d72fa89e2e27e2079eab352c1404069185f681053b071479a2d0b860f239580138a170cb547078484187a82774833b065079b7991dc59b1b66758ec0f334afd4b3b7092bc32a682a1a28408c87c80a0f1318be1fdee88b3664dd03cc3c422060043c481cd8d07ec1ea0903fb4e67468091c8f3b714b1d)
(br 162
(br 77
(k 7 10 0x59878966de61053ed9259b28fd8bb025283e2ca02904bc51c490292e391189da8b3d3194b30f101eeb30f11fb07e25659e4b798387d08b798df68565813243297c50d8e5e28e5c88c078789f4ca3e23883cb3850e40eb36fb4fbb51d)
(k 8 13 0x11602921303b263b928ee06d6db707666a2cca4021d41064dc03d5ada4db698bddb4f6501e76a1b668fefb7061a6480fd83c60f2405a5210848eee16db7aa6a8d87983cd00f393a50fe6e4932e5fdf6c64052c35054140f71b9da0a1798926f3084bcecc8f4587805210143a5b0174c052f275425006e464210d4133f011b07e42014e41324d980e68130f504ce461c280a1e64a3826051166a3f49b3010dc0a426183c8e00f36bd58db31db52b))
(br 102
(k 7 12 0x4c0a0e31bd938318d83a05d5078d03c4c655e6cc82a10ea88a2287898cca0290da9b82a1b85d20838dd14054d2f1194253d996ec054d03c41d65453f123465373c80a9b6a1788dc22d0a086e2e50cacab1d87982eaa382fa2dc41cdd1d98e643eeba2c6a15b197d7472a68fc44722ea8710f5bb3711)
(k 7 12 0xe8a3fd1eee46ab346ab67b5d8394f73d8150c941d939aa0f108b34c7321799aa926e19443aacd8db303c42b6310800c5b18d8020dc043c43721d526445c690932039a1ae0e08c7476321f20fec746a8383a323e61d875d4497b710ec9c8b04a9c07dd1d88b3f2bd7c0f354925c00f29fdb1cc8ce2109293190137114b)))))))
(br 110
(br 102
(br 162
(k 6 9 0x2889e0a22c1435daa8abe6b4d70762ca25a8297e828a2e4c51a10f32783a1306116a2d3a12788b17882904453fb90744f7b0913)
(k 8 11 0x15a28e28028083e6971d717b08a830f501ea09977b9908b0f30bf264de92ccf6122236c3d32e197e88a6b3de2a0d1d742af6c8322d08a28b09a68799b61d83d4869bd23d994571aa6a795a2fa388e9ee09d98ba477d005ecdf32813712ea29860b5153dcdbb3831d0907194d683194210840f06652f104ad683b54d0846b41cb9060e363298a04ae49e26d6026860cb41a85f60a4a02cb8ca8341cd0b))
(br 127
(br 101
(k 6 9 0x1ed6c2531f94240f50e2ae351ff0dfa09b397035f4ab8f98ae0bca9a3580f38b04d1606092d03cc9e4537e8249684668f98030f304d0811e9079842dfa09e593)
(k 8 11 0x650149aac2f80a585d47108be4f0143024254d0700305431341d09498952c16a28380157014d5e74c1b4b8054f709e0af6862e44bce971040bca9602e5a8a0f5a728132e2684b422e5365de45b0944241e50265d2c72b2812015348b09e5738e50f32cc2685141f1412e0687720069e0fc0ee50c00cae9e8a0f4210c9fa6a12e0a1e6ae9a1725ee97077952c034312ea10740f38be545070913))
(k 8 13 0x1cd0a4e0c24d9d787b3932a182053d53c1e7420e0788276b565790c22c3ce841c7400a484c1b35004831d41090bd012f36e8ed0980d58ec00c062c832cc1c74240380c14992d40c4c831950c430e25a120e3a218052d12839da2ab932048c88b0f30ec0767e90e54d994903ae21d9398a8399091101e609071d899cd1341e6091901570410296812320284ccf9a02069603806071d0263a01cd407b67e20d407b657aacb3070f3b517436c8a13660e108740c6c508a172b8848388205032d3d)))
(br 130
(br 102
(k 7 12 0x570181ead31ed3c456df39fdc3e417a389edbc31143d4db0bdc9e8bce0a515eedc0fc436bb93c308a12f60768b261ea2219442da0300cfc47c5314da50c1ea8ae3f0f91761200eaf6c3f10dc98882104dec9d32179b822475d0fcd55a82819788798a1250be1e62fe1ae82509cbc14c612abf381f6f6238944721374d)
(k 7 13 0x41b50f33d03c413651947515bc0cae02f10f383a11761e726da17a2c1ed68456f2197e8195c00c827a1e61143cd2db79c2f0fc0c836d00d7601b79b4039f52f11bc97379426f4cb049f5fa4b9bf4dfdc1780e5cdf3eb6e06e0c1907abe413f972a1aecab092329625c1cb837450deedbc442411024220fa65d54fd04845bcbc65570c6ba9d3885e20f94e8ba23bdb88ffb9c21a16d4d))
(br 102
(br 85
(br 101
(k 6 9 0xf59f300ba1bd1343d43ccc70b59a129660e9a17d207aaf42f96e38074d0b4f063eb00e03660985816a7acc1c75fcc169344cbbae045141281cbdc3cc5a4d5f09)
(k 8 11 0x1747d4b51e89ea07651d1727a038169eca027780b5129114ca13d0d8e7a3a09e16ca4fa8d70a7a035a1ca0f54d090ac7fb4501ccd010140123a885a6f48ca49944de8a07a9585e071942c5100f3ff3f235c280a687980b0503d8ccd25c2d46e71407993c390384a284f0b13c2595b4114249e13d14bc67d4114bdc2431a74ad3cb40b42514ca07a958799ca0f5004ca3283f4807453580eca9e23805560703ec0eca1e69a0528b66470088e1f503ed16ac3f0b62cc60b3d05fca3f965b913))
(br 65
(br 92
(k 7 12 0x1d9d2b325027d2ca193d24b072a00afe24a749d27f17593df6c05d32fd1d29ab913431668a27b289fa0f53979142db0f311f3be21fced80b02c3c45f68e2772172269fa329143725d34fab03a3b10817d5168082f0132a68061fc929ce5f6a1e615ff1ea0fe6d57d40c129fc85dc80b01114451b668b674450ba68215fd81894c92fb5e9ad)
(k 7 12 0x891c3cd8608f93f9dbab2b5bd420f5012de0144f13dbabc3030feeca025152c1040eb5bcad2b43cc10e29d2da4e06bd2daba9bce0dea103179482d6b43cdbc9a3a0b6144a410b40c044f0b9068e426e18343060250d946097d1c6492f5825012b4845c251b55a5e1f34f4d0b))
(br 75
(br 101
(k 5 9 0x186176843cc56af684e956a6838ac1ea02397bc59863a0fd201e7a60197b83b68225d3709)
(k 8 13 0x163e56637abdb1b77a7a6197209a7a7b81e64fdf2e49e4a56017265fe9e41f7c792501e72607983ca8160f302d4f58507bd650137d324741c7284adea0e9709cba42520c37907650f20e3c85e9f617936a07d8165e619932a64ef8f24a0e6a2f4840e25374d1263f8a5eac3cc0303f493c27fae81c4083a9e20e0383a8123aea7f8475d0741c174c468ee4c018ea186dc7c879d586e13865fa4b9041f63bc503d40bdc24b47482a6839725607d53fcab05378f41d030f3131ce07d80c3ce4ce74d0e9b309076d45))
(k 8 13 0xdbce2b39c229a83f28ba133e9e46687a885d03a2995b43cc129580a06238c7d27d3c81404a28e838f20580c1413d141c45031d1e4031141c76be6b465002f483efa685d13c49fe05071d451725613d141c050bad08a0297494ac01808c7d210be9e4e905114741f6c47174040123f4852217d115e400bac3c401108f88d55d01c082807df1740503451dc32fd1145e20249e0e0b1596812f493cac0bef93c2c0c605e5456fd1153cdf328051d45e9074d03d45605d7c7e050bb91343))))
(br 82
(br 85
(k 7 10 0x20c163195cbe021e845ef07304c14c8892e9a02319bc6083b6b1cb7949718f6d8a209767f2e500e852e277220ce42382e0c1d564a3792e0ff95816debb132bc45076d09e6f034b9220e26eb89e6f5f83b3)
(br 100
(k 8 13 0x109784247030062616008012fddb56803010be4860cb90059cbe271608eba132f0fc0c1a89858b9013976c9512c189a2717d2018b9c3041030ff1fd4babfa65fa0bc74c4ce549a560c0315c410305efea7115e344103af9ad30c03ad01e577f52ea34350307e1fe632f85e997e9ca01c9a560f3d41a95dfcc576736c3d17d680707262960e54036d8075a0197c4ee45f00c5701d7cd692e038324406262b974608795e34b72f8582d41032fdd34f71d)
(br 75
(k 7 12 0x229341c5b4b2ccb7061660e5cb2884992e8dc44f43f9166beba410b07e411bcfa8417d10474192742f1d52d37d3036f04d1604c01af882d1a5fba63a17cb44ab6064941fc98c0307cee9969b87a508f4df8a1e8981ff5ff114fe60eccac04a3274cb4fe4ac9b06698452f1150e5d345111cab622e987993a41508d33de52d076d)
(k 8 13 0xfa2ccacb30f372c58ba936d02daf6d20e5cb5668be372d6f325b637a683b955c8d8ae4d08ae7342bb7c9342ab9b51bc2f94118dc4b4ac50abdb483971746e036f36cb96d9375473879936d405c3cc9b2ab32bee46c4f7194963d0b03e6e72fd368084fe9832d2b5fd142af6d2b65c5d03b5a06169bb78764d6d89baa1d95c9b6a59ae46c372858cb4aedc2e8dc372f6f07cc4d4f0ff8222de72bbb6b))))
(br 86
(br 112
(k 6 9 0x4bb58e43c93ae75095b5827e85bc9cf48352f07d8e2351ff5085a9cbcabe5c3cc0942de417ca95a05bc92b58f2f60fb4f)
(br 152
(k 7 10 0xe93a68474ca92c7fc1dca9e556dfa4f09ef27227bd811f05e556160990b79b5149c8070b7b9700ea2e698c1d5689de550a5c4c2ee4130ac5e0985c5a78fea274c8d37f50960c2616ede943)
(br 127
(k 7 11 0x1416de556dfb163d8889fa22d7ccb34fd7b6f12e4b844418ff9af4af989ed35684f35134fd0260a3f07cc0a6a116fd430099af48ff805134f31421a79bc4ce40d4fcb91075f64fde99d1ff275069e0ca10affca92d0b58131ff7b2b)
(k 7 11 0x1f8131ff4ffce85f63353e741f66a0432ad7420e5e4f6de0d50c9d07998d9a212b0923fe07fdcbd2867493237496f114b09e0a0f702686dfa109ca97631fb14029c5aa3f436fd8b1bc32b7a7e9a80efa492322fae97eb14443a674117107b9d22d8799a8ff86a18c0ae20799a97eb179c2e6b5d2d67b6f11686db76827bba5c46a867b134f2b2f))))
(k 7 11 0x73d00c036b4b01ff2781bdc982f99a8585a6b036f1bf42f05c587f70b179a81ff1509e0a5a068601f206fee21b7eb9ca10ded67baff096dc0f0196a6a3f9508a83f9509bdacf65bd2087ce8202dacf67f2a1b92bc7)))))))
(br 76
(br 127
(br 90
(k 7 10 0xac0622b2466c191410c1e4e292859c18078322c297da9e4c0d8963f61dc9005b94b2e566f2d635845262500a018e86d742222c1406d7670602005ac679352f240154e979207cc9eebdc9074517)
(k 8 13 0x106232e9209f07260a959bf1c16839c25712e2ee4db01d145a2a18abe716039a89a22921a8cd5a92be83641e68085c1135d3a0a5a06d21f8d31201d07ca3241d072e1fc959bc447292b2e6f11334071096c4c5841879f9ca34d7e5c3f92b115bc4524378896e6a6492b16253f0302d72a581da41762cb87f2562a120216b952b0065a1c2d7a6c3250964c214d79115bc011285a250f47fe1400b485a7a0605dac2d69214b0b4bd4a8959412e7e482ecf112e52d7b450759))
(br 162
(br 171
(k 5 8 0x1aa2611370b49d1336f16ba1389354394bdab34b51b0513ab5c92546c13cd3f)
(br 179
(k 8 13 0x6a1f21a888350f906a2605119d0d53c435b70145920c7cd4970fe459352b04955abfd2f3c051a958fe4ea80a07cadcd47d20d7ec6b65c90ae0a2075c1d60a05169e26a1e8df6714f135544fc3ced405354d405354d43cc830d7246a828d43cc3c41eed97aabc90f5935e207c91609814fd3c43cdc4349670617e4c0a65f4051a8950fd8799fb28d89d1135440c59c53c47122e3c5725c0eb85fc93c4ac7a364b9d052d106122240a35694b0f6caab0923e24b5d99da09392bcd)
(k 7 11 0x3f014269e20284f5c05512d7240524cd4460f7db0471f13d92f02fa0f70448d1413cd13a571315c14b44e8caae262b8dc4416b38652dc71965414c731df4d55a8b8b50f36498e594595351d)))
(br 152
(k 7 11 0x7693b5177244899970be4ac4407b8032e2213aba031316120032e2b4d6399a2d26405a44c4b231ae3b0ba13291d92e283dc0e87c8b83b832304f18b04ccd11d799022898b03cc2259e689ae866a789133b16e24e97daa64da8b32bcd0f9011f)
(br 112
(k 7 11 0x89254d43e5e84a122544a12084764ab2128f9582a36c1e66a748244564c9228f83b882383328f4259187f9c04968cb2a56169269516ac87c1c9c0884c039a8a848420fb24c1c45255904a564d228f8bb26c491cc8112de2416af8a84c2409808f845252f64c072d0840f2ab20881391f14228baf8907b5e598749547835f235d)
(br 117
(k 6 12 0x1147c0914a451f072e46b95268c903e999372251f2b7118a139511938566f04c244909a694ac9228f8456f235d0debb093248a3e6eed)
(br 107
(k 7 11 0x1a8456432a886afe11852152e08908b206da6cc3564813c507c8daef941c041f34b8841a84424bd59071702207846747cc09b2812c6048882c82c0a244484b8a38380495b8916135d026110937212d0252613ebeec049086e22de4c809af5d9723)
(k 8 14 0xe43e05c7c1f6144d40a1e26303b6e5f1100736640ec14b42517a842d72a4e12a545a014b5649a0085c7cdc00e1e21e663668849c3146daac600e6cc80216909b8b21f768269147c45690703a12f60e4f6b20b83dc7c471d92a0f71d092b712ac420b4aceca50b44a8a0e4e0ee0e1aeaed906c91b1cb3f26f1cd1a4071f45225ca0f9aa6cc8071d0b49a0226909b88a58760ec354999124dd2c2711246098440664449086a02ba10804dc2400a147cc4a024e4840495d08e49d51183b3011f2b87)))))))
(br 175
(br 166
(k 7 13 0x1e22cb2b34c702ee5f4132c91a5c85c580c040302c4c5c1940cac5c81e606579e01c5e269a1582c0720b6acca807faf8fc3eef9a98c6c1304efec4f2f4b8f60e17d5046a076a37806561d8cb2a0b39013652b00f1c760040e344d0b6b0fb8e0a402074d0b7bd50d52e05a0e68685f5d0187ece3b1b47e01943aa82578d23)
(br 196
(br 178
(k 8 13 0x11f6a164782f1fb47a157cc0734e9ae4044d086124d5f309b820ad34120fa62b82b4d0485dcca8c7073040e3044e0e8a0df07545f53486bb3c1b58506a85b511f8207d5010ca8a2e8caf64785e08ca3d6904345051e865457b073f10d10c8a03cd746f82460463c9d3f9827f1f3852448a2f900704bc27411a484024bc9c14c58130a165708839680229c848503e67407541e1e9aa0269836d4d437e08f4423881f28d9d011117)
(br 170
(k 6 9 0x79c41ed41147ed46510c3508b8a2839f886d3f101e0e3633c860e2fb5952d440848711a84c987e21b204436a1a0efa036d4da23908212705f63fb8147072d)
(br 130
(k 6 10 0x1b4ae15c9e61c4be2d0c4f3a715c938b670505ada0c8321f31682458342d6d7f1bd3a4103e6eedc10ad4b002963e322e2950c8b096e85ddf38d4711)
(k 8 12 0x3fc1a97886d9506dba091a4285a1cb41788b5b42d02cbc435fc0ff2541a821fd8121a233e211a220e0b4acda0d4116a1a0ec008be9df99a60ba4c1a0f79f38f505c1ef1a223e1f2354af72378495aed03564140d7f4f302c0b0d4a8058bf76c9533d6bb4140f9178a0dc81ec0e9a1a8624c1a7ff8e6aae46dae534342fb930b1f02c67059f882f13fb950084f1b77f01a95b5334321f2036d4bc504569785e0b7f2d4f00d1fc9fda746d7107b81a974d00f072905a0e4d4ea3b7888325adb8077d24c6a0f7b52f141098b))))
(br 96
(br 46
(br 178
(k 7 10 0x4ab69c4a825bd53e38202df51b3a6e82d0308ce98223c0cbc4fe1b84516d381ceea8288dc11f6740798697883e44e95865c1032d012cd03cd728a3eafad7c91b3baa8201c0f30d2d47a2e5e2057aa9a19784070ba6afa80109119d350090d3703e54205c3d7d49d112b2e43ecf0fc49fa11390b3f)
(k 7 13 0x880587f85a5cdbc6a08650587f8420bb705590151a0dd1a82122dd04fe1a11c8a6e224600faa6e0125b3a60eac682f18303e97eee83fcbc48d07fea82383b5450fa8dad234fa5fa32844017d832d410855d0bc69d14930b8c9a840b7cea8b4dd1102e2dd50468a2ddd2d4652d9d2f1107aa5a978bb4652d0ff0503))
(br 181
(k 6 9 0x28ca83160b023830f82916821e10564931f350d46e8b0f80ab20f4dc8c4437305041b3512c461b0503)
(br 241
(k 8 12 0x3be881c1a7058882d031822200b040f5634dc0b88c1a2604c5c384647e4c1a23113f00ced0188811230b40c118885a07d71a068ca218b0882206860061c0f31681e390e0f089d828032f92043fc1f47ed1433164380d16088fa068b7ff03fc11328662d7c50c01068065b8e089d81f93068582602c581a166687846221e90b6a428081c6a0803d510a2603090f417ca00c7c6f31e8044c5c09025ffd5a00c260c830bd940184a9d147e4c091056441178983d45030d35)
(br 256
(k 8 13 0x17d4bc49e612fbaa0488c812047fdc1a7d5113708e5fa458fd8958b409f43d27d50c8279a00e04dd272d4122cfe0688c440587c8161f1539b81e2127133f0c72d590448c0b04437d58f0469c4e2620754321b23c9da72d0308c21a70ff422b28873c50c2dc70588a07958b050dd11370120ba54ac16260f82446227e119ba0ff030bc4b90185e2139f57d43cf547d13968987a198b4103f161303cc8c2100442234e089d8112309cab1c1f0b05bf7)
(k 7 11 0x13cc13d501400ea9f83d2f1358f107f43f1abffbb43501872223e1f8146a267e20beb1a826a828b52f1358f0d47e050fc6a269e2028d47e27980dffdda1181a814bc5143ea0814b43207063f88a1903088f8f243256cc3f09137fd)))))
(br 86
(br 256
(k 7 11 0xad41a79a2c597f007d563164231ff17916590722c463e7f6118467e2e90202c73a1187c6ee222769a62f55907d2a2d02c062c0d2b8bc8c14538f60b8285808e24ceea5414805ec00bca54142d1c99389d80b17284b438848caf61a950713)
(br 216
(k 8 12 0xfe11a2c4423538ec140062c7c0d5901e20a57238d05b660b8ae0b01e501407959f95ee40523042ba00bd86a0f10b16a8a773283868991a318f8358d590166a07d0d2a4682c045a0b160881a6d05230fcb5051a80d350f90d574069f88705ea852220ae21ac691a95059b89bf888d0f92e435094f31fc6a4a8b40b01058b0142246ce3191a008b415642382a345d0c889187e29c04d4159f95ee463234441171750ac1b22045c46e3569c011f10b0513d3)
(k 8 13 0x22cfcd515c8c02f54af72234f30165e201f54ce3f1950e25e21231aa5e03160a23564578b7f0073531f2a5d160845fca46108718b0483ac88be50c6dd0f91722c343fb3042ee2463e223a8e959ca829ba09f75160a036852e7e43a2c3711710bc17886839abf880a25ee442cfe869f83f274387e22e20bc434d5fcc4b83774871a87e22e3a6263180a1f8d4253cc3500415643f028d43f028d5fc4051ab3c58319ff80f50d0fb88882f710523b7)))
(br 206
(br 46
(k 7 10 0x81ac68899a821a05a1fe16c6a08022d055901fe2d051f4d4548d1aa718d370470ff46da8b5954501f1a592d410c97d00c9821a284ca8025ac099c01d143fcbc434d40c097383401a28a56d069160e841c5831a129613dce86594b812e76daf006820455cbb418d319ce19051f23)
(br 66
(k 7 11 0xb90100c22c6506146382cd5f64c05209688a65498ac2d31c868acd7b0061fe0531c860b8b1f0d29c7600dc4fa86463d8437b7ff0f68693db15f3a07ad03446da29e4c02d3b54c61a231f7f103c03011d8c60b3d0bd4d60d40c7d946787e4c228490c451f0d0767)
(k 8 12 0xc6050bcae03ad083262d1180a80def0c34bf43286b6926048688e0c028a81a060bf4db26b21064c8dfc4ad00e1e208197e846da00c244706ce164343ffbdb6d5b722302387f8db3434463e2e404590beceaa71f93168418b0a9640b116340c22da90a17dcc83c6c8bcd1f0d08a3e2093d5072646fe674853f4868181e86bdb6c03adb90356414e8a1b26461d54f260ca8a7e218d16d402d398c6c34078ad5148c7dfc4595c886ca08a1a06595c88e842c97a9a41ea291c98759300e8a1a231f673ff)))
(br 216
(br 46
(k 8 11 0x4774913350481118d0458c15828e2827f4691a1f2b23f8028f8c888ae04a59ceb9af03e405111f8d2305a378d354115ab54dd07f978a290207fbe856598d2d4105e211dd4683fcd4dd5a86993159682818036933ebc118350d94348380686045c4438d1befaaec240e4b42d4f1fc849722d1cac808a1a28e434ac0499abbb300ee40465228680a1150c0c8c02242014b190112b0745171f13)
(br 66
(k 7 11 0x1160182df40b274103e4fe31df416066a3f08c018f9b69c03c71d8280607a2c6c7e07f942e1a5959a1a6a31d4e062085be8987ff7b086f693db2bc860dad08db4178818bea5ceac588b7f11432821f23e3dabc3d8695806a2ae50cbb6d1f137f10fc01918285a8187fa2cdd4587ca080e0b7f67)
(k 7 11 0xb9af2e5ec0520c988b411c4062200ce20e261208814591180eb4232340c0520c597e8464684425b40185a8213061eee434a5e787d46f28f6070d09137f305abd868186d935900a41932302086bddcb3c4dfc449ac88c03c52c142d410367)))
(k 7 11 0x57dd38bf801ea943baae729c58c4c2f2843ca101a5e5771073f0e247a04e21fe0647a86d270187f8a807f75aadebca23c0e841586b88981e811c4bc42508fece2060087f671a763bf98712f01b3c58298e4f30ce1f207b834bc40c0f715006850d4a80603160e20f92f01808e20b171335)))))))
(br 109
(br 127
(br 86
(k 7 12 0x252584b066f0b3920ba2838561fecfdbcbd48b047054f70ffa304573ba60beb82f480b83a2895e44d0c011d88e0ba1404764a0e5278289a19ce4f2b13c2e1a5e0ff6f28f2e6f894360bfec9252b41992f25f62483e23c979898b90b582f09fa272e8e1ae94842f4b992421a08fb794fd1e6e41a9ff9c4144d0c09a2a9442de1d20a6f1313f594e9c90739)
(k 7 10 0x5ea32494c9ad6b142d7060d8368613cadac16b251ce5940e4340eca053d20f5651095836a793a079a098a13e956a8959bf3d646b1c839137d13cd39d1ac736e6f13cdf17d21acac456fb309fe9e6f05f4f2b6b1c9b90637c8abd05d3ff3c1c27a7f99e6bb72b6d09))
(br 171
(k 8 12 0x13c1bbb95a4759c1b7837272381b2f535d9837bfd17a90c370be6e12468dd35ac3cac04c68134d3706e120288c24b79ba6889a666b781a58134d4985c0e2ccacca83030dc9e1bc981c3c7701724893cb2a3868098553ccf5f09073426534c9e5627e7ac85a6993ebc964609e932397985c4771591748c37cf593c2e47134d6d06d1b848076b926788eeb0b993026b2b2d0d65603b28d8ca3584dd8016b0389c359581c390bd2c6836395d4d2f)
(br 163
(k 6 10 0x6f2b6b1c85611c221a2a03cac071b132c82832a3868bcaea203d5ceed0d230261204a560d83e780e72b208b4a4d83236d)
(br 179
(k 8 12 0xf941038231b8480e9a4c81c3d2c1703817095c4ac419c8390a8f5d4726423370f0d0e423ae81cd2a6c29282b5911a0a5c03d673c1db45d429cf2e268241d5c09a681213134120ee257ba3ec32b59581c03ccc64288a68bd2c687227a8d8658b815d2f13c1f904ad44b73e8d6ca378ea1acaf55443ced45bb885efa355449eaf3651b06d498176b2b9dd30153c051040afa47a0445bcb404c1b3c67c086c0f6b2bcd03)
(k 7 11 0xe4ab1c8736702218344f2b0ca065d1956656362e96aec0e49434da15bb4395d2f4d4708a0635978450317d58eb4500daceb0b85e17d81b5d981e00c3dad945708abe206736a0724eda37facc8a060068b562eb297c08712b25c8332358e417b2c0ae8d61f88736a8a1bc14b40d1ccf05f09cf2d0345e9a0b82e86238e927b9297e8da12818f88ca0f10f39450729)))))
(br 197
(br 130
(k 8 12 0x1343338ca761daca778207d8ecbd1c83e2d6421d9d66b215fba70117581449fd32094fed3ee36af887e1313577d6df21d87f4e7f930134f26b887e11a72f921ad02203194345e2360db493579e9085e21ab84eadd943412a6c1b69dae835d586826860fea91e21f52243e8e360ed0c644b3680f50908e426e1a9a0dc34528f9edb47b76ee0141f41452b86555b790cbcbb6d194239c99403ab450d29)
(br 158
(k 7 10 0x1e8260ef647022ba40b380397da780eb2034dabe2a1bce40c14a487026c65f6d01c26408a829d97a6b0dc01ebaf89c86e3fc5c090effa1b91a136f917da40f0a45916c623c3c48099075c6d0aa2c26be5ee23904269e22e3422134d2f921)
(br 144
(k 0 0 0x0)
(br 102
(br 65
(k 7 12 0xa46707dc08528e3b059176cc3b1092a697888a087ac8a10a3a6ea87621204428e36408ec439b8a1d8ba52368dc84fc4098fa8ca211db6869213728c281f50a5947ec29b52380d85b487d45d47217d)
(br 32
(k 7 11 0x41d68a256a7d9d893bd22816f67a5e914455ea7b88aad7d114140fa2b697656a68592ed391d15ec1c0ff5863f7a40884760b4fb0ad85213150a769ea0fb05e10d1d4e8a2e8f9484f71f4285bdb283ea02a7e407022f0429ad50ed4e3fd0ec42be236cdc50435a470bc2125a705be8f6058ee241ea2f5947c4703ee9c073b453f113cc3b0969d64061757c55a0b0de9c513b138539)
(br 21
(k 7 11 0x1942907d9f45d858309672bd3d97aca32a7f8d80a00f4e74650260c3f10d9ff81259d3b704c2a1f886cffc0fb1c97baf83b1b51db03ffb71f07d5eeec2ce04423b25cd0ca328f9ec724a0844c653b8fd98725e9ed94fc44703ec85f446821113feb8f8423b13854d)
(k 8 13 0x7e054486e05d71127f0ec153e740fb01a75bc050163f40498d1577076e056d4151b5f19a1617d9da88f60489a3f7e2229bcd7165de7fa3287cf639254d2f1194f64517aca144ed157ec3b10af883b53b29fe8d80fb1c92914ab7bcdc504d3902595b42104cee1c21370ed46141ec955a45070ef86129ecff48b5603ec942693c270d94048125e29a56b0c211fd178d845252b70ed4b5cd397d1941f61144537abeb01f545ab30cf407dc8b0d95ec27f8db3412e993f6c1f44a692e07d8bc2925a745393f1))))
(k 8 15 0x445d5387c93cc08c7e8229f203b6ac87e0605d418b0916e22865be2c110174f5c7c6d29d9a074b04232288d9eac8d3288c839d33f115011d71f2c8cd1c317763e0416d02eb8f836dd8f8a8dab3a76e0bc5aa8a1966832cd3ff5f1a4b2a20586729811dc528e17d87c5027607d13163a8990a692e282a01dec72520fb03ec19392104206084196fb4f50fe85829b523884bee48502e640fb03ec7f995f1070141f76a07c4a51c3b9fc523e20fb21257d)))))
(br 208
(br 65
(k 7 11 0x179491c24908ec4711c86941f523bdc6bb410b48218b0bf022a8e3d08e1ada11ca55d7408e82110d290292f30f1042a0a96a381a0687887c44484dc5b9bcb408e468a86104b45e11c8d15bc03d947ed6a8135d6e8e1a52088fc2305210300d8f8697205c6c0db51f5f3ff0b403048697b85a558f6ca1a9e03ed46d3b05a1e17470345a04c347c43617214d0b)
(br 54
(br 196
(k 6 10 0x921503c1f0b08e1d3e4208551c1e0a93e61c24130a9a89237848960b438f85e10a58f48c448711ab83e236d)
(br 206
(k 5 8 0x2450e98ffc7c07c8f85493260181409351242a0a4d40c9403b97d07b841032d)
(k 8 12 0x1c20984813248486e462201ef4e22119f818fe118887e57134d0ffc01828fe845736825c41ee02c5c1ee6a04c246a118b40dbd3c449042d2062304c035d9b504242bbf84c570476a060a4388e8103410541f00c1f2048abec98d2038f8b83dcd53c24bf82e09248373fb231106a471703e4e25a269bae04c6d7608a682e0274e2e8e16778b4ef3e8a7778bb79838165701826050fb500e041304cef1117472903dc5a0c919d81203104b4093340cfc1700a32032311219d)))
(br 32
(br 196
(k 6 12 0x1121dfc5d0b829314fa8eba3b410f9279807a8f88a489727848da3e1942c6d43ae8126e1a2a1687a650d05a9a1f01ea0e1af206b683f10d084b61c4c105ee642119768116f3723)
(br 206
(k 7 12 0x4d081ead3064ffc7c379a62f53ff1f9300c0a278ea3e6a04942354f0d48e01c081603211f25016e5f45a0f705ea165d07abb443bf87c82f53ff0dc2405b90146a414f8b00aba32858dc540f4c837450e4f6ca5221030d00c0f0508444997f3b46e034123)
(br 96
(k 7 14 0x133f846067e458462d03050e40e3d21c46763e8dcef4c813ef4caf89e8ef07b29de993d1fb0bc060bb503d0e038121c4676fe60dc3d0e2e81c76220736a812903d32040e119e8ed9dff49902e92130b0659a0604ae4262308e8129034107c46034e4ee2303050821123379fb)
(br 86
(k 7 10 0x10c582892fe1241c233b12484441ed7c41c2f2b82ed402868b4467605c147e42261fcfc230502d3201e84e20a059c4fc4e7ec118423e0a4b924460ba1a173fb1a8f8889222c340b1707b8fbf87b1e4f70ac50d0848e2e7281742712d13d7)
(k 7 12 0xa5ad342bb08e4c3c8b88c7c369e41c03c26cafe632bf8bd8682b80e85a45ea0442641e51042742121261e62a0164cf6062304c6d0b5ed04243402f7b36936838498e02c1c2d8369a10246517abd8686d410f61a230593176072f0595c6dd7d8bd4345da088abb056d1f4fd7)))))
(br 43
(k 8 13 0x174bc150b1040c2ecbc966d1f104119d25edc155f091d4fe4083ec853407f4d7c3ff35f946da107c132e9b8a4a0f70160a0162ee427b48432f36827bca185a6898da2a1bf1cd2061c91e857b0da8e162085426523b2cd0e6d03c472813721092d05a8e179487a470b1b4112f0140c26e48642c845c0861c16b7818483ea811923e8e0dc4406429600642f297076328626b7978654301222de7a2dc9b32036d23)
(br 86
(k 7 11 0x15c6282c58218704223161205c448d17abf8210515c811d9abf8475c40ae5f4a172b6c362c7c03c34da57050ec4222460452c3f0fc44bc170b490843e22fb03c4214884fc407085761434213d8421e21b2d2648c05a388e0b211713)
(br 96
(k 5 9 0x599782d940d1782ed42cd94bd0e038103cc772d4721c46760682f511233d)
(k 8 11 0x17ab1c930f685a40336f382634b9c43e5410901e62a2304c0b410920432a0cb51c0c3410427952ee708c3b1084868210312c8c3b0fc842408dd8647f4e7420c26846de72e436a08488c3427cc340c927391ae42bc9902217d0648c5aedaec347cffc068181ee920684896a123036b5c9176ec323fa76e7080f3a16d86b9d721921a57b519592360ed2c16323e0a924508a8492e0d0650c8c5a87984392191fd30d292b910c8c3490e8424368a8f626230d2f75f)))))))
(br 65
(br 219
(br 179
(k 8 12 0x61f593c9d26a385fd2f13a268ef6ed10a1307c48444559798790a4147370b7289f8f89f47d3ad6702bfa0b4bff1bc32d4365f5a5987b1f67b0be428e68b5a43f1aa4e1d58b78b23fc1e25a3e9c46d1c0c179a16cc7a018910f10dc2a3ae85f850fe91c0517c3fade217be91e3f43f1042df61fd17c521f6acd1f112c1347e0ecc5a8b49a1aca078fe38616a7ad587887d0f103e406de24913a1e2f471b0b)
(k 7 13 0x825221030842c1d884142923bd81f179489e6929d1c84dc4091c473f13e948471f9b814840c59a28f50a22c851d74b316ad356339f5947607f1abb56921354c94d1746d1c2c341ee23bb42384484dc3d1b47a8e575d08e520fed4364206461b8de0607858238682d04472f0e2b7471040b02065217d86d02763e86c6517881e22fb8b47212d))
(br 230
(k 7 12 0x8eed023b7979480d470344484dc06a3e0fa0948851c476d0428e7a11ca4813b575d10a171b1bcb43eda80d7d07b8b6044516e8a1a231c4825a8e521f8156e015c56e9d2f70fc0a9e448fc0ade42060410f104c7c5f6d4760345aba1689a1a52325e45d1cab0f8016ada5061a5ee036ac3e9e00b72fa04c058b29c45a48e1a174d210b)
(br 241
(br 179
(k 8 14 0x2582f663e209e8172f3428690b9798d217850d2050a16824c68de15347f42e9608eec5a7a22134bcc9602e9b1a5d9d1765c1ee0be582178d20576155c25d7bb0c5924958499d07c5040bb192615ec3f92148200f1abaf78b212f30b9b8781e259c09664e9036e1a8153eac051ada85d9d17b80a9e51d5db05e786af0148424e1c283c2e363e871178d0dc572582c09684248c294e1f9a061082ceac3c70e1416c7e96acd085347c41e23fa0c63e1f20d29a4f6328c580c1fdca48785a4d170b)
(k 7 12 0x462d3e83eed400ecc5e5302174141ee029681e4676126346e03534beed014931a249b90aa75d110ac16d39b879028b00bae9e04c0bb6cd16ce9120d8299a7ede0616a1b690d29c5c1b2d0b21))
(br 127
(k 8 12 0x781a8f889905f6d40d869d81688af82e0a02be86f1ad2e8d908291e7149404d356a521a29c841e17cbeca4b4050f3934e64948ba38fa66c283c3fa1bc614b90f29cfa3fb1fa0140f0fee4ea8422f8787f6d41fdcd0be45829085ac58287a68f883585082fa351fd014c9471a878788289248f862f851ca5e62f816e43c1a88316d2491fd1b07ac9d51e456362f968ff6b30050dad3c85e1f4bc94d1701)
(br 162
(k 7 10 0x22c6c6bade04b43eda87d11da96e5a8e208147e25c835f41ee20814b604a4350bc6a16a394805a70f29c6f35170b41bb38882f35d35545047d0bcd741b67351f56a379697211169ff92e570889faa2d5fd0581010226e09c490227c5886a79d0521)
(k 7 12 0x2d46b82c0811458282226021482e4e8980a38068023ebe7fe0f8b51f5f046774c5aa74da029e0095c4584c144280c4a380a00899a82e2d1d2261a229a56ed020a38688e5e5200b6ed5472054e22420e22e8e3884c44170142d412f30f01370430a0b4ef0a195de042d4bed0502522147085013511211a0c285a428e7a008e22f3476d1027642a04044729575d))))))
(br 219
(br 43
(k 7 11 0x2091d0e0d944219d0306c65390b0dcc7030de062f2905e3236839d869112385f7d63e91ce436420befac071b1c859683dc0848e06195bc3b83870907706da3781c908ca1979320fb3d036421f54b23)
(br 32
(br 166
(k 5 10 0x4d72ae4045d01c9875c9af4c77b5d1b8525e9ec040c17bd858685723ae81a6f0323)
(br 196
(k 8 14 0x13420c59242612f620c25a42e848ba0f9d51f1248713204bb160ba727b0b7db9092f624a69a43793d042a1202f24094129c110a84ae8fc983dc09025ecb90e30e12861e886070b692d09aad25a4c871b84b48120141c540b0141c4d0c174262c371157454991b85e16048cb7aba267200b7b0603e41cbd5d2f42d943b451f0bd01038e60c074509ee20b3d10c121785b2bd868268f5ee65da069b80110a18c83d2f8f58234eb320c8a7b475d23)
(br 96
(br 256
(k 6 9 0x13c51330e6719c168f17126a86edf21b9196e061f7542f1c5130fa3316820646e1e22e4c1a163e88c190d80819f88705ac9aa262321c17161f80e45d50305)
(br 181
(k 3 4 0x1f403051b87a6523)
(br 46
(k 6 10 0x53f124278a0360a060688c4f54231b87c81f5592484c3fc1f87f88204702060baa02822278affa1f8d462b544c40ea83fc0c153c41c88cdc2305b7)
(k 8 14 0x3e9f8bb8a0f888e1e20b0e566fb1e207f814267e21eacc3707c85f2d503398f0fc6a054f110413c51f8220b057fd10453ea828027f350870ff09cc9741182bfa83e714088fa07260d04206467e1ec735a10ebe212c7b307b7a4b195ee9c1363924010f100c84210388f58721716023171218e0b7d8b410fbaa3569c76220a458ed0e03e5044cc71d82e287db922c22039300c34fdff41d84cfc6a1186a2603054f107e92a708cec0897cae83f2fea48220b5d082030f1629c76ca1105b77f3))))
(br 86
(k 8 12 0x458938b7f1338a260981e574f30862c1422c043cae7e01b167fe0146e1ae2890422f0241c0446118c68b090de52cc1b2e221a8be4351f8f891eb4e1a8fc224280c58760a0153ccb20ec148c2e8de9c1716088d525fc463248460ba602a2c052367b7012678b125fc4f32488c0f8b3f1163e0a1940902dec1c343b231692e85178089cfd857710af8a264088b3fb630425d3fbc51101a22570861e24712c8ae460fef1457711f07243160a04acc7f930bc1f61f05de97d3d8dc0a0e1a0f735d7)
(br 206
(k 8 12 0x5c8240f711d0807411047fc83a19308326024860eca35d74c61182bd86818c0a1b72f65c88e845906ae4ac08b861f31cf48682f50d59930c52fb3a98b4f2617b0fae2fe8862c8b0bd75c143483228648c7cffc3b05ab439b308d0e4398e2c0bd63298ca70b7b01c5e8fa4cf61afe21c5fc990dc488187458128e8207b834d42b0041ee231f05d70bd405368f83bbd23674f03e67d731805eb83fc345a0061fe823501871a40d39370360249ac81c9f8868b4541450826bc208157406191f23d3)
(k 7 12 0xa029a8fc04052d2ec8c0382c7d262b026057f33f8bd868b5215043fc8902d03a10501b2609418b126d2592840a82c99ec34130a84b881b5ffd3fb1e82036242f1418b0bc45a2bbf84c032381f3d869788560d0f94100d0e2ae200ef56a4f305e20657710045b160a0162f1f932b4871bde836457b0d354fd7))))))
(br 130
(k 6 12 0x91e8055d6d0643c049b57c0941870fd8ad711ebaed12c6674108482e84b790cbcda379e86e108ca5af88811435735c25b6a4c3e2e9050e74a2014b405456f03)
(br 158
(k 7 10 0x211bc86ca11c841caf064ee0e0857c0890f798a710557d1cbefac01948b20281808da873b8100c166d0825f011d82e1c38818ec430b051b05d09830da120e438150ce41300ca4c7104be120204d0c058301fde47070b7b)
(k 8 13 0x7e1610c381488674fc0c4d0d524b23252cda6f06a2646fae22969a3e0989a22120495a7591d2cf656570a28205144fc0ee43da68574d690e11243cdbc9af6125a8dedb648db34d7bb35c3b0589822929a3f66020457c7f289a8a27e0648ab2034111c22870e442060ca369ea259c9ec2df45912451031241b3d85d78c7a8b2208fc0cbdc018647c4ad81065edd43f0076e821bc649a221202023ae3e158a2dab2288a86a1b88a482a138b260f7)))))
(br 230
(br 43
(k 8 14 0x852c0c23ae8211f032f06c721617803812114a65390b07d8695c8447c408faf8b36e2ca8805bc81ce4f61d886053714941ee34b3c59b710cd2be00616d259083aa44c5847417106e273a11d06dc8b11c5421135f092f7165761e82da409434f06e87258bc85bcb4210bc1b90a58de7a221dab809211dc3852448fc0a4206084dc16bb8a40c811c9ee64af02213063bbdaea39184b470bca40140d2c5e4207dad0169d2c847a070b17)
(br 162
(k 6 9 0x38411b104b51c3d5a8257d168451e838ba38588e4e94605720f70148c1311d04b5052d29017133f1a73a6f0521)
(k 8 12 0x3689af81282049f8050b0a2130b01706febc202cfc821202c141f416d47016370fc0afebc22644c2d410936c38da238586b89a69471403e5043d515902c564c1ee00e5e521bcd147a148274e8e162e6a048ba0b1f02404c988c19228b8faf81f9c424473a10c257cbdc1f0481eafae8dc8dbce51a8db8a02564c549931b477b241c2c5c21368ba5e10a591a68883feb8f84c3b2357)))
(br 179
(br 85
(k 7 11 0x106347e3fa1f8b8130b351bccc38507f419174b17cf4170b110141f22326435851357046d724c08819d4b832823fa01b65bffc31021f1191fd48c2c38df22307e36cd492750a2f74ba9c8d53b187c8788538c696a2dc10d4fa5b8882f7d75bb8c08711b05c659a7e0f56a1bdb04c0a8d2d05c640fcd9d03)
(k 8 13 0x15e420670e14650f03c6cad20ecccb022b41ccab302252ace1405b2acc7f465763e208205032d8110b7a56cfb8028d40e05335e369ea56840c7bd682309b38303c0788fed6acd4a9656acc21078d2d780e0363f07660d84637f9d40e04f6f7ac3d05a7a15c223f14d29cbe5b4a962582c1b169ede8bd3d15ca72347e3e2066b87c40a2296322e0b20e7a8321c7a326681f140b7d88540b7de190e57088fe8061117194b39))
(k 8 13 0xdf41f585032522e0980fef292d0ac0f5902b355394817de2e29ca4b5bcc118b42fde0448c0b17993d00e57666164c0f2d2cdd6328fb66f63e83ce4a41f76a1eaccc315ecc08b2979487d604468784f30ac988c812d8716a0a00a9e6de0cb3674fc0c1f8ba02d7ce2b7802c68f880b033a4283dc028c8b836192308cb57c44846d0895c1e870830e518507b80e1b1642b025a1bc450e57233b)))))))))))
(br 96
(br 107
(br 104
(k 5 12 0x3e62e10d783b225680494eb79e34563b9ba7cbdac1b848ad098b2497a95e0fb23)
(br 97
(k 7 11 0x11a490abc3077d5a12531703f03170825a450b486bc0e8b8298befabc85ac25474161e4b87e062e05c3cca63a45ef26171929cb484e56405c74240b45c240ea0acc2e17c74b54f3c0423a5aa629cb4240e8b83a5a5281d190154cbde4c17bb84265564e41c530fb)
(br 83
(k 8 15 0x2f0387981210580e1ac8cbc7413c34409783ec8c1783ec35fdc3e4204425e0fb230124f6f717b89f5fe11dadfdc36dc0851c3ea1a231108b3f8682f2313c36bfc3e413cbc8c1187eba4124f0db71861bc22ff82303c305dcaf9804f2ae40435ac92213262b4bc720fb0d03ec0d0fc7ed1e7f2f230f31b2e4488481f607dc2acc983a2e87d8683ccf8baad1d2f07d91a28e5010e64c64070d65e814705e077f0460b0276079020e2c604fe016c59cbc742fae873089bd390a5f176262c5f7f212d)
(br 174
(k 7 13 0x798b8b44c0f3731ce9e099cc3cc3407058352f986a1e73e0b1b16c2e4f8693e0b954500e9e73f865464190741cb5642f0ba9f2feb042ba994fef9189f26ed88475a02d159e14a6b935f0d4be24f2fbffe1893c369a7ca0c2f03d6f58212d068424f885ae4f842f0b4147e27dac72235f5b53)
(br 76
(k 7 11 0xe6be05c242f8bac82e468a0fd8d41f651c885c6c1d2d25c933501422bea6118a205b5168033502a9829a8af8a66a0d8b6243f48914c14845c86b12051b015145b4602892050f300d145a53118103b084e655641339d180646518165cd1af980b591181607a30f31b005e7caac9261ba7c162f460191a280fb0b533f)
(k 7 13 0x77223c8ec3a5e4a8a6a3430707d98a058b8053b2d074568e8ec16b32a0d8ec34031336a1e07d889181d8e56654390d0ac6e032308546360e81a6a0f0183f40d0dc8c44160693e112302ee68d14074245ccf04ca8c81a23533fdf))))))
(br 127
(br 117
(k 7 11 0x7f79186521aca07621ad9b0359430de41aca1e62ce6c0d654ff1b2547f2c32553c1f7f01c5d147b3399e960b8f80d7b7f096863fbd89e171f0500d7b6501af64367a5966250b3a579038b8f9a81dc31663e2e3d869fa680fafd9a892291263a03862e5263e1964d9d8e9e1289ff0053edec27b281d8be11f937f0520f9d3cf8a54b011719)
(k 7 12 0x72ee0257f4d399504b6ff256d4e465254e43c25126951939210455b2501f399309c946439952937c39450e52c0e536948af24f8fe72322eb22d4e40653c56a721e0324a9539210fd321325b254a9f9c8924aa2bf948529f8057fc3cef87ce7c1fb3182967f09e34a24848a4fce45e5c4d0a62909665ef1c6fa6a0c128ba2cb8ca162bf9ef27e8dfe7e21117455902e8b2a0e0fb))
(br 119
(br 117
(k 8 13 0xca1943e5c21b8aee4fc657f01a961ac359424a58e50d65813f87980fd9b5c835a386b2a7f81a3acc140a3d78862e05c8ed61a9611bf968071324b7cca125e411431f02f4a068492a0d35256bd2d342d9f803e7bc90dfc8d24986b156a18352c5ca18013508dfc29476345de47d4c278814f7b6522d72250b8f91e350053e211fa045d2c4f248f6a6128fbf8c8c500d0bd6f3c688e21370967dac8b2497a82ccd5352461d984bd8b3732c4047f250077f38d171fbb)
(k 7 11 0x19070320fcb8481a1c092091702e3e0667878c808bd84dd83a58e603f5ec1f6382eb34b191bee17f02f9e960b8fbc870d9b9c170770c3f5eeec1caf042d6272d92976598fb9976128f809861f1797530ac29cd9d69afe0960c539bc73ac8e59a7c5c1f6962395e390f02fd44d7a795e8e422907db288d2ea7c47376b2bcc30dc3cc564a460fbbb0d))
(br 135
(k 4 5 0xd5901c3c073ca986527085130d9f2f)
(br 103
(br 171
(k 6 9 0x12e0763492b2960d1251a3590d5602876347f499712c3e32a637c64579fc747f9f14e7e7f17a51248d24d7d83756ca00117a58d0367e0614a9cdc01018c57f8b9f6b2f)
(k 8 12 0x655945030d6ca950d00c0e02806073f97072fe0e8147c654cab0ef81ab03a28fe7b0ce0207002220a4aea8e80e2f4a29402ff676d9b5847671228fd624bd8ba2ebfc08de63fbae9c350283d9c7594bcad04b338281caca2864fc0c5c1f41461ac9aa994817530706b8a2306a3a020fcc30522c4d3cc5f7f25424bfe29821fd0135290038625404d424928052a237f0cad61b02779ba5fb1e0286c07a7018529519dfcc360983c46ba3a735172f9f))
(k 8 13 0x12253bbcbc2451434531914c5ff398fe730d4b89fa748caa285c8f9ed7fce6325e524c8747f03a33021fc6664065bfcca3a1e9656895590990c011f1d2f074e60fd9cc3a020e83abe1c8296a98951b15b2a8a31c3f321d1929c238bf781f014a8e9785692be83a020ff8ba9cf819eb03909191652e8a06074a2fe1d6fec70747c64d49734c4a93193f063d88ca18fe3e07c64e4154cad098878649a5493c3351347fa2e0e19353a526914f659a573c171f7f2f2907))))))
(br 76
(br 99
(br 90
(k 7 12 0xd336361b45f3683c912c5e9a06f1c5e0d8569bc96d26da405e38bc27f9366d4a45690d35fb95e49a6af03cda77a8adae76626c6c9ac9016563a42d651417a697a8a2ce4f282295b689b7779b3171b507260f7)
(br 110
(br 158
(k 7 10 0x28c671732f82a2bb99ff8ad3758fde2f8e8fe3ffa73d210227a025cca1136d102e6ae76142beda0b8057309bfab948e63fb0753cc33af96a0afe00d8f363f9e9082fc9ca84057f65284737f830f15eec145170b)
(k 7 13 0xc39b32a7883cc6c4b4d5d81b3d0ba37063c93577363fb81336a2a7883ab2687980ec184cbb7f78b13d4299ef016c6ba12e7661e8da1b426cc229e82f4fbc26cf402a285e9ac801cf82d15e45c092459483245946c04ab82d340b0ade5919f14922ba05bc89eb28b2a186396503ecf706161b6d76c748357d4c85de67c02a789eae50819482d146dbb25))
(br 75
(k 7 12 0xb4f41ee4cb8e52d05aee3b0ec082616b9b1b6848648482e5d34971b766930ec120b2d3da306c9a0f5364dd31702cd5c906a57b64a6f8be66fda714e69e48a83fd39a879da842858bdc0fa76506b0a7a361782d364c0f6d43cc0f9a4cf4ca04e7e49365408b18da0b7f0a489b7812d59)
(br 85
(k 6 10 0x2684098f944ada18c5c832597090160b53c2eda8ba362d0f33d935de3807c8d8169a2d052319fc2d145f944a1b67c1b0e9e8db3d4d8feca4d0b9359)
(k 7 14 0x1b44a36c9b94045351ff1145a9f2a0d53c08854d795b417c725de2f2e124d02d499e8ffd186d0d42c941680b5fcf7714b8d50f32c55a8303cd92456d3fb0a4afd0bc5359506fd3d015b4561b7245a4dcf771186da6fd05436b7f8acdfa3fe1879da816afd36d925f6df1b269ac985e4ab68ce163f8ff921b53fc510f31b22934d4368284411df763e559cf)))))
(br 117
(br 104
(k 5 6 0x211367c530adacf67a5193ed604bdbb84e9f0fb)
(br 103
(br 86
(k 6 9 0x72802cf872e61a4404e7dacf62e1fa09203869119256099267c69d2ae4f6162e3e2ed782969d64e726058b802210fed55e1c5643e2b354939)
(k 7 11 0xcf06d35cf0ffc6bb606a9ecacf1b33d164d64cf35815813f81acfb5b3e993ecf1cd58723fe9864b5a2e1973b61746025d55d05e7cb90bdb0eeb50f304a936fd03d6cf6c00e3cc962f939e649927fa64dc958f81cd58075f2e568051acf87a6737d306a3f4955e1c9972934a95802dc8ac4fe09fe94a564b3e9810a7e9c5fac7f05c440ff730f52e493a5ab1f53))
(k 8 12 0x1f07d5341ca7c3ec1cb576c360ba685ac817ae495805daf24ac2c27bb89f13facaca6ae5405cc9090b4b072ef5e08f9fa50fddd1c38a6a48528b572e13e472e930b2738ddb60ee1a9c981d5d01cbd784631c7574022468133e982474dc049bfcde236459fa3046df211b7f926b904c22473a4a847b7aa24c1323db026155f18f2695352b4fc3ced4b905f61cd3acb1e4d2a0e8c63f77231b2b3d)))
(br 129
(k 6 10 0x298f9641f60184187ea986b2b0329950d21f8dd654c33818b3a5648fb683ede416d1816d18e8bbe72cc28f982d0b6744a8b5661474859f0fd0740c1f8b38a73930fb3d)
(br 108
(br 93
(k 6 10 0x20c1f6017a521991b4014aa9aebb453228a64206f23684ad2b0d74ab7b53772e404f2ae4042e0741f6ba03233d)
(k 8 13 0x954579106f6161b51ddc2adec2c772542ce43c08d7c1ee92691dc9f792502c7a1e9e51ee8e00895a4058f40b4b5f31a49c908228f988a12e7e494a72967700b1fd2c8ef9f0e88a016c54c2f7c091f34b07217467a08664062987e0633abcf89a4b27c648f90ef8e44a16f22e0960c128e60ddc530a673060fc4705539505d5845573680f51f0fe44939ab5305c0b8fef82e95390d356a320cd63e4a16f25213366e6230fb))
(br 114
(br 107
(k 7 11 0x3e70a0306a075e6f90a298b4e43f41f9cabc0c5c1588c4f3f968be2fbe168174b1fc7f261624d2e949302f4253c9a5a8c3cc29e04c65a567200c3cc390e85e941697ca24aebc8415e28112b230fb)
(k 8 11 0x169c879262514a9b93392107d842253254a722e04a565212817256b0940785c42d27296172a29808959187dc18af29438064fb4d9c1ea0dc853e929604b3e4f80f4c1eb4e4fb393f2ada00cd449819f87e6e0fb0c605a52e87e06254fcdc8407d85cd40be984aceab09654167d4c2d46564a39c8792695168944ad29c908d6390b70c3f8d5ac8a6525290c921df1294a722e0fb0b79))
(k 4 8 0x532bdb40daa6e6112da4e1123af3d0fb))))))
(br 86
(br 99
(br 117
(br 90
(k 6 8 0x981404e74d4740527abd22e6072f2e76616794a525ab74d66326ccc9016974c91029febc8b95a058f2be7ba059dc9c291e4e905771ec2dcc25bbab465791d0d)
(k 8 13 0x3ca8c4af0b7d643506affbe04abd8c790d54b26a304b29c8bb1f33c9760492594a4ee0cb26b23fb24099482463e5650d0b7b02477058e6131de50140d3ff04c0bca8927cd406c48228d0dd6f57fd4e89f2b18be4a8261a7fe8914c0d49a79abff08e63953cb456a7ca8a6950ee5fa7489b982609162ad8b09a78e86ef8120d795269f7606bcb865885ae5131715aa6090d4b43))
(br 122
(k 8 13 0x450c640d0085d640762ca2020d6909f3a605d6817072a0173c22dfd51a0a861ed64ab21cb95a56a192274929ccabff0806a1cb9620582b3e540dc245c089482e55a42f98685c4bd69165fae66989fc1ad957f126fa0d0b9cc2880abea520b953fdf03ec56a7fbad66e601e0b4ff75f28d36602114ee162e10e5cee690d03a764185cab181a19162ad4395016f6b21fc7fdba27399ca0257ca80b4f9588b842598faa6c8a1ad29608716b3011ca738d1648679d3171cadb8b1b69679770d1f)
(br 127
(k 8 12 0x942580289b996e051ddf4307cc3a50f7c960a3e1a095cc09170e46309e10e44a1c83af61a025dc09025ef245f7e5c03f5ee0c22a7fb18390ba2813739bdf0df0d9b22a581a3e0347f2d129481b0d014b43d95a41708a2e13f422c9171ff2f105c175ff11536be63f61293817e51964c32bd868eac839990b20a2e097ae0c2c8b86f8289a1807dabf98ce7241d218e421db81339050f6595)
(br 152
(k 6 10 0x1f254971fe56644c21b987c099cd8e5c1d39932272a0f932261c40a1d6373693b37c0744ce7be0981a12ca1f6902467730944c3e32197a4670919c2f37f139529)
(br 102
(k 8 13 0x5d8489f38f509f5cab8b05d2717c762c241e57cf740fb109393a3a260fa2c22d9d7cc7d22e8bafa7b1c47425cda4131be8639090f386b33941fa963eee2b4ec4502594a654053d8eb1da7b9ec9c299512b168d12cf6123ab20e609650fb481d4b5902529659500fd4b1f7747013693bee80a0fabd8b202ce80abe51cf92702e2d69025dc17591d03ea0fc6d6b322887cb48362d0fc0baaeee6074ec5b82fb8b056529950f)
(k 6 10 0xdf739769e390f8c89f2a2487c0fb590b8c5492c8921309566642f5fa05c7d76395dc763207db49670c0fab4964ef5e0faa541f5590c8b31f0c81249bb770f4b))))))
(br 135
(k 6 7 0x2c8b22ebb868961e0961aee4bbca98630d18d1246da1fc65850d06ae232938c6358d7d084f62704ec6358d732f)
(br 119
(br 117
(k 8 13 0x3c8f86a9604dd9764ab2d782ce2cf2d69604dad94c9598f868bb35579768e57e9361aafc18f70872a06a3ef29708d0c3f094d6ef0c43048866a720fa552e095eeeebd242b0da2b65014858e8088c0b731f7918c231f4337c0b6313d4720242dad940fee4ea26630ac147c3421828fc9535bb4f13e264902c9fec6192f6860e91c4223cf93f02f23e11c431a3dcfdd80f9a07251c1f312b1b667686416ff60207e22478d059090a098151c4911c0da713359f4b17)
(k 8 14 0x57aec1c91c847f2914ebe3dc0f859bea69207d4c7f3187c2c5e5c0f148735e07c94653587ebc1480f5abaf1f8f74711c390f0d64a0f70f9486b25579da9b390e612058994c29578f826050dc448c319b9cb7c81faf07c94728e43d603995250f0479d0fc0a66bc1297d87e07cc4cd6141ee5212abc3f391fc260f43912029789136e2d1fc5e788ef130c66ee60781e0b8b050acfdbe4458fc7d768e429e1ced64a3903e4af20891e6c0f23d788e02dfec0407ccdc2c84259f4b170d))
(br 127
(br 117
(k 8 13 0x4789e421713cc1e01426f22e278343c808bb18861e45c434f130256b0e655e41ab2497fe107225526fe9e86278d7261bbe0263f6296b0f69e254d4e5e405a7282b5acc981207cd7c4ff353a415ac3fd82852fe04b1bda786b281c92ae47b17430e40a47404b9734f19259a7bd2813a5b913e01a564bd8bbc8c9473245c3d97c4cc645ba4153c347c07ccd4340d0ce7b597f9324852bfd8094a4252cf8ce1a8fcce8e3fd839b58690c7cc040921c9174b)
(k 8 12 0x4a830e432b99281f1f3167d665258303721df194952da4329c8c9df21013e9c9328cad227c5cb304d94a47f3190b58ca724b2a05f7c3292865109c89436543287e87c3e6196141ae5784c6421f3908465290d6ca990b884bc44f8842163eb0e7842794b2ca92bc8d606b4805211705c952d64170a4294504a149cbc8bf082e250e4396b05cd64af2831f10c39228722e0d95df97))
(br 103
(br 171
(k 7 10 0x7d4e5c1281f2ada1cbac876305c7d4c29e96bd2d641d1a5cc0f54b9b40f5618266ed2d601e64acb2a1a1c8222e068e55e0e8ca396bb11923ebb13d95c4ac171c8734e1c808a464650d874af395d0040cb2a0a9e498b9f2f)
(k 8 12 0x2565c971712a2e3392c098d45eec7cc0bda94e6a47b282e3e7205c17c9a72e86a6f325808356595812f00fd535913e4a1a14d652e13cc2e539acf97802a9ac8a72e2e92f3e1a15c0fd359f2f7fe10ba0ba2c4aa79acf97dd8c307b92a4a1a2443f47b0d0951d2f512b3ed67b4f2f65005594ba98b3916d059ae81ea6ed6d21a3048f1ee459fc00cf8744ce69e3f8fc73354900a139f172f1f29))
(k 5 7 0x12b4a5e0f9652e190340d214bca8df08c7d0c1a952f29))))))
(br 91
(br 186
(br 135
(k 6 9 0x175dc34639dc343c3d88b355d0d3d1fd8e069a8145d138458c07ad085c31eae97e80e791f53)
(br 159
(k 7 11 0x172f23ea632959104569df08ad2298c8faec0fa9e3838d2455d845570154c163f2e5d9140f8380b657919405828f8f77706d26f85d1bb5dd9d613cadad9654655d8ba3e01f59760e01406811f5da3bb89f6408fbac0b6b3de386824c347c8621878f58650d5147e04656388a191f7b2f)
(k 8 13 0x996f868bc970f4032eb4868725ef2204bc3be040fa7a83e69eb18ce43c414a2a3073b0a64a0e5d642072420fcc92a386801bac84990141f5d81470daf0323eeb28c86005abb600a989e323e5f24b90c0c808fa48036a94c7d1cbce701a06a9b19c976f601a1e659e4c1a943c8beccbd1e4e4376c7c1ddc0f05ab4b5ef8e4841c90cb92ec726c8ad20e0d832868981a3ef6392f0b)))
(br 109
(k 8 13 0xdd655e2f1da1a329fc7febe068fd767fd30ca1a2f4f792445e0e69c3999598399951073b01a852f10b5b225680a062f2106ff0d25314c71331c9645ad0733e46667c1c8424f0851c94342791c36bc18d3cac211be53c8e1a5eee1ad6414564ac8a06572ec73a85a41c7f5937c2f5bb9753104e7050dc213940c140508ace0602a3eba78fe7d3ca2c7911b3811b59581c14535d9bdb8ca2d19cfe8abe1ac3cfe20ca8ad722358e60d44342d33d4c0bd5fee7c0deb452f29)
(br 65
(k 7 12 0x37d5d470d1dc161e14c963d05cb8f21c85ac8690b0ffa61bfb6d29ef217b8fa018286e7e03c973c53c5d92a3bb8690807c2de506b22982e5c16a3ebb690072647c7831952e0be3f6a6fb2b4bc8a20149c0b01be80b021b9fa784090e19924a8eee1a520d2f2770d07897795308c30e157434f43ec07d4340d795905a015910b3e0fb0d3d91)
(br 43
(br 219
(k 6 11 0xb2373d86e7b9d2f70f45e9e34a883da1978432f7db902e68d3d0cbc0b072d07b92e0fb03f3fa1bb808ace9e7fe143292f23)
(br 197
(k 5 8 0x2f042162907d8970caf816a38a4a058a4b414cb87a1f607286ee292f23)
(k 8 13 0x7913d0cbc03eda41c2905cb8bc34a5d7f1494639a41c31d3d0cbcb41ee106a64b1ecb814a7bca8c9f14cb87200c7c3f8cf0a7a1979182d532e4b2128fbc8dc7f23016572d40efa4a178a60e5a0f704c427f235f0e55e02c392907dbe928d25a0f702f1310c7abcfe473a02c9414839683dc2f232f70bc5917929220a54c160e384a6c7432f2d07b80847de47f432f234f0bca319496b22982da407d85e2928039723512f1)))
(br 166
(k 6 11 0xf324b948178a4a0a65c8c01fbc07999f0bcdf24703bb85e070b0229781d3e506c52fb4b8072519576c74fd5290d)
(br 196
(k 6 13 0x12e070b178970b1792f1494051bc982f0b149692e0aac42603b48e43ff1f1fcca1f8f90502a86391147e8c690f9b8fe1f31cfe7fe195153dec34771487a1f611ddc7f292f23)
(br 206
(k 6 13 0x9f18ce41f609f9d2086a781a2a36c7fe1aa627c347c2d0ffc20c5a786c7c829760a4bc7a770d1c81ad26e168ea6ba2c6e054f0d7b04736cffc054f770d0f5649f1b61aee292f23)
(k 7 11 0x458dc150502cee26850fc63a304cdc990567e45e03050ff0d0e1079bb869643b8680a7a5e460a4b40fb179185e930a42f0b2d1dc2d2f0ce8205a3026057f7b1b868fe469fae1684f92f23052060a5f45aa6a31640b3b869b82386bb8f477149791e982f7d22c390fd19ec77370d0050d771e9b65e461485e590b2d4f9d))))))))
(br 81
(br 186
(br 135
(k 4 7 0xee1e3c85fa0ea61ec3404d040a358dbb2f)
(br 127
(k 7 12 0xba58454b02e21a5790ca0c7cc9335947635906f6024aa0ed4eb19306f639990caf295004cb0652170725a41a986b83c9210d08e213908ed67b2fb0c90d6b1c87880221172f25d8e329c9ec1420a0f894b29694c17456907)
(k 8 12 0x2d694f50bb6d69eb0973272348f669df01a27ba5b5a59436b4dd81a53c729035be29dd86d20eced429ad5ad06368be951c6719e4506023e1b52a1a2f650da53070d307a8fa9cb8eb0fcd92aca1a0171f53a532872325e42f201903d76c7de447891a023f89a8fdd9782f368022123a98fcb82e0ba7a82bbbeb17475aee19325d0f52f4ac7c2381842473708575aceb3293266ae8f9c8680deb17a1aca0a7ce09bb7b0777)))
(br 109
(k 8 12 0x721cd2ab4258b8845385569c2df0ada5531bfd152e667c33f088bbec7007a7b4b685a1a4565291fd760bd641aca2c94c650d194bc8429ac81c450d05dd8a9c997cfbc87584fb53cf2b2f4b856cd298472bbb0472bbbeb2ec3cc5ea4d84247af6b1c86bb856045529ca9a5cb84541a98ca4569071be27b2c981c32a885c899b59cc69e3189ecad6560c99945529ca5ac8e16726dfc085acac219b632582d668785acd29650d0b)
(br 197
(br 99
(br 166
(k 5 9 0xa416d20a6d57653850a4fc43433cf98e52fa3b82c0d29c5)
(br 196
(k 6 10 0x14db40b05426596d298d20fb67e101ad25913c39596d650fc44fcc83ed145a368217d49264154d2c05b483ec837bc7)
(k 8 12 0x1426850fc0a890ff0d07b8fe130b58c14a643fc0993e2b32fa1fca4b414bb428ca4b024a776fa2d4107b863130d415990560414bb04e146514f1c6dbb7d16a08690b36bfa7eb81216d7a44537f164a61a05a7269590a40c0503edf54f4c4114cbbcf90d07b93e02904fe520fb7d00a520b2d4f9d1c2a606924b225b1cc6a7d2298a7c229f39329114cb2fea136cdb5f30de918c8b41ac6242d41092f7073d21c83edf43ea98280b691fcc672dba636b84c6651a6ec7bc74fb7)))
(k 6 10 0x65bb19434bc3ec0d766650d07dc181c995a434229ccb81f65690aca58860e4392d9b3286978585e34cbe3f2e3288e4fd512f34b31ca996665bb0d77))
(br 208
(br 196
(k 7 11 0x1f60536963c186a5c1c99434bc2c9717cc8123b586bb8d20d25f843f9085f3fbe06b292e3ff27f4d2c2f25c5fb60422e5e324f84642a63ef212e8d8e27868166d02e81470b48abe61a2a05a486d1fef8d29602da4837bc7090ffbe24a58fa7bc75307)
(br 206
(k 7 12 0x7fd4ca109074b80e5a0f7118ee0b0241c418581d7cc0b3bb58689206dc81a4609f9d46bced90679b50beec27d22f25e323e7fe07d92e0d772e4464b8354c01405971abea98647de4598dcda121c83fc5a07ea5c0fb357d5307d324429c983ff1abe8faec7d11a197805054d45729bfbe83816791a41cee059e4eed6059e469075f30d4f)
(br 216
(k 7 11 0x2f0fb0d61a164b835dc4903f41a02da57fc3fe121f5fd4c1c15fbc4c77869f4233e87c9025a8204d5c41099788b57f035043e4d4059688e3513f82065e20a03886bb2f0a60e1a7e9e1780516844bc1a429f1765e9706bb93e1f62493e29030b47f7d5307d3)
(k 8 12 0xf3223c83eee1a02d0c77058683f02c9a8ce504c7e2982b88d47de4bc1c86864530b42c1ad21f8d40b8e6d0703ec2f20c342c9706bb81e6088828e2a4908e262ec96d26d11091029636b3b1c0c1125d420a05e28b4b5dbea0a983879910daf2579bb8693605b28168607ddd806b2aee4d4603cca6df270aedb49f10f283fb38828fe6b6a3ef25e3f80b02099fcce6a098146a01b7dd98ae034510441099fcd61436b2aed8e8e00ace633fb481769c70b074fd7))))
(br 230
(br 65
(k 7 10 0x2d13c5ef92650d0b2f03ee0c2786bb802d95664c0b5d81fe05531f37cde26d27c35085fc2ed57c4fbfaec596502d761080b3e0b1ba98fce8058f9c8926705b283387f88ca7172f9f4f2ec924fb3897a30b5179)
(br 43
(k 7 13 0xa5531f0725e420fcf81797178583ec6d024b2160301f6fa175307072214fbc85e1c838583eedc21a0c96163292c299082e169f1f79012590b03ed4c1d7c329485e0b838597b80fb8316427c649f10d29947cbde408ad252ae63aed4c7d1db686569638583a7851cb8be7c97178583ec0fb058178a170751)
(k 7 12 0x2f00a5e429f3b85e160580ca60e165e41f60580c7d5307b720c0fb4b044da33c7d4de46d2983af81482cb43fb3f8e25f14ede65f425b8805539d164d2be2e0e5ee5781f706299b4b31c23e72652f790d2ae348d38e1637d8ebb7d11cb54c1d3c5d9780f3a359164a1530751)))
(k 7 13 0x4da185ae48425b3616b286859792e0fb830d51694e6c09af0d771942905853179f1f0ca1a66aec9f531f0df937f3293a05dab34a63ebe7fe13ea6febb27d763e3393e06a8c3e16febe05393eb70bf85aca40a7c7c9fbb9dd305f3e23cc7ce417b382d953c5da493ece0b5179))))))
(br 99
(br 90
(k 7 13 0x2c7ec3a9309c3a1a1b78e1a9303aa66386a4f4edcc707ba4c03f5b616048ee38dd13debb86af83218e163f631ecc163a020f70db2f9ee8164f7a5d84859ee9d2a35993debb816dd1dc5d0b27016bea5f1dc70d4f02982de8685e816f61b6a1b07f769d984a9b4803f51c8adbd55a86c346186ce5d5c9228592603bba814f36dfdecd4f1c931973)
(br 104
(k 5 6 0x2784b683987ebda98278dae612d214c3f42f7097b0d)
(br 118
(k 6 8 0x3f4b40a60366950161ea032d4f090b42da313c520923fe07a7ee85c982bc087e8531ccb43c2cc36480fd5f2d290d7b)
(k 8 11 0x5b42d21cc0439b683a0b692d090362d6d84876773913216f61a06d2d2554da685262b57b42509c9ba2903f4da3d0b7b0d7f146592d1321d0584ca84f132c94c3405bdb3c4ab48f61b4229c9876bd05d1bf840d695b2b4213e542475874ec452905e783ed9f8439f293c3da305a4a9ee785a12b2026d4360f733c19a1950d33d1d142da09291fc4f0f0b2d6902d0b7b07d8bd3909e1618cbdc25edb4b29509fca2f43ce841d1482c8a0e82c6ce91ff85f3e94f2d0fd1a77a09db690d65))))
(k 7 12 0x1e81f0d7712ab2328684f59791d61aee4207c732e166473af0ef47c5e8f9c81fb31a5943de38c9bd1f328f9858694859211e566011d61a06d9806023a7a07fb648fdeab4c708f923e1208f7a3e721aef5e2c87c52c2882eb2841bc23a7b22142da460f5ec3d2b0d0fb))))))))

set_option maxHeartbeats 0 in
theorem closed4 : ClosedState (140 - 6) 279 (0x40002110008000000000000000000000000000, 0x121286001822000000000000000000000000000000) :=
  (br 186
(br 149
(br 162
(br 179
(br 110
(k 7 11 0x2c3557a588b0d058c612058c612deadee2855c12879b9cf61a23c942c3504ab6ceaf4b16c63b318dec275c1328814132881674512e8160a498b2bc990915e83b3b5631444b0567c3029ab218eca173b0d9c348f0786c2c4f0965)
(k 7 11 0x1673a5859bfb87c8b5ce125845bd2578e20f0c0d6b6170606c2d96cc2d9984b060be2b707866f4b1ec355b37876adc3329d64f0d526ccac7c4cdb8b4249f98c2d8be907c8b03ec4cecc18767063e17c99ad83f130de7e92588be58dec2483198a2205841435144fc0a5f2dee094727b2b0cf7e7b654f072db15d3d9456acefcb37b83930d))
(k 8 13 0xb5b3174e44503fb10f2e84ddeae6409d947ec27194fec458abda96a0a0ceac2bd8b2b38823f5115c81751820f8ba834afab1a743d5ed47d23c3c0f651161f628103ed4fc4ca407c9f8ae53938de5ab29fb383f2c55d9c06dbcfc812747c46aae26ea07c814823503d427a8fc2d2aeaa96a132e87e27174813b47f0aea1bc51e264f665f2354813527024b60dd99f8b3570efd2b33f7529576c4409749c140ac149c69570ac0f32d6e434fd44ec024be45ac5b386f94f204be44c0d513f21))
(br 152
(k 8 12 0x670103234836747cc1ee3a0aec44b87e2c148b028ab62ce16a3e1e3a522d4251bd53a3e97b1290fcc58c7883e47d5453ac614b19d0107cc699710c4b0cd399c1c53a8bb91b0b1f1d6304c7509891854e9aeea3489f481f45348049375b3b11deb513c090a02750bed9c141fd07f4bec1fbf07c642dc7f47c6c74ec1bf49f3a3a41e63fe4f3509684ac1920c9616d24e8941f61d9381f6b98d0d51)
(br 147
(k 7 10 0xac0f10fa826022c50a3ea09809aae80a21214be04a08e9683392b883fe4101e323e3a520c80a0c8e8051fb7a52fc9db11a8149c19086c40b0c8e9f9d84e410360d95b8836162083fa3e323a2087c413f0347e1f99049cff4158f80f91f41010f08212198f815938447e940f91f501f6158247c7f42b0f9015d63)
(br 127
(k 7 11 0x5a88802320cb6a7e1e76836025a03e2232006146c6509c7f620f8dee7f6a162d61e21b2c497208dbd8087b185f07b8f28b1aa4809832640957a947f47d8c05742c4a40d812709ab90d3f04eb595a68343190435a405440d8081b0123c325d2f9b31756c2709dad020a0fc35445297d85f6321b1d3b)
(k 7 10 0x2645a00b189a1f048931f049a6c41f2942474ec1d318004be7a4acec318087d574340fad584c84b18083242021275131f38a2264058dec3180ae8683fd2910810d88cedee527e2e93aa201f23f3a03e47d058c04511f52b0f)))))
(br 143
(k 8 11 0x3656089b8049a4d4f462809262b37af822612c46cd555752412c9c84610c21a99158880200434dac2aabac60ddd4329e81a26b6a3ae821751fd83de010d86d5d1bb086f6a1ea206cae078942bd89b40a964fce1292cda06c7f40d255706d541e0e1440b1a005b40a4e4889c018f06bae21088dd888f2cc6ec40a6d712b008d888c2456aa17898c11b113c8c3422868ac0fa2838be2b336d5d3b)
(br 163
(br 179
(br 113
(k 7 13 0x2b01e17114b12e07093d1ad7e170b1ac723f899978220331cac17104563e2018bccc24072092c093d058665e159a55ec6cc4b17afc179a83eae03170501e56348195d44850452c0ba3c24f432d8ab4ad328f9794a47b2858e85b83e2206122f0244f933d23)
(br 95
(k 8 12 0x2b068bcda09c7f4044c63fa4e172f34b1d453ad40c5c9d07bce2b850ad3217cc28193df9da990632f985271b4962518ef40e3c3d264bcc0735138b11704ec71e063621414b10909d6602a38685e627428128eda0b91f7a2080efcf437dd38271fd5fd4297ae86a631047e63030fcc636ac504ba01cc87a806650bf6222258061b7e17e87d8a1046d6b62c7ce0bf7a6503412bf2df62f8962be2263a658c1c0b19d1f8497c88afc832c54e748394e3f3a02818dab1416fb0be417cce9fc8074241632b0f)
(br 101
(k 6 12 0x8878615fd5d03c461b57f5757c4e402dac229a07da9220f215ac46c248a3cfc5763e200e451e3a34882250b40c3403d58577663f7e01d5c99478186b1fd47858d6230f1b)
(k 8 12 0x395c566d05d2d7e2583c3a2952c5c631b01e174b6b77013fd7e424e6446d9c8a10bddb6120e2f7a1f880f33939db6d2c223c4e725a96078de4b00cac5dac2d2ec5a1ff850ad0437b085fd4e829681df9321fd05afc7e01c7f407058bce9560195b18038f1671b3d00feafe81a8feafec7fae84e17f57403b516c7f879c82395b58071e0e49c5a984adac3c7c43a2e89e1f2b04f6a07a3d84272d03bf00f079d2081a8fd87f41e0e5e0bc7ec1e8f031b65))))
(br 173
(br 105
(k 5 9 0x2b0c803292e998d225866da3f4a0649f5429853ee075a9123c35855d3d)
(br 204
(k 8 11 0x472d5ac57172451e3a0fc7a06228f55c6c152b8ae3215c5c3b4a2ea442e1d244ba071b3d0062a2b33930071e48a3c74478195c6e0c85478852547c7e82f3b5478b86fb77a16451e3a1f8d85f23f923ca519c294b6a4a12d220fde1eae83d5ab582de2a7a998ef453b96666a51f2b2fb350ae3248c78829489282b3f4515c65bcc1f95d1433de044fdda57770742b030ad5c075507db694770641c2b913d1f1)
(k 8 14 0xc4e13ab8065d356f51541d175ac6606de02a06822389c14dd6aab82701b79f91a03a04072fb2701fec2060aae9a87980e1eaa813978854d40c171986d5ced2947ad23b4ae7695ddc57ef450ae2f4a3e528096f1235a564b3d6b15ca20f71c612b174062a6a66bf602a06822a8285d3d085251f1408bec9c17c8f8a9a81ee199482e3305570f3d707c42fb4b07806360ac3caa031921061b12ea0902138676326248f89f8237f50be49cb5308182f9855d3511)))
(br 185
(k 7 10 0x397c9ca71380709110bc0f0883b180674889b504f436af8ba36a0888816b9b5040c2f019c4ba6a2aed01c0348b79ad49100d22de6ef8302ec256b788c6c56bd382b039117ad29331423d71c47f424560e7a0fd9274e0bca811075c53dc55bd073329d222f1ce563f90303a0f3fb03f9c711fd076557)
(br 197
(br 152
(k 6 10 0x2063d7e03878eb35a2bb85107069130adec78c6028a9452d7e499ced2119b40a11318387998253901ccd660b44ad212a4c7c14465119)
(k 7 13 0x3c71130f40f7335d00c5d3d012ba07b8999ad97c81901d4e5d3d390ba076333b10243d5f6d001dfc996a727a528065293330d2060d83052d0d21e8cc1d7c1fd0cd7e5200cce3c2fafe82947af8d4bc40ff23d84fecc01c18f42f0199ad97c83e0cc243ebeda0686ac2a20331ff2bc70e206d2158ba5a95819b47c2fb0c3ae4787fc0afc5c83cc0c5607330d0515))
(k 7 11 0x441757001afd231e1aa9d03050f3d2d06401c880fd82818cb380eee81d3fb388281c78a8030f0cf225fa463c15818094ff2283879e83a0e8b922ce1497c9ebf07c12561e32af6a05f60f8c9a8a8eebf48ab836a09ebb40c9a8a881130eabc78089e968dd050885e60fcfc8665e2fb35155def)))))
(br 159
(br 179
(br 113
(k 7 9 0xce1d09c1e061b875542f300c9c1323c75540147d7f43728af8812c708526c43cac050e83c812717f43a3fd83e09c9b11717a2e1d1983aad1023e4d796b672f0a302bf2043a55dfb383a0f715d2e071e1ac3c57e41bd8795a25294ff6c91f170b)
(br 95
(k 7 11 0x471ad9cb17505fb56472702fd674711c470d09c8eda55bdc1001979d9ba99c0d3681f2f3b327bf0273f3570120d0d763664e065880cb1272f9109caa0f70e22f9470472f88fdded981c7827179d58c631a8af88bf374702faa0b16d40f1d5512740d15b7d8285f1f95a480d368829d2bb563b10f)
(k 8 12 0x19f04338143c46ab88847c4bcc952207caefc7536c9abb2760a3c08414c65e6490f770da672d4bf49c1796a2d0327910aa2f074fc45f2d67c102c1ee07c43baa23876d41f889c14b40e3c37049b10f103e45124afe8f8ea8a20523fd1c415f824b7db5878d885887dadfd40b3fb02c05432bafe8f8da8b1052d0f650ce0b02cbf49c31ecc9e444937d91c4e0bc102c1ee23817aa1382c8f6a2b9020a5a071e05816920580bb12f8afc816876a2d0f83)))
(br 173
(br 147
(k 7 10 0x1775cce028c8ce118299866193f03cef078be86e2ac14ce4e036f52762667fa0f883e206198bf1f19050e858df99b3ab97e795682ebf2f4cec47d1d2fcf2ad05d7f623e8eefc8ce078be81e2ba0c8ec981e2178934140f17d2e99c8f1d350d526aedc4943cac495f4bbbf1f1a5)
(k 8 11 0x138bc3703a57683e2050eab8032ba287d03088ceafb2174d4bc2b9987c47d2e9a80fbba5c0caf0767020ac3cb5031622605570af022b8c8ae67260781e5a81826ae8a3e207b86606199787703032fa5d2f810d2ed13b535ab2d4589799ef40cc0cae5e64a13a057445066ce050eab866568661db5409a95abd932f1901457b5106f617014fa67621e0e0bc642fdf40cbf0f8300c150f1f121))
(br 152
(k 7 10 0x2c58c3cbf07c54670f2702d0a83c14ce4f06478ca2d0632385a3a07ba31979da87bb827013636a1e0b85fdb50f05023b50f133056a17da5c071e5380e65c110c6509b50f1d0461e1705e0f071d03a0f82276719)
(k 8 13 0x563b8680c0ee0ad403b7039032a8c806ee1e34aed0c739051b46e0685f60e2f057f20c2fc1b39098aed4180f70bd7ec4c517d4aed2f9474099ae939681e015751c0d0392f13f868294eab0bc45fc147104be971b6f6c502ba4e078ba8e588092f12f92c57ca2034b4149c018be16fa2f8780b0d5100c1f069382dac180900c8e0bd41b15d27331ae3e17d742404b5d743514bc47d0791cb401be9ba1e51006fa0b6aee0e944074b505351f07424bc728f844120f958583a1387d1fb505031915))))
(br 147
(br 179
(br 113
(k 8 10 0x2e81ea2f96318e2e1b8183709630dc4d0531c8f0b848ee981d2d0198f0cbf41bae86e05171a58e2b63c50064fa10aee459d0b48638b1a95c0bce98cad3443378debe509bf1ca137958036916a784898375d044ae1bb1c2456c6049b60ed2c98f2372518c4b05b9031e413d695e47fb52bd978b97b2b0d7ce27b83fee41abf88def40f8af83a05c1a54b0634b2b97c74613709171f)
(br 95
(k 7 12 0x3711a0a049bba91e1b1d09c360d8e8279d0dd043d8c028742f37b0941dc4471b4f6bfa1d8d0ac1a0bcd7d821211e947cdc5c02e086c050e81bafeb38743502a3ed97e827078a14bccbd8f0746c4ca104b68672f49efc3f0ce1f2113702e0847bd8f0746c7c0c2387898e3a5fd04c6a0ac7cdc59c297f715242fe14267387c3e4d40d1847cdc0c610acda1f217e8fc4851b1fd635d)
(k 8 11 0x179a69ba345c8d1b9680747f252cc9bf05a96d2065d06e0d9085f1b1d2d09d1e0dc4f6a1e249a457a7b8f786bd071b6319cbfc12f4bd5a9b6fe3c578986a3a118759c1bc7cbd5ebfaf31b03026be099a86b610de28dbd51acda4297eb086c0c0fe83fa5fac218afea8b1fd1b635d6501e038db191a3712c1c5c02875c40527026346e5a2d704bd8f354adb5308ce5b7e15f4ec6318fc4c1fc588d9c631d1b0335423bb1adb6c308f14dac20475f4e1d1b5d3d)))
(br 173
(k 7 11 0x15e346e084f5bc41d588af1a37c12947a1c4fc7c48d032deae26a0e2e0651a37c9296b41d2f4cc1c52828de4cb43d0f724376187e372964c1335df1fb2d40e8fdd297e0e93eece367b5a0f52c3f19a95f40e9e8d83e320e528bf3d6719cfc0f8afd9d5c198694a3e6e339ae08186a01ea23411a81d28671b8186623353d5d)
(k 7 10 0xfe6629d8c3c424e14e2e23c3c4b1c11d19a519c0cb7881cefa7170423f60de4c1f34e077bc4e0f1070f0e238838e83f6a713dc1f20ec6367a338322341671071b1d003d880b07711b1d03e320c94e360e1ec606c740c19c60b3eb818960e7a5381402405a51fc11d191757)))
(br 179
(br 107
(k 8 13 0xc3ce0386d9ac98ba2d03e45bae47a10312c2f4e879ce060ab9c50b0f49a95e385de7059ec01e66a57bda1072849d4716742932deb81b48860077e732600efeb4ad00c0f2603cc1c07437a2e65cbd2f2b40dec340f19cb12ece8886d674ea393a119b59d5c192e85d816099dbd4132f19d820600d841d2e88ce9a81dad6284cfc9700cb511d762b185a079f989d0f07108c22d033709)
(br 113
(k 7 14 0x984b7995c1caccac3c0287898c3f32b41d2e2c43e20f6319c8dc50e34e3fab3a347f46f5d7051f571241d58b3888266d80bae6d9b972de3e06960e92b35c70b14908d9c4467571fd4e2248883ccd53462889ae6f35091ae6f03014c6ae125e46fb129cbfa3c879eb97a396487887f6e26a162bfa9208d7f59c3a223e5e07e62f4d0d6a54b1f7fb12c562f405a55ca59e47f246fb30b)
(br 95
(br 117
(k 6 9 0x1225387417e95a3b88a70e9a83eae478d0560d04899b4a5648946d0e958f8185fd2fd0d86b82ba73806ffa07f78097b7396803c9250c74ff2fd0d86b82ba2fc89ee7f13906bd25bc92bb1)
(k 7 11 0x1d5ca729ec40c2e8891a02979ab98258b0574c10e81b60b5d8b7985d7fb06ebc30d8863b10f12feb597981d9838a758e598f8195807255f8697e04aeb6a385881848ba1b9ecbd07b129c37b1030d09d472fd2771453adacc7c4ee48bf20e1f996a06638fd9d89585ed3a347c07096d0f015ab844370fb19d03c67113f30c6370b5fec2d6bb1034b))
(k 6 9 0x15ecc8e12a44bc308f806d22b845352c12d98ba8e128472fd6086d74bc31bd878158fd983e4d7b5294a06dde2b1fdb074b77))))
(k 7 11 0x108c88eee18cbf4701812223a088dc4739213bc2cf4210960e8e109f8472111cdd46b1cd474f5d46d0f80a04e29b43e8e03437093d0b1dc220281908a8a2050e23e8e03c60493049e8580e2552d7eea0a703b50f0451f074b770070935878129601df9e8072fd0f50203a5ed6b49710c120f62182a7b53901e29645071f191d57)))))))
(br 166
(br 149
(br 102
(k 7 11 0x12ab8421e0fa9124f3572cc6825c51062c0110b081e411085587b58cc94ac017b2707d420aec3c04aeba03dc36e1fe885811db584aca4e102d7825cb7b9f8414f0952e4169010b070a095c13029387f8ea138fd9e14ec3f2110440ad5f4fca405bd83fd69328cc9d2a1581e8f16f700fab2b4f00a5267696b0103)
(br 114
(k 7 12 0xda82019f8da6a07d4ac936d19c1e178a07d4ad0e6d01806409285be810e795803ccd73c1d8f9a049cadb44084b9e5616104853f3b0967e42072a0416f926973aa18dbe714c21e1f87edf2254fee4834498d840cac01c1a4c4ad7e79346f92680363612b6d02bc51fc7a8962b6312cde2bd50b01)
(k 7 13 0x3d8643c010b0660206960040dbc57084020726008844a07989800af8d43d242119c430a7d0fee354147e1e6df2284de7e1f21bc3cca1e96101030050e42857999f980ab80250e287dc958217087d4612480958770e04f2a9eda04f150a143724f2b4b80ab8fa428952f2a0931ea7e61f99265c042d34010ca1c22c04bb7213570674b010301da5aaf149435d5a0c254b010b69)))
(br 143
(k 6 9 0x3b179327aea7787ec95b108c33853d5d3507d37750fa3f615ca9098a23095af236d0d4426a8fda5435751c8d265d55c2b2b8ba004dcbafe6d60057cae2fc9f6646e5d5b0f)
(br 179
(br 157
(k 7 11 0x18e66bb0fcc1e01c087e5f1f9cc9770a360af1c2b4d192ec2097e3d52e631b20c41bb20d2e7531b09422b02d37544bc181603651b5f31fb049752ee0c971b992f58e495d0c20a2bd8436333f0320c2d6c1f9a04146906b180d33412cc109e97e21b3bd2f31020a50b18153341c707f44a4edf9d836bf0b27)
(br 165
(k 7 12 0x661e028327e0611ab90a3f31855c190b23502199f983e24ed8a15840c4b368ac8e570fcc0531b081861a1158563216dead6019dcbb00cc56f51b25ceac2248b217aa7a0198edea66b66a8168e17432c2ae468c76361031d056ee01f66564d3395)
(br 159
(k 7 11 0x1aa190664a19c723d4c6248d6b20281ea84eaf9071ccc3c0cc9d04210dc4e821e0fcc6ca35c181e27d503c4e66061a00d1c950f2d57611a6846664eda0661f621826b7d33031341d8789522664e138c978f6833586b7d0787d8135c1da86b7d079026b83d5156d655938566fb9190b)
(k 7 12 0xcc7a655c0d8cd7e41946b28198520df8781e9703d1e5e0fea3cbf17ec2bfa1f3a23c32df6d71b4af7f0a4e4698401ebfa66c312185ab7e03f65fc297c938672f98f3323c6c1406e3ed5040f30c91eca2563efcfc0c6adf906651b0b))))
(br 173
(k 7 9 0x31d1c2f318ac38e49212b40392a383f61006c38e8d1d0146103211718a8dc120485170618503bf02e8561213f0ae328d17e1e5fc797f0a4e0a118b2232fb01d8a03c1c3fc0cebafe149c238d0175f95fe08175f905c3f85bf6103353b)
(k 8 12 0x5e661e62e8ff9a9161e9ad08330ce1df58a03e842fb0763fe666a2e561a906da3ea54210c8b95ac81735691dc10b7d2e7a776105ea6b7700702d04bed2e53076a03fcec2e3608e0fb53149ca476661a02eda98ec27a308c8e80a88ec2578eee2e0331e018781ac500e140d232700e67de0febbc032b1b050ca9a19833e72bc700e031b20cee03999386b082e9549934d25f80e03650d01c070d23c13b57)))))
(br 196
(br 158
(br 147
(br 113
(k 6 10 0xc722d3c8bb91130e209d82fd0cc0e67b7d8b0a2c74241fd3e78412009623a560a73c1222b22189e560061482349098e0f423853c7493f85343df08ad640d8381e20117096f13)
(k 8 11 0x4ecf1213dc1c7471212fc36205f5fc2717e4ecf1206f0cd6bf1d011f48a0fd81cbf40e8788fe1db7c10ae561d8741c6c0ec3b829ee0e838fe524e0dd6c176b026fe4e024bf4da1781c4c7404cc1049d9c413b012593f3208e833a353ccc2132b21cd045071700821170dd9c1b47504012127bf01dad2703a6e27018f0851a0ebd8b213026242784b099cac1789d8e204cea2c7411c4884211d67071b3d))
(br 157
(br 171
(k 6 8 0x234e321b8fae20788261d3d5def2b4ba17c82326691917f5a5fd397eba7a4e04e12223489e681202efc7ec5d05ad8a7bf2701)
(k 7 13 0x1baba0640d84d742aca0d9ec08588e067060437978e2119d20848410932a0404424fcc61413da71947a0648c204e4ca3d19096f10ba193932a6a1810c647ed9410d9466040d9f9904f42c74024bc7ec208e83aff0a1780b0fcc7ed747fc5382d756c05e08de2ba3b02274240905ad94e0b1d170100489ce8099d412b09436bf0b0122640928125e0c22fb6f0941193b))
(br 163
(k 8 11 0x2608942269a0464c3309026015d0cc9c34bdc470983d59115b0cc363586cb6160339d8f06d9b0226ae042170961034d24e82ede122616dd272b22362174ac34f5cac2ce91113a2e416101a139585852221bd6055c4c0838e566b86a3803c09fd807c77157150530409010022e8fd50a4014ac783604c2464bc9c4f3308544ec789ab8209c4210bce84b080961591c4099d13111d04c26899d22a1a238444e17422577e03e7ac80e06d947a13842bb06726b01c135d33096d)
(br 159
(k 7 12 0xe0220c9c02ed0ba0e2a8e008095d00a3815411093b681577008078805340109130048c440c8044c191d03a32ce0caec5843038c84f31d3f81a2a664e5e09854208a939020f12ac424e320ce680ebeb28130a83a12fa0ea063e0c1fb05dac4e1d19010b08c5d118286088bdf02ba260291c7e62f02723d08c705715d071557)
(k 8 11 0xb670104e8142ab88b09c085ae841111951600883196585045170216006148507bc0ab8e8b21309db484190464eb0f789d5db53d064710de12ba7a420344cb223162ba16d2b3a262147e69d6f1d0901032461e8320ec20a90a2eb7ab58851eaeada5425838bd0a3a02ae02a5781108d61d011906ca703977bc090850ad604ad87404f42c5d29c0e86d2c1c212d47574f45d1755c5d3d1b455dc3f306c1c1b2eb5a545d1d014717)))))
(br 170
(br 165
(k 8 12 0xbab504704111b071ac9706c1d6c041b2104b073f101e0ec203b5c8e36167a2388e0f610dc1141c241a11d147d76d423ae8dbb86d0fae88e0441f621ba7e2ba8fde5216ae25e1f06c1c1b3bc2f1b353bd6a2236a3ae9d8d60dcfcc090fb7aad8132a02660016f52b0f00a7601571278e1fda4c7c049fd83f269e01ca4053b00e99a840c38e9bd053d8f83f909004e78acbc47fcd6dd1fd31119)
(br 157
(k 6 11 0x7c0795864240c8cda4498c876663f8a0328499d8a04a48e217d08e3b3306c3c0587f8167e37a1a1781ec201f0b65811b040ae8fad8744e660484f7a0f1901)
(br 163
(k 7 12 0xf8e095715c1384f2b1bb10e8496654159380aae0fa5c82238a0bca40b0acbc7ec5a9a95e3c041b0ae0a1d0849c8fb1b504e08d9d897a158821e76a0aba0bc6d063d0b0664e0d46c3327b108a335d2546c1b1993828351b1d070d00413998047c079c18cc33c50ba910d838cc042445094cc16229d209335d0d6d)
(k 8 12 0xf2e8fa80091c945d078307d270d0ca07273f10070d7d77450bc8e0f1ad1e0f0b138254a8487c22ae86bb98e176cc24096d04a1203c247d6292a4c7c2c078383e1604ae86c1da80891df41af1c3f6a1e5603b621e0e0f81f2b1d2715c09df47cbc0f504b68ddef08efa3f1b501c82c535df49c3574cc1383f140f01004639fdda81062c3335b5078660e3e5e1596a3e0922ee409930b7d1929))))
(br 152
(br 168
(br 90
(k 7 12 0x231db14082319bba382e8bac28eee2d874045c0ddb80d89d75838a4e80898320059ccc3e417008ccd32d84b09d8461383a5b19c3a475f83c49d74cc171901fb5d138d85b0eae81f28b27330c80aa87633aa8760ec29983dc0ec788699d0f90cf3b165789807caeb580f95d5b3f301cd)
(k 7 11 0x3a1a1fe06a2d3cb14381ee3a19f362c03a7f2578e0d61b9000dc95e38b600d0b485c8080f8a0f7a127a686a670d1300f3afe72853401d9d543413aaa1c2757aea1919da3f317634b11a56cda8703dc753cc2eb359c3a2e80c581ee13cd3c40407a86a87144c1909d745d1943c3a0745c06745523817333b02f3a024a0f703446330bc40f11d171b43a760e0fb6109))
(br 169
(br 178
(k 7 12 0xef5ac281f2923134b61fcc3f6599dd6c7cfff140788363f6aa2d5a42f3cd811679a1fb07ed6d2a1d8f019d0d38a4c869c5819f110202207041ffcf8b4e28f9020e005334a4ab1424ceb58508c3287ed2a9ab9013f3a1034e9998761b0a0447c4d432307c4090366331f34e988c1a026a0f7)
(k 8 12 0x10a6a9909a027e61f9918b50fe80f15a978ccd080e99ed43c3b8f0bc664fed8411aa8745202f10ea788f9ada96a012141ef9b321fd83dc360fda5404fce2c9d19c3471094fe40f78b09002173ff0660217d31a61fc849fd8666984b88dd0ec69a6133ac205cce7f600414852f13507b8173fb03d5a61983dd6c7cd222d55402f73bae24c667f60f78b1f04e848ffa19264d0d19fa608bd222f0a1b6cffc7b5b1f2311))
(k 7 14 0x7c0c918881ee47808980f4f32640ff0f610240d75c047c440fe42462ae4ac9e9a0cf14023e0386ce81fd074a80407102dea9f11fc5294ce6b82c2616840d03ba60d013507b899d899059c53cc19230167780664fec05803323f42c204a7f2120aba63207404cc711c433b8a777efa49d8d07f6714ee984b082926404cc4ca5bb801870ec14675c7c1e838011f19231117)))
(br 179
(br 165
(br 113
(k 7 11 0x980513abea0f9134f95513e4560984c38d44d135240b19d2c7c55591198a59b78488837b7da147a223c8581b8feb83e4925385c8fce9c2b34d7913551aa160142c3c0f8a9c4c0aaa0ac969a091d2792f0586f1350499d2c7c45bd5ac55017eceb095c284e8985ea813d507c9a80b338f846fe2c872a51f0bea9d13096f111d)
(br 95
(k 7 12 0x6a83e458958aa2747cacfc41d33a563e095d6104b2b2e8f8880faa9b826112b04c09115d6b124551a8984b4d248963e2c53fc133f109111240ecacbb0e55130962b1f30424456c0ac4cf4490f16256589670aba22556b7f30115d2f3681e4d2b0bcb1368884ca81f0f923d0e2ea388d1f0488b085f5856a81f26a0ba12de9511131d)
(k 7 10 0x221f8b576c9535b08ba15a58945d6b4d0ac875d1b0263602c6c9d42b0804d79ed74c70495b7ab58260af5724089f8b576cc925c4b073f11fe8de1795b5b092e156f41c8909b7a8dad80f91104c13dbd5046d42f3548e0488ce87f0f385611d3d)))
(br 163
(br 175
(k 5 7 0x87178fd832912904c276185354a5329b45e4e358f)
(br 157
(k 5 6 0x265ce110ac0f930a08fd8165f81e6656b65fa647f8527)
(k 8 13 0x2e82604888ff8612487b591e0f9503e4593088982264e0cd9b1213264610f115b1ac1b139789e615a4878490f03c5261271102c5e0243c6a0987ec447fc111243dac1107ca81f26118444fe42a3c4c9ecc070366a5e0ad243c6b0b03c5261115bb109cb72f0584406caedc22b215836b29e604e1fe20da99c341b11c1e6656c223c4e5f21b1305067e90d082c21209edc27110990788904cc3e4a5358cd847c5fca81f261029fc9c0fb5f88ac812198f9346b09a3e605270d136d)))
(br 159
(k 7 11 0xf03e0c07c19ac4faa0dc3c4f6a43e686b2f2042c649147916668643e50402c7c3e4038588f0c858f8277d48864262cbf0c9188819c10325e63aa81f2350fcc45aa16fa0642e3c4c740d08813dbd506e608589d9404baa3e17076a04506166d22c261a0de2c9213d54d09c5e6d07c34cc0764c2c1d2f197f)
(br 157
(k 7 11 0x30817160741d1fb3f30a75b0fd97c878b732220275c1f207cb34323f603e675164e1f983e4750403c4363f66a82c74fcd322fa832cd1fb2d876044c2ee68261119022320c23e2222e8462d7cc7ec41ea85d8361264135dcd5b0c21109c5939083764ea8089b8f8a043a9a1b82c1f15b07c49c3ac20dd6c3a4c9549ccc1117cc7ec34df87c49c0b1d197f)
(k 7 11 0x3e4ac4292e1ed6179a0c8b60d9f5ac2d542c4994bcd1122c1611c689a1937552102c565b8481613e6dcc227ce2aab5807db848369f20cedcd4c530c5ada541a9663f62053e5aa356b3556d544c3d05812b308f33c10cd9b3a3fe3f603c4842f90f6b3249a178f4cc17caa82f356c0b95115d)))))
(k 8 12 0x22469521011233d06626918884636aaba08822b606d54850271446c40a04654110d6d3b1f50aa82099f8b50ca1702557d07b8885bb152a2292185047e24893278b0e422042cc50cc455410426aa4990e28812040a410f1557d875d0fc990b01ec52503ccd540590c12aa03c40fc55512484941f89d54ce1e24028764c2120e289b2a17c96c07b898281ee3a1600a42410143b0b262d82762050e99aa8569309a5609338707c1f93024cf16e27c5a51f33044115f55b97e3327956d3bcd)))))
(br 171
(br 86
(br 143
(k 5 6 0x88fc2300c4800a55b49c2e919f427015563)
(br 149
(k 6 9 0x5d8b46926243c0eb8d1d2d00c4aa87634c480f2b1d9f888112d1d78a010504a56193f87)
(br 179
(k 7 9 0x4e325e00ad6fa190b0fc0b050f01905111705c5e8d8ba496b6513d437028b8051b1fb138891ba48b379176b195500a099f8c8c5111858c0ca182c147ec07386fa0f2ec1ad8262044c8161632787)
(k 7 11 0x76f786c2ec38a49e0c099b82287a576bb81def3b46c0d98413a75504e1c221e20730f5a5d148aa0e4e325a12dda3e20780a76870bf092aed038370f2901297df59bc3c18cf05f84bc0b83aa89ea56a7dc38c90e43a58aad64387881ba4aa81492e288c4fb7d871f102b23c2b2fb4b05112b44b075517a575))))
(br 96
(br 158
(k 6 10 0x8d10a122607212231108dff7423002faef1305e3674dc43eba3400c39b90e0ec6b088d10e026e121b8891876b7ca78090f0709d1c4d045f86c8d1d5508fae13a9c835d8b8789)
(k 8 13 0x985c920297e6b3f03011ac03bf7502f7e1f879741d85efcbbae2217f4aea13a54176b010fa813c38d62e0220c3c174b03dac569ea96fdd43ea1e6c2058c5492b7687e050305c761f54ff00aed3b00a7a2e1f50f31b0467a5fd287d41562524090ff96c4f0e037610a70e2c983dc11018bba80562c390e2494ab317110143f327ca74fc0c5fc38fd8ff90e4e0f2b303015545dac046404cac921e550340501870ce1f9898082f9127bb0e24cbe59e145f92d9d1a23cbe44c04fc8516d2a020a0f703cd))
(br 76
(br 149
(k 6 9 0x892b2e8785aaa028fe1c5d7682605248ed89d707e74ac442d012ba132dd9c04639a404140285f2260204d64132a7e0f703)
(br 158
(k 6 9 0x165fc7101256699d131a444dc5910e6e2713038959eaa815b8a84f42d858c6519cf40b53856e25d8789)
(br 185
(k 5 8 0xbb5601b28081ee7618c0a80d3c5ae0a7a2e1f5)
(k 8 14 0x1480c143d00e0cfc3a828062a17414475c3184cfc0a754f10ee2a2fcf405870b85d8717e4b3d174f105d3d1743eb808bf3b4385c4085d2d7e9e2418f75dd5840712b1b80cfdf4a51e8bba80313132263f630069e229051a43e6e020174b3d0260c040f8a057f0e0880c5dd5840107d4fc4d603c060c0183ca42eeb6b920538a3d150fa80fa92e280a95b889c6e037d1186e051707bba8c601828e2634488b155b82e220a7e23187f29705d521c37a828bb080ed801d54da02750f5c2091123bb))))
(br 206
(br 66
(k 7 12 0x51b4a819877d15032028780ca402c283dc0520919d90a232fdf4231987750c2ba3ea1047e0503c835d0d90e32be60797463028db58fd80ca0c38822d574fac2c64e64aee54040061d040a22e2467439f81e6806bf9b80086c241ac2c6438872e87804cf171221f5c438483454875883b092f919d0faec210e32370923412d)
(br 46
(k 7 13 0x22cdc54999a1a4386d6327010c61ab9002da07a8565ea1a3e21d1a8246c481d369385a015543b184b08669da1d041f50082a2409234acb564029d86e19871500d83ba87d4ec418707d58c6d2d034bb0c8f88918016312a1e00aaa1e242292044dcc606c0292004fcf5ccd8d890eb920fdb746436cd3f03)
(br 36
(k 8 12 0x1fa3a4c34d20617ab9d2415e39a4028a8820531b086f4835f08496be92b19b2a2d05a8e1f53486d0832f48ca3ff7e6917ac9ac817bc1a85b61a20c3343c2016d2b6c1d087b265ea0b4f433ce461fd7844349c5926430302aee6522da43ea1a239243ea57721b73436dd86427cd19a226d93c5052ea1f57d0eeea1f500f3434a50c94a19dd1387d48c8724814328657cc036b6300e1f56327011f)
(k 7 10 0xd20634b9d24a173f48e776c580ee4a1739182d41386840336c9ac89516c485a824e87ee2411ff08c4193e7004bb2196a54467f234b6c191ed68460c8474a866983a10907d404edae5dcd93d30dceed1b686390765023419308c0b03f4d08160709830d))))
(br 216
(br 66
(k 8 17 0x615d1f524c561b03f30be85c0bb0b8958ddda05d843607920286e0f71309dda3181b0ed83f2b388fa4e37bb00c552fe1df41ee1719750db636100abea019f8ff85dc58fa264100c157d41300c1754033f02c92030bb0b58c20780f25772a022a8030e00436618900414338560a1589869f81e6916034092b636103d0095b18012b3713024566119c0317121185626048342f52b61412d)
(br 46
(k 7 13 0xa50d82761098226103db21c3d2a844370317c905fe297efa17a51fbb01487c521df41ee018b8cba80308ed823760187e05111921c3f032ec32223f61f99a4374900ca430b6d761547c5632fe62ed61858c63291861c9d2a02318c211491f500a225924d0ec2438992424808fc95008283dc0f340e9b50e1202e125669130dc0ce75d91872d683a4c1f9b580227392b592d)
(k 7 12 0x11a18877211b1c09924668b47fc0d2da4af03ace782480d2da4dbce1241f8ff81b484102f08222d1ff73918258c8f444ad07b7e7fe066d599319ab311d587acdd911c3ea0765014b22301c9868ad07b8fb0eea2e8fa8823f0883d01a7cab41eed60c30e82891b619616327325772a023b8014b038c85287832d09)))
(br 66
(br 226
(k 7 11 0x1aa16b544c2a6e007548b2d004272d1305c3ea33916365a4a8dea712701616305e20d804b4fcc08cbc45aea150b4062c00aa91d0ec312002276f93f31d4bc47521c07548738a2c542a89c04760684e030ec20584e2330aa81a2b872d4106c5543ba8551aadf206d6950111600c38321b031f0ecee1b0d1505)
(k 7 10 0x117aa20405aa26153722c0116898015d0047ff3fa0b8b4870171616305402710045a7e616202c60089b0c499a1b07e671133b58516ea02d843fe1f9806c2019bd62dac619501184031922c6c54140d86836192f05d5411af4661c01004ac6e190f0ea4a80b08ea011922c0a360268b2b0dcd033f))
(k 8 12 0x16a09760bc2464980182f08054be9a1c70e9015bf4008281a5e780503a10440726d2028da8257a0c1ac04647a9742184220a36a0c9ac8063691f3823ab20c7bb21e87a08c957b06832602b7a7a1ac729601fa44687bd83a10368e1f54981d94340a844dc011c4b43696c681b273a87d46f521dc405858c45f4acc4687890a43eacd05513b0b180854013349c5513d6854b423064b42701874109)))))))
(br 181
(br 163
(br 130
(br 152
(k 7 11 0x3830e2a14d331ce5ee089856c9e0e05ebaada28641c4980eb68a02207ae04576dc260ccf015a76e4d04e520103812455d5b331f1941e632ed84fdfd2dc144f176dc9d14db03d47ff6e0497b999866b5e80e4a4197a66655d4d0d0fc6a4680ff97bb2898092f7119d0bb1a2d0deb4239dbd4d414028f88db80a07fe744c47304bb1f1a1286407a97cae8819d8d114d43)
(k 8 11 0xbada089b41eda8de4e060a1b6dc7a5b81a0968073d0ba193508978b75d09427bd076d033bd12838a51e8ccd575540cc5b6e8217897d419304cedcd40fddb9f81ba860849141c09cd4228a3084425741288b7a0e13ae86845078aa0fbd07027450713e58266bada3ea418ccc31917a661397e6b47650d20c6b5eafccc03656d0d42e8f2f4d6bf0cc29e8018db28d666192f01))
(br 184
(br 162
(k 8 10 0xed1f89f34617683e66022c99a010d2d41b8105a36018f034a1055c64c9f5cbdc178902c39a06969d2c727c9d22f563b0843158687fa7896a0a938042d1bd74f0ffa3e07d841100585ff49e25ea0b8b42d4f927989e200ceb0e380161168275a8a91fe81617fd1438e594f10ff11f6a0ce3c040b8b6042d8f1b05b02bf0b46c690442a3e664faeb63b7346b83fc9d8f1b0f5dac21ebb6d46f5272d2151e977687a2f33016f)
(k 7 12 0x1600b6938ea0135066ea5be6aa8da38dbab817dc985d3533856285c350b80888aa0f4f3085353150a22ea05844048d17e4e5505df98854088902bf27d72d59032858687f6db1e104b42eaa35e043fb8f57275022209cb43ea1e3a8275899a3e661fe1709c270f99809ab09028f23d025e6bb696e1c5a41a628042e3faeae02e811fd71115))
(br 175
(br 190
(k 5 7 0x408912de129e62095d840d506dc0116ceac85a0115c60a096806dc2df04b41b016f03)
(k 8 12 0x223f0f90127e9e60816f55f509dc5349e21380edc031396a8f23c9dfd4070b82e03633ac206a2206668043e4711504e0f089f8d53cc0f7008069e20880f77523c040d3cc4783e54030107b9393a4eab904b584be4ad0d4ae039313dd2c1a845842a0a8447561032f50c11a888187e9e61505c1ee0780cb58427741858d12429f8c2152f271047eaa0f00e2a03edd3ac2ae185bc07b74e9a819ba804366a1a93c4416f1046b6e18dd4479991ec602579d61030ff))
(br 112
(br 86
(k 6 7 0x4486619eb8f86a41c6ac8d71113a71115725c810bce84ee2c6c207cd64a0adae541a52802572b3313)
(k 8 11 0x1075cbdc3fb8184519ebf4db9b217ab2a78451ec984f06a3a88eb85a26b77e561581f3d647506bae133099a451842bd709d9e0667a73a0cf9d130014fb2b1c46a0607d7335b24c450d09d1a008034a009581f5ccedc7c1146622061acad841c40cc31add33c3e6b094252b2f41ccf5edc630b504bdc5ba084c711518c82c29e0cb2a252b2545a0e03804633141571894f7056260335335b09))
(br 211
(br 76
(k 8 11 0x56031300206c20b93a5a1398404458cc518b3f22262a788111b00a798008897c809c50ff18a9e2264f12081d71f0188889c536cef453bccc0085f5c6dc454331393a6bb8e781995ce96b093a07b8b7742b08a07331f34e289ab896252441e6697db583ec5715e3c01031b2140103bf04a0e2a95c220f2b0ca4a6390612562f503333f0525d03fc9ccc01eb8d8ba3ea4a8962b03fc0ccf341735c6c4b06cd65e3d330135)
(br 197
(k 7 10 0x3e49e600b083f6f00cc33a448036f535b70ff02a668cc0cfc6a06466de0053cd3444810673b1ec25f2225025f23f0d44f92fa9f87e754797cbfe8853f6f01ade07b83ed353c44c09e67f69d1105b028f6163023028fc5001110904c01033335d7)
(k 7 11 0x447504c6c23020d804d4cf2798ae412d6115c061685ad62b8fc7fe745ee018c2ae9e0fd543f1104d5d34bc4cd0da9405e685e36ca12f34ea01d54072f1b33022033f00d8417999a808fd8c10305c66ae08a1a330375184c61840d04b76420984cd0d8ccfc0c378269a7e221f8714d4eb0ab80faeb8d84a03cd3595)))
(k 8 12 0x1f0f90d45d1149002661fe6818540f70082a110023e0666c204c2b8a6102d320083dc0cfc09e2804d53c42bb144c77a055d8a2207d59b8a010193a66804bbae226a05bb4cd99001b533033f1ff0610d4cc0dd40581ee33033fcd3b46b5f85842a3cff34c206029e601d1576cd0458b260fa97f9b2a0f70a4bf85478080026bae3e226123c54448d76c15e384a1306ed01eec2009a8fc2fc9d614447c0c8f15c57038300c561f2177141fe6a176140315c7808999938220c2573aae0f72d))))))
(br 147
(br 158
(br 107
(k 7 8 0x2b6f57e08dbc11b7f3c683a20a9ec42fe156414acad1d4fe3f65fd38bf9d01370cc9653912138280df856892093a47d87ec029e20a360603bde5e938787f0ea7b8b69658962a723bd1b07)
(br 179
(k 6 8 0x3f8759425849991a0302d1a0681ceab8fec623c59119f98e85c5f86d944f93699818281627988d164e668d6bf0db282fd27c9b49c6d1d330389)
(k 7 11 0x11203b709ee6b0b2240d5c035383a0281d697a0e4e0ac6e0483db80eae15cac570315d7a0e363f80c52c48741d03c100ca40496c940d04de8393998375f5036bf21b81df6dc7d2701c06ae0df3c019481c9c0757332c4292c41403412fb082d64b1d00efe95d41d448120ed2c68ae166242cce8e939583f3208e85806ce89814275ba088d45ab8ca33b70cc36bf278903cd)))
(br 179
(br 162
(k 8 11 0x5f874bf1acadbfb51751ec20294e61d59195ead1d1b3d1577e5f846d76a074d61f2576116c448d48c61052730c743597abc47bfaf31b6512c81250da4e32addf805b91f495af341fb3580a370bfac2da4e1d0da3f6099b49c048ff83674bdc1b812da3f61b8129f21f36938da3b6e5f9ac1fbd6f16e615d2597a2509effacdb1a44c3f56118dc348997e44888f97c8351f04b6a39b65f92c7c616d1d5b33)
(k 8 14 0x4e35afc0a3a0dccdfc1130896bf01cb7277d07a0e36fec609e279b5c269ad61d2d83a0ee21af342c7fd0478a054f1046756e09a2d5c9e244b358d65b2fc74cc5c11888ae26118288b1f9c48666a050051b6518c0a663fe3f60b819ce8be55c4c61630469e20dd7c48665945984156ca513a36bf6517a9a30a2c26b666118461f24ea3d858c9c3508d171208d17121193b162f9130fcc155c0fea17148d30c0b184733176b5d))
(br 149
(k 7 9 0x3e8e8fa314ac161ec6134b67d2506827e71c41d2dd88264e56671203e45b490669a09adabe287907ca2c924a458b692670aba2fd7413d88b65b825b614cc0dc48da05571f86b1b4cc9436b2df938683f5b8d96ed62c4fd6e27337d03)
(br 143
(k 5 7 0x72307d077f6306a6108918de5bc5023b161635d)
(br 173
(k 7 12 0x492b0cc1cc50c55b332162c19c28988a3323575d09a462e9f5145d5f8cf139bd587415c4e477b626652118365f86836467a60974370e868361d7d03fae0798fc351f978845bc290edb91a28da370e84efa498178c78a4ec4dbae5ee0ff8fa23351821a231747cffedc11deafdbc612de2442ae83fce2ae03f762fa853f0275baec28c11f23355b3303)
(k 7 11 0x1740507f818686bc48188ea710cf30aba4600a061a1ce07218346c0cba46118c2b535c6c0c5cf40ff9aceb5b5d0a4308783f7804ec47ec0c1701af41c0988c7fc4588d1dacb111d638a0f9199e05855b5d1b00c0f4480c1c0f2911613c52c40a09b6c289f21290b7abe2bf235d2733))))))
(br 159
(br 179
(k 7 10 0x9c8e0c8bcc8e0e9fc9d5c2f32380e4eda3292266569e46b1fb1387464bccd074642c6481e0c236515c0a5a478bccbf271f42f340aeac9c2bce9c47e3596cd51c912f3309c6b0e858d61d2f1903)
(k 8 14 0x3a5a074b5943f846065a1188e1fd8b6c416d8878740c0311d58b15d2c43c1d5ccc04cb55c01574fe5a3f8461e22fa4da1391916230bc8a26b6baae67de1de3fc58447f272f05846065a09466caab047ba1f8e8381d07c109466ab0cc3a0e4eae320fc0302fb5703b10f09c223aca04e3f030cc271f81d887d5e68220317d4fe37a8983222ae03c46606116ba1945570ccbc07d0f145036b17a8a2f33b1023018c97846af03560957a66066325f020ccbcc33196f30775))
(br 165
(k 8 12 0x7895c1c640dd2c323fedd3581aec46d2d6c1fcc3de1e03088bf5b00cc33aae3a7a06f92d6258bc0a3736ca8960be69cc9b12f294d617ce481d1d6c52a58e837818452c162584b569e724bc25e485b58963a3200a5efae11b786e239d13c1b84ce80a1a9bb78461a80a6d03a705ab5fcdac5f92c333a1acbf362ad6f1d0077e1fea586e579bc660617e46c1ef42f4b80f36d8b6bc1d33036b5b3d01)
(k 7 12 0x15600c1412b7f81e2d6b615c0c1b2bc486292aba1575960416ab807c87b18195fc280f9412b8796b28e80a6302c36a2c0a170232c2ae85889c4c4b4289e2d5c65429021b8f0b8912c37fd5938963f606c5e786271942cab30f252e041fb4a9564e4086c2e3cbf244ba8f1ad8636cb0a06020467aba07813ad99a540223578903d00aeb68ea008467aba2257631f5)))))
(br 76
(br 169
(br 152
(k 8 13 0x1eec57fd38a26e44e9c4440099c484c598e0b5ec274fe4acda6612c215a5d8e13eda66616c1b48a84e95848eb0399a6b1cc52853a5a0480b48985e6a704cec8ca53b856097242440e480223db26d9c184092e288c2e8a3240f7a11f24765622422dee1c454278a13a1f5cd70a93a228e12649787fb3b558761dde83a288a0b83d412419da7b847a153d4eefc09814fe112918c8e0145c0f38fd73bbdb3331f)
(k 7 11 0x13a6305cd41f512516031202a3b020d4551c651c53a6310a2611350901870291d998a862c58d4a476ea3298e090e85c7666025e04a025f9dc189ee4092e685823110663e0b848a876260b5643f3089184d17120054f7a3b059161100584258c0b1d82b6815c510a76660f707d48c3f317a5c47999d80804674c67e2c1010140735151703a3b1f302e760e0f72d3d))
(br 163
(k 8 14 0x7a57b3478160cc7f42e0e8a03ef807810112fb0541183888fe93998ed331702e3c15e04333acf45c1c6ef40723c4382f040b8f818306308948120e4e039542b87c11b5ce1395bb63ccc946787cac3505d5c1e444b8480166cc84a1605cf41da466e28044cbb8ea8a2e3e0447c23c059a3f3204c7fc274fe43fe3e6125287cd663e56669619a3ff0a418cc94a5418150985ff7113afdb9c17112b331fbf)
(br 165
(k 7 11 0x755c8e1252d7eaa038e21f9baaa28248783822154700e3ea7638ed2bb0848e857d724aa96207a381e7f3a712d8e3a02660780e4a248474c8f84a5bb856a4932239b8c7621201da42d2c1f3bf1620e37063b1071bbb404070bbd3d)
(br 157
(k 7 12 0x253237058020de3c1e3f32d1d08c0589d5734024adc44e0b2d8913a6362898927e891547a0f69d8e1fa495b8801255fa449c0280cc8330f1252c3391002664a6eea00802e21f991235b1005c4ac009f99b87a010b15)
(k 7 10 0x4274dc3c05750711b02d2c1c74b405968a72d0f01e6e12afc9c058d5407b8e80a0bcc4e022615954010b49890fa3a5f805c4979a580802274c84a161ec79a0bc04ae033169382ab8a8912f122bf0509ab8589992afd55d40ae660e991308c7509913c5573322c49b101631ec0133370f29)))))
(br 96
(br 158
(k 7 10 0x982f557f234742abf84e75ba6e155163b1205c3b8503888761dc2c38260c8f981fd17dbf8462e0eaa0ed1d4f5cb097226007551611232f05027010dd09372441f623b0e03a1226074248d54468655422873b41)
(k 8 13 0x45a35d402aa05ae8214650becd34d44c0998604140413aac482ea3d983a7a0deb59aaa04e6a2617a15320a2df5cc28202eb0e0345efe0988b0503c4cbc2fecc061cbd5f86555d4a42093ccc21321d7e41ad9a1c47ae06dfba827044be6cc0b0503dc749913c3e68223502f19036f4cd7e4e0166b1e3a02760ee8e124fc2b2b43faa0aaa0abae7f37357501405110c28e058c24f305d5058ce82b083e326a024d40a8d111d0117))
(br 86
(br 175
(k 6 10 0xb18893f307b9691a064058c15c6d3dc0b0de352c13192d5517446048165e16ec2c604c49f9968325d4880c384b7707c6109330aa02322e47a4455178c8027f4b3b)
(br 87
(k 6 10 0x22463169d55405e6a245575870aaab7529044ed1b2042747999da360cf17344cfe237343371753b3b4ee191c4fa637517)
(br 197
(k 8 12 0x52198de6a700bde6806405558c53c586301d7297f01403cc01718b05290024b0e55825290707d4058dd404c0734128640400b187aa8a755878903ec0fbb12cc0d7bab1ec1f60e02266520fb47408873300992d9c3c083ec057402a586408d3d4646d118138736f585e69f64a3e20ae9ea8abd2588559a7a8c8bfe0460c32cdb332808e09760c32cdeb0bb06cd4fb25810008fd983e131f34b0263e61fbd02605e9439b4092325333b)
(br 208
(k 6 10 0x871185776c7998cd57812646ccd148785c17026ae1b879485723369d8770eea07885a11a50165b9eed0fa8226145842ce90b03ae1ff60714296513575d)
(br 219
(k 7 9 0xaa8a44e8fa5f340794bf80107e6a1e2406554b4c6179541e520dc32aa03dec061dd421dec040e0fa90e2f0580b29da570590e0366098144eb18144400c3924d40082c4d5c7fc4707a1c1b0b5ff5d)
(k 7 12 0x6281b3b8902d77343ea1d91c3b8709432aaea3f80a099a845741fc380aaa09827ae6aea157348d010ae52fe18c3c00b1aba1c130280a5a38c3aaba8570708d05755501f2c649028c60503d0b1a9e2468175c045c5715e04871a844aeca0595c1c6d2b9670e0b8580ae87e3aaaa1c628368119a7989ab83fb632dc147e711108c2e01353b7f31ff))))))
(br 66
(br 226
(br 87
(k 6 10 0x19a169d42b0e2b8813d928657eea0c8a948830c84a9f70241867ac231b19a1a2d11df9d8323d17)
(br 197
(k 6 8 0xb4a40d0042d00a0c38a8132d014a40092afe1dd4eb0fe1381250c90a1fbf3b1aa7108cd5fcd5204d44c42df83c41f6428040b2d81055d)
(k 7 12 0x754390e3214a1efc45c482ae2034af7a0b0503dc572315c04d5745f865d4291d85d0e2a0d4542650a4c872b8f82aeee855750561c8705ae89d02c2b8f86ae829045d07b8ba5a264390f0206c58aee87a0b8890d5d4705c2c17065d5542b0547e1cbc57fce10aa0ac3a08480a43a09581f118287682da3f836b88f8285a26ae026ea52871d846ba3f8191f1517351ff)))
(br 216
(k 8 13 0x3f9141d80dd8779a1183e49e68b2d0132d0f0345aea07d4341ee0fa918b5740f3b46eea1841426bbba05c2c173aaaa1cbc47f5d8659a209fcb49d7fc279828768202dc26d2b8fbf8521aaeb747516978898ff82d3aaa8eb0e2a8b8fe2aaadd4a41f11d6042e2084c6c19bf3bd91f41ab08b846308bab8059747c37342705a44174481426ba1d8830e3202498f61a2b2248213092d1d)
(br 206
(k 8 14 0x15046ea02a248b63010add876010a8c9139a40afc4102bd9687555668ea0f291d42a5f854410f01871fc8b8922cd40b055d0520a3a8161ec6448561c890a9fc0aba3f814ec9c1f86a0a4175015742d15dd5f30fe4a318ec2a7d076eacd850d17619752307b852449fd54413b2d5ff0b47f0f9014fe9e61aa480215c24b4547fc3358ceaaa3a8561c1bba85afe152919a4a8133433d607b85a23411b0eb0a1688d06fcef64871d9f4461061c7602048bc0e2aa1c230f412d1d)
(k 8 13 0x2a11a2803761d8c91213cd0eaaa31e68011f179485e18c047e1c011c40a2b9a91ae829438ec34751d918d231a243e42a024e1f8142d1305c1a2bbabe607d81f67e203d8c76898501e5d571be45e2ea461f98ba0f072d07b86a7f238073ddd175ff1c4fe03df744c130487656573f09f24627c898541415055240b8a82846266a3fe1d42b0e03ddd4fe168a9487517d928bc1ee76095dc7a1917d902e9a80c381f2611705c5a7e605c3d223285d742d192f01e5a489d8012baea44322e0e0f71d))))
(br 206
(br 46
(br 175
(k 5 7 0x1d8543b0a999f409e3cec3f3245061c0473a842a12592d1ce072d3761c193b23)
(br 197
(k 6 11 0xec01bb0c8c79a0830eea3f837a9982809d835110cc15775c7c19668b56414bf90e637503ed74050880afe764615c1401006061c6d00e1f33053b15)
(k 7 14 0x163a8294782aea38051bbaaa85906a7a87cc4a1040aea151f8706d6318c029990e02762baeeb8f964111aa48352bae8ed0e2a2486a2a5e23fe1d5559a155d41e521040aea89004561c0931924c54486e875988cd75c23050b4bd235ff0cc33c507b8b40f5011ff5d1fb08c230f164871698c8c92ea1d83e4321dcc8dc542b8a88e0f7d07b812592d5ddd)))
(br 36
(br 90
(k 7 12 0x566d750a8760fab180a2a1a4384eba337648d02939dc28d73862dd48b03cbaae1b4ec54cce10a8c8ae3612624ba6c89cef37141482a242ae687d58df45d0fa81a4b598ba0531af9933ba2e8e8324eea4601f62c631ae8ea5d05174e115866dafe63fe438ba76438eefc40ac38ec0d36b1dd887e1158c87636b1e69388f3b244191fd871d01)
(k 7 12 0x126d24390e069dec858998b71c0531868e8198b4af1c8b0ec141693877b3ae1a2bd224f1c93694912433769591a610aab80a8905512d2ed8b0142e8a4162c0531b080a2a1b723682217ab6c984b7b0b6fcac411488acd3b172f65a1ab239d42386857cdd4a15d1c2e7014c61aebba068afcebb0c9ce5a4e1dec90e3b1d23))
(k 7 13 0x63b9c9f5074ba3b4f70d082050d1500bdb0d03454054bb1e99053181b1317720d342e78b126d2e7114933c6d9301c3564432ca5c56a0f8685ce1fca4763181574348c150742215570a4767e1987fc710d07e63a0f234c2027f20043ac342c62b58c118e85ea370075dd401158707419873688ced042abe83a022a9cf0e5a27d80fb6830d8909)))
(br 216
(br 46
(k 8 12 0x33436761700a1687238121f115d056375507e3f0eea04cb42b368d5d423111ff0aa8714878aa2943ba83ea0b5d0aac63ac38ea5202c1308c38081357295d1ff1fb15c76088b8e21946bb46eea0284c090f88aeee8413f87d5d1121c7608ae87fd7468a74699b18087c8f80220e68b56487148bf013b2bc451f004cd748c9c31808d503fdbe41f2022d590b42dcf18c2e04969e8120ba662e3eae17e9f41f88bf45d743707fc780b083f10d3e8c63b0661cba020496898ba191b4b45d57231d)
(k 8 12 0x39cd90d0980f749b4b9d244302d050b507964c5ea05a0edbce2ebb4348c03e78220d105b64d641327e8c6308283ad913d50ba0a632bd77131604d0d5c21c2ef762db7682d438aebaf6261b720b974ea3a9741704c22ba41965d774752f15ff1043b2e8888d1b99898ff85d112088d2321e2e249c209d85c0f743baec82643a3817c1568e237005761d7e401032aa20c3968196117b11d09))
(k 8 13 0x43a084812da02888463884ab8692ce78ab42e7068c6710fcce312438ed04244101482da111ff2f100c96aaba8557529002f689034561c02a3a1c05af9c580a221187e67109575d1fb132592e8280f7090b888233b410127643ae898114395da471208dc1ee121d8577b5d43868aee831808b5640771e0a154b505d4055d05a0a318b755fc8c7531a1c575d01b42093b1301a8203414a47103414ec549ccd15cea15871545c09ba8aefe1529024e705bb43441233bd9))))))))))))

set_option maxHeartbeats 3000000 in
theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1.H2 := by
  intro c hc hs ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl
  · let fixed : List (Nat × Bool) := [(128, true), (150, true), (133, true), (145, false), (132, false), (146, false), (153, false), (125, false), (156, false), (164, false), (151, true), (111, false), (118, false), (160, false), (104, false), (97, false), (181, false)]
    have hbits : (mask true fixed, mask false fixed) = (0xc0002100000000000000000000000000000000, 0x2000111206001020408102000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal hs ha) (by rw [hbits]; exact closed0)
  · let fixed : List (Nat × Bool) := [(128, true), (150, true), (133, true), (145, false), (132, false), (146, false), (153, false), (125, false), (156, false), (164, false), (151, false), (124, true), (121, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x40002112000000000000000000000000000000, 0x101286001020000000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal hs ha) (by rw [hbits]; exact closed1)
  · let fixed : List (Nat × Bool) := [(128, true), (150, true), (133, true), (145, false), (132, false), (146, false), (153, false), (125, false), (156, false), (164, false), (151, false), (124, true), (121, false), (131, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x40002910000000000000000000000000000000, 0x101286001022000000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal hs ha) (by rw [hbits]; exact closed2)
  · let fixed : List (Nat × Bool) := [(128, true), (150, true), (133, true), (145, false), (132, false), (146, false), (153, false), (125, false), (156, false), (164, false), (151, false), (124, true), (121, false), (131, false), (161, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x20040002110000000000000000000000000000000, 0x101286001822000000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal hs ha) (by rw [hbits]; exact closed3)
  · let fixed : List (Nat × Bool) := [(128, true), (150, true), (133, true), (145, false), (132, false), (146, false), (153, false), (125, false), (156, false), (164, false), (151, false), (124, true), (121, false), (131, false), (161, false), (111, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x40002110008000000000000000000000000000, 0x121286001822000000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal hs ha) (by rw [hbits]; exact closed4)

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1.H2 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2.result

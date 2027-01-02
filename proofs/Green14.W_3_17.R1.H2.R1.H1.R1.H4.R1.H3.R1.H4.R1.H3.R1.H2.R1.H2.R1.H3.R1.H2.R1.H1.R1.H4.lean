import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
-- Credit: @bigdegenenergy
/-!
Green 14, W(3,17). Exclude 4 prescribed colorings on cells 0..278.
The initial masks encode precisely the positions in the hypothesis.
Each round reflects only the cells within distance 4 of the center.
When several splits qualify, prefer the interval from 85 through 193.
The branching certificates have 84576 leaves before up to 8 automatic splits.
A leaf consumes one zero bit. A node consumes a one, a seven- or eleven-bit pivot, then
its red and blue subtrees (low bit first). Blocks have at most 159 leaves.

Checker and soundness adapted from @bigdegenenergy, Apache-2.0:
proofs/Green14.W_3_17.R1.H2.R1.H1.R1.H4.R1.H3.R1.H4.R1.H3.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H4.R1.H3.lean
at 8f2290c13ec0dd27234bae7203073cf96614d209, based on the Green14.W_3_15
propagation checker by Michael Siebert. This proof uses a new table of split positions.
The red-triple pass uses the padding to defer masking until all differences have been checked.
-/

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4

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
def choices : Nat := 0x118287df30e0e89dfa231784066127bc1a081e76c08560e7abc44c147485818e38406c5b0a0c39c6afe188e5e6f814c014837163bdcaaa0d0edc2eb6f889e02422bb85c6e103a850f67915dae2a1e90c64d347bd0823a7d07092fc238fc6ccd27a8096385c100a09e6caa1badb672c8d05946b68f0b01e399905151330e4de6aafcaae829b80bac56b209c8ec1a2609c92688c19eb75738986873126890442b2f07cbd63a248c4a6e28da45f632f9684d6213174652db08e6d83a350c8a55b17936c121324b0c02e1c12ad054a1562ad5cacd3aab3398596523d9f5946c38a7ca85a369dd766635a84d299579e52e6031a4526b53fa9cde75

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
theorem closed0 : ClosedState (140 - 5) 279 (0x40004110000000000000000000000000000000, 0x11001111111000000000000000000000000000000000000) :=
  (br 196
(br 170
(br 192
(br 151
(br 102
(k 7 12 0xed08c8fca060a89c14ed05c8fca3200cac3f219557c471342a27ab03c14052291c64fc6b4250544a520a828d41a8285c96451bd1c65942a70cec07d8ec8f56599a8144719ad2d62c0301f69e32548a4328e1db546a47ca72548430e8343e48ca94503e52c0d17122224e0ec1f61a2707ef02054b0d4350500ced14450340e27b7471933)
(br 99
(k 7 12 0x46be3a4b1983a470e52ee42b08827475703aae113903134308e83948aa1f03e97022f006270705e6f13e24f3dd5bb36057d54112b8be1139045947d1c64d70a8342f144541c95d7c9d2c810e72c030fe981139271905)
(k 7 12 0x635701a935fed841ca4038e8f61db3a7d98be15e440729a51987913a781788961f60a222a23984d49a730e0350a889c95c144707072f2aa0148eae1cb5839330b854447c644311f8447870232388e9ef20e178fc171191de50ca40f256d63e0fbd8f2271bd023e8e326ea9)))
(br 96
(br 157
(k 6 8 0x1d8d861599d80838191f00a93010c928be0cc983b78320298c9c0c828b401630fb05c4663b315)
(br 145
(k 5 8 0x1d90808bc4e3a0943349838c8010787aa4c660ade06a3e1c909684224c047c390f0515)
(k 8 14 0x66055980a1f6018d40ac23a1d83303231ec24cfccade7b2ac36c20e5a1840c033507c420467766022ac6a90076f0ed840300c543ed2c0eccc0d14f6329e0f8842582a24044700cbc1d8192d8cb318407c99abcec04390f1d07548275f01e441381e44cc212652e2a076501cae1381ccc6f0bc9fb64c450793be52108e0fb2799982bca4e72322e09d2c892a49d3c610cc016145190334580b089c746315a5)))
(br 116
(br 145
(k 6 7 0x15cc05250b40a498c8f80fabaf8f252020ae32055f014ae0299948780f9d84a1f471903f5a330521)
(k 8 12 0x53c1b80ca41e498cc04030ec053c07af8843d4740a80fb1d89d2c045c3708452648285e62b9957c52213b014f6325c216b24c5221771380249818be1e210707a0a4be3602211ac7cdc0faac149107faac6b1f3b251260621074f190322a0764519250a4320e420c92691126b66511d5d7c52489083808d3291097c4f70821051197da8942912057c29930724c420bd6852691296b0321f63b973743))
(br 111
(k 7 13 0x9610984742b3584e2387f2328a13e57cd22c2af4a043a600c88e896c608475342709f4c3e35c88d627198e484645c038f98ac01039487a0c8f85291076b019b51861d5a30f29c8a4308ec1c051d8cc88f6e1488193b3711c4d0c9d8d4964ebeae4984e89393daa807118e86a012d3845201635481f698282e453b19214f)
(br 121
(k 7 12 0x76230b98c2fad82d987a55610b40af6068aac2273d87802afad8f6520206b1f17190d65b1f55957660bec72a52935e1a19b81d9ba1872335595a33af03d4726a5a03e1f607d2cecb4128723e762e323082e0bc087d81ea230645ced12c613d8cb34303c349102eca391f190521)
(br 146
(k 7 11 0xc60ec22701d1413aba4410c3abe0eb61ea122ae26432beb629071708a2d02ab926521a0b4c62fa1b285a22b18078917c9d0c912f86ab9220d290109a191701f572d9c8a4343c07c645c2b01f5f074b83a0523a049d5c3908b875a97294337)
(k 7 13 0x2ae550dcac7b01cdca43908c4e6608c4e661a1c81e3b33170143d484a903954a93db989602370fdd2e398dcbd523021b9787f2374711c967b3b0049e43abe10bcd3006ad844e10eacdc05eacec8e422ac5a9e0bd149e17197b79)))))))
(br 102
(br 96
(br 82
(k 8 12 0x18d43f60fd97e9bfc1900f4c9935086331ee01b3c99209ab7f83501c0a7faf89fe1280406219a8fcaf982e4c90433920257556414c8283e4c904950c3d0bd40c4135233fb041631505bc29904c254341351c6c6020fec7c0e0110cd4258b896266bb5441354325199d09c06010350c8fb7b80110c6494010c818f88fc86a190647c3501043410c9282d319a8082619031f13fb331ad121a86419151f2a44b19030866a40e9902178901b5)
(br 74
(k 7 9 0x1aa7d8542e0953ed0cab258866a0d50c9620828691205070f5064190d8380a028c8a8323f30102643469290246bb809ab28090c8a85a19219a82a2713014b74744932012307096321281e6402410d33)
(k 8 12 0x19e027026acf1f03d419069986a155b07f025f75f30771915104326aca5607fbc21fb7917b8774fb0056c2565cf2a4a93b012c60335152122706a58322703361192c1504f4c1401430863f606486ea05cf02e0200a18ff87e549fe90e057cc014e952120d85441258be4f6020a0541425430392c992f90264f0513d2dec64258be48d7b1903b9e81013565083922080441354315201b3208289f28b4b0f55f)))
(br 84
(br 121
(k 7 13 0xbd634c6130352d0d0826a1d136702409818dc1abd9694863ab0d4b43c4d1931a6a8216cc918170696852260245d8d2c370b7841aa7a86aea89410de641d91c942d09c49126e5286408411d928d575024ec7d0c1f05a171f05c1a4a761282e3e63754b1900c5a4b0dc5a4b292ac961e13a9ea8682992641d4b3d95a33af1905)
(br 116
(k 5 6 0x4f0b8362943191a6320c87e252866e028643f1290d)
(br 111
(k 7 9 0x790b8464b1306cf29e09fa60a05f6f2d31327a58c8320ccf6292d0ca78f64097c414331cb388246266a33c641e4109e761d0c21775194b0ccf616874c42d0e92c3c1b2b466393f341234d)
(k 7 11 0x548944d034d4128d59c35051340f35231d770864a0490c96774d3844f570846ee82155dc64d44c2089841133504c944f0eb382e86cb5342d208693c251b8e918411305f63e2089a684e83e232fe22341250a28d048e47e4099d37432a40d218f8722797d834948967aa42fb25134b79))))
(br 108
(k 6 9 0x6a260383aee07a8fec011a934fc40c21878b2c9a03c49ea7e2653513a1094a10fabb84d330307d5e4650fa8cb420d49a06793f1132904a2192f844c5f902e1e20645c0388ccc74814dd31f90391)
(br 204
(br 157
(k 6 9 0x1c2fab8351f1bad837090e41f15b411f9790a46741132841b84abd7c02a06d6443748865b55f5094b782de1143120233825044da45acb60499e84a4379915)
(k 7 12 0x3e21a05c7c47412098241a4c87c49920a38e81d090b43404b18b41f1238e8b80998054ec04245a03e23b07171d006554d18c54550a9ac691a37968680635048333088eaa6a8227920e83a158d1523a15170d43a15090826a1051c544c0787d9ac26078a81e016f054ee821a0a13f594a11fd9983a572d89a150ed087a802a0869a251468983f2a11d3967))
(br 228
(br 48
(k 7 14 0x17c0ac88a47d4d78e0bec3febebe61145a415693c29132fb1bcae099bca634290d1346f296b3f103ea70b58fee843f10fa94a44cc408c8941303a35e40a41d0c8d010be9125196f064ad4335992051199e3455941f90323e0c92898023a0e8651a0323f3a69e12c645c0c672349641c90045c4b191539)
(br 24
(k 7 11 0xb736054deca0547d4d69e3420061e201e781a13e1a10bee9b150330226b67e205f67e6004fc7ed7cd42032411f4d3b86d6c3d82841352304a26159b23675957c1bdacfc49f532aac268189d084d030cc947d4a41fdc6413356782e23031f90355d10ead1c1dd04d45d208191f28321ac682a8610c9a35411024e2519139d14206252939)
(k 7 13 0xd3c1a13014965793c8c544f504f3c5c5792c54271343afd3f104c67118a9425f04ca50eb413309924b1708c962a0a84d0f1c0fcbc86a251306a29a1358ab283703bc8d627151dc4e2e0523ea6b031ac4e2a9e1dd042a1a0becef421f509c7f6295b1333)))
(br 240
(br 48
(k 7 11 0x634688d0ff01c6fa61c8fbc8170d41417c919ae80af62785d2c0c34d0cdc14b4d7c3391070943e1ade21814051f1b86484aeabc394b630068927ae481634542a4321219b251cc9455d0ca55c902bd89de15480312854cca41f194b13)
(k 7 11 0x120d0ccca9e0aa182a031fdd7c8961992c8612329324b331d032ca2a2e92c0cbd42fab84300a6a2a7e20aafad82e258146b84998ad08f825998180c8a575320a0f98d2c564402914a90c84a745200c6e121ba3914cd74350a72419057b0cb3a290540627334b13))
(k 0 0 0x0)))))))
(br 182
(br 96
(k 7 12 0x9b0269fa56bd80713c33fb09b5d02b56412e92c0efc40117c8030f93d504cb0180e18218370c06bd7f4811135e030115e030700f5e030109dc200ad8fcd9fdc9835311783783a183426ba49d781a8395c4c0ca4449172c44f1914263e0347ec8902e593845cb06a561e5e1047ee4e13cfde240ed58350aa7e83a35c35d184a2961789e2a344a2cd053587130339)
(br 108
(k 7 10 0xfc44d1b87d07132910c4b27818743517556864b139302e9ba1dc89a3501d0c4d970c66b2bd8372d1346e358d12c355d1303e9e2782634b91744d0e248d04d3c2e8984fd65b9433b03eab8d2182b65132fe3)
(br 84
(k 6 12 0x1041f2d104d3290d03a148bc5922a0828739552b8a4d44c0c096722a26187ba87209c6c34b390d0f0bd9621d3c7cab0f272b987324ae4f50bcf272821fe9aca50cdc79a9)
(br 204
(k 7 9 0xf98050e8dad806fa2bc980f1f72c09a681ab9c8376b07a3e67d5f108d4389818866e72009bc8d2686e87865488602ba0dd0c2796cb6a0038d071d26822ae8d8681bd7f43b239fe8ded7866e8610f2c1e0cd343a05031329)
(k 7 12 0x2f88b957390f63cd7974046e0310eac2b818981e3c80843068dd781a1ba184f2c4d1a60e26ab8981c7b948370264d03396b03a4d1a89a3513035707ccfa192260637395f10866e1bd0c8d1fb0108286360dd0ca913cb651c20e06a4d0713030068a6f011565d433729b5c3)))))
(br 112
(br 108
(k 6 10 0xb9a14dbb88b9be100e092f726f8401e8465dc4ce109656f20303e2f207ec96262781c481a38d7f48b0491c464b3fb13cb7d93)
(br 84
(k 7 13 0x4d384821a0541593024170286af8f8c84b1d04c640143272262a1690404a08991a1d2ac4c8c098ea5a682d0c95e46094652cd7055f0644125829c868780488cd42a26278942a3213c649a1a83211c6482f20fc932cf2961a8548c4d7c04c48d40488cd44b118a898824b1048d34078989e8a090282696327206a9)
(br 48
(k 7 10 0x4f0311a07c200b78c9258189ab807a9171a70a24243fda6020565c63093841c6d943c808238249627960f889626f2107244d1344d2e240ce4378de02074320ac9035711203b7808158910f846d94176e42b12098264d890339dd)
(k 7 12 0x4d940303c07c2019384d5c0289605af0f01f431698ee40a36b6054570d050255e3848a1a2291c4c672416e48328a0485a19c91150c15035bc14bd4138290f4c13a1d580832af012c619c9034146f3284e3e60f8146a1957ada18d83a190d4320a8ae32260a5089a70898f989a1357c903dd))))
(br 202
(br 96
(br 82
(k 7 10 0x1c7ed962f026098641a7f61f91fb548f83a2d3181d0c8398c039787ed5740f8fc83a4101d2cfec2f0fdae58089e1918c4f228cc8a24630e81247258c93804a78c8f88ab2086135870513c3a190709c072f4b1303)
(br 62
(k 7 10 0x18065f2026077e3860051c5f162bc470281938062618c2f8b0105e035eb6bfa04e2cee0fd838271780c1c635a8b75e1381808560484f84af5b1f933fb15eb601c0c4ca42505e815d04c7ec1c3f1282a0a868f8275d0fd838d81a238381a0e8398d7404350022e22a78c9022d0e89e320e0fa6a2707130391)
(k 7 9 0x3fb00ca46327a8411b1780c1c54806af195fd03552578c9fd8fc984a06a7a8067a0a8130935104347c0dae87ed960e8640c1e440d80e0600da8071a81a7dc8857808350cc881a7d84e035f99357)))
(br 84
(k 7 11 0x1ec6175342a261bc82360f0d00f0f8ab182a0b928c8062d0ea6889790a9bc341c878c4ae269607de425b916d122a18c544ade0e84b7204899881f93907423e1a4455ac23a50261f617826321d8bd5849ba181a3785464b90ee324b133103415130f099148a852de8605c5417771901e2a4e9781f96266e1a8454f190545735130305)
(br 108
(k 8 12 0x406ee01c7c41192e044f2df64c1020e26faca0187d07132901cfa00a1ae61f1bdc83e0387d7412c9efa3e04f35a52ae05f41f2c4c1d0c84c070fa681c8807c2465c09343a0efaca0383e0f85ee9eaba1fb102fb96261e81a9ea068fdc819268f9960e072201f8410396fa0e261f41c0ca53fc268387c020f99f452f23b80fc270abc3f6fa3a1b84702ae81a3f72372134322e3b8f4529e06218ca329f5dc1c135ff43f6ca771f139b)
(br 48
(br 240
(k 7 11 0x309a060187406455c7d09a0672be213c043c809c86320b846370ae8086e365484f2c24133e82f5010db2de40b80b783b280d6f04c1d09839a613433709a96268249e0e061b81a0ff6f698de03910129)
(k 7 11 0x65520e8d83a190302a6ecb0546c1904c240c143582594ae359c8de523795ce102455946f291b4300e4501c3d4071706315913784b28de390740722ae37a44a4041f0397c4ae0ab280c9cb589abe20c9229aae061c2876621a08ae03b28c9baa406b781d0653c1c2609a68181d071e42a57975bd0cdca40381779396501d79019cab86f0e83a94790d2901c3))
(k 7 10 0x15e0309e092681c880626008018380685bc10cdc79011fb0866f5e0c81d071701d3c9a0faf20e2606bf38606504de578e84c0903a19471303034cb1304c1917048182812074323f6af018b834040dd1c8b96af43dd)))))
(br 92
(br 96
(k 7 13 0x22dfd59a2f9007d31fb784c4fa20f8875a507a93be8813f205dc009f90cbec273fd0f235031040e4e017d5f35f0090caf9838866a1f47ccb1a9f8084706c1419810707ebe60f535039100cfa02cd8020c81a6cfb2213fc9c1f100641274ff7d005270f8e8d7af835038194c9809098f8051a8657d964e4088107c907447228c8d4141d026c26a466985c75614b0339)
(br 84
(k 6 9 0x69a3501a1375036248720a3e880d1a8781a351b0647b0743226613503051346a0246c9d79374303e260ff08817309a25e4256f0267e1702f2e090eac272a5d1034b)
(br 48
(br 232
(k 7 11 0x3a43372e48b6f0bede3e1bc8a1f10ff0fbc808be63f152916ca36648f68705294ea960604abc090e818a51b05c0c1d8b9840724378086c09a385c350903052e4de2b4cabe6e026dc379f9e57d0ea50143dd0861d370740706dc81ade364487c43a23916e4698365f6039faf995bc042785c1701c90740222984d4141d0ed3441309a918750b8ea2672a54b03c3)
(k 6 10 0x4fd6f0d40c142fb784d0c04d74054147082860182a29ec6f0986a064623e6e18021b018651b018ca1701c906c35030507c4de04de43e6e0bed7c5f651b435fb))
(br 204
(k 7 12 0x3a1904afabc1902e763a060b43a195f09c326e5c95e3a363085c0c653095e03170351a46b095e0317d101c92e4de244240f50485c263a190301a63074fc3e0209c643a138ff4346a1e0c8d41a360e82632099a81af8260081a36de0c91a0935032905012af7910e8b726f1bd26390deb91b3caf8f26f293703f6cb579d8f25204a4e3f23dc7dbc0f1795f0143)
(k 7 13 0x498265201fe02f221814b90ff488d8860ff4884c9c57825e426b91f5f0039205258187206a824632bd88e4b9b11cf602a5dcb8c1ad9864774108286218c9b846050308c0d050f00c233df28f7720282e43479d24ebc06bf57c06836864b73379260223804350525819481b01c980f8a05e404c90288c961e1dd043ab91b05c0d7c10de4041303295f9c3)))))
(br 82
(br 252
(k 7 10 0x50b2843ab25948120317c6ecb018322901c90a50f740985594091aa085489b2a585286560c90c962f06a460a83f6897d4b1f0246a0649c351f15f0b42d0e9192c0743cb0102e15230262a174b0311)
(br 96
(k 7 10 0x114030901741276640724048547c1f11a9784504e58082389825040993f51eac27a282e8e0b854261c0c14025322a3e0a8826a060e82d610306a8227876af0c04e589e070e558246b1602461781215b2c4c7c06e58086a098b0a90cb0a78750f8a898151317034b)
(k 7 12 0x3924b6512d7c40288cdc232a52c43864144609a5b580a4b290300e1812064dc090b81807245f1b80422898272c04ca51c12060bba13ead0e992082a1d1944d52034b0546aa9009132f0e819c315370cb151a898dd129103052b)))
(br 96
(k 7 13 0x2696c32ac83ca0290c00918260e436508c874b0e0485e016121d682610d1c8a0d9184e134bc31fb01204f1914263e561144309a39a81321a3d5807099788a8e008f884c584304856b4028382fead9787c4064ebc0101b61075f024475a1184e974a22819070148e024e1f19303)
(k 7 10 0x358264304b28a43d00dac064b9433709e1949862280447370b8242716cb6a21c828e1782ae3228ca263e962d915c23ca04155c84cbce147374301e2a6122972078a9b8060f13052b)))))))))
(br 174
(br 90
(br 202
(br 167
(k 6 10 0x220647fe42ee1bc2c32156b03616190ff156de7b3083822378543fc370ab58de0e860c832156b1ae3a13cf04da320e2e1aa7c211d0891221150d)
(br 155
(k 6 10 0xa9340c80bb84d3b0702a423b809c60e0d8ea59211900e1ee75182b3660fb719da780e37b5ac40380e1eede3787d8d61bb3719da1807b87d80e0081df433c7aeb100219e33b09)
(k 7 13 0x365c61203b074f268421af20481876011500e9e17b5c242f0d11672d044211b8a86b37128612f1d83b78d69f16c44110c8ec2425048e6256b1ac960ede8a861b83ea4264861c930c5d9cc52d87b8010384f197802450342d0913c1ac21627e83dd822e1f61ed045aab0b864071b8541f62da02c0e121adcc6e30915c60e860087b1edbccb7c3c107173b1d)))
(br 130
(k 8 13 0x1087501d70593f01109da7b181a35115a26d012c604a2ac8080d0480ab82a45210019d97d9ad3c26c48d45e120946c5e1ace5a04834174b0ecda06c08589a0d368bc068585e059c740bec126ef26b1cc6e0b1e4de1520b38f28a1d1b384f2058dc3a79673105484008583712359288a1811190330a058d4325f612855ad3c151bc22152fb35a18ae21002ee1108454b415590d05)
(br 226
(k 7 11 0xc23a050d054c29e278147e1bc1454c33606fa6074dcf67e614f0027f1aae0b49a045842d3c004b41105610d0023506b0856359c0140d3c26bd8e801b18153f4c670e81584633382d4f05152101d59370be2b26d4500145572ac41105bccb7ab451042a1dd59bb3e194218c3dc456d931b66c1b8dab8e2cede229e49f1d3780a63152143)
(br 186
(k 7 11 0x13402a7834fe4051500fb1db3c682e3a0685c170c029e8061601ab884bd4109682e3a0b834174c0e8581413c0c2a0a4203b1a4f268370d9cbfc0ed641705f05b4740d2b8844f0c8df6150d6d0585)
(k 8 14 0x6c024682c8d21a2887c7c20c2090b01a025a0538d0d9c0357890245733c6855b3e1b8d0cdc1b5b1b40493c3a0e0b824010da7858021a1f8ab790106f02151c56c6d0d9c4359007120d887866e03a0ef21b6f579305ce34f38da2571bd56db1a1b45c9e0d05850020506ef21543670198d035702f58d278180a2a423780d8d06ef215378de2286ce04407120c86b79433706479436f5793017c3719bd5c0ab18de1505218575)))))
(br 146
(br 92
(br 123
(k 6 9 0x46813b4c145c270fc68c82707c683d40f171d03a0239805e4048bed7c6c5f075bd40d97b82a7c5f0bd6edc3024e0f5c21b2ddd836199306dc2195f1f43)
(k 7 12 0x43e110c0a1a1582e4309cb7277610f8427191857d4279309cf65b0f55f070c69e09f8432866a0741c0e815cc348d350f017071d061e1074f24c13c9e4d7c6409d2c32618d279a8180b1183d033e2188c812737c98816121816811183f16ec612182a878280a8110da61ea1150d1b260e4e07eda61ea936f18c64c09680f0d05c55f01))
(br 112
(k 8 12 0x1f32d8060f2b005771b02c5a05cb074150682878327098a323607a80b8a1e5602c75454302c74756316832990503e7917c68762f1d0541a0a1eb6be03624be0382c01436b41eeb22cafad83210c1bc231cc81a07191b2b93102233f056240faf09e43f275f0b42e3c82d791ef089d131a0384ebe01f8512569e066780a0b02cffc050242d86dc0293b86042b57cc7e3122723319f)
(k 7 11 0x38d3a2f10e7c0a620862d178ec0b8a63b20863f260d83e6c6295b5843370ac810fbee298b697606eecbbe100d2d02876ec3dac0f98acd686059348171a1816435f3bb3167074324307432435b59)))
(br 130
(br 102
(k 7 13 0x240ec0c2b15634f00204a2942ce0644856ce2a5a4483e127918c550cc932704030f73386e0b00f2428864243f7990f7006561688f18030b1bb380f500d842f960402d7c44812b0c685b4c907e12160485d2c86763a05c745d8088819170bfa69e062faec1f5b03719812b1505)
(br 96
(k 6 10 0x347c06af993881630770693fc043fca0a0c8d4810f88ee0d0501575f012160f869b233590162d014c6b2021f4ff0098107c9e1706826dc0923015793)
(k 7 13 0xce7280abebb5902c86560049587ccf40c4315bc83e22d0e81a0aee0e83c817710c3e2f2fb36622cad477310540505819580337aca6eedac188f996c1b03e29a06268343cac1b1882fb13a78240e4c1596c740f055f0340927819bccb0d8eddaa8de3c9bcac21bcc981a1386c742188616360bec2c05beec050053727017c2363a2790c432fb004243f7276f037431f1795f57)))
(br 178
(br 102
(br 66
(k 8 14 0x1f18b568c3ca0e992052581854bd56abf60242ac6258e9960a319140a86049b41d0b258271a854ed960a319140a865ea0290c7c3682c963a22a19960ba6e208a86008283a05c9c110c156302baee86f34510eb41d07d7d5b4378558c6f018541795640e90e2cbea0e81a0a0da1f287e1521d68c605018c6960b7118c3b320e82c1f9b8a181a0a823085c2fb0167e63fe8602c74070519e3ac7a60fc0e3a0500fa6c76e150111)
(br 58
(k 7 10 0x251f83c5ead32a46e0f0c4bd427d307ee4e010d49a5eaab419f05a961d0565963058fdd3c508ac7c43a9a0612cb43a128dd0de405096c6051f901a0a025c4c9dd2cb1ad82cd9b8d8c0f052b15)
(k 8 13 0x5b83a0d0f0d4d617a9564e551f99f0862197ab88fa8de550a86a5537856ac1fe8fc8f9584d033784d137741d59033797a8350337d58de3f420ff48615558bd4048625a07a63f23874c5ea3ea1c27a0610f2dbc3fd1f80ac22c8c4bd4630d416ac2ca78347dde8407fb4c7459790aad82a430fc86152f51346a430ad587e430a8f82d790a85ea028fa81952156fd32b0151f5b1341a430fda76e4cb8604b6028a959a6e15b9c26980c085417ba04041f155b9b113fb)))
(br 66
(k 7 12 0x563955a3e22181c9c6983b78882b6f26c630283687cab60382c434509cdec6017cb66068780598f956c041445641d01e02161853c0303fc3c171b088e11b09cb603a63a0e1b4745b05351e4220e8146c170f0d13af20749c3e0ebc8085b79025bc6c011388a1ab801c161fa63a2d9bc140ebd80ededa16d8dd4218740f0db1b881b632be355)
(k 6 11 0x78080c01c0a78ab8150355304050ef2ac8665900c0f019f8ab89a151342a7e2aa560fc861fe03bc7366671aa9883e26f138071396e6ccc6302ac8885601cacccaa595f1)))
(br 186
(br 66
(k 6 12 0xa1e2db4c8402a783e2f20b8eab8e51d0349e0a0e80c3cae29e170300cfc4155c034320bcaaa5fe0740a279f8b2050f89d58405152113c0d6fb07c40ac2ae468320a86829d48d6d55ad)
(br 58
(k 7 12 0xc36035563a1eaa3e8191ac6856594f035715ace55154b40a01e31672c9e954757c41e404062b5716c46150649a060298aacf86a451fb81405868bd43f19d5b4c0d0b9c6e52cd587e5ea13e9cf8e81d07da6322e07d67cae1a95aac3f1a025c49f311343256594f030b41d1707400968f88683a3396a782eab0fc6bc83b2d3247c42b12cb33e3a0563e320d051521)
(k 7 11 0x15112f8b3964112788624f19f03ece038e827170682af89989e0740a9e7e478abed84050fa8a83b719b46d1db3968c10fb1d81a176d1d16e3bc101c5c9e68857821a3e209c5cc10d05330fc05c2a56a16d1d2b40dc1058521)))
(br 194
(br 66
(k 7 12 0x540592c231a4f218de15052ff13c08a79f91a056101a0a2a0a9bc450257cc450eb48400464fe4c20081387e4c1c645c071a6060a0b042e11b82e4e06c69e0d08af21104801936f43570de8613c0c2ac616c422a6f0555)
(k 7 11 0x2b831c498aa81a2693c320d2187b81a4d1a97a90802550c50c8d0683e86420f886e8605e343e21ba19084bc84d00a42322e17c4d6ce0cab89aaa184961909024325ea1f218d032ae2b958aa6213864636f304ec6698c9d8231f109214f0319c1b012c61eaa2b0d6bf218c3c49ead31f903425430bdcdd09631a6760b3e07c141f635b0410c84b18193b052b2115))
(k 0 0 0x0)))))))
(br 178
(br 192
(br 167
(br 96
(k 8 14 0x3dd6862818544f337884bfcf688a9f2058aff0fb5de501f1b0d06c066a0184f032f0bb31bc2a0c22a309ab18de4530a981c3853cf0360e769fa28a60d96bb85f488e4347c3f0b02e150d0eef6455305cb86f10e787d2c05d14488f9a25dd4c8962858187a2fb139dc090d8136e0485d2c8116aac19e0b352c543ec096f10774f15b3630109c3d1381d493630914150e939c8274b09c5e123789c7430b18a84e6f0d5f0f)
(br 111
(k 7 10 0x138dcdec518a563796601575fd3002a63dacc57014f314a96f4bab0f66f2b2b8f8d60e86a274f5702ecc0b15cd413ab9bc5d45395854e1c2981c61b52fab80c88350f0b4c602a921)
(k 7 11 0x422748843a60083c00e990cf84b0706acc578721cdc1d0687872c8ad413e981a4bab0fafab80dc8618707ecc6e1b8352d1b8be3766421858c1a1e2a8c642022a1baa406d02af22020343d52560daa4630ff4c3fab15c7c0455a58343d7c06b881a1ea9003ab9cb6ba6be9101216f)))
(br 161
(br 96
(k 7 10 0x1c0322390c2b36322952630581e0b457107f73e2f333d00ede1f80b31cff28089c5e1217816c24502c1fc888abe02f6129081e4e6a0ff4fec0105914012701dbd7c7205914cd05d982a3f31a80c882a18edc2a02a92103)
(br 74
(k 6 10 0x398950c1604eafc20e06c4f723d3706d72d9830979abb8838be216060a80c3683b8908ca29984763718cfc4e30ad4be06ae409cb6e152101)
(k 8 15 0x1c6c0b1bc1c3c431e9b8139f8cd5cde061be853e03aa424330a8180e6a420f4dc070ed72af8ac1c17721bcacf427350f00fdb7b2da81f3ed7285e12355f010562b9f952c2be62b85f572acf97c5ecde06038dd52039b4a9812a67cf4a900866152f503007c2012c4c64516879a9087f88a2727d6a2b1c227552bafbd81b078057d6c0081e07808480e57035f6f0067e23900d7c2b93ed7c7f63f19f21d3)))
(k 7 11 0x540201b381bb901a288a22d58370840437008ab19e86315350370fb6364807dc796b39142400416ae247b4451408c7821016f12d04fc21a946ccb30100e1f0fb59807541ab684e3500e0a28b3b702251b3e5c963034f)))
(br 96
(br 82
(br 111
(k 7 12 0x2340aa646a68f2cb00a7816011d1041f98e808a64d21cd4469f980a2c880b31a782780b382c965a005f42ab322c68c2298d51416246319cc69e05c2ace4b8d0820e0105d2c74332a5669f23183c0f20b087ef669fa54aac824b711842e29b38ce1c149c050eaa42f52f997c8d0e8b6d404269fe85c2a82420c67f6b5332c46a0a05c04820f0b1f1)
(br 102
(k 7 11 0x1c2708e99e13d47e686218a9a8150405194454335194709aa184863386342f52d35028a8f80a5484874219a86a4fd05412706a9fe5f307e63fd8f707fb1f67fd0d4bd4bee5fa204d4bee2f54ff3fb0963f30ee78253ba0874d5bfc076dd026ad3083921789b501)
(k 7 10 0x2289502258e8ee891072cbe028784335028990ff43e592663a165e0a86a058906a3e8d7851283c6014349a0693c866a218cc2514331346a82151f11f0c60f050871a2a575620a1210d3abee2590df46a129dc15040707ec05b10f1d27)))
(br 102
(br 66
(k 7 15 0x34f0e816121a96816430063a96e21686b1a1d99548032d1140304b1a7864849f98d6343273dec9669819a66a3a021a8e20ebd9d85f27b38cf843717506a861a858f8a082a3502c0dab0866a0d5d0546a0d4b715489f20fe4ea4f4bf28075a4ea7c86ad32889c093f3715d056ac4f94b3b497e50bddc53af6022cf944f51f989dc40d7b4105)
(k 8 13 0x6a0a3e2b09c41039f11acf104147d3e0d504a96f0b66a3e549040c1d4698c0a2a5670a0401077855267a09d81a4316c74bdc67a1b4c63209323a2fd9c414cc24cf708098167b282a817719e03a60a85ee0bc080ad96cd9fd85ee2189c6a762d10c248d028744b437107784468487664050163c050685f66535b7410740a3190d1a01968ca0b1ea3280a5f76e0b443096301a9f60b1e023182d634b0f46a860b6cc8201051591))
(br 182
(k 5 8 0x47cc1f7d11a289f477845f53883a054f9c501c2f0b5b3fb65)
(br 92
(k 7 14 0x14c9aba20e582c0441049ff405cb270146a0b1f00e120e9a9668720804146c0b2acba0a4b2340a0581c76cc298d4161c3b9a93504354496e871f30103910833a05f33f0b01038487e20e289cd41f1fc4be662bb98a5f6d301004820f270503e218d669e1d0d414274b05af99f8165302c969a7fa02d3c011d21c020ba6060d47c4e0fccfd8a04938082993a587fa1f10b037d5f)
(br 202
(k 7 10 0x3e073fb01601839fdcf886050741d030710409812d85c88163785ab60e0d1620be30f88810705ad85f2716f090740a5b270128a0040c82c600c04163e2102060e018082c74018041c010d05828030b0541a3e0d80c1c03012d919b)
(k 7 10 0x2eac4060b00c0b82388de9fa761387c4de5ee0f89bcb4030d804010181e4117404147c4018390c38a1cec149c0083a0e061a6022787056f5f0bdc1150d04152d9d0163a0082d04d40dae8636241054b45d0105828414682e611d0718ca60a0b0c20e012d0391))))))
(br 102
(br 161
(br 85
(k 7 11 0xc0e1f227146640b5d114228ec0c2c0f9057b00abe18c9c0b7b71b5006164302e2d47330cc139267005520bba2a406549f8a45bca90789ae15487e21e063f25604d033fb2b0071f9039100703409ca3f10f1f99f31)
(br 74
(k 6 10 0x46e058040c055a80bba01815c57c258149400cf99fc20e33c7b3e6e708c482051c52c350103b70f46a2382c960660bb4157c44b4c80a820115)
(br 217
(k 7 13 0x5d0a7f2ca9009c8163703aa424cb0a81e4e0a04f624b0f3509e2c57707888a1886bba5d3b01cbdc312d9f0fc4beae26958c2720606a0f1a12b8fd96c17b9e80c0f35e11520b025969602a0975c5ba319f2a454848d784091a8f2091a9fd8f27e21e575f202d3f963902c6e17c4cc860ea90900e4d1c99b142a061ca0403b88ac45dd18cf9a87a350d4559627052f5)
(k 7 11 0x668481459e699ad57ec9f3100c6a3d8480609c500ce4ac04b3b24663b17c720bba09d2c1df2876daf6e227f2c154f9c81d9990c1c4e150902cce1ca5818660b2184e966a0490c15811dcd44ecb056fd))))
(br 167
(k 7 11 0x684b35008864b2706cf84e09e631e5f1079a9221f0bdc5a39ab16abfa60206153ba289edc43434d75564b289edc40d509936bba02de1564b0f2095602c6166568201431c4020fa086a2b0f0d15)
(br 171
(k 7 11 0x6ab1d476e33502b5a12ce2280d048d6259cb43af1806cfe791238cf9aa2a1862711373c0113802274b0310c0a97cb74e26638a580f92f9458ebbb92120e4562a36876096ee4bb9c62f856443325d5cf9ab180aa182c2f9c909016120f9e5929a06169b42e8398ccc610b02d221fc907d3e1543351f1)
(k 7 11 0xa816060a802065a0ce125a09107e154958c6e2de12d8c5419864958c4e2ea96c62599c022387c4ce625a069e2791d924b0960ff19ead54011ba18480237404240d009eb78aa4711cd405a38175dc92ad9d34550599d929e3a9c20f54958ce6233974eae2960600a649900e48e27b7185671634b1665604ee9c40dab67158d))))
(br 108
(br 182
(k 5 7 0x76beb8826bb9697c83a9f2228dc0ebef1af89c658814e38d38cb6e4e320714c57d1d65)
(br 112
(k 7 11 0x79fc4ee1f31dc1efa3b81778e6f86e5941fde988a2d02902d31d7b13c82204745d8d224b43184a087fb4c8112e345341abe30a6060197a88653059360f562088601a997a8a756fe23e83f6cb01db88e2f7f100da6ab813fb1f19f)
(br 202
(k 7 11 0x6b1383f8f1cfa089e2187f107cf85a08f88071f1719943581c0e44068f871c88183a7f8031f171cd96816770346b0485dc807350242c03c8a9818280a2d1b9220e0b43fe0303c88580b03b280e17ab4e067c3d0093e0307918f006373d0089b654f83db80e1e03ff8c3d0342c0307915f11d)
(k 7 11 0x862287c435e3074825ea173e0280a708bdcf4743987c6e860521c2ee429a58cb35298282d815288b0e16072210cdcc2451745a41e300c7c41d02e280a1d06e860505dc83a050f8b140cbd41f716e47c7d0a67a134a67afa061fc5029fa87b9919b))))
(br 84
(br 112
(k 7 14 0x1040a00e5b7205d30140f898c240a823e0b7408ef0a1c53268550414cfc47f71a630297a8870b2582a0b573e38f8420f1c48b7411f139074050ed980b0e14de4fa82be060b4031eee635344d0e40302afe98e878d31da9)
(br 182
(k 6 9 0xa91d05aabed2f910c0a9f21c6a61d0300ca25b1e4530e81af9b59c88d0ef083e82208d8049a968743d52ca55b7455f1a7e80e718f9fd85f35a9b83a1e05cc2be6e303395f1)
(br 202
(k 7 10 0xc69e0b054820a1bc39152f57082a35a75e5050c21a4784790e5acbe25ea3a0df220a16876641f0ef08072bc88e30f8cd8fa08d801e1d3c0741633842283a09681cf0922820e3a0d722398701d04140c259681c97a873a60e3a1a8746f0d050f)
(k 8 11 0xa92082b28b901b5c880548b786a05651f007220280f141797a973a61b8fb28058140e457c4030781e1f234f52c4fd438286e8b436f9b06ea91f01572d65f10144b6b0303a6a218bc3e12b908e4f0e8592c5f30f8b58197c9c886790f8b94f208b9d31d104146c1a9682c37c68b52c0a02ae4743c1ac68729159b253c2f548b4c741ac68a682599050e9e078e858a61d244d4147b2941ec2e34b0357))))
(br 48
(br 216
(br 112
(k 5 8 0x1d0280403b780a1d7b035f5703f327a80b789ea3e20740a36f6ca39)
(k 8 11 0x358017d3786e4f59b6517c41d02801097d06c7e64f59b653306f1f33eaf886fcb02b8a6f0f91bd3d40f808dc1fcb7d6567006d61b83a06be2721682cf26f0283e26f411a6be03c88e845916280a8d2707c5e4910157dbc2703e4413193db8e808531bd0e349e0da08275f016dc74dc3e9857cc3e212c450b4f46829b6c38615313c0828c225db8ec88599fa787ed31d13c3a16468752c0e9fb4c1d27055f0357))
(k 8 16 0x3ac91043e21d0b0250c6f03a4701030503e2754102c023a0d804060a660dc1d03359c8fa395f10de0a8d06d963acace03a05074041d035f5705f016f077859444819caa82e80dc8b320858820a060861d37b901c0a30a58018106a30a982c39ca7da5910964f0ed99041382c380ff699380af81806d60e40d7c49d0dee595b43900a1d00b0e0722ae07c5e4011506c023aca0143b22be26607402139ec0d7cfa3842572ca09d12061f139555fb))
(br 204
(k 7 11 0x31f1086f2004240f3e828e8470e85b245305030740b72ae02572038d0c51c81e98e82a0305550036b2e42f98e81ab9c8b67d5f16707c40d0e8452381836031d0b00d73925c9721d012e46d0c0e8c64e1f010743fd0d0f11eede06dc8d86a004fc2ed31d0305573245a1d5050cc906f090ff5580992071a0181e5981e98e81aab938de5b1b0543c3789f4c27ab0105555f)
(br 216
(br 66
(br 112
(k 7 11 0x3632ac351b4307182cfd8c04631b0275763034f06f0ff1bc4be3ab010ea961e0584e6f4b038d04bcb2e8083c793b83d9657030165d010789607a63a09c043d9bd5cca1682c075d5b1b12c120b0f0960fb5b25c1f64b6fcb057277b27caedec50305)
(k 7 13 0x17c403c6f1afaca06efaca720e80797476e5b48d07d041b1d0b1bc3e273c87e3a3c93c821d3704f721d0d5046d0c318d9043787c681e3a9604b91b9378747712c749c771f010de1a1d0f0c6820352ef64b2edc9bc6c1418c5ab33f4f05a04d99f967a63a11e346322a787ed31d0b2343a960094c7b350fceed31b09e4b630fcc36d35327050357))
(k 7 9 0x1af8b3806720fd86c1c8fd8780b9616e7c2c2242c630ea58167c7206aa07872f20781e72911d0dc2582e5836375d03c3e1b0bb90143a2a9f53c405259f880b4f0e83e29a724087ccfa25a1c07815f9910357))
(k 6 13 0x5c80c0a03e2073e32972b6be1fe0080c3700a3a1e1aae40a3664814960623482f22709cdc5c8e8143cb91b05a4be30f88187faf8b91b2e4040752a1cbe0722ae33)))))))))
(br 182
(br 167
(br 96
(br 82
(k 8 13 0x13d1a151a89e1746a9c48cf658bc45429599050e6a260a82e022cd0e411335c5030028a1a8544c151041e6a0becb21a0493c2c07147c0bad8020f06a1eb6c2105d45b334521c16410243c4cbc035482a8221944331707e4fcc0484132982a3f310e25a602096d759588687aa40f0e824060690c12838a5492c15b114c121321a0ba81f2a604841f981ea90ff35b7f802a9b507c7e70cb12d826a9c39b3327)
(k 8 12 0x1520104e0e01331842a5b158015b332100242136526c1785d984f52f0a89d0427a91884b13fc0e24b605b78080e0109cb702218547c272dcd8cb2709efc55eee941f159f4011f32a401158fc9089ea18c086a3e0242c0601ac808362702c055e4f140ab78c4350386a163627a93689205bc26165e068241f96cde1fc484858ad5b10dbcf6c5590102e00a791235090b2985d35130329))
(br 151
(k 7 12 0x27ab58fc3e024ee1ce9b587cbc5927052121788a839570ba4f5744949a8895502a72d61c84f2597a906ed5c9c0c21d584eba4b09c6b661a9484e824221824148193d4d44e6239b4c032c824bc591674c541c909649c3c5f11082f30546a06730e1f4e50415e95737621096a20a939f4e43cb93103a2f084543e41fa1c2cba4b510542f0900cd5ec0e8780c81317d29cb)
(br 116
(k 7 11 0x699524e0d83c565690848b20200dc4a900da812422a424add40100456ca21acd0e15c343c0d2199406eee4b515d283595ccae36a0056d6ab25495e2801698e8170117a803561604b2da6698d80fd355808253f1210d0b27a0105c17371b0666e07214329)
(br 121
(k 6 11 0x174523db161c0db30869ea823d8f8439045312a6062d808591586878416b14a346b3900856590a43ec328e61c0255a09622f55594e1a19b84114a184a008f896350f0d21)
(br 111
(k 7 13 0x1529f960ba3457a553074c24f469a89e35298a6355f114c4b239849e8d35297b0722901234d40b97a91a17ab0f69e17d353891a6cb4f0e84fcb0db4d4cdc31295726b2a813dc5ecb27e205d4ee55eec27dab2c1e14c9f86d63eae45923df0eec0e97ab4ed55ce49c4f048093f17b1486a72420b8621cb5884529e07ccbd5a61f09c5)
(k 7 11 0x462138784f961085631a50ac427215812638a0056cab17a9b8038a285ec2e42522ad7401138e91c7b314ac523d89c843415e284a0bb8bab3438ee5204f962bacac4343c13c1312c50b3102c1f359024430687d8b32e06996fa961880f571897b9deee2465ad4e4bb2ef2c0d595718938081f188480097bab836520bec4ebab1314337b9))))))
(br 163
(br 186
(br 94
(k 6 9 0x16a1e82c3523c42485c53a0d4ac1a89988163d0087c449d05f35a124e9c4d484fec55d88ac373d00826008bc442c6f1fd82b42425202a352b0f0084f25e18accdb131b9)
(k 7 13 0x15707a62058f5ac0300c3d5407858acdd618eae25a97f81ab9f882b2d40d5c553fbad184fa6b02c3e01110447d0357a50635a0f40ed42b9d5f100c29b98ef0c1b80cf4030b2f509837019e83bc30b0097f9622b09fae206299bcce605804ef0c4d298d42a5ea00c1c350b135581d91c1ca606008bc2c4694091c63cc215ad29274525a87647884b883b04b89fd8c21529ad21))
(br 146
(k 7 9 0x9e14c6b86560b037741ba7e81f87560c33d290308ec9c3035143c855d89fa1aa041f86e36531b10722be10e5c415290085a17985c4e721683e4063285b882a0d1a95879121330cbe7760b413121365314b)
(br 194
(k 7 10 0x2c4204c2a52976e04f861305e2739110227242826a14cb70edc53c5be182a2271474109ce22f17185cbb14b9817b50d4ac1711011e36171394b0311e09cbc477b20184e42e20f91302f0371e305e2e3d904ede2e3714b09)
(k 7 12 0x8435b1084df56085c4731de182f0b0188a58162158aac1100c4f93102c0604abef64440a81b8f183b9707c8530b21dbe183bc303e5c48506b4a4350ab7556b102c47298a65756189a83f0b090bca629be87647299fc85e47299f8540d0414e1852e20543cac15bc989122d1d8c2153904888454d008d44e2289cfc2a006245e3561034ba5))))
(br 169
(br 146
(k 7 11 0x2c40b2d59a1c43b4c2ca70c0b21c35649d96b881d96f08a50e562b8a4bab100e0be10260e525a06114160182cb5c40b15cca5b86021741fb14303f8a4bf0a243a160bc2c4c026ca5e162c594bb89352d31)
(br 202
(br 96
(k 7 13 0x17e209e6d7f40b04eba5fd0393012ca0f8d407278a26ce36196eee94010259416dd8ac85ecfec2d08a4107098b5741683d885a13031344a048ec0401268ec0c9b168ecbc2ca41f1780182dc41a87c89c2f867613f78c1f1388e890317e1eba08411fceb816c2059d85d2c07deb84e0317b0ae85e1084c0c0327b1026c5038739)
(br 108
(k 6 9 0x1774a0e83b2d58f183a421f41c4226523e9e49b498181fea521c244f141f5d8c2b11d004421f2d01c3e21137b)
(br 84
(k 7 10 0x58806130269faba378a6060189d894853030e8b6cc7d1a80c030bca76603fd3e49fbc652896522981e1eb84209e8b8c5f24fd0845aa5c33b411e46a5302c41058eeb80713617b02d09e8948cb8a3987)
(k 7 11 0x3902597147d32bd8023de58135b37ae8de30bd81dd80b37018062d43806761fe1b80c5a0bd31e407438ec0c4ca43b0ed2c615d3d90b886b1d0046e2a13378a55717e5ac0c01018439c81a38361c9b804571c81b79da962411d88ef600e8714a10d4063f272421b8fa060d0fa066f0b1cd92171ccb137151626e1083b7a18ba23d88e806211329c3))))
(br 181
(k 7 13 0x52b27b001cb4260b6fbad293a8213f108e5aca084b4260b297b510fdc0b1d03edda1bd288e2fc52dd7089018fc2dc4ec00d68e42900c6e088c63df4013f0ad28030b07d9471158061f1139c587)
(br 125
(k 6 9 0x10ba3a13030a6c4273d81329628e61c2109dd427c5026634a76825282621290730e108021f110a8222114819de281094a8ac471877b2d)
(br 216
(k 7 10 0xe838866e068e34307410022517888582a0ff6985d0705889680e50d025e160a8dc844c05b78540b368bc22f6a9564a90442dec74f42888a11aef69482f5dc501329ad62bd83dbb2ecfabe20fb5816535da6c44308a6fa0e34cbc615303e4a27d3b0b2905e6d60ef144e05c4889cd28520387c034a088a71423c3944ad617b2d03)
(br 90
(k 7 12 0x250a90887431e4b43a6e29819585a298e83a1096819881a3e8feede161b9bc0b9da0a18a63b8600f14228e84f96f12ded0b5ed640fd8380e820fd968072d298184a1f80936412f02f381c50bee240c2c441ca04bc07311e4dc076fa0ef20616544593b2113)
(k 7 13 0x15037a5591520b537b1d1661dae839114f935cbe414ced042f298ed743f90a8a6896f34bc315c6b1582622730e04c4eae0062426271159a5175666b97c8ba4bc375174560ece44416eb97c8178ec3e41fb97d84c775aba0ec5e5a978608c3805c9888b567143595e94be2217b03)))))))
(br 171
(br 154
(br 203
(k 8 13 0x15a024463c8f23cad3e49fa0244c9fbba2381a6f304c4e8f6e298348e662189a439fd1f40d298fd80c9eac238197c401be948137d3135c315c525aaec53ba019bcac293101f204eca28122604e964d298182a4d02c04a609a7f8864d29da94e1852f623a257db440d21a7eb642990cac532194e19a257e88eb755c78e18ff621aea7e813b223c6258964329b270c4b298739e1f47c246a1bc1c02539602ac5ab015d0520084888598a178a583e12530371)
(k 7 15 0x2091384f860940f862987b816220bc7cae3901c160ff07b80d2f0fd4c8f860bc2c44a4cc4729d585e05a38487b29189a83a25ba8165e629bcf6274709d4c0f5c11c5e531114d5eec0d52c12438902c865e05996268e39a99487d0300dac5221824274700d4c530990cbc44e61c044e4dd1884dc92394f0c260a9345e22520333b1))
(br 157
(k 8 12 0x1ddbaaf0c3e89ea2f113be30ec6e3c8e2de6188a28b73b17898463896f18295a8f27d2b37186713b21042273b0044f120997889c998e638835110aeb8530e1ad8c4831cf1a8a4bc31094ace26f0343622708545e265b83417fdba5e740d13d581f2970945f6e5207cadc1a270465cd70c0f925eb78cef14370ec8421c50842517889c85d1371b5c241f0ec2b86174ec4c0f8bc4e72226a1c5bcb70dc54076fc30bc252113016e202edf0ce3d701c9fa35b1112975)
(k 7 11 0x84cb01813c3b506a260d2b004130304cbc444d069081a130c49fadd2129330da6483e125e539d4382e10869dbd8531705f9e29084d4342ec38011aa383e5fae138a09ccc2fc5084075894bd829c33342fc3c518666ab7b171d)))
(br 161
(br 175
(k 7 13 0x2edb8131bac848370110d58ba0304831cd17cb742fc30a62f409885e5301edabc50fc4ca00887141081d94c30073714a5ec078c4f402210561e311e81c0236909fd862010b412438a109dc12078685ab12c43c960e521621e56dd2a402034ac3f0c03008bc44e4cc1b1b85e1b81c6c070329073621e6c4ac1c87bac878373d31b9)
(k 6 9 0xbc1081e28c5037b00f9b13913998151787dc84a1c83831c5144a5cd0c1318aa2a63983cbc24cf00c02311bc2652e6049622d330f2c5142b81f67a27b1aba5))
(k 7 11 0x1bc260045ede3788b28131101801116e802b2de215fd0561e07818841787842022208822260165e22b60a9094998093f111eed09650049a5333424cc2ff134a608403a212ca024a71e4fd184760088e8b34cca5ec0a8bc4c15110422a6600456ac044e5340c29b0b5d0e326248e530ac065fda138a0d80600e1ee56365204a1f17958aed7590d0f06e0b2f31b9))))))
(br 158
(br 186
(br 202
(br 175
(k 7 12 0x1058d607762b1344e090690808d0262ee3d17ec622b0f550c4233e004240f1883b28322702202121da7dcda1a5da7cb62b07213fb0060e0b0ac6211034160717b8b412433e00c140d0b130320a1880c1c03013b91)
(k 8 13 0x1d87c83b21cd00391070580fbb5508e00c13927e69a1509c2b488396e126a422600c0321350a806019093818e580cd4032f0915d3e378547f53fb210446201910d05031771eaa8aa010c41d94070560e06019f06c5503009f88ae0880c7c1b1886b07fb03963d31030700c88de61b80c261215b0cb40aafcad4632211dfedc6114050f93ff1343febec5f208e7dd5a0149a2d0981dfed7ec03968061923c3afd00e4d019589a0d098883241c3e53fb214f))
(br 102
(k 8 13 0x192e211c0c2a6488c64308587e677c9119a8470302c4616e49ac688ab70d402610a826ab922dcd48c2a9a8584a08321d368060d00858451923173952232af9225f6d04c17d941c2403194d4b7240483e33a20c8d404504026a196556f291a79860556f746213c1a1304afd8bfc08854fecbeca02a135fb3f1ade506b324104c27e9818c8322b6a264029e0e8541b8982a329e0dcb1d81607e21f2020b0d097105)
(k 7 10 0xc164614c40105c2c1305650e30a6500c036109e0609829f8222781be809010240a36cabe0c89a060d8820616018080d0f0346c13c9c640c0301053f1572b4062b214c403c34260a41bb1c4622795ad59461806e37601da84d032b3f155)))
(k 7 11 0x1cae126d08c1242820480885b24248400c2c0222da2e06246059b13c08c58bb696a3122cac7102c0c192b9f55c501682158020311050175713d867155030aa1f93e81959860341774048282682e2420b82e16006d415860289a0505a0b888ba801da8ac00da9080e94c0c1202222e388036a2b02b6a04b890809010d401090b11418b39))
(br 186
(br 192
(k 7 11 0x1d8013b3325d62199de69b419a2b2400c0e52a900a3e6823b0c7888a9f2da9e31c11335fb052ae0ff4aebe231e2358010240ca55d3e4b5022133f629af1e15290014bb76ba3c19589ae129e667820197c43081ab8e2196b6d05)
(br 92
(br 167
(k 7 12 0x9ad57ec37808be1e1bc31bec66cd036d15fe500576ebba1a8de36562f9220827e6ad313af83a20a98d433876a11ca4be29865d7740d8f5a6a60ff5a6be0c9f89a958185e69f06c333ead49eec250640c032209d8a009f8272fdd3d15f11)
(k 7 11 0x4703070093a3f930845531db348d1d8adb4752c0182202a60d724030b4707e22239844b14e44fc0ed42f87875c36e8080c2394d7c45f402d1c3a4a7307408a98592c0c1fe184404a400948963b368013b1d004da0880f351c0353bb33410611142c963303b538cea64f28e3bb33c30ea1d0cd140b47032b00616c90e9c68a01825923347032095f75114f))
(k 8 14 0x310108ae2169e08e53031a85a088a30c684503008567d1f410ea58036de1629819483e6be20182dadc413e5140cc407b780c531aa7a8f406b78547cac14451d9b59a38c3b6d450067609471925e6d06a2f103089d9826d450065a8e0e1db8cda1c656be2bb471f122ab29014101c01e318562011d13cdc66d450457fb048b40c2d0700a3a7877019aeec319f00ccd72e1807032f548aac2652368622b9d0a457cabe200d7eda24f846742b6d4ff0533)))
(br 167
(br 202
(k 7 15 0xd11889b3f52bef4401ac40d099b7f511003477f5188163345a1f2de22f11bec4453f46f188ae39114f90262f123ae85315b10c2276f11788192f100b782f12f0c49c4c01238bc4552f0c0c80574991314c131959a1c0c14cfe41f20ff456299ac2089385e27131845407b2cac226580b7a58372b08813ccbc49c643f953030325e2434c94c56c4175621ffca019af964e6581e010d0f9095fb)
(k 7 11 0x122215812230a07e8a01848887e570e0d60615b5054ac3152c0c12151139004260312c1e010980f0c6f14c320656035bc127683f91921c3826034b21c2744455c14dc447870321ce2de1d44f927ea1cac623eb8818027113f50e56de1f5c40f2b154b6d))
(k 6 8 0x21ab8ba8b10dc5b4c3428e43f927c8139f81886016fc3570c4271fc8627161030a856716f6d4b))))))))
(br 188
(br 162
(br 178
(br 116
(k 5 9 0x2417c44562115631a42143070031101fb1ecf5cc6cae4411159365f7018daf8ee1b2153)
(br 186
(k 7 10 0x22b8be256210840e226a14a6206038881bbc80d5c03115f0020377056643642a622803534100cd65f118806152105411f340d7c2b21118d15cd65f133c840d8bc6b03910948444b534048d87e5e6117c6b2b8842f25c5e2091b2b6fd024355d042a6c39e0601836331c4dac20db354a7f2211c6135031288e022684a7e362f5f110b)
(br 96
(br 171
(k 8 12 0x7fa29238b8230afd853c91143f535d22585fd4258bc4fd45cdbfa97eccc29934ec29ae91a4d3b6901fe7626ae8cd140f96117d516bf602d74662cd3f466566708a5e538b7f58f134275f32f8c2423949fac21a42a618b5fb910d2bea670ba0e8d01d862dfd5b44310c9c072192e2ad22689a7e4308456cc0ee2d7d238b9a00c5e275f32d8be65b5f13403184bc2c151f9287e6271b91055ca26894fcc25268553d4252693909225fc571)
(k 7 10 0x166612d0fe34309a81b4530a986153318aea88b6100d4c8d2658c5a6a18a0610c4c687e34c4b184210c496a68433907e9a771586e441c1ac888e8906cd47c22ce2c3220d574e28b21628180f94bb488e2387ca29167161010b09))
(k 7 11 0x35700c298143ec5484b5518ac4d310a61a43c47a5d0b0ba8ac520a68185705f40117c4be6e46908d64883f30a6afab83f24212ca79e084d48f540c1b268d6573e8181fe491f424c55d13585dd042f87996cd65196c5b5f13403531f9211571))))
(br 154
(br 181
(br 96
(k 7 11 0xdbd985240f3451a4c23d1ed92360a629ec3f1b308032fb1fb7a38628d116c23f4789010067e60092e2491246263c238bd1244bea29981e1682e240b22d140d840f006243b4491c7c02d16248e078a0c302470b258a689178f45fb68a3a29fa68ed3a83dd171a0fcb10f01e288b036107c8b89696315)
(br 116
(k 6 10 0x6e0103f0d8580afad8be2f8bfba02ae086190d8f56cde8c21806a6e6150374605814467a6e0580948028d9660b01a9b98c60f152b)
(k 8 14 0x475f10fa68bc3ec08fa3e6234cbcdc5723c318b1da332462cc45637d8fe4fea3362eee0be86e2715c8745989668b5fb1bed8a3368aca28a6961ee3e840e2be9487dc50f335b8865c8aecc41e602d9e023d292edac1f1eb3cac0a77667826ef28679a0294c571eaef6061680f01c68b534a6018c44c2d6aac44345349bbc8f61b1f4dc0f717d8ae27b0f3176f6d62440f7c55f0f26e0f7d0145a8d7b2915)))
(br 186
(br 179
(k 7 11 0x47379b4415e882b032ff2eb68025dc300dc45d8f30c2f00d4dc42d09826533f902c278ba204dd4132f06cf20895c0d4e3cbc40454c326b8fe1f443f93784f0c5300465c4128bc64678440d4e3e5c03934b449268589a32188a40713dda98a6de2686407532f8bc8322f885e529a351333)
(k 8 11 0x344538f2f11becfea712891a138f610e214cbe29f24fd8f610a667620a1682c9a0bc6fd08818580f3152d2f10221600c5e9a5ac20a8561bafbc85a0f32b9e429b7e89cbc40c01a68022f0b118d4900c2a0a8fc441da6854032e808d4fe401c682a5a179a28e265e20bff0c4684c5a9f21d8b4bfdb4378a7e83b690440cbfdc40997f8229f22981c2a132f8a7ea8b0813818541fc9cc0d4c1407269e411152d0063e0beec521e7313334b))
(br 151
(br 177
(k 7 11 0x3cc52570f7378297d3784661198bc43df0cc12248e2f2b87b9bcac5f1148c2d60f371075931fa890e752308e9a3187d9e2a5e23894516c2028b41e649e598a72662215d7c7d2fb885707987b852df460545e1ee6f2b079032249c5e720f3110f04e309787b81e64088e2f91cb1131)
(k 7 10 0xa217888c0f3617117c42f3088ca5bc25308544796ee2c25e22d2ce15d74716105ec2470f0e1890fbe988ea00d74c312471788827471740f371610ba4730be989a830ab81b3c331f09d964a0ccc2ae31351945))
(k 8 12 0x114062506c612f0b096521107097225f00b3f5f5b037223182d7c443ba35240587c9f4328a03a5948088d0458c6a1bd8d1ae292168361a40d123f11634b0de5a07822071a299d48ec6186345a599858d2c3dc5453022d2ce184643d6085e2610f7088c2e2a68a0220ec2234b01e63d0d8bc2c32498454d24348899c611b8452404714cc63614b150a66608da59c0c9780611534501c21e7844cc53234b04a0b330dd4c112f496fd5))))
(br 202
(br 151
(br 177
(k 6 8 0x108a85e379ec39110ff079179c88a88391127250522108ba80713a2c48225e1040e27cb00e411139474d)
(br 179
(k 7 13 0x4e4c80b01b86241e76e07e2711995d00c075c80e229ea270be3a20583ff0ded1c2f88581f206c26a02242ee659e44e4a3212886165e184030f8c9d8521110ba8160303ff84036132c06e15d8907d0f1740c3dc030f8067e61287c6441271108f54f3d161bda38f60243e44e7b112f4d)
(k 7 11 0x8e32089bcec0647f203ae889bd1c940187647317d4d0610b17848281625094125e14812561f41c4e622103f47309296e161889e6444d4210e44407fa3cc8a82108ba8ec1f9889785fb17ee643dc6fb7b04e1f9911474d41)))
(br 157
(k 7 11 0xa932108ad042525904543dc9109c8b76398046eae0584f862081641611b89c4709e251644c6e43089d2c920081c4a27451665a631508a0e3548a02161206c1c2f4d08b22c50e5361ac89383989212505eb60798bf54da16822218c148ad4dcc41084b2b109371b0232225906ec6b2935482424a14c4a3601178d62fb490362f4f5450b6f)
(k 7 10 0x51135991d86e3205636e6085dcdd4c010821ee14bd81836016f07a3e229b21b0501110b00c621140c6295926625fb410f70c6e4679682c5323a0bd800d1cea162d490bc8e8207c32763c8323e8e22c2c5b122f45114d)))
(br 208
(br 181
(k 8 12 0x11a0b09959ac21dd988443f21854be420065221670846c030995826030b3f106c061b80dac7d0f303dcc40f81c176600e3416c20188d151f18c3e0e0d804061f0b691a596038186a162623261a59cee0b02f61130a8780405935c40c07b819580b3084c3dc84054863402d0c2b1ad203ddb205c5c6b0886072682ecc431311391f5ca8b3946b14eca2dc4668280bb74bb34bfdec499882603059587b80f31db183e490b299321b0a81b0b010511c5)
(br 151
(k 7 12 0x6e310c6e45f51843e41783cc76bea4f9b7710bfdec1f1283eda4984a73120187c4a76219842a1e604a76c23087c97888d20a17d4a462c119c30b4864864a220eda46907e242c25fef6df2028052b2ddc41f02888a8bc050acc93402908c43f69b1526028c243753911254b)
(k 7 10 0x34b38a692248e2ce2589622715d17412b0a587b8a82687d8edbe42905f22225b49b9056f233cac0c2a14e3c3505b08a67e0882b672115094054854d9c167e25fe258562988a4e2bd8631a9c5249612863111bd504a1f6372587b8223137c8188bc2d84293749b943)))
(br 220
(br 181
(br 130
(k 7 12 0x134b7298588105be87b9ec02cc5f40594dcc5e17a040c3dc812b806420b7b08c530b0ab79582b02f95ec5314c02ad8085b7ac85302aed5cd60fa9f4a41f92171132c60166a0da6a2c488a06d14d4454d3b22441059fa983e030d81b1ed75b21602150511)
(k 8 13 0x2cf34190d87d352b3b0e611430845f11350b0217b6b958f6621782a425fd1167016361bc9a3603571ecde52210177233bd9897218bd82a423382dbcac37948de4205b88fa26bd988b621365aede268de030b7b2b2ff3f109cf2012e46c0651949ac03dc80cac32e45f4c403059bedda05826076601d7cd22621a4041dc88183e010b8d1193084b20a8be6910300c84ac0b0031f9214d7102cb305ed23ea29ea683544808bc0117a18890313be80689158d1139))
(br 163
(br 171
(k 6 9 0x351346a7609c6b6e268a8251db98766ac2ea09da40215132c26b1204534690b01c6a1d8e42d84bc158187103211880b2f0180444e100c54fe43f5b802ba152353)
(k 7 11 0x4a8a4908b71490ce25ab2e8ea538b0d6643dc540e276d2ce3786993116f91344d1a8c86b328a26298f22f3b07d822e2178edbe40b2cce21880c3dd16a618926561c8897811931cbaa49328b184bb1245a65d434865e44e01a68d4192e809da2dc99244ae8164d33cb87901a682cce5e22f8a6ce24858cd3f94b8a6ce22a6892167e25fe14d245d45c57b))
(br 151
(k 7 12 0xbd1422ae84e86029d5a432460254327268545e820ba3e9a1d476d24a0eda4bdbe44c8a82865ae8bd34328b2e178ec0a03e52ebea08c9b7c84a79178546317a6818c9839aa08311d512069a00d961fe1080c1cd44f52f4561)
(k 7 12 0x2549037236f902c394b9ba4802271886c158464c25397509cf22b8084462138d9d81b278945b9037129186e259749150a6d6129385e26b587e1fe270d627793784e224a0ad26f26f04a72188964c441d842b18825a315b785671151340e250044a2f0b119741))))
(k 7 11 0x5b78c207c4a232e824c92c05b7ae825d4c531a9d88ec8cee211c46974d0d42c3dd0410a987601978a5d34033786a01110b7b8d011391da69326a2297886fd907b92c0f76c83e56ece1a82d15844d258194d064d5145d175bad2ce460545e8200c3e9a2f459713))))))
(br 182
(br 167
(br 186
(br 202
(k 6 11 0x1c4e96490a54c0c2a47b3424092494c5c1f546520795b78139fddd8362f29110d12cb32ea482f0f90be3d9a129913)
(k 8 12 0x159f40c225f10c2dacd2ff01a153b21dba120692c4b8d3750e127f2298342b2e01a7f2034fe61c762e76b08a615964365f1744068cb0e29d98b82ff870909f39a27e8bfdb40990817fe693f4442c0659b36102612018554c2b0de9f2b202ca4d705816021b65110d978f2bd44be2e881114d28ba97c505c12ca08b140488b2e6c7886209948015181b7e2215a8d7c451b799a261fd8894d288d6f654f904c626285e6a329110241a13dd2ff51))
(br 116
(k 7 11 0x28869625d4304c1a3743426a22650c1a66df251836564c8042727ab888856be2218345e05811510d0dd0d7471090bc4ca6942b004221f895b281f5010a90c843d4570056cca0543c365611e510497f8ce4c4415008920905c346c132f29c5)
(k 8 15 0x170483d40c652246e522a5281e72619489804d28421ea34827140c1789c0d7da50066a0197e289807b2eeca35f1358a6942910e28652f8d18843d455c46903d54c4307c346781b3fd89530d23e1baa2a21714666284e66860f54103c061f00c6f9528faf982a2f334b27137cc991a7200dfd4a624715b0e2bba51c9383339210071e478b8e2848267147c620fc5f78a61033512c1a4e21c82409481892690f4c8a94a21c0fb3a51876666720194a330b292f1311)))
(br 163
(br 186
(br 208
(k 7 12 0xc4fc40f3054a6234a0c4574abe20bc2ba224a7c856316e97f80315ac43b114b0bd4266a8ec45a40f349a5034490880e2948976e94cfc414caf4714841ba31696fd062d24b1f0ad240087c5e7f6229f20f21e5631002a979a318a3f23fb11cd65)
(k 8 11 0x613743fd3f4a308e68c297c3185b45db6b34bfc0082cbc034b0bc962e3f044562a0695c0339862113b011bcc4b0a9becdd2ff3b07990e2e88d63128c563129056313f12ff0046a089785403159f4de1798fec44a4a315af8d28090112516ed25c8a5fe438a2245e0f3bb3882f133c8568c2f0a96629978bfe8150687e78a64fde32b0072f130f6e4c4251a81f3fb6d2983f2159fd978020b0f311658f))
(br 146
(br 149
(k 6 9 0x10a51b35b225a42737146ca13ab8d222020e6370f1194bc2c70a259404693d310722230ab882691a411e3852903)
(br 203
(k 7 13 0x13d592512f09a097863f6690d4ac347c0e17858781f3501fb651f4d0c3124d194bc2cc405b492c0c035e4259a586feeab892928c6234a170d943ca04a42f034d2f2139a6064c7940e2926349cc4888f2258d21b12815701)
(br 113
(k 7 11 0xf2b3841ed61592746016ffae3a30d47a2485958794602ca03eae21a40c93372b8f16b861a4921f2e224eec28348082e8d44a402d7ceecc52902c130bdc2ca2ffa09e78d22be36531092692f704aec27a8983f30b6f07f616b605ee161e1f26ca3294f5696504934a64bdc249a532a25a1637c824d2032628a3db2139a50b8610cc216b65f8860b3fb24dc20b9be33911)
(br 95
(k 8 12 0x4334886690f112cd2f20382c0d2689c7edc349e8541500d36dc28b4934861e22883c4075401a689c0201805e5144b348c26912d32619f1350de647cc9fc8698571b70028628cc90a5169d56d0040111069b31a6ad331e57ac53209a4da5444b055a469733742614a455a18353269048b1434c8245f56ab75a546ec430ad461e5aa8c0438df4d49a62ca06a151f13878c35708808c24b03390fb)
(k 7 11 0x39e0c402dea921fe90b160d1a56a9301f8417920382c9a0db71f0c53e21880f3c629c8c40f651f351baffe0a8346a5a731ac6289d2cd222724a1a496617918496178b487d8861447da7540f89c4461313500b3f300c1e2683444623f6e1898a27111953fc275735816d)))))
(br 116
(k 6 11 0x2201c507a82a273c81eac514809d834e28d2df226648e27613020a2d243d5374240300c032600854a6941306b7c81a4300e282b65024843d62432b7c83d58a4984c1a049be54a0e0b292f)
(br 96
(k 8 11 0xa49958a9516721a53242225a40410a982a2937c8e34ac56903d50ec5e0f3056ec3b0798bca46903ed276018543cf14271785425a647c25b881e284b7128c59c82a2f45aad6217851b31f10b4b7c8985b3489c079a2454863c2f6f90e4015308f9d9d1389d88b8f0f3c538c2df8c29c7e4bfac58719cafa85bd9b8ce53f5c43d504ed3b52c1a63e94510f5990020313e5a695dae262ec82ff23ceca67217f8fd47653c58b09)
(k 7 12 0x148e4479b44b511304d282b38d043715650f50218f28c58722104e42ae1c9940f329908fc96a01202f2032904cc5f714078c5a412079ac522a2ec721e66b0971281299481d284210a087d390306eca5196c3f2422a1eae2428a300cae3ce40bd2c4c0909c1296065180f0f335dd8ac522b4a188e413018f20318be948c33914c2a5607d5457e42b1f921c50f7)))))
(br 165
(br 186
(k 8 12 0x2f0b0149783c79444c13978b7406ab9d8158c6dc59189789f885221c7c021a07658f026621d82ca4108c4fc4731d82ca4bfc6682ca71431379aa2207804540f00bcb2a88b80f9684c163b5103cc6a21e25141b9041c1684d947c070fa297c7848620b9840c669445ccd6101c171e220883cc542f00ec2173ebc8540901d840bd7718c25114f5dc6fa060081c178b9842dbc250982e0e3885e31e12a88588948d128c62a29f22ff5f1a5)
(br 146
(br 149
(k 3 3 0x1cc3d0317)
(br 113
(k 6 11 0x5a990b5327618d88023108eaa89aa0d062a226c2598c4311f10436144316811650b0f50b4188f8984809370dcf4034ac3c0631088f818916231ed6850c41f6d5510b17)
(br 95
(k 6 11 0xd50684c0d23354d5b7034ec5c0dc7cac223109194230d08d62088c7546b148446276860944462261db545d445700c4a2200437460d958c5943d40ba68171f0d03c4a311385)
(k 7 13 0x130ba48066a16ac418a896631851a8989a0d171f10c26069185c9409bc8a21e8b87d8a3aa099a962130345c1709826171187d9288623099ac0b68573503426170489a0d08d3d41f22684c1aa20d8b87d90a23049a82b18b281a227f63e0ae6e860f868311f13790342605928360b09934130b868f81b43214c2260935813b))))
(br 116
(k 7 11 0x2e882130fb22813c50ac534baa128021f0d0583e10bc899d8230710a6111e28594a128eca403c5130b42e0998a3e76130209826121266f91351048270a52158fa03931844608ea81611090544ca6943eb287ac481265046941eac50c21a289050cc5529045c0709085ed0b13292f)
(br 96
(k 7 12 0x1f2d05c526f96282cd453e50e7103a5d52140f302cbca42328b7c83e1880c531205c2a3e760547c3cc2dd842e160b8f97d281a8f80e0403264e23e7601872931f0f3c51305d0a47b341cafab887aa081e37c9f486c50b8f845030d43c6f91f42f4ac51f0f300c0f502e96cc05aee9453da31891041e0a8df2ca171f2f1c462c53b09)
(k 6 11 0x48479b4bc431511304d283d40f50dc0f5070903d4c50903009a507a96809c528cfa1ea822a03cc52310c4188f879bed284a3536837791f446931f1a8798bea28b7e88cec1f2fc51371)))))
(br 157
(br 171
(k 8 12 0x6e84e0d230ec1ee6f0760f3d94388cb81fb1104a36563106211cb044de56216f9044df209444e62c08624243797f823b28797c58f0c43598aae5b1b0b7c313e78d942771dd98dc8422b03ccfa628b96a2127c30f701b085be452df61080e524ac58917b78390a89c5e3f65c8a4c41be64c52398909cbc9487027b7c33b079e288999ba310c5f42b10b78de1b1b8c442e2718253962c58e34fd71110f5)
(k 8 13 0x1682e6e1b837490dc5c3dce22a1243dce2262ec9c992485d943f1242e5e525d8c5731b89d5c12d1a65942da882f8a5236125444965224452757010be633bb06e490be2948263706f02925892c5d94c6e4311280eafe32251425c505c9c0e484b4542d058482f4937c898883c9285cb914b16bcec1682c6c6f902e4a526e6d05d294c9285cc5af3b810a4021560e02049bb7c893b914b16be241ea49be449dcb16bc05a4837595882c5c0baf292f6f))
(br 159
(br 178
(k 6 10 0x6201d05c403359461663cda563165b903e1fd97ad80a8f912022fb322494e40a824fec0909454e48444070090f08868bc02ca216f)
(br 154
(k 6 8 0x54440117b7800bd868540117848b89a044e212130a8798620316626226f2ec12021f2f49)
(k 8 11 0x41378f66f1aa022f0ec94455ec2185be492309254461035040d17a58150f307cbd24cc4c32885ec398b063a21885e231e085ef34cc0bc4ccd24244384809118b37c81a150123e0b2fb902a0d1794cfc4178485e92188054d95ec8b0483dc17889641788d98c6e40049252213f1124a6078a4629f2299f80216caf6a20a85e0d03504122204b29e1d99c87b82214ecf0c6372008314d00b089a0101c1af296178485e92008c41521537b3317)))
(k 4 7 0x12c9c2a2f131117429136f))))))
(br 178
(br 192
(br 146
(k 7 11 0x4c802761285c992b008172b1144e138bab82eca3605f345622860078be6d1b282f0b5b1341b018584d0f018bab8c60f8b8124b8242c1f058be688863058d86e4c8b8f80c1705c7c090b0f2b690e276991b45c0186d5d3c40b86d5c070b88e681f0d01a3e1b83cbc0b2181c6ecc089786c171f992b2d)
(br 186
(k 7 11 0x12c045c010045d242ac8aedc172b889a05e7c1c161e00d5c0aaf8799944d2102e4d52a282c4405a40d05a940661b821bec3794ec54a980217c3ecee1e1a2e0bc1a2e250de6b7821294464452ab884a5119f03cca51112c36aebe2b030a50153022020f0d1505)
(k 7 11 0xe25a0094ae20a01ca93b4c96952770346c0d25056f18c1f10804b401004e21f6009c71c0db30500e492982818250082d0d1b4310c1b530043415bf541bdcc6f3705a186113b1566226f112549388d28030088858280618c5406e202c0e7c318db780707d129ac60146c061f0b116909)))
(br 202
(br 167
(k 6 10 0x3143e44406a7eb7acf540d044ac0343e4422236219282d040567c226f2505ae81a05484062e25062a608868d831530be23607c878695891110b7b)
(k 8 11 0x24446f9901621a3004163790ee816072b06c961a83872030581fe4b5bc58088a08121bf56640885ae86215f745613e5952263721b8ac2316f17c66215b74867ccb1087e61b01c84adbcb72cf35aa6d09532458b1168abf622828604802068fa08121589a1721419f0bf6ca2e82caf463fab8c4559b8d7ec0705ee9580b2b4f83e0105c898dc80706dc824e32d8353b00e7c4300c4802072f910240e4fd21411100c3e2100c42020b0bc21790186a2f41077b2d))
(br 212
(br 171
(br 96
(k 7 9 0x1469b057367f61582c69b99f33c77a34f89a152b2110c8d7b2341f0d690031a0d6f0040a43271dc4e8d215f016a6039689a610ab181a0a2ccc29fa22c5a18c263186144d1285e16de601d752ec9cb0360276d322218863190ecc9c6361014868a268864ad2298c6694d2139)
(k 7 12 0x2189c0da19b9841886d0c1892e36ca48b585b4dc821c593f4575f51236a10d1e6ee80a068381fe1b432b6f0961fca3c2b931a03b483b0d057b14c9a6fb1fc8540b0382a42bea18a186910859460e189bd0cbfc6f1080ed263029ca6f430ff17c721c9ca5f55f57054874627ea2c4d34afabe8f869071a42c6334a68621b439171))
(br 186
(k 7 12 0x1ac1a2e96084af9e4888abc1c0f11c0c992e8885e29900c3b1147195741c54b285f5715e8c6247b3444040f018442f243103cac42668ac44651599a22215f0f21e03334455d2e343089b1a298ba588a1707056ca6b004e206178040b984040c442da4010fe42e074b348625f05c854c0761003ca15a7e83f93b30b88074b349462b5306e6b7801531505)
(br 146
(k 8 12 0x5c163710c3b016c90fb6f300c9a3bb306f14fd3b714b0dc070f95781118e28dc2e642698a4a02031b83108e285aec68166f1b8455e4c81a15b3308b9680c77457994337298c60191a680ff970c422064bb27842c2592a645a258b88ca307c0656488873e620bc566975fb1110f742c3ec112b81b432d1348c0db28ca9f3119262d6110b5d23408928b4310d8458d0c4d2fa9193e13d68d94d60f80d5c5f5110b7169)
(k 6 9 0x8d0284c8390cb42b885c4035495856231a004fc08d7d5c55c15bcaf23453175662a0a2214c21d98a82b884b1cabae20aaf6fd5))))
(br 102
(br 186
(k 6 11 0x9c53085c0c2c0a61fe29ae9528e0616053118b0100c2c2b9207981e6c91de3a5c68008d6340e154b2d03d030b128022e298d817531505)
(br 116
(k 6 8 0x46e48532d349185a0ac6a582e1b0501b63150a23617159b81c6b4681daa0bee247e66b412543)
(br 96
(k 7 9 0x1fc69322325968142d0291a2ccb5328659828aea81d85b9b669f24692c0b697100e0b692ccb62c03b4802278d99090434fde3315679a2cf34c9c1244720f308c0946e4a9bfac58d20501487ca12e340a268724a867e60a80a1ca192a7a80a11c68c6054b277141)
(k 7 12 0x30c605a3151922302eea08d2348140c468950c2505153941f5518e4fcc0525938d28d0290c7e48d218157d05c429828b41fc68965a0501487aa2a26438ae87fba4b0312d322b1a0500da424648c6052187f8460515dd193ba0289a0769cd19a7f3c69f20021fe162325814010fd3427254371419f))))
(br 216
(k 6 10 0x1e1101c697211690b05326aec688e1b06934b45c904238ad24627d05726f024826e0bab34f51749ee40689d7dbc6c0da09bc450c2fb7841cd1105)
(k 8 11 0x10c7b8b668de02f92020b2e4de86be2183c13a1b4c067e8c218140469169660600b784816057b244f66f4f8460507fa2c07fa98157d40ffcd5f41dd17241432e49110c0abe82360b4d20e0b0287869b314c9a8206562ccb4d23d828348581522f78e1a424f6059665a8d5d0d2ba831648b144885bdafd85d0b6cc240b7b3148b4341e30136610c2664c571accb74fd324b7438b41cd11))))))
(br 170
(br 202
(br 116
(k 7 10 0x2a015282a010900faa0281e110724c06208fd80882422e32108214125164ba4105c841c2b4c8242115a0897119280b4a995d37432c40fd8f8b81c43410b3931f128ca29010782868863c8c8a40f95c640c014ad94094641ca43c410a8ee25192113)
(br 146
(k 7 11 0xc6062c25a1a1d80e5a0f8019388838c8b82f1d8f8220e262268cae0f346ca6e2b86e2241737812dd1b28d91202594dcac0821f63f6470708f224a0d83989250111081cb0d46e562687dc49962b2f0dd1c618fd8ad96760acbc23890b4263781653143)
(br 96
(k 7 11 0x4663430422e04b66992143d500ac2006324e00464845c108b8911fb108d8ac488e6244e212543410bc0601d0f841f17ad85285c3414c6319041b0743891968639489384b190d40e86421200a1f19159d82a2f244724e2e2a4a9911c8f84b1f07c6444a5938bc1e9493148860315c880c8f8820a06724a065dc208a8b81939252113)
(k 6 8 0x630281848050d0c50c8917410050f0140ca4560c8825d4306414c44c2240c242771a08a3014ac3c02948180e430968712053113c1))))
(br 192
(k 8 12 0x3aadeb9230949a02b08251101ee43492b79189813115c8974cafa86e01936f4301a1d82f970fb196f01a0188465bc138c834444c430ac39112f1d83eee42b034004965c6595ec5c05c4754068545e2e25130bea4a0957d4ec1a0764a86068beae517d5da1f6322faa084ac5f14afa86b1901c989b78220bb2b640b90d962ee4064ac3cb5daa32ca2ef6a2354270283209cf2322e3f064547c61071311a5)
(br 102
(k 8 14 0x15ec01454adbcfc402af61137c68242f920b828690488856de46ca1328b150354125431aa322e227237424650240c92899c8880a8445a2e134b02a2e13057b14609959f882b43656f5102e3b82a2e2ac394b19251302cc7d2c5c43994f900e8716122201d0c430c84825458c89b784719116279204ad50f1e44a761ac4e76d51f01cb45c0a89c5c4a26964c803190a8b86a1513057bc7)
(br 232
(br 96
(k 7 10 0x4d7d943484c9804c95a5954a0b82e823484c9d186f09af8c7052181703915f30274b5f4886f13af80722134a0b8d98d0ba09960301da4264d5c21838693b0d02eca21b664d04179580c076909094652b12c0f4a27360b80117410d463010181c242f1282a1a90e4115050c24a9607031339)
(k 7 10 0x10c0a56410a90195848050153e4ac4df4024260d2b570140e4c94ad26e1480326821282ea53713a36f234031710f741f15c6965011942e1e0b8dd18693b04c128bc3c1903174b18c820b8ecdd0caee403414ac0b8031a1b89e3802050485c051365a37b))
(br 222
(k 8 12 0x6902818898441c0ac209a0392058d0ac15b792e2326089ca191a0883932864c828497251b787222461188e23b34fe41b9587da18de234690f5401c952c4d1d8d24be3231968b3143130ad82004431ba30dcac012198dc83700d1b793221a378c8d10c9c4319cd1109c70248d048389a0fb2383e0688802627646448bad53b1751c9a639946d0c0524a1b3f10d5431b93a36f51)
(k 7 11 0xa43118f62e3d80b8086e4dbe8c0ddbd0c06b7829580b8241c69230280e3480a1c982e12a19c8886e81be8e3090d20e262203c340e11e0a635d016fa511cd2090b532690242e03920444d725cc5b0c8c1ec4424260a6e827669943c7))))))
(br 174
(br 190
(k 6 9 0xc4e26f0412b1121082fa20888163b0bb7948250da2ddb4bc2c5da4170583b05cf8760fcbc2ca76400858ed5c0b98a9a3485b799cc193b6d8db9)
(k 7 11 0x16050d6112525c2c23151cc4a129182a05894465d050c159095c02b798bdc4401104853441990da57b90b8d0116db9375ec20a187b8b85221e291a6f0051b014850c218d37e2ae8059685fe10e2828b8052136c6bd811430b8460da18292da18585e8cc5d901a69170c6341bd7d58a2231436d0378dad81ee4f9114359b951))
(br 167
(br 116
(br 202
(k 7 13 0x4f56b00322ae24d252213245a6018dd24260580f14036a1f5ec1f8a4ed4fabb8604a09238dae80d0f1741237622981ee9480d0582b621e0242c530682d746c0c84c191b294f97c72e8c1f14c320605464b10d0f0963e11a4d24f625ae90e7b091b2b0177ea3148ba87911740b099310faa0584816450041a5ee095d9b11)
(k 7 11 0x13f5d638019e80424009faec386ebab1c02c045c2b0e122146d74059fc8373d1380439858d8b855ee8c02775d58e01a522f80e3a3dec0d0061fc80ba80200e28a6013f875d0041929cb81b5300c64010d177b02c1e030227e0d0109d15700c179587b2cc70361c854bd506c02cb259ae23875d18414da85f57dd036d20085d180dd72b177b6d))
(br 121
(k 7 10 0x1499be9ba0795a8c6a84c3cc090183dad667c39519463e83746da594b1a44e59097103cc0ac5c65b4bb0f402523feb3cad466601f76296b1585f4f87997c68d65ecab4ca1cba13848273606dbd5274601ac4b1090c2c6ba2ea644c0f8cbd9982e13b44242389ba82e3489c261c0de289cc2133303e8903cfd7544b2389e39760fafa441fa37b5911)
(br 151
(k 7 9 0x1b83e0f92e58312539868592918430a28cab89f3d99989a8258655c0c258355c3c333101c449c1127cbe11390c4e20798c5edb4310c5ec5d0620f0b4b113301e6062f8782591ca42c5f0f11592f)
(br 111
(k 8 12 0x5ed20bda4c2a629d8811334905c0e044cd852c390ac27dd08ab99631705973e0d89c44cced10f22d39f388c5011794c53271159090a62e6101f53ee1b74a403afeecc419298a7aecf2b27c3fdbb4888998a6190798a6d614e5c038c8b91e2c21e80424456412c324e7f207f296a61289c645c0d8f54c8e1eb4c665c2b6e87f2b36ea3d8eb2121f4ff53e1ea24530c9fe8324f76661765fc75961577b)
(k 6 10 0x59138f6176244e693de88c27b658f6166643bb466c72ecbe3ff34a45ed6404164d23e0f0d2f)))))
(br 173
(k 8 12 0x3d859ee83f9178eebd818b30311006520f0370253b31741202de166e9185d6f431ec03cda44c8c7b0b4541103cf8462031cc06ae26960b82e5e2091c5ba1788822ae079d18985303024041e86c5e8dbc2c251b9d41bae8a8376582f743705c38b3731bae84a1e88130304c7c189781e27caca4620607e629698997888580f74f9225b110932c06f60221cbab1370886e2a6a816375d6f4333)
(br 165
(k 7 13 0xae9610c7543ab88b3161c8cc2dade0058c546d4b90e3ec591a2ae808dc42342b7a58e20bc57ece211c58470e38c2b7a2b6801c0c445d67544b324174b57016031708f033c9788060b17456d0538f62a280e6f30c8061e2b81622022eb2f601817016f1182286058f21b9c4eade21c7c450f440f338806019f3d80618c043c030b08f8a151f115909)
(k 8 13 0x178544c0b0bc2a0fbca58060b1a28eb202f60dd0c370a8bc7c08e221603d102c06661e4c62f9f03f11894759010908c861ba021205bd8b805ee849ec7b2ea285e6385e270f73f91f824010e546222a0ac161e0317405bc3f90a82703518ac011e89c7e22aef697a215c16f62e88e5d7b45057159c40c13ab878c44c0300b79762900cc4563c8568c0f35f0a35f15bc87e610d44f6a2b03577b4b6d8d)))))))))
(br 186
(br 154
(br 167
(br 96
(k 8 13 0x1ae04a5eb40bebac71c5bafe9c43d40fb37d97fc09b13317cd607984e2f185ae033e19dddfc78912fd7f1cbf33c3009add712c294f07c265315510a22e15c305c0b0957c019f1aca53cd7098f7502ea2c30c2e20f38f12f5a512b4a38635c794b3819250a8040e0f987e15598947a128f4ce44bf3ea01c9c5e0103cd7c010798ce7efc42e6ab51e4899ab8191762854151995e44155f1fc1)
(br 111
(k 8 12 0x13c4ff43e61c5ac065b6d55e440f1e8610b37d4c3d0f8cb58cf6f70f9aa847cb1845ea0f0c9fe97cc3cc0158896760780584231b4fe42e61334cc655eec2fb0ff922d62447e3023d2b01c9ea0c94d56913d1f30ff41ff1fe8f6455ca42b0f98812b2932c9ea1fe948798279846c0f527984d4ff429d3032b3b50798da8e4eaebe1597e1e617ed3193d6b152191f315aa8525f0a467825683d4c2da75579f)
(k 6 10 0x2440701c3c6e01bb03cd7c3d0fc04a40798fc046e1984eae1e078dc615d92c05b67c2703396334dabe5e270f131cc191f064526e0cd541e65f4f8d23d290f01e63f290115)))
(br 161
(br 117
(k 7 9 0x286ec51bc8a9a33d1fcf8bb33570bc8e6f55d84a475f0063f3f369cf888bfe705d1e5485db68c2d0bdd82a279fe81ea7e0fe2c7fa2ebe1e608e612d11a786099eb8ed14049f85423228eccd2c1be695c23eb8481ee3b0fdb6ac2848f861ee3b331729)
(k 8 12 0x56c42e060a45cdc07a9846d1d91d340ce60cd1c940db8e527e06f0c731de68e6251de099a5ab8360f018361981ab8325da45660b97d223f69f23818883fd030883c9fe818785e22a38d86e58a285c711147666967e520e14c0c17229b8611fa7914113348e662e0e3085c035f123c690ba894b384f8387845118c81aa52cf4038d815064940f76025c41e6be1e1597e1e61b6047619a383ceec228caa407e19f0355))
(br 165
(k 7 14 0x6ef26aac42e060d47a0de7cbe1e60081ca5e40cc5a3cc52ab89744fbc7db83271569d91e71588ec3d0087c65d40070cfe4ad29c7832abc65b89bae299d83f94f07c8c010f8b8cb681a280f3150e2d60f30301e71e221bec7a06be23c8ae6b1849a533d031458635c78894b3801eb802a29e6197ed840b0947)
(br 169
(br 185
(k 6 8 0xec73419ebe881ee8f12fda887f2006add43f90fe557af9b5a1457ec0083e06bfe30806aeb5b4a90b404a903cc0400a2aacb70b2903c3)
(k 7 12 0xef223e5c0b3f90bac4b1ab00b3d9755ac78c3dd5035303e011101c6e017917458c7d98d757589982f8fb70d4b1890798021f2f07f202a7c65885e5301e7f0c3dc5ff0fe6b40f804fe4add78f750b35bcfb8c95abfe5685729079c7eb8e2b70f56d03450540f3111620f3df23ecc112ab88040c1587cc0d7c404d45e42a39ce74f98f0acaf86066b85e35a5147801e7c3112967))
(k 6 11 0x9002328a0480c7919033a2028e0163c986753681e65713847340c651c5c01a682c01a6898377903d51e3f91981a9822008946ef20b8092f2999866d52987b91eea6d031945df)))))
(br 178
(br 161
(br 102
(br 212
(k 6 11 0x2c5aa4511837450dc8dc4c127b89e54b085c47ca6a914466171032a43cc6b1386ea94f18e511713dcbf6c20e13894010787d9ac3414152a8d30f00aa45ebc128fdbec236135)
(k 8 12 0x1224f90775e055fb7181237d8283cc24a7b99e680a0f05cdc3525dc44937d999d82e0de75ff2e1bb7db88173bafed08c4511a9806af3be31bec07f96924df60bb788782e6e03fcb42f107fdb81ff5e018d40ff2d9701406376fb3b04a37330280e373d01c0c0f009a91f297c87ee370350f2d1b835251340e843ec3505c0c0101aa4f54c008389e2728cce23f606039a80e548bd79d86f337899815d309552221a0065dba6b998663f6aa88b828a9170f3c1))
(br 94
(k 7 11 0x2fd99780e1282fb9028f41e8c1d9141c350481e6351e895c42f846c06ecc2c1ed187bc20e6e2a85e165ca8c051aaf85f6f11070f00f72038f27e2913d07980e090287e553503f61fe1e6be17e6d3fb1f35184a0d8383d1b0b9102c0e255f1101)
(br 110
(k 5 9 0xac0c6e0680c2f9febb858360f0f3be3737c6c050f2b0701d5207987aa946913d)
(br 86
(k 7 14 0x12ca93d0f2271f9b82288cfda6712f50e54f16b2bf08199a05f343ec610d4fdb42737f29025f73c8d44edfa51e98785ea0196251270f54888380f2f15c0c0f549f8580705f0aa5543f1e9465f0f305c7e13e9a8c3f69afab80e2751835699e41cee0393afaa9ca0b97c8b76d25cdf608edcdf6dbcb1603417070f00fa63f0bcd1101)
(k 8 12 0x1e7704d0f552b0041a9fd80e3e6a1555b01ae6250382502938fc04271f9b80b9d9b6e46daf02878279fe9387e63f88f987ecfc495fbb84d03b8e981ab81e2772d82e55570f302e152f915e0317007cac2156d01c3507980c58255787958ae139dc04970b05c256107cd110042b3d04a37270cc1b5bd5020f72361c402a60096ae20e06ae1c40dac144ee060e2285a0377010fc2c27018547ec2f19a3fe770525001171f8387e16a93d1191)))))
(br 167
(k 8 13 0x1548055c566360115c3c34944be08d697e5022034b070ca361595c3c628cf042f9e536b784a2b112cc1f210ac421e01150d3b06c110f8085e15c3edbcee150f00602a6a91703c02110c33e178045c0108f36afef8da78185802070054c59b28043b8ad943c34072cc020f0d048b28f8680216122206c02a6a904a650f2cc6c1b129086b781b25c054c598f83c0fb284404008f83c8434540083802a6044041e359a6447713e5c12be16a903cd)
(k 8 11 0x154114d0945134213500c1f4f710aa214d0f548764f70549a4f2fb13424b90840ddc052400a981600d34b407980c3c0301174900e2500c2c034d01c420355710253d0d07a2f034d2e42f030b0f12e1ac58d894030b0ae069a00c2c034d55014569007049da6d4f030b0ae369581a68334441e635c897c40c2c1102d0588f94ac0d3524398d934160f42c0ccad15341fb3b0353df)))
(br 169
(br 202
(k 8 12 0x74492ac74be45ff12eab1dc3e30ab0b1d2dc17042888ebfe11ebe897ec2991c1f0c58b5c7415818452403e41ffaa2dc2d1ebf4d55ba7ce1823b702c1407fd8ea81fe136ac1305bfdeba383e731b82c4d2442c4524be794231b836166b924a61ee2883fc0e1440e36be3aa2f89626b87dc7a2807228ae6e3a22a685dc797ec6c5e2176f82354030504d3f9ad00c9c0e8f620583e3702dcc240f903e4a61fe108b38fbb2f8d6bb82e052749cddf)
(br 190
(k 5 6 0x6d0ab1d6d21156171d14415ed0a206156d0529)
(br 226
(br 182
(br 94
(k 6 9 0x2c0e6f3599665f2120ddbcc370dd98288a0b016de2573702c0a2d1b71114161a968a3110501)
(k 8 14 0x15006d61863c4152f9478883cd7f447803a661113fb0067fa3f0a8031b9a5847e7f60267f261478577ce75b0568d7f484159fdaf8801793780c0182c7806790fddbc6f01b7d83d091bc163f4c011b9cc030b038011e9ffbb87a076b610847a013f0145a1315290255e1302c125481a3601036531e0ade57bc80521008a81b58b597c4b1508ac84038d8fc2b3d1ccd6d31eb7948133f937d9851eae067e200c2cae089e406020a9e4067a00c2dacaf527c8b1692f921c5))
(br 224
(k 6 12 0x4f882c7ae80597d7037128c83a25e506c4a0b1f66029fc803a1feff756da1ae0ac91cc4a031b80616931f661271402eb80a931eba0163e5c004064a2e8d82b544d473f9df)
(k 8 12 0x181c492d01ca33d0895c4251b2929ca008874c01108a84201651d18a656f0880c2c1b8744a4ddf0b403250e93404239fcb142c3f2d825010945e030b110067f2029f8364dc5575f01fe4d016500c3f70983f6810ff25006df6151d00d3484bf4070583ade6268741d0bb30651f0387f8c80e0c928610a80e7e2063a1286c49648da8a59a381a680a110148a2cf95246d47030bdf2b)))
(br 208
(k 7 9 0xac2b0302b7636d602c6c06aa05caaea6d21054013f911c0a362491c0309828b9da6d1d0581fb9e9b82a8f731527a013f91bc1b030b6729035b32d01c740a136ac1d0501094170798f82a79371907f63f10107980a2d71011012d0383fb110b296765)
(k 8 14 0x11c0a11fb40ff239143df7c35c34fe45e276cb81fe069fca5f0d9c0d948ae9f108038ea16dfbe529e2006eaeddf04203df0cf281cdbcf2151b01ef949584203550034f913e586496f2967097cd1ac2c1409444113581f2a4855ed4509707f2b3094b97cb44a7b40079c11a3294f967c50d4290decc14050100a4a0713436010ff41e26b111f00e2e6e3227b9460108879809844be5a3da2ff82d0104c2c0f6e6b848de11054f9284de9ee527167658f)))))
(br 175
(br 202
(k 7 14 0x11c0c80453863a03ec6407c641bae0a07db0ca222eb8d70701fe5202763b8203ecbf68a03ec8e3207da4e389251358264e0e91c1f0c0e87ca5c07ca4c780ff47248d71d0949a0b491ae168e01c67571d2e5f206e0bd74724eef28922487737128c8073b4d4500fb19d50de1294879341693bb822c4b33b1d09c0eb11da386e2506c2c0b26849ba4d2749cddf)
(br 190
(k 5 8 0x3c94b68196d0640129ed053041db0ca7b437da7b85642134ed865fb0df676ab4f7296d1d)
(br 214
(br 224
(k 6 8 0x196a82e8381f6d797190530c05ed1b6c4971741f5c740c93824196b83a38256f1058244d2749)
(k 8 12 0x220f303ceeca10981c845084c1650a7dbb83e60e521cbae3a2388e5e1617898ed0940fcbaa321243a03a394a697e8d50f1ac9411dac544c34978581b0780c740523b54641c018e81292018bd1401838251d34ac150c934060588e9a36b50bc2a4d0c80e0b11d346c1f32b808071f32b81f283cc7508e120535467941e60643c7a0f30102bca0f31b09205a3b57941e607760988a7523a688e05072155))
(br 220
(k 7 12 0xea56109ad7f43a8c8ea670901c120acb9ac14a41377c320f57016120d034a61d0c8394dc83a6b92faa571909719050e8d693bfca126ad720bca7660109006a7c93deac125208a1a1f72d200f721e0394956023a0dc36520e956d70d0f14ecc1101050070f1d0d70d010509a1e2503c4d211ac447c6e0465c0f0f868bea314bb808ee1107196f965)
(k 7 11 0x40045e5200ca5ac4eced212e53da0a0042c9a76b34677c15aed3eaa6b03a3faf211243a0d829826dd70640105d50b43a7e348066f050b29027c94b396836d7a5cea9f2ed050177f140594ee41f848492387dc9687435c3c021a178042c0153050b40086828f21f6ea5c97d70dfa254f703f74ed97d5196f96551)))))
(br 151
(k 8 11 0xbcc21d2b451096916f1e9706b5ac22a8fc4426294a88288e56b38019a8065e120a0241917e2c78320c9365cd709ad0652e042abda138e6b824324d04a4d210187b99a2ef8062a8c814460175d6203cc2f0f55190dc050f2303cc55e50aa254f705616508452a207981907987aa82a522a854030c82a0a7e2421a4d40a179020f5519651be29019a83a0a4611e1eaa0f301ca40287b2802eea38be3f1252161ad6f9)
(br 181
(k 7 12 0x2b714609348a4711d9eb426a491ccebcad02a550b40e9b5a0bf04cebc74850aa8a47ad06a0b510b48b5a314b4b70b35d163d9da40b11da423aa88e7ec73b4edc73b6b63c6be099a280f9cc0677269681f1111c1e606169204d0597cd68a71fda02dae1933c145c5df0221e86c0c2c0d416ca047b715443f90a92f8b5a03c0211652cd2f5a568a3294f9c58f6705)
(k 7 13 0x280aa2ad198169a81e0105650143502b2c781d3507416b5be419a3847728cebc741d84a07ab05b3b483208f963c1d8cd6b7c861c7893e49eec55113dc12acd3dd9d8b1e0795408cbb39564908e6d6b1c660ac22281421115560b291d85)))))))
(br 174
(br 178
(br 161
(br 96
(k 5 8 0xda7f6213b40305d14de0045c84033181c9db57c00c84fec6d4c86f070f5f2b)
(br 86
(k 7 11 0x15a38a7b886172b4bf6170ff1bc43a61bedbcc2e005662e0ed15bcc3fc6f1bc7e243a65f3da0de5f2d3ed007dafa87f8de925f2e3c61bc4d708b4874c0dcbc47621d9d6a48cb551ab6671213787f8549db08761f610d98dea2e33f5e51146e156b484436f002d207a28dc4513b9445ad2101d52de1fe03d14d2079380f5f6f2fc5fa551ce5fa7f63f121d36d)
(k 7 10 0x2a8de56078b2cee1e60383cc490083d556c250387e4900a4fa60203f6d0ff070f03f0ff69838187e1701c924e6eaebe3943fc92394dd5f50ff2480ba62480ba6e21b43fc9202e9956b57c2b278807d35f6f21)))
(k 7 12 0x6828a92d21b7805934b5240b045340b26955a405b5a1a28550aafa7c996f264458c242a86c0c031106dbc0040c2abe0acf856226f2d0dc0e3183454de0baa2d95c250453455630b6d39717d8242c15068db6603955c4025a063551b5b01c5501036c66eae0f308a180e0d0045e160abe2a8aa170b01c02552d0341404fc6aa0237439fb9))
(br 202
(br 116
(k 7 11 0xbb81c2910ae8c807d8ce080107c83ec675414498080a0fb004ef04370ee52020083b7c8e8b810ea8c8c6548ce2800c0a9236c6718051da88022f823a05c4a0207028c94a78370ec989e24205e281b631281d3197da5c1d6b0749f717093725cd639804242c4711c24011d072943)
(k 7 10 0x1729063294f030029e430b8347401d3c0c10b181454070b8172d21848c60096842249ba18172105150841086e188a3739c2f93f1210f710f8c74a67c01c764c04d18ac09bb00b80b18145405c058c030b0993c507421874fd4bf4314b6021218c0454c503932911))
(br 190
(k 6 9 0xe84424c040e3a05c753dbc068e826b46f04e28050d064c91db4806370780e523a0a63c405ed510640b64b484e371d6d17b9)
(br 226
(br 181
(k 7 14 0xaad205a180b2d0e9a43382d3cd21d074fc4fe41096874fc319081d339698c04541d34b08e60e99c1c672ac74dc35b785a1948552d03ed29a0e99c452658c6c3480858ae25cc726526e8772268644d1141b079a486a01470b07c02216719d54b445338068ed23988901398582a793743c5)
(br 169
(k 7 10 0x74369949538a064143b633385a004ed8c3dc542106e69193f91f83f724c674c7ede005343d0087c645419065ac3d0ac840c3f70cb7e2ea827571080ede00cbe008567c840101d7c3f70acf9b81fe0aa4aaca9d36f291d)
(k 7 12 0x7140f55014543941ee9f291d01469074ce5a0501b9610df229371be493290718c0531a8a5cc5319be48e4606e8e63230f71500b5714b48c62a2682c9f55231461e649ab815932b0160757bb1cc730511c92166322948d84ccba3d42f138a23ed23185e17024c82c8e4c4404ece17bc9ddab8ac1f86e5c2b338c7265f6072937b9172109bca46c15010c25129371d43)))
(k 8 13 0xe23181444339682ec61ee05834671146c1637970163797138358412869185ee4022d34f6f1d022b62783686df263188631b484ba83a01d3c175f0322e4302908bb4045c011ba18ec9b7b7c8b603ccde148c60b5b1b0a4dc2286058dc240f326432b637018038dad948c3070bc2c445e4ee418cde861ee0281e602c6ca493114316c33a7c947ca2187b948445ee46491f94088087c421685d0c3dc0b02c5c03697509c551)))))
(br 170
(br 146
(br 178
(k 8 14 0xd2a95807555b0798863509d341b16836861d074141c1f0083c355c0d03889c244808694d0f004060e9bab8c607da61a1e0310cdc3cc12c94344309c741c44e4069584e1df34040d09c3a0e36035700f9a2322228c66901d16640d07448eea183d98568be6cd32866e0ec0b5a22e083e25268dcc679114072d1558f84ef466699bca348dcdfdabe00a2f250d1bd220e22020741c694d2cc8a25dbc741f690285a050fb0d0f65)
(br 175
(k 8 12 0x27ed5f5701ca44d0641c4d09c0e32062b83cc5603949bc980e610651407370053f90bc3ec3419070f6509c228c9340c1d0a50c326e72072f21f37018723701eb80e7e06e0f658b0148e864de4d3dc2e80d931f87de0f680637d50f919403432cade270f0640c0aa181f6d51937975102b2e3c9c9dc0e27044de08ad86e5b650ef462b01c46446c130393411190323c222b1dc130fc5bc3422a3650f33)
(br 187
(k 7 11 0x49218021a0080d341490cdcd735c343c6b86809fa81f21bb7d834d7264ec6e865f213966062689c3c970e4044e8613a446f1f1321d2f91107869982a352181e1a0e81d02808684a37432687c855008684a3743970264a1b8340f131d00d36dd440ec0c6e3a4904f2ed21289329159ba18069a07cb42569028ca55010d8f)
(br 157
(k 7 13 0x158ce5202b1483cc6e5d14008de5d9e4c7384a22ce4512ece6e720dd1c3d4c81289cd3ba0f9374704b1e8ac202b8f37671a48f5095a46c6e8b2f5a1680a02076053fd4b949b9560a59c3a8b3747510dea3652b827930f31147907989d1cdc31a586e8e2455cb665079a28d81d92a591c038d80a4725451133)
(k 7 10 0x296205228388e0523d4baad015da258f450108f5a51038079844e544071144ab339ad030c2150302f5532456c43c550a422cea2018dc19458f9701e62747074320ca283296057748a1c89c0f6e8e06589248ea3088ac3f107cfec2f23cd8442fa3650f3313)))))
(br 116
(br 151
(k 7 10 0x1d0dc5ece10a88971d2783a251dc0e8e52084a546ac1512e2a2f3703a17108a5443c14171542e0b9482eca1e02a2eca23d6908c807290ac52a20895c072bc88a57d42aaf825339f894d68172a8cc98183e10c0e52f207e256320b80e3a521e0c84f2203948183b9b83a0ef20965f6522a0d01c25c0928969715192133)
(br 191
(k 8 16 0x28e80203076021d8ab186e0715a8f7502928ca78060eccc040eccc0a02156301f1512b58996f107c3ec14a4c3f62101029b80a4aee1e85f32d3044420f010707c02bb9acdc02bb9282f010047a1f60f1e248bfe5e2d705e47016f103e433dd24dd70c0f8a8020e1f6a2322e0089717d9ac9464559560a021907430040100544a40b80998008b8f81c4725190b31f399664a360965c334b04b2e4b1f01050d)
(br 201
(k 8 12 0xf29e004064602966061ea23c048f030dc0fb2380998b8e82a1d944058f19808015105402662ec60083329028385263264a10f41437aa8a394b58051e8ba665cdd0c12a288e8603ec253b5f50044a0883b28253b769d64c13f95daca2389e76bea0040676ed9351094108060fb053711cea4aee2701f29e67507ec7a1f661a383998b8c88723ecc42128ce931f0105002511719047250f8b9142285c6c1f07d8081f174b05330d)
(k 7 13 0x76661b92e0203ef5d26a20dc4bba973319170b702aad44d66e8612651190029e65983f63d4f31187d8a3ba144c23b019733170020a2c4771e51030024601d899a792226402667a2f845220607ba6020a1ea0e1d8118083998253b808ae330f050d))))
(br 96
(br 151
(k 7 12 0x505c646a3e1d50247171a8141e60742e729133270c217199c978323908e4b19330392f050c879287f2338a85e150c8b81c8a8f88e0ebea13c327f219d3d2e12918a8ce250651d86b452a399c4da587e15231d45f05445f4897f41f03d28191f0977c0f271e05783220b82ab312c946103a3d283517cd8fecace4238287dbe07933303)
(br 161
(k 8 11 0x181c3ef943d43911c3b171187d89ccc5f5072c2210073fb930940e724e678601404070645cbc17d98f44ac203b48073fb0940e07a82af80607129c93c7861c302e4214a4f6217c3330143487f9bc4df7ca139987a80aa51844e9e4339403b482807b34cac40f05270f50320561014251927178f4f904617010181199839381707a909a40727e501ead205ccc1ea4228962660f527050142e072fc1)
(k 6 10 0x34140f8c8b8990c9081a191f2d2940e4cc845d8c2cc143417191660a0f9a842325a27a942ec600ed34a0640ed2294fe4198f19a291e5487a84a66429e1703d5)))
(br 226
(br 151
(k 7 11 0x62f07985e30818386a4f0c8f8060540c6a07981f022f199700d8554a90940ca913c0c2717894665c2f3b40c05256145054c21683087cefacc0cd40189c3ec1d0f33ad586e308181a150f052300a0f3370195505054aa1e61e2ac329a028649435079aa9080e0f31ba05529dc0ec2ae3358484079180fdd61550347)
(k 7 10 0x2ad28012907988f3fd698fd5c429e0aa0d6101c429f6203c020389484d403698287a825215584e0a0384a9a06460ab560d61119562ad840d3c868e3a00806aa1b828b14f07a86a4627829088e0b4ec8e63264148d74192d89e0291b48dc0798143d44632432ee254f21d515))
(k 7 11 0x2a81ca20287a8ab4a0dc645c3703d484510b94a32ea1b9786e2105063e50291832051701f605230dc422ea2a500c0a1eaba2a01846b1350caac018b86a468f00c3d79400e6e2e320310eacbc58c784e5b10a88d2370f5051d)))))
(br 178
(br 146
(br 161
(br 96
(k 7 11 0x9c04170f3881e01e50cddb820182ed26f10c2e4eda094ca12c88d8165e0041c9c065f201816021789784176902ceeb617c1dbcb30785c0700b193e680f2f019584a1789c27033967)
(k 8 11 0x75b01d5c51adb85941cc4a07a365016e607579101b1f9d1b88360d83ce8ecc079904e1fe31a1f09b8ae09c2e01c9cbcd5ecc09d5c1f840c1fab83d573938425a32fb28be39d1b9e7c391bd94e713cfe987a138de7d2428f3594c109db43f13e6abc880813ab96c72654f8380be3bb55c0f339102e63f30fcc4abe1f995b28161383cf87f80b6fb02ecc2b1c9e8173e92154acb6408debe01dbcad947089d541e6729fd30f))
(br 167
(k 8 14 0x5e272f505e151f02a2e1e7466e0546e7a250e6a60d0365c978a01c1a1f6632581b2e1280d0fb2581b2f8b46e200e1fb5b15f144abe02e273703ab84a23230e218221fea5c7c36cc6cb305e164f8f54e1c0c0d013c897d5c5f6524447346c66b28774b92c340f9dc373444944bab81297110b124c513d5aa857089c8153bd1845959c0405c558c248d92c692f0b04e76170132e4b2dc361f79a3159c77250beb8960d87d998ce17570d0f)
(br 165
(br 147
(k 7 10 0x3cc550be729f0f3010121e24b0925eee14f9e8bc3c1283c3f36480b280907b297b81771cb88a12be26a5c4509e11b0493d9f1c83cc1e9cab818488d8080112a185c7c24915342e1167c72913d030a2c9431320f39172f11)
(k 7 11 0xd80d141146c32b38f8683655352d15436c60ac631b43370113913a181f1146c2f51787b288a221a4a25c1e2874c8f9cc060bc7c3c6e2e194723f90f07a9ea4f99624361942a3e2b91e6a1e1550f6303eca02a72e1550f0c24e224a1245c1f2a84eae3d45034d))
(k 6 9 0xc50b016e7663613d58c1ff1f858082b3f0ac3766138b9b8360d9b9ca0f98c24e597155442f0a8ae110177c505e6e248188a3b9752449b34c8d81a490f172d))))
(br 161
(br 96
(br 111
(k 7 12 0x19e67b4c567f602e3fe13884fc0b038de13a609c04420b0380e0b54af99fe9fdcf87fa2fb02c0fa61fe85d14076f0fda63b8b908ae31809661fb4f8393af815690542f5172105c2a4e00aa407548fd8cf9f028bc940b0382e0ba2a6d99fe9c83d3b9ffd840fd839fe8a23f3139f8541eacc1c1f3011791)
(k 8 12 0xe4067c05c88e4bc03b789c27531783fe51789c17e783dbe7c240703e4942a2709e042a6456e0227530a53f108083fb076f03c9e7c07ee4466165e7a01c453f206cc63299e87f3e0248884219f2512e1617d6cd245072f0941b0783939a8721cd98727a0787f65f1ff1fcf8541c859789c3cc079dca53f03c213f9725808160583d84d203dad2e8a5e1fe81feb09146e443f659dd9e424a038024a0687aa5bc008381a350f2705))
(br 116
(k 8 11 0x10c880fbe1baa49701c3eca91ba986e5fda078dc370fb0dcbecc0f0fc04071b90cf84801079281e0163009388ce843f369cf908381781178a31c532dfa0e17d824d6873e6e7a1b83d522ccdd520fd9dc06440f41c055228e7c7e206af87e986e084f41f7c14a90085c2b2848407ecfc7fad3575f0043f617d98e157108acf6440137fc22f8087f89e20191002093f0b97a8e1bf0bd5c3ce1f8bd5c20f5fd39f0703)
(br 86
(br 216
(k 7 12 0x16c5e6e73c9467a179b9c3cc25038149c0403b878cc23182c0e05690fcc1f28a270f01c1e6551a44eae2bc88912449d5d7c1a44e0ed7ce0600c1c861ec89aa13f1b9443018f5b43fc434937063e325c3723248031b91f18148a5f207fa07ce0a9568c4f11f8d0b69f980e69924dac607bb4da8a052721)
(br 226
(k 7 11 0xaa0fcc21fe490c6a9bf01f9f4c840f1c224b4d6d7dce0204a46719258c031fa29f99440f2721350aa060390c926e139921b82c5bc61fe1b89d240401804fcca21b81c9ca91be4908481e1b82a425ea16c4e020f03d520121d305)
(k 8 12 0x14598dc242105c90846e2e1b80c1e170293842016a969e48485f2c92889edc0b361089c279133ed03c02168932e22a997c80e0b1badf24031b96e97228083c9f8c00daf9d465483d3c4aa1b958992cc1f75fe5e24c8920db78f11f3224dbb788212d0ff0061fe5981ed35fe6f1970045483e7c405019d908ddbecbe40780585c6271849207987f9b8052503c9c6a9842e1fe31b859a2dd301213f5e5)))
(br 66
(br 216
(k 7 11 0x4ba2c97cd09f8cd54bf28211ba98bfb4038dc3ec5f6615c3c25213506e211384f2eee0a09cbd492df0dc429e210cbd5be3f60ff4dc92dfb30f3069b68f9aa83cca12100e5e60dcfda67e614d14c605275703)
(k 8 13 0x298bce3e502d52376fb08a1f61b97f69be010784a426a25c0f0087dbb828721f30ac72be205e8484211b8a6052771ab81837390844e37e11924f74584814e3e52fc1fe1baa52403df6fb8f30021fe10ef8fd87981e613aa872d32125daa4503c16a91be4953c6058841e375480dbec0fb0dc42035300cbfb4651080e370187d806372f335c61e766126f81e613ab8180e1e3295cb6020380c4a426a0577c21d31fe8020f97084aed30305ad))
(k 6 9 0xdf1f3518610a8787a0f3370c2d657033900a1e249b86f6aca0d47bc20bcd5c0e443f71b80ca91b814021507fb4257033f301cc6052721)))))
(br 181
(br 96
(k 8 12 0x3e00858168602d24ce00f140b3d09dda02c3ecf40bc5cd07a3e030f46cad8c004fd16953c0859c0726a296845035300c3622987b58a00d4c1e67ac64488a3e448185ef8628f9682c13cf89aa53d0041f448a81c06eac61780c4e8ad2038346913f684306c89eacc0dc519462cbe68cdc51f3140c2c1e87f3ec901179122a5493d295a07c89dc4a23297c8020f05872d6038f6705)
(br 116
(k 6 10 0x630729aa5542cce60f050d02b2b96b98dd4c1b9eb18d85334a2cc8374300e1f62f2d042a2270567)
(k 8 12 0xd5135177c4d4901f672496836216301f24b35b3a9414541e8f983cc911cb58844d308fd5c0c371164d2d4903c0f210841e01ed62b184255528286916a2c9a8a134b525e4210fda6ae029a55438a7815bec1783cd14e322a79a42109da6ae0bda34816cc0f3c5035f02c8600801c3fd8d54166a8aa8b4a069e2a8aaea2a9d40c550aa7e62703456918acd0312273e981d29a63d0b059f)))
(br 191
(k 8 12 0x13c254308459b8d243ccb408ef86e2a9dc04e3598da7b18e201078cd5288e386718ddc045f19ebe91111bc518c088d86d98be9f319b828315c69a925a62924375305036d6211355c0fd8978d8a1095dc41bab886b57ca938d4c2100e7ab463079f063b3213242e8a0d99f14453c0c06d8d569e002a61dc046e9ec67a1545a00b1a78180163218ee01aa87701170027a39e28da9887598d8360bb252e4b1f010d056f)
(k 7 10 0x1b8d4069200c459cb41b08406cea513c7e109aaf806379f05c172b18adacea511050b445219e85a0601c0c17d4043494010d9521b6b1b52c07033b01f1b0963e021aa9170861f2275689ea2dd2b42f15f56d67056f)))))
(br 182
(br 146
(br 175
(k 8 13 0xf72901a5a1e02a5a730e1b4a46db3078146d698516d766503cc65a3370e5760602ce4ca1e49b141c87e188827b9ba18374f71d01a0a1ba181a01c9b542f0b697501537430ecb89f20a86c070597a7b9694a88375708822721355cb62b5d83a6e34849571d0300f26651c88d982d34818de1c16874690ff95c34e4690e89224969a43a560e85ed222ca1e1a4bc1d0bc2a5a128549ad21e349bc69651a6146c6902b26394313e474dc03c985a2bb4874e41d8503298f)
(br 190
(k 5 10 0xb10d0616e81859624c9d8f89b4800ca403b3079781e2a27131c452b315c3c51010d05)
(br 181
(k 7 11 0xd202c8a27692ec161c59828b413139b82f12387c85a4813315665a9243acc141f3989d0ed25f35a02ca67a1b82c265981e62fc52d490137307d12173fa276900fae8701a1e0159cfe802376b98b0e1f25d8449c163c0787c6e5a0b31566011661a130f026526e0b0504c137306a5a131f04cdc0f30d8ca111f0b6951)
(k 8 11 0xb401050146902d68d2058f00f30b6902a88350ea485e1243c540f2705971304ec2004165c131b86e0a690e6139ba48374f5138284a99696121c1fac38283d374997ad0f4010dcb9aa168764ac2d24380d4f513b08032e0a1b86e7a058dcbc52e931e0765ab11f398291b0bc2f2fb1c8885872079dd809dd979e4a4dc08858ca16ac472972937490544a0707c04a306c1e63f2937055143))))
(br 116
(br 90
(br 190
(k 5 7 0xb2b44c0bb695627e4d68e827e1d7a89e03e4263d3dc0d098549ea0f9ad05)
(br 226
(k 7 12 0x3485e1530828988a0dd26ac07c97886e4f59704b9e7304cdd44150c03a282c09a889236571840bc55ff0300fb37991cfe45e2c33563c3e45d6a84d44153c28a785e9228828160500e5e05b302c27a8829ec7880e238580b490f93f505e0523e980aca1537c4569036d60305c50143749432f909)
(k 7 11 0xb6b06aea7816770683dc5c791780c2f05130d205131240a8601c267e201b57140eb56dfb4ea9e02f1dabed3a8b827b2f6834f697c82f494f701f29ee0b8a131e02da40904c0b00416038f094f70502e1302c25a41db798121347479b53fb4058480b09430039313057551)))
(k 7 11 0x1b9e80982d4425a40249eb413510507e2260902c27818c20a26430264221856ec435fd2240a4701c84fc426b77c278180be6eb4be4279a6b469513f51520b01a785e03698f09002ae01ff1f0d1b51ad80d048786cac030346c03119301a1e016505c5))
(br 96
(br 181
(br 220
(k 6 10 0x1e03058690294815addf02e27d7015850f4b660877c69291a44f4a7a05aec14d7f6b77c34b280a1780da6b4a7b4130594c2d4903ec913a7ca78061684c7da4358f8044e0305c5)
(k 7 10 0x21c0ba284cd3da1c9be24fb49ee0a0143c3ed38aa2178c52d21a48264500c16451ac7f153c09948d78a0a00c029f98f89f5c050f9161c628f83e16a2d35a5681f390160f07cb0d6ef84f34d69483d59c38020f90b9524ec34a03e43f70293b8a1434c39669201cfe80a01a487c89eb4df028391f6951c53f5))
(br 161
(k 6 9 0x861709e178f13c261785291bc416430144c2e09e6a0513c2e07260190c2e731fbe00d143f9258d50f6918515c41e818d21701ab12f8609c791ec25101ec2512705a5)
(br 151
(k 7 11 0x6a0a87980c2d2783e0f302e5ea0f0369390791381a780fd9a1c470f0369a501707b490cbc4f02e16d2065214872150f30b1289ca79a83f323cd5842ea68b847946dd85a4d10ed635a5ba885f3bb14a4d8b1e9e07be0d47c0f150c3be6facce44bd6a14a234c7948d56924879789c27852c26a528e417292f3144937c1ec27229150305)
(k 6 9 0x2941e94c788f4510e98fc0d49b1e1f2c9c54f0144d691710ca500c6a9e5a0b40c2dab1710c24f147c34147150c2ea5d50515))))
(br 206
(k 8 13 0x132287a09072bb370f303ccb35daa8c29315aec139cdaab81a782d090043a2d0317a5003172d0422a034fc513c2e0b8a84c016927eb5a0b84d44242b5142411cfd55da21248e096b0ad424205abd68d6bb15885453c04a88b81ef82d28ef82f4a0a213be52b153c0c0bc069e52144840d6b42f514f03df13024090985d449303cc07774a0b82ec2309fa8d54f0985dda09d2a882e0bf6c28493f5558432f909ad291d5f9)
(k 8 12 0x145a409a8a182101898262a0844d44138f4f7504c0303e420313690422a1c87cc0c17146101544378f0b4545daa8d5a121355acae06228550c5988ac58727c49e6c222b14ae029097cd685a0b510167a27bd9b163c24052b8c52b954243cbb0e415bb6b01f2c28f570309e763240d8469512113df00204879ceb503390542603bb00c1537c0c7cd7c40de8e4c375a9c80a1d0140c27761e603c6e3a135ba5)))))
(br 175
(br 146
(br 202
(k 6 9 0x15c395d8798152da44ac6fbb1b0aa7ea3182c33ce17958770389dbeec3c390e4ac138799beec0c4901b27192509c721789e4c2f13dd8384e02cbeec03394d11)
(br 214
(k 8 13 0x498be721e6097772f0a8798fc12c983c41d239febc9481e6910a1555b04e6e4d570ee161e6be2682a25973b81cac5107a6e0b26849dc2507291b007552b0145e475b07989aae0942a4d970de7a12128bc2aee0e839485ee72f83e60f9afb9c0f3a3cd134268e8642a2f5f02cdefceaa04d125e56721e07982393a6ab81e657b511257390395834934c90e91de44ce4490cbb81ca40c1fe9c839138c928122702c3e2708e2606729a09d7d22139c80627930711)
(k 6 10 0xedda756f2b1bc1207293247613f69d55c648375708d7ff6852117593114da1be686e032cc06aa110dd5f94058643c69031bba9c81bec4a1ee752908c98ea0464c03550f73951)))
(br 96
(br 151
(k 6 8 0x1ae9e452382f03072f20f1138c9282f1d0125e8a474d01e6811d19e610319e8f3309c8782861034715)
(br 161
(k 7 9 0x86f01771a491a53d0145e472708e1203ceccc26633c0c1e25191504e1e1d8429e61feb0b3c0d34c714bda1387b80f6d08c1e8f8e321791c2452f68c2d7c70511c76cd24527da2292623c89fa87b8de45c13307)
(k 7 13 0x1284e3e32470640cb06ccc266c608f02ee11ddc5e160171c660e0f83e0a4725c398f2898266a563155d0044245349bc31dbc641c160f83ecf050658c57541f01ee33146934f751c52043ecf4480ccf448787d9858c1b3080a493d18eded730a38587a610bd140a0671d1c1c7507c1e7517a487a8917a28c70f474d09)))
(br 116
(br 202
(k 7 16 0x1b80454251398c318f2cf37124f24aee11986eaed0f7042a256b0041f54102ee4a072101ae88a47091901c3603808dd0c048d8bc0794808581227130c2d758a798ec270041c370246c06014f300577b43b09524075dcd01cd5dd0bc073b45c11d)
(k 7 11 0x23f2bb574190f70120a1d8e8091ded02457197504e0a248971381f94157419028d607290a4ae063abeb1e0e83b560a874144707b8250101ae8de2d701c2116ca5dc4f9a3a085360f63cc3652ee0d8544ad6358f40f10f07d5190c6360f00c190f0718c4707010d70e949e90ed74717e2ccf0148fae17d6c7734dc248d85f5717d6c3d29010b09c7))
(br 206
(br 111
(k 7 10 0x560f3148c88e120658c931d51064290798e926aa268644f1c4d079a84108e9d926aa139344ccc6b2b8bcc932a801025371d5eec1526864471304c74ac5d80e56589ce38a11d51215f30791904948120ca38743cc2b2a83cf4463058520f3190c2e51d0bc24210798c8989205a39ca3a2383cc65571c190658c132f8954420f31d515f)
(k 7 10 0x239b88e5a2291c649a0cc1c330c9b82104842660e0ae0f35f907fa1e6be326eee3a13404af9788e40928c8785e239381e681024668ef26e260c551154438ec612108c85231d8c2425095240f63190643a470f35f15))
(k 6 8 0x1351449029158a0cea818420f30dc421bc7f28a2a5ed1d06ec5290c78a1e60eb54ea052115)))))
(br 181
(br 96
(br 130
(k 6 9 0x16059faa38a61b03c5a9a07e8e0f31f0c7cd470798185a483e03008139fa927da279263783129a8a18200f6b18a81f07cc9a976030bcc7e619b1d24c251010b05)
(k 8 13 0x2cc704ccf34338b07c17260c28a9a028ad2813350580a13a283b7d80513516b400514fcc215a501c7e3f90ae384f31344e19c14505e260a661bf4197500d4c072f4502c138ad282c7f6992d507c1692268bd141505b314c4d52b181429a28141c610187cde167a01c7f23f0a90e878e0581c7f213514267e0382d0c63969a456b40384eac5a0b0c998c205a18071b1842c229f85536b40b02d3413059379409a693864cc6309b5c3202c6103450f7a53f547))
(br 116
(k 7 14 0x648aa6485ba88bda10cabaac924892056fb09faa298bd17b4d5249140b661b83a0b4f3d0161ee27f28164309e68365510c2cbe4e566bb7751eb40b06cdc3705a284f1c37058360b4500c0a2600c6ea6228c84c1b0085a79980a4900a362a011241b051123f4732461e505010bc5)
(br 146
(k 6 10 0xe605b48e68a228890b3d2251c040587411f1d7c33bb1b57074c73264c6ca4dc3989c5e1e262d88a019308e1e724488e0b1b224055c01294d)
(br 206
(k 7 11 0x1660602b5a33b104f5c13511d0b416134703a77269698ac60b05af20b0e866c577372cc9a3181e6178a069213864399f98644eee1389a2717878980ff04e643ec3157eb62cd60d966476287a6bc8c75521c4d193f903d016ff68e9b5a0051c7b4ac20c89a0b0ce382b14c48bc1e75b8a330345)
(br 66
(br 236
(k 6 9 0x8f1a4d745ad00a6e6922cd745d6a2b7d86922c7a940507f2068b5bda085248a051240aa2a502a1e13818dc4d21adb318c0a7903cc0b0503c5)
(br 226
(k 8 11 0x15018dc55374a2df7aa098df240b1bb243f5d502d99164d3c81e6060598ca79202d247ebaa0182e2862819582603554580b26a48c6056106e27afba6a98c16070289e265f28e6484e374906e922c40c2a0b6603ccf207981a482a0b8a0142609858dc5f30e0a8322713d70c62a02f140c77374947cd023dd27a3823c9e6ae06a60182603dd4709a52552f0aa0b2f90f34504c5562818541a8bc4f742b8184e2f138f05ed)
(k 5 8 0x3b5441301735ca438939ae54762e3849c70328eea7ea0ae5f23f5758f)))
(k 6 10 0x65b08e72e2879c8130f02742079dc7a3e6077600ce57c4315140c1c81c3ced031d18a06161b6b1e45530818878e01794eb1eae668c6454d0d724e6d6b1c7401b181c35135521))))))
(br 169
(br 116
(k 7 10 0x3dd14490031306577b4ea8b1e00c3d12d58e9aa5587ba48ab1d04c324a02aac2c250395a28059ed5826058fe7340b6d0506d611d1025e79138981a3d680d919bec1f2271d03a6e0b4909c5ded3a81f21913d5a283a0b00c4c018981cfcc13274733)
(br 96
(k 7 11 0x464a92470284a239140f5423ec49c478cec6cc76b96c47299a3b08610323fb40b0399a28e803330942f0b04b0e096b5b4256883e075f519a3fb43375034509c4a00b5a332f0b04e6605992273bad034713)
(br 206
(k 7 10 0x4e45114042521025611fd59821191cff4ccdc0951c8c398d8dec45412a285a37471302d560c35a30a887a663b62309bc55630865567ead1184bfe19065bc5575a334508c235884627613f56895649314ab612d02c8eb4bb02e447e627334703)
(k 7 11 0x55d6f684c0f9aa8848f6b2b81a283f098540d90836d609ab81d6a39aa1d0268a477111da6109fb14450d46c238799b877370389484e115cdc572710818e9aa10843ab621b86faa8e2a0184a0799b40d140f31dcab25213959227034713ad5f))))
(br 173
(k 6 10 0xe625384dc11929cc6e2a3583705b589d2e7a1b8c816970dc16d627336f06c9ea0589cfc1b1f398360f34b89c1d3937b9)
(br 179
(br 151
(k 7 12 0x7c43309da47332f05f55350323e274d0661ab0e58cb97198c929085e2708f729a0f8c29725190f0ba9a3a91c751d63cd4640c975365c089344e8e3b43e4b1271d1bc2f3a8ea8e22326603ccda710fcc32528eea55f4f56487b8aa57b915a8f43b6889a87fa059f988e32368bd121f2c94d6103)
(k 7 12 0x6401ab801ab83cd85b4edc105f55ed7100676008dc0666038946e0c86b470799381b087b84a178c233034d09c1c4474330046ee12ac276099b798e13b04cc44741fcbaa4c72438722b8a41e66e13889189ef2f5a1c89c0d8389d8489079bb41907fbacbe38138dab8721e6008940e271133b943))
(k 3 5 0x660e3a1511)))))))))))))

set_option maxHeartbeats 0 in
theorem closed1 : ClosedState (140 - 5) 279 (0x1040004500000000000000000000000000000000, 0x11000010000000000000000000000000000000) :=
  (br 160
(br 102
(br 194
(br 137
(k 3 4 0x47e3fb818994913)
(br 157
(k 7 10 0x4513b8a8b1384b43941351f1d29a26978544c20882764ecc979d2010abb8b10503c41f0ff07e54277d2451b07e838760fd598760fda328427179ca08fe1187e809b81e87da5c9b420d93c49151fb1625208da45b6604fa6643c413cf9e45ee770125)
(k 7 10 0x12592077c9492d05e292471329247c98d4d29849468a80d9d9ba99189e019f8062a0bc4a41904d2066a41a84494c9f8a899624907f80d97b9dcdc0dbfda7454ec079dc56654c146906cd2090bd76749143ec64f4878cc96877995307)))
(br 174
(k 7 13 0x254b3551ea1500684b1e9265aac92f14403831329ea7e760e3a0ffa63f9fa58929a097a41cb42d11c6a4a0b6cc49413a48a470137133d20e860a81777010363b23371625117355623a07882a5e760ea695)
(br 202
(k 7 10 0xa614c140f1189a352c5310c7ea2299180753011707e2600a1a08821b87f8b32089928a62e01effa260952e3443414d0b6153f1281346b8d6c7c134a87cca4992019d9338234c8db4991187b84f050149247352d08f1a13a8f1a969a1352c4d491326a4c8a8289817011b82a1b855b4491de086e158ace828231d0049d1517075383)
(br 206
(k 8 11 0x35c050c53231704a37430041712d991a483900a1a08821714c39130ff04d445307094394d8d4b0defce7386a1b886037f4e01c74011723da37e478060b80e8cfc8fc9c80fa9c8fc8ab1693dc7e57e5440ec3c6648603a580e46038c201d3dc8e3c0993e6649911a7ea8a788ad492acc9995102625192a20f3210f5c9e469ee3f343d2144b446e992e7e11e3534a6178942a26962308a648a333d25a0965e01175305c7fc9097aa2351266346497846c9033b1d0783)
(k 7 12 0x5882915b44922f18c228cc8721aa9fa9eebf227bd08fcf481f95b0fa8ac469ae269655813664b4c85627e8faa881fb20a7e0944d2a1ba189fa07ec8b62b2b97c82a485317468995b26496ae0a033a29ba4530eb68e92d3a44ca63541c752c7f1fd32352d0246a151306dc215274e99777530583)))))
(br 92
(br 180
(k 7 13 0xaa636251b8923987f934047310eed05370ea9ee2fc720fa8fc4721fe2343dd0ebea46a1dfd79c2587f83ea3f12ff3fad1b680d38198146c02a6204ee2b530963a020eef6f04c0b7b5cc73051240bb987f80a989b3314c09b6998a7da969a028ee0b9e89d4c271d07db)
(br 194
(br 167
(k 7 11 0xa71621fea56d0cd625286c2734b17f04ca9b98784fd6368d83e270b49236ff77600f00b0a9a283e4383d2401186bf5c4fe131610e4392b66939a7f47001a50785f30e07c4e720169cd3f8480f34b881e696d45973ac1e4a8d837399ea5443a652562411b1fb09db672779f85d5325424821167f2a69549019d)
(k 7 11 0x7c0f33498d11d92829a09d730ff451ba8b1b91a4a980803c6bc9fb6a60e0e69c1cd38f8e1a727047229b8497353a70104e6e129c26f4e6f1b05b5e0dd3d5e8e0f494368a22f759a93b68695))
(br 188
(br 117
(k 6 10 0xf4fa483933478d00f3e12d16240b9ba394e21e5cdc0e0a8695045ae97a8280a5283a58e645867821676e4b732ff2f50c12fb17fcbd5cc3fc5c0f22ca5458285ff3b99867162ee6374953)
(k 7 12 0x258273706e4e1feb08267b672096e6a6950a62e07a587886e2701f6c1488b4b0f53733923254254a6de1e29f5a581b1ba9bbc14fc1ba1a54434af282612a1cf826128dd0d2a8e22d2c6ea613ec03fc7ee5cbfceb39d1036db2f9c70bfc13ad3ecbe62c0d8dd4dde6607894531bd90549))
(k 6 9 0x5140147003bae349047db433503a54169c69611b54c2490173384026e01e3623bdb0753))))
(br 82
(br 114
(k 8 12 0x1c75c60e81d6d4b33429d5a653dc2b6d0583002494302e960b839b20aa73a1cedb2627b8fcf489a209b26e0710d341705c1c176d1140bb2a73a126641d23092239f92f905e61ea78be847ceda7386a0726cfc80fae8b4070091be8f20fe76d9be98b00a53c900e3a1582b684d0382e41374300207170fc58bb8782a9ce9980a13124991b33a8b77055304177351e43d7737430d46913218567753070411f434d75)
(br 120
(k 7 13 0x22c5a9efdb495870d724dfcc9ae3f234382494664016129c8c3dc1f953c38011f946640befd9754534a91c5a7b8238b0271fc5dfb280100536fe9db7a42340534178fc84d277d650173f56d25744209240ba23f205cfd49502e8f3a2c10cfd79c4af3e887bd38c719b64bf56e7409ca773530500aa6029575)
(br 98
(k 8 12 0xe607a35730e77d1ac3938289d8b105d44f3a5b42f34f78728c73c39ceebc23e3a62c2305d62236d27bc385ea51bb9e45ee73f0ba93a19b80b61cea0a6a4d0ea0b2a067487d3a53ded4015b60dd21b416dc874605c0b3a4f70a62edbcf0e25453b721d189f91f500c9a3e6bf1c6d42d0280b6e43a311edd492290e0287e91b0629a2b6f3e78ba9d2258a7d3a22fdb445115b5d42d5b93f6bf43e9a31d5d22982d53e9d111a1716c798e937436de70f701)
(k 6 11 0x2543c1782b981f43e64ea60a0f97670da81fb464e866e03c3edfe07e71c1f8dfe6f77d50f4c587e7d50c3af889273c93e1f3509f89526be8fda889273bc174d1fa301))))
(br 202
(br 94
(k 7 9 0x6fae8d06e87629e21a0802758063c0f00e692a1f264053c4264054c1b43a34903e2625839a7a9f82e39a48082a982cc7ed24dc050b904050e742986c5337050f80eb6d180a17530183)
(k 8 13 0x9fe0ea3e9ff260fc880f8091a7f3b360066ceb3e2540e564a94ca4298045c4f89e2521e226cad3e7e014b208a695499d00f0d93c4aeec4aa490495bf9f00c951b06c951fb0788958f25545253fca5d4b5738360f9b2540e564a83a0e5306de19a868e0081c7416a185a025896c560ea606e92861445c0105539d0028e4100ea75e0b6c4141f17e9a0292ea0f41c0e83f381d071f50530e83cdafe7c09814f41d072b83db))
(br 72
(br 98
(k 7 10 0x1b8943727014db61e0c5375053a4376d43730d4756886a5a07b944bf6d833ff08cea8308f447d6d1fb1f02e052700ab922c180aeb6e185aa9616e488c833a828d85323d78a629db86c8b1443dc618743e9d10dc4a22815cc95268f86e03fd4dcc3f6e3a4dc28f49d5cc3e8621c1ef0602915d45fa60a0c4575bf1b6d01)
(k 7 12 0x289d47752f480136c3a2c014abacf84aa488a2301d901ba7b8c8f6400a3b6c38dee9302d714f71f90055100401612ffd100a28cc80a120fcea80a7bc3826050f836860b4e6a64cb5534062fa406d4c1402008015305c78306e3e03c36e607f80a9202a606c228fd9388ada6e86957565))
(br 212
(br 52
(k 7 8 0x6c950f05bd295016f13d5120f0f4ac4d1d41e7f6c430ac6c054a8790ee93af593687749d44ee38d7e98b04fd283875f016539c1a8f9692a1e214c141382ca9f84e27a8fa8751f5eb10fd2179cea0c4575e701a7)
(k 7 10 0x1b1de7a52de3a809b99e958023e7b60053ae98b0866e1b00c38011f53e87cdd5941f51cc065621a543e1dc7e21ee1f321cea4190c3dc7d4079c0f9b80c872888aea02fb4e14c10656a61e0ede74907da0fc1c3ea52578f99c25107e0f0657b610c46a694c071ce98b659b))
(k 8 12 0x513f9912a7e46de658be95787789f602de5210d245301650fc0ba98de5203db3a00f3ede0a60fc6831344d5b0867a573a01c3c4d5b01cac26808a60f3eebb609841a7aa98287c09c130e36860732752828b54c2d4d01650033a3f88d4d0dcead812a1e57c75e8314c0fd7c6d6c1f8d92a1e573ade14c434d9d0047cc0710c0f3a0f47e0f0657b6254414680f1a0c130f8a60a0da180553019d659bd9)))))))
(br 151
(br 167
(br 113
(k 6 9 0x328fe6221194173105c4a427fe0f86e253b83733a53d09485245b0060f77db0418b9e9b97e7f0f652b4413aa0c4ebaa0cadfc419b8b909c8820f0185677ef3f)
(br 121
(k 8 12 0x17dc3e622106726e1074e721ee60e1431657dce69c106bef4e721e13a70c2d39cf587211b32bee1e223e0e6394f5991b9321eef3f0593f13b1641c38a27f75364a225905d4460fac1c29cd380f9a167d5645f70f9df89da701e419d076ff06bee1f30fb4e5b9a45c679789a6941f110675fe14e4440c8102e274e5fe040897d87d47f1fe14e69c0c2fb082377f4cc08224e8a25b8539a71f284223f2521)
(br 125
(k 7 13 0x248dc7a3f210ee4209739e1a7371f13dcc1fac8824907fe5ea0491cc3c241751fe0ce441bb8e90b3f9c8fe7e4221ce420cb914bec392290e817ff114bed1c390e6cd3c870a27f398395110310a114830ae975393a5241cbb8960c610a2130a085d4a3d201c188ed8560b0fd80b7fd6b9ff8613d490163fed31e88902a53f31)
(k 7 11 0x12919169d49370461201d2872a51245cdc33d64442ccba492b480bcf00f0fdc0cc87a4c93c1e5f616de0094188c0bf83ea20c923fe079f97d89d8721cbd41e8339a708e22491e89267ba94f0672409f85810888fc244749770395))))
(br 137
(k 7 10 0x18481f095d01f23f806761e23f879b732127e11403093b1bdb7330622804bfbf98f69e67e1f8eb0b1f1fc1cf48581ba8a73137b6c0b2fc734e07069e0a8bc0fcc82cf497378545f3a29c163e1202d4e771f350b20fd87fd384fb6cbb9d906199f993cc6e8793d1c1ff350b0349)
(br 157
(k 7 11 0x279140952c1299a084a730b1cc411f178c4dd26745909484135a446510dc399c85a4db9e8a209485d4d14131cc7d1499d0b292168383d5ba5d245a6e1251816f09c8f84408ac82d20a68821673b66885ada62568b4a20d2a23f38e8513c425a7752135e9)
(br 147
(k 8 13 0x106063aa0c94831ba382107ce5d439870858f8300642ea77d22c8a4660916433833d81a48920240497b9ea49f85b8b8828f0a124247bd3b60b92c1fe903a879c9063e828e042721e108ff8832967412c24b0961e5f7470729fa3d90dbc080f5ba38f47d240d3410a38db392c88424478d1748508e0642db08e0622ea07f390339b091e0d0473070b08ffadce41f996e5f67222699dc840db6199453ae9314935)
(br 127
(k 6 11 0x749160c3a44494f2d25280340bf8954a9e6907f37f2b05afe6ee125e088291e92908a8fe770fe612088b51447a29fce0c25e9db00cee34929083f995c18fe6e92d3135)
(br 177
(k 7 10 0x2117828c454492d27a022bee1e294cca4204e4444097dc92734e062de14634f14a8ed24b8e49da5493d2348229c7c3fb29294825493d1244a173f81908a83e2d208833d013b6031f1f110a23691bcc4e8f80ce63442baa0a38078f9981e1ed061e667a7585e1e2503c7e742774423512103494d)
(k 7 11 0xf76c3d250d24147034d07d47a105068e094cd240c543d12833048d27bb61b6dea7ff39124f40d34211fcc82698520c931a3497403bf72049a01d3c2884e4541a8485c01843322a26484d4db4d7f30062a17a640feecc440d342500ddc10f487c65c4d093549012909a968de0a88818a7a3374f0373db729cde110301fe51179d1629e6a078226a4d0969591f)))))))
(br 157
(br 174
(br 102
(br 208
(k 7 13 0x2e40a01f4c8f50b7a5dc157f3ff0dc251d4cdb60b0046e253ff0046e255fd7704abfa4e460b74c2514cb5dd348107cc01a151ba8162db30ad427e20f994f46bfa02c3c4ee2908a7d8b1071b802163ea3fe004dc11943d20217b92859e8678fe3fe021614c0a0215978387917b809b81f94dbff946dea0a57c010788fcafc83f6518893602dfe0289a8ee9a11f5b)
(br 196
(k 6 7 0x2d004233a094443b011d047122f1c7b2768a4aa8495110ec045a0a002161d8d4b6e42f0088d143701ced2a2d0575)
(k 8 13 0x27016ea1e207b808b43311143d2cd1c7b30a0a9639a663a5d50a333f5bf08e1b82c23c329cfd7a42326b882b9aea6c8010b1bbac282375016074fe313f34cc7d40b27b8034ee31d774757103b751fb0894e029b03c4027e3b2249d402bab8802492fa8af8ccd6c0108fc65a428cc29a26745388f487b85a42e094e5f5d8ac478efc719683e2d0bd247ec070f117fb25fe080802cfef66742be3115b01ff010b1b8a62f071248111254fbd1)))
(br 92
(br 196
(k 6 10 0xc4b402ce8097f83e118d90217bdb86e46634213804258104a3114a798b63d40709d3cc5a0f82c06dc8510b3ba246221da74b60b54d3a05b70ddb67f92375)
(k 7 12 0xdd1d5b53ec3ea08ca7756d29f75f4718fa871237d29d6c53bab8d3dc0776e0214e021637237d6d85081cd4fb19a623ea1d5c41d05a755ff7f14088e71236d0019311e37d005c13ab89d7c6b666235b41ee2fa83de749d2ff09c6ddb38c6d9d314fb0ee4602c69245f80cee097666c884b26128e353017d0412f570938c45f01bf11d1))
(br 202
(k 8 12 0x9326f0449e30a35b144a46c925d8a43c449d18a405bc4dbc8993d2b1e43a8fbe84751147066c51145b451c11fcb711a88471f7d754f1292fd6f6c1d40a66a4a7bbf885a1d0286e0b4724db8398587888e5a058dd260428d44feea1b81451536d2331047290a4999375510168fc617a92262738372652da24df447e366812a646c627fe29005c18b0167b9b221880f3f26f9351a307ccd3fb0923f76128e3471f93bf11)
(br 72
(k 8 11 0xdd01fb8208f1c283e06d6dbc1b08c069c008f8882d4d1ccd40e62a20222d473a9fa80113888034e317d29c00d3df8027ea0069df61409f63652de07ec6c4cf48e62a059180d385e240ba5cce9008b5343985919885fa26a642f147cd0bf4fb4e0d8c64c4545b407d42d511b09c3e119d205857301a702f70b1680885bf2508e2a2296c047c2503938884635db40108f4c2842987a4049213f584b78c11b985a9a35039d2239a892e9730b5131d1)
(br 62
(k 6 10 0x79730ffa23e001515bd96f094da1e958fe23a883eba253b642877237f07f0b0f11686e0b23510fb0a016ee46fe3f885b020e617963db70dc47248591a8ec83ba9b98ee6e07d131)
(k 7 11 0x290fe4f7145d4a76c230788b429be80d38891eed83ec4c993a08e2614237f91311fc0da083b04bf80af8738bde77440b0541dfe4c44371046c089a8fae6373110b6e231fc547f5b01a70e6399e8fa1693d6ec2301dfc01859189310c41b9ccc4b408cbddc27d3101a708c473e87b8b13f50bc5fd5d50a07db7c20fcc893353109eb2603a21288a3e271bcc5a3b077f116dbf))))))
(br 188
(br 173
(br 123
(k 7 11 0x1d4e6c40558b7982175b3084fa10ad808c5441702c2e296c42f3fa7a29415625b8bb98b102f080a17011897887a87208219f01189199800d3802421ee10494b30b0b8634a66128142e13cbc3e881ed997a813dfbb2f08420231c7)
(k 7 12 0x1b0520897414d104021b0c4a70135104a50b8093e5d258056a99a08da9b984101082021b352503fb60ff8c4d41454f541ea98b87c28a98420bc43fc535179b316fd247166f2a62e3fe021e86c0db7e8ff9669f07d98fd20cca362ea07f86dbf43c40c4bdecc1ecf8bdb80c4bdc3c47b660d8b8310f11e86f554dcc00c680157044ce94639d4a4470151250b))
(br 171
(br 232
(k 7 10 0xda9b98942a0d47c0e07b8255d87573641517e3fe4a350f7210ec25b7029988873650ec442f71d9ce9c310f863db3614e1403ad87b909da07fc383dc8707ba7d81ee3ec3888ed6ff1dade9f606e1eff055c0fb178ec3b4c828e60b5333010fa4e3fa5cd41f49c36aedb02eb60f72125cb739e5fb69cdc1116c3fab96f853e11db07bd)
(k 8 11 0x1732688c013a93446420042c0069db672e64d14c8f644d0c5cc4d0a918eb7301f5b21750dc9a1523390d44a05112fc231f51d4b73b7d2641407fd7fc46161889c36e6a6022647c170daff88c1b759c21bdb73bd330ae21750ea423a998db10ad9227d31d90104e5ee0f81cec0709198238b3a8cd5c0521111b2027500e37d90504e6e53b9a99c81b09138112704a5cd45b87f8572710cb9b8751b6d8451b1107bd7f))
(br 167
(k 8 13 0x37778c721e91745119cfe94aff6206cdd2a4601f6c0721778462f305f3fa150482a4613ae97a83e3f9394eebc26e726d88422a65b60e36086cc22d3c3b84def42799a4b11b1f07c4e6903e2a360e0d928883e25c7c253f925cefa4120d98514a761a98993b3984e974c8482a2e30a283810bab1c8763cbf482f23bb8545c0f938ed06cbfe44ed379e98de63f2e1217b85ee1f63e8482fb377453701)
(br 168
(k 7 11 0x2140e48db405889d5671c1838e87011702511c723d1e906b1a6d8d49470bf846026e36c6a119287884a221e42e971ff017a51ff08dbf4a534616de243c8ff9f494042d1c75b98424a08634d4110476c1cb137bd)
(k 7 10 0x3985878a893237bd01699470105e0e004d6241de389a07b71f1283e25094d6f426c48951d2c05e7f279a512cd404b1599ba2815008b82f078ea8626ae67482201170028a6a4a095145385ce57b0e3114a25450245c04dc178b9aa17e9036220dde8362f01450769)))))
(br 176
(br 102
(br 194
(k 7 10 0x7ea05c3388110fd0050fd3f5bf0d5720382c4a523eb5a01c6e0b5b2fc3ea1fb8e5f84a3ea5086a124be6e4523ea9e202cf499128281625290ed324d05896e47e400858166e25a78f0e24f7a10bfa5ba30d47d69c12859a4b92d264147e45b17893405232f951)
(k 7 12 0x2327ba89645b1c572396bf53f44da7ea7ba88fc806a3e2511bf590fd016022505101144942cf447b1ec40b6105362a26a1ee1a86a1a814ec026cce2161fa02a7980a0d6fc3f7040409072826a06a1fb8e0aba02b5c090dc143f48c2cc044a16690947fa0fb055185))
(br 192
(br 88
(k 6 9 0x4590b8228f1dd41f214ea291b1d5ce2f30bcca4069c02c04bcdbc1f1eed80b3c809bdb63780b35011f11)
(k 7 10 0x3fc92360045c7c4eca09c1ca331c049413404e427d690e17e80e3d18f8881386cad6380d1b28721b0e1ada301a70044e43872023e237e27e5945194bce7ea03802a32506a29a31f9f91117216ae46c5cd180b2802d180d380e1a9289ce14ca1c35011f11bfd1005015f80297e8e77e03cf4e6f173320a9263d25290b44f0703e723d0b01016022712639011fbf118f))
(br 212
(k 8 11 0x2d9903f32a2016022dd11aa0b1ff39a8c38165111c286e0b10e2eba5101fb1685230ba568162585237d713d1ce3bd19aa2d7d0105a73b6016fa022d310010dea851c7b107058361c8f96889a86e4c80223850a7010b874f0511f1118846089dc5851b9a88445131872db90177fbd5598376208cc82dd12643d0e5cf55461c0ec06cd3225c061e140065e3c2f1990733b01850dc150d9d92a1bd7238b05)
(br 82
(k 8 12 0x5a6a3881616919cdf42411899db29b703e5ab1350f7005dcc2405947da70fa3e2205a6416b98486b62a30e07e8c523ed38351f111f51e16a8edba88b386d40fbedd9b8a10fce38268fbeda83e520270811bedd9385eae62e79c38c7eae63ea0d48b05857db501a701fe87e42de4351f0111017722b4a30e3987e2c17ac0b0410587bb0816ea2082c7eb0a6a03f614038b63ca3161214614518b05db4f7)
(k 7 10 0x2cc86246a24c87731238b03c4651f4c406142902d372e4047c42dc90e85051b65046e6270ffc2dbf1b08c1ee0b51c7361872e451058501a700b1b91c58fa5cdfc38c101852e46a26d940f17d9f937a898816039488701c170a03720966403ccc5802618713e14142d3080ba7853511a3)))))
(br 190
(br 167
(k 8 12 0x22c2f8223ced6209c1fa73725c84970c27b17b672ea778db189e86c0dc385ee623f621cf42f5439049ce4dc8c20ac47c1f1049c151b0706cb1352511036d383e514d40fb4582f0d87ca285dc3234445c1c171dd14820b9148229fb582bfa1f61883e310ec1fb6aca1a95e9c571f6d457a718b6e3eca76dafec5877453045e5cdc0405d620bac4441c6c08838080dbfab962b51fd5dc21c21f7621b5f61d3e9c012137bd)
(br 152
(k 6 9 0x1171a8f9d6e62e45cb135250240bdc86973091b09c450b8d88838ab07ed8822f74e2d2ae4f452ac0dd3dc97366011737)
(br 179
(k 7 10 0x71291a41352c572ab3886a1a8884e73179ca0a3410c7956da71697506f721b894b94fd72e4ed1a460d7170594db82e0b1fc1c2421c2d3d1a69b90e6822093d1a1f21cd3d51225a73501)
(k 8 11 0x119445c1281d3c0111a0ea818c6a5816b14f01139d919a0ba80bb10b80205436466e08f546aeb8edd5cd054c0b92dcc4f1cd2c2e0a6e6160d8ba88788335c89e13a59a8241c259043ec4b6d251101c03c6a5826a8998245c041883b36d8858ab17537303d0b0fb12db4945ca0956b91737231d0173d5c8d49407e91809011737043db808027a10f120225b94f0e4011edb82401719d4d43f42c2599ae46a098d47))))
(br 194
(k 7 12 0xd906a168e189fd47ea0a00a92461a8237fb05b10f40a02cd40b7e1a86e0a3ea06f3111f6d0223e31a35e8371f6d9cbea3d680fa9f5feec4029186b62938e5881cdb8d42d1c2f49e6ff76247057f)
(k 8 12 0x1240b471f52f4235e8111f18eca3bed69623e91af4b149c70b1c7498f02316044171c0b9271efced0d5244905d10220088422120a0282316931eb2048da460dc310d412021716058b70b01ed4704658ace380108d2ec8026391b682109ed05024011712c6d9ba3c582bdb5386e43db7afe0046e2e0383b65f64115901055e848461cc2c1733414dc25247f0b8943f8288cdc310d47f09010b4787))))))
(br 163
(br 147
(br 117
(br 185
(k 7 11 0x3a8d13b05c034f2d3345ebb56d4425ec4f00ade7ce279d8173308da24fb91d414e427ec9444f716e84c28235183214173302e055b1ba5bd12688dbcf9c413b2141f4480d34030b8660a5e2448061e2466e85c1fa0ffa0e89c81e2365d40badee879b24d05c0a5e2230f9099d)
(k 8 12 0x2be644487c75424d511a0c6ef28673f3a9205a6a124c8a3064786ab6f64fcea480be4883651cc1f542404bdabcde4eb2a487887f83e264142407fee473057b27cea16d4a5f60b3a92ba03c7542247e6238e4cb98285b39d7a0cd49d00c0f1ff3537405bd4180a0316d7a760416b98423fe3981878a4b08af23def257a0cc19cff29d5ed069242a0c9701bd82a780fb13c2614066e73e0ff9da489fe5029b53dec1f87d83cafc471c9e07062f8e7021f80a3b215baf1d))
(br 125
(k 7 11 0xf10f730d9494290b0672052fb7abf0a2962083ff0f4b9d2151e11d343fea30672223844bc73ff08fa612e744783394d21031d45111dd614510728eea2387fed33981eb6977a6385b3e8799a4ce81f2c908546bf6c5f8962fc3cbc4474d8fd2be9861af2487fd0f953946a3063fe41924490f17331)
(k 7 10 0xcaf419b85e217b91b1c9457ed80dcc0308e12af019b811b91c23fe065ebe928eb018e90692e69e01e28e13a228e11e75247caf2489d7d4779db1c2194243c7547092c2d0bb543c43caf167033a6292e612c9ef216e72963e7092c834f4903f4f6830ea1fb5a01fa721fba01e723e794147034d)))
(br 133
(br 152
(br 102
(k 7 11 0x5dda33c7e43eaed025d54400cbd24e12798beeca978f3a00c7d46ae385fa1ee17e8063eaeb1f062742f5bc73749617d12adaed50d52cb91a80d24016bb846a12a2f641b3c25292243e1203c7c4a6a5089e5fa4fb12d44ad1f50385)
(k 8 11 0x25124494b7328c4a0a89296e65199e5627d9497b28b5270c77d9d12ee489091f0517b07e142428df881f85b59da7010fa24e8856a2f667a4439ab0fc283ea1d79e3e0c0c1a81fafa2a1f52c9c7d226e43ddc85d974cb1e7489091f0100506429d425878043ac7c1d7b9ff8535a418122a418e9069f9e0622678017308e4e73136ca5e1e120ccaebee1782f0109cf0224efb3a33c3c01111ec8985a703eb))
(br 117
(br 202
(k 8 12 0x146419c8889d392d90847851248ef6751ffc733aca17a81e2e2d1dc9d65250440d3ec2767c3c4e9f43f6c6228c3c7d0a8fb289fbf0fee3e8939110951203216f10960184c28210383044435e4196692179748e820fb1225654b9dd92bc0be4b55746abda790a1dc1842f63a0ec5ef617cea485b4119e6827601975bcd1c7fc40a7c8f3a1067744cf276e6fcb60f847270ca41471f9d7d57)
(k 7 11 0x248417d47214921aadaf69e0fdb90b45d2dc484804b55bccd55d0f1278922b5e1253cdd20a3883a7108e8190a7b0c74f7bb931cea7b11366448884fb31f85090061263acc5c6eba81e5e9211c76edd1419d0117d6d108da1f50856e1411b688544449ffdbcc5ba35f920fa2444895948912a79ce87f9a3af0944789b911c8541034b))
(k 7 11 0x1947d11150f13c1ffce444540cdb0a8ee4a3743941471ed063a064213bb61e2513a92e624a2465250c506449ff8728206425c8c4208fd93d76c0a8bdc7ec03f5f76c5e20e9c54e4274e76c393506a8e1f115110f008879c87d397f93ff0114fb3941031f4b)))
(br 127
(br 161
(br 180
(k 6 9 0x8505e2da07bb64fd411044427eb8f7e328032f02908210f10c4421f611a584206663ea3c862ca00872bf03118f0c4019c8884e0948cffc031ff2151)
(k 7 11 0x8c3fc00dc824471c211e45b210113c215b3f0996d330854446bc7917e5bdb3f0059432808467e6216dbf4512d87b84b512de980223bf2104e4f5b11b52c825e84e460608c3ec5984abc2e762e8284b57afaa2db40446142f18842313702221235e8187e3109f720515c25948101412ca0287edabe738ec133e220ff93c146e67c0a465b21017b))
(k 7 9 0x2bd2c9e4a128a831650fe65625212f0f6960fc44424aa508af683993513c3a87e8952c31708271169019a825e1348dc1488818a95e2bc129f021ed3c709f8852c9442a752c5c4f2746510ba80a75854b0fd0163))
(br 155
(k 8 11 0x109c20fa7bd14f725782e13920b9989e0a02078fc12a9dd47c129396c3ff3f2112470d8925843d81a78062d9cc3d2c14013c207a5ceed8854f2d90de804f087f8663a42abc1d7b4f0fd461fa79a5809a8730f0186e0f00c1e9607918f86e2cdc34e060fc8ce65b0fbd03a0fd4b10b7a1d43f52d3cb60fc3c0646420495e448966c8482c589d57ec9dd3896024fc06f6af1d032e3ce8056575224ea05854b136468e1fa0cdec1f8cd6ce70a238c7654b9d170115)
(k 5 6 0x5b0ffbd932661d6bc998315c0fad90bda582510bd8212583bd)))))
(br 169
(br 147
(br 190
(br 152
(k 7 10 0x790127e9bd61c392361e9128129792502e17e5ef4629a71b1954e3ccff5b9821c92fc3eb4e1e87f723082a396e5b1e61d143c976dc0a2e2288f660389a633f3b1ccc60a12020bcd06408fb22023e948899207e8b9083e9eec87b6e268ff97e1f51ba703)
(br 61
(br 117
(k 7 15 0xe2533c3e0a0ce3d453238b874aee1828a6472bc61b7e907c147e74408f5c76424395e76da3a4a6478711c3a9b57fd1ea1745279eb81b07129dbfd84764ade1cc9239728a4f3d70837277a27fa0ec840297d8f9c64091c3e4051708e6dd77b03ebb257a73f630c60258e257fc9e6174d0625220c1fa0bb2564e4440fa91e41ec84774c3e8966dce69c36ba45d4e7b2103)
(k 7 10 0x3f094d01dbc0f817af18c8e127e9a1e86c1f6cdb1e4c4dc3f00fb23cb3d0f572f214623723d1b2500a472799f84139750e3c6b71e49bae2c8c4eca71cc3918539df481cd39da294e3b058303))
(br 74
(k 8 13 0x9a41033907c12888dae80e3128422361ea8422089c819184a1c81c185288bac6f2be8a7d9c236c7aa1dd238f6418ebac4335cc3b6bfa8ebe118e8df9b66f7580c7d4179b7ad8066d9798061f2018bbadfcfc07e8883f112b9bf4417759da129fd0dbae8707ebfa83b61c1fb82be65c80e7f746fc3274c3fe62759fa9c7d42f70881f1fb7866233fa718b3da12b60455cb2327b764579d95fae18bae1db5fc18cbec7c08b68dbb2624d80fd1139037d01)
(br 217
(br 117
(k 7 10 0x470d9e3471c63a71a383f922cdbf487e83a0eb694c6d08d67c68e0e744b26de9870748a1148db41fdcabd4c1738f646d234738d666491992bbd20480caf0480e9c03c975d701f36e5b81846831e7a6e4319f81e263070cc0720ec8184853f1ad9b26d7daf3b)
(br 103
(k 7 11 0x1c9ce3da9cac07c9ee7e863c6d38cda4636c3ba417b959727202ae67f443338ceae9092c4144db98fbf04a5ee6dcf8ca75a9bc9bc6f0d818fa9b6eb26dbd6c111733e04a394c0a7e63687c8daf6eb7f)
(k 7 10 0xca21007961b0dce603129e9187929578a67a015ccdf063c87973a7017add47ec1b8f83e797307da703ba8a77923033927c0ffb981d4cb904f48253980c760c070bdcdc1da9962cb1d731e4943b03230c42501e482501ebac7ac29b9894074eea1e21347c0e1f5e494bf0bd48441390311)))
(br 48
(br 256
(k 6 9 0x1e9b0d0658b0da683162ae33751fb1c666015cc6eae7e07ea1cd119b675c0476808cc4d5711)
(k 8 11 0x137ac1fa681f6c1febc9b83ca98740a3f65387ddb793903a04a98147d4fe7ee631934748145dd60fad39fa9d6597f1c63314fc7b2c6fa172051ffc9017acaf028b8391f5a70bff0e08d4c8e1cf4eb972e93b7dd10101d3ddb1e40c1fbc9b8d31d075e4bf6180a3fd3537307fb62998dcce907d1c0d3474e18b2e93f50723e1134c7d4c129f8ca7e9bfd10e4edd92cbf8717501c1d9706f5113903e30b739d1e97d017fb))
(br 243
(br 22
(k 7 12 0x328841b3780c8c1f1e40ce473019c27080f4ce1018ca0729bc97ab7e89a5307d5e70c3e7e17b86553f0806e12f500f4dbf4e105e7960fa948eac9238ef85fdce13c80cbd410a9f86ff0c2f77080c7c040308e069a28c6c297925143c20f9a843fb392f51943ff461ffce47ff29e70ed29592f30111)
(k 7 11 0x19639a9934038788ae03cd9fbc9c279019ae7a0226902533d28dc2360d8fce16b9e80c06fc9b1e402ae0fc0406721cd4c034d11cba025ea2993473cf8bdcb902abf8406037f860147e6e074a67e0573172051b25025c25397b8080f4c0e7a48ef201a69c203011f00c1e4a76c39034d1e494570bd45e6e7bf07fa5e61eae4065ea5c80f9ce41fa30111))
(k 7 11 0x3f601878936573f21c0917b9e407ae0229812364d14f0ed701bf26c055726c05572f51620a33bfc31b21fa008fe1c2380764ba0bddb48c4731915d75f4c830a4ca1e20126cfc7c0307e826dfec9c6660748d6edb625195c664095eb9236dd711)))))))
(br 174
(k 8 11 0x162237d6d0f702fb110bee9db453b6d18a77166ab86d749d27eb7e29c04063ea07e4e202b642ea03874918392407610f70bec47494b8536107e3d116c011b57e06224b81cbf21f3311d45ff0f9f189981118ed62dbb64b8240e3351cea66848a60e7fe0fa801e35b0ff213305fbf2b8086d5ddf818ae6d23d56e5f66c849620fd07311b46d1d02ed83a051edd409096c423049df283b0918c3a0e7fe12874c6050ff217f)
(br 186
(br 217
(k 7 11 0x301473290eb9a59b3b108c2508c0dfec1fc84b2eb660940aeb3211ccc470901f5d13f8431f3e23914beee4075cc731c03094065f60080c263c8400d68b3098f59017447d52859f2cf94c0fb4d82c79c6b666920d99a7f017455c4797205d11f50169453dc814bedb4cd3387)
(br 61
(k 6 8 0x9266128c6020a084a50e0103094330280852074a019bc00d7203ae220e01dbc83438181d2291c6305d70109)
(br 230
(k 7 12 0xc0a03ae19c380858c140421034903eca0080c4425018048403588670efe21d42da3da33ea03ae19c397dcb8fe092031e7f2119b0e194431e9266124c747aff80ac84836733780c086fc530e98c475c041c239980629d9a64470280eb8e6010da028e344da020b0e15f4414888118f653349a5)
(k 8 13 0x25c97b90e6268097cb455c0700c0587a56d27c01dd806019f1111e0a0252734daca663680307164011480db696dc110a4045968cb8291b00c06941426e88d11107b9334fe0a6b4fe02852eb1eb21213cc143284414018f9a3e68926ba394f8c02d2b69980080ca414c1369980094a6c14d1b911cce5c3f008b9010188838010519452674a669fc3ac7908032900ac849cd33099f57fb0ca11330871b2d15cfc0711d1b5))))
(br 180
(br 196
(k 6 8 0x946e0103b2b031289a1dd0809081fe8679276020cc3945109d818880ffed13642b9d900e42b93331)
(k 8 11 0x3106139031101c1207206227eb7e018065f2009bc061f2171f501747a9276e062231182121720622213f5bf06d1b651884a01211f53303e421089f983a8184d38ea3ad88db0e0225f27e61b80c3e400dd65c0309a77fbbf914e061b8040fe4bfeea920612188c93b11073ff04a0121004649d818880300406eb2e21c04e6134f7a21c3e4b11d52431873f303fe02250923c9d8ff81e48065fd0060187b905eee6250197e84a3cb98ea87031f5a70ff8f))
(br 176
(br 198
(k 6 8 0x1c9b4b2538a4a729dd65f27259ad047019729efc07fa48b4315380d18deb2047b701a739d1)
(k 8 12 0x3e4e21fa462e44584099900edb1280ce56485c044564731c884b21187d716116524f4082bfe7139230a7d13910b08220880b8088a7de8ac81836ce74646ac3dc310246ceb0e31f4e388db019ff8923b27988a0fd1dd587fd68ab3b03ff5e3cbe4e40fa87e8539fadf94e3ea0047e401a75bad3adca1c44fd0ffc9728fc81f9d72f90127fe00f5c3fe9e3c8472d69ca2feb69cfd438e482fd5f9fad385dd7e58f5975))
(br 194
(k 7 11 0x7203839eb3f5bf00792eb1f51b546bd36c0672fa2291c10dc817d8e40d1cfd6fceb071450e2728e074e3ea11db4004c5b68c2d42207b200d1ce25f2722c47c077afb5a01ac4539f40d142555872590347a512c4523b9431284840dc45ea58e28f6e1884a0121b97f)
(k 7 11 0x17e222c63fb418912423ea007128ab117b12131e00444d9317dc708e22c7f684981116271d6408cb3ca0e915b4e107612037b8e1b33662024fc0901210a5470336424445094812420182446f7b5fc2e5248cab5c8b2bd29ce40d14009484a013d006e452b69657a3469ce40d1c27b9c8651b11f4e0211e074eeb39d91248eb229c0406136247e03ebbd0987)))))))
(br 127
(br 159
(k 8 12 0x128ca36085d5a206c143e21d3307c45731162da22178ecc2b1217faf0fcc0dc79ff24148d836ca0fe766a237a128022f7f0fcd92360a0fa80d87d80c7d4cc0db28198186c3e592231e00d7dd721d908c9652f7f1d831fd9205cfeda61630673e0086db4212f1d06c6a06e6402c2334cc07c44d5b61c15ec590e617010c4316505c84bf5cc70b2bea4f1d18718f3210ba81ee27dafc355bad593be9)
(br 161
(br 117
(k 8 11 0x5f96cfc7a33c9c7eae1f88a23319ccf76c18c13239e118f98a463573112e0a6bafcd66121eee40a229ccc61203f5fcf604c397f97a81fae91ffc72598483f7ff1c8c612dfb0b221ccf47bb918c243fd943fb87f8c66107d4fe2bc7e56cec3dc3185f5c2f6101e21fe0f73bbf0c617d705cecbd4841710a2e20c19d9c28be79d87e0fd205841b6f50762f9e4603fecf0f93505ee76a1f3c145d141af482e353b4107bd707eb6817853b6311)
(k 7 12 0xe61884e2f214101fb234193823419390841cfb84f76c626e0160c4621596f431c3041333f0410fb33831320965bd0248cbd43108c843dc36882667e235ec882a2092888d83f057067bb61f9883f87fc1908c6450d41ab6a288c1febc9dd883545214f6c623ec9cf2464087d5f7350e5e4eecc108ce0c46bd411103))
(br 155
(k 7 13 0x3350a8089a8183d888187684abcf622049880c0bf831351382ebd882028117f7509d71dc080cc8204440c5437019386bc2db840ebbd8770a0a165870a7b330fe775e022e0ec846b939c240ae90a827e024a3a8ea8a104520611896ea422a5e88c429fc45d49c3a90875451d52c44d47f22822064387f2175b91a82221af010fd)
(k 6 9 0x3e92d9637055f0ed8234b312b7f20cd20ff5e4733d0ec7a5983e21f39e662582873616b8eebc045c029388a2c80bafd21998405d77b010da337b31a5))))
(br 137
(k 7 10 0x14e046eb4efe74802836d1d0241b4454f0e75390449c3f40bed9f02fe0463fe27111e8e8ad0e53cc7ec248ecffcff427214e73e9c13ceacd72147c48dfc4b91cc827981d580387231d05942c087c8db7f42979856fe60fd87fecf03a73b3f05)
(br 149
(br 123
(k 6 9 0x1dcf0a37093d384e1b5707436420a02705a78303a4206cb12705a785bd1eca73529ebca70d127a71f93194a1b970501)
(k 8 12 0x4fae2e022f5040a0ec2322d2ae97e6176fcd140887c81117b3cf092ba3deb8fdcb92c851a2667fa19cb86a96823dabc1c965fe9c35dec143baf1763013f1b6311fb063aa3fcb0a46c295c5568a42a0c5cf40ff1d86c14cb08307b605c0b0602c28dde8854102882051d17e82051b0920b4a1e8f6830f4530a661fdf0c920a13a16bc5c590d5728a57a15047b42abc5c07ef0dfdcb34905a70173))
(br 133
(br 117
(k 7 12 0x1663a5794e110ff4e11cf34818b8273987f30b999f8722319818ea0849731ec7bcf331cc24049fa24e75e0e76e7fa720cb22320b3c442320b3c840cb444a39ec0f8bc28f62dc2836c28b8276d7bcf3308c1fa3c2833971b615eee41c6b4fe1d9b6148c168ec84cebc16d381f1d51f0d71dbfc7a8bb9223d616f41f1099966246cc78d7d97f5e8ae3dbf998cacf593f0963)
(k 6 8 0x153f0fcb92725082720646422e4064607ddb23cb631f07c2741a14940b5cc27ac41968d873b120c5c33ce54e21832d03bd))
(br 155
(br 121
(k 8 12 0x3022067a1384387e9c8708bd4e5030b4e077a07e807e9c888734e061640b4e6e3e039093f13b2839030155e429aefee127e22044ca4e07d941cbf88c28b84288818467e3a067db9c81889943f4873a9ec0fd5916e2f5f5d48e1fa07d4fbb20e40edcee140919e22b211e1443c284de82c9dc29721fa72ff4e020037f56ba87e8f669166f65c1d53894471fdd43f49c7f1d848223f07d0202259043a87e806893b013ff095a401d981fae207e92c2e0901bd8521)
(k 7 12 0x870fd42de9e8490511c23d3c2de9380c6161c1fa4391c2f5b719cf8f7c27a3d8855d17050a77db72dd79121edfc14b21d090107c4250c4fc1f9081a585a539b842060a2152c137a1ecfc0124181113f990f6663a1f92845974287e80375164ec3fcabdd667c3b05a70135))
(k 7 9 0x421c8bec440ff487c52c1106d5c1f9d8dc840d848beca739528f8294e19bd822a7e906c09018f94ee69207c447c46ad7875c929403ad59e914f2f067602012fe2208810bf95cb83a1b0983bd)))))))
(br 175
(br 147
(br 117
(br 185
(k 7 12 0x153aaf2756c9d2300d340bee75dc0f97d83c47fc02c2805d19d6f3e700181744663e30a09a0607e9ee8f48874587e9048b1e4427733499d390cc7b030c211a8bbd7968669d1caed5b17883ff17d9dd6c7a6499b163ffa20c21e22fe0ab20b56449dd2241e207c8676e926e8cc0f512ff3d03cee1458cf228c09f978859ad334cc49514d1ec0fd2f91eef4661da510f11597f09)
(br 173
(k 8 11 0x1dc7e5ee1f9de040f03fe061143ecc79f1093f3f361144660ff8194a3987f93fa0ff30bbce8dd63ad934b773090f1294ee27694ee52276946177051cce94ead848d9067b07c4cc3ddb818b7e9090b22643dd0e10e3e8f48c2b71f43fd4e740f9265744ca798531ffcd6110fd2833ddb8297d94a41813d29ee07899ea732f70f3a43545ee1ff3ab7530fcc535b97b8297d85ee4e9c89d4fb7713a727713b6e12663d9a2339da59f3d)
(k 8 12 0x721fc903e21e3aa2eb188918e1fbd24487c7c7243c9136e639fca2330f11f1d507c58ce91d38e44bf87e8fe3e28a1f83f9f988b08089f9a04fc6cc920592ba1f999222c233c44392d8fdb97d8612f703f3c0ce44973188e7db85ea9107e2fb0f0bccca0fcf113f33d05090fc6797de487705d719e3613bae0a7ade61ce74d7af0ff0722f71697d80ffcf30a3e27a1e43c3916e797daff8208bdf3cf25f6029eebdb808d78f885ee1ff87a5ee779105ee5f6678bdcf43d7711056153)))
(br 133
(k 7 12 0x7a12674123612674470cd2424fc0a4e5e45103e272ba491f1242fb5b063f4a48482fb99a4ce9c878720f8ae872461c81e12927a4e98caf04a389d2c84a49fed80786c7c54c078dbb185f61b07c43c7545ca88ad4987886c2525cc025e7540f8984967392044e4398916e9e6bd1f471d2721e86c33b70900f39470bef6e7a1b514903)
(k 7 12 0x106311440ffca54459ad2fb147d205771d30e4eab8f77a28ac9069d3309033297b15e7695cc3d15e7bb62492c04f4812af1f100f9d7d1497dc3107dca487880fbd4185b87c28b723e90c60c7c49d3a76c621de64bee1e927a6b97a2d2fb0aede024167c07f8297b9f906438cdec43ab9366641dece8577759491b7353)))
(br 149
(br 127
(k 8 12 0x169785283074834b4ca7a8293d6915e7e5bb608cf49ea69169883b9687883f2773d0127ade1d81e22d617303d515f8592316adb78a8781ee87418fef6488461439b0b5cf45987a297b0f60c743e266308bc515e8c76123cf9d0e7ae3f9d862199fd5c7c47b1199a1087bb096d789607ecfc610f1cd9e0e92c7ec1f877e25932a2876b83f5b1e9fcd723c325d0e7f2ff2f50cadb8522d0fd232b6c633b221e8c2461f8f58c3d30bb83ff1d0a97e67b9e0a8f4812fb0f110501)
(br 117
(br 167
(k 7 12 0x5624ee08a22ff62f50747ec17bb856643b978772f1248a87c83f6056441525c74473ecc4e9fc8fe6aa8b1a59f83b3ff214bdc3bb799e85ee17d9de7f4de6361ff85e25ee772f0bddaa77611fc213301f33b06178acd327e2a0bdd6ca53ff044bec4e17b9ea587842cfed994429c8f77b4e5b874854b57132c2d720c5725b5dec2752ce8970b877e0f67f2d59f184bdc2a774973)
(k 8 12 0x5f61e630f6857f724b9859c2b99e8832d03ce63f8b61fe0f73f7f72164439bda0d243da488349733d2143e2410773b7b4196e7999665e82fb7f745abbe83b7f72908c2742dee783377116ae1f5458f7a590bff7ee3cafb9dccdcd245b3f87f4b2148c9111c3dc5ff0ff333f2dc962f7447d330ff73419d076660cc2f71d918f8b180ff572580f8cdab8a4cdcc19ab4bec3311a885b472b4a3920ec3fc5147021d10f76123772daf))
(k 7 10 0x25af4209f93a03c24b6f4118d87a66b7a80db2de99827ab8313b327e1e0a2a048fe52428b5f457a740797ac2918511f1833d092d22fd56629ea2ae0c7e1795c2cb4a64f5243c83264fc2bcca48d828f6850ff064114b28fa292747713bd817a95d5c2b28796604878558287c280bd5f55c3c7d419deb05255924d21e2586d06740fa99866ed7f83dbbd73)))
(br 133
(br 159
(k 7 11 0xc46421460cf603d446303d24bec11391fcc7b1dcf33083391d248181d973243e2631ec7546bc1d0221f920f683332c87a4848080f092c8921dcb8019dd58cd4407a484bd8c70983bd)
(br 155
(k 7 11 0x3c8c07d825321f7a1fc3f4f60f872230a1fc3f4f617bc29e992590905ee099f0788db6e0fe05122a345f41504b29051e74108884e475e6d8520ee799e17a92774ca7b3e04f3aca11e776df428c523eca07908a8995bc2a7421af113301)
(k 7 11 0xf0da480f8b28797de83ddea4818014b0ab517b146740f75584616f4949d21436a8a16748c7f313ccbbd22e6b4116896f1ca292b234400b288545ec970471ca33a6a81e01149dc2de8f84b998084f50fda58851399abc0494048cc05cc3920c9c9607239b3efdb69c1059f0a7222208739e420200410a894bd80267b74a614a70cf3b7f1183bd031d)))
(br 155
(br 121
(k 8 10 0x2081268c7d9413ded39b8029caf69cbf12485b7169caf4440c4b124f43984924539c93de8092499812491f11f0f06e2f5b30491f2d0b492065213824921e5ea09081f9dbd9af0a0cc0af603e4167524af066a2f631c1f20ab2579af6f0a324142f5890fe06752c28d797a337b146148912c167425c3f0f95b2882ac86602ac85f651ec46f4d7217f0922417a9987c43c1ff904454e06012ffae0797dd7fc7c17dd6e44893917dc0f3f3448f985a012cafe5b5f7813f4701)
(k 7 10 0x17a6e08d2cbd2f43d0549372705f99c9ea3874850284266590900a33090f47449938f51df43f0843c4373d113ae3b13a1287dbfb93a0287dc7980a9d3f33f4b07e3f9467c33049dbd90ed72dcee143baf1d0701))
(br 161
(br 96
(k 7 10 0x510ccdafe07a23d16d037460090a88bd10818cf0533e7ccf0f98ff4ec05fdec5b918453d1676e46da006f46bdbabdb5fe140171efc931788f40f731d6eda46a2198090fb02876077aff0610ba22119e7adb6e63848d221ca2c7cf0105e9)
(br 102
(k 6 9 0x2f3ffc9138760231e0c017b0f4b70a2d906013d7f70ff03fc1dc9ff802b617b802fee7a1ee1e82ccee14056c00adbf80113a89197a9066880283c77b0833d9f01c28828333dae3b017fbf)
(k 7 12 0x7e3d0527a060e5464e6780a093f3c86e199c9cc5f717a849e8081241b08127687085d7b9028240519824bfcbd4e902616446d941d2b67f013f20c91291b10a527496e616bc2808ff067bb60155f363fab8398bdcf6dc3f418041481af6d0f4bb498a43dc00b996efe139197a82385913331)))
(k 5 7 0x1d894540919245097f0c5cc1b0fe6e91f9215b2f))))))
(br 181
(br 147
(br 115
(br 173
(br 105
(k 7 11 0x5f70bdd4c1e2dfa27d4e296fd030b907e97b87c83ca60181fafe21e3aa03e1feb76a8ec3c47e0ff43c41e5ef6215aea1f9e38782f75f707db9069d3da9828a229c3ffa4a728c1866f61ed6c3db29be3c6f51592d)
(k 8 15 0x1a804015d05b963503c0402a98b5740316816dcbec40878d42d01e10baa60306f31bf5754cfc31078d4dd29e8cc20214e0f5f70ff3798316fd5d532f7b31bf4be5703d8407cbac3d4ede6189c61efe203d50bcc0f3fd1ad881e539a8ee2cdc808af310de7661ea65a1e21bd43e42f7b70bdcae1e5180daa1e203ec40a6a37981f72cb16f66beea67a588a7036f500ccbb103f7543c4333d83e306e92d1d))
(k 7 10 0x14c07a9d4ce43529ac801631454c571f1af0ec3f03fc058cb737e87cd42597a817bce8ecfc3fd4d040101e23e761e47d2de3cfe1e203aa5e9a87e8611f85a17dde8fc6c3fc31078f4bd1b27cff4c3903f6c626a0beeba1aa04994b9f9b0e985f63e020a0ee0cb78517b0a07fb4e0c141f16a85ea0ffb72e4336cc29dd7839d914edea1d878de87e94e43885a74f739e91d))
(br 133
(k 7 11 0x491b03f4e11e90e1f991ecd7dd24ffac0cc446221af08e7e821f99e1fd503c41e328e6de243f406c3c41b0fd5036ee5a4087e61f206cbdc3c2f72d3f490101e1f03f4832e24ea97a81fa06ddc0fb103ecd24bdc06ddebc77e92d2bc533191d041fa164a47a1f99dc5eebee927fb65780f90ffe72dfa8e8208fb2024a91c8c2103c46f43f406ddc470dafb87c86a3e8dfaa28e1e2d0bedc23db74903)
(br 97
(br 173
(k 7 11 0x79a86a0043c351f7f10046a5efaa07cd46f620083f31dcbdc043c3e5b9b8292a3708b3e7903cbdc04fc1bc7c47711c087891e628a9cfbb21b6f5164665b86dbec41a89f53dd7f411c3c4632386dbd43e56e165d514bec5f9f4cc2fb9bd6845f711084acfabf8f9f044de950f03)
(br 167
(k 7 12 0x35c440c3ab79fca8dc05ea1e23b6313507e79e6786a3f32de240fcf2ff2f507e60f17fdbd43e48b19bb65c8967db8fee91460c67cb91674bfc3f2df3dbf644656799e362dab85ea08624dc7e1083f3dff4c030bec3c610d8078dcf9f99f85e631dff87e60dc5a752f7fa529fc5bd43fb87d8fe36e3f30fcf1101)
(k 7 10 0x1b7b2fe51004fa5133051854183803830061f1b70fe511f15b01af0024393dc0ce463a890f48e88a470d574229b8450395230d6f4b74b9d23a44a383f513ddf6dcb78f3acd9e57fd510f1e379af411d97f23cffd6a72f447d97d45010fd)))
(br 127
(k 6 9 0x36ebc112bc1fa5ea0ed85a16be989a8450f8d78350fd8f84c2228da083b356a81bc725c1e2ff920da287e808623c8186c0f8ad876b77f08c10ecaf5fc3f41be9011d)
(br 103
(br 117
(br 88
(k 7 11 0x3a2b8a1408e90d781b453193a8e8203c84634e9481e1643edc6472d22cd87917b87d85a5ff8b0bdd033a2ffb1afba488e1b47d86f33f317dd1c911b0b41e5f78fb08e1b595fd8b4b9323f34a8fe8ec61023f3974cbff85ee4ae7878811f98d8113f3475f79d05)
(k 8 12 0x1d2a517dd2a23b4eab23aecc781fa17d22220a2ca740a0fd74c9e389d2747d416a4a8c08b31e1148e822883eba628a3c4414ffc08a7e60a495d10292408fcc146c814701656fcbc4e903f493c663ce824d6893b3c64eba5c47d46c8e90229678dc7892a2460e8ae3e211e5c4775a287e83f3453191d042f13190e0f47275028f52c9831916987c16c0a3c33a507889ff82f181194e5118f43836470fbf057f))
(k 5 7 0x188491b1d01ca4f0f584224cd98a981b050fe5b05db03c490f10395))
(br 91
(br 88
(k 6 9 0x5ea420d8f9a8dc0d9682390a887c6bc8205ee1e238d43c754630d91cb5241b11c7d2e4ab1861679087c911b9d0501)
(br 70
(k 6 10 0xd9b8bd1ced9a84f1590c66c9539033a41ba53a544756cc780da49688e062c9d4339d052f10dfae27d07c5d2758f28918b26aba93a0a7187eba71c9d579d61fa2f43f4a59d057f01)
(k 7 10 0xdc0883c76cd4354a818970fd208112bcfa83f7a08c882808950306c493312564cf409080895030b4cf0301af3230b41b27404140535c928e06192025a5887e85a4a86c0d24372540cd34887c108e5444404171c074b41dd5012540c8c571096200ea87e904372540cd30f82eceaffb5c8b611101057f3ff)))
(k 8 14 0xf88b17ead80afe1e00a7ff8e2f115c42fe626a18816c483c4c54c16a48d9b8421f05ee1fb2e6792a0f10f83b9efe20773c3e5efaa03ef6b66e8cc2151085febc10af8b237d25a08c217f0fd893a433c443e7ff8e06f3c1e5e20fe39e421f12f9e36b61b92a1bcf1175ff5e607d9931eab307c8775fe6787dbc5fc413abe421bcf4487c1ebfe078379f2efe0a0204b3ffc717f1fa1c27fe431e65e208902708790bf9a803f6fce52622210bc41d238fd0c20a1657a22210fd7f0103)))))))
(br 127
(br 161
(br 96
(k 7 11 0x35b136cf27493b48153f2d0546c10abcc8d260d2a2875891914c67a08cbd50e3141df818633b8518574affad82ffc7a298cf403e415dc7607eba5171c453187bd75995e1f276fe1fc148574a891e7f0fd05eb32b33b2301)
(br 217
(k 6 9 0x3f0b4842d3103e445b30c67e5a1fd1457bf81f63b85630c73ee3c9bd57fc76465ea021067bb619988633d2103002833d0fcbb5193b287a57310f4630f12137)
(k 8 11 0xd8c61cc100c371f0a17c043fdb1884642fe008f4055ff0ecb38543e39cc25b197a8afe2798a2870f8cfb8693d3caff8367646162f666145ee5c0fd74c387f34f31ae66bd10db85ab3457f2ff2f50fc060fc9c17a8bf9e4e2798fccc67e021790a7f3011b6517a3f9999f80fd235e8c6027bb60fe02ca570c6027a63220c4b4835e83b2f51f918e65a360f76c6211908187a0bd4f47f3f15c6f6c679385ea2f1b6528c6624dfd5cc4230a23f2b60465ea3e65b7f2101d3)))
(k 8 11 0x410100c02153b01103350845441062fe604462ba0a2e8222a830202fe0967f3cb35023cb309eb48d2af03c5dc0ff078c080cc8fe0eec41c303b66f39cc8788b7736c62fe6e0aa6014545e02351057b1f46d9c88547a47b05f6e66fe7320bc1517c182a2f1abd8281f13310d786a150c4425efe6fe74b2420bf8ee1f5b09e6cae65e1b63eb66a1fcbd14bf20c7d4595b0022f65108f6231e4987b0ff0462d6c1f735107e6c928c18ae117b05eca217f37f051b2d))
(br 137
(k 8 12 0x124513f9a400d443c444d38feee0207c53cc7f470ffb210999d9fbf9b18270105ea02ee08a245f88e7821f3c8e9c224e178822fe24b5c8ddcad3786cf40c1789ce43bb4c8cb6020bfe4f7e5b1fc1fa1b3d110f25ca6244890d88b4c3e73cb313a08c58087c80ddc019de2c760080dfc7f996336c531fee5d325ea4cd889d23c7d803a6005bd44e361f24b8361f20646108117faf30fe564d8d9e8a70d97893a8f2316466ff7e53859911b5b0f3f05)
(br 133
(k 8 12 0x2f0fde8741d73a7e215341097116932c1e4600ff0f7369bd03c7f3bd104ccb207dfcc59692f501e1f7f30470f2307d65a7544884ebeb28fbf9c484cde9b6653308eb6b2fe602ab21f29225c548e827e02c6079ccdb0a80c8907a59083a5dc3c7541df5592fe61fcf4978ee731d066597f33242133af6309e60f11798ddc730845e1e2045f8e1886cbdddccc37898c3ce60bc3e4c6eeb29202051757b6903c2219c1801c08beb58e03d4c318787da8bda48361f8bc054eeb7f3bd2d)
(br 149
(k 7 12 0xb41d370827e1045aaee696274545a249b61b01feff3a82e77a1f8ee311787a1caf43d117f270f0e13f2105b213f1b0e4424c9bd4f43c544c93a13a587f32179687f9324bd3248780be1e1fed33f0b5255c2d05ee1fe9624a7506f46dcc1cc9fbf2d8d9f8230fd6c3fc8400f15a7d373179d22eb86741d8327393705)
(br 155
(br 121
(k 8 12 0x1082489d2caf82b28722202108820276ee0b3123e08f6449590113a72078a202b20a168233f0f446068e57ba87385050ff1cc1ce040ef4422f5cc3f23013ba70077a0cdecd71fc28675e023a04e274b34e11033905023b208999647c45bf98bf7f31f4afbfa715f7e23b21fcc0aca1c88998650882ac8080f19407cc29ee9c0414204ee02ca078b5ed3d80d3bf994e3648902f6d39b2233a837a0a41e1d80bf982b0f00828d94b0e33a0abd41217f)
(k 7 11 0x85fcc82238287a24ac8a33f9e82d383f331d01124a73b87f320bb8423a6624ac80806105dc4e03216dde8060e8c49f01d3b98020f0753ccc2022eafe827e96006311848605fc10444fc31739907c0788938067e17db9827373da71c2411ce643c0601770535))
(k 6 9 0x108108dad8f8457f14e026e00878bd10bf818a55b1fcc0afe3fa60427ff8e06c157a17f3e36025e20f82202b61fccb202bd1052c7f903c6c820afe7e0f80a622588a5d05a773)))))))
(br 147
(k 7 13 0x350473a3500c8e354b0fd06b0a0c4d7a50401fed34b3f730c28a1ccd73d970fd87a41eb0a38084b731ccc4d4145880d341d40c6bb2c20e40c8c11ab9360e636019f1cca5bc4d1123c399489a733dc11373594cdec351c80647d21a202720b65f221c1745cc0ff8fc0584730091ab8e6011cc02de1757e02225fb8e6ba7731339d49)
(br 149
(k 8 14 0x249e905cc275cd1482020d7a43780614ab0048e7400c287908d74067515a41c0881eab985bf422021b5330e613f4507ee60043d852d623685e76d70020e28b9a580f620e79a6692f60d45e1e1b1b85ee0d9bcc235d2f50bcc268bb516bb223455cb222020e456c403c041c03c3fcfc02e696046021e370e40107ec6d5dcd26740f3287175458eac722dcd441ed0a027351d1a314e02da07e0222b2179cc731ce9cdc5ac582d63cf0e169c429f88808ea8beb39e905)
(k 7 13 0x6200501ec9f804468a36ac423514b8503280b6a28a21d88db52dec18d183f881889c80280b28c5b7a439a58e6399788c7a4019d914395fd2c141780c2f1051aa59622f1118ef48396800d1c7c8c24806464a963a40ce140d04047405ff3b8bca4cd2423e9012d4d))))))))))

set_option maxHeartbeats 0 in
theorem closed2 : ClosedState (140 - 5) 279 (0x100040004500000000000000000000000000000000, 0x1011000010000000000000000000000000000000) :=
  (br 116
(br 117
(br 145
(br 167
(br 107
(k 7 10 0xfa315d82f2eb39657d94144bf42c8fc8b36affa60ffdff5dc3333be83f25d1743db49461db3aee8a7d88519d199df433ae965fc7fca4215b3d7360bf37d6ce429ec2ee8b3d18d1a31ae377e1150a36779b595b)
(k 7 11 0xee5e7a0e33d74363d2517459116aabfa63385b5f553646611acdfe1c481f52fa6c07eda97efd94bf1cf363f62fe6d7c55154fe3fc5ac97e676b3e2f8beb22c99c819beb5b3f0e751dfcf9949d3f9ec51adc5af882429fe2c55c31fb033bf650411bcf17badf588509749eda47f1fc09115fcd71991e7be98f7863d82f5b7fab590f))
(br 127
(k 6 10 0x4588ab22ade66c24797d0552333964241fb659981e17d95e6af3c11cf8c4250f1907ecd2cb04b3e5b593d)
(k 8 11 0x4b296df43a56412cb9e19d7c3f633b489d5b59290bf652de781d8ffb296df451946ceb60d276ce331ff290259e7e82154ce0f91fb758523f2746712bb1a05c7c17878fc3f560bc3c2c918b2ff123217effb2550d24df5adb3867ad9f85e1e89136b63eb2125a033120f045bf593f1d64603d142f523593d9f16b56166ac22ac99e789e323d6505dd33b8f823d3af32784707eccc8f346d58f8ff87f593d2925)))
(br 137
(k 4 6 0x1f8287e1201a7831b3e7c5f5b3f17)
(br 127
(k 7 12 0x961051c1788cdec337f4ba5059654b104597f47171fcf61572c066660aca787f7705f9f3f17e255424af00c5c3f1fd00a1e0298c5b2f3f092d0ab122d87811a5bd8465b41a50558941157547f43d32cb31218b2a78ce03e6bf12aa0fd11c634fb224c64083d1f64317f77091908c57ad85519b7c0e7cfc2fadbc81f32d8073e127a199166909651d)
(k 6 10 0x7752948f84ba51fdaa3fa38b875964bd56d4a77090f07cc02cd8ccb36a5f0be121d3bad87a2593c77099b9f3f2248d3194a0a1e03fcfcba29e87a271fd07f6343d2345d27654f2519))))
(br 145
(br 112
(k 7 12 0x89791641923cba91523d330b6bb1f092a4642fad82cda97cfd533ebb2a4ac146c5b16e8c0f9c08fe960f6aca9091fc360b1f6560127fe3e8995832051ae12056f5017847eb6be18e122319bd81784d682666b207e89bbf52b0240a9b07e57e66b2fe2c9ec3e95bf97980495bf813051aeb60cc1c5e2612b2a231e6c133383bb0f)
(br 127
(k 8 13 0x29f8d2cb0d2cb67518d2b2b604b2cacf76c2749797a21a4f597460fd882192b195221e4ac0920c0cde59998802c5f4822be96cadec1d8b4ac451143e49796fe04a0dd20d20b0a27dbde8d190abf0c7099d00a8203e4acd202c584c28318b6584b9d029161256ff37b220824171fb08aeea5cb26c512fd26dfc02bb8830a65a2be9599817aafad97e5b6509e2fa012deafabe408166cad9c691fdc646b2dafb8bf652edac2b5bcf28c7f2b3d590f)
(br 137
(k 0 0 0x0)
(br 107
(k 8 11 0x3ae447599836b37617ebe1eca164ce5ea16b3ca328e6c146ca3024428d82cdf581e3d0f5641b06c3c14bca305e736b352b651805a93331152ba691ed2c69ae9a414470f88fe962e9a41764e96c8f7a24b1ec698505a30d6360dbfe81ea91fb65998028945f2f1b54ae8153b03fe1e1b2f6965b38fe169786505dacb65e3592878349d92414171fcd65b052f1fc456b251b03ff816b09e36175ba95929)
(k 5 7 0x1232690f06409ac95609b497b8b2121e0a0c8d3b62288c6c2f704c2b7f590f25)))))
(br 103
(k 7 12 0x2595848780f151313c3e1383fa36ab5214b3e060480cbc2a54a7807ee7c9c7bb61e9882f408f98477917959a66f92c3be1279f031d070272f10561f2e0a12cfdc03e46f3c0fe96c7a561e0a2ab184806a94f24c991959e044199cbecdf2c99c24ac03c24ad544c0ac63567fa6fa65523f64c8cca9593387f3bf9e631795)
(br 159
(k 5 7 0x4ef82a3e06ea5541765ed6060242b652f659880993e2128e1e20f8261fd25150f07)
(br 89
(k 6 11 0x9e8d190493d0c8787a55030d23e2a260675107d27a44e540ffab60cea223092b3d190339651c241fd11c4e0c01fa123e3aa098591f33b83f4251c8c643c1d02391959e81f3470f190307)
(br 173
(k 6 7 0x2507caa262a83fd205a9013e9178fca95200d3c0a4f40c5e547ec2507caa262ad48229e8187c130f952f3)
(br 180
(br 75
(k 7 10 0x38ebbc1d0cc68031d0942a0143ba6cb07190d70b2a2603666d65537c2967006561f50a5acccab1e9e778740395876059b03e52654f13312a524a95b381f9bb24c468bf51ef1e66c72b551fd)
(k 7 12 0x1bf8e6580c077f533194520666c0189a34cc039993a2781b380e4f01c277cbf4031f52b8f0744aec932660a1fbbbc5c078d12a520743319074a9589a88bb4d93c4cc778b98e26b2670249e17d6ecef07e44ca71c1733df6b01351c932cca292541d072b3312a524a8060f072b671fd1523fd2a40e9604e6c0cac548dcf8792d5ac0c3f71b03313190fbb55))
(k 5 7 0x2a53c3a03c4c541507a621e8183c89cb0719))))))))
(br 176
(br 151
(br 187
(k 8 12 0x146af2c4903250846d90e59b604bfea65967a6e19642679f43d52aa2ac3c94341543c24391ac7c0eaddb48aaa0f895aeb13d034d1629ea50e585a1857f2c943083b629ea284e4b66fbee5ed8b14f51045a3f617b90a453f87fd62fb966218812471f0c473a85dc9484dc53884210f1610ab96d7072426f36587894e22aa885ff51c418c5546f3211d033514e5887bac7c0e6169c41b68b30ad6062040a1fd1a8f8822d251063ea6b874c24939032115)
(br 173
(k 7 12 0x2c43dd8e7b5b8186203350adb10f7639bb1612639ba47c187b82fb10be8cb14c827762c7f42155ad606350a96bc716c036bad0915254e3848d41ce38c35a06aab22c8067699006ee2e0847f41f351640d565430c7842510993b59ad850aaf601c18aab38e087542134442830a7b25c390c744430b320dc771787d68ad9985598b05)
(br 145
(k 7 12 0x7aa8a15512908f22f31ab05a626a0bc4a420243c693108bcfab2a4246a42ab92950846b10bac7c639083fe7d581bfd7dce577ca63cd8487aaac85e0b2121eaa1ba1235552ac3be873cec2d34a8979564a42ce6b82f2f11aa081878484946b908c41e5ed2ef05)
(br 159
(k 7 11 0xd348b012638e6a1fcd43555590069a0c544d40c544d47c04978061fd1519ea26a42ce0c745e4964ce125e0740c54007c34e62638736255a8909a83899152683a4d971025583978621554484d4454d09df)
(br 180
(k 7 10 0x64a5c5510b08c229cbfdb458cb93c030eac5863c0e9a814a7074847f5459c2786b632e3255417876c77c24c9095cfab1704f7b1df0951006aa4c83b92423fa1ee339643387fc863c029c80ace0e87fc85444ad5815b614350aa42031d07f5b455953bc14134265cb10711f96b2a81b0ef9ce17894308b81b58a33f55559c7)
(k 7 12 0x54ec0ed5a65859c0a1b8c206308a8426a4ca6ef8ab350426a10a64741c094c8031707d56c654350e842126e8cf21710093d371a98b49865bee96e6362ce0b1349ed08cefbb60e99e708ed0908d5dd6b355565d8a6b4952c4d73c3a63be37d7e435b386b61df71132ce0062e22c84268403108a5af7f746712a35a1df313f51))))))
(br 145
(br 167
(k 8 14 0x2142ac29fe2ceb0bcb42f184d77f410d45f561e0b4bc6c83a90d41f08d975c178987846a339ecb3ae3f2145aefe30bd842590423ebb8f760b41eb66baacf41dc185baa1b4b251c355eb919ae5d13f6adfc3ec178d5956a2048bc4ec6a8b824ffaf1602eeef0763e0f0d81b7fd2903e022c8dda824d79a47c1b56e1fa3b1f1f80863b4abe8c6e9c41892b21e5a8db588f3f9acb63e329ac30b3ad9ff585ff17888e3c38a8d6c46a207fc3c851f0b48f1c8b7f2115)
(br 125
(k 6 9 0x791dcf28a020048c84188552c1191445ab79063b087ca2bb808387f0f71fe2c108f9190a0087243aece820fe5121152d)
(br 174
(k 7 10 0x19c555905acea20c45e22ce883b081ee0084a5d80aad6820f2554b5440f70aa835a1552d45e40fd383ed62115230aa21c908d44b20e915b61418b69d6ce2b5ad64d72881692bbd09081d0720851772d557f)
(br 181
(k 6 9 0x1e16908fbac1883978b207c5410919aece59772d19cb233d38c43be7908380818805e45911bb8380f79a955)
(k 8 14 0x10b3a08465a3e2a00fd1f67410422a5a021fb80fd4f0fba28eb109291adcf40083eae7790a8386d1f70a22e1ee8b1d6b61ff27c2e489e13c2e1ee8bd1394178b7f05c9f0ab20547c4a4603fd6b675b29d601a73adac3b9ca84859c0a8f8c41c81de41fb1f16aa3d13699e9c620209404bf2d8789e9331557d05a17210ee3e5e07fc849407fd9ce5171f03e467f2d13c3fe4a02525481c2599cbdc773c9c8d67759253dab)))))
(br 141
(k 7 12 0x3f2f14bcc92ece0a41a087ee001c59fcf8bb832809267c43c8a3f8068b853b05090141fbe5964451d81c180a929e36ea41fd0145233b7ccb9e1f20bb0a45ac829d8552118943b601ab3f37462126de2db3933cfd74020fddd2407b87d83fadac7830317)
(br 143
(k 6 8 0x3eba046aa3fa3692084aa1093eaa36069e20c7f4120493ccb3caa8ba27c19eb381296df1d)
(br 133
(k 7 11 0x8f8a82e412480f551888b4e020600817017336c208fe8092808a467220b3d380839db244c40b88a4672d7be2281eedd4102e9eadd0c5ac8d540c74538088127ab5ef863bbe499c2581aa8fe8036b189d6db390bc1d2483a46ee4501059df0355092d)
(k 8 12 0x68a1d93213620268c313f0c3be31175112fae049d9841fd07f705046eb0945ae2e0231c243fa07f43dcc285178312c0fe8d41fa3f61f20481ee3fa421a826c431c768ea12441eedfaf7b32092c57b938d413620646002e51d03001a3eb809a4e75199c63a381ee6bc5cc908a8fe84711ddc044fbe78fe065e3fac41888404733b8da88e9460db58bff4e0bc3fae5121150904707a710807a714484540e69cd32129c42aa0607e9c0f0ce8b5b1f211509352d))))))
(br 86
(br 112
(br 111
(br 180
(br 186
(k 7 10 0x12b6a76256d7340cc6b68cd27ebb4ed669798ae6c17ec74761eeed09e0b9b6b0a1422f32fd7aafe89e01db4766e3c5b8a16fd0f7c30ae3c35dd91a56da098fdc4fd6184782331ea6196a2bc13b33)
(br 206
(k 7 11 0xa115aec2f97f97ea15d97ea15faf55fd17e42bb2fd7cfd44a8765ff824ae684f3f785b514246bf88e8c95588c75b4778b84f38111b85421f993cdfc4743ec4f09826fe22784e047ee0c8748ceccc5f950afcbf0fde86ec378af9afcac4ac08fdc3f72041232476a08c747f2326d456bfcd076844ad588d921f62363e4bf2ff6d07e39b50fd7e4561fdf83f71ba13b5f1fd)
(k 7 10 0xef2544dbe0c90930ee8fe87309143765f135160f689e090a12f31589e9faed9b08d9a77ec813db6b830a04db477a7db9de137f103a0eef2d44e047ee01f63a464723c4661a3c7c8d3618e84db5fd477adc462e278324f13014263d40ca097a12133bc133)))
(br 192
(k 7 12 0x1341e2779f8953f078a88e44de1049134d77979d98175144d377c25524249f521fc934b53584d2fd5d3908c3c4279b7477ad1349024b46427af8423f26a826d403a7934211e8fc83d2fbb55f92248108cbccbe7e3d00709c121bf01)
(br 186
(k 7 12 0x421e979812794bcdac8d02f33d9b0bcd1e7fe51984d08013fb2f9af54227cf5daa5e6fbba2f614bdd10b5fcbd2a4827e16be95a11c2d0e18265e88d04a5490475a2d37cd67e1f536f4c91988e842776d40265e766416f9beba7e2696804a14755a9a95490f21907013be508ca69188d4dbd2b)
(k 8 12 0xdb5a17401212dcc123a133b5365160741c41ad0922626a0e099afce18958b0fd1f70bf3861187e833a13eee8bf0fd6e90860afce19421e83246fbba5e602ebab120e6804c5883b3821fa208721ee2488df477a48922341c1c30a50125524cc46a6de83aa90e5429a47bb6a5489e09190337a2091a695c2816a2ac41200e021ee960b724190525daafd88e13074320c89a28134d171db921421ef1f22a5bc41913ed2334d56133309dd0fdc9a1fa2a47413192f419234d2b7f))))
(br 141
(k 5 8 0x20ea400b187f6210086c1454b19e82b831fd3f)
(br 151
(k 7 11 0x19791e9288319070127e9a0ff464823f27a85f719032f6830508381048cace79963db482cdfdaf83eed23d87dc07b8fb944670702324a0bf0633c24b4bc83082beecf090286867868b5065e12b3d4396320e42a9)
(k 8 13 0x152549995356548c81b07dd56020e06d48484f2103ff1a1db2d3c043e80804bf80968cb8920c8441af6242d2f1b2fc3ee20e253fc1f73f1011907112029f80810b2cec240edaa365e321fc6c141c340fe9f81fd3f010da684e09c1436a5048d004013f0cf2301004cc943420b7cfc3d1f80a683cb480807bc18fe81232363847f010073cbee124184612320465ff0608e0ccc7f4841c1707ae61ed241704c1bc8e63792025e4363d4ba91d))))
(br 102
(br 186
(br 196
(k 6 10 0x5aafdac2513c122a561680bf6066c7cc56133e602b330944d142b410d18c7e2d0bc342cad97e57e0213823958c050dbd04c2f1284a021a06c0c5e0c98c54770109a1)
(br 184
(k 7 13 0x104c67e13005d62840c031f9669d80673a84062ddc73818070d33464069c119b82f19071b04601e7001070040f9cc307ba2cda0981f340339c04070d11b8cf997f81b7a008326e2ff0ce2074201f9072ff7101c279b063a0f43411d583fe6626248261a389b4dfcd831925)
(k 8 13 0x6d6699abd1b59b063ea4193f4135fb04a278209e6b589bc15b19ac31d0ac6c4f08c09e69c45684074133b7f94fd619c60c7d4018bfc0de0978848608a8484a1a4610656da08c7e5c449cd4f6b0ee1bc15b3311482064740e91af5049207606465b4b8d0fc0d41006469226159ac0eb2d2b3e65fe9fa20353c0113cef091b0ff234264a8260a131651b9c564684c004bf68cebe71584e0802278246e841304c560e642489892050d003affe7046065eecb4f258f)))
(br 196
(br 151
(k 5 5 0x125a1789434151f8821a0a12864250d05c25411523)
(br 181
(k 8 13 0xdd06e7e29d0fea46318adaec8e5595089601db1e57f523d9082c60dbd0bf1f895ec97a5f25fb2f774bfc3dc168e22bb30736a168fcafd641c1fb8787ee820fc5402c6965897fa60ff058b0020d051578206d09148c0101c8296008341407e9c43ec75b75fd4e2de247b218cde2454f91fe5445f8185a6315c159ed0dc046e23a16a7f65f339812fd1f307e4019b2fcad85975cd80359758fc87e39b56b5f80e17869584130b18dc1a0463ae22b07a133)
(k 7 9 0xc807194f04e0aeb014bc05010d0563200446323f74f03096471fd1041f70101d2c4135c1fa029ec60cd16825e80e469e32208823203d2c2741050d1505c0d331629e0fe8cc5c1c0dbd2582b6e9c41c250d231d)))
(br 190
(br 236
(k 7 12 0x71902868a83ffde05c5e27381fb7fa23fe0c8156c0d23410dfacf016dbac7753aff952ef2a40c07bb751e66edb8b83f57fcf40707dcd67a005dc36b603f40efcbc40fdc3ec0b326c9d83f48c24048681a198333e54171a49434882924adfa018ef348b9781a4b9e0a0182a0d252313)
(k 8 12 0xbb184f118c866aeac41fa9e07aaef0c6373d1b26d4f118186408f0d75ba4688e0ccc74264ce0c996e9ba2e074cc3306460bca8175d12664d90ffc182899baaf519bb40fd1991edd8f9769621788280a279bb21204a9e3220869420e942029e6033ce72a10d2893a17ce845f5e717d47e4ce0c1c49006014f32e8669272165462ea32a0763f20c874af0c514fd0090ec1a89b409595f52fca217e2663f273a24602e2ac60dbd0f7))
(br 202
(br 180
(k 7 10 0xa1a11a233b23494643dc0b9e8369e00cec8c240d0023fe069580fa838fe8d9d83f72042a323fa0a8fdd3c942e820182a172f05415578b7882b1f55f8465fbb27397d4563fe4a262780601b7887fc4c15010261fd00eddfc40fe87d9ac416491c0c547ee0e5f8f40a838fea59862fa80fb1f92ff5106b5f50ec123f20ee233c6e3f2019586e0101c686e07197f5231d)
(br 184
(br 210
(k 5 7 0x49410081a492f903403d6048a226b2068ed1a5171)
(br 56
(k 7 10 0xe40709cc8776405f06ac1304826933272b649f20088f0504be473ae92c3b73a7c8254139c5f070c2889f3b21ee06bbc1713c159023071d00611838e895bc400c0edfa0387db34740697e9ac724bb21282319071b71)
(k 7 11 0x136388995f9d91f501bc159bf071412ff2676406af9a640ca09289201068be0f395604cc8e20a96c47828342132590f7e509f2eb99d926c1320d08139b5fac8120ca563f4154a8821381992541a2e0992f3e08c10901efae3b41712fd174590f71de2e0923be72f904bcf8683820a11b3b4171cd)))
(k 6 11 0x7ee92152340ce1833823fa8209201c12f11184811a48a8925e263bd3c318a82f1c1ef1707105704bc49e236b28801770b80e371b5b0904b7e0bad8608fc97e89b2fd2b511359)))
(br 206
(br 184
(k 7 10 0xcdeb01ca16fd729cf4ecd7104c1de09c3ca3f20b84f3564254bc426018823247ce11f581305c270564be433767acb12097c8c6951183ad20748d0401c7e4752dc438e48121a03a3be7a701f34642313832ff0b5739cb6654688febac5d06b8a580de7bd0131901f3813e76f7598b)
(k 7 12 0x3653c01efc076b1cd58b87784c7f22dab17026239904c5c2544118683b034f2644f099d8480fdc3ecf42404875c48c2913511b496bd30c2787432dabea4625897aa008090ea88151f5d70551e093b07c9045193b0e8191d150083a4a465fe3fb060fe8191fd410463fa63150547ee1fba887ee3fa121477c2523139d))
(k 7 11 0x12a2b21453e40fdc10c67a03978882234f711f7002aac24f42603a0fb23097151009d58be080b9e88c2426a2b207eea21202e2a2fc1139ded02616c269f24d87e70425440bc424265f81213e71fdc19d01fd9be704b37d607f684018987f79dbdcef2892aba16cbf439e70241fd1da10100eb63d0d711f78b))))))
(br 114
(br 151
(k 6 9 0x2fb87929c97859371a494f404a68ad199c8fb8321d83df03c0e918d2590d0063b067a0e158f23f1795)
(br 141
(k 5 7 0xacbc4fe64360fe64031f8ea78f2891e8be20c0e3d47ee5b3f17)
(br 161
(k 7 11 0x11dc195b071b03efbebd7909a3eebd03fa9a02159621216dce7f8b1fd0e1e72703073f00fdec4243dc2b338306d23690d2b1419c88b330907850041f764d919d097a91815ec849cefc0fea588ce45883debf81b81cdf8f01fb9646fe201db57adf69a11c4bf2eb5b1f73d)
(k 7 13 0xb7d7a5e87ee4d3d038320fdcf40ebd4f7f02c9ca6ef87ee1fb82b7cf57a0c838481813869c81ee64c58fa2179ce54626866ff440d03ee5fce878fd376403d347ec4d0949b3796660200c3dc7f8b03744034fc373617ba74e413804fc7f42a746eff640d1580c61035172ccc1c1f7df01b19070fc3f2f056fe9d070dbd41))))
(br 120
(br 152
(k 6 11 0xa2d4681fc243dcc4e0b80f77f09036313c326e0b4c60fe81e2d0973151cc741a43319092153d143f9ec24b4690e8b90a7b8d034d07f15050d)
(k 8 12 0x1c81a6834138680ccb2e626920d3d0492f1307f0313150330f2f0d3905019033924ca9ce1286cf209a0d334103f25b2fd738a878f20f069454d3d039b094e62dbbd6419c7b45ee8c4d19e1e5e2fad44133739383f2b516bb30a0fcad4cc5f32f8454d3da113419825aa9a1e0fb8736f70f71cc9b0b4fce0672020741f7171506e12320185c318b53b1e1699848032307482023ee9a1783ee060cce48c592d13df))
(br 100
(br 111
(br 152
(k 6 9 0xac27958c8dc4f2fd64198ec18361d2f303a461ff0753f9c0e8b8fe205fefc1d3d0903b0a7f4f2b070ac361645ce745cf4d)
(br 162
(k 7 11 0x7d53607ed65063f22947ed437609a7e3eedd145da049c62c778b81e4511a6a96b5641d0bc197982e20d3c1cac8b9984d711f702eb21342eb35a20d3c2e661c48d063ee3f205a2eb21f78b0fc04d36740f75939a5b512a7a2d04c9e136048c7ec0993e545ad7c82e4d5f31743e6a99b813f2b)
(k 7 10 0x12a1683817950b41d643d0da33839503b062c9683df87a50a0c20a0c74fc5a0e1989e922784cfe566c8305e098a8281d643f717e9843f70cf591315054a89e195385c3a0f6a0b2262a41ca80ce0e7c4744f1707e739)))
(k 6 9 0x740a6c8ccb36a034143a560e03f07b5739b938034153d47a028641c6c940641c6c1660c13049683b7a0e6e03413739c828739c89efa542d9fc342b15bd0f2f))
(br 98
(br 152
(k 7 11 0xfe738fb8e71f71d0103fb3a0ac5dfce71f7151153a6ac68fe2e1379c7dc0c1747369011d03c2e9f79cd51f4240504d69fed40417028d8a839c041c0fb808ab197e4939c7dc64450fb8d2929a070a01434121b9389ae61c429ad092347d1e8386808ad6307dc2b7f0701e341f74d037b)
(br 82
(k 7 12 0x5f8084d0173a306f77d0322c00dbde15f4155907dc1f58528efc00e15bddf76406d47309c2e0ccea542484c137f585050303ef160fe93ec0ae8da8191f738674b27e200cc60d0db7fe323ee11ce832b2dee1ee1373c17df65067473b501c8efa0388ce6366d53c494d038501e7)
(k 7 11 0xd80401bb0079c5639cfc5a418bcc1fdb87f4fbce0206018064f50504e1e1b0091d3f16818381f9f44d9d03e7054192690a7f0703b501d90365a808a96a039798ac09ec60e7fce06b216c7a020290a0e2a03802ae9b4bf1bddf7661427beb45ec5fb1bbd64049c050363a0e0a81c594d0173a3)))
(br 72
(k 7 11 0x10963150266e0fe80afe25f73bc267a1e5e18c04bd09f70a7b014104a07011d779382080387d92d3e474ce0c0504bbd6468da84104998136adee1041413360cbbc821b81c2706143302ab6034037fa2325293c14372141c078f097b1b)
(k 7 14 0xbd2f0f2b2026c8e57a3ea17f9e9b011b57a37421b8d9bf5e936039982b7b42361fefc0dd08157f1f614e47f09481269f86d047f1dbfd905dad15bd07e2ab21197e7d81076940e839e41f33f0d8a9980da80e0d928259f9e81c2687deb98664a81c7b7ebd2f2b))))))))
(br 186
(br 151
(br 102
(br 68
(k 7 11 0xa3ea08c3fe4ad6128bc7735551866d66829866d23850cd7f908c2afea3ea178bf22ab60d5bc4251ff0126a03b75533264048187fd678697b381a3b9ae498fd6f12fd47fc0466aee5fabe4a4d84a5b9a8bccc2f995f2aac786a95024ba179b47707be3966441b68e82a76463ee026546713209053f5d012ce5a4a84a0c97b3832ef050d006320d0a80a6d35237f)
(br 180
(k 7 10 0x3330ccda3ee6685e2c9678f03ea55330341f51517c7976031f70643ca04943425018a87e409ff97c7eb78827e9fd4cc7d4d60bd9c6b258f074118c9d8fb86619551ff15417b38191f5252ac784a551f75f)
(br 236
(k 7 11 0xd45a3f1de0a0c9786a280bf2464b40d48e245e3f8286a086616c58742a869d82f3f0bc340daf16f103b551786805178ecbdc2fe10ac0cfedc2d2545e7e014073b550ecbc35fc246e83dc664cdb91837090c80cec594a97823c70ed170a0ae3cb655330549)
(k 7 11 0x2d04649d10fb879d13fb3b07e0f1d1470cc49254fe3c1402a484904999697815810fa9365639d7f49e29b1f30151f31f75f907d440cd959a346be66887dd622adb85a1d86bf8fc806339be3a5e0fb83e63ea4a3947cd557c490648c2d6d34407895bfa391e7f0506b670f1248691a8259c2b072d03f2525f5187fb5148fe55332b0d2f6f72ff))))
(br 112
(br 111
(k 7 13 0x188d1317d16450af987e4c47cc508f983c45f70f9c088102e0be8491d9b6040a8350af986d79078b7b958a1dd2c84979449ca7e56be2d47d46098bed381d9ffc641e21ad09189a352d1648e3b02a481f92fe38d6058f03a4d6f13383bb)
(k 7 13 0xa900d0506bac86848320549e50343f60fdafc90656667dbb03e62b2f31021f32f37d5f056920cb6804959643492834725459094ac34166c3c038d47cc01b96ff266285fe5fcc106b965e7a2fa368da0ef05fe59b8e36b340f17f93335d62cd1ae3bc150bfcbf88102e0e8958050fcd1809795a8fa84f1d137b846689d9b705f69c3487f656408147ef047d2f30192f7708cf6843383bb31))
(br 108
(k 7 11 0xd074a89253868280d074a8ee069f604166c3e907360e06a0c15b4054a942835180d054a81a0e9e37614a6a0a9505e5a0d07651032a068399e7701afe7d81059b330cc03b5d689b1379a1e2ba0c9bcdda712301cb5fc1a918b42d2f3d1670ac0e9340dacd17d06e3523344b41f783bb0247e2d0d48c1f78329df)
(k 7 12 0xee3e27880607dfd7cd644181ef81b8fc8f841a840c7d9c25178a16f706f7c747c18fc81ef94837758f86da11e4831f4707c4a0a168fc6736c1c081cdb58077301e0a9503978069287892284d4947d02a6667a181371f6500d051f07c5fd3edf87d1fa36d07e0a5fa8c7d640a8a3151a9b8f906e605de715cf997f85a5e6830367a7))))
(br 111
(br 102
(k 8 12 0xc6ab9a50c58325eb19d84916c599c553bcc63ee7617a86fcbc40ef04cc389de38cf1e460fdcbd635505782a18b338d6038fb8e9e80fce69c47cc1f907dc7cc5782bd1dc1f73ff5f9561f73da17f00e028c6198b015196f12f9de39ff84a3442ff8f196717cec81508e9180083894647fe3408f44058f2b0e29b1f315936be6008fc852be1485e56dee5fe0ff87f0f13f0ff0a08dfc24f42b5535d08aa1fbe691ece1d834f)
(br 98
(k 7 11 0x85014f0fa031a0039e41a7a8adbdcfb7e0fb8573ea3587e43e62bbf5914afa0fc802fa046fa0a4782401a56f56f72ff17e561f330cd1ab1f52f341b385fd5797986f75798ad47d44fb5fad43f3760b6d42788fef04c5f554190fec61bd4748e8102838194516a684809150741c6fd39c7dc641f74d8dbd)
(br 90
(k 7 12 0x1347dc09a7a66df4fb0fa8fc94a50802a14f13328417fa78979b394bbefa284a14f13333902a1df5e92a07e84508f97a6b7b81e8c9ba5401fb4f14d99965247c4f4188c5bbe01f783818dbd4d1f96b)
(br 100
(k 7 10 0x159fdc3e5e8f980e4d6f502d7dcf0c4952b1f3050c68d01c9ada1f89b06bd850fd7dcac0be67f82bd2b5a8f9c083295204dfcf0fa6d091ed112a927fe2d04666df2ad08fe4d46de8922d5ebe8aa0337a0efe0741e341d285553c3f88266128d17a55a11f74d5f3bb)
(k 8 12 0x2c809dd01f7c12fd595f01c63a3ca15ebfd589a9212a50bd4d798d09a1217b129b1a4f5f2b1061e409e82f3078dfa8f23fb27e47cd7ccac0fede4adf40ad06127b43760fe12ee50aa9023f217cdfc3ea469562f524af9aa9581e33b7c50ee998487f3d11f2d3df44db6906102ee9f67d9b0814fb3ee0a853c4cc0fbbb874418fba687dc1a5df07e4830f14212a53d1fc7d27d809051f9c14183ff09a17755bb31)))))
(br 121
(br 102
(k 8 12 0x4281cd6138472e118397f823970920a2385a100e20928cc180a0703a20bf9f83f1d102b6377057a3e63bd0bf80b18238f142c15bc7065fcb4240cd38943a0058c2d3509c648c33894653c191a97e4775f5b8d012178c8385e448ecfc8fb1f88fa084a2f064fe763b88d84b44b2f56c50948648935238d10ab6182d6660cd9e3c8cbf08c7d4d611ade381e4108c4e76285dc2b0f197f050d)
(br 98
(k 7 11 0x15e8e768283e0153ec05f43e8f9ce27be808eb5fd236bcfb7e37a80dd1052fc84f017da36d1cf820d804bcc3f87df0418d7e02b65e6bf228dbd4a3056f7591f4ad001a37dd14fb0ac7f5f9068a7dd180be80251828560cd1b7ab7b97f83e068d8b6a3012f341b385d15bae343fce84a320fc3c233f8d80414342b1a456fa3841e7fd60fa96cfe51be8085a051b09bd)
(k 7 13 0x7e1f0cf3f010faf82b0f0fc3fd640856dee3605e0dd08fb7b94b58178786c34633d4a81e16832050d1b0702482868d9461e3e066675f9a103e9e2fa6099e3ea1037f824f107cd7e66fac009dd2ff7d0fcab048147e859c5b590b44fab23415b57c449386c528deecefa3f46020bcaccf3c81a3e04d18080516848821ac8c14346c005fc249a0debbd65)))
(br 101
(br 113
(k 5 7 0x32120026e329e004649b1a06484024101f7a7380c688a00d58622141070d)
(br 95
(k 6 9 0x1abd1f30423e62b650c4d7760347cc108f98fb842291f52d8bd1f3555f90057afa00401bd6507d4840343cac8d0d47fa1aa58687d014f1f3555f)
(k 8 11 0x20c19234f35c2322838684b4d004342f7198d00e120393634250041c340683867a707d4b67d65010250dc1419080dab234640683aa49a12aa7f676038243703a781e2ac041c009f8cb5502596020e821a01c9a763ac037b8e098d4704b0d15424fdc00d287ee1200a783f0111c76aa1a821fb86e325489e01070926624d5abc94348c10929cc0ad343d52aa15effee70d018d81)))
(br 141
(k 5 9 0x9367e028553f3bc14187e5e218cfc1fb181405fc2f0aa7e0a7a00aaa7e014f)
(br 161
(br 76
(k 6 8 0x5e8bda73293954a30f554071b5ccab4e020d2020080e46dadea471542334a940684df26d540e03abcd2cb018131)
(k 8 11 0xd3b3c1b8d44b4e038dc2ad392bfba3801071b85a0d250dce6138380e0276006349e006ac35b5bd400988bb01550044a434201cc407272a84d3f0380833af47e4312fccdb2b9c08014d002bd6520c841cbc0c8082dab0ceff5e004b51e3f7330948c341a91952aa1bde852af1a8620ff908c80c683b2329c5e021186a19014137d2694212a5543f33cb4040081f3c5500d08aa0380b7a9d85a07470ab5e00e585bd61b85a024302154025a072f0977))
(k 7 10 0x19232488b1901a50d49a0d6f4af095124202331a178d40bc1c64041680a6848bd2f02326c7da7594119fd9d7b4e408058f0fb9fcfc43b1fc14bdc84045d9983b335981407f82856667fefe0d43ec109982918bf2084255fba66a3da3462b5b550d)))))))
(br 196
(br 151
(br 187
(br 167
(k 4 6 0xa806314c9ae61410c459031935)
(br 112
(k 7 9 0x820780d52121346a5604be9889a452084d17314fd0348a4c848351941074336204832820cd89897c89a7684835144243400d15fe466240d0c9d819af70d5744d0c81a3ee8350ca28a90d2a44703190959)
(k 7 10 0x1c41cdab5819ba54864af6c2840d346a621a9ac0ac24f76c0d0674dbee580cd4c41c23948c40f20a6454310543c6e965ac62069a16c53b61a98bac347c20424dc4a1b81206321286879294c8d74741150640300cc4246101a150f989284713947413521)))
(br 159
(k 7 9 0x4a03724125e15144d4384d4240d671f01a2e268d4350d4501e9a189a848031343c25640d0b21e314d0640cc4ed8324204989ab3aa82f084d51c0d1aa2800c3c51c640f6d8686221351ac6233d54e12b212f0907)
(br 145
(br 112
(k 7 11 0x1e21106d57ec01e33921099a28cb1099b24240cd7b9b6ba2090b3ee833170bb8e067240b1631c3ccd140281f931610872c70f330902ff4f9ab1ad759cac208fb92a2e3c80fbf34fbbea280ac901e565da8484cc24c409464855219c143b47ccbf25d8847e41f307f9edfebfca1caeccc1147c48e9aa99b090f59)
(k 6 10 0x1583e7782ac8797b585e950ff589101d3c4cc029acd988b25d028b23e9503c5b159e83ed92a0d5142f090708e8950ed8940f208417fd104b39e325ece19c64453386a2f09410521))
(br 103
(k 7 9 0x2d9ac4f03d5212aa04aac825113cab0bd042764a91882a209a9086a4d1f142e2a9134c4f5759c35ec839359dd744c9596462a22e1784231103361eaa0ec3c76cc10309950170e5066454108c4dc2918819a8ce07ccc81ed92654564995def05)
(k 8 12 0x3953759cb24a8849564aa99ccf1aeb5642404aa80309951fed66a90ccc41b908f43e9e07cec37470426e5e12ce63ab466228244108a0633ba0d40919892b1cb8ead19acaa81347dacb515aa8184d1f1eed8151aec8cc6f70657ec35dd2ff216700c030a47c240317a2ca835410542125190bfbc450495ace56b64198b29d3f4ac410cf5966228cac9422942a3f2d61ac67a7b57d710305395d)))))
(br 141
(k 7 13 0x2a848312c87baac5c01849562e33c3d030f9522977092a45ce5742e8a2960a0060f9772ccec2fc5964761597c3e43c140303c93315563092ad620a8fdf653c0359a646218dbf4311f755ae8312c87b8152b18d5a88b9f8094125c559fa787e07e9643c2414109f8622d90bb84259a72ab1827c7a87da7150302a5b633f1701)
(br 121
(br 102
(k 8 11 0x26482508084b070045c051781e03cbc3fae07d89a849685e2c912c3cbd4100e960f9876d7394701097c21194904019d83f4053c032f4e3c2290fc5abd0f00a7ebd410716e98eb28fae38badba760212c61685a074b0bc76820141f7630103ee4a37bd0720607234f03ec40b19d94250afc485a5e123206a96448bc641c0f948b80207d64ce23092245f5e128d4351f4b2d0bc7617a25bc43f03b0a08338cbb8613f4138427009f8566a1e08c4e760fd1f050d)
(br 120
(k 6 9 0x8204804b45b0763e822d0fc6b1f072d65b0f050d03c7a0723f2d63e0b84b0f103da82137a1c817c24fefd945f95b016300c7a00e9c048fcb5de94e5b0119)
(br 100
(k 7 10 0x18c3203eb2522b0f2d44703414ac6c1340ce439290bc36134e40c0508ec60d1f295901a360c6ba2d3903b500e06828d8720653c3909bd032b1f91ba2b0f09e5e611ee863168e246736a014e44fbd2b037d)
(k 8 14 0xb41c190bc3e5a1e0247402de8c8ee1707c24b46c6318c7ed96024ffa3f2b20b27ebf218cfc2eb18fd083efb6a19c675f95fb0f232e20b97a0cb384ee831ae84acaf808064056459295f900c0b27f6a0219d7e020f6d6f40d7e47cc07e808019f3670e10c9c863e124466f40c0907e91601fb96464b032060bb2721cb3831f08188e89cbbd01b57d01a3d0341c02df93abf2028fcde8d82d070bf37e27890322fb7a1129e23fb7d39032ba7))))
(br 111
(br 133
(k 6 8 0x2308246aa1024662245f69c045ba288ef40728aaa461126223a269d140448b4c3ee8b7a322469cd61f69c6202552d)
(br 153
(k 8 12 0x4b3d970384e46a50baceb11e5ae270091a78509081c8c02bd090d40147e4fb4e19988bd096b0709e6a158bd7da735866620e5ff220848c964b855ad4b91a28d74a005145907eeda3b4b234f0847ee11cb44723070084e9822aaee8af232b7584501a50c6962ca29637a72b64e52f9395648d3c01ce43d03d0918b57a108c404243dc2caa8421aaa8e25907e839184f25154620e02bd1f7)
(k 7 14 0x421888a3bb3209f8837a081b57da7108c4041da5904a1b1230022e08405a7011ac625e120380f074b093cb31538e4aa154c54ee63f084551098e9849a9685e904620e4e07b36622843c4841f309edea47028fc86cda9c89eaabd7da7010390518862aa0290848da610c47c53cd58c00fd3927234f3f7)))
(br 161
(br 76
(k 6 9 0x2f49cdc06bc83703919eed823670341c235531174f23ced807795511c5240dad382d0b81c07b7811748c07a53101)
(br 101
(k 6 10 0x464a370dc620e561b8b1090feabc1c54aa80401073fb3b0464a3707f46a0907470dc410701aaa7ef020697a01072f)
(br 91
(k 7 11 0xeb1883523210a90ddd2a4ac622a437240c9a91aa812170121781330b4da2f9785b02ce156863c18a0d283731d0810a3ee8c43e405d1f74a120b883f5740cea8ffac8c04552fb6c1fed95962af310026d6f52380225a1210717e42f2b084560dc84090bf5c0802eb0dc0e361b8d4857efec50ee83f4a1eb8f0aa360f98af6c129a9083fa19eb23bd)
(k 7 10 0x9a7e0d0fdc8439894fc4296398955406a08b44f0cc258c0425863d918ccc262c2db1076120daf0021597adadc7ee420e1cc6e560bcbf256024fd7c2d03c0dfd81fa50f5c783703d086e0781b7bd))))
(k 8 12 0x6a4d007092d01c553523094473504de817ea91592471fd3ac634a18c1c240464008d6241f3adfdd027601cd421759147d1c1881cccdb75b386b7a5e0cf025e20c704764e1165e356178b5c7c04c1350bd2207cacc8a3e120a1a007bbea80aa46402b5b0f5512cc40fbaad54620f996c84041c1162556a4345e84fbd251901f701c6adfaaa0fb80c48b7072f07c0e0087c0e0cc1d872d1c768abb2334b01caf72e885d68ab3673b0d4179))))))
(br 76
(br 182
(br 216
(br 108
(k 6 8 0x90cc4c8d09a88261d07426098f8788348980e3a7b42462d09c0e20873811d8d07694512bc5bc40bc48d4403add90775a51b70901)
(br 114
(k 6 7 0x1e87c4d93c43c81791f3204f204812130d3d11c0a02b7ba847ca41e8e8240fb7b93fe8c0180a261e23a05e79c409e8254779b539)
(k 8 13 0x4a0703dcc015188901b52702326808dc543713778f827ee8c9e21e2a0a9b8014568c3c6e4e1b97a1ee66b97a074e57bce026f4736ade25a9e4e6778fc7983e039fd85b028902db815354748c692b5753c02aeabc4702b484ec808894f10ba024f16c8dee3fb3909b037bce07ef40f84e3f48d56a96dce6d40e9c0a9b89c2f79e6c0fd08b57a521bd4bcc6f513c6079c04912054f09ae84f3fc9be3d6f18fd152ffe2f3b723b539036b)))
(br 206
(k 8 13 0x6d9ac23ff0ca23a6236c94410a862266a0e74e020069c0db61689a02623b023c8a3a7150b4db0d130c4d6158c47a5539d46034e3a0c54e26358c4319fb36c623e600c620e5509f6de22788f64069c760423fc74c685b41ac01a7250549ff7f71f9f7004a7250fb0543c41311804db0086bc863420021af20040c6d86bca0854a72a8c44e04ec2b06ff2b00ed4e400a084c4d0dd39508c918057a06beaa1544c01150736a2b03a704f129498189a35133189)
(br 226
(br 212
(k 6 11 0xd423288c958c40cd386a278c958322693c337e629318ff0ba9e1fa00a9cd600ae8a806db1880603f4e76c627a548c5545d29f0ca71897a94e31d3010c77c744fef)
(k 8 11 0x350402afdae80d41104051da7aeec8cc0523475de46a0c584f1901aba0a0e8822080832055d4f10432050dd90822d8d3bdaa2d3bd745c0153955b61b1605a5d3fc98d08822ab6d74e4cf0c2788cec2b028ef01a79dec8db4f5fb0411923104370c66076340fd095e82b092d0821e3280b6c362e3c1f36cb7860047c008fd3875df460e9deaadb0e57a025574c170ec0a13be06562042d471d0ef1f0f100ed2022d093151))
(br 208
(k 6 10 0xb41a0091a1703d5779b608e3e52dbdd3be8c03399591a26808b4c42417c3d541fdb0128e1da873d522876e4c3c4dd154ac35312d13)
(k 7 11 0x36340fd9704d8400b6c342a95968482eef2083b2d0689e89462b0764f2f43f1a820c4b41a27a20b4baca18d0e1998190a80106cb88e6682268641a271a11cab3bd11748d0fb2351ccc5c010d7475f5224032ea3f699846ecaf724bd00b7e80201de87d803bd3b8f09dd004010045a07aaef14ac2971989a352d056aadb0d136d)))))
(br 190
(br 236
(br 112
(k 6 8 0x3217065243b2a476920080c5c75de2489e462483246de2156461f63bd91247fd0454bc875de158babf62f43ec77ba0c45736a70ac89b5390fd0309)
(k 8 13 0xd40c2a02574d2260482aaf2095e01848789b631a1081a7030776ce48c2098809130eed868382e0bae9b603499504c2a32afc04cf4c66c1fa3490c477db0d02b036b03c13049eed9c829de1e8e89e25f83e736a3bc7e8d94019b6fc27c08e66e83fb03d93b00e26d4e40b81e04578abbe268e9ccb0182eda1d814ef08c9e3b033606bbc811da331010ca0dd630109a71500bc0d3808e8320c9584919a703bd))
(k 8 13 0x34c642a0648c0282038325381abc057a3a00454bd008e893de2e0b1250b83f40f54014107693de00c057a3a9e03e5523154cc0a822a554023aef0d07327afdd18aa560297ae65ea797a01aa9187e80fb33007554708f18ff553b23063a70101deee848539ce88ccda0da3bb6344e4db4e02026dbb6a70574e07815b68e9eed9c838024c5469c08c0ed42a48de4ad4672aabd0f7))
(br 188
(br 206
(k 6 9 0x7009c84601df5e839031883941db12c4bd9004cc49df5e87d84bd912ccc09df5e9dc0856004e69cdf3189)
(br 216
(k 6 10 0x9907ef68018d048760fd23d906906f70101fa036b4e0613b27200daf7c20c68e60104dc7a70309bd)
(k 8 12 0x53823d90acce6c01fa120223d9390277c0ac3c54077a37cc44aecd38019b1cb7de4fec0accd04260ba7206d648813d119cd827be6201a46821984ed826198bdc719ec8491604ec97a66827676abc1fd0498e47b204802822ea59981309df106f43ee040153800b2922629e266009ad4e7218ef80915035044d012334e077b1201bbc27650d91981f3872bd2b6b00c61a2cce6c13df3105)))
(br 174
(k 8 12 0x254240a9d91846db5a01c3fa568ba388f466c1f34411e0b66b4041fdb046021d31a31de3fa06a540ba38fea124f736e480e01b1e28e82268191d6aa8236d0125fbc904d03dd23550014d551fd0408e856342f326128caa28e9c548f443dc313bc3b460020709310740118b6c268f64ef0c475b400c685dde0b10f7c901c06475a12aaa20f82b2303006ef0f09e2523e0e9e936f3b60021a820380424011d3102895818c64c4104bbc3151809512bad9b02431a1bb5533)
(k 0 0 0x0)))))
(br 206
(br 66
(br 102
(br 113
(k 6 8 0xe848062e0ba34ef01df97891a778b8ff9de0fb8ead825094546703194f051065577e0c951f70e4a2250640dcf555901a838f071395d0cf3b190d1f719eb2832fc86971a1516713)
(br 95
(k 7 9 0x7065f91f50129a9c97ed18810d8faa8caa9fe0d406aa018543f81026721525026b2aa5fa3e604a3ee3e6a30320205426324a5aa0c0c7d419018062884ac803591f757aab7f83fa3b8184a128684a5535131443fa288323face1dc8325191f715a1)
(br 77
(k 7 12 0xfebb8fc83fe551f307ff4651a7f83f604c3fba629391f91643ee3e65fa19f448333c781f31ff00d3c2509fe7206263ee00ce41f88bf4a67ec33a0ce47e4230fb806ce3e63fbce27806551305941afead4653aaf149d851590be5d609ac8fbf2b7f85504c06151fd83026a2098547f59c030a84a15131f7a1)
(k 7 12 0xa3154150e97e8f983ee0f992820ce47f5bdddf9c0f98fe8030f11f52a8f2b607fc263ee1064e3a77128fe96f9c57aa883090183e6323eedfe0f80339796781f7151f32fd3b02a0464a010f11d1fd1541d3b87882a1304c2a3fa4a1f604e3c29510547f4ec018fed782a0721e23fa3a3fb8151f12e482a1e27601c01878a88e8131fd250fb6706425038e84a263b86c020603a061e21f072771925151f7a1))))
(br 112
(k 7 15 0x7e5e4eebf06c83cba107e46ec4da9020a9c312a19d1dd03b5890fb9ca03f3c3226396045d0084d0927f2c481acb7f8833f04f13fc647ffb5830389a1390026e81afe9863fa1f71e43aef0231fddd03af01c84878981381006240d647cc01e26ef592fd01e5e77c4afc83a13a15b019130e40dbfc01a848d7a4caa4fc409de1c81c4a7f83743063fa5083aef3faf2b)
(k 7 12 0x9501a7e0233b3c7cd104d444f100ef47dc075e9587ea71288288f89ac8bf3f56883c80cbf5c63c135167023e715c79457f3a1cea1cf091e4644a8f9afc13fe043f9d42063ee721c85f7a1f8ebbc1f135bdb)))
(br 56
(br 158
(k 6 10 0x3bc06721e0570615ac899e8590fb9cbced83ee620380683df00189c1ef9482f0f165ce4ada84d592b03396b0f20f390590f13778a21f72fd641fd8303bb55)
(br 113
(br 102
(k 7 10 0xb60e06bc80e0241d8dd301cf4640c1cc183fa5a16e34254f01c7f4641a2aef05a833ff5085a0d107be070b41ace731fa418aa3ee1987dd64679f89a65b035aca41f71a544e59f6403d647dc2e6783c46933cd4b46fd03f3c359edc2d33c3a1e241a143ee074cf67295139b113)
(k 7 11 0x71b0b28357afc87ddaa80087ddc0319c4cf4a47700de4039de2e0634899e84d037792a67130f390591f1377aded8520faa78a8c0522706a3be0262fd510fb87d4a59c57ddaa9889503ac93a83df09509f392b6a083be9a950b41cac0ce42d09af41bdd7a9a067206ece267a0183409a7fe06b21b80d9c4c7c1395296b))
(br 203
(br 77
(k 7 13 0x1cf584d03296b0ab7629310ab761bebd036b290063aef07f4541fb304a2833ff508990879db03d546fbb976aa621c84d1ff8194b5952030dc063aef184ce168fe8a84a030a8990c7e8eb00ca5ac155deec0329314fb6f10f3b63100c03396b0a26204c9e06d6520548c9e4199c4c9d419de15671fd0d69e35e243b2035dcf23c8e83e79130a8ff809790840c2aef1b)
(k 8 14 0x1341a01004a9038d8e6072bc05dc741f130923e01ef0e701a701fd0f18fd07f764191b2115001672ad383155bb07c02520fd86e070f1009081e016d826b12139790d64a878f9826804c79f21f61ac437a011d4ae781b291f04272f2248aa3f62d00e2a039380ef272268b29f6034e0b28355bb1c8a455a70249e17d82e7fede203ee5113393b89e2327b10d908788185b148d839036b05401cf001393b81806b1150f12104c4d03052d621151fa1))
(br 77
(br 230
(k 7 11 0x6887f66414484548c129193c21778b86610918422e2604c842681b597639550aa738e04d26b42a898b46f56d8ba884ac8036b027b24217a0c91cc9097c84b2643a4642e22e9544b0063a13232131006d700d245c551444ca79a49089ac8fb80300ce4135740ca5acbb48813be6220bbf6c250558dde2482549d913219d)
(k 8 15 0xe43616c723aef3d0e5e76c3920d420fb96506bf376aa278a8c0fb94b3809c1a75477c30e0d5f76aa62107be31de8182b2ded40ce44a8837754efaf40ca5ac5799c1359515ea0c020980c4a7fe0046aee030ad080c835dd041b8d5dc1fb9e818ebbc318189454418fda842e8640ce44e3f4011a8631abb8e83fa3d03094563cc4f2755e464688309230af723833389a88250967d4e49e2664690439131f704a7e2129c8feec8469040c6e5ee1ae7806c76e1b82a46411b21))
(k 6 9 0xe80c2a36094ee1fb8940c74312a89854f4036b004771d0986a0638423771d099062a4a1dc039e818e84a03130748325150f121)))))
(br 46
(br 102
(br 68
(k 7 11 0x13c3fa5598cf407f404641a119a90207f4046a463aee0fb8692f6701ccfc2094646aee2623cddc3b1ff01e20e023b826aa1d3502d67132f05c096710638a0c7dce40f987d8bc2474f40c08c943a660e8fe811c79ac4943ec1fd3b2d40d71fe460783338503b0608c94011d7120f34e708dc499209997c8fb82f1d0686903130bc0389196715)
(br 113
(k 7 10 0xaa4ff37f8677089bbc0f115a32fc25e704b7f3f65f806d69fe6ff390922d3907f426a2bd013150f109e061fd1a97b97f235cf6f713c26dfe560c834850fb8980381026ce4a09aa9c8151906de83fe3bc5cf43fa05d643f0e8b12fdcf6713511f3)
(k 8 12 0x2a87893fc33cf23a77e7391e4588789e5bdcacef026d2231d094547cc006150f11d1f3054ad5e200d3c832889d88261507cc747fcec00dace43eaa31542a0fe99c5fac92081959ce390771fde717ed1cfd8138fd4798c76e04e3f43fe760ff93c2615b7a856f3cadfe3bc2a7e19c3fe264a5797ace1f7578a3cd6e73b94193b1ff031f3810943bc0dace40d44dde128bf4567ec772ab7fd1855790a81c8a8b83eace060aaf232ef00c55bfcac0300cac1a89bbcef035504c1306872bd1915251f389)))
(br 114
(k 6 11 0x1de1e8813d07a240caa44d18776f537ff380cefc5cf06074f47dc0e84e44a93bbf1e0067a12135101737ba440cf6fc3f284f4817902632ef89552b)
(br 100
(k 7 12 0x1f5f707d2a0619b7cc41e9789a3d4a81c4dbd032b03c0904cf7ac0bd6244d2f40dfa84a1e709a3e9513c77cdf0bcf59c592051306ab6a0bcbdc6ff8905eab54ff8105f6e09a5f3b63225606720273a17954257dc06af4bcab9e0bcaa2641f79e8b20ec187226dee689f64ff2f47cd429e20389ddf5113fe0c8f704db7814ff39136f4ac1ca0c7c41f381045834da15503bb)
(k 7 9 0xf4418f8bc8a18389032b03c01c4b2ed40f1e450c4db889a1b1032b392fc0788180f8c195bca7f82fc87c4f40c2ce09443c7cc03fb06067b43760fa9443cd7aa83f671f309fe66a30135183df0b177a1286bd06ab7637c4dde03ee9e266df039131))))
(br 111
(k 8 13 0x67310c55444aa9580fb99b7cc64407dd3c4cdbe0f883e70203aee7b42ab760673da15119d7a3ee03ee9e26628ef83b808fab3989483ea2b03eebd418fadd8008ff8f44e9e213c43c4ec19c7d47fc7a5e07d5562473afe83ee3eb023e61dc4f14fd9e97e95e61dc64ffc071ff0d44c7d68484670463ea42551a49e191a44c52b394a0e38918eb6851591097e1f5672ed5428b396493553b0d96741899060fa9459c711f71d6d81023211f50f6fc935589a7)
(br 101
(k 6 9 0x1541f8959120d47d53c47cc843103faaf552b3ad6e4cdf07d42f5b2101f52b830f9aadd83e637cfc1f73d3116c84a40c909540909b383ea1a89b6801212a8016710954ecaf6d81a7)
(k 8 11 0x53855a76d04a6d3d0948684039cc6c1fd3f0fdcc67b02109781e24d07caa212f0c4426a043421f66d03cbcf41f29c1dbe128d45e426d85e449a90aaf0898211f5084e2bd5b0d432aa084a421351542321191f706a0960464847f42a4f4349a2276caa03954bc642848c84d44c070094a75ac48db4310042308c3ec94868419c04ab4e1498802509a90c09b65518978ebb83e830bd063f60f89c3c4026da9c0fc5cf02b62b0f9909b62f293fef))))))
(br 66
(br 226
(br 112
(k 7 11 0x1aa0bca83fa6ac685c5b09c9012f2158191ee81fd09e185fada512240fd2fd03fa13c328b7f9c96c0987812f20ff88c260616834236d28d7826ef0b47eda3fa56ce07cc3205d74823fb860e53f031f304606721fa3ee0b87ee07cc567fe931125a9a06120fc27bc224d40bb61cb3c479b2541a0a0e424819b190f03fe51f307f3656112c2474d11cd4891939031359)
(br 94
(k 7 11 0x1925f24aecaf4244d8e4057a32004640bae82bbc1f132fca21f70045f91f0023f20043c3e9fe5eb612b20a83e5e7790404ef3bf0d7e00e99de3e13351de0fba08d8024e4693c265e3203cbd2a138bc1c4d2d89a5b2f516f4c4f268fb808a25b3bc0115a11f0901b19164820fae868a89fde130567)
(k 7 14 0x254010cef813050043e12b20d8fcef1f6705fab22883a131fd670029f3674daf47dc3c95e1fd3f672b0091f02898e20fd12a261fd8b1f707dc3aef0147e73a847c4c0fe97e8321fde715bc8dfe1f95081fd2d5e83eeba0fb8fd43fada5928426c7d9779dc63e405c3f9c56a16f70367390a3461f702426b20f8073f1d0ffbc051f83fa351f13675bdb)))
(br 216
(br 102
(br 151
(k 7 10 0xfc1446590941d12e383fdf8b1f7011818e8460f06a7206028c92e3c181f52da88831fb16c3ee510d07ccfc019fa82f4f71f707d43f21f351392fd20c191fa88e2fd10bc7dd165f539e705e1f60323ee1b1607f4940c8fb978788ee2fd07dc2f513903a167)
(k 7 11 0x3f701b1e1fd0ce1a3ee046ce1ad10fe800b3868fbbba08af0659c7f403b3a783ee1fd410645123278360cb38fe848183ee03b39066ab38fe8c783047aace338fbc69122f0902407ee3a2c7dd8c1ff11a05675b1131a1a8390667050d5aa4a461a2a047c71fd83046a215681e750b680e8e3face0a86e25190683e65b07ccbf4459d8068e2fe707f41ff03a1071f71d))
(k 7 12 0x1377c338a8f8821d164631f70bf43fa1671501164508fbc5817c7813d91fd0194704cbf647df9d42ce05fa1213510099cf3839030997eb38fe803670ce3a023ee3e6338740fac83ece26b7b6004bc80b38fa8ceb619c7f68c07d9c13425060fb38aa8d185ee3c187dc3c80b38fa8151f0b26715015b2fd067b38a80867268dc54263e0e83ee448944d1f67151ba165))
(k 8 13 0x288d5118fe812a24276823ed3b47f5b4008e83fa0ddf8a81dbf074150eea8fe9080e4423fa76120ec0c3a460bc741fd0481eaaae3c180fe9ced8bd156503fbce0fec0aee0a8145e2eb6433a02fa2516a8a82fde155167ea0aa935ff1548c634ded0aa5b2f118d362d442564210243e29d1349e1577875b7640f9c820c0456843bc06ffad94418b9063f22ac240679d07563a5f2779563a324ffc243f48407ea0c740b8fe827bc2fce18121fa830355c71f7)))
(br 216
(br 56
(br 184
(br 102
(k 8 12 0x23634a8130defa7980613b718c8d318189433818944cdb0a80e021df3c771c8788182a3672474d91325a10fb19c236fe381b1607514126618267060d08cb6035e20099c0101e3a2edc812d8bf4d606d08d9d84606b385d119c9442341ef9924b00e031d099197fe38130f100813b70d8b01c67030824a078a04759a2084c9f2cede2778646ccc07ee4a74d707ee691a071444d9c648e823c90fd4eb34bfc67b28e4182a1c818cbbc250541c342dc51d90d67132f)
(k 7 11 0x67a0ee5fa1e3e66f87ecb2b63c80c019ed08030f37de79ce4005ff40169291df436aca002deace0042df1c07d9e7033901d070101b3a3d38078f86c540547ca4940f37ca4bc339eb644fb70ff881391be5239a1231ce077be26538e738a4ce0c0dac11dff574061984f3238ecce04011f19b07ee135d00c8c038ebbc2903016731))
(br 182
(br 113
(k 7 9 0x1c1d06d2842157780e3a3fa0e86e2a0c81a7842168181feab0347d0403038ec691ad5034140e80af41a0e0d76e72063b81e2a032d091ff4d203072065207b28b7079c96f6c019a544c40a39e72ba378b660c6783c0f8fd6f11476451b70d2113)
(br 167
(k 6 8 0x9c02a5034240cea85a120613c640f024d11a5ac8c7c34540927f79b6539ac0c350a9183fa01c79de6d8c44332a3060d13)
(k 8 14 0x31ac423a9504609e79565597bcff8369e63a09ea87882609e7a5409908a2626a2340c0191838125a0840c4c7604131fb81a1305426018540d09cffbfbcfb8fa54ef0987881a0684bbc0d4136c0621137902695cf0340200c43ce72f27f609a54130840c3c42908544b601855ac211fd1fa105486bc8484f31f20c1af282ef0423e311ac0c4e04ec090690e40c8c741c094107c3fa2ff8ee461fd092d012f21503f3e237038d0846e288d4c45bdb0423fa108c544ad6b031347)))
(br 192
(k 6 10 0x3b84b282113084ef06d4e2115a3092fd5105e420c642122aef1b61226b60ed3c0291a949e2aef00c0701a38a5030501c0d05169784856a382a0a3e04a0c0c528484f7c7832f136b)
(br 188
(k 7 9 0x20de807128a9189a3457454831aa508c82072d621d983131ac118360283c7210421369cd6078f7a23c518f30df2a2f7c17a76d2d600ad5693b0033b6bdf8f06b296905fe76ed2151d909)
(br 180
(k 8 11 0xbadf01d23091bc44c87b4df1c8264232426bf640743e7540169cd77adf5d0c41d94af40ef7ca66c18534a44de7396b0300e120d0940feea876460e3a6f84a460288f644c871c2fd00ce40dd082b6aca0e9de1399006120189a89888d4700ff13254c81b09099dc781d090748c25378b644d44064947682064944c01e843ec7f9471d8e8fe9082315104211d8d0843b0e4740d3c0a908414d03096b33)
(k 6 9 0x4618a8c27648d1183a8b092134c46118236b2deac68010ec8c847f418a883b236b01f01215b0933af))))))
(br 100
(k 8 13 0x4a74230e4bf40191a788fb801a29d603094d0bf47deb4284860c0484e64134d59ed0034d09244006ee463d2684afa821154f18333c95650741c0e918f5bc41da08420e60446063a3fe3ee6601c431a1bc4cc26bc09a88061513e4834f70fb806a2274205403e58f40e866c210856b361f302a4342ca032131521057ac11934242ed6a784c3d2b53c81130bd35bc4131748123278a7b90209a6d6db8134d1ff033967)
(br 108
(k 6 10 0x19c83331f501dbb9343a6706af0274265025a610898f9b3a88a528536218f309a82008e8ff9989ee50b2936211f3671f7)
(br 102
(k 8 12 0x19d9451a30744a671f30130fb6708c26a21fd013675109400ce6259c1d02a3ade2663ee3e65fa0fe872278ce3fa1e213c2703a608e1a461fda044c835799c7f5dd5e2de23b43f43a1cb3db8831f5072ce3fa19a3a66671f71ffe7076cd1d08c3f5da28d781307f4271fa1ff4cbb820c647dc541ff1bc43ff06264a01f64a038307f413145ae7ade2278b347fc7dc74cc128a8771d09854ff4154b002eeef08d1a2a1a4956e261e216e721444d1a3fe1e21181ca2093d04a0f18fd0263cc131ff770367a1)
(k 6 8 0xfbef881773c87fccf9c018075a01998fbd08011f7288bf4011f50cea20ce2aa25fb46054041fcba165)))))
(br 151
(br 192
(k 7 10 0xf2060df29394e40dac0c8797606ab02759543d3ced8550f129c1526b5954e40d1c0cd980d0f095a8920fb7caa13ca6d994ccdf0725bdb358f94978150c8a73581ae9c86e0e5acaa06920945e190f0d05)
(k 7 10 0x239b63130da2460e1781bd6db0414929cd6ba72060a0c71c5d3300f49c30ccc401e18666246aa1a434460e05e126218ae833db1346a6247be3ee0db19c30d3b61a0c4f4c31f5d8526418aee1998539ac0ce4351acca5e5a0bc3c3c9ced86c582fcede19b6a7a329db65626c359e9487886a2f2d315167))
(br 161
(k 8 11 0x2ae480d0736c6202660655fa223f649bd1230c4cc0688f4440cdaff64af6199838625a8c70d54038d8ba0203bd850ba0218aa801c7230060245cc86de18c40574cc53f39b6a7c3bd36cd601fb0199dd8a404c77c7dc0300e7fc039f100cbdc9e61b80c0f9e1a41c168d8a8311fb75bb8521cb581c08e62681809193736cb565072f002db18838122d371a2c328b798a212104460e722d034767)
(br 121
(k 7 11 0x812040cac04878324d0339040818bd677c0fbf381ab23e52d60ac0d5e8dbaca35abac06143ee1468c0b4ccbc365600ad23e015a404a41f7b5670325e0ac0d29510518c6a190641a0aba318b400b18b51c372f03414256594bd3383fa33d7b7a81f723216f400868b59cb28e0e57b0a0825d1f0d67002c6195905a7)
(br 111
(k 7 12 0x11a2ae19985dc307f62c0c958c5459c0ba723e5ea4e689a5381fa529f1e5f9570e142aa9f0c1fa2ab7cc47dc170bd290bce5ad3d6400af47dc2330d9c6b0ef7629311f733004052494e0223398541031513305b168f0ac2d315167033495ee68eb39158a63e145ef383f401311f7072bb550a44d396b5909)
(k 7 10 0x3954118ad44cc5ee69d62b8f851aa5e46a39d62b8f1be56a2ce0fdc3f7b55d2f6c4d23ee1fb80e8e0397ac8120c87f47dceb0e4a4190ac240b362ad7c2856eb6183ec36703fc3e4907f45875e002ba62188fd8fb9982e090643fa3ee004e401670c55614550083ec367034035e175ff4311fb1f7337941))))))))))))))

set_option maxHeartbeats 0 in
theorem closed3 : ClosedState (140 - 5) 279 (0x40004500100000000000000000000000000000, 0x101011000010000000000000000000000000000000) :=
  (br 180
(br 160
(br 92
(k 7 10 0x12dfc77d512c2402d7d85a7e6360ee1e1b192503f63f13d0741e24e0961feab5301ee133ff0788c878387fde0da343ff1f8485d9d0bb3abb3ff271962f8d9fcbd48be0757c1c071f80e3f1fb5309ca62983e58533f0f84e03fd56aaa609cbd5a63a0eba2f86d5f9707881ff3baf98270793bbaf01)
(br 84
(k 7 11 0xfe541eed83c1c3d0fe540783cdb68031fca87e0307839987a4bca8190e8183c1d9c3f01e5f6971e41f1a1243dc139d098123453770fc363ea9ea018a611daba6321e0e0382a2653779de1281c657cc95039f89eef83f3cd492e67dd8fe17bfdaec074b4bcd878a977254242fa6e3de5c6cef3b8f31a03dceb1e02e68481cc3064071d77b687e80fbb1127fe3f5f8f70355)
(br 90
(k 7 12 0xa540f07285b4038fc8071f91fb07a061ba125425010041e0f36284f4ef1f03c1d3c4cc17dca80c9e9e40c190f076705c0a12898ef098ffb4cef119e9de132fb97027b20b87b81fa17c70914e34128c802a6ee008530ce587e43c190307df)
(k 8 14 0x3f70fde85dc6c08dd21e2060461e2063f201d3d6d5e4070f80ea9270240e1fb93da8771ba1cb0e35e5f0fd95f24ff26efd4be61ffafee58950ff064ffc0cb11d41ef5e031f90f2d40fe701d4983f680f070fe7fa9d0272fd0fae5a5f6ec8499ff38013f09c6ed4ce6c2f84ce5ac43f9d6a658330fe72f92fd04c87f38e7498f0f7cd3b43f77c1de7a06048d97984383de5c067ebe14c044a819e825ae8084e067e3065c12271b05f72e090380e3f727cbb5559f02d530165))))
(br 196
(br 112
(k 8 12 0x7b0c8bcf2c010fdc6c76b8832050166d5f1ee06cb43a0d82daafab871a10033f01abfa3742be014165fd19a0b2e1f80a0e960202c24a9191d58235e6828d8054f04c9e3209cfc7acb1d03b59f09713fc0d7ebc035fdc6c061fdda636025e40e4ed407f953a6361787c4cd050143f43c5a8e857cdfaad70407c6fd707b43f43ff05cfe3dc0e6cac02a99563a5583dc64078c8980f07548770b010908c663a4b4171f10e8483e23202b3ff771b11eeae1f91587828686b03153a61f1b4fbb)
(br 182
(k 7 11 0x2e41f03c1c02521a115d2264a804398b73c9e7020bd41cbdd22e3a257345fd8cbbf0c0c978823de2617d5c38af889de560e2c3b730e5cec4bc7cac8b4a434140b01dcc4285e5a540bca6dc07af1ac0f725a6b8ec27b104e76e205f65ffae87cd01a022a55c9f0c1425094f422928088230d75722f3b07194f)
(br 192
(k 7 10 0xc8f88e9c7024e929026bc3dd720f51141784a7f69683e263f4804ecb1e3e42d55d7d42f12cf253e43d7345f543876b9d90222b2fd13cc325d93b7f89f237d93cc4f307da284e4f9b77f9b50529e29b1f933c105)
(br 202
(br 167
(k 8 11 0x4b328120d913101a76092b13fc0057ce3dc9feb557bb00335d094803a19f00652024ff40b4b0188c989fa04834d6bf606b8dd8358fc9489726618d6bf671bb4f13bc2b4b04c6b0dbb577519435c8a84773281ed63f2522d542ff3760681cac935a87f96ff5a958d60fdd2e4cb507ff6aff376ba5dd7ab835aeabc076a6480632523280d1929158fc8120d00b3b0c94a7dafd84f94f31d89f5e174640b3b450322e039ad3c120db77f99bc1)
(k 7 13 0x452b80455a9838072b13fc0157bb01c4b12d5d4c4b08c7f64f3c92292600dd8ac0709d096a1754e4d5c459b7f90fb02d3657017762b2b89e1fddbcdbfc9de0976b5003070597f87ee9f29fe0fdc45232ff9b2845203cf8564a88c98110440c1eec00af982b0fb0ad2e4d5c114fcc8e1f607c81996bb14b588a04dba5cdbfcf69760581cac6ff03d072932da84b232b9b03ec094b57e31d))
(k 7 12 0x64d79683e21fa0bd5a60e07e92c2c74cd0f882802c7c4a4561fa01fa3b0f9c1057020fcd050d10400e04ef0cc7a832d70fcd0513186962988a5206d3ee41901d4ebcb4327b4070342ca45c53af1f109b17e93fee427faf8a45be497646118a76e9737daff231c2591f6cdabf8c7426f1d7ec05dc9363d9d5bff0dfe414095781229d796801c2c252c74952c44e0f90907e39a750d05d957)))))
(br 208
(br 163
(k 7 11 0x499128741c01bc85202160a41c4be6828051103ca53de8c1f0580419076bc0f29a301c298382c3c1d0c8185227d9880cdb69325314e743e2651c1587a995236a6c0c741c0ac98ec530f50ec031d230126c1a530085998921d0193bd5930327b3b2f1033aa0cbd8748c2b14b985f1101c0a5600c7c9907059489b380226cac1ff3984eec3c0c806ec192b0355)
(br 167
(br 178
(k 6 9 0x2b0ac1115d182600a98561b36da1953dc2ea7ece80f92ff03e42307caea7b8227795a7eb69987f90053dc344f9126222b4f73b13dc5d649f09fadacd2b55)
(br 151
(k 6 11 0x4a1a2f0a8168702cccd324bbd9e5c2c8abbe644f7002c7e6759bb2522b9b0da624988d18bb0f55c7)
(k 8 13 0x1f214e387fa63ce8ff8b72f74a96eb251964ab8e7a0f8362c8092859970ba362bb728f1cec071d27d762b5500fb1f91fe9aedc5d9767230a4ffe0694cbdd2a174cc0b0e8021a05a98ff843afdb0c5d4f7593d5ff04ba7c97d43ec974f7672f116433b7578590f9176bd7d42c87ca7b918921d03c36a6e613eca40c94c1b36da27bac856ab8e2e14a158e2e6c40dd880c159e9cc2e6f642158e169eeb20578f9a57abd93dd540f92c4169ee058bfce6239d3309)))
(k 8 14 0xaa1cc242d2419058a6038c8a616da00c0f0d95cdabd545c1642c0b74abd5424490f52c41674b680f74959125d2aa0082692ce2e5a01c01948065616121312c659881636039cc1605a7d9ea7bd182e0f502e3631a302b03fc5ea2e1303070582e0336da058169ee07c82b9b0f5017320f903d45d23b74bed046121301f29ee25a7e87af1839db8021f22e0880e561eada6600616264a9cc5d9c04c0c3f5f06e8e7c1cd246c4999abc1707ab8e6c0cac1e44c0c171bbb551d)))
(br 220
(br 163
(k 7 11 0x554c1a1ea902c04068783bae8682c04a9008f2010b099b03a0e0d5483f62f87ec3404075ec042f3c0d0543a24e643aa60e0397c3f602068e6f20c47fc5fa021652128273104c3c1c670fd85f255d011903a0e0b07401190053fd9c1acf23a0e0b00cd80b4909416674f0cef86b3cdd819792b5503)
(br 169
(br 153
(k 5 7 0x283cc8a9df008d80e1ad177c03052500602129e876410735b38032b0068a05bb55)
(br 167
(k 7 12 0xa9018ea871b1ac05cb9ad7fc0b3fd002da1a5480c0d01af30370a5cc397987c9524b8082e9286aa46b0b1b0163607920d97c1b0fa954d63f60d9580dbfd9ad242c07a9277cce0ae7cd6aa06f618804a91b176d6110327)
(k 8 14 0x20705957a40b490342f0701c0d9c0d82d5c0b03b3dc85d3d816122adef343d0ec0c0b290f749006aa099281fe3b41ee52d6168a1de536e016d652e2cfbe21c27ab00e1f20bc90b105d9c2a1d56ff67fa048f23ea55bb0b4260710e7fbbf91ff83fc2c3c40d038a439858483f0bb904d620b3d0fb1be22058d9521285e5b592a0710a0ff358581e6c2935b384e284a4072b09c44bf41fcf8fa9760fc99ca5af7c3cdd81f87f99958a1bb6b55031d)))
(br 178
(k 7 12 0x5a05a12a61fba4ef83f60301e1a0694f249ea5627a8be11270927f23bc9cbc4590d162ae64ef9642734950ff1b0f63d87804349400d7e7c4d9fe92a0656aa0a038821f66b01c267a2a72c070f91520f621203dc8478d89fe8b75d06ec43ecd60a1b67c3583cd8912f88936039995ef89b2b55031d)
(br 181
(k 7 11 0xfcc6dcc2c130042d042af48aa26c6c0216925a3b9cc02019cc2dd23a09992160982cab8e03e7a37e94c3ae61693be0ec552cdbc2a1cea0581b2f008685e0d00c741c3e40a8bcac365880c740f0d80406aa06c1a5e2133985e48ef2a93b32b20886ec45503270cd3a7521f3443e0918064e859e8060b737b05)
(k 7 11 0x7a3a17fc7fc1f91581f20d82e7f4bf4aa7a0a0d63a3fec2004940e0cf6e525a3380e3a821884a550f05d27250e99caa024d8a43fe129e8b17fd2fafe8d82918492d0bcaa0185807cd5b3f48e83a558cdde185ac12e5cb8ca2ef8399de5e564a859892a1243e5921a198221fb97190f2549719030513)))))
(br 112
(br 202
(k 8 12 0x607860828d806d55c398d847de0828783a05032b00a3f891a4606572625c891fa58081cd7417820a36014b722b75c63a7e43871ed609183afe3420600b12059e8083f7df0e8160a37460a6e636508be61e2779f8195cf88a0fda48034f0644c5309df00c730987c680101bc827d081b584e4f068246c740271d7ed8607b89862bafda349e136d0993ff0488c6c0ffed46d5c13ed46ca1036b0127fe1fb0fc105bb)
(br 178
(k 7 11 0x325cf9612a360107c41fb050f9b0021213ddb6bc00e6836016d055f57046bc81daabc6d5f06c09028953f971dacd09334da0a7fa4b0f0752a0736560059707ae2976a049120abe020b424158b36b9a71051b1c471a1158c1dd08ff1ddd71f687ee950eb892aa9cdb5039f)
(br 190
(k 6 9 0xcb00a0207ee0a3601b55701a1ea90740cac5183657362340c3da3710e6123d036e24b84f1b6bcd0507473094683a21d023f7cd054f03b59f)
(k 7 10 0x32dce01408c6c16d66c6f87424025c4278ddae08093fd4be682afab80605c12076a0b952120163ee5c0b81fa05090f3fd0341f1094b13c050f88481cd9580782918790143c644c0e818360f1906cae6b0020d9b0f05170143201de59665b581a780203e21e2f26b1ec4e19cb03016e6360987e20179d7f4e205cb41fa059b3ff0f09bb))))
(br 100
(br 178
(k 5 7 0x4f812ab8dcd8ae01cf8170e81cdf3805fae3023d91df11)
(br 202
(k 8 14 0x7781ff1ee0a48b8d71788bb3fe360f46c161200e0481af31740305e097f3861755f825be1919760bf43f253378e7fe068bbde3fe13c4779fccd9823f23bc0e84a4f45c140588c033d092d41b1fb07fc1144a53427a062e3a016121e03003af1bb14a6f1c0d298065e20182f1c7fc0a8784e06471a659764897e99c291f9110dfe4ffbb0a66c6fc8853365fa07416523f2670303f36910324a1285948161f15c161f4f1bb1b4f)
(br 214
(br 62
(k 7 12 0x37f94efd58df8ff23064031d6d4e942b500eda590272e08c264fab08c9e762ff43f62e40a7978c7f97c9497e96a2d46c0776039433ea02cbf49f6fe227dc09480b02f387e680482a3425590019d974ffc171fbc1df291f9)
(k 7 11 0x2c4ff3f113c81051f9290220b22bb16b767787e23652ae03f302711103a6bc40ed432ebc51e61b812853d57f57d6ec36837fc7f8be0dd8019ff8b9f881d9187e2a1abc1285ce07c45cfc43dcbe412d083ff030ffc3cfc402c24fcc32609b45c0bc7f964be644bf42dc12bf7da05e922e03894950301c4a16bfa0583e22e7e21ee00c169e0fcc2c240b07c4813b0317c11f929df))
(k 5 8 0x5e68031346ec808c88da9fe0269ef9b360ab203aa55c8d016de6cb1d67))))
(br 256
(br 202
(k 7 11 0x706203070598e09018d031657f91959c27eb1d1ca607a97d42309ec8569fac70fbe30c41746dd8360382cc43ec964f8ac0db4742b1367f3e26c6d4ec99887fa39a596207aaece8dab80b3165052ec0153c66d5c01dd93a6d9b2b0bf43f2b9fdf)
(k 7 9 0x4c2cac13468176546670730b09006e41f8089c4db98d82ab802b6958634626caf7c0743e39e0f8cd848be0045cc4398b8d84b5d270557c712a0719415b4274079b3e4e95ef8dfcd4eae42719a2e621c5b40f9cd1b05570f5))
(k 7 10 0xdf078b2cdf13c4ceec335181f97e99efcf84d83815beda04f6d9b0b850df790db1fee33f9bc704a9fcd819360391937026213c13be36665600e8c9620a660e62196669e20667e16319b0165))))))))
(br 160
(br 117
(br 127
(br 168
(k 4 5 0x1e5d81fb63e603e6cd3671aa4719df29)
(br 60
(k 6 10 0x6febc5a1c522a81d3f9f3041d1aa05550ee0b8ab87a9b6014be4e28f36ab8a59c1dd4c3c7e3c948270fdb2c27698ff579d)
(k 8 13 0x115d4ce5174806699d19c17a9557d6c4e979cf8ab762d948b62974a7416ad8a59d7e70c3383f670fd556cc1575f15e3fbaaadd86b95cb43c65bebc9483f37e867c5207a852ce3e619cbd4ee07f53cb2f3555b8f703d42919c7cc930abc10f533afabbff8f203d5554c325ee0c8742457ab8be7e5abf2e20a44122abbf8332977e7c3f13abce8aa671b2ce755713e2a8755c3d44faabae08aa14b3bfb889d9f0467a7929c3b5)))
(k 7 11 0x19c5ca538bac1fa8a468e91a650becf40305c3ddf5439ccddc0cf2e7cca39e755c9d0494eb23ed3a4b1fb0695f97597bb9c3c2aaeb1ce70f0920f54eaeabcfe34156343c8d3f0ae55af772d5301fb67cf9f90417c079e27c9c7ecfc7f33a2c3f6030f0595))
(br 103
(br 84
(k 7 10 0xdf078a80f4f56f9be264149ddf1b1320adf1363d094b0f735303ace29efd483a6f80f17f11e82b361ea6a90719c8e1708c1f2e15326ce9b512a42766f64af37e2cdfe52f305f60a1f2510f0995)
(k 8 14 0xe7153960314d2a1ebe27a803f53d49c740f56fa983ed9b62f31521b5f6db88be14c1f6d7e46fa9f5ad81e1ef5b29ce39c1fa33950a73a73b683df81c43d46ca9ceed89d25a9878381eb2b362543f45487e97984a87e8d84ab8ba92a1fa076aaa738aa8b7121caaa50c31b5f90c31b30c0d7e4bcd6a13ec3f9e2fa461afcad4a9e79d013de1fbbf3e06e74548db882ad4e58677f256745f48b88dda82ad4e5809534a87f38df53eb57))
(br 159
(k 6 10 0x6583803292f0a8f80243c51c1c2a8788dbd30ae121e22ed54092be107531783e3889fe9e7014df532b07150f1be1dd54771c69212aee6a6398554977a91b)
(br 89
(k 7 11 0x12a060d83dcc5c7f3543a2e4a8d36c0574a7a1f154a8787a95031303aae1dc2b23193d0f8321d0312c2515e3e3aa07e84c3ae9b2f5407c87e84a38c82b7501ffa5ea9d896e6cb0aae22b0923530f07)
(br 173
(k 7 11 0xe63c8e6771ba90eeaa4a9e818128980573533d12c4aa957053575f2a6ed543cef3a40b523e12a067a3bca47c2acf9d6b619f0c1fa526f99ca21cd9f0cdf3a8e6cf1e5637420e636793a43f7c0f950a93fd06dcf2c385abc6752b0f5509402ca879ccf4bcc155e42a26037bee6a60f9e6a403cbec3fc6751951fb)
(k 7 12 0x348659c39a982853db0182b530c87838175100c1e5f6279502a2607a1e0bd55c6dcd4c3d0184b530c87838335207d5444f2a0f82b032aadf9f2541d07293d031dc019e9567c2a57dc5d6b6529dc33a88e612a53bb88ce1fa526f9d4876fb3855af09552cf862bd0ece3baabf92a556d2b1ba123))))))
(br 168
(br 112
(br 78
(k 7 13 0x6d187ee0da1012161e2360043e1b4302288f061ceac70036a00bebf93a78c12339b1cfe13963a7740106bf823278c80c0109c10255e192f30867faf2340dd5e40580a34119fcbcc242f1014161f1232bcc561ffbe8cf05bf7f0d0f)
(k 8 12 0x59e80c3f5187e5e7960167a020ff81eb83ce034f4bcc3c4480b89a30101c9809c0cff2c4a9f8343d7c07a485c9ff87868060292a1d03e503ebd727e508f20f094f5241ff8f43c340f7280687aa6bcc5e61f2173f9b0f23f030241a3726560fea40cc48fc70b2c2cf40942cf41e85c4d180b3d07a17121e8fe7507ec9eb820a7f6a0209cfc0789e8fcac01216027a4a89cfed40c006dc2c0bcc04e6161219056ee890052a498f434fc1407fb7c92560fd92aa93fb5031b9f))
(br 196
(br 192
(br 96
(k 8 12 0xa3a4fd5b22188e050701437963e4238be0bca2bc1705d35a4087c7b41a36b1603416b7a43f5578a5b42fe996ec030c84302938460e0d8f95f01c1a53ca09e06c618c04470719ed4ff2d4812fb67827678bef967c014be7958206c5dd8da15b9e0b82064067d26dee6084505c1ea0b836a2b5b2be306b6eebc008b8c6192193847bb10c32be0e03ed6e5de38286f2c7c80081b18c60719edbf)
(k 8 12 0x90b9f02ca5bec0436d691f2afb115fe7b574006fe7c0b039487a049f95918008051b0143cf6fe7cad01e1f4722f69483fe03c14fc1f1029e95868050100bca125f80a56239140a521bb2016020d278948013d1f81282cc73602ca02d3ea022281434a6d400f9f9b011fb180f03e7d4041a04834fc147cc6303e21e2462558cef053f1141b26c3c1434ac005db0d3d1140d052d58c067c009055f3f0f01419bb0fc091f114c622adce1910527b50165bfc1))
(br 212
(br 52
(k 7 12 0x1c483c00c48020d3d0058380c483c6ec0f10787e230092a1a7b226210c2c068fd8c6ba030f42c067ceb07ec1e2139f9881625417ac059402c0425437f1014af4f0044ad7d68b816865f64a87ee13d414023295170143d425432715e3a0a84e322e578653c052ecbe93af0ca18393e0caf9da8b5fd07cc055f0147b3fca6392abe9f9d0d11)
(k 7 10 0x1ec887a035dc7ca6844a8788041a52834a40f101ea8b6305d4a1602cafa008c60b3d2540f5498097a92a3181406440d03406ac7cc3f09e437511835fdc73254fe440dab2b0654a03a781fcb0320e7a1ba103e60e958382cfc19284fa10f2c7cc1c7491d0caf4f0b0101c094f43e534204507cb317d0ec29c701c070fb01e5c97963e605822e598845cb0f072b0d9b))
(br 222
(k 8 11 0xe83a54950b0911c2a0283a0e078584805b518c470b29a50107c0b0106694030f80e17a85808ca9f12a1f2eb2b3f09230bd4658f4bd43efa024f597229f01e0e01574050f91f1221f3d0b2907e931ea45a6129d01fed30f052b0d04707190eb05b28084a2764cbe0e228616a033e028059d930167c4434034167a0f19106c1e0580cf87e0c42c059440af80705da81f05f0a06764c0b9f1109bf)
(k 7 11 0x323b65a54051941d2b074a9f8ed5d0c62c2392e4645ed2962c03b28c43d4bfc8b2f3005ad8508b5ee0b94a8aba0b97cf68c6050f516e0a52a2c5e08087d4f8a72c2b00f8bee59892a573e65fe04507cbed4597995a1048aba2f9ed0149f458bc10d))))
(br 76
(br 162
(k 7 10 0x1de39859b60e0e8642a1e856841d0a81d1481b6c1c3c48c8b43804e0c3809e9dd1829fc75a02705d2e3c752a4807ed740631e5839968917f44fddd8ffbb8a5913d0b3103db5033bca50b0f9f19d3a10c1f2c189e41c3eba7083ffaa4f0313cda9d11a2327d688f8fc611c5c4e80b827a124f870b2901)
(br 182
(br 178
(k 6 8 0x1b0fa20c48c1a32bab8807b28686571753f5031a1233a804008024e0f0fb286ee8b90291804050d6d)
(k 8 13 0xec8cea3eab710e60f8c4bc52e863a9c6340f4041ae2179f1848179988a78ce29e7ea1cd2e868d2341a46719d53f0c0588c3c44b85808d5238d006460f100a780f2b1486b680b0f11560e4b858084b83c48c0b016d1041607754f03c43b018d00754bc81ff5f0f2b005d6270f85f230f650a993278029e2f208da4161e2fe9bdd3f6059a5969e23e521ba201a560098cd8560fd6be4c5943a8f86f775dd364716c9fa8d175dd4ff2985))
(br 72
(k 7 11 0x4a148389c3a89fbc1850d00d1ff0b27a8068ff85b7a9833f6023e0357c491d407230f11a4160200ed20b8703e3830a0382c5f66f5750d2902c06b482c067c3c13919241e232c093d070d00f962041c93219023fe16ee890131)
(br 62
(k 7 10 0x5c1854e8c1179c2a481f69f2393a60b8c2802c2e0c581ebba1a3043d5ba4fb1e7402e087a5e70a020475a248071f8c00e3ce80087f381e5e6248090f0d2b1020202f048c050d3185d901c7a6580e7b4201fcb4774d683e1ea1a22f4405e7968fc622c2fa6b4474eba71c0d0f5016d)
(k 7 14 0x3a4042c25748684f1189e3d0d87002160d75d107a017f7194bd41286c887c3d4008125e61e0047b26620942ee088f869d048387c0401eb07802c261c0d750135f30b8201216020d9d316502eb54064cc400834c4f4d502c4615a5e73e1bd21e009761e0fd83c41a038ea9d0b0131656dbf)))))
(br 52
(br 232
(br 96
(br 146
(k 4 6 0x752cdd8360393af8a903ba99c0d5993)
(br 188
(k 5 8 0x8724cbf8fd201a1f26c8580c7fc0f90580c8d04234280b03ec80e0b754352893d98d5d)
(br 153
(k 5 8 0xfd93ae8b8075d4f87006820181d75d41d45c9c035d59)
(k 8 12 0x1940463150852ccfb1885035667c2c0b24dd20f567a338b25f21667d762cafafe8820116706d4439657c17bb254a5019f1664c1e85a56dc0393d59fa8274174877940c67164be407ab698e2c83d62d0b5eabfa0f99942c99c7fc1eabe07f83d67c2ca173487e924d9c0f9c9aec279f759f919cc707aaca140182e7d76eabfa7ea0b94a467505d647518e1ab3d209c1abe1ebca2053e2cc9f38ce2e905d70c85005836b50e2e0f55d59c1b505))))
(br 94
(k 7 11 0x5854e86082c28bb3b360ba1b3a07c07244149d77056405c2503baac93dd8083f07e0a192573c357c3c4daacf425190020d27059010d3f05eb01aba0389d9f32ff6093bb3223add9d61fb9b31)
(k 7 12 0xf1f8950f50fc3c41e01bcab987428ef2ecf98bce74f40361d3a7589bb310190180c48270347fd040080b1ff0d05e90f01a029d0356a77834bcc1edb39c0b4d9798ef174680aaeba56436d404140b2d6540cfc0b0e83f1b018164eba4bdc6305ba56406d407868b2034606d74d206bbd64248d859e9010b2f33d9f)))
(br 244
(br 96
(br 178
(k 5 9 0x2a450b297c04874ea5d2700c98382e82ae5b4e918eba0905590d)
(k 8 15 0x140b3180b2e863ac68ea2540c1b2706ac8b8678d1642459179312e86369645ce32c849e80a1281d0c2e4e90f957926ea5f6579d49d645c758d1c6ce07cac84978847e3368030cc9b38325da7cbe060598ebd653c24dd76405cfefd283da304e5e23d50b29b23180d5ff17882accfc2946650ea595d00b2c8b8280fa45909bb00d6d00f7f8c36a39be130e21835b33a7797492028650c9e05c1432b90d04acaf80ed9275b41f5993c7))
(br 94
(k 6 10 0x3d4fceb750ffe95310d00d5dc7114961e8b83d5ffd2a020794262ce429d404e0a1eb8275010010684e09d43d64429653a09010343c06828640b09eb2949d85214939d0931d9)
(k 7 11 0x9383c013f12a1ea02cfc3c4490687843a77077c078ae8041ada02e1764f43a81a09c789bb3104f07a80c48030107a8020087ae981a02f3c06023fe730f12a8d37d3c0c1de5e2b22e0a0c10bdf590902c0682acc286d0512a0a4a818277c3d4fc1646c3f030b216036a1cc04c7da154a1636035ff4a505ee0212161e5e61286c0586878b20b01a33d9f)))
(k 6 12 0x304c1df6caec71a1764e3013821ebbf3e759c62e413c78e03ff80dae08282617659419c0a12c707ac39d4092e71f8d8622ebc87df15e46092e71d0bb3829d11)))
(br 232
(br 72
(k 7 11 0x6572ee3d3103c00b2c94f67c0d3482c770788160202c0ab91ff0d1b00e77904ba1a3fe771f0940e431a4162e1287c170b0d3d2903e07873a8068f80a0f0e0ba2e530a05ca572eb82034c67780a1a3e1751c1e1cab02c28523482e4dd4fd41d3567a3a83d41432bfa0b80bd20f5e53a4a401b96d11)
(k 8 12 0x1f306d05016747fc9d27fc987cc188464c27604457d9403ae80a076912f02050b277248d0f917464a59c10e0a43818873a3fe12bcb0e21cec8888055a84ebedb871f303d5ba3956b020280c047b0e02d0e767c05e1d3a8243f481e8bc3b7443d2a367574a77c07b0a623e6254fcb53d9f1d601f0585c101cc7ba2183e1b3a036a0153b0a0ff90a9d810fdcf993a9e262ca11bbace31d248d0b808d976ae86ce9d207ca083fe07c343e402e0e4982dd175d85299b))
(br 162
(k 6 11 0x987718174a39c043d67c02e098713f8eb404c3b8f1d240b8ff8c60b3d01290ef1ff1e8249f0e08b3e9fc601c0b1ff2f127d2805c7fd7d230e2f9d323c78e17403225f0f511)
(k 7 11 0x66978a487fc0581524f61407aa7434a56383d405b66c1e83d444319ea58011ff3982e093d0b00d3d9f2147a0f502f1c441404c39d43d85d9001771e9887b3e0043c0d0b9e875171f291d40b439d71c051220e7a1ea22db4605e23fe3d39a18112f139c691605f18481f291267fa0f1114f0449b6513a3fe3a42cf41f2530a11612ca048885d110f90f567)))))))
(br 176
(br 112
(br 78
(k 7 10 0x40103e21a1efa0e63f8858d81602875e0164306bb936b6360b8deae1058687828778f9420f101e2bee16e63604f2c26e2c356c059680b8f697528d443c2495036e6123c83eb9617e70ce2596b4f01d9f163b7f2c6b791303)
(br 86
(k 7 12 0xdcf01018058b21b9e0207d4044e067e01e5850b88281f53f031b07d8903f60a7e059e808710059fcddf96d64140b3d1b07d44f09afc8059e849569ee24a80b3d095284f74348b417c8fd6b51e121323dca9f7eb2065e601417b8242cf4043dcb0160d4b8171f64b051ba3)
(k 7 12 0x65f3802048a2e2af1b00d1f3982c2f96ea7d93eaaf9a11b3740d035a40d050bcb5443e6c1f8086c1ee587e1f1b05f6b21e97f497461f365e60515f7024bcc1c070342e24cf0091d168380a1abee7e0209771a17f167a6c28a1d78bee2f3091b0512d0930c9f64d9798bf2a351050f5f5b)))
(br 162
(br 96
(br 220
(k 6 9 0x1d1688c6b02cf412f28070b5f545cea1843bf02cf4260584d84072f1a527c2fec584f513b7ab6cbf644075f0f512a0a2d098ee1d07176d62fe7cf48b5b0b09)
(k 8 11 0x8b1707a8918be514843c8886bfca1562e1ee87292f90174b3a014b5034eaf82e8b52cfdf80f5716889d56a19ca285cebea522e01e443d5b5ac458b829170bee2135a17e2ce21ea0581e94716889107a59d5b02eadbf05e22e1305c8709c72443d57d40921c2fadac8b8095f05c0b0991c704ebe0b90e3b221ea5fa10e01d68b824710f55f1ac135b10e2fa252ce006c3c62983fe3d0b0f7a53f5))
(br 68
(k 7 13 0x23c058089101077d1f4098f11e7e2fd0f50ab0f506c8c3f0d84c7c58374b3e1e81eb897ec78374242e7a061dd4bbab51f00f5ac7317d291020b3ba947c030b882d288b0b09015f6d822c242c042bd67e03d54a0a7587c5a10ee22fee8085848dad837a919480604c0eec01968064653ba02f8607aee81dab9c15eb6b)
(br 54
(k 7 14 0x2d118d6059e8028b9d4300b4916c381e1b0196cd71607d4fa2fd17e1f535cd9f43d5a9f4bfe2e7c6ed583f559055b01c492fb1ba922d6b29ad171f4016022d8b7105a3625d7fc2d656c02cceb6b216c39fa8237d3585a3b02d256f7407021b39d716b602171e1222e4408b097126f742c056c0b01d4c36030b43f530fccb049e8580cf8010707a5b010b29a5)
(br 40
(k 7 11 0x2596528781236bfba26f768c07b9faa77ad6c6ed69ba1ea05db5bad11b45f2dd0f58b017cea328c6c067380d2cf80ba48365a6da3087094ea48b57ec00117d107b9b43f9cbe4095680203a5dd29)
(k 8 12 0xc71f522f44ad638cb01078c898ead9b7d0fb5a04b44d10f58b14601dad694600dac5d2cf863a185cdd6384be94852cfda8b57d4d94b588b9f00bcb005de6c0b839dc1202c0694a40bd683d40587c58074b3efa3ad4b3e14babba52024b6edac0057dc40048085afd2b8ce94b8600f0d84afc581b02c057e97756c4f10179600bbcd9ac33b9dac05812ce7e605878be9480b7d01eae25fa02df44ea98a616f74a1f68c3f136d6004bd5f43f9c891e83ea7e6bb58b9f6f72ff)))))
(br 182
(br 90
(br 157
(k 7 12 0x4a12b08d2a21609849010b01f071c42d44b4242d04c072dcf01d04e63f964be208b72c069d85a1351691f1e41e889281e2e63c87c042edc07661692dc76b23987d77463ec59970ad7f03e4eaa3627fa6b051b475c309f6fe0f8c5f4d75a0b41605e197f8110712e02730bad51af)
(br 167
(k 8 13 0x164ff406accb9f6b42792e1ab23eb880d1787d1132750901f205dbc38b806462ff8be5d4406b487a0b491422f3ad42a6c9b2b50b4203404bce7cd6c06e881a06b89a2ad42bacf9be869133bc168725d74d22e3e8445ba5d6d7e435470c3bcd2a2225ba5c0400847453d4a08822a228c7df4696b0d6d0174ed0e5fe4f9116d0fa6221d7c44b3a20085f2871103566b4ef0b21a9501c37f0464a984a22205a4898d25909264b227c8bfded3c7d2889e977b0d8f)
(k 7 12 0x2edc3404a221fd7004ec5d490b4f10a070b06a9e9cd442c241d6ac1212406dc2c5c5ff02c1511512145eea491310a4f3ab04c0e120784a1f8fb07883e076bb70d6900c0f1734a811090702c0e0200c4d2a018160e1203c42dccf47415076091b548680fad9fd64d202092e6360d034090bbb808581e0343c943e188e827b5818a27f312f072d)))
(br 94
(k 7 12 0x160980216860b84c9b5085b48e63a02c74278584da5c409986ad0c423a22e0227eae207893ce3c6bdd0f56902d2a3a01c17010d06202fa5b5601c33cfc042c7433c041c070085b4816188381e3e8f85e0e2ff858096848b2388fb876a0f1f42f27d9466fac13fd456a3eaa1007af9bf0053c5f43fa3cbfc8fa10b52a0b519b3133cb58100057dcfd3fe064c015a83f4ff71a11105)
(br 96
(k 7 13 0x1465b294169f8680e9f96f3c243fa1d784e5fb97df3c17fafe8a26d1fa9fd3ec950d89efc7fc17fafe91e5fabfd310cbeeb60a0e8034a13b4cbf4d313df81af843af10d5251bb912815f71fed4140f82da43a2c47c16860252b0203804bdc14f42fd2d5fc02c0482a97f4ff0c482a9bf0393)
(k 8 11 0x49009ec98013d092011d01cb72c4310c430b01779b3ac1b01bae85ac1c4242d2a028f41c95039f88b21b6d89ffd60f80a02b8abc6e8e4c0f8fc040285a943c3f059050d1f0431f010b1b002868f8431f0b1b01ad206828b43e8c02f8f051f0d07ae61f83c042fae6c690e83efa0383a690b09b1f058081cb4242d2780b1b43af05f767a6c04fc95178784d8f936021a951b055f5b))))
(br 192
(br 96
(br 196
(k 7 9 0x2175e0982c7c42901806038345f49d694a7f95e03bf2d07eb8e48f281b5f49d681f00dd816250d91f229815f31d17269fe17c85f31617b8379e5ac0af80f5e59f0379e934fb7b8c74581bcabe0681a0376938f9bf05)
(br 52
(k 7 11 0x3bb4f87ba1d1e1fa89e4382f2d6805894379ebebb4fafa825c075a0b82f1cfd409c943d63d7c8f0b40b3d0b40d7d67cbf4017442d02c7af80969168098f0504a1b0543bb0251ac36167a07a84c0da45a397445fd4ec782cfc58af16816b58e01eb165f2029faad46902f8e0b3ba201814439d8f93)
(k 7 10 0x21af98f2263c9817d859eb9c43204157c0514c9a7f80b23e2c8b016bea53ce21895038bbb4ff6b17c5f4897e80e0b17e4a64c204a447c097e87b165e60a42c291b5f014075f700d991f039e80b790d80e0d1f29934ff0f40a168179b88d82c78528f93a35b)))
(br 194
(k 7 11 0x13ad249a2c167f4417e94a8c219160b3f7f1e0dfee747a7894a7c8f10c0521c7a78ddb583e0a53fcfc42b4a46c07c2c051bad4ff2f306efc25cbe40b8f2f32fd0bce2c1799e85f937f8d948360dafb8012f33d0023e068d94a7f8291f2bc6ff291ba3935b)
(br 54
(br 88
(k 7 11 0x7da45a56a2c148b9319e7e54a14863e016b45c02c5bfc0842a48b41a3e348b41c051a45a244fc3e0a1a56a142d0f8bf8490e854f10af21f43010b00b8083fe1a16d222d0a168610e16125a086fe32e2490c9ed611916930a43893161225eb47f854393a49274979b1f8b0d051b)
(k 7 11 0x3f802c147fc3c01968fe0363c0d7f8b053f00c0b0171ed23f8828780b69004920d051b3dbf00516d6bf948860500f3d9f5d89e0d21949292a01b9f7621c34a47c6c8509407760031ff098f53fd7f173e01c9e2bea7f290b6b))
(k 4 5 0x8b32e888b48f398ead296b))))
(br 212
(br 72
(k 7 10 0xaf3d0fa9264d926dee5fe0b6ad5e05510f4bcdf41687827dbb8d80106c581b4a1e0a03c3c40b0103c369565869ecf87aaf0149fbf8b2be4c44a5296bcc0b558b94ba21681405db9260a2e57a18374aa213c402a788ba943c4986a94936f71f7d29)
(br 52
(br 96
(k 7 12 0x1a60a69a055e21ceafb8973f0bd436dee0387e7282a7436bc73c02c04bec0e279381af92a2540c7f0517002fe9e22c155e87760541b164a87e0207e6b8b5fd0ff17ca0a0043401699dcf04a008597ba54f41d2545c262ac050e00bfa781cf81ea638280743af93)
(k 7 12 0x2f35f9016168be1fb0582e78081600f507019b728e8185a0b9161a06d28287f3801b1fe0a1e1681f3805a573e442dbbeb6b0fa058029f75626cbfc9b01a1efa9f60bd6ca034f4010041a7b262bc740f5098283c406828b43c03414bfd4217ba54bccf644278028713763e8fb56005f5360a059a6748f73947a7dab2942f58f705a16531))
(k 8 11 0x5a27a829f8f6440b48602ee009ebe8eb0160262faca13ef9c7fa11449e43528e71f1886be94816029f8031d254148c07bae448702c0af6521a0942ccf3e80c7f1193ca47cb5ac4f01c740ee580e7a152a46e84058e81653053f10c151f03b961b0b02a1e179883968e70f759940179c3dd6d6375adce521960efa621a01e1f050d17c0e9ff3994520fa843777d3107043cb10dddf4029f8f67c4fb29284a131650b019b)))
(br 72
(br 232
(k 7 10 0x161efa0347c3726a50169902716d31e6584399438588728cc816ead25f204c163a05b4b89e87507ac98174a0583d0b690ea963c088f474658382cb40f5254162ed25f35601b5b08bac990b4a06107ab8c9ba81e0d9d56c7d3103d4bfa0346d6c462e3c8702dd400be84fb1b01b7e4fb0f9f0161e058762d0d1b5b126e2bb118b2f905)
(k 8 13 0x118e8fad207a817690c47a3a1496a894a52ad80705b48733d1d16a8ee81652a59fa83493f241d2a0e9184f1f0749e7a171f56af02d231f1925a02950b4111d0707ea9f61f507c62fa0b46c1d8b52ad8584897ad43a2c4b87a8fa25aeca5d439d285c2d23016b61316a24394aa20e236ea0ea163601a55b1454a227ea0bf74b0a017272e0264eedd4bb1de6c0f0dcf8440d8680b1b095b8b8f05))
(k 7 12 0x14aa23da2d4a9feb67d1fd3a711165fe35979e1da81af7e4fb058b0f027d8e8182f8080efc9f60b167e2900716d7ce046fb163d85d0f57f07d57665035f62cbfc10c3b96fa5e6015fc02b28fa80a2d7d5131)))))))
(br 188
(br 162
(br 178
(k 7 11 0x6b03ea66da9286e7c1ea483ea7e56189d6318ff4fb15cb63e8767e25606c4aae5b0fcae6c252d827a8fa9f95af80100153e78b771cc7ee3624804967cbfc6b12a362557001e7770036a4a2f8dcf81ffa497e81e2fa57820cd06e2d7f6fc1b3fb33456be73e038ac010a87aa6ee1fb8d85fa09974cdd14fb13ec3f2d64b220fd3ec13c0894377e5b5f11)
(br 154
(k 7 10 0x121e025cc6d4c1327d220e048a8881331a581618a99f82615027459107115d096a6251a41929a58391816052342d998bc58c4696688165e202cbc4191f54c8d75140fd6c053d1148c2c2404050c83f010ae1e1b73530f67a17885e2f60284808012f6dfa373e050097b1b53730b49)
(br 202
(k 7 10 0x1281c0580a285b0141094250b49041072b1ce6449398825d23250028200a485c684a854447e824ca5895111fa2898055d0b67e16cfe64ac088384307017712a0a731b095115d1185e223010fc010193e5fe7a0297888c5373490b09)
(br 232
(k 6 9 0x2542c442092c3fcfc20882ba232e095a48c01d2c8a11a088823410109416928620841072b01c033200846964124928023c805242c011048c0549678d)
(k 8 12 0x951fa284111574465c69230461180a080b53494302369670447e014510c23534119c530b498d0145e602d243c40177eb2e79f2555c05f585e5e6b60f65fa1f58ff017d63d9f89d65fb8207c817d7b217979959f9b202cbcd7fc1167c0a167a0fb82165e225c8a1646020ad7cc7082d223f2d62292a0a0a9184c0dc89e97e8815f5d8173f7e18c0a2a1f92a0a448142c041f91fd8560b2f3075b1109)))))
(br 182
(br 167
(br 96
(br 70
(k 7 11 0xbf1f907a279f912e4513cfcbfb8138ffb867e43f37e0183fe36009523fe4f5274ff2f704fbd18f917ecc3afd176bd4cc0bcd765d5e5fe3f85fe33d1bf07fc4e2fbdf81ff1397f8cd7f3fe3f22a67c45d54b7e9b427018ba7e9e61387f2062e97dcfe7fd3fe045b5f81fcaee8a7fc48021b024097f2757)
(k 7 10 0x27f9fc2d8fcb288f35f381b17f45e67a09e7a28f5fd814ff1f9290ffc261ff82a271e6789ff029f6012f71e206ec822e89d8dfa12952ff7f04ff0f03c7f9e05c48087d6c4a97b92b9e570bef1e7f364a587d181bf5f))
(br 145
(k 7 13 0x1bf46909d740416cbcdc5ce1795878046ba3e76024481c2e8247c040ba3f3fe89017f79f700feeb65ea2f79ff1f448087da540ae7e49fe5ee37ea7dd7f24f39b01eca2b0cca73cbd1414da82c0f9497c161fbc30161e561f85f179ad8f8f6410feb05dd1d95997)
(k 7 13 0x4a93607c97b82903e6f341fc8bc4ff4658b9ff22d3ce04a95712b9a54a567fc2f71ce053cc7ec0f4bdc4a894e67b02525e6920249b5117c5e6b72a7e02d94b5125a61f1f9739121f7d2903f22ccd94895058792a7e890faf8be07cdf584a87e787d125e6b61043d25191243d090b5701)))
(br 163
(k 7 13 0x1a0c834bdc3f700755bcce60347c00b8c017187d9287187da7fc347dfdc0388832020077435e40101c03aa0041a5205835f47c3c4ec0d0029e64a3f713cc15008340db71f03524237389e65ee73250fb04ff9307c7e4194f3111f88c023482c34ee041902c07114307c161a3d833aa3564e7ec19069d8161203120041c010d2f)
(br 165
(k 7 11 0x260687d8fcc230684de53cd2a4504c220104abfe0397884c345297f8a2bea47aa02c263e2798892a464a8293eeea648a3e1a07fc2c04ec0b8584c0b974269e64a951042513034922e2543e44a4606a540b84cbdd267fc068584c0e0690ccb13254f30fb10495068b88612868584a267702255240202f87ad8a45c7cdb070d2f)
(k 6 11 0x38afab6425448ecbfc4407010940e0b02c04070942c45443acec5e3e3c99607df41f5b3b89178080f8693cc0f8953ce04ec0ff96d7c03b798240abf96cee4e2445040c90494132f4943))))
(br 154
(br 167
(k 8 13 0x2b4b7f2eb1c0d00bd80ac3c62a67e1fc173fbd878c434e7328a4bf31016d00d05cf80b0d29b51ccacc373816038fd82f0acd9f8b1070d2b0f0640c07069882961dab9c04b2988093e06ca53219930bf62bd577464c06864942a0182c067efc44cc0f43c490acfc6d4c068d84fb912fa4dce224a3486408a98f62b348687839164b07ec5306af9a4117385bd807270c3d1b5739265f113f03f53408bde448b93315d07c1e3d916c72f90b090157)
(k 7 11 0x25571cc4a008599802008028a00a5b68990c914034b070580b7b12412ba026612c1c0b04892ba02af1a248e124c2ae9ec11846cb3d098913298df803369601c345d01456d00b9ea48581a09878bfd1112504509878688b07bc9888391e22a5c2fa2248468aba09015769))
(br 174
(k 7 11 0x7b17ed821eeb2a2d207e013a845fdb4140380ee24a81db401d6f9565a4ef07f012f971254ea779f80422da1479564143d405cd8015d5100336158443d4a2da00816a601c02a61eaaf1a0275f04a4e0793117f0a202b6a525b7f019b052024988b6811c8a6c0477878844021ea24dd425038897e5f08db405fd5c6b0b61e2011264a0b36d260b4ff11515943)
(br 167
(br 192
(k 6 9 0xa900cd80880869c2a9034221e56760347c22289828a549921a1f31603403827508e68d8267083c2ff055c9311010d253bc08b554c1a068987aa4d1288117b08b5fc1d55b0117)
(br 92
(k 7 10 0x115d7f1a4be427d988930d118b1d60207d589506f5a2d043db6841752f969cd1fc4988a0806baf587603605fcc493115d00d410f901affd6692f93ac3115e0845ef442eba8758680bb92a24fac4e1a36009d617c05743b690d2571)
(k 7 10 0x5a9d9fdc47d329881f835ef04e11883f7b0f512b062ca1f9586531102be40894373e9311bf0c406a895cdb687f27e87c856c70fd49fa1f3160120de50353f43e40f91163fc9bcd8b4102b8b75b28622495cdbd8fe1288115845fd5fd3f4458b5d33)))
(k 8 13 0x15c66020d80414c040711571d602113341430533f0721804018390c3100c4405b40d218ba030700c3eb2a7885bdd18cd809985d070821a12f584aba02af1a1d92a920f81c34e7188081e20f8680432988f6237e01c340336da002498883cc84ae6ba8264aa0f6883ba8b255ec5c731b034264aae035d4071138b8401cae264a03e1af613170f04c131f03cc80e63015969))))))
(br 192
(br 162
(br 96
(br 100
(k 7 10 0x3c838942bce00b835a02c783e28f07c4a782dee17b886c119c931f02bfa3f27380933bf05e64a0fd6b4662e7381ea1199df8bccbe4bf4bf23cbce2e7c093045c4084f333fd6ff12a077e5f212a0677828b96a0d82efc262eec3307a8335f3092661ee5f201ee9302bea01409816ff8b00509e509e17c7124cc3dc02f2c78a605c11f991)
(br 88
(k 7 11 0xbb2462cce0123607b8bc885f60706c1612be5fa019174f31ed24becbb48bb84f7b08c4c1c318b454168d90c8a771143e219a4858088e050f5141c24be4174bec0e9e0f5114ce260bee7705cd0160bca67098f)
(k 8 11 0x2e5e201898069e278240517c701406090f55f06c1727bb13c121704c9e173307acf81245f367c4f0bdd8f7ca08a499705c9e7c27bb3308a9e0f51140a2e07a80a2e0e0953c1ea24914cd051727c103d407bc585d05cd1700abece7eba2739761140a6604f295af982fbd892455d4f1743d46702f33d9f451308b3e53017ca17dd7fcba77cd33828497e822aea783d4453389866828d87e166709bf8f)))
(br 236
(br 100
(k 6 12 0xef1700d3c07aa79849f83e22783d754278fd8284f0c8fda29182e02a783d4b43d83dc014ffc3fe3d29ad13e8a662e03f2521ee8f03f2535a5d95252669e0f506c2e0b0949)
(k 7 12 0x5c1b0f500a2e0b938160fc146c255c119240f51145e2c1709d27367f4409416f69e04e377e0949ceeae17e9587a8459912a0a36029143f05a1fe169ffb9a48584c781ea09024ac2704ab803038f64e9e00514010524803b5ad124cc5c010187a8065a96a1602133e01d3c0556892662e3981c0b0109bb55))
(br 54
(k 8 12 0x4f0485c00c5c030084cf82e1307ea1e1376aa2287ea0297ca789e03c920a5f60717049cd27bcdb9423036529b2d0360b02d9e6d24be423924bf42ea3f28be02d266d9cfd4256c5d05c9e5a491140297cf291b5811a289805815759cf63f51ecbe53c6b11f943b3b51493562399c923200eb6024908cbbca124be734145f441148c5a490e5057b2b5da8aba9e10d144c6700c360b054b40b0105003da674503f5b0ba43cd730b49098f)
(k 5 10 0x14604ab8048fc97e94800c25245a049f97e95c78a30247eb6b3eaa05b361f9296b))))
(br 158
(br 169
(k 6 9 0x700501cb40605fc1500cc81f0d1b00c019892f39f5d8380aa8010707bd60292c01455d08a22bfd80bf86996031306bd53fd89a296248342701451925)
(br 173
(k 6 12 0xb435d01629028650f540d0081a3606aa83543d4c2f305a1fed55b06f33ff6a95a89c26a8785e6531e36e6355dc2fbad9f87e67a021612154342a058cc7a078280c0f192513)
(k 8 12 0x167a454300c3d40f868020e087aa00a2c783d01039cd442c24004bea0d89602761ea06c8b010f5d5044c9139b208998b5118b01450a2110f11622021eafe1a178540b04a961e1a260aa020e07c3f889f8cf113d010b22c0107bf84c05916fe02222a867ad8081fea5cbcd6cbc6c1162d6c2c7c34241428ae805928886327038271133017f18c010b0c1750b510632f3e56c83dc00b18021666fe1217d260e004b4db07530f5af)))
(br 174
(br 157
(k 7 11 0x160646cb449f585a0b1b1fc1f03aded8788be0a81d6c156b19c5fac30ac5f4997eb68911f901cc60b9324e8f05441485b1f2ce0a4ec328a0fb19de0d8c82bf888161b0935ff2e4bc40b232919ca39317e88a885f1f35daa8075d051890b1e41c256c5109cec1d8382d9c0bf056c1923306dd144b8384e1f63057f01)
(br 169
(br 196
(k 6 10 0x6706477ca01574463396d688505000b19d80e32da46014643b635d0040e5a22076462d224a61f9d80b1819110648c5a1b43d4378dbeb8b617cfc4eae728db5a85113b0105c1)
(k 7 12 0x6c053180e0976eaae02e4d4605d98be19c98086444490775a0f57504983bad6a170c66836cf5a4280eba2201c17760171e61798d95eb64dd4fd404e69c40702c0e0a0b82d8ccc1242c24190b82c1c1fbba81f9905a497d80b2fb1741ceeb41d8292617056c2f3550bcc119100bcdadbb019c13306c490bad296b))
(br 178
(k 6 9 0x29876536302a3e550910f530708a0e045dd4c04b4cd1adb4170ec2eb66bc11ca2d84457827600423822ea22479417d5cb6038205fe50153117f05)
(br 181
(k 6 9 0x161130866b463511ac150081c010b5b01c02aa0a8040e550e6a611ddc042d440cc4845072f1540f07537f2d)
(k 8 12 0x532f12ff889542fb03ad8a6d75a1d54c1d82cbc4bfecea24a84e3260b0c19ad1ed45d428cc8c348a9879f8aa1af8266619d43b6be0d6ad866add6896d730c6705fc05949ca2ff9ff056d4404033826635c33835ab61de6600d6ad8010cd6978831df9aeb57fcfd4154a802155b498c1933d174bc449927478246a2064a6f609f23382660c80ca7984eba771f3ca0c202a69501f7f64f919ad7f110500e015301c641500e1ea6191ec05440108a0232022ee0207537f2d)))))
(br 178
(br 167
(br 96
(br 196
(k 6 9 0x182661524f97d26037f831601abe937100dbf0154e08530106e6a7c8150687aa4168394c4b0d010033eb2201a1e0ea9102be2bc880af985f878a8c6530165e5)
(k 7 12 0x1a7b24ee45ca7ba8815008b99ca91b5b17f3e916b394d6da174949f2fa4c5c24c045c66a2c342aa91b5b0373ed613d4027603e644be931724e8d47044897d264ff2fd17d2649a7f8931f0ba2e3746b66b0545d810d8139f0357c945f673358e8b19c9df9fa80a959d8279317f831654e68d815130aea39100f0fb2fd5f0d2509ee4f993678f))
(br 236
(br 117
(k 7 12 0x44afaa96a04e7f6aaa1e89b2feaf8aa43bfda9f8275f0fbf2fcab473e174fe06e88b894175a22f7e245364e1f7fb5650ba2e8b2d45f1b12e89471e4d82fd37f81b7fcabe06f4c4093d587ed5fc138952593d59257d555cbf1544fd97f47c6e8c3f499540f0fe8bbf1f1b5f5b)
(k 7 9 0x1e9c27e27e1dc206068b52f551b88572daf8ef06dfcf92a0d91871b01a375229aa42f0a968952304cf609cdae5247ec09a582a4b53154512bef3f07b2b3b1ec6c133d928f613170aebe15e44ab9b2b7f0d0f))
(k 7 12 0x55cd9f05fb1e552b358c75b1953dc01e561a012fd071b73b8f00db307d968af7035feebecb34f99701a016f10fc5f010fbb77fe512e47dba7c80f98f4f728c492b3f56709eee51f35180687cd8fe0fc3c4f94adb5444f91f3a24fa7bc780132dc9de32dc9fc8ce1207e2ceb66b2ab897c8be609856762e8b97f9b3e15b289f2b996fc548045ca31b5b933f575)))
(k 7 11 0x6c02004f455025258d3c0eb1ece632a402548066d2424060a81e1a530aa122d955dc555149b92d00e0d3398e7dc098784a021b514c62489db87508a2b89e9de1e81c4c0c0bf0499754508aea1697b384873530024a094442f5b1f0db969))
(br 167
(br 208
(k 7 12 0x232ef01929110f65dd1178a487c86924949aa7eaea088050c7782d6ce627b97887fb4f75ff0ac226b3bc950085ad97c9a61f1ad24227ea56bf848095b05f24f9ad7f024fe7ea21825d40faff9fc7fa2d81f1f95ff1789fc3ec613fe880b296bb707ec193b058126b178782f29089acd503c2935e6c04bd6c7e5c342b0fcbe1e2ded80b490161e1a524981a15291113)
(br 196
(k 7 11 0x8ab70a65c34292d5f5024ba13d6c041f03ecd68a2d85f2532e1a0690c125b5a12e0690edf0d1e0357c06a7fc9b89ed3e4279af8039307e41f9d101afb885fb1fa93e57d276a218343247cafd93e42d1ac34be4a6b4444395f7ae1200a18327589c328a438360f19970dd9)
(br 220
(k 6 9 0x6100401004bc755de8603497490f1240c0f927a803971911130015b1497983594d68887b29754f0920113937d7b2750ac1b00ad83e49292f324c7b291109)
(br 232
(k 7 9 0x2f720650c194f00219ad0227f30e2eba034921e0337ebe22262dd8497130111900cba18ba0eeb444ea9e1765d0e4b89e6870f91113cdd45f0c0d248d6974301a113aad9ad3c3d8fd572222490e1a036b4441fcd6baad811136b172f9)
(k 7 10 0x573584f04c0094a7cbad89713092529ed78603429113a8b92e9e034a4068f8475c0594a6d242404cbcca5acbe46dab9945f518882f32b2baa82e178813171f63bc5cb343849fe8220921f365e72eb66b3f504f09b580d09979ade189b2f33f585)))))
(br 165
(k 7 12 0x7604ced62a2148657251067445c19568e31e9e228484f04858250b13c123efee8e358264f8f288022d0bc4261907ee434ec0116a38075b04a52d60653e3c0c8be88b94304c2545d5bd40d10cb74f2cc242c04a7968aa5b08944b91fa973a25ca8ba8b842928786b2511c1c0c4e0409019cc0493c7cb43d018ca020e0db3d0f0d132f)
(k 7 10 0x42c260650c81178480086d585e1503c36e40dad8927ea02d7fc26a20051cad768261f512f7f0900eb61300e124304405fc645cb400db80e47b580e0611dfc54ba83e5f1e125a1680600928060e762487a1a0145194f)))))))
(br 182
(br 167
(br 159
(k 6 8 0x2ebac342ebac343ef4c1502dd61a1206c340e8613c2c0881838e2b5088be2fab8e29311eb0d01)
(br 181
(k 7 11 0x43e44f337eb375d7ec8f17102c3b0f9d90d7754b83e7652c1ae9e651cd8f100887ca89d7af9a5fe3bc3e4efeb26c0c010885d6bd8eb653ac1f2be7782c040b02e5c010f9513ac1f2460a42c0b6dfa1ebfd61b0e044112ff478e682b23c447361c4be682243f5bfaec80214bac561a4995ad9289488afd8966b05e61f31103715d)
(k 7 14 0x9ca94f00e22324305c0b4f08c2b939a24f811101ceb188474455847445c9e023201c44578380a18015b158b729110a407d7d74162240958ae1f0ae115f01ebd100414c3976dc2ee989c3ff5a80bfb8025e158824beb01f76e4f5d815fb2dc9e55ae80fb010b114ea004fc9b0f0fdbf5b8869d83f63f7303f6460107cc26e5cc566567e25d7cc3f0197d82ff1f3271195)))
(br 161
(br 113
(k 4 6 0x2d0d00c0203f252652d3107)
(br 185
(k 5 8 0xb0f11f844410648c16ffe08d3c0d41cb2ac161200d54160701c320b012d)
(br 212
(k 7 10 0x5e602d5fac08e6d5c0116be94a231f33109531549f8342ae5969585e6578b64c715795caf4ff5f1105bd62b85afa27d8bcc7ccc45f1f8a6db2678655ea227abcbccac2f30b64c388186452af5f11810cb4fb3112a522249a6fac2e87a90e13698034ff114f174a52d4b71a1)
(k 7 11 0xe64a8196203076f50b426048b41f3c072287e048380dbd4010b41c871181e785a09e5928f9802070f5cc773989e16236f50b55e098b53c95038045f3c05e58b4e64a1281c070580a29f98b143a785f5870f50afcd6197f95ebea09d68ba7982627858b4d9e304c16071f30269eaf2bc322e9e60989e1600c7cc17770540207b92d6f50262d4f04c222e07af181109a795e19174f3cf81))))
(br 169
(k 7 12 0x41010d0ba230a5d407117906887cb048ba7602160bae2310f10f41daeac4a40b1280b3b07af1115e762bced04579d8580a1800a287ee46da2f0fdc1783a08028aea154024a0c624012f073b1901c14a02160d07c188f978394db8026b07c021a07b90fdcd60523e5e0f5e0388c82006246b250d65e0e76326b8fdc5c8f87d82eb8f6ba90e8e1cc1c871f2f092d)
(br 159
(k 7 9 0x3996263200869561281b253b178ca187ee1fd7b5d4034703403072f09065920a80e5e1206ca462128bc650c0cf580c228491c2c045c1dc046401c65d4358397848010b07c312f0743af)
(k 7 12 0x73128621282c0e521e20649422b6852ea0664c52760e221141c44db8b67616020220e0bc2f3b07011902f29cb0bc24070beb61103c3e5202761a01c44020d1784a4aa798160322f8907c33678c043c8387c34ec0dbfa83e1a094ec3e0206594199307ea7f5d92911754341)))))
(br 174
(br 112
(k 7 11 0x7cc8f75b002af6a007530f2d00c170f3f2b2d43c8fedc4605a546cae4c21ee80ec5a0f3e602d95700e0201d1ee02e20e80287bab6007530f2d18c2f31d029f95af8321682c6c14cb4243c11e586c0b07e6860ef20f01bb)
(br 202
(k 8 13 0x1d74319381c04749314d2a7e1112a4e188441c0414010039a045b57425ae8ffe039d80e08e823a10ec447b2ee68115d35c32466183d5ae59b5cec0704cd04f91911ad0961f386ea0a0020e320625ee3b01531f11700403808e80f188c6020e044042c7c424a907cc156d1103e20e055d07c40a5b0220e3184db8540461b04dac6608287c48c298f88254449c0f26039480b3b39dd82baa78730907c4c67518c8c3c415064949327f8388823770549c120c4236e15070143)
(br 212
(br 157
(k 6 7 0x398942b18fac621e23ac56360398969d60382c0b23310109c0727dc997c489e80e1180bf8af98252041eec271fc41e4c275fbf11)
(k 7 11 0x31088381107011d00e965a1887e56298882801530c8015714c32622acfcac00a980e329514c3295bf11050627e010760257111d00e320081d4cb45c1f33595c0c81f31db88c055fac038fa1796119e807fddc48f6fc26cbf49f617e0e9fbc78201e4dd55cc42fb039584e3f00e9f7265f122932f808657cc058761907bb1ae07a9d808657c0c8082ce30793bf114f))
(k 7 11 0x3b090be64ff299d91f283dcbfc0913c8607c5cc1f107092d012dfe4fb0dfe4fb14f8edcc5d602158930166cc4279f9597e9d69f64782016038caf9afeec0cf586ff27d8398c9ba8530042c7c40ecfc2c023a02c530f8b8c8a0f360381f10701572d36dd63104ebe1282a0f26220f83e23638d4c0a452d03b230a948361f5b019b43d9))))
(br 178
(br 112
(k 5 8 0xa0396827fad8380cf983bba0e8020067e849f7571b50a91d1361e0a7e549fc4ee072d2b)
(br 202
(k 7 11 0x1a6211034be401dd0043e23ad96026788a1a08c6188440701434f0220e3980e7e0388ae8a9070d08a6310e5fee36a07a0391073108808e9a215a7e8965f225b880e530add64a98ae85dd103e4be4eb15a7e8bae2ea7e1d6d45d0262c066204f58085884a54c45704a57ac310d83cac342f70544b75009d6b10d3b182cd2ff2440165e5091105)
(br 212
(k 7 12 0x18dc969d65d175d6e20380411e538818620395dca792a7317402278d0845c44d83803c898926220206004c4072bb91d0015750af86bbf0020083c34bfc4fd7557eb0b10d3b39a540d2d3101a4580f3f06a7ea1c3fc0f134f114c1a4596cd9584fb9149802be458fd4650f6bfa5f39f0ec872d5fe5bf1105)
(k 7 14 0xbfdc403a0e02ca6b30776d495254141d31814041a2d310963a0961ea20a30414341883c1cb4ac9504704128020e3a04795820a1a11d0c9601e4a010d052d04b72a084ae475b882ba84a9cedc74008b50eac07b92d40d1cc4397a86d036aba0bdc047ecc4779f834ea56004e50d2ff104715d25baf583b16868914997c34049149893015f071105d157))))
(k 8 11 0x58bdb96a110510418c582cd81ab12c53c01a6337165fb176d0099f710063180c067ed445cd95aa803a29982333e518c31076d1620b68ab9567130957ae196d0225205805940d00cd99a783201c64038ce8ab8010894802ca5080d3bc19b33410ed9a75e096218845fe41d84794ea14a6c3108dae0e8ab800cdd084400d084734089d602ca034ac0deb9bc1331f54201958ca621f55c0b6514c570d9beb6d057b))))))))))

set_option maxHeartbeats 3000000 in
theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.H4 := by
  intro c hc hs ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · let fixed : List (Nat × Bool) := [(128, true), (150, true), (134, true), (144, false), (148, false), (124, true), (164, false), (168, false), (156, false), (152, false), (160, false), (180, false), (184, false)]
    have hbits : (mask true fixed, mask false fixed) = (0x40004110000000000000000000000000000000, 0x11001111111000000000000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal hs ha) (by rw [hbits]; exact closed0)
  · let fixed : List (Nat × Bool) := [(128, true), (150, true), (134, true), (144, false), (148, false), (124, false), (130, true), (156, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x1040004500000000000000000000000000000000, 0x11000010000000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal hs ha) (by rw [hbits]; exact closed1)
  · let fixed : List (Nat × Bool) := [(128, true), (150, true), (134, true), (144, false), (148, false), (124, false), (130, true), (156, false), (164, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x100040004500000000000000000000000000000000, 0x1011000010000000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal hs ha) (by rw [hbits]; exact closed2)
  · let fixed : List (Nat × Bool) := [(128, true), (150, true), (134, true), (144, false), (148, false), (124, false), (130, true), (156, false), (164, false), (116, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x40004500100000000000000000000000000000, 0x101011000010000000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal hs ha) (by rw [hbits]; exact closed3)

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.H4 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4.result

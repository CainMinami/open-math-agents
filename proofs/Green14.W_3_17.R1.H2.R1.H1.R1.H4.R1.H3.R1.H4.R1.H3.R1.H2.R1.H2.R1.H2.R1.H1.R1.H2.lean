import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
-- Credit: @bigdegenenergy
/-!
Green 14, W(3,17). Exclude 2 prescribed colorings on cells 0..278.
The initial masks encode precisely the positions in the hypothesis.
Each round reflects only the cells within distance 9 of the center.
When several splits qualify, prefer the interval from 85 through 193.
The branching certificates have 18822 leaves before up to 8 automatic splits.
A leaf consumes one zero bit. A node consumes a one, a seven- or eleven-bit pivot, then
its red and blue subtrees (low bit first). Blocks have at most 159 leaves.

Checker and soundness adapted from @bigdegenenergy, Apache-2.0:
proofs/Green14.W_3_17.R1.H2.R1.H1.R1.H4.R1.H3.R1.H4.R1.H3.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H4.R1.H3.lean
at 8f2290c13ec0dd27234bae7203073cf96614d209, based on the Green14.W_3_15
propagation checker by Michael Siebert. This proof uses a new table of split positions.
The red-triple pass uses the padding to defer masking until all differences have been checked.
-/

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2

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
def choices : Nat := 0xe0abbc42040b061f2f57500420f611881e4fe7684dfa297bb98630679bc1f68911401d827180a05833738a9f4e37a36dc81c120e45a8f6f095b8ee75b95e2e917b84741f1e0e0823b1a3a1a22e15a348ad93e0d46ce26ab69c0d4190f932506e8f47e936fb1892d7231653ac92ba81a4c8541cc6ecb66921a040223594a76211e5b04f69b398e4a29a7d20bf329f586845510d3c8325950eec027228acca39261465d589e0985e522d8fcb9302f4e251661b8f4756121970c54617cb06926a98f6cf4e11caabe3218982ba49170b470332c8dab75e1d15ca9291a0b6b35699d44bb30a6cdeb06218d5e6b5a2d542a7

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
theorem closed0 : ClosedState (140 - 10) 279 (0x440000300000000000000000000000000000000, 0x2000a0016000000000000000000000000000000000) :=
  (br 143
(br 109
(br 156
(k 7 10 0x1e8c88822d209022791e464e57d05eefee5613934858923c80d057d390f27ad31607a874a088133da5191a4de228f5262c3d090138b03c5ef7ef21eab46f8b1546f2f7ab03f6fd0c17b8a23fa6f8b0db9a2f7bf050d01)
(br 166
(k 7 11 0x531e0a42b1e3214829798323852fe0564cbdc0f98887fa517c937f2313e4f226523255a463c898a8c9c8bf1c426322ad20a5e4648fcce863673c83e6228e27dcb2f2432f1b01143a51c457130fe0a7715dc45d0b89d28c899050dc5819af3c814521203fcc41601e3fe0ff3129027bf13792942f70595f83560dc5afd0c668fe522f7bf050d01)
(k 8 12 0x582f70d0111645b397d267205ee7a1217b86808538a4f46f9e834525ee120bcf5920484e1a5ee0200585a5dc140d23c24390059d0910726723a1cca918419e8487a02104f72415016d402d2ee220162c8b0745ee524582891dfa2ca5f415c7fc1fe521e4a4142232721e40b16d2088d81c4f644863919017f8793df8680793df87717ba1d584e0a55ddc6694036fde40c9ea180cba49ca504690a2e94903ff32e92927058b0113)))
(br 186
(br 112
(k 8 12 0x7b9911526221d97b8d3089ffaf9265785f326bfe09a4c133b997f0153b4b88d260622e5ebc4bb7992efe2607d4239ef6de0676f0101a02fe0a4c8042cb502c04453c14814343a01434221840a1a9a9e052fe06405169e2e1d8ec982acb8ec5c448165c24378d4d70fd570d23002cf6f033325a889e8290d093056d170ebfbd805230a496050d029571ff03d8714abeb9a49305170535a051d13a5)
(k 7 12 0x3621cf44c110d808ada29eb495e0a49c0a61c290117349d8298712cada5013d1304f2e05cdfa0591939e8481f2090aa6229176d2f70f4870ffb5c0a2e0bb487717591a4362e90f727a3a0d83e4ad037979fc06440d9905170a1171b696dc9))
(br 193
(k 7 12 0x290aaaabe3caf132aa4f176d096d6690e296af349160a2e2647877508bb696469130d6b2359a44ee40145db405130133d0dc5b4b883482e0942134b1188fad3481f20a2ebb920447b0e568d83e44387f91629750f21a07c8882b5805a79e86c22d23a07cc5201110f2aa5ee004c6f63487445bc112aaf837b3808d400a48589501114f39)
(br 95
(k 7 10 0x982627c89545c963229017cd4f3024176d830a5543589a58290e026d22e4b1905cd652488d27ee1a44cf46d09b58d20f9026320d01e112ca1175105c929c190d2091105b5051111919a220b0e2b5ec0901fed6091905291d)
(br 88
(br 207
(k 8 13 0x2a29558f155b4690a555776b053224c87d40f6b5517130aa2e02954a424130280a46291641a02955064602d282697160290e050f6328b1fc158e942b89a58f702458a49621d5f5cd217a82aa8be480d099481a138b09afe4f13dec4d014bd41497b8533eae262e4381757568c90f163d95456d298444a4090682919c8691a8440c08ddc380975022735a521c8132b3d006721a264fe72091e5aca4027563c09690bec32873901e3fe238f5bccbf2f6b11051d)
(k 7 10 0x4897828a4993506b83990086b05912b01212665ac155406d545c2a8bb682902b59a44cb392064440a40e0cf63493ecf19116f17b822555f3922c1b030068b990c83e4143580a13321b0136f1119291d))
(k 5 7 0x148f424091545e3c290a45db42a8b84f176d001051713c900c01888341409291d))))))
(br 140
(br 157
(k 8 13 0x9808e8010043f162601427165504c813bee8f8721d0ab0207d40c57cc7dc9c25df740785c413c04741f13c044c0d404740117b86a63391313c318a80557754413f747c0fd5dcd4fa0202813151f55e15b03dba00803ba9e09bba0bf7413623ea780e283117da835774bcc40405fd23e04d44c7745555745500c2c4f0c556d42492c099a9e81c583f30d4510b2f0305eab1f244512f31551533)
(br 161
(br 112
(k 8 10 0x4464558b02c35d318e56de1848c6180a4888055506447856c068fb87d49f90347d57b2e6d03e76a150343a02b60a8221512c0465c5040d4642b1accc581f34108932576a5b80fac09148d0656065144c54cc1578414a8888282c714ec29716f2b05282551a8055111190a51606934743514e28080d410e60a6a0a47f481418ed444419814ea2ffa5f0dc46fd02c532e1a1ae2997c30bdc537a113b2b9953)
(k 7 10 0x266609b14410354c4e209e8e8085ee470023ae209c2a80f0904bdd6c4b8343517b80e2a982b8b18ad42b0f9858167516ead4d518715a7a32661201a7a09330133d38892045178482b63a022d81613331569))
(br 163
(k 7 11 0x18a57bb55a0a24a7815dd218ce1c7d10e3e82a8ad94c315e4342a6612154644f7d314abc22a8fa9e2a93d4455e15b18a1357825e43e153309efaa6722a8929e27805dd1caa80a27957743aaa9c88a09c571e10aa729b13caa3a1145c5b3913431240fe2d895e0a057c292aa3e8ad05494f5301)
(br 159
(k 7 11 0x1ea660f47430815c420bb93ee808161cc14742e918110571dd154730143e64622661235c61290c958a60fa8828123e63558409024452b6100b8aa80a43044cc38e183d43e6835e0cc7cc04cb8111945710b653113b13016fa1180a13330a20aa622008e2a20f5414f39)
(k 7 10 0x26ca41c869dd134104c0b825df7444490350c0909a4bdde910c5222ba0e4341209ddc094709cba8bba838a02007741348a725246066d30e08253390b1a4411fdd011337419016c2661382f93914769013a2c988ee207f8482efba02056c2b6309984c15b098611708c9ba290171395515)))))
(br 103
(br 173
(k 8 12 0x24ae834c6d74bc5d6351126ac0488831cd29ef8289fd9e4b2b653036a2ba5e0a278854f07f89ed647452ac594110b56a606f447a855dbd2169c0de491eb62fe837a2649eae81253d7444441a7a9646d4cbc64793250a2e1ea14176ff0bee3c1fb2281fa1236a3ce65eb6a20d875e317a7a097a28979a2223f8d82f0aa616144025fbe35287f850de2e2f71fb1f109ed608a3a2837fdf82c08b8d5ef81f51f948bf8c915f1856d69f7a068b6e605805241b47d47e47a6b112f43)
(br 181
(k 7 10 0x21457ca208d82f06d3fb2f1b5b05109396f61452cec7ae88e0f17957b247f9f4fcd4c4485178410ff1ca0f1fb3fbb90246f52f024592f7d21451091b417d92d463cbcfed6c048bdf426ac86f52f4b0ff530104f1e7785cc46b1102ede07b9443e148f188470f851ac9dd51153a7)
(k 7 11 0x2f512083f33c8fe9fb12860239a53a716ca66485d0dfdd4324314f9048be2417a942ebd042f1fc4314f90ff0f21887f8629f23e2035a7bb8a587f97c4a18a61ccbcb60fa96d047d08a9dd84f08e98bc3997a082f4b530b0ac8a3985fb712f50f11ccbd0dd4040162e7e614c8f298d8c82cbc29dd94477e683c3c447a890ca63256220ea220bc2ae8751153a7eb)))
(br 121
(br 116
(k 7 12 0x8ce8011844405314d0bc11831b3b054028b8d80517450143bc058411054d0220a36153b5903ea7638847440fac49a45472c0c2a380ff85c482e05805a5e41f502cc10169611fc790580ba87da702cb221bc808286805176882e471cb02758145d3417d11103a80f3c081621808bc280f3570624eb17150bcb2451bf83120082c1105171b6d)
(k 8 12 0x1062702fde83451d9d618a2405b4011fc18c48140544a6584056403f2228a30c771269610102216feda0d226b062405b5c50c72889fc27c83c421c4b0b68c2b207b8c4240408da87518312c2da308480b882d4023ea8eb210ed40a014bc0dc4b080b6d2a08269dc495c1325ee7602c206daa174506c22a707d404ec143b10b4e0b8880a028a0880430808ea232f02121c4771229c2c2f706cd405840780ba8220beb06c0fa7164af30a5809ca0f11056d53))
(br 118
(br 116
(k 6 10 0xfec3404f3d8910c3eae1b821603e0b7773014192193e163e1a460ac8ee7d6269aa354bcfe762a058d83b154700a9e60087c9e6860087e04893a8142f1f0b0d17)
(k 7 12 0x3ac470010bc7d35b45c1a08c2dcc758f817a58280f0ad80f8a3b984b0d0545db403491732f1f01a160bdb45c040be444f990b7f5b0316d011b623731f714303e460316d4301114863e2e15e96020a08732e51cd4a5e0201b2239d2978f85a085e455389f1e0f80f86ab8c2d2860508616054b014910d8f8b8b7a70365e3fd6da0b8a7cd0b02e5ea705af5d))
(br 110
(k 7 8 0x68028dae8572d0d0b056ba2254cba160d804152c1587e240d8f83e4c9aa5e562abbd60de5a1a3f82d43013103eba6f81feb2f2d02d046c3acbc9aba7584f566978f968fedf431517)
(k 7 13 0x7c8d741c45c547a0290646058430110c7c2f54487c2c7c45c3402a160d8f9183e3d1fcc42a3f8d8bac81f17004145707d4ae460eb7ac37f278b85869d9683e08eae760ed1cee96161d8568fd6e605bac75ae802b6d6121d8465a1e88c07cb48c2dd612016050142f3b1f2d23598f)))))))

set_option maxHeartbeats 0 in
theorem closed1 : ClosedState (140 - 10) 279 (0x40000300000000000000000000000000000000, 0x4a0012000000000000000000000000000000000) :=
  (br 124
(br 143
(br 169
(br 116
(k 7 11 0xd0af220cd5d04048903b0d5744a38ae5d274a5570d44879803130b75287a79ae93a4cab86a58ad99029120f058c8ad8f1dbe919b876119b6242331d2c4c49c499823259b8b7411ac0867009a805677f00a03ca761a722243cc9d331121e65c919b9120e9011f7890face07808287984ba08fbae48e041e87982fb5d33099671f72e9325fd57238f09)
(br 111
(br 112
(k 7 12 0x25c2b83f4349c179308b1706ab92ced069433a4427071a957843599d8c0f0724cd46b555103d0c6b138ed056c3d08220ab868a70f1fdd04f49c3d09a3ee2e1d933315a03cc7dc7f666136fd2e4c079d692edc1988e7c409d3c48d840308fb91f4a0df8e90f20c581f70f19a55737)
(k 7 11 0x8709caa1394a6e6aa7010ba96d6184dc1202b59181209d6c275d0f40d529399808615b12e275be118505ac553090e3fc99ee11f71903ee4ea701a537570245d18485af7c5705fd071ba881b91b7aa2d05aca525808181ba88efc23585c84140600574086949c2e66185c230a5ab428b855d26674a6e1e7287f3ba71ae61370f0961f6259174aae233d417d))
(k 7 12 0x2fdb88c5e3c01330673a23090339301066ae19d2a24004ce4c46165f37005178f36b58335705b7cdf7106e329902dac8c2403ce945c5b9b8e889a50e9988f35ad92666266b487b703ee2e43a66b55cdc8ce554373684672294e4516b1d0713bcc87e8e3c22b9c4187a416ae892337294ee71037994ff0946b2b6f923410903)))
(br 163
(br 155
(k 6 9 0x64cc378729d0c43879683b99072131969358421f1d4d6353c33026660cf7e34df99790e47d5416c390e266903)
(br 99
(br 211
(k 6 9 0x2bcae07e95dac2d2944cd62b9c81319828bbe807fc5ccd5af216ba8a2e70e45c16342d0ae0e3d3305a3357ad2b50c06208827a1cabc2d0fd0e416660ead0501)
(k 8 12 0x873500e868713234238715c7226008e4394343d7a08726b0d6391fb75005e53c5680826f207b34af3ff87550133716ab8735e06358d6038fb1ac330053f48f30fd2ff72ce91a6b2306e028d359fe87fae520504e4146b05bce177d05bce04de40a2f1a00c0afa02c69ad443919805218fd95af2261d96808720df4c822620882765b0e9215cec14a3a262d370142672fa5381f029ca0c68af09a08769e04c5b3a09abce4143903016f))
(k 8 12 0x722e2385723529b85c4c0de36e44e6615cdc010af4a6e26330277d3946866035e578cd5a4683e4217d0dfe56a7adf81f2a2e90e41f27e6020a2e9a29ccc9553a186619c79064a8031e66260aa10166e062bc1f1338f2d04f33fb04c7dcdc393b410671e1ca088f4a99895330f0e5044d421b8d21341030ecaf19c796a48073e9043e804cc07417913001e98f1f402825aa103e51a098d26e3316be95e17104cc0414af03bf3d)))
(br 175
(k 8 13 0x24aa40bb8154e53fc8ebd42278370d554300634a5b7803009c80655156fc036f37007ae1fa50d07209550240cc45780872093481a4a080f90d0054d491e8a18913414345c0d0e95e72052a6b0bb4953da52c84010fafe06808fa0680d7828055f80843934918aa848b0cb92c3900e8291010d4f330c94f303ea1f38e1e8ae1f2761a1e8e58f2e65c2415ce41f2761a4609a3d9339348413d068099837af0026e390d0074a9f694b2d)
(br 166
(br 155
(k 6 9 0x1e40e6348d0c1cbc812479ccc8861f0d51ef31a662b45c47d95c1f37f1bf17dc40fab8999837ad1aaae430d51ef26629f8c33df1f2319)
(k 7 11 0x88607296234ff5582c3866358280c4881c060a037e01e466e3921c06dfb90e6541c9ba54936b0d03e6619eac420a9a4080139019bae40980ca8029b898e5ad2d24190270e1f30dc0d39054b21c121be61d0c07bf8ce3e6073a3c63e324623c6b478782337391f337c412387170a73747c688f8d0f29ce46fc6832723e0243206bc94a39430f013331))
(k 7 13 0x1239313300df64648cad6a0cd0c0505420fa8602066c21a3e9e07eec0c35c190c23e06fc0f911a198c233908c1f2629a0c83e402104ce4e3b35a482e3304c12331c91b0cb82d0f90dc0c0f9df1ac7c16e087266027a06672c28d00df41685b7f82021687c868326f8e5856a0f91841f2064681f22edb36704a10f71fc464392dc1a260e6dc390d2dbf014b05)))))
(br 138
(br 166
(br 155
(k 8 12 0xbb886e46198980fab564c94253904cdc23c982593379169122264992902121985c09250d230839ff8956a266e05c4ae24b84a6e4616ce32e129b899c8c811d845fbb260f80b4b10c5c47dd61130105e1722c125d07d42fb9e7257106eea0fab89ba33d57709a5d3311f764c350dc1c039be682da4c1cdd8c0f50dc1c844fac0a467236e049345c034cc12b649a3812ee560107fe775b0c2eb4d5a861073ff37136b)
(k 8 13 0x1f517d89407208cc0d37087371c9ad246242260c4161939530141b8fea48a60e9b9781d4906f08083b87a81cc4470426663ba6e8ea2f97188a407ac04f582fb092302473ba377ac6e579ca58390f3ac6b75a7ab8802eb25b443d4c4790e43ca408d84e403f55dc0297825d51c90b8f588e07446e2eed6e76a1080437438065c02843d6014d042c66a87cb9885617098561b8386e922b40cc4643a8380e75e1010d8b))
(br 161
(br 163
(k 7 11 0x10e1933106193900a986b1ad34c46b290ccf4741f8a0cbd538d464e4d62bce40434759b8759d988562a0d39042cd310a925ac538ac3c538ac3fbc6f072eb6f4f32f1004a703f5e6801759898e936f350161e77265bf06927a26518029a0be7321af5bb9be2b9731032ee0561e6275b7e39e8d7573a8166603f58a833568c87e219bbcc8a5af010d09)
(br 175
(k 7 12 0xe60dda4158f9998a86e331a404346b1267f6558841a9a023a314570c8ae3f576b0919ca981a2f44a1f3511323e61e03e8c664bad959189979264ac1995e183ea255106802991f37709132d20901c8225908cdac25069c821cad7fdbcc75d1e19dc30804ac0fa71a80263b4a0b78a61a99cc80a2319839e86f49334916687bf99b4e2085ff3d2d8ff43c9193073713)
(k 6 10 0xd241904e4071b8854635a08e8021905641393591da8a21080e3516cad448c54529843201395306a0729188242a37c33351501c31352113eb)))
(br 121
(k 6 8 0x6808cb0d090b02402290245d0168f74c7ac76898ea5182849020f804e534268080f9bbcb8498872298094879092bef40af2c2409afb10d8b)
(br 111
(br 163
(k 7 11 0x5c371f321813aeae106861f33d06d78430f99bd680380a48f87d038d6fc0956988c63519b862f15e838af587d5b1c43e72e04ab4c4c717d8de3e4c835c76f4f53d050fb2e5695a426229ec4ed7931c242c825dbd66399908fa8729cfbd75a7a1084232431f43719ccbc86887bd04b5cbd10998c6350127a3707eb150f)
(k 7 10 0xf20cc86f460b81fb0fa4a0808122f31d8323e76a17cb5c11abb0946d20666e6b11e65fd461e2a29d8c6a0a86e8e5e20a9cc150f301dbfa25f200e2a03a639dd833a3021613d08e42e74e1e108021f00463d390b79e9ba096107ccd013114e1f217305eb))
(k 7 11 0x1aed4730d635a68f62c74268c436dc49c2f5d573ebdd000cbb085ea620d63d4350f73eb32c16c5f69a3a28d442d2499009c47f38a88719700535d43e663161208ed4010eafa01490d63a520e8eec7093d8baf05)))))
(br 157
(br 155
(k 6 11 0x3ecdc97144d15c4d1bfcbd76c966e2d05f931e0f8bc64958577a6489cbcbd40b4d0becb5b574134df245a05887df15db90c0711e64bd0b70cbc7db45c0addc4bce0b73)
(br 162
(k 7 12 0xa26a30d7aa62d7d0c9c30b3241c0b0c216b105eec177e8c19a0baa6f014b5749fa05a5eba1dd102d991bc5a5ebaa20bcc3676d0da0ac92d171f0079e392b9883252941fe9cb065ea96daba5d814bb9f0fe849060be0c14178fe992a2d13be0f0c252ec2f051fd015442fd1bd1d0c3bb02b683fdc3c91721)
(br 113
(k 7 11 0x1be14c5a765637f240be5103a647ddb24ae8c08e9676c900eabc3e50b08f1d8eed91cd51e8773687b8779f248f074dbe73bbb2b210d576558e2ab03fa77b64b211d0311db63388e6a36dc49c9473ed87ea3a7636f9c711dc91f)
(k 7 11 0xfecc72b2104207db540c763c1d16a3c3503ce3c6387a81e1f60fb8938482d5d0b817052381f68f0f305c0f0fb389384df9e8dac51be609584f958ed877823edaba0055d2f51f1d42cc735958488f5d06a38938bb1e1e6127a3686dc9c78052b0adf42b216d5d4b61))))
(br 175
(br 173
(k 8 13 0x3685ea4d0363b372d4782adaba2b86ea36d20c3fbc91fc971b3b2d0d08e0217a83f41b2fb05091e435de8bf443f9d85e02924713f4a3d721e486ba31ac6c1474c918c14630380f4664a78e6fe03f6fc1b0513236824f6fd17d45717deb8ae860d82a78a881fa13cedcc2f8f16e88731f11fcb44a1ccb7240b6646c147f2f7903f869d96c9918923b938248d9b8924f3f854231b3b2d06c8e0a86f4c488d82b68da1f102a877a209783642208fe761b2dc917)
(br 181
(k 8 11 0x3081d96869879441168a62de5318d825ea9843b0de52f45a631da27fbccc83f6c63fe6794f7c6c8407d86e9b121125a1a09c11121a0ff8d8b8093d0686c741f11781d792110ca6c2960217d85a09890b82e0d0e82410b6826be4bd4630b59c1dbd07f4ce048fd808960d8e909fd83618c6ec7b4591b42d0dc11641b6d1707735a68fdaf41b211d3f30a646024bec6d89c11b453594b61a3)
(br 189
(k 8 12 0x2f45a2f6648416e1882d32f0c26e0b968786c4114c5a0fd86e6b1fd41d3070840bc896892829e0217a9cc4706f4cbd4906c929fea60be47416e08b8460245a622eae09f552c4d0b6644e1faa23986c92426481e62119922e2a0e9aa27237301e3d2bd49437f0811bed906dbbb1cd1e465605ea138239a580fbb23cd6923a020ee4e125d8d50f276d1705c0d0348c37175702d0dc10da9a2e0f887e69a3b120dc3c109843f8cbd30dd82e0d398a82f51d6b4bc9a3)
(br 197
(k 7 11 0x86ba10db4432d0d048125f6021809d8696a3c0d6d893942a034adcac9a316412532fb10c0fb394434f4d21395934712462c824518489ab2ae034434d011b68e271429dab94512194c547301f659513703c9e865283edb6a602649936a30c95923613e70cc94fe514ae639a7c86707feec93860f8901210db017308dca6d80ac81e036eda7b6276d06a6e1ab4aeee60dc9a34b)
(br 205
(k 6 9 0x334b5fc44d7d8e74b46188629f2189f989ae6146ab4d734b0fe3991b7b85a39bfa8c2ba60368c737fc9574305b4a230e9cca606efe5e379ca36429630d7e7318bf8c3211b8979)
(k 8 12 0x206d182f36a82ec90da31cdfc028617683ca668e686fe1680bc80d188b8fe0151c4873d50f4e676085fc021a5e99a21c31233282363fbb441768fdaf461a887fd503ced4c825e5e80f5db7330c9e0d6f09c4620e48d924852de4189cf54733b183461863fa76fe60808682e306ed923991ea8737f00854ec2d0b45c2dc10d570bd7a249357a210f504f210bc05bc2a2693ddcf546b2feb046a17a8086801768fd8ff7a589784d73213b4b431ff))))))
(br 181
(k 7 13 0xea3c120b386020363c87ac7d86d4b00c12f2591fd0141035d52486a1ac7f8d8e90dc8815903583618b28302120ec78620746110a597a86b6d188f3d102128f4900cc48f12c3ada36a65eb647e6610c2da2047f4251efa0761c0d2b8d10dbe01eeda966320c746c85740906902465c8314380434ec362e188761a1bc52d)
(k 8 12 0xd410103a436280bc80dc58707a3a06de71415dcc8c4d170f4750c0da423b76191c4108e8c8638a0601c36b79270c8464ea8ec050d2c3fc62c3802863140c1962c3831399d8ba1a871206ca227b9447464c50301a4214c74050d2c7fc0c474188ea184f75d8c47431434b2100d892e4e2963a060bb141e83624761f5c06cc90f75d21006974ac0d892143a19186287059a5411b68c892d01c561))))))
(br 157
(br 118
(br 146
(k 0 0 0x0)
(br 141
(br 111
(k 7 12 0x4f9643d4640183d581f61b038221846645071fb3908e1ea1be30015fbb72dd640c841f900cb25e2c9443eccf30cf48e1ea019d811b138c064236018b218a7d8db31df1705a8a17cd001452c97c863be0335334c618818c838a82a6187d80ecf9e91c3d40e918c62a211b0562e35054461911044ce2fe53b02e2a210841de4436392d8f70f3002323a1082a212355b98e91531070b)
(k 7 12 0x1bee5050bc051a8445f6e2286a112f9fd93945e2833bddce503bdd583e2107be072f101dec1f903aaa284faf99e91c7507a72ac4703bf8818b241bfd844aa5e322c9560b87ddd9b23a40f3f12730b06d831681c3f48d03ad89d368fc9a8b91380e36b61e8b2da6a6611bbc03c880e36b627ba7cd5cc36bb4441fc8fd82f75911d41d54234ebb99e2441c0407112d17e715))
(br 179
(br 113
(k 7 11 0x6318ebe61eb183a1fb9a1dd8ebe64fa6d8c638394e9e7ee137124b372382bbd278e87eeb8511f13c2c251b5b11c3d23cc84911f1c3f7239fee1978078aacfd4d12d979285611a8bb9c6a5178ea79a80bcd53c948e10c922f4f1de5)
(k 8 13 0x2e7e60e9fd87e61fd8c9599a70b181d4f351f0741d289fd87f3ef13cd40e97a8bd3837c709ea7f64f9192b4b02b254b3940d5ca4a1e67a7286b4e1ab94ad2d7584175a51c1d839b8372b00e767b3b86b0615a7a6856066f5bf41ea15f09d477350641ea9e7a3a921181f350d7957453b947f4318fa9c1793806e24b3572a88e8618da9e6a3e0fd53e9c5e1417a0cf63a1065e22d5d0b45ec46705aea35991bd8c2d2f050ba9b373859e03c4bcd494251705f8e831dc31b))
(br 158
(k 6 9 0xb435077307e45a1ac5477730d83b68c35ea747ac60365a2e0d836c65f324eb81fbc33b9a839b83605a1c0b02a1d7ce743f31ed7ccf41f2f42dbc5380d7ae6491778e7b1b071d)
(br 170
(k 6 11 0x9477731563e17ba8647413db4ae2e13e142a6a18c5436321a8c6320d8e9b78417214fdc1505dbc9cd6418de6ae82fc30de073f1bd0ea6a9a9781ddcdc01cdc540b9b8d837d7732d)
(br 173
(k 8 12 0x2c4ce49070fc47661902ee6a5e2f41c619d9780b978fb8172f22b788a0c8acbe05773411874bc171ab5c1c399182797a68bad8668d4bc5e23ee2f7bcb60ff49e9f22ede054d6057544558a3ae3a26b9d6c03e380eee6e5e807be6978bc47dc0d8c9066a370d4323adebbc20bac427dcc3df9c16e7dced4071bcd88539eb97239b8d58e845cd18c563203ad815450bc49ec247ba24bcd417e18bff7a4f175d4301b192dae82a339b46c5c47732d)
(k 6 10 0x1d42fb105819070fdcbc18e6b86bd2f370bcb4ac0706445cd01d0d741f88b8ee70e18c8d4dc910d96ef83a5b10e2b26ca26a5e39d133655864741cdc9b2d03)))))))
(br 112
(br 141
(br 123
(br 167
(k 7 12 0x1b6131769f4d1d21600e8a9e33e5da687e836ec85817c85d58667cbb4d0f313c3533ea816c7e8d7a6dae203db4ec02cbc45f20ef374c0843daeedb48e0fb7124781798f8b581676456783802c1dac7c48b3e22aa8b89a0ac0f31fd3b478f88470f3388180f54b0054f23bf981e4f2f371451d)
(k 7 12 0x578202eea577613024090ac0608cadf43c7045d849961e21133c4195c9c68aa063a37c8560332df43c412263203f40ff8b87ddd88d039545c4c842b9d83a130f732c0729ab0280fc9ff9d83f20f751146d875c63c1789ff98204ed969d839598806114433ece148440605f0c5642320ee25b4130764a10a29186d2b72c481e2110a8845c1c0f0384413031d0b))
(br 111
(k 8 13 0x7b804c41e62a13e32160667c0ecf8589f0f3212f30f50db678c858320b1511e271ff2102e5915510454f0d4f4843d43ecab03fe320ed5cf82c67c76acb127c27e93d40cfe47462320e918582b6108d3e660b02c430047fe7d1484b1058a21ac5c8e458f70f308a1e6588643ec7fcdf431b6aec131150701dab074667c00fb4741ae1e6063a3207981eaab1d9f0748c2c07ef68088487d8b88c230f32100131659a91a5603cfb444352fc04092b09ea1e6310b07153b)
(k 6 11 0xdf058baac1f90c81f7760d41c2cac07c4060bcdc515fc4644507f83ebc61aa387fb0f883fd7ec7d1af186a8f561c5144703199f1d0ac110761f657760472dbf620cc3bdb2b3109)))
(br 140
(br 111
(k 7 10 0x84d40b008840793cd4f5bc010580f2af69084296668426a7ac21980609a307c07038b13caa0740d445528c0c3c1f9f69362c846e96c94963d0953405248300ef4210420e061e318022107553106a021a86324de83c585e85e69066a06018c3631a88a3713d56c1e2c3c085a6ac51310714f50cc2f35b2ff4503fa1f52537075515)
(k 7 13 0x5458849514590ee8620901c073f3e715251623190ee82815e1095a20e02054424a04a2a6f565a8c6420a4603307ab231c45541808e91600b8848186610a2c4d011d1cc1a9e9cc0b00a6e58713d399160287a690848b620d24b6154924ae243ba9e004c4cb01e1601a39725c515b0c48101a3ddc5))
(k 0 0 0x0)))
(br 115
(br 100
(br 144
(k 8 14 0x210fd9c0326d7493831276f017b16be883c5003ed3b2d2b0450890f191277b1680867011f88806c512248f69d968fcac3c2ddec9c1fc95dec5a76018b47e561f99c45240afb2118303003832720c31113bc50ae7613f1806579122d9dec007b211b72b9cca40c637bcac167ec62c506163171a1e0288e28420b1c404fc5cf6968fa5701764276708837cf8c8123d1d1d2ff674b79d2670f27017b35)
(br 146
(br 179
(k 7 11 0x1bcce5e1de7a4e1d4f4031d7bf464c1c42979364bba88aa8de2f20444d42e857265f2f0e2ea3464c2c1c128ea5f77195c98566797056be25d811149097b71ebf988fb57ec99592e1c41e4f44089fcc719fdb71e87e3265d810c2862ee194f2a1a577643d38cbee22550c5ae5727721e175244dcb9364edee27ee0485273504405a4c99360b253b63)
(k 8 15 0x3985804018087f802284e6ed7f95b91aed1daca556c31cb87560cba040bed3e471c19340869c107caa9f32f3fe5e055b90f31cbd387313bfca5503da8d5d510e62f9d4545f0107cb884a2b01315291587d8d6c129385f62f5468eac1ed93408564d83e2b9ff2f03c1563a7975d29c7317e5d5430838613b11468bcd41125d54564ad387dca1818978466c2b4685e229226cbcd4575c82a5e26c2a5e0ab097a96215ed46856b9a70fcb))
(k 5 8 0xf5d9737c1e2a26005a2975dc503310b7e8fca4415398a77197275595)))
(br 160
(k 0 0 0x0)
(br 166
(br 140
(k 8 13 0x1f50e6e24f3a09dd4399249dc40f2deadc83ead527573060c67ea3ea384fd7556c63106ba5b9d1dc93724e8a1fb8423ea17ea84e93cfd47d552b6348211f529cfc4d534d7fd788c6108ccbc15e11f71c22e8b1dc7e1498c3121715149174b6458832f7098d45c65c9c9407ea84b9cf6c3a18ec4638b4d250e618d44549785c418808540a8b123c292b65495241eaa488c22cb93ae828b982a2cb927e5723f22a8a2c450f49211ccba0e6494d21134554410b9da8422f313381)
(k 7 11 0x34d8e646ee021ed8cd8dd7bc94014012b2c58d6d6402ac8923182f7bb8217501806b64b2606373ef0185e736ee1a8ee62248382ac61881cc736108192938108fd8011fb768a6c2217501928570f005d4066600d3662124669a02210ea7e223155981))
(br 94
(br 190
(k 7 11 0x3e0c0c1783e0f143d7b07fa765b661160199a3045015d0268f142108514ce9ebe2f87626bbcd85d0b0e2ae02660ef2b1500ba8423789663f6ef4d0b01fa43360f89a02be4a07d34a352cd8311f12a8d3f115234055c21ed593f)
(br 196
(br 109
(k 5 8 0x4f062d654a8065b97484019c49bde591b29a7157013f)
(k 8 15 0x12a00715640a8071406a16d1947ea11d0017d1ab2a54652cd4856110d47ee3f2d52cdf51a004c4524d88d4e8e98be32b692ab3091ed8a8a0059400e280cc43f01948e83f073e800aea8807c200d99423f01d1b2cd45fa7d317c7e37f1437c273dec4503b32f127254ed39ac9668a084a10ff5c862ff34608d99665a1883ece61f35d09230b27e951be11030d3c638dec3d47b1f8b4bc405941495083916338f7c8d35658b))
(br 184
(k 6 10 0xc7c5cf314f622818be0c7b6618af808e9e889c0a11ac92e150547ec536107fb4058c54c0c4d938e2460882909296a16606ae5d0b333f)
(br 208
(k 5 12 0x19e8806596f11a2148446ca7a944c4fd57ec33a501f27511edef3f1ec01a916d989e3f5f)
(br 64
(k 5 7 0x5997c9b7797c611fa8074aed250bf4ab302cde25f2f333f)
(br 76
(k 6 13 0x1423f018212942a78ca2fd89ed42031f8212942a797c89e1f8fc9663f6f2f10beb3252cc24b3452317c223d42802ca0a2f85acb160b5941eafd87b4ab33f33)
(br 88
(br 109
(k 6 10 0x7e4d388ca3d26f480c27b7f87e1fe5a807a4060fc3fcad00f480ebcdff41f87f81f65d26f480cfc43f13dc49f4d018be3f9f31ec9e3f01a7fdf85e66d3485f4d7705)
(br 163
(k 7 13 0xfb1bdc7ce9fa38cdfce1ee07d935cfae5695adee2facd3f45f5987be082db10193d7d48d2c40637a7afa942031bd3ebd5ff44d738bfc6517fa7e82a6517f89a2e1ee0a9957d7142687b89b9a2689a9fe2687bf789f327fe68ff21ee17c9c66f0f713735fd47187f43dd9affe9626b9cbfc2ff18bd67822f9957d48532ed828ca5f3f1)
(k 7 13 0x46aa43ead5002ff20fb17f9ce72588a0f9174d7f539c2b4b07c022fde07d975ce50a697f96a1880534ba2ff3d28be5a83e63d4288f80dbd4abb127e08be10a3a1ff39080662b58f51563e3e8080ec4038710a429ebea018051fa1885f010f5006c5850aa113403c10ead5bd4fc403089cd0a65db)))
(k 8 13 0x7b1f93c4f3bb3c7a018fc9f5eaffa42a84fc4031f8de9e32a1714be41f80dbc537ff71bb42ab32f1195427b168cb62030bede9f163285fe10398966a9110a64e2faa57edc62f97bb42db36f0517cb2598b4248a2998ee254dc92918bea9169522ddb2a45a3d3f10ef25a91e8125a465a862c2850449fcea12282b09229524a5f20b49f562b54978873592b4561216a280fb13f6f543ea4adee2f8ee3d3f3313cbe12d487ea13d056f13f5))))))))
(br 88
(br 190
(k 6 9 0x9714f6ca18c9c5a01c7ec971664d9c730fb192656ee01e29aed7504d270f10b2c929f87e2a65d3c8a5c953467d0e33a674f7795)
(br 178
(br 163
(k 3 5 0x3b988557c7b65)
(br 181
(k 4 5 0x94767e0c4057c7b65)
(br 109
(k 3 5 0x12a194ee85273f)
(br 91
(k 7 12 0x2c8561209cfd2aa125195145916a3c153997fc15399fa8450aee5080c22329f929668ba60a83e51e708542ba123c6dea75558062b621f84406622f89ad53fc171cddab2478492aee478ed261f93c9c9465456f7)
(k 8 14 0x44077b1f8a2cb10a78b45913d524a6a8f5523a7e22870c077b168ca224aa78fd3c45f2e826b259a28954f1f92df8135905fd56d428e9143c950e6767e650beda1f929668a2dd1d307a59b781dec5f3f042529e1f8185e4f09e3ee1e20193dbcfa951dc2f528a4c944f1fa84063a7e25080c253f162339094a7a789427b1f8529f7e0d994a985c507e021f84ca43cbe4429fa547b65d327)))))
(br 82
(k 5 6 0xf6ca5f0661e24304652ee00c2c3b1f12e9a0329253f)
(br 202
(k 6 14 0xa11f84a061f52a3a2564c7e4a3dac8f63fd3d102101a8c3c21510b2547c56158e6851fdb0bf263f195ef44142cc2a3cee25231ec064b9f998ca958b)
(br 214
(k 6 12 0x1952a3f06d523297d529f63297d529e223436de5f54c18953f74686d53a3a62fb87d51a0881c6d52328fd2a9fe328fd2a5f2463d80c7e6602d947e9505006ca958b)
(br 70
(k 7 15 0x128be3d45006116f0397c2ba901cbea9d1d3194be15d4822085471e6088fd442c951f9487e56089861f31f9487e571f20397c7a12d4af897c8656f0397d53a6460880c774a994fccc4697dc1e22fba8908225481c6ec4951fda83f0f50ff8c5f67312542b3f0fc6d7c45311595bec14256c714f6a108bc606255f465e301c151887b3c7c8ca5f6fb8b)
(br 58
(br 250
(k 7 11 0x4a964fa508fc06114f12847e0308a7d82b6ff2c423c60383235524abe811451b166fa594aafa82826a101deca101942034fb284261e32a54157d4a101942034fb194be0a3e87edc58ee32a29192a3f33)
(br 238
(k 6 11 0xfa1b190556a08d896a523e8fc36329e2718fc3f1b4fb1648a229653ec454f10640da2a789521b4fbd3d138c511b0fc36bea1f94237a20a4a8fccc951f8f63f1b23)
(k 7 12 0x11018b27db100c22088a6c53c42b08c1806111fa7d8fa5f7718fa5f771a788de74ac78d3ec7d0f1145922a788fa1b1fa7de9e88d337afb8b118e9b3962210fcc78c5f703e115110f19462165b3afa89d5f717c7fc7a20a509dcf65880cb101a7d8e333a7d9c6673f5051f43d7d40319c3617f8cce7ea0a3e87edc592a3f331f4328dafb92a3fe31668a776723)))
(k 7 12 0xc2ab588c2ab58a7f96252469f436321ec6d520daa6bcdff4018aad5423e86ec53c47d1ec6c7e9f601c6d52548f63f1bd3d12a4364aaa4365f2255f51aa90db7b91aa90de99192a4b9f8ca3f1b05))))))))
(br 82
(br 184
(k 6 9 0x1068a0615c3f9518e824f5eeccbe0032f3333d0e1737129d742333770cc3b1a9084210e784276536f30843601858665205574660ca9d3e6801b8948979fb07cd3f415d9a7e1253f)
(br 196
(k 2 2 0xbeb3)
(br 76
(k 4 7 0xa3e1379ebdd991e255f)
(br 64
(k 5 7 0x142c32871c5f932cdec12afa780df4f9a9e356e46fa307253f)
(k 8 13 0x5997c2fbb8de25f265c26f6fd253f214212919653256f4f0bf1e6d27514b31f9e89d3fd00d438e931fdc7fa7e145167e29e4a2fbb99e2e5dc6fd0cb327fa7090b3242b7f792d497c21c9ea4a3ee042ee251f72937a153c26494fcf5fd4b30e2eebe19c3db97714e030ff09acc94fdbc57cc3f05f497f3771fe895b9338bf1e2fb79ffb3c3bcace89d7b1f90a9e2f8be928577bf12a48f3ff0d88a1f92b79944f54c2bfa85f8f3689e8a194fc945f0bc14a8aea8d969285776f1d3)))))
(k 7 14 0x17c4a8a97f84a08bb9157f4454d42994478e8a15d6d25494b34505f176d17c94b345d3d10ec653d255dc952511eee2522ed8958f129174524931d9dc5f6d0cadfa4acc8ca4b1f5254cbaa4a329e89a1b429976c254c5345f54a5a14ca598d8ca7ade223e4c760e964f45f6d17c94b345d1051ab2a115ec5b6716168b37b3d4791e4adcbb92a65252cd148c6509415779533)))))))
(br 109
(br 123
(k 7 12 0xf4638309d069347030bc0d49e060c2747c5b30bf6b34504a73a70f8e61600694179b1978dc9f1fd928650145352716e4203808730b0e61e2591f630028a39a149cd56c01b5827032503bde0ead8e64e6eaa0f98a7101084716280db8779e924224200cd4270e8612ff07b874e9bb9f0f014d01145b5ad813f)
(br 155
(br 166
(k 7 12 0x8646a4eef0956c7516c31350c839ff8367b23cbc753d87c1843131ecb71283c88362d838e6ea5e0c431e775019d0f7ce3aae827070d89a397e85d6905dac07da6ac713111c4a770f5025375b07135f)
(br 178
(k 6 10 0x27238b441e28b43ecc128b64713039511c3207027be09818ae352a20d7417d93f53eb64703ce0f9db418db85c0773808452f313272fd)
(k 8 12 0x12a4f7058045d8c53dcc53d8788f73e9a2dd5a2b4f7058774a87896e9ee56cfa69198a2fd5d25418808acbf79c1586503f38c8a40c22139152a1e0261607158785f0715818020b1dd1a35839597e85fa22b6920bf704023df385faba06cbf52a260b6328cf384c0ca70641cbf644712df6c1617ee0804c529c11038097eae8f64a8194e538097ef392a261e8e00e478b950270f65c50883106f9d940cef06c5c1724c4f0407baace043ad38325998ef82e130b2702c6b2b5b2fd63)))
(br 159
(k 6 10 0x13c2f1cc85557c22d689ae62f89a71d9b715c21b7568980dad8658caa0842cd407ce748a023befc2285210f5d07f62a8d57484290e3b26a0a7646ab65573233f)
(br 163
(k 6 8 0x2988180655ad5f00448b181b284b0f835310b69a9206096b66e3dad5f130623d5f03f8a0de0f01357b6509)
(br 167
(br 107
(k 5 8 0x8e6a1a9681c49c3c228e03e0c7147357b65)
(br 111
(k 6 10 0xf50380cd387a38038580c9cd4570196554076dd4409f2145554f1e96e01e8b6e5e68e1ea0ff8e90ff87a8c91ff5616e7c0b27bf072fd)
(k 7 16 0x41b143ec2fd31738841fa6b145fa74b15142fd7b155ca07567f22a4a43117f8b27b0fd24167ee0fe643f1fd47f78785218b043f3f7267bc3d1c39ab79c653107d9a85fbca359081f6e723c4c4641fb145fa03ef1c45fb3a17ebdd5d287eab0fd341f9f987ce6229ecfedc4060d5ec8308a252f57b1906b1e44bdd597ecf81abdb28b27e20e3c1bd4bd4bf73e597b2fdb7)))
(k 7 13 0xe6be0b7a41e1788b280f10fcfe41ad587e324a9441966a499a6b7eba55a68f84a9bdc9f561f8c9fc818461fc8cc78870b187a6a4e07c9aad5b9486c4f89d756e92b6115751c00e641e7a01a395403d240c03d352462aab6be0c836079f036b6c64a89cd40d4bcc3d40e1b4700717c3d43c67cb759558f12113))))))
(br 100
(k 8 13 0x1d110541d51372140f72888a715c88a968a785064162215531743084e5af8b23441e6c590544c9b008032e850d27e201155d04c29c3cc6559bd14ba14dd440fe54abab70106bb22de5c666c130ee6c572cfc2ef483c0bf4ac47c1f31100c2c4d47c262c02df4310588848163e035303e35230481d23048581f63158d62c1f9583b1f95a48679789d8fd8c2b1f9a8162b91199b00fcdc8ee443f33879580b910ce12761b1fb181284d88522b0f3515b3)
(br 160
(k 5 10 0x2c44365a76298232f0240a14747094c44944382c5f3a20d816220ada3f)
(br 166
(k 6 8 0xa6b61354c511581590541526d75449bcb1d431035325136320190a11015303e31513887f66107153704c128b5f)
(br 178
(br 82
(k 6 11 0x9858be02922f1290a84a4d94c3fd0e130a86d7f4150dc29989365349253f2fa689e41978451d002ba4a7f0a1766c9b1d0549474a0dbcb12f05c059741f79f77830f0965)
(br 88
(k 7 14 0x42994b315214ca328ae98b24a99424260494c5f01508e8b2008484c3100d28010909df8b209098c8b20c94c2a260579a5ea536584858120c82404a6a11d5f5164b10942c0212130f3490256a368754d421b54d42de22983e43cc095a81d5d5350afa829da5d2cc241f535a84a9f14546174203ecc548c5f05e0f09658b)
(br 76
(br 163
(k 4 6 0x17c3b8a39f810903ede2f2565)
(br 91
(k 4 5 0x850996440d984815b325)
(br 181
(k 4 7 0x7c844092998a686d0a65)
(k 8 16 0x1643abfa4aa6a14096510eab5897cc092ecfadf8034a098242c65428e85897ce7d6fcb1db005623a6594c2c3f42536914fdc09129b4bfc85329662a42994fdc59129b4bff4c85329662a36914fdc1542995ffc00855c40b0ad1967620f92ff2f10f30caee19424652faa476044a2c8244a2289b024087e89a857ff1144d812ff1d5f501302588067d409098c82c5fd268e8328484efc9b056c41f23204858ca4d428ebff812252ff0f316465091dc8a5594c1f3023a25db49))))
(br 208
(k 5 8 0x536d88c22150dced3f2fa6a140fa9a2c0f1565)
(br 196
(k 7 11 0x2142d152142a5f2048b209bf0242cd51d16e1200674743cc591949d4d09156539d1ddb490124287b97f942092143df6ca132c2704429fb8ca850f314d43b63a0a4d9645d091665f63b1f9b918be658b)
(br 184
(k 5 8 0x850a80e5f549788c73f70de745d1be78e25302d742f549b97c85612d49789182a658b)
(k 8 14 0xf72ff2af040a8bfefc09c1ef1d557b6328542c0b5183e461558647555ed82cbfc850a8eaabdb28c2f04850af7978956312ac633e6558c53f4850a8c95631db07c2a0f92142b22161895631db2ac63de2982a03510b2f90244a5e2460c534ca850502ab216a74244a92549522d0f32142a548b48cbe4a916a49522d050be110244a929a150b5950adeefea5590a162f988542b548564cb86a4fd4bc40308994b31542b7b8be1132a1414853290a656f78b3f7)))))))
(br 94
(br 196
(k 7 11 0x284ba11974a6046e54e3ba12d03e203e89fcd80250c285d1b9fcd8e8011d2985415a16d0aea60101c9a231514c3f155d0566d640b146533b110ac299dd38a6a3119725e5408a8c2cdf8b6509)
(k 8 14 0x2cee4d33b2d01f2ea9a6ea49427d74540fc9a1fa3e1fcfa9a6d64a91350a9e1fce8a90fd284a10fdd72a45c851904b524f3f57f5152d54e895350ba6284a13f52146516de2429357d46526a14fc56c28e6ea4be508be029fa22f8693f2b00c3f014f2cc3f25f54d18ca4dd488c18e85615a692ebe16b284809530268c07370779e0ec5e13076668b3c3a03ea65d118aac8b61348cdcba1147c06a64a7e5f63))
(br 88
(br 190
(k 6 10 0x1367c3f5d01e27ea64a0ae5d1f00a98464f9dd7455641950a0716214fc05423a02dacb72ca28d6be2605a549d6509)
(br 82
(k 5 8 0x2861474da06c527e4a018ba16262faf4652faf49732879fe8be9732a171c657709)
(br 202
(k 7 14 0x547c5184a84c3152cd460aa89fa858562882aa10f7006a6514fb2f47f9a160f83e07d4403530b0f70bf7a3f19054a74c1f02a3e0b3f507c66ef441f02b1e62b288a20b22b1e62b2887be98a2159443dc5115e697c8587983e5092a12160a05415d702bdfa6521f13fd662fd1942a60b25f26f150fa885918be658b)
(br 214
(k 7 13 0x56508561c2b0b0ac2203a54a22b0bd12d4b15a97f81f2155aa7883e2b0f70ac3f820a83e1151468ac645115858d65f1fe8e995254db9646b6f4a82f111593e2b288597c8a90225e3ee1e232b782b6e9517412b29fe460f81216b550828ca958b)
(br 70
(br 163
(k 2 2 0xca5f)
(br 181
(k 5 7 0x1f2b50ad961e166a4650fc6c3dc951f87af89420886cecbee6500c3f1f536fb)
(br 91
(k 7 13 0x144a35f1144517fd1457c75c5f548bea95f13f514ca2df6163587cc7c561442c3e2faa5ff41f15c7c80e5f54af88bea907c571f21442c3e0fc7caf98ca158a844111b5f11907c560f8ad7c53ecb50fc54a4b30ac221f5107d4dbef4c299442c565f204456de072f84a59a94ff)
(k 7 11 0x5a827ae048a9873f54f10ac3dc512a4fd4510257c43dc2c250ac3dc130ac3dcbfc5909859423ba258ad4b15aa788a2163286c2a0f8acbfc2b28858ca1b0a83e2b2ff13e4a6650b6fb0f70241b0a898c813d714813d714a7884a1297f87b82609af88a4c358af43dc2c2517c4c6453508ee8e98264a8487e1b17d52d67e22c84ca925d1bb))))
(k 7 14 0x142152841550a7d942150f7254fd42c53508b22b7632f040f951858a10ac396ab12ff1653c4cbc114ca217ae054ac650d8b22a161ee2980e2a0f9bb0f319422508d8292a0ab58f63f088d9192a14c2a3e0f502ba6567e328fc6c651d816670dcacfd2a0453409970ab58ca3f1b6fb3f1))))))
(k 6 10 0x4db2bba14262f9065d6594d142c4bc05c187b2bb849b453a98156685c0ad38cae83ea67e4a33dbc1e3e97817244ce1f9eca14c2a3e364569c9b293f37)))))))))))
(br 160
(br 109
(br 143
(br 116
(k 7 11 0x639c8b69d01139b53d1b07f89391a87269c71227a118c49d498db9274d1749547ec449cb38dc981ca3674690679701391fde35047dc8db907d6a04b4e3c08d28d0b7d2551b1a51a236947f78141f48020a1a42cb683113d8f)
(br 111
(k 7 11 0x1721b47034cba08fb85e69d1b274ff8e721e87a73924e8054b2a8e634d20f8a474dc3d2343c1d1123436ab1e0ca2c7d22d4a0a021f064aa1f01e8605013103eaa360334a02c213a021e23be8469345922670f392927)
(k 8 12 0xe447a4ce43f41c9726e32073263e363a09c8302139b830f180949035859c9c11c98881a3f9b87f2797413901c80afd8bcf41cda874463ebcdf0131e1092e12016024e1a735e0371e6908e9da5392123c0b691c91e393f91a51e029cd28c8364c0b1485e3e19cc4391f8d052178dc781e070c4221394bf9c8c91aa8d204e9a039212f26351f706793110236ac38e10c0a02008021f676127394f)))
(k 8 12 0xdca511c98e82f3470d9c739070db267c0f50bec3e25e61b07d9380f880c9f641387a8c80f1178280185d288700fa42e7f6403c4e4f6208194912a513e49fa27cf4cf85d587b2f2ace9148357b3f33acf818c8e80f1750b5e4a51ec41031dab00f4a018eec80f12701ee5ada178275fb0f11d0500e552717e71ee6ca7b82fab4fd0aa82910f16d07a5e0316534139c8f88edd80603ed12da5a27e0467c71eee49f270f1190d012fd))
(br 121
(br 146
(k 0 0 0x0)
(br 181
(k 7 14 0x114686dd1007242b19a96028e08ed61b0111e36e5043b005ac618ce1e02114300c1603d6a3f617a3d41ea2f1cd1adbc04238365e763798dac45440bc2df51a1a41ad6039d25e360282b63541ac2845f6043f52fb9f436daa6209ac6b8323431adb583d188d671024f37d03401818d410b5111fd02b1fd3388835f4ec004ec3416c04ed64676d1b2d)
(br 177
(k 7 10 0x3e9d9ac24c487f01e2d6231372866b8aec26884a1b1203847913e9dd282f30f50c4d67d3b0395e1ab682124ec3581368da189dbf8610d07a30340d036e6442387a81c07c47d62435045a8ac4911d023f23ea23925f47f48912534890d913b2d)
(br 161
(k 6 8 0x7b8021aeb8912d29dfbc82208ad94c472dab0d461111901de8ac8b2961fe0ac9ea7651068ff84b0f76131)
(k 8 13 0xd67d19cfa5a3395e9ea18e68b26d89a32246244df889590c42566a0a587b80fb0f716a8c2c047f1127e60fcc34962cabeb8850887881a7e6d21668d842c592ac9603c4c43fe240b79ab2339bc952c0b09aa53b5989610948ed20286158d2220faa2435b01b1f589225a4b434624963fed7530b1644a07c45b7e2487c51a2d4fd89003692637e1fe4fd5b29416a75e0350da411e250c410950d9c31224514b43cd610179)))))
(br 115
(k 0 0 0x0)
(br 118
(br 143
(br 116
(k 6 9 0x9d5c9188e796a2d52c9f236704cb2327209916b22a829029cb386808050d0f905e63f602cbcf345502c46741cac8559d0d0aaae8e0ae469dcf37671b)
(k 7 13 0x348e5840b9296404550040dc413b3d6c6e0885205030a46f5111f00c22c2d60dc961fc160f670f94aa87207fb412abab73d6a6e22320f89b1f0dc2c446c8c0040a2eb080d2c94051da100b1603948523e148521f3934b08290297c84e1182f189614938143c4b45ec8c8520faa8446c308145c07b0819614301f7e8b0c9480639054b0113))
(br 137
(k 8 12 0x7e47c5c1d8fc8e87607c477669479046ac1dd99f0799f0f11e41d6f93f901e6ed1dd91917fc3d0fb07c4eced1b230a405a3e175619cb4645c269be7b0f11ecb25e0a1ec141785cfdf84fd0b2b414164bc16dc2f14cfec8671ec0682520f880c032f0bab13e82208f88fe23acfd683fae31a807af741030f6de4eb3978c8e80812cbc2ebc02808b817a59e4143cf3a7407b1cf63fa1ea09dc390e05010673b2f0b1d0f9)
(br 146
(k 0 0 0x0)
(br 181
(k 7 10 0x5b4b2512d1c2501b214b6d5d0da4082cb7042d231462e90b68009fe9092a586946449085b0111a7b47822da35463547a1f611c7a1f63fed9214baf0b51a2e82c8420a1879414b05a7a1b0b011701ac3c0f7206823db1d74411e81a3d070343e8c3d8f41ade06a486a01851bc412f1b211d)
(br 175
(k 7 11 0x18c4dd986bdaba31fc02d708421d74b00221398fe802de31890570d1fd0fcdbc237369431045a7f0323fa13d2c6ba252dbdac748fe835d71726a3fede3f20d7a4823642f25790c5a08c355f4644abc448687985e2c35e8d61e06f256b2b0383d1f9354f4b2161)
(k 8 12 0x44c38d2251a5ce310d2105a1aaf006de41b612557cd80daf897cc630f76105ea4fbc4b7fbcae90a58c842188315fc4ddc381392a24d2421043fe0ff89085a4050c5c07f818428703fc0e240ffa5842af8708512063209f227bf887f908ba2783ea820207124a7a587f90c4a18561049d7ba3871ec5c8686f1c5c86a78cf278e6770e0c4fcc716d792fb18ef213dc8c9ac70301faf2158d40ee433cedac8ee2960ca9431710ffc31a587af21d71d))))))
(br 143
(br 116
(k 7 11 0x9d3f91601fabfa9e646ceb213ce4c1b279cb8d38e01efef1ea34e18d20effe13dcd282fe0d857918de7ce9b88e14c592e0d0a51614834171d9c0386801050362f1c61468920682a2c047dd0463a581f79d4880501070d35810a48919134298902d161b0359cbcc0159ca4461fa3e08d64136a4581a0b1a116966e47693b)
(br 102
(k 7 10 0x4e8523382bf83a0615c3f23fc9829190db3aa84ec98e86a1bcf11230070d0513a4e9604bdf8082db8b87f418b01f79d2701b25409fe836aa1386e5f3c8ebc23cffc1d9e1859d1ccf0e81e4f3a33c0f209394883163387eecf41057f13)
(k 8 12 0xbb5a684586a58742e2604f1f767a593d7805170e81d9305d353c4b238343a0143fc056117130028685d353c278b8764c33aa87f3b111f4c206464b92e3d15c349c2593106fe7626834a07c6cc215c7b1e6b498c8fe039fc8d5430a09260e9848d440c8b08e4c718292e825527af0de6c34e8783b47aff88f13a8cebf89f0ec78115ff4ea0cedbcc704b8ed61ffa749c431fcc2a31e0e260762232104cf26339d89c040288e4c7627614f5b)))
(br 141
(br 167
(k 8 12 0xce089f3b170bb0c82d09eb5b694a624d95d82c13d68ca584fa79c08bb1e9693e4f76d8f89d8ba98da1f0ce5a3383f389034b1907c409c7c7043c467679b4b414473393e5536a086085a32933e02b69d83203c47c47fc410327290d0ce55b7c98370fe54a9f93411f71b403c40619419d2b59e4d3cc0683ceec1a9040d1c0b8e01fa8f3e034a61e29a5d8147f491f12ec9347033b0353e0343c5347f09e5e7c61fc3c47f31fb411f114cd93a8cd69061a85832bb4103271d)
(k 8 12 0x1d7d3c812c10828d049d8f24e3a6c89948260483c704419d98e83271d1f0253b0949c740c03a2f3c70f513a2f34f3074478e0f26074bcc1f64e03cc74322383f44e1da50944e6ca3cf81fc8e8f8919d84e0f9d84e07cf24f1e67f21380f3119788c1890b88cbe53defd4c70749ee4e3e9e47d3f87a8fa03c88f9d878801c769ef1204cefb43cc961383e276461d8f4da030ec4e3e21061e67627ed1dd9530b))
(k 0 0 0x0)))))))
(br 163
(br 112
(br 140
(br 156
(k 8 11 0x3dccc1c19c4c1cfa1e29b2c99213506b3212be8fa1299cea0e3fa1a658661c4f41aa72208464fa1d86803108c9da658480a42fa7a6ade0f9541fd204ce1e3aaa8a609894ce441c0183fccd962114c42109ffcc9970e6a2a698cf2233b4c5319c88384287352904e5e9f65c9487670047d5b43007d757026f2014b0ce120305530047d0517d8164d4b21132272509c7b1e39e1c3aa6abc06068c270ce3287451140844c64f63c67813349)
(br 166
(k 6 9 0x122038085615802ea0e3fa0ad442b191bcc0f0e1d461a295f08214b07014918c1914c42020e624882b230c3632532cadc46313190e175710115)
(br 121
(k 7 11 0x26f20314c04bd01986bd4182b030f4d0b6c620d6c01532b21c03472e921aa0c5b6ede809b13c946061e620054c03f2c5e6ca4af65802190563fd41a4ad8d40c7d0276f7d1bc64149f8ccb198f221481d26f44da5abc0304998277dcb0f0d)
(br 161
(k 7 11 0x2f4a41f32378321f4e053023fa3797884b7a4c8021907f5467fb8609466f5246f5e91e6fc7910646f232dc3e75e0fda3cde261e0e2670d060a58f8614de8bdd714c1c8852ada8a1c19b79a8e643cac991fef1d060f35)
(k 7 12 0x6b8d40f0ff52dbc092fca4802622903e6431e487aeae21d780ce1a48f807d71a8c731d3d45f61a9fea5b78026230c84835f90defa1bd6d8c0f7a920a1c4b67a3c82a862994e6faeae2f454f25f917e5dbae3ca1c3fd2c3781d6c6ea3af14eb77921c84bf2268c7074515330ac620c8a2217d6f050f13)))))
(br 143
(br 116
(br 162
(k 6 9 0x3cdf8071798fd99c3548b7a086a4e8f2348cc05bccf320084d920fd238401999d03f32df6755)
(k 8 12 0x37c2907813f807bf03ca429324353cd9c408a8b2523d07cda8d0d0bc49e6810555401d1a0302921b8970156c0c88fb814c09fe4403c087e3a08810de931a823bc69c14934ca5f433e983e06a0c88d26d8fa4bf9d80d0a8a74c6707f4cfbe2045e63fa67073e93233a041c976f410f055543fb8ec054f78d27c4af0f79f00a96d260826665e6928a206348d3480a036f4b00a7f22fd9cdf2233a350e015bc041c344ea047e475d90cde454099641b9e07c367c336d2935))
(br 109
(k 7 11 0x39c1a4191a7b2e0f6fc0d6f1442e1900a4828f23ca295c5703406bc8305c543726aa07c27291fb01de47901d0d543e93926014307c4239309cf48d139a55de43c1edf8073f8fb90cfa92075f4a4170e9a5bc144c41488da2b80a037e1a1a81a8ade2046a3ee25e4d3cc694510cdf60d414877e813c93a48427504de4131f154f)
(br 102
(k 6 8 0xce9d3f83a6903074c9028ff5aaa462dc4a1a4e8d2277f490dd793a4ec68fa19ea252060e028b22155164fa6f417f0419937bf84f3a07c4aead29cf0f13)
(br 88
(br 186
(k 7 12 0x253ff4c8d6de6c60457fb36b1a360d9ede2ff9bc1537c186b633d0f18e3b5ff4c92edefe1550f5e3f8946f3ff179898671b04a379e5b90cde7fe139ebd83802bfa48ab8d1fe4454269d93e6d976f4f)
(k 7 14 0x1e6a0fb1802078a4eace1f077b1fc3eaa0547d3c079a829270a4bec291f07030aa138bec1c0c0fecc924044f517d8924efe08ca47c140ce0e1e2607e641f631e41b06dbcc3fece0ef65501c07674f4315eaa3f954453f87898c631b78c61e2684d5e0ef6079541535004f2751a532191be3415253c841bd8c0e31c1c3c4c079a98e0e062be741b0755e1))
(k 7 11 0x1181a060e80a2e0286a784fd688d97051712c291f0bd41435ec148527a3a0a55c14ab8539e961a218ce7f7d015bc5c4c4d00a3a028bbd8291d0a52c053492c5c4c1aa58aa4913caa860517af00a2e26a7817aab57ee9f105177b0ad930bfb262fb290becf4741a1e8bec96691713a521)))))
(k 0 0 0x0)))
(br 118
(br 143
(br 162
(k 6 11 0xfaca6c671781c1f19f496802e1fe96ad074303a3fd23387cc62f03a253d2283eb60e82f6a107090cfce742d671f01f943211ae3f6f20e4d83ef65e19d0c33796355)
(br 169
(k 5 6 0x7504d361e1ec5c2d37871fc7b018382e330cc96261e0201c1e26036b)
(br 155
(k 6 8 0x2d8dc0c01838829e01882214f516b0b29e1304da40fe4eaa462a92c4cdc641b878b4f61a56c5a370387)
(br 190
(k 6 10 0x2d006e22b89b485a018bc3fc4a3d8b59c6379870375523115060781d044dac1f22852c00cdd2c4cb21d40a0e16c1554412a8f86821bdd6826a13d828b82aa6a788a262d3301)
(k 7 12 0x30984a01abc88061089b583e42b0ad6ce68283808034b3a8073bcc9441437358262a81dec5e1c00cf61fa0e6d08a2ff27a8ff4146741772b4663382aa808ea2882807ed689e07aa99bc80c368ceab321a8067bcd070501bf0d1b44f1f03e4a1011a46eea04da4a137054b03e4a15385a7b070f7222b172ae45414f013d6f)))))
(k 0 0 0x0))
(br 121
(br 134
(br 100
(k 7 10 0x3c8cceacb09c7c03c4d5c3b09818ab1f65cd9b9363386a3e03bc89b917f090741209c5e6cde1c00aee0f07b904dbbc883826ddc1e458c9c028780e1e5b20f220287dca0809752de6c02878a0402ecdb879ac68f26730e9c1d5bc7cf26a1069c1f933a4ec4c379631b)
(br 94
(k 7 9 0x33d8c2c790733e9c15025e4d415036c5ce07ef6e063a0e9b83a411e5961fb107848c82f410790f07106766781f064ec7224883e7907079225e6b0e01e0f221787c07cf64f21e0e822741c5e0273c099d2bcdd09830f358d)
(k 7 13 0x49968b99118eb90f8d771a479178d9280f6d2445bc88125e7ee1a413222f3ff03ca8dfcc3ef2243b387c1bb87ee07e79b8870d95f307275061f1aee099b90e03f06752f1b2535271fc1bbf8ca1c378d06f9e138dd1a830f11ace910d97b181b6f21d1a1e488ea368d2f355b)))
(k 7 10 0x57bb51df45501e30245491544549e708e45dd270101f022d80302922658caa4091cb6932e0b17dcb4732c339900c0868481998aa80dcb034cd1c09148341ff9dc0e264b80fd750d09495b6b5f))
(k 8 13 0x2da78a89efa1c5242640a7856915245c0711454128faae48a924eaa0216d2e921c4c42aaa10eb69a154f099511a8a003068a632700a028e00604571fe1c9b3a41eae02488da3968574715e04132043fc2a092b809210ac8b48633a644842b0e1147a5b630428239a48e6c7031a0ebd2050709c0e02b7c3fdc883c0879d2290f414d405ec6311448b1ad84a8720e4605a41683891813489c3c0410683021e15d1c02a08ee05243b0984e6905638d0365))))
(br 166
(br 115
(br 140
(br 155
(k 8 12 0x1c4717504209710492395895c426c27204d1c134507c940864c9644158d51c959185b39134512656488e44d1c0b945c438879c992b0b485e2b01da61d58c0e4e4a309d41f3a8227e3763a94524252710c8e04431d4c6309d43c851ea4252285218a188a390f3d32c42d92a04727e23b8e43ceec250251fd973907d57221944fe045b6a97dc728a921f824ee3909b711f50483f4f10ba4d349441269dd268a4e2083561d30e27ee272f4701)
(k 6 9 0x1de1c0900597188a5c49c0408dc8ac27250e32e8e1c461519781a90a6462049725617139))
(br 94
(k 7 14 0xf9880e110104d99778f8042c4615acb6708996c2624480cd82277823c73610812c2161986197470fb50868e1c4957612a489c5d38a38bb1244dd325db1c51fbdd45703f4573f1491391c2c430347e37612a484a4e65a3cd80787ecfc524cb47591d48612b88eaba2d23150cc05e594e5c65ac92c12bacb9885a0781c84a447127324a2a00863078bc864c53570d03)
(br 82
(k 7 10 0xffd8c34635b0e7de0512f733fd0b002cb73498180e6318dbcc2e979e686f12f03836e66ddc4d80d8c677f30bc0d0580ebc401838ddca383109a62a715750bd443a70b14c18dbe581801042922aea218842c2103070b62a66cd89bcd036325)
(k 8 11 0x7501b1f787776bfa9a6220a62aea0363250242b1785e61e5a338ac032f00d8ddc0b07dc0c0363255b1d4bf95f11d59c7507e57c4ac0fc9593603b91fb04a16095722aea22158574313dedc2bdb8fdc01dbcfe96efea1fb721e26ed4751501b1a3801a996c340040d6d64635c8b2035b77006a631908063ab18060eb64a0a97439da82f546bb6e4550c03f4346385030d37e17a9a41faea2a4225ee44a1a7042f752bcb4793))))
(br 121
(br 140
(k 6 9 0x1b9a16dac7282358e4cc02a886211cb198487209c36e4090681c248680e11095103293c2b6020cddb2cc091c0431a90ac322badccd45013953)
(br 155
(k 7 12 0x5d04a140107d75964ea98514907c86cb0f311acc09965d2fb89bcb5fd00a38678056d44ed4326c23960242c6bb181a99285b0d19e012e86c09683ecb06257d70c4aec260e58163ea24db880c53fe25840b1f0d0063fb10c2c7fc1495d44079887f81f99b43610702c06119688e1230800a7f8bc49c8f12cb9b1f337)
(br 159
(k 6 10 0x196b822f214c041210af2a61484ab8122e90b5ef2461e14c2329d7bc8583e6218386c0f99bb2c44471194cd82d230480ea60dc3c51072905a5e361684aa6098503)
(k 7 11 0xcbb1077a8c0888f81e0b0812f3750584808010f013620384405d4090447c1f12422ea0216a6004889b8b5d59616128b42389c341fdb0919b98cd84a3707e44a6b090dc8103f56c241687a963325886619c48c4a43ca50c9441c340423988520488c470d31370dc0d812d9b01f3ef37128343609cdc4a1b8c64bde5931012b62516cdd2627855303))))
(br 143
(br 162
(k 7 12 0x1ec7b8fdbb9d38c0cf182d1c0b2d6707182c6439292d674780b01816230c8faf986e331f9072520a434ccb676640f8fda6cf6032f00c018061fe9601abdf5c673a47e8f68b1e1e6ec033c8875c3843404bb5fbc9764921291fb0708717bb02a2e863d867471797cb8c64072920c599d3363)
(br 167
(k 7 9 0xcc2e1981534190850c0a960145c3f952999880b90828421610c3c02b3f18c88803f50c3509c3de6fccc1fb3f82ece21050cc0a161a016dc0b01fe96ad19878c8594b19908160ff80f6ff4337ae081c87e82ab42707b8725e6961c84e1e0b33bf0d29)
(br 122
(k 6 10 0x10e1d0874b348b88d0c4310858174d18806220580c3414054be4870f05a58c80d9906f3a3f204c7923510580c1c4b0f29)
(k 8 12 0x2b43e07dc5a597f2f905a23c60448c2c290a4860ff4b2749d4509d5ccc710a48eb43c1d0445a2c89a58ae14b7c8572903d2c648c0d1081a217b064422618844520a5aeae33cdeb5be48c5e1c3119d1e225b8a2172b82e1babdf8aedf2465229e74c620bf82d29670d044526795c4b2bb7c86aac25ab4a4861c0cd5c4c1e4cc7c44799a286e335723114b464e401a588a9a02c07568702c6444191569))))
(br 137
(br 155
(k 7 10 0xfc1305cc450750fd315900e6203baa180e770b170fe5069d2741cccc100e620b06c07e4fdc846b6307431703d4361ad141ccc4c3aeb879893981f67517bb2ec33c3c79c264273aeca2ea8627c1f6bb16eb2a38207d898c89d1d51f7cd510cfe40f53ac89783f2219fc81f628ea8fd81f7221e218860f0c909d4352b070b23)
(k 7 9 0x1480f3f314cfdf83f207e6747b3aa3cc875a72b4c41ea1e159783fe22c7b93a1f12287d8ea299f0fccea620e32164299fbf0060e3201f6df2460080e9f118788c858b2b707d82e3be791c3d44737c5f3a361cc110fca18584533086162e2329072113))
(k 0 0 0x0)))))
(br 118
(br 143
(br 116
(k 7 10 0xb1f9903804cbc51522098268a820211c1c6cf4608ae479e1342613ac21eba96114648ddcdc15c1c011f0d2dc02b681c61008f86e08130d0c80dcf04e7c1d6a96098da1a660236a070fd08a223fabcf83635cf2339)
(k 8 13 0x5e78743787358619f6780fbabe79b81fa66720fe32ea08c643c17033a58782d85366e058021ed622ee0ae6e460056c820e8ae466e1a060cd8c1fd047ed6427dbcfe075b15cdc1e95d042266720726eae38a5cd82b91b7a8540c0655d6c570324e96ba0e55c1d1389d27614b3703a72068099878982e00e1a56cf8b808251708c1ae20ae2e0eb61eba427bf5d1b0cf6f078b20d075b397b))
(k 7 12 0x7faec0fd477f1191b21e0781c752b7657ec3fc6c87c380f450f8a3cf8116c94e1f3a0643d1455a381db8019fc8c97e2280c76dc0e8781ea16839ccf82e1d1be1ea0700cfe46407a81f1ab6c838086e7c038789b23646160651c9d772288db71167ccc4f9c8861f10c3e7f200cf858b80e1c98e34631b2321138f1))
(br 155
(br 146
(k 7 10 0x1282644cd9b8132715d12460124d0b252344e8a92b604b44d1bb1384e9f025a48c1b9788cf3723095665bd36309b2d0d26c94cb09a3fe088f98783e16124681d65260409a6c4128818c2160e01c7ec07d910d66169204f64b5030d957379b0091f511bacc2d8c098ff812139f00757dd01c4c9c1304da8d92183d58cb32183c6802cb690f47)
(k 6 10 0xfe02f1910f276303e61e0398c1f230201e266e18c3330c88597207fd5cec4e1e121581e0e0183c9e351c03c38994887b48ab1b26147130f8d35b3))
(br 159
(k 7 10 0x26d0c1c0cc5b5e46dd1464625f64cc24af0de6c65afe84a38784d936464e04a39b89d13f2f0212660188e018288dd933095b6308f366ca6c5103236e8389b8ed6c85471763ee4d810935)
(k 8 13 0xb9777403df422ca239f82f557d9d8828c09f493663e121601f0b09655301d2a18c9d2a63361ba921a649410d395f04bbb0d04b74094da38330d11f746909493f0103352090b41ba38ccd88d1ca88728d610487209310dc1230654e4654c190aeb6470ae8f66260facf74395307c242c34848d2270d00e6e2dc34cc69414701eb1a1391c1cd441518921ca084939a30d0b7893953950103)))))))))

set_option maxHeartbeats 3000000 in
theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro c hc hs ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · let fixed : List (Nat × Bool) := [(128, true), (150, true), (129, true), (149, false), (136, false), (133, false), (151, false), (154, true), (134, false), (165, false)]
    have hbits : (mask true fixed, mask false fixed) = (0x440000300000000000000000000000000000000, 0x2000a0016000000000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal hs ha) (by rw [hbits]; exact closed0)
  · let fixed : List (Nat × Bool) := [(128, true), (150, true), (129, true), (149, false), (136, false), (133, false), (151, false), (154, false)]
    have hbits : (mask true fixed, mask false fixed) = (0x40000300000000000000000000000000000000, 0x4a0012000000000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal hs ha) (by rw [hbits]; exact closed1)

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2.result

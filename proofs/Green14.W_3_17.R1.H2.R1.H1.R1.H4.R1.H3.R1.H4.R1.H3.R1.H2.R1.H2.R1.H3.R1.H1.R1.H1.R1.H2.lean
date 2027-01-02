import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
-- Credit: @bigdegenenergy
/-!
Green 14, W(3,17). Exclude 2 prescribed colorings on cells 0..278.
The initial masks encode precisely the positions in the hypothesis.
Each round reflects only the cells within distance 5 of the center.
When several splits qualify, prefer the interval from 85 through 193.
The branching certificates have 87881 leaves before up to 8 automatic splits.
A leaf consumes one zero bit. A node consumes a one, a seven- or eleven-bit pivot, then
its red and blue subtrees (low bit first). Blocks have at most 156 leaves.

Checker and soundness adapted from @bigdegenenergy, Apache-2.0:
proofs/Green14.W_3_17.R1.H2.R1.H1.R1.H4.R1.H3.R1.H4.R1.H3.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H4.R1.H3.lean
at 8f2290c13ec0dd27234bae7203073cf96614d209, based on the Green14.W_3_15
propagation checker by Michael Siebert. This proof uses a new table of split positions.
The red-triple pass uses the padding to defer masking until all differences have been checked.
-/

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2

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
def choices : Nat := 0x440a12f30cbe4f90685041f7000706c461f09051d6277b8ce1025108b4570477831bef10e0bddae50b3f03cfe71881cef07a3e062ee748605428148686ef670b35e4261a8ec44db7d0d08a3f6aba9d8246e98472e8180e1a2e62190490d36e378924e50381b43d690b0ec5772361c4bc5313d9ca8630f1ae8f23174a6a41921ce03e6c9e8b044362705cb26396d04c339134fa50251557e3a261e0d2644cae16cb462329a8d01b32cb8c040ab962c14c168809255178dcc85ea759e6232b5998562a1f97c60211a0a4b93c91c96715dad544b73996592c535a7974955799d60ad49b08a2663a9bd3e5f3fa5d36ab509dd4a6d54a8cc6b3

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
theorem closed0 : ClosedState (140 - 6) 279 (0x40003100000000000000000000000000000000, 0x410412000000400000000000000000000000000000) :=
  (br 178
(br 94
(br 165
(br 179
(br 126
(k 6 10 0x7a125a178b4973885a7607fb75c1c0384a68ed1f8b371042fc5e093714c127a4a0e1981b3d092b3f16c8207ea232f11f8b19)
(br 96
(k 7 10 0x9422088cd2e7e410971fd154ec45253f0ec07a9284ae29d110d070dcdb0bcfcc1fd024464a9a7e14c12a13f32842fb1fa84a6869580f88cac221a26b6cb44d1eb6cfe942686e8a4a5115e1a371bc461fdb2b17)
(k 7 12 0x5612370acfc19ea6561a0cc7c0f9ce5cd4533993acf1f2b17230a40d250323e0965cfe2c144347e5a068f81a3b19ebf0d1f87a81a119fb5928762a82423289554cb45f8243495c41c1f92a08230d034233f250761126819cf230d08cfcb4539b97e1f10b69ccf230d1f2b79)))
(br 161
(k 8 12 0x98d0ab4a8b47023a54584ed80487eb7e9a1598d4c119fa83e5544428848464215cb3b6aa1a954350e2f2ab5a649446a558b63155051c344eafc765e01ac65f5a134362c9d1e9cc8e826e5f80f5556311ca5bf111263b2b0262cbc11c596aa12ad288a16afeedb93bf08cba7656360ba372679413f1b6123706cc91aa3a680af6c246c0573b7fb67e4e8897e1b06cd51c8caf28b243f6d8d96608ad48e743b03f6b2651855917)
(br 173
(k 8 10 0x1b0f5034cc1b06e29e40d1507f26714e811868467f8a08c34370915638b02f3f4d01a22b20685e9a9e5d0b21a2ab61f82d06ac88869931287f2591987885a09710be44a69891500a3208968bf2d1087a4d090d2d4323d824a67a7f8b4a09f0e09370236f33c4d6b092d1106e122a2e85a46594e9389e19e255fa5c68a8bea3784d3f5bf9313dac0f12fa80f1634ea5e788869661758e971a1d93ee44e598464f3d3f1b2b)
(br 185
(k 6 10 0x27968649c11c7c476f215ac847ad4f0d0349d0a609db1bb7966377321d3a6f0dc24e659e32b151b6375917)
(br 125
(k 7 10 0x4681abf0a929051601a2d11250701ca54f0341c72e5a220ea559350b29d5f93813f1b785c84918aa096f251502e6e3f4118e7a469187e9e0fdbc4625e3ac87e095d1b034bf070592d070940ebf07c88c3634049b97e0384968534b0de3112b)
(br 119
(k 8 12 0x94118f8291c2fb0fdd1a1e20469adee118be9a1e24ab603de31125071c52e17dc88223f7630a14d08f192a098a970b80a4708a6871a34148f8a4f23407e3113d0b617c504b59071116d3cdcd41fa888cf1d83f31527f1dc89e27a08122b1a1f94c5304c691a53e3113d29c17232783d152788e340b94c8c45a419e2fb15231555eb24fb91343d59102cf152312d3e34532a8767ee33c8c253d8d110f10964108d4b071fa8f445e42a258f53c469f99429a1759372b)
(k 6 10 0x707882a4a17417592f0a958872d20ab41f8b0e22084f6b2f254b072b5160b49a2209e972e5e0e6a1e8250e12d425a024b444975c8b63183d66d2696892f072b8d)))))))
(br 158
(br 176
(br 159
(k 8 13 0x698249e01af43534398181fe7e1d9165c3f3587c5f9487e8a07121140c3e890becdee17d9cc7e1f7b63034ec11b38e6061f6b470f2ac451ac3f5614b79f9566f8d07edeab4b88859a903484cf3b01a7631bdb92ac1f448beec63b13c3ed61e8e7a1d8b2de108761f2220fd5453d31ed4ee611d5d2e1246024a6b24f03b305f68e22b5956b9cf19edeab9317b9eb90ed9e8ec669a9c3780e9e941f07a84c4876448f983b17dc99fdcd604e787f8d6cf639701)
(k 7 12 0x7170761e5e0d63b1f0f012e41f87006720187c046b3700ca5bc5439148c4339c8dc33e990e7e52de19dcc049c2381ea761e2cca4da204a43e17df151c3c76c60fc5a093d1baccb30d6f0f416acd98e61f1d87838e62d2cc34c40f50f8dfe0f517e7fb264bae58f8c633b0111))
(br 196
(br 169
(k 7 11 0x61f03cfc6e5e0fae45c370de27b59bd18b937bf9cc0c010ed7263e3558462e03eb4347c143987c5c024ed2c3e1a2e405665a5789a2d592fb14129cc29f8760f879b8882fb9293c34ce04293c52786f18ce0d1cc137a2c8e61fad032259e932fd577a7e1e0fd645903b31b)
(br 174
(k 6 10 0x2f0783f2f029c811b300932178f8d6361e6307e220bcb24a99399381e62f905390301e3e08a696602844e40208926011b0fd5a3e1e460086cb31b8883e1f7a1387a221b6717)
(br 171
(k 6 8 0x34c7e0d0367e008fc581dc6b18945e99c3c6c409299e3651ae4ec045c18d186eb31ca79660d80c0836010e55e37630f03)
(k 7 14 0x8f8a21be247cc0cbf034a2de0f80ad8022e055bce499255bc01170fc3e4f5b6ff0ec511ce28391f398a8729ec6008c41f8b7a883f161b8de3b0ef142a9a590fd9c314f5b0021b67171444fe300b1887991d84f33818dc7ede27b19c9782f1ac173b011f05e35df8040c0117b1c38010f9818731fc087e8a07c3fc766b011707e039b00c7e8d8103e2e0301631b0f))))
(br 156
(br 204
(k 7 11 0x7034125207c1253620388d111c7720e1a02a880293d2842090d2a49a7e527a03801a79354e0a09290140ea26e028270194d286e1b8a8f9c81b948eca21b97c387251238bc7c0fe4dc68e2205207120264d1b0225409bf39346842032fb471b0f)
(br 208
(k 7 11 0x7e9a7f047a762372ad121e07cdc14f4c9c5186614140ce4035bc156c2503e14d331009470f017d87a3d6ae59c6c5c1685e6e3e0d8ce2e37d31445e5c9477c378d845725ea2e46d2c37ad0d006fe29338f4ab37023561e7e0e6d8396f1928cf429270951a5c894a42d1e99eac6c210e43923a4efc24ab3f0fa5)
(br 216
(k 7 12 0xbf37956811b03d1a2fb651281a3f53c58092e59c6c0d1b928b837bf87c3418928884de30c5fcbd6c0de1afe0edbcf4142207a0a096f5f948b11e9485a3d33d58d8524a0070236bf0fa50441b81a8c373b2aca23e1b834a41414c0ae48d8914e7f563629412d31b2507)
(br 192
(k 5 8 0x5f61ab6171c8281b0303e362e1e01ad393328466b0187c7fc140d1f87c29091b07)
(br 212
(k 7 12 0x22c6f2fbd281ab603825170387ebfae0881d6d4a3fe0dc1ab68f703e0d1bb7897984b0d1fc59f882a1b518b40d8c83c7c0bd4440e7a02bf97e1e1a20c0e3394bf852073d10233030f3f7b00f3f0305ea4b0d1bc4a29816acfc1c2d0de0a129bc546f1b0e44426969c1b9798bfd520653417039ebd8670f1b853044957d375c7b05cb6de22d9fd94f44850382e360a86c940353b1d3)
(k 6 9 0x16c142d82b282e113111a33c0ae45c8d40ae467aba51b00a358ec5ead720d7563905330e56c1c5c838a53d1b82a17391125))))))
(br 180
(k 7 12 0x2440a83dbcdec0d8781a2a0dc443f08c243e370f0421a12848a8b8671106e3e2a2847c3e2d5c1b979a85160ff81a6f5fa164ce21483d8dbe40d0fc1b5a8b0c40f1bc28befbc801a7834731731246fc2f02b782214944143b4387b1998110d0fcb75a07e37278f70359)
(br 200
(br 171
(k 7 11 0x31878681a621b17f222cf186c1c1b0dc1c310d8b20ea34f95f0340252c34b32d074582579173b01c063181cccb2422c41ba957ac82d0703d66374f4a0b80c05c3e44cc3f1529263976a8c0d64a35287ea303a785)
(k 7 13 0x61e07c3c5c01c7d0e0307c077a661b80e9c0de1cd3030668ccc03a74f09a0e115560e7e0f8688335878628545035920c22ae55639851f00e3e76f20a14a53060fb18064a1cc761f0e2a19d161685e6cf4a0a8121e074e2f43c8a1141e9e21fa50546759a28bd731f90247090f03591b))
(br 192
(k 8 11 0xfa0b8f8793c06c3c2a060d8069e018aafcd38291b003a7054f2cc02291505d16a509eb4a8b57294074e1e1ea2941b0281d581b0701ea1f0da503e0a0107c5f5091b030f0360ea50025f3fb034506f0fabb5e9409068dc0c5564002070a4e0717e1cd6a94ab0703432069e0a1cc3e065f804fc030f8c68e01808683e2e1e318191f0115330d3270309cda2e215a64e018a9482386818011f170f02f460a74cd3ad45b790a011f2443fa72c49a23d3030579)
(k 6 10 0x2441fa946c3d40352ac803a70ff8df222169c3fe8a0ff9d8519d82806361ea9e21485a7910074e59930090d1b85cec3d43c050043c0502e62ce0b87c882e428049c0a0bc0206170f9333)))))))
(br 161
(br 109
(br 183
(k 7 11 0xdd0b11ead5652c5c2f2887ab557a589611b30f93741f2375352cdcb3bd0c49fa13f56b625e4c9cd443127e86e0e2ecca585a8ba7983e49a07cad50637660616a1f235ed40d06dd43c996a870bb6ab30f96e9d8452b0961f36b7a013f)
(br 159
(br 176
(k 7 11 0x8e1fe06af4ec035eb5a24110088bce0f129e244b59a38fe8bf1d9f99e5f51d9ac44e71d8d7120259a3a7f8ba18c1ff366bbf0443e6b0f137c4b1f91847668e2357a011f11c02db5eb5c4ab87e33cd602452300c7e71358388a0104402036bb39717d45e5e97a9b60f901d99ae1187d5d5e533f8b)
(k 7 13 0xbd76c964625ab896b22e19cb32e0609e69a2211a59664b0f90462fb608cec11838db238b933f22c5797984696f417b5846b3bf08d7d459810bc234b0969e62591afa9fb8c58b4b85ed61f907677e5988d7d4119f92e064c53966cc20c8e5d2e340ed42652d642bed92c2fcb95c048d163992c450091ecc0cc4b30d68dbd07136aec58b55))
(br 171
(k 7 11 0xfc5a9f8966e6b4d09fe9707e2c0cbc528ad0a7e1f2298c4aa1668b3b0f911c1f23f5230f95868bf00a981dc99c54c3b4d03e5993850767f3b6a00802a627402767e5604baf4ecb9190a0112c3f3aae4293aae0ff93a85b597598d17)
(k 7 10 0x7e0f90568e22d440434b52754446a5919645c00d3f56a2b4b150961a376d8b36a5e3e1345f9f9443e4141e49333b53f2f025d2a3ed8a2062b0e11a5103bf0689907e2c0cbc6d93b7b4a28818a8231f29a34a201997d919624d59474b311783))))
(br 102
(k 7 12 0x8c672cef4bd6b97af60e08c6c5c25b3af4471607eca6ce64de85331230300097a8d9180c1b298895868221b83ab450d7ac403a5acf240d3c67047ba6707159ab5a1713cb1230a75a29a5b381e980d2306c44af03a5)
(br 81
(br 115
(k 7 14 0xd99ca703528110743c68d513c4441c031b01c850d81d780e5201af42f3a87b510a872241cafa55901de5541491c8a364e88959aa2145d7e0d111161701da9546e0487419077e0361d1c831561eac55d500f4a49c28899836076222f1a046955417438ec221b2b01)
(k 7 11 0x3e25e8d9642f52f6b4bd00d2a98680e015a8ac0f62f70d4703416b5547c06e140c06d2cec0300eea14371c5a906622e0db54020d856d41b43988181d8046c222e56e600b5a1ad1c22012b0d022ce1f17056e60dd88a75a02a1ba929da836012b4b03d3))
(br 151
(k 7 11 0x2a8aeb42b4b193262b2ab18f906d502f922b14a0aaa3e5a8adaa4c916999328c18e682073a2f42ea524c0c563e01a08085615ab21a1f5513207a60a20206e70e3980c5881af6d44fd00f4c5e80d2dba5ea0e3c983e0fdec691a0fa380420914027fe8b031cef4acbd551b)
(br 74
(br 179
(k 6 9 0x17a3e2e1582bddc72a868b3730f819ba030bc7cdc9d00e4c174384406418d2a9ba032b3f)
(k 8 14 0xd12c2e096a606dd0dc700c1041d0a077ae605c2f20e49fb82f072085c9add9302f0a878d214dd075104482566e0f8f2bd0d6aaa90e4c9c52e0e238bc225e8ed04fdc834391c0743d580e172f214442c81a0c98116a80e1441878d21c1f2aa2384482567e5a93f456007ba1a17c705c0da28374e066a806377ae606af55401f7504365e8adccb56e8ae84aa2d5bb4ebd033f81))
(k 7 12 0x3e411ccc407e4c0c0da5044ac0d244fc03055ea0873bd338622b59179d00a111cd8c0c11a500c221f171643f7f39a0c284103145562f1f00c6e3f2ac7c441c031581a0a1f8dcbc3700cfd061c0f86822413719dba43a98368a7e104143f60fa98e77a060d836bd2c818b2bd1f1701))))))
(br 163
(br 179
(k 7 11 0x1120e189445d4a2ce34625103065aa08419892881b78a28500633123e02319171f3b20bc9aa1b3540dcb8071232de414381f4b6a84b1f6a90464ec2081a88a83e6f0d86f031463203038fc480f98c8f81cec1b415d)
(br 151
(k 7 13 0x1f1123e030d0a2209ca38ec3b1c8fceb840307d8c3543272a5934c80ffaa9ca943c409295558c0dd56b5665280c6625bc03c4e2334a4483c58c6c1f07c8cc0d390343f160deb41ca6a5b548319288183319a59d29)
(br 186
(br 149
(k 5 7 0x30c842170ce390e1081842461a088ba821273)
(k 8 13 0x11a850ec340d0edbc1dce9c522488ee4c1eac974ea249d3b1fb80d3b087264c17ccec6807714483f3aaa72f20e47ee41a1e36fc0cd58e44f11864428704c6b791a0493ce675fc073f8628f8683e0ef2a20dc1a192f103ff26725b0d33952c9839930f124e240d16c329ee30a2689f1a5d45a94710be4ba4f930069e3fe733a29e4c03069466f194f2e8e32fbce8beb0af2c6288726b276541ea892f90d69ee20f8fc359b837140d4f930729))
(br 200
(k 7 10 0x154a20e85188529480662b2224b81ab509a7e032900cc48c01d38363197194f00c831d83b0d8d01c076a550ecc48c0c48c5cc7410828e1f031920c7627462464eac8b90a064282ed53b070979)
(k 8 11 0x652ba294a4d3018da171407d0629039d077562985790c4bac506e7f104071207c5c833b562147c3c49d51796501b8a590460300d9435e43756a94b11b8640c370cb58037f19206f2ca9e420a634aa510820662111c21e29b0763252936c6073f72900d47140181ca574118b85f6071bd443206274ec890bc4773a725c9bc19830f12e45c98d3e67476a2ca1da153a070fe3b3901e345c8394da852aa22a0c7629196b7909)))))
(br 159
(br 176
(br 179
(k 6 11 0x65661f9cc0d8f91757ad21bd72896f94e848e659a53d1a67367174b27a398bd473a705da48cbecbd02f3a563de97409593d0354e691662e339faf4248cec450256445672947e1fbd87)
(br 125
(k 6 10 0x149143fc6d8908e3f532285cec472087fa0bb3e4dbc52451513c453d87ea6463203e446cf3d2241c1eac87e1723919d8481eac896ce4f110181ac712db603092321)
(k 7 10 0x9e2a2101c259c13d9c1a2a01c3452310908d0e4f194d01ace2905f617db7868a4544b01c34622580ca4244f5e8cb482fb0d1486d2301a4676398fc3f0e5f9153c6415e6474ff2528403bd0bd78690806a383f296b3b090f12f42e068a454a5284231bcbea225ea6388d2c3484259d81c07e30bd4971a3112c7e521263855979ded297b5a034541fbd7b193d)))
(br 179
(k 6 9 0x9a502419a508c3206522959ca559450ec8103126cf19cee5c671eac8b849b3c08f694441f0244606415d)
(k 8 12 0xc8c03210ca78671900e0fdaf40c34842509c50ba0fc20170d69e29089f027104424c410e28541f1f82a1fe28483e3f0fc258e2c0ca784b1904ae84e2788d06962a0c8961909c5108421519e045d0fc138a460a83e32214f630301e6a107efc452eb89180dc5210063fc50907004a5ab8a87115a70548ff428c806424d95403191284e2820c3c47a22120890896031559a529)))
(br 157
(k 8 12 0x1f8221a5185611bd045645c294a4b5560ac527e189688956235e614222e4619f4c9ea5294b46998822562e1791c7915a097a59056298d29a588869081705dff1417d69043f0f8bbc85e1fb14ce4e5232034ac4187c34a454d30680e413f0fc3e2e150827eba4389cac150943e1a1720e411ccaf3c1f5b14cab4a5a67abca5233f1261e958fe8ce2307c7e7aa325171101)
(k 7 10 0x3727214f0dc236320446063110a3242998660190e98df4a4e1b8bf1f0437e061a1b92cb10c896418c9281848a829094de2fd2ca4345412049888817908dce46990a883f3310949a62e59403330d0221a17093107c5)))))))
(br 82
(br 104
(br 176
(br 159
(br 108
(k 4 5 0x17ab4ad4f52bc42f60e89c162191)
(br 64
(k 5 8 0x3a6982adaad235f308ebc912e48ec66a368bc49ad21)
(k 8 13 0x3c757a672485ad3230d53c3f248160118cd4e2bf12d0e39e6797d53d542da2497827bf2af3cb34706a06bea9e07c9224c8ac8064967126f43f568925a01e99183211de83ecf1391c0d3e3c53fc3f2484649126fc4b4670083c925e1f87cbd496d19c0323d30fd7a13a945e21034f0025a6d1793da75ea0f925a60840d3dbcdac07ac874464f0b4d6cf3691dfcc090a9a6e27198cd403218903cd3232f4069ebea0485442079ab387649078dad3cf010d)))
(br 165
(k 6 9 0x543417b86dc81a378aed81e413f2cc1496b781c2fe4dbecd336bf981ebea1a225986ff48aca48e349072708c16c5b6c1f118c8e83f0c9bfcbcdb08822db4f52d5901)
(k 8 11 0x24843a64ede5203e4f698ab7888d32709e320611310660e9093838913883ac62207c39036f008a8631102167d32782d290e4bd25bc178e85a92d301273502a3e238e904c7739bc2107270544210928e2621aa04420e31a042ade2229444490b73c9c3e528465169178e80b683e3b208448e2383a3b10889058cd50cce22262018766bd503fb02220e0fc7c41031b5a62f1d010f)))
(br 156
(br 64
(k 7 11 0xe408ad83d41386d243e17d8a4fd8cd404f394ae70f504435272e50236c6ee1483e3f350366a1f875dc3929708ff8089a8a4f46994d9836eee10f52503dae03c72ca3310bc81eb3af08cfba27092c995e2504449058841236ee2b46c3c1d310f1)
(br 112
(k 6 10 0x2489209c8eb4179b388c0c290e4c6ee708a49439357f14ff0061e790a4945b356b0a43903bc8725b35050940940c858c039351)
(br 40
(k 7 13 0x8d7184e726a7707e1e3905f6513d07acc1d393509c36eec6188178399837021e0a91cd18100e0a665210abc2aa326078270a82b2695296f03c6c1d310f107c27493798fd427f8fd4d41789c369fe3f5771282aa2c6296aca5290843cde6079fa8161551936ff1dc4a3303cee1607caf4075e38494ee425680a815caac72250440ac6925b351ff)
(k 7 13 0x29288e4d10375a1e1d86ecc052b58ce4d41ca7f8fd4a2ee1880ea22487e062386eb43c59819669207299304e520f12a52de529246c1d310f12ac72038c45bab06c0e1e2481ca64c0f06ecc0539350929fe3f5770361a93b853fce13f525102330f14872ab7919442ee251a94ade603c5326356b0a4f23505bf51ff))))
(br 188
(k 8 12 0x14a033393c3a27a83b420227abb81b4945922a16352878222798c14491b055b427d2bb80a6d01084010da497e010046e94211dce6f60ed0b18797e80111079427b8b01ef74aae0237e0ab78282492888584508a480a0308d28d845050dae222621bc760a0b16c0f5a5110108406046fc0227f8da4836010bdd5a2f3f18b00611068d806943d644f13d8c4f0ec74c40307c763a0209c22c6010b2fd4a089c95a4f23454870f978290d11630bd4a63010f33)
(br 200
(br 146
(k 7 10 0x5b43b0e82847128b4042c0505a083100828d37d21cfc3c0c110782c31054906218a082ac61e104342c0e4ed8c3b3105ad09dc270d683a2d1e80c2702d6b7d84ece369022d3f10143b0d1f87c7fcb9d30107)
(br 96
(k 8 13 0x4a13c9ab349528d8451b138141ca4110d84508d988a111d9c829884f52d01db42481cb61ba2044fc4115bb31c9a8a5110451ff2f7050446788968580e150255b529a47fc45b40468a0889071c9047fc490c4e417c83fdbfc1b910ffa085f2910fc3a031ff07d70013f598181d06b547e5ee4f072cc1b209fa490e310d9aa1b0702c42835a7e22083f2f74080a150dd69f88413f01474d10d0d8ffc59220386c023fe4f5a50f)
(k 6 13 0x16c1053cc4d334c7404633509e20d698891ad27b4efc0269b18786329078042cd30de28b3497b8b45f10d6b4c7491568b6f429104221e9e670733)))
(br 192
(br 146
(k 6 11 0x720762c06026a189ac7ea0425e206392088ec61a2087e06021e24834410762c042ce31c81e39632ac521d8423591396f00cc4030105)
(k 7 11 0x6a7722d4a1f1ee528774f6f34f504356450a9aa1b04854d3210f043a60781e0e07a49f896d4a1ea5fa228ee354f014211a86878555c12884a40592809ae018fc076b084347ea5f21e2d8155b9107ea05450e4541b00d5a0a010f3f135590c4d3010597e11c0cc4291d87c1c31009221f0731c987862070067e2018ff8080a270b4040115633533))
(k 7 11 0x79088641d0890854253b8ee1ea084a5646c3302a3199c99489e150691d330ac9a884f6577050755e318a90e1d208484a8e4750e3b0721c3ac6661059441310d86639070f2f69169b190878596509c224a17d94644251ec0c0f8b2f102f37e87987fc947991390741dd1044f411b3244e56c199482a0523444f411b33b88d812883a8e1e08854f233396335))))))
(br 194
(br 165
(br 179
(k 7 11 0x43824fc07268680b8c9251403d4e20e3f50d0352444038fd4461a08c342d09492b59044f21d81c7ea492b19e7663012221f1fd33ca52485e4c3d41fa9243412876b971d06c3f3d1040e49095d)
(k 8 12 0x2f661249cf44f1a9a64f3685a3f5f36cf4ac1d2e964c57703a4fb96d8966dd7ac95a48c5490d38ac634acc7a5652361a9e444978a04ac5d0fc2d115949288562f0a86b2d112909074a2298705e974f18c54593b84959165c4a4441158883c604506cc2bc45243c5e41f6384d27e387c15234b07f6cc7119f82a1d34c8c6b38dfdd3ee44697d4fddc60844b5f3692045a4f0f117d78c17b36b112b0d))
(br 158
(br 169
(k 6 10 0x62dc8b83a212c8b359710394b1dc5110fc3d291720662a5ddc7a7f671dcfe019678d241121c772e1a69812572129d2e25a5c1b220959b31b)
(k 8 12 0xd324c3938494f0926321c51b1678a13cca2c62bb89766489380524b60a9c873271746c00818ab194800d3e43f870fc9e07990e1ea924ede3e974490b87a87cee5c0924c0c1713c3a5949e300c971d7f10e1e6048ff9ccc89e1c8a9758cbca10356417ac8b25a166b32e3a09284424b801973f1591b284b21a92008244b90868b8ba2117684b92ee99642facbb4eee2049647725e9e287fe450844ede59806043139970303692188e834a1098b11))
(br 159
(br 176
(k 8 13 0x696692b2c7075a49753b991fa62482f496f01e7126725b691e6e36d9d8594905ed6cf3b1a5a6daca34d242f122b3cecd334b6b88c88907052d676598ba972d490e37229d3124bc240d1b6cc0eb697d8696d4f34cd339b69e8a81597348763383869598e8348cb3492f10746923d303a492363b68c71d00e06ce5e118d6220692d2e59b5818064903f6b71d3c84d31788bc2f1368bd24d31c63fa1d87a97883fa0f56dcf01)
(br 179
(k 6 10 0x1c40ff892e2225f95908a118b3182f3b17074b34a1c4448a921ea074bc1253e43fb0224a94b3173b1197077160f87413c081b192e92415d)
(k 8 13 0x388e35629dc44419e1a491d27c089e47f88b8cb84981048ca631252c1ff7b4b90e28096704356109c65c74490c8b22480e5c84a525d26053c09294034921c57f024acb8889885d07e103a4952e2964078bfb87c4b1fe7848ba1788921e60bc4258f149517888445ac4f0743d4b204ae8bee2f10ff81269631a43d714024fc574096387a878c083a0903c40c0f1a503c566c62a12606a545d3849b32cd7c0752b4ac98e1a4bc409634b5d7129)))
(k 8 12 0x714b92e023a18a041d01092974f0e9093834938448c170e908e613a48fc591ff8e808013f1c64621124049c5c918b9e8e6d32489e0088968562e17844415c89222023a620e83a3220908411d010c63e2a1d874a16388ba11daf09692078a5deca10ed2cac8444340d1f93c2f25c04742b0eda07403249063b0252148561c349385c348ed78492734d4a2e089a474841c0709618d440c54a4e11109c5))))
(br 204
(br 158
(br 100
(k 7 10 0x54110f8b4168a83c0c042d0b44d014221ebe3a088140c1c0ac9c2292088e402cb846c4110f0a4762d011d3101eba2e52c1f2797292d65603e3f2fb0743f1a1e1f874921f01971b1e42a028449e6707ca703153d00c9e0d9591a22ee044063a670bd4e0fb68b45404990592e471b2048e220e8840caf1f0f0d)
(k 8 11 0x819f82d178185a36920d8c4be3a0ac66de258c895e07eabec65c0a818061faafa70030f0acb83e5eee80cac1b0180137a819382bbabaf60ae4417ab40c155e96bd85a035ed3859969d8360f0e99d24089881c377a38dbe43fe4a9fd8563fa032ebee6244e61fa06c132f62035e449c503a49c515c883a6fd0741a0e9246c1d732fd975f06c2a2d003675e95b983e20d844024600c6d9d240f4b8cc03792bdc9e21691c8c47032b0d7b21))
(br 170
(k 8 12 0xa024bc0a4fdce2420b271e49e1442474141c270429e46944923a0b0e11a15b8908887115889043c53b88281d27829048d110b0d0125a678680f8ce7a247497088adb40647de414040f503d4928d0f03d51a491100449279021e7ee078811d27d78c7088798ff486365c0934c923216212a5648186411e9876344b87e846f65f4921c50939e1bf3cc737dc908cf6f078b28fee2703cbc406d6b3e341d1253ee42c34f3ee5c4cf012b1b)
(br 176
(br 159
(k 7 12 0x69243af642004b4156da10651e20c99dacb90dd3064e28b17cf1c0fd2f846f643ae1186417be7ae424022f424326980ab40e918de12258ca1b280c979e98bf4ee208d2e5fa08e5d7d8e42d225cbf592a714ed34ff002b307d3a58432ebe538bc15090245e42f6e639869c710c88e634e3d381e6787f4065c230161936b483c4470f1b404744b4fa1af)
(k 8 12 0x462d731ac8e1f0f06e80b9a18578e9d8d63e1e088fc67ae45a1f1d010b0903a290d2af21116d28442458875c0fb742446216907c7617d4745f5211120d78782ab903c03ae0882dcf0179001ddc71087a0f00d0d781f638082316884a49753d78889f72d2161a34c9c222049c0789088b683a110f03b1d0115e3a2286623981082cf49c6d01cf0beb41093948b30684f2d069e85dc836b48e4740d03c74443f248749c2f172f46d1d01af07))
(br 146
(k 7 11 0x21005b424908e2620e8271444211c40b9c9a6e242016d0710e1a31ebc2380c3485040ed78e262109423690d7868883e21d44347e18876a23a02144350e2a1e388921d21074320e909c4c41c83c4ccc7150778ee20460641471d9086803a14598e8b25686a4c74597b9174e0a4cc4271d3090763a0754403191f01050198b24848030e388a1ad248788a219010d0b)
(br 200
(k 7 11 0x58b48703948c4050a9be4694f0f03c623fe0382a021099cd2730fd3330d3030f1ccc42707fc041c09189161e0113e45f0973348dae8af67888541b05816341d0aa882a0b028c8c745ebabc1b0ab983a0d0cb4948d25f31ebc1d0561c690d1ccd2367ee4398e371a0a835443c6be9b1c1daf06c5f1d7331a7)
(br 188
(k 7 12 0x540e8289e1c1515e6905330d13caf398a804abd2484d38a0c825746c51125ac8b1d0218d1d2f28451731505e6622cccd2a2284cd243434e2974286bcd21ea5d930e6094b3d8e6d6c78d2bce692361e0bf51605e22f2fd737b0da2a146045e6d0fa10f5144160ec74144917879997404314858fae278111d87942863a0ee2d7812c510c0a11336931)
(k 6 11 0xc5089c8ba07414cc690d2120a10abc81691bc508109c5058881a40a246c54a400c157404a16997c217b01567d345b0cc700f4cccc521d700617090bf484bed201b1d21c5af0f)))))))
(br 214
(br 149
(br 64
(k 5 8 0xbf43c430799976640764c84078d64f4f1479638788af212b487a60de381e1b732b)
(br 74
(k 7 14 0x1a50d163a7103c4a78b076929e1020600a181e2998b1d0068b1b208488299078a48780180b16e20f11d01e20a928ab210e4c2780a3a8607991163a22c743c3c4cc37828054910b1dc5e403458244b4912487141b0484e08e846d24e7218027639d2c6c740ea189e008e8de38c71d732b)
(k 8 13 0x172065d00612b26a2f90d4051a83e86642f93c9a659359131cbaa71229201d174e12b2e20684fb9050bac53f11b0f10960d638d839d2c6c241b0186b1d640d86b1eb4ac2eb88699bc6cd42084b495a18a70903c5742d30bdcd323285165909d10b28b0f074128b6382bc844a4524120ad0d323ab203a865b99449123b2ba11441ba66a4c8090f00c4812078e87881d432b698f)))
(br 159
(br 176
(br 64
(k 6 11 0xe70f1e9240cce0048c7a33a605744eeafc703c45f277579085eaa703cbc6f7381e8e0f10973)
(br 108
(k 4 5 0x50a44d102402d31e05c345949af)
(br 119
(k 7 10 0x209fecae0ad08b50caf888e89355905cee4229dfec42590b4bcda42f8d0964a153c581d150488c32d31e179956892f92ace36f353b8d5a100e9da4910f15f04f59911a69c238e9b74e4fa1af)
(k 7 11 0x4705e93c6e11b49f561d808e36f1241e8217d8ed9e025084f22598073eac6dafa812768f1e22c832492f91a9a4012940e3c27b4c0cab271cd1c496980af8123f2493ebc699e85ed30909f4233e9afd7ab580fbf178762fb67808013b0d2e2ba0ed241fce8238412af3b00c0f5af3587a380f248043d40f15e5e01496b0f14b))))
(br 158
(k 6 9 0x8689a70b94b715d09255c89566f937bc529caf3f1265edcc892643ccbb421c5762c38a24fc4010781b4f162243d66078683893990ec04c087b8a180f47c495ede24cd081eab914959)
(k 7 13 0x49468920f1456282107ab7f049190f5019ab7107983d53cd30ff804bd909243c715dc8b109a4217b578816945885a610bd9fe34d3398872420a040c0f16b1c493890bae2938105c3c52c10c983c5ec210bdc5ea70fe0425fed459118db590b224df61fc08b2032f69849b62bf140c85243c3f8797526175c724388a8868a5d190e21e05fa2af0f1c51564715d4901)))
(br 169
(br 176
(k 6 8 0x583b05808ce4927cf3547a708186a0b0dad02c018f14e0253a44bc2435031a435a12d69d22beb209ed40b37a485e05808f83ae60e89dc2354fc81010d3b1b4692f91af)
(k 7 13 0x499c922076660a01a0c9879dc1984687a97ca4e043e6455877261e018908a73a2482069d87d3809026d40e9d95e82921eb21240409515d02f7264882b949e31046db99105d8e0506a4d92b501524ede5c40e9242897b8a34e1262834496d8e90828a24e0361c4e6481ea2491d017f16405c501d590571035b607d64ba02178935))
(br 129
(k 7 11 0xc5397721b68125e43c434a236c74042c730d4343b8eb15244f0a110bf9dcd3b63aa236c740414732545e41491cc108040f4c54050065e4100f180143db1d16a3516524bc4316524040082a09f80a2f23aac214108724210789a62171511a8990320942212082876e301490d0f)
(br 179
(k 7 11 0xde41691a676e235150bec92379054453b89d8282e38c65b63a160d62e3e0d45c3b35958e9043c36c7414161a8a86a058b23e921e07452b79ac7db4409d904511ff9ac7c3c1d38cde216d0a9d642cac342882d0fb4958a8d46f1bc3c4e26792624147f2242b3ff1f0563ed6410f03)
(k 7 12 0x2cc6a2a249442c490ca844928d4892512f1469c1420c7624c4905e42a419053c147107883e3f2b0b0d72624d2417358903f12179b8c2f060b20b881f490f107c0f9789d91cac3c3c8542d11c3e43e56da1083c51244a7854142b0b6f0d))))))
(br 84
(br 244
(br 176
(br 159
(k 8 12 0x17d4960d17d40d8d124d27310b58798d1458844f695f910d7289124427334b58798762397d9739e0452c1a7fe168d2214f6b2f9710ffdc6035a4491904e78736d150da3fa020be56449a134876e6d7ce39cbc694f34409c31a8de644b9d2c6d27b5f2d09a2c3034d4069ad081ad22cd2dce9c217b930be6354b0d4345f31ad08840906b4c88a14584924b30083dcc3597c83cc24e88be51636b4afcb880107925640124d085ee66a0bb5c4f5690349e490fd2197)
(br 169
(k 7 11 0x17d8d2d60045f68d1fd890ffcd6358be4bf3c6679acec10f1a34e33ff38c273f703cbe5ac7f65ce304fc63847f403e3af04b58079c09c22767fee309c239e3544f1e21484e1e6dad6e200cbc0b1d80b54109d8b52adaf8c0f00acced64e6232608822d62702c4e07b5978169e1cfc64e116d91)
(k 7 10 0x3f08858063f0891c3c6d0fc2c168a82c25bc02cdbc6cf711cc7387c085b0b2d07422da3fa1bd022a35077022f0f0b42c6babd64d2db260203c840f38884b9089a85e2d1d808e80f8109d72113510805241d8788eb924c050c2d110905a0208805b46a0f7331)))
(br 200
(br 196
(k 7 11 0xfbf0761e104b65a1602209cc7311310311db906ab21a50435b95f9e317e49e34b6c897211730637249809fc40f17c92462bf2760e2c85c82078d4e621348380f2f901ee72a2487f9f880e4935c8417695f91ac0611349762c049cc921e01a51b)
(k 7 12 0x718836008d41eac288d41d1435008a8b51a8c4741706c2f520685cbdc247e2f47e3617b80a48781e1243c6a0e078d46c0b78c2d3b0da48081a62220b9040e1881c070902c3b070d09c03f188a4ac8020e83b4bc8921043d2c733116c3b43010062d730489207b9a2cd2960eba059a40f7316a7e21feb83ad22eb98383a3f3482a11734335d5e73a5a7))
(br 196
(k 8 13 0x541e132607a2de4188064dcc0b34424c08568449d75294ae61e5f206836925a83627497345a95dc7f3b97a0308822120184524813f0f05c08ac8e8fc92020887ebd0187b9d780689c1dfc1acbe4d7930704436921e498091ae33d81bae138042292ee425c89c2203eac5f6018464c6c088081e168bc046c5c112c81d018ce013f5919dcf5cf619c5a7e0d9fc7413160e02cde113fcc881611935b35)
(k 7 12 0xd80f5610d6440904269c3c077906b4f221a96c1566f4921359101c07091f87e920c70c038e926bcfc4355b4580e1440c25a41b038170f09044369243278a2496daea50bb1ef162eb982a6b0e60ea5a7629e7945a8647f078052565163b83e945d1fc3dcf0c011243c77c5125e4843c8b8b2c52e83891595b3589))))
(br 254
(br 179
(br 200
(k 7 11 0x24ac81d248fc5eeb212432b25a7e20586c6b2f733c24ac859699e8f16d970343a3f0863ad2218adcc73a5a7086660b8e4b72e0fed0d745ce795e981ea70c4450ec362292b20783f53b435d1ff)
(k 8 12 0x125643c1ff498f3ca17894e5d0ff498ba3fe6a4999c48660fc4ccbb2603c36112f1368fe81159075e4ba3fe1e20d86d07a381e0b3b19efe2361fe29da67f6079b79ca70374e2436d08788fe873a70bcda1896d081b15d3932b087092cc9859930b06b933f10f036b2153582a0f0d818721b5d21c120f0b4d749599307276731ff22c2e699cc1e591bc221256391fd352942e07822b23a02c1e6d593f0362f736aca481e2b73af97))
(br 159
(br 200
(k 7 10 0x4352831450c46a220ff806111d1f8788a0f49590e10343e9d64a7730a48a07f8ec0f6b4713c491db3dce99588649056e6092e5253fc430ad1c1da18acd149b903d052d741883e2c112ea481f4a078b904b9089ddc20f2b97)
(k 7 10 0x899307881e2078c886f6b932b18b12911121f26125743c4078a82cde6078541696509afa607b9b595f2804a84921e2b224e28a1e706b0f107d0c981a6b0356644ac770061745849243c6b3b8736b0f2b97af0563fb7c989250964ae44590b926571203d240f8b03c5c0ec92b3660f2b9735))
(br 149
(k 7 10 0xf25c14220e65e1e2c8b23a1784926e60a6603fcac37978143b6288c980be9e28deb90b41a225722164ba2e8e82c48391fcbdbc2b074e4465cd40895e028c8e811430443c11050909cbf2ccb4444308832820a92b22e8ad2fa60440a669710d74112b7371)
(k 7 12 0xf21624ccc6a1e5e2348e1e2a2482c2a03e9c495971164d41402a48a40d4142a1e600ed493c61e02b0f332452e6a0a4543ba7859a61ee21e610c54430b0d4921fc634c3c5c07c889335970b42d2f90a6e5c44f168788886df84b9a938142a03c4cc2a3c85a56161582a1197449a86893431a69219050647e2d0b12e89050732e891535096f))))
(br 179
(k 8 12 0x12a7e21e661643c1d01e3fe6608ac8b81ff33a52d873951cc7fc0c4ec743111590e63feba861e2125642f116822189243d6417b8e8b5e4fc40f248c4f20c80a0f495902c73435d1ff1ccba79d3062d7071a419734352d3b894a388380b931fd02e3a0b19e7e52924741d170f3b014b9070171d3b0f7f9701f968fe81e3c6220ec7fee3710ec317393430443f12702d3178e9d8781a1d0b9cc1d2d0b2b)
(br 149
(k 7 13 0x2e4168788881d82b141e110f12e422564208819a12c8282212218210f910173f1050450c3c45607cb86827070890c110f03c43b97051d0872207cb8adcccc074927e2d39301fce378ee4cac0f0f14bc081108605af0146474070883c11050909c6d17b8b444111dae41525643c8283c05035b444840f0290f4c0f0450c112b7371)
(br 169
(k 7 12 0x3ba44ab044761e07414a64cfe1ad223b0f3b827217f9725d2649d7824973164484664ba4d2216563540c3b3f8e84e112d05a078440c4315deb981a2e8ad4e971d690fcb50909d2567440f0d606268e8282d492770a584ece2e4ac16b4b4de416da81e7f49591771)
(k 7 12 0x781e162343c540a8683c920a058920a124142a1e092110f10465c5124b8876561e25ccc835c845c4143cb882f2e0452c2e56161b7e0a8140a885b407899854149715858682224864142b0b096f))))))
(br 74
(br 244
(br 176
(k 7 11 0x1173902764891d043c6910a5d2208c9858696d058da4205a04152f096f1b40f03ff3fd438136b881ea1fd1ac3cdbce2050c208ee043b2f0f0bc2c590eb6c98086d811acdae233c7c0f3b0bf2e72f9e3004015589f8c7f65c39d393c5e55b6c88032f0f4440b1d80c9838110904eb2924b803ce1ac8869b92900286763a1a42f011d7331)
(br 156
(k 5 7 0x690718831594912e0b8564d64d21224cc41d0721)
(br 196
(k 7 10 0x89043c170b1dc6ade1dc2c1f0e0bc3c2051ff261f4a0ec3c166d1700ff710ee4c3c1682020020d410ec0141170f089880607a08761dbc808a5108786a02221aaac410f092b2027e3c801a087ac8b8924e0fc54b423b804991d879fe2cc73d85e2700c5bc86a31a72041171189fc49eb9243b31012e4011135591d07)
(k 8 13 0x18e03dfe84272081c24d043c914983bf849039082707c7717903fc070787a80f091ac88411d931cc0e83b4806ee80c1f1dc69c4303886071ff003410f1bd5641070821e87260790481072450e643c8586a20a48781f0e104160aa1a88640b07a4808090245c41490f11c0941074ec1d11433112a1ff044df9501fae3fe5ee002963a276fb0747eda4f8f705ea0ba885ea963a3f09c0f0086a4b788df269a7077159))))
(br 176
(br 159
(k 7 15 0x3b0ee3c42f27df87a80f47001cf6f03a028e76ab11d9f720782efc232493ce107a383c42327dcaadac3fc0f1d86b2f27df8028d358937ede05e02768e35806ae4c5583c54d601e705f68e3f11cc125ce3d3b88d62ac34166ba1025a4078f454e20bc710c89567705f6ab46b6892d635a78788d61e078d6760b97d85e26dcf0197)
(k 7 12 0x1ac47409d88153d287442221e0885c2c0b0bd8a538584b78dd5289339408e8a80d1d0b05c7e1d044d60bd4f2676e70d0440c3c1105875b404314fc79c030b80b0d110ec160326358ec1604d3b880b1f0041e772e0761e667105c88398e0909d2407f9c5bc40ffa153a44115c94822088050c1e763a044860f1d7331))
(br 196
(br 149
(k 7 10 0x2170041c07090143fe8749014378e7301b0900a1b714959508378ebf201c740d878836e29201c75a40f0486681008ed080e9d828e2378e733f1036b2c706c247f008021e111c487011b1d8b)
(k 8 10 0x288282c10a9414161782c248788df868057707c38053920417717702ee2fe3587e409ac0cbc358f8ec5c408864c24acb88887838278681221b38d13c64c527a48098d2ac65fca163884216382e03d78d1020e03044cf81a50bc598117b502c59710be4639f8c99c605243c6c0f8fc3c3a0185c0d844030f59d78d0342e6d85c75440e8282c640d8e843874ec3c6b369026d17c987681711b594901))
(br 156
(k 6 10 0x1889333075901e236318b00e310daca4817248921e2498ffa44a5a75901eb4f16120f7260e0da480e495281b937b0921)
(br 200
(k 7 11 0x7e291064623fe4f3300e3f12104e0f8ef20383c4918d4a545a87c08929e1456a03e04c4747e0043c3692de20c40e5ee0d81c43314f0c40edb22092020b81e92360898801d7078f703f5028e9880a1b00a4b788ffac80e693983143374060f8e01c31bf1d0442a1316054221273a5a7)
(br 188
(k 8 12 0x1d0421e9250d28008ed09cd0c21d0a2d8ea5c301f0e10e543fe02279428b3b414a145a18e98998053103b4206908b98e0f888c8525e41f9443c491264cbc1f10c740f0da4ca8929e03c350e04474c4811b0fe8050d4386e55bc40786c5c18804140f1b490c4490143000a18e9881b810440525bc47fc870d8c64403c5c952786c6f10f493f10441e6f1a517e1a1b1b4044f3143a159)
(k 7 10 0x126024f03d4426b05159931443d4043c014a83d52203c9bc8861883c87220750e5285c043c10cec741788e809bc2f187059333117860781de449c081543a148ac8439c8780f8708d051d31431440593073399)))))))
(k 8 12 0x62816090ccbbb9a268e3958f25d00f93d3c500b9149e980e010de395af98c745959a6f25d04755b9d260f11b2b73e50338387804010395e982b07126560f101c712e0f115808560e0a83e1dcccc7f01f26770cdfc7703ccc3c40d87880883806171b0f2f9075de5cbf41b435bd0e012441385d9c1f140da9265c1de40788d81cf277c501e020699c1dbc9dcf4e60e046cfae7703fc0f97731b2b21)))))))
(br 76
(br 98
(br 74
(k 8 11 0x5076840d1b8742419024c4049883a688d0f2881d31074064c4f0041198998ebf90e1b04b8a180dc73986edb36c320abd1fad06e1184868232ba7e81b0f02212536a09f52f5bd5900246fe623b160a87ec150506c0f0ddf87ec1b45144620e90464153c312d462e77a0f80a0f6298a0f1bb309030dc0fcd64258e1a01601a10c8d8030922c077ab23a0fce857ae60561c8b090a1dd5ea6a2cdb5ed68681a196daf46c1b031f2b)
(br 84
(k 7 11 0x2d0c8b26e56a85cc03a84b434158646206cace3ae860586534063a168dc1bdb23d46e960ce4c290d802bae27f36c6e4b2b430bdc966a9b81b0d2b1750cfcc310781e022b21862011590cffc432d0961a2f312d75aa0e9a23d52c320086296195d10c1e07c564520a0bdd6a1e831bb30309)
(br 174
(k 6 12 0x4864068c40d16eb91829078c48db61bee9c231288a4fcc314d090703e321880abd0d23ad031148046c0105037a61e4662814291b08c3c24188044f29051158a4f1b1903)
(br 44
(br 214
(k 6 9 0xf02414c44a028030f10d44be4ee0a92ce81f1b06c0a060c868050303e2c8612e209607a6018f81e0b0d848da50af412360b0d2b)
(k 7 11 0xf0ac579c43078b2561ea079e457220a4030f2f9009590f501bbb2256660799bc40d5903656118380c0d95a1c89cc7306dbb2201a2d6425c40b06c2481d53c8091b0647ce6020b4040509014643682cac357cc3547ce61e0101a6251790161a168481e0b1f2b33036064f0f846190d00a1b219fd848220f0c945cdc58c2b02c021506c2a12fea0a806730f80229091b7125))
(k 8 12 0x341e168b0c50c0d83c0f0bad0386287220c50c230a866b5160a498ac068a865cb5a8ba10cc0d010541f0f0d9581f3d0761d0c0c86d683e2f711c5de8913f999bae211a3a5d19b948dba0e09fa3a112306c2231bd6e83656188ad0cfccdd17a36466d83a154fd1f8b090310c8286219bd4102c1c288a8640c6ed08150f0646ef4ac09568091b030361109072857a0d8480cac940cc0cbdc031900ddeb741cfcc0deea680a1b0309634fb)))))
(br 90
(br 99
(k 7 11 0x1e7ba67321c6207944520e2f43cd33982ce81e1fb34d157a69828097b81a1f2784ec503c032eb207b9d786e0f46c2f7013f17d0e2706e25cc14a684a6e0dda84e0510c6cf74c44d095eb21a6a0b434b5128f825b1112973510c0aa27a14dae990e07cb802bd9d731502a6a34c7ecb14f1b0550c0fde98be4b4f0519)
(br 169
(k 7 13 0xf00b2652311ecbea2228157a1699c6fca025a81f9a2e84f67e7a6719c69bd9e968ddc70d23041773714237253b8683d3f1687a3caf9b8221a021634cb433af822719bb56367a7e014f4051785a22be6e2c816dda10d3507d4606e39cc499446adf602a857a3e60137af)
(k 7 10 0x1a669989a70e2842c344ea5dcc4e854f433a6698165a1af6014546a3b83c0f410b02c0a0f87166e107b18d8463531ad0dc362cb141e06a1f42367e06a1e008c625894e8ad086c586eb1abcbe279882b0ee21c43c0f0103e1c4f319d43)))
(br 110
(br 74
(br 176
(k 6 10 0xdc0d8c76c76846d8e8dc236d89a7a7eb20e9fa8311d0a80236320a86c35044360e230f0301e620e89c1c0116a061f0f1bbd)
(k 8 14 0x3c9a441eb5610cc4cc743100667220d87a87806eb4121e150305464188e9fa8450321811078191ee5f073f0060a0b0d81c3f0f0a8be2212b226ab41ba500e1b450a86222648376a310f03bd7101c144be4e21e86a50062a039dc3c3d40394804627f0c51a1e673a004620a188d8621a8c6f4447700cd40d818091a450d988e80301150db1d1b8fe847ea0dde84f3214377b6a43a0c82a20d988c68535030f97))
(br 66
(k 7 14 0x28c46f77a218c988b20e854661c76ac8647bbd090b4862b1461f05b3aba0e176750ca30f95bdab42da53d064044de84b20d4fc5acebd2f43f13af59dec1a8059f5c1c511464c337f4303a3735118ba32155ed683208804b57b4a0e801673f13cc026e0ecda01672d0dc43011908c8618888020f1bbd2b5f)
(br 50
(k 7 12 0x26750a0a8c81ec750c12872cdc20f033f521c06324643823150c848157b0547ec150506c220f03c8701150903db0c50e079660f2306c0a321503ad23d5aa1187ec044b8adec3f625c56028a00454011b6a84b38051d018467e134bfc2564450fe37ad1d10d74e121c46022a1b81b09012b195f)
(br 58
(k 7 12 0x8ef5ec1d11d698815ad19c8e1c529fa82b4d59296f4240a82504e504816270b4fcc8c1c0b42af646567a1594207874143de500fad6307e9ef0c0f6190bcb7a6a10ab3621ac222f0d87ed8360507de848273504eba112d47414270e8d81fa7b31a74315ac28791856650020a0f03c6d8c4a03c6c51059d1503)
(k 7 12 0x4386cac0c44401157102b0e7383fce2930118926739c5bfc6cad7c0d83a571ec6288641d312cc018a86c8c5a573a0588931819a806322e83c243d04ece1d0880d7c078dde958088022a28aeb88319100436e2008c4372656be048ba5fc330cad8c0b0c854190aaccbd2d2b9d434fb)))))
(k 7 14 0x328d6a40e3c24d2f5206f616b5206190072d3940ea4f57c0526b5206188d44a0e01c073d0daf836356312cb8077910c0a818247b52579b02c51090cbb896768447b1894086e29b3b9ee8cee3835a901352e20390c35898f128d73f2a44483ad433ae12be00c13a20181e075a864275e75641440c633adf07e373d578b))))
(br 100
(br 90
(br 151
(k 6 9 0x1540deb5543d13cc354bdb5a81e014d03d303c02078046d0e0dc0b5a03551f0164a4382c0fdd5102cad4580ca6d407d680d16aa2bb74421298cec3199c484a1b8041b0f6397350d)
(br 165
(k 6 9 0x1f8b4128041e29a1a0f0a27a8709a5aaa1b00e353d01c6a960fcf6c9a5a1a9e0046e0e1b5d0110d2503692170065ebc0f9d59)
(br 158
(k 7 10 0x1984e088724e13a7b4cc45918ccc0f790d094c6592e8dcc8630f2c80a4e4040c0eba01c02aa02b199c486208838112d0daf831111dc023b1b2503f3d168173d1f071889e2788476220f8786867770095ead0f1b6397)
(k 8 12 0x224305dc20e2e93c77491b1aa0e310fc92361e01a1b970f02e0d6d0fc1a1ef206c410f495912e369f5e0a4620a4385c3c07c1af24eac86201834a53c141f18c5e11370b841030385f0e7e4187c76dd0be1c7f410d0faf330ccdb1fb383ef20f83c5741f06c3f7a1884a0f14ea4acd78551f0b42fa6078cd248c0404e93844b524bd0d6d07a3101a483415e45e8680623490f096019e8280d4b044f43c971b4f21))))
(br 98
(br 74
(br 176
(k 7 13 0x1f15a3eae032da3ef212c323e460f8a41491e047323ce87831230a62d0c2301c8e190a82c0f019d24c471380978d81891a2c444e0d8091c1bdb6d1d074e60d8375a0086db47ef41b4f)
(k 7 12 0x2940bc080e432f05e74744352a783a4f01e0ba2c76740048d163adf603456b4074f0f55707439ce80807458e948011d0bc8b9d0353c15fc07c5c8c9e0fde8294cc093c939d1d0f3303685bb8db070d809160083988e80a0b0da78362a0023afe0bb1c6c3e0b97a376a0ea888108c0474c43e5c0e89e1f4d070961a038fd6856879b40e3e2e2d50e311d8b79))
(br 186
(k 7 11 0x2552d19d074274c4748e3c09068c43103cac031e118642b188063d8c0f08e4c09b502c64218e9880eb1c795ce80a0b062460f0a26a95555c5d0883a46089744f5691828022901a5273144020d2d2b0b05aba0b8b48c1c010632202c9bf81a16988312d010f10c47a290742ae6068022a312d2b435f)
(br 60
(k 7 13 0x87e6a500091c78ec580b0083a46199d06c2a4a8557870ac0f1158d8c51e02a3eae5d3c8e65e8fb1cae740fab92a14f4259eb6c2b09a028bce894008bc2ab9189d0568f9d236d8ec5848a5233c84d232b134088148e955d540563c47129d13c5288879ab9e4070b50c1686d0c3c574054465b4a02cb44b1b1d0b424169f99342317732b5f)
(br 214
(k 7 12 0x311b059320a9187836773f81231b10f50326745062329e1aa96bd028048c3c049543c022aae0583e15d163e0b3a01c2432fef203802250788d88612ba1888700c797c541f0488e1cc74048c3c45ce97c01069141f17c8c3c5401d7d2c5f0091f6c245f191b034150ded89c13cb57cdc16af93a2d23010b2b)
(k 7 12 0xf22a9e40dc79591ef85d3c9689a320b89a5e2e934b4242fd09e9b1e46be1544e9fc9325fef2036461fa09e36471e13425918dc7ce954af7c5db12b8fe0f2b8fef206c3c574049e82a09290121500a181a010b2d0462a0e808012d091b2b5f5f3)))))
(br 102
(br 74
(br 96
(k 6 11 0x8869b63a1bc5f10d888695862970c6746d0d958b815edb781f322307ab16db7d8259d4b87cc571a220ca28466d88846112b1b4906c0dedb788c1b11a5)
(br 176
(k 6 10 0x44da088781a06b692832031b8348d4b290343fa254eab40d6d05403114f3d02a461881c7407bd7313aad11cbd8e36918447400e74da1b7a0c40cbd114f1b)
(br 146
(k 6 10 0x3a0d99132620303837254ca48069e12a64352c9d368230507c4464e36a7445240c4c60a069e7a03c0d16411b63a0d077f)
(k 7 12 0x369fc742a294f4fe9e04a943c150894a490f278364505c3c5ec58881bad4f3fb570ee9643b98ee01078d83203edbf802150742e1b0f231cd4a2586de8191b034f53c1b1321b1d279a81b4f264363aee0d8db071d7f17ae60e83664fe11af46c3cbf43bcc86c1b4f0a836bd1e88846110f579703c45201058d4279e8a4974eb983a0d990f03a410f7f33))))
(br 66
(br 184
(k 6 10 0x10f414150b079da02b2a242b1b6b0323f606457b5bc25c663afe03bc8f2ee0deb42e494587cc8b5bd2946e1f225c582ea512d24f4441fcc62d6a4900a62158d8c94a493d23)
(k 8 12 0x62058681e7f1581f320e4c83c456360e83c1b07878836732b0921f32f602cb44f0a9e9cc870483436d62786e399e8ab7812079884e153d03e4123646148366a77104361f321b81a310f90b437160ac354a0b5e5249e7a22c60de1ada1b8044f0a8681a376f118582a24a79aa232b1b2f40d1887c81b1603493022d3693cf444941d06f7a3d070647a2e162623a4fad0f4de25c323a792ccc87a22234985))
(br 58
(k 7 11 0x7a2b2f4471603a4f5f1b51fd2fa206c1fef6c0dfc749e0d82f037f27802bf8e85c3646925fa3b8d41d069246c1eaf88fe8466d2d46c94ad7c24ce808eda4a5e15be0db0b1386d3c4460788be21b2b11495f59)
(k 8 12 0xc35f0ff6a5a88c93165f17b09d15a596401da82f03497f5fd103af64c8b932234945ef8f631a14d37bb11248b9d264fef7bf5ee5a96a4913c927bbe24a5d3a12b1822252c9580e0381bfaf89917568314f03b14fb3443fbb41b4b1d1fc9246f60058f9c8c2932c69d791a33a57be00c3a490b4248c4281a7d88172485a3d0d9588b542745fafe158d8eaf40f0d87ed3c0cb16993c110d84e1b9f749235f6f3))))
(br 110
(br 74
(br 176
(k 7 11 0x6c2a2f82c5c3c8c0d81eb41b558020f3a1c802070f8101f5add1ac8e0f5f0c4271b0e4d60fb65e03e44ad6e97c3103ed97862071b7ce0ff01396d1d037b60581c070f8102c36058fea6f11b23558360f3a007b4248ded81baf95f2f09a3a0d804fc1b176d590230f03ce8410f8106eb46e97a86207396dbd)
(br 196
(k 7 12 0x1881b3518836037a2201c1b817706cd4248d86ddb07011626a038362202623a0bc0454072080d878a4944627fa01b1723b510277070048d2423310030a6a7e200dbb7a0e4be40e3a03c4fe4ae46f6104220e2480881008e988f98df2950bc36ee1f3630f)
(k 7 10 0x132630f08807ab0880781006f42f90580412461e03c5c862a1ea2043fe1e450940f038f990e64088361e92430f1022204be41e21e873ab21a80e1e21849988e829221efe004141600524aa1e1e214816027f01fe4a83d43fe8608c0e76413f12f90f9d33)))
(br 66
(br 81
(k 6 9 0x83c4d248624926e9cfc8be4d02b9d3d0c41e2b5f17045263d40cd0c0f2b7b02534921e81ebe2f6a1386c010896866011d0041e2e153f3)
(k 7 12 0xa8f9e8ed1d0667a3f7a0564a850ae74f44315f6ac8e50a824fccb15abd8129bba074c40f1b0590e3215ad1741e1504e010b174d636560890c430f310c1e2ba06d740b110b50caf94150797407f6740125977b001939d078a18ba11078558c0d8c86e590785854af0c2ec48ba110447cc08854b437ad639709c36110bc5a02372b350141e05855bc038ea18012d11335f))
(k 7 11 0x18661b1d881e2008ccfe0f1d1028ae8230133939d0cc3c70c0da691ea460b4242ae5d113cc4611a6e195af805a1e286ba1acb81b35058641207fb867fe05854d126809680dc7b19aa195af987629f6428233d0895911ec6859735030ba06230950a1f35909b1a9)))
(br 66
(k 6 10 0xdcb40b25c226a7a06aceb55f1e8be323604a5f3510c6474c4233d83a4f0fa68461181e1f23f16aa0cac4371e9f980f2fda85a7af60f92c7a2d4d09)
(k 8 13 0x6318b9d01e3eaa0dc2d092b05a121e2698742b0979012560b42d092b078a1a7daf8be0ad7f440daf8bec66a58ad4aa0820e7e1b0a802512d3d3f32749d3d0d57c0b4257c99557901609790acd463774fb4d0ee12351de741e8587e6a168495bd836310db6f31d558bdf2746d848048d52d34058242b3a7e67bbe01d8f033506a060184b2d88624c84bd8b502cac1c36310365606eb4b5031d01cfcd40d9a85a1b3f306c5af66d80f1bb503095fa9))))))
(br 90
(br 81
(k 7 12 0x438aa0d290554d3f1683f61a0e088628c8fd81f28a3621caabf61fb270651e5f01bbe14f6aa83f63cf6ce82a493a8606c1e1a1fb154621563c3416b4050d85419868782aab8cc3c004b5240eba015240ef33a02836ba110a83e5c06d690e31014348f07ca446d240d1dc52312d07c57b18a0f3d0d4020f1b0770bc50a83c34c53117)
(br 126
(k 6 9 0x352242d3a24808c40d402925a17d24646ca30f4dc550bdcf4b41c399040e1e028087b0f028a8362f92c146417eaa8b1452535d52be129b7220949dbb32977b3503)
(br 121
(k 7 12 0x25352743c15290061e360a4226a1487c3c490b21806191bbf052163113ad84e018646d143d0bdc3d0d87d335aaa1dc2c422a8a8032f71277c658c2f70c87c17eb44bdc79df3d0652e7414270d8421a06c84589291ed1553503014031b191fb)
(k 7 13 0x25cc625078a42c870386c913da3d94148182e5b23decb57c3b07aa24b6aa2d87ea14818de3c94d41b1b84b3d81948c80e17b8081a16aa8588f38a259401c79285abe449c5beaa6a4e85262320f80e038596ab8020b53c55a3714838112d149882e010c8421f3a3e2f20519d0f030327a1a894343518a4b063d0026a1e0607aa81e4b80c3a68aa875715))))
(br 98
(br 66
(k 7 12 0x2ead2305d5a42024accc18896120c8091846118499c781187cc81b232b0c4054347c151b2b0fd650210c8df695a0295a19258b918695a0e8fd8161c0fed886ed25ee82e0bda8361131034965646133a316b456038fd80e8a068b82b2305b1424942306212010ca68078048c240107f68b8f20fad8508c0fed88c1cdb0bd432460f94d55)
(br 80
(k 6 8 0x7900d3ec844fb47b893203a25e5944f0a8091b0acc8152197006120190e29287179002e32ec585)
(k 8 11 0x671411c79589e7971046190d05246126602c862182c544b0c8d95b289a23551e40b8dc3c526600432e32e198524d19c5852153a07cc8ca9903d8c048390e743d45505e1403b19541f05c23230ae2016b409079d790460ead08c42c685c50640686e3c8c421184821ab48c3f44f0e88e011384e01258d91c7b282326c880d231fb01a1b134548c26745685fde54d23552bdf)))
(br 102
(br 66
(k 6 8 0xe7b2c45c0da48463117191dc1e068c4362e0d8ee220f4901fac69d03f4ab92561f21ec0a6287ad)
(br 84
(k 7 12 0x18069e398f6360da58e60da5a7d9da7b00c7edbcc03a58963752ce03f4be27f6c912c5ea4a1486c17c903e443917a92b799195825ebaa40c9e7687ec0880ca47c47a06ca901f5c944420c975c0d2d9c1eaf8b44ee17a9282e1ecf462290f4ac1f220b811139ebd92b7991e280fde4818069e258f59c13b7856490b8881e063e26485ba2df05c060b9ef247b256f32379)
(br 80
(k 7 9 0x33855edae07aa7d84f0a92a16241b1dd36c60a93ec156f32542cb83bb18c61ac8c282e0e85231237b256f30771b6307b0f9048d92c975f1403c8a5c896506a0604a452e7107251129703850622e05cf41d5a014f45a29036379)
(k 7 12 0x4e9187707ceeb807a75ec8dbcc3554b5ccc6705c8c3b86d9c4b3d1461f217a92cf48dec0cf680786d9decaa1f2dbd704b3d0cf6b6c0bce9546e97a8161b197b236f32b025eebd86954061ec2f517230193ba2076898508e745c4b7b6f33d7900f634eeb87b0f95693c3d955bcc8cac1e8f6de6478a08c341255148465a27884407248f68517233d79df))))
(br 110
(k 7 12 0x1badb5695c7100c325610d740db459cad3ec0781e089acb80e010d9b41e56ce04b7407804242a24804d40c0b0d81465775c09078012b150142a321582e0b80918363236c6c1e124b802562a3367575f031ae81d4809dd57b1)
(k 7 11 0x1ec0fba03e320b5a1386c2a7bbe0da5c7b048aebe60263dc58cd10f41b03a92bb2896c4148b40495812e286bfa1ede47b04bba7d8028485262248d8ceb9ba3d83612ce04852f20a8d41f9a584eb81e881b039e8fd44506cd41b2306c259c01004628e3898c1fd02ce9485e5a8b971b1091b03a9012ce0146c64092d575f)))))))))
(br 184
(br 94
(br 146
(br 163
(br 117
(k 8 12 0x384804078848065401650011709a7e80316073308d2b99a0c043fc1994a0c418c944040e962d866092916c730601e6609170cc341c07fc68d58b08db626aa1788231eab8b81fe65131928809d91a51024e40922c06665216e340689aa944678eca226648b80ced64876512f18b190189154291c87f561ba8e34aa56a8cbdc06b0ad4575523331ece107c682e07b52a848dee1114c93b714d8649e8dceeac358980cb6520f11985)
(br 109
(k 7 11 0x28b18e44d07044b6390380e8e0fc9646a33b3d0a34d5b4581c3f33790b1e41a581948178cfc483f8d28865aaa33b05b230d0cc18b351c69442daf8cb7bf8b5032bc62515a8b86f2fb51ad80d2f1145bc4b719fc8e3b710759)
(k 7 13 0x25c6ad447818c8323594d1852aa2c88d0c83e41f10311bf9927a07c88d64845688d65543403064232681a5946259b800d188c4c64232696a118cc7b240ca40ca8d847d51a687b910663c8cf74c7f04c06075912ca43b208087603d5a34723b5856a55290b30a4b7103f31caa9d80919463081847919e88f232955cb05204dbc527a1f2008a48c2903193f)))
(br 161
(k 8 13 0x332f0a9b8c93262401d097b921eb25ef74843311f24b2aa1a0448d420450a46aa1d9040191c2845c45512cc93f36e8180601a285f2c245059c03450b97b80623839aa52112333006c23740c471a11aa809f817208880683088ca9541470454899a089fa19dab240ca74c5502f0a038448e04171b9db4209aa80e172f728422afc4d548ccc2a868a22e020185c522a3e0a87f160683814a58a8183e2352e0c1fda9444b8d111709)
(br 169
(br 109
(k 4 5 0xbc26d98b85e1280868339283b2f18d2f7f)
(br 102
(k 6 10 0xca8da1229b83d17d303db24967d942ccf80c114fa588e3400b685992a0804012f9f05c4f74bd550d)
(br 88
(k 6 9 0x6b1317914dc12b58d6417f0d6417f002417f8f74515461030bc5a41677b03d61a30199c5cfc0ba583f6478b9e9aa0329d3)
(k 8 13 0x3281a3f6bd07c3b209f8b829129f87d146dac9849a6721c821ad30fad822809f8aa3f0d00c032a8682e453f1142e3e2666193ba590d02eb2013700219c8de86601a128c06008c266b22e128cd14fc0ce843400d0a8c5c7ebc0985aaa1a339c34225de8fe3fc8a7c72b62d4f546671705a3d13330cf1a6105e9caae24382e76027e1462e0d076e25a263e139da260d1467a4b17d323))))
(k 7 11 0x234aa0dc065211a8cf74c23215548a3e4f83b254a8084b0200a04bdc3dcb01a69a54b6d67685233f01f2008ce987c20809f80cd1898521308c5f4c10b78425138cc86817cb03d6f0f91904c5247233f0389e8ded20f1130b8c8fc282e1f0555b12cbe4a2a128084a421a0941e3020bb884125013f116d))))
(br 186
(br 161
(br 176
(k 7 12 0x523b48a09f882010d1c71a008ecfc5c410b8224191234821071cba762f9c8ac85e01a083f04c6889482f3b4082f91b90545e348bc68fc988208afc347171a34b21f172fc560c71a35722a720a91a1d9f8b8ce1a1d90e1a170703fc423b325bc4036fd27c765f641b31c4cec98b47)
(br 212
(br 98
(k 5 9 0x2587c342a171327fc7ed17c050be3954258b84b88230184b381f57d3)
(br 74
(k 6 10 0x106f4fc11208680d7d07fb68452888225d411748b76904fc0c9745863ad01a2fb47c1417838e263f6898e283220188b0d0a905c424370498e9a00dfc7a593f0fa713f1f17)
(k 7 13 0xfc3f7a638e212d32308c06cec903592b2089a7320b8f9421f80e3f6a553f107e2c67a5570521f070760a17c8899042e3382e46f6fba212e6408a34a48f927f0221ae10aa1a3f9fbde7826413fcc89a6018a8b242068fc8c14993f87eb22e0465d5f01d174ee2d3164414b6709d705c0307c061a3f07c5cbdcc70f8a83f590fdfc1645cff5c67572361)))
(br 230
(br 127
(k 6 11 0x772a6a9c816114d4497a3b3f106414731022d50182246e60275c11972bf1d0ab27f08c694fd1f15c7621998d006e65e807233b3f05f1a890afa6ed3f1f61)
(k 8 13 0x5f8069d9483f560a178141a8e2aca5127f23818d52901b060a0160c526acc819c8953b468e48e08de81f2908d089529006531ab95590e069d8a51cd507e14e4148d17846fc4c1f828030f82d58125e11e1c06110f8683bcfd5070073b3f0681a568769a6e030fda6f77e39a3ec9e6068fcec420a10d082157868fce77a2cc7e9a036999c2504832345f6ab47024e6e21f882061167a5))
(br 200
(k 7 13 0x26ed4597a82012bd029ce88e792dfa0826e091fd79aad27304d471ce8841592f5cebd540fc157a45af39e4808df904fc055e868222ec27ee088223987e0d7e47e2a507c3f0fca91c4c050085c01294441e63f1cf0a51d8c29399fd0647418d0c90d550342f8e104344b170900145177331)
(br 224
(k 8 12 0x99d90413208080a71899c87341013ae3e829cb7e82e0ec1c2e0ec7fc3be35ca0e785e170e6fa83121d83f0fd79cc4c2f2a208e699d301df4e4fdc1086824028045dccc4232c99c0b8f8467ea55707e118f898b27f417d3247b7d04c2ea557730fc2a08dcc3f3258f83eae2ec20b825221f8278c119f8dc2f0329025fc39990541205d9dda46e7ae2fd04170fc4fb43987c5dbdc4b9c87e73417daf8d)
(k 7 12 0x648410d1045cc413208821f170767e1f05e3e2e48a080120f18bd8d7ce344129483562bbb40ea520f197ad5392540e1d9c83fe6507fa0b7e8821d828764147083c622620b87207fa0e4839b2898e439b28e63fe82fa6a84c721720e99fb90604c82dfaca37e87981df1b283fc6ab9ca9f8872a50f58dd9))))))
(br 164
(br 101
(k 7 14 0x9daa52234ad4a22070641ad50442d0c93b544f9d8e4998d017bcf14a5ee19bd11a4e070885602410357cc0d164ff5c1394804fec2695b063061fa34440e2e355048d128893e0200f4d4a2a8a1ecbfd4a54ac97c2fb59fc0c1508a58064b411aa464b5709)
(br 126
(k 6 10 0x2ca6415df81441092f9d7024095f0125e2d37b1edf494230a804d3196117c379b5c0e9da41382296139c8186ec7164fc12821d8e53259024941c272baf)
(br 121
(k 7 11 0x65206a391a2203504239e098220b2b208224102c4d3cc1395904eefc208b432268a0f82a524c85366089044fc6139c9ff5ccb2fb45a56c2aab8aed21904e413f1bd7de9564107c97e4d07c8765f2b86918763900ca4543b04efd1a519c876835e2b8b746411905)
(br 96
(k 7 13 0x3998b243f0fd6ca3a5610343739b281b1a3982534118baf4127e56034125602546221f025be955c05ee9a228040c4d3f517731462e4528c1694173771caa1a36c9a2e05229f8965501a7e606b7a685e2029f9da84eb83f3f90229fa8bb9824b3229feb81fe0b84c7c008b9f9587ab304c7ab307c06026f0ff0fad2d780c57cd6c3fd71f57d)
(br 151
(k 7 12 0x16d2806c7169ba23550d02c2516a64525e26f090568e0494812452515e674c0b826328fd4ad2c29ad15695bdc0645c262b57d32b54a196f0aa8d17d88a4a265b7d1f044522a8ad1ade08906f415ee9551b7e004ac06410927c413b05002ca05a7d34c72f902960091c68b88d9507daa03394573)
(k 6 11 0x7e0d4de323ecb69334f8c291f53d07c1ad2398a4042564d1d3245184fc4152aa8a520f1a663427025054a4a20844170f8824a3b0fd1e7c6507983e3b930ec828e26272bbd))))))
(br 165
(k 8 12 0x1f4f08c9922477128448c9889149409a7975fc1f9e89c2442fc72626045a434250f956414f04e761da448326b25d370762e9a6464c41cf41d99585a3f06863052d871052daa88323a6a24245406a68fc3f09904b6aa034129a1baa8fcad642d90427262504e2405068b46eaa08e9b1f62f16eac5b413f4f10574a406e782f261289aa5550253fcf4995ac87e5b038253f410b4cf252b5d01)
(br 163
(br 179
(k 6 9 0x11a312a806c23ea0bb55c4992543b39554684152aaa35c42081f192f11cc19321f6a9dc98a8ca0f722c72071a56c823ea51a0c7641935d)
(k 8 12 0x1dacfdc1da397c88b1a3926443c6b781c73260341c499dcc9323945711301a9e1ea64518faac9ceac59399c9320843412455939b8988132dc6842193184cb61bcbeace2069ca79068b3196d56499caebf81a518185507d7dcfd4d506824ec44c99560c542babc7ee311db4a5b8d1f504c72072d8ab4ae22d94a031593591341ac8d34fc1a036b54a1f230abcd2062b80746329e318dfaa3458fa917261bc4ed51db1832d5392f95d29))
(k 8 12 0x204454f04b3e2fba4542520fa9221f525816b0a429af27dcc518fdc6227aad7852c2e24f8a4be6544889e615b2904722de1f956064c1a5664a1a1f8b359170445e1a56128ce5e128bc25413f0ac33e79286808e2254986bab499c440c98aad64a00daf91472464c3f6b2bbd2ace22515f232615f228e079b583f5f932b062e67112a2ac87a108aa4dafbd0841b978349b5f424987e2dd734ad8252d454f1307)))))
(br 194
(br 171
(br 165
(k 7 11 0x17370dc2ea22e8b6412bc5d66cc410b96c34509e81e2e30d0fcd366564088a3f4f2cc91690d6931fd0f161122da069547ed693122da930bc55dff44d408d6820fdad261e23fab22603eaa1f22a934b4592697eba6e3f16d421a068dc359da6849482d552288a173f05c1204aa91457d09142e093f591da415f9b89a413f114b6092d5d01)
(br 155
(k 7 14 0x79984b20fd64b334b087ee5f52f8d693a503ead6933b23710e63fbd114369e078b8566b22c8d69f963687f4b37083c64c3f0d835ac8e040d8fc8b2e38c3dc3f6389c7f4ac178b4dce7e22bdbfc417fd1fd07ed6e30f70ff83ea3528fdc47f33fe9032f26c227ca94ae7d2fca51722d7ac808550d528569e528356484371a6769a08c36344f08e04a22c9daa84f93b4515)
(br 157
(k 6 9 0x3f0859c12cf4843421b3084c45f5489040d1fad9483f13a857e560347f7a820f8347eb61cd9c7ab959a8c4f93f1701)
(k 7 13 0x1bacc09310fcc70d010fc4134cce762e856592e8feb4ca7549aa4b57670f7358481a144f5664f02204a22e2b38493358eecd0406accbc5da34b3d28aec8093ff2fa93c5f571c181a2e0727c81a068fc8d962045c04419581c257c0d1f81c7183c56601092b0045cec9707186a59e80566564255acc5984884ac3384988bee3d34acca47114906819301a51b))))
(br 176
(br 165
(k 7 12 0x4c3f123c6260feac524e7a1381916a789b48e338d7227b58fe898788120989c7eb2056e42669b1c9da6cc1f017afc70f85eab9f13e7eb6215917c552fc8a7621af4f0bf3b2d93ae9b81fe0f507ed63fa4107e3fac71bfcaf7fd0f53ff0827e0d9f0dcaf3f5d01)
(br 164
(k 6 8 0x4c832704c2f5e1e8dc0f732b48130d89ef6bc6441166b267032d37a36127393e1cc7d8b39fbd4115)
(br 159
(k 8 12 0x3f617036f5a4a9b31069e61f9d93cce418e4730fb28975e769944b7169bd19020d09ed58e452b30523941d09077a1a2a06acc1eab81b5eb257ae8d2068fc061f80ca6a59c31338635225865a417886d7de848520691a7d8e19c34e467278ce1a1e200d9ecc841ffd08248a2fa833420922c385f5090b89c727632a3ece247df198ebeb06036bc1f31c347e068fc3e337a1f87e09195dcf01)
(k 6 9 0xa8822641904fc3f270247e2e4b2c7010d0bc71b91705c4e33b9c05b41fd33c38de87e2ed61ee00dc801afe71307))))
(br 126
(k 7 11 0x24c40200a2c1f048fc3f3b39004128252362096c01a2b2841270e4823702076823612024e409412d8aec8021a49c3f015b0dc371f9482f13f01410b384e20f8ff2cbd5096c8a02004fc01370b0fc2f19107c6e009fa2d78291b0907)
(br 151
(k 7 12 0x3b1c81a07996c7c069c83f4a1c8040c6ca40343e37bf04c6f425b0dc24a42c208485cb61cf24450488a5117570b736fa0243febc7310406121c8fd386b0f87888a72c2bf26b85b9b7d0ec279902c4c28cc8ba94a50493cd682ae15cf4d2c21e60248a72228b84557a50f5d9)
(k 8 11 0x1093e022906c020e06e045709d90ce0201b1ca4af108291b09027c7b907aa5c041c57578361381d902e41371667e0b9b8081f2a53980ffc73f03c47c4c2d641fb9147632210e226018d645131b2929c1d9044c36ae20882133b0823b134581d9114130a46c1a4606d16bc50826abbd0dd155c4597210700da1228396c8220948c70f966d65248d5a5c769b8767e0f8c8fa1f2d45130b4f)))))
(br 202
(br 74
(br 126
(k 5 8 0x45c71b0028a1e0821e2d61b8a80414710701e0607a085e1b0709)
(br 196
(k 7 9 0x4711301c0fa644cfe0a9e036831d9040414540da65c4622886251710faa4c04441b03436420be52612ca0985c821d9047d4b91d86c83260204914832f920c76411f531c121f931502e1b8308932468dc280a1f8b914930941710f)
(br 216
(k 7 11 0x481e022a8aee62a01c2f560b81cfdc0752c6815a50548a2ea37ee1d95c9e0042a72aa31055460ba955cfdd7cc00d178f8380c1f0d8b8780817d91481e2aaba2c14564c08808224f0aec822f187f47ce60045c7204839d8781e01dad3ca515291f5)
(br 96
(br 266
(k 6 10 0x52905c416ac172081f13019041b1d9045c04070b904243c3f14a0a17710376a1252a8455bd048a22e02222a882120990414514191a51111715)
(br 246
(k 7 11 0xa6ac6500b32850362f062342505c44f942bd1f1301926820d9045c043c1551a510900ec88d28848043c4d50b9042152904141720b541c00aa8db8a280185e0c3c99078933260a00d4a0a01a28820309290ec0399d915)
(k 7 13 0x5580b84d4a7ee0980554a20a1aaa23ea145ff5c41c01d9451b229b50a426aa0e1091f5452aa88aa51011102e410902e420184c2f0a0987f85f282e203fc0d1f9d898760e1720808782e41004a22200d141252296f41217d9294556f10515)))
(k 6 9 0x3986c04d900dac1b08b8a78d91f0d98e018494846a501b98a8290f13f80e45712148263826171f3748206021e03dc40dc983fae202222285c1f5505cc903731561)))))
(br 90
(k 7 10 0x35854159718e2b4e0081a2ab3ae039b23225c1c1e117102e710f21022030845c3c06e482707555901d740407d140a7253b240c296cad8362e2b36192b23382e226b87d380864c905d5c17a71573)
(br 110
(k 6 7 0x3964230f05ca5231101002465929444328045c3c240148a3e2604764520f80d2801050893211d91715)
(k 8 15 0x14090f089fb80a1b8b9b20f091536411293f89e0f0a407c981a73322a1e603c840d150088a14804441e12b2be7ae0343c1b02836ce0a4a25e2d306d9c0db3964fdc44ba6985c3c24635285c17056c83f7468c57ddc651076b14a362aac83603ac8880e170f01d7404090281e0fab4158c2907c1236d9025a61f053906da61f17159b01e2366982b64d90143c43f7fcb03c8b5d2942e22022955417d31561))))
(br 98
(br 226
(br 176
(k 8 12 0x3683c5c4e2a8885a731301e29130ab4a221bea90d1fb0baf46dc41b878365096a7858059180c4c5f018d83ed908c719f258dde8c8114734d8e360b41a4603259483f227a8fe77c0ff32ab8f8e72934d8e36388dbce5b1bc16ca3f1e0898e3604684b4a1293441fb5eef8caae3e3fa2b8dabee62a0220b231703cdb0b258164b4d08c3e1125ab8a93e0312c445f0a52c0636ce0a896221bbd09)
(br 126
(k 6 7 0x1945392ca5c4508a80a1b1965a7829150c8f82d12d04b69a0a80a1b191f9097960dd3896195f0309)
(k 7 12 0xe25fe3887e8fc8fe715f2652613e3d37964cb89fc81f058243c11658230f096704c160987ec0b960d8ca0a34c8c3e26329e1481e2fecb2811179b1557114170f0881b2904c45c40d0b44c291105c3c2c13d44c8c1f209ab80cbe3228c069ea50447f2c13d43dd97b204c7c06522ac207ce2cb05c2c170d8460367090f0ce120487ce6e2220b48ca301e582603194fa7)))
(br 234
(br 126
(k 5 9 0x6c7ec0a0148c2a058cb2cbd02d7a78362d8a816323e0a80e030505ee3f34b1b09)
(br 176
(k 7 11 0x5c6ede871230a88898261703f7b5e376f4220209ef46407f56c4455b4468b82f020685c048707ce70650dc8a8835c8a8962e121e04c5a7314a9c294d150b4dd1f61044371f148b53c2c378aaa2d4e0b41a2a5293c66842331d854e11b38b98e731724b0d398a83e730112c3f2337a00c0b258a919ba032583e9c030fcb389619bd091b)
(k 7 15 0x2f4e205c0b26ca5fe3887e8fc873150259c9ebe06454a14faf071134f01411131503e9365134368d710f3f900788581c52261b0291803130d8c817710082c3c02e9ea1ee0bb8918bdc440881404a129150542396c2038522a428160f8246e6c441505bb55e17ca4d940f966127397710fa7)))
(br 176
(k 7 13 0x138c82a523282427010a429410e75ede2bb20b82e1205c7c1773010b923732e47c543c1f699cc670f8341fbf03c5cb345151144ba112ef46450868323ed311542bd73011c42cc8f6c230110629234b018a896ba36c5ee464b01b394e8bbd091b31c171f0a45a04c8dcc37098f8a86e369ac4c4e9e1692c36275d0b)
(k 7 11 0x2794a0f8b8781314a7817d907c4c522a0e64b0f170f5a70261b1965826161687c1f1b45364c708a263e0329150e23e1ec2020c980828a871134f06c93388f8e2e61f2e00ca4579c4a71c00ca4540a12c0c6c248b1f5d))))
(br 90
(k 7 10 0x2c52d929c0b595f325c4f0a80b930f13da7b2ae0889f9614b6454295a9442d6744992c85211388b22bce5f201ce21e110c82c17878a4209cb9f6455cc0a8283c21110ec0d8a9781e52720161e222e2c9740ed64576406a4ca2b25d0b5b0361e2c9544b6ed3b88b52a9f87c4f389be59660d035442c4f21079b)
(br 176
(br 161
(k 7 11 0x1f8120329054023e1b93ec70d004fc1217afc1276af4045cde8a8fef80d1f858e61f1507f404ffc150180febb42c09711b08a36bf013f006e609106e20b06c04fc4b004fcdda3e2e5c804b900cfe8b927c047f5ecbf4889869181b0d02cfc1b0917a02091f8b)
(k 7 13 0x4e1f9480411848124fd111437964349e42068a90631148487886f4f909cc8d14849e8cf0d0f93e17229f83e0327c8dcccf4184808d8260d034293f138454f05d644c3c40d284fc127a0f88a9e108173bc709dbc3eb25d3705e0959010b0543f049cd3415049e8125584e761605e4d7a2a6e5f84fce0483627bd3b01d9))
(br 126
(k 5 8 0x12912c141e1b06c0f1f8b03652c61b80b8e6c8a4027e008a4710f0941)
(br 96
(k 7 11 0x30160a260518305010154209292f41217d91508c3f5e8f9aa820047daa1b8fdaf44c830f9347e118d8b81bb3214711f9c1918187801050784c188b9041e188d82c261e21062ea5208282c17018d8521b0589b881b811da0c59a09da6fa56bd945)
(k 7 11 0xd90a69424c14065c5280ca41fd9a7154296ce38521180c05cd840f9cc5c0f978d28e61fd08cbe4118fc98361f39b8cb82373498a51f08c06e6e220c3649858ba943d69c11b981b170341f2ed55508f87e0d07c5f1c149c4027e38966230173284f6c927ea2c7c0d843c09882118980ca5b26380c3d8414d287a81b13126711f0f974f))))))))))
(br 112
(br 98
(br 190
(k 7 11 0x26d0c0b250163a0282d3c31289540b25110f3016df65852252fd1d07d3229364164a9fd6196529e673307c0a5342cda3a0f8116d05b64947e4ac04d3c5606889e83208869960b0c92c74a42a8e8347c2a8e8553689a1151a5ea27da4621112d61394119e95413be046da5a368f833053694c7822468c50c3d0f828aa728c83a4bcb6d9179)
(br 70
(br 176
(k 7 14 0x119541491c382325b6904f44292c8e3c068d89c811307c0d1b08dba4b07c9e8a82632045721a550546d1313844f42c43220d87c5a098464e7a8a1b6011d06c26010d230343a421e92c647ec3d0581a5536c6c7a2a06c960d808e802132d2304c9a33421b63e22a07c4434b10cb40b1fdb1d10a5aa58d8b405a68684d4b152309)
(k 7 11 0x620a8766d0c218ebb8121507eeb41d41042194f0a8987983a155689e1d4106462260829a2a1d3f9eb00200cda18160111595ddd60126c8a8fc9c89e8206c3e9e06a1c544c3cd5c03c2a26435fb07c153d0508c2a19a10371f92687854269c110082a1fbad038150f447ac4cd9436107c5a5502285132081c867a0900b5a08871238513084120e048c50e4411aa8467a098f79))
(br 58
(k 7 12 0x258e87c150f91349fa130263e2185c265a5ea0245c170996b985a8b934241a96460252c3e0300cf4259583a2d430989fa4b12c35da7292cf45c06474e2d4a222a842e4a2a797d02e0351188ee2fd10c1e6ae33990cc03798f0068a171b22a124b962585ee230d05ea464b3d1b21e6109590c7f4433890e0b9e99b2e3c0e8fd87d2d0ea282b427684b113d172561)
(br 214
(k 7 9 0x3c8fd8bf72c2365e888f3f925cbfc450b9b2253b8497e8fc8e6d108c5fa0497fec8033f93fd846150cbe87ed385fe0765c1a068c8d8aa51054461a05c3412323eae1e5a2e517ee5850f2958fc8e68f70362a19a112dda6e92cf40f0317a74fb)
(k 7 14 0x135142f9610a5ca12b1f909a1f94f502f362b38b2c2b338f611d62b3fd3c80e131599806e74e35cbf49e1349e64b3fa8a89e64b2113cc641727a97bb080617cb0640d1ea1c2d974e13d45fec21b794aca70bdd844f572958587f22b211f908c27a95816091097e8fc8238f0bfc9ea3e204c9409331f5706406958790d130f45c064605c8c06134e084bf47da72b8464f319c3a791fb8fcb7ff0f3)))))
(br 90
(br 146
(k 8 10 0x1e16c944d540707818193103cdbe5b5504e0a0f0381c78190440e4a1a0881c4d0ca38834fd1381ca40d2c3b8c814da8a8640c05004fcc009dc4c0eae03eeaa8f823194b6764896ccc1c032a8472648e78880155154442100839ddb40a88c34060098a19687620928760a7705b2720b683ca3138de270305290665ee1512c4e46211109425126b6a9332f705caaa309cb48cdf21073d)
(br 151
(br 194
(k 7 12 0xca5c26c9c8da26709952a860e483b21303d2970a08220b130f314506caf60882c390227ea3d41d93846e010dea40087acaa1df8291b05822264cb840287426c8e403130dc26014345004220b17)
(k 8 13 0x1d82c5e111300d11c0facbc3c6d1041a6a8840faca4eb08d229df58984f36a8aa193beb410765e990dc068a73b21481b0194b64e42f360444c0501026aa032913206614684741264e5543c3b468e48dbf0e51764cc084e482030f6c84c03398061b290881113d9bf01ed9033644d140300c7c104bf54fd6614d9e806e60a078445e543887991abe66c944be4d900b983b2b8798a2190f59b03db2016143))
(br 126
(k 7 10 0x6e1e2d8dc4e1605014c42d09c8c27028c8e4010dc492d0b01492328205ac26609c6e164ab7b25087700a4802825a03f67aed2fa48c8d8aa0027a7f421fd18166e19a440ba1094668a1ec956cb41c452d8520a3558c821e00a9ad14903f6f2cd90d814042597e84f4e258d83e4b051903)
(br 121
(br 186
(k 7 10 0x881d2c031f04a0e113d09408c7b44f40c898f8f65799d912445102261e64a13814ae0cbdccbb83e2a92443321e00d041624c764991086848a262a834113d018286e0e5c44ca3055b29)
(k 7 10 0x4e06898ee361484dc4370dc7c4131f1da6e2681a586f2c13035443d49218aa49770dc416c92226ca069043d490f304c0d2acdca56c942c0680d2c0885fa1113185ec342fd3d87c85fa067a421dd041f00d2cbc4b017367a0a366642587cedd6521482cf41f02d027aee261484c43b3364527a1ec0a7697771b19))
(k 7 12 0x923f54d2d0d05f2a808167a5a5ee168069485a6acc364265abe4b36426166c939e93ed902e16273301230360217ea45fa0364b524fb7b3d210dd6a0082cf4511fa80dcc331861a170b02fd3d9e8687a2e42c21e85a9846e849519aa9f80b1b17c967a0d908b8053daa87b213d01b49214b0d230f)))))
(br 86
(br 162
(k 8 12 0x153b4622f8d8c80b0a8685a260c9882a188c9ca684b1686817d9e45df1243ccac646ecc730364681034cc1b1567034fd41b0590e1b23a10f04c161182c1c168a817dd258c82a5091d48130d8c85aa115df2b0a35f0b42c8ca3cb113d0642d8d6e86c451faa8c4d836332523a104742c75f91a665b5208a1ff921c574452b1fddf07fb9207b8fc764453c974e3331f50cdc43fd0ffc3dc1ea50ae92ca879364448a332d01eef25d255b01)
(br 146
(k 7 12 0x1664a8940465ad9664a0fc28a4251480b683e0a0669a16809185a252ce54841c5f258a43e1e08413238532c4210a5a6faaa8c8c95211311042221e12dbb961f8b41a09e8c962e4605e54841c2305c4d07c85c8e8c14a6c3b7185008c8c99521053d)
(br 186
(k 7 11 0x2a864cb0cadc781a2912a59662d948041113026c34a96f8c0ff96e3c0764b45f03db32ae615873b20f878260f0047d5b2045341e56df23ac4c05010229a0b80ec8e69f0887c3e555c5b0281c06858e20a020687e273d0025a3d4f839581282f267a2226084cf0e0d0422e7a1e05ce63f25b383b4bd48c969a00e17099197a9e80b96cbd48c96025a04e7a46cba3d9a9)
(k 7 12 0x221e1b2329ad6078a8396c9187d3e22a84d917112e8081b65854870685a682a0d80ca82b1b00236104042c740d82ecc118686c0404e04e20b2305f2c0b0986c84f44409a28ce2e26816113da115a925))))
(br 102
(br 146
(k 7 11 0x92467bbe0184423cf9be227a2d14af82203968ce191680708ef9ea3806529ee168088f880e47be7b2208928f60221f223470d08c52aa378453e3d91af81a173281707950223e212414f647be7a3b81e054b03c9)
(k 7 12 0x1ea09cb8db1d096be3d0db39585f65948047300f243c1d338e61f526605636060d0b8198680cf406f25be2664818c8569719eba782d07e456034bdb07e4064cebda864db0ce48e86d4f856361e61142e3f32a25b249738a046d2bae0b9b53e05cac6ea59ddc15758041102617eb99398787201250ac020f3301a0d8ca781156da82eaddb0c8e93e1b677757))
(br 110
(br 76
(k 7 12 0x1680c32465fc31c65415174653ed0c1fa9585d190f317ce52f83cc0ccc15002030caf99caeb804866951501e01171f91afb381b232e836091519570fd4e50a81806461185666118410315253da9)
(k 7 13 0x1ba0c4648c33e180f679507b27de1b3975dc0043386ce17f70c8c03f0c8c07e18ec924a80b3998008fa9c654134670d3ec0f3d75d430542b05a56c6088042315002374f75d2506e248cae8198125c059ddc150559ccf0c03ae81eee0799b289f0108c3c0d8c80c8faa180ae876011595575f0a90309174562f715d5212ce2baa48c2b92856288ac3cc5d9543151f9))
(br 78
(k 7 11 0x75a6ca1339549419c6c031f054f66c09054020600c7a0918afeb2802e15b1b63d01952543014360247a554f712858492aa7ba6495251e8087a6aaa80c0d8e84c082a879cc8941b097177)
(k 7 14 0xcabecb7932ddc0f900f6c0aa184b15033d00c6e04b3808d2ed40c04a5b3948b5031dd9c6c11b3857b625a48ef6a5a055e41b773d5f1340d96a48923d2581e5d481e0532c1c089ea180a1b058be0feaab2c040927d55604092ab8bbef85a9343e43212550244d55cb0ce129dc646c03925ac079736d6a497b10c0907512d5f57)))))))
(br 88
(br 126
(br 109
(k 7 11 0x1243c0f05820e68782cfc04258782c24879f9781e078e8025a22064041601878a855771dea44aaaab92a4325494ab5e5e81f9673f07e4645f20818325781a5e68964d01b48d8620a6a6d432065e42583e524335eb237c3f395af1dd2aaeaa0183f23212464af034bcd0329a0fcd2c5b19036905)
(br 104
(k 7 12 0x291e8220b2d17a0e4117cbd41031b4f1dc7734808ee0a1ddbe4110287980577df2d85ee0b15c7e60a3e2521a4a469013b82cb44ad79020577348d8e8ab270b4441e1f4b42c034c828df7b029beae6f86f17195af1a25a0f97d1b4903c2a00c3c523602ca41e220e8074201df8328a5b0100db61db16030119051f)
(br 99
(k 7 13 0xdb0c8280a0f1289a0e40236ce0a472367a0bc043f340507b088305193f34432002362d4361003adc7bc85fb0f89bc655875f1606ecc2313f4fcc3f6960fd8cb48e825828c83c7c259f49c5e430223da09f8781925e6aa4253b8fc321c8fcd2ebc25a085e4efa36578065bd65e429af12f3414d7b45f5ac7f0c4fe0f591f4a4cc1f987e6b35e1052f34417d010549)
(k 7 13 0xfece348e85a9224822ab209564167518a9b515c237bcd1298684fc02e84fc925a7a04a29038b2198c8293a4886051484a961490c2192ab84fd03d2efc8a2181ef4951982d7c580ca1bf8a4008bc8211029f9a5b48e9883226f34ee25458fccf48b2d08c57ed0f79abece0b432ae0b1f094197715d5f1626a2da474459683f0cafb38a93d2a57c3f36d83e432bdaf59491b))))
(br 86
(br 104
(k 6 9 0xf31e3d00c6c099180cb43c9e86c2b9196a4823135e4f43c91969f96ac32d92a2534a3c6c6fb49beae5a3a03c0a1536c4e54df0fc3a1595af0b43a03691f)
(br 99
(br 190
(k 7 11 0x48895243e3f0d6f29f19a697112898381cb8949fc1f875fc3f30a4747eb2f213684324b0647c9b089fe683a1f690500a3a009f8621303f1f57f01330320f808284d141f150fc49411a4754a228607426949fccc1507c926752b224866113fcd0224fa30f8324b1d69d9)
(br 202
(k 8 11 0x20f0bdc9bb2b27f01c13116c824ac8794bb27f33a90590f028e81e6482a481e053f790bc660e808491fa581e3ab20884c15d90b28a150880d2a187e012687f2689838492f0f449a9a51b0969264844fc143f0f12c258bf5fecfc4c354d287e7673403e847c050380e360383c374259a7d56474b3418229e08cfa8c170a42601113d079f8261149ab20a258fc3c1100811a5711b49af)
(br 58
(k 8 11 0x1429078798e81e12d24008883cfe6f34079f924070a414750af2114a414a283a49790a828b215d9324b23f106521b490f8787f82a1f9252c1107d281e3a0e97e81b491f8fe078d8ea79a183f03bc8d98103a8602714507c5452abc928a148f56649bf0b8a54f808f49b420fcf4d20dd987988928520981564114c50c59bf966520a2c8c6fe1e3a03c0ab202948264a02bfa4852a10522545509460a17593f00452088980e8b0f1f33)
(k 7 10 0x292483ad2cd19e26223cb3417330fd3f45e85ccecc3c1c615cef2cd07d4bd0bb8998382629079fc078e80a713f03c0a92f212c754a1f6903c7b290f69e6c9268394a4b11cd1fc1e4d9441e22135ba62388783a18798b20f964d925af05292f206c74921f2c83e248dd2a18178d8374a191341e969268934020f1fcdc3))))
(br 89
(k 7 12 0xbd29c5c468c1b098640717518f826078b8f24e078d813d49a1b06ea56442962e37c8c57a32d11491bc860b9182f74f34fe92c440891968862fd80e45004445d668c11046f20f0a502330580447b41988833112900eb2f2df426e8361723673f)
(br 74
(k 5 9 0xa30521280a11039990d6474c45e8647c594912a00a192a4b4216a232a43591d1b)
(br 79
(k 7 11 0x2842bb5e54b6a9593f05a460890a482208a48d90593a78fe8c591fc1125a91fc4a08caab81e050884d59077914b1e02e96475223c96624d5b690b4044020e62b2409c40236863a01422521243236020f1f)
(k 7 10 0x112d234905a674606ea4f23f99836863a06c2e194906c223f998b2f20cc455c1b268fcda400bf9be07591c46d0c753cc1f03632920f924b43c9be84a901c1ef2b27e2540705d4928160082842590f3303c01077936cce4d69016fe338781f16c69142f1b01096b6df69431d87))))))
(br 102
(br 111
(k 8 13 0x31050046c4b6487f5837290782237360382c018065c6c070586222ae4a1667175948233101bf828248a4824a02167582f999d70f331b70a112a8290305c95419912c443c328979232ac878cafe0e2d42429648195415e425888334b230a21e679128cc4b11119f989611afbb45c6fccc58a917ea581b480501424aa7584b2e36460489236221032e0507848363482aacc8512a92419a5e482932c90f3ac49971b0377)
(br 121
(k 7 9 0x6c3e4768986ef405648f4363b44c0a4b8da48196a3d02cee058883d573b8da48beed01ad4d22b9e8996896114f8f222eba7883f2138713c44b113d07ec0a3b44f247aaa07c47e43f6ed649aec90547d2f2fd104c92f774b0337)
(k 7 12 0xf088fc84c590270edd79088383f267030061e110281e360583c540db39aeb2348a8170f0382e0af366120a4ae2a0ae7a220fbd0ae36ce1a7b47a0959a500c361dcfa362e098147d273b45a4b1106b2f1302818262705226056f155f44b168967a22ae01c522616888176fc88a4fe0a46f203c373200e0579170d9187a090d88ac8031b6749)))
(br 98
(br 111
(br 70
(k 6 9 0x21d44aa5282286621461c51092a94a43311ae4d092d5ae4d8706c5943316f52f106d4e26ac9e5c41481424058700b0e0284c680f875109aaeaa0d8f29659313f3)
(br 190
(k 6 9 0x6d05814389491a7698bf9989e62a99c7ec310ca68258fed08d8f3f30c7b52cbf4990140efe3691a86058f7900b1a26ad44bd7252d496a2478c8ed2f700c7e69e647b46d4964d3159)
(br 58
(k 7 10 0xd92c237f12c0959d70527f33538fe9914bcda8090b1672e36259fcb35e8cf4200a2cb839280f4596a3f30712d0c250e13f53cc9606a201422b226414372e409ac0507b28228135cd8798caf236822364a1fc3c9914829982d2587a86b1122ac9e402cc9fc6725334331)
(k 7 12 0xc3e34622e18d28798d2a866620e18c4bd7268385c1c4eec696d103528b276c782e8ba313cc1745ab8ae9b4218d294a4d1907c51e59024071ead5d77ff0f30bf41f997ed789fa311f9a94af8b5700c513ca186f1318b166974453967440f9bc68431a50cab8361f51acc325fa05ee4f311d7d97884627e8fd9f983f6ce2840a63db1effe7685fa96af18d34ed188b84b0f02819a28fa54fb65))))
(br 117
(k 6 11 0xa2130144d168574380df4644c131b4f00ca751026d4aa1e024079a024cd2ea7b505fab6df190ae2603551506f0e3d0220f510c8196a190959)
(k 7 11 0x4383e49621c0fdab22caf8b2060265a46199e41302ad8181f1870b57c875907c91ea01465e41fb5b033700622273b41fb193b4065a2600c64168d3c9716d52660a9be22ae0a806ed11004433104e5c138528a2ac8572d3380a029991a220185c5a028ca2acd1d2823152b203c235246962e8b114057906c44172086c3c0c03cd09)))
(br 90
(br 104
(br 146
(k 5 9 0x77134f2489216cfe3ca4098153c6b0280aca3def96cfc0f949c9022777b28802776d2d)
(k 8 12 0xa9e6f84ab7928f026054f254547c0da7a3c1b935a2774f2d04cee0f094547f0c278441f020153c22d60f8a83609814369e09dac44490f8781b14a787c54bf43cc1b104162217a36925102878546d80c54360d87c140588854360a82c14bf53fac4f01e7e1f1353c1c2f079dc779509a9e4a0ec9e6bd4f0f313195be254a8220f0f349571922d3f0b524089a277134f3659c13152f487991487c3e3c407092ce15d96b13c49254b61f14f9913ca44f1f0533))
(br 96
(k 8 11 0x5a170c84e1390414221f29209d241044e0b0f925a48dd79460c85b3f30fce69bf680bfb41c2609a79b813371f36c327e01514269b81fb5e898143e43d261cdb0cb4426b255e7ea02b64d95b4f3707e7664d09a7e66c93b3864fc5496c4d01376d864db0cc38f826051f983f3af0de830506c7199829f9a6a084d0f01e334d058706505791563914829981fb27987c829054d112704408a69fa992af3f34b4903)
(k 7 13 0x2d61c066e128376a7e1f0cc870db382d03007a2369e1dc6c020b21c06661e4c806fe4380d2c4380f44b5e5246713c3207a681bc967031b60a83d340c7c0d818b43266452063440cb40f500fac6d3c198187811039680e0f0281bc8d92717c5761bd8db3a48571f1381e9625af899148999cf212cbc0a0b0087c381f17904e3e2136bc052fd4b017253cc9670337cd)))
(br 122
(br 96
(br 107
(k 6 12 0x3f30fc886db04e5ea4b1103f2a92fda85ae9e2d5075f0fc44da96880bae1f98710486491aa0e1f14d8072d97a92c447e4f40141e0701d0ebe840f8d78c81107d481e111f94b03)
(k 8 13 0xaed100ebc072693cca9ed135a2065a5487e55e26836cebe0fcd5c3f3a968836ce7a0799c08ec9e81107a68fc8220f0be227a0fdb3e889e3d07b5c0f8104c1e549e88d7819f807c8225a621b4f301e961781105079f81e969a1f903cd740844fc00a6d0e8818115703ea40bd46ef4a103d15f0fcc1b08ab823089f86f446c9f8d93f258dd49e84c9f980e260de41ab0388332ca104de9b2a0a060f23305031b2014d112704ff4281a2896220f1baf49))
(br 146
(k 6 10 0x320448cb40fca5818670701f740f08abc1eade887e40cfc6e9e8113d5f07e47a5787e47c402d780a111f94b03370bfbe098460eae014f47e5540e51a962a0712c7e15088784b030509)
(br 101
(k 6 10 0x1386d7d943f87ea71b5f0f30bf56c0125a221b0a918fe1f8da5d4ebf5209c369e2430882a1102492361f24590f74270a8220051412367e46ae0fc2a7a7f0640f33f1b1f9)
(br 151
(k 6 10 0xf4d0303f2571f5504603c3538aa3d572d09607d0c831b191e8087a5201878481f25f0f47e44d0337)
(k 8 11 0x98771370c092ea77129c04188046c2409cab44ae66249542fd6181803a5010448230fac6c243715fb45581b7b9987e3f51927eaa044369206096063612461f83f225af9bd38780cc4ebc0c064bf40f970a41ed133033f0333f961b444b1f9034900c3f25707e5860cab879837d607b441957335514fbe0390c1b07ca49da26ae5a04d5c1f200a3eaa3f26492d7c25e1b44c31f903374f)))))
(k 7 11 0x11d00d24120136a5100332623a048136b03491f116a19188e89a81491f95e129612c1c3f3768280284a1ed418a18c9aece3a5780a327e0280a0981407276f33b58262708c08270702444090182b8a4ac81d3f33799c3b414747c4044ec854d3f3d55)))))))
(br 90
(br 102
(k 7 11 0x508d181683bc854dc3d168133d168a80e0f2d46c5a01ed52ef40f044b40f3940701b7d82636227ac21a00a6d0d0b9e8265a008d85fb4fe86b6c960d81836461e00c0d7f01cee5a3ba5e180aca068ee5bbef292018063606d246e83924061a052073b97eb440cdd2c1dc3696922f53096811490393207088983e4132d01cdc5fb27985fa961fb033d4f)
(br 165
(k 7 13 0x168012089aedab3f1749e6e2d3d0269e082c2493f0f0ac38132d59a1e7e0084c7c0b87a48d8098f87c81e7e07d74dc2909854015d0042513612d550529a4b0bd4b4e53d0927e2dabd3564cd2884fea683e5daad1f1eb0886b21e0ffc5bab03893be7a07cb6d64df03a588e2912c9a265a9e2181e2261298c895b29150d)
(br 151
(k 7 12 0x3c0cdc148944f351370142229554f3740f04c524487a5b740c132d43e1c1115c15547c0f964390bc18781e29b0dc5a4a510e4a2254d9783b4d0d85ac2510a23b2d2501430a20299050943b8d288960f92cec4c1306d2cbe219d808884d04d5c0509c48f80c07a6a252c031b290d)
(br 179
(k 7 12 0x13e661687c336703633491f87d844407d8654490f998783d3f21c55dd1f792e80d1f9e87c360d87ef4956f8871a4a90cfc360dd5c4e8ab21e8dc1a3f15c9603ee8fbc81a1b00c6e3f412f46eae5f06c7e96068ff743ebc2f89e8c4b6e99a615f1846d0e19aa9f82e1b0b5550e3e17a8e42d334923)
(br 186
(k 7 11 0x9c01c3c527e7685d241411092ee29872adda1e87c922e2d071243e2d551303c3ea7f3b89c0300c6e9e1f04e5259491ba3e3b83d2cb21b860e5560e05014c41284b254f0713049051044c4e0d4f771244b3f16434408685c7c3d94073ac44627f04b054f04c44a424819b6113700cfc1f258683e49170f95af)
(k 7 11 0x492e9383c2722cfc6ca4279746ddc1f039273d3f0fd741b4f0473f1b0bb543c1ce107892362b97c4eaa223c81f250fc3eca4f08e17650f071e41f9d879481043c27d79a75bc91a51078a19c24a221f89e361713c1f790d77af))))))
(br 101
(br 151
(k 7 12 0x3489444cd55011808f586a41ce730e4f4190e46579a1481e608c3fc4b522589c9fdb5e93e02ca56d236024aa617931c1d870684612d26388f343c0f94388c39078046c0b55d1e56168090e1352c241b525b690347e4728681a0f008db082fe18082401877343)
(br 109
(k 7 11 0x2307c878460f92281f2222b8be23a92b1b016afa1e88435f0777b5f1ba910c0f91b575d16401c56379a4fab98695435f0f6a7435495c8dcc570021ef21067c36ee2c83a3f4b06d749573431f90461e1b01c1d0f36c9636ca13516172305d7ea4075b69)
(br 95
(k 6 8 0xf2cd3bb6870dc8e68e398098a184515b9856016105d811f9771256a610749ebaae046028a1343cc11e18084557652bcd1b)
(k 7 11 0x7e10cac573373057735f0c4aa3f2ba09a3aa55f0ac35a49f1e4951288b69520bca878d2951b0fc1a24d8f2a3686c203b843b83a971a05ddee41d47335527e3603c1ccd3b8d99a5755110170f11139982d1f8aa3a171cd9a69116d06679348e85c3c1716874170e8c25a62874310c435d0acae0e53f2a86c2538e7341d691b0123))))
(br 189
(br 151
(k 7 10 0x37028a222f205aa20d154dc2c0f4b5446e1a4b4350c334f6ac691c8215f74f9e868d958cd1985816dd1ce1c2d4c81a1851032a888987907f8cc79025a59ab60a26a2437093345b0ff19aa85819691b29)
(br 186
(k 7 11 0x11430acab073bcf859189dcfe720f932624cbb9feac518bc0ca3371f834634a96c64a41416434ac7fab11c0d1113948583e9101dcc73127224a94b08882199124f4497f01b5e0cb492a7f611f79344a97309a323c8fe3da9236104e996f904656bc234aa35ba45215913)
(br 165
(k 6 10 0x4304e5609844871e8346e579a43590561a0af342b6906e7ee3d24bbd580aa20b734ee168dda4a53c510b63237295d)
(br 193
(k 6 8 0x8d2b0d856708a43f0689bc8381e2130342d132b430925d1b006e606bc89bb9c22910cee0b86c8c77211311)
(k 8 11 0xff2b0fc2ef227862ba2c96de4142b2789ed2148ac3fc4f951b114997907f42d3986c3ccad0c4f2e8b2f213cbc3f9e69a4ac6c5d3c826348d95a18369f279e5dd944327c7f2c9ac696505790520fc80c641436ba1204f652b1b029af4f08ca82619414369e03fc0ff6b034b24f651b2b06c4734734f81a360d844fdc1b014491b654f770920d13244527f0356414456b03706bf83807910241afe5905657921)))))
(br 79
(br 74
(br 202
(k 7 12 0xbc521179059210f3cb2822094440e29796b10c0e0d8372e02892368a3a0ec140e9489c1c191883e1d254379029130d94ea56dcf29486248d9d81393070c4c33e220b9723b4f82e36dee36ee42f3fa0f8523a0b8da2846036e898780801148e90c79071d6264f808a44403088061d0fb08060185ef4310124b98061d210f33)
(br 70
(k 5 9 0xbd0a877ac1f4795a9c232587c217f7907e6148861e011d1f0f4fe96c2159e41d4359)
(br 214
(k 7 12 0x13e430381f24808846c010140e433104627558d82ccd072b59124fe2b02c36021327f330508c6c86623a004144095a1956130b150ac920ff0c45649330e68f258eb48ae2180d6734572c8469f01999087803c8894f4071f1723b050790ccd077f10c21075979)
(k 8 12 0x1d603fdccb2567f3b90a77198fa81e01149cc150e8d886fe9fa1ac44163cc290a290586c561fe0760416ee2c9fcceac1b3f81fe33592710af2771990e6407949fc0282c8c93077302480b6888011d0704c520e8085928071d770ac09c0876250111204021e0d8364a2b9a2147cae3f87c7ff1f51f9790160f292c9fc2b0284416e627e8222b234ca183aee0786c81358880f8185014dd0f33022012345a1e68ab3788f83f327f796f9c3))))
(br 98
(k 6 10 0xa41e011d00f1d1b0755425bfa868a8e606c660fc96dbe026200595be1e3a462941a2a792e8c86e110dc221ee0583c226647917a20bab82b152e8fcb28be3c9747e56ca7df09)
(br 66
(k 8 11 0xeb99740e85a3f2ac22e83a592ee1858aa3998794732b7370c54294927a0aa6e691ea17a9370c9f03c22672ae60b50c0f0881b1d1680cab09185aacb981e15cd0dc11009eae84839de984ac058cc86e602802879a2a0290c1f1f927c3ec2f20ac6c0a0b07c010918a1ae8c84e0383ee4162f8a248a1b6b0927a19309186d7901fb6ad11d0a96acd2487cc8159e8321fad13086cf859b56881a1752924f479198940195611121)
(br 122
(k 7 11 0x3da78f0440781e2226660989c3602c206c4e113d248a7529e80ef8050db08057906d777c64053c88f5f53b7c3c246fbc9640f0b444360883c369ea16c474584840de3d7c6180a0f658fa7034062d0011b4ff2683f0c0d1eadb0811158a43ccca07d856f440d958445206cac0109888a47f44d8fdf15)
(k 8 12 0x29c15de84a2b1d2104a02072363f2320581b1f9194fb5d03e328b6fb44952f8565d002ba320b1363225158aa7db98261903c2c1337c3c540ea283a3617494feb6df1fc5d25950101b860184c020d004b4540137cac653ed850c150c82409d1026111fc119507f0ccc1d012300692028f8c887258f8520f1d1561154923f87c778119074550c8f808fe0f89fcb35ee1203c741a14814223e2a3f236db40a2c8780f8bf9beb33e03cc8b23d110d00c4611492179)))))
(br 222
(br 46
(br 122
(k 7 11 0x603402da008384224808d8af0d01ac958709de04037a0da04160d80b0888360686ebc0686d848401898142b148d8c8aa0d0b4f06416095d0031311114221b8586cac87044fd443a1918095a2580e2c03232915)
(k 7 12 0x1745aaf9cc06c849a221348a1b11010a4540d0b612516b525382a5d11ea4d232b5f7304432068580306958a80d110a82236168741da9450161430236a234a84b8b25077218e8ac22155f7300096865cc6ebe095d570be5622ac807059290c0f5771d056862a114220201a1d0d808881c1b0b250acfe0746c1d45014361af))
(br 57
(br 74
(k 6 10 0x1290dbe036060d0b80ca80d0b2192a43110fc2e8ab20342c0d814f046361884886778100702989248c1b218176c4a8db0808e8058686cac288282b66b2b7d0c04df2915)
(br 102
(k 6 9 0x2c80e0b0360206c34927a22c27700a1b4f06cac0b0d8a8a95f06d85be239a0543a46994f8ee951157)
(k 8 13 0x7270c45236110d2560da78d222262b9a4430e8be573481b0d43116104a7e1d5d19a772186cac61348887e2d07a7e36ba10d84d23a46020a41ad208f35640896835841f9e9543f1b5d0b00a3a0d8142306d7c0574240344452c232ab80758f5202c2866f8290d610263c21958a40d115f690820685844365608b0e06c08eca28616e04133b28888a20a020681ba90329cd15)))
(br 35
(br 151
(k 7 10 0x2fa9ed58040367da406c3e69c8d207cef3414050067a0f36f8d948b6159443cc4584f7cb79a0261a03a92d9288834b285b5243902511c86ef958c70e88cace60ad948b9a0243e7aba1681bbe5b610143)
(br 179
(k 7 10 0x72195e2125da4348295e0e43611d03ad2cd0739a0fb48d23a3606c1f398867ef5dc0f8759a27c341f1b0eb0efa19586912c3b5e3b86c86f4b20d9a40d908d2b64a6fa18aeaf394429f2a74fcab08883f3d2a88612035d)
(k 7 10 0x2202ae8051d015742e948df1b2b191146f8d9581bcd092364a2242d601474ba1c6563628a148a0a0da7ddc6466958144f95bb90b28ab36c286fa79746ca404b48df23cd0ad9a25af07082e10995a18ab1b3ac4c1b1d0833e1180c4cacbaee099a409b86a4b64a70a19ca03771181)))
(k 7 12 0x7c5a953977c05845d0210111058540eb94042a86c3521529e67f055358461025777f3423308e600865843dc2540584095de51ccbaca4f844855c054bf4babe0798be0789dc25955c008e83a0de50a81ab6c22d4749e15035877da4971fd84b202c944f773344b2e0390d6594eb2c81b0ff21b0ef89e110b261110195af))))
(br 211
(br 46
(br 122
(k 7 13 0x1b166e81f25abb7d53176a0355eb44f301a2ca36eefed82a09a70431987134361a0d8641b268a81b084d0345946c72580eb4006a53cc07a686d2c1899836029e37a06d676c430d82c030fddaf0115543899c213004226286138542c0a8187824de8655c098b1b23)
(br 74
(k 7 11 0x1320e9ba12967f25c7c04c7c520f96404fe666fa180e1d904011d1b03a9a164a0d8527f3307c110d0e8921d1b0195610972b918aeca0a0e8390c0ec8c92361b8583a0e4a17ef4248d8ebb80a4cc514c808286c74248088817010f9573)
(br 146
(k 6 10 0x645f0901f05190aa3e2a01fa77db0ca5832fe123f20e80a320e89a0f1f156101b322d1ac229901a7d2c9f7f21)
(k 8 14 0x2e9cc4d0163ea027f610341b858e9cc008522a360b612526cbe25d02432e6344ff6a230460a1173330ac520dc841c5f458885d4d1b8592ab85f20640c133600b846e04ab9282fb20d39c27f078ac2b038a20f15879a54025f6188041e82be1182a19198941bc98798332abeaee607401198704d150f03064c4458a80435850c0453e1b7a27c34069e2f80cae3a0863abee600825550b06c64370b437b619095d77))))
(br 24
(br 74
(k 8 14 0x79004527f331fc521b0583c3fc3c9141c0e8d85928971d3cbb80ff054965c0ff12ac8150787f816008885495842579052d2013f9dccefe4013ac1797230ee18998282c860088662363a0781e121b150260f1b18a784a0181d4b9a4359012fe590fbcb28050444cee068785277078d908b2790901a3713149fccc2514964360883f341d2cb981a1d1f83a361f8741a1ba96101953ac27a587de4b20f86cb27f61df)
(br 86
(k 7 13 0x1f549998861fe251529e616abca96c2ddf03b0e160e8025a004fc3a491b043011d002f65a621f8b421808ec3826d480819180e809883a0d1340c144f408046c870b1905b0e0f8745a1a0529a0fa9031512a362c81c16068892a36023d96d52fe0684ba9030f21)
(k 7 12 0x34a3e2c232d574e63c9dc5abb8f6f2069f093524642096732fd6512c5ab62e83a4752d2be45887190dd0d1bcf90826d43997464435a1cc5a122545a865d195f3347f6913f492b5a91cc1b39af81f0e009dc1e12ca2e80f6321b9ca91ab84bdb05a62461e4642a0a83d465eb23cd1b612ba08f34f27721df)))
(br 57
(br 151
(k 6 8 0xaf03bb70e1cc044337148f2cd0f030a205059b8480504a37532e6e9335aae06f344a438b0d)
(br 109
(k 5 8 0x57806c8c96d2623a03e415e4b5188160f9375d)
(k 8 13 0x961a55bd01475a4bd0eb99b6ba06874062d61184ba16038143fb0d4826293fca8360d03c5c3b020fc3ef20375206c20183436b20286c74041b0baf04c028e988260f1889e2919a7e1e1a474c477491b8121c0f248d8580336c927e361716893148d81474048c168761c1d3101f32c70141e7711077bd7f258aeaf599f0d27c170f1dcf20e99a64520a06264061de0402221a152c2062349022ae12a56bc03771d1b21)))
(br 151
(k 6 9 0x194ec053229050e419012882601870e45d51194040c610ec729a1a8607de40d04916079a018250c3c0bd76c320266879be0f3291b)
(br 109
(k 6 10 0x3108a18ca011b194660a212bd6418a18010d9f03afe1f2c82bc820c7e4641429008dae81e606cfc1bbe00cbc360d0bca81a1781254040d1dd9a3617650f)
(br 102
(k 6 8 0x7f0d0987908ccc750e2c86828064c93e118100868783a358040f00d7ca8ca0e809281e01888ca579a08c3c9e248e872012b771b)
(k 8 12 0xa70fcde81d693c9776c0fa79b6c5a0e9fa84f3a9036100a9f0d0863a6203c0c1a1d06c1e0186d15941ddf81006c2db00d4612c347ef47906d640d0fdd06286050d8e80d799a691255c693b90c451b06c3d9409b4b3431433bef96c130440a62663483b5e5715c1daf952bcd2cd3bef886b6024603a02622e8ee219df7e04770e4ac7f45651748a0236278f2015507c341fa8e8011d23310519)))))))
(br 57
(br 244
(br 151
(k 7 10 0x26ce72b07f8262b7918ca757f3a6f347357a18f2148ada40d9584f3431959450c3cc375781f93086825e44d44806365c98e6c0b0992e68a23726d261e03d4952602878604de41339cada431c58365613cd00df1f395803364da4d450f7c048fc81ac200944ba6143074610d04b48d16fa7fa2c0d6dcd5b)
(br 165
(k 6 9 0xe62301a1b14e685a0d694f0aeaf2521815d496cf4435f00e1b5f9ab20413d01079f82729056412d9eb6c04b409375d)
(br 179
(br 202
(k 6 10 0x14364306ce60d81486c23a14ee66695c86f4af66ac80d9ff094377a0d8b94e5ac222668132085c7d41720f5d78780d25288c4aa21035840917e6bc88212a193e46095d)
(k 7 14 0x8d5e2ebb81beb12a6f34634d87fe0f52504fade46373a4d0c2b2e8cd3cb190e6c539647197d46d8444971d1587fe3b79250868a5782e73230f10486f25d0ffa91cf9a73bc8c61fe03d4addc0ff31ae40ff499db9d0dbe4cd3c8c7363cf38632082892410f0ff00f815c8ba7f2c9d87f8e32be74301af21d2ebbef802aeb483491b68c60af209514255d435b))
(k 8 12 0x269f095041c4f972065e4703fd043c2503c579a36074af2a0de68829f79053ac1b9b07a7647790927a31098bee1b4687ca81b3d1b92888111ccaef4f2018e93ddc28cf852360a5748d28bc8284108cf862291b26c5251053f709086620f01c9c0f110441f22d0b898ee1680f343f0f8746149a91249fe77df1b0441100c22379a0981a22f20680c0f27c46561da96fbb9085d1b090fc82105e49e2087886253b888688623878e877c303fcee25a917af81))))
(br 151
(k 7 11 0xf1d2f8f41f056430f008ec38e625dcebc49878940f2a43fc4b5e03c7de416a7fa2d0d84288050c1f148283e1e008de6818f2691a443255ff052d29fab5106ca8d044169a1bcd0529112f282d1e88c68110596a68d225218db08686e51014040b2909)
(br 165
(k 6 10 0x134b4e53d0d06c56b0868780d6101ac24a570ac1fe1b83496bc864383e360dcd5921c2d551246c21e6924c21a9e1b9561596c04b42b1b5d)
(br 109
(k 5 6 0xa185e019f002ba3605c1f2f25a8e8370f95d05)
(br 102
(k 7 12 0x1a779f11c1d016d00199808e80201a38689f5900d1c5c3c234c8ec01bbdc82399839de7c4c0d035e4034f05c1ab20ef330e148ed3262458014b61031d0511a0140868da4dc69140d8100e68016d2501e5f540a0c8ebee4504e34cc408680ddc445707465992bc0c254088f58aeaf590239a27802224a4f80655840ff3b8945f701a7d9425012b1b)
(br 179
(k 7 13 0x1a2941e544349fa3f7a1895475a4088ee577a1d7336c1b3d5d00c2e08868e64b1d06c2208a196b082a86bc81b030b83584018d85c1ab20c7742f2385c0bb62a86d8476bc271340c05089f8922e9f8d8690f056d2611b028e831730c5a4030db08b8cd349846c61132d23)
(k 7 11 0x62270061e311103ad21245c311d610505ad20bb985ac2261b82924b09cc0c070141e9f03ab00a06070bc0a623a0389246ae474c45c05089a43d07b086d781e0883e45a17131a4690fc279a9fe8b03c26495703c49eb2ebb8d84e03cfc6c149dc6c74470d84434070d8221b0f17af81)))))))
(br 122
(k 7 11 0x89685a13c4c661caf05a2646aa09096230c9358452b744ca50513d7819b6126bc422480de843806f4acba24a78c84f30cb0abc12d3fd855e8b23031b01c0a0d82d3c1f01b754e61374175a4b0f0cc4b2105888682686d2c34aa09164970e0061c124603ed44d0da58360f230315)
(br 74
(k 7 14 0x744904a5812fe204321a091f0ff0a0741a5202d340207496060d0f1f11564fe664306c495f01c011b1d092360d0b25134361644c522c81a171f0f3f9984ea51fcb21b1d01956107d4050882fac0b2b03c16075f337492ae4c82e030e91a181d070585231158d9285fbd01ea3607818ebb82b8b8782a87839468298998311714e460649011d9573)
(br 146
(k 7 9 0x550dd7c06032862a050937c87018262c2d12892febe42036641d248252c0ec38341d0284bf8025a8a8da3b85c4c0115d0b361705191f1f904d1d06a5826432d03b0efe0043415871f61)
(br 162
(k 6 9 0x188e82a1b1684ed8126e0c4ae4a9b06ddc6401a1e9cae279ad54e1257f534461685a23191babafb983a0c81c191b5f05a2b0e06c3c320983c5407c6914360206078b225010d61)
(k 7 15 0xba53b985207cb2060d0f0871d00ee629030687c3cbe405cec3c311680c1a523ea39959fd840042c363a730541d0700456151b0342d84944f079740f7308c230c6b40791a7c22bee66602316624f248241a038444d1b95b980e2b5d255700d0d80c653c0d91845320d81806c5da8655c742fde80d818457c75cc05aa80c1202824061b195d77)))))))))))))))
(br 190
(br 94
(br 98
(br 156
(k 7 9 0x5415028c87a0184cb72c192a8226c8a96d28232d0d01a1609918160519056de2513d7645409c282d6111ec81f2c7c12e5a0437068580e9301f6425839599e98160a29eacbd9153841a51050144b0d0709)
(br 176
(k 7 11 0x670111824342e0fb4c0d0b47cabd32313070343e4f503e1f2699394a5a6987c5c8c556387c5407dbc4c1f5e8089c1513948cb68661384cd33300918262f19048962d0f8aade2528be121f98fa7a8aec80f8968f802111193434191385c132d044358407e65e65a3e095d065726b0889c292f4f046de378f844a4e85bca450869423e0925150b)
(br 186
(k 7 11 0xc664e2260e1c556011f14802174a40327322e93dfc140674c1a1f79144529e0353dfc2c150522bda0049346948ab78152f3672953d4168a57c310c852c25e66894a5e6aa3fe0f8541502a794acf962b4329e67d3d9)
(br 126
(k 6 7 0x10191f010505a16cb0b4241c008281204e583cc8370b0a82f391c7054153f30642ade3e0641401b79624f53f31509d9)
(k 8 13 0x1267085051903225130b4f0044a9b15005cb01464270b42f3196c8985a785a0097b8160a5c6144f5d92302d018fc283fb3962207c14cbd91561112127122482020dc320d6f064042c6302d972e288821131c6955c41c0707c1723659a60fce386f358985e62e3e32da1e8a4010041e21b93d5c4647c14064aa3e216835848d2a91e479fc8c918983e0dad0349e06918fc91a2969835342e14156582a148cb2db40d1540412cb079979)))))
(br 82
(br 158
(br 112
(k 7 10 0x44b12f25971bc05d90341ccc2f199592e2b19b3832671581f222c205c060e02c189e2222584e5e607baf958b92f08e16b9010bccbe171f80c1e5c011bc025312f221d34030cd880e113d00e2f088987a190539c5)
(br 115
(k 7 10 0x8c4e4b17c577a6483f27b5550a78a12ff13d54217bd8fa8a17d8f700e5a0042c24018b006865de4438f44f144f9782f9f374bf72ad0714b381a27aaa8222f2f4b31155838561101db0bc2f071db3e02ce1545ff578986a42f70bd3ff5e3dc028221b22a14b87e81f9cfa7f80e6d234f54d59)
(k 7 14 0x11438981411438a8be0560c16114b0540dba004220e13018834b438bdd3564004cd2c11008bccf65ea6c8a91856ac88c2c2645f5a418bcbd534030eaa324f6662b13d42f5d759210d0143da5c445417bc802565092e962211b741db3c4506962a1a122844c1a09864e401cb44c33620a825427a0965aa161087151923026f4db59011f)))
(br 164
(br 194
(k 6 9 0x2207d74561f87da68a320b7143d87d8e5aba16955642c5d0440f8a1795848588fa94b43d8fa95545d1747e29ea7b0915)
(k 7 14 0x95b143fcd30bc8a1fe6987c3109c50c4aab20a804ad7ccc769825b6196285655150aa2a028ca785215672c8c5230aa2a2a918653c1fbdb4d9cb2ff26601545c5054ac3fc0952b1cb2338ce12be054b58e09338fa8cfa667a203ef62a0685856020886402159531c4d2088e9fe5e63840e01568a4bcd923fe2a859230c9fa7a8aa17a8fc325a677b15a4619d33361))
(br 176
(k 7 11 0x919b780f76d0100f7010961a42da068254a2a4a2203415b36f2cc120aa0915b30788692806cf8bc94042c7149a44017f913cbe33e9e88913db4cbdc0d099a60246c234ecc97698081a1f834e427aa7cfcf40d1f809187e0d02366012d0b0010d9f0584bc83f3d0344896d98587a0bd99085e121fa0c3e270982f3f2ac367c3ff0b012507)
(k 7 11 0x3f63829790903d0c9f8082417bc868580850f260a0020b26ff2660b20a67a200802220c452661895404120ef20085415048b24222088ba022c908241c966409859c209024c44416a89a609310fda6211307c5))))
(br 90
(br 164
(k 8 12 0x2dec0abdb4e6c228086e161ec7c547cc2fb24642d324dc2c2a4a07f2c370b0a8ffae3247fda6cb9b037110dc5a1b8f9785a1f453507fccb6487bcdca83e208383e3f9f8166e154525c51be6a1a82c950ff8ab788371f324ff2d640a744b43e639563c0f979b7881514e4992556f11ff1a26e264529e672c9f8374f2c8fe58aa191e8aa1a0383dc993fa78ab467293f0ba1eead148547dec0dc328e0289e64529e5dd333)
(br 156
(k 8 12 0x1fc3407e1c7f0d09e8e7f31352f384a2130546a250d034c444129b86e13871e46a0f14d846fe250d0b32d2e951985e951643ed733931883e1bebbf89a3d1b88d370b0cc72461be5bc84d6d8378c473d23491ab179b83e72698bd4269b8513713911da6e173907cb27f2f951340d0b9e82e72658b21f2f32fb24dcccd4208686f1e05cdc37792881afe168be0b659b89c88359a884dc2e0d392507)
(br 186
(k 7 11 0x310c452010724c62290082801792e81a592e85bf80a02cc88d6318ca414b1906296f050529a593f97868290a964144d33964be1c1fcbc34c40fcb98d320f8aaf42f1fb39121fcbac8087a2d0f8872d1bb8af46d91cb47a23948051f51ac0a47894b9ba799c3f02c342d06c483e68934fc2f30d97590735)
(br 158
(br 96
(k 6 9 0x3b45e0e6e4482d54044dc5e09968385a15011f01c0a2f55844671e816270161d351468838224b2e7e08a240b44a65bc417bc816232244d080e05888220b25970d)
(k 7 11 0x3e7f0442a4a0de9f320b08e9e0e13cf42688c34b43e991106eb14f0fd9c0ecbd3c1c450dcbc2c4f0fd3c4bd370be1a2a224b2e08e02160fc6e7a068f86e3b5c96838b92d2f00a47070160c3f0681a9e2150960e6e22e20340216189a60253120687e521b90e7e1352d0edd0d2f9979))
(k 8 12 0x311e5c442068a80c9562482f207e2482ba022c9a6ba1289f2559971c40d7f0367c8c17168ce7e2c8fef26f96210703f8702d4d179b8384d370bcb44d1901094461fc5b1a550bc953435e415155bc0e1f954970d2515417a29280ac8558bcdc1c209b8b4322f015d0b0042a0a8846209c42da022209de4222c974409fbce58b25d11b2e0691b2de404420e07ce5c1500ac82a015d0599)))))
(br 146
(br 169
(br 109
(k 6 12 0x11bc661bb1a38bc068bc2c2f3b9b4281a170281a16068b43b0513e4763331a39aa15c423804349f1727c165e560b801dd0d990145efe0b8bc4b0dc5)
(br 88
(k 6 11 0x2d2346b4c899327f2f029b8961b8f65c3dc5d30b2660b904410b02cd84b0a0d4b65c559e8b26f8a1c4ec97411045f8a35c2bf8ce33e4902018d204024a55993f)
(br 81
(k 7 13 0x8f05c5ea676d852674d59384ce963d9c2012f51a226e19138402665a345be1fa9750972297b135529ea7a1725a269e2c8963f044bd41111c2e447b332d0f55a6e97a8010b4bc7002b22d550d0331c9f85c58c88ccb44cc72a868f81a068f81a28d3c5722e7a29d3)
(br 67
(k 7 13 0x5f686ee2259fcb26185d3d46118a5e339f90b8ff966ab0accc59359131c5e72e269bacef67e264679f592f8020612c2f1c25e383eab25f330d1da6e1229fab370b3b4994f9010dccc7c33a598edd05e8cf4521fd3)
(k 7 12 0x4fcc72a8696a7b005db425a1364caa3147e4be4a4f85f22566e2cc027e5683fba1a009da3e2fc822f251585e4f8d05e4a0ecbe35352cdc0f899621a5cd9856022f8829146a59b96e186e1b85207a6168f42d1ba58379150ac86806dd27cd6114b245422ae45c437c5593f0dc7e004dfb45889804b4db1eaf45c12cde453e330d1f35)))))
(br 163
(k 7 11 0x26cf4b21c8f837352905e7205cd94452122387c5911b7851c5316fc119eb1888b25e02d42b21f3fc186829d30a424c400ca419419447e240b20a5c417108a2f11f14c4cd83f19104fdd1a46944cdfc040d048d65c9ac3c409393d01ab276004fec399331c121e28e1f8de0389291065ee468487100b082f6a1e805548c228edc452ab008f63f0f1191f85)
(br 165
(k 7 12 0x7e7a179b82fb1497854240a4bcdc164966e5e7f0e046d61f26387c645a239bcab1f450de7e0ce99238e4e1f8dc441fe341e26e5f0a0c83e5a168bcdc9f0b423194511d0ea32f3f011bc0f12b2088d078c2a389a021111c4a03c494ac5455ac8ec370083c4940f100a388d4d7f2f0d)
(k 8 13 0x7e20c0c019f4b471acb9418196802c5122dec53f590dc011661cfc2cc386e1b979967743664c70f82e0b80918b309804ff2c46b789d721e9fd3282519bc46c74c8086b6f13ae41f21dad1c0bd1a0c883e24f1188d4123a687c8c70f100978cc2801894c83f6f4c97844b78f8a9a61f1726a8510404fdb4a499178540a84834012681b1a3f4b1381abe6a05f4c851f08d1cb8b2e1467c2809f8be2352c5435b41f8348d9609c511))))
(br 186
(br 50
(br 86
(k 7 12 0x1b201d36387b197b31e4b3f03e497a66ce3948010b0027e00f2ebe7b0d35155964f53dec96826296c80a15397082b7b1fd808f811899f834970fd3fce4d9038e49f92925c353401cd65c57660680e051489a2f7473f36dda3e02b20285a3e00b64fcd9c77f)
(br 96
(k 7 10 0x5aa7a82bc56c87f90a7f0081262016fc40103afc9acb83f8d65c9a1a00f2e6a7e5a862352cd3d534257c99389b23fe038c41f8dc1cd64724039b8243e6c8042900b6634db33802074d353fcb)
(k 8 13 0x16af868374b0067eff8a0025a9914868aa3e1547f148c5511f666de8852039a9b85a9b96158a42b6c96af89939097322d34cde529af60a4561a029883537070544dcb1346767241a978f6cb057f4f01499072d4be0a86727640b039a61ffd9014560b43e09b56dec9fdec7f5f5f35d00e0083724076e88cb40097cc80d1529350545f2582b928e13ab42b321192c275f29d967)))
(br 86
(k 7 12 0x70d6988e7e008f9a8260101a52070fda61f0135890ce1f835645f2596838052985710e52601c4c62e38a2c93d43f7b02c2b42d32b192591ff0b27e9ea16a8dec470f8a74c1f1db1ec925d183e3f59cbd9067016c9f82d0bc77f)
(br 158
(k 7 11 0x1ba781ab2672cc5406ac8fe039ba799cfec4f03e22069494a1f01150dcb2672f8d0a40f8a99c04170683c4896148047f2fa5164dd46179662f520d3e874b150901ccec5d34d012626f0b42e0e0fa24fe020facd4aa3d9451346d8f5ec07c94f13201418281ef49f03b38a101e5f44cbc9593f)
(k 7 10 0xac57103ea0afe0587f659072b00bcf8382cac3dde9640abdb2d3c0abdb2d9da7b2ff2002fe1880664140685c2313059583932c9158bfac95d278620e51c760ece3272d644cc9944992b15d91f3))))
(br 156
(k 6 9 0x1a3f1a6621351a2a1a7084888120f824576413068581a0fcf49bc6084343e339f825fc0f899a62e0d3907)
(br 176
(k 6 9 0xfdac5e0fc8c3706908267c1c12c8435a61c804fdb415d90fc0915034a10be5cfd64150788f4a169896bec9374f0b)
(br 96
(k 7 12 0x3f2644c41558263597070841bac65cd4370b2f29412373652e1a6c92e6a7f60d65d32d92c46e5e0365c1e2db1a0065d329b00b0797356c9f8124ba6db2164c81b2e6a9a2201213434be5cd4099901397b22a4c9320e06f373397cba64d409805c4179bcb83c42c1ffd945)
(k 7 10 0x55b4160bd3c2745013962a6a3688a3f3503f1b889ab380e0b03711070dd625e6a9e0f82f869a8882c565c6ce587f2f35034133f0b1c4970b4d81ee2907c1a17c1cfe5cd43505b2f64440b026e20f8167f2e6a0a50f7113505eca282dd91561)))))))))
(br 112
(br 82
(br 164
(br 86
(k 6 9 0x164ff1a4676e9a8cedd010cedd7b1799997b82223998140509a2817a8fc960e5a02460b48c2d3395475bb96014f44bed19)
(k 8 13 0x597a78ce220146405033750ece28814751435b1d1402a28e82627f82d960982c64bc0a00a6a06034bc0a33869fd60141aaa0341c4ff2082819a4051916a060381554b52a945a4323a0344e0ece660cc0c131901223030525fad217d91464740ff198124ace5603aa2412509ccc190ec9e1d3387f839351afae540965b49784a07f8cccf257b38422d609a8a286a2308c334708ced54d21905c502414828c8461904807e8c8299f5827fafbb48a3209255d))
(br 176
(k 7 11 0x70010d0b19e06ad08e1facf56b480f779349983b28da36825bc07b83fcd4c4470103dc3fa16b2823bcb29983af818a7cbcd42200858113137805b40b0e97c629197c3a213307550420e01ee91210483e28aa0e8a4eb1488908640887b80b6801552ccd201178682201090b25)
(br 156
(k 6 8 0xa20444c053555014270e20c9e8e048d444c41302439652f8a239557900cbe0e8b554d41c09a281222488e412350d24e5c8b9885c96c88067269130725)
(br 180
(k 6 9 0x8602998860299f581d43014ccd40d50cbf4ba6880b2609f58d4cdec02879bac6a028ce1d35335504b808a5b40d4b9a8e86b40898221576c6b1c879979aa780e095d25)
(k 8 11 0x174011621d208183bc85a196117400b2802c6f2025e4ba4a1fa2e8020059c1de57c15655141bd7caa52154065202f217c1d55073301c04c1ccc07658f0cc110225a0ef2be0cc83790500737a6bc80e6622aa2280f721bc9844495c400bc82201038220103bd9981dbc979ba030e83b281d9780b470103ea760ef2be034670353dbc765e358ecde0e008e49e2074c41a09eb11259735)))))
(br 98
(br 164
(k 7 11 0x2d3c148ea28ca47863bf960c4328a5fa22b38169fd604d1411010448a16190963b96c22587e49e04b3817e87b8586584ac0b4bc8a81191145e470b37c3f2120b4bc8a0f98941c1209c082617978a3393c17b8653df41907554058d075472c569484b569185e64f52f7658385a19456133)
(br 174
(k 7 11 0x462203ee2f200cb83e2d22958580b918023e0ec227ae2f2098065c004745a17230742e2d2102fbe149798c95b686614b08961183e4067a14ab47de414098f9a4c169384c225616822561325c5)
(k 7 14 0xa20081e3462979b7cf4072d1483d0595b28633301de405cb8171202901050591a0ef2c7360653c21814c47402c699cc82feb4de2816571e01c114bb6cc80685b09581307c52503e0a0981466028ecc80e0eb6802308987a2d12888595813088140e3e0482616072dc555)))
(br 90
(br 156
(k 7 12 0xc4b43e5e068352d3111156514d86a1c2c1a9b80b7917c76018dc1a1747353d1547c179a893792447cc498999d58f2a25a0e0d4dc0b190dc37070646e8a7a2681c370dc64668a5a0341c0069a6a19952f21d147f640c8982d35409b44443a28587a3702e0b9b9a8b92d1b89c88062c70cf65a12c2cdf6426818dc1a17390725)
(br 126
(k 6 9 0xb004072504a2605559908a230103e01a5978068a320f65a37250b0a42a8651d323e63df585a296133d9)
(br 146
(k 7 11 0x1698954449b2a858042d0960618563865b1e02c971e1fc63e44941b9e84f9431996af85a16cdaa8383b2d029361602c76ca1d928173d0ed725abe1d9041ec948d630d0b9b079703eaa005542c0104d0155293589)
(k 7 12 0xe5abe02cb5540957cb43ac94d434632e09e8c1e97b85f45232dd90071f044f41781a232e4a6a00b25970707c166c071281a553500a7a63320be86e201a4a6b323781ccca41b9142c1312c16cb12c64bc0a12cbd0206858961f19c3eb0d416028cb08473f068dc4e450f43e991121a19290533d94f))))
(br 102
(k 6 9 0x4c8160f444d65c1c8727ada0b2b12c0b0e41cf7140a57f4433af9a8008ad1c11295f3db08aa00b245a295fd733)
(br 86
(br 162
(k 6 8 0x220107546190519c5a0e1884405290081180444665a0ebe1984d3b4047a5a221f844021685a193d1345d9)
(br 146
(k 7 11 0x5a1a16989ec05b141d8c1716856c53105e6a5985e02161a4a168389a96888145205814341ab382f35199683af8088588cb408969885f2d07cbdc46008c868cb071c4711965b6811910b0172365d18027119053d851c2011f0d416e10da0b2b012d0b4233f3d55)
(k 7 10 0x581606889a85f3542b8816561a82f14169a845a3cbd91ec039683252be550323e709dacf43809da87452d0c61ff0647d63c053fb29d921c2b7b03402004b41d7c01158a6141385c8d963f53385ea4b51826e1452dd9a933)))
(k 6 8 0xe01d7c0700aa959b28608606d9b126f2cc501cac2b6c8f9afd48093adec09253881609d9431f9))))))
(br 100
(br 174
(br 98
(k 6 10 0x241c06bc82ded1d0260d3f314452de9e16148bd5a098a53c14005844400433323a26464340fc8c8fbc81d31098f2320b074065c07c4c2c16f28871d230102e3e1d192b6d)
(k 8 13 0xacffa24b8ac06ed8dc7ab24a25c012b6d0270e0d1e85826014b8acfe66c20282d0f8788f4fe076472c0891c0805b409c39542d1f9e83fa0f8b7b4de1a1636816368fcb8016d9902c2e36ed80d91817f1f9790569e17c57d62b20143c40fae5cc8ce04b2de65c6d2b022422308ec408a593cc9b96b352659357a25f2d3cce0c4145f01898440284dbc3d11210221a16b3a21fc1c794b8025635a040222da448021e20a05ade7a0447f4976f0d0b61cd))
(br 169
(br 176
(k 7 12 0x3f2aa308b23f2be30999be02c427a657b047beaa1b47e6673d0475221595fcd3359e19a5e81015956a3c24825e46f7699f357c5f0e82c1227f866de619b091aaa981211c78160e918257c0b0745a4609556904c21c3ad607a83dcffdb4041b97848371e9f99bc7b2fe683a4f53210dc3ff4691a5a2f010b25)
(br 180
(k 7 11 0xf2aa438e153348e928521304d74222abc8135d0941355790891c08316307e4a643be929ba1d5507ccf2cd074965ccd12954440425004ba11810aaf25d2f174b424298e93607a9284b2e9e114224ab2422a9261f50b554041f52933)
(k 8 14 0x4d937560bec2592d0d53d1404af82f2e47fe023fe20c9928920ff9841ff7d259b790be1f47c7d4ce24669e47fa3cb1812210342f010b259b0fc1a338e8841f3197c42661bc764a5f27c061f1f979165a2212fe6872651e58c1d07422cebe318358e475bddda67111d87e0d6f255301f0108b68336714de4bc0586e76f207c04cc3312889684d030fc5a7a11cf4348f374f7d3597)))
(br 162
(br 204
(k 7 11 0x2985a160e98831532e8488812522550202d84b51429984b454df204da1ecbd4b5848116be9a43f0e87c12a6f21844b2a8116ae8089e04ae81a2a0122a03ba148f2150d189d8148054c343482988e83300855f4d2054940179538799)
(k 7 12 0x58683f253092526c190597a782f32c99980118b28012c82c26311ff0bc3ff010f5254510e016100911bf188116d08ac25a0ba612d153fd015f004220b4341246824440eb683a1e8fc0808a80a85c3b0295044165a0203a02110aa99a42514943c418a34153505a8115016501a0203412a67d2f10e5e9e5d04d1417848831db750efa204bc1d01530d152599))
(br 163
(k 7 10 0x21464526debe18a555a16404625e28dbd3c7d40097893c5586804348e9897b286613d140133890cd8c188b21f6f2f0c66637e6888631f07dbc065cd4668fefa8f1f51a58c3e94aacd83100a55f44f1755734188e93cba17e97555a41f51a90e26ab12ac6520d21f52abea78ed53348e988691d013399)
(br 165
(k 7 12 0x128e978566c130a46e5e010bc69130bc0494ac5106e5a020a4b454870acbec921f8dca45d0e8097848fa1d27822022deeed13dbc3186e4a9efb2e5e6a318f2235da669a5bdc2797abe97cb92cd8eb34928041a5b4947f407a016d255317c4ad3da0a4692d5f0a6612d256f2b0d0d1cd005da1b84c5aded204c224a09845bc2d01532b55)
(br 171
(k 8 12 0x8434213104a55152b05a0219cb21d2f310841ca4cbf4769c8faa9896217d250556f00e685f55532b001188fa98d4c17c346266fa2fe681a069084f0ecbc35f40e4241a5e1d9693d4c965cd425094ac1295808532507a53252b2107d4de4c808f2c607d54cfa1347a017d03a3b4d1e8054e5c94d4074d64a2b2107404cd2485349529684d4b0d048cb92a98e9a9880e80cc85340855bc1d012b556d)
(br 158
(k 8 14 0x1d27128041d0083a1ada0ec25830d01b5a811f59a5a01a7b78a8b21fcc40fcb86b08b20365d84942acc80facc92a5964252ab0bc932152787f5f0febfa2ce01ba24bd4aface68921d0be4e17d640c26afa3c635ca0c0c4b92cc8e9881d0a81a7cc63f9284b928ec781d0a81a7d7c34418e8831d0319e7c036d8041ccc928674763150917c76008ea65554c152a8594927988f21b8772e9e008b24a198de3b2597150d7d2f)
(k 4 7 0x3f07555e4ba02150c43b252b))))))))
(br 164
(br 98
(br 156
(k 6 9 0xb40196aa8660b3705e1114454b6941782d3416a29025e062393c5a811acbc1c740193d020196a286e55019782637071f00e5a2f09)
(br 86
(k 5 9 0x5b469e0449c2f4a2a8f8152d2784d872a89e6065e23840caa313f3339464bed1d)
(k 8 12 0x11e3ea5153385a12cbe3c3f3df1d03e2a2a8dc55154f09a5e20a9f985eece29a3c97da3a3b4191897863023a0a8153facbf42d0aa3e09152959c2a8c4a25e21482b33022d1d1fcde3ff686e2d0cf03768fa8063d769f897985b520b53cdda1fb8f3f94f330a22a2580dda22228329f461f3b41127af81fb4f033705a22150909e8703da85e23f333a885e2322281433358888a112f311d59)))
(br 122
(k 8 14 0x1b80a37ab00c6e674500cce37110521f550483e4b37150bc05ab05e1900c2fded7d3727c8209f697ca93d3f450ce168962f494d1b818a9375f0b44fb5804dfb43f0fcb44f44401bb4b4890c92ca90fc92fb41f93d07e57cdc55641102f0311493388a1e88854b58455168dc208b49d9c17ddab2268a38c8e2d0f70b4fc4278b78d323ea222c89255344dd3c14090f451012d03e5516453da5f7d371533)
(br 90
(k 7 10 0x13c370f8a82a0a85fa0a9fd60442a2f904153ccc2f0393c23a7a980e044bdc51471ba78222f492d08c11038bd347f14490327e01515261c1f1f85e0bf52d3cdc046549e0a6b88a119b0229a5fa5e92061f86a5acd832252fd37ed59)
(br 82
(br 96
(k 7 11 0x1695208b14bd344d13c5a9fe3259935be490484e1147b7cb6d4095a80a02af9a486dca9fd81933bb5ffc7d4d4950ff8a21ee04bf9297e87e59864cedb268e80a259357c2f712a2f054d034913415028c99c05b509d705a09b533e883a4f310c1f0399952d727a87f8bf40c1ded61)
(k 7 12 0x2a0557c5a26612b47140440d24128a40dda3ac20540b2a0fc97c1d2782bd64a5fa354ec6f31f1780a0bcef5c0aa287e2222f3575ca8225125c503e1d6fb074d15f19e3cbdc8f2f96822150fc3241054f3307e061f8f87edf1d6155))
(k 6 12 0x1347c5a148b63c2f7259342f7259340c1f0ef6ac946148940c1f9e83c4fe5287c2d0ba481fe1340c7a8d0f70ff80a3ea7e66b3520e854088bc2a3ea0f111422151ff5943)))))
(br 174
(br 98
(k 7 12 0x13c38a7809ac8269e8aab3cbf83826113c84e134f05c461f0a444742c07412b21f2f11321ca0c3c564bc0f898b262294f050aa711c564441d9709a3af2da0440a0889a78fe08a685a7f031d528168188f7155131fc5)
(k 8 11 0x1b45e9208a6474d73f0da7a995523cc53f81bb409cbb143f8fa80ae267521e85e061b4f40702819f82202818ebc8074a07c5ae2c506d3d16c485ae2f2aac22656413971254a09c51127f1f31c4fec20056427b8949ff5ccc84178299c0b1321cb8aca5c66261882a785a1b825fc2d178585a3f6d052060af2184b21e20b5e4c2018b46e1e9facb88720102c3c42d71072266d259711cd))
(br 104
(br 180
(k 7 13 0x531ba7853876ebc8741504c7eda520846d1d310421d6d01111143487a8897466519040109c386fba348ebc8382107cc1e29b26c3cc31eb7d052352fd53032152fd694f0ed2fd691d0ab8710a78d23a66003921f7d07dca8f695d05)
(k 8 12 0x20a074cc1c153e82b9a0e854cc6f07405e4a4199e4790507019054f0e854a4330cdf41d074cc210eb0a98370b0ebc88b880e3097423805c5e42c470f85d7d348def2520b3611c9b6f04c942c2d06e5a1f3c87175ca9e54c1f696f03efa59b8472a66904928880ea9a3818f583c54c28a7925f4d25a099bc7cbc04c6e5a05e9a263efa1ebc8260e45f2a17999a87af2a609b4869132507c5))
(br 169
(br 84
(k 6 8 0x66ce1d3c837cd19c0896a4a9ac9a8008899a6979334d26634aeb8a181a895254c1f31a81d390492908121d69c5)
(br 194
(k 7 11 0xf221ae8f3222eb18ab13d144311612ac13cda286a9b11591367e1d04b35e4690450d75c4058447f1411ff02d3c0b0de7cbc43be94c4f0e909acb84f450883a4f97025e40061df47f044054c42278fe3ad2299a425640e9c8410e819783ad2095d991643f1b97aa441f1b8223a720b54e941209e4e358d6223a621369c5)
(k 7 11 0x299a99908211ba783fe48182574271bb3e688d9901d5106e1d513fd7fc50ba7fb36d26b97471319750c2e87e1d6132acbc94a3087f1f5791663a653559530fc03493b4ddf4ed16a946e288f8c521a891a51870fccce21896ffdac5311d0a23a05b14b41d2f09698f2944c99908044b4d42d9b97cd7b)))
(br 109
(k 7 12 0xa24a932632896808a80b5bc54d4a412b898c12a54252d15350d24b8a22088372d010a858d2096a2b518b4c799a537b002fe295f0f2cd336a57e541409fe7f1959532e88621b2b4843671a474bac60d41e27fcd7b02c863c9a7144ba98859a6abe2ea6421350dee02290b252f)
(br 149
(k 7 12 0x591a7144434888320a00a062d692f0220569a5a30a46d13476a5a984a430984b8a8a5a2204ece4f628a6252fac9a833934c3d6592d0d49444bc17b93c792f03108867d09d0e41330bd945305efe66435f59054908412aca9802299a9484a299a82c92a984a99696d110045338888165a43c405150c26484cc59430597f331650d32a62652c199f9947db1e5f69051d)
(k 7 12 0x18c540ecc867cd2ccb978668965cd4442e98d325e1687c1f52974945297495c4c6991543124520fcfa0c1f1ba8c33490dc3e20ccd24bdcbc4318f25d7f5f95164ba288e978280e8a8080b73466af8de4ab32e1284aa6cd10cc9a9783f450987e4f0eb69482c979b8791997c2f25593f0022912978e8542c3f165242fa79b851691d0587))))))))))
(br 112
(br 196
(br 174
(br 98
(k 7 11 0x671e015e4260fc8bcd4e572299025135f9264ee1f504c958c3f20d9b4ac3cc1d1b8160ffc8c6cac4b208ad34211189896014264618e5d881d480249ad43cb50c89836620d83613073695b280b02c1cda1a0486445031b08c3211d086e030ca2898008db39e427aab48c3c5c710cd7e47926c0266c61f90575)
(br 146
(k 7 12 0x8d8e0300cb46380d3ecca7a01c8e1a1c44c06838fa87b07b3009680e051f00a3d89c884e22899220a1e601c9c265182d49eb08016d09c26019b8383700b5b1c1b8381a38129383c5c159c6444a2611c02563788c4c82118bb68a3172084a4e0e01c724611a38ec14f4010041707065144cab0246a1e1a9c8040119051f75)
(k 7 11 0x27934ce8e6a2100a133b04d1d84e60fc8721c9584c0242269421ba2a78da008db3ba86a01098212b0983a02da0d427420e044742b272ccfc021c89a2b09280207b9a4c0feb03c40878e402364c82cd80be5d5cc3ccc0ea3272b36d06cc421628197510a7898da024aae006114f71b0329ee8e07987e32a57074cf524a5495e640306c2e4605c068a0f36832091b677377)))
(br 170
(br 194
(k 7 12 0x11a13eb50f023602e161287450e47132806350203a7fe32712342c0281074d43409a78761db433254cade17804ec4705cbef060dcc816c63fb8ca720b86c3b9e771a0991c0b11cd69c0d0e8d4e40b690737e473306c6747093ff01da1ad03b4209878107)
(br 84
(k 7 11 0x3f27d0ae0e213e9680e03be8843f210958030390a7ba390647008029ee19cbc0a2fea7b90942fa3621d14da0e99c1c0e99c9fb9076b41c2702804270e7601c567a15972871683b3802328e19cd56a418052417a78c81e67f9319ce63652b1b53036462541c00818646d746d0bc1c090a66a192f1b6773)
(br 64
(k 7 12 0x7647004361f906c8e429ee0ae1e6a9329090e108d4329e0daebecc81b04ae80e1b67730289241d0e665ee1148e016500e054933230e666418e42b4765090b462a3818020711c6d9cd40ec3ada0e828689e1d1b1938c05039b4078301ce6640906a1cec1798cb50c9fe832ca5fac5194ac6c07468ac11868c817510367a561965472153)
(k 7 11 0x4b9568386da4238686a0e1b7d03dcc146e41c360ed7e41fe06f3f9cad4c32b48c31b06d5c841921cec5a1b7d036ba0f7301cda0c833863e73005ad0bc03721a01ee40a1209c266601873b0ac0236a602853cb02d967a0e0580a32368707e4e6088bc192481c6c1d0553094fb63))))
(br 176
(br 194
(k 8 13 0x530d2103455b4011944f156a990842260e2cda469096daa63203e6cdc20bf54da403b389e2ad43874fdcca724225acc47450e4bc24cf17914048355957c61579e229bcbec8c37a9a7d985f617d97dcf44b87419c8533d43a0c04546c1324875110d037ac1f89c22a67a0a822088a868ea0e0884d980a86c682a263ac1fde30d116907e4d23cba9b83f1e31acfdd9e651147f4ab41010b)
(br 98
(k 7 11 0x6d0105816210f3086a40581c361ee2153022038986c8c1b090c8360ff0b0177e6f008091f337416873fd1b157511c620ac383e3b4c8d63b3fd01064ad43978021967a1d14e30b8bcc1927d069629d687e819090b89601a175151b0261a872346c1d010b02e1b672780fd531d084123e605b3c6ead790765)
(k 7 14 0x1a010b0092d5f0c32d5f611086e05cec1610939e87a011f7507194010b03b4187b8262f5598ff3d5aca1af3838020ec059417868042c07fe2a7207b8087e88a4fa3845031f91ce5c21a85e394f87b80af8153900839558043dc42f67fa1c8045e398039e8a2af8c230bc67d06724f808ab285f6229fb82bc61093e2a7201631b0ff53)))
(br 180
(br 194
(k 6 11 0x7302020370f50faed85d130f36b0ee6c4f0e9f415278750ea6726a0ec09393506d1428818e41d868986c543102aea02da220ec214f1307)
(k 7 12 0x4487188782a1882a022209eea6a3ab882a5d01050340690a79741c7cdf40f30140e711f304f0e8f983b28a6651947cc050f3630444d9fc9fe89e13414544f014557f465008555c7cdd5a4038ba0b3617c8020a8795c7cc0713cba0a579b7595002ea11046b197c38043c13145bc33cba1d2f11f50465d751f30126c5d0e80b18282f35ae43c43899fb8210f4919c691d510733))
(br 182
(br 194
(k 6 10 0xe4249d808d8124721ee01451b0726a1c8d8a8889217208042c068fc6e23904221700a7b8ba11004fc4b0093c221a17750b074fae11b07)
(br 94
(k 6 8 0xbc0b6302c0b0e3102c31a3828082e6302a1e1a864e402fa00c61173fd691b06a9e5d09e7fad22e95e54350342e7a0b8347c08b0806cee6660dc2cc61d8470d0b209e81a171f7907)
(k 7 10 0x10e02988661f30107cc1f37d1b09ee6679070440105038421e60d8040e7fa008c27d1083bc80a8701402a7b8fa80873611840f7d4f70842d7d399fe8399bd82086c140e02008ff5a4058841de4730888e730508e1a870b09261b0a7b892df20e66028214f7070044206405f46c07042574fb05739563)))
(br 186
(br 158
(k 8 12 0x6e0f2f0881f3a904c72a60203cbc220f91c2f088222a2608dcc3e2e021b984ce3da6876a93d0f4c23e730f67e084168e07804ec346717530775013872f144724505c265e21c3a3e1d47cec14040b9d80d7d0bc1aea3e35d1e7b7d309685d7d54b984d48818b42ff179ba83a1119f5d7c00c98221f8b4073c17397b53071f505c1445c0103151112449098fa8ea6e144768713012f05e0d0b80422fa0b46efa7310d481a373147b93137511c0213530725)
(k 6 10 0x584997c387894185d47a1f0742ea726099c82f1f5107a372708bc6238bafc916b132507))
(k 5 8 0x3a87f84a87cd7c1f37505011d40da2805941440200eba9af80153759507)))))))
(br 202
(br 164
(br 86
(br 186
(k 6 10 0x3213148454c73088b80f1e9481aed1e9c80f01130647a2e004ec192949050322a238b81f016a82aeb3b1304d25140d6a84ed55301e76e323df8eaa305075aa8a07b9c79e431707)
(k 7 12 0x418bf14434501e5e0883c1c5321a2e5853eb14c2e13b10a7620fcb05c1c079f844268b0262bac1d62892ed5188a69221729d881429e28441c4313cc0508d88b80a9221513623b13453514c1e1122514045714eb4451140312263b54c5111008768a861459c6a8ca28236708c65ba3d011715))
(br 82
(br 186
(k 7 10 0x52051251487d61482e020182826494513cce1d070022a866a6583a12350329e1d0512432029aa28521da65549914c988a2907c04d493288a4be4575c510b524828185c8c270b9159c1440cbc428819c84c17228a4fc410e060b2601a8b180251431573)
(k 8 13 0x18e8ce1d2f374511d452645f2351c2b1030f47e494540883c2402a28c8092f014d68a02226170ffa72c6648bf47e494543cd5c4f00503090f08803091a8a20519450a206391484402004d6244508928a8089a97812191aa2879d38090f1961e3a0ca78140bc4b1c1d05450de3b2f14914170047e624131c81ce1c8a1cc8af58338651d2c00d14e30ec93d65f12256b045195f31c68a6a0a03827127704c1f9152551c5))
(br 90
(k 7 11 0x1cccc37cb0aa7e0d2306c8a117acd475df9160405334f0321c9ac886a19bf07c5a198fd838293506e6c0c806194b1e9499828138100c132d1b9a87a2d330dc06491945c526c6f1ccc8538a00dda5e294dd3832ae04c725199148042240ca4039903e66eb01c3bf0556a8199844330103607361340e64144307c7a261ea1c255a8643d51a7034515)
(k 7 9 0x198ae33450548184d395257230f29c6baf85fd754d3998515f17c6451dd5715114451526c6a11b98228ae484d29055cd7f5ccc05c1c1745670cd3c9b12e284aad1144c7314444029917155775))))
(br 180
(br 94
(k 6 8 0xacd82a4a08867210342e461e078512f94d828aab807004147ccb15480a0483abcd8451b0392ae81507b9802ec61eae0f361349e0a0700467070fd733)
(k 7 11 0x142a0ab9801571f31f409055f5740abe884ce6c0104805095d77012ba08802095d2f00626109746d140720652361f4091ca980a18a928a6330017d073bae85412a28022a03e55c017d5d1b1ba0f9571142afa199145e31804554c3c5d198320f957002ba0980455f438a78e2011d104016315002c666a60aaa00a17878450feb215785))
(br 192
(k 8 14 0x63291845f20e199740919aa866ea05c541b03692aa75058309eaa0da28553b2fc368a03e406de2a265203a8ac21443f2a6028361efa1ea0a25f21697a84b220dc2e4b4efa55ae5062a9d4a4a2a78a0dc5afa531f41d530102ae8aa1f88cfaeea660e6a03c24628d83613551447eec7022e8087971174045d388ba02aa0ed758c1405108429e07a8782e53108241781c52840a0284ae83bb821770269e0f5703ec2733385)
(br 200
(k 7 13 0x120883009054cc2f22f874822202544e183087a75320d0f7e29d4cba12022a085e4094500e8fb00d39e4228241d757c1308a095d07083d679055508aba4aee0820a2383bc8f20381441157d5506c0e4b36046fc2921b787302a1808e6610170f00b9a1861d70144d131347e21a338b9aba805d729aa83998733385)
(br 186
(k 7 11 0x3a8f94c4e1c7589b78308f87b19782614d542989bab785505228059b7d1090ec2536329122c30a1a81e2a949443f16b9aba87a4224944aa0069255288fa80a1393d70fc4d54c14a6acca31449c1f51899e83a1f0f6107)
(k 8 12 0x530437e0929aa8a60f56506f1b211454c7d40906e058c2504a1d14096fc8a177d12ca2a60bc0801a59454c2437aa8940bee40c256f1f50943d4411bca27ee816321071f4ae1140a937d06c7e5bc429024bc0d9082800d55f4a4558c0c4451c4d1c9041504b1948630c9c87207a98c325efa36ea0063f21206c2ac68a1083f2750900c2e2a224b3603d21451f508abe08b1bb8322512396028cb082303e4446c962d215785))))))
(br 214
(br 181
(br 162
(k 7 10 0x47c76348130aa99fd82615eb07e4a6ba4a055f428bb82a4aa6288941519693315c1b5f0fc8063c804643f0080dac0d854f71c2d0e80d454c470983a02064046c06d2560f46e3f20d84c4b6203c2631eb04ddc150992a98131ba79b22afa067b31a310c4264a0aa883a3b2b6999)
(br 170
(k 7 13 0x298a7ce0e4ec3ec607fc1eaf63f5250941d8949c2605a7c073c1287a98fac73371a61caca711de4b931872762a8250e8e3e627c050e7ea018271c691dc2b8819dcf8c76234fc51ccc8107c7672c63147e4413f125d927c6789a787404a0a0c87470f99)
(br 186
(k 7 11 0x62929441c0f9e2a643c28932aed101f155725751d4aee6288d6c7eb2348e3900c2ad60aa8b981528b1cfc4954c0f00807c2129cc49eb1244a5137130dcd50f8984a5103157d06e0e1b8045c0c944aa2a26399f415190369d9)
(br 194
(k 7 11 0x1707cc1d51074c8cf0043dc2a055a47cd8e361a4fd4093ae38595826638067236d515c5163a98bafa9e27086c260dc08369f9e058411da789f58370e03b7d1913059b841471b83ed50e43e76261454c417d0315d9)
(br 146
(k 6 9 0x13348f80f89b89d91c0b84cf43e2134c8c281f752986e850b46e021673872e70f705c5b9e37072b)
(k 8 11 0x14400b5947640b3981b00b5944d409ec812210c9ac6c9f01cf0d636d9008a9580de28381f901925ac7ea51055d671e29020d9a8eb13190ac88f9ec80994457640704c36018aec8f9ccbe9d6710571f30f9924491a77584748f582617e81879c48130651fac09ab8060a8997e879ccec90a0c84799448aec90e161cb3c6b15438d8021504c6e010b2146c3fc0c9122bb20f8273207c80c3a8e1e4396619151b1f32b69))))))
(br 169
(br 186
(br 176
(k 7 11 0x275f6757732a59257210273d4f167ab46e23a64372539d48010d1ed427e171babba88e0089f3d0e3756b4827e720cd6479124401139d8022f250945e2f94711c27254f10f70043ff27cf1129335898724ee1ad53)
(k 7 12 0x156731551c9324954ec4a03f6fa398954d740114c9d9f3c37278741dcb1244a477e338745c5d08e01531d090fa53154a2d217dc5f2d651732fc2e2e8492ecc48020a726269e3e804a2255d0e86b23f3847438133c496b1a43e72676288690d0ec9dc87cc88ebf4885c130dc5c94b52a8264aea09c267a2d04c94840bc9b6426105732649d58aa72f224bb8137b2553c5))
(br 176
(k 8 13 0x1ed088ebe08c4c02270047ccf568dd1dd4144724e130091cf484ab288de474f12ac8e01cf04e72e1ad53790576773109ce631bd32e71458f3ce74ca04c75aa6ee15dcc3f25495c84c90029e2871bd49660102cdd5dd409058040117c8bc161ee048841d014f11222f1c90d6a9928cf5333cbdc1d0b12c1687013530dad2304a0ee785fb5aa642288941d0f98951c47074073d0e370969)
(k 7 10 0xee1a4a74e3bd5932770f54f264533bd3805e35de643d43c00cc90c29a197e0914eac413bd9024093b99255d082015300482fa1d853550120853554777082762d0fc2bc80e5d646144108ea7ceee6c82e2129bb81087abba3821774125c5)))
(br 175
(br 180
(k 7 12 0x57642a8a87815d91564491fac63408aa1504a0c98798781e1d86c3b4387a39b44f43b6410c4a043c3ccada41a87681134f04c540da49046f1da044d74890d9b4ac94930ac0449b18ae1ccc0047e40c0f0901ed923407acb1009021e6a6c8ac26e120404954c43c6894020986fb20f4f7d3644f2503a32092b6943)
(br 176
(br 82
(k 7 12 0xd3b2310d40f693c808d2891b06c164a095e40040d2401195d0e8393b8ca7a7889e676c8c4771c83c6c3b8c82c6a1b5a058024f93d8adeee02c340f013302c97ac12ec869d95104bb21b4f06c033e0d804661e2a7680224897da32360d8bedd07f874040c3b0a8969e008e87fe2d1ab38680187eedad4ce1c8369f011901fa8f1d690943)
(k 6 10 0x57a10865a1b12af83609128fc8a925012ceeee63c887470dbb908373385415a9253cba8330f0581e36bf02c42191fb0751b1503402160d8cd085c0d9ff837be2d0969))
(k 7 13 0x21d4f9c06ce54d8ddc29878a6ee66036320939122eb69850410d4e5758a7721a998a5d7d054ab0a2122b4ed3ce2acea69077d6a69e03f6320b7d072ce0b0ca986e12ba1c944e7384a239410f3082fa69204725153910764151091525d901f0f199e6140a6ba4feb190a2a62a0653c5315690738a5d3487f81cbe94c122a0ec720b0abe82aa6095d25d989)))
(br 157
(br 174
(k 6 9 0x15a64e605cec41912451c7b08c5c011f073228eeaf207ed220647c5de4170f09c264704d32470ddf826010651c7ec23172b69)
(k 8 11 0x3b1e4ba028603c75a99a41e5d01439906c020d8341a86434aaa6079e6fd1c09a783e658aee008065d46d5c75a92510e238d90bb90c09c388e1a55a348e3604d540109c38961a1bbf032263791c6c1d011fb0024b0d08dd45da41510481209bc4c20ee87c1ed0c64751c346212a9c729f03c2a6711875a40425b6c54db25908d24699c957e4b1907a2a2104a72693b8ca38695f5011b532b))
(br 176
(br 199
(k 6 10 0x1a54435b49cc3e204bee461f2cdac942c3ad4c5773331cc89008f9064147690f0b50303402323d530de011f035b2874701a0181251450732d286096cc1e5986b470f691b)
(k 7 12 0x19f12a98092245e7da4109c93e021c804944fd98325f50101a1fe72d23609300abba8ae423583402a666468cd12831263e68d6b20b487801fbbb619090040c5f6e904f43937a0c354c410680d0e096462e6f87e41f157db17984b4a190e06928a6010f10ed2759bc0b2500c054d0c730d641932798e61f09c827a2ed23582c82768161a2089cf63d403a91a44a9e60153d981))
(k 7 14 0x408ed4de4810f52e8bf693e94cba8933c1217146fccf643cb840f52e80a1c181443cc20b8c41510f3811044151bf7d02e41470934706504938105c265fa0a887997e881288babb48944733d9094a2032768d47288ba6981d903e6a243c68d45d810f4031e84a32a619be84a5169bf014399))))))
(br 82
(br 186
(br 169
(k 7 13 0x679fb80313a4e28fa94aace200d323db25d4be6baa87c982d0ee2a89c21a44f14940304decbe0bba89412d981a170f890752a9f8bfc8ea556f902617752aafcb89a9066b2385eab4189c0f470f704d568304dac0f70a389eb43840c7e0189b59aa8e27290744210b151c3d0781a17752f81a1d55930467a4f722381e2227cf2b)
(k 6 11 0x5e6a139911cac860bc0f472b6310c432f0862a0a85849280308892132f3500d2485e4cbc8e161f88525e21331828058d148522b1286a1b78860294886630f11ea492f1387))
(br 194
(br 176
(k 7 9 0x4221c089e490b0c2e221c083d24e385a28267112d8a123c9242c2f2cf1416420e09cc46959b881d0d0e29636322cc6cb375868581b470f64b23639389e229758890b68da06c84da5f63b49e7b20882c3604598db646b239b4721a9e0486de31c86c19028fb3c93cc088586c840d6d3d15)
(k 7 11 0x268a3ac4c45392901d61452cc2617c52e838115d3ca18410881756ba04cd4161bc6c72c138a0161e7560d53fac0b2c424eb06407626aba5e2ce048251104539749e7020652107aceb3480d03b11ca78720d09c3872a25e2a06cde87350a8153d4f302a8e1106c51150303e4350a8189d8b543f02c44eb134945d9))
(br 180
(k 5 9 0x542a8c3158aecf58d43cc2e8fa98c054766aba1a9586f2c5aa3b4700c3bdb3915ebd943)
(br 176
(k 8 12 0x1b58db2179b4510be04540b0272f8123ecf59fe8de3787f55403b180eabcef21d5b4621542dbc450351c2117915d41c978422aaa23410bad5b68bc15473fd1b09f1e8d8a80d6d0b630d60a8d4e4bc0c818fc0ae39ad7cc249f854266a8bb21fe2386c0e4577416de11c8a621b01bd6de1882ade7fabe05416c26902f0d810c41a8e1ee1ce1b184f3810e4396f0ec93025e07fe1ee7fad51da383fa0ff27983fa764945d943)
(k 6 10 0x315d702cb314ba12145561d9c87f90cd40e2383fc4128888c628a081fe72539850cbc540e60c0a898e4a43fc0a91f61f9eb2f2285d3172cbc611757cc0184c938a5d35450ffd989)))))
(br 94
(br 186
(k 8 11 0x9cac2c2b3506e6a260a58c0309c3a143c078185c44c289a28824d8a49b876305cc60a51cc593136f04c38a4c4cc65238926261f3319043e1414228d20a9e0bb39742685e62e7a0685c7c1f337c86e7fa8ef21499cba07cec420fc987c48520f1c452078166cfdc2e55c3e4ca3320685c4e05c8c43a3d583d7911c9898470d084bc2e1e560c3261e1b9584d13251a46e5180c4e9a52348f835159d9467d4d3dc507)
(br 146
(k 7 11 0xbc0685904e10b9d83cd8de059291437948164a5e02e6c2e45c6e7627108f98420b25072b104222f1346e0e01c0a1105a5a386b3f1b82313190d6261f2411048a05032909c22410644626118b8820d0b8136f23905341c269381e2e1a9c44d146103e4090cd1a686f131c45c8c14f40b8891207238328a261c8396f22b881e3989051f85)
(k 7 9 0x55844d51ba2ec885450dc1f142cc65b4425626d5c2292a64d90d81e6d7409a6a0e038323d1beca292e2be84a8503e6c0f08b021e73203c230a4082f65842292825cb40806191284c2e282e0bb886407179142c1719c6c8a2f092b69)))
(br 70
(br 162
(k 7 12 0x21d841b1bd0e3108a47191b615f012ba0ea04162f9660f1e8d85b0e2ac217915a58cac1ed747d45d15b1cc8810f514151c2be323d47612048e098dd15a42291cac75a9c55f419054b405854351c1104454f5866c054ada41ad8aecc82b69022471561e7d9)
(br 146
(k 7 11 0x420e04842e70763022620f5b416de10b9c1d54ac1581d54c73609a7a1f2dd02e8a1384c1c3d050f4128e4605c441913028f85a0147c5a1a0f8b5544732c0e450167145231308d96221a9c414f5841149c0a0ba39180508c9cf5bc2d11445233d112185)
(k 8 12 0x2283524a28f985fcfb2155b3d603db2ae6cae8f9cc80e0aec81b550822bb21e73618554c60130f355579902c42079140e121345403ed8e8260709c26da1b534548c2f361552b26c8a159fe8452b1f3114aea703f5bf408a914ad7cc2b064125e450a247e73fd0bc8a1fe1ee1147cca730cda6407e7cbd904f2643e1e1e6ae228440f30fa71141e116100e120f9c0e2817810582e420b8c8420886c240d848f9838210f304c711b1f3452b8569)))
(br 46
(br 90
(k 7 11 0xe4a4304a630d18a522198c3e1c2fa24d409e292855a68b42fb8869ab7c839987955128f2c7361980d039981e7faf617ca6d8c0a948361e24c4c0f073355990442a02d758a110c6892f4d803b16aa08a928278c84a165e06604168a228522897f381caaf5cc91f613cc4fb1032909c271cbd978068a4a21904b1039b150f3d9)
(k 7 12 0x4f7d9158560aecb98842fb98be421ecbe1a556100ebe21573326c4a18c670aec896c401ecd38079790e6d152b5f731b336251f91ec876302c628725025b691c34621b2b5f02c32070ce191695a6c548bb2c2862a85600d2d922d8521056f6630bc0e4a5883c9b0a044b4c4428f80ee12d556179))
(br 226
(br 34
(k 8 13 0x21d850cf25610cad7c02cd8ae5d991f500b3604cce6408585e410b0b495aa8330f9cc818a1d0c66c20ab9884a7024bcda4ad8c05cd8361a4bc8a16065cad22b90b695928ba28a1c5465b0a28ba15a6c37a04accb0ccd978352b470223f0ccda2b0a19622f33088b4ecb6911444a285b2c12e28f6ba179936f6c20666c4aae2afbb2308846622585e4796284c990f065b4138fc85c0613450174e61056985)
(k 7 10 0x84d93647e50c2c61485e408a1efb24a192564a42ae06e642b6300b3611846ae1f92b550de6368ab0287570fc95928aea709eaaea70f708ae712e28de74e04d140aaf97b2d2094a48612cd815870d8371e6302aae0daeaacc8c5228c85d192285845c5cb04525c53449b12bdae936255715d97d))
(k 7 11 0x4c9b242b09b285a7217141517982117ba7a8bcd8485a72b690bb32055ccad0c03aa842c69b29c050f5148ec2029148e430af2088ac0a0ac1f7f0e2a8268a3082b786134c3b18c209815a614174d5f44215b483d2f8b85ee217b610733)))))))))
(br 196
(br 94
(br 174
(br 146
(br 117
(k 7 13 0xb878011b8e4d44c03c51c3ff1a817190f16f13146a117016d03c37915c411c987886a1d8c808191fdab114760f8d1301e0155d383f34246aac02f62e3846e0f8d03c760202c7f6ad8c2b4f6c204da918d6ab0b9a9c8295605aac372d13017421bdc728e961a2acf4720f1707)
(k 8 12 0x7e03058b300e3b68b3c70498e4f370dd66e13f0709e6e09014130bc7002da038ec14167e8e04c725e1f8248a1e2041709b8a58381a1cacc027edb3200b678e02848230508c1305ee7741c340f098263900b68140e05d7a11d083c7886d02e3d981fca7a8bfc8cce014bce8c4d568fe71d84fcf41304cbc130b07e0200a087e3882c038e26176d1426e0dd2d620580e84340d1bb1c1366229ec23a13f072d))
(br 186
(br 169
(k 7 11 0x126e29b07c7ee105c4730f97cb082f1f930f0732f9390166c639d8b4e6e2621f85e6e0d05c1a7a069d86e394700611b32d0b45e338bb981717878e47cd413844c5c235a4c1ee358de2f193910d63ea393ff1325)
(k 7 13 0x1d91a6e013518e76768123567730138a3e1e1282c38b987c3c04406e61f1708e7e730e47c4cd5142343c5cc6378989e6f389c9260df2626310f129433c3c5d7e4312f12092626e2078b2a55f7319045e3372229714131ca7826392786a11c687ec21e3e05dc5cc0fd843c02311aac9d8353900872c59b4705))
(br 98
(k 7 11 0x468c4ce6107119134f04c138a062e61f2307ce75e19c5c243c174082c12066841926406f4af176d2b071134f04f14228f9cc3c1f05809030f8d826470b405b4ac3fc1c9883ea2604b2d261e0241f973604836110b2b0f300e11338329e36278581f63de95e2209a7b688a09c525)
(br 194
(br 74
(k 7 10 0xdc0d004fc3f0681a3f01bd6d0c41f06966013f6d1566a1ffa444c620e221c81c563117e8e4124439bf0706e0f12f1769789a78121344cdcdb8a1c8ac1b31038caac93ecc0fe78bc8d950bc7a1f4f1f51c898161b0145)
(k 7 11 0x9ac99c284e4d53c130ac2c31c50fc5f97897e7fe1bdd646f26220e6853cd41c1f0437aa10d0d4027eda708058a0089826160dc7c9e1f8dc1c673935452041089a78733105a214f1302c42561f87c2202da048840f706a721f826cd6435371107c121a9be28bd1b9aa78380b1ab98163504404fc13008f837134f4557))
(br 202
(k 7 11 0x3c02936101147044b4079f8246cfec09b7956390988ac80f3fb0720113591f05c170f24c45ccd403c241f45029c801054103c732ca28b8670903eabee6a0f36265c439b89889322888083f011fb82e738d0e6620d82ceb8bb9c6b8837261e0047c013b0d8371ca78451c1b39832030383626171f4535af)
(k 7 9 0x7c4cd40287880a4571189562380a3e726a9e08a3e260903905229a9be28024107eb21180dccab2acfc7c1435499781f0247e398fc0c6dc5143c098343c447390794a020982c3605dcc011f0f452b))))))
(br 176
(br 194
(br 165
(k 7 11 0x271f9e8da2787f8c1e2260882a054f6343d11e30451a08b791a3fa1e21a0266c0935c685e5928412ba4f0b8389e8a0843454dc3f0b2221a0ddac3f1b0b82d0bac8dc441c371f89d141b8689f2f108848ad983e2c868fc318ec7cc2d07f436341c3f1234096f71fbb5978168642e1ef9e1fd4501)
(k 8 11 0xa766421a0f8421a3f016d2cc3f2799c641cacc3484731f8323fa10b8e63fcf0102409b313e1fe3b01064429e8a338ce423384876025e07c6483378681aabe30de830d0f10ce2f10d390e4099f0341f19cf33cbeb0602168dd237300225978cf84d98a8d8e63f05cf4136904c5a0d1645c271783437844f45ebe0471888ce372f2cc6c240d13c1a7a1784cdc1d9bc4c531113cce3766421da04836d0716b179f871cf0d9f0107))
(br 146
(k 7 13 0x3b4c81f8703e2d1308d1fd6303c46e3e2a2f0d06b651d87f4b43f228f80858de23b180dd8cd41f16858844cb907b884e33b17138058fb182e0d1f9d84332023e61789e6c0685cec0d072013b3f5304e161f8021a518b9d9e8d6008fe90e76832d01626419463f3b011f6507)
(br 98
(br 234
(k 7 12 0x12bc440b07201bd191b0342e069722ee20b82f035e168ddbd27dcea6a10d0b8081a170b05c0f598d84838160901e1223402d6244de4c2d945daf2f01fb9011cd330e11026736f0fe859420e41fe830d4b0e47fe835aee80f55dc8d71a165e8261c2da51b15)
(k 8 12 0xb91404bf2e482024482f3879965150f0498feb78a8584380de8c717294e77a2586566122a529ccb3090c85a1901451b05c1b090581a17010b427d077a67010d0977a67170246d941c0bc24730f80b282a0a88c3400d08f83201af4e70115730657a004bd432b315174de672f091b0028a00978262a161fe01c2cc5412dfe671b0f71329b1b7106c1ba7858468f8580f1c819660f0ffce51c418d1b15650f3))
(br 210
(br 74
(k 7 10 0xfa78376f5907e37870543402163898c398a8e65e4722c38120d3101296a505fba53228f8172373114fc043c07805140f0081e0c808fd086f15210e422ac9077a020f86a23030f730e21e3908c040f00a28726f2f091b)
(k 7 12 0x54670119c0212024e402e22c90eb82a598042744150fc1f0f7010b5c58411b38670097da0c55cc398a80ae8848011573650731b1500b88843c026cc3f0f878d80fd71c584342f010b02f238786804b7d983c1f3903c725e0fc3c3f39026cd146c03c0dcc11b780d3e1a4f9f82a591f0135))
(k 0 0 0x0)))))
(br 180
(br 169
(br 194
(k 7 12 0x13c431af1b80097893ee276272087ee118866268ab200b3840ee808cf0104cffd0209c69d81f13871380045fba8d210d16796013f4179002cb04c035e7e1f04ae9022344c8c1ba2e586e0fe9ac723713214f)
(k 8 13 0x1b2041d8799cd81f8784cf30209999c92a1f303e626660f9905e5c404ccc3e672105e467360db54d58f306c2e815fa7c8ec1f89c38f282e27ee2782113024421e07808f980f2f901e5f29b3fd9502409cb034844f9710342e4113cd8872f95798d31c330d19dccd5254f23fa06b3802ae4edba66797109310d21e6339749e0b8421afa3e6279cc212f9084e4593397426541f0843412f267b741ca79081b0e273351))
(br 163
(k 7 11 0x136388833613d453671690f302401bd06c1901152e8e29e1a854350c8843436310dc7e398a97405f47cc013984173710631a2797544be4510a9943998b8819152e808f9862011458c3100becdca8289d85163210d0c62389c689e0d518712a26173104c2e1d8766a51468a82eb25d0133)
(k 7 11 0x170151468c4011a66c3393dfc153900928421fc392a330d8063409310f0391533837630dc4c87394f250269e0045d9ccc439f9361709868873f3979352f23433355f90221468d46c03e72666a6d01073271d89904c41d8ce726a0ecd6049c9a84a9d86898a83531450d4621c9022e41016d2511)))
(br 182
(br 169
(br 146
(k 7 12 0x21c243528584ce7e1040d279342e346a6e0046a0b0d0161a170900482352cc02167e4a3756a10c6868273b32d04091b859fbf80b8367daa27330fc4d0d0b0347e8204834b51a9b8012092ad4c27e767a034009fe79143f1f4368412165a058ec0b050171a02c0774343b171f)
(br 98
(k 5 11 0xe22e99cccbdc168352daa0b27a80b5a87231c41e1bae90e1b670905c5a37cb)
(br 90
(k 6 10 0x3701a059f9a8e61f0dc7a7e8ab21a86a7e108cc359c3703b3537108681a031b8f81b08a1cd4fc3c375d0671e9f83e5a17814dcd437214f)
(br 186
(k 7 12 0xba6719c945a078f8cee62d405db05c129a0bb3d382ee3618bc44d22b882ecfa235514a31f828ce2ec2b201ace0359cecf45a168dc1a3e1eef4cee6188d416b841a4d3f93b4ce3e6c2228275d64592799c96a41b8fc441f0f0b53c4f2f107e18a2ac8e61f0f27f68110f034593f9f6757)
(k 7 11 0xd4355f7179d902357f11fc3dc0893cd58ca107e6b7a1bb380b10d0af41f99eac40b4d0ec82ce12b202d840b3887f564ce8a0766a21a10366a21bd084168a9e06b7a3702c2f135591107c6e095d03b089a968dc37214f0841b0ec44d42701675725)))))
(br 163
(k 7 10 0x10be8837f2394a3e6613c4f0b7f0171a891f63294826387024e66220c244210b1ce6fa691b037120b4190441658ff5a48317506542087812375d02d3e41e30167d6347330c6413f02d1c41a7c82c2f1891f7901)
(k 7 10 0xe61b012628a144726a0d0ec04599d96672360e4d4620b808e100928da288836250fc01a504a022e8a160670e310087812b18694a17010b1e40b1d928620ed9c045c009d9c8121da1c026627854958cd403c022e078058ca10845df65433bf8ce72408ce76024a0480409cb691b2f)))
(br 186
(br 169
(k 8 12 0x1cc98983e611042f1f930f0241a620ddc65a178fa880d3108e6b3d1c9a46e8124cd722264a0b85a5f8440a2f374f3b45a338bb98372d0e40250878b8f843a6f18f42537374065f0b566cce35f8bc3c6f08814056b11efc110f8b9c86b0bc7881e679ad678c0b35a38226b2533809f8d693172112d08526b3c65983c6e761b81f423e1d9ac10c799ac76e20f97da388e508f9da7d59338086fe30ddac5e1106eb30b470bc4dee6701250d35)
(k 8 13 0xba1c2389a942e028a16234a228c38a2df0600d163e1d8fdd1a7e1f8d6060d076511f1720878621fb0ac87e209bae8de378181b9d8a82b1607a1c0c0b03c2a762e3e6a020a068043113cc68718c680dc55116404141b80e1c733100c3e021e0a2cefe289b8041f8b0fce6069283f39a68fa86f25373747e1f01130941dae59c045c339baa233c69b90e1e05d9c058cd4bc1c928c623928681a623987c1f450111))
(k 7 10 0x2d0d0497bc86f1885a18848d9787f8360246cbc3111950268a410c444940543f3987c3fca300c3e9f209951163ef20a025c9440d4f0fc3e0da7a280d0ba88536fd076b9171f545950735))))))
(br 174
(br 202
(br 74
(k 7 12 0x6fac0507d320f8faa4c4a12a4c45b4041149894111f5130940187c749e0fa888fc86b0111cde9e0082e1b39113ac4a0887ce514fc4d40d9dae63a0da7bb80e318442e8f11f0bc0281209d88a36990f)
(k 7 12 0x1cd4260f613981d350026d09e587e26ac200b844f132125013520bf43f23a0bf57ea485dc098f53c1f90d13c220f490e4ca1903c240f2103ccc230f9bc226ae6029b40387b8cc8c079f9da3a01cf5da3f9603e1c493d0443484ed17c8c0047d58c3f23f111035bc0b9e8347cd5855c1333857351463157134f002da019a8ae2130898882207c1e3c40709904ec57990fcd))
(br 214
(k 7 10 0x1a8ac09823575787b99988e23cc82f11d2045e1e0db3b9bb82b4702cb5e400d3cd4160fa643c0b2643c3113451dc0fa78985e6a07d8c626ac087838592f17888fdb518c53c17341b2643c4c8786d14131dd261e40958380f2f1074bc194f0569)
(br 226
(k 7 11 0xb05e3ea1f874e4d40b074d5cc099c8ddc2420443a4f2102c3935615700e3935184e6260f331326fa9264deae13efb4de2a4d59dcddc5f13eec5a20fc1cda1a82d1c6d3d0d4165a1a82c7d84368ce8e994b0f8fcbc86f0b01e121ee5284c0f8784cbc1f0dd3c1f2c133369)
(br 238
(k 8 12 0x16991b47c0d1b6646d3d168260f2a4d4cc848701922a93d01709878805b4b4068581a6a3e0584c1d9c804141f0f336100c473d4c8da051f1b43d2c87cd40ba047c3c0f008d87f81ab58e4ec0f098f8028e660fbbd786a3b04cb41a878f80f098f8265a8a15e6a3e0a0ad6408868f8ee2b09804b5b463018ac77a50f2c6009889a3e681f4783dc6412330bf4a58fcb0134fd158fd782baf99066c611c2c1f33132bcacafa5a969)
(br 58
(br 250
(k 7 13 0x1b0f00c081b0f717c8fdc9f2368fac68099047d494ffc1fe029b4669844cb400b68148e1a3841a458102507612d0745a0049435b70dbdc3b9086e1633044366a00866011a9d86d320a43802360024a3a621086b6978835394d8041e20d4e41e29e0047d5368a005b4ac2b0ff0143900b680b0096816011f61791fd2040d9a8380d356d67)
(k 7 12 0x3fc1d77199e46903c9977214f03cd2058d4941d773c8cc73109a4b4cd02c66d23b90a78f2709282f1338dbbc0838af10a78ee25399a4741a92a65e40ff1986a4ab21ab39784a8d23425130b03c1b8d8101aee0f210264a6a1a4ff4793387494230ff016d))
(k 6 9 0x1e24d07d405b6bc660b474aeee2040a63a65b52c3841cdac25a36802e181014dac23ef25381e45810d41318a29681e1698932408047c61110d6dcd))))))
(br 170
(br 169
(br 214
(k 8 12 0x212f105e040585a421a0ad4cfa288aebc7c7f3e89a235349790077217c39560d1785c475cc08f9321aa38d87873a3a0cbc2157caa0400666545e8108e1e0d3f36f710272228928d9900caf68ab00c185105950cce437472f11d1332a830844a2b1aa380bab0168e1adee08d7c41a48dc0c210d2f1124af10868426ede23aac032f04cb483238689236fa9e0e8372f9f13812351b67)
(br 202
(k 7 11 0x14362f06c242f81334045ca8804d44f0e88e1b13e5e7ee1232c425e66a3c083a5d0115cfa00c747e43b0db19aaf88e379fb8491d0105c1a4f0781e3b02076e4de6a409020149034011f39a88011d279ab187ee229a9065181008fad78361d0483dc3b3506cba238ec09063b0125)
(br 82
(k 7 12 0x5c65a48d4749e6700233230b45e120e9a89e1d2105a129f66783a9e2048d6e55b1ec608434ce468ce8e011d2500c2d06bc82dcb10a780d806e4fc4ece00524ce1a8079c4d5a818eaf8170305c8c1586925e43f1240cc72040c421a9e11e040f0bc343540b7f9f984e8136f68354080434c3492f11daf)
(br 226
(k 7 11 0x5e7fe0dc68c6dee27be9bc19c3dcbc240d0b46eba1d08efa6f4f0b006895f53c4c8e2f3311c473b02c761b37a7a8260188f1a375a0d84e1c06a38ff4331f531dcc088e2387d6e4473308ece761db781bcf6335)
(k 7 12 0x1d17c912378ec7cd7c1d8f997e5323ea198de991997881d068f99d8334926c8e7ee0595944ffc9951a6e342f4c83a0d472346e04ff46f0027f63e234b4ec9b1b3990332c61f40d1b90a799c7308e5e2423a4a09874095788434351b05105008e8b43610869788360d848d59c1b06ab43c83efc3a108d8421a5e239c046ada1742c422f9a968470d0b81e5d1b81c34f7)))))
(br 159
(k 7 12 0x2b078d5a342c0e8699c3220c752604339583a9219010d40f248042b1a80493da41802925e23a2d40349211bcd46f194f00232ba124244fa98c8de5d3e93c447ad2548f726ace5e07632058ec2f139491d07232ba1f43f76f494f05)
(k 7 13 0x124b4b9811789a7c9f175bc1401088ce0f2f074492eb782848ce1c91c3e1e3c8769e2607cbd564718c4a2208b78226315e67110e92c0822470b0642b08446f4ce4c94c3e3a02da5e8166f238ecaf1f7902c474cb7a7932088049963531d050d1020fde43a02da19e7c260487978125782c53214f07699491d0587)))
(br 176
(br 194
(br 165
(k 7 9 0x1f84524ed1f83faab1bc3fa0fea9f188868de01fb40f11b78dbdace338fb45e26fcf0347aeb07880e06b6b48fe8980d15035365e088bc1cdc33c3fb1a5a2f1228ca5e38c3dc1da933c8d4f8fe83faed0f7536d01)
(k 7 10 0x5453211887197d47f54c05b4137082e691cd79029f14db441b687e0d17cfd7808011b9784811115bc3cc6f0de7d94e100a9908383f25a98923b0799783b238e4bd94438ec925e12709521e61793d9424ac87408878a7a99089f1d9780ff0fe906cf0f7536d0108e8338dbc34e3ab0745e439789c872cf07e7c5f58301151b))
(br 214
(br 169
(k 7 10 0x2b88467ab43f40d0e9257c2704f8c7201af53790a6204f55c3f40b0488e3c0b10bd816211ab024f3d0254c2f735f09aed1313881010d13c37592fafcd0be4623b3d0e37090961f0d0b86c1b1daf69)
(k 7 11 0x621da7c043fc1da9bc8310bc054c150561c811780e680fc38a88c2301087672f09690f0dc3597808de3780200b7b5803125e1a098028a35a24be1c2c248a9008aaf88aee600457457c0e4026a1cd69783e0d008a87e85e24f228016b2385e26f392faf03227d79788e0103f51fb6170bc43955a385e2d010ff05e4f470f315691b))
(br 74
(k 7 11 0xda640b0898cdf9a0df3847634c8f98559565e26f1b3fd1b48ec61fe379329ee6310e1e0b3fd0fe9e70c038c6073f30169a451fb78f98319788782c1fe9788c6de361ff520a93c310d81c74318686de70fe8ff404078079c1f345f013e338c6d1fd0107e7790020b3b4596f1b3fd1da1e7689e456f1b630ff53)
(k 8 12 0xf058162107cd016356f0d41fda90106a1e60e01cb5e4188040ea93fd6901c6a790d43cc338d82d0ff01108248fc6ce41e05c3fc04d5fe408c043c16073fd535f0241b7ad3df0c0b1fe87f4398a9b40e3e60587fd48c30d0421f0e1a8387983d0085bc8120386416090f301a1b0b04d4b483686f9c3dc06f585fbcf9a06fad862123cbe6a1e6004d416f213e722a0100484118a806421e0b08e0117f82b52be11c725e4f87dda6f150fd350ff5363))))
(br 180
(br 169
(br 194
(k 6 11 0x21e34824383a09c3e587e1fd3cf21a1daf8104ccc3fa99947f81076a45a1206e5efee11649e26420827e0d17cf90e416d01)
(k 7 11 0x19607994ccc1f910842fa01e1e63ea66f61c81f381cb1e4a90f090728d236047cc1fbcacd9092a1f301026725138c216b17879ce1f30133630846210e684f7f19a9509254843e34cd3483a4f212052a2d09510e7331f52052a2d1f3016500411c0d6b0fcd6511c813900944cc11d3d947cc4698c51469febc866013fb0e481468797c80786876041d011f395af))
(br 163
(k 7 11 0x174314f65cd06a017d0c40352188bc4314f651f3053311f50270e3128b2862510c66d8c1d1780998188255c0118a99f7ac5f21f30fb36c60629e26093c6db65318c43c20f587cc1f31d01af95)
(k 8 11 0x3fd054663ea653341278d9495234cd8e1ccd2552404348e8331daf0b9018054c7424c41249e4e1d3115e533199863530f30d0018e98b58120f33925350feca0a88419690f3031533ef587d9b6313c011daf9507404c6988d6393513c4c0e6047404946cbc331a826350d5b45315632546c950c79a1f335199885a0c47cd2ada022044c1db58e4d4108ecd5140d0046c54408d43429868081d35316d2511)))
(br 182
(br 194
(k 7 12 0xec67086542f133d482afa69008d815a90c5f40e4d4028a1c8a8d8886a8f10d4bc4017086e041b008cc670906c841b1d9a8660de58766b7f35230c241bcb0fa3642330cc2f3b350f306c020fc84837962101b0f7631fc4ecd6541c37054342f1010dc921f854f4370092424005842b8627855f436a4208bc2a121fc386c11279da27845bdcfa5e150d0f30b)
(br 204
(k 7 10 0x1a4fa0a0b0d89ee0b5f42d39ab998068596bce180e068581602c429ee0f9a0482da4038047c3518a380ee66604787048353dc3fa16f352028214f707084fa3602e8c978d8143507577395)
(k 7 11 0xcc1405871520a021b05af2cd5484205e69960690be8cc3cc1c3f909cc1f085fc3103b9d4816050232d0fb08841de40bdcc3c160507ce60f9a0a80b0e168bc042d3105a9ee1087983816cb108dbe80b6587981b03e5b480a0703c1607c30040e6b9a014c42f011c63b0f307338f1f5)))
(br 158
(br 186
(k 8 11 0x378623ea1ca542ac61c928887f310922d2c806e6623ea0a8623ea8d11c3c6ec6124c4590d0fa81d317f1b92978128896a5412d38b4541d87cbc41d87d8e54145f904c530f8b8fa8130ba99285d370ab1978080ddf4b4730f8025b520b444262f0f307672010767201af00c220e85eb24faf5f9530e31d9f8d7ca8fa80d0ba883e1e11c3dc9516e78082e1d390e72a6ec60987d29869278c473d03e26725483ccdc068fc3b520ff83b260f753012507)
(k 6 8 0xfbe8f980fb1a987f8ba1d18c1d5fa71bc2654140407c05940d0b514068b594068b5947cc07340e8342ea25c86eb96313eae535f019507))
(k 6 8 0x30107406625e0bc404de37868de87450b0b21d0bc5da067d310c4a2396f02ea52957c71946bc7d47365950105))))))))
(br 180
(br 186
(k 7 12 0x1132bd8cbc3c10e2618e1c3cbebd0c13218133fb10c275eca21c4d541345ba8ae07974be428a79da0d0f0ed783a0ed795dcc3a9555e6d8c140525f21faa600d392897c81eb361faae6501a1d9317cc7f6068023b262897cb185f2cb5e39851579b2d46251af751442f0e8343c9b055507)
(br 181
(k 7 12 0x1d06c1e2e82b180aaa03844364a07815d4598500a028f983c4f2c60986c940709ba8770f304fac1359852101e251074c4148643bb8361306c74b20c474921e420280fc221814c40e82a89dc0789783a37410d8ea2e1e12ca0ba62248d90c3c4631246c0e4329288316531954ea75c287b582c87882903088b27f13251b03613af17a361325432143c137781)
(br 163
(k 7 12 0x2677329ac2ab5826511bcfa62cbd61898d0a0754d54630eb0e0695e3a620765049b920f596614841d21564240e87a85fd61d54564043c319d50a7e67d10ab212074c5ac440103c241d84b1812ea15c641266846ae7d01555d)
(br 175
(k 7 13 0x4a260d84c098ca1f58855910e31af2aa172c3ab384806372bc74af3aa1564844d87abacce24ac808784218d0a1ed61643e04446f01edee6f8133462020c7ad1a3f723604072180b7f81a218481d43835b4871089b580e110344e046d07fc1d0f507012514d54190481a02eaf20260f6b550d63f55501002363218cea550f095d)
(br 169
(br 126
(k 5 7 0x1944a12ba9542881ed6ab96074bd4752a9c8081e1b09)
(br 146
(k 7 12 0xe48e623b378a263128b40d75092342f951319d41f904aa84209256b0ee4fb2107e41321250be45f3bf3843b0d3fd1285f63b84e112f951044951adff5e5783e3f2aa1f8855e1f84bac099a51062be618945bf4ff431025458c530fc884068fc3a3fa36f681d43b7b9fc4bc6bc94af298da3f2aa288c40d557501)
(k 7 13 0x130a67d810488449d79dc00becd842092fd0f50170e8ea7e46af811d40d0e87a9081d2f50104ab812754281f3011bfc3e69381af590f0941ea5903c240f987b58468f9a4c3e040f9a6c1d250f51d44125590111)))
(k 7 10 0x29078621c83c434441389e5d13290780f13112889d60f856b0aaee5d2143c1307883c0d3911810745911094ea55792e8553f0681a170f10516172488974bd41d068aaba03aab022ca4a8c44e4119f01))))))
(br 188
(k 8 12 0x3eca752f0de5e5282ebe0213dbccd3980b28de2900ba82845752a81eeb088ea55451b15cfa73012017914a635733750e6ae7d55059b0660a830c4440eae9b40419948046f11af1748706874cc091101d537907cce6615d10e0f08a7d85b4040ca987cc0e999e6bc2899b98360f8663a2d016145630440d08a7c040884c6c110903a629f1741ff17d4fec8752bf8b08d80a292a190e6504a221201424633790bc825095d77)
(br 192
(br 174
(k 7 9 0x3814098f80ade17816ac1784d5c00c841737ad3c0f8080f809fd9a86a02a486a510713c4d5c0309836ce0384c06b39a8a074d646d508c123e7701c5e019885ec61640e07343c0707d5d60a0784c0e39829183fb09cea40c1480414610f1f33)
(br 170
(k 6 8 0xa17b98083642179d66a09bae053c0384a0407c24bd8c81550f0ab1d82a041c1baf85e0617aa8080105095d)
(k 8 12 0x3a0f14e06ba06914451bfacba0b060c65d053b04f052eb1d583c1b0044b4a0d89a294801af9d6ac01af81a1b750f06e01ab1fc05098fa95651370eab21d01450041d510f3fb08a7a289b81d0f2acdc14559f8dca704968ae04a98e80ae83802004bc3c0fa3ea52626309f2e9f47d57c148e87d8c1d553a808283a80aa8238e9563e1e012aca26ec60376b05290742e1f548b41f75011f50733)))
(k 8 13 0xf2068be1f90927978029103a021ea8a2293c6f793ac943c8082445048014ec64a23a035e009287abb800b09f41c0281d141e004140ef2eb363aebc6f572bc07c6cd55d1422945035e2e47d0211b5ab878379aa78021f270a428493109e1d31932181d3102f5e01af9d40403850f2f03a62074c4bc189447526022942e41011f50c402ca1246f9331148431d015f1bc5201750533)))))))))

set_option maxHeartbeats 0 in
theorem closed1 : ClosedState (140 - 6) 279 (0x44002100010000000000000000000000000000, 0x2001000000000000000000000000000000000) :=
  (br 124
(br 114
(br 184
(br 151
(k 7 9 0xa2ee11096089dd7ec0efc09968dc28d881a288b21b38e54498ec40c1435d9d7d96130dc0f931d88183a6895c89a9b1074bd62c2404c5ea04476ce2c244b3a92e4bdd3701e51db1b8a9a73d0317)
(br 109
(k 6 10 0x23a15c7aa2b3170b40300c8602111d0449f08c580c5c3c086beb1672d54623b2d6b67163a0b51d2bd8a8e2c5c01ef525f20f92a58ec40c1408c5c570f98b044b4268890f757b10313)
(br 158
(k 7 11 0x30177fd03cbe502f95581f28272d610ca5bd11464e1d3f91ce6e73d197fc584e1701ba87b84e1704d270e9fcb972c3f96116dcb624783a4bd1074fe4672a474bfe2c3d45b0b6023a10c74143939d6c0143270b5462616886e7a3175f)
(k 7 10 0xf098b82e01829ca5f137104e0e01828d703e50142e2fbafc4e26be04e112d1301e5a046c5663da317810dc176d1381db32d59a6e0a0224acd370dc9a3d03136bcb09c3a0e53e3b9e27c744e3ac4b86277e0873e3a1053512261343a864eb609812e5a193a293e0cea32f711c58e85151e7aac5163030504c0ae503c861128c065fa51df8864f9600e9c0539231701))))
(br 160
(k 7 12 0x170a82a1771014070141217115105c39092f1663700cf454050b4106e16150062a722cce7469b8593a28030f500c430b7fd00c4587985816bec60e42e6fa1af8ff80928092f02454370e805879d484105a6ba818281ea02b52061ee7d459845e6c0b00c1ba185888012d0243c5c1d28c5c26d881829061b858170e8b4bd41685c7c43a0382d353e40f73901275b)
(br 192
(br 151
(k 6 8 0x14878061603ce2ca9030500c238d28bb91612818db390184c241ba086f062fde0dccf1a1185e013d250dc0f0333e6806675143)
(k 8 11 0xcbbf00216b603e2c0643090121e2356c8d30c950c2cdcbc20c27bc28efc05b42304802061e2e058290b0b65e5393514050c9c774281fa9380c17a3cb049780b850cb270105a1a280f922858035f74981f2032909ef130dcc918d1992cd032e4039b1620646e20985c07fbc3de2c16dde1ef6206120748303bf0061e60ead948081f22ce2c746b3789a866e162536a3d1469a1d37030b05))
(br 196
(br 151
(k 5 8 0x14630b0018b0920ce405410dc8201808bf78066305cc71a0b81fe0b035177)
(k 8 11 0x2f0c5b17e8177f9600ec42437cf784d5b1be45fa123bdf8397e0dc2c23afdb0cd56c0301efde778b092f1d162ce03dc1eb36778b134358b3719c35659b8c60b4b3e8090f708dc4c5cb0e40b5ccd9ad8818282287aa34d2f3500b96598dc2c6b0a4e00c144703c0ae207815de02460141eac59b0141f0a62bbe580ec5b77bc779f13e1d8b018781d58c5a8c14240ed72b60e2e427e75b2f32cc275853517))
(k 7 10 0x18cca08e26120284cd6461403cc0c146d0d4145e6c03844269680c6ed79604c1c811118414242691444130888a831707126be6ba3f2cdd26b08726b3743d6c4bcd41d099069b370b5b)))))
(br 99
(br 90
(br 151
(k 8 12 0x507a0f630b0165e61260d7c05cdb1bb922228581ff22e5ea40b4d0514536489781e9f2880a1817751877e1e65f97e639105f2660045163eb27c3cc514f97ce1cba9bbc4872008a61f9a1ca480b632fc021eea20143d42597d83b7e1ef361ca1ea633f909c72be4a3ee11c721e61a197614844ef877e17ed44907a68a20f10d255c28b2d3a28514320c3c5c26dd8c6135272d4f862d55c9aea1e9076a49a9059d)
(br 165
(br 71
(k 7 10 0xcdfc2f890045e17816ae6c0e808c1bf1306e7805238684e0d395867a13a4d58ee1779f1382262ab34053c431cd8940f50143301635b094023ee0041e5e0066c16250c0cc0f531ad82bf84e2f2ac1624051f729)
(k 7 10 0x66a7d884f166d886827d10ff160531383a2ae922ac9c1781f343405e02ab27cd1f10369cf403aac4c0155eac3403868eda8272f109d1428ec53c41303affd580e27f97fcd70bd7fdfc179af89e938f88538ab892f35f13d00eab0509d8a780e6fb279622709c0e33011fb1d19))
(br 95
(k 7 11 0x1368c7a8a0914d332901fb8f1f10a5349da77f0704a5b03e202660e2ff874011f1831f701c892907dc0f8a2c488b3a028609f04244be253a8611d15dc29dfe146bc51349c1c4c6b9af6a13b157fdfcc5b12a4276a6ad7c4f441a7f8f45f2adaec53c01cbded413a89620e831fb1d09c00a096ad627070cc2249e8daca4316ac3e449276f4d05)
(br 130
(k 6 10 0xf71451114f47dc9c26e083598f17046318e5e145b22ce839825b4e888985ff3d0f4ff6a24f047f333062431e08cc5feb9d5700f6a3a1e9245ff28e74e44f14e838496b294d05)
(k 7 10 0x3814170fb50bea2f0f4d394de6a905e1e289389a0b867a0aa1e9fa0d14c4fda73d04c5209838aa1e9a5881f74eab83f63e3b6668a24fda73d0bc269bca020aa262a87a693e1ad3c4c131383a0e0e82a889fa1681d44aa1fb61ac4c9d0332f4d072706f9d07229273318a89290bc07e39d6b4d0549cb)))))
(br 82
(br 160
(br 194
(k 5 6 0x163878e2d81ea861c89d8c0f518f2526fffca6b87227c35f)
(br 186
(k 7 9 0x7d43ffca00432c7920662dae6bb88322f903e3408f58be5458c1ca48d47fd7c00464bf42d52dbd43f44b5705ac7a587eb271cc91c41efeabe419445b0f3182a079784e165f61c83c1ccd1a944451901e50f7)
(k 7 12 0x6b84e0b9f1714983905058a24ec60641fa0741ef1fb628b0f502f14010bc2cbb07a80bb125b882805cf8b884b2fb12efc3dc571c0bc2c3405b8a4c143502dc41ea20b7fa4c54bcc93083150f70161eee21b83e4f5c87cb360486a008252c219ad071e320a0c8049c3f8d60232b527c83e405090b5b)))
(br 156
(k 8 11 0x9c4abb89852148246a260f04c2f0424b7848b78cc513adbc5f6b66a4e558586a2e4d68335bf0f2f0160985cd704270d69a238c8985cbb0d61e6a0b2f5b07229289399839b6670bc9a92199826a03859b807092ac2cc103d56cd6c41f889207d735d8ccc0e59ee42f3eb1cace03a69baddd8f6d70dc5f13d269798663ffe096f9428999ae14b1e083775a3ad81f50ffb798c1ad88169a372fb9b8f1905)
(br 192
(k 7 12 0x1785e1649811e18ccb93ead71252c4d191225b0f732c2f0f797b18f05fd118ffd48b65fca0a1c4b1e5190aa021e0692d6264b5c009ff89c465e68f191ac9605e50bc10e22625c4c1a160097863911042628cfcaa5c545f588ce232f8c9ae2fb1f282bb84728bb8046b05401195145004079a8d8936079949dc02320a0653c019f0786f19492f43)
(br 196
(k 8 12 0x179872475f070e4390f507d42705bf884e1ea5e609f9d7cbc0eabe5e16002be320a0c84e0b2f30bc0ebe6a6612c14160286e160e0282a24978042c064145e160e1ea038470d03ca22a0049a32b1050b630820a3180a154d00e1ea5e165e60550424a58284d4b1341b838ed885e3cd80e0ff72374b04e5e61ad06e2be320a08d043c0f18c2f2f363cd91a51144049c2f04630bcd8e0aab432bf1e6064bcc15c70555a418cafa7c9360ffc4c1907470b77)
(k 7 11 0x5dcd8cd821ea0166c66c63048d62bb576f5017921fec07608ce3c3f52c27f8583a13638e3b80f0641dc7057c16cbc2c0a03fe5e1624504161d059b1221625244cc09c9b0b9f10f509c163fe1384616c6b68602a440b1ff03fe0e05637700127071043c5cb8804933305c1e5)))))
(br 94
(br 95
(k 7 11 0x2a6a7f87c53ef244f130d3f29a4fc8f8eb85e64a285cb52788c16a57c2300a9991d7e85f335ffa92a6c461a7de484e09a0b0a1a93802172e3f985f14bf4bcc1799181fb179a79b8278aff93cdbec0b13c460b1207ed7fc9e68b6205c23056fb03f6266297c144e8afe7682a1313e187ec17b8bedf69f61b86e470b5ff054d8f)
(k 8 12 0x9a269962313016350a48d3415243b72c27e8b9348c159c014bdfb430c3f69a6a2f75f15c3f62baf8bcf2cdcb5648b545e8b2d931e479864fbd105d93520f899c9baebe13eed411dae88cf925e60ee2a1fbbf06e6601058ef891505051771517574b07715104460a8cd5c3c5eb427de881acf91d484d4ffd70b59f2326e182a2326cb6c52a49f6c397352f31862a1b99f2c461b88c150bb39521fb10b2e9dc34d358fb1))
(br 122
(br 66
(k 7 10 0xfb81fb1302ce9b74625d1202cee1a5c581603f6269a123bc5eb44d015fc97851a313de1144cd7059dbb5f1df2e029bb05ef8904cd70505eb4050983d2e772c0bd96243ee4880e05978500a179705c290989ef0557603dc4c0f70f099db1)
(br 54
(k 7 10 0x3d8c9183e47bad09a324b8b2253a428333b520be2402c6516153aca5a88c44a74159c8501e7536ec13028ca03cc15c67451848142f2e5186437079fbae44dbb89ef5f0bfe322fd9def60fd81a7eb864ba253b52461387ea1fb3706946071fa8092e89032bfe3f58530c3f65fb9d13112970b0f4db1)
(k 7 12 0x21c484389e5cb08c9a2f307dc9589e5b1017c4bd96250c04d140b2f0a0f884539049197c6757cad729ca7291d88b600b12b632aec07b7e83fae2b72f0a01eec1167c12260571026b605054242f2e2ec4c8a0508c2627bc0b815fd409ad9142e053903e26a22816ecbc1f1099d5fd1)))
(br 66
(k 7 12 0x53163389dcb371df3e4e83ed9061b6ff8204ce83826679f4fd8d0522a073aebeb10501d3e276a1140bb613fcfed1db00aff6abe5a83ee03dd167513b71644a749fa0fbda826225fff6d7fec5441301ef3a0bf46241427415fc05d15f00afe017be2403dcbe7289059d8b49304661fc9cb973a1965e4d058955)
(k 7 12 0xa27a075444ef29ad886e6708d240989e5c49892f30029c8bd6f1449890d4933bcb968b014262fc8380b820281482c9e0872014e4eb2f935bc500b263ee0de0bde1f77101c0bc109c270a09827be5c1383e24d135b1351413090469cf6b3934167413f26092289f796a490b2d4b58d28839234905895f))))))
(br 111
(br 90
(br 95
(k 8 11 0x1bec02160502f5198bc042c00858ec2fb29051b40126cc4150534770bc5fb011f70042cbf37d8c4b101058b17e2d808285e2902c047dc0bec15dc1882948bc0296e2c0624051780aee0280cea187b471ecb13fa99782f75b2987ec0cd372e16f602588f6fe13a8e029a4e589be58d4c58a9b517a8df65ee5891efe3f7ae0fd8fe5eaf617a83f65ee199371f6a272752e17bb183ff2f79b474d0507)
(k 8 12 0x4c20fd90c1fb4d25deec56a0a9ae07a7e84d2331b108c6205d98f613444331780ad85c3d84188f60e1787ad8462fb65a003626209fb624a058021ec20bd404c534b10164a6118a686805a6a2c16d4fd423001c3250042f7d727ed98c6c410c047ec511882edd181ec8cbd56a0fb80b3bb60e059be2f70f0287dcdf9d8b1b6726dbb80d2f707ef6c3c6d8fd80d6816310162227029480d47274441fb050f1b40a02ce85b1fc87b98c1fbe51f7014d55))
(br 82
(br 92
(k 7 12 0x2ff007192ff0f50660a6183b185100bb86b9b005820081e6cc100419079b6f50f501736c1638f08d5a27c46ce960386646325fe08f049f775f970331e0cd5d8c230cc1c1181c643d4c119b197f83f8c8de7d4ae218440123675f1f70161182c78160508c3f044fcb9449f057705e0f32de180529178d61ff018f4389)
(br 95
(k 7 11 0x42c17da7888c14015ec8d044f11197c0d3ff283ee17d8c16307ed6c042e3eb437d80997014f1118fe0feb8237f7be513c446be09c6347c511ccc7f38e0825cbfd344bb5eb87b87b010287a80ac7371e0e01ee5fe5f0705e6d20804bfc51128057c7dc00af85e052ff8943)
(k 7 11 0x4fdb1086afb6569840d1895a7b01b15ae384f9760bc707d702f5c7d71ad68fe2e6fba02a0a8148ded040f1dc545e0da411f7c71de7c06b4078163c008fb888021102918b93647b1c4611c52d5ce571f704b6b8f1de7cad2311f1e5c1c0575f0509094547dc2f23c5fe5f01894367)))
(br 86
(br 108
(k 5 7 0x2f716b741fb190090703d6cb407194d046321fbad)
(br 84
(k 6 9 0x65ba066345b1fc1f75ec1181cb4410bdc1c6534119689e21117ec5ea46ce2e09e3820c8bd7be5c6b2cc444de71f70440884afb93e0c91c6967ba038bd53674056080f72f5ef898b)
(br 54
(br 192
(k 5 7 0x281e00858156c6302d6c3f75a16c3dde1883e07b5cd82c59160043cb40f6717)
(k 8 13 0x47134065c2d8fb8ef8b9716c5b8b9d0670cc69365c9b1356c7dc01e2e5a8b8d2a8272d0ca6ce9fc87b81f726e5c05014e6762c55006b4050797e2fb0085822629ab64da74310066e5c26ada2c11c666d2ef6dea25ab4139368e9a327f20e03c009891a1f3a008fb969bace2e1ea4287dcc39d07993b7601674271f75b0221e050141f2e1385c7df058c4bd4aec7b5680a090701e5a6717c1022620b029ba1e234b48d192a82227dd075bc5))
(k 6 10 0x4b804eb8385c9d8b07dc0b9695674fe43dc274262c05274241c236583ee9d09170f501e05c13047dc0496813ba559d630ef098b05a1eef1789))))
(k 5 6 0x3b3afb2c0159d7c07cb571ed5a17c7dc059d07df))))
(br 105
(br 90
(br 127
(k 7 10 0x1e85ff0f89e93404b324e5803a17353400d8a7e8054fdb300a54d584c029fa00e69e803a69388a26134cc15248c359057ed9639d063ee4e838893f80a193886cb1308b1254ce876275ff1625f6460097ec6b2fb4d0519)
(br 147
(k 7 10 0x16386a7119e8015fb21452006250cbb00cee1a6916b108cf402efc623f69a1f2588f42f711a6f689d21ab807bb4d1340381536748647b6087ae179a48df450fdc58f88006250f5c9d0eb4500a1c4c5d381f721a28b68544a74141481f0c3f7ce0c3257f0a4031286160282c014310cdf5b295fb4d19)
(k 7 11 0x2d0c17fe24bfc6317fe242e2c09fb4e5fe5f05c591889434f1044123d5621808a42cfd4359ffcbec9e0a63c2c3e41acbec9e760b6890143148597ba68165a086178607ef2c268fd89a0a161f21dc6b05891ddae3f8f8e5843217ad3489b13ba780082c49fc8938bbb047f5b16c1dc021e65b0589430b1913)))
(br 94
(br 127
(k 6 10 0xd4350bcc894e97fa49186a01c1a87e829197f8233900af8ff8274d63c352f34d00e264e804e24e9a829197d8920885f1799982b3e580a0119c1319a49190a1bce98a8977cb57)
(k 8 13 0x591a48a9238b13c2fe38bcc2d3411cfc8163f602b2c4d3b8d637a68a92f317fa3c8e247131ddd0a17fb1d6dfc2c47d89dc5f7f4f191313426828924d1fb0f907ec8a0162c92460153a629497d8b6290b4d192709c261780b5f4d12c5f4dbfc309216111349c76e58d4c71913450324e1542c55cb134d432263f609396ae15461b5d7dda92162f9865e66a2c63cc75f13e6c30b2f3194d0537))
(br 122
(br 127
(k 6 10 0xe7198f2b80069d620084e269b3a898f07dc1300ceabc580777efb4400ef8cfa20e4bc43011ff09cef131341c0cb38297dcfb846194f817808cb68ce0abf6575f)
(k 7 12 0xbe8b09abeb11134e4d8b8f13abe4f1275131e2f3112be87be0af3b165a16c2c0b11017da68cd886fa68caf829b8be21c589d35059622762d6352df2755c243e4268057c8b009346e47d89ffcbec35af8858fb14f22477c4c78b677c4ef858c8990a5537407ee3d3466c42fd9e84d45028caf80046516245b1f70008ca28163cbb579d8b27))
(k 5 8 0x458b445859162203f99d49cb13a89578b05370d15f4d37c198fb83ee059d578b27))))
(br 108
(br 160
(k 7 10 0x2dfd85240b4d10cb4cd0d74d0b0cba97603f535ba16a66e14d04dd1043c042211864146eb08b6057d186b62682ba82491ba95a43dd530b0d0834914d0ccc07ba08370b5fa481ff7d29a1cd8a89209232fa64ba849196129928370b00800a6be8019f72fd89a010b61195b27)
(br 156
(k 7 9 0x1d41c12c2d8524411f4c20e5a09619750b5d9b8051904805413041c68ba8464d7d5b0b0d2144d0b4f46f760380e49852d8c9388e048fb770a0329a237d065d40b1fc65856c0b08c9a75308c84d7dbbc113)
(br 196
(k 7 11 0x334ea26c2d4c6d0048e1e0f83209dd4f838074716c820494c1c0426a99b8586831a9925ddde2a017aa491ba86812c2d35d4dc1342c1c2cd842d246414050042c3900814ab0085c29384e679ac67a694db42c11d6dd7bc7d0190b4775771526102d5e2fac602c32c25e60342c4719758513)
(k 7 11 0x2d4c135f41142d244d85a6b080b4d75190517c11c020fbaa611be805230079b19a989a0a0dd356c2dd43419298160b70a1632c202cb42d858cbe816230cba8980c6b6c207c56df49118d26b6ea170a1ca1ff5b7d4327))))
(br 90
(br 95
(k 8 13 0x117096ee1f71ba4b0143058a84e91c050c5b248028616002f6461f10053400918029a5f662a3833010b072702c893180b01431153fa5a89616bfe0e37d8bd4a93d17a705fe1385ff1252018b0045c3dafd85ea1692464f05001894304e0e299d0713d00c4b14b9072e42c23e289b12538217ed527b1c57ccf42242f4ebe244a7f8476d2ec1d3563d644808450b7f8513b0a0b628027119f82910b897713)
(k 6 12 0x260b4d118684d7693802a484c3e45405855340ae66150582a481c9d13230d5503c17012c4c209aa8072709a49184e046748908e088f0a27761244c26a1868584945152d))
(br 94
(k 6 10 0x2a2484c53ad0d0b826170162637d91415fc02278a6465fe02d243050b127a0111c2389771316201152bfe2ff7723172f319)
(br 86
(k 7 11 0xe1bba07caa8fd42697aab41709d889213008161e965a0a49c2609c1c2e2589d880b270281626fe00e96230b011901f204c2c34fd4058a5c69a09d896a01f151c0d0b0f27dc130b012d09c2605d5b1f621381430e242c5b0c32fb29895f3133d007279f704c2c0464bccb10b80797a8bc59542744eec60ddbd801231704b170f0233a8913092d57)
(k 7 10 0xb42f3190272744cb55e2c0d01f757178b15a1f2aa26827a7fa580fbb621352c1de24be48c4d04c89053d3b87c97f8130f9009dc072269c9f63ca09eb405490664e0e0380aee2e02d8ab6448e2178205b14478977132f31953)))))))))
(br 156
(br 169
(br 117
(br 155
(k 8 13 0xb0ccde58b582eac0c28cf46b553f0726abb0583342856c611bbbf17716b111f764b53182335ff14beb581a680b552ec660b03144519523849681998484f41e8afb642ea4585ff237533d84245c1d9ac72b675ab5bca25d8766a0b35a39d612c057f347ad330d1ac751140c17b85dacf49c1e9dd54eb2a0482b7f718e4c2fb246ad7ccf45b690637b3319617ac4b86722eaee8e0eaa2b61d5af0465857f19)
(k 7 11 0xb0e466b619b3d22348cd6dec3f6090968e2e0342cc112c7eb60756d443c4436fb40c19878b81e00caaa3b63a11d44470b02c675a1a5582da3c7852136214b48a2ab3d14405a8ad8d782fe320a03a421143a0777b61c666bb4d2908524359143a22bf9a887b91304661f619828666b45291927))
(br 152
(br 190
(k 7 11 0x4f745f0fc6eea160c9384e3a8c8245f1567e3706ba85e390a0902c32ea31dd4c27d5fa31f4358c82c63bb5f0a20a123a28924395a58ce5db428ea5365190723f7134184d136b090d2c67d02087ea9ac58e3c635fbb03225ab1046b2f8d0c66b13510b03)
(k 8 13 0x1ff3289408abf763e600b0513a8b1f585eca028cf0b02853215d93a880fe83dce32f9050b41259702f75190be07760751c26541d49e5c128103aa389cb8580c81a98136f01b1dd46f1bcff41ea632165770124209c858c018eaca3281048751940c9c86461410a06d60af46037565190060a0d606de26122f8055fa31947b250051f557017457c0eec3a8d64a0a0720f8b581b78989e752f8726dcb89e2ad25032721c1))
(br 103
(br 127
(k 6 9 0x27310f4bf463e818128adaf2c130925ccb309f562b66b6e05e67adb588f89b6b1572c4a30c4bd4f45f19233044a2b6121)
(br 109
(k 4 6 0x2208c1851096b61e2201806230b1347)
(br 82
(k 6 9 0x300c471d2f0be1181846552f80c2d1c4c2b24495820c6be55c35b11042f663884f4aa10aec32be1085251331442331bb0327)
(br 64
(k 7 12 0x8816016b67e821088b68b62f16c460c0b198d40186b7c90a330ffdd81aca32a28663504d9485128ceef3c199df0c0d08b7c8421e835f5964401dd8d43d348a213eb0b5b4712233230c8cf22e0994119ec8908289e84a639e1489514315bbb27)
(k 7 12 0xd1c4c6500eec9c8520c332704b76748cc6a9ee8f2e16edf28e279120c0186a38624eca179dc63339500347130cc0c94b282597bb2745055df5d154a35f610250b6d0949c49979266601c8a3be80b7d2f816c2099225e27cbb75bc3)))))
(br 173
(k 8 11 0x14de41371fd181fcd1c657e0bce44d476f0329e2308dbdac4c470e5bc0ffa44cc4bc16b05031b4c119b5866473048ed60a411d08c6e096ec3f33030cc0199ca81b8199b281b8199c8a08e70307d867225e4086f03332ec268199a082167134ce23036bed0cc0fb1f10ad8219c0ccd4c74128cd9582254cc03c1051dc318199807821f60cc7fc6b951dc6b3d6545214a33d04765094c666f6094c6671e32c2818ee330063ea778575911927)
(br 89
(br 187
(k 7 11 0x370ee421a1097413c644cc70d0b4b18e193f09a3abde38053f312dec84342e460b8649c22cbcdc7e1223ff7f313190127e64d09642f61a36c324b2117dd0823790465942456c57960ae3ccde07d918cb582db182906ec31828df2207a09992a91044ce232edc9bcd4250944c2786a8831f4cba449302b9c3f7915bab0b03)
(k 8 11 0x9505597ad9fb685e6e869c811210141596cd4393313a317066ee03e6b626408ccb7c6561785ce49c0440656ead04fdb40d2e4226b03390843e89d18a67d10818b82bcb198ed0b9589e2ed51210d6e32b288c93c8803050719fde456cfc0d116d034e40ac448402b7904951c88d1842062e0077e9e200dad3440989443751df8ce376bed026047748a72422e488fe6e33597a88a050bd38fee6b33192725))
(br 82
(br 194
(k 7 11 0x4b5d098fc232788b89210b385f5d192702624f1a78832272e45c3ea0c4269e3c762048ca913309c2617b120c270999a6f582709f686b134d0b9c818ce1c8241131b10c5346faf82213663a02c6abe091d71c1c8cd7c744795c38d2c32fe2fea107c6394b4d0657c14ab02efc4b6b130337)
(k 7 12 0xdc271904e320c8b9086f8e024dc15ba86e2b5f1963832338645c840f02f525ab65d9c321a864dd7c2f9f56d5474288e79c07c9ca8196505bb81cb1b29581e1303c275f6660d4bc121991e48a4e7ecd5d4162d62e62208786f2adae444d9426be86e691955017560f1aceb0b51635b0347))
(k 7 11 0x4d468285b0d16d2222da09accb737170ce538cd88bf0b89a6976015d464dc9c5f8344c1bdf9386e01f68069a1359db6371d051341989ee8b9c817191b82e82b38dc743f04c646eea0e8487e1d0463ace0592e5b3537b70743207d8720ace13c6437f583ed344c20f58db1db90f0fdc1120dfeb74de83059b81842119bc0626288d43c3325c8d28c8bb91a515b0b0d47)))))))
(br 149
(br 103
(k 7 10 0xc8e1301ed60191e0cbc05f6242bb0309a0869719582b352f0842581122254535851822fe30bfafa410e08c17b911125e108d7054c11b1c4d1651a68cf359e81a294938060c6257bc121114b75b60848b75b0ec21cf11c4a53826a09514b611ca447cfc1bb11)
(br 89
(k 7 14 0x1baa308f726b0308e6a22146525e047045e0d4bc0ce4030d606528e2604291dcee908822f031707e17ab2fd04bf35a28824a0409afb42e82db2224514416d478508141c10e517a400f04842af3f04d444159a94c2e5b044b9006730a5bad821752b35912f12256244acbc6538c3cd9e5d88647041f9585f7ab0895fb5f76b03452927)
(k 7 10 0x23818067e088e85648978ab1f500f8f04018faa29383f3058e324e0d24e8a2ec9f0473a249cbc0c1f709f042b2f1d8f056c1171ce566088ba49c1c938099ce0f4982224a1aca24f418183c03114707e4e08c9c3ee0d49f04131d6a249272f0307dc354084704412f1d2953)))
(br 174
(br 163
(k 8 13 0x18f0439139ae440c1d898354d469c8247ad665f60480ce5347e0ddd439038d2501ea01c998f042681c894a586a0c825778e08c9748b787c8444927211b4295fb02e6a5f60e6472e8c1a97daacbb1a9c8c12db794623392512663c12906a5f6359483c17934d4e6440cf4ab2d81a721087a322e1d55d240b834e40348f3c1c91afb93c39759da3898557d1a464123508b222be09090639bb031f)
(br 157
(k 6 11 0xbb04e3f41cf03a825da6827655dd6df881ad07b192775044413f1241ca09ad7e564e7a5d86c884e139af2c0d128aca2320a24e7b76b63ab2c320f82b653d2117)
(br 155
(k 7 12 0x2d9c81a9c9ec883b972da451c2119a44b6fe2da5c971f1283e1a9ec882591290bf35911482e3e723181f35970523e198d40e451c07d8d940943eaea6609917f4506a722ec6a7208a6a4e2fc2e6a727a4a2d035036b032fe601b593948390392737c998cf484139482fbbec89a81a3866090532642fe17ea26fad01a17215d87a3935cf07d4d03048de6bbf291fc1)
(k 7 12 0x1f0033310bfa0847042d85cb4019cc898e48b2c1221037f2f1fc0d4f4e4446b0d60624cc606f79e1ac0e44a41dd4400d7ddba6a727a006173d39473f978ab359e8ab3d244a431a389452032427b2256f60f85bab1c9e8dc91244aca5341c92e65ab3d170647a244f4fe1ee144f73c7f370958231b284a399129034527))))
(br 119
(br 194
(k 6 9 0x5c904096f28899822204c09f1a3e08582d8884b7b410b6d3044d46c18216385844211bc4d0b7d033d044cf56e08b639831f05)
(br 204
(k 6 10 0x440e51cee111312651470f07c8d28a385e0811bb1dc9b15889082b2d8891c2db4058448447030032d85cdbf80b9b088bbcf04666bbadc11f05)
(k 8 11 0x510b079b4210148c15908888e215b8581e3051c2c0cf48308823b70b0461e4191c2c0cb46d0789b3f75d8be46ba9982877410bd6c2dfc0b08816058220b13cf02eb7040895b68bb058184c147c6d08cec9e8306a0b2f02db4215b82839050586a262b47056161b4ac4644f4072239e2608b681c91d6855c14de796e55eb051f0ee266d0bc2c60a6dec5b60af8c18d75057f6f)))
(br 114
(br 194
(k 6 9 0x98588111058fb8520a6044416da0fb90659908528309106b66a09acc632096cdc2d2c1536207b614898f8d62d9a8c65b0b3d05)
(k 7 13 0x2cdc260d4143c05ab4dc2b2705f12261b4ac5e15888b80d49cbcda57221386a220184c2d1cf45104d5b1108c0611170f0ac2d93a55125e265a0581627510422e1e131f0410f05979362b110285622c4899480b370bc4c0b1dc5b2b272aca20a448ac0b1aad898e93b8ac4d1c14444352f5b09c220b2b913d00b02d59e82b3ba2898f848898564e5e05296f))
(br 109
(br 194
(k 7 11 0x49e32d1bb8448c49fc2208b54a4812e544cf5c8066ede1ad7e3ea5c8df8c8e164a8e4442fcd63eae1891adaa7253822614e5c2d85cd813e34507245491d9c2a2221e8a2359c8a31fe9e200ce45f531edc8066f820a65f62e268742e373912c3e1cbac9e21340cdd4d6e0c9b22c58ba8a2a606c645896a303391aa6bc1132905)
(k 7 10 0xac0653c21fe6c1f2480d44e1092fe0637391825e26ab192407d705365e2288658c0ca4140721f7823e608952f60f488ac1777f003352f03dc1e92b0fdc652b2abba38135d42f163953303e4065e0c83e4238e43e5bec1ca6bf9893752547d4ca634b1469a2389c12913))
(k 7 11 0x249083ee2f8280a1347030ab1cd18282f89130849c130fc6e221f40c39210525006268e7a0183913958a712ca00d4e543ee0184e138798fd8277e098f417c640e3c3ec288169fe060190a9e083ee1a8ce540b18ccc1f53510e08294800da4641449304a42919271dc0a08c3e4234d09a52338226e11f)))))))
(br 196
(br 84
(br 166
(br 99
(br 82
(k 7 10 0x470b0360c2884c640ad6aec6bbf8c86b786f0597d8de0b512b43c4b046cf5a048cc18081373eef5c2d63c3f5a21beba596a1f72d5d6b417bb591c3ee27cc5f06477507c4462e320e099775a268f483011931)
(br 118
(k 6 9 0xd13447c44d8f04c62bf60f45f14d8f07c47ba200e4d18bbb507c4f6b4c9325d426a7c78a213014273a011341f452c10bd8eb9264ab807cd0f46e014738470ba8c5360c31898f19)
(k 8 13 0xb58f384026d89848722f0c57ec85c33842613a205c518985c263d4171f10135fb3dad9960a118b82f0bc7a87c44d11a584e89767b0044d710514626f189854240f88c8bee4f81c65945e3f348f6b864d7e8cbd842b8afe997ae0342c831c80e1ad88f6b8c80423c659c2f70ca68bfa46e2cb15c4b0c9191e9b860a3388c5c26d189a07c62c1f107bafeab8c89b626ba584ba86bbbbd8c9db1edd49dd7050494bd119f5cd7b1091629fa58e48cfae191721)))
(br 135
(k 5 7 0x8283026741dbf8768e1063e60c0423cf9c82049da382d018307)
(br 111
(k 6 9 0x72510782e02118179d9f08c06dc4d568686d84978d60a01307ce29b5809886e04a38bb5b1ac3ecdb36d1c24bc39048322314e3dac5307d90613ce29e380846211707)
(k 7 11 0x1684d0b028562a6e0595a461a27c5ea4b091704d060b17980d0b05417050123e2261f2de1ec348317034e424868542617092304c07098682319179f2104700e788e127187dcafd68baad868120115013023112c32ea261798c4197505c701f6161adce021bcf8b8020090405bac592464005acbec5c142dc28c40fb0bec5c1c0bcf832176f03e2324d6b0913a3))))
(br 152
(br 169
(br 184
(k 7 11 0xe383723889504be46b085be441bbeb0450bdcc685e273ff650343a00dd5ecbb1ec86842367cbc2612328b84121009ac213ab8829fe827750160c05411743a81976e45d01a0ca85d8b0242faeca1ee08b77d603dc05772a2389f6fd7b049142ecac6102a24e0b94417e301e7)
(k 8 13 0x2c63b015bc1b81474ad1b81a0803753e83eaba37cb18cbceb6016320a028d68a4e171cec20048d3ea63770d76537d1d2a4fa1978c2e07b9958d4c02c02090f72513e4130b13b2ba8298989e3c3fd32e8dd818a61f30632f91f883dd4c94633d83baeca43d20079c651fe8d765e7318186e1edae7fa005958c0dd4533a8011dc37d07fa63c30126e048160a32eaba1bd942f932b186b8c835d4d731a99fe90bb8105d40dc41d01dd83fa6b8fa81db52799eb9033fd21c1))
(br 119
(k 6 8 0x299f5aa334040f029180a02cf8caec333b85b332f0047dc2c0c0997a34e9205af82be2014cdd26be0a98197b6b823b535c644c05497721)
(k 8 13 0x198d2886641709785e1e37a7ddc3ff11842d63a98242e21144d1a0f3305019375d06754190b833ab4620c9c17cfbb89f22703251274509c199f2fe9172a2cd0f16c262f1047dc2c2111846321064acd0ccffd7888337a7eaad2a3a94c8cff5c23782c199f119fb82818083b00e0c14451784c2c0b075197713354034f10a7d277eb1b82b78d58b0145c748179ebfe05a788dc0c7700dabd2028589808137700c3c610d74d1181ba806425d059d09)))
(br 187
(br 82
(k 8 13 0x9f078cc514fbf88e7011d5b2f03827cec9f636507626351fd072b0acde098ac043ff3f8817ce1ff8cc5146bf8b9d941f10163ccea6a87604ff41ddc7084cac320a84c164a1b8321207987f49faf11fb9064a04c73ae2b6513e4167fa3782c199f63030102c0590494c60a0e90641a7c82c0c54341d0ff4c72a288046bce0e49c318085928672f55686fd011900daa1d8b33cd107ed09595acf03a326fae09c3aa22b636507e9)
(br 68
(k 8 11 0x37f15b2f074660e3783b131a82f3e0e5600a060203ed9402cffd95fc4213a83ecff4028c9983bb827350041a160756db411908ea06260e8ad750313c4ea420b0a6a8ea061d40e141082868ea0ba7b9763aaed973c8503d96e475ad071940e8341c2f72108d53c4c3ad01427cac3cc67657b0b8adbf4805671682707cb78f6172305e7c84070340507230bd419079f1d6a83f61a8b857ad0530c841fb0b832ad05752b4135ec3e20e77190fb039d)
(br 75
(br 170
(k 6 9 0xfb5b8844fb61aa402c76261fe8cc1c6456bfaea0387513038c80b0751284328ffdbc7626e92b3fb)
(br 174
(k 6 7 0x13eb00802136fb00a720280806269a1d606260febac06244f838b6da3d8d6c65b050c7d6370b8d)
(k 8 11 0x16c2c1356c046f252f0745b9fdf38cc1c63075410ccca2e1f064f866060981e9f17352f05c0fb1bec5d94030ec68e7015f47406d54d03ec33055d079d0354d03fa771a0edd43fa4fb1b289f8f31381fd9ff3b5d072b00f881e1df8427505084ea2e0184802ad03ee40d0ac0454128bce96608c0c3a021f605c1c420493c030c91ba952c36bdbb7db28de0d4caa33a024649fbf018900e09c76a8830786e0eea0387d81835c31aeca35619fd9aec325b74de9)))
(br 89
(k 8 12 0xd3b81a370cc2be87e64d6102c27075d04d3e05c17074f12702e9ea7b0f90253e6069f99ec2f517232105c177d05ec40d0b97a84f5b6e17ed957605eebfa5f1ad04fda73a4165eebfa748f66abe2321f607c464a71183e2321f605aeaeea4539a93fc2fdd3934bb862ed883e25d0bcd962f7cdad1420e0b03e2bf629c7f687a6ef447b2b563a24223d43761a93d4e1f1a902c0b8fd8f883f64fd02a9fa1fa17b8153f94fd5f1a716a311a89864350b4dc37d03)
(k 6 11 0x5b856d0012709c29a8265082457a416cfcc461a11944242cb70e8fa061e568668a214bc66b6196b49ee4523c19e1a7be7866b6f6309f4422b9a29b77423e8845c1d6a966510b0907)))))
(br 194
(br 82
(k 7 12 0x1b7809046f6d7211a8034171c10502b6d41868da83010b0720b010926e01c59787200b689cac7dc20c0c542f130e5060a288d6392f41848091a81988461d09c560bc76a872232881715830301e900a820024bc70d0969a3aae9b858478cc150416060720a9ab30ce1fa02014ffc0b0fd371d20f543feb88260ffcdc2cac28a0c825f235978e7a467384647a371f72707)
(br 89
(k 7 11 0x4d13028071313414ec0ddb4bce9153a50a262691415bc13005b41c818069a4505410540a0090a26056d0b2ec7481d48268ce397584e902e140c858380fda6c7aa45f1a70be34e1f13a416074dc3037d00ebee651ec068a425485ea7c3b727)
(br 75
(k 7 11 0x20c54010b007063a80828725fb6838010b083156fe9004266d0706d2f1f704c4e83e905e41371b4042c0bb683d7eb290641858830b0e5061bb582c28b77d1675a37c76d8d03ed6e1240b02c191a6d07c37d1764f505c1cb403e1d0b08130281ce447b5c160c0b072260e0bec9c5b8328c06720b0a06e338edaea9a0773a1d80b04146d0b03a276d075d)
(k 6 8 0x263583802468dc0217062fc2fd205cbc7dc162296c0b7b0b83938161384c030a09a9c410dcec016b2f076d))))
(br 103
(br 222
(k 7 11 0x560b017837e09fa4c420e0809c10b012563ee02e3ee458f902e3ee1522a7c90613d2020780216098264e8a2084c8f5380b6c29822849cc1298b8277b3554c0093d080335174f99f316c277b003060fb832564ea6619f4a62f1e50856a617a72e5aa830907)
(br 201
(k 8 14 0x15a7da7a8274fb7b0030a2bc3611aac203aed49aa03aeab87ba900e6a00c2e1be8ae5d0d5876e2100f832fb29c3f4ae16cd42df57f40bdb8c40f0042c24332296c1ab09f57742093556e0ff5cf3a332db05f45c1cfec4e8bc2f450bd6f0c2ec196e4ef65b8845f245892c09c704c1701a36ab08268091409c2ade19eca3177d2ec781d313544116cbdb470959dc0306009dc8f2b270753)
(k 7 8 0x18f48821e5c90441953546a0187b58381518f483a3e81b543c048bc8a021712068c441058081db90bc2c32ce9cf82820eda146dc030105e01e93116c5b7b046fa211729c665d9fdd084667530727)))
(k 7 12 0x28c26152dc075d3704607cd5b912421a1083e838983fe1a85ef3ee5f6cb05a317014108b8e2320e1b85edc9c1c8286e6a8c8e12b3545c2404671181536a58175b8e0040b5a3ad50d04e01028e98812d342c4b5d3712c421a170dc00ae8c9383707978720a0c8dc9c0caf8808e85ff19d50753))))))
(br 108
(br 166
(br 94
(k 7 10 0x1ee261608c04131285e1819058427267a3898fd846c912426c201ee170a11934056c018b0512c9a6e97e897a21201b5a151f10055fd1911c348c1902eb4154b4d7b16616090b37b0d6f188120bd434843f07fa8e1a160e56817f86d6b08969a230153)
(br 114
(k 6 8 0x152c424a7055eda417eb277441159e8467b8bc30025ee1f8148c2b774347e0056cb70c4d0961)
(k 8 13 0x186530340901013020e420489122c263f34678241f1179a7dbd9083f60901f10d18e782a12f6d2068c40380424631627c4ff41ee56188be22f30319f13fd07b87e9580e310745ea13171e07c5021a20d9e0609011021a03204241c09317b536501609b10ec820ba700f8a7dbdd89082d8f887dc34624784b087e23eec4271858410741808191e7b0d13c4243b0e98a9929620c80a09b12c747342f3211ec5e604c08127b316907e7a188699eb9096185)))
(br 117
(k 7 10 0x274d3f014263202f347191304d611927850230f90c8981319071c2c21eeb40522b08263334918c80ba80a157083b87f82d0a8e261213855c36e02e34158adc8566d4701e6d11cb6175a0fb82c2d6d2b010a228a5858b98f30ac3dc762fd2c2c041c5b0543b0105b18320e85838ea5302d8524142ff1181c2b42b68ee197a4ee763b85875238547130d)
(br 103
(br 169
(k 7 11 0x2b28e153609cf56e8a02d8406016c30a7ab75b042b13e87e80d61252c41b0b4202f356e0c432460685be87a42f654b5c634fb07dc5609834488bd4f49d8c139e80c943f42685aee3c0ad9491711991885ed4c6a80b2f7019b418130b4709)
(k 7 11 0x29c581f621383ccd0b3d04c1e0b02c942413368417b1058c3c23805ec2311c05942998534464a005b49b47630b0d0563ee13f4988091f7057a4033a536825b0dcc256176e0181391d356c5606818588a058c51c4c1ee18021323184640d216d85))
(br 187
(br 89
(k 7 11 0x1186a08382686b18ab3f0fc035338d34341c2c4f9d89cac0681d4c0b04c0c8583bdb28de13832160eea15dbbb8052fc56dc0b1382a4f87982a3e25b97987fabb6303010820a1504a26630b0d00b4d3f1b91e7b3a8c88214c9409650b0d07e90233f0649db403d58042c7502f0c011c99884145a865f442065f4c2c60f632d2213097997662279341923751385)
(br 82
(k 7 12 0x9fa463050786e163106e9e21386e169a12d5ace059b8e838180e74b282a1d6302c942403cd8cc6bbb80b079b21013d7158260b7b7701c5603bdf4b280e08c0c9a03c7842f6162b14457d2c67488f3dcd85928683b06e7fa820e09a6e0e1b808c63fc89a7fa0e1a1606958071f10348c2705a6bb806091b8151f1308169a230de975)
(k 7 14 0x215847b210d085b1cd2c4840cdd1fa99c076e00ed421134642a1f20342c2a268cd6ba81e1518c146907084d30a3683c632d858c37d308657b509083869620ab0848b603815c43b85b288be9c3b7002160161b5a370709cac03965157b0570efc07a1004140d0a84f481a6f3240448bd83342050483bb832131b4161a3785754b)))
(br 194
(br 82
(k 7 9 0x1f8744e13082721445e010727e904e563689cbcd5354ec03410567a208193838fb841818080301231089e2120a1b84d3705ff4d3701750f46e1b9367a02060984801608adb400535d60c05104cf07019b0d0b)
(k 7 10 0x9175270704e0e3ee00e021d4dcbe6c2f8306eeab7270b0dd6e04c02161ada04812c3b71846e0489ea329aea0a0827eda1b4046e00803367e160bc0fd2002165611c2b68980fd3b0ed0a216f0ea46214103aa6c2b68ab4d0ffcc68b36160a38ccf010b002165615816025f9045e0e3ee1780f9e608165e07bf084160bd20389eda108284d6b006fc5eab0b85273d))
(br 89
(k 7 12 0xa2085e18898420b0a720130b07c10070b132b039413f084160a0588c4e15b41341cfc059f8850b372f0a90a1196e85034101c2c166c388387185839580b0777042720e504ac2105058ea270a4e0080583808685602c1e6c720e5b41e82058e404fc2a1ddb44282ade1f29f519c828ca770c61404722de38a0c2b68980215ba4c44d04c6b3928c07b48f1907273b)
(k 6 9 0x475aa12038369587eb280e054e42b6d4d87eb18d211ee815393680f3642f61a049233f1244d0b37070dc04059b44b071f1025840385a682a05230d75)))))))
(br 92
(br 114
(br 166
(k 8 12 0x8c2af6119ae078bd446ae1bc78a8b9ae17ab5c1f7fb570153923f4a263c241b6b557092744a2a649acf625010f507edd11808034d6e8a83a3f0b0742b8bb7d8ae9a0bee84f482a0ace8c41518c9c4e188f2bafb91e478e8d60292ab9fc80ab5358de68f4f389cb0bc0adaf2c1628848380ac1849ae741501441154f30fc2abee4a0bb544a6ea0fa4171fb583f6b7fb0b6176b6f91aa178303e03832505c238d0131e9ad62b91e9adde94f3010f7)
(br 117
(k 6 11 0x1a82c2a0589c2ea20245c774d8073a2a1ee1056c6e91120a0b13625059d158462684f487b8466a84b28e14b5180c2f509c30fc2a173501)
(br 187
(k 7 11 0x371f85f7405b28d43e41ad389a1a82b874efa2a69ec40c17152067e4605dd4b600fbd7e91505b28e9011dc0333f48a85100f485e1815dfc4e580e8902b7e0a87d81e2fd26a9608c011d3f500a02f48a8e91d35671d26a0a82c0b0f4b03c9)
(k 7 10 0x72026a6e2fc0a027e3747c451c7d388c5c1a8fd85c4f10ba7da74bc32707dc0e07dc04140e8093766319b8586a0509c2c3759906022bd201ea5e3ee1383800d189cec820a0283941150172f350a93f48376d06f1ea99b152bf61fb29c014dc3270b3d25))))
(br 149
(k 7 9 0x6a4e0f774fc269fbbc7d1863cb68c13c781eae028721380f49280a35470cb125dba4830f71accabb8957ef033a40963056ca638f3d8050f73187207e80f4928123e9a968190071e125e050bfc0f58f01ef1d)
(br 109
(k 8 13 0x1466d9c202118284ddd11898f9523db48f6c23da98e8ea2503a3b0f57483dc0f0284e26741d1d40c7c401f639abb032d07fb7b128e962633d84719751281a985115a98a6c67b129debb014ef13619d03e5b600b8465d47d5c008a8142b8c8996acd3a8b557338169aa64fb745397fd4d5c570f89342c640c0fb0054c02878530f012f50a6a20c60ea602323a1447ea0a07d51de2626ba870a68089d4d1361a38f)
(br 99
(br 184
(k 8 11 0xdea7f67fd11a2c31f3455203815d3868e0983c05f0fa51c5d9bd7441da91f3fb02bd24a7f7d04aef153beec3fb19dfd2f61281e5a1f3f977dedea779fc3e3a41f7e078ba5baab80fb0702bbc12c3ec1c7f1282907de7f211c3c0fb11c5c1c419282803de1ea00414010ca8e7f19076308e1e0051c1415ef89094ca2584a460f93e8e32021c8725f2eb128a89f2dd03ec2f122735e98f)
(br 169
(br 54
(k 7 11 0x1f6961d208ea0fb0b0b6fa0fb1fddeea158d7de05e164b36a602c664a7f779fc87b8350cd361ee960985f7425808647433270b78667bd8ea0a2386f360de6dbd54c1f6161ea1382c07b8082cff427014e35307d85928463508e9f24114e1f623a9938c802830049c8e16cbd22594c473307e4b012307c4f808cd1cfe3207dc62527195fc55f4802379b470b63)
(k 7 10 0x31a99d3a21fa1bd54c14d978fa4c6f62596216ea04f125c318eec4702c94d43f4b907f23aff85b1823b1858d7a5edf414cbc2c663bc3dcef0f5748370b250a62f701047c3530b0b4ff76c61fa26f3d72194a6163363197a5ec2992cbdc07c653e42f0b5ff7557))
(br 54
(k 7 11 0x784a0a4d85815a28584a0a41f782b178589b250513cc8353ef6f50f7172830f07d48325050646e1308e3235304956c2c6f0160c192d84c2fbc3d41fccc419b0526c337f2385b18470b02c496207da59867fa0f9fc29bfab0d1d8c050a8a24e1199e9a164a228f617751142afa2587d8a20f5365e9)
(k 7 10 0x2c65379f4a987e80b533186f353e97b07e64b051ed9216ea6b80ed4a884e0a8f8e93547653a40a2ff859287e80b4f103c54050fe475ff0b631941525e97b7d055de298285e160ad1cfe0f88ea67f14fbd94150282c943f465094ef656f5014c10f631864a29b2f4bd84627c676c2ffd08654c0583efc19054b7557))))
(k 8 12 0x1f85c0be6827e93c45c8c354d7da30166e3d8f7a21181fa7bdd5314e3cfc4eba14cfc0bfe4a166e194b05c016ff1e46198673a0462e058f7f57191f096c3134144b178f12c19232ff013170c9180a174b57a30fc321f80e0c82b380583a7d5cdd2c17032964aef0c60bf4c78bfc196aabbfd183212c65841923184465fe01c0a2593c42c6574db04f15ff5305ea2a1f12ffa588c334f80a452f5db19571f0175)))))
(br 68
(br 114
(br 102
(k 6 8 0x7483f60fb3d9580ad73d83877d9b080f0f90d13fba2d05eaea3fb67793e3e2518bd496467a2e03c0fafb0598d2ce9029d47befb103)
(k 8 11 0x2e5a0383a050a89eb59c0b8148c3d86858059b3b88e25e905fbc543da38f7525b350309a7ea1a9695a0d51c56ce1a82cb4bdc388d416b60285cf7de460471dad6703b5a7ea0a85b47159a85f87806b42cb70d84052fcfbc3f06858473f0068e1a019389a2e6a33867ad58818aba8a30f40c2b01627c35b0d45cb4bcc0145ddf461356c00b683c5cb407968165f87a382b6bef03890173da31b7de20a1416273d0300613d6e19de0f05afd86a0f172d3f9cb))
(br 94
(br 102
(k 7 10 0xc87f2c414641c2f312dbd3e030d092032701f77008c80c4c07249ba2614e840c347c42b2484ed51700525cf8689e22e0e00eca1381e7d4c13f97d88770501c3ed2c0d9c3bacc1e2e0c808264f87c5c921a769669d193543fb60e01fa6f117fe1fa6f107b5a12d52c4ebbb84d77f190357)
(br 126
(k 6 10 0xa3200a1560b3e26323e04c668c270160d46060201806661240c2c2f3cb04c33275187f410587f28f270313c48f0fb4b1907)
(br 99
(k 7 9 0x189241ad6868641aa380fde13bfb3889ef065fc0ad8a3a68191f10040fde2d40f00b3d6826808ad883f627a7d8ca397981a038370c028040f0dad0356a962a096b444d6ed9272c11e75dc238fda8c479f01001050589d6507637f1957)
(k 7 10 0x7f396278a7daa3204c5717192ff0043f138022e7a7082ce1193542e03de5589c19077f8f10a4e4289826270045cec0983a14190b80f7979d181380a174b196128c017087c49e325fe1fa90a1e9dc1c02325e61dc130b808196758dfc9f010719571f))))
(br 99
(k 8 13 0x2a7eb8674bd91c78c30b274555ec41fcabe580020cc3dc1cfe494899d8fcb0fb0c3078f3a5ec2bb1d081f703c78972d7405432ae11c64bcd8c633fd8008fe470d0b0ab1ab8ff605856c41f12b88eb405b28cd8cbcc3f458f4bda983f91598e144b1962ec32fd874b2eb80ec6a7620ca57d2429dd3ae963a10fd0de632b10de632b109b7fb328954e3f43d4050380ed6c630ebdc4b0c82f62de6d71bcc5ffb153e97b21)
(br 119
(k 7 11 0x5085fe568fd4331ec2032f65fea63a508f606614bcc19572c405ad1ec2e5a588f4663d842f32ba98f81eae935e24029187d8c1708f3a7f2632cc02570a158893d2243e46b8beece9120b83e4fe4e91f314c530f9d7225d256ca07cb741f53630fd0231302af881ea638d3bc5f1e91d21f3aeca02e265fee9dd194c604632fe2632ff0ff632b1e9537b21)
(k 7 12 0x824b6e9f85a192705c3db094c0b8764d27618f191f03f40b03ef2c050bb0c7d183f9318b85a278a7cce258bd53a1c8bd58c4b6523170fd18c13138c8465a0bfdd217a8e58c8c5dec8450826058ac0464098e40b9580c7d1b0863249384f11f1015427b231313c53e6718cf6c20091ca327cc6496fee0089fc377899d9948c5c86141904c5a0981597ee3d849cf68c007bd847b531d31)))))
(br 76
(br 114
(br 166
(k 6 9 0x2ac25e6e935c236902fd2898f65104071a4c22e7e204eb87f2892b0f702c1709c301c0fb4110656030f70b4065e6018312b4f301256035f789cb)
(k 8 11 0x8515b190a77159798ee2b0acd62461e90bfc270af49287e0d09c7e5613a683f53393a8eb469014232509ccb053ba31706396150582b893505616359102cc661f492819e94601786567ea3842a5607d90a7715b28bb481215031f1ae560301f963501c2c37ca541c068b8602d040b2b5fb0bcc0b6374bd806070910632838bcf2c121380847b0d972db444e5862461e5c862012735172d))
(br 99
(br 72
(k 7 12 0x53096d21d28e1f3fb48be8db33eb84e3bdbfe24ad4c064ac370ceba9c78619ebe85ee233bc1dd7fdffcff6007a4eebe28e32a6f6ca0c9761fa0caeda40b0081cbb51016cabb2b02f880f491e0e8e325d98a9b18470b4191a9e8fe96a190d4f645f40282e4419ef6985)
(br 204
(k 8 11 0x31e903a980e304144d8683202162ef5c12dd87e815656184b7763d22d42c1203f48e1b7609cfe7fe0a2cbd233471907538f03f620fb07cff761fc65a40bfe0efea3208fd20abbb2d88c12ec4765e9b18f047e9b13fabd86e0552d5bb60253f46362068160f6a1faa6ae078140e168820e021bad44d1ead70c2c0b04de9428987f0fd14e3c341eec0592ad454850542625a1414167fe11fa4160fc2d58fe0cbd2338f4e865eb854707197d)
(br 192
(k 6 8 0xe97780a8f82b0147e977c783ea387cfec1e80a8e0c8fbec7bbe74573bda435168323e0f88c43517477d85)
(k 8 13 0x3bd940fb07ddf4940dc65f614ef07ddf3a0b43efb0a2e80a4d85be9287b83d92b79815e3635ea0589d7c412ebd43f4be256004bdc07bb0fe470708e0e270119d765062074107dc2c07189392a9c797611c3f4db0c6c45f1197b163065fd0c4fdc0b07b8392a9ab835188dd34068dc946a31b107ed41fcc2825bb11cd43e617bb0c1fbbb3f98f0d435094570c25bb0fd06386f67a0fc6141f02e7a3700b8d1cff1e239ba3e7f7b197de9))))
(br 109
(k 6 11 0x4c0fba005611709ea9d61138fa300e03d2cb5840eec62607191eda55c0d00e1f777a750ac22e60a750a265fe3e3a405f4928eee963135d)
(k 8 12 0x8cfc3204f74cd272d1b817a105c0a2705c4ea3b1898c8f8636106afa1fa0283ec6507d8bc7d1805c063d841287e805170944cbec16fa03e4690da47633dbe8c898098da5f632fa77b48b8fc283211e7d27184fa0fb133da3310c7ba50817fbd9631e32a63da14192ff07a331ec20a8fd4b1309680b7b0c142c7816f6c6263d9873a8517197d03f405d96241fd466bfd8d5c853d83261632ff1ec91852f3691f0d))))
(br 48
(br 82
(k 6 9 0xf8c4125b250720e00e3a1f094fb0243e210fd6315aba0043d6d8641cfc40d63210c61a0105c1a19071f75)
(k 7 11 0x24ea3a92800426465d6ab08496817e91be876256107e277b5d0eba231b0846f6427a05df43f0bb083f0bbe84e3f06a8e2ec30a01e2143dc7b6305170953a08e9a2f0a26c2122750a2134ab8b55702c2a9afa1293a7f660a750b1a429ed35843404c9352c25a98744c1428fe4008cd6809b501cee322e05c330a92ae4281a19073050afe2608330ac603246bfa61e97b751f))
(br 168
(k 8 11 0x4ac230ec41f7b752c4651287ea98378bae88231f989ab4069d51c5cd103b13444f70fe9fcdd25b130bd9081e8984a314d0967a25ed86a9a129fed40c3f43f914cfe1fba20689a4a069681a3e7f03e461347c078608c3f4c2427af6fa048c60616a1faca217500c1207250034be51c3f58c1951c3f5d4755880f70570c420603dcfc4243f4954c5aac40c8300d1c24b4250424a1a0080fd0d21757f57)
(br 204
(br 66
(k 7 10 0x681e03f6d41c0c428284616099623905072500cea0e82c66c2c940dbd421034740705806da858ad1c0c3f54c058480583c3f6d40fb1032d2d4920a65fa023201ed4b1190304eb08b8784d07c8b584322612214ee5fa3ab788c15db09d4fe42b2480b07b50fd0d1f)
(k 7 10 0xee0f88069e62f5211dc0e00b4d033abfa81f3d0684a3902d1c0c3f5f6a400c7c229dcfe4067b6207ec0d4c109e87c5300c17213d00c1a3edeafa5fa038771500c1370e6c342df42d09f762611f2c427018f888c45613d217b))
(br 216
(br 36
(k 7 10 0x9d429e93a0d8d6101cbe242b287b038d10b227f77b107c9d429e9d4033ad48eba21e874161dc0c543b9e90bdbe8ea42818050382e34034d2502d0a0683962065a0281c265a8640c9d07f6144a1a00c0f6a1dc5c0e3202a4ba8f8250d7f57)
(k 7 11 0xd7fc1a0940c55f43f49eab12c4039281f7251f30fd57032095709b0dc303455f407f037557b503e29f627dabd898485ec0bf5ddd53a8507f577707dc947cc02cbf5f56c1f2e986230961a2afa096c458ee8f8c25a019360efe02e0fba773d217b6f5))
(k 7 11 0xf8fae0862079b7b00f3634484f40c8d4049b1a922660e3eea01ea562058420b357b02c0bc11947dd5c940d5f40c17eb44177b3d2100b362b8b89e237dd6ba8fc280317ead89d42975849d42976c475274031687e14eba20ff3a250fd429d6a5f40500c2c5d01838079d4296807751280a1283ce80a13851f2749d0d7f573f90f7))))))))))
(br 204
(br 152
(br 169
(br 84
(br 184
(k 6 10 0x13074bb0327034011d1fb0322f5270324e9f209cfad89f03144822d00c649d14130900232210668c7d108e8717510aec0c140655e8c750317)
(k 7 12 0x2009049413a88e751010428a0854419452708a0903108a2018ca980bb80c81d498e0488eab19037510c2b280a2ed0427450fdd9a049284b7203d240803192880bbca85305015040301405cf0b0109d147dc0102c141927194dfe7f10044ebe71e05816029f2028480b0113e024793f383094c649d3e40b009c4150c27478169f211a32273e09855b))
(br 108
(k 7 10 0x46e269f962a702c2f527532d04c23b0828c81969108130b03f4844f87e8b71e02a60634891c307ed86b6fa1089b0b8f19a029b0fd530d0dc1b85a68233f13f682307e8bfd4c42a6cb61621c90d0c25fe2fd07ec0b9232ea0c23a0206816321454c7414851309)
(br 68
(k 7 10 0x6405b08f8c3460985a1927210a63a0f89b4ebd8c923ba421a1368503dccb3aae3e0584f8f2b8cd184e0d2175019466763c3ed6215c2c4f93afeaae2da749d42b2c78cba80b27c020b4fbe55312c9f3192103)
(k 7 12 0x5d005c781707bceab8c8f81757a375028a9828c253011d090b71e4e87b80ccec7b2826a7e894a2022d858120cb3a1f62da9c78cf29362bcedd818122ac02131909d197d275a43413091f0142e0984d1828f2808a60fb0b04827da3f954c1f613a856929f2a3c9d42abb28c832c7f4841059bbb03a7))))
(br 174
(k 6 9 0x16078b84881859383d019d42c04956178eb6638420657dd40d944c0b8091c130858eea2386c8875004371d6db4006beea7d1089841238c885b40240c1f21130f9d)
(br 119
(k 6 12 0xb64708d331fb95b572263ad82863ad8fb810e4cea18a62ae7c761d83b3e0b03f3e067ee324f80319238d0ec9414044ddd8032bd217c147d09f0281ba80105215f9d77)
(br 109
(k 7 9 0x1602708370b0b6021285a18654ab7bb89a293e1bc4ddc13299d0436221b083aa600d2c760185d38a33b31c4d030b09de50fb0295b8f61298ec5801ca96dbc114947dc1d01ca861435b0101fede0c9840475779d5f05)
(br 179
(k 8 11 0x2300b8f17f8160557191f016058f0142eaf460fd84a78e3868cce37384a30b195f146c72f71084fcebbba470d1a7c1402d187c2c67247727c192893f482d0ffd3e322603ea2324e86032517738ccd9435a18cd6c2c0ccf80ca288aa24e9f433341d510f9d08a51270788a28a356c3ff250b1f719c7a6da2c23c903d3e9fb1a1168c231ee79284ab782c8c5fa307ff566717d142f71b87cfde7c6441067765b4e9ff89de55dc58451fb9c8ef3e3395510503)
(k 5 7 0x27c42ca1144c0a9f7108a263acf814cc198983cbb177165f330529))))))
(br 184
(br 68
(br 117
(k 7 11 0x1a018138cc795d543ec11c9d0a320ed0a325fe2b86b08138cb08325fe013850cc15dc655dd471394460222cc27ea6faa8adb8aa5883c340d27803c5cbd433b6aeea76b6d62060187b3b02e5ee2be465ef0c27cc65ec5ee17af6af8b7c8c0caf881a17c3613d21)
(br 173
(k 7 9 0x9c0467168a8136f0b44413249390823270de6b190508c0f887c908de6b1913a3002272fb918da056b134b78b111d0beaa755bea8464795c54028088f678829987d8a325c5ac42b6e0144e32508ae5f4489c1455d409b782682110331905272103)
(br 187
(k 6 9 0x1841f60d2a8e807c7919d22a01c649f010fb05105078a93e05038cba819220fb0b80ee202887ca2305fabf1d9f01011749fadf85c010515b73a40e038c41406d98a27a014321)
(k 7 10 0x4c0a035b82e218a84615a1938ab1fdcadb40695a188846111fa8c47743052117c27028022f1e3881a171580856dc02b78072728c14390143e44c8ca337c9d0c15c88561f222427600f34a3610042b6e218ae2b230db7e451101908a3610264615b701f2464316e1f22242763095d6e08822860f21912d))))
(br 117
(br 92
(br 54
(k 6 9 0x1340caa138cc5501231544b030fd5142e0183aaa0a2a09c3ec098149f017d14e021f6060464e4b0155c05d46407a380c5130809c20f03dc2a22203dd5dba14c4898ae1d0509)
(k 7 12 0x3a570916fca56490aeea323d89bca611f54e136df970c04dbd48031501e2a28a7c1e037e3a8b803151d464141509814255cdf3a8e5c354db80cbdb940cdf0e5ed55f400a0232ea02aa976190304abafea7b805ea1215b7c3a76f96e1d424bfea4075f40c69090d6517d551862a12c3f786036fca08c04144451d8280ba8caec11074320a0e53e405891309573fb))
(br 76
(k 7 14 0xb73e85ee2304b48576902e1a037d1915ffca01c221aae61db832fa2d4038b8cbe81a555b8132ff09618fd4f705c130289c642bb4877088981c19177d0d018d21200ddd13b4f2826aeaa098c22315794042a3498426dcfec17c41904efb4f282b6e0a80e85197d2c41944c25a40cc7703b289815a4655e443d00ed40fb04c0e0381be8c80981c64f4098c84b08c20fb558f)
(br 236
(k 6 9 0x2ff08df562055f47f2004647515026c2125fe21df09a7a1343401557de5002322c4640c19550320a0c898487713028320e5d8882ff61010d57)
(k 7 11 0x1a93043623d511592472ef8060906ab8c8ea2aaa4b526f2be80797d93fdec2ffa96107504da87e954010243c0784a6b081362ae3a843be24846aafa0ac349211aa8ee2905c1c0f90519575fd4f70c21088df4bf41545576fa1e8c21e42f63e8877c1eef81d0d2abef2803a6f18071904b4809073913dc152f900d0fd755f332bb81a1ed842415550f5791))))
(br 103
(br 84
(br 54
(k 5 8 0x99391cb1598115fb25878265d93d1b0826188eb54432381be81e0304eb60e095d)
(k 8 12 0x5103a9c1f209c1ccc121760e9f20f91982143093b0425d27290bbcf7b086842e2183c251c10d85ec7f5308c34f8630812bb525d82a110901f777e5b9f45d5c19e196c21a11f4422e1450ca91777c5d5747095fd4f73a400855441145430cc8aa1032fa61170483801b908505aa110f00e11131ab121e08b681551089140e03cd3e466020781c71110084a19d81e0443c0f42108b9d211038221e128e045aa266d293fb))
(k 7 11 0x4f317ad8808d1df4429ee1862abb7d03c8645ec7d025741e888744643be0480c210e80c550181f208b084c7ea7b8420d2a80c13093fb1b48615474061f22ae15c0c08e1e437b7d00c12ae9ee6f80609573fb0642a098f8b009be9e8268c0602bba23551422a06095d05c088790201132312adf451537cd26109b7a7))
(br 173
(br 54
(k 8 11 0xb7064134600a3352b707d82a197d0303c030507406a300c311de501041b73f0822701030aa1e051d230c4a30eaa875b582818c96e1d1441e060dedc2703452dceb4d81828a9aa09b568c6ac481839449ac1474262c370660a4e09802b58c93d18da0262c1427071d00e3209d502a652aaec05074703c0a048562c05099181ce4153543c6b5d82c480fb5d89866bb0527035f)
(br 75
(k 7 12 0x2b6e2b86669e50cd76657b038b024471c89c0e8413ae9bc22d50260589033136f08a38e419829381af8b715dd62c750480e84459870c1f1006ba1fa61a95f0c3b715c0e2c1181d083a2708b543dba86b5da9035f5fd4f702457030ae06b78b00c09b7a7022d50f0d64e156d187d601ca9aa4a81df806d55b131bdcd513356d4956b055f3fb00c10ba8245703a191)
(k 8 12 0x353851b72ec0e2c088eb54138c81af97e5b048134e064077e5b3540612be51875aa0889c215db7d8040e846a874071600efc275b04af84ed50e8222737d8040e857f53dc23042272a018741c4e6f809b7a90740628dbf28320f9018755e2ca3026dc150c83eed65103a70241e13b694604ea8d608dd8189af9fd80613b68062651adc074f2204c1341084443e4212709d161baf86e0f90cd3d18e53d8f61ce1be8babba95f04e3215a7033d)))
(br 89
(br 208
(k 6 10 0x64204e427f3be034061719405453b9fc9097e8155d01e2e150344477051390bd8217de50d20140e32fa06038457415b7a7)
(br 201
(k 7 11 0x270fb4ee5b717c840b815f4270aae82ee505c54136e3d8f6be4230e9c5515f28a1152849d7411ef97c857f53dc084fe45ffbe13cdbe436254c582321002918bd1d480a069c8240521974221f3bebe09f7cfab710f281f6613e84e155d056020902e054715b7a73fb2dc130b8020b460041215b708c1347160642f717a35f8f)
(k 8 12 0x1f4155d108e5038b2de9c28aac510f3e90a2ca37a7fac1c56188aca222be14ebe203e1be97e095d186bf6e007cabe420a8c3a70af96dc08af908fa72aa62c61beaa57c0cbed381afea7b962e5019ca4254801b7e58b05f161be805078184487942e81d480f96f055042207c93efaf84e1500417028adb8d203be81d39fd96e05407197d07d818028a81c584e07ec2f9a0a85c4d057d0ab05190fb035f8f)))
(k 8 13 0x93b714432062eadc9f0383ca20155d3dce505c0aae7f603c5405018f038b084210d00e3a1217d80215514f8320e108781d081e03c68eb6f9054021e67481d95442eb7c83ccca560c8ad34e908e687b4fb22cc3861743f4c35200c3c018d0cb34e539484038b83cd9544df3a95afea7b8518d1ffa7c3b28a7c041e144041451110e40232a8f49760e9981f63203ec74241cfecd500fb19071d27c26288281f60e0f038f5f))))))
(br 160
(br 194
(br 84
(br 147
(k 6 10 0xf1a01c022e5b885768a5a1548a4210872a7c3b73d18235959898e030113fc07e80d9c32020e80d347a370753)
(k 7 11 0x353c100914141505654d6224a838812b0380a8a02c14a415058a205b8604340599839d637084a766e10911103869507f47e2b62589a7a1f60c41205838e80e06a60286008810094f08209fb909c2089140eec66708a206020a0ac44091d6a896089edb8bee4b1e8015153031539104b7152dc370dd041cbb10868883a0e81f617111ff04481412b00e1a1d0b016d))
(br 68
(k 7 10 0x1f85cc7109380fd53108e527da9884040c172ec420a5d8849ca30e84fb531081809881f0eb7584340a9c827190585f2331c908380b6d19e664e638062a213901750ea0fb8f134720180ab87ae10089203392155)
(br 100
(k 7 13 0x7d1d4bfc0912c0c3eae5480b934258409533a97f8010b00455f5fd40198ec2a6753300c53e39e81a093aa58c27502c02fa3e0b83403ab8180487eab8bfc741b8342f1d4f0c4b07d8551f07c067afa019bd41d02b86061faa7ca1882e254050c3457030e1615884857b1032c4c27a9f658803392fd7521)
(k 7 12 0x3689c270fd5304ea7ca13d88e57d072278f6123c0d018270ec4fe411208278f015d80113d484f1f8e0142a8608805b4c30ac0e5f20f927e50b704bfaab857b72ff01529b7e593024b30b11e9a550104e1615154390301074270c13ba99aec138f80b15138188f0fb1d0544e1db7e53f98b0155120db8278f024ab4604834aa3e0302f860082c3cc0195b73f9a7))))
(br 173
(k 6 10 0x708e4bf082be62f96f16f9a310195022da039c9c28656368031503eaaa01c6809ce0812058226a8745f0f70582848e14b024741d0493e57c2d0e8580a181d016d5b)
(br 117
(k 8 12 0x145c2560454415156153d0cadc9dc256de0e41721a88880e829c947040b0739e51408895868720e6accc02d6c0b8343a72660a0cf6c173d1a5c6324ea2144724e560e2d8b79e2df583ec139fa8161a05ad02472059a412b71fe1541caa836b42f8203ed542e4a8eeb4866605ad9fb8320d17d84f90e828451927033042d4405a18d2da22d42d20eefccc9c22afcbf0baac1e67a4ee1392b01)
(br 201
(k 7 10 0x108baf838b76e008020095939892a288df2b1980a18480a5510cea5501004b60e4144e6609d94ac1c20807a41713e080200704ca4e5662a60e504a7218e4043900ca822b61460a2e8e49c1ccc0289cc403820b8216d1113fe022fc8b8e0b90988011f30708a1765b7272b3d)
(k 7 10 0x1440b10cda221a209888a0597d8da1e16cfc4da2db5a541d2fcb64e0b435101104a2452e4ac0b9390ccc4f909cccd5138c86646095b07004110049d4428838441390e3c0b4f917c24056c204a24e03820bea02a203dc88a09812b1fd)))))
(br 168
(br 178
(br 117
(k 7 11 0x706864a2c05d4aa64a8434bd408ee4343e40c8381e0a864040c612983ed5456855f41d8aa986d381abb04c1a421d80d3f7130112a230d153902113cf0142313b904c3ec10d0a9c018b1509)
(br 187
(k 7 12 0xc54e41c89c28c73553e4d5397501dad4f9074e5540b1453e427390301065762100b012883d3e4210a9caf8ea7d2a51ec20585446a78e05ae40f05d68722b923094daa3e82a0b5308c3ec0e9c34108b8025107818460182bbade03c0d8e16d51300f531d8b09)
(br 194
(k 7 11 0x49d42090b81c828720e02a8405d40394404010a9c8181f6170d01f6265c8dc143b15094b001cf2705dd79bf99c85c4c6b05b1c53be819ca64c495484140101803c90241fd395f21153d054160270f3710342c142adee04842118182826270b1bc578c0fe81fd3f70521022120d153931c420e73c0c1c90d087fa13879895091fd5f0153)
(k 7 10 0x9c5f6028a4ddf9450222904d5018902a0628afc2e1a1bae41c6202e6c018909e32842e0a844240687c862018f901e0e0b89c053e40acd85c2421048040d15395302b3608c845c51828222a720e48407c7273d3b))))
(br 202
(br 181
(k 6 11 0x2154047c5c8785401808ff187202e7a3e63917d817169887e95c04ec0acdaac17c839c801b7e8c806aa4fe680a38d513838c413a1822d58b0e4a34f9030129)
(br 151
(k 7 10 0xa48e0ee6c520720fc9934700b360beecdc2029ca092db80ba3872220f82cd8680e4be495042511cee6c090257dc092f9296f2053e3b0a74e095527c09610f5020f1daac7f96ec70a45f5303cd0ec0304949fb9023b2501)
(k 7 11 0xe44a178aaca51c2f941012d6bb9b156522fc2f56760ef34090bb7ea3833dfdd7cc3e6760192dc89fcd1fb8c43e69b0fe68f915ceee417ab09d3e8edfa09e9c124bc60201ca98192dd83a2101c0f70914eec1ca99092cd85f3072ac07256b4728c1d530ec7c1d8c8a61f55471bd9e3b0ef8c3b5f5250105)))
(br 214
(k 8 12 0x624a42907ee7629018104ea220804ec13a880f0ea8808f84e520e3883189e307202170045443273b3844e458898b094f84f8cc489e9c15709c808f802153542a72430042a4e528a289bd0a4f954567089d44042927c811da7dbf46fd55010fd47a14b8c41396f0687237e7a04030ecf80958a84f8ec9f2e2021c80d5f64b885f64b8b7eaa8be429933543a270b41a1d0b5100c1707d97c8241d9f2b0747)
(k 8 11 0x1128129028a30529819011f14a281a37eb34aa4f9580a383f54fa38470109f01470f3552fc0aefc7fc2b0f3470d0a60054d7d41e64a0694e063e034122607c36b49f118235f269e81a382811c3fabe06020a48eaa090a44f80a381879a281040c3b36a611c94bf05f18f03539ba70a67b9b14cf64a2bac616840e4a28fce138e41cbf98451c957c648ad1c290536fd17cafa3f383e14e85928e299b1ff07bb))))
(br 176
(br 178
(k 7 10 0x176016f1bcc49c440a5bc2933064232d0bdc938382208808e3270857622620086497f3cc844434488028f3cf0b939762111076d0540a8f87f712262fdc63e4e224542513090dc2d130ee262e44ce3513d1b938391a4131c3e26108897248a08b33f712cbebc623362083f73121a3585a8b1f00dcf1f1471f2068773c95b4450798777e0647c3d2dcf27010b)
(br 208
(br 157
(k 8 10 0x611d40d5b9d67c4bcc32aeda43f06865d5ec3709cf41119c7a4e6272854421aa60f554850642aaa34868f90a5d988a61b8e06e5a30c4cf42c3f51e8adbd3842109e81621085d41ce5552ec3d21310d2571f14f1c77210da10c41a5d81a33b6c9c840d1539011210d5b842eb6613aad02ee0551c6f2098e61db858996e068596e2a1fdc5c1a422231d4ceab72ac777f711cdeab5f303e42edb3921273dc9)
(k 7 10 0x58084441702470d00f3c96153dba181309edc1307b3d2127314304c370d67b0a0cb4e7b6e4e168a0cc448e0cc333b0d6def0a8e1986519b7b9dc649c4ccf1b837134f5bdc5177270b07))
(br 214
(k 8 12 0x289ffa7c514f848de1a4084ea29fb747430537e161c7121d938581513db88e018f47c041d8988e292731434502f02bf1041307d81a2f0228c410f9130c49efcec1304edd0a0986881694f808f882272917f6e0e87c34521083e1dbf85476d0166e058fe8498993956da393b09f6d01002164e2adb43327131f04527132909c375be3cd0a6a9d8bfad6788a524e2610a2632018b86f7011d9f4707)
(k 6 9 0x604945206a3b68298104210afa1a38108983e2a860b450541d31086dc649086b6809c95142c3107c35b4470584e47368f9a6c679382ca16d2507bb1ff))))
(br 178
(br 161
(k 5 10 0xb8557d2ed6af863163a0042c036b42a5a8206d51541503036b4558b1550a0dc91f)
(br 165
(k 6 9 0x4e5226b7467afca4fec4c030a8061f055bc4c2400c14a4bf11c0f3296b1385146d6066ab163e37b86e191ee787ee5f606025c80b5a14c8c0c0944c84299681af8531f14c0c1321c90d)
(k 7 11 0x29192a808341547c040f809488e010bc2b6946156b47c1f1a40aa7ebe9e8228c9e8329e2353032ec1f091883a1481819cf1d8f80c5801849280208c849476a6518215d92819e8d5010048403bb1994af842228ec460ec3e47242e2068a81a660a68c5f60eb5429030fd47f3c1f3b01c905)))
(br 174
(k 6 10 0x290f80fcf84b22261600213475f85d94130b8439322238a4755be4adb684b1eaf83ea3c0e9c3cc01dd8660190e4c885207d840175c95b05)
(br 170
(k 5 7 0x1da7ca2032a6d002520ec3b550763ea2032a9105)
(k 8 13 0x2da2d8582f10345814c78183f163fe08b1652b629866007567a1793220a01e510944edd14254941419242d6268742c16dc0068a324e255ac14c4a407cc4b1f16c90be61f34703b7f905255f0513b1aca5140ed3ebedfa70e68c43ff0f9a8a3b287ee23a88a24a51a7c1f095b84a290f9a7c0d140ed7c643b3103b1f322cfec7d444529f3c7f3511d9282ca80c9440c292398c78536e22cc31e1493e6df24029481d2f5475f5b0143)))))))))
(br 108
(br 176
(br 220
(br 194
(k 7 9 0x2e471b84020e4e0bcecbb1088b69c214f84e42988b68bb008fd9728a039723b0153271f716e61a900262004c49d4d0cab03413139ef18eab7371b42627b301eb9e830db9e0bd41e0cffc6dc1010b)
(k 8 11 0x16c0b02c420a84b783ee620101a1305c881eeb60eea035bcc10101f69c15d871c119a6d4c1c10e08e233535f03ee13839d80209cec1c7c0747753fd04c29238a88e530ec8f7e1a419063fa14c24ea3e219d8766d057a46929a1a380822939d8a48e6211cbfad14cddc4239d82742148490647bf3311f165f3482627750cc760b535b07650eae2009bd7e1fe05816eb220588e121d87f4e90587fa2b28230483922290b5bb7))
(br 212
(k 7 12 0xd253c1066a72229f78381a74827de621095ad20e8ec16a60eca1881cb603f786b909022788a46fc6a60ecabe07c2c0b6f1b413ef310161a1825b32c88591c4cbf02c33225b2707751d4072441e8adf84e0e16ca2442d6c0583f7db8470fead8272211c191fd5b07ba217984ef6d261026160989c65d645b416db4754713ef85)
(br 228
(br 194
(k 7 10 0x1893b2859db8049c2c5b86e01270b005e1db94d950cbc2da449c1ffad84eca910b070b7109d6fc2700a9b28197504e620d539100bb78b2dd7ca60370c46008cbaadb691e612985e011894e213089a19c3061d44c53016def)
(k 8 13 0xfcea65b017af3a980f783ee77989de0219bbc1155a0c1d87abfcad936110989e441dd40b0840b531d8ea3e06d8f53e7ef010409394b687dc01ef310ec16c1ad9a26935cd502c044f1e418e4da059387ea9f383b011c9983b2802efc021e74e750823ee0a6fc2c25e1b44be618171f4fceca0c2861867b4e613a85df8ea0f2205804090583ad80907017ce4539c24835b01efb709c14ad827220e2d81ee8adc139eb4d387ec975916d0015b6def85))
(br 194
(k 7 10 0x1761931272dcea5302d6edee6e01ada2210416da20a3898a6b727b3034da2739184a7c20b792a730cb6ef5fb710992ea07995ab967e080e0b5b0bf1e2283b9f922283b9e9ebdec20589c0b233043ee76833bd825b33d5a3765075301)
(k 8 14 0x3441890e48bcc169388e11c744e0b0703005421200700eef2bff8820bc310c8434e731530f59a8b0bcda40704e3ee0705cf8a9c79ce23b8bbcb611c542608edea61a108ef0308c5a1aa60223f3456c7985237e35307655f1b42314c5413096f02627653bdc4c4650277404868134b193b138381fe5b33c13ad1b83e2a2765017500222f388ae3de034042305856fc1380854151b85a28be12ca098246f151dede1722048be7787f89c04270b5bb7)))))
(br 160
(br 194
(br 220
(k 7 11 0x2704ebee922484e06723e9840504ba8761d0589d4c1c0bfe3c1faa6a71853d41141c9c10a28046672be7e21141c7cc0b01d9b0b2f0880e088cc761d3905016bb4505e72024f1600509d7ec05865461a90445e0f53ec1fa5f015343)
(br 236
(k 7 9 0x60738504111d906541b979760b1100b685eb70bc1c05838a606024e0669eac210a86c42ff72a985e3319206021ea00c0413d2720c41afa03405094fb610e2094fb007861faa60823ea1601b743)
(k 8 15 0x714d04024e29a187629a0cd88a411041b8fa468bc54dff504bd40509070376d21a08886b08904165ea0f904948031fd0077fd0b2f501c86120273862013f102f17f76f20bf9ce0dd042db4178a086e013b9b052820a46ea60ed654812a6865e3ea09d440582cd8160597a824040f9818760b13a481253072f0f512427030241c7501d853d4490020501c7c8241f3c753700e8202cbd406b41116ca682014371)))
(br 114
(k 6 8 0x862d0f88bdee21c4070f7efe700b291ff0837e2090c0495070f79b1c2127787d42c708482c2fdb8416c2027f6148120e6682d0b61010f75b)
(br 94
(k 7 10 0x20c16fe305fdde5b16c25bcc14d98936333843fe0ffc59c9425341066feef0300c296ff00c3dd6c04117bdc46a9d8417f384edc4709dca8c9212ac05710b1ff9b01a3e661980433008fa8053b20b89561f8ddc2a60c8fbbc41290f75b07)
(br 84
(k 6 8 0x1de02c120e3f80ad88603ad8865b3b0bf20efe0441c072d90c07bdc443038023fa039d8a69560948ff82283805c43b20c0b017f3303fa29778081f5613e812651af1a491f553075b0f7)
(k 7 11 0x62e239d4d16008e753076ff07bcd8530d00c045307330320307016a6610d092a620c727f60e41c3dd84256c0056c9c058cd4c5328b34040c3841ccd0153091f415047ba288e9041c41d59fc432d8085a9868015309f0453ef3109c01ef73802410ffe081a01039980b011a4123e94cfec530f7075b8f65)))))
(br 168
(br 220
(k 7 12 0xa78201f9c10a184223aac02a60e3fd9560af82e435563fd07710627218a485f91feb883caba8de20ae4db80204e62020e1fdbc53e72f2e418dcd79e080e0081ebcc039fbdfa3827070ea3202314565)
(br 212
(k 8 12 0x17c1c950a16e09849297851208ea1dbda3b88a13dbe8f6c97520c0685a3a99283b28156f188820ab78c5d45d9c414956e184420351c822f535f5b842035c3a212ea0f2a28802d1f9c32a3b8e7808f3a88be9538a38483842718504d0657f5edd4096122c5f17b5325ef14c0a9cb28650d1881c89b283af81621378c4104ffa3e63fd7104e72ca0eea10814b30b1ae421382c372f1cba838c4050984928d17d3084202b881339657585c1)
(br 236
(k 8 11 0xf1f9a61144868b53116dfbc02546dc18a2be84303a88c54d9433d448a473a88e3921dbf7801ef10d1c1fb004755153048387249209aa27074565710be0e0054c121d47ec0105a98241d94cf2dcc2213a82861b0d3b9475308396166afc784847af9f8a2c10804c50d4fbc94238473fd75710d16bafa981628808c4131383b8b28b3050ea268e14c049c298140413093925c1)
(k 8 11 0x4a12b2801e0c533aa3bd92f780e005d44a3e72a14402bb145979c18a08a53608e3e27f5f3a80ca8470900884248580127132184261be85e8f04a983b281ebe94c1eecb7108477b7501386c211c6b1d808028386a7de4a7e200143002a6fe0e01dfd14008a8427d10d4c1d1d9403f180efe2096e86074701496544528a0c8e1088eea3e611414229267802fe00a389823d7f3442611f30716ec201d1c65015343ef71))))
(br 174
(k 7 10 0x1f4c213d4bc4eeab63681c115d44fbc3ac7f8ea6eb6e2085040f2342cbc072718405e8b25d44e44045751371ef0fa613a9781448ba2253f17513910f7084078b6165e03938f880b7d01226c34602cfc2345eb6161a05eb6164e047a2c991027bca9086841382308120385a680dd1235b137593)
(br 169
(k 7 12 0x4e08421dc0c1d068f881a3047fce207c6168c13bee86c0a98e2c18f65122c1270864f0202d868c2082c166c2101ee024d859ae42a606305f410b7aa3d4c34218284c24941381427029fdad8a313ef187045314cd16b90e0c9af853930131785c9ad845137100b1d8ffb8bb8128142c8322058ffcd8b908d05c4273784e7608ed40683261080d0c829d84219271ffc175)
(k 7 10 0x3a828653309a52b6c11304c19898589e2eb3bc3dc1ff43052526c4887fdd5dc08dd414105d64c3f04609dd94ef49af9820b1c7bc1ff77756f04113ef0cc21a9908292677c19de432f1d4530ffadcd8592868132db2853ef2504b1637fadba8ca00fbc8614fbc3dc94218484253035f02c5b0516fbdd5c43bb282f02a192805c1751ff01))))))
(br 212
(br 84
(br 152
(br 169
(k 7 10 0xc828414e96c8c9c57173053ad1047236727c654c9f11b087b298c82c7bbb7d1d0411f7779296a4fc104ef63db9684126082ce90817ba8c9de17ad858d16bba9a24b0ca98489d57182af5fe0832bd25b1bc83821343e342093949a0b3ba3760823eeef250a483379073f04197468412059d2103)
(k 8 12 0x20c524ff78661e07eef6d772908d7213949ba37617a0c52660a748210a40c17040df83d22626806a65d052503c2637a0dda2fb5185212d9c9a236f418182ce8481302f77bc1f733c0bde0fbadc18666a80a558581929780a0f2ef54531d0140f02e790e083305033410f06606c90583176729fb806660a018797827f46ec0c43df3a1a09cc17796c4e8c779944c84752d875219d0421f82689a2ea21ef0385))
(br 184
(br 166
(k 7 11 0x843a0a84c1ca09086b13a30209fe87a3814748c04856dc050985c867c5ba8c2442225d826074484ea89ae11c855f5cf9c212098920a73a21767209d1cd2ec25848e1094f80a1339bbd10fb06425eb84ba99207eb824a5848894b39d12103)
(br 194
(k 8 13 0x2709818e401b5a684f66e1073d20e49c8233072cc44032680672b37094e48419a9782652e903852070884c35beaeface90888e0307e34d1b82366e12d0d6ca892e8fa4481974e46b81974dc72a25ac225db3708833520c221a0920c0c036a844e32db583a6a58209080b46460168c5fb2793be9747b17c41a814bc27292e4820f86fa08c3eea40c0b826fe6bf610da80e8e03113d)
(br 68
(k 7 10 0x5b0b822bf0b82bb702e56427a760b81a17350a8560708d3e26172106639232cc330f112ccaa079f1d6a811e8d6832ea210643ec0d1c0513846d60989dbc151088b54350d432ea014cc05139a87d89219210329)
(br 236
(k 8 13 0x17f5a2ca1043ccc4d1b82607b301ce41a8187eb80e038b0d4ac2f7054443503939aa289ae8c4c0784d3fca21bc4eec75898d5ac0cbf07d96cd5071bc221254b5c09f183c0509ddb840fa20696520bc0e113f145807172fb04c0a1708da93c112b1a21e1ad97a45d2a40e2c1d9a95a38a3191b89c12d7f4be3520281d77a206527a3acb91d838444c156d1063b2f04c4e5208efa2e0e6a1aaec199f8d0866b60d5f4422e019be4b11090f2d)
(br 250
(k 7 11 0x1c5e1105cbec9e2b056121a8720a4f8989f21e065083817212e80cf0dedf5520b94e4da1d1033d4702e0957709421abe8186d5d2b00f4210adc5c12760445607a101c2612108ba3969aa1d0329fe4d68818b601d0824b4270440cf42ddb822125491a02c4812055dd1034b29)
(k 7 11 0xb8ff93c112b1aa1e04889aa0e7481c1e0605c1c12765a5085cbb09056120e7a4371c828821e064a82eca0e960aedcba12d43a2a9729a21970df5ec0cf51c6a8c80c13511c207765b824065a0889c4103e226de11033d045aa04ae868a49778cd11f1084bbae44934baea11034b29))))))
(br 176
(k 7 14 0x2f09c1d94271f709f040fb80911c16f304c4088eb541d4c0fb98a14c11982dae45c247f41bb2b04b75be3072d1943505ad81b89c26ca5ec10fbb789a139e98a14d516c9c1ca4042108ab7e0f480898e09a85bb76d03fd3b27ccd94855b07471722e5c9784c4f8b842019b89c28392f2ac8eb91713e033d00cdc4c47e107ef)
(br 168
(br 194
(br 197
(k 7 10 0xf4a61040c15208fe23fd471102abf20abf8b7ca826098386f2f208a64b8315650652f5f909d444a995fc45d995fc59ea7e25d8557e5047dc2984aec358284626b30fc4f48435c0c340310848ae089e20a88444050991842bb03ef)
(k 7 11 0x17de54b71080fbc018a89c26ca3bcc427293bc4c0d01c740ba3125063ac1f65e0e07c69a1445c0f9539460ab782cbc0c77db8f6421f69c53109781f58164729c1507d9781f19e81504db8ae3d258ae3f145b5d4c0cdc1707dc31c14f905c111309b300f7609e1))
(br 166
(k 7 10 0x5e1183207040b84c06120190a880597d58174f905a88d54f9025763a0b470e1cfab0e544650ec9f2dfe8ee205d1c832a0a2ca2e09844e7041c0284c8c050bb5826179f177a22feba8e5d1210385)
(k 7 10 0x4c0b3ee0b09c2e42038bedc3d082c1071d53051208fbb04c50a288a13854eae0c28b2a55822e0e5a01389bf00e55bc32c48df2a5e1f704fce13ca83949aa03d3e4233903256dc4a948039505704e5bd0a0bc476ca03e27f63841e3aa6cbce00f1f15581cfd89fc30285f24029040c0f1d53950747)))
(br 160
(k 7 9 0x12725200339296f0a4c70417607ce5e02ea20ba0f389f2392e42212b60fde138033d110e16f39290a4760e415bc16084161a0911c100e6e0393842559a8b87603cf5c035f96f392f0445b859b80719108545c1bb84bc9c01835c2421340eecb715394125)
(k 7 10 0x2d8b65232847028feadc28231087826160291c050fdc4ca5bc0e80c3c132931013090b2ec4b0d442a7ae00cf47cc1494238265b291fd0d4961704d501823b701c5837e702754e10481eb90635a7c6b135a376065e620b874050304c2e3a81afc93e035b85ef))))))
(br 92
(br 184
(br 166
(k 7 9 0x550ca05155d8181ee20c3dcfe5d207cfe4deb12120c854349847461a30c2ae3e125fe0397b570335c3ec2d4742406d3ca04c5c2b9b80c5489354bfce97b1c3460f897aab9ae571aa1db5c3e509b7)
(br 194
(k 7 12 0x1a81bebdb7c335715c3dc0d726dc19a6ab8521115c060e2a974143dcfe408c08d608c096e2b86332d4d409db42652110276a570707c143dcbfc5d03ecfa06044122a418bcd6df94055b426521e8723d1f0589037551886e063207c4c245b81f6064e0e47cb73e81899a8bf02ae86e090bdb96e750315e9)
(br 68
(k 5 7 0x9606197503eea5fee505c2614987d217151120983fa51c1d3a45b89032935b7)
(br 236
(k 7 13 0x1d22e079adb82baa8268c3a02576aee50305eae509b72dd2ca41adb95268aa587ca060880509b7c49046ff59ac1539272917435b73b3d0ba57032a80357092d3443357035b7d10255c3dc555b9761399ab84a9d8cca40509838443dcfe40d4661f062a586fa19ab94c48120983cd7a4350a205a96880aae1cb08497f83843ecdb69aff091f55435b7e51f)
(k 7 11 0xf74819d25d01e05e503024ba767a2e8ae065a0e8136e07c496ae344d297ca06520781c330501f06024ec6652358ae660e1ea038ae0a1ee02c483209e91f1d2e50305df281a39e8e9032d012221983dc5fe0cf283833d23e04825abb7a8d2468e5ef940c09b7299fb)))))
(br 168
(k 8 13 0x778380e80d4cfa0e6098b280b030d4c41d092507c0a594372503572eba83a0a464126230502651904837c10b00ce11f156f07460b5994640bfd4c74243d1b8583aa8224a6fc02624a4bc0e1a20e7f6894702c122a46e3d3505978a764e1967aea912d5c549594007937e072828e0312d5c9456541c87c9605f0c3505d49e928fb857090ae120e0ae261209858b3d73095cb3c31525efb7)
(k 7 10 0x64a0968c3e5fe0955dcaaa0120fca03a53cab69b07c05d49e8ae1ea0a86e160f52ff0bc110966e3d2f0f5e525b71de01d6c03f7abb7adb83d0f86ab6efb70f51de0a40d941c620fbbdbeaa07982f04e1b28071f0d41652b602c1fbedf94ac0f8c5d40f8281e01f79881e8dc2c0a9c82e0b7aa817e2a52ca14ad9a81205852411525efb789)))
(br 76
(br 114
(k 7 11 0x9b1fc494215b40f22ef03e349ec88856fb4f7f28039b42e4485ef2f32b04c2a35048125fe0f885696348f8ffe5f902ad2567bcb3a0d64435650d6745f96b8afbe244f707dd3a7f60aa553b92274d416152503ec0961efe9)
(br 104
(k 7 10 0x4dbcf7fa44e87b8263bca79ee779fc81c49ba14eec0fa55c1a40c7c4195fec2b5f1033d0060703eede9d0395b48ff2807818a62782ef0415303038fb8c20fb00bd70353e90d218a2416a6060a94c1f602dbd0a07691f2b2f3)
(k 8 13 0x7cba3954c0c0410307c1e50348f8076903659fb00769032f32b18201df8687d030702b81a99f4346205f15703533e83b283209069742ba987afa064bd2f602627191f1880af95a4193dbe8f8686117069e51f2ebd848e95d0f7cad274be81ce82f302616fa7a0b83bcbcc6584176907b191313a322efa7a0bcd842b8b8ada4088987f19177d0d1f1120c9798029ec89fc35e887abe3dfcad232b04c18924674e57f7d0385)))
(br 168
(br 184
(k 6 10 0x572ff728522d0f8067af63977c09a0776357d7b0965201824b55d3dc00cc296aee51f884b0fa6b84213d7b252ec4217c4cadd217bc9)
(k 7 12 0xe0c41a038c4e7059404c0ade310123e5701eca420f2a024e5a2c915c65d121c17507c093107f457c929b792a7295c7f59253075501e10bf97673830a0820e17457035fd6497b28bb052ec425f2a10b947dc32ab843921fcbb109ce4f28f984b54b7c09570bfd85d4fc400cbc3cc1ca38720e01974427d2f6502ee33d7081afe5d8840d1539c17b25))
(br 184
(k 7 12 0xfa0bf57e55c1f149a203a177c428fabc890afe0384494d10277c074a894050799ab9fd9fc85701495ec02dd8842d0fab8aa4a10842bb19ab9fd9fc87a82bca96c132116dac2a2d999fd81e089e8223e0881c9435184256c3dcbfc1f012961f084f77c0f90192cfe1a4aaf62b1f5707f2067f00e110d2a8f88535109ebe81f621c9e5)
(k 7 11 0xa0841e1a0943d5ca0f82108c1213f918243cb0a1fc8072ff9b0bfd6ce5551047d1f30caae0682409072ff7f10212f0882c3475090244217858387a928fb80e554283d401d967ec1f6f9a5544785e52b))))))
(br 220
(br 84
(br 184
(br 173
(br 99
(k 7 9 0x1dbc01455bce4a3015be2444976662616e24bbe735224660a4e138540ff75828154ff1fa81555c233934572696815351f101415358fbb832a4ae04827422252c157f465014cdce7f628c32ea098d43ef240f3328ca02e0be8e10ff19ba83305098d43ecd12fd53424a6bd9a24dd7bb8f6b)
(k 7 11 0x1247c4ce24919382227d41f2ce3716cb49edc0d63c03b58c8282203ec12320263c3e5ac4c65014cc8fe709b1e1f116be8322d230d626224f460160c2a8262ce402afb84fce3688ad82256015ac1c748b0156c56269463e226738ece76b07d5))
(br 187
(br 68
(k 7 10 0x6a5610a19aa1d0191a5da6977ba10bbbde78560e80d0c1d018fd85610a19ddeefc030762c352b07432210640d0c3ec0ec580c03131d6ffa3fd074cc1c1be41e6cf6e0301f3be42860a5b8050787d818072197d8ea9fe0fb2117)
(br 75
(k 8 12 0x38fc4863beb838a1808861303bb8c88d38a1ba734070b833037b1950cd44fb03e21fa61a9043013b8c9d243cd05da96fa19a952df00cbaea56bfa9ee00108a18481d74130e4141e0084c1e3e20281c1eba071e006660a0983c5c0981c24070513fc332fb17d70261f6198283235178b1be0a548b8e2010f306a195fd0843f43ed0c079b04ca7fa0845cccacfec17da050c220cc14561343ecca87065ca0c333ff0660b1e6270725)
(k 7 9 0x6687060f0644a8f03c477ef61590c0f4220d0c262180c3ccf070903c5c54c58229f2b2a5be860a87b50a193ae80ba789be864e9f05cf6464217c5f4159fde88a711d094efa08d7c466a460beaec55d682605190fb8f033d)))
(br 194
(br 89
(k 6 10 0x2605c320f9430502f43038720a07720726a5e33c7602860508bce0b814cc2f0b9d839381ff8ed03be8b518421f68672b2c55216d11)
(k 7 11 0x45098881d122d81e0c0b7066a5e0bced720e1088b68ca0bdf45c80b0ad88a7085e02f6a10345180b084efa181d82827811da1808b93906a726d384020d04a19d9780d00825028606b68887feb91d9723b392e422da02938380e1c81cd41100872011570a186603ed0c7f7ca1cc48013b0ecbec3b199ca680721b88761ee018d05834b))
(br 103
(k 8 10 0x1ce5b116d002d6d539cb6222283c0f7286027d25ca1808bcd50f890444339cbcbf2d88b6887022d97742198b839385b1b41c3143010668656008c42b2d938434ff0252454d401978866867383dc66b61f0603813e93543e2477178262209808d5130727031273505c335b0f8301c2ba106a5eb65b8845db41a838c446878040700d1b09420885425744fb6f9089ee0b9be127f63843e4e12f9c9b7433b)
(k 5 8 0x5415aa81c9c370bdb82604c7c67c171105c9c84132844d05271a20148ea4fed928f17a3)))))
(br 176
(br 194
(k 7 10 0x1822209dbc2303dc1f7961503ec8445b4d50bc02156f03fc445b88445b414c7f4444b0031e2a6de2999938fb8b7df0354c418a89c1d97f0b299e8305424a9b705e6d9ff418682611009887da181a2ac9c111b44cc127e33d13fc7ea0d0876e038185eba966e21886261113d984e6d4180e53b69ff8de17938065d89c1010b)
(br 173
(k 5 8 0x194b60887f9aa0306e161f75503ee1fe5bb76f09c08adf1988de3307)
(br 187
(k 6 11 0x44fec0a87c8e726dc068120d13770c1130ac4f48260d5ba1b7817da05bc7637b6bb8d5378aa7fa43243fdfe56e02574274084e76830767c7c5950c0403fc44d486621d93e665b07)
(k 7 10 0x7b92d829938399805a0cd6ca0312558445b538b689090116c1c7f42ddb8226210cbc41848fbb0404091996c1c2704c3ec176100e260393ae81f6c100e2627652102f891b43fc3ec0105c4c1727650440eb76e7a30624073301d6c3d92cd6022b5ec834b358383ad50d65533b))))
(br 168
(br 187
(k 7 12 0x77254e36e2184c95290763f7953904dc5bc358fc432c59788ca2632a18129f1f3890249f390b90c0f4f81f3826390071fef647f8f990dc49f326dc1fba18e86f2fb07a0c199f03950108aca38cdfa06b8a984ed514c76ef9c13a7c843f9aad3e44e060f880b92531d9507)
(k 7 10 0x892f229888a255cf07560e1ac86e21180e544314c1f9c0a8190e2404076091444c7c8458940a7c91212023fa2288a6222aac1c4a88b9c86020728a0e2185c0403a2b041703f50c04844502e3e68b03f50c06dcf4609e9dc023041c652a808ea99d8e117855bc43011aa72270708a620ab7806131150c04131383ca813bf026de3110c04bc0a36b274301458929))
(br 160
(k 7 12 0x298804ec5205c86020485c1c218080a27073b331bc22044de5e3780e2202da608625e01114b91d80802660e4e00baf725f76a85fce0a82903d76f2347a5d8ccfc44901c0f5c0aaec0c011d8b113901452088a60e660a89c6f83ecf4a60a8a6a8744e0e89c1c3d3b0de3ff1153e6043ff070f4ec7c4370ee340d3ff03ec3753050b35417019e80a0d53cf014325)
(br 178
(k 7 11 0x148e176720a1087ee1226520583c7602c1eb6078b9aa260583c0d1c3506a06260bed1a06d55b290103a1e00d1c14008280626526200cd40097888a09130b174370d4e40c14c0cba6b16389f88033d1f30525)
(k 8 13 0xb68e310720a4b0616c2c5d02c4a060a0200602721140c4c139883a037380ad948049c8163782cd5109d86872e109252f00a4a649bc22d192db8359e82989485e05a282f0c5140a7a02a99d80e8586b3f71f12f0a36b274533c0f30b05290fdc21254d4fecbe64a8310fb0f37117cc093fbb717f59227cd56dfe470e680b7f31d9a8c95f30f99fbb2a39bea31140a09d16573c45029d9280a18470d01943476f0523f7190e4871a550177))))))
(br 100
(br 168
(k 8 15 0xe70ac573e8842e88655ce7a0e0135f317cca88bd62b53090560e3f97b043515a386845609d8a4c4038079ded940c82f96507cd4bfc0cb2ab9be5705c1ba2c92195750af2a3e8072d574f71f40096ab8fe8ba750068eaf920238b1f01c74bfd4d54239d8e4ee10c8323b29db7e843d60aa8b2d5701c2781418ae37c84f4ec1aa58427a8e0e40ca4490c8faaa3ebfa9ee3ab94ae2187a777b21c99d)
(br 184
(br 60
(k 7 10 0x40c0868e061f621c90841a2b8840d2c219082415c043ecfa21037f035277d12c35275d0f6431f1213d0fc32172d432126895c425a925f40c01eb55ced1e909a408805341fa26bdbe8687b6937c1c8a805ffc0f75b7d551f)
(br 48
(k 7 13 0x72ea068c7ac0390c0f0241c86765a0252c7a8e02844eb07219dc7c550494a7b812084ecf4088983101430743cb4048e884a415048966b06b288642bb1f3fb08d7601f13d077b2190e48da07eec660a01c02ca0090a19288b2d90dbf401044329d8396906111941c7c199f88653b19c594a7b8751f22cb6539220c831d9c828aa0d6d0240fb0050611df0d43250f7)
(k 7 10 0x87be1d41a1fa12dfd6a47f2d8963d432fd7d17e461431d40716ae176fb5210bd8c39203a03b52d0bfa617b07e8f85a908243f52cbb10e4ab83d8aaedf405fa7a87be1ebd9082910c952c8b21968060c84842430d1f576f50f5)))
(k 7 10 0x9b136c175042163e8841c07c10bc210743250f500f8201f0536f603dc5b0b03cd821049788303010841d0c97943d908aa0c824424aae1481c4701dac2383a588e1a1ea00f23be657b1b4861e8dcc1010b08612071be866d1b41d3ec3dc941f1777c1f6955e52b)))
(br 192
(br 114
(br 173
(k 7 10 0xcacb3b4d4d59f909c56431fb054472b2194623130903cc1f7505f99b12ba83cce52a0a029ddd20f80cd40b1a958cacb728d50c3ec1d1180a1211bca7f65f30166c189fd97cd0c0446978581182df89b051d355b)
(k 7 10 0x29dc8a4e978276d179589e651df89c04178590601050150117a18142b0b3d2500c16539384a01808561ace8940fb01271dc5601bf4b19401351dc4a3bceafb81f65b0d4567490c05949c3f501dfe4a384a01424130b0ee9b0f15bf0261203ccca1e2a079ace87702f282a6a708540f054f307e46e528c0b2f509bf06a9fee527011f))
(br 104
(k 7 12 0xb028ee5300cf40af48261672828f8178185806264d8294b785e1482988060de8c067a16cd6610bc414744703530a63a032d0265ba30c27d5b1d0a71e57032907629a6abe5ac0f368553fc8f3f516c5747918258457074aefee3f50e4ec147c040168c067a7483cb447f49dc7d29e3c7557051f00c37354fc0fb0303ec9cc9094332f9079c7829c81e4782ad83e0313299d)
(br 94
(k 6 9 0x2515c058f290014b470963e20166d344b232911c6b029480a02cea5ab818026103202461197f8176d82f1051901571f01f60642d4c12a5833191f05015d)
(k 7 11 0xd400a98485d81a9988520e87c2903010865262668165628d14d4293340b2b07cd40424228bc1d012d238130310c74a4c5963c5702c0a1fa1142c0b1e027450280a187204e8a860501353115c0b02c784928522d04e05a33d0058f168e8ae3485ea19618f1f09344bb5714e3572aedf4bb570fd04a18a7c050c1f0051fa44b0f03c2dbe83ecd4a41f334fa0fb29058f039d))))
(br 168
(br 184
(k 7 11 0x2285c120485180a1805a339139e9d83a1c93875065f53dd9207f82601dd0e49e3e3c4099a86405cd4e4041276078d4049d80817028a824e4fec7c5b84e06098f0abca359f117cdca354f51d465b7c9471ac011a8e5011abde78152f1098e6fc1db589d14270e87d8761d0929)
(k 7 10 0x382b8f08f5303070485262ca0a33b2597f80f7035795750a429f3a6c1d06412af2a0e02a3fba04c642a764d85b782397881c73ce9b39453579501550cbce024a66c6f1045029180802bf15c995b7))
(br 184
(br 60
(br 228
(k 6 9 0x4e5d0223e8fd8149c07d816dd2c94038ae0a9eec908c3e21543c763c029c87ea0501251f006d20f8f4028ec7be81d6a9b44e762d8160edca40c81f602bb0300fba1d097f)
(br 264
(k 7 11 0x474c42b8f8fe1c9fc3ec742403c033639418f8725dc186619828d49ca4a912c3ed768e03c0eca7380bf8181de49fb8111380a3a521f8d01c8e80855b4111300414941d1383b7216d2e0c373b35b7)
(br 216
(k 7 11 0xfc2e272e807dc7db8225b939e9288f6907dadc693e8274d1187c6dcba7a2a6df251c03ec9c0c478487b0c4163df4030fb1d01f6960187f9aa763381f63e24e258120fb044163c0fbc91db7290274d0f881e3a3dab818b5695d848ae0fb01ef66b0ec15f5541f102b010a8d4fd5344657b71f)
(k 7 9 0xb815921181e3b1e7393e4091d004220727e305c0a02474b74b8f2df251c0187f80fb0339edc9c0520c35649c87d8e94826112e506114f907f8da1c828e81a8798fd9768a2e5062a330535cb701c787d939286b1ce328d1280aec0c1d097f))))
(br 48
(br 228
(k 7 11 0x2407088ca430100b06196e5ce0e11e31f012054f700e0c808247c4b029ec796e75c93b20d36048153dcb7015d724309ac2419ba9060e57cced6c163ca43684ca422228242e0e30a18830f50892c7a0ec047c1494097f)
(k 7 11 0x3adecd154a7b81f0ed4929da4b134232682d48320e84b0809b70f8ca3af71e1063e04a38a4bb1a9da7b829352ed5c5d9dd49fd81d2901c259d8781d09296510607064047c83014eca4d63e7c46103eeabe63a99852025847cd41fbb4f515447984d6dc0d52edd461f75c9))
(k 7 11 0x1f129fd5c04b2809615b07db7c119395c071fc152dd63c5f85c123a8ea1fa1ee0320aeb92ae0e8c29e62bb740f1db503e47ea648283af63a83a12c29a3341f6062e8020f03754b8f37c0526b6e7f7a200d2c092d1d4123eae0fa8c060fab81fed11938f63f530ee84d291d04d0f8be9d41f6061a8be40fb1f1b74b8f6f50f5)))
(br 176
(k 7 11 0x3805556c058081d94218081c963c07c52b7a257b715c29aa8530718b28a6c90865e6d0387b92c78f64f50b7a36e328955c05b786a621b44429b2a1982160205d9417138466125d7c86b0f71f15b078f6f50f50537b024631e07633078f0f76537d543683fb3fc9d838521eeb76e07ecbb4529938a6b72e858df5d0b71ea9b700d4c3d402d6edca6bb0f725e5)
(k 7 10 0x1f28e50525374251d065e58d1831e3220c1472a18592818c10f503dcbfdd404c147860b287a9365be57b09c0b9b609285d0f509b191f0668cbfdd41c07dd55c02cd9940ea98eb924b1e0249412d184a3eea035050487a94896dcbfc0123e671e0faa89529b7154551d01f6538f0304e8a258f4bced2586e1d4f501b725e51f7)))))))
(br 228
(br 92
(br 184
(br 166
(br 114
(k 7 9 0x99c244898e14f3014a5af2c413545b411140a7686014960c51cf988d9f36f93853cc05296b011064a17c89624e70960c3d6b03cbef122e2a04c3b01288b84a02c682ae151074050c05094560c0f04c2a70a79a88d513298909)
(k 8 12 0x75aabe16c2e16e3e4174f901a3032ae3eea09814013483ec74c4dd2f8df30af99a09b0c780a1370abd1869e529cc25fe2180a1389571f0ffca288af4401088163c28ab96bca5ac7b48df5f0b43eae02844031ec23a1235c3ecd211377a26bbaaf906890a2830a286830120c5b076b190fb09e64bcb690bed689cd8f05c1247962139a196e47f2544ba865b90279c2f989bb5703))
(br 152
(k 7 10 0x285e07d8088d288087841abdd88a832515c1f65d3aca82818260e8781d3b1281d0fb3087f8284827099d83e5d01dc80517c8bcec01410747503b99520c45b90be45e8217c8e45e093b250a2022880c175f27e707)
(br 173
(br 163
(k 7 9 0x354e43927051952f126c09955b11003c9951281dbf178adc18831c83d56c83025ac3fc1d6d5c23e0e87f26540732d6c724a7600646bee5181f2031f6a898661d43d41e73633cbe494e45f8ec3d43be35b89)
(k 8 12 0x255140192d08240e825dfc1818a84a7387983b6512b9d14159db9e841f2240c1f78cfef9d6c9cd40f82dc7b08eaa8111d090015b4bb720c1ca09aa2df1c1a7f85e7ea26d2b7ea120c22b696061e1ac190f3270826e11bf0c4aa2ebad08221a9385dcb0be6fa0fc4e1d7d3fbe7015b6d013aa256fcb617caeea3f6a1044268c08ab9ac4139094115b2735425079b5c4818d65b8268c22751f13))
(br 117
(br 194
(k 6 8 0x1902205ab3d04c7d4039e944920881c4f8c0501c4ce46d00c141505c9cf407028c856031301)
(br 236
(k 7 10 0x5c8784a8389809055d87c69c2560781413073903d7619384891302843e74a8884a885fae4bea1ea6638c43513b073d207b96510d72729c257090ca8ca8e328839c622a8a1f3819070743ce735844ac8f1343e3ca06e15b01)
(br 215
(k 6 9 0x322195851e916c1c57050077de5035b703a901c0ff05578fd4f701e13231142e05150544e0389814d4018280a0e320443c57052244c263c553a82a04c3d42b6535b7c9)
(k 7 12 0x64432b20c5b028387ee51e910cac30df794b7a901c00ca83fc0ff9b05578fd4f71d41538406036f9226c22c30b8145402879a864e700696b607f8283a190fb1945c0401098261e050884c783272959d207159caa91d40f0284abc7ea7b857750542b01b7c906a7080db8bf2de183ec5b07f82aa82205098f3b))))
(br 194
(k 7 9 0x615f3104804a180862fa3a1b555742e9f4040c01575d4130082a9e6099463705bf054ce4f6e098140e06962083e26727044430393ae8225b9f44c430b85a17c32717ec5f6cb05a30b153bee18bf5216c1f6860bc0f722735334fa0fb058f033d)
(k 7 12 0x234105c7f3e658ac9c0052cfc2a1a93ae82e0b93823b73e8980ff08e54bed960b460199fdf3ad85d7c110e988a161ae8c23aaa022c23a122b9a4c319854c316e3cd5f4c35d5d818bba305d7c2f90e9881dc31f68554a3093b2d))))))
(br 176
(br 166
(k 7 10 0x2dee45e2d8cb12262ddac6b2b8d71e02fcad76e70aff38382e35d5ae435c1ad8d65714e3c01c7c8bc70b582c257c833581783228aee56b4f3b7e7010621311e067bc604823d0cbc2c2b6e6e0862620ae456decc0b208762fa8583b9e861d56e5eaa7054260ca30183a9e62f8c8091d536b0125)
(k 8 13 0x52da149883e02045b4b300859283e5d016dd0ec7b9554131384e131f39ca6dc07cc6ff6be73b5f03e622358987fe00b5859283ad8262702c7c0597854da5202c546b1305283218a84c156d2cc4b370bb72504c276d04e525e6210c1f0b4502c0b2502c86765e2dc164a1f6d011c6393b19802005c64e16074bc02478bea64edbce02f6b0b01072760085938ab6b13250765))
(br 168
(br 202
(k 7 9 0xa9d82a5214957de6200d7c39558af36ea04c7c9b2094aa8ef09b707006be0f80dd43b28c3a032902403709c8faa80932514a475dc87eddabefb7010cf030100602265180c01312f0fc220180803011307106120e83afe6418180828ba0920c021b97ddb80183031525)
(k 7 12 0x2858378315b717d40509845441b8a8440b06120743efe60773c2c41afa8a79e06024a04e8a2f3103528f583b2f16fd0f9a28765e0220d02022096e5301ef09d0605a08277f30276ba7048e40c090b010704e5d0c475fcc832dc9cbec29008588302e3e534276701c748315032f2565))
(k 8 12 0x5e0a086ca05330064bde0205e4bde9b0712a4d8d56ca42f0282f434adb826830060a8a14c0cbc0aa0803151144d7dc410244ca6dfbc9409c0a8616c14d4a40d6060a0189a2a0c35d184697aae4247412afb8a4321fbae4245fbb032fef310ba1f018282e819282f29b7431142517f6eda12978761297a8a23e8a86ca2180e85828f8b7eb234ca0c47d4cabe02916dd0c71f38160a4535295b0189))))
(br 184
(br 152
(k 7 11 0xbf56200d5d7e42b90a180601eedf413048df61a2b81909fc80a15c941c09848bbd1030bba301ca8d12165073f900fce01ca80f39c760edfaca2283a0307253f137cfa6137c850d7c019087afa6f8bb037d3f91a4fa37c0e1a272143e5)
(br 117
(br 60
(k 5 7 0x3f0b8d2120390fdb57d0301eae21348b557044029afa1a37da40a805ffc015b7d55)
(br 48
(k 6 11 0x1a7529c0227a0fb561024aaaf1fa9ee3290cb79204c0a113d04c0a72e100e7e25b2180928835c8e595ce1720e8365128aa07953f902f72258160c22bf22a8256c08804346109433fb)
(k 7 10 0x2c5922a8eb920fd58ab812d8b248429c943f5f7a4b10861fa0943f6a401a197ebe962124263ea3907afc81286aedea345befa32a555c03f5f6a4752aabc7e839572d807390050c212bc1b284200abca9fd868b0b7d62420421bbe03a1745f40504c5622048641c86af220aa3a1ea5be962420390c550557253f9)))
(br 103
(k 8 14 0x834a8066d4191abf43e30ae862b3b1d22b2187f886ca5b37caea73b354ba032905d4f561006bb522183fc43653841e0114caabc7ea7b843922e5945f54686ad6b60acb6da43e72540f1952a5e11039fc86b07045456c0681e340884a8857654ab9c050c3f92f959d86de701c272a0ed95ce560d49cda835b293fb086ae2bb7a8df5890803d16fbe89b0f3690d5cfe6440a81cd4262e885b47d14602c21c69f76201214325)
(br 89
(k 7 10 0x8904fc2a218020e29489380145c8d04098685d233e158889e4e4210cbec5602aecdc17f919f8210704a441083928b8fabb1099229489193d18821952ae72fb2714e2fd04e5f641e57d911924203f7946f52fd7d2503)
(k 7 11 0x2860b90c1426123550c21110d3a422433a42305390544d05830326c17da35c60b063544c330539005c6e14317ceada0e1b8fc4911056ea4e1d4aa09a31315c022a5f427faaab9fc85a9fcbe96abfa2066a89cd52eba8241757f44425706b6a4d7d15da2ea0696c929)))))
(br 160
(k 7 10 0x5a6dfc551f04e564d8acb40529311d4aa019566c1707c757f0304ea23fafa1998276509c5f2d0f87f958be2a886be1c81948aa3eb60215852b60f998572d1363a520683a0d0116c144e3eaa149026a9d8d53b959b01a3e660fe5f41f2ff5b750532a3441b9d8a43f54f9c21a985a138154ceccc1b81fa3ad553168d539295b5f07)
(br 176
(k 7 9 0x9442f28072900b5d6d255f5b0c907e92a155c072a836baab928430a7f20380d03ef8da0701c3f54c950bcb2210641a182c96fc218081387ea1989230a8a1c829b7c24210d25432f0255f170cc5f0b2707c4b06390765)
(k 8 12 0x852a5e910436502809980342c035f42c1e44966c02cbc0d3ab688210ef994ea0f230a05e14c3f4390460d7c1cfc4942060c8340808265cc1904091c808380303bf8820f51d9c86e1fcbacfe607067081d0cbc95943115404830ec72024a08602527f00c420920476022e87206624a5e0e4ec521fc0c0514351047cc5f214cec03290bbd1037f5f0e41a9c8047c527f7507c52aa0160c02d88bd54e822bae4045c9ac0482832f250795e9)))))
(br 184
(br 84
(br 103
(k 6 9 0xae0603b580e96329526aa237da26afa01c7546c20789573ab83beb4ae883dd846098884a8f8e881865df4321)
(k 8 14 0x4e51899762b9fc804b5d10300e6a0ffcccfc43ff358827fa009ac1338c3cccfc419805745fd21439503c1ff9047e2ffa33071b7be1a864675286ca0390f9c6f00edfd6951c67e200c4d941ac14fc6549513ad9980fce523684709018292a0b84dc2ca866a9aa764137cc23a0e4a960b835275d05c9f08869081187d976a4539349c351f88ad1f440cf401dac108299f5801f457e6ec018290cce545d83f38030f0850cbb07657f))
(br 216
(br 102
(k 7 10 0x6c91e8b12c4e40c151381524b10b40d4b57170a42277133f9022274915c5c0906898ae067e204e7a12808fb9be75772b1b657589842458abb240c12a5962611f1686992044023e3be613d43)
(k 7 10 0x10d17bedea076a41381aef45f46f500cccc30081f3f9650ea3e03331912c5a0ea7f2ca3e120f83e7f376ae048094b5d0261346024a42184968e8651a53e02323a8a8ae0041426c212bb1f2ff074065de485dab81a58ba7a2ed5dbe04955a40e8680111557d1fe5))
(k 7 12 0x8b0f1a879f38723b007473b2b03c3907331063e7f5f911641ad8788e7f07e7650bb172a0ff72ca01c7f9c3fb28957e42d5f40c034b00dfc7d2e884f40f30cc232214972ee1383b2a547cfe43eafe9a45d10a7d9be0fbe8df1f12b9087ea180f818f5f40903ec0f8f383ecafa061fa007651f7d558b7fde5)))
(br 176
(k 8 11 0x18853060cc7dce4074707382650fb839090f9aec3f494bb6f8df1f6955034095701faae4a02d5d5412ef83ee072383eea0faa83ee05b292ab9fc81f700848a60e3111c340fb9c80ec10fb808110fb848c43f4940fabb7d57943d4005b79c00b6802164a07f41c129b8042c0087f9aad85e0b0868e0994955bc21978268e1a11cd416094bc2129a3a180823cf8d626660a5c61753e707655f)
(k 7 12 0x1099b040e19ba87a8de2b8bfc070095794cc0023eea5fe3f87d1f55e55b12a3957254076b08412725fe019540f980716733f7ca4a00252b6330043e80ad80e013f99ba85114424441c90c24a40b90c8416310de7243092f02416330710dc20350c2c570301250f51f7)))))))))))

set_option maxHeartbeats 3000000 in
theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro c hc hs ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · let fixed : List (Nat × Bool) := [(128, true), (150, true), (133, true), (145, false), (132, true), (154, false), (166, false), (160, false), (148, false), (118, false)]
    have hbits : (mask true fixed, mask false fixed) = (0x40003100000000000000000000000000000000, 0x410412000000400000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal hs ha) (by rw [hbits]; exact closed0)
  · let fixed : List (Nat × Bool) := [(128, true), (150, true), (133, true), (145, false), (132, false), (146, true), (112, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x44002100010000000000000000000000000000, 0x2001000000000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal hs ha) (by rw [hbits]; exact closed1)

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2.result

import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @jmillertasirio
-- Credit: @bigdegenenergy
/-!
Green 14, W(3,17). Exclude 5 prescribed colorings on cells 0..278.
The initial masks encode precisely the positions in the hypothesis.
Each round reflects only the cells within distance 4 of the center.
The branching certificates have 123839 leaves before up to 6 automatic splits.
A leaf consumes one zero bit. A node consumes a one, a seven- or eleven-bit pivot, then
its red and blue subtrees (low bit first). Blocks have at most 116 leaves.

Checker and soundness adapted from @bigdegenenergy, Apache-2.0:
proofs/Green14.W_3_17.R1.H2.R1.H1.R1.H4.R1.H3.R1.H4.R1.H3.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H4.R1.H3.lean
at 8f2290c13ec0dd27234bae7203073cf96614d209, based on the Green14.W_3_15
propagation checker by Michael Siebert. This proof uses a new table of split positions.
The red-triple pass uses the padding to defer masking until all differences have been checked.
-/

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3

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
def pickMask (g M : Nat) (s : Nat × Nat) : Nat :=
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => twoBlue17At M u s.2 d) 17 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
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
  · exact hp_sub i (firstPerLane_sub hm2)
  · exact hu_sub i (firstPerLane_sub (bit_and.mp hmu).1)
lemma pickMask_props {N g : Nat} (hN : N ≤ 279) (s : Nat × Nat) :
    let M := tiles g (low N)
    let mask := pickMask g M s
    Masked N g mask ∧ mask < 2 ^ (560 * 2 ^ g) ∧
    ∀ j y z, j < 2 ^ g → y < N → z < N → AtBit j mask y → AtBit j mask z → y = z := by
  dsimp only
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => twoBlue17At M u s.2 d) 17 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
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
    exact firstPerLane_uniq (by omega) hp_lt hj hy hz hm2y hm2z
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
    exact firstPerLane_uniq (by omega) hu_lt hj hy hz hmuy hmuz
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
def choices : Nat := 0x4260f1000c5a0314828180e137f81405037d8201ef10e86400210ac3008fd834481c10823b614f97bbf84f0e11c09e6e90906dc7080b8cc28f577829f0250fb9c3cf46fc01c2e67b3ac2c1c0c0319a2f700add08f133a9ca29143c1dcd7160d46ef243869b68d16bf044397d37848d9190d9a23d2788062c66d115aadd6e0f8fa2e42b4c9246203b0543b638fd22a9283899ee44f30c8e34672b89ca464179b030341058ac1298e9ac4a40aa0b0cb6934086891c1e5447b39afd76be3c28c90645c2e598714cadd305d32b24dc9c1e2f4aa425a9c8b4614a910aed456989244c3f2ad624d59274d2af2b17cb8b34f9dd9474369654a4b4229d84525e1acdec45099960513a98cce5b4bad16c54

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
    trail e [3, 2, 2, 2, 2, 2, 5] g (active g z.size) (clipped g z.red z.blue)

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
  exact trail_sound hn [3, 2, 2, 2, 2, 2, 5] _ _ _ j hj' (clip_sound hfr hfb) (active_bit hj' hj) htrail

private theorem k (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast e g h code s = true := by decide +kernel) :
    ClosedState e 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
theorem closed0 : ClosedState (140 - 5) 279 (0x10040004180000000000000000000000000000000, 0x411000410010000000000000000000000000000) :=
  (br 100
(br 111
(br 161
(br 82
(br 202
(br 196
(k 6 10 0x4d27cb984ef61fcbcef263a81f92f93d307e44dc35ff1262a39c9093c1d91323f38612794d602063b84477990491f170bf8bb4061d904a7965e14c7f825d05e0d6b9f1505)
(br 92
(k 5 9 0x20c277b30c6ba4c189a4727750c1e565816de5e17b58c6ef26019979e60b2c72a63f05)
(k 7 12 0xbb1260a06268e6440fdb3c440d0fd87b9be3f2f5f1184390f717f280a4fb7c7e5e5e93e53eef0e0375cbd729784b93396b0441cb089a39110f70fc029fbdb979ddbf41cee89224f4892bee770f910e9a730492f3b87c82d18ff8a5029f85e5f26b8510f739144bf947694e46c43844439615f0e5dc75b7544e13f2f877d)))
(br 184
(k 7 11 0x7d390bd47e49aee1de65847f0ebc20b1f92f032a20add5273ec6135d449a91347e4b315126960e499ca9896365bc4ef60fc84c136ff1fe3f4162681c5692ea4a92417274e044bcee05ef994e1f98f30be4132f01585f4773083e405a31ff0bc050bdbd4c053f3b47)
(br 103
(k 6 10 0x4897c42097f285ed63b8be2112f6fd00263dd04e9c3953191c2220f7178a73f29e88721cc083dc5e07222be1c87b8bf67944719e045e9c87b8136f2fb17d304de053b)
(k 7 13 0x4c761c8c8609798f9774030bd63223b24c669c49d38399301814edac6106f1f91cb7d7c4dfe52f11c5e396b093d36103f652d324edcbdbf4a729c3f206050d74713b1057d28137d7a492f3b97cbe872dd054150553538c847053b41))))
(br 103
(br 90
(k 5 7 0x88721cde83f2221ee088a2336b926730eee0684b33d71d4863b396b)
(br 98
(k 5 6 0x1dc72bb82622be0887e5ea2885ea7b3f6f2f0265ea3bf28ed131139)
(k 7 13 0x14021e23bcbb0e153de660a2a0345472015acc4031307fca87eb01a37cbe4c554d1c0908347670d0bd865e97da0c442f4d0ecbd42f122f69ea3dbe8312f66a1cec0bd2c9b223ee68a2d7870d662bee3e8256e3be93303b2f3109a3b78397b078acca609a38a6193301b1)))
(br 110
(k 6 9 0x810447eda67ee97cd0561c43bb90ec221e7c01517b00e37cbd5bef756a06aa18805155d0058613550154f50ffcf8c41113b147)
(br 152
(br 90
(k 5 7 0x1bd6200c0b6a82668ac190ae44e5ac0fcec94e1c59147b432990d61a933933)
(k 7 14 0x1ce7ea3902887592dc1401395336c33291521a739607cc399587599866f1ad3a03221fcc5961d49323995165dafb9a00c89b2278701f927871933298a613e4e669dc347b112411b107223ca0885e00b0f2b7884d2b9d06405d900c0a5f28211c9a1f9272ccfe4d14c7e5bc47058755))
(br 187
(k 6 9 0x69b09a6434ea48b1331636e199fc38a73a01a89783ba95bb4dac4934cd34933b0863b543072660c58c0cb13b6b5d)
(k 7 11 0x153f066032f038761e2039f9be2751c9d0699d48aa98155310ad6991ac7db5778a99b19540fc34543b608fc3307211069fe818ef2c069991c554c9f188ec391d8554c114e9241ee08a74920f7e50e61c396b33635d))))))
(br 153
(br 107
(k 7 11 0x952b0540f73846f76921548cbee6f6995885630932637b16b2932c024284ec5cc04dbc6f33b11d396159b06b371fb124342887bf4b1ae8d75d85702925a81ff85bd2d5243dc0d0cf0abb376b21)
(br 113
(k 7 12 0x7037d0fc26860f8cec415013149748c54054cc46321303051acdc197b63152064290e41a96700c41a9750ace61882ca841991040212255aea44e6c1ac1f933190121c0c08f5e3ccd715be833d7194121)
(k 7 12 0x19afa311520a4c9b952fa0279c4682ce5d92d0a0869c06fa411305299550cc8299014c58c910a29ee4917aef908c819d887e336216641ee0987110841a17884b0810554adec0a43a6caa469ea0c6349b5d0831a997b056226b211ac761929d335c39a7a958522b113c841096bb7955f)))
(br 151
(br 121
(k 5 6 0x250300702254b0bc921e44d4937810d66e0d1d85)
(k 7 12 0x130ee811b81959521bdd97a7204c1442e7068e6143dc81a30ac18c3fe0d1d853a43ab7390f72142cb240d84850e584221ee1eaa200cdc010440d7cc014b047ca318ed24ac0752eec014747fc1b0a03e96756f312cebce258c8c63a9b9cd3ec25898210508b987a9c87bb58258471d8505046cee61ee429586710b989b0f7058187))
(br 159
(br 165
(k 6 9 0x11c280eaa846c6128fcceba81fa19281f113913a06438567046061caa801aa8f98039d47c300d8c0f70d04eb78aa98c0c41211f913)
(br 179
(k 6 9 0x198c41105aca979850aaf26b4b055197309a14548ca58886319009116b0642c82ce35a5c08268a8551911730684175082eab2044aa0890d388eec194b130f7)
(br 102
(k 6 10 0x10a358ce124a096c6d60d6977618c9b41b30443e6b71f167018118c053195222990100a7e42b58b7a911095f0bb1381032ce7089a4c950c5d96f66260440db3135f0f7)
(k 7 9 0x75ac190e820cdd986b851f181670eafa0c80d9c2a8c91d9a0c89c2af8ee205e4942a41de9a37785e100c3b5ea08090b136124b6b0dd630319e6d06046302c0ed36ea221ea12415f31))))
(br 149
(br 180
(br 175
(k 6 8 0x33be8a60c9f88f98131f32f9032fe619dfcdf41967c8a65f23e70231829532f0333f6fa98ace8d5310cc7c59e084bc623213e100d532f0ec5463314b)
(k 7 10 0x398701595cf010a5869ca984c3dc1f675d46ae782b86316733d8631950926225834e54ea4cb02c337b1db190e53092cb2f4c999087e9d43aa8c92acf154647d1332caa0590978a613150961a08464cc530b3903))
(br 110
(k 7 10 0x473053eaa5bac4615504c84df1f9ad44bda9197aed84e0f70ce4e06470640f747b10ce062b2a4670339552a59e513384c010a9ddc1009c8c908889733918971333a38c24b1244484341c87b8628719c8ea4670aa2195d90ab2a1359039b)
(br 103
(br 177
(k 5 6 0x319aeb70f50324f524a89c191339394b7010d)
(k 7 11 0xe1db082391f312ace065052bc24ac2ede682641094269b43b79841db4db384f37f30e58c1333cdc083923338de60f701ca8a97fd4e97d4c62dd533bb633c2098aa1df958f64950986633624a84e6e15f40336f340c8885f364e04a7d2911490652a5491cdbcd7d0337a4b3a1c8726dbed38fa06191375))
(br 82
(k 7 10 0x9c6dc2b78047d670344e1c8081a272c405f464590cbb35520938130f72a902854183155a26b0566c048c098c8263b09c654401898262fd1d865ac4b18ef41f311510f51244e66235b69b558775)
(k 7 12 0x106f58c0f79b11a2b11f570c0f79b047c37503de6e7d413edafbd98922702a833a18c093621dfc49f22226df4eb3ea6dafbf0d482acae68ac6ac3f0856332520e9820c6b0cb841b1095d46313aaa0f9c326d6263cf1b762630de22aaa2318ac20f0844e4fe5447154bc07ae19c90e1fa3f68fa3ece2084e008f998e1db08aa8920d63197b)))))
(k 7 11 0x1c219339d5ec0a0048d3e379f9443319212a4085d52614bc053981a731d5b8a80a25adc34089032b9e2a8cb99c8820f8409187a876824240934e14081f4fb20db89b99c86b81029bd30a89ac7614359089681b70a2c6289ac8461731d952b))))))
(br 105
(br 121
(br 161
(k 7 11 0x1b4008fca08db2a33953b2fa1343fcd34ca4561580d889aaaf62685406beeb89a57c600555ae2a978032a4cd4c339fa38a828022a8c85e17a49dea41500413a70fd1ec42b550558f4c17aa81a2f476793)
(br 159
(k 7 10 0x29db6a50a3a0bcea46735c28518feba615dc0980632dfd31b4635d1d259905e7521361fa63a38518c1f142a285b5997887d5b4f26a2683abffa5648cf7a4a2a0fc1d750344c9407e775541fb19181d1347852b)
(k 7 10 0x26f29e43a298011d092f24b620fc9c9901557b055464d264125ea692858aa35d3652466b8299609ac434fa6566ca4052c4c726ba3afe2a5f52635c57261ae321198c4dfc1a8a897af532a3a18f5c56ee076cc3a9f8675c699fdf94fa792b25e3)))
(br 146
(k 7 11 0xa38999629ab0a4fc4d0b8dc441b84137191d26c1bd48894d982e6fb1142e9e60fdb68ae31335151147e27938c3b998ddfec7e279cb32c3b3a88e08020fc06c47197986e368fc78c4c54d4e43f0a72c17352f)
(br 101
(k 7 14 0x2b0ce1337450767e1da3856cb9b0cba33904cad5425514674a55aa837bb21c9552872aabb45670b846371689c7c9561b85e8e7fd8e5c1bcd81ca2934411c8bbdb8c9b26936266ec70218f5c172b35)
(br 91
(k 6 9 0x35c5a251c62080d898c4c14806c4c62f2e3343f231d59b837631318c5c13d881fa7b63d704e6318c5eac9b38c9c9b63133981)
(k 7 10 0x9aaac41cb1c08475a8028b620b63e58e5cd71c89458e985e058a9182b8702bf845153735152372c43fa2261ed175c0888b2e2605d59c8d3b54d8978734d2e2945e33d95c080a0bc2e4c58e982bd34d1cc08566b88e570e004c7ae3945126663921c47932bb597173f)))))
(br 99
(br 110
(k 6 10 0x26c07bda9185c391ac04b54925c2d2490813d4567f0c211347171105c9b2f505692b11ac933796621283dcfe5f07d971703dd36c4098262a0b43f406c51c7f9b09)
(br 115
(br 175
(k 5 9 0x1094c5cbc014c57c15aec32fa1f8c41415bec98bb08675f0246299172d)
(br 184
(k 5 9 0x35e30717d4c1cf197c2439d64fd4531fec89c471f41c720895f183f470505efa2b9317)
(br 202
(k 6 8 0x3cf187396a671a68c6006c4492117c926ba64b58d44bb015c6da1b584cd2d5f07bda8be2fa317)
(k 7 12 0x1c61a9c6de6229cb523e3070721eea60faf72221184cd2d265cbbac6531717e403b68adf42219c0cda5f1582b0c47dd8ca649a38bb087a4b0ac2e92110f71f4220a607c6f3460ac2b93171ae421f515962221af6a022b490f492f3c61afc6920c57cd66c2be2692c22170f7510f5))))
(br 119
(br 103
(k 5 7 0x6d847b1316d07b81289848966d9de30b4da6b0a26b390f717)
(br 107
(k 5 6 0x1596bd271a980f5e30b5fcc438dbc6b37b106e567ff639d)
(br 102
(k 7 12 0xb56f7379f817b5090b53f048131e23ea01c8cbc401cbc61f8c04c39043dcb44103ea2b2090e17b53f210ac7ed84877938c7d27aa58c6fe269fc1f52c4bc66f91cc60a3eb760dc9abe618dbc1c0297ccdf6c630dec5bf6626c2d3707006ccbc5b49335f8c13372b2c4b1df799d)
(k 5 9 0x26c7f6f0e91f3f82f261284f8dbec43f9b452497d1ff3416bfbc9c6372b63))))
(br 116
(br 180
(k 7 12 0x1987c9fea9854b945ccc0fd8cc5c828fd604adc236a5a9d93e9b02e660fd8cc614147ebdf0660b8a8338b82fd22b6a8e275066cfc1504ef5949e45fe1f2b502f3a7d1bca4f266a64e904924e84cde581d370b4491d7f094254904f1833092cc6682be1494c66dd8debe2157c7fbb2f907ef94cd6b331763)
(br 60
(k 7 11 0x3f4d84284af82fa717b126cbf407c8e822388e29428f84af9b806255fc238ce753e495f410268517a414f59d16af848b74f52f4bc4296b1787e2292d179304c8e0993abd5da38480fcdeaed1ca71317079856303e3)
(br 36
(k 6 8 0x3e3cb2992253024cec424f18495bcf8936a5ac624893728fd80b4767172c5964eb184e19224fa99803cb53007c6162662e412d63d9)
(k 7 10 0x2e96b960b4333f774f1b186323b385d470b42de535b18fd8b85f58ba4b6ba05dc6d69dcb3a57ac6123c8cebe1705cac6b334f26796920cd3629a6c0f2c01bc8b52c8195b184d5d08fc654c98b8a826848662f5411f4889bcb0ac79936303d96f7))))
(k 6 9 0x670159f5d148563598e7cdd043a4a5c6d60dca4ac0674088b858b957d040fcda52a60a56ee50bb1179d2f)))))
(br 102
(br 116
(br 161
(k 7 13 0x32b329593220d682c9274b4e79a37b2644cc39ef4b64997f82be34997c93a0f86338414ed4aff85df6f29982826dee180fad499c67e93f1d82da82fb268fd99c415eb7d8a384d295b70c08bf999c0c09e3d6dfa54709aa9bb044be46de515296d6660aa6264b526531d5c69317c5f2f90b49d1f53697f947f6b053363)
(br 91
(br 180
(k 6 10 0x49858cc0b6d1850413e30ccc61ad066dfc3f8825f72daf948440fabff91d367e1754f2ce35a9bc1f55d639d)
(br 60
(k 6 8 0xb02c8e9b13126377f04f8dac2c5744ce33582e4de45897c2c7f9311f8c47167da2fd11e7c453d91f379d)
(k 7 11 0x13111229b19d89c6c73a4884d1f4899a6cc64887f9308a9a3e913329872039b0795d93636f7d907fe07cbc96afe3ff496d743f96809af9147ec4567110dabe58b2dbf68b3a5f608fc69a7f2fc89b2323b9879e31e57c9b7f936f7c3)))
(br 119
(k 6 10 0x45318f411cdd756c7f0fe3eb761345e26ee33fb683a2c44edc9a8a5a0836efec224c0a5211d34dc18ca675fcb74579)
(k 7 11 0x4eef845df9b04a66114233f5c347eb02d233bb506fddb5488257527c64cd8cb132d629fac10663e0cc7f65bc25c0936fe0a54d7c143f6c9bd7ec2e9183fb20cc7c8e11cb575bc9d08dfc630cd4d7c167c414ac5829fa02f99c9b1e68ba06398fec8be5b5b8be9b29ef96a3363059f41))))
(br 110
(k 7 12 0x870842ed7ca08562d6020c8824604d038089d8a39621fe8182683373a2c4042116f023d0b5b781084f40cb7390f7043364701072a47f7ff6785d0f919052a32f9f066c42c67f0c27dc189a38b88802ae87c90602aecf8320c8b8e99f4fea6d89864fae89f0089d8a393ecb0fe1f2cb3fd0014713b19b09)
(br 119
(br 91
(k 6 12 0x135fcc2790fe269496d144d05ada6e6bb8c055d7f1f52c5e6743f96c3fde86e9ea528a05b8c6d371f51fc5226936fe3ea5a0ba3eafec21ba1c709ba282c3dc31aeac5e44c7993)
(br 86
(br 87
(k 6 8 0x98e5134707d58c4742cd84b450db6d9d37530b42d29b78c653d3015b68fd21170a4b52febbd741ee2fe978fe0508bb66e932d4d)
(k 7 12 0x34c8cb53546169b9f880f72d134c2b77f15f28562f308f42fea6968fa8136d48d365b88a5a6e7e2114b4214dbf8af940ad353a2d4517889a016de262bbd134b43dc6997d9bc7f052f29d10f41f50f70a4bcc3d21347ec6e268dd4c269f9cd8a3071fc5c2b07b8bc1f52d4d21df))
(br 121
(k 7 12 0x24d1aba29a6dca02934f27ee4d8f2a6b603f73ef25a82c5a4fbc9fb8bab6c6524d8dcf21ba68193363b11fcd302ec5b45b04713429b8269fb968bc43d3f1a92945134c20b02fa44a18e7c9b319fe89b62263ea679c62656023ca7c41b68370df6c0e8e1b91e7dce93f305530cd2247b1df)
(k 6 11 0x455b6d036db89c09b85e7089a4d34057cafe1bcc9a5a3ea790b7612bb551c390237134b5142d08adab604cb53411574b4dc12a260e39457953d3))))
(br 109
(k 6 8 0xf74b26a986b030702c66471ca51cf889094c5c179926cdf608154c6b168a6b19f410fc49a5a9836f280fd93292db1179d)
(br 113
(br 161
(k 6 11 0x7e0db3a1113b348832112a4fccc269f80b751100a0b11332107eea2640d9b4a09a5b3e1ac146402dd9fc44a93f33631862689ce89a053f2ffc05bb1147014224d53)
(br 146
(k 7 10 0xb708899533a6e46811ab4d0f70295b97896ed13f07d4d60fadb8de268294cf9ba08209991cdc209ba584d089091c4c18cbc4dc2111ab010d6222df940c359b97a10dd8880838369b8085db1823016d3741b3)
(br 151
(k 6 8 0x6319d3014444d2ed0e05b6e6e8a3a4ddac443dc1b88857460c81921116b0b71113109ca5b8896a29c626976457ff2d9d01)
(k 7 12 0x4214b444c561b4c64608d15a2262b0104c163d4126c293752226c607d58cc207d4dc319b94b58319b8fa88a525a07ee52c614b58df6b2f914b7950454dfe95306cf2a44cd1159f87e3689bad1c2915acc26b6dacd99e48a6c8e260ff674e33622374c6b290d6520c819c64a2ecbf54a9b3bc8c4dffc0993b8d662b3f763019d))))
(k 6 10 0x222dab0458c2d03eac62d35cfa081f503914b43f71ae144f55484f0bd23d2904742b68d7523fa299ef18080faaebf86b12a17a41f55d37099d))))))
(br 123
(br 116
(br 90
(k 7 11 0x15b59e764613ce187f0302f82fa0be67d61987ee69e474999f481309af34f2ba0a056078620e082fd4b59e64c35bf89d095f008aff2998b829480788c8fd43fb52e18180cb789bec14eeda8ee1e206463c9f66cdc85384373ff281852cd1370a6e820980efa09e68661f529172d)
(k 6 10 0x221487880a427accc761fa8ea0a079616c2217c1707ad1c2f52d482175e41f10415f4e12909cb9b02fb090be585a1132d9a0cfac1faf21d57c6b0fd17abe3ea5212204a5042d176fb1))
(br 91
(k 7 11 0x9bcf08451477168b936cb0bee670100fd1e534cc64471337b11ed9a290a47b1497d8c87bcd2f5e47b0106e7eecd2085ca67ceb0289b759f980fd29b53713638102d7fb7581c111729064a3960112747b10173)
(br 161
(br 110
(k 6 11 0x2c4445888c28942288845118512cf80640c470421cb08405440b484041dc04857d44d54011dcc100889099821831833f860f982c21111347)
(k 7 13 0xc7d2673686704d7d44b42232d54335450ef62d6304409de81c0485dc00b4f302e140bc17d14734444f8882d3f7728de22a252aa0b40bcd110da5a16e988a0b1129b114451cb08897117d15802f9555441d704a28a2252425e1d6c42767c00e78012e8a67464cc140523ea3f7a59d0896b191a00bb833b519e8c6345112181))
(br 101
(br 98
(k 7 10 0x75f42f5078bfa8fe8bf660898c064728b53d2008023a2f850e6cebf3e0e5143919a3945a9e90042b1d0e6560e33a2c281de6833c2cebea2008e6a23191d6b367085ea6355e9a8cb50069446735103044f22f4749f73012113)
(k 7 10 0xe12bcb32ed4cd15b1815cde582b4ba8b1808547042b9740b1cfa085660908288b7058c749788872c74319b86d452090c087881e247027ca0700e3301dbc4de040f10afa5ae1688c4c758c070d3136b0853745078109a22e60882609a2f08d7632b1d2101))
(br 151
(k 7 12 0x8a4a429739857020ae74512f08e15b1cec08a2228ba2d0be20685299d1d6d0f104b3a4e88c0a444761400c6514967c075fc799dd3114e62297888993a6132c222d094a4bc1685e2d11c1021c18512e5b9a5d455401493168421ea26d6fe11fa45b3a454b8479d16b98262144c0c22d888a2363198101)
(br 110
(k 5 7 0x4d91c5b05a6fca821472d5427c0d6609a3aa826c9b101)
(k 7 11 0x232c41f38608985a20f9cf0cd623205a6e136312acf9b0cf9b9f364658c3c40c16878b2c376341033239bd886b290ddffd8c04158322f36d290c69f410ac3c57414829011f56d10a5ace2b15463016b370c6825b842a094b18788c11165aa8288887d42c09d898ca405147400cda1e336b119a2dcb5f57cf2cb552f)))))))
(br 135
(k 0 0 0x0)
(br 110
(k 7 10 0x212b77048ee159fdac1c009c8ac2b4d0aca22e090127e600aa8a36a009083ad85610808aa03e404844c15aa842029a0049a7212108511304c25496d1245155032b27cb365a888a1212a4ba87f511fdac5bbba28083860d98a36aaa0e44dba33210578614a1ea872b13471711)
(br 115
(k 7 11 0x390e514393709b01210378f92b630089b9ca28489801116586a1bdd9058c08bd9dc0048f5cb46e08c078cfc3b8b514089cf184a68030848f8c032b00c03a300d4431819587a803e315c3800908dc44255f46d791b4bcc96265a8a0e04d8c1593e58ca40e485d42f050425e009ca68510f543958886163022263f215b17)
(br 113
(k 7 9 0x6784cacb507227621210bb9ae9b26da3627e1af3e0dd1c4ec439090a3132177790320a33134269067eac8c01f18dc4d77134ee7e5604dbc0facfd58fa79090acee7e72c606e56da0dcac0c6d4d042021ed346e92ee1c8482b633942b4d1345e2b29211711)
(k 7 10 0x3d176520e718a4ac0fa806520ed70dcad8c3d268ace300ca5fc66c291a566e135243ea16dd8ac42f18b5b41c440f43c61416aabc84d135ec162d551345b62225e0a4b1d3085441c0b90ad8292b05652370a45afe023a0e4c679450b35))))))))))
(br 98
(br 76
(br 82
(br 111
(br 60
(br 183
(k 6 9 0x26b7fbb40f71297ddb9602fb6449107c06dfe135f50222e7f598b206af121c079617a165e2c82ceabe7f91dd)
(k 7 12 0x1d21e62d074a4b7079df7c4882e5f87590bf0e4e48e481cbb8bcfe5f87011172f0457f943bba07b97c160fca0afac79824c9d0626adcf17d0a7b4798a64413569923f2058a456afa3cc527fb23ba10e7e63fd596487e5f072be16110be132764c79de81ee5f29a74ff))
(br 84
(k 7 11 0x3b8b41707acb85f11290dc5f99044b1973903c79922b5569ab8e119cd7a7205c466479a30b57f1c88a6439076ff2643f87ac28a41139137d05cbd7f48ab4568b9fe64e50fede21ea0e03cc345f00c750ff07a87d82e728f882e1fe0f5bd113919)
(br 78
(k 6 10 0x25110220d2f774938e97f03ec4704190872f21c473ce0c3a4443ec0f09e7d222e7822f6cc07df4e3939c83f1a3088480f2b0be525e1584f7e9bd11ad)
(k 7 11 0xe57c2f4e327d0110fb070be385f1107db7ec49b0783d50e0fb6f81705cfc65c179f887ec3ec589f8eff28877d27f85a63f4a799620b36e1cfdc8d1c8728d3f717b9629fe3a5629fe1ea0e44ff7f7af941c387d8893227b9bc449be806320b20d7883fd87912f09a1d00ee71b87d97c3d4b587e91129c1))))
(br 117
(br 60
(k 7 9 0x390e52216a684875bc9e8e54c29034ea7256958b8e9a707e6c3f1089d6f22953022522e5e0b844ea2645ca42c110e422ea2166407d7c5365ee3f339790e90d089fe88a873f321e4485cb2b77)
(br 72
(k 6 8 0x48abfc3e0fd34911729ac82e530912b1729a7a8172714d6516cc1707d4c230ff044116fd1dd3d4112f30f50e5132708ca611da8731eed55945c7)
(k 7 12 0xa3439468a5ea651bb8452f01732729acbc5c2f85c7e25ea6521482c0b398b88d0fb51bb88e086b4c8447e22903b2fad2b059ad2b5f528c0eeb4ac525f4e2e1e8d63f10f41ed1afb8fcde4c1292f53022753f105fa33938665e4172b77cb)))
(br 123
(k 7 13 0x45116efc200a1c0e0082716c204e2c025a2e1684d82f5e6830453782fa0b90a7e2bd2bcb01cea5e914825716358114507017773022ea7d158569a1162c4c0a445d411455301125450725c1122ebcdf45672ba5c20b3a444a45cbc1ac4456e177085131288895e900935fc612b071d)
(br 99
(k 7 12 0x459f8887058b948a63a5bc1c3e8d60272166a5682d7d1f4a83e8bc9873c61f6158a4e316bef487b1c8b9c60e021bc56401cbcc3cc5a3e28ddc1ee07be7dca89616bef48562f30bdf43ee2c748798b474d18ac7a7483f1e5cb95a03948ac0325efd2064230f50f70700c5ce55a02158720e16abea26ad178b73)
(k 5 9 0xac520ba44726a225e08cac4d98e46ea1195e0966233ac582d11058e91177017327)))))
(br 190
(br 152
(k 7 12 0x4688e0839836f073ca2f98b21c162f7048721dbca5165e00a2c2d6397990fa7395cb80b834597868b8419287a982b113c9d24522cbe641d19b26252f0d00d2bd505856252f0f9d00dbe0522332709cca872ce0e70401b119152ce1909d5f99957f09fa0e795621cc3c1e08cd5910e9ea1cb7e815eec3bec1b78275679774391901171b)
(br 103
(k 7 10 0x36220e3177ded6f2658e0208a1f2a078c60113770bc6a9a08b8cbf3a1284a5e390c8725912d48d93811c106c041b3f9b78299487852019913cc395f1bd3002a606ce832375207e9c1f750db381836eb0a7043341a1e1b99633b)
(br 89
(br 111
(k 5 8 0x781f6fe378b9780311319262e7f9909c170381ce84e05cbc3c272387)
(k 7 12 0x45d585f19abf0abe63358e1e640f29a1c0b82f8e075619a751264c5d7cc17879901a9637c389a8a0eca05d3a1e9926446f49336e3f1750b203997d09c5fbd1ffe6888468b8782f325200c76a6074ebc9781ff2788a6b207a2c59520345d2466ccaf88cec6f7594ceac30397))
(br 75
(k 7 12 0x3282edea179380e76178992f0ac2f0d4ccb8b906a6178daf98172657d944cafcb86c3d40180611c71580c819643d50e0eca00c1a870797e30f2062dc1e6e96f69c59d67616e2e5629cccb8045648b162e532f03be9069584e872f1b0f02f8b13825346538e5c12cc8264e8a870700cbe3f97c3d427871b23)
(br 117
(br 111
(k 5 7 0x46af8c613b7f4834ac0d098642e726fbacb73c832468b88e084e036f2f)
(k 7 12 0x22c9a24e6472752ad339a1d9261f9592b171d499795309ea458b0f382a601852ac8ed7cd0e5645e68b83543222be4e033a411bd3a4f62e74bc294ac3b45e68b916753cb34248b3a806ed52bca9cb8e9c13781174e09d82b6328c22e9c11d456de4e11b46563a87657324c82c87a914af3c378fc7657cbd2159a99a2b0d8b77))
(k 6 9 0x1d23fe6d11044343b35055c587d916761b2e1c8fc25e389a45889ca98134fdc471c7203cc34ac5c0640c15ed88d643d46f870765))))))
(br 70
(br 111
(k 7 10 0xbe5ad204fb4478207ea27dade37a9419230308c691304fba727f88c7f04830f846ff5b360b562c666b485e16a8d62c616b4d69d81bc457f3405c3e9c9b7d01ea44c29dbca769131bd9a039f13fd00f3eaa69c6954e78982fb788863b788cf8e6a7f81e05a0e27361680e139601c1601b0cdc441b84d9a561e6382d29139b69a527)
(br 114
(k 6 9 0x3f6d35a6f2940c839181823b308e0c3f3602f9b0637d8e30f583c70f864d3898b38e9fe03d289a07238b)
(br 117
(k 7 11 0x74c585ba79844950a2798450abf3a0a6b4d207e6c9fe7bc101fed9b019edbd4c69609bc266999f340ca7f917db5a2e334e47a2658cd214b7f4875668a704de2fb982ce6f692f0b13dc46826724695d183781b357cd349991fb0d3563357e64b466cc86f1f14716ad1376edeb2d92be977)
(k 7 11 0xcd1bc7442481b49b82b0366bd88ce82c0584d9d7b112f1ff86f122d1404524d69fe749789b82e74492153a42f09b88b37e9770b1c137888536f14cbc72d163c94c56c59e6140baf87ff46b7112d0499d29af85a2e160224e8b17292f99))))
(br 58
(br 214
(br 194
(k 5 7 0x2214fb3a07590fd55a3e0782b77130767415b9838265f34380f52411b27)
(k 7 12 0x1c9cd64068e639869962d64854181a2f8b286cb4a57685cd803b1a2e94736d132160ad8dce541b4fae73206dccaf74548dcd938984e0d865750b09cb21e5fe058a61e0538359c13b03c0b2543e0e6fb406cc60db4cc836564ee60d80de0836df07ba60a9bdc394a0e61a0f598b18236767b1f))
(br 226
(br 200
(k 5 8 0x13a1ca6ac90a2a4dfe22cf8c189939185f5016c8c373590e62e671581173132703)
(k 7 12 0x72997b036f6a55913e68f60ff13236b20b437324e4600d16b21197ec0d919dc18061a40e649dfd48714a2bcd270eb323183f8446d67041706cac9dcc4acc8271b2ba503d912e990be726a958d8cb179a4c82f8dcc81b99837b13c395a0d8379bda8bcf09c3a97d41fec9cf2ff3d81b784c83e0d0e03e0c8dec4e6493a0f2703ab))
(br 250
(k 7 12 0x2695878077d1ecac347b3b4e40e3607b80f6f559bfc07b79edfd5fdc0d6cf69064a9ee1c071f7f19b08b03c363ebeab39e1670413271364ca9ac87dd4bb20fb8264ca9837f86cb83c367fab23243ebeb9ede1c72e990113d58183604cdc276706ce4447a1689a271b9907d060360f82b2fea1960c1f68c58ca0227ab23)
(k 7 10 0x6f3ab640c730e78e26305ccc97bc31cd4b9e036af507abde382713a5cd5f504fda4981b93ed7b1ef1c13b3d284e13d59bc0c22ddcac1ca9b28970100cac34b11ec7b6fd6f1b1f1f704ae1d29380d9700f4a362687294d9ed1f9b))))
(br 214
(br 34
(br 152
(k 5 8 0x461f88ee57962907c0ca085f2c53321c8a49d0b9586832139184e6f871b)
(k 7 12 0x6c3f2c0de5e0814c3e1c27dade0522b9f1e7042904b78ed6f0365a297fba7130eaa72ff0d62b1eb472c3dc17387053324e9e81683b9cf8290a5e68c069f89c3ca0d94cf87d0dd17fb3b41b06f8482320de8e583782464e2652e653703eca5a298a65e61387a2f59450f8b))
(br 22
(br 152
(k 6 11 0x6c8c65a21dc364ed2358b477af102e567513ad24e991114de433b7888287df07cc319391bc107e2c2083617391901)
(br 132
(k 7 11 0x1dc3627bb193a1b1f4ea1b2d06c2c6d0f9b0b4769c8782e9c4c318bfc3ce70e2f8ea5f29d144fd191305f558addc3c12b485ce8257307064790377dfecdf6917c5639370950a2b071b23)
(k 7 10 0x8cb5a4650de0804ad1943283b99c273179941a5ab3162b442899b846008996ac8257b43e1c22d28366e2643782163183985690f13839b07c0f439823e03c7232608fb7a97f80f190be1f0e569167ea3fda0b3823607233b)))
(br 152
(k 6 9 0xe41ce0c18046419106740ff0cb3918de990d8f8598303d4c86d047307820361e73dd2787)
(br 92
(k 6 8 0x1f01e5f870f9bd4bfc1c8c82c1587b0c3905d6c39823fda03c9c274a856c3af8dc646c250723)
(br 132
(k 7 13 0x6418f76bfc4e86cdc1e0b0671b370782cff4bfc0d9b81b6906d7dc2c4a83da7391f32fc87f680f633fdb440f0db4d28560133f411b1c10451fd60b4eeb98980bdd14e4f90f33dd4bfc19f072c4f905dd5a5ce1c3d0c8be2fb8644ddc15af45e1e0dda42e7414848a90b390ac726e3618c451153f4644c4a390723)
(k 6 11 0x9f690e11a7ee08657505c2eb43ff05d9404230d9ed87119824fd0089ac81cf6c380fcaa6bfc875905f0a3acab7a97f81ea9c3e54dbda27654016da513839b))))))
(br 34
(br 226
(br 132
(k 6 13 0xba7414cc8fc88c291ea7b83aab1dcae7c0d94836f38233406fea02d17730e86e643181a1cac3ff2297ec81b17f081b032bc7cb2ac770c6de2099d1d05cbe2c4c8485e8adf6f)
(k 7 12 0x32f041f88ac343703c245a36de01f973d9c130da2de65ab4c706c1b73d9c10a6298fe8178fd0d0e456365fedeb201e38664724ce7ed7a8e59907b9ece08c818590521e1b8363e081c8d87e4024e46f360c048de4b7bd8cd08a1e471f6aff05fecf130bc4f12b434ca563d9ce693a0f235901f9a1f9c98b))
(br 146
(k 5 7 0x4586f0f00e6445cc8de1e7e2ea01f82064cbd8654c83c7e2ca48b79)
(k 7 11 0xd3c43570c32609bd642adbfc649f758eadf864e0600d4ab252938b207655ec0ef693c1e6876c59fa9829fa831f1f710e5fe09f6b658203e870f07c34871b6f21c9e29921c6f05ec1ffb5e407b78b7ca40f734340fb6fbc812df29eb21d9a0a4244dbc639fd4c719cd036f70f964e01ab2048bfc9c4c07995644f9a03d346f591f8ba7)))
(br 90
(k 7 13 0xc10bdce4ad00ce4447a07b87b1bf48d82f85c6d6433464186e6559138ad5915b170627a32b13a305ec6c8c2600786b217b93bfa84e91aca78cc946533d1fd09906c33a782e6a503f25ee4f727d90d2ef1b207825ae708ae17905d3afa0b9580f1739a30647607bd9d209a7f9465ee4f7271105a8a60a99ee391627ab)
(br 66
(k 7 10 0x3c2c01878175237c3d9cbc99157c67b0d04c061f2e1e41a6a1165b32119ec8b4ff17b86cb8263aa9cfdc034b84fbf464c9687bb82f113ca646fd18b4344500c4fbe1f3a0ec0672127847e20f316cb80627d91b)
(k 6 10 0x990d8a9c7273d84ef38201b39730338e7fa060d9cc9c1b7b010ee471600c03750ecea1e6c8d888f6037902d1b031061964ccbd809920f6a593323ff8b5f7)))))))))
(br 88
(br 86
(k 6 9 0x9b244422a135949d4da181e4887d90c562c23bda6c4bbd869949b0b51c2f72f328ab7853b462c4887995bdec10d38ae48e3268359c28caddccd0d06f77c72d0f27)
(br 66
(br 92
(k 6 10 0xc5f2684a0e038e3a34f35ba3c58035f12b786451cb83c0f4f32143ec11c2825340fb088245e0c059782d770f27)
(k 7 13 0x74f18e908f1b388b1ec25429b88ac412d38ffce8e8161ae642f88ce969782585ce823b512d1ddc46a580f19f0952e74bc22ce90c5f772d0f2701f61605b38dc0b0a66f17b05cc8e806ca229ad6a0797010044e0984f4a4ebdd9829735eccf03dd186063ef6a1bded161782f9dcd270f1c9))
(br 146
(k 6 9 0x54219f881f643158b0745e1f88a4343d9f88f652ca0a4fcc422ade3e0ca290a8fb7841290ac59d8064dc372f53da1ce9367b6501)
(k 7 13 0x2a0a82a1121c96f0074e9188ee62a055cc842d0cb240c04019e9150066ec6006c66e073bcc8e8ee1e14822420750b3a777fb02b67108897a9793812ceba4749d03d9a3d9f88a444bc2f1070a257b0a9464392364422a4de78fb784bb58e6220e035367b114865c34c4486994520b9bb82a7b055cc372447f461e9439d019f))))
(br 70
(br 92
(k 7 14 0x1c0f17823d885805e16bea0602c0c8407471fd0516272076300a8396518052f416f1b530771ba30be373203b5836074c8481b0f005b305c0f6f1fb51a081e8a6b2d10c6aa48a60f7b71b0b2f69)
(br 60
(br 188
(k 7 10 0x1370a1e1b06f3a1e452be5e1f88bef213514bc3c22a6904452f08af6d6ca1b8bd40607f904846d4c4dce82c7915bb99429f3c846c4c290f2722f93642ef2b770aca35bc5ba4bc053db28fe0fd69c4ff47211b3f)
(br 164
(k 7 11 0x3c96c364e210bcb633c0c4e2106e4e21dd538d9fe85e1b45836424c9945e1b25006bea48ee8941b1962c1b21135f12751e64ff3ef4cf809dd0374e26030bc171b05036260302e88caf6d222cf6ca0289ca7211b3f)
(br 180
(br 86
(k 5 9 0x6b650d4ca108d9c8211b07122ca678f722470f041c117c8fba448e211b2f)
(k 7 11 0x78a49d792f1acea79418ea796181a45942f018cf41211b02f599109d2f298d9fe8980ff1b03fc240941358ca1dc824237324e9949d1b072ec29db8b50407c59ee741117de427856b2f9f03c13858d8d6ca0e994f41b328385b968d88e1e1953eda2069b0bc417ed61a6c5947272f69))
(k 7 10 0x244d210a6e22273a1a8263f4d07e69119d0b1ac08c89a407889e44e740e5e02c444f523878227e2045539a29d308f0acd022a9cdd3bf12440f4151cf8131104d3fc2fa394e27dad208b3d9a913f1b))))
(br 80
(k 7 12 0x2447ebb265cf8fc4dec937660d937b2a601fb336d29ee1e6745885dec4426496750c129b86e07af87a8328236046744c817c74702cea18479d05e3660a0b2f00c05e3a382fb3051b690054d4301c3fe367e4e06fa4190fb8326cc8eec292206c0f0cc1192504e3ee030cb4891d93fc9)
(br 72
(k 7 11 0xa73601c829d9bb31e4d204a0869439d4f110c9dcd274cf7f59f7086d366298a76606e873a2750cff1c7f441116e22214b44287e68f20ad20380f223da2822de33f3a0bc41ed1d9a22d2139d1d0227182f8e0be6815a45b08cfce8fd0c9c4eafa9224a692745e9903e919d43b3c9)
(k 6 11 0x348fe83d65b043d699d3040f696b9b1085ea17ad687f823d99c3f0b3585a1ef2c3c873a016d21e65219e81c0d93c54e64174465e88f65f5051a2d23fc1c9)))))
(br 82
(br 86
(br 60
(br 111
(k 6 10 0x2f3f13a444a4111fcf63702af8b968c2fe784c0ac98f302c222901d228e5314dbf4416ee48153fc268f87e48eaf10440a17dded4173a8161c170b917d)
(k 7 12 0x4704a67cd91d34a63e0be484591146bd150bd1fa7394d0b858098f8b243e2a03f4e9604f4ef34672105de8723a6c7caddc2b07d360fb75379e07e9e445445489c20f722a685c2cd42454c3c794880ecf9b238280fddc92f02be3168792f1c828c1a7c90f02f7da30b5e417290d97))
(k 5 10 0xd815c100343c5fd62a0bbe1fe80a1e094269fe9a8bc55162f44410583ca31b27))
(br 146
(br 84
(k 5 8 0x3ee8c1dd3cc266e8a02c44ee1a6a0168c1601c3ece92487b932be522fa8c3941bd1b)
(br 92
(k 6 11 0x227d01f3252265dc0f11790396f5830a4478305c070fb14828fe9be2487d9e42229c10a72c4b12a2e7b07ad182f0fe9520f3bf488d2f03a48b8722487e5d491055f87017052f416f1b)
(br 60
(br 188
(k 6 9 0x729bc72e2f0ea5e182223a8b3208b9e6a2a7193d411450bc4577751491a3704d14543c370b422be1b97c372fb7ea7f8755f7d1b)
(k 7 10 0x20e78390d05e665c0a9aa64745f01dffc824cd183ff15771e444bc26b845426c568c3d4290e49eaf205c3e79e4715870a49fe2f36b0f085172fc383d48203dc3d45f8703dd063cc4113c6a4390bd680e834721d32071f948a7f83f2917d1b))
(k 6 9 0x458208d8bc4bc194887e70764608d87f40d8191c1b2f73c49e79e3ae959fbe8b15037150506c2ae3ad00f45158b1fd1))))
(br 176
(br 190
(k 6 11 0x13a288a351786c03e74e1f0e0f5c90f92e228781e220590a8f317ca53fc6cff41b2cf2422d38f8167dbc3b9a84577970be528f31647fd460b1b01)
(br 206
(k 7 12 0xd60a2f513c41502a123fa220e480a444bd14824f163c82c1f05878532e1d0f29ea3a85457b607c3e14153c9abb813ba814bc1f8bb878882f9db4280b1e60e45682dd09e9d3fc6dbc39888c20a845bd13837a4d41384edf73ee64ccbbb84d47f97d461ea0b858c22d4103d48217c3fcff63cc2b2f81f6fe3f82e1ff463fe0fe39419f191b01)
(k 6 9 0x111f5dc9e2c16a2899450721a2e2237ba2d82ef5f8822088c93d4274109c1199459f770961ee08af82e1fe0e57ce5170b0ee2a39411b01)))
(br 56
(br 111
(k 7 13 0x4efab36c8bf9e020ac378743dc1f60e0cafc280113a9c652c852fbf807ff3c32be0202b951e64ff3eb787fd19920a829a2c9df0beffe0145e8d1e67d27fb7c382341be82f471193b245daf93405170720b1e60177c856f4ffcf0460a6489f7c7707ba640f739011941)
(br 151
(k 6 9 0x378a8040cb985ede22032a301032237727734b87a86f154c89c6f2f711c27dd8511c3802190666411865cc232f2745)
(k 7 11 0x3509d93b69921c27453912e730104e13e1864bdc99e9a9011992f005cd7c0353202e6159788a1f0a1930f8619748024620c2a6bb86f87358992fa90042723c382b0d6b850290f991262535150906b0173078296f2f1117)))
(k 5 9 0x32c0788e0997de60b746a07b91473110704cb597f4f05de29cbe645072f77701)))))
(br 64
(br 178
(br 188
(k 6 8 0x3d85404125343cca1b6f0bc0f9900a5e029bc761e2a1b97c6d4c0ac5836b308c2f7731501027dd3ac97f82f592f56f13)
(br 180
(k 6 9 0x48bc0e760d8f45e076f4f8026f0545f867e179324cd7a85e0ff037322f59af11fd0168bcccb80e361e4ec208d9e564bdbca506bd11acec3c49de8d252362a4f2d23f32f591553)
(k 7 11 0x360700e7ea7e132e6ee26c2c6c4c038da9916034f89739adf4c73771345f9b1b1302a167e24c6d4c3fc0f17a99a4607a80e7fa01c3d50e460d93c4bd70c04c5ab4de06d7c4a08e2dfe43ddf9d7fe187f8522f02ac36f56878038fc8b8d8368b1322f690f02e1b1dc3e64792f2f559533b)))
(br 58
(br 92
(k 5 7 0x3740cc3230bd40b025342d07235901c140319ede0a0d8f8360e02edecf059953)
(k 7 14 0xd90d3b2318367f103f3da49906ca44ece6c6509b690f3286ce41b09cc8544aac82fcca98fc7dc060ae797f89b13b306cb313054fc7dbc430aa7c01e78fc7dc6fddc900ed209a5c9924a1bb835153f02b9e14dec2915e503fe2a24b740c1c0b6cc1c13159b1b01))
(br 214
(br 34
(k 4 7 0x1314a2aa6054f6a6de3e4f828269fc9)
(br 22
(k 7 10 0x22c2a01c9b1b690c81b9b1326d3dc1434bd855179264a7c0db485ee2a1cad332f63226da73c0e53c62c631513a0b3626020382e0161c5e0bc142c6c129182d6b050769007cc9fea1c3e5fe7b533b)
(k 7 12 0x40143c873a3283b4802dd130054aa66494c0537805d317b80898a806c8c3fc4c0109fb0a396905ed24a97fc9e2df861fc8c07d9483c3d409410242c36ccce8982cd992c303fd3482e880a3d1c808c802a6f60941c874f881f2ff3dd8a98464388d640bc6c0e46320fb88d9ec305693b)))
(k 7 11 0x5789fa9180c3f51300c039f02aee08c546c4c3fc7b01d8e0611a7c546456afb8ad4f12f52b46c0e53036460d8594d64c70a8c9d8cf439ec690ffc040f672445d882f0545a7b9b21f729d820554e2c7c658fe8359b9a64fa9b81a98a82e883e01892e3124dc37a9cf2647e4394c8d635e982594cf151f536f08b6fc9dd3f3))))
(br 86
(k 7 11 0xed6e891c1d1638471508e2ed61c839750a8fd8bd42c6b04e3ee9b0b3508e2a239c892248fd8b4246c1b11dec1f3f891e6e5dbc0ae8a6cc70a85eade28c54269c859b9a82b371ec2f9b948ff9841709eb462a3483cd467216362188f367b9701)
(br 56
(br 84
(k 6 13 0x6b18c63a51181b15052f10a60d9b9789ec94a312ed6774d828db07feea6e94537b0464e2dc442da39b244a6f76629d88d62bd206e291ff1b4baf846a5184d6d91acbf69bb3132f7)
(k 6 10 0x48a856048a8f809b1057472408b08e63fe0440ec22650c17731ff04d987313b12717d45fe9101c07d99b6880f5734880a0dc88339faee93a1bc323b3589382543c9df))
(br 176
(br 84
(k 7 11 0x2296cb8ca2180aca5e2a606e2d070bb280b9f537aa46e6a221682216258967fa114442c740f493c6224c9c752548166a25372f1439d264e3058e807a902cdcd49997770dc159b8532e1e613d59a094c70354978ce9b80887d97c3d4a47fc2916b0826c3ecbe2a9903dce4dc03170b1b)
(k 7 10 0x88d8229b35197241b328280b350547c53056326c5991e7c455920e86c9ec404afaacc21bea6c9d11a6c5429a18e62a3e01f62abeb93a20552e1e66693a4ff15228cd650a82d059b7d2984b78e39d2750c05e8c07451ff73278b))
(br 146
(br 84
(k 6 9 0x999d43275323a0293dc029e97987b264ca484f71f0de7c49b378288af6220280da5947b0ee2e5f990940b5f390523fe61071b)
(k 7 11 0x14b522ff48a6c248da6cf7a28b0b5161eb187a9d0f301c076ca5ca41f7488832e1d7d1ec41031b091d452d6de00c6c3d8dd888632b7c58f86b5905e1c6f03044d22f9dc22692d751dc2d5f1b0925a0146d7c0b457d0d6de0f8ded2ea05e144a0143fc4b0886af8d966fa724b9d4035265df42d1b073b))
(br 84
(k 7 9 0x7d0ad9cfd41c83ac87ea1b4fd564272cc1a386b3f507eaf6834701b780d93f5bdded4a1d59b4a07b21ec7fc164e81dac1380cbf2467b4910c0e7b8e06db206016370ad3f74bb207ba230141c8281b0523b39bcf)
(br 92
(k 6 8 0x92771245a0e0141c3cc74dba645edb9c8df99770b00f1117005652f1264b41dac3501e155f2487d892e903db97a74db80e9203c0f8711df1b09)
(br 60
(k 6 11 0x6c4403a484863bd2487986ad63f607822365a599662a3d1640381a7d80e04a9f6b22a8e4ecd88e7b0d63fa06cb860393b379e0a0ca0a031f71959e8705c650703ddc9)
(k 7 13 0x2747fc122a218114304b463a3fe0927649361faa0c3dd48ac73da3b675078607fc6c0e46050822b2a53ef77640b8d75205f21f635dd85e90d62e92033b483dd23c7271ba1f44fba9ee06b3c9df)))))))))))))
(br 110
(br 82
(br 156
(br 194
(k 7 11 0x2b2883d40183d02cee12041a1ea70859b952044e6b42c818e559019f6b5442679c611b257087f8c21b0ce39bb110063d2ec4585443d40bdf4735a56b580cb6eb4e73c2d7c31f9c0c039f0233265491b4ee0b09a9fb6587dde640b6503ec5a18e7ddcbd07ceec44540470b6ab4c707ce4640f859027a521765ada39db0945)
(k 7 13 0xdb9e02f76ee290107fb3e0ad857408af83927c888b8c77d2b1b0681146af89ac3c0c0be386336b6c044c02db53c4020a04400889457d5147ca961b640bdbd582be2a3c731c04b5ab344510d0a2be61b1c5c2f7c4fd9b282320b8040d87a95e386d8b8cc68323e62297ea774ad1460251c74f10365))
(br 111
(br 76
(br 151
(k 5 9 0x901ce79c18043dc340f710a1ee4605e809cc287b85ccddc1c87b825331761)
(k 7 12 0x6189c06034a30b1fd04cff45f726da6fc40bbb8fa826120217d3c5362f91d68248895a5a160329bad5f0cc5dde640bbb81eead136c3820680d881a05c343ec1e096c61ee1777a301ee6e5680c6586802ee32be00ccc5c44e410426be17770821783196b41107b85c0f33956808687d6500d5a22b1612b))
(br 84
(br 176
(k 6 10 0xf72f8745f0d3842e1fe26c5f0f5851481ee8f317c2e8f30ff9f50be463217434eed2d60681ee07b8c8ee0d05d920d6f77d15410398107d83dcdc58d1af8ca47170b)
(br 196
(k 6 12 0x3dcb1390141eec07b8aa084b015663903dd89ccc5f236b1022a2497c1f61b460c90fb07b8a8d641770374b0f70720a2e5f0d3301cd606d181a82461f203dcc75f2369)
(k 6 10 0x1068e0e43fca3549060c8c77069040b86d18c9110b692ec4e16a3cd04812f8368c07518ff82d410be42ae8280f362097c8e3cc9f518ff87c85f088ac0f362097ca307d9d2ee5f392369cf)))
(br 68
(br 66
(k 5 7 0x470241f0e4118c740fb158d60e3588868bd0f74c97a0f7110b)
(k 7 13 0x5091503126758696c540563dfd3a4b65e97a47e8fd87d8487f091d1960a0288fd70deb4c7ec4104a4fa4542f83f62f0e6b111d22a0ce0d8b0808af85cc6cb8314619b7dad4541441270d9f03cdca0c85c7d40f71111fa2eb505e1c8fd0faa0b097a112f4c31fa0c8fa848568c80f7194189ccc57ac01c07331961c10f9))
(k 6 10 0x3f6226b0583484c54174409024155f4127c1348e05159f3317276482a0f91a5321dc341d3dc0909232eb6905c6106a0cf9382a69c9df))))
(br 151
(br 99
(k 7 11 0x55d009dc011100646009c84fbea224896177182efed605d741cb5808884fb2c54cb39017700c03230eefa0139092c669df510f5012c205c254404f4a0cdee0b82efc38ba291745201cf03dcbadf1909cba018ff9e073761ee32033e1dce48b3f103ddbe09290190f739015133)
(br 123
(k 5 6 0x2168b9a412008e8248b939442b0b9961f450177)
(br 102
(k 7 12 0x8bcf0c9988e238113f9191d146612df2705cd209d103d110f703f611611701fb050fb07c807cc2fce225b0fb872284ae82587ce79820f9044b73e3207b83d68ccf01ee223b9798232fd0a4bcc3d44c099b8669610296673e32d6098a52307cf3c7c2da684dbb11194501)
(k 6 10 0x9aa5fdac1344d14b47188a4835d4bf848450104f5e91e80ad827af497f40445dc438484b33238bb08110107f2280888487f00cde2390f70e42985128b82545841144c4519013d65))))
(br 161
(br 178
(k 5 7 0xd9f04c24541986613839f2720c83691dc0d0ff02d6215b5c18980815c305)
(br 202
(k 6 11 0xc91101174c200868010d0047ff5d150922c02ee1f23b8222a20c541849d062a12ba0316a390d01aba0115007ec3ec7c41eeba2a1200bb82cf80cbe80d2f4c94c3826764670499010351)
(k 6 9 0x8c93e0644574115102c2b6b01130ac9f678a82a20c54257415d187d199969a8c38649a42616021104cad190647e40643ab4320c8fc80d8441be9d411010b5165)))
(br 101
(k 7 11 0x104546404278705f4127083327d15a881d54cc8821a0246138c10f95100cd8274f80a38492764843f186932ea2b5105b5d9ca282c0d51014d2cc2a3ec5b2443afb8c56139d457364fa3ec1d20c27e8f893ba8c91a88562286437a9110dc5f41074116b4da28a82b2f83e8a461ac3cd1e641c8799442b410d0113)
(br 171
(k 6 9 0x39654c98e089c8e8721a079320f4513352417f3d09407dd483a1eec907bc673b6385c62538ce48c0f733190872319f1882fe0f78515)
(k 7 11 0x3fa6c54159227d8c9bd95885f70ca7c8c8e2a4eab0fac601ee1e7a73ccb480f70f90c80f903dc8c140c30928741f73e2aba136198313b48bee1ed98fe5fc763511fca30b1e89d321ad8c3ff183dea5923f87d8a8fe111fc3ec5f2d0d01)))))))
(br 88
(br 102
(k 7 11 0x1360709b23a7e97d8485f6033110facfdac1ae82209c904c0fa84cf845090f91362741f63e8e26074d60b11192f70ba0397b8c85f6b3130410fe8c97b826c6a0c8d9e0a47c1283918cafbcfb18082ff1f668a911ad1c7ddb5030a922a1986c7689745fe076a460be739a2187fcba10fa4fcc0c17b808fcd66b5236371)
(br 105
(k 6 9 0x9f18c6575920999c134fb1808c60058c5c44cb2eb2409d880b9bc67ccd8c04241301fa673ec97719516328cd37630371)
(br 117
(k 6 10 0x69803b519b18b8e22f502eea392f70e2061291c5ed7941ee388bdc7bb565817d3630905c1751063033164958c647cd18dc5dc189c7841ee0fa867b53da6d8ccdcb093d)
(br 123
(k 7 11 0xce871034591c18becd99a2b1c23e21f00cf79a107a4ad44330f80b1bb8095f0b85f3709b116705abe23a29ba497a82904a8b182699d8866cf2754426c60216275cecb453f83fe7705acebe7f490a32e1c40d9c0126c5133cb4532cd1017f093d)
(k 6 10 0xe307b809f284da8f480bf8442409e480f704838068b17511a7b2c3311ce9f0ac9f76a06e2c20980351170066f7d926f0c02621ba5ea0b8969f76a06e2163887fd30103ea017f093d)))))
(br 76
(br 202
(br 114
(k 7 11 0x3c662228721cf487b83826f48080f3859b0903601d6b2e038fdb7ac180e2a45f34365f68b0d0078200c32be360e47d2f97698b87d11a14e4032507611c6020657c6c004278c1ee9a0021fb52d3170b)
(br 74
(k 6 8 0x66adb08321a0c97d84ecd00ecd0d3f105c1ee4d9bd60c5f636c60f6640b03dc0f719611bc13341ea7f373c271901)
(br 90
(br 123
(k 6 10 0xe113877e9c10b41a7772a08822297df43642836bf9a9206f9ae1c30a66cf627092742687ddd143d7f274d6be0266883871b334342d0b17)
(k 7 12 0x309881c3556cc477071f8be882090b9489f13ddbec5ee06269180817310639aee03dca431cd3d0f04b4aba43dc8217771640bb788c81f017b4d82a47f4f632be215dc5ce4442f85f040262128549c87b8e885390bbb838d80f74d0b82e0b92efa4e0beee6fb4f703ccbdc04c47a42b8c2e1b8f52c9a25070d))
(k 6 9 0x831fd6084d6d018cb31412701c831607b9830e048bed820c5de1203df643e9f7967e64f85f0d834c404278703dc0d011f2f79b))))
(br 194
(br 214
(k 7 11 0x832032e2d212035a404bf441025be4044f524111b57c113703848c83f76d03e444fe02098942527d25b43f541b5032261fe57846d1c27e670b48ca48047703e9fa8ca7b98a0b1938263927c16b180b693a82ad8b)
(br 58
(k 7 8 0x312d0624e82138484c8c5049c13a0c5cf8e2035c477159387c88d71c73040f1d78c208ebf93988184e3881806fea6087a0d7113a41598b01fe064e1f2007abaacd68188214ac256750327312ff)
(br 226
(k 7 13 0x5b4931638c93806b95c5fd58e1fc9c5be53103264008dbb8e21a28c04714b9dc3c16bb8d82bc32dcbfa02710d6f50e21ba28b011013d0227a124e1f2389bd41fd056078e208faffe33c29893838bfa8feb1c013118e024e264062dbed8c3097b8013145b18028b0f965)
(k 7 12 0x45358bec13ab434bd58222c0300c241ee1e08939e8018b0049c1e0085f01270640c6ddc71022bfa0f30112a71592fd83fdbd471d120d5a4280cd95b161ad203de6c56cda2c34339055b368b6165))))
(br 162
(br 46
(br 250
(k 7 11 0x6e0c3dc0dad2f50362c07bb08f7042fbb89c41898263e1a0205903438d83ddc09138061e7a012011f9130b202060fd99e1c35a40187d452770f0d8831feb5a48313ab4bd434fcc0f722c7fad0d01c82ad6165)
(k 7 12 0x4e650024e0f02f9f8925a5ac69011b7700f7c117b87982360fb2b0829990a40f7690f3d0061060cacad292f50250633d6b4a2c038187a2f7588f83937148980868951b0ea990dacce80d011f981ae503405a4c432a4a7406bebb8853fb4848ee650e41bc28486808980369f79e70619c249da43d0130f783139fe97a81b77c187dd))
(k 7 12 0x6d3a0058cc44107b86313e3be81ee360d808985481b0f044107bc189e1c214da9209130be7f1e84827c7012ff86624e875c331590304d0e21ddcbd41383106ef833e01f907d903fc9ece198895d90ea6e62b20610afe3062681d661c04f781252257640db15918c215fd04850f7d90370b63061ff0d9e622603d0929d91f4fb3f3))
(br 114
(br 72
(k 4 4 0x66b24cd64b08b31307)
(k 7 11 0x12c8fcc1f15a1a610057edba3f21f205fb832ffcdb520c4387dbd67c1fad0090e1f017839f438e23f6a5fa0095a620fb881d66cc5990f6a5fa38afcc711900ace8856988163fa3ee0bc621605dc43412704c438cdd6c07b88b185817710d0c4ce2fb38b0b7dee8621c71f4405e1b1c7f4166b4c47dc710ac7199d90262b71c706761c131ddb503))
(br 226
(br 182
(k 7 11 0x4e1d0682cbb8683ce41734d5261e38ccc81e774e9e837192c8f472ec80de538ea70dbd4751dcac777d27311c4710fe269d1eb7a9324fb2099c41704c449f1c0fe8b382dea0570aee1f5dc7f4774f72731b50e3ce06704e2360b704339e8783406704c46d2463b7889ee3ea51cc86249058746c4f717d8e434041b0f76fb)
(k 6 10 0x548a4653e6fb0fc83e9f987bde3215cfd98821f44c243e83664562f0e0df600a78c1e6bd8df6cd8b))
(k 6 10 0x192c80ee23fa0ac9d82ad3103165b25698b343e16471165fd5a4164acbcc6f513b4988187d3eed48bb3))))))
(br 64
(br 90
(br 68
(k 5 7 0xe660a04b7407231900603fdbec0401ec8cee8986b4306b07330441127b5619f)
(k 7 12 0xe6619a7891766308d60acbe83ca432042661358bbb8ee308b83807b30f403d9ac403d99f8bab484d3d29007b3190b723b3137d13e219f9818ee09d98119fb52309b3e662a124e00e5f6320c83fc7f0b87fa917be9a5f641fd17b8a81ff8e2609c5f6326e88c4ca30a83f63d6cc0388c3fc3fd0ff67f3c4532b3c77071fe8996b0380ebfae59f193301))
(br 84
(br 178
(k 7 12 0x6ee5ee461fe01d643d06c861697cf43e58e1fed207ad6e3650f43d117183ea1110a17e512c449d320545c6ddcbdc2726d32046949ddc993d693110ca357d8720b17c54240701c3e4f5944c9041b57db5bb811154c9e9320b8d8597b818968581b6b2642ddc1683ddc752073d6913)
(k 7 10 0x64fd49c27045327a68836d6861f2098361f20a81f6230d7d2861f21acc4431933090c17f6b048d60e7aca17b8c72f7130728615054c41ca1898153b9187c15a18997f87f4317b87f43690541f564dd0c4f743e43f9b482620f50c1f3fdcf339b))
(br 80
(k 7 11 0x17056558872a393b48cb315a84e05f864e31470c66da5dc1de7c23b582da49d920b8beee05c54171b0b312d02ecb34cc8d23e8b841171b8d9c82931325a42c69770906217aa3da84727b161)
(br 78
(k 7 10 0x9fcf01b8497d9f98c8c40122a0ae193cf8092703cf467e8ef3e122a620247484da8a87a20bbd98140836ad6ee4c9e98b491805424bef3c1fc240c151f313643f8498ee8365ff09e7c4131339b)
(k 7 12 0x130133e130172fb43e785f632664ec90b42d1726cc22d3a4442f9482e22dee17ccc9c24c474b382fa603ec7cc7e21fe03dc44f404ecc146207b8ff81f603edfe54440881407e1814c6d51c319b0639a194d91ec42574c98b)))))
(br 80
(br 156
(k 6 8 0x1f64613163ee818b32c8298e3598e866385ee81b295a0698494a921ab4e406984ac4a2ff0323)
(k 7 11 0x2cda22388c0d9182b5b45a3e19382f41a0903d466c24f868e013864e461f202b476b0ff8d686238e44d110b27648090d05aeb48117d1483f666410ff82140dfc6cc35695b595206d1e14be035ac1292ee04819f58896895349f4b424bef186858c1698d817271101fb477fb17a86833beaf88670307636131))
(br 72
(k 6 11 0xd12d066ba17c47ecee0fde9db9a2712d611fcc22d07b8712d17568ff80738e8b5813cf886e247960386b6907d67574cd09c7dc1ad150c15ad237163)
(br 68
(br 90
(br 202
(k 6 9 0x308380e06c7f42a01f656615c3050559a30c382b87073e0bf52124101cd61f717025a909209180f3150d8290924e993b52970331)
(br 194
(k 6 10 0x184bfe4286115104c67c9cc301e613127007150921b88184e2b40c4127310e21674a1c0ec217c6c4503f38626f5e90fa8342454bfcad17c4a5905388855ff23dc431f39f27b3)
(k 6 10 0x1062093cf82b9a4f80260c4e7c9e1c1842e2a1207004e7b7bec85184d293b0cc45f0f982f1a1593fd6586e2060fea738bff65c422ac9a46b068f4fcc2b2c89ce2c3dd0c23e21b4fb31031f7)))
(br 178
(k 6 10 0x31bb6101ee7a3fe03814311fbb700b8fab0cfad81103034bd119f0075ff6900fb0d08f6cf81a0b8889c18070be18281e0ba7a8a50a05c6c17e7613109)
(k 7 11 0x3dc07bb0888620f7b703fe86b62f4b60f8894a67c3f97c9c5f12b8818254d13abe07830dbe74503b88b238ab40cc4bfc4137c83e61d12cf8e35b66134df226e187c80f9e182a0e7c26e189c5f0531330923)))
(br 78
(k 6 10 0x18139dc250ddd039f0d6922480d710821a4e13a2358825fb090fe6d091ad049c1292482d6208494a0ff2ff039f2307a9204a1a0ffcfe8187c20b584e2f8d8a4411509239f33)
(k 7 14 0x1cb829f47304cc0aa5c3cc1fc528d03493b855ac01852ca698af28031b496105f124da30dd8b854c28b8fbb3ccc14610fe82909151fc496d1f5049c8c1484849330fd082662a3e05d520dc16147dc2081b1d20a4d4882089dd7c420bba4919b30a0ebb34a4bba0baa50add2941fe465fe0d84ba61148e5c95a933039f63)))))))))
(br 102
(br 88
(br 117
(br 156
(k 6 10 0x5f3797c4d60965fa1297f8f83e6f903e8b3e199117c279a08ab5912fd1081b283e030251f5f135b18be20940f9484cc3712a3470acd7dc39671ba18250dc7d7f424810f723)
(k 7 10 0x23884c607b85a129a2384721e529e1c5c11da4b6740b9096e408cc470ec6320b42113090b67402d459f09130241ee7ede3e025bc088b96e12ca0fc5c4f8de7e2e4267920fc242e07c8fed44523847094d35c67cd0c85d2d4717693b))
(br 114
(br 156
(br 103
(k 5 7 0x1688b4c379a474112d5f7123a26f3f2441103df)
(br 89
(k 6 11 0x5d9340317dc2f9357dc04036f00ed4ce8c4f805c2cd2a52c447921b7db409ba88d35141fb3427cad61984d9a0341)
(k 7 11 0x4c40875144d5f7a909a7e349dbcb4c0bb59064c218f243e56d01ee961a2d48c104747c4a669a10c0fb2f99d194a5b874bc514a335ad74401e381291d98c9d807c9bc43ec756e02226e04546411d5b9a6088eafb87f429689bcfc41df21)))
(br 84
(k 6 9 0xcc11afbd183811d183c18111703a2d110433f466b071906ed3070833e1d5b8489851a2cde5a66016964d13437191347c8cccbdc0b514d36b230f953)
(k 7 11 0x1462ce2d4c42cf83f8490534fc93024dd4dbc690dcfc10646d23f0f703ec4a120e3792604f1b48fce31917045bb4cc7c2fb459187ca99d80e4982c5c9f04c6997d9be7cb40fbb702e16a33f09c9)))
(br 113
(br 84
(br 146
(k 6 10 0x7b9863f5744d4d8443f40fdc3fc32ba1f2065746982c191347cdccc8cbdcc6268b6111f885bc7237189a2691bffa282216a321)
(k 7 12 0x4d8137f268372935b68261acdc1c5bdd97f57ae2227701fe222689a380f88e7f3c26ce9dc4e6ed40cd35c4a317b8a428d7dc5ee6fb00ccdc6f4444ddebb90801cdcbdc640300e835f72316a6e6987f4873c09a0e6e6622908ccf86b1bcfb9c01d7de7c8d362607b81f373309a0a57de7c3ebfa0523e20f75f7bd237163))
(k 7 11 0x271c5df6a108d6ea5a16d378c633f906268849c8c4d3f9689a1f50b6c62d26cb7631f58f1053b71f5e11373a38a981f56377e937410fc08a98c8423f2989b3f6f1f00c16c440c2e88909184b1108d354c0580bef5d1163710f701bcfb89dc293fb506e22c66184d459b8f80b16a285c6302252da4d37715343))
(br 109
(k 7 11 0x349380353710a6820767794872610d260869f2f94ffb89f9a98d6411ac3ec4738b24479f9d692d1c4715f1bf3a5f4114c5c1d9e42d0bb3b4a183dc2c713945c149f87b8d2d31c42e419f9921)
(k 7 11 0x2d7705aefca1c242ee02193d2013729a186e114a7a429229699218d9c9cbb710ddd22d41e51fc04616f4c66e1214e1f61f134d8114a4bd0fb232f7530959e13b52a4162f4bdca43f75d63010dcbd250b818cdef4941926fd2d21f7be0087497880b24dddc930da69712eb24dc0998d74049335cbbc61dea44a85371ff1d439d)))))
(br 82
(br 84
(br 111
(br 196
(k 6 9 0x1a1ee07baf592169273efe1f640d18b10fb0b02e9a7f1485e20f73bb1a0863372581a19c441c3ec370f70b44e538980d7793170bdd0220eb85a1f2204dcb12d137f6b)
(br 79
(k 4 5 0x17c2ee20e9dc676aa3)
(br 183
(k 6 9 0x8e14918464e51846830648893e52f445940b23176224d17c2f3e0ee399b88777fd02c821a07dc9a9936a30b4ee3aa4dbdd042d0b162d50b2fd11c0ba7d713)
(br 27
(k 7 11 0x5b1c483268fd99a8c2d0b0574a51dd83a82c658874a4128985f391291a4d4607b813bd5f03b7a2fe98a762d6a30f506fb0fda8c140b8a5343e73c5191a4d4ccc2f9685c798052317c4ca6a3026ca3b8748cd358902e21d6ed4dad461ea17cb42c1262e0b9e02a98170571332fd)
(k 5 9 0x5182f70f9819621ee498bb581ee498b858060fab48c66e224eec3ead53)))))
(br 119
(k 7 11 0x228241191e0c1c2e2288a125183e8a0e498820a2e126660ffd19141c2e1f39e229dc5886844ee2e01496662692d141c640f985d460b1138c370f738ce17f03dc3d68c614103ec2c135c6fe1f62d45090b6bee5ecf89b1f52da28176341771305c2597981f134b4dc4c374f30122d372dbffa28821603ecdc0fb0da353)
(br 114
(k 6 11 0x1de3f8cb58cca37103702b59144583132c53e32168b8a3bd0b4453dbb71110bf232711840e87a84d2d450fb1309)
(k 7 12 0x4c8515b85dc99265ffc1fe4c8829a261c766c71317a22ad9184e660a49c9ac6e209666d6450454d196fb032d613465144c560fa60532305a29e83371059d2638e9de9f2945632ec749bde837bb5328c37131583852b1176b1116a9f630455f7ef5a8b73f7a22ea89f130964db53318d141c4d9b0c68b996b7781))))
(br 68
(br 111
(br 80
(k 6 8 0x2f57c5a21623a0926c92ee0e1c209fa041f67593fc162fa096f280d331a42c0fab4906560d410f7)
(br 90
(k 6 8 0x39586f4209c8e36bd205ad4adbdef0e8560f70680f7ebe9b717c069a57c099a57f9504348357eb414e1c3c0d5f172d)
(k 7 11 0x2dc0799981e7460b3f28d6c7f1fd620fddb86816b62e03deec075fd3f96e5ee0b4fc2d856f090fc4159ca67941d2193f10f7815bad81137c1826e2728725f07d6dc3dd040f33bbc614113cd261649998b9f8161a57d045fad11abe1361c821e2e5a041132d5f16e708fe1eb460b133487b8438b9f823de00a276675190fb09bd)))
(br 119
(br 146
(br 196
(k 7 12 0x6d6182fd138310437a952828bb2df185eb46d0dc0e07bb8ea54a0a12e370c429bc182f5a7f6618270601c7cc140bb4a4eb6bf405c140de32343d2c2df1ea805bd6f9bec90e0321eccffa0898c4d262cf8c0fb170d7d)
(k 7 10 0x9649b876cb739e30963e20b208bb0fba3371b433391076c5c30dda8c171e67e1c1c04d1447e70fad34d17a1f28e5a08b4e8fac0f3c90e9fe09b8dbc0b4f2468a67c3b189ba308d140f6dc3decf88717ad83))
(br 151
(k 7 12 0x1bc1b240fba32ec1b87d83dcf33e698243e4df0fa84d7f791343ec4d0c87b9f81388cf89a23239fda8088687b83ee8ccc3fb68ac4b05dc65a3ea21534561f6159fde61c269682b2308f0a6f061348c83371945)
(k 7 11 0x1f3f0619854507db3a71f48c8fc63e885a30f51f61c370ca281e82fe096161f636ccc20eb91bf82d231b6d72d8330c6514134280b9f3208c87b86e29c4c37db04e47aefe129a4189ac9910c8960a09cc37a43ef82087e4b781605bf9c1d39be6b82a385b2f71c6b62dbd21c66c6220ca4c264ff14e1f6de24d34ff7a03c4c0f87630917)))
(br 113
(k 6 9 0xdca39928cdf65e6209153cc4ca08980eb7c0f955a2358c5f4c15af55bca38b7d43e63f10f718c5c4409a68263216e9f132371135042da799bc2bdf173f)
(k 7 12 0x208bddf2dc161ee168b87a22a8edcbc4a5d3530a33885e34174d2d110e27a411fc2d5b96ee9e543b79d221e349a5a0b394e5870ff87d6def42d10ec25f2086ef8b9f851adc5a9fe3fadc5ade1f66301ee164122822c189c3845839b3d090f))))
(br 60
(br 156
(k 7 12 0x1f7a346c228dc7c2a5041420af9147f3c6705c6e0f0f501f31707baf986f1ad6451039e594103530419f050f8129f9102d0d1b0481b282c8bb844afa164ee1b174b1341217cdd26823e03dc7c3f04f586ff6c8b93c4205dc5fb420af81dcbcd7d041efb23f3e0a024940da798361a960de345fdb410333)
(br 164
(k 7 10 0x139106dbad7d46cdb4f84898180ddde05af9e61a1da41b67cc839e3645e443e7e1aafe1e0243c25d99af1812413713a705c1205018078284a3cc091ff0f91af3f9e0360f094d03986cf489d69f05173f33)
(br 188
(br 86
(k 6 10 0x8a262b09b021b37058a6e90f0fe3fbff89810fb74e26fe1e169fc6c243f99c9b4e2699b3d0419b7fb3c4512cdcfe9b1329c05499983825f5845370f9335335)
(k 7 11 0x299807350d42420814cc6e7c35d387fa767a082f66cd67ddc1abf87fbd607e6ff4e1f9cd836a2bf91e3ec0b3e1226104370ff09c08ea8d039780f7b71e878378504c1e8a6a2145b8100c7f4d5dc3542848333a87ba346e1684c2d0d5f1b53))
(br 180
(br 86
(k 6 10 0x266d078fe36678cd045320c4f19147122473e8fd46c2f02cb403f3c2d2fac67eda3f67ccc5c147d60b9f49ff3f3e60ba099866cf9b35)
(br 146
(k 7 10 0xad833841ea0f47f5ac822643d45f36bc30305cdb2fa87f5646b42b6e0d1c4386a81411f30be9f0ff3589e30e34a0d48391b2dda4428d86903c60e61c5eb73c178979f485549f5be1f21076c5fa7ea07fbbc079fe84f58964c8bddbf4602495ac35410301d291a87f82d85034a46c1d099f33)
(k 7 11 0x11c01cd4419f130856581e962e0be1cf99840cfe1a3bb8853593e2e03c309817c34700ff8be1818db170180b53fe145f3e7ccc6c01f9ec3139b3ad86663b87fc265ee3a45aca1d104669b359f09)))
(k 5 9 0x3669204fc5e9c67cf9020b8d9f99805c346c5e3facc826b4e269100d411b47)))))
(br 80
(br 156
(k 7 13 0x65e03e40d26360d65e1e812303c0f0d62e3726006414b13fca2e361a5f93301a36489fb282b179ca1e8a0b3a4ad5f006d2450fb15abe2006d21645e50f0068236a64f9a59417104fc0bcfbb99c7d89c03dc7ed30b22c88d635e9819021b5683dc8c56878174f31b53d1)
(k 7 10 0x13cc1a0f91b2940f05c6d3ccbf2a60d837ca2681cd42e7e05e85235ae7c6c810da381fb98e7c7f0201733059f728da084581168cc2e7702e7e3bd1839234507352706c7ed10823677065a4873fa70d46b8697e5dc208c8346c0bbb86c3e4208697e4fc204362f3e912733c9))
(br 72
(k 7 12 0x29ccf05c070f91e9acfccc09c0b3c4607e5f1107943c4f3819f3315a46294bfa410f01ee0a5e66df2e208a9f0f13024d635cf93ea7cf0701b9aa28385a0f70490534fc5da283781114d5054c4dbf8db232385c0f092054d0417133020f536b0504c0153ce073c46e2009136ba7c9d1)
(br 52
(br 85
(k 6 9 0x17df943f73a533cb3ebd024f4694f81b0538afb9680b9c82e0f78d06c25a4029c83887cffc681e1b0917bd7d9f95ac904c8e4e71b1)
(k 7 11 0x7a0f178092d87d6f47a5a1f9a4bee0b67c5efd61fc8e4f630e2c4a41f8245abfa4f5bd0d4ca38879e822169fb96252299e80283e3f43eabfa4f5bd871fb01fa6919a982ad1f03c26c08121e460fc8d95c514168d824d20b40f71aa04f4154c2d0f57dc65b1711ca3ff4f3044f43881e7e71fa3f1bd3f0b))
(br 132
(k 7 11 0xfc58ddce53f0759f113b8fc5c5e9ac5cbc2f8481771e619cf053880a7e662e360eec629044ff7b3e044f57a7e1691c08bb81f6133e0289fbd233f4d1cb260fccc145c9f1527ea2a4fd464015fe7f3c8c8e04b940b11a71335)
(k 7 11 0x10e03c324cdee678280a7e6607f55ca6ab940c3dcf00d94bb049020603f0f781b50f503dd9e408a7942c07bab6045e3943c1f87bc0daa2918091905e7c17e7819983e40e782f7771e81806ca17816c20fcae048c2f305cbc362fd336f971))))))))
(br 64
(br 178
(br 180
(br 116
(k 6 10 0xd6810d617c638dac16da1397e5c66d091a835caafa08779302db433bb0672619dd97f8665f21b4cc1c07abf981baf32fc826a42587a906942cbf983e352664a8295b6db36b17)
(k 7 13 0x9a2fc9983fc0d848031b4a1e4fa2f0d9bee4c1aa078c6e2a4cc5d3cc1d53ecbb4f15952b490e810530e5e0b8d839020b87cc8160be9aa46e05a1c3c361482cbf6d4ceb034979696c5c17b487ba2ce506c24fdbc5301ff07533501e041fda8dae8ca08827ac5fd02e36b607f87517872f6905c04b48d8a9172f530d4be21cbd461b173f3bc3))
(br 188
(k 6 9 0x380d285f90123045358b13fdbc0f70d8bcec08a6a81eb230153035759682c5fb2fa83fd66460226025bc36af8ac2d450ac0b45230131)
(br 132
(br 176
(k 6 8 0x17d4fd6d411eb011eb3f52306d45208fd441eba5b11e45a20b088a17354083711268d84d1b6f55d)
(k 7 11 0x38c0e9d74bd0b67c07eb134bdc4d1a9d8352b5f523104032ff01d6ab15d0825646b21a99c2d171ff812953a85c440b16a02d6096da5294ba5280a7c2ca94042d2ea1e7ed43b69dd164b1017d6b169a504d45353ac04a6b49d918360906c3e41717c7abd09315dc3))
(br 116
(br 84
(k 7 11 0x410b48a2b0ff2c8e30f9017ca0a444be41138c2f54bdc1f531c7637dcfd788d61483bfdda82285987540fd67ea1142c61e302cfc358887e9c66d1ff83594ea8897b80ff5f50fa04ea754447fe22aec82da7eb6a1141261d503f5d280597b9376ab21e936be2f96a0467610ff5d)
(k 6 8 0x419317f8c709162127f3e2de114566a00c7eb13f5a5012c1451269f60f50b72666b2045bd093fb0ff5dc3))
(k 7 12 0x232e9940f03f74ad01f0c8da47e1ac46d2499a46c232f531361617d4fd4ba2602d02ba0d902ba5eea6022e9a47e049bc4ff2ed6a981b05a7ea476a1a97b80db7bda8bdc128386cbadfe7e1b5a637350dc6c0884a041117bbac6d740d5b49b6a0d80efe3d64fd01f7d62f71c66a4f307d86ea57d48c4c1308a9a6a1b53010ff)))))
(br 202
(br 162
(k 6 10 0x13acf1954c2286ccaa61fe008390e67c4395f5010ff0becb5013f531438115348d4a023e0386a095314c534fb06ac209674267d741ca08d4c4039883663cf13a6e5f530105)
(br 90
(k 7 12 0xe0f07c77931b13a860901c04b140938c8370ddc63ea07f8640b1f450129af26a05a2f1a0f8164e9b0217e45d3a1e3597c6cfc0b882176b811a9860393807e92d8282d829a84ae83509205ac067c1711425a28185cd40b8d7a62f85c44a4178d26c082f8f97e57c40bddaf481416b0f00549b58b8df9d5f1b71)
(br 74
(k 7 12 0x17e9764f0c31539d5c62d823a60656c2fcada6bf99923ea7c8716d3ed2d4858a50fd96b941bb5cfa08718c9383b13a69f9c50c273282e5f1b13a1649969884e68935d4f80bc9e4817ecfc9b8c9f3ca602c17facc9e18bfe26bf8ec9c64e330e12ea44ea6bc81ac9a68be4ff0c69504b41ff08212a6ce849b8a6114246a621b5046d4d710b1f)
(br 114
(br 143
(k 0 0 0x0)
(br 187
(k 6 10 0x1ac077102e3119d30ff8d63f1acc40bbf882eb22301b8efa2c0fb017be1fea4f5ac041ff01c3f0f2f1c64a028c4e2be176b3b)
(br 55
(k 7 10 0xf005840fa28ff8867180ae271a980b58350bef801850b9f85803715288c6b018d6a60f89378c4b070b82a789a60bf4c62761f82c01388c48d3f6b7ff0167eb603cbc0f6b0c42f7cbcc41134763138c143e72030ff)
(k 6 10 0x350506cbe20e54f978435a2c7f0238a557d0408b581d7a38daf4d167181f2fd05c14e51a7e2186a3fe2f3b0ec1da981ee3a6058769f8fd02e8c44df316fb2f3))))
(br 146
(br 188
(k 6 10 0xbe0bba93697e80e0a020a41cd52c02d3cd266a094d06b59c0a586d5b1783e2b3810daf8db18d28296d234541)
(br 180
(k 7 12 0xe20ed84ea08486a5ede0b9aa17712677ddfcc391798411b9310674dc2f1a825e47ccdb1aa996fd39c1c1abc8dc7c4943741a51b6077f30e4dc35797d0770117e4278d3a20af8ee748f88ee962e0ba640e02e82d60b858f8c08091f112f8c0e6a0481ce1106757c17d6ca40fb35858b8d8523b2fa9)
(k 6 9 0xc9aafbc20043fce4189aa687654bac050400918de3b0dcda021fe30d749f73b1b405643f51b60f5d4fd0eabb86321b47c41ba798595d9d4b20b881817f80f933bc31987)))
(k 7 10 0x5ff0b47602ae808218d9de187c9021343fd86055d0dc7ea039343fc27604144d1fcf019f06ec3270d40e9d6f900ea91b93cf8361343fc05cfa901cdc04fc1b4d57db3250940dc420936f41c9a904411fbb3204416b09ae2134bfd1e60b7e20a4241620b58fdd48bfe105ad7a765dd331))))))
(br 58
(br 162
(k 7 10 0x3f9d328283f0f0dae816a0f28222e968fcd411e1811bd2fb3793a08d7ca8d963f05093109f350de78ca1b0ef52371183f8487fae9a89823350d9f83fe1e87fa7cbd3f0a45b662768c141e9640ca3051145f2ff235d3101)
(br 194
(br 214
(k 7 11 0x2575614bf22b0766282218d4824a18cbae2316f9014722fb00a4a2e82ce5c425388bf63e2f701fe0eba2601cf57a5e97b9c67617e754ff62283ae98808ba18872131ae7ddc77402ad80f7704cb425ffc1a90d841ab844b7a120b405ac7ce7c71ad)
(br 250
(k 7 11 0xb3b04d03969fa8ce169faa1c2d19d3f4bea1fe4f3e0d49c0387c9de182d0f94f8b2ba0d9a4ef3c431a974c13b09dbe4408d49e7c1b67b943507013f05a0bbd0b54a49ddaf57dc0f70ac0cdce1d300d9dc44d1342442a68e4d4e11283d9d3595818fe0a425ffd263ff4131)
(br 116
(k 5 7 0x350fd5045d65818120a425767c2d0d61617d94d486d2d0ffc2d9c6b3701)
(br 132
(k 5 7 0x15222071b8d8860a79416cfb580c08033f9e990e7f03d4807093735)
(k 7 11 0x7ea4fd3381b2d17b976a44c353b86a1b2d9f00edee7e02c07373f5901c077f30043fcec0be4b752fa12b382dcb17a2d095d9f2f43e97cb4ee6e5d9b61cea8088996839fad485a0b67010e6b43937f8ad021fd072be45158c66e3fbb3de88115a7e80781159fadd807469b97635a95b0371)))))
(k 6 10 0x2ea7f3c044d0e04e9476204e54ae39a1744c819f0ba693540938ec63a7f82ec3cd7c40f865d8bec049ba7fe7aeb8818060ec16cc016078e05d2808ef740c57fcb3660adc47d0ecd2ff65)))
(br 46
(br 162
(k 6 10 0xfd654cbfcc3678bfc5ff6784ecdbc16c7a8bdd740d4825fe461a89547ad9a082804b7c14ba9f63488cbfc0cc4298c4bfc7c2082852ca2cc14235d2f701)
(br 114
(k 7 11 0x21c3e1d97fd86711883d010c4ed3c40980afa8285ff9a04119293b004c4104a4ed7d40bda4eecc5e8ff83217dd87f80f09410a6770e095a45638d68e325190fc71ad0ce88c45f0a57dc3d1fd016b2ff23)
(br 146
(br 214
(k 5 7 0x870f95a45807979db497f9190e07fc667dc872f75d)
(br 206
(k 7 10 0x1882f69498e3df00cea3d4bea0a21c370b82ce841039317a870dc2e0b3a20a1e4e3d5740c9188756aec7aee9261a6520a024990e5e82ceae99e21686212df45ce9f985a3d4586b71df06c122f3b692ff)
(k 7 12 0x1c53e2274d7861d47c5b6b20a0280ff87f74cf27f63c8f31eb77866d8bdd657427e96414dde1aeee82f00882ba0c414fcc310d65e76d2b20a73c4bf23f303fda464bfc61988625ee4e8453507bde8bc822e804bdd7d41f275c46237dc46220824df2f3b692ff23)))
(k 6 7 0x1b1483cec62188072f3bb301e7a388c4b516358d46235b8ef9be0d8481e310a45f2d1b6b3b2ff))))
(br 214
(br 34
(k 6 10 0x3261c531f0e226298fd28059e4696b710d4c5165fe04dbccb319b050e25a7718882311ad3ae3be8b0cee28b530c66c8110d3e5f60e3be9f35276323)
(br 10
(k 7 14 0x17e4ce9a464049b817b613b6a94ba2607cbecba6201e770e1f06436808980111009d100888583c7cbf54a0644cc3875d530321d8f97ea94875d0bb0e13dd63038858f97e83f4a00b7ad329058165ee02029db28626784c0131059b)
(br 90
(k 6 12 0x710b1c4dc3226388367607fa750e135d530e2ba0101f3b2e878ee36e9002361c6fccd6347f4299d977041c7542c3fa2758416ba5f6469b)
(k 7 13 0x2e82d9048c26ba5ee0c4460a7191416028b00207b881371af12308c157dd946a8bf41420938c4412646b8d2f3b0072f3b8b236907632078020ae20c87cc416c2cd69b0543835878b616e24603c5e0a8700f0f78d5687cc1603dd7c0e5e46761c4162da4bfc062163e5fe083921f13026c92fd32694135d19a707c1f2fd5290ebaa69bb1))))
(br 34
(br 226
(k 6 11 0x466200eff47f3f5270d62fceef805be8e4ce466f81a9995c4bfc10c8d3e27fb7b8805837df4ff350302b791682c0b3735232763)
(k 7 12 0x64338c824bec19099bc1fa898e50b1f314ff009271318d2838d2864bfd1618818634eca0fd54a0253fdbc7c6207c437db5952bac02f0c154a2ffdf0307c37189bcd61884a7fa94378c4b41ee0d8c425d6041e59d5f05b9d5febdf0d43fb160b9ea63799ed105009cb05319b))
(k 7 10 0xc46fb59b82c2b63d5754c2e802ca460ffa6c031ea5ee1d8412718a2c4506dac12b587862167618a2c0f059d97f91a6da4872944ff5d130ba27360ec64e39a03df0d5a1f4322dd6aeb8807b8d693fd827604cd49c1906c5f62f7710363fa2f713012363)))))))
(br 178
(br 86
(br 84
(k 6 13 0x290ff82cbd08a2fb37c94d48dcbd67e516744148257f4b60e0533b02d71bfc4c6f70fd5646f783dd18d2811839bfe0c6f72f49fa0eb20bfe0c1f336ba05c176ff1b4085fa90b83fe6d9f13105)
(br 92
(k 5 6 0x1ee9a3583dc5c370b81cd40b8298843090ddac07bde9ac17430b1b)
(k 7 13 0x5c1705c1036cff31d3e29fe1202c360f0f70b53a07a7f848f8870ff9ac5c1718885171b09056f0bd09c3007ed332a4074db384786bfe5d904b6df20d424c33e26dd61607ba741e0dca49f54d836f48636120fda1d85bdc07d834bb0f096f830873306c7ed3e2e1681f52d3117a2e36120b837b6d743055d)))
(br 116
(br 68
(k 6 9 0xde1a0f2d09bb73d06b7a3d2d0b00f352d1ff1762ead0be3f766d307ecceb70ce1a037a009eb080b8fa85a851f5857c170f290b4f49d06c220fa86968670d61bd09)
(br 92
(k 5 8 0x2145d5a0b38c118509bd0d4120b3d186110795a41232f4161400af869170f8d6b)
(br 74
(k 5 7 0x1e356829091aab57f4048b4a4374dab5ad041717eb474ac8cc2fba501bd)
(br 180
(k 6 9 0x2f97fcda0cef45c4b2f728c6b4b0fd17d1a59c29b45f419f1184bd092f4174127ab5cf81759ad)
(k 7 9 0x3a8f9985a1bde86e1fab20dca41f03ccfd55b7a0a57f429410def4bdc159ac67d75ff2ccbea1fe17cbcc8a3f3e46718dc05ece3ccbec3ff0b3295fb6d8fb17a1261166ff66fb6b9f38c8d1fb07c173f5b31b57a069b482d66edfe5e88b6611ad65e61ff228be455fda95f5a5)))))
(br 176
(br 84
(k 7 11 0x8ae31042e1604e7ea36a160f743ea288a176d5f5a908a6b309681b5fd0b670276d851b41609350b42d0388824efb66e274f4ee08afc44ea087c8ee1b8301f2bf63e2293968353087f8dfe3f51f41cf81d1a83e43fc3e5ee4601afa71d481ee6e120760c1d0dcd68c8302cfdc9ba31f113407d9b9a9263a5b3a17c17bd07d86934839b1b5d)
(k 6 10 0x873b3e6f8b0c2a3052123e2e705c8a5a6a8105c9a0b868d841276efb4bea05a1c820d8b53ec1d5f5270a4b64e86d8408de8930fb291143a439d16f7a1ba185f2d291b099f835d))
(br 66
(k 7 12 0x1a1d2d05b3a10cb46c2c1ace8432d1b1ff2cc074de181701ef47a6a2166c3ed6e2f85c3ab71b8303ed3a1343ecd49c25742f4b41e460dae81bbd1756f0c2690edd17cd1af68361600a1e2e076b3b)
(k 7 10 0x15a0d87b8362e06f95ac0db784de9d8291ff052e909275d261115d212fe2bfa0487d4116727412df7aba0c23f60247ed3f50e1496c9d0db089a5b8d9673a1306ba38c6ed708a1233b581d09358fd91c182352d48dc9d27aa34c23f61fe0203f65a0b67436c22196c67bd095dc39f)))))
(br 162
(br 84
(br 86
(k 6 8 0x85a906e4e0d740ff0fd60e9418828677f52a4c48cbfc4d072b28337548720dc8d347ca30533)
(br 176
(k 6 9 0x8303fcb2216a49d93835d1ced5a30da6eb283a503e2073700f9f0607f952b254c1ae85f6f99661441c2d18286b4a9f616ea414bf836b7be62179c2fc9fc165447461b9074a2335b3)
(k 7 12 0x518dbf80a8207c46052d5f70073a134a48636ba085372ec98d97d883232749da3059fcf07c1b818663e5fe1261fe59035d03e6a93f519c7c5487cd9c9a750ff2c87f590e43fc353f5b30827fa9332309d3fb5e9fdfdc3fb597c5f67a30531)))
(br 68
(k 7 12 0x30c8c37b0cd4d91ff0cde120608a5fe475a025ed2f8a1d5ac33e2dc6c3dc934ea18a39d07fc7e0a4fc4b56e362f90a7d0a53d44f52ff19bf988482817f91aff85a5b06d844504cbf2a95fd2d83a35bd099f0b75f1bad83)
(k 7 12 0x27414131f89d04ddc7fca0f70270a3f09056f18c16b1f283763353b40a18c0c6b5898eb7941ff3521442d680a822f7cb588fc25bcad1ac6be508c272c6f93fd10251197c504452f8d6b5852120fd880a22d685282088a4242961639f31)))
(br 194
(br 68
(br 79
(k 6 9 0x1a90c18d680fbd149a8e287ce17c255a569483f37431b0d74d431ae866b9af5852079a90c0c22ced6968071126a041e16e043a34db90c1d291b0f7)
(br 97
(k 7 14 0x9dcf022b7d14381c09938fabfead1fc17220adc439312ff0457c50e06c3dc1fb47ecad37b822b7e91033e0f71f5083764e97c863aa09838093e0167c4d7dc0b424a4254fab44431b7008fdd98b71fb01c7d4430a47d4291fb1f101c7f1fbe70d8fe2f32dd300a820d928865fa219396e010367)
(br 103
(k 6 12 0x7580c71869381471ad1040c414e267d62a78454ada690605415ff0cc134516c82ff60207366b245adcf08b3a18d146b02208d55a1e4086c3df54044b674116f4b4c4741b87)
(k 7 15 0x10cfc13a30fc5b3f7014b6bb42d18f88413f1b06a9a00775268213516b4b42147c5462d1d166d70292741898f8ce81f746e703eb7a3d04c3ecb40a45fed29a418987b9a81486a685b3a1e0793a3e20343c07f48f8d1b9c1f51e8a4b4c4ad17b80fb7f0fd7c011b87bde81ee1fafb182d7f01e63a2d374317c62038be3f6372d291b09))))
(br 72
(k 7 10 0x9d9f0982ff4fb484c1415a181e7716dd81687a183fe6a3fa06e6a12bfae21c5ac0687c9c45f5bb4849d8129d1dd3a1fe2041c5f74fcee786a672746b520a47c403b38d66e5b060fc882fd1f02d98982d0b6ee04815fd7101)
(br 84
(br 214
(k 6 10 0x7d250b7a31b1a93a7a81cf0ce052506a6f137059cb895a1b5ffd04bf240b8ce467528ce455fd2750494c41b41c5f26d97eb8836dd97ed3f42daedb4bf43fc368dabf6dfe2fd97e8f882db0513)
(br 159
(br 202
(k 5 7 0x2687f86b1fb831340e7e03814411f2f8e73c2571)
(br 250
(k 6 10 0x1880da08d73c158698c28e231391c46227f3c630a059cc089a26a1904432047fc16727e0fe74e265344d636315f)
(k 7 13 0x1f948b4168ff45fe40e948825a3f620808a7a8068b4a274bf49ea03a28f981a077dbd0be5a520e8fd0c240f72188621b78902521ea10cbc41d294510c3f1b0768e747fc16f2b542c9fadf3c311d0b0312751f48220d3fde82616b8afb831bd04582ee5ee2047ccbd119f6b)))
(br 181
(k 5 7 0x25274263f1b4c78c26a2904c220a7c8d1f51fe8dacb40310d7f443411b4bfa411f50b)
(k 7 14 0x9d5f3f81c105af2c20b5a743ccb43f98f181f61f50b09a26c19689a9d05e782fde96b8afb85fe6799843091051ad65a0d40897b9bc4f4242f83dc5f66f9689f8ff9ac16a297c07d9e88a5a1203dcfc7fcd63f60241b6b2d07f35093d5f7291344e831f8ea4d3103fb0ff41ee89f1845132dc5fa30bdc7d57f45bb884c1b3f5b0be6213410ba9))))
(br 92
(k 7 11 0x71128e2be1c47f52674ff036d2270ffa726860fe1ed271c99e806889788451b889680d1100de9110fc7d4dd3fc710dc6c63a37a568312d350bfa7f0f03df8cf41c43fac3103c120f771030c4e35b7a3fe1888541104957fc1b348c48d71031a4953138d6b583ade8d5c4d31b05f416b310b)
(k 6 9 0xcb72816e987fd8cd45484debbd149a83594939c4246b15ad7ca1483dad2f71f84e5e88bd1134c22c23a4ac4a0908a3f6d3ad0a4052f322a0b584509ea0a8213d47eeb5ac2909cb9f)))))
(br 202
(br 90
(br 156
(k 7 10 0x1731df4a5738bccbe254b2a52a2945cbf8f9a6780159252cc021ae7c9f3f3ed13f3ef9e2e0a36cc249a5af8415f22928f8de3f30627640b7a7f80f0097b8058feb79f9828120dea57c425075d03)
(br 116
(k 7 13 0x14a25dd8b825f1affa7cd416b8dfcca5a90103ffc607fc3dc63f327fa94615d7f31c73faa5115774c4b12f8d2752063945c12011040b94cff686b0ff8180703d31d2d61ffa99f70d62e0903fe2f829f3f3050fe0e24e7ca43f90ade12350f1349f3f32d1f)
(k 6 9 0x1745d0100f71b1ff3b0162f71f024140b8781636762049d9a13c393a6f9055d33c6f9e520c2517b8f8141c04fc0d41c4e97ff74352713a7e0a12ba678a503dd019f)))
(br 74
(k 7 12 0x3661cf8168107616814d4e8023b1b3f12a6d0b2fc801c75f713340b98a58bf2ea008633e27fb4cda9290fe0497b8fd81f6fe617c243ff52bb26204fc2683764c78c1c56d92324fc629f6df20ecfc7d315ff0fc6271010b91076810d9f827099f8706c019f05b67a6858bdc76013f036020d97e5049a0042c95c420968be450b311f)
(k 6 10 0xcd164141103c7fc0305c15acc41e8ff85e6936b7103e0889694034f82b887505044fe0b8297a6b6fb2f30b5c69e63587f6ba99331013240a9f8b)))
(br 114
(br 250
(k 6 11 0x2ff8450b1b8c91738cd55b2262208e23e876b8e32238e699a0f989c47fccd02f661f2b644c4855b85c178766b499ae2d676102ce0500ad633a95921722622fb8808d2078b)
(br 234
(k 7 11 0x27e44de05a625fa050bd37c8989c5fcc528980a02b898fba06036162605b88132fdd298c8d4822d28113551858982638858f816cc045e81f451ff00b0ad662105ba0607c8b89d824405b30901138b)
(k 6 11 0xff2fc87fccd07f8bcdac6b930c4316b24cd2121e3486b0331e33b106260c4b3220c5640c9306cb616265fa0ff53e2fb316681b5141d4109036fed65a116a42cd566813b66d3713a501)))
(br 182
(k 7 13 0x71024694fa8c5b3a20435cf0b081cf5b96c2cbb115f10241dc5741ff0feb042514a14850934d867c308221e12ba624f8bec3106e260883f4c53f7a1383feecbf40dcc4e26f717de796574256fc4262a481e35187fcfafb8816b0dfe1ff7e20ac6d02e351cfb7b8b25f74a020b4c4e20c64dc64287b581ac5c1fed2711b0b3b)
(br 174
(k 6 9 0x17438db081ee0f0d8e532122e94a263f09f2fd2ee79765d2a6944e0c04078b84c0f059cb88bfe009a47eb2713b)
(k 7 12 0xbf4c75d9740123adab2710becba0dafbc1d2800f181a88849bc1cf8719f2f57610c25260b5d153aa6da501cf1301b090267c4eba3b8709c1b710835d3f1f4c57fc4290a7f6635a19c72622ec4cbf409f18e19d9305ae80870c9cea1c310533b260f0907262016b9f91)))))))))))
(br 116
(br 88
(br 84
(br 162
(k 6 9 0xb531d1c6302da405b4852c61fec7231ff8d6292d4b4c208cbdc4db50b6504a6e0f8be61ffa95f158ce0b59c8c0b7a4236a09377f0d)
(br 182
(k 7 10 0xb7507c8117705a38476a0a411da9b8df25f7e31d12c6eeec628d976a214172d7705c2da43789dcdd8e6411da81f2b52d54c1771a3b49261afa78c74da9bb1868f2e31687fb56f52d58471b687f423f1b49c66f5b50b65)
(k 7 11 0x122a60e9910de31bb180c8fba4d8c47dbb91f61a42b8c4d2d10bc62d1d0ffd66b50b690148e9fb8f88e31d06f3b1918465a85a718e87fe413685b481b634a3485f0bb4c7d88f1d1c9c2987898c2d05b28161fa5a88293630be1d93b12733)))
(br 156
(k 7 9 0xc60a4dac612461156aca299945cbf4a703c5b465911973423c70a796651f3b02e3b6508cb12dcb01a2702e1abb260f63331dd962641b976a0b83415ee8ef6a2283c3c48da4370dc34770687b186e0b492090b43c42d14638b4161f367176503)
(br 132
(br 70
(k 4 6 0x2cff600c2da51c0af8d22b11d63)
(br 91
(k 6 9 0x8f2c0a48f2ed423abccf217d1ca417cd0d0ed8806f183a6e0f89f8be861e112bc8bd0d2963)
(k 7 11 0x18c630d11cc6c207cccb0658cdddc11b1b0811b19486a081ca14e3e97737c1ee30b691d23a15bbb1866b38680f4731bb8b8670f3356e1d18d7a74cebb9b85e8796da42d07940addc1041eee47379630d883a614b50337770033705607c7d21ff1d6349)))
(br 36
(br 228
(k 6 8 0x328249329504cc099b1a4c6058c7a6370f18c341d0af4cbba916a160d3701e20d375497a845a92fd6503)
(br 240
(k 7 11 0x2a7b6454a1f6505ffb33fc9181e53848fcd83e072123f3666047321e2328cb9a0cc0f1ed6d0ca3a3f97f93c4668246bfe298a796651f3b0dc1629e6c3c04b18681b8ee68ad94cb1dc1e2d2631a4c61e048683a9b2294a82caff26580d29631c6fa2b651f03)
(k 6 12 0x6485cb502c1e1e2091639a2e769b18c05878b4b2c52bb82c3c1a539a59aca0358c0b69022b387835a445632b0d2cb4e1a4c63b9a7eac903)))
(k 7 12 0xd0e55f6b51dc5b321d82c3c3b018bb4936528b43a4d8bc3c1189794121a079619a6c159fa8741e3a78c2e090d0363053f486b2c1586b196a3097ab28186507e99a6c632d5940d245ae583f4299b091040d0fe970d29b498c30da8f25eaca0626f2c0f63007a679654900d3607ea6d8c3358c0d36edcb09d96f7)))))
(br 70
(br 92
(br 111
(k 7 11 0x1b53482b585ec29b85c3c0b523692d6b1d02c4620947961acb5bd4c428282e2305c9e685054700623828b8461182afa9b48852696d897962015a6a65ea029fc0417cb4172f82f2846a482f265b6ac6c20de4c9206f270a3543fd7cff46f8f50922e20af85f012323da80b818285a85709199a42918176b05476905ad6516377)
(k 6 10 0x61631782c7fe2c4a4c218c23696b2d0b4c2162d829c98a2d2be107940e2e5a0ae145ae13777990d6a61148c6b4769052a638814a6217551c474b690b0ac37a998dc45169770f))
(br 86
(br 97
(k 6 9 0x4685a0e196356efe0db444e3683f68749441674afdb287e89d9c63138b6510fe8b6ef2887e9cba2ca1bd3)
(k 7 14 0x4535905941a6b2d3a21e0116f10a526a4b6ca0172f9f50fdad9aa223974cde1e3ff1cabe37d61346c466cb04916f0d42ee2ca0d81fd9609bc17716559d10ffc24c261fca2142e1e2fd901149810fc4521e2d97ea8e2c11b8a422d6ca1fa270b))
(br 90
(br 97
(k 7 11 0xe31482e36990ac357f718562ebf8fdb4c0f1765a5d1b00e5f12d99671c7d2065fc7ec71b286f4c0d867a42d99671fd0309e2535fbbf98a62647eea37eece5a9441717dfcc7ec7f2883c37a667d614806330ff82d7c60025d1fb3382cc83f6d96a80ffe0c0b58787e85619cb5fdc634ca4e3488fa0b3e018127)
(br 101
(k 6 10 0x304020b8db8c0b46dac009b8ffc0463bc26e366a97c43d44004de641b86cb42fcaf887a885ad63fa060026f323ff0fd)
(br 107
(br 132
(k 6 12 0xe30d70a390513bc2205ac1ea33a46752c409ff8cac0c0ac413f70bc5ca2d69379d0826f0215f19c7220a93e9fbce82b6b20c09ba4c0cea9b78c4f749371829e3911f472850533)
(k 7 11 0x3705afed6397a54407e74dc3681e7434b5bf96cc8ffc0d25ad6fe360153a8129115ae5a148fff8c7f41154e742b1fb93a1251bf71c6a2229ffc7ef3a67d60296b37811af8c0527ee6f3a0fe526ed7323ff0fd))
(k 0 0 0x0))))
(br 84
(br 97
(k 6 8 0x3ad320451c9c359682d9413af824eed94b5fc7ec6500a1fb650fd38d624f6605a64530d81615f1b2819c605974da11472767)
(k 7 14 0x40b8c7fe1ff86fac5d1986be347270a416bfcc8ffc1af8d1c9cf48108a647fe40a77ac41759386d0fa914743ff6b3d1ac5f5b87d43f72fd118be0a4d0d89e056c372d80a2d998fe85b33eb17e64358b84cbe360da11a52ea39396858a60b5a4df6060fd1ff8a6031b77))
(k 6 10 0x24ea888be2816cb54110fa99f589e638888923eba25a114dc1711765aa0fd99f58e21fa60892e3a2b638871d11f503dd6d23fadc5e20bc704b460817d606d21f52f3d)))))
(br 76
(br 86
(k 7 12 0x168967e2489485eef2c619d896a104cc8e6c16af85c0b6f5bfd6c2364d859d2d10e522c674de82e364d978921bebd3f36505c6f942f0407ea44e30fe9c6dfeb333ad8cebb1124b50984cd8681f0fd758e34d6696ec53668ac6456a16de0631b2d6105ee1fd75b19d7625a8ce6c349b488a99bb50b01)
(br 90
(br 101
(br 159
(k 7 10 0x9b0e366d186d7cc24bcf0818e12a7a50a060fcd8418509a6c3c938b2dec103dd3f3046263048cec4109cdd987d276090a9b010f8104bc6166c4c2b1d4365fe2647cd1a752146c137ddd03b5)
(k 7 12 0xc5f92719a775a269bfc4d2f9591aea56e682b270ea06deadcf0bf21cbc81ecaf8845032b4ec70bc8ac9f5442a48266c9f0ad7d9b010384d0107a285cb43ff1e47fe1c8681856c108c2b910aed6b4ec1f4ac2bdb1f584e185030b80225bc9ba337d1927e3))
(br 107
(k 7 13 0x66359381eb5afe9d0f2fe16ad6797f4ec9948b30835220c29d226d6fe0089c2581b4ce9b8608181da426805bc55a348fa93e5a80b595a2f32b4e9b5c158a4bf97a1174a29682688c3fa663b01bc8067f2b02b037f72f48ffcad148043b2b0afa4d21a118f2122148db46b04826923212c4b1f15dec892ea2b0327e3)
(br 97
(k 7 12 0x19aeb2d4ed362582e4b20949c62d7d270be0f35a9689224bc99f8c044a8183383d4df3225eaeb5a9da6eb41e78c6717234729fa0823fd69b01ece084933f18b404729ca5eab30e96707a97ac88fa35b8caed4ec6e88ed522069bad6503b195f0675d179309bad5f0b8786fa0ab43380ab655fc5691af88d6b172d1b)
(br 99
(br 84
(k 5 7 0x125d26e1eba5ae0652c9a67c62499cbe0febade42f57587985f9fb52d)
(k 7 12 0x1a9181e1ea7615ad42b911182be34eee81a6c4d258034b269482e3607e69983538e1494d713258269f8968bee3797d00f4133094461689da81322524e2f8062e0ce06fe170f26c063fd00d940fe93709dd6428f2fa329581f1b78593280f51767cd677522b52d7acd91683c2be36fb030f248be8af8c0db3878d50f0f5209d9260f9bad))
(k 0 0 0x0)))))
(br 92
(br 168
(k 7 10 0x1b2d54ce30b664e53f8d8169f43e56a1aa6d26f83f466f287c82b1705ef58415de8681e1d05d84a469354172f30af983233c292a0f5f411243a8a5a3c856ce0f50d76a3a72b4cf2290521f2b56b61e365092ea0b1e4690de3b1)
(k 7 12 0x38f7407cacc640692719661e6ad2b116a3fa08820d87c8176a92386cc1f2b535695893801f7bca29190f95a852b50a4bd70d961654d9a0a43e56a411663203e4653f40787cad49d240c8780ec703e4649cd48da4719980b61a4c880b33cdb1c1))
(br 84
(br 74
(k 6 8 0x5a2f89b1f32d444dc48bad4c48af984a4de733e30d26c925f12eeb0d13f1b080bb8c347fe9b6b0b)
(k 7 11 0x798ebe30926c790fd5a8585a1fd9c5b7a296103426bb8349c0deb00fd06f3ae303b538ce323330d5305a9186ddc2f8f9869b85f1798696cde581fd07f6f11fd272336426ad63cd84ecda3d42c9b2db305ea0691f180686c8c0d365a1f205feeb035323ec596f57586b3fd27b82c9c8c030d8be1a0886c5f0d2d0bed63d0b9bb569))
(k 7 9 0x1ca9b7580379d9c10249697a8180722de2cda62cde43f5643aaf88c3f3365a8f3b25aac81d685806dbb6a1f9ad4bd40c4b4fb44060be521fb8722de3b6441f907ef4564b37587e447365a8f3b25903ad0d)))))
(br 58
(br 86
(br 99
(k 7 12 0x208824fb0501e77220ee477425c5d2c9a1d8047c0ba08bf3f6025b4821c87dc5cbe47ff4b97882ac4cc37be78023e059b02c7f274ff521217d89ce26a2c8cc1b270cc150406d675fe503938c2762f8ac673602460ec145d9b4241997fb0c0d9d828b86e0b82a0b7849070dd4a6ff0be660a1fa309d8379d9b0147)
(k 6 10 0x3c937f014ce2e36c226c6a4db6888ffc13a7541230d4ea8ed237b4ca43c410394733171b0b))
(br 92
(br 103
(k 6 8 0x681a9f6cf01e0a7183c0d07ac97f8185f990d834209fb86c3c8c6b03d7f41b0680a1e820d62e362f85c36f51c6b1ff86ce30db1)
(br 97
(k 6 8 0x2718fa9c63302e5a837a0d8bee2110ac7d43ff18b405ac17035fc170f0ac67138661a03c60b83bc24b1fd5a4b6b035265f0ba096b180de3b1)
(k 7 9 0x1581588f1b5811453f968e8921587997c0b878ff8413f96803c60f090d03cc1582f1b7a214dc5a82d60b43ccad15bca1ff80a98ff80a713e882461396088821e6125f4374606cbc41b2d6b6977)))
(br 90
(br 97
(br 68
(k 6 9 0x2335bf8121e0bcc82d1f52dfd323a1c5ac410fda5ca43ef18fa2e7fe700c03534d817050199a586b170fd8fa71672d0d26c7d031b)
(k 7 12 0x3ea1fa1241fb2e522647d41f50bf446def7e65a16accce33869d25f717b93f181b490883fe1e0464e03c6394bc4011f5698363fe5a0743f5362705c3b3ea13bb47ec2fa7c8bde5ce313e994cf834f94b5fc5207ec179769948036b24d04b46c0f325ca425ccc5cb6643f9067c6a170fc10cf7a1688d0f16afb8d7c40300e747733071fc66419bdf))
(br 99
(k 7 11 0x7717cb40af7c023f675a6dbc15f1cb87985271bb82e71148797a4f87e7fd2b3a120f43a05c7ec6e533a3fe7287f2f115a48a3495d00c7f9b3482ee20def4ae7cbd12c7f055d1fcdc34b7b96808078bb89c6020dedcacd41a4df65a0de34fe5e2021fc0c7f9b1b0dcae14519a5741fd4b93fee9379f296b)
(k 7 10 0x8a1589f8c7fc104dcffe104de1605c61206d0216cc8ba4c8d2365aff0a104dd3a1b8b40d96c2bfc6869a0c083fbc624805fca5ac741b1a81e970f30b42b4c85a370a356b0dc1e1b8fb8d40f850977)))
(br 84
(br 66
(k 7 9 0x7fe06cb42c3f9184b9d470d0360d8ff9181659470b56e1b06d5a8edf6ee0605a2606c2d0441b317c85492ff12c6b2d03682161184b11a56ff47772704137771ff85f771b09e6be5e86e9e6b79d00a4f36b7f0d9b)
(br 78
(k 6 9 0x6c7fe07e83626b8c5a4e460826e063ff0d66e3736ee3d0330fd06f3ae3035338c564e92e67d626939182d5f06e2f36b7f0146b379d9b0d)
(k 7 13 0x7181381017e51066f7c9b6b2d0b1ac718188336167a0b57dd7a1487ed376638c0d36cec238c7193de94bea1a38cfd5851c3585852996112e3e24af41b97f8160989c67c74a7eaad470665fe30af4bf54c343f42e9681b936125c7f370d2b47fa5d07feba822f50b9bb1)))
(k 6 10 0xd888a524bf20369293e50369222692d092521ac0da4f43e838af88823692be5a0412d855f7183c243fe0032d7f1b3886ee32b6b0d)))))
(br 92
(k 7 10 0x35e19bce207e8bc414bc2907e85282719e452148083f7010fd6b610bc6b613f017a88d185ad6ee0d89645234364b6b0f37c8d2dc6dacb4bc07a282520a3d48ecc00c9ce3012302e366a8782a385b48411b38d843ff0bb1)
(br 86
(k 6 8 0x9b0d6ca6632904d68ec209cca9bdd354d61fd58982011bc023e059b33037a20d6bfe01650fd0df4e02aff8b645019b470b)
(k 7 12 0x149e93601ee83c9a53ec0cfcc3c82a6d621c56c05790fd331bceb05470b1c69b16dac6fb1adca9b332f70b07ee1e4ccbdc1f22971b581fa16c23b80d9febbcde586b1acb4e3b307c82d6b4701b230f91141b6b47030d61b3716cdbb822efd80c8d363fd88b376635499178b5939aa069b470b6901)))))))
(br 76
(br 103
(br 88
(k 6 10 0x1ee2d01170940647dd8f222ee20054c12e947c46e2173307d34ec87c02a61ac3a961fd0be254bdf7137c25b5a1d9c0797ee98b8187e8505ee07b8f80a980f71f4d9b)
(br 158
(k 6 10 0x8b52fd0fd0022e2b4323f008b81ee9ba2b21d57c3a8fd15340c8fa1cbaac92d7c6c48d3875dd6387e6b437439a759ad1907587590c8fa9e226d3c186b13011721)
(br 109
(k 6 9 0x1257dc42d1702d195f007b2ad03de0d4cb7108ea115b1b43626ad844b45c0788cc2321126ea06be1664410ec818bb8ef8524d8522e1ee0696d242902f3ea795b0f13f)
(br 179
(k 7 11 0x147a607b81efd23a1b9e5a607983dc08a9f18eadc043eb4c5c71a69c474a337db90800f07655a1e43f53706a6089d4fa2e0340d115f1b01a4a233c820f2ec89107897a88d646b215f71df34536911e43fa9b331ac84388780f7117c6dac2292842bedf796f1c41ee79a33f)
(k 6 10 0xb72f72497e85baf8d9c694e3232c45f2d630de2e6cab465062fb8ef80f7024d1d94daf9697a92421243a8a1ac042149033018c8d9c2e3bebe17a04d387ef8df67dc2af463612d1799)))))
(br 97
(br 82
(br 156
(k 5 8 0xac354bc6b24889185f26be0951a5dbec9808a48184dd45c498181ee1ea3307)
(br 151
(k 6 11 0x46035912627060fc80f2401afaa9c463212e44010304a06ea04c32039f0d83297260084ab21fc4c648c3d41d634fa720ca5998350cb241f8b8d7670403ec244c17398387)
(k 7 13 0xbf0608c59620235a546b1d0743dc0884cce358c91af8d85201eeed3b5bd69580375b7afe07e5652f5c292f1ae5ab718d26642c8060fccbec96ab76b03f35b0fba0961eb2287ed2b93092220c6fa9243f68fcaf8c16202260330c491f71c07bb5ab21f6b44fcd38fa5fa27064c8fd62258e70c391f44e0c2d011261f959ad197517)))
(br 145
(k 6 9 0x9d41d9c88832250052eac5deb8e473be9583ffab03dcaf4c0bf21bb79a6bbe8fa56ce2e00602ce2b0ac9401ac98601194b07)
(br 75
(k 6 9 0x34e340e1ee15c989701b735c076305eb2e078e9d5969d60393211910fd17a9ae558aca666b8878e51b0ac821ee07233a42b6bcb9afa679930f93b)
(k 7 11 0x5eee36e10b9a07b825aded2b170d64a0f717bcabee2762f45c3f8b958d1335a2d34bc58b82f53b02e0f7e5d171ab3f0851b7f0938763171786b03276be363e8763669ba8beb80f1035bf87fb380832176313165262f19cea2e960e22c3c48b00cb81e0103c5d23ea17c1f63fde8486b392e8bd3ab2d))))
(br 99
(br 145
(k 7 14 0xc70ec3c97c64942b4bc43d52ce4791e59c5610bb6b2194b00c941cdf1f8b411a98e9255a22c3ed8e071c84a689a5f90672e67094846727eefc87e67108fe810af98cec57df4d7044e6a4248b4843300cb1ad59056df93be0b5f59a2b3bb535c0fca125b49a2b334492bb50ad7c3cc6f458cd973359cec2d03ab17)
(br 159
(k 7 12 0x1ccd190ac7c090fd581f203999f836c66680e378604807333f6fec97d99a07209a70240c844c3f8499c394d1ac1ee0f920527d5f07a9872290da68fb785a4d2981e2c5f0032b4907b8be0987b9798881f65f2d0cf5607208d45f0f74b71)
(br 117
(k 6 9 0x10a2b025fc2d0e54c72a5b8af8d27117f4359087f6b6fb72b37d3e19d6fbf4e04c7ecce5b322f77c6f1ad9c2921b72f04c2d9722dbc2d4580c853b67ab17)
(br 194
(k 6 10 0x445f2681e143598cd70486a0edeb0610bae324dad0fe2dfc2f844bcc5f85291ae070f71ae9a1775bae360983bf8824cb5d7cc13b35f2d)
(k 7 13 0x360983bf81b493348212be0411b04eba640efe01dac5cd75f092b70ac7db55b87d8b8072d0925bbe0e82f53b480e362b176b0ac3edfc37a2c5c178c8667ee2be420d7ae5aadcac079ef8436e5e2e0bc562e095f2993)))))
(br 107
(br 90
(k 7 11 0x259b8b42d0f701f8c0f100eea4212d527242839b803c44c1de4b46f13593e6b210bd79072d7f2145a1ee1e54c111fdac0c80bc83f1bff83701901072d7f0a3851bdd4845a1ee298d62b07e3e9)
(br 92
(k 6 7 0x719c61bb886f942912de45622b89a852211ca42729491b8c3dc08cb81ee3716b8ef47f6b09)
(k 7 11 0x1ac3fa03ccbfa225ee0962226b7883f183f8983b5cb4299c4dea0603cdd58851590baefe3f83abfb487b822bffa5c4c6b8ff08a225e9ffc1e6ffae020e15a49451171210394d1341f8c1341fa48b588221fbae5a0bdd63228b018dc5b560277a6b7f7184513128381eee339126fe07085bd35bf8d8194f749845bd754dd72109)))
(br 93
(k 5 7 0x7b908085d6dd1494ad37c037129064ad752b422e242be12cce7dad09a1eead852d)
(br 82
(k 6 11 0x6b3e81c5ec99acbd491b1ad262f7ad25c42f8d6fe324d304063583fcd7872f47f6b75ad1720c1c0f716905d7a6b1f51a55a1a6f4d6e20f311)
(k 7 10 0x4b0f934a9887975e8d63f64280da40f721e0d56b72b10a7ee4bcd1716c0fa3dd7dbe5d9a6f7945f0b97c8b7468bb5b8916d7022bed7bd6f8110f91260465c3e6b4ce2e3f60787b85ea11459be6b69492d)))))))
(br 88
(br 156
(br 92
(k 7 8 0xbd64430da8bd47cc731f343e63809b51f3f5bf307246cd0866e451fa71243a1ca1886219bd18960be6b5842cd084cd04640b8498e86610c2225ea5ab48220fb0a8c66088225e8a412103)
(br 82
(k 7 11 0x1e4642463111d022330300586d427ba7cd246370221ee090da307c0e8481a08be21d688398103df842e9ee3448c07be72adcbd1f5b104b268c9487d41708c6407a207b80e98bee0ea7b88817db1c9bc23d13f0b)
(br 182
(k 7 10 0x6385f506e3cf880b694888616c442cdf2484f70bd30f0f103e69a7bb7c2c058887a1ba204b7ada97e8790b1b8be4d66918424e89ac2540ea858897a80b1130f7d3e168fe8c219cac430f5a33459ad62f85ee856139130d8e253323)
(k 6 9 0xb231a43f660e566c7232a47ed40873f6a1e134b41e8a02e7e1ed61be225ea69d882e19308bd40db13f0b9107dd8ecd0db41a51f0161e20744a9acd012333))))
(br 84
(k 7 13 0xc204f242c0ecf8b10e82dec4232308f6690b170164f8e9080c1048c3e4450bf4e47c412282e0e6c4c246b0c7473e168844c1f48c0c423235b08381ee032d466104fec0c41184fec39759b231169b330165ee0160597be8c88399b33b106e610597880b4d09b52fd26c0ea6904cc8c10c24394d4502f8dec7c910186d2502f8463417b1953)
(br 92
(k 6 11 0x3e4094347d5a41a4beccd72ac62d143fda483dcbc04d1869f8e5068d686d207c9a4244b3f170340610e1a118eb48c27e1ee1284838a71a40dbc69618c841104a62c796f1f53)
(br 164
(k 7 12 0x7a0d41518f62101eede9e6161fc43b48fdbdec348fdbc84698b016de20c5898486b4330813690b1ac7b410f68b68b59050c2b1ed04d6c21bdec20b790859f9221f71988682087642c0b990fc861f4fc5847d0b3909171162127cd207c60261c16878b5c98850d3707)
(k 6 9 0x562190547167e4d88200d2c827e25f6104fc44b2094c5a982fd9b004d1868f22903dd3cc2d34fce303def576411781ee090d536f1f)))))
(br 82
(br 156
(br 84
(k 6 12 0x2463116b056d60e3586b79370fb07b8ad0f40fb18cdcea9ef7609d2888391909451d18c0705104245a9aeec45841e8481eea520e986b5f110b)
(br 80
(k 6 8 0x11441699a4ec3f3d2f1c2be1702e7e5e2c57cf40fc9e37ad239552be178bc99c858252f80b2f17168d824173f0d)
(br 92
(k 7 13 0x2e1f56b0874046345cbc044bd40f3bb0d056af83dc8cbd4bd079ddb08170f8be17ad46b0875ac4ba30f50240b924447e5e8a1e87f43d00c1eec1dbd01b6f030b979983ea71985e1cabc46c39090341)
(br 60
(k 7 11 0x4fb1c3d24daa8fb6c8580dbb20d4d38b20e7553c4172c9982820878a7d7d422848937f559a705e4a663e05eda1711034170b3f114a71fddeaec26443c8521d0b8b4346c3d076f40dbb0b4bc441e9482e41db0903)
(k 7 10 0x8b6e1a6961e2493d1256207eac424393f0f40f7d572c7d85e3d0230217a057c7543d08b5ac53dc08ad8fc08a29ee88585f119da904e50b00a9258849627edf20180fc10ff94114f56b0fc49110bd161)))))
(br 111
(br 92
(k 7 11 0xa1ee438145c14e0d68d35e8fe3a12794bdac2b48dfc699fdf745e1ca925804520d4112639c1331903dc20de837856b7f0ade5248fe170ff6b0d69308f861905178719c9a1aea49632825e089fc7f3cb941ff463fc385a178ca086b487f5ba48d65fd1fc0b6e2e0f326376f1044117050d0e5c16b613f)
(br 84
(k 6 10 0x1ee0ff049e43ea0b08fe7905b487f630481fe97eb587dd741610526bb10d62e5a490b1317b466b17b4641358498c27f5c0b87e794ff628205e21f362d6c22493dd62690b19)
(k 7 12 0x1605e880fe1b463c97b4a7b87f168fdc821b93be05ecc518687fc1f212a9e3660ba380da70c124a50a1a0b130d603c4bc2c5c0b413f01ee7f3f720842b48bcfdde416f283f17b702fcabf91fd10e6b173f7009db8b97a08682e0b87f42f413f05da42f24049340f7950d03dc2c0682c3dc7d41131f6f)))
(br 151
(br 99
(k 6 10 0x37da20982e7ede0a1e5a53f271ed80f775a47fc61fefc38f2679203de8c3f331bc1705873b)
(k 7 14 0x25a2c9126330901ea2609b482b788a11b267c31888c6790f51f44659451318c23f43f47a631118c3d5ac4984812a39f330634f71fa8261e2220dc4c2514640479022c75f11e8221f23200c04452397fe0c8303dc170c35d344a4632d2763584382b7bc83f07ecd645691707b9d979920c90f909b5888083587c8c982053f3b61))
(br 161
(k 7 10 0x12eea8a6b6909202002321f276c2378042c24815bc693b0d02087c949d882020994e7e2248dfbe209db4802a0eb948686b011626b01130042d1f55bb485849161912c4b0b6f10e6b9f30de5e82610117d1f4e5bc2f2417a3832054b3b3f)
(br 91
(k 7 11 0x1c2d5359a5166b93df2402b48fe22c2bc80f7bd208393f05387242c6bbf86b78d5e135526376b093d77f0f52087d1b9ca28fe416108a5a812058c3ea16020d3c6bb1a426fe3f9ee38e107a905fc19d2a32130145d71e4794f71144c8722b49c83c83f4fc05696f18cd20f5144c042ce3083ae997f0d4d)
(k 5 7 0x1ee7643a8c2d72a08680f703de7cc826386a723e056f0b))))))
(br 70
(br 80
(k 7 12 0x1927105ae27a1c4bcf2299c4f4391c4f4250c09979eb19866f7b2a6298fc6ca6d4c7e37a20d81b196903dd9055309a7a7e0224ec4d23fc924c0a09524c711c9e88929306f27a2b205d3cc9211c983f4cc0b917648dc703710b)
(br 84
(br 103
(k 6 9 0x5f1b3883fa3024793f5fd08746820980a7b3fc90fcf640d1ad9c84d9fa682f9c828f2bfa41531ac8ae27a1a4b48a1799)
(k 7 11 0x36d63d09af604dacdc2407d68c8a0e3d06dacb4113887fc7a523a071b333da88b467a38ed413a33907ade2291ff0e308e9ac4e456d6860f77766790f6a6710b43f6b33899da8168dd985ace82264142d1b02f1673d116b61))
(k 7 10 0x264863d4587ae21bc4412f10b47138cfdeecfe3fe03dc1426716b1d02e3d05105c42dbcc108c320a02e340b0fd0c21e08d642de3ac4bf42f45c44d0d61f20a07ce4c5807b5904f43583d8e7a1c57f43582a080f711359e724e40145ce3a214f4805d1692f0b6f3f)))
(br 64
(br 92
(br 97
(k 6 10 0x1c051b06b110660a0e1bc472f603948d87c8c8051b3f0520e568660b0e14a08791e4043e4051fbba4cdac090086ed54c6b0b81c1fa09ac3c071323f682588922b0f96b2971)
(k 7 13 0x5c171b06e72e21246c1b9cb8b581b050d7290085c361f232691f872e21286038a62f9410fc171fb0cc6433538703dc0152cfc5c03e525643e07bbc84b871ac3e5a54c079adc7e82088e42ed6e21e039051b1906c05173f0051b17537b2f))
(br 84
(k 7 11 0x3ec2e0e1ebd80e526b8125229bd9bed04537183d530fd87b3ea9729b51321f21b08b5b08d7090f7441489cd8322489822e2d6863887f4d53f8afe8715fd0fc3f5fda320443a34137d6ce437d91f443f9b359e8112285d26643fd70b)
(k 7 11 0x883f72db5c4532163d3781fa10c7a3f34fb0ac6f815b8f7740c5f0399a7a66e20f49f61f24706414058fb78160f902c1fa66e27e02c7e4f72cc663253050660df1c0d0c07eac846661aac63f3dd0f6d42f33030b71df)))
(br 80
(br 156
(k 6 10 0x7a3fe6b4305c664110c663fe025bd41fa08e8b5868397682f8f22639183f43d4985f110d24472110fd5902f320fd3304599244e764069cb797a5bc7030b)
(k 7 10 0xb61611a181a433b01b0d6f0924f71252202164306c0cc0c0e369ee1bb20a0481b4f76486cf805648770e411bd92d600d92de3fe1a1d947ca1dc387fc0b46cedad0c64819666f6489a53017b0b69))
(br 92
(k 7 11 0xc21690c870d0b84e68370d0dd0c6c3d03df4c8630811612f10dc3d868c3275e612fa0f424860fd9c6cec2020dce417071b5301c433e81c374603dc0deb968e81f61fc4441496f10e237a1a05c7d4723d10e3ebae861205e20e46a98e874888b94d0dada40443cc171ff0822e121a0726f461c84856d6860385f2f919904d61e2d6171)
(br 84
(br 156
(k 5 7 0x18fa216b5ac50c2d613ac3d046c744110fd0b)
(k 7 12 0xb41c241b610246b87f8da18d74d00c1c073d05c36860b86c2da40b0b4d261071ac0f735904668faa296839370f4a4412d43308eb030b752916487e85b399b0b0900a0618c5a866105cd8d898116b38ce30738ce424492feaf472864c859321b0887ec38ec4e5321183d9811bb676117cfe2116cc4367bd1acbe825b3d53))
(k 5 6 0x1e8360a59936030513039030b03609030d716f))))))))))))))

set_option maxHeartbeats 0 in
theorem closed1 : ClosedState (140 - 5) 279 (0x10040006100000000000000000000000000000000, 0x411000490010000000000000000000000000000) :=
  (br 159
(br 117
(br 179
(br 111
(k 7 11 0x1151672bc7e306f72cbb11ef03b9b046eee6dc318668c9518c66342f902ad32a0a8c879b5841810b054b9b74090257dd8d6feb93d0919c0f53798fb5417ca699ee40f5338feb9950c8183d1f1083022f9b90d55ccc08aa8095d152bedc6b0486746115781967b93d00a2a3d81bb204198d00b2a192f94b21)
(br 91
(k 7 11 0x219cc0b5d2acfedcc962abd1f02204871e0590da4f4238155d144bb5d735938c4df4936ba864610c422a0a82c654da1d59fdb811d53523e0534510c8aa3e3fa066c2187a8d47a1f3bb13)
(k 7 10 0x6938d548634c843471db87f6c9810b17a426a0567e13550554bb70230225b76dc841126edd9c2c2ae3c57021ace36f3f108413ab8f11b2a576e1a158958f15c6819034db3804547142caa3499c332beec69a38fd03347a61173213d4f)))
(br 173
(br 102
(k 6 9 0x213f4d0b0cc9a9d0d12a3586bfe8d635da8ba42356f31b07ec61adc47132f4974713f07c1f4d132d0139ffd51bd3cc3b6b4909)
(br 88
(k 6 10 0xfd0d7e279aa85571c7157340faaaa48d34d0b37c0fa9fc088f3327895bb084cdc53a5a1a328261a5513cf4c0b490fc2a9f968460b4912a87037210c16ca73026e2cd55c709)
(k 7 10 0x1c43440d3b3c263e20436552c328687c1b3b03354816a8e21b4d0f10e37e55cd25cac0daaafc4921b157e08ed5a6aae20260438aa83cc5506f44e27e3e2458aade4f3883549517f11f0aae21b3bc711)))
(br 119
(k 5 8 0x8d0483d05754244c0908a682a6b003192e44456aa15211b)
(br 113
(k 6 10 0x1b04356052e8195d1b11b6e254ac20d5e986c3412e2060127f608a6dc8af24056ad95360d8ab0a87ad98092f98fdc71c0d2b2113)
(br 191
(br 89
(k 6 10 0xcd2f968dc846bf0858e27561729e2ace819585c819584e819184eac346719f541a11dec6b2e85456071a0ac353c35e684dc4f43f1558e262a8882884f35ccf4131509)
(k 7 12 0x148c6f33545541570c143e8e02a78236b0449d0935f79a26b511b33470c788f03e6339aa33a71db071cd6bb913c3b1b38958194e6692c066319ce8a225908de48121514b3f60f53759a07ad3e892e096b03207aaaa033b606464713))
(k 5 8 0xa02e495edf10c240c02e7812ce02b241fddcb1c0c646c1504b8936151561ead50913))))))
(br 162
(br 176
(br 102
(br 100
(k 6 10 0xd4350f88c349a0d48fb7ab3a6891c3521106b1359f16b025a9a809f82bce94a3fd74a28ae166a125d8171ee60815067e2029aa5d82a09ac390bb71b)
(k 7 9 0xc1215583f81024d62c470cf4e0f9216f0120d90f7840bb82485bc1427dda8360d819081b09204364086e7c855706ba0343cc166b06cbd239a849ba652a8131ea165741b05b5ef196ac811a8fc481114d5dc169fcd4247d1b2101))
(br 87
(k 5 9 0x1b002cb523287da041c03e171e9732edd58086ce5e2407dce8bb51a5a74823643553d)
(br 82
(br 114
(k 5 8 0xb339c8058e5e5bc142fd3380e759caca89de102121a889c81ddc515581c81390b01)
(k 7 12 0x2008f4113989408163a9e83e470044175cf393bc0b1e94e3b9820c0a5e2431c053d4afddb14417ca2ce40e5881cfc43fc1b64fb8e0252e61a0038fde1f404a420f2d4420948d40b6aa0f1c0554206ec6a0e2580b7620a799cc48d807cd5564040b1cd444083881071f3078808f9762041c03b6b54e5640d9c80b81071f898f))
(k 6 10 0x21b28e73d730123eaa02c04732a80d834fe0479356c4d53f358907102123bb1e5c0fed81f5763a79942eac078b2c1bb18901b2e148daa8ddbb733d49))))
(br 182
(br 126
(k 6 10 0x1e99460a5c3642aa06f515547055cbaa816cade0f5cc1b5551211f07aba6503642aa0a02c1ae62ecf65c3d2e4346c071ead81b2106f7c0d023732e1bbb4989)
(k 7 10 0xb242e78236dd01ae6651d8591b890814bb905c3044908a9a8594b0bb89d9411cf760a36104411b0681a42158981cf173860fba91202ba23e510028f987c8ac4a7db773e742ad7c1b3d09740c5a3d3ec8f21cf1f67))
(br 188
(br 126
(k 7 10 0x550259e2ab3d182252ee58ebe2a809c711224890905d5aba481e25155956ca55aaa256c034fd8e2acfccbb6960e77296f60583f8b29cc3d44080d5e38650d01692aa0241a9f2d31125c32cbe788be81d9abb9570ca7e810ef5e7f1fe7ce8c06d569c3f3307a671a67935be312962265ce665db3921)
(br 206
(k 6 9 0x72070b09b3a86248d89640839340d8a8727a812e48fdb49674fb11e8a891fe43d41b6f3102ee5c8e54e36ce6385440b39ca6908351fd8a88adfa03c4156d579d07f623d6c9f6aedfae74d33)
(k 7 12 0x36ce2a0f115c0f4846c1c5736ce59cab1ca689a07ed51000848aab81988c54d44b1b0662b020e12e528dafdc91cb90541577db5728db672ce558a7199f88438e2a2ae248915172816fd3381b1242729a0122aae0711c4eed94f72ae6d9cb3bfa896470a71589070338915224e534db038a7db3967ed3f)))
(br 194
(k 7 12 0xb35cb38cebe1343c58e41d58893f0ce7e33e79f8b1c555cc330eec206ec3463a8b9ac83646b0dce0c17c8d87eca760cdda7e0d405de8901fe02ab3320c873c5403f7f53d8be63cca761fe0ec6c07dee41ea365f20a80ffc321bb83670861e23310612891506a3f9736dd43f81214d39)
(k 7 11 0xea7bc704f835c8881fa699e0c555c0702b060be5344090a7acb68ce2c93c890b212894d7f9450b38609f29759214f2f9b9075c705f29a673b0ff12e1b11056060f54e42fdd8a5598fe386ce19f3c555c5de785983d564bbcf214f3905)))))
(br 152
(br 111
(br 102
(k 6 12 0x231fdd4a54180c830c67faf04307aa7e2eed5ba21016cc579e46009121a0547670899fdd11c2f9233f08f3e54a703fc39338280bc259875396b412319)
(br 179
(k 6 9 0x66477302d541f3a82f95dba92e54449191d9c5387a875733308333bbc92ed0496324212d447e30c8c8ece0343d41fe331d5040d4b193b)
(k 7 11 0x4211ec4b60c90c48182a3463e6065044951b7b1384e141d555197127608e23d180242a2e6006d400dace81080e883362a2aa084635188545cc07982c136a0ec01a315d443d41642aa238e07d3cce0aeaa432952e8c635b952b)))
(br 126
(k 7 13 0x1f210167357028020d3b8b611814782ecf5047c1f88392f89e8f98082b990998055d008248f809980e6c41574a2518098e094699cb8061f703d1f513373630e4061f2183d216881fb35107e407ba288fbb98109c8c8953d0c8184ab78673d01559aaa366c514ae7955f5039192e5d425dcca90d38f87a39059755)
(k 7 11 0x558f012390d28d0e5c1fa382ac61e85418e7c04348604448a8cf1f209139a05330a33d8f02d86bfbc08326a2a16f1462ae8ab49180273112237210c925bc5145cd127a173127e2a8e1e83fdb0f59c0fab3d196c672d858686ef783ccce9f0cd1a183f0115559d)))
(br 157
(br 176
(br 114
(k 7 10 0xfe47108a848bf55ad84d7712a0e1642599561341f31f642462ae22fd6c090247e2c1c6946b39770590a88048ad6c3f44b80e12b31611c240eeb3bb2309b5026ac5404df83fb59c85209077725c396b1dc972d8fb01c113f1730b2101)
(br 178
(k 7 10 0xe65a884540587b2b1e31c7e405c790db41ec78093d2da1ca80ac88b2049e42108213540808ab68394d404548e0c008a88615073b64d7f90910c1b4d40456947c030ad6c4f2109a1a91902356d831589)
(br 194
(k 6 11 0xc86024f40955398da4d07e9a148890c081f44804ee9fa83fc1f31f017f2dd523917a5d14852d25f612da108e129090058a21894d3515)
(k 7 12 0x2e84c5a1e2a244ec4acc5d20e2714541cc4a04278738a01f4c8109ab0b8f01cae8c8891f0c8321f4d3f3b8022d09350190fa69f9de0454842ae265c2cacc84071e04744068b431bc5403158e439029d3049085c7821351525d0e9c8b02484060d404549702b6a028943dd55))))
(br 182
(k 7 11 0x646a06604193515085863b0cb280fca0d486a1ea4b83ccbe48f1dd6e971042d9485ce25f3fc9fa3510222630571f3425c4bf44a3c860be412e231c48ace85597058164be392e4fdb931d2c8212aab2e56e20ad2497210ac97395989072822a6e58e394b194f)
(br 179
(k 6 9 0x1034e67998240ad3c48814123238b947102123e2c87c760648c3e42ca07c2447849da1877351127e161a848aa6859092e473c7214f)
(k 7 12 0x3e1525ca711ce9e8970cb52108f65e947d2c9dcd1f41d87f8226742457542f941dca381d58c56746303fd941c20c55340d60c541d1c651f456548c9720481d50aade3f08cb8481c4bed82b1201ea675615099d016666502c6a2a0fe7b6666387aae447dc83d5fe4241f8ac48c70be74d1f57))))
(br 177
(br 92
(br 182
(k 6 8 0x59946a25c34caa21a8889763c692eceee11c7a2a650719cb22ca3c738382e785cca82e18c72101d24549098cac638a48435c40fb82f921330d191b)
(k 7 11 0x4bb3814ee0f8540c82aec0d4481ace3f72c71b12e0da5c33034371ee7e01ccefe34199fb3e247c710367e22a0cc6d7e0e0aae0643ee71999f81c198ca3410d38ce246c2573c0d191b0539))
(br 178
(k 3 6 0x134fc58e5f1f3f)
(br 202
(k 7 10 0x2f1d56ae0fc55c141b1b63457a51f0ab8d6306c840c235c5ac160146e246b0589d71ab276258c0db89760a0d80f4a3e439e27624e209a71d1379089b123e7e0840539836246c051571ae20e21a3642650319)
(k 7 10 0x3571b50de0642206e23642011278b890818712fa8f802ef1c401b50b03e6b7712105b3650277b6cd8a262189112449fd484fc4490e784ec4d98ce89c51021bd10087e1b8921131f0ba890840434954d06a8107085dc211b3919a7))))
(br 156
(br 202
(k 5 7 0xabcd07636355701356ca024d45d1b11b3a35c555b1877479947d1b57194b91b4121)
(k 7 12 0x1b5581f307f96432bb6a0ac2236420ec6c6a21087755455dab7419278b94410f8658e1a11216515c561587f9641dda9643e466b1aac431483406b281b035602d8db79a0360437976a1fd87f73a1f3ba1721a0b651737677810d60b815c8d9085ac6c081b1e35c523))
(k 6 11 0xaa1099e780ff2311c028d90c489846df0f8169d108350de08364ee282a3c8c028846ccd740500d331b2106b3a068db1c480d1b3b19)))))))
(br 171
(br 162
(br 188
(br 103
(k 7 11 0x7e73720e6e41c9987372dfa121c90cb9158918eaea90877273ce42b548e0a2beb0a66216e440c291dbf424b75a89e29efe5fdc3c4752f6143d410c2dc91e242fd1191c3a8b614205d4155f7856fd332f03ec230921d2f75856707)
(br 117
(k 6 10 0x1a0ad9c743a85476511d1423ba7ce2a8342b2a8ec756c2f0a80e60d5544853b2b1b0550f12f23415452135)
(br 110
(k 6 10 0x1567f7aac4719e675601a0e1b099824f90355c495f34fa321010841b7703eaca0241c56363a11e92126893fc59023cfb2d27d210d510373a03bd252108d8b1010d5189)
(br 194
(br 82
(k 6 9 0xa1289420ff0151d811aa2f38071100d1b07855087a8d1008a8a10d0dc48bf455854051f9e660aa5c329f81c8a6a10a3f6652b1bb9)
(k 7 11 0x17f86a1e22345efee4bf39985fe0f12f52248db511f4e5fb07f90b7ea1e20d82a6fd1bf624158d2243e4bfc3d475e706c7e6347994ed29b3c54cca40d4fc548d01d9c651faadc3e7cf6a4791f7ee1e21f9b71a23c3fcb90de7332d))
(k 7 11 0x2145e2dc08813931c5f1a4eb9c178fef6c31cfd6f9ee4ae5c0a856ca09ed8ff8db332343d56cfa33c8b03ce3a0a8bc154e958891127e422a8a6a146422a0bee5ce5636178435b2b2285e5c958d8e78d13ce7d5291d06d720bd4415338d0390fb1b0ea041c1d4521021adab9582915229ce563a448858115072d75)))))
(br 100
(br 194
(k 7 10 0x19c0a9cc38210f53798980ac0a7c8b97dbb0fd466408d4c32991e7eff215c690c2851034fc84e56407c8d81f38504ee49d02ed59cbfc5c9047f609d38688a0b045b93f35150bc410ff90a0f13b0f907fc546c843fb3383)
(k 7 10 0x3a8e606ed42e0dfc412553ba1628b9ac8e67203e307da1d41f8ac0f688173593947075210fc9f79c61b981f9450b8700b6da7ed0748a1b53e439450b39cdd0570e1dcd640d915d41b7493a221f3731722a0a8a9851b070b8313))
(br 92
(k 7 11 0xcc6a0b142420f1673e9183f6d47570ea6943d480b1d4ac0e8e7e12e07012f103a75212b23390162e4848ce417ec388f7f90fa920d469991c2ac80f39186470a15ab88eaa11d5c16ab1583)
(br 204
(br 68
(k 6 12 0x160d8e8482306c4c3442d1bc826164202c4eac0987983f1572ec3c24098481c2c07f9b93f10fec7ce14bb392315d1c3f888cde6ddbf702c1f74e0d4fc4351f301132108d851ce1a1c0b13ab15)
(k 7 10 0x77507409c286958232ff06c3c47684d5d1c0b0d90aa84639054eeacb1e1c67108cd9e470a159d4071b13730430a1f904f21078b1d5d1c75085541155cea422a0681d0f9ab01bb9a30de21a06f3a88a21642e6260377226398ccde60a8e4263fe1cbfc84a343fc9542b9e53672301))
(br 84
(k 7 10 0x509b4fa4636a3ab81fe3a38424672375ccdae70aedb4e1ceaea96dcf172e706a2a2baf7379909189875470be6e62f90510751485cc3fc9728a4216721093e4ebce2602b7d2115053216fd0cf15218d85015cf21392359)
(k 6 10 0x36943ce263b8e7210b0e8361d2b075471190839c81a6501b469190aa89e63374a13a8bfdba1f233090aa8d23217385))))))
(br 177
(br 107
(br 179
(k 6 8 0x1524abb873772246dfca90653c0b77452044482a04344290a04e69e058910b050cb28850f517dc736333084a287891b07)
(k 7 12 0x3f1a713b81b0f09f128a33e440b1bae2af24bf572475c1b0bdcdfc2f02a5eefc7b65186a4202cee2b2227f381ea737f214ea7307ce2af1ae3c7508bf570c85791bb0ccb2bf408f8c52057e3e0ac48ed5c3993e4eae348879652f338587033851f7181557194e333850b215cdb40cd1ce77621db3127118a1e22f0557e707))
(br 92
(br 103
(k 6 7 0x541e4b83cfc397723c570f451af228710eb2548c8aa0d834bc14e45c3bab8e4571cc783f913507)
(br 115
(k 5 8 0x1e6398e9255847d32fbf016a55c069f8bb52066439e31884fefce405d7)
(k 7 11 0x6b90b28ae5e2ad6c3c5715d941c34392143c4b9288bc55c21d0a57490f1155443c170fc839148b8696a5157890e482b9214726602f7f2921f97506641170f0a5ce770b8920d73c6ab908d85533daa425e439c4071c41e497f1428fab8193b954840c8d9de2415c50535)))
(br 102
(br 103
(k 6 9 0x79088427f22098679c0f9ce86a7f1203cff8c1f4080fc39b4bd5c17999b614891783f2181036436e720e6383f91178532f47c49c8e211d3d624a719e717)
(k 7 11 0x2a08650571ad87100bb8bf574921444ae832420a11c85ce0439328e7036e4285eaeb60e449120faa4890fbce294801113b909126f5485bc544ae842838f90ab879c503e7e11210f350028eef16cbc198fd8678684c140299b8a7f83ed2538721f33192104c18c34174933238295c4773891b))
(br 117
(k 7 11 0xd723d56d75b155ae0679f1c4969ab87e0ca545ce65c0722f2e2a9783955d1592fccc2d98efc57088e554846c068aa26bf3915c47c883243028a0655664864e79c37e8ebcebfa5b86b4cbc5c2c0b6b86a8278fce16221a4f2047446907f54aea2438a1a62c1321552f35)
(k 6 9 0x102b60e55ce72e350671e6bb28664f891e79c2b9fd9b48f8902f1e81e75b2443989409ccb91c91c671e0f833ce06444193f9165210b45)))))
(br 157
(br 103
(br 100
(k 6 9 0x1ae10d5cb9cc591996c0e45dc2527601d4422431e430791324848fc084a4fc230204c79ae488cec4d76d8fd1c3f639d15)
(br 82
(k 7 12 0x1496d550200b982e0702e0043c56c22af7216c5279510522e4f701d7004065ce47c2a272ca0981c045645c1157b93850279065a68111398f0247e2ed1877ae278fc8f09ab03272d30a604443c0b8bd6507ed8021f35026ba01190902e8107b881eba7e1f9021fd10737aba011115)
(br 91
(br 92
(k 4 7 0x397096cea21abc78176f0f)
(br 102
(k 6 11 0x171a89814b484e7cc3a2da4892290aee39a3fab0263fdede07dae45200a18115d37bf88deaa0ea9252118f39d6ea45d79)
(k 7 12 0x6bdab141fd8e4ea23b90e5bcdbf4d72fc3c407a8807179c3fb05d6c00b2a3d3e446155bc3e44c507d24b616d951eb562c881f5b1c91fae0788f39981e0e4643e0f8788715b916519470b28e811e736ad8221eb23287402f72cbceb6628799e880f5115c9d1f51979c956d5b0fd)))
(br 199
(k 7 11 0x9f56ca32c782aaa6b8540111044d70983f4776a6b81e2266a26b81e221e207f222a3b073c22bdc81e2e67569e631444114910222b6558652fd5b022ca4f49d12fd5608a48652fd5b0fd1d83cc89f88fa91115ef)
(k 7 10 0x1bc54378a8986fad96a489e5b2a8031f8a27c9551e2a96815bd47954e4db560f8ca0659744bf405d6cbf446b20f9c471110463e7e2a079df785fa11ac8ec711c444713783ef27e2a23c041fa331d8de111f8ada807dc888e5ae1e21951e66479d86f3f15ab4f3)))))
(br 107
(br 117
(k 5 9 0x592f98d44e54ac53048a812191deb8430939)
(br 110
(k 5 8 0x54210ff11d64051221a255c1f4247d4f244bf8028672194be5ce891f)
(k 7 13 0x7fc549d073ec8b9c4ea186bda98e74562404b85022a0e4099a86645dc3b09072ee1c84f0a05948414f84891cb6a63919d408a90c0844c1c09d7652d054ca224262a48825952e5a0e129d765217511252148211dc1eb8e5941094b1c89cd1535c1cbeb9f34e7294357)))
(br 119
(k 7 11 0x4d4ef24255224276247efb4c544883af52792245ac489d891fbed0253a04903139e44b0e1ea489315127ee1f7929056692243e4197f9ff281cc1ae87f120480e78b98304c64b94fc8f83908a8ca0b4127e203ecfc45d3f75b16c2d091f515570a407cfc840f90852d21309150f)
(br 115
(br 100
(k 5 6 0xe4211135d6d5c572d82d57214f15c573b43)
(k 7 12 0x8617ea2c76ae08f7e55d3172ae2390cab2a5a1e34c3dcc1dd58761f21df78169da1918c72ec587c433b5705d1d96ade54396d956d35bcadf83b95550f910ab2489886465a2a822ab2d8ed0d5ce62a878482780bc82d1f50b56c950ff889220ace25b2a391c55c3c57158e63efc08b2bb8ae8f0af56390f5521))
(k 6 10 0x2043b8a90272e61dd941f054fc04c84112d1523815b05a0c908752116df8572d556502a22e60fe425765055cddc3f1188f11738109)))))
(br 137
(k 0 0 0x0)
(br 202
(br 145
(k 6 9 0x4290a2a08fce5e2fcbf39dbe99ccb8720a848e83f0ff0698a4798a9ee1fe0da318abf170ea921d852f00b7e3911124223f150b)
(br 153
(k 5 8 0xd30f24f1d6505556c6029c52f07c7e2a6a398ba2a360a93c151b1d21)
(br 161
(k 7 10 0x1ce41021b5c7ab16cbc3bd709241c50b4d36ba4869cc7166dfcb8108fd842737e0720a422a360bf140d153505455a798ab4f35b64c882a216ad948e5e698d329790900b9e028c93f9157210b)
(k 6 9 0x853510a4236708365f89243b30a5e05e3aea95db07c07e2a6cd58f97cab81b5583e2a42bf85c72fc155fab875921906c2160d5c85353f3bd7))))
(k 7 11 0x35856d8a8208eba86ad9852f11c811f06a8f73f1d6fd02ae85c708c1d47648641d20b14ef5c13e56e44d795122ae02ad973ce5ca08abbf63b5cd7b79597172220ee7cc414f90eef448e7b56dcbc01484a4546c1048479c51508e2610c2979a8b8b71b09e55854d795091ff27556b6084546c7408ed424c515357f))))))
(br 175
(br 107
(br 151
(br 177
(k 6 9 0x95590c885652f307a8fec1956c892e8e2b7210d950508521650bd6c2c06a556406c48bc2fa58573)
(br 182
(k 7 12 0x224bc95318a4ac2245a5eea0cca5cdfc2f07695119096c11ba949585eab3983205217f652245e0d58cac0508594ee44cebf8a8571f94a88c2353815fc4090903121ce7cc7f65efa1a3380a18c1574a929015ce243b304e23ab7efa872851bdd53dc1cbadb846750f1211b)
(k 7 11 0xb644c3846611565a731fc3ce947f1dce2515b21650a532adb68299d7f15042108d9122a02b29187d233694a831b446020565014341087d0589231b130bb07dc8c6dd46506b69c8da0da7c88c27ad8be6391b75859b)))
(br 153
(br 111
(k 7 12 0x9ccaa1e6079b5c27aca9ea883c429145cd84951eea419395283dba9cc6b5800a8ca80a3202ae805035ec64260e40dd4a41e85423399b2aac5ce2406455ed360a83272069f707bd26f00c6b4281e72a7a11ebdaab411cd8198939bd80cec9e83e4de06729ee09806eaad00ce43c40312f5c0cd486b5f13bca8a83b190eaf6039539b721)
(k 7 11 0x7a1ea181455654ac345533c0519231501f2a0f90eaa9dbab03552db3d1741989150308c550302a5e7362612d9c2989d705ef61124496819ecbdd40bdd40c392ec18212a9e974642a9c92a333d1f0f07d122c83e421b139145125e008331f01806be219c3a8803127ae69e00c840a814845a6a12c859c159d021892f4f77))
(br 165
(br 111
(k 6 9 0x14e539036e3e109544a8687e248c2256657341d7551c3f287304212c80a0c8e6c0fc87ea4cd954b2241fc108dc1510844f5fa7a8fa7b13b2225ac1513de24760fcf88cbb242de7103)
(br 156
(k 5 7 0x194b44a87c3c844c960bd5cea07e55ca7752f303)
(br 126
(k 7 9 0x1d4e52b0e195d47552ca81873594d8750ff47010211f94b075211f914f4b2a0792009559e4a8fba9c54b3b3c0f33a96552c656794ace29c86540c7c030bc18f640cb5d4ae1bf52bb2017389)
(k 7 10 0xa43624019185f9789da1cb816ca86854d40634501ac9194875450ec0cb594012a81e555112ae601b2af6aa00d5d5206846f61f795a50f30950d41a88f60202b4e039500f3c7e341180c972a3dd4b3952572549b57431b4579b0a58c545719c23957b0d899d))))
(br 157
(k 6 8 0x2183c449d50c1e55884a59d085decc54064543cc31a1c4801215fa253c5b2250ddf5c6d354da9e7739)
(br 111
(k 6 10 0x6375890780acf3a99d2c1db585ddf50050f37525db9099a53014064b198915214856b1d44b3a8fdf38193f56699c4bbb42869e9b63d9a415408aa3d40abc84c21fe22454613d737539)
(br 156
(k 3 3 0x850f0bc57db03)
(br 146
(k 5 9 0x3282331442f6006ad1366db6d155b0b42c91889a720455edb4fa4b0d)
(k 7 11 0x368bc43e2191f59c2fd6d5cc52256e15d44b5fa275c0d21455750f390079adbab480407ab681eea527a0b7130a396b803651cc359ddc0f03ccc0f0f10da1e14896027d0d0670d03db3d12c1fae2e9ad8aab007740135aac9b3367e273c318c67e201c555962638919159d))))))))
(br 119
(br 117
(k 7 10 0x3150a5e0a8bc17c384dbc2fd304c3b47213f0bc17b79fb4dc410868427a07883d950bc6484ec1f948099ce9826df6e1cb083d950987a3242aa07fc6fd9f7b08df053782e098289606abe341317195d21151b)
(br 152
(br 111
(k 7 10 0x68c908193b065247f24819d705ce4341f1195908322982e1a7208d4d2a56c7125488c193d550bac20ff802d9aeb08bfbc0345c1f2b5337405b3cf16a1a331207cac0517046c60b8699eff2a0280b1201192115)
(k 6 10 0x23a881f2b348b6ee16e246283312b71a04bb337eaaa624a67454448a912fe1122b2a5612ada2a3912a4656a6356d4726a8582177150e4c5d70842c085754c55645381170d))
(br 162
(k 7 9 0x2b8900c540ac6fed238902a984b06c4a9433eece4060a0fca945e0a80a42109f90a39cf892307084e71082115dd02caa15830328396d2ac8082a0ee422afe0a0d892309c86839af4514a83232b95815057f8913)
(br 177
(k 6 9 0x34fc5ee70173f0a674569418c6e24160646c847703242367607ef141918c6e24c50333b12520b001868c88ed23677211505)
(k 7 11 0x858c2c971cc4877972b80e171e0e58416ca02c7f210acfe53523fdb87f232b9c8a8561797dc069755c0d2d05e981586838caa277026ae068bc7a0a3642c201457d502cae08f14147ec896f7f301b3a770588c71570a78a0b520280a034141da4571bd1208d767c5460a3677211503)))))
(br 115
(br 157
(k 6 10 0x4d80f555f90c43812b0175e0f3d0075caf078cabfd70f41e722b096be772bc1e7a418ee03ae17e5a81952ba521136175b0f45639af0acb69e4389)
(br 162
(k 5 9 0x40dd8a60eb6646ceae3bb6eac3380eecf407ba9c8891dab912530ed460f1b392b)
(br 117
(k 7 11 0x1d8187a631183d29674e25a064b951c23672339d40cebce85b3896ca93a559c4b55c731a3a821051deb867031ce1a2ff9edc75494b2b1722abfbb788b94732805d5cf503fef55144ec59aae2b78ac86601807c216884155449356df1447145247e76ea5e11cfcbf030bfabe70767ebf2f333917)
(k 7 11 0x670b82eea0b9195f0b8d91aee0a33b344eb3ea82d98c7dd4e9e96073abc243254956d8aa3bb33d17a58d831c48bc7236254192f4b0b372fa1087313aa1a2e0fb1eb61dd2c259ead8c62f0eb767a920f52cec6c2075f54fa028bd027719cf52c36346314f2a33f6624760627906aa13d569e1c1c8f98ec2d12cf6547c1b232b7b))))
(br 111
(br 117
(br 82
(k 7 12 0x1c29f2d310bc27a1e8768ff1e94ea83200c5d241fd8e31fe2b0295029191df38bcf6342eae5ae2e4a958293f8b823a5896dfa3fb174f94905e2fa61ae3b857f3d0d0ff2a815082a179fe63fc06acb9c26057f142150311c14a45edc751d6dc853d0326626c7c433bdb77f1aa6cba81958198111c1905331739)
(br 70
(k 5 8 0x3d0e206c77e1376e5e16e16d37e765d839632d8e2df60627b9466c493b55)
(k 7 12 0xe21f71bd8d361ed543271064e23b6fbdd26c3e43b0ed54711db1a6ecc3b4705415193880fdbcb73b150540fd8a9d9eb5839811eb0c68b715054767a1d92a9ea15234f584a10be716e1e618e04159f9eb082e16cf6a3d87b3634d84e111ac6c246b59eb9afc695f9d8b59b2b84d9cb54bf642bbd8ec3b9b8315dc4d110f06f6036f5551)))
(br 162
(br 180
(k 6 9 0x1c976109ca98721c83a78286a55c73aa5494c2f571c918723f9bbcf073763f90e439237f13)
(br 92
(k 6 9 0x109447ece2bd685323010ff0e4392b485d4892842c1ca3c020e4246b203410919c83821236783)
(br 100
(k 7 12 0x3f2b902a2fa906beb9c7207e4fedce0869ce40c3339866508fc85c38b313072670e07d17dd989a7e821b38f23ed0271e0110a39070b3d80619c38fd402e628416393da8802a63e998531ff3e9091ac846098b7137310a1321236fd0fe4cc548e4db85070b83)
(k 7 11 0x230983f3f15b81385034136fd349f88276e422a021550b1ce066ec3b9846654fdc15683d5bb98f67f1e1dc84c230e088587119982c42b7e8923feca02d24c237e90aac1a8847570c246727396e0f1231308c4709ee83c42305dbac96e2dd24aa01c7fd9544651953dc84210f18301))))
(br 152
(br 100
(br 180
(k 5 6 0x1319989f21230bc72a60fb82a2f532cc8c109794202633319)
(br 90
(k 6 8 0x2b0a884dd1f94d240aa8774a13307cd7cf2bac53f4bec0f918493f4f899b7833610cd24232101)
(k 7 9 0x1a65233db96e33808a6de2a379631e7602f6effa3782e0252159c9082b3b0461cbfea7984656425ea1d5ac1943aa824999f866c4d9065ac85fc15238721c9f92a2a006de2a2e1195a988e258963ea766111c320b8ad4cce936214c0c1c978327b1e118467e510ad4dbc5107d4c531901210d)))
(br 82
(k 7 9 0xf3db3f98415ae944342f17a86b397f0e434ec53029aa72c188e53055d0648e1711c7cc0454002a27a6647731f41953808320cd3e88511929a9c8f620f8155c23658140c81a782b4b0dd555)
(br 76
(k 5 8 0x8e34ac4ec009e84f158c18058c8ee629cae59ea99a4f0cd8c1962570155)
(k 7 12 0x2a815cd055ac01616314c630cee9f98461f208c547613c1556cc1f02a38471d48c554a8d64706190107608cec55ac1c87989e7e07cf4c3586348f0a4920f95834044747ae8ec3b032025b9d8ab589229068e439ef0be70643b3342d8c01755547dc150fc1ac20b2367b5))))
(br 137
(k 0 0 0x0)
(br 177
(k 7 11 0xcc061980ca43d7588e06234f4cdcc070b17c071587882e0b94ea8eb1a0adcc4f94a82869096e6306632e603f0cc48b81f2114e257c341099b1859664711ce733b50a949dff14da4198b80c64844313d486a6198cc4828a81a0739cdfaa91716e2f50fc98c85d44abb81a064a754710cd4af8d5bf153122ad72a4b3212f17053b)
(k 7 12 0xac2b8d17cc0faa05fa4572b076425e1a2a9cc44b99120a9e6087b1e0377c1eabb052113f41e90c7b39c8e213a5fe0a029187c91c01634bbe77f303b6b8d73d4846cf6a1bc340ab5238193363892241fc3fb313820fb78aee2224fc4135b03f94b7ea35bc7f52a35768c5d059af7c0f9af85d4ae7bb052115))))))
(br 151
(br 99
(k 7 11 0x7e6181529cc3294e541900584762e0a07afa77085953a2a37c448fc80a96179bee9c081d94e98598b38a8b2a75840c00918260281a7c8898100aca260281dd844b9a7c83d6797a0c8e146ab99aa46a31020b76328a2e68161399b)
(br 83
(k 6 9 0x308ce2ddfc0852e60ad84a1292d97a787f22a20473371e0428a0317bf85b812b1dd4a0e20aee81d54b65)
(k 7 12 0x42cd90845518bea88a3a819c8fe43f9225aa965209b21776508cbf0ad2c088101a6ea4654080c814b9511e084fcef034b47aa549525e07e25c7b90bbb5457bbd4b294ad8e62dc0840a5caa8405694af6781a3d50b31093e140866c8b5f76d50554352e6286a4bca473409140ac081845737f393d)))
(br 95
(k 7 12 0xcca6557b2f0663ea30a4299b210a585cc9d3b93a3fb0818777b4b10e9d7533cdc790a7717829c58ce42965b811d8e633c0cd868184a675cc3d8961a3094ce9367e0856dde04541f0c99cea3adda5419d2b1e07a949d5ce14c508556e702064557e0f815cf325d5a432da0d1d4da0d9501a2b0b3a4080d2f85710f)
(k 7 12 0x19e29553c0ad853dccd5158da368aebdd6c00484c69e15ceb08d7d536ddc09023b9782313a5b2a563f8e2ce5ec21c476ee9d150313c178afa5af020bddc0e242ee2b020a02e2b614f3bb9a58ca00a42e79e9d2045ea6418159e6c2f0730e47669f92a2b156521ff391762b1cc080a2f6e9e1585a9f29505e2f6ee20d6ab152d9d0f)))))))
(br 179
(br 151
(br 177
(br 180
(br 92
(k 5 9 0x428e82c340c90b287abf17ea60fb8f4640870c3e4a69e29e605885a40593cc840b890d1b)
(br 107
(k 6 10 0x150216f0094b289e1221eb7643f38f39eb3f240c7e98a19adc8512c61a7383c4c22780d636b43c49ce26d3dd6e5d8668c73b2b587a81a7333211b)
(k 7 10 0x1b55000ac97e8d60bcf7f507a9e66e609b2842770b3219b69046040090b28b90e6326604d3fc33da420bfbc6f0090a26cc0090df8d8a902b7204f43cc38cd7236328ba5c908dbfe805aa8d816ca262786c108dae81f71b89732fc1b5d06c04815ca1c356b890d61)))
(br 196
(k 6 10 0x19a8994653b19454651d02a6a650cc2a3b8f0bcffa1961503561d868da265fa16006aabea1f705e5f205f30a3e5fa2ea147bc666e617d58d865b801791d4f75)
(br 188
(k 7 9 0x438cc765e1d1025f506c3a9e42ea0426702ae19a043647f18264f910de7364786cec8f150ec480d3b045366d152f0b2cc17e90244805fd73c866c1d43d572c21d1f701d014f0a4061d13c10a79eac8420759fe7a9f0abf513373)
(k 7 10 0xa729e1c0aa28bf4cf57912040c0553766cf8729c17d5bcd5c1f76a97e85c8f6c481d868662a6a04ede3c61068a23aca750bd120ec36441d868185e71808aa9b89130b0059e30ccc3a89870343090afd94211b186425589037359))))
(br 182
(k 7 14 0x506dfcbe45e60378c4776fa034bce6656d8d065732eac810b98d9ea07240dbeabb081969c35b4736481a1b6140be85d2b8dba8e8198f898a5f23fb019336290afdf4591648ce6056d8d1f55c54ab1181a0aa61c1211b1520d9ea88f810b7ff48422312e6144de3e3b1d473450ec4858163a83ff9cc3b905f2da750f5059b)
(br 162
(br 180
(k 7 13 0x541e84d3dc7e2423681b50ca763f8360f9c287a80fb3fb2adc90d197c99e33089a93c8d8bcec73e19725facf035153286859e713e8cd6e66643760097442b28bcba194cd72429e600554211545f662a02c85944c0f99085f6e31a2604342ec9ead60b2173610736799c2867760169f0afa07a9843586c2b680590bc97610b481e21fe731b751d)
(br 103
(k 6 11 0x3a8751f67172757fd53908211b55834ec3cc48ec0529f23e3991d78eef2428a0012106ceee455856e8483eafd67a303e1ea476e823010e6a23b83204363ecec205efb0a751d)
(br 110
(k 7 12 0x2155837ca7c8c857431d1c3d3361364fee6f93568c841b068e80d1d08f1a0f84fd2f7474f0374d848b13f4bea1f4f07dc11b5521590344fb06cea8e2799b08360ecf93c860d443ab9c75de09076ac2fd1143afee22bc9ab4607cf3c2f98f98f8da4f93aa398ecf2359017e8fa7998791d5187ac19080851085bffa4811f30d645211189)
(k 7 10 0xbcd648106c747c0d0d8830d626ecb35a81aab332f915166362acec02cac2225fc548dba8e84513054816f20404335185fbcf2f930c78f81f999a5ff4012e53cc35641b14eba22c4804540165832123))))
(k 5 8 0x5c859fdf40863c91650b0190165736d130be5020b57))))
(br 111
(br 117
(br 165
(k 6 9 0xdb1f0aa761ea1d83c43b5acb9923b618708f6f1f23ced92d621ce19730585540fb381155139b18ece9502f2ab2c90ce7a25dd6fc7c0c0fbacb24871f4b51)
(br 161
(k 7 10 0x2a828aa7608e7e856939f799a6323a8847731a42aa882aba1ab2325ce0405bf0310bce108c8193194d7cdac910262f10af9f3858320ec32ab4f0e9607f82abf0d1448e0168c5111217333)
(br 153
(br 95
(k 7 13 0x9c383c4078c3a6d4554195c8322f15cda84b2ff95365e226c8c9b1f15e853763f60ec3fc671aa202b3772331761fe4da16e5a45d0ce54668c8451a8842e613610d273b53bdc34627aa884873690e7bb0657cc0cdddcd381a66429b6b)
(k 6 8 0x422f55084552a10842aa15130a3bd4f9084a473dd97e158f96bb71cc0668ef44f9290ce1484bf2ef7dcbf856b1d))
(k 7 10 0xecaa02802b1df8ec75554f70ff17a2a5505d21152f6fedc1d909ac745dbab84194b12d3c45d8d69b0652b7622ea1fe7ad20ba3bbb1516e771e552dc7aa2028ce9e295210d02aba31f782204d190810d1ae8e85fb5d1846dc25c67bca30c9089625e79d43ab4b38bb75951d4334b19513d73))))
(br 182
(br 165
(k 6 9 0x1cd921f6f3238c96f3238af224aa7db584ac48e854575192b1a13e047fd84770e4a92ab23ae487a8211f2a4ecae0e16f533b230ff)
(br 99
(k 7 11 0xa4950cbd9095e014652a96764a99c5433aea0402c4ef85276c21ed9c3e60cbea0427949ad8467af084c230e794c19828ca5c68052140802acafd2cec2f2a8a805df014ec1d82aca05845c595f8f60503fc3e6b923951127ace1184ba905197f)
(br 110
(k 7 11 0x3256a2aaa47aa23ca8c8d3d338a244889de8923d44f5ec8423021195115442673cc4af8ce33c68ba8117a314442670095144a780987677f0a29e0f9b3c69eb08615d0cea233c48fa258fac69e8e8195d06552678915)
(k 7 12 0xb90e337b058334f2e467861093ec6305484cc170bcf050664201635843b9202c10e1dc82b25a40e13d956f084771efad50325fa170b0a6761923354d5670b87d5c2a854776a1d878815cf0c8152f8cc6832fe1721050ff))))
(br 177
(br 92
(k 7 11 0xbe12217870e05effa167503634563e0fb80b279bfe85e1a660a0ce1c319221a16b202fcf0699c282f33d514e44145c02c34fe2b1f07dc2e67bf82ca81f7050c62f0b04f3891f70529c548fb842660afe428fcea058d7fd05c8f7b02c4289050d19)
(br 97
(k 7 13 0x2f0505a3f4058c9485c82caa7882adc828981631a244302df0d0141917c9085d05e70222955064ce25cc4a8210f5137304c73c283426320afe0cc148925433d5054f139c6f90858682a9085898518297cb9c33897317014ae1495c19050d07a9e0fb90a7502998cb9c68c7e728c43e72353edac9515e443d4a7872b)
(br 107
(k 6 9 0x122289585ba8b994c3da88cc690a6b0153cc050d3981f51145ad0e560641495737f89234197f0654419064130ab98320afe489587a9765301464057f3321)
(k 7 11 0x2f05aa81ea5314e4407aaa833134e0cc337507a8f814a60abde3fb91580afe2736420c6a901026a901b56b02f1754f785816bf0bf4660a488cc131f6f0d2c63d1fc65747d05c6404849b0fcbd764d98dfc6329b78a66326c5ebb014e6fe3f629b7d9816bb02c0bb72f065fea409be82e7f19218915))))
(br 162
(br 165
(k 6 10 0xf90b3918108e89851b663c7c194844c8c3fd44470a9836703b527d13230f501d751f2f54c224848ce626d60c2a2897387)
(br 153
(k 6 10 0x421167b983a2254e1f998f90ba80539b08b56ed480b662a029b6615d8880289225ac5546014be4054fd2cdc908983e11883850f520ceb724230823b9217367)
(br 163
(k 6 8 0x10a3fb07f6c215cccdf59e05e663e2a8aa7a3a61751064611be83a1db4810808f87fbaa98573fb03d54e460fed83e7fd7567)
(br 97
(k 6 9 0x1f50689731120b9e10e0bdb2ec874f17d4f3224354c11dd83e7f608c3ff55b6ce2e75421db0170ab97d13)
(k 7 11 0x7d9caf2243e80d1cf98af1f8ba82f6f10269f347aa5f203444731f625bc429999f895e07ac2d1ed8a25e83406b99e9540413892e4660b76421a41a4259912012113084021f21cdb830fc4b38a80ff2302f0b10ed8f8752f905f5219cb8876c6183fc8c3ee0fb99dd828619187f8bb23830425103c43eea73fdb1f673b)))))
(br 82
(k 7 14 0x151e6028ea3ed2190331e763848c3e1951002a7f9c2177d550ab7819155d0331e76238471ea21cc2ad20a8c8edac3fc13e15f429289add427b090bb6755f214a76b7083fa7c97f0ab06590a706593587f7db649668e44ac3d42440d477d028b85829b783e190106414028b805190145dff53cc050d891ba375ff4653cc1b1e0b8058d197333)
(br 76
(k 7 11 0x47024174711a66c6e600d6fdd3f312e5604ead991d5404f7d8d3d3357dccb131868b5632ccc100daaa95b08018d0258c8e18cac42bf84aa8ce184ac3d599ccbaff2b123a08c8f1e06704c1e9553b)
(br 100
(k 7 10 0xd62f21c5f27e208f6b0e0b35ed87387035aeec532d72cc621df45305278a798197d02868acec2b18c6323f4ccbb3b5331fc0b0e14f44639f18f4c0cda94eccf2d6c215832fe5a998c66f02c38197f6b1d)
(k 7 13 0x4e621469056f00aa874012eb08190103246475d1507e19232381923238a80969553b11cd10fe02c38482d3cc0280b0e0f50905b48022f2b55002aa477305602e880554e6c20157429b582c045469066a4476714c0969553bef))))))))
(br 119
(br 176
(k 6 10 0x657f1b4052fe1200bb8a918151f02aaada170aadacd090f450540a0c9545110b28786521770ca5fa22456cc0af1d3a9a5812055e48c090f0420a82b720a07b72421e12fe2b9b)
(br 146
(br 102
(k 7 11 0x17601190ad1a3e05055451f055451f02e88452304464468c88e0cbfc87fe0cfec3f15ba348b76ba118ba3da30580908794191a051160cfec83bb5d01af6a90577a06dd9080e289e60d158bb0d0908c4b0b3f89)
(k 6 10 0x88a42610b08c741a485443a0ad441ea8b4978780200a36ec07c685c56a21a26c170a4286aa8c21d07436240f076a42a8798614288047401612365))
(k 7 12 0xa3058688e2a44823d4564342c06848aae8c66ae186604150556461810320405b2821650d6100bae02c29d83bd740842ee3f154b054fa195b644b185a5a282fd7408c64f74f8bad269b14c90190868482b06c2a88109db2432961783fc150d333f0f)))
(br 115
(br 161
(br 117
(k 7 11 0x735f8693b069cc51629ac66b5de9063bb7bf04d7e3fe09652aabf07cc132f8a586e9f386f3f2a811e5bf1cb7f6e02b3f55f2df9ae10ac86e9ca8051f30a466ea09a44910c90a583f51a897e349d83f2955bd0a356630844f529144fc5a48f11b7d50b)
(k 7 12 0x2247e1a16052bcd50d0aaaf2a5021afa579aa7d0d9f33f10553ba78d16aacaa46a90c086be86a85d792a15565f4367ce8c2f8680b5f019510d27b18fb91206aa832434e96f6016f3aa3c813f3e4332242169602e3c5132b1804c2e0c843f894f7d45))
(br 146
(k 7 11 0x196d9e4868d12b121f2b01a3e8bd55c07a87c8cca41676144171243361187a7921d49f4a9574683a11db8a30d3d2b7b04c13b70ccf41ff0ead27b1a12a06833b0d7a600f14aa7a3e561e03dbc3e1907c32419dc881dbeab8aa1e121077f5e07f077e550f2102c9e3da54573b438945)
(br 176
(k 5 8 0x961a25bc8e657360127b762b0f0224208e4312e60f02588b290bb8550f0945)
(br 126
(br 107
(k 6 8 0x31462e9f39f6bc3a9e878323e8483322894502100d95458c2f892cf5541f7174e13d0f03e9603752be28ea57892b)
(br 117
(k 6 10 0x158e6058f8ae91aab10cacfc0bd7b708e23d79a54434978371410ea2b296aa0f881b1e022a2af3db1cf941ad31a01a5422c91d52a111f2b3d)
(k 7 12 0x7fc793d03d33b987aeaa21eb5c68be6570f5d4ac051f55c5487dd542caad3a584b3d136cfb60791f75553a5caaf80f9eb3855b738cf654ac256347dd4e4699866c90302b0f555918b1221a1441901337301b1b8a057c64b0d14602304f545e55485ec0cc881241c8c58292cc48ae9547226444b192145)))
(k 3 3 0x6bd8868d9b)))))
(br 95
(br 146
(k 5 10 0xbcaa151f0bcecac5504bc55114554757e628ecbda4850d0f)
(k 7 11 0x35aed46e610851210d28e0406544844b33d197bd82b0aca4bc01bf8ac114b73610f6052f1d4024a958952b1f514835cc7427a86544bf1553dc0890b98ab562586c78ea950ea5fa3a8ff8f958558c8f885d3850aa2e61ea408c30adb10a3fe19e7752909b51551a2421f723e28ba25d391c51551d13608a3a881f4721731640503bf690f4f))
(br 107
(k 6 13 0x7329c563143dd43ad4afc1a3a958ea1fb63fe048b70497ba856751ff034912261caf4f9c15b943e547310ae605194a90a29757d4f1c60ff88ca594754a8ea3febf0f53)
(k 7 13 0x3d8197d0192f97d810fa39abcfa5f2db1517efac2060614f9379e9f3819737d4b0fd2ab70ff878b87d731cee6674f30aac52f4098a62c093628804cdcc85ec19b98ca2154512e7361f5cc2557dcd64c9815f8197e0af4f9c177d4b61017594adb8e315db8ff87a784612ced5c2aa24cba61ff2f0171ffb70f53)))))))
(br 183
(br 119
(br 102
(br 82
(k 6 9 0x19c684b7f15ca80c86a5806b92b0041107ae2801c7338d0963e625a483a568aa61580ad211e04194b0640c345c18afe17054481816961f9dc7f094513)
(br 100
(k 6 8 0x3190968d191b0647e2e0351a8e0297f479bde138d2c1f2e48a4656a60e82496628193a02bf82309459b13)
(br 94
(k 6 9 0x84876451747623c9622e2fe60778e1dd9a5917b47ec099c40c0a44c04e28a0044ce215a9df8871aea99c47eea40a7bd4c095d79)
(k 7 13 0x2e88d1fb7f3036bb66c2718593a130161f63e2b915d37663896626de2756cfee3a90905dd20886c5e9d8d1250a135c80a4ff1f1114488c84c7c5737a8f0f7ba916f0904c3883e715f73784a28d50b4bb302c0b07a9488a12f20a514162f0e2472b87f29134509a9ef))))
(k 7 12 0xc604d852d363d837144db28517b1b550f6321859436a62289836e30b88dc81440c35aac24d8768f26c355417899707bc50d27626040961b2aa200a24ca8a04e24950d9d388e8210300d5c07fa1e55ec6cac00a98b6260128aa613c5016e31e254ac4b8d4086936050872b9523465ec6cf40311d2c26710ae764d9ed5413891b2f))
(br 115
(br 157
(br 165
(k 4 6 0xca01eaf6a61948c4ea40e8188ce67b95)
(br 95
(k 4 6 0x47532ec4c254ea5a0b138f)
(br 193
(k 6 11 0x3206438983ec08c4d3e6ec4f13e413df12d197845cad21c4c32b44850fc32a224b61c216b2f22e02e0432968b89d881f621d0277433cca8ca791725b34014582c5a36a3cbf652113ab)
(k 7 10 0x4309826650fb10ddc57a4875afd30674a458ec243b8904c469ee7ea0995eb627876ee871ee38e6ab821010042c2394412099080b98420c75202217317acd1f8bdfd7802bf1da1821bf398aa9e38824710fab352a579143abc7))))
(br 162
(k 5 7 0xce5319c39e388c7c41d8743d6a44eb9c4c890f5572b)
(br 152
(k 7 11 0x6381f575331c19a0f1d5c548c8873d594b4f062aca8a38051b550cf6441a8804778e70a3c470db91713c06874b72a25dd9e9762a86c64bb2db645cce5e032674b0d0de3c681577724b21ea29c3f2248acca83d951b112018fbb1a9c20cfe45545c892243d489b90be63e83c5532b)
(k 5 7 0x5781ea2ba79c41694abc873a5621d3a2776c52ae5602c5c71573b4b))))
(br 163
(br 177
(k 6 8 0x6385c1b0757cd441dc50330a170f998ce63c08f43a07a9770e36f605eee1a3de301c1707da7b43aac966331f4f1941eb08747dc17331973)
(br 162
(k 6 9 0x500a9edd031ce02c287d3c3d403d4178299c2a78153d0161675d4230fb390265224f6211b53)
(br 182
(br 107
(k 6 9 0x6dfce8449e8546dec28836a6b20ac54361086b88648c19c28f45e1998a0d6d710546414dd3040a32158325e4593c433d93d4f73)
(k 7 10 0x5e9e408bc341472bc2c73d158a2192f1b00aca092040ce28ccbc289ed3ce31e7a1cd578e070e61f63893d3b025611d4447c508e2e665e1a3f993cad510570a1ea21414cc69b9ce8db081ea02999020913b0a8114dbc34731b7f31c4650d8e3461ea06414cc3bc0e29080571bf15))
(k 7 11 0x15b9819238b856ce5e0694c3397a79e82a97a78e89533519c2a2708490e23a8c48619512b6a1ea19fbcc202c4c394687db1524407ded8491f1c0b908cc5544c380d33a3a89792a672b1b))))
(br 177
(br 107
(k 6 10 0x31c2b286c192c8ca260029e3289ac8662f31f0bc1ae719857307d5122f4a8ca292f30b0ec334880d810fec6c845e3e2054c4fa78957)
(k 7 10 0x2f318cf42e0dab83cb99e8733db30ba54108ce7ae64285c7a179ca85d1817c786d767a53aa0a54a4292b4b0216204840090a245444c0b0b9912178f81b53c480f5e940b4c7d840cd24ee36653b570d))
(br 182
(br 107
(k 7 12 0x51b9959482f575b314e6f21680f5852904ce6198663ea42fe2fc84016fc853d45e38d5ad842ab11d45e59431ab817d48c842a700b8b76b679131133a562a4e8e2471944c8c6573176260a0670aca44ce9764ec4c0ab868132a4a48c0a44945cc52af98421a4e984fec51e7571b)
(k 7 11 0x81027035e05823132b84b28dd731cc10aa8283712261d5651e6c05b290a361191c1b13d501b571944f9d9206d5cfedaa124581414595ccb410ae98c05327177d13022789e44924654e96c7fcf98bf3fbe90fc49e61c43d4ac53a6ae1ac201eab20ff712251c336c87dba06dce5586c245e66e2ae11b14323748dc41b891315))
(br 162
(k 7 13 0x7489dd075d459ac82a3c290203aa25587f80b28a91f32953121131e5487404bce942c2101203b4a8ea217e81a1d5f32159010020da8908f9822c80c4b9966206ac1b55398547c4fd074bcd522050f1e4fded89230ca5fae71180ba9b30513)
(k 6 10 0x756614399d4245c194846529a910aca02c46ca08c08111573a909023217f1ce2c36ee8a8e898205968ea4650167f70212043ba31878b28e821efd021f6a9091157)))))))
(br 163
(br 162
(br 181
(br 184
(k 5 7 0x39683c238901db63e2ce14570630c8cc38505)
(k 7 11 0xae030011b07a3dd80e084ec02028067c013f1b2300f4e0d8e61b3fb179ed8f859ba8341f7607b54da0610acc8c034f41b3fb05e1a5e7b6071f510adb64280fb091083bbd4481f6897ff025136f6a2a363983c6d8488442b0d181fdb59a88d9e87a83e106baef27cc3b122a363546c0fb20e14ac8502a0f27c8291d982d1fdb3d9d))
(br 151
(k 7 12 0x4f2f333211f7303483dd20dba9f2205640dacb1e0c5941b75ccaf2d75470211b892a854548846cca118a87c85915691cc4eaa9cc6c19908684ef7a26cc424ea8c9f213315cf07a6b21035943a8d85b751d8904b891ebaaaa782c281b036a23e08c4b988c294843d4055b53ec439ec30503)
(br 121
(k 7 9 0x6078ae14f4158684291958d83eaa1663f611b7c48aa98dd199e966aa015667a1195c48028080a5b0146c7edfcc05b315cf035aad122a3ab61123a2a3611d7c1b5a4be8f762cd3e4057f7853d75)
(br 126
(k 7 11 0x2bcb84b2380dbac482a8ccc44bac391203633571f1b242079e15c6c42f38ebaa8978890343889cf0aa43c48eba8f958a2ab0cc2b0f507d0aeae60191c02238f8420aaa1d5cc8505893d)
(k 6 8 0x68712cae1a12c7c3c034381ea43a580f52b17ab86c480201a0cec4b036d6036af6c332f571f6507c0306601211fa339c7a12c7c3b031b6b2ac4b898715)))))
(br 177
(br 202
(br 117
(k 6 9 0x42978ba5c4f1d35c5f8bcb85e29d1d5b02f4940c7b83b0a8bdb80c908a8e8d8a60a8b82a366a0e38ec96bdd8e2750421a731b0c61a6d9d853d)
(br 92
(k 6 9 0x47c294c438b821c77105566db2991e1b071f57157862bedba8360d8bc5c17db054ca03614bf571b0705)
(br 102
(k 7 11 0x5314fb42eb0d8e06e20d80d6f291f18c17038de52d60fd975849d54aff140c8dc48298a53e303632e60f8110703e6f9051b710d43d710d54d3d4170b6ee1e88b894cbcc0d80dcf1fd8bcc5c2f303051921)
(k 7 12 0x1565fb88a60bc15c5124edf9cc34007a6af565321471bf076505eb65d174141f2bc1401cbcd6dd48475734f18c736b17f0a17ef3908ebae18f0ae67a360e8ca1b4907eac2d86ecc0dc0e9885716483aa8978290d071f2101d755cbf1e8ca0c9957e13f471484bc14650890d2f32a78caa7c623c3ab70723cf42e90aa20e3d1b7361))))
(br 184
(k 7 10 0xc905461866ccecbfc19038b3b60fe3a459e365ec61ae85e619891503c17878d9dd9a981d9fab0eccc30500e0ecfd43d6cc7c398eeb47b3982e1e7ea0501fce75c3594701f69f227d483abf88fb255c3f56cbd819c72046a9f233cea3ec9570fa7)
(br 121
(k 7 11 0x7f13222047d5cd7309cc01a14f43d8c1b628c537a247c5417703663e9157019b33d0f53113226db1c643d7483c4223e05036f606cbc4555c1b0c2363eee60a856b6599674e07dece14f43d54151b41e7359144da078d5dffb34f501cda3d856cda40a949ccbcc7c1ecb38a551bf8a8915c30547)
(br 94
(br 247
(k 6 11 0x680bdc087a1e3e408d40d4c0c8287c8f0313cc20f631020f1f531f703fc60f87d38c32782815072041ea64f1f47)
(br 229
(k 6 9 0x14852eb6639a8b64090aea7a9e03e9dc4408681e813d03e1e07c541e426aa60153c61a38a821353b07)
(k 7 11 0x38f69e0380f590f5ed3c3d8683d7d5541daad38810d0d454351e87a98215ff4eaa6170d4e60eb2079d41cf6cf59c73071f00f864f054716c4f69838e9c0ad8e85b03476041c01aa6f605813984f850f3d31c1553388052107350f5)))
(br 211
(br 85
(k 7 11 0x2aca1dd956c27ad8e889d73529c5391ecc57ce1ceef6c0fbc2b881ea67a59b5c5619a2aa7577114f8e320f80d853d638ae56a63606e05c6102cae20d8fab8363286828ca07c0a9e8ee61dd94b78115c6c54350b6e7050d55c6cec733a80a5b1480a1bce6d12203e736db55c2d8379c736dbb0caae732f31d07)
(br 76
(k 7 14 0x1906c1b6d9e8ac651d838180e531f0a78e35c061fb7594706c1f231d4a061f01c64846d0fa38ae0cae60e3d1a9799b5923f60183283819091f9c190e67a3f66c208e3ae603e434e2ca38dc483e5f500f3d1fb3ab)
(br 67
(k 7 11 0xc818e322489929e23880632beaca0289e3e8e0f864573fb64d38632a8ecae3607c543d4c3d924d41ad9aecb366b1d5c6c0d95924e67a1e8d42786d94a6ff20ecbeaaa1db291c3b53b3b52141b1fd8d465af490d40a7b2f30f1610ee815b0391e0f3dab)
(k 7 11 0xc81a44910e22abeaca07a36aaa60a7663e2787c023b59471244945922020fa44bfd941db28e62b551f707d1c0daa9954d84248d8360daa8fb8ee1b4f8b27e0f5cc3a9e8e4083b15ab8da9c4807aa8fb89e1d03b281d6553ab))))
(br 85
(br 238
(k 7 11 0x1a0ec5f5c852b0048e47b8333e63fd4f78a7122a3615854abb885f6c54d78fec6d6c0f2a805d5d703ce2566a3880dd4bd83d4cf4016ce2c19030cb16031d0028e239fccdf122a1a8ca328b8286a1b573b07)
(k 6 10 0x1234e0f61576ea31e1459b2a9d5dc40dab8eb0a1ff47ecc0d8fe3a98150d2d891d71670a3f8a59a2df3c88a8d8d45c328280a3e0181e23e01bcf0a0a3a0d47c65053b07))
(k 5 9 0xcd1860eba9b5651c0438fce1ed9649ceb206599d40f7106c3aa39d8381e65531f)))))))
(br 182
(br 102
(br 156
(k 7 13 0x1ce1ce42b6738dea8ac73868812130d756db433e398e2cb348507fb1c1eaaeb6da2b8846c9d1b607fc6ed4c21ea4ec8d18360de39677c6a56461192adb13afeedf1aadb69224e953476a214474642360a558da3f6029b5cede358f556c5bf1b42543d4acda46ce0b4243a3d03f646e71b210f)
(k 7 12 0x84cc076f042b445c84cf3c1b6055c2b83e042b0796b786653cf1f11c01cd76ab23141c6b77b15640b86d219e798a0db15640f1f533b11c1b210167c21cf03faa4e89d60a7e8fb6a9c481b08e27343300ff1b19aea2484af0c6673a118dbe1331ba90519))
(br 97
(br 165
(k 7 10 0x1a1f6d5354470a2fc8c231ff13cbce5443ca89e6d08e14438ff89e5e72ab3122986cec0704221edd45132a9e2059c52b6caa98a61d87f8353fb9d43e78f8c7379ab89537987f810b2838ca0f950ae42671b0f52371)
(k 7 13 0x1c59b7e068e8bb0f00abe367a03cf46a084529236014cca606d4597642b96c3c41b6c9091c47a3036ae6ad1998a62bb3c385b0d03cf7176cbc328bf710d57b6817b690a521aaf1ab0a360a0e2986994b3434ad1b512b4ec230075121124ec07ab13a36aa18c37140dbf5771c7))
(br 107
(k 7 11 0xc70da76d05b9d2bd945fab846ca1a0fdb3542db9db5c59b8f560851bd536e38711c6ec3c36ce868a95ff08ded9e8ab3fb28710933878db671b41c3467315c6bcbc9d274349e3552ae63618e540d0d86395d90a646deb312329640e1b3b12a1a0719d2a9e67c3852ca86994cf4ace81c954f6d1f13a9101aa3d30f523712b)
(br 117
(br 200
(k 5 6 0x2e338f833cd195106cec0486b1411abaa87a1ecf981b571fbf71)
(k 7 13 0xbf57068713847dd54e11b1c236e60c51c5447d5a4713b5f13853d4712dbf08f0e38b7d8cebfa31c486ecf41e94c9e1a8dca8952bb68de61036a1a3d0f5237119eae0f502db2a3e254347a07ab890a1eca8d9d959ce315243fe13e5256d5c428b868875516ea276360a7b22b853d3141721352f))
(k 5 7 0x70828d9e81b332a8ceda5ec70a74f1021a1b531f2b)))))
(br 117
(br 202
(br 178
(k 5 7 0xa29d0eca23f1705eeabf084554c18a3aea172f07375853d4f)
(k 7 12 0x5e3b59254643258d66dbc325765d447cab686a149e833ab0a12e17ad8d5c5b435e0dd61c05c547706c99104edf8e82f06d7a75276c17ad881ab0aca8d5b414d243a1b2f751f57064c8a545d94558aa5d7ec79a0486d3a4ec286aa14846c5c2797e36425e13c639d853d05))
(br 197
(br 178
(k 6 7 0x5c3a5e0b94c3a8554d64ec5ab1454170f62c173490a88751706c2aa677060a83d52a4ab681b15638154fddb751f)
(k 7 11 0x3b2cd8a2aa61db3c350eecc8c7165034bc1f73d8514d922988c64298d9d87a08cf46adad585e1047aa1ae7a32ea29c545e3dad0a73d75c96705ea20ab192a51556b93b939a35c2b2a4188f751aeeb06770e9101ea4ebf8d38f81f156b8751fdb2357))
(k 7 11 0x472a7ead9047ab0a29e0c2ac1c8859aab14c52f0aa98fab8159ee285403d64774951f76303ee363d550370a95236704a9e8fbaa92a4af7954159d2305254da4a8a7aa6d3b0552a6d0553a288dba8f87a628551569c30547)))
(br 180
(k 7 11 0x3b8321b8a0c62123042463237120896dce93c04340cc48ec04805ded2aad7153c24abaed8d9e862999553c551b2f062a267469255233e37868e21c2ae1ca81a0ff03f5b5b387191b0e1679c233527e259889191b1f39d2315)
(br 178
(k 6 9 0x1d2244a8f8761fe2f5db30c1fe590a7b63e22366188f1b0ff254db2247adb0571c354c7f541aa74555e089351517b6d4cdb670d6d)
(k 7 10 0xc908cfd43a99ec811ea8dc28951fab699214e2765d43362954ba0d9dc18aa53648155d1542a020d94cee0e44054ab3a255553e9c06c1b212f753302b810d0ab1ee15178da98fab90e9121c006750f0722aa0db57ba947cac354c0f502563e3ee0d9b41b06f54da1fe256740fb0f81528ce8df210f5831b2b2367)))))))
(br 177
(br 107
(br 219
(k 7 12 0x17e0a8e1e4148f2a0156403414841702a11f0ca160ea3e197302805bb8f33d1761ea559982c9505812be4f2054bcc2c0a194bcc65957359030955947438659507deec175c1f0cc5e0a13cca0bae16d9435878b1c6efc950f8fe41b618157)
(br 211
(br 145
(k 5 8 0x32c7afd2269c042a1a10ea2b20682879851965)
(br 100
(k 6 9 0x9cd3c39808ac342a03edfa910d5aca2421d9ccff291870ae521f70a61c01baa890a1f76be71b)
(k 7 11 0xa9843b0f162829bb57032878b5b141406d858aa21902b9f398a2f12eca406c3c614ba037cf6652ae17c8021902f3b98798b62fe146c854086c1b40c7b8fa832f3d5642ae61a0d834bd35910345b06c08d4131c4330aca5e6064e2cada0e206ea00865cc1b5aa044a8fc8951f94f78f70ae136b0f11af7695b705e721)))
(br 227
(k 6 10 0x38e2a745e639c38686c730fa8165e3502ce65e60583386488bdc7b30fb61a836543886a54308d818730d2de2803590cb59147387e7)
(br 243
(k 7 11 0xd5e479af313a2a1475d94a419a1d8cce1a068aa01159c421153502c5e734f026ae43c2b2ed84201615cc43833214f1cd4614388688735ed98d6d5d9428b5854f215d4434d45781e714abe62255ce61a099a81a791656e2a716d039b58696d7cc7133e702c0d732f395)
(k 7 10 0x2446717dd81f93aa78ca270a4e8e2ffa0a994a5b4319cc34153294979805852f9885334e868854f2f0334e29674cae2da2b8521632b9979ed85b6daf988957398685b6505675b406b9979ca8054f1cc5b3cb286d447345006e339ac9c44280c856ac50533e7)))))
(br 195
(br 110
(k 6 11 0x8f12060140ebee04508672a06b23ca8c5257b9c6c610853dd8e3c978e727b8be3ce71b29519e8c207f3c322a1b0a16e449f9a7d90243366513)
(br 103
(br 209
(k 6 8 0x3c56e07891f6eff23296ede65e14c7e4426c3d625229f223c818923e44812fb77505f54d89ac8648f1fa5)
(k 7 11 0x7627cac83527cac828b83522564211fbc086ca8cf26da49b06a78291c470bdc6a63f0a0ef8c3b910be0542170d4478917cc4dd9dfc835152917f3d21a5f0b0e248363f81508d7355081b032a7f6184eea14f9047bf9a7e6949f2ee179e815e3529ac28778f1dcd47765956d))
(br 145
(k 5 6 0x2dc42c79792a0d6510aca428bcec21308bc21b71535)
(k 7 11 0x409e8660ba88d804544f46ca4199782e360cb9cc52f381b72dc89351841f7379c48d98a3085626040ce15ce3fb1b0cc1b3fb2179e041b07ed4634e28a9a92a0b8d8d66aa3204ee0db19ac34950bdbb290862a2400e2908a9a819908a94287286741ac2b5c48d9ae1305e217785652905))))
(br 99
(br 219
(k 7 11 0xa100c9201c08614f91a82f033dbb206542053e46b7635ca8b8283b8900dae42109bce0542160f410829751302060320ac22ee6081211f12433213f10b8bc541f0bc141f1c63dcfc2118d3ccb94a994ae04890145d8f7ec207e166a39cde65236653b57)
(br 227
(k 7 11 0x426a6510b22e314b0bb605e44a11f14a3f30a9f24288521a5952940983f30a3e9f25e642b8c610d4ed3e61c2c0842aa602b4f2287ed893883610c080bdb2f0bd025e61dc38fab89501895892854615641f71911c204866c8e5e6871f73)
(br 211
(br 145
(k 4 6 0xb7211502c2b1e730766a7765)
(br 110
(k 6 9 0x145ad8a145858a1e630854df6d02a3e5e66f83e5e74a2b8151f2f32f916e0a19e72102a8e9b89)
(k 7 10 0x1858a03b3d85508d8155d818908ed24294285e71b408526b6d8e2c6ca4217c80a0287cf386b62828523f222040c0a638f8ca76422054c29028523e8f12ae23e148f290a6ac47a06148f91194178f2f307f222bc78aecada420d86a521ab588e9b85890b)))
(k 7 11 0x1237607e5ff4bb1385102c640a48331f73015811f0b2f31c58a2ba842d3ada0295cc57715f4cbbb707e43b8fdda453e4853995cbcca11cdddb76c328ca0cd8e06cd5c81206142c1463c56c2157395204e6328caae28565cd4471214ae39994c36ac50533e7))))
(br 83
(k 7 12 0x16c0c3e5e7021a4d421508131af3dd8d821098ac081f91c44c85941416c52c23691e5e60a58477de36d5c78c892a27c8832408f97986ada420d8111581054d6242c0a721691535e302a7a95037cf020866c4ce71773)
(k 7 12 0x4dbb85c11570e348c79d842109e9dcf22cde4190b170213d225e5c63485c28f98a9a95e151370b1e0b730098090bb8ee16015dc3b2ab582cd594210a235211235e225ce0a7a35b3850e75e02f39dc2135bb03bb310f487d4ee1ac22766aaea11b)))))
(br 162
(br 178
(br 185
(k 7 10 0x6d0f55483e63e1bea24205c4c181f35915ea3061b47d06169f21ccf42fab0f76a4b34f9848020d9e70c74c703eedfe7e639653c7c02e7cc665e1e8e7cf90f5112362fa9290bd763a02dff451730983750b2078acc7de242cd9aa8db7f10fb8e77559c305)
(k 6 9 0xda32ea9599c23e96a4831b43fc1f1960d3e59c2ca90656d1d409599dcc4c1fd9bb52b2399d4ac0ff6703))
(br 176
(br 181
(k 5 7 0x732888373870ca15c08af051ba901756e46d0776caf107b6375210b065e6dd50b)
(k 7 12 0x162a6a0f50544180b28e80fb1503ab901650ca3ad57382a652d1ceb91f1722a658321231ab0232b9c75ccac891061ea4210840f490868e72b035b4757cc3f12253edba448fc43e6429f2448da4206c84108fc7802836506c350d0eaa5aa248743d624bf40fa0c24248686e253e42c67b7980dc487a972de70607aae6ccb9e70585))
(k 6 10 0x10a1b624d90543b652d750c321592301d3286f041d328362c8408614dfa11598913ec51211f7303)))
(br 182
(br 173
(k 7 12 0x17e5e3a1505f908eb883a0aca03fea40f949941f151d2b1fc81d9dc8585420a8eaa129a906a9f354ed807e4cc7c0a7f6a975091ce9e108ac40908fc9d58c3a9fdb9c14746c338d58402c28e8fe41199477b63887c542243d4653fbb92fc47b6c2560ca7f35f9fdae442b2f386a1eae207a8547f60a1f6d0d)
(br 165
(br 107
(k 7 12 0x2d037150e398d40fb987123354f91d40ff23046529f20fed83d4bcc1cc3ec54c938b2d4b680dd48cb5f2790a42a1ad5f3527943b296ba88721d4a9f20f55923084af943c4855eeaa99725ce147301e2a255969cca52f98b2a95287a90b28710fb4a745444b087c1bd64e25a46730d95)
(k 6 10 0x6ac09029e1db28ca1b192e6af0a242cb6e03ee640dba78a2ca2048c6f54652078c0b6e5c48c8507e05cc3584212754c650d80de19187f9d81ae1d49d5c44083642ea731f15))
(k 6 11 0x1f7198e93e141d0163aeacf92016ea5948dc465596d0dac2368a802edb546d548e354716d0b0da420acb0a0cac3aa2e0e3aac2388a8656d1d6713)))
(k 7 16 0x20dfd94812a82ad9a89b66d0165a90542b05202daca3a11e212a82a0890b2d4b68582a042b23f207432da085647e40595cc106196d652103ae75c958520fe526b52194a475b4548c19405202ca8fa50b1195ee60f519475b44c204548c328eae44c1cca6a5aa0a8f29e3b0a568e5745))))))))))

set_option maxHeartbeats 0 in
theorem closed2 : ClosedState (140 - 5) 279 (0x10042004100000000000000000000000000000000, 0x411002490010000000000000000000000000000) :=
  (br 100
(br 98
(br 119
(k 6 9 0x3b1fe8ddce4772b12c1e3c01b0814958bd1417309290a782614c74c23b14c034fa32b276c4127a68ac23b2f43)
(br 115
(br 105
(k 6 9 0xa65e23f0bd63a21564a779f299567ef6278b563278cb31eca7a958bc17aa7a7c1d77ab031636a00a4a925e2773b)
(k 7 10 0xf24a13ab65615be9562b1cb68219f0a4fcbd43c9c89d03098450308dee7c7e57ca0eb443f211d8232b1cbda6c782392ad84f14761004455bd10ac7922ad82b6eda91d840c87288b624948ae9f15d45e494830fcb3cb20b939a759870374f18305b8772b7aca38722b678563f26c9bd6439190345214f))
(k 7 12 0x2192ada84431d16c0b0a6023b1e43d105b9dc041c4c3c928f425268597832b705eae9a8605e230a05e230b3e0bcb5e90943cc454401128bccd2b16cb51107131d27064a2218588610c051e164a064751f1af62d8863a4783a4f1a10d6c10ea4ac74dc3c8559bad8da37111d2707039d)))
(br 82
(br 119
(br 126
(k 6 9 0x771cc3872a228978a22f030ac15a8b080d0fa87e8a524161496cbc94d711c29872b15e72161a6fab60faee3fa15826fa93d3292f45)
(k 7 14 0xdd2ad31501f1472b0bc6bc1b829b4450593f4c27e114dc455b15e98af282a7fe0ab185e215e986a984b8f0514081b081f33542d448f379f928af30ec0d445aa4e98e8680dc55181a15856057f030652f4c058681b260ca59f8a83856158a8ffc288fa91fa5e26b0d17))
(br 113
(k 6 10 0x1480e7eee507454070d1fc81a3f832610d030527ee15f281d2b114066e2a0184f7cb2f0d531fce98058093bb817151f412ea8c89a015f6344e0280afa1925170d3f)
(br 115
(br 161
(k 7 11 0x2bb500e02a22e4fa8e056929a0ced42f749cbe86bd8032b2680baa1c80c3941a3c78ffc6282e9ca70bcccb20cf54fa3206051256207470d2504717ae43f39110056df434ca4bd341b4442d5bb911ce63d140ce7e721ff8562f37ff487fe2b1f31147222274e2e414cc3088822be2250b29e3bac4776f510fac227d21347c4bf2bd494727)
(br 84
(k 6 10 0x522624a8d720b190674c61149bfc5f304abe64632a22351c0fd558a4615f07d4294557492ac61393d185565a9e0649c05a28bb45574f77)
(br 126
(br 157
(k 7 9 0x12aae4d14ca91cdf4770b332a4a9cfa7390ac41eb976562583f197d549cd3898722947856eb14b78252b0ace67739590e4640c539ae67da1d6bdca0ee72ded78759354be26ab8c27935ca6dc5a778347)
(br 167
(k 7 11 0x28fc8a25c9782b590bc2f0f9558cdb8deab1c9e81a981611adf6e1c9e81cdcb7ac818fee0c9fe5d42b3f99c814dbeca3c0c1cdcac8fd391a0b0c339c52edaa419799f5457cc044f411491253f53d408a4ed839593fb9471af1fe07d68dae1fa6b9480a0f53933)
(k 6 7 0x1768e5a8523eaae549640b54898cc3b89822793d47390ae8e7d1c8034714c3d4d733b507296035161)))
(k 6 11 0x57f480a6f3b0aedc7a308380faaad5c960e22a981a0511f5a711928382602c14954c18c4c9ddc6409446bc2f0d01911258f144dee051bdc0b9609444a2de0e770349))))
(k 7 11 0xc47c55c9aa0b8280caf2895f477fe664a1a2bc942c5080ca187a72dd42608e7140f4a4bccfaa26b2861d1c1c0643e4b5e00b836083e024b5e8ee618a7e05ca1875112c4f472861dac17c5b7069789e1601a1bd643222064a3f91d8f))))
(br 90
(br 119
(br 185
(k 6 8 0x12c1cecc419098e474146bd853c27b0803313b274743418da8ffba0b9984e91828a6976612e743ea0c4f744b53a92741218824964a928fa83213453715)
(br 65
(k 7 12 0x32926e0613026ee56099c8e8c29e308d72b1d0d03f56605f341304cc47e607ba1897403b79f98621c8380e7f0af4c25ed2740e6fbb6a106266e2067f4f15664606e4a323107eda0d173315)
(br 215
(k 7 10 0x4c621848a6212098ac13158ece81ebc9d0389203b4d840c03b08ed2cf61a05613314935c098198b0a79661273b9a098a549311f981ee99e191888a2e663844c09818fa9065600983c513452315)
(br 245
(k 7 11 0xab3408cc55d9afa158c2267204d9a8615d9a0395868e841e29189dcd1747e6098e6d48f746d3e82effa662b2601c3f35e03ea462a6e0995831a57082a12fa4a1d85b0fd0aa99264f09472322785654cd2c2b0a8090d177b)
(k 7 10 0x254b1f6684f2b0383ba9310310e2a7b0fd4155b057b34a06a6518c42d65c9ec23fa039d9ec188fed449e68261f53f39f15dd09fae1518606621dd5c0bb69c9ae068545f35bf4150f87e9dcd4fd33)))))
(br 113
(br 132
(k 5 7 0x4b663f13f5615b912a3ebb8fe3e4031d2b0cc2e1fd3426127739)
(k 7 10 0x50815819b8564a3a129ed42285342b251d8f943003818fa0f31992dab08c5250e40e063aa10d02e4a468185246b257ba6099f85942098642e4a062476a0bec3f45d23c505ccc0c3426929b41314db419e984b3a320212b942b4689674a6015241c0c530fe9a258f9431d15))
(br 116
(br 202
(k 6 11 0x34c56755e4a3ff094578069f37660a89d83a92982fb1f26095f869f2c32e0bf31f2863f1012bf9a5c0c396d750cd784abd2909a39230194292ce8284a3ff03151d)
(br 194
(k 7 11 0x288ee28af06a5d0cec1d07464014fce7cde09676d424862a1d4742a3fc93f46f3f51bcbf5bec2cba8fd40a3fc8ff29fa3542a4b95e180e254bb79faeeda81daf1ff87881fa97a0b5e3a0143fb6a5d15c503)
(k 7 13 0x1d81415a18ffc5712d7856216ed4b5e5fe076bc7fe1e20a89eebb28af5d2251dc5030640a1bc7ca1050fd1420a761642b014ea2b8f92bd3e6a50a3a3b30818fb8151303422849b8760f5071ff8578e9843d430a19775e8b2e04c4a43068e84a3f3159d03dd)))
(br 121
(br 107
(k 7 9 0x578460aa990a2602128259f0954e3e50c0d2c8cc072708ccd26897744d01494cc5464098a8ac15c55242b91808386b8ac989e340715a6b680d078c6894951b811af0692958020d07152925d176341ba483862978cf83f4c55d251503)
(k 6 10 0x1f53edc03d7a492ad808a481808a4818da2b1304cae249291c7c809ee84a460e11dca7c9386e251ae920b068b60b06a68ee6f1f286bf))
(br 215
(k 6 10 0x2789e5311da89e165aa289e11938a7623d89eaee42ec4c252327033ba230036ac21d0307e51493b070b6121dc8c9c1774b4c345b4f3905c334fd7)
(br 245
(br 202
(k 5 7 0xaf5bb73b9c806be806da722e5881a27394d)
(br 226
(k 6 11 0x7b1f40c369195664b78185327b7d8263e81dad184e08c9dbd443d4574a9f61c21a99dc3081a7a29762528c190b0ae1c0c1c451840c08a19d846197b39)
(k 6 13 0x2a464a9a52cbe83aebb2158135e9f6062e4fa3dbaece2acc1385c0e060f84f2b038fcc0c0381a7dda803a893c0f14258fd98fb8061ec06a607af00cf61a55b2c9c7b13e281327b323)))
(k 7 13 0x3344f0314a06a63346cca87e40c3d48a0b93c070fba0067e69fd27dda84f0fc81e2acc3dda944035798ae25af60ada98a6172785127b7d87d95b5a30f6030f54388806870f70fb756229ecd903390010b0307dd12c223e8b84e9a6489cb117b96b99b7e803c559806a600c1c0c819cee82e2c544b672d7334fd)))))))
(br 74
(br 178
(br 176
(k 7 12 0xed3c781d4e8d50c610d0763c0410c74043f48f30a84036de3c023bd6b21d617dd3ee9d4b1e01590d5ae134948a161183151b401c129353d45292619711170c21e8f9852619508cb973021201c2e5e67d2182e9ea01c7e49a52859d27)
(br 116
(k 6 9 0xccbfa2a5fc4b233bb12a6a964ea944d0b99c989aa10e89aa10e9985b8eace881a113b1a2b22cae80684494fd694563c198f9743b0a8283c40a82b4e4a3c8551424a1016b20515176f)
(k 7 11 0x123ac445c119d003a4bccbb793a07d674660a2052412de7e5c89a3e1989ab97b4905211d1199ec746d3ae5cec05c0d09973b01ada3ade21924c2164bfc0a1abd8e8084a36c183a439d10c8b020047d0d05d2adab20f8a3c417060863e24a4b05351553)))
(br 202
(br 116
(k 6 10 0x14249a549464de17d8a59f658a1b72fb09a1fb1d50f5835a70ff40d17eb6824becee3c1d285b46ade3e0ec343b790ef2c1aafe8de7f317c2e19a9bb64819354b0ffc4935931505)
(br 146
(k 6 10 0x3a5e4a0eb2e5c1245e4a49aa572962a218bb4b124945404d5020743443cb074731e00a966a2b0e1b55c1d22a6861354b1f)
(k 7 11 0xd6742e47c38f21fcc78f82a27056547f21f5c23987668971aac828b81ae68a886ea3f90541ce6d3816da1781b1e869bda7e0363405371145ce691e3eda04f2e813f4ea1a68fe44b93a1ca10a828be790a0dc6b0a966be6815052504e7e096e4721d89cfe5c256d91e2709456e675347f2058020d172fa4f2e351719)))
(br 146
(k 7 10 0x1ea1c92f620e94259ac38a8f63d9bc021fa1da7d8788352fb43b2f14010347fe2a7682a329606a021dc7a58f8970f660d52c22c183515058708a7626bd8fe78351f9bd81b43e5fa963a7bb31f9)
(br 94
(k 6 11 0x252fb318f3b1f3ac4f0e0d57fa2a0aa853f4528ac19421ca13da039643f43fa1a9ce16b352e881a359f158f01d079d10c3f20d05c7cc43951244f5d111972713)
(br 214
(k 6 9 0x129425fb0fd12a4a10e746a962a1ac24ef03f32a533a4e3644c3b1f3113a8f4b0971e0943f4f6023e25c38a18f09d3576a5894544b8486e250741dd3079d271319)
(br 70
(k 7 11 0x9a771e62218a12fd07cecf71e3d8089c6447802b730e897e87f5790cba3ab200f3a5fa01e76949c4c6110c74430323b1e357b04d1f0d61e3cec00e263b3a81274fb032d104d9d8f7b04d2f38f3b1f1848f0fd2fd8079d271309c3f2884cba2f58f87bf5)
(k 6 12 0x218e832f613b9a320162e09024d409012078feb2fb1ae957ff079cff689f8f41d28987b19871500913012756f11f3e904c2e439527)))))))
(br 146
(br 102
(br 119
(br 180
(k 6 9 0x9d036793a3f367a7d852af47e6926f9781e289257c98922f2524c3fb5d8bea5729666498430fab7981f1a9bb1792976434b47)
(k 7 10 0x9311d141301e28479dd516e3fa91651d2c25a28bc7d0175296e14908ac1473140caf6c7080d24ffc059aa030652c7d5bcc258e4ceec729747cd8a561a4684c962551c93130652e7409ee9068e048e41f3933f712a564a9cf2a28d3c3174870fd00ac9bfda04ce4339383c56d))
(br 113
(k 5 6 0x3ada1b828162185c94188fc2d15340085c941bec8ac0507030d)
(br 121
(k 7 10 0x181d1581a4c4c854b0a90193034492f096923a060e12c2c090eed8011d0dc244405d182419e58e8282f050145c12010d2521c3eb6a384b158be6fb62fb0c2b0fa9fa8880ced87b9f6661117cba161a6d038d)
(k 6 9 0x34940e17576069309412d25b4868e0947ecda090ba664b43050dd7a2ea3ccb2fb067c262ab82d29be21ae83723075bf529285bb03af31))))
(br 78
(br 152
(k 3 5 0x259d043d32b811d)
(br 92
(k 6 11 0x7794220941bad4bfe7f90c91818963f5e620243315d341a861982928834387d0d14015bcaf0f90900a1f2860143e7ac05b50397)
(br 202
(k 6 9 0x11032b8469b2e07c49579707b2e2f0925e0a00e5c032f6f255b03d034948b2e7212e8c8f1fea8914bd8412ebc1a68adcd686621487fe57b6878825af06a49784397391d)
(k 7 11 0x4a295f7a4232e0465c078b14bc02dacb92ad99e1ff834647fa15d7fcff219230dc6d958224b5e36cac1f915b6c950caf0da51d6010d051d102144ba054fbeb0f90431f506d29bdc0a81b56103))))
(br 86
(k 7 13 0x6a029789d60fd8f204041bcbc14239588e5e1c81ab7829799f581799828023fa4b8665edfa20172e2f130af332f050fd5b05e866f043b59723c79d85ba7978873a350bc6ac23b4b0d41b98444b72e06d6f5b08cb8d6bc16c3f40943974ee5c19f583f4d63c1dcb8d11dcb88aac369c934bd0d14408680421a696a221581797390d8f7b)
(br 94
(k 6 8 0x20d0ed10bec0c0192803252fb5b0d411af2186a1aa186a4ab65790cec6d1ff82df2934ad0c7704068f40e3a2180d2b038e9a89a0d8101)
(br 70
(k 7 14 0x1b81d5bdb0231b81d6c07291d6d0b61d250941c4437368f69b0216f6c292db69a8ffc04ed9b4018e81c44046a4740e0223a064b3a06f68bac0c74c2226207404d6bc4d1b8723a3509a160e4becdee3a369aa7e8250b68a6fca111ed363e40acb4742dc94bd6f0401918144d0e8d5ec050c218a4d43502619829792ad84335614f)
(k 7 12 0x55cb8032b352ac2c97558165e5582cab432adbe5e4ab60389251009a8a32ec206e220944545572e35009dbcb9c80a2c814cc61b781945561572e921655a192ad8033100c1c433500c03519761b5))))))
(br 178
(br 42
(br 102
(br 116
(br 180
(k 4 6 0x33bb0669d7f1a50d52cb927694173393)
(k 7 12 0x53830affd38761341e6292d0480b6db75d09ab94e82c2692a7daed3acc794a173271ea52337c3fb5e8074d068299de58f5d2847f6269b63c8d640fd37dbd49312c2c66bfa0b8d6f7b70c2302c3ebde3f0224611a687217cd0a7f1bd3be3c8c2297daf4932301d2b680b23048d407ab86058058a56e1f56d233f6f3f5))
(k 7 10 0x110227ff5d0d77e744960a0c0aef0d4811ac182d6087d67415741aceefcf8460ae77943511c389d25d281a97990e770c1435ed3f012ba010750c0582d9d04acae8fe3c0eca8022c9f85c08123f3513))
(br 86
(k 7 9 0x13f44fd1309edee28c7e1987da6687d0baca780414130112f43c106a3e1301394263d84c7e3c3e40ec1704510d5cb86a7284cc771e621665c1217a5c0a2e12f1eb68aa10179728604351ef602c340b86cb92e2f8f3b6f)
(br 94
(k 7 12 0x288b2265089d3c61bb43cce9bfc7f544028fa95455b5080e431465c9d3c128d5434aed134f1076b51137e744ea1e0a3c271425fbe9e1263c5820b93f3d411508ec1c49034ee5d7e1d51074b7218749c4c3e43ca845106a92a1233b8f31)
(br 70
(k 7 13 0xd50c2e84c78088b9254f10a424adaf8845bc2cbc5b10d84d53c378585b929342c115096c1d7e1d9d0b20e6f07cc78021fd07c9aa883f91d10c1368cac0e3b3a1e67413a684c0856250e80cd44c095b80b142663bd5538770b1e522dcb78f98f03b6e0e96e0a1805af1131)
(k 6 10 0xb0b405c7f97edca49725e0c4ef20496f2f4b85ad8b6a15d00d0f92f0d4c77c112da84065099822165844e1f21257ddbc2487f5bc2ca123d84c54431dfb5)))))
(br 102
(k 7 11 0x1a6a11048115d55ce93aef015755640826a2c1ae84e91c180eecf93e0308c044c218432550ac816041304c0fda6a7e01192aff80d670c1d919654a294bec3ea0fd1f86d353bc308c76de7ea2ec5c4edda192c9f930531)
(br 110
(k 5 7 0xa10b3e9575e9e199ec05ea1f2a32e4e2225d5e9e2f50d)
(br 86
(k 6 14 0xb782010c74418e08040b2454f0bb782d6c045af2e9ec2a11fd1bf44cc3050e5cc13510c1aa848cc63cec234360417977b)
(k 7 12 0x12e0096d14976101402dfd11ae6a6bcb8c45b5280a50acae8fe863a2662d92ec206072fa2b086935fa129b85624a7d437450111972700413289383a8604f6e28a48ef5e164f8dea23b1e12cf76621eb9a91e09c4d0e041bf4444862dcc27ea68998ee3cc43c48f4f835430088fea48049e5d3c08cee3cc4d10032e4e0313c5)))))
(br 119
(k 6 10 0x1ff84b1e07d8f9b716b7cc50c04cc50c0996c761a4a7e09e290624cfc932d3084a321331041ab8ae4c0d255f116c7e3f808face815869b64c1725662b219030715)
(br 182
(k 7 11 0x7fe437732d8a0e0121a0f023fa807629387c8860d13d580203a7f0c26469b64a322b3a05b823a6139b141fa864772c610d30457a7fc772d0c2ce0982dd2c8670ca529654ce15c33d5cb01cef0cde7ea19af42fdbb051531)
(br 105
(k 7 11 0xa1007c95aacfd342acfc9dde5c15049dc7f30205b823a0b47db7c0bd65cec8aa13f074faaf22857498e91542679604d4a02dd87d43ffef2502d142699c98a9880749d5d341d6fb147e6b998fab20acfc9c1d15259d)
(br 189
(k 7 11 0x57188fe450868623f8f27455346f1d93a2a0393ee8f67327456cc154f8c450c79f84f1457188fe4b950a689d1522a842b0af3a0e4fba09a84f7661f80e3109cfd7fc50988274a50bfaf582b3f8a9205b1fb748ec787884d1909c4c658ec784e234645427091fc86e7f020726f3f279701)
(br 203
(k 7 10 0x4f2ebc1a0fab2c095f49b2e7f1e0e83b1e05ce84d0692c08a92e3d89c4427578f6277d0d0cc25509d9ecab278f0370692a34b94d9d15090941fc8ac0a3c3f970073f27ebea943e92815394d190560f741502a3283271301)
(k 7 11 0x97af204e64e034ccf60393e583eacb00725973f8f07f30204dd4fac314a4b1e05310be23f62d0face8a831688ecf601d572e8127cb0627e139ef2e3c3f8e83b3a47814c45424154783fce8fe4543f96586e7e1b0203aac6601c9cf6d73f9701))))))))))))
(br 94
(br 146
(br 116
(br 102
(br 197
(k 7 11 0x352525d4828ad3933914c319cb202ad932b4679322de802ad03fc0a6a3fa46008b35a7699c07c4cc7f6a4151c1a9194a5d236050a07f8148cdcad07fb383a852e81ffbb8ce1bbe85494086a31868a47f4298f5a903)
(k 7 12 0xb28e258cc144991404014dd243729352300c15b0db2065f6204ae060a01b64ba2389f3f5032fb01a060a3fb4a13edeac100ab51c1aa283397b808f35b26464992c14e51aa7f4013d4080900ac9b80f5d0ffd2502f229c3fd9c159c9969fd3d4089f013710b3eef7927d5ace7eaa503bd))
(br 92
(k 6 9 0x4a3a020da463a2b47c609fe8197e5d78161719c2e33d6f28297705a485e171766e6703690dc5e0499c772c3c0bca207ca1492c8d0f490bec4b5380c9723ad1f4172c3ff010d)
(br 97
(k 6 9 0x15ba223429bb2fb37d763cdeb7b8183e06b3f220a057dacf868fe97607de87e81b181daf2055e060fd01)
(br 107
(k 7 12 0x1e59612d78095a48b1825292458cf382548941997e814920292d78960292868087e8696587e887929004cb13d58f762f0790fd29bd49128009fede8bcf6bccb3c99c5e40dd91b3e1e6b5443c6719fa466050d03)
(k 7 13 0x26ecb448e4b8d40d5e2b4690bd106b7602faa3fbbd0b1e4bc054880a1ac602b487e8523f500abddfa502b373391a043585bb0c75aa22788dbde50dc9e6909f5aa3aa164680a9f1fd00a6f7a1bdd944341aa491a1d4f4953c25792f030f)))))
(br 92
(br 117
(br 102
(k 6 9 0x17348ce23ca178a3d41788fe81fb41c6e0b4a4de892172e6ffca701b481a046f79486093fd21c071eb761fbafc0b1fb2f)
(k 7 10 0x1f2b51f88a44307f41f206d22d8b603e52490f04348fe8a21f396156e4721c87c8aa4bb35796621956e434b2e0c5f91f39a7110420f90bc6cdd41280f944b49af0fc40f9afcb0461f6d0b80503af154030f912ecdd425d9d3b49799602e8e033f706e0696b22b4fdcadcb8309ff16c10b3160ee095b5e23fa0f4e52a67b31f2b))
(k 7 13 0x12534540aa6868568295bcac14585e22248272ebc41a290605250720af62ac052280c7f6ec1fb3ff806e555a7b8ae2eb61580195dae98b52b2f108e3e203279b4aac581183028528a4187def042b438c23e02928ad1f0281e5a18018fbd82be71568c94e75383e5501bdb480525cb0d97))
(br 84
(br 113
(k 6 9 0xd0711d22562183da30d7b22807794ac02819b8a82b8d0ac94c70fa0e2b3f5030dbd18415de8567a1a1ea18370d01f6fa46b68f69a05d3155b0b62a0ea198eab04a3e656070dbb)
(br 119
(k 7 13 0x6e11546bc1a2a56e0d2b2341c742fc9c97651aaafc6a41d0ad6f4c0d28d143a6e860a52406ae97888e95099a224adc437fd1320c7c463bf1a905d8f5a3259b82597ba497486ec4711c7c42609894088e44e0c0a1fed192cdc2f70965ee27a600f3399f2597b90de89f47098053fd17b9b87fa248ac8a1b92c3ecbdf4c2901f73e4b2f7215b15)
(k 5 9 0x3d5b372ac7a1527e3b62a158db0336a39b629a93707a1ea0356c5634259491a290d071d)))
(br 76
(br 204
(br 117
(k 7 11 0xb9fd955355a29e1c77af026eebf229ef1c56bb8437e279deec7b5539110f6aa56d78e5230351c427b6922cad21293d04d7b2b48704d23de59780f9c99decad210b28e08e3ec47597f517322474f10f43abf11d7d71c110f98b2b)
(k 6 10 0x1a8ffc9d0acd4349d03a618b07e88e91578aa1a432e578561a6a4a1a81085cb86a212f4f450d40b17a78d2636598e1d8b0d7b))
(br 212
(br 72
(k 6 9 0x4bd55c8f4394dcd4ac72878a31e87aa9d25501de4365c12f555e4bdc8ac7a1f7e0a43c5697d8a71c4ac683cc25792a6bc1a56071d)
(k 7 11 0x2513f442486e2b6f50f074349e15b18182b13c3e40d3f40a4f40cff603475a40bdc3c7f41fd2163ad0aa07a7e880f552102fd50acbadea3b874843c0c0e8180f55279084f17ed84656f69fa16cbc1ffbc8f2dea05957441e9dc3e4770331d1c843c0187f475c70f1dadc1))
(k 6 9 0x18662a4bf40f643dd883e42119824a58ac3c0f6704538be078e006f60f0d31d565c07d8698e1e3b160a717e81ec8729e97c0f1c3c2308496033d1dad)))
(br 68
(br 204
(k 7 11 0xab61e8784a0b0357f3e421020e21959fc40711caeec941a958f51564cb10807bb4e80e3d811aad8b11a9c8f514bf11aecaf109e8799809d38cc21aed2429c4e54ac942388e7d4e8a6a0d67d4e02946b35a1aa2c094e04e7c3fb4a10e5e26a0d61c5d5b7a08e7c35ad04e9eec3c54391e87dd0e058561a0f4954a12ada1c882a0f1237b)
(k 7 12 0x5f9176866a0bc6ec7b2fc0d6e5c2d82d2e6762724096c3561070334f07fa947f46104d0b13eff6c721f7a25efc1487a1ad9e83517bb3cd5ab2a50f61fe12d69182d350480e4992ce8090fcf303c4b5e90cd67ccc1bdd84a0b70d4a09178dd896bb5b3500e521b84836740d810315))
(br 180
(br 52
(k 7 11 0x2dec7d14b0a780e6088982b6308c222018bd6c2ebc05b4b2c694f10d32e1f21e40811a303c9ea1207b94a4d45461066161e2d8745ca388c5fa210f6920456fc2fd727a390f0d5722456c6672862c56403a51a66a81bd158b0bd35150bf2a50f2aa181087e0b2c0300e940323152fdf)
(k 6 11 0x579ed623c96c3a7b074d45f90b75f725785f9bf12ddeecb655110f390ab2e812056c3a0e046d2cb031084ba7bd8f64f10f7961f21fde2786af621df2f))
(k 6 11 0x7d68032fbab0a7390f40840a8cac539c9e878e8951a8dcac4bd58aeec03a966f6634cf4114f71fe398e4f709ea6a967bb11ecb14f7ab5b156639ccb813393555438b)))))))
(br 178
(br 116
(br 74
(k 7 10 0x17a508583ccec0a5383ed3cb8b8db14d3849380bb056e5e0d271101fb5a07ee090a0fa25972f1703bd6124ef21ff8fd55a2a4cc143ff1982ebea1ffd38bfe0b4a022124e258246a17050d6b6f454a1017972f05c349caf1a82c338697f9d8c1590cc39509e5641319cf8a7f8374fabc241335a5158f)
(br 66
(br 102
(k 7 12 0xffc9d5a2a564149f37a82e4e4f82d28460ff2c8142ead0dcd45902dd84e4f82d28fe8eb53e09827602cf85d276087692060d61f8627028b80a6a1ad6de80187fd39640b01ab407ca9a9189535a58f)
(br 92
(k 6 11 0xad390182e06d681a02b2008f8350f2b5861adea00c4e0e89a1a027ea03c755fb518b40c6b8613566b48c1a8782e3385eb437b42f52c34170f05)
(br 132
(k 7 11 0xa206225b9e4065c114e8ffc3ffa70e4ae0f4f15c7fe42ce83db4113c8da1b88ce8ffc1e0616088221e20725211974f04b4975030f21197172f0b47da7039113543f949714a15240c14cba792e4ba580bb885492346e05b38192a49791b49a3ff011d)
(k 7 11 0x76d3a7c0fc1177da1f9ad0f20b1d0102e1a97cabc160d0f2b5822f5bdc047409a1a1ea18f076b74401434741e45f0c0a1e1fab202e5d5e4bc7a841cc1b7aa504af25f8603faa171e1e1446e28b385e5114525e41b8602de6b43ff5daf43ff51011d03))))
(br 42
(br 102
(k 7 13 0xd77cdea6f93835df0533c48a044dd3d40406ef835dfed5487fecea1bb0929e6009e86a3b13d404a47f41b878740508a3a0b0886f5496bdbe08ec3f42760812171a82f78290b204c349032745c6a1ad6ef840b788bc59d422bc440a6e037a08edc0a5242c0f09ef8f)
(br 107
(k 5 8 0xa1068116f52704092b70545e41d6bc0ecdef49cfdc7fe0cc0a5e63b0d01)
(br 99
(k 7 14 0x177ca20cd463d420177c198ce06a31e038cf3ea33a8413339297982603bc99df4058425b4c1ff858452417b70f32e8f02d3eba63d0f6ddbf42699892165e605bea884b79275f77cb719e7d4b52d55e9d3f751979867a511be80938497d5780fb389ae70f91a883eb711dac78bdb5013b)
(br 109
(k 6 8 0x460e3a9343ca12863c1ae08169ea10f2907fe1e0185c0ba8cbb08b7ef024ea17510fa0fbe4ef21ffabc9e259381e451d9f45c274d11)
(k 7 11 0x6f32e3d07927571e4020f2ae034a3fa1484e2209fbc7fe0f79bd2b401d643abc99f6ab7040dcfc4ea2225d240f4f04bc9382dcfdc232e4e3ff01510810f101ebe76e4ba89b86197078920fef791446a9d079483b4d018f0b)))))
(br 58
(br 120
(k 6 9 0x13d8542d13302fde4fb07880ba482cef2e024e0972e220b02e5fe2b79c8c34ec3504a3ed3e05cd459ad3b15)
(br 65
(k 7 9 0xbb2997270fa1adee9e07ec9e521d89c1613b988e0982050167c04cdcce4ec30334c2e3526d68a83a014747fe01a84c21a1fa259395e0ff53dc34ec050de8c351420e7ee1bd18f8943ce0688a3a354b1501)
(k 7 14 0x3e8fbb0cdfe061487881aff64e30c0d3e2a05f66ff0d0fa3ee6ff6f50339c1d4b270816b371ff8a8084f2701a5f606bfd8542597f83e869bd40c4e39db456941323013f5097173aacd680d271d87fe2a0b760dfe7fb5d81a483c407948661a4b8bee940286dda78522c88e09769f035bb59ad151fd)))
(br 202
(k 7 9 0x7880749048d63c028388f574d0152a6a5ea944e0517174245450858743f907d35243ca5c9c0a2e0a9ae084b2845c9a1a1e58542068e8fe80aa506b4a3fa1374d437a2a26a3496af00d3f717972701)
(k 7 12 0x68e984af07e08c2015d44d0d1ff8e81daf1e43f04047bca31fa2b25383c40d0c34f2e2e068bb2e9e5283a01ef54b2e03d79fb885594b0108c230ff05d64595fb5192c5925974d514987b69ebec4f13c442fb1d2c1d579ca5d973f7013fd2729c4b010509acfdc974a023fa7794e5ff5d1427ee4b01bd01e131e0275d7785802237a8fafb15))))))
(br 176
(br 188
(k 6 9 0x2b1a72cca2c10954ab3015fb03af78afa95e0f93f89faa9e2c1a87a3d44038a721a3250ad5e43450159)
(br 132
(br 115
(br 97
(k 5 6 0x2b030b8f20b13e3fd46721c87201e9838029e777d)
(br 240
(k 6 9 0x74a30107a1a1d5110c394f1f4770717012b6ba018ee2e09514f513d4e1080e9210bbac4fdca729cbe4b203a32cd625bde3e8bc95254be576159f40c1c3bdd9235fe1d3929)
(k 7 10 0x4fb0f9589fa81210a7978024f0b075ef4f0180e5e60b06874a408a48228616a789eba05d25441d05d44115180f583a10bb80eba5101f20e3b88a8c04a42f05d44394bc862e220be8d6e2d4f05afaa777ef5f3)))
(k 6 12 0x6d0701c1e4b62fb6d268381a22e60444a4d5101e28707ef2f0fb07402510741b4741cfdc7c40dc7407eb5f303a0e534e0e96ce81d2913d7cc27844e4af3d159b83a0d4d0f))
(br 84
(br 204
(k 6 9 0xbea8a118845428697acaa06b4bd62a4088a3e29f09fbeb255981fabeb46429e212943ce10d38425c92a840d6bcd7a92af93a359)
(k 7 10 0x2788546d0301fdd49d57d48d7ec0a81d3807cc7c4fd48d4a02a42bf60a81d3cf8a5eb2a8842353afd85453ea807610abe81d1825b91d64c12ba8f893f40750b5c2b4e3680e3f2204079721a72840712af9822d70aa86bdf9cfd422cb942e6a204afabea5dd392e1d07e6947d26955cc150247484fd406cb874557351a359))
(k 7 12 0x27908bba72788a803d3c98394501e4d6c4f1286b267f61b69c1e24fbb591d61e07a7e8a30d03d371a97cabc3a1f16006350f96387abc0d43a1f21eaf4fdc10354b81bac3e5ae0d42c212550d8c781e8f24ebfc8f24c078b8126a4aa18b4f100f1ca78f389fa4fba703cbec0f14e1e43828f0240d8fd3acaa922ffb40969af8b598351))))
(br 126
(br 132
(k 7 11 0x49ab2542eaa1c2c3c7d3a8eb1a068ae169a15fb5568b0bdf7c25088fab61f60e5e01dd4860380e7797ba4975640d1f4bea42eaa6dc47fd385e8ffe700457467a724697463d297564bb17d48ba7a061352403a4d4ab8075b0020e1a4328d82ab2f084abd505db80d073d2597)
(br 180
(k 5 8 0x1037e579d43c2583b0e880f08107611d43f47accc408bc945d0f21)
(br 188
(k 6 9 0xce0cbc3e54481012122c10d788978b41e3aad443c1ac585e2f712f16aa6383e485440bce5c2581210161)
(br 84
(k 6 9 0xe08584d4110072921250074a1dcfdc9642c32e50b9c7da31bd4bdca1284fdd4643020865c2181508210868c2c2181250ff0aa818b04b2e01d648aa1812183)
(br 76
(k 7 12 0x4fd61f5a2c57dc798725fe4ba7e92f165d18661d1f59748ba517d486bc403e18212507c5a788fe9ca0f49ea79213054a21df17b9780f7e1f24b95a3ae197f17da134bc3e8a4732ec272a1d5e1e438e0fe83e4df28472256f5ed01eaaf69781f7f1607c93fd4a5917e1f3da6600eaf2f07a732fd61e4bda46f9787c85fda0d4bc850fc72183)
(k 3 5 0x1fd8590ac83fa2133))))))
(br 216
(br 180
(k 7 10 0x390c580e3d6909fb50873eb5699d1505cf221f789d2fdf054f5ef97a7d8770745f3a978b0ee1e97ef692713c4f645ab43e4330bdee7d3dc518b45caf4b8d41c0682a2e07a69787c82e4d3f3b)
(br 92
(k 7 13 0x17fcf71e4780a8397888fe48f23d7ec8f2d09eb23c840b8783401cbf5c1f31e22dd61a142522b8b6087aa92e0f479d60f957a3c8f83c1215125546370e4f60f65c1e129a0780f088872a06929fb8b5472e0b5b4252b35171351e15494960681cb84b0d006465d15350769042a317025972f90e61d3445a3cfdc8fa30ff3f)
(br 132
(br 76
(k 6 10 0x570311e6d6384a683cb483cb481a48265d1e0e0e8690b0e8788f22342c3a1e2e503048f21d3ac4b690f559d1cc0af1e9c36b48184a0deb9717)
(br 66
(k 7 10 0x5a4339cb85e7505534247300c01cbc383fcbc1c03a5e3c172f7705f93f9bb8782e1d2182f4e478b60e368b81cb80e3d5383a7ee044f52c1d2d9d8b0ee2e4316f3a8b37b80eced2826858f9918fe8bdd56ac0ae175b9da702d9d5b035d)
(k 6 10 0x1de2e0fea3ed42e8b8976a9f60f2229204f7803ce97eff582e1779407495a9bfd603d18dfeb3f31f10873a074b03)))
(br 76
(br 204
(k 6 12 0x1da0172f0ef595495429e3166b8dfe7ea35cd7aff8b4f121214170f01c079782c5c954204a1e2e4d1fca2ac88a3501ef28b1733)
(k 7 12 0x108742116c742187af121c3a0b9087c84213ecbfac1fc948ee38788726a743de55e01ebc3da68689a17c81f30e2e1ed2068d40386abe5c02f2e354f51e5fec3f9e52f95789a3f91d0f8b03503979dce61f201d2e0bebd78f))
(k 5 7 0xaa7cd206a2a66695b05b3a0a96c24fec0f1a5)))))
(br 86
(br 236
(k 6 10 0xd6b40a7606b8f3a0701c14ba1a835c70f2fc35212aaca88096900f694d03cb8d4ee2c4fd2b49fa7627e8f80ed705c1)
(k 7 14 0x11629494043db68d41ac58f6038eab1f03c179d804fd4f6d7067161992cf6029e20a078f6218f00e5ebf05d4e4206aac58211fcc7807518ba7e810a8c5e3c178b3f53b07f3caaf039034621a58085ff581eab163a9b4bf6a31a69c13f4bf7d6a73f751c5ab4ec11928087f84ac59447b019d038f82e87ce92e25078b86a2507057f5))
(br 76
(br 236
(k 7 11 0x1707c8478eb35a05c7f20b9343f5640b8687f2170f3b05c7f2430602e3f9c703e53f5645783c760790ac87f20f11a81e2e67078205c0e1a0f52e1d0d9d034d44d5087517390d43b6a83c42cbaa9cff5545f8b8fe7ac3aa0c5c871c3e2c01e75540f8d4875cb83d88a78dc70918e39125de5c077300eda0ec1f69d0d7d2f1727)
(k 6 9 0x4d0f274134e528180f8b0863c07a9d54950ad9c0c9c294965c3a021fe15c3a064d234ce1167a1f2a4d9d00c1c7c2704b3ace22895340e3f983))
(k 7 11 0x59c582d9ec7537fa5d9ce8159dbfd1050243d770492f1797096c73d17ce92e7731e76ac9c672345c7a1f16b85a05d644d4f8b4560c4e123f95d01a06cb94e1e17bba6816c4412860d97078fa6a2e3f93b)))))))
(br 194
(br 176
(br 82
(k 6 10 0x54ee3f90024a8f078f8024569d743f90d454060c549280e060a02d6d0773024aa5e0523fd069de9c247701970c7a7090f27)
(br 90
(k 7 10 0x2e944b32847c49e207fafd808621a86b3ea32fd86bce022a21887d6294bf6e7974ea8c049c07cd3c49fa5f51f17394a1cebeaa3010ff04f75fb1f79d46027ea6215e371f116e18374f1a52700e4f7008c43fcbbc30503)
(br 98
(k 5 7 0x20507d7ec1d028183083b98bc0757cd3d47f3a0de2cc7510f27)
(br 58
(k 7 11 0x143450062c0fe98a7c549fa9263e20c4fd79c045463a189d43eb0a53f541d4897a9a31675396e701270bea3e2e7001ef63ec04fd4009fa83febc7d0d312941f6294743e22d9d14a62c797272bc5b5f516cdff862fd0503)
(br 132
(k 6 9 0x9a070fc9717ed487e4bd4f591e1e8943c1fe979de5e9c243bcba1852929dc0e924313f4521206146e61d0fb28c221ca0d96da4d9701)
(k 7 12 0x52281a3a06e6a621e0e8ba129cc18141a8bec3ea20747c040a5fa5081f25106a3a023ebf7160e87d4507f81ea56081a02ff262078bf431c305030d40a0ba0692049b693c49fb4f1e050ff1a71eef3f5353115))))))
(br 116
(br 90
(br 182
(k 6 11 0xf23f93a82b0ff672b43ecfc08038ecf97ec5a567ea39c14028a8f882b0ff953a81fecefe0578615aff9fa814051fc99c3feec0e958fe42b67a50751d0f0684a0f0942d2b972751)
(k 7 11 0x3507895a02df072da1fcd683544268789a571d01257808ed48d4a10af0f1008eb68d47f4cc0e41d17cafdb9cfdd4602158242b8e80ebf602da4e34c747eea327d7ec81e7048b90755c12011f130402bf6da0a4008fed29fe54d44dad15))
(br 66
(br 182
(k 6 10 0x1285692f205809380a7f016ec547f201caca57f904b1e36978872152b0ff670ec8f23c1ea2b22c82ba8152b03c2a3fa46b85fc275125c15358f95)
(k 7 14 0x26a947f28e3816578e9d9c20fa686701fbc4b4a51f10f89a575fbeb0ae9b4e034051d159f07fe1e0b03ec102878e87881d3b0ae3a1c95f2c9c05b40fe4a20d008e81ba2b247834ec252753456b4354349439c3cec93159535))
(br 188
(k 4 6 0x5a2b2269980d63c9434670f3b)
(br 199
(k 5 9 0x1d1d83a4e3f8a80a3f50341e06c0bf80b76a5031a89775ad)
(br 89
(k 5 7 0x5787f07067037f3d06bde1aae9495a35bd15)
(br 221
(k 7 9 0x15e0600c0375af1d1421e8f2906a76270584ee622077ac764b82c57268e86d0a6a4772d464e024f9729249809264f8480aa53f80d4822ca9c95cd41a9595c1bcc15fc13d4f5fe56340c4dad15)
(k 7 9 0x27c542517ca549c15134394fd270109c00abccc570497a024e3a1357fd3e1d97fc051facfa483d9d08afebd1d01156d568569d19c3d02228eb7a2ff83feed4aee3a99d4a0cefe2a3387dd95e75bd1d03)))))))
(br 86
(k 7 12 0xab1ec14ba50a8c0a1f13a86fea0212f1e0f4d0941cec0b025979d432710c1fea3008144327086ad4de716807a69d8047ed40509a1f0f1643582a22788f78e1165c255925dedfd404268793aa81f0ec3edaad11e275123c1e77862e85e1f213e3f6a685500a1a6a4a0e3f921)
(br 76
(br 236
(k 6 9 0xf6384a684d591662c4f3a3f903cee368d41c07c70d75c843525f5d56c61384e13abe380f27ab55)
(k 7 11 0x10e31c0cfd4a74a8fe4250704b5a03ce42d856d4d5903955a715c4507a6b68d43f928536b60c26ce81caba7136b47c0f2e8841362c3d54073180692073d623fadb534241293675549c11e0eae3aa3d35b401e4d5c1d2b8959c0265d341284839cd48d43aa6d6c184a951fc80325070973f71f11684b5aa74d59c3))
(br 216
(br 92
(k 6 9 0x56372b40f31e5c2534af0da5f1e2bc0e5c0ac540c4a6a0e2680d97070eb5684a684d4901a072e0b2050315350769003339365c343f90f210f9)
(k 7 12 0x1c4d5682297b8a9ed6a1fc90cf8f6ad691f100eae4ba6886ce5a1588709355b5345d1785f1e15c0e5c1c2aab82ad595ccf4e4a36a6ce826d4848d2864b8bad21b81c7c40c3e49c150382a2d01f3158d1f19d00cba275562cef6f80e215ff07c40c3e49c3d89dd403ce9fd81e0395a3f39d8b2e83e4268789af73e3e2e74f705))
(k 5 9 0x3b4507ddb64a11fd655a9270ec4eee9a0286bc18aae84a4f3a3f9))))))
(br 202
(br 90
(br 76
(k 7 12 0xe9d67c013103c25f29e4350b3bcb86ac31d0741d475b49e4e63220841cc307fb253c43f9275e49d750fe41ffcb8d41dbfc1a85a7ec9d66fb0ea7fa4ff37a8f20127f8c9771e47705bee7f40ee089d277d075e4fccc40c4f0169fb2b103a9fd030031d3f34fd0bdc04c47c4d06a2e7204bd903399386a3a0ed787)
(br 116
(br 188
(k 5 6 0x29f40782bc81e1aa5d84351ffabc770406b089aaf1d01)
(br 182
(k 7 12 0x1ab5abc751de12b92c205265c6a010547e73e3fa408fbc24b17e51b4a0fe784074b3f5bd07d1fcc0ab8da75e11bf4fa9776258960eab8f88972a757f186051501fa2a79df1d405150ffde7041fc9293eb59fd01c9)
(k 6 11 0x13413bc8055c354b2ecb2529653f40d01050dde1aff8a5c36ccf99264b7a808a83ac902e4b50868022adea3fa6f92eba4f2209a1a1e1aa04258385c35840bb241c576485cd4546d1d05)))
(k 7 11 0x4ba1c06f29ee00f3a2a4f7051ae8610f25e4830253a0a2aba00f1bf3d0f2fd6c45cb9392e21534a1571fce60c970306a13d89c81c2916d3dd8213d881c25af3d055d294a1810f54a039464b3dbb97014f)))
(br 82
(br 126
(br 109
(k 6 10 0x13c582cb7b1e77c4d2bc5214b077c17448b12c9a26c380f0426aca2c42a695d970f0612dd40f4d1f5101c854d13421535fc53dc4f7b35898eb151872cd62df0527)
(k 6 11 0x7a0232d440232d44bb1fe174fc113d39004a45d2847a03021a13805dc08de902b6c112f444e03c1582ba40a3f4b602138538201304026a07d8f821ea207d82a2018f0b))
(k 7 13 0x21f2574c1439d88f3beb015c95d1d819823a82815091fcaecf8839f0731e23c248f35071fc85fac02f078203c7f5c388f0901a6a0e3e048d4071f0fe40dbfca7035071fc85fae44cb0fe43c9782c5fae1c2c8b81e1a885e071fc80ec353427078f09c9fe4503c58491e3b03494d402c580a27c1173f))
(br 116
(k 6 10 0x1ff938242e6085427a5a7e8761a8ac7c8825a7b087426834171e763e1d40d4b4f32c747605e4c2efb7041ac992d3ffac171acf8a89a7583c44bf58241e2eada178b43e22e4f2705)
(br 126
(k 7 11 0x26b644d4fd2f13f47b8f0b07e64a76ac9ec2506cb9421fd07e672f61645839977b5d830169a4b418430e53fa0d5197278709a1aa1bd84a4b610a7252f094f616a23e1246a4305bd8162d90c16f63a816720761d10ea922483872864e178072f40b085e4fbe05b442da18b616f6125f4f243275d05)
(k 6 9 0x20c4d592f01c2c071f115430f1e136747f20f11a85f0413a1825437509c1c8f53816da17a75028f434d1fc8274304a86ea11e762535071fc9160e4050d9727177f53f)))))
(br 210
(br 82
(br 176
(br 84
(k 6 9 0x1484f7f213cee3b88b080ed7290b9702c0b0d02e3c7f1fd3cd7aa3258a9a942278fe4b21f450543f9cb1ac3cc090b2581)
(k 7 11 0x3f90f034d5a40f8b0349eb21a8a83527e87e43c1f90f2fee0f30d8b07269090352fc1b18f06acb458698e7f0f00b34b2c27663e0d442a869b20d045390958c7a88f83559b5c3c2a02496030d094775f335c3fc3e2c37038250ff7f70242e3f243e8fa4a5e1b8781f5fdcbcb13bc59753c4906892ee2e148343f77099727))
(br 126
(k 7 13 0x392bcbf68ba2ef6c1881952692c02f0544d901139cac8974092825d9638970701c9fdf04bc9457b2c75159030732e0685f1ce080e4e832f0e44e690b518709425b122c069ca581625bb4ea4d2f2500bc1d96387a89021cec9838e4ba5852124d42c398125011f)
(k 7 13 0x4bae818438bac82e4e438ba0792ed6921c071f278b5c1383e3826c89b2c7030170f46e0b661d644e3640c6089f661f270c09a16b2d9139af828b910fd47fb54448c58170fc102f2e912704f2213c39d916270fca1f240722d82a23b1f3f)))
(br 74
(br 176
(k 7 11 0x3a13cbed823ec91431e18e097ec3f447a888f510fd06a312797d8878222a863f45644f27ab04221f32c80e895bcc1d93595d0c2864bc98b01a2fd45c789d4304e890201b3a0935835d1746a2fb0226b1ec131150148e9b8292f0e83ce89e3cf487cc39110e8ae0b8f98443439439727)
(k 7 12 0x3fcec17219387c508ec12c9ab25e259142c05e5c3b0b8fc1519111e7e038250d1a23b3f434d2fd1fed02d82830bf42f18e721cabcb93c380ff4bcbf62c459164a59d1611f4f24db2592b47e4610e91eb21342d422b5e7043f40b164961ac13b0920e3527e89a35d91344d5ffad15910341d0fd0756405c795a4d0d3b1f31))
(br 236
(k 5 8 0x64a7886383a1a269151590740face8384f8b00f45d5c6a8c89381f513b)
(k 7 13 0x794b8362d6592094860f4f099390e761343c8b0d138fc21cd71a430943c9d3c01d3d41e4e273e29fe1641aa24b86a97450e808ec03099381781f244cef01fe0f587a88059c89e8ac89d5127d90264f6609d238613802079381a7b7a97f82f03cdc4c1f324bf627138b13a4e0fa79561ba893e6ca8e4e1837c91303a5))))
(br 218
(br 90
(br 182
(br 116
(k 7 10 0x1247b2e3ff270ebb21ff8d754339e86b0b5e1e03c126e0705d512797730fa9605cd46e1ea10d057bed2b24a32e57834d584259e4560e409c2f207e786bc072b67097b2548a9513ff4a047a572a1e92ca9e1029c24b2050b92dea1ff8f83d39d2e543ffe151751d)
(k 7 12 0x4e81c7cb20fa7dc28ac8a23e2d8075b5d25c9e7dc1e8351a1e219a8a32ed3b225c9c3f561387a170382a78a781d39ec85d970863fad912e0e2752cf5740e87a5eada40e8783b3a558075d39eccba89386a2ece8bb3e0b82b1d9d1a94a1597dcba8e493a070de64fb0709e969f4f74f105c3))
(k 6 11 0xc4b225e482343c0e56d765c9d3c005ed644ea26497ec2580ac89cc644312c84080a7bd8f81627aba4080bd92e4e9e13dd3c4ad77b4a7f0c578e86a1e0e9d61eb20e8af0ddf273105))
(br 86
(k 5 6 0x14fea020f8c20f0513a8603a20861f220527)
(k 7 13 0x1556029d97e1fed4f80fec87861096ea1e0337dec1744039786903ab2707a028ce3927da3563d1f7b09f612b184f40e5ec7eac0e5c053c4b31c775a2741e4e0529e26876741e4fd602cff6b2970892ef26c87e0806440d182017b4f1f01cad1aa1eae75cb7a81ae7b200d287c07a95647b1f00e5e4e9e55b24b2d9c30351)))
(br 176
(k 6 11 0x1a207fb162125010a95ca167e49316012707a3526808a221842166a4a18e1f011161aa2b2960386e07491442c9c7e401d24510b279122c1a010286e072703)
(br 76
(k 7 11 0x2c84b9289a1e4226bd8f87d25cf78f0603c5e6421f65ceaf63e09f1f0c15dee0c4f4e8721e4fdb226383e1fe2b4a4ff600fd78e42b203e3993838fe71c3f90ac1c005dc7372038fe79c4e9fe884e61ebb2b2dfe3ac9c60ec80d2b7359c303)
(k 6 10 0x2bcbca9344bca934aceb163aa742ff928788b2f0dd568b0f032700d3a0692cd412dee5455bd8fc87d3abd8f7072203095ecca8f6ea3e59039701)))))))))
(br 97
(br 76
(br 116
(br 119
(k 6 10 0x6315a1f5069f80f1651944a470fd1940c045abac0c030d634f0490fdb11d84725869f839af00c358e5c3f37c34589d8fa819a5e0806567d63d3)
(k 7 11 0x1c84f199ca5a844b016149ea787c680d79008010d4f0a6eb00868220d1dad508172af942c0bb188f1e5b9ce0bd3ad0d0f250347e09e021fa0724b0d3feb2ace63fb5472987d2709d563b790ec440349d1c0687e9980d8812869740c0bdc8c9e44031ce464f6a00d2c9eaf0724e0e41c4925010d336397))
(br 114
(br 151
(k 6 9 0x3ff19cea0c86a8faa33959282b63ac8ab6ffc91b2fa1a9597d80f5596384bb3820ad6433c909464040c2a84a06af034566ab21284b5e1b47e48f0d35194b)
(br 146
(k 7 12 0x1458258f459d80cbecb818060187883e40c9280df46986a581a22418760f1a7004cec41f4581276032fb2e07567225ac40ffc040c962201d5e387d0fab22ac192cb812b232e8afa6a562b794aaab0060d254f097ca5555e981d25792f)
(br 161
(k 7 10 0x5597e6ec8d930b45e369f4e40f35450fb2e07ff8e2b3f74f8887d972f17f2f56060ac72178192efa0f980b476f5e71ae2b470bc0cfdd640ae5c6a5517c885639cec663ee2c7ac2b11ed1f75d1e0c1fb9d80d395907ded2fd1f56644ab031925)
(k 6 12 0x7fe01eafa15878681f43ec6436341116c5b5f699c8ae2ca592a06fa018443f20187aa54918300c641107a8f92cb9ae499c893396b8c83f2930063f2112b95354f))))
(br 110
(br 151
(k 6 9 0x4beabc05cac44095b578392587206fa019586cb811318fe3f112c1f6faaf213302d6a212bc2fb108fcad810d7c583959c111474f13d6a218f)
(k 7 12 0xd170167a9e056390d17072b212ce4f53df45518c7dc2bac4bc3d31ac4e4cc8e0365c1e2f1a08e1cba85bdb1762272fa2387cae5c15b191c3407d9ca842d3c7d478481a07d8572e0b831725))
(br 98
(k 7 12 0x3925018748043ea7494ac83f23e56038b1390392bca7cb82b02c453cd45f909546563d0f7a4ab1f52ac11c705c294f390b06b9a749d27222ab15bb85f9158447b177e1c27225971a84c0890a0cff6cb531aa4a35172f0f)
(br 104
(k 7 11 0x5f90f8b0f10028f593f0af8f0787891e3b04c0eb2278f9ff58127d75a2fcc5ac83ff8b830f12e0716cf25eb27e418ef2d4c05607032586cb8508b81e9cd30443a0d250966617070f98f0ac179f0f21)
(k 7 12 0x16535ab2c070942e3f90cc1cbc091d210ac3c85c941c47d725ddc1f3d83f903ac87fac1fec940ef22f70f21f3d6a60cfac352f98ff46782025e43e484bcfc3f04e3f472f711c2704a76271923b5ab8f))))))
(br 58
(br 116
(br 115
(br 90
(k 7 11 0x9d66fa25896b2259d80143046021a27d865f60508c06bc0c2b839ba237d270f52bc4e09452c8bec7ca1a29c20fa5896bfa15ebc4aab895f47d1f88e63e6977614a7c4b12887cee101a501a4301c933)
(k 6 10 0xdd92fb03239cc0512ccc098fd6940c08d293808ec270344e016ed9206a389ccc041109c34eec42710c2b0d10c1a3e450e49c8c1180825a1a2ac8860d10d140d4b33473f))
(br 119
(k 7 12 0x1c88faa66450ed2c332384a32878ac405be15059911744a0613dd0ba06a625404cd8c2507f81e5e613b35f70922514a668e5291cbd0fd030108f0099a39f8008f9984ffc10081b1a78fa12466960f18f6f846258ec668e7e1c83903d504d2c5619826334b22beb18134704c86235d588ad7f19267829f6315d3)
(br 167
(k 6 12 0xf35ba041c00a0301333385287c8c3d45733d3af2dcdf333385ea2599e9878df0f5017e7d53e99c08685e61fb7c3403ab2ac3e07df436054216229ce757f30c68ba62b4ec06ce811d)
(k 6 8 0xbe320e74cea3a13c2c14a79e8781abb00a1d630351c9c056fa1a9e15c561ba6070212cf4499ec2877055aedc5da59e9c801650a9aa0f52b1f4561b02a107))))
(br 92
(br 98
(k 4 7 0x7f2128382c4ac5e2872e0f53)
(k 7 12 0x128023a0b0700e5f63b9f9180d4441b2e433f4709406cb9581d0792886e906cb9c83a0ea60b45c4b578242e0e2fc88611738b45c250ee6a960e32258492f10723e2d090e48f43f39d2493f71268c465c2fc9c8060e1268c5f91d068978f391123c0249770e40e12ce158af39038acfe25ea15de8a3978fd35365))
(br 68
(k 7 11 0x12cf62715ca666509433e01c368e04971989d0cfc0b48c8e6980d2133013098347170064b3320d1c0323073511c3c471fc8060f022a4b8220695e22920e3f90550603939620da30973)
(br 84
(br 120
(k 6 10 0x1c25838c83903d999d4c2789e44975082272022974b591383d9aa8461180fd190fa997e89eaca12188e23973f)
(br 114
(br 146
(k 6 8 0x1cccaa2c4256c3eac8ccf63dcfad9881070934b1f0578e066a9e5e8121dbb3d83ffc70367)
(k 7 11 0x2ac244ba4954445c0199838bf2169dc1aa5e7c445c03128ee960e321467e3020b12c5a1e8943ec2b12c08389625872661ea12cce541f45b444b59127cee14f99c8822c9ac80e668e254ac4b0f5f4578e066a12a8c248f57ff760fc6457f6bc2d1e9b43d7d5b2ec2249ada581ea452b974f))
(k 6 8 0x307162121dd8c1c038c84627660960e320489909a8ee0ad98849e0454b0fc7afab607a8b159452b4f9755)))
(k 7 13 0xcec401c840399d8a7b980e7d14d1421be87aaa827e8038d53652fb006555301d3e2eac07aaa855be0a0cc84210abba0541cce7c271608f2131cf80a8f3f330fbf7b7c6302b1600c1ead94bec4f8fc84ab0cb28260fbcf8fd574724278474f0b827bce51a1f43ec119982b11ef97070a85f90f5515e97078f27)))))
(br 82
(br 85
(k 7 13 0x11e4f8a8fe41532bb91e1ab29f8ca1a9ce2d7e00e9eca408a8286503128fc22054fc0f11171fce4e880994efe3c7780e1f2ee0382d8287a32971a9eca024083c9c05c1dcccb028228101bf5d0111d8f03f3507653b)
(br 103
(k 7 11 0x4b318341c25b38fe42e221d805dc0f4782ba21561b1eba77006a59a8084b8f5d11530fe43f90971e1a0e124a617970784a0754d2cd44401771312caa1f138bfa3bad8931e4baa80a79820ab7c5097adf8282a0ae8e489c22815926aba3b3f)
(br 157
(k 6 10 0x3b8aa9e025d14cec3bb993809d3a3802111f2b82e154053df4e40cae8cb173b024554f0125970172dc130983155d0fe127712e569e023b35)
(br 40
(k 7 10 0x11e0153f29df82e8877852f811b28c87c98206a960f1e7e0232e078f533b023a99a8a81c8285cd4e75a19afc2f424d4560c40a98232e04c2e83153501a998ca583c7ae839731540f4b8b88833190641c0aae89848aaee4f27)
(k 6 12 0xf1f9201c5415bf05d11380180f159c8b84b3e9ca98960e6a2a05c1dcd7eba2584b01c65943e4073f2fc078f533b)))))
(br 88
(br 103
(k 7 13 0x3285eaaa13f9c4fa36306246005ec763e31b442a26007e80a7bd8ec7c3123005a215138f5b3008b4f453c7eaa03f4766362630867e21704f3f10b92a2802961505ee0206cb220c40cf63b1387882781a0c0429818f8c4762747)
(br 85
(k 5 8 0x1a60d2041e7a194621a1d2508ee61eb28e6650fb284740c594ac4b020e5f9)
(br 157
(k 6 11 0xc66202422db5b204264b6b95c8f2a409e8ca05fa26be60987d89e97663194c27b2e88ca1f21893dbec25ca89e722993d5c2f472213962628efa0aa9e024880cc4313b2597)
(br 67
(br 184
(k 4 6 0x2a835d23f2429c79d9626327)
(br 220
(k 6 9 0x19f0c594c60c47e54c189191e3e1306246278f84a26df76617b954064f06501031d89cac3f21f93c27317d47)
(k 7 11 0x67c31650c54c271aa7d03316312c3f21d802f63e2991802d10a898312313c7c3193c42a4a26df76600c772e0579727094967d0331630c6c43122d1e76a60ec0e3119005169e23cc4769e218d4c014f1881b2c8862b10758caa09e5f60231650f1)))
(k 3 4 0x618d760c6327)))))
(br 70
(br 103
(k 6 8 0x40df8533b0440eab1e12cfc3fbf0fb242da78fc8d13cd53ccbf202ca2c4ec64889f86aa10131)
(br 85
(k 6 9 0x4e02bf0037e3b06a2f70131535883f909e026a62c6044746a0f550353fd10d4c66201f3c40f41ebc2da79ac980eaf03ebd4f352b0165)
(br 157
(k 6 8 0x6331002a63182602621dc1331391dc6232becfad98653f3182b5291d94053c552d8c13163d335)
(k 7 10 0x6fc7613c04c562052ee236bc74c58c0f077a66aaa0ff4414e08fcc4019ec79055319cc4499aa780b28076c4043ec995eee578eb19889e03c154efc3103e9ae098b184f05bf1f4ffa01df4bcc0707d89e6b2602ca6609d545dbf0ab1e764097e4551d8c63b9f50771fa64f357ff23c17a82976fc8f3ba387))))
(br 85
(br 178
(k 6 10 0x18928bf2189cd621ab28023b5507d50ca6d27d797e414caf4c3100a79ac984f0ff0d4ec531f0d4c4e400a98c49e2797e15530f90c5661f8c74d7e0c49602274f078d)
(k 7 12 0x5f913c626a12c4a0fd23b8c49e2fca7dba51fa721394e2e9f188c69e0eeb5168f538d2c6dc31318773555204018f18a9862188647b1a1d93c020fb40838620bdc053c3bd335659117e008aa9802310641c18831b35f727809ab287c87ecb004541a9884f0773b100462008624a160083ed020e69831b304b050fd4f011d9ab287e4f6333))
(br 103
(br 178
(k 6 10 0x3ea61a9fcda6624f8d06a6200a78312513d509e1fe3b138c46d1f391ae319717e754031d89c621f396715e4a13c62020627abc6a962707)
(k 7 10 0x5889e0991b189e31650c476a60023ea6319544c274f2c4c63d415031151dd3d88628f531923bd30eddcd13f5507c01bb8f2a64f0101e7e013165910d38d1e4e45427828f2623ba044f3507e9f2e02ca02e5f6321a994fc9ec6188624f0c53f4bec4f1884f4b4fdc102a624f05b133))
(br 157
(br 119
(k 6 9 0x4c43b705602311dcb82b0aa3b31d9becb928264f002b618a1cb831432de9c989e815b8152389be81fcf6d1dcb1314b39)
(k 7 12 0x271309c620c44e277febe60987d831574b0c4a6278c5be40c59d5c18abca85e2f47220c43d431956692ccc0987f8ec4e1f98a38ae409aaaedb5b03eda18a5ca9027a13e9c27d3b7c83127b7cd18c70f507ca442313e444b19bf92c4c6df72eb7cd984f572583e4bbf93323be9c82aa7808ecb13125))
(br 67
(br 202
(k 7 11 0x1e4c4540bb7cc47e5ee0053c1e92e3c83e5bc4fc040f91f9d83b281a8a9941c7f2cf0d4c4314fb10d47f21727b185f92b857db0d4974f1f325af078bf25078ffc7e4351947915033d84f1acfda9c95f40053c3fd3354b53)
(br 184
(k 5 8 0x650ed4c3b588c646650960aa72217476a606a9676ca1f213c038aae828a6762747)
(br 211
(k 7 11 0x13c2509e6b2662ca1ec143e004547fa060035aca460ae7a98621883d8fcb285404653b534fb0c4766480476aa278c5942332b18c6054d52c23253da98023b8bdd5431b102e321327b187631536fb04f010c4ed941ec059562008aa987cd9831151d98c150fb24023b550ecee815fa98a61f0069e0212c6403533b0224f35316591)
(k 7 12 0x321333a841aaa802a6632500a6af6270624fd50634f2513cb83129929ec4e720965c05d503e19253d89ce53ec5695c263282cb83105569c8798727d0c49e0b1adf617e15af079635a1d95802b3c5574023b4fb056cd4c7b650f909e0a0aae89c4baa99404533b00a6ab11f8ec65013147))))
(k 5 6 0x2ae829b2d687e0cd954c14ec1dd884f336327))))))))))
(br 103
(br 82
(br 126
(br 98
(br 84
(k 6 10 0x73b872a2a101c1ff0fa9c84b39458f1dc2907987d4a2492503749169dda75612d7c43ea7739459712c4b12d44224a4535)
(k 7 11 0x1a22704a753f10e51a0e69c94a40a4943cbc3e97a5c144f517981e093fb0061eea7d0064a7b8f2845cc780c940943d4d477977ba704a521f8942525e970221f1e8e3ede07c17b7be86807b79f89478222128bc6a973a46a1283cdd21e976f0fe43a794943c6a97c12951))
(br 110
(k 6 11 0x28710216c947c04a2ca6c982a213dc7fbb2c70109bb231a8c3850e0a882056ec43d73a8a7b8a38250e8808f99942305658ea22cc954251a844a1fe83010f85b77806cc51c72747)
(br 120
(k 4 7 0x37205340514190f8b104b4e0411490125)
(k 7 12 0x2495e1e18c9e23f27399bd82f253d902493f703cb7ce4b55e883f233136f45e57af4af3fb179284b1fd094af4bbd0f4bc3c1ca584d335389abfa26de8bdec3917a80f393fb125be24d2f251f6f1b6b9029289a26828d747452049407ad38cc3305229024a3fa7f6094450f135c0ad8080075cb4932e1c9a95e49124d494490f51))))
(br 86
(k 7 14 0x139bd5a1bc9a250d17812b4096f82eba0bb782867921e04c3c8a128a6960ac9350511934e3f90985dbca43782b24543c5b06cb86f150de4a1a6aaa144775a1d8280f051db4df84b0577d7e0a60b4557921a85c0b9287e93cc1712efe412849fb896eb921f6f0bc4d4515a1917255165)
(br 76
(k 7 14 0x135e44b0d0221c844fc4729422e17a847f401a99462f8f820985e2e3f96f290f0071fb87c977d3f103d2e52de1a00e4a6a02aa0bab41487924bd4a7248263caf01e3c06fc0d3941a02138365cb18f7312c8a04936b78784a6872350445e1e1785e179f9d3892350bc3f9c945c3ff2584b35250765)
(br 66
(br 114
(k 6 9 0xf0043740dbc03923780535dc2296992a7114b4242d77173241ffe48e92cc91bd93860f3464b01192507)
(k 7 11 0x60e090ba12648b878de096a6075fd14c2e2583de82f92ba6a689bc019681207118071953cf5d0ba12b705c125b5609a3fa5eab0bef56121292c1cee3c00cb805170f00e765d01c063efc09a124e4780918418feb1c031b42f66c713014773))
(br 176
(k 7 16 0x962a271fc8022a878345d155308f012fd265c258a9a8fe4c902abb4e1cd748f011748f013fda3284b45cd10d5740a9a80a98880f6f5f9cc0d69f240307ae804540107c3a8a432351f99c8be9c94b90de8ea7394504b72071e01a0fb01732a8022f1743c453515193a26f00c7df883200a280206a6120a43d7e7377)
(k 7 14 0x1342f0d2507a72254b1fc8250729c3b23c068ca12d171946503d92673f61d8069c0fb078f8b534242d1384fde35d94aa0b8960f1e0247ae888762a80bb80fbf01e01d625ea1a03949d97407096ac063c0103c073d61a331eba2a00bb8096ac063c0f03c5aba01150934403554d4040f5f832018f5d1153))))))
(br 76
(br 202
(br 114
(k 6 9 0x1e4232e0ae17b11ccb80b845265c956c531882d6d1286a960e3a0345c092693e8c6fb78882e05dbcfcbc790f21fa23f5829ebc13f310f)
(k 7 13 0x27e60b9800989f91e0903405cc0f007b78f84f4507c1df878801bf03d8201313feb01d1380988ecc718b9daa38107d71e01bf0f10037e7ea614206f5809886d01c34094d8f3b23c579f5ed423db061d3c3798e496324f0173b10274e808b6a14f7363))
(br 178
(br 132
(k 7 14 0x82d5d096901e20887a1e9ed20223ffa50f10d536d28da466393dbfc279b6969e5c4d0194aa76d9d690131062d27601a6218b480802da038032e060bc85075b092b6b505ac75b69974f731cc668699a258e88ce8ce1304cea062e675b43914a9c25754f0f55)
(br 92
(k 6 7 0x15641df8c5a43cad5f8a1ad3117a8685f63fd5a863d60b83f5615a4a4662d20bab42ff31b18f)
(br 152
(k 5 9 0xc7c103a6b1fad3b7826d3b78f8970fb780435541f73)
(br 182
(k 7 10 0x1cca707fe3aa1a5075438e020dcb6a10dcb75b50837111ff8ed183ff1d2d010ff142023e872eb5e20783aca03cbfc46aade0e83ccabf01cea7d73c7142328cbca3ff1d01075ccc56447a986d79070ca4f18d38631f2a1b52d9c079894e6a8ffa784f374b751f)
(br 212
(k 7 13 0x955b1a817973904187aa9961c3a9a58abc391d3707539578797eb62a8e9289a5fad90e1e5f954752d4213efce60b9359437ab5be01650740f7e56b9928ad6f8059407bf2b402e6961fa0da1ecd3703d34110ea72af0a75ad61e1bcfcd465fd397e2e0fa5f7f5ab62a95f52ad1d2513407d9735a4ab6328e91e75268d72a1e96a1d1)
(k 5 8 0x9e023e0da3e0283bf03e02e60a1293c9fb7ab4a10131))))))
(br 70
(br 114
(k 6 10 0x390f09e4d1368c3d2c0e8799a6a26c8a289a0c87c945b4b1343e918fb221f2519a1e24c8a5ace897e371a80f4f324a581e03e44bcc924a1fa01119371ff8e83e310f03)
(k 6 9 0x1363cec074ad0f59bf0494d12a621f1e76a603efc192ac34d59d929ee3c8cc63798c0973a4ed26309d06094768fa6d3bdb786f27bb48f6523d9a86f7b1f5c10f55))
(br 190
(br 114
(k 7 10 0x268e8721e078752c2526a2833d389a193f70f04632268fa2863808ca589a7d3349a8a074052d67444ba681fa70c801836487d7ec0d42934fab24a004640da3f23a4901594b0fd16c4b022aaab2aca69c1275495e404a4853565f9750f1b27525a98c46d071d03)
(k 7 11 0x20037e7ea604f4462134f651928b8c4ec0e988098f3b53b13189d272844e9e09e4eeb07d279d6f2f0ecd4491dcb868396f01272ab1f52fc440e818d5033f17520db204f069c56a78bf382061c94c7f212d3bd8ec268953c9ca4193fd819236ce08f63b63cd0f55))
(br 58
(br 226
(k 7 13 0x9a255083f432e681925750323dec3127004315315a1e189349c8ca1630310f03653f718c8f29806ca9218dbc0f0d3503f969750fe73457b8fe874a5540f2d8264aa107e98273328c40c8f7b0c49cfcc0069e1f7a03c6e9e0119555ac010c5943153496f51ae9e3f9298031d89c8cc4fdf9c3ff0c49c08cb8dc9a8a035347a0d5f71daef6a12d)
(br 238
(k 6 9 0xc4740d9475551f70310f03531d59ecd003cd551f700d941f678ca06a75ee03dd59e1ae6812c0dd435cd551f70071d036533c0f1ec04657503538f1)
(k 7 12 0x613f2825cc00764640f13ce40f29596780cba84efa39d3c0683d2c67640c0f1f4347c7dd54034dc72ad1f1ef3c03f6554013103531ec032709cf607819fb87f20189cc79c73189691e0c6b564f63e46005141f43e89ae235965)))
(br 226
(br 34
(k 6 9 0x681b9afca63344ab23c9bc5eab03cc40d941ec4e538251827290f3281f8c7d99ab2f6270d6f55043a7948795ee63dd582e4f03ce6f672a163)
(k 7 12 0x6fc069d84e02625303f40322f9a1fa8a14c743cef863561e06ca1465f711c11427ee5f701006078f8978767b395080797fa940c4fb23d89eaca51681e113f72b4273fb355f67cc089fbba84e7b010ec4e7b3fd0655a3ef8ed2aa27813cb83c0cf756079ec7672a163))
(k 6 11 0xa5545e3918c740f8669c651f9255080643d9aaac60c431c14a96c311d1f76501f7e528bdd94aaa6061d61e668fbaa93810ede4f2910ede1aab4e537b)))))))
(br 88
(br 182
(br 151
(k 6 9 0xa9d8ca1918c7c1902acb93860a98ccbb25f63487c76de3a92d42328e865b529902262a0227879693127)
(br 163
(k 6 13 0xb83b0f0668fba9d5592010f123ceb480d3b02b3a81015305b011901f22471f03c9d3c3692c74760f31)
(br 167
(k 6 13 0x1fc8558cca29c6aa386f4e4b64e18dd55118cceb4823196489812e750232023b5307e414879aa5e4e04f466a97cf9f7522320ebcf224a9d51c7d3c11da807d2a388da40f6531)
(k 7 10 0x7707c4e9e5308ed26218832b60cbd91e553b0c49df45301e13310c72431324623a2a93b7dee8312bea4742a04d54ca00a9a7d827aa94d2c265ff6a096c99d690ed4c0f310f115262134737))))
(br 152
(k 7 10 0x122ae772983bc75c8b8a62455daa0ca5a79c89608e1ed23f17298019104e8c83d4052c7d3e340ab48aa7e172983283025809becd9403e54cedeaa3e9e4a0648c32e489c3294b346f154fb3f31079a156a48c5533594691f8a97f99a9f76a0b6020f650fd3aaa1e209fb4a63f474d)
(br 92
(k 6 9 0x3f2384d45024943123c244798a184a2e8ed22689496a60f89a2987c8e4a18a5c7d88039389a8a42a583e23256955)
(br 102
(k 5 10 0x4a2653b48c653192748e6310a2509424873ad23f2714eaa65c918c28c94973a265301)
(br 132
(k 7 10 0x4d12886dd47690a412ca96a7f1016910b8e0befb45ee1e20ffe954e6d0a4da12d3a184a4287a7b4a39885e094a43c4d1789e1e37d5e748a29c9e8e23250859d27bb51d2da413e4427db8fcc3fb6a1c8947ec290d0f3f55)
(k 6 9 0x114040f1313188a3153053011d09e3e0c918328c8081e123a08c911901648ca3eb64a21c00af881e3ea32ca258aeb612c64e45308c4cdc2304c7c96cc17bb287c8f319145d1))))))
(br 70
(br 98
(k 7 13 0x3494d3a1e08f9d4b0f250863e8a3783a47ade88183482b7d1fa24783e1e079fb7bd84b07024a953ce81e4d0384a3704a8e1e215bcc42ac9ec7edb43b51c0a23533ad23f6f01124a5887473a3fdf271dc1247a981fc87c965e1e1368c0f1e35693b)
(br 104
(k 7 12 0x728a0fd1988a032991e2604c13a32583508086f330cd5a033f75189fce07a879d5250ce148e954b5080081a98d15901b48e8280618d429e3f03c06d2de0113c0f6913d97447c2980305690f0530f698f3b)
(br 92
(k 6 10 0x642f03852af07e989212a61ba8eee1343ec252697a98960ed21bc0a019fb88e96d20111c29ca8fe8279b494e55625ea11da4bd0ce508e96da136548e11da47c474b0f8f31)
(k 7 12 0x5b031b2b1537b0f6122d9f54f4592310da6e3ff5085d06e2216b689f023ffa5472714a9e3b85e65f92799887f6a600e5a775f10c53cda474075b65012846aa38c123e8b48789c4957814a68d52514689a233c10a43f4c40fd17e57f42fca1d342e5ede1e34924029c97981f1a1bc3d35ed94fc3bad9bc1d0163))))
(br 58
(br 188
(k 7 12 0x4ac887ddec4711f44f603696f0de067bef0f6656f6301ca6b443dbcf60cc3cc4fc0c515944fd10745086d69945098f5831450fd5913d1e50bacc4cc5b13d5423d2b24c40c2da794d1e3b839b36cb4832030963322129247dd3ca63f557b010040f5303da43b9c80d4b078f10c4b508685f9c13e834027e018b2095fc6cc8c8f4769313b)
(br 89
(br 102
(k 7 14 0x20406e274a033a03f0135dd550fe4454d134c40180486b6228064509bd07f21ec067465521fc8c40dfe4bec275554a5b03135ec7ec1fc89a6382ad09a63cede6461a801ce80898a159029f8d11344d6f33fb5fd00c1bafe80d2806229ade98a383f81134c40fe6747fa321a9f89a623f606a7ec64700a32409f89a623e223a5b7983f4cc6f09281310165)
(k 6 9 0xa159139ec760ed54cb9a1dd784332a48baf618938edf413c0c7617f51c4b9f91939880e311252c5b451245e6f6ca1ee5c6a655501))
(br 177
(br 202
(k 6 11 0x14202008a98842b690affa9d06989f89d191f93c0d13a2a7e10d241a7663621da9827a7989e9749016506a7e4f63)
(br 178
(k 6 8 0x1f94c3f29868654f01344f6651d87e2a0a27555da4f2704e02509f86a3d358fc2de957f404540f25d1e862717f57a8f0d3b31)
(k 7 14 0x44ee0200a792eb1057bc4f089dc044c3b13a22020062719d900dbc01b7b1d3ec1ee7416cda46f77806029e0010d91d1139f8974e8029e3f5539b18fb832070571aa480a7849010798b28650523c249ab2808c4313b53)))
(br 199
(br 116
(k 7 12 0xcc3c7a11daec4229eef827508682a7a0228564a5509145414c080491432714a2aa1470fb520040a2b6250a3999f81aa32f4fdc508029e65e607a489c0f0d4701a5fd5e8a8044906a39f80526a187f27f10d2f51ead01ebfabdb303c1bba7ee0683cca143a300d4c2c9280d1da445b13b)
(k 6 11 0x76329e876b11ee98fe418c557433c918c0f55a31fc8c65553111bdde09d758c4b8d5545b65014f0a95190c01494d11c5c095253447170f192666a2a77859476489dbd2e35553f))
(br 67
(br 254
(k 7 10 0xee76010053c01003a2271f73f001554f6304e11010982758808027662008fa627b1d9fa38013104901bd80a7b284d591d8310b61fa02e880ac849973b2537d5e7d008184d0bcdf6e40bce5df425095bcc772f3d5397b53)
(br 221
(k 7 13 0xf1e9891ebd1e96c8fbc2188652e5092dd882dda5bd93deaa006e90f1a9cc6f656918ef84edf013ef155d054cadec6138270d4cc8fde2a0352323f7ac454c4fc24854c44d8f3b0ffc27b2d787f39a2bc945b03ad2bf54310e8ce5f0fc22924e2e57c1f608a49289e03032cf9a0ab344d14dc4f1283f9740bd84308cb8953981454d01)
(br 202
(k 6 12 0xec5ce688b7a8f287241fce4d48766303090fc626a01b6262045954c313f0107f24a07a6a188f014f)
(br 114
(k 4 6 0x318310f228a6f7be3d89e4d4501)
(k 7 14 0xec022289c062600c22029e1d80419006d56f63a7d80b66d21bc024a3d4f3444e7e3ee3782769df09e4f5139ec06d2111f80897693bdd004014f04e275141a2aba3d93a2a023bdd19a03e1754d9190053c7eaa33575cc7dd8c1ec0554620963c6276a6138fc28744067b0113c9d54e6009a43d58804c4313f1507b698f0541a43313b47)))))
(br 45
(br 202
(k 5 7 0xe7be16d942a0209a1aa3a4989d8010051cc4a95080a5080a38a9f802cf03c6a7e4f63)
(br 157
(k 5 8 0x2bd0a322a44c06ea57ea9aa7200c26620fe5d5e226e16e1e62114d)
(br 52
(k 5 7 0x40024a8e2a7e0a88f27b98a394cec4f5087e691527d56e5ba4af48f691155)
(br 37
(k 6 9 0x19a3207d924a51d6d064a97f335eda8431378041fa2a93862764a0a9b47f208a6bd8862a8ca03b215447342564955d4071503)
(k 7 13 0x2a1137b18b71100cf69202287a4071887980e7723c2a629276128d3d234dbef82a1f728414808894212404447dd5427bd831dd03650188ec28b672daa16d8832c89e452a26dc928da3f7b0156dafd57812aaacba81a38396d2a76c07098c40c4d7b23af7)))))
(k 6 11 0xc4cc37b27bd5404eea86228e5ef6080b626602ab51c54c4fcc91381e1963c46634e489c3cd6ede0e84ea15b5d6314ce60de062dbdb4b28276931df)))))))
(br 202
(br 90
(k 5 9 0x55922e09c0f153297d8c8172fec08121e0b9a9957e7e00594a1bf4f)
(br 74
(k 5 9 0x5b1bc627e299922769ca63f5d190f33a3550914431aa5988a81f378861505313b)
(k 7 10 0x96f804540a804c4fc270245a1fe16ef8bfa025e9d93fac0083fc259a9524647819887507f08944fd43a58c8351f17382ee70f204b60616c0c2f354b05155306b153102a311908a9a089a82b5ea62da780819053783f360b443f13c87e8786a8a622482a9e604524b65ee25d7f4975b0fd013f65)))
(br 178
(br 116
(k 6 11 0x3f54217b8169fd8ee16bff99e965da49c07b29cf7c7e006348d3f522816f58bdc043fc1a9fd8fe835090269425a181e6a7f6bfa0b8240535bd146122d58c78a8bdeb1f86a07afe8f25ed2b13b)
(k 6 10 0x2841553142e6398a8989a6bad8943f155087f80e3f02a1ea60a81ea61aafcfc3fcec3daa854153b2943bc33f154024d494962aa600e4b7e50943a2aa9e0a1d84c9e4e2985559131f))
(br 190
(k 7 13 0x679d2fb1fae8c89a4525988a862762b4271f9e793a321a97d83226bf236307f7e3b530020600bd812761323c1ea61ec14029e008de017b3240523153f5513c6a21929340289e024ab6379be621e0bfdbe25a94044bb1311565)
(br 214
(k 7 12 0x4f00f691927aa8188a862967b050c47d943d8ed569c2dd1804313b0c5940081e76009fe8c84d54138bef3c9d038c84d8c8c568a87c62569da98313282aa6020433f7079883ea6d276298eec41307dc029e028a8054f29bd8a676aa0530f693b13b1c7a84f5507e847e89bd55ec4e18994a6550634f6263153f3)
(k 5 8 0xcc47e3d89d8caa3ee07bc9188ad89569c3153))))))))))
(br 109
(br 82
(br 76
(br 114
(k 5 9 0x1e4ee492788a250524525e53c84a680499928383ccb928790d0f17)
(br 104
(k 4 7 0x2d8b852b765d682f161e04812cb0f98f)
(br 110
(k 7 12 0x1e9ca07b1c243d0691e276083ec235f6035be59fa13a7b8ff71cad13e0c7f51da427f94347a2b4af7f58fb1549eb2c91fd13c470e8cc1f1e2c07d8fc81e063eee89e4781998af33118fe81e01ee80e4633c7cb)
(br 98
(br 117
(br 60
(k 6 10 0x11c17269fce1c24d1adee48a17e534251704a5f94d6ffe906a3a794d64a52791f30946a87e107d5a214d1e69fe45e911)
(k 7 13 0x22270d45e61909b4ebf98704b2e3545046e7040953422e11f907ff8206006feeb925a7cb1462b04a3dad29cb07af205c3f7ca53160fe795d2a32160ca3018c8d7721e8d5141903f7ca14f482f4e1aa5c7c973f751acbfa8933fb82372b21481ece08fe82ceca0d4c9e1707adf14a985c9fd62693c35178b11a7a5f9cbc7))
(k 6 10 0x129482925970d3c808803d9cb3a42f3ef36f250d0a41ab7438382b253a4a4d470bc8f2720b382e94529974f))
(k 5 8 0x1c170f250e1259703bc81ad31281ccb330441a79470d435c103f7e50debb13b)))))
(br 92
(k 7 12 0x5d940704da7199297ec4071fd8f05c1a8245c25c3838fe63c04b1f078f33cf0fe40e0345d94643e4069243511238b8fe40d48c7ecd60e4783efc228481c0d17656907fe0d4923c247f2438354b6b071e44ff0fd8681c0c86a6f07fa3c7d18b9f8111f88acf21e32c3efc0d2344386f3e989a3fe0452412048e834946b078f53)
(br 132
(k 6 10 0x3c8f51f0e0980d1704cf8f2df0f62d3d1c038491b9807da68070fb130904a810d1715172278294f3d8d022ab87070fb03422090f55)
(br 164
(k 7 11 0x1ac0fb9131ac135bc3e1f745c84a446b0701d726b1765026061f02e2a6501edeaa0987fb581e30dbd9403ed3e39e136f1512e3e1c0665d36e69c04b1e12070bcf8070b87cb99be3b87fdbc054382e0b848fe5be7c23cde933f9e6f91f3e01e3f446454790385c0386c789a37a48d43517153f33)
(br 60
(k 7 10 0x12070a34d09928697245ab25c09424fc3d094353d359435509724a7925c34469e8264a0444cd43d540353d340e4b8345c7d3c80f293c82f7293c87fb583a1a9d4f21f0e3cdcaa8bf2258ee3fa6a56a684a35170aabfa2ab58ab72264f94c4b3f11c170199b599e4b87071505)
(k 7 11 0x1a3f69a13e2dcc1587835557e0f53c3f2685c5f96fa98aafcbf05c6f9aa98a8df15056fd3fee40377c541501a2bbeaa01c56fe1c072a855070b8a95e2f501c2e2b7ed61e70c1f23af7d3c13ccd368c2787dc80ed607df9426b4389e9e23e8f2d6b903554f705))))))
(br 76
(br 98
(br 70
(k 6 12 0x701c3ecf2429343db7a98a6024fe8d3c9ea6803bf3c928e97e469e08f6de130debeedb17350f00e3a038182e078b65)
(br 190
(k 7 10 0x1422701c5b83ce93c44977907d0fb2713a4fd61387d9d116f03ece99d8b0d17e4538d17e5342fc8fd9931e64507bc17fb13fac64441ac3f082e533b0f02e2fca68780e3a0393f7440b878740c170e89a1d458b07fb820960dfec0965c5ca607eb3b65)
(br 178
(br 132
(k 5 6 0x3fe0e221f5bc221f6099342e1e068220fb074f)
(br 188
(k 5 10 0x237f55882601c4d3f55953bfa80fa7ab01a0e035ed371e2c269dc180603a9a1e0d7b6f)
(br 204
(k 6 8 0xea870c0f03d1543da1fc91845c747d8229e2229fec328d51794651d598b1e4250d06a7eee70f3b)
(br 212
(br 60
(k 6 10 0x4d3f9a843405f0fada2134a62c3c0f1e7040f1f307d995bd41d194da870f0561e0e8561e7eba23288ada7d8bed1340e4611a3e6110f7b)
(k 7 10 0x13a1e4f07f246731ac9e0bb2846f35e21c90abe69d5ce38d66508de49e1e48dfd5629fb821e4735f7c17584f694f109a4673c705ca7635a2798f43be504c74790e942a71683bfa81e07f49d6223b3a41d111d8fea7885f90fe4743c1d6503f93cafb8e8ca3b5083afa83f903f680eed4febc78b))
(k 3 3 0x1cebbd8b)))))
(br 226
(k 7 10 0xe86b782364b781ffec87f43f040c3a435bdec4ebc83ffd903ef1f2c0d02475bc9c271971cb72dc34cade27413af11fd0d41fe1aa2b85cede13d597fc580789e5ee220ed7dde7040feaacbfc1fc91811c73fd2f71e57de2c5081a4d1fc9d89cfdc56ac95a3b8313b648313e3d1897792d696fb)
(k 5 9 0x1e0bcc3e2c0fb343c1af603938067b530f66181b78790366938fb9ca66c580c031d65)))))
(br 114
(k 7 12 0x729e4774511603ab34d2ef21e025340e4580e07563a04b2e9a259a6913a934c4a60e864c1530381f2869929fb89a3ea309ab6348fd87e3a69ea1351c128c8b43e1f356122fc9d45f900c964aa6258192b9f65cdf2b8bd6a4953524234f21f2e0d0f24a0707fce4513d4f24b2e7ee2d173b)
(br 74
(k 6 11 0x6bdaac621b6fa4a0324b2e9a268d43c43f9025e5094d332380eaf092f60264459472597530ade50d05de42f5608cc13f6a388989d8095b8691e278256e1a3d3373)
(br 146
(k 7 11 0xbdc1f22d8b6f3d606bd80e8c818c6ac0f92b51c00c6f17ad69e87852b723de4743c408d6facfc04af21e1e203fac23cb3383bf0f25ea759f8af0bf2f1e1f20789ca01a2f7ae54fb23c3c43e7af2c8f27d81e3112eab238f4704a078f0f1693b)
(br 66
(k 7 11 0x15a353b03c095b86b981f7e39492353b0340d4909c25cd7e12e06e6bf3f30d5bef74189d83a4783df878806270f24e6216ddc5b3d0243e60fb5b86b9807a78c587c2789e1f6b65783edc0e87883a22f2b37e0349a0701e4d9706ee97a88c07bf034068b8d4ff436e189c0daded0d44dad23313b47)
(k 7 10 0x791147cf67e304fcc407a9c3c51e478f802ef21f161e3077e0687a921ea7825cc039bfc6205ebfc03edc0b87bcf6ac84f4d038fdf87880e05e5c0ef21f03c8a038fdf8076183fc3f1e76066f21ea10f246c13b313feb))))))
(br 88
(br 85
(k 6 9 0x34cb605c7fc4f5b0d0346931214f6274f299e855088fe413988b868aa31298e929165f8754206152c4ca553b05ea23695889eaa4e0e5f9)
(br 157
(k 7 11 0xd506411d3db05c6d6d84ad8127a1c91eae2b83b090ca7c8ff83b04a38cadb915b194f5341db282e13b30c43b6513d564431477d134de2708c92620b8915757ba69d928263107c6207824aa769a1d8110331251d)
(br 121
(k 7 10 0x3484ad8127a13885550abe96c0c81827cf570d2121539ad8e80eaa868aa1e7b1a162b62709cc453151f5d20a87d84e22aa1a048d253030d21e0d0aaa8e929164581854055a51d6204a859f11552707)
(br 193
(k 7 13 0xf0d317652a8314d0c45c94342589e34537b0c44e14cec62279347194aab12c5bec1db2956bdc1f1de8c88f6271eecc7d1541e3a9369c4d1f25911ec4e3d89e4d1c2432138090645d94a6761f32e0a89cffc4d05ecc0c64534264a09c1f24a3e862530992d9cb81e273ff4ff)
(k 6 9 0x4b9da386f7b01ced94279a49d54018f80655c9142d201b2954ec5527afb01d8f3b13d8804ecdbd543b65298761547d92de8309eaa4f5f609e4f4e53b14ff)))))
(br 70
(br 92
(k 6 9 0x31228078f03d72453100e2f58f0d61e4331476916ecb8332c14450d6d21e433106b0f2503c7a985b1e48e53871e5ac1c04b950cc6c403ba609530f55)
(k 7 13 0x14c9e7a3ca8c3c87dc9ad3dc28cf43cc59207b279829e822a68fb7b25941bfac60b4e89e989f80300f8b47d16911ca6007b69980c754dbc5b87e882df8d90306b166521834ac9ec3c17446502e8e754586af6030f003530d2d34d128e8266a1e26b28fb7887920483ec12844743490b16b711079d2755))
(br 178
(k 7 14 0xfbf0076fc30135203b7a98a89e2fc81e158702e3f93f0554c9f4614c55adbc9eeaa0a0d426aa2a87b092ab79f8f80fd3f3100eca0d41fe1ac383b480569079974d34e19f81ea6078444b8d5a47e4600f5e79330d68c356b05313b)
(br 202
(k 7 11 0x1e0b4171ab78096fcb05150cb091508f32f7150fb79f82a760f5cc091a84b351e4122cf5b7a98050933cd4645453027c1113c989dd888b050f43e0b93c3ede313f0f61e9e43c07299bc54177c170960a32127041f6f1cb5e2fc8a9e4154c0fc4fdc3ebfa6086f4f560a6a490c2e7e1eb0c1701b78435fd728967e27905313b65)
(br 190
(k 6 11 0x2a3b16276a61e43c8adf0a80b87cac83cb7e187c04d79e4154c4500c7959c314eb2de05310c9db2807856e50e218fe88790f0a8130f328fb7827920ac1e79533b55)
(br 214
(k 6 10 0x64765f84e051508662764601ed2153b5301c8721f2465695a3259872b4323ea602989db28468781ede3e03d642a7b0522cf604e9c57243ca98a610d240fb78f5693b55)
(k 7 10 0xc8a815c903c7dd5400c3d7e678a86a3ede31530d61f6f18b282a0a9d812c6414191f669db2807989d89acf0ec645433c35d10515044f2153b53064f615096ad190f80e46cd3b652ff0f9)))))))))
(br 115
(br 82
(br 98
(br 117
(k 7 12 0x11ab65f917e53fe1c4f0a47ea7f6a04c5b4d1f4504a5f9293941af2a23947cbf23c80bab73461dced9232fbc8b65f4a888a1fda813cede55c3de27a917a545bc0f9bae68cac3ca8b2495114dcff31fe0fc5d4531929ea7e561f945e4e4f413c5aa781b78f87f923bab)
(k 7 11 0x10790107fd18395a80dc8e1384e5e452a2073720218272f229517b052a2099dc56a31e47913b11deac05153c2f10484d39649f9565a1e51fe5614d581f52507498f002b78ec7d2487ad184f07d4fc79536f870176f3f27dc814b7807a476a2f607d8936a1bca65e2d30fade7f461a2b1390fb51250d))
(br 104
(k 7 11 0x2980f5128c4a0a1d8561151144943b45eb1707ad1050451153038d20aba2987e9fe2b54c7e1fa5d195e8f453b01a2e069dc088bb2d680d0f90881e3d45245100d4908a89287651579b6398f450911429130243a455101)
(br 110
(br 101
(k 5 7 0x2bbb6c82f16c901afa03524ad443d868391e4fd4a2bb114501)
(k 7 11 0x485db515eba3d80d188e05e3d21e03ccc8e2272a21f444c9145a43c241c938924a0e7a16d747b2c514042528da41c1c914ba1c93deb2444c909c2e88bffc383e8a12f203ecc9e9176c912ed4eba325115d07b3339088720e022681c03b9c942327191340e008bc6839177b510d))
(br 101
(k 6 12 0x4d49049c71e6f45f95f1d503fc96f1d892a30e1e0093451beec8fa335c82488daa8d7c7546bda86b46ae13c4f0564b787e770ef6125aece071d02e760885776021b9341117514565)
(br 107
(k 5 8 0x36d6a450902b56f4811390953039d83d390a202090765)
(k 7 12 0x5a9283cb919e496a4ede3db244eba0380e3fd330722e07459bfa544017485a23561c8574916a68a3390d47d12cff8329f247b91705c960d444f24925073b8f07d0533b781f3386495441f8fb729fe092fa5b6a0f2d40ce8857623f308e56d5e751251705c4909078393f4b01f6722b03ec7a28a4dc92a686a2b8a25679250765))))))
(br 88
(br 92
(br 98
(k 5 9 0x770b563a6069341e6071dc47d229af80e4ad201a1287c1b483b8b6d434170f8b51)
(k 7 11 0x1a4e62219f91c4312afc01dae5a98b53116e8f16a064e6286066d57e120f864064fb11e12a1a2d982517e8c806636aa62fc5c7706afc24831187e532f55f8c50d1da404868530913ccfc912398a1d8843ed83e720709534240fb78d3077e1e47ee2d728b9621f16848682d088fc5c3e8fa39e11909a4f3451f534365))
(br 152
(k 7 13 0x232532cd9201430096f1f64868c9008481e9df75458c8ee610d4c7e14e1f50f95510ff240781bd2a30607ba45b0693d128fe543c4d7486807ad9a794d947c3fc96f14416e44641cd98b61f3911f4f0155)
(br 132
(k 7 14 0x93e7433f09a86d2463a42d6ea18031691bbb4a3812c324fbb5031c20601e48e6444ea34a36fb07746c7c93e694336a0601834ee5d87cd2a119d07ac8eeb1803770a43412573ce2d433f05a8b54ede202ee1341f25fe51eeacd0da45197cd3a7721a7a8a58c8cbb005dc1a0f5dc254a946220e94b1e5fde943690251f313b4b2a860db14731)
(br 182
(k 7 11 0x2a9a51d6a1d51c7c653c80680aa87d8c855074ee486510cbfed4314706462fa0c8ac624a03d552ba98fc583e488cada28695517da3cba154ee2a84675447c09328a2ab921e4e9a4a21300e3e232886aaa623d573c7c09aae4800a1a3d54ca32348012b6347822918e44ad26343311d)
(k 7 11 0x4a4e865515d878d27300855d52d94e3aa24b060986687aaa8e4858c88cb6a862181a08a192ad81f1922fb25f66f118792229da9ccb30c6d5a429d991f23623a04a0fdd632987e9924e83c2325dd1cc2365b501f8fb250c511d65918b2fd)))))
(br 76
(br 98
(br 92
(k 5 6 0x7904a2e1e3b81a574612838471ffbc84aad0db1)
(br 152
(k 6 11 0x7a0d51285afb2ae17991a33a5c29234a8c1bedfbcb7e92b03ea9a253a4e14d0ad4ce4f43c2b1e87d1cd1ac40f3de90d)
(br 107
(k 5 10 0x1c390f1ff803a204afdd2a3158f42b03b28ffe2c2b038792b03f6a67a1e3ff03)
(br 117
(k 7 12 0x2dc171a67e63e248d384813a2024a44f57783edc2f3160d34e75b7254d212949d4242379030be25c589fe230379a32dd920686e0d631c316f231c48f7b85d2df16d1b7590dc1a16abf74b7cadb86f9579032b2941197fda83917ff28730e8e21de64434b76d523a213c1253398b1bd1a391a57c46f468a673ca87033d)
(k 4 5 0x5ab256490ac6f8b65)))))
(br 104
(br 114
(k 6 9 0x12a30245b1703f1c20e454ee445ae0e8389a07ecec0f5b1705a1d88a985b111749022b61ae76228a2d80e223a129ea56817d1d96b83c26848e812493b0f3)
(k 7 12 0x3c22c5807ad97f407b759eb3f0ad0f93b05c0e759d9fa980781ac80f068187c81e56807748c0f93c62c0715a09114a8e8021fa03e540f0fb03db623d6b2011490f590047c0c0f43faa6074903c5c0d093b4769))
(br 110
(br 99
(k 6 10 0x70fa66320bc68465781f62bf4bebff80ba3be811079ac51c0634b1cd270ac568addcf43ce90724d0e45ec4cc17477b)
(k 7 11 0x691101d941e0562200d7988226507630234395b1856011f519a12d1da4044963110920311002228aca158243ddc3b808b10160801a3a588a4822120cdc2c61136866124c40f521cb680ab6bc3bf2822774908ed2121e056be2e543ee90eb1330698b0f21c396927474f3d))
(br 101
(k 7 12 0x624a381747d76911c7b533f074276900d23b504e4606a3b49d8291f4492b1f76c131e8253d45206098b82339098c93b19885606e0656c60ac229218c02722b8b450ac2d670380701dbd40c2b8b631d03c2495b5d14194b3b65)
(br 107
(k 7 11 0x8ed2f21e41d945687212a60a422ca09070d40488ba6c409cb313b00c04f9c0c44034901979010baf21208cbe52200c7df85d23c99a4938098c9b49c0ca58f27539331dd7801a4811b500e44e54c79076563)
(k 7 12 0x470228e33b12c44d14c9a720733162f7d202eb2f7ae24ac4c43ca8c493c9587b29f85f9910965e234d5e8c4b490f4ff4cc49e903d958ca300f00eb2835d470f96907925238b8492553b10159fb8b8722b4d1e41c941a83a5b28f22483f6a798f0cb2b113c92447b9375221eb5a23847498f11eb52c2d45e292c6b127313b))))))
(br 64
(br 104
(k 6 9 0x57d18c62a8b6224a97e68ce5ae14d54f43c19c5b442a87e78550f131f11c63cf0ca920956806519162d5ab205533b)
(br 98
(k 7 11 0x1bda26480ac94f1324026f598b3244ec88070500daec9bc0c688f83f04cae8c7a028a6496fa22440d9204d64063ede1f96fa217d4c0c3fc92b069056f14c5391d1026de0564c5834958154c0cf43c3f01e723d1240f3d14ea67e3ec96f14c9e00a1ea64f91d128c7a02f6038560903b490e2ddaa447fe0f89423ac87c1f4f52b0f533b)
(br 110
(k 5 8 0x3499404008ac9d8c18a284547693281893d8e589f3363790242499e584727013d)
(k 7 11 0x1a4ca09ec4589398994fcc6044fdc3f24a68b5096cc8ed202d8989d8f6c913994691a42491ed4b523925a49cc404466d4088ca2d1594040f63114960394cd71901f232fe25ea05cfc49530a4220119bd1643e02e18ad3f24a99ae6bc7b8be4d787038cdd843bb313b77))))
(br 91
(br 89
(k 5 8 0x776f10e80994e65500e03ebdd81b7a126ed6262553b)
(br 78
(k 5 10 0x1d00a6f631248c3a7727313988a3fb05e2477612812b4d3cd6e6686778f3b)
(k 7 11 0x6218808b67e551d36218b3c4044900a2d8c3ff07bb81123ec4ec5b88ac4050c0f358aa8623f0f6dec9553f31a43101062023f4311602ee559f1f10f6de8b1f869018690f588f5edbc1eac74429228f6fadf16aa0c474045f1fac45311038c408955a41f84a9a72036c4c40f1f1fe1e81c43316f53b1f)))
(br 79
(k 7 13 0x9dbc13ae9bc34627e032f6270d074c40fbbb2808064f938345d8182687e80c6b1f286004454633271d005948b7363057198228b5e620ad4c491249cc434518c856a63f65bb9d821a9815931613c7e560368cf4040ee5746b1533b55)
(br 67
(br 98
(k 7 11 0x393256c5b17a203cfc1d64f584502a993e2dbc691f82d68a78fd143a0205b17a209e7a598fb49927ede0f5240d02b2526a78fbce8727e02f60b44f630fa3ed2de4e87d7b4f01030921283b48498f095f400d0d3d4037b2b533b)
(br 92
(k 7 13 0x1142b25430341c06ad222497d124a656ee0e4d127bba5624aa61d14c0e2f51c5c343f6589eee90fcff43ea484fca5ea22ef1e114043e888149a01a98013fd01a384501919d267960492f500ddc7cb189b62861ab5e21925f6ec1124c78ae4e1351c66961a6582f5cb7d7731)
(k 6 10 0x11ab868f4ca0207e83c5d0e41fa4f3017b138c413b7bb9f80dc043fb7d8f943046ce0a4cd5c01002fb1f2867727025a92bd78434508666ae023a3780594578467c0193c58e90d5d7363)))
(br 202
(k 5 8 0xee31011f8014f3988662c65e8ee325314ccb778f0875e3a84b0dafbb006f44b8f313b)
(br 187
(k 7 10 0x1632a3d55398c4551ec4ec62acf8623e13e58e613dec7627afaaa89eca961ea09ef6aa5d4787706ac47aa6770e0635e3ee0ed554c0770e1eee119950c310c48cca1a0780c2b06406230d7b552ff0fc7b5514c0d313b47b9)
(k 7 14 0x1550cac612cc432a5bb90cec011daadc83b8960ed2248b54cee1c06b19cc030047af6aa0fc0d1f87c03cb3b3991896016501a3b310b69e53650c5cd8c8b0695b6f00818696f7b01c9676aa1ea379740714d6c69bd12e3c07553b878f10f453438628607e869d801251d802008e8ec0c5b14c72de29d884f8b3d7b55d1))))))))))
(br 119
(br 102
(br 64
(k 7 10 0x2503e72a066e06eb606250b6c63d345bd2e345b1a68616c04de8e4c24c4c634b3729006fa250acfa7b12ea8a45b0bb52d3430acde53263fe2ba355e7f2b40600afe6b726257d12626253709)
(k 7 11 0x4b56b24230b51e0d744700d3f3936d182c6474b31063a39346accad258236321df8d48461189b792625126265a11e0c3f24e6d1832474b370119a6618a39ae373d81f68b31c9abd68c8d24db4fe04e4c4a24d18de7e66e3e21bc0fb0fad18686e7b112d09004015519811014757a831c995811317d2d1ff))
(k 6 11 0x18d6e31c9a182d0f1048348635c34867580a0cf07ac0c1fa2e926052bc7ca187881aa2c63a3d9bc1e60ac6f0711513241d010040c0887a0ac98b0f10b76e2282b257ba3ef4355))
(br 151
(br 107
(br 98
(k 7 10 0x3727010ae9a3a9b8fe58c4b07fc03562a7e207987fc08e7c9c1ff008ad589f6593878ad8512707f29a26d7c8ff8ea09925bcc5612eac54dc32dd45608eae9c9c5593c7855b444488886d018f86bdb31a5da89111510d)
(k 7 12 0x149b49d8c3f114a3c2d3587fc4b6484ec96d03fec65319ab15490d66d0186895270ffb181fee58b48c8e188daa9130264632d6658ff8a801f484434488cb23b5312702647b504d8ca62b560913f719b193a3c3c418ca49c7499afc34778f5101))
(k 7 10 0x12556c62ad8edc288bc58c02b18b84719da80869382bcf4f24ae6b601853492a8aa3fe0ac7393a31fe35acf40940403810d03526550c524f4008689255009eb59962d1ffb5005020080103815bab15))
(br 159
(br 107
(br 76
(k 7 9 0x4a335545525272a4194b6683e8e06035a4af73096220f3343554f4af036fc336144401e68781f63340c4435571c49aa83cc36d4b1a072a0188f5309808220d55a92b0464e23c1e2d206730228e23046bc1a5df963c1a0208c9c0ef52564e0d036331)
(br 70
(k 6 12 0x69298ac2715eeb0307c061fa14a560615256063ee4ec602bdb3f8140ebc5d27a806fe861b4128e01b193809880f6929aad8e0f804aefc8f192871605687a20604f1ca92b2755)
(br 88
(br 81
(k 5 8 0x5fb496a0c694b6d28e0aa9815819cc2b6a04c56cd8c1cc040ccd19b0a25692755)
(k 7 11 0x12801094fc59ac647030bf455271540c23c0d4c730b68f0369230020616da49d55bf42ac2b7ff481a41fdb03550d0291fb4932554b52a94c04543ecc90466247848967504a7d549cc91141366dfd8490c2a98c4ca6022a3546414ad2aa4e1f334676cb53387f38d2345353265601fa86d263310395))
(k 7 11 0x46a4248603198120d0f88035f12d231507fc41806624185b4a268e54a8c2f897ba7c0fb4284c7c72c35af896918a80800d285752620224e1ff0a80b58114a9893ea315096304e020080cf409808a913270195869a32582f7019f1555))))
(br 99
(k 6 8 0x4701310be86b62a8782d230251c2f849543d022a0c602625b18c3e61e0083ec222b56044243f708ba404b62f8abd2330f51)
(br 91
(br 102
(k 7 13 0x228a0292d9805530f919e0947c4658ca66645ac433ef0032a03c3cc7ea95f11c94330cdde7ee7c0c9987a021991ec4429e952bf3f62ad7ad1825db63acc01e68320159898f889a250079a3e2b133cb04c9a08a39ccb6d43240ddc5a05a476b7f617a7e24a2d11ab)
(k 6 9 0x408bf39e38c409e571d3442e3e6a28435b250f45f432e4031e8c6548d3c806ef78f785770f))
(k 7 12 0xbf094552e85f12fd180c5a189a12b9ad8633127003145cd54872a2ac283199b980f153bf8fd1cc29878df97eabd22147cc11d654ed2cdd14d00c0a93368e634dfcaa16343c550bb4686098a433930cd347fc2a83e4663fd4d185501bf9de35ac51a182f14357ab2c5a3fe154022ab4a3f64c7f8d6bb515))))
(br 163
(br 95
(k 7 11 0x11732d836b181151551d27037b4878944daaa0a3d29e1d57cda3f6e61483eab0be5629514f50a3160281b4df8795a012accd638ad4554005a5563b7e1a24954cb168480d7f6b15b66088a6a57e3f805b30f0903cee7f6bef15)
(k 7 13 0x4087d630784a2a6211c1e62bf511f40abe832964a5bab0bcc631563c632705301ab156d1442baad5868d6ab1ccab15c76b8179e9818653e45569acc5502a536dd359b481a07896dd8ae6b03c6acbcf6d6c15aa89a5e62d056062388f561747c556062a2ad962d69888ab155b2705b1f15d8fdafc3db654af12cbb190d251d))
(br 167
(br 107
(br 88
(k 6 11 0x274191e83c3188a2aa53007dd48aaa8c8088aaa9ca1ed792a5e6864789c4b6b8a8c819db53b244aafc3c865e6069ea239cc74b25bc0223b481aa253002ce32aaf609ace320385)
(k 7 13 0x4b1988c546b1e82409a381f6462a025794abbdb0053d40385049ac09358a83fee6c60687fc06b7804f40068c3e3fe56aa13974120fd81e3fe1923f63203af630bb435483ccf6fc0f16c13a7f8ff95aa87881ea92bdccafbf2fc0d552b06b0d012bcd2c662d751))
(k 7 14 0x4e861eaa8cbd105c3cc4b0f1518c2b024fc3d4205d5eb4619e592c54c45388c061ea5f8c68c07afe8f7467e20acfa0ac051e7ddf90f517e02bfb6e28d5462bfe92fc3ec15648c433ae0a8c4b74311ab03d42bf51))
(br 191
(k 6 9 0x2b520fa19429f0faa82a0112d543cc2ae3849b67b08e624e1687ecb6168d34e3fe2b564789c0f0901ff112707aaa882755875336331085db11bd81f2b5936c9d5433bf0f1)
(k 7 11 0x56131880d4873c7191525613e3aa8bf10ef752ae54c2ed809aa8571c066ac5456a14f91fcafb6b62a4261f156171c3980a1928aad482ba9c903ee2319e3c2bfe8550f84f1c552b4f9067a985db3d)))))))))))))

set_option maxHeartbeats 0 in
theorem closed3 : ClosedState (140 - 5) 279 (0x10040004102000000000000000000000000000000, 0x413002490010000000000000000000000000000) :=
  (br 100
(br 90
(br 162
(br 182
(br 70
(k 5 8 0x4c82ad9024e3fa4c849bf265e45e68707d92643e27ab)
(br 58
(k 7 12 0x1600a7e60e7fd300a0f2e094c59e5905695b4039ff4cce5e612fb2158d01605c3255f19efea0164c1adc90d24c41fab05f93052ca9454dc5b5594bb25104a9fdecd29644c2280a6eb2625fe0dc371f3c3097955decd28313759dd)
(k 6 9 0x18ac80b5b2f50451d24ecae862778a828b21d4995d570fa11072d01c2f642f500f86ba622c8076f102d6cbd43f80e925bd95d3f3dd)))
(br 175
(br 184
(k 4 7 0x230703f29311839fc4c0785)
(k 7 12 0x71f31756a1609b725ea03ae84f4abf50f10b65ea0de0d747e40b0f98073fc986d1f32842d2aaf0620d5c03c19b8fc85e601138278c7c8177a3f7074bba1bf60c1bc1ae92bda02ee40f19502cfa0fcca964044e21c1d2d981e204fda2642acd98b2833323023b3312873c4a03a9807b507888c831fd9c1f32f91bfe9403be95c8c15038fe6547fb9b31305))
(br 189
(br 180
(k 6 10 0xdfa4323424c76fcdbf486378c4bf6d403e0e52dfa8997e8075befcdbf48652dfae78788ea1be799843570946e528fee5fa7d071319e1fa87c4be25ed9f31b3)
(k 7 12 0x5886f66bfda57683f21b80695641f30fc8bf403d78aca515dd054a50b00e165fa1ba1d9c180cf3e6f1389f6966cc4d2b999180e09c98418397c4c2e1c086220b2fdb52640b430f1095310df3d5ca14d331f))
(k 7 12 0xbeae0fd6c926e0dc6c01c4f3c1b23b5057994b9788b6cd545c8130915374683f205655274a12cdc163e03c44c13938710eb34b2ce1414059347d0e2ce1415ff41682a5226216cc14be41c01eb2a6e025743cbe92ad537292f9137f35))))
(br 102
(br 194
(br 68
(k 6 10 0x4d2c89357128bb574ded24d2a590cb7a85ffed0d70dbc088a13f72901cbe62babc7ecfed41f9986a1fb91eb37a813039a86682df060387fa6f9176be7f1f30305)
(br 64
(k 5 7 0x522d34c5b3e0beccc05b7bda86a14216121e6d33f33f)
(br 60
(k 5 7 0x24d240074c92825e21f8588d01e7260e6a0fbba3393412d)
(br 58
(k 7 14 0x72900e537ad30d4b449168982949018522d191fd092190d40cb40529311ca9216f4c1d492f1083020065f6f7010fa86a1d1fb286152450eb89c6a1acffe9862248e8d6f4a44901f4c248e8d5bcc1ae98fd8491d1a9496cf85a1a9481a2d34c2c35291fd34c57068d4a4352d2fb2fec509482dbdc296f9013f)
(k 7 10 0xb63ea3334f14068c43ba60ea480e4681c0c0701cfc494141f5598be662487714dcbc4a3146491d28cd5bcca317df4c7ecb4a10827ff813fd1ca5e250bff96fac1d03b520228c74b46abee508355fd409fe943d60047436355f79106a4e05075ffc355b3f329)))))
(br 146
(k 5 8 0xdc3707c1d2ecc07c1d2c29008bb825297d80f32fb609a73e5d3fd03c5)
(br 226
(br 182
(k 6 11 0x3f81c64bec094253f537199f06e3e611310b417220dea3faef07e8ff4640fd3104a333e5fe0383f43fa69924c3bfd3657dc491fd130dc5a16eccf82901cb4becc49f33a507fac1d927c0731c35d)
(k 7 11 0x4a7efa167090a9b262e8932ecfc1825835ff06b521727d84aadcfc18a112c18ea4f895f53f57ffb55c48ab90b9e2f906598593cd15c264cc353f5715f3d1417fb4cc9fcf9387334c101722cf6f0af22bb9e61228a255704a3f383371db23273e20dbc6d245067f6bb2fd2d49f83a50105faa50b1144a6e768050627931913))
(br 86
(k 5 9 0x51725a044a11574297f3515ca1291b1140292afa842c093f80abedb064fe5fb937)
(k 7 10 0x1240a018141aa4c9ae89a35290d4b40f8e8411fa106d7f3c588d817023501a94cf9fe84ab50de7fb47f053f319095a61b64d9a3a0b8684a46894343a0a6c80d263f97c3f8ba7882ae8030d70dbdc032fb0d45f62fe1806c34f1930ba9e25f052905c0ea08d47ec356f300c9f4f1292d31)))))
(br 132
(br 194
(k 7 10 0x1265c00cc826563a20665145a9aea215cf8208cebc094bf81f89bc0af825af0946e2d2b882254f9001577d096be7fe5c492b8040af1f2dfb2a112b0330a0cc8be84f948b5241901751d07)
(br 202
(k 4 4 0xb17e647f1f57ee45fd7)
(br 226
(k 7 9 0x5f094455708b0a17f3d5e1c5f03074af7d0b41d0b010168af218604371d29139906f9e0d4beaf224995e1c2fab8b46e0656095b44137895e25a3851e55c571f89408ab82d95371040157368589cb8a95700e144a0dca45a52ca802220055c7d6d0b131d07)
(k 6 8 0x260e3a05a185f2d10a25072f8585f2d17c2c0c6b8fdfc255f1e4252ee7fe5c7d1d07051f7))))
(br 182
(br 97
(k 7 12 0xc582d90c43a2329177ba5333ccc4f299fa8077d124032e1d5100f860a4def2e7928ec892d33385eadee7ea620bea6523eae0349e0e33800cacb83cc968461e4c5fcbe3c89727af9bbed4ef910705)
(br 107
(k 7 12 0x17e70ae95c3e9d7845d1f50bd90faba620a47ec03560b4678d16d7a014dd415733ed9b98825bd2d904678d09e200d5d19bcc85a8d1478601372baf027b22b04d5e0d315582b37b95f640abafe1f7640b70cac0515b05f44f078948168fef67744603321b03f4931bca922b5050d07)
(k 6 11 0x1687c65c6b5e0701d320debc56074c97d88699c106266158de54161b80e165f60d5a636d4e186ad35700f6e1637c12641b0705255b)))
(br 62
(k 7 11 0x508c8251f8fafd8580be1c88c3912cae832173ee0c6459a9e20865d570580e264a0940e439145531c2fe0709157ed0da199913450640b648fc8e157032b617224a488120113a1026fe0721c99914506d2f105c89292342bf604d141b8e958c5677404f935d7f1d05c3705a44c2be4a0ae0b43d7188379f18a443f328a134299f71fa133)
(br 202
(br 42
(k 6 11 0x1286c94a08164a33d044f115709502c22eadd6d1461b912c2eaf9287d992e8825a8a627095c0dae96ea32d85928b69a0082ce11b41a1)
(k 7 10 0xdaae3709fae1075caebafe2baac6e13d5d846b80ac2bafe96065742e3711a491fae82c1b615f2535c20969884f0829ea02162b819afd4129082bac20a4756e6514e124d5c1b0042c945b4d0e1291b41a1))
(k 6 10 0xbfd9a4897d4c1d00694a10b04fd92870e44a51f66c987f1d09483420a3ee082812fcca28320cd78415b30af9289a41a123)))))))
(br 98
(br 182
(br 88
(k 5 7 0x3eb6a9eff609d3cbd49f7782d23cfbfd80b4fc897a849074c8740b43b501)
(br 228
(k 7 12 0xb701f50b4f01214732502df44474c21ddd216b603fb1b731f42c943d09c115b2b371ec13c7d6a596dfd1244f74607d596dfdb05adccaf8851d09c45992f34386e4d8f25e39c38bcc088e9bc7abfe8c217a93bb8162f503782e605264bcc7dc1c2f8f4649324cdcf6052f103543272d80a03c9b097a83eda8d8025b99737f)
(k 7 13 0x26070a207a52ff9fe49c4f3f8911b0705002b63546c3a444b636562f16d1e271cb86367a03c4bd45e2d12d45191065ee8ccb5b995f1cc6e1b16cd4065ee8c57612dccbf81e2528eb1f53f55103c4153c4c5488075b05ea1f9f2dcc87889e530147f2cc106d267b27517f51fd)))
(br 162
(br 178
(k 6 11 0xb6deb25ea02d6506b3b5043b51fab2ac029283ef0b873e42aac4f5429857c00a08be401775583898759d4567d6f06dd382223ba5de44f01510ae8a1fd16d1edeab3f)
(br 70
(k 6 11 0xc32ca0c03aa332de298367f1e2fe08f81830a5fcf4fb306ce7c7e0a0f6a3662891c382142e3c42b798d838932f17f13)
(k 7 12 0x994c043dc3a894a37f68f70e0044c16c47b2dc0500e0b1f209d39b468b6ace7a8285d4153cef516f12f1cb182a20293dd1e01b16fb0029f60049f65ff062f81f3c0b3f81ecc0bd46fbc24cbe5b236430120c011f71063ee5f25fe307bc03a784c06cc1452808171e0053d46c863b4fe25f25fe3e1bd565f20067c0151b323b5)))
(br 152
(br 76
(k 6 10 0x79087596490e1d6fd9f50223a50a4a7a8db78914fa9229ea48e487ca1191b09177d1afbb24dfe2690466640411019111b5f264111d7f27)
(k 7 12 0x860a2714f6258f783f29132c8c7f63ca11676a9199011bef250ad8de22128b71b08afa7a91e03c47d5bf325e61325eabe864388c9111bf836d923cdfdabfba5388dd658b644e118297a8b6a10743c420afaa9ec63c02cca84912648eff45f4a933d20d888f808ccf94c4305ea561596a5eafea11b3f))
(br 132
(br 153
(k 4 7 0x28e550cb63557026572f2f1)
(br 149
(k 5 9 0x42346862da8c113715c5b0f4b2258d096dc14bc46c0227fa1e20880898fc11510b)
(k 7 12 0x844252f14301f7118c84c943d85023a6ae161e4bc1ac28d8221b1e4225e044bcbd55c570222608f2c1f55b04656230a0895c55ad8232b11852f11d371682355b6801770b64788b6b79898361106c116f3bd06cb682ae479f4b36e8965ff09967bb2209a38a246021b850b07)))
(k 7 11 0xfe02ce6b66a8e7ca615f251cc65a7c99968f0da59fc7479178ac0e8ef5b0b078f218191ce140b131d1be16b7328a1be3ee474f02cfc1116a8d0865c2a79fc1f5bcc6c478fbb09fd2c1b4440647d5bcd6c2ce63982cc2be4a158227f16c6e0e2b8f2180b2d9844e65141f0289e323fa1d1)))))
(br 74
(br 162
(br 119
(k 6 10 0x1f6787d0c64d144c3c87885d8980d9841a151c551449a545f625a5479bb291302c953d46d14abc0586abc0411c7cdc54bcc1c256ccb3025055cd50543d40e809e47a15a537137f)
(br 175
(k 7 13 0x229fda0c6e01d850a3e65280d571ccfcc7e42f3a7950541427fa039f6a169f63b6fd4010d90d3ec2f5378a17f9015fae787892a3f9214dc952d095ed41d394a02176604b067e0e86e362041c7cd2a08645837f91b68b4a1626314707f24a935c87f72abb00ed989bf9798aefa3fa18290a0593e4a7931387)
(br 189
(br 105
(k 4 7 0x4ba49b8ba0b1322a0a058f92af81d377f)
(br 183
(k 6 8 0x610e82f99cf88f4e2a2141c4e1e83a7ee2a0e85b2f5e9211c59b31329808998117801af1d0f1)
(br 157
(k 6 10 0x1105838b20202e64253ec0b1b9343c44a8f987e61c408f99421623d6654be418c6151c03c42c854b02ce68e0e4d01c3a99074120115371f)
(k 7 9 0x418020a478f84a4d2bc150e661291e9202c6e26036611f9e3e8706e051d23c2c4c3c4578e87e0f3479e42c1fb5a80e8e02d981fb1f1340a66b3cf29809324c97879490b15e8f110162653011d0f12f3))))
(k 7 13 0x1348a1f4458312a9ea7d3fb14cdd5c374d3303699570dd343c45d24d2a8a4a8beed7db32843c44c07889c385dd9ae4bb52bf88177abe6da2818acd7c4df51c126ba4a4a9baf8ae008e914377f01ba5d5ccc1e23e870c5662b475fa743))))
(br 146
(br 151
(k 6 9 0xf4e508d78296d088010fd0d0d8e984768f82497df6899061f02e781383c521c011f12d994a368460c068f986f2a0685844bcc02a941783937d4715)
(k 7 10 0x2b0115c0b357d03ae51f91765ada822e83a110b250564a491264124c951c545c330663a020a8287a490c41f92b1d13cc0e8247c3f40a2bca29d2444dc23868dc0dae82cb31307a5e20284574168e01596bac24a25f6cda11455f))
(br 178
(br 176
(br 102
(k 7 14 0x269c08d38b29fa04aead5bdc30dc93415dba4a133858460fac1f8587f4e1ff5b780893d3e88112759b0c2f7484493d7839f0da9e210db587064a8096d08a28952d935f50da7d2fac18feb440487eb469c93478bea4f1839f07d06034a03eab31e3ad65bc1fd02c23d706ba20e7c830173)
(k 7 11 0x369c3f2117b70dbc0203b4f1e0581145290447ec1d8f0102685c78398457a651474058bcdd687ac1d0fd5911445072f893af17a845072f94ab8811f31b4440795370f2af350020e5e62fbe81197452d27))
(br 116
(k 7 11 0x5107542ba50998a159d1124091d08acd1d3307744790fd6f04a0fd2f897d9fc4bfa0ba16f40385f11f9f68d284f3595d8f0179d38f9267eac3ed186b2bade038fc49120813762e076bd2c352f81c1fb61930515)
(br 216
(k 7 12 0x25415572345f250380f7ea2e0949d5e6a0b8099f0123f5913c79485ea13cf86a9705a8bc8998509c24441d048f2af351f8aa280a83ab80b078503af60e9387882aaf351844e1a8fc545cbcc17a90b3e4a10a15c98b928debc0ae4d2a4a375f43)
(k 6 10 0x830f2921e527ac1fade068da222292a6e0896ac8112d8327344f624b78da0ddbcc52285bcc52ba21852be2612fb831b5bc0705153f))))
(br 210
(br 152
(k 7 12 0x4b09497222fe683e0231e3e1e291cf06dd591327341270dbc6d8f0d52c4a99a47341e8e83692599fa8b34107a825f620f5c78ff681f25c8e7a890e059247c1f6192a1fed3302c3c40fabc964b227e12a6e3683c46d0b254b0431f8f0591f010b23f1e6610c04128fc7878a682a2fa83c425b30117c4a2f8347e9f23d8f6483e27874119)
(br 132
(k 7 11 0x6b8cf687e0dfb464cc2d1325ada1b88878895ed34d2e79c50789266707e8111b0eb7983e67d49a54bc4dc17c6bda0743c6941ae2abca87fed03afe1e23bf6c1d7f06e2c9948089bd797c933e94a01950883c41cb44c078898be5a33cff46d2fd5787)
(br 102
(br 187
(k 7 13 0x311fd0e04f467c4ff41a86cfe26269fc7fb4d70661c26f68645f52988f99813290323e43b0c3385b453f1e83135f121c0a5ca162d0dd06c3092fb130fdc50925200d6d268592812f298cc93249008388300839aaf8804858be526213495ae320080e522d024096f778042c4c3f435610338601668ce4d831b91)
(br 159
(k 6 8 0x19a0eabc3f571f0fe4ac7b81a3e766c51307e5f1f0ffda0243f4d18f41e289a298a3f0c80b8f71325)
(k 7 13 0x717c132f2550879990ea287ee0da6835130f83a841222648f687dfcd43a9945290c2d93106c6a7e366458a2604f65070eba2842f074b0224d1d452d07f1a0ba1c6d2c8987c320e0bcc79190707c6d135f2515e1fa2649e6520987ef2817c883a68451411a10b)))
(br 62
(k 6 9 0x26b94be1616d7816865b8046bc9bf8520100664010d070940b13af1d0743686abf65eaae06a64b584411695c0d0ba1)
(k 7 11 0x1f50b0701e32637af2180b49a13081e22bc942c3f8fe5f23fc8898964c09024021e2c5371d0161f31114fe3a611344d41a13323d8a01c4c32250440d89b7826021e2c51d0290f101610fe3aa11841315227da5d0fe265dbf71d0f104f51350c7e2ac806b78f81745cd284fc64c78c92fd011933d1)))))
(br 242
(k 7 10 0x8202ab9053f096910c3262505153121c159312e18b8734987ef613afe6836c57b4fc0d434222a6322143da7e1b55f0e1e544b0176daf24cdabf9a66c38bb410b8823705e4cbcc374305cf)
(br 18
(br 196
(k 6 11 0x24af8fc6c15eca117d450afdc82bea3ef71e5083647b7ea34a12fd0fca16fd468365fa163086d1abb26129b81454266bc5c1b5f1b85f58f30f7b48f3877b27)
(br 116
(k 5 9 0x4ae6b3c8f37e48a16d1f03a2a0a0564d42520048fd9e7ad3e2a0aba3ca3c6f9150b)
(k 7 11 0x6a92ae286ec140255c561c0aafe6f680a3ee21e482fd1f1db27860506e870dc157c9c2e8e8a11b3ca4b78155289af63f1f9e3d8364e2e89c3da4b7b7c8370d1bc15377f0a4120d054d4fdd2f3e0df0c029be78921bedbf8976d1b7b42e6682a0b9f5ea1eb3f)))
(br 34
(br 132
(k 6 7 0x1673dec36d787a49869b57fb4cf33cff4197b870af1a678fc5c0fcd45caefe3a8bbed0fb8c88237cf5f05)
(br 102
(k 7 13 0x1359a0b734c4350371f19064fd5069a0cbfa7c4ff44cb0d14250d269d412a4b348d87678d61f348b34c445509fab8831911e7e2fe68fe3e1285e7b21fcc18cb7e8177f8d0922d0d4a67e464c3f87c4fd9a1937ed30d060487cbedcc3706a2efe164eabe4a2f81b177f9305)
(k 6 8 0x646c8645053321b1fb836841ef588786748ff4ba62097b4ba26bd8c8d1091486c1ade334c47f19cb1d)))
(br 258
(br 116
(k 5 7 0x15e3aa16f1f11e8b9a142af3e10abfe8b9a3986a7e21f31f15)
(k 7 11 0xf14795e5f270374bb680a82ea36942160fedca85e15170cd2fb03692decb7b1385f66f907d0e7fa1b43e879f7fb15ed3f015ed05566443a9382850affb7f4499befb67c561f0c270143e021bb68d4a126b940dc9d7c346a3343415af174f504ebe8620b34271f945340124d0e4e00a88ff94371145cf))
(k 6 11 0x26c78f91e872fd07f64a1053ac02371428d010519092df86028a1011ee3d0e5090a4e0a50a1ca10517dfb84a27036f6feaf8d192fb2bcc2a11384a00a6b6586f67e05b2ca16f31)))))))))
(br 162
(br 58
(br 182
(br 102
(k 5 10 0x2ebf97c11988462629583b20124c144a96697773cdc095597443a31ae98cf1f67)
(br 70
(k 5 8 0x6e36435b1322f3d304377b937045d31bcaaef7764124dc3e8627ab)
(br 78
(k 7 13 0x1e85db7bec8154c254fec5e7b2274a17c0729051727e21f33759176a6039473c5d94972a651c312429130496f7d902e789204938371b01ca4170c3e461ecd5802218294a5786e121ba1e7ec9fe902430bc452923fa314fb05f0eecd294aae0072795a537dd)
(k 6 9 0xbb028953fb0384c254fee5c36bfb2144bb72b200f2617e965407bbd910567742c82fd28bd65d44ba1f2ab47))))
(br 188
(br 189
(k 6 9 0x27574a5fa0ac74868fcf3b46a0abb4f69a52914310fc4550dfc405d58ab5f30f12fd4fb2bc0a9b9f55c961f5d47d952526999da07c7b60cb203d294a8a4347)
(k 7 14 0x14a52fd17c5f3fa96ac5f3fdca84cc1b86f1f23abf500e3a5e6434717c5e2269482c14a482c65a4cb8050714a0e7f6371d4f50288fe8eb782d3fc9fda0c4f70767c04a1285354765565fa038bc45a4794556a51fe85979956869f69e038543f88165fa26918cc8effa01ca45a5f27e0f135))
(br 180
(k 7 11 0x4c8aaf9fc4c8b67abe12838009eaf81e5ca12ec1c29cb10a0e0214ade6dee0dc7c80effaba3a434f0743d01004543fb0fe4cc254a44c6367963fa841799295d1cfc1283a845d8d9e878a08b71d01c52838e8084f009fd886ea0093c66fb96508c262295fc51cfc508fa27074c8e90c3c4432e9be409498fe7c3f01156d)
(br 194
(k 6 10 0x124dd5c106baaebe4a3f81c572f935013baa14fab28333054478984c8e86d45643c6cd042e564153fa94e0ccc00e138f0f1ed0435308f7d1d510f159b36d)
(br 178
(k 7 11 0xed0261e2056557601c3c49c03cae1f6d2986a50940722894bf2a850b0bf2a06b86bb0a6e1fbdac85c8d482164a00e9f260d53c2e142edd615641587c55c05eaa4c97b40de052e431f31b444353540793410554a676d0b1383)
(k 7 11 0xdd3ec5ca7d9a86e2fd0dc5fa9f60d656ccbe41fd9aa5e7ba02ee52b66822cd7d40b2cc056405d993b692a935c8deab008521fdcb004553ec5c858be45caeaac19d7cee43c53ecbf4352540f983c9a0807af1584f8d2808ab6ee80b4102ada0b6fd00e1e25fa254dd0ece0c0aae86d49c1ab85097a9753ed677206a9f72659a5cf))))))
(br 42
(br 70
(br 178
(br 60
(k 6 8 0x174ed1f9da594189b68a22ca0c4d0410a7a5e1d2900e3e8297474570bccfa0a1e97a97ad84f70297474072f114f)
(k 7 10 0xb2510a15f5a5131645907e9f8b224d148706261ecfc59511020ea2c183ab2263fa768144f1f710daa8701e184989a2c18be4ac687566fed3c42ea48bb6e0747f4ba223f0afda3f75100ebea21c19644c0fd1f9744521bff85d45e9c30f9))
(br 202
(k 6 9 0x2852ca10db9f32ae50a68831fd30c509f8087c89a59418d482de460bf3ccf372f9fd420a17d3d7e2f9792b32a187)
(br 238
(br 60
(k 6 9 0xa12b9fe9cbf01d773c3f8265facf05fb5f073ea41a7a8291e99014853f97ea78f81d850991f1d6d1a80b13a787)
(br 32
(k 7 10 0x7831428207cf0fec27b7e90e0c038997e83a8f31e422414f521e7828054f10c1d3fab6e783a492852c16a681764a2479421e649ec8997e8f8a24989c385a3d0a27a2d2715e7a92145e407375b03)
(k 6 11 0x8549ae423c4cf6179f6d397227ba7944bf47c038bf4fec145124c4c4989d3c3851bf01de428dc9b81826590147dc508f91e262182e790e055d0f9)))
(br 274
(k 7 11 0x23ed09e7a5d13efc140284f3c17eb04fdfd67dccf30cc304c1d4f1a5af702607460a07d4de22fdb685fb6d132fd00f3cfea3e3fa0287c1f3fe97e8b91798f8f70f4fb20fea0a1fcf0bf65fa35209183f1f177b22713a76f)
(k 7 11 0x2fc9f6a942fca84b06094be9e3e0a0b90b6d8321586418982a1c7524c4c3aa789e5f3b207403c3ae5253dbc7cbf44997989c9315c18270e17e8fd391e61b780f90123dbc7c0e898823609a1c183f1f761829194a04e5a493f75129c070480f274a264c899077909995a52664c27b937c303)))))
(br 178
(k 6 12 0x2fe544f13785906ba0167c5927ae83f4c30280b132ba060c370dc4cf6b37f60156c07491fd0be07615091e921f20350401e5c0b2f5b01c972d80e520a929ede16c1ade8f313f)
(br 202
(k 7 12 0x508597816a18705e65b87ca7805cc3b4e6ae4d4f1ee1c3aa853c142847d3ca60f67a3faa2fea09e527a284a4f76e124f60153ca4f47f4055d0f90863e2850414c72c2f228dc17ab88d0e0bd3c316d055f0571b750c655fc25a13f)
(k 7 13 0x124b60ae82262ea983e9e27e08868701943df2a01d24a153c380c7cc01e18879e0a00b9e9e4900e92f202ad8fe85dc330c4c3e125e414c72c4900e526101d24497fd3505d1f7054f0b201730bb4a529644c092498e581849af098225793edd7400a529e4905292f201c5e292023fa5096ec2048e929011d3fd0d1076bd270443055dcb4fb0f9))))
(br 34
(br 70
(br 26
(k 7 11 0x6c373788247e2d2715e4f0fc5b406525d32ccb6fb704827b78beca4b47428414cc993dc78a113094b213050149ecc0e9386e7b2fb0bc141310c16cc051fdcb02f134381764bd44c9487b5e0965adc095d0a42b17dab3fe3db70a4f7965e07d44071304d3daa090b6f5b)
(br 202
(k 6 8 0xf62ed2b67da7684ef70e096848f7b1f20c0bd65075ede8f231fc14d79e87a4e3f87d1b3d4cad87925a105)
(br 218
(k 6 8 0x2160cb211ea366464790c6a3e0869229ada080e6a0a00ac1490167f0c9fcf06d1e275103)
(k 7 12 0xb54201d324fb713e9e5a1b2ad0cab5f9772c742f024142ed7e58b704e58d90c070589a5a2df0575e52460a99bc4490ecf8f61fa2846c538d3fae85e06e357c5f7f8f300a9e5913dcbecaf532f308e1fed10fb2ba2300e26872e91e4605b30bd65f4a11e9744616978de1fd2e85a286e2f435b))))
(br 86
(k 6 9 0x5f9f09c079f350546a2ff4f94e3fd87dd0545f431a9569e3fd1247dd1c0a8f8a844787eb7c82a870c492688c1d1ed151fa70867f3755a867c05248f542ab4f33)
(br 78
(br 126
(k 6 10 0x16615cc418fe1f3a706e3e79e9f64a92a6f66261cc4aec964bff740c3fd608e72a132a1571bf68a15f355b9998f83d272844280cbfc1d241fe93dcbb6617925dea1335b05)
(br 182
(k 6 11 0xfb8273704c15640fcec85ea5d0fbe189c5dc10544e228487fc343951649749138f98791b9b524c37f264c3155f054fb30c1be1ac83e61f901eec1595d907e4a22f527dd)
(k 7 11 0x294c31090556e6b248a612824301457b7896e5e2923d9cc24b72dd24832be1c150509bf3014665f98bb821f302862178e7999a48579a22b7e6dfa2ea284b687f05062937e6869f62b87cc45951982618b04311f319b6a491a255bc5ec3d07e8ff4a41d37b862deba12156b7532fb43a7)))
(k 6 11 0xf2920e94f1d290b779495dc11ca4f559756cbd42f500c0592a1c50998ff688e5eaa2598de8e035d0b65f62f5730fd29c260333c7c9f8315))))
(br 26
(br 70
(br 60
(k 7 12 0x7a99042adcc8f4bc14d090a03c7ad8587da7026b65d474383f92bad87a2d15ca4bd760a3a9e2049c2bcb4a4af04adf2c07011d08b32428381dbb1290a4529e585a299e8799781295e7fd0a5e16b68201c12b2c1e60e42cc8259ff0b6142cbd6c1e978227f4cc09383da388fba2161c8f1ab2236be0c8d3e89d32af051d6d15e025b35)
(br 214
(k 7 12 0x5b856785b25ed0bc4c1404edca412bdbb2831321425ed21564260ab65f608b7b82d1f501329b71681e61283adbfd82dd7c153ca21b86d1d5b838997d938431de5e25d07b0a529e0a038dc4f2c2ca880b0783118074f889a3883cf00e5283130501)
(br 46
(k 6 12 0x3a7b110ed33012520e888fb8282d118f2dc9dfec168fe3c9edee168612909cda4f111850edcbd40281d29070064e056f13d0ba0b6e09cb142960d9f8371b08a6e4f13f2d6e2d1d0701)
(br 228
(k 7 10 0x2f932f3a72e73c578d41c03c9bfc186a3f985429e3e5da0c7b33126274e16813a7214cc2d3c7b2842650a68798fc246b0e2859650a79983a17e9fda1d3ec143abf80fa6132ef2ab93703)
(k 7 13 0x2d805293ddb84e05d114e2ca0f744c1f7014cd3cbec1fb7b857c18831f70a5deaf0f3055b05a3f5f579387f1e5f62846e7b6f10756f2ca107dca1dd3f2843cc04350831343ee8cf0533270f45a3a0584acf4387c0a9e1edfc8a0767a81e60723d303a9507375b7f51fd)))))
(br 86
(k 7 12 0x6e4b024ef432799f5e7f572686aef09cdfa205482356f6f9050a0aca0dbc048c2d0582a12358702ea08da5dd4a1055be4a101cf05054a109218028a9a90c6f17a9fab7c86e0fb9a85fb152843ee135b4a1415fb2328414cc20e9504836ddd010f91420202d6dbc433147)
(br 78
(k 7 11 0x5b84605015b4a44c079f783f404e9d7dbc24ef430b7ef2df04153c5d3bc1a06028be05034304f4a2843fb4fb051f710a42acbb41b948982d9a7843055994c615197a9d204c774c1d5081edc1bc08826d1d3d290376e5e2021f2148a682015bf36fd22b6a7d89a87a70056dcf298086286308fe4c11bd6d423e0284dd973874f33)
(k 6 9 0x2380801e7c74043e4b323a840fa383883475d00eaf01730fd024220487e812d31fe8c5fd2905b46509486a0d0d41f4f445f137cb05bc4183a9f1b3130fd0115))))
(k 7 12 0x54381fb491486eaf0dc1eff40d74411b85ebe0f83801dd20c0287b3198a87e815c26e4dc2196cdc491b5f08d0e046523ada02a785b9304b276f5e02a3c3ca496f0402360e1e21743f412f726e00ab69b8fab8254f3682af999f837037054f09efda87a75f33cb1726e0d8164a06ee4b66ebe23c8ca51061f7423b3070f19f7)))))
(br 146
(br 151
(br 102
(k 7 12 0xb85a25ef9a85d8f5031d25e169a86c25978d5e9518a5141b1bab85ed8f25d2b8326e250566a255bd042f261595c5d37bbc8ae6e061a3a43f4523d05c34748a4b41a5e118066e549763e7266a0a5242308cb40475b4259d6066d4907fb7abb011101e67d5bf40c3e8197f87c82ec7a8ff40f147d4705)
(br 182
(k 6 9 0x368442bcb96a169e0bd3c0dae81fa164ab62882ff010fd007142b9b8521f39607eb1429014072c340f100a521487ce58d8e82bbbca41fa9e017ac1e2b5cb61)
(k 7 11 0x3c84414978164ab6168a58415888a51e1b1d0f10969e1bcbc0b255b17584fc129186e258021a0a9f796008449e8f05d1e4f07e450b255b0521e23f0172d8405011b694878c786c743f6297ee882daf0b28e9e15f955e05eb28e9e13c1a164ab60355d26c209692254f12625e90d1d0fd)))
(br 149
(k 7 12 0x9e6e0dead0e5f6c2b8ae626e00e9c1bdf0572e0172c6cbc43d034c43115a182236ba0143c47e164ab625c15f2cae340c0d0282bcb5d25611b4220681436814a4120d371f42336c6d8f71f887ccdd64a51f8d030561a11c0a626f2606824368dc0a1a5e21e80a360b8243574048883493050b2515)
(br 159
(k 7 11 0x7ecb0c43d7b490ac0a110c4ae8a0165c2b93255b0a422cb19cf4036281103cb3107a3e0a493cb62b0c8f94cb1f903c59622563a1ea4c933395c7457091bcc0e8c47ef940e9bc4932d492fb05024cb1d1115)
(k 6 9 0x188b6152b15c2582a265a0b357d062ae058c4563a369aa084f0881593355d0fcead50a82bb6164a2dc56ab25248050592ad802be88f266a24d1c4705251517))))
(br 178
(br 42
(br 102
(br 176
(k 6 10 0x20cc1ed09e306038954261c9f6837f6e193e6f83233f00e7ee254b4160f3284a434220fa0c8c041aa9e387da09a9f65f5a727e84d93c35906aa11d27e20d931f31147e1611835d)
(br 86
(k 6 9 0x3704bab4a12a848c129b84a467b1f05cbe07050bb1e0fa975bc379d781c14c41592a870c028481267af10684352b0ae823507ed)
(k 7 11 0x6a093947ee92115d06c6a1a83886bfa16978cf7bbe2491a6f10d4b403bc94ef84d6f32f4bfa6f2904ade6298302aecf817d8bc52453862c8467f92cb78493548d3c4661180dfe45f03ace180e0aba044dea21afe82d2f322a8c3f6b602d15437b8605df31)))
(br 86
(k 6 9 0x5790c2c31038167e28ab616b082e5f30817db4506e84cc2b0164a49453091e478956c2d610700e260592d0ac972a17b)
(br 94
(k 7 11 0x1393c13a8e18970e939644c07f415be9e2c804ed0fd130bf4a1328b4a7ea0981e0c11e184d640eafc1fab209c1d43db7f6a29e2148041e4a4864e284a4869fbe0e8f2117b07d4b43d50a5c3d0fc65474a5443e40507ab672a48235b0f18f31)
(br 70
(br 116
(k 6 9 0x865d2bd42096bd64140508830fb40a6622acadccb78b223132b609539fb89ee232ef28a1334d8f)
(br 176
(k 5 7 0x44be1f46c111d072700f4a061597c36c983a6ea50759)
(br 76
(k 6 9 0x30c9fb40fd830be9ec35920c9e13e185d08f0d653c47f408f6a3d4bf3f705ea37be1f20ea3d4044dff6e7fa248743f56c2d96924fdc233d879cf703a56072ded5f76f)
(k 7 10 0xf2088fe836435d06c87be036beb211542660e8928ab21b9bfda4e1f20bf4a03c180a3ee4e02932a1ed3306f5e028385b09cb41c5c491263dd5ebeb29e2768a1ed2e8a11d05330f449451750a3ab2024a42f11276f4f))))
(k 6 9 0x7c9bc1116e3a1f20d84a3ade50942de66035d6f8665fca8a55fda7888d5b14b785816f0c1d65742fdf0fd)))))
(br 102
(br 86
(k 7 10 0x6bf69986e4f517990d64128b8055c8ac957c14a285c26a29a8c13f349075ff00e7b6f10d41a5e200717051f55d06d421a8394b7c852c16186a250ce4d43061b97c0e3e0dabc0e0b3e0459a5fb2308cf6b20948c07118f815bfc231301)
(k 6 11 0xbfe03ab00a922908ae81cc94bec044073f56f723010444abb0601c0397df684a219197fe0eac055dc39f053860480529014fdcb422ba62009835d9f0189337f8fa0c9f230113))
(br 182
(k 5 11 0x2e8221e2039878a1144a8eaf99cc13c507590f87c83f5631)
(br 152
(k 4 6 0x3f01d510f11fee87a99c3)
(br 132
(k 7 11 0xd7df21af85a35cb6ac023e84b56010b02d6e0106e1f714a7a9f77c6c8315fb4d7a5008e838248daf85ba7a9f46c851f75c741c1b888369ec316e36076182cf817aa7a80efa3616d4a9f508838ea88111b0b4235e0d8741c4c3c40741d3c03878852b30113c5)
(k 7 14 0x18b0db40f11fe098631284fdbc7d2840b451f728414053981d053997ca354ab2529425e63e9e6ba940a009bd563e769f91e6200f1850ba580a4b666feb83a5f70743c5bc62478029fa26608c4a16f3f59d108aa101afb9e65fb8302c8a4fd284af4fd332fb16c1fc1a1906662d90d67040993c7fa3e2789e83a5b30169e5ff0f9980eb359010fd))))))
(br 102
(br 86
(br 202
(k 5 7 0x933720cea4a4680a6f5e15ca46e4506e4dfc4da1)
(br 190
(k 5 8 0xbe7d0c8d83692038527d01c646c04861341c2b9480729457f35)
(br 226
(br 196
(k 3 4 0x357f126262507)
(br 84
(k 6 10 0x1f4826d37082fb526719c073f5a5099422d01adf25e2149bc5f620b7c8411b6f70b83284f62559)
(k 7 11 0x1f4a46efe073d8db5f03928a9578581c1041ca4124d35451b66e0700e520b016debf68a253d825c3104415719c8353075f602d04862b9344107353f56f91046d379906a4cec30291fba93381ea7d27eb34266f7fa06d7c0f063f81c2b6d9b84d35450d64c5d25ed9f)))
(k 4 6 0x8a7d0082549008c84a861269a0e7f35))))
(br 116
(k 5 7 0x1dffc7e25f102c7d46b0140c3d49218e613962f8de30948fdcb40fabfb145a92115d)
(br 56
(k 7 11 0x2d23c930263fb40d4fdcb42204c7c18157466818940312dfebb43e12887db868300e3a4f56069465e228434a4190197f03f4a04a474051fc6a03bff8fe61937fb1fc3a356f705249bfd89adee361b9a978a489e6492f880f02352d01)
(k 7 12 0x709361449250a5bdc455e8be25a05a4bd80749308074969af8d5afb80ea4d587349cb1fd2add60303e02bee2cf2dcc4c083022f1bd0a4f42f88e9680c4c1102a3c1fc7f50f2c291e882068f4bc450c094de8616f72d01193fd15706053a41f52d0225a208823e05295f70100d8a01d5822849484407015fd25770c04e52bee0203130f9))))
(br 110
(k 4 6 0x15e5118998c3af03cb)
(br 94
(k 6 10 0x52620dc74645094ac806988e819ec0b3da863c3d84ecc04128440f66d717d801b31335cfc1fd6f8fc0097883a2b8741c1d2b29130f927)
(br 78
(br 152
(k 5 8 0x359fe8c8010d3f00559e7a080c996b8c8d95e6b9483e4195103c4923fa0141201193fd1d)
(k 7 11 0x3a4c83bca03a493813010c40c3b80886b66e5ea0c744a1eb097dd41270183a6f87e0249273709c3103052f11328a26d086ba1a2a85640355e623a062f80409aac5fd70901d246415aff80e27bb7aac044b8bf1e7aeab19264cc2f8c84ecd043f8ac0e1f2ab032729))
(br 86
(k 6 9 0x50942de01c954206e84cfac06dbd6c0121a2a874428436042086abe5c1f015ba82191b7b0ac15928566ebe7f0576d15df4052ff0d403232e15d2437351b0727)
(k 7 11 0x1564f8a1192fb5b035515b16b781242d1fd6f5123cc4cfac192280cad8d81c31af250333e313308a5f64798ace880fe97d8158402064f81fe8c832a2023a0b31928808ed78a21f0b63fab3198f7b))))))))))))
(br 94
(br 178
(br 188
(br 149
(k 6 11 0x65103f0415234f44f54cc8261a1a42b06a65565c234f43efc752f518b14c9eebf188281e8a933021a53ce5cbc497291fdc6da70b01)
(br 151
(k 6 10 0x26514011b57e0399068e854008073214868e80a3509e965e65901aae93036100569004bccc456341a87e84605590a87f607220191e8a22f44078c5a893c1a3a053ca8235152f)
(k 7 11 0xa71282a16ce05894a7db63ba82607544150e808798035704dfe4251a0940d9c150023a1e60ac683a15670fb37008ab8499cdc1a82c4d044a00286154d0fb08b13a92449fa0fd19891135901d8b5303510f2a6048b21e6911301006158f122167301319945)))
(br 180
(br 177
(k 6 10 0x7f61512e4a3a866622099c160d2f0ac68ce6f5e1883a3e2bf2149ea756ac684e159109c790ea7a84e15692f07)
(br 89
(k 6 9 0x29b44172441c375f31150dc0829ea3e266bb5f0f02abaf60792f0776c593c46ac7ac1e20b8f20fbe5d3127)
(br 221
(br 56
(k 5 9 0x43b11fb2ec7debc793303a5e25d150cc46988dcc319ae8ac981d27b82aba01af7b)
(k 7 11 0xa5c163d89d9c67370d45ebc133be4a2a2d831333f0f1a49e0b824c49d7c2dc6a44852f10b324a2d83a1f2912443cc2d8ba14be4c1c264f6b646932520ce344aea1e058a4317d06332ea4e01ef2c6ef988aaf9324cc984efa02ace4abe371dd7e5d054c636bc3b8b60b1497938319315073f3))
(k 5 7 0x5e2e07250be4a661b8bb2f117178bd312e94a6f262a0557c2f27b82aba01af7b))))
(br 116
(br 132
(k 7 11 0x54fdc72bbd3867371b42d0270d9e34770974b330d17af01aba259489a1d3b968c36d006b2c74b0030bac8a96cb6340ae1a5e623350450f30b6d007876b2259893591fe8bccbfc171b55fb41f11691978386737128da3b8785e54859fb8f88522519c126f4e048dc178d2d5f)
(br 102
(k 7 10 0xd6f7b40d6f4b67c8d2fe86b7bbe2496dbe025351a52468692d53a6deaee19829f0fd409d160d8c78ce1487e88debdf08d59ed5dad27c25948a12933a514eb23fd87fae84d5fb4f92ed4a51e8bc44b29eb01)
(br 182
(k 6 8 0xaf0104b0d035bd406d405b681aa2c103a521421a7ee46a58580f58220681a0e17a2ad85f420cf4f324a868e8378f0f69)
(k 7 12 0x35523daadc11225fe0d34e9ee12c2cfd694e602236b4ba25a9c8dadc115e960217b04039781f1a098fd108dad510a12f690788509197a8c791a2f0752f1f12570fb704149fb92c07ad64399da5e5f213d6be34a52943c4052b60d2f92f0fe6951a822284c78125a84b0b284a7ae944b8d0133))))
(br 132
(br 176
(br 89
(k 4 6 0x1d00f625f160e85eaa0ed8a882ab15d)
(br 210
(k 6 12 0xbc5d0f303681cbe16a3ae15eb2a85233aed881ae395562eb510ff404151ae5fa533d8aec7f8b17682fb13fd8b122670f32c4245ea25d3f3)
(k 7 11 0x3b8dc1e17948ff6eb5102f73d0a81c2c159b88c1d3fd2901035ab97883cb1298b0bc6b80f222fb3f585a880bdcf42a162f94d28be0717882252460216ed562ba0745f160247fa5fe2f98a436bc9af69d646a25d3f31f1)))
(br 126
(k 6 10 0x57971d4563a158bc3f715c4b4f328a00a342b85a465c07cae8043ea2d8b67eea725c68ea07cc980b2f357911d10a5215545be3fd2ff0ea9336abf6978386e12a34bc25435f)
(br 76
(br 236
(k 7 12 0x1570e2c796d2643c128783ec2b868ae220e5f0132a3cea837c38b0b71a356d17c1783c995c67370d0bf661e7e74e078921e8682e9e609970ea4a2907978099705cbe5ebf61d54a03c899c2cee0385cbc7c4fdc5f26807351e5555c3e978b968068bd795e7d0bde42f11074b)
(br 216
(k 7 11 0x3eb85807172feb0789540f13fdac42f078b481e3a85f595405f5954f6338dfeb2aab91974fcc7c4d717cb36b9fbd28ff646875a5769c134677f3cfb11a0f9ee07bfd81d67468bcfcc039797db481183978f2161deb2d19c8a2e8380f169af4b)
(k 6 10 0x7005040bc1c449a6a1d634ce33bb86e071d2ccf2672f6901a8feb5e34ce16038e80ed33c99cbfac4685a5e0e5f55)))
(k 7 12 0x67ec5962053d7631614af77cba588295eeff59f98f886e45976bc17f69741d2c05a544b2505cbf1a37a51548c235d6bc3d0be9d7c0f14b17cb4772fbd8551155cbf67ee2a9691c58fe22d8fdc9605968181e0785854874eba0bcfdc8d10d9c2f17af07d992f5f02f4e0f117d56ac1b75c0fb3a75ded69))))
(br 84
(k 7 12 0x2a52a3421a9c0c2f7155d39cf8c2150a6af038e8564c46d797c734683928cf427ee2867c284a4fdc3f2987eafd94e4c8f88254a2bc9634cc529aad5d64f9754c560c13e34079701c2284a36bcd5be03bc8e62904e94150901c9b22bf6a73f706e5083cd228d0b4f244078d534b59)
(br 76
(br 212
(br 177
(k 6 8 0x6bd787b410381daf2f92f15f1625e2d3e9447839aea96384a8575af8d003c1c305e7d607aac5986b18f91)
(br 89
(k 6 9 0x7889e55704071fe9a23c83aac597e6b83c474992f03b228d03cbf04c38f2f5da0ed2a7f586a4d4c874a10e89a1e124c9f4a1070d44f072f92f01d4f8b47d28f60f8d69)
(k 7 12 0x1ed040e0d64c9941038f60f5f9cc3cc07b481f16125f247d284d8f458f7832203c740d4a64c3a588527a121d4fb265e5f224c1c4a49bec891e0f8d01f3201f325e3d86e1e125f212e7e1ce643ce2d1f4a01787260583e6403b1c2e9e60784cbc88f60f8d3f71f108bed09c981637b105f28dedc7a7)))
(k 6 9 0xc76b98f1f60383b429e3160b41e8aa103c940ea2916120b51423a1079797c91650f5d284a0f8d33))
(k 6 8 0x1433e35c0ed2468bfe7e6a7074b62d64c11af4a8d03c5998435b27c7c46d6a926b25889d39264285cbfc176184ed493b12d15)))))))
(br 146
(br 151
(br 109
(k 5 7 0xaf00529990a434740d15d14028592ad84b118dfa9030515)
(br 190
(k 6 9 0x15d5e0640d3cbf8b0ae0f30b03425ab8592ad80c4bec0a06c63c80c05bc87e808575fa89762d8414a880402b685a56579904b01290d1d)
(k 7 10 0x2d1e47a5b93154b80501574966404682df1599174b61a5495c743cc16c752d0e02d84010fa96c523a060232b610312cc805a1d2c930c55c0d842b9b84b01291d0d0df5d81988bb0c81ae81b9f8a4d2c4616f4d5216cfc45993370301158d)))
(br 149
(br 167
(br 78
(k 5 7 0x16c2a4ff0bc619706978861d922d646133234122aba1883315050f)
(k 7 11 0x45849cc918a8e2910bcc215053300d2201244c4188057c5be7eebf64585407aa8b67ebe20f4121e00c2c7a2bbe16e1e21d7c8ba2187bfb8050fdf990b6fee07ddcbcf81eefadc121e1782d6c05153f31f10016f3131520ff4f1184a201d90302f0f21e0862021fa6d984b3160243fd0f30115a7))
(k 7 13 0x19d1a339f51a234be4b604a1afcdc0026246870fab84c018d2fcde4c54430172611b5433edbeabcc82a10e64b6157f7007563687c557c4218164349991e8569c310c6122a820548c626d8fab9ba2805a555e4c43f085394a3e56a206578d0a559510f8145384443153307c0d5c1e8f98243d0a82b2603a513370f))
(br 129
(br 159
(k 6 10 0x2fc2a0ae86bf9714a79926288e8798bf970e97c8a942a093ecb0f646dfbc2229ecb90c6940d5c240487820b181664122a25894a7571d67)
(k 7 9 0xae0a9a8ae2bcc8166afa0a4740a848560c8ad29a80fd988d8c19cbedaba08da05d385e1fdb39180f311aa3e2320618d16a23102c06449405855f40640c0a35154102a0f05818172225d323e24b052517))
(br 125
(k 5 7 0x150acbb2efa004012b1d0750c0f9596c01338e8680a0648c93055d01b7a5b011537)
(k 7 11 0x1f446033b2ea04be8371f1a9030152303c7d9c290c5527d85032b152da0f80e14193a9b5524a0856f149111483e16fa1483da72a47c2c3e726261caee45856043a6e00c641d1f05c245e520a8fdc3e0ea798c2d0419b0c0ca72330c7d910548cc428806444687831b6be6911f57)))))
(br 98
(br 194
(br 132
(k 7 10 0x3a84ecc099be393207af8579945012161d3737ca2074bc422cc8dc3e2cfcc7c43ad444c371a6cc37ab2506fcc85a28670b0e9b9fb80fb75a88ab0f8b3f3a700e5e078dc0e3b9603d8b072f2d)
(br 152
(k 5 8 0x30c0f8ea5cf20f86c5a88a1278b1c057f53f03afea11901)
(k 7 12 0x1e269578fb639a23e398080217e9c3e22d7102a788c78b106ad1fd0d24ff75cc83420b48fcdd61f16a20fc070e8c8fe87ee738b0111a375f1144da18501e1a3f004644f17125d15918f86191642fa8f88c80814d11161fe1303fc7c48fbfb4f12847e6345fd69cd103e2cb42dcbc703fd4e2dab7103)))
(br 210
(br 182
(k 7 11 0x5dfb2c728805af9ff65922600837179a880f5fef7101c5e77bf898e213804094885e6ffa2fbbb8ec84e6ff365c6adbd4bfc31c9d3c6393b244d3fcc91384e09ead8ea2dfe0df270c5f13a5)
(k 7 11 0x1043d620683c7dd440209f6824cbc2f3fcd88fd8321f1f72ff05e6f313edd10058601e4ace4b00e7e1520fdaa2af220be0f1514ff8701eeb047041b8ee5a882fd285808993826910753c41789a449c270f8efa5045ed671de1f74ade20ea7f899b8098393914b43d2444cc9132264efe0f904b3135f0f8b))
(br 234
(br 182
(k 7 12 0x580891953a98f9663a58b49c27c3344ab27017220164e34046448808024e266c9a23513e39565fe03a5e8d8b6fb98615f057101f8e3502d071be39380d0781effd617bfdaac09ddc0f7fd93fd2ff00397a37bd71d569fe4583dcc0ff1d47c01197b51)
(k 7 12 0x1ec02191643d2fbda88f814190123f6260280401e2eeb22603c5647d462c057b096160ff96a21e03968149ecc1f07c1f3fc83e3f7a20de6bf63f16277109c643fc808e2350d47ef447129544027755c58ee0f322cbc3fe88493898fc8e20285ae29e209545ec02e657c16e4e65145f5fb2348a027165e0e5a002160e7f4b2791))
(br 132
(k 6 12 0x962680f671f101d2c8b01d44b64417ec85e5a06efe07afb2c5a9e12b84161d37fb0d44372af84647c41b83a58184b3d0b70c7edf05)
(br 84
(k 5 8 0xde5c1d08a9e68dd103e9e258c8185802818cb98911d0592e6ff5101abea1197b)
(k 7 11 0xab0749e20a061ed3c7e07d689e3f0ffbf040fe2c7c091f8fc80312c067ea1f98f19c90195f3f9e8bc0e2f9ec06ea07c3206fa0ba20c81e3e9176a94234561f5ba256a44752c8fc5826905d4561e12316561a797b2b4254f100f278fc5d58cb5907dbfc0943cbc647fa73d90351))))))
(br 194
(br 90
(br 188
(k 6 8 0x1441d289881d2367ca262188fe9983d0035666e22accc1e2a3161a97c02a484ba6113102c0b1f302c941a83266520b930115)
(br 89
(k 7 12 0x76bc1f16150063f5078add3cc1dd7c41507038d3ad6bbe620051d310e21adba4cc5bd43fa06079c595e24d086a0b468f995e2fc78816491a879bbe4c55748301e23bd62b6649f3b91a3a1e061ccbece20e9cd662d440ba26879857df220e6a4927)
(br 78
(k 6 13 0x468ea880f28834c418924a4ba3fa660561e51310627a02cb8fe8093b98b7a8620af8d3382474c5bd431028fe8f897ec0c034bc4bae202475462c1d2486e04a62be1a1d0927)
(br 232
(k 6 10 0x4884ecea200829eb5689c5ee04e9ee5273013101e7adf0f5be1a2b43ddc0173513f700467768e602ad319f)
(br 221
(br 56
(k 6 11 0x2b8791a3cae8fe87113fda6ac2bc144ab3b480fbb3fd1d310de6e205e2be23a8131eb01f2e5b1fd030d75d28c1814e31626449988e97881d310f0351b849f88123e62b4645b71935d15)
(br 34
(k 6 10 0x6a0985683320acb67f990ae0e9e615c1c3ce4413ae9be621cd6c41830aefb222bc74e65f2a2123fa5c5f41033260fef0c3ee066ece0e2075e15062195f0f8d)
(k 7 11 0x4103c03808ac988220998b2718b026ad1906404e231154505733420f23505130038abe8081464008ca886a46b7c6b7a512346ab6e20e9a4a25d1531b5f2152ba2a6a07bc96bbe62060798ae99450dc1b898481d29079a0bf843995f02b13910727)))
(k 6 11 0xa16b91a62008fe804a28f991a370d77c2fad8121d1a80aec98a9420358f104c987cd74a3060788282fb15718b))))))
(br 58
(br 188
(k 6 11 0x13100567ac010341f1a09d10f401131141ee31626aec038583c6e5781e3dc01004bdc3fa7e24a0022f70919d34fc42b9b81c9a3e68a1ac05c7987bcc409d10a41603262a09f1501197b)
(br 89
(k 6 10 0x1a35e3a578061ed201c5f605ef15310038b3b8783503688ff53e2ae21263b16284fdd164d2846e1e07daf47cc0fdaf452c20fb93155d01c1d493bcb6113517c0757f57a6e264d0927)
(br 232
(k 6 9 0x37c68855b4498aa0c79235a048622b670fccb09a13a2038fc597de62bfe6f80d31cb0fcdf313f7eb2703a0f63ec54033f7290542c314f9f831658da7f54b2cfd49c670ff1301)
(br 221
(br 56
(k 6 10 0x451f303e4c0906a3e60c9864c54286cdc62cbf40aa080ff02988b6357157330622a219ce64b7070bc41fe190dc0e0a3a264540a828e8ce970f7f725c0f7607ef818150d7841541197b)
(br 34
(k 6 9 0xe1fe663c43712e6e5f21c62d14970924e03998f16706293153d8568caf87c682745ae917be1e637c9cdf311ed16275d09)
(br 78
(k 6 9 0x2a1d055260e87997881249024552e22a18820f32bd76938d1d290643af609c3731c30ef321d0f30f)
(k 7 12 0x82b7321d0244167d51ec209b99c3e3445105ee5c8b0985d151762d7c7b4218fc8b34a4ae8c75dbe065fc0e0e8442b5e35d150cd499132ee6e0e80403819a95926279ca897ef07997c86aa90b60f2f221bb3ab81d292186e07bd0063c0aa480e3ab62603afe5fa90d43a1e6074127))))
(br 78
(k 7 14 0x1ebf2e03e5cbe40a404742504d04341e9bd287992e0e924223d1342517ca549c06626e12074658e2b0564ede27b09c3d9c0e949ec1b9887c685e878bc41484e8813de621b8a5c40200f7c84a050da410f311145e25094b89983714b89a2621480ac82f98868ceee2f8a45f370912e52024e015011d197b9fb)
(k 6 10 0xe81f1a09017daf88a18f1617102d9c580383e5c62ccc228f98188799757c4d361931500d6f454155d01197b))))))
(br 163
(k 7 11 0x2c86abc672ac646d039fe64710d0306ae20d45a9e6621743ed7f262a14425760c8e35e0dc65fc0c3c01cc816018c8692e1e1507d5161565801ad8542c410187d383ea4f32b62c75590a8fd78035b0ba92351507250540b0aaf83a157f0041275045561519af7b)
(br 181
(k 7 11 0x951f55c09c24310c8ac9f0cc83f988640c01859cd1403065ec310ca28e9ae992fcba082b8ebfa853435d0cfa3fb1d07d81d0f07c2ce73202c9c7b155f1cc1a0ba12503c17c9b4bf68b1677a14320ca3dc941993151b40742b4e4a324127011c36d2084d3d0a8cbd87f3107f856e2190337)
(br 109
(k 7 9 0x1a28640ca2be8d400dfd32ea10a8b3235194114e1f57c7dc41d1041d3f70f85ba87da70f8c9287399126aefe0ed0a681d5945857930ca480cd49290eae0622c54d409ecd42a26880ccb27310a427590182dd115194107)
(br 208
(k 6 11 0x1dab21504e8615451aaed5910c9c41315f38427573b40331417f00575ebdb5140e87895e166e075ec0653a3c55fc5f0b2da033725043270e89fa2afbc23206f0bc20868a4e155771)
(br 91
(k 7 12 0x154d054168225a115cdc574b8dc4abe133db5a43e1804005aa9b2641830f89a4e6889c7f6bb2882ab6e28a265140ab5dfd429a2862c06ae2e4ae0317df69c152da3f2c5f1f2504ed717454640b455745f27ed417f908b3220d4422ebf6a0899114462c4cb8818e22aae0e8be0aab8de9cbf61f252f9)
(k 7 10 0x228ae20d58f4566e0d4541c20838826e0a904d4a4071284b5a09c0f10331257b50664031056441150fa84b5a1a0dcf46a104b60e0e2ae411535290d7435f03cb8218aab8718b0ad6815314199ef))))))))
(br 90
(br 202
(br 163
(br 153
(k 5 9 0x1436e480c73078f8fd807a60197ca90f98a8807c74c15a9030517c3c0f0e9b8c8071d4f)
(br 149
(k 5 9 0x2862192d0167ec13c33aa6d0309e1c313a84a1ea640c64147c43aab8ea4a051f)
(br 129
(k 7 12 0x710fed28121dbd2883105054fec6d05414aeb6513f31563a0c8f88bb0f96064191f10300d0471572d0195caeb881c2a15e5d52622c9c6440b87dc0662070a8282a4f35d461d2c1aaa52c5483afee87054d52e1439b683c9475571f)
(k 6 7 0x18e8946115d763a9e094814b6100474340b05b1f157258e9384f15d2ec3a351912c3ee22581a0a5d12ca4292d3115))))
(br 190
(k 7 12 0x2a5f0501d072f9384a570280ee11681d074b275d0a416029e3b8613513ceedf0f0b12732e1129429a638a14b0b0798e5a9e650848ea88e11ac98befa0343f4ba0f25285342687836a6afd83f2d51f10fab86d07054f313401071a8268a83bb8354b0d0f304abe126203e85074b00e5d0515e1a1d0f0063e23ea58be3e164a4d71)
(br 208
(k 6 9 0x1fc9887f2c30411f12593a784a1f92fd84a1e61f5fc6d4509310312c6e7f0503ae2450ea624f7f1f)
(br 217
(k 7 11 0x1d47f0b829449e821b8d427a0cc9481fd828dcf407c541cd4228fcca680f1f04a0e2041d5c6e0f4b0d0d43d0a40e6a9a1470c051927cc84b2d89c1c0f5043c4abe09e1c3e8b2fde648ae2695e1c0a9fbcb00a3cb9928ea8702a08f880f451f09)
(k 6 8 0x174578702992cb9fb071411c4940c27875fb0c993014dd5c028a9297e01325d4418146455047c42b8957c1e87bf8e2a9451f)))))
(br 182
(br 116
(k 7 12 0xb952ee0cabe44e355d964afa91d23413d4e591a06d4a580cf0aec0913c7c827e1bd1d1f15d05b32091146a0977234121bb380e922ec4f961b99c7c496ba3a2352c3614671c3328a066a4731bb3bf91a0e7a038b40d3781)
(br 196
(k 6 9 0x57b3a347e69f719270945bd47c457b7d91a516f54b008964f56235964680e7fa96ba09c051f504c6b4809235cd4420b847c48d4b5d3f3d9)
(k 7 16 0x5d9f7005b7a9522d77a7cff42d6fb152bb3ef223e25fb0fec83f562972407054f97ec37c7c4bb92272d0152d3c403cf45a1617764746c8fb7fa882d0be3f30b7083a432b1f12952c9c5fb19c5a4b5d52e48071f101d2c07d905c3)))
(br 132
(k 6 12 0x3380c85f1f98c9285be85f0b0ac3d9c7c44d2d126a24301e1407254b91074be21962cb25cfb887be3201ddc860380e16435d35cd72f81f0e2da4df3105)
(k 6 10 0x1be6248bb49e2a209656b4ae8a169011903c3e264a595a3e6207cc45d00b4ac81f5698afd87e8d70509e26b97c0ed20b8606e5d1f90fe48053c991ea5c254ab5c1f569053cc123a73518b))))
(br 202
(br 190
(k 7 12 0x1d1340a5203874b42152d8e1fef6f85b884f0503a520b714f71ec4f3de0836d34e29e3a015fd0e2c2aba0b4257b2f0ae4b16cfcfaca113e5f044f17d263c2c4f068ea880b85e0836b243eae1aa59869b4e134174b0b05d5d7fcdf9f1531)
(br 184
(k 7 10 0x142320ea7a080aae50a689a2089a9203a9e8250a6ed84886734b8157f35ef2f901c3aa127b83e05d102f324283aacabc3014f6324e29cfc4277d2663c2bc7bca89789e1502aae4e02a1ea0a2b93a5812398b89e757b7f00519275f8d)
(br 180
(br 177
(k 5 9 0xbe1415370545ebc0e87a8fecb61e4172b9487a87dcbe47f35d978380393bc82931157f)
(k 7 12 0x85150da0e5f253d8851515c1783c297c9c5f1b929ec13c295c165c57c0e4a0ebdcfde588d2788a8492f97857071d272bdecb40c694373f9c68a8f2af344620b27d745494752783fd12ed7bd8af8d0494f50c948b41c861d55c741915271f10e316311f))
(k 7 11 0x12ae4b00e3e2434983e30a21a5e19422760988ba83214434b1060f04778aa84778a9882f0fca9d048d4bd18f190bea517a342c19730622a2a46f0a8a0fc9b4e64a7b4104a0e0fc2fa97b7f0bcf68a9a082622a038dc3685af9284fd123d45ec510d44d43710d4c5155c57398e61e63fd282a7f2297805a78541cfe0d6144f57af8d4b1f))))
(br 159
(k 7 12 0x8f151284a0e938fc819f450d140907ea2c74b209433a20963c10497df1f4a0263d9cc4547c2fc982a4a0f8861ea0ab7983a1889c564d14270a8443e6954980f983fcbf4ba2bde0e8577d0622b2a8a251fe4c24be40fd03e8a1d8b25c3a4e17c1fb26251383cc1a93f78229e62b4a21a2c4e255fd5e3a07d7c2724dbc41f35d7f156713)
(br 103
(k 7 11 0x1883eeed094265faa20be4b1317c7c9438898223e8a2d8754213d15421212c6ace8817dc8f78261fb3c97a34ef4b9e4e505f7ded111494500725234beb2c943a8aada46ff2843455088934455912262bf7821fa02793a22faf452df310672fb18c8a1c29135d15)
(br 173
(k 7 12 0x5e538203a625219f050e0e93d823fa25fa075c5921c592260bedc407d8e8868ba23e5fa0a74592bf7160457783cd0c3b4a0e8b59c931688a22c994978981d6597d886ea264bd161c9c64e185233b2744ef2706a861394ae898ba0ff30db2c9910d4352fd1f3115)
(k 7 10 0x3e4107d340d457bc430922ce2312647954839397898e216464622a0ce4b432703a1316024a45f3fa18a89815170543c8a97c89c3ae81383a64bc071500995132444d13d71d116940fa0e264e026ba6a31150520f14a8989913d71d932d))))))))))
(br 88
(br 98
(br 152
(br 84
(k 5 8 0xb4d129be4a9648bee27b7dd9ad7bc1f50dc4b66470f3064e67f8d0a64aef06486be7f91)
(br 60
(k 6 9 0x8a89789f2f5f0d23afe06822ff634856690f0341e2dfe4f8fb830cd8343a881f91d692454e7f922453c7e5305f321f87d4221eea0341e5e298ea5cac46858475f9703475a453151f)
(k 7 11 0x16a56531f8868f108b48fe0bdc1e332ea24664970d2b01e23a97695107a76cc835447f9200b0f6900788fd8ea5c3c1f5385e5669991a47a970d8b518308b510567cbc0941b3e5ebe1051a5e2886723691d7f27)))
(br 162
(k 7 13 0x2d02fbd1b6a13e94256746a388ba70b41a07b798cac8563a1c46d2239be41e68d018301223b502f4fb2f567a7c5f31d9e9fea2870f105e0e618869ebe8e4e02694032ff00402405826147ddfedcc732891a034a9e1581cfc178389a388f6f0f11f)
(br 182
(br 188
(k 6 11 0xa6c90bc1ea28f02a5a0fc95cea160f11a8f0b114b41e5e611d9c1f723c69b8a68f4ff2ff11a1ecf2794c46a447dc4f470147d288d18d163ef6a4773)
(br 164
(k 5 9 0x4f85a09c7ded41b93878b48d20107dc0f53a8c5bba3987f96a73c38b51)
(br 156
(k 7 10 0x3f24fb5a87f923b209e163e2410dd2c645703ee5c61bf0443c12b684bde6700e225e1841e342cbd4318fab7c2847d5be1516ee9f98136ae63382f99450ce6ebe15e640b150712e564c8be49903e5cac7c4b491a723)
(k 7 11 0x4b9686d0b4a8959c0a83c685b6a348a11f504a16ef46da8d5a3258b6440464044bd43d8b2f2186306e1f6dea5fe034bcbd403e18648e7c058fab7c0b2d04a5ff4e0faa3d45aa70162d5f038fb87891a09b5037c316af8112f0747691fc16c580711692f03cc0b1b838230f7f1d5127))))
(br 102
(k 7 13 0x5303ec473f29c58a62997f9225f500e09059fa394fb41316a1a0b3f236f1a29f0f8918edcd01c8cfcc11849bed401cb4ed1185b7c8b884b52d3e481a43264b417bb19de86160948d66074ce268ee6020bfb411da846de04546bed23f0b02387fdd3464b6911c473e3a6e235a4112f2d27)
(k 7 11 0x1f59a018303e22d27d9f980ef08443e45c4096641a0f5134e48ce17c25c26e4880e4611e3412d202546be1e161282c9f0683c16ce0f343085b58d0799fc0684411694fa3811370f348838e8d3253f97c850441cbe161a6221d06cf81696ae0788507112d2f27)))))
(br 102
(br 90
(br 177
(k 4 8 0x1d018d01b8c83c6cf8208f80c1dc4a69b)
(br 188
(k 6 9 0x10d5c9a03a0998a527dbb4cdbe592017a64964b686682de2b9021a730753e07534e211c897bad4a453122feea3d30b01)
(br 67
(k 7 13 0x66a14dea4228e83b520217e645f3b9b8377f1d4327d1e2e10594c5c13af81c0dc0eae259f325a72a6495c3ea00afc789a7c33238887be160137a7f1fb11b5e073f808e8f8812ae8c84e019f00c032500c1dc53653af5)
(k 7 13 0x209b868759c1380667bccd488291d190b86f8786a0c6895d31ce342ff4ddccd5f3734c7424708c89d9212b7d021619c128d1fb09c0474e51cc5292010703b1a09e67bc138024752c9090270097ccc8495d0792a521d324dc242dcc832090ebf83757078d330078d1d919f0524ec90efdf0b713f31f1))))
(br 146
(k 7 11 0x470457dc2d0f9016048bf1a52460340d3f7815d2f705fe1f2330983712af9328a46e210cbec438b0749906a04071d412343a12de2280601ccafb88f61482c745997e89b377b8f5011f03ec22711320d6eb7d8099f717b99ae82f7370231d2f7330119)
(br 162
(k 6 9 0xbd1a47c45a5ed38490a876794e26820ead50c1f848be860ccda12de3e0ba3a6e83e8ee6260182341926331f9fcf016ce0913b501)
(br 66
(k 7 12 0x20c32519323e28601d964e1f20c832820f9b306ec3269fc9c037106f3e1b8f884e82df60749412678644e83661380c1f1741f671d431c57e5d090f92ff3941d77a182702cbfcfc5d1d09b503a0e8f8cf8250933977db4e0dc3a125a03812431106e0b1f15383a170dc24b5b49a058770c1ded270127e8b09a291343ec373f096f1f47)
(br 178
(k 7 10 0xa713034bf6f9f14e0f8a9e0c4c044b05f4e8320d7d45dc39f270492927c8dbc230fd5cc0407fc25bcfc7c024bec673e25821f6812470621e1cf93847d9187f843238302c128313010096f3f1fb5)
(k 7 11 0x86008e8021a006341c0e8081d190e2328601a30864e7101a6b14c08be23a033f3f613806e2228820e320587404b40084a3446859061913849b8ba0c80806067bd15c437619b4197f279902c5f22bc8a341c7c4192347109d1025bc9f218160fb1d011f))))))
(br 104
(k 7 13 0x43eed1196715327c237107d3e48975c43f58ccc2f7318218494c75a437ae59a409e163d0f19c747c41d17de586696c6e23481e2011c4cd8c7c0c659a54451d903c4da4f6cb784769010fcda4f08a5ea2783c40f11dcb17b8820908a5f4750a7b4a8820b189b3c9eba0244cc66901839b)
(br 110
(br 90
(br 202
(k 6 9 0xbec02c932694188047c43e004fe5f310fd20d0e1f9b0909201312887983a4f3343c05b0841751daf8d)
(k 7 14 0xa8d3e1f701f5a3dd146d62cdf7799c3d0f303cc91f56fd19867109ee627101e57b7d944641937bec9c47c774fcc1f064e27e61c4253ec711c47c48c04989c47d288c4094694462c937beca2ce23e3bb6a065180270c7c40c3e8303e21331dd3f39b))
(br 162
(k 7 12 0x660fd0f2431692c0c465ea12b864fb03cb0332fbcb478f82905a7879079a34bd5760c0663f1e620903f1e22d78083e0608cc504bdc8312fa4839543801e90c29e43951f32cfcc23405b423d35b73c50a691a96079aba7a1ccc0082e0c01c05b47d8607c8243013147b1)
(k 7 12 0x13103a5f601191440743396010fd31cd32e1ca137b850a795e9fa5f79627808014f32c4f8f3f30fd052af2fb15e9e4fdcb1344f41017b01c618d67c58f91e8b23d1666078b4c330c64e23e2064618916011f0c403478a3163f6a00516667bb147)))
(br 116
(br 162
(br 182
(k 7 11 0xfcc06c7883bd21f22ea381d8d0359ed7940dcf5fd0c1287980b250943fc3ece15e3b6b1a020f97fc2f79437433f30348646a7bda97a8bfe07fda91e581e6a31871e20f317424cb0f8ee9f981e579b9961f117fc680d7f09b563)
(k 7 10 0x577f23c4e3183a3f8f11c9c24476385ea2ba391a33230ff19c57059988c7c05b40907d8599450fb321187c9409375f0af2a03aaece0755c24ddfd0c2b8057fc1fecc578bf2cccfd4755aacdfe419ab8943fc8c07fb669ca717a98c0dcb011341))
(br 182
(br 90
(k 7 11 0x7e640e8781aae4a1b55c1c0ef083a1e22b882250f1040f8ed78811d11bf9bc78b380200476645719a5434198681e26707c45fe33b503e4476bc1f11980246ff1a0f9dc25430f308d1b97c8bab75e075040f8d09c1f123377f09)
(k 7 12 0x15e1fd2fb008b61fd2f516c3a3f3cb002c99910c7a1d6715e27018d04817dd28e81e078e90c0f219a2271d1f123cbb50ee70a54e14a8f8817527a05928e80f3d3a53e3a03968160bc1c777f2702c3c671156abe221886dea27e9385d33e5aae8e8f8a9c8c0b4a8618ed79b83a47859281e433b8743cc0d57c694a232f4769))
(br 202
(k 7 10 0x5ad406e6d885a8fe8a73ee1e20be86ae1fc2487a20587ed8c780ba52e81faa6b50bee5a0fdb1010860fd0b736c40ea374420849383a2968a991e582fa083cc8c01d5c7c46d4b91364ae0f8918578e84e1b1a0f3291fd01b1a0f315d7410433b2dee04ada411d710f0fd63)
(br 222
(k 6 9 0x31808c8b184ab348bbc136a4608ed74401004458f0b0043c49f09e8c048e90c441e21b8fbb196a0022f55ff08ab84b2f50b91530fd)
(br 178
(k 6 10 0x165f6010871e210d7d5e136a07de9c0bc5e9f0c1150dbe443a7132861e210c440694431d2ee4317c7690c7852b8f98435f95b1)
(k 7 11 0x1e39a153262357c0fbb22c62487ec6b674b92e12048e820ef8a4243481025090d0590d7fc0b48887de09193f01eee0b03e7c59a29fd0c5a8590c5f20e8bf52ce0f3016912220c78b386e41268481e62699c1e6022684d18139603cd5c0f3411f16323))))))
(br 162
(k 7 11 0x6a21e21183a774697c7702475fc0da47e0248e236910c69148e86737468260e2b80e4a7ef4e0743c56a02c4ec4d34615da56246af9687f8087f3f02fd2ff97d878b6804da97ea788a7f1fc9201c745f0b0f16d17c072f01c2d3c2f87881a885a2181ca48d2357d72070b011f)
(br 74
(k 7 10 0x46c8d38e83ed987c0145c8a283e911d2348a1b803220f10fd08a1d918ba72fd21c32b310c3c4a7472709c1395ca45a5e2886e9201068021b9386f16123a116445f29264fe5f5703a126e860965e8d071b97c2f0485e095b450049ae51d0b33)
(br 66
(k 6 10 0x10c0b1e8956c078818e84a15c3c49e2250949e21f1603a19710f1030b443049f985f41b310c43ef04da939180e96a9c3e060180b17bd78160fba0b8ba1243c32747)
(k 7 8 0x25091f81fd0f11f998091f1075de09cb2701d8b13a88fc0f81f4f1fc699daa380fda8fcbf4070dc19074b064941914a820741d2c7d14cc05b08619911a221636cdc743c408cccbdc1d3f3cb0353)))))))))
(br 70
(br 98
(br 132
(br 153
(k 5 9 0x13f257a91ebd822049ba7f8370fd9e8786a4f8f2a2f63cab87a1e5e2b874699943)
(br 151
(k 7 12 0x5aa21bef80312614ae6e07fa25b65b796c685b2216f6a1f56f0226fbe1e621444b62db7c93fc0462dbc43cc850443cc318fdab8d234b7829788e85725bb43f056f288056f6f910a364b1a491716f6f879858226f6f8792f15700ec2a588858114909222a24290af2118b2d2f)
(k 7 13 0x10b1a4daccf4564687a1e63a0b02c570aece86033224a852b97cca283f613cc7511250b42d8b7d99032934abd83d0c08ede3ee1e8fd8b3d52500ade821e57092fa0cb115105f20ade3ee04544756f1fb8d2d0d2a2df338b29b01c6802a7fcc89ff72126e3613ce6417a3444ff62344487b36931a8869b3df10b1a239c4a3323d16e36112f6f0b5f)))
(br 152
(k 7 11 0x278ac41d4c9327f4310f240fd0e2c7f440d23aea790f07a3a478585ea63f1f1a47f92de46825c16580ffa297dd62cbcf227e8b23e538c80b5f075fe0c13ce65dcb71a424762c05af90efe04d2f17e3ee9e7c437fac9fa8f9222baf922c37f836f0f51)
(br 162
(br 76
(k 7 10 0x3c591a236f19c742d2f990612d2842eb46c13ff04c75a03f74eadd16c88dbc3c2d18c2cc11b18246b7af9fc3d646f749a45e215a4fe3a4280b8d0484a5ebe11bf878e9125a57c237f1b83)
(k 7 11 0x2dad2b72d828b03a2f9901db31e0fe6646e23c68795ad11f84c04e9cfd46d8f33eb6fd48dbc1e878bd45317ab041ead81292430f43da7bd16599e46e284f21ec62f53641d07d9b48691fd1325e367160d2435b2497887a7931b041bb0cf5a43fbd3dc0ff1aea790f6f05))
(br 72
(k 7 13 0x1685ac21e4490937451782f2f11d9900732090f8763c1c514088798e9ba1869378dcfe7a37814d1348f23f67f37c879454f3395dc5ea2096444887d1564232f9be4488288c2f7f51fd0df1c0dc66438a798bd420b246a2057f1d0f)
(k 7 11 0x1b252597c8f1a43e868a21886b623c3cc123a6e2d009510c8b8df0a1f04a371a6357cc1e611c2606c8eb544e2056f5f06ebb5f0bbf8785ea6fe38dfc764b7c82f564871058fb82ec85eb8e9ee03db2d211b1a8800a1e9ef7e27ba37bdc401e5ad2cb2318cd35ac1511fd01596c1184bd4c10bd45fbebf991de6e86118bd40bc98fd103)))))
(br 104
(br 162
(br 180
(br 60
(k 6 8 0xa41c3daf1e4c64f17d4e6499a11e48d3d0bc46978f858780f33d4680e2343cf4bcaf091d)
(br 84
(k 3 3 0xe03b080941a1)
(k 7 12 0x1e467a79e807359e54c9e31dfda788349e878a614c088d632f10253d24349e82477641eb48c65bb49788104be6640ec601f3da4093fdb2d3c26536628c03948fec8518885b7b8996128425fed1629b64bd42846cb41b27a841ba352c3cf41bd7a8425a744eb319760d849e4612f59f714ccf1333c855d99a7ec80701c4d8c074fb35d)))
(br 188
(k 7 12 0x24237aca416168162d4969ad31e2c27a662ceb3fad695a0dd3c5f303ccc5e38098f1342569658251b5bb2a24683cc7e7f52344fa5024bf71c0dc24bf7640450cc82909132072f0f634a109ed00e5e0f30dc243d0f59c3709eb0781204b48e97ea782f946ac81fa2016d0a10b254692732128ff325fa2e5348dbf523ad6f)
(br 204
(k 7 10 0x17879b2b3410d28e9e092bcf2026bc7411965b499114f5043dbc528822623af094ae23998b114fe468957eb42340e5a3a01ebc86c2020111e8798244c5387d9012227fb2372c01d044d8c01c4c7406cc09a7853af0a53d243fb387a6fd8d0f6f5d)
(k 6 9 0x1d68b0be5a2687978d20791c41236f0b62c0f57dd4475b1a0be161d6f0a4992d8b090af8d6100e164688d1b072d1d01))))
(br 90
(br 84
(k 5 11 0xe9900b4f3a313d44b5d168a46e15c6d79fc07e9681fa5214a79a341c746e88d9c120f3a1)
(k 7 10 0x27887f53c14f643c3a060a55e091d8b2643a2bc7fd6662bc3e2c1f87e9641fc59181b4f1f998fb788d22874beb20281d2d2343eec07413303f417aec819daaff28414cd3dc2f9e81d42df2e201d2f3d9710ef0499a794c9119c18d9245bccdc7ac710fd5d))
(br 66
(k 7 11 0x1f0e05d145802050300204b78e8a26f0f014218245a3a0f59d103a1687b88140c1ea180332146643c00ccd081e3f351824b707f444c87980968ec5918048e8de1ea20100529048b4741e8287e88010fcc8095100ac81fd128a643c2f1078a427aadd44025a091d8b03a021f0347)
(br 178
(br 42
(k 7 10 0x3f32079074caca891e3e922191a22098086e12236bc4580407320e5a3a0b9330dd1ab2a21b82d7856a0d440a1f3d2348d3d14664b57c3c278fc1f2b2330f97404c5ab43e8351132578387c88d531fd0161)
(k 7 10 0x3a3791e0f0129fa7e71609fa7fac24583fb1ea3a02b20cc04ac9fe85ea3f71680c5c181e005662cd100e3ade012962ccc145d478bd42be341d322bcf48d1e94974740403c7f447757f93203874a409375908a522f878fa888a2f5018b2f7))
(br 72
(k 5 9 0x37078234fd91468992d148485a2f50115c46ad0981691a280c189111ccb89320705)
(k 7 11 0x7828be071f75380ea71148efdc0e2053d1687af80161004741e445697a82d118e83dbc0203b3c460ba2009c5060043e40f6f2320e1c0107874141e8a4010b6101c23029e8e8fe80f6f1181e0ba26617418447af2c4c87932c25eae201cbd4076d2dc443a0201d84071d0503))))))
(br 116
(br 86
(k 4 6 0x3cbc14bf8dd0c6aa39a486270b)
(br 90
(br 105
(k 5 10 0x19c67c10f0240133a457dc7ee0f35d991a84788e87f1d27981b38010fd0937)
(br 101
(k 5 7 0x25d788a46d783c4557932372887b7d8188a04903371daf0dc3f61f50f0fd)
(br 107
(br 91
(k 4 7 0x26e0f0578d5d0de61f78500fac030fd37af)
(br 163
(k 6 10 0xae8a5320f6481b81948032d5b056061385606db320e1b4564912859d50cae81805850ac920cae818fb85a49978841295705b1fb250f33007b7aa7accceb0323af)
(k 7 9 0x4f84603968084e0fd05786af51681ae8da0387ec071f70315eae0f0fd0daae2b8acb49c16b685a0f030bb32af1323f61e1fa1b55c9d3ce443789743f71047dca61e1fa5795ede207c7fc3ea1e5d0572a25208757f15ebcde3c4254f30367)))
(k 3 5 0x9e7c3e2d99))))
(k 7 11 0x14a7ea2855e5a465183a5a476911a6761016b6d2184a4160e9854ccc7f43fcc811af1482d335880488d7a3ae8e88a2381807988d2a34cc0e985b49b1e1606e12b602d9d850fac04585740485d8811a52ea387e843b111a3711016059fbb680b5f1b88d289a115d4727)))
(k 4 8 0xa4f25e0e05099aef589c079b611b))))
(br 76
(br 98
(br 190
(br 152
(k 6 7 0x126695fbc1d02cbc1ebf8d8d64c158d8563ee06bb81d20c6d9c1b4b7f8d15c753381b6f3575f25)
(br 132
(k 6 9 0x222f8d81b073c97822034220e365a0571b2546af92a4d46bf878bd00a64df07a961e6220d1ca1f6360e4987de50faaede64a8d5f0b)
(br 182
(k 6 9 0xd907f28a4c86d84b431d09321b610fe43bb1cc8e8585f3d058198f104ca81b7f8d0321f1fd1ff40caf98fec7dc7faa5d9250f)
(k 7 9 0x8aa1005daa504da76f231f71f54a29dbc8dbcc03d0969da8308dc4971fd07dddaa5d912a931f7237b4a7236f0f0944cba8fb24a164a7888aa12d384c9325fcf411252945e6498960c25c94f10454d135fcf497950f3aa1d25590f8b))))
(br 178
(br 188
(k 7 10 0x34cd81b3cd88599b83c109e921d01c2650a789e5f21e60181af6ce036c20e5f8d0108c83178be4d1ed9b0d21e0d1a46d1f62c9fa91a02f6de1785ebe070dc0e0397c824376700f0a5e3e62341c0703efc0f1d3d39ca85e6f301ed21d3d0374fc773118b)
(br 204
(k 7 10 0x110481a2d0943cbd1a2847cc3d285cc462c2b228e93483edbe03da4f46c08878b4670b2f5f2706c5a2846dcc6e20a345caf9b8f9827b983c941b37111343a8fb9290aed09b38274a8d0b9b)
(br 212
(br 163
(k 5 9 0x10d0d8e89c3adb8363ad99780f12acdd447323a95af90a08836e60b1d06d840b2707)
(br 109
(k 5 9 0x957c3eb79a77c6c34ef868821e514269a071f30343ec252f8492d0711)
(br 91
(k 6 10 0x793ab5a409c6cb40d8f98443dbc0786f8e3e6118b06c1d1683eb44e66a544d117b01fa2c35689fe4ed208c5ee85f690dc95b38ba5)
(k 7 12 0x589ed201d243a66ee816731301458368b1cc043cc58043fc46ad01ca103b49147cc790dc6c3ec038e8269a220686c1b3f514386f6271ed5a27690e656028bdd09ed21586e074f06c4c04370387b2a118ba50f3))))
(k 7 10 0x732788611fd1f47f623c7030611b2d2942ce7360eb0a1fb3d15808b7e64bd141e8593215c6972ce02e6572123602c25be1f40f691b0171a22ea5ebe0b46c168d8598fb87ec6c3ce9421444dc2d1b05c68110b06cf2112d2f0727))))
(br 58
(br 226
(k 7 11 0x1e03c8ca12b4ff5a4241430a364656b4942021e663846cd8364873079fb8cd0f2d598b3343a1b06cac2f8d889380796833c1b798e0236498830a16883011b67af1231170603a3706df9af61a48cb2270bfc6960b987701a5d9016971f98f88fa6f33b968fa371bc703)
(br 214
(k 6 10 0x3c07b7846021e603dbc24230080fbb750e607db8f84c16db9f50a46b3160029633c194c1fdbb65432bea3e6191bd80b1306c1e60908b32ce464e01b7d591049c8c0da08271b2f9139b)
(br 250
(k 7 13 0x950fb8640c5c8f80f0f987a932a19303effa77b9236f58806dec7c7dc0d8fcd8027301f2e3d868fe818363d0881c138d81f2e1d6f230195f51fd8183db3e0d923e0f991b7ac424731369211b08d93201ec9bc3fbcbe44509dd64bc5af8272981ecac69406dfcf44d1126c4f322657c1b7f7f503ee9b1f0ad261f3208f75246deb167)
(k 7 11 0xed7b638b22763ac697340ad349fa1d535db06f63e139c4326a9ff0c38b99edfd40c66bd84581b983e037b8d006e67b2f933c138098d179b4abea12c7dc0d0781a9883673f8bb54a079fc5b4498d97c800f864f4bb20626474031b139b))))
(br 214
(br 34
(k 7 12 0x1591afe1ede07a3704371e49e21bbb446b21f164287a3501f969ea058fe1fba262343c170e1053d441024d40bdf7b54e5da7e8c898164a70904570a464e32dac87264fc5d41783e2c23cb07c34ac19024de637bfc386727231b7b)
(br 10
(k 7 10 0x1b8374550cc83456e58c1cb75384252b6cb05a43c214c2262343e1e0c0f4381e2623599b01f67696581fd6965e18f2254f5fc1f5f6f0418cba8d8873dcb25de704118ce2319752294c05ec3705812048d81be17b0de2365a0f1bcff620a1da42ef40b4257c0e2343cf65e024dc74167a1b874070b6327)
(k 7 12 0x6091a106843cc0407c3802260985e5a37599b11a0ce1b48362f05ad2790646d9c9fac3c107dba29f24463202f610a4613590a67f639ac8a6f63e2c87c2793162f9141d1fe3c59c1fdee1e342583c2c6f804d20e361d0f30f70e3fd8983daf33c84ad27fb232f27)))
(br 226
(br 22
(k 7 13 0x7b5f7113c98c590101f5b160695f270826735a5da5ec8c59131860603ec8e0c30dcc0c06c591ac86387277f505f23594f11fd192178b219af52ff005cd4a063b4d25e0f327d90a13f71ed7dc040c8181f64e1ebdb480205ab2be6509eea62c00bd868d28b0f03ec0f044bdfc9cff46742ab47dc30dcd6432006e6b3162763c7)
(br 72
(k 5 10 0xf5424b83eca11edfcf47f4138450f2501eb30a7b231fc4c5086e6b78a12d1144e6e7bc7)
(k 7 12 0x21482dfa461e36159fc3aa10d0159182b236f6cd687e581e8dc13bd5a710e2ef6f563036d11d03fa097ec8992f468fe87e0818d68f106c251a0e958095f0e82cf4790238537c357cfede08d3d5f0f16e597938075bf734e56f8b483cd23264ff0e363f8411b231461d83cd0d1fcde1f5c17b)))
(k 7 10 0x7f0f6085ff963f833dbd61bd3fc178fe1226cded2701d8f164386b3f11f10ede0db106c0d1f0df371dec13926957b03d957bc7cd01e73590ea419906bd8f8ce1ccbd640659c5f2ea5099afeab2de235982e63ea063ee0341c1e7b53))))))
(br 104
(br 66
(br 178
(k 7 13 0x265d6071600cb474174a85a1684888160fb02ea30f8cc8485a5e036eabe859b4915e5a179e8beaf8b47878179e82514a529838eac8251d0782f0e83d643f4112f87405c7cd65162cc701f61f1250ea3e30a0be15645f2be3a784a63abf6cdc18da0041f2c7a50331c0f41a0f4a3a2f87a78c79bed1f)
(k 7 10 0x3ab3c3fa0643c1846d681a13b227837571284b78f90e6cb1c0c42e38c7858783dd0ad8541c3d995a56c584aad0ac2f95971030a112d6ac82d0f91425b5b16229c4286543e58eb207ba04ab35a285642d8b4d80d99182c818787416818740e8197f87c8168e83d64072483d07368bb353))
(br 146
(k 6 8 0x4f9fec5807d62348b830f0e9f98ae185657c0e208048c3aeca3d070e66068bc3ca6d249161073f)
(br 178
(k 6 10 0xbcb4f209590f8121ac231a09612f701252164a63d41f5f705e5a1b849fbf583d0f43cb70899c12c25eee60385f4f0f308f24bc580ec202cbc3fac75a79b42483ac84907839b3f)
(k 7 10 0xa435f293f2c2f7284032f3f3dd0022f70bdca4f3f3cbb30411f3851199867a7e586f0071db46f658fc508485f675cb1f9ccfcd3ccc7c2b40bcf794772c42e386f4104898cb9950c3ee9f986113cfcf2ecc0bccfcd3c75a7a688c4d873383))))
(br 110
(br 90
(br 72
(k 6 9 0x8a7a3bd65925a0f53e8c1d0fb95a388091d98061fdd641fceee6accadc71f73848ed40fa28741d0701e61ff490080f3034f3d33)
(br 162
(k 6 8 0x569ddde2b60c1f31670b2071a41ac4621220d0e8230d640c036b20692016fbdd20c024133)
(k 7 13 0xa11f51b59a8a6497dbbc45508798a901278c91d4b002464b1a05983ba1859c059f9a7d95a4607ab6fee4bddeeda80f305d0984cc31062ce8d143b2c71884ee8ce4fb1184c97d84a342d85e38c776d40781ea13d058481f1a66dea0c47e76a230713d0faa493c02388e2013f709ee201a35fb304c14907404b4712788bfb237ba17db041d01336fb03)))
(br 178
(br 188
(k 6 9 0x2403ece2d0407ea6c04c403804bcc1343cc0e028a2ce2c0104acd485ac5aca08980883811071d509e81ffb5610121fa330bd66cc371e82ba1a905e0e3785c74f)
(br 204
(k 6 9 0x7681e0042c9564661fa309467a0f4fdc332db50f5a62c42a080388b0a7f84f009fd9d4ad458040b1f9a7d797980e3fe0950a234a31f763c28f99e90ac70b699b)
(br 212
(br 91
(k 5 7 0x3759ac44d97b9a36a9e1170c7b8f03f5375ad20a11d1b2f71667eacd1423a9ed2b101)
(k 7 11 0x5211044bd44f0f9845a44f14c580eee008025a4cbb80601c785b167bba279a44f3bc580458808b48f13e2c03b4ac404f45783bba79d286684f9b30beca95a0b3bbaaf87775af0944f03078d3942cda49469854f13cb434ccbb80fe503d24694f3d2f))
(k 5 7 0x7a1eb4804b48198f37ba036069b2f758899824d91e0ff03690249b0ff0131))))
(br 194
(k 7 11 0x23f30c47e6826607f40c4d95b16078c4e2067a00c755e0f7702fb388786c0c0f004f62f743e4190081b252fd0027b1766d21a41dcb02d6f56907f72c3c56ac9c46c0c03234125f650812631fa2116640e07c1fd688becb524f48d618bb5)
(br 162
(br 202
(k 6 7 0x163d0013d4d18412af620255c58a788d3d014b09e160089e527a03bba6b68cb3d58906da07ce1485834187)
(br 46
(br 250
(k 6 9 0x1167a01048b21343a088b3dad1dc27824a4f4fcc2f009990781ab5dcad00ea14b8dd64871f033d69)
(k 7 13 0x123ec11b120dfc457a5b684c1f98708512a4baa4eb406e5f21eb717ac8c4438da647c0cf4025fc0e3a14cc95b5e0487bb91645904127fab1610f434878d332621b850d7c97a9fdca5a33d0dd321687bb8122f76159004093fd012527e6264784fd961e085eac18387dd))
(k 7 10 0xc67c0206c0c83872f709e01c6ad85b417702f5903384365b491623e9e007b2317549d69e81b148c72c870f95b0643d8b484827f660d04279e8a141838723c63ecb0c318f5903dd3f3)))
(k 6 9 0x83234129fd0d97d83d8c8584f1f2fb8f039465256c227a03e371ac38217b8d1090b0c9d1093d01)))))
(br 116
(br 86
(k 7 12 0x1d61ea1013960396939d62452bba489185f913327630cc2b99f5b46c450b7942028e11eb44117eb63412802da12d6af84cd80deb58892099b2f034020682feb6087a3ac411c05b42900a085f47ad9b0b)
(br 90
(br 99
(k 7 11 0x18404d98bf224e2b43c284fdc055ac20ae6afe488397c9e3c409425a3658b48c9c038fd87c960600803ba6187d9c030fc68266e54cd03f3ec098f10fe6a17023cb29412691a964e05cb41ede2d4b42f7759d76a520266758412327d7)
(br 107
(k 6 9 0x9cb52b8b4046d0049c77030b457272540f6fb1381a79c883a91bf883361fc84437e1176540d9c0f648b600cc838352081e3220ba99a6ebe341b867d69baf09)
(k 6 11 0x17b998be351ba55c2260657c36ab83c894603857074f3911047a9767134821e6254dc248c9c024dc489983938827f0f03093320830a61994bb38ad5b2483d5f1a2bc3c0129099b)))
(k 6 11 0x6e0483f66c19cdad9425b0d2bc1e63d04d91bb9ae341e61a01a7fa239b2d1d05e292236556c3a074b43401a8f1a0e5f0778d072fc79361d11c9cf42da41b8be5a1a08a1fa9b8f0bb1)))
(k 6 11 0x6e7a4d86e0e35e3445c6ae48d2b6baf81c365c01d851c0f06984ccb1272c450ac87d1dec2f9fcf40f363616c07a79fcf63407ccc8ef69b1b26c4657072f)))))
(br 58
(br 98
(br 60
(br 91
(k 7 12 0xa122943d6508351f45151381f5478d47e6c2368c37c206c144d9e8547d7c1a42237c20547c36be3f638a841b111ac49691f8a8fa825a10d0f0360b0f43f150f5f06c1b4ff00abe1efe6e0fa3c360923ea3e202d1847051b07dd664f1f69299423d3f7b0710f9701e8799264c543f3496e3ef6271b2d)
(br 73
(br 156
(k 6 10 0xbfc24c370a47ba02e47ac978b590151acd016449133523dbba094351a0ad0b93dd01645648c541b552cddd2310a165f9127)
(br 146
(k 3 4 0x1d0781f367b)
(br 66
(k 7 11 0x2f11d1ee5c0aa6c1cbe7f8d0752ece33506c97b08c9f74249788b7a325802111b0b1421a5a0bc4749b9707c0b4717fb415cf8d02c5ace13b27747c7440d1fb8b412e885402bfbd89c6ef46986c050d169ac5456110f)
(k 6 10 0xf22c27f8fba6d163f1e0e9587b970e8084893839fc6c075fc3f67fa0a8464fba01c9e44b74b85e23a3e24b8bd41b2d0559c15dd45897b34d91ccf63a20d85aef0fb06c14630bbd13))))
(br 85
(k 5 9 0x1a4343c0f001492dc699e6c5b7b9703fb4878dd9c0347e65e20e7f8d1d)
(k 7 12 0x1c7de3c45fb8b17dec2fcd9ed9c910b21f4507c580f050fcd803722b94f1f8287d7defbc1f8a83a01185694727124491fb1500a278fc2cd83815574db3c0fdc9faf83f47118be4e285a46a919fbd84e1692c14a11f9b670149e712388c0ba0cbf600ee88dc4493f150dfbd1fb3b87f1a452f938023f7b910b))))
(br 84
(br 89
(k 5 8 0x370388d1327a92b1611d37a630f31b00e493ecd962f64597)
(br 103
(k 7 11 0x7d076a665149b58af936c713d376633463237128cfc57bc152fa8413d988c630965e6c13470709a2a5081a2a360389a319b8ad1ee87983f1525c1f607dc7f8574b1fb3b8397e3441d19ec4e284bd446273de38a609cdd88431fb0995f436f3156703b3213ac42abe046d937ae38180fbc759938c63d150791)
(k 7 11 0x50c981fdef793cc7fc06de8798d8230f31d146bf2e4c99c079ad9b8963bc1e66e8ffa397063cda49deb66e3f857bd1e8fe71d62f6365ea25d84038d80283b0cbc692e2d96292508497f37151b0f32f1)))
(br 80
(k 7 12 0x2949f61e0182f51b7bd11cc2eb17580797aa2c3cf44916e9fe40f3258fd8375f1244f47dc0948a7bb441b39836478e06e23743da2b358e48070b0161e686045624c825bcd7c0887986e3ee6f3071b27)
(br 64
(k 6 11 0xd64587dec417a83e2ca106c1f8e062940add07fcb6461635878a85a21e387a1e9687fc03cbd77461078fbec87a2f511e38183d0f32d8e50b1ff158fb71284a13743f658e36469b30f9b4f7)
(br 72
(k 7 13 0x910fbd88508283ed6c46a5cf4b4220881e65afea01e5c878e024091fb110f4b4545083efeab666a4473030ddaa0759c710ec40f30ff82455be5c407dfd6edf202d071fb3f9be586340fb2dcf6560504f245303dc71c0fa888b4543cc03c0f7f3d1d06ec73d58cb84e88071d2643fe0f34327)
(k 5 8 0xfb323270464e7e11c324f626491c03d985415712311c0966acca61f719b1d1))))))
(br 110
(br 90
(br 202
(k 6 9 0xdf648509f9828a30907e60a9e5f6048123ea05417be7d741f2e8141ea95be0a4bb77043cc7f2f848af013762a3f63087d3edf2d8d31)
(br 194
(k 6 12 0x7997c46c3eaef155d04688b891b5a060497454c408d0483ceec6c9f1f5778aae811710133e2a63ba04a3f612ef095745d8bb3)
(k 7 13 0x3882a3245e789b34c313e1d57c6cbef64df044430b02a16111b5d710bbb39204b7d8225764117107a1e7823e2079b7c46a4cf968096647a1e782bf6620603e627e60468feb8bfa83220867776574e10dc3d4256b0474a137ab48370f509823a6911bc20e9bcfe97f80f3c13047f48d04b7aee9881803b0a0fa8f897ecc40f743f45d8b1f7)))
(k 7 12 0x31064048f812049f982988a8c3be0133e622340ab64fda8c0f028d84ae80b3498efa38169eb887a46ad83a2f8b0c1e63e2029fc7f5f1268d9d34612ba017442b5640a92487ba0716e203ccf41202a0a8eaf8b580fabf8a84cf9d6015ace53580ebe24f33d06efe122bde6396078717705a28360761df23))
(br 102
(br 178
(br 84
(br 86
(k 6 10 0xd409bb03cc12b606c6a5a0799788129ba856522bb7a1042c26c6d7424a31ff3d01c029141ea41a879824dc4da1290bf526709a1e6093743)
(br 176
(br 68
(k 5 9 0x1f16d0187f89fa16c5ac807dde85baf303eef7740d4dd287999c1d0de8c3e22d134229b1b0983)
(k 7 12 0x219b879859caa081d260743cc126e5203837956b01f66e1e61bba52a114f503a1e61b84a280fb097d2d029491eafbac407d8481f69e61fa910b01e73e088f44d0889c3ebee9f2d00e376b0ff8356d17dc6d5d9043e774a120cdcbe43cd22168beee3d092903ebee910b23))
(k 7 14 0x528dc338a43743e901c448e0c00f76074a01c6e5247d88a5f129fad789187f80948ac8073706e522fb0a67c349f1102d1fb07c57cf741fb36d0344b2864ca404afe85817bd2d5f51425a1e8580e6edff4a0c37a52394237a5a148163e5ee034bc4a1299f2305c5e202d7cd72be0dc7c4fa1ff070502407a30f47c406b08c2523d2d184863d4b5d31)))
(br 68
(br 204
(k 7 11 0xb15ead984598e8482204cf81204cf89811353fa316cc20e8481a859f88d0f305ad9fb8b62df487f63463e2048dd099f01f50f35b02eb254ebb0c1f159b5fb425a408848133e2607d8299f4101cd40f1717d0c9bad3f1b01393350ae3e66184e4c2467148b8173f10b36d2bfe0480f36f30fdde84103879824a67c17ad2d)
(k 7 11 0x5e8c091f125812de4697c149683e1816eea3412b35a0b10f39f5b09b861f10dc224d0f8d18be361203cef452491342406de8b809299f0237a065a4e0364317af0163e26b8dcb4b312a2e25c302e12d75c9f8daf83f170705))
(k 6 11 0x2404b785b82bfe035aca5168a4267cc42c88c05a68171b826213cc2c1211b5e5f091f093d6ad3582ece038d65ff220debc1b5cb5d7c2415bcfc0267cde26058b)))
(br 194
(br 190
(br 84
(k 7 10 0x7e5fd3585e37a2d9f52606c5e7531a4992af8fa1fe68c0b1f25074169a135bcc53328a0b416fe63695c2b270da164b6609a051bbb02cd6bfa134756ea41c8d0f63e6930667c051f124c6d740fd487ec3f6f2f104c1f1ec66a405b3297f)
(br 68
(k 7 12 0x3f8357f0906a0cafb99d14357f4306afe079f01c8d351246a160386b1a1e603cf8fe126640fde2df4d18f887d0260ea6949fd86ab6bb134923500eb5fff744d468f989a07a4ab46b265a01f849f892a357c1ff07b7a0ffada483892018f980693197f1b)
(k 6 10 0x243556b781a8f8b5c407b897b84f3fde00e326f9064c7bc1b368fe135144abfe0ff59a86205ad6f3f012ad0506a5200cf43c352d718b)))
(br 214
(br 84
(k 7 12 0x1284b4a7f91fe49cb20490c09311f4fd4643689b880ff9b03719116a44f6cfe03894e2105ecaf17882c9464fd4271c4db369389894677bdd7ff0f66a2704d7ec3dae8f77a5fba3052bd3fd1bdcbdf2c0b3d8f9f884d9b8983eaebb01f66e0d43cc1d1b7a26cdc0fa2ab9edfc7cc3fbe85b1fe87d8aefe6e8dc7)
(k 7 11 0x430a4258fb093104a678c504242509636b5bc094dc321246ab47f7bc2777814af89411095ffc3e65f20949e5424c67c8d358926f11243c52120533e4fde048d45f67117b86271ad6f63027a25684ba20a01f4abb250246b3ead718b104388d9f88820f9189c77422ab8f98e21384ee3ba1a98c5a168d4247ce7c0538d682601c6c94057b195d))
(br 202
(br 163
(k 6 10 0x252fd0c5f4246a41025aea31fcd4a31acfee98de07c2085f5b79fa2c2b9a8be82bbda07cc0403ff3c04fc190f4980f983ec04640cdc711c4bccaf3f8c99b2625a9)
(br 208
(k 7 12 0x104070ffd48dca41f94858080e018b16c0620806250b7ff104361f1dd1f8ae815c04dc0f80a0e78ae12af84a8a33c044e6f2a0dd5c4ae21233ce26e1265e6da0e2509c43df119e022724cc47ec31db0ba7f06821c407343cccf2c99e3e27049d48d4a4079bbbabb35c41b41d5c99499f5aa822531ef)
(br 217
(k 7 10 0x8afa1c614dc029c4dd5c6b9f83e05cf114c43f189f9805cf188ffa083f15d2510a6e015fc549f881a3e60eae0367e2ae4a1f8c4cd4fd83edfaa91fb0047e311ff410f30a9290731c05a901424dc1ba1cc80f139be680057d43fcb3ba0f8173c3531410051b5d25ef)
(br 226
(k 7 11 0x9437268d72d412843571104c55c315fb15c063fbe8dcff8005fcd4a43f0b07c457268daead80f2b8a91f1037f0dc1f68a138c57e545d0f986efa27d74a1015783002353fc990a6e0508c838f9c2a68942ff6a7e4257b4065f7f77f36ea5042701ea066d711b60c01ddcfedbdaa104a620da1eab6bb71a9570f3)
(k 6 10 0x41b79895572904b07762a52aae257f1092161b8929a572901f64d1b5d5b0de3c3f106f2c3f97f50d71fb0ffb7977b41f02e78c43f91941)))))
(br 226
(br 84
(br 181
(k 6 7 0xf46c0ea647c47f1fc7cc26c1c98dae86ebb1ad7f43e8e98e031bbd1144de94aa096836d2afe8362d410b)
(br 203
(k 7 12 0x1b092522d6b04ab6412fe858ba16b583f51320b3d9a162e9acbe7bc41899b6aecd00e3e611bb07eeda0d26ad8262687ea261fe039889326898cbf814ed8580c4d95410f3025033e8c895e11f51694379302d0418afeb7e87d7f1043f270ce8819375d87d7f355fd1f10fe7ae91ecfc26afe96e3848710307f491b931c4f625499798cd03198d)
(br 137
(k 4 6 0x41082fee4dad2f47cc411b5fdc41bba5)
(br 225
(k 6 9 0x2d0580583c9a643fc980793a34c97cf780e42806256d3705603a6de8f9ab4178bdbf87980b4502d7c5d7f09)
(k 7 12 0x820b8d114fe1feb64c95410905ad606858454980c1c1b3597cf78b6410ff4620bd99b26d71a319fc3dbf9f834246d3590c1b55c6d6ffe90d47cc6d0fbbd0344d06aba356c6d2b8936d4695fa4168213e525d1d24d0c931b7f0f337)))))
(br 68
(br 89
(k 6 8 0x2090614879ab67c46d79263547ec539e20e6a0063fa3e605be8410f3ad4915c35bb07d81f62346fa252bfa458ae528228c340fb11bd09)
(k 7 11 0x7e5b1deb61e60277f350eed86bae1205b57930de14fa6a09906ae6fd2b49bae1216fa457ef3bc7fd0e8c0e8d47e122d879849070fa9e624c699c2c0d4a4fc491ab19deb61e67ee2b43cc1218d7c4275703f7823d3463e202494670f9a4e7c93ad1275a088221f206e2038133e01c440c9c7561826129ed049b0601c95c4a1ad191b))
(br 116
(k 7 11 0x1044a1246d681e879f290c148b47a6e0f43c525ee13a207a323fbde0340d676b094d72f90524f2a133e10546095ff0c812849391b5ba251825095ff236b5bcfce12ff8410f16d691a6719dac493788921e29099f63)
(k 6 9 0x5f656b780a4bee7fbcdf9603a7d961a8f886e811a96c5b89a206a02d059cfd7fdbc16cf93f960366ede21a968be070b3fef27))))
(br 181
(br 153
(k 5 6 0x95095c8de017b0c5761047c55c3c1d51893191b5d)
(br 101
(k 3 5 0x114032e5d2054137)
(br 49
(k 6 9 0x3d5fd0fe63c020fe7bcbd3dae9de129ed75247b01190566e865da940c00c1953aa068763dc050ce68ba2e83e73c012e8c8491b1ba349a0d3f3f141)
(k 7 11 0x11e2e80ef4830367e7e282120199a3f1414905f415ff14232fe20207c5747103c641fefc8348b2e8fff6d281e0fb05d1b3f166afaff8ed18a0aa4a1197f161bfe83e6ed0335faed830828a1d4fc59abebfe21e185f218a0aa45d197f17f9))))
(br 163
(k 6 10 0x4ad74a9ad0418afd680bad025fddae3f9a803319fdd322c12a4c6c5aba128ff27a620ab5bfb49319ef6821fc5ec642c83fc04e23198819b8709f887cc144a931b60ff1903a9)
(br 208
(k 7 10 0x284013f5058059f97404fc43880e68957d032039a0635332019bab99e3ea0c6504508d8623e4a120047e20cc983306821c76d061c60e4c371f3570719301cd0f30032b1f30627157065076c678c50754128cbe83271cdef)
(br 91
(br 235
(k 6 11 0x1fc8c9f88373fcd187b6839308a1915e4ca4fec25bb07f2321fcc7b8013f0fe464fc42faac85c809773c33072602867350424858923f2924d756c3f98f)
(k 7 10 0x1146bc9ab8d47f0647c57257372543f91b8d4fc1d564043e17dec173c93314105f5d1b0f928de01808e238c58e202bee18ab416a08f632209880a2cff40b0d86e25a91fcd412af86adf219ef13f24e0509cc7445f50809f8fa1fc97cfc43e63fc981f6452fd184dbd0fe46193412d5d7f9))
(k 6 9 0x372573415cd4340566ccdc84a32428fe52a3ac7b87e7e21fc1735041be686aae67b5d2a83261fcdc570700fb1e8d8d64fa437082360e35290e35a028c504251999ef)))))))))
(br 162
(br 180
(k 7 12 0x2ce5403070983687d9b8861b0684395995f01a4a849b92a318d0d72b32fe070629f661818cfbd401f78674904c25bc671f84c04fd4fc40123e32afe33841310937174850198c681c7cc61c1a94c303176da41cf20c065fe3393)
(br 188
(k 6 11 0x98c40607f71a4d6752e794a7ea1880c26b3a94038ea3c0105824de3df3cfc4310180712cdcd73e4c20cd4fc62032ff01b80d2b69fd5da1b4d42f94b26e784a1a97c857358d3133)
(br 84
(k 7 13 0x166a10499f7573061b86ec7b3016dbba0b5b4fd4933f88bb6ddd0ff0d44aa083e2dbba5c9b6ce0e94dd1b45db6ee87f8ff21bac8059fcafba6ff6d02e4c3ff3ca127999c1233e7895413686e67570d412671f3dd0dc5287983d9c1ae80db77bb4a2607c694d96eaee786ddd2e9ba5dcf59234372ff0dc0e6cee96574c40cc7ad)
(k 5 9 0xa4d4823f2d87983743095696613075dd5695ab201cb4074fbc35d0331))))
(br 202
(br 90
(br 56
(k 6 11 0x5071fb0d286640ae0e3f61b229e60b7a63f6b32f81eff1a1a9dc295bef00a620148837018d06fbdac124c43c3535cbe62520281d7ff07d56c7c4051b5d09)
(br 156
(k 6 8 0x29d74a2f707e817d9497b814046681c912f7ed0920107056f06a0f1612fb425038288d518b4373e28b035d)
(k 7 11 0x3240a5eeef0042f951848490757c68133ee70eeae80297b9481e6dd2d1a66b8d0b47a350f3c103c0f1f0170f2f7056f1c24cc78c89671a2580c0a1e6095d3100a0497d80a4fde64b349fd1f01613da4687f0f09056f0df225cfe8f83e4b37b8bed3fb920dc5f612f3dbdc5ee3ecda502808093b5be40da69daafba164067f64409055d3f)))
(br 190
(k 6 11 0x52de02ae9f85d5b7118802a7f5bcba7e314fb6f90de5d3f114c57fc54989c43f12cc412d4b8cfe8087f930a41e63f848fd863a6a19f)
(br 163
(k 6 10 0x89c35930d60d848625ee27aa7db7c8126b02f26533e134c4e2020a4fb8027e2c712a4c7c07d85bb4ba768282505058de7dc77b7abb431053f319)
(k 7 10 0x1fc1aab935144a3e0363593290533fa5a2285e68255f0a44efe0a10b9a6e1692a16a6e6ab83d2f10f5747e60a6695c6e050904d1f168326e5fa5d0640b8da589417bcbe400e78015f7100e62037cf099f9f7050254510409255f0296f9ef07710074b9fdcf06a071fb00e359fd3311fa5))))
(br 174
(k 5 9 0x142dee200b8cf0846f41a96dd97e86e2f1044b43f0ba501)
(br 182
(k 7 11 0x11602c7c45a4e0698449090dc5b826217dc133e2a7841603ccdc0f32f10f4b6f43857dcb6ecbf4007377d3a8c97d8c42d9fa50103ccbe23519c9d3e3549c329f384c402ea47f671fcdc0419388f7bc7c68c590dc6411711b255c201e543cc350b2d5d)
(k 7 12 0x4acf1906eba1b564e21bdd745ef074a0260e7c413e8ba1616a0c620127c9c4a6e320581641064de141920b38034201bbb3f024bef3ea501189c20b5d93cf13019935904a62bfe2c97fd3e29fe0c84e31c700462b25fa2b80f3e8b0c4273f6fed04eae3864cae1215c0dab83c788443cc0717fc267f65b0b5d91)))))))
(br 116
(br 86
(k 6 12 0x18c028fb85f9102414cd36008fe12463595e121ea105a4b5d0af7c13a6c9baf525ae85d9b2d01610d0cc8a3703d2e375f3fa18a10d2188e1351ad2ea290f0b)
(br 90
(br 105
(k 6 9 0x28c2b0f0fa9e60957024dc250bc55c1788295c8a2e37af254308692a5c6ebe3e9ac1bb5b3802350f3037a301097f)
(br 99
(k 7 12 0x3dc402106045e252234123fb1844fbe5228c3e4b291b8b4040f3048acad7d136275707f6beb263701bfb9501e1e604b582b04e5ade7c0f0482dbd14b0ef9462f1184b45f0e9854252031e203cc121fd332843a2988d840c0705a4b3311d7866fa4e0095a018d1059c29078bac213360a02a44931f49c8c579f48caf9133d7)
(k 7 11 0xa12911a533e2d9915f3622867030131b375ec20520e25cb53ce44ce1a829df00838798be40a54dc249c1b8487bb8032fb0280a951584e5a0216a8c696b5d05a3fe01ca5841583b583f96101dae3c6441ff3788926b0f1ad7451ae89a5a9e60ac3f91680b585ac31e2ce1fc148fd8b4035ec205a03327f6b8d03c46ae80a6e07fc9bb3379ffaf091d)))
(k 7 12 0x15c0d2d19d4a7ea8e35942c20917881a53238587e81b86c6886cf0fb383a61099b009374d9f880f3274da4811d1938690c0387981e61a3d024b4772c509180b1d4710d4201a5a0b0af3f52d37aee9180d2d05a38e818162d239381d3d05e20b497700f35d1d0d9b69)))
(k 6 11 0x3d8f63d8cae8041ec0411bd89d36ba36c20b8ba3080af8ae0e008ba1e26cfe075d6102e0e4e3630b5c11afdc81e0434070780209d5c1e5ddc2377b242b010dc611b5d43)))))
(br 202
(br 90
(br 104
(k 5 9 0x9e0a07a843f9489ace5359fb8861e63d0dc372f9091571)
(br 102
(k 7 11 0x5d134230106c5cbe51a07eac424078798020e03c2d071ff9ff01b9f5170ba1e60b3500c682f71f99ad183669ac42c0517d80ade1e5d093f02dc9008d8d4a10b90c033200b58e607efeee5f370ba7e361e4a4ba6a133e0090b25024dd7c0bdc046c4b2088d2f9030f2164a0947c2f92357350771)
(k 5 8 0x14250808616781e9e0a1040d621eacc3cc232bac9)))
(br 162
(k 7 11 0x3e03c2c7f43313f043b1618f23fd1e4fcc61b14f0507905492090cc410c3e463d607a4149312f7017300da7e58de7e0b7e0fd645f104be420e9ace34c50e2986a4b26e7804d8b6835572691988f81b81d4c073101c376f93caef3db47f07fc1cd425410515)
(br 74
(br 110
(k 5 7 0x48325d9f1ac2d468588a126213c9ee0a5d1e5423582454c72c610f20b3115df)
(br 102
(br 180
(k 7 12 0x643c9789749e23f9f9e7cf8439f61864fc7f2f8fe6a0b8d41cc4148fcc5d3f71f121429171b0d47c712985f1a81e951a63d60d4fa0e7f2fcf8cf1723614664caf03236fe0b976320e962645e5e208ae85f07dae97d81b5f2e8ddff42c87d7c1f076f325)
(br 68
(k 5 7 0xa724f0c4d17c8931fb59aa6361c25893eb597191)
(br 208
(k 6 7 0x37cb8802db43f4becc4cf18ebee20ff2732639a678250382e3cc41b5150437059286d074b711f)
(k 7 15 0x93c3c91381637a709c1384a6cf94c0dca76c9a2ffc5b88d61b0fcd44d4686a0e1a813cf8c9c4a60d424f2dfa5e134c644a98d93290246a04ba831a7932d06b1a0947d9a126e07cc4932352c4b29e5013a246988881f1c43ed1435074d0b2fd))))
(k 3 4 0x139750c2731)))
(k 7 12 0x18416ff2c412e8057e7e0251eabe015286e5907c45f2321864ae2be1b404b219075d17c1b250fabfe36d28da010ff01cc55c0cb6a091a1c6d0ee2945ed9b5040da0f1a5fa963e0da642f907d9b8826d94aa91f1255f26436c9896942d658fceb6f2f070515))))
(br 190
(br 98
(br 84
(k 5 8 0x940bd6642d1403a280ec206114b487163ac460a2d00391f5b8858a832278657c8d7f7b)
(k 7 13 0xa8f16406150780e31d881b070301d62dd17c5b1f10f918a8585b308d83c0737ba78171e0ffe081f98fe9338e5a097943e2c2fb9682c563edc406e842d169ee22a8402cbd446e2050f0bc45a00abf2e1f161f870afb8b3d60d879d616460571150a60a1f7b6f))
(k 7 12 0x4c7dbc11ef20e32ba0bb328a4caf9861a82db49a0e622b621fe4c3f4f9380e2ff04c252ff270b6160f0350fd032cc9ae8c83f32ff2edc21103f42d75c43f89a2b3fc839384a7f03828263e1341c14bf80b2f707010252f95f1728990d8089a3fb35075d1917c01134566a0ee246078543e02a360b03de81e153fb02a3607bb71bf63))
(br 214
(br 46
(k 6 13 0x8d17f9cf7c21904628b06e4bbe094bc3141afb155faff82b5a1880823188043d9a8f6023e2abf53031569a5165d050058f52f701159b)
(br 34
(k 7 16 0x7aad05ade27092181e270fe8c5240bc141ebe071edff7d163880f1f8b5310431059b47a8f60c8629fe0cbdd38314f82cdd880a430ab9812b8c584f70980e9f973653bf27c460fca9cc1459fea7f240aa98f93dc0a9ed4c13c902b7aa8712309f71232fb0e2471610c3fa9f23270266abf9b63)
(br 10
(br 98
(k 7 11 0x4a11a289f42648143cc9028a6c902b78045421b48cb092da79960387f8980e038fbb3c0fc316f045b6184d8d3dc0f618075b4f0544dbc2307f8260a03363047d1e4d8ea320a02b7850ba9142a3253017b)
(k 6 11 0x218166da4e6020954a62105ec641ecc85e523789c36af9284898f62fb1bf9431111870eba1edb42202a603e62f7310c5a4166c557e5f8de5d0090e13dd33c26019b1563))
(br 90
(k 6 11 0x5d27f8bdc5f26a1294c2523a9394272ea180664e50320e6a018d13602aa324b215190fb85f646e604c141571bf)
(k 7 12 0xf826190f97b8aa984a9b2b54656906651a039ab463d896347f992ff1c54c0f48dc62c541f38dfb483e27eb0c641f1fc67d5468cd3a6ce76216f364f0cb489e7ea015a4193f5c90a60f8b08ca553151f193169ee098321f9f04c098d827327fa5ee50a2d3626542324f7b690155)))))
(br 46
(br 162
(k 7 11 0x91e93c2610c7fa265fe4b87d41200e92a169590bdc4f747909ddc0bc525a50cc4040fcdba86627e018c72f7010146202c585eeba2c87c02aca94bdc053ec011a20a01804aff919f989f980a31692ff15)
(br 146
(k 7 13 0x7951a34f40de8c12a5af3503f5e02af8d80731dd2940daf8020507592ff0c50e1f0126e0a0dc157d41b8280a031ea01c0d5a0f8440a02688c5a4024dc0e0a7e65fe38ab50fbb9e2281d5f60f4290784af81c00cf412be07692ff2315099610ae583d308557c033083d03152ff05bf)
(k 6 12 0x1f77c1faacb9afc2189c04c42739827412180d5a75ab47f4019e989a3161e47fc18bf90daf7c541f0432fb8b71bf2ff)))
(br 34
(br 226
(k 7 13 0x861bb0c9a7f152705b162f81f7d7ee23a4064316d245415df0fe2a7e620f5ca430485404e58fc4cc66c118a864079198a9801eb606770fb9427fa5fe508261e07a840c078fbc597a8a12143c0f12c580d640f00ddc548dc43074764136fc95514203afe2c1640c325fe0d9ac09e11a63e26f17d85918ab8b240b53fc0c1a652fe6a43232763)
(br 162
(k 7 10 0x143620dc5e8dcfd90f9ca09508970304af20a6086e0a3e92620deb2265bf3f2c3f7e0d54d9ed130d9e13f639fa20a018fe0a27f84c0d5ff3c16c4c4541384f3f9e5089c3f2034f8d415091363)
(k 7 9 0x9c62678fe32099bc350598a7f99e06e5f79232f62a1ecde3e07e197b7fc90bfd16e2aa18e3222b8aa8068b13b18fb802ac57d557e06c141f606eb20ba2310629fe7b17c2f90247cd266e0b9e115a23e31a71553)))
(br 90
(k 7 10 0x70b2d80e05c9c7e993325fcb8157113b257ec0781b24022e8715d35078a82b7e054bec130c80b25ce8c235fb240f2de876536026023224f34a102e4c8dc4546c15054ba3209a6a464ec92d)
(k 7 13 0x43146164e138e2b6138c50418af81cbfd162abf01690c16d21331019b0320cc7a84688c6574bdc554c231b80f5b03e8e2c16c2c1e9f15c7c43603c7c40b1ac3d7dcbfc8c540f17f88c2ff02c1bd12f5d9638183f52301856c74f0367fa2606c15372f108c06150b71142c7033d8232f715190121c7b297447e413bfb0a10103d9c955)))))))))))))

set_option maxHeartbeats 0 in
theorem closed4 : ClosedState (140 - 5) 279 (0x10040004100080000000000000000000000000000, 0x413002492010000000000000000000000000000) :=
  (br 143
(br 161
(k 7 11 0x9e38893389cc80cf9d250cee0507eee16a1e2809b0dcc49382130819215518eb38a06104cd23a8df998bfd531456a0c77777f8e099fc54a66dddc88832a8826221fddcdd81fb2e691cceac3c615c882310502f311b90f25)
(br 169
(k 6 11 0xab161391b189560b4244c18c8d743f0b02c05bacda481676024ab235d1d3101676248944f6230816c749111b4314c1ca1d1244e2a983b03224ca3236423c86c27132d2f)
(br 149
(k 7 12 0x672f2ac061074c1097ca55458a1a6ae411d57272ab2610d7eae4133710b92e40d54e46c3c1558443b13903989a7130ae86752498cd8862f086fc751485f15f521084fc2b878a40697aac874d5418484bc6113090aa433a9c8612107dc8d8433b3125)
(br 173
(br 105
(k 6 12 0x738822620ba96a335f9ce75492e4b9104c5d4199fb8929d81602c92d2023b0667e63b5256ad1214f4a2f7391e29395634a98179fe2806aae21e1125e25d311d)
(k 7 9 0x3145ea21d558a422adc871210aa43723cba87984e129f572752f11c46aad0940c84440313836792e44e6cb43b0e422ee5685f2237e00d5aa6124b4ad1171c50bd32ab1dee43886cbd561e6149dce2329783b71ab2d550f))
(k 6 9 0xddd0441e5082ea92156e24a018c7492f5584a2097aac3cdd43bdd8943f01896f41e7721faac82256155)))))
(br 151
(br 119
(br 173
(br 177
(k 7 13 0x8af2638fecc544bc9387f60c58476561a14afe386310ec7e3d1c0fe284f120fcc43f8b1c911f12707c0f15128e0bc135f50bc7c4031fc513c14c397985227bca2c49084aab4e628148f89882e2fc527077ae810d245020ec84be3ccc0565)
(k 7 11 0x17309cbc8dc0897a69720887d48d221dc447761db0475ee31a3d134b7656168f2814d4500facfdc7eb6c9167f86b087e21810f20d616d0440343f48605349481039c50953c610bb2bc835b440b0808d3b0f14464488d8c9c3188584343b652b03))
(br 194
(br 165
(k 6 11 0x41042ca328a41f4490cd8633102f2da90f9ae7148f9084f6249c4c1104c8effa651492843ae647155e12984346e808a2b2716503)
(k 7 10 0xe66c4a3e60c27336076521a1d8434e1f0b17a722494c492b6821e266ce444cd8891f903410e7651c9080f31f3315e512524b762bca716b2b682505d7dc87d8f2102c5108086d396389af02c0b05a42f2da104b5726e4d6545))
(br 180
(k 7 10 0xca3290b15e572209124e10a266c1ccd8c2a91c818c50d05a2495b40424b8a1a07683366292c4ddd781f9210858a16234392390e2868c2278fd2410a7bcc4861c5810629093bc97a5844d79382f1e6f754896d25055b3791782fc544938629082de584af0bc4289793b4b17)
(br 159
(k 6 9 0x4ddd81116b687d8acb91363b89af226052c411731e9547089b9472055e3e72021652d6d116218f1f01610b296a06544c31c484b49224aa295940a7877b90844c213d650345)
(br 103
(br 208
(k 6 10 0x106e5aa2383ec611722407c9504843bc4d9586bdb46b04a42f204d3dc3e6b74f9889133fb454087961174b)
(k 7 12 0xb8820a62522244218913796d26a285a493b8eef28d0da5e63b01351408c7a75e0fc5dca42f545fcc09a89f8bca2c8a58d51e41f69b7200ce40d0c81a3e1301928b98915e264d914507d8c22d176d03b6baf1e502af890fec1d08b122288b8b1e434e4085c4a6614584611700c51134565914b2fd))
(k 7 11 0x1eb6987720fec1a7a8195065796d1540e88a42021080d4594ac2e262280fede515b45c2a87f8656d452b4700cca44d783504b11f8033328b1847d70f28b2b12550451310808451351654b))))))
(br 125
(br 162
(br 98
(k 7 13 0x6c4ee41409ac9bed440504a1b52472255902a7808ec398085e6f6189e02b206c047d451c512d84a339c809460044cb5941d96cc82d96dc8dda8520578e06021d5f47c05ae5f41402b68b479b9991d43bb91b21)
(br 104
(k 6 9 0x1f828ec098da03d1051d8d2cf172362602422e4caaf1300242398947313a909026830f8086904c952664cada06d641b1f0351)
(k 7 11 0x660264eee348d2be6378a4bc808b1054581c9afbde4ee0363fb4a34ad85809080a404856c1c80c3602ee0953d8461095113c263f025733ca788b21090132109835100a233900b3e3e968b61d2e486a44c11da82b2109842a2b20503016505a12013b)))
(br 167
(br 98
(k 6 9 0xa205ad8ae562c8b7729a1d9cc170512b031dba94b28061dab80b0c8fcb683b1e4863dc131f3b9032056d1700a0636909ce5ea148862d86640b80ed4028b90972173b1b)
(br 114
(k 7 11 0x3c85b5161730175bbf05c3a7604822051b55c0584a455b88032b51145e41b029e83901ba8145c269c9ac3a3b1e9577e11444a2c2023983f2da358898405172281cba888c31ee06c44c23e617b90921)
(br 104
(k 6 8 0x511b486d02f580a6965a48e25101210cb49048260faa8809086d1f1351c55808ea1246d3321d8db02818240517211b)
(k 7 11 0x84040e404856c2c23852935ec2558d20c924124613d74368e46404cc85e4765c800f3a8dcc442e1e4cc571782d723cc0a681f1091d5cad3c36b98da161588eaf7052433f2ea5f320a4470293d3e02a490978661b4148e034911c05cc2da78425b010bafc5))))
(br 182
(br 97
(br 129
(k 5 7 0x119cae4cec908ee61c52402465639afc01c513)
(br 123
(k 6 10 0x5aa2ab02d5113211d916511d40a45884a2b29200794058b13042b571048218b5123551541c55d94aaa22887151a74390df813570581428a48a2024607c050e7921c5)
(k 7 10 0x125647aaa0ae3d5b0e41651797d15e282db9879510b679510097b8b76b8a8e4e1c55c2889bc813bb042a34e2ec4e7c4a898a25ab628bcbe83ee3c58758bc91d9c41448ca428f490851292d012b65)))
(k 7 10 0xb52306c5b0b1e4d25101471d8132482413b523001136d0bc449e8f8a2fcacc5130197d130aa3f2563e8fabe605eea2252af3202f140acb6a5553c1ead8262e44d6432422b9db2a28f20f4ac43879baaab1404a88ed8a4e192dd6390808da121b4dc872b03d2101112f3046ae0452101112b75651d))
(br 157
(br 114
(k 6 10 0x109544dc43bafc5c0b5f44c16beab85a9a1204e2d5544173b02eb22bc885a390434eae46185caef076d43f4830b5662c0bcc445b52170dc2d4d19211301)
(k 7 11 0x8416020481923022268e038a0fc8ac0248f14e6275e0b8021608c449a2b8b82151010a4ee7309c515c08908085efc108fcb949a08d5c5cafd9644e2d566404216028e15306ae182423329a8c380dce4860c755947c502e3959554f))
(k 7 11 0xf23b82da51c04024b204d49c82e0913470d20209235127c2c9ca7816022b8c259176a4e4cc1dee424ae02c04e48c847621c392b9dc16434e15e1c570b82801570e61201392133032262448b0897c83376260200277b913092302226028493f751888b8d20ba884c241f49a6daedb4fdc2226020bb6e3d394f47c5)))))
(br 129
(br 167
(br 103
(k 7 11 0x5b8db3aaa4bd416700d143ce7b96e9ea117544529bd6d21244f205e36f7adab6449acf24485e36eda229e444b688917ade912228a79eb2107e4794b0d8f23f6762e0847ab7450ec7ab70f8b38ce0fdd12da44a2cfc97267195b47c73dc471f8d6bf210fcec1ac7ce7ec6bd53d05e2db6e5e669adc5c5b8101)
(br 180
(br 161
(k 6 8 0x892383fbf5a91a2597e28595323c4ad9125f98a36a4c4978912ba760fc9768e5fb297e278fd2c0d1b3321)
(k 7 10 0x2dde8b70277a2462bc8c579bb315b56c39999128223e290a7821c5208331f71907cf9c19c1853ce1d60c8923410cc3ee33761cd8a41062e654dd9e4cca444a99520f9dd9e4cc3f5b5246280c32f2108663e26297ed662bcde8f292da5ea059c233bccce61843eb6e522487ccd21921bb01))
(br 110
(br 77
(k 7 10 0x1362940cb9412312cd54712fa5bf4225b48c1f412584f0f513f54462085c1f4fc103f36623e9471f30da465a88411eadfe818a513043aa9e1701a388819368f83e0fa886504010bb51b510a7a3831790333)
(k 7 11 0x102650a2110beac7a4d8115147b7610ca330303d4663e0f545128e423c88e22144bcf266b69e239126519818b81fef26cc5231523e60e44c451c9cc53287a3cd5b14cd6c41846d3ba238d23e9e00c8dc4dd198396d23192101))
(k 7 12 0x2040300fac5c3d08eca1f955b087104544bf14c1117a47e559ec4a78793d4081f71bf0103e966a87d1c11625d2bfe62888cc793b034920403f23e6d18e3fdff556821c5ff55606921a77452b38e5c46dba882396d19010b77ed30322654a091244ba8aca744b681a4889bd1052414486fc31dbc4a28925608a2639b7bb012923))))
(br 179
(br 177
(k 6 10 0x33efc2d864c23e27d3d40902224fc840b02edd14d71cc167ac29e02d847e0599466324dc088979015b6dc04029380d053b17)
(br 162
(k 7 11 0xfe26e41fc497a861030a2c29e017300a9e04807bc01048e69ec20153c65093f211b401670b16c3ad4dd9524482cfc02dd8fc2f5b0fb3f2c27a9e2ec7961210908b3f222af887345bd1cc5376036e02d6ab627a34893f2181)
(k 6 10 0x15b46d01084246d2ec26dc75028b80598c0b7f37d02301731124f9118085b68985b1e9b80b6d23414506d5ddb867413d271b59202df405413d6103)))
(br 161
(br 157
(k 7 9 0xbf0fc5f36d89225043b44afd2c41b6841b6a3ba88e3c98fa47d098883b08a3bac4968ca870c70e82130c57e18bc82761b687e6251dcc0eab2034731c489611e25d4ec3f0c89e03410da2f30fcac84f08af98a9e53f8347210b)
(k 6 9 0xfcba82f496b99f7e084fc3f223884346569590511d1208625d40eb763e62a6ec451c495499b99120c56431bb470fce61d5241a2fc5330527))
(br 113
(k 6 9 0xa911031164605eb9d25f998b6160682031a53307dd3e40d2c5d8fcafc115f9687d117315222b639c589802d491376820167f5226228161f746d482105bb039b)
(k 7 11 0xda0a960647ccba04514324103eb6f78651405cc4dd596898c79212c461f7630ed7e893713c015bc4024efee138fac2ea08889110145731ba197d07984f049f88224f04ee8fbaacca5a32444761dd584b19652103)))))
(br 157
(br 113
(k 6 10 0xb1401891125e3fb03b908c87ec04bcdcc448fc82f3224bc9fa4387d7cc7e411af9bef7823210bc7f61f31f93a5f5855cbf019ef775fa481fef2e4772f3192137)
(br 161
(k 7 10 0x74a093e89470753fbe9571b54616354bcc7309b6bb855570b20622c4289dd0589874c485912e68edaf211606822884e3b046257cc896147029a97d2449fa6175570668e04544641189732f)
(k 7 10 0x17989888e6049041d97a81916294721049757301de9baa4908888e36818db72368bc45e42f308e3f2abbd1ad2424979841d5750242ac5de8ab1f49212301f6d490b6125093de156ac12524387f6c25791ddb77236ca77d179852ea9224bc806ee226d83f2ab75173b67d0bcc7f63e97baa49b67d776157)))
(br 162
(k 4 7 0x5ac244908349f6e65481732544a81232b)
(br 167
(k 7 11 0x302b680a79338030b02b68922ac529246608ec3bdd0f9ab95b083b6b048979829d375c549110231f3369d525841dba9e4108352584ac03354dae6019832f99b5d714145cbc2787397c8bcc7cc2fd178bcdd4bc4095d5708d2f3575b0190db92085e104359c56ffa14e82ce2b234c2ae1fa07d4ae17110e2ae6641ab2181)
(br 182
(br 97
(br 173
(k 7 9 0x1d4da27cba5743ebbcdb44c05bf1d475493297e7727fcde2927607db43bb901f21449fdbaf49586d77168825565843177e1c76cfa2d230a2aa288b4538a925e21e7cc9f21071513d227cdf4cc230581)
(k 6 10 0x6a9d4b4138b72f3b9102bf2d75154a55cc7ca04169799b5dc8e54ac16654ac19ae69db42b2eafc9209cacec0eee564824721751b433e48554916b680858796d0517))
(k 4 7 0x1a414bb9583152564268e6317))
(k 6 10 0x16833c5490c230baa4b68c2824a836a4b0ab9594e4a81361b94711c248c5612496a3ba83147055921c820bc5a1f1c5318ba62a4908283e97e28754973473317))))))))
(br 149
(br 167
(br 116
(br 92
(k 7 11 0x8aaffd3432483607e868579c868c289778d82978806ec4c602bf8a4c4892079b09e4348fb015fc50ca4258c804125a87e4ae4743371c36202949b11b00435840a5a52402d62d80523f39c2cefe217a9f847ef1a6ce0f3b569430b)
(br 97
(k 7 10 0x8c530041a8e6318cbf43f462918afc54701b8ba23189e8e1fab207e01051aa8e00d8949cd3c62949cc238f2c40434389187c3891f58291f0fd63330663e9339814124794ce79502d9db4631cc634ff27aa8d68520b439b)
(br 87
(k 7 10 0x18a5ff08c2c2c7151c0b2988f456405e294cc603400e2a2415651c3f4dd0c64605b317255b5a04872a8f360bc3f457c482843ab0da1a3aa1c98cb2398e2415740298aa61fcd98e24658fe25568652006c4433f0b08f6223804f419497333)
(k 6 9 0xfd0c23f5ac805d8d398c8e1fa3699819ab8f80aa60bc7c178fa5956d504a39660aea1af2c12e1671729e5c82db40b43139b))))
(br 111
(br 82
(br 179
(k 7 12 0x2f0f184517917a0d6f28b28795d28c7a6151732dc052f309e6253c731cc343f611e43fe5c8b96e83120781405ad2dd06fe7c1f52f43ea1f6579ffcbf4f723c5dac02de85de4c2021eadc0d3b0c3625d9eb985f7e121bd46b1bd1f883bd16a8f43c411040db9eb2e54cbc016c4e19ba307736a2f226c0b623d6155)
(br 75
(k 5 7 0x38489af358e25ba58d62e612b0322a87f81266a26b23489b7412f)
(br 114
(k 6 10 0x44c4f0ec34645cdf89217320b9af4900476c36a16e93734646adc02096b3d0e35e3c8b8173b612b0347930a8805190b998ce130248c0c93d36f2eb72412f)
(k 7 12 0x4c137104c645f848f88e5f111cbd423bb16e7a309587a8ced417278894f0ec5dd411ece0dda5897aaeed42307cd23b0caf98b73d1587ad684fbd3084a8803d9e27e21f3b95b9e8c256016b4125e82064dce61e56b725135cc86b1757984ac4b076ea74afc775a09512e504d65e0693c79136f2166b991135e358b984accb37896826b2f7f98ff))))
(br 100
(k 6 10 0xc809e5cc3d17856f6921b886410510cac1a02ee45692760e76a0a27cd892c643067ce32e6ee5e4249f97ad839bc8e7627224978e67a07682aeb92b61)
(br 76
(k 7 10 0x5eaa048e6ea0fb38e6a701898aaf6922a8ac4dde937c2af3d1c270f583f1e11f9555f978785e1787ec5c4ddfa36bc7e2b60f42b4ff03e67a32e61181e034d97f85947488fc9de090f555612c43f632a4824b50f65e0f51bd987b19b1553b)
(br 58
(k 6 9 0x1eac56cc217584fc49630035d63731bdde37813a27b4dd7c801591843d5737630a3c461efa3550cc309cc699d222180d197b034866eca4c9de56b1553b)
(k 7 10 0x6f154fcc61ce6456399c8083d27b8280400aabda48710250416aa5f9f87ac61e28c168f3f318d6430a667964d9fdf8821bc3ee5556c2a828aae203d1963735d0ac7a02c228d240e41465ec09219b8a411dbc0add69012de7f7e2dc054fb6901653916f00aa619b1553b)))))
(br 91
(br 109
(k 7 9 0x1498a86e127d41b722e54ca7130e572e3320a70c5caa8a38a9e62829c2170f2fc0ec7e516accbc5437517c5da6289e434e184a43c170a2534e710d22c2790aad16e208555bc5b87884b1e15179d5)
(br 95
(k 4 6 0x1add4716f92069c6e389cdc2610f)
(br 179
(k 7 16 0xea5f1cf91cd7ea203ecba44deb9afcbf815b0763cdedc9aa659a4521f602bc8b80290bcf0aa8388dca638879dc977c26a8b8217103d4a43ece132835ac5b2888a42f2aabf44b78552100a2eb6010dd7601154c21badbcec8136d3d8866f4e2185c26eb6217639bceaec8da3ceab89125c9b843370f575ab)
(k 7 12 0x6139b2bc8c50bd3868d5790dc1ecb1e79dc4791543dd6ac35b88b947be8ac4d6ea15452197122421a29ac7c489065fdee5d5be4892a9124310d12448b88a11e289ba9498a7387d55c444ad8ec057c40be286a878baaafd1243a700200affe943590de956b6e68913cbdb90421f62dca8145c3f10a62cbd21e1557999))))
(br 126
(br 100
(k 7 12 0x3ab98bc45217a28925181ea56abb71e82b0d18b3f2db068aca4bc390145eeaaf9a7a82f1af2f88c817b72494bc90847451b432d30b87223ae95ce624ce65e7fa4991caf1e2ea662998d6a0bd187a1097e285e820a955b00c8e0fae44b2f12b221f2b571b4910f95c987a410561)
(br 94
(br 109
(k 6 9 0x58cf8bac5812c85e4eb5f205266eba20a1480d5601b4852aa36449b3ef4590b88c268b543c1f5707c2dbac7f87975069c8aa52427b51)
(k 7 11 0x2d9565b245aa7a04202b61f6156e2015b0a4ad849926563de4cac485e5549947f8a40c83d4bc461d30145ce429f4c640517204c32b1a0152a15b4c3d63dd26028bc883921670d01461e71c40a2daec887b396743))
(br 98
(br 76
(k 7 10 0x3a5d4b7d32dfbc5e230bbca4194ff11c613fba8c0dcc2c89633223087cc61e90961e61951f7b034b1790f3323c834bc1f2b8ff0dc3e6068bcc3d20687d833c2721e4c2723c83ccc2561c2eaffed32f2921)
(k 7 12 0x2f503dd48b8829992082848d195a64043bc0dc403cd6c3edbc1bad98406d4006d6e40f410bd14229796a560f28a3cdccc8de5e308c23e012b7f98ff0028a20978025652064b9913469dc4412283f15b1e87d8bdbc5897897c4f26101392106dca9d62cde3e1225ea73030320ff0321710842b6101ab))
(br 110
(k 6 8 0x22e82ba301ef1061901ab066420a46739a3010e2425b00a886818c0eadc4711c4561ea388ac7e54584a35a80207d404e31fb5626c0c6147513d)
(k 7 12 0x5c213f51791162915d5814210fc1f932bd5b88ab3f0a42b219307c92aea22d856de2159487a4202c207ee3568603cc2e4238d586990a48327ea21a0cd461a61187bc58bc82f330d511e45161066538cc7dbcba510d212443200c64853604b19210348801211f33ab8f)))))
(br 146
(br 76
(br 98
(k 6 12 0x370f275bd0bcc817b7085e4791e5bce4079db984acd5659a5d27494abcc9e6d32f26cf43c2f03d4ac0f170d)
(k 7 9 0x309aa520fc85eea42308340323df87932160c23f26d2900da661354bc3c610c5030f2fad1fb2242e17d68c289b70cc953281a25077f3e17a0c3d0f434167ee19434c61bd7ad18668f0c2ca7634df876c145e2d3916630162eb7ce18ebc2b0d8949))
(br 86
(k 6 9 0x864621842ce3991710cc335d1918a5e73843331f30878a21a9390502fad1fb0ad24059b7cf56860ad268d967605c2b49af0842b17248685e2b4389)
(br 61
(k 7 11 0x6317c886fc1586c48cbbf0b7338a2dc48cbbf00fe7ef468bf16b47ec17adf1512315c5126282e75391782dfcf8cb10df82f990782b5d1d86e282b0d894902145bade85c3095c78059b0f03921170d55)
(br 66
(k 7 12 0x45e2d389845e2a4918c55b2fc840dc4ab01b8aba3239ce4c52f050d6795503cd0c01e2d382f1fb2481eaa0a71419ab43052171fb248c50f552ad0cfdc3143d540cd5a1c7ff3879550ac29c519ead0c4314a9d268c01817144921cb3b)
(br 100
(k 4 4 0x136528615a7c2b490d)
(br 92
(k 6 12 0x9111829597797abb4611781e62d68fd852922d83d542b62a18c62f50329262a1f68aa437f78ff00f5521af898bda7efce03d558b4e2d856aa18435242b62a1d18552101a9243c5cb)
(k 6 11 0xab1473e51a490df842290a72cc78a29c4c215599c07b0c981e21750302ca52191550aa5d21830435601b978aba321ad558a3d08452752f18b96e73905)))))))
(br 156
(br 86
(k 6 9 0x1927880fd1dc89541d946456ac63ee31554035be7c0697a4954869c2fd1548415a480486764620b6c7a758a417212f33)
(br 76
(k 7 12 0x1d8cb7e3180ed6cf21eca63ad1fb019032162851869940d8461b7066b61990dfcf8c5691842d95df80d2f53b00b3097a818eead940d07e81a30834ac5eca420f5858d240848dcd7e991cd8a1a5598d94043b244760a5bc862c1db1b283fd39818489cb7908218f7d105e5201d5ab8785e108c82f21290d55)
(br 98
(k 6 11 0x3d900ad94fb3f301407e8aca2c03f4567643b1783dbe441dbfb82c53561d8d12b87bfb817476a14e286b990455bd12b878ae2f0d21)
(k 7 10 0x7fd14a490aac07886b6ab630f4b62496c3d4103cbe9c17d3a8ccc86fcaf36a2c3b4f80434994585e1a6333086d230c58b62f0d3191e282d8b6921e4c94f783d28d6fbd8c02248a4175630a7c1ea08bc6106e881a034f5045e7692012165))))
(br 86
(k 5 7 0x7815d43a82ec81a0fb911c054f111c4c0b0643c910cc64147dce42387f88e13832b)
(k 7 11 0x2640c043fc9183244a50aad50f75035903fc478311207837143abdaaa38ea5d0359c30c33ac9a551c0f75272678312d64108698e2647b4034869d120e4860c36c9899eb5b85e9210b45aaaa1e03f3de29990b59130675612c35466a9b6ace407e54eb2266a81cc80cd6c3f540f4b2f19))))))))
(br 175
(br 117
(br 156
(br 202
(k 5 7 0x27908f8fee060868ee41f019e81f3f114b909212f)
(br 82
(k 7 10 0x2fd8a2289bd7c5dab39e0be5fdcdb0ac7e42f1f35f1064191f0ac7e7941f957030db1f903dd07c1f4b156dd19036502f9313025978c9fa85cb7b64bc3297d5bc1f3d92f9591f076e75c97809af3d03a7)
(k 6 9 0x339efc7eab06402b4d980a1f23fb8bd6d4ec2f0125ea2ab03f2515581ee81f76eac9ce0f30481da801ecd3e2aa8b92b0ca07561c92f9cdd375456a391ba07561e600d55563d0963)))
(br 176
(k 6 8 0x8c594ab6c7e40e47cc25b48b02e7253849099e471afba0f997d3acc985fb8b0b91b3906c24843169d3c62d38485c9c908dacdd94a049e8ca5e191bcaf3d0503)
(br 161
(k 7 10 0x10994ac652f067560fe1c8417c385f9aa306108652f511903f2de10c1856b220d1fb42b0568fdaa221e0cfc41d58965e32763151c0490b2867f7866425f2093919409556287209212f05)
(k 7 12 0x563015542940d0e563d4180d08555bc0d2aa88f839149fd82ca861b70e4bb0615e12723e1ea0cc1419d58f42ae987c4e1092f511cd74642c8a206aa289558c1f0f50ec2b2d02cad2c9df099e2b018cee410b48ed2e54296e4967ad700321552f191b))))
(br 152
(br 111
(k 6 10 0x3e1ea0aeec309cea8b889050b4c3aa224152c4b12eccf46118754e41f2242321630b43b610d2b950460a259e8bc61396735430ea9c8a707cecd2cf44b2f19)
(k 7 10 0x1ab1ecd0d36d0c4300d0e01655760fe24ac192f4b204096108412d62b2a43e672b9d50d1705ad5258ca1cb3678d5950038ac659b28fb812e55540f50cb290d3832663e0dc373fb2918a3ee3301054f))
(br 157
(k 7 11 0x3290205994930bdcd3d2d6c2d0cd3cca6e048ce3ddb0275c89310e6af5538be484368ec2cc2ce30848cd6ab185b2f104b6c49cd786e1f90a6762999ed837ab18b68961f907d27b618a9439936d07e4661797f853ab5d0bc6236b0a2e963eebfc890ef5c5e368766e19db42cc5fc4330cc77ae27b6c936d390cfb605b698857db2fbd43)
(br 177
(k 7 11 0xcc8e030ca1a3207e4316d08436942c311c4625e6191c6942398a7cb98279c4bcc473f52108e62176783eee2b2194bc0c190b998281f2104f5f533b501ea710bccc47c11e24c65421dba7e4162eb32605f9cce0f4ee3206636fee7e0cc7c033d7101b9547199882818bfbb39b895310657f20fc97c80d592f17933b)
(k 7 11 0x108297812cd024933fb2947cd9a06c7cc14f4735e17cc6c2b88ce437541c49fa75e430343b0857ccf410af9834bc6f6c0fcb885dc7996d281ea7703d76daab95733c434f0ca5f22f7123cc9ea539ba3f276a726232b)))))
(br 159
(br 117
(br 111
(k 5 8 0x2ad9a5809cd0329208745552ee40f51a21b9552e424e40ed240c2d552b)
(br 176
(k 6 9 0x73a58b554254b55486a6219f84395034861ea451a2ab8a9e10810c9b883d4b51a57707a5a4309)
(k 7 11 0xb9172a23e5c9d8143169c7cf22b57007a9d8195a380240351879b48198d9355b9219c8b92b17256962aa3a0c3212a420f5550aaae15424e74455c78b92594b4ed22e654ad55447caf054f0950f50be6e40c538f8431f0fee236dab330b9392e53f7bc77db035703e65f2e71ce7a0a0cf213d0ceae947d2c15544be455a529cb92d09cd71)))
(br 152
(k 6 11 0xc3201f74b19030cc33b7b2b146280bb90c108086b216f0ae5aa2aa3e21abc521093ec21b919b1404153c21ca99a0761eb6e2ad9a59e843952b0335e4b0eca38943391b)
(br 157
(br 82
(k 6 10 0xeede4fdef1fdc8894f470f532048e4da8f27c0865ab2d1329c811deacaf409c818ee1341a253d5c06555129e774b)
(br 92
(k 6 10 0xc45510cfc0fd0d5d4c08d5c00dea3a19884b4923c044b55264f2156acc5a701aba1bbb388621ab8474331155321255d0dde24219cb3416b2abc95435709)
(br 87
(k 5 10 0x966527862872a5585abf21affe545e213c872a558f462eb4bde1788872b12062872a6509)
(br 77
(k 7 11 0x430f512ddc0f554bc4312dc5e21ea2b8aae22ad553c62ea2bae46d430c52dde97bc3be69b6136f2cb737a3b8171e5cb2a580b8f32968ee1fd59566fd0fc2cc50d9c11a1b642bbbed89f73125cabc652d09)
(k 6 10 0xaae2218023d0cd8a55ab7700421e2955c7be945a8fddc1f7538aa46e20b486aa2ab881fb680932aa558050ddc7c5aaac1b38a24362851991edf8f22d5509)))))
(br 162
(br 92
(k 7 9 0x73aac62b957024af01556e4867210c06722cc8cae4b2398ba8431f0863eae0505b72010490c6c2b91d0cc65455ab821ed8f9c809991e8121fa19c8d886259e8eb5628d0ce5dc5a91d0c476d3167)
(br 87
(k 6 10 0x156ae051548621849ca983bdad55127210e54cb561732b1fa2f13d4f05f372156e6c48d00a9e0281dc9e8d805936e80b660d69e43950872a0b754731)
(br 82
(k 6 10 0x11244a480a3d008d8ab01771129200bbb681a770e412e573ca63fb91b551bcb90500802e932a8848e63999434ee03cc3d40b47f040b72aa13d5443d3b80db92da3894f)
(k 6 10 0x13c157bc1419f6caf27ac1ab8092d1351990ce8e4b0b34fdef1df6c4cf443298219df6c963e1d47d1d3c51f49941627562acf4ee016e624bb53848963a96b686707ad19acbd0b4331))))
(k 5 8 0x3524aa219f8ceee1727a32012182139551b095434731)))))
(br 179
(br 117
(br 156
(br 187
(k 7 11 0x739079a539183ad39b4e76997caa842cf0280caf708b297229e398c2aa2f091232a05f3a18f98c52f90eb8a560be58486ae328ab4e963e29d3c5755069aaf780555215b2f90f4bca709b9)
(k 7 12 0x466daae4404e68bf44772571b4ae3e07a3e62fd0ff315cc5b1573c3aadd7dc8751faa88118690c784675550f501b210f52b01e6090f50bc1b09b9cd05f3b60fedfdee4db3af3ab8181a07aab42f7e3b017463dc52458c5c8c8a721065225ffd639ce7559faa8843913fb0f5650e51f7079807cf6ac507cccfb9911560f5cf2e4450cec88a3b6fa721554b))
(br 111
(br 76
(k 7 9 0x326f066b42e420b9d821a33940c90a78cb61093d730662f7e067842e0f983fc4be70c75a6fe105c19e1afdcf7122b25cc1821590bc1921af11fd24443b248884b9af331a0dbfac6eec9bc19e7488de42090f555)
(k 6 9 0x154761e83e79c5515c8814b7aa84817bf02ca6aa191a2aa3e56852aa77de5f83fa22ab785e8f41b46e6bf5d23c030baff9412553b21))
(br 176
(k 6 8 0xb2e45c36dc8ea8e12024841715425460cb91917e2caadc82c0b2108f1414308fe922ee4304b6f6890a78229f9dd44aac5091f)
(br 161
(k 7 12 0x9354fd544bf2f12daa178915b402e69b57b722a8c39ee069a49e379fde84b2f0d25e7e04b9b7885f2d53fb8c373a69f2b6086fcaa8303fc8ab9659d85697cae66546323ca441f3214b950695bbf2a8665d8300c3a8acbc12b219c19d8679c4b488a228d3b9e3451a88a35b3f0a35b3fe507e512955210b)
(br 126
(k 7 9 0x2586856af3d730c27a499174d5417ba9ce95b90f48ac25d830bdc20cdd6355a39ae8c8aa62d5877ab32896aade084fc211e868753f328753dc52f033a6309eaaa88f98a551542aade2e88423aaab7833735d05)
(k 7 11 0xa2ca76bf3843b02e5a2f147707f834c531414c514e3fca760606ddd6851632bcece1c50905e09c54331442d11724201816c3ffbc0ee47dbc211bdb20603d2f9d9218300c654401d38ea3e17c5445e209e71bd4e03cc5e911fdb0840693e7d30a42c435b3b55))))))
(br 152
(br 111
(br 82
(k 6 11 0x1f27f9457cd0e3324430cd92c7c3d4155dcd696619501ffaa419cc1feeace0080691632a4ce8d0d0cc145c54ba819ed85f520bc24b19)
(k 7 12 0x154fcc6348ac6b73011dc016bb507a77733844f377384bd55444333864773c83e73e64b17891225f24b1458c8d0d0fc148f018a2aa3845de4d644a1ca85521ed8550ffd53ab382a87fba82aedaa417840d07dea52c64ec589d9740d15808053b00f7832319981902b1c3c48172b23c093b0d0321eae6a2c257984170bc3d6b75e75b))
(k 7 11 0x430690caa819558f95059aa2da55ceea12479222ae1c595ec612e540ca58586a888e25a8c455b4598dfcc25ad82c4b950d0cc14fc5c31896ab2248c184b41c88080fbd4a58c8aa1f9cc7930802b6abde19908016316dce678a0a57e80d21cd92c3d46121864ce085ac6151afd12c3d5543a999563c7514446808c2a2aa3ee33c51f4f))
(br 157
(k 7 12 0xb96de4c2185b6fc956da18795b4a89e25aa90c778910cee5fb652578af3d2256db417019b95b4f4b210815b1df6d2a52708eecaaf212306a84a7cad8aa49a187fcb7b62590e555c1ff024f4096a24289171b4256dcc4b12d8ca912d5487b60b9ddb47936d0c790fc6d31433b671caf21fa1827cb68badc48174b1122e776d210b)
(br 162
(br 82
(k 7 11 0x29c0d1544ddc33c043fccf11c197a6dd79847c678fc52c1cd66b407c261952e54e26361dafccf8900b7f5a028483661598751f02c173d554c1eb29541af3d4eaba22ab443d2ab78286106b28934f5551a43087ac1b9a883d3bb283da3731851e61ff5501184af2bcfe8c02b087b5e148ef6aa32fd0cceb1e73ea00dd361db056c32a9ea1ff894f)
(br 92
(k 7 10 0x6ddb539c360b6135e0a5e2024861f273b848666522a81f3e7430b01ff5a06ed5540b43016ef010486b292ad26168662ea198c24383028ad570342c6c036d6b42934c2d0cc6540300c3e4613ba38bc406d54310106d0ed461470b67)
(br 87
(k 7 10 0x7308995178ab91219ab889439329225cd3c5c898c205a1ca8d86902d0e5410dd4cc05a38437533efbeb016264090e553cc10e4c46660b8f3112a331136a0a5e2177cf5e73ba94843750b53)
(k 6 11 0x15e1b1ac57e9f38872a2380caa35a18d82b1b2f15710c532189618a1e9f384b5712ccd0e25e98ae872a0bf486ae36524a8f489288db991a1889637ce06287b66d670b))))
(br 177
(br 92
(k 7 11 0x13180f5032184202ca0690c10ca82ddc1086a8aa89505035129149b9c2c5c2a8d2c3e50840ba7ca799a58c890d0b1cee2ae19abf41f7198e29e29e6692e434146c02e4e458a02d0c02666331)
(k 7 10 0x1993fc334f908406ca8663772321997e8c6b94887163e70b172732e58c7dc064bfee594190b998283e36dce679e00f9dc43321caab843553b863433100affa2e7395c33730cc38805134e449997e8f2b919214f93))
(k 7 10 0x135e0b03e6bb93119b42333eaca9abce0bd465a7e52a81aa20af94aa0295d0c0d515303e642053995d3c6577db0f24f50c8425fae66ab9c6ab9e8c3b2fdb571c4734a85638b9edf28011cfbd13463d6323c1201398691873ef1ce245e0843fc5d733d051b))))))
(br 163
(br 117
(br 161
(k 6 8 0x498934f95b0db4e1611d9b4f2a669729305d710e21629d813e6edd51c4f90de6a89785c864ec0633cdab)
(k 7 11 0x51455408ed2aa771f75014640281a1e772e107aa2c32a11aec24dd4f7848f708ee2aca8aa1ea55447c07f8fa9cb9593b2b031d45a01b1495b92b024bd5c19baa3a986f950eee4278c2072aa2d70765baac38b7551ddc870db8a61c84a25e06796491fb0e79670985fe43b771cccc050770e07736a024c2e19538406cd19513d1b))
(br 162
(br 181
(k 6 10 0x1e82d4e8f578810f6e7549530a048fb96d578682f3f13287aee3a8022a85a127e25f22a86203b60c4b6ecece101fdb755cde81f53aed96a4802ed9e95a622f611b)
(k 7 10 0x7e4c460b0308c3eae01f55449081814178f83e890353cf15c47578aa02c48892f1e908d87ab69e11c6d5e11c6d5e76224140b475b3175265c2570ac0c43903320d2121cb90d61204c2b69e068050d610148eb6620ef8418b48345600ad884b43d18b54032b611b95))
(k 7 11 0xaf0ad73028d9e8bc1b1a677db0da99272a560b94f95b4a8fc140d33bb85775030ca818f958d60f8fb83d2db2b14cc153c70ca8de8f2bd7cc03238cebe6d60191ccc6cf091e1f546723ba9ced54a913ae08e1c756b3d0ab0e6b2f051b7b)))
(br 191
(k 7 12 0x93ef6d9b62b3f1079dc85302e1009572f90a6aa09b901b2f957430c784ec27a055d6ca705f34e169d8151d9a05e61ea66dc81958db66a6c665f20fadc8332f9435717fa63d0ec0d361dcfd89fcfc21e0fb842e56cb486ae2b90e01ed832439f8833b6763b9ac8666b54be68f846c0ff1d50fc2678b909690aab28351cd1d43f20547177b)
(k 7 11 0xcdd50f9826cd024cdb90ba7cad873cd709e8ea633847e4cd6d0b2bc8610cc4ef9a21ab83269a7f0ed81600bb6e7e12ba7bd8095c8125aae21b853c218eeafb6260587dc4370edb3cd8032b2b9c2574f1dd72431443eae01467844cdb10f345611f0816e9edabb888e4f934d4e6d0b170f)))))))
(br 125
(br 159
(br 98
(br 177
(k 6 11 0x9e2568c4c2c8efbc4216477de21a35887a8aeb119ddf141b07d4f0d97c90a34e43153cd1a1c90a79161c909f9de211b3d0194f3b8193e771148e7e423bab)
(k 7 11 0x4f07e721e2afbc6758aac3624c4a5726a2cc9089b07aa89ac0592a6d3c0590a6c6c3cdd433f782b1fe88ef143a85cd8566515c5f21e8a5a026ee1d8d818364a098770dac81958450fc8983606084fa9e1b253d084323babe1))
(br 94
(k 7 11 0x39010d08a26e1035968b03368d54c468472113064dace02ee00b1c00e3bea3415cbe51a4257b39c84090d387501472b0f496e11c31a3ea7094956b615e068e0fc4f484042c008212f9250adec442134839afd013e88e56961a3389ee47459081427c903a8e088ccbd472101774f)
(br 104
(k 6 11 0x1d8043bbd2d90849dd096490f12c34846c84be500e39089666caa21321129469080b2101e656a29236114840f1df2bb80092595447e776d)
(br 92
(k 5 5 0x3b8ee7a3517aee022d40c29da8672b510d49)
(br 110
(k 7 10 0x213d808e42128d58420082b1080818dbc8a32e86c5d008890896128048d4911510d022889080811d442281867740484ab3243aa8f28188e9b0167130cea20e976420eb68452119012377)
(k 7 11 0x128f6ef491f846b5a8c8404358e22242ab0392129a8bc8e85651022c9b528c5916513f026359e88a7ede325bca26a115d496749189945131acf40485dc0e25149179da8e44dda8ccb435088726696420e2962d4fab0d))))))
(br 157
(br 114
(br 76
(br 167
(k 6 10 0x1e3b01e4dad03c5c4905d6c4d095fd00eaefc7d12306518ca787d0fd824a43f5b0cf5e2f1c88b881153be8bb088b1f522c564d291ac39090f55)
(k 7 11 0x2b02f7e6104ad8d42acc80999db0b74f961024e56c2b359303eaee0e82f7eb69a0afb69b1585f22bb6e452ce41c8485a1d0addc17bf914d950ee6bb0f78ee2af94b6c25ea178774e308f85e961847c8c757092e4ca4392ae2c09490ee3e3fe184256dcc00bb8ee6a1d8711161e50259ccff8a58417bf5b210ec55350447fc2f5b2d7d))
(br 82
(k 7 9 0x12776f1f029094d12c5cecab246c422044b6fa5fcc97e9a12046d576046d6f5dc040aec29e15d6c3b2f11252e4e6570248ce40a4b6c2774f002be617aad8b61df29788be8235715219391d4d71)
(br 88
(k 6 9 0x1340984b78f80911d985b221f5843fa661ea544a7d037102d9133b08c22205ba27b61458c2b6120205c2d49111f8521a43c5234c7fd389a3e2d093b)
(k 7 11 0x6905c9e61d113b8567708c883fe7b0f88723e2d093b077934f38877291dcb6447b16b38148b5f532c212020333f6f1f0119c8781866573f711dcaa3bbd8aa01f22716ee52730104b590fc587fc568247c96220112f97129919481c9a4fc7d5c6f4587c01197b3bef))))
(br 98
(br 117
(k 6 9 0x5b1ea69c215c852c6e948761f591338583f910de7e42095b1a410b8a88e27e093d390f43ea5c9c83d75e125)
(k 7 13 0x91014d1f504aa2ab12242e1390eae2168095948388652ce400894840756b62d88b2db982c0188c841630abd3966c51d4465721cb13522298bd847df43bc899ce6026fd5c4d3b8c21246721842f16385d4ae9e039a72171348754f0e5c31652124a04396489640ff948860e2d441345d244a7612267032462ce1214f019399))
(br 104
(k 6 10 0x5a031c872e20fc87d1147170e20605c92269db4a3a6c08948ccee0047c24710321c4d1f1146028e2e43324aab41269f2258347170f)
(br 94
(br 117
(k 4 7 0x558583aa20eae8162ead052ee7309)
(k 7 16 0x2f160e62efa39110271611012b6004642e229a4e0252b3e90d38cc2147045dc1623d5a2c1c8a42d74108b56ce9128427e522d89a3915948e962a5778845216a210811590460d1c053c3a8b8169e04626538b0ee4229398881860e9d5c169efa1dd3c733bc5c983fe09c593c5672338e60b512d80951044095b212f4d99))
(k 6 13 0x4d078095b0444f5b7d0ad5e0e44421ab0f256116c99588435602161c83849e6fa0b219913873d352288e426484051c4c01237773)))))
(br 161
(k 7 14 0x5451c09446042539072028e420b0e4251179730fc96253b14c0f63a64270f91ce2f9178ad89d3cc289384a3800a3eb8ac12a88d6b6724208ef6fa0a2528e13ccc511da39092978020020f234960d1d45cc178ad9ec7616ce43c2f14109c8108d82c23f3a4457215b390f0b6ca314a2b60bda4ed1c010fe04511f80b3e01392125bf)
(k 6 10 0x51144046584022a23267610843210b386b986623b3e2808435cc0490df80104df9db381a651ca42763236006e6460240b03bf2100899b08d2ab249d9281ab09fd8213b2f036571))))
(br 129
(br 159
(br 111
(br 179
(k 5 7 0x19c1599c041233a1db8b93e9085b1f5358087dbb093d)
(k 7 11 0x41014641087913369e092ea338fabe82e5bc625241fb1f5b7011ad923397f5f45cda8920f512f5aedc270f3090b632909e84215ae624087bcf51206079bbc65212e62465243d0265667030891f5359e8c8082b0aeececb6bd2ec632b49432508220958768ffb90760641bf17312869205896ca292d57))
(br 116
(br 105
(k 6 9 0xb63c6ad9c26c26ac4de598e25146715c250408aa363892f14911c31978bbf040ab603f2ce0fbacd93ec490cf764b663bdd43f674705e3ce0964b6ece09b53b)
(br 100
(k 7 11 0x318d404e59c2c60653c12228a08d8f1407d4272c0297885e212c68232f14094104b963cf285e2c623847a218eec0c45145d87a82dbb01ea06415753041e757046ec4c2e47d3cbb032ed05d66d24c56583feb4702206c611c466d6c3518c8218c0dd411928ca4849cb093b)
(k 7 10 0xf14ea1e714bc43aabc68ab62818131e8b58d0411e288dc55d2acb4059c5db18335619cae021cb18c756823395c82088ed154400d8f84573382e28481ac979c010eb39e806f2118ce339191c0c2341c573)))
(br 156
(br 179
(k 7 12 0xe8fc760759c138a3140efc192dc7ab604aac74b5599db291a0090d9ccb0f84919660189eac08e34123aa20231a1db38590ed42891e2b185b110653e82314740658ecebe25188814671f0b4f03a9e07988808571d0921)
(k 7 11 0x670f8cb4a260978eb90305b11032f3810acd4030441d2dc059c0533d99e8671f0b63f206560090e64012189e9673a3cb607724a048430f52b18a9e3518f7a3171d6c0c441959c4a4b43279040b42c869e39c8a05b1d9d9f37a0779d6c441d0903ab57))
(br 126
(br 100
(k 7 11 0x6298c59472b03392976dcbc43d0911444e42b17656b9450bb11b99b490e408cddd80fdbc44e5156c33892224a339e996671ff4442492d5dc8824511c3e4a563382bb72f104a3a3d113921)
(k 7 11 0x827a4204811012104a3ea2c631cface19c7dc256024cc0a738a2e48a67252e55c1e88b751a0c9663ece722d8321f218f0e48a172423e055707a1e1d01f47392167c50b0bb5602832055dc5430511121094220cf7ab925ab0a36367390b2ec218fd072a22255936a223a043eddba8a2113921673d73))
(br 146
(br 100
(k 6 10 0xce090244467599e8ce0071f2c65e2112b2ec560ea931eeae15d8c0911452ecaf361a90c96e403f26139b02882b7632f10f4443eaecce571d0939)
(k 7 9 0x240c84d5812630823e288cd5b283b2890827145d1d87282109a8581fb3824ec0fe2c7c12b38ce7e2b849dd59ce0e8769face0ecf762138a864188247019d810cda08721c908260f5c50305bf))
(k 6 8 0xc731d9d146a075667a32e3dd93222514820ea240ead5c6d9b6fe63e63865f43e603c7c3e6cebb39))))))
(br 163
(br 161
(br 117
(k 7 10 0xb70b5fea87fd6a85b698a1aa677e0b112fc17578e07e52162fc1b3b4706d1fa4446fc86f4338cfd6162db84ce2df28073f7f6e7212d941ced2778a0960cbf62aca8a3812a884ad6413b0e42daf4e4cc3b47c5212f)
(br 167
(k 7 9 0x660a03d51321a3202c074e014734935cc65e2b666da246a453804eca721196718a0a104841b3b02c4f88b6ad9c8c5ac7300ab77e195ec42760fa334751015062412c14052792484cc3a90b9c5b9347c52f)
(br 152
(k 6 10 0x1d85875871d645aab693112b61b739123e69215696161c8f9b5816393171d9c00a7eca7643819b790a8c48892100ab67d47c52f)
(k 7 10 0x574fd8682f930c55c6b0bc30bdce350d64c6b0b6d1ac359fd88d53fd706cbc166c4c666620a014ab470158c4710c7839a9730d12d260504b0f8baa482352e60962899a388524bf14499b4ce72146c451212f8927))))
(br 156
(br 182
(br 82
(k 7 9 0x337381246ae3148ce412494aeca5c8e4ae460324aca095ac16477ee5ea1059408e29185e17b692ccdfdc09022d60bbf156160ee38110b4f9650749201049d83b2ebfa80b39d90041211c7c5a7)
(k 6 10 0x3915dfdd4e3503e3df14c5b523122335a9d81619ab84911250ed5b28331d9882c2098b0805ad88f78ba11062b6478a04e22095b0aefee822f5ab63))
(k 7 10 0xcc8462ab4b1229e07de446d230167065212f050cdb6091a8b9330502521a71325227d58351f10925eeaca55b1998f92653831a9011a9291ab83aa4c27cb7fa5dc8f8172202d5201406fd2c1a8583f4423b256500a3eec6206e46d011a8011a9298a0b1d932339))
(br 116
(br 196
(k 5 8 0x36700f743997b24052507cc1d1ab5c4edac6660dab20b6c6da663b251ad72670323)
(k 7 10 0x126aeb11d330c2720fabcd9364705a8f8a0b55cec25046822d57610121fe31e29aa4d91a08eb38612589d023699c74e4005b4cc5c82902c71f05ff2f41239b2a52d5c0fcd862b58299cae8e1ccbc1f572089b4f07402feeda66184044df68dbb6b949232575))
(br 111
(k 6 11 0x892f124894b1136e24ce6c20d44a4dc8c97ace338891db3de82f19089bd210240276cf6e72125d400e9861652d6757)
(br 201
(k 7 11 0x37405b3db95c810473351208215120c4805109991f149424b0937122accf155cbc2f1f4cf6e44922fa928105b492f57b92246139e991e045841e160664a4212b0c48da210784ac38b6e19d5f236f698b4e4a5910e226297d48e81dc58139)
(k 7 11 0x16179b52273830ca5161244fa160869f1454927063fb6d859cdb80b6290c08c540902730602dff417c4b176ea405d4ea8e833571750272126331d2100e6e273c2e5ec063ee1c80641250446a339285875947b24c39b924d9c2f0e6ad2c869c89016e4256d0252f1f14b3319))))))
(br 161
(br 167
(br 178
(k 7 10 0xc47c4560d5f60c7b017de357db301eea0bc72ea5e63a83ef320fb80f53b32ac95c1c98b2050fb3f60f5b303f2b23f982d4805b37503d162101f161a97cc853c4ed5fb9d815c99085f3932f59839100bae2b2f407c995b5e0c7d48d9dd80f3ac880c565d4e40c00f59835f32b93e7)
(br 180
(k 6 10 0xe46418d28991ccff883b70e4353e6a644991f908939c501e7233ccb18fb8760b0bdad6a208961642ca3683e672448ecc41b624fd8a1dd8994111f98a1fc4a78a52949212f33)
(br 182
(k 6 10 0x1f76a862662243e6792f30cce66203eac20c49097ec833b9888ebc26d188ca12c6411a53e90978f88ac07aba807f3a7c9d47cc0ca7c9cc19757d39)
(br 190
(k 7 11 0x1b4260e4fc8bc50892f17d073134e33b107312c6f63383ea29b4e56c19c36c4c676161c84b3b0a36f7e0b6535d8c3c1ecbc2f54ee83b7b1f98319465a91906456a51249e5eb20567e7b830cb381902dbf57cc1ea05b28cd2c0f20c450b7d0649f21b6de4c837ba93921)
(k 5 8 0x6701eb201e72a6653b039c5a732908c86d0c84e3f2c616ab61fa8b6513)))))
(br 175
(k 7 10 0x2d98bb05d705e894598a89214f22473b30ec49512a4266487d71f902c0999224c4d539634522421a716639050570d8702909ce8963331261a1f902a39397ed306ae9ad8b6fd3d4bf1c8f997e0beed3f4bf012925e520e6fc93014ca47332f3f5719c8f10933f21bd390b0f)
(br 183
(br 132
(k 6 10 0xae1a73448c5051f73146d06b24869cc50d8736d0fc9ae3b0d51014c52d015ccc51c398b28b7f3224e6da8edd334963208624fc053198a73473133)
(br 152
(k 7 10 0x15686033ae379f9085b28431aea21a7e41864ee3c0420223024973174a215a98cc3f47802b20547c511c325107f62145bc84bc2c87a87e406872b1641908565fcc19065fcd8c2b07a8579f32596f9c345b053989)
(br 157
(br 82
(k 6 10 0x2f33d4a3fc17a8b28bf591df780b44a3dfa451b74f503f2a26d1b4e5126a1785e5d8312ced127e199955a4b19)
(k 7 11 0x38624c48917a912baae5f8da1ff892d0ca06332247fda6e60245f06489898a5332e88892d17ea5914485ac81cc488872160605a860ba70e62448a258d2ccd6cbf2c85b0716224675fa24bc4895d570c57e892d0c6ce890b3b))
(k 4 5 0x599306462c60665a62191f9))))
(br 179
(br 117
(k 7 11 0x47bf03447bfbd0962899dfe983fb72df80ccbf9c8b7eae085ca57bfbd08b7e7397dbad815e4c3fc93738fe1c5133bf1b0ec3bd35b99264f7c887b3f1d97b6ece39c96c53f2fc25de9ff281967eb210b)
(br 157
(k 6 10 0x498af12355ec47933555c6a5b8af7e0227ebf1aabc498a0c90a25cd3e56c08ea896670fe24ec3f0fe056e895b0afaa6d07fd1f3914b210b)
(k 7 11 0xa9e75706b511fc8b9c2cad9310eca24c1a7e1b330524c8604965031219e8d264b0b019199fc49124202fe9a91fc49d8d8fee570f23e621cae8cbe526112434e1db2a5f39226b15815c4ae8fe4c205d55c872be75b7b00c0a6280d8721a721cda934739c449a96de41923832425e6d3327)))
(k 5 8 0x1120ba769f2b60b04c09a7cad912364e04312ba497b0ed6a028ec35121f8343b892b35)))))
(br 116
(br 89
(k 6 11 0x1d93c579b063a5132ed9cea31c4c91676682657b37f92fb14c7dc024f6ec33cd812224f57ab7d1d43b67002cb9b0941)
(br 110
(k 6 9 0x17d152037d1d15230e9811d4baa4be86da4d49b64682ae0b222b347112923a8c6c2191fb55918c327805d4cc94a9026c29e0139)
(k 7 10 0x2518c2398ccd6c18c0cd411b192a4c480959708890f8818e4cc7404524ec49610935634d9c6391b5432062420944760cd3c6163c51d0c2ce0926c023bef430e44a4108c72fb125e20c6616704a18fa67334247423044110458f640c1131b3423ed33895d57)))
(br 156
(br 179
(k 7 11 0x3d0ee2afc4f918a5fa1aa7cc8858ce09932b80103cfc7c48808167e1fa1cc0405bbe44fd649100818ae76ca02240b3859aae69f21459c13260180612aec6258329f2932b804c99e82c4f9b954c880b01eb4e83ca01102ae123e42338246d8090c6a3e2086cc17b4802438b4e314c58b02484bf429da4438a599fa9d81ea2b591f23)
(k 7 11 0xb91751b62fa502e45b4652a48ee4178fab83997c9081e6d11c889e124874c7511972da225e06184ffa8fd6da790c8fd5e8e621510858a10b2d280b38178980c9967251ac98032103f4ace01b6eac676d810d28fd99e9b600c671f211f9991fdd020c24f2167251d41f967572f41))
(br 126
(br 100
(k 6 10 0xd40c2617abbe856821083caf88475711339097821b70e62293722b250227d1d16e229f21f47411b717eb98339096edc43178668e3b265739)
(k 7 13 0x41350ea1d716cd1c94a348b3ce435c12631d0d77d570fce4212561072ce16ca07242178a558738abb060e71433730d44b395684a05aa4e64544640894442c6338af1410d88577d12a4adc5a126427210b1b14758421168ea0e60c1d19676519d565b88e2858239463242165c8424b39797301))
(br 146
(br 100
(k 7 12 0x158c6318bc50c6d0bc58c1e4840c45249408826ac0318dec3521169581b5d4846d2f1219293663350845b7772fa03d8f750f59ca209db08cad049b31944ce31882b71acd846da5e23d95c240b5b8f457091139)
(k 7 10 0xa915d3f3163f07236a09662f141d0767e47e02987ab1d656f2fc3305e2833a182f146574090c8927e0b584164582c391d631043356ca709825e0bc502d4904a082bd484c1dfa886d393e82f1d016727a821f4559fba8c9644458feac6dc5674305e21250825eae921b66f0fa09f55cbf1f4756e0437ad2ab3d39093b))
(k 6 11 0x1a861014483e601abae8ca1a7a4cb56329eb5c225afa49862979e879c8391f32b81f9329183e69b3aab9483c195f5b67ad72d41))))))))
(br 113
(br 159
(k 7 9 0x18d56ee0e4ce0c822da26131262801112fe97bc07f153d40110c7fbd9cbf098b17f560ce284dc50a6ef4bde3344a86bf0afdeeece0884a48009eb14241104dfa246730cbcc729b3580641577721)
(br 194
(k 6 8 0x2b4ba148090df8c60090c4801105dc00802122672438a0059c01130019f4d1124e0113090191f217173)
(k 7 12 0x13de265d065de020087c7dd8c032243287668b83e0fa7ca6999133604c051c03e4202e609482c610a6c4bd848e68ff86238a2c243ca6b5c22b6720f9acc672f370928308f9b383f21f31f0023f77f30c4123e7aa82189124238ac4cc316583f31218a241ea4d336307c7f662afc7fd4c619b7d57)))
(br 179
(br 101
(br 100
(k 6 8 0x19609a6c4304cfc48ed44107eb196a20b1954ec3ecfc8ab7ac21e4799ffe924f5cbd0b81729419f10441d5047061f57010e14fe95521)
(k 7 12 0x20c4fbd0e3b611bef084e8606d2921a9098ab7262a1d386743057bf11ea9b50408b39b87de12198445a1c788410c908fa5f23e97de8f895607e28825500714869e7c4d155e42f0bdbd237a17a4202221b4be6919f9246f5847b0ecc655ef0ef150c7c07f28f44310dae3b9f93cb3823e1384f423d709053a65e15df46f185bc5046e3d21cb))
(br 95
(k 4 7 0x15412790675108b88c445b86f46d9f90961)
(br 83
(k 7 11 0x19ace9117bf17b72e1550247d135aa1e3eb68b87109e11f47b1f7863c489bd112f05b51c5043961f731237a0996cfa6a928bb855404de845c212a4c117b178979082299302aaf8b39d9b912f634d543d0c670845eb619d3c12820bb6c6d2509f96f12f9eea0c984253b88caa631230449e537b61)
(br 71
(k 6 7 0x11b8f0822ae399fccda225cc7d5711170cd17bf02c0bb970aa8780fa4f6c277d570559311cfc8913bbd2543)
(k 7 10 0x208221ff7d2244f557b1aa4a1e44858c20782cbab210d96046c4431277ae24d54e62677812111f131cdf9608c4df81984bc833d113756fc3ca88862229d4ce24d093b1073e690f6f2a20ede53479309acbc48b0774ec279095525bd)))))
(br 167
(br 97
(br 190
(k 7 12 0x355c42f599b7c2fa2b0ac67831d8c46a8585e726e2bf62a8cf06338c97467711aa2e11049d8c413c629f2921f4bcda27979db88b510480b554fbd8ffa711fa92b7057554fbda315422084265e12311f0da09088b8c4b74f89)
(k 7 11 0x11a8a24925e278276fc219e9d12da1b5442ad9445c42353064e2894f188474fcd8b56ffd7cc0bdd4ce03dd4cee2709aada2ea26a9137a1799d246db74f224c44f355b409c4f084b7889303084da2323ea8314724c4ec4676b05e62f4957c3))
(br 105
(k 6 10 0x16236d5c659d8d6aa5e1563f784dba61b8aba23dd89aedc0b011c55594978473ea97bc27f7b39b808d5f782f97f1296d4934c12156ad129e21de184f5591bd)
(br 93
(k 7 9 0xce5e76e268bcc1f915534dd240b163136e249e8887bc21d9125355249121455421891b5c2e762224326d03d5b71702e761452408a4d58ec2c589084f3211104b98121d9087627f0a8aa87ee5888824554f89bd)
(br 109
(k 7 12 0x8c427b490fb6e0a74ebf41e0a52491227663c53f22f311cfb66ea24ac5aada2e0274c09b7e105d6e10afc76920ec5ce1b734c2e0ef4dd5263c44493cedc14e28ed13a62c5256e0ed4f4e3febdc4421086ac1c3a642e22ccbe6378dc8f980f030262d95c2a2aa02242e232c845cec1105729214f89bd)
(k 5 9 0x2714160bdf80a5bc841f910e323737a368b89f71e155)))))
(br 173
(br 71
(k 7 11 0x2a9dcbcc088ff97a7c8ee04a18225e61ff0ed86b90890cbf6c0ef53c3b72611222d50faf08c5491de9248c58fa866890a714633f305ea44f913fb0c45571e143091bd751c784c543043123b112f7d)
(br 101
(k 7 12 0x24c448f99c9e10cfe23e1310c8e9c9f327c819b8753717823750a57f3d53ab78c7b86119d0f6c70c388dd4173a8eb5efabd20b8be6c29f23a8ebc26da1d4a08c254f08ea5e3caf47133a19848917029490bd62d0cc23ea08978e21f114a2f13c29e60fa913c21607e50c04313d2deea4f9377d)
(k 7 11 0x7fc160bd3e5f409b788752f4f9411847930aa82f0ff889d8866141e9083161dad8faea0843e5155196ea777a1103fefa370b77aaa05ef42216f20c44f9105be8627487d45ede282c26d8221f51782c3fefa410447d0c697bc0c53dd8fdecd67374349)))
(br 161
(br 175
(k 7 13 0x5867bfb701094c4a780f224a414dff594c2907e2db98a45baa4a89968b249177a125e0481e32058fc83103c26de4d0c70db827c3ba8645bba5449e3f2be621d66ea07cd6755bc58475087529099ebccbcc030ea0944ee8be61f841488487b3752f77)
(br 183
(k 7 11 0x35413c7164263f2099f983f243e3af98708fcacc8870bc8bdcce10ba904c0304dd484e6098872673efdcb00be161051557b315cc22f8476aa1da3e98274788fed1d6cbc7c40c979dcc217b3451477b0bc5484cbe1c09979fd8c28f704e1db64c1ff3685d381f99126b340b6e93c628e70ba56e188da1ff2ddbbc9d25e0861ddea4bf0302c61211389)
(k 7 10 0xea5e79870bc24b986d7379245aa5eb687a7cad86da709f2a937ec391e8c4f9911de242c1798fec92f23cb4c9214de9794a44bc95a1de9978aa44bc8925e1895b6ec29f2b610c7fc21c4b683b90a3de8c7989e10b93)))
(k 6 9 0x126058840b02e4c82261b2ea827d03e126c829343092160bcbe5c217e9884386945e06e60b7d11)))))))))))

set_option maxHeartbeats 3000000 in
theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1.H3 := by
  intro c hc hs ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl
  · let fixed : List (Nat × Bool) := [(128, true), (150, true), (134, true), (144, false), (148, false), (124, false), (130, false), (154, false), (160, true), (112, false), (127, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x10040004180000000000000000000000000000000, 0x411000410010000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal hs ha) (by rw [hbits]; exact closed0)
  · let fixed : List (Nat × Bool) := [(128, true), (150, true), (134, true), (144, false), (148, false), (124, false), (130, false), (154, false), (160, true), (112, false), (127, false), (133, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x10040006100000000000000000000000000000000, 0x411000490010000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal hs ha) (by rw [hbits]; exact closed1)
  · let fixed : List (Nat × Bool) := [(128, true), (150, true), (134, true), (144, false), (148, false), (124, false), (130, false), (154, false), (160, true), (112, false), (127, false), (133, false), (145, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x10042004100000000000000000000000000000000, 0x411002490010000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal hs ha) (by rw [hbits]; exact closed2)
  · let fixed : List (Nat × Bool) := [(128, true), (150, true), (134, true), (144, false), (148, false), (124, false), (130, false), (154, false), (160, true), (112, false), (127, false), (133, false), (145, false), (121, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x10040004102000000000000000000000000000000, 0x413002490010000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal hs ha) (by rw [hbits]; exact closed3)
  · let fixed : List (Nat × Bool) := [(128, true), (150, true), (134, true), (144, false), (148, false), (124, false), (130, false), (154, false), (160, true), (112, false), (127, false), (133, false), (145, false), (121, false), (115, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x10040004100080000000000000000000000000000, 0x413002492010000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal hs ha) (by rw [hbits]; exact closed4)

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1.H3 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3.result

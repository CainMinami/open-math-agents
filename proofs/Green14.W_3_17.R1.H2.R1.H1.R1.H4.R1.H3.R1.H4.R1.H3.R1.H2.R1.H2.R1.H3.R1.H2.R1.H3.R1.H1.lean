import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @jmillertasirio
-- Credit: @bigdegenenergy
/-!
Green 14, W(3,17). Exclude 5 prescribed colorings on cells 0..278.
The initial masks encode precisely the positions in the hypothesis.
Each round reflects only the cells within distance 4 of the center.
The branching certificates have 161822 leaves before up to 6 automatic splits.
A leaf consumes one zero bit. A node consumes a one, a seven- or eleven-bit pivot, then
its red and blue subtrees (low bit first). Blocks have at most 124 leaves.

Checker and soundness adapted from @bigdegenenergy, Apache-2.0:
proofs/Green14.W_3_17.R1.H2.R1.H1.R1.H4.R1.H3.R1.H4.R1.H3.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H4.R1.H3.lean
at 8f2290c13ec0dd27234bae7203073cf96614d209, based on the Green14.W_3_15
propagation checker by Michael Siebert. This proof uses a new table of split positions.
The red-triple pass uses the padding to defer masking until all differences have been checked.
-/

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1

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
def choices : Nat := 0x216ff0384c0401018460b1602826131280bf41e007d82a20218a40c0c1578821f2f5853a61c19074320ce70bb8c08f37f075ef0476bbc2c277706c661481061c21f0808c3c257536df1086d0dc242b14899f40c783805f006ca3de4e57587092df7e3d9cc2d7a0b1bae269b1dd0221c901a2d75e8a8483f0d0806a3836b58625814371aa85630b99a3d20b15bcbf76115b0d243b306c321d33cb8507230d7cce3c111505a2791c94d01f1b15e481db20689d5010c78693d990aec12a1d08ca25bb0154b24d8c0a6622f350d6cb291a0e67942154ee4e2c96ce2a43fa7d264232a8cdc7d269f96aca5c175388154a4566c958a94c0c22b13174bb31b1160b65698542514a92cbeb94c99d56bc539d52e6f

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
theorem closed0 : ClosedState (140 - 5) 279 (0x440004100010000000000000000000000000000, 0x11000410000000000000000000000000000000) :=
  (br 192
(br 164
(br 186
(br 202
(k 7 10 0x973b3f90157f4030af43621fe00afe6c9cf00d7f71406a09c40d010dc7679076061ede0c9e45f0f97e70dc1bbc99d8a522ba840881939e9560ce282b480f266844b1d939e85727293145e6695882bf8be97076be32088227fa16cbcda45b97570221d077153)
(br 62
(br 214
(k 6 10 0x275a26887c5645fd00c032906415fcda40a4be21f67e65ff25c3e39e4cbe839872dafe98a1f14e8b6d9977f353)
(br 226
(k 7 10 0x7328f0707a1e1f43c0f17cea8d50f79290fec0fb070041af27ea764780ff87dba401510f291fa8025b0a4014ff0063a5f20f3246264142fa97c8686a97c87da3c03990709f3aa2fa8e28229a7b14745f543bb40fb3b2f3fb07a0687114b)
(k 6 10 0x148787fcf2f99dbe8872f92597cf8401c3ecf200a7f5070fb5f35fd03a53028a69f21e03cf9c238f708d7cc3ec0f379e13f301e4fd6bc7b8b12c764147bc21424e7a057fcb)))
(br 132
(k 7 13 0x4d1e40cb6018e434d507d0317a8443dab2e07b57444c93811388197c3dfcd52f3d0fe45e22f878ae812714534a421d660438e290eb2fe0fcbfa1915c871ddb1f901fce64edd580e87c52f05)
(br 48
(k 6 10 0x1e479872d92e0fb9792e12c740e4b80979c8689750b88264756da52e9aa60965e821b389e8cf0fe79c793f34d25c810999c1a5e268be1e67690129)
(k 7 10 0x628ffbf8191ff2f0293f90ffbf88ca575306b1b018ffe2b498a62ebcb92e4b9f989d708ff8afaed2708fa7f20392d97ae5e0c84c3e9fc97c0ed80f1197f40fd828043d44f1e12f0a50ff0501ca14b1f997d881e3c87d401d517c07410f290f2066b50b54f4ab6282b49aa628ff77c3f3ff8963f5fd629a4571f105593f1)))))
(br 88
(br 176
(k 7 12 0x2f4b9a4050fa80bc2e9167c203d947d66cfc42f14ceed2018823b9e914fec75ab9b99c0eab81dc92fdb2858aab1bace79842165947d4288297dc519bc93f13ff005088bd643f94ced8ff52eae00b56b207a9665d946f83c4bee139fc837841deb03b7)
(k 7 11 0x5e26bea1bd0e73696d8634b28852dd43b78c7ceb221c641daf997141d86755e44939b1e48b134a48ec7f11cc1bb606e2a586f6ff167aa99494f518a7e27703f6cdf591a52450afb7e4978d9b61e9046d9e80e52ded2145bd642041a823262882de8a5e0bc2fb134a089c1c8ec0f0ed7dc6b5fadd3fb0ede5bc33b492e1509f543f22f7749c903))
(br 214
(br 176
(k 7 12 0xb1771dc0f0187ddbc5a41b4f67fac55907dda4fc4594e84e0fbb3cc140be57f63ee030e405bfb133fd0df1565dcab3b8078ad27fe064072e0fb8078ad200b8ad200a2207dd14ca2a7fac55902901039777b7)
(br 206
(k 7 13 0xd711faa15857700185770f52140a40614196f3fd01edfa2c55cac91e1fb2f89ac6fb90d54c4baff854154d1ac6b004fdc327fad1590dd677226a98983b190762a9a4391eb3351644dc41f8b49dc0d5903c53fb13206e64fff3462ccb78d2813b83fd420a8e2d6b26e1bddc2c81934a62601e29dbe8d2d71a572b203e146b5f9cdbc97497763)
(br 226
(k 6 8 0x53b7d105335b73175e5c4b2896c1da880f1572d2408b3b706427428721c8ffb781e2b48fc807015becc3b25b441197eb04e0186db9bc2769034296f97c559)
(br 62
(k 7 11 0x531d17d5429d0ec34036ff04f95f137f8ffcfe6762b8a0fbacc17c8fd43c0528e29dbe85f137f9480d32a757c439d5104393b478abb872688e8762aa60e3f993dc270f51733232438fb8524f3383a228cf2e1aa2710311)
(k 7 12 0x25c9d16d4da41cc1cfa0ecff57fc53110833b3fd154504115073e801993888ce92e0e45f6e93fd5ff0bea96e90bea9673aa03d44e216ce41444e933ce40f530fd96b3d9151377165a20e44ca20f12ce2060e58d6ddc314a5440ad2de1fe8290a63c2f9b33fd15039150c89817c899feacac75423c55de74d737e882f9e903ee03294f7693ff)))))
(br 228
(br 176
(k 5 7 0x1925e696285975bb9fe89734884fe5d71ee6580377ebb7)
(br 126
(k 7 14 0xa01e2864c3a08c9350e4ed6c06d204dbc41fb2f300c031f737f38de3f2098825b05ab03714bc648196c271f900fbabc54391300d8c2277d60eca43c8feca4fdc3600e7fd7eeb3658ffce43dc37d983613319de49fe8220f76481da2866172f15dc710520d3b5123c209ad980143899fccee140f7b797)
(k 7 12 0x179ac3817c39bacd1f9247f83dcdfe148de49694b9fc815851bebc73008765ce68bedbc1f91b8c67692d217cec6b2e6283ee3b5f10ff55df243f90dc37af8de7a77925e36076521053fc08a08fd9eb492e378030a0787d944a41ab247f9bfc3b4927a807bb7b7c670680d98ecfe4bc1e800b15dcd27fe7e426683a2f10ffc3dc4ede6f932d27749b30f50e002b2ee2f0d3bc903)))
(br 46
(br 86
(k 7 13 0x1060637c3c978357025e0c7ec5f6067a671d2143201c7e6a53381cb86a0817c0f703570644c7ec132fb3d104a41ade21dc4350fb8d87f2c923053a4262172437e49cbb8261f9074270a0a16cfe60ff16cbee7c4bece1de1403970d01)
(br 176
(k 4 5 0x47be5be8d27f20289c0369c9)
(br 206
(k 7 12 0xa5bd64599704e3f39b885c8993dbc0c5b006273ea3883f32ffcb819fd8defa18d8a8a008997aaf88363e96659af8a78013fd13031501329398083d2703d5770e63601d1f71a8da7808ae7d0e67d27c50e4228abc9f53c27630369)
(br 226
(k 7 12 0x85c50b115298012f367b737e8842a098aa2526282b4835b7214dfaf2e215fc02805248524e281112e3f432888fd8183ee0a0187dca5bda47e41ec3c320443c5ee8ade259382f362db9bd2e1a01b7c4e11258143cc5112c14c5690069ca289c5e6c5b737e88a26f972959)
(k 6 9 0x2938852361ee028278fb8d94b7f8b90b6de8516dfd7cf2cc50fcda52e0fbaac288fb99ee52f6edfe077293ff7d04f7297d0dcdf731fe6ff0f74d)))))
(br 18
(k 7 12 0x2b9e8144fb70763218cf4de010349690ffc3f9b70018e8a80ea667b7d10cb7fbc57f3145b6f4280ab9e117fc3182a7f71e0e4ffced7c7addc33815bfdc202b798a8f94584b2f902ae784ffda53458bb9a43bf59ff8699d3f8325ea1a47dc54e1d5b723)
(k 7 14 0x1f76910ac61dd8da7247e43196f8ad20b605e1693fec80700f15a4fc42db7843d89bc5ff850d5b13ff17fe14fec4c3147ecedf441c29bd8f241db980f845c818db1870a5eabe2478ab14fec297deb774d064bacffec4190ff44c0103db771927feb76923)))))))
(br 100
(br 186
(br 145
(k 7 12 0x833f81e5e6f2dc1fed335c1fed37f270303406ef11e4e9e25892f220b363dcd346b2640ce6e20190f314918781e19a11c49d74271cdc447b9a681535b881eae4223d5cecd47b319ac39a686b0f509348c42110fb1363cfc1901a9dc7b9a68cd0700cc66b991cde4035fc8ec03638f271b)
(br 147
(k 4 7 0x5d1103d280e2678c8c65045763)
(br 129
(k 7 11 0x9908a58380344a3d2c791f71b06c26c397ca9806838fb912910965e20c1d34340ce4070fc351e7900ef30e6203ee02265f472060e0380e060fc7dc061c03be86291e7879971e166cacb3ed287dde46ca40084b3f9e72277614794912cf299d503cdc20fd3e8920a73fcd62fcf3ebc84333c6108447e079ba47e46334fc643e888fc0107118aefe2beddc6492fa50f5d)
(k 6 9 0x3c47eba0fcce62089327f275d0306a0d5359ce43547d4fd1e79311d49101044fe4ebb0e1385d011a49c0c0fd5c03275d0f6b))))
(br 214
(k 7 14 0xd5f65ca61aa171402a0f0afaee6297f42083beeba68d26299eee621f90d2621670a0247aa8c7e5ddbb932200f7127054113f0a46c0781ae80bb813d73ba6801e02076eef2e0b8ba29209dc833107e85db7dd0307a0e3ee004d63ee009047a29030f022ba1e8d87dc771e298a4073d996923)
(br 228
(br 176
(k 7 11 0x3f4d0087a1fad852148380139005d6527e27320c41ceb0f0bc5d6901ed618b8bb80837314c8bacd8f28c3f2ee7f276f818a60f46c004a4ffcff246486c0e53960ea9a7fd603eca47ea17dcffc0fb7587e9f989d81101015188a4fc047e43f0078c01ab0047e4bc00979dd34188227e1b01a30c43d14c3eeac01a3691f7)
(k 7 11 0x18733b4d09a3ee3b106ee5fd179b8d8a60301db6c0725dc7e4e36283b3914e48310883807411dcbad602df0301c5d0150b897876d980f293b85072769201749733bc90ea49b314cd739d24a4edbfcb31d80e693b819662fa9d9c98a6c881cc013f771b015016d82b46ee063f90cb0177c91f921))
(br 60
(k 7 14 0xc4e6f00b48e23181c0201f7af07dd3ce4060c2709e72025f213c059e64f1113ce72de21c994113b881dc59c8087e802dd05ee6adf92ee3f21949d2e812445bb8938112eb243fc3fe326043fe8f73f103b39076721fa3f21ffe303ee2a11b701770ca194dfa3d1487a0f8c32f0db8187dc6b0fb864598ba5e7063ac7a6435b28643c0c9c03079dc089c4d61e3b5d016923)
(br 18
(k 7 13 0x18a629ce2fabec2bb8361047ecd4038ca388a8047ece41b29030fbdb83b0fd68822d2a1716dc209bdc9f5600d66e38ad316078bd5a262b4c889a26ee9bc4583eedb35c4f383f4354c47b0e60dbdc1c9e9aee0676cef8a3f23b83fd1321fadd1f977db38403316923)
(br 34
(k 7 12 0x1cf153426e25cc025e117cec911935dc010821e2579b2f023410097935a41198a9aee26b48d203c5066c15012f1fb031c60a80e829a0fc91bb9362080f00edc8801db23152f0bc46d23ee268c59b0bc41585012f13)
(br 82
(k 6 9 0x150117ab6f9d92379c65ea3e8fb0a97b74d0c5c6dd13471ed90b6e02fa2085ea14ed8081e191b472f0dea1e245badeceb032df74c500602690ff7d23)
(k 7 12 0x1a93ec1a8ae2a6db81be2b120647e7007895c0c3ee2a338f4ba33ce3f23781e237d28c9ce00db83ee0ff4b9ff9bd3ec50db9c61e0fbb7542026f15db00dc28ca0a84354da840f194dc52f018f39ff83135472f314e36ec8a687d032369))))))))
(br 92
(br 212
(br 126
(k 7 12 0x743ea566e01820948197dc481f55987a76560a53e43b0197dc49a831591670aee448153f929224df62f58503b512906815d4ac1c691446a8f56287b56b21ecb3013521c66dc078083d4b303c7a0a21e520de9649dd287307438c8b34481e521eb9ac8527f56978020f771385c3)
(br 186
(br 104
(k 6 7 0xe140d2eaacbd4fe01e02a20096c15a4052e87f2310f507dc0cae0681402a8f38a205c51b59)
(br 62
(k 7 11 0x1f541edf0520e4e028052f350a13b08979f8051ff0345ea02eb9781e050a79c029fcedac838081e179a81e07d7884227eae07b6c1e8a4fe43ea1f80c0f010ddfc1482b4b7b838149fc83fc00aced8383ebc1b8781e690ff1be0f5f30340dbf014ec870155602b27f3b65e005b30f668d20e7f217aaf9899591f5c51b)
(k 6 10 0x787881e3a1ea00414cb0fd7db2f01c7e7900a1ead73147fc3da4658a41e040f6f81e07d0b7c6c034fc06ed8deab7c0d81cce525d0f0185)))
(k 6 8 0x4491c35069fc8772387a9135a5e1f84214c29d4d72437fab62447449fc8bc148783f59678b21fbb87a90e48d80e3515b125e0d43ff3f21c903)))
(br 228
(br 186
(k 7 13 0x3f03c92791a4b2ea360a82e80936143f492f1343f9fa4898ba2e828b21aea760fd41e81b05b73abcd99fc82f88157fcbed241c1f97f4bc0f33834ba0e43c0f416f818b223dc3d4b250eb978d936141a80dbcd98841cfe6df6c07068824edf0053b192859428815d5644964978d8089f801eccfe43b4915e76fb17aa6e280e0500644010a276074d8500e79517531)
(br 126
(k 7 11 0x621881e3c0141c1f0a028bcd2ea0c5dd26cc050bd4bc3108a6d290280a1b0ab207d6140b8161525dcec6903f3bc91cac83b89888eeb34c9d8131107d4ecfdc00a1cece614291cdbe18361d652b2695b9d70a493b2fe83b393147)
(k 7 11 0x521e1ee8e077ceea470753b1ab9909fc80a5dcffc93661d544ec5f628450a7521c92b41d9ffe487e1f1c507649c977239786a4715a53221d41c88878837749b301a0442b0a1443ef0ab2ee027603f1a9c8f4ffe64139e8770139b321c90993b5101e760ad9b58074280e8749b3416f83501472f03)))
(br 204
(br 202
(k 5 8 0xc644771781f64b052827b8f17efcec55fd2b0705f3030f8db83d03698b)
(br 62
(k 6 12 0x3ad8a03f38e901018070d828dfe527f25e4580f32038c5598b1f107a5986c581a68f22581ebb6617844d4b37683d5f99fd47f6344546ecde5c2134f426a09b415c2bfa21072b)
(k 7 12 0x22879991146028104202b26a108380f0126c58c9051ce841f72f0b32db487a80f25878916e625897cec91cc3d43ea5e6b24483a1ea5e2b011120c4ac1cbc2f179923ca45a7c83ff9100e521e7202df0385)))
(br 186
(k 7 12 0xd85e47805a5460ead01c20c8c79889a1a86c1a829767d4bc26bbc43fc1c9fced87f28f7c509600c3ecfd5127f226f0f38841edc053f851972f0baa20ff82b480ab2ea11e7fd21767d40fb3fb3b28c0edfa83ed1ed234937140fb970709900b4847a7be2a683afe83fb3fad49)
(br 86
(k 5 7 0x1327fe493b076978600a9b6e2cbac48dfed715b227fe48cb98647690f5)
(k 7 11 0xfcec47350ec3d489ad1bfcd5a356a58083f0101edc47751b38403011123603750061a1aa24960b6e7f200d895111c156423a881d0f516c6415a4310c5dd9e6348be21d991663c2c87ad9c58d28e7fe1ccf4399e807ef01fb414646a86c960a02e0a0259b99c9a8b3239e828bac581c340edc00ceedc1e9db48067791494d))))))
(br 84
(br 212
(br 186
(br 161
(k 7 12 0x4d132ba1e035343d0fb0754d156abc8521fce004d26f07ed47b2be6c900f0134803b200acdb8011d06c2852de7f3b60f5c44d5103c297f341c521c2ff4938a21ea1386e9a01e0227b709dbcea3f613934021ea063fb5c0f41c9c9a2e87db8273d33b780f5d174b2a2eb4a0fd04be3d19b9)
(k 7 10 0x1c6dcea7903c3ea528909fe1f660443b32769341f1e20e81ebe214e67b60c07a89481e4d008410d1e87a3fa0948187d83802b1075ae00db8b6ea4e008a6423b0f0298789188208a94882a63dd90a47bae9a6a1eac42eb89bc0341006ce03aa2f95ce26f2082f5d010f3f))
(br 176
(br 104
(k 6 9 0x11340d2e80d28b601d6cbbda2e878c8017715ca201192ae012f5007543f11591301f60f2241eba1483938525d0103)
(k 7 12 0x36c1ea5e696b84e6a80bb81e26bbc1ea2170068c0f6f89c9a1f8a2525d0113075de14c1cba1e323f802ee0664a8c3ea00c3d9c07d44d46ee5681ed51f5591780e799ff808ab8081b4d17406940701fbc4c83977b45d0f190347e104a41c015d03b7))
(k 7 12 0x1ead2f6483f91101e270089d9b886a06c7eeb41b0361baa18b6e3ea0c89e8c7ecfe417bb7c0c7f21fcd6978020d47ec0c2609944026f5bbb90e4fb8bec6eb4410dc0c037142fbb93b818646c21fb43381f7a880eb66a3ea9b120d40c0d1b37f803dedbc0d86ea818fd82e81d98d44400cd4771b0f5c921)))
(br 204
(br 202
(k 4 6 0x5639c629a2bb30061f1d78b)
(br 48
(k 6 9 0x1ab0c692f300c0ea08bb42e20e43c04ac010043d4448d9de0f517a81bae02321301c0684ece44ad89032f)
(br 132
(k 6 10 0x6a1aa3cd517da3d2c4b310706a072b2107c4031b00da897c7ec7c41b1f55915c49120d9fc83d994d8b)
(br 62
(br 186
(k 6 11 0x144521e07d984bb3039010f17d918d8b9031ec891909c0cbd44b479accfe4269e83f842e8a41d3d3f901a06dfd53f78a537f31f52310838298f49e3cc03938e2f6010f35)
(k 7 12 0x1102e3f611ad07c5bfc890f89d66bce739785f6070b30887a818399fceb8f8c5a6844f6ada64069a4caba2097d46c0f328511ff8fa8d888740708876643b94c7d7547c42ccfe43c1a068d8520e12c1e4e015d0323))
(k 4 7 0x179359d0e01e464d7703d64c32f01)))))
(br 220
(br 186
(br 202
(k 4 7 0x5112cbe40fb4792cbec1c8f07d9d8533fad)
(br 104
(k 5 9 0x7226896cacb870783f011a8a13f038d61cba2e87a887e355b)
(k 7 14 0x3494c7f002a527d874ffed3226218d68dbad004a16906b067f2731d70a2320fcf40f5ddb01f1eebf75306c0d49c354d633b03c079878d80f5f33f23069068187f19019ecbd57cc0fd43ed72e6030e624fe45d05f6b9033de107e704603db6465eabe60791236353f9ad0be603aff9fc90db862189d8841e9d884d401a7891e0fba5134340d2109c9a620e1fa84f4a671b6f)))
(br 86
(k 6 9 0xed8b961f87e7662461d83b3f9c301a5db7135d624cb2dd1fe3f965ed8918f73a9891d68026b8ffc0ef9ecd26443ab651fe20b5e3df2c6f8063ff1ee7531230f5)
(br 176
(k 7 12 0x419387a81807aed20045401d57703158a680694ef19c021e320fa89a7e26d289ace02a7eee02260c5a40c1aa7e26ee3bb3e799ff80f510e64e012f56a9b22f55300f192700bb806d2ea1740406a6806940fa883daba04f9fbdaef5b01f4a013b034025b99190543a1c49c02ba0d03b7)
(k 7 11 0x8026a00ea83135004e6761ea6ad681e60309d74030d0ed12dfe0788d4010361b5b1200912de063f67f23680f711307a6a074c40e3c59b98fe7e2cdccfdc6ff0e9cce434834745115033b1247f3f0c4fdc014c9c851150307e3f77b2083531038fad0c433804e6dc59750e4a629d68c47d6241d97c43a6259877513b49914d))))
(k 7 11 0x3e20e148d95a1fb1fc8e11a8fda8d5bceb207b5a1f1d715a39710d8191b3f907a1a9ab3160799cc07030d4030f035cf71d55d00c3592421647d41f9a69a85e4d070c4352f9dc90b24179e89cb9568a4ce1e01cc5373c07a4a1c4d439a9c22083cfe4e25900d03d5079783d6b9fc8e23de14d0709a41c533832273d1be72b))))
(br 132
(br 170
(k 7 10 0x3ee074026bd24c8d4e71f71b0071f71b04f465ea0a46c01d508e365ea1ea7483c9c9a8d81d350fbba40e9ab546c3d5a78c8904f8c598fbb480f6dd11abc63f90f55695a01e901eae0bfc6ee3ee2bb4444f1bb8c99a3aa846411571f11b5909e7e28f5015635bd710ea20a5441506e721ac6b6b20135f75b3dd107b875103a72b60da3e2350ed456c47733d694d)
(br 186
(br 169
(k 7 12 0x2875c0c8455d641b684ae00b545b1e8c86ace8806a101d421e1e91439e28aa683172b38be7a320aeb2be6b09b730e0afe0ef9d96490f40a0ef9c07311f9287143f43d03f7563c1e9927d403748380e8798d55f3e987310078a07a7fcbe7a2fb725e078b2338ce5e3aa0221c2ace20868c90e0f0581)
(br 167
(k 7 11 0x1898356403f740ce739f5d347c4084fd532268f884d156ab99e82703269480cea845c4438bcf153415fc21d643e20a1040c360420c4cf43a8c84d7e1f1050f4022881868061e9880a3b7d292f)
(k 7 11 0x670c9340a028752c57008995c8c81908635b05b2f3d57009d84b67028885f439b86e720e6f2178feff21f10fb1fd26cc3caf9d828ea6abc89ff3ac4d683f9a7ff3cbd039207f25f8a105c6b33f97f7d2903b7f732f8275fb33d1b)))
(br 178
(k 7 12 0xfc68d740be37cfc63e20ece43b31770345ee15abe361ac9ea6ff1b5f70502e6a00f540a0e1483e214afb91c146cfe40f2ba3206171d8010300cec2e7e3880d1903070ba5ee568be6d2e53606ba322043e2be1dafb91c146f8d64011445b39028b66a760e206ee3eb447d40fd440c7c41c031b4d)
(br 182
(br 206
(k 4 8 0x2cc036882bb98ea067a1d82b483b058135)
(br 216
(k 7 11 0x18a5ca94018a874dcbcc38879fcc3a009fcf541f1172bba206c0f147eca303a631de287e97db485d036883b2e932066a00e641e60e00f7033d35574621fa7ed23f2004060080c031fbd500c1e62a079b59a836e906cec2882a5f3d0f0d6f2b92f102abe710ddac640d01033f1ccca1ec3ee7a1b86818263fb6ab3dc43f51946d2d1010759)
(k 6 10 0x55d1c4021e8340c1c0798c8147e22e81694019ed1403810442aaed202809a8035d00f31f701e3109cfd4f40da45d02c0838aed1022ae398eb4946018f883f439cf81351f9)))
(k 6 9 0x8c97125c39920fb1ed2c4464a69d86eb33e88f3b0ec062c84eee3bc0d18063e26e1487a06079a81f67d3bb3c91b)))))
(br 202
(k 6 10 0x69917f4ac739781a13083ae3e2e718a691c4b7480abfa576600c9c035980f598440c3d4511f14d8b)
(br 48
(k 6 9 0x5084497d08c87f2b0744381cbc4c147f04cba5f42e202135c901e6a072b690a4bc1adf03)
(br 62
(k 7 12 0x894d1182cb2918eb2316423169a01c7d402ac8bc6c03c487f3169baa3e239dc45e6a0e31606b341e07ae81e9fc87c582a0d1483919380d071a43e3169a06748a4a2b33a40e8bdf4fe43ea4b0fe5f7120a6293f90fa878bec8c6c0eb89944dd13f8bc730e83ba206978c8f6208d8a20faa0b3d347c42c834524e060e03c9c5e0b6290727030fe4e0571352b)
(k 7 10 0x268590535535dc4d7f0079e0fe4ce463e25e338b22f1b04b41914d0b24611979162f4d991642f7122c61eabb89603cc97a689807f48e6b3926a26b4401c8c7403d796c14a08e21fd24ed200f35c91c48c9c9aee1064446072f033f1)))))))))
(br 176
(br 108
(br 86
(br 216
(br 109
(k 6 10 0x3c2c329f81e16720561e3d795e834be2a0fc3d40fdcfc5121a1fb9f9680bef3cff641fb9f9f88fca287e0bed83fcf07e7ee57ae0bea53af3a032627e1fb948520fd0a7747f4d72b1f901)
(br 81
(k 5 8 0x16c8a5eb8ab12241ccc4e4ec56811f90dfa2a5b0ba1b1f901d7)
(k 7 11 0x17a18c1c1e14574733fa83a7881f5ea079fd75c5416a789be5fbd451beaf56b8fc912bf1757a7e5a025f8fc078a8047f463d70020a63bd3b00400edeb815072e8ba0f729f85fe078ab28a2225441e8e03d60dfec2f1400256ba4c8594a245e97454a92942b37574519cfe63697d809f9683f0f51747d3f2bb113)))
(br 76
(br 151
(k 7 13 0x132a20451bb951dd2440e14574af5452451c070fd0fd40779e7b901ebce1747ec970097ded87a611146d1c9722d8be80d038d8ba4f507dba43c6951dd2b06c2bee97ebe6116bfcad46241f23c5b07efd1e3e607c7ebcaf40fc7e8db1f70783e0248a88fd87a0f00c7a281fa9792078222f42d9d44073de1)
(br 95
(k 6 12 0x7496c0f4da56ba17544961e228b7cab81e6197d933528f0b3a4b651010542e8a94df82b5189314bf7d5ca2416de5339e6203d5f40f14ee7e48575d5e8bf2e0107d0f2fb452b3f)
(k 7 13 0x228557c1fa2ef8455f1743544150895d0d511c32225d9b6c259e974c55c892f4fd14ec00afb9941507d9443c422804ca7ee32888220f4fdc221f75e00802aea22288a7ee2288807db0f10d2902b5e0d145ffcd7bd25dfa2425808079fd33d12312f4acfdc7d11453f1f7)))
(br 230
(br 151
(k 7 13 0x1ea1941fa9eeccb81e7f703d947e40f87eb86acaf9c28878995ae14415d708a1f65167ef08a2d7c9cf07a8fc85d1301f5ee965abb90a25200b08b64b22838cd2b5ddb08b061744d44039e98c6b0f08a9e222c8a89f88630f0ba260d51d7c5)
(k 7 10 0x23183829af748780f0707d12baa2144a44b07b282a0201f3cc90059e6252899907a0f0711e52895d2b1319a0d8f5ccac5b991920c679f67734ca3287882f120543f3af7e2f81d0601022021f60d0be2a0151291f7))
(br 34
(br 258
(br 186
(k 7 11 0xf41f71cd122e9ff29bf41c099e83f0b031f40da518cf289135d5106e6509e78ba8fb278521f7397d00d3fe1f326f0878035131472b92ccc3c21e5fe1f43d4369ca447e40fd03ca31fa1fb03c44c6da78a469715142e99c5f2fb00efeac188fb8155d8f51b407bfdb1f901)
(k 6 8 0x12287818fb12314fa5f91fd01e78a099851c17d8fb81e0e539fc25c815ab62e78631e8fc279e76709223b0fd051296fdcf1f731))
(k 7 10 0x3f450155602228380122aea8802152f8c933cc4a401189fa266400946ac2ea8d8958984bab146c4228393fa113f02d02a23f23ee06d741f8fc8085d4f118e44c5d7510f41fb450718b92e14b03))
(k 7 12 0x4e8c76c1481f841f70c98d584e89ed80f288981e5fe5f80d59586517fb152e561473cc43d45100942508384d8fb6a878bfc039713404c372284a11503ee2a976fd070625d508a96c2b97510c43fa03958087e862a88bfd2e012b7dd7)))))
(br 78
(br 216
(k 7 11 0xc30031f0f300ca42c0797d47dce427a695ce9074fea7eca1b506ae6515dd22fa9fd4fe94ec3343dac7dc02d47b4513f503ef340f37cfc57e903f36a2fea1441f840c540785c7cba0c9943a0a1887d4564c932fe62ea7f82e032fbcf0adf4dc2b0fa1e6189f8fb97206426f9445d0511f9fb829768cec1443cfdc7dc0f07d83ea8151032901)
(br 76
(k 7 11 0x3680994e10045d51312fcdbb6ae0286cca0156c66989eab865052887aae574a0fdac0b82808c83d650327a678f0650f6b151020a1533808fb81e6d2883ee088544cad8e8a31581512901eae15896dbdd0fa5372053723eb02a2ba0782d8fd9da5f69f2e5511f0ba0714428c7d9481f75725647e488b6be13d03)
(k 7 13 0xf27d938323a0a8b6158fd54a8594328fca8d2effe9d015678fcb28ce0a96d943d53adf6000b3b98540c011f7b913dc0b80e798eb802c1b295c570115cca32804ae944b0f41c154f528811013f1f70b696070515b0a87aab85fa19e8dffc040c6517f80457328c5005026b6d31b287eeaf46760a96c0fa87f4555c1443c36523f517734040c651c8062a0ac1731a3011f78f73f1)))
(br 94
(k 7 10 0x4c8ac07a8a6403b9944ac3ee9a0d815130fb8383ee960fb8a57e1eca6cbac5fa056baa218c1c2ff487b2e2818078ac150f5136501e2ea6e782b1ff7d1901fbd6f3758180f3b054ff6260b676df600ea2b6269a2881b512907ea23e6bb281e2803658c43d428a7887462818a22afeae12bb1e3)
(br 98
(br 76
(br 151
(k 7 10 0x43c455107dc45518fb07dca3aa08a1e2a11455447c3347ed14be0151b07d446e73c156b82f783148fabea8ae81bcd0781605a0c03d60fa520241ad97d85dcdbf516738c5b1fd8dee40b19af22a66875151f9207eb24657f536514b98f2b3d)
(br 81
(k 6 10 0x6b1b146243597c7cd1f66f93f06b448d8789527e008e8fc8b61b01f32fb053397406ac2eaf81e2390f63cb6d6338beba03ae075fed62a307ad71e0155d6c02c5cb60a5d016f5)
(k 7 11 0x5101196078f5bfd8fc55c0fc4555db400afd8bfd141fb58040aca4197237ccbb2ab6f1519f883d570d8cb05ff5fd6ff7060283a7aca774a03cda2a115acbe360a99d943bc3ec7e0a078a82ece023ee1760c170fc521ece2e87ae98f28c765f5b07ddb26cac43fa33f103efb2a37fb156513)))
(k 7 10 0x7cdc04de60b984ca576fd0c4faba018cf3b310035fe571ee2bccd5107c3f45d7d034f30072f7058180747fd95cc033a658621fb6e94ec3f0fd944c5c908012baff07cdfb92079e0ce065e6018ff86517404ec01032f9f5bef183ee0987dcad466e9847e4310fb87e55c0cb747e53cc0868c3ea16e67767e4eb194322b1ff7de3b1))
(k 5 12 0x1623ea262b05602894ae8fadc8af6403c3c547144cc5194f397)))))
(br 100
(br 84
(br 82
(k 6 9 0x8008ffd19be1503c0223ae009be3f600b7c4664009ff854010fd51300771d72dd8dbe0d83c27ebb880819be0d83c1117013b)
(br 58
(k 7 10 0x1340f006644c313b03ee27293c07ae8fd8627f19410bad24e061d9a68c12c7fc4c761880e9c60cc63fe06d23ea6d8c47f03c02179f380741009897a7982081b49694a05d0707a080e0f3da5e7b72b)
(br 42
(k 7 11 0x186fddb17e8c8630dd18a3736527005be00d05be05e95de03b603c0f016f81db8820650402752bab2f04e061881e57565b97ebf8cac91881e1ef08b4ea56174fadd2b64a442b37e7c43fa4f518c02df0b63fc074f90fb0afa7842d07eb7441cf310369)
(k 7 14 0x29c5a03de14d07a414d2ba51040edc0383cba82319e802b6197845fa3ded8c746761041fa561c6941e26fbf8ee84187f43f4ae3dc15105da739b93e43ec41e9e1106110abf88c6df1c405d68c0118dfc76c37988a7ee5d832fd036929c389040eddfc3769f6d6e0c43f5bb7e66f8ab13170fe78410fd97b807db8b50406191f2b2f))))
(br 204
(br 60
(k 7 11 0x20d36098a82b44b98cadc711382901833aa018ac1a0a984180de681c0e6f5d045b16cd6df450321a0fb8a80c09686b03c0f9103b8938e20f0b96c05dc2fc3cbf4096adc325620dc4d62782b06318ca7e35e15c442b7e418b5ad05be2d93c5d5bc1808189a7ff0a57e033f7003deb711003073f708bfc801771ac062a1dc2a0ea94f50062a019fb94e221f75e191f769)
(br 78
(br 109
(k 7 12 0x270031ff9b17ebb788069ea003366ddb01e019b3feb80e0381a7a8fe82a530545fb60060edc0354a7a9799ae089dc5f6e299dc011f89fec3fbaedb15e2b1ff37ab5dbc4b40fa806ff36e1fe0a80300cfdcf63fe2f0f6de0cfe5e61f6018f42dd719)
(k 7 10 0x20838821e2d1045e7c620804b61ae825a563217a83fc17aa09685a320d65a1ad74bd042f011fd083c6a70041f5a7718fe83fc4137a9bfb6179fe5d25b2f50ae0217a0eb96b78871152db7c23b8c312dd73a4b62e978bacb6e821c41eba1f012f303))
(k 7 12 0x2dcb72ddcca7389cc64278a62b7882275c64d76f1c505fe0c8ff9bc714bdfec07dedc3f25e5e60651f6508ba0ff01af00542b65e358022d1fee7bb85a0047dc0626804a73fd16e7bb8df9b16c292da79b8c1fe37c6c1e712d015097b7880fb83ee2a9a0340d07148fb8ba0695011ae3ee19a12f2f3db)))
(br 60
(br 264
(br 212
(k 7 11 0x2045d692045d694f908a1e6058ffb4df295487856ed4c8e169451dcbd4412297e9ac4aa081bbf2707dd34541c34a0803bc80e1f6822a34b585d291f88e6806434ba5b022eb487e1f9c974bf0707fbe6b297701)
(br 228
(k 7 11 0x389580e03b89075c399380e8201d04b54c018ff9bd4df450b622038a80845104a40e5b012fd8101f7154d0dc0fb0c878e39a66b2c620e4e0880d1885f58bb1e18838360f292d80bb83b5341cbfe32b0fc2be30087f9a5fd3e48f201d343ecb67685d1ff2fd088cf08021f8a81f63f6b3169)
(k 7 13 0x1962b03cd963ea349dc415385ce4010f3e10adc25ea1c80f8f658fa80f16a9802ee07d96da7842d899da32f0882377681cc40c0118c721a23cf4c4ec0be41d04af3fc1f4481e656038fa872eb1dc7d72c34d380b013754803690731afb15082372d8081d9c8c405dc158df8c159383856e10f696be7)))
(br 228
(br 78
(k 7 13 0x2d85b07df347fe0c07d8227e3ee3b010aedc0023feef92e1a71348a1c47dc064c8ca0807dd3fd3edc4c85d04b4148d8820e3f17d841af1fdfc1e693216a28bfdaa108ad3856158063f4c989b9324203ee5f27e5203c609e0c3600c84fae1a7062ee0b96c7c051c23dc49c388a808e21f74d75)
(k 7 11 0xadcc389589edc39939068219a273f100e0647d7412d5300cdea20a28192fdae8221a0c8a808074103dbe8a079950645012fd8115c5b0c83ee2a9a0fb86c1f74d0c80ee24e079c45ea052061f62b9f96dac1f732c3c1881b88a81ffc9658fc54eb70453f1c96595c194f1f9052fae147110177))
(br 212
(k 7 11 0x20ea8562a225cf5c0322a0e821360e825aa603815414502e1fb0a868d6ba0201d048a2e8097ec080fb8aa686b4514c549c078bd75471151d63fad602ee6f872e91f9bf47ee70bb8d78a521323f410339a98792b5d69)
(br 236
(k 7 10 0x5b80bb9939054c0aa0815114a4b603025a03ee2a9a07914b706c7a0e0f152d9381e079496c312d83ee52161c45ebaa388a87e0197da2dacdc05dc2086e0237f54d6151f70721f676621ae3fc6b790ff088a4d0a4ba6b03a08d741012b69)
(k 7 11 0x41d520c541c4ac56dc2db985b7327137ae820039bd7412d53004032d9140c868096c0807de0c553407f2c620e6a9080bb81c4b4549c329f89bf56e0c7060641b28ff82b3f01c0cb50437c7dc1541310c48404570fb8bf39c18ff9bd535a44c9c8025ea2a4b67603ecbe39a062a0213f0177122061f9db4b582d8035f33392009087397aa02a82a62d953ff)))))
(br 216
(br 36
(k 6 10 0x4e8116cba1916e840b8fb85d4195012f174df1f70fca65d03174644c8ad4df4df2ddb6061776c5db72be7104a13b0e24e07d9cd168206138fb8a83ee3100c2901f38f831035d0169)
(br 78
(k 7 10 0x228ac1f03104011fd0825bae3ee1b87dd3d417158df450080e5d4103084412d6b8fb87d8560c404df4103132de62116b5c7dcfc0fcc41c3fed0413d0f2b0838a0757b8a1fd1ff37c1f0126504b40c3f0061f63f159682f2dd71f70fd114566f9040c0117ccd71f50335c7dc412b2de7)
(k 6 11 0x575c5e770025e0b6025e7737daf984dc5168ba5e561c54c812fd16c4e5a26a842ea096c132fd174b404bc01134ff45aef9e00f14412d0012d2f5f309b8a1741602532d2be7db)))
(k 7 11 0x1ce07dc545fa1f9312f0b4cb07981f701290b724174a404c45b00a3831afd1f92fdb07bc2c90fcc4169e841b73aad958152d9381f71011ccd55d410303c403a09e94c139e8a807d74f50543d833f87d8268a989f8fb84e0106218e68acba5a47411969)))))
(br 164
(br 84
(br 76
(k 7 11 0x2b898d90d1061ab219d5c1a5e15c7c41e83ea11295719c740da504bd1c5dc3d0781ebec370397b9a36a5ea99a04ddc3c2782969573381a09c4443a4e08303510d054265e07c0da40353e2ae06a799c0c5b018c86f9f9c80f5129137701)
(br 62
(br 88
(k 5 6 0x3505be035042cb2d0ea8a10f16d4432818cab682221d)
(br 116
(k 5 9 0x78075b7309dc416c7c41a289d4d3c40396c7ca74a2d9ba083e0d01)
(br 81
(k 6 8 0x2f8be3609c1cf4795b17ebe0e8ff45fe20c1adcc8b63d3b074ae038683673209c49c0d0103)
(k 7 12 0xceae1d0229e2671069e267d50d6f867388a8743b1fd104e23f60ac3ea9e2670f52719c2f0d19c1b3e20f99a1a3f602144a45b1fd5c82586ee90b841387dba43293b7c1e07dcb863c7d43d659d84e144a43ccb079e43ea1e9963e1fb1ee09cf7845f304e7bc25ea09c9bcec5d704e7a0d592ba5))))
(br 230
(br 186
(k 6 10 0x265ca8317c3ca209b9cbc2f93bf80e04515040f2707a0e39a09b6025e7f2f51cd427f051c55b4dd717c4e03a08030d0159)
(br 210
(k 5 7 0x1d3b2ee08ac81e2c8f8eaa54532f8412f70703)
(k 7 11 0x19a1b17b85ee078987c7540ead8ee17a281cc85fcd00c41cd00ea8012995eb1d2ee47822721fecce7899d723c7200ccbbbfb8fa81f5b0290f130f8ea8b72a0df412f3b9494c0c0dea85ee0f8023f7b92903eb35c3fb00b54c5006e4456407939b202ee3ebba16c0722003b6c5912f254df67a54bf5c1f100c7c004ff5145fa1fe89a3fddb62ea8265e1ab22657c451d577c9)))
(br 160
(br 204
(k 6 12 0xceeb290e21d14e0c3edd20d276f8eb290117c82014c8c802996a80fed038fa898df01d040d320c83eaeb65d51f1)
(k 7 14 0xef9e3b8fae582f76697c8e407d81a54a495eb0d50d594f51dced01e539a391baf8874cb47aea8b200bb9fee784276a7a867edeb0fdc9073da1c8383d6cbb9422f56c87ab32a1f53f301b1f9fc2068dc3dcd2646417cd041ea5ee07ae6819321b94c72290f137d))
(k 6 9 0xf5001508eed83d4bc1cc3d4ac1387a81b499e16e56e40fd2b12b9607e95979a75c0997e87603150130151d577)))))
(br 204
(br 76
(br 78
(k 7 12 0x41291d1e80f8fd03d65be07d4288fad78948567a0889c7d1d53410b651291447c040c6b2d87a5600e7a534100818c8088bd5cd91d41029be4e298ce056d9f8883af623e21ed9441939140c054a4fdc220201cfdcf6117f907a820a93804570449c0a0a8087d93ee7b10a7ad78290e8181e0301510f40103191f7)
(k 7 12 0x6de40a4e1b4260a01a540513012f0d529130040ddc0b633023397a09ae4106b0f2d8fa8ac3e30223c3d4358796c7d5dc9c17dc08bc16c7ec7d5dc16c4008fb84c012d86c7d41e8798025200df958a54115c140aa08b60b623e204c54136b07dd620a019323eac3017759))
(br 62
(k 7 12 0x50814028ff464271f7b1019052f307ea0f620ee298a2b4af0978003451f5110a9feb15643fddb7704e321f70fe75c478fb9ae336211473270326406338ad24a8a1a51c8a1e51ccaac9a45917abcc9fa3fd1647e20183a0e02adf085b053f595b11f1)
(br 230
(k 7 11 0x6c895a1d7b116cc5410292a4aa28b603bd1157c4545b11014961f5d55902f5bccbccac018396f8564038521e5762fe0282d8295d88b2b11f10e79e2b05b05591f116cde6b9b12f336c5bb1950b732030521e148395e29783ee09d887c407932b60a6d8650316c063eab2027fa04d86b20f88070f13b1c577)
(k 6 12 0x1f12040047d56562ee7fa05e82060b60a5e26178f8e2899ed0f206990fb8061f60fb80d44030d2903ee03770a459d51f1eb03e0e258fbf082faca044d771d3cec569ed1f5a7))))
(br 72
(br 252
(k 6 10 0x8f0f323cfd4c52dbe80e8fca81fed1fa9583e07897da0f9fa89e79a3e22b3f301d3f9e95bef08258979a3f516ca4bcee9e63547c42f953ffc9)
(br 264
(k 6 12 0x77b91f90b7320305a063f3064668e47ed1efee1a6653d4fff242127f932c94f57d0f5384c500acd09e8a1e5e9fa0a49c0a13de914b5f4ac02dc8031f992f843ffc92f95)
(k 7 13 0x3cbcad3cf24030ee1ebe62b07c4ff45917caf08721c8794ef23ea6a87d466bc83a398f16ca228dfa8de64349bce653d429ebc93ff09e69ea2653cdfdc2881c3c4beed54c9c2063e21ca3c395100a3d6501838277734878fa9c259384be56e407a98be61f515e283975b85dc1f8287e6520f52f4fd7d2546a85b771f53ff03ea263b8fb87ee585ee4f307d43f40f57dc9c3)))
(br 168
(k 6 10 0x3f76c2f1fe8278a16e642dccbba798132f3b8eeb21e864771f7690bcb21e8a77e62d8c87dda43f42f8f4015b9917bbe96e485e0723ee950f30040fbf1f55919a0a669e87a321f769e1)
(br 24
(k 7 10 0x12a811f104c01a10f882aa12f304cbda1ab2f02602ee1022fd2f304eacbc50f085e9e63f10192f1f30320b7b5675ca8f881147dc29030e44d3cc041f70fd4e260aeeb2075027e23876e9c53028ca028e83a4e1e213afbdb9ae3f1325c34e0337a3a38572530f16535c7e41d2fdb72f369)
(k 7 12 0x3843205508f8801ef003de79570050f98abcaf434e75ed097a040d034ed2a1f73fa683ee0fac182a7f3190f406fe6481917eab83784bc20c54dea1f32d0542f8f3055e72466de8fc48fa7006825bc215cb54e071f51f1590b43d019080db6f351c42fa0f8936791447c4b459a7c900c3d2680c1d92018040307b91f52cd6e5f507c0c4147ca9c272d3de169))))))
(br 116
(br 86
(br 105
(k 7 11 0x1232e01d3c42937c533b98b833acd2c0f52038d804e900802caba820a4292b0f479941f8381f10a838286847f6d386eed4b062b10cf681f61b8f9583b99e83b0fd886e5f6659963e8f0c4c61f8fdef43ec4583070cf62bf4196618c8865cc0887d3c47ea67054b0b7971f015b)
(k 7 14 0x3e6719d8b626d0547dc07c263ab64116eb62d96223d2edfa5fa8a11f063fe327a670452b070648a6e03ad868e501d1437193d13734d0bf5b1d0749a5ba0d643406acb681b83e20e7a2fc1d6c34540e87c45b2d27b81f1cf8f56e81dc5052b65b87b6648c4079fa243e26f1e36eac807a29f8644b1879b3252bcadd8898285b1cc5c3473368e82e0fc5c1d5b051301))
(br 94
(br 84
(br 99
(k 7 10 0x18807316cc7c87a0dc1853d50ea582a290d82b06628e8398aa51b87a799c207d988622cf08620e6b9087ed3853032e96c730a87c398ba9977841e8869c5b4b23cda1e8a94c1d3c4070c96cc618e3c41d50a81d9ec78eb997e947d05f3be14f737b7)
(k 6 10 0xea71ff01fa4a55b14dda74f0803e907f06b75b4f11b97b806a73fcba4031fa78a943c1e8fcc7eaa55b190371d0745c0a8eadb983a09e3b2d7157b414d))
(k 7 12 0x551ea00f1ffa9ca72741152f3c517e9d63107e265fa1f10321f1270c4173c13f159e4e1f81c0cf0d380b6e0e5040f0f9a2c178c54bcc5b8392c0f09c1d6fc20284e835fe281b112820507078a979a7896e13cd6e208fec9e6631ea3e34bba03c549a0193d4f32b6dc9eac16c1c960f27c5c359))
(br 88
(br 66
(br 75
(k 7 13 0x16a7b84117a3fc244988837304e2f3e56adedc83a9c1e029270c684dd4a5e67ffc60827ead52fd9fe4ff78a09a5e829e9041c21a72bc3c7f483578647320d0802839e8697981ea7c81ebf9e35f50818f1af829063d73c41418133970a94832798825a7ea0e0fdd)
(br 185
(k 5 7 0x52f85b588283f34c91ecbf2f4e1ecc605dd4b)
(k 7 13 0xa93197c56a7caa6c42b0197c0fb5be316c32830bcec47b1396ec65f973ff03d8fea097e5c078a08320b1ea20fbc83732f3cf08242cd028b60989f15b60386814053f100bca02a7c98e94fec1907f345b77b352c27368b6260fc22081439cd04e82db4b3f5dd18c0b9db686d050d0b60a260fc02eea5add0942398f942ba2f8685b13051fbd5)))
(k 7 10 0x1421103c556e1363a394117eb60bb20f63f552838e86e98add0eb80756e6cf68208b7e2c6644d6c176c419705b138228bbab137ddb80e03e2a0eb60647407150b80ae28641c1f0c8eadb98150eb98151d5b16c15072741d74d))
(br 84
(br 66
(k 7 11 0x1ed5c4e0104f6ec62e8057cef0af6ee641add8c386dd4ee7422b8033d274103f570f87883404bd439ab84c2909bcae7b22d2fd0be2604b17ab9868b9049f542e8798c7b0067a4e820111)
(br 110
(k 7 12 0x209685a1ea01eda7300ebf603e1a09394a71096e6712fd08a2db841228bf6dc5a05c45b7168382ddd4b1069c2d6f13f503d2d5f05a4e829e25c83141cf29c5afa6fb229c672baf93803b993ed4a2fd08a295c0301d4f4a4fb27412f5)
(k 6 9 0x3d80e4e1bae427c573104042db181d3d0bb980a8393a08ff8ce19c5c1f03b1ad8ae1d01c7eaa5338a8158fc7bb19e86703eb62a3a06c7c073d2741d7)))
(k 6 9 0x656c4c26c74f78682208742a02ee97e2d814770c9c411048f208839a4b110b60a411527a315c130977e20cf2995b131ff0502f9a0716c14c3411049f7b2338036741d727b1)))))
(br 84
(br 204
(br 160
(br 95
(k 6 9 0x22790785c073d6f8e22915d7c074f519c644c8bf4938b22e97d084b3103d74150706d0f512901)
(br 88
(k 6 10 0x88745f517482e2f8d8682e0f9137dd6530be4eefda2c83bae314ca63412f93b7c0c037681c5211315b23b32033ae8220b7c6ca120b280d514dd5)
(k 7 13 0x1d27a829570ea8832988e88aa61f619644340707ea221b4ff1dac6af01d4b5e20398f8441319fa87d831692ff48349dbe1493d407ec2252aea215ca43ec413b832b65442a52072f0d0101eba0e67abbda0d83c593bc02831ff04489ed6adb9380f5da15f0443f5ed0341c0fd8543bc2209fa85ea2fbbb39381a7735cbc040c1881bb4ed079919)))
(br 230
(br 151
(k 6 11 0x16c07730ce1ebe01dddc401df4bd4990a40fc2479faa95fc670e82a1a5e294356505be0d8443e41869b2d50a9220daf9c445dc0d01a5236144341c915d2f01)
(br 88
(k 6 11 0x16d2cb32fb854a670f23fc18ddf5cb23ea2c8ac1ec7d41e69e22cd29fd82e7eaca0e0f6ca0f1659bb4be29838b7d73b80dd73b9fdd285251669720e7ea671b)
(k 7 11 0x122399221e61fa0a38a3ea179fceb82f65591740e17644015b111dc543f53847ea3eb7e17b985e3a005d2510f0a21f861443d740ea68041ca44c039fb82a4d00ad8073f70f31ab4a6a8080e03c9c5d015f0f30b6d5590b67fbae3eb7e0d96c560027eb5a2a2f6ab9817eb8382fd75b1d19)))
(br 62
(br 88
(k 7 14 0x1e6e13484e9a07b2ae95316208be1e511b01e641b1341cacdf0304e32138184e29d0b2934138c84e0606a684e0fd0b28fdea9be2f84214d787dba45f190f01a9a15d6685442fa9747fe3ea4cf58ed5d3f94b1122469d91d)
(br 81
(k 7 11 0xe7d6768faad83f90fadf9dae61d3f5003d676a2cfe43ea1e60ceb64f7ef16cb45f3356fb62403ae8beb63b5743cc2cac41cfd4ac008f81a010f105f4a01bf0ecc867ed09642ed5d0d81a0e18c1c3183a7899a66a789fa8f607b1d281ece4e068711103455dc072f0103)
(k 7 11 0x14878e65f1b13e427010a2521eba14863272f5004fe65151cf540d86978b6269e8e838650f0650fed8b0346c0d0713d9a2e878e29f2388b7de73d700ee607afb281d0763276f85205216aea202c0f5d290fb2d8df1b0d0103)))
(k 7 13 0x4113ddc5e060b8980198978db09f65ea1ffa30177670ce221505f340e0bcc2beceb818d70377710bc5ea590cad2d7022aeb23e215d4ab2321061ab2298ba2e9894f6413877660da45d0e9b2150d2f03416f80391026ba1e0997a87d034655cf613116a8045742aae8307f59c0da4190264f1105d13d77297da2c1b5f2bdc40ddc1496c3a0a868182a5d132f012d))))
(br 212
(br 151
(k 7 11 0x3881e71cd1c53214b243ecdc7153b34710f5d0e34ecd078597e0e668cdb94ca7a8ba1f619114b21a364e03734cd052ae1eba3389ccd0d1b01b9a2f7177b42e87d85ee1a5207d9bd380bd465fc8aa6528339a371069e24c9b854bdc341d041d67f9a28cc8680bee65442c511b29334370b13870a89480fb29790f5d01)
(br 81
(k 7 13 0x1c72174af842b2b82b750b5b224893b0bdeb45d16c1f60f3f16e24ad3dc3b03eb405d68ecbdd96038ba1e16e253cc5b752be7054b284ceea63d0683804ee5cd52a209b8aea681d2db98ae078daf8455d712703d4f133695320e16c4421cd224ad75042f878b6ce0b86821ad1d81faf8845643f2f2b5d01)
(br 95
(k 7 10 0x112bb4e03d7c0b07a8b28beae2eb88ae2bbb8ae5fbe089d27f712700f29539d42c710a7297944a88529b544a43d7417264521e0b8521f4a419b83a68df144a5dc5b6707e710f5d01)
(k 7 10 0x1b868651fb0a8446eae9a1cda408ab9b938ba83174371516cbe22ae020a228afd0b28360de68733d068581a3db6aea68170d06c1eba0203c5a7a0043cfc5b1c49a7a0e148347a361f801514f90e226a8f481e79b7208ba6244101a025f61141aa27eeb3795d2ba5))))
(br 151
(k 7 13 0x658dfc76b344b5b83328b69b32abec54152d8cf225eae01cf49145b38e8192f5319064897a8bf5aab218dcc2a5e1adf03efe38b4882b22c857d234c896c1f0687ed160e5ea03c41077f01eed0387d96c41e96915034e20392d8f541f07fa4b67f1d270a25b19a3f642be215d447c48b5544340d8fc62ce14484b6ba0396c7da406a64972228ad8510d072f01)
(br 81
(br 111
(k 6 10 0xad76475c0be0987897aaf8ae8821ab23da6451ad0396c078985b5716c4d7c4bf42f878a8131704c3f55dc06972362faec883f1dae8381f2b5b2f)
(br 129
(k 6 9 0x1b0bc5ea15d4a7a0d595b3545e328ff8ae5eaba335741fb8407dfa9f98fd53c41d109fc7f34a0e560fc67655b99)
(k 7 11 0x27885fa1b67b76d97e3f5397a8ba5b7084b2bada78a95fc5b708512bada788a70b672f0b65e2ff080b2d97a8bf5aa3997a7882fd65a55907689a8809b9f69eae81e95a788ba0fa5071337e1d039ed4b4cc4856e6549d41727ba0c1d8d6d3401c543a25adb982ee25394e3f60d8a817a7d55f27)))
(br 95
(k 7 12 0x4f353bf8a2b2570f7d2278bfb887ea4f129d9cbc570fcbf7c079ffa4ae4e12c7e7f631816a34a12d4451ad670fd40f2fd4574ea6f83c630794575169e62ed3f68711459c1bae772b4ffcb325a7982f4f22051151f503cad3c4d50a8314f78f16f8e26383a5074d05ece07ae80f0857c4bf5aa157701)
(br 179
(k 6 8 0xa29a7ea37d5c63276907eb6020a2be2f93b28bc0f475cc05c1d6d8c5d177b40f035741c1d5b514d02e5f20b988360f5d01a5)
(k 7 12 0x6303a1eacad22f05eb6ea195a45120979683d071cd3f67f51b09aa29f2cb03d074d6303c4fe6138fd81d450fc781f42cb6e03fa45f0f33881e82104beca7127174288396da404bd48309d345e3f89a5e9e62e934748fd41c32aef6f389b8b6fae2dcea2703d059413ae8a21a022f59)))))))
(br 204
(br 76
(br 111
(br 78
(k 6 9 0x1943a32d18bafa27a85f5290fb0290b9fb83a88fb8ae16e05bf41f7ef368c8362d89105aba8948c40782346148a9b55c4eba0422957511f03)
(br 66
(k 6 7 0x1f4068d80a2e3ee0285b05ef1745464051317d320ae222e3ee06dac4532a88180a0c8d5290f511377)
(k 7 11 0x22a0c47c4a9c0f6705c7ef060ba28fb80e038798b712a7192254e0794898a70f0b8b60f344a9c64148785cb62604cbedaa38888ae2a09abcaed606ee0e8521d2282a1a3ee4896c8a1d1aea21a0602d9c0f5d0740f036f11300c13ad4782f37ad6801f58fb84f3dbc4130fc82215b7a377db)))
(br 99
(br 78
(k 6 11 0x228388a1e15ce2ff229c442b5e3ee2b8f885f5911493d403c19ec3283b581e20c881dfe407af0fb0ed1571097220741e92d81845b38188ae203e0e061d6b19)
(br 66
(k 5 7 0x53d84c44131522496070ca0a0a9fdd28411b3f581003cd1104c540a06cfd413a56b77)
(k 7 11 0x540a00683af6210441cd25888674115a316c2ee68ba290f150be5b191047c6bfc0a8f8f581f71529c442953b5c7833a0a9c41cd2588826d60287dc1f7570646c56c604078a96c2e80c54b629d7cb7df3d68b0334e078180ee26b8f05f452d88826d607dc3f454018fee9403673ff114e1eb7db129c6b9afd6071fa358ae2a138fdb77)))
(br 117
(k 7 11 0x58451b0a55d741e2d86c74449fd874650fb29dc21a3ee1142cca2057d440aa94debcadb00b1157590d162692cb281dbf11e8ad5d6c7c40521e07b5ac85d775717a88b21a074890fa8af84088f8a243a7f6ae0bc516bfb12cb2ad8980abc8379a0e208830679225ab9aba1ace45388a287a2a165f8740752d135a2b575b19)
(k 7 13 0x7a56069fd8fd5149b2d9ae190d0d65b19813645e07dcbd14358d67ea1f91ad9e0466c43f517436036a8910d409ec447b151f15915c5b038e8a715ae96c647b1ec7bed3a4a4b6ae3e20397d47dc8317dc540ab2b3cfa3fbed0f296b625a9c361947cd74651135948156f71787dd1431148df29910558a5b8b1ac7d83071d036941))))
(br 88
(br 126
(k 7 11 0x14ae81c28eb8a2b22a53888072d9fd9be28ad8881a5f3201c0f135b9f88b61444c3c0fd53cc545e0fae560a10ceba0832b66b8ad28a915098964e1f91623f6398ad29fd91e0152d6d9c072885b51e35b88217a73f5d5)
(k 6 10 0xa16b964ee03d7cc6df033625941030262777588098289c3f27f65b8262215e1104516a8fd85b51110a9faacb2813051cc5daf738dbc6840502daf43b60284c0bbaa7eb42b277b12f))
(br 95
(k 6 8 0x3847eab27103cd73181938173ff0f983d34278ac9ae1383ab61eb62fe02d6562df14e165903d6c68415078591f307cc8290f2b4d2f)
(br 151
(k 7 13 0x22cfa33f28e81a5e7f6f80e2593d41f75e4881fa4b61041c9fe5b0c60fd39f609eb5e1ac3fa41d194504f831b03a0f18075787d80fd201d04646325addb86d8313febc0ab8f48074119a70da9e22f32bdd218d3b4871af01ed7d20e9056ec5fc6303db4452d9c6a76f1691cada38b9d887a730227ac641b8845a707ab20e0f6ba37727)
(k 6 8 0x38904b66b0da4eee0e834bc1d0a283c6179db89afe0d851db0d2f2fce61d7181a1d2f192b)))))
(br 168
(k 7 11 0xfda4056515c32c082834812bbb8080565114cd5b16c9d5c99668b21a0b60fa305289480d28015f0eb3f115b16c3ea1f802165bc916e26645b3289c0506809d8c82f19aee299dec45e979df6c5444ac4bd141459389383f051480f29772c8089932290ec01291f50722207d4fc1e65ee02d144e4100cce4800a884e7aa929e10bdca929891f7)
(br 72
(br 216
(k 6 13 0x7dddc379b225aa0cad68a5b990b61535ab994eceb5f305b995f70f50e15d2dafb8bef9b5a1fc9bcc16c4cbecd3b6532b0513d4fea2cf080eb64e2040c151f72f98eb03ad41)
(k 7 12 0xfb8ac379b225aa07db8512762fb87a889e1ad2bd43a4f517784334fd5ccab6560a74abcb20a9678407175fe5d219452d9381f68903ed123ee14faeb504690de6c5b03974151b3843ee2d8985d51038cd4822e49b43c537d616da6fccd2e86e7e528d99564140a87b34713843d9aba1b1ad7e0e4e17d436071f719aba0703417f1))
(br 60
(br 264
(br 119
(k 6 8 0x417fb671b8373f05974042087867371480f380200c07ac3f61384eb235fac1359011fd0021fbd91f8c0bb80a0b2ff657026f56d9b2014bf502271fd7769)
(br 185
(k 6 11 0x114343700f58190500d9ccd0d75c081482ba99db6d20e43d9a1c80bb8f209948a2010be061e1e600c4ae9022887881e990a20d591f7290515901035f8580b20a8b34cd013f)
(br 75
(k 7 11 0x6779102130500b02025fa204e2650537c063ec0dd29023f010d14c0dc6c0e0702820ae1359053ac05590105f58138994141f8280c7d80a0729544391b8fc04342eab8ba1f719c66040753415f1224374f92883c020e594020e2080366895dafb)
(k 7 11 0x2a604d25b204816559052050405017ac5d27f96403eb8119c5d816905c0feb2cbb808df69052ba4100abffac229d906a43a84c1405eb002261ff775905d65195145fe5b0516c031743c0f0682032723607ae808fd8024c8ac1401772f55f1))))
(br 216
(br 119
(k 6 9 0xde6cb0061619d140f1013feb05302e16db48ba00d173cdae004a4e46ba7e8fc6042709e4eb20e5d60197d826b242e1011fd77)
(br 207
(k 6 9 0x34b3361ddb624141b3893807270ba070381411442a0502f1058973bae0467690dca2051483623c08290f13397701)
(br 229
(k 7 10 0x548ba5fe5b1dd64140381a0802afdacb6c032e8261ff59770e4030fb4cf580865195145fe5b050ae452ec1a080e064e46c0f5d011fb072020e4063ec07412fa87e74818390b192e87d81e61d9cc48a9c22b0af9c39eb0008feb644cbf46704f64671fd0d772f5)
(k 7 10 0x13c5dcd2408bacab25b05205045d7585d1fb37e807d7026db4836810cb3f148789bb8080d8280581012fd10271328281f78103c4c063ec1f80c891fa8d9f88374a0c994811b010d14c0d81c0e0504bf448a6060ac3cd12ba018380139348390d81a7afb15))))
(br 252
(k 7 11 0xf3cd6499a5611402569f26680577e10586c009580a02b4f09aae1e7207aca6ea2988a7f520807ac058538ff5d29e1ad0f08a010f31481e20600ddc0188867ae9c2b1b065c22cf594dd416c2d1c1e60ba067ebc20798fcaeb43ec0042ddc7705298775dad89)
(br 200
(k 6 12 0xafbaf51cf59960d6110107e02721e24f3eb810fdc20dbb2afb6d206f8d9740f34731fe06c03c075c2e7fc1fc7bc7f9335f7d614f080396ee16c14415d53)
(k 7 11 0x2764c8184f56581fc203e6faddf34078081fd607f09c99a099c4539b29ce2bee0a00ab2bf0f27099eb0f12fb817056900c0f2977010b197ceeb00a56d2018013b1bf9a07d607de9f2ddc6c1c4bf4adc205b012fb2b65c080528958a228bcf0ac81f62f5005812cc7d80a3f12c868a997abce0093cc2e8087883b011450f14d8d829322137ca25202b3d65375)))))
(k 7 9 0x139b207dcbabd0d152f09c275b09c270314c7dc32820badfaa200d9fbc5f51740c3ee2a02d2289742a0541403360c938519b0af36cad21d44103830821a050154401029045466056415cd8144e03454bcad0555a2b9b0549c6502be71519815909c1395cca0ab200de5921f974ad0414f380315db0169e3))))))))))
(br 168
(br 116
(br 86
(br 111
(k 6 10 0x411480ab68900a43a859d044bf4b2cce051719c13055be70cf422d8687f8973386e13051705cce055b31)
(br 105
(k 7 10 0x1cf43a4740387de286e1d038699c5c8f0dcec0b768521ee30e5839eb99d262f185274adcb76cf08e3c661cb0787104e6e903dc5fdec18e6160ff48390603b983e599ff83fba0684f6c13b1054b5b)
(k 7 15 0xec0e151960e3b19733d01c07b95a2fb63341e3d2623e748fc4d797670291af498e288a22d8a1c22af47c724b5bd13687dd042d8e8b61a22832c1e9cf4345406c2ac5b429c1e4bad01e2ae505e6c4b07ba2403e58ff8fc6ac078aebf381105ad9880f1ab0ff87a893f1c5850f42e8701c16728ec0e96b7b62581d5b2932cfc073100e893f1c5b11305)))
(br 94
(br 126
(k 5 8 0x314ce05043948aacb4403e0fd22a27c54105400e33dab2c5733d)
(k 7 10 0x16ec52c83a5b43cb815b703c0f45c52c82f70ce6829dd0a4a6fa0e0f97e90e6b21905eee63143dd6e5d2c058a841ab52cf40f0f41e162b560f83e3d0b01fe70f707f752f1401d054c412903c7c0f2fedd4e160e83ae6209480e5b1f2b4e6a6972e4e1e48a0b25db83fe22ec822c547fcff626164bc505))
(br 66
(k 7 12 0x28422a08a948b66d138bfcd004fd147c032db4e4e2fa28323f133d18d421f80868e63bc7ec22733587889e5b02c4ebe1a078720897d6e94838db5fd2822a0be1602eac1c4dcd31016224b708967ea25d2d69ee98274116f42046fce64e046842da5938788b727c51f0134b0fdd094e1cc3dc5bad4b273d18d4200f73f7317010d97)
(k 7 14 0x721c0e0a1f411e87a01c1493e5a0ebe88448fd54310c9a8545fe692d6c5892d6c7425adab828046b52d6cb103fa57c9c7b065b6b15b136b6ae19bd26235db3ba44b5db3d36225d193a08038b83fa4a77321e841ec45142dd699bd24e2b89c9f6a52f50b75a1f766247fd065c0f14e2e0fe93884b01c07bf01ca7a49c0eba4c44bad5b41d153))))
(br 126
(br 92
(br 95
(k 6 8 0x3ff8a6298b0a21c14025a031abcf851ff2f1445115068e67ab2008e40f98082c2d079c82b7c733d77)
(k 7 11 0x1d07809550e1461eb421d44d2ea850140ecf014bf017db7029593987a7f5450a405f41e988fdd939f4a0e61c2e3d193b0960e6492c141481c54259487d45ec5fa8852820220ddc01cc55a721de480e5f9120fda0ebfaacdf6141f0385e14aca88f40711ce41fe9174f37335))
(br 108
(k 6 10 0x1be0f44d445119c2894f58083d43eba20d714c51fd03b31e35883135c50f57f0e3e73e872010f70c43200994af468e761f7019733d35691bb961ff933babf20985a5ea052267fe893f15f32f)
(br 164
(k 6 9 0x870e5da76e4a384b050f83404ddc5f0a0267eee5bda1446a1f5130bca23ee53962c9a4ee5f50a4f65f55f90bea52391f50f7)
(br 204
(k 7 11 0x518703c2a8f07cc1f32089ae1928e88fa89807273d8040b8f49c00eb8ed79440bc1c22aa43a88f4343d02803221e9483ea9ea51014341d28f4898d26883c042799098a75f8747dc0f3995508312bf87192d)
(k 7 12 0x27ad383cc04cdc2894809d8163bcfeb1525ff04f654c270a4728a017700b8997abb8fe83b0d0046a4e1a8e44e8c20868e47d6242987ebd61f507d444051cc4f6805898d44428f49d94d6851290a4723ea44ba40fa838eca79c0a27652b3d601e2407a703d130fb8387a7652ee1ee07d4446e74c48149ba261d44370886a0e8209841072703a6e022e3d31)))))
(br 121
(br 164
(k 5 8 0x5900e7a08e0a730e6a43837871e8c83f051c8f44e6403e03025a1f97ac43d591f7)
(br 84
(k 7 12 0x7a1fe703a022709cb27f25a06342e6012f007d089fb553ba044c5f7241f04512fa168bc5fc9dd0f43263e1c7c354abceb22f10e3f93ba08bed68c9271dc0664642f3242e3d2701eee310113)
(br 76
(k 7 10 0x77b4d87dc0abd8531d871905c5388af83b0e0a07dc89772bc13190507067693b8c8725913910104ced1a87dba444c385c03d39e81f7071f192709c0203ee1e61d47448721d4480504c2c04cd273137870e90fb989b9d3120e03cc8e721a87d83f0f521c7d4b347f87b881a707aa38015f02e8e3ee239a87de48723d102be0b0a7815f39053f9117d)
(k 6 9 0x410772441b4b4542b22f12c76a843ad39201f6919275908773a12f351fc68d0ac887052f13))))
(br 111
(br 181
(k 7 11 0x168bda42d9dc7c1ab2338343b1f97011c4cec3fce5a38c352de700bce8ed20d79c8ecb0fe97da8a2054c8d407444144c6488c881a1dcb45e0a0e15a7f222070440e26039a94ee80e978ee2f29cb61)
(br 191
(k 7 11 0xbcdd313b87c1a3e81e7220fadd680f3b948b63e0b86837052aeee0b86be9036b4602e72ee2d8f83464ec1d4ed440f0bbb8ee2885cbd9c4c39ad81f8f2825f290f17c1e49d04a2530e2a0c83c2e0ae1ea5282ee2cdcc832cc3ecdc09968c2b52f296735)
(br 95
(k 6 10 0x1487f419758bec511505d9e8c0a82ece3ef0a0fb98546977182e0a89f65e23ee1482e5e346972d7700f1f70fc722eeeb2394b4e616da83ee795e8a8c21cc3d6d52ece0fbb4cc259772f)
(k 7 11 0x5f0505ccd73b24fc3457035f65c450355c0d3f91d7274c050ca5b036a0b8be4068b9887c5f309022fb505a50fc73668a2630e1707811c9178115b2d03e5eb42254542b60f991903bdde9da43d40d3bac8590d3b978c96907e290f52fb5102775937cbd841fc39be1883f489dd5a8bc88310f878a9d120e035441e173701f510f292d1f7))))
(br 171
(br 86
(br 109
(k 6 10 0x2284c471e8a88a130aee8288a035143bcb5144c14bd2f6ddb6696b966874cdf33e85840d0aa3cab0fc76d7cc8f37c3c4229f88c5967e0c4fe41fe3290f5b5)
(k 7 12 0x1cc571fdb52f4c2b50503bc90fd0528fd5dd01f92c22890e0aa14c8317d3b5f318c52731cc5f7390529c9742068b60a731891cec18c1a9ce329990f50ddc5114b41496e985a6101e8fa70a0a146f48b439e43823ba0b8450e08a1e174cd3a1ad131849b34936ae21d370a27a6054615b05289ce84e3045c5e30f5b519))
(br 91
(k 7 11 0x7dc0fa15481e1569b5033026900fbe9d3b48a72729c15dc3d724034bfa66133d320682ba75a3234c34d315130fbd08c6d35283dd3308c7321e8c72f5a321f727590156a02d296a2068ca61505192d4448a828980d45054144e2268c1569b51f72d)
(k 7 10 0x14ead28cd329d29d96a3ee14e761f7691852eee1eb921d49c15a10777553898665c0a4fe6dd85645f2256c4e02cc83f5f0225305e15280f05991309c7dcb50f4be32138fb94e3f370895b05a53b2d)))
(k 7 13 0x692d08a194f15283ed25e09d643b2f54a467e40e6b69967190a69e22635970e650979ac82202979978eedb05da42fa9483245138220b7e0441474ffc19028524e5e65a2da64291453c44c6b2fba0ec3be72d38ce76d96b486a291f8130d6ff6c7f4bed464a393229cb61))))))
(br 184
(br 108
(br 86
(br 46
(k 7 13 0x1b8fd1bc1f7510086ef4014b07a164192d6c1a85b5878807f48081a3b02b7a451f71a8d94a078a31e61e22d85ef4548c4d40f0788fba2859480ab947cc1f4501e3e034ae008fb94bf9c7e98a07f383ef2bd2fb03f4dac836308a2a0afae059c8f9914f57c64a1c2c1ce99144501068f81ee7d16dae39c93b5103)
(br 228
(br 151
(k 6 9 0x3d4387a248997f4497d1101ed63db30be3611371f436611457ea87290f4a21a76049d71d9eb980422a75ac3c491253f624dca7993f6b95fd511f)
(k 7 13 0x1d87d443b0f0d6520f5717c7a191ac1569a3de57a3ee0457c3c45f17c1e7ce03c5426f20f8130517bdbf0727a0eca27a87a505c3d0bc7882f0626e608822260b8fb948581d948085c1da898d6c731a9ea68be41945cc3d0788a25fbf1c69e67d291f70526b08afb0ea25f1ccf6941f1f987a1e61e87a6a3b73191b))
(br 186
(k 7 12 0x7e4b3b934f6c143e808a43434cdc0406414046cbf19da60d1f70546439648523b0320a0d377d1b224e616a30e3583b050fdf83b012f948780b871d9a6695c8f81a850fc81e6505aced3ce0779aa23547c3f14370de1c371fb96b06d7c0c479a8e60d5cc2c7c731cc0c1d97dcdda1fa59be8d8259ccd75c0339613d)
(k 6 9 0x520185cfc42f841485f19ff805cd7241f494f512c224ee0c520a6247dc2f8f9c00c53921600e1e2414802e66a5e851ed39031fdd))))
(br 78
(br 186
(br 202
(k 6 10 0x63f29e0f43d1b81b18fa6315390f41f798f06c1f6cbc80a610fa78083607ac65fe289f4540f143d0fb80c3ec7b9b806551fb9)
(br 216
(k 6 9 0x3eaebf00c29bd0b0513fa8d9b87cd7006a37a162a0a23e520ec161b4ff0c49e1b2fb3701076376321c053b7d35)
(k 7 11 0x18c17d55c2fa8ffa686eaf01cf311ae1ffaf318031ffc57d01e06e103c5431d1a6851a317f8c66aae1a97e313ed793c04570dc353127809ce2fd18c65d9a34dcfb3f10a21f1e8c7642e63ca24b00c512901e718802c043ca400d3fc04ddf6bc052fad63603c52d)))
(br 46
(k 7 12 0x11f71a988fc4679d87dc6a1f887b81ef39da4a68008f9d8d78c74b2b240fb8a8f536ac991a8353107a7635e937c22d9319ca684b17010023ee009d8d46c7418a6839008d801574da30d30b5700934d40147da1c20c3c4ca01310b268fb9483a5103c1dc533be8672bc7b4c7fd914715e4109fc8fa9a6b85f67e39222288a2ce16c5b65c93d6303)
(br 60
(br 76
(k 6 11 0x3386d8fb8ffd790207aae8336ec8053b20c7dc0135170f119c0a8fb85b573b1f8d7df879839008d801311246c9a3ee007644d111345cd4a40f55cce339f8a041eabecbc992db1103)
(k 7 12 0x626bc61cc06de063c6497d2fd1ff01b9b5715d94672fd5cd431b29b64f157033f136c62d3d720cb607dd16cad32ff1a8a269b98f8ae2fc02aea213b18a20636b4cd43ee2a1ccd43ee13b4c0d9d341bdc61e30200ce63fe0f19c05941ccc73c1893a68bf1f702dc1805979c0c9a921946ae6328185717bfe3cfd1f9))
(br 228
(k 7 12 0x4201b781714802363ee5c83e423ca3cc008dd9f381a483129056fc73190023ee1a8c8d8160f71e4840f8c3383d3107a629eae30f31ce62523ee191e43a07544925223cc878c0f724f38d82494be8511f24a7a87949e7032d05c63030fb8061f70b1f4621279cf4ec00c75cc020e9e42231511f4d)
(k 6 9 0x38c5ea3f10423133f775cfc63f2074a20662873ab819ce3efb2f2385c67fe05f3988418a43c43a3ee19172d)))))
(br 94
(k 6 10 0x1b04e3c626786f3030de6061ebc606d9418c647fc0cac0f42ee66a0ed448307fb58c0c0f4c5ccc6563187aa697e80fa883d47e4289495806018fc82a14906374a1acf41e63032b65c5)
(br 98
(br 186
(k 7 10 0x85af0030a9fae6c8c43f21f016ca6c87e55cf744019798353100a02263fe5fa294e718d1d7803851443e8718d1a7806851303d198519c2fc28ca780685130bcee4059e98eb8511447d72311503652033dd92d)
(br 76
(br 228
(k 6 10 0xed44a4149bacc2fa79a81ee77ce1af183e188bec1f7510781f7314f5718799d60bbacc4313741ee311f709f3863c6521602fac1da887b821b94f503fce21e303)
(k 7 11 0xc17e72e6ac856f52acfc4188aec8961b05c1735010ce03560d651009a81e23ee161a9d607bf39d8d948015189016fa0fa7a82602df4e4676f56be481b448849eafa19ebc3d13c91ff04c3e67027920f73de703a3))
(k 5 7 0x18bf427e799ae9e61f88025203d100c9e65fb46007c79e0ca7e2dda3d11f9)))
(k 6 9 0x4c1f7650a3463387ab7a8ce3f20551351290a2527de706a27b600d2449e76d87a8a21f338f43d3a4a3da006bca253b6b92bd1)))))
(br 204
(br 92
(br 126
(k 6 9 0x178f88d8261f5440c441f46c0ecc288d8365b12096515b075cc7c415aa8c86d97a8818f89e145da0622138b)
(br 186
(k 6 9 0x350d404170e2b5da493fb3b452f22f98a92148586f34f9014bee25f46c279a780a05f6b79f5a3fb002b602aaa799784f91b12c02b6ed791f)
(br 206
(k 7 9 0x5b164012d029010385210b6014b0d83bb59096c3fb0893818f80f0be5e6a360bca7694129c9c5b0d4d65202076600564052f0b23e2009480159032d07580d188b54008023f3770e51444a69c0c8b65e0a17d08060197987cc2c81908fa1f5dc3945112901850b)
(br 86
(k 6 11 0x164052179f0a1aea252a10115b01ab63e08948582edd681bb30a411050b7d016fa9ea0180a1602fb51079e4142c5c4b06a1f7050d43ef4216031fe7)
(br 66
(k 7 10 0xb0f4be410303d59e020afb0bcfeb0010b2582ed8de6eb62c585200b152c2f36d8838a069e60880a9900a521fd6b306cdb01897d3f904582b28782e0151ff5abeeb01f73282af9ac3c6c02aab552c0510f222905dbf47dc050a53cd4171301e7)
(k 6 9 0x1122e13056bc040720642029ea0655f5a0c9fc806042706c176c4b6d9f4c58b01ee35c501f1f74902c3dc5f9c0847c0477034f569))))))
(br 100
(br 186
(k 5 8 0x7929b344a08167a2a8a4635b0a4aa9e61bcc67a31ade48f81b6b005041f7187)
(br 228
(k 6 11 0x1249c7dc6c1602c7dc063e00366351b1e42c08a522216fa7f21d6221dc0c842d3d4b41b39c2c01f38f978518987dc44068d8824f31109806a798881d9882030b606994f31f4d)
(br 60
(k 7 12 0x241bb69c0c89c4f010520392ee3f21a99203c32ee69af2781b7c22c0dace20443682a605e0da49c0f9083b8fbd793c2652025a0e24e010fbdb81f76f5d70041109ea8fb321f4440ddc4193c0c011f7694d)
(k 7 13 0x76c5884631081653bbe490e8b1089ea99226c5cc85a0025bc64202e5b3f96905202ef926a103b6d20827e26f5314bd5b6ee0ee030b02018df03c503e3a2917690018c81e02ef0a01adc6f81e28013517691fd2d1e436042f23fb393181b7c026f006ee6362ed8fc81b391485b1dc67247c06e3c1480bcd9a24508fb8b66a031faf32f5f3))))
(br 68
(br 151
(k 7 12 0x5ec91f0f57c77710841d1f730342632448723e8a05f0a59a2da4742159a2c3505be0cb462dd119346ee7f04f5218b117c63f20862cb5920fe724448b0fc8ac0ff6887258c2094beb487688e49f40d1ee6842291ac7c3c414b5927)
(br 121
(k 6 12 0x579678a9431e0e6ee1d1910e2f1345069530f8ea0821cbc4c3a320a165a45f4265ba41eb481eee324e6a3589c0f93a84871d1922516273202e94ed1f07ca604c641f4905872b)
(k 7 10 0x21d6421d6415422607c5360fc9990b6c91f2b04c2b098282d965923e2191f3244684bcc92848a8f1907435f4938732f938d3421d191cc017b452e7425e6a0f88a74a03ad34aca1141a0aa107904bc509061c050b192b1b)))
(br 76
(br 170
(k 6 10 0x11420c48ed2703556a874774f30d5af1f70ee531f7892e4a63e22798ee534f52681bc8298187c7ac774f303e3d69a6f8a60ffb798e8a7127f22207c5641381bb800c3c546b46855313)
(br 178
(k 7 14 0x5f601bc8a3da00de4031f9f91523e0bf69da439580de4bcc0a46e3fc560bec395b76c7f8a91b2a47c0097d8baf9f3808d1cfc8144a4b73f25fb64fca985f65f35f98170d28a44b61fa8068cb33f221cfec148d8b63ef2178b979f39fcd682e3baf98770b01a7a9080df3c7f82fb4fb9c9fc81b739363fc0dc094cfe68c35043a894b798d95816170647fba3178a2e3771b5f37d)
(br 173
(br 149
(k 4 5 0xbf29858284907484041d8771)
(k 7 12 0x92a908a0642328294155032e23a04e06eed69e6056523ee1f10ae0235a281882209455414d38643e2031529c06d75e105540d00dddad3de42f70d4fe4034d11fe16c0fac2ca953816527f35a0580b0113819081fa8c87dd4e0f51d148163e21c6fe4720792222da041a0f3344ca521d01a8236d6c147c46b03a02b66a2890e823ee035446b45269aa3288ad6525b01032f))
(br 175
(k 7 11 0x53888842c3f929c343ef3935246c06c141e63e20d8e8234e7f605d0f7e1d04442260b60a163e3aa0141e602948963a3c83cc06a0df8747dc14bc8f88d95801e923c3ae90043ec6c00a7a909a864979e476e4925f46c418704e364f5385f44f30014ff0fb7dc9110e46ac92103)
(br 171
(br 182
(k 6 8 0x9f47f7d60b8fa790305203ab1fe0a554f2be66a80a3e24fd80135452909c089c8081e483e21e4f44539034f5)
(br 185
(k 7 10 0xe1298ff1fcc288194c3e39fd67587b4e1c3b73f21be8bb6533ff293f93ac14784a4923ee2480529eb130cf3903708df6683ee739fd69ea38445130049207aff847dca4fe5f46aaf8392d8de1eafa75ea818010f0a2020982a7eddc2fb0d505130fb9fc80a02a7bf5a680fb394529c9)
(k 6 9 0xa429d503cc06a89497801351c403abd22e3c8a913e57dde42f5a17c2e53920021a3ee13e9c1e632fa363e9aa0f3bf0bc7c4710387)))
(k 5 8 0x1436028881ee13df42f1fe2a82f72be614802aa0081e4801034f521))))))
(br 88
(k 7 13 0x5b15835c90110bacf59dd942b039510bed8b21977c92f0b0154e5646b1e659bca2d7c2f5680533af8f4adcc02cbd461c6c2f0b632277293e472e639d99d62bad1e48420ac83f2ef92062d80a5b5505e110db313c061cad8b7120bcfdc228ff3b85b11eb0bad0e4738f3b87e47359c90d57f31bef5c5b59eb8b4d)
(br 56
(k 6 11 0x5f300d669a09c3d725dc0e8fb831af9ed9087f25f30291f9bf8803455982dbccfe413d38ca06ee1eb92d21a80cdb1d409b63501d98061d0e66a031367e23a17cae076c0f577c92f)
(k 7 11 0x192cf2fc4f3ad64958eb1f07e75f64dad10addfc0aeda21c2c4c131147ceb47f85d6ace4803cf59b240344875898885d6a6bb83f8f5d6a048b379b481308a3fe1eaee0833f90f51ff03d87a8ff8fa2a05a724c91bcdfcac2f8d80a020e87a80e737b63e3a20868188105c342cc90b6731d00c376cee3e3200ecca90285222170b132f85)))))))
(br 132
(br 186
(br 98
(br 208
(k 4 5 0xbfa6e189d43c81aa8f837c9019592d7d1b)
(br 194
(k 5 8 0x1c9b8d40083664e2050b00a479e858d4ec3b7181451029fc2881f28ec5b4f90b1f)
(k 7 10 0x2166c33925e147c79206e15f4b4099d4750f314e48053b0f46df5641784ef42f09a28ad4ff33e3c0d082df220818aacbcbf88139b17c16320997f5faf20040b5605e5de802898c80a4e8f80a583c8186c642f571f10bcf2008152c0faa8faf29e607d547d7904cf2de6ff608713793f33f9839555e82a3089bcb798791b4f3c959db)))
(br 94
(k 7 13 0x9c6cce52057d19f575a17e8bfab21790a0320a3f63086cbecbf43a82acbe8c2165f46c03272e65e751f5fd1ff6f307c573b0a20601f293e43ca3cf4ec0f8a942ce05870b310b671269547c37568e91120b4a192fd7d1bb906c26e1072061371185c28906dbedaeca05994e21d5441f7301fbd1527032f304c5f0a0f4fd50e451c684af0559c5)
(br 66
(k 7 11 0xe7d25b5715c0d0101b228a06015cc05188e7b63f20d1c45b7375a50d71f901b733d2fd5702d7e030d1901402a1402e4d5ed8078ac20f5e4aa35879d8997882068c826488a8825e8a055941ccf4735ba12f0b05b7305992313b00d84bd5c3d0f6bc3d191b1f1)
(br 86
(br 179
(br 194
(k 4 5 0x19b91e7a161ea3c1d0fb35)
(k 7 13 0x340f0538c0d97a87e81ae101dab3f1709f985ea1fac22fdc3f48503f7872402ba80a5fa029e41e5afa3fede603dc1e87bbf987e87f30fd1f98b6afd0b6de61fa16e6c025ed09db7e67e67e207adfa5fe1b13dc00a5af4f25fe1b2f55f3c903f417c8f63dc5b06af9e7d681a1e8b415f76c3fd8bd5fcc4ff9f887bb847fb0f5fcc3f4e3014509f8ed80a3fb3f997a87ee481a03c746c45037dc5))
(br 173
(br 151
(k 6 10 0x510c8353a3af280bdd25aa3f626d5c1a1d2fb510ea92d513b365e6e26b4f90e22a0f70781e5a61033dad50fd39)
(k 7 12 0xe9ed14b996c5b0103a021ea035ca0a27554b602728a2732ba74872a86ed805ada7c8ae0dafd03584bce6c5b43a2d281516e848ae60b742161a3e20e5cc871d10e508a11fd9fb18d3aa11cd5fbd6f6c5b16ebf4bcd0bae21d3e48702d7a2ff56ad87e85b4f9afd2f519))
(k 6 10 0x7d07c43ec1d6287c52416cc29142e67a162a8be72315f4a45f05370f5421e898344107872295b1e9b8063d4b610aa61014d4040571032ce50828d80a2f70dd981a054b0a262050b87)))
(k 3 6 0x17213c9ef5ab9d71f1)))))
(br 206
(br 98
(br 200
(k 5 9 0x4f32d770587f359eb01b353b1b63a5497c8f9526d90e5508f58fe829439fdd7a8ea13bd0b4f7)
(br 88
(k 5 7 0xd66c3b5f0d5040c0e5040c518706e728f1aaf8d8321ecd40a8fccda888735050b)
(br 60
(k 7 10 0x110f132bff8e30300c1ee01a7bed86a7d1488f4f71a8198979803af29c5ddc4f0ec4411ab0aa189dd3fc3b2fbe3a70873b1b05949c67f11f43feee1a89ea166204ebd4727703ff39190d66a8adebd6065a05aac0ba701a2d190306e3607885f181f0300fb53dc0f138e640b27b9d81a06fe21ac7c1a014026b1f0f308a6d1f0594f58018f9a81427b88854036b0b3159)
(k 5 8 0x8b0a7fb3b9720c42df53d5c61f89fec0ed3f23f255a7bed979c64f7691fd))))
(br 82
(br 200
(k 6 11 0x8723c39553b05b573a9a84f573a9547347d4cfc8291b16ea43ddd60fecbe4872a8ba7b8f85b2fe93eb1fe0fd0f705c2ca7ea3e47c42f138a4eb032d02e1a751659417133fd4f70b)
(br 88
(k 6 8 0x22864571f90f5a31de1578ebf47e415c7e5943d5a409978e6271f9db0e6ae6d9bd58a1a014fc4deac5130143f11f97559)
(br 46
(k 7 12 0x29d44e76358fb8350041e23ee361947dc2ca45509c2c271d86b57138df18161ef4e05972bd4fc83e9f3ca6502df4098583ce4138f8ec1f96d83f2d23f6064ff58a755917df18dea07fdbf40bb3bfd114b269c5065b67fa2ab549e205d9d1a7b8364f9034e4613b0f703)
(br 60
(br 56
(k 6 9 0x4f5cf315d3c43b0ec9c17573f32bd40beb02e3e9ffe15fd15c019b8d8c66a18e75541c81afe8aa350115705e74d7841ee7e73f20e73a6a4e85b59b185d5cec598ae774e1547c7617bf1f70fd)
(k 7 11 0xd6704e77061a94e733b57006222a8062a47f79d89808ab8b9c60d8789481b6f305d3d69c419891f5e02cec4c0cb4418681f30fd8898c2e1ccec075eae02cfc43b7302c1f7550301fa079f981e7fe76008bd389ac816ced5e6cca27b8b676008b8984f0d07c9e23f30446b088ff9361ff3f13ff02e3fe8f54f7570ffc9ee1702e1ceb718aa9ee7626b27fa1c4190313c5))
(k 5 9 0x754c91e761f71b65ee66d885af0ca3b9f50fb89b7a87e4e12f03)))))
(br 66
(k 7 12 0xe6753544c769ee1d8870b17e89f180589d5b86b4bc3980601b980ade2c500cc68d5aea628061f7a356a28769b368da1ea16d686d1f0412915006be201889e86a0a1db78b79832a7064d47d1af8c9ee08b28598d1abb483181636479d978360c858ab980d170502f73a10dc0cc5188629ee2a8d42f0bcffce78c2ab9f585af85703411f1)
(br 78
(br 26
(k 7 12 0x2a42cc78c3ab6914063e9882bb68028a6a17d81803351942cc78c08aae75197143c5d2069ee1ea08a031d87db7987e605c2dbccc4369fc55d3a450f40ca7718fcd5fa7d314f508a313b154670b022167f231034f70e6ae0a97c4d6292cdcc11033503e06aa6a8763f62fba7e1a30853f9e1ad)
(br 42
(k 6 11 0x2e6a63c2e327402e3c4360602fbc2a3eece1cc7401968030fd1f95700674bc064bc3f40c9a8d54e8b80f1df98fe84fb1d0161f314f1006ae19418364781a2f78657904e068a2a1eaad)
(k 7 12 0x2f98af4a3fa1d5b48a1ea3a84d2ff07d98b168c0bcc9b4663c208a22a7a87a81f7105a7d47d1b5f3e9e3062c506cbc7f433d787f4654d179d1ab41cb68357f306afe63f68f45314fe61fb47b287a819c2e3011a3572687f400e6c02731d0e65faae5fb61168ce3bf30165febe66209c6c4503c53b016030f55589a0bafd00cf62707adc84e0187a8eb466237a84d4f71fddb1f1)))
(br 26
(k 6 9 0xc45483a5e66a7f29ee3176c27b8598f182a628fb0a6202c5aab2f50ec2a5e92c676d3dc4b058fc78c3d4e1ad)
(br 42
(k 7 11 0x6a624f57181617017c67601a97b6c54f717c0b010170e02f8cee7d4db4f72ff1cd4a0313dc646c5b004b6009dd298a266287e43b62a7b8cdf98fe82604c023a6a0c818870586f14058981d45352d0ea6a3f3c630a6429428361e276068648a061ee02b7a06a58350345c504c9675ab09602452d4f70f50b40aa76269ee2ddbad)
(k 7 13 0x718a5098062ff02c032f7af127c5725b06c7a7b8b6e3036940587e8b60d4f77189df9ed8033ff3ec28fe82a148998a09c28bcc0116c3cc529ee1d7a4b7c66a0a84f1c542a28187a809858004d47415132f103401132d4f7dbad026751509a2a2f882e60587b90e1a85f1ed8e63985e2d098a8f5451f1)))))))
(br 216
(br 179
(br 170
(k 5 8 0xf39039315f11a5ac96ae0103e3d631668635b394d)
(br 212
(k 6 8 0x1c206550e6012da69a8722103ee9fe628394ff773749758d98a690bed8aee109326209a07ad641e4560407d38920689772d0c40f492f0b)
(k 7 11 0x21c0722008022d87da2534d43997c4bf43d153584d9c8fb81952390a9aab6ca4cbad7e812657ed22d85d640454a1dcc633982a35051fd6847c4bc2cc501606620be363a8c40f3c3d06a7adf6be63f215c5401f78547ec5f61ea0c5a433c035f3693104facb604fe09b542a8100f1403679894a01eb5921)))
(br 151
(br 182
(k 7 10 0x62006e5d62fb027d631a3004bccb40e47de43e9a8391f3c85988e93c9d7140faf9988fc81d3d06e8a2a0f4d428a7c8e47c7ec1d2fb0f56902fb69c5016d262fe1b8a4995c8fa3237059e839af0e4647c410d59)
(k 7 11 0x3e9b8392914472fb1203ee161cd8a4f1935310dc3fb5fd03f71914534d4510b31e5124388598a7c9da5b1e405a89c5d47f6bfa2d9cd4e3585989c8f80c8bdce47c490d43e626e4c8391f710b87))
(br 193
(k 5 8 0x52be5521d2c873706e2420aa96c710dc38f85b16d7f47c1f1870b)
(br 207
(k 6 10 0x1d20762ce55407c64d5d30e0a23e6a0faa81f35e9258091603935311f07c62d6d34409d226b22890e1ace47c6473e9350725b8b43b281ccd47cc4bc17010b)
(br 109
(k 6 7 0xa4459c83a354b1ac2f9c80b3c6d547d1247c14ed9082e621ace41b15009fd80118dace46b4586f346b31350b)
(k 7 11 0x7e1c8b0c716098c61f15009cada683e9ace4a4395cc38d8aa963e9963e318027f71603c523dcd17c015f1102135f15359c9087ea2dc482ea105c043ecc42c14af9ac0094aa86b693a8ef3a14c0801a70e802521ea3d97c7c43ec01b903cdda291fe9))))))
(br 246
(br 76
(br 151
(k 7 10 0x91a3774f301ce7e2b484f3c52f07ddd2449598375913a444c8fa6a79839810e5a486e4b90163ed732a7b8195b2ee161f1eb3ff0726e03ece4d40057f6270fb110e29f2391f0bcf310d455439b83911248328fb89c3ed0e62160c5a45502c1935cf81217d)
(k 7 13 0x50b0e8390fa74499e49268f880b0fb12f5d523ff01f67ffd6cf062960ff483e20fd39e10114f310934e40126f4dc821269cba40f30b7d3500f35f2a934e49613e41e79e29ddd24a75fbe858fb85501e6330e4d3904e26438c80f9a8c80937a4eb21f852ceb10e1e79e7d0b99))
(br 86
(k 7 10 0xfb5663f905993cc44c2288f818f8f08b9072226e1c8f8390fe2ae5840b7d03490033faa042c3ec35058b806b312cd467c78fb32170e0342d32058b6c60029ab68739350510fb19147949f239031f31)
(br 126
(k 7 13 0x170b31cf01a8ea88197ebf8e16f35c85f858fb8e60799cd6cd413e59c51110b03316904e3e0f87e4138fec9253cc0304e3e7fe0b84e3e9ee620062231248586366047ac63b2fa006d9a34288924bf08988636600cc47f3c0198806921eaee0631feb593b924708f9ae0e93ff4fd1fd594f3b9264c67301806eaad814e6b277311f1)
(k 6 11 0x1f107c68c2cc5a40f500b3103cf00298d1aba6418d38fb81f55cfe650b3103693ac05354fa166275ae40f4e21606639f0207c0c355942c0b0331104911bb91f159))))
(br 226
(br 66
(br 210
(k 5 6 0x576907dd6b9ad003396100339ad1fcf05741031f1)
(k 7 12 0x5d680b8580043ed6d348f1fc3e21f6166a0a4fa160605d120b87d81f1631f0b07c7a407aa629ee006e93ed6bf8044a53dc2cfa0c68cfb5b0200c7e640d283e9ee62b91f1eb27fc019c908722644cc39cf5858726d811d5eb0b4ff00f846043e3d6161b5a044fdd0e02e040b2d217d03ff39351e4399af540feac790f329fe1ccf42e1a05f7d4018f30fb0b31cf))
(br 86
(k 7 13 0xd4730d8f882f7e50add5e14f915bc2144fdcad732d87b9c8180b822729a260d836e633cc534d4710e682d207dc66c388a834040ecc0220692398e206508f8ea82e520fd0a43e25a626280318f547c0b9a80c3ecc53dc0170d3905ca76eb6445e9cf6d8a62afe8063a8885cc41300ef4e60b82efe6635a1ee1601f1f103e175a1efb6c50067fe4f7314b)
(br 76
(k 7 11 0x3ec84639e074458bc20aeda9d1d29f5c64188a8f418817b31d4f90511bb91894eb84f73e8e4cb4e1d1ff1f71ec2f888755c7c5a4ad06f3c3e94b5c13dc14fc407dd3dc2f5cc4eb5680c85a7bbacc47fe8c18a7b946188f8b67acbccb90d44f70b316981)
(k 6 12 0x36c7e26793dd6fae7f17f427db1849ee3ed9dc80e754d5171fcc442f3c034f731691c207bb081ee2106a194547dc3e216639e07b8fcc354f232b7997cc2cc73e8c0f702c1ee621fad2188a30f769811f9))))
(br 147
(k 7 11 0x2f0f10139b0b1a62cf41af483e8b3922d2c0f8b4a6c2d9c1a9fb8260997d8ca13110b06aae4587c7426722a00b9b5f9dab8aa6113775113ccad7902c3935313083e316e604ddcd207b81a228b3aeb411054239fe623e21a8bcd20235a1635458f89fb8310b13ce3c418f88bdc0f8f8c7f086a8f82c7c7afa44c8f8813773541a3e22a068bc0d1f1190e6ae1d693963)
(br 151
(k 7 11 0x56a7f28f82676002921c87b81f13f8af5889d6350d9852c0f888c487918f28162f74f90020d15015cf2f73391f0e1771338411ebad01672fa3ac2cc4ed44311d602d257ec7c629f202cc5f408a9e0eb3808454f9b1f016ce1153e6c1513113971)
(k 7 10 0xe42c1a9db98f61e076720a27026163913c7c13672880fb9fb8e4ed6609fbc26160a022e1d8221f98a8f88068a8f884c0e8fa2c4b45ea84c748fa2cd63c31d699e62386b4e91c98c783dced793b733d))))))))
(br 216
(br 100
(br 228
(k 7 14 0xc6322d0306b0e43831bbd19be5a42062a9581ee1c908d42aa09ac7dc292b1b3710e364d21caa5617dafc4e2da6818f800bbaa80f552d09d42360da84025603cd25960f70d5f41caa8d4c534ec1482e62aff1a406908c4311f9770798b6e60347dca4bec0fbb5df8089c398e7ae1f72fa10b)
(br 212
(k 6 13 0x3481b44a086a710dbad7e4e204a4170d868621ace462422910e3b37eb0369e5f6ee025a00c6a360dc4836353b4d05b3521c365f12be603cd4aa05c3841291b2b)
(br 220
(k 7 11 0x4bc2f690025e004be3d401f49d25ed2be618bb44d5b09a5e698f52b0c4532049e175f8798023b4c5a44153030839a01892d0030238805dc7e4008bd6ddae07a6276ee06a62768b694da3)
(br 186
(k 5 6 0xb6550b74216155047a360780f7353d18d6cec50b89121f4187)
(br 242
(k 6 8 0x1ab4832df0e40447abbb176c1d8026aef463f20027f70a05c06048b22ca522d21db540135a32d02935012f)
(k 7 14 0x25a08312901032df1389e02ee3f24489e3e298c400878d44cec170fa2c6fab87dceda53406554520ba71ac3c422e0d4e3f60366e1f07c2dd48b1315002e227a0aa837016b030abbe09b59d8017105d04136b351340207dd344101295f80fbaf5b24a73103d52d))))))
(br 48
(k 7 11 0x408084d1d0840d4e109a8298106a0a3a1580c346cdc00a269a0143c2e02aa03c04d4068083a2f87453020a36760994c06cdc1b3501810bdc1b355f306cae24224530243b8887117bc7dc894389978281b17868bd1f714e3ee291fd0525f7b22f1305c3e60285e3f5d6bf01f79fd9f704dbf417194f10ec1e1b2fc5e3c4099bf59e0a0d5981010b)
(br 36
(k 7 12 0x68d46c0d3b0100ce7890a512aa0c4541df38c4043102fce3101aff06431012fb0021e3d6160c403eb2702ece026b02104561a05c05940b8683d4564e0d53c4351701b57828acd8aa0085b2ba83a81a326e4e44828895500c2c6acf01815900a7201a9c24948d9b81f7051380fb0c82ac8438fb80d9c2043c47dc14042c03ecc42167011381b51053569)
(br 178
(k 6 10 0x6c9a0586c141b055055940f38c4a6ea084dc439b8762e1600cdc6c0d9c8c4d4041ab798fdc6e21a7)
(br 171
(k 7 11 0x1f706d14bf0367ee5204cee9c14a71ac52a713f5c2eb206d7ce37e4e0983f729006271fbd60340c525f60c40c5203793ce31aff00fac292fb8106dbe338ea2b5fe1d2ea525f615c56fda413188a429151dd360f12bdbf414170d5901)
(k 6 8 0xd93814a88180801029c81480aa8021f66a76188340337e94852033504903ece4340c773798fdca46c019d8845f1358824f00b5e761f7551ba737))))))
(br 228
(br 92
(br 126
(br 60
(k 7 11 0x73ad17028d68a8f88d46c0280815b734a88882e0adf46c058188d9807ea8441401525de4473353ad960a57c40bd50f707ad20e45ddd279c0500a72aa1cc142c51399abe8cd2482944c4ec0e60ab6020881a6975511f)
(br 48
(k 7 13 0x98b86c19d440c008c40f1fba3cdf4a44c440d9a801110309d980e80ad83d45b15d28015b190ed4f91ca8818f8e1b72c9a4014056456cb0af876c05db8e6b3d6068720b1ccd44ddccb02e023f565f585b3505c6d521ee6f8f40a93ce00a72aa01858aa6afa0f5cc0b3b4e43d2b51313b)
(k 7 10 0x1647c46c395440c440d9a82207662dc7fcad1cfb40e5a4056cd4591f1035691fa805440c7ccb70805590d6dcb71700447accb2dc2ecbeb1521a1ee03d5a56e93ce0580c1eea9abe80a00401036951313b)))
(br 186
(br 161
(k 6 9 0x3593c1f02ba84ff152abc859c50be45117aaf8bc9d43dc1f07cb2ea0fbcd68557937dd40f75910b8a0f6176cbd7f4291241ebe148580f292f9d8520e8931eaa305377d)
(k 7 10 0x12332553c9b80932370b8707aae1441a18c7a8081eaf2201f065f015501e0a1b924f42cec1ccbc9e2dbaab8ea019b80f3b29010fe01050049d54266bd54413e544c428a7cafe9b89f2520045205e7490b1f))
(br 86
(k 7 11 0x110ec3e021f76c2886854c4428342a629ea1dc1a7607dcdc7f9c730a4732f3db0450efa1ce14291ff2c988624910f6f1ea1cc643b4389c2f381f147a9647385314f5052140f590b2629ea0c87dc3e25bc7a8be0f949ce179e842c029d8051442e476cfa4f51b)
(br 66
(k 7 10 0x1880120988199a3aab80f29010be43e27304400979ed8220fbaf5d699a737d1b1040fd69f43c1f0680802ea067f21cc54aa1555d3e41e2f9cc5202052ea03c721f71a9bbef580f31d53e4752a67ddda5f6be26b0f71be7)
(k 7 11 0x37c0a1f14f9004a47d1b08f1f7014ed241ee1241405cc43cc5202160566c150f107b8826207ce004c41440482620042d240d3d5a414f38310f34f51f5ae8103ee920f73b82f03ce362bc0445810c5a408222621f011040085bec086249694f50385)))))
(br 100
(br 186
(k 6 10 0x7d2905801413705b0d97d924745b010a43c7c124de441d46b2da3179b4938009bb885c38493d3b)
(br 126
(br 60
(k 6 10 0x1c49c022f5b76b801170d8925fd188887d1b004061311b30047c2b85c3d134907b82606abbe8926276ee0f4d5173b1d43dc497d0923ebfa0fb81e6733903e5f6cd033169)
(k 7 10 0x12289888068fb8d80f703dc7dd3cc44018898d98b6990347dc31031f0160353fc1e67292098bc3dc0683cdd6726f96be8726276035241ee7d1887a1b1c8760f9fb86e94d4411f701f111df082fe70f70765e1c4447a1f6931032f3))
(k 7 12 0x3f80094858fa3603d1f74907b8160f8bec0cc5a40a4042c411d8d46c1dc4f81010f71881d1806df0341b1042e7f65f5770630217690185e7035211326e11109881816fac441c8190be87101310b4f52d06c410181f0c63d79f6c4f5062063885f3c2808361cf5c711f70ba12f)))
(br 164
(br 24
(k 6 9 0x3e21ee1660424f38925e659693f90261b0b226160a04c142a0229c1e161ba101efb64f509201508580f9cbccbc2f31647c50200474492708292db2f3692b)
(br 36
(br 126
(k 5 8 0x30e63ab61443dc4d99d23c3b60187ee5a40566944078ff68510f7297f)
(br 186
(k 6 12 0x797d081ee0dd3c3d5b284e4821797c4a21d0f3479a48a1138d84e078ad27384edf7966ac8811022af21e40a89421055c06d2811ddb)
(k 7 10 0xf7003157907bb4850a480fa10f70b01f0f72480819780b034043dd6401ac8d2eb7d03e0601a14bd253d48131401a481f015087bf39787301002e63a00c04341f1a140ed83d0f7145c27ddb629720f707dd246cb92480149e702a025e06d22847d07df38f981388b8455e403034a404790c834fae1a7593f9)))
(br 76
(k 7 11 0x43bbc7dcbf1304c72e20eabc6a1f70e41f7492043dcfe46c140fbc08347b7101a080a25227ce1ee658150f16c8ff8030b07f5be822d22288ace0d035b40fbc08a80a265e015030f78100c340313770105e3a365dc5b2f450a40e8a7541a76b3134d)
(k 7 10 0x4d00f74d1d3fb485fa5981125b60797a3ade20ec3ced3ee580607d6c04130f99343c3dc018e9fc011349e72f14203693b80a43c4c2c3606a08521921dc437425f8a3845b0f707228adf08a2ed2d87b89a6802865c2b2144525b0f7774d7f0e7590f7813fd))))
(br 48
(k 7 11 0x2098363a2b0024509a69a9d831030ee92364381e416f81a7a8023537c6cacdc01a090e1b05008899c878085e044545e0d8a6aa5f5691d1544d36cc0193d4a73600a4d151f72f0874db94bc14316c93d43b2f010520a9a26188311f7291442e1a188fe49ea0b0235854034f5269067b6914e0b0213fe3f41f72fb2f450b)
(br 60
(k 7 12 0x54d1583107dd3d44134964ac0d4e12414491f71dc920614958d9b81c8fb80c02cfb81ade6563604476133840ce69ecc2b0183d3201f02024506c9c3ecd4871df2c1ac14025f6bf49188089fb82a9c359382202527f207a1e61e819d8523629c3958154e7ac441e81908110a89c0c17dcc87998a7a80a2db38511500b29064f04594ce1a2d9381129134d0b)
(k 7 13 0x42baf4345406cd4dfa0a1ce164113b38322b874b6193507882f7b7c139b82c030f9bc81f70507dc060227750363ee07d9ade8ab48061900aaf159b00594156906a798302c0b151981590363ee031a81f71b0880617310b06205690140d512f3b4d))))))
(br 60
(br 252
(br 212
(br 92
(k 7 11 0x35030d8be1882829eb18808587553a246217ce0011f7079b8d40c249b8d8ea0ff80787881bba485e487603ced0e161d9a89ec5014d2ea36560b856360145c3d03c156403418be4551777351cc6951044263b050b4d)
(br 100
(k 7 12 0x3ee1b3886a7105f5afc9c0d9a94e0682224c41f707dc1b0240b25dca404b4388045eb6e05d075c06d069c058a8784f290112417d55ca404490f0f69c7fc3513dda2a20ca406dddc0fb948035531694d01e6a55438c5291b2b)
(k 7 12 0xfb8581605828161b868c69c4d06e76dfa02f243b4d112909a22134440d1b189b8ec0d546a9053e4d78ff1059ce9248e9014d02f25dc05c7f9e8761b809aaa7c9da88ee920a058766aa61e3249a229f5006229ea0d8bd423660da4503110d9b82e40915db3ee1dd14bd45305c14641ae48367f222761f60d9341b058285eeed1b8fe49b4e1883611290189)))
(k 7 11 0x3ff54bb4c40047d3cc05751acd5348187ae481ea754083b76a44c6ac0f501482b38a560da2c173b2a434733d0ecc534ed648c42d95afcc92da440d125a549daa6459e81aaaf6a44c534005d5a40b6416369490f4b60c5a504bccac148087a172dddca69203e03021ee12d041d9b8098968b72d047899da483dc1d8a404c5dc354ec5c0fb9dbab241ee31694de79d))
(br 212
(br 100
(k 6 8 0x124020f076aa0aba629770107605f5bb9a43d343706c6a4f3292fd2405818fe40b2bcd02d7e0302dc22b290f2d)
(br 92
(k 7 11 0x20aa7202066902c0b70878079b8186e360183ee088282f9a02b843e156e1602b21d8d41607b6c9ec51b2b1542a9b82d44370566e361d9326e6a0bc55c0a512485808110f15f80b77130f4d)
(k 7 11 0x269a6e52107344d01078a276068906e76871dc0553e104ca7fafc7dc3cc511e90e62069ea0ec3c149ffb341f321d8a427a888187d876298cd03371488a7cf58587a3493ee1901a6e291ff81af278290b01f6810337eb1b1120a01817320fbcd134ee3102c9a520b653328905010050b670e90b07d94808ac3be10f35)))
(k 7 12 0x14e690040173076434e0043df9c01279a9f25640df69586a5102eaa9606d48138f9ed4d0695500b356c2f89552c1fda2480b9daaf5adc1a8083d6fa62483dda405c3157278083501c9771f90551fd9d898164d310d53d41300c9e135f101b77016b0f72d04c9e64b1546b0f70f0d65569492be79d)))
(k 0 0 0x0)))))))
(br 164
(br 190
(br 86
(br 82
(k 6 11 0xfc9aab98a260c84c1a16eeed81a388da7f30a4bed1e02270a13f55c0513b109bba3fa0f44c3b36e047e48f52fd36c055141a3ee3f989c29690b8b9e1f1)
(br 98
(k 7 12 0x7e96a5a07dc1f71bb507c09ee9480c28021fef9cabdba50bccab1ff1e4962ac3f43ec5ffb6320a76c4dbced0d82d0784509aae169c136f0be7033b6005ab17e89ed859c72407ded45f668d9c40702a3ee132901850b401ab1b74a191f96f2bcf2c441191f1)
(br 50
(br 236
(k 6 10 0x3ee1a14285493f828361c358f8763917dd561f0b2582878820582817c82c951fa804e43dcfc340d284e91d00ca84bcaa497f892523eb6388e25f60f8d099f0a2553c65c0bb53d)
(k 7 14 0x5b1f0507a9634a22ac5563ee5a87f96acf05202ae0d8b63e3d1d0fa149ae783d22874d57e40b53c55c5b1f92c3e3d1d0b434ae9416e784b1fd5f90f45fedf1bafee5256261bd7f4bf23e20087c43a56c7c508f9acf4741e97f8a44c19e1ee7e318fad873a13d0d95db03f9e134e7668f0fafc8a13d95b9))
(br 210
(br 26
(k 7 11 0x285f573d03e05bf0e85b1f1e87e98a0ed583a5fe55c1f38c80f1f1bc07cbec76c4141cd5cbecf69485588fb83d528d40d0798fb858a1ed38e480fad9a87dd34732d98a0798bfcab83e707e8c8008f8e95c1f1e86d287dcaf3c051420a0758cd62ff07d8fad8960ff034bec73a13d95)
(k 5 10 0x1f70f353858b671c90b63e12c3c46fbf03f4a1f71629626a11d20dcc144b55906e61d3d2b))
(br 258
(br 26
(k 7 10 0x3b973787eae4e70013b1e5bf9df4559f98410d1e87e5c3f33f9d887e9580703a0f623543edbc3f42b0f2567afa1aa3c3f72bfe23e54291b00da51a849851f7e701fa15b1eca85802e15fccbefce02fb43b0f33c8cd7f3004ec165afa0fd2bcf)
(k 6 9 0x77b64912b2e1fab916a21d065f9c105fce5c3f40a76cfcc41e77d2b01f647ca3d65c3f42b1ebe807954787ee57fc951fd51fce31479e77d2b2e48f07ee41f49e71c714e40f23ee4b5c51bcf))
(k 6 8 0x15afe8b55f9583f43fc0fb83f4ac1e9563ee292bcfe709a3ee58adcd6e407adf970fd0a5aa6495e7f386a4aaff99213cfb9d7))))))
(br 98
(k 7 11 0x5793c1f1131798fa12f747d4098a9c44f00152ec8abc8de7c281e4fc7dc32131446f3c3eb6a0c8523ee214ee3ef9e378f89bacf07dcbcdf41de173c3e20f8979a796a4280962e227925a84c1e8fc8fa6dafe97991e2dab88fef179b8d881f9571f16f1c45fb0a053ba7d0fb0afe23fe3f88bcc09b64061467bf98da1fd9b5e72d2b)
(br 82
(br 206
(k 7 13 0x154bfa9fe16b13543f62fb5ccb835730f88974e09c2ee8262b9adaa362ab8857972cdc47ec6f8fcf3440fb97162de7fabfe004379ecec641eb78fb87c49e42e2bc8bf5705b576fdb42b18fc8854f17fd4e0fbc7bc83f6fa07fa030a1fcb9fc46f9fed889969ba1cdbd7fc2dee81e5b5ff1f517fdba3fa04d6c13290ec7ec37d98eefcd58fcf4d)
(k 7 10 0x2b9fc43504dbf6c1f71547fad9130fdc4cf1b8504c364044cfc1b1d8571fb1f50f19701a079fb86f3c1b7d21cb63b1907b1128c384e821f852e6b66a12c145b0d2cced4b3903c0a0596d44a44c004a5450e1cbb4b129411f74d))
(br 94
(k 7 11 0xe6b60ec4c21f3d44d43ee5218d6d9c04ce56c140c9e85fa07bb28ba2ff64d0bf614150be9e2a5139ecbca9c20f614de8f71ff0de855887f8e100b4b5e07b14b8ffbf8805a50a44c2925cfc26ca4383d071fb0f44dc7143d07e843d03dc071fa15aa48ae7102a79058707d6c0707b87cf27ade28464529ecb82671c585e72b)
(k 6 10 0x26a2d94e83fd628962dd9b382b3f0d8eb3f34b0d07d5723f1ee13a54288689eccb8820e90467635bd1)))))
(br 186
(br 232
(br 110
(k 7 11 0x34ef88d30a0bee2570f88289c438af5e077f348ff96e694d05bd96b82b4656c4571943f64e17c9c072fdb95065495098512f97f31f47ed7e03f68a2703b704e1534068fd80e71b70075fb7270e249512581c1e1fa11ff17e8a5720c2ac1a48bf6e4e17c0e1f61fa12f597)
(br 236
(br 84
(br 173
(k 7 10 0x1fd8be49e613ccbe44179290fec3cc03379e49e792082f20e1041fb4d50f3e105eb7ed0fed6e2a99d3cce43f4594283c9483db8fa81ea18d0a063fe2d8e22a0fda84f5fc06555047a208056c71032f49)
(k 6 10 0x3ec962d9b8824d15cfe628d78aa84f5101d7cc3ecf2104bd9ca420978a241591247ea2094832721f620bc8682483bd80ced5f0763f634aca7c80e1797cbb43ecb53f99a42f59793d))
(br 108
(k 7 11 0x40872350069e7b602a1e4d391a8bfb70a17f6f441f0c6014b03d41ecfa9f8b78969e79257a81e673c20df01a587da283f14f5c90e539037f491f92f3441c8ca03b200978030a9c80744030a803630a9c83e9f707c0c0519011f94969)
(br 204
(k 7 11 0xa3d07987a9206a0ede65f303efb5920be142f68b781f3afa5209e65e104a20d2f90707b3f6f2520a2c7da3fb0f305b01c29782f8569491f2743fac9fe83faca79925bc47f0821a5e6985034551f105559138107cf2fe01aaa03412f6f4b)
(br 48
(k 6 9 0x76f2c90a5f4790e784b2fe017da79290f43cc07d87981f6520184e7ec399ed5e481f0f325f08fe054fc44c3f2d7492f)
(k 7 12 0x7d0fa87c0faaf9e87ea790d5936c14afde4ab13598103ee15916fc27fa708fae12f5d17f01bb22f50a1efc9db385643f13bf6c7f17aa480f359e16f107c397687d8196d8e859791317e597981c90031f1d8798f297c21e53d49e61e44dfed26ac5b1ae5eadb031143264ed8ea047e4bc0fc97b6c2ab1882f22595f84791f5591f1)))))
(br 54
(br 173
(k 7 12 0x1a58b6ed0f309e69f2d12916c35e893e4a4034f07a1a6b0e53cfec6f0df021f10e5b40d0021a274f3d15901fba5fdbf790be21e601a5b1e4839279a042fb100e012f34cb9f85bcd2794237f6b18799da961fa1440c3e27699ab61e60f5e403ed4be1)
(br 203
(k 6 10 0x823e23f50798fa52034e420819e8a77ec3783cc967a7ee3843cc2b841a50980be94bf981a0152ce403df4ec96537e07983e20a1052c7ea1a0ae056fc901c05017d2959)
(br 213
(k 6 10 0xa27ea054bc0d95284d281190f884bcd0ecfd57c4146b16d9c07e9f8fd4414b0d390f72e01f341e63f5bd01d14074b3d0be65f24f30bc6b0e8049e7f7922680c26f68070bdd17ab7989a037b7d29)
(k 7 9 0x720f309c7f27ea8a4b3d03cc058ed149a7ea4b050a2008027e8a4d7d2912c7ea03cdfcc3f659384b625e68b67ea5f20a0f883e2ae8109896ce20869c81a850be44c4110426de7f61f8a2969e625ee87626d297a4d137d2955))))
(br 250
(br 26
(br 62
(k 6 9 0x21450876541f8fb95ca11d4fdb11650a57a8e46f9bd00a5e9fb62fe42ce99a7903fbae1110f4a15f2f97)
(k 7 11 0x1ec52e6e81e7c30a384bf41fad7d8b792e2865cde30a709fec4fd85284268fdc2cbd5850beb3ecfc40a5fc1c50a2878ce3b0a0fcbf63b1fb0be1f742df625e17e8a57300a0f7a0383e321d8fd852fe6bf45b1812c42bd8aac050075e3f23fd55c083907d8723e8abd0a5e5fc17e84f41b2ede1e8de1a1ba7a8afe3e81f01dd818559))
(br 12
(k 7 12 0xa1c92fd55b7ad4098797fdc20997fdc3570a2841c50a29be9a1f620a16f3f1142de1fa1bf2786ac5fb78fc97a80f3e17f2140f58ca81e1f917eb78136f70b75e40267e25faab6fbd13cc85374ff5bdfc0a53cf740a5143c0085eeb85bf441f97c167a0d0353ce5d6401e265e5985005bcd286e26b2de165bc3f400566140287dc261f596fdd81)
(k 7 12 0x508388a3f0fb1429781483b85fc0141c911c87d883e67852f2f52c50b0207c1a7f00a068fee8f8803f6bc9e2a3e0d0fc4fa50c87c41605bc2f55c06fadd1aca23e1c8def21fe8e29fa8abd05b101a5e818559)))
(br 26
(k 7 10 0x5f7f40b744950966c417cbdbc8134942592fb127451970d2f905f51f70c8d72b6201896aace37a053a970d3901c3f3cb58cd0f30652a7f34a4ad8f23c8381e6b63c9344fda34a4818f8f21fd89fef37eedd0141e1a9fd89217cacbce48269e73d40a678fb09a01371fc393a970d7d29)
(k 7 11 0x13a1653cc92de207c6040575f45fc0f43e79d17f2f50790d650d61e8a64b847c4fe375e4c90fc33a28b02b2de2c9a49fa50801815901e524b0045ba11f2f34eec280fa1205649a0d63e0a844f4d91ae0415649ade13745023f95d4212c3e342b2812f4fd04eb21f117c5ba12f95b1))))))
(br 224
(br 202
(br 110
(k 5 6 0xae5e612cbcf7469851a32a348ff8553716c7d3dc730e52c111fddb1)
(br 94
(k 6 8 0x21412ec414031f1ff1c40f93872078fda81e280b04d7d45e8587b9e4f462b7ad414853845b3fb3cb782f03b51fe7)
(k 7 11 0x72078fc28398fda8416c42ba86c40081da8031f01f3f39d0d8bf887f8557100ab61423213733d0b1c48202daed40f14e116d420f868065b572f326c3f6a12453dc032ff07a163f837fb03e9fee10344b136f1c23fbb0a0e402066fc93ff26d79c5b0af6a7f10f2dd2f315c3f36bce02d94338a0a2d59e7e1f508a7e3ee058c9e80b0f1e8ae015b1f69)))
(br 214
(k 7 11 0xb26880a7fbb12cc083e203fed56e0e57fe15a79c5901436d38a2ff80b62a612a7a07b97c9025a87a05afe729c7a9f9023c80b5fce2c5354c510d3ce31a98e873ab3e2014be49cdcfd4006143f1bb7c08b269c50dd9ea7325b964050db48deb5e7132795ff534b)
(br 220
(br 72
(k 6 13 0x3fede65307efa072e11ff2cb8934d432ebd28b2278a07fdbe041f8adf15a41f8283787b83ecfced4b3d1cc7a031f2f)
(k 7 12 0x1ff7fb2c8099fa8c81a022d8b67afe7b60e87a27560fa7e1cd78b38b67f6e10fedc225e683dc2d8f8f665fcf14ed4c92c3b4fc96ae3a3f203fc221c14e5fc4265fcc7fcbf44b4c8e79a3935dfccb38afe07a3e65e114965e3f30205e9e607c1ddb2f6f1f901f032f082030a978fc44b4f36f1c5dd))
(br 250
(k 7 12 0x3341fd87947240f8181f8f33c8f88720fe49f9fb80a0fc15027f6f334f35fa019fc3d81b505b5f723cfb47f741f1e837e887c47d6400c281f796f81c905f7da0f83887078e9bf0cc80f27c8581e1e839080a0dcbc71813d0dce7240287b7aed0b01e0789b7fe719f5088e80f951f137e13f5)
(br 226
(k 7 10 0x3e4f907cdd1f10f4bee4113cdc23e9f205f67a162798ca222687b84dede11f039907a1e8be43dcd576f0859fa9aa0f85f779730f40c1c8701c880a3c9e8e423da01a7dd5ea3f50f53ef323923c7ee6fd50831e378f883e41730f4dd5303ede14b)
(k 7 12 0x16b3205fb6c5b54c869b50816f5ac7b96b7efb601ed7145fb97d80e5f3ce7ea1ee1faa7d4997d02fb58507cb2816f8f301f15939e05bd3fc0b63e5e7e20faca79e484798fcc83d3189ea0e167ea5fb837bf81af984fd8188820f6c282fc56f2f94f54bdd))))))
(br 220
(br 256
(br 84
(k 7 10 0x41096825e28ac8962097da84a112d04be54c2875d22fe24b03282510d105423b1052d4ce4390ec16923f5258b2491fa87b8034b104fc3ec2581cc9e84116c049d16c053ccbc01a4806ce249bebc41d9d630e33a01071f)
(k 6 11 0x16400c34042ab3805fcf6c2f504f6cb4769f92ced2492f9c2f516c7bb63a3f21f8b75e23f501a7e2ff65097a96714031783f2592d810a5151db99646f32fd7f6f))
(br 240
(k 7 10 0x387efb62039f5af2e1782fb18f73f136c072984b2fdb2cb7884b053798072fdb17a4b05268964ea7621456c421e85e3e09f654c1e5cb432908b65e298025b10cbbe806ceee8d22fb1039d089cf76c2a8f87ea7bce278a1c8317a8c9322f5a5539707b7)
(br 248
(br 173
(k 7 12 0x274012f90712c1a52ecbc213e5e741c4eb940165072f90f4b615504015be516c0f07653fbbf91aced1a5249d34cc839da248b65f69e61cd6cfecbd3e43d0f43f5b3fb3b09e64ea4ee807138aa82932e0f4575b2f6f63)
(br 145
(k 6 10 0x2f703ea3a73df51cfb4ec3e8587f65f53b0f300f7af103dcfedbc668fa3b0f7af11fdd88822087d83de5cfc038bec1d210fb4b0414b0399)
(k 7 12 0x2d17c827f0b6042fb21fb4fe8107e502698f5cf0e697ba2d9bcc7d1db680f3bcdb10d3ba3487fc479f8c6968223cfe865ccd2691e5bbf90e6163f7db1535f1104fe813b4698f5cf0fcde612cbc736c400a4455414bdd0736f31680b8a7e8167897ba00e96822675cb2a32e1a142b68f1047da1973f0a32e2d2485865974b532f9)))
(br 72
(k 7 12 0x4d3f135541f92e3c7427fa88bf42be2038593f453992c334fd6c4b352f90508afa4d5092c870fcec960a09aaae9648aefa7e3b25a99c81e6509f87f1ee00e3f6275087bb980397858ec3ed789427f67e8a01cbc0fb1d4b3d0735bbf719c5b3fb4f31f)
(br 84
(k 7 11 0x12d04a2134fc4d04b075fb72a0aa84b4d096831e2583ce857c54c632875c5b912588f50af89554c258013f258ca081503510d390c6065115504510fc5e31aade87e2f18c75140f33647f227c81e7d33eb1e2e6b63e04b03411fb0964f135c64be84452580e4b2f593d)
(k 7 14 0xb25e690fc85b16cd432ce064bd4872d83e3e61e9ded8e87a26284a1db1d00c348f12e644f14011142aae1304f6c09c7bfd9688f2692f6c3d478063fce20c45ef2f523c9bef36ed8e8fc87fb2f12d64030bcf4b38afe0798050fcacde81f95945816f02c16ced03991a5251449731f1bcc84648853d4494f34bdd))))))
(br 212
(br 256
(br 187
(br 171
(k 6 10 0x76a5c01a4ad9fd40fb010b52e5b0081f69fbbd06d3ea28f6a69cd3fc06dbcd32ed24e7806feb1e60384db50f35)
(k 7 12 0x3ec0d4386b7a0783dc2887f6a686ae69fe137b44bf3b3c3dc0f74944e63cc0043c3dc925f21ac1f67a37ad83c411047dc6c13c7cce603ecbe4340b4a0fdef435451f710b02014bc8581db13013f0272d37ad694411f70340697ed94c4c0f1b05f50f70bece79d34288696a0a0293cd4692796a5e3ee014bc4c04dc1acb835bd2281ee811b25d5c9701cf21))
(k 7 11 0x5878721f63395c360583fd7fc3762e787b8374e8343dc1b94d143cfdc1c878e9164be79c3dc7d43f9c80f3f9afc7ea67eeaa114fc3a16c068a4d531340a26a997c90e072d8841f537390450b033d993148f317cf387a2ddff85f28f33f04dccdc0f79c05734ff15c7f25f2760036a0ad2006fe67f12fd49fce7a5a82bf9ba850444155975349))
(br 240
(k 6 9 0x1ee07baf880d0f701a1ee721caa9fb872790f303d85b52c5c2036160402c0ac81e1bdb2996cc85929cc825c3df9d6499533f1f5)
(br 248
(br 214
(k 6 10 0x57abc87983b32358b68f31fbab81ee6f36f809487a0d0976c87bb14a5a42fd588deb21643df9e0499533f1027a1a43dc920f3053547b02b15a407b968b2cf6f381293b)
(br 202
(k 7 11 0x297c8a4b15a87f817cc7b9f8dc1ee680c2f143d1d81ec1b985f23a00949b8412f93fe7314412f931401b5e715c1fe3df3814208de28823ee03cec160652d2378e103c50ef9c710515ca5fc0e92ee639b89b845b115d432e7e17c5a4a1970b53)
(br 250
(k 7 13 0xbe217c8030f3caf8a984f9cd2f89e8b6411356e2d533351e6372f90b50b033d990fcdd5b8b4be2a613a163b1b87981ee7e7a7ee2887dc2607b34bc358348235904bc0f4fa51047dc069794c4d5c5101aa26b20d28823ee3603c416f9b99a7e3b2f0ff6068ff969645fb0202132a26a0d63cc3dbd03d142c0f3b0329)
(k 5 8 0xa39e5b1d86a009dbc94829030292fb3f77b108ec3cc01838452916a7a29030b99))))
(br 250
(k 7 13 0x1dacd17c8e407da2af88061c80f73d45399f9fb821030e8439ca29fcc84d0786e722683d7c54c37bca6443d8b74e45b1fe1d7c4149d264f29e1ba09e8798360b2857c43a0b556508bd4ff622a8617173c1ff8f703c078ff859fc9783f91ff7f0fe97cf47b87e0f31fc802009ba79a286ef2b204d562d8515c07621c85aabcf598129)
(br 226
(k 6 9 0x39a4a643d8c80ced1fba7a1c3cc03ef7473ed4ff0799489fe390a5e41e64201e5f25227c87981b79006a79f60d2141bb187493b)
(k 7 13 0x525c351ee14e780a394f51fed0a4f3016ff68558a7ab851ef8a286c43fc509e802452d62b7462bfda3d40f2842e15bc1347b87bc32fce0e60257107143ee03292c415a412f7a450fb4c9e47f52673ee3ec6fa7f933429e7a6787e9e65f32908a7327997cec415fca105b629757285c4df0353))))))
(br 204
(br 256
(k 7 11 0x13fb8d484124be54c228f89cc1417d8180e7ea17d9cd24f4b5358494f03f5428a78341c817f313290b017c80b799279c208823fe38f7996742f9010710417da4c79b186f3992487d422a48923eb7ee223e006fe630be5243b53e67d7279c4f92f993fc3b53e67d401070060ebe65f6113f90265f2111f54b)
(br 264
(br 202
(k 7 11 0xa398a40afe04514e6a6160a56c0616e546f4f7f13da47f07f65f2d20fecbe67eef43fb2798062d9fd87f7d3c213cc0c4514749fd8013fb0f30aa3faf687f7d26fb9f51d3ce7f3c20720e1c9fdf38729e65f2e63e154be47f207f60f30fb0e554be79c1fb888df552f94f34b)
(k 7 10 0x18c7f63e2901e9fda7ff69c20a53fcbde52c29001add7acc80e79291f0a52d3cc0f312c3fb0f3ed03fb4f30798f85217d2be60f81601c7c43a76818fcc9da07858843cc0be41c2179cf059651f4f3296f3))
(br 240
(k 6 10 0x3590063e5e00c1f6c00e641e63e01a452d4c03f481e65f6be60f8fd45f9bc8f32297ce07e4407c0c3b3227c9fa83885bcc01e647c23f54fe6e7074b1f5)
(br 214
(k 5 8 0x5b9900c5b01a9a48f23cdfc93e4a47c0a40da476af8f388fed14a990e3c95c0dfd4ed0f34b)
(k 7 12 0x739c200d14e78a1ef3b48114539a9858a6cf0060188b840317a79e280e03534507f64f370e28294f370a9b981e148321e6b617cb840c3fb13d4be5c2d216cfec4aadb7db85ff9c7c6f97c80300cbf142d5890e2097acba9a798415fcb7cbe40f8799fdf3a581458c7c421e6058f403e793cc7e6403cfde042798f8020eca0585fa85c0bfb82f99fbcf0f23e9e69f2df296f3)))))
(br 256
(br 202
(k 6 10 0x57a8443d1040ce22d40ce2fe08206511169c50bec2fa83dc0b0f9fc97d8c52f3381f2f33de87d97dd3fc3d208528a5f7648872f2fb8f3e70451ea03e825b0a105541f5119753)
(br 206
(k 6 10 0x36ed52e1e2fb03e141fa9db780a97d8a61f0a3156502de260be144c97b7b182d6bb9cbca603c3f5e703f14bcfc40f89b8012f29594f3)
(k 7 11 0x525f22fb15c3e7ee027b32e8abd007dcca4bd3cd3dc69b501a7e26909ff3f12f6f17993dc034c8bec293f70fc47e6d7140f03c37139f52798020e0141c028397d9faf38590b332230234e280397c9cbb403f68e4a42ff93ccbedda0397c9faf38071bcc80fb3b3f5531f5)))
(br 240
(k 7 13 0x13fe16c3cf9cfc401592f3f9562fd03cd6604739f89643f15a965cf025ab709fe43a887985eb61783f08db7387b9fc869391e43cc3cafb80f3f67ea2d4006167fcbf43f98033ff0ab302de625cd26e0bec3a119907531f5)
(br 264
(br 202
(k 7 12 0x1327dcb43f21ff04f14c50053fc451fb50bfd81381e28bd5fc2859c22968681a4150e28011d0ee84508fa7993fc395bf0f397871a17f8501a82a103df641f1e97ab1473508ff8220f528764272f55317c160f9389e87a17f9713fca62846c030a0f83dc3d279769)
(k 6 15 0x4f90799da5f7990e74b8097ca64e70f30f7034453f9ed8bd5029727b89e60543426c555cff85e24d2f50356403f73fe59452d813fa3d42d9653ce5dbc479334fe65f30f31da5f35f199e16f3))
(br 202
(k 7 13 0x1d942167a3580c16523580c7c271487ce2fe09c3e2903690f43e0587e873fb27c93fc1f4f32fb1e41e60fa7987d8031fe107a5f50f9fd90e0179001371f507c4f2853199c3ed3fc6fa9ef0b4873229b8fc709d9e807ab80cbeca4039b8e1030f00f2ab63effce2440f0457a17422a8449e5c09c0c2fd572f304411792d6953)
(br 214
(k 7 10 0x3e9fe3284cbe7b4ed2d4b5dfb01e5f2bf95f17929069ed6303de43cc0fcb81e88cbac8520e8d8a2054d69c50be21e8887c5644290aff65a0ffad4bf4df1798b4793fdb7acc0b79879373b4f25209ab63e379953)
(k 7 10 0x1b97c868ed1e4e6be25f23fbb7c353b3f7290f47f51f17d91e64d2f999079399e85f23fb05ed0ec7a37cbec14dc66ad944a43cc2f91fb8521e617da04b217d82f9297f703cd8f6c030bec1f1664fe40f45f6de61e605f63fda6f399e1)))))))))))
(br 198
(br 126
(br 228
(br 187
(k 7 12 0xee4b8b25a0bf5ffac156c828818fe8a3b32eeebf2044267f7200d44693f87f0faf37cfcb603ee1672039da8afc87f723f20a2b21f8802b25e0ed15ddbcc2f078fea2951fcfe4179dc7ff38153f16c82a0a868761ddffa2bb83ad25a16c9f2df0bd4d3be25a1440f177451023d63f95c8bc042881b48410d00b11035159104288fdaf8806411177971a40e51b57f1)
(k 6 10 0xb60fb84ddce44105f2ab63e0d0340f3cd1daa20f81477515b993b0760b38832bd9c47c3b3907768183e0d03cc2c051fa83a570f3395b11))
(br 214
(k 7 12 0x14834018fe880feee8b7d8fc403148c51f264061b1454f1ea1b2eb26e97f41f478a79c07cd435395b07c0ee5a40e44c6f638f1d8a4038ec6fd2bfe098ec0d16d7c63c522a0c88f14818697e83f71cc78a43f478ec53d3aa0d82db2872763f510fd040771031177)
(br 116
(k 5 8 0x14b20197a08178e9a85ec603b9a291533a08dd2f055b)
(br 46
(k 7 11 0x6eac454271f3383f500dc98a6b2e09c7cc5002061b2eb22894a289fa8a8515b1f0299dfcdd07e9fc4030f81453ce0149f14044d56c20d6d9c520772d20986707e89e29ba18d6dbd6201945be0dce452272e0edd209ccadaff8fd88f1481813b14b9a9da14be9d8a8065fd3e8b60a47d6607722216c7c0329051297b7f11ea06670d25c9c5f513d577)
(k 7 9 0x7ea1fa97b8ef320283ca22cf584128cbbb948de04d642889ec86a1781a7ecb8fe69b5b905b0d0303e065ee06c78df0329dd2141dc0477349c8eee20626544c6b6de4e8d21f72f3052635b6fdd6fb)))))
(br 206
(br 82
(br 88
(k 5 8 0x5e0f2cc4e1d855aa1f917b7818de034157c427d51b)
(br 32
(k 6 8 0x14ee547aee8270f04c054e47a3d42709d387a85ea279be277fa5b2e00c05be0040c346f898bf2fe24fd7d29c1a05052bf6e501dd85)
(br 228
(k 7 12 0xd47a1f04f32290ffcfc01b32107c1f1bd7fee43fd379ffc781a5ff1bcffc07948a332bf27601e67f1993b108a4991dafa3fb295f90840f8f0fd07e0f3791fe9bcffc2c37b181abe20334e4faa42a3d4bc6c62a5c84398f71)
(k 6 10 0x4c1a8a91ed603cec3d2deab28149aa786ac2dfe898080207b79785876352c46b6f1f71b0d4050d9f9cdc45fd084520a49c022ffa7fbeb7986f7d3ff1bc1597b903))))
(br 98
(k 6 10 0x1f729d36061685ab2fa1570ab21e47dce703215fc4b53c73c287faab5913014c7f97e6163d46f1f90a79c29b92f0160a1300cfec5fd791f1)
(br 66
(k 6 11 0x29c9c0262b482d0d9705e69bd1f414df9eebc8fe8002fe2de25bba42a84148f4b60a26538697a5e548f001e73f06948511f07ec5e8f50d97315a73c138d814ee9e858b341031f1)
(br 78
(k 6 11 0x2e40b052e42feb3e3fc1603c53fb0070ac6797091ea00dfc4b45e60d8022db455cd43ee07d731e18ee4ae5f6061ea01867038f33c8fe857738581d41031f13f1)
(k 7 11 0x3291ff9bee41f053ce1bd3cf6d7e42d8143e294f34fa9ff86a030a73c3fb73222c43f48fcfe11c43b1b2d43b014ff0bdc765f600dbd6a5aa14030a99c7e4063c22b159a7616c063e0d8f01a060ffdfc42ca73c3b1bc7d479a3d616f40376d7fc07852031efe2f23fa00dbc03b11f13f1)))))
(br 116
(br 66
(k 6 13 0x25c5b0fb9ed1420d796c3fb07d96c0883b354e161b3d1acd1073a7354e3e1eb354e1a4e1d20e7a1c9056e8467b743e22151463bff38978580f06e7ac4e41406ee81a5e9701)
(k 7 12 0x64d10ca5cbd42d8a4547a9b0373d732fcbec81f114e27ba20f7665c9c2f96c5fb0a0a2c6e408afe8450b59f3ca450ad8f8a11b05910e400b7a3a73395b2843b392842cf41f03e12c41e81dcc014500c395b02874d0b99e8e80a509e8981f07e81fa72b6030e7427a1bb62d8343787e97b8020b1cb74a4509431fe3e0d25cf7a79c509e86b450f11e8a0103b9d92f))
(br 236
(br 86
(k 6 10 0x338ec3e0f9485276dcc78185b1fa8f8de5ee290b01487809a8d21f1da3c0fa40f8fe6de6161dabf27276dc8183db31d87c1f47dd240f03e3fc92fe216539e1bb426f0b1f1)
(br 66
(k 6 9 0x5b1f068bdc03f3c7dcae00f9e3ee6a898094858022f703b7d51291b1023b2f312e02099487a80771008ec263ea1f1e9)
(br 76
(k 7 10 0x1eb8ae100c9daf13b5edea0a36a47a09fc40f14fc408a3a52063cde82fbc8d8a20e8a83f60e89c3d4f40e0c7957d900c138f04fa44f1d8d4130b07d3ee0f03035033889c7e787c6041acb81f71b29195b617a8aed2de8507ec208fd97ba3cfe32e060191fba1cb1fbb0a0a40c1f4a47636fe72e3ea01b0a3ee6a8763f60602f91f76b6ac7e8581fb798587e363c8290f13038fcf77)
(k 5 11 0x179801cf490528f0323c7ddbc28e785b00da87a96a2f71f70f881ea1f123c7ddbd0bb28169))))
(br 226
(br 66
(k 7 11 0xd072159a081f720db83e1e0687e9c9c02979434e5147b84e057902902ee87a83501ee8f88a39e8a161fa82fed788fefb44200f3ca69c1d82a85446c09c1c7ea421ac9d22ed1f02b88b65fd0683e0dcf0132917e7fbb6144a7acd22fcf850031f114781b09968f29f2d129dd0ec062b878851030d9701)
(br 86
(k 7 13 0x6af22200c056b1e5ae283cc7948065fd1fdd11f621fa2cc3e07721d9ba85bd053baf23fa016c5720142f747c47f1052160a40d3366069ded83b7f1c50a41ded869267e40342f6c179ad40c14a488a1a178afe79e6e801d796c030dcf33dba3e3b63a43573b30f4735a8040c7ee764851fcc7e21f917eaaf6d721f181)
(k 7 12 0x820e4e451bc1fdd0d8c80881ed9725e6ae3780862e787d4c50f50fe8182281dc8fb87c764b542bf83e20f8ec9b6851a5bc34b78074f5e0085fb4a1f1d9110de290f818d20202b883c08791b15f6406e156a6f5cf03b1b05ad73c11148fd767ac1bb9812d)))
(k 6 9 0x760a43cd41ade9dc7f4e20be523ee2f8410f8f4b99a87a0a4057cec6c770e401993b1da721f8f1bf7a24c798768a521483e7623d6cdf291bceef400c2bb8fe8b3411f103))))))
(br 182
(br 206
(br 113
(k 6 10 0x12e4b97999e9114f5c1e9d87dc16ca17c140b3d5714c7a06d209da43e20f52c34570aadedd1f10559172419c8192e4e0577)
(br 212
(k 6 8 0x215dc5e6375dd64771dc3fc2ff803baee9fe4b83b8196aff96629dd590f50e4390303ec72490b0fdc939a1d87e067ea229c4bf0399cf)
(br 203
(k 7 13 0x3c0fd4b0dd774b01388dd770145707fb481c80c057fc1feee9fe00c7fe6fb98f0fcc9ea1bcf57fc0d14eeac87a805d701ade3f36ea5d6654031f9b747c41c8f4823f0fcd40c1f8fcfb43d3f50b05fb022643d9a497771cf)
(br 221
(k 7 12 0xd0f89ba9d651dc3e22f91f33ca37b2afc897777f7104e4656887a770b502a617c073faaf07da0023ee350b08a656fd114fdc0d44453499eeed61a8e213835040c3b81b58355f058d6060fd3bc51c459510bea600bb878393f50067372993d13)
(k 6 10 0x2c75c42e787c6044b9392e02005bb0a00cb801b7a87ad896bb801770147b1e60f7445ff0365c01078f7443d43d4b87fac577cf0f8a287a2ff9f980abfadd4b59)))))
(br 116
(k 7 11 0x20eba5d9e05baf6203cbdc8bea110a5a0a4ba0ee80d6f58801d14f40adeb11f1026060f0e41c1b2e04e941a116bc748188a527a1e86e8845138456f6301d04f40d051f1dd5903771398642f7453d35d9c1665cf49c8501f10fdd59057f)
(k 7 12 0x13809ee40f3c3e3020063d275300f140fb94c7a0772d22287eae2059c5ec668182d7dbe0592c9c010a34a26544040c344b05592d42feb3ce5fc403c533dfc5a02f30369cf588936a1146cd562813393d0bdc340ccf0021eba20d8f89f88bfe1ce7dbac81a80f486a67888d96dc89706a9c3d41fd4bf5b3c0e5a49ea1ea2d46a7f139cf2d7d3f9)))
(br 204
(br 185
(k 7 11 0xbf2028fa9a43f1532d41f9a496afe276926e58ad22c73ecc55cb49681eafea805015b09c512582f6ac9fc8030d0365c5f16c147c458a49ae5aa67f9501d951440d6c5b334723fb8b451cfb5303ed4d)
(k 6 11 0xc7da0987c43d9516c5b1f1255cc7cbdc209c80d5fd507d6c0265a20c28c8c7d21e6f13737b63c2d4a82aa0afb839bca08f755bc031953c032687b5995631447a261c32a6ff1979ed4b))
(k 4 6 0x27ab49725a0825eb2e07a0fd9977f95))))))
(br 160
(br 190
(br 86
(br 204
(k 6 8 0x3653120a46c0be53921e221619e3ee009a948f9366fc0863aa0d9a8960b3e8c4df37f6c9b3ad31f707)
(br 228
(k 7 12 0x260f50ff9fec058997a81a4d4e97983be480682f676c059487edddf47dc0684724e20ba6898ffed90ffcac289a04f24bd5b24a8ffcb806c2934ec1f478761e8e63d3407e3cf42dbc0fa09c45f50b9d0e40e1d8163e7a6484d8f391795e7)
(br 212
(k 6 9 0x12e07f52bd3c24284ddb3b9680f0b03f382202f854a373b3d05e2c90b315ff274410ecf654ad4af381b4ff5f8951b3709a9507892fc361acd8368a4d0621ea95013b2de3)
(k 7 11 0x1df18b42c78c4c4d1f1020ed979827895afea7bb63185e369ca9ff92a01d3a6a0f85e557fc47aa682c09aa87a8a10097a9fec132d0ec39058f979d6a74009b8720e0a41c14c2c48d7194daa8b81a6b3d95e3e7))))
(br 98
(k 7 12 0x81c6207efc223d0045f24df37da3933a37980117e701f7228d5f419dd051140ae23e9ba18bee481f709948361f537e7018501ff77cf0161f29dd0421fb9d1bd400755bcddc62fa1f5bcf778c1578c5c1487ec040f80e7ce81b82e6a9fe2fbe37d0de60086ba4a7779e8c7d0c41fc9ddb12d)
(br 82
(br 126
(k 6 9 0x20fb2e52aa0391305550aa2d05010773ae62e39c0fb94ee9f5540d8d79c5fddd3e83a08923723c0fbafeb743b7d0d0703e479db787d1597733d)
(k 7 10 0x315f80d1800d18de7802de07dc1c0fb83afe8c77400b787a8d31bc1fed3650b3746c6ee980800d182f3c016f1aa17ba3f39203e9fe00afa3f6379e05ee82137e7863ba0beade607bf9bac2c13dbce8c0d85588dbef180d8171f7df1dd15dbf6c5f52582fd20157d1f70d006746e147d07c96ae1d9044f2f17599edd8f0107c6fcf9841071ff5bce8379c1abc894fe37d1ba3e72d))
(k 7 12 0x3b98ed731cc5c67b9a0cab7401d049c6e8f99c0744c96e817730f42eb405f5becb82d68a0ce803b99e9f4419d1540fba268039bb880e9ade26cef18724b8d80dc78edccd63e8d7defea358fb8cf07ed3d25caa4287ac5977317957f))))
(br 194
(br 116
(br 94
(k 6 9 0xfc9e83f5070b828734b41e3097c60585001a7897b87e80e397d074b1a78803a5a0d287e807411fbba416fa4f2e00e8207d3c4cee2063e81f73ef0e7b43ee7a176f)
(br 86
(br 84
(k 6 10 0x171fd906946b8fb3841ebc88820e0207d04020b8044c17a10f505f246b87e83dc6ff4f713cca107c7fe3dc1ee1da7b87ad6806c97d)
(k 7 12 0xbc888f1507285643b7d2840be88080220b9c7c42f80e8c7a841e700744a12f359e335c03c792f9c111dbe804c02760a2e3d007014b4101c5f3b05c76527fe1dbef1c283b0e80e260f99a3f35f983869e81d9b06897893c4b4bd4b28a060357c0501176f))
(br 66
(br 84
(k 6 10 0x1e9bfcbd4017294a014f91c8fd8e20120aa8104a52c169ee0ec42aa1fa3788217104fee944101bf303c45a04cff5a3b61eb5a07a22160174a7a1eac97d)
(k 7 10 0xb9d80a1ea5f00c85f402a3e61045574fe6fabfe5e6208033b290f4fcc3d0731e682fe3460e504030bb789ee27becd68018fa7c8ec0f8fe83eaffe500ced3dce13847f4e12f33ff01f153d0e45f9f8c7c42173802414f7016061702fce0f8be7a174f7ad1c332fade01f2771030b9427a1552c7d2141e3d1))
(k 5 7 0x5f0823e220e88b78c2d8507aa100e8a27412f597))))
(br 121
(br 100
(k 5 7 0x1ff747e40ff38a369dd021030bb4be969b605c07ba7d1fd2f)
(br 204
(k 7 12 0x4ca59e80c35096aa82039e871bf9153e47223da49c02063e5980f120f8e63c1f74b170650fb07eb744d2c504c035f0387c4b3d970061eac51f90966aad0d24b1a5143d481a34f52d00a4b5f905c45030f5016de5f9ad2f2cced4bc911)
(k 7 12 0x910045c0e0e45e060e5640083979a9fcb24084144e0e5f0e481043c6409079eb532322589ae83e708389267044fcc2cf401f8c84220084527d11f01c8f23c2ce32f71f4f901d151f084227fe3981f9ce40dbc1fe256407dab444bc1545e24415189eade648491f87a87daff889626f0fec1fb480f1909680fb3acfe4b40043d55a225ec9977d)))
(br 171
(k 7 13 0x46b476088ed7c089fd41d8466c1319395118c9c1f703e0641d2c76721481c773205b7fe329541e63efba17b25f44544040c1a84d1e5e72ac85a7d4f50762a112b8c911651c75a5f361a8227232076ca0e6307e622be4e0fb95c0fb8bc41c3e5f421d86e8fcc37244414f4975f5)
(br 111
(br 191
(k 5 10 0x1714434d645ec90d065dc5cec110b898354fc32ee671735)
(k 7 12 0xe1da888f0fb83cecc0e1da88881db8daa7207e853ba1eea23e1de24290a5447c44ee9f44425d64fe40fd099512d7de3213507717838a78c1a8ed44068385ead0672f55f137ff1a88185dbc0705ea2179040c2ede0ba1ea0e1a48435073f905cdf932e1fa0b8c9110bc88051fb93d481082f23efc7320c8ef7741030703e063529dd4b))
(br 151
(br 99
(k 6 10 0x7c1f578e2b4ee92e1065df40704b0741af107cfa20cb9f9eeac81f6f03fbb3bc6046cc761fc9059356b07d35893452c7d11412d)
(k 7 12 0x112b922108cb59a803de3c4f2497b8fb99e81c8c8f864f08f832114d8397b8221eefe4723e1e4fe4671c9f78c84d5441f55d65c605367ba0a6cdf44426496211fc8c8fc81ab229acc1a7741fb06965a1489d8306a583e3125e0e82df))
(k 5 7 0xa1e33241710877db2e1fa0b85599ed1043e3529dd1cc3da086a3b515d6f))))))
(br 182
(br 116
(br 94
(k 6 10 0x1363175c55a20ddb40af18ffb446893ebbfd81ea1ff035a2b688a2adf76ed7850769e939075e5c3d1c41e1cc6c967a4e1c82a227183b1504130559)
(k 7 12 0xf88b73c0a73c7c45ad1e34282bdbafa84832e0be22dead01a15ebde43713afd07f69fa1fd9799fff1882038d80d098a80a5a739e015db0ec7ea0f3eb007b67e6fa1de15db75be979affe987d56b791ea09b788763c9f53c3d13eb28482509fde2f1e887206e49921fa27eb6d1eafa0d14f41db0414f1febad9759))
(br 216
(br 100
(k 5 9 0x29b480668c016d8034636ef9e3f200400bbd1be81faf069bf323f737c6c5371cf2d)
(br 212
(k 6 14 0x7ae8803693fe2baceb6f86e352736dd601558a8e041adee06b6829d6b127771b3ac552e829d64ee2758134ff7580f7489ac8afb7f727a9643beba377012d)
(k 7 14 0x200a7ff815969588360fd81901590300ea25f692d002262b84c7c457ee887c42942a3f91e724d472321766c130575c64150c8fc803add10159810043f603e07362a2fc0604295f8062a0b80938c63ad3b60986ca104cdf441040c9c031d6906e0309b899403597fc506c1b06cffcfec0e54a7fe7f65680e88063fb7feb)))
(br 206
(br 212
(k 7 11 0x16400ca49ea1a9c7ad665c07a07a6b22d5ff0de6ad72981c80cbbb8de974f50351ccbbb87b83d593baff87a8770fc4b2816f1dc0d59971b0b2de0b5dc0d599703a312eb2810379ff75872925aee01b2eb2264d46f5fa0d5661ee3947f924b40c0926e06b32d71cf)
(k 7 11 0x18a2f328c7fd0200c7c5640b8ffa04eb591fc4ffeb43f5228643606cb80600cfe47e3b609c0f15a40e40d64064e2f2b3b7022bb150253003466f96bb80c8fce8ddc5e66f8a71fe5a0607ee065ae33b9e1bccb433cef345eeb21e4f41dbc98c7da400c3dd674c1ff3b80601ea882aab20d83603590d0821ea7753970fd))
(k 7 13 0x1748e9270081c2f91cd993201139a81be8650fb87e8d903cf2499f029d03540b78be814e8de792ee92587e966e90e439cf19f0aa3811b7d2d01fb973287e8004ec005fccbf3d7aa2587c410d55970fd081144d76f3c2bb443e23fd6df5a0181f739b3072de6a004d7ac0d65c06cb86a3b2d1bcd06a712d39cf7d593f9))))
(br 212
(br 187
(br 116
(k 5 7 0x13897178daf95ed303dc390fb69838399703ed3dc1ee228225d7c26dff8c53977317)
(k 7 10 0x64f706c208886c0f7427bb768d5bce1dc3faad2068dbf8c0b0d80bb7b76b79c0a26a0e060b006d1bba08df1969363b9bba60220cb8051b06f8c0dee803c63fabe6082062225d046eb4bc04c447601a02361fdcd4440d441db98b84e8d8fb8a24ba0cce1a20c3ec1ee289c83822a8a780da3671103414d))
(br 185
(k 6 8 0x1a85cfdc0dd040d4c6e9fc8dc955f0feaa3d2ba07d5352a0061b2e1ee34d7e57fc1040d3774be41705e955f17c5db41947f2a2de039c4be020600de4951bf74bfeaa654139)
(k 7 11 0x1c8550beabe2da0a34fb4035f391b3b44a9f8f0a74ec709d807d9c818ec36174d25e543b1b8535f73682f90d298183f1cc8f63f70dd740ba6914177f55306c268b8982ab68b8c8e24d6f8182e5f9539e9)))
(br 204
(br 200
(k 7 12 0x365c810ff12e06b7818975517db05f8c1b0bf3811030b8a2bf50fa8fe4ba044e2063e1b0bcba6803db428fe417e70fe4030bedcb97815504a5e4411fd92229791f1da96df170fee3fba3fd75341754d044b173f9112d)
(k 7 11 0x6912f71e4208bec1c1b79032905c2f8d9a8963ea104a42d268d84e3e07da07e64feab30fd5667f52fea81fcd08c88034d0bc9a0a1fed33477a376ce82f31f1005591f12fd35fd12c66834a6725d00ca66413aa60682104152c1cd354c722fda006a64bed0790739990720652362e8e4360411f169ac9fc8025e4e9db8a2754dc401514d03116ff))
(br 200
(k 7 11 0x1737f9fdca65c1fe083b32ea61044dd1a302e05cbc397f8505c3417e929e3e7344fe3f8ff814aced9df8c1101ee2271030ba689a7f408489fcac809a881a6ed8088185d35de7e402f2a72bee02fc273da208375e130b94f3b782f9ccb378c390f705f4fb9a75ea722e0a66739170fe683f332247ba7549703e1ee7e617c5cfec02c3dc6c5f1767ed0fd)
(k 7 10 0x4f737f8ee0f8f88bdc1f5e900eee1f59d02e1a018ecbdc01dfc012f17e995e71d23e02f2bd3cebfa0060fd202f2a776fed2fe9324cbb4144bac9d2bf295396ff0fd12a4f76f0de6fb5f9165c74612e378b2a1fa5fd0f7)))))))
(br 170
(br 82
(k 7 13 0x8f1d2358f9b482ae0d6300a0b57313440f004bc57dc896d130bdc418f00252891310ee207a4e3e16625a388be2d500292aa962b804ec35ab813ef0fb80949121d9d31229790967e0594a24c40094a244cb45f029151043fd5fb31af017d2358f9b482c64f5705f78ff0a7ac2c34148522f175afb9139a160075401554b131529b0e2269b2a536def9a1f3fd7559e3)
(br 78
(k 7 10 0x57633a85b6321c3f14adbaa684bdd0ff8ebc60547c296d0a5ec4ca8892f23fe9afe21fa92d1e12f4412fb42f75f757590fd40f457a4ec5b1789ee3d358f9c25ee85f714ab83faf3bd5edea139c40aad83a7aafb25bce0a42c1d4be304dbac39754426c7dccf431cd93dc3b7f55b4d31)
(br 66
(br 80
(k 6 10 0x4782a0586b183d4f89fd87a6d651302a2586b18ca26036fc5f1f1dd01ac6134f7eb02aae0c8687f814f59fca3c1f6890fcd13ba2fb9c2527fe4492ceb0b4f731)
(br 84
(k 6 10 0x6ea8c63f655eb354c4130788340a7a4b63f655eb07ecc4fe40f43463aa01e2a271eb01bd21ff9c988fda68260fd878826ad8325eabe209ea9e88204d44825a9b0de7)
(k 7 12 0x2afac03f54534c45b0ed1e7500fe99526898fd80b0d4a8a87b2f30fe87e6f20fd63c054b13dd03eed91542ac7ba1fe2ff89a2a10e963f615dd3101a1fb2a97b80d3f5357840d9f51fdf48f71e6c9bd44c5b2f9bd4028a96cbe57d931e71f1)))
(k 6 10 0x1a21da7175971ff25cdf61ffeb12ec7ce17ba3c055ccf4b62dafb91e03ea58f5beb9768b18d501e71e2915eb79d7))))
(br 182
(br 78
(k 7 11 0x3144d4179e02d453f2bfe1c84b513502aae678fe61ee62165a05496f2173443e22734474790b96ed81a8f81806fea06a3e063f61fc97d80b3d17c5c991f8995f30fd02d240cb40b1025a3e4c83f6bec259a82cfe564c78c1ac063eb21c87c5f171ff03a5e62d006230227c89672171ffdb154550317fc03cf35b9c9)
(br 94
(k 7 11 0x2f3c1f2586c03cd1e6a3d6174a2a86c8f2ffb3c2cfd43115f6620364d819a80683d60fc0c1f8a8598d2acf18296bedc7fc47938641753d7c769eb9cbeb80ae53e87e03399c8034f369cc274a0584cfd566540fd3380a02d2962ce3fe02c671fa8187e9881b55b92b)
(br 66
(br 199
(k 6 11 0x5ee063e1fd4bf27d27dcd73f3d607facd6bfe0192ffa881c0851152a8f8e78580b1304f4405f5b759e3e32a4ff95875550bf3d6760057e4634fc8fea9f90fd0e23d8f5f9eb0bc9)
(br 111
(k 6 10 0x55290a4fe4be0f9de1a044113f71fa88a818aa5d157bc1940f3f45506040ca5574172a86cb8450b878841031055434208640d46bd151123f1907f2a2710b5dd1)
(br 67
(k 7 13 0x4a8293d2a88f3d110b0babe3ab98d8415107aea3f06cb8761f23d7fc0dc88a8ba4111451041055cf6dee2240a78ca7375190300b0f11ca6a3272a2c08515ff7183f17ce69f3ca6502d8f3cebdd1f16882e8fd826227a07a22161b2e7f600c340586cb8567f10ff0165f1292fc83f7ac01ea829cf2bb99ff)
(k 6 9 0x161e2450162b3f198100abfe18f1865294ce781e7ba3e23740c3f95d0fd1232a1d103c42e8fd8f6227a02f6d722b0d9703e21601a22151f11940f15d1453f1))))
(k 7 14 0xb03e071e600a5889d42e80c01a28647f6673511fecb673911fe0fd0301eb00b3fb3d005d606620446c9601e622004a50a0dd9eb18859fc9721a82c4c01a07460be0629a36eb7aafc806eb7f15c88e49687d5f90138196e7dc8fe67f72ad467fb2d0fd2b))))
(br 186
(br 173
(br 98
(k 6 9 0xb6323596c7e27f60d5aa35948196e946b082aeb64d8aa27710bdac0d9c1b114276b030270f3d5718702b0a27ae51e0ac2a8cb4019789e8f7fb51e8829510a5040b6a8a40c515b5901)
(br 94
(k 6 10 0x13cc750fd092eadd0060f197cf1ff0a4870fdb903bcf293114a060f206e66b1b0148a91faae67a33818582f0bd245282aa00dd41c879ea8208acbb4524032987e7)
(br 66
(k 7 10 0x7b4b0b65ee60d80c148180b03152d8166dd401cb807a2018f885b010f42c0b1e819786803013a9b42d888f88021fb16c465c3d1da160616dd45b733f3b52ca512f44189f99d9497ab87e06978443594de8150321fb4e4879145)
(br 86
(k 7 13 0x22818060f31d9163dcc688c9a205456b16d0e3981cd9a22d8798ec0403e30e82059eb987e0b5b16c06844d9c61c01078872ce71031caa26318c556dd414c79ac0214896970b1ac027eb63980225afce887e2485a7c86ba5009d81ab90e18d54066558caea103df3cd51687e9fad850b1ad92e1f10b3d016a23d030d)
(k 5 7 0x399bec7c47139dc23ff2e13cc9eecf1fd03b363893e884f3db33ee463e797d7)))))
(br 179
(k 6 10 0x5b43837aaa23cb582d9f87e98855510c6b6873f0d102020684ca22887dc383f6b0f0500c8f0f323cfd425dfd59e5b0f7478fd4fc79353d)
(k 7 13 0x2909662124e2f20a1606881010519c1a2f904143ec285fc3275188327f7d670689a75188eafa0b727e209e4ea0b104fc17af90441002be7f72208a15f3f396712c00c38beebe7e07c604fe2f91485828732857cfc3cafbb242f730b3d1b0361fdf74e41a0fe82aa0b1203cf6cfe2310b21c26bfbdc8c42fada3cf41ea79874dca2bfbbe862269fc45f79ffb9cf3f11)))
(br 178
(br 126
(k 7 11 0x398cd354c47c013b0e413dd3f88ae8162e3a81b39669741676354c4ea3e0e47e1b011edba7f5d1ecd44413ae809aedc8e46222688e5aaed1f710303a220b0f622751f3981135044fc0447c43462d51f635b)
(br 66
(br 216
(k 7 10 0xc03e11fa83f5b0627e060202c345c1f11e6044f3abbb9c0fd6076cfe4173880d3cce7e1114031f10b6d5afb8100cd101bf300c7f63f57f311f1dc3b80f487ea20808166abc85c48f39ddd54401e9291b)
(k 7 10 0x6899a0fda52441a009caff81f02a46e4fbc21552c91030b6962d858115106818f8162e2ffabec81db03202fe237ba18873d2258281747d47f31e36009fefa64405ca7741f0d854d67f2359885f381e20d01145098357c7b411f10170d5fd102c13057f95))
(k 7 13 0xe67fb0bdab1539cbd427f3c2db81e21897cd94115971144b81b882a675fd1036226e8f8411b3c84c0313dd963e63c60822af24f0822a0c9ac2915af17ed96624f1f16c5b011fa9df38060062aae14b59535e31278f841033a45579af278d81d89aa8b8135107e2fb5103006d654d78c49e3e28cf35e4f1be3772d)))
(k 7 11 0x13dc5fd24d1105c2e9784f7494d110b05216e30be5443a8a68f82e0300cbc05c07a40bd445097af87987e9216072027e07ce02e03d21a9442e160a2027e07c63841f60fbcc89ee4cbb932d23ea21ddc3f28dbfc0fb1f5694902d2f0f30fd514d3b)))))))))))

set_option maxHeartbeats 0 in
theorem closed1 : ClosedState (140 - 5) 279 (0x440004100002000000000000000000000000000, 0x11000410010000000000000000000000000000) :=
  (br 82
(br 92
(br 156
(br 120
(k 7 12 0x920ccdc1c3407cc1e796210b06f864ce584a4276020843ccb33b0044f7ae62e1ec360e166f622198669fda649c7cc270c8f883aa809cdc1ef968b070341076060b8384e3904e0e008185cc72c038b02717548382c138641d52aa42a2026aa0a00411135500b846ad323e6022286c342c1f03370f9)
(br 111
(br 104
(k 5 7 0xb3302e130a690510985349ff80637a70a237692d)
(br 96
(k 7 12 0x126de0121ab3938f900e127fe03517090ff0825fb30bc4df2da7e7560beadf245932efbc0b89bbc1b07aa48f981f203dc1cbe45f507c948823f05cc45f5293f7215261487aa4d289ea53fe82f7637c5e30a0f523d4ad8f9dbd11bc9217ff7d8de09db036523b1242d762fabfe87ac98682a978a9615b49405099b596016c93789083fc5f5c30f5251960a5f2ac117bc743d5b6435a02882266d092d)
(k 6 9 0xcb428aa07c88d19b608d18ab4a1f39959809a304fa33f38507ce6403dc1c2283675668a142fa94d281f2053bca6641fd1789768f5ef2b7450a1a4a2d)))
(k 7 12 0x8506e5a07a8dcab2fef17d47ea70deadb564270c8330aa3811de13597523e4176f03dc0390c680e127fe3681e3ca1dab1041f34f11b9b42faa59de6d07e5036be176f0e928f607cc3c47e0f9130bea5fab6d2d330d229d64de03a08c83a59277f09e05cc01da504072751)))
(br 161
(br 196
(br 96
(k 7 13 0xbe6e3597c2c032f98e5527bc81ee07b9f981ef1a4b1b8380a0be43dac2781b266d015f118b15407e78bedee2d03dd247e2a9b81ead0b110da410117c14088f64da200b6b5838390107886d0185172105fe149bbc0403a0e386d07b8be1602723d00e9e237ade4c068b407bc5f6d0589)
(br 120
(br 76
(k 6 11 0x30691f60d43b58db5f953838eb4703c1ea428900a0f6b0681f202221b83e47a0082bc8411ea157e54e0f5e0080c1e60187a78139d868ef050117)
(k 7 10 0x7271a59407c949de4cb48bc4e4238b8280805a88081f2e61b8440ed6009ac142941dccd67a32348d6320ddac7f434b28d6051e8c86b191fd070b8ff8de53a78e62701cdad63204e7daf279b9120e06016a26f01f2190f7059b9c8995107c9484717050159))
(k 6 8 0x2f358dd379c88e6b07c948bc04043ba4e9b73e14b6046b2082cb99493817acf785f596d057f)))
(br 160
(k 6 10 0xd6cb01eefa4200ba8359660a37113a807bbee390e4ac84783ee8928e2b5bc07dd89042fa3aebceb4f6f17cc0a5f65eee49687fdd2f)
(br 192
(k 6 10 0x379d413804bd5aa6b11c6b6f11dd725642100207a7a888be3a07b5a3835c585f8b4f51af251dbc779de0221c147ef5400e38e95ed61fa661cb3c3ab7624fa9ea0ece49247c92f)
(k 7 11 0x17cea79330172d0db4fd0fd05cb57e4ce240f73f9d4018ea171dc700a1e790040a9e074045e14b44f002de2200ba8de4f358016f113aac8520336cd23a0023bbb0a0fa075e17c7465034f6f2dc90034667c28497d4f5649780d05009acbe17c14d605c3a42209b97c073c012f86daf6b6f3347))))
(br 171
(br 196
(br 96
(k 6 9 0x8a0f983c1b9cb788a5a2622c98ded106e1e26d63541a27070345c0181331370f6b0d66e1f38e4c81f21711224427e0881da2124464c261e078fc2a8f98261ed615e4d7cef0f93701)
(br 120
(k 7 13 0x22c4e1b83e5143707fd376b3901cf46407c85f22e0a0877499288143c370307c9c88b03290326e34838419b8183dac170f91562e0a5a05c9907a88383bcf0ec7f40339149b8156404028888f519348335ee0e13003c5e415bdca21e2893803a789e8de51391901c0a021ea0bc49c0100d7e40187aeeb49680213c5bd4b428878980a47a8f9822070f4f5965)
(k 5 7 0x214de1b97808d6328287359277f2143475c178a8b7a8090a6f5692d81)))
(br 168
(k 6 9 0xf012a5d407c80e377501004eb92b203e71cae3a8370f9c7012d1787abf11f83e52665afdc75c98f901f26bc701c048965dfb8132d3ae4d595207c93c407c8286e03de1f89969522947cf33)
(br 160
(k 6 10 0xfa9907aca328f806768e751fc7f3b038628e89132ca1f1d9d41ee3a3e4ac82244dbcec0f53dbc7c6e87a8380fa49ba62890f54f51bc019d9bb960f51eef1f24b400d18a39d852f)
(br 184
(br 96
(k 6 9 0x488a90fbf71529f20f3c9295520f8be622f996bcc045482ba80a7500d1e602bf263837057502e6e03cf9e1ac7d161ad94445f04dad7e43dc96f)
(k 7 14 0x1eca3a808cf113595d56001116f0df1c1be3a4e78011db78638efa07dbcbfba0601fa43bb1206b01ab1480cb59b81e3f39680ca8b280602005bc03c7750376b031bdd5646f558a4c70fa721f17cedbc0cb724593a8049d272f))
(k 4 8 0x22c8b5906b2d89458750f85e2516bf266c9)))))
(br 151
(br 96
(k 6 10 0x1e20dcbe6f47084169087c97c245f0dc84378b04521493f0da425f07250108d0265fe1d078483f2f107929080893112784c3f1d81d7c350f16f6b)
(br 86
(k 5 8 0x4880fb61929c0f4620d65d4048a09a0d467327)
(br 76
(k 6 10 0x1380769010247747f4489fc4249147cf9d018503c320ca88d134c080b78449d83e07dda70d66e0c4761f6f104dd3d41f0f63e8735c94703ba7459b916890725c7)
(k 7 10 0x4386e1f1dd3a3863a39b465d432a789cc0820e72de32270373ba745852a70647ef120f8e00e330a1bdc4e039cd05fda4138380f6913b286b1e90a620e338e3fe4a2ce9c6f03ede37a74708e02ea09c34016d155168e03f1c6f06f8e6232277f2559))))
(br 181
(br 96
(k 7 13 0x383e42493d634de0907d4468395784c330d3dd1a1ea13cf0fac945507c90fbf3e20bea2abf9c78a389137a380f8609b30df7bef2ac8a12c289968788beb32157251a0383e424550dc1ea0e4a420a32c1c914700e5f2170ea429eb1a6f06a10aa87c8486e109f86f862fac5821df072501)
(k 7 14 0x8faa551703dd5a0de2f1e3aa557530d1213a0e9c2fa83cc393ba703e53a752f5d52158603ee9bd544740b1c7431c751c85090df0d3d4b41b9bdd407eeb0cde5a1bdd567242a87c8a2691be7403a1d441f38e5a01c5d6494852341737a33a978a2178deea810157))
(br 96
(k 7 12 0x17044266d0f07636b7c82208c7cc878275f70788b90877828bc480f5f37c99410745c07bcc9d6313b0f0703b051717c4f0e14879be18be439b809969b43c6d17658dc840347ee0b0f127e04f09909bb0c210deb0220e2fc781f22f11389eef050443cdcc45f2481289071b9c9d65f10aecc32486e8e1e252aa2a844df57e82987793f0423117cbc8764e1e378b)
(k 7 11 0x109c9443c10a1caa2fbaecec145c24aa87c82a899443c214387e9f93b0e55407511714aaf3b0b86e17550f92d0762a826766e2644c2216a2d441c3c6f30cdc189cc0a420e2eb2679bc2a87c904dcdf03d041c852350a0e5f3a00e3f2a978945a2dea0fe75a3ae6981)))))))
(br 100
(br 157
(br 176
(br 123
(k 7 13 0x3f0c81d193883a03c1914329a07464e20747fc7e2afd4d0e22a17cd8e6323fa0cb7dafc97a450c9c42f12683e3236be70a17f9140f892c34038a9178dbc41d2ff8321fd5f31c43f0e8ce7c2b1f6c398c8570f038a8aed6078bf0f3f70bfe6c325f4603af614c1af534599fb887eae0be4724a1d1969)
(k 5 8 0x1d731901fc6842bb250f6b3300ef6e2095ec1773132bf0ec744a3f0f6b4d))
(br 196
(k 7 12 0x333b0b0480cb78fc816671606e143301e0e07eab8e38870341c87d57100e1ad51b412680b8526833211ba2d040b01666712108266718bc75f91fd08bb606413d571c71ac7f4ca099dd89f0b27c196aa08d81620a7e25347c41ca3e7c6601e423f70706242058dd1d5420c582c05b8c841e4c03dc1c84fdc4411b844059e8298c83cf904840f7092de168e364dcf)
(br 188
(k 3 4 0x4f81e24334b)
(k 7 14 0x644faa9c8179f89031e31a95cb45e1ac3c6b6f330b0825e2099a58196f1af8c1d2d214825e35998d816410be7c33b787a7f1adbdcc40d35a78bc7c0bdccf47d074c420d3de8c35e32f9f3b0880b8308b061d73174d0338907648669613e33c606504bc6b331b0d42097fcfa20d05bdc1c2083a786d9f170fed9a3faf3006a083be8fe817734f8f8c480fcf914d8d))))
(br 162
(br 176
(br 103
(k 6 9 0xc53e6b12c4e08808224b26734ae9b1b0f92fa8e20580199c7006376cdd3747f4a714e7815011f58515ce3462591bce093317)
(br 81
(k 6 10 0x159f850568c0f939b7ce44c83cc3c990798b9320b84b763e44f8793e2e2a2643ea3fedb6baac7451818022e27c5d34bcc417ec2a2f9f171f)
(br 213
(k 6 12 0x3c2cdac3c540e8788a43e0a41f14bd8523b3f70f0b8acf89a8a22853ba8d00ce2d227c621f2f38d19380ab58785ce21699e62078e1321ed6df33)
(br 70
(k 6 9 0x1be2fa8d6df9937ecc7cc638bb7e9403710621edf37c7cc0371df7265660ce1417a3a505dc41adbe6656671394f5)
(br 59
(br 246
(k 6 11 0x7cb7c0f94d639c82e0acf881f3ca639e0e2b331e673ce44ce7989f8936c718eb84d2989a623fe2694c5738989f8d18766f87d47fd763133)
(k 7 12 0x13fba7289a18e383f3e2a3582f8e0bcfb7e6c3145cf1c49b00d98019b1c5163cd3e3ea6f9ac6b6f9c8408be789a3e2621ac3c2e3fb6264c43ea1f107c403e4ff4bfc8a1f5df1dd05f503e4a462024dcf1ba52311f58500c1f31ad21adbdce2389693eae37e6c1f272fa300cd6df33))
(k 7 13 0x17074c40f9290103d349914e38731705cc452df6381e9b5e61cc520b988081e9a148c71e3cc07948c43f3e649f4315ff6e803ca407747f46e9481e4d978dce4b305c1f332639ebf20e3061cd3c7f56f8edf02f062f9fa30022d5f1389bf663d9ce3cc1f9f1f5))))))
(br 96
(k 6 12 0x760042ca4008587e8639487fe73c6421d8840bf38258185a658418faf8c84e437b594817d6174547ce0b68c3f4c51c05c540fd3b390dfa54cb094c68174ca6804d607e1c21037109)
(br 86
(br 60
(k 7 11 0xd1f23843abcd0426243b23988064746cf88d2fc3d4f0a07e82621fe5190e235878a81fb1ff2ff1ca3f6d721e0c030db98aae2820191d1b3edf9b33ca7c910606e20b3953e474d1cd3e520b9c4c2a71f27)
(k 7 11 0x6ea346f101e326ab8dcf07c63d40089b1ea1267add1c2cdbf27ff931bb63091a059ffee88e610033212259844d5398aff8b75f80a7f757e420a7ce20647c1243c5432769a120b82e9a41083365205d34c51c490ef2400e4a6ca4599f991c174d318dcf85))
(br 76
(k 7 13 0xc1f50139c269cbec4829cf2101e1dd3843bb0a0c57c4222694a9c3a0d8ec0a4053f0a42109881e787d73eddd871268788f208a7981de6a983672fa211c4c40e8d1cdb0079ed227cff4e207ec1c76064f8d29a5e91e3114899ca9e023fb0a0ce3fa26c3e53f6e9a22489070371a3090015f90fac2800d041f3c6474da361)
(br 192
(k 6 10 0x19e1f101e7f36e8013b171fd20c2583f282e767fad1313243ea0b993ae9f2d12950607ccc85ceca400c247c41de49660b9d98e783f36118932897d1f539)
(br 188
(k 7 13 0x49b7062bfee31ff0936e718ff9fdc28dd8f50bf262e3851fd05c173f7082aa0705c525f68f1f02e7fa07c85e14ef3c23e7ce3418f51f101b0603f288333b7b81517a876573f707cc1d782ad71d8984f949361531833382a5713171ff35c77878a3ec54321bc4c579fb83e60e6cff4208cf0b4e3384c3dca3fa1380ad7afd8ee3ec6b57b7a3)
(k 6 8 0x264e5f6240db58310088b8876314f9c43c1ed540622088da0837802164b319f0ec0131731747)))))))
(br 107
(br 96
(br 182
(k 5 8 0x462581e03236103d072537c0cc7238580f3f1ac063d6f8391e78b7631f1)
(k 7 13 0x831620a2c6335148c60e122a8a51c129341c8c1c794d4df1d8e2ef63078d0960f955438120600d2d16358d196df2d2905e2e2df0f58c1e7c443b890f1a388a4b416918e852961062c7145c685f54b01b08e29f70937c8c1c3c44108c125a20a583c5201976b74b07edf6b70f8d003898d0d51ac2208488c1dfc1ac3f1c5232c92c223070b))
(br 126
(k 7 10 0xd3c266bc603dc4838e1967d093511e130e08c12e29f0f0aa0f090252c3125410701c17cc3807830f5301f2763f09689118ff794760e631a4f81d3502c3c3e457411062d2f52376e6c2487c8554941270c737059687d8d0488c2dc9025275c0f93b6929)
(k 7 12 0x395ac1b6461e2a07cd88e23699f36c9cc711c4fc2b68fc846cfc287b8e46321bc4d211f9f5e08c121e3507859f01f92307395af1cb40c91a340fcd838212503fad2461f0f0661cb3059360e7a4691a0e04625cf21468781907879f0aa07b0adb9b348392a08160bd423ae630703f25ea00e46dd468fced9a4c46b968f93b89be4108dbe416957)))
(br 167
(br 176
(br 120
(k 7 12 0x7e1f06e2f1d505b59121f711cb06418724a022701f91963025033114c1cf9329313c3ec37aed9f93266d1884151f9098cd3f00c3ed3cc40aa78fb587899250689c0a60c942a0b1c7567ce62e0bc46f7cd8309d3c2343cd326fc613466d61e0b3d)
(br 96
(k 5 8 0x6689cd63d09e7dc09c3dc47a27def9fb8c6327f)
(br 60
(k 7 11 0x26b549f26b597e0d0349c9306cd978054be7c3c0d271ac00a3f3ead9a9a03cbc0f010349c991e9321e9ade73fa0312f0b8f45534df0a83f150c6cc2cc3cc40dacdf0372c0fe11897809fb89e2ff1a49e020b67c7a2a33cc3fc05ce43f12310a84fd7851fd0bebc68918b84897d1ff2f19)
(br 78
(k 7 9 0x27f67dc3f07d9fb89a16a28066b8b809ae4f50fdc3edbc774290a5f4b33137c84dd12c631f13ca784598b4049a62be65580c9f26cfe9be4d3f735d5e4f191f5850644e07808191788d61e1c8f73c7d417314d8d)
(br 54
(k 7 10 0xc64a6b450be6c4e26cbc6b6a809341e869387a4989a1bba03c049a0a8fec2b79cfe81eb5a681f1559862061f85c0b03716f8095e0d273f700c03711e82fa80815af056f67e04269fff3c3fa5f0a0541a310104ee25e638d19)
(k 7 11 0x2f9b4fe80b0307bf80dc09d6bc71006e24a15bd35cbc667c0f6f89f188a4716f30f9fd02c2edf1b48a9b0c4543cfdc058c43f5e0ade9d4d72f37ce69e320213c3e7298b58333e0667c5c193d4d))))))
(br 196
(br 88
(k 5 6 0x4d0cc9a26eba48361399b3e9b321069a829f0d)
(br 214
(k 7 13 0xcaadae09a821a31106194db881e2900f155068a5bd4b404373eb8c3881c6a6b0817b93cc2f90f73fb03dd7f5bdc6130a3886f0930a69ba30c29f4de5ad23887b32388e25f225a484ba538c687881e3d0f48293166598c1edb83c779ea490933)
(br 228
(k 7 13 0x5c379c0f0d2e27a0f43dc6b0f1100406761e94c59020301e07a0c290b8ee217a8e214883060aa780c2802711c4770609dc58f6c7e4d76eb6c0e40dadbe06604a6839f851c42e3dc72d0166b559be7fa1f9499bf6e9e55a4db6558ff82ff6d809fe898360b378b1999089e659ad3e1e1704e7a170c6661ee23789f0f3b4d0fe66419fc76de17c43c3d37210309)
(br 74
(k 7 11 0x3f22d019391eb885e2191c40f018f517a8e27a291f922cb71c00b69c4713d004a48d2f0f419df11bf34c7379f96ed80d09cbfc025f2006bce41f94109cf40b07b58d6359f868b8cc85f373c4171e852319ec580beb61cf733)
(br 32
(br 256
(k 7 11 0x3745e4d1840121029016105f202425a13d484249f1fd884030ff8fecbea3ac0484b57fc611053e43bb0a0540f194f04e13711ff26e380220c5bac41459d6c2920fec3dc0f70fd0260241e324c13db5bf59085ba784c276321cf133)
(k 7 11 0x43ff0f4833fe078010f9931ced3d78c896583dc4f36e8721ee7f6009d9f9813b88133301210040117b9d81919bc83dcfed87ac010139f8a7af18d613b892faccceb6145c6836010e74a0d5f100412313f73355604c841326069fb8800a0f1a3409dc40243d7321d69a1b411e9acfef3c48b0e3c64202ee243d68d9f))
(k 6 9 0x718517a3fe04d7a3fe7f60ff68a68c7105bc6224948080601c9b88fc87f3fb07f85f20b1f903bcf5eb4903dc5bf096e1eede20a4b3c424b78b33))))))
(br 188
(br 181
(k 6 9 0x680306630bc666f1084e298d18e7c0c47a689c7124a367e1c8f11a2d0119ea86e0e4044ee29f4d17)
(br 151
(br 96
(k 5 9 0x27b3068f4e25f2319adfc3193908632f903f74f532c378c275fd21cf1)
(k 7 12 0x116e26d3f8d25309af4b338e7aa7c4f0ff0d21db7bc181e2bd1309d3c7ec4106dfa699e6d93f0bba13e4d0f7cf00d4d310f83f6bf89dda302b46851bb461fe03dc9ea029f0a4078a8fda6a7fafdf43d1483f7b31498801b3149343dc138fdafe2634bc414f83fc0fdf3c3eb0a20a7e8c34b35353e3f60ff4ff3749fe3212d))
(k 6 11 0x891ad3e1487fafc0f27c5daa0b9d996df1e0f8887410631bbf23f60bdf82f1e0f88e24384d048ddf91fb05efc249e85e3f3c44107f87a0f04d047ec6f1257f4418d8faf33f74d)))
(br 164
(br 192
(k 6 9 0x1c401ee02270371d19785987b885961f50305f2924cf1a599807d83cffdc207e5af981cd983ec0c710f1f54d)
(k 7 10 0x10d7bb460030780eed19780b1f0790e0f710a441aa83ce505343581904058787e998e2519680fd658a42ccc0d07806e21481fcb148faa0a682d004bc1f10e4539ea661692019c40a4068cbc3914a6be87b8df1c809c404c7f4df1cb487346025a07e8292fc8185216248fd32294be33321))
(br 160
(k 7 11 0x101720ccbe80fcee8cf7f06f39f50433dfdcc5f2d3428d25120198f38390d06d240321cf01b41cb00cc7742256e823d030f42c20948e30d89108dbe9683e0e5268c0fa0ee81a49e701652fa10774bb51bec4803a3312f)
(k 7 10 0x1e8da7f0322c6222f5cda72024487ec2144ea9adc4871ac2e3f7cd0530e1493ca636826e85ffdd0f8f3871d113c7f43eafa069a0965f2259887e84e5ff0c6822a1d35f3814a08f46c0f70a78ce3896781c58cb0318c6c0749d2c3f484cc4b068f462dd03e29a28c0471334b00d1f14d28c3dc0f9c0cc2806a080d347f576029411be3a37d2f))))))
(br 132
(br 76
(k 7 11 0xf41db59047b1635904088ec2efb12006767da331a72243a0d8182e269486b8b2506c2f54f3a707a363a0bd4443b7d1ac4f1f1d8d4c40f3c1710412c5e7cd77e34e027c917098ff8788891b1d83e9e604fe30b1f1d9886b3acfb5e131ffc903a303e6b4f8185c113dbb47)
(br 96
(k 6 10 0x5877cf76076d61e3d8b0d6368b8d02c1e0595c3e1b0304ec6033d155041a978831110b017161f07e4c43dad1c05222066a0181ed6415509)
(br 56
(k 7 12 0xd620c0cc41f0888e620c5ac3c1b0ec62e67b5e1ea78090109e6314704cf8b82e019886b0bdd3e26a55a30167a2fe7c0200dd8b87e816cb2fd98f751c1c4440c410ec0d5427240daa9362702dac3c7a1c5965fb6ba38d7471b1d81f183588818320b02ce2022e02c7606620b94871033d25)
(k 7 12 0x2e160322e72aae21ac1fed2ae3586c2b84dc4d622062387c0aa78ec36099a48fb1504d1445ac0e42c6a278f86d1c12e20584f1f0162676e67a07e7c0911c123e04b44c5ac3c188088f1526d6ece0623fd470b830fc4aa7d19f174d))))
(br 182
(k 7 12 0x18fe8063a8d80b8fe808023604b756607921b645e78086c7cc01d7251f916602029014ff0c8d8ff6c0fe8ffb49199e4fb493e0554f17d44f8c6bdd1fd0d75ebd2bc4c9f9e030a0b89f20c0185af0c8ff3c6f1cb4088d5179a3b04ec22a96e4f3e76603dac7cc4f6884f0488f3c3fb6edb2d33)
(k 6 15 0x1ac1b26eb8eb138887c6a1b1ae3c269e9acec41870f98d6089840088aaa0eba38d7321060604aa87c90e82078550fc70f535acb407b58f48741b3)))))))
(br 76
(br 104
(br 156
(k 7 12 0x4f10280ebfe83c4547fd9b2f1006a20f902917be07e52f66f828e1233b5c23283c695f43e8b84838249f89f828849aa6c76a67ec403e48c0dbe03b5246015ed1da90905e24df68e85ce503219f1be5202d21be0203e67cc7e20a7fa028130500c0802d3b20741f20a07c81c043d4cc01a883e5be26c1d533e037bc26150559)
(br 188
(k 6 11 0x33897100c15596188971118b207ed7b7e247afd83f5a1f51503b19f0bc58601b0da401d681c0a0f93301)
(br 72
(k 5 9 0xc927c0c3604d3ee3860a4e20f9036f8360a1c29e21f51ff19764c7056b5bd4590f59f23)
(k 7 13 0x112161b2440c1b10993960f5a7004c971c303d5c26fadc5ea02d257cc1ea8e19236034703e40f956908063ea108063eb6e27d7dc3d48f1c07a9fcc1f8588cbec070da4008183d40f52300c558580d5a00f25121ea8e0a78465211ab3edea00d3d5aa6a8ff8427e3564f80c058f91f880203abad2cc063ea0187a91e39929f00864b8e3a7c02163542b3e0123c359))))
(br 96
(br 156
(k 7 10 0x5f2505c3c4228557c07413f00e4e30b781811838180ec300e2d041f38e7780def17d5b6046f9483e4df0f30f997d3c3515e3ff0a0f9abc921e20f91f898286fd6e88dc0fcec4c0b1482e1e61f34f0500c05828bb7816550ca0a2e2a855041708ef838072b5862117d15f01)
(br 188
(br 202
(k 6 7 0x1c943c406082260a96026720a2643e644134c88213cf500627620e9a0ae2a07883e44c3c07b92c38425f0301)
(k 7 17 0x2aa45f2b9ac7fc1d0182a2300c6a094449feaabf21ec0caafee2053e4feebf63b08c961e9283ea15778788770cdc5f12c1443e187d94883535e05c140f922c03557b372faa434029baa464130097c43c480e5fb188e40dc406f7807c868881aaa260b220981401c3c4c018782e2a0745cb9034f5af05c3ec0f90d0121))
(br 164
(br 111
(br 202
(k 7 14 0x3581e2635a78ae6b1aebc2917d81f03129de3a078bc5acfec25794f0941d4f03dac1c0306e290725130f715cd615c56bc5f4f099961492839fb8178f7a784c3e400f3d1c1b058167217c0c3a8e1cdcafc83eae101febf2feeeb2511)
(k 7 12 0x15af704da4352f101f2260a8de2643e7a81e995f32f90dc0af1c89c90268af5ac20888980f133694aafd14f29851de6d0ae22be520e9b8bb250707ee0f9235f301ee06de13c14231d03c1c843ec029b84a2a845c4253f7073783a11911de9e570bc46a2608c1c0a278ee78d1af1044d43d42371d1909f9be4105e35e812b8be9e7e08c1621910304411030f90d))
(br 126
(k 6 10 0x4383803070f33343a2083948260a5ac0dbc07e80321c3f7640320cf9f5838d6036fcb09e26903470062f905db80789828064107d925)
(k 7 12 0x6a7f781e59228d445251f898ef113bd3c6c045efbc1127b6882af115241a3f134b1be723d84d148c111282a1543c7d47783928788130f439f813178a7882517b8441f850e06e201de681ce4f41e4603c8f7c0fc54261e7083f64769036f6b)))
(br 196
(br 182
(br 228
(k 6 10 0x55c405898167780b5913af329c8d98101e216268a0a0167af607c8981602cf5ec0f91327ec8f76f8e1de9e2a8fc4c1477a78e86d77a795e0fea48450f13f131720dd9810701)
(br 46
(k 7 12 0x13d41e87e863878041eeab7985e4aff8030fc061b49bf70060e018e4fd3d78c03e42f1c0f35fc6723378ca405fdc0783e71c030bc4742789efee72be02ffa31c9ea3fb05c043f403808550380a7af180100c1f3c67202f1cf5fde2401003c657bfb898af131ff000afca7ebfb8023f1e3d185)
(k 7 11 0x37c4c2a36413af7596414e40bc513de9e1303dca0eefcc8fec570fc3f07133b010151e06e04af69027c606f8dd7b30a17d3d6457b7015f90d78e03e71d2c65f787e260aaf80845cfbbfb817d79a0becd0eb483e40d8fc14155f017f7099013f05f59c8625f107e521f9cbfb892bfe02c7e1ecdeb8fad)))
(br 202
(k 7 11 0x114360b0500f1c0304d149f62f8be3fa5e2022ac7fc028fd9a28bb200cbf25ff4f30f57f156262f102c01989b845acc715c05ff40a5af643c5a42ffb491401af0bf2e171896bffa263bd8381789480b1d3c17ccfb93ddc27081eebf29e61b4a4371cafce78394b00aff88db89e2f86c22478e4ed540d949c600d7f3ce4712f78b3841ea27e783c41103d44c118f3030b47)
(br 132
(k 6 8 0x3f417310d67fa6f14f31de13e7bb00c170b05d547f7708dd68aa1c86c313b00a022e168e1f82c151b208be04da46ed61e3d8b)
(br 222
(k 7 12 0xec0b110f10e6e022a4452c1b9fd73c190f112c741ff0fa89fa1e21de701f9e1f5078874c41c088be1112c4ced542587896e3b860779e6e0f10185a381501c048e00db802b23fa0182c8a00bfe8c77b2b80b3f135f70377b0983878c7c86b370dc061d070166e6383e68ff81fbd94802bea9ad057b703c4fc361e2fa8fc36964d83c41c7d40337887fc01ef034013f13bb23)
(k 7 12 0x87c34d0ec0b470fc8c3d078876f709a29041f87882c070c14a43d076161e4b02c0b0be1817013b0508ad63590f861b5f105c3655471d370521e14e68118b05f0c81153680af83d89017127e205d54bf5608cfc5f0226ed7561e389052c6b1da9)))))
(k 7 11 0x17c41358069e22a9ae941a81829e755e106c0b6b2085c06248f12c4c0f3112c890be32240f1135f98b0ca9e810543c4810ec3c4a455029047b121af65763a0d40093c3ffac44264d01c9b8d8d41622278fa7982935058ec6b1f310347)))))
(br 98
(br 78
(br 34
(br 182
(k 6 9 0x6c141285107430f70fc09052f9fb843d91c6bdee7c7110c4a8faf289384add1be1f6510ea182607c145614050e55a5f68fa301)
(k 7 10 0x1f4942501c312c06120380f3f2610144e0380be9183e92e18a90b8fb0c037d090dd5202aa5f40082aa53dc8f2443018a91f4f700a0380be93fa00c7d445be9c070050c0082aa53dc8c0788fdc48617ebc07137780e19880e0fa80b46c23890c3eb8601848861e80206c2de10c5f01c34f70f7))
(br 38
(br 214
(k 6 11 0x380f3f2460281d84006bcdb860188ec40882446e21b046bfecf03857d039192300e47ba0529901236191054a580c7c2400a5e1a7b801d6606634e616f)
(br 200
(k 5 9 0x513f99da1c21a7b9bc44912330c3dc1ff181345b10473e0980c290c8454a1986235f331)
(k 7 11 0x1d785ca9230878623310396f1e36e90c8454918866237552864220b0c8621894a707db3c40d9d94e17c617ebc0df6157e47f454a3fcfa0066453230a2500cfa4f70906b288185103910114ff5f95cbeb08033e93dd3fca2121ee11afc441ab0e8be9f0744a022e3d08c0fb7a3819885787cc0c1e26f8fcf186f81cf826028a80c284e01a29bef6a94321cf)))
(br 50
(br 214
(k 5 8 0x14e1f40c4ac207d2c1b8940df424a93080ea917b8026e03eebe807dd9123)
(br 198
(k 7 10 0x4730b788e0df1896141f91be030a8607e80a09256f109e27e014fc4c43df10a8fb191393c545ffc097190eb4612380d80e7c7ef8c47fbe9bd52860187ecd6e32a50dffe8c07ec0c24009f614940903b3e8ff21431fd)
(br 194
(k 6 9 0xb300c2df485218864f72304800dffc2dbd1f3c23e78dfc62a51df68c01a157e453f1806fb462479ca712f18dde70f50fc69fe0978c019dbe8cd6d7d802172ffee36f472a49f43235f3)
(k 7 11 0x33914be807138040c240100f3d845ff03c63ec1fa6103e7748c289f40cf6228ea1803008079ec201848df00802fff461497dc3972878beb748c0107f9ebee1c878b740185257f700212430037d8521afc83f8392b74029bf1e2030a0fa1e785482c0672fadda34f501f24601806260e8148d8407cee89f1de3435f3))))
(br 60
(k 6 11 0xf9c78855af7ff07895e060f901f22e07cb7b820b7bc187e53fc3fc57cf904018e4cb3e414ff1fb1bc017d01fa4f97b8f99db7c91c32fb03f0fd0727cc32223b7c7886bf1a9)
(br 48
(k 7 12 0x246c20110caff81c7893c400c789ff425e737ba96bdf4616f20cffa130075eda028a8199f4f1cf37c025ea95bdc2608c633e01488319f20805f4476fafad1c46d52af42a219ff8da15259f00801cf08206132207c8417b25548159f208fd81fb150f17d1fd)
(k 6 11 0x2ff2bdba54b7d0c2a50f3c7f43100cc23eade3f210c542621800cc69cc23ea0eebd6b5bebc2fcf91e020f9dd163226f353fd))))))
(br 60
(br 34
(br 157
(k 5 6 0x7b85e20f7150862a11c48867e0a02305113f45)
(k 7 12 0xf33f707c802226b2bc540abe8122e4f0548c6104a7f87f82a451acbfc159fd1fb02161010346c1707d8fd0cbec13b7b800454a513ba7ee00c46118fce780482804fdc1efc64207f88607f809153fc35a28133fcef98bfc3171012fb7d070013b6f91b0c23c070f7413c45e25205016100c257c0df19c671e489eae38900fc7974e05f2d0c4300c048a23c011f9cfcb616f))
(br 58
(br 81
(k 6 10 0x2fd9de0e17ec7cc3590e062b3fbb213c7bc5c276f71bdc8fb8511f73fbb2ffe09dbdc01a385f7c6328550f663e4030048c01c3004010f107cee882010907e0ea9431fd)
(k 7 11 0x13e20537ef993e2be02479388f2709cde2788280cfe91e21828430509439121c81801aac7ef58be1f8387e0a5f611dbe3c04fdc32f28430f11503487eb479381585068a20f3078986233f10c138506c7ef587e04af81cde5f637c7808880d5f0240443050f9))
(br 50
(br 32
(k 6 8 0x32c13c8aa51c4f8a8392fb75809180f92353ee84fc88188c24054667c4e0c42c04152784c3f60aa943)
(br 20
(k 6 9 0x184e1a5104187ec5f6fa06129ea115bdca59f10167f40048584106440c24fdc72854bec678c274f88fa22139fb8dee52f28c9060abfc8fc320aa943)
(br 28
(k 6 10 0x23c278948f9b94be6f07c140405728060f93fc80b3fae50fb2440ae53f4505f0f902affa062f8ffa07d75e0a869ba6f1bdfe45f29c069ea0580c3eebc150d8f27)
(br 16
(k 6 10 0x8672a7c4de5f09f12ac7ef59ca5f60a025294adee00bfe82463d530b1e35e208067f464a523ed4b3fae5450825e1a86c86aa21d7b819af78f27)
(k 7 15 0x3282804442a15dfe419ab013057f90f900338d7bfc95e3e632abeaebdc010a89e35e0d8323c614350861f65200584de4f9bd0c0c138543ec321e22186b05009187cf5c7e80104202fea76bf12fc67c4152882a323e603e6942bca5f60a8430a87bcf8658f1451fb086230700612be10cc43121d6b7c7819aba9)))))
(br 26
(br 132
(k 6 9 0x739f72c7d00f8cc401e5815af09b8e26b427c0c7d17cb4307a0081d78008183f4037dafcb6101f406bc2607d63e807929ea07eebc0313e347)
(br 157
(k 3 4 0x27c7e21904199fab)
(br 127
(k 6 9 0xfdc4360a5294fba0184cf80302dde61fe61f59a91403148363c9c41d7b8bcbf6278a7f43e67f56191ebf7de1501)
(br 167
(k 6 10 0x14a1b2d842faa18c5ba4600c26440080246c2091c74e03432101ee5e150fd93e0120c3fc9f1fb07ecbfc01848ddb53fc030a41a3fcb38d8586064548fac41cfa946e012fb7d)
(k 7 11 0x6bebd5841fd25a18129ee0fc04170b02f4e2fa80a181a36fa17d43fc0dd38253fcdf2fb02c6f7191fa7b8461fa5f5f6823d7ad790c714f70ab0f9208162e02fa6e1065f6020b93c401af1b1bf4e0f943210019887c9dc46f9942c0d710d828a7a533887b3dd23c2303099f91)))))
(k 5 7 0x63c40debf6031e20044e220087ca78a7e805138d80412431fd)))))
(br 72
(br 200
(k 6 10 0xc7e2856c8028db0df40309003311f6fe31bc0f1259220613924f91f3f24f8ce0f94f9c9866707ca2be918239f0073e297b549bcdf0543)
(k 7 11 0x7d8fc854513802f7b7b80a9e209c282609a09fecf98e31390842c20289c8f647d1a854df4302a860a8ca08195310486a203c24360657ad909030837a862b3e53882fa0a84826150c9450c9c7f404985c4363e9841daf86ec97d09030547d04cf8511527231f5))
(br 81
(k 7 11 0x4b1e278a1cf81a824890f7c390e5ac038190e7caf294729e213e647a72f15287f8080282a21045e2d71fd2fd88235a3ecf6dea009ec7febc578ff97f95e07fe7980101c788411b018fa8f66bad1ff15e0257cf95e823fbb22a05cfd4e2bc7feac0387e4821203f5ed66e87036d)
(br 93
(k 7 11 0x3f183178e8805c7893c4147fd6893c4bc471a51305e206da06dac1b9f1505e3a2178b68062a1f65fa8152fbe3538e38605b0c00e1be8130b04dbf9e424a0947d401c31b40127883c54a279ec20b93d44ade0993c4032f1433f)
(br 75
(br 111
(br 38
(k 5 10 0x57b7ccaf21f97642f19fd17a3f0287905ca1788f99fb80f6b0861ee0789fbde91fb5f660d)
(k 7 13 0x44a51b03e82870f353d684a48ee8faa7e8bf61053c7947f41fe2f8421e078a3c4209283febc142f87b8446f414f11a22e7f90bfebdcbc4fc40f105e35ee3fdaf07fa1ee3f705c3ea2fd6e7ba7e3c4430da7f41f207c87d45fadcf74fa788ff8019fb8441f2118fa91e207ca78d68ff84603e407aa8706d6a7e97a07a440f103e494145e35e8f11fdd7))
(k 6 9 0x3707cbea4411dbd47ed61e904346c5507c85d0c09488bc45ea3c487af0505cbc4278ecbf8d83a170827ee7b2f1439f))
(k 6 8 0x5f5fb4f09e3061867cc5fad4fd10165591378ab7a6893c67cc4c5315e7b436d06f8e8798df1d3bd101e5)))))))
(br 94
(br 78
(br 32
(k 6 11 0x1aca99f139a96403dea0a8883de30d3401cffb0ac34daf1529a6b61de882ae2a37c0c0abe9de2f503f646a5942ac4ec31c34d13)
(br 46
(k 7 12 0x4d7a178f78bd2ff17887ba717c3e46f703ef0ff31cc7491f91be060f9014af1509ee8d4ff48309c286a0dd38742f8d87c82a6ff78072f113030bc5de3fd0fc8dfb21ff7fa0265e37a1ec56bc051ecbc409a4abf740535ef1de2a1d2bdec0acf9be82ae77a944f645ea895e7bef1f96f107e43fcc7ea7c7641309bde136f1dd04f1cdf31ebc324f8a43e6104c2525160bbbcce1331438f9)
(br 200
(k 7 9 0x13c41f308f787e1f3130364a431701f22e1fe03c55f06528075e270a05fbd1f237aff51f2b200b5e2a5785fbc051863e682263fe7fa2f9bc54d7b7ddef61ac55beae47cabc57a147fd1f38e01f7c183d0f9d78438b29c2d244908df441433f13d9)
(k 7 13 0x1842e308260513a3e48f64c70f6836f70bf78263d85c27de8f93fd0de26bfd47cac87b006deef6fab8413f779be26bfb89c435f2bd789bff8032704a7f75118a6857ef03f6f7a57789bffb788822befc405bd95c3c4031293775bc402c180a278e09e0c4d13438f9d91847b3f07c93eae2301e27ee20567d0c3737dec4120e7c1c0ec374f93e83e6a628e616f031ffcf))))
(br 66
(br 32
(k 5 7 0x2bdbac309b879f2778bf68fbb13bf0d3ec134570c15208260a9fb11fb09a2a0ec07154d1385)
(k 7 11 0x13a88fc63a19bc5bdc3f30c2c862e0560c031385106dee288fc4ead6e117bc260993e6f737c4f7cc5fe3fe0c442871f2bfd3fd00efac3095bc0504b762c4202ade28f7e31869e9ee02bc6de2fa1ee00c426f4fd10e3e4ff43d4151454e378187f809ef6f701a5f832b8b80a01a88fc1fa180e144309d447f56261ec54ef6f701b832bf088c5cef4fb70269e203c44e9425873fdad))
(br 72
(br 46
(k 6 11 0x33af45e8ff42e2f2ff17887f97a652fa7885e20fded17bc0fef78171fbbd03f65feef2f1509a2a4127d8fc208fd8051fb0f9a5000d0a2a86923f1ff2f113)
(k 7 11 0x11b7bf78ca9e28508c13433fd22c2689b097a81f942afc80f11504c4e820a29a9f151353fa823f60ac297a83f609c2cf98fe83fc8997884f103e50cbc48c132188cff4032180f9dd230ff17c264fd1bdac2189978c289e210c7fc3fa260fe87f8134d118a613433fd9f300c31c0c4c1b2fe32a4091fd0de267fa9a0551fb051304cff45f2f432f5ad))
(br 48
(br 75
(k 7 11 0x52898fe83fad60febfe8462788bfdca1d092861f35a578fea7e817f445f5a9fa07881e25ed16f103c40f1131fd2f51ec6b578065e306209c40626086920a5e1ac5e22788ff6be0c0f1018cb054313014a9492fad06d3e411fd1ff20c17fa7ee884fa7ee8a3ec9f7b0be3e69f2faf0f5)
(br 81
(k 6 8 0x7f95ebb0fcb380f4f9eca7b7c6b2ae6c5f671acbe9ea24f93e9e24fb7dff4bb0ff0431f937dff6bc5f4fd953)
(k 7 14 0x6f8ff86e5e207fa3fe3e61550e0adf0f152803bb2f10760f6f8ffa7cc0f6f8789761ff2f1bf11318e3fe13f5ee2f5c72f16fbfe8de1fd0e29fd1301c5fe519f145bc0bc6b5762ffaf7c71ff10cce8307c8bc67cd3c46f14a260a099443caf5283e45de38fca78b7f6417d3d4d8e06ca3767b17cdf285e2069ad9c01bbf4bf7b22f152c1b7c2f1d145)))
(br 132
(k 7 12 0xdbcc7fc7fb9e0f5345f4058bd683b0307a9f4218d6ffe0c9fed2d681f0307a98d3803528066ed11a33e03bb2511e2e064114f103e11ac0dbffd38d61e34a67ad890179e00c03314f51bc73df4e1ad0648aab378ab7642ff72914337600d5a4fd153fd470f422b853c4ce0604f8d1c115c29e26703cb61)
(k 7 12 0xbfc54152f1007de8a05fe2a1a6897881b4701e9f7c774107bc2ad12503e5841743b74371884a7b86bd1007c8fd8fe8a86865f70c06a2865a21302e0a025041d522a860d894862105c0b89aa836d626c961c142107a9c60305a26ec31dd618e34930df4210f50210f0bb880f3c944581a18381d86928d6e5056fc4fce507e4bc6ac1b1da9c7))))))
(br 110
(br 72
(k 7 10 0x9f17b1547cdbe4137c4341086078e01e0cb3039441f2f69a3a0f4140483d45287af7f8aa081245425343e42a8290403491040a7e26cf88c703134ec0515af2f11302c0f908df48f1da7c24236103046c23617c0c52ec9bd47cc0fa878a9c3a3f2349ae6f51f3178a7f82ea21bd6bc312f98f61d211f9194327)
(br 78
(br 95
(k 6 12 0xad183e74a17c254583818be1f227b8869cc70c3414d10eaca4374881cbe0611b34961f2104ff44d850c43ebb34e9ff5e054d741dd082060f9a313614a7c749104254d3f)
(k 7 11 0xf51c737d0c911fb83f2f6196f9055c2f10c83e4096150e360adf10d0412839441f21ec440e069a3a6181fd378a8f5dbe2bd370d046bb9774d7a3619a83e66cf1b0c5f17e2d1f462a2f82a8380e0617f669ebc6417514327))
(br 60
(k 7 12 0x1500d9c03a18829a1342426849f8c48461137cecaf150541c0e6c1fb86482df9b570365f030be1f206e0c0e3e41b007220186c1d058e00c24d44783a1aa88617d3d3f4c721887169f603eb8a21700c0a072fa79788891e0702906d75f152710cdf030c75503af18e069200d249c07c883e4174383e40e9a2701d04af135240f13f051513)
(k 7 10 0xccfb7c5e33608306194de39be2fa82a18063957c146c2cca20f9150cbda68e8aa20b7c0c15415be3e60aa0adf1f337c825e29fe860783e412aa8bc4860a0bc40c2f1434115f3fabfd15e0a7fa5fe87a8870503eb87fdd7d94d1513))))
(k 0 0 0x0))))))
(br 132
(br 104
(br 156
(k 6 8 0x39b2c2c0ff1a47c67c05a7c05010ff0f883e07d43fc1c3e2122e2487d41f517b83ea321fe1f10247fe1f1cb03)
(br 96
(k 5 10 0xd470b054cb3297ec041caa80e0248c782c341e02d3c058f81c340a888981b8816033d)
(br 66
(k 7 11 0x234550022e96120163b3102e2c130f5003e118e78fca38471b018f8f18b30022e9659818483505f583fc651f900216008987a806651fe805b3c7c81601df98ffd580335e1005eac7c83e0b1ffab07ef5d6836031f147c9)
(k 6 10 0x13470f88136212c061226ea4e601019aa030097aa38fc800d597aa144f81805a4009a802aa1200cd43881aa802e12f983d4121cc642a5ea389cc060169471f9c9))))
(br 94
(br 80
(k 7 12 0x709d8d388a27539280ad287a8075a0061eae7a7128075b120cf963387b81b0a6813d5c68d601b4f1ad715f250df756b9613300e0b1db9d7e4b93e8ec221f8ba9471370f50162e3bad07617b622e633f4e6143)
(br 72
(k 6 11 0x70ff44c3fd5904c04d3f485a78938426b40987a81fea7ad3fd00c0fd679807f9f983f41c3dc034909bb4d017ad04cff41381cb03ecb2480e2e7e601c5ee4250c5733)
(k 7 12 0x18c41885a383b3846eb463124a05c3396614302a22893bc2430ec8c6f45f01e2ad6ae2163d42fb78a3d417f940c3fc094fd0f52945509ad0d7de06e0b036b01eb30a2a7fa4484e06359ba944b1ac0c26dc2f806d62aefbb4f33)))
(br 96
(br 127
(br 75
(k 7 11 0x166351b9aa4f3fd1b0c431dfd0b07ccda01aa42c07d781cc636d60489e21fb24ebf541a01fe1fa49eab1dd8c208d781ec66a8d85f441724c2e4482c0c444c59878d2169ee22bc2f14f1b0274fcb2fd82ff2f1d11701)
(br 85
(k 5 7 0x2245c024301c470327312aa2a97eda252360266a1b039b86a094fdc1c391b8903)
(k 7 11 0x1c82707225549409c941d528603a6c490f0b11ccb71032f40d8341c25178115430aa8ec6c16c601e4aaa4301d360f0b0189812c581f1e21d980109066b6255459a5011ad219c85a7c98893fd10dbed5a294ff6bcc03d847e71aad176c3721fe09e34a9adab2b40e4044445a907c581a0d9fba640ba98925d1)))
(br 145
(k 6 10 0x8d04c1fea536832e24a0cb26bf2501399094d0ec398b07c2e1ca3e2eb41f1611de3fb632b9134a37470b0d0131504c9c610b7103)
(br 129
(k 6 8 0x55e42210d021a270713c4b688558c2652d8c340289d3c055413344aa098a89dc4130be76c1b270103)
(br 149
(k 6 9 0x6a84a65a38ad449291c342c069382709d504e13a584933124a0e129128e498cb8f250d624255408868430def126273bc372cca9e196890d0b00d892507094470b551305)
(br 151
(k 7 12 0x1a04b5e61d11b05415af571541f0b054039b8586a7805929541c0f10544e5f20dc56c4d1658588898c2598ed1c46879673ee1e20d41e2211c1eac230888c764550f966c29e1a8997c80bb0ff5fb15af0984d884a1d89e279c8f8390d6a85f6d54f11470b6b)
(k 7 12 0xe2713c4a4d9c9150ad10c2765559898722f91673ee4dd28788b309b115095a2529949b1fb865564c30ec93c3f0f7598ab885f207172c24ca3888d84cb48446e4a6106e4a27b1c4f150f3470b6b))))))
(br 98
(br 156
(k 7 10 0x4783f4fb461f19f0181eec238d5b722a85e8c9f1f1001171f02f56252a47c41c3dc0f99e0e3e262120967ee1907088b39f035442571030048c83cfd48050d02fb05a3010646a034ecfc250b9f17cb)
(k 7 12 0x27009ac09550026d23818a8a71f311521213a386547ef507c4030f8a3a9d7ec440107dac09550aa54afd848d6ed2fd87c51c4402e8d1c03a7316f732c4b0917c021f14717019550ac7e9a215bf147123587bec806019d98830a95ffc3f43e236d383f18191f1251f9))
(k 6 8 0xd7068279203928640d54894bb28f44d13f34f104da594059bdd06060189ac8374f338a20d1309ca9130cec8ab33b283b8f530a2ef7448bbb43)))))
(br 156
(br 60
(br 96
(br 111
(k 7 12 0x2faa784c0ecbec4e3e46fa78762609f7763fd3ff0ff1b29f562209aa89213cbed7f562fa85c3fcbc0ec145cc3416f8213ff249ffc3f4150541fac22fcdf2033ff309787f83b059963c4df110a85f56f92f093d62fb025b29e81124bcfcc811787ed58382a8d82a2e9e575f)
(k 6 9 0x36f9ff9860917a063e402a7fe9f762fc14bc3fc6f913ec9f5e1502a9e12414bd027e75637d3d52028485f526c4e5e6fa782b1c416307e5))
(br 98
(k 7 12 0xeb17d8241725c18aa07b81ee8d07ef5a7e8228fd1c51e22797876225f756022966421b302a52370d0fd8bea192fba70043f7068a72c050f706e0a0ca0899a7558098838cf81a4e2e3889c82060d82a0a414ff1fb0a44f191860a29cb0e2721f0f733c1fa625f6069c5bf1e2341ee0201921e35511a0f7014fd0fd003320cc2d580d191f1eb070d356048f88830b83828191f141a9)
(k 6 8 0x152192a7442ec3fd142617c9d44551143fd56196bda23e3ca069c4ca5488ae257150841f109558353)))
(br 44
(br 104
(k 6 10 0xc87c068c8189b649363e1fa1f1a91fc199b0f8bdcf9be6fb49be66027284d8cd3d89be02c77aa553ff87e83fccca75905)
(k 7 12 0x72b4b44150b844e50a9ca228a1360c4ec40982a1441a2e8bf827d44647c428aa40e820a37f520a28d8f1145542a320f3e0980e326505b18137c15065c4025846e266d052501cc63682f2882df36c16be0cada9e1770a491fb082e3b3713050133))
(br 52
(br 96
(k 7 11 0xda0a0ff63863909873f79e2487a83fed11f52513c46090da2f10f9898ff82a8982978e3027e626c14416318c27aa82849bea931dec7b2fb83c4152f947b07c98cef051d05f56f927da040f9c9bbc4c2f05c3cc298d0f9a7829a223c942f105170144927416f838da0be881517344cb071b4f5f01)
(br 98
(k 6 10 0x34454d686405eec3e3527b32c7787bdd8123e20f3e57864a26cbd9381d2b4bc32712fb0bb071707c8fd80e13a905b1)
(br 94
(k 7 12 0x2e5503e65341aa84f89f54215d92c18b99611b89973e060e06ee62e0309c1f241bd0c8e9ca4f8ed485e178642f0c9ffdd83f207a8295ef6028fd9a407a97aee169c15083762609c2f10f51ff0fcaeef43207efbcbc74bb1bdd5e7153e5b10545ea27d2427e553d889f1585d1)
(k 7 11 0x610748c346a474fc4098f9ace9c132f426d20623a4adf61399432b101930c7a8eb4ec84d2701d52cb7613e8a480601634c7d7234423e66fccaa6f4316880e076becc6fd794666f49c410f88d72f53882e9b62260f6a91f1696553))))
(br 20
(br 96
(k 7 12 0x11824d11785e7e61fe639be266f4b20b848dc4c149463548ef11409be5e0a0a849a2c706f2649c29261e20a20b183f29be0dfad2346828d9050fd4fd37cdf050ff750ef2f051d05fea8b81327416f839de2be4d7eea2be4c05afb8d7bcbcdb36d3f402e774a4b0a260a0a83617d15f01)
(br 104
(k 7 10 0x2100964008df0a828048e142f37a83ea3f2109f99178e04ef45e0b629fa07c8408c9941e7c2f52c8bc6cd29be3e6320a1ec6431148867c0258964147e69c338c85ea93d855641533b4832710645d52672a5971c020330a56acbf8df5967050ff)
(br 80
(k 6 10 0x538572f50fcdc821b10748b0abf20fc94f6222c28fa89a22c287aa99ae3883c614d7ad23d58e13456143d5fcdb0054f0aad81)
(k 7 13 0x651451ea4e00183c1928032305c869f3c4f8e87abf80ff5c8850fca7ea9c452b87f8e200c3fc7cc450129faa7132f55f96fb1523a14f5e1f9192729c4c7f409de83f2ae1387f9334e3eaa601ca396428553f3713083faad094fd0c4310799080a028f9ccace9e041d29c1fe8515e27eeb8e81ffca07fa9e157e5becd707eae4ef07ff287b2f50260a7b85a7ad7fb1))))
(br 96
(br 196
(k 7 11 0x3ac3fe813ac7f4d13fb83fe1f93f30f5211520a121a21fd07ac2924842109ea07b9f980a7beb218524a59520309e511609d90fc9be158502b0a9915406923e6a91d00f50dc6caa344342c86140745a480e170901)
(br 244
(k 7 10 0x1f52f93ac44760f87e6220f8ef9c3dc6209f6cdf8d0391d0be756347d4750e9726e0f931007248c0f70920e750ff0039246074026a07c7ac1e3407cea8022a17c1ebb23a1fa4201c140ec1c0c3b170109)
(k 7 11 0x1ee0e1d8511a1ea00c85167e6ea2b48414c683e46ea01d66290f71572405318fa8486301c68535a03dc3d55a4203e554010309492340fa83ea1ead98d7523c0721490fd003491f35489209e51f19f9)))
(br 104
(k 6 11 0xa0126c024602849f9c280bebc6a44d85c7c1cf61fc5e71073d9f9a9e7c00e6d441f271c705ea814d854151dbd13e3e6d2f05b1)
(br 88
(k 5 9 0x345342a5456454a8b95bd4590743d74427d9bd0deb62a627c544e54952ae6f5b181)
(k 7 14 0xf645139fc0b97d0a00e6c4ea22289cae13ddc18dfef6b84209b301373523aa61797657979f982a13027ae1383f77f61eabb0fcde83f2ae0e60bde5e3a5e95d763bc3d4bf95fc1441c9ca902b7a2f079f04c5e779522b7a0b03621177217a88b0a4a26d3a989ab907e030741875244d0e28a1525857f08aa78581d1))))))))
(br 164
(br 60
(br 98
(k 7 11 0x20d5e5f0880271070ca0a064549c1511d0ae3eb17d81f565888362abe03cc06d6150701231f51a08c1452be019f4460e29fb49ee7d3975c067bc2a93015f0141585017942702c1c8e480d97d8294e8d48bff88f27234053f4a72f81c1b2fa7b836df20c9e447fc3dcbc358284287c48f1a4105e51320fdab01f60d29470550e3446d3caebe020040c462583fc3f5561f10733)
(br 96
(br 167
(k 7 14 0x17ddec62f84fb0fe95f77263f019fd84fb931fb7b88d3ce146806925e0040c65afe8588d032582f9c0f704a681bc68fa91d5996210bc490f313c7d42fbf12c467e1fe05afdc0f4d3848eac3f401a1623054f08cbc0f631f1)
(k 7 13 0x1be6f9781117a5f282610e226b4f02cbc05a78bc3f43fc1faddb29e2f0bc3f6ac2fa8799be528e0204d542389b5878050f09f65fb72b450e9e05ab80af8060180613ca2653c4ce4924bc6497d59be4cb587e87c405470f91))
(k 6 9 0x13da2c9651948cd159003e3b2ea88701a38a841152f8ca0b920977e0e07eb8409c380f264409e0c160605474d0be01ea8449c5f052353)))
(br 44
(br 96
(br 111
(k 7 12 0x10e7e9eda0353fbc71238235e0883e5243b3f1313cda15e921fa2be358937ee2308c6f908c3ef0eac23b901e490f312cfc3f41f8980f12103c5abd69e4d83c45f25f37c0f10a6fec3e34923ea03c9e6ffa0f987887a81a0267e1f1a09a4dd92838d16f9429725c908c9b98d3f01e2bbb904402dac2bcee30f5474991)
(k 7 11 0x682f78df056d122154d0c6f6082f7de6d054be507bd66f8fa82615bb016dee290a86506f79beda154f13daedc10e9e7b5df782817cc6aac4a069bca0e01c47916884d34410768f0a389f896926d050f))
(k 5 8 0x1346b453401f8c47630242b7c85232141ba06720ea29ad17f))
(br 52
(br 96
(br 111
(k 7 13 0xda81348e21e205e961b051c41cbe4cb2385865a78daf8cb5fd2347d402c3ec7eebf7f107fa48cb248587e82fe78261eb5e6346149e6135f347bf7344388788bef20a8be4fb1f968a79a791a2fe789f61ea5e2652c16058e21ea1f59113c9023e6f5a7983e6710f14d82e43c1d3fc1c43c53d021f6be6046e47d48c07849d64f34f726c1e22f903e641b5f1f50be4f36d0f525)
(br 97
(k 6 8 0x210301532214b17d42103231be960a85f0fbe131cfec8ecc01a097c2081a486887b597e6425a0d98f98e739d1c27987a92818c6778064e5f0f51b1a24e7b4b1adde15237f)
(br 153
(k 6 10 0x58460b470ddc4fe05a646b6fbf9b40fc44cfec6e0984b88381b275f12c09c1c06e21bb687a9724f11b5a46e3ea1f19106ef60f99c44c5f6d05)
(k 7 11 0x6fa7a44031c4420b9305e29fdef64390e9a488186fc0828110fc982263ef7b4be502f0538a599616259c494034d0e2f66fa79184609124cb1f899649b75f33447d79c125b43d4031b73d47d49614389040d0e139e8462490f97ce1eb2c42490fd0f8af98162326d88df23b9e507))))
(k 7 12 0x3eca219329196eb23880f5c72516265272309103470dc0e4a04ccb0f1ad10e10fad797f44607cc689d8a6a9855a725a1c7a0f00c9a3a06b0fcb03c3dd343887852064a1c2656b0f3840c8c1c3d91a710702dd8261ac1c27961ea14e85e1bb23b1012a35441d3745fc6981))
(k 7 11 0x12a6a988a2f810e38e3841ee0e9affa21c43889f183a1307a8c33f31f54d04e42c91c6ec571f523530e2261f900e1eab223524bc3ff2f9aec09e103f443dc83f6ec3dd3438dd977c201b750a6f32f99091bf99202918be06c45881f2461d60e910d59c71f1))))
(br 60
(br 96
(br 111
(k 6 11 0x2a90e962313caebe0492f3580de30fac7c81ee499f9cf508c3f53f407c98477e030ff1545907f8656d6789f9818829623ab07)
(k 7 12 0x2ec5f7e5967aa3e4438297cd61fe13ebc2a25c38b2cf53f3ab11e394d17c4d0be5e4f3ffab1660d631f10307d413a7d585e3e2460299405274bb71040391828415500e449900d561fe1e9053fc6b1053efc1d37941c41f226aa5f1944c83a6b5871138c6820e5f030f))
(br 98
(k 7 10 0x2fb61af83f60e54e48022fa443cc4787989f00aac49c8074980f12e207a1c0e02964f89f295f0c47120804208fd83ffbcd7e41c0cbc0702b52ca01e342a2f81c5c190322aae71a901c0e7c2343fc571fb150063f68a0539322078f2717c0fc301e9fe8f070123)
(k 6 10 0x1f109cbe8e0604f2207920180651c91f901a0f955078a23b03264264786c39061c61c1e260a00efd1e0448f429fba48982a0ff5fa3c341d340509f542227c3c0713818ae05a91523)))
(br 96
(br 70
(k 7 9 0xd654af83583c68fa809aaafa1dc4961a8f792394c40783a49b43d4265ac3c3503818fa80e3897ca673d345f6d85f8711ae22e0a1b8bf862f9a8493f7088387896ad15e264f00cbe6b6d0f59101)
(br 65
(k 5 8 0x740c267b350bfcb20a00738928aa96f7ca820180e1f60185ebc074901)
(k 7 13 0xf6e5712086a291ac1c71914d0be5e751861e38c8a14712f14f01006021c454d94fe9ac993d4f500ea91f527fb7b9d4254780d7966a93a84a1f50f008554887804b338aa41d3fc0a8ffa04ea4880afec284201d346b2ff01d043897fb7b80307850f3a8250701491304c09b8a08262f91826960a43a45340307d842920784107210b8b74f5f85016d)))
(k 7 12 0x2709c3d40c00ebdec150543fc151fb47838144544c1c1f97b0f54d2bc32154280e1adb42b3e0a9387a918e20387cd3201d980ed911e8d07d720d0b763887a89a6a9802b89783ea4702162269a58c08f88a9c90b12c83979661fc90327c4328a8fa8070a033da47a907c0d648c09ac8289b2f00722070fa91801e4b891a0a07590175)))))))))
(br 88
(br 92
(br 117
(br 156
(k 7 11 0x1732af64c0f9106545e1bcbcd62ffae0b82e93db17cff6207c85f1eec071b83e4071b99c5c552f8122f2a00f9f7b789687a8418cb7da3d6ac07cb7b91a2e4197979bf8bea4688337af3848bbaac8271ed2c326f71117d53c092fa83807bd1f999c27399b87307091781)
(br 161
(k 6 9 0xbe03a04871917c68be02f8e5a2fcf0b43fa08a785c5fba8e0451c5956ca8222f19e2597bb4e1a5048a73bac1b8b81e046f21f7655640bcd90e1a2649c6e6907c725)
(k 7 12 0xd41733aa8228d6eec5b62cc1f507d70f53e476b20766abe09aa9c80e554b090245f5925d38876fb11777b61fa1c273d8de12034f42e6e31f9c8bdb87071042eaab24a2c813393fb3387adb013373d0bac92a9c0bcdba4ab25e13c111a54e0e7b8e59650b)))
(br 89
(k 5 7 0x27a8818b2be10cfe5919c737d1443044eaca95a1)
(br 103
(k 6 10 0xc1b1884e22aa1696436042b29e209c94dd0c1c41883250469c2cdc3e401cbdc07164c42c0b6f20cd80e2fa106e3601e050c9d442795)
(k 7 12 0x86039ed0f2a0f900c092183a8843ca939ec1f25106404a4d3ca7179517e829d2f73db01bc1838221f20604e0e7f0766e3545a381807270eb1e5ee360ded5471fb1786f471bea4942dcc4db1c820600e078e16a2006120b27ee9927250709412048324b527f73953d))))
(br 132
(br 145
(br 115
(k 7 9 0x18c4db18b2c70c6763e4942763804a7a6ce8a8368d12a0e254ec6c94228173a4b1609a90aeb22b826d74d9d016b2ea8e0c8332a33a68361a8f82b313b478e89a95045074f115c0ad267591fb016b21596436322781f4f03dda68af0313e3c0dcbcd8419090795157f)
(br 151
(k 6 9 0x129bc18382224c4d060f2a1d47c368f6fe0e3f0f07f108a838fd0419cd2fe7f5150d2fe7539029151fcfcd3c44769c70b51)
(k 7 13 0x4c5f9d99994a259b184e9b0278a74bfc9e2a9b9319d658c20f1c72418e42a7f69e20a94e0b8449564dc14342c8159883ae46935fc410d21fe26ebcc9295e26a8902322a05abc1f632935448119110fdc120557631ac9fb928651fb969fc2dec110a8ac1506415bd59253182b8d2dc4a8aeb872b21220d64c6334e92a68cba70e53a37250b0d07)))
(br 149
(br 127
(k 6 9 0xec6e320a671b02a671b11415bd437f24c1677a362ac66601b26dea0da6a6624cec64059b2cc0d2ecb266193715bd05fb15594595)
(k 7 10 0x12a26bf92ac74687d82a0581692348132a11da4ce172626aa0246e4a04aa8ca59a847ec370e47c550cb71fd87925370b0d0ceaa0d510960b0d06c6726c350d1f3aa0febf4785b389d0b0d250eaca23d9c6d5423ac867d79d0eab247dddbf81a210363c8f3501a562a43ddab1e7e1d8524233958b20cc0832fe123e86038169fea9483f8f671b159f))
(br 151
(br 127
(k 5 10 0x459503f690886e092f88fdc1dfd02624083602d3c6232457f672bcb203de64c376d33)
(br 125
(k 7 12 0x3d7c47ee085a475110b1fcd4693f112820462417aa0782ccb35312900b197b1fe6db63a808b4825fd0223baea875691fc24c4547c4102c55361a0c5fc75268a84f9f3ab489e27a39d44f7f1967)
(k 7 12 0x71967e2ccfc1cc43abd9844f1b670157b30bc93a0e1a3d83475670643facb3c7c9021c8386aeaaa6393cc351eecc47db33989d47419206f406afb83211c3d9f56bc40de8f66ab3d7988bb5e865fc430cc0a783f84878fc9d0e424641c2f111c3c2c9c8cba8a8f8066257c40cc48fcfdc40d78fecc1c03c184ca4130c23624e6c1c272a6620c1c079f0d41)))
(br 157
(br 127
(k 6 11 0x6c0c99c6e040985816c66601326260592556c584f1ad8908f07551d84c9998124d8bc56401c9624065649487166d84c9868161b0193955116795)
(k 7 11 0xaa4a84c430d070fee628536161aa2409542d4d89b1e3a0860e32815e8433b1d46e0c1441ac9fd3a0c4ec0cac9fc189d87e04242cbac5a18bd7511e8e3e3a948d8a80e4f058dfe312057a40a89da2c0641c3f021286570d9f))
(br 153
(k 7 10 0x7d2c7b550261239132424a1b070ca67555116633ce966419d81f09077f4d1d42f5d64c140a457547cce36579f18c050c9fc36b1998d8da1b51426b236b449efe00e260a3f97a8b6d3393955f)
(k 7 11 0x3e3bd8192c86b183e08421930d071a21a2212d7a0f0209e3204836f41c22fe01bdec7072ed8ccd0cbb16667de1fccc3f263f8a9cc110387c077f279513622630641c2cc547e7c2cc7c540ae64a84f7f022070447e46604148105e859ca7bfb389e0e5b6546d63335f1b))))))
(br 72
(br 164
(br 96
(k 6 9 0xee35174210e3e69301d3243d98e9ed065417d40e968a17a18360b17d44e650fb05fb23f87ceed25fe436b49fc65d9408c8119689966137b3f05)
(br 110
(k 7 11 0x3a578e450f51048c812047ec511502554578fecd323a861fcbcc249589e1ea3fa8c8c6c993f902113fd51a18c89f23025bd417d50c14266f8eec843ae5a4f8237b154a23a82ae0dc4222826af2f1026729e1282a195)
(br 208
(k 6 9 0x59450f8a8f50455438f4be0a028118c82b7a83e3d3f701d07bb3cf85f51fa190e360b660146e6604029fc8bfc62f95c8c0fcf8551905437f)
(k 7 11 0x2c97f42182ee85a572185a168aaf8860afe1781bdd2d810ca3d052fca8dd23046ca43070077b4121c7a0a5f9527c2327c557c16a182bf88d2f11c0f7884f81a55eca15f142be39670a3ba370380ebe6911f12a7e65fd0c82b79843493687ee17d26ec1ba0c9ca807bf193e3f7dd2d810971add718b45f27c0c1d572300b02bb437feb))))
(br 156
(br 116
(k 5 8 0x1663ae62e07d06aa06c064604ce726421fb83ec49af0c8483a0926275f)
(br 96
(k 5 9 0x4d08df1109c7ec49c088c8b1183824b45517d52c814daec1f94671d05)
(br 110
(k 7 12 0x2f4a15f0b6a41b80eccbd7f1d1025abd2a44611575135c030b93f52ae10794a26c8ede84fb847cc9fb237e2c43ae5b5e0be1f6991b81603672e4fcc8c18f1c585a5671c69f8fea128764a98103bb227d2e04b44517d553034605c06466bc582d2b5f304107098d2f319)
(k 7 12 0x2a5ec7b0f11533e03ec8c42820f9152f63e0b988a8aa0f9106bd731705152deabb670bc015247ea76fd19c0a3ae5bb7f0a94f104cf89fa93109ce62a442133e3e6729c6506e7ef7a0e01d3e2e4107c9f8620399c6e2591884b404d483c5964cdf190581))))
(br 116
(k 7 12 0x3d0283d732f95233506ccfcd3c4bb0bf5299afd17cb4dc8316b38077b03731074101c2a01ea4f40717731157d3dc050f40a9e2126da0e43eecc1c54a78f580e5f91e117d9f74114745c548380e923d050aa22872cc4ba9488840e40ffbb53e12a515241c873bdb6aa1cb3606099c83bfc8831aea6deedb551ec5e592693c1c6504931167292275f09)
(k 7 10 0x3014051103858ce91892072cd9108d97b9301c42b207c81f221d7530659305014fc40c82b383e6044fbfd8032fb383e454b383e48565fc8c6c8c848c0b29190227cac46fe33030741300c775c665dbfa68a95704db73f16c99896032449fa92381a302b026ca9827c0d4f6457d7490079f03212d09))))
(br 162
(br 164
(k 7 12 0x27820b2f582c089e1f885bb336055328c052301dd92b4caccbcc2307764b53ad2339ec068d828be2ff5caac8037b24d3c1948eec9b02acf59b200cae5601918f60595b701f2cb76a78e0e98dbe29af80d8702c36bedf0533)
(br 188
(br 116
(k 5 9 0x2a04d54068a81a260e0a2edae5e62a5321f654856bc33b602aca08f2451388a27335f)
(br 100
(k 6 9 0x1c8c8bc6d9a67d5c664983349369261a7e2d72dcb72dc9f993f11f36b8e8b76b87c9cad7414f4d)
(k 7 12 0xde601ab336053108c0ff99548652303534fc40191eca989e0382c09365f1261101ab25e464b053314d5e1914c0c1fe53d362600c7cc742ccfbaa6801c77c20aaf0c9192c1d4d81534ceac0bea767b139948c14054bcd6403a319455575308cb3033e0e8357602a7ee599f751377605334d2d)))
(k 7 12 0x4998a68bd1c2dd354c178180e1d27a698c689ac724c0d47daf4ae7e20641f5e6cf62984d2f33105fb6af6f11d230824602ecaec01a8e360a0721619c8c6c1566042b0696b818c882ae461cc55421d2f0a6d21a54cfc4d175eb96ed71d03e46b83a0a7a6ceee817c756821031b41a7ffc6cf05c0301c0315af0ca08662f10dc34320345e2b233275f2395)))
(br 62
(br 116
(k 7 11 0x2a40bbb1ea1f8be450d19e46218f501ae14ef5887776c5f578a1213f05f05218f52bdd62f83fa0a43bab21edb63da9a0801c8fac59217b2a5663a7a2f41c418385c34108ac46034842d667af630c382e38f606893077b035d62e0a003079b3da48845489c1c06463d807b354d780e320c908061ec1ebc071949094106b26275f33)
(br 100
(k 6 11 0xa1730357a330340d5719d4cd866375d8d15dd98cebc14c676619a49f8aec7ccc734eb81145d35cd3f523a2b84163337b)
(br 164
(k 6 10 0xb4601635fc0682846590e846192cbd818693fd0eabe380f09e2f0d4b00e2f4513c0d07eb00e8a3d9a908584e653d8fc32a6764646fa58691829367bc733)
(br 188
(k 6 9 0x26c689a26d786d410f69663d919330410526999ba33212d26c0a11934452a6bca9196fb0be0623d95326c06a58170705c7d407d6241e348c14235f33a3)
(k 7 11 0xe9e3c26700a8e922121c3269533f805ab4451c01c0f1c0ddec9ebb2c82999198e4780b8ed2044fcdf071760fce0142c7f5a63c585f116ca399a493e7f0b20a660289cf606936ae333f10af367b59c72125)))))
(br 52
(br 182
(k 7 12 0xcb1d42e610c567c19b5d24a24eb483d6919bf8ea3aa8865640cb1d42e621cfd4cd869431651a439f10c9c21b49671c0f90464b0f41337b1fdb63300c660b924a21943691d1fc33270098b33a15f)
(br 202
(br 107
(k 5 7 0x9bbb0df6fe666398c30998598e0ce35843309032a4fe334369)
(br 117
(k 7 15 0x9b49fc5e198581341017394697f80e5fc5cbcd462a21d547f07414d091bf0e8b09e130f1551be1e20e198598e330cc25349412c385e542f5d80702c5d3466fe8619866361462a41550722e1ca083848661b10faa5383866129a4a21d0654728b5fc332f13efec7bb437f91846110c2eaa2621b98873e7e394ced234ec8837fd719)
(k 7 13 0xa128544218a8cd04218acf8d228bf976169769afe0b5fd3ad22a235a461c70268d4c093f9988e091344fbfa18a8cea66c410986641034384d1773041189798490cd230e387f75dd8d910f5dff1c5ebf9a38eb900c7c638198b48a82213445a430a0e3a98bea660e0cd04439fa91d)))
(br 192
(br 188
(k 7 12 0x1ec1d94054180b9fdd9867323a860cc331db3030fe0e09cdea9f07054d06766073320e9abfa39546862f328c6660ea6d78064d5110c063f89a0a26534f48133070439982a5b084600dfd0c054d8b19)
(k 7 15 0x7300c36991cecc14d34667e27522f3d320e39a7ea4745334cd9ee742f8d896660392ecc5f018cdfc3dac8967b1fc0ebe1d3328c7b3fac83f5933cf33ff19cb22f0b3769b65023070ed989b076d333f1610b2fe167943a661359502333f143))
(br 164
(k 6 8 0xffae014bceec17cb6042dd9330472d0cc6abf03460397f47e338dc0e321971c2d430fccdec0720c64a33610c14a321b380e3f335f59)
(br 156
(k 7 10 0x383307d83d78667e462e41cb901c96be2fe5c8c4fdc0743eca51f521fcc447f687ef9a4787bdcc5a798be028a22631ad01c11b9096cf5b9600cff613dfeccdfd02bb0fe8119014fca2b2465a1651feda1641664bb269367b597fa7)
(k 7 11 0xc7bb31cc403a79a9c5a0c41c7fa74f70066e1b9798ccffcbb0e78e333733d78675919230668e35d02bbcf11d53ce473a4c8c707538333733d78b23236a6407a99d00a7f5905da78f0836033707c7007410502d022fbfec84b3f59332d232a404d15029daae384b0b332d4725))))))
(br 32
(br 202
(k 7 11 0x38353e1382a9fa9054a60e3a21895935d8a7ae5e7360bc7e405424bcc4d3f16cc989a1ed058eeccc034bcfacfe5327c9f1d04310f64bcfac0f9339b254439b08662322199bdc98437bbbc714c333fd0cc5e6860a94c66199f88c3ae5a134546ba6a98f61d339d69)
(br 192
(k 7 11 0x135cc536b91c268877426ed8cc26cc0b905cd3f523a024333f19306c1ba90a69a0faf3615c8c691981bd86629a0794a234ba80adb03a7e2499c2353ff093199a7e805db0afc6a62cba979a1806572757227d5d4da43d8145e6feb20beaf69603218be097765e60bca0bed27fa1e364125e69d1d3361)
(k 7 12 0x31dcc1a0c8b67c09cccb4930e5815919a7e817592d4300e1b2a0a098640264d3c34289543451730ea873f521d56427dd50da459c71e516660f360b5020981e4f2ab2219fda405de81e2d8b335f0a149caed89f93c702d8b5f331d)))
(k 7 11 0x8212cf843328b5a4fe16a5564d710c5ad27f0b52ab3533607eb282539d4692ca8a19af3a03e7cb5ec409692a4a9892a1a332750af829b1c6c661a4b2cbba092d0eb52168b9246e96466db810d4307fb67f0073d0d06ea1133f599505))))))))
(br 100
(br 92
(br 89
(k 4 7 0xbd4b41b37b7e4cdf192551495a1)
(br 173
(k 7 10 0x11201e582e893710ca84f7a31b97805b596803072fdd07ade00ee84e1931d5c7f3a85c7fcac02c1f8ed62080968414f70063a6b1aea5730680e7aa4bd1c02fb6bb1041cbc6b13c1e48c3a08aa1f2560203dc1e1087c8081827db03d42d63d00e1397d18f42fdb419509)
(k 7 13 0xe36570bb472d09cae0228e252d03370f902d85d76da8c04c89be4a33f6cb64c2d1582e413703dd94e8d428271b04a361288859067624483271b4137147065504aa7db1b072f014a803a4c0d15ac3580e7f22d1dcc0c1389e325717b98580c9280e562f73358d80583988fe422861493c72509c731ac1907dba109953d)))
(br 107
(br 78
(br 96
(k 7 12 0x168fe8842b3088c2c3b59aa6fcb7158066f15b8ac843190b088b6f4896e2d5f9006df9e2b470848c7fc8b309524b231bd1c1253d7b5600d1dbd6e5f20f103d6f4711858378fe86f1fdbdab7f6fb0defe4883d476f0bbb)
(br 145
(k 5 7 0x9c5a638c82dc7571378e35d524ab34135cb32f12771)
(br 173
(k 6 10 0xe82210122d036f0312f50261534420241e9ade2a1c50403b08e2030911eb8ec23a99b15c4d1f9c4d65ada208bd44238c8806210488f6c030f119)
(br 110
(k 7 11 0x56af11cf80a8d43c7f3e0601faea99b21c15a48ab4a2d5483c187e0520f061f3e16a0c3e534071f40c03ccd4261c47a341c9b2f9023912f34698cf887130179aac95248d17c9f83c1825559b4171)
(k 7 12 0x13e4fde93e0b05b5e56235722c460ff1fe922c7379684e6f08e0c6f9b2f37107e078d3781fb0f9b1060c0b7d06d1fd179b7d8131fd2f51bc7ff9441878830f9f2343e4ec08a388ea53454cf81e282076f4161f2079ac1f2064f83e4b3415729)))))
(br 74
(k 6 11 0x83db0183d3699dc43d07a9e526d33cae38a9062d4a9c49c830743d1198e0c5bb60186b839cc0cf5bc644b106dd1a6f03cdedf6703c1f241bf05f59100dbc3c46f0b1933)
(br 70
(br 96
(br 34
(k 6 11 0x1081842c22680e342fa83e34085c4521e3d6f02a1e07948f6dc9427c41d6f1a05c888d0721230f4e207d987b522d671521e0f9021b34b41bf)
(k 7 10 0x459846f27e863db0fd471180f7107cb7c3d6f091fd02438878c6805df8fd9be6ac0918d1dbc7e4df3381a0182c44090711cddb82a41448bd0b18a5484128fe8423f210d5b08de309166137afc8fe8210303c3d6f0bcf4701a05b38fcedc4291231ff))
(br 81
(k 7 11 0x879f6f80641a6904039f1527dbe830dc6f37d3c466c9f8100edb8d10a433e64197a8234becdd3e06de5f22a67dbe09aab0682621a01206de04aacc64d83cf80e4f4d8237181411f07407710452a23416f81e370d42c2d11a0e4a73036f3d)
(br 87
(k 7 13 0x5fe4119c8f0d7fb2acff71a27d81e2ba09481e05e680b1547a34a59c48cf899c03a7d8a8f83e54cf83e407410d2f30f49e1189f079a27c0c7b4e104540b10868f41f1c059e9341ebfd80e112f3036f00f1f02cf5c4071c5bd3edf038537cab0520d47912f337e1401c7f5363401cf5c43d036fdb)
(k 6 11 0x1fe8bcc37878c2afc3a91b563ac898882530603c9e060587c9c59c13dac3c8220868a4018782c0bbf93d1c59f1c673890667039f15))))
(br 76
(k 7 13 0x6d8689c6f0eaafe707f979b6c54673301f2419b2f51bdb603e51fac0443e482cd1f8a9484f47048feb91e13b78882471f8c88092f309c3feabdc09af9b0a9f8ed8cedcb710eba985e63300f18fd0dee23e736338501f2ce9f1241f3859b1397abf86f1981)
(k 6 10 0x3895cacbcc0f4ac159f20a566e1417980f565623068467e37c287fd0abf8342083e6a75e7e25e806b088c1d3ec7fe6c1789f9367fb851f893ec6f156733)))))
(br 97
(br 96
(br 74
(k 6 8 0x6f01f2026b91024e32a4247f46b6f0b48e14c68afbf17991c8ed8020641d520bcf9c68d6de3f20d64a61d1b7)
(br 18
(k 6 9 0x11a3fea1d1f6a91ac7cc6f2686c5f54ba59302f3624aa4258d2cd847f949a3e8db922db346dc37894c247d1ab69)
(k 7 13 0x1363f242915713ed9e4c0564b07093091ead225e11c129137ed835c78de9225f0ad20f98b4539b37d9c075487a2943e612610754a4a44bedc01025550f6b03125551550e1f243a0a485e178d76f5e34c29273e61f30690fd2107f4071f58d6116e9f30309d2c692b0918f1a2fac88848ecc19da30b2637a476c0483847222287f456610488c86dcb401292293d6ba93f1)))
(br 110
(k 5 7 0x10e736f832d1169a49c552cc0c132a4f42ee6d10441f2d72d4d)
(br 89
(k 5 7 0x2ec47eb9afa239b7d3e5e06f1cde00dcd3e9b273609b1e175db98872d9f15)
(br 145
(br 157
(k 6 8 0x261288c19950d8388e9511823cf0bdcec6e3c46c78858369638119dde883073908e548f1ba16b)
(k 7 14 0x2b0395fd0cf38483a691e6b084c20907950d82f4a82f8d1b071086b22c1d3461358291db491a5e7f10be541cac35c78da4d29be6b37cd60ca7cc788374a1b9bc431237884946f1087e92a1b492d0ae760f8187639876416fa8788b46a0650b59b867eb8b40c36428e01226c6838df9c8b0ac2446638bcc757106376b4d8ddb0ac2f15936348e2331b3))
(br 173
(k 7 12 0x2ec21b303e664853787213e3332560030a8a0baf4ae3297224a9a45a421203edd6a9b73780cc0c98b4851c6b1aca44e16a6c5e199f230dc212388fae15c84b40324da22f573187a1e7c10e5a8a062cce4761ed6002aa9e87410f10b35715c0c0c91d4a1e7c574111cd12d0f915)
(k 7 11 0x2b8ccf8b301d181135364502a8ca783a1d040840cb43e44d00e5a073f264f88cd1012a42783a083e42bd4cfa68179a3eb93e5a06d227a54ae00c020e00c38aaae822a41b2d832bcf801490f989a012d0f929))))))
(br 87
(br 157
(k 7 11 0x4a890d0430641aa92a1b874103b230aace178161caac9999282a2302a4a177e1e5991e4a83094461b3b20ca4f5ac04c48a4134ae925268c48377ea60943c4608292521f1b0941f89711505a68b88bfa32faf05f120d8941326ae1b3e20c0f754553ccf2619e4c8369106931d9e8d8ca542845c822a6711e360b3d2f73)
(br 162
(br 70
(br 173
(k 4 7 0x224426103e42e8f03e684e2121ac3c731723)
(br 103
(k 7 11 0xbd3d181f20fa9681771a38318e5e6538de2238aad1b381755104444d3784d8f2d6708c2326989463f1334f1fd0aaf2230545c11f58cc4417a96b38074121c3e60c5f508facdf1798df0a07cce4fc4cd3edc53d182f3e25f50df3406c3e404179f2900e820bcd0a82020bb89c9781b9fd1)
(br 96
(k 6 10 0x19c3fa2f0fd2346823990916e1fae708584388fe848e31a0587cc2a9be53c17b7716fb39c421084845a30fa918070b611ff3907cc111b83d3fc0b4929)
(br 89
(k 6 11 0x598185aa70b1be5e4626b5c4d6bcc81f6663afcb40b4929036353af5c5a8e35956656601b88aa9f11a8ab32b31bf5ce26396a7a8310b4939)
(k 7 11 0x146130177123104e25b060b4e22f7a05abf62609a1eaf7a35c8c9a9e3fa00f913278f9a9534173980c8c132b969fe883a321c2f3e2518bd4a3d7ab05eabe626a7e8f34bc4103c8e07d997d85f4203e4825e3e604d057e5a1795c1720a3acd3fc3b39d1a360b4929)))))
(br 78
(k 7 12 0x454d38a146bd78c85a85039070b84f3872a7314929d0a5eb44ae33b601d04d609a55074107c8e22e621f01e41010bfc82621f852141701d041f3ce428c24385c279c7c07c8761e7ee0b9c82ee20ba9c2cc524541550e829a714284697991a3fa05d1e8d34049f89681e112b4909aaa105560d7a20e8dbec2f32f51953)
(br 86
(br 58
(k 6 12 0x23f423e7c7c280f90d05e6a31582cce924f80434a417da847117091ba2e463fce0f8071cc247c644d03e4549f61f01f202521bb607cc343211da8172311c2c730385124320da331)
(br 34
(k 6 9 0x1c4cc2d388f87131198e23e0b471ab314f5af0169c4247f9cab312dccd2417f81e3a30a0a93ef6c03e50fce5e62cc531bb633b70d)
(br 26
(br 173
(k 6 10 0x4115692a503e43534399474a2d4903e434ace200273093964d381da487b081e3997ec73391723)
(k 7 11 0x528697981b0a27d9b0a5a1c43e75e05a490ace0191c8523331054a3890454368c05a49bece4c91c46675617f46ab27fd7841a3490b43211c2d259c710161f23e66603607411505e76e9f64a9c4b434e4558f993e1f3851997a20aac54a3a527cce5a9201f34fb5fc28cedc0f927c9a2b4abc82a3e7b607ca54179fa30d29))
(k 7 12 0xc2038680b2ad4a2d15490dc2e1a520920f70f611473e238d59d4247c37c83a50d37d4ace0347c760ba39053e2b465380f90dcd3a968df671461fb49578ad59882397984115a301e34341f19db))))
(k 6 11 0x19812d119a480906d1cbd4661a19e7c59a3387f475c7142924bd254323e63f107ee3f64928c34104349346330f98ffdb9681a3f15b89a952f5d153))))
(br 167
(br 58
(br 110
(k 5 8 0xbd9f17b3e3604aaa060bd60d7b3ee20492b8dd123427a08f42437b85e61e2835e19694d)
(k 7 14 0x66aac5e0b83da4040f03e7c0c09a082681805053fc171350524a4345a49c11b4b6c6c09c3c2583713981872410188f75b6d3f326d1ab1a3b79a057b71ad29a558639a30a499e0318806e3db8d2f3d0d2314f03969492f0848c03078925d6c23e1e8379feadd047b06d1092f28d2f00306d1210d))
(br 42
(br 192
(k 6 12 0x29e786de6c985200ce4127a0bcc3fa09490ca9b48a7a29a1f907153d13440ca9bff8bcda4ac158080c7f52948cd2b04a4ee21b0e306067a0f4a5dbcd0d2f)
(k 7 11 0xdd1ce7a0d7d1f52a6f8583a968ea5efa066212454750dcb0072a4208504219f0829fe3f710524a4712084193210d03fa10e7c9842d239979e800dc4af441927dc5a54c944f1043e2a389e8d2a6c20681a93a31a43fe53850073e291c4f4833a8683895b4a9be882149e87a411a5c52a72002d39e855a928ad24532109))
(br 26
(br 62
(k 7 10 0xabf8e2d208ecc3d713e9785e179e8cd7f40f9a98066b3d32dca3e178d67a335fdaf00fe99b7c9787b072619884538b0723e3d1c54c5f529af4cc243d29d383e3d29849f19799b0a480b47edca823d83108363d750d)
(k 7 14 0x30d197827260c4547a536913e529e841d18e272250f4ac240ad1d38293361492f1327da705c823d0721261334993ab01e86c1866272607c7a2509696f01322c287e5fc2576c3da3830f422919989c9906536921))
(br 18
(k 7 14 0x4a8d06dbe8846a799866750d7f0067a0a96a7bd6db026823d5a9a28a6603426f580b613349256f4178924cc4c7f40d01a9e6b33b706b09336fcd2fa8836d9e839092dc8d8e0f9ad47e4cc5e9063f29219af5fd4a2b57260bd07b7aff35604988aa483fb26298c8d10fed94dffcb71a2dee83310f8622a532f369)
(k 7 12 0x1a2248ccd10bc4cc17899a4a982168a986db95609ee21e238de97f6140f1009b453711be4f5213796d789a688f89a2a045354d25a471069248521415c6d7866923e619b8d58d2db19866750db72f0340d8534a7cc07cbccf4d3ce1bc7e43fbb60f5248717bc682f1388353e71a389145e36e04b7e697d43943dbe9e17b0a3fa26d1213393)))))
(k 7 12 0xd62d0ff87a1a668225545928aa8b46e8eb817995b889e6b331ad06135b8d67fa5afe0f46c4179082f29e02a6f702ebc0cd6ce0580c0b46824df6669e221c4161e14818e67a2602c661f0103eaa4d0d82d0606e8cf8bc986a05a7c061e4f8b8139310524a40905d345a0065fdaf0cabb476c2bb5d4e094d168a8f80f84c45c44d733d69))))
(br 77
(br 157
(k 7 11 0x5083205e7a247f0e089d53192859e86641130194d1501fcd04c785a8a91f425e17af4641cf417d08bb98090e3420e7a0ce4c5e0851a467e67811eaa642caa660fdc1cf45567250f6b)
(br 132
(k 7 13 0xf858a88d330f80822008f8c83e1c8fc0ce73aa8e3e1619c3f233153701266670dcce3e6ad607f311502a1603670857fb723ee4c9369009390fc99f88468182ce6eccdac3c33126662601c64159285868b83e2ec9ccd040ac67c9928234e630b0d0190b09817a8c8386e0dc40c3f86c1c23b4a4c32570b1268e0c47f5262b7f03733d)
(br 110
(k 5 6 0x3e44ce6d220c26d205a070632820cc3e4d14127)
(br 96
(k 7 12 0x6880543f592a309ab37edc61d1931a3561f88e92093fd0fedda408c046f8482ac2230fab05615c681a12069197db83e215b78c03dace63435b6872e7851beda1f6461484b480687cca634a3092dc8e4cfc4232387c5211f6af010a848171f303c02f24b47002161537ebc8c158d39bb)
(br 89
(k 3 5 0xe6c70cad45f5a1)
(br 103
(k 6 11 0x3e48d3f2fa88e09e8c8fac13d187fdd887358021f30613932154605c542f51bf0a2f3d7190544e5207c8ff3802a15a8870f91f0bfc2a521fe16ad40093454d719850c6d727a3312f)
(k 7 12 0x1901c9cd65e01723154718709e701f25607c84802b3230ff2f3680f03c8c120bd061f37f3ae004d7ae1f3098026b0f9817733587f978d6da723584f44a40087e8336a6b49063884d364c3680905a238a9c46345a401858dab49887b31c42471a700c16268885d1cbd449b9c0942019382f3af05cfc17b51cc7d6fd8501d72f3115)))))))
(br 188
(k 7 11 0x428bcdc4ae56337f019171ef38041481a0e4a060fda3c670f0b83e039e8679f17e707b060ab3eda6801b5b399c98253d09c7c6b027073d0fb883e320605c7c04bf3399dd81c41cf49401dad3e1e170761e522b8f807733d4d0c64e0107d40392b88425e9f8aed56b7036b3369)
(br 192
(k 7 11 0x11c678b0ce3792066ec1e8d8320e317f2b2f307a01b3c98033d00d9eec7e40bd4ad6e0f4af5f4406b259fce06b3c2601b3edc987a67a3b4a6835d2c980235a3b486768c98d60083f1fbb347606d642d27e2104040a43c4077f036bbb33)
(br 196
(br 145
(k 6 9 0x2e22e9444c6032e3761062c42d2106418cc9b8934341c0d84e10a260c1dc40c45a686419bb09b06136973)
(br 103
(k 6 10 0x205066301c83520323fefe810072b7fd1044214fd8a41e4c17abf83302088260f265fe016d6224183db8180b0cd0619077117)
(k 7 11 0x80e044f97abf835dfc0c7e0b2bd1135521722f3c3ead204d8f3f00c1e7c098095d04a447e88bb170100cd1344e64d762610823165b8bf3f12ff39188261f82c4421148c41c0dac038195504cc05fe721645cf878bf031db3f05c7cf8b95e130d8456b110367)))
(br 184
(br 96
(k 5 8 0xb706206d2358a40664df98c613cf9324c13696fb00c7a6bbb)
(br 76
(k 7 11 0x370db588121710320c26823d09c0203652cf3e2e00dac6b110feae67af0cf1e27008b97f8d632e7c5c823f8d6171ec087aefbb0f1205777e0586c027f104c23d61044f6e4e94013581ea7f8d8edf42217b7)
(k 7 12 0x7a3233c9906d207b460ab38ce3233bf883d649d8ce3e1ec5f583d1705d7e260547f59f6e4c05c132ff05c3fa5ea622a04dccf5a5345fd17987a1d85c3fc3dc92fe803192f3bb2b07a154500c01a6a7c5403456705c56008cea53fb02e2f50fdabc9bb1f9)))
(k 7 11 0x1f76c2f7e79301a7107c3c33cf8bc9e5a68db810039600c03b6432614b36ec7e4e707b9760e5fc47fdb60fefb79f74392eca4033d7d15e69a3758b33936c6c2903cf06ca3037d210e72f57f36c176d97a8323ff260717fb2ff0381cb004ff60c804037da33f80ba569312d))))))))))
(br 76
(br 92
(br 96
(br 74
(br 119
(k 6 12 0x618f804a1792f21f345d781605c9b7b888168f110b5edfa934f07a1eaffc590d8609070165e207a1c0f0b4517c0f0b8513)
(br 111
(k 7 11 0x3e70a2f1ef0475f1b08e368f179af01d8721cfec25078a648b0b11ef07ee4d3c5f197266fd511c13224983e404c9af9b8b8be3bc3c5048b4332c4125c337c1c8be7b82f88d7a6e4c241c0baa89e2db07a95e1705f787cc440f985e21eadb11452640f91704a7e030b8513)
(k 7 11 0x408bc437d2c0d8b114f009590f1071143613a18bf788e106bd3206878a582c57a3dc3fc1ea87262148a1608a1e296228588807f4dee1e2b2432f112e15544c930d90c09e4a6e167a1861fe6f727878a08161551e4455370f9c7)))
(br 66
(br 119
(k 7 11 0x43637018aa071582b251bd1d861611c3c0c0384856ad19e168e15849082bad00d1dbdffde40f710c14030b2bc9e11c0c4c0f9e701f2160381bc878f981e83c3d4f31300cc43700d7e4860961838fd85f5430dc2c36032f11bf41fd9302c0626d316498dadee00c171f6871345)
(br 111
(k 7 12 0x3b059040b15a2d7c5f0c5d621372443f42ac497c82de8e06f9e178637d26528907c9221eaad1864f7071f50e45f207c908180fd912241cac242a82de44e22de44e5200b11219300db57c0b12636be416f02c171544c3e461c99b57c826e1b86c1e2ff37fbc61b7f83d04c322a2c3ea30d3f556030f5cf70725)
(br 117
(k 7 14 0x7c96615aa8789da1f5568ac2b1aa7b97c8aa91990ac84245507983e51c8917d62c7e2fa83928871b57c945f471b0934f9668261e03e513aa1fa49b7a380e098e403e73c84578ef203a29be963286f27164a1612d9c49af84ee105cdc1c5f503e4840f12b4b2500e1e237fb5b65f2038b8aa0fad98270f107afb02e1e20f9210943)
(k 5 7 0xd00c4f6c4e018782b2561839861551c5525370f9))))
(br 98
(k 6 11 0x19fa15f5fe579aa1407bc0907fc9425048fa8af050de22035a2085fed6096221ba3827885e186e8f9fa4a0381e0325a7ba442404bcc0d52c4b430500f7e0bfc459c2ff4f01ab93)
(k 7 11 0x3e64281c2e03de008d4178809ff461b7e8bc4d43d423809ff42187c80cd76c6b851303e45e8c494c33f07cbc807cc28ff456626e03c711c65558697b32a0a588a160dded0c172459ec32187c9071c470380c44928268e16188275a09436b05c1884e4405b84df3c416f47122070df3c2f0c5f1ca3f60385d3c4ae961202dff409a5430193))))
(br 145
(k 7 11 0x1f803a0a88d229094dc0f8e060940c26c1c1a0381e38bbc72c93a8813590d20f8e2f050b18e4a0d01899056b1b0c30fe5025790719214072f30eec24c1c34d62c893070d22566419db5f0a788450b538930d0341c596b253730c52b31b4590d21494560e120a24c5604d64564e0e009072737034195)
(br 89
(br 111
(k 7 11 0x8720ecc778f990726aa43a88b9261262e0a4581b214592a9c0f05e1afacca8ef22c282f32890e1798660cdd5fde379bf41711c5fc3eb37586622326b20dfb2620e17bc5c42f7d7b4c081bf5bd64c61c888751372f569144049df3e322372f30a21637c35975)
(k 7 11 0x43a8887910f90169e0309e9b03510ef391922afb7b7c63ac4b326116172629d657c49af8bca83bce5657c6c35e4d0240a29273623eecc8fb4fb1bac948df2ff789baf0beb339637930b12c5975554305))
(br 103
(br 66
(br 93
(k 2 3 0x1acbe75)
(br 99
(k 5 7 0x871b81c1710d453c40d87c86f71b516fd107446fd06c37434a87886e060365ea1e2038bef)
(k 7 12 0x3dc1b9104fb37a8bca9de8733d4e05f1c94dc6c6d47d906a74fb05f8420af893ec241f20ea56fa259282e126e860a07ca5407ce38538d80f1dffde403a09450ea507ca55bd402e3a562c0583e40adf6fd759b3bc43a79de2ea25785c3e477afca86e03093dd1b1950413e7c47fb26d18fd790de4a1b20b7a807dd05dbd869702024bcc0bc37501)))
(br 54
(k 5 8 0x7ca24946ca71281817cb45817cbe1432bc4be500c0e1745931262e5f95)
(br 48
(k 6 11 0x3bcdea779df7a77a7dd9de68b7a8da6f5053f8046be44be2f838081f20b77ca06fd689b5e63f420e690c0a956f5bb17cd826070b82f2a2f45)
(k 7 13 0x3940e0bd6c9823ab5e4411f59b08ef248d69863ebcbae0b85fe4e0b84a37bc7ebc926d16f59b003eb01f9e4c1ffcb7649b5c0b80c0b782e071b85e207ca789bf66c4107cf282e2081b8da883e482f3364880a91ad4af2891030ba2c98820f909c1f230c1c145c21cdd529e028baf9a2404d441b0f90ba3c8dd80327007ca45936f2f5))))
(br 173
(k 7 12 0x16022717d5059af0f96b0ddc303e51eec3fc174383a418fb05ebc0f97b0050e1b10c5c9fbc074d9ec10c5cde5ea1bb48f2239bac8081602d0c3e5ae4cda438f72a16745260231c556190c126e021f263904879b01c9c0310e6eea5289c1c0544078380c8183c1c04ded61e2538028e04403795ed78d69f9205c1f3ba10a3feb50c35e1965a200814c3419395db)
(br 156
(k 7 10 0x5537036aa1f207776022e17a8bc0dcac42faad1ec3fe3109597501349af9d82f661be5e204bdacba8090707c97d52c0635a5eb62048095d97983d57e55ab316fe1770a09d2c8ab3de06e4209599317d437596d81)
(br 161
(k 7 11 0x4f3585a1c3e42e0cab203ddd79d45380e5e24e2e9e2359a40f911c96ec3fc0b808377d18efaddcb44d38424122dacbe87250de2a8aa2f8e022c8445ed68f2613d5e16551ceaa2e13d544f81411142247cdf596aa228b93827278f9af516bfde106b2874114eb2815f6d)
(br 171
(k 7 14 0x55253724d7c27172bc4f0f90112aa3c9832bd045e43cc7e11f9d7a4a2e24c3c2577965262f2a08e31c3692cba8852c95ed3de2cc9c0809623961562258d5fc4d265e3488ebd45c987e2608a1c13c443d0f261f21765)
(br 111
(k 7 11 0x30c3c5502586762e2ee15b60857fcdedd590ec5d89aa8bb550f90453f3b0841c239c8c5545f1c1a70caa165141fbc690fcdeb327024a1de1544b8e26761f201e057d52c078aca041f862aa59a38be381fe39bd5b6810aa1e23f59176f2b)
(k 6 10 0x1103aa8bd22407371f307992c380ed3c46e4a114bc2a92ac898122c92c9b58783759499b4830448a5925a943af82bcdfbd7c2caf95422e1c39284e1549fbc0bc4dea450f159132b17))))))))))
(br 132
(br 94
(br 89
(br 151
(k 7 11 0x1242d1e4da29e4d92c4c0d4c4352b9ede6bc3f1a83326d14f0b33626421a8bef24db453c6c3467c9340815395979af0d6f2d14f1f064689888e894aac937769a344641ac492a3e3e62256535e4964511)
(k 6 12 0x93248fc3c07e6c1a2e5a86b7f71f3e17ad154b7e8264f650f26c49de8bcf9ec4d8b8685826099086c22a90151bbd12c4c190d175506c0d928a40d90c98597a453f5f))
(br 78
(br 184
(k 7 12 0x1e6250c47fa9a0f42e0f1310b07fc4d07c547a0f9a9887bd933030747190809f29a98818821f13413794d40cc418819e8cf6419bfd9643fe7fa1ea384d41fc988af5ebd99858293f9268fd684d25d782aae0ac08663d1e400c7cc47b1ff40d785c56f44d134c449b88284d033d131fd)
(k 7 15 0xe7c540b050f503fcf5a2883c2e0e42ee220c7cc0c388b837af288fc0c65291ac76e51fbd09d14540985dc445418d829b201bd8d65f57330075a7a421e8036b3301c8a87a87866063d0f761))
(br 177
(k 7 12 0x7383dd720b8de622fa0ec2e0bef8d720fce0a40df72ce3379ae48402e0a4086bee580ba2be959c622be90a18f204d24e1e3014844503c4543dc3c2b3d6100c793f1e42c0d95948575f08a29188183daccca904403a2b59040c2e1a02c36d6172081d2b114bee42be0a4a015ac1a105f48fcb2706c17bd09d360c358197c640781f3e2d6174547)
(br 67
(br 210
(k 6 11 0xc22503c7abb4a95d562a8e958059f35976ad47308be0f89cd61e2358e958d8563b0ac7d0c5102e1a059f4b)
(br 254
(k 6 11 0x4f80e820c226110f06c23520fd7c5c1405b7ebbc47d69a21ee1e22084443070af3e2e2a3e011256591e4ea40588832453f170d056d65f209980e7b3d)
(k 7 12 0x70da09a212c16260a038ae0d8f9bc9149a2a0ac36d65f330f044624fc483e1b47a902a0586cf926be2e039ecf4218386c0b0d62a3e06daccc06c1643263082c4c143c0707c41258907c151b47a90510d15c567c0ad5a4d7c5c073d3fb)))
(br 45
(br 210
(k 6 10 0x1e3d1060a01868cd542ff29a813554b00c09888e22eaa358220637122a8797d1b218634e1eb0d981eab019723310416240195a19960f43dc3cd840b8682641052ec768f3da707)
(k 6 11 0x5497f88b6e05d7a45b717f8170840cfc5487952a25f0b3103f179f06d7c0741291517cbdd92b806328d11532dfd9fdc3daccc20898ef0745007174d01b930745830503441033d))
(br 74
(k 4 4 0x358260a2f99827033d)
(k 7 13 0x2611eb989ad00788ac1b4534d6565e63bda22ae508f063200ebde49641bbd1614559e57a2a0629a2ba25e944273600c34ef85457fb15c2f95e8998261145c9f030d00c3bc7c0c2e4f83a283e514fde8a830b88191e15b0839e97a8a7128c2060ba1e783e00d2e26b41c9e4974e6195022175512b5a59be8d8a20b989f4860e0444b0703612b1ff)))))))
(br 96
(br 184
(br 74
(k 6 7 0xf42e05efc170f1016d6078e0f5e4031101671c917930c206bf2fcbf4f5af10b7e3081a49b61fd00b059b859313)
(br 66
(k 7 12 0xfeb393c1dbc92d220b30898d64592c3c479bf05ee216aa45e496061285712245e496069eb5e05c04d635b64ce65c7195b457b38ce3e64502e2c543ec08ae242b581909b3160b9ec260044f64033cc0d689fa27e9fc87a8d22f10f6e220809ae3f42080a580f1301e263f62f18b1fd9309e4b228b8f445030d)
(br 98
(k 6 9 0x30b5cf02d3cc0e1435b6d58356d003adaff3fd9fe8058643dc0b31cf85691e4964501f0b114dc0cbf0987b582603b205dfece32fc803923fa0f455b59c40c873c3cb580c7a41ad93)
(k 7 10 0xb835af09818ce5788ace22171ecda4127e84100d693f76c00978d589c982281b58f607cc9a01a7ad79244c098783704dfd4ec1318f281b5b48410100c82f602b5eab71208989e1b8989e130f6b93d9))))
(br 196
(br 170
(k 6 11 0x19a3771058391123edaa523604da422370d822671b858aae20e42d7c3c0f1ed55041c8f66ee20b3d)
(br 182
(br 66
(k 6 12 0x155404f953fc170fb0b00c3d9af3c56028080c1c035503c7a1e87d8650fd05cfdcfc170d0b792581e1c43cfc3f1b45)
(br 98
(k 6 8 0x360fe3dc4072a8260a2e05af4f21fa28161fbc915c40c0b5e8060b3457a7e5579006560b9fa2af88a053d)
(k 7 10 0x16114e207120379a38c78be174a02c0cb9170113f43fa22e79bec8050d04cbc40b5299e6c0feb3a7887f2e307ae89f88653f00cc40f5006d6ffa5e84e1467214aa07131fd2f4da2a899fe8451536db9f880f50f016d6063d016ae13390142a81879ad0f6b3bd969)))
(br 178
(k 6 8 0xd0dc1b260589856158595aaae2058dc362288a7e1f8886dc40c0b1ce0ee27a24c2b8139c996ffbb0703c4552f91b41)
(k 7 13 0x3240bad2b6040a8fd8d107451f885505c2cec791b38447f0b887a5f90fd0707b453f3442dc29e62489e67e0085d6dd8791b03f4bf27608f453c8387e37b200a8a7e0d85c2dfed3cc089b8041d819f82e16621dd6c082f70145c1e47a798370517b83f9c1c0145f9c68879887b070ba28e2967e07879036faa7880165170b592b))))
(br 156
(k 7 11 0x41056350fb5926e206155042f705f2c281cb204ac7121030c4bb2b0bf27962e1fa2ec0c3fd6c8dfec993cb03ea175905f24aee43881801030440b1793cb00b9fa292d64088197c2f76568bad)
(br 200
(br 170
(k 5 9 0x17c05a485249cf0bdc3f48f2587a167f24d7903ea1e3d130be1e5931)
(br 186
(k 7 11 0xa51f882604c3dac20a7854260206d3c435878f694488180ec80f0b225550a018226a08aa87d8344f4ff93ccfdfee0473c29121f615435e4031a86c67889fa288296b2208f42e00d9e2217ef0be2fa213bb)
(br 182
(k 7 11 0x790d92e94098b808012a879e3037102c3cf181b5839113daf9f88456702c6a9b55898ff8156710a1635132f4267fa0fe4fedc1fb585c7a04f9476be2fc818ff87a0997e40c2fab84ce46b1885c35132fc9decb485f0fdac3c45388323f38b484e020bc404ff46b5f9031ec089e2f880d3fc1f607a7ff3f06858891f858356b03e379026068a4b59)
(k 5 8 0x5f1daaa1542c1411411e8d5148c40b6abb53c7c290e33ee9ee4d110389))))
(k 7 15 0x15844d14f03f55710164205e5857d903cd7222071501c59b9d124c4dac3c3f172222905e21fb5f87fc1fbd99307e026781cb0390f1abcaf4cd0e4d4130f545212041c87e8f3c6b256d60363c04f664c6781cb07cac088feccef24521710300ccb0da0e372b550daaa0a1a49c05040383cc1103713d)))))
(br 98
(br 89
(br 185
(k 6 10 0x98341b0c9157c0540c6400c0d0b931922b7b80626d603e17f93d1c1aa25f09e16e2062e554250b1701)
(k 7 11 0x2887e45b10a28f6a5793c641a9ac0cae1e3d0ab460abc8027d4f02a0b25818f44d840327c021ee6fd15406320543dc32f200433266d4f1b0340b030320605432060d06405e6bc9f4f1f025010b0351e06cdd7c5f80aca020d0b0f707c1a06cdd7dbf4054862acc494041a16068d42101551917))
(br 103
(k 6 11 0x43064bfc273f10441917f8117128a7818088ca78b8080ad1965941542a8c64050cd491e7b4a10ca307b8084fa3278310c189291c039f172c28174f900ce5522f700e7c5cab2a31937)
(br 145
(k 5 6 0x586c1a85bd8361fb09c4401c647e441695103)
(br 75
(br 173
(k 5 9 0x10dc0dcf46018fed4a3705c05e4641b27c9fa7036d05c360dec40e9f0345)
(br 187
(k 6 13 0x1ec2329081e31f62fbea88e820ba3ec43d5a507406de40e179f082860a12a88fc89f17a5af13543546c873e2ea90180e827f635944dc41083066517f8111f51d0301)
(k 7 11 0xf20e5525171942c6d578472511dbf445110948fbef2620816be322f904fc6c59a09722e863582d52218321fd17f8a319a50e808b837094fdac1fbca887e513b00237250669c1c23a884a3ea45110331)))
(k 7 12 0x440c4f0bf38079f05c052c644f83c1c2e8a0538090c5d521f70620aa4058257f73b28d54045c641b1ede57a11c6c0243a31055220c045c6417c47642e1bf67cf60e8a2089e070f007af27808bb2c982a92b890c0f28e0c016928cd202caa2eca9eb5e0780759b882c862f2626218355f1b6d05)))))
(br 184
(k 6 12 0x353cce03d45dae04cd5bd404c3d4743e87a67a319cca5ff5e1e89818ff81d00c4c547bb2d2001171ff037660c1d4f07bb2008ff89c9801937789c011317c3d0345bb)
(k 7 10 0xce0fcb0060ff5c90809b3818f43dda4130687b160683c7b97262fcb8c3ddd0f43dc490147ade657764587a8b7f300c1ea3f903f21eb122294445148357c7b17260368a0a3d0262e08b38f6240f338f62eec0d8a8043103f05bc8b80f3c050f5216925)))))
(br 162
(br 108
(br 117
(k 7 10 0x8c5e36158d44c1953c6c1a1612c4d540d86c38370881e676162aaec56121d86c0d0f21e602168e1fb97e7607c3cc2c070d231703b474a95807c304d1c2c1d3687981150cc3a8e3607d952322fdb4277606978170102e9e661b93235f0204fdc328e23151b9f)
(br 127
(k 6 10 0x5c8c3a119380a5479036f24e4504da4139306a0b034f8bd2f4180c09488a0d8788361f23f2e41e20f91fdd80b0091c986847bb024bb239333)
(br 123
(k 6 11 0x2cc3c2302b94846dd1f3f70f0dcd84603702323e291d1521c695dcd85e815da7b38152f00d9a0bdcdd81785d1c6e4c2a4bfcbcef1bfee6ec003368e3619934f0d)
(br 133
(k 7 11 0x9c98871489b48bd0181153384611ee88400ebcf21a1e4373457868ae2a33010b01f2f7478480b0d518702c93291999c0cc4c042586ab3624ccc8f0d0bb013333aa82584b1e3e1cbb24c04ce1786e19930d034f)
(k 6 9 0x271d1ae063a978261d4d04e4e6c54550061cd10fc2135b9016c27206ce153120061ca41c97b8197806cd5cdd8bb2ff10646008f30e8e372609cbc6701b872901cd979803096ff4f0d)))))
(br 96
(br 164
(k 7 12 0x568c14c7bc939c40a61c242381b8a6823b900e2a112903eab209dd82b03e63f5e497aa258da3e6bd1fb17c470487c88a79267104511930f99b023262fdd8e808594f2044c452781c990fd1409e15ff0b226dfe3f63851c5f091106aa6ef1d05)
(k 7 13 0x1e4625b880e088e512aa3a8c94fcdd8ad14229daff8133768a7ff92221d23258281fb8983926036dc1393d905eec3e42fc3ccbf2fcfc6261cb103714d12cb92300c054b5f921c1e6392246a075a3387425aca787a81a24b481b02560ca9fde248982f88b3abc5f9b93bb01))
(br 104
(br 188
(k 7 12 0x143eca2d20e43cc52035680d008295ac853351c455be0526c043380f9b159f26c04338082ac8019dd68ac029d87c03310936e1466f654f3d34bcc64ab42f312f51c49a268feab5a40048cc918a6e7ab5670c0300eb4478abbc621c4547ca656df1ecb929a8862539f4db10350648e6c1a8188d3e7c4380f319f9b4d0260f4383817874d05a3)
(br 168
(k 6 10 0x1d920682e0a069667d920b9ca681443ce1c72ce0653c5197912b3361a5ba98174d0fcadb70c64da409c39345f460a160015f1690509917013923)
(k 7 12 0x31082780a7c0cc418cd82287d8586c140540cbd56e02b4805ef1360a2ab20c67c9e0d82c1b93538110b0f305a3cf03ad2188ad643100bde028aac9798319f164329e0e624168f8c034bd4a76e0340a5eb2619dec0d994341b679f0262e0ab38e8e6382ca7809c8df4f802ca2f13d8225b8fda7ac868d50acfa98d20a98e224f8dac8112fa30523)))
(br 98
(br 188
(k 7 11 0x47d4805170701aaa5392c8a0e068d48a0694e3e7c0161c0d5589410b20a0d2771029178f2089d5c519e49658dc84b233114cf9624e0624c34ce499bc44b27e97982852bcaf4540c8699d3c151d15592039192c16140a8e92619056901)
(br 164
(k 7 11 0x10541527530043433cf82a4e0a8ceb2690129214270a948343ef60c81fa307ec49c0fd86826ce0bc34130cb3c280a78ce1b07c040a99e7ec44f87c549f6729b48e80d1b033de72898069491f3c3ea2a0208dbcc8e653881a37461942c36098275e191f80b483f6374ac4622016021f20f1155905)
(br 204
(k 7 13 0x4b12e2403553a321e3002152cc746f9c56c3816b31b2b4700e2080554e43913c1115f26d20a02160383a274f8ba5e187b0702d3ece1a4320234e1d690fb05298be59cf8a80587d9ca7cdf45673fb02c3e4058a834324998601c3c291b79155f0653c191d19c070508a3f6228882e2abeb208864191d690123)
(br 168
(k 5 9 0x73909c4f0102e0223a2514038bfd4a8b4623b4828581f5c90020a398923)
(k 7 12 0x139172421d988182c05008f3c6718ada45309d3c0469c2c360b461c43b0300a76210b0160a37c60c59c010d29831538582e7c2a3805b8c04e413c04bcc3ad3c0615461a01d054c2245564112f22ab25e6001153975888be208f5cc80b2f8cc80e5eebfe1dbb59a75ccf1c280e3b57c53dc2fe3a30523)))))
(br 110
(br 74
(k 7 14 0x2fac290affe14effabf16c979b6d346390444329f8c485ff7e1bb1c20ee8881d186827d8bc4440c4c3b36194096ff00cca6755134ce65110d00a4b26c28e8c807fbee38de2c7104414dc3db05ca24100d3c035f37f86a41550ca132f111a327)
(br 50
(br 91
(k 5 8 0x54bcc03c9b032320dfedf71c0aeeb4826138653c00c35bd4d21fb9ba3)
(k 7 11 0x2fc1fb57a0c0e8c9e00c254e024bcee471cd4d31c3f65e98ef2aa0f206aa111f327962416d5713c28a68889aaa1bc5a40d92c7cec5b420aa8374d0dafd82a77064e00df42215da44d17d3e146407cde8092b4b0313b20876a2069b063a1378e277fd1a49ba328ebc7cc0513a782084985a401a1d044b1fb87c94ee2136226147214253d6bc1a3f4d13))
(br 34
(br 78
(k 6 9 0x166de69aadc309c8c0de6629b8613a7c8f744f9193e42c21baf44179195c42081918111fbc380d34652b84e8c03ad09)
(k 7 12 0x11bee381d2f31971c268e8a54d4189c282305a315107464e01a1589c326f1c32a681d02435366cbcc4f924a21048c230905ff1f77e0fdf0e2423030d9b187060f9a3d7f364f476e07c806fa211f4c7953101f2171503911417d022dd4d89b884ead95c309c13ab84e06fa1049e548c26d06546fcd9be4e0604c542086cd81a0ff074237e8f274d09db))
(k 7 12 0x26c0c2f1950acbcc050442e01afc9c2f13286e2f13281afc366e8c270bf64e1d2f1b128c2711e9f832f1b10323b0a1ea0b8bc45605d5c05137119c6e33d390e2147f871cdd1f5b851c0cdf02825a39a93ee8270282682472a4f89c13d784c132b25ab8419384d0654276c328282e659f023361d09a08a3aff07f9860493c4d42b7e8f2769))))
(k 7 11 0x5386c28d7290693af887098aa0892c304c5cff66180697ae18aed82fa2f782f878a28a80788ab94bd457915ca154ff03b3f1090ff8c5247cc4e14af6b8be8a0b8683f60f15399465d91975c3f0553917a72f513a305))))))
(br 182
(br 98
(br 97
(k 7 12 0x231fd364229181323b99f355e783fb9e61596a0619c06f437c14655a2b4b0efcf051ea28031f35e96a298c805430092a58fe803570a02b6a43d902b6a431f90268f101852d6ada417d50c360a779de0a67007b245159fb1)
(br 107
(k 7 14 0xb143198b18fd479393e09116140f904998862187d8fc9f014159f6904ac88b0a1a41f20d2a8fc941266de219d5814d284b536907ca18f213635a218148280d16140730824cc33ab0e23d270280a451f95588b0a0549c07ca182ac814d780e4a09d955a14cdbc73c8512c09d7883e46ec20933043590521514df336f10ceac148226a14a2b09662943014039f09b12b)
(br 127
(br 12
(k 7 10 0x670020a005659c07e958024a1584998f981200801e30499cfdd1809330ccbfc33350cc546701bd00e7ff330a8710500e7ce4b501c12671e00f2b25d13380bc81201be80a2b5395a164a0bea67b2170fb1c406013f45)
(k 7 11 0xce0245855a8c215849980592824cc059893e14dea0181a8c99cbe453199ccfdd18662ff1a8662a01bd0073ff99855fd4031f48e19ad4942ce4335ac7815193380bc8fe85180b384a30e686111bc83824d10133ab))
(br 157
(k 5 10 0x4604a9cf93e9e0689f7128cfc6240ccf812d642ad4666ec496a33299f3012d763263f05)
(br 12
(k 7 14 0x9033e3a302f3d84a707ca187167368179e05d69280f96112e9c011fb185640a73d84fe40f92b29c1f2861b8377a791b40f12b0fe6b52c9419aa99412c483c5fe4430593e47eebee3f99ccb4a9eb5e42946856f5196bc3d890ca450102f0a5f743a71143c42ab587c87d8a36510b4eda1a001597d231ac330f91eb080700bc92c1345253f)
(br 22
(k 6 9 0x4b229be0f943184550937c1f2876201c8c3ff4304984bd3c8314304a2e7c28520f91b37a15a5b08d60703e55424ccd937a8da3fa078099307d948fc1db584c3e73c3f2bb5)
(k 7 10 0x3506e3e63f01389fc710d90db40d9c8d66a3a92d0c176f80b3802df07c93e155f70d71f6157f91be866f8242e034a32025641f9583604d68d6573ee1ba9c12fea8a0ca46fa0dee899a3374ad84127227dc46b1b3514fbe0f943b1)))))))
(br 110
(br 58
(k 6 9 0x8b7115218986fd8a18e82801b4b699c1a659f012ab4310c269b6f123c8f137c66ade20ea1b491e02a1d8855c181336be05a327)
(br 34
(br 62
(k 7 12 0x270270d6f1dd04e2a35005656f1dd690077d1fc9181a0e92aff64e4b8e328473746328963f61b92cbc4cf17dc64f7679fc807e36ff0fb1c67f26ff3f11e9ee63f180b2901ce73d24c2039bcc1f6490933)
(k 7 13 0x6389c5f332143dd793c051fb15ecf0a66de217886fb399c28fe805d28de6c9b8519400df4dc133746639d4968533d91bf36330240d43270cc1d4183eca24f563384e26289be1b36de3b61fc44f97882f1f3cc70f65faf0743ec275143ad5180d416bc0f9d7cdaac5793eda173c21a3fd0abfd19765ec275fad023292befc073746de21384f361d0363e62f1051fd69))
(br 50
(k 7 11 0x26c1ea23c9ebd95212e15fc06c54875e21d40c266ccb3edf0378334bd8740650da4f223c3e406bf086aa118f33cd1af9389f61947ec3b7a21d188519994851371793a86539024d4df434b05)
(br 178
(k 6 10 0x9f25ab19dbc4333d8df391d8ff1fc80b461624e337b31c74dd0cc3fa4a0a1ea026c4026b40695790246f82eea5c295609337f04ea704d880b4633b7)
(br 258
(k 6 8 0x139189f1c8790bc7237d2e4397d11e4e225c8e51e46c20e5f4130ef18cf5a259f4b1e37f01de34b69430d43954815e412e14d2db051309)
(k 7 11 0x254714abc8df0e8ca5c28c3622581f25e207ca7cd569f60fc83e6c44f82956bf460771c07c898df4b1d050964a670a1ea099beffa1f30747e41f93fb067567fd0fcb383e76c2701f24a0e9f6b52b8e30d880561a30d40f92f10fd8c70aafba6c94cedca328c3f20f9b1214852b04c4e19c2d684f46de24fb7c1f9271fd69))))))
(br 94
(br 66
(br 117
(k 7 13 0x61af1a9988a37d9c6b37bf10269e22f9c87c87a87e22d5445072507ec22a4ca2799bc80e8a4a1632918ea0b97a88a07cbab78a1e781b8309866278d817a743a508c4add6912c172fc98874e3f670a78ff4309ad0cc4537d2c940d2904daa390487c8967e5604cdc120ec3c4393f1e51726d606e46090f9bca2c8a7a5f95)
(k 6 11 0x4180656950374304e7a562c8a7502c5127054cf3ef603dac0664e941210dd48a2b3f5207c854ce335f))
(br 42
(k 7 14 0x1ec2a3d8684b131ecfe71fa1fb0508edd0150c0525cf10d0b5bd603f4ac3fc63b8856377210f7401ce584dd23a7aa5412c1cebc6dd67ab50fac4323ab407c9e53c052183ee87f86e9481d2a362bb95f300287d85f1ad54e638b53f31c2d9c9f638a8c771052502a0f9fd83e17679f2a42e0a866247f9bfc62b90030f5094f531c072a1c96ac7055c8bfe2578d3d4956ff312589)
(br 50
(k 7 11 0x4326c8ade2ab08d9eb9043cf07a8ad587f40d5497c430d82b78da80ab50c73c988a8f6ac35aa4f610cc57c5475549ecf41b056f1693acdf0303fa0a960f60da26f1458513dbe7101f24b8e08612f60262c854b4f0533)
(br 178
(k 5 10 0x21427c6c22c2818cc740f99941f2ce0a1984b0af61ea026c47f717fcfe412661fdc94130b5a95)
(br 194
(k 6 9 0x96452f4cc25a7e1466b51fd01466b531c7e405d0c06ce0289c2b7881dc71983a5fb5ab08c1743b1)
(br 258
(k 7 12 0x67bf54a89fb15ab1ef40145584395481425e41edbc6fd52a23c589566b0a9de4962cc3af6571444306e3b3b7b96a574a8fe88836a75a8245f37ec5568642c18beae2e6383b6ab131cff421d8d580a01425e4054b8513)
(k 7 10 0xab0050f90f7de6fd1f96f16901f2f65705f0f912c743d556ce66046f60a8e835f7854740747915ecad846f8e8261f207c9f4ac09a5d6a1d88f604dbc6fd4c79518f2af2257bd6233b78a288310c4c1483098e813437b4b85)))))))
(br 104
(k 7 11 0x24147b08a2b3f6258a8c0f904999f8816a35380b6a0ae073eb507f8480a0ff00a1f2a931432f508c8607cc031fd157d0540291da85613720ff1ec02660280a4619e7d0c038ed533e127e200b6a8e1583fc7e2120e952ce4f8aa197ab4826f246c1438c6c151c1ec567c01052303e4a99f03e4150c21856a40205c040f943050959)
(br 96
(br 66
(br 188
(k 6 10 0x3d9ac021262ece1de3fad98528c65b70d295b3269e2581c17ba5aa83fab12253d6bc5fb6cac425a2c6b4a0fdd78fec98da3b0d1305)
(br 164
(k 5 8 0x9143395e4fd1015f3d8af6728c656d77a78963fd6c84b29af068e50f3f1305)
(k 7 14 0x110a9e068160f13f13051368505016b4052b1ff0eb015f15e88078b258f6d24497887b178bc80a7100c580e8a448ff81e35e1f600e2c0daf8083d4f3d8030f58b22838f6961a2288a1e01259fdb88b5f116cd25d7abdd58025503c02164d9529e0e3384dbeffe26c0471008999e2c1c8722667054b1fd1ecbe01ea1fd258b228380f9054b43)))
(br 78
(k 7 14 0x3383fc7fa21d882fabdf87cc1f2de21acfcc36e2fbfe807613500ace1323c5bc614028f622236108d0c050d4ae2e13098f70147b42b78ac4c43dd787baf852bec4b13fd1bece0d4144c7f4228a9b6dcfc45f0164a0ea19883a461b57d5c0fc058e851a828984b5ed795f6e63d58dfaf5897b5686097bd9)
(br 34
(k 6 13 0x17aa356ac44d9195c854f13c50ace3fa17c04178d78280b5f107eae41fc87af181ea9ee0bc66c8b9e17c040b7f607f87f67c6dc9403d7c111d01610cf430509)
(k 7 11 0x7c81f3468608abee9ba51159c9404474be02c201b5a863385c3513098f701f203147364600d6a1894c45587f4941d12c1426243fea3e40556019150a860933e43febfd47cac4b5ab0f50b5138513e30b7a14b6a268a22dbaaf3c09c592cda1be9e021a851fdd9))))
(k 7 12 0x4503cd93e0f11d1360bfe8c7fccfd95f0d086269504e8c4f0248627ae08a1b23219d70b9fb20a1b2471315ab01d83098a8260a09a575db3620e9141e21b3068a0baf49eca11c0486260a02eca45052f9a26ca791707361a5ea2f9163a076f45f79310159b27c755c7c41b287e1f97a87f4ca260a07e4650f507e47f44f9897a83fa5cb6e3dc9f31d71d6769))))))
(br 202
(br 42
(br 104
(k 7 13 0xdf9c0731038de79c620a14d485802a91460b9e0f415538f66014c7795f35c801a7a8ed0eaa626e06c149fa9b54715a1feeb4581fe5613e0e06a931430021d073d90e0b83e404860a01874430507f8018395dc94603daf3ec94603da80a1fe01536e4fc44317b962434d009536a5487a80a02a7ba4e8c01a19520739cf3109)
(br 108
(br 117
(k 7 11 0x3f3b07b9ebb070df39771604c5fe7217a161b2f450bea2603e44cbc1369016102ff0d099c9268a22b29261f902e45af989dd82e5e020d68bde00c98da38135517f80e8a0b9761fd9072aa0731010904c831ff107de3f20348bde64899781f37a8277a4545dc883d904d8597d776648c4128b9343)
(k 6 10 0xf45113914093d0f43413424f4741cbb012dee47024863f12dd87883e431458264d7c048967c09037930b519b01326be359e83f6b67a9))
(br 94
(br 194
(k 7 12 0x880e2e20ab40df3f1d3cc3db1c820687161d81c0b47980e0785a282d38089baaa2c014540585cf71b1c2c3700a1f616fa8e09d2c8b03a682583ee8067b5497c4ddd27ba7995206efe206019e8341d3d43d410555bb0b2a0dc0c01d3614e47f143cf09)
(br 50
(k 6 9 0xb87038290c01c179c8716471ec2722d047b1f1510613710d8280561049eb485f50282af61e20481e0482f397621bd97c3fc61eb4509509054b85)
(k 7 12 0x15a014241feb92b1040a8bcf8e21b05690d65f0386717178a85f268a0360f949aff781643131f32585fe4fd1787f5a201d14567e14952187a0961dc52a43051f4860297e486568b0704a8f538e2387d431f4c2566ea3bf88e10b1b83fba42b09161f308055eaa80aa9797d47e715a2b0bea26014a41e2d0cc247b95f3)))
(k 6 11 0x39ce31c60b474e03801bf88387f139a739f64548298d182a90e3e3f6a956807450ff058504eaa09cf4271507b10900407b898280ad9a301fe8a2706efe20f741b161))))
(br 72
(br 58
(k 6 9 0x5013e3418b104390e4f6bc1ca0a790a1530882158b1304e06139588f2795d90ae134113988485621a4d8443498869326dc843933109b5)
(br 50
(k 6 11 0xd6663092a120257ddd4610499c9856028498412c141caa17c3fc01a2dcb0ca80a4301425d4bc0e81d1f3151cb0801dfc47d5460642a58414b5f900a2a0183984ac27950953)
(br 34
(k 7 12 0x7a050909a2a59cbfc861261b519b48860293e6201536e424028033d04c540a22014ffcbfe7ee2f87c84da8c210c431f50501516074d09339303d4560287c030709308a9028077231097500aaa229267ee0e0bf6a8a4161952f)
(br 194
(k 6 7 0x179fcffcb5349fc7f038b1fceb4e19ad402ba89ee66d2096aa07952f116064b10d525f0f57f09)
(br 210
(k 7 12 0x6619b49fe2d4e2f83f8acd83c67e4b57d17d727d11019b49fdfccac1c028aad425bf9ca97b08062a5263ea5ff4b08b0fa867360e19af8180a96bf21a4cd0c7d01c3f45f16a33031783aff95801ae58493072f9509)
(k 6 10 0x175afe2f2b4ac750cda4ff16569f69c5abe84369af2d52a5ec2208877114e540bc9a18282993ad4dd6621c5af90e8b0fa8a6a4244a978330cda4ad7f438b0fa7f3612b3f9))))))
(br 62
(br 96
(br 188
(k 7 10 0x2a4be4d80afe15cc80ebfc2358be1788fe8f75e2254904029e49807f9ff81bf88388201155e4a91160a1e245af88c7bdd827e7cc985f533f8fd9145f329ff5a7641152c14050f10d2674dcf897c86f828883e664035f3f1)
(br 196
(br 184
(k 5 7 0x2b44b3f9112a449b1c02aa2376115e4258fd99ed24511d9)
(br 164
(k 4 5 0x50a8e407450bf26bb01)
(k 7 13 0x4fc43da284b7b69d907b32385aa0d0b01804ec0143834a463bda5838df050f472c700948726e9e07d43ec4f30fa87b82707b8dc16539e018f784c731c14e10597c8f41f51d9caff8cf390739fb21ef0afc8881b7907e29fe0097c87bc217d4becf200b84be57fc1e83ff847e2bf20e3c80091414442c113f00ca63f15d976bfe114a7b23f15f9074f3011765e4142c113fad2b)))
(k 6 9 0x1140a105ec0105af0050f22c8a3abf2364fe51c010e62c8a3f9b911104029e05802063f8ae43900afce58fe2208829efe60083afe20040c3afe61fa0040c3db4a7f8e1ed1fbe32b07)))
(br 78
(k 6 10 0x23ca92fab80a2fc78778d8297c549c478bcc658e26812bfe25896564ddd638885c754c3d8170ed9470ad9e29aa4a705a30975)
(k 7 10 0x1ba750038aeb8871f88ac5928153f109025d4bcc03cd80601cdc591cea1d51c05015547e0e838ae0193c5805710191602958ff91603bb7f252f3c708a9fa228ff8bf05458be02f0aedb28e00e6cae12c149c254c02d360a8e01aa401050975a3)))
(br 52
(br 157
(k 6 10 0x19df55afe3304153c75a869c7330ceb4871607f41851aed654a3428fe66e24f93efe33430906c1b06c0982afc2df4129f21acfa16520d8d71609eff8e09da862d9330b2547)
(br 107
(k 7 12 0xdc3eaad07ac59288e0ac8f0e3d0192b482b5392824ad1164a1584affb483283ab4038b5392e397988211e0e12bfe23e38d23b0a00cbfe436900a878806130a97fc863e7363ff0afe750160f16924c21828bc50afe3fe49835c582486bee0f169d933)
(br 117
(br 74
(k 5 5 0x51a154c4d3941ff19857f24c4722d0dfc2380916e54313b5)
(br 58
(k 5 9 0xdc2847a3055390923c289815a311f1c9c852f0434f2798a34f28cbe6d944713b5)
(k 7 13 0x93305e7063322c4a4a84dabf82a8a8496a5a98d1978095cda8861fb33930bc7129c044c0da99fd6b363f8cc3c5a4610cc2419afba143d42f11798cc21848368f6a026e24304e540bad1f30275a970afe0863f62f1330276a17899afb847b519cdc9810dfc4240b80a3da96a0abfc2978ff8c204ec90a04da978a730946710953024cc09b5693f1)))
(k 7 12 0x6384d4c66298ce2c334307a31b53a94c66121fc753f8a8ea7a0e4448f3f742a98cc24330cde585fc400ed4661261b918e135307fd76fe75a718ea6330ce2c33431d4a6330c83dc243f9a40314cbfe147f330914d7a6919b0bf881eda8cc26e429b482f851ff5dd383329d178e04f1d54021f243a889502725c7035307fd76fe2799a0869336b371d))))
(br 127
(k 6 10 0x4e28d1e7d4c9f34bf8430904c5e7f2917ac207c84aecfe1b6a054dfd97f2bcffa3fd428df61049f888b5ebfe8a6131f3d9690c20901930bfc8601bb33)
(br 107
(k 6 9 0xc2d25e61351e14105720f7647fcbcda42087ce6cd30afe06286d2ea078644e6b041bb094d33)
(k 7 11 0xea7f690eb4f9629976d94999866871607c3dc162514c663eac205e1b6a2680dfc3f81ba92601bf998483369178ea539854cbb5f998888b030d8669622c0c364b1ff216edfc75215ae9e298ceec645a898b5512700866d66e3a0cc87160910afe339327efc33104871612a396a129e35843759f1da9)))))))
(br 212
(br 72
(br 110
(br 98
(k 5 7 0x2f8f66a5ea186a05c14bfa9439f05f03352193809430180e032341)
(k 7 11 0x6187d424c70fd0cac10da4acfe44a8e80c07428fe1f653c23fa147b0fb1fc4827030f9024af1306e51031d0063a2b85faf03130f9001aa8075f36ae2180c08d7cd88615832700c321384683063a3e6043558327098323a9fb22a67c0dc0d040381a68e8d94d2249ea4fd00c9fa1f20220e9fe5e35e21b1c89413f1317c196f510c5f031f317c077f38fd08fac19bf27d7))
(br 89
(k 7 14 0x13e26bf89f506c23320c3329fbcd7f0b1fd020586e4ecc230e6cc0f05cbfd7a161f605ce4bee21a54d4fc1b3881b5502e1c3e48717ed050fef62cc3c2e0a6e06c0b07bcf8068b02116044528acbfaf88a7517e04457f6387fc34d023516bb5a9)
(br 145
(k 7 9 0x12a049eecdbe0db7c0b0fb1f88ab33a8ae037f7b2903ad61188a567500dfdecdc0e9164c791c5160422a6ed4450ec09789a17934f6f22f4bcf68afe188310bc328c1ea463893425d41c03ec148c7f7ba9)
(br 75
(br 194
(k 6 11 0x152553b0d65fa93700e2e5621c068a892a4ed661c857663b1d4dd543a88afe0628ad4fe9a95070902c9a5488a170221e7dd408d497cbd0f57f0be570c7500e04177fa7)
(k 7 10 0x155865ea0fd14ca09c9da8459f751d42b10c56be6892f502eeab2fe0381f2650b03e42e8608e4c5f191f8dc0809a08297c2687fc5f54ec9780f9132bc9da8618264c7f3e5aa8ba80661aa5ac2f97994144e047534a0184cf89fed22a0c089fbd27dd47b4508a1ff021344cea651d51564e31d50c9a2b2f57f29))
(br 94
(k 6 8 0x1de03e6b64c1b3c9d48aff609a4c0ff0f61fe563d87aa28ff856218ad7cd1210d042e625ea07509d291d6823750f500f943752b59)
(k 7 11 0x8721d520e2153fd54a9230c4312f51147ff0c4510c4cd200e1f652a8e4c5f3f452fb5064193886da40ed0c4c2f15f85f51fba55a9be9e28b266f978bf10ee243af1f898462b37887f7fa8ab2ea0f686710fb17c644310c1605a7fd78866900ee26e0f93f1310f7c089c88c2b5170c03e72512723ac3f437c345230b0be46365681204b79bac1731a3439381))))))
(br 42
(br 104
(br 157
(k 5 7 0xa5120380b0e1604625c4710ec2c44868da3824110143a29cb03ab39f0943)
(br 167
(k 6 8 0x7d69b963101b960682e2a56861e87b0b8905e20a0f4340b461ef8603c533e269e87a7b0d0627f2c9ed0c892b0509)
(k 7 11 0x7110f6643b8912a70b1679609430dc981b891d8721632099f89f390d986160486386861550c2fa888587d82e2ff03e47f171b0d10cfc43a68162f3638180511437b290760f26c760b170105c34079a389a2f0e018e90e4300c76874d0a2223bc77b37)))
(br 94
(br 157
(k 7 10 0xfc9fcd13e0a3a4d854ce19d54740b0a90e0a0f120580b4c8c6241c2e01d141480e4a623dc4a688e1871310d8a4eb25064f69b06cb50b076629b260ad5a886b1b1d47082039cca97a454309)
(br 167
(k 7 10 0x13af427450657a61825348b3622bd89f03104a47a269453e20948f4741e82c9eb26519b1513e8a0079a4337438a21ba0bc8f68b361a12832e21e85c2c360ddec361b89ea127a2ef9c093117025870e9a05c2b05c3c180df7e690a825e21c3c5de10e3f45e327768a448e2ab1fb082989c3094e24d097905)
(k 7 13 0x2aa69d876b32fb0ec1b05f38aa9a37ced169c3b06ca70b4511de43111e4c329b9a59848b3430459a161b06c1be702d144398877c643e5a69e64c59a182c3ec2684868fc288f9843d94500a3e66ca2c297ad20d40c35874d7b291ac23bc8d68a11fac629b9a2a8570e121040c0387015ac74218289c43c990e1a674d7b37)))
(br 108
(k 7 14 0x22810cbd769a79510d0e93e048360bfe4c2d466c05a8b38f6a402435bf4620e14450def02c86218687a7e260e9b2a3016a50def4502c8627761120f7615592120ab36651725950bd2ff4d84c896508703de97a2e188a09809951c2c1781737e144a38d82fae5826f4094543930265611d36ca161b6905)
(k 6 9 0x7f0e823d03f13599c61fb42a8480f1143e18a7850f70c74dc27104552655b34c3411324c1b361d070ce0d9b00e410945a9))))
(br 62
(br 104
(br 66
(k 6 8 0x11a88f4344fcdd48154d0a67d8ef601f2d2323f0340d1b7f07a0113c6c3427dd18ccd82aa34505)
(k 7 10 0x1860121a5ff9b017bf394f0c54fc4bcc0351e6c2f11ff26cfc447115575a53114fc5b2ff78e1e846a608d453e1a27e6ea40fd93c514a60547eca54da29788a7e222ec82d183f0fa918240fc14050723959fc8f64f8bc41f20bc21ce1ef86014ac01e123049f893e134754c0905d969))
(br 94
(k 6 10 0xdcdd480e0a54de83d938f6822a09e1a3f0747de38a202e3bff86bc70643f67a671f300e1a039fb7415c34559)
(br 110
(br 78
(k 5 7 0x638dcbea95700f7e328a8066a4e00f8e060380ea2194d1d)
(k 7 11 0x717882a2f1af01c3407dd02a1b861a8bfc01c35066c091fc83b1232ec827af069f88a9799066d01c644f8c94403bfe93c342f12894e1ade2ab9b0163f09c3a0e5601e6ca95726c0c8cbcf1c0a80e833637e6d5c4d2889a3201af45474370244a0e0484aeb1664625e1c39503c6e5f5717c6d0c8341c0c9f6c0177f52018bc403d9046079a65079b2b8be0527a3))
(k 4 7 0x30c15db07e8a00a2a010d14e1a3f45d9a3))))
(br 110
(br 169
(k 5 7 0x2182643a7c1ecb8e328f78e32cf8a8860289994031d69)
(br 213
(k 6 11 0x6509f0765c70439b5eca403370f2460f8ea3270ca4e5f1fdec01c0f1c034d1d150144e01e9af6ca00e0706651d69)
(br 125
(k 5 8 0x3a2a03d94411d6900e5ee3d85875079f2083a9b361b81cca4327)
(br 59
(k 7 11 0x1357fc00c74557b3702c47520757256a702c8c1f1c189bcc255a27c0c9a8e5394e0e018e9ff1c0ecd4254e00525c7130e83affc2861238289f89a908c0e1384afd184611e6a9c079d2827a5696d83fc250c05829a54617cec5980decbe2204c39b80faa18795ce3929590a27fafe8c2463878f48c1c4c8384a8e5190e829f09a94f5)
(k 5 10 0x823fe20eb88376e5135aed2135aed22a015a6040531c0c8601a68e803797f)))))
(br 145
(k 7 11 0x3fca934093dd9b7c448db7c0b0fb03e4fc42bf9d5eca44d0c7471a8fc0c741e565fceaf66e418156b7f0544c5af089a12ca2043ec9c42bf9d5ec7f1fef411daba8e83761936d4bb2ca157a53b0d35fcb50ff8bcb2eb360e037376a048ec52118241c147f7ba9)
(br 89
(k 7 15 0x1e5fc1b21c0843b3448a773c09fc59750b93037120baf42ebc0f02c5c3ec0f927c5cfc7784d542e03f63e6fe0dbac3f6810c153e52fef60370a192c8333e046ef1b0b018102a59348f9b7c15349667dfd7c0d858758eb51fc20dfdc61c40b5878be871705370d605afc081184bcbf9d4439adff1c6bb5a9)
(br 75
(br 194
(k 6 10 0xa5f1381f8782886be273289a95418eda90a34ec8a2ef590a40e23d481795594d20c2711d4fce54a6b487fef5fc13ee6c3aa27175)
(k 7 11 0xf1381f33483e7262603cbd96d40bd381fb95158395e832c907b2578f9bc8933fdc19a495594d7f093d92ccf8597f04e4c5dd4052f89c051e443690223e726be2f415944e20e4c76d402e389a794a88f0f6a268370e4169006958500c851f37900d3ec7bd1ff13565fc27da885e24f57649b599f7529))
(br 104
(k 5 8 0x5e3f979846c726bfd81901005365e00441af404d6064e8c134d9365e652a0c269ba359)
(br 94
(k 7 11 0x428ff886aa219a84986619c81b55c7cd07b93b31d8360fb291bd380daa8ec160d83eca46f4e2147fc95590270b760fce61846b56189b7c87c708cb54081777860e38a5425e43fd8660cd20483d43fa95590095985bb4d)
(br 108
(k 6 9 0x6e8c0dd1bbe0c07c85c040b80f78c86a436d03c058780e9eb5e00e1e021ba1c98a31737b801230f3f1310cdea4d8647cc49cda0ef47417cd8da478965)
(br 98
(br 66
(k 6 10 0x1857fe145ff00e095ff85790db0a431f32b413c2e7ec5631470360667ec2d1d4e1ad94cd01234f702c1b0f06c040fc044441c7db59180e078aec0584118384bf88128f343a3)
(k 7 11 0x5781fbaf4f3280b97d9fbbc27887cc9c184ffaf27082bb930ca8253a1b6f286a412180e023211d5e9e07c82f3fa93778173f707b978c18a743e50042202d7cd66a6fd6f8020087d53fadeaa3ef368cc281b898083c409b886c8202c29e702cc44c061427faa5c4161b3569))
(k 3 4 0x10a273627))))))))))))
(br 222
(br 72
(br 164
(k 6 11 0x2f4be6148faa547f04e4b53d92cf08b249a8e07240b2f8965af0838a7748c0a403cd038faacad4fe17c6c06038fc5214afd1c087b83d0f4fdc3a5f931983fefe2180a672381cb)
(br 156
(br 190
(k 6 10 0x152ce2fa828bd42fa82ecba8add9339319ca9310cf5a5eafe198520a198311f917d69416bc4e35c9b80aa96781)
(k 7 12 0x299fcdd0a41f21ee09f2947d48f8ec295488d6e180143c5d403b59317c0625d4bf8478faaf83a1f327d48760600c54ea56a6cce4f645499c6ea7ae1be0a018fabaac80e4f874535254b383e4b93781230632656805ad59752b4add915a0ab26615a7f66fb3a3dc2f8198eba985f548df75590df05752f5ad7f8b))
(k 7 12 0x134313907e81f2367841f3267f2305f4f723027d72353951fcd704d312f50a564592f3136b5fc4a8bd64daf6a00565935f85926bf7181c30be0718eb81d07d901de18309b5c0fab841f66d44b5f981e63fb07c8c5c35a00acf5ab2fe00eca2f8d8e952ce0f98123dd)))
(br 62
(br 104
(k 0 0 0x0)
(br 96
(k 7 11 0xfdd3fc110fb0dc03073f05f1e35c87d8fc070d290c35f3fb08a4d0f717c3e37b9114700100f86ec1c11005b20ebf39619abe070103e40f1068fc7ec5f110e82918b2010963f6595f90111fb22ec80579089ce0eb23ea2cdd896006ef844b0080d0f10759c33b425a79ab4451c0052c7ec8a3380f97b33cd8ff80f90fd3cce0a26d3cce02b21e97cc759bb2325)
(k 7 10 0xe84647270966c6eb0c944d81b0f1cbcc4d9188e0748f842308d87c23fed9dd12a4612c8f840391b0eec0ec9c8f64976c270288e239b26c1aaf8149eec06cd80aca47d9a33657601f9d2a03b6494bd4c32388c2597980323c70961b864a0380e1e22f81ee8c7c395597f)))
(br 108
(br 184
(k 6 10 0x364a91ff8be1de7810267554c9802a92fc0d181b8d813370b409fc14be1942c4f3aa046c9b539e2897c11c2936a4c70643a130105bb)
(br 176
(k 7 12 0x3d1d2f81b7389614df0100f7a4b43050be0285c09020e8c9b426bee27a0c07c8047fdb227372600f99b650940f3c3fa13615cf8326cef2ff0ae7cbfd8cc21e7c083d1b84a9fa927c74254f82e78d65f951ff7f03a7a20c048620e4dde3a45a7cbefe1305bb)
(k 6 8 0x1777201ee463968602c9a7ee5d87b9523907cbb070b25e58a94b12f2c3f424c7fdaf2a40902623ea04cce3de1bb25c3)))
(br 116
(k 6 13 0x23003d79391d189b2309c294e6c806b24603712a69897a85f390fd89e25e2b3860463e6d617c94cb32d854fce1d84a0e12b082514aa436be46f24b0510f86234106386254d857f)
(br 196
(br 96
(k 7 10 0x1c3819313c6147066076423a5ac803bc91813ce5e564004e5e400bfddec0e181e0043646e7bd26a3e78720b30cf63f2903d9abe0788297535a01e2ad23004994bc30020f123d9811843fe264015f5f7819309636278388505610020e4bc3591f5)
(k 7 10 0x270323137b2ff78e07dab577b60a807361053fdca151385002ce3c87d48e039857fc860a17c04e510d640103897de6d190585812146381846e203de808b8e19b2594291bc80e6c949b20a9b9e31d9c2f531d645f4d9de3211acc282dd8d917a8bc6a41182ac803e70a5e45ff4b85ad7f))
(br 164
(k 7 14 0x6c809829f81f64b17f25724609e1f60a5f47593b45219dc8009181fa860a02c280cec82802be679605f6b08a15fc5e576198fa8430c8fc1fac305a30f719f0a49b3ccc290157e8d1e0419e4ae402d19b2668ea603ec4e1e64b5c833b94700a5e60a93443058519e5843bb1164d190cc054d3fcf0f77f)
(k 7 10 0xc6b62c01c1417520dc9c0c8c02c7edb3261182797893ee2c1c07edeeb586234b59331535a54b24a9ad5c91807ea581c150a33cb8108c4d0233ff07e9883de2f3c4291dd99abd0539b1637c520aa94bad7f)))))))
(br 42
(k 5 8 0x6e0712a6a450acd28661b53a852188391638c0c2e6286617f)
(br 98
(k 7 11 0xcb61ee81d8c958323fcb4301c072b61007c97991ee81523610ff08a7f0706c86d63890c4c7ec3b0fca4361fb10c3d20c544331298c838c26e3a03e4bec3f2908cdccb15838961070cca430710c1f28729dd1ba02899581f53723617b1861159c8f7403958b94523615f)
(k 7 12 0x95374dea8f94a918460ff613a8ce4c33805231fdb510dd5a44510c1fe0a5f10dd41fa29bcc5f3f701c7ef872a5e09e5401f08dc0a5f0154daf87eb764cd36a29d38660a88a4b053a978173fb1063a1f92795a9a18b99324ccce30261d070fd5361d9))))))))))
(br 94
(br 92
(br 89
(k 7 13 0x2ac4b0ddebad1b01f73196f81a3802d595c2c0287a90aabad1be70dee14781e87c705d56b2570b014ae2f8be0a3236144e40b6fcd8a28547da819286f470d65f191b0d66a28cdb7c1bc78d6d40c0b63ab958036f1a60c10b78d719833ff05c3a02c5e0c940bc1d594250b9b1c0b4e860ef395f6f0b2936f9b5a805acc985c595f0595)
(br 103
(br 66
(k 6 11 0x1b5d887934f650970629d3ec754f41f788d25c19d64cbc1403b28bd258597d0835fbf94a29e14e16a25e01945df064e0dc0d4220dbe41fd238788161ba76fd254de4a92a3fd1f3a7939b)
(k 7 12 0xa13449cd126e4cbcc20f5d6e03dd9384a97ac990e4397988703979c1eb8075ea1a56ef9421c9a566f1c4dca87507f8bccbfcbc8600c862f10ac5e1781a54865fe9e9bd70032ff5172ddda93602e84bb9b2f85))
(br 145
(k 7 10 0x23912c300c03d508a3889a72383f6afce16468d68e4789cd7ce3609c241f359b88e361883f485a706ee68e165e5281fb122d4e67e60bc30368327007730b19a72d44980ce76a72132a2943f44116a1fb2a2ccb50fd952b9a8484e351f95c3604e1207fb48395c361fb1a1b95c3b0de6e62161b472b)
(br 117
(br 116
(k 6 12 0xec87410b8438fb0ece4321b5f10e3d84c1d0407d584dde432caf8262fce2253c46385e1826931584809592f85c3d84c1d0495e4bb4980f0492acc5813074b)
(br 91
(k 5 7 0x5c12bca2c1f211d64862e1610c5c1f20393a1c0f6b1b)
(k 7 14 0xbb0e6aa0b9775ee76120f902ebe6e7780397dcde5a40b81d7cdc9b871b2c47fe5d8745983ab0074b6f31cc96624a1ac1ea0f97ad89669ca71f51c2fa385fe3521bf887f83bedc77db97a8ad89d703eece453e5a1c2856b3ce4984fb72ebc2ac4ad1d73c56b2621635a9c8e5d88e3fefe208f770a1d4435fd2b596f31b2f)))
(k 5 8 0x864e43caa084981cda881f20753c5e074126c5dcc03c1f1d6aa16b)))))
(br 132
(br 96
(br 127
(br 80
(k 7 11 0x226b41e46dbe54a5624d7ec61469b9a43fc6102e5e21df388f2f134bc8777b5a8dab016420dc494a1ea0c4dc1e1b2b0170da78c481788f99153c439372b7111ef2450aa2e1b2b9525172c2229280f2b38c6b7d87fa1587f81b110385c1b2f4be4af398925bb)
(k 7 11 0x33817bd0070939bb0e5644f0dc16cee212859213f5486ccb07e070f229c81b58a80da259d7b5606c0e7206da0122e2248909d93683ca822171ac66ecf602b12361c80c360b110867e2ece3fe87b1fd11377bff1a05842061d0550902d9ce6247ccd9bd4f93))
(br 119
(br 151
(k 7 11 0x4abd4691acd1d954645e8c2f27e338f8dc34bc86f7a321600e72cb0fdbe5e434a6af47ccb02c7caa3203b4479148c72cbc4d434a3809b110a5fe1decb48348fa3dd8d2578f995e3f8d2bef5645412888ce03849c86747048fc991a1592e88786a689882a7b1103ef21f9a33e2235e1a262294f12ece4bb090745)
(k 7 9 0x1762236328fc1e5a484942c3ba1072b20581c3c4188442c0f1072501c791e4951a4201efed84fc542297dd0a0e614ac94610175a1b88f58fa52b25d900e4b77a2058163e6123c722506725213085bc8c212848380939128132a308d88e250b1193))
(k 7 12 0x934f0d034f67a0b81c054b29368a788245c343f2cc09079308e167af6728d22a0cb44343d889a24d468393803a78495e2ac464d9e6c0dc413c6c0c06d3de425bd88aa8bd0d13c9ce57b0741)))
(br 80
(br 89
(k 7 11 0x662407e7c650c4481a683caf8c8be8b2a00d721fe0cadc947102c06335656087265ea2f31635e26a7a340f81ae50c3fc43ab084aa0ac5c433c9085832451b256fb002c5f2eb50c1a8c803194301fe069a5617c5f851995d70be2e13bb)
(br 103
(k 7 10 0x552dc0c640300f649c0943f2bdc9584e03a2cadb8190319a8b2a02e332653833265ea4aecf0afda788062130a342b05d0ee410a1d385f17044820cb581929b825626a42197cbc45c9443a7a5)
(k 7 13 0x2a8ac2b43085a407a50c4d234a943dac650bf5e1709dea5413410424683f17b92b0ff0571a1a82eb6ac1b81837032b106540f01c2f3e38af8d237033f06e06164a0b8af2f48bb29e21c451d90f56903a73107ea70f0acd237030a74da5085a67c03a0938f8a956a70372b8d5684d1b9587f8894da7033d)))
(br 72
(br 186
(k 7 11 0x7a429666cfe20287ab74db7987e81200e1ec2093f3092c20905c170505c7c3f5fc6ac07992cd43f55d680709006ed03848764797cc86b6ac3f4c4016cfba4316692120b83cb381b080612de61f824c4fcc4f1014598a9e848bb40a785d9c00c24ce3ede60483e0b6706a1302621fa1fe06ca4671a83e371e550af668f0395424670bf7a451743b9)
(br 156
(k 6 10 0xe637210484f04aaa085c13d55041304c26a45f17050bd405e972c422e47c26b41ea02e2aa4dc84dd8a88f2f8b83e18d595ebb0ff0367)
(k 7 11 0xae04a7a7e8897f1007211bb90063fe634e52aac4fba3d56cea52ff90984091cdaa7a048a97214b5bd6b92103d405d6b3a94c69f8d6447dc85ea0321eafaad5cc4d397619eec0c1fd19c0f2d8407ad580e6207b761fa5d9f987f85539b9094d)))
(br 104
(br 78
(k 6 9 0x1ff5ab207fa184db90067b4d2187f84801988bcc8f01807660e63e11310b3f9590478facc567c3b7b03b0b31034d47)
(br 62
(k 6 9 0x23864bcc6752a251a39a38eb2e5d65e68fc6e75911f728d04816291f86829153d8782287fb3a340323e2b3e1247032b)
(k 7 12 0x2b09b919c860fcc078a99c3f634058a806cf5a56149cc07cacfcc0c243fc0195816032940587eb390817ce4f85c06575a0180fd072aa684d5833b1c548a19031541467508360f5483e062b3e07c7a06e68e5cab45fd216b51c032a81c24529fc957128d0aa2ab7fa253406120186caa8902fadc601b150885a788374a7f28eb202e03ad0ff4393)))
(br 108
(k 7 12 0x7093cc124a82928324d47014c7d8a85e28fb67470176725950dc12673ad1c6614054fcf9d724a99e24171e87a9a0251507e703090ac0247c5404b99ea6a3d580b07f80b851fee783deb24dda383d37f926ec24035039c92cfceac0b8bd075f392580c3fc265432eaa540785e54140bca8692c9803c43515ab19c3fc240f10a83fc188a9fea3a691e0310b474d152569)
(br 52
(br 116
(br 66
(k 6 9 0x3597db4394f04c9b060a0843c670b17c16338cef23e60a03c7a129a2a03c4aa502a3e673678505e2cf273601cf41d8ab582a0e554390b675f19)
(k 7 11 0x1202e5e63fecf36086bece326ba1406c0f5f06d76c9798d909032f24d892f51500c853d3857223f9eb42f8f992c1767258917c3d6103f417ccbcd56e6b42f8282ece4a560d6650fd8e50783152f50ac721cc9856e65e64d80e32258509bb02be7611284b1ea028d6323684f6d498f983c66c19398ac28054e612722a824aee400cbe3cf9689a72f3b7))
(k 7 10 0x175b06a5185a41b67738e23880e3734831472903151c4892245ef7636ce4a3280c83339c44f03b719c9f71329c2372b5fc40eecac1a40d3c550b829962b0649ee618de8a88f176743))
(k 7 11 0x6112402dd805bb2c8ffb798c42402c635a56078f596c20ca3dc03bb1bfd642fe59264c2456909ff87f90605d282ece3ec48457d0bf3d75a4205c9b03cb04f6f100cfefcefb12418fa6ea521b707f756c4f38421ff261f626ee9c7b08a42096b093397922af81e171b536520fcdfa1e17311511445358182f14f170d016320793606175917c9e17bb6725)))))))
(br 108
(br 72
(br 40
(k 5 7 0xf728e52f0091ff2f1519af828949ff8240f543a9)
(k 7 12 0x1d268247519994210f5134cbae461791516bd067bdd71d4317621eb83d6f41183f42c15ba897ca86152dfa3fe0f515184f4bc3597c8cdf35a199a7e85d8a9160a22c17950a0e015b949bb1097796198fcc190dcfa9372563a5de186fb0703d5f405c1ee4158387e9f53cd0a461243f36f309a3ae5b94319c43a90cd7c3d4210660e18867426a7e6015077343b92b09ab))
(br 182
(k 6 9 0x2ac8c230180eded5a1817c0d8eaccf3c41868cc071b0122a12825ac3c072a2ac54ce074ce521f03014ce325482385b7882b280aab1d47f43fe5587faab1fd6fb3369)
(br 202
(br 32
(k 5 9 0xcda4250e97d841f983fc7ee25070752d2a1160ff335f0309)
(br 52
(k 7 12 0x1d41a540cc3f23b9ed202b9c1fa0543f23b73761880efb960541c0a5606c14665d8dc3b4ad4822bb5fd8b2503cd23d1ad2a508b8f43d0315198aa00cf4174a90c062a33071d2545f50ba182807d162b3e8635cad4848aa0150f2f1985866358a8d8283e2525916398ea523e3b0b09e2a8f1ba947)
(k 6 11 0x23c285f471f9003e1671351e454703c41907b7e94405833fd01b33b080a12eb250ef1b1926a3c2dd84d2ed0d2a7fa129522f478512a0a4a8357c3fe4c135c233c7a38fc8ff4050ff69)))
(br 212
(k 7 11 0xa933843194a82928a91947bb11ca925414964e143d1a4143fc0da88a228cdd497a03e6f64cd23a3c8f32a0bd44238f925426f57ca90879e959310c9ad262012e6752306411b9dd8dc74118384632cdb5d49e8d228d4b383a03825e49501c137669193284611bc8461b7503c45f190a82af275832f05ab)
(k 6 9 0x41854017528f9eea1c2cbcf204948c8f0a23894cb43053720a50c0525c31351c03dc807b9af07307b919234f309a8e4a88e25192385bb)))))
(br 116
(br 182
(k 7 13 0x732f509b376fbabb70d63ba25580e019288c0384c7b8a52301c2626dc0a82a7e64a0c82a7e64600c94dc3501d04151fd092ae4c5b8ee8b7d9988a0d68a2a1e229eb1c4f77854068221b1c134101e4ac700d05e409a0a5c9883a30a066be4e0cd533624e6ded0435d38091ff87f80b4c9c467278f98792bc80e8a4b19c0f24f953ccc4dc989c935f1f90559)
(br 62
(br 120
(k 6 8 0x468708d042e08d040c9eb988ad609d04119eb987ad66e3a0ff2af072714e2e539e868c30f6b05034d623a9)
(br 66
(k 6 9 0x335f2a5043317cd70a0ed14544bef050520a03c14945f20e180a0ccfcd7225371ce948fac07f84a9c3dd3a081f305ab7d)
(br 48
(k 7 12 0xa41541d580f6b0581e467e60780f10f152526c178a6c1c1f26ffe13e4cda5785509779b5ac0bc9869c8d69b351f325889090544609384fb13860a83c4613f0ff1de71870096b150f0345c946ba74503ae67b18661aecfceac03a79b41)
(k 6 10 0x12c6b3901e4a1f92ec3fd1425849a82592838546a4e0fc8c0e8701a080a290172c4a5d84b3f312f2c3ff560292e182a22829048fac0f05d87fa282b082a0503e60ff07410949))))
(br 202
(k 7 13 0xa4a2bc70a7411d2fe881209b26121fe104a4a60284dcf550938d8ec24a014c49309a78514c2583a1cd60aa90d63ba2659864c5ff00a5e79e0a9285e6120b8aa17050f606398b8aa1a68130506b3c8f98129a0a2a190e51f30521ce62ff52a08bc2ec7cc164e6e14d903bb25e13682438b30824096fb26cf63ff2667560cc0ea9ab0667b03848c38e41931fd)
(br 212
(br 52
(k 7 11 0x9a461d0fcc4a14a240525c31348c1c02bc80a9a118467e661928154dcd1d05226c489a0142cfccc70c4d1ff91912230877905c32507850ec06995982a1913882539b0709dec039e85c0bc98073d0bac8f982d39ca12bc82a1ede4e776821e41564b907a0e1ec98050759314d09)
(k 6 9 0x2244131c3134242b0487f8060645d82cd838b80a83e1a0928f60127a1705590c64e9c0ac2287411dd1))
(br 80
(k 4 8 0x6b8c8384d04d63a5f)
(br 74
(k 6 10 0x53862517998602979e39862330c95641b8a44ac20a4fcd5a25c300f72ad578ce32469e602a3a29cd83d38194da081492cffcc21ee2fe58cb3f3230d6e1c3250585)
(k 7 13 0x17c2a66018c1b64bcc5ead78f4e1f981fb1f32087f446a7310be0a21a0e580f992c3fb860a4a0a8052fdc18d69e8f90fe8ceb8bd61400b061f601c8d86320648e3e4ffc07d838be08e0c4a0a329e62f80ba51b8fcc1ee2507258078292b08963f3099259b9ff8663f3254fd238504ef61290a3e64b05a759)))))))
(br 156
(br 72
(br 160
(k 7 12 0x3110aec03298822a659ac1f229a09b853af054be6ad0fcde867a5639ac3356423a24c0c1f227c0c1f22a5337d9dec778c89e5e607fa62ff60ec96621d4647fa425ea20464192f56fb5f332c922910896ebe112cc40c9fec086b2f0ec3e41193297a8520c8ff48566b4151d9349613dd45e5e60c832dee6fd3fd0f505)
(br 40
(k 7 11 0xa67b5f70789586fb8f93ff02f5e190be73174f11ba798bbaf152e60319090621f151989e1943f757760a920145203bb1645e2685ee65e68f95f913c13c3357760a3d8f94cfce1453548bea0a2eccc54a788dd4c17a788dc141c065cd4c17a978bea0f9bb0509e5)
(br 52
(br 69
(k 5 8 0x3d89fbb13dc40f96517d4094f19051360f31f812aa4d8edea99a21ff33)
(br 97
(br 244
(k 5 8 0x2040ae88cc0ae88cb7d8bdd1005312f2997a81e24fb38647fc3d4d10a99c12c7fcbc320a53bb)
(k 7 12 0x150f70903cc2a9209a19851521ee7d40848ffb79819bbeb0254c22cdf6123fe6603ebee0641c3c4ac15b357c259583a7983e56f58cc2131490fd2b41cc1d7febee0f12b04d70dd91977169e6338561f458f980e0395d7c8631a07c85c552433c78815410f15686abff17d43c4ac3597a0eff2190f509b9))
(k 6 10 0x14a65ea064dd4a064dd4a5ea696fb3445ea1ff0c41ff493f13cd2321ea0152c0529b9958411fb0f8df0f30dcfc14a77637d83e978ff94c3d453bb2ec4d1ff0642bd6533f385)))
(br 28
(k 7 11 0x1782b2f0ad0a1787ab78b7989bd661814bd1f428742f47c079f1701ba8a8750edea9976019d4ff41ae7e4fc3d4cc930bcfc0fc9785e9633e51be0f9050fdedd4311997a1f96bcd8669e3a1fa24dc473bd0ef579c976365e26ef54c07c97ef454663a0e65ea5e33e5b9)
(k 6 10 0x5ebe62b2f56b86b4905c15bf13f26c3c5260643d5ccff417b9a2c2fbd2f323c1fbbff07887e45e95eb84622d3cc8be35f33e80e05dcc7cc217ab57a5633c5a4976538d2f31d)))))
(br 52
(k 7 10 0x6171514dcb5220d5425aa87c85c14bd5682a67691d2f47bd9498bc3f5907fe144f1b29f263db4f28bd46ec8676c9788672f16cd6c9818d253c31a4deecb48e9990ae50069f1523435a4ec998066b3727ea409c97657a0f8c908e8330cf347433075fd1)
(k 7 10 0x760e93a7e998324fd00aea2b53f4ce4da209e279f9c283805a77504a66d22fa9f45bc4842f334884064ff43110d383fd640ff27e94e02d69fec98ce15697501ea0e0333e2a3a02a8a4a695fd12f5)))
(br 164
(br 80
(k 6 9 0x672c54c2f0d17a9e6318c7fb7655ec8290b0183998a6331580c09e9c0c1ca10557c2f8d939b8335d8335f2b1b04e0e5301c1fbd933030dd36ac019e8ae4d154fd1d)
(br 96
(br 52
(br 66
(k 5 6 0x941c0187b8062307cf0855f0f00c03255c83c697a3189e0ebe7b21)
(k 7 12 0x17a0f6fd1247f5a42484c989b72a79b45f151375e0d62a6dbd1ed2d3cbc4151fb08c1104b05e715a788d1c232988d0f515a792c2db8019187bb793cf00e160a87a82ab1054bcad24338e9ec7b9358908ff96e0d53cd22f0503521468784fb710a341d7c37cbc53c4f930153fca4a7b486f98d2f1dd9))
(k 7 11 0x17d1c39250bf7649a7bae40edd9269ee8e03a8eb9bb9f38d0a48f370e972255e83838dd9291d2c050a8e40682e3a480ab90151c1e82dd835a782ecc6db815bb0481b6f10e81c1ff736237cca9e27bd807cd28557c157b17b8781e203056233f0180ff8edc85ffc3f40f248842153d763f2ec9e1e20b6e4ab9073fd))
(br 72
(br 52
(k 7 10 0x1191a01652071503c1f20a9a01d72a712d4f0bc275a9d0b9647760fe4bc07ff2d1a0a9a230f50bc7d12d0bc22f49672923fe1349fafa1361785bcc4900dc54c2f04d05071ff13cc12de631c1c4b71530fd2b)
(br 28
(k 7 13 0x8c9e1cb760f5052f08c9a050a57c13de93eae02b8a7815bd05526e202a6cd80e3d06fa5db959ca5d82f52cdbb94adfc43fc259344b5f13895b7982979f980395856573891a982f073d1ca1d2f050fd05e362b9180f054db9)
(k 6 9 0xa4608e7c9a5f1944d1943dbf411acdb8287f84626bd89a709182d391a23048e3178d83a9a3e97cc8c4d17cc8c3fee403824073e87ba680329e3172bbe123a72f3)))
(k 6 8 0x69438567a5383c325383c5d919eb281387710513c064d1d0e22343dc0cf42b9e8e8d6359e8d61e87051f9))))
(br 96
(br 182
(k 5 8 0x1c9e41c94793a8922ce786e4b163517c820e064b)
(k 7 11 0x76af0a84f850ca08d417cacd47fc284acd7643bd3c2b0ab23387ec4d7f90cab42cae4967217cdf23fe59352bb124c72709192c07b8aedcd237fb3e4c1c4b1a4acd43591a142582c9ac8825f00c966a126c60717b31a0ad160a5e8640a01825e12b9b0754827b8807266912d62690f51c562692b0711f260eb482a1ea3495aab7d8964d926697b71d949))
(k 7 11 0x1420560f1a0ae2030460a01e7c0e144d8381442e7c98f6053eaca680601874072580f0739051acf61fe1cdc8f61ea9a46996fa00e829ee0fd469f43d48c268a892728d02abe21d054439ee29c687e85fd0cb8dc887a117c3cc2983f49c0c7b0641534d4352c92442b9552bb1))))))))
(br 70
(br 92
(br 96
(br 184
(br 111
(k 7 11 0x2a83e73eabd0ff83b1b1164a18ad45e16520d52c1d9ca346c0b8f996e1a16424586c0d06c1f6a250b49050060f9490bc318f70bedc3f41322058160ec84490b036b17e40bc902f93b49e70315f97385e78243e4826e2cc6ccb0b04c9e06416f)
(k 6 10 0x1577d2c3af08d40683f5d4deb22fc1eb460ff2583d142c3da582e0f90b01e381e2f06fd12e381fe8a92b71e5bc2c63878741a6bc449e136f036b))
(br 196
(br 62
(k 6 12 0x6d4da2c4bc300eab6d179ff537c202c488a2f300d11728bc4058f4aa90bc51244b1eadb4006bdc1c5e206979cdb7d80086979817e10ffbb)
(br 188
(k 7 13 0x3ea7637259ac59950340d03c8737ef75fd0dc370f3f70370ff4525888084b12d0c1417078875f37015500dcbc4fdcf20088b7d87f899012f31bfca078feac8021ea294b202d3165e8db560ff25a54088380f5f3701c3)
(br 202
(k 7 11 0x5fd0035e6f71109effb1f62f12fc07fdf9b5ff47fc1fd07fdd82f9798f98073f700f3701110ff00abee3fed206daf4f117886e1f30f18f5072021b515fdc9ee9fa0fee01aff88b787f8c75ff4dd581fd839bec62bee0380ebee1fe208cebee9bab1ff21)
(k 7 12 0xd06e3f0b8083e60ff9901c0707a80afc34840140436241707fb255a368fee8ddb0bf21a5e60fee3f90f58f5035525e7ce05c2eb6243b069b455104523da51363fa02d3d369fa1a2941caadbb606f12da1b53f46d8f56fb09f4a02d3c343932b6ac87a85f00dac373c93222ffa06878b7d81601b5c087f908296d0be40b39a908ad61e3d8f2aa823d8b6f))))
(br 52
(k 7 11 0x39f2edd1a4683b524da4a18072f888fdc923597ea46506adf63a1af28920fdd7dc6adf68101431be025493f54295054b0911a862a85f6d031321f29537c152c528b83fe1fe4daa81f23e4c9aa1849ff821b3368d6db078bdc3b3901765b31d828d8910102a58be07db40c48809be0a96120be5429905082c70701152eab70bc30fd)
(br 40
(k 7 12 0x16f86618758f937c688bad618ffaed0c2cc052cde1e8c44317c05bec01bb95091d43fe06a4127d85c7fc86b40172d76871a3841c914a8aadf054b37c074897c040c1d9a87caf071be7b057501e2af278838d7940f91ff01d5e01444df07e5bb43093ff22c5f06a0a03a44052c37a44040c24004be3617c040c7ec6f810be0617a5ddc68b701c063e4b70bc30fd)
(k 7 10 0x10695647f40305e0a96008971ea1ea018074880801552c82a58fe8484b5900d051b1be021782a587ac681b4052c246f04ed91ac30df014b090f50051ac300c2452a25168d6f0da0613b65d89e6d2caee3475c300f6d03090f50fd4fd)))))
(br 116
(br 145
(k 5 10 0xb5059256b01c12049fb81292e742089a7164941c590b0d3d80e2509094590b3705)
(br 117
(k 7 10 0x59794592a9c5a92849460743824da928d822a90586cd43f710a64aba94308b6f2553acaf966370cb66022591fb41a7aa80a1d04250021f606d3e5859258904b6e12d3e1806a6404ec30c04ec66d79941c891d87d54e4c3250917)
(k 6 9 0xe1ed607a08a1090121ed653a0ed80b84f0b1b011be6d7c341522a5bdc7f4440150a787b58110b2cc172f101139044a46c2c1e554490b110f015f67)))
(br 86
(k 7 13 0x401004164470e49b8e17d18b5e3dd1c0d616032ff0e616034506206c2c3e4b31d8b8280a3a48070d0dc0f5d8295d2c0d558aa05254300e370d1e818481b80906419142c364305a329ec43d1460203a28681f3a329c0ba1f9d9273d1a385800a2a8d1c6c860a5ea07f40411e8c311fd0d055975)
(br 156
(br 89
(k 5 7 0xe62e348125e600d580205a781022026917ad2df6025bedc2029ff97a9620f9834bd40559a775)
(br 173
(k 5 8 0x10b7403015d4248b61824fcc0902e120b560020e05310c4840575084053181a7)
(br 103
(k 7 10 0xb8070b4901f741080a3ff460297aba8030faa48ca420fa81f265217d04da8cb0137d88a5ea155bac3cb124871c0fab0f2c136a7e6149b7c2310c524110b884938e00c0928221b07c80e31030b836af4168cb2ea1be9e83a30db460aa181a7)
(k 6 10 0x1fe049281fec7155363e692468249b2502d363e620afc1b0ba787fcc88317b317d5b449024ffc13f2d076a28dbec4f2f5750ff12454e18daa94083849286d99026ce9ef41765))))
(br 66
(br 104
(k 6 9 0x1a301bea380dad4689ed5002054f1147eb00216033100a1fd472346f47eb186470b11c020663925591cae167474e0068d1c2c8d0023f655471be7)
(k 7 11 0x29ca70b05651140c02f9efaf0608e2e09d7036871fb21c1b5fb551f34f14e3ea57d68253f707cc18471724424a3a74f0d01f20f1bd54229e3e55a0c37554051fb7ff29c453d9c040b04a0a020f51c0c7b02d94028781a1f20226cf5666d11d92250d03a7c7))
(br 196
(k 7 11 0x265a8220e67a160307c76504b0fe8885f1d5c5706f70ff696502387f8b82808016f00424108b807f85a3a4994147b6a1ea1b60212328160b8280b78032ff0240f547049179b05d3c7cc05d1d32120dd1d275c1b95436921b82e0ec3090d01b503386a969d949b57007e7188599c0ecbc4479b170501c72f3)
(k 7 12 0x194028e0e74f50b47490044703a7065051b81f42c0414554f74919402de8e0341fa1aa38184da802d1ac4c40d0d88e1fe0080cc4bd402c14044501405ff402809ab7dba85701848b50184d596a1bc6c6f0b650255c090ebb50b491076a49049b81f036f014703d019d8eb471b7da72f3)))))))
(br 104
(br 156
(br 160
(k 6 8 0x3e4c68c314901c1fe0f92132c926f9bece13eb18d89d61087f9629fa1b7ac0949109febd85ea1f902fb1a54fd1d)
(br 40
(k 6 12 0x16a228099293ffa36717d452671a3fa0845f52f10fa284210c7cb397a8282359c7f41932842ce5eb1f2f611ece0100b3f1cb04868b82f71f0ef2c8d0ecfa8dcb3ff036f)
(k 7 12 0x7e40d029fe9083f2de076671a1881f2ed188f65ee8f49076671b160cc1433264fa18c682d89183e0d03e4c40f9332103f621b524088a5255a06c6f58ce2c1707c8cc840bc16c464d88bd5bcdce124b11f5052346f8923f20b633f26f33093f34fd)))
(br 132
(br 184
(br 96
(k 6 9 0x17e16020d02c56c4aa81f7b0f016357b32c7c3605834f62f7728881b88088542deccb033d)
(br 208
(k 5 9 0x1bedc617a95a1fe9a06d661f27b9fc86a0193d55724088064f555c90ff0ab92328d88a65033fd59)
(br 222
(k 7 10 0x7d5699205beb7dc28020022a16ca0189806016fba303b3519c2f24be645934089a902179346001c91fa30fd0fe73c7e41ec2e0c034f0040607d9c7ef540b018760ed942c3ec8b8f016ed1cb39147c54031159)
(k 7 12 0x365fde16585fd04f083e0bcbe307e47d593f90d40327ab847e4228f81f1e05c96ce450760a266a4c85ac83d400c4d0fccf88f89ee16ce0e8c9b47f72407e9f56404ab78534592687d1701a0403e10ce8fed4f7c96f30ff))))
(br 188
(k 6 9 0x156cc718cc1c0cc5e2554e4050ce0a020a994cf3e198e4f633cf878f5341c404679f1727c3d2c0cb9f5350cc1c7c3f43306737711a888da0d485547c0d2c855713307b903)
(k 7 11 0x187c7f37207e8e603c90ff5905c7a03f5c40ccc84b911f57ce0081fa063d33890ebab07fb8d640f616ce1eb287fa68ce2c5919803330fd324b20199dc8338fd855640300d3f4cc2100c1c331bb9890f40fd3903fce6011b8b8d)))
(br 188
(br 108
(k 5 8 0x2687f8668f46cf54806549e8462a331d06fd5d187d421014b05)
(k 7 11 0x71018065e07fa68cd524f84fb1707aa8598baae482f8711a5e02156fcdf0ff244428e2451e7e4cd2c19dbac5224659804871986843d7a4ac522269a0a4f80426588bd47159670beb92a3569993f524f80f94d337b134663a4f826aa0b84c17b3c907a171305c027b4fe493e729a268c37d05266078d1f50014087d9fb9c68c8c8728cb2024d0aa1f2df334b05ab))
(k 7 12 0x3a028598b2c1fb563e952210fd0843fd91b902a3a0cdbecbee8905ab2306681ab17a89f0d19c8841e484c3f24891808024386c1d8586c8a925ea912f00200a4d597322660a067230a1f909a1991e7819a50f5ab1d47))))
(br 96
(br 132
(br 127
(br 196
(k 7 14 0xb80e0728f79071fca8721601672e26d030020e2e058921ccfddea346c843c88952765e8641a0c9d85ef1e1c82ef2452107090ec1606dc40baa91a8f1b3f72b6a6e47908fa51b8d2f9044da2a8b86c0d82eb6a4e624668bdcbe4556682ce4551527216045b4a46c0b17c80b11390f8b)
(br 208
(k 6 10 0x6e079d985e9a9320e1204624428d15425c4e423e26b47914c68d82f7210f2435a01c7d48a7909196f71a490526a044d4371208a34ddb40c01c5f2cb30943)
(br 52
(k 6 10 0x2b51a09089ad0ee346c066583bd58d432f9000bfbc4d68771a1c407123b093910c3c90839714cc4d6806448dc69ff80dc4d68294ec531236438d15244b89c80e1743093f3)
(k 7 10 0x26c0baf0251a46f181b6b0e91e4355ad2f90120b7fd0255b5e7205f24289ad0ed1217c90c683b390902989ad0291b898d0e272127e69fa32d5a8d04828cb04dea2c038d2f923412726580b1aa3c72435a10c3603218d3ff23443093f30ff))))
(br 129
(k 7 10 0x258780410ea434f60e0f81c084443e3690c1d3c14196949b712501cb3655fa5825211360e11cb437b01c4d9292c86f60cb186aa823d7865894f7926c440d148669092aa89e2a0e03c5215071303)
(br 145
(k 6 10 0x1d829280cb292b881bc58c6124a9a0762145d28dc94892788dd1c2c668dd66e222eb40d1e7551c01c22f38e22d8c54942dec26f2dec08a38224a16338169e131503)
(br 149
(k 7 9 0x14a058f98761d8f98168e5fa6caa11de42e940bb30110c0cde89ef2161a01c2447a3e6e407391f32584b9112f5404aa922ca0eb304fad7911c4fad4b0b0111eaa23d941c6a9280cd293d2c4f79ad0b0d71)
(br 151
(br 121
(k 7 11 0x1e10809217b1ecce0e51c7c375e1ad8436238fa7bc82f9cb08ad67200a6d5444928580b02efd37ca0ca6f2dec1c4d9c81a07d3caf679b551369a790b1369e3c93c023c93c9f68522cdb38a86e03eacffb90f9b82c64478d6e43f36f62276a348a1abc85eec22c72cf61baa84a160e08a5ef722f90168527dcd9140b15391113)
(k 7 11 0x4a29046e4dc04888f83233a7aa3ecf21306e721f4f03210a7a8cfaa221b8f23e9e1fe8e04efc07b281e79bf0ff03da23e76609e393f0f808227fd044543f0e4e54711af3513d5e1144454ddb413c548a19370d))
(k 7 12 0x1c9b11e4a0effe4d83f66184be43e16024941dec3b2cc7c47a288f1f23cbe454fdc8b25264991f301ea566720d47ee12049c80e038fc84089cc592ca85f20263c7c1fc9045072a908be494070f8aa9fa1541c24e5c43b598998f11ced6622071b1175a011394f0f34708e2139250b6b))))))
(br 156
(br 72
(k 7 10 0x4687b714fd064211ffafb9466a0faae442529c4fcc247b2fba6d26ac0537cf60517c1e31ee084ffc7b05e1e31ee1fe7e23d87b3f10f14da48389b055c8063507887f806354dd584f28498b27e86a35a2c963fe13cbee9b49d9ab1d)
(br 52
(br 202
(k 6 7 0xe8323f2d10f63fad18514a3a0512abf077b5f7074139f32940a03bdafb82f1d008262f5e83cd8ff8df0f98e82f11d9f30dfa51d00c32f6bee00ad41d2f19bd9)
(k 7 13 0x2f338080c4052c0f1a0a7b02199a5598e83107047967ee72876a4421640181058d8f723e4659f980a4a3fad104a0eb23dc08313ff0bea0e01649bfcfcda20fcc5e0eb2032760a7b818d03fa7e60747f49427a541d6502430a64b841a82965b23ea0b8b335c93646b2f9014a47d4fcc075983d4371f5b905c0e37fb24ffc29252109))
(k 7 13 0x95683f53f4a31f9947ca1fe00a8fb291367e60fd3b4fd06501bba38d00e4f53f100ac9095683f53f44f0ff04cbf050e83a0280cda968b4fd250043a7b001afbf0bcec077b050bddbe076bc02794027ee1ff89444ecf60a9fa00a0e028083fcfcc029f887ed1c682f87fcaa8cdf36a6cdf0937cda9b214fd491fd)))
(br 164
(br 97
(k 7 12 0x23431c6d79dc942b5471ec5edf8c6ce3fe1beca3f62f1d9ab0aa0f96b1542a90a34be425295f0845f208bcd6e4a0043e40141ab4907bab41b3055ab0f1ac55013d87c87bab41471f308c005245e36e4a1ac5e235b85931a00a49ba451c8f208f654b148da9364d0046c2fa8398d2c006fc5e3f62f11ff01b49bd104023f62f1d9aba5)
(br 107
(k 6 11 0x1cb22b1026dc0707dc88d24db928915ba583d1c4108c4a49b70821ff6221950221f5ba588e108528d3f7239269409710f0951a855b824b70fd2149bb704b88436605842b91ff4907ab)
(br 127
(k 6 8 0x600cfecbe471334ab72290f04772df50839968d07e894b50797c8928d1b5675602c5e76eab252905211038784604d5c882391b5b901)
(k 7 14 0x3949f607c26e471f58a105dda4a38015da388ed76a6fadc59e51ac3c729649f61fe1fa07a3d18424714b926c87aa8c24d94905407b5b7c802151fb6cdbd586b6f878019183c8587ca397981f356020868c17981821030bcc8ebcee41ae94e295b7251c57a4f0ffb647135afe93ec5e248884241c87e895726cc6a4816c71285e255985ab079b))))
(br 108
(k 7 11 0x1d3ff09e02278ee7a392a126191c8123c2812c0c280ffafca86a9b0e8192c24846c9084b05459360ea9090d7521d4749ab1720fd230961d3ff3aceb04463c27ff0a088c5ce928e0183d45f028be5e35c0d197224a3dd84c881ad3f78c7e21fa0166207fe59ff823050fdc326c4b01a249a5fe2580cd42a2589a953f100c5f95e50ff09b1)
(br 116
(br 182
(k 7 13 0xc43c2a5e4965f39bc6718c524528280403f8cbd85056d00f4f0738e2c0f52aa6f66d3f40b03c7e0b1067eef4cd8b1052d3dc2593d4df70a1066c9b0e8ffa4d585f2f9028969ef6e0584f07128b302dbe49f61e1fa058f9bc8be1ade41cab01a300285590a90fa50042cfc4006fcfc63e425094fc6def4034b23016434f41e0e7203cbe724b3501e84030109)
(br 72
(k 6 9 0x3ac3f41d2f983a9ee4d17cce373ffab19c7e21f8f28bf6e1fe1ff87b2f9ffd5e18b22f9c87139259a80f6b2f87f85f2ff0a85fe15ab4909)
(br 202
(k 6 10 0x2087a9341510e7e6ad41ab0f5420100aaa0193ec05329b6bc1c029d83f15793ec3fc3f20e4b6e0258f01ce5ac3c0600e2c39073dab09)
(k 7 12 0x1197e0fd4cb0cffc25e58be368092802659ff8da3ff25230ffc369f9928f65fc359853847203f47eebe0212c5f00be107e70ffcb3b487e725c3082f65f1040f5f01230aa724397c0280aa8966adfe17c022f92cd4172c3ea122ef9c258ffd5ab4015680dc34f41f9c94a500806011fd05f27883f08bf4a010ff04b25070024a169eea323ebb7))))
(br 188
(br 60
(k 6 11 0x55392dc5f507a2caf3283c68295f05cece399912303e5be960a05539490503c030f900dac159b02e392ff1a82c8a681e21c174581c8c074b8d132969221050e42124818078d235f01)
(k 7 12 0x5b9026345862e10ca0a3ea0f1a07ac880c326343eaad054b154555f12e1c72c3d0b88e24fd4c85c924dc88f6491f9132a16b00deedc1360e92912ff0a8ff8078d48eca686e618d57c6b0702e810503d7c25829a89625afe8965f4d9fb896220f1a096b9111fb83a486a2fe8fdc1c842310e9e96ad087714b0f59101))
(k 0 0 0x0)))))))
(br 98
(br 60
(br 132
(br 156
(k 5 8 0x1ac1a0521658098336a7e817048282ecf560342fb6cba7)
(br 66
(k 7 13 0x13f5561205c1e6190325feab4c8593dc1b2642f8f251cad2394e00d321605a7ba38aa0309c9017470be37f10790fdad4680451e79a990b7d022161fad016e21159c0c02c3cc5c0724008b80227c68fd653ab41100c855a8e03d86341507c01154f11c2a2e016fa014794c85bea7a8d6014f7474687e61223921fe468aa0109e7)
(k 6 9 0xab00581b3808063207f8760085f5b2a394e470028e224797c2351c14191f011711c30a3c69fc852808b81faa707e31f9)))
(k 7 12 0x4649fa02e765519a70509fa0ff050be0242120057c2300701230e721cc4bdc4188b81c8e34242fb0399631a703e42441e59970bd6063867fe418638606c0407eb3f38504c6a182d5807023310771092d57c17cf80601dc4142411806125f6a9f221797c3f104d4801d151ae2125585f61fba74305b1))
(br 80
(k 6 8 0x41b8b78431d07e4170f103c5ac710e8ad030b87880b78f8be4302228a0c0c041545c6e329e11a3ea0243a56f0d)
(br 72
(k 7 10 0x5950a7c06235681f523b507e41c6e47e4b227ea856a463eac229c7e41fd0ca3da500d9eb41f556c4802d99572459e48184acb78de06414df4e1c5153f46f3985e9fa37862974e049cc6fa727eafc8fe93e4b228de1e2548a8dece05ad43)
(k 6 11 0x57a38fce781f9cf1f043850431917c284602f7b768612fa0a179ed58179c291823c2e797c880ff6501f35f300233768e0491c94bcc4707a320608e2e0a1f0102e0a3d651f96f))))
(br 108
(br 86
(br 72
(k 5 8 0x1ea2f502324d1b68ff9b21ff32d58231e8460a1ea0781f5654b2cadc8150f551952ca570ff)
(k 7 10 0x1e86806d1e8c0d4f3da902443048368f0a21c451b4704d18281a0ca6c7b525f0242281e1d8b808588a368e0a92518a301090460e03f5cc6147a0be3fe8f50900e5e98ebc28a8070491c1524a9002124da482b2d58a39b1141799268c45859b278a8460668d3c3351e1417fa8d1cd8680622e028e1603df46c85230591))
(br 74
(k 7 11 0x268388e92119364451418bd1710e2e3221c1828bd00dff80c2a456ac65a23e018e72a00f52e6327a3a1ac1f3226f012de7a0d10ef40f910d062fab682808982182c2a8c0cb443d49a06a1a488523910043d036f45)
(k 7 14 0x15919b02b06b110692b120dbc7e47407fc882451c5c057a0047e4469e0a1ca1d494f0ab07fb647fa9a9ebd91378a804a7d589f6200d3dbcf59411aad4602239bd4621b5c0f5d9ab151bcab589bd94ae7a2600e039f1d11e6c45db021a2afa6cbd52200b7d108b80c95bc34a92a525626f3dd1)))
(br 72
(k 5 7 0x50147454b9d08a12144b8305130960a3b560ff)
(k 7 12 0x642a1ef386c28024f10be3ff374607a1a2c898281b36548e87ba214e7a0a0129faa70513a3065838021fe1b0a028068edc00f31a3063461232c1c04ac803ae630a0a261e9530a3b56fa1798054d8494e5386db827560be5ea1a1fe0011f32f5a70049a04c16ac5f0280b569b2f50931850035e3080b4f3600709ab0513a349)))))))
(br 58
(br 92
(br 98
(br 156
(k 6 9 0x61400c2e58ac17092b47c00d9aa59c0b91a09cb0502e120090b39ff885097ded1db010174201671de9e779b6f46d192b46f05e14840bc2e1f587317310525)
(br 66
(k 7 11 0xf68407056b09c368289c6d94ae0306f2b2528c376fd4728c094fd3bc940f9474f4188209425cf517ef17d447a308eaa238880e0b25ef4f15e239b88f47de320a105ff40491d5423dea1146c3ab015428e32d11f2ac01d7a385f873fea8d3c17836701)
(br 186
(k 7 11 0x3e8e25244353b090244a2209c0d0109070016f03e030a8e28eac5dd18073f3850ff2b848b86a18823f78c87f80812de209e1a23b3b9404ef06b3747671e8cc284165104648d00e320dc6a070ff4f091a22e1bc3fd3d1c068dffc15e64270d250851b191bd941957472f3)
(k 6 11 0xdd581246c28ef01b50321fd110730b01a798253e8d1c8f1076d0a10a8e360c89c0c0369e8ee60330b861bcc86e8fde1b80bdd9ba3b3807ef01e14176f0d012f325))))
(br 116
(br 86
(k 7 13 0xa339838e63e4b0346b028e6823e7e61fe0ed541351838f4411f03e82960041f6a0b83d52549a81e8c731cd7fc01a3006d47cfceac2703cc147ffcf07a0187ff283e036a1fa0009c828b83e827e78601b0a02d1c7b82ecb3ff1042e008fd5a18187577a262e04e1d041a0e742bfeb500f7a73c33d25)
(br 66
(k 6 12 0x29403010acfcc0080a7e6de12c3142190e602778c87899c7a258d613804d7ce1f998d18bcc14248343ab073a106fd0583b99ac644e7a22e0c9e01cdc127a369546d87411de9e19170525)
(br 196
(k 6 11 0x1ffb661c291e0bbac04008f6ac6f0c8bc43ff1c0d0480100417af0e14ef08b6b399b8e6127a67004376dbec010d7526700414050d8589)
(k 7 11 0x10a1204e1a7e8077d458a100904e417430930c43090140604807091f418f71ca85cb4585fcbc32fc0b80b3807411f096fb3f3056208560346b1090fd0ff0011ffb7d8fcf9c5f3992c5f2599cfce141707c2e1e83f38029593dc043fe8c012d7bc855ad080347b60bb249654a3df2d121f33e1882008b882171f02e02ce19f2c17093ff43ab))))
(br 108
(br 86
(k 7 13 0x10c1e0c41fe87ca0368e0cde83619bb7305fe03c5c7cef43fe51307f45fbb5e8bebcada05eac1fe4b21957861892855171b44f897a8cd79a3f7808864790c1c0be8f469e779b5477617f8170da3d1de80868071b9f995c0280a580c05cffd561286219923fa0fd27e8a201abc303c3113df2401493754a38f88e2ff4781247353d)
(br 78
(k 7 11 0x1ea4b0c45e637da3e45e69ee928e08e5e60248818480107e9883b1b8099df47d0263fe2f3e7490070ff0fd00a07011a9f984958098fe5b60998bc80ff17189b808068f00ff18a497986e090f5016700d8e7a4a55809248ffeac3c4a96743)
(k 7 13 0x192471280a6700bb64a8609eeeb024d1bbd3fadbecbcd1c33b6eac1f0de1ebb68e563bc3e40e6703b553bc6c3e42f117052519cc31f0a5d64a86021250c02a3816c3250950fac4f09e014045d1cac00829283e6743e719)))
(br 78
(k 6 8 0x11c1f2359946c3b045545ba38d8b21e0928e562e026181e42e020a568e3e06c0f52c81a380183a491c078d2b3d)
(br 74
(k 7 11 0xda397981b92c0501e710e9e014045c3fd1cac0bc45c0402808683205b29e8368b004bc40106cf4648500c7fc0b80836033d00434bcf9db6df60bcd3ce249424e580a56459ff80585c0416ac0b801db6fb052543)
(k 7 12 0x10e07c82d940f915a184a47122474f0f04a560c9bf51c5c04ab03c3701471f0c30fd4fd2244385cdd520080c1d3cc05a240c2ede03e4040b4481c2928036f0dfa1f2028e1a144a5650b03e407a51b0072537033d))))))
(br 98
(br 80
(k 6 10 0xa285610869f52035857c1283f56863a1461a32558a9154ac34950c0f69464006b51a0f807d58db92b0ff0021ec4d68520185c347a564ab2559523d251f96f)
(br 72
(k 7 10 0x8c3291da83fba7fcbcc25bc0e8c906358e882a16fbd195cd0c43003096f07ae20aa7d5d845e8a8150e0d3f40f60ccee210e12308dd081223179d18c87e2b504e46126f65017bd17626ca37e84641402af4741950b7b3a1d58c23299c1941c3f584bf032de0657090df725e6560ad84610b3bd155095b7ac883275187e28561230ff)
(br 60
(br 86
(k 6 8 0xf9010c80f94330c1812675f00785054f1c4c20660c094280a1802ce2f814863fb1a0d9063916a2a52be00c9c07c3f9d845107f91e0731b54f91)
(k 7 12 0xe204d595809f29967d0663406ad0c190641900d595819915591af8011588c1fb54a1d58028c8bccac1923914f01c2e2f30ad0dbc20c3356e209b084fd1fd0130756860870b56a90064e11f8c058507ec2bce016143fd86453c055f0da36a189eca0a0ce8e16020fe837c809b4145fb77b38f6ac0040fac278198a38038d2358401470279c279f991c8dbf32b0ff196f59))
(k 6 9 0x8e0a2b02c5208f0a2a11e159d3c6191c041644672189137b38080a85172560092b78094140487de6dab19bb))))
(br 86
(br 116
(br 162
(k 7 12 0x4f02b4402a0c540539008687427006249487c9c509c804353c05efcb529090a70c140530c5f09b51940527a33ff0ff014be0179507461fa5184901b507c1931233080ece5bfc39c90913c3ac931c30bd13392581339c3308db1d1f30cca4197c4c54a10e8be02ce7fe014476aa30fdab)
(k 7 13 0x17c36140a836130110e26024f50e4f0604a223bc300e4a29090f0509d7c6d93864740719a0e7a08583871341052121e1065212890353ea4d1032630a3a5ea02a010d85b77d0098385c16ac1d0bd50cac1d4384e15b30720a7603aaa0a02ad6a47c052aed425098323b0a55d1838481385518323a5f6149))
(br 162
(k 7 12 0xc42603e41223010d03e2881151012903c1b1ac3dfe47eca57153380367816722a00c034fd15070ada217fde8f0a021a9e27c3c0c4441f25251ab82f34965150dc03390168e6a2151d561e5595c059c11e1546a22e5441c366c0a815478505c96c305d1d0a26096472b0ff650105)
(k 6 10 0x7a1a04c041e0a0e68ea427548041b04d7d521e0860a266507ab11c4701218be1fe02406e4b9679f881f0905fcf0b4731152123fa0547a120238a8b80b280923808982826a3a9ab49)))
(br 108
(br 78
(br 89
(k 6 8 0xd48f0f0093c570cad61f520508491d104d1e3521d88ca01ab1d00c9f01ab962256884f151f9656f)
(k 7 14 0x65a23a07e53da3364d8776c07f848be0e8fe908ca1304c76ac09e9bce921183e6ac00e69bf6e41f8bcd943fe446547db782fd5b944c3a0e922260210a44deae2a6ac239137b298855c8b288e24525966c00c3f29f563a3e2a07e1ff2b07e492390a45461ea263741626558ff4d92f30de37bc808fca7b28284a05548061b025070923a68e847036f3d))
(br 74
(k 7 12 0xcc88be0f455bcbd1e8366c9c1a878722927e3dbc23c886b383f207cde80400803228e11dbc7e4005ff4bfc2b5608aaec59c22c95bc33a3c8e88010190d535637a38a21e20511ee6033d191d01c8fb10a8ece0d910ce06007cb0533d582f10533d8a1de801f396860b56029a2ab67910113)
(k 5 7 0x614791379860ff5c91c7c045164ade5c83a29186e51e459c0709525626f3d)))
(k 7 11 0xc07a363ec03bd1301d1a7ff650750c46dc8077d0ae3e41fe8604d3401a6c856c89a68484d3ff159060fb5784ea2122f44e150eaec40a357364e00e9a6121d589d180d0064e9ac21ba194206f072a4ebe096541086a1d4827252f8ae01a68034dab0490c839397e55842511a7e2850ffd3fd66a9ab431dd1)))))
(br 92
(br 98
(br 66
(k 7 11 0x1ed28c8a29f62fb6866548f86601211ac0222dee52aa4d26d1b4033d832f4bd330c80a336d1fd07b4a6d6f70709c61996cd4a020bf4affb420049f6651f30f48300878c788034b4647893ec0165ef0ca0ada9e0ca3653a1828e613fbc8f1e21f300a3e6caa50117)
(k 7 11 0x23806122b0029e6d3307cc27a5065b50c03002122f32b09cce3682a1b7a811caccc87b7a200c240a406d50a0947214db0057f0a5e64a00fd9d1808486701852b004b30f12a4da0a0053c01176743bb11d0a3380c24009284a03092f30d603e54a6e03422bfe1744cc105cef40252878952ce334369))
(br 66
(br 96
(br 85
(k 6 11 0x1543f62f13b2470c041b8b86e550fd9bedf25e1e528011f332b7c8ca3f632978838ffa8737e94a537b87848aac7db7cdfc337c7ec1be197880a785f529be762faa87a7d8dee37ba951f70a4fbe5)
(k 7 12 0x28cca2f0051f6df3bf0c0123c78813c3428f9800afdef9802df7fd37e8e944f9d19ca0780899be5953c338028e19e847cc3c403e4171f8dcbe4df1aa14a44c136fd0103c0b16e4a1ef2079be3d2b490e2f1279bece2fd48134163d280f412f84e5f051f34fb))
(k 7 11 0x23c43e66d011069eca07ca1854a3b0c3f4369b9a50c7c359946c6d033d02e860b80b380b84d98125382f323e604d4a7d8874110d7db435d094a1e2549b4147c0189f622dee17c3c61b680a78be2ece01306033db68077320819370d80ee74227a53d95004a107cc6e02ce638bc061b3d0323e64fb0575))
(br 86
(br 74
(k 6 8 0x786dccb68081e10d443c40104b0c87b63e429e9de4281f46da429acef411043c46d051f0d61e6fd0e94273853d95)
(br 26
(k 7 12 0x5c06d7befc4307887063680817f8788586dd6f49b0bfed53ec42df93ecea146fc148dd528ec321de93eed47cbf0070b7aa53d0431f3549bf5dea510f0a6f910f422f8f9809adb6f41b614df2d6a5007017fdefbf17e9b054fb33)
(k 6 9 0x10c43830780ba3c7befc041947cd52260045cbfdf2a01fe9e4dde86c3c40bf7dfba946a10e627bfef1537fb60386e3b8f113cd23e61e23e238e6ea030d86b57b8dd3c27bd953d)))
(br 78
(k 7 11 0x64076fbb700a8ea529c6fb25db0f50323e653ed82ece860144a3f3018480204f7c94701492f3005528c5251c4a090f50ffc3ffdb0dd52ce876a1391c3e6bf0a121e886e7ff13010029200dbe3d2849012dd3c42710e026f420025f791bd290f443c44303f51c25a39ff802130901342d1b73533)
(br 108
(k 7 13 0x368287cfccac062976c1eb6aa4963681bf88052ff00e3e021fa549525fe00a2eaa021e80766a9353f3950549c84cae180501026be61ea0c817028f8095a390a35ca8da02395ac6b0d80c64f40300b3929ca0b8f9aa4009d85f01556d0497f10900617093f31f0029e176743)
(k 7 11 0x1be80127044643d405d1c3e60f5010059c1b0dc0cf494032580a0273c6805839e8020a4a5600807c9f987ba2c563e0bb3a184a039b401ef412bc9e10cc325856d5f08766a91718661afe882120e00504069e049cc5c7c5f17d3ca12f8020a2ece0c89c3f6017947b19853d95))))))
(br 98
(br 156
(k 7 12 0x294f6346cd323a2a68c5e6d1b552006cd523ba3b603b7b62a6468dad6171540282a93d9986e0d5b19f176f54b38172511a140bdebe8320f1329b68c3791a0eda368a76d8506b0753b6bfc8ca41899b4fcdf19a3590a9bd0703285a72a60c034614a6d83a38d2f017a5bd07cd521be563a1ac1d2978de4fb12d7a3ace05c4d94df19b105)
(br 188
(br 96
(k 7 12 0x6da36afebfc835b79eefc6b6d851ac024f1460e015f1ac024f0057e34bc6d2fe8368790402bee21e843c44b0e40cd6bc0d5adb4645f1082594d28994c6b2fb6c2b485f675f8650fb7f91ac2ff1957e8233afcd5c6bca119b1)
(br 111
(k 6 9 0xd229644bc2f7500e462b378195917c6d18ea2100dbc7c59b48516d8df1e28eb3bb08e0500dbd65d45fa367)
(k 7 12 0x50f0ba2634078d89a4bfc0513ac88f59d4a08a104c15644f84d648720a7da44107e7c6417d787c7a4f461bc8d0519c0b76ad235763f22fc90aa728d0d4555917d125e1fa01c149f670358d4f9871edc9585fa08391b6633a363c8ec5c43d208be1914c53b3b19f17d624e2f91d1e0847e4562f35b503)))
(br 164
(br 96
(k 7 12 0x364697cd2c1b038057c697b32c25ae635c48db30bd1e3dc0ac1ebc03f440459b48bcff238d7829ee34013d909f884b3f8c6b9c48a7802bf461b5651a10959287b0d7460a1e2f80a3c281f5b90561fab9b1035af42899b5a44703e343ea1b41c13472b596f)
(k 7 11 0x378145e651947cc1146a3c5e65a50118fa878aed945f6611a463eabb00d1a1787e95b8815808e8f4a7a214d7c5d918ac07bd3807be7a388c43b8c6c2ac8078c18ff865f393ddf69c590646c8304d64321e30a5e0a2387e6472b08409b3c6805012b596fa3))
(br 132
(br 196
(k 6 9 0x6ec008bc41e3c85df80e44aab686d47693301cb88587fb5f89ad00307016553f3170fcd7236e2563dd1)
(br 192
(k 5 10 0x15acd1856019a86d9c0045e20fbf36c28da7e11db5a4891aa11712bd133)
(k 7 12 0x21004c68d64088ce6b21648a56b00c074407e87b9242d266016478d88fa53be789294721541667ca05b284b110f5d72485641d4f237aa0faa8065f156e4440f1ed28b2da575a5187e41ad7a144b6d333bc65a30fc80be487e4040be48bce8caeec009880206e069ea35008ce4805012b2b41901f08a7bf5d6e48ce052b750d6da368dabfaff285335947)))
(k 7 12 0x1982f4f36519e36be97c2922b91a5774a17d99c4291b301067914f32a5d42ee453cceb731e0083375e587e8010f74b0ca1947996021fa47860191b3503c04155213f46ce5182bbd27d8ff82c88331f4ae3dda40280867010fa46330b768e3483380d1f0a3201bb25b5)))))
(br 86
(br 104
(k 7 11 0x7bc8801404c42df444be87e95207e1ff670554be9c218e79f42b00f3ee6448c1b0ff8020b8ffa48720f524d4803511b267519b02c8a387a0f5949f63e60f43daf0cc648e9450b38cc151c59c66b20045471672f500cdf1f30a2474b372208c9671670192325ef998283302d989b4a028cc7cc7423a909)
(br 96
(br 66
(k 6 10 0x5f12e243f2361ca85e82a6e14240487d880218c1ca9155fd03b0561219f80f5f004308083cdf27630c382c2c6986006bfaff24d8266d0585091460fb7f928c8f0a51a34012b3f6191)
(br 50
(br 97
(k 6 9 0x1847ecd24e259a61c46a45851d5212c9ed225b7c8916109fa3f18d43d12c7be9437cde887a2ef1f3)
(k 7 11 0x1bf229e5eaf94b360541f3616907edf2468fdd282ada4bb72f57e056443c41535e12d217f87fc8d3f1fba50fc0cd2e788a9a54103f74a0fd9397fb7b94a46afaa42ff1855ebf15916fd02a6169055b40a8fd95edf34b6e1e279bed234b6afca59b0d34a04c6af80324bfc8fc77b0df81f34d8bfebc613fa59101))
(br 26
(br 202
(k 5 8 0x13ec41b70789f6bf01052a402219324330bf8ac41e6c1ac7ce846318d2c9a1f3ef1d)
(k 7 12 0x5586251537a27d8097a4fb3504ebe2a126184b35092182a5bf47e26a121e218ed887fe0087e80f70fc31de9b011191ed427d8bfd1e2fa6c544b350f006f2bd0d414a59b072640ecaef57c0f98acd808a554f78e848020e9c87c1c878033970b242400dfd8524e1ee7fe0143ddc28eb96191))
(br 202
(k 6 10 0xbd57d280115098f997abf5b83c6fb493ed0ada02485610f130503b0f0072a0e1204a34010fd5cb0c8827520d63e7420034a1f361d11d)
(br 162
(k 6 9 0x84c312b4fff0c0a9b6bd0a07e1da82a54afe86a15054976e0a87876bc038985471549f9c28480184ca8c9014fe6343d437ebce43e1fab961)
(k 7 11 0x13ec15055fe4243f15a7f9090f0e886be762039521e0e8d42b074fb0743107b83d40287eae4ac1c7ec5f02a0e3f6ff233c1c17c3cd40f707a8ac4fb870a839f9c299e0287a83f90999ffcd5fd2b07a9295e1c87ec9f67f72c2599ac6d139ac1c36de82a9f6a501438d))))))
(br 108
(k 7 10 0x58784d3d18736288ac88e632db4a57c9c151e57a295f294a52929552ce3d9b1b4a52fd4a161e08e8c96528590e0cbd02c0faf1fd2808289814a92021e830519c2a9b0041644832c4ff23f0fa965)
(br 97
(k 6 9 0x4e00a0385bd9b015061e8147eec44303ccefa5d87ccf222157736107b70b636626e14ef0533a48f987a0ced80a1e93ed0683634a214735de1ed837eb99e8260b622147ccf3619a9)
(k 7 11 0x3cca1487d36005247a0387801174383c7ec715f8a30743b6c182883155f2714a2933cd82e6f703c023f614e38878a8788aa2c83dfc28596d528a58fd7929465b1224bfa911ad227eb22be94bd68c414b830513)))))
(br 96
(br 66
(br 48
(br 196
(k 7 12 0xa9bdbf13c02cac42decf5fe17b7e9b33d28cee21bd9c0737deb68867e153437aef338df33bbd2c5f37deb687d8fe8bd36a6c1c9b210be9f602a169f7365ebbdb5bc7fc0aa7da6c5f26cf46f2a43ec7e5201ef4ce4f056db7)
(br 184
(k 6 8 0x2f44f3687d87fc2adf8036db7006da3ff9e1883d42fe8ff95d7e81ee00cd4c9556f2a484ad1ac061f60b8857f6442427d1922090fb1c21f79e04bc3674fb708c67631ff61)
(br 244
(br 85
(k 6 13 0xf2580a3e61308d86ce0dfa52aa591f7469e37b38c2e52a41cdf7a10c146b6f3f14a1e37e951f69637b380a5f37debbc3ec7f409de80f5f67778ff8466f1420a9b0913cc36761b7)
(k 7 12 0x119bdd4a3b7a50dec62a3d886610b10cc24884aa9527e2f87da7d96ed23d8554a0987ecb30fd8587513550a82a755b87897ab7a55fd9b17c4faff11ac246a189e6704cfdc3dde99c48d1a7d98a34f714ff2a46f6728d3c71ef0fb1fd00371097508cc23d9081261911ffbf))
(k 7 12 0xed0e358387b8c59e0141c2fb687918716795a35bc2a89a84dfa1563cdb418c7d592de05b31550e2a81b886b29a92852a4f51c839710e442da0626d2a63255b4fdc557137cde10bdd995afe952016cc4f71046d7537e37815b43ec2402a5807dc68fe9363fe0e6f43))))
(br 169
(k 7 10 0x29f602b699e54071fb80e25712ddb40112dec84290be7fe0a38bdc6815a7db807bd10872298d3ff084075bc6dcc8b08410280a8de50743076157b5e8d6a14f09f603de17e645fa9670f5de6b0080d946b6d6f)
(k 7 11 0x3f6636f2c49f6ce3a9de9f77e1bdd9cc6da1be4151fb17881e2636965002d9aa7bcbc4d37e0fd99c37f78c77a3fe5e8c6ffa6f900c21cf1bcad944e3f207ccd20213f78156f90fddeec827071044e6b550724abe2f81dbb682f11bc1e263696513c75ef0deced37e2797a2a4544e0083d953c7ecd2636d0fb7f9)))
(br 78
(br 50
(br 81
(k 6 8 0x1bcc61bdac27a16fa78160321b7dec1ac74bf6e0ea195e17f8791a5787a8761b6bebfeb57c43276fd1)
(br 59
(k 7 12 0x2fa8b7650261e0fd004bee0f149a50d5b4145b878057c47b503c438afaa4213ff3f1248da3507892f9402860d414be3957c5537eb94020a266300aa637eb6a780789b7d957ef612008944e02cc64d2ff7285fe52260f104efca93184fa2154945203136d6f)
(br 169
(k 6 11 0x9a488c5f0231d8f1b304c6790b3ecfc448a7b46dc258e8260a934a6f84913056d6103a92860034a9e15005afa7bc80eb57e6d6f)
(k 7 12 0xbea034a378f68b059841f226528e8270181ef46f13bf5f704ccac65f93c02a1ed6dfa21e230a44658f93940f14f1eef42413e8b787b03aa52227b0b282adb6e3284c6117a8661cfb3f101e29e1305fb354a1de8485e80e884cf6de104c2ca6db75fd03f37e10c9c2ada7fd2dd8c7b68afd1e2710f1497f9))))
(br 34
(br 48
(k 6 11 0x131fb2b6bc234849427909f98da03d3fc4c426483ee44c926ab5244910928af0f1089f22648853d46d0fb1ec3a927e6123fa11bce256137c1ea569251a6f2543d1)
(br 37
(k 5 6 0x682ca3e617efea4728fe89e7fa0be5e2dfa20a8bec205c04355f6fb76d)
(br 59
(br 132
(k 6 10 0x9588010b02d26b40189e397e2a0193db45499cc6db6e2fc4c0f15f8a85fbf1728bf52636d1fd08414f3c590d1a610490b27bd685fad8b25d1)
(k 7 11 0xbe03c40109cc8297c7cc299ca260a37c1c130f7b0057e94df00f420a5f6d0d4be4f0feda8413fd6880f107e500a189f61f51fe95a369226a388a8bdcb1413fd14a5fe41105b542151fd0f15b5fe128da067fa1fde5003356db709))
(br 169
(k 7 14 0x5f0463ea0108c108188c74031e3662c4fdc0ddccc8f60982a489607e8e97c841f07eae64694df2c415b45f16f8e422f496039afb3f967bc929081b5f8bad17c278193d44a431a346946b6d616f30c234f0469e671fdb52f4378feb380149d143)
(k 6 9 0x6de51b4bc44d1843c021eb7d28c60914a26633fd04c7f6f40701b3d5a6106f108ab28c6da7fa2a694a917f8bc5b47f53c18e947437e943e60ea9431c403416fd1)))))
(br 132
(k 6 9 0x528337a07ac6f69e230819bd3fd5bb7e85bbfc80e03af004fd3caf676d0bc4c64d00cc64d490bc4c64d02cc64d491fd130be6b17c74061ac3fd723ea17e941e21eb1a1acbe1ea2125d1)
(br 188
(k 6 12 0x2f400b6a784c671ec2b7a055945f6db72dd7f44f3d8f63fa31802ce6db7497f909c6dcf116226820549a549a9fe8da3f216282151f9054ff43dbf46de504b019ab6db8be035e0d487426d19)
(k 7 12 0x8ee6cc296be351c26c68428e5f87f89113689a23226a86be94ffc9f101c0a7b0f1004f61d210150f0ea387cc19a50be6adb236e1ef1c910289ef2029ec44d1070f10758d243ff03a3f21fd0029e0e8fca3a4da8b95f0fdec46af91af64be5008423f52aa4740c92c840c93c69ff87b5287cc37f46943e61e2631d4943)))))
(br 62
(br 110
(k 6 11 0xbeda03a166c3893cc92893ac8c420e4b2512455b90ebb9248ffa38f6963296600d344a8e2201918e8499b26cbeda0ec213ec2ace056bc4f2fe89f63ff0b3613803355f6d09)
(k 7 11 0x104544e07b4a1e8747fe145e2d61bdadb46f077641d3782501b787765af440d63fede2a278873f156f9054bc5942512b8e4aa0a7c436a78547ec5e2344dadf2529b47ec5e2bfa0542526bc4fb199b))
(k 7 11 0xc2430bc47faff20fc8beda3ab38ff843048ffed95e2bc24863f254a781ff2aa53c7ec4f5797880fdd2d7803090bc585266c209852401b7cbfc85e27edbb24881fbe53957e3e45f8510f6c0f03d3c21d2aa47443db3f1d1))))
(br 104
(k 6 7 0x9b88d913051152b057666d34510189a5113338a99f26b280632a683d4032b17209c919465a52bad6f59)
(br 108
(br 78
(k 7 14 0x20c2a59d0c338f981de804019e8c8e82f8a60c547a4e1a8476fdb0162937c7d8a8ce018ade8470f5294546d67011311c860066c0ff0f1093783a0507456f4260e9bc1e2ce218879e21ae413092b2f50119f8a95e7a434f3f10de7a5e8de4f3f1153fd0de0ff0f12bd7b363383fcbd47e44f1e80767c1f2ff29e2a005bcf382516924a2305d965)
(k 7 11 0x43ca8641476c7c0103e6f4547a02a477a1df0a3e602ce2f61405c3dc7cd522b060f987b52323a005b428cd9b47c1b455bcf49c01e34a0e7a1b4146f02e3a86cf7a20c6fccb6828120bc29446fdb670113))
(k 7 12 0x1d1a03a3594031d4d03a0ea9194850c52a6c6d134d1c401c188f5bb134d090a9528981f0f9d99bf4aa91dbd43b10155db090d944383c42c1c88920e9a015358432c1a189d18218bc41d9417a89561492892b233601ebd7c9c43a1494b331d941081a654ab32fca8069ac26f9be53dd9be7e23e6135731b66a9431dd1))))))))))))))

set_option maxHeartbeats 0 in
theorem closed2 : ClosedState (140 - 5) 279 (0x440006100000000000000000000000000000000, 0x11000410012000000000000000000000000000) :=
  (br 88
(br 117
(br 156
(br 171
(k 6 11 0x3642108cf0411a7063dd214b02fc6704295921e31c642772375085c6a7174fe0f974352ccb0a62c7709e7fa31ec9990a4d682175259a94e2da581e6a10791b0d114999)
(br 163
(k 6 10 0x490e861370f8841268c84249666c612c25026506f821b848269666f612c7e220ffa63bab52424492b1f012b2192175)
(k 7 11 0x8c753552c44fc60c098cea7b18260afbbadf8ea1d1bb7a7b4b1d41215884217749cf084757b07e729e5e21952cd5109dd243dc347d6c653a8991bc587e4b23630dc1ba4e08230d31a58426372ba8d863271d475677313cbd7509e1a5ebaea8fd8bd5fad9cc3ca843594bf43abb813a60b432e7cc99e67f08bdeb424752b492f1f5d)))
(br 161
(k 7 12 0x43ba81d0d0879b0ec3565d51c20ccc15651f83a32be0757d8c817309216058332f3b870d6105a22b282ec8b283abe32a63b9fc0b61083225a05e986ee8e60cd4d027e398c84b8d0ff6dcee1a0663f651cc654c2cbb864306347f4834ddb999fc3714490a956ca2489e421a5a0222f590dd325)
(br 171
(br 196
(k 6 12 0x18e2f0341e2fd3756926603ccc1d99db9dcc7198110ed1cc161331371edcee9202256319d9990e296e63aad24111d936ca425a04435423484406e3e293d94872fd3)
(k 7 11 0x1e1d4ec229a3a978350bc469c0f2320d4fa621c34f65bba1e75439872a8bf5bc1136f61e06af77e0d4b18e2fa9a48335ba38c72d99a48375431ea97c1ef14c68f7e40869d8b732ca079fc91812f61))
(br 176
(k 6 10 0xd55d03b5deb469287f51ae848be1d8845aba2db08159c276b7220ec56b6190be8c5aba126603472cd549ccec4b01f99204ee451612b60ec5a4a0eea41a2d095d65)
(br 126
(k 7 13 0x10e760f8aa768e23a2f7421eb5331622c34275ea6c1b0e18c5736aa3a8497531ea86563551d40d3ae997ae8f82e9583c2e9583dfe5242b5b0c8554900dcf13391a301a75492d11c15a0d0e5d0d04e86443e55d33b0904c32d3013553b370c40d4395444313b539f89203cee3443d088d3b0dd38b25)
(k 6 8 0x37fc68ac34aa1248410a48425aaa43b0928261f026226a01a56c2099ac383eba1eefc49135509))))))
(br 113
(br 162
(k 7 12 0x5e8e01c6806773d8748ca10ee4b239708c233d8749d433bba0693c030592e0c01692b667821189b03c7138eb082a8c8b72eae1de5d35420ca9e770349c0e745b02b2f917664110e9c9d85d3b270317542961749ce13543b72b646136efca16cbee0c1256edc5bad9f89deaca5054340d77974d3309)
(br 82
(br 157
(k 4 6 0xb830e9340d194aa3b8e07c24218341)
(k 7 15 0x2b426a2091d694016667543ad1d866130ce6ce51d7b4c11f270303e868329a775c27048670675a5490cc513abfc80cdfe40c945f063ab28338330416759b02c3f619888bc9c7cc274eeb86675a59905f4633086938230a2c2443750d0034d8f83361995b09ab609cdc355b99d711619b0ad868e80b0d52af8820182c1aa5337b))
(br 62
(br 188
(k 7 12 0x180d272a8e97d5204d1388998bb4e6e0c133030cdaa2f5d2841fe7f022a3c133435b07b33c1a91f1362d24a30d4961a856ab461f8ce9981f5199a19082640c84766a08c9c5b4d8b8d)
(br 100
(k 5 10 0x332385805a499a343325c10464eeab616c9c74118aa0b47337b)
(k 7 12 0x16c8c038d0343a7b270995b5da10ba4e83548771c0d03a4f8a25ac8a10d09d765c1dc77f043821ec3a3ecb07c852450bda5998032eaaf1c4b1fe998a146a9906a90ee384207f2423fd26f6527043a4b33c5096460ec5f7527e611807163862cbec971a07e221b15437ce0fd6eb4ac538b499725)))
(br 52
(k 7 11 0x2189a1997d8e9d4be29c943343371d6a404998331d2769da4337f0669619849d5648412c941d618f93a8164cc84766a04e6606c226c584c68a60cc27941799c19d47f3a8ce6c19c19d53c4dc19d6a40666e4eaa1988b218fa6ad8e869337b49)
(br 32
(k 7 15 0x66f607e22ad23a2c94cb45a18271d10c05de871958f8fc163e66782c2027bb09c748f23c7e527823e6612b605a2c8e1984d48c1335f09f825f09609331d27e8332ca7ea181848667364fc1096609290ccc77141d9d21144ea268353c1bb0875038b0ccd66c5d609d6a46099af83f3099bd837272f83b331a8864d8b5b1d8d)
(k 5 8 0x60998ea60999a22ca7ebfa181fcc6e0826cfc4cf0494c1ddc5066697b9d))))))
(br 115
(br 126
(k 7 13 0x9d52a48348e19d1cfe5729a88b13b90c45a492a58b1530efba179d09e514d3b82024ac6a238e41305c5d0f9a49fc8e4e4d86a894307a66e01fe9858aa6c34570768e34eb62d2469a3e6c183b8b23e0d48159de7506a7dd03e9e3b46a4195a7a6c418ecfdc1aef3a068a13b83d30991)
(k 7 13 0x4891d52812446c7b306050c10cada6915710f942b92a469c9183c716cad548f96253e983e865e1d4c7234708ea5944b0965ce92c4b12f34bb3a19a61f27574ec259e8a5752fb4d74ad5e840d978762e95ab8ea03e566e6719c64170fb5452ad2f43144925688d1d9410dd6b4c13a95abad861a53691c5e6506dcac17f5f016c172c08772f9d9127))
(br 110
(br 126
(k 7 11 0x74ee11ee85706a781aee132200b0edb9dc3496a44583bcf1a2341d9123dd07e0685a4a344b83b0d1fd55a4a362c4bbba348c9422a881f45a4ab837b9322f147a78f81d133b910d095b)
(k 7 11 0x16d5c0b02c844608c758404cec0c2bc8918482530858a7973291a5d3323a15f194498320c972211a1caa0e47ea99235b1d06d165510842330425aae4583b1d6103019db9de0d242d6c0ba92501ea2d5bddc7))
(br 105
(k 6 9 0x6981f2b8164d8fb2a880f8c8cd0c7407ba2cd30b2501ee7e06a642c0d1f434b5b16c43458ec4c434d81289ab9974cc45b4d91ae89a3387)
(br 162
(k 4 6 0x474e0ee9866118169e960bee7606871d61)
(br 157
(k 5 7 0x790bd347108148ec8d743b8a9333616a21188716871d)
(k 7 12 0x8b25538960224a8f4e060cd2dcf470365fe3ba282e31167166c2d15250b0233b08c6c7f8b2507d0d0e3a2785c437706f16119f81122c96dc8bd32dcd117ba0b821d517e8f9ca2286084d3118867ec927e34cacd3470cc842c08a488452318b254b1bec1ee12c85ff421bd047264b8972393b710ddd84778b1d5b))))))))
(br 95
(br 176
(br 159
(br 117
(k 6 9 0x17937148468497b84e6e4b6303cfa630241e07c6b2f6866c4da8cd89335e4944b4995225258975fa321492d6c810d093b)
(br 157
(k 6 8 0x148656bb51c537421fe841dabdaa885233246d4b14dd08a617b9f99dd1a3ea509d848a5e9287b4d5218a1d597ad28433293b75)
(br 162
(k 6 11 0x3b429b6d882fd0025a2a4bb1c4faaa60b40604666b896c618c54296b1f50cf5414b6834ee75dcb50044bb5510ddac3f7ed4f0ee733f700fb57918fb5b463719b)
(k 7 14 0x25c78b57f790b97f12f684a6e3f19a25ed1f87ee6f56fa0fe6e4f1a12c9d6a423c8b56d3f9c8796d3fafd8f3ae3998cad39890043eaad259b0043ae39cfb446b9a8a7883533185e094dc9c17b6821ad2d19017706eae7f07edaa16daa871c4d530aeea5173b1))))
(br 151
(br 170
(k 5 9 0xa63cb937019370105aa61ba7c98c9d3b27770536a53b109cea4c802b67b9d8d)
(br 162
(k 7 12 0xee7b06c083b773184ef63b9eca41ad3f1c3674288a276650a99ca42f0db51da6e16f1c76c7bc85b8f15691e25f2069488afd82d271df1c1d265dc04ec2d638993b01651a53a77635305b01611769e9b01b0612e7ed85de744b10b26036a25b8c47e1384c46b709486337b90933)
(k 6 9 0x1d034767b372f80247802423a09d4c14878bdd1f6abe0a40094eea343c712f70964e018f7b61)))
(br 179
(br 111
(k 7 11 0x1926f323282fb2d52994da7e0a077375f12d2383f536d7b1a43214bb88e2a051d1032e1b9651e5a1bce84c98c88e8b8112366594f63489930c8968e808c8b29eccc290d36a26644b47436d58bf4912d65050c27e1c99a7e30af8968752d63985b4914091a396199775b)
(k 7 12 0x2d41d9d029c18a66475844eba9f89d8d8b3981d6b061830ea985a168eac71c5a8eb1ad85aa105a4efe122a65b6abeae13a8b1f9854d6ca907922635bb51ca298eac425775bc71638e29afd0840ac854e5520f2d45d96877341692a5902c3095b056504a0a02c18089682b0c24051f98f86961fba891b5298052d6184af8120f6b33))
(br 127
(k 6 9 0x548fcb42dbb179523f7f0b2b1810740854e3c3ed407bf94e85942f09d42a67f570fc7705e44243f74a3c0a1f92e8f2d530f33)
(br 183
(k 5 9 0xc2750ee8b756691a8b2d6452f1c1d632a5cc4ead43a1ea96b)
(br 147
(br 169
(k 6 11 0x571daca0a8313e43f71f50155f28dd54b0b157c715d6ae60efda993ca182ba8da1fb8be5aa793551a229e36bd91a2f15a998da0a0884b5a1b637546a98d3c48d11997701)
(k 7 12 0x289495c742d55c66992f90e7542fb76944a45acc98eaf946eaf4e1a2c14e1802b18b15802318cc2701c399370735f28d0e4dd07ebc8fa83b6be597746200944e6646e9fb805770d3a45f73209ca44f339377ac19c887ee75ee899eb1c97dd7bd7c8731baa3b408bb969fb98e279b1ebe51baa3eb866387cc27af92bac475ad8b4b))
(k 2 2 0x1da9)))))))
(br 156
(br 170
(br 104
(k 6 9 0x1dc213f9dc933b9f9a7e802692c9dc0ebbd68590d33802ee0601564055f10040a3f6b55d2d084ee2fd99c00afd8374cef3f2c52fd)
(k 7 12 0xba025a348590d06e99852480bbaac3b896b21a348221f30abb8096e3e98421a485a64a188840158dd842d25fa718bd5620a5a484b40b5b4291dbb075322496b4d582fdd8bf9e2ecc87d524992193b531c3723c22374925b181ba48a73c37bbb53d8835d9fa92c831ac74a4d4318180abb3200abe6a50815747b03ad7f))
(br 182
(k 7 14 0x15540174c7302eaae81a0618c02621c4be4cc388f202625d0e3da7905d51060a169995aa80be754155584dc052f86697c9980cd8ef5ecc411055507eebd335d2e63a47cdd43303f40702dfe7480de4dd07ec7988cd5f39cb174635f991ec3182aa9752c1ac474c5fe92935)
(br 185
(k 7 11 0x15aa3199b8f328f5b32ce9290ea15050040a535aaa05ee2b055502b491dc5f6c7827512666234cd949966925dc056cfc027af937fea8295a5201754e4d5159fada587229188e20128803a79614b5b5419aa9583f72fb158be4777f052fe6aa70337)
(k 7 12 0x26d3306cc899b55f18e72963b98cbf1f8623cd5cb003aa561cd2c0f72bad76ad97cfc5b00554391a88d7b009fc7800495dc5a660098e64332b23cd4249282f94909094123ea248a46656aa6e0a5eced054b61))))
(br 111
(br 117
(br 179
(br 186
(k 6 10 0x52804e99a84a7e6998439929fea841e99a809d355094fcfd4375d6d0e4220f0b51a253f6534cd30f03d841fa87e91cd4d3551d)
(br 181
(k 6 10 0xc9ae2d0429924969289269eba940887947de192d090aa92c2ee07864c6ca04b0d165e878d449551d)
(k 7 12 0x1570c750e9951c3b969d424169cb08c36d30cb4c32aa3847552e9fb9322abfa8ca4c8747cc116d0f39d30772dc711a22149cb0829398b0a44952bb85aca7e6989927ad786692c2074ca6dd3c334e2c3f55291e23f56d329f8781cf4d1c7739a49b89272aa0782fb73375d25)))
(k 6 9 0x25bcaa83f5371f96c3baa96abac62a8ca1d2b6b21154c62aad5ae2c19a8d25234acfc1d4b5b1b438a59682b3f513879a60905ba63ea1252eb5bfc2d7289ccd3f155511))
(br 107
(br 96
(k 6 9 0x371f878a84913087748c78fe5540f99691d6c44353085ab616a74ca0fc4e1e1577552114a0796b28aa2a879843092d28c3062c3370f106a2909214fb2d773b)
(br 110
(k 7 12 0xab0773e2a729c941dcf8884ad7605222369da6bbce94e294fd946d9d29cc23b0da22369da68aa3f1b43d495de5c259083749084fde41ba491e7e2205f61e53d20924a2b370923a6d30d2cd91095817db4a7d9b7a43c3f5056da7e11c87a4d4ec1fe93febc244ed161e08916a73b374903074213712ec11f33fd0c3e111ad5b2d)
(k 7 9 0x4086a8b030dc210f5506e1e216ba85b02268b674ec3710821553b8433a766986ea710ce818a892044fdcd435459840c1b81ba4c24e9d5b40f1da4aa84701f6a923a238420f12d9d1529)))
(br 97
(br 75
(k 6 8 0x4921084a4210421097d8f9b94442eaa0e4b404a68ad245095a382925158d30f5470a4b4dc8b213b)
(k 7 12 0x5bdb29855dce8b50c26e2f674ed35a6ac1590ab41a487a4a4bf401ec2526e308deac2a986b6220928e5616da4e5d9066ed342bbd0a52cee44290eef43f9568a52c1d8fec5909682db6e75a69a0f5072764892491248f9876da30c44765ab631cb486b49d1023e66d39930b6c209485b49113a5ac212b8e2d2461078d43b5b992977))
(br 147
(br 82
(br 49
(k 7 10 0x9d6e8893a5e1d4b41dc8a2c443b1a97811271c716149097d85d5424111ba5bd3861d84c9c9d8182d53044cfa5841169e62c936143941842525b8fa6076c32e3087a81985065a41d81e096a98c218532309d94968be7430cdc9c619b8c32d39c13325)
(k 7 11 0x5d185244b0fd0232f720ce5cefd32534d5c0fd17e8ef970cd8494ec61939747e1f8887e272f027253705c443fad01ab82269a74bc8b31f0c992980672c24a76da4eb0c814e848290a43d74d3a4bae047bc321864e229f60ca23de568c8229f75f200c30a492f78c2044cc953ec12d68c9d8c1ef1b6669f619572d))
(k 7 13 0x3f2113a421b83f74e2c129084b171a1b4d42493c2dd3398b2654a761204ad2973725db40ac99253b3f122562d11650fc0b4849d8d3f618b9560f51686169158b6743f65114f5303f1ded81d8495c889d644f6934cbc69ac9a4b43b1a76bd326488765a5ad593cb52ae474d94ab42a4d769b9d33))
(br 162
(br 82
(k 7 11 0x4212618f154618f39184220b74c4ca34c6749d2acb54c16e98533a4e8b54cfdc16a985ba646ce86dd514e7a9c9da68374e426242d13ad66133210225202252727ee0ddae6dab0a633093096a483746be8375ff86efeba62fb0930cc9d818619d87e843ba15484226a84570a49485d2fb0bee5da74a76122946a7603614b)
(k 7 11 0x15a4ec78b84ea9556147e224e8b5745ab2a74542d0d30a3f1681f303936d0b594855da4e74cc0472b3744ce8a830cbc98b4936d4e99cd8562644ea4a64dc7f570ab4a4251a76268563e64281d94a397a9683fa5394b594541d818b45e1dc9869ab6533d3))
(k 7 10 0x2d176761dccb5c5aba1d8253ba514a7692e61360d1a41928844d094bf4627630cbc41e07969065e93336d0426a8b1f69c74bee1822852c8b46d16ce8556196998aa9a122a8a4609dae839a75f10854e8b4900c3b5d992577))))))
(br 151
(br 177
(br 170
(k 6 8 0x6b2d092a65aa358d34245a8be2990c78a7b83b0ee3c4744dc19f501ad65234cecd6315fd3ac63b98e3a5f538325)
(k 7 12 0x122351989ce2067a76ad62749c4e84998676ac614c9d8e0f69a6b318484d1d18deda68f221ac27630934cd33f70c6c74ff49250f66606474f6a68eaa761082d35938d3b534c9cbe44d7f0902aa669884cd1c751d6342d1c4be4537f0935063277727534be024cc9a8f2231c9405a92122692a982a1a03a9aa62686a7bc7889a7fa93a711))
(br 170
(k 7 14 0x185fc749605a4ba60a4943dc443417272921269a389221250765d9302a721c9d949680b71524971ed40e524941c82525629aa61244b8eb063534084ee7276248e4498d11252cb1ad8763f83b5349809e3129496daaf8638d148a6291286a532db50ece263277b)
(br 179
(k 7 12 0xc70f6624e18e76349d1ef4c07835f4436a8e0224e0b5dc3a270921ef69aa6022b666276301e6b290379c16cfa8a54c6b3199da848a63191ea6b1012a6eeb601a53c70723eabd1681a9b6ab63a29827532f747af85b2d01e9aa6637b611ec2f8cc79745f2755)
(k 7 10 0x8229899096327051292d1985614968c6661214f8c3229968c6668f6a08fba31848887b632114c63770a4423a2289ded852c0bdc240929910c6334fdc948eb63191cbe13424a4d43ea381a33091c2125214df428bea383363034a633b50939911105ee1547da91e4e5a9645a18c24ccd42d0d6630933912189))))
(br 121
(br 159
(k 4 6 0x99370921086a44b05)
(br 155
(k 7 12 0xfee43f012fa6a6218262f647a99620d0648aea478d4771c9722c2686a444f68098d23734d412494acfc3e9685a722501327da12c682530e09d4fd12221c857c959ca487e618d4b0502d75e483a7222074e63d126b994991420a1d35394b91)
(k 7 11 0x1526b0445326c46440d4b54c6e1dc8e722992d4823238e02d6cb14841690dc9982b3723c84c5ec9c168a83f2b04b8e152104b5b17da1ba25849ab7f82b2d074af1f87e3f5ad2d5315110555)))
(br 181
(br 101
(k 5 9 0x1cc013a676ba3baac8806e5b8ea6323a06996ac9fc371c0acde25a4a07675354cc1735b)
(br 96
(k 6 9 0x9d03bb0c34956ca11dc374f1cc30fe1cba43ad4c3099315434f2d28ab099330c3f872e96aaa5aca0b2aa5a750c24a2f0886bb828775563)
(k 7 12 0x6e8a50e9d84a9aa8d3095d0a71a0987910946a5d04a3be38d54c09755508d7f610763531148767f50d4bee91af939092348b492587050a629077a635055504a0a489231a6206a0a5a530ef60e5d4563548b743b22c3f5ba8e22dcc0d03ba62d7f2ac7f31750513a418a4b4ecaa3545a98480ec351a492b3f0f292ad8b255b)))
(br 126
(br 177
(k 7 11 0x8bd33d1fd4e9d34d1cd51e238447e07f0e9ed2494ee2c3b8b54c531d2891a12c2b61c87d42958958029fb8e47d4332b1100a29dff8c9a6ae11da62504829fb81d190747ea319d75414e4ed540a60569c59282d52a996c124c5cf4c3505093b5d)
(br 162
(k 7 11 0x10e55044fc551325c9584c385602554e446244ca763411078bb321aabf2627ea03aa65a9d290913b4e0161caa5d092d544fdc39e9832533994ec6ee0aa5aa633698289d5ff93b8f1a02a388ec202aa8e9c819866bfe128dab14cc25a0e984133a69a74e6248c4057d55472b3b)
(br 117
(br 179
(k 7 10 0x1caaa38190e557b70c1f81e3f78b0fd0b70c0e525551f4c3301efa8d2b053d62b16c19d5f5a3a34e5848d158e672c30391549553084956eb01f8b1a1681e097fd303d8669e2824aae2bb83b561743424d58495577532dcf114efe33093060f1ff0714530c2efd65d9dc337b492d1827e55d3af325)
(k 6 9 0x169a6ad250e452aa22308127061caa4a227e09734120261c669bfcbe5544624698a4878d39052391a45a4ba75a998b))
(k 7 9 0x4958446a18c24634718c0953613b046a9b0e09d4fc4714cc71a16d688e276348e72298a63a7687525a64a77160a6c27603149253b8b1f8239a8fe753f5b04b8253878d035091df04e955530453fc173297b))))
(k 6 10 0xdc2e924240f473b074331d8462441938cc29944fdc0ea98cd2494d34737550e6635b0cd5429d28a25b2aaf874ed840ecdf4ca15f276345f613f))))))))
(br 165
(br 156
(br 127
(k 6 8 0x3b62188fa37a6699a61d6902d31a50d6623382423045d276b318c61b057f18c1323a5f64c84b19080b011b33)
(br 107
(k 7 11 0x1554442b1c5366b008883fb5999a677318f0777131033712c19dcc7c685f6a70632fb310148b4f7a004c405bfb1a59a60b1dc19c9b7f881930cddc54c72c845cbb83b5200552cd0ff5c9dcd340d5b6850deb98279984b5bf8c30e986da022bc9e1210a05b4331d6b2d29)
(k 7 11 0xaa07cfdd32020aa3e026b6d3f8d646a3cfdc285d47dfdcc1f03e4ec600424560088aa8c6d6318043f9d56a4e0f80aa829330cd8dac847414864c6512102109b56ba9099371080a0c1f730ee211f0251a2590d78ffa64e00b4cd652358092b188a43f7211f05235908088aa8045dc04a44b05aee7101210b05)))
(br 188
(br 121
(k 7 12 0x2a80f3037b028721c888227b032e9f99f4259d4228f1126206f60967ea5d87058d063332f902b16aaf48c71f721f08f33633a8e81484cd1b8840c66b3f5c9004e47c374ac73124b11550225604724723e4b8707c621105f22133638f910ba423914c87a1e9a9)
(br 111
(br 193
(k 6 10 0xc6110fba6bd4333683321832ebc8a65d2fe683b8f2660beccfa45642c61135522211f5b38c10e4b8f5cfa3907d347de929)
(br 184
(k 6 9 0x7f4c699d96ce41be98843e948a83a7b5334c633a909981821530ec9110ce99a58fa3d86d633321e9)
(br 85
(k 7 11 0x7531922d3833b18ce43190829211f030fd43da9842669fe3d97c3ec3b358c8224bceb0676108fe9958d66307defa45b20ce40bccead3a458d6429fe063210f31f5b0c818ea7d0ee346321e98ff122393b07c0c2e9a66676108f9591a21e90fd)
(k 6 11 0x7656e907dcc1f029b20fba49726663a0841e3d2189752ddc15ba55f7a62753441ce95c885229ded0639158bfd276fa3a49efa793a90820cc466761f911f4f275210fd2d))))
(br 126
(k 7 11 0x14c0a0ac5a762656d4c25c74337f5b63830770188eab221f51b32b6a6264ee7f5b0ccef22c61752c149c244fa0601ba4be2da3ea451d4cd512cfd41448a39b48d7f637b1ed6a20f4db43dce907a68e0a5ec0a699ec3727277949dc15b7f73)
(k 7 12 0x6d0b5fd3ad63f8c2c9158645b2f9d632702d7b02b4f3ade8fa3a90968ea884f210ac5e37d3489edac32457829321244645ec76a34cd348a79225f6a5324446bf9b87c9d488474cc19ef54823f8fe0f70ac3ce749c4d9ee4ed4858c1fcee0c87273d810954749c477b634b33))))
(br 192
(br 100
(br 60
(k 5 7 0xce20116cfe4011c644b65618c9c025e044044f5333)
(br 81
(k 5 6 0x735b14ce70e009cc6c7320c04ec3b5496c5b4f63)
(br 53
(k 7 14 0xc4cc5e17b083da5807245fba04ee249808fc8e2012f1ec21e9309993441803a61d4d26cbc6d4d8d617c38e9f88d64d9523b1e0ecce0813f1b88bc3db199935debcc09dc493011f92258a43a79d534310ed8ccdbed7cc0cc840c3b1ba446c009da6e786d611b8764c9490e3b39911f50042923d3d372238abda61d9b932423a44802671fccca6298f7b2b)
(k 6 8 0x36a7866f61101022611f9044ac13df3c564217d92c44cd8c7b0bb5e69b59ec04084cc4eb67b631fd))))
(br 92
(k 7 11 0x66cb21012646c9a00d64894d7d07f8114d0ac9a7f5f1084567eea96e9f989a0442b3b05010c5ae3d8181149999d42f731b07f2318b00431499fdcced373c01dd470043680f38756b809594202ba978016d0025e3a07602da3aaddb63b260d92ddccc028ffceb0e47c58da773f82773008fd80131a53b4d0fd)
(br 84
(k 6 8 0x44a687fb70eefe9fadd3f305f617d8dc487fb760b0b76e418bd89ae61b4585eb19cd34258c4bb4a6d013b0fd)
(br 164
(k 7 15 0x3dbfa68fe089ecc67f3fd51998e20ea68054d7f40838b183b6d4c97d80899110f1d63d9fc88a599d5813477454c08df9b42f81eba2b753045a409f6405425e3a6627844a32f8109aa681d70148e96c04f6672600c0571c50fec3d8792c441d25b199bfa3850d8b45fca3136ad4cfccd106e9aee8103a711b4bec041e93004113d98cff5dccc0538851734d7fb9)
(k 4 5 0x388ac5efe0b9877b7153)))))
(br 184
(br 92
(br 111
(k 7 13 0xbeef55e111793c3b3d9488415e79b8115b03bb56d4e9b87885a13c7c178d9db9820d3457469f1756d008d79d8d8e8285a9dc88dc423985a423e1265e2bb50b60414036fa5fa93730776ada0893c741b47ed779e08eea8e74a45404fdbc193168e8ea5eac8b41b936d33)
(k 7 10 0xd60fb981f7312ceafe0a3d8521f07cac321b5acbed40c17b9802b25f46407be8fb0ac12fb50ddd46c2fc156cb502939ec3a4f7079a4b0bc9e7b13a8b9a6808adda43fe2d1ae4c74b56d33))
(br 212
(br 100
(k 6 9 0x18c022699ca6a90456d3c012846322a99b044013b0ec366e0079e5a423a004ac012d044291fb4d7b)
(br 108
(k 7 10 0x26804050d80c7b4d7f00c023a0ea021fc553444051ed341d013b07a3f87fafc5f6be371bab00a5a73448366e0082b01051354cee4429818d20234e48a6228086c53005b68c03cf2d21)
(k 6 9 0xfe0144e38d09edfc0bcbf4cf22398160a67ab81344012b305a29aa6c2077220ca4eac5ec88ac08064d0037a45817b1c40249864015b057509ae23d87b112703205821d01532d)))
(br 182
(br 204
(k 6 8 0x13c25b886b39011117e47b2fa7a87bbf53a6e57cc2742c04069e3fad53ac7c62742c0601e28394b03ed14449d63c9)
(br 108
(k 7 10 0xf5c9168c614d8c750f5e303d72464b18c875513596818626107e867ae4441d378989fc968c22d3a98c2997a98f1b2404c912d469ea0f72e6446b27972220e80496c6c26d93d5021c6c6fedf649d187e8757f4e8c6a35e9d57e1c83dcbec0c5f1bcf33)
(k 7 10 0x1d01ee16294f0feb93f928c01452599888a61c78dfc0b076f5464b336304b1fd5199866639265e8c6978266be6008b46333a30fd07b0f9894c0418809fc98e18809680e8058c637a4533cf9d)))
(br 162
(k 7 11 0x158e97e8e31d1396a980f72f08c097e6d0567600b852c74112d003c3266605e365f607b9d99e5fd0e584330f7110289592c04678ea69d844c6d414eb46c23ba0741ee76384be4523fb0bed8c22c2074eccf11319d)
(k 7 10 0x14819bd9baa6743f8fd4723fb4f0e2fe4d0b4cc440883ec117b37136a400ba8017799b1adce802a6bf823020e47f69e12cdd8c4d258bf4622660ff9e9a3458a319ee3e64c11b709b9ea31ff339dabeb)))))
(br 168
(k 6 10 0x478a4d3557b1528360e9b9a68761ecec7252088dc52961983e616ebb81153044cd7c7d373741129be94f4808223771)
(br 164
(br 182
(k 7 11 0x2d57ce947b9805b535968044b54c7f0654d8c9c6b1acc6ce264ac631916a9da818050b47b884cb1b245b3a811acfa4ea789d40a7f1879044fdcb4da2a521c4ee0ee44f65b020a0522722e88bcf2460a04bf53a563d9e47b4f37444b54c045f3586d0135a78d63893dede49d6783d81878beee4447b0e82678ce674933bdc8080fd034b6333)
(br 190
(k 5 9 0xfa883d818047c765f604b7b4d1997c5fc28bd9fb948004ecbe042b7f18c01eb335f)
(br 186
(k 7 12 0x723fb0bfa08afc97e8b50f70fa80b015a87f25f953dd0f2a7c65a09e7b3f7793186327c858f697bb3a0b4cc050f8e4fec19d5a758c3f6445303ee26d9d0527214bcdb85e1fa8887b4b79b13f317c0a3d07982d5126404a400949d84c80949b817e654c8105013f7d)
(k 7 10 0x6608ad8226e07602da71bf948293b018112d046642d510b23c511171911fc7f6008fee3c7b09d6d2901790dc918f17bb18fedd5c805bdbfa681f96e7ae4cc47ac0f6a24e8fdd320252160ee02526e0e67b4d274da3f701293b7d0f7))))
(k 7 12 0xfd267742c033e888fa7647835cc85807da642c014bc9dd1101fa02766205a02221b05add31535f1f4002d16d38f38e674fb966e1edc43619f0aa38100dd2a675010c7c90131d462d0fdd31465a0c607c6179e4899012dcf9d21)))))))
(br 179
(br 81
(br 117
(br 161
(br 196
(k 7 11 0x335ab08c600524c100c6bc958ee7d31a343b869a6026f8e1f4dc430211aa6be205a79a0214e7237669fa98ab50b0d14da60af06d5cf3c453f5b4c40d596ba6fa15802c57d31908a76d1a602a773669b9a67f55c6e7b892cda9)
(k 7 11 0x40823810120c02ea2481fb2232d2724750e8bd466958be45f4753190996b10b6440b79c99eb010e93237cd7d23b503b6a669e45e027507701758d18e817da7d32d45f533e83fc19fa8022a00bfc5b48d99230057a1fdce0de4815a978a76d6361))
(k 7 11 0x3ae980d7516d27836a1021b066b2d58c813594ec646ca0358230a38952425cd0c6ca3fad4352c5d2f83412aeb19ac8ccc735eafc3aadae887610ff065a1a9a368cac63febbe0c835504b6ad31682d755a95877ef815d01))
(br 127
(br 111
(k 7 11 0x5a4a16918ae2f0d264af0fdc8cb42d0d13262169ca4c970bd741bdeef020ac1fe47b50c1b54b84b7ffde11cd2bbb501b6e91972b036ca1d612fd04aa381046a646c8e5d46c2ee04ea55f7570bfc9e3061dd7ddd24ca8a0cc41bc0804adafbba55c814c8dc9e2ef83af0af2e07ed5d46fa10636f22d43cd7644128da8d0aee461c87d41092bc84aa577172d53)
(br 105
(k 3 4 0x14e165395c5d5123)
(br 99
(k 6 12 0xa71b08a092d06c11cb9157546d4538cc5c038316246a7418244ac175e235f716dda05c94dd33d25aae04a5aa23ca4a351e0ad069223dde9e5c6d4c25dfd5ca71b73)
(k 7 12 0x746d631ccae05a28fe57530724525072ae12bae50465784ab9863e91825ac2be5d5c8aa25a158299590bf81fd08b3e65fe2f5212d08b220b644bfc8b298561a5ead3470c631c88184b0f041b0e44891ad88b578f531db5))))
(br 97
(br 111
(k 7 11 0x555c3c079ec8bd54298348c5e362754c1f1faa641e71e13aa61fff3cd03cc3e1fb036f7545c0d18866a5dfa84732c3170ee1e6034eec34597fe682edaaeb619a2b1f171c62b912a989082d53034bc10ab988458196d5c0d1b2301b2fd0364a5a1fa847221b9d532d4342b1f1737)
(k 7 11 0x8332803248b4daee4e19a1e844d04b2e2d572442b929b818370e1a15cc31f151e9267f0d0062ac513a8da8771dc97140697eda9060077eb6ae2586c91030d2d2c40d2fd20c1a5a17ab64f3a9a0612d4d2d55efcaa870468b30ad81a8a98372d6282d33276b))
(br 157
(k 5 7 0xa2a6ae31c18c7a1066eec6ca6398f4a63bb868a20b0247cba5a87ca7627773)
(br 147
(br 111
(k 7 10 0x5a1aea1421a6d976b84e05d5db4991fb296a98669f83f2d99532e897536d20cc61708197a10b3bc5a9fe6ab86d281e20bdb5774c61016cd0d184bd7545369824c25fa698572d530c67fa3197fce9289def30861a3812f77)
(br 113
(k 6 8 0x3283436986fe1fa2492cb85d08d3dfbc912b09030cc81b28fe75184ae121b4a025b4c72f90cd94512777)
(k 7 9 0xb1573fdf8ee0fd87b6a4e0bf6fc660adaab97e5f88d941fc952cce8412cb5fc977520c12c1859062d57a53b86e39420164a964e3aa0c7d364954ab12d5720c4196a94ee4e0c3b38283574d00c58ab89db41753c4ae4eee5080399a502c729977655153)))
(br 92
(k 7 12 0xf7702c7c0bf5debc5d175b4ee5ebee60817151f09a2e2f77d5010ac9a17696bc26f6a94bdcc270bcfed60b7042683c42a8e3e6b8b46fd79189d477eb97ae80b8a8f8a72f5d6d31d02618f88d1286df45e755d02eda22c952403ccbfc9664c5dc041b0adfcc269e91a12b57bddabafa1ebc8517f1164a9247317337)
(k 7 11 0x5a1aa631803c8c9b4f2e72ce8b54c9c319cc870d03502fb2e28b0a771c0bf65c572d5325c2b454ab2e5b020d863152a8dabb2f2ff18cae0482e5a18918a9545e6e2ac5c6d63d59d01)))))))
(br 74
(br 111
(br 147
(br 184
(k 5 10 0xd31e43c40eda83b020a0161f17cf79945cc666c1868656169846172d03a7b919d33)
(br 202
(k 6 10 0x2778c3dc3307be5811199682fe39d2b005790b1dcdfe27acc8ee159f985f3c6f2c23cc5928c6198e14b01f785a8cf852c725a1995c88c61c8896a7e607b93a56e97f16109)
(k 7 12 0x61251bf48dec4fb831867fe4ea44efc61067e5d25cd01fa8a53644249d610b56a9d238ff6d13a3092b1943060d3c31dc2c943f561848b92e9d6313a096d835f90122e4eb18a1913bc1c7f868cf30839c937f8c6292fbf084c8837fb8644244ba6118c72325eb19b065d0286125048a18323537d99)))
(br 127
(k 7 12 0x3f0daf2361a4488c12ba08f940bda9dd065fe0da0d3ec3b9de4fb2d976508e069ee44b7044296a7baf032a8772d171d531dc0604ae8bf2ff02897257596b22774fb791ec12bb8d8890625e440ecbbb8d918471dc954c1d0d1781107221111812d3170c24fd0fd1843fc172d9306361d17733)
(br 117
(br 202
(k 6 10 0xcd561796822308353e205ba61a16831b2aa38aa2bcb40bd32b34e2c1996b080bd31551cd38b2d466c35e64a36a645f2610e5546318c3e5f2995d09)
(k 7 13 0x59238106d832d090fd5324cf181eefea390994ffaf1f87b081fa2b68460f2a8e8361b6a4c9ecf20d888360dcc82cbf4c3b88e1e4fd59a4f9252e86858471d1a68e1a5f20481ac22d834c9b86d8320d5423834be4034be5860c39991b0240d255d29))
(br 107
(k 6 12 0x230f0fc770fa5bb2222302b490faf530f8461182c0c3b819e412a4a841612f58be444128191a9812553c8f9b8aa1f83fd97930cc3a11132456368acfd8691230f29)
(br 97
(k 7 11 0x1eec20bcac8f230721a8e5f20e48e6433436bcc66b030920f71197c847326b0f03f4eaa0b48f2611d2c57a60d2ac5a9d53142563e2e0fa2b0451c0d232f90a60d1114c8e9c6c336b29c2b032ab188e2d7bc34c30ee4a2f92d29e754c2b1f1737)
(br 92
(k 7 13 0x11c1c8491e7e4a10da2f3e3aa3b8b41f97869b405ce43e12479f908e1a6dc103e2e0bd796a33066725d9f90cf04bebd433034446d06867825faa5fe02e8e023de360ae845cbe434ba2645c092f1fa50f25097849494e1146de447538ee068fea89ac4412a9c6c6d6b0340db5512f057deeb19836bbb98da2a721251c2b091f1737)
(k 6 9 0x6640be9686d27d939146603426065c08c9c23455308e04971699b08718d80d840d0cd2c24974992e730d239d)))))))
(br 96
(k 7 13 0xf65f610538323b7588613584847b511d8425c74cac66b099125edc0901a0a02c35ad1f4e4c094148c7908a481d5f63822118488abfb50591014d67bd32d012c60554711826dc17ca38961f0991637b00f991c8ad9ac76747b1ec144eb093a3a4b13abffef12dfd40361096377)
(br 126
(br 92
(k 6 8 0x30c0697a3817933f84851258681b438e01109870d0161a06d7b15ec141158a1a7b08a6e4ea223bb4a12fdc173)
(k 7 14 0x4e8e9716dc205a52fa563da3b082d00a7b650ed58050eb0bbf585a2f55582dc3777d0b58a02a39c256924a02de19105bc22a95beec80696c0f7b779705b7b2f93c92e5b7d2daf25d8c254c61d584eee14814fa3dd881a7b77611ecb4045ecb425fcb1052fe0b4a515ec6303e4eaa2c62c47915b1db5))
(br 91
(k 7 10 0xd308ea42586ad8635340b4c3a0372ea6be08d8d6c9c9d39811d3c70bec229e965d4cc701207b6aa65d4c8e840f6181ec3d31fd824b07b085360e29825a07e992863be9a68e89250c6a60d611b0ee2d530b412fe039c197ef1b08ba122d812305)
(br 86
(k 6 11 0x2c49cd3a118ce6a19d0fe34e4dcd145f0f9749c35a744793c104ba6a21a02b24c2079182a4534f2423be9280d056112c1e478adb1b08a0dc548ba6d66303b5)
(k 7 11 0x239be9e3820e5d7c9d4c2e89d7ed466c0872c77f2981b6a0a06fa63960d6c3435bc83a460eb18629ad157c511d08a0594c3eb6a26b7b2db512ef68334cb78e08dec910d6b04c92a48c212b659632703))))))
(br 67
(br 108
(br 188
(k 7 11 0x2577d0372d490626fa605548f82b4918c85842d83df44b16dfd41fa786028062a1b9365c2fa48863c3718c8434cadb422be02aa2e85e1a305b25aa61798ccc2f3199f923f74d0025f21743ecc45b07bc98c0d2f4b1742f0f0a25e5a6480f34ce798c0918179f9d5857532fd0925fe2499862bf2232d2b91)
(br 196
(br 92
(k 4 6 0xfe0e85d697f0bf5d24009798b65e2fdc1)
(br 182
(k 6 10 0x15de407e8098e09a23e9687b228bd4b5fc330bfe16d53131f8c5ad21ea1555e0319aae510b791aa37147b42cc428925a58f3c1b809143f00555ec0124803822fb83c4b414551d2b)
(k 7 10 0x12e0ff70247cf2d05f12349fdbec117178c314f518b12fee1ea0680d2ff0fca5ec01052b0cd653f9687f8517c8e5a5756fa689fc97135fc5a179fc312d47cf19a554f53087a87b7917c7b0561052f6057d2b17c795b17c14bd97df4ac7b5e85a023fa6c58fe8aa0bcfe169ea0f76789b161e414057d2bab49)))
(br 176
(k 7 12 0xda9773c28fe3f85d0fd936d4bba8e9652d01e7a0bede5da0a5d0168e2deb0690f6517e28ca3f2ea988a16cb87445328bc1432b185e2d575b2f57d16c333f32a7ac2f17e8b5842ba9bed88331f4cf07e98c7b9f88da9785037b25f81ef72669144bc51668748965812d91)
(br 168
(k 5 10 0x3f4c2dac78c0217a89323dcd0785875d305a623714bda69ce48a38575b0f74b)
(br 184
(br 92
(k 6 11 0x27b801492f31ca9203526bcea9a330cc0ee2abd243aa68ce4da403e62d29afe07a8ac3bc340401492fd74087535998bc00958025fae2fdc1)
(br 162
(k 6 9 0x5f2fe60f70b7840d8365603ede43cd242d0f7e710816006bcac4d15a999a08bc89a2f990d7d00d3708a642c07808352c0f2b31)
(br 182
(k 6 9 0x1a407b2bf8bf14c0c751bcf19b9e07b87e9fc8fc82f30b1a43d72407ee099407b2d180ec99fcbd43d4cd27a82ccd1bcf2d3040f50c6179efe0764c8a5b9f303a025bab33)
(k 7 11 0x1f9c1004b65e1943d4d14d0160a5f262f8ca0f3bd0e9689a015d4b45efe0ea2f051b2a982a905e1a01050057ab616fa198813a99b6840d196b28011d2d8be605b650b310169ef921ea7fe1362c3db298e7a48135fcdd5416bf8be5b650b7dab))))
(k 6 9 0x2f3f958561fe7e6056bf2fae30acfccbf40bc3dc569221021af7917f183d14bd8023a0043c4143d0287b80f3c5217d2d))))))
(br 188
(br 126
(k 6 12 0x11545d73d30c6ee330740d075fd41f262d0b5dce7a722489d44cc89854c15999858d6c29863226e8707701375507bd81d076bcb43d96bf84591248c31a66002db562d7505)
(br 111
(br 98
(k 7 11 0x962b132624b03466562e158ee961e25ebcd329834be40f325a64c437290306f22488c43e2e0fa70ee0d03dc5612878ba4fdcdc245dcfdc3c2b92e443f32ba0220a1e74adb081d2b0863c1d3755)
(br 104
(k 5 7 0x1e8303fa456138bc46778fa5b86b6078c6962b05077c30f1d21e2b557b)
(k 7 11 0x1502fa6da13ec74d320d644e41dfb69781674c5db3825a6c8bcc603f6448c2f5e98cca2b86a5855d5608f61fd3266983fc4a15422962574bfa805c3488785b1fe83f43fc4ac22b88c41abec8ae2e5aee20ccc42c8822aa1dcdd32ba088756cb46086f2f223b8057f5995d05b8297045dd6ebc36aa8b72e776353)))
(k 6 10 0x18c15a9d08a381050d30d6b318185ad339817faf9685b2daf3aa998d42ae0185a461d57408e7b8680d0f13d91828069193b58967f5244ac4b616333)))
(br 196
(br 92
(k 7 13 0x9ca76500b6285c2296cd5b02ea44d2d81ee0611d459aa70b370d01a4ed62d82199249b8542f30ddca409c166eb24d0b60434069b80d37af17ae8b207bb85a2ba25dcdee220164237311717998098e2f02e11d6604dc041749c024b9df04c383374d73)
(br 84
(k 6 11 0x680d86808e833630ee6602138ca4b66c48025ea16e083193b293431af5de9e2af0177535b050b2a89398ce613ec9c7733234177781015f0cc4e1994d3457a98ef7733017b)
(br 76
(br 110
(k 7 11 0xcc33d919a4753e788323adab31cd20771eadf422c771cc5331ecd97f06e4e05268ed584d03f2af5f01c11fd4906db6704bcc1d8501004144b02ff5f57796285ccc1fb28148b1dc7212044e1ef0f04818577)
(k 6 11 0x1dc077642eb6fe01b371d276b043a78bbcce0c5e81050d0ccef0cf0415ec182624260af5a24f1770ae7908e08fe80b21173301d211edde14770fcf21721338101))
(br 68
(k 7 11 0xbfddc17aa3ec1e2ee8a1b49c5fa47dbbe0a682d939865fb821de8a2ffaf77655314202e0b28bc306a5ecc620c341535fc616787f42b308c23fa9220d82a663075823fa09d8c6d05b78d0f60a6b0b63ac642284f7062d8aa1b491dab33)
(k 7 10 0x81ab077530110342be068c15b182026ea63a408fe9a3b81affa4d31b28bc14bf42714c530f55b1821a136bd4c7744211ac8305b720cff4088098ddc6ff7588425aff84bc93f937f884029ee35243d4492bab33)))))
(br 164
(br 96
(br 76
(k 5 8 0x754c2d8094c3d051af15e4052480500a4a388802f6ba7ac059123)
(br 52
(k 7 11 0x21d273c0f09236e9010023a971a75b2c3d8792f248c7b0f2ca468e8da18e357a3a5f6020f11a657b014e9011d4b1ac025b3d8c6111d49470f24291047d6918f70bc4607ba4442f36e16e4479213f103ac679490fd)
(k 6 10 0x1f58d73a8c31afde341f52318c467faee0048c4b6318e8c6393084217f0bdddffc3f4013d85e08b18c78a3a0171401b8c741e4b8d0a78a0da0b8b6e2f96c7f52463217f47)))
(br 98
(k 7 10 0x2ac1e60f7195ffc05590290f7012d014055903dcb45b2b0025f72fd2ad7bc8050fcc68b4008281a5f23d2b110dc73122ee02521dc04ca51a5dffc0a9396a98277702dc999910d073830beddc040f165052302d3b868283ee9012f)
(k 7 13 0x31537040e9393744652f814d11d2fd1b426e88e8c74928c8c5e646a6b447b9765ab29dc64d02fd3ecce4a348ddc608b67b650447404008e8284dd91e44711c108ddc9cb54c630a64ebe3185aaea126bd85e57268e82f9106ee1a9a069782d0d65057f)))
(br 92
(br 212
(k 7 12 0x3b938ba5726d080dcb42f0c0dc0e44268b5449222e685a382d37a70d037018693b58c92714eb2162451cac5e11cdca18330f0535cc911370d1a0447e2687c88846e2a085bdc5e772907e1fa06c3703910dc9931267ac2d1d860dc6c3703a70d13237a75d01)
(br 228
(k 7 13 0x1345606602364dab0f40ba10110391459062d0b0d01e552b0585e520eaca165533011030dc88221b97c93262168b0d16c1d369b8f8082f016b02c910dc2cac0dc8a6b9a38f6c90f41e699264c4079238e7331470bc3)
(k 6 11 0x2dc791311080205b221b8e5085a1a17adcea0c6464c10a445cb404016b334700415934f42b26989f8020045cf21a3cae8494d319145c68b607c052c03ccc058e164dc3)))
(br 84
(br 212
(k 7 12 0x14c0c04406057cc414e443f634538b65dab034025a77751421a7363bf891148b6ba0302115342649f2169ff85a8a9d9aca409025fa40969227b7701532305b8e5f17c5e163a8c12d5301c3)
(k 7 11 0x22c993a932a216138334fd4c07557c188581a5d5117d83ea40bf4eea60e99db8810119a3699532d9114d1219a0302533105a4e18c0afd3801531dccc63b28cc3faba59b5a0f7015b00466bf863197c4d7b0f6fe81d70a1633393047aaee035d459336b84d632f9edfc00754cc9aee9fa18cf66635594f6a6134cc7a53176a4f6ea3da2c339149ab8d))
(k 7 10 0x20617407a42654d0323120027b050b310040b3d90b0206e8dd414268a83a172a80a98551d037551d5316c1b057fc74714c2d95f1c53010b001830503ded370c1d46cca0a028778551c09863bd19061d855301152ca1d0eecaa619a1ab6057fc723)))))))
(br 60
(br 117
(br 188
(k 6 8 0x631241ec20b5255423c198c31b290ecf70d334b0daba1223f66b816503c55c6ae8d616f1b8644cc8c77698d30113835d4911c891ab5b334d)
(br 108
(k 7 13 0x408bcb4c1168e565245a61a5e228069143fd8afa5e0443c6305e5ea8b82ca3606866b2834e4bfc8a0b5941a164b331541797a8fb5603fcbf4c6c051c0b4bc340f6525e18da0d17e5f5e3981edb7a1fb3402d66323)
(k 7 12 0x11e6a9ce46c770181298020db6e178451d4e361aea1dc832d22a981a1dc34bc06878b2865ab07ddc060423b29b42318cffe1fa36d5bb86b232d336104dc7159e43326988bc3407abcc43b99978081fbfa8682f6dab0ed1ff2c9797eba856c30bc66198d87500989582dba89c1b069a8f9e01a5e3611c6c078d9783a8da3958080d02b2fd0d83474d7dd3)))
(br 92
(k 7 13 0x4e07fa758641a05ae02d364d1d4e1a1b84429c0e44178a198bc9dac0bc6c9c1513a6b98ae0a9b4d29a0161e62f94907b81bb98598837078d81a16fa5e3309a07b5c3f45fa24d351e442ff0aaa848370b19812069ba6e1da82b81044cc05cc91622354ad867eb61881fb924adb554ab4ec684d2fdc35381f9d1cc2b1519b688347f85a9c7d1b0d473701)
(br 127
(br 108
(k 6 12 0x5e3fa2f50102f0d24b3644bf60110d2dc11797a867568e04eb6452f01a5e2443f4537d2dcd0091803862a82d3314d84bf175b5540c451155c19aa80958e1912309)
(k 7 10 0x16f185a16cac10d20d2e2b8480dc1ea954225a4e05acaa636b98172d0fe8ca5dab027112317803272d7701810419693a9836c88ac4612c60ff543f8d618a617b2c270f3089482f572f96100d865d072da1155090133))
(br 82
(k 7 10 0x20c0d731954c2d18a5fe9a6b134c11b7305ff320d579b1938ca1954d032e408cd843316cee3906035944d57530575319b0a74119984b1863d505e473a0bca78612168465fa31ea932223bcdb0609d24cd025ec202b631c1e4609a9)
(k 7 10 0x270b45741ce868273296809579d530ba65498480ae4424cc17a48249e758c19b083099b2d587786ba94c11332d185aa27d8b4dfe31ea97a8bf57318cc6916a988817da7897eae1a332e97ce808da0cafb6a09a9b1)))))
(br 46
(br 108
(br 176
(k 5 7 0x5b62be1d01a16f6fa06b14a61125aa6fa1f591)
(br 196
(k 6 8 0x273282d532102f53f12d490b69231908632114cdc6c0dd4d25547407b8bdd24420bdca5543ea985bd85d550ff0a490bd3)
(k 7 10 0x17842fe7e60e97e817a487b8537d212d0047f55816fa07b9087d2d917b045562aaadf4cd211f64474058798be4420f71d4933ffc91547a0759b22288586bee9a380bdd7d2442c2478dc37d311e42699b8e8722718d757d5416a985a0ff738ce4cd32f9109)))
(br 111
(k 7 10 0x76bcb43096ddc37059064ebe27dbdcba99d46c96813a4aa837fb1b6a5c5b221201e2f6d9110e58c5b2f9dcbd84cc078da6f063db1c7b0371c09331fd110f7dec7af04aee5e20cee6d3775d3)
(k 7 10 0x2b82384c882d8c115dc3408969141a3a0a812e2d7a2bd83e1d3a85b7f9711a4a66c69a3d8332d1d20d1e2bcb5072ebe0dc54660d6b1dc308ee8b1938472d034942386e982730a99dc3ea3e9c882d571f5d44b8e9958c1692e3ad3570d5bc7)))
(br 32
(br 111
(br 107
(k 6 10 0x498c2ee4e81f6eed3d724c5f856770419dfe9a3819c8cbb05a65f05474e50e85204894dcfdc75428c26692ee5a0dddc3abb94856539ba98a7371f6d)
(k 7 11 0x344eb186eaeda068313e918ae8119849b91a4084872c25204a2f6d630164a61575b7700b2d9712eae4e0daf25d57b51dc77bf810b6da770b64cc666be09f9406948ee3bc5feae1a6e2a2d9debf7e2f8d66e062ae6effa5b0dc55b74c2f1dc11cdc474ebc25e2cbe433068885edac607cef5ea716d848f1baaab804924b5a6ee216b1d))
(br 108
(k 6 11 0x6301e560f79fb07d2d2b07bb4bd863270fa1eecb10ad8e85751608571106e4ec63a3e83fcf88b6d2c21bc5a4bd8428bd3250741a0687f843b66b1758c2415d457c8b0b645ec8b1d23)
(k 7 10 0xe9ec77245b4358c1d0754c6d0cc17ca16db40f15537b4d08f2d7b08fa76696ab8f61d4d015693707435ac4ee0803674256ddc3307aeee55fe0bd80915844dc758c9c4b938a70dd30c21a53e9c8875270971d570d5bc7)))
(br 39
(br 107
(k 7 11 0x7704a921608c88078a968ef2e12e2847148788a6f5e1de5cea20cbfccc330cc2f958d34248897c749bb58835fe0b19383a5f122b60b011c894b687a89ac1f63b50750fb6980fb113f7249483b8b5242d47113301d2d0ef2fdfb216d7a9809371f01)
(br 127
(k 6 9 0x182c60b40896d7ab938ae04515ac8b0b411af572e89d4c3b4e56c2f55d63b508d024cbb844abec87757af0eeae088eb1a986d633301)
(br 97
(k 7 11 0x9d535aa28a66b31938491b665dc31cd0dac67202008676a5793246a613a5672c62993246004faae220f97a833963610a36a1ca9822023088c3925638b5b00262750044ec64201b259704a5a57d30d0912abe883274d2d4ea99ac276308d5e4eb595c07db6746d97630137)
(k 7 11 0xc73c011f59d2310227cf0914c611ac2404a45731f6862c1868095ff1d5d4c7f13822d13be0c340899b2b188e18e0e641198e0c3463650116aae3a93d88610d2981157010125fa110173230a492b1bbad82394e4a6e1a314ddad6a15ebc115b03477069882d7704436bc36ab9de6d83753701d3))))
(br 111
(k 7 10 0xb463650665a22d8e5db4472bcb411650269beca987db5ec65266049f71ba980f9ec968da2d93335f0371c88b345b6d53234ef05f57263e649b684bd92d331a2b54b97e86d979316868e81d369b83c3714834440aab8370d0abe846bc20c34da6eea46848c197c750b47cf0bd46605ad97eb42d8da6f065f2b2fd3)
(br 108
(k 6 12 0x652d5f05eeb60f23e2c631f4c155a48851c08e7928ea46160681e5322f618ce423894e62c16a983467220f1a2c73463cb6a64e3a1f422168b16cd64881a6f8e8e09d3)
(k 7 10 0x770d1821e157b0e81fd946d0d5b976300b304391d615b63331dc5b1d20d7c370783a1ad60dc458c9c174bee1a5feed027c52fb97fe9853271d09d271d04f9a1dc9dd74cdc1685b5eae0e939a6ea6312e75630eb6e1d57364d375830d5bc7))))))))))
(br 186
(br 74
(br 162
(br 176
(k 7 13 0x6a388f8b6a0083fc1fa478107d5c80da97e897530a61fa850063f507eae7242604010edad589701004cd6ac716cba393351e66dfafd81b5fe528d945d5c8babf392174bf2477d9ff03e1fa0fdca7aa9968017d0fa9c60cfbcca1a0d87c5ae3191c76eb62e8e4fb9a16d4dce1743f4cc246b0f4f03c015b7b0a4d65b1d9d)
(br 188
(k 7 12 0x7b011c81805398712c332f3c9f43317006a62f915a7e672231205f20619aa8885cdc172854c1d13a8674195247f6112d2e6d5a69a29a756a03ccdd17f978fecc6ba2847fa7ee495b4f705aa608c0d6808b6329fd8442e069ec3a5b9d331f)
(br 184
(k 6 10 0xd30bad1f4e20b8711e3a47808f271926741ce3cc5f31f9e7d3716bcedd01ba75a005e4cd057d0b1b002f2289245ee5f21e4fabe0f370925f2394b61)
(k 7 12 0x1020ff07e81d07ea9a06ac718fabf20fd536297e80886828224f01004cc5ffb50663a1e79f8c1fbe8fa22bf26a874873fb3e87ea996802e0d24398371c4e960f079653e85844c61f014f1e41139866025f21f1e4a5ec1f1d9d))))
(br 92
(br 188
(k 5 9 0x66370660d4c8086b2ff198e69e110b9b849568cf3c154f1fd8495511051f)
(br 184
(k 6 11 0x28674661e602b605004019d0073cdc7c2892cb70dc54047d54005f4a4018907dda0047d241287d25e45ab35243f32944be828251cbc81a2485f2520b057d371b)
(k 7 11 0x15a790b02c5c228492692c14be4053d0b17c4b00829f8883e858fed4249f8080112444fc1ce9f292f263be85828bfa17d81ebe25ab8525f4dc6c331fc023c868d84c808285c227e0143f724afed58025fa2d1f43)))
(br 202
(br 177
(k 7 10 0x3fd59f980580bd876743d889e471022a602fa3ef1968ab16da8cc2d05c115fd16a36fb72fe860f6559d1f1576a9d1b18cf65f0041fe4798fdaa833015b61470293f131bc85c533f8523a3e852f20a3601a167a2a9c8892831bd8196cba6137ed063c84d7f11335509)
(br 169
(k 6 9 0x802c21ce1c2f911250029e008898c2a1141eca3fb3e94bd80d7f1f9aac5abe844b42a8d8a1631f0cc7f551143055631b0aa5f2224a0a0cc3317ada96863437f5f)
(br 171
(k 7 11 0x63bf9f9808db80ce8b416bf8cc0107d8e751ced3c85d0e17f4f25f2224ab608a3edf835fc3f4b53f3034b64514c04b463bf802a6331fc872d7d6e866df8ddaa38c6870cd6a3617f4be44d22af8889282830846d5fc1f4046c7d4384494b51e401b753612d5f)
(k 6 13 0x7b1e7540287050fec3d7900118ccd54247f4305fce80a7b084e7b0e3615319808c27e69d23879853090190c556c08782358ed886661b77f21cb50f31fedcb404a98bafeb5ab051f))))
(br 212
(br 177
(k 7 12 0x2874b54c6396bf817010032ef62a8ece9822d10d6a06c156a60bd96bf88305d3c04017b1547674bd41b45aa27bb50badaa60c9c43da8b68050173810364a2fb0825fc0a405ee7400ad86caa3b56305b4551d0c23a097fb1)
(k 7 11 0x17c6c0294ae9d20101380daaf8d8a20120c255624010048c06c34a41412a99cc2d7f014a602b6169fc04496d4530f2d7345301ab58af858d616a023687290009685d0199813fd5843a15ad8af8015f10c0252f60cd56a98b8cd5311015b3f))
(k 6 9 0xaa0cd5430a788ca5ec63bf8cc1413cb9fc66be2fae4195dabe1fb563097e81d509ed0c713d8e2e31d00fb3f73888a8b0819c48dd543761093f3b1)))))
(br 81
(br 117
(br 155
(k 6 9 0x5e921a3b55437120cc06b8a79d4a16998848f849189f4947d8d3f05ef421b0342dc125b087949250b)
(k 7 11 0x160091ae802aa17c8c216058fe46ba015c1d72d5fc85558c0cef6fc3ab193c346683ccbec04734d8044080b5aa8258f98bd75b734c4f96e8ea2fbad490f34302f2fd5585f26b2d4f71fc9e124bcfec00f2ba8fec75a1acb46b7f33095d1f0ea034fd60c29bf97c86ef246e6ae8be3693fd9a0215f836a7573550f22a733a88a010be41ff4dcde51c450092a488e25cd0b1b))
(br 127
(br 108
(k 7 11 0x43791fd8d543d6102e4e731726112a491de46c06cf4628e3b4fa36870f2ba3121250b03a362504c48011b1241e168090984cd433f02e8aef3b3223c909684fb10b485fc00d59fc0e5f6c4332e908ae011754644b6047f1741e01ab2f23)
(k 6 9 0x15cc6204b40b2e8362ae573083977f06c570d9b825510b2d532710e2fd973987f9719b1d082bbe8af232e30865a3b704f46422ba1644b4d35581b0b8a836ba0d2d8101))
(br 162
(br 100
(k 7 12 0x7e40dd360f143fd07fb175c31d180263ab0345e607c043fc270098eb978e61fe8082f6b80c2801614969007f87f75cbc5a6901811cc11f5c54070405c345b049847c040d97b9cd81f012348ee7a617a55011f0b58a20c5c9ec569531d)
(k 7 12 0x1a7ce316db14ba13e5c345aa7b4cb53f30ff102ca03a2b6a625a86a380eb48124f975369800cd87704d36a5fa00543a600686041b45e12c666408e601278748c3347b5ab01a0aa4eca13a04353c5512d6c13a5c38ea98a2043ec8ea9a3e3da81d5307604a52783b032ec703a0d4fb5012d))
(br 147
(br 111
(k 6 9 0x129b53a4eb19f85ac202f937170b0daa5278b9f8683f235d0a614c5eb3aae0f349102864084a74842fd16817d9fbd6848735547d31f)
(br 113
(k 6 8 0xceac19d5bf8663fa882f555bfc1956eb4a27556461d47d243f30c681a0ceadfd3a429e08e5c513aa185ca48f892215509b7)
(br 115
(k 7 10 0x1d4c1d713bca654f0977f27510fc5e61354583aeae1f82e1c791fd3b821190dd434f5c9d4469a89a69dc110dd5bec4b3a84e9e2582e1cc15704722bf8ab1f5f727518f13f921c79177a55cbfcc13a8a7aeabad)
(k 6 8 0x1395d9c660b55d1a10dd43a3fa25c86617fb70d0254b3f12cea174207c3455309393aae468573f1242c941d61c709415efc9cb45c8164b2e2d7f5153))))
(k 6 9 0x751d4247d5400aa827c735bf81559e8e3e033a106faba1b11c363ee60946c23d4c9c026b551d37)))))
(br 67
(br 94
(br 117
(k 7 14 0x10e3a5301a9f2bf605527945f069d5f40aaa8aa3a72a78a196a39d89780946c7e168fa19cac22da6c0df28129f2bb5692049cacb43b1086363f12c8ec31a02c940b022a65ff7a853e57ec2f8d9ef945f2d89616c642660f8f61605c196b9a1742c3c23091430e41b05421a96ca2c4b40d614d)
(br 127
(k 6 11 0x5508a228a834bd4419455ac3c1990e082a114541aa206a996da828da835ace66081b5d2d532705d231442d946657a1)
(k 7 10 0x161b8e06d740da385b981ab56b053271b01b270d6b0c65ea9939ad5418c9cd6aa423a259a6437510e7e3a859843421119072e61195454c0fe0851272f3041a9a1d50c51d3577309c1f610a24eaa3f09b27513a85b1ad80343b090e7e398c64234d1c4a6e163584b2720908c66b37557b)))
(br 76
(br 91
(br 182
(k 6 12 0x204431accc43b5c1062199f929465b47b0a998e03f3e43a020a76e150cd7c057e5ff47b1f8535f3d8748fa401a150fce09654603023668c3d82b7880322a62bf049f381b5dd0eab2c19b)
(br 162
(k 6 13 0xb50039eb72ba78dd4f3fb0b732622d8885c00c0ad46e88a9c487d1b00237128e14c0db504c798e2d9754d3fcb24600860a8f7416047b02da81fada7f9dac98f5361)
(k 7 10 0xf68fd1ec3fc0080216c22302c7eed050fc0a01014a3d9002163fab535b001006dd4c2cb53f5f7d0015b0377a53051b2a6be162d8a60a3e308534f326828014f326ad96abe7e9207e02b65fd3)))
(br 69
(k 5 6 0xa643828cec17b085a61bdf4c543402e085bc1531ec5474c10a2452fb50cdb2c1535f)
(br 212
(k 7 12 0x14c00a9bd9063d85a6c875d0506c5b014157123aa9b871a3aa80b23123a6994c2ec896d5c97150d002c0ab76986ace3ba9225f348169703a7b3743c1b525cd2d91c47e1285e0a99798f60284ea600a5c5d17a2daaf8d32f8d8870a46c67bfb27014ce264b24625275f10b8580a2f809f8682ac8c486b55371d5fb)
(br 47
(k 7 13 0x830830b010518fa60521d6c3402c080dc8886040d0a97da82208c232220dfec8605b2a6be0d6aa6e2309a2a3e3a5b8791e494fe484139bdc6c22790bc89a68f748b48bc45082c7333ac18bf6434ba97a8029c515620089eac84451143fc3f60fc3a0d0138c796b7f22d3817f7)
(k 6 11 0x7502292214899bd8f60a2d82f05490b50f131d9de4225a8cc8e45a61a0cc57c117da84ed90790b2104e0a9af8272d8a6824396c147c1098817cb8aa889b8055b231d)))))
(br 52
(br 97
(k 7 10 0x20a64e29371b08584299102f330065da7222047c6ec2b62986c3e6187224330850cc23e0fd8431e1092b88a60885c822d85c82bfa0bccc86617f51f094bfa17cdfd9042f97f5374906681611a6d401d34755)
(br 91
(k 7 11 0x7517b42088c3324ea6298cc09756312ea618c9ca13a43cc2ccc0404b4ccc05c074e840499b191a24b0942811984902094f53002136b220045f6a0036ea600585a4009f802b6b26600c08288369809a502132ba6301b5012665bb48a113db8bd65d4d7c002d2975f101794ce162cbbc05cba9a0584e5339055474878334bdbaaa1cbd5f3f7b)
(br 85
(k 7 14 0x179eed49c0f810074c1b4dba47569906b60200212b6d35d004f607ca07509b733349a61d65d4c752f1ff1d47533d9144ea0f810279ec06d49d0217e9eb80a0110e0a3abdb88667569a6f2bfb8533a938064309cbe041bd3102c21b2e918910dd7544014bfd06aa131238804fdf413ad4ea5e3ac0e58184055507e44256c095f3363)
(k 7 10 0x673643828662aa060ccef62066c0a43bd96ad300604658099afdf84ba992e9b2fda9385eea0145d8307c1fb2e024896c010520c862e809fb96a8e5e21c14f6e3020050e1b004942c750083dd1e7e2186e1b471fd373))))
(br 64
(br 92
(k 6 11 0x218e8058a46cbd1fef5086848848fae82e4f150367a07c1f5d013aafd85d015aebb2dcc0013743c1b56b)
(br 162
(k 6 11 0x28103a9760a982f57f89fb653e30143f22fc10521f018581611072e051067197a10032ea61229b1407da1604d2463146d0207db4a3857c109b5)
(k 7 10 0xaa5a8caed058366f820a016a782b61a400e097e5d4cea4b9f9db83ab9ad97c610dd0c141d5cd6c38b096a2dbaa18296abe7e617c3a8d87c150cc2be762096cac207596d469750141202b09d435b280d575f0edae08c714cff46d58d1b08021d174aa0a863283f2be1db58121)))
(br 184
(k 5 12 0x581a36280097a481e42c6d0f8269014c217c387f8c58b236a05a1c3bc34dc6cb51fd3)
(br 196
(k 6 8 0x54bcc3f8d17e2a5c069b8f60549004017b0e83f3021feb490da8068d9b813869bc081b37c7d3)
(k 7 13 0x5a80065c2405619101634b15a90c0b4c08523460361b232f021741b222125c242143b569bff8c534a98b1618110ed5a61fe0bc18acc0d188d815acbb4c41d18525eed80b076229ac56b825a978e60241f86f3b6e44058e18dacbb4d3f4182596181a310ed443d30ff3f3)))))))
(br 177
(k 7 12 0x5f3d8ff449255303917ca4b4c24cc4d22c8802490b066c6189f412255505908635f0f6af4ff024291d0fb26436447500859180589224aae7e9a38490104e03a60fef61d4969aa848023f8a47f497b0074c04524bfc5c96998a4750c7c0d149a669ce9a79e7d4713b9e14bec68fe3e968fa111d00d017dd3251b)
(br 107
(k 7 13 0x888f0891c8845530bec04079e84e012f911478c6298a4052d840fe1e692c60cd2404012902587ed584e0a8096a1908f8652f90bdddafa12c01492d4ebc87d17c42987dee8530fb7d492d12e74441f6307af21f43a38794914cbe297d43800af8a4892be2200802960fdcd62214f6cf88665abf87a90928b5750a43e1101230b)
(br 127
(k 6 10 0x61044364ea632a5c9725c110f1396c08c62d330105b62169088f53910a429011e63c6c17bd7852a2bb6a11e6224e630a45731a9da82202162987f5114c76d40b0a73236110189)
(br 162
(k 7 11 0x8e3180594044e40434291d13a9b1f74c043a5a94e1c3e8093ac6878d14c6e97c9ba72221312338ce9e092229e5f2290be49987470b0049908a9ac49d274546619b180208be93ac60cdb4332d65530b4016d05b5ecb6a6691f32110d4f04e86c0822660228da833ab639b0fd4b647a348b9a0696bae65291d23)
(k 7 12 0x52004a46c8c27008f8491f03abfa48f868aa05f117c53d2444942c089e47c46c2a611832d581fd0fd1841356477f491fd3a4e99908f812bfa485b18c217c4442c07990872cb0cc796d0f32ba49de1dd31f015b))))))))
(br 151
(br 107
(br 111
(br 173
(k 7 11 0x9c442c65045b48e1ee02d33b70aea95a24eab749d63275c42c3693abf3ca05875949d630f71d42d525a65a1ea12444090f3a58f21074a44711823109fa84262861269eeee189d74c2f91d69d240f3210937)
(br 110
(k 6 9 0x1097e2fb8f1485f69648a2cdc2d5295e7ea1165c7ea4893b2e5e69f204eef3a22c43822be15dcb75c6aa26442153a44dc455f8ee45270b7d05fe491151c2c7ea0d36a3347bf6511)
(k 7 11 0x160430b113f738c08aa05a168d43117511a223f700b71371fd9d06e1dcb4460422f3c3ea2202cdc7f67454370dc0f0b1108b0fb69ce9d5b47d2fd8110b45eb9fb80b754905f646079161ae4eee161f62217d8778102e7444dc54a42d8121fadac9918079989b8472f884dc45543197c9e4462389434d1c3f72125311488858292323d1a32c92ee290b1109222294b6133)))
(br 108
(k 7 12 0x11ec20b4597f92e4e076f40eafdb5cb45447022d2b11d044488497f8472ff0f1f49cd7152d4d07c230f00d239112d84cb3f9b5363e5ee397048a0a43c26df45eee52d117f09b7d728bdc44342d44045c1491107858229684822a188e09bb58471b84984d583cc6e924d994847c4dc984291c13363)
(br 99
(k 7 12 0x2c2488f281115046772c118adc9992ee93fc916676d18a664bbbce82d6f9a4abcaf9d32ccc54c4496bb2c9d2775d96423e08c440f1ff053a16629b4d3168a8e92d02d1115d38119816d7b4c551b3a6ed6015112d5f06e9a0472e5a4d2f37d0e92d8f0242a8f4dd753061337703e22610f4431fc50f65dfc0847ef4488488f474b339d63)
(k 7 10 0x1a0b4891e728580be537c108f8b8d021e088cd9b806bfcb88dc51fdd70430888bfccc890f9166e1985f281fc53a8eec14999cdb182245cb9165fe1ba671bcb84ad8110b14804afe75cfa22b62a02c458a6145534d))))
(br 127
(br 111
(k 7 12 0x1a6573191214918dae8ae1b044362a429af2ea301657113f7016221b9977810c222278d8224e2648c0b11091835f9dcca4637022a8c2033169e5a363a0d191b54bb6813ae046db2eee05246360595e4e68df8bec44b55d4c02e642f937631547ea2a89d7eae222384b12132f22993231b33)
(br 108
(k 7 12 0xb42cbd29053161791ae8bd291d02c8906c8d755c13888dc0dd247925211182337095d07f450f60821232d330370908d179a5a1b822178252d60450e1184716bd1b1d304c147eb812194a48c22c446eb65fe04ac40921045263c196448e5cb55d4c5d0cf94088842f045e8f41f3335b1d63)
(k 6 12 0x304611d0dc24022bf6d12d57184741b84a3d2e118d86e1b11e46cfd225c6623c5ef5ee90a777af0b16d1f165ace0cb2e5b0cb5ee98f2d57112753)))
(br 162
(br 176
(br 108
(k 7 11 0x28ac4e50a75c6684436025a00802bf600801375dd731b685e079f88c6122d65016e68d8085ea21a9e0520ae6a79ae7d57010a46b9786a898e6c0be4456c512e6bc5f39a06803ae65291d)
(br 110
(k 6 10 0x31c4c8fd73d5a02144045e69f20dcbfe1d57079570113899af264cf5ea00bcf58ae672f9117d008be96e38115fa885a1d3b8d80b28661d04e014f0ece8970100fb1199277763)
(br 113
(k 6 9 0x5d8089d3c4c8089ddc3401348bc3a13bb98ce8259883a1fb3a61022b608affc5bed270933)
(k 7 12 0x2041b16eae233a20c9c4189e74669e1d6b0cd0cd2f94f0d09e1a52361753c6bd7bbb581a0689eba4bbb8cd5d3bbfbeb8cd5d7d579d0a29e9b2749e1d1519afa4b84897093109709d73294bb83b8d846740a8d944b25a13d453a1b8acb86c08311ac3f6745701726d6c2093301))))
(br 177
(k 5 6 0x637d213b4fa3e9099e26be88a381399b182f90132466d6631109)
(br 178
(k 7 11 0x17c802720b54f74440f272528f0100d51b50754e1c4ef18cc84330bcbfbc205f76ae13f89cbe96a53dd114713ac63e8fb2e1f53c7d2fd3014393a431a2778c25b19996a3ea9c38014d1c3320053774a418d4d342fcf09997c80db527a8a616d4d9cc69a33391109)
(k 7 13 0x4319994a0096a9b284190994653901478690e072221a523a18ce49214404c631c687901210d77002397d12c14a643311010f76109e5f21cbc89b69e394c0e435e6d61c3187b86339792118c6318c3694299f5ba0b68d9f6aca40896c2dd0cc5b6a1a035779a30b752e753c9d0098c2b87ccce1b6b3628b3cd6198089b0db5d311470b))))
(br 177
(br 92
(br 111
(k 7 12 0x5d18a2c3b99a1a09272ee5d334353ca72f7d0290d47751b0e4420351cbe45382c8b0597c86816520598ab862059c94e0b1502ccdac4421538da24a798446203cd3e596ae5383f7a717c9f98722af7a6c272d4910a78485e18ce85eda4d0221a6d75471f)
(k 7 10 0x46bb9384f6a14e2f70b11334a71104e8eea361362775471f0d1fddaa22f343dc253343dc152285e38421284a5a2f110cc332d4902a3e53888482d0bcbfc44168b1f41ee379a4e088341ec1b56b))
(br 97
(br 170
(k 6 9 0x5a9331a124d613b1bf8634910da8627131baa18292b8093ad609a92b62763091fc4bbf8537f4f777264311aca5fd24638d1ac27632125)
(k 7 11 0xa40549c52921209fe923f527210015735e68c60ee1ac6222197a7f52753de3c408b197f8f93d384e573582f9330c68608929890892a70436a8e0c64e9fe0097d848faa866a3868472e07db40f9fab3452468d084fa8f3a1feac421fa8a59a476a0229fe5ce6869063193a98fe831f734e44729251b))
(k 7 12 0xeaae0f8344192aba981607984e226d13a8e4c918ee17ca4884253c7c044b889dcda4c8951a479d22c5f60664a42930607e692e3210fe490590842498b254693a2485a3e0827418cc851a2323ba86d1fc7fc136a18f87f491fc440f338c4e5f242aa3689d277f0444a1a01afe9a25498b0963)))
(br 147
(br 113
(br 171
(k 7 10 0x33dabf86611ede741a4ea941a99770107ea461085e4f9d4775094e54f04dc511cc26783360726643064784433308fe4a422d47c228eca108224e670d0117799908331110b08010e584443321257749)
(br 173
(k 7 10 0x19cd99474cb23808876e1181ee28e5b080f37f069ba0f703dce4fdc6e9fba7b84bb83a1cb7572222e43dd96c2075176a3faac1e60f761471fc7f0e4044eea5da4c9b7f07995ed45b83ccbbaa369ca3ccc252411ce81204ce93812126dc1e67783ce3c0f33943330747f273b5948b23c723a60b28515f37f9bb521)
(k 6 9 0x244bd3daba460e41390f6957a42fb0929a0f33909c5aba5944eebdb1e0ff361fab2a88ee8d090ff36304be4c179238697d8ce608681ddd01a5f27f094d03dc2f9392549118b)))
(br 111
(k 7 12 0x132ee0bede55c40bb86897dc582fbd111b0830a493afc2d5c44048c82f19813681981650bf110b077d9124bf45961eeae07b8bec721d08e7299af701ef320e9cdb95cbfb2fec0b0877dcbcc0b07bdbf28b79f517d9c88872792bb69ca0cb2cbec04b75965fe3c8ccc89f619390f34f1f)
(k 7 10 0x9b314eeca07bca0c933ca9e3e4e2e8cd5c6102c44110444647750be40cbfe8be53c24b0de8e8f8683a1d49d3c23c980d111247c74232c5a4b55c7f010969cc59163e3a089165d4502316550e47c76fd46d4308881953d24243b84868f83e119855f1c392b9150608d84614d655153)))
(k 6 9 0x4e9ac1f3b4f44911632704ec76a3547222138a4ab120a63c0d47e68532723ca5844ee6d39184eaf17c8299d23c7257531131c589647987b91e71e391f01))))))
(br 193
(br 74
(br 127
(k 7 11 0x31a04975301e2266309781d532c8e447a5d4c9c47b09128b47b51b066116fdca2db56b3189765244cd4c8c176d466c68622c0b791b029741b0465b220d82974250291bef23778104417e906f8c09c902efa04a2d2494195e6ac97771dc1b799107e2efa46a60b8234f187a604c88b86191639306361d1773301)
(br 147
(br 111
(k 7 14 0xee793709deb275f4fc8ca209d3ba799249c7d17d996927ec6220941a3903dcdf0c128884e834ca5f3d67d233f17185de17d97cb340ff3ff5b83cc471ba8e2e84d7de9809f274d6a57aa58484b4487d4074b54c662fdde76bdcffc1d0e6f413eab1d7c8b94f30fadb91c8832e748f3c472d53abf53b91ee8812343eb1220cf86bdc33b70665a9d0f309491f)
(k 7 9 0x2341892619283e11434b0469742016439b5fa8da84a231981d230223e23094d5302d723f5016077ac8cbb7e2d4bc0c9752d3c347c145a924246e3f0123f01a72c26e2d4247d0c3bcd82561490b09be93bcdb7a651d2363))
(br 159
(k 5 10 0xa45f60a0dd24962c0a6b54d1fd8e25e639100a4e87491f09)
(k 7 11 0x2d51f34a32211d82149bf60f347a0a0a43f9a03f8e17dacda8546a422822ee04434668e22867365b83cddc8e443ac9f20957c52432d794888419394e68d828080b28868d30db509a1aa6275a68e25b089619b8d084d0d63da94226938272d2686a9c8c38034521f2f1985da84600ad42e4454919b822cd08b251b0365b6a178947d230129056b))))
(br 155
(k 6 10 0x8e069c87ca1330bc70c29a0b531422d5d43a1b8e28594468d9129a1aa75225874d60c5348f71a1034a26bb5142ca0ea741b772705aa17105a9e774d0d53910d6530b5f)
(br 171
(k 7 13 0xe93d014318056c0aee0be6b3ce49c9d27afa1ac3c0aa9053653f9dd456fac5b91230d64a2fb84af2ed0951e92be05051b55f06d4c5922051e8cd0da90eec60d17e1993deea94263086ea4fd2144ad0f327015b1f0a227174a602be668280f30a6eea26e96bd65a834d6739a46035d79a5147911b)
(br 147
(br 111
(k 7 11 0x6182553371225f26d0424a4691b9a6d23530844ed791bb9f9443be19744e9093a467ec61724611a197c881432fef49d63e9204c2c32389d91233f91749b6ade8c210a193a3ad7b82e3faf95b9197c84fb53aa04619d790bbd604a4f4c9811cb87e923ba48848a20b5d58f6e0f343ad1f)
(k 7 11 0x488120a0944f1f0d508bea6050258c3a47f1c0fa8a981423f0c7eeac6ca46298fc4b1f9184ec8ee9a68e18d2418c34be40dbd91091f03184c88fb0a68275a833f48fd08963f0ea5f23e1b8e2049e1a0a0e584049be18467e3286619b29b433779b042ea090d1f6343))
(k 7 11 0x37cd0041e1b0dcfdc39004dde42981b5301278f0298b9b8fc8f357c0dc897c04c59ac3654a447c0fc8939421b45c19fb83621831e7a4929b836b1c586b6d013890802ba804854e3ef23586c051fcd5d)))))
(br 92
(k 7 10 0x1dd6c436b8756587a13580b41ad8161fa10529cc75708660b7b988be840586cbc2a4360a5fa86eae61084206c42da2f8a2b65a72ee04bae2d3a90ae823c0816ea360a058742d40874844d911562fd07ed289ada1d424b40b475b1f01)
(br 76
(br 111
(k 7 12 0x2bc74840d9392eae0509d6c0fad8edb88f10af83a0123e9edeaaf074daaeb6ee1181b5f09d3e3c0590be83e2123ee826454c0b817b7558ff80fc98697a817694bbbadba8b61ae154617c2d1c5b0e8f90aee3bd59081f11c6e1423979181)
(k 7 10 0x10e1dc9477435b3f866a78587c40a7c382805bf89d7dac340ee161b52068a30d348ff8b143775b388b687057519a27912a8279102ae8ae198a2ca46145942c094d5b00aa895c791b0b275f53))
(br 84
(k 7 15 0xba438698e1354ceb6263a7b9875730022f5d52ad28c7170586b5cc7930cc11dbbff845bfb93dc1f8bf59190ddee402c85232245d4ddc94730cd8c8101ab04611be8ee792504a997ead80cb4e07bf9391a980d2308cbf50202be1363c33890331fc92684806d382897bdb8cb4e7d2fd531dd5702332391)
(k 7 12 0x5dc7e04bc9325999164382a453464894a1337100d58483ab18161a0125fab17f0ee5faa17573a903a8ab1f09773363136ee3baae04043b97e9570203b4356678eb612ccd0283398211f7907697eba81a660ac08fad83cb745ee4231802ea123eaa538bdc188fa5833a31d43fc3b86c7f4d8fba97e894842c14a11380963335f43)))))))))))

set_option maxHeartbeats 0 in
theorem closed3 : ClosedState (140 - 5) 279 (0x440004180000000000000000000000000000000, 0x11002410012000000000000000000000000000) :=
  (br 96
(br 76
(br 111
(br 165
(k 7 12 0xec0e8fdc380e8fdc3d783fcf90af260fdc0993371f50aaae453f1f3085461fbbb88d10f71d1703a43170843f61d1b4f32ccbb9021cb0f6134c1ee69e5e181dd30ee44a5229084838452115b0c8b0a9b4053b281cf21b537a384270a39966f10dcb0845910911)
(br 151
(k 7 11 0x15f0e368384507da7888ce022921f69e047451401ee4a4223792bc24929888cec10a643b68a49288c455cfc2283f607da7b68382310b16453fb07da7888781d08c83710f34f04f1d8524c49698787989e1f6da122761fac1579360dd4a1fd25c1113048c230fc3ec278f4f571b)
(br 74
(k 7 11 0xca2487d8ca3607ee4c110fb71305263a9e07a2823b3012bab30709e361953d9c44146f1bc1bc984c88b83b97ed7a5f22e45124099103e7a78210f5fa7260a760cb5e4fb70110561912441d0b2bf63b05d3c10ad6f17d12b)
(k 7 11 0x44112d9fab8231b092ae220a108b822418aa3e62e608d91457010929f8445c83088da788833fb3050220d879a78213f172284f1b0b97a4fc1052fc659fe09966f90222e1e25fe4fb572ba5))))
(br 110
(br 202
(br 188
(k 4 7 0xf403f691c5bac62c0e7a0671)
(k 7 12 0x9e7a14db89e27dbdd8b65e858ec3f40ead8e21ff15e3044b62dcfc4562c2fe5c059e8156f647e242058fc3fad0e23ea15b8de58437548b67a718b06e0df65fcdfddc21b9fcf8c392d8562c03dd8f20283ec95db82dbc858ae7ea916c727f62e872bfe5f90793d5b1cf18f2970f9e783dcf27a8058fb6ff3f10e39e626e424a00c9c2a37c7f48fb7251ce6191b547))
(br 182
(br 188
(k 5 10 0xf7da035039fba300ef51601a7ec298f3459fd898860338bc8067107)
(br 196
(k 6 11 0x1ba1ab8141e8bc4aaaeb64588b37e31d0e205790e62c055d070ed5a059598a6f16d85b5fd284e7cf0400a7fe7f33fb1bbc8161108cf577642de789ebc67e223de4855d214bc4a9bd81cd)
(k 7 10 0x1723ce08ff702528fd43f46907e803d940e7a3da8aebd47986a006f3b21e0183dc83f10f66e48e2cf01cd4370eadf1b08030fd056b43507c6f5163a2a43f40bc7f8161fb5b9a1fa83f5cf0fd43f5c10fd310743)))
(k 7 12 0xb9a0f2323c080703dc29e2189b805cda5230751f644700b9a0700b9a1d8f72303a3e2c3014cd278f084a6e01736948c8fb261ab48e03a760a463ff6e007ec8fada9182b4af650cc2be762118b901e71ea516cfd5c21fa460ac2b0fb9384627fe03cbfc1d150fd47b506cbdb96486ae370a385be302b46bd0fd2b6106a0623c9c5b0507c6a48c35710991)))
(br 117
(br 101
(k 7 12 0x2cb0e6825be0a424430b67edf22da043c4094f56cb3433ba50b69e3e200b2b3d5b016dfa86320e8440588a7d82b095535c1016869b294cee5ad0874a16c848609ad1930c36052132246433b024d64c1bdbe43e3b269ed83e2b61f88b0955351c46d8789287a523f77294b62947ccd5a4a503e75ede3886e7f9ab208f3423099313)
(br 108
(k 6 10 0x930768e721b4328e6a1086913e301fb6291c31241144cec56424a0d7040f042724a089489a38590275d8902bb15893813b00f93452d89c885642460132609e090982b14943)
(k 7 14 0x4417991581092ac89826396191c1f8a44d8435e08d38b0ec864c49c593c55e452d91627a3f4378b22908f2de27bbac89928580c929c8d8223f044a40e1d03bcd02c0e1deb7708a3e2669144c84940e8ec572212460b8196d098385d83cc80e565d9dc4d241ba481d77210943)))
(br 119
(k 7 11 0x4089e1b49102324fb13d1623e61a97f86e409082381b10f452c411826c64c378bfd62da366948bb11369003476f0093503498b6233f21c157152860cc780f4f8f28af4abb0c9a822818d6c40f08b966adf261140c11229a86a322af60ba328a0fd276a0266e064ae94fd6d5c388f44c24f955c2ff453ba90d)
(k 5 9 0xae06aabcab21ca42cb031ac9803e51a8a835190a898e5031a9ca2a1327)))))
(br 82
(br 111
(br 151
(k 7 11 0x6cc621c6c07be78888363a184458c4fb418361e346e4219fb7eb1879a78f60dc182160a19858c634c8ded3471d350c4f634c3d3c434180e874fd14502c4f1238633113ed3e97440fe650c6f9d3c157065392e8490da252978350ded984d30f830721187d8d8aa138e9a84e0fb09cd43d3c308ff4db2f1b576d)
(br 165
(br 67
(k 5 10 0x12e2e2cc13721daea18c607e91cc4476aa5c27430456c1f73d2218142c0b0ba5e113b1b)
(k 7 12 0x3087e87f85ee21ec74ae1bc3fd3ecc43d11261fe1d0751c1b07985c45420c6f4c1241a185ed304a799a6091750eccd30f08e52c2da0c6de1fe4bb889e5c8ed98c243d107e1db313c463e520c3c5c456ec08e361fba618e4c72178e453d212055560da394b09669b0bc6c9b5d43a3))
(k 7 11 0x18c8a5e8891b51b182843012aa1fb4618cfc3193ec3cc11051b6f03f4d3c0292ae47ee12888b8c64510c5f4417229a60a229a64317d104a22050dc22c65d01463d16092eda2e2fd26c157029b46e941705d8c630baa84305178b44936d2f0241b6111a33b)))
(br 113
(br 132
(br 171
(k 6 11 0x4c9c9d916990fd4ee24031a51facd9dc483f59b14b36768f8bad094132d81f2d0c1e87b80fd17f47c4f72d84396bdc7c4650ec9512263947c407987a6eb489351547)
(k 7 10 0x329b7a244a646407c580caa8fa87896637930de244c890747ef061c9135a4755350b2970ad2912448cd68cad10f891233320c88e449fbc19a88d157375b1261224c3a2c13b1b01f9d50a8f884c1fbe59a8976a898aa6a41954b7326e0ab0429765763e2271e1288b253647c44c1f907e464d913c13b43))
(k 7 13 0x8607e3f2691fcdc3710a4a1e08c124a18e91e6105cea8fcd1e2c23ea830a3f1ae7a42fb992135304dc0f8e08762e00c77826e866084a3201c58b33b5d0762f22461204c01e366408a7daa4ee8c240b04c8d840f10e97649038986d9644c941f11d9240eaa1dc14305))
(k 7 12 0xae610589c0b6f126a3308988e7285fe9e29b1f10ec0ea361231846c30838260f89265913396f0b02f1b49037133b09026bb9904cc20eaa43766760e8600ff0f8ae9d91835a502c640b136f20dbe13610d4de1a8de98261d8e8761d09b785ead0c8de3fd5189a48aa1a81db33b9309f06261286ae0a0a8e5031ab043513717b)))
(br 88
(br 110
(br 105
(k 6 8 0x2eb956e0e8164c9183e288b48a3448aecb918485603c8e340b8b610f63a1a917628d1748424992a494b3468e8194f150743)
(br 147
(k 7 11 0x54ab81423632dc8648919f88c7761852227dbab83db308ea42bd8c6821b1db9080a91d4c88482b929faa5260c5715f3415edc840290e29285888ab823112ad18491a028fec642108dc259a878208d84350907a7e35043b1bb8b0c246438d7f0e52f4ec26ac43c56d1d)
(k 6 13 0x61048b72ff641846c16ff76ff23f8c821248938a4a54a2c1907093901d1b03c7e1923611560c91e292c697f80e8cb09a8550e83952121943a55073f0aa0e01cff442b109194305)))
(br 113
(br 105
(k 7 12 0x1e058dc58e30b22a38296ed945dd29d8dc68368211fd15d50f1da760e2eb9410db87cb822eed9452c69d8d8b6390b6f25116360708a460b0f61184a53b25c8c242ee2ea48b1b0485e068bc2a3632855741ca92e83b8bdfdc143)
(br 147
(br 90
(k 7 12 0x372fb00fcbf97d908b72149005cddfc84bec459da426e938a4a2a6347f210dd6e214943094562cc563b3f0dd1f1686045ffc3cf28eef411045fe4aa8f8b0b6f1176e117caaf932cf6c35b71568c8b432108be9a90decc5645a1b7876239109)
(k 7 11 0x36c0a1d8d6449510da4fedf6029256e91bb04a13159526d436aed9266fb19394bb8b0d2df77a22eb48b25930b261bd2a4bb2f30cc58a85b786d2f70c9ca7f5d8492293063f8342a22cbdc0a916d1d))
(br 117
(k 7 13 0xde34928aa12024ee34bfc2507da341a1520d6f0871494fd640b1f864d435548943a04adc921257485550f0472964d34a0d3289817ae8d407dae835660c248d836490c8fc9d86a2ea1aab681a858771ade0678b590ec5fe33ac8d82dbd8a4a154e46a230993)
(br 171
(k 6 9 0x1ca548985427d7b94e5130964dffc1128e6a7a0d40e1e62069cde808a380d3925c11a5762a11fcf5a1c92c9c58548464c2a4a548458215ad5d)
(br 161
(k 6 9 0x1271f3617f85583e536c65265991c543fc190d41f274a0c9e4158300f2f7bd1161e3739556d)
(k 7 11 0xd4f437478d41adea2cbe43d9a9e848353b11f27175a116aada1764c342e86916db5a722e8845d109da2406909f81a990363c7689114841c0ac982b76078c15d07c9acc59281ade9145c3552966da1e1f8f55cac3b3041519071f8478384a2ea419085b41a9d8122523c562c3521c15d43))))))
(br 116
(br 99
(k 6 10 0x1eb20de083b5981cf43b1b1b43c137ff7915c2a728ae76daba01e42b2bb14a6d6f0b643596d9081d432ec57d909b1c18b)
(br 103
(k 6 9 0x9e25ef2622ac9e8e56da902c95838fd145c5b89e2722eedd0c5eb7acc98286f1777a3b26155b)
(k 7 12 0x1172c76feb33d1943c16dbe942edb825a9596d36c1a84889b68f22d649413cfc33b60a0f4940909e135e222c954492dc2444b7e50f41188d4edd28476615455bd2edb84fb25597f5bc10741245d880b17ff2db8926fb094121fa48af0ffb7025cb63821d5b9357)))
(br 103
(k 6 10 0xb2470b17a2f564e42c591831a01e64848c178a4a0229915c891848222a9b8fc360b2443a07236104e0e0fe908c51b13c1c136e01ea43f176f43)
(k 7 11 0x678d13c3397f96714944f0e83d840ca3894c25d0b2345b0901f1ac24601d3cce5489a1855a50d6ccb72a6448c3b04e23825e84c7a0ef046cac350b6f284519787f3b1f9588d3d4a30884c471f628e0cde9ec204382925882eaae09fe82fb1306de8c2454a3c43b82136f4357)))))
(br 70
(br 196
(br 116
(br 132
(br 170
(k 6 12 0x29940f6d0e827ef19c9943a0ab68769cb882adb3fe01e72da1eac670bd82bc15b4df2db7f513e6c342fcdafea9b0501)
(k 7 10 0x1c97444a90e45c0a7647837bd1fd5dabbc2708fa8387e0b0fd3f77a0780f076d18c37010518fb5741e8e238b19f81d3c0783b68721b8082bc9085ee15a3fefee4f539334390d82e6c0bed8f300507b94dde8d5b92e42a66eb405b9397f70040dcd9cf1bc84f050fe9520883cd52df2048fedc8a9639b5d89))
(k 7 12 0xa0096614078191fd2f137ca14e402e6c340f4bb95b40407d6b9cc203fc040f4f723ebb701e021d9840507091161201e1e716023fa92394ca08abe088b571d15c07decf988be34f9824e40455f043ab60a2d87fcc5c1314121ffabb533405bf24a940dab81b9b050d0ba362e87b6809080ff15029821d5b02e36828fe813b6034ae36179b074676d0f01d3))
(br 95
(k 7 12 0x57a9329b40790c17534202ea4341be94ec42369b81ea9529941bdbe57a37a2c7f5fd5021a1662aac8c1407c680e423780f6f650b01b19820fe89f561e62aac1489114061f5070e406e7015e42c4398cf7da9b0e5427b0f8b6f71)
(br 151
(k 6 9 0x1a68a5708a1e089ca0ee2f6126fc4508b0e6e117113cda36ab8d83388a28ceda1e020e8db8203ccdb2e021b445c56fb044229bb6ec80921abb563)
(br 81
(k 7 10 0x21c2dd08426fb56b0aeab4300f438a06c86d42786a85bc142a82c1c5b5ae08651b05b7b18571b2d4ae2bcd8df020a2341c5d0b0db19d8b955a1a5c4f3582342045c5ec8b0d8b6390b636fad)
(k 7 12 0x390c474210f042f6f05054d08583816dec6014442488ab97422c08b85f2052e8d8097e1d22810d3e4bc49f74205a6d021a0a37984463785b180505c36cb4a10fa60a1174c5c340418c023fa921c684c16325c047130a5c01431fd8d01c1740446828bdc6c16dff123590ee2b50114f0f3028098e2dbc2850c144506c578fe8f983fc14091701d399bb)))))
(br 52
(br 244
(br 98
(k 4 5 0x715a86af601ee2063501)
(br 66
(k 5 6 0xae51843c610110c8d618511a0ff017935a4204db21fdad896f)
(br 50
(k 7 13 0x18f2d8402b4a016f95ca6e24435a0c90cf6631b4040b1a015ca17808b3bd178ea180135618f906135073798c357b0235d1fb37c8ca0f9b697880db9960de94463ea4a835a171b100a02638d03f49ea3170c884f012109)
(br 26
(k 7 9 0x142d303dec8d51b194231bf92e7f254c63e63a5bb1426e26a19c04231c44612c62e03c4c6a04da84603eb1a5b2309632fc52cd9d8d40414632d794631d0171f32f33af40400c6ab5bc0f999cbc435a109b910963b76d)
(k 7 11 0x866a1ab6846658250c143509b880db2bca1dd309b51c4951c40c0f0fb4f254e26af60a8c30a1d1841c1763c724289308321b8d6f1926a5b47c8a1211c6447f43f348db84b1802df8f98e533b2d982eb506c141eda3185c31cd82863116d3b16ed1710160f711c43ed3c2e8d8ce1eda0607cecc4f01e9ea10ff52df9a2e24390e7ee01e9e3e6225d6d3501)))))
(br 208
(br 62
(k 6 9 0xd4049a86d01031f51ec3501ad03e6725b119ec032a358d4197b06d5d1fb0ceda5e202df60490e43cc8866b4231465ece51cada6a18e441f30f0301d9)
(k 7 14 0x74032a508f7ca1d00a182f70bdef40f79210050c0537a5d35210291be789ad10ee20d5c5ec590db18dba5018140635bc4c89818d7725c4866a2cf85125e86af6016fb01d1918db4dd662ff9fdf2c5a8453d4037f789d93256689174f7627e63d8043fe432a2180fd2388183743119f981ba1802069ea3f38d1f512b128bad09))
(br 232
(k 7 11 0x8961ca942e50e8050c3b1cf135a0331236438d6f186b5cf378ce56d7f87f4b2870a02f2ce710a18861b406548c017da9b896fadb705c35ed079fc31a90becfec607808421aab624370d6cf25c4b502f2a0b9d82e138504c2e6adf61edce389740b4a3ebb2860081d5b8fa832df6c65bca8290f0c63fed9e5132309)
(br 62
(k 7 11 0x71108472212c30d6633083c64358398cd68435012bfa079fb9c81eba11b346fcb0482808a9cb56846baf608522121a9c4c742388e2baf63393d360fdb94ceda02df624425861acc661078c8616b319ad08c363013225e4f0125c325d7bd9)
(k 7 10 0x8d8669f28461e4699cb36fb1d1c4046110ee21d872e2c618cd4baf6018d22c31c59d8f24f0fecd4635d21003b24f705cfe4130076503cf135ade18c2a55b12de732a1084392154f21ac6a4624e5c40f004e263478c65d2135030760a07d09ec025180f630f5912309)))))
(br 40
(br 208
(k 7 13 0xb3096f2ec433f10eb4643db19d2021b5a818d151adec9710046d845dc6802de866a21803e341c2f727bc845c402de03c24025f3b503009c10c6c15b1fd21009e5b5b110cb63680db8366f9072c642432cc79216110cb3e70da6eb33084f50bdf84fed3203077918d0e1c8882139075d0c6b7034c6cb24ecb680307890e46a42b3bd096f95)
(br 220
(br 132
(k 6 10 0xe17cb0798f8b00cf21711e36c64200bb503135a32cbe584890c67201e9081893971018486ab3748f601430650cc4b18046c01038d)
(k 7 10 0xd311a5ed33ff2551a61490d51f26106a49b10d4cfa72a12699b2059528da69534eedb20f6e024d52a699244a87980c2794a1b70f34c8d48848c2308d8c21e921868da636ca86d95d91852ad3bbb70110c109a97600d1a19236ad33ff019018fe80617f6d6a1b4e3e45a908922d908496e212395c1))
(br 232
(k 7 11 0x112de24424090b123c12841dacdb06ecc050ccb468dfe12de762251ade09284e22b828050cd4306c56f8601639896f7683eb421996036e461c4eda93245d0c1c5be5b6fea3195fb41e72230995)
(k 7 12 0x49c12143163978600803460280b820ef54050c6484335019fc87aaedbe340457b123f9648f24888b7c83679112feec91fc88c087f7210f6fad0725b213ad92c25b8047f2c9432306a860306bd243afb086018380a03c21c4d7263401dac8801b185c390f006720edfe4a93e5820fc9212548603e54a40f034909))))
(br 28
(br 208
(k 7 11 0x1a5624026035f3216f8d2d40fe81ef40107201e39f35d95230e935010040c59b2c0189d93276c920baae9f31f96d90ca8bbdb1763d9b40c042eb7caeccb84804ecc251645a48fe9427102d8807cb6f43)
(br 220
(br 188
(k 6 9 0xf0726aa30b30f5bb6ccbb882e8fab86352200a7cd232e463880e0f0131818bd4597c9740d396981e920e25f25d6fb2195)
(k 7 13 0x371e92306c4df9600a7cc06d3db202de4210831d28060201afc908397f789d900a10f1bc84244afcb247f44f1ed0787a81e5be3e2c7b24b04850eb41b014ba009cc4806420280373ed81e1ea03a6389220f0197125621acedbc7682a3d6796015bc31c121438d0841747f4065491256fc0147bcbc7c8008fac688491b50023fb2b82461c6fd2e3ff7196ad3c1c3))
(k 7 11 0xde1bcbc05109bc04a16b4300286035ac916305c040500a184d18054348b4c7f6fbb1bc57087242459808843d84b789e2fb143350224e425bdc40faa5d6212461b809a96b1bc2ee2862601e7f64f7649199212491135a0373f10d43034e425bc09d395)))
(br 208
(br 4
(k 7 10 0x1762e5e712036dfe2f310b7c68bbb7245636a18a1fdb70fd95233ac36cd0925e603c4bcdbc4f99799bf9e343781e3c01b3cb3143f20ffa0436f19bf6ed4840a46c22b280ec73213911091b0892589bf6c7b008fc80bb7c787e7668b00a1f9eb23b743)
(k 7 12 0xd83f6240180712df1a244b36f00377cf1a2340f1e46d9e585b1fd0379e95b5216100401030391959a25bc425ba4ca86a0d464c2e29509f605e6ac202e2065e64a802951fd2576c916d9236f772e120fcd2ec5248fe812de0b8020e039b87e7660fcc7f424c58bb743))
(br 32
(k 7 15 0xb03a42861083200312af3b0061e34cb611b30d7ee234045c6a8bc04fefa41fb808ec00c6c48188d8f1548424c7802437e46884350cbe44361916318063d135a458ec6f00c4849c86321448072143000c49d8d802061d80a0121438d06a0612ba25424494331)
(k 7 12 0x245ba4b2c0d07ab653e6b72133c86d90c6de1eb1a1acbe58491c3c518d5a0c63e79f2c59507eeecb70031ac3b316612c30f308178d7dbdd9643d49137edcb8e25a8383c27d82987660f3080f8dd303c5db2b18c60f3e602024340086c68c723b610b4c5a8383e44bf5ab7d9643d4028083f6636502536610d004010d9f37fba3)))))))
(br 94
(br 52
(br 66
(k 5 7 0x618383c61878a871157b04a1ec621c1c1e3787a83195878616307a5a1)
(br 50
(k 7 13 0x543190b48bc11ca8c622c9e57441956cba79872b687406c65300ce231cb90848191863cc61bd458c2bd45e68e92a50b083895150f0d4055be43197894ac1c0cc5af474a52fe8561f6318c84a18191ff18c7f65cfcc13c1dacf61b49e0650d2a981204adb190db89e8fd07a1b4f1f32e8472f1ac56d472b8875ec5e8c83605a5a16f)
(br 26
(k 7 11 0xa50c76e3218db46fa10ce0fa118cc2763218db40c31d094c2f29bff812438b02574d43d41a978e2f6048136207cba9d684a713186a668320e867e66f18cbc396858c0fd1f9942630942a9cb80d4fcd4c24df625606bcada368daba2a2f30c3e68b109bc170f9a2c426f15c595)
(k 7 12 0xc68e0616a068ebe69511cba6f14e343d48f909e1e6f3fd297143fd237143d6c4c50754d4230b18c68d095743d74442b949eda319ecffe16db47cde41182a0ac28356d0a87d863a119093f316c712702684857452a998ef6dc31b08432101584ffcbd07a0c3fa126f69))))
(br 72
(k 7 11 0xc1448863daddbdbe45a9bf6ec740123a7bbb1ec50dde09fe87e6e512429dd9f98e87aa185e9590c0709a1024e2f6de5d9bc1e6190c7e4c31187adaa7e86f3f0435d22b7d84353bb14d1232df23443d4078ff8c8c26fbbbf2d4c153030ff)
(br 182
(br 66
(k 6 11 0x631bcfd7e01dacc676294f6d605319a8c6061385f87fa180e1f35e81faba2f47f53f48c08ad808adb7c80d5cf606f94764e4b820683de5271595)
(br 90
(k 7 11 0xae3154cc615edc634f6f9ed0d4deb52b18ac7360122363b51fd07e4b7432ddbc64d14280643b700f140fca19438aa607e50c6f3f5f82d2825c500911818fc3fc37c8fea142e838635b3f3f925b795)
(br 50
(k 7 11 0x9fa5f87f86f1b05a38b76f91f9824238e9b96a5e8feb48fd86f1a463d17ff3f14352508d87fa6968958c26f3f0d625be407d0814a77f4a0537ff613f0e8c6b537b48178b7835acc7a201d4cc72e321c5ec0cad5b58c12cb86d25c55303)
(br 18
(k 7 11 0x6f93fd3ffdc8de29b7c8da76184fc3a32030b6a61595251bd1c1bf954a1ea255745db923dbe897e0451d3747a92ca87e228e97f4a373513f40dda94cc64a3186aa68e078a1ec1e1fd379fe86303c569)
(k 7 12 0x4292b683892cb80ade0b61faf26d04aba4515950950c019ff8c209b923c7b94250b8814093898e5c1a9384ada159589b70c6065ed29bc67318feb48c6358c606350f509400e0fb539256d95c5)))))
(br 62
(br 202
(k 7 10 0x86972b0ff6ec0b0386ec20384ca805952922c0cc5a1829958392a1feb91be6fdf8c183c9584fc15a3cc948abd2f48a2a8488a2f3612550d2e322f656ec740248ec6b61b9ec075301e3cc62bdc583b7b5d2703)
(br 232
(k 7 14 0x3a2c8d55cda08c79392ff1aa98f201ae9381c85d157a7e0b85d4f7118901a03070581d9c85d157a7e00c033705cd605a57f52840fc2509cc492803350903b0b0db58151dbca100cdf21f95c7c81f95928fc860982df27ff3fb90acdf203253fd00e15b79f8e263030ff4314d7231803075303a322998c0f6495592597)
(k 7 13 0x3e543c99aae45952912e1fa0c8ec94fc2187f80f61119291c0cb912ac2e708d8601b0a2895e9184ec477a4a471d0568937c9ffee4610df3122bad1121fa121fe0ae7e560de3b26d57892504a153f13812ae22d08baf6e20d8222bd282bb90ff022564a0cb04067647cd4a218e49745ffcfc0d3d84fd15750b7c84f5715c2af606d61f81aa16f9056f)))
(br 132
(br 117
(k 5 8 0xbb01b0c8eafeee34b534b140695ace083abf6d)
(br 119
(k 7 11 0x8913c740e4ac1efeeca903fd3cd200d1f142b95ace081a670df37b4217888f8a5945151a5b40bc42f11f35fca8641b0ae86976452ecaec1a7fa17bb25e236d78bfc34978af53c3fc6c82f152ecaedbe62406e9577420d2b25d1)
(k 7 10 0x39514f627bb2c8272b628aeb38262965b430ec815dbe6240593dcfccaeb42bb2f65843fc54b7c81f86836afb2852b25d105c12ece882e4e689655c59396ece51a8abd8bf0f9916ec4f19a171)))
(k 7 13 0x5aaece55ecbab416d8eed2a2547fd778b165c83b2f9149297a0e4b87b0863033885ee08fcca8491c230c1a5233b0184907fb76c5c10fd0aee40725432ec530c63ba11254eec592b2508776219adc8c60f0078a3a8ec234542c6539708c60919d80c6329cb81bb918b7603039421e4a01803c51d47611fd8d))))))
(br 97
(br 86
(k 5 8 0x38804c60b6c64a80b6de85f978af4045b636888719a11f3)
(k 7 12 0x1f8edb65a21b4711b47d47cc6dbdd9b13445b4f1b6f6dc10c7ed2bb22f766c4dbd110c278fd8f9af6dcd4246dd3ce2278241f3c568a39b2b136f44c545af6ddb40c03dc62c1f3345c4bf18c7cdb438c5af441b0cc6dad11f33f104e3e65e808da712b2186f647ec1168835bd16a6b1606a8b11531f347003a2008ab881b370043b631f318e2db40c21e85c471d91969))
(br 79
(br 78
(k 6 11 0x3d8990707d082604c748490cd41c098487d0b881a89858059a87d0828e2528383c4310cc20e0f3f101e0612a602f1571368fd80c2bcec15426da501)
(br 86
(k 6 8 0xedbc71831ac1dc884c0f1ff05b50bd0b130c8a9131c47187190715226190fa11c42aa1344173b6d01)
(k 7 11 0x240f6f94181f8a4ae88a9094b8ff8719503f14fc40f13cf4430a798ff213620788661d13f120c548999ec47fc3d43680a1c9e6369c4246103f7ca0f0463f6558309b103f610707e2ec81acfc42f107b6586968401007665c29685ac1ab0b8d8c08e90701e2603c4c03b0d2b580f135282d080789855c5ec19e1506da150159)))
(br 91
(br 66
(k 5 7 0x3d82a3b098de0e749467e130187b184f69b6a84760301)
(br 98
(k 4 6 0x358b6d107a99ecd101)
(br 78
(k 7 10 0x1c40981c254c6d01012010295864061e2158ce2b078c8de3f131b40d8c31a1bb41b1eb08c63d98edda25602a1e16261e80f6d63033f1086e507008261b43c0c715485cc601878c7c9ff8013b18c0c4319b704c320309d9)
(k 6 9 0x4f94079f8e880e0fc51ca0e4a879cb2fb2084043d090941c16d3c0757c18281e430ab6ca80acd0941ca9093b0639923a78010f6d03b7))))
(br 85
(br 110
(k 7 11 0x1d8287a4e108b72209a95a41ff6cd886731d2a5427ca120850c3b6118c221758cd4240bd2b6c1ead9972dc613f1d10bb4a03690116e1e61c949166a588a44c459c98da2061e2dc242370a34ffc4a10c14d100d1ad29eb5e2dc021293ca8c6062f684c74a1f61491a21119ff99a1fa2509dbf472b449f148d11e907)
(br 78
(k 6 9 0x1c41c1eb50640cc7e837161e60986f432d8af431bd6f64649443123cab606c60ac3f6ba0ee3f4bb4a1d8b30a5b0301)
(br 98
(k 2 3 0x8771a1)
(br 86
(k 7 13 0x10c6fcb05e3b3a23b0764e28c7fc6f07d787cc140dc18f5aed446a476c3e6154141c1e0d77a6e256f6303b07079a2443978ec8cd082da244ac6cb05cee945d519a8a31d9760c9e060ee0c9c9101b38d33701f2a1d9a948488bca812cb024ec721b358906e350f031f301)
(k 7 13 0xe9c30f0ec0fb74e1838c28b1b92a308846e8b350f3055138b253a62404b0b0655050706aa50f30ac264a2a8287b18865d18c7ec318383e9684971540f2a8f9ca82e95c49a86241ae8184a11b388e6a0958c0ce4830ab220563e50521e749ae1895bd1860c05d33b01)))))
(k 6 10 0x4183ec0f07dd7ba6dca12f00c26098490da46dcb9376e04e84bc7fc008a826a1851420f008aa8c3ec0be841c03d2b2174971f8878878d0f9b7d08d1350181))))))))))
(br 98
(br 111
(br 76
(br 82
(br 60
(k 7 11 0xce2e0885414ae1323b23110a8220788295e3f7ac13dcdf92cb00792cb4ff1ffc28d5846075efd63fe0237d309de482b966183dd969fe7e21fe05e21923048570347d720c8a27d89f65e2018ca8832ae76d12fb01939172281903578f)
(br 78
(k 6 8 0x7f45701c1d3bef0acf8151fd1df5e328bb7a8c317579f884a1f330c9f66946fd37a81298e1ec8dead9510c36f5afef19)
(k 7 12 0xe8034752a781fe0bb7e81d4f0ba788c827dda94bc4078c78aac25af6c83fc1d92a788ca8b449f08f5e322a00636355715c2f860655ceca5046765f605e206bf6528bad92788c9d92a885b8fd1285e33e19c9fae3fdbb13e941747c8062785f245b3d82e76462214b1e9e2aa366b586265442e764a33de00632a2171597)))
(br 92
(k 7 11 0x6a0ca78c6b4bb470248e058120ea501c6774058299d4a028ce1e087f30fe89e31ad250d4453f1cede4a562b4c5bb4e055ba3e66f4719f0d6457829744709412472f30352982ef19690322f16f506467170653dbf4bb1789768a194f102f16f519d66ed4a078abc473115e8e0a12b757467042edd81fb1f313eed6419ab176bfbc5dd12942bc7ccbab233abc173f76f5191585)
(br 182
(br 60
(k 7 11 0xc67931747ec2e8c8560a01b788236bb38feaad645722c781fa0185d1c0f9abc640888d7ed9c7f467ab07f2cf6e94824c9a700d966eb291b78b7983600d3c235a08a38a26111b7885167abeb03557030fc1fab81806dd471fd20cca67ab53)
(br 81
(k 7 10 0x2785b38b6670502e0bd291e4417670ec360a3e6288a2055b14c9e1e3a664762b177904f5fb674513223310d43f8f74f09fc64c8d57ec0b37eb84a763fa0fc3faab2f892958363f1a8131ee8f9ad5d)
(k 7 12 0x2e8f322856ba3c86aba5781e69ece15c6aba451fb0355727a98545d0ae08ae0f25fb250b51671fd0305d1b4f0b85d118d81d12d796a467e175722cf86095cecca0ec5de57aa62b9e57a1a0fcca56094622e760a1fab347ee0946a562b9446b5b82288069e8a28c195ba21a86cec05655da5)))
(br 132
(k 7 11 0x1a8880c3b17310762f974e058343b0503e6b20d02d9d45a23c8193f1b8b814541100a3618889f80a775a5606814018d79d939632c761f8d8295b081b0fb0c817376706875cfdd1862f23c834ec518c9141a67375102ef2bd1547)
(br 52
(br 222
(k 6 9 0x581919468e4bb88740ed448d740a3110b19af025111323246a2474f670ec2c88f4777066708e5e63bcbccecb21335edfa930bb5fdf0a32c724647a31905)
(k 7 12 0x23154fde0ccb46078f98470f05b887413e8cd54a166ed94af28eee0c0ac36a23e637ea4ddf76320a0dacc6ec306c1b050791103510b6707eea205538761dd2848278fdcad442b05235d19a371f325dc43a19695762edbd43e693778c82819050fa465284a8ae819510a2c385476791))
(br 67
(k 6 10 0x121f306de5446917a5fb82ae0ade45c00de41585c063e662a22a03ccca3b230ca1e11614cae212ba24c5c3408b0c0b159d87883bc39305)
(br 81
(k 6 12 0x76babf62ff0576a0a350243b231706203159b817553b1846e0b9d8acff9c265443f05792e8594e188e40c538f32fd4e2881bca381a5dd102f760885c9ece0dc2411235d45)
(k 7 11 0x1142fdcba9854335447cc23a795de41b84ae8d757228af854f6707cc2a22b38b5235d1fb09e15512b88ece3fa061a85c309f88e231b5722cf83f050148c054b99c7f42e8baf62ff51074ca8305af083051659cbfc14cecdc745c599582f1e24c8c0b91f3a7e82b510fc142c8e07ebf6ba67454fbb))))))))
(br 64
(br 92
(k 5 8 0x310175505cd4450283848ff9596605cdc51828da380aa50aeec34c36559)
(br 82
(k 6 9 0x470a01dc61ee0d4dd679201f87924746120be14d21d80c0d4a40b925f46c20a424a52528c0f9f122d771032397)
(br 182
(k 6 8 0xe6c239a997404959ae6b465aa5cb229974b22e96494ec02b0817735f8480a172c80a3f24a574a2fca3655125c3abf571c57432d287454a36703)
(k 7 12 0x19e7d26424ac22dd8a20628816948c17980a17986ac9a78c0eca4ae1417e480a1d97c9584b080eb88182b530cd237d14425741b4b2e047b285b50570ac20ba9f2e2471742b05a50905c462fc0c2e2b1ff179871351940971bb106e628ceca6cb4a0a28a656604b8ae8b30fb11c5c06d3d86ec4c9468ea206cefa11c9927e5c8c97254f308c674b88e5e6592585ebab))))
(br 82
(br 86
(k 6 12 0xb8a806292fb06e3d1c930645403279aedbef0a80f1f39302e2a07c9a7f87f86a5f60d725971e1215ca43b0561a3)
(k 7 11 0x2e0488d18ab2ccfe6bfa7af29c5e5c61364470f997d81e8f8cdb144c37105e965c947e41122817ef1ddd8160f9f02e221293222a20b8947111ef0a8c81e094cd0588a8b88ae12a8cc8183b01a8819971729dba0a276ba120ae367603611100c2e0515a323))
(br 70
(k 7 11 0xb33b2ec326599046a559c88a80fa559a6574715a95e2bb086e894e0482812ba08dc91f92c87fb28195929cbc340ff6d884090bc35bc7f4118482f1184ae9661125e23097167aba32ac36e66ec94b30af4a1a6559d3)
(br 52
(k 7 12 0x238d4754651b48c3a227d8e268d2dfcb8a5695d81b2f27d806c7cda4ec320786c2376cb460b20495d1b2e982810e1e3ae0643c7465ce69f607a64d703f72fa2e37e655d08e16618482b111780a3e671610514fbb4fb0765c1107fcacd2590e85699bfd367)
(br 92
(k 6 9 0x36706a385715e943401d380a8ecab22ec3401c268d0a3fe06a7e8bb0d0fd01d1b6702eaa1b0d472b)
(k 7 10 0xb22c8ac3fc5f9897f5a1f917d384229cbc1933ac93ec2399d645ecadf460bc1d14814549911aec8851a7e9191da2436a07ea21a39afc231442e561a05cac420cb7b38ad04c8906ad17b7d79dc84fb133737eba5293cbb0f10e86a7e8622f2b43f2c9119095a1f91780f032391a797)))))))
(br 121
(br 105
(k 7 14 0x3a0e32bf1799588c2e9597d58485621e3414453d6110e1a0d94c22859eb0e890e0761d84bf46d122361fd485eb1109e804e0dc8434ebbae0ff8bcc1aa7d952dfa11a9c123692c2ae84e8fd065bf41fb05c29ed582eacd28270e9f2fd97)
(br 117
(k 7 14 0xda042d2b14ff1f89aec0b075fcdea325a21cb4bfc108b9860e1114e33ba084b5920c90e9fe56122c4ad84d42330811d584d1c696639127471a4507e5a16d29581630b04fc61824b64cd55c1fc691a099324c46ee2fd1fc2b9117484215fc642159392d0d)
(br 107
(k 7 13 0x35c5e32e16b5c1fa8fd9a8c834469926a32ba479643223d75a42d0b5dc119684612bb62009037d6187921a92d0bc44f0ffd8bf8093fafd7e2fa16d4b6d740fc86a434039283a462a48d865aef2f3e1a8ab25016f2232e1a4b4bf018c3253d97770efab09042128f2d1dc5e61b6daefafd7975d27)
(k 6 10 0x991d884746120c962aa2fd064bfc092c44cd42bd8884c100e42d24a30484263cb446d8b08837f17e9dc33908461084d48ae77c32d9753))))
(br 161
(br 110
(k 7 10 0xab1583f9590928fe0c9c8331e476a03723511de9d5cdf1286d8d7f09ddc665c01eca792f34f2354e2b1112eae5aa8d2e325ab291b08274b91861067748ec451a151c4b9391bb8224f82a4e0c873ba0cdc87951c9b52316a4651a156a9e66e9721d87eda95a3c884e139a8af1e4f9c8619fba30140e23bd28c254fc28679f0ec9e5ddc14ee80507255d212d)
(br 115
(k 6 9 0x13cf2236105f4c33e09446da7975716291b50d4b109dde9d8430a44bf4fe2e99eae5cbc02c3e2563b0549d448f468941cd3a765)
(br 108
(k 7 10 0xf21388fa36b3d23c01cba8a7c8f0543f95cba88af3e4aba10699bb4f968212505a3f23723192249f0c93e193f3233bc2343dd8871f35e8c9297f803b2bc85abd1129169a3bc958a83a3fa24bd1d473505)
(k 7 11 0x6584038ce9d08c20ee3437c6b0ac41d3680e3e3a63204f22772d6988f311e44a3772d699c9a71a1a1a63e2a2294b43e2de07c5bc19078982ce5a0434e5a168ce3e2deb27234d442cd1c672ff19d647c5be34132de61af1a50110c96b4c3dc1d99690a49f28337355705))))
(br 151
(br 110
(k 7 12 0x754a372d238091191cb5f415cac465fa0ec6e124c9921e4607a396c885a3f87e41dbe96848321d288478c96ab91d888e1a8985d0cbda886a01cd6f4e63a0248e6aae436a334fc670f9f0092d111dcca418c92eeb012bb620657411a32111e2237e5c95dcb4f46d3282d9703c49f1e35190f27)
(br 115
(k 5 7 0x174d426d3d6265b53b4d36fd039a61f1c1273d)
(k 7 10 0x1142fe45628a228e96a882d1119b62760ed141c16a29f8452d0b0d4230d426c407d36b3d03f7512115d1228908a27612115ac0b65d5c1fc457ec768aa246ba1f8bdc229685805b7a91454a4210ec24084b4541d96a291ae85a0b078a42d5d01a888482d45235db5083353d276b0771d350461194852ee5d6d0f9f7b)))
(br 171
(br 86
(k 7 14 0x1142611cf4bafea20a76ee08c2d27713e463348f74c3625a0f88e46adeae00e87a31510e8e723084e5b22168c346ee1a0c2de91130fc4a57af0ed5eca118b40e2eb7ac5fed4140caae0a0d3b0252d051168416828689805ab5f9dc1a32d60276a46c11869c3d528c2fea90773)
(br 91
(k 7 11 0x8a5b29d82733d01ea4530f00f89eb982aa64ea20380f520f03f3822d87133522ed440e7a0f21cae73395921c0f298344c0f118450f5a0780efea562a309525a1ddaa289911d33c6c2d35b05)
(k 7 13 0x7e52c982a5c1f14f9c8d40b4156a7616b5e76f216a8e71929d988254f3052a61bb4a295b05066d4b444770b42d2ba52c44ea11f124c3e23246a2128d34734c94ec47128894a190f891873d30769f212527d6254c89197d82d3b07c51cb52d65c8cb507c65da64b9b82046b45d2946e7a7635a7174b5094b5af7916a8e35d68395d25313b3085d05116f)))
(br 176
(br 91
(k 7 11 0x9f3d87bb1611ec0a489bade242244ae0ab20f89eec4b42a6640911912a5dc091447ec5d2f1521222ae2e8a93b5713b58093d2eb982a02a5bd605426a41455879840a949693a9d18125b15e25bd6266a427cbf4240997ee081d53029687c8802d58bf60c3a0aa7c079fdaa414b6c417ee094605e4454ba052d21b5)
(k 7 12 0x6e045dd842d0a7c9db65bb848282996c8da820ddc4e134601e3628a590370f1052993968a991b50a2c22eafc215a9f9695d286127304c2a62a644b102644b41e4ed6d84147c41fe5c47894f42e4e23c5d2b1d96daa983f5b0b575ac04bc9322bcd0b45b5f74d96a2da50bee8a6e3bad42dafb96849d828c94e8f106489684d484a2d45f354e1d3f9f))
(br 76
(k 6 9 0x5ab586a1f97cd841fb086a8f222887e4a1e9e49e1242a6114f411912a83e239229bacc22929f88e4cb0932b3093505)
(k 7 13 0x25c24114fa9430d2897613fb05f4a121fa2ca7c37ad8bb1b4a7e69fa1aa3402aa8d4243f07eb087f8699d9a9851c3087e54c59cbb4cc2e60b35b1a84d1b4c0d6106a126127d86f064e1f8e48eb367051f100a229730a0c971d014c2356f7f0aa35090028b84c887e5a84d8c183e29f1d2fd))))))))
(br 94
(br 108
(br 151
(br 159
(k 6 10 0x490da1e6086d210f630ec08858fc843b1084624d38b5125144213508425498b09022a20ad45f40487856a36208a4a1e44af4792d512123)
(br 110
(k 7 11 0x363a05fa421916847149097afa3f63a6335106e60cbc8390e7b5262c1a83632e60e4646b1600e5e21935bd1d0073f3ca2c64210e9bf6f58d3c239c842248f989316190d6f46c3763093167a0842421470848c3db4265856c1d1500b3957b186a3b3602d242fd215881a97e84a0597ecb90b186a3a320a88b5b1d2d51)
(k 7 10 0x12b96144b43dc2543dd1516221f47d079a7ecfdbccac158b5144573b088a6a11f2a93161216b2c797d1945e2db1231acc622830f395b99a6d6321d8446a611246cbc0b1262cd65a8e0d8236d4a8788b25118476f08eacb4232f5122c6f58a28bc276b1164509953d0f40e49f2b16bd1d22c5e6584c361dbd5100edeb1451529)))
(br 156
(br 92
(k 6 10 0x5c1417037092f06fde326fd17eda12ddf2828382e97e9945e0e66e5fa320b061162a5fa4ade82b05191d)
(br 72
(k 6 9 0x27ae8a77a2e9783febb3bc533f35580a5fa330a299760a2ec14279402958bd4b4298c83553bd1d)
(br 182
(k 7 12 0x16f2093f3a92fcc61d1b0d40d171cd7e09e51160c629169427821a8ede82fd6f71788251f94ba9849735f80e0f518cdc364aba0e86926026e61d050697ecf98bb563200e4a5f33b4a85c36e50255d630b86e0d941d229261d13d7dc2f52f1052d)
(k 7 12 0x5615e797889e2f5f703f572ef498bc2a9b8c8fe25b7601c241d1f958548cdd8372b161a0483656ba08f2c54c1afd7a6517464194cf79761d2d076680c82e58621e7848c05cb05aa605264c6055d2b070a6351dcd0bb2d399e4143553019372b5d097dab))))
(br 161
(br 184
(k 7 12 0x7bdd8df320a66e0bbb3b1bcac3b4f8769f2d21d323b0ac42a61d9e83464371be64053b0df72991d9781a539f0ec3b2b298767a0d192ff3901eb565d86f7206544b96fab69958a93e0e968e65e0ed25a6331e0a6e6560794414a8b9af4bc8b2d35)
(br 176
(k 6 9 0x1281e128cc285e8edd968bae50e9442e838bc5d19852ecb5f451328533683b765faab1916d889f0a93e728f5d0b92bc17321)
(br 164
(k 6 12 0x22c950af84551e07944bd1d3503519517fb035051eb788b9513c6474bc41685a7a278654c3d1fd4937ac44af08a9626a8fbb076151e94f846f356d)
(k 7 10 0x17419d307232652eb793e07a3c643b398c6bb2a420e49f14c3fb2bc292056574e2c732486d1f3398e7c21b86fc27919432e62a0a1453ee159705bce9728454e51eba084b4a160874bc44969dd869764b86e9e7c21b8fe8ed3921532b))))
(br 171
(br 86
(k 6 10 0x708a292ef3805ab312b1cdce3343fc5a7a1f987e46e52c21741c2887e8b6c48c3b02ff796290e2a3c9ea8d580d8f1088f20fb3b07e98bf790a6f43b736f47)
(k 7 12 0x2d119841c229e308320acfa98a5fe34f0e4de41092c58390ae682a0e1a0862c4635a1c546b360a2eb941ff7843261e10e0b18304eea43f0f3088c8514309e87a2acf41cb41ea386691cec2595a921c10147ade31b949e34827c2098a828212b450f65))
(br 176
(k 7 10 0xb901cba4a0e452ba0721eba4b0a17414792e9e9680742825cc0c9696d52f22d8836d01c645575f41141ea45d2288a129c9f980b4a3fa9151e6e1e4204e0e0bb9a07052d0ba5a0909e7ca2d077dab01f952ae8797229514bf49725514a59f3c13a4b41c840acfb941ff2db165)
(br 196
(br 153
(k 6 10 0x8a560e3f61a2c37291503f79459c83932bc843162a1fbbcde038fc8514140918c0564dbec2f9310718cfc84d38b5d)
(k 7 10 0x8b152282fb393f072f2221083ac1115b03f21455d00441cdc85758c070cd99064ec846f0d450218b022f28b2ff39042128360ad8c5c177a282d48156f072fa3fa0dc541549868481a1ca3c6e2a560150e093b1be25540ab781a0b6ad762a567e5589309d3c317))
(br 186
(k 6 11 0x3d1145c3a0145efc1ba3cf5cc891cecd74108798fd4211faaf8acc2e8e6241fe174ecc43f43d2adf4437210969a92e35034bfd062d38c170ff5fa3ee554109f9892212d61)
(br 191
(k 6 10 0xa9f5a60dc5c450f0ec1923dcc8a0e0674e2cf41d248854c170d0914c1a16c3dd961bb94da45493d61)
(k 7 14 0x1bc445d0a417df7bb4fcc052edcb78e65dd33717e02e99894cec028998c84890c77b2611486a421bf0df2feaed07e98a6109fd8ee3c1c068bb2da62e4d6ed897d0ed2554292e5124203afce616aee0c03ccf4bd5a72629498b03c2d66831930f4b425f45d815ab093f3d3c3)))))))))
(br 99
(br 110
(k 7 11 0x9b704a9ebf210ae87a2094840365c5001aeec9081d01ecbb9690607b68c16d28b2812ef17893ecd95bc19455c28928c81b571ec5e37e0d55c0d565b2e218860ff1922c235d6080f51f9772db1)
(br 103
(k 6 10 0xbb69b141431706edac1795254a416c2dbd2e02dbc71976f9893052e3a0b816c10161b0759051f1)
(br 117
(k 7 12 0x10c74b20ab78d9942346cd334c1ca2b207f81eb7601c6dcc3e62182576c4bc07e99459684431541b1f31522916452185a6d017b71f9bb7f9076bcb78210b4caf6983b356654036dee6bfb116259131ae98431b0a236521a8bc41347bf2d0461b5106a6e27d8885c7a5f76f7036de34849788b2c147099115d02c0b113dcd1f157)
(br 159
(k 7 12 0x6c3bf45c49408ba25ea4a421e8480cb683ac8223b0d84ac5d101db407159715d7e2bd796f040b1b422ca9e81822889acf55c0301f56da1abbce56d4f5012221f605a22069251717b021d58cb59a2970d715c684509a8dc76ab807238f056768a7a0af5f82511b73)
(br 187
(k 6 10 0x1ec2f13f9c1b79458577f90456c071582d25141d03c7bce0793de5161b884de8b8a369148b228488b6d05d14dc56540dd1f65e12476546c1a8dbb82e4a8d8a85723058498f1b3d73)
(br 194
(k 7 9 0x440d420d40d42d62ff0c8b17e0e5612239501316070240e5662877860723056f2289d81c2dcc1a9b80e0b25c8cf40d43c4b878b40dc5eddc02d1606e222c7ae3420f41e448bbc80330f44bd5140f69b062e54a1254512f3700e060b3d7315)
(k 7 10 0x9895fb8815c486b7e0da9f75e06e2f660889238fd0237e418dfc235891f301c5f83984acc317a91982168a6981d83172a2286f16350385ee6f31b8ae8f229a88a03072b01d3bc30262c07d8dd151e0e4617d4bdc078f1b08f4f1b1d8378225d154445070b73)))))))
(br 105
(br 121
(br 81
(k 5 7 0x2b0717489499b8a82ad3d741e7c8b2e858058ab781a0561075566d9787)
(br 95
(k 5 7 0x140b0d08d7e893d22c7a127760e0a0fc8c972b530f014256f0147459c187)
(br 74
(k 6 11 0x186fc43a37c985d8534d5803a0e5623ab0914c7ac22fd750ec41741d0f441d1c2694f1b3da1c87228238d8b2ecc912348df8c8b4335c5)
(k 7 10 0x549663f17baebd84fa90121e2ac94ad741c691a4bc434e2a38d8470b11a8e360bc4f6567f0e15c24576908e5e0395c390e051e8878d1a777142b9703a0e860ba117b43d880f2b21cb8487a85d2f014ac15c39b92e43691fb35))))
(br 101
(k 6 9 0xd30bc4f7622c54cf72e0244f5f10dcbcac0b548768d13c598d471b0502216088db3b796eb103e25e3a23397e83f676f0a6db2f821a68e0a5351)
(br 91
(k 7 12 0x5311438211d92d4a884cf78ac943d610713e4ad300ab245611ee5c3c54b9b788b090ed25179d8383b099ed2b5d073f431665d4582982c62e94c2fd63305ccacc1478e6b2433b144c50529d2807d32992ec603b98c8de37815526f32f10de5fab1305cb8b7637a3cf8d8512970714e53d81edb2e0a2ce1305b123)
(br 86
(k 7 13 0x12dde2c2861bbb10778a1d8cb598c8718a0b3ea21c769fc5477ff10e3263bd08d740f7176b31bdc959721de2a395ee468d414029d88e6b8a3a158fd46e0ee60d6f48706c94871da3985cc2ee99778a0531a881b989586e461ccf5841c672e98c0a1e1606d4682958d83f51b828e8462e8d8ba2eb789fa83995ae9b8382ccec1ea45d350943)
(k 7 11 0x27876a56d1b114bb1b2e9f8a614ceeec269fa901ca6298d8936984ae9a84f7308eab1d37b080e03b9847e700fda4a039751a560ba610ea6db2e0eea46a0280a5325056bad639a7c1b2b150706dbc1fedba5c12a99af445d338dabb052fdc116c0e099d8541a531d4319)))))
(br 117
(br 103
(br 90
(k 6 11 0x15cac3f0dc654a24dda187c45db2e2815a79b749f52afb83208cfe94a5efcd23ab83d1fc7e87eee17ab643fb165f702ce39a2ca38985f349bb2d)
(br 66
(br 167
(k 6 11 0x158722d0ac9fb93c9282252df208cb64c3e20f889f3e0f895bbc95932f102e6e15c38a4c569c482a871c4dcfc3e3760322a45c99284ac992b8821a9308583e25d23cd)
(k 7 12 0x3882115bc8581ebc954845605c94ae7189017792a9087e1f12bcf6f70aaef2b2f100f88abc85a3815abb7b916614688bd33085dda8861459287e088223787257118461469f9582b03e3c6c21487c51cb4109dce5bc2c0b4fcf42d5d23cd))
(br 48
(k 7 13 0x14b26699760c8a698161b791cba71645150362a2ea3ed1e245a3ec2a4a2e97ec9cd9264987f89b935d928832504d1f14131f8ee3a4dc997eb89de0bf64e6c01c7cc8b2a2a5e499263bedeec946f778ef439b07584bf464ef09945ef0aca83237430e486360ab883622bfc88b32521bdc5e22a7ff3f06c09f29ca1315054662c1577a28e9760c48716218483fa426f2f5932d)
(k 6 9 0x2b238324502c549493178a197e85d211591cb421c98173fb02eb41f12b18af23e68d152f30869b0a8e28a5fa499ffcba38a29685d43c57fb))))
(br 101
(br 184
(k 6 11 0xb0e47359264d46dbc0ec6c790b6f1f1013dd69056b782609deff2b22da7c26521f106ad2109bd66fc06cd5a5823a5a2c869351b036cd592bd3)
(br 195
(k 7 11 0x22c258607e8a5bc118516b24a04cb4c3950379facca92b8811599c9642d30a28d42c350767e0b250211f15f9128a73350902c29afb9d8d5841ae998634ac5916c0ba28fab7621777564b4590cb3bb15b6123)
(br 63
(k 6 11 0x1ae3e269b48e83e271118731d2b06a56d21206a765605fab13b149e6bc2ccdcacbc9e3611236353bef6f)
(k 7 13 0xad6cd3ca1d036c2a214acc3487c562e616de02ba54482452557f58fd6f9523f0762e6b3e2950c926f0b073529d82c65ca0b795fec252dcde431f10352fb1287752865fa2949f61f143228af4fb229a96e08a53b9685217484c2f2de3088c56a2b2185826f0b0425ad32b69cf6f7))))
(br 110
(br 72
(k 5 6 0x2308c244695b080e1d4303a86320363aab772d)
(k 7 11 0x4f2adb40daec180f390581b791f3458a81db7074b71525094fac5224094ffb7ab9b2ec6d41ca8253ed59576e55e2cd8abc51dcbf455c40e8120edbdd929de4ab097e8c8436c909dc1b1dc54a4773ff9f8178a187636ee3a4d87fc4377ab2d07e2ec9486cb8a05b7923248aedc12c59e41b5f72fdb425cd21950de20e53c43659f3210864a3f0e86acdd9772dc1))
(k 4 6 0x9b037cb164506f041b2f))))
(br 123
(br 107
(br 157
(k 6 10 0xa9182315047760ff073f1402c840b23cf0164223ad972504aba118ba4a6336cb916540b58914c6864993ecc13f57)
(k 7 12 0x1502cc4233788d23090da4a0eba025975fbb854c41297bae80b2ef28520b4f0ba29236d0305d090e9cac36d338a8a636aecbca8783388d3119d743cc2361d4fb5c45d63e5228a65d573f22d7a450065a437703ca41f80e0604c3b895d4c0903dd0c092b5d35))
(br 103
(k 6 9 0x1523f190ae162f105e6c1b5485c664c17aa18612516c28cd85451bca9cd178cbe8836228b8a9366705d123f190bc42bd4e6cb8771487c4773f2dc153)
(br 110
(br 72
(k 5 7 0x1b41687b38873f448776096b3889170dcdb881f13560823032d57)
(k 7 10 0x1c45a03e540f99dd9cb66c12a18b72517eca8ee3f01968c89201e120b9295db90a2307e4248401b687ee38a215b24206c947e036cbb96e08892f10982e558980f170dcdb8819e5046650fab06d66352f10d40d8c2a41c641738e08030487e48c3db4032df2ee4688c922a8464b9b823f2046335235095797))
(k 6 11 0xd97b91ec5c1348d1608fc8bddc1f86dcc0270654ed73009025bcd7c406e65e237b687f96236cb92ec6ee378de36171641f9c1956757))))
(br 132
(br 107
(k 7 9 0x5e27a1ca2a5d6d0f1742f13d7302c0b1a9e834253942206355d71394a27285829150e20b2f13d3512a29151e99c3c2d5284b2a15e547c443095dc1162652c564c514975ac0c860f4fc1fe09a85de50f9545)
(br 103
(k 7 10 0x2247ef28716c8a9b2f715d36162a66c4f9a14dc0e626a57dc65bdc04aff67e8a2b974bd454d97b936160bdcf403c4d480e496241352dee339a08a1c0b3d01537192a8b913525e20bc5143f196b)
(k 7 11 0x22842b222876cf9192f02d82058dc0497e8ff8b25f10ff1905ec28a561d82497278164331215d08e32611142fd175ad2e3276ee17ab41b2b6706e16178a286d4f15283b2b37191141d9a82c66b41d8c832c212047bc450c92835228643fd4a04494dc84115984ae82e82dbdc0b2f1196795)))
(k 0 0 0x0)))))))
(br 110
(br 76
(br 99
(br 82
(br 72
(k 5 9 0x146ad4e28aa8543a860ca2c6c230ce1e2578f1b4af16df15c3a1b3b03)
(br 84
(k 6 10 0x367a02edf23201b686e11570f7ac0f101bf9c7e8111714e2e324f0d4366906d860d9daaabc783ba703276a20ed94160c8d84fb576f9940cf406cdc84650386c8cbbc31725)
(k 7 10 0xd5161204f649406b5e07ae35c0c27be3ba2b8070c01d285b3713430a2d76516d3c4f088544306c442a3ea1e2288a31f20048c441b21aa854a40b69e227a1be44fd7115703a30368b3522c025b08bad00c7f75dbc774128c832178614857290b0d8115703a3032a203263862b63c622921174369)))
(br 72
(br 90
(k 5 9 0x1d216dbd43c57e748e8091153ab86c1da448c22cf524240c18ec80ec345b7a826357d43)
(br 50
(k 7 11 0x12ae0606c06aa28888063a01d19862184b7ac798064908fac352bc79377e479577f460792423eb0763c049db0c0f3e91dfb7a87f90bb6836ae0b86c763f47d40d83653562b8863e74e0a8ae237ef2188ad0f3254a40f1ffc88a20fb07be918052b9190c3b03095d)
(k 7 12 0x8efc7d4bf2b758951167a061292254524604a482bdfbc846bafa018174301bfe925a400c3a7f37fd8fd0aefdd7b7c21583bb73e919fc819bf06de4515d910c309bf7580184ada3d243e90cac03e3d9cfa467f208e545b00dbd4178fd0b63e621b7ac79812bafa4931d7)))
(br 162
(k 7 13 0xe9478bdc0f35254066e118d851650461a97c879df80c0d80ca7f8d8788377e1e6078468f1b2901f3d182e055956a3286e5c171861e17010455c971b0f10441e118ddf87984617a71d265008785cd108d94973b1b29790190f0237ea21e603d9476520ec1f2f4e01db40a51095d)
(br 182
(br 170
(k 6 9 0x28d2bb656b4822138f705b49e321826122887471b090ca41e67f3ae16c94a54301c3faa509b481203a1d19f881343294bcc11a312a4a21dfa3dc71949c606253f16f10748e251fdc1)
(br 159
(k 6 9 0x462655c0c1fa804069f230494857970d8b60a55836761951250d4032f321806436910f042308e3dd8210c643b03d997a7)
(k 7 11 0x3a863150f04d99705143d700f66d421822527e2044d6fc1aab81b7881d431c6de20ea1b48222f197b70d25e628da83dd997ab01c1e839281e072a9487b4e005b4233d0045c098382c7ebc8a21e87a1e77e0f53c2a844d55c0c5504cbf3f960b5dbf403190a4079aa388c7980f2f91e8a204b8c4627afb91c3c43dbf0f303caa072979a3)))
(br 202
(k 7 11 0xb079b5d9370020e0b7d56837160b802d207a77b32f4e1b8f27a04c3a6e3b290f27a4a2db5cd20a78e8e2d84dd375a40075c76521e81d1a38326f10039a0327cbc4ffa5e628b647e20f53c0c089da2c570902d1efe8c1b80daad69d876c25601c0c4f0f0997b7)
(br 52
(k 7 12 0x2ecce2346144248f6a06e86560ed546a1219e8c8c145748eb41a8488d5a478fd08f6a2799c27aac1d187fa7f83d2d474ec0f5381c0f5d2305df96a11cb928bb430bb005b43c5b3d28918bb8b47b5051650453c28af89495b324633b34a23380a3d1804f644fbb233d97eb)
(k 7 11 0x12e1caaec096ff025792ea1958ce6d2b9fcc17784f42e4a0bb66fe5c294fc4c37388ef25dd9e106e4a3ea0b93f7ea0bea83f41ba1a5f65ae56d215cfc40613fcfc4061fe0a4443d0fd0a269119908c552b47bfa301f34a9191f64232e84717760a35b861e45dbc889e91cb8a2d911c0cd9bfa3eb)))))))
(br 108
(br 72
(k 7 10 0x560908c4c8447a7613b20183517eec83c45bbf6dd70190f59700c1e84abbfe9560255c0f6406a5b296d7fd17e529fae2637aaf51675824432b248467f20d5b48b1908d5c8663ae019363e6018033dbfec7e89b03089ec6187e9b4647cc7d40fbdd91d)
(br 52
(k 6 10 0x2806da108944c9dacc039110848269526eecfa21489186a1b244358f35ea2c0d1c744d82846728980c7445f48efd9973a7940faf6d65)
(br 162
(br 97
(k 6 10 0x30fb0ac065211c0995e90ae8e56238183b09031372b018061bef7470065247ce3e603c01a39abd8e5d9c5bd)
(k 7 12 0x61d80d441a1480c4c1303e68fd7587ec8c0c1bd6641e7823f368b8b602d3fcfc408fba7e21ea0fc47e706fc7e0aca08e565fa00d1d8746026fc32a38187a81213369a4fc41480d1c3fc303e60f1291f8ca060253f2dead201803cf4700c24fc47e404819a423049f897ee09ca971f80d8f9f388ecf5cbc974a44c85f636461d8d424654703d957))
(br 182
(br 32
(k 6 10 0x9e07b20dc03ae07cc0f666c06f5c0db40fde5be4177648c0f055c6d02803cd57130219bebb6584c18b1d)
(br 12
(k 6 9 0x2883f7945abb7c826510241b07a87e0fd27a86e6104a495ecab819366513c4c1304cad2a04994271ee3fe1798265695c1bf)
(k 7 11 0x4c1d95518e3af04c8c13098f704c13bf0e9c64312b1fe7d2304c7b87a84a87981e6fab9231bddda123287e47ea0b8164647013f9d711d7abfd33744511441e23f3fba511cfd451d79469e2f32bc9f0a020fe2fab9230a35fe4f0984c7b81b9a82e028ebe782294261e22b818742b818767ec470eb57039fba307e219d87f33f92f995878826196f91440de40131fe4957035dd9)))
(k 6 7 0x2c030eb84dc3905c047f2e17d034260d8ec58fe60e83a2a0e80f19c61f8fa800f1abbc9283a138b61)))))
(br 111
(br 97
(k 7 12 0x24576032edbce7f40f7b10f5e256bc0f1f31513c2a6d2f1112440ad793ddc7b02f0f5e4f47688c8bd9103e70a421081ac295fba233e21086a9f26ea38fe8188e5ec8dd89e0fc8ebd948e1817af27c2a3b446704b75584717f85e25322b72eeac7b04f4785192eead6fce3e63dde823bb01b354f5b90c5ed848b688857110305fb17b71969)
(br 101
(br 90
(k 7 10 0x51a383f06dbe4641b0308e2eaa25d8632a500e8c441fd0061346c34b97ebb847819f86c019b91e7fbfa25d743f7906d3c2eaa0ae94032f34b813465fa0bce5d461486a07ba22420b82fb7d0497e83f1937694c3951191)
(k 7 11 0x2e0c9b50c5e633b7880ba1b445e7376e05cfc4de22f39108c03af0b827818ccdd18044fc0ebc2e154911135023b23f27fd9b3642edad26c95e176cdb9c2ee05edc215bec806ef1e60d6bc2e05d547d1f76c1181f088ec832ef22018ba1127d8065d193f1a922360362fdd97930c447fc0300cfc6a1b770b97))
(k 7 9 0x32229e352444f00c663c55ea21b4441f99d3cdb1e206546bc3c05a88fc1925db49e1eca089943f04a7ea52b1943f078e09da88070843c4949110832ef4e14632ca30744b7db673f170d)))
(br 117
(br 101
(k 7 13 0x1e352170523a3607c67f42f1192a444e41d84894a358808bcb7ce091808b09daccb93f2b07c425c10b5b28c04aa876c46b80b191497487046b8f993ec4ff7920645642db1568c6fd02c644f8f993f26c5bdca358978a183a512446428cdd181d2b0d986091f906cbc5a4e107c4dee3082737643706e09317dd703c43aef62088329b03fad1f317ed282b09af55c135)
(br 97
(k 7 12 0x2d812dbe18870a8d7742d9ce1e0821090848c2125850bc4390c8f9d8ca80e06454c3159a8b9070ee2588cb1e24f120c25bb20c64419953c5565fe721562cb11f10c8a8326a363b87c5763b8eefff3ee109770ac1c536c0de1562eeaa5b1943)
(k 7 11 0x96145b1cb789082a61554e64411d1d58ad5506415e69f9a8a7552147fb8a19157114e608fe9082a155bdf0455a377431f313c46a7287e9e2ab5b016191fd6a0dc4869e219a40448c242a43a365)))
(br 135
(k 0 0 0x0)
(br 101
(k 6 9 0x94212387f06921f8d4230d4fdc8f52b7e8768f19171dc92211ba70d552489bf4233f707c4e93f1917cd03b0f108c7c6a45d3509)
(k 7 11 0x842406670f0d40ee20c1078928fea41b2f77103b7925dde9c43bbc9e320e2e1a3b4976d32878911912e46ca1dc650c5c0f0431f33f5529ca962864fc54212507eee1fc8897691fa82484ff47690853c7918327e2f5a1f83f691701ea4b387837113)))))))
(br 82
(br 156
(k 7 11 0x37ea0c4c170d2c432aedf06adee1bdf0458dd9b41d4e260e24aa785009e1b32b864e3623a0a46ab4522aab81737c8320cddd386806069b46416af2e28f074404a51320a17a306c2f2e2897fc109b86d5407e5b65c955c4c8b817b9e544ec6d94538b8361f962d88990fda8cb82e0ffa31927)
(br 176
(k 7 13 0x6a8e44dc4af520fa316c215c70497140f3c994f6329c43405ea3f3824aaf2e0b6338a1f82de0d1b289816c24468d5c142ec323ac202433b088abd18a21fa9c5c6d28995ec03034da32af2e02588321e81565008784851d50060222c3460762e0233945941b598014fb6d579727)
(k 7 10 0x1549c27016104e021204d8857e56f89cab01970a785c50268e002c24faa1384e122b47c6016ca4e13f180d9dd394fbb2e0ec0dc6123f203a34938fce2805e0b7c02ae0d83b1b6d194034a4e15d0b4e2bf2b7c17038191b51271ff1db3e0d81c576fd289385761010f59725)))
(br 88
(br 105
(k 6 10 0x218c210add0da4b76c923832e118460f51285e6179b4ac5852e3607fad2c12125edc1d05d2346e2eb83bb36286321a494215bac47eca7611526dc19757)
(br 117
(k 7 10 0x489223f22329c9172e0859ad92426c65406cbfe34b63561012dee2c72664a7b3431ca48e080e1faf53ec6543947ab64a9bf4fdff441ad8d27e9eae08c8746696513162ae4a90c7e2c1e53398a8e2c654b11571b3287ae0bd7f9178d8ca8325b436d1d)
(k 6 9 0xa90970f6721843a933b289821dde51a5d3c1c645c344bd3824c125c874eaa29d84125fa6087f49b34a5d836e4aaedf)))
(br 64
(br 84
(br 90
(k 6 9 0x1894575aa8401db808b75fee680c0fecf98ae02a1917ff2315c0117ab6f24090269644065e62a4ca6d571f9)
(br 50
(k 6 8 0xa9099f5080b8788191b6f90d02391e12476db404e507a838848ff958da574fa848c07a1e7e544c251089549032564400c8afd826388944612a7ab27caea1b765)
(k 7 11 0x27d421e924d2065be9fb70d2dc28d2d7d0b2802178afc5fe488bfda401b7af084368cdbb194e2eae254244a0f53832df4fc194a0b2ba54d3ca2637d420bcf86806711301a02b10190d01b70e6bf61492fc255c0c39a93cab76f8040305c64ae0172da8e52b296f4e55da1652f5)))
(br 80
(k 6 8 0x4a824da96bc61ea2d486540edd83a5ea56c217996f860ad948b22c7cc741d07524a5c121b525)
(br 78
(k 7 10 0xe361518011d04a925797f82e6ba780b2da82455ed4240035f6aca0e8ff546aec201d1fd4910da928ff83287485840e81848ca0d55c24ac0ad9417a988c96a064238d840c8e996d52494bcc2edb41b19042916d5711c560fd86484099165b51f9)
(br 90
(k 7 13 0x1224650e281f902c1b08afe87f4ac250564a3f28e1584a49c603c6a561200c06e37b2063f39e4f98374a1315c0cac9401e028f0fd1e6646465130bdd8a250a2179e0646420247e40d85f3cfa0b8fc824ac7901ef2733101d1ee28b98ae5179b90512f5012ec731fd2bdd764fbd97ff07919d95d8fc8078a1fa03cc5922f30913ebb017d2391b5)
(k 6 9 0xab4881f337e8097f81f327cad880f997f81f38715178cac186191076920d2f503ec0451124bcc76d7368186d73458d8c84f1913)))))
(br 52
(br 80
(k 6 8 0xbb0753a18b7bb97651b44bb6808514313ca3460b8bd65d949ca108762652711ac243011d)
(br 84
(k 7 13 0x8da03388997e07ec3c355fb05cedb49c0fdd2817a5273d8c22304e0f1252c88cea13ddb8da138f4bb4b4e1ea1063f65a96a3fe0df496cfdc6d5d9f0f6da0613d90714c9181323914f301c27039180e421455247221209e969cbd415f6ee5295447ec1597990da4079b40423e54fba10db6e5127bb65)
(k 7 11 0xf6d0761707b68084c154d9173208dcd1606c8c35cd0483c7cdb40d9222e239a8f98078aabad223e6da0211e6c1f38306c0786dbce7f40f7b03dbf5b6f4740900965270ca1e2746027244a5e60ca06b1091f903aa30114e260996b32711dbd0ac09212dd4f8aa3654369)))
(br 80
(k 6 10 0x2351d843293832ea8bd51ed432da8ca5727610f50fc8393f3074579f2e49d84c161a169e54214680395be8571b722c4c4769e78c9507abe83f735ad21a743)
(br 78
(k 6 10 0x4306201b788067f28e3f25c83fc0fd6f12b0ff41fe611fd21056b50745e71a508bcdf418979d396a33d08da28ae8649c3fd0ec4430ac863fab1a3)
(br 90
(br 116
(k 7 12 0x518240d90a18bf189088c1201cf20fb03b0a460fc8490809618fcdb9f9a7e8f627d8daaa115aab88624d18b7624e09c84d5232c4243f45aac55c017b00f09b162939ff87f8215b8fc88b1d07f86a458d6bcc9ec4b1231f50ee410dd24249271247683a1adf979e7879cfe30364e86423f21246d051d85a7)
(k 7 13 0x1543f4462f329c9f019184e3f38a02524018bd78cc92e4ac2416c190f9afc047e45fad84f1f35f80d187e81fa9fa0186d1c8c86d4018063f24fd0070fd2b0ff21026032869c851b8a00a3400c3f487545f84e1fe5f87e90aad181d57075bea1bdb143))
(k 4 7 0x740a2127e686da4fdb1)))))))))
(br 108
(br 70
(br 103
(br 92
(k 6 9 0x2e13b64a022f07edb778bf50c4c1786cdb14694049409807fa892d2e08db30d4a624a2fd09433b0bf46fb2492b0c7287fc4f2f50ff05c07397497e84d97a93e61ffdb2fd250995)
(k 7 13 0x461190d2e6bae46b6be28461bd92dcf5192ed19501c99478a40eddbfd8962c9f1442e02950901bd92d003a21ea168740b2a1c6c52d04abfa16f1e887aa550ccd3544c1896ca9192a12425ea0f40a828f4425a2f2505589289165a2f25011444ac5937124a16de0b9bb091730c2c360fa90a6293f43f4c12fd19e648494969d800a28b813521b992391))
(br 159
(br 176
(k 7 10 0xb48405b1650db014fef048562ae0d7ca8a10a455c0043d9407c8ac51491576d06cda1143c7e1b2d0fd18c4bb68365aae7ee060b6ac014b724122a464c64418968311496a28052d65b13b)
(br 188
(k 6 9 0x1d863169bcc8428b1b74c72e98855c10a2d94ae3695c0ba64b2a0c66a423b18da6498b0302d073b09f160bd5d667623e841ea437508b9a94ca2842ae6a0af523f73b5143)
(k 7 12 0xd300a1b26d5e6524650bd4ca452d69a5462a287fe49d30f521076ca451bd2469d318c8a5702d2f5310ae6e1ba53b02896a285acbb2069f0032f54527c16819f94a2d0b656987a854b181595a666abca90854b2b780695d38925)))
(br 145
(br 176
(k 6 11 0x12a07668749b1b92f4a265a02cbce702b2a03792d0e8122d657dab1cd2a5c97899dd053baf26ed18ae13c332a5703d595e48afa006de7327b22cfdc7937a8bcbd47dd95f32db1)
(k 7 13 0x44f2999524b4c25c2cec69b7ca8df331208857358b615952d493240b6f02cb995b1cb0e103452788752e4ac20235255b69f99d67d2d01fa64a334ecae162ca136983ca85e18699fb8aa5c73cd0663cc203ff4f0cd38b11e248987415d3070148996ac5f43f312e9e184c92b79262ce43701de11c9ba3c1d1603276fad335e906d229b838d4d38b0309))
(br 117
(br 176
(br 193
(k 6 9 0xcd4db29163a5a1783a5afa6e887d63af6422898ffbe8bec445210023ea4fd5c8c5190997e8b90e80dd9725e52a8c5b792947d43b668af7ebb452d91)
(k 7 9 0x1ba181eca0dbb362911f50759689876ac54bc80f0ff8b65eaf25a424591645b2877542fb9b7647d1ff1f517d8ca827c994265a04cca5afb5603f4bc5993f43f4b32fdc103ea54a287d836f2092d91013257640fd2f5eb2db13b))
(br 156
(k 7 10 0x58be96b4c2edf6ada64a24c5831526cc6e36092dfe69bed983816bed5ac5a677960e83ea2f36eecec6e1ba480caa4dc925b620d6cc4cace7dc51009fb9d8598e8b9be98486d9b6dbb23c8c4bd42fbe287a9686a95d321)
(br 196
(k 7 13 0x8b6185a45a1c7430c25f45ea3062dbca9212ff3930cd38b5b0fc1143c585b56d31501c7e34cfdf0c2169c588917154b63244a2eee643f0425a2e1bcb61cec04085a72b1669c48d8a93b29556002763e6a5bbbf03ccda952b286f8b27c1ea95212d0b)
(k 6 9 0xd33f30fb625a006fcc16512a62cb2d0b0a5123b1531e6421daa81ebf549da0fd307162fa2a4cb0ff3f3d3c317242498b09))))
(k 7 13 0x28b68362549114231d992843a860949123512186cb40d85e7d944527e844891a8978c30f1863e68b1bdb48b99086cc923b2a02ea9d535a18210845d0cd53e2c445b6e9878092d04ec46dd31795254f6288d40f95111444ad7826952479c7cd163a452d03d2a9f114d4a1d71448a5a7ee22d442645cf8171d95490ca1e06e7c1b08c5e54749fa1b32915)))))
(br 78
(br 76
(k 7 11 0xd8e81d0351026a222c0c029f1d084164f80988a8430328621958d49d441b4597e421d8d5521202b512f54937806c0c3c7643f312125575d0570987bb08390b475883a0b0d816975749009b091612116aeb65eab10323c6d25acf40911dbc43f1a97f8519755cac040085536ca12b8412a6cec0414a39aab8d8a34713e4b821acd82a9b650ca2a5b130b05)
(br 64
(k 7 10 0x218378ff9e89874050106a06718ac37459281a8190ac50d743d1d1848b2f537ac4010500c568b18d0c01c584aedfab86d9f04c13291509e066b08e06e609e16e6de07ad89e803958e42a36094e42a5b0b28c9e020a002498b06406424a0c8323603806b18b3f435d65)
(br 52
(k 7 11 0x18d748b3d0c62f5d748515d07414ac0586003761f9036ca0980acb4a0db687ae4837033246c02d28020fbf0c4020f650b2f0fbae06c1401188020afa7e2568e0da0eba2e818c50f5008565e7e23684c368d8e8210f5656f250ca2600366c51d290daa22a6fd43a6655d43)
(k 7 11 0x7b0c144581b0cf4033090c0855cacc243af3b906b7e02ee6bf2b010ae635d1e8188f65616181f987a8481fa3287a9086536d08516d5fab958550c3fc290765ee603cd4037e178721c87d9e532020e83d326a360af22d33507fa0ff910c5822fc3a3693a6025600c01a48c4bc0d828c4ae44036f150ac0617b78de5bd33d47))))
(br 86
(br 52
(br 91
(k 6 10 0x2ff07a84a125426622a005226f6350ae85b83006c611ca8781205a3b79e85a0a83cba7e20fce42a2d0362aa352808461e3e605a7746a50bfc4ebc1508e8c2ff13bf05)
(br 92
(k 6 12 0x2cc8ea500fd350149901018384932a9430d43b1b05a3df80ec14fcc1c2f1350d63fe2a0d454ba021e81801890370a3fe4a158a92a8d4ba1276b3430053501144370f1b476d)
(k 7 11 0x1ea88bb250b6513d4f2d1445206ced42ba239edf8289bb980943e55e4e60792a3e673c52906c3e67a078a1d903df57ec2d9f48f5c21a89daeb68953cdf8a21529094256d094477e094b407a3df85883bf168e762860a05a76519cc1c24461b8fc6a061cc8c6f470b3d13)))
(br 76
(br 72
(k 7 11 0x28ae8a315aeab8079545086133bcef3d95452553eba328ba050167b320590d2515be41de128a5fb9504cfc4571384cbd43c4a409828c23e95a182e9f8be919f88a05f6fa461141c6a127a1b25691235d03)
(br 162
(k 6 12 0x515802ba4a406763a4a4066e120c2360b2901a38575d028ae052884a8b8ca1e8a0296c511b7927d74fc4512fd812761e25215d740ab295c16fc5114714515d0323)
(br 132
(k 7 10 0xf50e76d72fa438aa7607e702c2f13f310f4062b8d86e028f4ef8c0f59216fe3960920a0d1ebf987e3f97383d0fb068dc454c834fdbcf8cad841306de48a06de48a0592b7c8161e22b813052b85df82a3d0347)
(k 6 10 0x130515a1802806fe276aa1ba54bf0101838481d95fbc4313050aeb6970132a8a7ac20187ac21d8d829019e822129d8285a38560ed545d098341c2457611fd49))))
(br 184
(k 7 11 0x3985a140683087dc7be5edd183b731486c078a158cf15859881a00f14567e231492f514400918ca9e633cfe6e4920d42cc4543285801651b0505c011b0e4510b80c486c8802019a8020283eced0e162480535065b60d017d035dd3f9c91bd3)
(k 7 11 0xfb7480806f3a5cbfc8915ba43ee54060a3520d912304eda310285137036d1793f110c467e1a1187ea7e8610498a3fa926f0572e6114a2ee4cb851cf5d8a35e78a4723720ee441ad303403d20bae40f0d414fcc0fb17f8086aae562e8181a15e0856cd0197a81a324ed967ffa68601a3fa9291610ff))))
(br 90
(br 76
(br 162
(k 7 10 0x4ca4542ec6ca4341dab852162eca46c14294bfdd202029741bf3915d2532a289740c24512542889948a8a9452b8aea2ba144a41b1d0d03b2ff07d8fa8b60f10b6765f6520d8365f63a2784efc148c18824140f0b8aba4510ec0e0a164a83407ddf828bf0f2923c3)
(br 182
(br 159
(k 6 9 0x11879719f9c6467f22b8f65ea17a9198ca87e030163f253f91724600f64946c4aa7c94b323292b00fdd923a3)
(k 7 11 0x1f9254fd41d3ca2c134aa283a28bc92a8a622a1184a7f2128477e118e83b7fb9a04924d92508abee2fb919f95ea52280929130f10438f345898eb7b83ada0a44b9e3943c57e1f9a3470501752170d9163fa2b27ca49f04d3e2b250f101be3cf1589f57099ec8cfc9f1d0d))
(k 7 11 0x19625166fe203a2ee462120dee5962b128861e81b2c038fc8951f9b913c3fcfc4621200a2c1e9d80222161d8dd0a8f008da397aa491e1f4627e8a06cdc313f2bd57a162a0f4bfc2216e7d45fe6e264f439052916c2a161b8b0525fb2858328f1a8546c2903476f)))
(br 64
(br 156
(k 6 10 0x6487f5245f9cc1a1a9897e0b4a0eb2418de995bdc06260144a3fa1587f8c464846f701aed4a3343406a5570575da55d808369b82862c55d19d3)
(br 176
(k 6 8 0x20c5d030080c8fcc198a26ca1487f4290e82806baaf222b85db900e8a1f87436646462b2898a25d0321)
(k 7 11 0x9202d28021a4a02d94028e0d416030d4069ee7d4706a0612062cf3fd5da39581b2955c092381b786e0b0360bbb04e4a48560091c47312f50ae9406424a5e66486256248064218a4403213f906322579e15cf4398d82885221fac304882974ac041ae48184806188fc5946d570165ea04e4a4805a521251f9)))
(br 184
(k 6 8 0x3d30bd401a7e9d189100c84312481bc521e3cf1f901a1b21013291506a8e448c0b5c862de004c42b8fc828261d0d91004352f3d32b)
(br 40
(k 6 9 0xbf194ae525f8a7a431ae8f40e5402df97e025715c7a065632c2a3ff95c3034950197a8572b4a8ffc2b3f3211b4215d0694a953ffd343)
(k 7 12 0x5d06809580adb18cab0c0027ecabf069097e18878b141b2246174cf312143062425f8b61e21506c8b0c214325401a548407db6afc0fb0f100c541b2246433f34fd00d012b4a8564acbd7985e8692aba420ad741b220ae56952100e453f48c458acc51fd4943b9)))))
(br 76
(k 7 12 0x3607ccbfddf2a5104dec8da8bbc37af47e43e6da0a0932b167a03c2eda51036d60ecb6c22f51b6ae54f4194b8da2db59e84a1b21a8ae9389702d6c356b3d0527d2482a1898a20edde024305024fe2471fc654f4095d09fce1f95984470317405bc0a7bc6d010500c54b691aec8a280910ee443c5043290903a368e5ea92148747e369062e1fa880846471b910d)
(br 52
(br 97
(k 7 13 0x2dcc9076600ebd0f0db6ca86d1b1911d6616d8db404c3054724603c3f21f32ff06c140f155f126c0a20c3c4362b6603f25fe056d99106994301e43b3238ade8232f88d30fb313d1c5404a403e2db46d193d)
(k 7 11 0x28b68280c37218c8af117060f151ab68956d1901e0d43ecf5b4025208c01e501c89250021e460c80425f428849db6ae938a2010940f50312e1ea021f98d63fe0780455078a9281525c3950240132c1c3cc0d9d928a4095d436d06421b6b7e886a20f1746191f5c076d0501bfd3))
(br 64
(br 111
(k 6 8 0x28b7c89e0d864da0a48868e811c8b68daba146443514090543d4862fdb0c176490dfc47fc47ebd3)
(k 7 14 0x116dab91289ec2528c26b6d1b6141c1e548c2b103e45b4d1bf834506c0db6845b7a45b5662a12e29488b58b69e81204c8868e81d4305ea2e05ea2ebf6de613a601e8a1d2302a3a448bd46db145b907408db515740cd337e94506076dab30511434750ef41d0750c1b5cc746c4f41b4c3a04dae1da3b99ac0c367a21883a95f83f2da8aba4181b911d0d19))
(k 6 11 0x3b628608cde3ad39501a46022180379c264495d37ff0fd08608e4436b4656c6bcc11c8bff8e83a6f2852e7ff19174049c0bf05bdb14313b9075a60302bd30501b2bd30d0147))))))))
(br 86
(br 99
(br 88
(k 6 10 0x2ad8abb1ff764732f30747324514bc45d399a68affbb61cd1fa8f1cc3fdff40bf7b2807fbfcb68bc4ef65bb1b45e20bb2ecd896253e9817071143cc2a79159)
(br 76
(br 60
(k 6 11 0x56eb87a37118789ae0bd515be43711878948233d03244cbe719c7fe9c050180a531fa22a0c0f14f57aac1b8a43c54e1e818df35e0f60ead3fc3fc22948e2ba0488cf63c051ea6c3dd1bf)
(k 7 10 0x29c3bad0a7752e14eb317670a582b16d0de4a005bca4163f4c5001071db786a4f97e71c45b0506e2a5b58a5cf5e47cc0bc882e1a9e9d817910f58401a64c3626a6e07858309b81dbf451427f88ec4076f01c07d8348c6e4445d35d))
(br 52
(k 7 10 0x170b1ef688f98e84fd10e3662a07edc41fb689af76ce0075d3e8c27c7d8b283da511e61dae84c146f3d993a432e37e01e0fb749497e1ab883d7441df9ed188610df75c3d3b590bb0641a7f817732e8fd9063b59b16d)
(k 7 11 0x8f493d0341727b2c788e791591747a0ea7e873b31b8bd40bb9dbdc8b33117a89205dcee6dc496d86a173191a79712233b79886fcb43017a79123c51840785dbd9648c4d3e881643034358f1398494a090c8745905a7d3))))
(br 103
(br 111
(k 7 10 0x1c931598493258721c2a7e05fac6075d0bbde0fe8ebe1c441412ae85423930bc43a177bd260a9e2ea8c17e82acb68d815a188cfd121b72c1be5a4b4cef478c8d38454f5e86491d11a25e2196d2fd0db4e339f9a2bd1d2d26c5faaf64aec1d3697889b49199317)
(br 123
(k 6 8 0x439f83f173b07e56612a73459d48496817ed28c85ee498cb8893590a828d13f0f89225fa8a0e1d)
(k 7 11 0xdb0c3265e204ae85407a565fa0e0e45d53228a5495254f797e81727360ea9c1dd3874a902e56dee913f2fd09f60b9d84c981749ac8f88c81db797e8a32fd6d9693ec1f310c8a5fa4fb1903fd7bd2287cc1f34fb17bae93af1508a5fa0f983e62a0da1c9cd812de974ec094bf43e256de122260943c5b4bf4151788f8a4c1c3f552873121f134e4cd32fda75905)))
(k 6 12 0x114ce55a3cc3b2dde91414154553bef608b81c2af7b061c0aa77de2e3bd26523987e705c7687609664390f5c5b266dbd1de5a8a306bc1b8bcd82fce7303c9117bd6701)))
(br 90
(br 88
(br 99
(k 6 10 0x5c350b81e176d05d144596917660ba2883d706f2db454a40886d5d74d90b80eb7108fc80e172f1084b32f15fd12e221d0deb2edb5e15c256cf415218860bbfe995fe41097dd7691095b05)
(k 7 12 0x50175c056d044229f86f160b25024264dc84128b250240c824847e1b259f5d076321fb7bb3445045742ed9aa5bdc2daee69085ba537bdb82d97daa426445b16c9794155c1b6bc3c5204b9b92b1b6acd74111886ae921116dab3091768a45b6837071162c167ee4a7a03ca40f08f2125a95d9f7b))
(br 70
(br 101
(k 7 11 0xb812ba1246e06698e45c6d1b06a1b6d5d010745b6504421553c966371c4d424d3c313f6605b885b554f9be4b57dc2d05b0c4fb111a85b52058d4b27b9edee0b5553e34d4616f4f0cb4cadf283cd05)
(k 7 11 0x22c859c1b9c9667ade17b4e256d0763e63f2055b714146d1cc5c34c5cc407d9948a8da5ed381e9903db4946d07cedc7e5a607f614b4140474109f9960dc549435093d06adab31b45ee568dcd5c4258b0c6dab339d629771095d01a9087b69480f6704a4223c942574368794cf86719db43c5d35017b))
(br 76
(br 111
(k 7 10 0x2bc910df78369e15f0fde0ec5d0f7a3a124b79a2ab758722ae1149c1b045145188ebabae8165d438dc30c44019091ab9f95ed315475d227bd8784f1d12246ae360df9c91db2282255391b48f08eb644c45d9c30c149c69924dcd3b302f22d31f50d62c17bd1d15)
(br 101
(br 117
(k 7 11 0xb61a96dbe4c3d703c4236b30c94ef2788a28a9450aa720b352c586b61545fe7251b0d6c5d350caba04ada2e484930f4c5c590ec3c41cbcb0cfea42151b0d6f3dbdc35187ae61a29f8655b094fcfc43a0227e2e36c96a45fe0c9a964c35b6f9cd16c523f0ed5416c9d5e1e661824a47e229769c445b1d91)
(k 7 12 0xdc2233515160b08a493f459b928a76b14e6e458488897370d9a7860b052b7164a4e2296c1b539b85b110b04b5f160b64602de51645113d23c6c8f11f4e625388d66522e4e0d8462f3ece0fc8516073723111a7085164a69829095b1a8b60d4240c044d4243c435a7d7023251d81e2227a3545270363f259f5d))
(br 107
(k 7 11 0x92d3030a7a4790786b5e07ac988793dcb0452145854ce1e01c798b117b2dea59453d25022ba35116ce1f5a00c45f4845e9316708a2a05b39491eba1e108166f5491174c4f03cd6bcf49c0f338670f290d41a90ac83c25a95d9f)
(br 89
(k 6 9 0x5500f748b6f618920bd79af3ef2e0314f5e90f34cf437174502c1f600cc7a43d0d85ebcd705d174e3c03058140f1175b)
(k 7 11 0x1a8d6130f163b279228b8361b8786e2e06edea2e6d06e2e8a2a5208e9c078e9abc4c2ce986b5e0e34d146a2e34c546a360130f1328488ad829de038264f9704c5405928bb3705d3bfca492e05a2d4ede1a9089f635e0030929135b29c124c8fdc1787a67a1b4d3456b03c5b3d34c1cd31b4f5d)))))
(br 99
(br 160
(k 7 12 0x2181e07d78bfe8b32f7084dc3c4418fc86ba205c170f578bfe84f030f11b4d43ecd103dff4a30f1497f901eb3118c59c36b394f489f6084dc29b31d3452eca2c8b38a2ca7ce5db6bc1bacc741dbfd3)
(k 7 11 0x1e98aca1d4f22c0a119ea7d8ab7e042628648b6c9731090632ec52305c7f92d9897e218fcb4c146d5d3f34fd1b42eb687aca0600e35093d73056fc0b8a8ce5238ae8da295f829f985d07b6800d983d3caf03c3c5b4a4249eb984f6f913f6efcffc3fc6581c0da4c5a188f0701e931645d7996e23c1d169213c1c847e40797090bb6e10e295e5bb123b9))
(k 7 12 0x2d8b6ce3d023a7679f2fc36d3c2b1414084d60488b285e21c88b6ae8ba539ba2c16ce0363acf3e05dc9430456d94155c2fcd403312e87e86a038d65ee41d82d76b45c9b9a66a14f486a07f497e1662cba70a4046061e2e9a8ab69537f3ef606a3387b6bd8d1a71b4a45f8fc97fa60a346e4689b9b48fb3a7671d01)))))
(br 92
(br 66
(br 99
(k 5 7 0x5281927dd3eb83da70d0954e3e245ac4037a45c076699aab0b3dc32d)
(k 7 11 0x5d360b4da5e28a0b4640f88c9143dec0ec7c42d671123e2ba3214e5a329b0b1ccda1f8683617672f75722c8b0b0fcac1f14302c3b891083e3161f93c371688e68e51f11bafeb123fa908bb1788f895839289e2094dc85134e178b342da7570508bad016634e4589775865a36bd81629cdc250a9f8298689158b926a71b0d01))
(br 70
(k 7 10 0x369e8161a0bcd9b69f14d812b6087c3bd45ed8122fd02e2f5089bd3d18a8a74333459f284adab8282e044fc36161788745e6598373657a309b55a715e0bcd9b8497e2d570762e075ea2c776c141d0f01)
(k 7 11 0x1495e6d0a82801af7b354364d9b42adb0bf68c1434435f8174f9b393edb766a50077fd05d4a33d9978ed94b623e24b80769e5cb67ae65794e9e14e37462fde112c36717d1d7067c3db2d27)))
(br 88
(br 66
(br 99
(k 6 9 0x649707b8da0d23b70f27a0d9fa85d233c9b9082f2202f2e339a064f42291a445c0d050719c070b8075d19c2edea1f633f4bfc9a2588bb22cf5e190f)
(br 103
(k 7 10 0x2e1ba70380ea75b813071769dca2fd21051159a153228a9b0da152fd057fd067193d19c67bd170678925a92f115217194d87792c58bf42fda3e60c8b4cf7f282c98b64515312129147b47a8c9bb68e78993976f)
(k 6 11 0xc63b4fa2849968284984c85220b4e1758c26032af0990d381321612fd05ef723144916c257816cf5a22169145b0dc2c640b06e428b448cae819990651752ce05256f57)))
(br 70
(k 7 10 0x4b8ba3536865ec6110f5c5fae5024ba096a62f6c62b7aa3e41936eccb816179b0d01a5e60681a2b9521a3fa43b6068923fa05c36de5c172e8cef7633e039d7e509fca5e61a26c34ae02e861adfb6175164909b105)
(k 7 11 0x1eb7cbeb92eda0b4da8a2a5167dec0a8152f221a7496c052f30f40a6700affb5601a2fdf6e0e66e3b0911c8ed86d0f0a45caf2d9e8cb0f4edb6dcc506976465c39eb82a3d028e6cf660bba40381bfcb6873b32f102ece450edb65cef65b127)))
(br 70
(k 7 10 0x10b380f6719c4dec1f86c2eceae01216e58ff8bd5241b026a484170761d4b6e1a078e47a03cdc521a9e8353d1d0f4dae5657b05db6226a430874ddb46403c4858a756e586e1fd690a24612cc0f7212f3b6c24bdc35bc0d055b619078e86d1b1b45d1e66708574670427e1b5d0b5701)
(br 66
(br 64
(k 6 11 0x730da788dc2c0dc869c89255d0db5e17676f1b46d6701571222e334bdc167a00b7fb47ab7e884dbe491098a96f6d0f10d)
(k 7 11 0x376f0084c912705c0d0fdab8170d9f008ba6fd0081a016f1034bd41707c893d383701e237215d03f75e17675701e2266d0d0a71f8c9b4367c05d5d9c0d6d0104dde12be82104a320ecd3d3b01c5601e21e222f523057d6b7880bad911ffa7d70941a0899ec5d691c3272d))
(k 7 11 0x105613f54e7ac6de0799c047429e44043439817090bcc8edc2b44b78e6fff72069745d024f5bc1d03c5b6dd3f47580d8fadcb0e26dc5d91a7270220b93cbd49c33bd817450dea2ece13d3c55eba4fde02e190db704ece0d916d2d))))))))))))

set_option maxHeartbeats 0 in
theorem closed4 : ClosedState (140 - 5) 279 (0x440004102000000000000000000000000000000, 0x11002490012000000000000000000000000000) :=
  (br 157
(br 95
(br 123
(br 159
(br 167
(k 7 12 0x4e9ecbee2fd0954f5f7251ec4b478fdeff8120471a7e892f517e8816ff0843c47e7c6928890910e348d0fd5ec0d4f035bc953dc34e7a34de2352d1e3f62fd3f93fd0fc4e90824e4096bd6252c1287bc797f84e93a7f64a428912c9dbb6783f5257b0993)
(k 6 9 0x11ce9287b05dcc17b0230f60bb9123f3062c25237b2fb2cd12079d48d4fa849180bec8cfd122a1ec3f556858788fadc1252179))
(br 103
(k 7 11 0x2cb3059088c3f02aeac17b791aa961d41457770fd53c2c0c95c026b5273ee2aee04a7c78b88d47d991e4a0bfc147b33903caf8a3a3ebe48f6ff0b012af7af912212dfe8d4b870731224c25243f9732612de07ea9dcf250b52e1242498bfc0c97fa4ddc3a2748c8f25cf03a968f094bddec19084e42125cd8d07)
(br 110
(k 7 13 0x92d11a094b23b980bb9a244b06bfb0a0978d7708ec5cc87bf05a69050592817599630f06bfa0960ee69ff5e16823eec1c943c408c963b9283a0abc4a9fe963064aa7f97bb992e9d429d4b18305439478788cd17afd2d890b12d0785df8c825d3d632ae605df8428b0723fb21048392a48d28710f7e7f0d246432db108c2d7d4e90cc10392bb81e08cb70425077b3f)
(br 117
(k 6 9 0x3593178c5872cc1cae1823f78a0a83c43f65af6fe21817b8384d1811d58490c5fb4216bdc088b64a3817475908cb42fd51aac449c9688c2410accfd4b3094375)
(k 7 10 0x378c51d608b5ec16bdce85a4323c8dd49d043abb102307199d8d2b88e10c843f23ed112aa1a47ccae162e1550621c99788879a0e11dc6b20496c3ba84bc6c085f3a08c5f3ac61fe8872dad0d25b0216cebd966790864223ed24c230f336341c5912e3e6152d87753177)))))
(br 214
(br 120
(k 5 9 0x461e73b30bdc2204af60a895e43ca246ba0baa91a2587)
(br 117
(k 6 10 0xf211022f7662245d5404be924de0fd914aa3e6129d425536ff0cc40c1d5ae44b1a0f07146b22d01296ea10a5a4aa69587)
(k 7 12 0x304078bb8ab26570699a0417cc9ae42ae490cbf421c65646756ea24f04598860f9af88928d25077b330ef2e0d0ef2e1df65625af70200ad891f4ae81e0ae0d988f17f91a7f2e646ac6941992bd8320d830702432c18753410220ce356262eb81e4fbab072e40fabb37b034b15387a1)))
(br 200
(br 155
(k 6 9 0x11e09626e41bc2c8a1a02dbdd412a7d88f6f931bc3684e47b12e841cc4a8e168b6f310250b470fd1222338fd4aa097362c250b4b05)
(k 7 11 0x8c236b02551890e66a0a27739253f210941d5bfa6262c1aa7e257950a884abc85ef727e23de4943c8d7412bd9cc8e3bc4851146840a4a420fc74bd92878720365e85448ca11d414e62e161084aa2058b912111d62dbc094421689170555))
(br 165
(k 7 12 0x2241d28aa8e9470b04173075ef0c8f258f639898d33420d4d040ae62352dec241c39bc94419cba74871a1e5121d7b17572e66699e3dcabc82a8424732742caa8e42508880e889c8c9974ec68ea0cdd5bc7bdd14c5e339d470641accf726e1cc146fa1473907ea0a960ce6f7239e90987)
(br 207
(br 105
(k 6 11 0x22cd65d0b1d404812b14f912a253ec025d454128bc4e6364ccc3aabde3c2c6ae360d4c3f5fa83f8d830587)
(br 117
(k 6 8 0xdfe00e13471a20c7b1a11154162e1a05494bf090b4870220e1d954c439171ade06f0e720cc47571a124375)
(k 7 12 0x8d08f5645c992a24cc2f00f25934499ceb193ae601eb219cb80f59474690c6444c9912b243157509e772a8ca6c0d112baeaa23a847371d63c661c2511a25235d0fc726c6ff22c9b349788e346ff20c62672ec6c0b980e03d281920de59a0eee0a58d0797668e8688d47807aa7c6c18830ec6868383cd283ae844f48491c3f25875341)))
(br 228
(k 6 9 0x25c10929688b1685a424a3359046320781f426f970423e6024843c1284b799c98320ea6f1cde17e94d36094256415fc3f49ae4051f8429202bf86620f1812926f9325082a6572dc1)
(k 7 11 0x390509118fe7b4eb1cdee600e874150a982be4e4261c147405919f8320c84a1f8e03e4c667f0f23e60fc111e73071e5750ea6498748f03a78ce75044b80f93c17b43d08090721c742e91c48459caa822ba668f35f20f0725053fb)))))))
(br 116
(br 196
(br 182
(k 7 13 0x12eba0c954dc8b18fc60f9a284661f1e478c7790723cc71e61e5751e208fe5fdf0425b357406a84e41f8c66bd95d421941cf48f329accc3d3c35aa81c1e9f1d0720e0a11ee60ba13d9820a669e4c747bd982d61e1ad74aa03d0f4f1e4fec5f79a6b3983a0803cda5c077f0d114fe0a05872cd07539fcf04536cd07f821acfc3e3cc1304c19ffa53399a0f3f50bad)
(br 202
(k 5 9 0x1ce080d1d3d815fce35321cdc220a6338f0709)
(br 212
(k 6 9 0x336b4071f5110aa6e121d2fee1cf18c86e0a02dbeb40f3105ccf21b43eac48748792e12ba0b284f2730e4fec971f50723)
(k 7 12 0x1106f961219e1a720b01c0f5de1231272e532e8ba07a10a65097c2926660b121e4963c92d3cc1c2212cceac638cfa44f8f9a58337f0f1749f0f1ec3fb1e53c4608ce3e94644e9c92d1e2f70d0fed8fd20f6e47d6068af8233034dc220364c0696856db86c9cb80b1fd8b95dfe240d1272ec18b0df29b0d07096f))))
(br 188
(br 105
(k 7 12 0x7fc2849b707f8831753c3fec64c9307fac4730282ffb165ab0078fc2a49621fe0e63eff65908a3e5db1b901c5e65903f3e2eb9d89897e9787bb907c3c41a5c90e1e20d930870f109e321b72069894cbf65c3db28b73f301d261c41bd996accc353e925261e926bb82498837bb7339d)
(br 117
(k 5 8 0x21c3fcfab81ac9998491099926b2fe49aff05ec85177bc109376f266610e7326ef2f0d)
(k 7 12 0x114c17f7300f857f14e5c3ff7998972143fcfcc970fd25ee41087d9247d0ff126e5fc1d5696e0bd8f61766eaca326f05cc9b19c4982114976e663b3a1ad5c0cc985ee19330332606e3372312fd2f0bdc438f8cbf86b78ae0e66e747f3055d3aba15eae9e4e97a3e579b1fd82f6a64ea5d221c9152e5ee1ee5c4f16e3e232f2fd1365fafe4b92ea65a9d190d9f)))
(br 176
(br 153
(k 5 8 0x660f33a4fc2f79f12e41e901d1ebe205ef724787983acc75ec47e08620ef4ce8e98fa16b)
(br 181
(k 6 9 0x2241a17c48f23ecc7505ec2f88678f1d7b1ff1cc11784e8fe09225f6e57a1730bf45e2bd88fe0697c48f6190bc36fc108681f7668f1d9f)
(k 7 11 0xfb7be959814cb6a8be7c1cc06cfe5d997d8e876f08587f0c869c8bdc2f714b73d2068f63f64e97e8721f618ee585ee310bdee6afac5b83ccbdc17eb7e864f7963a43ccc13de587bcba5ebb12e41f50f328483229e507a417b868f60ab1cb7d0e51e4791e7f6829f2107)))
(br 168
(k 7 12 0x50e08bc7d7f143822f1ed6e0697863832602233051de0a7b19b072eddfc7d04497913101a873047c872608b0a970d7fcb4fd3f30ff5a3f988fa50989f9d58973fb05ec9f572dc2f910d2d)
(k 7 12 0x5a3e1100b0d9301b2666058393fb7099c7c2233abbfc483119c48e60d4b8b1669f491fd4216e1fa0747cd6e6697930ffdfdec49cb81d3f37f9f210a59f5d8682e6649e083305c36dc9f217fcb43)))))
(br 165
(br 107
(k 7 12 0x13efe03845f4b43d9719264dcb7410f4842874b0fd970895f331033215f35df4807894b0872676347f1fcea749084408bfa0774b40623bd39a14c752e751c310cf2c2201ee0e971617c80e51730c474850c10a083b3e479e4892e94e7c53a1019892d0507d407890e99a58ea630fd61c23920741c19838ba3375a1e909)
(br 119
(k 5 8 0x811bc0e4704ce98c28d88f4ba0890e8e43049980b33bb0098733a5a1)
(br 115
(k 7 10 0x47bf04b673129c7902239c8724098b394fa443ea9744b0244d9d47e98b23cc6ed13a83d251210628f0743dc8405cb11e863bcbe18076acfe49b2e205048fcd430744be3268725f3b1a0a2213925f19965d598a27240a5978ea015de041d53430907)
(k 6 11 0x1f8a90bc8ba5fa6c43312e90b180162d920b470752cfd4538f87074053fcafe93644d08a1051daf08663770efaf830e9822fa10593079f))))
(br 123
(br 100
(br 188
(k 7 12 0x35923908dda07ef50736e638c7c2dc911a0e8f230f302a621dc7f463bb1f1d0ef9603f19921d07f91a6264895dc3da087307391dcbe2cb8f5f91fd03e5e2258c2f11b9bbd186308ded741a531ece6891dc747eecfec771de4c771d0341fe469881d7531bb8ee0f8c4ef261d5f91fd20c0d7707ca73746035dc3b77aa0f8b4168fe482990839288d070631b668f23cf)
(br 176
(k 7 13 0xf87985ee4ba0d83668f1523c46aedd81e4783e7929965f923c2e3d8faf987e734181f890dd507c03d8c3ecbdc48b045f6ea15cfc3ecc198f1505fe325e36d2f761cd1e0e0fcf257705319224341c1f361668f77310e40e8f1f1d)
(br 184
(k 7 11 0xbe1c2e2bba966179d4f617094847b12c5bb988ae0dd9a2c2f7301757cf459287775890d1cc4a89225ec0b7360c1f36a6608825e23c548f57774d942453566c64d9c7f879816758904b0f71cd99aadf58f1d1f)
(k 7 11 0x68a7aa0c5dc63d522c3900eee33c60687b8dfab77120695c3a1899af207b35dc29bc8e663362e9f8c7160e5cc07b9faa3c53392f9034a79a0f9e425981d3919a729b1607494be66481c87b8392e7908e3770390f72517dda8c531778cd13b8a6771fd4d146ee5ebe600cdd92935dca60e87d5898d))))
(br 98
(br 76
(k 7 12 0x1917f964e4863bd7443b357164ca1dcfc741a08b6212074850e4dd4163965f1d9165d47ec9709465540d1d2c506034bb1e43199313c4602d892e12b3d648705ecc305fa46fa10a1832d5879afd121225df49734bb88f2b86eb407cf212553)
(br 84
(k 6 10 0x73a507897443929bcad210d0090d0254ee41bd6434a64afe50b6cba03c254eac2e94ec4bf4518494a0929819ad2f9b2d47de86025cc195325007738501d1a7351b2c241d752377)
(br 156
(k 6 9 0x78f01ee0e0743dc7d2c0ec691883b30652c1a58864b13f108e94233f577cb0eeea2a8753f407b83a0c3b560392908a69303f277250ab6acea20ca757460fae4fa772fd09)
(k 7 10 0xfdb9e35644b1224c35424386c890725ec97f51f75476f023c3ccee3f92ea0f23ea460397403ae5763ccf39752c411d8dc8850f33abb962a65fb5607c078911a72bbb9a59791e87598530f3398fe487317bb85d732fd23a309))))
(br 94
(br 188
(k 7 14 0x178f92c039e4e4ad2852cbc4756430931f24d2cbc4a15c7d6e4dbb8b35e85dd4ae2a2bc98194f2bd0a1817dcd094eacbf424caea11f0fcd2cbc23ab14cbf7b59a6d0ec4231dc942301d1ed5255f902a5e07b83cfeca129ea87a88f25cf0bc1f4330c96b65c075a562ea11bd8b3572c5d40fa4885ee4cb303a96237bc12b423ab07efc0873c1c942189532d)
(br 156
(k 7 14 0x17e9f98952cb303a0e47960a64a9607bc780d0f7738641dd16f91699766658ad254be116796589081ee7f51771c4fb34b3f34f1074530f312ef506079af47c4b10825210b2841b1e2e11e2a7e10928bfa107455bc4254f17b3f508c14cfcc3d576961fac781d1687a8668392e7908fc8774b02d7503ae85a0e87bb8c7c840e9096277312369)
(br 132
(k 6 9 0x7eb4754f101a310b02f0d0b870af66362780f32fd628be84170befc0799facf88d2feaea571f47)
(br 196
(k 7 11 0x14e34ee13d04f6bf2118c4bf3aa03996462999a66839fa9a4873c2f05c0f8505d82de27ea3bb484b0d87ad077ad21eec0a1a1084287c108c55ec4d9577626c323fe9f377851de5c77c1532d08d0d11c3da0a5a3d7e47f43ae348eec11834475f91fd11a4645a3ddea88d23087490b471cc9e2055ed42d23342c7e073f521cfc5)
(k 6 8 0xb31b0a61e6890b470cb074f10f642d2461a48e5c01ce4360e91dc81a26884068e91dc91e0fd09ec11b0474351f145707526157b2ddd)))))
(br 104
(br 188
(k 7 11 0x11ade9738c0fcb979c85cb7a5c7f240ff4305e3e4b08f1d1fc9218b3c91199223b9977701d1f0310f51f2f3908f1d228fe4858979c85f1e45a306326693ba197e8773903e725e0fe488c17e728f1f2f1dab2252647834bc0f344b283f62f07c55140d0364c05e3972eee69151d2d)
(br 156
(k 6 10 0x3481f9301fbf46d788fc91e16c9d28ee0fc9afcfd594cb769da5fa0845eb26152d451a4050847e4c2102f10f13f54fd20cbf4152d771d)
(k 7 12 0x23c7722acc489a0e9de263445019597303e1b7f820728f1f312f55966170d85e170d0c9590ae09147e4c3fd0547e4b20fe48b25eee8e08a1643d9a38eda5114fd40e97bb4919681dab3241faa5f5a370c588bd4b4306cd1e2ad5065963aee46135135ade618692d03a7ea6977237d97)))
(k 7 13 0x3b84fcd049688f0fa8fd2eee12b3f4472fc25bd4159b2d26c4b918b5dc354382224073f0d65046ee430256260a241e23f779712459a48343c4978910ccd253f2d57043e0cbc781c629281fb407c701e6c090964609972fd4553)))))
(br 155
(k 6 9 0xde168f1d4de97a10094bac80a5eeae63a8ea3a9788eb7e5a47af40899dfcbbd81f8a9c868e3a2e68253aa3858c9471020a134630e3c409285cb8ea489363c77378590275052d0d)
(k 7 12 0x7b411441f075a505224477912c793f3a511cfd4c7676f170d04b8e4da184625096865dec2c0ee3883a50e42414448ba081f0866662af23d3d05ec298f945cd5463172eae60d11666304cca2862050451a19711623412d7b5d))))))
(br 117
(br 155
(br 116
(br 86
(k 7 11 0xba7f902415b7928269fe2e87dd788a01c7ec3cc33254900993133283e3716673961945e6b1ab17e95de97449967846539024d52e84499b8168482b09b7377d00a968bf494ac25096f07e19dbb08451d1284a488a89910d)
(br 90
(k 6 10 0xe84fb0f10ff0b3cb6104dc83a24e296f0a4a099ec2492825bb3ffbd9f8099b92878875fc1304961619f8222501f65ea561e2f606e1e2924e5a1740e0a898483509a193)
(k 7 10 0x2c4ff4af32c189812590ce197b064364ccc3e8495601c5ff6e66ca0130a2a260885d3708928ac2cf08d52dec04be8256f18f276e0e04c64cd4592e0cdc07c564b1d09066560925490d096890b2da25c192d5811027066d37250f1097066d1d277f)))
(br 186
(br 76
(k 7 11 0x741980834fc59878a248106893ba1ba25f4751c0cc199b878808799da5f301a3f6927d092020d0fb3b4fa490f73f0041ee3ac20cebc320f114c550899c480d331d03cd6607dc4be81f5983c43cc531d4cc7524240ff9c620e07b071902c4f9c0b313718e058fdbcf6fe31edd4df4239ed8afe048041a660740133b7534925)
(br 94
(br 164
(k 6 12 0x1d044fc2aa58dc0e5253e198ca58dc9419848dc747d1ec3dcfc1c27aef14076dc64cc34b11621ee79c513)
(k 7 11 0x588bd967e0d098b77507981350834bf4751c03c46ab21adbba976671a098260bc640b130d2fd2eccc943ab982a3a08b6275730704cd46f06e32ea0d6341e61f5d5cb121b89c5e62f1db119d58495e0d0798260d1d1f493ba07d80e189fdc80e35dd8d13e138d25c5))
(k 7 13 0x8d25c5519a54c6f07f80f986c8a343f46fb181001193280387e02b2cb766107e2c2468b27e6134601d071ac68491a0fd61b1810bc2fad035392f8d10259b1032da5e12ea04eb41d8d0d404e86bc2f198906474243f23b0834b2898f6324a675618409695301a620d5cf0406b82de178becb346e61d097500f3a303cc120fb6191812fd)))
(br 95
(br 196
(k 6 12 0x58fc24a34e5963fb4b08d169fc494218ae68b833c89f35ef5f2298a9bea83796c088d8350862bbe18881296a63ea016925a6fad)
(k 7 10 0x1fd5a220ea251c8d06e1555016fe2f7322d924b1d476f017bfa3e284488e18356492c75128e5bba12c27ca3b24963a12e34fcd446a9a047d584ed1b83ea220bec1da137c90d476e18744450a7c83a41b9ea9b9c87250b5ca139874e5966a1aa2eb41d5bd1a9f2cb1f54b09))
(br 165
(k 7 13 0x1120088837014707f732e6f40b9c8058eabface72cb1f063062f90e47ee4051dbc3fe2801472ddd12c113f505e8e112580b087ea081931f3f5731bace20e04662e0201e63f5911f03cca119c9864df24499798e61980ac88d6708a7f823421bace0272cb4b09)
(br 123
(k 7 12 0x498e6b206f18312fcd997a38b40bc1e6168e8f9c82de1123c2452ce353e596394b09054ce049dd154c599785e252fd07cb355ab52c241ca58cb4bb16132c468fed852c4b0becc250d47c50921ac11ec0fa4868a82aa65afe1bfc1e7ca23906e54b4f912d7ad512c120e2588f67da72196960e8a5983a2512677a32f01ce425cb4b8d81)
(k 6 12 0x19c58750685a38940179301069c8cd623e1de0467460bd2c4ac9ab090ea5d7b20404089595fb27d88c880b7f490d2d))))))
(br 145
(br 175
(k 7 11 0x132a1a02b832af603592121e5ed266a2b0490ce4de4230fb7b164662f0d951749502ebdc121a05823e108c2654230495bda7cdf84e02726caba369dc770670b577e03309ab134ac9bd8fa8135d0adec090266409084cc5f2a468e4560b130d89)
(br 171
(br 107
(k 6 8 0x8460bc888c1250222a27aa128262a1fe54bec133865446b440e380692838456404de5fc54ac7935)
(k 7 11 0x2ecea3fca8bb7f3a82d2f954f5af11524096bc6cae2795d9445135d0f26a0ba24f20fb14d243256e61c854a749afc064964ccc6f2497ca822256947ea4211c4af2935a0884a17867348912dd83cc86e4097e893321025fa2da51bbc8fee63f8cefc6f892b0d))
(br 159
(k 7 12 0x1182337577907b4f9264e12284a35952c1ed2efce63f9f6240cb5666131a5615982668fd8bf466be97ca918494b09e6499190b42296c08cc4c329985a93c117ca928380d65138279557033609288e540692a344656f61e5ec4e46b28988916086548c6f8d057760bc9c456595251b)
(br 103
(k 6 8 0xfd734ca026243299a0496ec19dba34731ff8433091b8c958333f10e42422d79b87cc758d1320c26895f8b326186f66593333342525b7924cdb72f95)
(k 7 11 0x3aa0423129470275130fea6812b0a31989a552ca12b254940be86ec7f131d6ff2a17a8c17d0dd82d7513022fe5897caa7ad78a70bc96544b1289a493833cb11a7917a844bc44c0647f4fb4f93cea846543357c6548c4699956c51f506593330492d03e4d070654947f05b023311baa117faf079252d190334109468c72d25492b7b)))))
(br 149
(br 171
(br 116
(k 5 6 0x17e4e0d05e17838682f7c3a3e704abf270cc5e070d79)
(br 186
(k 5 8 0x31247355120f30893f50d0cc06b5bdba1980d12449bb0c80bc968e149c525)
(k 7 12 0x99644728502756f6e821cf253901f7f32c7eaea4286218753f5094e484069ca384611108010f5f9cc269cce4951c4f543aa85360d390ea42862fc4a0083625bc864487cc225949e7eee4d0fc86ea5a26086a63388626eb3e1d4fdc20bdd694340bdbc86ea02335a0ee66750107e6010f365a1912dd0eb3e19a048975016f4735)))
(br 175
(k 7 11 0xa111a65c983a188151b264c244e3b99241a193fe1441907470233ba8ce4c7e0206603263f05e028d14d2433399f8928d0d2b015b7c091a660224a343666ec2f93c8c1490712633178386ca85fa493837ccb281398cc8fe0c0410a18a3933f8eeb9751d4bc455ae5d60c1a12e6249c25c8c47ec4710ace481a472b5513)
(br 167
(br 182
(k 6 8 0x5b02628b54c0927c8837f6f7518ae62704ebe24d9fdbfe7cd43ab7834cd4690e7c64138bc46686049d4b42d0ca02128489f39afb9f31263e68d7f96f13)
(br 178
(k 6 10 0x1d231fc331d427331fb8d6f0025a53dd004f9dbd1a6656004e59b324a1668c5a7f06a1964c4c04990d3319a46068e6193527e64e4008c834add424509784e665395)
(k 7 11 0x4c8e6cd1fa9a440be86426024a1f6e5331a13edd4ab0ce72c0ecc9580e939ab3e86069cce4992b091f01e7c23982d53409fe7d3e413930d27513509cc4c89809f82550886eb3e3202415849fb8fce45ee27edc9f04c69fa8094f9990d23)))
(k 7 11 0x75628b4561ba091289f6813c903ea26720fd42a27da2386618940d072924a563789484fc255272c15b7d694e1d03a5bba8e2fd81b5e1666c3907f96434be4247c010e4348102b5947757d0243a8cc24ac4a8680c9a8ac240244dd6b564e644421c8be43912839751297c89813753f5ed89))))
(br 153
(br 167
(br 95
(k 6 9 0x420faa347fd5e1b8051a7e560b00200b0a54fc8c16a483b824ceac05c082b2119524ccb4041365f63e66e550facb2a9b9fbd842e10871c1edff1493338da125)
(k 7 11 0x31c9c498fc8c2722b84240419808013f0cc95ecac532c8ea720564ab17b4094c2b07425d6367c138e80b013dc283f54695826bca1009ee4cd41fcfa843f8bebc090dc424a924e0264c59368659333093cd41c1257b95))
(br 159
(k 6 13 0x953721254fa1ff29183f066ad1589a7c639b8fe5494841b929186e1f8331330654948425235779023931f511b3e2bbf08c372b251b03fd3908ca132a12449bf092b1f)
(br 171
(k 6 9 0x251f843da260f9f47921768a612f6f089b57399f0d43e022fcac378b119ca3f15c254fbf21002232b04c7e09df9097d84a10ea86b3617f2649250465f27e27da04f96fd5bf1f7b)
(k 7 11 0x132725084fc1b84a3f21135710a159fa2c129fa84a7e4227da0ac046c119f95465a3446a48eb27724697ccf8046ccb0fd5c50c28eb269e011f056422322c465f64a8561e63f8d4563fca8a86a30e7c6b7e3fd51f7bb3))))
(br 159
(br 91
(k 5 9 0x42992540949254847c6712b264a8a57919c17b2b86f2b805e41a26220354a952b1b)
(br 69
(k 5 7 0x3987f117b0ce94ac046f2221995bd8c8933303f65a0887ee4f043f0443f62f1937f95)
(br 212
(k 6 10 0xd0b41aae118474b9a0df3260d115501337077307ef2230267e0e0799395c10b60411d684726fe0bc4aabf611af8892f31e6609fc4f0c84d7c423793f117b)
(k 7 9 0x640426204ac11130d0243f843832a4a628b4adec012a8072b730099b84bc99219098925622f6124ad4e399462d2b2972424045e5322604382f72a4baefee132ce02204ac3412e09fc2d2b7b0ce660d01dcc1fd2e5401222925a56f65e609333094125622f6735fb4f9))))
(br 163
(br 116
(k 6 10 0x5992c0f26660dd664d839688b1f559841a6f2d0c4a0f278229ecc119b13683c120d37260efe162ff20716607492dc126c3e598d81cbc572cc3ec25497f27)
(k 7 12 0x29e3e05b024d99bd8881181068253fb2593c094059c443f7732199f5224080266de2b46c3da78bc7c7b06888fd81fd5c08cc1fbd8e6fafeb20b47fab370e60ede01f9c1139492507e08b78929bab33a50739b008f80fd25225af62206902337b00838c95819212b84e5732dec7c3dcd86608727023367011135))
(k 4 6 0x2197cb746a02095cc16869384e6a9507)))))))
(br 107
(br 155
(br 192
(br 194
(k 7 11 0x6081ff143fdc87d9f9591dbc8116256ea00e4c49c08350f57719330cdbc24e90e9ba0d4adfc15be8cada15a8d79dc80feb0795359272b0ccd3f41303edaec3325f4d41987db5c514f93e81865333a86a1257572e0890fb354f8fc8125607d8890fb032cc973e2cc24af94049ba7c5607e062b3707e6e9f0fcaf97b40247d5cb3e0895a5a7c83f2b651129a2b7d9d)
(k 7 12 0x9f1b84b9f1f4d54c072780fd4367c1d2c6e3a9f4d4be44f0989f610067d12cbc48fac92b3f00e062b370fc44070880953d7056ea0ae5d4df43099e59adc81f60d02557aa5cff280941d2e7c110452ca2569f21596622094ad2d94c91292e9d048d57fb92b7d5d))
(br 177
(br 184
(k 6 11 0x20d54e60f3259a827550925e618858f8661dc040b4903cc64c41bca2771c75010c49df43a8c8044e3a99e5818ea310c57e4310981f9d754f96586289075832db97d2b)
(br 196
(k 6 10 0xfebb048ee498b04e0aa847d48f4f36f692c4c8b3394c8f5d0ce03f2dcf68bada1741ccb134b950ba220381f64f9316f14c5f6ed07e621f6068c21f6be23f77d23c095d492b)
(br 188
(k 7 11 0x2a88ba4313aa5855351312c1f51112c4e543307d43375150cc679d190cc359ab851e329a5c87c0fb2f919e0c044e8665a811927031a40fbb92749d750987e6b904e775dfdc2687d4440e4b00e0cbaa48498f0af687892e313aa8a7c9561254c1a7699838baea2eae4441931e509a24b481e6ba2f95303ccc40697f81e7060fbb97d2b)
(k 4 7 0x6a1ee2484907b838fa4907ba797c9582695c3))))
(br 167
(k 7 11 0x6a66479581a1ee0d4117d310fe18564f3b8cc2b3501fae59a8189214d24a1654f7124ca66563e1fb8a60d4fa9ca65332b1132c7ea47ca89539c78fa8115d479580f703defe795966a96120be57ea5f78f2799a76959f83bc782fb41e6222ec8f1f59f174498f951c2ba478cdbc2ef288f2f965492b4b25)
(br 162
(k 6 11 0x11c09893530cc91580f32b313a848f80eb121d2d07674ac6a1239954351d474b1840695254613f30ff12b86610c43515a547c24b42547c2674314711)
(k 7 13 0x6b2a589402a921d59df6e40d5fdf4c4fc310b1d408eb8ea9f3aa3aa48f83e87d9887d479885929584b0d6105d11b30d4ba1a98a5815a7cb2dd44f96598892223e1206a3fb4b5c9981662196499f4b0d0ac1106a662b75cb1f47)))))
(br 145
(br 167
(br 165
(k 7 12 0xea1fa83f5194bbe98e742b03cc7eade74a0a86048d31999362709e7f419638568205a1ff4e4eff21fa8178d78ce38fa74e5a08fdaf88754ef1809235ff2d86660fe9ea5a3fa778cbd40b6053a32416388159a1234c6079e1998fdb7f84210be8f3960c89c634b0cc823eb2e87a4243f57492e3479c3d509d1f501efacba1e90249d8d2b6b)
(br 186
(k 7 12 0x4b1cd7c4416b0883e17d8823f6be26b2314259e100fd5a1970923e4e8847349d73ea0848ca3cd7c84ec7510e627fbc9bf681e4632e163720b78f242105e5252c948912944129b8512789ed04e4f96587f5fd7f5894b8d)
(br 95
(k 6 9 0x6e275108d250f0fd4822737ed09e3e6658c34f9af9305fd4635d14e3f661b2c94dc7d461f09961984b0dbfca18dd54b)
(k 7 11 0x234846e04bae12e5cb8582208cd81f9b3701e65f1204948c3f1c32ccc5fe3e6d270649da109c5b89505420f4fed1872602e4efcfe65037cb19632bfe941c1013aa11971f0658e60a768411276d01eeba619b80f75d012be261b2c94dcfec12494dc07bbfaae8fa8fe0493e596c33fb31c84a165d54b95))))
(br 175
(k 7 11 0x12e1fb210c6c23ea8935044334b912fe126682c09e0d827e77e89210249d1864c7d5126f2a30f541e222dbc0bdc45bc3c47d40fac68d435edbf1d2de05bac4898234bdc466c05df811095d150c31b8e5d9dc08b78113ac6bfc87d88d7537d78edbf0b5ae638b492703)
(br 171
(br 177
(k 5 7 0x1f12a461d71c238f93888183e07d3e54272589ea88e252b)
(k 7 11 0x3f61591c54306548e2b1549063ad891fd4ac8faa6591c7d1cc732aebede454ad8405ef3ef5b2e358b1362792cea338e0183f9f26087d84ec7191500d5a0195cb88895570f8d7066fc7c9d4209d7f32b250d22a1120496b461118a24a4e1fa87eb5a2b9283e4ea1cf970bf532d04a1abf972744b07b81e61692bcd29592e5929cae38137974ab4e9473521))
(br 159
(k 7 14 0x110ade1d508f4c5807a7f9441f6cf50cb817bcb94e571c4b413a62ce94492cd4841bcc665e98b05ee27030a12f77d32898129d089591c6812d3bc84408654962c1187d825379053fc7eaf20deff9e350b562d503ef05075dfdc0455e54511fa95a7c92a3508326221fa8979525237d37)
(k 7 10 0xf717b825608a864dc0cc55e45eec20f3ae1e4ea2b963e3c8f37e355e536418cb38796ff0cb7919d52f721350bdce93fa9963e91844bdcdcc23546e3e6b8e3545ee3b867b404f6c69a83e08a49aa323515c9dd78b3727)))))
(br 153
(br 173
(br 177
(k 6 10 0xcb2332c168f3a0043cc9201c3cc925fb7f71b58d96120240c071d2b00c933f7009335fd07d94e1d1902405d098c9879863094995)
(br 182
(k 7 11 0x19c98b5e43c818f33fed20c179d765819fd93a4b93e49e639518cde0ed93c17995c935566974e32d7dd3601866323fcfb180f32b32f3e742b5dc961e7ba4b8c63f13fb0cb834a18e627e4b9d9523274649ad98d262eea742d1c0332b2cea19966275dc0cfed8c334ab545ee2b0709)
(br 167
(k 6 11 0x3ea298026692561dd345617b87f7735274accf2c254bdcc4ed589599a6e874bdc4ab5895e16e8ef4d9863e90f30af2c8c0f327f2f0c0193f26ee05b7faa1d5303ac6cb3309)
(k 7 11 0x3069cc4125e4ea068e05958812d3f8158abfcbc9d42b3abfbafd89d2b0ad8a7f6790575a092555a9f263ae0672615ce8a8662b2fd1c13aa092bf627b31d6303f8a81bc88f15a70d6f2b30f3271e6a1d5e42c18a7dfd3ac50ac35bc8199a48790305f6e584a879e18ea9d63046099f354310f31fca8ad74079856be23f6158a8cad71e4ab0c9f0e1e91d9523b391))))
(br 110
(br 167
(k 6 10 0xd4061e60ca57ca7e4eb8c098f16ff1d32a7484a340630e5c0f309bf09d219508256fa4ec69fea95403ce54062b0addb5e29e01a8402da351d)
(br 182
(br 212
(k 6 9 0x607d9247e0182c540580cdd7c4bec04c0401771965c3d4b92353e416562748c132bd20ae74121be381215cea08af4b8c97eda2e8be53c51350179)
(k 7 12 0x1da16abbc895572889d5728979a7c8b96f717d883da17c49fb7f6db3fb2343f5fa0805e4627682f92f8849fd8a74100bc88dfdc20a855ca29f3ae159da8d23e289dd52cc543f7693aafe99502c648c950c87e274fd7e5ea3a4fd7e2b3ef26ea549d274643f53caa7c8164753afc98f280b191b4f2ed1365))
(k 6 12 0xba4b00ebecb301bfc8fd8ba2a1d166bf61d62a5ddc4ff480c3b3a1f80d8415858e97d00818560fcac2d84038b3713a7e07993a7e8b5d06ff8be9b38d)))
(br 159
(br 167
(k 5 9 0x3f094acda31d1a7e158569fe0ad1e29fe653f27c9297b812be9187d2323c653309950f3)
(br 182
(k 7 12 0x4b4fa542bd99240c69002c615f480240cbbe841c13fca82f7799d230f202e9205f4e96f0ae7634fc5727c3ec977e05ee6f9205ef3e953fe92cc7d30656e48c6af4a5d38794781a7c13fde4fc31cfde5d2da3c83325dfde6bc9707fb6c5e29e1985a7f499feadc8d5c11f4a5ca857065442c9675a6f351f5a0042c2fb3f2b25)
(k 7 11 0x126d52fb2f7b31aa65e90f32587fe1095be49f24bb0694255289897009f9585ee1f497a4027493819b83ea0f32583325c51f47e61993efe1fa19b84331f5259715cc66e8044efa166dac617bacc7efb3e32898779fc8cca132a79b43ccae7634090060f3093a42660ca929b8f2374789fb305f7ca51328799189d3f079f49c237258d8b)))
(br 96
(br 208
(k 7 12 0x22e546a08d1092c59b80fb2cabf94af03cd8c3cd7e5a795cfc31b2c84d40c128ea951584cdc24c3a12ea04bb9a90a2d542b378068e18cfecf255092562c47664bb1c8b952780948cbe53fb4c71583b2a0ac748f2508c575e29e5ee3a424bf2630acc209cb3507)
(br 194
(k 7 11 0x56df85acc016ee064a6e1664f931ce8240e34955880b1f81bb93b1a256ce448c1f95a5413024bf2636597ca78095f13593c129b8249f2a1e61580c5f21283d43295e52f70ac1fb31c6b0cd41c1ddd4012d0773fcf9d13cf24b952300eea0fcffdbccf314ae76340b0079f3a8e13caef2772592a1327ea3c067e099dc96aa072521)
(br 190
(k 6 10 0x1aa058aa7d807d50f3184bdc468048c01214f08d5c0c231044146a78bdc1cac05954962f74f13)
(k 7 12 0x244610b6495234f91ac2acba3412257902c01bc806ea12252ce362c00d5d8a018aafee9ef2c22cc162371c0d3e48c5fc688c09234ac463a5511e8d2b0798565ee4a0fca4788401ddb4a1925803a50ca790928b38b0ac4a0f1a2ccd4aa04ece2c4df28bdc1c2400c742a0392f287e1500c7403254f2363))))
(br 82
(k 7 10 0x109751049f00905a6049f01bf9681d018069f257fc50ad0767c8cfa4f84ba86a0da4a36d7938180fd23038867dfc07094039293837cb0101e7c8e065c0901f8190e787d4941934b2ccb36808da4e0ff2c4c0fb01c74573f9f239d)
(k 7 11 0x92598c1474f92cd8dbc05ee17b9fdd9cff492e9d6b8579d4f9038d04af4d9c889d3f15c1f98e767c27671a462752bd2250fc8c257a69c8e238f71fc2315cec69820b73d2aab3481f81e78ad2b833a15494954ff293e5127f953e596fef2498c1cf9d0b5f42b6f7521))))))
(br 151
(br 177
(br 111
(k 7 11 0x47ae8cc0264e05bd424ccee754830c683099309cea2a07dce989724eb18231e3188c5d1767dc5f2409bd42c443ed3c5387ea8f07d87880f7330be4c794440e6a046212fb1821f622ba07d884c183311541f6a6da32c8c0fb473782b4918a1892a701ee490f1092c6cb4f2f90cc7f60721091f)
(br 99
(br 81
(k 5 8 0xfb687da0c07cd0ddc2a13331dc2d1307db604bb074eaee699d)
(k 7 12 0xd33a3687dbc0727d8bfc5ee0aab804998881d54c629e746365998c6cb2ff1f02eb6b785d9d36848887f0b674da123e1f75e1ddd465895dccc0f889161f310983edafe1b5747f8f131c31c7ed16621f150fbdf311e231cc43ec5733110387f6bb2c54da3f5e9206a12024b4ef72660249f61f68f31ae8899d1180e4a621186d49091fe9))
(br 132
(br 81
(k 6 10 0xc72c35e5068e931063da9f22eaa89e1a4223455b933154090fb5d0161f66210d8e578b7c8fddca4f2f70d1113a430913a2a3f60223f69f2bf6d70d726110c51c2fb09cb1f)
(k 7 10 0x6d5f8ba5f43e305d51a188459c25c9486621619867979325e749306e08aada1b433939725704857794750c5fc5d23cc70423baa34cc311221219a3baa340fb47834aa0b5d110754910cc704c12b9fdd7ec27704275c1882b4775c1cb1f15))
(br 120
(k 7 14 0x4a12c68a68112b06191d3a8574a9221a5f622cbec64062ee2f705ce8a9da4582cbec65d43ec76d3c79184a02e5c812f70d1f54c1903edf433437501897baa8a91eaf1034433155191d11274ea65864747c118b48d9d07733b90fa181a29f683cc94645320caa66256e434231f9b07)
(k 7 12 0x48931782024166225d9cda7f01b2f3a21e08cc441fd24244a8d8be535c16a18132d09752346a1a91fb4261a969072e4192998fa19b7f906471283f4e1e615c6ce8c85f64f25d1a431111e221e62784969315cf68478ff2e9212431f9b)))))
(br 189
(br 190
(k 7 9 0x8d108160e1081c079f01c0fb27332f90ea9e23b87e49b1a9dd3c4ccc11bdd40d5be4ccd9ee41fea9247e611838ce5f323e7c492721310443be38e16109c74236e04586be41cad2388e1fadd211f)
(br 69
(br 194
(k 7 11 0x1662367c552721012aa59913360b0d02c3ec44b30543cc1e455747f1a5982c1c8d6e8864e2f9875bc845ca18948909114f901c219390afc805a7c89d4d63869540b0fb1113a1a46cf87e69d27217d)
(k 7 10 0x13849bdd444bc9060fb2703ec2c3059c4d692d18412ee022df24fb9b154bf26b2772660840e163bcc1159f35cee198499e6ee43f26c1c47ce99dc217d61a6a8547909df6340908c132211c68886608d688dad190cc3d48f3cca8153f06adfd24697dcf892e927215d))
(br 58
(br 212
(k 5 8 0x4f868deba08e449b26c34620f8e4d94c62fea0869cc22056424d49712813029d8d)
(k 7 12 0x13e1a27c85746f49ab47c614881f48988ac1f1c038c23f3e0341c3f360f93bfa8420895d122e5bc869cc20849c24d403426cc42898d1bd8e8f13b2226d4cee0e4d8d2b2157f50440488c88159f3a49c863c810091f5312ecec68788fea066071d4447a6c4447cf82a4e421bd76355d3e44ea5c34479183e4e420af1c094bb1c7c970d071367f50d0371c5d356f7f7))
(br 47
(k 7 12 0x840c7b4f33e11847da790f8ef6f4f883e62623364e83cc8f130343e33f6f78c87889b6f26f1d44275be6c0abccfab809753086a3fb1c6b36222753e4604b1cde2322218097511cf90bfb80b44575fd3a175d53a320549d9b11c7016229a0d59c694eac55c1bfc2a6a42f2ed9f7d)
(k 7 14 0x4fbab09d6927d939de336e150623e3388621f78c8094ad9cd8884e2ccb3c237a18669dc79b070126638584125a11cec882a08e7ce9278f0643a8a93a190861330ceac4a4701c7f3b1a1e24d9369a4de3a887f4d888239f210fe355c0c8ce03ceae66c348d119361acf89c85742442c4446cf93a4e4262024d49ac7537d)))))
(br 185
(br 111
(br 192
(k 5 7 0x1a8917509d221287bceae821878885d44d15ce9882f9d511fca6a83dc3ed3ccb3533)
(k 7 12 0x1f43e0257407ec322a79d51f9d08f3a2e59e4dd4cb02d243505ea998e51fa8232d17ca891e1e6ba1ba5a9d5fb275f54c471faccc6440acef020ae054d448f0f31d53a6a892179f23a8462b9d191f0c297813a879332b419815c8add5bc792b63c1ef4e6a423183f53f71f0675e2630fea8cb1f0b07))
(br 99
(k 6 9 0x196660e12554275bc3ecc475092ea42071f0b1d48d12484cc12432c7da573109d19211f8f0fb12118230fb6d29c0fb03ec67ca5aaf2207dbc1f47b569c1f4921166126f8d5d)
(br 120
(k 6 9 0x2b447228d11d7e379fa8fc0399977946f03cd9a81ee3094e47223ac6c792e6f07d8578f32fcd66c3f08e632207190b)
(br 132
(k 7 12 0x37426bea478421ea83dd1a7e07d9ae323e07da6c0fb03ec1e6f3cb6603ecc42a93ee4c625f90fc5a31cb3301f63ceac4ae89a0249a56bcebbfbb2c7cd4333a8331f952ec833e507db481e7953fed267210be46396862e8c418b143ec3212cfbebb2c2b8ae5f21a5d18f2cb8626a16166ae355d1360be54f90b967357286a1f9bcb8f)
(k 5 7 0x1f4b4ea3329c133a07dca6a0e03875b98f8d)))))
(br 173
(br 182
(k 7 12 0x5fe13a5fef2310b051c1cb351506207959b08616659a8c8f2a70a715232b4757911afdbfb8c1750358562a5f05fc190265e758c0bcb9f13aee7907b85a11d24cd029d0b1272e038bfc6a5a158fe77040798ef2f0249b0477817523c168ae78ae74640449274640711eb8fec1066758c8fcb27)
(k 7 11 0xbf57958497684ba8c10fb02c642709f049b2ff02464bcd3e40b6b4ac123fb0b927cb54935a56f20d424058ca7c98eb87f63069cb9610326a016b7909a6a6207d8f21601f6fe6253bcc7a4816059893ef3db9607b809630ac0754275bca67709012eec61fa832d63faba47ea3b966a033016bcb0b07))
(br 169
(k 7 11 0x8d1581e4cee6363c7f128bb3a00d989f31f16174c13198cf8048c6d0a7aa020e0c7943c998662a6a478fd4c12530635745d3b4277959de4d4647923c95d61e4d479575d0f25dc10d5d47506c080ea7723b51e4a3065c11e78ae7634c67c4ee085379510336f1878de4d43c86b726623de54cd5310f30121)
(k 7 13 0x46dcd9809638b1e4750f27fcb31671e40abc97e5d47918e5999d2ba0249fef238dd4a631ed07567911e78c1ee3cdfa879e38f3e99f08e8f33af48bb4e3a58c16ba8c6677274ae8493831791e6cc198f01210832ce7df476c4b1c68f20cba409026e40924ee47ec3bca049fab186ad9dce5998c2090037e3f57d5307))))))
(br 159
(br 125
(k 7 13 0x3bb05d408c2322112252d1125908090d1b021af032e16e082d81235feec75042219396c08c959163f9f4241fd8d2c1c09372247e1fd8d2c841fbe8fec71a6a508aa6e5688811bf500096c09fc25c1115505ee11bf50dc5ee1beb44555f57ec04a4256becb8b6040aa56fb2effae08dc5277f6313)
(br 91
(k 5 8 0x13cae3c8aa1e5be43cd3cae220848c178834ad555f1114b13a56317065495211f)
(br 212
(k 5 8 0xb38f31fca8886e065e4443cc2cc472a6e0fe54455c1f8884ecae487e56e92135)
(br 69
(k 7 11 0x7e599b8c1305232a2237570dc52865e42b3fbc7888798ef070214695af888810f491807b97987ce54560e0ad7c4457e43127c1a0e11bf94b015d9955e4841baa8881c108dc4403dcbcc7f6ff4b075f903f21790846e22077f735)
(k 7 11 0x1fe540452424ac7783844778384415908fbfca593eae18b2a191f07de40492cae5622012226e2cde4842b14e42f21b918f8422308abbfbafd842649882610e481a961133b22212b09324792b8d13e1f60df055c092aa59284f72b0a107088fda588d2b574f90c1950c1953f507da795c8c0df06546f109a849829f0798423757257f7d7)))))
(br 165
(k 6 9 0x3e12c3e3e9888c8996013923ea7911371e4a711fac6253dc8895a3ad4c3ef253a5cc764e932de4a73114df6bc0c69d0c7d47c521)
(br 186
(k 7 13 0x1bdc8c444088234a6eae27f8253eb5c1a33278386f0f106e9ff2a038c88dc842625ee08819f78381a225f2314b1aecb35f5479376f0fe39e08a84ff2f7668389f2088e9ccdd244e84c880709211f)
(k 7 11 0x44cd226a8bdc114b578669e420a60e0398a586218f48960e5ee658fcf8b311091129e444dd5c253a57c4370854c1f53c99dc84a03895d2574f9739897b8324fb3295c03e1a9821672ccccc52c32f253c37310843137790bdc42911b8885ee310cc25aecb071f95))))))))
(br 97
(br 177
(br 155
(br 116
(k 6 10 0x687b83f3392b0e70c110cc2b1ff14cbf4339d7f714c8333ab034a79a19867620ac7d241fdfb5253cc2b110d5f6e42461bebac3e9bc7d379fda283cc53edb90e6a60ccfec224b0d3925)
(br 95
(k 6 10 0x10402004fec3a9fd8a906169fda982d531fb23c526221fe7d40193673505ac11871d4c30a9d0f68c7190082553a14b)
(br 186
(br 196
(k 5 7 0x1df40918ea6fb720c21eed5bb0041a06998c9c8557d31)
(k 7 11 0x533a80d7f01aff7239d58197f756f0047dbb528023212c04830cb9d58927d6909dd67401c9ebc51e638c7e1bb96f14c62894ccec680d1331a06a59997c80687bdd93a2d19396114c534b932a19d8f10541680a981f2fd168697f86950a98360c6916f3a2d01a3f63a878979a7c8d613808379412e4582020d393309))
(br 193
(k 6 10 0x12824ea094cdac4b0f8830375270ce660de624997998fd88e6084a340c812988a072bd3cceec530f8c8089e1f06191608089eec1f190d)
(k 7 13 0x192509780253e47e6742d60f84b33a13a5d49ce917c816c0c98ce661e21783f6674202448ea5302f907899a04041a09ccdd5bc1789c4f010f11d60e751c8f03a2c6f714c448320cb48381673509c3a99dc8b5023e1073a5e0b60d4cebda121fc24c5af8a28ce53ed2503)))))
(br 153
(k 6 8 0xfa4d5335e698e01025366b009980e62aa31a641b03958ff2a4a9ac956312ac61e25f20392ac662038ac6d031f27)
(br 151
(br 99
(k 7 11 0xbd82751a463771691aeb06a13165f2660884a360d99f941b450d0959f51d4cc35e96719d9a1108e44ed1b445541176c5b58830f12284345f1824d58c7517fa0c1a318bdc19ed33073113b2a39b589d33670121500ce876a7d63c436cf2bae0465495232391e1396086548e008350f44c708e92349097982111af9087d63a69c86749a9d2231e8bb7631f)
(br 195
(k 7 12 0x3a80941223260275245167d0044506ce7220d031a573a8041a71d5c5400c989b06ce623463c8a1dbae26572ff0946c21825ab621141cbdc43129a32b8e1141c369b06a606cfec415704412e38d97b8688a570460241ce443d1530ef96eb06087a2a7362783f155713c3f572f70d01167350133)
(br 163
(k 7 11 0xbddda2541f633b91107e6188fcee47c22560f8c48417b888010d88b38116f1f0e46fed89034820121a70565ee1366fb415dc8d85619034bdc09a983534446adc8c4aeed21251d41f6210d82688884b494068881a011f6f06242005dc9a75113ad9e00855bc7e751c1106b33110d6329b1f4d01a220a8fb786a1f0109)
(k 7 11 0x4511e27da12831258b0fc8fa49b228341c11a1b2efe1899ca61f9d4d0fe1a1b15c8a190c4ea2a3ede01d5f211c6854c48b0385ee361a07b8865ee27a2895bd9b13a9e323f8e19c6c671f0173))))
(k 5 8 0xf833070887c088054e94ac024c47c226a05767c107d4cdac11124cebd1f2795))))
(br 182
(br 149
(k 7 13 0x10d420ac7c7edcc3113b303af194c6772310a633b91cc7f240fece33b9092b350811f298082b110d1904b8e017585a4b809889aa823c7cd1aa6623993fd9a3e095559a66958c81a6745a02a650868983a8f9382b1f733507)
(br 153
(k 7 11 0x27dd55dda1d5558c095fc239d9f0133eea03994047f0479f3a08e7c4eea18c4e559d013177013f360c1c0c1a8072deb18aa80a981d372126ac64a9726a0e5089e8b22cab58aa3501002aacd1d4749ab19381998a15983f5633a8181c9c1a8722aea1d4bf79fe3acfa8465f366079f1f)
(br 151
(br 99
(k 6 10 0x44d7a45a750ea04b19a8bdc31bbdc998360d81cbdc34ed3b444330c831b3cee09fc43773523c22072f7311245a9d3486675772540d637f1f)
(br 123
(k 7 11 0x31e08779700c086a0b4d5a47797bcb855d4013a98c3185eeebd2ce7208726ea6303f733a97b8ea8d239af489d730bddd43aabf48a8239d00886ea4e8d58ddcc4570e7ca054fec12ae23d9c6c0e5ee1a1268b57c115c4b97892f82c6fe0132ee702046ce577319e540f725ccf82c73a0136272d50e464092f7751f)
(k 6 13 0x11e0633ae619ba9a8e68a0359b5306aa8990d4be460c5906eebe227c988625e618e89da72a79a063d26a23d9c4f17d8397b82f141a3c4fb5cd0407e9f3a3e0faa8aa99228aa8f35cd01)))
(k 6 10 0x22961a5314c1bd60d4d67de90bdc1c15c798bdc46e42f702707e5fd27832b7a21bb8954895c440e966209cfd492138646b7a0cbb895736284724574b10c731fb2b1f))))
(br 167
(br 96
(br 151
(k 6 11 0x1113a29e069b4fec013517b89e3abfb85689d108f2e940fcd80554228d43e030e598bcc75cb0c2a60dd12a86b0f060af0c84c4accd475ed17b9a232d8447d6bf1f27)
(br 155
(k 7 10 0x12e3c348fa1096c21c8485f2397588f618d25bb22c8a0263d2e54256e40211e901202966a066ad625c8b4e39d910ea3e4b4909d39451227296c2258394b492518401ab20c5e265188e402539d8d2b)
(k 6 9 0x37600524ac12e0c9e542ace734c6a1008468b1661fe9350956623990d43e8d3a95938792a4ad78092b024d52bd21911abb2b1a808773fa9387709550d17)))
(br 103
(k 7 13 0x16e56834b17b81fe684e228a0c1ef9f391f2552e0f83e992308ac2233f13fb04ab0e58f84a1f2337fa378449128497b818561388d3f9499fd8894404a35fd4469fd827de758f003de75394b25400b04b48f244e65c247e1c2b11a56fea1ce8455410fe569527d51420187105543f958a1b795278f0959b730660c19272f717)
(br 173
(br 70
(k 6 10 0x2f749758a1090f0ea419f0e40554359cb0e1c17d8040c01db97ba3c911d6c4d5cc08e764563b60c6ac0365a48eb238a1cc5e0911ce8439f7577)
(br 57
(k 5 11 0xe9354a9d2af7f52a8eb9a4e2e254564e9f0f002aa00938184c8e684ee530987)
(br 226
(k 7 11 0x27c0c27f052f2a9fa27ee5fc4f83d8486087db2fa195ab1d219239d0473a8118c1e7318cea4e1caaa1c3c40c69c5a11cee084f91f58c292ff8a03d851200e9cc4032353dff12a6258962568618e180f0f7092060f2b616fb)
(k 7 10 0x95049030b95a1817ba7c2f7270f7124ac0c159387b092205d0ddc240129417d9c8bdfbe7c287be7c9f650f14217b959d26ae62e0054e1c25c06e69f4fd08639878c09d48701a9d58c221d3e4c653099d4f78f1))))
(br 82
(k 7 12 0x8206b120617c3ce89f0f6306a0181e039317fee8aa59c3ccce8966fb04a239d9317fc0808030f0130e039f750b1430bfe5e049f1a83cc894385e36743527c6a1e27c4e1a97f86b06fe03fb46b3a06c60d10c8b97f91209096728f2511c9ce82321ed8862d694bc0808230f0242f7031da461f3e4193ba9883243937062639a1cd487398e6872ff0d93645830353)
(k 7 12 0x1e1820c95aaa0b9804d76d12f50cce8aa5a2e2a87808020d75c2a9171c9b361a80e6889457306a45cd114cd233362504894d830323d0616a156216b485b822605a322665c70612b4ac792b060acbc5aa0bc7b2d085d97a84425158cce8192ff2d0187)))))
(br 162
(br 155
(br 168
(k 5 6 0x3cd662547e3c130b6544408b74c7a447cc84c2d9539)
(k 7 16 0x19a29c782f950a3cac0900413bf9f599390262f372a98016bdfc98833978440426726a0014f91c879958089d53e5240a68245490cc785319010f301aeb32255949e286752a2299afde492c752887519a74640d08ca979c848f8720f313fda4b471249f4b8db327419cbdc829be968a73a8e088a655089ae2293cc22754f9105947cadd24b0989))
(br 151
(k 7 12 0xcd1ccbe41f99f734e58446f491a371e1851b9a221f65c5f2378fa5a17d97ca383199dc8e42f9334e6341399906723b6fc5f65f28ec211b30be47f5b902f72fb479c8ad0d75a12dd39cd118913e272f704533804366446cc97c833616e9f6e73476df8bec010ccfb2edd0cd86e4ed31b303361b904fb45cbfb99c27d2638f0be402271123)
(k 7 13 0x2bad039ad4f188486b4ff4784f01314357ec952f12ace4e2202f91f0912a623f063273349fe3f6123e4ac4f486193caa58751f01a069aabf6651fb1f092395aa8b87f56680be549c7ecdac18e1f64618a58ac3a8092f19d47e93bd6bf631d55fa47e7c4b550f)))
(br 155
(k 7 13 0x753500b38994e99684ea0133334178864bd82928d0d01a4698958889909844e47e06612622678e34d52c034a80695b906850e083dd84e463663a8cd4b0d0329e4e899d4e433072ead2c1318b07515cd1241e7aaed0eb1f16189d49215ea8d52b2f31c66b96034ed19e307b8733545ea9ca381139325821d4e78c0e78cc7b4c9d5350ede3398b091f)
(br 151
(k 7 11 0x2721b2b05ee1a4681a579a22008ea3a99dc8ea2f90bdc2f725769c89c356abb73446240095ccc5f2005ace43adc8d846cc0d274040a93ce596ea0edcb9f7500aa85e17de9148f0d27404ea4e32c9c57009146295dfc229ccea79a792e479395c099515e74bc1a8a93e44e99d2a2a720be9c4ad387dab72cc42f70bdcd4322775731f)
(k 7 12 0x7481a06b388856bd2785e4f2f311cffc4f1502bbd2f066029faa3e1a84c00c48026607f72561a158152b270bdc347d545c3107eaa71fa6d7ec61fab8f895508bf6304a9d7dc0273fd7ec5f3aa3f660c667161f0cc3f66d604b2f92733550f)))))))
(br 162
(br 82
(br 151
(br 113
(k 6 9 0xea46dd971d455b049ccc2408a984e66c20498423c06341392418053e22939181ad1939782723308352709339d)
(br 58
(k 6 7 0x184124b9465e2d0d0b4de2b65c24060409024e4233102fb8d3903ccc40411b8e9e5ee570d9d)
(br 69
(k 7 11 0x711841d1a14240e5f3a274c25f02047116f30998af3a17b88d02e627a044e97bc1e386808cb8bc5b02045146a1320e621e73a4681b1ac9e228ede35807ef3504732221241a1c1a0221fe8f12ca2a7b09980834d698e8e5a448662f476f031cf0fa91ce885334e85a3fa0881a55c183e781189ad0975)
(br 47
(br 201
(k 6 9 0x17c08132d0453a30a2a6b1d4c2a888221fe0dd1fac025bc2108b099aca3c044383ed14a22897b868198b4253a020059e12ad6f75)
(k 7 10 0xa60254e7f409a98fd84784a9807752f718ea633baf687886f813aa8817b98ce8115d044c40423c267423615302c110bcbc4d76e198f9a343514004bc5b0201e602622b93231450d9d0ae43b3cf85b8e13222621685b32a20b5643cc05d4091843d410984269b84a7f96811758091a9be861006748c0d11884491088d3fc75bf08cbab98f097f7))
(br 201
(k 6 11 0x1c074d17a04178a25b02438126111331b411451acd67404dd4e826890384bc0a74b404070444c8a9a122057c422c2a60550e0fb451156e8d511448d072f70d0372fc1c2404ad6f75)
(k 7 9 0x28b4969cc971686c081b010120262007c74f2f72b86ce8010937d8220384a3446ae8348f3c0bdc348c7d409c8e5c022032e465b5aea05f66e120bdc4cc54571b243d41127c1fe134dd3fc269b97d84984b405a0f1c11012353))))))
(br 123
(k 7 11 0x21cc51dbc1865f71255a247efaa621f0dd4b40f08eac5a7783c64d6b3eacb155963125aea1d72458d5872a5a7fa3e8cbc8f748a75617dc4969460f2381090840ba7c98f244798a69125d189783e8ba68b4890d02d260bb998a383e18c7eac0f879c983e0fa7fa3dcc05f94c65f71212032c63e318bc2a1f50f101f63ee6890c63e5d166c61f50f10f239d)
(br 165
(k 7 10 0xa604aa84e6b17e4e55010f07e896313812226341c19821892d226751c2c049d0e40e12e62e0be04269c91a633a1125a2f8113fdd61f03ea32633a1760fca44afd99808092706ece730249c6409198b44dd4026753422dd83d404bf135387)
(br 95
(k 7 12 0x1b020257ec16afdd6ba8ca82ba0721f5014d9122a575500089c8c9d33d5274be341c15112df5a162e1ac9caa3a89d013a8fac98bb7e309f87861374686e3961a281f5114781c23d685a245c168cc371513ba94fb422dfa35121f54b87)
(br 81
(k 7 11 0xbf343366939545c1449dd455010f024090ff0cd1c35869d64c3ea3a42624751d64c3ea14c2626dc3912c7d5131a1923fb44afe7d49d93010f38720413ba905743a8cf9c1f869c87f92138896f112dfd21a162e08d74aa1e20404278f85c346f7587ad)
(k 6 11 0x2316c0811c79cce912274bc221e632879062e660242e6620ce966231f5316fc3302482179d891f8698c4ba742fd450128d123f0d53))))))
(br 87
(br 149
(br 171
(k 6 8 0x6934cc07008031e4aa3cfd415ab4bc01568ac49192a4a8bdd1e7ea89c30664d6f04d7d532d06221733541e71e899d47)
(k 7 13 0x17a854d42987b343ea7305f2a098fd09d0f323eb2056481bf1f057c19501a46891947e763c27408e64a92b4fb6c59d073d523421a72f59d530bccce94a872495f71cd2a11cf9fa83ea8d990d071cc210707d41f51114d32d51ca3e187211108df5a25472e9a739848f95a0cd651e56198becad8f398955))
(br 153
(k 7 10 0x3a42bf490ce8572d03ce7502ba13a049f50831230788baa72f959d1f0ab024f84cb45f17685f7d22f31c84f27c37065ea150f307e9e754c63298030930808010f30040e742a8096855019333)
(br 151
(br 110
(k 6 10 0x186048333026d68cd1e1615eb466aa2227df4510d184cc26f6898a96812ed1a822ed1a8d28a04bfbafd8d22ec2a8c2fb9713fdd6bf62f37d01c0111399d)
(k 7 9 0x8ce89d1b14404c60b49cc19d955d18497010318fe99d039c19d956706c40e38889d114501197498bf605440906c0f3a1072611c0cee385e9d952f70d023ca45274bdd2a06c221e603813391135010d4da936333))
(k 6 10 0x81ab169584c0a73f721fb308e92018f0383e13b2a3ee60652a3ecaba044d4110397b862ad2049fe2fb091f5541))))
(br 77
(br 151
(br 201
(k 7 12 0xf31d7b49909967010f3066ea53ed14c1a1f6126e0340d89092741b1a0e20ce68f3f0591b66c20ae74510d15aa2ea01c3cc1fbaa05440403b9a090889512048adea0b5d49381024c266ce08b5e939d6b0155502aab7e205e4ba8493fb534a89889cd1d59a6f50fb02d44552f70d11)
(br 113
(k 4 4 0xd70ce4c550348393c79d)
(br 212
(br 110
(k 6 8 0x2a454f92e6d558b71c204bf65c0f34384674972d0125481ab20c024d9d09e2a504d3fc64b57ec00a5e7400cbc088201672f3)
(k 7 11 0x2b81125c6c06041b08a02233a002468d1b18a5fb1311750550111126ea498be7454c40aa02221b21c734f8ddc85a2f34a4cc5d40fd4406046b24cc6759c2f01322ac968472c8bdbc5b26ea24c44ae1365cbb450fb0369a5ef3a0671d3e01810d))
(br 69
(k 7 10 0x8a019d03611451ad5d742d1ce053ace0099822c9aee740397b85b1ff02164b48793330d08a019d15d744984803029d67004cc07d95cdc7e0cc8a0e5ee21e5cce198af939d45110dbf903611450e7021ce06e59c0243cc04cc19c985ee8ff810d7f7)
(k 6 9 0x753393275a434ce93a5e5ea1785a67b244a9d3a1581e642c20dee4ba11a7fafd1e1302006749d2bae93ace066750263864032e1a4093ace0067401970d7f7d7)))))
(br 155
(br 95
(k 5 7 0x164b01b0206ce986ea3ea2cd4c2e371952dccb989)
(k 7 13 0x64c09273a2364ccc043cc0084c4841c095e1f50f106672d70cd96fc4eb29f62404276341312bf0d009ab17ec094c0d29ceb98ea6b0a127dcec4869ae7d11e1e7cae74a56046341fb808343c447ba93a33c993a1e2021e60fc481e6275db1a168033a13123a8d50f346ceb995811c30580d2d89ad1908aa63e81f2b2584ba82fd168137f3ca04bfb809c9c3819f))
(br 149
(k 7 12 0x7ea4f89834990af349d08724722b3f5066d71c8f8427faa023999409968294666456033aa6195761f89809988d2b1ce842f9f0d0720cca0d0641a448892bbb27464c92f98980aa8c117ca8960f3099f8f27c2d9519a564492ae67ea23c04959f0f32302d0d18cf873312b47019c491e4dd40d165d4b40d0c889c313970343e67395ad0b)
(k 7 12 0x1680a8424ac2a81fb97bbeafd82a72ea6b8ac4615404b6044c008f84507060ceca9c8fb984cc0b5c7e7c1112b3a811f0951f9dd56509da5734a8a616c0cf8d8019911cac048fc08c195575541095d51f2541c55036a63300e7ee552bbb0c8089515ce92666d6358ba0765669544c07188810f35300765752b865d517e8010f32f811f9f0f))))
(br 188
(br 96
(k 6 11 0x61cba0bd2c391f00227071707dfa242e80807022da893f32b750300512039d06e1f9919213a104b675fb01350d4fcc1e62844c1a1a84c045c1e1c80e039b85f222020d0393)
(br 100
(k 7 12 0x6bf207cfcd025643974e6032ed3d41fd67a68931fc90b7390d10f428f1f2b7f1177923047cac3fc25c39124b00ce434ba318d40061c3cd12563fce2e8ba070f103f16b97857820fb4c3b9932070331)
(k 7 12 0xbf1f1f9d5a842fd0d034620353f5ce310fd01ab21f99897ecb8570fdc102b00cfcd9c339f9ab6c5642eafd9944390f723e37672f073672b0c43f25c87e72421d64fcc0fc3dc95e08ce1f92e43f392d210e1f6ce01869797e87e66f3385921fe1f9f384d07cbc0be4df98fe84fa6b247eb6e64dd4750057419564372f75670375c0104c07fac8bc057403197bd4471f9178bf602ce0d9381)))
(br 184
(k 7 11 0xd2ab7521c2e690af06749d3a8ea811d7b46f560888489ed21d1e6ebf62aa241f5d442063ac39bdc81a93a06175fb21c2f4a160e7070e6e62ce13a4215cdc45a511030e6970e02f4f9a5bf206245c344b1134a1a00a25541e569664b1f9df86a750f38703137451143408afdb94720bdc4dca3993750333)
(br 200
(k 7 13 0xb9f7a50723fab1e02e949a2203554331b088170d21c7e6621601fb2b2ec1408bee24ea85f9793a04661fa3a97dc3af3eadcd5881012d1f2b11e3aaab3806663981e71e39aa8f85d3fb0ea06034ea075eb4a3a8666a19b1ea807da7e0aa6675170be51e0f7030b2139c11811ceb25c9ceb326ea17ec722201a3e67555173389)
(k 7 12 0x1f42d0181a2f3a07e78c1f0896c08fa16e083b4be783d7c6cf9d03e5d5083725c70242294fa528977f92750822328a89cb7046519f5c0ff099cb5420d2f9507e4d207d7cd465f3a2ea842d0d81310cc35878f80fd8f0780ce4332101a5ec11994aab810f761)))))))
(br 167
(br 82
(br 123
(br 104
(k 7 13 0x19027aaa646328be46a10d7c4aa8d1300943930d2254cbc42310c46739a0bc7343090ca272ff07f6e0f39f5231f2340fa584c3841f48ca32461387c1f1f50f107c5f2625c139d233f0f0431a0fa83f9e7d21918270bdd3e7d417b8c85ee1b261384e1e2f7830903)
(br 110
(k 7 12 0x1200c841286025345d1f80c3f17230313f17012816d03430ca2f67d4647c0648cfce62e2760f963e400dfc26860903f170191ce97aea82101a1aa8a33e9185a125fa2595417b8f9a346c2745e234d5afd9729f64633f541642891712f1209871127e1b18e0f3232f70325)
(br 103
(k 5 7 0xbe74fe8105ee06930864b81011f32758f6e2cdfd020108ccf25c78d)
(br 111
(k 7 12 0xbc2d1061fe8f2f090c43e4683c065e4603cdb48a4b016e644824fd45c45295b5741b60c5c1f54b0799892ce82fb47978160f230321ee0f05865dd8b8799140f720a1d2c940f70ca1c09030243c7c4307b803a31907c1f4f9f50252f101e383de0c255194687266212c94892f5d81)
(k 7 12 0x2e84617ba1c891725046250331830621f9b0c97ce8ca8502e0c7fe0e48c07b97e8138fddeeaa1894258708c12061e608c0beaa18bec44f1b023152efe00c1e5d1880f091f925032125e418c43e0305fe83e90c91a833f0f239d63)))))
(br 165
(br 110
(k 5 8 0xce83d409819cc136382603aa11431062fd08809682220c26742fd454d)
(br 104
(k 6 10 0xb310f1dcc10f1a66bf646b0f1c4c730be4c8733304390f8300933d50889d092f8d004969887c0c2e8607e18093ac30cd062ef487a9612018063f6114327)
(k 7 11 0xfd97f86dfc4dc191e6111f06129a0c97ce82fd614e828938fd8bf50c5f023152efe138be7401c1861218180903e900c649ccd8c0e62c9a479789b2f0be4c22ebd2663061203dfac8f1f619d2fc5a03ccbf422860da0cbe043940e0c72c1df82e836682cbf878f1224426f618c63903fa4240f81b0b58729382c0c0b87110032f1079d24e12612f3301)))
(br 151
(br 104
(k 6 10 0xccea34658266e3286204b30f096f02da50590b2c07987e7405cc87d0c8c21a881e1e71a41b8c810de7d464bfc120c3c24042f736b2c0b0fb183683e527)
(br 110
(k 6 8 0x5a121f4242f72143182ed17b8f99284a6120daa17b9280dd505ef764afa478e13c9b0d0e4fb3a08a284a6819810320b8151368239d1f0121fe0497e88622134dc990b254501)
(br 103
(k 7 11 0x2791266939fd816a20cc04d1271f0fe345ff1d1417e858f8bdc7cc0b536230250cdc4311858f86627ce84588a7e3a292e17ce89d6111e397bdb82f178c08c799109a2027358536fe8a13a5e25732f78d)
(br 111
(k 7 12 0x5e419f83f250bfa3f25089fda28250f7048798230ff12879376648c99418487998817e5824461fe1197d8fce85e03cfec8d07a88421e64a088213f03e640b115100bcb4318f96461e662048d143118798fc082f1d10bc5ca72078221621ce4fed1403f3c53c1fb184a09cb31022c20939087a243c990e07b060cfee43cc02f2d846365918b2bf091f33)
(k 7 13 0x20f946fda72a289b22c68129a0fcfec1e604f68bdc945e7208b1bda2f70bdc1ee090f3311147c1b2708621d8886631a5882f1ce97293c08892502c8c55061c70f8320c2cccc7748640b0220f0599f2f683a43cbfd06628a4e8197f4e97f862c1331f2763)))))
(br 95
(br 153
(k 6 10 0x3327f8a2aa19d593b261fd944aa7e533a851188cc0415674049f326bf09401233fd5032aa274e85d2305e74173301299d223751f5)
(k 7 11 0xbb782e0217e84d9d1354c94bfc813ac980e4066c5c27117361c608bf54d060c1158cea7a008b99853252e84e209fb8a79a2e1c8198094eec961c10a6c39017313827515d066ba3b5cd044e7a0bc3ea873410cc9c273344311c184e67aa11928b866ba0e439cd9d718596125871f58d))
(br 74
(k 7 13 0x43846253d0b8193fb709a7e71c4849976292c691ad605c12c382539170f305d1143118464b1a05c8cba1f02224bc090680f55392504e2e473a1284b8d6aed8c21607893904078938b809cb329142e1e66021948f32939e82f72717630324d0d02c450f0153)
(k 7 12 0xf48c862992e682c069faa81e627404bc534d2dc961c3ae690eda35a082e1f2082e12c38d6837e27e02fde12a8c08af4f9d319d6ac0d1944e2e00878532517c3dfcfa8aba314a033a0ca2e8736aac05d49d31edc821b26279ac235bc344eea6333))))))
(br 87
(br 145
(k 7 12 0x62a5dfc2f36994fe933313a5ea115288a4d0b0dfe5ea2292c19754c1a86b1e1f7f12efea65884b8e2781107da450f88a17130329e41f285c8a1f2b08321e3158bcd675cc1cef50634675acac398f84f32179add83e278d63e172b05cd4647f13a1012dfe1282efb6e5382e4a9212c686417e9fedd1a44afce65122912731fa50c9588a067bc42371f030d)
(br 159
(k 6 8 0x66647c3507f3694158f8d5cc814687d43f744853093f53509412a99fedc25c9dfe34ad4400a94324a079a84a732284944c09cbdc270f325950f)
(br 96
(br 149
(k 6 9 0x49b194c17d5812f48fe3356c64e3a45a9d5d9592602e4cbcd42349513562a816bfb2626020c97e560264c93b7950d)
(k 7 13 0x234d4278faa8fe10ce83088edd1a276de54bdc3e1a0d60dde154bdc1135228fe2a96bfbafd9624e8cba42504a49c82125d1530838d350f93a2d27887b85b821a87c2c042f2c9b40b0d49dfc1285c9b1818aa094e73425210433a2cd59380636d580b0337c9b18aaa63680b030f30f84203c47ef57060b35010f))
(br 103
(br 149
(k 7 11 0x231f08c1291a254c0b11c79b7e88102dfd3dccc568a4c5fa118e65f3bde0fa8ef0f15f84a21bf31f305aa639aec32fe347bc1fa59db7065aa7f22675671a5649bbcca14eddbd459a3cc722f7b7225bfde4064ca4fb7531f518e7f31e4eee366404dd812058f98ffd247f17b7926b93281f932e40923e24be5bf566f21f51fc97b90091f7f4373b795)
(k 7 13 0x2b0c8563e1b04408e69ca110b510c20910b7f93ac707e6275cf1d3e9e13c1ca98ad7044b4ef9d53b72758f1a5ee3fa7492211477dc37a785efde3e605ef6632cbddcd3cbf17ba88fe9defb71f03))
(br 173
(k 7 14 0x10239af42bef0f12053c9d1554c1273eef5ed888604749182675cc1e486040c9182674043f92757a635097f938b8931f509c07893ca82fb07891cf87984e2995df878efb110b1c13c7158c9c2797da5674452bd7e1e29d0102356450ab3efe9d5303)
(br 151
(k 7 9 0x6d6907cca369d715435111560cb42fd0cc362088164b570245154609bc183ca485a0cab8e224fcc27af885a629e21185ee4a3f2228c44a8b099f7f08c0ada5de5eafa57ba6dc2f70bdfa4321a906552f79f08b5e1901219d)
(k 7 13 0x8b3e924e81295bf89f3ae6aa07eb1afe226be748d130333a4ed293a7ea4cb280895e924b9826065470213d7234e6fe11f4faa08525d21925095257973016d119019d8f108d25084b141737f08f2b250869c21730ac259947a5da2033a5ea10b0c2125551702b13550135602674bd4021e6bf0f)))))))
(br 96
(br 188
(k 7 13 0xbcd2631304c06506725f437e1a44d9401004015fb3920794896503d8db40d195d4328cb337e438c8d685fc0105c34068035f979a0b80fab18987aa8390b13913a100835bfc09d08041bc212a725c89d099a8f0d00e5c394263286ec3a5d6ac4ca195659304e24c4c3c47938bb18bb2f12ec9c04a50c81e293bba19d)
(br 192
(k 7 12 0x6adf994ae1c192709c5965750b2cac60197ea5db05c061ee74938081a0bb1865ea808373459c5c38c600dd84a03ee43d4a100d589b2c98bf2b3289cea0ba1c56030d7f0e10892cc8d4132f99263f10d7073c84669964c0180a86ee24250964bce2118cf40f04af3ce213907ec1db312b9d)
(br 196
(k 7 10 0x221e84643d07844874b1301b272b1613b540d208022f3233515da07120b98d4205c1f322603097267f95210178c93d098c4b0117605eec7f75f2b7012d12c2df461c1712e1c64061a09efc25c38cd0bf8bb21c66843c9143d8cbb019d2b)
(k 7 12 0x1ee27010681bfc364c49c7dce58b81fa3a9582f7215ce581800d7fc3fc3f40111f4b5e6b105ee1a010ffb903542fe2d03400aad580f818096958630f1e8450103210bc2f5ff1ffae479508061afe2d0f761))))
(br 103
(br 151
(k 7 12 0x221633415e690cc8fe2513ca256213f04fd11ce6888871fb21c443fa68653c13969fd9ba292e2f0644efe1384e3217afe2f193ff2f30e427371f30724217e581ee0ddfcad0c0072c2c0887b8ace58407bae4dcbf3909b71f106e51e72d544a2f2fd8091922a789e7597e86f8a09cbe74374ee381cd153d06fe2297ca9962116425d6dc2104b7f827b31b89d75218d2f7)
(br 149
(k 7 10 0x65fc139d411827fa4fc99a22f0c9f89f9f52f72f10ea32c1178ffc178c8f98f87f4ee88bc13cb8be54439788274f121926123e336e1fc813f9fe80b7fb0fc9cf85ee0b29c7c653cc10647cc13067d5bec0675c5b027fa83043aa8d0bc5831e0b93a5)
(k 7 9 0x81bd52996d51c8c9023995bbd2c418c97b813415d02f739d4083e0f958c81f25bf84e0fa5914be544b22899e82b12a6e5e20dc9412af89fe6a29964592926129f50e4396113e6239095f74b056e6158b92f95bf1f87)))
(br 173
(br 188
(k 6 8 0x408892b9d1733e4ea7b9fe831cecf8325ff49397f8c66b27404011adc30ee726275cc99478bfc9c079cfa55321e2398c73e994a87fae8199d0bf2f2ff273d)
(k 7 12 0xb90ffd3c6e713fc6951352a5fe2867c03260e92ff9550bf8073bcf960092c7339211cc02990c62f3e204040c1950ca988fe8110427172043175032100fd75032b430953f97f93a041cdfc9d0256009421e3d0f761))
(br 159
(k 6 9 0x5fdaf21fa40fd97f8c89f7f02f7251789ceb98350bdc3e758c12d321212c6506744b4fa64a53581010223990a2634399aa7ccd990975)
(k 7 10 0x909ba804c9e09fc668c832a1097539432451345e6a114945e260fd6dc8f23c7ec5ed58d0640cdd9052cbb45252b9d73094129797f89d25830948a170942b734b1422e4c9ccea969eb5e09a8895250882222cfab7d82f953a97f8eaa1831927)))))))
(br 104
(br 184
(br 151
(k 7 11 0x1121102190790cfb81f73d507c19f0432e7aa11ed067731f127821987089b8a5670dc7afa24e246e4484f661a84e6e5f266139ef28d8661981abd04426e4113937033933bdc8e6240113801139b8bdf2c33cf804e47d540c4df2c1882b920cc05253c01339b9c81f4f08f3135d5039311f3787033cb1c8f992a24219f942bf28bdc342627110b)
(br 155
(k 7 10 0x4f8582f9f09e09161f0dc009ceacf881bca320a86a5e1aea81f67f8a81f0b1a9783e35d53f3bf07c1fe31a83e1a9a52677e35907c322e72c626a5e2e4d41a1aa336e3e56e60d4669ea07e7ce90c9af181f1f4c42c19352b0f3)
(k 6 12 0x11ee61a8721f38cbe635568fa5712aa0986a4fcfbd297dc1f52ea86ad687d9e401138f9aa9f37e0e47c1a9c8e913afb95baa3e021e6569f44f5f7890b1722c6209c3cc7c39550f)))
(br 188
(br 170
(k 5 8 0x166ba7a03f43fd7e0f304c15bf0799984bede387077e39f0f)
(br 163
(k 7 11 0xf8b8721f8701e66068dee47d45d126cf72083b96709fb61c13b38336ff0a89889b9960c80815cb0444f15390d138f81835210ed67b91b833979a7c95a721be58f818ce0d0e4563f0ee65687f09d3e5960353cce723e0bec4c1a27110309f2b1a8e57dc39ed1789)
(k 7 11 0x6ab289813979a7c8e402a069e722100d4f39d59f0c631f08e673aa13a64dc6413e49f392fd030ba18f833089744c171773404768f8571f0f0bcf8ce23f2e7dcc10cbf97419479e82bb919c7cba769e90b98a13904e640ae0d9c3cc76e58edcb264c4e4563e1ccdc335f74b8735)))
(br 192
(k 7 11 0x89082b3713e272e5f40e246c0bc48320cf56b24ef19066606424390e0f310d587310d587197fb92b3f06338df46e244eb390e66563983f433b90d21fa39dcbf8021ffe48aeacc915ce909a8260d198667e603c3f40f3ff0ff0661fa0ff7719c09acc990e664dab0b3874d9d8b)
(br 200
(br 52
(k 7 11 0xf55c2b276f389f0e4ca26b3160ffc1f3fb030392fbea8059e7fe18e7fc1f85e787eac8339303e6aa3ff3c0faaa7b87e8167feb39242019aa351fc390e7210988492f27c89f2aabef54e4c63e12401998179f67d53f0aabee1c8b2c7aa3f725c806058727f0e66311da72631f3f32b)
(k 7 13 0x331aa0faa87facac41c83dc067e6a8cb4f031f1aa661f18859f9892d53547ee4ac02b6717dcfd56443690ff0fd0aee48419db82e8ca7c33bb57ec4d4f030ff598919201a5c0d81a7e89fbd606baa0167eab22bd61fe1fa0d7240333b9210e70ff5901fefeaed03e0608aedca682e44d545c0f87e8199c48eb198fcd3f419f793fda1ff17261ce66e38910c35e38b77))
(k 6 10 0x1f07989f0bcb158b8c1067390fd7f0fa5fa225607c1f7f0fd0ed31350f8cb0f507d7fce55fd196620f5e3afd034e31f5f92fd2103)))))
(br 116
(br 103
(br 86
(k 6 9 0x3e061709e1f0b08a6e114dc7c0c2f961cc2c7e031bf170b1f929580bdc7c0d54248f1c91415859e82f7cb07b85ee0b490361)
(k 7 13 0x6e1667009344840cbdc61538872b45884942cbf405cbdc570b85beb5dca5a05db61905c2e945fe0892f755058bcdc9813d8c942c26d3c7c0c04a5c38122e6617b984054ceba454f4d8882f7054d65e29e0553c7e6e133bc86aa7899e9c12621153d36223e05803a730f480b4f1111f4e278c422163e7a0ad120955094893f526d9c2c5c0f97f81f0937877f))
(br 101
(br 94
(k 6 10 0x73578036b113707cce091cc1f3100ebc2e90899bafd83e3315e13375d2ff1641cecc7eaf15016060f334f107c2439ae811af03374f)
(k 7 12 0x398bf031ca423d732fd27cb466588bfced6502d1f4a0b9ace61bae86e0fdcddb49721a7d81bfc84200c3e2a6706e42bada653f1741e2189840c33cf8111f188841f610302c37037f9490b39f0f11769c310884c0fa4a5044553e653f2dc1))
(br 105
(k 5 7 0x10e8a5e13a7c877302f3e8793c11f08b938733)
(br 99
(br 94
(k 6 11 0x21c623e64b3306ce67a08837211b43ae83725cbff5c0197fe585abf617eeac5abb62897de920bfc547908d7985c0fd9785ef7a4bb4b8ba65f08de9ce9897f90ba31174bef50e17191f)
(k 7 12 0x2ff22ce989a535cb46605e949702f4b5e7d20f459d380c7d3ec836d7f904441671e81fa503c4366e2a07eb45fe0885c1e2030fb7f90c48b5d1974e3fd25b821b47c5f85894ac5cd88ad84372fc7c2eb2d98480c40c5482971f2cd94518ab68337fae0ce9f23ecb158cb1f612d2f))
(k 4 6 0x8b0f9c985c12e3d9321655d)))))
(br 96
(br 105
(k 7 10 0x13878270f05c06cc8b0f8c415a5896022e099e858058982e328e09a2c240b917dabf60d44d765fe49d280b2b294d4fcefc13c6576ab2b172571a15b09f8064c4ac2c068c9f832138b2587)
(br 111
(br 151
(k 7 13 0x3f0f82631370391f4f0934f1f8fd044113f0dc681f89770840fb0fc7e83e83772f1d520c3f0b377ef6887da780dc1bbb687c4f1df644232c7e943f0fc3842cbcd4f107e7f60d87d8cb791f2f10f706eda1f2706719d3c443cc08bc9dcd433830a78e8b2c61394f790c2474f771f0b)
(k 6 10 0x7b89c350ff544e4d9377613b335410d68bf2fbbba39a8795d9691c4a56162e11c4713ddd3c43dc4e3091c2cd51b87f3a561f8dcd405696168b251387))
(k 7 12 0x98ac6a24cd41ac989c782766558ee1f393096dfe32058a88f89270d44e1b88b39309175a0dc3c47d64c12ce62c944c3d5435127362610842261eba3067417438985fea8b8d517552e85f70b0fc566e0dcfc8a048fb5c38c90e13616ae222b8593b8aa78f811370fcba370442d5c3353c6e7e8a08439095d21d3a16274119309371f6b030d)))
(br 98
(br 105
(k 5 8 0x27c56161fc3817f48782e4e0b0fe1c7c133d)
(br 103
(k 7 13 0x58c979c981f3190874f2345c664cef460abae56af30dc10d68627f2b0b2944f193f25d1365ae08d4f7ffd72b3946113c9fa43954164a57aeb32e02c128c45f216dfa05f78ba1c1743a94ac03e566f0e2a88e2b0b17190162202d6ff0b110169e08ea9fa88320493a2396d18114f792f31f03011462d0997f83f4a271b25ad1196b)
(br 173
(k 7 11 0x17ec0cae9143c4499266ebf69b67006ce190032d67006ce19375fb17f9120f700c666c1740c2d04c48c93b37bee16a6c212398402eaa5bc6b210a18c8bcffcbcc0ca79acd74e99cee5e15888064208e9e9915858564e6e15b9c87bd2589f643de92d9c8977d50f3)
(k 7 11 0x25c8901387193710e6a0270e326ebf607e5e6329e5a4983dcbf0061bc3d1c98871bafd8aa9e5a320b4450e238b859c97e6525f5c171b97ec0b4f2d310872e349681ee1f82e0b8f9aa8c8170f30b3905c7e02c5d0e6a62ee094f24f007daaafb8dc644e23120c89c241a8c88a060582d0b1fd6855a53551215d))))
(br 100
(br 188
(k 7 11 0x264031110e484e1353c2fb1b97b985e639f06e0263991f174893901fe1797d8098c930036e1b8a8ad3cc6e63eaa063329a0bac61e8701f0a935d83d73692689818e7926bf2ba76c3cc92c581f2f0e44c1c8fa1cc40ae3dcc2e0f630629eeb31583e5e2438ad3632021790e3e3da135)
(br 184
(br 103
(k 5 7 0x5e0ac2cf444aa8899f15858b8e60ad2caa8b258706e211f0723eaa0af9a22210b03)
(k 7 12 0x191635871558c11112226a354042f05c262f018700c442c2d8b7706a1a82c8516e67a01822870ac5c2c3b808840311439a8e61eb485aef1662284d25e170bc2fa10097984d978321fd8867dd3c0c458707707d81a791e5e021785e84e4768840d0e1dd3c3777978084ff797d0e585f76a8048f2717631f))
(br 192
(k 6 11 0xcf46c251823f2be6063db931f9cf21166671e9a887671ac026709f9a1a030782f1e627e561670e9a2ed0f329f258b)
(br 196
(k 7 12 0x1883f9f098033f15f900c2e8ba633e068393fb7698819f8df3c84311081a319089e6319006ee640ba82e6d222c9aec9a2d138b07b3205ce4733dbb8902f7110ba1c113d11e5ea7f60a7d421cf0440cc42c390060f478a811030d313f2b)
(k 7 11 0xdc0c3444009a89b170797de7c004fecbc225f776818f82207fb79c1716be832d7df9c7f8e2406b83d67d1fd24c22b5804b73c8427ce63f22dc10b5a4018f8fa3fa07ed1ee31f006358f107d91e20fb7d11a32f31)))))
(br 94
(br 105
(k 6 9 0x68cf9fc386aa252c7ea1611c2c7f0e1a4f81627cf878e913e3e7c5cd505ee68e09871f0d4370b3d)
(br 103
(br 119
(k 5 10 0x160dd5c31454dc7f040239a9e7e1f0ac5a6e8a0f9384c0de1d3c03168874fd11f19)
(br 115
(k 7 12 0xd5ca207e7ff0fd5381b086ab2c4fd53eb81a78f80c9fa78de1c3f06e67e92890a1c27a28090fea78aa6c7c13c0c7c4f879f00c413ae18e581a78f81f4f09e566f0e322fd8997e84f87045708dd3c9b671f07c6f0e0613c5)
(k 6 10 0xdfa151713e1c17eda24f886169e3e9e2089b81dc542d3e1c0c17f9788170b151309e238b8582eaa016e11ba78f8181585a781f2b378719)))
(k 6 10 0x7a152f9704c0fc391fa09c79b97d881f0dd5e5e0615dd90e278a0bfc6e1fa781817b82c1f375fb17f82e97bd78fd3c0cbf41784cf4339a7b445049a53c093703b157)))
(k 0 0 0x0)))))))))))))

set_option maxHeartbeats 3000000 in
theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1.H1 := by
  intro c hc hs ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl
  · let fixed : List (Nat × Bool) := [(128, true), (150, true), (134, true), (144, false), (148, false), (124, false), (130, false), (154, true), (112, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x440004100010000000000000000000000000000, 0x11000410000000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal hs ha) (by rw [hbits]; exact closed0)
  · let fixed : List (Nat × Bool) := [(128, true), (150, true), (134, true), (144, false), (148, false), (124, false), (130, false), (154, true), (112, false), (109, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x440004100002000000000000000000000000000, 0x11000410010000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal hs ha) (by rw [hbits]; exact closed1)
  · let fixed : List (Nat × Bool) := [(128, true), (150, true), (134, true), (144, false), (148, false), (124, false), (130, false), (154, true), (112, false), (109, false), (133, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x440006100000000000000000000000000000000, 0x11000410012000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal hs ha) (by rw [hbits]; exact closed2)
  · let fixed : List (Nat × Bool) := [(128, true), (150, true), (134, true), (144, false), (148, false), (124, false), (130, false), (154, true), (112, false), (109, false), (133, false), (127, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x440004180000000000000000000000000000000, 0x11002410012000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal hs ha) (by rw [hbits]; exact closed3)
  · let fixed : List (Nat × Bool) := [(128, true), (150, true), (134, true), (144, false), (148, false), (124, false), (130, false), (154, true), (112, false), (109, false), (133, false), (127, false), (121, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x440004102000000000000000000000000000000, 0x11002490012000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal hs ha) (by rw [hbits]; exact closed4)

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1.H1 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1.result

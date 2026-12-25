import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
-- Credit: @bigdegenenergy
/-!
Green 14, W(3,17). Exclude 5 prescribed colorings on cells 0..278.
The initial masks encode precisely the positions in the hypothesis.
Each round reflects only the cells within distance 5 of the center.
The branching certificates have 160287 leaves before up to 9 automatic splits.
A leaf consumes one zero bit. A node consumes a one, a seven- or eleven-bit pivot, then
its red and blue subtrees (low bit first). Blocks have at most 194 leaves.

Checker and soundness adapted from @bigdegenenergy, Apache-2.0:
proofs/Green14.W_3_17.R1.H2.R1.H1.R1.H4.R1.H3.R1.H4.R1.H3.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H4.R1.H3.lean
at 8f2290c13ec0dd27234bae7203073cf96614d209, based on the Green14.W_3_15
propagation checker by Michael Siebert. This proof uses a new table of split positions.
The red-triple pass uses the padding to defer masking until all differences have been checked.
-/

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1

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
def choices : Nat := 0x32120706e09067fc2842f37d89c3c2b8009430f58108de2ef133dc38220d3f8522d7c39c622019be848fc7b0a1dced163946e35718a9bef0180bc7ef41e8d090f250125baec74b454c9275b84703c730edaa2e6d9149ccd750d87cde28389d0c6721556c4d6e0e58e53222b91e4330919b09d1d3490e326d17598944c301c04121290aed62d270d89e3b3396a7d6bb0d90954cb41644f5f1f8f2bf552d1944749a055e5c2c32d466434901a6a23d2f1b2705d9315ab060951529752ac4f0c45d19d3656371ad70d4342e494bd50994b262332ccfec23996d3e60369d496b762aad9e5e3bb24a46f2f944e263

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
    trail e [3, 2, 2, 2, 2, 2, 2, 2, 2, 5] g (active g z.size) (clipped g z.red z.blue)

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
  exact trail_sound hn [3, 2, 2, 2, 2, 2, 2, 2, 2, 5] _ _ _ j hj' (clip_sound hfr hfb) (active_bit hj' hj) htrail

private theorem k (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast e g h code s = true := by decide +kernel) :
    ClosedState e 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
theorem closed0 : ClosedState (140 - 6) 279 (0x440003100000000000000000000000000000000, 0x2000000000000000000000000000000000000) :=
  (br 179
(br 166
(br 184
(br 94
(br 194
(k 7 11 0x352d2e820648c134b6b01ee96258670457258d632df22b92c27198fb0ae56191f0570f634ca9a7c807139181d5909d5e5c232b81cee2b939584659533f703407c81f23a1a154b1aabe0b80b521a462289cdb779798655dcc1535464152aac8aa3bd541c17412335)
(br 212
(k 7 10 0x3e1f14b87b80d415749d3c33594042b0aebc07dc7ecfc3c09ae9382a7882a328e8ba0209d3daa139023e3ee0f89cbd403ee9fe1e967e0a3e607e0a0159878970f712c4b15aba79386fb3a93fc27c0afaa7889699d51d4915c0217334ae564b01f0d810b8770d2bb34aca500b661a963e2008ee3a27f80a3b6659f3827013344f661d4bd53b)
(k 7 11 0xfd3c53db6032abde1f207c8f8855064353c75409bbdb63ee026d9d10f70ec3ec3e5b407ca5c3dc9707cbf92e9e1f404279f81a5707054f101a4e09e0ad6fa2987f4f49914c531fd14d3c14fc7cc27064560e832368a017d1e89577008381500e1a0f91d4b09c64fceccd1f89a01158e8ee2b09e0b02012749c3)))
(br 86
(br 108
(k 7 12 0x4b9c6647ddb40bcc7d0f7714f3798269788ae5f23ea7b88fb82b7d09f324faa8218240939d82a5f3de0cb54194b1329aae1f60d732ae1ee521d8cd8fde17386691251c41f207bcbab4db0232f371ef0aee21ee0fb29994f501cee81738ed1fd25205da3f4d15a2a3b625de67742b00e563f60bcfbc4ca687b84d4f10be9a2b1f7417165)
(k 8 13 0xda6801d7005fc9c4d077ae4eee038d5eb849dc0184eeef811838184fc348b7425fc01c766460ee87a684f9852fe21ee14a7828bd0f70a53f84d53b0edce3bccee80147ef0803ce03816653d4010063fa018fd0032fce3524461b8abccbf939080200815344d1d005c1750740bba1e03203dd4d090740a01a06640102802a58040503130145e653d439848170cd6b5403dbbf7f273f))
(br 118
(br 92
(k 7 10 0x37b9cdc0146ca60205e253ae42060783a017b006211045503052703918f82bcccaa2852411047c43d01c8c07304a55dcc1bbe8a407321266841d10933413b205f236822a836055f072335)
(k 8 12 0x1dc543b010139adf1dc8a3b8192803231b8097980e7701cee03226f8dee73840c04df4c8125e20e0a04c9c1a80c048c03090760e3d8329623251a801d109c304e451911807533894e06125ea66806120540c96ee1af540cd68f880c88350dc0409f0846131f3032703e606120afe0f98cc3f63781e6401c7ec23e7291c402de0029e23f604e6402ffa23a467c21f024018993bf8f9cfa83d018f984ede00c4eb415ab81aa7eb846c8ca4bcc008180103271bddc774a8041e440a7cfae521387d5bc1583c6bf79ce264e063e60461f273eae19b42329d10521))
(br 122
(k 8 12 0x19a038fbeea0b899a053b0054b06404ea760ba3e232128152c3182a9ee9f8712989efc5e928f98da2984e3e20d94e5f0c29c7f94eb8e2531c401cbc6b54d359484770143b9d928b8ee1a838351b4d1f50a69a298f89aeeca1489aee003c21a8f87b8ec0784c3dc149f5c1d3280f91647c536541542a3e3fa598d8b31b5f8e81906a5bb92eec0820406464a3e02a6914008f912034d228d90266977740574ddb07b94b88034d07c60476fc1c3500d23e91700a01a7154547c550c856f49c03fa4e42070463e21f3010308cb2071f08cd40d8660ac60e838ae25af8aa57a71fd4d537f)
(k 7 12 0x1aa1981ca47ec33052e20e766e82687cff86063e61c41c1ba7f27ed178e1819d80f91838fe4e139d949088203f21f386320fe33ab1e0fd9484a0104a072317026dfa0f90def33de4cea87c464ecfc41197441bedff0c65413b4781be5cefcbf1a87bbf80e17398ef7309652981)))))
(br 196
(br 94
(br 194
(k 8 12 0x7d550d7aa320f94c34153245615966050fed573f70b6322d9b6be2a1fb9ad5c1d0ac96ee1244940bfd87b8840b9381ceecc3664082be3fe2a2d8f4646de78655c1d2a40f662a48c1d591f0dacf4b770d7303f39e07e41f93bcf2787d9debe212d7c45f1190b33fe08d52df276138d63fa071ac23553b7f7cfd501a53232a40e535933d5f6ce42a9382a336bccd53395905ffb64587b83427059042ff07552335)
(br 86
(k 7 10 0x81c652798b3da9a60b3402107049e0a19a05730efb46ccd334accd02c4877db83661e038810f07ae6961592c1c2b9587a97829a03bb8e8012790857529b9924b0d6d6783b4f341154ae1315c733fb6d01d4d1ff0be7835a5413f527)
(br 218
(k 7 10 0x357f11ff1647c451dd94271dc747fc3e76599fc1f3b0e6ed1f154ae8a08a3fa1ee9a35d17d2546a2c83cec590a6b29a3fa1fc4cd023bb33d08c325715cb3230d0340facaa80a4657732945f191dc346b57990a6ea13ce54572982bf897ed17f04b77bf3b3909c05590348f907ca65feef55233507)
(k 8 12 0xd13df41a87b9e86a03fc852a0c854d4f42100a9a35530f9fc22875ac6b574f7dc303e407d648ae6354f410ae1f62a5acae15c844f0500b210287b8ae9effba38603e4a22934841535c33d0d44f2f5177440f90b2e6354f7fd411f300d071e87c806838f43ee2c03e41f91f1d11f0560cac8f9e8ee2b8f83e18b21947c6545d103a8a00605664e014ac7cbd408c34aee6197449ff320349edee1f12f107413b))))
(br 118
(br 92
(k 7 11 0x524ce8908947c66ac9a8421e9cc0399090ed1403027441fe0656413823e3fa06c3351413821b3b09f5ca53c178b47343b07783a2120df327636820dee525e2028d59e8f5f533c0f7291f50260d7303eadf2720e57d41f4ffd53b1bf2a3290814572a8291fb2f1093345f2335d107)
(k 8 13 0xe735acf00e0a0181c9f32114a4452f50040c1c948a61705072f10fb1dc330109c1268809a81b451a804bec771bc042980818fe82d9d94a783f61a8fa8ee0117c8c5300ac8ee971608d7c1a571c97a8ee950aa12771f517caa03220efe07df440f907b80efe06a1a0f90f893c0c7cc1ff0bb7e181fb5f80f70f897d8725509c4c7f47cc0cde13d51e23f60f5a0570f73f97d8723fa063b89dbcbf00a1ee12c05ff441f3c0e5b6fe200f6cbeefc06405bddaba2034278615dbdf6cbc40341e64551196cd43dcbf4f2921))
(br 122
(br 88
(k 6 10 0x164047c451647c6c058086603432394b1fd0359c80a59642d354c4d0108180a9889191f0b042a61f1fd27334590115c03390aee6aa5f1d07)
(br 108
(k 6 11 0x33f5c56af887c42c640402a6abb34450ca969aee09406248ec1b87d8580c580b0f0505e20d43c7d42e040699eaa1959016491ff22492ca969a3603b774b6507)
(k 8 11 0x3344d1b16404270bc535dc14d653459328f8fe8770f9d836cd03a3f7e5e2820e85c35268fa81d1f3bb281b2b8fa83f7e5e20e128a60fa938081f527350591d1f503fab2a69a03a5e37e0e8040a3ea3e170201d323a47f40e5e24e229dc5325264531fd4d074372a80876ee12cb63fe74a98fe93eb88a2247f53594154326e2d9a938010e8785b271f53280ffc30ae3ea03978d6a9a6832570b85725856b47683a050a978878aa1501c353030b21)))
(br 86
(k 8 13 0x60858ee3a03a0efe0d81d0a95c0a1f8216060381a85838fa84c9788ec2f040987d8b652305f440e085e1a7849863b2653d444ccb442785e7d4cf5b3b7f0025f6708fe8260b84f0c529fae03382178b0fb85b1ff0f9134269e1b80eb43701b68065b290b270664a33f6c071d87dcc80140815c13bc4a699e0dcae1ee15ca4853dccf1500a423b7727d700e95838fd8ae01d7d4fe2fee3bcf650825f16d9788cd268043fc2f11da7a815cbc43d3dc26f68a81fe569fe2699a3b2b00a7987d86086c3ecec412f14f984f1b4ff810bb3)
(br 82
(br 108
(k 7 10 0xac243fc0981024352b8f03c5654849d80f138c9b6778c8a80d08502aeda192b024466da5af948408ff8322b408fd681a571ad2ca4026a40409813b2f50096bb907b80104b59021ee306046d97887f9094881c10b81b192b8fd681204808c10d8298213020d8092f1c1213b03)
(br 96
(k 8 14 0xf41c061ee065b21c89818f981f0701a137303ece40cec1a8084e530f87b932354f03c6a078d5ff41a8787cf429828a63fa04d4c04131f0c129cfe8287f4530108c2a2b1f7fd031f306e4e30424f41f048383e260b7b8dee1f12f101383da0677862683e2047c12760e0a71fa02e08f98ec960aeaa3e69a0aebe2e60c9c8981d682655c7613d21549c3c09139a8270f58213d20549c3c09139ae884657064ae0d024ae7ee5e206cc83e720beaa466a0e06954c119026ae7ee05c1a4657730aa172335001194b354535f123390329)
(k 7 10 0xb2071f0153404c7cc9a0a060a6a5d207cc040c2f107090240630d3f4401849d807b918181ee3b2713c4f0c955fdc24a40327cc0ba21aa12d6a50127ee00c25343de3c024597fb4d3d17dd22c8f83802230bc4540a098481d695a0f7034720f759295381)))
(k 7 11 0x9fae7f031f300cef0c1775c76268fe8181f3c27114063fa1387c1c038f80c7f273b291dc1db28387f3d1493c1dba9a23b6541076fe0e120aafee527f27027929dba80fa839dbf81c0804ae43ff3c0b87c0c0e094bd42527a9d43e0607cf1949ee04af854a47ec048180e3e273bb3))))))
(br 188
(br 189
(br 232
(k 7 11 0x19065ec13232b8184e2b8e9f84e0306a5ea2b8195d9826a59f84d134fd2c560615c4db27783a9657019c18fbd9212702c6c938d6569eb6692057072b09b820ff83a58e8ee2b82a2db24e2204e01158289f02522c9e8ee158283d4f7174ee2c5d10842051f58107015025d204840ebc02898efb204aee323b83bd8061f230041907596f)
(k 8 13 0x6de2df23f20fcec9af3d72678fe62c3f04efe9264b781bc063f2266b7fcf003c1064460cac8fbfc5af8803a927eaf4b7f01f90535abe4ed8c90373c0c8183a921ed7d6b5ae401e080c81bd80692cf2ff1ec5cfb84b77164979a06b494b771ff0776f0164206be2320addc130c8380c83b59c564098e84f11ff2902b3b770281a5803898f9186881248ad5f1217104903bb84205038fb13134492b6b57ef))
(br 101
(k 7 10 0x35808c8fe01604ff5e018327e1638ba4715f15a48480f919d90af016e22b090111b41016ba50f4e20f405ac656400c17641c784ce2b371ff0be924f74a9b2078214ade26e5f1c40df6afb82256670d1f23)
(br 211
(k 7 14 0xf52c6e2c824bcce504801939cb83b2ee261589a2b12a06449389a580e3701d644d2240eee960380da681dfd4776189a59653c070acdc07591f1d0ac0715803a787c1605642434305df642709c04dc64030049a0700fb2065993412017640f063ec5f04e1d3f371ff0131f93700e4a1baa4fc13030d1f23)
(br 79
(br 233
(k 7 11 0x1b806a589bb81ff16435c43706958e82bb30181f96f03b24062b1f23204b308745f46085abca47e609dc0c01806161d3f2258242921204c1481018ac1580e0426cc29211021203c5652435e0aca415b584c14443ef787e40d27b25044b6b00e037f6489ca87727018c1210907e4771ff278e9b22b0ac7fc714f12c062b0ac2b71ef4f5b34957)
(br 266
(k 8 14 0x75982587607dfba7e03da2520f8380edc4962b412f50ec0ecc2589603055700464c93040c24fc2c6c81a264e0ef129ea02dc7042427a959dee23a1dc0c6c8487c813270ae2606090502404971d3f02c2b1dc03b59587da7ad9a48009d8632903e88091f51db440dfebc0fb25c290fb0ffbc4c13c3ed2fdecf6b08c1a608cc589e04c1437068ff93c3ed9282220980137a507f1f710d05f1f71019194e77196f)
(k 8 12 0x1a198b064962656acc8b096573b1395024ba09bfd780d0cc592e4b1359a48188b0d04b0d8b0126e267e1dc9c5917cac74635984a48576c9798342bd58573b93982123f226071f207e5de6e22ab8230c9bc58ae26d97d03432228be118fc8195283607bc7c371ff710346e263becb781b898fc8961f90d00981abc7d84f2f313c7e4dca50ff93cfd4388f93c37bcb30e2b30dc757c7fcaf4f7502402a4812167e11c941)))
(k 8 13 0x56b24b057664d0ac7c034ac140c8c1fe8260642136556638827c9159720626423fa1052ce22bcd0271f13339661f2b05570ac674b07613a4a58981a093124e249589abbb992098ba560a574297f71af027922b13c57c1030b09a260995e5c6090b881fd6090e48ad2424593b8b22cd284b0f159647fc59044ac34741d2421659814443c0d4d15ab8273f30534379980c7c8c810ec7efe019a2032118252d117a89e0702649f85876b30fe06c93f4909ed)))))
(br 164
(br 198
(k 7 12 0x550f14c3a56124ac1ed7966939e779df16670fc7a26b612190f4e607a125e6151c9582a39971bccea60347a2a0341c745c32b225ddf327307f5674d0382e13990d0923fcd298a608868f88b21e8ff81e590ded1d0f45f1e87b81eeba0f62c3f17531641e398b3169a1a2a190b21a1f9bf34a6244b20d8bef394b)
(k 8 12 0x48e41f9ca59aa00e42a62487dbd8cd29b599a08a987dac864212543dc07bb7ae8643e8e42e1f96b1057c22c3dcbcc32378f89eac8acb80300ecc0094d64fc2c007de421619504087bcfc0f13875053c447441043d90f79f85abc3aa080c8420553ef3f05c1a829e2223e60744e3a849f81f7661fca803ef03ec09db7faf3bc2b25c58193f0cb16668b835053c444ec07d876fe4e0963a05849dc064dd8c9c3ec0489d3d41d049ddd7bcfc25f0db6fe6b93d400586069eba3de420012f90b0fbb3494f))
(k 8 13 0x9a0909aae2283582a9a6a581b1f1345f0986c7ca48dbdfc2b8ae06279389e12920132f1273b017f9195cbec0c2c0567ee73570301a4639ab938ae12925242334a64a29828cd2b878ae4e2784a480782ab8462103c154c298af835a06954ae5212167e00e1b1f2989c0f19c0289b993ab948880225c0e4d4b7700529231f04f57030231b3b6e938524f09953340a0083c12138277404a681257272f14900aaba784859f8462b83e4023287c2313d5cfc143c2fc141b5fc0839a789d86a929e62bf3a7857810045795e729271141)))))
(br 126
(br 103
(br 109
(k 6 9 0x2243de90a328b5f699842062a2a864020680eaa19ba4f5c56428aa80455c91bc17db486aa0ee20d8fced210323)
(br 164
(k 7 10 0x99fa9ac35956246409cbb156c4910c85c42190818219083ddd3f03870642f849430db3715903e58a02c0cde491f847bc21c1d0d670f962b280deae3e3d6ad9701a821f121cdb0d670f9754b)
(br 186
(k 7 11 0x6bad16018f43d06c0d182af48480e3ab2e220812b20374e070e2a288036511f302d269e1c0e8ca32894ad871258e8337d0cda264f3a08d1050739c337501466160c9de51c91cfdeb622523b9d2890519ccd249c491d4fca33981b12785cea460b8982e7d30212021a4a0ba8bc4090b81036ba055bc41f38f535c178a551fd210357)
(br 219
(k 8 14 0xacbb2459713148f510243b46b64390e450ead81fd270d42444838eaabf9896138518104acc7f52aa628dea21a914923f0fe4edf46b61aba4fe22ab9ef683a09df3a4e913ab81d6b1038a03a8c7a5bb81605c09da922d93859092be5b9981124fc245715e5c8171258ee08058fe83621ee8160eba4216caf320bb1e47e29b7bc1768e6c55abb6e48579908cad575d43dd01497c8a892ae86ea054a4e22bb685c0814f695edc6d054975743dd3f1ba7e5d0da21c7df8bf3ba3bb756e3e63fa0fe81b991fed7e3fb023ea0741643852a7151cd565f23ed047da871f31fdc17f03)
(k 8 14 0x218333b9b20a920283857770d54aaa5b292702dbfd949d27b02448b732921210c843bcc80e89749dc143b8ca1ccde443139de05bc113baba1fc16ae3fa4221d0c0e0d8163fa04ccab899010dbfc08180032314f7c0cd9031f462f8325917c8dc4aeda15e04528a95f24031912452e2860a454c90c84206ae04ca56c818f510320aec88c9c7489333023a7749274c09f848151b048123fa0561c1357210ae0a43815fcfc0e3ef044315c025b05286e24b1d12431487a249a981090774b8f0ee86e25b096710716cf221451fd0e36677336f65)))))
(br 159
(br 184
(br 113
(k 6 9 0x38020b8af920efe05fd91cd57069c94ad0684c6c95487041fd0d437b20ec87b47fc0a4be45d59884efbc21a317270347f09c849eaaa1f81327219f50512721ed1f)
(k 8 12 0x1d2cc9f2a9a9380a2b5570424550aa12ca06e36de071f0106a4a0f8741c1aae81adf82bb4349c1d00a1a4f022a808b800999380e1201ebc60aa8493e0a47ed549cd407ed54d46603f7c2d655071f1909266070a404174f9a81f549148520707d45292f2121d2f2de071fc901baa8b01f21d56d1241f6fa3354dfa0246e8693c09e47c5042a8486a068d938e9038f89812920343dc4c87ba480e273bb32971))
(br 188
(k 7 13 0x961aa7c211f7106a7971008aa060fc12aa01d547fc03aa8f84f3fc2e64f804a71925867aa8f81810acf053e108ff7812030fbf804eba4bcb8c5801c7c075508477bc1f01bf83e0901c75e5c57c1d1383e0207e2c64274b1101c674900855c102ea4c5b8cf9a85721e3ec27128ff908198215705e42400fb57dc5700c4a1a261bc0ee651551fc9)
(k 7 10 0x49e40d8f89c13b600ca432982f2120a4447d066c0fa7c81302018158b2f8f90881ef3282fe79f80609817f8f06581090210b1ff03007a203b28fc35e4888fcdd18032900429810441c811081e784b290aa175f12f84090fb2838d981038f51003419b3ff)))
(br 117
(br 111
(k 6 8 0x1c41c0083bc8490fdbc89efe7e2183743003df1bd91ff03b7115dcd0d3c17abc9a20297a8db0471076581)
(k 8 12 0xb662979bb8371b014b01b113b453a40dc44ed149c571e40692bb825450089a58024fc5801494312e2a4b2d897213990d5db2264f1218af60b62a01b9d38295b0189aba2866009b80d153d95c08e88de66b6261560d719f1c4dc6c9987fc1ab74e4f3210dc47157003573fb15c0313ab04c08c0bb83fe7a1b47fc515700715547f3f9b840dcc10c5e04e2708186bd81a770ae7ea3b86f088f28b157aeeca0829eae06de88a583817dc4cde41ff97b2e3f60346e049605286f2e20e06f123299bc81c1799b8d80896408cd9b821c67c3ff550704b113704411819f1b4559))
(br 173
(br 111
(k 8 12 0xd5e402bc996043f008d4eefe0ee0400ebd74ffc228dc595920e518860d40e3f746fe6fd98923ff09392da3241c2925d935a9286f20136fd0f70f8948736f90fb8e6191f1ad2b5b4af6f84f098fe9be76fe0394207df65a3811f51c20edf10d46fe0ca1ffbf6603e224e18ca180e4914e4bc8c96d03ea279dbf852cb463295aea398998252870236076e21901ef87fe021240f92f227992c1328ca00e4a7d1857c96d810b)
(k 7 12 0x55258aab2019b41f5919091e103873242bc8a7d83f12368013b898ca1f088db7e8c86320cdbe0237c646d6514050080982aba7d81a046f55c0d1dd5e440106c089da4bb8e6435713890498977224040310c8a6ed91b192704e0a006721cded55745519010361cf8435eddc3b9c20697431b52c018fe8260a4eae599921023ebbe7f43038707))
(br 187
(k 7 11 0x2f4952c2f61c06cc0ca0e96ef5e1c4020e0084fb2d190dc5647c3ba7caf12155ec1b9f2b838bd28c86e33eb28a3b8045727cdc0a74bb87757914fb04c07c14455c044144e7c0206866ae2bc886f7b0cd6c1119ab89bbc48055732443719f072701af6035c4dc7940ab902ed518d56c0ec06a5123513c3ef2568a4ca2086e5ba34f810b09)
(br 194
(br 171
(k 7 11 0x10ad8f8978cd9dec34f33c2ff082c22a22fb640fb8c5bf88b4504b28e72106dbf02138242c2204b2f7d189f019380f738aba2a1c0fa8f88275d4387b8b2e23b93e4e326622806260112f12f34113e9f23e21e8b2be9f0f7970b25e65f71364065f06a7c068985f9f107ee8cbcd4e1ee0bce8c5f1167e7c40da71f1035b287ef191b43)
(k 8 14 0x196c8068cd0c5e1c514b11622dfe8c1906b022676de46c1ded90e4832130e732eb1cc646c3fe1b6c3bef21439f04f0f86a19dea30b6c848be393988a13dfccaef4696087d23e0682c2565c40693824068649c4f8704d18090d0c8c3157bc653d4401c3842249fddc224e09c55b00c02c8491df0381c38ca1145132420727b821979b3e44330183e0a27d21247f5323b0fe063609864cddc22a7d9524599014ee16d146e240e04e7c35e496c329e66224e3c8df436c8e7823447f5949f0209f020603d38c979e90b0957))
(br 201
(k 7 14 0xbd130bbb85717a4a36070e01b3374b88fac80cf34363ee20e2363e06f840dec7081c381ed3d7bc206960e1e5c224888774907f5bc153b819089f1927c4cce241af0892220115b2b89828ae09cf8d8df9a00d2cb6ee6627eb84137d2f486de43320455c21b8cf839387638a483f65b3889392f2369945b16dcc57c94f8109)
(k 7 9 0xbd013babc2a839647c708c8552bf08392c02e240eae09512862b0e0607a32f6572d8c957128ae3e06087afbe792f595bd1400c54219b808716d28cfae82a1be667c6c2abd8aa6f8a06f1e1372a809b2ee0df128a1456cd466079f1927))))))))
(br 151
(br 164
(br 117
(k 7 11 0x264fd4c3f2014fc1fe2c9a7f6e9609a09a77d24826858454c4d4b3fc1062f3888c50422db8a6225b98be826bf8c76dbc3892ecc0d4d491b09a7ea6d89b82be0ca5eb16268a7167ea0035adb2f55f3914c714ff14c432fb897acf807cd7bc5807cc5e891643a707984219d3bbd7dc427ef89a11055306ff05114b0d07)
(k 8 12 0x17c3d1518ae6973898aa73e29c3824c5b14bcc24549c98a0f93d0179c5887970f93d15056cbefa99cd3a687a0f43e61c62b798b5e07f141e8f87ca9cf820a7b16bc108f8227e15aea0a1faefa6a99cb381f82b7d4c970f908b2e013901f96fa7a98ad5f09aa6d72e2a25dac658c0953ecd0fb300ecd0a88636e213c44072110c2236a6038c8f81e879bdc40f4b03621df12c0e0aa69a0543d0387ca987a0877436920771090d))
(br 160
(br 194
(k 7 10 0x2e007546f83a99c864090a60e3a1a0f5348a09005020e8883511538b17c5f8717c7fc1a0580b18ed97c8161f3b534121c0d1d00a1b0d1f0f5145c540e9798ef1f0e825ac193d09a778627f2ca3e10ce60e121a05e6863a37c1fb8341c75947c190e83fe368b3e0c43c8ea4a08d55f101a12835a01c743109db5f71)
(br 117
(k 7 12 0x114288a2ada752c08a22a8346d4a62e741044cb9c46ecc0f32784d3f99779490e286970e28624cbbc828c087a254c434b8db78721bd4c1b170d0a61ac60a5171cb2b58bf9b3f510e7c0f324ab432bcedaf8be9b2784f311054692861ae25699bb6355243985c3cf6cb7ad432dc5e2ad0fe5265c734bb3d44174f5507)
(k 7 10 0x708a2c32b88accc7c4f0904997150de49975503cc658c66857520043cdbecc145541c436f1f02198d481c34aa1c52402cd5541d7c248c04aa8041e8a8094931aacb828d9b78c8491e87a2fa4aa8780d3e8f4c40d2aa4848be434bb7b88153d0f7850e1942c2231df1442885838f4516f55534d)))
(br 162
(br 184
(k 8 13 0xe36c4f2f579291d03a3e20fc83dc3d41290328ed3a08120f8df8068f8879b28381203af2360fbf0363a2f84b294ed81d4103bbe0f0346ca53cef03ca4c30f89e89ea6699a3a09dd07213106c3a4514c551123fa1a369a0291f1b29bf81b4d210363a0d9798140e8695535e76dbc23668f43c8db355405668680db343c86cc0349fce4a3040ebe13c3c353406f781a8276eabc8e8794d1e41ec1038e8d520bc918dd311f53c79c1210949)
(br 188
(k 8 12 0x21b30c424b7188e89e21af0428a0a46c46211f1521a1202704b702cfe62491b1d012fe0f4242c4f0f46a435fc2e62486084a490abe2c66908ef21b301c0da481de4740d016aaa5c100e420b0420b9f7491ff0526a1048e941b03aa434c4257c7900e3b6e0343c2f8d8e85f291e849882a7b59a1a3a9e5543ca9609e424a72f8ea4811afd28f4210c83b7e0e1559c235f1b6f4d)
(k 7 13 0x15e49034840fe3a620b4f248de291e90813c2e61240ffcf8f4a4862c248920721095f0929e10859bd437b748493de35834093d14d7dfd340b07a1b29af228295300eba1b310a6bcde3e22c1c4f8da28be9a3a119f414927a552070d01c92295f02a520d3d0965)))
(br 171
(k 7 13 0x27c1a05db6ca304a67e433614836a707f2e6fa9b1b58333e3d4f13e552903402ea4350414ea434a66c03a3fe2e199f2a8170f1982e363ed486879a8804b181f34eaa548681a7a0f43d551b011750e2a8f414bca484cb87a0d2b0352c32052427e1ea680f76d9489adf1eb7c580f96f0feb405e71f20fb7935295515af20f6b4fc1d2a47a9a6217c1a3f6fd0aa463f2911415343)
(br 163
(k 8 13 0x3a42db0d0798338fcf81a12048226b1ba9834753c230f433c74441c341e602f16ce06c0e3e090d154b912c92088385a081afa3a9ea20053e1e4507a023983ce7c7c120aa8a36198560137a70e4179f05d542b0d07258ee281a9f0ac7400554563e0684914012051474450342401038ef0b98925bb7a83a01249fc80112c74fc15a8d98587ed100e3b6eaf18212926f218b0035e4f856461e01a0ee603808ac0d4b1d116d064c53381700412e60ec6aa27c7c121a0f817070d03f4e0b9aae60eaa463e89739aa8369c0bcf82e6aa9dcd545315868383f0d4b1d43)
(k 7 12 0xd170ca6c0d06c0eaa01d540403fe0eab1632da03c17b30d29c172b5cc08b9eaa9c1d550c0ca784604868666c118798075054c092b0d0ccda88323bd44e61e60c83e3f230fc2bc1062a6363b378a4f8741bc3a36e602190752c230e95b681f048686d556714cb32b2300153550cb181f9bd4e9d4a4b1d4337))))))
(br 161
(br 159
(br 184
(k 8 13 0x1f3b70a67e793fb787918b8b68626fd0227eb3e706267158fc8f8a08032b295c40f8d3b9879ed825139f9bc011289c0c6f018d916c30aee61e76601e6227e030a64a7932b78790818cdb7e8be3e245be83e2d553adc0d44e712c1da703057663f01db85b879f9886a2503e3612a980acc1900a36e6128152c3dbeb4408647e1e15825794b1d04a3fe0607c842265e47d72420bcb88ac241c46d9a092cc651f782087a53238554d4120d555c236cd12ccd4cb88e8ff8a3719f2749)
(br 188
(k 8 12 0x7fd2074fc44b3192ce04afa0809cde49f8f20164b78be07b6019bc2b5f0c413b98d5bc7fc203cfc1f849886adf935a1a824091ff4f812621586212fa17de56eaf03510510b188484be10881f927e1e43c4e39836be02de17cac261da4fd2251ff0ac7c0c8459858f27f210ad7c2b0e80c3a4ec0a424e0eaf87179598f204bf93e4e4317ae04bde05a8d9862121c4d41a8593e431619a6a3fe9f7327e10563ca58e8020ea5802564e22004211ff030aa3f227c862c668ffb393871c10fa9b6713109c949)
(k 7 10 0x1f110ce7e63b68207c7e79248c6b43cc109f80c034908401bf99527941fe499414f84227e03219ba305292c762cbfca0cf01653f903cc62cfdb0227e058190cde28035f152560eb9be817f8bc6bc138be125ea599e40ced066c29888c410848424e92030f351)))
(br 117
(br 111
(k 8 11 0x27982cb0214432a897ac0be8279d982cb0207e0443d27a109e40c40e884f13682a365812f509eb67e2783d5f53030b19465194bd5f47e13d6cf4790e34ea56504a6086d94bd5f47e2b4a2be1047c55a867bda144cb4e14784716514ea238b297abe8fc12b77a4162db29ecd9884e218caf2315e46d8232871df02895e5827efda2d836270d3157a1f5c50e9e642d97c8fc2721a349)
(k 8 15 0x62a94ae07e768a22961f87e2580524449c10c546f1f89a584f1993e0219805fce2c3f3780292864f1215d1427c590c5b11034022f49e1ab61669286e34e4f3210ecc21d9a0831545ccc43b0ed3c45ce04b3b11cd0c476d10b21102e60a98a229662adb29e8bd36858e95311033f69cc454cb64b053f1da1b250e14b2b90858187e310c4311b299e494b316c969979650764a0b0da76f242de0365f24a08e69be0612d82167e0ae2a3f43045b42fb690c015397c1e78a5f2f2921e0925f24a0c55cfa3d1f0049c21032b))
(br 173
(br 111
(k 7 12 0x86056b47e4ae061a9c20642017244113e8c2184351b599d946cbd5f47e623253c64a7864a7c089b6531412f51b40aa7e49f97a267253c0c2c03cf25e415b92fe621935a862fb6bc8fa8ca4597db451f0994a31c282a3a709941518fc8ae4a78586a8c83cc45b8b68b671a3d71b4862d9c68f840ad693cda0f3c92149)
(k 8 12 0x25864420c8d8a8de21570062af596e1bfbc03b7210d524646c00dbc522d9152a8293806147be1f2106a21030f8d8a8063301f97581811dd3f21df324b35ba18fe83e031b570259fa9ef83e1b7363599d3f24fc06ae0431f93503388031b006364ee6aa0a1e1ccbe1e22f5a4422cc9da098287d283f20798a687d6911521fe8149dcc3d542af58ad2714f5ad68606c3c034b0ef3555278b1901))
(br 187
(k 7 11 0x19e03224e07a1e80b6b98dae21e2847c4e09d741f13e284aa60256aa00408b2416249e7c082cf054fb03f054fb912707c1f052b049cf111c50ccd09bdb279f82e487ab8263c84d241a8f8263883e55613313d1f982ed1fe8c6a924217cacb607f2ad3d22d25b5c418904bd49200205a34f3fc90b09)
(br 201
(br 111
(k 7 13 0x1fd3a4f40d54f868414dfe7840c25324a1e10ff1433225dd1dae1a11b311fc4fd7132ff92267744fc2921469b5b3886d1f9013a34f5b1c400c4ce34643361894d4787bc0adb47c1ffd98dea213cb8a78e37b16629443220ad8da560c5b5c57c18cd95a0f902a78312f5018414f4971c90b)
(k 7 13 0x3670cc99a324e598e1b3491c3667a014d41bb36f0140cb30716d28d9f6825b31fd07c70aa818d84932d987f340a36692826f12c4f5313f24fc70aa81828584e09d0f9c7309fb464eeef8272982f09f83679015c24ede37cec1b1f0273fc27a709c23604faeaa29c4eabc20a06421e0f952271083e03570c40b1f15052b))
(br 111
(k 7 11 0x10c01c53d2641fe709ad084fe103183c23d10e847e62003e1ef45801f7898641f73613c0dc68c3fbd0b0863884e9f47ae265ff24435e9be6b93d4c92f1c1992acd4710274f5ef4fa3e149)
(k 8 12 0x62aa83e10d7ec0c6437d4cfc06960200a21b253ec0d5c025610d8a7a6f0af120c93c2c05f0854aea22995432574364875829cd544357c503064110f32780be101447143153d44f07cf7f0deb2425828050cfc3c01b789b36e10c0d546ca989e3983e71407b89cd0d541403c0fed6ba500319b78f094a2dc17c23b6f1ed1912248c5de9178a028fdd6e86aa0231433160c888a3920cb155651e19f27)))))))
(br 111
(br 82
(br 196
(k 8 14 0x68fb876820341f15f3b299b278a8aa6700303b6aa9180e8b0f40ee61af60d662736cb24a4211540a62749e80f7311094e88648ac14c431e92f5056da970ace6c94f49136a66514f64050eb980b920e365e44210e0855214f1e49a21530357073e126a7804d164206a14fa31244f52988ed04132f864130135f121026be2763e20c442afb7364f295b0a64607c87df44150d5541a6a9661efa26d81a557d6482abeff6520d4ac0f95b0742ae67a3245706955ccbea60e2044d034154d812f153038f)
(br 186
(br 148
(k 5 9 0x1f842074e39948176c14eda8c7940a0b8835b1d18df63411557)
(k 8 13 0x82b78a285c4b7461a8a1712856e8c1fb58e21a0310452b64b87ff425b350e2db361f8fd4319f8f6420600c32f6710d03e6493f2845249215ba3e1ef006bd97fa04ec1ffbca483ff3b19524bc400dec71a10d31cc87a00a48e263a1351ec215b1ec3f24adb1d1c58aa04d6ca436b886813a36301c813d14626556306c710e8386bd85203554cf7a14877142987a41713113ec0a7e1e80c840fbb88e9d71d81a357730d43d030934e3d5b0b6c1a90e383d203ae75a6310946e206ae0aa3d1f6d0c6063d359c4491e8c1a75489add18a3713ffa14d))
(k 8 13 0x192bf12eda92b31422b81b69092ec925cdfc9db1086336cffe5d24c40bc63f6d4636e3f14293ff5316ca328c1e3c2d949ffb281a870272eaf7a608d47090818f6d70fee601f7f0995929ee135920281c62a981f0abd397c26cb85f2bb8949ff87fe1481adae343560fe3c49063b736821de7f23bc34bf5a15c0c8b398696cbfb6527fe1de432f7a07a14b7c7a5ea62ca4909a7f22487fbc0fb45893de5207d803132847cdf3bef9b21a315)))
(br 86
(br 96
(k 7 13 0x267044ce089d3f8413fbdb4a213a19d83fd608b747c2df183c3329ea0e277da057046346608ecbf333ba3b9b227b07249c0ef07877c1a81fe06c1e14d2f108fd7f31a8386c9c7b5b40c9c7b50cede476c487d45b4f1dafe6e1bd3248917885be91fcd3f40701f08763f5cc891ae9e1f503a306cefda3fa154275b1fd6f91270839da3606350106ab677997f)
(k 8 12 0x896b8994f5c91c2024c81f25fcc46cb6843f6d5a18d999c97906aaa0e6f2bf820d40760b9aa8716fd1fc7179295f3100280bf9884371648063fd01f04079ab5546dd90573791f5230064a003c2005afb5fcc41cdda52860153f90fab99186a0af694a89922933a7bc8d84a991f9ba2dbb594077f311b2060285f7f307730577f36c81ccbc8e88176cc80aed1a83b6fd3c7706c0c7d5fc0321c9e15c12f902ccbc9c20503ebc23c82cc80a02620a80a622b8862b8200d5ef43aad889c10740c0305574f3f4d))
(br 98
(br 96
(k 8 14 0x1dac10361e3515f047c357f26407fd7802ca3bb066784c13055c7c4cbbbf8bfe10a21fec13b8e19957d71d2254cf087d3d42bf48d43638855ddfdfeca42502a868a02a521326f08ed5316dddffa46a7a0451599dd3f01b015b09aab716d013ab71036aa3d225dc550c225dcaa2a0ac65ed1f3f82ff0f329d3f856d468438806bdba009c44f50ff47d5cdfce1046aafe61c785de3f41fe8015de1af1c402cadd9b07)
(br 196
(k 7 11 0x1f45bd9150e70211595b2e15b64ab9480a02ab8b63fa05be32f08ad0a6816c6c2b39e0ab948810f1fca6c1e93d004aed9071d034be550fe01434be552f56f717caa9afa05434aa521553f4d939b253d455e10723)
(br 186
(k 7 11 0x16f85cc38b268cc97357290a37f1c57a40d1f7f099428605cc3228d74ff2e8608302151cc155f258c2db290c3d038c11fef4a041ff481c155dcc742d8f7a46a6faa4bf1c4bd47bd2ae155bf4e3ff2d8f236bf9de436571a14d)
(br 206
(k 6 10 0x3f648c905230fd429a10e8439ab8e9429a324fc2fb98391d5897411faf439949ff8a10d14864bf8b287afe6a2a8f5cc2b09a7f923e286a315)
(k 8 13 0xe213733ff291c5b58a14b741b0281d4f50a4ffc0097c87d436ffc2e601d9e53159c48d7c1b0fec72e2b38a1814bfb188602cd8a48f243de290cc55b0460b9210c1d422971192232682c88648f8a18be1e4994f53fa99c50ca456ff6c4116d92520070173648291843a14d0e20f7430771409b24135ba316f14fe43896ca4010750edd589b4107a3e250eda187b46778e3b60e3de7f34607e5be48207e47c41f9350f70ae5671db43291565)))))
(br 96
(k 7 12 0x36eb8da03d1bff8218ad08155cc7d6041f5530083881436c83f63bef45d0fda1bfff081d6810c54a371e12047e840ee3fa86fe03fa86a60bb47de2bb9a7f0818f998a0f901c0489086e20e3843fc7f465010e3433356043aba1019f68c541f11025b730550dff432cde7a8e88ef4593dc58a0a93d444593dc5b40184c3aae1c2a7d2154063f7120fdb5e045481714329)
(k 8 13 0x8626ae1fd02e2205c55cb69e17c89fadf3b2844f035d08a86a37f1949f022a521941c2781b7c0200ae75a5183ea869e0eba018e20e21a8c9e3628d3ca11c41c17df081ed80700b9886320ee0773e16c81d68fabf88f05218da3995606875a0731f5ad14a18b6138287636328fad1a7c0b186a07d545f4791a805435694604a4650aa02a20e0863ea6cbced9b243ad0f2071f55103230761fb005941c0577f3997916c040cd145b741dfc07a1573430a6865e265ad006077f30525e3ae1ec1d95441d8181c14a195a2973574f811d)))))
(br 171
(br 96
(br 184
(br 194
(k 8 13 0x15c4c1a13c4d7cc0f93fb13e9c43c7f83e5163fe0e35ea192987c8fe14cfc2f30c93888c10313a481929bfd6b7c89f132aa7e1839ab47fc3b2f36f914c49a31d87c8aa9fde2b8343f7068fc88fb2f321c7e41b1feab1f85703068333e4e3e20aa5f4d1b01b237117d2c3497872fc4ca788fd8332fcd5fc462e77f01a55a7779da9873630061f6739b1d6e227ccb9ccbcd5f6c09919330e3b81a4e5604c87ed21e646aa604e8c7a06d38560f1f9030fb034be960ae272f3a377a9c648b970f7)
(br 206
(k 7 12 0x7a995c24a697c975500fba3130070e574f0fb8961be665f6dad8c09c48929a09a065750a7b590e26a9aa8f69c9f17984b031ff0be5563532307e3217c7a961981032d63d4f87db247c409e1bbc130fb037cca987d82749c903e4be97b6062a61f618e4992963ee0c8621f6c91f10d)
(br 200
(k 7 12 0x135241e06df1ff001a4a683d3dac27b5898a11f89cbcd5624957be7ee07b9429ed61383f494d15c3c07a1f64aeab8903a707dc130f90d0de361bc9c346f530949603ddac6b0d27032301d8ffdb81aac6f27062961901fba9f7973f1f1)
(k 8 12 0x53a7f78fa0f9db0354f160cb44e2971f129ca229d443dc01a884f8987bcb8f88a3de2b8c653c3a98aee603f20a2f329d3435c4a731cbed8798710d28887a707b8378d38fcbaf6e5c0187984b3f1e80d0f700f6edcec0321f057a13cfa48551e8654dbe2c01919921ee1907e311db1a98018d8264e4618a2c99134b0d0f913e0d271ea84d11d9f87e0f27c7e4e2689a3ea1d8ffaf40edc00a1fba7e623c8ae0d276f1f10267d63142d655049d7b703a74fc3))))
(br 196
(k 8 14 0x1868fb9439e67800cfdd6d5db202c0e1f6c29c7f24f92f8db9a2220780c2cbc427019d8f8948068ff8fb8fa3e206a8406018177d1d490037d1f16fc307e47d6b08d7eb7943e9fc8921343edff51607f90b24a68182481a6d0e1d3813c36d934c36dafe9cdde529e0b7de3e2068fb9fdc6b53bbc0d1f727cb63e2be23993403dc3e3024f6e09e7c451f43d5c44650faae9a09c7c6dc5f111d1295082ba1f5c14268febf8182b268184d06c44143c5533c353e3bd9e73295727490192729e1e2c77508031fd574d6f0f3)
(br 200
(br 220
(k 7 12 0x4e920ae1e3e6490b035080f32db8062709d3d52401836240327af007be2d97c1a570f0b290d61e1300f31dd1b21e16113f5083647dd3c42c0dd78ae270d8ae1e163e6036dea1676060ae1fb253361f81e0303c07ae65b70fa1e508fd4c444382807c2921e60444d0ec4d13a4eb8189b434e08a84e12681b181f94f1294f)
(k 8 14 0x58a5360887986f018ff87f94358fc29c39b24e2b77117aed9030508a2d93916060f7952c7fd3e09e7e50ea7c203cd2e223e9ea9f24d83b1124f28d6089369c529e4580b4d970fd4203fe9a1607360a43c7a9e08a844d3d3780f95bd424b7984f148447c24a7829361884e929fc2e604e929f160ac4eee4d81eca7a87d81ff29c5816db4f90924f2e3780c921249c444fb9bcd6c03974d1bc274914f1223038b0f308c3789a06c69f226807d618cb893167f3ca0a5cc5089207d60c403490fbab0d67f32e9a1340e2d3dfce513d361e4593cf5420a7b7368b2909a1e6e56f65))
(k 7 11 0x16069e07e517b60227e7da7ef0cbb614c24bfe1d3c595e272491608a99f80fbd3c5f29e2c139ff794e17e7dc03ef11fe3780d3e76c6f9f78b0d4b0f903e20f74f51340337cfb83e21e9244d033f9c37f1f426ab9f81f10b03ef97bd))))
(br 86
(br 117
(k 6 10 0x942b7709686514d02650cbe5e43c3d07a963fe9a3609a0ac9a3febd0f9434b0d035a58c47e7f34651e50433f365de24560296fbe10cfcf3321e2d80c975ea8ca39e218a36b97634d57)
(k 8 13 0x158362bf0a6821bc808669a087148ea1b120a9aeede086c7320598c6c90ca4c7130e2b0171b2500918079a18fea2004be47fd823b4a402c388651eda74f793756e17c80857c1053f4d030768085276a890cceccec4d09a320225ced293ff1dadde700227e8d97983646f5cca9bda5287665f2051b3d764858440d25c8651574d050f03b8ffa1ec8171921e6439f332686801268224d1315b668c3989811179f3ff0553b8ffec84f2f35700f71b970ccfa19489e009de8c6b43066d6ae0ee3fe87b2c60ac2e1a0e61a7fee20030d0ba88d8798711b2b41eeba4f86a194651e52327))
(br 91
(br 159
(k 7 12 0x4db6c2fd68bf361ce7cdb5f0a66a1f1380c34a4ffc4da2d4c1f37b28de2f81d6d18820fc90459b9c7e43dca4030e8de031b1ce82088139f2a97efca54c138561e03057694c1af3966de031b0ddb0aa895315403135d036a62b0192c36b50c5f2e8175f2aa98a6598449c345314c74bd43ceb83ff6e0b0351)
(br 117
(k 6 7 0x650063fe01a9a180f29b780d4414cf43e7c890c4a3ca3796c05a69e80d4c6528af431430d4b)
(br 103
(k 7 10 0x102878520d821df9f829887a0d144a42d4c050a428df851a72f1ad5313c76de90e294f3fb7030528202806a582a98063677db05f1f106d18aa06d38050d4b3b865873d43ad10e0a7901406361e595dc7f37e8a4030b53516f)
(k 8 12 0x1e2b434113682a33f96526c1e64390f320f15a1ed85615f0946cac90975e1592cc50eb41a8d80af2770f542222986cc40edde1dbd446507f1632a2ef5471e9b0de038f510b0a61b22c8b714d9fcb282d8df7a781b2cc23ce1e2bc07de5980e2c035f873ff07e41dcecbcc3dc82258630e0890f7ea7b614ebc3f63114d322e8647c4eeb49f4f00cb303f312070e27155b21e368643974271fb04eff7e0650cec532ed78a66209c142777298890e0f878130cec938d80f7b30f807fb040f1b2f1b3030b5129))))
(k 8 13 0x138518f0b05c6c3c5621ca616e6ce27f2ca0b6cbde9e0780357f7806538b873ff14c27191587b0e09c641e3686298ee27191be1c0f1b0ac0f7ad0b512900a4e1de661c1ec6044baa6c114cf43108adc6c2aa984e145045f52b1a9ec80fc454cb703a787054d26c06a0ed9360e73e5f530ac34a4ffc530bede0581d681ecb4607e4820fc87b948138ac15da1a16eaae2031b01e3f6088da9ed85f2aa99922b0dad4314c557d017535f02e1ee3fa9aa8a62b0d2905f3175cd54af0d27035123))))
(br 101
(k 7 12 0x359c20e3263c29b263c1c2da9a6c380d09c3cc862e877287782fb61e6037bcbe527fe1381bc206b3b68034943712300510d7b8832a55b1c4712dd385b291916c5b0d0b908afeb24a77314e16518d632179e283447bd6ca43e7c0360aba9a0847e29c15356c4d0fc86f44421036ba9a3181fd3ada6db856070376e054d0b030ce0090de829115baf874f)
(br 159
(k 7 11 0x207534051ca923f5c1274b15e53011c44b388e3c316298881e64b0b892e2864e66038805953f473e1af1f017c538cf838e0bfcaf8e853334f9349c1c47d9341c53270430527170041b41e6f716432693f68574d0e6bee4d071d03)
(br 163
(k 7 14 0x22ee4e18b4e28dacb6c6ee020ee3a8a18dbc0d431127e49112703a4e37a28bf2034f321dc068a2b9387203220de1c40316efaf06bb95c29898041a29c5cf8260d0f41ae6068a603138b1de10041c403c35e09b7bb80f345a89025300d1896079a980714759400ce34eae00c3a77a71303a77130d4307)
(k 7 11 0x72256c03b68130743712440d1300fc2e614ccd122204c349129430a60e0981a6ab837d36f4e43169ef44d33c4371070d7702fd3de9c808bd2f316c1b12088061608a48061100bf8220a9a5e838e891453241c111dc9cde0dae23fa0609382223a9aae962283902a9a688a4d5b87))))))))))
(br 151
(br 173
(br 190
(br 160
(k 7 11 0x8af2de2081a39ab949882b8798ae52226f2f10740f6ccbc42c1c83809c320af8853b60a9543dcc47f17e82afaab0d42dbeb45715c00c98550fdd02e553f96f1b134150f03cc07b6cc188555c13402aa03869fc84d150047fe246c74a9032550131094901f0ba828a23a26e874121f07dba0bb3ad1daf200d982524072683202456f95)
(br 164
(k 8 12 0x114a80e6f2106d24ed4f031094f87037c583bd8244c84c3868954511499098733ab856ab94eec0fddbd8110f576ec89574508aba02c620ea60256866a9b322c39c84d1b2281bdf1bc64c04ce87190241d1532a351f1beae1a8d878de0897e8327a4aefa28fe990c77c247ec036547c57068e85986e2c343e249325424193d076dc18b5a24539e83a0f6b0b2241145951b0109a2103dcfc2c208fd3c0f71094888fe1e8fd3cef21315315)
(br 188
(k 7 10 0xfe2c7412449240f04936023ee048e87fb60494e038ff80caaa80db9824343787ca5464fcc891f9887994916e7e3f302407db8878f999b3491f701af632dad9c4c8967e92891ff1d01e090b01e6f6673f166163f4b00e33949767e2313b60491404914fd445339d2ccb34d07f4228a3fe1f9557)
(br 184
(k 8 12 0x3482095a75f9448092a8aaa08aba53439c83a090d0127e22a9c3f4a88a083f450fc1c22ca8fe9eb41faed879aabd8db4104573db0f30550fb32247c1204c381189452fd03cca94b01f91ff39879a29f90e07eeb4208fd88a2caab88a1f4c499490912427a4e1854ca87b81bb6525b83efbb5b166d8929514cfc249fc0e187e1fc0d6aa8de3f07e620fbb7d68366d8fda0406c343e24841d004242fd06cc95b02921e636cfc4f310fa7e624df47e9e22024fc6f8ff93e045f024bf66524518e5243e2088dee1f1dd81954115)
(k 7 11 0x439c8343d84249bb1d0311ddf13c143c33888f92a2781e3a6212358d6fa4b438336b1eb3a6810624453c089fa24852a8aae0170f1f30fcc45242950defe1fd687e923e9ba7e0681a1f12421e61de8b1ffdf03fed6fa24d3a160ff85339ef114122cc36b3d4f15)))))
(br 155
(br 188
(k 6 10 0x6413db613050f0ce1e9a12535260fcdacce198987d9829111fa55155c1166e9e3fe390e4ce148fc4c26844e5055c08bc8fc2488849117916e227f76254920ccfefc441c1ff4d0d1d)
(k 8 12 0xae1e00f0511531d0064c1c87fe2cce9a0462c571f70757cc15c3aca22828a00aceae0ce14efc4888c54c5d815340200c98df0fe9be670982ab879f844a08a83432124cbd756b38ad650fc33878a9ed4d494f5da0abd983d498a893890a314898fe9faba28414f14c4c721508a3f13051a79f88a0ab82092446ec0e37e2433bb03bc889df2fc1c2486e5b99df88dd9f811414d0d1d43))
(br 120
(br 184
(k 8 11 0x4d21087009fed87e7e62e0e80a1e10809b84d6506a07008f935fc0109b7e46f20042a0a0adf9fd681d1f41402c48d9120f1bb008df89071f03c4570d83f3d1a789056a534291323e65f94a7806df97b8a4fcc7b43909f8882fab8e41a3e22b8ffc1d110bf454a4074ede44d7f076f226ee82f50926805fdbeeb419c14027e10429d7154d01489811ec0f50fbf1d4f3741ea7f0de3dd74d2131)
(br 164
(k 7 11 0x7010121a32458847e67a20b380493403b6fe0d402fe03fd347e175a0d4550e6b83fc045c4d1f87e3f311a919cefb53bd7c7fe2b43ec41ef15312906afe01c7c894d108671b87d9f858010f12241c0f98a625340143904d43387d90fde7e2236dfc1f91059c3ec41ef314f)
(k 8 13 0x1fe0057c9d150b05c44a49d274224e989480f805947e1621cfd120049aca1fe2231419b0035a03eca8302210429a4481c7c7e16008873f1707fde290ca3e820f8551b0380e1c48886b90f784f33fa6ce98a7829653440ff0b03fc17ef1103e41b0d0a98908010f10384222596040e3e3500117ab2c088145eb80e17a80605947c0f9b29fd340f99269ea1f63f989a3e73a7e1602c241ea00c98fe9a621355c3a1b01c7ef62247cdf0f083be3d4d1500e3e4d0e8088a7d1831db0c41102cc6d504191343509af98124d0d01131b52a4e47a822a56823123101293ff)))
(br 183
(k 8 13 0x1eec35c48df890d0f7b46c154bd4298b0ff01075076d124ccdf1b87266020d9a832838d80e023e1943ccdf4300feb2d9bf98fd2a1ea1e654df2101456f00e891b01c041f997ceec33013500e02004cc4c6b2a8d81b9500414888fcc6e277c950532a3f606ca3d795013d45af00f43f66767762a0cd127db31b228074500894c5a287e4452a9e81d7cc064c009e8aa2f5035f40d07cf45417dc3fcf4043c4953e99c020e3e9b8df810082a01af0df0ff01954509)
(br 197
(k 8 13 0x21879188606c08df1ff0687a81a0e3a00d409c838f81a4fd2d41afa17efe61a0e3b76f601e60b6a0d01fb51f907ea6ec540681a866d0a80fd43d5cc3d56cc551f2240ff8343d43c0e07d430d817903cc0d431f1d1b0996f579ac380a43e25549300e813301cb30f59339bb0aa361fb5c311f92abf11410f506541b5811d0ce1d1427852aa360443fb54387a9be1a8221e34e0f02281954524caf050e8925a88aac48da08078bcbfc849795fb06f95450f504f158b4381e257c483c141ab6ad5546f5c03c992ade43d980e6f1f0ff01)
(br 204
(br 99
(k 7 11 0x495b86d6b2f8d8451112439e55140589111b0ea921fb08cede5041269c7a03c4250e3f2f203d7e4b3331b9143d4493783d153f90cc1d890f516540f321db48c6f5c2287a81145b50493722bc81c24af8700f3653309e266e1b48d7c37d144cf46c7f4951186cba045143f6a871032a0523ded810b090ff)
(k 8 13 0x951d45110228feca848454d1d7903e868d8e81b8350cda364603cc8c451dca81e2490b090860e63a920b4f41338467d0f35717c7a548775a860987fc49996d87b300ef60da4f7f5572f5112371ff2255c4aa1868d82a1b439a8448d8ea6821a4a547d495bb15d3ecc02aed5c03dd80e3af603cd520a4d0ae663d54dd8a8f83d152255c32d7c3820ab89e29448db281b73998defc75140148db5523e9b89e6daf01f5491ed3d66da1621886760e6feda136a48a37431fd950981))
(br 99
(k 7 13 0x90f5027a2ca88caa8222af888114eaa4682da4981f94155891b074aa3d01e62370aa2ad98f655143d4377682a3a08c3d120a07990c21c5a080b416d551bd70daaa3d026550f0127a8a1ea224daaa1b554240987070267a3713c0f33ff218926f02d047adaaa363fa1b5bd403b687c3ccaa2b785a9ca2c9836aa80a9b6a1e03c40ebe3d03d816d55090ff)
(k 8 12 0x5048a909750891b1d014243d13dec892f51f0749555254f515950408a723a09410451d04a087983a1e84914a4ffc0f44c870487c8521b3601e45d7448981d890f907c121a1e60f8fd4152b9e83e090d4fa31341fd76a287c08312aa361e07a240e450d80e0dc487ea8aae3a054263dc102862aa1216636050f00ef6254058979268d8e8a9151f0c424350c4387c8121d03c120a261161ce41143d4453f8383a365ee3d03ff5a0f90ff01ff1f9038f6b4098dc5af98072cc12364626ca81d1b29c242d0554038e82401c14261c268e80f305091b0d6d))))))))
(br 164
(br 181
(k 8 13 0x452bc059fa98082a0aa982a457100848071f0486801af15254dd8a8047ca90902f3433d10d17be0020ede0cbbc390ac5d799a294854dd81c7c4b452440401298a72ede612804a93f59866a90667aa9bb27c1c023e00a7d141b87f52161316ce128f61a129b86e0465f049f074505fbfc590c1facb8340e227e03a2a58e829d39a91419298381201299e837ca47a2aa75208421568a43d4f0b19e2939110738a0a80472524f315303fa7eadf00edf3f50d1d4b4d)
(br 171
(br 185
(k 8 13 0x7c4d7112e0f9355306a4d0f9010210f00848020f4d0242684b886aa60486a0f12ff2546abf2034e1f98a60f4dc30ff0d41e0fc166a020a7d2010b10811e91a8d8f8b810c7cbe4a401f69eb509290b0a52ec324c939ff9d0fd0c84078080fb292d65c86a69a62048111b07e72e163e16e9b66e2599585a85a6814c5859fa9d480f084954d71ed08412088d95822670a48621cea2c84cf0447e527e63f621c321fe398525e64396e5e72a36028a0083c22c7ec02de8a2547f411ed25d5d0e26836ed0f0d01a1f2970eb273a33661083f345da8fd8ac17035c45619ed1f374458baf33)
(k 8 13 0x14e7cbe4395d2601ff1f91b2bcb83f2333e8a14dfe4086bd4d7ec1fc125c01930529f5e1f1b24c2257efb4034e4f8fc83fdd92e42de1dc104faf25dbe7d26368a2e15eb54e034bfc8b970bf4a45c3e8d92eae3e89ae21a076d41a27e240d0fcbe8d8b8798336097e89a06efab8188fd4c369c531c57c1afa86036be4babbe853be8d83f1153174f0f04d059885f670688a082997c8534f0b3101a3e225227c058f83c340f048fdcb8bb268882d4cfea44d4b89a520521d179310452be9e1c8413f5f1525fa1323666fa2086624a0bea6866a93f0d434b))
(k 8 12 0x1660f934af013d2cc7a3747c5c1c0bcdb5ace601fed603220967df44892922022e6a59a5802499facc1b1ccf47c3f17cf4fa126e1ea4c4bee9facc21005fc974f36f06c7a038259d3d2b01fe1faff5e0d87ea0e3d3141f21e94d780326228a135cc070b74d7113a42ad970f7d153660987067521d048733706c23523e598ac06d987c0d4d7113a9b2e1ece0a47e41fefc1d651098ce8274f5cd22432e0f4c497b719a623e3301eb2e7e658fcfa891167450f3)))
(br 161
(br 178
(br 104
(k 5 7 0x1f0d03441c51d0083a2e2568c640e8880bc54109d4f0ba353)
(br 185
(k 5 8 0xc857510332236eece908bb0d90ce63e090d03e0957068951302435b4954367)
(br 203
(k 7 10 0x3a5044a46b306cae1902ff1b67231f22865310e2f2814a85621b898918767917e042b38988585621b881e2c107a83e56621b8e890848b35707cac0ac6c650dc097a842810acc43c42407a97a80b9c57e9c3c49457451d)
(k 8 12 0x3a430ce171d4514e420f802124617c7dca7251d07c7b090d02ba8d39085117c3262124617c2e3ee29c5c94741b06d5366548f81b3105848697b87885f091983109006cc8c455380b79194c445112ff017a72522ee8142bafb85f2502236034f023a0e6b3048586818aa97c245512806cc8c10fac289880d88a8c0b9aa8e6be3a5992a4ae5c08465503d4bf4042f90cc4433a889581d1113cc54d9cbd40170f5316047445144fb3e741))))
(br 177
(br 188
(k 6 9 0x462950c1eae21e9581d2497b8f47f6e07f81f95f70921e6f1ff230446f191bdc43d2b67350567a3a4363e1a1e8e90d8f86805008786d059c0083fd23f24622a9403fe178fd11410f51d73)
(br 184
(k 8 12 0x1b22b783a0693c7e67e00895bc5c1f0ae744ec583e69c733f33d18a0f9a71be74732313adbe75b80f522805bdcc743cc01048563a29c741de73f1e8364505c324a0649405beb47114f4a4519a1e1f735f30461deb0b8113f311a88a71190c5eb83fea708bd7ce0edb87e60f9181ea3ae63fa275c419ad0fccf42f3538d45c940ac3d47e1e07a894563a0de36e63e127b42434bdc7314f9c5986ae23fe6707e53ae6460053dc563f1be0473179889f98921104a9211e711402035ec319d0f5731d41)
(k 7 13 0x482e22805cc9e3a208de0d19ae63a004e61e2008741292461e6048093d2b07a121e9bd17b402f749110f50f008e9009e8f83d1137a2b98224119a17bb3c0444f4920a7ae026f16f353f3510347a413bc6f9d1cc344f928eb2ff0139918116040282e63a1e60041fe00929a9cc00d7924016f094feb403e444ac3f13e8a07c8fc0902af0173413f3c5)))
(k 8 12 0x3a3e99c248a075cc0c91820c0e59c4769415827436dc3d43ecc7337856223e03d43fa3490967146cb0fb8de1fe08a0b3a287984aa288b3d019f112805a98087faf0ff1bc2fd1ed792d6856a79928043e888013daf205bc7c4f83d9f0ffaf37a28fa12378de363787fd9a887e112488ade069f4451798b967225ee2cdbeb50c04914bcc8b0d1158204d28fdac6faf707c0f51ea2b995e1664a9e6de11356d3f3)))
(k 8 11 0x24998881e21e444cc3419cb81105044cc341c74330ea28ce6f1c54c3f51d4d0020bf1fd7f05d6a9a68db660e4f43d6d378111fd00c9a29f988a05c3fc534d03fa3995453d0f40cc7b66ae53410be82529e074019324c7a8a1c8f5353e8c6f878df0099c9882adb324c7a8a035bc7a1e97c1a5207be87a5686c580d7d0013f9300abe0d0f490897d0d2fb7a0a682256631252684179337d0d1d4315))))
(br 165
(br 161
(br 127
(k 8 13 0x4da887e6da20a787e633a7848586d5103f399274349b381024a184943eb092867a019257c54743d24b3ef9be0745119d3c9cec4893878829820f50461ea3a06c3d499052749009c74160a7eece0a8788c5673d1f228881209b1b0f50f228243ece049180a99cbd414120f454ce3e3a620249b07987f80f3218487c343c400dbfd868782938273b0fea6425240f03c47cf40a817ac4609c9b0beb119d807a8996f23d24525922eb03cc34547f43277c547582b220a75a443d49c3c151f0321)
(br 155
(br 107
(k 6 9 0xb70dbd6c6089f9874079e976de244fccc63fa3387e67a62b787f80e88f28eb4363416507e72200ccc641d31f5ca80f3d315bc6f1fd0110f3d3787f922eb0321)
(br 115
(k 7 10 0x5d83f36d218939a05524064221892da10cda92ce07e6c6da1f9a18670f48a7a088d986d21dd886c62b482866d629185ddbf58e89ecef23684f05671b4674f0743f30524a1a084f0143bca22150d13c86c5033f)
(k 7 12 0x43e71b44143b70344941790ceeb0506d0150edfac34fc74490135f5fb0a2431f12ae8f84e6059cc3e221b241ebce568863e36fd6420633adc1e99d440c7322292da08f0d0f5126edac0f5671ce39d3c7e676220479c3399494143b30dd1fd210423fa1eacd16fc221bb01105a0a7808a0b1b6821df03f36b338687e68222860a7e00a160f53f265e45ba4ef8be1521030f)))
(br 159
(k 7 11 0x4c031d5f2a81f5fb03cc32be6064ff86942b466cc3e649fb3832552546217d93d7d210a04536498f0cd92a03cd4d923b4a47902319b0c4bd4b549324fd9c243ca49bc430321e7466d3f1e5023ca4859c0b3af9a7e8cbb300f3ed6f79d703f024a9543f9bc929868079a6eec3f020927e79430466f24a6821087e790f1006a45cc3cc86ec1cc143cceb1e4912173e9550327)
(br 119
(br 187
(k 7 13 0x795997a8f4de5f84e1e6924d88286a909b1d73b28f4debfa079966869302022213d16b02de3e136167a1208ba45188828430541043bb1503d5d2811d0bf41434fd4c20525b43ca4af8fcc6f2749d3f751a4a1b88c55187f886a35f30921fe5fe1b54651ab50d7ce046409b41116510a28625aa48497608829763693c142a02cda080c76c166c02a1805419b150d3fc9)
(k 8 11 0xfcc632ccfcc3fc6f9f981f90ef8cf8466d987c6d7cc1be0f52f1eb63264fcd1409eea5bb631f9af985da4d98840c9c49018866480d45d66487a1fe3aeec16df039d21083360f30063ca4ddb7c4c89dc4850c3419665e4a0a78fc833d607e83361bf92829ebe00d8f532d93d7760187fcfbe8203fb760ceff5827c90d6b436303dc9510350c14ead0d6b0f3123f64a0a1f58cb51eb8c938a186808a1a6c9f9282109e449df035f1d15))
(br 115
(k 7 12 0x64cebea7823e4cc03210cd243cc350c1f9987d9c0343c47c2401b12456b137769d049bb8922b188a1f9e62475050c38a18660fe2417259fac00e658c0be6c69d43bb33079813eef24cd9e440fc48de3f3303f122499849339f1d70a315079909d6c63f30319)
(k 7 11 0xc901806424883200d050fad8c9b0894143eb1d1964320c086592ce249e4cb07e8c4ca4a1c08264ca49c21e2623c83fa9910cce327110d3667c9311b0ce9e11f282be23e50434cf36162f9f41a3c94d02031ff587e31306047c2f8928702218f2be07323a1f8061e226f2410dc43c427d63fa09b0de10f11f0a2260f110dc443c9992109))))))
(br 155
(br 121
(br 103
(br 90
(k 7 11 0x2197150d72e3203fed6521259716aef435d5c780db58835ac653af47131052e26b1ffab6d3ad5622ad9d61e8a6ac0a47feadb5469d71053d61e93a52b78a29544be630e149a5245156d053ca7068523d568f886d1cca6adc42956a3f143f2fb24eb06b1a0833054c80e3626484334ca4cb87e28c832e92296fb0cbce3f1fd6b1464129d5a322a46722ad9d15d943)
(br 94
(k 7 12 0x32a643e2a31ee884fb76b582bb21d2f51577a4f0cd0f9c76874fdc0d8ed1a486d1d070866d10cda9e3a20828627d18a8747cc21a084f150ed19b52473cc924a9368828b2a1d05d0da0a28a9497889113b463f76de50bf0f99f89f6938a6bab17e297047ccfc6d19a4a18ebdf01a866d6b6305)
(k 7 10 0xc5275b774fc5d76bc80feaea65143740d747e3e64203fce907f8fe90847e0829fb78661b4fccc55283ac69e7e278063fed791320e13c0c7cc1fd0ff28db4842c1c2063e63647cca30ff0f3041fe5f999210050df0bb666cc2783a0543890dd059933336a4274bc4fdcdda36d3f490715d0debf2423fa4cbb8163a18a6d1968c87946b38d586f651bc7e19a4eea18156b630531)))
(br 107
(k 7 13 0xb71d3183b210a4c622330df0321006365236a5d8edd3efac04e24442dd3ec7f409a7df490804e7f42b6e3fa276dd3ecce442dc8409889f98fe9ce48807ba00f753eedccc64110cecc33210b6520db7552c76e1e18c44630da227e67e5b8186655c381363a924556b653320f211eb1fb046dcab25dd6c69fe0dac62625cfcc644b8e98faf743f39107)
(k 8 12 0x33910df05a7d908b7333f3bf58432305f3343293b8465593c2782a860a1a667f327489fae13311292ee132da923366411b733b30460689748cde408a7a3c01567322231dbb682305a904fb71fd0e8460981b0ed99905333f2701b44f84e1330540b4fb0549f7bbbe087c2260a420607aadcb7cd01890868fcd0c01753be829e0a7e04c1418a19b42ddbf081931b5f687a80ae75b998069eece6d98781d0143b2e11fd63a1889a7e86d3f3d93f01a1323f9c9109cc9f986d55a3fac7447ef912319707f843265b44d3f58ddc48ec8da33130e1215be19bfba36050307)))
(br 126
(k 8 11 0x11e7e03febddc36b1aad1e060e015d2da55ba42a66108cc14998891ea20cd3cced0288b6d980a1ff1b41490724cd3de46d19e44150da26c71213cce64991247eb12331977270dac65b0523b110c6ee0a53d6e27ac07aad8b6423b93ab67e60557ecce4408bb81ea0603d40ccc6477018c63fa046accc1c0a8c933ab29006320198aef227e7328a1982249512adb422d58fdbc125b58ce924bb80ac7aa78ab3f519c367f4248ace99814ded5922294f5b271151e1eb680d03c40a49ab6d111d11f0e0cc882127de2d5821bd037027f248868c22c0885445436b189f671ab05034d)
(br 166
(br 86
(k 8 12 0x1399813431ccbb39c5ad00bbb748ace5b48403fc0d320166436854bc48fd053f70f2100a4e1d114d0ac3a1b33a4f5ad03fe13396d2704e4dad6f7703c1c939980bbb073764e0fa909c3e83534742ec264e1ac26c61e0b320353406005039d1327396d3f04115330669c67a90d62b5a4c82b10276ef5b1226844cc39d04447706c33bb5f4da9431341e1383c0f4d2f109c566b922ab4f57799134110d7891377271440d9d2b396db3)
(br 96
(k 7 11 0x60e445132905ce819a76781c8cd39483d1f1045153d6b09e189ae5037a6af89c8163e2335aa24881d9bc4e470c03c470c13abe64cc8a52409024d0ca3fa5d1f51347cc76df5a860fc060e888f98fede2ac3386a7229484d6505d6e280782cecfc065797883f005133f112757cc83f272ac0c4d19e7e4e22af396d)
(k 7 11 0x57025ea0f101b6d99be278791f8a1aeac0f04e6472c6da7e2cdcaa21fcff141ccb3ad4fd8f09a0f33c7b1a1b780bdd0cfd4c10cfea49cc662be891e50513f52707a782a4fc3c4ec686825981f323901f3273c31341f4e079dc275cd0ecea4a4b309c17bb1879f8910993cc82b2681c74cf27396d11)))
(br 171
(br 96
(k 8 13 0x7a4f0f405819120185a68924f2e013774ccbb98ab0c65dad344ecbecf284e2681802c0fad35c53e8c09c9a03c37d0063e26bad0a53d441149bdf563fb0c27ef09a063d9d9705fdb0a7bdc53ef4a70f4138f8c897b80cc9c063e32207c674f40d0c65d8f0c1387eb949e4ecb8de269884e033fd4b8f8d181a3b8a60f4d3103c1f909939986bdb81a2948061343e25560353a0792098bf419a49bdac01e9919a4b584f6c3e21a04c3e2ba0d0327ad43)
(k 7 11 0x318acdeee0141101664cecc3c7915252165db1976660606b437754b189dbb3c89e2467452867e04db332359221b76ee664e0cd0cde01a9d050825fa0d25ca3436bbb33270fc768829f67e660628c5e36e1b05f414f00d9d6b43050f4d3945198ab65c07935053c3103cfc1f98a68ebbb078ad6b4d63431d))
(k 7 12 0x11330d02c53a1b881dd8e1af0cc74e103070436b195dc7f4ad08843829c47f5bc1fd389ca33a88298a98626d088e85d8282d6e3fa1b47f5c40d34218df1fd4d6f29c9a068a149458aa33698ae617e414ee1147f40d3414a286d7d075665266220cc64296d4327)))))
(br 173
(br 171
(br 119
(br 81
(k 7 11 0xbe4307e643059f89a621040d291f26843079869f88a981e64f710415f9b1f4d618a0a79d62b7ac340fcc6b44c1107f324d31414304d3f7a35683f269fba0b3e481aeb3e83cc17edd8742f87e4bf77d045197eb389a0fc9fb8997d0363e449ebc307e4207fdb329262037b4fa268fdfd426c4f5d6b5cb80b3f15e27dd0590892b74d03)
(k 7 12 0x19256b89081fbb03c48a5b81e242494d0843f77da7a0447c9a0ce3efe6890349d9242086c9792697ca4998a64de4820b3b58362425e2475243f1980f321a5c36241fe3265d1484c9112923f2249f984ef8df091e40ffdf26a49460f317dd62701fe3fa1b44a6899081803b737c10ef84cc88a6616fda8a360c80c312f9bb93))
(br 107
(k 7 11 0x3fa97190de4207f53654bf49725c6426ca884125fbbe399c4398919f247586596978125c0488312864acbf5e4b5bb832c910821a5f25029b2a398e63fa127a0643f999709a339571176bfa5df5841319919e4c99221307d323f2098423e269cb984d9537c6fa7d88636bb3b93eb03)
(br 111
(k 7 10 0x18b7dc24d3987e2ed4ce2635202863be2d606a47f4014c54d02053361a4b89286d7120e61a6b052277c3c44da0976df1f1112862607d6086a618e49feb7c21cc418c7c82869ddbf1209f4ead478587926c4a481cc8628129c2107ed93be810ff146d71e1cdf45af08fd85f39c7e8bd6041b6fe49887881f92fd25cfad600db584c141bdf31430d891f)
(br 103
(k 7 11 0x3e5fed07f4a71f2fe0b7c1f05124497129d49268104e92125dd672a9371086976f03c40a3ea45249d279202cde0aa6665b8330b5b828160dd38161fe420842ca97f28d5aa947ae96e672a014e5325d8156e6692060f8056700a4e536b336f82619b39d64124b5bb81e66f9be3a720924e1dc929a190e6b970d0264207c8654136fdb86699490389)
(k 8 14 0x29c7f4664206021bb7d04e451e0607e0a9301ddd48132941aeb19c86271f20069e2dc843f34949cbaf9bedd8d635be8c80fc14bf57ec13990261a0fd24a304d0c84bf6ee44cc12e7ebe77625c87d60997cc721f044f22b724ffac3414eb098390ca46ed0e670997e8790f12488624e49fb59981129097c3113f2ec43130ebc9ad6b0e522133f7497704376870fcc1f19a181e626524c321430d13038927)))))
(br 147
(k 7 11 0x10c131fd19221b9829180b3226524a32a462e6155ccbd4990c40b49733f5054f11427e08489a0fea283fa14834bd41fdc109431149a0997066451120a0699a69386fd1873434d8e69e3fb0213920269d439128c26a2a1b993623c3421912448111484455d739fd430fd1b4073f81fd09df035350e9cdf3852e48e49cc1c734d5f0395)
(br 163
(br 111
(k 7 13 0x4f1ff82746488350c0759922f204d0d6a3599d663e8ea7c0e58623d1f8437f1f983a987fe03e4cc49307a90ae633d181d41994907f43f2b2e0421ff0cc41157f594a5ef814fa307e407a787a9d7263f36d7103cd2e16686e6b551c483f1f3026e6b551c4d6aa4218fce65b44f21996db5e1e72c7fe163687f73439503)
(k 8 12 0x189c8802d38186a5c97166924e8392700c2eb485c5b404d0c0c36bae240391450232e25c727e6da0ee3fb5a410696e5501b866d03e1f57fad13032b65d0c1e543c8fe241d5d999760612e03adeb10b2f228a5980a060f8cb9462ec9e95d65d86b88783f3530eeda22a7eb8922eb1147c4eb7797013215bdd8dd213cadc6c0c1e4c1f2251412623128a07980b3609c157f4e703960391118a0cd841074f0e60e270f35313c9d6d07f07730f303b5))
(br 159
(k 7 10 0x6483f0773e10034d731b033791fe494c02aa84376064f260031b9b00d0dcc2066c86e6120528f9b093896b43734d00a86190668603e1e207136dc90ffc0c9e54090329a4d83cc242689d2f08950917c29079b9818d81e6023923f2da026660339528114f147aa4a4106dc0d11c96d9b27b5)
(k 7 11 0x15a26866d0ccad4336a48ee04dcc0ed419806498977950bb4977090eebb4903976660aa93123316ebf25b8d83fddb345971548a0cd146c1990aceec0e4c1764e06971c53d232604db4fcc3ad14932713b510b461bee105a39125c029f845048604815b4fcc090280a4d02427055fd81024110509a11052753154642699813be025ac092fd05c9b5670f)))))
(br 170
(br 126
(k 6 9 0x1dc7a0e134244d27a909a3fa8a1441227a918a514d3da2ad8b707fa28c8ee55144862a204fe1f0ee2bd8a243145548c3690c8c0863fa13024d8733d433f4d8703)
(br 111
(k 7 11 0x30381e8ee280f65a31540f67006fa3a018f45546040f36b140721c2a06a2f233a9c7b19c3c14031d28c54fc51b303c91818280f6050cfcc540300de40a81c08ed7823a9192ce1e0583ecc80ba9735123b307a6703ca42c9a2a16c2a2b3d07a2ab50f1d31)
(k 8 15 0x159664e0e15d48f615031543f670f0155337a6815054c415b74d0f0d6289e8aa28074fc62b7670f1580515542a79a9875f5343f03231141899b7c3c062b12489342449c0c8c560629afaa50a862649fb38782da822dba68fcc5b81938a92dc0d34198f724068a123b2061e2a00c1c0300ccc3c3a1f9f9bd8064c80776660188a2eedc0fac030a65e61fe499c89485bf48a6667a5b81a6c3853271b24e0ea90fc65dbd98789a072aaec4d87032393)))
(br 171
(br 194
(k 8 12 0x649c188493414cfdd4e9a667a268099fba6998861983fd7c43908269afb5a0607e03210b0fc034db7023de43890939d2108805ce90a687f8b35ba681fb088f909980b3f194240590a696a3e328ca863390c3dc21a0a782816074ceb6ca4d2f9310f0b7124fa24772b2d8135b199116c3bc3cd6e7c45b49cbbe8e6219cc7ec567a21934733d24c9afa068a18845bb0796e058450431714d9300b7302ed4c4241195a9)
(k 8 13 0x29c7a538f419911f103c56191221a075a0fa9b4e5480e7401e275b0190cec88120f122b69a3889a0cd26740d0c34659eaa432e5822488fdd34343d9c3cc135c406fa3acfa420f5f5369c1fdd692282ce9e084445690a68ce0492a9a7f752024a193914cc414d0063e2433a1249b3acf2203e24202c935a9a06124449d211249d214d0f126112124c7410ad81f1210349a6a2be89dbb158421e5489db531092549d214506b93b50ce544e99a49869d214d3d97))
(k 7 11 0x11484b50427ee0832e32e58798524f5bb50f6708b6a007c203fc33b791459319c67b712e8a6713b50f255264a9fa83c136244d21b513654268dd0f3217d930312e2600d252a4a998131fd4b81e606433a04295034b99ab4a6449c6403028b321910424d0305b81a6bea9c0325cce443ccb72608bd6421cc7f534455b9587))))))
(br 109
(br 159
(br 161
(br 122
(k 7 12 0x204146a4784d9c431500a62361036b123511217f8788d82808167f0133f3c521c083f36d3381e74e368fc8010287883e943fc03e3c0ec09f9e296a55064fcdb440878813f3b343dd0dd2d75e05756613f6973419d3f46d21bec082e080a00c15fc43b31b2502ae290e9c5ac0878285299cab029fa07990e9c1e4a6280202c0b6801bcae80afe2d4040f05810f73527)
(br 113
(k 6 10 0x26c864a0870202bf60431713ed5494218b9541604550b9093936a90bf3659804646d28b247e6aa361466c59b9b68a7193f3270b0da0da1908ba1b0195)
(br 104
(k 6 9 0x5364864828a911bb157081e64302c7e54bd21e0e10d0505bb50510d1889382708c08170f13e48bf0f310cec9b0b5325)
(k 8 12 0xbc2e90d888e9050d98884579a884e98126c9bc926d7c708adbdd0cc42409e285f092986a3621d48fb8362dc48366a218ca275282020beda43790a2329b002f26086c85b42c15804140f35b0a56501a93109b004bc5443cc5480b681b015f22ca5a90421e6b746220431531e1054ac52d48082208869384e054868c09c3cc44bc4211884e23364a7f62f8a39b155b41ac24c50c7dc1c2126211a9063c22b1b0d0c43a4d8454c95f412a519b0b7914a4aa901e63ecde48518a8fca950c3ecd8557c24c42a50c5429d286c5552d48084d9da99281e6014366c43a32711410f1))))
(br 173
(br 156
(k 7 10 0x188d9023d99236621e216f84be7e153122a01a246d3406d2839878888d8782a8dc4aa4de15431051b0f1042360602108fc7f016da7f1ffc5b26044087880d869499889380689cd8aa3d818362c09818261b560d8370a36aa889bb02f249a06e612ae636015f07)
(k 7 11 0x18083d988788fc0d07090070113a1813019380e037b6d00e022700c0ef746420b80c175f02e36bb0d10c0f5f5500f5f01e61e270d01d18a603432101e2078828695406cc42a98be8788361ebe122a01b6b0344e8e6c006070d731b3d80443c43724459081938be02da0346401c4c9c09ce61e21a37922a80821275980ef63f8e609ea83346a7211b034395))
(k 8 13 0x2a43ddcd540f119cd552b64096605809aafbe814989bd942fbe80d44a901a18a807670064a3f0067b07c0806fede01b020e205540ebf140185dbd5eda0683c7f0301407812f8b8065d00c072f8bc0d7a19f98738100232553f306a02be2a8785b31a900db292b7aa406c2c947301030c43c2f9f98010ff19c340ec092b2838bda81a010cea2b600827675b0aa2506c5838b80e3fa906417c069c06d7d0df5ac36d3aa8da01dfc7eb343170395)))
(br 163
(br 166
(br 164
(k 7 11 0x760225c33ba0e3f002031300189e8ee83803ff441f746484053dd1305402324afede11244818081d4c019291204d48121fe03660aa150f0514c24fc0788f9800c5fbd3cc3778634f19d9700e0a81a78c5e89085801652183e621e89082ead065b49e01d4c320281e28d15301c5bfd78076782a13899701c04218781d4c171e8c541552b04e7e2d45c1cc53d1911)
(k 7 11 0x254c0854422aa562b4ad01190671441064fed0c7c4ab00a1e2b5518a7ac10046c65cc00f16ac0320402de33321c85c00d38835e1045c453c2abe8342e0b8070d0345f0c06c0d689a180da7048e203136d630e48b1907315868e42e7a1cb3a88320f7430640300c65fc1903a4a093d81c58f))
(br 173
(br 111
(k 7 11 0x74274608444a798b8804224c4169f02da0868c078a240502db161023ff1f90b15e1fa040e169e13cc65fbc3f1b4844f368daef0b812942603ced68c1f55414b677c0a798b9f081e66722c1ee7a19ebc0f3338f4c68c07881d021601dc4b6629eca5481c4f06c09520713e072c4f03a984f319743)
(k 8 12 0x12941a1389cc80327bb12e3f9868e8381397ea18012fd06d181a14e8c860d1399026861e80e8eec02fdea7461e2a2a40485138066400643460449d3e9c2776011530515204a63a1e6e0d89c0205514328b808ca2700c044e640f4451452879a8c5280a7d384e2776004440ec08ee1d5315405941c0443cc54531d0fb50224e5a8088a01a78869700d3e9c0110c0c4eec392a8037313027761b0d0795))
(br 161
(br 117
(k 6 10 0x13c864f020105f8b93c094c196069c06eca32d847edfd28ca7b0205f046fa504a62b7f889ea98787a01298528f41a1e316b6120681106d94bd5f40d0f10c5dd213d2b)
(k 8 12 0xe71e7a4f11f163239aa80a0942cd82b0b828a73e028cb761a665a90336079a6c0f34d8996a9e27d0a0c80928019b650550a0b462202813111b0ac3e2a31bed42e2c86ce0aa9b0be10122b7d02a0a5ba116cf5941554c3c551e9581ba103cf46444550224a7e0a8363342078acf59c26c862a1206c0c9b13be9761b3d2b00c055dd082a7a1e1a0015b00d56d41929916b7469e0fc443cc02a19efe132853150c88d1cd8aa1543a721))
(k 8 13 0xf6d45ac581e0483868581e9906408cb8ada998150f25408c5da9e8e85d939f825c44867e0f1150f02f6a002ca2f560e03c440a8781dcc0a87ba1803c543dc3cc77167a13dc07d10a8681908ce33a890c7f606d183d6706848071d958f01903b3ca9561888b0f1ed3d2d8485b0d065372a294334e21838e213560465c5383c5c1e6a20798275a860a74f120902e220b0fa31521a1))))
(br 171
(br 161
(br 111
(k 7 9 0x136264087880f133988d809c3c47b035e2782f51b6517c7b6a16d934f36623a04bba0ff0f13241bef304361e262423387abe510f4cf1e5199c77d18711347ca0afcd8c69b1a9020fc4f2420d28c6261f9efa34f0b)
(k 8 13 0xda799c6487ba8cf40f46c064227b18733d1d0fd12ce260857ec7a1b19007de0f119c9e2188621878d18039903f283369f4f7619c9463032ec34649c18a043ea0a06adf7604d94866701829984d82937761a190674f0fe6c154c2c3285894f21942cc90531284446c8130464828d9884da98594b922230414fc32b243cc86de204bc481b52043653253d1d01a7e032741a7a10c3408928861a7e138aa3607de0880cbd0b04a227e1ee489908785127a6e040db304f1b0313cf4840146c74c40d06d9c1d7d0210f309c36861a1e20e8861a35146260f1213d112b))
(br 149
(br 103
(k 7 11 0x3fd18febb0d9aad40d40f3b5c30d56b4ea6a9110a206154270401d6807fa7d85242b62781d38d85aa9d69e8551e84ad6a42c771c414022d8ee1a3293cf40d1e878912609de641eadda898a2289aa6c97b5550931)
(k 8 12 0x5fb050142c0a3da0a4332988161299e24446c058d8891b05bed1b312f42d940d87f9762514616362e6093e37122206cc50c84385cc7343311e4ba7f07f80ff7f40d781b730f4811f52246d0cc58c0ff10e240ff10e26b43b5565bbd204b6a2ca14a5c0d2da5ef40f30994e9ea3c23fb74078932272e5e63bc0a1989084f4bd397a1a27a5d8c9b157bce10f44dcc972a8e21fea98b290b09))
(k 6 8 0x1122b1b0f7021971b1e8ca28220c94c941907e622a66a02e5c1a1f49c3d02c3c46c64a6421e0c8ac430c8530f706c165f353d0f8f)))
(br 183
(k 8 13 0x840446df4d49c08876be8f44494138953fdba53ad909f9878036fa6a4e058943cfce3c07f80d1b31090b30b088c46c0d988b60e61a360d92b88580998ada8848252116c26376a1f4204884ce45008310901a1e203211b0551980ee75bff748413de7dccfcc94f405928cf9b8204c44730aae65b210c426cf420304a1947e6166b66de361e06adfae0ccbd47e66aedbcbb02c243c434044fcc3c40b3f02c28a799f9b7929661fe7bc850a40886ec552ed121569f84842ab99f455a73f301032737)
(k 7 12 0x51d3a785848236ab74202dd382aada87e62d8fc249b5a8e80a533893d541f9ad82d8597a87e61a12022a60aaa298b67e028a64ade102cbd229929e8e9fb83f33d0c53d5b1d0360882a9aa899b84da3e04408d426cca121014364daf90cca620f4753e20836d08581ba189135511372b67)))))
(br 186
(br 155
(br 171
(br 81
(k 8 12 0x31f92f8033ca48fa23160741e22820e8b80ad245c198989a99496f127026b70669a92de206ba28c4ca3171e5044ed1863a31328c5c3f3134399387b1a0888c65198c5cc7940ce64fc5f4d18d2653ad938d7210cd3463490842c0e1c31eb9e40f98788cd3413079be9fa253f144710f132021c3463e642260604d8c137d2894f7a5083e67f460ff44be618c4c2fae252f71462617290773a630e5465282221f87e9fa26eb8df3f253153)
(br 74
(br 212
(k 7 10 0x8a775daf1ceee22b314c79438eea666498bf2a365206c814389cc80fc81a4877653989dd85b8446e4c1b490f6316c3709dd81b17f9cd2453250f102497759958e8649144495b31b0ef5eba0a25ee4f111e53f3)
(k 8 13 0x8b3f30eb0c0082eee7e622f2c86c65ee1148977732917c5f6308bbda7488c7467e31d081e4e899e81d16c9e24270edd81619bc87cf88fe854c9acc0400524cc9c5b146c67e21e4ca47a8a1f9813a36304ca5dc2d898ee563abe63b83c542649f8770fc4e43473a05d441ea8e1af4fcc29bb8775313032a22e228e6a377872913aa3e51dd4c74942b28d3a399498c3ec437107e410d1ce82149d18e6c30868d0d8c17c3f2a3262fa194852c33f3130860cd190849198868e7424a18921feec1e4346c63f38b03))
(br 88
(k 7 11 0x310c49426a64c5dc18a54332577af045770789fd9f47e095dcb6520082e19c3bba4938135b06f03762b07b169a3a1f982c4db71463e610e3e63fb6e1447cc2c84459368ca32a03666560dcc952334d4903)
(k 8 13 0x2997e81124a6f6817b8990445dc4107e4b61dccc62be5209b1956498fc96e9c53d596c3156afd7bcc88a7705f91fd934d07a9a3a0f4be9a360a514632726ae82945138458b26c98c8333f26abc4f0f6e08a523bb1a9e65762b0299301d596ca95f2b4f535cc2f99e87e45b132ac6e04c7cc36b74e066be61f9370c492c31247fc0ffaf99fc862ad2ff0c5264590806923ee7a48adce9563d02249412744d6ca443d385fa499ea680197e8032fd1ff8b1905fabe68b09c0fe8ffa284249031f91363a3))))
(br 166
(br 189
(k 5 8 0x218a25205c265e60f955de813030ffa14778986aacb9e56d)
(br 211
(k 6 9 0x3c569353662da28ce038b87a560893b455b137718c039fa96c089f878b83b9501e7a5b11450927a1fa849113b8ffb1aadb4744585)
(br 233
(k 6 10 0x1665b4100e22038ac95bb3b056dfe158ff8e576d9dda487a016658c4ddc5b26859a096cecac1707002a09d889243c1e96cac1fda3a57807451185)
(br 79
(k 8 12 0x18ff0c8216005f40541112540fc1504447cc070587e031f48223a21fc0c0505a54fc7cd3c421b18a2b6018333686f081a128b838c97b81a7d0260c8ba7e8669dc5c64940bbb869f83261832da260600d0dc4c44158d04ec108b85d013f0781714482267f04c15dc8501270040c2091226ee1b44c771719b34918c91314834e08266b6261a01e227eb31b40509366059fc9abd040694538ee26455b0051141042da26c70a0dc5fc3bd06e0214889242995c53bc3f2c5344079f80cec1f8ffa4c581a1f9136d19af5)
(k 5 9 0x238a04d8c17c1baace17432f70370111044854363410ef61899dec31719bd)))))
(br 173
(k 8 11 0x65b54601b6e390750ee6da00832ee0c8340ebfc0a684e43a6add1ca80e17ce8e942dc6cfea0e3a16e8a1e078500eee1396e8b0a03b9c85b7082b73245932e100c53ef1f3006be636b746022645adc42892ef1746332608332261240a821e2d8ce02518ce277607a8156e3282c23461e3a04207762487913030f850038b6d02f78bb74311429c26bfa2486f1e1211ff8b03a31937)
(br 169
(br 126
(k 6 9 0x229dcc51d09c2945874881a052024e45870a4263b1204e8d4e0133317774386817cddf141a2622c394cc80ed1a481d2f714b383b8a0a49c0645874d)
(k 8 11 0x1463994f583dbd5194e529a0343c20b3808490110914070a1e94a01ea221e2b3b4102e5ee3d03b110f15a0db8490fc4513d60c43d416110f15d18e9b852809f88400874fd66921b8528ab304c870b3a9fdb81dc503b6e3bcc89988870edb826222dc9e21a2dd3c4a4cc0e81e538a0be78a5226622950442d1898a54d87a707f461d0923f9907868264483dcca45c148728af48543d1802c844e8e74116144c4c8451ba313872921c87990786829a303fa313891d3b93))
(k 7 10 0xce1de43765da9c0726bfabb8684902a6862a68ff80e10cfd4031e8ffa686db87deb1369ce4744d0699c1ddc4345332338bd4934db71928c3b86817071d930643f1300313a321015661a09916760507e92310ac05eb11a31d37e5)))))
(br 161
(br 127
(k 8 13 0xc765b190244e21b240d541380c6427018a82a0506a7abe6124247f4310f98ec1d84878a84940b617c2325b8a8190ce806016cc0321271c4271884e93c23b0f6b6188b39121028be773616121a0be1216598310b09050451b0120bd62080aabea841b00a024e1084a4b38109d848493e80c6664004155424aab3802326a7e604504033eaa8210317024f40100aaa05fa18adcbfd54015b3b412f505ee41552da4b3882031f49cb73d151d)
(br 163
(br 111
(k 8 13 0x3c87e66d218ee04019e43b811d053e11f321af07f532100aa61ead8e98820402fb961e4bf4a35b07e41a03d47f4a907a80a644f2c7d58c7e61e46c550f50bf17cc087a97e8f281cb00d0f50f74ad8e8a26d09e8cf228c9ea1ebc2186a38b5b7f214918c0e807a47feaa318a81ea5fa0a8765e231daa6c15a301fd07a24e10301d15097ea98339dcd87a671500479031c29207a81c0b1e582a67068fcc640699e440eda9448b050135298daf0a08e13f9f8035af87bd266204c2aa1e103f9158b3b21a35b0b)
(br 99
(k 8 13 0x1463219c7e63fb2749508f4109976e8a03c43f32156ace42ad69d249c147df5c5307a9f19d1f98c8fe80c858783f30b535987e60327f7ce3f17e5259c9c3ef581e34e0f1d2508927817086b99938284e1d992cc499da28744c33e58b72482e956ca519f2cb5170b51f3a73faad9d83f3a516b4a8567050f13e4297eb38a617ed2a158c7e722821d90c518cc9b842124c2e749106c5fb4cbfb852626c601b3ba743708e819993f303)
(k 8 13 0xf54916cbb19b3005fa4b820f5e119bb0e80f50b034441107a8b96c14fc1e4cc436e03d524742a87a828190a056ecec03ccbf6ec2a550516c418101806320360499078b96c060b662480c860b603b78500732361d3b09396531056c060af2066ecbb1d1120f1101811a748803a799077ac1f985878b96c14fc9c0ead80321338fcc6407adbabc5b1d03b6e06fe0fa3d1d810749f0236a3b022e0276f0a0f7ac41131d5b0fcc64154280f5bb1d033b45)))
(br 171
(br 111
(k 8 13 0xc91a97ba8cc93f06ab607e1e0b928216065310f41f3130b24d1ce81ba3035a101858192dd18d527bcaf03fa36161e34e2667d4514ea8d6dfc21d3a7445ad85080c2fbc030f1006b6274e67a33b210922482c1404132165ef96085268f5c4ca4996c90b41324fe4c8d81f8593293923f23fa70a640d8c2fb18fb4e03ca8a0ad8147cc3d13bf9fb8324c4c91f3a7419b02140b896d923e6194c46c18e483fc95b7fa31d)
(k 8 14 0x7a3a030cb6e1e80c8401ccb199c1b1d3b0031b994887a33c23383a9900c3fe10299be80dbeb599c2e5fd204a6022480cba0b8ffccd38662480f15fd5372808b6990cc335fd537282c88054c9af123a3243fe92ce19c38a1b247624fec2ace8a60297ba8c75f4bb4e81f581fdb3928e19d0996b43630319270c65eea3324323fa324fc3f9d06d9c3a4a4e842ff231938f210858d818a6298f23cc98db18a6ce088a6ca2986c947504106cc061631f283f0b03a253f1153050f))
(br 119
(br 187
(k 8 11 0x16600494fc2c350fc4c0150c28880e805066c6a1331000e4a0b18cba732cbdc01415b51812013aa14d52421b88a381191043211504750ab76e07f361fadd1886a3196c6552daf993651ad868a35b19347364a5ee093023a852a8110fb2145c6fdcb077266c006d6941a228920209855b413b00d5b0b61a10d8d93ae5ee92156ce8411154d43242cc4921216c36cd042a88855110fb0b8eab62d808daa08944c9b0dc93f05)
(k 7 11 0xaa4a2a9380103022360ff04364a27219d03d436a52ecaa4e1a528430327630432f7993f326c0d89c056c2d9e80c8b4d8915fd0f57cd547387cc0602b6433a0123e6350f500c6d4a176064235270d06d4a0d43421908d602064ec6124fc1f858440087a966362749353f3e1))
(k 7 12 0x218e1218b630d4fcd245f33fb3eeb992249f987e6339fd8e29f7d3b2505ea0243d4bb3389492ec1f99fdc216121e202624fec850bb436b339997f5f43410c2966059f885e121bb086762df089b244b643c33a2ecfe6437f2ac2fbc5afe849b56be16305cfaa73f30103)))))
(br 149
(br 171
(br 103
(k 7 9 0x6e6536353109053d18f99086a220d75cc54ca9225529206c7f532353106a973153037462103e6436e009dc369206fe298160608ce877736314ccc0306c2c03b7ad0023fb5d2f1212086527d04cfac7aea662438aa1e02e1c0c790f991292009c4c4243328c7cc25ef5463e6220be43e72e2250cfa63d73153a705)
(k 8 12 0x16606d24160606b77e529c8b180cc4d794d9c07b8186c0b818c8032153a70211124222eea65386bb848625debc03f243260fca1948e1895db19c2250424a9f63842125438924c10add0dfc17774e070e12636020850cfc02c846c0c670164b660318f94a60a1e017475a3100389432f546761cc0b97bd01b031f306c2c9347c34e1262462518ed7098b98d81af0f7a4c7584ea5cc2ca43865d24498fc9cd2e0864e8c531e4fe0640899972640d242140d7d3a18f980bf42e8e2c77731fc7f0da484217ebf8427f40d3d7a1c48411481f90dc08fe8557f9743316309))
(br 163
(k 8 14 0x1ebc007841c0c0841ebc439080ec6072a00c876d9b0098f980d1ad805809facc19006db3651ad90ce97603d4843c77070d14a3b80c4c058e4c2d988b6b33884a902e2db36161a0680ba31325ce60684c1373432be8eb49101f746263faa44a313cb0810ba509b88790ed79408fa8843d52402bc9fc1f31bc41a2fd098fac0886bc38df87a85810b736d02638b6b981a1343316309)
(br 147
(k 8 12 0x129aaa0090231031058100b98484237c051f3092b43e69a1600b12ee53a6888ee110275c7f4d31530262ff0f5000ae9fe26bf840f502c040ee60842d340d8c14ece326a00dd3c4888d74d31355301c9a75948184a86b98481935011897722416314d0df8911189aa99122de24d52a4b8138973210303f396970435e10859240131730963bd062214d0c4d42243d4354e7729d364c8929cd6bc3b868a4c61798ee26eb330b86a2106a210be1498a34906a21a30b4da70302cc61097aa30b02c2131a4c4d389a2644c7d47087f4f404630531095b)
(k 7 13 0xb60aa02e6c60aae6360109a21552507026b9aab88e77a0241b01a70010b09315b03f2fa2d87e4041a80c041c4842c6212e6c7c202daa82d3853aa8298a68036aa0a3e6c65b002d6fc205a7bd552dc0e25d54158eb4626ace0026a035f4398dd38480319d73ad4d3ff910a735bd675500508a9a6832a5350310ba5095b2b))))
(br 173
(br 147
(br 111
(k 8 12 0x581b98098581da92a32554ee2a00dcc0182da9fa87715324060abfa5ea2041ea206a40f503e1204620ae62be043cc0b24c44240807c26482858fc99200c568c2a40c4ed4030f9a243fa9014c5cdfc7f429b244c44bb8a864898fd62416641c2925485c0abc0ca74b831b5c903d4a95f2a7840c53debc1dcd540f980f503b987989cb1f5af24839d1b26042ca9039882808a33fa06543d0b03c5c205490a705353104e260efa31f300a4efe274f12455b)
(br 113
(k 8 14 0x62444bfdb801890b0ee018902eec00c48cd35245d9347cc53a6912fe07b716e44bf80d7801150b3519202a7a86d4480bf9084d052ec890109abe07d9369c14fc4fb1120e7203a4427131369c14071c24e1b1f303619a78901210b02c75225fd3426eb8bfe070b08bd1a34ebf90db8384047cc843841c0fcf080ae8776e45bfc4d7da82681993899378477ae07aa7a93ac90b211d604430040eba3a80e9eee7b703e7c20721af001736d14e9ab60e7868637eec334da3157f95)
(br 115
(k 8 13 0x14e02009139266550098082c4bb85b130973247f414ee558915210017f070fc6b80d78265b0cb26dc1313a3e61fe88a5fc0e23121f8099fe4db80f5e198e66b27fe9cd11f89c4888280a77224040387d833017f00fdf92420cdd43302e485b050cc05fcfd26d440b240e8a4d0e67b0501ca7895501034451911405a74d5b9501f9256c140f4e01d54ee112d602325ace4bfa0b223ba5c950d1935)
(k 6 9 0x9a03fa16023f8050711770cca78901c446b8299644d1a75fcc536d40f5fd3403c4f4a7054d03889a803c496e21c081e55141dc7a037603d4ef22199916e11b50735af))))
(br 111
(k 7 12 0x793fa043c8843b810f108410f847ce0422c09e4ec3b1b40f5a31f37f032047f2f7568eecb3b07af00c03e5c48010a9f81ea41ce05320628e072db42c3bb9ad40ee2a4c9dc4f5c868c052fc8ee3fe5c4d684207e5c401cc8ff02e61e62640ddc1cfb5e72db43fa9491022a771df840b050160a651cf847e43ea180eca360b7c2e6430448288aef46e643af17f31)
(br 95
(k 7 12 0x1806036a00eec3a770e78b0b9c954064d7cc659040317399103a19826551fd0103a018b03b57f00c0980ca8031ff1994a2dd557cc2603263600c4c770d12497114115407fdcd54722e5385c34bdc0d036640180555cca917cc5ce6f409836641ff06b98ef0d396d1dc77172985fa550fe8083baf03b53f3)
(br 119
(k 6 8 0x4e6d5190885019301107a97e80876d40e81ea036a0faaa850193e112442ad75c440db30810b210301a1612eaa0d0f5113f05)
(br 107
(k 6 9 0xee0285891305fa150100626ef2200e2403217f10b1201c9893854cd380101c990a2d9f842071226019274a019cab501126824a81bb9c8549385913b)
(br 99
(k 7 12 0x3e828050149df4cc014e49c05778900600c154c54449380e14890140e669c0300a93139980732fa5989549a0bb80f13fb1fd24954301fd06f5d241444b53f349938fe0b10a9332770420a7f1dd781c4898399309341897759849331dd26853b09224dd9983c4391243fa4113890527028cbfcec0ad61465fe7609dd40bef0517390925a9dafd8ee17eafd8f9aa48589130391)
(k 7 10 0x428920b9f9cc484210bf815330e624140c2102a3a0a2162406034cd0a0b774e108037d05214660852119be8281dd976851025b4901bb8bb8b3c8fdfce53c806a0a4bb8b67e059e4ee210305891300339bb428033b7710ace0f102e858916b025333066728503bb0591)))))))
(br 163
(k 8 14 0x2a82878020045d541c7f3d0f42e019167a01e0b6a2eaa05c1ca603ab08b161583c5d6c4580f05175502516175b5fd16c0f3f70ac0380d581eb76b4e3a00a421d0f05c0c0381d58a70f5b0d007173ea2802d394e0ba9c156ed43c10d4cfd2a09a96703e85c3edb64885fbcea767e1d90803011de3b032101f677660383d4420c95206767e162287cc2287d9d83e600e2cedfc435e01e7e451f30bae7073b80b8c8380a1e7fa200e022e0f57cc82560b8c9d888093d0643c6d0309c1e03c156627a889017f210317493f3)
(k 8 12 0x3f589113f316c85145b3501ce9d6ca4d4420842c214908421271146a3607113f30f2cc4567094e6325602e08c48069c3c1f4fcdccac15a29524eba244b68a0f1915064a61e85c1a808c80e560f4054c845309b6e10ca81868eb172d4779fa8be74e6a325207d730cd39aaa59c0c87b2e021ea9829cb9ea687a00c5fac860f5cc561aa98863eb9818fc83fa907a66778baa40d7ca42fd4b38a8450132ff77948b81835049160f9930d412fe9a09526033303ec037f45293d5b87))))))
(br 95
(br 155
(br 166
(br 193
(k 7 11 0x21058c8322e6d0c523ab14451ad190ff0950d0cbb886c53f8f0657a47e2859a499a3d0f9c0350c0d6d6302e47560183be1c8886c32933066ee0081aceb4c58f1dc5c6664678a4ccaf5982690894640eb4da3b81451958f39)
(k 7 13 0x369663205c9e677192ac770a29e6771f1192f1314e5bc36c08327e161b46d910d06f9977488b8c39d368af77e73d314044bdc5e740359abc4ee788b69c8ad0bf3a64030080321853902fce99214e44407fe1ab4314f41b86ad10c5f9c48b583f4ab64cc345f317f8bcc8114cca88a33244bfcbfa3fb253977190725224912ee39c3f05c311432bc3bc34e49399116d6313))
(k 8 12 0xda13464770dbd03a0e80c8f968c2dc743407436ac006b57d56196dc34663c230c45e23a1dc343a231300f89888a884d2ac74c5944d0e8c524068e81d3d0cec88c868f9404231c314cfea118dd6a18851dc6dcdb44c19064265290a77197f31b486977f52bc23211bad09a3a0990afea365fd471197f37711eee5b845346c368d8e4c02ebe5232328da6b62af8680c89a1aff2e398361a0be721a1dc6dcc4c9d07406ff46dac6146bc3bc0b289a772ac0dfcaf5987fbb035f8f95))
(br 173
(br 200
(br 147
(k 8 12 0x920090831056514c65af1245300b284817e80f283446435610c9c2077444b9bfa18186fc08df812ed7a195eca06b7c06ff1f2a37d7cc061fc0c640cefd58775fd0db7d9c1881ead90fb4f503f61880d7b2801af11f5e06ffca084030b03d4069ea1f622c040b0315e025b81e8ce817c7d6bc3d41db462cbe023659cbe02655ce045f4581bf81884b397d3a37c5e4b68496ee493d4096501f553317f0f3b5)
(k 8 11 0x242b3da8672d49c67641fc9895731ac342449a681e6a09a5005da9772ae606385b34a4ab9848d8120e83fe4c3992ab5c92ee4c2c7364bf8180821085264d2a1cd2449950842326fe6176072a097f05c05d9352723001bf89f283a1a006fe26e132865af005fe44240ed29967129898e4108194ce21a07694720e8715f3770d7f3294460462412030d1b9305c09a2dfe448b392747320407b21cc5bfb6872088d87701b98a6038b7f0f3b57b))
(br 207
(br 147
(k 7 10 0xda0e6fe3fa01558480b8684e398ff44e06468601a4e2f8bee60646da1cc3e41eb985fa06877b2a3242408cda995e0b03114121b57d3606fea188448a3842c754d031b19c530194b945300c13961e62141a4e6f849169d036d7fb5)
(k 8 12 0xd84b3801a85e74ca190ada327e64fb236966011b49c031b950a602122a602fea00d02b6b9818dc9849e49f808879a980f336b9818d8fe02e4c0c040f31ccab036d27b5230732601da891419b0076a1e60f2210329c998665d6caa185301a187701806badb2a218865e20350c4a819ddb5cc241cf6c0901e58798120e8243d40203cdcc218b036db57f0030d430170d430ea0281805cdb64c018798736c96e0b93036db51b27400c661b8639d69ca0e882ee1a2e860044400b983786b8cc82f70d39776d3f37b))
(k 7 12 0x1c4061b20a076a03fae2176d950139604e49c405d0e54091540ed46df4398346c3887f90438b686dd873bb324e3c2de21d6cd2836aab9807560bf392132a0483fc5503931b40f306392da821fd07f8730b4c81da809184dc89cc24432cc06da07a95e0202d5ee6077b2a1b6419b1343cd4c01005fd40f336bf8489aaf0841f29b368581e66d7f03b587)))
(br 149
(k 6 9 0xbd7299c01aa958b50120a4840e540901642076abf7b0e0364d2a068268c026421b27ca00c779304c16121a67ab7b)
(br 170
(k 8 13 0x254270d0059a87af9f98c855b51542457b214424269c87717670a21a0a2a616523253f5b214c2e459d544d05c36aed40ee2ecf6a214af0487f90a4ace0b86d5d1c381a1c839510d93072da7e6068650d93a37b0e95533a8801bab780fadb9a82e556c81d7da8659306429ec8a61acf6a1f9949f0682e06ff2b46012e70205abc1fe02206bd4c298580326219b4fcc3c19c2754515565864a6578aa12154247f4058487f80c892a6c9a8b33f3251705593a7156442a896547fc5dc98867e61542f5f6a0bcab98519302ec5433f304a7fafb507f5155957d035f23)
(k 8 12 0x18a39672ac128fc6a1e6e845dd13273f31905236b3da83980891212681ca80494c885c48868177d489481daafc380bb7e281f9cfe292667314fcc641b56398498b8e886d4005964d2a0745c2b24c069ed46f3f3c55501f143170124cbb868d6016f80c6d77390973f5094e5dc8b3f2201d0f508b6da82e7e6aa05c7400e2dfc0b868a601a74302e02ca4213e771927cef2f222d4cc1d3bcc80a022e17e87217c50e42e3f577033f3ab137b)))))
(br 88
(br 200
(br 171
(br 170
(k 8 14 0x247e626eb780914989bd441be16a60609c12167e6f0fc9a870d824351d8066f0153db1bd44bc42a4fa2894849888a228079c637d097161b12d44a6bc456f6500c161560602014cc8b3581a6a989a0a5354c630fcaacbea90d8befa649f8a424c4d918df46cb181d7da8124d0fc7ec4d4b1dc4e37a68df631b84c08be372bd94371ff1bc5c044d04ddf0049a36863fe0fa36861377d8eec23170395)
(br 173
(br 111
(k 7 10 0x6c877175bca3455aca6887cc850ebc07cc0c023f07cc1f1149dc0a1ca8971f5004e21f5210e1034bce9fa487a007441e2028523647bb4574c92f92f5650f44ca98789086ca98679444b987e1f5c90f3b51123fa44cc86e05014931)
(k 8 16 0xee07f476420776578749707992a492a6244ca245c21bb29eb83fe4a886ef862c235f64823449092454c3caa1818083962c0c0400c047f6a0a086662246c0c065443828660da1c0c043377490a5ca2661d24d4249a853e73780144c3a4998436c918e51f3bb01fdd78b0a7098fec3a1b66240c849c031a80ffaf37b28876f0190a280dc483124f2a58e889053b92a49332704431079da912009890a996a3947cc84330ba263e72a03fd12023349034d))
(k 8 12 0x852a29191bc6209d69440309a363a9213914030504e4401999162c490f981b124514cc5340f4be0d0f72987214309ade31288deca018564d1d490c4759c8f4bcc27268680646117444d0052e8ade1a2de9a633a43ca066025377043760850c040f30a789214387030920581655d38f99831242060844416a69a043a71f30b63712420865c929a134203a5609006472200674090189c091386908cf280913908065a9fdb812621388879849272984e1a138259c2b0481f18107bb94a61394e1e213d63a049310f1091f89206461ba1e2120db740c01577d6064927214337)))
(br 173
(br 111
(k 7 12 0x3b81e26e0047f2a007940f11b310e200c04e33a423441e73a7e03cd6c0f3c9388d60262924610801a06b47d46db5115943887890d7848ce9223ea429216ce21e225c1e6e60684d0ebc4c5ec4782f5050098b28024216c026292014020098b283ea920090c8800cf44ccb1e952be03ca0279201310f300203af004c5b6d4011341f50100dbe77023f9587)
(br 126
(k 7 9 0x1521b030101f3210306ddc0c81808390695632061e8971ff0d0346c75352c08dcce123d7ee44dfbb03e6da1c836331e9a070e006ba0190c6c8c04c2e660b84c0c04ee320cd345b112e69103018727)
(k 8 11 0x57b29261c0b939184d8704e1a01a442700d144f95ec010e8664e0082ebb2703232101f31d908180ca5892460602450d4118640c84854927370ee44a28137345826ab1c86b9f700ca71723ca2940313730e403138b0f3017b0043a124040c21364d40e8ffa75249c8c36a48927e0284d0544db8029207ec3cc5b96e03a2da420600d129a31079a98034522402621aa040250c4805bb003a31206da0d5f419038faf87b5)))
(k 8 14 0x21c1909258dc049ec13908c806466e1e600d0f6a0904e03234b014260c8083201849018c8349c125fa04899080d662920212004840c8c0034a5b09158b7d6f61583d9d042227f3d696018fc2231231d37e504d658703af623090c40180801048ed78196d859f9788097d65370192b370031933ad8532914c8a9b570e1f8357d0e952009b849891da8092680e1c01bb8fc03065bd352c4d01703cf3f23958f)))
(br 207
(br 161
(k 8 12 0x72878929192c7e3a03ce9ce5066f47296eda7e5b90dda580d9d836661d21e76e07996c6c48aa87a8fe90958bd1536bc31614d7ec367e6728652c0f3368b50f32edb75c29879e48aa7e64602060fceec0212885bc21030b6be6031287a2a36a58ea28421b7941e6f67283cc54e5079851af05c7e8f88558e8dac6d9064fcdec0f315990b63632db40f3156300f31b1b41e61eaf60798f454745b0da761fddd21b509)
(br 155
(k 8 13 0x1dc7701dd8680627736d63046005ad1f30edb4e6ec840293874fc030c6073200b760ff0154c0ce40413a7d863e718ce6ec49298675e4a81ccbb8276f1dcdd8525453f3006772b523caa21f98a40a40d7c7e6337a0f6747e6a713a229f9928763100c8ade43861148492229dc073207e88a436e22aa5cca42f8f47718869280627490f41a2289f743d1dc34bf2200c4e1a530521ad4315)
(br 173
(br 111
(k 7 12 0xe650c0f30f43129bd07f4e2fd0a603ad1f31334f120063f4c50e845432ed43cc1dd52e7aa4583cd8601d697ea187281cc8cb03b50fcdd4083d43c477a11dc1fa543d55277af307d4a90b4a87b81b9b6bd800a18a8034a80262863e20a905012a47f50c016d730a9053ba19b66403fa63961e60c7241f924620a02076890f5a10fc423fa01036db587)
(br 171
(k 7 11 0x3b83d01e7123670d4da86653c4aa50c0c040c4840798a4c6d54c079daaf45697e892b7a743034d01407c80fd07dd3d6a18180352108194de703f6034910cc8534d35c0421015340ed4cc1b27f321fd008281f82cc8a7ce00da9981483cc860a7e2d4cc844303cc2fd4387010389270de032145)
(k 7 13 0x64e1af6138ad19938191a180245138f606da0770303927890122a1806451bc3903016d7b3f321c1dc0c9200dec0323ad08ca50c0080dec010191b693ca806d5f915fb152e71217db48c0862c7e6daf606020da02060428b4eb681c3a680600f3b7890387450193354914a4114472c3cc428cc461900a48015dc4814fc249f801d121036d27b5)))
(k 8 12 0x60186245093d8700840db556d4450480643560ee324e450041fa772a8779119033f37b0774d011dc0d271e99813520de4a090c1996f211fb01107c8a69c08908fce5d6e2409014500d2fd430864207990c343d4597c33432908a7a9b0e062a05211550195803b587086060528606022243bcc98912109882ed54c07f62484013b9323692069a2a2a5123115054bd36ee82bd20a94858895b062b70e55bd821d38f98ee6200d0e2454845b0a7490f4c56e1c3f1de6410de8583de9448ef32028973d7fbb531154d09a1))))
(br 111
(k 8 12 0x43237a715504322b74206ab6ce6e10e4401cc88fcb23ed4a923e4bf50cbd58c02d9cf4a228b2e3c5165a7794212646d0cdc54548a829ed6f555ca0f4c56e8418de9b40f336da81e60f454c4da1325fa626d910db6b4e1e25a83fcda061cc7f5320520a1cc7f5c2076a0352c70e0aaa2523f05431014abe8364a8ff87f761541602a6060089203fdf43d784218f981e61fe8f12ae6da14e0b0e64bb43f22a079d280f9b51b310f123d0e0f5538da0ff1b03630c407af48bd51f29203ccdb927e14f5a65c7a19b5f403cc6cbfc01a7033723)
(br 127
(k 5 8 0x12c72d0daa68bd4785415119b9ad7874352f423370866ebd152103)
(k 8 14 0x122a6218182f55305fa8606c61775eee0847e62b556c5bd25191dc0c9f980cc80a8e400cc80bad39193f3250327e66395064eb10c7cc43371521bb0305d9c892327e60cca821bd06692862a0602c2650cc4845407882802de072a24a1982859f9a9a6a5817b4263b54d53578b60cde8da1b5ca0b7653a6b184d639504263bb18d34540e1c5ab18429604afa373180d786e3a1b534394daa7b55fb0ab6a151b01004dc0dca8bba76086c940152a2e36031e255341f9a3d35ad0e18a7e615251b6540bf2d75a866d21bb4b0323)))))
(br 81
(br 200
(br 173
(br 111
(k 6 10 0x650db0f2a165a996be046ea4864b6a5eb56a490b3f036816581e6a672ad8da6e879e4da899009a83c234397a85b87205ec021e2ca09ba2015d0ff74649c48dbe9ea0b4931)
(br 119
(k 7 12 0x24b4d04f760642311f91809c8c840c047948c1391869f9b8a56d07983108b98231645b682e268fc62e61e646134c9135b51e034acf6a03cc7dc40a4995052e030314b5489d0c549f8d49bda264d42118a68d8681fcca480613a582f2e43ca328970b03cd2e0343cd2e5fe1fcc8890a982997ec599c044041f904454c07de6507e2223c90f3b515)
(br 115
(k 8 11 0x1f888119ac085336a5c2cfeb408cd4c901810d41180878888daef04724fed40870e03020a48c465405c091244a68151b42ad60400cc88c9a26c4ae8880acef2815dd27aae80b1587326d4fd244282b0e9206e7e1b8463e692978205f991998704349728b919a86ea987edaf3200919980561c7cd34130e5ed0e07f4023e66e998add86e331b2da0f30e5bb0beba18f9918181a131761a0798875626f639644079da89c38523652e16113f1c35e0b0310e1e6364350f2e27af28d90d9b29fe1ae501fda7d7874349158921)
(k 7 12 0x39474ee0315e226be65dc0b038708c5a85a98126244e4c96298aa1ddc24491d73587af0b53f2984636160602001211b0306d211f809b685da8194e1c08c364c088dcaa5872a5c9808f2a58e824d3b7416420603e642160cf74c43325866a7a11153154d))))
(br 170
(k 6 10 0x183335b70ee01da89187119ab7843b39ad7a56040901e9a08cdd527d2a41e5212ca0249b0e016a2650923b5310670fc907b14d9c2cbc6b421f2774150bb50950e4b953f)
(br 161
(k 7 10 0x687824f60182435c85240d1127230f3013084343d9c00c8474138e862121af601ea4206188487e2440c849c8e6c0c4113f7b0fd2c7405f5c9c7e0ac24c44b0e80f10112cfc9c448f942f82247ca298310965288533f019b26727219b04e421fdb80ca823792126201aa53f10938887980480c7d4311f15104524299f80c7d3940f0d4927214315)
(br 155
(k 7 13 0x620d0e88c4d1347407bd8130d55a456c8418d591c9f28135444465311444d047f88b59fccbcea489a2300dd618a683a27018065618a6ce9c83f28b28c881713526621a378c6765c8794310c6b414888c54426af975ca870fc3f310d4921ca608868a60d00d930f91f3a70deee2701d68dd490a6ee22666e9dc3eeb87e0fdd4d31214315)
(k 7 12 0xa72193026566c0926d5c3ad85d83c864c12f619d4c18243267e3782190c4d7bb816449081c380590818728b80bf6cb94c445343213f0f04806531fb8ab0a7121e64214c840d4943c32dc175a00e6ce20081feea48181f3115343a74d15)))))
(br 155
(k 8 12 0x314d0d006466e07c4358a7e6119667e695678f08c1a135b6546e00627760f0e534fcd8c08c050f3201a7e6ee1181dd80dbd05db5a4a19f9a6d582326d582091952717d47d9899491324d7d47db8184d930ac9a159343dc0d7406732524d931340e1c6f01e2334d931764a1f9e6640f9db925340c158373206256364b66359f8d69a1e1a0ce647903132260f3f052221fd9f55a29314d534315)
(br 147
(k 7 9 0x2426bea440d5405ca40c489fd48a826da826f45aa68256e8401da806463bcc8ee2cc2c0eec955a83303ce9ed54c53ca8757d1b69ed40d34408167e3e6256f56a1fe00903424881b68369f8042ea42fd83f342a9911345b648f986d0b1f9b5310963)
(br 159
(br 161
(k 7 10 0x1509b412f57d00d78078bc928e81526d9d040f50040f525cd2941ebca0b82a56671bb3304162db2494010db736d250f53f0f02b991b07a81814ae2da176607880c670ce3ea5eebb4979033b685e49f94a338025ba53f712433d297ac7baac4d858a5b5250f13109)
(k 8 12 0x101ea3382c790598be848017daf35003261510cfcc05c04aa521821235310ce16b7b37d510f01b4fd674e4a0b87a821d397b92a2e36e60976435a18d617eaaa897b80b3f396ceec00da8bbe8860b8d8a81879408c4241a982621200d347918954246df41a902316c8d90205989e4bd426941346c3c3f23de421d6c088621e5887927131091500cba01f282449f2ad479090ff03c3d42a81803739508fd70187e50c5403b51b0163))
(k 7 10 0x1ea121a0e6c96d6347d29b805267bd5500c12b76b420483a0967372b0350193413b31e0cc0c48f5a3e4258c10818414d99d4c8f4d9521b430d0ff943c65b2436c60fa874a3a479962f70bfc711f9419b0b093715)))))
(br 111
(br 161
(k 7 10 0x90cfcc219f9a3d36ce02c8421388046405cda3d9cac478cb94419b01ebd23fe7299616f6d04e336fa10dc400f2b5906948f1066d9c8c4ae59c4951b26c35e59c50c8c1c50e9431409e48fdf23c94f47421918fc840cde832cb8f071dba30cb31b5419b0b15)
(k 7 11 0x1522a1459c03150fcc0094802b37d51004f206471e37d52267b43c41b6fa640c540f552840988788a8f2311b06c1ea0d83d43c42a8d8180918004c72cb60047cc3d05704c5cc3c42317e8546d950e1010b07ab7ed400859e4599187ab981c3b18388a5549b064a56c2c711374e2898ad908df07a818813cb68026396008da1eae65b63a1))
(br 119
(k 8 12 0x32423f0da6e9086d9a5843210fe3c478c80895bbb86812100c950d2c5409b6b2aa8d98fc8cbb17766360d80b18b7421463c21866ccfcc478c8360947f4361a862a97260862ade3948d2406c8c3af2023ed7949010642a09576961282c6c8c840ce51b42d1e009cb76395243d4e15d80b032100f57343491b23024ddb98d8040fcd246c64219f9a58cacf9b664d9cb461187e64a00875246088b74850c07aa3d36e5236d3f37)
(br 127
(k 5 8 0x258248e9bd983a0a8d9dc37b31761284b15bb0ff0dcbd151b0b2103)
(br 159
(k 7 10 0x13026866d4b253f14e1e26694dca5ea3a074155999b18491297a807ac9a0894fccd0dd99b866a1e4ecd2c0403f34b0b21bb0dc498f9a3c19375fb02a2ac9b19326e360d8fcc93793b6652c041b0eb767e7904fd21008d9b802134391e15bb4b2503)
(k 7 11 0x11e499f991e06ca454130c9f9ccbb88f2bc51b32f40cfcc64558362a521b8558c54d990a19033f3990100d6309454af3f3770721523c7e6332a072193f3f3250193f30e4542c840eec5b00600eb4840199948aa5800ed4a464aa2580c54b387c85480d99dc0b92821df058424b7606522b7a016076a5acc803108a8076a05443910395bb6387)))))))))))))

set_option maxHeartbeats 0 in
theorem closed1 : ClosedState (140 - 6) 279 (0x400040003100000000000000000000000000000000, 0x402000000000000000000000000000000000000) :=
  (br 179
(br 94
(br 146
(br 176
(k 7 12 0x1c14071d03239cd0ea143c13214e485192700a1e1220eee05690e4014769432d6138744f0407b9499e1ac647c54435d9877559506963343a6a8bd2864194282e1f05c3ed7aa7225c3e3602972cf0f0ee08a2d50755591129707427561f45112b302e081c01705ac2d2e2240ad6448144c7c3c1de5c07198143ba7d8140551891f132757)
(br 196
(br 95
(k 6 10 0x85028043c552b8d37519112ee054b1ac7a55011a6ee0101a3ea0a56d20af02e64b15816011f65c2cdf95816963fe3a0292f0a4e10a720d2fd55644b9cd540e9586bd83a97571f)
(br 194
(k 7 10 0x45e3bb3402d200272b2d31f01f1b137041f0ffcd1d0349c4b8ac7fc249a21f50ff2b690ac9c2aac95c0d5b1f1fd0ea664509e04225acbc52477665c8720d07716b9195f10563597d2ce459359a25e599d868fb84e5938cb2aa2d8681eafb64b8135534c356cd3190f70b)
(k 8 10 0xaf3416d207dd02970bb3204429788080a560eecc27f8582c7c9380d26938971dcac7fc74a52b8561a551f00a01271829a011d12e5e23bb34934c5b1b80876372c8e8022706e591ff1d1542b0d25cb6263e3fa01affa0fe18f89a6050e8047dc2f45f40af35a469982579a3a008743e3fa199944a25f3526cc4d004c1b3305a25e1e1a805a4d3268e87fd1f115502172d8ac7dc81b91f0b3d)))
(br 184
(k 7 12 0x7d8d03f1303ddf65fbc06a78856171f702f872fb62a83405cbcd54261905b1f1f70dc30b6d62d8f8551ff0695a5f6c15938b63e07c563ea0f85d132bd11765da43dca40fe9864d304fce034a12c561a191fd03fe560e814974a0e83a560ea5868641ee41495a94320eb29a62a808747fc6987f4bf072b1fd5)
(k 7 12 0x3eb6e5c8127a9d45b1c9544b0d03e972757ef290678ff85c94561fdd36d9e05cfcfb872f1a2cc0fb034d6ea523d00aea01070f0ea962b114b21defc1d2e038095639949560b3d1d41d2c563fe3a4b815e5c56924281ef097560ff87ea13579717c6e1dc7fc34ac3ec4b005ec490a58c0f2efe4e3b807bf1d01c37148f45d4283b9808ba579717405752b1f6d))))
(br 194
(br 82
(br 196
(br 95
(k 6 10 0x2a8d82ee08a77e2ca7d9cc2b4c852a808651fb1540bac92c346c2b29866ea6087e06fc7423073db09b5ab9aa05d64970a726a8d23e84cd66a1eeaa3a82ebfed30d05)
(br 50
(k 7 10 0x3a748089a018902f14d1d1d23ad3cd0ec05244d0b3d23f2a3840f0ff0a63fbd289074d7829a448f9086087a689c811f1529fe5d47050ca3f62cae81ff0c8349c840b954d6b29e014ac1e0169978069548c140204cacb62ad30f735)
(k 8 12 0xd2a87b89a2a9387c270346b194b3048c94a915c720d33050d3195f064f48b355ace4aa3499a054712c7433548f86ac8151c95564d4bd41f14d820a07dd4cbd20f94c05273306cc15d32836ea6a0743f82272cc052733036d200939aaff8534d2a6cc0d43dc149c390681a46571f810b30fc1057675259939d8392aacabc3a06c026ad23343ab227db343a56d3008f87fbfd853159084ff0fb5915cb2d61355c69004d7844f513ca69fe0a1ee6083640e08e8012127239a454b04841b15f05ac570f7b32f100227b33b49)))
(br 176
(k 6 10 0x1cc2c9fc8aa9f20681fbb5a7c89b7b97c6e42e4d61a4604e7ee265503dad5f6c6b08c2f32f9acaaea8691aaa81f9555904c690f1549d5c0d5aa69b90fcaa89f2696b230f7)
(br 188
(k 7 10 0x322b571ac2f886b98d67297de0699ca506b581a4607ab88e069ad640287abe1e48050d0340d157314c5f10ffc584cd67204c348c0c854f47215874341903f23a1a0fc9cb5ac95204cc18f33f4d1ac4d159fb82b26b59ca48132712c6b530f00ea90d2b05570fb)
(k 8 14 0x7e0a010151c5f51a2420ff27edd4d34ffc3034aa23951f00f2a7380815a40db580aae3f13d47ea60bea5f901efdffc1b2fa9dba807955ff408f97e5f54700ecd0080e0abfed3b62143c4ee32b8e70ea6505d10f0178a480ba2425d0fb003a2ca4e8201a5e61907ca581e0ce540a4eafdf8e2497fc010ff325940f17a81dd457811954c736c8a6d6118bea80fd804bc79c02e4affb49161701d070791b4dafbc270e8053f70666c7c27239a23eba7393fda4234b9a633aa8203c541519134099383c155c0d0cf18531500753112a602d6358f45ce4530d07a02d31959c33ff))))
(br 74
(br 109
(k 8 13 0x78adc62a9a61b0d59214462cb092a05c904657052b15d0ab6718ac456986d67b4fdc42864cd0e814df0e8d86ac8be548691805270b72a8a2b570b605e30541d6986c35642b570bcd0a5f014348e3f4cd0e8043607803524216c3207faca2ca9a6a905ed7304a6384cc6b316446820b1e62145c7a0e868464a648ad020abea09c56821303a1ab236d7c050d23519b0c9ed448143ca90295833276080a01a90391802051b483334027aa21fe335170405a910a3a01075939)
(br 118
(k 6 9 0x22f1825e2252ddc024a056ca03b7dd51c890082b83a7f95bb8811bd4af040f08c1c5cbc14182ae3f601669ce368a2fe24023689fa67514b7795)
(br 127
(k 8 13 0x1839a108c14f052f0844ff7d09e07057f306aa7f93ed252eac74028080a0fe8979c2fcbb49fe66caee769146bbb49fe66ee424e094cb7e325bfd125f92bb875ed12994045f91c289776ff3853fc69bb866e91dbf0cc19a7f96cdf57411453d3ecc93550cd1511fd3241eb2801d14f4305402198ea8f690827f838b8a228f68ae4315d45d53c4ff5fbb594151c771db33520c14ff1fd071329fe55a27b5dc44952dff839a920022317ad4bfc8ae0e15c1d9a27c105b3)
(k 7 10 0xa380205c141c743049e5e0a1e69802451d0741d59b4f34020082879fe805591644625838e8028d81d825e669820a7e1e0353c8900b285c9f24e4a22804010734c02e6933da028e71914013092c1c7406a596c25b6c58b6ce3040a3f7231727ab))))
(br 66
(br 109
(k 7 11 0x8a06c3ccc4fb26826b712112b68a07950ac31c48d7821e0a1af24895be3254359ff829522fe0bfd85330ea9f805c14484105e903fd0d2aa88267fe2540a1a554135d134c720fdca8741c8c039c9a6151c9e83a2b07456825486c1d07170d08c19956994a6986c0e1a3a448668947548d50f22e08851d07396b00a6a014d51202f4a386a360d7b79261c1254611d075559)
(br 127
(k 7 11 0xe91d14c3a9a3506bc2ee269d23acd1a89235779f915d8e0eb4c57774334c69b5ac95d453c4d0663a8e0aea22a8a1989492ee3fa1195c44bb898c11384eeea22ad31dc8e3a82698ee13fd25a4ca3a0e3288e69c12984e7704e6a476506aca8134e0a08c734dacaea234cd47ee869e0355c6489d5c4da66393f2d620b6c72351be5b60f76955a50705)
(k 8 11 0xee35d31a66a1e06c7405534d1a43a333b8a66927e474141c0ee980569070cd3902979a66a1e2ca29fe80a3041c2a1f828788105271dc4b472041c7401e1403b7cb59c83f390a87e0a1d590d5c22f0741c8d4c940502a9aa61dc0a0ed216d9c2e4e0aa289ae319914530b8d2960e3b5604a05c10141cbc029385333017a411a9838ea39c625a24cc1a6552c1ddc893343ccd14c15642546c4e28a541c7ec0983a9919a8615912a7a738cb2aee965b45af)))
(br 58
(br 81
(k 7 11 0x1395e2685e82b30f2bc564e078942d93d59035e2e8ba82b32b6f9c1075475911d665659878462b27170896487b584b1d31c9eac81af0ae6b6d648a50d15754ae86569e42b9463548695c2bf4a24fddda30552b2078ad5ce411dd41fe5fe07fbb823415115e066c64b1904d47c2b07c3c0a84dcc2b35cc8d636a798ce52ca505ce41a1aaa86a7d648aa39896b5953)
(k 8 13 0x72852a808e97fb1323f68915e0d8fa899ba5fc41b4ca24270aa3fa56afe9d1324005fec7d443fc3f9398413cb9a219bb85cac7700d7a184f93ce420f96782074cd82772f501de9533bb040f8465ea6c13bc083e1feff613c7fe2a3b43c0567ce4a428021b003564e07fb04363a9a1be564237ddbc25f90147066c12b983da128df0d984e2b2aca6277f7749046056aa46269f60fda24ee288ffc8ce42b1547fea64b96c23531b3b8a83fa62a81f20aa9190a2394c36aab25b0135))
(br 50
(br 186
(k 7 12 0x21d0178c5d0d8d3649a82878c9e303aa6c9593fd06a0a06cd471965cc722c9a82ba80a2d866240da247dc6ba512a2e5519272d782b2ba078e445730e6861ca8acb28f81a61a966b0fb6d03ec1ee86efab00d2bb99de722890cd4143bc48d4a50e52cc157055d18e6b6d034e1212c81d592240a1d576b5115d0d2433c1eeaea20043dc6ba56a80205ef43652b)
(k 7 11 0x1a3fb358563fe3eea217c47f6a70bfc7fd441f21f6029b40551cf02b83415d4ca5d4f100383c56720d75052fef0051f70d01d02868fbba83ee2f015d41fe2d80596bc2cf48ae0bc7dc341428af88e5012db247dc3fc190641f70d590348cb6ca30464275b5d1f01fe5d3503fa895d210ae0d5d052b41))
(k 7 11 0x1c147d401ed61f351b0b23fd22980e1b1f3bc486dd59b6ef2b01eaee515f6daf041b1fc503823e0aea0b2ffe0fc0875c1448ee1b812f17fb004a65ff15c570d978c0838b30f22aac64a07040e3efe2ca0d63eecf5100eba868fb894014092aeac91f4106c5e178096c0bc3edb4a25653db0ff))))))
(br 178
(br 176
(br 74
(k 6 11 0x324e0f01f0a41868c10f138c9b813270131f2107c143c1447c14ad5c158289506074028eca0143407e437aafa028683e46f13584d44dc7c8c0f4d7aa72a50c95e1f8559)
(k 8 12 0x2f34f101f5107c3e5fc417f93e43e53c47c417f87c8951915c4c952f88231f418fb8680d4297f87ca78a0b54af0326e572b0acd2af0e802b5d485782068d8f9180503e6bc3b820ca946c19a959156ca5705c1400a261a463e4e3e6035043297504161f20bfc7dc2798f85c3ef541f7032b21f203e42e1f65f1194fe756e51c57069441307e4e41907e4e426a56f9c1328a2a616446d603f2460fcabb6898ae15856ae230d411fcf))
(br 212
(br 50
(k 8 14 0x1a805a4d3008143c652785c9c5b1d34c021d3540741e3fe2a69874ca170d1f70743ee9e16029a401354143c5b008ebab5817010a23b8b808cbd85e0b808830d5b12b822c8b8ee016519af0740f0504c1f21ee785c04156999a5d0dca8591ba8b8c04641187c8ee2ad319a571f79501e232cf787e401e3ee1ad6172ff05c901f2108147df245f11fa9bc4ef34cbfc7dd44ef435b1f34d9a0edf8eecd03fc5e0206802d327da89ded5435d35055a67297404e91d2104cde20bf28c907dd41f10fba897f827f9747dc7c9fde1a07dd455c068f93c2e43d5052b)
(br 74
(k 6 9 0x1dd6612ba81f4487eea1eb600e3a4a0382c081e12f3846192f502e0a0e02007252f014fc3c4e0788cb23f92076fc54808741577250dd0fb1d739081a11d455c571f6081a5707052b)
(br 110
(k 7 10 0x250fb5f3c0697a87d9a669ac895d4251447c69a8c49a6eab617893f6ea72865cfae0202b543513fc143509e5ea0aea162e8d35d029aa1f6861ff53cd57567a8df958420507dc2c15699ca0d05bfc9)
(k 8 14 0x13cbd40eea1589e4a07f8feb89e0b93c94f606c7f923b814591d811f0b2057f12bbf0be5fe3d0380edf83bf88f6af0a37e5782065645caf650ea5ea008382c9e83a0efe2b9bf0b2192f5d71f114452f51641cca03ba84e2b03a36b3ae0ab4c2757829023b7e9effe079a6b60643fc040b2b0043b023285e366903fc7f242b34f25fc43b9a894fe2076fd94af15c1800b4abc8a2d8e8d8325b014addc05274f1a69e152b864be0a95c1b07f8ca881b1ff0c87c8d35b165a79203fc14ac347cbd40c85cffc861789cd393ce3f1f3))))
(br 188
(k 7 12 0x3950a0e03ed3cf41f8f47fcdb0d810134f11f80a0fde6dbbc0722ca2b21f68ea61dcd4a5068c136cfec4d5c141f16d8dee0def09e1a471d806a89a83706a8908ef1305d10fb7d34454b74eda21f6009a877669d929e958688ac4c2ce88071f3b6b1f714ad61e89dc88fb61f1c9294119c95c4c530d01ab20097ea6460ac155cfec533f0a5098f808aca64f3dcf)
(k 7 12 0x16ca52bb90198b07cbe81fbc05676fa074f1db0ffa15864fe4f47fd075136c4f6d9ff9a20087f5667635a781a190aecc9e7a4585c5e35a78ea4a8740afe22f1ad3efc02ba9745e35a7e88021d07494a5214e41a57053b0751cf))))
(br 186
(br 212
(br 50
(br 112
(k 5 9 0xafa400aec49a6cd00857320085802ba6a06dd44ff0b1140ebb2a00e9f6ba1d49)
(br 101
(k 6 9 0x2d30f0b60a4e005a61ed600b3475108d8427505055744f2e0149c0501484ba8e560086cba051f)
(k 8 12 0x19a0134d2a32a5405ed2e0149c3a6b0270d4b7b0843f0506f1055b270ecb823a488e0aba0e80a8eca139095cc82110cea2101caeba0a8e6988a1f1b34f3425a684b44e09f8287877490ac3e420fa5e547b0ed0f44909765c4ff2e884ac149c02857d2992140892057512c514c8cd3b74f695b28e9fb99ad32259a0230534153f051ec5d1081a57052b4705d49108425d05971dc422b82959382ba8c08015ff43ee9215f4a89081fd66afd243eafaa7cc15d46b3fbb1d94745d448bb2a4497484010ea5594e917eea5d894089a0f3f051f73)))
(br 74
(br 211
(k 7 9 0x1c7c9c2cc3a9205512b2a400d787c6c6686517041907434c9075d6141d64015dc071d2b005c13b81c7e0444bb8aa3d1b0f4aa0e02f60ac7f40a166a256ae02c29d22b0ac9c2bc10d87a7486838e81a01c75ed5e04cf4ae1bfc9fe261d0d2b774b)
(k 7 10 0x12a017b1901a4a0b8ee1af64ad7a5b2400d79ec1d3b8ee27fe0a48ae0e562389c4a1dc35ec013bd7827056684f35986bb95a5cc80e8dac80f8d879124eb613e4815129380e3a07a140344c9ddc15c1aa20e3af666874ef5e960e80a49270ed4917a8e8572f505470141c02967121a015661d0d4b014055157772b3f7))
(br 86
(k 7 10 0x2e086c3c1b1d0ad1c7b159381e816481d077507494270e9a5ec014d49c5d3aa38437709fe0a8e1d692bbf166050142f1b31b03878ca813a8e828978a7993fcea8e04202a7fc7987d9942140a89382b4ff4bb240775690b)
(k 8 13 0xd4352f53279c0e8384e4a0fd2d02f61f0d2277f12b00e0eac80e0ae6579a8cd0ef4856258382b4bffdf80509cd4bd47713f3856c9528811d0d3279c3da1b24d27e1ab9c0de4b4bfe86a114ef32352f51f84fce0f8acb20569cfbf0d4b30d46c35204149cbd5ce04237a8287e084227f82939f858f9802a799d4bd5ce699d41f0fdcf1269baad83a03d78ee348e83f0d057b4b0ba1f554ae0d052f50744fd1d5fc4141caefc2d8092c0e9e954050d2b95801178a7993fc1c7e159ccd2009a8fc05348026a0ee7750b47))))
(br 185
(br 218
(k 7 11 0x3f2bd164ffc1f98d094923514d922bbf1946926a48d52ba20790201591ccaced441de19451a7b0013ffc30aa36cd42ed80d1b54a888506a8c6ac8b85f339ed8e78608744abbf25c69ab4f716c72761f6260a51b0087bac813c307ddea341c8fcb69aa61b9892d2354df2af15939036cd5935516b)
(k 8 11 0x1a9fc82b1a92ae61ee15a04a772ffaa21594f6c29ed8aa2a8562c3dc45a582f31745ac87dde813b96d84b9f78b072d602dd3a200952567642026968e0267ee96764a398ac39b5a883e42b8b490ac5287e5ad64d43edb451128d40d9a8582e4094c772b51bf0a26a0b2e6172546ad6a2ffba2177441aa7986c451582b39075d19a962ca98afa6fc5301c5600ac9280159350b470591f95056a2424081e020b84d2c473b95929d83a816a2568e2d9da56391b4cd51731d0a25659531a6b62b6949c3))
(br 203
(k 8 13 0x1cc7dd723f9511cf6c0ca5c3dc53db01d2b370fbbd2e5b604c566e15f6c57b96b0fb6d01bd38d80352776b2b89e61582b9c1b928026a13fd4c1597a81dd4142c03a98b263828ee34d3fc141caefd1c2195a5c1d1ec569727c72b80169864bfcd31df5e5dad2459155cc55154bfc642e2194437c72b1161777970325fe2bcbb5e88d36b2a8aa02170bfcd63204db58e4304d443040e0a8e77752b3bc305c7ea619441f61a099b81f603dc1f6ea4d1f90d40f7bf1ddc9cc3551551a67fe69814268fcde87d92e4b9ffe1a341bc43edff46f7c30d4760d5d4574dd11f7516bcf)
(br 221
(k 8 13 0x6ab0c3df489a0a8e34e78252686d0f05c109a0a8e161342c973df48430f05d100a4e193820a1e7603e43ec570f71ecaf860960a8e12c5157053b3f70ac3582bd83bca20a77860ec173d2ce46782b48d41c0f73448fdedb36f1c16c0d19ef134585f0cef05c27b79fce2b8ffc7b1d95c2e03f21f6ffad6a216f6c1d3449c351ca9f780fcb5e7800b1a7b85677161f77a1ac3edb429a88fe44b0dc3e43ec510f715c2e9706e56a7b78e13874972d8d1211d95c5809c153fc7656260e62c29867bc4c190d6b00e3a0117c349)
(k 8 12 0xa28d670d234691aa8aa8850eac8b8ee158560ad21a6ac74691d4742d245ec582faa0ef7873550ff7a3ff13fd262c06c7d64d57b17c30aab23a8a2ca5606bd82f579fa2398a2258ac3ec340fea739e1ace2140432289583f5bd1470d2e2c391821d59145edcd54853b885391d0050a428eac80d516a8aa0d1cf7bd8b9d82cf7a98d129f783ed2cdb0983bce4752c1f716da0985c5303af60e89a5b6809f78bcc327b0d07c8055f8ed2c5d0f0c1161d86bb8cfbf6880e763a9619bd7f73f)))))
(br 202
(br 74
(br 164
(k 7 10 0x3ab21380a0e4604c6c371539e4923cd07a261ff0c3d0fbabe50134d6c3f1debc01094131fd20bbb349c3f0fc3e25e21f8f7b40fb114fc7a1ec1f21a0e723a9623b9d6607a83cadea0774407dfdf47345f1e9aa823b9040e3d0fbe5652b)
(br 188
(k 7 9 0x3b94411d587d855a160c3d428fb980827372bf041eb987a723e321383a1cc183b820e418f6af0e8ffa08619cc19e8858303cab3a40ef63a3fe7e961c85e029253cc1f218f30340739ef0e4320d512b)
(k 8 12 0x370ad240fde2143e41a258ae94328200494191f3ff03e7fe20494251ff0b9de4080512077f1ff8fe7c68721900d1c83a5bfb80a874840ba20e6141a193d0568e3d8ac9d244286564068b865ec191dc831d0d05d0672960f86139f43d89514af0047d641e2b3d03fe1f593d88c230c836641ff08cbc2ff778c8970a720f9e0f4be0d2b0554a1909c831d0d4b14a16474352c0ffaa81ded0d52959fb8b60a8bf4a1dd942e1a56549ddde3207c8546ba51dc64cd0283eeee1a97322155455678ff8950ac0e3a7eecf0d0350a1f219734151)))
(br 82
(k 7 14 0x4d1747c690132912c11f908277f96997a6d013504e7d35174a60e1383ca67e0a00a9617d4652e978a08f404592b1f8054b014ac4f301070fb0e72e809a8075d05d118e5ea16494f47e0bc53cccabf128394ff050753470bd2b4ff39c9ff2e530538f327ab6a78840e1a89b497bd2987b97a6d0965fe07f49f69fe5609c87441d59c0a887fe51532f149)
(br 86
(k 6 9 0xe9a52ca60e94c9429b6d58ee3489c6977394752d0228a9bd803b4de88220bf881de11dc7f41d070f7512b)
(br 110
(k 6 9 0x250f8418d5b0da7e3d19a1d5902a083a348283a581d3bbe8f430d45f47f41d31d7a0a0e6997428c4bb842651d0bf34a03544bd5a20a8256014b25ea26964f47e33c4f5c3510753)
(k 8 13 0x15de82e1941106341fa583907536d11afa09634fc064aad1517d1dc3e0fa681959453d096536d094591f8d3f1fd1144a2ab447a3e7fe7388d4b40bd8ac2b408fc7c3f139cf5e115ec8d2b690ad022f51a4fc7dffc2b0f95e408fe981ee3a8dd1410ee1d0fda04a6f64094c9427bc08f83a8d2b0f6ba739947ec11928a2f60e8fc0851469c9a52c0e80a72a28d2b0d437ca89ca9bff91a1f8e88d23699a81d7b578ca565305d107cf)))))
(br 210
(br 74
(br 176
(k 7 11 0x1b814bd0b92938590464a75071d05c3dac0d60e463a0b84c9eac050ba0c7706fca852fa80b2d7825a5288a2a5050a293061cde8ee528656427231700e1b8149ecc768e8045fccbb4151c0680f90fb3909a5bbb29582b572c86e0d23167b407c864dc01d821f2aab2017a41ec10391b983202982076b2a919820759391f)
(k 8 14 0x112c94170c8f8415f398abde560657c0f91ff03f0384c35cc7c0688d945f1ff0024a7b256bc951f1904a05a50157c7d0757c7fc0e8059a05a509c46be0d650be0286f68f95a08aa074352c7b0347c6411af873550f92bbd432cc4e3d072ca1ff0e45c59204e47c1ccf09c1b834aecc641f0b8f6963d87c64074bd59444bba4814afb408cae0d6517c6e3fe561195c1a962f99a013bb28ef823217994151))
(k 7 11 0xa69224a0855195c80e9e20fc05d14f197bd1245ea22c8dc97295ac7dc5307c6609c14d43dc11836b23e328854ee400afc86a360dc9cb36613704a61b2cc9c153c47cc4b82e536b4f115c3dd241b9ac28918d6321fc9ace437a93fcfe55566e40e80427fb2829189155590f74761))
(k 0 0 0x0)))))))
(br 82
(br 164
(br 202
(br 120
(k 7 10 0x7e3bcfc143f0930dde42ad0151c87d9f81f00c0407b80f392825fe3c006024de725004010049e70a4a37d2c14fc2fb216f01cc287203bf120f40602070913437aa798be5ce021ee3cc1c14e70be43ec3f6f51ff8df5903a7a92a387e17c8080e049325b012f9ef1ff813cf44995f503017f49)
(br 190
(k 6 10 0x348382185048187b85049f86a093490a42872f60642089397b85049fe883fe0f7468f6735a264c3014f503dd86fe37614127e17c9aa0f73ffb3334890942b4a482580c6c544b856f)
(br 232
(k 7 10 0x3f2f8f5543d150564280bd90a2f32fa59c82a0350a7e9604c3a1a429c8540c392b6d00c13fcbba30a7e0940e2e80824fcec06e3cecc2b2140c074ff694912c5d4280b781d01e152c591b954b62c9ee14047b0481859d52e8063d092b474f)
(br 78
(k 6 10 0x840c0e049f84b0b8feef0321348ff444b12ce42f5a06f5850f9b930cbe45f1e9cc3dd1c351be1e80f380c65074700ccb660d70da43d83c6a09ef3f8f)
(k 8 12 0x56012e89fe7e210599d91cac3dd947fe0120e3f0110a0210918240c4b00b7bf81381c8c141203e5040903e614fe43d8aa5fe9f86056ac6e55054f43dc040918604977bc1c42461acf7de022e02f901090d5751c5d0240459cd6919484ac04c24d424b49a60947cd124ba248ff95e1207cc28d21ee0207b81f3de3fe190ad9be1ba1404ca217bc7e69490ba7e217bd1c14412149a3f05e60ded1750a7207de002857f03c3214bd1)))))
(br 186
(br 190
(k 5 9 0x9c29ad243ec1ee0bf7804bd8deb22f8603ef540d47cc92d2ffa10abe62eef0fdd45d694f141)
(br 232
(k 7 10 0x25898134b2c9c87f63780c7e9e21acfed4e00d1cdf8772298f607aa0c8f65b0c83a96de2821a064411e979ac83f038287e07091bc552359798d53905017b1708e5603298090697f87e41a9336600b4b5bfea086e1bb583d2b0cacdc873550046ec659d57d)
(k 8 13 0x3540f71bdfc00be9ffdc8470301f296dfde39b0c00b981773c3d51cc8e024ba0e35e681f1f93580b4a08084240c02008c80c81908d6022ef607cad87e01a8217099380c852fbf442a8abaa0f906959aadc8c96c3dc0faaa6b0970a260f5645d1ee70c0d81c7a02032596ccd428245f6c07c835cd720fc83f2322788bcfba083503d7812073f09e23207cad92c010392c5d1fbdd407c87b8e60bce7dc5f6c0218f76f0247cdfee70c0e52cb61f255358e60bcd2ce44c3f0241c819ac047f7057b17ef53)))
(br 210
(k 7 12 0x559105e6462e042766b232c9c8611f95cbbcdb730696171aa83f852c8b97f81866abe3200c8dcd553e40026eca1a80ccd3b75b3082beb90dcaae6032be829f22a8dfbd1c688ed94551bf7908b2d2561f205c269234a788593d2f8c8920acbccbe0a212142b057b03f0fb6b593997)
(k 8 13 0xfbae404c1a1f606053b587d868f8a9853855ac7c465b412c3f23e272150c81ee2152c7c44c1643ec42bdf78f659c3390a8fbcb8a619154324e0c81eec2460ca5c536707c0e0da14d46db0dd4045d64213bc04018750a4a0e815340e05e64ef39012ff10bdf2e2983a133359c343f854f94b0f917c856717c1ad6032d67225b39de4b17ad0004061eee61f4de6a1f4d7bc379ae18caa80181ebfbc5c8cb60190a7e07e9f21a85254b0f98f))))
(br 104
(br 188
(br 186
(k 7 12 0xea5f78ae0900854a50fc8340fb8683201376f1e11ef7c06b98e87db2400a5872f6150641ec1402de30a15e10a70a15df0068f43edcc0fb07a5ff8672963b160041213872030af6260274e4f30aa981487dacb980215191b6b215c96b)
(br 202
(k 7 10 0x13f69184f0a5489c041d81d2c742f00c8c4b1d01e960988c0e14036484835279c28156b0919c100c021d00c39018525c260c0f43ec252e073da460604854640577d641323c91f0d18f337a93fd7c4052c88c6b15c304c1f212814e42bde043a31e60a87b010a88c0cbec7b1ec0dbd411898741d029c8963d154ff0fb53)
(k 8 14 0x74b8aec2c90d41381d747c64038ff90b0602008108042b8782c798fb87d8570fbb900a260781dad3c54c02308c0c7c343ec1306e48fb81ac7c347b13298d7923efde23ccde66f70303f242982804de68e0131f4187d81984a615c2ad613c94f1db0af923e22ca945357b99b0af060a87446028555c7cce2e4018287daba5c4c850c8252e0c80a2b83b2072b214ce52c09571f701f94b2c9c86409576f96b29)))
(br 176
(k 8 13 0xe9641981c7407198155c9c1981d1f5a349d7548c10ab8423a2bbb4b63714c0c170992eab8213d20d54f359918a6c11d02a68b31fd0e8ae0a1e2980952c1104050dc0757440faee94c57c1e9096f109b4fb0f09c1f250cc55070aa3e53254fb06b1f25ed23164ae3570435d28d6520f91f230514c040f91aca4a609c183fcbaeda34ed3ad9852371307c8f84d3853590e83253010325559095f)
(k 8 14 0x118242b16ad0358a82878263c5301e42ae29c28be0a0bf31e62fb53011546b5701da424a40a90a090f98b0150f2108c2a57050082f750984cd8120495c14025203c84070543c14022484a7a089e7501e7b4f127b49924085c42bdcb8855905c8f243f977992ef7f707a0a825af04151f0baf88cc5d68779fdc1d049fceec592e19ad3f1002232f004640943d2cf70a0b82fb27b098f00a1a1903c022583c281f25506419ad6b8f05c172587c80f8504cb9f88261705dac17974fc38d)))
(br 194
(br 160
(br 159
(k 8 11 0x5559726a94fbc2b8b391cc029c8bce3ef645f10bcdaa6d9b6d5efa53f71707401924bcdc4261798bc28192ff209c439979864198e26a3fdabee0eecc8259b89586a7d36e6c4cc33543ec7fd0fde3ffbcbe22e1a064bfc0141388e23a5980c3201c6a5fe4171d90baf8121f0cc030f829782b3300a3e1f9a01928a9050d2ca172999839a70940b4a06022151cd21c87485251f0187ee010bcc74240fb6c85d47179a5be43f71705076b)
(br 169
(k 6 11 0xdb0fb3cd1a61e5e42a68047194a1f9a699a61e5e2481a135299a680414a50c928821799acc11320c3e829f20945e1e17a057402e603f3402d215cbcd4a12a044cfdc241935)
(k 8 13 0x657c350d03fe2a07ff34e4389ab67da322683c03b884c2ec8560bcbfcc320b6e5c2f6b056133f70a65e1f6b050f1be1fb8133f7179b983c2807691066c81039fb8f84ab85f1514c5e721c8092f310464f428b7c3a2895c58a22e34c3a7ee694da0868179ed8f6943228937be1a01c7407cd396b1f083be198e85c39104bccb90bcd0464f42f35280e0bc1f5489533937cd533196b01034c929ed8a63a1921e6483b581f2536c535f10717390e4820c869239981ce5ac179b5a6c5c041cc82321ac1cbcd1c2f30070c016b69718559)))
(br 196
(br 171
(k 7 12 0x21031a80d4114c2b6997ed84da713330209997f8ff954549594c2e1a2a8342e064600a9a29ef84baa96c14d43dc760aa3fe0d2b97881a4f026b61ee0a06d820676424b8ac552da78031b1704a3aa4f68854c77959b62a87bcbe0978781ff07fd057cb62f8645c1f93eaa808be5b29c158ff8fb876be2db07fc3dc343d0565b1f70be26f72b6d0c8680fb9bdc343fedb2ff5f4116c4c2e551f)
(br 127
(k 7 11 0x68063519898642c9c814419094d8210838e85eb313ec3a420989c155c3c0f4e41d6986955641d048e60d0982ab8f8722b80299c7a9cb58d529c7f6be272be07dcbe2721080ecc1083dc9c1fa9050d0e42ff35552317c7a17c57c3d59392d8d6393a40ed2718be66b59355501)
(br 193
(k 7 10 0x4f973670d296736b0b83f20d48cbfc17d55536c5b4134f7cd35f716c744f9006465feaa14c064669a5b586801af89181f6f76aca81ee17faf882e0ba58d61759d5013541f2ffd31900f03c282f89fdb39aad602960fb83ecd54f935ac8530fc8fb86b0fbd512c32535f12339)
(k 8 14 0x2a8e41045b01ed8ec845f361a05c7c698681aaa172ff03ddde598b25b016987cbfdaad632152270d0be66aaa17f8191812ae4d9a632b608436060130503211a93846120d442261d02878b7a60fa5f335aa9196c0745bc45b11873db0123f7030fde14b626ae15c0c593d12c17598539255a62d8e868137187b97cc0fc91beaaf4835ec96c643586635018144c8c346b26885006df8fb4fb13126cc0a1e19cd72a6c85b3f767db10a5bc1018984ab817c4643f646b214d63296005ad646b2339a7))))
(br 176
(br 228
(k 8 12 0x684c3ecd60cc4c1f9196e4d646102279265026d619f6ba8f9fb8012f0d6468e04e0c3f2a068bcc09018044da25c9be5e66b265ce26562e5541a2f35f37c661181800e8f6b9c3e9d753e40f0087c0f2ea0c0fc898fe49662a96c47822d8360c5b1186b59551f7501b0788e02aab20bfc2ffb90fcaa91b29a81b3505b351b010040a0e2b954a55bc1005350387846573300b281a5b8303f21a5f338975b130d40eaa0380e46596b1f69)
(k 8 13 0x6b985706954a76b0e4aa0d5f4f900d2a97987f6068645e6beebe9f2be215c1a0caf9fd8aabe60c81a3ee2ab7cd38196f96b0fbad0d27f20d626dee0f90fb1a42a9ac02919fb89b7b86f109d387ca7c829d54a7135d4f95f1b90b95565172aa6b3f9034171647d54d61f7aa6a8bfa2ff358681fd31023e120343e43c5b38d5405bc46c8e6ae062bad834ab4e15c0c0fb98bfc342ff5c85e72eaa2995c2f2fb0bd7d4cd17805a56fa4531cd5c02ba801669dd994c53305d4bd7d421298bcbec75d501c0203cbc7340097d9d4c15ff2f692b0e42c80aa896830d5fdb))
(br 188
(br 159
(k 6 10 0x55877c7decaac22cbff0c130fb0a67efde098a716be272061c47c73071398a8ff6afb84c2985fea51f0fb1663e53ef2b0d03dc8bc3082712ffdb0a6717f5f10331a97f94e561a390fb5f)
(k 8 14 0x8503c3d09002153d1fed03ec1c837a42a3e97df17c74ce1163e1a0485e639013d2b0e41a1caf81a0ff9c95b582a2945e613030105e1e83484542f03c2b986bb31acbd92014ba019d87d807de4201d1c5f0a29c7e41ff8b098a7536b01394b21583b20481900c4c9c207a4fdc240190958f81f909c7d8340287db5803210bc0321c300642494d4082a2b053f701a0ac1502261f7365c8060506f78052b6b390f57))
(br 152
(k 7 11 0xb34080e030fa85b273b21077665994d3e53d41f048d42f97b7c81f04c094c5303fc7cbd3e5d4428782415979ab80296ca598b34b03b689380c85743ec6997ba81fe072e81276af03c0207804eecd9504183663205c261764190085f0a96048212b1f07ab85552834321e2ba9402158c939d235095bef)
(k 8 12 0x2061f0480105fe467606037a26a13ef445f60e0ff0ac050f3b1f210342ff5f1d8cccd1f14a55cd0483d6517c7a5b1f19014701c06e9a5734e74f989eea16d0b065f202d207c13020fa892120ae851f517d838f804e08fa8c10dc799d802878d97d81908021f2689212a669809028561a5f99230d32f53341cbe41582b35d47c2a9a8aa3fe41e6824e717d8be4eaa6028e028121b350241c4283f9c850f83cbec476081c5f2ea2fdd4071a8d92a7abff9a0390a5f20146a5f674a242f9355ff1b0169db))))))
(br 84
(br 176
(br 214
(k 7 16 0x764e004360d97a9ab48028e02123c1032389a0106d826a0cd940ac107698fb03906b397f872048044ce2570606472b228918b801471ff81c80b7a8a980e3040f1ee06c191c83e427826083cd9d90823251a814891d87cc051c2ca3ba860c7b838010747650cc6a0e41a27da68bcdffc27da68bce3dc1da40f703ee1b36d53ff00e7e21c83e63c0f9d5511f)
(br 234
(k 7 10 0x12d30d106940f7135134c811d8d4243e44c8d45e23b211a60535691820ad32f0f02b0f91325c5b2b2f896d74a298a696720d4076923b285d54040bcd7c412886f18350d026940f928aa9b817105ae9407009c803b987caaac94a0adadb52e03dc4c2b6b51571f)
(k 8 12 0x26cac4707cedbc441b4dcc39b89587b87c817fb983e3f2de24d95936da07cfc5447c407d8a21ef1e02ff1ea39587bb8d680f97104c0f8f8868de21f3368200d099f88f8a881f19b4100d5f7731bc4bcc2fb88049d90abc23479b410be321380cd31f6479bc133b1f298f887147b991e2fb8d387b87c83929c3e4015f4f1002d36f103e2720f9a73657e3c1907c57c470187c817980a39d8a70f91a61f2555f0f771ad4f9)))
(br 188
(br 122
(k 6 8 0x95be070303c59119281c7c00c1c8c1e11939a81909c7c7b4688940a07322251c4e073903e46593501)
(k 8 12 0x489cd4af2982b330d402828e5ea0f86a8e304d42445b7c260bfb5ac543cf442a3812668720266df1c49e5305324e20111d4e169c10695c4d9395f00a02560e01a1f63ee3642b178051f3b131f7ef00fb288f9d8f880fba503ec4ee414ce47dc02704bc890db048744230e60c0cbd8542b231f3b01c8323056463e0c8e4354c85f7c226028f161d809071a8847f6f9c103609938ac7cc761ab25de8e3e0023e6fea6e20a8ac12e081e09008d81cec4d048137b0115e882a26f85da022b474f03))
(br 196
(br 224
(k 8 14 0x545ea0e42b8206098be720e0489c0aa1901ed1b0142539c10303e720e76002b26a2997a86a1ece4320987b83e1f202064185d92215647c1d1c0ac7c1cfc41f7068062a01855005ac0c0e3ee722a86a7a25839b255030f98f0dc108146e35d17d03c660d9a82b35473d043a21a86a4490e893832132b92c017b0a8d83e0e69c2a43821a8f6028e06034aa392b9ec7c1d3c330e4735505036420e405d12706e32550a8d8081c0c0c83e49e0381664593901471124e0f038f805caa028eb227356f)
(br 254
(k 7 14 0x814111c25a38382b210f6028e060211f31b608181c26c052c854d484d21f7a20b23e1f68e829e3443c07693f11547a648384635b669c6b15038f059390100c6a718089601a70046a2a0a0734e150104f4e151f816f)
(br 234
(k 7 11 0x65f0a8048ad1d1e06073f909a0782604530d51c35092f53d0d419a245ff05011aa3b78550a80835470e54dfe46cd295c4d5507c4be66b151b055020851ee1e0b8206008aa0a3ff02e7355002b20087f60a9672be0f5a578c10321569a20421e091b087040c0e761d80227038187c6ade13dd40334c35d280af80e561f60385f42955648552828082b5935d14741)
(k 7 12 0x390fb07c81f21ee07c0f563c6094c0f04c0847298097a9e80f98f055011c8cc580fb29afa07541c07c57c1ee298cc581f213d5030be150f76fad01db7bd2af8df23203ecec3e407c9d81f28f360053677aa8203e49e01eaa38fc46f4106f107b97c464372a898e62eb41cb7c8729f23f901f2066f5f18fb9))))
(k 7 10 0x1a2049d8de4de8b28bc69868561f200a783e698266c4b4f7510a71350d53c019b6547c7003b4b8d68ad7110a55568380f54459e87a5e60486b050f03c7ab2377d4fc302ce88f93e75411dc57c5f32b043553e57c7c6408eb232157fd179b413ff))))
(br 74
(br 109
(br 176
(k 7 12 0x1a0f8a882f90b8d6816d066ce2421f23a87c45f15c091186cda081a390724636abb58aa1715ce5ccbf5a0681a095f0d36f1cd34c21ed6686c3412e61f20985c1d4366d9c592966dac59a0594817573d529426091aa7255590dcaa40869183e215b5aba88fb99a6a8640417aba97871f68ac0d87bae6806cccd02826041386c3c2708c6c0c0c834af36d50700dbd4ca5121b9)
(k 8 13 0x152052f1820b021df871a6d05b8bc303c7dd44842de68b615824dc04cd02866a6583666e13020141256cd12804979b8081302825ea0843dd22504acd7509604240946413520217a045904aa5c6023681e8222f240f45a8e190e89a62b1952a022500366009d4bd02125ea7a12813fdda1e0a4f020cba41b89016f027bcc8d8081455c9e040d9180828065453ed124e155da361e2b212140f118d9281875279b799a4f34704f7734d84c081f28b46856018ac3ec0338bfb68852b9e855591bc900c4ff0fa93ee05922b512107))
(br 99
(br 244
(k 6 9 0x2636b4610f9064124b5106ec98b07c86f38d68fb171a0ac47138c9b92d447fc04b080e52916d5193735420ea8ca5a8b283904c59448b8d07a37cd0861461090f983)
(br 214
(k 7 12 0x5157b4514f72fca80c1302038a2610384906147b4364613c32da0ba8bd819080a0304f0fb3097cb9c54f68147fb0375092f0c2ea04985946ab09ff802afa58aa397b51b306e4a18654073b4260613063558439511707fe1f60ffca3863da0896376d754f0f40e3ff2887697c9da379fbd5616547)
(br 224
(k 7 12 0xa24280c121f237c0f928a2fb433251445b8b49470fa8ff8a28d00c03090f90bd0a0339830df1a0e43316a22e0ba2c029fa8326e5b0122fd11da32bf60a8bcc6c0e644590aa2967210a3d7b6d22cfa7fe01c551b7b51734f)
(k 8 11 0x144c36624994656128a380a3708c2a0627b986e04d440c6117d50746fdf0928e27ba249367da3fe360146e2b810debc1b96c6d20a5a78b22e8e4185cd62b2a596cf343d89c855e1b4a2f65947850fa9eef208ffc20c79c689e20cdc7a56716d20ca92b152aa3d732d8557b17510b67a3705e65ff061761091248d04a4f77695207057551170a2924684c1836baedbbc36baa885f2e70038f34775414f2f))))
(br 102
(k 7 12 0xaf00a56120280a0170405468b91848184a0f5b4a25624a58418bc91169237a9091a612d9c206122539c034f51aac24f9a89b5d41704d3830427204d98018fba88a8c91f78d2340303a8984145cd31d41449b34f0f)
(k 8 14 0xaed0c8da27d815455c15154146c270da51394d83876a8bdf48940bb9bb5363646288361ee909e7824a1865e29b510785211820507c080701c68e22b20c9e06da02e1f022b1256c60bb62c9e0463ee833606a2289958484240489e6650245c1401848ea3a8192c16141c4909430ba8499261492342e6a38060360612048360da78782c0b7c4b308ac7f306d3dc6ff7507fedffda195bc6127ca4cfc80a375bfd24ac3f340933f39a1e2733b3))))
(br 64
(br 224
(br 186
(k 7 12 0x1cd04051c2f1a39a688081da407c9f47c0f93e808d60f93dc2a3c68fa39a08ae03a9c35ac2b005ec9626da08f72ef0d0b847b90aed72efa7fe1a91c14d640a9a06c14d46f071a6925e1e0327a1706a0e1fa9ccf555644737d786e0d51cf4031a8d81da6d6020640903abb8dac473781ebc070d41b1f30051cf4038eb7ac8f8d28f14d24071ab78122246b3f60207478551)
(k 8 11 0x6f0a69a0902e39014710a8eaf350adc63f8e07c140234b881f04b8893aa00b7e38a62c8f8a6e22987dbcffe5cad238fc40f91f47a030faa83e0ace6b5ae3e341f11dc41f00c740e8141c054d532141f1900a060ab5a980b7b68038787cbc0a835ac1f55055011547c246a7a1cb640d0563ee72d62987d541cd9034178fb9cb59540e3c0294d346a078360d81c75647c1a83e4730a0b31fe2e1f1908e4a1663dc8e0a4953016f51))
(br 214
(br 176
(k 7 11 0x1c5c146e0381847136cc8c1a41c8c5ccc03a05bf070460a6ad22f06acd830b825dd609580d0c8b84b82d7661e2a407690516bd547650bcc7213831aad6154bfc196b5917010249b231b63923ad1bd5a0c8072b571035240e081c8dadfec3303acc5e6e9be041981c8d1d3ec697100f93723179871379e8c87a354475f1196b3908e6f0f955591f)
(k 8 13 0x8e410962b470175280a3a0a780907b82b7790406950a8e1f20328e824f3ff0d35a03e26b093d00ad20e10a0a2784b581c7c6803470852cb7ba3a0ab4550f82596c7fc1a358cbfb9e825865fdda41cfc406954acb62986a0215404ac1f0914c2bad879d21200872571f2b7fb3d00abfe09298568e0040a5617690704609d908c56aa0083e0f82918b612d636c057f72317038f01287f86ecc3d0a065647ca52a95a320d51e14a602dea20ac068e0022b3d00a02850714a028503474f03d667e20c94c53016f6d))
(br 109
(k 8 15 0x2e7d6b5692e4bf7e392e03dd66b4ffc3e85dde0f98f1ac7a0701d6c685607019bc6f1f8bfb8de22b0fab62bb9b39542e07b97cfad71e03c565903fc572a9acbd502127a17c8cae0e08c560a062989aaedf5aa213c46897a3cd82fd13791d3c2c99a9e64ff470052f5476897a8a08561ad6437090041256028d745f42c9293681748480209353d06a8e0e03c462b050301592970954dbdb4334ae0d6959a788d169408594101f2a559d5472f906e8f9cc902e60486cd6cc529448c28aaaca38552beab487b8238299855593fd9a601d1352f61)
(br 99
(br 102
(k 6 9 0x5b3524803038481e0349072ce13358339c0a495305e6236146806070d74492a22e47bbc8f510a3a20d744bea5147414f)
(k 8 14 0x598c28e27b8693d7fb074bd444ef8ffdade073b4d4471ff9441761d50a28e0380a07321843e49e0a88e03555173185a403768d39f90525cad5127aa9a87b8d802d4d98a20d60d04836103b4835830b8da2ca0a7a3e6817ca0b486d28bd813dacd53682b28f0a36ab41a9fecf492071ff037d517c3e5841ac7a8b28890dcd407c27f0da6e3d30904be43d07830412f961469445c0fd4faa31e1eb688e829e123bf1c1bc12037fad5100c029ca6d1c39496d53))
(k 8 12 0x24809350385e0941c10bc6a6e0acd4b301d1c5e09c10d40e2e0a3f8170507124bc0c1d1340e0a59f695ca601da44db300a5ea4903a3e685600aa31e492369979980141c2604050c2c10d829a86146e68141da40aa366a70848160460848de031b2539f36cc61234075106b5ac31e185b407513f10d430904d4174427d9a28fd055136a497878093820a5e1e1820a5e1219282d201a3805032f0954d341ad78513691964054b470131a4fb1a2a617052f0785)))))
(br 54
(br 214
(k 8 12 0x48cc05048fc088109298089a352cccc210d413021e1a88417aba47413023e36ab4513f14781a84d981fed2532f5013d00d809a81f192b99d981e4214c7451b31441e2880848a23f02c20d20281184da51211f31a51b5a0a213031e06109b55a0adb4c2693f11463c1c0118407851846d28a98786d28a9809091a0c81d028063cc3edb4613ff06a2b908143c27b8d47fc891a8c80aa6020154c05571f51816f)
(k 8 14 0x491f91f4923e2085f4211f3002fa932e2487c91b5a01db40047c1da4fc404bf83e4018494d02a31e3243e2da77b243e40143c051f03eea61904c3dc0604030742aa61342aa63ee03c29be174281f20a8fba98090a8b780907cc05fc04878123e1a806731a8c824060410a066fef8d1acef136d002c1030351f0d4f41f4283812570f804c185037fdd104e062149c040293b040e1e920149c0e8504effa85016f51210040247c1c42c686b42c4a880e88075149694f))
(k 8 13 0x1b4a2238383ff816f1b40bc7a881806831ac5d8402b351ccd691a4bc3780cc2a23ffb333002838052bcd6169014bc810fff9c351820a4a0628b781cac8bb0d98da32b0826c080a1b036f51210f042ca8d042562b81b688e6f569ff86f5b0840cad2ce3c7ec091e80c0e076fdbe05440cc6a7fe19a8d9857056699a1b076911e6f51810fc40327cb7a994a242c23e11d951a0181eaca7980607218f36d0260121b218f31f0b87d99402b88e21f235eab4b0966ad378b28e7fe23a3c0c90b78ad6aa3803b38f1fb0190486dfecf40e10819be041307d542e098e432d56b615101))))))))
(br 118
(br 74
(br 92
(k 7 12 0x36170f129783acd0d99a1e8a6f84f7328149f340cc940a4eba2f1be27b81ca8064a16d3c2317051b0100f9a66b280e2f0032a91a7d8057494d32245ea07ab81f9a00d3dd749c147c6f80c36d319c1c3c0500c2fab2b84eb820e460529e650b829a7be029b80c0507010141e891326e5ea1e80f909cdb08a704df09eec11713dc4fbc1732f103ea1dc19b071f09)
(br 102
(k 7 10 0x46330ea728dcd0ac06e900c6f8d80ae8ea0107090332b06c3c0208e64994f507170061fe3e02e1e01159982b4f1ec462e0eea0a3066cc13900813d404cc6c27d8145c1c08c14af079c42b7d87ec56012f925)
(br 88
(k 7 12 0x2281c2507ec1c215bee60e1204a2514ee324b1a2115cca5dd6c0d8bd3d83a65dc942dbb81c240c39ccc2fd92a240c9cee0480732378f888a6f96c0712e63603606779509ee3fd73090701)
(k 8 13 0x2145f2ca3308517ca7eb2828082b0082ef80ac462eea0a17e560aca0e09c75010504e68bde707cde030ff01489770bd405949400c240e45b137f9144c29e7122b77250472f14d87ca544b158894760b09ce689b1c8069f69509ea060a4a00c24025866c3e5a695e10ad941c39c247ec092b0240f7c028d9161df8436525e2368477f92fd81d4407d94b5584e4149ff9be0ccbccee4a0543e70052d87da890c218f8b548265619b015d))))
(br 84
(br 122
(k 7 11 0x3b80f84840ff3b87f031b2503c011ddd7a41b03050eb864587d99e0fb61003b882f780f1381c144a1f6da3b89c590751393bd169700c4e69a25dc023884e77012511c012738ddc150f9cdf20512051f228453fd6f80e0a020d8140c89004964a057799)
(br 66
(k 7 13 0x3090e709030ada6661c4bd5ce028192bb8667719e1e94b8a28c23a8f4d567b0b8a3e68c103fd8253d2448f9d289770a2411c585fc5ce8e0947cc9be103210e52444c710d419b27b551636872a39ead0c34f30cda07ddec59cb4c3690cbd516e227e82a389eae1348e23928c5861394ac89a6392f50569fa69052907)
(br 58
(k 8 12 0x242602becb93c004124ca297a836289ca640c0270cfff9d3f3c00105e7d5430127a6ab085e239014129e06a31e1825e0637fa48a8100a1fe1b030ee37c0c6fa43fd02c0805510ff732f1004eedf07f8020504c084a01450140e642305e060aef003050fb6d13c02e097a8984e423fc131f70153e70c820093c5fde7fe1bdd042f128e201090bc9e0b86102125f22f13c17bc01004947100848060f050f743e729)
(br 42
(k 7 11 0x1a895a02eaa19aac2077e71f31ce4a0382a3a183b97a8fe063e60080c02cc83a3b68770f703dd1c47d567b0b88610ef123bba80c0504c0805047cc005d52f0fb518f089118181db4a261cf9b)
(k 8 12 0x947ce5c820247d4df128d602b7dcc1cbc5de412937c03e7cd84a751f30251f3238a43ec07752f16d03e626c7cc20a3978a7c87c827c9789a43dca584095140187c0a363297c808f98c30f90071f79b41470df038480f707691f504f70280c05be3629f0c1cbc4a50c4100103848032f125c32900786da00e8f863840c8a7783dc1c1788184bce349be777307c3114820f75b294301c4167979b08030f90e40701aaa880181dac2e020185494070040e072a866a802071283e07950f7618f8f1)))))
(br 194
(br 88
(k 7 12 0x2860487ed44038d884c3090b61201351867fe3f6e21a83e012f16f01c6a038183b84818efd214564d40f0a3b91477229c82729919a998d60fc93ea456bc31c7bc5301b690c3f881d4c060373ca70987b84fd0ff00cbec3522bf8edada88fdf80e350740c1a8481e1401c8b321c42786ef731aa180ea20d70c1ab8f79ff8f877b98d50c028d47d5b4551ca8809848146b86ef3ff01d1)
(br 92
(k 7 12 0x247c03864347981b3506dd212ea651f50363a828785f20215c141a8d808fab7805069a85e061081f5e14c99424093285c143c430fd8051aa197c80a048d46dd44107bb28080fd809a9c21fb305949be93066424590483c147f442f0fe8591f1d0b23e0f0500c1e147a460f4b99bec1991a8f848392240732355301d7)
(br 96
(k 8 12 0x218fd82f15103ea87ce656f2643f62887f997446520bbcda1943dd840153f6646a00adfd1183aafe33206c8cd47ec17999a601912d90a7183d3c5e1187b82f3a189900f48cc6a1788e4e919cc82fb23351fb006461187b87fa8eb89615999de650f03e1f6299c4530187dcfab69aac203dcbec71d503ddab220f8cc2399c303dca7099bdf0d6d0c530ccac0607db54350f7072138ff075bdf0d3fc99198033300c7d7fe2c8519c88264f29c261ee2241fe3e030cc57997f1db5b51bf)
(k 8 12 0x4280ba20740a8651bf070157e66028be417cf481744040081dd401e71a8ffc016f85f603b7cbe66401e70ea2144f848cd50c0d1aa881ffb8b477c3f8df817cc48d63c74735a47ec19a5e3867fe0df9a5e2a20120e3ea37c7d70ccdd100a0f7e01f0f707bf51690ff1d2330be4d75c3a838357533bf003d23335c0cc6f5c04946fe888614f0dde7fe75d705e7334120477ed14fb0a9a81fd1050ff2f))))
(br 164
(k 7 11 0xd20ff32a38840301d1f34cee1d9907cf56bf80179f3ccfbf211de06cf7f4f00317d41c3e5164583e5a47ec1fe048357d1e81c09035f500e01c247c0f7018b01707090f9d17f8f00ecd02835d1017f1321383cd4ef1202afcfe0613d3d4860d8f98361f37f01216f)
(br 184
(br 122
(k 6 8 0x7505094bc351780e3e0bc146a02fe06cd4cd1f06c045f021a803232fc3ea4e6603c280a9932878d70f98d81f589850121)
(br 170
(k 7 11 0x42804942b0081c1400eab2873c788e78f16f3db569a632808175402ea9795ad5691fb0b6017d1e8020e14c2e031e216c7c170114a0d1f294047dc1e80c6a0501d5d17f00d37bcd82e06c0ed61a9e3b66dd683a0f8287a5f01d500d6f327a883a1a80817575c52835bcc3ee07c14a501d5d181)
(k 8 14 0x15cc6ae721408033ebf8848f7e4100a01d11782dcc81744841053c47cc411053c746066c00a1e1a99866118361e063e3e6425f8c77d30cf4063e616d3c4056d00c078503e4a617010ffc0e3f87a2fe0087c5f2d73bc82bea03fde1f16d02e02048147f0c1f41d10823e661bff81735078018fa85c246a20b28a60a021083f63ecc848147f453c604bf0352f9410ea2f9c30f91a25f1fd51fb0d50541654771)))
(br 174
(k 5 8 0x8e9e0439eda23843a28336185943ff07f978960281805fc0a24e066603fc0c3c7f01216f)
(br 64
(k 8 12 0x4080bc6c0f9f020026784c0b68052f0042f90911c0a0e8cd804c0c691a814100708cd745fc1f40ebea1302dae205e06070b8d44f0b84c680d2bb39ac7f40e8802091a9e85e7f0141302062f99eaa170aa02810b84902d10507518f06afe07c1403020470236368e38f51052f6f07f0f94b87d978d01fd18100483c28a602038fe8bfb6b880181d54d71a068e43901206070d27b58fe811a8f4060fd903a20eaaa31e03602fe1ac080135036074f052f6fc3)
(k 7 9 0x34f16d03e6da514f1df1a03c0c02da0090b124c93a8b7908a2025a2a31e710054f3ff06d45be040273c0c6d234118240db47cc00be83e403c283f27d0101c7db745c41ac26340380c2435d1518f7f))))))))
(br 122
(br 109
(br 88
(k 7 11 0x1ac1d00912ae8a0c813890741d5c9c2503712020e83bd806350d4041982802053527036861fd3241b032fb0be860b9485fe5f8b359ff9280601a14946a0e461786d07402a2eb8605544db3ff290e2196d25c5d7143dd0026a8907a558fde95300442df8e838172af49be05e3f614aa0e76999140e86886515500a851703bc3511c50c347c455054da431d73891b59)
(br 76
(k 7 12 0x8adf1642b829dd34cc0546c0ab22325071777b0cd0a461546d0a1d5907036ed06cef124a0aa47120f6600a7682017779c8d6fc3ea527fe0bf1d668ec3ebbb7229610ee03aff8a6fc772981e07571f509c0a77669da8803df8e80f270501e4f9a774381)
(br 70
(k 7 12 0x1745d433a878280a82a4666ea4a5e4b85bef8d0ee3212a9b69d21192823890fb610662bf480293cc341f2464ac2054464adaea334a7d237e2475298782866c4f487529878297883b92814770edfba97e5d890154e642508ccfb50cfc4d0380e03ba43ab37e3bb34b3120877e3a7706e554fb0d66603ed232581)
(k 7 12 0x119d8a4945e66859074f33f076027704c570f05810524a14808bc055d1dc57050b20f051dc946abb03ae0384a215641c073b3f01e4a5e014040081564464a01c020dbb43e64aa36605f5330f052f0ff0144a0b732398917caa14ad73eab26a02006466a0e00a664a5eba02815c170ca4ffc1d008ba4a3a5647491854e9570f056d03c1d00aca89dc5d2b8e91dbf078175))))
(br 91
(br 76
(k 6 9 0x76814843d345d03b510ff0390a280e7681c366602b3402a58d8068650f77b43ecc050157403964742a66029741d0280bda1afb43dccc76468e01dec0c8b97407854b77)
(br 120
(k 7 12 0x5e2f10029281109740139c3cbf5c511dc02ba3f0d4198d45b03e1013ba48c3149ff86d948231f76dd6afa80b86863b80446925eea1781a91c28cd343b4bf7ce75010040a48c04fff5c2e9189a9e0e83df81bf8ee10c3cbc0a978660f053fdd)
(br 164
(k 6 10 0x7c84e1432668f6ef1212c17b4ff74010154f013baeaccdd00f93b4b773f7504d11818d80e91818389602818550b918aa321301277f)
(k 8 12 0x1b1d8465e598972d8ef02867e3b96cbf742f07f83a0eccc051c19978d90a408e839ddd42a918be5559c9204232f0bcec179d974029dcec07829dcbc4ff24b311461468bb9202a187978052c88f24cd02896ee867fba1f83766008ec2305473b83f23829663a77070ee66351dc1c218281ced028d8797ba88a119390a019183bf8b83b812e9b66d8ee825e27e1340c85070fc0c9b8093bf8851d2cc2a8142a1e5e362e825978034b2caed38aa6b3ff0a80a381320b1c0c8b8350c85514b77754f))))
(br 163
(k 7 11 0x7e0cc84eeca4687e776d1671249432ccee204ba032a00312ee92ea599dd977c03214211d4502e2a8e62ef44f8d218aa0389ce54402e5f64f1b450dc9c9909e240dbc45308955734fa7017f)
(br 181
(k 7 10 0x52cc80a5b8c00c087fba01c05355d046775fb3365270fc810a5275c330a67e0a49dd103320ff00e7e2f05014ee13c065e0292ea0a80705230490723850a6b32333654d0060e4280701cc8e866a69a02806334d0a69900d748cd45e829f9383938e6875141ff826db06086925d7293a7813668c38b5cf293de8434b0da43492353017f)
(br 190
(k 7 11 0x2caee4eb8014bc3d25d4bd0cd9974c48530f053fdd093ae29af4053fdd03302ee9f8bc354ac0925d5341fee9383a22ae89a450840a352733035754d22c2872e78fa27c34f0a2bae5832983927bd0111205dd3f7f)
(k 7 13 0x6501dc6ee7182f40dcb2564ffc0314c0400aca2bf86a0a54323030e808390cc481c0a20a8f0a1d14a4b2f519839a78901597180fa829f80a5e1fbe12cfc078287f8ee0ff0470ab31784b4f33f050709f947e82b2830a7f85f3dacb6603b74fc052f330cc02770d46c0386d0c356d03fc36a23fe0da78eecb022788919828d54dfc16d929e0a0be47fd7a054be53c048977494d75))))))
(br 110
(br 76
(br 74
(k 8 13 0xac27b133a23e1983ba0cc9da0ba27481411f699b0b9cac843fd028cdda1fe81466f6217a47c330cf94050906672ba3a4f45ba9198a21937ed2b0112c017b3a41d4ff1f0663a771740400a7e829583802028248917a80ba90a092141203565e820a7a2ef486024f54405ec229081402e88bd4047c04ea8cc7693ec842f5051f0bd437e50486fda0257be00f7e3a0ac1c1411958484582619d5bd2ea5bb8662f50125)
(br 50
(k 8 13 0x4be451005066c00a0a78a20066c014f41e500f87ba6d843e5de0083e0161d50350a012647c010fea83f360147c0acfd4be4053d050c1583842808017dd50fb057161ee2143203de0ae64071f0997bd505cfad602829f7a1a81c1583dc5587b9569f21f2c202b6f91561f4d0f761d503f32350140095f68d755050dc46ab08024d3d87107008fa0cd81f03a8b1c0080e3e80c587dbbef41f01c6a012b414f5d1be051fe8080e851348a075d1de0f74301ab004ac1b02912e9016f91245210aa8523214021d59071f29)
(br 66
(k 7 9 0x57161023052b2f507c8405182770297aae87c94d3268ee56128e2991c9584e4d0143a56fe2c20eeea9a3b8f80a22bb5dc3a4a1dfb47739014d4acbd4cc15bb8bfe7512c577a0a0addc2b055d03a77251599a140d7847ec2156428c591a7ea98ee1d2b1f07)
(br 58
(k 7 11 0x25eade9440ac3dc85b9d5610028692dc82b3d01402c3aa862881ee7a8905d441e502b7541431b6fa410197b2c80882962495eadea785121be8867a007942500a5ea02ea8202305008fa1b0cd80a8500a4a2b330ac4fd05124be40400a01592f55115c263b884e40a01611f29)
(k 7 11 0x17d058426f1d042681d3e5aa1342f1074f90f926d058574d505d0fb07c3dc3e40f87d83e1efaac20fb8021fd526c6aba82860be82c23542b41615d0ac2bcc8cf6c174bc505de7fe0acfe40d35896be9f207d7c012e9587bb09482b0025e64ddb6ab089919ed84bde35aac561ee52034235f08dac94f66a95a0a18660a5457a0f4050dce11b09287799008eeba0943ebe2b1fb078f8f1)))))
(br 112
(br 66
(k 7 10 0x3a829f8e303ba87f560523a9e87f88ae91fb591fcd005e9228f9a6019ec031f950acea0a0e34dd471308140f56698c1992fd85eaea0a5602b4c7cd57420a14ba3f5ec580e7509c9a0b83d58aca4751340eba0ac2b8bc30ac66bfe99adfaea837a3f4f49)
(k 8 11 0x10c4127e8cc8db43053a53cc1457b1e295f50ff37d9a1587cd4bd0507fe526a81f3860accc021f2943711fb00e28984e32a1847c4371358f1184433081ee26b0b89a8866101ee866171055f50511fcd10a3e020f82af48065b891f01186cf0fa7b83ca81fceab09441508cac2f3429a61a3e8203e5aac203dca40f9483e70d0dc42b0023e2b594f35d15d086ba3f334cd03aede8293ff308db07b9482e4fc3437149))
(br 64
(br 91
(k 8 13 0x1eb04ee5ea075d05f2027085f3daba9201d747697c87c23071fb124536087c0ebae31e20bc3e11838fd91a510ff014030110c5574369487ec1050f9c053b97a81d75c57d41b41f419b05153010f9487f83e0507c0c1f07c0ca47ec2305f2a602074cc6f8cdda5f2029e93ae014661f2f507c1d330707c1f030ff019a985c8ca40e99a7a48e1493b4ee5ea031dc1c2f570bb415743b8553cfefc07a171977010fc190041709bb87756f41d4f4b07402b23b804ac13d49fa7e2e00c6e7e9e0dd3c37d5bd0902e7fa17a81c146604e083e1703233b)
(br 109
(k 7 10 0xba698759a2798741efc10452e39a4d089d15d019502f52b2f268fce3cd38f7c137d2bba27197a83b230301050021581efce303c780ee23f60ac0c0d8057d41cd334c9adfe11f486c4fd38c473ea02028b605012bd15d35)
(br 97
(k 7 12 0x27e8828e902a7a79828af63d7d41b482033601404a75c3fc01c240b1e711fb0536b01077896b158520be1d584b85039896b02f8756021ec049a7fa29e0484f07ce38295327b580b8a4859559ec0415158cd013dcac49a62b0b289d5279ec562784fbdd5ab014900d0a018bd40424010bd4ac091581c5c2b01e3c3fb0b872966104caa392bd5bd053b)
(k 7 10 0x4fb02a49a67713f3a20aba6a0775dd13502805353b6a52404770082f3b2f57d4141c13d7492262f4144f4913d7abace13ccc1fe0d4d10553356f428aca7ae81af0bb4069e92d617e0a19814052402cd86a2782df80a35715d2b4d))))
(br 58
(k 7 12 0xa4ec849a00129490821729212b990041480d59ec0292404af7c2901af40ff249981fe490108c02764a0144a14a15068fb84db41f7411da7282e880e2c84ec02882021fe07f82b3900b4ced053b21291f)
(k 8 13 0xfc7605dbf29490fc00a49defd58764dae9585d1fdf802cd08f0403bb88c5cec94116da2b5d4d0a4149086e53012b990fc568a40380d4e2efd74669bb0401918b9d928cd334fc20b0db43347dd72da07c87dc26833619a3eeda038f403234100c0f87160940a262c9146c7a0fb8aedeea252427600aa31e9b007c35100e0a9eac80e03236d8b07a0289826c21f60987b8263dc330c1ee01cec1f7d10fb51295d1f2f1)))))
(br 102
(br 112
(br 146
(k 6 10 0xff688f92c0ff74574d10ff010020074734a4925d2b00103c78021f004af343fc92ea1dc4c0395828962b4ccac540286015d40269806ac330040aba5619866355d1f61)
(k 8 11 0x7500575043fba88a2bae5cf0823aedf3836dd47c56a21fe5207f8016103e0282ba2183fc43289a615415d353a43f7f00401355d0c3752ea88411543494fd103fc1fe80f48ba0e468070ff511d4c2525d2180fbba9754487a26a3080ea25d1b6ea1f03fcacdb61290962bd5054ae0ddb43058f09b0a1480c7c13e3424fc2b0acd51ad303c0f2b05cd0143ac68a52b050f1f8382b511f841e5218fd3c34d86ac07f454c1050f2b2949bf))
(br 109
(br 64
(k 7 13 0xffcd4082ad33301ff9a81198020f4f73f10230105ea66575205b5fb3320744a45f9983676c23f0f0364617ec36661e3048d3456060a0047d2080253a22f50ff264608bd5bd49ee0b02125482a233303cecbf0677e0a549d9f928ba69cc86619df8664f78f34cfc47ec4fb4fcb84d1010ff1a617a9599828190a9556403231b35)
(k 8 13 0xffad27a6c5d8f08b01909d8028d81985775c081093f01c5c698400cec2b01cd8fc5b4698e4ed843ec0adf4067600ced1e3f1369ff780169472c28b02e82619b3b3ff00c04d07440287902127736184061e2507ab381098f16cc27e287ba1f887e3ca0d48bca228d50f448f10cfc4f44d0306d1163fa4f8dbf23cda8dd1093f0537f14080f5c1ff8fda04a603bf04d048a805a638d3c15cc0399164e4050080246d335d1297f))
(br 88
(k 6 11 0x5d1491a7e1e9320129234fc5c3f468060c14855f39483693ae0d8ff4fa29d10111ba27e9e0cd3402a609e0a9a0fd3c2441c78248deb8091bd14f0103)
(br 91
(k 8 13 0x53bf4aa43f1d811829dba8387604fb6f53f81dd1746ec59fe48923f014edd704754f090035202bdabe551b038f407e2a966688caf748f07a2a459c9de48469b47805392f8ac149f50cda2a7e20a8152b053b75c112423290fd368f21407053bc90ff4e70507faed02f38d83f1e7248ef04850ec141dd48f4d8150ea820a76219f8f390a1d4ec141c3ae6a15da053fdd17049c9d710a0507248858d0a872ff2010ac3627f83829dbaa787824ba84f375b724fefc290029e2949d753)
(k 8 12 0x27802ace04d74923c11bb9a608287849124148c03829dc5c334f031246a01c3c660aa603f05d19b478ec01e0a53ce01ae8ec14d5b25275c1d8782b0ad2cf61e5305006ba3b09dd00149030021513d3fc33910edcf52920294b3d8b9a29fce0a1e1ec3c00e0c3fc0425d77cbf2489eba03fc93ca27ae97882e8482be7052905d2b55a785d2b2949d70665dab174af7400604240fc79c2bcd0393c3c061981d4c142ad3c0c4f0f49754d)))))
(br 86
(br 112
(br 162
(k 7 11 0x39182b0f57292ac3e87a165cba5f8332b8f100a1e6f936147d46f81cbc57404b34ae1e0d4249b0bb6527fe03e574cd0288d566a93e43541c8dbe4230f76b2961354d56105fe086d34ee2b88c1f6c234b80723ab134ee2b839587b9489acd0741c4d3b81c7d4359f45e6524287ce0897071701f34e974fc343)
(k 8 11 0xfc01d770cffc3a84b34298501d75440f70570c2e8aa0a18366f81c7e124c8360eee1590a5b97cd2ede801cacf6a3ca3f0f60601c3dd2c770395de8d33534ddc0e269dc02e481ee460eea34cd49a0b83d585d352682bd28281ee3a0e5652174ea69d58ba566a0977b562b4d074ba0143a561e0e0d677cf20de98641433f4fbf1d45607d65ccd2b00a1583e6ba8789a771dcac0eba2d80e5697430accd03dc86e53acb805cd2b0f1a69a7703ae8db2f13f613f1))
(br 104
(k 7 10 0x4edb4f09cec3b2f132404929d81f2668144e40a2424d54b8ea19f8ee81e0e825357e03c744a7604805c10e8250cfc5d4012fc7413614147e20e9d827ebb875b6fc9c27de81f53f106b4be8e1a7a18d60562c1335a7df832033b6d097f)
(br 108
(k 7 10 0xd53b73ef53c05eac012b990ad341997c929488205c943c43558bd992b3bdd1da010025f2577a0044a5f25201e52c27e200815a0b54050dc4cd067c24fd3d8083f98ff582ed0fcd334a9ed012b3b65)
(br 120
(br 162
(k 7 12 0x37cffe5f5c1187b6b016d7f1be013ff1dc02ca0038608dafbcffc5911805b5fca41284b86da0186f89e5f0c527ffae3bee8c2caba0a42415bb8271c1be5bef095bf861277293ff00212776d7503587bb2ea8fa3e9321a3eedb07c8ee7f6e8f8b68df12f786b25004ee56ca3bba92e11b5bf9480217c92b7c77dd1be1215bbba8278500e06461ec0c236b017fc343)
(k 7 9 0xee1d7fbd1dc77251dc056ac8cd5fc770133ff233500b3235094be43ff7f01d7290a2e531d7486ca019dc77851dccc02fe095dc6a00802774fd0a207e1ef932023ba2ea6f8d485770fa29093b98e4e0fff847b7f0301d74f))
(k 8 11 0x1745e29a062eb7c4f9917882ea7efeb84803dca55f5c4f057292eb897889e2a814ae53ae4589fe52009789d95938030da5e24e04f2e1e86e20859727433f10dac90e356864e77ba0081738a1af4020ec05ec44c28065c9c748faa64712d9d844a6746acf602120d87d4029384eab29d704f567bbf17ec0e662188622472f69fa217eeac44a7bdeb8080727d4ed5fb01ab19ea26d002398bbd7b3b037f)))))
(br 126
(br 104
(k 7 10 0x1aa86fe2181f12eab0ee8d2011fc247f071fb03e6d218871fba0fd829435d69d107b438f004a1c78a495d41d27a3e74bae681da4018fa3c2943096520fe7b6bfdf8037b061d5431f0ba7093d4240c9408c0c01b05049e124aea0483e3d84c78591f09ef644bb47c273c3da787b098f0a9732d8f94a18120eee613024b0084f09036d7f3b)
(br 112
(k 7 10 0x3f75675331fc0d9847543291d63c7ec04610a2618f8f10046a07d10d467bd83dfae8033088661dd06a123f71e07ef3c22a7bba4c22ca194b897a293347ec22e68046a075dd10862694bf861148dc3d154a567a41e8a5651734bd148c9297f0af82035d07bf1f)
(br 108
(k 6 9 0x7ccc43078f0f983e1984b1e3f6ea2f63c47838fee80300c043e4a0f838f683e379e21c7ba99eb8333b40594f600c0466ab00c02f7be6682454b28080665071f3b)
(k 8 11 0x187f03308f8f9807272240e3e521baba4e10d37ba3fa217a68aee79383d938949aba062797230cd8069e3e65e84d0368aee78feb84a08d36bd80bf8bd4b3d82e464a061179c0e11818c230e78062600e3d58023b402fe06f64e00c0470bb40c9c5776a648b1497885bd16508630eae883607ba8a1c252aedd13cdfc0a5472402ca0e3e763a8124da3d0c00bf94afa8ca00425d7447509d76fc0ed7b017f08c940c7180dd43d80bf9ba65250908c10c05fccb56043ed65017b273b81))))
(k 7 11 0x123f8f8038fbfc6809c3e1ee52cac206a077f09053a2e71ec1c9c0f76a822e188a53a2077f08ba207dd1f430250f94b09442507c1c0f9983e0ec25175b30048ff7c687b0f1ec9c5919a071d0f334e98103848fa1809038fba8f60384807098d7f3f)))))))))
(br 109
(br 143
(br 169
(k 8 12 0x338177a13c34094fec363c06b144d8c3c40bcd27e21098a5f3626016de2e62f30999e1acec218a1e207892b98548a6699ac521048145fecfdcbc4e6ed25673d04a16af238196b2f0264e450139a145fec940a28f6b39fb80c8081e24abee159917dc0bfc9465ac17416424e07f95e110f10101617f88bfd83c4944e6c2e8ea164a0851c5d6888c48fe1113f5c242023c2ff64a76087842508423c2ff61fe17494d1214504a5e346bc1500b442c84e510ca21a3448464443c5cc110ce1fe0f1096929)
(k 8 12 0x172166f1613d861bd0bc222283c512423529830714310cfedb57a10dc4a454006f77cbd118380dbd7d0ce46c2324340a0062c2bbe535618242009a9481da4ae15f71911c16e2522a00290cdaaf24357129235f07ea0d0b04e1a77193080d1930a182088e480d4f458c98794389fa97c1a358c8e22a0681694610118977196706a6613bb805908449c6b17f80828994b1809a533a0cc91518a1573055c50ca5338012183144327115293d))
(br 159
(br 161
(br 122
(k 8 12 0x4082b386c1b350f08617c3c1604408287f0d6b8fe06ba6a4e2e8ba2a8d8361e20a0fc836ce1fc6dcd3312059fc2f3f82c3690e975d74d4046705cce4e59814131fda7e8363a8287886fb4a2ac2ee607c902750f06e259d3dc07c9b59c6136d28736d30436cf122359cda36972e58da57d4f310c2f0dc680d02b399e21a0d280ae629426db3fe9fa4690c1fd0d94a0a5e21386c05c1731a8788603c694ff25fb00c6c81c18d7d5f0013539aac338a528bab9c5610338a172e694a50bd9a76bf1a52864b37d19447752cd03ba1f21cdac05175f43a725)
(br 176
(k 8 12 0x2702ce03fa220a13c0b99ba81992e4752883ee3a946e63f5cc1f7314a37332398cf1f233afe87dc0f990dc9a858d2276953e40951d0210a04ed9c7dc34b3dc81706b98b90d6707e5f4207a4fee950dc423a045e4095ad52f0f76719cec692898a0f94f95d1d4fca51aafa355f43dd9d0c00c76020b99c951c17235f41f5d6359cbee63c1cd445f70f9190fc84c00a22565f7270d0278a5b01f22fd6b145bc465f403ee5fe3610755d5f413e42c838a260d80f7493811a91b3fb11c111b3a7741b05046a47581b90d679b)
(br 113
(k 7 10 0x3690d3605b995908357352f483b0b95417023f82cd4714d855055d87353aa8d8590938161b2e8a56f104c2ea52fd3526c164209d740bafda94bc1d8b8d8294e170bfdf41386cec516285b9aa8097e4f3294aabb0ff0ec2e53aa939361747cebdae00815d51c0bfd546c0b955cc192345cab4e4e4caac858da50b25)
(br 104
(k 6 11 0x7d5f0141da0888c536978587f08828f16d92325b483368fbf1d8b21fd1931a5e17d21b444161360a760b412711e1123df8eac93b09c9b530b25)
(br 77
(k 8 12 0x1083b6b80801653a92a381546ca63ee2f87f809664a162f8648b17033160e61ff2b5f9b6d1114b1a6d388031e08411431f71784e4ae606c05a443628bedb367f61083bb3408021aa6c6c842cb30dba41dd2929a20b1d809781603316e6761280cafb8d808011f36888100b29d93cd88a08211fd028b305c08480fe8156444052fe909b11bb1a8d93672c68a90b02d4c11058d8fb81608d48551a858446d043b0594a6a7082978087135257d)
(k 7 8 0x421d6042435bbe10458200a562312351b03fc41179d98a8d1b4863ee418904c1ee0882c7dc0d85a08865e6a022395e47352bc0b470107509af81294860562fd679b59110043b2195e439b052fe9))))))
(br 170
(br 197
(k 7 12 0x21be95978435b00a4e1a46c29a821829787f35270755d03fc36ff2a39a0cd41386dccf60a0246864539cc9c6ba53929473599ee9d0c940c12c28449bfd3cc9eece339ecff50a1a14a6b061bfce5cc437b030736c06b3866f40341d9d4428b383e4db7d1024a32c22940d0ada095d4ba03b28fe6ec0b7825b30044a721ec1d5badf366fb4a0a5e8772629171a6d07c58a8d435f)
(br 203
(k 8 12 0x341d022f0e95b15e68fce92d982565e81050ce1a5b03c5542fb90c10b535f2516c091f70fc0e810d002b6550ea02218ec55752b052fa916c8d5f234bc5d9fd834b615afe285ca18861eeb60386c03a1dc875950f70d314c5ad2357a29af00ee601754bf50d7d9c00894010d83d7aa9a83d9fd8bfc6d46af8bf8b760e58a5e352b00405fb4a8652b16357c1405fbda868d5f256b004010517c3a8086ebcd4735c8bfc0f746b142fd515f255503)
(k 7 10 0xd1b51abe1c83601028957f1417c14043910d7c95ac1fcd49c2f9a8bec573010a58a62af92aa8398788ad7c0d0ad7e2c103c20b4a150e44346806c1735f256b02a120503616af350521ee46af92aa8780d3f0aa3ee2066cda0f70d0166a052f29064b60560a0674979c94a153a47e07670d3fba9)))
(br 176
(br 125
(k 8 11 0x1cc6ba50d111d4d25e0ac845e3996572550890573015f5ac35354159c475c10a38025299c14bc03605a7a50340afad600a7f61ace2336039a44210a3b88392ad382a8a4869c9c1caa8a41b558d6727f601b21033fb0060d0f936dc8bb982e2f01baa223f0733fb1729daca6946a836e46aa7e8bcd65b00f059b0d3fb672cc8e2f16c1a278ea888fc6719f54e3722efa402018d81a2f0f06cae0343eee41ef6651297d0b)
(br 197
(br 122
(k 7 10 0xea270d828080d97a04143c0e04e1b0d0b00daeba2e80604005d574bcd435d286b7d1834ee60149d821e1386ca713cc36fb826a01a141cfec0fc83f42f2eced285b9d7d03c2760f481dcc4c0bccbf59ce6164866ba77db925)
(k 8 12 0x6b3925330283ee304944e72060361e0ab23ea744c210f99025ee288151ee46704e0a071ba42409294a270503393b03617e878280a068394a359c9a40d81cec2f30285b981839af89ca542f014bf567ae1aae6a50306859a9fd87d510fc8b61fa06a25a752adce82f3032956dcc4c194951c03be89c07251117823ae3e81c27039c80ee6760d89c0d350390641be9cc050be2a2424e0617725210d0467250344e86878670d07274a543033fb07e46d731041fa860fbce898d2139021e40838837d030bb971))
(br 203
(k 7 11 0x2d9569c1c8281b0b35154942a814043910d721b5525a70306d82082255b2ae0d388301434b655a73504a766f15472160a56c720164236398085d6f0bfca495569c0e24390410b3ab79a81e25280e1b2ff350d0267206da0d95cd22d802888d86cd84a7216c6c6b25030b6bf60940ab7821b3533)
(k 7 10 0x72a50e632a519c3403b04940967c06330b2739ad056060224e7215d2cf83509c159c35b40696cc1557316c2d99869549c9f0686a255ba5042aaa50aae7d204ce4a514d585fe7314aa808422e8eebdba4085243ae2ac842e808aa366a2aaac142c9c0bfc4ce452b5843a513ab072292ff01f2b96f73552503a7))))
(br 197
(k 7 11 0x1c221280c8d0747065ca0fe3f60e038b3b0643dd5e288d0f11f91a0e0860d1a0716160d80c73338385f20c0c55ca02a011297eafaac5856011395e1e054bf45585938182815bf19c66a4a41fd4c026a156241b29837121a429d40b53250700e12baacc2c3ab741d74139a85fa07257f036f)
(k 7 11 0x9f015543fc1a57eb948aa3057caa56154a4642c550094dbc01e242be550b01fe05436fca4de419542d4c2eb78c8780d190824fe28c85872ab2ac58ce06d5801a755000b99fdcf9541a3253520a6ac150d1c832004a6ac7302c557c418424e161d802153d85d49c9fd906392341b3322db57c83314bfc57c59062ff290ff557d03)))))
(br 151
(br 164
(br 122
(k 6 10 0x429761a068a90ac5214e5841bb7c0e250b074c61a8abfa980d81d8c357481cf42c631ebf808455d174fe36198d51245066ea653f82dba0f763f912070b0119)
(br 82
(k 8 11 0x4b85cc2ce0db16170115872c27a0681a01c5e15cc0d0b8e7a4530e4a59c17980717393d1b80c18a60d8e92e733d868e40f101ce4058c034c6a9295318cfa03dc34a65c449f8970d0f12786d0d291714c05c3c40456538b12e2f8b9b68a75207ca745e62e527a2a1524a2e105f4022fb9287c83d03bd81fe07010449714ad1eea65c070dc1fe8d4a083354afb8d617073d3040e1b8dbea782ff171acbee173d27c4a6701a3d4115a92919)
(br 74
(k 6 11 0x7a1c856362c3903454a41cb18428546c3c40e2e5791cf40456610a90d4302575472a4443e40b8dd04fa3d1f42e0e20d4a7817070013d2f3450bb3911a92919)
(k 8 13 0x895d082baea00b2a38016314c54c10d46c17072ec375232220c10325ee361e20d4350f11b7d06ca67a3e60dba427c6df624150c878e88887d052798841965471d23322ae80cba87f88431ea865951c9f002c6723ea24540789e85c8a4fd48c8894eb80e03a983e8e8554c1f4f454a99f191102e7d0553e82328e33c345602a1ac6239ea9c580d8308a3a0d1cb181a2b2a40789283fcf43d5485c354c54171e93e0bcc7ecf51434846541ac951c73119fa91929bf))))
(br 194
(br 173
(k 8 14 0xbb0737666890747a6fdd838186ece4ae190fd0141cd4dd8897a80a2b8643f4570c954441d54801447241361570cb5826170d7d0056b5706835ed84d5c3203ff25121a1fa2a55c0287f8e88b98d8027a223932a3241fb11951b0733d39bb20407608c9651b111d4506c72130285fbbe1c87339453d0f40e1146c17071155012ec3397a8af12a9df030e254c4d5cdfa904c2ff171b0d0448bda8fcaa93a130e65c131901f865dd481a40daa28c30d6d733d15)
(k 7 10 0x1256013d1c43906a145e0c08a2a9c2969ca21fe7a0bfe6c860ffa88baa8fa3d0bea4a90fa171b02ea43417c41f681730b3d6d15176338dcf8ae550f05d9c9faab9033e0386c1ba75545003be8508a5e42928c94e2297fa95545c5d86c4416005110bc6dae955c0d636452f9f19a961))
(br 184
(br 146
(k 7 10 0x6881ca97f0f42e61dd04561115d22fba7e005fc1d1541c1b8f6ef7605bc1be8801177f0122e2b0a81e22b308a505468b8d8c2068e45ea5d40ab18dc2b53dfa4f474d681e23374a0813022e1aace72152330fd3da561dd2f00e0f6eea6043d9701ba93d2b1aa13209e8e4a755612947a11477042aa3504c636a91711)
(k 8 14 0xa9190767e17ebe8fa17036221a5ee1d8bc8e06c640e83c080e0222829e01a23025301a822f3619815055300976052edec331500c0b78323e82e0cbe97b81911414f0050d0351a2e3e85c0740a3656530d112f703ebae882b0cba9d9781d811f4688d86958362e1a3775232228336108253d477101b197f004140d8cee84a01816f3700a013aa383773114e44420b2b5c339c87b4a5e05c641773065f4ce10a5facd3da5119b0fa2520b2b88028ae0f02ea09414448dd9825538165039b93e978e9850e8aea5053f06e3dbb81dd6f61))
(br 189
(br 176
(k 8 13 0x1702e9cd4170707aa73505c1c0beb4da7aa902f4f705edff76cd30614f45fa5cc05d52333dbb1767a4afa0cc3c017484b5a03c0e0781c7ddadb46b333d03c0e00b3aaa3566c178fbce9e86ece9ec2f48b82fbb0bb116b57a9a5003b7b1d68c74e065d47ee85171d2259f07e16345d4bc3f111bba96707ea2e4f464172a4fd59c0fd9eb9817dd9ebeb7f8de114d174088ee080fd9e8433e3fa2b8e8663dbbdd1345)
(k 6 10 0xde38be800c1b78b856014685601c51c4022b6d3d005115d86d1d25c2f760ef6187167fe198dfbe2aa687aa9bb9d05c609f9767ad6da2a4b976328a0baaa3fd070163))
(k 7 11 0xd81c19338320f72c20081c1f845b7a4044044a070dae60b9b59fa586e4f4211f9121f97add83f5530f482f2f50111214aea5e3f2f5bb046ba878978167e112503b05c68788bd404005543c4c93f071bf0042da49b533d1cc2f6761e9b937)))))
(br 163
(br 164
(br 186
(k 7 11 0x1f4260efa22242859be9c3ebfa87d0bcc81e9c370389808260903a05110f034720882c02f0c358c4c1d4c0542c3c010fe4e18c2e360312043ae4f76017767255071303084210b07d550545d042197112b07a3f21b8954fa09e8686e0d0040e2503006d405818220b41691719)
(k 8 15 0x3f83a9841112b01c8e0600e0313390350c04db472171e8080c39073ca225716761b8655601b18193f50b88e7b7205d56018c98d3c65c5481c09039e85c042aaa47a0219744440e212b11d4c5501a136d150040741dd8890109c144ce40c068b8720b8a8181ac601c3426068690f1018a87bd6cbc585817151c886030b868654714dff14170e67eb8a331e01c032a62b2807b8a878155300d383d1f9166b9a71fd868013bdc8b8c877228b8dc5d177ba8d7f0313256f))
(br 184
(br 170
(k 6 9 0x1e80ea62987801c52943ec055339d385e560fd7143fb0d190343229d442f30bc1303b6064bcc3973ef4f01e9784d28811d03d4e0a1a028ace43919b917)
(k 8 13 0x760897b8ba78159c955f47a0151c190993d72762f360acf401c651c5c02606bc65477d7100efe1c433ba4ade04c061a0060a04f10def6d02506044e6c2080b4e1a0345fa122ad3be803a984e0703c31304c02aa8369c5d3cdec6034ac3205faaa191702281410d03417193fb9b14e01196f00d528ca08112b7d06405a7174f370e21e152ea5e01ce4270d112b034a53714e1ac6034bf5564b9cf14f415854845e690c7549e9588be87b90201806565e01a392abe85c7a5623721553e408140df41d112823600818b8273b8245c150363133f1))
(br 174
(k 7 10 0x6f09826a21ba065e0eafa5622da1c8829e0df3a262e0220a1e1f87402120140c4f14090dea603136d630dea60306d62b985e0c2940c14a58d1301042fa418983408be8fb8aaa56378bdc6fad07f602130bc42688897ea09b48b8d1937)
(k 8 15 0x24f42ec840c8a0298b1202096308a320643c4de0203c4106da2616066f0102532bb27c2f08c69284485846345ea0233726e20c0c07159e883098be28070540c8400bf80f02de03d76063a959782b070acf445b40273610c1dc81801030ee4f755006dfe7f63bc481977086ec344a0e2e03857561595e11079b7d114320dff761a190700b51212b3dc708a071707dbb030145c3c6d628c8ae3c002bb4f72ecbb0389450bb8b3fb074c5bb0d078304415224448413819520b3f0da7e220a1e4480401a7b807128a019cc62846ecbb770d07136339))))
(br 171
(k 8 12 0x5f52567a860443d5203dcc56da523f944871e2244d5207a4352561580d89be8f46514210a4561e9f65c4427ad80b3789cbae8165b0d02c3782c6c4cd61ac2c940b211905222a61f7a0e40d1e1cca4863f13d13aad0f2755a2b5adb5340f674c9413244db7943786ab42f81a5c32821343022a1b9b3912448481f9030f0ca081e05fb6a1e6630cbf62400e76d536da4513296357)
(br 175
(br 161
(br 169
(k 7 10 0x1a4e4a87ee95a54501e24e104fa3d1ff0840dcd8889a28e8892107a3fe08422821a1bdfc421113458510b12350183a850f106a32561ea143fb1fa9f4654a1fa8fec41309bdbc44d14042105d4e52f49f94a136104c3fe7a086bc01749786aa52049dd229c3c41ff2f5010b4117c2fd19076944df49361e2350d005820bf4043c46a1f937022fe9137d09)
(k 8 14 0xfc020360642111f938c23fb78fcc91f984443f669740db7bf89e642649b42e6ba08fc7a6111b945013190eb98108d81d28a6121f8821445048d0d8919298bb2103270743f19d1bb761fb468c80d145d978841d074f44541075f444ac3b3781da0cd8fc4df1a07a7d03fc228316323ea2c834a1e8a27ea1cdfc22faaa5ea03ca04e01c50b03a9500e2c78cd2700d1402de0680c1084554ac39898037d55018bbd))
(br 165
(k 7 12 0x2d888b74e7d514536825421991b53ac139275cca514fd42d9081900c34032067dcca4628a5cd6d14204a4b6421e2d84bee381e1c8a40d2dbe881292086d391483f7290d55899faa2b08a50922809c4938263f5398061a8a7200e1b19ce65ea1fe099f4ce73890937c113f527b9ccdf0d452963)
(k 7 11 0x6e3ca47a0d5847a63835206244d840347ee544fb5d9a9e9c98a8f04d856c3284654113f1084d75d3fa04c71135294504e139fd84e1b73291124529610f40895984a47d5b14a5bed348bb27229c9fd85e2108842cd0f6ef740590976224e108446dccfc4a504493908580e111fb0224ebadfebb1840b07ec16425d1840bc711291b350f)))
(br 183
(br 161
(k 8 12 0x5d8bb2f5670078b9a7e8060f17d211b02de883c40636428a16cf42f51b021bd0b03fa0f1211a888bea4045dcc81fcc8d42577c25d976cd2f56715376cd452ccc23d1f85fd7f91c6a6ec1be9dfe47116e6ce7839a1ccf67c9412825bd0bb310886751a416758d4f84cbc4f9e876c222361e314fd443d5005bc3f408841ade821bdd70b0d45d8043c50b3622826699abb7306d9a0788feee6c8102c853b1f90ba243322e8223605849a8688143728bd0b089548a5ea0ec44b30b3f1839abb22405bcbb044aa0208c2878928fe15405764a02dccbb6e82e6c8440974fe0b01350327)
(br 165
(k 6 10 0x229fa8f41849f291116df4cf121e042161129478b52911414b9d4b0a3cfd463b998f56fa10c77297363270fd418217669529a91e873296309)
(k 8 12 0x1ea28866b836165235c1652c202dcef6a444a671c1290c538e7f6254344a664c8c7216ff036226390c49fa8111b01fb44898220b1bbd06e3df4d4045f50c3f8f308228f0be3fb253b0fc0e177a1da1a3b625cc84112fb8fec940d888021b0b1847ecd4a6a49c09c36b6fa398163fb272904e139cea4a5840bbd00fc20441133e101fb6b7d990bc425d2f42c0b11731b18e1138436ed0b21112220b5d273505e0d8894af51e378852bd052178e7fe2a4a44fbd13ced29c7117d086fa0ea5e0d88d481ca4549c95252c20a42ef4fec099c88f0bbd3d250f)))
(br 187
(k 8 13 0xa57a00a3a86ee4fc44437f8fdee57a5b03dca42d86a429152867e27a4788a093d5700b350908417a8d888e87a0913e7c0f902f50b0110845f556f415d95ae0286a383b1f88bf51e7d752f01a579b278aa1046c34fc4450cdc811059e27eafad8c2209a405355b0f5a2408ffa4050daf86841308f56c4c241eaf42ccd1fa05bc30d281a133d111d03e456610833620a783dd0d5416cfc4c7121e8681ec09487ab6120b6fb8e8f10c972963051bc567137570f)
(k 6 10 0xab290290f058f05d32a2aa4442aced15524229ccd520ac2152867e27a03c12056d0e21aab4504402a9ca42ea40525e1e03058f57)))))))))
(br 151
(br 164
(br 122
(k 8 13 0x5e644b0e45e141c4b04a1e3619b307f058edd8028584b8a82eeef878196d00bba27c0fb4e9ccb858b83894fc25036fa679f122172bc4acec24615ecec30a0d89e6b3251914c54d44b854320792ce6243f8584e858953cc2a320c81e2b2eda0c99a68963f87a8ca213f8e821c59f1740d07f4f52c54374ba1eb3e055746c2eb2b74151fa65feec6514033028f992ae80ba08331b8c92a3a48253b3f755787e4ba2bf8c58331584488b8dc641162e2a196d62eb8a6191fd0a62e299e872c20cc5c333d244dc64940546ca74e0f45432da628a6721517970b01)
(br 82
(br 194
(k 8 11 0xc53382752dac2faa4f952be78a720752e4b0d1223d01274da967206a15162f060971ff1d69897bb396705da6198144c14c3fd3c42e7202c61e8be3d2b0da1a961f87e132e36c690fb8b2ec375234da87e1a03fc04245c36a589a1e07d8b87f52a62a0081cd4a6a98035e0bb8c3fa9090cc0d1e97a82ee32f30959a2f8f4e36b01911b5340919c4b9b528e13402961a81c96198a81fe035ae301c07009798b8cd4b0a807111ba96919)
(br 186
(k 8 13 0x3d1f47a5604cf4be3930ccd05f9f72f775410d4b1b6fa3d01faea822e20cb8120e8265c1f8e8f612a61cc7f52ed301630fa3d2b2584a05e61f63fe822e619663f30dd5065c07be85c0f05c04f54c54173e87d2f76907c80934da714170fbd51f4353d1d81734df43ed1cc501a7a1bbe87d97bdc87aaf07a26170910a013d0b802d68e06a01132f72141a1fd009eb4e18af38d536654953320045cfa6a8e1f6579c76638c2e1f68eea0e30097b8788fc7cccd00a385f61bb8d3fd24004ddc6198d4029e23e66081d24cd00a3ba99a4d05436d33534c1ce301d1694119)
(br 202
(k 8 12 0x2e01b2e1ea9001a70f1170720d3f4b6d06d0d4b2d4040f03fc054cf41c85c041f8e8244d1503fc054c36b0d25a656b4f1404bd868027214d24565d8c2bf14dc7a11a14721fb03e4045c3f5692407475309a2a1fc28d2039c8e98a0f43fce4052c0903cfc3fad1663f18c7ea17011d0494d265e0c339b8da7a2f8e47a5623802208f745a52c348d23fad238fd834a58122a9e3a22e05cfc3fad978d)
(k 8 11 0x6283a06848a729dac2e72032e12c41011707a17010752c1eaf9a9e28008757c7b8a078f44c1d048045e5e0c35005a43fb0fec9e33ad611c945c690d2d69f282598a971a084cb8021c8047ea6124847e12268d4d1076989e2ad0f989f4f1d10169c5190f49f001690951e7c8e443534904256b1a714a9910124725171927cfa238ec9435d38972ff170113a26238ec254f16b4b3961))))
(br 74
(k 8 13 0x432f612dec74441222804111d04aea127e0ad94ea065ec5615c5861753d8af5446cc00807008beaba80ba7a2c05ec0088b0b9053ded9417358320cb5949d2008b832d67bd575df00401753d888c20e4a411d51925025b585ce754128cdf4548ff948be391ec58a88217aa45525203837be25244075464ad1c01038020d81a4a8c94912cd8b11104158b184009eb7dcc6107d9c94aea29de3aa080700ae949be2353d41c1281c759a966f9585f25d018b47af)
(br 186
(br 66
(k 7 10 0x3f0ada41a41dec0cba9284212ae8ca66568e0d49aa611d2ca66b3fd0641f8aa99282e299f84b1d4712d15ec01d7cda60a87505a4890143ad37d472b11066e78a444ba8a046245608a99a80712ae9a6050a6fa3acd1147af)
(k 8 15 0x7e1aaea7e1343ed860677c0ef62b694917408333bef62b1c68202ca005940566805240ba0aebaa38d3010a601473fd2ec3a470a60a25dd9f80bca837418969017b0765c0e8041d4169a38ba66a4a25a4ac440a62a04bce8a009a8ce7829c489b14598c8750403c6ca69a1743d5140514c6cd5f43503d4368a29809e8f9b442ea294888219163d208320eccbe87d8dd9a483229a48842b08464cd0a0ac6ca607eb121abe8d8c8888b4918c850c8ba0832522499419253d0147d7))
(k 8 12 0xe54d062384a7e0d5fd4c543fb482e2f70af3c44110fc22d28f1a0021d07a4aa69a25c341dc50c856365d45110360f7004be5746b5e194140543333be429a8fd8118e5d4144415ea908721acbd464051c1f8961700e1eeea2b694900cb5a6ba832054d40eba0c999584b0b8a8a99f0e4cc64951c611a66a54a68c81d472a514ff41cb0864940f454a919472287ad2562200eba8e019e79511054322f883ece575146a0321fe6a305a68a22034e43d190769afbf29)))))
(br 159
(br 161
(br 178
(k 7 14 0x598910112a384a48808887897b8c50b0953ada7e1a404033725d0169002776616af02500ba8f988601d13245641809d978d2094aecc4187a906360222094643b094441d3a81a1e2f8985e49fa080bee5e602a20f91905ee26cec21f8549d85d98a9b32f0d6bc579af482f752186a2f5d2045e760190b41753f0903b212ccbc2460b39a95829a39a8745f09257d)
(k 8 12 0x5e23ae8d215a388832649fe894fc4304a7e07abcbc33958ce4a8ec201256af1900111a54e88e4aaf8d8b3b1040c97b905444f978327f8a0fe7c1f2294bd4043fc50054fba9785e7e015d4d59d8417be2820b68085e0c3247dcec41110db92178b9fc680900accbdc5997be8d2b3412ccfc662c2c1908f86da0b96669a52cc027f6412cc47579a972599d84bec6802250b9b45c9f43f24ace11c093b1f7a56116669490613eba92a3a1b881b3506d1921843a561352503fa70c816af83c515f06da0c98ace0fb93e695842543016f))
(br 125
(k 7 10 0x1ac56fa05eea116b0bc22574a0bdd4220bdd422d617844ad9c00e2f9f191aae9d9910bce5f4b317847d5111f82e268bdaca6946a8bb7d0fd1cc99ac2f0bcf64720ff54122f053f52cc223f9f670b)
(k 8 13 0x17e864e9129c86957ddcf84a0713ade9b13ade6ada348de6b750bf43f2e9274d74a671ac2f9f010b02f2907af27c94ce4425008ce33a9d54d9128bce6b44fbe83f535abd299c1ae9e94ce0bfa5f4e4cc394282b399f364ce52ce8d92908d7872567eada1e0235e0e02c242f0a5a43c2942e741794d79a8d8af072bc161202cfc14d782cbc3c2b0242d5e6bd21bd044f859ac5614d7eb84e829d9bc2741c14a4bc042b572e217994839071aeab393a1a83e7c1ab7c286f14838d5390f6ba52517)))
(br 129
(br 155
(k 8 12 0x290b0a5b4c20ec1e341c8085f13528e5843f133592b93b2b4dab90b8d0f0291791a4e8a29d19290ff0b01690773a8d15e0b5f2bc167a46f386f179902da46d0b8de6d4687f8bce4040146689df75088ba6508d78173902e72326d468583a392669239240ecb9ec440f0441c4b7e008223a46879d8021d23417dd08879f8827997887a8946121ba80e25dd3fb7852b52ec370b80e296a396d02e52410d2038a6d1901f88b9b4746d0f398d0b3f)
(br 161
(k 8 14 0x74848442f507824bcc90711b831c5543216187a6bcd407b39ec64cd987a4fc0fc3d6441053f241bc8236488d25ea1ea16a21f882238aaa17a85ea1ea320d28227aa97a88322238fcff55e1462428c48da1f1607c9b4672aa897a8416d1bc2ff0f151910b830a52f3fd57b0808104d40216d204a010f1187a4241e9bc4b9212a980b0ff010ed843cbc378a26d2343fc5e16028e3a7743dee86d6f750f5348f62203e6221e5337928e90127536a629865b51a167f720fd9d4a1be95d209152bab7978fe7e2033a0dea65e184bc2453379f9288e6f2989101197b43)
(k 8 14 0x4058cc04f474808b87474858010b0170b012f1f9e848aa045b4f4e21fcb809f6a216025e6e90c0f58d3f170f0e4ce348dd6f3f1795e5299c45b4fd40541806c3e5ce25548d2f9559c0bf3be7e4d17f48941103809cd38070100fbcea3ba8455eda3389d57a5339106c11578089427554e42566a1ae7a4238bcdd3f6fad08eea1157b68695fb0025e4e9bcfc8e697513e5e4aaf333d15e0e25d5e6a2a838534a234d4115783b38d823ba85f4b3a0727e7e26f970a6bfa403372ead6378fc419ba97ce8232e14d78081486d4ed29c87978528e6fc761e6f3f251761)))
(br 119
(br 194
(br 176
(k 7 12 0x145302e238a3a08a27073ea504a220b17833490fc2c45111af34332285c053faa358d21b52c2c6d22888ea7c088da177229c2cbe45e038a720cdbe72198989a35d48cdf4134f8262b3f50051105d4b5d298a3924d3e268aae0250514c042c29b3c4d385ca74555)
(k 8 12 0x570060c0bcada4450b88aa89b1705e69552bc50761f615978568305e562a22da0d22f2b5525c54888bcac550c0da7ea7fa2fef8081a3a02ebe9e3905cf49db50f419be8686933016a57d0c1f97abc7d1f8881ff5f07fc34e60687fce42db4552c1be0b4bb3a7d8ad36b382ab80554be9522bc3fd520ace45090fc4d34a48ae0d628dabe3ff0b0cc1fe1b22888e82262858227fa1e82f0fd089fe8989d0ff6a8220b53046d58a0b9b47e08e28da165e7205c45540408a1b0236a905fe36a91715eda965781b1ff0b8886f8ff9ffa742e5c2f0465c2f03ddf9d6d0b531563))
(br 184
(br 146
(k 7 10 0xf62b0c2170926ee8171fb18466cea7e5c1d0493b9a2fba7e669d4f62b691320501574154fa49589d6125ee89d61002cd1ff05674a50f46c0ea99f2b004f64687e80a0106f34ac5dd4bc9f14b367d1713ec24f8b92801177b1553e0d82f9fa99f90052fa907a5f825fa0a8043a82008741cac488ff87e2e9f9711)
(k 7 13 0x2f2b25848a94fa5f3e1b8be758409256826e4b9047b4b8177b2f701d177b4ea5d05241d0020097b8b81d17417b4b88b1a782b37368a53b61041177b0aa158697b806bd8b81b5519d5cad04dca52bb088cd8da4e9b8692b167ba3ea95a67585c47b1bf3a015f4952c05402eb3a0e805ec1fba9662f1feecbb180fc5fbb3aaa57616f))
(br 176
(k 7 11 0x9a37f84df467d38759ace05e3f08d497a8668b9f9344d2fe93353e4b4a137041ae9d3ef7c53a7d998261345f4ed60a6f9b4663a548faa733cd4b0422f0ef344feeae84f928ff774733ee088b7f89ddd0ba178feeecf8223a268a05cbc3782e16ba2285f546f088da170bc50f5044890b5301)
(k 8 11 0x2b0b85e013d05e3e8881fbdd3f17c5017752f0160be75d45cfc3e84a753f17118d0038167aea565e01cac45b46d17cda171ee68891b4ff4fd4174e9b4f4048b5a88b01fe5f9e7aa2274d6924585e1785b59e8258b06b258b3b03fe60b5c5859fb68a80b9f858fa220101fe869f8b81afa1b48a17733dcd8d4b0ce663db249697df37c97450cc8bdf151fd1bc4d4937cfcc50cc1eabfc3125b44474178da22629b4fdecc332435178fc5e741bd4dac2eda2a629b52c1430c2cde7fe15e114fc3b505e166fc505e762982e5e1601ff6bc91f76f6d0163))))
(br 184
(br 99
(k 8 15 0x2f53238c611c0494cdd275cbdc0bc248e690775d8c045a744dd0463294f0371f34114837d1149781e9846c7cc2b291a744442f0a62265d7479b0533749096669e8dcca4a8ee20fc5ef61d00a7b63032a59d3d8acdc2417ba85e1ea7c414f3a45f7cca117b12c6e4a1eb8c6e05cdc61652f92b473b05e17ba9f81b5d1100e223a0dc2e5e0bbf848d10f9ae82e07e7112f622d27e240a5c1f8c94c2a8f48937255d01c661bdc86a07294dc667e5eea1787424715ed2e8a537f6f)
(k 8 12 0x6137674bb05c2407a849bbd92e04bd8228a2ec41097b3707b11c30cd02c9889a5052d3c61258a661258c24b759d06ea64a0243a29a79b83a96f77e12dba355841d4b759d0824f17064dc1d6aa5bd9d8229ed8c3d4050ea58532b82aec03b18dcbb4b1d750960a14d8cc25f8152c7775bc22814970b866194bcd9300eea22ee806a585dec4474370453f50f5114057b9917093f1))
(k 8 12 0x24d1466447a00327d26ea28b801170ec68971b42c54c518a6d1d7b07314a91506d11077bbb0652e8a5680b29b500e178a378a63fa1d5bc165eda02c60a9630b2a42f3a521d405b1ed86b75002d21d0bc329b50d25254802d21d0b0223a7e203dbb457f6fc503b9e3b1861a2f4f0580b173f18d0111dbf1be1fe868e9d802ef87fadf015300e1a3a16da962a48a751d674bc6912df845933b05c8a02fd3ba0bba9164cd27e2128459d12ee9765701c665eeade0a90505dbfc1c17d4ddb383a54dda5977d200b52a64a3487e23223ae847332f00e4b9d53010b61))))))
(br 165
(br 119
(br 82
(br 194
(br 171
(k 6 9 0x9d0bdbe82198982f8ca084d1ea219c4bcca6c4c631fba6d043ec38869f40d4133f787e2f748494d1f8bfb43b219d6d)
(br 155
(k 6 10 0xbec23584d8c3219d8ac604d7d8489167524d93194f9264dfe4f70ccdf3f26c48538032ff6d1311eadad6c23599d8c14e41905f529226c489d4fb59c981ace54b3a09afb082667630569)
(k 8 13 0x1066289dd901fbb23f26b014bfd849f24eccbb049c49304d985f3fc2322cce27e20feee2449978242f5b3c7837d0c32218484638912626da1cf2621b3c783274c21f83ec4f6d99f887e23d53db67263693e9376d4b1c84649c2b18f062b0665fe15d483a83065ad34fedbfc0671fbcc263a08691d4fe281f72789be5240ff219d910d6c2389ac646d16c078f0726264bd43ffe118f07d2122748f53b5b086ba96382f6b8f2b05a50ad63014298297c7e28323ec7a88c664cdb68065b7db66057d2cc122d8532f2f52cc9c14fdc1939c767)))
(br 189
(k 7 10 0xc515aa205f5a338a961ff83ddda0f0f158c3fb06644fa30c67931ecce0b2e3ea753d8f1c3ee383d6b33a880297ae82582979fe2c784208a48e224a5d980a1f89e87e2258283924bc17c984bc35c908560a4e8a8182a7b3240b1e4b3f6d0dff4a006056d2cc0a66264e4c9bfc5d8ccbd3dc3f6f93624a7088fd72712b4da264c85e564d6b054b61)
(k 7 11 0xdc3238815ec3683b8a629b47f597056330c652c47a99c46d4785e3f371907e2f194bb90338a6d01fe4b3a08cedb364b26d8a02b6c78da4e93a4f220743f051f127c87dc09c982f6b059ba56123187224b00908413072efb8e07e7ea1fbee28b9a53385efaa31e548b9518f615b)))
(br 118
(k 7 11 0x8f0ba47c891e0a0ed24501c388577c714783ae830cd93ce20ac7a18c747e8b5c15339d94c08482a31ca5c409c4c4fb5d9c8272921b88158f9938287a802a449d0c0ff63a6ca7840c84618a4641b610540c154fa581b335b0542427f85bc4f854cc3912e7f1c9d2887f949098e2a96c3a8386da5339495c78c1a561052f)
(br 94
(br 146
(k 7 11 0x3e8c839194b5136802d49b4b3348e6752d846d0b36de54b7b1b472228fbda04d3dd261facc152c148fc852260fca74291391065067ea02bec4cfa99a053486d0518626cc7eea2cd043e882b31929512cc8ac202a9abab36d2f197)
(k 8 12 0x1ed2c04f665ee41372b4308a56c216cb326a5a0837670ab582480ba282c63ee3cb820c89f71c72e2806a943f77de505414b7b04191c7124dcad3c1040a566e114453b0295b0cd8a931b1df430c9816942a349352c00b52c34a64b1d9c26a4a24b326c987269054b6b104b500a9aea1ee2f0ce7d44a680a02d9938fa36f248514bc65c016a69448d4a284fd493e8a1a151be724f86c481faebb696669a9054b03233c48be9f9127d661a4205c72b29))
(br 102
(k 8 12 0x23c14adae1866c7e22593425a1c9cb81225828330287247a1dd8183302a1a5c9bd91e57ba13dd3ec3633828ce1bcd0e42a661ece52e611ec7b6f47a1dd896478a8611ba3c14ae6403fcccbb2612d3ec2a92338a64f4b0a82a689212e4e7c911ee4ce428ab4da9224a3d0c3f47948a8f63258d1e2a19ca44f37a3d0c63479ca582efba837494d807fba8aefca40a46496865112d84437b01cae3c2596dd58a17696a575613f169)
(k 7 11 0x108fc5d896368a829f8ea8105d931b41774fc432e59885edbc3da98292b3943db8a1ee90829df1ca43dd210926812d44c2cbca2906d71dd0ad950ecc1bafc07ace9d8fc5d4fc18c1fe0a9a073252e4b1ba78c24e8a99d6129006d4a5a95846e86e2065d4f69762875a9613f16949)))))
(br 159
(br 155
(k 7 11 0xa3ca20ab50c2380e95221393a0672c21738a09c889d0509ad666274140ce5842c1fe290dbc629b7942b05fe9d33368980e03527529ad6c224d9c49a6b58c8da03817f6d4816669ad610b94a7274e43a938b5652158178380a9ac226a1b585e4d0d21fe2bccc345e0e3f678f)
(k 8 13 0x985d2a695e0a47e4a209acee53a164e660382b0ae9e9459dd89b3afa364e8ace600729bf1d812173afbd2558161d82c846f0582d69b40b02e74db224e061f764aa3eb583ea6b5eb84247178fa01dae94466c35bea94a55c8a5108149c44273fd5019733eec95459beb59485d49664d0515533d7893437b0707d4d03b580ef6629b4a2358fd842c2f2ba91449161294fada52a181d028582e8283d78ac1d178fdef147d55038f042063163cc51ad7e6c30858c31f4a07736821066cfd9c24006613bd5378820697c0e6c846d30904449d3f2737))
(br 129
(br 155
(br 95
(k 7 10 0x14f38c99c720f4c78e457313239198919c1da518a4314f3a64643d2f8da08b08a499e52f310d2fba27261ce94476710cbe47ab59d7cc11066bec211c3f58c4c141f8872173a04e227e20f884dbc172e3380b2113af91)
(k 7 12 0x2ccc4cfc00a3fe9078a7d80b1389910723b89c48c888610a58e241d0171227224c8c9092649842110e452c712260bc233ea24e5f74641fdbc139f888cb822217b914517cce3922444b1e188622a246ec3ba260a79cd23b9142103391153dc1f939a62445371902cd2184da633f1d0da7e4e02cfc0b0bec6265e060a1f883f3f11fdbe5c8f37cfedef61f8063216af91bb))
(k 7 13 0x31d24424501fdd914fc5b272022538e058fc1465e2444fc44e44274e652260ad974ea4dd9140719a244ce58c113706729631b81243f60b290700db4290e5233a1facb84e258c3f37272441562642113f5610a41338ce83f56f0a4465d8c21089ba2c180c9e86f19914500e3c7104ce21fcbc48ee09a44840c71450ee067109637b))
(br 169
(br 155
(br 103
(k 7 10 0x678f51224a53ea9c14a453a45d49e07444fc6741f93a227e26f972749ec513a221fd67714ce29d3ed4ad653562488e52208a444acc50cd1ec20a8ce6b7d1ac7a305aeacc119b397994e62c8854a70171e9674a45124429a5c50923f2e9080533a5414f0b)
(k 7 13 0x25d3a66521fc7f3f0894a28ee05a74fc05c48880abe87e26bf66604c09bf8473e5c28e7d78424f1f83f15fb330fc512233a8b226c8613f10ee66c7291307214a2f311c7ab2925caf4ba74a44c2084e7c09cbe798a13278fc67645166422a799a63bb914a42a48a829e1a73406c2a93520733a0d1fac881a39a71a44e25dc488556a39214529112b))
(k 7 12 0x717dc70a81aa4240eebafa084a60f1d1e0b30894e3a3c66a408d4828a746f972cca71d1e3267224e1665261a91e9580465df4af12b56891129c71f63c2a06f08cbbe93a578894e392e0a5f71462a5c07ebea9ca5740fddf4a4444d860c1669f2721027229b61112b45))
(br 174
(br 89
(k 7 9 0x26c64525c7e29a04ca61f8cbb1bd81399015224d391ad5e3facedf833a4a68494d5f331483229e01532390700a8639274a44caf913b0fc1449d26ccbb2f00e3a04e745da89b5ec9c44970454411c500b766e8141c0283956154d499d693f14b)
(k 8 13 0x3f1419708922cc84936758c5461ab46f1f8e28dedac6f6014bc41491b53a20a753efc4336a74ecde0728b8a7e2960727e28a371145422b698dec0a71e44450b329c7493d03f527410829f226e56104419143288561ca4515840f4fb3b8e158be63b8a029340e83af987ea7b9114a0e868ff8289dd9874fd4ad053c22aa426ceaa5240ae66909dab00a5e66d0d2b0052b419131c056d139933c26e3aa67461b58feb3ada72520e62405270daf63da2c88029c8e89c36bdc8dd813991383948a2b4891c3348e4741c491383ff26368512f13f51d4d3f14b11))
(br 184
(k 7 10 0x3704ead2e2691430c4ca6752e8f15024390305ee1b36104353c5683b781907095c53f5098f7b184820a99d7311419a9993b290497509aea973d88a0a78f71e2683fe2682ee826057f6f4b)
(k 8 12 0x6b318489f88331f8a6d7b0c70605c8cc89f8a3f14daf613bba26c28a07745198cc880ce2bdc780600eeead3a836112ef64bb38f626c64e2aca52e1520ca297e0285a6b594daa746db584d00ad376d7aa09cb8a96a858071399914fc675842ec140c5e4e8bb6fd485948fede18c9c690c6264e6631b7cf68a7e2245ee3f1455bf9d44cb59d93c03a649ad71e013993d828181c491ac153413270b6d4b)))))))
(br 186
(br 169
(br 155
(br 74
(br 212
(k 7 10 0x34010a8796b22225cc01429de641db51311c51270350a1e4884d6a021611d943f750847e010b1143a548856692a2b9ad446740ef12e6334034e911dc4e649477334168901b5af0cd5f432880a9f0eb34fdc77b52b)
(k 7 11 0x69bfbd387c8db3f8f034a25ee036f4a39e0a35ee677da9483d36c1f75e08884aef43d0233b6a51c38b30c0092f79442961b3eac00b78a6bd22035442faf0f0679783544e477b52b172f5b6108065e42ad4070c246f7bca2db1443fb5c325000e7de87d85fb617872b50125512ef875e1097429430a5456a562d46e393d0f70c174951472b5299d13))
(br 102
(k 7 11 0x6283f1700c7e277e05a382b078b8030b1334c0305c5d1144008985c3f2ea2bf84a078bbab788d1339c5787a7ba445f3c28b781e7e398fd71407b781e7e2f1e04d0c71a3cbcc0a958b8c30b13513bd6a3bcbcdccc307bb4e29486887a4c442b11cde4aeaaf3481e0302fb6f7179a8ad4a43312a38013f490b41)
(br 81
(br 82
(k 7 11 0x78995f91990b12261043da417e512264ecd0a64cc28980a38bd19a1e821b66478925ee61af5bcb52881aa5c5292441aa5414d0421e0ea68ac14c3d3202260613b224e4d598990112f124e2630c4c2e41082278a07a868c9856281ea1a1fa175065c379d0f3f)
(k 7 12 0x7ed704d15aeba8295f9984fde707885241d101654704d471fba856d20047efe1f935d74405ca6ac57ae923b91c1e277b3c7790d8a565ee414938c0f158b948660f10ad247185c432b49770565ee718e4d252348ad051c0f04fd13c3253fbf0158ba4bb813a0d3b8d3405ca6ac17b9050c27212b4712e1e7fa2221f89a5991c95941243d404472512535d42fc4cfc3f4d7f6f))
(br 88
(k 7 11 0xabbf1f30d3abbf291dc9a3f0ff5174444018062945bfaf0692905e78a4c8981808027e160e31119b393233718985ddc1d04c5ee45866269d91271322606020082c1dbf3f4909f5d451143acd3f08b16172f485c3131142e019144e6422909244a8939016f)
(k 8 13 0x7ed7102ea2ac844acade004662565471347e59b28cd471fba82b69e6b4a499e1297b98a09929e84a821522ea29ddcc94a40ea6802214759a48ab1dc8a0eb4d1c95cc228eda8cd4969bf30c95186d22b4ec89fd82bc33d0cb16c512442565ee1cd3b8a114ac459d132903a694910a0e88883f1d698be670982722021347402c60e8334dcd132b5032764406940dc1ea70dc4d3dc06030a314a25ee09c06b51f3718dd04520a3a207b7a681e7e03c3210b)))))
(br 143
(br 194
(k 7 12 0x138955ebee6b1fc3b21025453b028886b512f3f711d66094bc3c3aa4847274ec641da241e2d612165788adefe1dad69207882978087510f091428a77944505fa1e2027719068982487d8cb38b32392876892cc3c4040f1254ed15ac45cc0730f109010b088222f4969)
(k 7 13 0x9842110d04e449111cd37a9209c1e6280986928f2cc937ae606bc3450d09dc39109c8f7a27ce24b49fd88a6300117e189b147f17ba1c898a39a8c7b788a05808bc451388886116310c6917814464434a48d205112cc8e66805a42ef5048b02891c05cf85ac1043fe2e1b9808985e7f1d86b5111453d))
(br 161
(k 8 14 0x2f703fd2f1d84a0d28253f17c288229dbc5ee0bdd55e1d4142c02c288a0d282f72bd06144c2f76781b05410d350bdc68d2a15042f0bdc8541116b57b481ab5f0914ce03d414a5fe821ea17c202598ce70b583626024a01e35e1a09153b7893abefc202060057dcce4a0fd66010b15f3676824e326681d41a50ce3220d28822602314821603a16833aaf2721408a0ce81ff1798834a208980d7a2806e287a2786004423f0b5797b803d57dd2d13f003a25e4e9d85abd04260c20882020980644ce1213a0cce3a0bc6aba0a27a5e248925e3b4101192b)
(k 5 8 0x191388a56002088d6166b4e32910f05e1e2b8f))))
(br 164
(br 155
(br 74
(br 118
(k 6 10 0xef00e1a1f619a0b28c36fbe77719a8a1cad4040d01e4c17984cdb6745b7d92bbbf8024f8e42a8a006d5dd7432802395d2547)
(k 8 13 0x8405dddd4fc33bb874068e79400cc8c938881f64c8040fb3965132397700baa390a19018bb03ba9f80542838324cc280a381f766163bd167d370fc8f40757f48b09c2c887d2099a159c1157f50586b5003229dd7f50664643477008b5331de6402322e22e44c3216344ce5ec59889a69f02f322a03ef94e51cac1487bb6c7dc3019b33bbe8d34709fe23661a1f60681f6cf6dbe819ef07b83eca59c5f308f86322d41c07fdde9c33321a2e1f8010fb03dcd30087db2a383f50f7073a3de3fe183fe390fb118bab))
(br 88
(k 8 13 0xd1270cc0c04a2f32ee224f6abd70153135320ec4afcfc3f21745a43b9147cc5214ddc4e92125a48a125dc8af63b8491d4d152528b577e3480386bb8d202f607534ee0104e01174310d58391d0844d050062461e380205897d270032607ba4b4cbe88887e0550a0103210b13e0985e6473120e4040c391120339014d01305128f99f81a97128258500c4b337e8ade006021608b2f73305ca43e6ee018a516fc016faf)
(br 81
(k 7 11 0xac5f5255d75072bf330e5a202856547086ee15887568e21afcfc038b8dda5243b8f98728e559483c4751c854861090ead24ab02bab49771f932394701c560f69bf02ef60b8a8d33f500d5826558684e07dbe81f67f2e73a22203c349f068fea731e00f0cca078153f9905d06e894cfc0673de4204cfc8e690f7225f0a70f3f678f850b)
(br 95
(k 7 10 0x4559b2b780e496fda2ca8e08f7e42116729fbf5daf264de04a2eee2674439bf477534a48ab73bb9cc1db5125a4115dc3a4a7200874d2004c7770e9a6ac3dc1dc5e4d0f444400d78415f850040bf7908255f859939803008c83a01abb510a268b0baac4292c79c8c30b8ca3c8faf690b)
(k 8 14 0x321fac89167a0651e4aaf5f1de428cd059cc30679f137887e986bfa428ccbfd046434699fa80dbb331f516035608a3f22a1fac88dc2543ec821093d47e26321a2bc64210cebc557c0d0fd714a73ec5d5cc93204c3445a609cfc114507cf83d1ff4c8aa15cc10858618c808de435e122131d3d1dc1e27578c9a61e9f4d33f51dab11b511c220883c660111639c5f61f3194101af032030a164fa15c666b3d1641374969)))))
(br 163
(br 197
(br 95
(k 7 10 0x22ee660882c3c9f2bc160a0204a323a86bb80a019f990120f550af1f75501730120a02c220a3a089bc1935411c3550455e5fa760c806aa16036a132010b0052a00c488e88020042d7e0a8e014cd25a4db36daadfe6d81f7aaea4b8996a2392422019542d4cbb0def39)
(k 8 11 0xbb3f1bd14990907e087451e06160180722922280d1201a2645bc04092d4cc22cf8742b77048ee07324887a1081959c8923f018d5395a8667d44110407865a9aa73df222d412190b2643223520276098ac1f81cc80589818ee566629c2c54c89fd8d123c88d2b5a741027123719be8d5910ec0bd1016ea69471303010af011082a36ddec60f58f3f0b305a2689f888421101ea7eea69490f05))
(br 203
(br 99
(k 8 12 0x9949328d75daf06e1ea776888801daa643ec2c08e888e16d20ca8e491953244bb88e888e99478583800d76bc2249195ca398d94d1f5c38d951c39a388e88ea07880dcd2e559541ea1a63dac0f101d78a75517cce426c61f6160a628441bcc9dc890300f5d246387b872e2aa3c26061619a248a1c84c0dbdfc20a2cbf4b50fb02435d5cc8ab6a3383ece73c9f01c127a0318ea70755733b)
(k 7 11 0x1f8248a228cddc3913e4e4504cc88b5e379240711778903c3f078485505034c7b51d1dce41d4c4911c4ca3acc3369490700df46651c20a39db29083d1b8e914ee229dcec55a48380e1ca39dcd20a225607807a859f88414753b0ea690d2a80ec160a1f626720e2ec7713397f03))
(br 201
(k 7 10 0xf50f039fd9bc078243ec0f04e19e8088f413910f54513e04ddd7f6441c1e3206e167e0907785829f878110582922b51d00b3fbb390753032085feec9c1fc861424598843d40843d42c143c1d876497f917701335c8afe8920b0f1237613390703)
(k 8 13 0x558c303634b80363186b919371cc887a024ee3f75412a522320fc24055ef0b053f0f530f453c2826341107e16fe3ba90feca9054aa1f4e0a09b141941910107f09a90bee121302a161e0a04d7f47322063f21569d2209a14aa1dc1d525fac611ea4049da29e80b24b487a130e645fc49013c363024f439917f730aa151f9054f41eaf99c84c3ec0c0028eb30fb0b0885541002e6393d6502c5583a4b49580e41d1d741c838c7de318f43ec2c077788806113780601c48ee6692fea64492201b185848c485b79223d14e7f234a08e41103989d169c36349978b))))
(k 8 12 0x45152e602348491d80b99e80ece560951cd21f4d4158880e17524e0445fe6a0870f04211a866357d0046a7f64e02cea6a24b483878c82e1167c121289c74690101a5041555259cac0bfd24224a01ea265fe1609b06bc009a8b3413e80cecac0d02d040b692bc09668042cd4069f67c1f21f40c173e9280bf84a0b8082f958bfd0664ec9c64dc0f1220f5d010f4457d11574ac4505c5ea91548083c64540843c05d991c3fbbd79983388ad666776308ad66e1144e691a9faaa888c83eb58c8131ddac658c089a5f41725fe6b0b69195501e3)))
(br 129
(br 155
(br 118
(k 7 13 0x11a3906f2379c76022e9ce5e0f2605a34840712884e47dc1741cd239c1cbe4c8d6b9bc030385908031781c844a7386619441da0b6f282e8f0e5b4a420c685e3f91e5e4a0b90e1852170df8626419143)
(br 82
(k 8 13 0x2740301d1c0f10664bc2f691f70b503212380a5e17b4e19ce01744bc074700a82d22244805894913ed12021fc0b6a24b4dd8368dc3d7845e3182879ce4bda839f93a019a4244040e0a8e02606da5e3ee2488e0e223be3c8b6d3f0893f0040ebb03211fd40b8784f774e9100c17f8380d8c4c14018fc4d1e4b867261817b89c887e6941370912fbaa088e3f136d041013707f26db06369a464038fd9c2f1f8bc7dc83f038da5e720e5b60c17dd90613013240144db57c1d8c5f348c96a07e426c619c56387e80982864cc3f0fc4206dac79d29)
(br 94
(k 7 12 0x392ec1e076310453062447f667b0cf452260e81c0a82104c3136308a470ea0c18053f2388e82ea773a1e9241fce38173f1ee18ba34baa0e8cb8c63486843914931c4513c89fd800ba37627860280a3bbb22c89b4fc050744e693704c1389826860ac6822e62d8a7af61785e10f54028b80e27e8289e19fdf8b53f11a7e1e1d2446d3907e731a19273b25)
(k 7 11 0x451f80762908fc7b4b89515fc251084ca9bf8077f21030c70bba8386d0ba9bfbb84e2f101d6d3b7500a330e93bf9f8eed2923283b650ec0eeb3a0e4d202f68e1fcd2ce469c8920563104530610866c7499724c02819bdfc8f697b0762921f3a64776f23d4c4691e8639750f252f))))
(k 8 14 0x2f07e162f8f190f11b9e7106c116bc919e22649f80b356fb92bd0c11178010f5af0042c1f83d4ec5e4a1088217f81808167e2087f3e011127190166a2f0fc5e12208bc3a86c2c0c0bc06412ff0bcfd42d5e1e0200616490100c8422059f9385e7f08a2c19b801ab1ca441cc8872071e144910bc271ee4f4412986d051b5fc09c143424e189a188a179deec0a72067130c6189b683be1e38111dc5b69c90c058ca505e7388dcc8802a0d2a44693f898750fc421f61637bfdc94a20c8a181805829f8bc5384d233602a6082873e4494a5ea8b22cd613910119377b))
(br 174
(br 155
(br 94
(br 74
(k 8 13 0x5c9ea7500e7544df42f86860e41e87db9e7ae4390e5cc1fb98eb722786da0a4deecf5f50a70c0fdce73c1e949f70c4d173a05df4da005396d3e89832390e4ac0127faa413057b172f713a720e70c5ca5442b04e26b3190ac075d84a5657894640a5fa03eea257660979c4ff0b98e644ddc251b86f3257da8080bf4ad445c7a2a1ec3c372b04a056d0af1c8ae601c56ca41a45d48a3fb51d41)
(br 50
(k 7 10 0x8a7701d4145652acc320bd8ee2f2b2134c0263ad4740118eca3a19475dc1c3b9380263a68ebfa483a05c54273201c06d64c271f9562b472d4040ea74419763104417303a836ace69d59fa82b3d8b82ea0cba758c3c0a59f8f3a45a74a24e9f50f0c9d6d3905)
(k 7 12 0x18a7a1dc4df70d9e129fc770788297b842499781a0f105411f30151c2524cbcfe0fd5cc5139558294837010e8a366036beaeefe0bdf14da2e88eea82105ed441524451f87e521384eee1d49055a60f6d4d23a17a813893f77e11a6129cbb825390ea936a691d070d282cf24ca4bc34a482e8e0e91cccd31a6e6b501da474fd469294fc3c3f17892072758c2f7430d3905bf)))
(br 74
(k 7 11 0x192821ddcd72da0a8da72a208ec31751074b3330dc04013bb2a08b9618980282daf6ab0ee05072a2ca8e561b4fc7f6f0020a01c1402ca8f3a1ddfc0aa29dd745e3683baea08775dc3b501af)
(k 8 14 0x3f8421c8737e1c80ba202ca8e077050324c26a64140c04250f1f32385599ba9480204cd284c0c05fc1443a23f9a4d310454af39331a43efcbc054ee1d3f7f028959ca38fdd49d2082f2b0f691941380c5e36aad3aa6fe1b5328eea02274bc46d75274dafe7fa2178a24ba08a85e563f8bddc3697878c921a087b171baae6401979ded46d3901d74905e59b2878b55d017c328b1d6aba20a7525d41ece82e029fa8de64c7397f016f)))
(br 161
(k 8 13 0x90781e0607a98694917813c88d22382851b33b7d1d69889580f04898226f022f62b3bb32bc1e1388e98c8368981466d54bf5f41ff04117be2944144c5dec111d93a6d2087d9d228905f42abe97a883165fb063444476170d786430d17fc3c50df72da3483b2495b4dd504bf4358d36b0f73ff09b2ff130fcb6e7c882e0d5b73e9432887228e68888d73a9aa48926f7f07ccfe0dae8434e9a841d73792f38fe75492f0828600c8353322882711419b3b1901)
(k 7 10 0x627aa9702e236a00c02278b861980a1e9702a660f030d25fa09e18aa8aa900abe69105fa0a262e028201352826912fd0175410dea617e9fc0e75b457a5d92c61787841d109477893a8c81f92221aaac7a17de742fd411fa832d613630fa22179227d11355501e3)))
(br 184
(br 119
(br 161
(k 7 11 0x6f17c050bbda446f0034e27490251b012f05d3276338605eea656f8f00221af1d491e102a489269807440a1f9d8897b85614e0a2ef6670ce1a960bc775e0ed2c469409d76bc0168889663a9a9a524991d46cbc00bd93e4fafcc85ee0ffa78abc4112fd9b3b1941)
(k 8 12 0x1d92be84a5222321f4bc208bdc5c45ec2b102335e00981af0a775072f0d0090581378123e82978bbdc78abc602a0383d439d3808af0897e82aabe83a044bf54e0ad30d01c12010e801a71c9de415386828bbdb190202b2805891985d529231c2e8f0531c5217072ce178f25125a4bc00c0884378b87682294797d78fa015f40985c3f26be82e882e77866281a9f0384dd1050e41a76fa1ecec0a2e5ee0de20a2a0d0b82ad30e82ad305634100ad27329114b))
(br 99
(br 155
(k 7 11 0xbdd7d3a1317dcabc50999cfd413e384c9f677d3bc5ee1724a33862e017776f0151dd449e88ec442f1dd7a08413e9b8fa6189b192e1ba46bc2fb8cd59fa83702bd83201cde3387562e379ec2e902768213af03f252a71738efa3f5abaf59900e2201f440a5ed231df4670719c06559fa84a055fa7098f69d9139)
(k 8 13 0xfa239580bd78bc663c4bd58e6aa6a9ca4437dc80e5ee1bdfc3b0388e1822822e48872fa3288e0a37bf9b6ef3b05e7260185f57507052f178f0a7358a8ce7248a240a092fd2abe88291538b817244bf504492240e22248188e199dc0693ae3bc313637b052abc614a0a91538b8ce0b92483220892404cd9d91e3b0d744925efa56d303f53a1791f540bdc87f67dd58f34c5fd29eac9c177b0bdf70c69bbdac699fa9f4bd43d9dd497b881af3444492125ecbc1752952561ec4481af273b411937))
(k 7 12 0x264122e0450464068245c0b822264e08838d29909c3024495fb481ea270388a0b18190d00df4db0249505f2272ffde2f1ef6334bf1d02b79241dc9404ce43415bc0303a4c04e664c94bc4d497508292d2335fd322119bc29204e64720a0bb63c330e74c31c928981de12ac15240d0b839068980a2f860287505eefc09e181a190641d0d7b413b114b)))
(br 189
(br 155
(k 8 11 0xc4a164909444af08806420ad3a1b66763a86d75491731a36aeb5407ad98843475530b0da06ceb1888287d14cc8761602db5240b1b4ec2a2e80eea039dc79283b8d1740fd751d4ee3cef36b182978530b1d8bd3a318171e01405d11d888c6df1e85c0bfc158c4c2f0ed401e2e4b9a67916fee9d0de0b970144f0c340981fa2e0a619297c682249006bde188df81d07889d805df09206124854c051bd4ec3eec0d1d0b0bc4a7b170767f01b8622f601a237f3a01c5e422500d2ff63050b136d3f)
(k 6 11 0xb8071100602070bc31de2661801e8bf97bbbc6f0587dc5b680d0bb6c7801c5c470c458a845b40681f858bee45db40280a5e2ea31e178757d11c70f7b))
(k 7 10 0x13b985854b9979285287e859a8c83f0b056ea5eaf8f05e92210a832aa4e9ace21a4760511c963e3054561082aa35e0458c2bc161f65e51157302208ceb180d2519b500a220740e059d492ec0e2f0064c63050b694b)))))))
(br 193
(br 74
(br 127
(br 159
(k 7 9 0x1783690c14bc0e3c27c9443050f0146d2701736cc19908220a8e1b443052f02c840d2c20abc0426c2c0c843eea81425088a2ca423e83c4051c2586c0527210240428c5a6c46cc12cf8960a0901ea9207a828084b05032f37)
(br 169
(k 8 12 0x12dc64a02824308281e2ca1992ae8081983c48f75250ba4a05184242c0938c6fda5d650147066bb41e292ca0a5240a30904242c06cc74833292765184e3291845366548483606164206e8f510dd1e8625a95866423e7c9fc10f0528fc1af2513ac20a8dd8661024fc41f700aeb731e19aa4154b29510b2f0cd21304944b3082879dc00a361ea9cdb301b250b4726d7a2080d4b3f14301a960c9ba88663761003ce00b298625a89099a1b38d524205b3292711)
(k 8 12 0xd5c747b8c10754478f0bdc824e326e5482a66e3074016cc9c4432a388f7230d58c24e69be809bf28128c948dc0590818668d80dbfd94859086e184e486960a1ba4d988f151b812dd814e401b681fd7691e0ada5247a18aa58da47b0812815d4fc412bac7a181b059082a0a608323973d49294cf978795eb305407548ca38670972812b316647d5011937166129dc0a8e09aec0ce410a3accb577154bbd)))
(br 118
(br 99
(k 7 11 0x8f13878b60f0095b72c18330789280c6aa1a08c939b85d0301ca8948785e170717ad65eaa96a2e071e0940c2f50f500c21aea0939b918aa1b4c26e832af28dab539918e68619ec229135be32f486b50ba6611f69dc1b2d5fc1b5d03951743b46d740c46932a2439f08c53065f262191a235e817e38c94852104649f81d543e7036060f1992f6d419b3b7c03bb39254b)
(k 8 12 0x3c5daca224e1183828960325470255be334d3269928195d92c2895072ec0d0ac8932262b63c39291925bd4b7712c230a8b6613352e7c3c177194a2305d9c01c78a878280710cbe43c230f527e042308c2a2e3043eec61288ad6ac7a1cfa5929780f511e3214b080cbc698563c53021e38dfd9a7191b1e5eb60e62e0e10cc38d0a8182abe8aae606219445c1e3c03372309))
(br 181
(k 8 12 0x488080b9280a1af464dc9c2a09c1237ecc39cea3f280f18a9bb01c0313dd8ad8f148291971006476bd501430ee15990e41c390101a4e03bb33c5da66cf5407da76cc0e40eecb32391ea903016b0b948cdea5817070940e04e442945b545c9c0c01e30120325295a60229c94320338867c6af994e4a0317273724c0846d490b08496ec0c1221ff8b6d6f1032cd2517274b23)
(br 208
(br 91
(k 8 12 0x10a2e00e164764090feec08878809b8e2184071eaa4a4be7c9f354260fe85f9a3e20feb35cc04dc3c0bdd43f6030f5e8a8c91bcaa03ca0f4c22614aaadf186e9081b8c71728e232108fc6f2f8d3723214321764e226f770bb11bf86d23dd0e4468505f9bb39190b2103354ba10cc28d0fcd1b614cf1b87266804725352327e1c5aa991aa9f232020a866f46986ad8df1939474b)
(br 82
(k 8 16 0x64840c7e474b021031b4fc0140c846d3f043da6ce6816cc3d2ce40c8260c2a08464c28d02f068d308fb84f919d50210311c210301838b4bbd0968312c75919527b814921bc698441a09451a611f7013880d8a54bcdb3184bc3c3f270847e127e2078244b0134c21178043c13c22f4474b8d9903c1227c80c1883bd4693c5ad81face352c38c69b8060b80f551a8bbd03f4b8b38b69181f88787e35263ec93a0c550aa5f739808256f8c0ba0c48808c81b8c8c0f389c6b603106066301150b501e0a721921031f81501006543905470739a19b34b29)
(k 8 15 0x9c844c8e52cfc932f08c9603c1203a50a92f7c68bb419032127dd04b01b3066055dcfc932bb02e88040ca58326fda42ca002122152c139b9181908961b849fbf80133413f52c29e395010f512a03bf6601995014b34c34d325f2cd494a9c60a020084efa38460108c240a8781e0a0084ef800c18543c47265e0dc3c10f54dc8c6f15376063b5be0a1e3b4040166ccc9a59f839bb699a68e9338c74bf028cd0d9f8d980e1b27b82a01930152973052f0f1175)))
(br 217
(br 91
(k 8 12 0x178fc2a184640a71cc221c78c97cf81a334044f9793e7e86326e1e07f193201428855eb7bb89926466f51c1527e7210c2dd81b00cc8851c89dd8ee1cdd8fe14b542c0466f40c5d908da8d064a46127cc1bb6d3901402bb433f234520a9aa0d83e3bb1f3e8600b52c1bb392f0f4b11a46a09b8015121c78b98d1837647cfa1a588f4b11a6e8f0f3f02e0e469b849c603c404dc968e086437626eecdc219f91e3c0eabf6028e02c15767e21bd0323)
(br 82
(k 7 11 0x5d8070a11c296a818c80d8c81cc8051081dd8108c8183de81fc6a588507edff76010c26d3f019765e0a96724f8610f906802bb23c14e42086a4c652ca43c10634dc03bd0077a8d00e020381b05048081a8c78410930129511924c2f0f00405bb038d4b23)
(k 7 11 0x470480901e5e30197707e07777a00c8e0f0a256cc21f38e40599470185e0707f7b33260296046cc06864dc2a214152cfc19814029627ba4c9f0a52c1444013fd802bb6fb049244b05df2f0f08e030703c4084aec0e01038f0524301e305e1e0834a868d093953669a9d4a8624c6c09179043d63404dc0f043469780c9802bb034b23)))
(br 91
(br 244
(k 8 13 0xbda918f0b220feec66878809b8095b3891ec2308c86120d28340d5b00464dc21984fc3d308871e292f9f0f11e1e2a0525e1e3b8bc8eb7c613e1e5e3f1840313e5e1e325200c6405e52328f5107d2f8f8d05e668f610f3902667292881a0f908eca9f136104d829f8d5b022ee3348fbb1ab1f3e1e5e4701415105aa338247cf80687badd9fa18060aa2cce6a8821aa7bb09882d5193f0342604ca413d51947bd4b)
(k 7 12 0xa819854b09f1927c3c2fc8bc7e1e1fe4fc0eed2ce40f718d3190c2ca170137e5041911e8c2ca48cf8c34b170f902696a2289c7b60788e96ca17295b01c1e0311f8c04db4fc8e6511f1a1391db67c17e4840eed2c7288336a272a7db48b2084c1d1ff11c7f3f1a6e46004dc2a04caa06461bddc0c87d9fc03753f054023391852d519474bbd))
(br 159
(k 7 11 0x1cad3680818510f004598d81b28aa80848aa0a071e46a3cc90094f1820cdb0d44008266db4710f8944db8b20c69b88d271b4418d0100282730f88788050f0cc0a4e108140eec272d404015d8180e5a80c186182c2c6899261ba4c8d050f234a26d27674b)
(k 8 13 0xf900a0ebb00326051087c6a58030649cb5014b0050618467640d2ec5120a7c8ca58a22a1e52004320aec8784e028080ab6a4802cd5d9086113036a7f9f8687f0a2fbb050f4b3911e0fc3c4e0138c2584598fc3c128200802091ff0b8060104c1e187c8178320e3c192711e01a839a3ef6605c7dcbc3c8f6181320c18fb84a886986436cdb317878cdb31f8a2424e04ce413e301185c61252b60dc64190910b32195d8060e00a0647855a824c7f69f28252d519014bbd))))))))
(br 102
(br 159
(br 170
(br 184
(k 7 11 0x296ec0c1e1b80c2e12528a6fa01e7d2e4c03b3802124f82e026a3599c2e0b5e03c0bba818281ea05cfa0aea6a56358023f005bcdc9f0054e440feed9c07dd802a6149267f73ed6964f81f762b0a6c107fc5fb3e1fb229b382bc10788cc0e29878a603b041e20f9f4b6b7d07c48d0fd1725)
(k 8 12 0x3aaa883698b02b12cfad6eb731a14dfc290b07c5d46183eca6bc01ba95b68029f0fa1e0380ebc7d0015ff0d745f43c06169f202e0207c4173e84a961fb3e010f0b3fc50bf2b578005570f445503eda41ac185c057fc2ca41543ec55c301e202d600e0087887daff8010f1d14f901858060390203d729af5d00e6b59e9f20e066071a80ea94b380ff9cc1e442e15edef86618fb81e030ad5e6a1eefaaa15586b902da2468788fbbe8aa5204a4c170507002121731b761705036b7551))
(k 8 12 0x5f49b41378deda00b7602526983ef28d2239f1a105aa324190483adc536a342c1f10fb1b9e69804015d4ac43005d6bc7cc1a601d1af110061ea00d7bae7a0cd93207f086c55bfabc04d3206343690d4c0495bcdcab11b9e221b494fcad2883f23925b401c3c8e035dad8b0b00b928bb5e8202aad5e0b802a64b5a86de1a70c096cd3e05c9404654407fcb5132ed04bfc54390bd5b682b358684a26d543294b))
(br 119
(br 82
(k 7 11 0x148f8d4b054610a5613ebac7cf892369720fd613f10c13f250d12ed7fc1dd46d09ea9f38a7e0b1e96720030682175062c9214b3ac202f073b1a21441a51f75ca89f89863f528a2c51b98f5b01ee32418643ee0aaf182f8b09a6a2320a2a613d4deac3760a72960060c00fd051361394b00e3d086a494514b199f082c36d81fbbf2edd583c607bc7a880ff8e42ff730fb4b6d1529)
(br 91
(k 8 12 0xfdca3a89eb7e34c4119371f39b1c6144e52efce31cfc621a597ceb948cd190ab8c008cb4cdc1854cd3c15b15b8272291bb76530645d0d2dbc1fdf87cdce739747ec6d2e47edea309b53d40af296e746127c7ec5d828edb92fb9761fb76b59aaad4f99f4b43dd06136a59c89f5518ea99f190a9491a514ead817ed7e8a8141525972333e86ea7e209f43af3075d74c918592ba12e7cfc0ccf82a175d8ad315f43f43f3eb5cfa5a1ee89633ca5b9515b0da5db0a59c81ee6d0ceaa15512906439d9294325d9ca595a2a0335ad50fd02a7d1b6b9f43758f)
(br 118
(k 6 9 0x66ba822431f30868233445cb9fa336008840a01807944b43015d5bc5b0092c010a86a5f25fa0174ce31531e7df44bcd29002008493e0aba0084b079f05402123516c2a9f05758f)
(k 8 14 0xa82b78c25b0a9f8ee87e2d22352c13ebb8f054b39001a511f660d808c9ba7c2a02b765dcf87e0a7e227e4ca51c86f9ad15058f4b4327c34c35252623ce4152ca41509a92008564c15056f06e5ba505fa862a7e33aea38c042a0543ec39264570c1eefa066a1a5c9ee80a27c022182a5c9bab7cb80aa5948292182c78720eadd394b050eada5d82236862a09286d2198da054cd0d2404d0d2c2a21d282ba80e70ba4364205119f3f12b))))
(br 169
(k 7 10 0x3163c2c060c2449a44273205217270605d220a50c9f611399250021fa37cba6a58694d3a46f257730424554d80f182212f0c2c1f6340900a09b8faa5619b072154b719481a8880a6652b08355d1820a6686d2015f416067e2064a41ca9545d49f294150c4310cb95175018f2b)
(k 7 12 0x1c3f9a6ac61469b5d4a92500a0624d485dd88f150723213e7e3266f99005758f0704969ab1bc7e2ea25bb14a3914cd3564fc98e75314f5c963c136add52604dbb39750508fe753256f014b43056631515e664195f3602b780f1f2841a664c11c1526ea11fcf261613e8d9910f9e4ebc1c0185abc058182dd8194fc984783cfd7843148c832398f53254b85))))
(br 88
(br 159
(br 170
(k 7 12 0x3690efcfc8b0ff151a29b68036b436f250969a1981c046a0da2aa8a68aa02a656de81806753f2342940cff143f4314a2a69a1981c629454c0c0401e2a34fdac2c05e64d414827a466149a82e1fd698386d535e8ab064189c75071540a2f31b170301af)
(k 8 14 0x298de368cc6f35530a4d633221384a0e09c2cde37d79a8b95e0b8178b49568666d0b94858109381ccdbc0c2482edebf20a42ccc290cc1da401e4c4e166f3f0526d951a5246d5686b333694859bd3437836210285a68de0857e62ce376468de8657b689802c84df5a299d15a86a619de816086b47cc02c94043feedac0d2c6d378d2003dad26a53c62bc926a03094fce2007178610607177a00293167e16138ed4c84a0b5d2735094fc0cd3ccbde7251f8ed2707f54c171b0309e6e12735016f37))
(br 155
(k 8 13 0xd12f714925c40cc98963c050954dbc1484a921157bb86f14cb8155f7057667534234875f1e1458b1e1cad4a42c01cc90672de02b60a52429a48535eee00a1602b78085db7a1906bb29210302da614691342734948881c94bb8d17700c0e01e880c7d78923155a07890832156b534d00a9a1cb145687e8982a196b578082a63c28da3901210300a02d21606524066647202060a80339014d6fbd0050389d775625bf02699a484e3f6867e21341401aa4e6ec270142858011f36f3f)
(k 7 11 0x2f44a0e5e80b015d94d4843910850327cd4a71f641bcd6f4225d9f80b2edbc945ef6aec0c04dc0080119bd0055eb611e023f5b0031e0c96c0604c0c042ef424de0c478050c031358f94b6bd152bcde579bf94378a4d2022465cd29a249a45f94d7bb82901095be3)))
(br 95
(br 159
(br 170
(k 7 12 0x2345f543054703ab79fee9a69f028868d1fb31419b39ac2e86ca8e4a3142e9280ef51c0153d43cfc8d01e1ea015740f15a40c8d7aa0f707cde86bc31a6e634daea172bfe27981402d301ae8d6ea8e174ead6d2a21610cea3f6194d37a469b4a2ea1607d50c028060212eb02254251709008162527b8550575035daf)
(k 8 12 0x755e15404a42388e3f64a5301d99af0301992baabd4c060281d2f302928b94857898187d033301d02ba928bb78ad094034e02ff01294191190aa1991244aa1327398aafa0639abc291906a1fb062140a4e14b5496ad1a2e177a08f1a4a5ed7893560e46434b585eaca40945cda86e25590c42928bb8c4d0ff6f0d6520a5af0c17f8027f6ce01b5d684a2e07f95a1a1a43fc0189b6c9c1803bb0a5ac2f561f9a43f3897b8bd0b82a397a3f6f8d0b4b))
(br 155
(br 129
(k 6 9 0x432270c98142c1111eba21af7715e0a4bc42c840c6f126660940a1e36bac7859f8295e8588447ba8758d0b0547)
(k 8 13 0xc74c80bcd69191679a0115e1105b7f93deec4a1b58ac604416261d4bade0685d69b5841761ad2171e0a058ea3f10142ccc6e9280a171e7e721badfe4f7392cf3437a3ce41447b4cf80c83e21ad5758f3f0ea0a4957a3c02bab780a191a9f17756720c9b637cb543ec6709af89c9480087fe64d33e46b3403bb008c78f909829c801991c9a44ae6a7c31d064404a4642c01b067225d56148689664671dbc3386816af096656a5780216d2320ac141925398fbd))
(k 7 13 0xc7911c58e2f0a01d113f1a52b1540914c2f0a154a48f2ed84e42c4784d7b38b3219480b270520b094292b0829b3c7190f17a0961425bd1719005928c88e9923da646f4ac63a64d231cfece4270d88faf23c2c04d60c088e135af0bde1350b0109256af03f13fb6ff498029ee009a859387e08d9928c87cf865550040155e5e3)))
(br 159
(br 155
(k 7 10 0x2211c065601da859660047525bd47314fd9c15c783f238dd0db3256f4306f9d17158088fcbdc2c3f8f02dbf143782cfe1634110a51c3f088da8e1fb7e78a756e28e2da4336c6b0d6a8d61ee5292b3ab)
(br 161
(k 7 11 0x3f0ac4635561050dc4002861733baa38812e80d7c795e28e795eda41065d7250024a34504b37d2b11174235e5ef360082140806bce5ab27086e5b31f8751f31788bbae024ade28b140044f16ac4107e8209b6944475c88e223fc52f79b08e4a1aa041f55e8082e7e121cef4223fc58d0b)
(k 8 13 0x166a058788d0b14e524685879580a5551a166f0f0acafd73783607a8089c2cd45c171a49a3fbf085bc0a44c0fb8b6d2ad1a2e160615ebf6020b938fa0b8b37d2b0b00429170510b6b80bed79a881250021e20a544da07bded9a040be29b4fc2c37ae8166b5e1e2688e022b2cc1747250ba035e1f6f45d1fe281755513698a296cd0b731a16071e199540b3502c221d37a685d08939346a0147e3)))
(br 155
(br 184
(k 6 12 0x3343dc43f3f1694901bae37c0ade92804baea12839d501658f02f52480f76b7d66aadd405c51c5991c19cc93afc34159381e2b693f11109a3b49fe4a1e7e4283d9449006040d3f756f)
(br 164
(k 7 11 0x2a39110fc4d4709b560a9488df87e0084b320aa68ad1e3c2682a1e7e5984a8eca009767e1ace42a9aeade00213991a6ec6fa39583586c687cf80f3f11c7f1b0a00eec47ab59c3c332380cac4c808d2b3152d67f774e13390267e36a3dad5a018fd320f21150b)
(k 8 12 0x881a16e6da2a1f852c20440b3fb98d013290f638511c0601898077600866260fc4deea37d4c4ea90b01666277602cccda234daea0b8f4d3f0fc291f87eea921747e4a1f935d5bc184fc6ccc622046ecd20aa6861cd3b411bb0db300421bb0311a61a92358b1e0a8a51eda7e161e7231400b7b149456ce058423ea5991dd44d10a161e7e1582c7e2231a044a5099222b0d2574e1a66e33f103f2500cc9346ee36f01ee4f113719496647374fc1f8043d54a162b8f615b)))
(k 7 11 0xbd33c516297b98482308046f25106bd0e94bd130ab220c34a1f3e2184fca5eb39b958b60ad0c3d1e4b89bcac60021ee0d2987de8a811550a8471cebcc63eaa80a183280a38017d067c9632911e5067af771542667270941488938639d4d0c6291301470267301095be3)))))))
(br 102
(br 214
(br 159
(br 170
(k 8 12 0xce9ee0fd0fa6146b3821a352c6f03b3a7bb5ba812038720726f6234c21e1846b7d0e45c3d0cfe05d841a81d9c071743468390f0321e536b2a86f943368bd38290b8781a176f4f775250070e40dedb4529f5d6340301ccefee1f6369dd2a217fda45d1ad7fd443385c3f42fb19c4a015ff4f775610b02fb18406bfea2161457fc86d221886078246a338e414bd5f415416a4250f2cc550135292a44a09002166a06d820a250f6114a170503752b)
(br 176
(k 7 12 0x40c8e2e82b0f1103c170303d4d401092a64dd4e303c5c94a4470131c953aa1e226929bf0174eba878241106faaeb2600c14125602e29e705ce49d9b0f253b04b93dd033dd937500f038bba89d0b86617390fdd256f13a276442e51d53b00c0f70f03ff01031b43cbec2a5d43df549d27c9c61eed23a8d2bfe154bfc555f76f70d722672a87b8ce175f151290b)
(k 7 11 0x58aa4a1e16c95bcda0956ca437f28df1a34856bb0337d58290b0072911ab9311c160db3e218b879d8171ae7c64b3ab2914cc5218bb792a58a28d5691c324ebae824709d918d19db73e6c2184a12cda0878242b033b1b48e62a34a35a1608ddd0f256f37)))
(br 169
(br 127
(k 7 12 0x513b208223b4de78399b6120c21cf8d7059a4cc2e0a96e32900352cce1cbe8074a0a661cefa86bf13e1e764aea0faeb1a1554afaa2171e03fda43304872a503fc36321e0d81ba801028e7259f0f0189fc1111d4ba2eba467ced2866e8390f01ba86a0450fa44b3369613f1)
(k 8 11 0x1d20fa1e22f50bfe27d21602628a43f19d450dd1e304fc51e161ba3c943f1478a4a617670013f19d830f0de32c5478a2c2629e8ed07892a0c3f11d5be7644830252ff550946674a78c13e1e22776b34eac079ca7d3dc03078530107fa221e4d6b1449f61468585301052a69b560a136ae4c1e8a44d4a079c92210e947d390f1718ede098e4a421d28fa731ea618435c7a1b164447c688f0fd430f9f254b))
(br 129
(br 155
(k 7 12 0x28a7b8c858780c80f14c8ccfa34443c0b071067fa73bd83f830fdce6d288ca342c064c1a43c0ece00eec1e073901e08839c8170f673fd033bac7c68580581dd8398f0f7b05122191700b193f04fd193f119f0641cbbdd8322ede1c8308f4e776ec1917087ba11fba329ee3081c73f687e2eb82233e1e149bc0b8f5325)
(k 7 12 0x2985c959c0b06d753f14792cf80bee9eeed3d9f2987ee7528bfa7a3ac6e09282218444ff4e70b993825325004a616ce6e0d404114507383c45ea16120208a29bc187a0304a1e091bd4c0902818de1220a8e16026e01edd4301eeb1a32530bb0b05038f7b))
(br 119
(br 163
(k 7 11 0x4b1f884a0523eec2b6ff0571fde02a59c8de3f100325dd9ca7e3d0c369f884a1582c78de0ae7c021c829f889f27c0a2f4a4f81434251f414e63d0dd400bbb36d53b13e052b10d2c0ff10f9c04fc4441b5d4fc43ab6a3403518f0b)
(br 155
(k 7 10 0x1a4a48610c14e41c821dd9f88ca7b839050e400aec65d4fc445ac0c2733e9ee4fc981f63e346b6139050b08601ce53de7c0160eddbb00e3b619f39052b01ad36734d3e7a0b87a37bb4f8c98201029ce02d49be229b4f7758376358c28d2187e88f7501c2c61dd2b0dd613f10580edd3b119f3925)
(k 8 11 0x619d550aa0b98412c784ac37672ce1580dd9948582e8d18376724a0daeb66393f119d90572234c94640fc6759e7fa25a5003a520c04ff453250363256261bc0dba808ca19b91e3d052c202c0775258f0eac2433f19107e33a0d4042c57064786f6147c980086c449ef3a7e204222dd0cc9eeea7e2560a901930ea360135290b0076ea18da489bdc6f7a943753f147852ba9f8a3c7a17cb9c3b75a92925199f)))
(br 174
(k 7 9 0x11930ec24041d80959b8dfc619f1a67cd822766f370ac6f0882e5136ba8080200bab740cfc5ec8d5691c0312a4cecde003260081bf801037500a01931101421dd8ace4ab01693f14b)
(k 8 13 0xe92441e928cc6c7bd8456111e0e1a6fc1ea3b00c2eec1446aec2ede4782d4c952c3f10692f502353ce326e048028b8480cfc4190321777067741c19167ba2e131e3785481ce42ba50565f6192a40e722eeb1e0f9844038487206ea7e202f64f93e23e7c1e4c072d6eaab3ddd828b31906406c884c323fa334ccf80bbbb79c928d2558d33e1f6ac8f7b39050773f262982e32044667c6f3925014b43))))))
(br 207
(br 194
(br 159
(k 7 14 0xe43c06da0143f40781c16745c9103f272915f701ba75b0bf49d2ff917d04fbea7c9be43f41ee9d13baa723581ee4fb7c87e8bb3b234a17e83c07916733106a2c50d2679c99b090c01b98e5b52c5be3)
(k 8 12 0x943632206ed9c17eb698c543c2dc18ac09465d43685958b61a80b072519c7064458348b087cf862ceadf1926289996c3920d6c04150064c4a0e444d20a1e21463c180c980231ebe14433a879297c82593014567392878069312bf802bf15b4e28695f998e79324dfd14756d3f0c2666d10602b6032830334e28393484b4e32a20144a7241ccb6c2800ad21fac6458d21fa338a0c60a66e36100d691c8ca880a15055cc05396d0f0b4b))
(br 159
(k 8 14 0xa00ad9b415e775a6d8b15b8a8d36858af05c96341cd6a1b7a583fb26b59e8b8d1cac38b4da88c3830063f05d6c580200d58fdcade0069f3a3378a005bc3f01cdb69b85689d333927d3b223ee09d4f92c886ee6094cce43c0e4ac140c48cc8e64cef5403ba83307dd092ea9a3a8c10382aed78721c8deeca6174861fa2e6e9d4755d9d256f004060f880f0197f89301c8ce8fbb68af4880c7cc8e2890c5287de4674eccdc6628020567379b61)
(br 174
(br 146
(k 7 11 0x12c1f8fd8ac240a8863f64a9d274fac52b0f0f686198847f3a0600897262d90602122ed2cf606fe10625994b2ec02c512cfc1fb2515878886d0f674e34101e235017d1f84896368a8ac0dd42b0822ef656a59444b610177b010dcac014bc569)
(k 7 12 0x12262b18c90f198d28e7a1ea353b9e0acdcc54bad1935a0a2c94b3948992831ff9c73a7b86718193ff289b856b0df50d2c55f182b57dda5b0ea9d8488181705013243d5be30c50fd0ac2203d425d4c5af4f1d1002f62b3b374118e374106f93d379d0ddb73e6c8b4b80f031743d4960969eeba02f380d79c61fa59c601664729602fe699c64b011ff9c64b77051014b15756f))
(br 184
(k 7 10 0x7d4f9ec12914fd2c610042e6d0fa038ef736002c6f6014040977614038a1285cdd453f4b6f04a32374ea4b3e1221f3e56368a8063b8245c018b8226907017b007e70333f0fd999307b7fbb030fc257d0057d0fd112ec159f1f44ccf9fe87e9760a8321fb3e4bba1e2ec0a1e013147b3f33694b3f1)
(k 8 14 0x304dd9c00914de0c63106026ef615f16767391ac5996f1f888b194180f3f18d0b4b0c13061464ce1e03a928c9f889d91294d5192504bba8ac21f3e0058dec37e48256f08e284901039760616046140237c1fa6f95846edbfcc909376010b4f71830a6fb06ec0fd03f422c33e4a0898ccf569b584143c3783fa287e9f8e299f1a0951584da7e96721d4c55d25cfc7e21ea4408ed10b9d911f79b412752e274f4223f8dcf01e01128095d6747dcec22b8e5ce39d002ea251f75d03cfdbc1c6163eea2718cc058fb9d8447f3a7e271cdb082e5138c978a20d8c7197ea9c97223d8bc35b)))))
(br 159
(br 170
(k 8 12 0xac25aa4040f3e01da4a518b36430d077160a92cf6d672077619cf60e10da48d0b1a416d621bd81da7bb9cea0f5e0210c0c66012b170ba436923486ea2b1d42b4718a51a542b481701030b1d41702e36521b4512903f50c5dd406bcd41c9c27b25cf838ce7bbb0da162a40ed73e831ec07018d5d6ec4fe2803b5cfc880e728320d9d3dc064c05dd51c51205ce8603887ce7603aed78ea11dd401d7435325)
(br 161
(k 6 10 0x6761093ced31867f14010ae7d0f5400c18db565285c220781e167e4e9dc6c5867016bc3c27bbf808670ca343cc527b8092b78153760ace1e3e8418d6725064ce83019b)
(br 176
(k 8 11 0x358e447670882505c3c14568782e4b3e68809f8ced30081f3e00c1e0a2ac14045c07d68cc03078b9c9dea8ce392ef7424baa68ea02aed794a1cdd94c06c88e6742e9d4d41b23473821e4280aea0e2e4ade07c40d1f76d14b660114ad667393301693b3294ce0a0580d4cd807cf87d906d227d52fa129533e3291d90e452d9804a539330347224eec0f3e1c8222ba50500d4b5853337180a34dd94ea59c4f8d93a9f2bc17a4348280fd4e859a8094a7d2ce9c0e0f251729)
(k 6 10 0x16c27c9f8355e293e87aa02f5a860022e4b8ade28b140780b4707828945e362c1900c17c3ab0d62505c4465446969832725583e7f14a943294b))))
(br 169
(k 7 12 0x23273e150347200129c79f8300412948161db82524b8f3e32150f0128c20272c5919f0dd1e32152b0344d0947dcd0f1f44507e69588f8b0ba0c04e41700f178d8b0aca6410b90ca454933140447e2834949324d160c0d0b8c57d0b8e40493451f42e4a1e629140508a1a7d25110fa4acd0f2b9f4b19c8a628f419290358b233a03c840f4983d3)
(br 174
(k 7 11 0x60c2a4b82b3a2bccc02578943eec0183e304ecdb6b19a65285c04dc078c82a0605d445480dd5b404fc5ec0080512dd9ca19447f3491b0a0a8784464b3c831a008e544ee2c27c9a58469c506472a2520543c0200a7202fe05405d5bc46b14390aa187846a29f805fc056ec0dd403934032621944738b929ec3c440a878511701693f14b)
(br 184
(br 155
(k 7 11 0xd53925190d31e0e0647f47f08f387e28f390fc5a6ec08b3e4a323795f1e0e4887b390e49466ee140144b76729f064051f494e42ade0c854a4190147bbb390a8f634958529f42fdbba75259f3f10f00cf3928163c498c8b8325284a33ce69094256f1ec7d258f094f67e273761c8d59109464a4690ba3207931ab2256b5464963c129ce221e693f19f01)
(k 7 12 0x2361401578024a326e128e617eb54c103e392949aa7086c3f407eba929f8cf8193723c7e2012d481c36ea327e21f3e5604a03034ac3e95cf879f8a3c541921407c464dc39c7016f04e97eb554a1901c79b0640e0ac54321e296ec699f0645c04fc41a67c1d0a28856079f064073900e0b4b762440e721917018f7b))
(br 189
(k 8 12 0x2b07228c101d52ea7e23042b1fda92925190048a0220b2901c7830f0e9bb3d31e448a0eada7e2058471c3c6d3f7b05c8a2992845251918c8d91022dfe22a7b88a4a33765782c222992839060b95217192504adf8f0700b3a828963c21129be17537612a29f8bb0b2ec07112ec02169ee13ef7c1d85e68dd1113dc2eec843a87f80b61a9492141553057048b14aa45f2469877415c1bb02c76610ad4f76b199f25067888bc686ba9611ac11bb63050f4b)
(k 7 12 0xaf05f0cf8c89122dd8328d0f7b122c205e28bb5299c3cbb918d18b3e33aee34652c630c8830d0c5634ba5036162502e029641e98c8c731e942b06abf2c70b57e2c184254c989ee54c9f68c717dea5adda4a06c8b065782f8452af981fabfa52b5929a8351100352160bd43fa4f71d706a495cc667c71ba9a53a3ff0d75f8ec3ecbf1dce889c6ea0b6d150f29))))))))
(br 95
(br 214
(br 82
(br 159
(k 8 13 0x314da238932969018c8d2398d0a46d75ab4b00d018bc183db9e28a42eaa0175f1297500c4c1705fb2217037bab08e1f205c941a3681f22e06de27c06360b8053eea4f87948cde86a0906f8f31f52ff8baea06048aa0d0f1540f39174762e0613ce3dc760983d7fe745487b28e30b8320d1cd394a89080293ed34a444032eade0fd2fcd68eada288ceea6619dac2fcae9aaea1fa2e8e05d1c5485f643897f9ac340652d2c2018da0faa3dd454d02328038f3328d8daf6338aa670bb082eda8d750e42ee905c6a9e6a28e02e1fa1eaa50a5758d288670d616b698f)
(k 8 13 0x1ec2502f22df3d84c152c108e829c7817cd5db09cb38e2390bf49f6711cb08c8691ac1875009f9a4667c3f7b0f469190d29ee2511e6d6105394b0f004b569855da81e27999b48e869be008b8d27a69868ca5869d5e28131a0b8c9b60f7628331a1a1ce2d55ec34b38c5530bbd88f3f23d328e47b4a5810878424a7e1aa39a4667ef42992233b239c440fc60cdf19890daeb1e7e474b85))
(br 94
(br 146
(k 7 10 0x5dba878c81da50795ec8144daea1e322b9f0272b0ee019119437b06419851573213f3832d2862443556008021e4293986511d2f1738910d1e98b56d3ca11427fdd99938860297e8ac2d20ea4ff3322b08514f3115941fe244cd8e6d75e51d394b)
(k 8 11 0x2f4ab7391a72694b1ec47379e718a627ef4ac0e4acf7ca1c9a6ac02a7c8c724a97168e1581e2b9f11cd20692217256123718c506d58c7abb50d6450d1dc854fd253903b2605694b2903cbd2b0af64b32cd848c0ac2f177af60ef18858d0ee4a323294794e503bca1e86ded58860e50f0c3d21de8132789c821f38688525394561d51561a184861a19e7064bfab9910a1925390751dabb5294b3b))
(br 122
(k 8 12 0xa6810a64685472cc08d84967217cafe651cec23258ff44b2cc8eacb37b1f511423259ecbec12a690a8a3d92cfc6b7efe1facc2582a383b875ec8f4b3f17a391192a3df80f11c08faba82799fa588c3f00a1e238175045199f0059947232cc3d0aca4f8064625c28fc3f24c9ee211153cc04edfcbc425c2a0406c943ecc07cf832f60431777891dc8612c287e22539450650a1d4144a720c8d6170d438f4b3fdd)
(k 7 12 0x259fdf825b0996f40959919dca825750947ec25866f446856502b5d69005991fb08c1227d3f49411a7983c41575d44b1233e7b00d774fcca5de84b33718f607885c963c8c2325c2b2df81caf64b4f30f52177c7b6f84817479192ba9c6066f5ec1730a3dc646017a4ee961abca19bd2b653b47))))
(br 159
(br 176
(br 82
(k 7 10 0x550aa52ba4f923b24f828a7d979999285206a613c45ef3635948d99305d7a5d034f87ee280094818ab1c81d69563e89e33a7266e32ac0fbc8ce8bea86add48b4c0197f8d66acec8dd8ce360073a6b399292c735582f3a4e67050d)
(k 7 12 0x28d2036b00f74969123b2233a29d221747155221711250226a02b4d781fee868bb5e0cefd1c04b22ab852ad3a1ada09644cc466c0d2933a10a06bca440d78ca8e4ea14a70f76aa4a182ac3dd25a425471a40547af5d710a725470953623ea8888f5e761f9740341485253fdd09247214bc4764aca374140d42a688eb32e92ba8425daf6f))
(k 6 9 0x69c900aa9487d0df565591531541bc3f646ac0c29156e92343f40dbc5ef40396d29110ad2b42f14344f80eb4e485170fd834b))
(br 155
(br 189
(br 94
(k 8 11 0x1fb646d11f0c6336a788688a47251dc0a2d53c41f602af8868e54f51caee40a29789294831e29853c4490151e2c198e8042509e26140a0e8040a5e2521617c46d51394d672a8e196a0284a9f70a05ef1ea0bcb3a52234356a46c28770d128c81f60fdf3e741f828472ff89c3e58b005e59d28805478907f88eb31399837f93d5dc951754ec628fc7461a180fd4ea78b0f15a4051161406a26ec72a7a8769fe0a8533273f1)
(k 8 13 0x7f4c82c0c044ec88140b1f92c28238588e3f1e5331ba0b215980bbb02b48783fd02b782c9f02c76240b331bd14fc452d6240fc53dc2ccc53358295e7508a9eefe27b85818095e1f89bc890185908fe1fe25bc468a6242cfc2198a1aca0b47850fd0ed762380c473b00c2ef4058e89ef763482879583f8af998bbd428fefc693f11d55e1f92821851f978b78f62b0de32e5428fc9495af3b77))
(br 174
(k 7 11 0x42d780a22b51dc0ad2175335e428cb32694718c7a28a756a6929118b1fd66328ef328e3bd799e1ee180599112ee3182b9ad4a427fbb815ceb5d5113b0fe7e112ee66d20046399770787442869388a3369113f10f43f04b90c5e25d489af99776f)
(k 8 12 0xf43791a167e1fa1be4d5eee00a7e470b09c8a7e2220360cb5348c8ac318f4753e0511047653fabc1902f8b06161fa3f84a18e6626bddc12e3893128ca0e64015b58dcd6a230a5200fd8d0d672140bc281799770d831dc37ee8d7233e148996f00c664cc28587e844b7ccbb868c85ac59d82103239a42c455ab79ede83f0d27c91779901fac602b48097544464e60ccc9d9484785710450fd3f348053f07874017393922c369113f101e011ba7f0a1fa126147eee428178977996f43)))
(br 163
(k 8 12 0x1bdb58c29b783ba7c6644fc40e5f52220b0cde9b17c708e3b9b15a9ee916f630defe6918c9391113f1014302205fa1fac317be2811450bf52e66866d913f106929bb99837e28fedaee02001419b171163e5044451951c91692b07266559563a0e9ccc81808e19ca4400f0ce44f8e466450c2b156da396bce40e2cec4f8c98d562b6ae5c0258d4d2e014fd4aa024c84f73901038b0b01ea8a1d01713ce4664740c129c8a603997700b03ab2aa342242cfe067791016fbd)
(k 7 14 0x1a67ca0534e4f331c46442e846bc9bc71711d5e1ff85b1c28ac018e87d0a424111fc29280693044430a4e3238886c6058cd841d04615b40584a171d9c3c4286fddbd2701aa724a8e760e494d21722560813529830d4691af09664a057bb823307fd3dc1a25498166a4e321f3e1dc0a0215fcabd0155e3)))))
(br 122
(k 8 14 0x777a4a4608d742333272106611ae939a8298299a68bf1d0d8cc27db4d6d7425ef526637b0babb254b85451768a016f4c64e014bb02c4939768a967e07ab7c62db18d35b34f94dc72bd88c5c1cae8bf68d1d4031b929ef5c93018147cc931a93fa0ba3ca85bb18c850b727322d93dd1272960e7ca5b45019b8d60c4b05523259ec0c8a361a8cc02a2744194f30cd122a064f7a2446617368180bf626440decc60da46066e00a2539034b5301)
(br 194
(k 7 13 0x330d71c19823133ac6578b66b3e830a853350aa5fa2ff41819185dc28cc84d201412df8ec17120599939f8923fd57894089ca16ec15318078e0ff19ccbb8061adb58c18c2c0ed4af0ee05490c6b71233270a692af0149ee160672224890ff0b6901126221da4ebd152c1dc0a02c61a405541aaa9187722d782201695be3)
(br 146
(k 7 10 0x435b025b6f286686924e10c048941816970a06690fa8a34405a4489fd83f9e57d38c48ad9fd8b6fb561dc03caf64e2208a9672e509de542a5c6833318bf27048bbd84e33093c31fb454b433f)
(br 162
(k 5 7 0xf646a591ac75b06a036d2304bafc70031f300603a35e496d43)
(br 82
(k 7 12 0x31bd84181808fd2e141fd69184b1912c69011354c00e881e28037b12c65072f7a09c3c423030b6230081e8812e144606420cc9c3703013b0396d4b1b9f8e389134351f938491fc486a3fd1095b089273f4b06ba200ba24e923f01033014953027ab0060c8c139f8764231a5c636d09ce413d5c880bd8218d41a595a118048f9996d1503bd8b)
(k 7 12 0x3349e50d48a116640c2980e6526f434c4e6a34d6d17444d13a48887b63024dc22e8a5492967e11825cec8de944259c823ba91e518ce3318c80c1157a5a1812cbd01492717ab61272896b6230da4f7a064205bab934518d7a3947296f64e2203b12454b0e57b1d049b9f83e8f56d1468a5bb92689738835b5e9e8084646a779409bd03af8b3b))))))))))))))

set_option maxHeartbeats 0 in
theorem closed2 : ClosedState (140 - 6) 279 (0x10040003100000000000000000000000000000000, 0x400402000000000000000000000000000000000000) :=
  (br 194
(br 151
(br 179
(br 176
(br 217
(k 7 13 0x528fb811d4979a976cd94fea8234f9aa734e3648cd99f1a592d92f30114702da61cc9856a9c839565fd004690704e4d29fb837c7c43ee726a118730f821966b3e2ff1b1364646b567c8d4f8c84380b513f71f126c7de9c6f8c997365fe720e0c8873326c14e4450fcfd486a330740f349c85e6e963d4d5528e4d92f31f9)
(k 7 13 0x2f3392e5aa17f873725e62e0bcdc4720c9963f20a34e7ee721e40eca3987e704bcf64db11a7f60fc83ec5fe3e2db7d2e464b99b07eea58fb17f9798bc28b9830bcd0c8357b98972f30e91c07afd91cd72af5587ee5f397179f2bdda05ae465d7c7aef80b0f2be14741cc295233b23482433018732c971f10bcc9715db175f))
(br 162
(br 186
(k 6 9 0x14a6b1c8127a9f05d07594c6e49f069a6bceb0fc83f78334dc82f56903ef25ac2c7c2f303266d69f14c327a021a51c77a4eb874b4dbdc883470d7821d690b06ae1734182f30169af85)
(br 206
(k 6 10 0xf87f994ba5e217594ed1c310241d4d49970179c2b4db81ff06b298dc869854f81a05c3e15f4458f81f92f1104be3168e0683db985692f313e42f127caf885f75f1cb01a1247415f0b)
(k 8 12 0x2388edf22e4c41743ec2d1e8c310bb160b474117c02d05e4747f058166202d05e424082bacb160b474910ad2215a6dc6216ea38f11dc5a3806a15e47405a98166cb249b96f2120ec02168e1ac3c798569493f90bcc7d194a65e6d603ca79a093d0542f30cc7fc048303a5fd7e694c120e46be2bc8f7e2281c0b808d8bfaf2fd1f347fc3157ea86a0f0083a05b28fa9cf88bcf02c096688a419a41c6cbc4024f4fdd9f7e3e1a15f9e2f8786a5fbdfa703e0c0eaf85e7b28317f8d96e5f8bc416f205a381af0af8be178317d3e2f3d9af070befea0d05c356b2f33d85db)))
(br 171
(k 7 11 0xd90bccaba5698b805d46bd2e3f2d314c1f52be3665ca51712f4ea91ff0c9521ac5845d29a8ba9cf83e4f10e3f2730232e2b0fc59fc85f179c3d581798ff68a68f5df0bccac2f30e67f239a88ca08002bfaa282322f3171345f17980c3859e89a00aa69a1d225144417f46544228c9bea605ea661657161a544bf1bdc1ff8ff2ff8b171f0d)
(k 7 12 0x1c83a1a1e808854f8788535af0bf1a120697c743d104beebe03964f80b9f3a40273be2f8e8721c8fc58353917c061d4c42ec83906a081285d97932c0ddb079d583911435047f241363f70707c2d285f3853926c345c0e9aa0a0125307db5f230530754b4dace4320e82e3e0e8d83a920a60e3a09df0d63))))
(br 164
(br 112
(k 8 12 0x150fb2ad7c6b48d559fc9be8534cdf2286cc8352297d924cc151f0fd08d0fd20f2c2c3d40597e22216ff344f5d05dc606a2dbc480ad4914927f218893be7190e2e6a19afd143f47ec640fd9890a0bb8c66dc851e8596e55832167f2ca18d576e20d5796175a05c543d34c5ead3c04ab0011ff0a866accc5d21ccc65013d2b0620ea902ba9870a90a03ae17c2c7dc004d41fda6aa1c15260e75405808c8170e66be6d361)
(br 110
(k 8 12 0x2c11044c6fc00aa40b838057d42c23ce03d5f5012f10321f6cb0af6d5e0bbf2487f883059060a8942c3f6fc9277aad3c57afa7c3ee2a57c9585740f4057fb64f8f48735a71046a2e8058eb41915d0ec26600802cde90058901630e47343a0836870d12838321ea0e1cd45c21f345f2508df8113344abf0ec352ea54843b082adcd70d8f404c44eb7b857b64eb6d843cc3087a569fa02ea47a27c5eac3b61255d65)
(br 98
(k 7 10 0x4011d09409b085a9802009fb80f1fc06bc010063f40fed0b7303c0582d4cc8487d3f70030665990321715009c8f80eeb8375e5f60887ec5787e8c8aefcc20056e360badc723aca8a11403aa158042423008054f8981baf1715532bc1b7d03e5f24f8985c544f8da291a91011920c41d79c866013d8735)
(k 7 11 0x25008b8f83f66b80a289700832ca8b6e24a98458f317c0b87ec188317ef18d560bc1ed97d88385106030e1910e5f68b6e30afc161f2dcd701198c2d75b8da2aed78970e8250ad4a9a68016530853559c8d53c1914df4191db52175315bf1f0558e6fc741ea43994076c5580a780e897579c1b5d614511))))
(br 173
(br 99
(k 7 11 0x130265fa2a17e8c872130280cc186e277c0487f826620ca29e8f91a6482c049fe8e898832ff01dcc44b24165fea639da889df1fe9fd47fce43d066261704c131fcc5d7ef7cbf4543c1c8261d2ff3fd06c5e090448998b483ed4141275e24af3101ed6130e87fc9817eafb8c80b69b52bc5f7ed2f3323)
(k 7 10 0x4a484c09a68240d028386a09a68d612fa361a813534d2a42454468681409dd8668904ef8a9136f9127d1b0d0261217add9e8a81e9cdd83dbb0d8ab4c06866c11301b9236ca30df8ea28f80b84c148c051795ca9188480a1ac148c13571b7d022331d4502fa90bf44c0297e8bb08452d77cbf4a92b86d7c73099ec08248c416822fdf53150f))
(br 176
(br 119
(br 197
(k 5 9 0x1cc8c2fa1604858d830973157982a90b5f5a8975f5305e7269f0665fa8f55f2f15)
(br 125
(k 5 9 0x9cbb64c41b028886b051b2173e5efaae01b05ab89b64c4222f9f47d132f15)
(k 8 13 0x54fcf88026600a26d935e08d957337d04a3a2f848d6e912e68739f1b3fb0d952ab8d804fd4088225d9717aba282f572942a0a8af5d27cbc693b4bc155df46cabc8998be9f02f899ac17042f0d9da0a66ae14e7c0fe89ab93e1dd991054cd0e9c926ae0aaf82f39334366b3e7f6629e20a92e2f390557c3904e0d4a7ea02cd49a792282a2bd746905570ae0a9f2f33364d60bcc5fbb25f705f5f107ee0899ad5cc5f6b42f0a82f0f309c197c008946b199791854e415066166b988d6223ee02836153327d14bd5c118ae36fa0bc13269f15d9a7)))
(k 8 14 0x13917182f3191713e6204ce4cc9f27cd46cc98d73e4f9a98835d2a1c02d21d0265fa6b0069c873f747339127c43b480501439fa8d9af9f351706acd06bb22f5d334448733472ac0b0701dad261580b82c38599b4d4918bb20c6e7c9f0642f573f5457180be7c6497014bd5df407e4467c56a406c64691533005e4928c8d28315df171f2ac6086ebcccaf4b95e5e2501b47d92bc224a2f071785))
(k 6 9 0xdb07ea38b8010ff3e816058094a362e6a2288506cd694450d171f02c00cf81301398927d143c0561a167a0d3560b3d05111a91377e8a1a2e0f4cc1e85d48249f2f8ff822a61e2ae3)))))
(br 156
(br 173
(k 8 12 0x15c3e270062fd0f32c321e97c4c0ccebaceb130f571506445f283e8c2289ccc27051304e02be008028085978c97f059880289e486b8919111fe31a4198093a6a4e4e81ae613f583827110161263460249a2a017ac07ab06c03491a44c2c046b822ea3f8599b8c9d7c0d60a12621cc8909c144c2d355c04a4b941e098249d0fe1196730503c4da63624d84a60daa40c540a9199d8b6f132c72d613a5fbca391af2d7c052764c4c04bc1304c0a36098261a032f8a8224e0982a135f011f23)
(br 176
(k 8 12 0xbe02160ec2c136161c4d02f923e46df024b9423500819132e48c1c2d8b74a15131f0b6938d0e2301f9bbf0fd8be5a41507c8c1507c8e6d9407ab80f03c3d534460a3bd705f2d2032bf42028ed6c24230a8f859894212e13ec87ab8a8ab078709cae1885c1c2dd3a8425171f2311364191155db2562f9a557c60d267560a7336939296ac032ae4c66843480ccc8ab70e0b80bbf99997e807eeb9997c8930f0888a9a24c3f4d21107c41fbae66fa01aa43e162a549c6a9d705844088781606e60543c390a81ec9521113a66a975930169f2cb02cba1fab969232f)
(k 7 11 0x13af918191f5180b8f8fdaf8a808a785fa264385f01698d9d887136982666af8087aa946408d184c05e5fa060ad332c31cf6181f3b1f103e760f52fd0bfc2f500e44bf5ac057c8c098d8004ccbe94ac0310b09133d0013318978c8191369c0c31094f875ba1)))
(br 121
(br 159
(br 176
(k 7 10 0xa91110e690c67fa135262176bc92113644a620e21e2406c4e236679335495ea54398ab8af3b39cde088132503626035e760050fc1a7d7330c6ab1770e016bd7a900207804ff44baeaf312f)
(br 173
(k 7 12 0x36e115495662196c35f51d5a4836002f2af91132ae8cae7f20081d462d8043a81b495fbc939980262be1ac343154b9abed836008020d070e6025e2607fa62ca1ccff46bab49a3031c90d2a462e6ae1fa6581880d5dcc3c9fc5e83132be587e871798b01b3b0304cbf96178360e0173afad)
(k 7 12 0x15604aaf31910020333156af012998ed86201d7d6af832035705e076222b988fa5eb6a21e002222faba91fd5e35d7cae92003075a1f56d06a25e0602f0fde55303dc20989d132f0103d413a52513a9255a74449d6e471c1aead7d3639aac320d60357460af732f30113004a2ad5fe510e020e62602fe00838018721c1301ad2f83a1)))
(br 147
(k 8 13 0x22c18d97813489799883172a48a835580889070a1d9520af67ae669200a2f969333108aa9014285b55eb99978a9572a4e7452f11611527d28e4404915704508abec4be030604a0c7d04d58017f578ae2229cbcd3a7d2f515bc72a4b72cd5e7606578a922808895f076205ebca757ada783096df5155226818cd5ef402557bfa88af014fe50bd846400848a30191064cc194d0665ec356294ee4fd74877517d2bcef12262cc4f2f331905f8e1225d56869ab65883b1106fb9752f9d1fc012f0d427c4808bc6ebc0bc071c2f4dab83a1)
(k 8 13 0xa9752f256105c97c6aa5867c268089417b09529e374216666fa2a5846c974557011d92bb098c9c850080b80d58ed178ec0476978dbc80bc5c04df17898dd7d08c75727cafd217a14320cec8612f9f01fec77d571b06c1fe86cbdf44f2f916f631231cbe7c043c0c3b2233aab0ae2dc3ec4c71216c471de49c2f00d1fd84cbd6f1c3cadd881ccee3984610c80e9c2dcec88308d8798b78efa184e21ec6ae8b06007e8b8d978781b1f5d43c5487d1ec84d33014a91b0f2b317ba9987ab817dc471130f5763066455b2dc332f05e6606010fb113c18844ad499757bd15)))
(br 111
(br 82
(br 179
(br 196
(k 7 10 0x196b0657ca10d21c0345df4175f23831b2063d0683fe1f103e3e35a07c45ebc0b919daf8a9920fb24fdc1335be82632ae0826089b487c55c35c695c6b130545713b13f70e6de21506af8ae0d0833b42af889be81f1d934dac2f88f88de25f1c30d4e1c15fd13195b)
(br 176
(k 6 9 0x508731707e507b220c5db27ee062ba85b2d605dcd0664a0c7d421a358d6265f33e8db17c6e44c2e2fe9ccd22f8ae8f89acbcd6c0643f650e07c4646b0da15f)
(br 186
(k 6 10 0x71359fbaba84179f782e6b7fd488735c8de27f55285fe5e7de2e0021e35690bcc35bf40e4b583d73419d66bc9133f75b)
(k 8 13 0x16c042a8200e182f32f802718317c1e011520e470c14c743c02008aa0cf989fb1ffcbe4832fc3751220f88ab7c81f1178d594a6315cb014b61541650ae1e06d081a6c9ac64c33589ad9be50d98e28500a4d587a1e8fa579b2765e6b61e1e9deca3e2a7f24395c608d65ea03b30d6c62f31c57d248c0317c3c5f012dc884d6c81806be1e80beb9799f56cbe2d80f643c172f87b0e0277a2c7a0bc45f61f52ffb4ad8e21da087fd7c7c576c5991a0cae0be2c65f23294fa5fa17115cd60d0357e44736c858f7a2c7c347a019da1e0b9530e021f5f15ad))))
(br 176
(k 7 12 0x1f284460e0f93c0f57046a16b2843443d08d90723030046c9dbc8d56e9c118387c5e241187cd41ae8c8d8c5f3642eb61e21c1441d2a1f7c875b03b7f5875fa13116ca1191b24e2d8a36bc97d01ad6072b966012f732301e0a07978be3e2a0bf57422b91c3d49560547c340e60a2e2a0a8f8e687a15f0c45e0a9cc5c871ccd2fea1b135be3)
(br 171
(k 6 9 0x2a43c76af9beae1e95abe3e03f21fe0fc98af91b186a6f8d62400d98bec01690ff035475d34d48995707b0e9e637a02eb638af878b612b85a22f55f1fe3)
(k 8 12 0x5f2bde94b4306118a309d083e944e38d166ba308d7c2602c615e0c31328ae7f204c625e570fd195b02f85e7f13e38d0a113c71ff8c656c570465b8d00e3802e5fe0bafbaf808c8261ff4382e4289bec6d0c1a884e1cd6f8c5f0a365b328d258ca90040f1c8c34a0c41e3f0d2871ef1c5ccbe4a288a3de7341ac54628af80d08b62f8a5a35ba187ab0130267a03c7a18303517875890673106634a1cc6a630f423489c13870c5660f04cd6170173e35b4f))))
(br 98
(br 118
(k 7 11 0x1c620c6e853c23037027600a37ae70b5db34620c16b5f085bb23eb3606f5c2d1f5995d611a5c29905eb61e1a56c7c0371e2025f200cfd8ed9906c047d5fcd94183eb329b08c3676943be3ead30aca60a1fe81405ccec6fb846c119698d4332009c23ea619b5d2fb03eee1a5b20aed61284aca1531429ee21d9fc3e2fa7ca641f3513f20a2e9fe8764a99285fdcc61695bbf)
(br 58
(k 8 12 0x5790569b460b414d47102cc8572fb182ba91c4252a4ac1434be5a46318e3255f1e8c2145fc4c511f4c63182b0d184abe248b9170fdc4d84a25a71a7ad808168577d7ec5b6f9fe83b7a4925a5f26f8c336ed3b790ed2dd902f9491b5b17c8c943c630fab6a2158761582ae6ac4d2e4aced5c92b097863db0e3b7565119f5638a36e5857c2ded8b62db59fc869b59c4fe4a52ffb4c49eddbab0ed44095acbe4ed36e6cec711daf2253bb9612d0b506128ae64708b60a566a0b5e40df6929be052b734fa1)
(br 178
(k 6 8 0x1f5692eb6c15b494216c8855e6fc37cae9a4bf0be574830b764ede584c90083186918025b56004b454a1118463e07c341d6b2d6165)
(br 190
(k 6 9 0x31d1805490beee407a481f35612f97905e0f8ff5323ea5f60be5841f2fb1fb09ea1e92d20a19f31f59913d41948854be4040bfda02e600a25c26a07fa023ead20d81ba11f5992fb7f)
(k 8 12 0xa8f8d2ae2f03ebea0fe804ba64b84573fd1f52fb142261fbf7f1a4ba07f47d41f50dfbf8a10d654f1923e0fa84027a0fbb8528fb28008fe8fa80df6afa8be5944cb98d4bedfd6e3c47186a992d5b20c0d6117cb48c0fe7da992d432fd342d83a116d7a4c8b66a5a38d083896918a77a419c68413f574d53240bb6856efdfc17d8fd8f27108e64790f0b47efda410e7b8e004e23287a15b00ff680d0c18ae193660c1da3c3805388691b083bb30e8a55b0108c5ffa1712d65b9)))))
(br 118
(br 66
(k 7 11 0x6681cd20ef341687f340ed21fe118142a07128c7a10c71a461ea5e18c6c8396c28e203c46c3d415d143d56c3c3f9839ad87887a8d80143c5cf5c0f10f56c92d0bc82d230b5c63e119125b0a098e3564f06f6c1f520c0fa9af0d593f0cd22da8d0bf8270fabc9a60507142f207233340153f6841e2457921c5a7107475d)
(br 74
(br 176
(k 7 10 0x114456f9697d9c6364140283894bef9cbc1b02d231751007aad8361691828bb7d9d216c5dc61ea3ea5f6f202d050091ea846a3020143d45ff228d843136cd184ffcb1be8f12fb20db29eadf33613c4be3964f9e75d)
(k 8 12 0x418465f2182f075786418435b419fba6c63418b5cc509be5a8e41e3d583e8d978436c96bc85b1b0b47d43f6fe2a5f641aac39b18046323007237341d5e185a11b182e4f906dcc63810035f168a87d82d5f41aaf2d74bc463419067ee41b95cc05cb57d060b40c56862a238438bc19fb81687da18f89bee503e71dceacbeeb4103074271ad8435b6b086735b171b01687d978aea3a78065cc19435b08e0f1c23808d63e89ab85f1f11ac05468bb991968320997cb487064265ab602e36385be5a8ec70183a151))
(k 7 11 0x16bf87ec508691fb2dab2f10384d2ffeba5ae31f54f0817ff5d0d240d1bff8fdb088161d1005d230929c6bb75002d2178bc8ea5e3f6348bec0296ac4df1d5e4bc5443fc3184341d596e193cc215f1c2f3a53201029691a8c08e32f5882f4c9c6009c2065a5e236a24f05bc271828e3228d9c64f9e72f615dd7)))
(br 102
(br 58
(k 7 12 0x45168142a0be995655aa4b5c618f8d062e584a216d58b81be34f5b01428572de38495b007d201ae925e4279f56c946c3cbb418320cd48c7c62d6106387eb9f28b412f1ada0d3c43d489bc627acca5db6996906db27e3d5d08be0bad20087ab0d480300d591aa38e15836a9170060c30d98565f15c12d23)
(k 8 11 0x941fe5087e05d407fbab6cbec54bab081187fba8df4084de35d756138c284b6371e220f1cbc5fc41e3b8dd53f440f5214e9408fbf81e2283c42d22e0cc87de416ad8ac2ad39f3056920f5124560fa647ec850f5792841f0ff228d5fe3c4408f863e1a7d09c606d6c3c7d014c74faba106a2f12b829187e8a1833081e28107faddc84620536ac2a15ed9866dd6fc0fc18a2b671b080fd597d81f07c94b5c6c33609e1eab62b88d84a163c18237307f23e2719825ae62a0e6465aa31607a81f4197ded8418dafa817052fb619b793b))
(br 110
(k 8 14 0x13d16bea004aea14585d070b4066d97440281ff42337840e05542632f14d8b41575d405a0b424a4283b282d85014768296d0bcdf84a6f8018296bcc281fe1e44c0ff8db11570e2308552f4bc94a4a5a0b421566b0196a4823a13190a632d05017a5ab07a2a6fd5c3d880eb84fa1004b41bf06a34212b7cb6e53608c3d42acb6877c2d5085a464bae1688a1ea015d47fa115522d5b2b011145a15aae877c22ad85a1c4b6ae84464aca1684fd02fd3da5a4620c5c3b48d7c3fc459065666eca7a8171f10b7820682b9a6d3f466f28bcf7c6697d81a1951ed2da1793b)
(br 58
(k 7 13 0x2da1df02dc7a1119a89eb12ac461d1296cb4042e82797558fa86c2d23351565a1ddf04496c2afd80a569ad22b8565a3b0ee84250f0b44f0501b32842307fb8d7c9eb131d5c6de787f23e22ae87040dd0a9817db38628a09789fb81e0153f574d40d9788ba0ad217980a9fa028e876051b09faed3b3fd04c2b62e6dfa11846dee0ed95067f200636013f905c1a5f23151ac6b23518b2d79)
(k 7 10 0x23db792d05fdb2dab38d429e01ea16ec8d8b78ef2763facc8569178804e85fde407a155ce34f69bf0fd162639dad96306106fef21b2f236765a2c45af20b78ef27722094f2beb11a407df8d91b3b792d158b0012d1597)))))))
(br 101
(br 171
(br 179
(k 7 12 0x7c0ddf07c5f8c19268ac0cf687ec82e6c85cfdc0e24aa7da01017642ebe07fb40ff6afb84c0fc8f82ff1f052b04ed373170d2302e0248811af06c7c6514d9022a62604d4c8c1704d0d5e0da28c9385e64b8375e0085979ae0f88a985f253989c643e7c1ea682c028bcceeb6661e8fa34abc865e6b6022285b4f16cee3d51af1187)
(k 8 17 0x2dc38970bf76522620af5c164398a44fdc87a700dd743a9a32f828455b0b70e020882ca917ca79f1bd90f00d335485cfec179ad8353e26465e034835384e457d10c8b533e26171f0661eadc381a4627c1a4622c3d18a1cf898f89713578530b91d6af8430b8c87a0badc3a7de81f1780c0360a17460d8f89c34ab05d940fa9ed8012fd13d6af91b181e0bc710b0fdaf89a1137da4347f8c0fa28a61e0164f99aa4bc3f640f48aafd70100c1a1ce64332b418b95e453dbd87b1))
(br 176
(br 179
(br 82
(k 6 10 0x16cb4c028e7646a9fb8b906730144c73170d230a35e4c84411d5008220cec9af3428bc845749cd517a94e2af2a54a6ac7ab587cf86901d28472b182d332076b87)
(br 98
(k 6 10 0x77bf0fd96611e7ec3f602ca036ca0208ae8f8812eeb9797e1747d57ef20fd81f7e43cdb28d26aae50ce207b5eb81e22af050a61287eb8cd16d3e361ef208c148733692f9)
(k 8 13 0x2495e2e93c47442e8135d9b0a2ca2f8a7c5f1135db9471785e2153f40af35e06764144863207cd637aa4e09cccd547a8d87cf80f8944e145cea82e5f70fe47c5467c8c698711bf027014910eee1ce36d602222f90232b690cde4851c8d34b2e09b570e29524ad1c34c383c3c9ae7c464e2215902475e0a08b9c8e15aac876b34e3ec6b4f0570e2e9f3314a9f9735abc6c2992805c127c6ebc8cbf5c092020c99938249399902361f3e1d4ca4b0e5c81fb81af236f)))
(br 102
(k 7 11 0x5989167c04481af1b05d52173e321e00226161aed34a660cec9580169e304bae110a5430c5cf5e8c59a7c6bd9814c4b3a97dd901611e91cc943eeb8faa3722e418835b5f713e05d916d0c01837d10c4f98c1d281e01718220085d4b989918de0cf7c119fea5c232b0f508cab11b9b64975c315f8335dd7690a9e769110ea00aea380c07a99b8c3307a9180f5335b690b87)
(k 8 12 0x87a7a12d81b0f5081b0f0671817016564da75b1bc162198d5c3872a1eaf5c2b16657ae111945f2d2622af54275286a1c2c8c1450a161c419cc34afd902c0c8c05c395e0b2ac7372475a10a8e1a6fc44170e27c0bb211d5f7e6f05dc918b90e0591d4b8c1c190068da2cfc18830be30c4220fc8bfc7db9710144341be9074a028044341bedc8b90a0097cc4ab610c1b837d0d13231f)))
(br 186
(k 8 12 0x38eacd31c6e638c11c77319a1e508e1157b98c96b03ec7e5570e33432560c857a1b587cfb89680096938190be74190fdc70f03c11058ff183e87a8ca1471f7d293e1560b73011913e1e03a5c706c022b13a10fd4c92d05a7a021dd4c3daf01d08afa116c2c3c1829b34ce94a119418320649c0642c191b6b0f9f2d05c17a72bc08b5c168e6623abcc684a709826be604ee422afcf07a2632086576e15808a56b132f32d875b)
(k 8 13 0x320675e69cd014693301a503f8e003065a4f3e005a41127e318fc231cbc170705f8f4a4a0bf1c63a30060e578e31ea48b7897faf8085f0f300cbee2bc7022ba052f6e4cd769ca0abe2e4e4f804a2db066af8979af83426a4c2b880a27008e24d4f8cf710de15f70140bee0a5e6e21a562b6942f9fd97cddf9604e0abe9fd5000c08157f550bb66989d9e778e6dee02ed9fb868b9691808a147edccb650c187197c1dc80cd0add18a6298162f0a6487341eb80f2d880d3541a7ee5f3832d87))))
(br 171
(br 86
(br 179
(br 94
(k 6 8 0xd994cd2718e8761365dd60a1e12eb63b86689799f131cc462e225e43b814365dd797d927)
(br 82
(k 7 10 0x1342514c5f320604ef24d050771203137b6cc032f3314c3897c8eecc0a34807b24d0148bed3189f6ea27cccc4a77ae307b43fa3b75db27626b65d77cbc3c2f83f90f8cf98ee2e7c2f96d1c4d038701)
(br 190
(k 7 11 0x134b31aefeee14cade46bbb844ec979bc939342b43b489a269a4c4158e89a066913ebf2998531340e1c046fab827d7269a4146f831574dd701bd92703fbda1cddbae367f2f25f218f5c1f17d2f0f)
(k 8 12 0x3b817177640c5e46060ec818d8363af21e018f2fe601f08439da3b28084e01a68abc317f2c23958ed474d1e49c2b695b3301d928731727037905dd9034d231343b17dd62686c3ae65f2f22d8be2680636e6f229f5846565e1e1cc5c174f82ebe462380e1c075c019185381918138d8767c3c0cd7c06465fef209ccc5b4f8082f295e67c3fac0f1941d9fc8b6fa2779349982e0d232b8b))))
(br 143
(k 5 6 0x348b61e078e2b69e34874094190bed2f0f5f)
(br 173
(k 7 11 0x25cae6625cae66bd4d008f2b106cbc5f17e5c331e6ec4d1d22475e1bf99d6fea1f9df4113bbe3d2757c4d5c3c01a684c2f069168902ccd52074603666030100abf61b0f0017f33275f23)
(k 8 13 0x17cafb203a7713cc9fb8874617b48985f1715e244d1a68c9e5709afa915f3303134d70bd6ccc22178080b2f23a90b35f33028f24d1a65c0605e2f34e3c8be4cc62a9d95704f5c16c859ae02d3c55a0dd3ec9981f43f50f5c1f50f5c17b35217c3f2166c9a43f45cbc3c219a4cc1703eb57c0add6ad0b81c3a784d330189a310f57bd02b3d3302f7a123afca660103134692b02bd747010889ab7521e4fed4e4fd689a2682cbea4d9330fb1))))
(br 179
(k 7 11 0x3f73266891113066328a04e2686064445f162a4fec532f30bf580b3d1149dcc0f859f44ebe1e1dccc3b99845342fc76f2b33324432224e2cc7f43a0c4be476364f9787ec8ab059980b475484d0b448180952ab4488c3827331174a00803ce4f3e0e89c170f14c1f9710b99af85f1702f31b1ffd90323)
(k 8 14 0x22b985b1e93e4df21fa2d8f76d0dfc4c0b952860bd7ed80b8191a1eb57c2f8e67a2f8bc3a789f111525ee605198ab43c2f18d4cf89a195202e02c4c7f7533e1e5fb209d3c4060b878ba31178441f0785d4afb085b452dc2208978785f02fae6501470881ca3d488eb703006167b7b0e16ef227ccd525e1fb3622d83caf07d181e0bada789a0682eb6223e57862af1f01bed2f0f5fe3)))
(br 179
(br 147
(k 6 9 0x32bbb780c5c952d7b20c5ac1a910025c82ed7b6767ef920e6b49903b5afa380d4d0111f14f96da185f1395f53)
(k 8 14 0x651c0417cc1d6b117f505c436b19022e6175035e1d88a189817985d7cd0caf0baf81306c5c9d52e65493e2a554c7a8a3528da1b587cf8322144c85192702f13851662f139f05f0a2fb8e67f66b9f190fd903f2864fb981a2603f23e28601df4be62f3731705c0bbc8be145c838e64f3fb23043c170726ccc00e9f0402819383ae1014441dcc03002662e81a3e480e27c3cbc06ccc3ecc8e199382e07b20349c0c834cc854f834320fb97983cf881b4e0f88fc81f7214fdf6c37c9798f8d28322f3d5436b23))
(k 8 12 0xa95fe5429a687146b94310a770717b98170f43af8cd080791284a92710ce60baa57c3c667c53807230e2a4070e27066a905d533e5e1e33b204e95b250c38b357a1d7c3e2bd7dd0e05b997f1ad84dd2a182f9209fd70f311aa0f8d2a181fb266e32f05c5fe7d38c170f2f1cd0e538e523b23e86722d61707b902e364bce43dc601a0ee30513fb24f9799c88983e11d942fd705fb2160bc3c4e22661233e3ea456c3cc42fe3a323))))))))
(br 186
(br 152
(br 161
(br 127
(k 7 11 0x28ca2b92d2f5ca1ea0021947e50e5491d065012e826768e12192d8b0243a0b684036616864af6e00401a1912cd6e011914212192b96a389b19035ec0104be83a090fc95cb4c50c9f0082d010905a6336009a9420fb783)
(br 163
(k 7 11 0x3d0a09c44742f2860cc12d09810b80e879422d093f710bb736a603e1449214bc16c5a0c2c240c8503c5763e32ef4b785450de259f0f28451a1af6cc8b9509191f45a0f48a0c65c6997060996883530473c4596e59fbf387d066860c13e5864b66408a1916138896d19d68300d745e65c288e2722c0c66dc1167b0bd60cd0811a32d05ee2e7d439b01)
(k 8 12 0xb22a946aa9c6f6b4325025118517ef404494060208d9f28359282367ca5503f56e119b4327197d6008446ab5a1a2c641914ec48b6f02cb743030f1463205b2c3316254650c24b4531e4167097e94c3e89e5866841916832031f270063e8a1540c5a0ca28321ae587632f5d24620cb2cbf9417bea194a179e596848087580a941ad28197e86a15d96df2cc332d3a353f5190f83)))
(br 101
(br 149
(k 8 11 0xee02e611c0456270f5617cd37334e940bcbe557ae0201c3f28c80b4bb992e9100ebfa321354c53a68a30b07031e4ea009461ea1612e70eaa698aa121b0cb0bad0ad2aab0fd43f50f55685afb856ab244910f55685b98081e8491f5da62f03cc0e1c030acfd417ef287dc2b55e187982b2fd49a7e46960c29906070e1e6fc24cb88e49ab3ceb8ed79311c42c24058496e06459375632dc88b710b472b2d)
(k 7 10 0xde4f7a0df1226008441c6f192c4de1e5a004b491178b43e0e7c5385d54016060f4e198509d3d0102e9101550ac6f01abe5085257301f232d77a2c4ac1e8084892312255622a63b8326614d36140b016f04a0b0116e0b4d85032d87))
(br 111
(br 149
(br 175
(k 7 10 0x14e4caa1cc3d402254160239b2cec7dcf4489f5dc5393244faaa0c9669502c3105bf80b99e8fe8b365c08643d2a80978732f33b8267a5a0557dd72f0459799685e6557dd74908b659799685e6557d0b03)
(br 177
(k 6 10 0x1c38616e61d3d61ea00a1ebd69a3ea18620b0760bb6189721f70b0f900e0f57f50c5fc1602008c655ce1c25e8d0c7d1e5bcc67bc896e4959703ee1ee07dc6c0ec1c30b732d)
(k 8 13 0xbe8c3d06a24fa00894bf5cc5185efa87361f54a18e98030fca0cded58134311c62e6178910d99126fa07716e27a7ef1a1f54636cf52217d19d8fb88e3107f27a910b9ddc818dc8ba8d0e6dec0bcfe0b0347bae1ee304bcc26d60084e15cc2142f2c955d04d0a77160bcc1a0e4a90226ee862ac3f29a3c8652b3ca3c586bc31af2cd30f773e508f4632d723f29a5c831d73f90a0d0bc301af67dcb7302cd0216793f73f9519dc58c34922d1cb93143712d)))
(k 7 12 0x737d550fa3dab0c439a38bc7dd57945522d067a5a18873eb55bd87003557d0bdc07551700c03171cd542a8bcdcd167a5a22cf4069542c1c3e98a18f8032d1f48602c1cb5543c08606aafa0051c65c6979e81e80a3982432f2d8503d416054aa8f5cc042ecc01cca387d4331bd7b0e6952d0b6641e81cb47c0e2e67af61250c40ed874e2e65b0a1e40c620b0f57))
(k 8 12 0x54de807712d07ea7dbd0652e1f0896aba0c02c6585c18b402d55cef4051c09b6eea05a9a19bd0b47038700f505a1a19039909c8a237a01d080e1f4072d9f28422c1dc4b434073200c1ce47c39aaa4407170177355bd08e035d00e1ce41f033be8e0cbb906074230caaba2a88b0f71cf0cf464b405ec1c67c3c3c80d08771308a26025702f25d24040d22aa07a8a030114c7903a1838700e837d4882f9b170e4390703646f50a01b231203244038301026ee0f422fde4622b90a1ea01110f275012f0f7b93))))
(br 180
(br 164
(br 94
(k 7 12 0x2c45e24546e4a0ac98b23e84c2e2b2a2c96efc079bb4c4bc583d016b0b43fe2eb39a718a15b7b0f61eab21a07a7d7b45238a748f6b4c9c3511ccf357506b8695e7af07b3f97d5881ee5bd87a86a3d71809843d5b6987)
(br 98
(k 6 11 0x12a2c96c577e0d22e550bcd1a6b60d22e0f89f1964f7120f50d15ed20047d57efe3082f91f008feee6992bda44c57b48b8584867d797c9260084bf8613301fab93d016987)
(br 90
(k 6 9 0x3cdc35808a8931b80afc070d01f270af60f43d42bc5ec405ebe14f405645f05abe6062280dcc11c94049175818ba5c2844e25321a8063d954d5b87)
(k 8 13 0x137c2655ae0b287936fb21cf65b01c66577e005ec22c992eaf35876f7f0d55e03d72c0943b08f63d9df2ac39fb21d7d404439a8c201594f321cf64d05dcc0bf0e2d5b39e1dc8f62d1ec56d60acdc5a262dc381ea2fdeea8e0e7864a950d52b9a69964343fb899b71603d44c2f2a0ba670c26cc21cd7bc0ffe6afb5a0545f0e5c438f9b08f6370f60e3d8f8dcbec0300bff887350485eeb3a20083300aca7980ecd4ff47cb690b))))
(br 149
(k 8 13 0x14a2d04decd311cac05d28782d4d21d7c22c24a41906fa06e1b1120c2c3c472ba50acb416e20f0c2dd4ad1c53aaa0c2f0faeb6e0b2d03873508320c05d441ba9fd6e070f2a004bcb30ea3b03cf9c04bdec911860c41db9065e070f2602b3a8281e21ea3a48b7b37117325a76f28e03cc40a670f442de186f9656dcdfba9329b3b2f1367607d6040973e6d3277ae0d8d45f8d8f64bae4b47d665fcc44eb08613e97b8e2ef4ed6dc80badc387d13831075af605e67f3068b7796e58312fb738be835ff20c81189fb9062d351f502d050fd99c65e20cdcef2d4775c30b09)
(br 179
(br 94
(k 7 10 0x3259e16cd48795039fd8174be186b7b2546a7355cf7d0595540b985cb621cd52a03544856b0bace79e88308a6bc93712ed2af873519e97553bd9ec32a8bacd88872c80dcf21cc5ac277202eb2de22fda6144bbada61f6c1663d48704f34769593f76bcb61)
(br 184
(k 6 8 0x1923242efee0e5b818f6de0fb9fdc17db7d05ce20bad8e217070aa3586bd818f6795782f2ede2bc0c47c36e5c417977dc3)
(br 204
(k 7 11 0x12e166143edc9859e1b1ea1667dbc4871e83f283370f4c2b6262c5bcc160fc8dfbd6d22e15ac36f305985c3d77306242dbe7e48224046dfc2f5b8c66431330f75a160620b01870c416123ead2d68b)
(br 214
(k 7 10 0x626f3711bcfbc7b0f6e2c93d0b769254d216e2fa7f203f76f5b1316c0900a15cd541ec2eb476035f4093d3137b8e182bcd27f23de186b8885b73786f9513d16ed2737d55cf0aafa155f47dc35beb7981635992438fa8998879c93b3f961)
(k 7 12 0xaf6f9b7510bc57ac83c59853583cedc475685ed8afb1ef0242cb98b392aa012e7c203c94b392d664c59d8621887935b76f308573cf1fdc4439a86213035e5b8317f959710aaa171bd6c1a5eeb5c415425a65c2c1781f6e359542c09166175dcc9516dbcc712d85a5d342d8986ae306ea0f61ab6012f6aa130097baf059bcdac0b954250baee6833bc3)))))
(k 8 12 0xf42eb203d6bcb59155ec3c01107c317590fd60c7d013967af70b622c839aaac8e404aca0c0b978ae587808f5a0e1c2e4bccb5c889eacc28163b08b0e2238c4ee4114f411a78702f3d71c3898eb871ac545f2d6d840f455ac05e6165e2a2e0ff808a0c2cbc544c01780bed68ab58faaa17430049e8ab580d830f301ffcb151734c1a61b4c1ee18097802c55872c02c54f70c244d6ca53e8112a84f3c5384df47b965b7b061b91ecfb96260f3838537))))
(br 201
(br 89
(k 8 13 0x64bdc5985371a66e7ba19b0dd0a10c642ba53ac8669dcc3d0b080741decb35671848bae555e1d86f4698c95cd33700e838b83a03ddc8c98b3190ac75a66ef7ca1846e5653826819169d84a504ddd4f430e098df8d6c6788626398703aeb488649c566e0667c39037bbccb5aac4e1c872b699a83216c4c6f147a8ccf95c01c2da426ada389a070f2a05716177b0d20e75bd1343aa3839a61b1e83a5fe68ca691b07014b91b6f1f71592d)
(br 82
(br 164
(k 7 13 0x718172559142348f8bbd817090122f0e438caa80387ddc8dfde07db0c0386ade1ee038d43ed8772ef7503ab20e84a98077b1361c0cb4169389b0e699b82671a1e9c8b2d05b9a31170905a42d3c39aad89f0496b8c030b534032540a8e4a168485b6b358761)
(br 149
(k 7 10 0xb37307ed4328f9b99a6a560fe98038acb66b5e16cd51c29d54b626969aa540e1c65d1873196121c3db5c88d613a30e3c373175b007a8287c862359587551c438a6afe80c9ef870c7badef28c1338e1b985dc38b2d09)
(k 8 13 0x744f02c92cc3a075654c593d8ce1ac4372e61d8441b0809075672c1a87b8ef0bbde5d6804965af2c0fcb88fbd19aa35e5906cb0d35e7120cecfe4353487bdcb080c8480a1d2b3722d06b20241dc28305c4431018120ed2f7865a3e1a604bd8b84e34c5decbdc69b5d19b8288fbae9bc7b08924de3d81e19682d0b57426c40fb07de8c1bb8c7de7487cb05c26731685b0f72c2b62c93e13c18aa0984bd87a12aaa0d64dc13224dc0644cdc244f839e19eb8f48c37107592d85)))
(br 110
(br 149
(k 7 12 0x7175250e2ea38f6bc8e35e01e2f23840c2d712505e6e0381427ebc8bc6c014ed3f40e2f7f3170f5097b0625796aacd42e87c85a5b5582848790903cac38ea3b094dc0b5d4bb0e6a0c7845e1c5e4627603d4dd523105092b)
(k 8 13 0xb30ae51ed6c2b2b96c4542c3b0819270cd19272c83a5d02958f856458f62612b616f130601506f2122d99ab7832dc649cb30a6e5791692cf018afc3b1308052bede1c6e388486fb8f487957b883acc285b1e40e4e17514652e83bdca85d27350c20327014acdc0159ae25ea06d9bd27a00aca4ade328aec41368b65711b6693e855d07591f0b70e3703aa6b20d73e372743b0889681f4519a253b0f9b832578496819110360dcac4a281c18ae8633212f65c85b892dc940288adebcd45b07c95e0a121688ab607eaecac3822ce43a5aa60b83db92d1959bd))
(k 8 12 0x1bdfcdf1ec5a0e922d80edc22bd80eb30a00f7e81af205061bbd86e4096acb786ee319469b90d31281af086c3365a623e1e4e795370926e03969383d58a285a0ef605b628a14cb41d65c62201f55092d2f4853caac37b880e5c9eaa8f96ac8092074e456185096f4172c24a81adae805395bc286a225b0e0ff18311971804c15dc62e3146874eb60247dc090f95587087ab159a902699c524d30ac1fe17131092da14d))))
(br 208
(br 149
(k 8 14 0x15e2f8dcb7a6146b6070e0bc1903937b0ca3c9d82c7dc05b84766e061d6cc1d4dc2c04bc106190b8b3584c3584d74332a0203d5e42d9d83b188fb8fe8e24aca0b71613370b097b0160feb2848790903027a84ae8581ac19bba9781d5542c3d4ca4a561d42db28fb8080c2f350bc154045e17523109006329585d95195528d6c1d42dcc3a85af84584961d1c0280439e187a8e75aaae300438a15549449018bc2f2fc550b47024c494ac640902436e609b4df46f18a4c3109018303393049786a8e0d54c44059ca9eac22987a80b8314c025d55ad31874d)
(br 176
(k 8 13 0x38c3d529f564532b8a8ae0444c111d37044153303e98dcaca69c8af18ab849844cc55ac1eaca7cb908874166e27961e1b86f0609adef2491751c002ea1eaf332f590448f0f0a097315d1d92a2f0dd1c2fafb803a71ba39d80f3109a2a8343a3ae858fb818976bc870b13cb05f73113005819146b4e8e1d6133f73d3187b901e132a8a906eb14e454d3d87115b022089886211330451e1dc6065ac0ecbcd331af0889811eb528e811154737e5)
(br 158
(k 8 12 0x1ec1ea9b25640bb162a660a6aab20a6c9336b153906e1be4fe40bc33d0dc4cd62b961e2c81ba38466c1ba3aabd85904878d48a0332cde0e14375288a04c243a6f0604cdc07b585e02d74244cf42722b2c112681137471accc7de44547911444572e9986f32f12442c619d946bb16244941d04e14dc451ded6c078a8faf6088932f089988aa94787045131512483111d0b7160444c5b8b151588a9b054d465023a26a9b01834737e5)
(k 8 13 0x9b01786b9088eb2c2aac819557b00c00c053eb8665c5a3c1c283d15529a6fa0470c641e6004bcc010513124df161fdbc221e989161122c236a08d1a48e91645bd8a30154947163261806018b8307d658b2b47e51a6de02f016989b7c88228060c4c1d2942a114d4651e2cf49134c648a9e89e787a0251c7a2600cec2b0fb8f62b5d328451e2e8c0261ea1faea23f280f3d110f35b37))))
(br 215
(br 110
(br 179
(br 94
(k 7 10 0xddf624509a8bf2449fa8f56442d890a272ce7864dc0413a483a1310a1db12737284d56c871ac1ae18ab9e7a12735561c95626c5654c51972cfeb550981bc4f59f443a14267f37243839439fbace58de66f7a36b61)
(br 202
(k 7 11 0x5e1895650583db4db83217879656842bda483daffb4dbe1a1832b7980113429fce58370fbad12a026875c712db28fbd180142f09e40326e260285d7c33b0de61ac4d3c72d5a0ac267b1f7a3071bf0fa6ba2d20e27afa508c802f61786ba1667c059ee594c049ba1cac3ddf9bc7ab15bbd)
(br 214
(k 6 9 0x33c5b1e8e43ec0f7288ae618ca1806cb678ae8742b0b4b58349cc3dfac430de21f6c30243ddcdf5549f1b9867a1ec041ae1b3d6dbc01602052b3504d083ee0ddf43ec373f96113)
(br 82
(k 8 11 0x28c3dc39badd41c5743dc39a0dd42a87bae87dd68071582566ca2a8122b713d9de26bb463ee0260c3d87d85e60c899efbc09b7ba8ae8e60bcfafbc135175c31445bef16c3ec214b6de29fa3d9ff4a11e9ec7dd7ddc4a13d9444f11f91ed5a6f0bce8563de262c59401013422d80b28fa19e17301c01e713c7441e8081d7fda5af2c2da69cc07e43ed86b40ac0e1e80b5b48f6e796065ac262553c5bc5bb1efbd)
(br 118
(k 7 9 0x69cb15a0a860250cec34e589e286bd279801ab668c31276622261470928093ccd200564df3350a87e13575b7026552504c240984c180200ac87b43250c59a336849b370109e10028959695d)
(k 8 13 0x5eb29a7ac43ad050dfba9a70d441f59400dbb4b59c72ca35e8b769c316cc271430091a899c4bf798305bb737b457ed67165182fad396de60e6abd6284bdb1ebef03386a2066016930dcdaf2c2644b96d6438130a06134135604a1c956ca12b2c4b1270d61235c3ca963561ae65f405bcf5c194ec87b6ef0c2ca5d142ca1f777a1d18a107ab30ae21b89851b9eb90cdf03a843e01650ae0a87696bcb9b))))))
(br 164
(k 8 12 0xaf1ec8b2b6506a5607ae6022a6106b0e7b5b0b00232151842ab2114440e017b012051aaa96e1c005a44d75b70560eb721c05946d8d645c315438b96159116fb5f3002660c87533871be3302c380ca81f415ec04dc22d54b60587350041a828870b65ae40585675c032026ef61156c130e114124d611348ab60c87a5b8704808a8fe86e19039530f406ad64550cbd8372e82404b61908b3d591ba98a8459e8a9d630888574239aa46a02aa01342453b5b8725)
(br 149
(k 7 11 0xede55e0d4dc2c040c8083a97809a94a17402ae9d42cbc04240916c64090733bb9218caa9295883006332a02f632c2d720ba56aa57a956d066a0161f22e43e41d958fb82825cd5c9720f90fb8580aa80b315b091d46b80bc83b0fe85b309d8fb80906e1030b07675baaa8093b5b259587)
(k 8 12 0x175359428017b048262246c5c4e4d048ca129d844d1048957514556c2297cc4a3a97ac8551547d650c194eb5d179eacc282a6799ea307c8fb8128882c3e72c0f9b9875b610064e0e814ac190660c65878832d62a759ec17bdbe8fa1f6170caa8150561010030b0100203832700f1832c5940a02f6162611f71a4830b2f0159850bc9f6098c8850f1032d617039900632858903b0b2bc16ba2a1242a0c048b8a81ac07840c649c192b5b37))))
(br 103
(br 149
(k 6 10 0x418b42d8310949c18088512486b6125a26184645ae2006e6b51a958923106203061d4715d1f50d247351859684aa85e3c9d6dc350b01526089aa982d2f0b65543310987)
(k 8 14 0x92d0b706615e8850f8496aa85a16e185b7a168887981872e1eaa720ab730a04c1fa1735e2ab2e1e2a8f9c8aa86c22144cae1500227577a215c41be15c6ac8525e2cf405c58110442c3f165fe51b0c5c8fc82346c20fc823823f5b130cf65d54b5640abae92198490599819156c12814bc2711856101a858fb8a64a0045333152148ab72e7b7a0ac355b19a1402d24281c660bf3d2af49cac8226aa6092dc0a5ba55740581b79b735851e52a091256e17e46c490f9bfc8592808196c38095be3))
(br 164
(k 6 11 0x455b00824c05bdfcb349093455b00db8d715c2ad7da622c84eb6054b2360253113f738c57150b40244a2ac9c804e24b584275b06662560a92af60b46c2d07590169)
(br 94
(k 6 10 0x5b04eb692079fd8250f3d370b30a10672b21e22885370f5bb101e2a03914971287acb0830a281e54116b6cbb1309380a1f2c4c2161e6e006c4cd0c6e4b95561592d)
(br 184
(k 6 9 0x3d9681897b8788008f9ab6dc0c13c283c2f70149015ad3f75bb79b902178a5d2432808263e0f3161)
(k 8 13 0x79af05966968083c2d85b71842c851e493419bad809832d0830b0f4284999bc805b4a0c0302d6f6249d701375b21412e10260c4a9980c09070f20b0f42a4b4968fae1837aa9070a0c4033780bdad9b87940b78b6162d98b0831027c2def6ad15406049e8408fab2b7e78de0b04c1ee62c25b727186e832c454310550616c21e309ec37838520c8520ebc20e4edd16c42c42c79497b429bad8121bc28011fb9edcc4297a8060a189256da5ac5b9248334858793e1ff66824045985710f20bb18b2dcb))))))
(br 117
(br 236
(br 164
(k 8 12 0xfc8a8971f90b2d3965a0547e6442df783d4533096c442b8a8d303e683d0f76a8d95cb5a7ac5b86e221e80c61019b8c25ad3d6aa0b6f72216c3d45b4d394a6227eeb7164e4851c6070dc042c01310969130f5d60b5ecb3220cc22037b0501ff049ebdad8e524d4dece401cb4c32200dec143d5b691700257cc5ded54024f5ed6c29c885c7a2a01da56e11024b28e1a5ec29b58a82eb159492d8b)
(br 179
(k 7 13 0x6249d74b8e2169a831c52e02e5492bf1ff03d5d0a058c49212d22dc1606049e81b0b136ca2fc24b2d262c230964579511c1842da4c4247d6e41eb88ae3fb254127a758b23f20256dad85a41b89c184285a3924b70b2bfe176317960c2ca8e30988830aeba5d1693ca01e6e7a01e4a6e29acd884a759b83f25c8b81b0b6b596111)
(k 7 11 0x16c5b1120c03ccc8a7a2b9611722f7cb6216fac5b4183105c2c3c572c0bac888b6358af2b08830b0d216b71a4c6e402b08881ef5cd9161eb58a96e112d44e0f2ca53d83088b2c4c1798fd72e2e0e1407825e43d0b84c041ebddc81eb591454b108f167af683cb07af6830943c456c7f5781ea12805951c3fdaa8d36620b8d7223fb1e907626111e537)))
(br 179
(k 7 11 0x39321145002071b7b0b79908a281c1f4d579500203016020eaa059e8018587ab849062dc232a8a1842c3c31092032a2d9060216124587b7222cf506570b2b056663088866024e6e0161e38998d801c35e846c419e681799370417518d878cc2d84102362f3e5c82c65058f836652e42c045311550759)
(k 7 10 0x1963f5590f166140aa44cc9108a2ad82a1985def94078a88a0b87acb0891164122ef622cf407bcb8b8ade8022a92230f5a2ac9d6ad2c4fd52214795d61e60920b0f0116d144e0c436482c1e808485b9564a282e19806449cbd21823920b0f150cb2dc59e83d012980fac2d89c896209f94b6be603177b37)))
(br 179
(br 111
(k 7 10 0x317184dc8b5b0fa5603778560985dca2c172881b85e1c581746b6ba73843d7493b5beca6f9e52acd3b25574cd19a7772ea0cda31f73b0072a71135c20aba17420f39a760eb2a27d749076f21b96d067f30f40637e1af5d1bf2a270eee59417ff0dd42a407aee1c30cb46611f73b0b786778b7865e627eb84dc73a69945ffe1a35d0b01)
(k 8 12 0xac010b138aa00a283319028aa1901270fa74aa9523205a48084e3e89c54ae0a566e334193356d740b3c9980ecd1f2716d1426adc38458aa4e326e02e8bc3197b02a050b015e61c06540c906199f270b74a16c15e42dccb580b01004b7335f0e1f454b13e80a845d22c3a996dee5fcc02805d4ba170e566a13532a62b19a2681c154c4430ae8719f0a616aa3615828e261cd1f019c30b22c678fcaa855016aa0ea5c317b10af5535e68731f756b6c2c17b96107eb86b91ac3dc8b5c8d68b3f7a5116870b10e16ca951f73d0159))
(br 161
(k 7 13 0xd6f42c54157d2b05d0b0f5265e499310a80aa11890a6a2f7d02c0b311787ba142bcf4848595f70eb550bbda0c09ad858132bd216c64aa00686132a4186b195b0b910e52b2f055060a958fbbe808322b00a223e80eb90a090882a6a1f455911f7014fd20c38644fa0232064e418641ec66f43d44faeb945dbd2b03eca2aa14830cf2bf98332a0202b8b910b84c542f195b45)
(k 8 12 0xb22cc283d808481599be85c57940aa44cc04bdd48915d1a8ba128ab60a822b94288a175b870bc2e1ebe8173e8fa183e9e9985e1565843acaa5b0b00373552d84856194896cd61cf61226a4e4d0d4246b2da286a562a02e8b3d11466fa2a0595e110f85666be6198870ba922ebb0acde8190101602a475c0420c041941838581c380c9985e630e6a3d83b791ed7e47b2f1700b017ba90f60a2f3109a1)))))))))
(br 178
(br 176
(br 159
(br 179
(k 7 10 0x10a08e310912b5a1809863aa666a82b5c887ea088695d094468c018cc471882b4e5809a1436ba507e4099fa808929d80a62d7aa1d9cc7ea038473359063b24ad7967207dc435e5856af3583f27682725784ad72265a1c08d1b2dae941120c3e3e63b36c35cc8fb996411f14710e6b1b598d5094561f1f7051331430d)
(br 98
(k 8 13 0x122bf21566b0f660fc87891ab218982bc7f41c3f2a24472a5c903a822248ecac81d91251b20e06c24219780b1956390130e5980c8d482b2f2458c2f099c8782b58b21a836b3597d0be9404c04e54a7fa1c8d95909c885f4a0a7ea024bc0e06d0c09a18a8d74a3e2cc4a5e072cc251b1f330363e0488752ae348631b1f0ec2443b3a30e52372246e4af2382a3e86260a1a2ccec5d6521eac439c85f4a7fa43bc82a0bc4c06bc072593)
(br 125
(k 7 10 0xf80533008b2008faea3807d53c72c0d47cee575a4cbb307c1f7503f72a35d470b09d02ee6440f539750d2348293b2672ba4997d405d7432f036bb6901ecc079868f85e1f3521c7ea43b5ac887ab9311)
(br 143
(k 1 1 0x2f)
(br 89
(k 8 12 0x172ebab1d63ac9c4d8d0c2fb9f5d42f2ba1ecc2672128bcae5918c6c5187991c7766cf09a936313a5017b5d9d18390752ac8011f913812ece78389c880387d76bc9d65afcbc9d09a254f37ff24c4e3e6079df888d934c7b891b91f30b0f35e11022430503c94275f4e42fbced29729d91932f3b4f10070fae8f2775e2e47cc7616064873916646e400826ba4a768e03d6421c4b239e0c84b4a360e069424a3e222e8865ee24c441f1431f32fd1c51a744409a0a8d0c3cc0f10c140f252bd5629b5872919d933b2fa7)
(k 7 9 0xeba03a04f2775e01c0cb92f72cc79033b0b00a6a02a141c3a8580e253b03471260e15ecc3c10fa2260e1caad64d40d1f11017878828088e499787e84472bc8eb21f174528d88979a83e174d43b052f031f3))))))
(br 149
(k 8 12 0x21d189b7206af8c8398305c26afed197c0fc9c42f725f2ff190134c2383847b92f1973056664731d29260185e0398b48061e8485868d21124c193371978be629a20f2c0f907c72d7c2a674e59762065740b8ce5d186b91558761f241a9ce49519b947870241ac5f1f1cb8703e23265d284a382b016d247873500a12476534c095f735812563e012befc204959ac6902c261c87159a6090b0ad1c9a82620d3724309170d2d)
(br 179
(br 201
(k 6 8 0x121e51e1c059a8862ea2934a909570324e2b086620ed042c24dc7c310324e6e02da4a6950b94d53258711)
(k 8 13 0xcbb10b0e433050483e4a5e14c594297fa5f640b8711364ae08c398858e585eea2987a5f1f5d0b07cc970fe8888f88266f30432f35284c7de8c17cbcc26391f7410872caf89cdc807c7dcde6d672372b8b93d87cb0afd66f303243d2e794a131f7a3044862b8e47dd042c9cdcafe81cd7c5d443ac9e87e4875f02a39591741032358bfc35c29e9c8d74ab217f85cd61d2b31eabf0f963e28e0d9cb21c0d78591f32d72ca8e0b2720e47d5ee4370d672a52face5858ae1b81f9358f9fce586e3583d5c5c8fafea19886e20c02a98170585073907c5aa10a0f56cd6ba559111d))
(br 129
(k 6 9 0x17272b8dc11d155c430e9628e6f062681ec9999791e1c0dc44740ccf69c04f48d701439a8322f0e7641c5c01374759)
(br 119
(k 8 12 0xc9b9657f4599305e322c454e7640584c8a720bc57640ad485e8a49814c42cbe9274a1c90c569d5d3405d646f962c87d4372be58ca866215c54a518914392955e9c2e3759111d294209b8a815db09a955c152188455d0454178580ac9c8ae057133b18eda8c2f17dd6ae822a8604c9ce608aaeb2fa759f417eac8eb4135ab9c84115282ae222f02e54ef86b1f71fdaea788585fa62be2aa5cb63)
(k 7 12 0x26158faa7155718c1d29414fd4a505cd62a662a51cc7be1369426dd89b9a8a26809eac85f3702e1799e8dd1d6475acb18193705c7a6318df4171ed2ac85383fbdb51869bb584c0d23a0837bf17c1a4d0dd1f44473b1f1151f43))))))
(br 126
(br 149
(k 7 10 0x6405cb464041f32ec4068f8bb62f606e328e08e31e1710b8696848b18d04a65a8c2c0c16a7d9ac04188390691b10f547870639e00a459e21879af8110f31f03e8e1121c3e0883d9d180684b880487032d23)
(br 179
(br 94
(k 6 12 0x4c7a0705c1a0cd1875348463f9243808653c5043d0380209b929e6bf27fb447c3a8262167241f4d0e8325f23cf0576311835f40681ba23e20ef3a0802c9070f3)
(k 8 13 0x6a1a8c5041346ae282ba2e8382681d1c7927c91acb3e7035560ee2661282d6e03ae8183701c341651d05d46451ae83303df82de40707f82503dfb282c1ed1aea38823728c82b23581c8cc7240c50c346b114340298e8be8228243564f420ae43ca0a188c8b17505ec342303666df0d59077108c57118582a235d031f07219072cbb11eac9621e8c9b800d750455970e8e1e80eb2371d02a36058494aa30e505758c03b58076b3301d7c1f032301))
(k 7 10 0xc4aec0ef601c05641a40dec2e8b8cd2ea3e4acd881118ac84718ac80831590c47cdc47011008facb1d1820b1ac8b23e1e68600d0c00a3801592fe596e31430be0671026725fcb5d03e0213862a91fc9114111c1f312dc6286098015f919416368e01c2c121f315d04e09c3c40e3f920111a323)))
(br 156
(k 8 15 0x17c5783b2f72f0bdc97e84044647c728c8e5192f72f1a65ea14287c34114f67a3e3a6e0773aba4e988bc062f623539d110aacb590591f72372c88228f81dec32ce6024603bd898cb45118eb0f15022a60bc229e231cb7b570dfc91f14f0218a9aa43c1f7b22816310bd5e7601f0ff3f90597ab9c05e8838880ac9c83107f24440bc8cba114f1188090635e1f01233b1f72bc233b18e5afa0b181c835c6465e5088c9e22f284468129a5f6c1f07c3a232f1284e3232f41110f3)
(br 76
(br 161
(k 7 12 0xcb0c48e8601941eb0f57064013d85409008c9890619471f0021547b12840790a02e6238b12d1153648fb83a0111d4c2dc9b90c45947079829af8a8c9eb570c47409c446392530d414304f16b5f1e9423dcf004eae2286c6760e82cc50423afd8e5ed80132ec4f607404b40d593d0b5cb220f83e1a16e38120147193f9)
(br 151
(k 8 12 0xb103cd636e05b46ba0f4deb46866207980d8e836020fe4b1d180dcbb111192390a67646208a67229918884741cb07600a38c4bdcc90094c6200a3a0a1b188e0788d888e058a601473b5c90c23e499eb153110f41c8f51d0407a8f56bf9e034440147b1cb2ddb0092d315991c1cd88d2b70f4c48e5b725887ab1b7007330f83d71852c47a025a8f9603ec4396319a850f10a0e011d2d113f9)
(k 8 12 0x2c4777208f2405013102d64829185f6f8aa0a03428e4381e60448e0ea1a302247075096918b1b96585ab92872c01e53108c58a8c06845a8e1356005ec0f32328e856207809038058c8c090097e84c408c1d62a658894b17b00ef623ab0111930be2ba1886389fd81884918621f4372bed18435f2b87d058c08e599e3f97d0127618c233b5fcb219ca113f9412d0530f390111fc8fba082247cb2d0823f947e5b115)))
(br 66
(br 216
(br 184
(k 6 12 0x18993260621e1fc90c54c54114ec448e3159630621ea3ac96839c458d1a7609e3031a626e164188a9654d8c31234bc3103ab222a66e5ee0561a6e079c4232b590f3)
(k 8 12 0x31ac9926e2c9c87a14cf066f22b3888f92825aa1059b10b43187875640f3741c91642c43cdfac0a966c4e44607211c1c9a1d0d59412d531103b0915846a722169b8593d28644bdc64a383ac91646e2d5311b1b916423ac96818878a846592d0761e6ebe2c9e845868b27a0a8b21a0a91af96e78f617c3c5f2d1514d0a234c622204ccbc3c3d0f898c298894a3e1a5ab20eb0a5e078882f0f5f37b1cb))
(k 8 12 0x8e4458ac9ca0806e5f2639e1e4172f2bb19d2c48e2b988372b0c62b925e83ca0f52209864dc3748b7ce788f620dcb27a1b88c2f75887a864634a12c83d06a4f96448d0c794dd06e403426392f0f302e5ef7215cc40f32f1425f2208e31c9631500d3fb2f2b9b81e6471031a62b282861658c6e02e8e6f9e05c54c905e721e85590547a6f639606ef3aa111633a3d95d620b4e42e2a0c9b8c92d58c8a0f28550f5084638d09027109ab0e342b19302e3a48c69bdc9620a11184b896d5869089f4825a1681e73622a2342d1d3d37cb3f9))
(br 216
(br 56
(k 8 14 0x2cdb85f03dcc1e6fa0b2f2c416ac811824b4540051cb5642d375f0465a930a6c61794c5364a396ac9c811bab988e31cf01293235391413b0dc47b105a11a86442431930574285169be3dc86e1b9881e96aca38230a85eb2c6118461184af85e4197c7a8eb25a00b154687af9b9d845a38b2870b28e1a235f2d0b28e7b9e2c83f9630370f758d03c1f07ac8dc2cbc528163e855947b1cb0bc2ba34dedc2c9dadd1c38c691cc41b809008acdcbcec37312f70c42b08e4c4759b70f343)
(k 8 13 0x471796211d643cedc2f7588b23747b911c2c8b28f6f639617820c0c3a47370748eb21e76e860040ac6024b48d8e03e6e0a1b8b562c731dba3ea2188d8ebea130218e2d09790462d09b30b1640f21ea11b42b188e4edc004ac4a6e42805641b96a144605af2de742128e7614d6e4b94c473a83fedec42d14c53253714d6453933b6f305b620f81ea600829b81f299d8c65ee12e36531fb1591620253935f50dc1d11ac9af025302d1d59970f311))
(k 7 12 0x2c8c8345791d64e504488596339011b997f58059791d64e5d5047dc2c47b48c9817b1318a812c8d89b978c71b8998a0f28b150c89226e08d4322591ca1a8d3741b9062b218b1ee411f5c2cb18ba8ac7234df44bc151bdb8c91f731dbe51a6282860ae2a178028eb2c6234c4dc05d1cdf3c375791a03d646e165e054093d3747b1cb)))))))
(br 162
(br 176
(br 184
(br 159
(k 7 11 0x35c31dd11c69dd356bc472a42e921fa07ed18816f18dc8382e1538c578f883f45e942e4bcc12351771afb82aea87d7755e2387e8128bb78259f06c34a95531b97d1f27c2ad387255310f29404bc87fa40225171f6a56420cf8d607e4d7035e2e2086a8c559ae7c35eed187918eb812188fee8791887bd786ea86204a05179bca05bc6b311700f89280a6af2de2bc3e36b3310db92d)
(k 7 12 0x1c615057429f093baaf1f105663725a059d76ec081f36e87d69c2ad675ce317d67747c5e5bc2c8b75c0a8b47c775240aee75c2d07ee85a03ea13ba3e1a629a15e0c2a0c43d65c628c1bbaaf0597940b78e30d31b9017d6775e502de491f12d1d03e4509595206d0a01652eb79ac97883e57152695d1142ef2b21fa518bcc2d05af47))
(br 214
(k 8 12 0x135f5640246b06be3d0c8ae8303ae626beac9c8780ebc8675eb30a1cc6684e334c13422f99807c5d43eaf2de1421b5a1600814125086974c53413459dd32b7bca04409a6b42c71868727f206d6404dd0587806af848fa988e86c8cf5805c18967c855939040a7cd7e78f2de2bcd44a59143020ff680424c57e34b45484e2d17ab0035f47cc43e4a901afa63461060e5912be89c5c5a3217dca97d1f1f564ad1d9ba0785de566de02c044a620e20de405e6d99a42a8387e5f45e6192d3923)
(br 204
(k 8 11 0x1660d4a1cc2e2cd291d59060ce1564f42308c1c1067f7aa20cfec348c7c2743c555c009180245cd00f79125a48f5426be8799d0f5709a477d85593902bdf4cd6615423760412eebc81f1dd4919bba62174cc6331af07c463ad0b0f5f0125933c8c9f1c85d7ceac00d4d6f3a5cf1f933fac07c45e62a44e473ede672e64284135b799439e1a23855a6a4eb92a26a4ee8bb5e07964a1090b1f15f2d)
(br 84
(k 8 12 0x16b985a2e1688c7b5a118230b1f0f90f73ac23ac9c95e0f88596a081c8b5a42307a4d1f12d470b00ac616a3d7d180343dfac2d75d19e80125b421f6160b42e8ca19d5f0830bad03f50431f5d18152ca3ce9c8fb89acf528e3a15f0fecaf2f7393741685a5e34a2aa84508696af8b22c9d9c85d69ba033421cea48c0ad49c97b80696af8d907c0a9a8e2cb49cd685831f58b2725ee16e7d7d18b22cf5805a691d64e408e048583b98c88f4b4234a8c07b85a0cd23e59230f94f9)
(k 7 12 0xad2f10b2721ca748c5b66169ae03ce4462ddd6f7917c2316978a3851f59e805ea82396b7982eb5cc29c2f555aa3eb00f31dd1642e74e401f3af231dd2845a16be3cb5c49925e40f31dd2741f22fd68e41f1ccbe134201b065fad2d0b4f93b)))))
(br 182
(k 8 11 0x13bf87c8c4bedab4b4a111897492d090f623072b8a17b0c48dfe4c378470737d6924b564118070ff2496b4846a125cb4284265cc5fe5412fb65a475907f632325cb6541387c8c6f08c135a4b92e12925a2bc980e92e9a5ade475903e4d2d05a3f7664795c37506aa484608d248e13b65b5610411ea83524310ca5e28e2a88d0a0f86b7ed96ac846035e406bc823ab06eaeb8165bdfc923ac7972d9543)
(br 184
(br 179
(k 8 13 0x20c5a380ecb88f1608f3f161e8368c823e21062c411f16f7591463e22a9201a26462392e92121891c974915034dcdf98826badba04298f8bfb7ac88e9708e3e3e20463e2f23123aca0ed85786ea87f01cc436e403abee51614adefe5298d583eaf45813b7bf8fe63721afee0f80f323311c7ec00f7e2f169475d0697b8b4ba4827172763edefe0975d5e03e460fa84dc83eb2efe6386194c40bc407bf03e7ee76cb168e0e8de49231bade491f10c6341eae9bcc5f517880d0f7bf8b47794108c551e8f819a76388dcc1bdfc974911d747c4540c6e47c31af0da395)
(k 6 11 0x1574228dec460620701c5c073d1f7b0251f0f7060e2e03be918017b05507175191b9ca84adc91803cadcbd80620f2b72f67a7dabc7))
(br 180
(k 7 14 0x7b09a11965f639303d5ca5d9e1168e7683b62381afa02d1f9c0bdf8390bcf80fbf55cd048cd39348688f0a0e4280d3e85849ed696ac82f91b18b97ba101216059c83fee8d93b0bad012632f862c8591d17c8c7fc5f1e846e61ed684867ac8fa84372c391e88c1ee780b071e98ac8391e8ff8aaa50d3421f3d09ad106134d20e349eac8f83109a10db92d95)
(k 7 12 0xf7578e072038695dee4c0df26e1a4bacad134622f149cb570f151ee558c0ae4d34b270d2463ad090c75a00a0163268fa81257cb2ea48a8658392f8ff8f887a4805839bc7f35a17d3f96923ab22b6e4125a44d03ec67f09311f504d6f7f59bae18b20a9646d9a508623e13960398498e181ee07b82da4635ac6c75d952d)))))
(br 122
(br 174
(br 156
(k 6 10 0x7d3cebcc411934be44de700082b1f3d79a6186e674d36338d3401405234256b193ac20f323752f)
(br 176
(br 86
(k 6 11 0x3c85f3a51a74234f11c6718b4742d23cb1c6c623ad4eb7e9789a61565a3e29a630b4b3a32332cae0f8945aa5adfbae718e316bc8e8312f913d4012f9793aa68f2753397)
(k 8 11 0x975d5e0149423b9650d423250d44bae3b0071d1197886625d721c233538d0e2325b965b30466a255784aaf3b13a66498910bdc9291ba978254f30143f5e05a3a01c943e4323b965311a6238168bec919290e631988e4cec27067ae1183f649a1983a1e1ea4a08eec870b48c14d6fc08daf2c8258ce8051b0b302d6b7e918056fd1d2f1015168f89988c02e585a23d56fdd738c47274ce1c014d45c439123b96579))
(br 161
(br 196
(k 6 10 0x320c93b4c199d2cd5e1788ec2287adfbc9a6698083e4584c046c3509c1fb45bf337f8d0650f70787ecc620f81f6524978bc8910f8a64cc3e0fe6450602fe3a03eca8a064cc49012747)
(k 8 12 0xf822978b87a8057909c8a1d7f5b0d30f52f190f432076e644b99d01fb1f198b65055e79bdf2f5c48aaf2d3ade609d7c13809682713f61ee9d017f6f78b4904cbe0f81e1ea2e0743c0ca6588860a3f8ea340405e2021fe004becec53651143b7ef20c4023a00c6bfdc85e1143efe3f613276f206248df663a34becec07ba488d2fb1fb7f018b1fc0a69978357f34cbc7ec0f0302f10f57f0df676f24701afad))
(br 121
(k 8 11 0x1785e4d0911fb33457f1231203e443d5e419a298ef25c9892257b300e2e22e4418d1d5ad864fe5944bab89123a1062012300f5645c8bd81e01156312e65a2c999791872448f1d2446bea440e5eccc5c3fc687f874da151063734ed290e002fe00815e40c8d7c00c183c5c00bd8017b7908f1c00bc9ec17bcc388e86e4005edfc0ebd82f1119d8181197d9d80bcc580ebd8332f1fb1701e232f03087c7118bc5e4237f01afad)
(k 7 11 0x234850090d078e4ba6c382e2ec0a2643896cd942d1478e008b8b451e38b785bcd24431664a27124fe02be0ba845b721fc172f8fd80d7d69182d4d07828ba9e4ce1c56b180bafd69691846bd08eca0045d443fc5d6d882707ec80322d7eb48cb4942697caf7a006b4a36f34b80097dd6c5b1811afd680eeb8bab544de608c94f316972d4915)))))
(br 184
(br 126
(br 88
(k 7 11 0x6c042304d63c3db906360206669e49a03f61aad5199817330196b1c8c5b3d98c832d1b809380e939b84d1b0d49c1b016317e9a011377464df838cd332fc749c0edbec7c41f1ad079a8c6cb409c361a0bd69180e017bc71f)
(k 7 12 0xdc8fd8ee12e5a25ef55ccd34439696406dc451143e62134cc1996928460e0a8d88b17036b223c91356c34ae1b8b42d0fc58ca3b289a0cc9418d646c047ec7608c94470108e0276ea08c940e490460e77ba01a46871709a0fe3eaa2c644507d356d96cc04ec602f72c25a4666a100e06d8d65240407cc5e25c8fae4b286487bc582dcc96846c3722f1bf16c2361dd1f79))
(br 176
(br 222
(k 8 11 0x232c83e21c46d60948eac0dac84a2d231f65b32bc0b466ea9a01a5a4a47ba5e3584d00aca1cdd23ab01fba2fb27a9941197ba87ea5d2433264662e03d654c29acb287c439a9240b596e41f19eeac8fa8b21f0ae1f1207c54630691d690e179bab31f61f3308c87591705c3e166e594b5d4631c796a538c5a1a0bc02052517233b7938ce30a81f1f507efc1fdd591d0252d87719c62d594d1642ac60e4074e068cd8dc614c3e1a5a096ad5e6b172381)
(br 110
(k 6 8 0x23651f70aeb23ea8ca3330b9187e80b9187e87deb483194f265d3ac8662cc0aca6a0cdf42e2d2523b9)
(br 159
(k 7 9 0x7e80d6fd410170f70fddb1466fd15c7d43f416b7993c4dfbb61e5025e21f47c799312ee8fbd69463c8bc3f4816f510279d76fdd503ecb8105c0f3979096ccb30c4f22edfa05de43e18c9862014b4b38779351f5b9)
(k 8 11 0x4b90f72dfa43ab43596a1ee52e3ee69ea81792972f2660161e143e0787c5e311d52414d645fae07d644bbb021565c55b9125bf41a9550f723eaf34e9a0f82a2d054980e6e5ab92f2b24904aea0fab281f6531374b9bf2fdbf400d685b723eaf20b44e0a2504a0116c2acc086ac4aad65269c850f868e806b7ea0b6cdb9715dc62bac818ab94c3c37cbf5647c56b47d0dc9c5783718b34516679d70159d563))))
(br 151
(k 8 12 0x546c0a3e12e2a0faa9683297bd4d02d051f05c6e5b96c2845aa9b96e79154bec8b51156b48b492d014700f324c91b2b54c0554dc7f24a5c2f7a0680bbd86dcaacb47424a98642e6aa2c0b8f82ef7b62aaacf75a5a461348c230e8791697010a7162062d2e822f725c3cf6c19064cc26999180a97e4878c940df8f822b24e4465e19010fd02b92056043fa04554c571167a2286c3457247c2687c1b02079569a1fc91343ea64612eeaab11c4739c911c8cbc495301ad63)
(br 161
(k 7 12 0x459680938ae2b8e87857168e8410d63083c35e868c9c38db902a3e0f202e6cb6496c581f168695c3cf6c00e38ae698687980c87b8f827653c87c197b2d8b11d1a07c474754746e19041fc05ef1ee5440c855721e035ec35190a8f8eb5287ab87e8068aaf81d154049c3760596c98d0f2d05a150f57ad)
(k 8 12 0x10ce3c380f3db2f4c61fa0058eb48c05f461e2d5ea48450fde83e0bec23654107a0dc9c3252886561af76d24b62c0348c018cd34020f49630026255a5c0191928ff8630f1164a46a60348c7cb6b45406db88c235f091330d571069a17e1cf71a4191d08aa04d456c568196c8c43851b9012f2b8012f7d8306c0248ab803bb1147449017f000badca89668d23406b4bdef1c5591916f62b854577b192663123db1ec0d2303cc4c13805fc7b65a308d5c3f4570a81e017b03607659785e5707d8be57cb03004622f00a4e0179c923ad6393)))))
(br 164
(br 176
(k 8 12 0xb0ca1fa0570fddb1650f3aca1e607edd4cb728e6f894d512e9a5f2926a9d81b11a1cd44a21ee5aa76ea0948c9bba2f8333a06564172305b3233874edc87d6f315c3f42343966743cc2b8b43c198c8e5650faaca10e4bba2685b0f2a2c8670f2e16a1c011a93567542ecc0fd195053a0594ddd57afe7846015944d2f9d700f82b2acc3dc1f2f9dd03c5a3987b86a20c9ab2725f217aa0cc2f94d8713a2a13a49934fe4be754e5665c0ca7cae1e0ca0f533b3269161c03c8abc8c004d464912359b931)
(k 8 12 0x42282edc48dc8459b97326020dc6d0a8703db7f2fb01eb6e2bcbe572622686e93457fbf1bb9e18b74232461c16d98c85dcca82d4885d0a4615edc6213b22dee0695c3f403db7f930b42d450cb6e490f000c8edbf802924e6e03e4380918345c9d2483f465644ea380d754edb96e07c65943f44918ebca879863590b36e43854b2ff26134be2d063334d57151ba0085d982d893a836029ab2920b26601d7033872c87a8fd8b20b61d342c452680621cbe5342c0093964594d75b703e4d0b319597))
(br 204
(br 176
(br 159
(k 8 13 0x4eae9441d789a1635b7985717b98172f3830fd3907c0b813740175efdba008d52a161eef21782e39c8837d8f8b79a741672f2760d9333645d64833996bc833390ce74bdd7540c64c55eb90231dd4da5157ae204629bbaaf91cf10b4e2d04ebad3878930d7669cae09867b20efae3034d99f35969c819d38b400c0e25ddb33aa78ec8790f3aa09260be4c5b09c0e7efb26627221396a214645a6b061782d25b3d917b9)
(br 119
(k 8 12 0xa7ba2e47594c4d72e40f8e934fe51bbb0216425992ed9a73ba26a340b6e4bc476fde47909caf125e46d8cd73286a9caff9bede4ccec2bd3ccc426b2d989a09ab3ba3eaf8111a248eb7f8c60b624744c2b4576535e47d4b32e4bc392bb653435ccdf4492763079dd39025dd81095e4bf40fac084af3723aea09aa657364535f150729f732f9682c8e8ed4caf075a27cae5a1b8c8aeb37202d1dd95ff0b22db375d50b)
(k 7 13 0x468ea8d5f41859d71642d3405a31d787cf08fae7911dd416c385dc8d30752f391e825eb5f08a9a5b0f721356a26ab8ab4c12c0b749d753cc3e799ad82382d7c9a2a0dc26172708eca8b0674914178b8b60c9ab23e3c83b790bc2d79330eb022f0bde534558b5d51e1c1e4b474171b9721f12d475985)))
(k 7 11 0xcc985b2ab603ec43d2d87c4531d2d1503c004e564d45993054b202f0f152ca08b35aea9209a3eb32ac63188b22f3ca26cd69688733d4497ad2d35150b42a03e5a4e15a5a1f50b0f350321fa0c8b5442f8a316b60f1525371f44607c18518715a5f0742079b8bec60f21fb0615b19320c2a02cfe79166167f02de404b403a18718c67af88b0b032d23958d))
(br 214
(br 176
(br 159
(k 8 13 0x5a774612b920389cb325d90d60c645c171686a0f9886a3379130caf215f7e6081d3cc94c4590b0f0175a8db30b459ee80eca59858ae8779ad006bc0f16ac8fa887791781717acabf541f2b835875a839ba5f5aea00d7e44724c4a5eea0947ccd7924c3cb7d9bd49d75252f0f01d2a93b33b3907933130b2f21eb3134263c8780e59b31f506e9997ceba88e12a4cbc93b33b91)
(k 7 11 0x135f564064dc9c26aa865640cac8170e1d0aab29a1b8f23512c3c6809681322c181d9361dc672168bc2f9dc3c6809a629ce4a734cb4345f16c6845395a8d44e1ccd6c2c9c8641687c55d3473164e41cac968e80b551d8bc16ec8dc66343c4d11b0212bc9686a16bc8bc8b06268bc4d791e51e1c0b433168fabca682d791d1e4df2682e2d0765475985))
(k 7 12 0x1951934aad885595080f932161f1d540058e4d75952d143061183fa8beadac42b4bdee864c19049d28df61f551017b850320c80938bec903ff22a5ad0ab02c90cb3d443cb403e96fc065ac851789e187f1fb2f734c339ea2b66e0326eb6230070f4219831d73c95a16020642c012db25e47c3105887cf791f50017b1ff016030633437017f1f3b2d958d))
(br 74
(k 7 12 0xbd696816e1f252dcf510b6b4dc45a88a1b1ad9333d172a0b24687f5833dd1026647af059c8798d2396d689d7905af31a2bcb51f3c12a38328951cb412a39cd682d11872236f3ad2f13575c1e45e1ec6094bc5f4ebc9985eb323dd03e722d23413b9283591f3908701472d1069d3923ad0b1f761)
(br 64
(br 190
(k 6 9 0xc60f316ed82a2dad0b5441347cb6540b0852f99d7901a4a35810ccbd8407a85542c5464c87955b09a5b07d88a8b20084f8e4d952dc3)
(k 8 13 0x2f6794417918510b2d02f9ddd059cea8dd051470f70b2d0591d2388c0f0b48dbccbc40788de40f9a680e464e9997ee82ce6b43b935b611d6ad77455ed9456a05a1b0e2349ad63fdbcc06a5eb62d515a823955a8d313ad9424a9685eb69a2d92a5a3a5092a5a594751d71642d9516c952d1d0be17ad232f16fd2844600d6f79d11cbe2a226b62d88d5c3f42c85955b51843563390f126f66488ec2b30a0049c28e4aca54b4238665ec238c35456cad15b92b2198b65403f41ef5a5f6a3983e2feb61231f70f3))
(k 7 10 0xcf0c90b1789688779b1ad1241463fc043e0fd2f12fc9208e3fc49d6945bf4bc4b12c96cae1faf205d9fb60b5e45b67d5a894258ad90240bc96b7e82c87f9e6c4ae1fbae1343eb21343c4726b5dd0f3))))))))
(br 98
(br 218
(br 176
(br 159
(k 7 10 0x2aa94eb528798128f8784a128fd08561fa9190943e0361ea5c756059ebd71a77434808d30f72bf60491c07dc845645cb280f5b3dd17fcb34f51107250a772571741ebe441aeac1a8147e4e75f221a5ac65b5d5d280d410a334dc84a22dfe34d5b580fb83dee5bfc1f4d55512d)
(br 180
(k 7 11 0x72a84d943a86e4e52968472f186be5152ad7a5b296861c149307879ed2866424ed7c71be813cb16c6fcb4a17ef413e5151f0f52e3ea1d7d6415a8a5c974f10445106dcaa8049dabd7c5fb93965d0406dc8b2226b81e226a439722fe5849fb80796445fc42557e64e67672a5cbe428bfa8875fcb02436e5bfdacb90d30ee597132d)
(br 117
(k 6 11 0x1f088a8371571f2af415cd2b5eb096457dce5730dd96e5a51cb922f9150f172ca6b6c9cc0247d774cb460bf0fd8f84e592f7ae56919a1e33554cda559112d)
(k 8 12 0x5a0ad21f2b0444cc9d982b0569870b29e638c5f15af770b90f6508d98d37d165a74a29794d613151f9d054ae508b487110d30f7a9ea2dd28935d4515457bd5915c57bd38caeb62ae1c8707a10795d092d38c094a9682297151f0d17aa109298020a82878322bd2964e509954547e75342f95c543d8702fbb92557e1e84b92b8119d870bf3a2bca2e8013bd709e6760042576bc0054554326584e9c870db90aaa359112d47))))
(br 174
(br 156
(k 4 5 0x699340ff18e85fa12303d1d379d)
(k 8 13 0x6e069e8272208d8f2669abcb1578f2e0dda491b90697fa10389c681d1f523a342346ee86e1d0ac3448893015fa123af07449d09185089c8c6dcd681bd281eb989c8dc8af0b446ac2864eac04c6874dee72c371722f561b8222a7b3a24c8909a10387a91571a42a0ae34dc7c3f4c901256fe074dc0f958494327ba143223d1a4b4aebeb6fc0025a0e63be8f4c726d083a016848ca3c791091421464b8f224726168f45400b72568e064af1c2443c42b3ded348e9bb28d204a68ab1f51fc8e8915183f55a3ea169fc9186e2f90243afea39d49))
(br 164
(k 8 12 0xa85f153d01f1157ca8c8168682e47560f62d691d639b83a2f85c8c1ab2002b22f9d703e1fe50a7880d5907c8c3dc46543cc692ac2a3ac70d21a0be45413d45f21227569a558feb7348a8ea483a2ed781f150756446565c096b8879309701158fa84bf8ab13066e4175902b2f5ad20d2730a8d356262d2755a1e87eac8b8af0f55fbf02cf69d9bd44402e3d59450b3da3e221fe0e8b701af2f9958d)
(k 8 13 0x4ae3ad8197f2556a3e55a125400ca80795111d0125d1150e232b8e5a0d2665a254b41c7a21c340261c46be1f5504612952da101d11cfba482d372ced8ae2d0b565440e96854a7c8d47c8e54443cc079828b48f8fa514aaf9b81f1907c24f56c2adc8498243eaff963b24cad1d84dc97d8873de58ec931107b093d4882b1f37b9bf03ef72b420d4641452efe123b1472c1a5542415aa832d65903f6aa1fb9a5ac2546e4bec285fc24760f4572c1e9bab41ea855546e40f5456446fc50cbabd96004955e64bc8f21f578fadc95e7607c3fc1f7f11952d8d))))
(br 210
(br 176
(br 159
(k 8 14 0xaa1d15263d76e82c2403cff5560b5ff08b4834c884b560a34aa8d2369f070879369036ba1d036c60f0509570250f4d02eaa21828480a0121848aac3dd720a6b80de803a79859e445a426a44047564077ae0b012f934816af5d2f011a9550157dc9d27caa32391521ab7aaaa1be81e4a8360a1a0943e7e947c1c85c141d34805690040b5e6a7ea048d2d34a99835af3482414340cb994407dbd68d0d5400411218d9ad78740169055b915445446f5431f9f2d)
(k 8 13 0x26f4690ba5e399684d08d3a51a6096934c13065a3e1686e0a9f698692f5e8d25b0e24c6419376c95c032cb677ab219527670f3a662b8093f7df21c014399814fd5264b8b2222cdc90f7a00814591b1592a5a0083e0f056f5435510e5a064bc092da105aaee31f0d02742592861ce52f41e26ae07ec97a2c87a855675340138ce31bd28f8830aab257911cafb843597315c6f4a1e01fb2372f406c14fe44564bcc08a95667cb4741add824399b8d804004dc7c0747282130f57831ae0b1322a978c551c88a0c92edea028625d5c4559b4c0b011905f20b0139bd5963))
(br 174
(k 7 13 0x372845095b24c9d30e848230518d8e721d9334c3a6f7e0034b684ac143a1455404247b11b1c01c048c017b6350c98120561e3da3a6eca18c47263703a6309009c880356977b63933f904da1022260fd63ab1bce8570fd1365c4bc388e4c0043f424df1d24372ad8c046bf86c6a39db5)
(br 184
(k 8 12 0x570f325554bd0443e1e61a9a1685caca54b41c742ade8ca08dfa043cc8c7d358d7463765eb4734b879b185a284922986de859054a92a1a5a9a1b811492d1d0ab4229de82b29aca54b48c551ed2a00b2a081c04cad089519298f617caccb8ca4f50149636fd012168e9f400b187882d09a1650f6c6118024d637d08e8655bd4370ae6eca25c02129203c3a01372a83a010ac32125aa22bc647f9707b63284b5cc3dabd8e442d370195c7)
(k 7 11 0x117590b918301f17955502c8fd8fca8c82b96526f431e468554595086b0165f282b37a0ae19398e6f566558c2f4241cb187565244d0881f17c242c223f63da840654b65c6dab774572c83eab2b87b9fc3f47f4acb808dbdd6525b65088e5450cab7a82d11ca81fa1b56fd142234914223931bed94223959d110f3))))
(br 226
(br 174
(br 165
(k 5 10 0x3cc663863ed1ca68c79131cc90e661852ec6c70f930c79125d8e64242b37)
(br 109
(k 7 11 0xc6fa3d0bee26becc8178d69a11a63280d088cd6ac65a5df4c63d15063a5a12956c2a02e6ab646c22942a1965003066a234640e848fd8198d011721a56d26e6587fcb4b9fc992510f72d2e3ea329922e3258cc23d139db5)
(br 102
(k 7 11 0x8c15663915e0aba69922462442e46c76ff015343c931aacc3087ec8c143487853614d152bf4ccc234bee858e698046b20c69b84397cc6956eb0040a2e0d7ba4aaf912361b913412025f463c3d584ff029a8fa03c8c991cc8c98d6392605230f2bc8ec75d24c34b08aacda60dcc2692b05330c72fb7f11b5a08d8544619d4f5092fe5dd70113)
(k 7 10 0x244504cc96a022e81e76a1e2009e8120e94ccc1d0c732350901491a444c393a973d8af9123019314c1fd8924c63afa87d47f44b97c98ebea4baac7d414042684232acba0f00802d2123d8d247263f92e3ea308f676d487118013d1431a2369091ec610d2266b912393b907))))
(br 164
(br 151
(k 7 11 0x3486ab40650644208c9eab634468ae7256276345c694e8c87980360c5c320e469e841934642e54dd14c2d243e420b18734983c6846a29375c172a054741d04b1a4cb85f2db0be674468b8e6b4488986443c8c6dc8c68d9708e1ee268392f99d21c131bba0dc4c1ea07f44e0c9a165c80b2fb0f7690f961)
(k 8 11 0x49e84cc491a02134211a13437e2640212ca29897990084a493e09132ca0f502c0432979502f2a4a8350c488664d2b1a0c8261714c350c9597ab21c469934b0dc838d37d1f4977b090ca009a81f2d2326e0f43e52e2a0060c07cc1858460a83cc87323965950461220b2c8a25190257dc0479633720c832461eefa0b8e4d24b898130f91a65c3dc55847c20c8ab430d6a18460d185562b910f321c098680b4163159757))
(br 184
(br 152
(k 7 11 0x7f911edc806b981a2e3e865071f5fdcc1ebf9ae5dcc1826001ab0f9654ad1b18924383c12fa0023eccc3c983bd0cc8481204a4a568dfc21c46017f6ec985dd73f8497819370f6017f32ca8fad8049ead8f62b0ae8c3cc959757)
(br 180
(k 5 7 0x334b72826e105641ed689b183da0dc887932b4247f9513a1)
(k 8 12 0x1642ac6118542be5b1d681f0d2b879815d907985f232e4a9c74390ab180cd184a2f720e547975a46c20f934249b8e669611d0d2c2460beb4150f95cb32ec6dfa0b2a62d8487d84a10d00f54e134a15611f1d087690395c691a67d26b2048fb09180d5185949025843e42b9ff2eb48c7ba1013068d8492a0984bd81213151f061171740f9096ba30b2951b12afe122602c63ea164040f11f00e461f194058c00b19ec2f83a10021232a4432c90240afa52864af4e56152c8f23cdf95eba0f8125d0565236147)))
(br 84
(k 7 12 0xab5bc724cb21e43d241f9563087b95b005ac879ca84a55b2e51e9c5b06c858987c9e8e5961150e73733a07c84ca5a12d826098fb9c8af059c8d31f0f9cb63027962bc1796721ac7c09d794621f65642d3e43e41a898afcb0255e1f21a89c8802004d67c645939b92361)
(br 204
(k 7 12 0x3482f5a3e284bed2a1e8693fbdd0d689922439ecf6e41f42b0087cf56f1c6909304bfe3add08ae494ab1cb84616a26460e41823696b2d432263e0ae72ab6302a131f8d043898387cae2f3905e2501e4c4eac8eb48703c7420c4db2875ff9d1cd0f1a24c4f8387c953fc49838bcbec2bd3ce4c7d4128f8d993075ff23b961)
(k 7 11 0x5d8d435a05749630f019c731d1ada865c3195c3c4915c068cb258c1c8c4a9e9256c3484ad463012d23e14c1356957f13a10f307ab614b426f1a0e44c872b8648721d34e6742c9c8e859284644d0f1a0c9f457130b2be62e04ace1c071a56659a1ccc1eb3b21ac6409879c82722398b92918130f03c19237d01616c4e3446122c8c8089324cb3335923871f561b9))))))
(br 176
(br 190
(k 8 14 0x1640f156b21c2bb2094b2355f03f6526260bf4212719c62a3e718356987330d0050dad81f27b0e0b45764150b7642e8247c5e43a94860ab6262050c051103dc1b1647d41746baaa21dc6b60bd730f42718547c34a121c0f15d90e5421153cc0b5d17cad8980f4f3122b6a11643d75567534551645ad6168870496b590e0496aadcc68b2e30d9dd0584894572a94e72b21e04a1e218fee9a4595e858b2225a3a01ed610c3f6454bd00f156b395963)
(br 214
(br 179
(k 7 11 0x2c9c85151aa84c0f40564e413114b2734e8e658096951aa84c59391d06505d69c8d60bfc3dd55448c2fd690c17c24ec8a1187c5686aa288568607b9fc8564fa287ee768e1e8bf5a049d85a0807d4ad0df44f887c56861ee261dc05a9990388c439a958865f096b0d17ceb4f10228a75ac873093b5517d0443ac8be3f74c80f5f392503d0e6a02da4015f096b8d)
(br 147
(k 7 11 0x2842432d98d2572cd6c34cc1a6857c53390097d2f83e69c2e84ce9ea680584896845715685cb2201e54652842c24ed251a9e8070f4ec94b22c9a9ca385f6071ad7cb31a3e815d48b26b66720d5a4120d4146693b39123)
(k 8 11 0x29c8cb27209826766b0e4aab3221c8595591154099ca0c59914715634bfd14004f56417914e60c164ae7f23a658121f34e6c954af3b22012172246bee024ec3959122464a7196439489189123550349123137914212e32c8559123eb08c911e8e504911e8981ea12c8a70f23552b731b259391545939154d92b964e675341caca39c61a394b61a3935956340263eb654aaa181d9795c3ce47903c2c2a84cd61ea072591237d)))
(br 198
(k 8 11 0x795f02b0e67596f43b2359145060aaf8f89da312617c84ce9e4cd255f10c8d21c133b7a598249d0f235908d9a0d5a9d69d0557c05455231b1f543091fdd025230719bd6431e44a46b203c9a2a21ac86b2a8dad4250d231f1116a463d08c439cced18465f73e87a2a07bd280d0489c18f82887b812764610e7b3b7ab202427c65eac8cb0f0823e049dad93a6bbd150b3525b0550f7050ed7f5093ba1875f0b)
(br 206
(k 7 12 0x72795d1d8be10cac3f46119668e76ca319d64610dd6463ea8d17c2caa9cce89d3907d53abe0f87d50dbcf74099682aa896d29062cf58d606ae8ecb443898b684f40b202c67deb0bc76e65100f3b5951ce9c9c638c349a012d015415963635635d0f21c3500424092f5d03c2af680424ee84078a8d6b253a844d2d87bd5f0b)
(k 7 12 0x2d0f7231105a1448c7c4504d718c4323dd02d252311a305f7655f02a7a21e8ce4a33e84a3184afbafee89a871188ce80b2f21f1cc955246221ee034bfba6ea18fa07d3d4ca03e3ea4f532d29187b88ed8ca17ebb7403e461d4ff65114104608fac631f48c7d0f742950c63eb1f0a2eb1f2311a30f3)))))
(br 126
(k 7 11 0x2a85abc21c1c3f07965b2bc63cb0231f1157adab41e8dcaa2d010411f2dc907d0dbd05a3eaf03c409a17bc75bb9430f60e914231f5b00368d8d64463f92221e616dec2690d658c07d8d640f9e8adea840451201071d13412a115cd651aa83b1857074387aa109c72d97)
(br 156
(k 5 7 0x7a5ba3013633921cf6752e12f461448dbf44408a983f92971f50f3)
(br 76
(k 7 13 0xb43545057a6f50412d591ba381ed6c569fe048fda8e3dc8a11465a8e5637a8c915c1a565a8f72ddad4312282054f674370f722375b0dcae8c9d64811e44dcad93735a324b46ea3ca1ec3eb61647ecad92d76e8b28101a6eb6c9110f3)
(br 56
(k 8 13 0x32ef5ac529be3c6853dd0f30b2c62d31cf4c718e4e865c158f91a630105597632e6343c8d06f7218f2ebd0c1e60240f5963970bdb98d079837b9e53755e86820af940910d658c5904969e97a8017314c8dc9034bd8d034aa3963975914d2e14ebc013dcbb1c98391a658aae6972d0057c6313016a195a3a34dc631cb5e4727435a1683cc3f84e385a0f30572d9fb84e381e6728ec09b92d412f501e6b60fe392e5a7a3252e5a11c98012d0aa3d016909070563e11c985a03ccb43416954048c0f325cb71c0767f3738e0f38d09a151)
(k 6 9 0x23689abe968f4e5395f42b2343c2d353d07c2d05a13701e6972d590740f01c8f1c23a193)))))))))
(br 90
(br 202
(br 164
(k 6 10 0x11b0e235f1eec418c762ead5f07a032521a5cb5622a02a4e1ea288a064680969b832a388ad23f625d8c17079f407e8b9ec687a81d65124ca8e07bd67b65690159)
(br 184
(k 8 11 0x3d8542b37000dee36b48e6f720f617f3879c981e6c7951314e19372a86e9563007a497b18ad18ca0ffa7eb40f0f21e15918ff8474156b28232707cfa483a759ed068a0c8ca49eb09232f64e1e8cb1d490187819010e959b80e4912474061463e292d27580c80b2bda3ca968b334a482b2d47069490ad1cb4551a48eba1963a307b8d3725c652b2d25d8eb455004c900f59ec0d97630f359)
(k 7 13 0x952d02a59494ab18aa15254b42cd69252ac6ba01fe162ab50bfe5b2a2225459ad2d13c4371452a5b9f9603cdcb201e6e1183e85e64d2a7616a54151ba5504370b25aa2508f25b2b9e231a08c1388e0ff32ccafd6cdc9759db1e4597b51019eb2242ef6c76a09a277f5b39c971f72d950f3)))
(br 218
(br 180
(k 8 13 0x12e5a2a214b4dc4396af4af34c2ac8372c8b25a2201eaa592db910e5a34926eb0b620dd7c852164c2b6201711b102e22764a09c64b10f372d0d20f5542f5e5ab2df6a20565937b96b8b6a10b927079b964b5e42c64c0396ac8fa83dd8c9966f5a4bec07962225a5096d7a0a2225a2a6a019112d270b1af350f0225a8a6e0dd7d632615eb908a896af566fc00e1c4734bdd083b088c87611870f37257ba8ec0716474d2af111ff15eeacb1e52eaf11172d07b43839679c27750456f53b0067643d8ba8453be70376f176873172fc38097cd796211964f6972fb69bd95)
(k 8 12 0x38795230a82cca8a9e8599519284066571c248ad8ad84a9e8a8920a96656aef42f5243a2a10aaa3ab20447fd7a6897a4388d7e397a2c81c447654b65c1696e5cb516614464388e84ae2c9690e0ac4e1a6e58c9ad8460791e84ae03c4e6e23aca54b42d1a6270d372c64c97955b75c3055addfed858969b8b15b11c985ab2a215d6c3848bce2b839380e3a5b2a220644726169a4226e066ccd2b24b845571ce072701d14b469591195bd0f3))
(br 182
(k 7 13 0x6904726fe49ad4b74606e4f0a498788d5c0091ac8b25715cb30a1658cae462bad893232943c08e4cbc4c0391823630f590330a5b11abe1ba8f62301791b1c9a544c4a918ab230d0bc3eb29fc3e4722575dba509f5945e7f0d5ba3002c6b22c8dd5d0c0652f2601832672aae03cbc48e6959bd)
(k 8 13 0xa107ba8857308d422e004ea5f962659ad0a129420d2c1c2d69bdc810f265eb74249815494ad195c1759639718c0fa2ec6b21f223dc8ae8211e846e164591662469330bcba4b1d192b8e164dcae0dcbcae59830a82a0540c8c06a145c4280bf9265e263d92646178ad18170f00ac92e11e5abb1d6a180051cf55ab201965952b80d1759471640617ad430830ca8e332a0e1223d830f6345c490eb2a8e32b21f203327079149a2aae01edd49b35997bd))))
(br 82
(br 202
(k 8 12 0xa8c7492d02a5949630596316d6ae8151658c0eac9862a5a922212a7f28e2897b86e288a2e65b5a16ae495410472d591b85abfe9e2164dc95632f7cb0242f2fb568164f7965ee6e6584a881ea845a0200f38a12f7b3cb953b1452a231a054b27a2cced621653cca66547db059839102e635939054cb29ac9ea48024a692c6b205359588c60f70247c4b4fe524565c4717dafd5a1685c475f3711c5f6bf0d22e97ad598dbd)
(br 176
(br 164
(k 7 9 0x477ce1697c8ae590b2322d5fd07226009645a2f06268b40f5973b30a69a2a566cc1c9192e39590d435ac9c968f93e4f968464a0b48c2d9f351b938885916cf80c164fe47cee40107cc92320f99264457970f70b41a86c382d3959b169)
(br 179
(k 7 10 0xa50310eb27ea5caa89f011981f305c6951b1b95ff0811287d9ba86e0f0cc0bafec41d644474091a45ca69f024e34d0510d9aaeb4851410bc18f8193704e7c5387110d02e1ee1f70e6ab7fd111cc736bcb06b3e35a7cec1ef721e4d2ab098351117bacf80219aa47c270fabcd57cc069c83f2a139a4071f9f195123)
(k 8 13 0x38c09beac8c62bc88649f0dd3e33964f8c66a0ce944fd38c62e02b2721e366444d1913ab9134bfc65060238c35cc69869c6c74a06403394d153225500c5e3204822d3561b0f4206ab2a3175581e2968d44e4179d8fb835391ce441ace65e67d39ad092d213c6445939d93303e1ca7c1da4392fa91062f3fb51869011c8fa5fa34cfac8be581702e32a209c4d255d3aa78c7b81ab4ac8171902ebeea23e3e6008130279024bceee41d8f8028f9a8f98128f8147cc1f3b0d227a3493306a4e2bcd56468b48d41c5e068947c5c2c87c5fa207d647cc6949a91123)))
(k 6 9 0xb20345e460c13b062e01c46bee72aaa1a23e2cd99a65464348b32b7a1630f42aa04459bd491a422ad0457a932a5a2f4242983c457ab2004225a591b2127b07d66b4bd49956397)))
(br 74
(br 202
(br 180
(k 6 10 0x11f9c125a2a07c445e6e2f45404a381e092f3717a8eb3b605d925f5a067bca38496807c4f7e5ee0fe7888b205b32f2128e6ea2001d7cbb305a4e67d9802191f1195)
(br 174
(k 8 13 0x17bd9e4178087973a4d991809b9813734fd79c70946388c7f29220e66b5e407882acc2318c475a3f901654700bb29e684132d47510f28e07a51b108c265a8e4a0be032d2314cf2004074648898f25a7f2c61e58d621ac3d2b132d4749151ed3a1467f322bd231ec150137f917b3f91eeb58c08c7f2f32229d6e3c980049d945ead00c123c938f35a92c60aecc2711c702af25fd68588687c70c15864b4fe546a2089990909eb324ef29237c242d15a240f12701654737044b18f8886e1ece891a1230ff4f61f632fb5)
(k 8 13 0x1b964128b23e222c9951f6c2d20af40fde91807c54c7d658c2d11b1d442d118233cb26b58cbc5989cb409c062a092d230542d79054b3d615a27263701e01b305fa4612b2157b630271d246304cb42844cb5440f42715a489968a8159fb8f8320f88ad18566d9fb969b8630a78629deedab7accb29805ec2d2b59470c77b2731cca3e0b48c17ba8fac0d8f8bd803008f88fb182d7b0fe3d983e2f16b807bf65479543)))
(br 176
(k 8 12 0x1b95b8c57286ae1c27c9c444a8fa7d0cb450c382ce1f66857b226ca1cb257844d949979679c0bee8f885daf08d18c887d91265f7224cbf740789f66bc13c3889cce891792045e1cbceb836073265e8bba1c817e87c88e72cd3e517502875e0dc9c370dc9c39208266e8b060e404431ca2ac88b18489ae0a035e002135f021687d8901b4a2712998a525173740a9512968f8885a024b75dba13e5a4e2213e5a4a590042d0509af7900a014e4cc3c03b9ebc21f389f43a313e5ae62a85b3e721e4a04a0a578099c982d01092f23)
(k 8 14 0x830cca80f8cca888952d2f417caa0212952d2305aa293012926e0083deb80d9cae381132f3809dd00401739e4fe55c084afebeb409de48c0300bd8026e006cd64118075ce7dd0949005ba005febc598381f1927228131b01119563430c791491a639c4621e3c8b7dd7d682f8096a89422b4bd7a461ed941c85ded255ac656e3c9859938ada61a0024eca0733c82805beebeb40049c45258c49c73706e231a60e08d7c058c2468d8dfebc37118ab1f6311b5e5)))
(br 174
(k 8 11 0x134b44d7f1ec560e0ce4c0ecc83a66fe27414090cc75fd7c07874541d4183a2e125a0798e121583c76c5e4119ec1c1cbdd8892b1151628a448f9b80f8c879da8882eb2828653c9685b62a20560a1f2d0f2ba6487a566611b11503227158f815271e42424415e4aec4dd1c232c5442318c4c333946c98ada10798078291b4d8ed41589b4cad8d370668e168cc630f491927f607cfe4b5041f4b4ac078cd8c1f2dc9ad06656c9b1152f)
(br 184
(k 8 12 0x5d07ec7c16b26b46496879bc80463eb72a03ef62eb21e62217b8c6230f302a9a2302aa61181e2b92c60782d170696f32d1b95b26bfe36b4bc0a998ba09a097f6389054cc09c71302f7b63590ee3553046121375c3cbc4d110244d01c75cc6a193829f15568f8b1de43dad83a56d25a924a82b372f05419138f2566e3e2841450bc9754424938c9253c8483a566e066111b28a08f4089e4145e922a00e3f92129e4a1038f8fdca96807128a623d6038a622f60899253651f0ca5dbd2b5947)
(k 7 12 0xdd6bde2c8b72a02fd6c60bca53d8f8b91da87b8aa16a3e2e461ed8ce458929ec3eb7b61ed6434d6cdcb3b61696d443d8a63ec76a03a0e0f83e3f6325a0f9ce5ab72b8608da459470b2dee29ed88de87985a0dde51c01da4377947cb5e97a2d0ff9e0f39303cc2d05c323e7f200f2d0fe7dca89b81e651591423c87cb73c590f395118d))))))))))))

set_option maxHeartbeats 0 in
theorem closed3 : ClosedState (140 - 6) 279 (0x50003100000000000000000000000000000000, 0x410402000000000000000000000000000000000000) :=
  (br 159
(br 176
(br 178
(br 98
(br 119
(k 7 13 0x4cd907045645e2c8b45ed636ca41bac8220a3293ccba1fa038220ad7463b0fcbc2c08b293ccdd3f046e467099462d6b3b0da3b058d36f5dd3f2f2501d2ebf8ac8bf1d0704a3a76f22c952570515257053f501eaa9050d0c5b969014bcdcac5b01784562d8e81b051820a6e128bcd6c4c0ef0894151b02aa515cb70431bf89ae11d11b056b1f)
(k 8 12 0xae00d1afc9539e0081c4c010162d4d5d134058280d48421b8085735834b43b08974dc14ad1c00ac8226a5d8064c1f506a85bf2913cc5e05d19f8bf2799a84f31b01038882b499a850384a07318022537592b8e8567905a02523c83799008d8caa2862fc9f9d2058b4045702cb654a3155d090d65a37548e35b0b5a6a505006a4a92f3130a9d727a952ca86a25486e12869680fcb5968cafc85ba904a1a5a09b182603c44c1413a9371b1f))
(br 94
(br 109
(k 7 11 0x361a5b0129cb5834c15ba70f0d5120149c366609d0a26dac607d1fd6b82b5842015b25427050da9056057520a261a304c1a9050840a95336b2d12a1a759522ff0d6d3541d8fb86a89523213ffabd606c544f302a8c9c343cc270d83d4636d0c33d6558643e40f93541f26f102bae3b2f7430b47dd45ac03c16fc1f23e8ee2802e90151c2cf4897040f0296c6c318d9f45a01a91337)
(k 8 11 0x2809b99a21008020b5201b89029b8081c159b9ab4817eea250791333a40225371d012d8c89992a1582d484a0c83410a0f5ab8ebc5b13704aca1b8ae0cb49c853a44b820fc834bb7d16259791822a5f4e66164a476038b2f2252ff0141a56da2c8d60d05a9014f20295a14830d0054d650940b82d65a18ad65a0a8b47e42b5d868050d03f3022ff02c2b38da318b7140d0bc0b051f96713370f))
(br 102
(k 8 12 0x10318db452c880403078a99b8c12c982a122adb4151c96819723e86e264a3c82c3f4168285151a94cc55ac052b0fc1005376906e2a12014cc109db6802153703034fa0ad3b8c2b6d03f2ce068a9b87dd8210303c351c8042a06da1c857725a012822a0585dd70584809bc18d31d4157405409d40f9b44846080a363e6d11f15dd710efc51ae88e7e160a22a1e0a81e728200baa5121133b1f)
(br 110
(k 8 14 0xfc051f54199a06ccc147c07a8141f59907c7cf5c1f51f8561b07885aa904cde647efc8419c7881f2103804663ea0942403cccefc14a9198a26e02eaca00c03792686e4a263a42d2b129c84ae9950062d2b748944c2abf201ca965054263e3e25ceaba86a6d03e1b520ac3e1a6e19403b58fe796e8ae8ce0f905a72826d001a91987ea7cc74edba9480a6adf9f829c3e4bdc03e68dac7ea62d380625130fd0fd4011f91830e263e212807557e4250286e2d0f900a541f1151b5d0b01f250301f21036d0365121330cc3c894840cb400d385421029581ad5671aa4a0113373b)
(br 82
(k 8 12 0xae098394818246ad88168180dd4b58b66086c0c4c7cbc4a40685ad6410f04b82073543ee6d948d819d9080f07ee280f8f9a7c87cb542b84206208f8fb9d8060b47c2d031302d87dae9788ec3ca5e407ea1307cc6cbe5638a5107c5ef46ba00249838d44cbe417c8fd194b496200676b1d515c0d2d410146b5d5d87e8c338e825a74886b0d2d0303f38326be2bf203e5b616965053c476b1750d4bb051c76a371d01c0712e0c99621683f42a0a060a6d5aa16895747c4c3701a2b8347d4bdc071f7f5165a229589a9621b8f8fc852c1418296b1f2d0f3f)
(k 6 8 0x6a0701c7c009383aa6df8182604162ba062e8feb908026e6c75c270e826fc0dc3c46607bf1f79))))))
(br 122
(br 214
(br 100
(k 7 14 0x3cc41fa9cd685c2700894bb0d5744c35034725b250f09c0e4389e4cb221d7417218d9a87200ce4aa865b259fda71d6394b1699c014c8ec1a9386a06ba26489220192ce7ac0baeaee0c0d094e46e1ca594f22138b83e5a861749d9dd42d0e66e2d1f20c0c6c171c84ab6174d60c1f11789aa12b789c8d59c3d3dc0fa7d83e86179ae1f35d2505e1eb221c8f3d75d35e9)
(k 7 10 0xb5d63ea13cc9775342500c4a2d072fc5e205c6faa758d40abbae4e3e00a361281c051b651f313741f2f9094054f8db757412d38022505c7c4679d4f7752f04aba01c7c6525a706a25752e85d2565e947))
(br 104
(k 7 12 0x76f25dba89307cc95740d41c7edd40f9ae8b2b1bf790fd19a2501e07394f727985a0fe9ad2b46e1e60280e9e62241c7ec3f4bc40c5344e0a2e8670fcd09ccc2799745f9e33cf83c98d54b67817052713cc0a1e4bba094dc5a1a90e0163094dc012d5f92ec01476e93e029a8b41dd414ad801358324c6a05670f0b)
(br 184
(k 7 10 0x2e8050726b283e623775400a8e1fb5a6eeaba9795a037d51f27d7156168bc9537760421d643e415ce41a1695f6eb4bc4094bc051fd5d70dfa4e8fbd68b21f203ab33baa2ea145a5701e3ab22f1f1dd07d4babf0ba6a3e5f97564a51788e55cd52f0fd79)
(k 8 11 0x271a8bbdd1b45a169a058f801490011aea97c85a3802d683f4bc4d5d705f37633a741775e456b55bcc1fa0977674bc0b3ac7c05808951cdd2f073d61cb38438fa8587c8cfaaf2761e6b5aedd05a157902af23e470b064170beb4e42fc50fd13b9e0370fd470b0f919c3ea470e58a1fadd003070d8f91c2eb53e5740d69c7c5a2385d1d89bc85b131f0fb11c731abc805312ae047dbf4038185a3e1e40c0f0d8f8ab07174940fb0147a7075950be4c53e53bd2162e85d07171949212aec48167532974cc83026ba3e19ab80f8914a0a2e2e99acbc83a0d8255b0f1f310fd29))))
(br 98
(br 109
(br 226
(k 7 11 0xe84a2e0a8943ea957e0ba88782b58c70a0143d533e05d0d562886c1f4a39a963475b99f407828d6134b526e06cdc0a8d8b87435108246b0846a2603521282a260a8b8576ff015ed6bc17d38468f080bda3625a50f5b)
(br 214
(k 7 10 0x38ceb0c9b97dc2d956a40725051c1370e42e1e024ba8753d2156a43689952aa6e2d8145c6dcc03c40b52d603d0c6b2aa8f08071125039130b8a2aa3f64196e7fa446c186453a1ad88d37548d5546df41710a2652022361a068981e4c8d44ca50c60aa8d603aa9490270bb594854f31f7512d)
(k 8 14 0xfb821516a9d6a516e7f285481eefa2d51e56780366e630506ea5cc5509bea1ea812b58a9550fb03c26865f200604432a5ad768c02879d94801ae67d528281a7d52d4eaa1855e797c8ec0d6a4040a1ee52dfbae0bbac2d1ba88a23fd50045a2aa0c355b1b078d6169d80d2d1f45aaa1eea2521610e8c6506d3cd440bce9479406d8d3412e086e631b05021b98babfa505e90c67d5282a546c0d9b80d4ea85d3a44b822d8d9b80e01d5544b407828ba6501a9cf0b20505dcc1a8fd9520afbd2255745f82b28d81b63548084f50f25035134333c3e20f7512d2911)))
(br 112
(k 8 12 0x5187e8590bc0bd651d585e7fbbb9e1645e7593cc1e60bba04814bfe015653cc2f540704f33fd15e7b5414790fb8bf27a93ccaf3c0113ccd57e0597ed77905d5591101fe8ac1774bcc55716f28594f306759dd5ff214079302967ac03f4147d40f55ff089fe8573583d41407828cc07eeaff97e0146d3cc4564ac050380d83dbec4565e6e4166ec7d57e0be4f2b23f603c140549d70b37f720fa87ec590acf20b7e2200159038560a1ee5f65a89ee360f2f90b29)
(br 111
(k 7 12 0x2ea64ff42e95b283f62f96abc80e4d2a6644a650525d59790fd00e02158285a0707bcdc8992e85d05a93fd00a02157520a0d02a866f32560a4b49402acbceb81e094f21ed54302d253c8785b33ca1e4b4e902ea9563fd12e79fee8c1015246707e87b54fc0513d45f2921a8bb46a20cb47c2070043ea5f2050f290b)
(br 117
(k 6 9 0x448e6e82cfc24f757ecb50b3c8762ff93d4442f9a30ab7ee542dc928384a630044a6e05aeac8b3afc838164d3343901ea5ebdb7e1c92bc87ac8160383e9437e91e44d5f34b57)
(k 8 13 0xebcf124ff4f21781cf21fa0960a9a070bc97742f00a9a250081d7e40517a4858dd2ec6fb05113fd17e017053cc4405dd252eddaf26a8ed2100326ba05290b007dd25058f227985ae80433ee84f3113b774946ab38580b0d2b054d014dd4d159ba7fa0be75c409bed9c5be50be4bff723b5bd4fc9f37db550f74943383f5aa7e165e1e016ba9a058080288d58ff4014a5742ea45d0ba3c889a8285d095645e6e0cdac333b2d012b47)))))
(br 194
(br 82
(br 196
(k 7 12 0x5917166a45a3e2215c0c2f71f43f47c845d4705a55596900716908f81f68e7607c8e5d0b2bfed2817f705aba2a47c8e54b2888595ff690b6043ee8c168480c548b47c4400cb42d1f352105a03068f882d65a304ff2e9584414d51c1643eea4aaffd486a1f21c1c5c5504402076b2d690f7)
(br 207
(k 8 14 0x399fdc6705cda6373db07e42d670f703f5f52f13ae8c20ccebb8a54c395cbdc8328d9c5d87ea7af6c671f107e400d4b8fac239a6a49f2d670f74f91ac0b47c06425901a3e0327cb4d60c54ac89f250727cb59c0baa51ce33a6a47c93690ac0fac3ec0f2212fb0d44aba3eb62d80e0c3f406d52ea5d1f0b6a91f0bc476064216c7c1aae81bc8549097d55cbfd50a95f993018020fd0d69c3d74fc5b0185dc601c1405890360e355da9699d)
(k 7 11 0x250f705e67d17c9d61ee9f2ae0390e67a95936c3587ba7c9680e1643c493275541da454ac8b51c2d03007d65b1f0cf52571a68c5b5f2360089d57030fc240f702f95f55920d3e5a9f25187ea381f87b83f4bec0440e3ea1eeead292075f4ae2d072b2579d0256b05dcc7caeb62cab4dad90b93e5b0607ebb2b22d670f)))
(br 58
(k 7 11 0x16427210d2571a43ddbf40cda5643f5e424828e901a1f92d2b3304bc8b2159680866548cd642b0aee4b40303656660ccaea47c851c35087053513e5a028e169382d8145c3c5a06c1400b19a8668921a91f11)
(br 74
(k 6 9 0x3e421e4845b1980c9400d3f4751debe9084ad1ee44eb68b403d644af23a198f25a4e0397e51209474cc2b2d470256ba731802b98d89c4a2e2887f495072d1f11)
(k 8 12 0x16400c847c07becac8ba038ba2421a92f1470fd00eba8107c0e0f89bc821a90b8662e85a2653f40e7f41c1f25a70945d1fe905a33790063e12969095a3dc8690d20a6bb227db42e13f49c8e0b8edc9284e079524e1a54ecab8038baa5a43c894cc74159e7649f0b9287ac85ba903c660cc6a362716fa6a57cc27c3c6c028b9387493cad48685b0f10a0e2e4a3e035052b4700a3fa13f4941c9c3503b48a2830abd23fa3586b5155071f2d11))))
(br 82
(k 8 12 0x104272ab4b03072964982e0b4a05cd40eced20d44b252b47254371f238a20fdc508e032b6d1a2356923b38d8724f8de0c19182d12f39511a42b2f670f0bc674706f5217900a060840ace1e5e4a894252b473b1f70149f037c167052f0660f03bc8e83e6b16901f8227c941c028b8dc6c1f306dccfa68ac696a47c175941dbf59004d4198dc74942faba86a4d038953fc151c441708487353905e6e0981b685f743a957e4397509f590e07b872eb5f17506b0e011289d589fa3588aa9fe9165624f97b7883a074dcc1050f11673f)
(k 7 11 0x25dd03036063e420840b8ce6ee61582e4b9f39250f1d69d4f70053f4f265e084ac79128f20f9a7c97a4265e4dcaee43a49c8419c14ac075d1c1b8f84b6d0b825473302582a3958f2021637e8e4a6e3a03e66420e52c2e4a3cac54621945463e6e4e07ccc0698c4c4f899cad5b427c94bc3e2e146d6860144a7e2f67370f11))))))
(br 161
(br 178
(br 158
(br 196
(k 6 9 0x2d2b704a058089a38356900225130b7151c8d6a9578a3e22094560b5d1d7340f87f816ba650101e63e07e9740f37532a38880f752fcb)
(br 192
(k 6 10 0x328087d6dd9605adc34da89ae81fa879081f1db501b1f010ca3e4e3ac9c9465cf04a8e263481a2d1f0fdb11)
(k 8 13 0x5e1388a8c024bed52b961f8451aa30f201951d9aa0fd074d527b51141021471ac576f72094ec13b704c2cfc0f9289ca31fa8781e263484e631d8847d04476c271acb413b58ac01178b53c4fd407c6dac12a389be84aba9951c5e11cf1943f32a55ae8c2f04f6a0fed88a0e5af83a03d5043ca31e44a824e518551ff5d94f6cfc51817b67e094250f51d03d43ca31e5049c453e479075db470d64e224b73220bc04e08741ef2169fe5812e5a3b281388a090879272e812032a088fc1f81e5e7eb960bdd4763a87473809383f50f5691141b567)))
(br 104
(k 8 13 0x18858489c020f80f1a75fb027044e4a03d42a2d0917e13d23c8b22f168580841570f8b49c36e454ebea3169296e22db6da33863b6837e03b25415fb50178ffc5b6daada0272d25dd03e4e228242be2bf2208cb6d02f0f51dafa0da8139d91d9c11cbc6dc253b2f705f4f10b09c27b7059da0edba80842d4c5e0161ea5f6a0207c0c415182fbf3516a9928980abb00b7e21411683048504ec9436da884bc51b387cbf790346d1351929881da08188297fb685314d04676d3b19cbdcbc57fb622db6da17f541f227f83e67dc8f73043e63b2f1db41210b0f)
(br 113
(k 7 9 0x16e8e950428ebb0518a20a192aba42ae02f75fdb791e44a05feda0daf8fb85909d85d658510d909d8585f82bc8945325574041b138ba021d9290a38f88d1b03b134fbe90bfc1d90d060c544304c3683b5012f)
(br 203
(k 8 14 0x28bcacd40c6d4bc04014b45e1787880a3807a82958044a3a3c8a35d0b0847912ae8051c0946ca2861e4345aba622e8eb1a218a2ba2a012f0905488f08284236409c21b31090d6ec0445e861fa950131f75921a8f48022504412e0afe783b4132f1417feda55b44c05b6c11954111db5d42103fc25c111304c4c12f00a56252a4051d44062111782a88114117df8f21118ca896bcc1d9084aa0df84aa2229fe0425eed625505bc4950d191b0f11f)
(br 212
(k 8 13 0x2dda4329382c75951dbc83c994250c7662094ec67592b831051e4957559690146500bb6f2764e220a81e7f23a90d443b025d6d4bc20d640402dd418eb87cc4405a4054bdd4240146c55a90268183046a43b014446cbfc043b014444a1bc503060cd48085e029880a4a886a4446dcc2f18816ea3b304051b110850c547c1ddb8ae00b7e3e6d11d8f88938788d2211a4441080111b50f2fe7)
(k 7 12 0xb4d20933416e0928a902b28beea02afc80a38010910cb5c551879784a0bc3cc1eaa901032a39daf95c3ac94050d111f270212b1f062111fe916a0d868247c54089582c470846c7c18dc8a91f110ff0aa835914c12be2986c7c7dc0400b2adc2d75c143c80a3e1aca224e056768e11cec9c310764e223e4a026d409212f2f70f1))))))
(br 162
(br 184
(k 8 12 0xdef209102de3e14a5a5e21f47cb21fa8e1085ade5197c5a06128a33109042767f030c5063efa3787f31091645a8e0562abe2d03084064a85e2421e215415bc7e7fc6c29c941d92882f24e155f0bd4124759006f21bc9c944701959684210a540c274188217ebe8a878813df82a05bc7d7f41e13806fe2081fb4607eadaf89d2088b2f720aa84ac80c4244e3e3ae1e4277413909e4a3478b2d49)
(k 8 12 0x24807ed18096242758933aeb8605adfbaedd568310cedfaf3af2b9603ffd207d6c941e4433a3c87ed8938b81e0baec6c273ab3c6f0fcd0c8b1188784d288e04be9bc2108e760f1ff04d8b38589688e31090bdc7fc0c4f25eecf099508e1200cd4f23fe1fb960565a9e22f767a8ee57e34018582d4909c5f792047c2d9911c6346763ee0211f15eb03f25b57860c47c01116f24ebe2547c1ff5f150dece8b2dcb6d))
(br 184
(br 122
(k 8 12 0xadb2508f2a025c80579008f23f2a0147cae1fa4e0940c01172bef24e05415163e17c3cc576b0b87e81f010aef21f279503eca0b49c3582a35163fb601e23e022b83e5a4f2b5f23605a0a3506afe1682bc902029a8f9383edb03e6a1386c16b41685aeaba1687c6e540417c543f42dad255fd0eb4e2fd05a2f7901083792957c832d010303f400b59695c9d242f075053f2702fd6978a9281d3f7205d47c2507734496689576124bd3e7b424979643ee635790f)
(k 8 11 0x28c17818250f10bc0d1ee4032f87e7f17d19643cc951966ed184a480fd188a88ca790243f0fddad01e51410211f1b03ecaa21e3722081e20a83cfc0a84a4d68598303e0f730d529462a1e61fa6205e1f418307c00f39cd46d6c63eb9c6d731468d549512a121d2f50044a84855051f1b155443c4210afda1e7e63aa0124a8ffa7cb5241f9e40325159687e06c840c7d1c248487c1e9f468090787cb4304943cfec54bc084fd2428b9a64b21e43e2bc32d03e650112d1a38031b0785ee0553d68d2428c3c56b4a25e76018032897d182547590254f882cad62b272db78b))
(br 182
(br 122
(k 7 11 0x10249270f8095a5b9243f5e41249c6a1f3c81fa5e820bc17f58fbb7994a5f6fd0bc275b04e6a2480c187ee1ba862790bf742f0bc3f1e224978b3dbcc653f81f7920dfc5fae165e45fbadfa239e45e07c9c7f17a556a031e317960824e25bf094fe13df84a5e20bc042d2712afe84a261ba5f7e2f10fad03e4e25b53f)
(k 7 11 0x2c655e4152f09c4a03e8ebf607e0978251304e7fa3f928fef22a927e1782f750bc3ea06145d6c70c2fcb051b147043624e222cac4032f0bec4212da9fc582f164032fc3750b23a2711146fe2f2c9f87edb82f0f878924005a42b128e84a010d8f87882b0549111d61103c4bba3ee1267449a30fd3f31))
(k 8 12 0x9402ba11ab1681943ea036f725d0439e22aa1bdaa6581f275f8b630270f88ea87e1f89c596e6fb95503f2ff0b17dbc1787fac04eeafe7842378f8c10f97e8bfcbc13f587cfe2c540487c2c408fb783f04ab80b08c08feac1b6867ad00c7eb92e47e621fa05e02d20bf5cb175025e7bf1088a383b2117818153fb2e4690f88be98e78956ee782f094ff74418983c2eb458bc8be588b84a851789e58be128b85e267e1fa09cfab683b96f1bc1797b8f27f17b7e58f22f1e4470f80c84212f1f71e403378fdc9d83ba30b42f15ad3f8b8d)))))
(br 158
(br 178
(br 179
(k 7 10 0x448eb39608a0b2815412102b5f4184d03b5b1ac80cdae94345b844ad7c54059f8445357b6048be2086b47cb0d15510d6132917c1f0d15c1f0d29411ac35ed94a8835ae8f835a78af8342c0f8257c1f0d79cb95)
(br 125
(k 7 11 0x1de4107d76ed4a4002b6a252420536a0665869f83b030b56df5aae4cfc1fdab4db8010042443560690ec6b28e0048487591106a16b703f46515d03af081bdacb6e0f974d455b287c051c5d2195)
(br 215
(k 8 11 0x1386b27153312a020901f950118aba121fe070360e090c5553fd0fe4c062410809224e00655d4152ca4c6ccd8c3f0fc840d12856068f8415b25b51e436c10362466b222046fd6a129096a0844ad62a665e1e2397e7e1442c243f02543ed9fdb815bf2f930253fb70ff416092fb50ba3b790ec943b2f1e44b6e1f882db290b210bad20581fd72e82d1d6e0202c06045d219503)
(k 7 10 0xb2913516a0251c881812a129fee6360250454098711239839fe80a93bf10d21f0549d7880b1800f755f4115631ac0db1ac8db5f1503a1f759518a5e078882ed5f42903fe1ea275b10455cb225a854a50576a590f3f5165ca338d8250e4bed42b358a87be806daaae9435e5a8c07afa08ab184a01c4ebe2bf26aa3412b5edba8251101c2c3cc5e5913f733))))
(br 174
(k 7 12 0x3c8b55301004010940243568e2881f17b5110440f22b3a7e24c19c981fe125fa0a294240f85a1799a5030b43c54bc0d546ac17c45d44551e2efc8b01e169382d99034914484543c8fe2c56c597c9800b0ccd5a172fb53b)
(br 180
(k 7 10 0xad934ab784387eaca54094abbc0b8487ef5aaca40070f2ade05c07e8bc2955645502616072a5306042be1391c077e2fcf07e1fa2a86abe3603f6fcbdbc54239e45f1b17c2654048b865ae4257cb56429ab71)
(br 182
(k 7 12 0x3c8bc54b53f274955b2560c5aa558e2c0eacad44421008510110a38a207e83b06b21385ed4475ca4cb6b807ba288886ad76e8456cb52896a516fd1df6a225205e662e0d2d98c0d2d58ca40b8abef0bc70d8ed4fe2edc01735bf3f0fd0b5860f2c717972a136dc5e19a0cc67f6ade083470fd95092219d066b4cea4a55d70c52cb71)
(k 7 12 0x4b2a595536c1a0f9168ecb0a7558b0ad7f6d64b42a424d203490b4294b62f3f6eac0473c1102c2292535614834a49488ad82908ed8cf1cae84408a494daaa80130139b50b75aaf5455d680fe19cdab2e2c2d6de2c55a7bb2c2cab112963c5)))))
(br 179
(br 126
(br 109
(k 7 11 0x10dc4059b0a92f9d9086b27acd82cc40087fb0444028a21662213a44744a417e557a49f00a5d43553501427ed0d99b78175f4f8a2aa0e2ebb43603b48010b22c43710344d35f6cdaea38515d0346c0b97c1a3651ed2103)
(k 8 13 0x1d75c437cc80b5d07790cc0581dc57494d41c5366579059990eaa02012575c4372c1e60a0798945d24bc8b79b75196079b125c42ccd349b558669a4d8665d71350a50602d21da2b8299a680a3301124de1ab89280d9b086e29238838aa20fb4340e130e3169252038d457050b95f712199b7bc938313ce08620a5c57554311e463360b8076b2a808430d65aeb882848293890e6b14cd858aac10b928ae8301c5c60a0cd69a01edab03))
(br 151
(br 162
(k 7 13 0x1da1a1e4c4290b5300e0cc0f6e0350a1e1653b622ca525a41584dbaa08165332124aca72505ae9a849334d0cc1b2e9a838561fe838162b351949266028e0f283325d038b9290942fa7ebc83988e703ed80f5a1ac6c0d2f8794859962eb2db432d3e42c2b65996bb165230552560f8905e50d242408f16aa0e0aa87b6ad6f1f)
(k 7 12 0xfeb59e01ed61f3f8b17c17832900f86aaeb5bc0f8ac562c1f92ad3e0d83294304910c3f0542776b411511f7310c1153f5bc581f41b7b944a41ac046b1507e0eb5bc3cc1c99809a55f0561e330d06ba36501ac5ef03d0484078683302d481b330283b5edb190a2f80f0af21f839b))
(br 171
(br 178
(k 7 9 0x905fce3f10484cc358adf409109f819908566aa63a8fc25057c11d942b21024bd5042b01466d6fa208121882ed80519f081e27ed213f0d14b961d8090d85a3adf6c0ec951c5ea204e253b0fd381fcfa52103)
(k 8 13 0x2088879883caa228ab50c08a8a35cb9e01a6bad436f0127e00cfc3cc198943c3e03186be096940d1c20d282f511ff1445d2417d249c3e52819df280dad066823c894267e0969c41a503471e55606a7e9420a98fca483f47018e747019081e359394606927627c9c29fb47fc0edc1f14f0c0dad6f438b00197f8ac2495e5afb68238c434da41db22c8242024a503dd034a5038b494371))
(k 7 13 0x435c82ca5169b001ee7947dcc51602e34a4178c4140336a210e1a52568a43cc6dc5869e5835243ccdb9b1161e69b136326c53ca1a4de2e81e588b494300b4734802069252e21367e058020b1f2694a9803b880f367f6144441a828ccaca51c4d20c044a172dc163f87c1672b580897b43315c144a5606420c66c1f272a6c04038c73c608dfa1e605a2ca72c8b43497109ab))))
(br 173
(br 151
(br 178
(k 8 11 0x5310742c3c5487b58330f6083509a7150336929a686d14ba84c3891331d66217fb687aa0c0b198935fb044930b19a0f383c42f3fa70c4875fd0ccdaea0f070106d130369c544307dd6dae617c6daab6b9838475f0bc5f47cb07cbe76035d6da07af8885f03c35e43e01dcc2bd686824a81a04afd398b526581f11c50090f87e86a188e1a81e674e0498afd79be8db07c0fd0bef6cc53c40d12a1fad752fa1ae345f35e580782b597c4c0f0d73291b)
(br 182
(k 8 13 0x2f03f4e1997ea187f49179f802b9a352a3687004a92a43c440900a4eb94802470669a013c32945da80b480980da8edb81ddd1f83ab54a8881beb07d0c7dc01d5f5655fa556a9f20fa550c44a4c51268c0fe83fc83d70112a1a0483c3fae365207dfc8779431e4791f310d46fe7e5181e1d7917e3a7fa0d8f8887e9881ea703c550e2540a3e362f92649924ce9d061e43c6c02a1c3f47f8b07016f)
(k 7 12 0xfc2c9d6f2ad3baa55a74a44d092161229bad567e0a8fc584987e9f82f3b0bdc4985d69fc580cb987fc6c2ac1466d20987298d1e479dd1fcf21fa24c5e2de6079569bba4381a9a1fade00fd1cabe8d822d7010049a0987d500d09a1f0d731b00a1c3f41d0787c44a4124fc5f26002be654afec98fa1f63ece7267fb3a00f5aac17e8a815551b1f8b43)))
(br 156
(br 178
(k 8 11 0x3af2c759c8a739cb72a0893eb6d2dc6213f598a6dab2441d01b681a4476cbfca42c75e59d6824980db4bc4c0c76ca42f00f4ee3eb0122a1b0a4033b188085a08060e80b070913f58cb5f109d5b6af852a500729690192a123601fb594dbd4822da4eae0471403e2806088c4fef2c3cc47caf8731f81c741381afb9fd831214441c273f03e25e0b03136d02a7209cfec0d2ff054cb01c45cc4db4111d83662be821392a00b6d7c6c0c43f714008585f0131294072ff11db13291f)
(br 174
(k 6 9 0x186be0540c1e0a8f85f930f9d97c584eafc581d13af8be41368773a3e22520da29eb1b4ff556261481fabf6be089565f0fd05f010fd291f31)
(k 8 12 0x4e8585f1f700b1f76f3eb4eb7803804fd7c08af8f827560de16620ec1c46775404c7d7c02602875f0b09c3e233a520a80557e492167f460065f3a178ffac17e58de7f5626108bc0913f5aac070483b53092a75e60216be0fdbc1b0b1f8b18a26035bc7c11188fc139f8a43f03f4a68dfc490d845aab9831019313071261fa8b2f01b112900144c3f4a46cc4051981dbc7fac8b6587c45a4d183f6298b5405f876e7f160386a073f6f13ab09cd7010050fd458086d0727eb1aa618980d58de00237ae528b1f5f0f3)))
(br 126
(br 109
(k 7 12 0x10aa020693afc810ccc5f87990d361e2f2112703cd3607faa4a405d4018a81c0f11a81c9c9b00d0c044c2181886be018a81e2078ad8ed024143c40ebe4d80e8e7f10d364206e603f516110f30c4526f430521e2039b0d1b)
(k 8 12 0x3cc01c3c686f044a49c0103430070e00dcc6c9b00d0d741c0589d749a0242cc418e581b73558798084e220ec52118d22c27110f3002de31437f009490061fd0fd415cc6fac49ab07a3007761a8490d9983349122661e20af24e1a8489b079ba86c9d36a6c03435d00f105470cc9c070e02c4e1e20309010028713afc8110f309d0e869201fe0305731b075f0250e14938274102433270d9b57))
(br 171
(k 8 11 0x1e600fac6f018fe2db400c1adf5a44c5a181ead2b42404f28bf61e42067161e622d350d240f1a976019301e621b6c5a6c0c4cbc8d1bdd637c587980d0fd3795a03dc851c7656b7c5a194e06b68da27363e4d81e643ad0310fd11e2d0d36ca0240a2f0121fb561e60c43f40fed6665f168693462480fa7f909d9179636c680fd6f43274ad0fd45f2831db062cb4605e1e663171a087e216d9b5f)
(br 121
(k 8 12 0x26c09a367417c222d0dca9b270934605e1fa869b130aa139b0c7957c04436d86a4d131c6942f048269a364b024ce829f8063fd2101e2bb03c415b402878aecae66f24e1a04d3413071ca0e9601c03f0b5aec3abe01aa40317838980d582e8fc4c771645b8821baa683327009b20e7e5d84fd5f907f8380abb5700627055d83602bef2de0f34a016d001790a4847e271a160050c1f8287fa0e653f9e43f45f7092f7416620c44b430c43cc1445b6c68162f1012fad)
(k 6 10 0x7931116bfca8d0da3c98afcd8569cd7dbc4bee05e5fa060f80c5e0a260d20b46071a4be1c1f2483a0180ebe03ca03a1c0502c765d728180899085fe50075f058728c035f0109ab))))))
(k 8 12 0xb60a0734802e0a1a52b64f2a5597ed404a0abe07986b36afcd978787416c1a1e21e63e2a04c0fc771606be2a83052ae03f534378c68c4d03f4fcf231295b93001898021297afd6b786d13033492fa38b15430bf2a0623e97a8c981380d7c31a387955b05f28e786d9310c5978ac68ad0b9796a15b2601a4ed4be2cec5203c690e89da802b90989a1359c14261d579331e54b))))))
(br 169
(br 109
(br 143
(k 3 4 0x2ca4c43d15)
(br 171
(k 8 11 0x31538788a036421e27a2d3ab84f0f3e813e9dad34f6c46f04f19271846d14308680a1b22c68789e10544104a2428a09a70452103114cc366d5cb40141a2e068788d81a74a27ac89831d11c1ea38fe9060f4847f40880e2410f793627321a360d8ea2858a286814028954c12814446c743c078978c40f101e33662422789f4e01e237361a06c5c3f138d0b0e9078c186c2c1b311d0937)
(k 8 13 0x19a1b0d2281a1e24e6e1bc4230a3835110ec842e9aa38326652044a55e540d91464dc0b3780b0db59481a290511f19b14898311b02c291b3513c08b59490cfb08dc3c09d3810cc44ea434399acaa3087ef3626622a8c226165202c342129c2dac9b1734ec2059f899b84968130e6533e8a114b404462368ac26a0a411d744c08948db08c2ae8b2ab50b42442822e9448e9383faa50373413d3dc36c621850fa3d1ff528420f0d13c1086cd8986c751403c44cc4311b01b9b312129c1a0f10b83f4f1847f3626161f4621e2e91d093783)))
(br 158
(br 155
(br 186
(k 8 14 0x1b25734ee17a552602ce26d580126a4ce842ab045cb67eb16f52246dd1674bc5bcc1d1dc7901671087704c0524a4133caadbf75c3a9787ea90bd144c2f0bccc7e2e1fa0f36f3a19fac799d3b0bc9d499af2af3961dc2a660fd4826649a297f293a16df842252f09a7a13b70840adf99a49fc5813c48ce1d330b804c1bd65e23fd8945b5053a753f49ca945559788ff45d7921013997726833f58a34e1dd3f44c849c114861402150f1347494443f12a42c4b48990f12a44c0c3c86e247404a515c2a1e20aafb99c3a9a1f85a420869c54349490a0d3f930f0b)
(k 7 11 0x11ab17205aeda83ea00aecab78b5cb01a4e9eaaed401955d8b1572648ca83d55db89a166188da948154e9f81e5e05c551c0184a5f6a7600874019302e55e1a7446d4a7941f88e07c9fc4847252d1e4253f2ea2b7b08395107c95603c359e4c03c1d4d6b390741d4507404290e9dc1d035de2d36ac451bddc05a69989a253f07825a50167b58f))
(br 171
(k 8 12 0x83171681d9b910a79b91144b53438a6c7e2e0a2bb365a1226e9c5a1e144b427968481c5769c0c09f4ed67a913326c9e5a9a0278f9858489e10c4a6d39364f2d0110582a684f75059793665a753de4cc3ce505aa3361e4224d3aca2434e5b846744ec8b3a7a2ab9220221e64f9d210ed0f31ff4712202056713c252983b1ff9b27c8a0c743d05ea5eb11e0c043a0114f9d831061bd6368a07993c510084c710167ee9f3a420d95f9b0798d868e20454c1069414bd3d9c0b129e4743c11c670b01cb0cb28a3cd82047dd245e0b674f5d26c4f0b3f0937)
(br 175
(k 7 11 0x74dc1c59c2d3188614131059c0413c2c8474dc3c27da8525195084670103cc9e21850e9ba28e222934297f0e29214574028e5e3d63192a5227ce81e64f0fd3fd23c6117a566c4f71790a31e0630fd3728a972e6c29dd22d133f4f23c132d290b09)
(k 7 10 0x8f090a326b50bc223c89f61b0b9307ee16129eae095ae2f4f13c2c12b793c7407a82c243432e2f14c228c787e104efeb4e8088a7d29b8132bb08af2a370ed3180822f5b1c29b8785d9b002ba9e1e576541fa78a524136277e7e3898a519b5d470f39601ef247cb5d26c09e5a79f8a27481eca28e086bdb4f57290b092d))))
(br 165
(br 155
(k 8 12 0x2dccde49313c52428a0fe4c8f276449c0a485e48f0858a0ce4c7f6ce9fd68a9f607fd726184a4084141533799102d29614782d674feb2718410bcc880d4e82652c20a714ce9fd68b1204f3f339308fd97905a52264793fac9c02252c32a27895eb1844ca48516644f1e4030b2913a9e2a052c24feb0cde4172627452c2052cfd69f6a1e02eafd8d6c57931cf0232a6f1e4c4a703f4bccd99d0b29610799331e51145a1e4930b61a70742d294ee280b2a48a233a820a6740fee8c536bd6ab674f0a229ab07f4629670db1f1ab6c8510ff6fac3fab67938f4d)
(br 179
(k 7 11 0x1ed69e05141159b27827082161f364f13e4e1d7b6161e52c24204327b5a1ccc069a09e9a278a5e5d6664e334225e2066ba9b56172bac229794595156950f26218ebb0948154918a553c292794447db8f1568624a795652e2134c4210c2f2ba8f361463c1868d747f3628d7441cb1fa78e2052540f71a71c72c71e9290b09)
(k 7 11 0xea94c43c52a78538a3166c110c4244252268a0a76b334d084214d13a5e06cbc4f79a7330f23a0ea6988793acf37a6c48cebad3d145424ccd340b0169a02c86257424e9d34cc0c3300c84127582a1fe9e69d74232a8b0e0178c7acf2ce1e1443900b4fb7a7032dcce7a9b0f260510b670f098f)))
(br 179
(br 181
(k 5 8 0x3714e5210f4a0d296113e1b1e965286709a7d3847cb7109)
(br 199
(k 8 12 0x676f34f1480f98f03e4a4528798826874f254b26c53018e28e388e29a921989c1e26d4c9e06434e079984348b27916431a2a052a31e2363c0b0294b09c4244f2e452c2018082a1900c8b0e9f06c34cc6f01666112907980313c524e66e2fe1498605844a6340313b09d83bb0a5b8c69a681aee27d9c9ccc870305951b2670f13863136c81ace1203cd8c6103ccc262079a6e0c614f0d4537)
(br 217
(br 161
(k 7 10 0x1bcc2910ca294a1501e68d8b4d833414f19270340a025310fdd3e3697342893d1632a5010e253a7b38161282cc4099fba7c6c28781e69b1253c188d81b317f136ba38a4939fe94a27b388b4d8369f4ebf62493bc84226d747e8e4a0a34f360834e7ecb4f0b09)
(k 8 13 0x11a24836220b290f9f00a67c4c9e24144531b0e43a5a68304952e140882c4b1a29c6a9e059490cf87b08192727c3ca51c68c28a966ce24fa74d0a720a8e2d0c1e6137666d1c0f34d9c4344d04a5e050f8d1500c02bc93e6a4e450a4159b3092c1527b8a688a2789a1925a7ca49c440a94a4b874d69998268c5852c06540b0a44a94cda3cc514b0ae805cd8a9f91a150f0520d5d146862a4f7109))
(br 100
(br 244
(k 7 12 0x5edcd823ed94e83168d079821419b150093b74e8316860873e340121bb621419b0843ccdc0f31161e692079b78a7430093e0d33299517c2e858470f921e36e5bc0587cc785f07cdce78830d08e1f3b3360182407929d82707cfcfc8aa131fd00c1e090b2961)
(k 7 10 0x10d24de22824a421cac88862a26d1bb214b16c68a06b39b89a37a28219f19cdc9c129e678a441431066c290a59ca54d8a46f0f9430fb33c1f203e7c1252be61b81f3f72c203cd372a4d8a91a035066c33e58799b972c56d8178d33e58660b10a08a53c33a78a40f9278a5bf403c121f3b336034dc06e0d14210f9fb9612ff))
(k 8 12 0x12ad24a8dd1c0406018542099d3cdc27cf9a8788f12a5337b251b2ccb4f14b88485480c4e6c4f8681e7232a01a4ad3c5a189f8b8d02f1f8869ca347d99b15023e09962d0c210f30410180f09a09fd390cd81f90e08c634dc5388e273605948ee2100f90b4daea3b286ec28795237093111e059487cfb0826cdc9e4e32004013326c524247a6d1c9e442e48f0d9f612944d93e1434dcd9150f02e1fd487e53030543f649b0fcc4674f37092ff25)))))
(br 102
(br 155
(k 8 12 0xda78587802c3c5a48f530396b8f034d18c11670fb539463268060f0b4f4911c9a23d354c0b8c49f1a13e34544fb513f1e2e4be47e620699d3d843c9421c583ca2818d725059e43d3c840ce022345c0db3a353d17ad3ec0c4664a278586813016302e4a077c13f25130bdc518f05d3cc3d71b3204f1b8d9911a629fdd054154fee876364a469bc8d8f0d2369ef22363c150081b3e9e161e11ebb4610d1b0e4681fb1f4b720a8455d0348deb1e416b7a733874f4d93)
(br 161
(k 8 12 0x2fd87f4eb1b931513ca74d8989e059fc684d8999c6c8e19d3c2c041899c6c8e0b043364f5d09e16473f15090242789a340409e1606d3f34146102e3c0d9fba780d291602a78308da780898c28f19e26e71082e340b3c827829f0ace08b9a1b01fb824b1a3c89e16248d808c82521183364f0b017da41c69164f670109f4a0959f041421c5809a086cd808a0d06751a07efda0541674f1b150f)
(k 7 9 0xa2131e0d419a68182e130e0c4398f6702e362a1ec209d4f0860d843e7c4d86604d38128a9f0e0543c37ce803399b0122e00d39153e1d844c80935670cb4f3d4d1326a0963878fb5)))
(br 186
(br 74
(br 161
(k 7 12 0x4e164c6709816a6021d02113850e92275c58b55185bac7928c2d333a2602061bcfdd362143af2060043a1ea0e889e4428040c2c058f9929f878110116a1ea1b1d06e1400888c89d758085b8444e75d70a078b56706f58ea581d79830f2362a8a084669288a283208422833a0e8c2308fbb3f583a078659c9404210e9f80a669989242067a741150c8d922831d7927)
(k 8 14 0xf61114070ee30a93f3b9a68ace1dc44ccb7188447428b3c526114504448403c840999c064c0087aaa4a64a7e16184341bce8c4c045dc8a3f2f7178d16a5ee08a3ee7f66f1fd199e18846e5859cef01f2e6a30fb29eb12602250524a9977018de68b08a2d58421101842310944e1d11770164a0882c8409625525e20b933f0c4421083a21739288a2ce83305d9e41308e9282e452103b1217e4059aed0f23c8a02d7624cd0f7307e4989b793794b))
(br 88
(k 8 15 0x1498835d38185c38066b026ac090031e0616c60a4278c088d8f3062482c3f1509244111fd380d0fd75c18090d19273707e1fa189bee4220588b43b722e642dc63724a1f8597f9160447ec626171bc62f21887f6e4a0b0fd03b4e0d02749b56710a2f1bd65ee699a6130d19d1bd6218927e0e88d587e4a124fc2e8c3f1884d28c9b78ba3f0b8f0848a491e44a623aedc62b54adc8efb5076ac44136d7bc2c0302c3fb7264c64d2a058c42ec50fc8a3113b50fd294b)
(br 81
(k 8 13 0x1ae4e694904bae62658fc2c0c58492d209694fc44062111b07ecea61e174a53f0b0937150891363870278c3ceb80943cbc4fc4d027723eaf2de0664e4c81bc80333772682920978b3c10874bc44cfedc7903dc6009b9788ee19bceba486529186e407b4eb988414d11e9aba104060247a6e580623f2d34a41f30940226491740f50d0f3f0b1340ff7441605989f8789a3a3accc0219a49382789488316114f580f5eb0f69114b)
(br 82
(k 7 10 0xdc82125a5851e268670a9b84ae83721e3da403cba126e4b31cb07435691107aa7877184a80b480d6338c849da54d4b29006c69f01f2600d52260f2503c8401494b12213010a6021e01fa83061509373f)
(k 7 13 0xd4b135280799fac68a43f51144d8c8f1b86c18419aa48378371db9383a220dc1b939adb8691ae024e664d490010f37110121e04f19feb58750664d756f30fcbf7161f934425e292052025d1f9789c63775b70baca3fd3108b06d30d43c0776913c4a5d3b8c0d5049cddd446741fa48ba3fb707f3607b281e21d1983a1fae6203a01076d52c1d370f112538cd30bc516114d4bab)))))
(br 88
(k 8 12 0x52058a524e3024dc844338ca41e72a25b8c9467a3f2c527481e68f2723c2774cf079a3c52079a3f749400412a31e165fe1271a960751a4e0937096527192d0e1f8bc68749414c69a62884c78587e8074dd6b971e0f3148961508b2f714a5cac6f582898f28c6860c44202e664d2a960070a02009070a8a09378d0863b806556a965203f42a09370f3130a4370fd0310fd0aa58dc9431c58a6ac29032093751002314b958d00995e31bb88388a9b87987e024c4deca034dc12a20021dab0fd9d2c2682cfc093187b58fa3)
(br 81
(k 8 12 0xce0227006cdc89ba1c0a86e271a09b0a5cc838a3936624d9842cdc240833b4a4da3418a7505d60b6115370319d430c42a069bc691e129a4c5852c3dc623c2c388987e61a5310c40e8e2cfd626c2ca50d988781f929891a9b0b09371505d1e308ab8fb563877180d0fcdc311fdab382951ab0c41118a881e4d494306211510c431011a44656346f0fe3c26c9812ee82cfc3c06c4534740b6931614ba3)
(k 8 12 0x323d365aa4ca40400ca8dc00a482a61054326e424e4388d01808c27e9726238fc22ea00652c2173a38fa4879901ea49e69f878b51b87a8441bcda3c9b14b0858084b934a90ec266874dc9fac71948c22a4c9365fb0759b324e3b4059a108e879b81b668ce021f26f2064dd0e0a8520342bb28733c5226c20b817874289c6cca588d0aa599a018e9b90acd19c043ac21ee325)))))))))
(br 174
(br 165
(br 111
(k 7 12 0x621ece2398e1c14a5d844719cd6411598a896821d723a6c1873c1ac9f21ef2e529b2e52e9b052d311301e623a05d6bcb4e9058c1ac3d8d240425e82c6085048e5b3632d8c8f1e0419b0d2d0833602634b5afd828782617a89773050f11f633115)
(br 121
(k 7 10 0x319cbc81899a689b33264c51407a9a62c233c78d61ad3cbc62c61e2a2687a91338721cad6725c69132904d33c780f674f0513454bc0f26422898543c8401c15a4cc07828434b8f88aa68ebdd3ae5d0a331d314b)
(k 8 13 0x14cd35a46f934bc630d64f531cba682878790f0960f414d1346b0f6309a20ab43d8d9d3c2d00c13444a42b47019c875a2888ea580e48a5622960e51e1c144b4721d11006549383c8a27ae13baa228b54444eca401fa969741439c8753c0141582cc898972d0ad2ce43c3a62c21321f2e07c3c3f43181fb97a5e743dacce1882d5111414f04d0c43d058c3e8f8944130c534510d412d9b1521)))
(br 157
(br 171
(k 6 10 0x922c3d8c04b192c630f3fb2f01b2f0f03e3c478c42412422791b2f0f635f02e72308d20f5123c7851179bb11177e07988419b45a3897049272c9b416308b2897c799e3f318d2d)
(k 8 12 0x46968b10c8783d28d8c388d0e80e26620663bad478a221318d2f4b9304e89c3b1da88e49821390f2f01f69d0baa4440b889d8a9190fcd2472a4461d7c9710a1dbb8982a899382889694887169282404b388e07b39c8b96716c697c788d2510a128e8be120e4697b38fa5604812014cda4bc090787075262384a391d3489804d3dcef1b265e963480be3496143c0a65c4c5f2e4fce9858d092d3161))
(br 155
(br 171
(k 7 12 0x104b43fb10ca6612332269c99d8a392649998c61e44b761a1e5e05a023f3cb185a42144b51c46d6944c331da979d8038b22ec43accc34c623928a3265f1e21802a68843e5c690047431879789861eb288616b1e9a65cb4c419833410ecf444633a22c3f4419d276ac0440fd7494197634f)
(k 8 13 0x8e4f00edc98b380cee59c3a625ca39c88f571e08807ce8889d39eb4f002066b9764d111dab210ce9e008024d5cc6978851315716d7010ce0a28c6804bec64c0c67431eb13067498080782a4d9ee63cbc348c422ab634f07e1f872eea6698b14419ccf5d3c02b2fd3307b3828c6020183ce62cbc1c99ddc1e3382f563a2759c821ea2815a88e8ba78158e8b81dabc32911b1b5))
(k 8 11 0x2f804b397c7808a08989e04afb58633a0c5fc310101c264f274bda6ad8c05f1e988e8f8a9162ad3cbe1fc3f5ae9b1f3109e4e0eb0529271f1109a1f092f63e3156c61a4cc45bcaad8d3c018275c7e69290a28f05667ae6a18ed46a35cff4f24206109343d0a99c98d701092f2d4278a2b503fd8356526bae274c2b555318c62a4e2203f5368f012898433098e49b08c681dd447fd07ae3b01ab13a1685d462c0cce42e82168253317519b1547b1))))
(br 129
(br 161
(br 151
(br 117
(k 7 10 0x9b0b0f53f26c6752b0bc830a6dd4fc3e1f46c614b32cbd5e6ec2126cfc01694bd43662122947c0c50d72c2078cdbc929062c60c52bac3c5547dc02e466c0b08aa8f24d89f96bf30b83411446f58c187f8ce08b08a50f1552501)
(k 7 11 0x1363396f1a2a80c98252101a1284a0a01679b0b04a052113666058281602ce094f3360b8d2f0f26c663c8166a308d6ec611e44f0b9b0f06220a7cd8310561016700be9350cc223105878620b626dc27944b42c0635a43a54c37364d909d2111882e347c008c29b05311365fce0953c631a07f1a6242196cee20b434cb0829e17bed9fb3cd87e178b19b3fcb8d0b09))
(br 155
(k 7 11 0x7593c4ebad3e0c07b384ea0a7c18ded501e5f16016745bc5815e53d8d0c03cfc79438b41c6817f58744e220bc3cb9690e988eb1d168b98d2f6f01d11099faae49d43031b99d670118101e220acfd69ec21f9d675b3a78eb67570ce0b0f19ceb4502c661f260b94f7670f252f8f)
(br 119
(br 179
(k 7 9 0x88490889d9cff418b48674f11405679b11eb00417a2884351a538c1130ff9eb392936085143401125c58c0f926c0445a4b8b385e3b8d790c69e13e0e34eb33b88dbb1318340940bb6013f679b0b)
(k 8 12 0x9b318022ed32f20b03bb9c1258d2f1155c454e84513eb0220fd4042c3f40b08cef08025e0eb4f745630eab87107596114f9d0261e621eb0411b010bb18301b3fd129891e1622d2400b0a34252ff110fc351fe5858095844514bb26d041a253f3b196116b03f511619d027d9388b0f582a783108f582c8f1c7b4d29b79571e41675844165292828160ff02de4044f4e9267fa046e418dcee928def20b8d2f67))
(k 8 11 0x9ed2261d01b4f111e5bcd43fadd8c1db2de49b1053c44759403f364ca7888e9081b10c853c5e13c420788e86dfc1b1f3106c2f53e8043f54e0e82fe10c46df43853cd59c1f03c45ea5eb101cb0b13c420bf79674f38a4892129086707f45f4434903f4e3cf4b08d988cb4f018e5a78d925c45100267cb0fc821fd8d389cd859684821570cc1e2514f26c3312884a29e2205fece634f49006423c888f2673ac85245bcebaec4108467449795700ed8daa7841b19b1f8320c67eb00ace4490cd84a0962486dc5ba785ba7908698c830029e710967492d27))))
(br 165
(br 151
(k 6 10 0x8a6c482f753c998088ebc9889a0e8976f08a6b68f22f330661d5fb06c3af2634a1e34801fad2e7e791105d9cbcec80e7997311d4b)
(br 111
(k 7 11 0x1627b853be05630c9360ea78e20b2907584453384c65a78b51b311d05262e2c7067492428c7867cb4f07f9619cfefa4a42c09ac2620b291d2620a5442e6c4c310c11b3101fbdb09e5859498c4f67050a44d3c8f21601d9c0b29314f712d)
(k 8 11 0x2d22978f58632e148332dbf08b2276f21e2453e6b8294896332280784c14a4b4449d84245140447515844d9389ec51089ec58945638303f056701d3197026520a462223bd6c211e0e693b91e4e44a2f5b1a5da838add052ec605e9ac209b183ca192ee35a4ba782f13cfc2c17edbcc7b38780298a18eb6db510d3c0781c2dd153ec1e0dba4ee0fd6cf1e1bc13314303113630dd07311deb1ae974936413973129614b93)))
(br 170
(k 8 12 0x2d20c2cd5261e0bc01cbce4b56a17c98780b07418070f91be171a610c544b42764034981ff5b784c82da6acd400bdb3f09f6e8bd6aa48d5c9d88ab632ad720e0d2726203f4e5d6293ad07736e015267e1ab480c2d3c26917ad0614d5956c7636b0e1f86c3a0e9881ddc8ce5f330f2f1d6c60380feb050059f9ca784ebe4acf6a0c5620717c688606f5b188d2f01a5e4feb2357c640109e5e9f60fd7c6e9982cbc3c0df582dd206faddc2f06c94f20b5f0767934b)
(br 162
(k 7 11 0x1b35170d3061e235a4f43b40292f202d74c44bba8dde97905825bf3153055e915535bc7c0394886290d534169202d240b3a5e455c102c55e9154d46ca4df05839884829312c4cb32e36b4004d4f44f1e76c3ca42c1480b4f4dcb49692d59)
(br 173
(k 8 12 0xd583786f1f75d1241796114f9701109a7a98492969ab35006260e53e0c0701d34279ab48299b2f8299b0fd030b17d620a6dc10818584e229f3a01cee18816529aa613ca5a6aed44ba782787858c50f9700fd138deb931969e01c06da039a4060187ea7858beb10d2920a5a6dc620b09d6205114f9d0b1d514b0813af87e2716dbd76a9612c0e1b3c8789c27016529b2d0c584240983c0bc62271a61074b931370600c03071387b5d9)
(k 7 11 0x168584830c2c0c842dc0c296937cb8df56468a406166b0e0453c068753ed52c0223e362e3782d1a00216d2526a004752c1f8589e268069c7cc26868e6243c0fa78874f4d06a346902e16121f292d59))))))
(br 119
(br 161
(br 179
(br 180
(k 6 11 0x1f84276196de68b5cdf8ed3c6701a0a308db588821279f8220fcdcb09881797882f31dd25335e5bc3f07f5ade7119d3c108bcec093f8b0b)
(br 173
(k 7 10 0x3ca487980100bba2a8600879b780f8aa1c5857ad3ad16926f196921e6e200a161a03fe0d41210768203014fd63b62a104840c414fd63b6af360684c055066d16672ff002b389848642a197623f9b576b4f)
(k 8 13 0x9e7b098a2c45bac573202c5111b13f70acd53c437103e40b1303e42632098a8a2af360c45e228d8a8790fb8e685e45bc8de8b1f75cf83e2b050a611002cdee9f9892936711c53676f24d952620166c447c26c4c1f188a82959081f761278385ad5c1409028d651570d8acd80675a783b4158cdb88586805808287085d4a0c710c4146c344f011411e80b053fdb9b1a4161b4355acb79715767)))
(br 184
(br 102
(k 7 11 0x9169b278a88b1502a4a0a36008c33e3c8ac1582f583fa1057c6c947923d364f756722c9f3a2a663381479011be0a029173a2ee4c0bd7ba22d25e40fc97e64e615de59c4dab817ac6c558c26d5c144f9f04f10ecbdf6e6d16568f215eba0a78a908155cb7a2c0ec84bde6c0c99ee63c6b1bc792f7674f8d)
(k 8 11 0x6a1f03e2a57054afce05e21eadd051d3f002be1f2c95c570f825408d86625bf591d79079577113a0abcb183b79214f4903e4210b18ae2752e8d840e82a0abe0361a41151f03f1ff03d4361a3ab20282a671d579b1ce7e0256b3be72f713a3217274eacec209d193b0127405211539c9d739d8ea0a7888570f8a8cd2e55b7e7f1a07c540102b3a346c6602bbb3a2b0fc94d71f2107c3f375846165a309420ab8c2b2f3da07cf4338685584109db7479bf3f9b1d31))
(br 199
(br 117
(k 7 11 0x4b050f53f04a5e22cccbc826c0cec842ce58c210cd9dbc809278837e37504866c092bb09f8586eb4b08bf3747d5866d960361a152bcd8259b3d01b0d2bcdad584ec790242c1ea07a829f98805278798dd3296b7e0d829883b0287a805b51b4f610cd79128ae42763a454363e094021ea15d846d641b059b11)
(br 173
(k 7 11 0x190a80799b4bc5d8d8f8a8fe845048588fa28d88f079a6cbc0f352d888b588d89d4a3f762a1a00f30880b3d280db68361e62604c3cc0f8d89db45c2707ee1fb89879d2dd8122707e4bd9c541407eb5584188f8b88cf1e0d60d8060a26da2a1fd90441db679b57)
(br 187
(k 7 11 0x27bae68220a0d0c85497e808144c179bc7e9e51836c63c2f02c142f0d1845e33360125fa07e7fb4a091146c36c4333fc8361a5e0454cd20904e4a7e0580b3f7a502c7e41f91b2f051513c31014bc7f1e1b5b7760500d8297edba8106076c3d43f05139b57)
(k 7 11 0x45dab68111f1787982238b4a78a8712c53e0c388799629e2a04f3daa4f6126c9b5703cc174f15a7210df1e07d3cc0ac29b09b79b12ec7c3cdd8f2363646c9426dd6ec560a5e2a1c4b903cc453e0c088798a81f3103ecb906c0a236a9ec206c7c1f8a97815828a88cd9081927c781f87eed9a9e604f69574b05610966c47b08d9098d95db4029581f909787e76b1bb9b150b0d))))
(br 180
(k 7 11 0x3b01804affdf83a092fbb10edbde466978b740e97f761a19002252f1054ce9e12167e0f83ede0f9e5ba27859f9882c454ce1a199b0353c4402afe94419d47e161209776250ddf8c86f0fc2cbc47551016ea3586f9d3c058479c3fdd1d4161fe19bc85880de57fc222780c35b1751bbf152f)
(br 173
(k 7 10 0x23aa8b38b68bf1e03a3f0656b38798358ae098dcc89c557c58ce9221fb06208160e88d880597d8ceb3a78011ff2c60c58abb382fdd16a4f2f8b022820317ec4e7e0a13de4672f082be6711b1159b)
(k 7 11 0xf3278a8198f4d8da0f32c66c540c8e3071e0ccd86d1ec7876b19b150b0d01e60ed7d3c541f8053f3102f97f9da0ac444566c07d623b0b790ec3e621f994460c7438882914f13ec60c8b2c43cce206cbc2f72082816110d60f70b2fb14f150443b0b0b53b2f001253b11e703117edab9e80765fe829e167e00d0f3208fd6d4074bfd047ea9e220fd53c12f38254175b52fb19b67))))))
(br 165
(br 176
(br 194
(k 8 10 0x4f85a068885a1736018222fd050ef592205f1b591d7d0b272962dd905f1b7d0c8050d0a9490c414ae5e94114867c591d01598cbd28bb3f18862d3d60a96022873e09044560a5ad6074b21d85a16421684ef889048585a92060a91f310c41f0b1f11d2161f139c90cf8de0fea42c258fe8257663260c6943f52a462fab2045b552058169769314b0158f9883f2eb0b212d0513)
(br 184
(k 7 11 0x319d013054b05e9e228cdbc620c66c4c812b4620ad62ac605f269f6188278c5764c925e2a09d23c7c455d4bc22136266b1531054d03f027908852a081ea25828982f908b294b7e3e2b2623a007ea59ca0a787602a2d41d102b6d16829d88cd8dd07a86eb582a6afd89a5635e945a151f3121)
(k 8 13 0x4d29c9a1d130d69a5eb4a268331121270224da5de434319d0ad6b630e8bb79274bccdd42f0c4fc33188889da7d900298cb9fd8f4c119d3b5a68a842134c67426ac88544332c89e42be5483f26a48840e89822d60a632e9602c844b0362a9b260d92c2a66054c41ca58576431139d29410a798e4111582a58824da3d3e4931ac146da7014fec7dc543412c3f18a6c56ec8a820152c0fd01133db9b156b03f40fd08ea86d159b136303108ac884cc061f844151ac1a96620a3bd601534150925c9e02c0b1882b5811db0a809df0189d3813b90d9b212d)))
(br 179
(k 6 8 0x971bec602a6a18437110d3c01b68d60dcf0440b034d60a7e83364202c142105ef8d909814e2150b0309)
(br 170
(k 7 10 0x2aa29b6b026b68a82f580682f5b384d8c6be16430316b6301f58a8288594bad9c2413454ce5e19cbc63d601f16deb067d69bcb1350c544d8e48629db677906b4d15017b5a68ae58a4d9eb28c691780a7fd62883fd9db29670b93)
(br 173
(k 8 12 0x1631cb14a7efb384f0d6eb0982a1a5818831dd2f4325dc6b4358f2e24bede585e27394f6793052ce0145ecf36126cf37d76a0a59c9e03af20284f111d410144d2c1cbcb3a18130e8d83a8a6587f2058168297db2900b27d6cf36b2082ce9e0df4910e1b8cb813e5ac35066c092f226414c5c65c792c4bc36828884105319bcb0423c93525c41886292217197033a7cb062cb4601b6822310223fdb0c6d5b5066fac0fe74f3ba0fd134832e12504332ee4c2f26a484d6ff387c416b5bc1ac2f7ebdb6d51862833628dac974e902056b414f4315)
(k 6 12 0x972b424a6b793d0c0827f60d17dab389e388a4260c9b0a333674f061d6b8cb80899a0cd8119d5682f3349808b78ceb6c82434e9e724b86ba733a7811a79bcb15b1)))))
(br 171
(br 179
(k 8 13 0xb03d94f8713d05e1bc16de34e07b29a22c37c844a056b5f0145d2c018c1251fd2f0c427641083f257f90dfb2da1287643be5f3f1a26de417a5cb82104ec818116ad790d65fb46c1799b7c7f7657c0422fd91fd12c4b59ed336f829c5a3d2c15ad8c52cd83e0561705a51e88a36b2e207e4a173e10dbd9e1982c2f1e042771a378fe3c1e4849f252f094560d8333bed7949438b4b0d)
(br 184
(k 7 11 0x3de37126cc68f0241d0489a36c6b2199ba26cb9883e2539983e263360bb1f37f9a70fc9265f30d4e1a36c6498941b5f8f2fd923c8b4f018b5b1ae89e45bacd6c6a618863461a0a06341114f09206bca6b783a0eec98ac91607e405391f1094252c8d81435346f828660593116f292c60ce4c3d6f91e28dad175a1a4b1a26894ad1e4ee2c414f212f4b)
(br 204
(k 7 11 0x179c417c583cc53845666ce2036119b590371645c68b56d9b2fd9630143e1b4635fd92f8f0b202c632639dbc624a67a2efcbe342344abe5f1e0be8b0b97c6a7a586317d05169e8f00d790b07e790d890baf22e97845141b374338346dd4dd5d2f00dbf1d26d749b2797bc99ac8161240c790d89136f24d979985d0242de402eec6625bf2f8fd9b1)
(k 8 11 0x18863829a4db1da81a338f20b1dad0769c2f05e822e8be75e408da8bf04cec56409b4eb2c21991f220e89d79179989bbb3f702c2f1fd4da7b1d903c8beb5bc591798b081f85afc78a622d8cbd3d2c4d8b86f45879893a79b6306c459302826dad8c4553868d99d884597c681b04ac99e5ec2177265f2f8f0665e1f91e5f760584819cbb18660bce5c0e9c6ec76407e4b1a5f3e0069d97c5b6817d6915bc19ac8bc0a62c23785e0beb4ee2e348d234bc19894bc8d055f236c63c174f4beb))))
(br 173
(k 8 12 0x420293fd31014453c5e0d5144e3f6a04f9d3911e72290229e27e58b134c1444a6759c9324cbc179fe806c409b39b451a3dace417aed52c2f0e84989b38b427640bccca793670678a6294cb77c198ff40f593670ff77ed40588a2d0db100a636a120088ff9486f79434b0d0cc4511006c48677e16f211cb2244b3339b10dd053f07c3fdeb26c1f1fe87e949880a3fd0f80d05eb11b51d59)
(k 8 15 0x169c84f39b501a13b205ace721bece720202d7c0b0d0917c0a42eb48a1a3ab212f3e9e6588a29004e60c34d687a4114a78842931248bf0b10892d23b4347a494da50df53390102149125626f85ca42c34241f3c82c2fc2c7ca40a734c634433e5ab2e20054316b380d675f0341d05832625d97b59c85886b385e736a02f1a27808cc9a585a188bc956a58c98177618ad47406b38b427642f06b5cc69698216864c4a57c1d430cc052d6a201f60f72903545ad84b42cd4196295f0b19939f8f)))))
(br 179
(br 109
(br 161
(k 8 14 0x8d4d9368b190424fb572c47145a6d8c9f14c868df58132111b4f04c9f6208dcdabb1a34cd02621b8ab8df3e361b060ba368a0b1d768ae9327636424183336224c836056306635bc55234ecb1710c28b5d66b78ae199b4727045011911a38a2d1c61378def83d472346d167c47228611ea3f48c65894ede8e02279626169144018b398c66ade36aab200315211fd09c1a17c68178f88fca342c51e240840d1c9c34540823ef361626d851d5c1426d8455b147012b1fcdf79178c4353c8bc62c61f8366a03f13a99b31210433665a78aa412f50623eec265d889b133f0b09)
(br 165
(k 7 11 0x44889493814a7aa94e427d814a44cac1e93671030db3d71292bab0ac4f00e6d145401899ac030a67c66a084c031b0d066eb4fb3ae244d86cc8035d4d15450076319bc8448d80e6652224d8113b292101c14a6de40fd21547279500e74bcca86b2ad4884a960a69be05052ef2a6f8ab198813028689e9728aa85207df0b09)
(k 8 13 0x6c8e4e6a1c8fd47a0d06f973040e6d8dc5aab18360507e436661be5d16aa27a2cf428b7a2c228a22e37361a2b620532a0848b4795279f19a26dd414053f502f7c439f07b36378658b3d435fd4727c02c241d547b1a1798e415e694a39050219739296af7dac3919a56327a0e7d3be548f4368b3e11cac1e61fd5b62e1167efb74a6df587e7a554a4451520bd26999833a569863539e005653aa0a3906b1099a58b419485ef9be19bc8c421988845eafa079ba48bd1290e9df19ca81e62947b137c8a336f1b115a61fd114a5e9cd0abd21db1eb2a1fb451b3d0d5971)))
(br 94
(k 8 14 0x9b872aac810627981534416db49ac3a7b1984278399b035872aa6a7b1a98df082db8700b1a7b4acd88268ad1c770293cd828c6e78174f93a7a58518d36c2999d3819a9edb18366c2704e65a6b1a9a7d88a89e0df612902a8b365613d354c19cd8054f94b08569e4e42114a47598cce9e9b0669a014337775eb4b807194cefde4a49e555c0f23c82c6d640456d209fa9255926c0426d5c149b012b4712b363cadceb1b4f0a3620bb9ec2620a95e6d1d1446d88758d8560a2a19fac56af3619c9435cda0ccef2014574fb67eb00549212b4f2737)
(br 104
(br 161
(k 6 10 0x45826674f00cb0b7a3936a6b20210a281d80928140102afc80aea45a49383ca3a37049e03e2db09dfa3cd93621310ce750dbb661139b19cea0699d24ab134f0b09)
(br 165
(k 6 10 0x4f4d0b713c2c0d344f27210798f4da39240bfa53d20616016c2529b1326c1605988920b4f0504d93dad8ddc8f07fa0b319b0d26c4f0b031509)
(k 8 13 0x8e6a2f8353e23f744f0b0069e6f9708e92299081d82d4c363c218d27c58aa59360160655db8f11b0e0284ac80b11c961c550961006998706093ee9e1c0c9445c6a6c635d29936324e2980c211fd0070e26d8d4c15341ad1e6c3511f4a06163b8efd262122bb222d3697268a88fdb469849b058a8484782c3e49e0693e2c6f97154b23c830b20c658584a784f630263eac0168e4b164f14c9f3613e2c479bcb3ae3454012171f5a0587c9d69b4f618709e8d87034aa120ff5bf0e14f7c0413064d96e9e6f26d4c0b091559b1)))
(br 161
(k 8 12 0xb700636510ad24ec9c21b88c401ae85848311856216ff21c47e414279f0c24f15b48564e0f23ee9213d25c4620b095567065a484b88158b4302484e5b8802a493b7a2c3cc45bc9ad5609dad0d3c1882f2c1882c24566d8c1075a165b82c7d4b705bab48830c8aedc448ec36f2de4e0b1cb4f0b06cc262131a056ab7258815dcb098e7824879eb8792eb0dc82dbcb11b41b432f1075496d0b7116456249c4433b7f107a1da4a198b62ca1e924df3f166280b0330ac44c29c240cc265946c45461199b47)
(br 162
(k 7 12 0x122a816d2470d60a5509954f8f205a9852ad05529b70a42d3c06c66523f60cca42e55a40794905f6f481b0b3503af8921882c1c073a44f7073f712407315f91a94aa8485dad4a884ca1d97e4365e215a7ca60332b8f1064eca5962ca537ce40732ec57c193d9b07a821d69c533d2541c75496d2b6344fed80c97a87d81253db2fb37c7aca064ce540494d7dc754149290b4759)
(k 7 11 0x67a3818d240c9f1ea3c588b4705f135aeb5258dbd0c25dbdac9f8b8d0bede0317d3ec31e9613d072a25c7fc5d4f298a823959a82432e5d3c1fa84f16ad8c6f80e5403156527a6a2f84c19365117c7c427a5d5401cb9ed38bf1a558033b8ff94ccb4f976315870674e8d22d368e0d423f4efaf81487d99e1cf60c5f136be2a32cfd44b9fac38a7be72278a4978b556359b1))))))
(br 109
(br 194
(k 7 11 0x17da40402899887a0289889c53e03474d3022363a8a04c141b03aab7c3904554f404157a45c7a2aa288a11554058ec40d1eb8c36fa45d55c5644bb188a0375242408c42694ac0062695456100d27b9be228b2a4a82f51b3109638314a25c4df6a41d0dba99b6b1824fda944898d6fa5d876888d8e81fb0fd04de8898fe83b430821f1d19b1b119545635957)
(br 184
(br 161
(br 151
(k 7 9 0x332a40201aaf528a420aea28a0bd77e94746681554cd18416945d0eb351453a95549452929d20f12f01470ca6229474442b0e93fa2fa2b954f454b98634ac2065f48b0f882231a3a51c42f15caa23360880a8dd731730f11540a8b6f1b)
(k 8 13 0x309bc790887888e8d510bd48abb08e4a0486878afe9022886e34810e3724f8d2708d1b2f0fb1a6213060e83adf1ebc8190f14701118cab7b9061e2364688b4708b7b83abb0280eebc083a4f1123a889b79088d878840b791f5c2203cc8222479b75271d422c468f9b466c6cbc1b0843736621e2122a0e84f7d8d11c00936361e242321091a519053c4406878988035743c62c0d07e49b0183f21e21b1201a1e2a238ba80d0f11b7d0547152b))
(k 7 11 0x1d26c4e0d2a590540c18908643159a9015414e82a13a7593d612540c5cc260c1d2a91226036ba0f4263fa208d88caa2ac91227036621244a68428a05d954544a688f06cc43c425ac208be6b6d9b13156357))
(k 6 11 0x1f844623a2a0a89d8f8c07adb163094e83366f984de3d116aa0e02c67120c137a4667a2a0f5342a8380b1d8ac863270f435a6b18a813e908fd352635957)))
(br 184
(br 99
(br 161
(k 8 14 0x905d328aa39581f98924945b8a81bf8339d92832960824e324d8c424544904874a90362a0a8e56be0b73b672537ce11b041b73fd3c93862130613b0633f58d881a70cf2240d3ae922a6128c93831eba48c42454672988d6f450cf0615094649c0675a8c9141db8ea583b5b805674927048623a569e06e4c030331b2624a3a586124a39582375d3c623618a3849785eb73c842a60ff43b792f37a286338a48c424a50c9aa15c5aa94a75aa8fb86f2f130916925e2245f9a755254702a8df58789bc1546dcc6f1ff1fd0c4226b844766f794114a078d3aa8cea561251d59)
(k 7 14 0x56468a82f392f94a17c9ebe62f9289e5e3326178c42485ec32e0284a3fb5d184cbe2680a8eb35ade09a4692b5d197e3c5bb18934649866925e14cf5662c8d0224918d1ab4089257d506741bc2701a4cba095aa78b0633a26c69e2a9671))
(br 161
(k 7 11 0x2f3ac42ae830929e13c9b315fd13d245424bb0495c9e359d2bb67094ecbb04875fc4f055fd00a1f5198853d249c01664249380eed7c0ac9914bc5d8757f411df00a4e929e758844927126ed5d2c12a993f264508e0a8d091143bdf1d59)
(br 165
(k 8 12 0x7a9a2a1d722664d870493e0149fa8990a2c18a9a5075156453c987a9a75a6c114fb00c14e91380ce4861c9b25e448f3d15611264e0920a1309870524f9d03ddb5697af589a098707f56e758ea2ac84e88a786d20ed812d603e2da4117bedf5cd81256862829e6f9715630456f37c75646a8a475afeb7e3f6c6f172d50bc923e3ba62c20932e82674f930c4558894841494f214b)
(k 7 11 0x1a9f19c8e72278072f27ba8196127efc985e3102f61976f479460e88b26b316318c6a31318d2e0ec92beb3a820bdc92c7169e2a9643a4c87090095567258029884c3ac80521ce5863c030bf231e097c1594d0275a9b4780fcafd87898848264ec61643a621865dbc330b292db168f4b15d9))))
(br 165
(k 7 10 0x4da3c0c20cd9122f597630bba9610974d99937122ac64e0748581b090853edcd8eb3304f0b034d8f033ebe927553324d61938710f360e85405a4c8f530ee961591564f47a5ed46b1ac97130513c52923652e3a09e169a062793908198380b33bb1d59614b)
(br 170
(k 7 11 0x53c381d888bdb27a5887031393e8ec22ae4405d698e0d3e0bc83b1871340bad15d93503a42c13ecaacce44b74db1879338c274b00dab8704ece9666258c40185e29efe071ac3d01c3d8dba68963a0beead6eb63002a980dd405df4b0d52624f7e8c3387dbbd3c268285e6a26c994e8303b1870bb5)
(br 171
(k 7 11 0x16431d18c6be02ff6d8b34c4d00d3cdb1acda8598b03b472e19ebe0a1be5cbcb2c22761d3d2c9124534199e8a74d29c058d64c35b81e674cc3f5bc134661fa0b6f6107ac60f4ce743301d3a78a700c5f2e6e1c0b8178bb737cb897174f4bb1)
(k 7 12 0x2c0c8402d845c6f13ccc1030bad35870df05c490a586fc4a585d6428d7cd368302c0b41a6cd5861c17dd80ceec34752c179a912334d8725c07a97ecccbc0564872c8b210e4b0fdbb13d9c244145f0e00accdbab58d300e5ed301590a4ef459061fa9e966a9633677a7916779ad3d36a61366c4f8303870b0d53688bb70f329c7b3602b24bebb563))))))))))))

set_option maxHeartbeats 0 in
theorem closed4 : ClosedState (140 - 6) 279 (0x40003100400000000000000000000000000000, 0x410412000000000000000000000000000000000000) :=
  (br 184
(br 96
(br 122
(br 99
(k 7 11 0x10e3baed58894b118a90a5d370e2bd1bdb81e2890b5747d4388de3c45e21b92ce23ebce438bae243de95651b1bd8dc7cd3c38d75c427c3de81ed3371cfda8707cd743673a1c365a460a06f840b6647d5743fd708fd83817e44b1bf6e1c78f38158906c16c18529f131e20562443de9a8fd8c4bece144889ab0a8df9f443b625e42d9eda3560157cdc04ccce1035d15271f37f)
(br 119
(k 6 9 0x1ea04ee2afc2386fce11fb071ae460d8a828180fd91838460d8a829a8ae2309532723d88c1fb4b1bc686e35d85c2460a7483e61e200c4b25231b152f)
(k 8 14 0x3a512ee0300aee0bf07774b0dc9c279ac3de80701d1c7407270e2612d898610b828dcb4d48e64071d2890503939c612fb7a40e03c4bb85ea7d8362b0e0387d5ae5b2701f3052707cc0a4a13dce41c8c0d747703606019841c8da60eef631830c36e5aae25a47562d88c2d57610ae9ee064e3c201bb4157cdc575e8e103631b8a202b844cb4549ccc0182dab3943282a044d841c8c2f5d9228d3083a5800ec6262d2301ea894fbd358785)))
(br 98
(br 95
(k 7 10 0xee389866f84c10247f4008267cf85fc7d41c66d3e7c2b707fa9fa008ff785fcbec30afd93dc008fec8a1c4b159131ee9fe0f8044b008fe93f43bcc804ff3c3a2ca07a97a56266ac9e960248c4fbd5311b564f711949be11b2232503c6699e14ff074239f9161bf01f71ab08c967161dd)
(br 109
(k 7 11 0x1522587b68499448d4150f1102465b0fa8895b408a82dc12641e3ba768db8d0848078bdc08f713c60286e32815870402d0902ed1509f1399225da0ac3ba1da2b4200ba29fae1377b5846c3c3507fa051f370f1889ed1aebbc22e9a60a028d8f9d08d31f30f101)
(br 102
(k 6 10 0xd4344142b33430e19a64ee962e97e0f53b86cccac06e845424610d79f611ae4a2a360a8f40acc8168468dd823ed0561dd0f)
(br 88
(k 7 9 0x71cc80438e6403a252217a44b71809e81fd0176b86840faf4801e93d26744850f10ef320fe8f99a2298fa8788025f87d53fb684243b998a12b0a10f51f568c3cc8e12fb1a3c23ea1c2772da11f30135)
(k 8 12 0x3a41e2078cc848660f07fa33013a41e0126d743fce0cc84802ee30456879906c3c6508c6c04d4b443b8c1f7a06a3e6021e212c6e021a87b0891010030eee0d9ece2184dce3366b82a71bf99090ac0deb8081ea1b0f35a14fe104a66329583fd03c7847d4ca1b83c44d969a69f421b88d847cc042b0078cd300b8685dc1b04602998704615e110e3e665014c9583e6708d7611b650f3505)))))
(br 90
(k 8 14 0x20f4f135d103b88a143501d18b2adc51c0d4677e1a8da1c54a406a03cf5a389486e48a5942e28e9e5e85ee6e2d95af6374f00d3629006f65b4f2d0330d23054061fda09c06660f1b1a2230e00dec6e01c383c470a0a00876bb804bedce52d1078811b44ac44e76890f2e21f44b404d412a241b8fab46ee1408fb577ce23c40adec7b97d852bdd18901037f07bd20f104b1694939983c07f5cfbedd0f035700c097c37aef32019983c43de95c032325c28657b01e2f632708d9ce2fb8500cf6bd870107)
(br 162
(br 50
(k 7 12 0x1d20505ac2ab0700d230728496e31baf8c215a32b8077707760d0f08481323352d990ae6e28cdc052d3501c243c0fd86e04224b54c1432d58385a019baadfc0432838467b09c12708396d583540968a846173540f1f12d0f48907886f1b08350788480281e393805270f371f)
(br 62
(k 8 13 0x36063a4b4fe123b86e16fa4b481279fe84240a7e12d09a11181ae800cb66c77a30772d2b35e11ba0601eb8297ac34685eeb68f17f332345d0dc09867b0486ea153016e1d0899ed744b71942032d1b4f3f8e13846c1ead75d29828080300c141381ab9b8545080c373513f0a787956150dc3c4ab1681e6e150306e4e01fad50313230f78d847d1ec241e14a466e1685aa5236128c0913154101e2123bb7494091beb34c1b0f4fa11f)
(br 110
(k 6 10 0x5d0650f4ff427a8cbcc4fc3e17ff5d1f50610fd7f12788c34603c788fd84c88b7f1332d187429fc2384b4c24f0706e4ee31fbf)
(k 8 13 0xe77f19415022845a9f7e061073300e46ba15d842a1e060a8fee81381bf8c20e09cdc2a3e0466a11818364f2b87829120d9842a660ac08feb97b8ef01f0cb65f6078a257400bfb84c307e700e0f5010d466076507c2701f081d75ffce70383e17d8383fdae700c3e5581ec20e5e202733151fa3046190ad080e03f0969abff8fd804ef96854198f84e5709c7e0416dc85ae3a3056112c30e3fc096f7130db7c570f2d71a7eb8464b12d8f567787c40f0f8bef6c54c20ac1e5ae34fbf29))))
(br 66
(br 186
(k 7 14 0xc8201c3c03288061e3e65ee3d80e3dd083de18bde862464a12b01d2c3704d2cf6075a2595d7a5216c566e23a58960e00f1cd6bdb185a1cd6a582a6e060961e2b6521f63d92c7b1baf53ec4b00f8603a0bd8e85ee14a89123bf48cc1e217bab45206ba2aa6718b40f1708a95c6e04c0f7a579102e6705f6c825ee34d3e1e13295b61)
(br 194
(k 8 15 0x2f40196ab98e6d96ad80e96aba880797ad85e961986a332f2341c8c070780c96af2601f1c1f294b56d7a0560e5a19a652d5eace30138786c7c0f7209cce0f0d8f87b8070f71336c0d4bec4c3dcb48c09c4cb55c1689f1983899184e4f96abc88199183dc62d1f01f3e5eb6c2718cc0300e24273313096665e0661eec25d818032fbbd2d8f8259399ab8060fc48533fd3b9c207d21448cd409f130f76107d97d81ee1f151332d15)
(k 7 10 0x7b118382d7b2d95d4411838be446d168a83a5714c255d818f8bcdc2d03e22a6e0e41b7213c76cb44f137bb544c8c1b938540664e263e2278ed96abb0803ad1ec018991800dec4eaef41c01e7f75a6e5e01e20701bd8062b7a6882a066e3e27c2ba217a0e9fa0397a07c28e0ab9c11d58382a1d03ad2d8b)))
(br 58
(br 194
(k 8 14 0x2d558db0bf5aadbb906aa20f0f71f0aa9f0f76d9a605d52d01a87b829aa1a87bc08f9aa1a87b9789b09182d610b53c1a8ccba9fa1193e1fda13c08f86ae92583c2b0493e1e5ac713e5614e26c246665eb638c0991b8d847c1771a7de83e06c143e1192cbccc4087bb683fc603c4fb20cc9c5e9607d8363ee07e47dcbc0fc899443dc8cb4540487cba060158fce1e054b4156de900c2d0a87809fa812d0f71315273357)
(k 7 10 0x4b1b8187ba731d084b1b81867373dd0d1853b18b5ec9613944037b00372270f37410824e1b09b0833bd2b9be0179c3cdc630acdc9616e854438c2eb6c23625af40a80c3ecdc5b408362705630f1f32f70dc96004560a3a41ea01e11c6025e9ecac147ce8400f09c60105e706e4e4b6147))
(k 7 11 0xc30a13888c2150fd931cc713168020f9954403c1402fb26718ad1bd98e6131cbcc70350a428347c5ec226639b57c031aac20a5a46005276100e542a5aae6983c4e012141e0ab4c068c04a17a409990080200938296806ae2f00327078281e3ba2049c0f101651f37)))))))
(br 126
(br 159
(br 95
(k 7 13 0x1293e552d0d2bac2061516394df8c77f3b1887a96e1e5cc11355b9486a798f1fb03f61dbf848a116aa97e1c70af8d8052d5d01013f44efca51ef201594c406c363dfc5f0c4342d7b17ed231135d7100a026898276120447ec8f1f5358101497d8be5a6dc13f6fca51e3b7f23c47eedd829bf1d82f1e9faba265bba23b8103)
(k 7 11 0x5081c4b68427a4273379040e0968812da10931076060ed3b27330c477423f88f271da528f1b3b035f0121b0506ccc0762f023643db81968088101938811b0123c8f288038e525089bf80200f490201991c4038f21c43cc97c93fc2523f60457e4e205d4250e0a4f803812f92dc2223dd604146cb4d40ec6ba7e877da36ba06350ec3b29110ba1238425eda11b311f))
(br 89
(k 6 10 0x3e0c8e25b948fda0499035700f7a01f1e3db207f1cdc9103ab8fe1f2455c5400784640d0ec7c5847700818b60cec8eb990cab948e257072d2700e325b16c2ae237e3)
(br 152
(k 7 11 0x12252ae8a15d14c40feb66b0e0edfc2d9c499812d3109a101c077109c077b3b016adb29fc24c47c1dae7aaf68700ef6876508f7b4396db8b723c625f26a942b6373b2d0ca3b7b078105b949a80e1c3b6840e625081cec0323cb6ddedfc04328ca1fa62032f622ad9dc590e22ab820d5c1f12d65455b2911)
(br 117
(k 7 8 0xc01e91381c184455d1440cc8522204514710455c1c9c01092d001370f107c5ba06655d14010915003d20fa28370115c3e8a5ea0c47c370f808788b70edfc040c1f19431c98d8623b0901077b)
(br 75
(k 8 13 0x3e2d38c4fb896cb4bd422ad804451f3d03b4f4571b08e2110e2f63e24c7af6020e1ad0818805c4b427bd8fe3f1e0b63ce23d806b69f7b1a15a5b1e01e1c221a98add3c09d90342d80c34b49b6a898fa17004b603132843e1a9ef6184061f08a283e0eaec60112d455b0b40ec62812d09a1d9114021f07f1fc63be18f0a0424b47f408fe1f3115a17121c8300441ae81c38387c3b194c40030687dc38c96cbec0375b74fbd10e06039680bc40e1c168aadae8623e319840c96c7ec3b812d11455729)
(k 8 13 0x1a9161c625f238c45d6f400e983e326e076069e1ec0c7b1e06405c4525a07c9c35408481937010b40481e1d3db2699b80eaebfa2b9e818d08485bc6a78ea3d17e94de80eae263b8248a5d8f8d32d1a61e2034f012045d0304c3b4f01077b0047f51cb857c3002ff5aa30fd28c0010f103ae8fbd198cd8455b01c31091f0b546031e07ee1c03c3af816d084ec88707175155ca40044501ef81e1d74d307c240a8485ee32026e038255c65c7804d0988ef0c1d8c72cbdc070fa84409fc243b8703c406075d01ad7b4f1f563))))))
(br 111
(br 186
(br 110
(k 7 14 0xea6e0b4270a1532620c42d078509471073b4c684d7016505b0b4c60a037b0154182a2b2f73e8fb85f24a1e20302f73798a82b09b808620ac945fd0166b7cdc0c41435ee84ec188a85ae23180c070196ab80e8f01c065a1880718828fae21b422d854310500b1bd8051c43c4bf0300b7f329b791c7349b01664c40b4157d46507a8945a033b01375d)
(br 117
(k 7 10 0x3df80e0a8acdcec00c787cc0303df8035b3b7f05a0101c7c7d40788047b858f39c7cd7d4209b8bdc01bdc78a75c16bd8c22946101d3bfc81e24e026e77023d8378906e7bc117cc08f87f370131)
(br 173
(k 8 12 0xba003f3c780ae8b601f9c05fc029947cc3e8fa803cf1f02bea0060a018a88fe705efce6e02ba1cef65ee0f61e2005ec0c7d401e78f14c0eb81f502bc885e700c7cc01c8a5f77a52fe03aedf80dba8283d402142f61eaf20b6263ea438031f573bd828790d818a80303d79cdce77b015d14c065b0ff21b03017f01380f39b8b60300c540fa838df01e701e5a85ee04ec03c395c077b00ab657285ec6c7f0f6bb1201dfc047b811f531)
(k 7 9 0xc4540a862812da1710ec62408c43e18bfb8ad8158f204b55c71ad8ae5ea2b839841b8765a02009786e6b8786e023b8108b7a22c78b60138969be07a809baef3b387f2af183fb3ec7881e71540cb5ec0f9df8ec637a1d8bc3b81378d))))
(br 176
(br 159
(k 8 12 0x3ea2f1e0aa67052938df8178f0cfb20d9b3b194ba27e8280a36620b99c67b9106173b189060d40f1e2e313fb0117ec031b152f0d7e91d81d7474ee850f6806e45b5f8a1ed4ff0f7650b636ba6235c76ea284a5441f023e1b9cd4a018eab8d60d0993171dd0940e85910742f2e879031b9d8c66c0b81a163ce90386c010f292f3194e2005966c0d01daccb178f1e437c8f8b6c1f93587b83ecbec0e521940470aec48acc4141aba29e23171036623b9b034db858f00d8200c36c16b2a8fe8513b0729812d)
(k 7 11 0x15057644737174c61d5703a47372bea80f1501f311d8e817b87c454151cdc2da38755e6c03ae8ec5d055941b099d9880f1504c2a5bb203cc40f451d2071389874b55ca45715d1c1a1682bb2520785e1f37678f1060e374c47457470a37ff5d188a1150630a012ea84b51c143102a6a9acb43df440a79c3d0a1f6700e5a01374dd311f1d8171))
(br 196
(br 170
(k 7 11 0xc52b8077f00e3f021a03b382f3672915d1c5f0f44099c7cfec3ec0d18358ff9e834b5ee340180797e86be8743d1fca35cc0bec68360f10181ced3d017b2be381a17078dc1f53517c1e2d97cd4a40e9accebe1d4350a60af8b8381823ea0baf025d345fc2fb58360f5038b82d6b9b3b0323)
(k 8 14 0x169186e8e07a2d012abd82d071eabe38f27f6891c51d0800a3a34b4a13e8077917d994071dec2d230f38e0ae04f23a194b51cdcee2c286071da22ea382091968814106fb41811d28d1cdc0b5e4071ea8605ec2d3728c79415bc73b9b0d52d474695c01194a35d473709b072d0545a168d80205471fd361f71f5a1231f45a1582dc181370049b817b2b8fe65194fe1fa32cdade3988131901a46ad9fda840d034aa2a5a4616cbcc321582736192d5729))
(br 206
(br 98
(k 7 11 0x97a85eaa1038fe942360da647cc7f2981f3d81dd0a105233742b0097a81197aaff6bf82329813b04742071741182d09581b7f012fb01cfe5e82305a12b02d050ad088d4efc151740d82d0958360d91c08075f50165)
(br 170
(k 7 10 0x7ec0195c0e5e2ba019744600e5f63ea02fe0bd02ae639024080b190a1386c079cfec8106a465e2048d7c5afa0f97c5a36e055cf43d88c323f65308e0449bd88c041d7d4230dc7c372341af61b91dc823e708dccb40699cddb23385c3a4080c540380dac2e0246be3d99c169480e65ce018742ae6ae01ea653701a33b)
(k 8 12 0x1511978c746bd8dc46bfdedc8a17b003bd81bfde8985e7939dfc238aae968c716918075d39c230a84cbedfef4076398c192d1e4fe0aae81ab9482a0ad088dc704d8c5a6383685ec09855742d00c4dfef42a8642b46034ac325a6e1ce5e6e508dee4a746969182d7b0b4dcae3c8f23a4608f422d7b2b80700b18b48c2b075cf0239d7d404dd945705f01e7370011f1739b84180f39691b7dea863169180aa44bedfc06cbc77c26bb7a0c8077a630ace6192d57293b)))
(br 216
(br 98
(k 7 10 0x3fa6c52509587fa1530a4f21e8fe252a17f7103a509183d7f711f1001070e247420a15805fc7d4711da38e23b00e3a2316c6dfca4bec0101c8c363a43e013d038e871bf17ca38df6571021e4606e7eca1bf712965)
(br 170
(k 7 11 0x6aea7f1738bc03b880c0701dd4077f115c0ebfe3f608cb4ae76f201e2075f51f50f9b9c230079d1a293b7f01c1fb1f01eae1fd70df1e808f60ab188c7c7d57d40a8f8465a0fa8a55cee041f37cae07470232d2b9dbc9ce5e33802c62307603ce16c57733b297f2fb01a23070bea3b810edff9c071ea3857d70b47a0f3b2965)
(k 8 12 0x17a2057e5ee1d5e51e6c0bea5e30208d7d4035091a7b7efe3e6028ea2fb1fb0b40eca8ee211cdc136308ee72d4105f60eb9c3606a341cbc446dc9ce5a46b9c4dbedfef437238ffce1bb2ea85a179b82f40b185b79179b97b831bd95c473701c2ba10b40c8de423816d9b3b016b4bff8fd815de57fcd21797d8fd8252d650b6075c08f0cbc42321ef42d15ab99a16bc9c6457f17ad97d9d8cd039951ce72b9782a2d3895c039691bc8e94481da485e71d8e223225c645bd2fb7fbf29)))
(br 226
(br 66
(k 6 10 0x45bfe88ba3fb88f986e572f5220e8e2f41cfe509597aa60dc7c1bb1df45d0f131e8414a17f5b3118eb601d748d09bf9565b31bd0638eae718565083c7a135b311529)
(k 8 11 0x143f62baea6c0dd1d7463e8bfb886a570f8025703a39e4e70a804bc0703c40e3ea06f5ca407471ae02571791e20fceba0463503af8082963e88fbfc78509583670cda640574d11480a01c71321bed15836023eafe622b8811f318e639bc0e8cd8d123de83d3ed5e384640e391cddc400f38a40107d180d57c0745fc0f12283d5c350788037458c7d58f023e31c01910ba811f50d5f50e21ba20f1e038a1052e9598f0217d4bafe0a8747c476389fe5f50f117a8f6236391c37a20ab60146c5f207013165))
(k 7 13 0x1e3c621d0f542e2001118feb78e09de9dc58b9c7711c43d1d31801a313f663738f1e438b421c4772a31698e394d58b61de387b2d0b462c61686a0b83c7919a2bf204ec2b31c7056985bc702e8f5f23010a51e009d8232d95cbd4c418c2838ec88518f4ecb5360828e5ae228dc4c40f47f61eb5e5b1c783d31a84c41e87bc787f2fb35c76ba28c6a1ee41312d2915)))))))
(br 121
(br 159
(br 102
(br 176
(k 6 9 0x4a670f0673fb253923e7c2a188390e645acaa1b844d5a1673b1bc6203d644330382b584b4f7088d53b18d0b39fd8083e607c53a660020a67aa06ccca4ec031a81c00ba99b78015d3113)
(k 8 13 0xe3b780e177847fa0262036b78e521992c419a808b70fd948780a9f0143f7220f1e27f1c070cd2c5bc7910cd761883b186f5092aecdc3116f1ca6fc0ab682a5f8becc415332926c01df9fc5f67529c7076027d07602066e198960e03344ea2dd2cbeca63d44318386342508dde70cd761b0cc376eea1e23dd41c6407531762edec8f1bb70f0aae60ed1e0af60e0608f7507739788339fdc18c4bec0439ccc3c2fc7854941d46edd3e0e39cbc4cb064fecbe132fb014bad))
(k 7 12 0x3512c890fe93f68414ed944b7ad03011e432988ec660209fa764a0965fb0dbc9d95a47d290e4cf6a583b4fd1b7f01032640f501355f2b8018f09584c615b8e8f2f14b1777e478fd8c7478fdaec8f017f088518938806dcd45f84ca412ca6dccc00d0802c64b3098825dc8cebe3fb0d8f692dcba2fd748fb76903b05793fa7e847badb97eba7fbb0307))
(br 119
(br 102
(k 8 11 0x50085dbdc79766e66a5c68b6056352cc2228f601c56315a4f8d0ce9eadb737e7019298f0335a610aec8678f5715c157d15f3427c2a763a8beedca4b927c6c7a58d82a3381fb8f155713cae6e87ecea2fb8f7b0331ab7008618f153723447c28b6af6e18876e74f010bf76e0947f5f46b8f154b330040a06c0ab64bbf09600bd80aaede15dd63eb4009d87ec2db793e578f7551c7)
(k 7 11 0x188ea258d86e1b92d179edc097cf6e0daea282e80b34cc36f2769e1eda4140c809c53e1c4c2cfb20cf34329748f1b69014b005ec1ce703f6b7290c5843112edc1cccb70e717d99dbef8ed5b8dbc818149842236335d0b652195bccc6716c965263e7b74557))
(br 155
(br 95
(k 7 10 0x3a19a7c5d5bab96e33a789e1b5d31e65dc2fc349e223b7a18dde8463a3cbc48f1ff1c715ba3f9c5d1b770b74fc7f397c294a318c84c31f099c63558e97a98e1d28ab46731a7c581d7b19c4f97e3c7c882fad2890a2f4f8d01)
(k 8 12 0x793b85b9d9fddcc72f990893b7739c665e4a02253edd6c6d74179225bb757330bc290a6ad5c3b3097e3b290a56e3be74f11450c44698e25cf6e4c81d2246ddaf200e8c03e75d06c4a43b7d9be0cf6a1c0edd3cec8d478073237a3c6f8d095968c1516ee406c3fa76314fd7d029515b891307652a13783e63b0317d4de0daac678f3b226df9d3dfc2dcbed14993119a8f1b639d861279d95a385153edf9c0557ee44750fd8bf62fb3b02f1e5fbe719332f01))
(k 8 13 0x8f1b8e25d0a4c222ae03b39edc04dd3c8f571505e570b6c69e220eaeccc651bd6e1d8c5940310606c663d089bf85db1b1c0c1de3863831b73a283b23dd5440f50d97ecbecccbc3700f5e73750b386f1a07a8620a5d0ca5ea019d8efcf7604cee0c7701c4b1a78091a1d13c1d33631746201db81d334fbd18eef42639c217c88628f650fd0bf6c1fc6c5f8ea20fd8c61962cfe83f646db8d9746397d9d5ce5f5a46a84670bc78aa7389b1a78083bd89e5705b02e5b7f8d45032ba8d034fbd2b435448a46e8401e87aa280c04bdec04dfc5e1fa20dfc5ea2b657c787))))
(br 101
(br 159
(br 176
(k 7 12 0x7edbc4fc884e6705bf0140565088de3f607d5be044c0500e256501dd4d23f611188a6bb02804e1efaea2523f7023e011072f31b0e241e123cde0e3f60de0e3f62089fd137838dc083386c78ea1fb0ad957faa3c8c4bec0d26c7e54a4f9946531d541204d1215bd94220e0a5a35e040093dc1c14a3c5447ad80a7c6dd4d106ca4078fe72f)
(br 161
(k 7 10 0xd097e0640976cade008fe81032ec02de0c5040087a8eb6e5f609704310f55bd68b703512fb90e92fed6682f990bc7ecca02328e20337b7998c5f97a0dd85b0a50fd5b41670e56f271709fac173be94e62b95f4bec154da09582af802d38a63f220d2808a6712b44151016f11c59cad0047e46f27550836e0fc9f42f41011c41f92fb1821f93141052b2d)
(k 7 11 0x4e178094a44388185e526f0a4de0e2e0176f7f2704a2e0f7a15494a54181c050f4201a0e00c149c0301136313e0060ede2c0500b78a252148dbb6e25a3187d8f31af8018dbe8071e0c46e842700c6d8c7c631463cbc270560b7e2f056afab2944054c01ec8a78b1481f9db71551b2d15)))
(br 161
(k 7 13 0x82d010fc1818444665b9a05033a98ac8832a3a78b60c408d15bb287ecb784811f18e06fe32024e0662a0a0bc0ace0153a6753178a86393969ce5e3202565b96e085e7e1b701669687c738de3f71a73db97813f39682797ec2802aa2093cc34ace15050f)
(k 8 13 0xc59d3ef4e20089f7a0b4c24f011574a069682b89581b2d0887c0676e9f7a27c7a0cc71491a671c4a53c02a39021129612d270b57a2056e531e06cb416cb46ca5843e7c169989c0d9787ec81fe65bc4c5ad916c03888b619e76716e341de6402fe01e140701b700b12071163bd87031379321880948b400a658c111b4f87bd3b44f612dc6219c653ef44f0ee1b45292d052021487c7cf80a4b49c442d02d2b052733041895f4618f1b2f0fd915)))
(br 161
(br 81
(br 115
(k 8 13 0x1844602a561e205aeb363aa7b08881fb309181e202a23759b611105401bddd8bb331ec758fd617edae66c70f0d751031aed1354ec7c5848e047c03c4d5613b114286f3b4ec2fb1bc2b4f8f7bf9904f8f703c51efcd3184562a7736082ca2d0ad3d6edccc8130866816f0175fed03237908c4688c0f14714dca5de78f103a2104544677362e81e2ca61711fce70fac0869a388cbed75bd7c0edaebac217a8bead73334c3c5968c15ea8473611d85c4de5a236047634d8c7d43b6b9fcba1dcd99847ebc08d70f5de7194035d474f01)
(k 8 12 0x10b023e036984f61044c4333aafcbf7295cec1e21193c5a572f5790d3a147df08c570a81ea572379032b06131690c4a50448f047c0319ca5236100aba819982bad16d3f9edca50c25fa552b8c34ace39cac1752b091e09787801c2c883d427c8d284f2991dfe413d1e8427d29540d7ee9c1e2385416a3afd83d4ac52af812a38fc8834a0f5ed075472dcd05296a3bfc97ec1eaba378bf6760f52f2309fca32f69c2a35dd301))
(br 76
(br 109
(k 6 8 0x3c8f34626687ece3164284a3a0e84e479ab61bc7ec11b1c9f343d83f743b07d43c4c7d108d32de4f77023441e28e0c88d6c064bd41f50f1278101)
(k 8 12 0x1d16e11e68563349c23255f02f5bf2566968e9d81e3093abbc833069f68aefcccc42b93c4f61bf5b888ea380f2e88133bb2df340a9989661111d4f04b111d074b7c7cd2d02b3d308893e19db87aba29a6032e58f08c2ae50ccd82091866442093c0ea9daf8315bf0882762df84765b9fc533be7670208cdbf09a607d8bdc2fd13a08c9db1817adbf087b530af94ec749124451d09856ced1d3cb717c9a256db8c439edda3169147e109c472dccd744d99a9846c7cd3b2d01))
(br 186
(k 7 10 0x21485b7244059a258ac1e5e0081e5e03cbc0f0167e7015e083d67cbc1e4bb367617f3809980f514e9dec73bf9025314c04ec9c8511677d60be68c85b70079e452c1d80876f2563a3c84412c032bbf1d668a602760760f1012f9b727c27e8acec91e1015d47)
(k 8 12 0xcd0532f501918ebc83fa054ac03231d66a38150bef96b45d17da883a4761010660191bc8312fb7385f67602a37f18e3780c8c299d8ebc99a1d452dcde2e84630eaa99d8083a6208c02ba0097c85d2f11759a5f64fb34031dbf309da39681e0103b2f5078808de1e56f3c683087a3e7c1587a809986f5b8973e1e1d902a22fb01c70de1539c8f619f39edc3c3105f6a276a1378793b40b0b9c048cbc1d238321751c05ec0a80615bba71fcba184758f03d62071c8e324e2e879020fd80503421d87f93b8103374ba816f231f))))
(br 176
(br 159
(k 8 13 0x11c7ecba19d3f5020a9f0d802df949bc0d9493faa76310ca0a5d471304f878ccec06ba81188ba5f8e8066f35e04620a01bb736d503ec1ee5201b4e1f9290366c9fd51f13b790cc5d0713f2200c6cbccec478a43dc2b0186815a7fb2ea802035d05472d07616a380201687b4c594dd0f980f7ed703c5ade6a8a4508b5ac273676ba168d729510a43c2e8f887660eb9489c08f831a103b6bc08bec1d87a86d7405f5c6f9c04cc169ce0a269f070dfbabf066029f3b23c016f1dae8d514eb93fbb020285b3e9b18276d729e70f2f)
(br 110
(k 6 7 0x4cb67c0e817648f0281e7cac2d11eba8a271503a019127c9f910713d1e04d3d1f221bdcce134f5b3b4b)
(k 8 13 0x16e7d75140397a5b479daebb8960052e3cbce33643c4797a582d9f6c9420f1018a82d9f6c8627183c06762a0a0761e2a4b811757e310f85d0f1e43c502761ce5a8f188797ad948d827fb9ceddc15310d91bec4fbf5b77009d81693ec82bc8026c82c084b771da4e06f5c0414eb856beaee0a1df648f9f07054d79f1f002963bec93a2282746533e76ba03ca51e4f85447cf87ec89f0a94801678f4b2f330220ed901db2563c9144e2a27c0d1c889135b4f3b0630a11074b1d)))
(br 186
(k 7 10 0xb7290e28e1c636e25342026533e5a4fc78a173b38fe7380e1e34535f844018dae8c44501db948651be032f9b71928406ba5347bd05d413b27ca75b1d1045fe105fd912da085ba78b3b471045f878d05a1f909cf81e335f05a5f4114e4e2fd135b294b)
(br 179
(k 8 13 0xf4744676208f51e2c3d8f0834a0cc6c4b0f1f9112360fa31e9488e3780c8c00c7a766f1951e2ef417f3811e71d4681b1eb28bec50b897ca38a60f80c6c8d049f03c347b1e14efcd71d8360f01dfb7c82f91b1c4334bbf3103c7a708da1c5e5f653b611e2d368f019cca8d4c1320cfa58968107e5048ca54403e3e7db213e0d3b270a6ac5f06c7a5873978792d427399853a70323ad)
(k 7 13 0x475a009482ff9ddccc5f99a28523b2feb40ef48f28811ebeafe66ee452851d968c0f0184e771e80c1f1e01b0103232fc626603e243edb68239140a1eb4a400f6f76b0dad8f3b4b71af8233313ebe1e11d091e18ab51f1a28ca51e662b67c7fa099991a59785d0f018f40d8780c7b1e066ba523d078f18891b38d1ca7368a41b17ec031bed3fb23a11f))))))))))
(br 178
(br 194
(br 165
(k 8 12 0x8c0c153301f26954502aa2118a21f2611cac780f150956d81596301c5600c9c5600f643c54696d840b2d18a8408af6dac0b13510904511812d8211f03952d164139991856498848c0c0951b13835b4504272164cc19a4d82fa6249a28981825eb266317d23c2f31a50509333058d89c188d817be8d89ccf64543c2ea29b216c4c0e330193822560f8806058f50f2110a0f3fb6080c03b4a0ce9d93f7092d61)
(br 159
(br 176
(k 8 13 0x2849406e6831d249929c85401c783b93330ecc404bc830bfd067324dacd36736c3ac887c83501a043c057539d90734c33af89c97dc819979c98c3a8394e66054c4da0a8e69c3f65641aa176471b9807063e0194c03c500d8c19926035dc518c259185d9172423512a0413d398c15221a0e0ec14014051b00c99d99b8c3b312f1301f9336b09c6a1a8141c340687e40f2206cfe4bcc1b0341c15a4851c23617f8380e1f01cc41435cc0d8320c2ff0bfcfec3f30a0380c590c45e4a660980f96db056bd92d)
(k 8 13 0xab2ce28e5ab2c64c2a004b594fe4e308f2f932ce28b6ab0c446df97c9e387e80b1d8be621229862122a6391ec7071a6c64c29b1aced9c653b8cef2d1a77eba509065a638a0b45301978a965b40348aaf1c848f7183504c08cf5d10ebe360204c1c3e06db2a24d065e04a015b2f132f801c9978019f4ee2c036b1defaaabf1ea1002bfc601a330f5b01200886260c0c0064c12099aade38090f22c5b5f735126d62e81f6db3b8b038fb11ac0aa980c272b00e0c34411ac7dc3e2db03fe41150fb5f2d51))
(k 8 13 0xb417c3c985b560c8123b01ff26092f875106398aa32d5b09910125b2a5081890a540483d6d968cb45406626b656048bd422a428641dd6c4cac85092d04c32390243317d025b1798346cbc543d840150dc08487b1acec82343c26452a004ac8336d2a512d09a118e51a10a10ec1602a307262358c328840796ad2b0e0843c2dca9420f65a3006172d05a1200c41c480d3c38027702ca7418d848bd0a88a8450d8f83c2d0105c0d2d02fd1ffb71541f0d1b0f151142e1145b02168081fa5f117518359b1)))
(br 174
(br 158
(br 66
(k 7 12 0x26c68a048a2f62885f6b0e2e04f22231160ed4451182e2b3a1185c8b96114246e23c50911d0a88c4183370ba8ad82388d4574c54686e2d0cc5d45e40ee2a340a9b90e2f3a1681f62ea242060a26e463346866475d3151a4183d545e408d44d41048d444111c683b791d3705ca29d39c357541b5112b)
(k 8 11 0x51010906e179db5002cedaae841cedaf39796a4f300741b57502335272281a9381dffd4c230df1c059444288dc0400a019de7b52f0071aa2505cf6a0dc9c8a0dc9d4c63c98836a1191cdc059444c55180aee9bce85a4c844022ea243a20568c054028eca9e1043e25a17000b7da38b83a5a12199147b17930271515998022b0122b6fb791d03ed1c15a2cfe482466ea20072ca20b8de74233b8514ea799951444232285c75412898e63c38dc37239d2fb53b))
(br 161
(br 74
(k 7 11 0x55e40db419168321680d1b299e06ae4821f60aa0e74679e88e1f637bb3e7401188a6224765a34f04f1e97e7808f3c3e25eea2fb3d721f6189ba0a8297ceb68220058c3a9e31c042a1d5b522465e836a1fc837b97e8aa0e742317cac5a3e20e80900b2a3d18138ace85a4608c5627111d4151)
(k 8 11 0x2f10dfa0a8c13e7446ba1108dc1e72f0562eb9c9c1ea2200f843e437f9e0d269aee2a373c09e0af221036d47146022881d1f11c14415180b28881fe5af397823cf1b4a25a5703c4e011f10474959ba1f9e5e0a83e03271588d7b168543c16b280d190e88195f43f7143d9d0f47d4f0863417e95da6fb8b9e11c02a3a798be404008149e6dd212753cadb400bd82b21003a2cafa1c2012b2105f202ca7b46108052b00968835b008f9babf2fdba425e005a66607a908534f31d4f4131))
(k 8 13 0x8eac9e5a8d2442a5109e2c69e20d3c0d07e48d44b5041688e1da4d8ded3c18868740096a38013b16cc58d940050da17b1700c6555bdb64b47b364b4c4868c19ef29d15030ae0316947422a4224c343e25701540424ee848d4406926c6f69eda1460322d900e264e8b6ac07eb3f14da07a995268322478e0211718a0d085ed10ca02228888a5e762744c9d0caf6870fb4f3163043a2112c6a14f33a8233187d8c73aba13a0be3e20aeb424600a1f63e21d416758cbcec0041c8c1180d098b6807d04ec441d9199eea0770eea821d4ee74bc32a0800b293cc232f9139d31c7b5)))
(br 204
(br 158
(br 179
(k 7 12 0x8b13c7bd3c40f7802f200b2ca82a590d4591f048599e4182b167f2329642a3e28e07d06b23a1fa86a0140f786a0900b28440f86c581f61f167af804bfb8fe62e0c8d4422b293e43e202764832fac8e83459670d43928b98a267832361)
(br 159
(k 7 11 0x630022f9381f4a09ce4155f416317c65a53385f52daa789fa8b50227517daa78afbe99861006d58c04cd6ca674a03e0101c4c183e01650064ce40f8068406a34e458936b03e2ce4be07c5e036b0fd62d4424ce5845db5c58f)
(k 8 12 0x22817b5076541bd853b188a7aca1fb9d4441a8fd47a0d00ee9750fd1783590178306a20e2406d58e1c0058c676a097b02fe81a8d0fd1b1ac18bacc29061274e0218c4d14560f312c6194c6ba8a12f6b61062e00d3c396a560a81547171442a1fe13423d9641206824547b0a81a1eac926aece0485417e80acb1a28f615468d915638f19c01cf3761a195745e22db806d5ec8518c05645a8fec2eb2d1b184e1b2bbe836d91e64c0d65a715330f)))
(br 176
(br 159
(k 8 14 0x19d564985fe278d3819c8c55282b180d191ceac1f7642c1f527f9d45ff7601c09c831a171b3dc85c98b2881751d4da311123c19c6ee4c595cc0d01c18038589e6629e223a3c6372d23e0c526090f17502790357126721e4fd5b4690d764cd645d3ab4460f3b473c07c44de4057500a1e094e76437dcec999b8cec1cecc78ba69312f30417c09981a6a0d48eca35e086a620a076158213c5d41451e12e4310347ea763e2cae606b074f12f30cc030718ee802073288e3e3105692141b06179cc0703f2f24a1884c282ff673f507925396bd92d)
(k 7 11 0x2845400aca63c60543d658c155b0ce1511c69824357c09692da103c6716c2832809745d852d4759710b30aa1064198da365e2a1d85e62ce1e42824590c42474b76420d156c598502f59332942f8986d18868bdac558c3c71239021f1d2d57))
(br 170
(k 7 12 0x1ab8788c4982ecaf7561b2fa1181ed99454074255c931a87d5f498382e97885a5f3b09498191a8803af8b48e541f16cae6638c7c7471af95d8c2f0d4ae3a82dce5efa1c95c3ac015fd5f90046ceac67f6204027f67d5f0701c3a83db8d9075d0bea26cbac09ce29473b26b752f0323b5)
(br 179
(k 7 13 0x8c233501197dd784d3b6102010041dee8d94364ec63b650b28a862472b9020b678690b5f994c41d3b174028ef69e1167646a2121a6827d34c3a02874e41d1a6220a1a0e37e141233809ebd99e27a3b8883410d92f8bf06ebb665035441c8d6459175a234604bb9e1e81d4262e202402c601c44038480636023af62395)
(k 8 15 0x2316cf45a8b84f713d8be46da01a2ae21dd2609657ba3a12542359076f69e0810081c2dd4011781c0b1f5d0ca22195ce2253ba9c97f453c401d957c5e4f310460b5d002668922b7a81f3393e25d4073b862120c5bec045b45653bb513c0391ca80790e0e01057540da80091838f564055bcbd80779233b9308d676c00c0e9e2472a204ba9e23100c448dae902dea76188033b5d9d10208a07453c403c0323052f02604edd6d42cab90687b51d48e27887dcf217ea9c3eceded3ebcdb40c5749e63b39fbc31694f4a82cc0878e27ba10f60a3b5b65a363)))))
(br 214
(br 176
(br 159
(br 64
(k 7 12 0x17809b91e3716aac3e4e300c35d97d0d49c19a08bc060220d04b4e40bf6ece41a01c044e2d6b04e01038280c662ec2cd44c0f51391e2d07d99103539d91b20b4dc44146a26da1682d3f505a7ebaa0a0bcd535d9330bcd52d85007ab04144cbcdc0497837cd4083727111f02cd4049fe8cc05b285eed21105070d67)
(br 207
(k 8 13 0x397ff5d0ca4219c6c5a038cd7fde40940de40327eb84d20eba0d5b4663040bd2331a81cb404a8e0a1ad8b39b88df86a0101b0f81908045ebfe0bc37010f004cc69030690501a4e9c1d741b8d47cc442c1ca44d5c66285e05673700272910145ece1e002721e07d414013391071023e1b808d44a48838ca348fa836c103888296988370f50886200c0b7aa740b6047c198dd7405947485e026e089284a0193793b)
(k 7 10 0x720d1a4638a0e46b910120d224e03b8a0f906afe969aa1fae28d31383d40ebfa1acebf238c06f0b64b71462d080398d0b8c38b29a5065a1ace360022716b58310f9d9910b4bee0bff65f4e45d058655d0b47d4c7143701c361a0ec63b67185670f)))
(br 169
(k 6 10 0x2713068450de30e401130c6742b939140203e401133b094709c8a3a099f436075650b1f1d93914360c0e97994e266284d5c2b0781d6534a0c25a6130d2d)
(k 8 11 0x5c5a72104e467850728567214be3a5ae2b200232024692b0d2d34d9dc6842cc2821390c46485670f01e77390c824678503109851d2dd90333a138699c11c046401d3a1005a71319b4e3217d06121a0243417f4060c4c74b46720cb4238860c324e0bc2f17e81ea2607a8682b38782d1d2398a17e8c9d26c9289b3acc29b859450337d598503902beac8344e9889c843c1d01d112b054a83a131583c84473a4811f1d092d57)))
(br 156
(k 8 13 0x16e2f7510687175ba100c037d01e5e2442e760ef603ac8a0979dade385e00a14e70191a842d6e108bc3500858f985eb72f703e422f3145b9d108743a9791dbe7841ce801830ca0ad8d32f048ce03420f8136f53a9053a5e46766e0c7397b2b80191339b8785381bd8019137850025625d9c3907216038f0742348a54885e760c03c1d45394119715ed6ca53394a067d48922109a40e9c11c700113410350d09a0b383387a9a8064e0bf5540f51301910456e106dc0714dc8ec40030b0787852456cb716258af808320e5b81f2ba07de1740c058382fd903756d238f)
(br 161
(br 180
(k 6 8 0x7a12025060c451044f4c348f8c83b254bd5041917be8bf1f1781809910257d8b62463a8f23b0885ee0fd75bf1c459cf4f1c39e112185)
(br 188
(k 6 10 0x2b83a01ab9681d128cfd2275313a9e020e9ed06070a1f58e6755a1055010bcae840f53acfb065f03d4e983130323)
(k 8 13 0x1f271650b48411b2ce817918221a1fa214119c6711be8567a0561a298048ec6442f91809831e8687a1f25bb61de5a05a235dbf030f65fad3a1cf0790b61acb5f69e5ee1ecafb08c88ae5bb695b12144617ba7a544201d7f73117ba7a5445071469a84188e96ca8188cc081b9e07b885ff0fa81e0083c7d4270088b7a858d30ca143c4c43ec7b2c8b404b4c7d687bc190ce1f26428ce190fd919c32233a420336e1e07604a6191f1543202188848e024027a0f0b5d004a1210d402162285a036e3ea14c7c02475b90201311107402170356c33808c8011f52d8120153db3b65a3)))
(br 152
(k 7 12 0x4d0adc3809a105fba790240a1ea048387bd8037d230a60e59405ec461a826230114a012f0f22ad80f7a61405c621a0a01a17b14c8c3c886c4ea28d947907bd22ad0b2ed9dad84c880ecb61d6cef4585a06d0b28ca11210250a0041e864dec24c1e44ef2d23ab)
(k 7 14 0x6bd818e7bdc8d0807ea0306f7bd95e573cb4210b25bb62dcad8810a7ae2b242bd92248d391d8a3e34074a12e8743ea1af60b542f756078f7432601d810d0347ae25ab2ca003b284435ec075701dc4b471a1156f659b12103d5906b88e30da101a5ab15b95a3025474e4b4a533d0bd8952d57017cb54c1d4203db0a65a0350909420395236d)))))
(br 94
(br 169
(br 234
(k 7 14 0x11d89b66e023655f54bd88488a8010d8789c8b064891d8ce8914f3447c751d42111e88f9978ea115dd94ec2449cd2f6139160c0044cdc729123b141b5041a09ba7c685088a0fb11534c2a0d376502b62215ec2ad334c0242c4899ba79c72b460744611b4c3483014ac46fa098545617c1b4c3c4dc0a835a2825a34cdc8315e39e8474f1a61b463b0361ed31fa151)
(br 254
(k 7 11 0xdc644605e746541830dcb53d308995cc50779ea201a53a0c74dd44c2825a16837653b12a21019273765731f02a376538e543750a881e0695b082d1803c8b6a7282296fc135294adf2c2078ac011a9160c476b3a084568c5a8b43c561b91e2803517ac2f7137b418a5c708b6e0a8d86878370d098741b85c3454ac0fa272f7c5372351b1)
(k 7 12 0x31c2337c50460508c2a5e6e106026e118bc7cc636a8215b088aae3158d423d02ec5069ba0906c29e1098461054326f3a4ab480f718283e631f3d7d4d33103da7a23ecb461a829d3c1acb46074df14628e40f0d41b57b00d615aa088213916d6760c0ac1e9e2179d0562e8205e747d29c5c1a82c21169c560687d18a81ada94e72822d5f42737c523b1)))
(br 159
(br 176
(k 8 11 0x365642f034144cd46cac805394889ac6241aa146c9a9faac95c63136d0d41305164930283bf88ecc42b965fc4314f111c3e76182bea3e63b2f295aa510999cdb67e28ce139ca0d8998d127608bc33c18837d33e0ac95c672ac511d03f6f16c40f19fa429a08089401060829798b6282ce9f2266e1b43b511f10239d81dad473c1acfe6c4329fc944ef541fa8350a5fe1f94100d0fc8f8a880fe88c47c43e45fd3141f20d2ff04db60ddd50a3e23f283414f92d)
(br 158
(k 7 11 0xdd456a156258e2d01eb6a6a84d446568b3f14dc041ac98dd8a63b5435db0dc6b3a0d71c66009ba0daa996a3501a815f674069aa080163e4d5057ed473da86a79bfc504a8e029785d3a82808051d6dd04d4bf0951c62828085a41357fd51372b)
(k 7 13 0x629b8b40bd6a0253630b72b0097856010ac760ac8301b52f5f0cf82b25ea6e2545f0d434830049cdd44bd4b50463254011a982051ae8a89680e92a984a050c12f505352b0b41ae8944bc04ddf400dcf51594a9696a4a8da31b50102f9d0063e441368fdaa9b1838025a9786d1b80860829b95af8419b80851372b2da1)))
(br 179
(k 7 14 0x3e9cc7462a0d9dc4ec20cfbc3900a0e3d075a6821a06b687a1900e3ad30da303a0f8ab2679b58b2af6003e7a2c0ca9855c035641d068aa882c8eedb5586c4138284e3a13ec9d4c2703d5c271504fbeb41938eb08cd0f2299a4e32028272515c1474ac0599714138268fc2279859c3b0a5389c54c7190137)
(br 149
(k 7 10 0x5e0707809858db20c8542f0102f19012b0054701d3370045e33f140d6d4f0642a0ce3ee9e1bb280a420346f605ca2c70df14042d4071c07089b58301178700401370071c3c372bb1)
(k 8 12 0xb10c9b8ae339b878b1930c797b1b5004ddec19eedd201375915c3d31bd8250f120e242500f1c5551e80ac8ae0643c47d624e6e01a3600b1d889e5910b2e13d6aaa0362f602a1ac2ae0beec026983e3234cbf9d04178042c01cd3d00a5666a145eb5195cf8a03625d8059a0f52142a010293b09b87f581641c5ca620b0b1b64316d40bdaa080edac600e3f6b8ef6005330f22b0ab8450bbd94e00a2863c103a358a41a88b803b18b80f4e456159214020a93ca219b1ed65c45610fb139)))))
(br 84
(br 244
(br 176
(br 159
(k 7 11 0x4cce6e310042d5f97d7a405073b42d01316501b9798074e13c50fd05e633a018b2b189164c4098f8bd626e2d418300e04c04cc01312f931640fc9c968a739488c67429c3f44f142d0f9d9)
(k 8 13 0xce6e2bb6467375906eb203805370107a8c520b1af8c509b1862b1218305e6e57930feb0452fa0ec56424ccc3c8aae23c7913d387ec9c82080af8a50c43e32bee20aec82f808c854ce6e1ca942b63420cc0ea623ba80407c81a82e20c834dd7c378304c1f2cf03e48e674102a134107c8f8ec96820d8802452d651a615411a625139a602ca26be9313a2617ac5060c13418b409cce74094715d95b))
(br 196
(k 7 10 0x1383d4dc2d1a6b71e14d941ea6e5884500b28b3266f3a661685eecf025a6013137589085a5702b9f622c4b42b0543203420265eecf5f04e8d62b66e8e00d9e2c87c5e826e07d8bf8b17e79685e0722c8b07d9788bc0e3c17cb437bafa0cdcac0044cdd6c5fcfb123)
(k 8 12 0x7b47a542d256c6442d18ec5645b208fe4ca5890a54dc07ae25ab2508b4541f32385a3742685ffc0f140827031f30b3a402e1002b61e2626e012e34231862b19d5b950ce6e16a842d00684dc643716a983d2d0026e008ad0b886250c9963220848f42b11508a013302602c6189088a0147375b65a30479e9718c0bdf56c23038f25ec71419c463e698ce01192d8ea1f300f3c6246be6e3a83ecb6c631875331d4dc8ec50427896d8c50806466281ea26b65ee2b801eb3d48e79b8b60722a6600e448f3c8397b19db5)))
(br 234
(br 196
(k 6 11 0x2b8b62a02ab6a131213700245d3c048bd1bdd0812572d146171e2c855a607a9096e078ac3d42cdc34a11695c1596801048182f9d849462a1e2b6a13747)
(br 200
(k 7 11 0x7ae25ab21de5bc25087a9a4240ec16f74326238a1efe1142ce1ea33c98b7330591da4dc025c68418ceadca85b4716c7cc58ad80e5a0ac129ea339274a159d03d5c21f302777be85ffc0f7422d1b818f9859c21a609009bad8788f60e62422c46e022c8e233809bc28025a02af6370134c7ff2384b8d08b1910b53c00d080f3322d88a89e0481e202261501ea12d30d375b65)
(k 7 12 0x47ac463390cf63420177bb11b9a615a10dd62b61a1ba859c0040383e602171e6762d9887db1a085b3700cb6c6a108a33390ac774241add8ce84f0f50dc2a57930de144aad4b2c67206e07de23c588b27b8908e32a5a05ae32a0a97ed471021ef67bd8680971630566e719d4fa16d)))
(br 179
(k 8 11 0x71063de42951624240b3e57140fa93d43edb21882bb3de068e2d32a008b2377165a3102348286842ae0430201828691cdc37b895c5cf0d1a4e63e362678128300594ec158073ec48d44d901ad74617f68c32df809833285d88ca77aa1066e1a0fca0c8d04091a434069bb659c516c83b0700b280ed2479e02ff41651f311c426c95c65349183823656cd8df834a8d8858a2651b4230f9d93b1f161)
(br 159
(k 6 9 0x2b84f144151371463c1446e06ae596d33c829d03c06592fc7ca136a3c1dfc4832b80f937590060182bc80a022676c22086e9d20b080101da86501099b8016961c500d1e3751b1)
(k 8 11 0x833716ac637001a7b51bd8bd833b1025d201375916af659162f64193802251a7a564dc34994831f3707a6eb22d5a4109440e4c0a868db3ac2ae316d434daab87130b4ac93aa3288a8679d2881eb8a6f621fd616403b5631b2b223c3c8aaec25385d3a11565845abd967147b2c80e478351b139054f60842af607ce5431d281ad56761711ec2a670247cde8c28bd855061dd9c515a93aa3288ad3c48a21fe33004121537b1a1)))))
(br 74
(br 244
(br 176
(k 7 12 0x6eb20be1a67370379d13570ce6f0bd605e53a0d8ac8939d5739012010641abe83372d02b62339bd082d65055040589d94048ca4a32808589d7c02d053a130693135b19c17879c809e44cc556c15a10e4dba310a09470f92dd9)
(k 8 12 0x1ba34284b61322370b215284026e320a8dd6e8d940dca623a4c47150be1a6eb6cb4616a840f50b5956c2fa456e4c2b1065f0d5b37c7db0572d01d652d195078eb6002f605aca02b78f4212035625ab23d98e1ea12c417bda1f1d6e4cc720c330a0328e120a86406840d31c640d104657d062dd9a0119652d03d40480464075049c5594159300dc72c4762c260ca023a8306b66ea21586e5301c283d99d89b20b338763c1e9f5ef1cc672082011931af85763420beb1658b06541c8d890ebe822c4745f17e3a88c72f9d5bb5))
(br 156
(k 8 11 0x1062f9180942ee328b19d289956d144981ea5f233cbe42f50398f42df6ca0217c00afb2a0846c7510465f208cbe4bea50b7db2cead94cc4285b4248a046da5397c23374109750be46a10f9142db186e46a11642a231f16d150594c705f038f07cdc8d46042b1261e72012876363a09448741cead80ab69043ec15ef4ed08c71b98e376f531fbcea82104dc6339004060f5919d0826ea22f94ca12b05f7505036d232f)
(br 196
(k 7 11 0x16d0a4c06ac85bc71698f421216f1d4326f6074b55c0be1293038f00eb217c1c2ba101849691806bd8026383a821309831f44e049060c556c007840aa0b28e809532d8ac09030d63968470105b8e37da384d085e197a4042b178ae83091065a5f412f5012034200213060f5032337)
(k 7 11 0x408499190656536d7914cb6930121a6e4980d119b818372d50803d5e424dc8cac16614032379536d2fb0822dedd88532ded96a4c2d014c8c0646c4298696ed9b8378514c025a0dc0684508b4540d375ba36519e17b11b841375b08b2d50bd88b2d509bb687b2d849428b2843d4dd260dcb41b80d081200412bfa8b375b65a34f))))
(br 156
(k 7 12 0x42962466a18d8f0a230920c7cc70dd042cc285f03236dd1066b6204666380a6fa28200b02bea1440f45b48cbc0399baf8e722460bcdd6d04da9e20f8be3c2c2f015b1330d58d8e7200d8c6e8f0f72edb1ed04879db18501e5e03c5600c1a0835839db15b0be826d104a22740db4bdc3736e785f1e29ce403911122f9b809225f3541b123b7)
(k 7 11 0x2d023b16505ace08ec6476cdc58841a0ad9ba7c682d1505f032300cb4dc05978e25e2b202dc42d374f6d0090d2b99e465a1688c2f5bc731c35178aa5f072540c8e3c8f17b80147db801b7472f1006998773edc16474f0cc5b8180ba2460b2f3751)))))))))
(br 151
(br 164
(br 202
(br 99
(br 76
(k 6 10 0xa74f31417e99637620bf5ec1d3d8c1b898521f063dd5827d3c6ec4cf18c9fa74f33c16d1c5072d02a523708f5615330ba761b02a5263b735d1d14472d3d)
(k 8 13 0xb71bcb7039123676fe1ff9c160ba522a8d3bad1cf6e348585a038546f39fbcd25ace35c7dc078a246c0e9eac6ba2dcdfce3b7f4f0167a1db9c465b8e9be3d0b8304519dbd89bc0e3dab0ba761af12d36e448d3aed30b63b50631e8b46c2c029171e8a98c5a369eaba0c6f61982cf41c3d0f60c0b1d9bcb43b05b18dbf9ce1b07d9bd4498e9ce0b357f07f4b12acc563298969b72fb05f76e08f7077f2fb0b39c160b4d512ffa2d721))
(br 112
(k 7 10 0x68a34394686a0d99b7c54a44297f9a72ab0668adf15074cd0cc751d3c0390b9b7f1a961a86a6983d582ea3a796827e641c237f1a562aca43d8d045b70a8070b076dcb6c46685adc075d474f71)
(br 110
(k 7 9 0x39d96e5d2f10443d5d36a36fc071a807534f55b81d531103d2d0701fbc03a99c53d5753c6bafdbcc4294cbf714f5c30714f5bf5d2104485b70b4261b024369ede627d6e8a388ac712d075d65)
(br 101
(k 6 10 0xa603f65f61618e64cab5d12345a16a373c31a98988d85199edfbf80a84533a2072b2fd4c0f7486cd15896855c484e727c3c660860c5b0a198452e3f61fcca2d8571b7)
(k 8 12 0x761c5741c2980d3d4c8be371e87b8df88f70f103c1c2c74cc80d868551a2d710fd1210445d0b01dae03e89096a211a61a1687c85a72378a4e9199e8a8bf7f10c68b8fd97ed11957416a7b85ba21987a1e22a42e20165bd2318420b2fc44b41d4c7c05b9a677e0fd9d8cd0d87ecec1d03856377e220b67c664f8546d74b506c3a5f617d9947ec0dcc9743b45594cdc43366b4c2ad94cc547f328ab65331d4bb745)))))
(br 190
(br 101
(k 7 12 0x418083fc00f3833ef2fb18c0650e525f75a21d8cce9eb575b7019ec6dc0b1b754f1110b6e20d9c0900b197d80500b1a7ad5fc0f9982166214802dfde1c70c1f3319d0623ea02c1c7080db97d87cc114c8e13d01d17f21)
(k 8 11 0x1c0d2357c7a1e42e2005c61e2e901fe421e428f4be831d403260e1618cfd41a318027ae603815ed0f5f02a1e3d0058e4c070043e0cc40086cc442039fc3fa540d891b312d4016fc4a542c1501dc40de8854c4860c182e63e69e06d74c4447c7124dbc0093dbdfc5d0fe36e6008745d3f8dc180276aec99892a18e24bec4f773037be958303a964cf683a8d31c485f6e70105f65af380bfc9db80ff311fc95e7b71145))
(br 208
(br 194
(k 7 13 0x1987a02cb6e2246639add15952607f82b0700a3af83887f8487c022b8e4009e8aa2c1ae83d7318d563d650564c2b8f4962a12dc6ac32036ca4ac2be2598495710e6440d8f4061e0cc43a83220c321589012f1b70bfe160080fe9e8aa2db8d16fb311560048bdb076edee01c7d46200456deb5940ff1a20e16228ea036f2a1e98c7148a1e0c75054f6aefc07b86632be6d36169)
(k 8 12 0x1900d683a8c92c2f5b1a2b42e00b195a238bc1838f43e412cf43e51a02e6312c2f060e1592cf43e43f45d61311a4da255a634084f5b43d0064cd200afc685f1cb2b098e784180e287a00b186a07ed146aca21830f90842287e93e1917c4ee4450f95d616f04165374860c5f55b688e188355f2088e69170fdbf19e1fe319524c17830fa6e4b19836020f5f218d023b487e9b83e4ab1704b22c1a0894e4ce3491c2e84b1b65b9315f6171))
(br 220
(br 186
(k 8 13 0x14e2f8ce2e820014519b38bd88be4fbacbe2e52488dc372b388b1671701ace668057d2e3414c35040d170710db1eb034cfe70328b834c417069dbfb8380244b2b790e258681b019fb1672d012350441d4c0fc9fc8b1d703b4cbf4058c0d27da634868b853928b4654571258be02de1681a960d48a2380eb813112516811070d17b101c6a698089617e9fd41a2f9e7188a010a87fc5c214bdf29ab)
(br 194
(k 8 14 0x6b682ebe1bf124507866d70625f23b4105f26a4a4fcf88db4c5d9c0c80fc8a95f5c7dc82d367631ac27c6c1287150c8b8429505f262820c43f44295175f8d0454b115c632820046a45d70e43282d3670a70d4571b8819df06e156242c688a1a88a640232cd6161c0f6f86c345e0c69b384f92b4c544b22868b8068bdf9943483822b7459510e78693281b7e0e3534c05d40047d43f6fe19ae81fb4500db8b7339538c663521dfab)
(k 7 12 0x1bc311fefd2a5590b8801cbeceb5a47190ce5b9e007215383006b3bec187e8ce3396e7988ce328068b8390c182f839096b88021c594df1a909683a01176d40ea284785356510a6a0121836f0f908a010845f3c17c8873cc4313fa542ac3c40efeb921718d)))
(br 112
(k 8 11 0x1c60c31001b7abcfc501a2e7103432820ce28e212c343ec01c5ab2909f076733c0391dd5f47a0bb14d30fb29ab4f16e3343fdc65425949c6fc0bf86ea16b74f8d11c46b147ec015d2901d471101c22537e35ca411466ce8d7ff3a4be523f6e20d3671f31a6cf5a0e8051d3c17064ae66d3290b1821b0b6e89f1b0edf8338b4146dba5f60bd46c470be5ea36020be5ea3619f0467168d82b7d80a1dbf653161)
(k 8 12 0x524f2f90b02c0700a3aeaf852221c60c52c50439e718d0832f9890b089e06a4a1480afd59843edbd4038587c46af91a2983b71848d30802b72ea7af81d07008a4bfb7834706adb4a984a40b46c0788db040e16e6149a81a82eb86a1600db80383c5cc7c6a1dbf474f11750e27a03ae28543edb787ab737e281a2feb381b4e378fc81a7a9e01f65f1295fab0321ae5b78216f0f4c5c58a25864e2530605267071f009142911374840e8421d2f300fed6705c103843ba0f60c2f31e801359f673b433809aaf8d9880c92948128487402be0ca145d0088a2d1b9f674f476165))))))
(br 176
(br 214
(br 159
(br 179
(k 7 13 0x554fb29a408cfbaaac2aa7c2cbf310ea2276a3aa0e0d764d90554fea8aa52ce220e5fe007696b51a700f909cf305d4363490af24281eeaa3614e0878fc8670bea81707853143a6ab39b867013159611079f83)
(k 7 11 0x233db46700998015f9311d434cfa889f671b1707214f233afd81c5141836e62157f4ea11ea525faa20220f3e36ce2e0177507673a60c1702f3ece36fa6a0e5f4551cc5d44395687262004fd5b42f06768e4179c85e1c98ecd687ea556d0bcc2f33f5428c11a97997e8bb3878358318b07d20fc8a2c50bc180894250d60c3504897046f411d3ba5fb3a60c8dc12f6737))
(br 129
(k 7 11 0x11dbc1885ed9337d11c3a96ae0e8028e3481d410044e0c112edd2d23073c8fae3b674f13cc02608059c4213ccd382798d0044a3a0ce0a6cc6f481f32799680a39883a476f370cc52810d25a01cb59c66ba1680f9b383540af94968d80e3a3499bc8348feb6401436bef23044f31b05692d1f53171)
(k 8 13 0x45cae19c5c692ea2b88ae520053faa2348d11554f8d5111d0746f79064eb28aaa3809b8cb3ac184f765b3b283318ee8ba093a737045d070a46236d20baea0e5313f06188a5a407188d431695f1b03fd6fc199433691f517c7cc748d8cf5de405c4b40127960b3aa9b8420b5546c14e36ceaa14cfae829830b57c670d34e52aa1a5b2660b39cd06ebe3d073a7eb3385abeaa12e217efd2205108ed1b06ccc964529570f)))
(br 194
(k 7 11 0x1e4543d0bb20cc8a310f571a6d2832b80e98a58691fb2e8ca62e30a084f220e3d4aad95d710d266452fc1f55d328ca690531570f0312f93418332f6905e748cde43c2f2e8c4d20e0d9221e6bb2473a0fa55066fa261eae07226672a878073506c0ed28301dcc5c039a4e6d6552d2351)
(k 8 13 0x8f5a1f121674364c4e43901f28d372d51cf08ede4f3893a38c2f5858b6674ec356c675bce201f33a31cb9b21fade29c3dc53e4e45a00fad07e97b780e0bb78d9171b9dea9c41981c169c9deaa891ae82d2b82d0f723cf05282969b816a39cd88d12388e793b371a20a68d8839b11e414ecb48f542c4fe4e42d0b0f2722d31971104f968b11db393e5a2e47aa11ec4aede2e86647651c5a40cde48ee30a19822aed88332f3b4f0d9335d6f175c433004d9075d15c9e5e161e3c8d4cf6d02f6f364ef54791a81dc45c379785fb26933239dcb)))
(br 180
(br 194
(k 7 11 0x170272e002270a9603403808be2970aa22f6200d511f171443dc62557d2e4fc582ea25a07a6f8cd7cbc332288a361a1e962a12efc4b2102f0486a37020781c191545c6c048e2c0790a565d8c4af7b8c5fc2a590627b6da427cedaf85f959702fb481e63b77e07b7cbe190690868ef8087c190699caf7807fafda76c42958b2d71)
(br 159
(k 6 9 0xa39e32f3ccfb9711020113ef651073b8b081009960e7716c6388231638a2d045cb8be9b81a9585a370b80e7817cb1962f3a294db5f2db971b1)
(br 179
(k 7 12 0x4b514b851150048a6f8049f451fd09f5111070f476105cee40dca802df83a88898bde7819ec373b9359e8259d84b0d11ef417b0172ae18899ec3510b7751de182f960eb6ebf8911efb14f1463d8450f8fe0ef77f9e220f87ec0490a091f7b8113e0e4a9e8dc0466a292a029677163a806d8a7e583158e1cba2c79188311a47e549f9e016032a21b1b971)
(k 7 12 0x1e9c43185d3c1771b106d3e978a8e36245b180465d3ccd71b13902785978a95a8b012f69ec60a22b9e224540d0244c83069e71b1cb0f045d6dc84abb3fb0f372827d2b46908a09f4e449dc977167af6008021e3d13d2d061e85dc6c4e905f6e03c4aa3db7cf0103f4642f0c51620a7808030696713785))))
(br 162
(k 7 12 0x210f290a74f1bc281ee329551bd161df725d219716e956906c7a1bdc057d945f4acb800a04ba36ca2a97c3e0487908be1f95ef0df26f71fc80e450f4fe575940494c043e6bae9080f57fc7c2e562ca4b4150be52950a4844f01c84ea0426227a3839bd7442db8f37e4f03eafe5d214a94f7895298b2d6d)
(k 8 14 0xcbd5114070132c3c298223f9d808391c580200f96531f03b8b0701394f6305a9c8cf961e2d03d7349a8948a81d10b781fe0985c6c0f87f9082e1d10db90a010482e3e004e42a6a1652b5833190600b18a465c180366689a751291532d8c3c12f0c4b14a883589cb83850344b8303a830d33e587a65c19496a78392308c04015cb2c1b2fcbf0d07111d0a70f13cad8b2d275166e235d023372dcb56b16074b53c4452aa0888bcb14c080ec58fa982fcbae91622278ca16b5d762f2c8b290163c5b1)))))
(br 169
(br 196
(br 170
(br 121
(k 7 10 0x7f2ea2817338cf220263a3400f4b384bd8ee27c5cce5e4507446cf8bcc5c529d8bd9c052c4501814228d40602fe5711a3601858351d80e397c38ce19edec45b8091ac715d9de4ec0a004cc094ede41ff8e46a0c4f73ab38d84fa59ef0417418d805c10db38597878121d808d400be8195c078d402cf6206a0207f84b823e8d87b380103552f23)
(br 111
(br 112
(k 6 9 0x15d23387f83d4671aa353dc3a9fe340bfa4bbae3fe8948d81fe07f988e80531014d43f8d83d40406c057fc0f1752f0b)
(k 8 15 0x344156268bf82e553b2c59c6716984c7339eac4476387882d7d1799483a85808056507f988030789d81401e97903e3ea3b07c718f8fa8ec3c409c7c2c0102e3ba8577d17994c0846bbae004bb6203fc6a8105b44a4141f568bf8bad1059781e1540c8cec3d5cc0a5ff441797d83d4168f975942c2f03d9e8b72c523f022c48d775c3d0468d2f3fb0f5ae0597dc8aa671ee368c3d0359ec45a7716169f51a232345b160fb1a462e01b357d23550020075c1ea361e0751afa01e907cea32809ab3af8015f00646fe0671f57d236382c3a3e06c04bc67b183))
(br 101
(k 6 10 0x149694ace1e2b20e1c01016c205ea01750b7db919c149798b8aa74b3be8f82f0119cbd406295f00456418b9ca2967b123)
(k 8 12 0x1a62588dcc19c2e47627188cbc3d40591ec4231f12c4676ca0e8465e118f8462f08c7e2c11808757c5b918465e119d87a83a013f8461180d88021d19c8c7d9433a9404002174ace1e2b0074cb14698406d8b391829b8831585858998ecb1014b1d00245006260c560086c3d9c0bd9d2d078e0b9670117d8883010faaa5e06476a05f33277934ddc3e1db8c1e20cf632223699990211a1c89837f08d740c041f01a526999ae82d65758336507ac883ac7833b4595))))
(br 186
(br 158
(k 7 12 0x8341370b82b3d07514671ed38ce379b3c498242cbde9c5ca729c2d9e07ef4f167f25b961a8170d0012111255a40193a77b02149d38b84295002161dc36264c4d2c1d10a2c1d1a9120f21112dc2b0485b49683a068425a2606aea16214183c3045a70b8aa0c036244c41a7105146183f44c39928018993a7174b026bfa6930db6078273dcc41832d29)
(k 7 13 0x29ce5a312676003933b13c30623a21e519f1a47208622f1d97ba8421002762f936f174b01cf3c5d2e34f4338624711a319c4b1341a0b3c413ac0b1315d19d80084484163b41b90270d0b0141201210034e4b013013b831d03fe2e019bc4e370c0eb78768e074ec3b47a304f3311dce8843b1d41e5370df8608e7968934b29))
(br 194
(k 8 15 0x732f9f48c49a0cbcbf0f8e498878b21c49af88baf8009f61c0144c2c989bf80797c5c0788ccbe20587ecc8bcc0120c6c0bcf0dfee65f44e4cbd2cdb4a824b401a403125e67d137f05cfa5f2697ca09c350b15348450b8ac980bed9088b2609830839304855140a97fa0c5f96c40f1688c0781289d3a5af8b4ec0f1160c39a0c5dc6463e20c832d0f2280b1102dcc0589af833139313ed600c2c4c852c49a5a9c34d3a0c5dc6465e258cc8304837268a083097d132d5761)
(br 202
(k 7 11 0x567a2d010eb8fdc8d12f7112559e4ad1879930f4271ccf0268cdc679ba54a3092d3b8d09620c74ddbc23874dcec822588d373ba302b48a0c7446473b2441f77e0e801654705c833721d1b1e5)
(br 122
(k 7 12 0xba4980bd83c059d467cb9397b108301602bf726e1fc770e0f0bcdc1d97a5c9c683c89c960bccc3f3c499991c4f9a8c140fb134cd70f2f215d4f9017b10fd24f3f2c04d942183270024210842f25a670f0022f93214024289874952da772c20bc21a34b309060ff19883011707516c469ce84e3f80909628e17f0e34910427f01831d37e5)
(k 8 12 0xdc09c77d013727b1a1b8fe41a1e506e3d8d31ca303ea1f17dc9ec694241e51ca3e99ee414d308c440081b3567b9831f39411c99d21b215d2f61310fd31c1119e4c2b0acf40f1596e2d88933f817932f4b00f11af9d81e2b11979b82b5f34844b6340bd2c0f046093b37099932f4b024b5f40492e4cf63411ccf460a1f01ea465e15926654b3b05f60a349947c2d3b174bf2ce301b8a552d0bd2c349cc7c1b1543d4bc8c2307cdaeba168fa8d21132d947c5d2f03c12233b67b96131cf))))))
(br 202
(br 156
(br 170
(k 7 9 0xba0ca0276be0f423030103bcb46fe07514a5010745d772946739014b0bacb728091d88011910262aed8817538081918f8052b0790e0932c058ce5671976e20f2c042583f0c2500ba41e4bcb39232f)
(br 186
(k 8 12 0x8b6e01635d08b6f7a08afe10aedf84ca2dedb97b84eae97b787f231a08049158c6e82258635380bdde87d80fb012017b438fbb1d1808b1a7ae18871152c7dc5d4108a97873a7619cac0484e3a4e809b8111d45831dc171bb382e3d0cc8b223a1125fa44898083c44b5c760212c606615c4dbbb88a3a0161f77acb1a70c069dec0accddca72fc8ca0b194ec1ff5398627ae660ce829d3930c4e24040cce5dc32db8ec04111d454bb1)
(k 8 11 0x23330244605809b91413c45eecaf6231100089bf87f44de0248ace228457f093d3b0d12f77f20c7c0f4cc0edf8c60db7457bb1c5bd31cbd07f1c2d9e4e974d1738881d891a4cce745bd004ba1386a5622069130133bd0bb19731c1997e78ba1a9dc440e70c9c390a8790823370acccbc390ba662a1d45b10d7331f027bf00746c4840f008dc8a2e9997b788a32a7404078f9ce65451106e3d9d5888a7700e38226752c74451151202c6095141201c7a37f1bd411e1a7a846452c47a66379d2f3be5)))
(br 186
(br 164
(k 8 12 0x11c471d889ae58df908352f90886b6e378ec8eba1f62dc090bb1691ec7ea378099fc91d16c644338780945718dded04e30d3c5133f503533228f68f97224889691451bb8d04bdc5b97b882a14708b6e3da39d8f65b87b78459310826c69c1d8e98c2b0ec251cf59403077bf331957e8a5ee0675380c49ce8b6e0485d04f3a2df842350485d886a39d136e02266dd15bc0f475143d011288b2601ea02777b1146c453d093b7f)
(k 7 11 0x1b95845131e99722f61a70c6bafdcf86225b6205a37793b0ecbde341b8ca5a8e5b843ae085ef0ec44abf88eca3de19d819514a7897b084664504e252c9d338786a5762220fec69d3be5a3))
(br 126
(k 6 9 0x5a190b4542e8ca40257716c40a5771463a7c88a635d0cb6e0663fc196f73b29a32c43e22a04168fbf9de5c781684414bf08bf87ca481006ee00c9c123e1490e1b03017f3b8d)
(br 96
(k 7 12 0xa8441563948375d08c1e238b621623a6f37096910ab7d1811d89fdbf1f94111fca634151bcb42903c126e0d744067183dca40b0f1151f03c0f04c8897564e8ad881e201f0f10194ac4bec2c198060a9997d94df812110241e2438b4d664169a80712020788fe888907a8085d15276f7fbd)
(br 76
(k 8 12 0xdc371106ebebb67102d093b0df1406424c7ab1b9d974534655e5c78099fc9b8b19155e5817ec8d8a083e11e0a0191b1026b13f937c512c1225b4eac291507f009d848074edfc246b561491c5408b345d013b373f9a3e51625a116fc013b7f03c960481e032204b141b63261ed62131684d587a1e8f97c5a0127a2e13adeedb1358d3948a80797c26ce05424f43d10a7bb65a1f20d3450089bf8136707403063e2dc537bd)
(k 8 12 0xdd743fc7f2e280aa1cd40b0902409b1937fbd07fb7bd0f3ae08c2a6a17c97a1ff276e521787d964994af63c27a829097fbd00185669b88a79931fc3f6131a761d86a03a1b01b701b06dbeca424ec43824d493010b7fbd2fbdb037110fe23b78a149061f3f9116c4698773c0ed89fc9b820cfe5e6c43504bfe3f29560d48b62128447c718cddc33351063d13457f15009c8bf84a4c1fd1475a66f8b7a3185e962f44eac2fa580d489457fa7131fc1fabf7a0473d7a291fc968a87634888d204d143b097fbd378dbf))))))
(br 208
(br 186
(br 176
(k 8 12 0x10b28964999515747906a2719516c405471108b9a2288b48122504e0f1189054dc0f07705652b330244725455dbf0352b02a6e1f620dcac968eb90671b0119c96679612c1e66e3290b0529bf2bc82b04aee96661589c026e094f20eb35957d52a8a22013018389093014b078accc013708eca0f511c37068aba76041808981ecf720f4554bca6e5700f0d86b4c07e6804364a24d6b1295133b4b31)
(br 158
(k 6 9 0x4441e18960f11b501e1dd6a26974f1201ece24c040580da89a596a566609ca53384c060c4180958271115370d256349745d44888a8b7931876e30edd122209aedaa58111d8345)
(k 8 11 0x3f82ca4935d71a30cc8731b5a11c683c3294261929012890835d089da2841352290620c4809423d093187b56302ea2c99d8c40621e9dc9e1898c393418d0253b771267602890eccc30edc220064ccaba768a0998daa582607a766f13b50275280826421db5cf00b012f00a0900daae8445298f282a8312c228ca023b076a76825b97476499a63d1945f28263ca1e8623b4111a337)))
(br 176
(k 8 15 0xce3eb721f57f94141beee5caca3e2e9788a2e59abe0335f565e50883ea4f55da3051940922ab92a15e6af9d86988dccbeca6988d9ad23e13d574bf3cc466a4c4af20103c76e538d74e35f051ca42078f221270761f30f501066ca8abb6208d9435831f3740099ba8d33324c8d740f9ae9097b7879009c64aba0480166a7a929880a998c5c6be0a2248c23652f836350b8455d1889c19a623691f1155c12666c14f53a86616499dae97e5d312f29)
(br 156
(k 7 11 0x1f3d313781fc66f73f140cdeac4a1004bf8995cfe5467a032ff7b9e632e05e84fa410ba5e7f3d0977d132f8974605f226020f0547f3e9065f226127a3ee3e815008c9b833423d25e788a011a3624219eca3e6231e1c1e232f6fe5)
(br 126
(k 7 10 0x1638b9e0f73c1f20f83e5f32e637a03d7f310be96024c4226e779f1a08701049d8091541d88121882f999b703fb22228aae418fde948fed1284c40ce13afe7dc9baf63471a85cce3152971)
(br 96
(k 6 9 0x2a14e29c40a8ddbc33e8cdcc7944b1c411cf378d0e23e0d37f37cfc50543137bf87c3e40ab8815b13fb783e48855fcc65c5f82c541f17ed1157f3129bd)
(k 8 14 0x290d337cf5885ee17ef40889812111daf9be78c624dfef4618997abe106942f76786282bf726e1fb1a24c6f9e6392c25c9d585402e39b87ef284536c26137a0248b2756088252f93f988aed22a537e06f6f9e29388310fd0326f9e0f4c4de0de0498bf87eaf80900c184e011919c0d8121b0b8317538f4547c3e4450c4244bab0cd6e116ddbdc332c4ae8aba17e8f5065f0f95cc454a6f40a8df3c3700a6f8e1fa2591412c948b2756188a832c5376f097261529e565))))))
(br 190
(br 186
(k 8 14 0x8220c1805dee19064c098133f907d85dc90546c30011a882d37a169e23e60063522bf9a6f4610437a71b086821bd1d2846907d8fe4de6c2ce5e87f2c31baf9e21cd4355f0c26b063f875bdb71d5ce5e0b936f2358634a08c641378c67b460930b2f90fb056095f013423d937f0f5a6f42e93cc3c96258829e7ca34de896673c89e6d372c262628a7a50ba080f1ab4d1809c5c896711a31f7067b710e78357501f66fd27885b4a0de8a71706bac06bde280ba9c85ee8f0c4b02733228891239e4d16dc74096302d22bfb79b38937f0bcbb1)
(br 156
(k 6 10 0x17a41e38b1330962bb117076f58f9f6e17896d936e0c05114f507d9ed22580987eb3ef408a2e3be90641b1c24f4003978f0e09a17f31)
(k 8 15 0x1e441a472dfe4f1c1fc6b062a004310926515fe4ef5b628424b117962f21e5ec889903c4264eac0c79429b1a30cf1487bbfde8a908bd710b45f34dee791a28414012f920c7ef4c41fc621f15a316e0247d4c5fc3f1a20c7ef4a65438d7c4190a7a9e41a4b4cee55e844ba0a13cdbd422691f174bf3cc45eaf81fb23505e96178baf21f26394ba4e028bcf21e42de0b4840b41eea35d044f2d3ae008ea6a690b0d2165d31050350b7541816d23e5c817b60fb02c3dc4feb82c0cdf75c169f2ba05b48690b312f2961)))
(br 176
(br 194
(k 8 13 0x4418f8d83c2c842301263b204af92a3504c1c0876019140feb8ec9574e30afae0b2d2112c1a88918175391b8c4f84f5c220b2d216f50fb08a051f50fd85d2f174175c0d9742b110517df819c6dcc0f25af9284617d87c99dbc8ae22c188c132ba588a2fb04a3e455d07c1b05310f01a55a72b93ebf2418246c570d67c3c1fbab8834f9a7132d650332f0105a1a00979a85e2d38d7424198886a1f0b1dcaba8058c4247c2b06236460a06c3c6a06c2c7386f5c17d231092f69)
(br 186
(k 8 13 0x1f2132d2587334a0cb44189a58e81d87ca081cc843dfad54d317018b29a4fe43e44b5f13a704b5f4105ed2271a34e44d313418112fc8a0c9ce3730ac351104e0c5387d83dc9f1cf731dc091b692d0ee1d0adfd4a71b3b0f2774129c3ec5e26961a204423e204157c0f17cec3d42b0ec3c4481002260f0b0621e220796b0276dea0d6040f0f91c953b1117ba893049cc7276f20483da60dc39331a95b8c09008d4621e0a048042722b4c02093f703c0f2504b98414b395a9db28ba0d98836160539c310b2f6967)
(k 8 14 0xce088f9e42bb8c4651b3829066291846d3671f65314010ec241f5050ec6cd3078043e420ce361e234f36f50127603ea2256d305790aee311c3a5a2328d9c14d33148c07b4f1596ce3e23afced0243e5beced94091781b2b1182b4e79881f58108e4aba6c9c61ea420d60407a8780485bd4498082f23357505e4a2138c011391829c64b0f5002421892af85d21830ba3b0f0948e4de40983a2b89969383a961087b4c0dc9c4a3e46cade1592c0f90912c6c87c824b47413c8954916b0b45c3404e2f96724605ad2d71a34c1e720d0d2621f8d678f)))
(br 186
(br 164
(br 112
(k 5 9 0x1a1f6165ee1fefd6f9e0d42c03b78f10e0a0f11e9891c43bfb896e30fb29)
(k 8 12 0x1aadc350d4fe6be0f5009733103cd5bd42cbe403c7c06090b23ae86a0a405744980926ee439adb8b51f238568735117521c5609084bf234ce76120f61cd43d42121cd4440ea2804ce00c8a7ea171e91209a78701deb06a287a1e8b84bdc9bf887351145a310902e3d7b16826963a1afac2ecb11d047b10ebe8e1f74e1af3c31a11144e0f6f6599e2f7c5047a121cf60f6fa70fb38c3d9891cbfc259bb8cbdc471ccc69d04340b5b91c355b988ee0120f386a4885c04e37738cbdc9f4386202d30d462470fba7a1042352717514cd0287b7b38324aa594e4b024f48a35872965))
(k 7 13 0x679b801a70cfa7871719c17a0b0c5d2c002ea691dc301352828bdcde3b670912fa0c04ec7504dd1f6a2585f34848cf271e619045220c184409692d14ad6670853dc31301a8782694beea2973ccf756941378d))
(br 156
(k 6 9 0x3265a3e5023b1cf04607916f595bf14338f8588b8017fc73931eac33961759c2b0e8978e58b3bf98e0db1cb10f6765a38f)
(br 180
(k 7 11 0x114419787e3a3c290691329bf4b02b7d1ec78d252024f46929bf0f5c64356294fb1e17dc43f9a6973c37bf87edf8decf3c834c3c4c73cdefe426e0017f3d3107cfe3f97b8fa3d31712f479349687c097f0b6dc0121e2049e8fabf9881e98bf9de783fc3e38877f4b0ee017fe3064036f10444c110d2d2995)
(k 8 13 0x157961f6ac07d57e621fa0042b05316591e5018b28480f7901eea5f2655b8ed94893ab03c9603d65310910c884b3d08464216db38713d1bc85b65a6e05a3d6531950f90651087b8ffb72234c322bedb9d5832ab20c341160d976c5507c643ee54a6f4284642d0d9531c6e6f122de43ca03da43387b9431c70241933878670f91931ed8e350029727560c962ce6ecb1f461e843223714322209b86ec73d0fd0ddbc208fe7a620b434a11e98e7849bf84537650fd1fc85bc38dceac450fca94de80f11995bc11d585bb69529b1c5)))))))))
(br 175
(br 101
(br 159
(br 158
(k 7 11 0x42033a0a8062f9452a045f036585dbc1b90a2e1fa17cdee5c634088b85a27cb51e03c34dd9c4eb8802de0057e4360d805d42c5ee5849d1976f5a27454b7036759d0b95172b45a4af7c690e013bd3b565fadc01cc804ea172b8e5202201170029f112dd545801df82eb58e2d2147f69d17d0b822e522fb80d61671b639757280139304b72cc129178f51)
(br 179
(k 7 10 0x38a3c0371e54a471394e356314cee62b0bf1ae26e7491e3ab78fda04234a6fc650fdb7838c10f0033e66e0ba80633cf8d85b0dc91e06949cb5639404e200959bc581033e16c3aa8b13e4f87bb094817070189f81618f51)
(br 109
(k 7 13 0x36010b07378712d42c040c5c2a948e90d81602aadb4246b18e20aa34a42f8a94ce20a818360baa8fe5a858180c5de8feb900c3f82c0c5d4414744a4de0703fc167f038b00e0b81a8c0c78e9173880401a1005bc5d9d2aa02066e23c4f8344ca5443eb3836e91707d0d4f8d89d3fc7d04c0b74b39bc686e0fd82c9c370181b961)
(br 102
(k 6 9 0x8b2b417d44a71c019bee4de3405675b58e1be342a0137e5036b2c06e6d49905b949917fc5f602520ce175f290fa2fb010b75518f03685c4d44a48d4f902e71bc8f0b7501b961)
(k 8 11 0x717de1748bd4562705eb26279b9fb41887aa7e97606020c48729110530f324993f49917ecff512060226126858d63116da4e94e381f2378a675177a610e2c605d7e42938ce82e7106c0c68da80c5de8016f396b4670160602538e0fe7503b505d463d7c378a47117c71560fd8694956176fbd08d29bf13fb20b868360b80818581765205d5bd845103a818085817658fa8170375b7b507ecd90b618fb907)))))
(br 149
(k 7 10 0x38fca19ee584dc48a1e7437671720218f2e386186396020c72e1d3d8ed40a84804290899731b5870ce010172b0e520e002620a8042c247ef404cb54472802de422785ce8874f6313c21ccb010bad9730b384bdb92e164b92e360b518913b0e15a887f948bf8b0fede0216fb75614b5544b7b597c7b1)
(br 147
(k 7 11 0xbd8865a7d896827c68eea20422f3a238854796c4040053d8c9725c34c60b42e1a65a5c021729512445a07e8bc6d8c2831b50df6a01603223d02fb0b01428b84bdbc286dc8392e084b50b978b0028a0042eb401004552a2e53622dbd)
(k 8 12 0x612291e2d011291b451f4282894c7ac40da296808294f0620596dcb088bcb144611b2963c78972904ba7baa082d4f718d0071ccb61b10f176091553e3627c6c2a5e0a454c3622d0fd91c44f750034f720453d62088bd63721e03086b88f84830f087c291a4f3549ea28b0c2ce338ac271a38e3dc80968b1512c40f130ace90a8ec703cdd87ec3dbe34b1238216f8d13adf8e03ca006133285008710f9216e4018b2d068b8908c207fb45c42c248b011fbd37))))
(br 111
(br 149
(k 8 14 0x2f16b2c0091dcb086580b0d882c4051d44da005973a0022e4772c2760a20246c7001b923611b448dc9233a1f20a84e5c4b8047c0987cb143b4042a1321977f0fdbd0a61fc7f45e033a1fef53ac797b5312f403897ad3298f6a037a165a81da2f6a510123037655a80e3f2809d6bf82f0aa36024604dff1ed5b4ee2c02ebe2d510a9722d61230c4310106202137f01f213730700455151fbd2547f05809be3f82c04558e0aa8d894814a8d88319d21c07aa0406263ea17e8623a81f313030bc31167604e242c1b31cb0163b54f)
(br 159
(br 113
(k 7 11 0x389da77d20ed15b1168b85a3b321c49d2894d88715d7f210a27628948518f152f1c48f30f381d058ee2c1d1d81fa164a94744d90bf49492b1ee61fc171f6a0e0fd9dbd23b077d25d3fd07664290550ba8afa85506c5d47463c3fcbb45c550ebb62cedfc06d7c992d3b178551b7f089177f316a2e553fd070b01)
(k 8 12 0x2e512f834b1630c2710a2c271e17d168612d11a1500a8d8c482f39461b918544c6ec71cd0097a816beac4ac1f7391b622e082beb18d7118a6719dd6e4235bfceb72a2c3d26e3083b8b02ea252618d18454308f861790a486c5c41547f47fa5e2d19cab62021e0c804e206b090a0db643b260da8fb5cb38afb1861006c4690d3fd03fd3f9f4dc91b62aa58c296abe2e28834be0a23a7173852d07))
(br 164
(k 8 12 0x3dc83d7f2d41e5d1e01845019def85ab11fc0cb10b2103de90788fe0616469d808011d468341e2c0300dfc00c54a6c402e55cc3105da838b42d9907f4e9485af3bf8ca8f16763f81cc42d03807735a818580c397262a343e1fa8f0104c57ee6341f2e2042011f171fdc62cdc079be210317406013735d9d3b451894818afce80d4501807de01ce948fa18ca8c30d21977157)
(k 8 12 0x46b1e441ff2f1cf45a944ec5ec446d8bd91ac72c4fe3a6e28806f61731ae26e5a0f43b83ba434b4398381a072d571731a6107794dc7c30ac41c5a0e229610304ce2c61c5cc065aae01e32e58962388053c3c72d8c46c88da4f6313e3c5a06f63086207880c043f410f08b413d63320f1812713206018bc3c4069cde142a9c71cb11be1a5b1a388c22630854bc47b0d88b764309485414b0b8ab8e9210088de51702bd6b9237946433a36e5845cc682db96171370f))))
(br 121
(br 119
(br 102
(k 7 10 0x8d2ec8a1508cce1575611851e1b88e34619f11fbe30dd8a8fd822e35ec2115bb0308c6f8fe8a82314b0b1c114a504ad14c5c6cfa58461962961bb1511a9614b0cf91e58a3c0c11da852235139c510ff3ac6a5db8d81fedbf385f61623e7c9f05c450b948aa583697dd698e8f51156d48f61231b01)
(k 7 11 0x6c041b03602069e1498463dd96e368a06c840d5c0e42ae9bb02c6c840ddb8b71bcd5dbc80dc4db836165b818085af38e24fe58ae4486cb8ddba2d883fd01073554f527eaec17e484ea2fbb70b1b0752585e69ce37f85dd80b3fd7380802172f43fc2dee4be469f8f1b6907))
(br 107
(k 6 9 0x14a5d880758a58e8978e2352c1bbf8ff623a258fe6f8e021940426435dc73afc44752c0ec05fc15497151b01b70a446c40e9bd6e319487a80c297157bd)
(br 99
(k 8 12 0x61236397a581d9197817899fea6417b397aa58992fa1314481a26f13e54b50bf8468b81d17e54b19d8f4363d246b1c2f8677c269658a34bd16e360bb12916aff8f0e4c816365b8c22fb0b2f2dc2f8d85d885f8706d541f312d7e44c2a948e48d628deda689489c4bf918191a28ad6148d31898890d8ca7c1b17c2b39ca3a46b1c3af611e6297dd688b6d47da9442fc89b0979123fd06d125f905e73ea7fa2655032307)
(k 7 13 0x17aeee94b18e19d8f63d2ef42086840e1c31dde84348e89906cce170d772dcd23b7a3192ace1498c4d3f420271a03fd1ece3fc6f39b24fd2111e1f213388ff1a36ee4f9cf1a5f0a9606d4223d9c3a96d22c51ea60db093e46836da26965e2657623cc25e7b2551b032307))))
(br 126
(br 109
(k 7 12 0x327c9f8911e3f60ec05dcaa31cc6ee5589732348f38e3d58bd478fd836060dc4868520b6ac1a3f6010361b12112ba021b03230700d234f838235d02c760ec8d740425ef452e208c6f72bd148590819380103fc7415448d988291b5d2f4c2291145)
(k 8 12 0x14c6984037d2f7be7486ddc1cbda1c0c1d4779a3a6e020080c7101ae52e5a1c41b0076f324b8894a2ab80890b870301036ba32e76dd14a6c438822528a47bd803010e8296504c1306c5c36640c82e32e3869488bba584481a52228a1fe80816016d252ba070e0f7a06fd24e23c9c1c2d0385ab137011c41b55830a3c52bad3120e0d90e5a0ec36ba05c6c2cb5b7b106c812ecc83fd7fb0a3a312160e38817518f7f010323162160705880feb994dec4c38381fe9fe6242c05c489e2a3627ac6dc040c4f1ec1c278a52cb501b177a1))
(br 96
(br 161
(k 8 11 0x11a1bcfe1f0f9bd1c4ba114f162de30ea9c461878560f00d0a78e37a05e1e5880b7f2ce83eed505aa1c34f1629e2343c7f5880b7f2a883e03e3e6c200d88016131d509c5da64bc13cf86ec0c3c1e586c405bc0f008a12b1761e063840c04bf407806d46407b2b0a780f0fb085f2307c681f0f904e015f8dbd71b91621e288f962715d345622207c2615468061f1dbf02a1e346c4fe02dfca009fc011fbd8b)
(br 171
(k 7 10 0x18430ac43ce446a1163164f1109e9628d884f9d6de507f4b58c693ac213d2cae03e5c0d56a595a062652c020317b15129001890301e06ae13bd2ee20816178b2241ff3a07620e21e2890f0291789031fbd)
(br 181
(k 8 12 0x3c40689709589c850967225918ae29c4c2f630a07761380b61f8625de643df181cc481938f8711f12f630a1bc636a715d2142d231ee86e4a112c06154e5441f01e391948c7b52845a4b3908c963a25c6f2827d87f40c0323271c5169600c99778b7bbd072845f91dd3242dbc480cb45b87cc0b5bb46240dfc50c49a61e203c512f64491818f805ae4ba3e6065ba5c061e21457cca197184b7512d17a8d0e545ec7f05adc8c0e26c40fdadc030b25c3b8e96816063eb124c8ff79c1fedb806169f63b96e5a9897ae5c7971681fb2ebd8df6a07c21882987b71fd0701)
(k 8 13 0x8b1bee5b4b150cb9c6258798663089b1c34b851120300ce84b00e1cc54480e1a758e853c25d893c2c6740c4ed880b789663ca4b81f97311b58a0f96f0be772fc6880858183ac40300c03bf00f46247e2ef408c131cd8d683f5bce2110b12bb8cede8ae9d05e4f8341c0626575129285c64f8794215cb49c07019193e019187b8ca127c3dc6dfee60b4460e15cb4621ee30d0c50f57911325a0de0b03230700103231f08c0191b780f3971b189b961))))
(br 156
(br 71
(k 8 13 0x1228688ee2c040c2a90e1b7a2350a1418e1ef4462dc6d0b87a10303a16eee965bc386dea8447720e2599c3a13a4ea08fb8020701e18ee0703f4072e1542c69e08c0c4bdb80fb703df0aa1e8a286dcc7117708c72cb08d3ac231c41678b354df3bca118ce238f512846e1d0039d392172d8d3c63db942172e03620dce30d0b3143934c1301cb4f0b1010b18801a11cb2d3e740e50a021716c61ddec5518ce5423701c70e902cd01b170d018387f0a7551b44c1b178b0b0301231f)
(k 7 11 0x2cb7174783a6223c1c631ba789e638aa37238fb10113c4ee3f28b19d2dee40683ac62ef514112f6dc07004c46c12c1ef4740c677971ddc478388f071fb298c5636386887891e0e1605b1cee2c4f4780e1762020dcc69e08d44119bdc80723cb8f811bc01038581e1b00988409b919c6370bb9611f))
(k 7 10 0x668c431019d01f088e91603cb8a03e018511c78621dac404452c4051c6f1de55109e22356c48f4f95108a01470041d93c28e81e0ede49c335764f023e356c4048ee584668057c712d03a470f908adf8b720c2ae8a010fce83e01e28e3e3b018bbd)))))))
(br 181
(br 164
(br 202
(br 96
(k 8 13 0x37a7813c4b780cb411818f8018486689017b11847014bb105a01bd8ee977e1edfcc2c3d8f8f63ba5cce88389e238d4060a34c3c423031f3459e09402031691877994bc72fc99d17b07ef003272312c23130702c03bf1f1ca97633a6283fba0e24e01159983c41592efc1d759400f38bec01ee83e03cc88f707012fb0b0a62b25838f64b03bf04e1fcc8c1c0c174bec1c05bc12c1c1bc8cb4d6640f134e240e271f05a6a27d85ae3e1070de5a038901d17f)
(br 76
(k 7 11 0x352d08c3515698f8d3e50708dc4668cd14ee0b48cd469da839581d932383d4f0bb3315b14503a0e01c35ca4a0e81e9da796e0eb133b5774b0676e42a396a0391f943706e26f64b114662b3e23fa199dd6e22466ba8e4a025ca4e7706f122b04be9cb62049e81cb447d301)
(br 88
(k 8 12 0x2179edc009dc0e1276005bc1ec1c24ec01c460601b707b07091140701933bad2f10041dadf84941dd2c1c8a0380c985603f7339a0123350ba31cf60e02160180400b7d87ef6cec24bec0f713cf6e0d4125f61612e4c12769e01d3ba58381d4b4593019a5c9a29288a31c8c037b07090ac16959824a13f5c25a0e466b7e008c77b1181800bd838580e0381dfb3c450962b3322df80197d87d80099bd92e5c2ec412c025f6171e0f8d44b4b817a60e054ee0e83cc8f6230103d1024020d1ec460cd8eee964a00e9809b1875ec9623033bb5)
(k 8 12 0x91a97c80f7e160ff00e065a8081d451a8474f02ed4043ec4500f3801806d4be674119a88a0111403cf6adeb6e2384b253b0383fcbf09601b1b5e71100e460484b3dda838584a8e2381245039ce4725bf0077b258588ed7bc02c8e0200c036a0ef65a82c8e961ec2c242380803b507234f5007231592efc1192d7c26b1b59d5d16e474f0464bb702fbb7019302cd40b09b134c6a0597e1fe123e02e243f6010d411c13b958280b5b974230edfa58d407fa5f6021612096232fbb707b034ff23d7fc030097d8f601d10bb50769))))
(br 220
(br 186
(k 8 13 0xaddc6982a5467b50102ece0e3512c0541684e31692c340529210062a0ba9c1a5a084cc2e963a25c6816d8a28d47f5378a7fc698f50706e4e5881d2c652b33037272c40e961435e2ca56661f638ca41fa97e9fd45c2583a872ce30d7f767cf05d10eb86a21112b05203c61fc0b5d2510a5ef8a12b16854284256a03c626006735a01a3403391f919f2c0141d4ca101ccd2c0b44ddca11683818680926466ee7604b4c7c9f0714204b4c9f4ff070dc303c401070340c0da10504ccea703a0e090db1177b)
(br 194
(k 8 14 0xb7cf38c9615df0c4b10b5baf88d10fabfadf1c5b9a8621a8a6021658db96eeabe21882c15b7df0243f6b7c7ad0b7e149bfed8451506a0725230060e6392a5df82e15cac96bf201c2406919aba8462ba5e3b291a0a81c3e5767afc896718f896afbe15cac030391899574bc72138c46639a52c1a80201e383918ee0e71c1d2d7c03918f80183918455d4bb104e45030667388a2811c7074b5795)
(k 8 13 0x5f6b01af62e0b55c9501a0ecaf60036afe978e12dc4092c5147b070d20e979e00c7c710be73c1d632a0beff9e67846e372431a1fc13bf4a85a42e28f0076e228240f7e046076e5d9515d42033781c01db9426213b7bf90e7b682b97dd684bc709857c709be82b04877050113a10ff6a19f7cf613012ff8e5f621073119d8e2b9a20f2a718cd8f6a2118f6a04e842fb27a839098e784c8052c85bc15126fe96951423215168fe074b217197)))
(br 208
(br 193
(k 7 9 0x370c26e03806852256150940201806020e1bc6f14859a82e0e374840c9c8c0fd31c420645e373c0112884bb0098e0f2a520844b32109592a21bb064043b8064c6ee7ca88dcf2107714b)
(k 8 13 0x4b8207233174cc54b87b897710f73c4c039188a9762096639e710c4420191654a55c712c73c2bac73f1415f3cc794230f6c4455729650ae25d88572f5468ae070531cf15d6234c15625773291100257004060e460042206dba28b7334cab81d4500c0414f38036e63ccbb83a5c984be530adc1192c1c4bb10040e0ac02268d7f31cf04603a5b0a5dc4028f80e4b22ab807230070ff954bb12969))
(br 190
(br 112
(k 7 11 0x3d85ca8380e95ad00b091f0125f66edabf8560a0752c1205da839891a07f81c744b0963b6a03cadbe79c45b87b96ebe205adc3ecb7ad0ae1eec22f88e30b0f795291622200a3eafe073138c96024c5ecad1126204d6bd838581d41dec074b93b74f)
(k 7 13 0xfe6218d8e62278881884d089e061df852c6f0baee620e420d6dc4f1175004c3f42ce2125f607bb0d3cc7b533ccfc5001276f1dc8d0900989fc96e00b78c43dc7b1dd2cd11dcc4af0c2242fee600342561501c0d31c3ecfe4a61986fe4296be16e0209114129e1129e2d62405fcb527ba83bd81de65fd140cbf8085bbbba8b74cbb8043ab57f074b93))
(br 112
(k 6 10 0x6e01f4ca11a81c072f52b671858a15a79689f2b71a289e353b82fb0fa89eb5750b070525a8391db8088f27da8278a4cd1402678a41e5400edc04cd3b8040ff1d07934b)
(br 76
(k 7 13 0x98cf9e62c2074021fa25b78236f08dc42311e64e32588ccfda119a98b08170d1ec978f1f9605081c14ac02e6622c404d3448ffedd029596e070131cf01da71381c8dbf140faa12b3d82d3942712586825979815bcc25b4c02fa50b8c15cd9d3c2b9580f9280684639289cd4c7072303a77934b29)
(br 88
(k 7 12 0x3b2785b8048cd4a101c8c24bec5080c7f3070908cd6fc8f27da807093b86091cc9a86a0c47d41c046f03210a43b18a788837169386a4688d8f14c88b784ac0102d35e10701c063785f6166a4e464b5f00403008380e14c94d4020081918638741ddc770ea280cdb97d83a9eb5014b93)
(k 7 11 0xa02adc3103c4042b009a8521ea7f08597c8060a7841c0788f80c1ef08385827f092a3ae84763a580b2f900cb5075d235f0524f49896235f2f90a41192826b40064a464b29950ff6f512bbe02808d46681c242335006470103ae8ee35b7e108d372706a4e0d4064e07012325af89726096d3952906a52474f1175))))))))
(br 174
(br 202
(br 156
(k 7 11 0x10e18cc109fc5f9e1187733122668a962e88a270383aee2257637e04e663b81c04840a88c0c966b80aeb78072305601770041cccd3002ca0e34f0400b283a290e2b1876296ee2200e2e461580e4600a599978008aec4fe423638d337588f6773c3b8052ce30052c740a8dea0206d36312f1e8dfcec1997801635d01da34b0f8636380e88774b0f8c6c7013b7f8f)
(k 8 12 0x8c7a5092b31c28876d1654735c844eb28871c061c0159dbbb299d180380998764c6b8090a582e8d2868c0712c1d008399c988f5891d440081c746563a346848a3030051aa3630051aa34b002a2a32d217b06a016506b4a1a97ece82d1d699622d3780e28523192eb6342580d42509dd689617e8bd88be08ff0fb2fd17b117c3f25a52a246002474a4b0741d69958216f01c5023809fcb288415832d3064058c4b15ce9da7d1832158986fb3b016984b044acec2b258960215be9fc8e801b123510ec7d0eeb546a22103f5a0197c03258acbc191fcfbf8d37))
(br 196
(k 7 10 0x3a233761046c20fd3104b1d31238174b11caec53c230b40ff19a590948c200e46c21fa58a78464b290f64b8d23c7b48038ae1ec4ae0024e5600e99b8e3169491af8b100e671ef60082a03809983b188226601071d4b03e35a01c070fd6131284694b292393)
(br 208
(k 8 15 0x1b83c80594dc23014dc4526c21980e4608c00c9a5d8bf82325d888da8c20d27f65f2312d5d637e52718048940200838bd08a469b38cf13a50041d848cae0158414a0a34ee89b087e801d3cf3716a2103d1817a83c9aba598837bf308961381c8c84cf33e8ed4231844d46b1651c76a699b80633ed4048d7c03a58024b12c1c8e4dbc876195c96076fa2f502e7b142b2584b69889dd19b8564bb14f)
(k 7 13 0x756a037111d0dd1c17237349b093c1b93c3700342479f8aa30f4159b92f3e348d12d5c25c98057934c0a0103b2b9896076923613102523615a84e0121174012103fc01216f532dd4bf00485ff840ed181f1a81c8d8594699b825032d4048d7c50bd92c25d6807cb913091c9b78611d338978e34986363c13c62434628c846318e8d3dec6131cc242aeb597))))
(br 159
(br 176
(k 8 14 0x222f588ce11a0ece5e5758e78de0708869cfcb130038b81a9fd97dec4691a87b968883716889dea817168650f7169892677aa1a4c73f2c331a81c072d498ae0716b494a881b85c94ec627503e35039883e276a21ae780200a58960c46f752f670793031c5a7031c5a76506a4e13897040e018d5820779328980060a4e3f02cd12c077600c9c043782f04d4e338c5a3e1707757311c4b0098816bffaeafc2788a45aea16310769b9)
(k 8 12 0x401c0c036f9f7216a2651d5458016f5be7ae8b5288ba2d9e2200f1ca409c4a6a196841fbc085b72fb35108132bde5ae204ca3aa0af265f9dcf1bee4070020303aeb780493a025e128047e8406073b8b17c07095e12dc312abe4a884b4a7bc0858e5a5316e2da116c60e18f0c0cc367af8ad0fd67863cb8b3fb0250bc05bcdee4679c70d736212d9ec75f042955f31d8695b1ef5c85fb151298d))
(br 149
(k 7 13 0x19e5c5b68a996004011dc12017fcb3b8b1a79600412078769e1a7b1da825c1e1c290538a5a12c62789eb912bde04c5ae84715ec0927812522b620014059cada7726ec2064040c6e584f60e0022102dcb0958cb2d021ef2d29026f6148a813730a7bd165ada610971)
(k 8 14 0x6381bdb8c15719483744902210dd94373dd38ae27324e2b8ee1d0e3c242f60ed301d1fbb9ab81a77f2c7177077b184dc24308b705ae4775d7bc5b11ecc207c92b978e0247487670e49f2f93f17978e17d2d3e52a31e32852a609053de14c5b693ec2e2020f78a0865c961b95a8d8815ea8a55d8444b47100d5c3080c7130969b938290711a526a1b5960f6a01c29b1358f8716386cb03222c9e2404dcb109cee02661083bf090809722d709298238bb82d4f7311e2dcb8b09037b85)))))
(br 163
(br 196
(br 174
(k 8 13 0x58ad42c44474dc58b38963a2393096469b806469b96d681d118b87f2fb620cf5aa3a102ece239cd88014700c17071d469680500a384b2d1d469b9dc580a6707d3f9371d1f45a1c884173e8e8680ccbf5fdc5d9ec439848d26e8e9e0777d0d0011d07934b0651a0047504a30f889e1a8d7d37024150ac14121a6724c8e84c4b1076d48d03d4ca3a6e03c0f50380b980f07eda2026f16420b8021d370052d4326de0b8651d22e34dc3b2e83a4746c5811c1586fa1a8d730751ad2121c8023a0e45d9c465d9cd964b8d938f)
(br 170
(k 7 11 0x2313f2c468b9016785370e4031a4ba0e3e0042e968b838870b808191ca98e8d15c01dcc2e3e1a5a22c0e142d5881c2d032309032cbccdd27a024b2dc721793e0e1628cafd6b91cb38738e3a82f75b90754f588bdaf2e343c0703fbbb39032393)
(k 8 12 0x32ca74fb106fb90465f1d540100654120e81a121c84d4e0486e1a79684584807be8f6e547278e00f12503fc161e5f0a9610b26de022db878032326739e4fb133c116df6fe01eadf6029e676398ec23027504209008fa8120efb532b701d75fe7dc9b83212c28051d96f130a190113c2b21404339e220bf071f064045f9541a0e039e88e7ca807cf0c3557332da53c0b03e0e033b8b092d8d)))
(br 202
(br 174
(br 156
(k 7 12 0xbf4491cf0845e5e83a960f5b7e0e42e0e4b1b80e3280b1818ddd0463a365110dcc65e0721f77a489127d63a37f3b0c63e0718c040083908bdbc0043c448287402be66189b186a8bf58c1a82002ca67965f102e3f97eb1d1c89121dd2ccc170cc84fe3a2287f0fb299986fb11109fe258ce4259980e86a5a280fb411767b1)
(k 7 12 0x2cac746003072fdbf002ca777a00739b1bd28c51b29fc97a4322518c6008bcbf7f4b8dad930971c8f923637a318c6ca21a3150476510d1802018ee2876bf10c69b85a6313c42fd3f918f0ec55a01c02c60381f6c324c630e97e9fc9dbf8653b11025bf5d0ac02ca8e5f90de8d71fcec740851f5c2985f25d01653b63a34f))
(br 164
(br 186
(k 8 12 0x25008070ec058c0a92a3ae80184839ce030cc53e7b100e3dddc0a8e8ee0900b1a34edfc03a8a19b9ddec48f7e0059400627bd867f533b110638901c0f9c8e0079dbd4010ee3444808028bcefe11e25a407881c8e16b381f6931bb180b2db8239281ebb930bec7fe700cec277c0307d552607d8caa0196848381201c24b41baa8569c198b8dcaa2d6724c131a03ec030bf41c142c69c3eca7cb89b54988f70f100e032fb892d4e676e70963010b029e26c54efc890194c2c4737f782fb0b5fbf86f5d6521)
(k 7 10 0x34b48d15b8a55b19310a01004263446808f83a0925812560ad4e3dc5012d37003ad10b68368f43dc940f11e848847c21b1150421e84dfdb40d658008380dfc4c0cc8a07638ac600c03892dd16c40ec1c3b037f6d55b5))
(k 8 16 0x2da3658f0052a13cb5e6348d05f260fcac7832b197b91d629f960230794f1245b51b806e5da8dd8c00ca96d8e282a0de1f67f63b56d0dc2a001b5b1cb630cb46b12d4f072c5ad0370ab386e8f46ca958f5d02f2047c3ed8c318fbf807db0cd30383c7700c2e5b1daa7946db05a39a336c0293cb6503f972b1e2b64c56afee48500824325a6e0f45b969e0fcac69d800969b80d63b54b87607cedfdb430c0b44e59db1839150c3b53901f6b96c62db14f0212d372782d3b958d11)))
(br 190
(k 8 13 0x1420453ef40c68f9472d1d08fe284069fdf7a4217a4262712f42da30cbb1d721542bd0b0f5196e55eb185abd8d7339431059683ea0385deb4a7848e55e97d863b1023621ea10ff466d142fe63ca11aff637a42073631a1cf6231cb6300d4b8d06396c70a0c52098d1b1f28c7423385c170171f57f31e5468910107862121c83b1dea7c98690893103b99a47c31278896a841ccb6dc3996988420840c0e162373c69739d6b6dc50f798a7deca831bd03c0fb15504f00d073fb3ebfde8a37d4b31e5b5)
(br 214
(br 180
(k 8 13 0x7a628f07fbd0f50827ae69e378178c6143d485d903ede5e35a428117f0fd1e56e3c856fe639f7e03c32736f1cc015e8030b6e3f98e7908cf11036f4cf02226970a9e6e1e4ff1e710f2de5be79c43880e96fe637e00e02de0041e5edb81e79c48433d965edea0bff9f7e3b790970a0fa8c45e202fe75ad05eea791c46e3ca5c28557fbd4f9309ee60ee0131cf1101c2d0323075b7cf27de819111f95)
(br 174
(k 7 10 0xa1314791e1d8c45aa15fd2843a6190435cd3c0569946423689f8a0c5968d1c08a786591a30237e4f1bc85b46fc51d370c57e031911da3651b4a131211426d51b78230e87a92c02635a0dc963a9f263682f10d698602a099c3a769e118bcb1216fb5)
(k 7 12 0x3eb52a11da8dedc0bda8ddbc4a88a07b51bdb96adf7a1b8076fb56d07d671f47a078b8681e071594c49c380e0a034f7a9e0243a08994057a6e95073550c9bb680d0ac1706b9d6fdeca1d4ec6214c74475b809b889cef53cb442d19b39619ef53c005670f516e6201654fbd371b401e0117670c4c3b70dbd4f938f)))
(br 186
(br 164
(k 8 13 0x731a2252609cb004ee0701c02153b818bb18126981c2c07a812ee076316c48bf51e07881d421081ca8684a09015223a0291c434e2c409032d00d5434d300802ca2100c020bb2e4424530a1091f75a8085a85808840c158c01e7b2e347e40a928244b2980c74172c4a6ab4e00dac5880c4cb403550d12c55038deb04b39ad0a64a3f21685aa61927c6e97d60b52c344101a0f1e0090425a1588a8b45c2d18c5b62a1cb67)
(k 7 12 0x162395091e36c68a38f319c8c74251968fb82240c0f6ac601ada13424680d8d952d00fb89ac3546c58f28cb40b5acaae64b0b5c637af0c07c7807df01962038550a4c1c805a61e5880e16d58cb15094651f08181a8d952dcb))
(k 7 9 0x2543239032673b0e40d1c87dd9d768c2d73d54679ba54b40dd75952b1f8a08c72bd8f5f80ae7de9091e2d956d04b118999e71b1930b4dcad08af4841b8fac4036b63c910cb14110dcf2d958d))))))
(br 119
(br 176
(k 8 13 0x85cade13cc2a8de531042ae0242c620e3a84f99beeb82a9f0b02cc4bca45d05ae26f189080981188315758909ba5edea12cbb672f0160e2f0902c1b2f357500b07188481cb3d88160e6aca02ec44fa346cbcbf036ea0d9a85a1216310769b9024090a48462ae33810938c90ace128d491b9231717e3b792e885b46e909e4d26617424c41c04b384272ad072966717454cc6f620946425230a4bb038cc36091abab387667ee825374ea66de3129c5fe7d291b152f9d)
(k 7 11 0xe1f31e007731f1a0c9ca8f23dc59c192ba5c991e8d729ca710624590c282634b4dc6500b5d14d883197e521042ae2f6d0810910d880fd0dc5a6d8b14df81b29212f8d1504597b68a98c0a97f2846678fb5))
(br 159
(k 8 13 0x76bca001c4e75b6d42bcb4201e341a9396a0e260330290818d49c38828d4398d818481d7d8c0663501c5c68a96831f2cea0a0e030a88b3999c1e4d2a1a80c670a61d9740d7e2c0d45d9ee41ed63c290bade6a9dbc9a46a311233e8d006362a3542504a67221db9cba75052907132f0ba0b1e4eca427915701f4ccd5424a5e0d462121d93e428fcb7a8123565252d204090246aceca1759da46e909a40c8e40c332fcc8ae8d2633a02e1235677507b961)
(k 8 14 0x14c5c68a856c21845a372703a0e108a9766e01cc5852c2d5a83531610623a6e5625d762a1b85a2a3201c83862263a4ac20e9b844f59283121bb154b0fa320e96ad46e0960fd9d610b46225ce9486e2d8b2363c54accf94006325a6e87051b3c78eb09b1c691a1d636b7941c36f282d255dc69b806d75dc5f2601ca48418a74ec7938a3c620e2f25614b01c8d00e3c7137038838b8c6e584b4261413bcaee6d150641c86572e20ec200ca71600ceeda2a0620f6bcb0e33584ace53961ce5388314b94b096838cea2db406236ba750b970b4da61291509a1))))))))))

set_option maxHeartbeats 3000000 in
theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro c hc hs ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl
  · let fixed : List (Nat × Bool) := [(128, true), (150, true), (133, true), (145, false), (132, true), (154, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x440003100000000000000000000000000000000, 0x2000000000000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal hs ha) (by rw [hbits]; exact closed0)
  · let fixed : List (Nat × Bool) := [(128, true), (150, true), (133, true), (145, false), (132, true), (154, false), (166, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x400040003100000000000000000000000000000000, 0x402000000000000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal hs ha) (by rw [hbits]; exact closed1)
  · let fixed : List (Nat × Bool) := [(128, true), (150, true), (133, true), (145, false), (132, true), (154, false), (166, false), (160, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x10040003100000000000000000000000000000000, 0x400402000000000000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal hs ha) (by rw [hbits]; exact closed2)
  · let fixed : List (Nat × Bool) := [(128, true), (150, true), (133, true), (145, false), (132, true), (154, false), (166, false), (160, false), (148, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x50003100000000000000000000000000000000, 0x410402000000000000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal hs ha) (by rw [hbits]; exact closed3)
  · let fixed : List (Nat × Bool) := [(128, true), (150, true), (133, true), (145, false), (132, true), (154, false), (166, false), (160, false), (148, false), (118, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x40003100400000000000000000000000000000, 0x410412000000000000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal hs ha) (by rw [hbits]; exact closed4)

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1.result
